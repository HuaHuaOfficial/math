import ReciprocalSums.CMForms.CMOrder
import ReciprocalSums.Diophantine.PureCount
import ReciprocalSums.Frobenius.InertiaFlip
import ReciprocalSums.Frobenius.FrobAtPrime
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import ReciprocalSums.CMForms.CMValues
import ReciprocalSums.Diophantine.PureInitial

/-! Descend the abscissa action of a scalar to arbitrary old
lattice quotients. Covers need NOT have cyclic kernel, nor odd order.
The two-torsion tests are on the quotient, not the source, and are
independent of any choice of a sign of Frobenius. -/
set_option autoImplicit false
set_option maxHeartbeats 1020000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair
open PeriodPair ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Norm ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Good ReciprocalSums.Frobenius
open Velu Return Finset
open scoped Classical
variable {ιc : AA →+* ℂ} {L M : PeriodPair} {a b z d t : ℂ}
    {q N : ℕ} {J : Type} [AddCommGroup J] [Fintype J]
    {g : AA →+* AA} (A : ReciprocalSums.ComplexMultiplication.Analytic.Frame ιc L a b) (C : ReciprocalSums.ComplexMultiplication.Norm.Cover L M J)

/-- No action on a CM quotient curve or on any auxiliary order is an input. -/
def Scalar (g : AA →+* AA) (q : ℕ) : Prop :=
  ∀ (P : Points A.μ) (n : ℕ), ¬q∣n → n • P=0 →
    g (P.xRep 0)=(q • P).xRep 0

def liftX (_A : ReciprocalSums.ComplexMultiplication.Analytic.Frame ιc L a b) (z : ℂ) : AA := Function.invFun ιc (WP.x L a b z)

theorem liftX_rep (hz : z∉L.lattice) (ht : N • z∈L.lattice) (hn : 0<N) :
    liftX A z=(A.D.table ιc A.eq ⟨z,N,hn,ht⟩).xRep 0 := by
  have h := A.D.abscissa ιc A.eq ⟨z,N,hn,ht⟩ hz
  change _=WP.x L a b z at h
  rw [liftX,←h]
  exact Function.leftInverse_invFun ιc.injective _

theorem liftX_spec (hz : z∉L.lattice) (ht : N • z∈L.lattice) (hn : 0<N) :
    ιc (liftX A z)=WP.x L a b z := by
  rw [liftX_rep A hz ht hn]
  exact A.D.abscissa ιc A.eq ⟨z,N,hn,ht⟩ hz

theorem scalar_x (hg : Scalar A g q)
    (hz : z∉L.lattice) (ht : N • z∈L.lattice) (hn : 0<N)
    (hq : ¬q∣N) (hz' : d∉L.lattice) (hu : N • d∈L.lattice)
    (he : q • z-d∈L.lattice) :
    g (liftX A z)=liftX A d := by
  let u : grid L := ⟨z,N,hn,ht⟩
  let v : grid L := ⟨d,N,hn,hu⟩
  have hh : q • A.D.table ιc A.eq u=A.D.table ιc A.eq v := by
    rw [←map_nsmul]
    exact (A.D.residue ιc A.eq _ _).mpr he
  rw [liftX_rep A hz ht hn,liftX_rep A hz' hu hn,
    hg _ N hq ((A.D.order ιc A.eq u N).mpr ht),hh]

def pack (t z : ℂ) : AA := ∏ j:J, (liftX A (z+C.rep j)-liftX A t)

def ratio (t d z : ℂ) : AA := pack A C t z / pack A C t d

omit [Fintype J] in
private theorem outside (hz : z∉M.lattice) (j : J) : z+C.rep j∉L.lattice := by
  intro he
  exact hz (by simpa only [add_sub_cancel_right] using M.lattice.sub_mem (C.le he) (C.mem j))

omit [Fintype J] in
private theorem killed (hk : ∀w∈M.lattice, N • w∈L.lattice) (hz : z+z∈M.lattice) :
    (2*N) • z∈L.lattice := by
  rw [mul_comm,mul_smul,two_smul]
  exact hk _ hz

omit [Fintype J] in
private theorem killed_add (hk : ∀w∈M.lattice, N • w∈L.lattice)
    (hz : z+z∈M.lattice) (j : J) : (2*N) • (z+C.rep j)∈L.lattice :=
  killed hk (by
    rw [show z+C.rep j+(z+C.rep j)=z+z+(C.rep j+C.rep j) by abel]
    exact M.lattice.add_mem hz (M.lattice.add_mem (C.mem j) (C.mem j)))

theorem pack_eq (hn : 0<N) (hk : ∀w∈M.lattice, N • w∈L.lattice)
    (ht : t∉M.lattice) (hz : z∉M.lattice) (ht' : t+t∈M.lattice) (hz' : z+z∈M.lattice) :
    ιc (pack A C t z)=(C.rest t 0/(℘[L] b-℘[L] a)^Fintype.card J)*(℘[M] z-℘[M] t) := by
  have hh : 0<2*N := by omega
  have he (j:J) : ιc (liftX A (z+C.rep j)-liftX A t) =
      (℘[L] (z+C.rep j)-℘[L] t)/(℘[L] b-℘[L] a) := by
    rw [map_sub,liftX_spec A (outside C hz j) (killed_add C hk hz' j) hh,
      liftX_spec A (fun h => ht (C.le h)) (killed hk ht') hh,WP.x,WP.x,←sub_div]
    congr 1
    abel
  rw [pack,map_prod]
  simp_rw [he]
  rw [prod_div_distrib,prod_const,card_univ,←Cover.numerator,C.product t ht hz]
  ring

private theorem rest_ne (ht : t∉M.lattice) : C.rest t 0≠0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  rw [zero_add]
  have hn : C.rep j∉L.lattice := fun he => (Finset.mem_erase.mp hj).1 (C.sep j he)
  apply sub_ne_zero.mpr
  intro he
  rcases (WP.nequiv L hn (fun h => ht (C.le h))).mp he with hs|hs
  · apply ht
    simpa only [sub_sub_cancel] using M.lattice.sub_mem (C.mem j) (C.le hs)
  apply ht
  simpa only [add_sub_cancel_left] using M.lattice.sub_mem (C.le hs) (C.mem j)

theorem ratio_eq (hn : 0<N) (hk : ∀w∈M.lattice, N • w∈L.lattice)
    (ht : t∉M.lattice) (hd : d∉M.lattice) (hz : z∉M.lattice)
    (ht' : t+t∈M.lattice) (hd' : d+d∈M.lattice) (hz' : z+z∈M.lattice) :
    ιc (ratio A C t d z)=WP.x M t d z := by
  rw [ratio,map_div₀,pack_eq A C hn hk ht hz ht' hz',pack_eq A C hn hk ht hd ht' hd']
  exact mul_div_mul_left _ _ (div_ne_zero (rest_ne C ht) (pow_ne_zero _ (sub_ne_zero.mpr A.D.hd)))

omit [Fintype J] in
private theorem perm (hc : Nat.Coprime q N) (hn : ∀j:J, N • j=0) :
    Function.Bijective (fun j:J => q • j) := by
  obtain ⟨r,s,h₀⟩ := hc.isCoprime
  have he : ∀j:J, r • (q • j)=j := by
    intro j
    have he' := congrArg (fun z:ℤ => z • j) h₀
    simpa only [add_smul,mul_smul,natCast_zsmul,hn,smul_zero,add_zero,one_smul] using he'
  constructor
  · intro u v h
    exact (he u).symm.trans ((congrArg (fun a : J => r • a) h).trans (he v))
  exact fun j => ⟨r • j,(smul_comm q r j).trans (he j)⟩

private theorem half_fixed (ho : Odd q) (hz : z+z∈M.lattice) : q • z-z∈M.lattice := by
  obtain ⟨r,hr⟩ := ho
  rw [show q • z-z=r • (z+z) by rw [hr,add_smul,mul_comm 2 r,mul_smul,two_smul,
    one_smul,add_sub_cancel_right]]
  exact M.lattice.toAddSubgroup.nsmul_mem hz r

private theorem half_mul (hz : z+z∈M.lattice) (q : ℕ) : q • z+q • z∈M.lattice := by
  rw [←smul_add]
  exact M.lattice.toAddSubgroup.nsmul_mem hz q

private theorem half_ne (ho : Odd q) (hz : z+z∈M.lattice) (hz' : z∉M.lattice) :
    q • z∉M.lattice := by
  intro he
  exact hz' (by simpa only [sub_sub_cancel] using M.lattice.sub_mem he (half_fixed ho hz))

theorem pack_transform (hg : Scalar A g q) (hp : q.Prime) (ho : Odd q) (hq : ¬q∣N)
    (hn : 0<N) (hk : ∀w∈M.lattice, N • w∈L.lattice) (hj : ∀j:J, N • j=0)
    (ht : t∉M.lattice) (hz : z∉M.lattice) (ht' : t+t∈M.lattice) (hz' : z+z∈M.lattice) :
    g (pack A C t z)=pack A C (q • t) (q • z) := by
  have h2 : ¬q∣2*N := hp.coprime_iff_not_dvd.mp
    ((Nat.coprime_two_left.mpr ho).symm.mul_right (hp.coprime_iff_not_dvd.mpr hq))
  let e : J ≃ J := Equiv.ofBijective _ (perm (hp.coprime_iff_not_dvd.mpr hq) hj)
  rw [pack,map_prod,pack]
  refine Eq.trans ?_ (e.prod_comp (fun j : J => liftX A (q • z+C.rep j)-liftX A (q • t)))
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_sub,scalar_x A hg (fun h => ht (C.le h)) (killed hk ht') (by omega) h2
    (fun h => half_ne ho ht' ht (C.le h)) (killed hk (half_mul ht' q)) (by rw [sub_self];exact L.lattice.zero_mem)]
  congr 1
  apply scalar_x A hg (outside C hz j) (killed_add C hk hz' j) (by omega) h2
    (outside C (half_ne ho hz' hz) (e j)) (killed_add C hk (half_mul hz' q) (e j))
  rw [smul_add,add_sub_add_left_eq_sub]
  exact C.nrep _ _

include C in
theorem lambda_fixed (hg : Scalar A g q) (hp : q.Prime) (ho : Odd q) (hq : ¬q∣N)
    (hn : 0<N) (hk : ∀w∈M.lattice, N • w∈L.lattice) (hj : ∀j:J, N • j=0)
    (B : WP.Mark M t d) :
    ∃ u : AA, ιc u = WP.lam M t d ∧ g u=u := by
  have he := ratio_eq A C hn hk B.na B.nb B.nc B.ta B.tb B.tc
  refine ⟨ratio A C t d (t+d),he.trans B.lam_x.symm,ιc.injective ?_⟩
  rw [he,ratio,map_div₀,
    pack_transform A C hg hp ho hq hn hk hj B.na B.nc B.ta B.tc,
    pack_transform A C hg hp ho hq hn hk hj B.na B.nb B.ta B.tb]
  have h := ratio_eq A C hn hk (half_ne ho B.ta B.na) (half_ne ho B.tb B.nb)
    (half_ne ho B.tc B.nc) (half_mul B.ta q) (half_mul B.tb q) (half_mul B.tc q)
  rw [ratio] at h
  rw [h,WP.x,WP.x,WP.eq_of_period M (half_fixed ho B.ta),
    WP.eq_of_period M (half_fixed ho B.tb),WP.eq_of_period M (half_fixed ho B.tc)]

theorem descend (hg : Scalar A g q) (hp : q.Prime) (ho : Odd q) (hq : ¬q∣N)
    (hn : 0<N) (hL : L.lattice ≤ M.lattice)
    (hk : ∀w∈M.lattice, N • w∈L.lattice) :
    ∃ u : AA, ιc u=(cusp M.lattice.toAddSubgroup)⁻¹ ∧ g u=u := by
  obtain ⟨J,hJ,hf,hk',⟨C⟩⟩ := finite_cover A hL hn (fun u => hk _ u.2)
  let _ : AddCommGroup J := hJ
  let _ : Fintype J := Fintype.ofFinite _
  obtain ⟨u,hu,he⟩ := lambda_fixed A C hg hp ho hq hn hk hk' (WP.standard M)
  obtain ⟨H⟩ := ReciprocalSums.ComplexMultiplication.Analytic.Mark.exists_of_periods (WP.standard M).na (WP.standard M).nb
    (WP.standard M).ta (WP.standard M).tb (WP.standard M).ba
  let B : ReciprocalSums.ComplexMultiplication.Analytic.Frame ιc M (M.ω₁/2) (M.ω₂/2) := ⟨H,u,hu⟩
  refine ⟨jr u,?_,by rw [jr_map,he]⟩
  rw [←jr_cusp B,map_inv₀,inv_inv]

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair
end

/-! Scalar Frobenius on one fixed horizontal source suffices for
both j-invariants at every Henselian depth. No isogenous sublattice
is separately included in the list of avoided characteristics. -/
set_option autoImplicit false
set_option maxHeartbeats 980000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair
open Tate Velu UpperHalfPlane Return Return.Landing
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.ComplexMultiplication.Analytic
open scoped Classical nonZeroDivisors
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
variable {A : Type} [CommRing A] {p N n q q₀ : ℕ} {f : Form p N}
    {o : Oriented A f} {e : A →+* ℤ_[2]} {π : A →+* ZMod N}
    {H : AddSubgroup A} {ιc : AA →+* ℂ} {g : AA →+* AA}
    {a b : ℂ} {z : ℍ} {K : ℕ}

theorem Shape.divided (hz : Shape o H z) {c:ℂ} (hc : c≠0) :
    Nonempty (Chart (scale c (H.map o.i.toAddMonoidHom))) := by
  obtain ⟨t,ht,h⟩ := hz
  refine ⟨⟨c*t,z,mul_ne_zero hc ht,fun y => ⟨?_,?_⟩⟩⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨i,j,rfl⟩ := (h x).mp hx
    exact ⟨i,j,(mul_assoc c t _).symm⟩
  rintro ⟨i,j,rfl⟩
  exact ⟨_,(h _).mpr ⟨i,j,rfl⟩,(mul_assoc c t _).symm⟩

variable [IsDedekindDomain A] [Ring.HasFiniteQuotients A] [Fact p.Prime]
    {I : (Ideal A)⁰}

theorem horizontal (E:ReciprocalSums.ComplexMultiplication.Analytic.Frame ιc (Lambda.lat o I) a b) (hg : Scalar E g q)
    (hp : q.Prime) (ho : Odd q) (hq : ¬q∣K) (hn : 0<K)
    (hI : H≤I.val.toAddSubgroup) (hK : ∀x∈I.val, (K:A)*x ∈ H)
    (hz : Shape o H z) :
    g (Function.invFun ιc ((cusp (H.map o.i.toAddMonoidHom))⁻¹))=
      Function.invFun ιc ((cusp (H.map o.i.toAddMonoidHom))⁻¹) := by
  have hc : (K:ℂ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
  obtain ⟨C⟩ := hz.divided (inv_ne_zero hc)
  have hL : (Lambda.lat o I).lattice ≤ C.pair.lattice := by
    intro x hx
    rw [C.pair_mem]
    obtain ⟨y,hy,rfl⟩ := (Lambda.lat_iff o I x).mp hx
    refine ⟨o.i ((K:A)*y),⟨_,hK y hy,rfl⟩,?_⟩
    change (K:ℂ)⁻¹*o.i ((K:A)*y)=o.i y
    rw [map_mul,map_natCast,inv_mul_cancel_left₀ hc]
  have hk : ∀w∈C.pair.lattice, K • w∈(Lambda.lat o I).lattice := by
    intro w hw
    rw [C.pair_mem] at hw
    obtain ⟨_,⟨x,hx,rfl⟩,rfl⟩ := hw
    rw [Lambda.lat_iff]
    refine ⟨x,hI hx,?_⟩
    change o.i x=K • ((K:ℂ)⁻¹ * o.i x)
    rw [nsmul_eq_mul,mul_inv_cancel_left₀ hc]
  obtain ⟨u,hu,he⟩ := descend E hg hp ho hq hn hL hk
  rw [show C.pair.lattice.toAddSubgroup=scale (K:ℂ)⁻¹ (H.map o.i.toAddMonoidHom)
    from AddSubgroup.ext C.pair_mem,cusp_scale _ (inv_ne_zero hc)] at hu
  rw [←hu,Function.leftInverse_invFun ιc.injective u]
  exact he

variable [NeZero N] [Fintype (ClassGroup A)] [CharZero A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]

theorem fixed_both (S : DyadicAt p π) (hN : 1<N) (hd : 2∣N)
    (ho : p%8=7) (hfans : Fans π)
    (D : Fibre S.e o (n+1)) (R : Reps A N q₀) (j : Disk A (n+1))
    (E : ReciprocalSums.ComplexMultiplication.Analytic.Frame ιc (Lambda.lat o (R.rep j.1)) a b)
    (hg : Scalar E g q) (hp : q.Prime) (hod : Odd q) (hq : ¬q∣N) :
    g ∘ liftJ ιc (D.genuine π R j)=liftJ ιc (D.genuine π R j) := by
  let I := R.rep j.1
  let H := D.orbit I.val j.2
  let d : ℕ := N*2^(n+1+2)
  have hn : 0<d := Nat.mul_pos (NeZero.pos N) (by positivity)
  have hn' : ¬q∣d := hp.coprime_iff_not_dvd.mp
    ((hp.coprime_iff_not_dvd.mpr hq).mul_right ((Nat.coprime_two_left.mpr hod).symm.pow_right _))
  have hI : H ≤ I.val.toAddSubgroup := fun x hx => ((D.mem_left x _).mp hx).1
  have hK : ∀x∈I.val, (d:A)*x∈level π H := by
    intro x hx
    change (↑(N*2^(n+1+2):ℕ):A)*x∈level π H
    rw [Nat.cast_mul,mul_assoc]
    constructor
    · rw [←nsmul_eq_mul]
      exact H.nsmul_mem (D.conductor_mem hx j.2) _
    change π ((N:A)*((↑(2^(n+1+2):ℕ):A)*x))=0
    rw [map_mul,map_natCast,ZMod.natCast_self,zero_mul]
  obtain ⟨y,v,hf⟩ := fits D (J:=I) ho hd (R.hN _) hfans j.2
  let z : ℍ := ⟨_,upper hf.pos⟩
  have hw := det_ne hf.pos
  have hx : o.i y=o.i (2*v)*(z:ℂ) := (mul_div_cancel₀ _ hw).symm
  have hx' : o.i ((N:A)*y) = o.i (2*v)*(otherZ hN z:ℂ) := by
    change _=o.i (2*v)*((N:ℂ)*z)
    rw [map_mul,map_natCast,hx];ring
  have h₀ := horizontal E hg hp hod hn' hn hI (fun x hx => (hK x hx).1) (hf.H.shape hw hx)
  have h₁ := horizontal E hg hp hod hn' hn (H:=level π H) (fun _ hx => hI hx.1) hK (hf.L.shape hw hx')
  funext i
  fin_cases i
  · exact h₀
  exact h₁

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair
end

/-! A single finite list of horizontal periods is enough.
At every larger inert prime, square Frobenius fixes the whole actual
dyadic tower, all the selected target points, and all the integral
deletions, irrespective of the orientations of the Galois signs. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair
open Tate Velu UpperHalfPlane Return Return.Landing
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.ComplexMultiplication.Analytic
open ReciprocalSums.EllipticCurves.CM.RealSlope WeierstrassCurve
open scoped Classical nonZeroDivisors
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic

variable {g : GI} {m : ℚ} {P : PairClass} {ιc : AA →+* ℂ}

theorem fixed_value (M : Model) (m : ℚ)
    (hg : g.toRingHom ∘ liftJ ιc P=liftJ ιc P) :
    act m g (read ιc M m P)=read ιc M m P := by
  by_cases hv : (leg (ι ℚ m)).Nonsingular (coords M (liftJ ιc P))
  · have he := (project_map g.toRingHom (g.commutes m) hv).2
    rw [coords_map,hg] at he
    exact he.symm
  rw [read,toPoint,Projective.Point.toAffine_of_singular hv]
  rfl

variable {A : Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    {p N n q q₀ : ℕ} {f : Form p N} {o : Oriented A f} {π : A →+* ZMod N}

omit [Fintype (ClassGroup A)] in
theorem fixed_operation (Y : Disk A (n+1) → Geom m) (hy : ∀d, act m g (Y d)=Y d)
    (τ : ℕ → Disk A (n+1) ≃ Disk A (n+1)) (b : ℕ → ℤ)
    (s : List ℕ) (j : Disk A (n+1)) :
    act m g (Tube.changePoints τ b Y s j)=Tube.changePoints τ b Y s j := by
  let f := pointHom g.toRingHom (g.commutes m)
  change f (Tube.changePoints τ b Y s j)=Tube.changePoints τ b Y s j
  change ∀d, f (Y d)=Y d at hy
  induction s generalizing j with
  | nil => rw [Tube.changePoints,map_sub,hy,hy]
  | cons r s ih => rw [Tube.changePoints,map_sub,map_nsmul,map_zsmul,ih,ih]

variable [NeZero N] [CharZero A] [Ring.HasFiniteQuotients A] [Fact p.Prime]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]

theorem whole_tower (o : Oriented A f) (S : DyadicAt p π) (R : Reps A N q₀)
    (hN : 1<N) (hd : 2∣N) (ho : p%8=7) (hfans : Fans π) (ιc:AA →+* ℂ)
    (hm:m≠0) (hl:m≠1) :
    ∃ B:ℕ, 2≤B ∧ N≤B ∧ ∀q:ℕ,B<q→∀[Fact q.Prime],¬IsSquare (-(p:ZMod q))→
      ∀(k:Type)[Field k][CharP k q][IsAlgClosed k] (ρ:ZI→+*k) (g : GI),
      Residual q g ρ → ReciprocalSums.EllipticCurves.CM.Clean ρ (ι ℚ m) ∧
      ∀ {n:ℕ} (D:Fibre S.e o (n+1))
        (τ:ℕ → Disk A (n+1) ≃ Disk A (n+1)) (M:Model)
        (b:ℕ→ℤ) (s:List ℕ) (j:Disk A (n+1)),
        act m (g^2) (Tube.changePoints τ b (read ιc M m ∘ D.genuine π R) s j) =
          Tube.changePoints τ b (read ιc M m ∘ D.genuine π R) s j := by
  choose a b _ha _hb hc hd' using fun i => Lambda.turn (o:=o) (S:=S) ho (R.rep i)
  let E := fun i => Classical.choice (realize ιc (hc i) (hd' i))
  let F := Finset.univ.image (fun i => (E i).μ)
  obtain ⟨B,hB,h⟩ := avoid_all (insert (ι ℚ m) F)
  refine ⟨B+N,by omega,by omega,?_⟩
  intro q hq hqp hi k _ _ _ ρ g hg
  have h₂ : 2<q := by omega
  have hn : ¬q∣N := fun hv => hq.not_ge ((Nat.le_of_dvd (by omega) hv).trans (by omega))
  have hc' := h q (by omega) k ρ
  refine ⟨(hc' _ (Finset.mem_insert_self ..) ((map_ne_zero_iff _ (ι ℚ).injective).mpr hm)
    ((map_ne_one_iff _ (ι ℚ).injective).mpr hl)).1,?_⟩
  intro n D τ M L s j
  refine fixed_operation (read ιc M m ∘ D.genuine π R) ?_ τ L s j
  intro d
  refine fixed_value M m ?_
  let I := R.rep d.1
  have hI (z:ℂ) (hz:z∈(Lambda.lat o I).lattice) :
      (↑(1:ℕ):ℂ)*f.w*z∈(Lambda.lat o I).lattice := by
    rw [Nat.cast_one,one_mul,Lambda.lat_iff]
    obtain ⟨x,hx,rfl⟩ := (Lambda.lat_iff o I z).mp hz
    refine ⟨o.root*x,I.val.mul_mem_left _ hx,?_⟩
    change o.i (o.root*x)=f.w*o.i x
    rw [map_mul,o.at_root]
  have hβ := hc' (E d.1).μ (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ (Finset.mem_univ d.1))) (E d.1).nz (E d.1).no
  have hS : Scalar (E d.1) (g^2).toRingHom q :=
    ((E d.1).square_x h₂ hβ hg f.discr f.quadratic hI hi (by simpa using hqp.out.ne_one)).2
  exact fixed_both S hN hd ho hfans D R d (E d.1) hS hqp.out
    (hqp.out.odd_of_ne_two (by omega)) hn

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair
end

/-! Two actual, independent inert places, chosen after the
finite horizontal data and BEFORE any dyadic depth. This removes the
order from the quantifiers in all_large. It does not turn an individual
non-torsion point into a nonzero sum over an odd class group, or produce
a rational point or the modularity of an elliptic curve. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair
open Tate Velu UpperHalfPlane Return Return.Landing QSeries
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.CM.RealSlope
open scoped Classical nonZeroDivisors
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic

theorem fresh_inert {p:ℕ} [Fact p.Prime] (h7:p%8=7) (B:ℕ) :
    ∃ q:ℕ,q.Prime ∧ B<q ∧ 2<q ∧ ¬IsSquare (-(p:ZMod q)) := by
  obtain ⟨q,hq,hqp,h⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    (show IsUnit (-1:ZMod p) from isUnit_one.neg) (2+B)
  let : Fact q.Prime := ⟨hqp⟩
  have hp₃ : p%4=3 := by omega
  have ht : q≠2 := by omega
  have he : legendreSym p (q:ℤ)= -1 := by
    apply (legendreSym.eq_neg_one_iff' p (a:=q)).mpr
    rw [h,ZMod.exists_sq_eq_neg_one_iff]
    exact not_not.mpr hp₃
  have hs : ((-1:ℤ)^(q/2))^2 = 1 := by
    rw [←pow_mul,mul_comm (q/2) 2,pow_mul,neg_one_sq,one_pow]
  have ha : legendreSym q (-(p:ℤ))= -1 := by
    rw [legendreSym.at_neg ht,
      legendreSym.quadratic_reciprocity' (by omega : p≠2) ht, pow_mul,
      ZMod.neg_one_pow_div_two_of_three_mod_four hp₃, he,
      ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp (hqp.odd_of_ne_two ht)),
      ←mul_assoc,←pow_two,hs,one_mul]
  refine ⟨q,hqp,by omega,by omega,?_⟩
  simpa only [Int.cast_neg,Int.cast_natCast] using (legendreSym.eq_neg_one_iff q).mp ha

theorem lift_auxiliary (q:ℕ) [Fact q.Prime] :
    ∃ (k:Type)(_h:Field k)(_c:CharP k q)(_a:IsAlgClosed k)(ρ:ZI→+*k) (g:GI),
      Residual q g ρ := by
  obtain ⟨Q,hQ,hc⟩ := prime_above (Fact.out:q.Prime)
  obtain ⟨g,hg⟩ := abs_frob_at (p:=q) Q
  have he : AbsoluteFrob q g := ⟨Q,hQ,hc,hg⟩
  obtain ⟨k,hk,hc,ha,ρ,hρ⟩ := choose_place he
  exact ⟨k,hk,hc,ha,ρ,g,hρ⟩

variable {A : Type} [CommRing A] {p N q₀ : ℕ} {f : Form p N}
    {π : A →+* ZMod N} {m δ : ℚ} {b : ℕ → ℤ}
    {L : PeriodPair} {α β : ℂ}
    [NeZero N] [IsDedekindDomain A] [CharZero A] [Ring.HasFiniteQuotients A]
    [Fintype (ClassGroup A)] [Fact p.Prime]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]

theorem non_torsion (o : Oriented A f) (S : DyadicAt p π)
    (hN : 1<N) (hd : 2∣N) (ho : p%8=7)
    (hfans : Fans π) (hu : ∀x:A, IsUnit x → x=1 ∨ x= -1)
    (E : ReciprocalSums.ComplexMultiplication.Analytic.Mark L α β) (he : WP.lam L α β=(m:ℂ))
    (hm : m≠0) (hl : m≠1) (hb : Allow N b)
    (hδ : δ≠0) (hp : Modular (m:=m) E N b δ) :
    ∃ M : Model, Param M m hN b (periodMap E he) ((δ:ℂ)/E.r) ∧
      ∀ {q₀:ℕ} (R:Reps A N q₀) (ιc:AA →+* ℂ), ∃ b₀:ℕ, ∀ n:ℕ, b₀≤n →
      ∀ (D:Fibre S.e o (n+1)) (τ:ℕ → Disk A (n+1) ≃ Disk A (n+1)), Acts D π R τ →
      ∀ j:Disk A (n+1),
      ¬ IsOfFinAddOrder (Tube.changePoints τ b (read ιc M m ∘ D.genuine π R)
        (tame N).toList j) := by
  obtain ⟨M,hM,hn⟩ := all_large o S hN hd ho hfans hu E he hm hl hb hδ hp
  refine ⟨M,hM,?_⟩
  intro q₀ R ιc
  obtain ⟨B,_,_,H⟩ := whole_tower o S R hN hd ho hfans ιc hm hl
  obtain ⟨q,hq,hqB,h2q,hi⟩ := fresh_inert ho B
  obtain ⟨r,hr,hrq,h2r,hj⟩ := fresh_inert ho q
  let : Fact q.Prime := ⟨hq⟩
  let : Fact r.Prime := ⟨hr⟩
  obtain ⟨k,hk,ck,ak,ρ,g,hg⟩ := lift_auxiliary q
  obtain ⟨k',hk',ck',ak',ρ',g',hg'⟩ := lift_auxiliary r
  obtain ⟨hclean,hfix⟩ := H q hqB hi k ρ g hg
  obtain ⟨hclean',hfix'⟩ := H r (hqB.trans hrq) hj k' ρ' g' hg'
  obtain ⟨b₀,h₀⟩ := hn (cap q*cap r) (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  refine ⟨b₀,?_⟩
  intro n hn D τ hτ j ht
  exact h₀ n hn D R τ hτ ιc j (two_caps h2q h2r hrq.ne hclean hclean' hg hg'
    (hfix D τ M b _ j) (hfix' D τ M b _ j) ht)

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair
end
