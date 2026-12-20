import ReciprocalSums.CMForms.CMReversal
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Algebra.Algebra.Hom.Rat

/-! The action of an outer square on arbitrary CM sublattices:
first an integral norm calculation, including all imprimitive ideals.
There is no coprimality condition between the subgroup index and the norm. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray
open Tate Return Return.Landing ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.QuadraticOrders Ideal ReciprocalSums.ComplexMultiplication.Analytic.Transfer
open scoped Classical ComplexConjugate nonZeroDivisors

variable {A:Type} [CommRing A] {p N k d:ℕ} {f:Form p N}
  [Fact p.Prime] [IsDedekindDomain A] [CharZero A]
  [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
  {I J:Ideal A} {c:A}

theorem scalar_norm (o:Oriented A f) (z:A) :
    z*o.twin z = (absNorm (span {z} : Ideal A) : A) := by
  let r := 2*o.root+(f.b:A)
  have hr : r^2= -(p:A) := o.discr
  have ht : o.twin r= -r := by
    simp only [r,map_add,map_mul,map_ofNat,map_natCast,o.twin_root];ring
  have hp := (Fact.out:p.Prime)
  obtain ⟨b,_,hc,he⟩ := coordinates hp hr z
  have hd := congrArg o.twin hc
  simp only [map_add,map_mul,map_ofNat,map_intCast,ht] at hd
  have hn := congrArg (fun x:ℤ => (x:A)) he
  push_cast at hn
  have hu : (absNorm (span {z} : Ideal A) : A)=(Algebra.norm ℤ z:A) := by
    rw [absNorm_span_singleton,←Int.cast_natCast,Int.natAbs_of_nonneg (norm_nonneg hp hr z)]
  rw [hu]
  apply mul_left_cancel₀ (by norm_num : (4:A)≠0)
  calc
    4*(z*o.twin z)=(2*z)*(2*o.twin z) := by ring
    _ = _ := by
      rw [hc,hd]
      linear_combination hn - (b:A)^2 * hr

variable [Fintype (ClassGroup A)]

theorem ideal_norm (o:Oriented A f) (hj:J≠0) :
    J*(J.map o.twin)=span {(absNorm J:A)} := by
  obtain ⟨x,hx⟩ := power_generator hj
  let h := Fintype.card (ClassGroup A)
  have hh : h≠0 := Fintype.card_ne_zero
  have he : (J*(J.map o.twin))^h = (span {(absNorm J:A)} : Ideal A)^h := by
    have hx' : J^h=span {x} := hx
    rw [mul_pow,←Ideal.map_pow,hx',Ideal.map_span,Set.image_singleton,
      span_singleton_mul_span_singleton,scalar_norm,←hx',map_pow,Nat.cast_pow,
      span_singleton_pow]
  apply le_antisymm
  · rw [←Ideal.dvd_iff_le,←UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hh,he]
  · rw [←Ideal.dvd_iff_le,←UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hh,he]

omit [Fact p.Prime] [IsDedekindDomain A] [CharZero A]
  [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A] [Fintype (ClassGroup A)] in
theorem dual_generator (o:Oriented A f) (hc:Generator J k c) :
    Generator (J.map o.twin) k (o.twin c) := by
  refine ⟨Ideal.mem_map_of_mem _ hc.mem,?_⟩
  intro x hx
  have ht : o.twin x∈J := (reflect_ideal o J _).mp (by rw [o.twin_twin];exact hx)
  obtain ⟨a,y,hy,he⟩ := hc.full _ ht
  refine ⟨o.twin a,o.twin y,Ideal.mem_map_of_mem _ hy,?_⟩
  rw [←map_mul,←map_natCast o.twin,←map_mul,←map_add,←he,o.twin_twin]

theorem abs_nonzero (o:Oriented A f) (hj:J≠0) : absNorm J≠0 := by
  intro hz
  have h := ideal_norm o hj
  rw [hz,Nat.cast_zero,Ideal.span_singleton_eq_bot.mpr rfl,← Ideal.zero_eq_bot] at h
  have hh := (mul_eq_zero.mp h).resolve_left hj
  apply hj
  ext z
  rw [← reflect_ideal o J z,hh,Ideal.zero_eq_bot,Ideal.mem_bot,Ideal.mem_bot]
  exact ⟨fun h₀=>by rw [←o.twin_twin z,h₀,map_zero],fun h₀=>by rw [h₀,map_zero]⟩

theorem generator_norm (o:Oriented A f) (hj:J≠0)
    (hd:d=absNorm J) (hc:Generator J (k*d) c) :
    ∃u v:ℕ, c*o.twin c=(d:A)*u ∧ ∃t:A,(u:A)*v=1+(k:A)*t := by
  have hd' : (d:A)≠0 := by rw [hd];exact Nat.cast_ne_zero.mpr (abs_nonzero o hj)
  have hprod : J*(J.map o.twin)=span {(d:A)} := by rw [hd,ideal_norm o hj]
  have h : d∣absNorm (span {c}:Ideal A) := by
    rw [hd]
    exact map_dvd absNorm (Ideal.dvd_iff_le.mpr (J.span_singleton_le_iff_mem.mpr hc.mem))
  obtain ⟨u,hu⟩ := h
  have he : c*o.twin c=(d:A)*u := by rw [scalar_norm,hu,Nat.cast_mul]
  have hm : (d:A)∈J*(J.map o.twin) := by rw [hprod];exact subset_span (Set.mem_singleton _)
  obtain ⟨x,hx,y,_,hxy⟩ := hc.product _ hm
  obtain ⟨s,z,_,hz⟩ := (dual_generator o hc).full x hx
  have hi : (u:A)*s=1+(k:A)*(-(c*z+y)) := by
    apply mul_left_cancel₀ hd'
    rw [←mul_assoc,←he]
    rw [hz,Nat.cast_mul] at hxy
    linear_combination -hxy
  let w := -(c*z+y)
  have ht : (u:A)*o.twin s=1+(k:A)*o.twin w := by
    rw [←map_natCast o.twin u,←map_mul]
    rw [hi,map_add,map_one,map_mul,map_natCast]
  refine ⟨u,u*absNorm (span {s}:Ideal A),he,w+o.twin w+(k:A)*w*o.twin w,?_⟩
  rw [Nat.cast_mul,←scalar_norm o s]
  calc
    (u:A)*(u*(s*o.twin s))=((u:A)*s)*((u:A)*o.twin s) := by ring
    _ = _ := by rw [hi,ht]; dsimp [w];ring

section Any
variable {H V:AddSubgroup A}

def advance (c:A) (J:Ideal A) (k:ℕ) (H:AddSubgroup A) : AddSubgroup A :=
  scale c H ⊔ scale (k:A) J.toAddSubgroup

def starH (o:Oriented A f) (H:AddSubgroup A) : AddSubgroup A :=
  H.map o.twin.toAddMonoidHom

omit [Fact p.Prime] [IsDedekindDomain A] [CharZero A]
     [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A] [Fintype (ClassGroup A)] in
theorem step (H:AddSubgroup A) (J:Ideal A) (c:A) (k:ℕ) :
    Moves k c J H (advance c J k H) := by
  intro z
  rw [advance,AddSubgroup.mem_sup]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨x,hx,y,hy,rfl⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩

omit [Fact p.Prime] [IsDedekindDomain A] [CharZero A]
     [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A] [Fintype (ClassGroup A)] in
theorem stretch (hH:∀x:A,(k:A)*x∈H) (hc:Generator J (k*d) c) :
    Moves (k*d) c J H (advance c J k H) := by
  intro z
  rw [step H J c k z]
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    obtain ⟨a,b,hb,he⟩ := hc.full _ hy
    refine ⟨x+(k:A)*a,H.add_mem hx (hH a),(k:A)*b,J.mul_mem_left _ hb,?_⟩
    rw [he];ring
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨x,hx,(d:A)*y,J.mul_mem_left _ hy,by rw [Nat.cast_mul,mul_assoc]⟩

omit [Fact p.Prime] [IsDedekindDomain A] [CharZero A]
     [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A] [Fintype (ClassGroup A)] in
theorem star_step (o:Oriented A f) :
    Moves k (o.twin c) (J.map o.twin) (starH o H) (starH o (advance c J k H)) := by
  intro z
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨y,hy,w,hw,rfl⟩ := (step _ _ _ _ x).mp hx
    refine ⟨_,⟨y,hy,rfl⟩,o.twin w,Ideal.mem_map_of_mem _ hw,?_⟩
    change o.twin _=o.twin c*o.twin y+(k:A)*o.twin w
    rw [map_add,map_mul,map_mul,map_natCast]
  · rintro ⟨_,⟨y,hy,rfl⟩,w,hw,rfl⟩
    have hw' : o.twin w∈J := (reflect_ideal o J _).mp (by rw [o.twin_twin];exact hw)
    refine ⟨_,(step _ _ _ _ _).mpr ⟨y,hy,o.twin w,hw',rfl⟩,?_⟩
    change o.twin (c*y+(k:A)*o.twin w)=o.twin c*o.twin y+(k:A)*w
    rw [map_add,map_mul,map_mul,map_natCast,o.twin_twin]

omit [Fact p.Prime] [IsDedekindDomain A] [CharZero A]
     [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A] [Fintype (ClassGroup A)] in
theorem star_good (o:Oriented A f) (hH:∀x:A,(k:A)*x∈H) (x:A) :
    (k:A)*x∈starH o H := by
  refine ⟨_,hH (o.twin x),?_⟩
  change o.twin _=_
  rw [map_mul,map_natCast,o.twin_twin]

theorem double_move (o:Oriented A f) (hj:J≠0)
    (hd:d=absNorm J) (hc:Generator J (k*d) c)
    (hH:∀x:A,(k:A)*x∈H) :
    Moves (k*d) c J (starH o (advance c J k H)) (scale (d:A) (starH o H)) := by
  obtain ⟨u,v,he,t,ht⟩ := generator_norm o hj hd hc
  have hprod : J*(J.map o.twin)=span {(d:A)} := by rw [hd,ideal_norm o hj]
  have hh := star_good o hH
  intro z
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hy : (d:A)*(-(t*x))∈J*(J.map o.twin) := by
      rw [hprod];exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    obtain ⟨a,ha,b,hb,h⟩ := hc.product _ hy
    have hv : (v:A)*x∈starH o H := by rw [←nsmul_eq_mul];exact AddSubgroup.nsmul_mem _ hx _
    refine ⟨_,(star_step o (H:=H) (J:=J) (c:=c) (k:=k) _).mpr ⟨_,hv,a,ha,rfl⟩,
      (k:A)*b,J.mul_mem_left _ hb,?_⟩
    change (d:A)*x = c*(o.twin c*((v:A)*x)+(k:A)*a)+((k*d:ℕ):A)*((k:A)*b)
    linear_combination -(v:A)*x*he -(d:A)*x*ht + (k:A)*h
  · rintro ⟨x,hx,y,_,rfl⟩
    obtain ⟨w,hw,a,ha,rfl⟩ := (star_step o (H:=H) (J:=J) (k:=k) (c:=c) _).mp hx
    have haz : c*a∈span {(d:A)} := by rw [←hprod];exact Ideal.mul_mem_mul hc.mem ha
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp haz
    have hw' : (u:A)*w∈starH o H := by rw [←nsmul_eq_mul];exact AddSubgroup.nsmul_mem _ hw _
    refine ⟨_,(starH o H).add_mem hw' (hh (b+y)),?_⟩
    change (d:A)*((u:A)*w+(k:A)*(b+y))=c*(o.twin c*w+(k:A)*a)+((k*d:ℕ):A)*y
    rw [Nat.cast_mul]
    linear_combination -w*he - (k:A)*hb

end Any


end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray
end

/-! Every outer square fixes the true j-values.  We
use one action on the lattice and the conjugate of its image,
both at a single modulus.  This does not require the subgroup
to be a CM-order ideal; all integral levels (even or not) apply. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray
open Tate Return Return.Landing ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Analytic.Transfer
open scoped Classical ComplexConjugate nonZeroDivisors
variable {A:Type} [CommRing A] {p N k n q:ℕ} {f:Form p N} {o:Oriented A f}
    {e:A→+*ℤ_[2]} {π:A→+*ZMod N} {H:AddSubgroup A}
    {χ:Quad ℚ} {L:PeriodPair} {a b:ℂ} {ιc:AA→+*ℂ} {γ:Γ ℚ}

theorem star_cusp [Fact p.Prime] (o:Oriented A f) (H:AddSubgroup A)
    (hk:0<k) (hH:∀x:A,(k:A)*x∈H) :
    conj (cusp (H.map o.i.toAddMonoidHom))=
      cusp ((starH o H).map o.i.toAddMonoidHom) := by
  obtain ⟨L,hL⟩ := Distinguish.chart_subgroup o H hk hH
  obtain ⟨M,hM⟩ := Distinguish.chart_subgroup o (starH o H) hk (star_good o hH)
  rw [←hL,←hM]
  apply reflect_period
  intro z
  change z∈L.lattice.toAddSubgroup ↔ conj z∈M.lattice.toAddSubgroup
  rw [hL,hM]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨o.twin x,⟨x,hx,rfl⟩,reflect_embed o x⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,he⟩
    change o.i (o.twin x)=conj z at he
    rw [reflect_embed] at he
    exact ⟨x,hx,(starRingEnd ℂ).injective he⟩

theorem real_at (ιc:AA→+*ℂ) :
    ∃τ:Γ ℚ, RealConj τ ∧ (∀x:AA,ιc (τ x)=conj (ιc x)) := by
  let e : Ω ℚ →ₐ[ℚ] ℂ := ιc.toRatAlgHom
  let _ : Algebra (Ω ℚ) ℂ := e.toAlgebra
  let τ := (Complex.conjAe.restrictScalars ℚ).restrictNormal (Ω ℚ)
  have he (z : Ω ℚ) : e (τ z)=conj (e z) :=
    AlgEquiv.restrictNormal_commutes (Complex.conjAe.restrictScalars ℚ) (Ω ℚ) z
  exact ⟨τ,⟨e,he⟩,he⟩

variable [Fact p.Prime] [IsDedekindDomain A] [CharZero A]
  [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A] [Fintype (ClassGroup A)]

theorem square_j (h:Principal o L) (B:ReciprocalSums.ComplexMultiplication.Analytic.Frame ιc L a b) (hp:Odd p)
    (hχ:Cuts (-(p:ℚ)) χ) (hk:0<k) (hH:∀x:A,(k:A)*x∈H) (hγ:χ γ= -1) :
    (γ^2) (Function.invFun ιc ((cusp (H.map o.i.toAddMonoidHom))⁻¹))=
      Function.invFun ιc ((cusp (H.map o.i.toAddMonoidHom))⁻¹) := by
  obtain ⟨τ,hτ,hcτ⟩ := real_at ιc
  let g : cutGroup χ := ⟨τ⁻¹*γ,by
    change χ (τ⁻¹*γ)=1
    rw [map_mul,map_inv,hτ.outside (Fact.out:p.Prime).pos hχ,hγ,inv_mul_cancel]⟩
  have hg : γ=τ*g.val := by change γ=τ*(τ⁻¹*γ);group
  obtain ⟨R⟩ := motion h B hp hχ g
  obtain ⟨r⟩ := R.itself
  let J := R.integral
  let d := Ideal.absNorm J
  have hj : J≠0 := R.integral_ne
  have hd : 0<d := Nat.pos_of_ne_zero (abs_nonzero o hj)
  have hm := Nat.mul_pos hk hd
  obtain ⟨T⟩ := R.factor hm
  obtain ⟨c,hc,gen⟩ := r.generator T
  let U := advance c J k H
  have hH' (z:A) : ((k*d:ℕ):A)*z∈H := by rw [Nat.cast_mul,mul_assoc];exact hH _
  have hU (z:A) : ((k*d:ℕ):A)*z∈U := by
    apply (step H J c k _).mpr
    exact ⟨0,H.zero_mem,(d:A)*z,J.mul_mem_right _ (Ideal.absNorm_mem J),
       by rw [Nat.cast_mul,mul_zero,zero_add,mul_assoc]⟩
  obtain ⟨x,hx,hx'⟩ := transport_ideal T r hc hH' (stretch hH gen)
  obtain ⟨y,hy,hy'⟩ := transport_ideal T r hc (star_good o hU) (double_move o hj rfl gen hH)
  change ιc (g.val x)=(cusp (U.map o.i.toAddMonoidHom))⁻¹ at hx'
  change ιc (g.val y)=(cusp ((scale (d:A) (starH o H)).map o.i.toAddMonoidHom))⁻¹ at hy'
  have he : τ (g.val x)=y := by
    apply ιc.injective
    rw [hcτ,hx',map_inv₀,star_cusp o U hm hU,hy]
  have hv : g.val y=τ x := by
    apply ιc.injective
    have hne : o.i (d:A)≠0 := by rw [map_natCast];exact Nat.cast_ne_zero.mpr hd.ne'
    rw [hy',←scale_image,cusp_scale _ hne,hcτ,hx,map_inv₀,star_cusp o H hk hH]
  rw [←hx,Function.leftInverse_invFun ιc.injective x,pow_two,hg]
  change τ (g.val (τ (g.val x)))=x
  rw [he,hv,←AlgEquiv.mul_apply,←pow_two,hτ.order,AlgEquiv.one_apply]

variable [Ring.HasFiniteQuotients A] [NeZero N]

theorem square_pair (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (hk:0<k) (hH:∀x:A,(k:A)*x∈H)
    (hγ:χ γ= -1) :
    (γ^2).toRingHom ∘ liftJ ιc (point π o H)=liftJ ιc (point π o H) := by
  obtain ⟨L,a,b,h,⟨B⟩⟩ := principal_frame o S ho ιc
  have hp : Odd p := Nat.odd_iff.mpr (by omega)
  have hl (x:A) : ((N*k:ℕ):A)*x∈level π H := by
    rw [Nat.cast_mul,mul_assoc]
    constructor
    · rw [←nsmul_eq_mul];exact H.nsmul_mem (hH x) _
    change π ((N:A)*((k:A)*x))=0
    rw [map_mul,map_natCast,ZMod.natCast_self,zero_mul]
  funext i
  fin_cases i
  · exact square_j h B hp hχ hk hH hγ
  exact square_j h B hp hχ (Nat.mul_pos (NeZero.pos N) hk) hl hγ

theorem square_read (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (M:Model) (m:ℚ)
    (hk:0<k) (hH:∀x:A,(k:A)*x∈H) (hγ:χ γ= -1) :
    act m (γ^2) (read ιc M m (point π o H))=read ιc M m (point π o H) :=
  fixed_value M m (square_pair o S ho hχ ιc hk hH hγ)

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray
end
