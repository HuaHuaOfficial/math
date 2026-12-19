import ReciprocalSums.CMForms.CMAbelian
import ReciprocalSums.Descent.ComplexMultiplication.CMWeighted

/-! Turn the receiving lattice into a specified integral
ideal. Keep the actual generator modulo the denominator, which will
determine *both* CM orientations and the level arrow. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace ReciprocalSums.ComplexMultiplication.Analytic.Transfer
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.EllipticCurves.Center.Receiver.CM
open ReciprocalSums.ComplexMultiplication.Norm ReciprocalSums.Selmer ReciprocalSums.Frobenius PeriodPair ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return
open scoped Classical nonZeroDivisors
variable {L P Q : PeriodPair} {a b : ℂ}
    {ι₀ η : AA →+* ℂ} {p N k n : ℕ} {χ : Quad ℚ}
    {A : Type} [CommRing A] {f:Form p N} {o:Oriented A f}
    {h:Principal o L} {B:Frame ι₀ L a b}
    {R:Motion h B η} {T:R.Factor k}

namespace Motion

def integral (R:Motion h B η) : Ideal A where
  carrier := {x | ∃z∈R.P.lattice,o.i x=(R.n:ℂ)*z}
  zero_mem' := ⟨0,R.P.lattice.zero_mem,by rw [map_zero,mul_zero]⟩
  add_mem' := by
    rintro x y ⟨z,hz,he⟩ ⟨w,hw,hg⟩
    exact ⟨z+w,R.P.lattice.add_mem hz hw, by rw [map_add,he,hg,mul_add]⟩
  smul_mem' := by
    rintro r x ⟨z,hz,he⟩
    exact ⟨_,R.stable r z hz,by rw [smul_eq_mul,map_mul,he,mul_left_comm]⟩

theorem integral_ne [CharZero A] (R:Motion h B η) : R.integral≠0 := by
  have ht : (R.n:A)∈R.integral := ⟨1,R.one,by rw [map_natCast,mul_one]⟩
  intro he
  rw [he] at ht
  exact (Nat.cast_ne_zero.mpr R.pos.ne' : (R.n:A)≠0) ht

structure PlaceAt (R:Motion h B η) (J:Ideal A) where
  scale : ℂ
  ne : scale≠0
  cover : ∀z:ℂ,z∈R.P.lattice ↔ ∃x∈J,o.i x=scale*z

theorem itself (R:Motion h B η) : Nonempty (R.PlaceAt R.integral) := by
  have hn : (R.n:ℂ)≠0 := Nat.cast_ne_zero.mpr R.pos.ne'
  refine ⟨R.n,hn,fun z => ⟨?_,?_⟩⟩
  · intro hz
    obtain ⟨x,hx⟩ := (h _).mp (R.bound z hz)
    rw [nsmul_eq_mul] at hx
    exact ⟨x,⟨z,hz,hx⟩,hx⟩
  · rintro ⟨x,⟨w,hw,he⟩,hf⟩
    exact (mul_left_cancel₀ hn (he.symm.trans hf)) ▸ hw

theorem PlaceAt.pass {J K:Ideal A} (s:R.PlaceAt J)
    {u v:A} (hu:u≠0) (hv:v≠0)
    (he:Ideal.span {u}*J=Ideal.span {v}*K) : Nonempty (R.PlaceAt K) := by
  have hu' : o.i u≠0 := (map_ne_zero_iff _ o.inj).mpr hu
  have hv' : o.i v≠0 := (map_ne_zero_iff _ o.inj).mpr hv
  refine ⟨o.i u*s.scale/o.i v,div_ne_zero (mul_ne_zero hu' s.ne) hv',?_⟩
  intro z
  rw [s.cover]
  constructor
  · rintro ⟨x,hx,hx'⟩
    have hh : u*x ∈ Ideal.span {v}*K := by
      rw [←he];exact Ideal.mem_span_singleton_mul.mpr ⟨x,hx,rfl⟩
    obtain ⟨y,hy,hy'⟩ := Ideal.mem_span_singleton_mul.mp hh
    refine ⟨y,hy,?_⟩
    rw [div_mul_eq_mul_div,eq_div_iff hv',mul_comm (o.i y),←map_mul,hy',map_mul,hx',mul_assoc]
  · rintro ⟨y,hy,hy'⟩
    have hh : v*y ∈ Ideal.span {u}*J := by
      rw [he];exact Ideal.mem_span_singleton_mul.mpr ⟨y,hy,rfl⟩
    obtain ⟨x,hx,hx'⟩ := Ideal.mem_span_singleton_mul.mp hh
    refine ⟨x,hx,?_⟩
    apply mul_left_cancel₀ hu'
    rw [←map_mul,hx',map_mul,hy',←mul_assoc,mul_div_cancel₀ _ hv',mul_assoc]

theorem normalize_at [IsDedekindDomain A] [CharZero A] (R:Motion h B η)
    (S:Reps A N n) :
    ∃ j:ClassGroup A,Nonempty (R.PlaceAt (S.rep j).val) := by
  let I : (Ideal A)⁰ := ⟨R.integral,mem_nonZeroDivisors_of_ne_zero R.integral_ne⟩
  let j := ClassGroup.mk0 I
  have hclass : ClassGroup.mk0 I=ClassGroup.mk0 (S.rep j) := (S.at_class j).symm
  obtain ⟨_,_,hu,hv,he⟩ := ClassGroup.mk0_eq_mk0_iff.mp hclass
  obtain ⟨s⟩ := R.itself
  exact ⟨j,s.pass hu hv he⟩

end Motion

structure Generator (J:Ideal A) (k:ℕ) (c:A) : Prop where
  mem : c∈J
  full : ∀x∈J,∃u:A,∃y∈J,x=c*u+(k:A)*y

namespace Motion
variable {J:Ideal A} (S:R.PlaceAt J) (T:R.Factor k)

theorem PlaceAt.generator : ∃c:A,o.i c=S.scale*T.c ∧ Generator J k c := by
  obtain ⟨c,hc,he⟩ := (S.cover T.c).mp T.mem
  refine ⟨c,he,hc,?_⟩
  intro x hx
  let z := o.i x/S.scale
  have hz : z∈R.P.lattice :=
    (S.cover z).mpr ⟨x,hx,(mul_div_cancel₀ _ S.ne).symm⟩
  obtain ⟨u,w,hw,hr⟩ := T.span z hz
  obtain ⟨y,hy,hy'⟩ := (S.cover w).mp hw
  refine ⟨u,y,hy,o.inj ?_⟩
  have eq : o.i x=S.scale*z := (mul_div_cancel₀ _ S.ne).symm
  rw [map_add,map_mul,map_mul,map_natCast,he,hy',eq,hr,nsmul_eq_mul];ring

end Motion

/-- Subgroup after multiplying the selected lift, before normalization
of its resulting ideal class. Not assumed stable under A. -/
def Moves (k:ℕ) (c:A) (J:Ideal A) (H U:AddSubgroup A) : Prop :=
  ∀z:A,z∈U ↔ ∃x∈H,∃y∈J,z=c*x+(k:A)*y

variable {H U:AddSubgroup A} {J:Ideal A} {c:A}

theorem Passed.recover (s:Passed T P Q) (r:R.PlaceAt J) (hc:o.i c=r.scale*T.c)
    (hP:∀z:ℂ,z∈P.lattice ↔ ∃x∈H,o.i x=(k:ℂ)*z) (hv:Moves k c J H U) :
    scale ((k:ℂ)*r.scale) Q.lattice.toAddSubgroup = U.map o.i.toAddMonoidHom := by
  have hk : (k:ℂ)≠0 := Nat.cast_ne_zero.mpr T.pos.ne'
  apply AddSubgroup.ext
  intro z
  constructor
  · rintro ⟨v,hv',rfl⟩
    obtain ⟨t,ht,hw⟩ := (s.law _).mp hv'
    obtain ⟨x,hx,hx'⟩ := (hP t).mp ht
    obtain ⟨y,hy,hy'⟩ := (r.cover _).mp hw
    refine ⟨_,(hv (c*x+(k:A)*y)).mpr ⟨x,hx,y,hy,rfl⟩,?_⟩
    change o.i (c*x+(k:A)*y)=(k:ℂ)*r.scale*v
    rw [map_add,map_mul,map_mul,map_natCast,hc,hx',hy'];ring
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨x,hx,y,hy,rfl⟩ := (hv _).mp hz
    let t := o.i x/(k:ℂ)
    let w := o.i y/r.scale
    have ht : t∈P.lattice :=
      (hP t).mpr ⟨x,hx,(mul_div_cancel₀ _ hk).symm⟩
    have hw : w∈R.P.lattice :=
      (r.cover w).mpr ⟨y,hy,(mul_div_cancel₀ _ r.ne).symm⟩
    refine ⟨t*T.c+w,(s.law _).mpr ⟨t,ht,by rwa [add_sub_cancel_left]⟩,?_⟩
    change (k:ℂ)*r.scale*(t*T.c+w)=o.i (c*x+(k:A)*y)
    have hx' : o.i x=(k:ℂ)*t := (mul_div_cancel₀ _ hk).symm
    have hy' : o.i y=r.scale*w := (mul_div_cancel₀ _ r.ne).symm
    rw [map_add,map_mul,map_mul,map_natCast,hc,hx',hy'];ring

end ReciprocalSums.ComplexMultiplication.Analytic.Transfer
end

/-! The target of a dyadic ray at the chosen modulus.
The right-hand ideal need not be prime to two. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ReciprocalSums.ComplexMultiplication.Analytic.Transfer
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.EllipticCurves.Center.Receiver.CM
open ReciprocalSums.ComplexMultiplication.Norm ReciprocalSums.Selmer ReciprocalSums.Frobenius PeriodPair ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return
open scoped Classical nonZeroDivisors
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
variable {L P Q : PeriodPair} {a b : ℂ}
    {ι₀ η : AA →+* ℂ} {p N k n : ℕ} {χ : Quad ℚ}
    {A : Type} [CommRing A] {f:Form p N} {o:Oriented A f}
    {e:A→+*ℤ_[2]} {D:Fibre e o n}
    {h:Principal o L} {B:Frame ι₀ L a b}
    {R:Motion h B η} {T:R.Factor k}
    {I J:Ideal A} {c:A} {H V:AddSubgroup A}

theorem Generator.product (g:Generator J k c) (x:A) (hx:x∈J*I) :
    ∃ a∈I,∃ y∈J,x=c*a+(k:A)*y := by
  refine Submodule.mul_induction_on (C:=fun z =>
    ∃ a∈I,∃ y∈J,z=c*a+(k:A)*y) hx ?_ ?_
  · intro a ha b hb
    obtain ⟨u,y,hy,rfl⟩ := g.full a ha
    exact ⟨_,I.mul_mem_left u hb,_,J.mul_mem_right b hy,by ring⟩
  · rintro x y ⟨a,ha,u,hu,rfl⟩ ⟨b,hb,v,hv,rfl⟩
    exact ⟨_,I.add_mem ha hb,_,J.add_mem hu hv,by ring⟩

theorem Generator.axes (g:Generator J k c) (D:Fibre e o n) (hj:Clean J 2)
    (hk:2^(n+2)∣k) :
    ∃ w:Tate.U n,IsUnit (D.l c) ∧ D.l c=(w:ZMod (2^(n+2)))*D.r c := by
  have h₀ : (k:ZMod (2^(n+2)))=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hk
  obtain ⟨x,hx,hl,hr⟩ := D.axis hj 1
  obtain ⟨u,_,_,hu⟩ := g.full x ((D.mem_left _ _).mp hx).1
  have hl' : D.l c*D.l u=1 := by
    simpa only [hu,map_add,map_mul,map_natCast,h₀,zero_mul,add_zero,Units.val_one] using hl
  have hr' : D.r c*D.r u=1 := by
    simpa only [hu,map_add,map_mul,map_natCast,h₀,zero_mul,add_zero] using hr
  let l:Tate.U n := ⟨_,_,hl',(mul_comm _ _).trans hl'⟩
  let r:Tate.U n := ⟨_,_,hr',(mul_comm _ _).trans hr'⟩
  refine ⟨l*r⁻¹,l.isUnit,?_⟩
  change (l:ZMod (2^(n+2)))=(↑(l*r⁻¹):ZMod (2^(n+2)))*(r:ZMod (2^(n+2)))
  rw [Units.val_mul,mul_assoc,Units.inv_mul, mul_one]

theorem Generator.orbit (g:Generator J k c) (D:Fibre e o n)
    (hk:2^(n+2)∣k) {w:Tate.U n} (hl:IsUnit (D.l c))
    (hw:D.l c=(w:ZMod (2^(n+2)))*D.r c) (hi:(k:A)∈I) (u:Tate.U n) :
    Moves k c J (D.orbit I u) (D.orbit (J*I) (w*u)) := by
  have h₀ : (k:ZMod (2^(n+2)))=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hk
  have eq (x y:A) :
      D.l (c*x+(k:A)*y)=(↑(w*u):ZMod (2^(n+2)))*D.r (c*x+(k:A)*y) ↔
      D.l x=(u:ZMod (2^(n+2)))*D.r x := by
    simp only [map_add,map_mul,map_natCast,h₀,zero_mul,add_zero,Units.val_mul]
    have he : (w:ZMod (2^(n+2)))*u*(D.r c*D.r x)=D.l c*(u*D.r x) := by
      rw [hw];ring
    rw [he];exact hl.mul_right_inj
  intro z
  constructor
  · intro hz
    obtain ⟨hz,he⟩ := (D.mem_left _ _).mp hz
    obtain ⟨x,hx,y,hy,rfl⟩ := g.product z hz
    exact ⟨x,(D.mem_left _ _).mpr ⟨hx,(eq x y).mp he⟩,y,hy,rfl⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    obtain ⟨hx,he⟩ := (D.mem_left _ _).mp hx
    exact (D.mem_left _ _).mpr ⟨(J*I).add_mem (Ideal.mul_mem_mul g.mem hx)
      (by rw [mul_comm (k:A) y];exact Ideal.mul_mem_mul hy hi),(eq x y).mpr he⟩

theorem transport_ideal [Fact p.Prime] (T:R.Factor k) (r:R.PlaceAt J)
    (hc:o.i c=r.scale*T.c) (hH:∀x:A,(k:A)*x∈H) (mv:Moves k c J H V) :
    ∃x:AA,ι₀ x=(cusp (H.map o.i.toAddMonoidHom))⁻¹ ∧
      η x=(cusp (V.map o.i.toAddMonoidHom))⁻¹ := by
  have hk := T.pos
  have hn : (k:ℂ)≠0 := Nat.cast_ne_zero.mpr hk.ne'
  obtain ⟨M,hM⟩ := Lambda.period o (T:=H) (n:=(k:ℤ)) (by exact_mod_cast hk)
    (by simpa only [Int.cast_natCast,mul_one] using hH 1)
    (by simpa only [Int.cast_natCast] using hH o.root)
  let P := pull M (k:ℂ) hn
  have hP (z:ℂ) : z∈P.lattice ↔ ∃x∈H,o.i x=(k:ℂ)*z :=
    (pull_iff M hn z).symm.trans (hM _)
  have hs : scale (k:ℂ) P.lattice.toAddSubgroup=H.map o.i.toAddMonoidHom := by
    apply AddSubgroup.ext
    intro z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact (hP w).mp hw
    · rintro ⟨x,hx,rfl⟩
      exact ⟨o.i x/k,(hP _).mpr ⟨x,hx,(mul_div_cancel₀ _ hn).symm⟩,mul_div_cancel₀ _ hn⟩
  have hh : Between L P k := by
    constructor
    · intro z hz
      obtain ⟨x,rfl⟩ := (h _).mp hz
      exact (hP _).mpr ⟨_,hH x,by rw [map_mul,map_natCast]⟩
    intro z hz
    rw [nsmul_eq_mul]
    obtain ⟨y,_,hy⟩ := (hP _).mp hz
    exact (h _).mpr ⟨y,hy⟩
  obtain ⟨Q,s⟩ := T.passage hh
  obtain ⟨x,hx,hx'⟩ := s.common
  refine ⟨x⁻¹,by rw [map_inv₀,hx,←hs,cusp_scale _ hn],?_⟩
  rw [map_inv₀,hx',←s.recover r hc hP mv,cusp_scale _ (mul_ne_zero hn r.ne)]

end ReciprocalSums.ComplexMultiplication.Analytic.Transfer
end
