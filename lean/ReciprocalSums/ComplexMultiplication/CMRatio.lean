import ReciprocalSums.ComplexMultiplication.CMFourth

/-! Passing from the real-quadratic radical to the ordinary
integer representing one of the two conjugate prime powers. -/

set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.CMCharacters
open NumberField Ideal ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.TateModule ReciprocalSums.OnePlace
open scoped Classical

theorem joint_square {F : Type*} [Field F] {x y z : F}
    (hx : x≠0) (hy : y≠0) (hz : x*y=z^2) :
    IsSquare x ↔ IsSquare y := by
  constructor
  · rintro ⟨a,ha⟩
    have ha0 : a≠0 := fun h => hx (by rw [ha,h,zero_mul])
    refine ⟨z/a,?_⟩
    rw [ha] at hz
    field_simp
    linear_combination hz
  rintro ⟨a,ha⟩
  have ha0 : a≠0 := fun h => hy (by rw [ha,h,zero_mul])
  refine ⟨z/a,?_⟩
  rw [ha] at hz
  field_simp
  linear_combination hz

theorem same_square_class {F : Type*} [Field F] {a b u t : F}
    (ha : a^2-2*b^2=u^2) (ht : t^2=2) (ht0 : t≠0)
    (hu : a-u≠0) (hb : a+b*t≠0) :
    IsSquare (a-u) ↔ IsSquare (a+b*t) := by
  apply joint_square (z:=(a-u+b*t)/t) hu hb
  rw [div_pow]
  apply (eq_div_iff (pow_ne_zero _ ht0)).mpr
  linear_combination ha + ((a-u)*(a+b*t)-b^2)*ht

variable {q d h : ℕ} [hq : Fact q.Prime] {A B a b : ℤ}

theorem ratio_square (ha : a^2-2*b^2= -(d:ℤ))
    (hx : A^2+(d:ℤ)*B^2=(q:ℤ)^h) (hh : Odd h)
    (hB : (B:ZMod q)≠0) : (a:ZMod q)^2-2*(b:ZMod q)^2=((A:ZMod q)/B)^2 := by
  have ha' := congrArg (fun z : ℤ => (z:ZMod q)) ha
  have hx' := congrArg (fun z : ℤ => (z:ZMod q)) hx
  push_cast at ha' hx'
  rw [ZMod.natCast_self,zero_pow (show h≠0 by obtain ⟨k,hk⟩ := hh;omega)] at hx'
  rw [ha',div_pow]
  apply (eq_div_iff (pow_ne_zero _ hB)).mpr
  linear_combination -hx'

theorem ratio_nonzero (hB : (B:ZMod q)≠0) (hT : ¬(q:ℤ)∣A-a*B) :
    (a:ZMod q)-(A:ZMod q)/B≠0 := by
  intro h
  have hh := (eq_div_iff hB).mp (sub_eq_zero.mp h)
  apply hT
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,hh,sub_self]

theorem ratio_opposed {δ ω : ZI} [hn : (base δ).Normal]
    (L : OneSide δ ω) (hr : δ^2= -(d:ZI)) (ho : ¬q∣2)
    (ha : a^2-2*b^2= -(d:ℤ)) (hf : Opposed q a b)
    (hx : A^2+(d:ℤ)*B^2=(q:ℤ)^h) (hh : Odd h)
    (hB : (B:ZMod q)≠0) (hT : ¬(q:ℤ)∣A-a*B) (h3 : Signed q 3) :
    IsSquare ((a:ZMod q)-(A:ZMod q)/B) ↔ ¬Signed q 4 := by
  obtain ⟨t,ht,hb,he⟩ := opposed_at L hr ho hf h3
  have ht0 : t≠0 := by
    intro h
    apply ho
    rw [←CharP.cast_eq_zero_iff (ZMod q) q,Nat.cast_ofNat,←ht,h]
    exact zero_pow (by decide)
  exact (same_square_class (ratio_square ha hx hh hB) ht ht0
    (ratio_nonzero hB hT) hb).trans he

end ReciprocalSums.CMCharacters
