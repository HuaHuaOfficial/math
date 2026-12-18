import AstraPrimaryModEight
import AstraPrimaryConjugate
import AstraPrimaryReciprocity

/-! Two primitive coordinates and the nonvanishing determinant
    in the actual common residue map. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraPrimary
open AstraTame
variable {d r n : ℕ} [Fact r.Prime] {B C a b : ℤ}
    {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [Algebra.IsQuadraticExtension ℤ A]
    {δ α x : A} {f : A →+* ZMod r}

omit [Fact r.Prime] in
theorem coordinates_integral (hd : d.Prime) (hm : d%16=7) (hδ : δ^2= -(d:A))
    (hr : r%8=1) (hn : Algebra.norm ℤ x=(r:ℤ)^n) :
    ∃ B C : ℤ, x=(B:A)+(C:A)*δ ∧ B^2+(d:ℤ)*C^2=(r:ℤ)^n := by
  obtain ⟨b,_,hx,he⟩ := AstraQuadraticOrder.coordinates hd hδ x
  rw [hn] at he
  obtain ⟨⟨B,hB⟩,⟨C,hC⟩⟩ := even_pair hm hr he
  rw [hB,hC] at hx he
  push_cast at hx
  refine ⟨B,C,mul_left_cancel₀ (by norm_num : (2:A)≠0) ?_,
    mul_left_cancel₀ (by norm_num : (4:ℤ)≠0) ?_⟩
  · linear_combination hx
  · linear_combination he

omit [IsDomain A] [CharZero A] [Algebra.IsQuadraticExtension ℤ A] in
theorem residue_eq (hx : x=(B:A)+(C:A)*δ) (hz : f x=0) :
    (B:ZMod r)+(C:ZMod r)*f δ=0 := by
  rwa [hx,map_add,map_mul,map_intCast,map_intCast] at hz

theorem conjugate_eq (hd : d.Prime) (hδ : δ^2= -(d:A))
    (hx : x=(B:A)+(C:A)*δ) (hz : f x=0) :
    f (bar A x)= -2*(C:ZMod r)*f δ := by
  rw [hx,map_add,map_mul,bar_root hd hδ,map_intCast,map_intCast,
    map_add,map_mul,map_intCast,map_intCast,map_neg]
  linear_combination residue_eq hx hz

omit [IsDomain A] [CharZero A] [Algebra.IsQuadraticExtension ℤ A] in
theorem residue_det (hx : x=(B:A)+(C:A)*δ) (hz : f x=0)
    (ha : 2*α=(a:A)+(b:A)*δ) :
    ((a*C-b*B:ℤ):ZMod r)=2*(C:ZMod r)*f α := by
  have h := congrArg f ha
  rw [map_mul,map_ofNat,map_add,map_intCast,map_mul,map_intCast] at h
  push_cast
  linear_combination -(C:ZMod r)*h-(b:ZMod r)*(residue_eq hx hz)

omit [IsDomain A] [CharZero A] in
theorem residue_unit (hr : r%8=1) (ha : Algebra.norm ℤ α=2^n) :
    f α≠0 := by
  have h := congrArg f (norm_identity α)
  rw [ha,Int.cast_pow,Int.cast_ofNat,map_pow,map_ofNat,map_mul] at h
  exact (mul_ne_zero_iff.mp (h.trans_ne (pow_ne_zero n (nonzero_two hr)))).1

omit [CharZero A] in
theorem nonsquare_conjugate (hr : r%8=1) (hs : ¬ IsSquare (f δ))
    (hc : IsSquare (C:ZMod r)) (hu : (C:ZMod r)≠0)
    (he : f (bar A x)= -2*(C:ZMod r)*f δ) : ¬ IsSquare (f (bar A x)) := by
  intro hh
  apply hs
  rw [he,mul_comm _ (f δ)] at hh
  exact IsSquare.of_mul_right (mul_ne_zero (neg_ne_zero.mpr (nonzero_two hr)) hu)
    hh ((neg_square hr (two_square hr)).mul hc)

end G5.AstraPrimary
#print axioms G5.AstraPrimary.coordinates_integral
#print axioms G5.AstraPrimary.nonsquare_conjugate
#print axioms G5.AstraPrimary.residue_det

