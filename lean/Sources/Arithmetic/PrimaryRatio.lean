import AstraPrimaryReciprocity
import AstraPrimaryAlgebra
import AstraPrimaryConjugate

/-! The unit ratios at the two dyadic and odd split places.
    These are computations in the common residue field. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraPrimary
open AstraTame
variable {r q n : ℕ} [Fact r.Prime] {s x y : ZMod r}
    {A : Type*} [CommRing A] [IsDomain A] [Algebra.IsQuadraticExtension ℤ A]
    {f : A →+* ZMod r} {α : A}

theorem both_roots (hr : r%8=1) (hn : ¬IsSquare s) (he : x^2=s^2) :
    ¬IsSquare x := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · exact h.symm ▸ hn
  rw [h]
  exact fun h => hn (by simpa using neg_square hr h)

theorem quartic (hr : r%8=1) (hs : s^2=2) (hn : ¬IsSquare s) :
    IsSquare (2:ZMod r) ∧ ∀ a : ZMod r, a^4≠2 := by
  refine ⟨two_square hr,fun a h => both_roots hr hn (x:=a^2) ?_ (IsSquare.sq a)⟩
  rw [←pow_mul,show 2*2=4 by rfl,h,hs]

theorem ratio_odd (hn : Odd n) (he : x*y=(q:ZMod r)^n)
    (hq : ¬IsSquare (q:ZMod r)) : ¬IsSquare (x/y) := by
  intro h
  have hz : (q:ZMod r)≠0 := fun e => hq (e.symm ▸ IsSquare.zero)
  have hy := (mul_ne_zero_iff.mp (he.trans_ne (pow_ne_zero n hz))).2
  apply hq
  apply odd_square hn
  rw [←he,show x*y=x/y*y^2 by rw [sq,←mul_assoc,div_mul_cancel₀ _ hy]]
  exact h.mul (IsSquare.sq y)

theorem ratio_dyadic (hr : r%8=1) (hn : Odd n) (he : x*y=(2:ZMod r)^n)
    (hs : s^2=2) (hns : ¬IsSquare s) (hx : IsSquare x) :
    ∃ z : ZMod r, z^2=x/y ∧ ¬IsSquare z := by
  have hh := mul_ne_zero_iff.mp (he.trans_ne (pow_ne_zero n (nonzero_two hr)))
  refine ⟨x/s^n,?_,?_⟩
  · rw [div_pow,←pow_mul,mul_comm n,pow_mul,hs,←he,sq,
      mul_div_mul_left _ _ hh.1]
  intro h
  apply hns
  apply odd_square hn
  rw [show s^n=x/(x/s^n) by rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ hh.1]]
  exact hx.div h

theorem ratio_norm (hn : Odd n) (hα : Algebra.norm ℤ α=(q:ℤ)^n)
    (hq : ¬IsSquare (q:ZMod r)) :
    ¬IsSquare (f α/f (bar A α)) := by
  apply ratio_odd hn _ hq
  rw [←map_mul,norm_bar,hα,Int.cast_pow,Int.cast_natCast,map_pow,map_natCast]

theorem ratio_two (hr : r%8=1) (hn : Odd n) (hα : Algebra.norm ℤ α=2^n)
    (hs : s^2=2) (hns : ¬IsSquare s) (hx : IsSquare (f α)) :
    ∃ z : ZMod r, z^2=f α/f (bar A α) ∧ ¬IsSquare z := by
  apply ratio_dyadic hr hn _ hs hns hx
  rw [←map_mul,norm_bar,hα,Int.cast_pow,Int.cast_ofNat,map_pow,map_ofNat]

end G5.AstraPrimary
#print axioms G5.AstraPrimary.quartic
#print axioms G5.AstraPrimary.ratio_norm
#print axioms G5.AstraPrimary.ratio_two

