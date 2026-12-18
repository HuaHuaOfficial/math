import RootIdealSymbol

/-! Reciprocity with signed numerators; no positivity is hidden. -/
set_option autoImplicit false
noncomputable section
namespace G5.RootIdealQR
open RootQR
open scoped NumberTheorySymbols

theorem odd_abs {t : ℤ} (ht : Odd t) : Odd t.natAbs := by
  apply Nat.odd_iff.mpr
  have hh := Int.odd_iff.mp ht
  rcases Int.natAbs_eq t with he|he <;> omega

theorem signed_recip_one {t : ℤ} {q : ℕ} (ht : Odd t) (hq : q%4=1) :
    J(t | q)=J(q | t.natAbs) := by
  have ho := odd_abs ht
  have hq' : Odd q := Nat.odd_iff.mpr (by omega)
  rcases Int.natAbs_eq t with he|he
  · rw [he]
    exact jacobiSym.quadratic_reciprocity_one_mod_four' ho hq
  rw [he,jacobiSym.neg _ hq',ZMod.χ₄_nat_one_mod_four hq,one_mul]
  simpa only [Int.natAbs_neg,Int.natAbs_natCast] using
    jacobiSym.quadratic_reciprocity_one_mod_four' ho hq

theorem four_neg (x : ZMod 4) : ZMod.χ₄ (-x)= -ZMod.χ₄ x := by
  have h : ∀ x : ZMod 4, ZMod.χ₄ (-x)= -ZMod.χ₄ x := by decide
  exact h x

theorem signed_recip_three {t : ℤ} {q : ℕ} (ht : Odd t) (hq : q%4=3) :
    J(t | q)=ZMod.χ₄ (t:ZMod 4)*J(q | t.natAbs) := by
  have ho := odd_abs ht
  have hq' : Odd q := Nat.odd_iff.mpr (by omega)
  rcases Int.natAbs_eq t with he|he
  · nth_rw 1 [he]
    rw [reciprocal_three ho hq,jacobiSym.at_neg_one ho,he]
    rfl
  nth_rw 1 [he]
  rw [jacobiSym.neg _ hq',ZMod.χ₄_nat_three_mod_four hq,reciprocal_three ho hq,
    jacobiSym.at_neg_one ho,he,Int.cast_neg,Int.cast_natCast,four_neg]
  simp only [Int.natAbs_neg,Int.natAbs_natCast]
  ring

theorem eight_neg (x : ZMod 8) : ZMod.χ₈ (-x)=ZMod.χ₈ x := by
  have h : ∀ x : ZMod 8, ZMod.χ₈ (-x)=ZMod.χ₈ x := by decide
  exact h x

theorem symbol_two_signed {t : ℤ} (ht : Odd t) :
    J(2 | t.natAbs)=ZMod.χ₈ (t:ZMod 8) := by
  rw [jacobiSym.at_two (odd_abs ht)]
  rcases Int.natAbs_eq t with he|he
  · rw [he];rfl
  rw [he,Int.cast_neg,Int.cast_natCast,eight_neg]
  simp only [Int.natAbs_neg,Int.natAbs_natCast]

theorem two_iff_square_sixteen {t : ℤ} (ht : Odd t) :
    J(2 | t.natAbs)=1 ↔ (t:ZMod 16)^2=1 := by
  rw [symbol_two_signed ht]
  have h : ∀ x : ZMod 16,
      ZMod.χ₈ (ZMod.castHom (by decide : 8∣16) (ZMod 8) x)=1 ↔ x^2=1 := by decide
  simpa using h (t:ZMod 16)

end G5.RootIdealQR
#print axioms G5.RootIdealQR.signed_recip_three
#print axioms G5.RootIdealQR.two_iff_square_sixteen
