import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! The norm form of the real quadratic ring of discriminant eight.
A pigeonhole argument modulo p supplies a nonzero pair inside the sharp
integer square needed to force a norm of absolute value p. -/
noncomputable section
namespace G5.AstraSqrtTwo

variable {p : ℕ}

theorem anisotropic {a b : ℤ} (h : a^2 - 2*b^2 = 0) : a = 0 ∧ b = 0 := by
  have he : a.natAbs^2 = 2*b.natAbs^2 := by
    simpa only [sq,Int.natAbs_mul,show Int.natAbs 2 = 2 from rfl] using
      congrArg Int.natAbs (sub_eq_zero.mp h)
  by_cases hb : b = 0
  · subst b
    simp at h
    exact ⟨h,rfl⟩
  have hb' : b.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb
  have hf := congrArg (fun n : ℕ => n.factorization 2) he
  simp only [Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) (pow_ne_zero 2 hb'),
    Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
    Nat.Prime.factorization_self Nat.prime_two] at hf
  omega

theorem small_square (hp : p.Prime) {a : ℤ} (ha : a.natAbs ≤ p.sqrt) :
    a^2 < (p:ℤ) := by
  have he : a.natAbs*a.natAbs < p := lt_of_le_of_ne (Nat.le_sqrt.mp ha)
    (fun h => hp.not_isSquare ⟨a.natAbs,h.symm⟩)
  have h' : (a.natAbs:ℤ)*a.natAbs < (p:ℤ) := by exact_mod_cast he
  simpa only [Int.natCast_natAbs,← sq,sq_abs] using h'

theorem collision (hp : p.Prime) (r : ZMod p) :
    ∃ a b : ℤ, ¬(a = 0 ∧ b = 0) ∧ a^2 < (p:ℤ) ∧ b^2 < (p:ℤ) ∧
      (a:ZMod p) + r*b = 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let I := Fin (p.sqrt+1)
  let F (v : I × I) := ((v.1.val:ℕ):ZMod p) + r*((v.2.val:ℕ):ZMod p)
  have hc : Fintype.card (ZMod p) < Fintype.card (I × I) := by
    rw [ZMod.card,Fintype.card_prod]
    change p < Fintype.card (Fin (p.sqrt+1)) * Fintype.card (Fin (p.sqrt+1))
    rw [Fintype.card_fin]
    exact Nat.lt_succ_sqrt p
  obtain ⟨v,w,hne,hvw⟩ := Fintype.exists_ne_map_eq_of_card_lt F hc
  have h1 := v.1.isLt
  have h2 := v.2.isLt
  have h3 := w.1.isLt
  have h4 := w.2.isLt
  refine ⟨(v.1.val:ℤ)-w.1.val,(v.2.val:ℤ)-w.2.val,?_,small_square hp (by omega),
    small_square hp (by omega),?_⟩
  · rintro ⟨ha,hb⟩
    apply hne
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · unfold F at hvw
    push_cast
    linear_combination hvw

end G5.AstraSqrtTwo
#check G5.AstraSqrtTwo.collision
#print axioms G5.AstraSqrtTwo.anisotropic
#print axioms G5.AstraSqrtTwo.small_square
#print axioms G5.AstraSqrtTwo.collision
