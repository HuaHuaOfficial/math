import RootFiniteSupport
import RootMomentTransfer

set_option autoImplicit false
open scoped BigOperators

namespace G5.RootAggregateError
open G5.RootSieveDivisors G5.RootFiniteSupport G5.RootBlockPolynomial G5.RootMomentTransfer

variable {J α : Type*} [Fintype J] [DecidableEq J]
variable (B : J → Finset ℕ)

/-- Unique prime-divisor representation removes all combinatorial multiplicity. -/
theorem errorMass_le_divisors (Ω : Finset α) (w : α → ℝ)
    (P : ∀ j, B j → α → Prop) (g : ∀ j, B j → ℝ) (X : ℝ)
    (c : (∀ j, Finset (B j)) → ℝ) (F : ℕ → ℝ) (D : ℕ)
    (hB : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hprime : ∀ j p, p ∈ B j → p.Prime)
    (hD : ∀ q, c q ≠ 0 → divisor B q ≤ D)
    (hF : ∀ d ∈ Finset.Icc 1 D, 0 ≤ F d)
    (hr : ∀ q, c q ≠ 0 →
      |moment Ω w P q - X * modelMoment g q| ≤ F (divisor B q)) :
    errorMass Ω w P g X c ≤ ∑ d ∈ Finset.Icc 1 D, F d := by
  classical
  let T := Finset.univ.filter (fun q : ∀ j, Finset (B j) => c q ≠ 0)
  have he : errorMass Ω w P g X c =
      ∑ q ∈ T, |moment Ω w P q - X * modelMoment g q| := by
    unfold errorMass T
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q hq
    by_cases h : c q = 0 <;> simp [h]
  rw [he]
  exact sum_over_divisors B T _ F D hB hprime
    (fun q hq => hD q (Finset.mem_filter.mp hq).2) hF
    (fun q hq => hr q (Finset.mem_filter.mp hq).2)

theorem polynomial_sum_bound (D : ℕ) (A H : ℝ) (hA : 0 ≤ A) (hH : 0 ≤ H) :
    (∑ d ∈ Finset.Icc 1 D, A * (H * d + (d : ℝ)^2)) ≤
      A * (H * (D : ℝ)^2 + (D : ℝ)^3) := by
  have hterm : ∀ d ∈ Finset.Icc 1 D,
      A * (H * d + (d : ℝ)^2) ≤ A * (H * D + (D : ℝ)^2) := by
    intro d hd
    have hdD : (d : ℝ) ≤ D := by exact_mod_cast (Finset.mem_Icc.mp hd).2
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    have hs := mul_self_le_mul_self hd0 hdD
    have hm := mul_le_mul_of_nonneg_left hdD hH
    apply mul_le_mul_of_nonneg_left _ hA
    nlinarith
  calc
    _ ≤ ∑ _d ∈ Finset.Icc 1 D, A * (H * D + (D : ℝ)^2) := Finset.sum_le_sum hterm
    _ = A * (H * (D : ℝ)^2 + (D : ℝ)^3) := by
      simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      ring

end G5.RootAggregateError

#print axioms G5.RootAggregateError.errorMass_le_divisors
#print axioms G5.RootAggregateError.polynomial_sum_bound
