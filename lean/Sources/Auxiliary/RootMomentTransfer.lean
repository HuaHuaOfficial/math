import RootBlockPolynomial

set_option autoImplicit false
open scoped BigOperators

namespace G5.RootMomentTransfer
open G5.RootBlockPolynomial G5.RootBonferroni

variable {ι : Type*} [Fintype ι]

/-- Exact support-sensitive transfer of finite moment errors. -/
theorem remainder_bound (c M Q : ι → ℝ) (X : ℝ)
    (hc : ∀ i, |c i| ≤ 1) :
    |(∑ i, c i * M i) - X * (∑ i, c i * Q i)| ≤
      ∑ i, if c i = 0 then 0 else |M i - X * Q i| := by
  have he : (∑ i, c i * M i) - X * (∑ i, c i * Q i) =
      ∑ i, c i * (M i - X * Q i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [he]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  by_cases h : c i = 0
  · simp [h]
  · rw [ite_eq_right h, abs_mul]
    simpa using mul_le_mul_of_nonneg_right (hc i) (abs_nonneg (M i - X * Q i))

variable {J α : Type*} [Fintype J] [DecidableEq J]
variable {κ : J → Type*} [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)]

noncomputable def moment (Ω : Finset α) (w : α → ℝ)
    (P : ∀ j, κ j → α → Prop) (q : ∀ j, Finset (κ j)) : ℝ :=
  ∑ a ∈ Ω, w a * intersection (fun j i => P j i a) q

noncomputable def avoidanceMass (Ω : Finset α) (w : α → ℝ)
    (P : ∀ j, κ j → α → Prop) : ℝ :=
  ∑ a ∈ Ω, w a * ∏ j, avoidance (hitCount Finset.univ (fun i => P j i a))

theorem weighted_expansion (Ω : Finset α) (w : α → ℝ)
    (P : ∀ j, κ j → α → Prop) (c : (∀ j, Finset (κ j)) → ℝ) :
    (∑ a ∈ Ω, w a * ∑ q : ∀ j, Finset (κ j), c q *
      intersection (fun j i => P j i a) q) =
      ∑ q, c q * moment Ω w P q := by
  unfold moment
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro a ha
  ring

theorem weighted_sandwich (Ω : Finset α) (w : α → ℝ)
    (P : ∀ j, κ j → α → Prop) (m : J → ℕ) (hw : ∀ a ∈ Ω, 0 ≤ w a) :
    (∑ q, lowerLambda m q * moment Ω w P q) ≤ avoidanceMass Ω w P ∧
      avoidanceMass Ω w P ≤ (∑ q, upperLambda m q * moment Ω w P q) := by
  rw [← weighted_expansion, ← weighted_expansion]
  constructor
  · apply Finset.sum_le_sum
    intro a ha
    exact mul_le_mul_of_nonneg_left (pointwise_sandwich m (fun j i => P j i a)).1 (hw a ha)
  · apply Finset.sum_le_sum
    intro a ha
    exact mul_le_mul_of_nonneg_left (pointwise_sandwich m (fun j i => P j i a)).2 (hw a ha)

noncomputable def errorMass (Ω : Finset α) (w : α → ℝ)
    (P : ∀ j, κ j → α → Prop) (g : ∀ j, κ j → ℝ) (X : ℝ)
    (c : (∀ j, Finset (κ j)) → ℝ) : ℝ :=
  ∑ q, if c q = 0 then 0 else |moment Ω w P q - X * modelMoment g q|

theorem count_bounds (Ω : Finset α) (w : α → ℝ)
    (P : ∀ j, κ j → α → Prop) (g : ∀ j, κ j → ℝ) (X : ℝ)
    (m : J → ℕ) (hw : ∀ a ∈ Ω, 0 ≤ w a) :
    X * (∑ q, lowerLambda m q * modelMoment g q) -
      errorMass Ω w P g X (lowerLambda m) ≤ avoidanceMass Ω w P ∧
    avoidanceMass Ω w P ≤ X * (∑ q, upperLambda m q * modelMoment g q) +
      errorMass Ω w P g X (upperLambda m) := by
  have hs := weighted_sandwich Ω w P m hw
  have hl := remainder_bound (lowerLambda m) (moment Ω w P) (modelMoment g) X
    (fun q => lower_lambda_bound m q)
  have hu := remainder_bound (upperLambda m) (moment Ω w P) (modelMoment g) X
    (fun q => upper_lambda_bound m q)
  change |_ - _| ≤ errorMass Ω w P g X (lowerLambda m) at hl
  change |_ - _| ≤ errorMass Ω w P g X (upperLambda m) at hu
  constructor
  · have h := (abs_le.mp hl).1
    linarith [hs.1]
  · have h := (abs_le.mp hu).2
    linarith [hs.2]

end G5.RootMomentTransfer

#print axioms G5.RootMomentTransfer.remainder_bound
#print axioms G5.RootMomentTransfer.weighted_sandwich
#print axioms G5.RootMomentTransfer.count_bounds
