import RootSieveModel

/-! The actual independent-model expectation of truncated inclusion-exclusion. -/

set_option autoImplicit false

open scoped BigOperators

namespace G5.RootSieveExpectation

open G5.RootBonferroni G5.RootSieveModel

variable {ι α : Type*} [DecidableEq ι]

/-- Interchange the finite point sum with the explicit alternating intersection sums. -/
theorem expectation_expansion (Ω : Finset α) (w : α → ℝ)
    (s : Finset ι) (bad : ι → α → Prop) (m : ℕ) :
    (∑ a ∈ Ω, w a * subsetTruncation s (fun i => bad i a) m) =
      ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k *
        ∑ t ∈ s.powersetCard k,
          ∑ a ∈ Ω, w a * (by classical exact if (∀ i ∈ t, bad i a) then 1 else 0) := by
  classical
  unfold subsetTruncation
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.sum_congr rfl
  intro a ha
  ring

variable [Fintype ι]

def modelTruncation (g : ι → ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * elementary Finset.univ g k

lemma model_expectation (g : ι → ℝ) (m : ℕ) :
    (∑ f : ι → Bool, probabilityWeight g f *
      subsetTruncation Finset.univ (fun i => f i = true) m) = modelTruncation g m := by
  rw [expectation_expansion]
  unfold modelTruncation elementary
  apply Finset.sum_congr rfl
  intro k hk
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  convert! model_moment g t using 1
  apply Finset.sum_congr rfl
  intro f hf
  congr 1
  split_ifs <;> rfl

/-- The explicit local independent model has both Bonferroni bounds. -/
theorem model_bounds (g : ι → ℝ) (m : ℕ)
    (hg : ∀ i, 0 ≤ g i) (hg1 : ∀ i, g i ≤ 1) :
    modelTruncation g (2 * m + 1) ≤ (∏ i, (1 - g i)) ∧
      (∏ i, (1 - g i)) ≤ modelTruncation g (2 * m) := by
  have h := weighted_subset_bounds Finset.univ (probabilityWeight g) Finset.univ
    (fun i (f : ι → Bool) => f i = true) m (fun f _ => weight_nonneg g f hg hg1)
  rw [model_expectation, model_expectation, model_avoidance] at h
  exact h

theorem model_gap (g : ι → ℝ) (m : ℕ) :
    modelTruncation g (2 * m) - modelTruncation g (2 * m + 1) =
      elementary Finset.univ g (2 * m + 1) := by
  have hstep : modelTruncation g (2 * m + 1) = modelTruncation g (2 * m) +
      (-1 : ℝ) ^ (2 * m + 1) * elementary Finset.univ g (2 * m + 1) := by
    unfold modelTruncation
    rw [Finset.sum_range_succ]
  rw [hstep]
  simp only [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, neg_mul]
  ring

/-- A directly proved exponential remainder bound for a block. -/
theorem model_gap_exp_bound (g : ι → ℝ) (m : ℕ) (hg : ∀ i, 0 ≤ g i) :
    (2 : ℝ) ^ (2 * m + 1) *
      (modelTruncation g (2 * m) - modelTruncation g (2 * m + 1)) ≤
      Real.exp (2 * ∑ i, g i) := by
  rw [model_gap]
  exact elementary_exp_bound Finset.univ g _ (fun i _ => hg i)

theorem upper_model_error (g : ι → ℝ) (m : ℕ)
    (hg : ∀ i, 0 ≤ g i) (hg1 : ∀ i, g i ≤ 1) :
    0 ≤ modelTruncation g (2 * m) - (∏ i, (1 - g i)) ∧
    modelTruncation g (2 * m) - (∏ i, (1 - g i)) ≤
      elementary Finset.univ g (2 * m + 1) := by
  have h := model_bounds g m hg hg1
  have he := model_gap g m
  constructor <;> linarith

end G5.RootSieveExpectation

#print axioms G5.RootSieveExpectation.model_bounds
#print axioms G5.RootSieveExpectation.model_gap_exp_bound
#print axioms G5.RootSieveExpectation.upper_model_error
