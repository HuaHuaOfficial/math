import RootSubsetExpansion

set_option autoImplicit false
open scoped BigOperators

namespace G5.RootBlockPolynomial
open G5.RootSieveCoefficients G5.RootProductExpansion G5.RootSubsetExpansion
open G5.RootBonferroni G5.RootSieveExpectation G5.RootSieveAssembly

variable {J : Type*} [Fintype J] [DecidableEq J]
variable {κ : J → Type*} [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)]

def lowerLambda (m : J → ℕ) (q : ∀ j, Finset (κ j)) : ℝ :=
  lowerCoefficient (fun j D => upperCoefficient (m j) D.card)
    (fun j D => extraCoefficient (m j) D.card) q

def upperLambda (m : J → ℕ) (q : ∀ j, Finset (κ j)) : ℝ :=
  ∏ j, upperCoefficient (m j) (q j).card

noncomputable def intersection (P : ∀ j, κ j → Prop) (q : ∀ j, Finset (κ j)) : ℝ :=
  ∏ j, event (P j) (q j)

theorem lower_lambda_bound (m : J → ℕ) (q : ∀ j, Finset (κ j)) :
    |lowerLambda m q| ≤ 1 :=
  actual_coefficient_bound Finset.univ m (fun j => (q j).card)

theorem upper_lambda_bound (m : J → ℕ) (q : ∀ j, Finset (κ j)) :
    |upperLambda m q| ≤ 1 := by
  apply abs_prod_le_one
  intro j hj
  unfold upperCoefficient
  split_ifs <;> simp

theorem lower_evaluation (m : J → ℕ) (P : ∀ j, κ j → Prop) :
    (∑ q : ∀ j, Finset (κ j), lowerLambda m q * intersection P q) =
      (∏ j, subsetTruncation Finset.univ (P j) (2 * m j)) -
        blockError Finset.univ
          (fun j => subsetTruncation Finset.univ (P j) (2 * m j))
          (fun j => subsetTruncation Finset.univ (P j) (2 * m j + 1)) := by
  unfold lowerLambda intersection
  rw [weighted_lower_expansion]
  simp only [upper_event, extra_event, blockError]

theorem upper_evaluation (m : J → ℕ) (P : ∀ j, κ j → Prop) :
    (∑ q : ∀ j, Finset (κ j), upperLambda m q * intersection P q) =
      ∏ j, subsetTruncation Finset.univ (P j) (2 * m j) := by
  unfold upperLambda intersection
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j (D : Finset (κ j)) =>
    upperCoefficient (m j) D.card * event (P j) D)]
  simp only [upper_event]

theorem pointwise_sandwich (m : J → ℕ) (P : ∀ j, κ j → Prop) :
    (∑ q : ∀ j, Finset (κ j), lowerLambda m q * intersection P q) ≤
      (∏ j, avoidance (hitCount Finset.univ (P j))) ∧
    (∏ j, avoidance (hitCount Finset.univ (P j))) ≤
      (∑ q : ∀ j, Finset (κ j), upperLambda m q * intersection P q) := by
  rw [lower_evaluation, upper_evaluation]
  apply block_sieve_bounds
  · intro j hj
    exact avoidance_nonneg _
  · intro j hj
    exact (subset_bounds Finset.univ (P j) (m j)).2
  · intro j hj
    exact (subset_bounds Finset.univ (P j) (m j)).1

def modelMoment (g : ∀ j, κ j → ℝ) (q : ∀ j, Finset (κ j)) : ℝ :=
  ∏ j, ∏ i ∈ q j, g j i

theorem lower_model_evaluation (m : J → ℕ) (g : ∀ j, κ j → ℝ) :
    (∑ q : ∀ j, Finset (κ j), lowerLambda m q * modelMoment g q) =
      (∏ j, modelTruncation (g j) (2 * m j)) -
        blockError Finset.univ
          (fun j => modelTruncation (g j) (2 * m j))
          (fun j => modelTruncation (g j) (2 * m j + 1)) := by
  unfold lowerLambda modelMoment
  rw [weighted_lower_expansion
    (fun j (D : Finset (κ j)) => upperCoefficient (m j) D.card)
    (fun j (D : Finset (κ j)) => extraCoefficient (m j) D.card)
    (fun j (D : Finset (κ j)) => ∏ i ∈ D, g j i)]
  simp only [upper_model, extra_model, blockError]

theorem upper_model_evaluation (m : J → ℕ) (g : ∀ j, κ j → ℝ) :
    (∑ q : ∀ j, Finset (κ j), upperLambda m q * modelMoment g q) =
      ∏ j, modelTruncation (g j) (2 * m j) := by
  unfold upperLambda modelMoment
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j (D : Finset (κ j)) =>
    upperCoefficient (m j) D.card * ∏ i ∈ D, g j i)]
  simp only [upper_model]

theorem lower_zero_of_large (m : J → ℕ) (q : ∀ j, Finset (κ j)) (j : J)
    (h : 2 * m j + 1 < (q j).card) : lowerLambda m q = 0 := by
  have hu : upperCoefficient (m j) (q j).card = 0 := by
    unfold upperCoefficient
    rw [ite_eq_right (by omega)]
  have he : extraCoefficient (m j) (q j).card = 0 := by
    unfold extraCoefficient
    rw [ite_eq_right (by omega)]
  unfold lowerLambda lowerCoefficient
  dsimp only
  rw [Finset.prod_eq_zero (Finset.mem_univ j) hu, zero_sub, neg_eq_zero]
  apply Finset.sum_eq_zero
  intro i hi
  by_cases hij : i = j
  · subst i
    rw [he, zero_mul]
  · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩) hu,
      mul_zero]

theorem lower_support (m : J → ℕ) (q : ∀ j, Finset (κ j))
    (hq : lowerLambda m q ≠ 0) (j : J) : (q j).card ≤ 2 * m j + 1 := by
  by_contra hn
  exact hq (lower_zero_of_large m q j (by omega))

end G5.RootBlockPolynomial

#print axioms G5.RootBlockPolynomial.lower_lambda_bound
#print axioms G5.RootBlockPolynomial.pointwise_sandwich
#print axioms G5.RootBlockPolynomial.lower_model_evaluation
#print axioms G5.RootBlockPolynomial.lower_support
