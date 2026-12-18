import RootMomentTransfer
import RootUniformTruncation

set_option autoImplicit false
open scoped BigOperators

namespace G5.RootUniformCount
open G5.RootBlockPolynomial G5.RootMomentTransfer G5.RootUniformTruncation
open G5.RootSieveExpectation G5.RootBlockBounds G5.RootEulerLower

variable {κ : ℕ → Type*} [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)]

/-- The same depth works for all finite numbers of genuinely expanded blocks. -/
theorem finite_model_bounds (g : ∀ j, κ j → ℝ) (c C : ℝ) (hc : 0 < c)
    (hg : ∀ j i, 0 ≤ g j i) (hgc : ∀ j i, g j i ≤ 1 - c)
    (hsum : ∀ j, (∑ i, g j i) ≤ C) :
    ∃ m : ℕ, ∀ n : ℕ,
      (1 / 2 : ℝ) * (∏ j : Fin n, ∏ i, (1 - g j.val i)) ≤
        (∑ q : ∀ j : Fin n, Finset (κ j.val),
          lowerLambda (fun j : Fin n => m + j.val) q * modelMoment (fun j : Fin n => g j.val) q) ∧
      (∑ q : ∀ j : Fin n, Finset (κ j.val),
          upperLambda (fun j : Fin n => m + j.val) q * modelMoment (fun j : Fin n => g j.val) q) ≤
        2 * (∏ j : Fin n, ∏ i, (1 - g j.val i)) := by
  let E := Real.exp (2 * C + C / c)
  obtain ⟨m, hm⟩ := exists_uniform_delta E (Real.exp_pos _).le
  refine ⟨m, fun n => ?_⟩
  rw [lower_model_evaluation, upper_model_evaluation]
  apply block_model_bounds Finset.univ
    (fun j : Fin n => modelTruncation (g j.val) (2 * (m + j.val)))
    (fun j : Fin n => ∏ i, (1 - g j.val i))
    (fun j : Fin n => modelTruncation (g j.val) (2 * (m + j.val) + 1))
    (fun j : Fin n => delta E m j.val)
  · intro j hj
    apply Finset.prod_nonneg
    intro i hi
    have h := hgc j.val i
    linarith
  · intro j hj
    exact (model_bounds (g j.val) (m + j.val) (hg j.val)
      (fun i => by have h := hgc j.val i; linarith)).2
  · intro j hj
    exact (model_bounds (g j.val) (m + j.val) (hg j.val)
      (fun i => by have h := hgc j.val i; linarith)).1
  · intro j hj
    unfold delta E
    positivity
  · intro j hj
    simpa only [delta, E] using
      block_relative_error (g j.val) c C (m + j.val) hc (hg j.val) (hgc j.val) (hsum j.val)
  · simpa only [Fin.sum_univ_eq_sum_range] using hm n

theorem uniform_count_bounds {α : Type*} (g : ∀ j, κ j → ℝ)
    (c C : ℝ) (hc : 0 < c) (hg : ∀ j i, 0 ≤ g j i)
    (hgc : ∀ j i, g j i ≤ 1 - c) (hsum : ∀ j, (∑ i, g j i) ≤ C) :
    ∃ m : ℕ, ∀ (n : ℕ) (Ω : Finset α) (w : α → ℝ)
      (P : ∀ j : Fin n, κ j.val → α → Prop) (X : ℝ),
      0 ≤ X → (∀ a ∈ Ω, 0 ≤ w a) →
      X / 2 * (∏ j : Fin n, ∏ i, (1 - g j.val i)) -
        errorMass Ω w P (fun j : Fin n => g j.val) X (lowerLambda (fun j : Fin n => m + j.val)) ≤
          avoidanceMass Ω w P ∧
      avoidanceMass Ω w P ≤
        2 * X * (∏ j : Fin n, ∏ i, (1 - g j.val i)) +
          errorMass Ω w P (fun j : Fin n => g j.val) X (upperLambda (fun j : Fin n => m + j.val)) := by
  obtain ⟨m, hm⟩ := finite_model_bounds g c C hc hg hgc hsum
  refine ⟨m, fun n Ω w P X hX hw => ?_⟩
  have h := count_bounds Ω w P (fun j : Fin n => g j.val) X (fun j : Fin n => m + j.val) hw
  have hl := mul_le_mul_of_nonneg_left (hm n).1 hX
  have hu := mul_le_mul_of_nonneg_left (hm n).2 hX
  constructor
  · nlinarith [h.1]
  · nlinarith [h.2]

end G5.RootUniformCount

#print axioms G5.RootUniformCount.finite_model_bounds
#print axioms G5.RootUniformCount.uniform_count_bounds
