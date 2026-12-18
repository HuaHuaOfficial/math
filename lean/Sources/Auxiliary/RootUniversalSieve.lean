import RootUniformCount
import RootPrimeBlock

/-! The truncation depth is chosen before every block, density, sample, and cutoff. -/
noncomputable section
namespace G5.RootUniversalSieve
open scoped BigOperators
open G5.RootBlockPolynomial G5.RootMomentTransfer G5.RootUniformTruncation
open G5.RootSieveExpectation G5.RootBlockBounds G5.RootEulerLower G5.RootPrimeBlock

def depth (c C : ℝ) : ℕ :=
  (exists_uniform_delta (Real.exp (2*C+C/c)) (Real.exp_pos _).le).choose

theorem depth_bound (c C : ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, delta (Real.exp (2*C+C/c)) (depth c C) j) ≤ 1/4 :=
  (exists_uniform_delta (Real.exp (2*C+C/c)) (Real.exp_pos _).le).choose_spec n

variable {κ : ℕ → Type*} [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)]

theorem model_bounds_at_depth (g : ∀ j, κ j → ℝ) (c C : ℝ) (hc : 0 < c)
    (hg : ∀ j i, 0 ≤ g j i) (hgc : ∀ j i, g j i ≤ 1-c)
    (hsum : ∀ j, (∑ i, g j i) ≤ C) (n : ℕ) :
    (1/2:ℝ) * (∏ j : Fin n, ∏ i, (1-g j.val i)) ≤
      (∑ q : ∀ j : Fin n, Finset (κ j.val),
        lowerLambda (fun j : Fin n ↦ depth c C+j.val) q * modelMoment (fun j : Fin n ↦ g j.val) q) ∧
    (∑ q : ∀ j : Fin n, Finset (κ j.val),
        upperLambda (fun j : Fin n ↦ depth c C+j.val) q * modelMoment (fun j : Fin n ↦ g j.val) q) ≤
      2 * (∏ j : Fin n, ∏ i, (1-g j.val i)) := by
  rw [lower_model_evaluation,upper_model_evaluation]
  apply block_model_bounds Finset.univ
    (fun j : Fin n ↦ modelTruncation (g j.val) (2*(depth c C+j.val)))
    (fun j : Fin n ↦ ∏ i, (1-g j.val i))
    (fun j : Fin n ↦ modelTruncation (g j.val) (2*(depth c C+j.val)+1))
    (fun j : Fin n ↦ delta (Real.exp (2*C+C/c)) (depth c C) j.val)
  · intro j _
    apply Finset.prod_nonneg
    intro i _
    have h := hgc j.val i
    linarith
  · intro j _
    exact (model_bounds (g j.val) (depth c C+j.val) (hg j.val)
      (fun i ↦ by have h := hgc j.val i; linarith)).2
  · intro j _
    exact (model_bounds (g j.val) (depth c C+j.val) (hg j.val)
      (fun i ↦ by have h := hgc j.val i; linarith)).1
  · intro j _
    unfold delta
    positivity
  · intro j _
    simpa only [delta] using block_relative_error (g j.val) c C (depth c C+j.val)
      hc (hg j.val) (hgc j.val) (hsum j.val)
  · simpa only [Fin.sum_univ_eq_sum_range] using depth_bound c C n

theorem count_bounds_at_depth {α : Type*} (g : ∀ j, κ j → ℝ) (c C : ℝ)
    (hc : 0 < c) (hg : ∀ j i, 0 ≤ g j i) (hgc : ∀ j i, g j i ≤ 1-c)
    (hsum : ∀ j, (∑ i, g j i) ≤ C) (n : ℕ) (Ω : Finset α) (w : α → ℝ)
    (P : ∀ j : Fin n, κ j.val → α → Prop) (X : ℝ) (hX : 0 ≤ X)
    (hw : ∀ a ∈ Ω, 0 ≤ w a) :
    X/2 * (∏ j : Fin n, ∏ i, (1-g j.val i)) -
      errorMass Ω w P (fun j : Fin n ↦ g j.val) X (lowerLambda (fun j : Fin n ↦ depth c C+j.val))
        ≤ avoidanceMass Ω w P ∧
    avoidanceMass Ω w P ≤ 2*X*(∏ j : Fin n, ∏ i, (1-g j.val i)) +
      errorMass Ω w P (fun j : Fin n ↦ g j.val) X (upperLambda (fun j : Fin n ↦ depth c C+j.val)) := by
  have hm := model_bounds_at_depth g c C hc hg hgc hsum n
  have h := count_bounds Ω w P (fun j : Fin n ↦ g j.val) X
    (fun j : Fin n ↦ depth c C+j.val) hw
  have hl := mul_le_mul_of_nonneg_left hm.1 hX
  have hu := mul_le_mul_of_nonneg_left hm.2 hX
  exact ⟨by nlinarith [h.1],by nlinarith [h.2]⟩

end G5.RootUniversalSieve
#print axioms G5.RootUniversalSieve.count_bounds_at_depth
