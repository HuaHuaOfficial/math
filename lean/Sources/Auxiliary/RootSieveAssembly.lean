import Mathlib

/-!
# Finite sieve error assembly

This file proves finite product inequalities used by the block Bonferroni sieve,
and the elementary extraction of a witness from a positive weighted count.
It does not assert the simultaneous-prime theorem or any analytic estimate.
-/

set_option autoImplicit false

open scoped BigOperators

namespace G5.RootSieveAssembly

variable {ι : Type*} [DecidableEq ι]

/-- First-order error majorant, with every other block replaced by its upper bound. -/
def blockError (s : Finset ι) (U L : ι → ℝ) : ℝ :=
  ∑ j ∈ s, (U j - L j) * ∏ i ∈ s.erase j, U i

lemma blockError_nonneg (s : Finset ι) (U L : ι → ℝ)
    (hU : ∀ i ∈ s, 0 ≤ U i) (hLU : ∀ i ∈ s, L i ≤ U i) :
    0 ≤ blockError s U L := by
  apply Finset.sum_nonneg
  intro i hi
  exact mul_nonneg (sub_nonneg.mpr (hLU i hi))
    (Finset.prod_nonneg fun j hj => hU j (Finset.mem_of_mem_erase hj))

lemma blockError_insert (s : Finset ι) (a : ι) (ha : a ∉ s) (U L : ι → ℝ) :
    blockError (insert a s) U L =
      (U a - L a) * (∏ i ∈ s, U i) + U a * blockError s U L := by
  unfold blockError
  rw [Finset.sum_insert ha]
  simp only [Finset.erase_insert ha]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have haj : a ≠ j := by
    intro h
    exact ha (h ▸ hj)
  have hae : a ∉ s.erase j := fun h => ha (Finset.mem_of_mem_erase h)
  rw [Finset.erase_insert_of_ne haj, Finset.prod_insert hae]
  ring

/-- A finite product difference is bounded by the sum of one-block losses. -/
theorem prod_sub_prod_le_blockError (s : Finset ι) (U I : ι → ℝ)
    (hI : ∀ i ∈ s, 0 ≤ I i) (hIU : ∀ i ∈ s, I i ≤ U i) :
    (∏ i ∈ s, U i) - (∏ i ∈ s, I i) ≤ blockError s U I := by
  induction s using Finset.induction_on with
  | empty => simp [blockError]
  | @insert a s ha ih =>
      have hIs : ∀ i ∈ s, 0 ≤ I i := fun i hi => hI i (Finset.mem_insert_of_mem hi)
      have hIUs : ∀ i ∈ s, I i ≤ U i := fun i hi => hIU i (Finset.mem_insert_of_mem hi)
      have hIa := hI a (Finset.mem_insert_self a s)
      have hIUa := hIU a (Finset.mem_insert_self a s)
      have hUs : ∀ i ∈ s, 0 ≤ U i := fun i hi => (hIs i hi).trans (hIUs i hi)
      have hE : 0 ≤ blockError s U I := blockError_nonneg s U I hUs hIUs
      have hind := mul_le_mul_of_nonneg_left (ih hIs hIUs) hIa
      have hdiff := mul_nonneg (sub_nonneg.mpr hIUa) hE
      rw [Finset.prod_insert ha, Finset.prod_insert ha, blockError_insert s a ha]
      nlinarith

/-- The block Bonferroni lower expression is valid even if a lower bound is negative. -/
theorem block_sieve_bounds (s : Finset ι) (U I L : ι → ℝ)
    (hI : ∀ i ∈ s, 0 ≤ I i) (hIU : ∀ i ∈ s, I i ≤ U i)
    (hLI : ∀ i ∈ s, L i ≤ I i) :
    (∏ i ∈ s, U i) - blockError s U L ≤ (∏ i ∈ s, I i) ∧
      (∏ i ∈ s, I i) ≤ (∏ i ∈ s, U i) := by
  have hUs : ∀ i ∈ s, 0 ≤ U i := fun i hi => (hI i hi).trans (hIU i hi)
  have herr : blockError s U I ≤ blockError s U L := by
    apply Finset.sum_le_sum
    intro j hj
    apply mul_le_mul_of_nonneg_right (sub_le_sub_left (hLI j hj) (U j))
    exact Finset.prod_nonneg fun i hi => hUs i (Finset.mem_of_mem_erase hi)
  constructor
  · have h := (prod_sub_prod_le_blockError s U I hI hIU).trans herr
    linarith
  · exact Finset.prod_le_prod₀ hI hIU

/-- Positive weighted mass contains an actual positive-weight term. -/
theorem exists_positive_term (s : Finset ι) (w : ι → ℝ)
    (h : 0 < ∑ i ∈ s, w i) : ∃ i ∈ s, 0 < w i := by
  by_contra hn
  push Not at hn
  have hsum : ∑ i ∈ s, w i ≤ 0 := Finset.sum_nonpos hn
  linarith

/-- If weights vanish outside the desired predicate, positive mass supplies a witness. -/
theorem exists_of_positive_weighted_count (s : Finset ι) (w : ι → ℝ) (P : ι → Prop)
    (hsupport : ∀ i ∈ s, ¬ P i → w i = 0)
    (hcount : 0 < ∑ i ∈ s, w i) : ∃ i ∈ s, P i := by
  obtain ⟨i, hi, hwi⟩ := exists_positive_term s w hcount
  refine ⟨i, hi, ?_⟩
  by_contra hn
  rw [hsupport i hi hn] at hwi
  exact (lt_irrefl 0 hwi)

/-- Quantitative weighted-to-unweighted counting, with an explicit per-point bound. -/
theorem weighted_count_le_card_mul (s : Finset ι) (w : ι → ℝ) (P : ι → Prop)
    [DecidablePred P] (M : ℝ)
    (hsupport : ∀ i ∈ s, ¬ P i → w i = 0)
    (hbound : ∀ i ∈ s, P i → w i ≤ M) :
    (∑ i ∈ s, w i) ≤ ((s.filter P).card : ℝ) * M := by
  calc
    (∑ i ∈ s, w i) ≤ ∑ i ∈ s, if P i then M else 0 := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases hp : P i
      · simp only [hp, ↓reduceIte]
        exact hbound i hi hp
      · simp [hp, hsupport i hi hp]
    _ = ((s.filter P).card : ℝ) * M := by
      rw [← Finset.sum_filter]
      simp

/-- The final error absorption is genuinely quantitative; its estimates are explicit inputs. -/
theorem absorb_two_errors (c E ε η scale count : ℝ)
    (hc : 0 < c) (hscale : 0 < scale) (hEε : E * ε ≤ c / 4)
    (hη : η ≤ c / 4) (hlower : (c - E * ε - η) * scale ≤ count) :
    c / 2 * scale ≤ count ∧ 0 < count := by
  have hcoeff : c / 2 ≤ c - E * ε - η := by linarith
  have hmain : c / 2 * scale ≤ count :=
    (mul_le_mul_of_nonneg_right hcoeff hscale.le).trans hlower
  exact ⟨hmain, (mul_pos (by linarith) hscale).trans_le hmain⟩

end G5.RootSieveAssembly

#print axioms G5.RootSieveAssembly.block_sieve_bounds
#print axioms G5.RootSieveAssembly.exists_of_positive_weighted_count
#print axioms G5.RootSieveAssembly.absorb_two_errors
