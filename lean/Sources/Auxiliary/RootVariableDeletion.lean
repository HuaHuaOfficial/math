import RootOldEuler

/-! The loss from a bounded number of varying deleted primes is uniform. -/
noncomputable section
open Finset
open scoped Classical
namespace G5.RootVariableDeletion
open G5.RootOldEuler G5.RootMixedEuler G5.RootNormEuler

theorem original_family (n : ℕ) (hn : 3≤n) (O : Finset ℕ) (b : ℕ) :
    ∃ C L : ℝ, 0<C ∧ 1<L ∧ ∀ Z : ℕ, L≤Z →
      ∀ T : Finset ℕ, T.card≤b → ∀ j : ℕ, j≤4 →
      ∀ s : ℕ → Finset (Fin 4),
      (∀ p ∈ goodPrimes (4*(n+5):ℤ) Z, j≤(s p).card) →
      mixed (4*(n+5):ℤ) ((goodPrimes (4*(n+5):ℤ) Z\O)\T) s j ≤
        C/(Real.log Z)^(j+1) := by
  obtain ⟨C,L,hC,hL,h⟩ := original_family_without n hn O
  refine ⟨(2:ℝ)^b*C,L,by positivity,hL,?_⟩
  intro Z hZ T hT j hj s hs
  have hgood : ∀ p ∈ goodPrimes (4*(n+5):ℤ) Z\O, AstraLocal.good (4*(n+5)) p :=
    fun p hp ↦ (mem_goodPrimes.mp (mem_sdiff.mp hp).1).2
  calc
    _ ≤ (2:ℝ)^T.card*mixed (4*(n+5)) (goodPrimes (4*(n+5):ℤ) Z\O) s j :=
      remove_bound _ T hgood s j
    _ ≤ (2:ℝ)^b*mixed (4*(n+5)) (goodPrimes (4*(n+5):ℤ) Z\O) s j :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hT) (mixed_nonneg hgood s j)
    _ ≤ (2:ℝ)^b*(C/(Real.log Z)^(j+1)) :=
      mul_le_mul_of_nonneg_left (h Z hZ j hj s hs) (by positivity)
    _ = _ := by ring

end G5.RootVariableDeletion
#print axioms G5.RootVariableDeletion.original_family
