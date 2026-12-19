import ReciprocalSums.Sieve.RootBoxUniform

/-! Polynomial bounds for the actual local normalizing factor. -/
noncomputable section
open scoped BigOperators Classical
namespace G5.RootNormalization
open G5.RootBoxSieve

theorem normalizer_one {p : ℕ} (hp : 2≤p) : 1≤ReciprocalSums.Arithmetic.Local.normalizer p := by
  have hp' : (2:ℝ)≤p := by exact_mod_cast hp
  unfold ReciprocalSums.Arithmetic.Local.normalizer
  apply (le_div_iff₀ (by linarith : (0:ℝ)<p-1)).mpr
  linarith

theorem all_normalizers (n : ℕ) (hn : 1≤n) :
    (∏ p ∈ Finset.Icc 2 n, ReciprocalSums.Arithmetic.Local.normalizer p) = (n:ℝ) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n=0
    · subst n
      norm_num [ReciprocalSums.Arithmetic.Local.normalizer]
    · rw [Finset.prod_Icc_succ_top (by omega), ih (by omega)]
      simp only [ReciprocalSums.Arithmetic.Local.normalizer,Nat.cast_add,Nat.cast_one]
      have hn0 : (n:ℝ)≠0 := by exact_mod_cast h
      simp only [add_sub_cancel_right]
      field_simp

theorem subset_normalizers (Z : ℕ) (hZ : 1≤Z) (S : Finset ℕ)
    (hS : ∀ p ∈ S, 2≤p ∧ p≤Z) :
    (∏ p ∈ S, ReciprocalSums.Arithmetic.Local.normalizer p) ≤ (Z:ℝ) := by
  rw [← all_normalizers Z hZ]
  apply Finset.prod_le_prod_of_subset_of_one_le₀
  · intro p hp
    exact Finset.mem_Icc.mpr (hS p hp)
  · intro p hp
    exact (normalizer_one (hS p hp).1).trans' (by norm_num)
  · intro p hp _
    exact normalizer_one (Finset.mem_Icc.mp hp).1

theorem normalizing_bound (Z : ℕ) (hZ : 1≤Z) (S : Finset ℕ)
    (hS : ∀ p ∈ S, 2≤p ∧ p≤Z) (s : ℕ → Finset (Fin 4)) (j : ℕ) :
    normalizing S s j ≤ (Z:ℝ)^4 := by
  have hnonneg : ∀ p ∈ S, 0≤ReciprocalSums.Arithmetic.Local.normalizer p :=
    fun p hp ↦ (show (0:ℝ)≤1 by norm_num).trans (normalizer_one (hS p hp).1)
  calc
    _ ≤ ∏ p ∈ S, ReciprocalSums.Arithmetic.Local.normalizer p^4 := by
      apply Finset.prod_le_prod₀
      · intro p hp
        exact pow_nonneg (hnonneg p hp) _
      · intro p hp
        apply pow_le_pow_right₀ (normalizer_one (hS p hp).1)
        have hcard : (s p).card≤4 := by simpa using (s p).card_le_univ
        omega
    _ = (∏ p ∈ S, ReciprocalSums.Arithmetic.Local.normalizer p)^4 := Finset.prod_pow _ _ _
    _ ≤ _ := by
      have hh := subset_normalizers Z hZ S hS
      gcongr
      exact Finset.prod_nonneg hnonneg

end G5.RootNormalization
