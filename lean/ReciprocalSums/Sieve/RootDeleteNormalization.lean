import ReciprocalSums.Sieve.RootNormalization

/-! Restoring omitted normalization factors costs at most 16 per omitted prime. -/
noncomputable section
open Finset
open scoped BigOperators Classical
namespace G5.RootDeleteNormalization
open G5.RootBoxSieve G5.RootNormalization

theorem factor_bound {p : ℕ} (hp : 2≤p) (s : Finset (Fin 4)) (j : ℕ) :
    0≤ReciprocalSums.Arithmetic.Local.normalizer p^(s.card-j) ∧ ReciprocalSums.Arithmetic.Local.normalizer p^(s.card-j)≤16 := by
  have h0 : 0≤ReciprocalSums.Arithmetic.Local.normalizer p := (show (0:ℝ)≤1 by norm_num).trans (normalizer_one hp)
  have hp' : (2:ℝ)≤p := by exact_mod_cast hp
  have h2 : ReciprocalSums.Arithmetic.Local.normalizer p≤2 := by
    unfold ReciprocalSums.Arithmetic.Local.normalizer
    apply (div_le_iff₀ (by linarith : (0:ℝ)<p-1)).mpr
    linarith
  have hc : s.card≤4 := by simpa using s.card_le_univ
  refine ⟨pow_nonneg h0 _,?_⟩
  exact (pow_le_pow_left₀ h0 h2 _).trans
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by omega : s.card-j≤4)).trans_eq (by norm_num))

theorem restore_bound (S T : Finset ℕ) (hS : ∀ p∈S,2≤p)
    (s : ℕ → Finset (Fin 4)) (j : ℕ) :
    normalizing S s j ≤ (16:ℝ)^T.card*normalizing (S\T) s j := by
  have hd : Disjoint (S\T) (S∩T) := by
    apply disjoint_left.mpr
    intro p hp hq
    exact (mem_sdiff.mp hp).2 (mem_inter.mp hq).2
  have he : normalizing (S\T) s j*normalizing (S∩T) s j=normalizing S s j := by
    unfold normalizing
    rw [← prod_union hd]
    congr 1
    ext p
    simp only [mem_union,mem_sdiff,mem_inter]
    tauto
  have hi : normalizing (S∩T) s j≤(16:ℝ)^T.card := by
    calc
      _ ≤ ∏ _p∈S∩T,(16:ℝ) := prod_le_prod₀
        (fun p hp ↦ (factor_bound (hS p (mem_inter.mp hp).1) (s p) j).1)
        (fun p hp ↦ (factor_bound (hS p (mem_inter.mp hp).1) (s p) j).2)
      _ = (16:ℝ)^(S∩T).card := by simp
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (card_le_card inter_subset_right)
  have hs : 0≤normalizing (S\T) s j :=
    prod_nonneg (fun p hp ↦ (factor_bound (hS p (mem_sdiff.mp hp).1) (s p) j).1)
  have hh := mul_le_mul_of_nonneg_left hi hs
  rw [he] at hh
  simpa only [mul_comm] using hh

end G5.RootDeleteNormalization
