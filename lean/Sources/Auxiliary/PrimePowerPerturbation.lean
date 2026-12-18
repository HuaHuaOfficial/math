import Mathlib

open Finset
noncomputable section
open scoped Classical
namespace DotsPrimePower

def properPowers (N : ℕ) : Finset ℕ :=
  (range (N+1)).filter (fun n => IsPrimePow n ∧ ¬n.Prime)

theorem card_properPowers (N : ℕ) :
    (properPowers N).card ≤ (N.sqrt+1)*(Nat.log 2 N+1) := by
  let S := (range (N.sqrt+1)) ×ˢ (range (Nat.log 2 N+1))
  let f : ℕ × ℕ → ℕ := fun t => t.1^t.2
  have hS : properPowers N ⊆ S.image f := by
    intro n hn
    rw [properPowers,mem_filter,mem_range] at hn
    obtain ⟨p,k,hp,hk,hpn⟩ := (isPrimePow_nat_iff n).mp hn.2.1
    have hk₂ : 2≤k := by
      by_contra! hs
      have hk1 : k=1 := by omega
      rw [←hpn,hk1,pow_one] at hn
      exact hn.2.2 hp
    have hpow : p^k ≤ N := by omega
    have hps : p ≤ N.sqrt := Nat.le_sqrt'.mpr
      ((Nat.pow_le_pow_right hp.pos hk₂).trans hpow)
    have hkl : k ≤ Nat.log 2 N :=
      Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left hp.two_le _).trans hpow)
    refine mem_image.mpr ⟨(p,k),?_,hpn⟩
    exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  exact (card_le_card hS).trans (card_image_le.trans (by simp [S]))

def correction (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n - if n.Prime then Real.log (n:ℝ) else 0

theorem correction_eq_zero {n : ℕ} (hn : ¬(IsPrimePow n ∧ ¬n.Prime)) :
    correction n=0 := by
  by_cases hp : n.Prime
  · simp [correction,hp,ArithmeticFunction.vonMangoldt_apply_prime hp]
  · have hpow : ¬ IsPrimePow n := fun h => hn ⟨h,hp⟩
    simp [correction,hp,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpow]

theorem correction_prefix_bound {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ range (N+1), |correction n|)
      ≤ (((N.sqrt+1)*(Nat.log 2 N+1):ℕ):ℝ)*Real.log (N:ℝ) := by
  have hfilter :
      (∑ n ∈ properPowers N, |correction n|) = (∑ n ∈ range (N+1), |correction n|) := by
    rw [properPowers, sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases hn : IsPrimePow n ∧ ¬n.Prime
    · simp [hn]
    · simp [hn,correction_eq_zero hn]
  have hlog : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  rw [← hfilter]
  calc
    _ ≤ ∑ n ∈ properPowers N, Real.log (N:ℝ) := by
      apply sum_le_sum
      intro n hn
      rw [properPowers,mem_filter,mem_range] at hn
      obtain ⟨p,k,hp,hk,hpn⟩ := (isPrimePow_nat_iff n).mp hn.2.1
      have hp0 : 0 < n := hpn ▸ pow_pos hp.pos _
      have hnN : n ≤ N := by omega
      have hpif : (if n.Prime then Real.log (n:ℝ) else 0)=0 := by simp [hn.2.2]
      simp only [correction,hpif, sub_zero,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast hp0) (by exact_mod_cast hnN))
    _ = ((properPowers N).card:ℝ)*Real.log (N:ℝ) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_properPowers N) hlog

#print axioms card_properPowers
#print axioms correction_prefix_bound
end DotsPrimePower
