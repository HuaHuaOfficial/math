import RootSieveExpectation

/-! The empirical error in a single explicit Bonferroni truncation. -/
open Finset G5.RootBonferroni G5.RootSieveModel G5.RootSieveExpectation
open scoped Classical
noncomputable section
namespace AstraCramer

variable {α ι : Type*} [DecidableEq ι]

def intersection (Ω : Finset α) (bad : ι → α → Prop) (T : Finset ι) :=
  ∑ x ∈ Ω, if ∀ i ∈ T, bad i x then (1 : ℝ) else 0

variable [Fintype ι]

def avoid (Ω : Finset α) (bad : ι → α → Prop) :=
  ∑ x ∈ Ω, if ∀ i, ¬ bad i x then (1 : ℝ) else 0

def truncCost (n L : ℕ) := ((L:ℝ)+1)*((n:ℝ)+1)^L

omit [DecidableEq ι] in
theorem cardwise_error (Ω : Finset α) (bad : ι → α → Prop) (g : ι → ℝ)
    {L k : ℕ} (hk : k ≤ L) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ T : Finset ι, T.card ≤ L →
      |intersection Ω bad T - (Ω.card:ℝ) * ∏ i ∈ T, g i| ≤ δ) :
    |(∑ T ∈ univ.powersetCard k, intersection Ω bad T) -
      (Ω.card:ℝ) * elementary univ g k| ≤ ((Fintype.card ι:ℝ)+1)^L * δ := by
  unfold elementary
  rw [mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_sum (fun T hT => h T ((mem_powersetCard.mp hT).2.le.trans hk))).trans ?_
  rw [sum_const,nsmul_eq_mul,card_powersetCard,card_univ]
  have hc : (Fintype.card ι).choose k ≤ (Fintype.card ι+1)^L :=
    (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (Nat.le_succ _) k).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) hk))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hδ

theorem truncation_error (Ω : Finset α) (bad : ι → α → Prop) (g : ι → ℝ)
    {L m : ℕ} (hm : m ≤ L) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ T : Finset ι, T.card ≤ L →
      |intersection Ω bad T - (Ω.card:ℝ) * ∏ i ∈ T, g i| ≤ δ) :
    |(∑ x ∈ Ω, (1:ℝ) * subsetTruncation univ (fun i => bad i x) m) -
      (Ω.card:ℝ) * modelTruncation g m| ≤ truncCost (Fintype.card ι) L * δ := by
  rw [expectation_expansion,modelTruncation,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  let B := ((Fintype.card ι:ℝ)+1)^L * δ
  refine le_trans ?_ (show ∑ _k ∈ range (m+1), B ≤ truncCost (Fintype.card ι) L * δ from ?_)
  · refine sum_le_sum ?_
    intro k hk
    have h1 := cardwise_error Ω bad g ((Nat.le_of_lt_succ (mem_range.mp hk)).trans hm) hδ h
    rw [mul_left_comm (Ω.card:ℝ),← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    simpa only [intersection,one_mul,B] using h1
  · rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one,truncCost,mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hm)
      (show 0 ≤ B by unfold B; positivity)

end AstraCramer
#check AstraCramer.truncation_error
#print axioms AstraCramer.cardwise_error
#print axioms AstraCramer.truncation_error
