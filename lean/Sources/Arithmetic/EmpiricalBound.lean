import AstraEmpirical

/-! A two-sided error estimate for the actual avoidance count, with an
explicit independent-model tail and the actual intersection errors. -/
open Finset G5.RootBonferroni G5.RootSieveModel G5.RootSieveExpectation
open scoped Classical
noncomputable section
namespace AstraCramer

variable {α ι : Type*} [Fintype ι] [DecidableEq ι]

def transferCost (n m : ℕ) (Y μ δ : ℝ) :=
  truncCost n (2*m+1) * δ + Y * (Real.exp (2*μ) / (2:ℝ)^(2*m+1))

theorem weighted_avoid (Ω : Finset α) (bad : ι → α → Prop) :
    (∑ x ∈ Ω, (1:ℝ)*avoidance (hitCount univ (fun i => bad i x))) = avoid Ω bad := by
  refine sum_congr rfl ?_
  intro x _
  simp [avoidance,hitCount_eq_zero_iff]

theorem bonferroni_error (Ω : Finset α) (bad : ι → α → Prop) (g : ι → ℝ)
    (m : ℕ) (hg : ∀ i, 0 ≤ g i) (hg' : ∀ i, g i ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ T : Finset ι, T.card ≤ 2*m+1 →
      |intersection Ω bad T - (Ω.card:ℝ) * ∏ i ∈ T, g i| ≤ δ) :
    |avoid Ω bad - (Ω.card:ℝ) * ∏ i, (1-g i)| ≤
      transferCost (Fintype.card ι) m Ω.card (∑ i, g i) δ := by
  obtain ⟨ha,hb⟩ := weighted_subset_bounds Ω (fun _ => (1:ℝ)) univ bad m (fun _ _ => zero_le_one)
  rw [weighted_avoid] at ha hb
  have hu := (abs_le.mp (truncation_error Ω bad g
    (show 2*m ≤ 2*m+1 by omega) hδ h)).2
  have hl := (abs_le.mp (truncation_error Ω bad g le_rfl hδ h)).1
  obtain ⟨hm1,hm2⟩ := model_bounds g m hg hg'
  have ht : modelTruncation g (2*m) - modelTruncation g (2*m+1) ≤
      Real.exp (2*∑ i, g i) / (2:ℝ)^(2*m+1) := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact model_gap_exp_bound g m hg
  have hx : 0 ≤ (Ω.card:ℝ) := Nat.cast_nonneg _
  have ht' := mul_le_mul_of_nonneg_left ht hx
  have hm1' := mul_le_mul_of_nonneg_left hm1 hx
  have hm2' := mul_le_mul_of_nonneg_left hm2 hx
  unfold transferCost
  rw [mul_sub] at ht'
  exact abs_le.mpr ⟨by linarith only [hl,ha,ht',hm2'],by linarith only [hu,hb,ht',hm1']⟩

end AstraCramer
#check AstraCramer.bonferroni_error
#print axioms AstraCramer.weighted_avoid
#print axioms AstraCramer.bonferroni_error
