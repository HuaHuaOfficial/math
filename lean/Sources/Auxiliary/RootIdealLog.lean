import AstraIdealHarmonic

/-! A logarithmic lower bound for the actual harmonic sum of integral ideals. -/
noncomputable section
namespace G5.RootIdealLog
open Ideal NumberField Filter
open scoped Classical
open G5.AstraFrob

variable (K : Type*) [Field K] [NumberField K]

theorem mass_mono {X Y : ℝ} (h : X ≤ Y) : mass K X ≤ mass K Y := by
  exact Finset.sum_le_sum_of_subset_of_nonneg (ball_mono K h)
    (fun I _ _ ↦ weight_nonneg I)

theorem logarithmic_lower :
    ∃ c L : ℝ, 0 < c ∧ 1 < L ∧
      ∀ X ≥ L, c * Real.log X ≤ mass K X := by
  obtain ⟨R, hR, a, b, ha, hb, h⟩ := (geometric_bounds K).exists
  have pr : 0 < R := zero_lt_one.trans hR
  have hl : 0 < Real.log R := Real.log_pos hR
  refine ⟨a / (4 * Real.log R), R ^ 4, by positivity,
    one_lt_pow₀ hR (by norm_num), ?_⟩
  intro X hX
  have px : 0 < X := (pow_pos pr 4).trans_le hX
  have hx : 4 * Real.log R ≤ Real.log X := by
    simpa using Real.log_le_log (pow_pos pr 4) hX
  let t : ℝ := Real.log X / (2 * Real.log R)
  have ht : 2 ≤ t := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  let n : ℕ := ⌊t⌋₊
  have hn : (n : ℝ) ≤ t := Nat.floor_le (by linarith)
  have hnt : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
  have ht' : t * (2 * Real.log R) = Real.log X := by
    dsimp [t]
    exact div_mul_cancel₀ _ (by positivity)
  have hnlow : Real.log X ≤ 4 * Real.log R * (n : ℝ) := by
    have hnt' : t ≤ 2 * (n : ℝ) := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hnt' (le_of_lt hl)]
  have hnhigh : ((n : ℝ) + 1) * Real.log R ≤ Real.log X := by
    have hnt' : (n : ℝ) + 1 ≤ 2 * t := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hnt' (le_of_lt hl)]
  have hpow : R ^ (n + 1) ≤ X := by
    apply (Real.log_le_log_iff (pow_pos pr _) px).mp
    simpa only [Real.log_pow, Nat.cast_add, Nat.cast_one] using hnhigh
  have hbnd := (h n).1
  have hm := mass_mono K hpow
  have hcalc : (a / (4 * Real.log R)) * Real.log X ≤ (n : ℝ) * a := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hnlow ha.le]
  exact hcalc.trans (hbnd.trans hm)

end G5.RootIdealLog
#print axioms G5.RootIdealLog.logarithmic_lower
