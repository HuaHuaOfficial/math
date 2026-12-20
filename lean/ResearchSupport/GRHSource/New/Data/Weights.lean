import ResearchSupport.GRHSource.New.Data.Magnitudes

/-! Set-up for this proof: size bookkeeping for the data of this proof.

This file: Size comparisons among nominal weights and weights of the lifts. -/

open Real Set

namespace Data

variable {P} (D : Data P) {j : ℕ} (hj : j ≤ 2 * D.m) (σ : D.Φ)
attribute [local simp] w nominalWeight b₁ b₂

private lemma weightScales (D : Data P) :
    100 ≤ D.logX ∧ 1e6 * D.logX ≤ D.logX₁ ∧ 1e6 * D.logX₁ ≤ D.logB :=
  ⟨by linarith only [(c_ge (P := P)).1, D.scale.1, D.scale.2.1], D.scale.2.2.1, D.scale.2.2.2.1⟩

private lemma x_pow_fortyTwo (D : Data P) : D.x ^ 42 = exp (42 * D.logX) := by
  change exp D.logX ^ (42 : ℕ) = exp (42 * D.logX)
  rw [← Real.exp_nat_mul] <;> norm_num

private lemma conductor_bound_12 (D : Data P) : (D.N₁ : ℝ) ≤ exp (12 * D.logX) := by
  have hN₀ : (P.N₀ : ℝ) ≤ exp D.logB.log := by
    linarith only [Real.add_one_le_exp D.logB.log, (c_ge (P := P)).1,
      (c_ge (P := P)).2.1, D.scale.1]
  have ht := (inferInstance : D.HasLogUpper (towerDeg D.s) (11 * D.logX + D.logB.log / 5)).out
  have ht' : (towerDeg D.s : ℝ) ≤ exp (11 * D.logX + D.logB.log / 5) := (le_abs_self _).trans ht
  calc
    (D.N₁ : ℝ) = (P.N₀ : ℝ) * (towerDeg D.s : ℝ) := Nat.cast_mul _ _
    _ ≤ exp D.logB.log * exp (11 * D.logX + D.logB.log / 5) :=
      mul_le_mul hN₀ ht' (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ ≤ exp (12 * D.logX) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [D.scale.2.1, (weightScales D).1])

private lemma mulWeight_roundBounds (D : Data P) :
    D.x * D.b ≤ (D.a : ℝ) ∧ (D.a : ℝ) ≤ D.x * D.b + D.N₁ := by
  letI : D.HasLogLower (D.x * D.b) (D.logX + D.logB) := ⟨by
    change exp (D.logX + D.logB) ≤ exp D.logX * exp D.logB
    rw [Real.exp_add]⟩
  exact D.roundUp_mem_Icc (F := D.x * D.b)

private lemma a_div_exp_lower (D : Data P) (t : ℝ) :
    exp (D.logX + D.logB - t) ≤ (D.a : ℝ) / exp t := by
  apply (le_div_iff₀ (Real.exp_pos t)).2
  rw [← Real.exp_add, sub_add_cancel, Real.exp_add]
  exact (mulWeight_roundBounds D).1

private lemma a_div_round_upper (D : Data P) (t : ℝ) :
    (D.roundUp ((D.a : ℝ) / exp t) : ℝ) ≤ (D.a : ℝ) / exp t + D.N₁ := by
  letI : D.HasLogLower ((D.a : ℝ) / exp t) (D.logX + D.logB - t) := ⟨a_div_exp_lower D t⟩
  exact (D.roundUp_mem_Icc (F := (D.a : ℝ) / exp t)).2

lemma nominalWeight_mem_Icc :
  D.nominalWeight σ ∈ Icc (D.a / D.x₁) (D.a / D.x) := by
  have hx : D.x ≤ D.x₁ := Real.exp_le_exp.mpr (by linarith only [(weightScales D).1, (weightScales D).2.1])
  have h := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) D.a) (Real.exp_pos D.logX) hx
  by_cases hs : σ ∈ D.thick
  · simp only [nominalWeight, if_pos hs]
    exact ⟨h, le_rfl⟩
  · simp only [nominalWeight, if_neg hs]
    exact ⟨le_rfl, h⟩

instance {u} : D.HasLogBound u (D.nominalWeight σ) (D.logB + ite u 1 (-D.logX₁)) :=
  .of_mem_Icc _ _ (nominalWeight_mem_Icc ..)

@[simp, bound] lemma nominalWeight_nonneg : 0 ≤ D.nominalWeight σ := (HasLogBound.pos D).le

/-- At every infinite place σ of E, the nominal weight w(σ) = `Data.nominalWeight` σ satisfies w(σ)
+ x⁴² ≤ 2b. -/
lemma nominalWeight_add_le : D.nominalWeight σ + D.x ^ 42 ≤ 2 * D.b := by
  have hN : (D.N₁ : ℝ) / D.x ≤ exp (42 * D.logX) := by
    apply (div_le_iff₀ (Real.exp_pos D.logX)).2
    change (D.N₁ : ℝ) ≤ exp (42 * D.logX) * exp D.logX
    rw [← Real.exp_add]
    exact (conductor_bound_12 D).trans (Real.exp_le_exp.mpr (by linarith only [(weightScales D).1]))
  have ha : (D.a : ℝ) / D.x ≤ D.b + D.N₁ / D.x := calc
    (D.a : ℝ) / D.x ≤ (D.x * D.b + D.N₁) / D.x :=
      div_le_div_of_nonneg_right (mulWeight_roundBounds D).2 (Real.exp_pos _).le
    _ = D.b + D.N₁ / D.x := by
      have hx : D.x ≠ 0 := Real.exp_ne_zero _
      field_simp <;> ring
  have hb : (2 : ℝ) * exp (42 * D.logX) ≤ D.b := calc
    (2 : ℝ) * exp (42 * D.logX) ≤ exp D.logX * exp (42 * D.logX) :=
      mul_le_mul_of_nonneg_right (by
        linarith only [(weightScales D).1, Real.add_one_le_exp D.logX]) (Real.exp_pos _).le
    _ ≤ D.b := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by
        linarith only [(weightScales D).1, (weightScales D).2.1, (weightScales D).2.2])
  rw [x_pow_fortyTwo]
  linarith only [(nominalWeight_mem_Icc D σ).2, hN, ha, hb]

lemma nominalWeight_le_w_sub j σ : D.nominalWeight σ ≤
  D.w j σ - D.h₂ := by simp; split <;> grw [← D.roundUp_mem_Icc.1] <;> bound

include hj

/-- For j ≤ 2m and every infinite place σ of E, the weight w_j(σ) exceeds the nominal weight
w(σ) by at most x^42. -/
lemma w_le_nominalWeight_add : D.w j σ ≤ D.nominalWeight σ + D.x ^ 42 := by
  have hm := (inferInstance : D.HasLogUpper D.m (D.logX / 2 + 2)).out
  have hh := (inferInstance : D.HasLogUpper D.h (40 * D.logX + 27)).out
  have hh₂ := (inferInstance : D.HasLogUpper D.h₂ (40 * D.logX + 25)).out
  have hm' : (D.m : ℝ) ≤ exp (D.logX / 2 + 2) := (le_abs_self _).trans hm
  have hh' : (D.h : ℝ) ≤ exp (40 * D.logX + 27) := (le_abs_self _).trans hh
  have hh₂' : (D.h₂ : ℝ) ≤ exp (40 * D.logX + 25) := (le_abs_self _).trans hh₂
  have hmh : 2 * (D.m : ℝ) * (D.h : ℝ) ≤ exp (41 * D.logX) := calc
    2 * (D.m : ℝ) * (D.h : ℝ) ≤ 2 * exp (D.logX / 2 + 2) * exp (40 * D.logX + 27) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hm' (by norm_num)) hh'
        (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Real.exp_pos _).le)
    _ ≤ exp 1 * exp (D.logX / 2 + 2) * exp (40 * D.logX + 27) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_of_lt Real.exp_one_gt_two) (Real.exp_pos _).le) (Real.exp_pos _).le
    _ ≤ exp (41 * D.logX) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [(weightScales D).1])
  have hN : (D.N₁ : ℝ) ≤ exp (41 * D.logX) :=
    (conductor_bound_12 D).trans (Real.exp_le_exp.mpr (by linarith only [(weightScales D).1]))
  have h2 : (D.h₂ : ℝ) ≤ exp (41 * D.logX) :=
    hh₂'.trans (Real.exp_le_exp.mpr (by linarith only [(weightScales D).1]))
  have htotal : (D.N₁ : ℝ) + 2 * (D.m : ℝ) * (D.h : ℝ) + (D.h₂ : ℝ) ≤ D.x ^ 42 := calc
    _ ≤ 3 * exp (41 * D.logX) := by linarith only [hN, hmh, h2]
    _ ≤ exp D.logX * exp (41 * D.logX) := mul_le_mul_of_nonneg_right (by
      linarith only [(weightScales D).1, Real.add_one_le_exp D.logX]) (Real.exp_pos _).le
    _ = D.x ^ 42 := by
      rw [← Real.exp_add, x_pow_fortyTwo]
      congr 1
      ring
  have hjR : (j : ℝ) ≤ 2 * (D.m : ℝ) := by exact_mod_cast hj
  have hJ := mul_le_mul_of_nonneg_right hjR (Nat.cast_nonneg (α := ℝ) D.h)
  by_cases hs : σ ∈ D.thick
  · rw [w, if_pos hs, nominalWeight, if_pos hs]
    push_cast
    have hr := a_div_round_upper D D.logX
    change (D.b₁ : ℝ) ≤ (D.a : ℝ) / D.x + D.N₁ at hr
    linarith only [hr, hJ, htotal]
  · rw [w, if_neg hs, nominalWeight, if_neg hs]
    push_cast
    have hr := a_div_round_upper D D.logX₁
    change (D.b₂ : ℝ) ≤ (D.a : ℝ) / D.x₁ + D.N₁ at hr
    linarith only [hr, hJ, htotal]

/-- For j ≤ 2m and every infinite place σ of E, the weight w_j(σ) is at most 2b. -/
lemma w_le_two_mul_b :
  D.w j σ ≤ 2 * D.b := by grw [w_le_nominalWeight_add _ hj, nominalWeight_add_le]

instance : D.HasLogUpper (D.w 0 σ) (2 + D.logB) :=
  hasLogUpper_of_le_of_nonneg (D.w_le_two_mul_b bot_le _)

instance {l} [D.HasLogLower (D.nominalWeight σ) l] :
  D.HasLogLower (D.w j σ) l := by grind [HasLogBound, D.nominalWeight_le_w_sub j σ]

/-- For j ≤ 2m and every infinite place σ of E, log w_j(σ) ≤ log w(σ) + 1/x, where w_j is the j-th
weight and w = `Data.nominalWeight` is the nominal weight. -/
lemma log_w_le : log (D.w j σ) ≤ log (D.nominalWeight σ) + D.x⁻¹ := by
  have hnom₀ : 0 < D.nominalWeight σ := HasLogBound.pos D
  have hnom := (a_div_exp_lower D D.logX₁).trans (nominalWeight_mem_Icc D σ).1
  have hw₀ : 0 < (D.w j σ : ℝ) := by
    linarith only [hnom₀, nominalWeight_le_w_sub D j σ, Nat.cast_nonneg (α := ℝ) D.h₂]
  have hsmall : D.x ^ 42 ≤ D.nominalWeight σ * D.x⁻¹ := by
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (Real.exp_pos D.logX)).2
    change D.x ^ 42 * exp D.logX ≤ D.nominalWeight σ
    rw [x_pow_fortyTwo, ← Real.exp_add]
    exact (Real.exp_le_exp.mpr (by linarith only [(weightScales D).1,
      (weightScales D).2.1, (weightScales D).2.2])).trans hnom
  apply (Real.log_le_iff_le_exp hw₀).2
  rw [Real.exp_add, Real.exp_log hnom₀]
  calc
    (D.w j σ : ℝ) ≤ D.nominalWeight σ + D.x ^ 42 := w_le_nominalWeight_add D hj σ
    _ ≤ D.nominalWeight σ + D.nominalWeight σ * D.x⁻¹ := add_le_add le_rfl hsmall
    _ = D.nominalWeight σ * (1 + D.x⁻¹) := by ring
    _ ≤ D.nominalWeight σ * exp D.x⁻¹ :=
      mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp D.x⁻¹]) hnom₀.le

-- Adapted from grh-compact for this module tree. See THIRD_PARTY.md and third_party/grh-compact/NOTICE.
