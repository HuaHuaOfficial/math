import ResearchSupport.GRHSource.New.Exchange.CrudeModularData

/-! Part of: Scaled Hecke operators repair divisibility at inert primes pairing tops (see
New.Columns.LocalStatement).

Part of: Divisibility of the chain of theta lifts at each prime (see New.Columns.LocalStatement).

This file: Marked primes at inert p: orders of -p, parity, balance; scaled Hecke operator. Sum of
jet exponents along the chain is at least gain minus error. -/

open Nat Finset Parameters Real

variable {P} {D : Data P} {p : ℕ} (D' : Data P) {e : ℕ}

private lemma jets_scale {P : Parameters} (D : Data P) : (1000 : ℝ) ≤ D.logX := by
  linarith only [(Data.c_ge (P := P)).1, D.scale.1, D.scale.2.1]

private lemma jets_m_le_two_pow {P : Parameters} (D : Data P) : D.m ≤ 2 ^ D.s := by
  obtain ⟨e, hm, hs⟩ := D.m_pow
  rw [hm, hs]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private lemma jets_level_order {P : Parameters} (D : Data P) :
    D.x₁ ≤ (D.N : ℝ) := by
  exact (Real.exp_le_exp.mpr (by
    linarith only [jets_scale D, D.scale.2.2.1, D.scale.2.2.2.1])).trans
      (inferInstance : D.HasLogLower D.N (101 * D.logB)).out

private lemma jets_g_order {P : Parameters} (D : Data P) (n : Fin 2) :
    D.x₁ ≤ (D.g n : ℝ) := by
  exact (Real.exp_le_exp.mpr (by
    linarith only [jets_scale D, D.scale.2.2.1, D.scale.2.2.2.1])).trans
      (inferInstance : D.HasLogLower (D.g n) (10 * D.logB)).out

private lemma jets_large_log {P : Parameters} (D : Data P) : (2 : ℝ) ≤ D.logB ^ 2 := by
  have hx := jets_scale D
  have hb : (2 : ℝ) ≤ D.logB := by
    linarith only [hx, D.scale.2.2.1, D.scale.2.2.2.1]
  nlinarith only [hb, sq_nonneg (D.logB - 1)]

private lemma jets_n_cube {P : Parameters} (D : Data P) {j : ℕ} (hj : j < D.m) :
    (D.n (j + 1) : ℝ) ^ 3 ≤ D.x ^ 60 := by
  have hx := jets_scale D
  have hle : (D.n (j + 1) : ℝ) ≤ (D.n D.m : ℝ) := by exact_mod_cast D.n_mono hj
  have hn : (D.n (j + 1) : ℝ) ≤ Real.exp (6 * D.logX) :=
    hle.trans (((le_abs_self _).trans
      (inferInstance : D.HasLogUpper (D.n D.m) (5.5 * D.logX + 12)).out).trans
      (Real.exp_le_exp.mpr (by linarith only [hx])))
  calc
    _ ≤ Real.exp (6 * D.logX) ^ (3 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hn 3
    _ = Real.exp (18 * D.logX) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (60 * D.logX) := Real.exp_le_exp.mpr (by linarith only [hx])
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num [Data.x]

private lemma jets_scale_ratio {P : Parameters} (D : Data P) :
    D.x ^ 60 ≤ (D.a : ℝ) / D.x₁ / (D.m : ℝ) := by
  have hx := jets_scale D
  have hm : (D.m : ℝ) ≤ Real.exp (D.logX / 2 + 2) :=
    (le_abs_self _).trans (inferInstance : D.HasLogUpper D.m (D.logX / 2 + 2)).out
  have hm' : 0 < (D.m : ℝ) := (Real.exp_pos _).trans_le D.m_mem.1
  apply (le_div_iff₀ hm').2
  apply (le_div_iff₀ (Real.exp_pos D.logX₁)).2
  calc
    _ ≤ D.x ^ 60 * Real.exp (D.logX / 2 + 2) * D.x₁ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity)) (Real.exp_pos _).le
    _ = Real.exp (60 * D.logX + (D.logX / 2 + 2) + D.logX₁) := by
      rw [show D.x ^ 60 = Real.exp (60 * D.logX) by rw [← Real.exp_nat_mul]; norm_num [Data.x],
        ← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (D.logB + D.logX + 0) :=
      Real.exp_le_exp.mpr (by linarith only [hx, D.scale.2.2.1, D.scale.2.2.2.1])
    _ ≤ _ := (inferInstance : D.HasLogLower D.a (D.logB + D.logX + 0)).out

private lemma jets_m_ge_two {P : Parameters} (D : Data P) : 2 ≤ D.m := by
  obtain ⟨e, hm, _⟩ := D.m_pow
  rw [hm]
  simpa only [pow_one] using
    Nat.pow_le_pow_right (show 0 < (2 : ℕ) from by decide) (show 1 ≤ e + 1 from by omega)

private lemma jets_xpow {P : Parameters} (D : Data P) (r : ℕ) :
    Real.exp ((r : ℝ) * D.logX) = D.x ^ r := by rw [Real.exp_nat_mul]

private lemma jets_dim_le {P : Parameters} (D : Data P) {j : ℕ} (hj : j < D.m) :
    (D.n (j + 1) : ℝ) ≤ D.x ^ 6 ∧ (D.k : ℝ) ≤ D.x ^ 6 ∧ (D.h : ℝ) ≤ D.x ^ 41 := by
  have hx := jets_scale D
  have hle : (D.n (j + 1) : ℝ) ≤ (D.n D.m : ℝ) := by exact_mod_cast D.n_mono hj
  rw [← jets_xpow D 6, ← jets_xpow D 41]
  norm_num
  exact ⟨hle.trans (((le_abs_self _).trans
      (inferInstance : D.HasLogUpper (D.n D.m) (5.5 * D.logX + 12)).out).trans
      (Real.exp_le_exp.mpr (by linarith only [hx]))),
    ((le_abs_self _).trans (inferInstance : D.HasLogUpper D.k (5 * D.logX + 3)).out).trans
      (Real.exp_le_exp.mpr (by linarith only [hx])),
    ((le_abs_self _).trans (inferInstance : D.HasLogUpper D.h (40 * D.logX + 27)).out).trans
      (Real.exp_le_exp.mpr (by linarith only [hx]))⟩

private lemma jets_add_pow {P : Parameters} (D : Data P) {a b : ℝ} {n : ℕ}
    (ha : a ≤ D.x ^ n) (hb : b ≤ D.x ^ n) (hn : n + 1 ≤ 60) : a + b ≤ D.x ^ 60 := by
  have h2 : (2 : ℝ) ≤ D.x := by
    change 2 ≤ Real.exp D.logX
    linarith only [jets_scale D, Real.add_one_le_exp D.logX]
  calc
    _ ≤ 2 * D.x ^ n := by linarith only [ha, hb]
    _ ≤ D.x * D.x ^ n := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = D.x ^ (n + 1) := by simpa only [Nat.succ_eq_add_one] using (pow_succ' D.x n).symm
    _ ≤ _ := pow_le_pow_right₀ (by linarith only [h2]) hn

private lemma jets_low_ranks {P : Parameters} (D : Data P) {j : ℕ} (hj : j < D.m) :
    D.x ^ 42 + (D.n (j + 1) : ℝ) * (D.h : ℝ) ≤ D.x ^ 60 ∧
      (D.k : ℝ) * D.x ^ 42 + (D.n (j + 1) : ℝ) * (D.n (j + 1) : ℝ) * (D.h : ℝ) ≤ D.x ^ 60 := by
  obtain ⟨hn, hk, hh⟩ := jets_dim_le D hj
  have hx : 1 ≤ D.x := Real.one_le_exp (by linarith only [jets_scale D])
  have hnh : (D.n (j + 1) : ℝ) * (D.h : ℝ) ≤ D.x ^ (47 : ℕ) := calc
    _ ≤ D.x ^ (6 : ℕ) * D.x ^ (41 : ℕ) :=
      mul_le_mul hn hh (Nat.cast_nonneg _) (by positivity)
    _ = _ := by rw [← pow_add]
  have hnx : (D.n (j + 1) : ℝ) * (D.n (j + 1) : ℝ) * (D.h : ℝ) ≤ D.x ^ (53 : ℕ) := calc
    _ ≤ D.x ^ (6 : ℕ) * D.x ^ (6 : ℕ) * D.x ^ (41 : ℕ) :=
      mul_le_mul (mul_le_mul hn hn (Nat.cast_nonneg _) (by positivity)) hh (Nat.cast_nonneg _) (by positivity)
    _ = _ := by simp only [← pow_add]
  have hkx : (D.k : ℝ) * D.x ^ (42 : ℕ) ≤ D.x ^ (48 : ℕ) :=
    (mul_le_mul_of_nonneg_right hk (show 0 ≤ D.x ^ (42 : ℕ) by positivity)).trans_eq
      (by rw [← pow_add])
  exact ⟨jets_add_pow D (pow_le_pow_right₀ hx (by decide : 42 ≤ 47)) hnh (by decide),
    jets_add_pow D (hkx.trans (pow_le_pow_right₀ hx (by decide : 48 ≤ 53))) hnx (by decide)⟩

private lemma jets_boxes_le_g {P : Parameters} (D : Data P) (σ : D.Φ) :
    (D.k : ℝ) * D.nominalWeight σ + D.x ^ 60 ≤ (D.gProd : ℝ) := by
  have hx := jets_scale D
  have hy : (1000 : ℝ) ≤ D.logX₁ := by linarith only [hx, D.scale.2.2.1]
  have hb : (1000 : ℝ) ≤ D.logB := by linarith only [hy, D.scale.2.2.2.1]
  have hk : (D.k : ℝ) ≤ Real.exp (5 * D.logX + 3) :=
    (le_abs_self _).trans (inferInstance : D.HasLogUpper D.k (5 * D.logX + 3)).out
  have hn : D.nominalWeight σ ≤ Real.exp (D.logB + 1) :=
    (le_abs_self _).trans (inferInstance : D.HasLogUpper (D.nominalWeight σ) (D.logB + 1)).out
  have t1 : (D.k : ℝ) * D.nominalWeight σ ≤ Real.exp (2 * D.logB) := calc
    _ ≤ Real.exp (5 * D.logX + 3) * Real.exp (D.logB + 1) :=
      mul_le_mul hk hn (D.nominalWeight_nonneg σ) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [hx, D.scale.2.2.1, D.scale.2.2.2.1])
  have t2 : D.x ^ 60 ≤ Real.exp (2 * D.logB) := by
    rw [← jets_xpow D 60]
    exact Real.exp_le_exp.mpr (by norm_num; linarith only [hx, D.scale.2.2.1, D.scale.2.2.2.1])
  calc
    _ ≤ 2 * Real.exp (2 * D.logB) := by linarith only [t1, t2]
    _ ≤ Real.exp D.logB * Real.exp (2 * D.logB) :=
      mul_le_mul_of_nonneg_right (by linarith only [hb, Real.add_one_le_exp D.logB]) (Real.exp_pos _).le
    _ ≤ Real.exp (20 * D.logB) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hb])
    _ ≤ _ := (inferInstance : D.HasLogLower D.gProd (20 * D.logB)).out

private lemma jets_count_log {P : Parameters} (D : Data P) :
    5 * (Real.log ((D.f : ℝ) * (D.a : ℝ) + (D.f : ℝ) * (D.gProd : ℝ) + 1) / (1 / 2)) + 5 ≤
      D.logB ^ 2 := by
  have hx := jets_scale D
  have hy : (1000 : ℝ) ≤ D.logX₁ := by linarith only [hx, D.scale.2.2.1]
  have hb : (1000 : ℝ) ≤ D.logB := by linarith only [hy, D.scale.2.2.2.1]
  have hf : (D.f : ℝ) ≤ Real.exp (12 * D.logX) :=
    ((le_abs_self _).trans (inferInstance : D.HasLogUpper D.f (11 * D.logX + (D.logB.log / 5 + P.c))).out).trans
      (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1]))
  have ha : (D.a : ℝ) ≤ Real.exp (D.logB + D.logX + 1) :=
    (le_abs_self _).trans (inferInstance : D.HasLogUpper D.a (D.logB + D.logX + 1)).out
  have hg : (D.gProd : ℝ) ≤ Real.exp (22 * D.logB) :=
    (le_abs_self _).trans (inferInstance : D.HasLogUpper D.gProd (22 * D.logB)).out
  have t1 : (D.f : ℝ) * (D.a : ℝ) ≤ Real.exp (23 * D.logB) := calc
    _ ≤ Real.exp (12 * D.logX) * Real.exp (D.logB + D.logX + 1) :=
      mul_le_mul hf ha (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [hx, D.scale.2.2.1, D.scale.2.2.2.1])
  have t2 : (D.f : ℝ) * (D.gProd : ℝ) ≤ Real.exp (23 * D.logB) := calc
    _ ≤ Real.exp (12 * D.logX) * Real.exp (22 * D.logB) :=
      mul_le_mul hf hg (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [hx, D.scale.2.2.1, D.scale.2.2.2.1])
  have t3 : (1 : ℝ) ≤ Real.exp (23 * D.logB) := by linarith only [hb, Real.add_one_le_exp (23 * D.logB)]
  have t : (D.f : ℝ) * (D.a : ℝ) + (D.f : ℝ) * (D.gProd : ℝ) + 1 ≤ Real.exp (24 * D.logB) := calc
    _ ≤ 3 * Real.exp (23 * D.logB) := by linarith only [t1, t2, t3]
    _ ≤ Real.exp D.logB * Real.exp (23 * D.logB) :=
      mul_le_mul_of_nonneg_right (by linarith only [hb, Real.add_one_le_exp D.logB]) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hpos : 0 < (D.f : ℝ) * (D.a : ℝ) + (D.f : ℝ) * (D.gProd : ℝ) + 1 := by positivity
  have hlog := (Real.log_le_iff_le_exp hpos).2 t
  nlinarith only [hb, hlog, sq_nonneg (D.logB - 241)]


private lemma jets_mpos {P : Parameters} (D : Data P) : 0 < (D.m : ℝ) :=
  (Real.exp_pos _).trans_le D.m_mem.1

private lemma jets_m_upper {P : Parameters} (D : Data P) :
    (D.m : ℝ) ≤ Real.exp (D.logX / 2 + 2) :=
  (le_abs_self _).trans (inferInstance : D.HasLogUpper D.m (D.logX / 2 + 2)).out

private lemma jets_two_m {P : Parameters} (D : Data P) : 2 * (D.m : ℝ) ≤ D.x := by
  have hx := jets_scale D
  have h₂ : (2 : ℝ) ≤ Real.exp (D.logX / 4) :=
    by linarith only [hx, Real.add_one_le_exp (D.logX / 4)]
  calc
    _ ≤ Real.exp (D.logX / 4) * Real.exp (D.logX / 2 + 2) :=
      mul_le_mul h₂ (jets_m_upper D) (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [hx])

private lemma jets_two_pow_le_x₁ {P : Parameters} (D : Data P) (i : ℕ) (hi : i ≤ 70) :
    2 * D.x ^ i ≤ D.x₁ := by
  have hx := jets_scale D
  have hc : (i : ℝ) ≤ 70 := by exact_mod_cast hi
  have hz : 0 ≤ (70 - (i : ℝ)) * D.logX :=
    mul_nonneg (sub_nonneg.mpr hc) (by linarith only [hx])
  have h₂ : (2 : ℝ) ≤ D.x := by linarith only [hx, Real.add_one_le_exp D.logX]
  calc
    _ ≤ D.x * D.x ^ i := mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ = Real.exp (D.logX + i * D.logX) := by rw [Real.exp_add, jets_xpow D i]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hz, hx, D.scale.2.2.1])

private lemma jets_two_pow_le_a {P : Parameters} (D : Data P) (i : ℕ) (hi : i ≤ 70) :
    2 * D.x ^ i ≤ (D.a : ℝ) :=
  (jets_two_pow_le_x₁ D i hi).trans <|
    (Real.exp_le_exp.mpr (by linarith only [jets_scale D, D.scale.2.2.1, D.scale.2.2.2.1])).trans
      (inferInstance : D.HasLogLower D.a (D.logB + D.logX + 0)).out

private lemma jets_x_le_x₁ {P : Parameters} (D : Data P) : D.x ≤ D.x₁ :=
  Real.exp_le_exp.mpr (by linarith only [jets_scale D, D.scale.2.2.1])

private lemma jets_weight_le_ax {P : Parameters} (D : Data P) (σ : D.Φ) :
    D.nominalWeight σ ≤ (D.a : ℝ) / D.x := by
  unfold Data.nominalWeight
  split
  · exact le_rfl
  · exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.exp_pos _) (jets_x_le_x₁ D)

private lemma jets_d_m_room {P : Parameters} (D : Data P) :
    2 * (P.d : ℝ) * (D.m : ℝ) ≤ D.x := by
  have hx := jets_scale D
  have h₂ : (2 : ℝ) ≤ Real.exp (D.logX / 8) :=
    by linarith only [hx, Real.add_one_le_exp (D.logX / 8)]
  have hd : (P.d : ℝ) ≤ Real.exp (D.logX / 8) :=
    ((Data.c_ge (P := P)).2.2.1).trans
      (by linarith only [hx, D.scale.1, D.scale.2.1, Real.add_one_le_exp (D.logX / 8)])
  calc
    _ ≤ Real.exp (D.logX / 8) * Real.exp (D.logX / 8) * Real.exp (D.logX / 2 + 2) :=
      mul_le_mul (mul_le_mul h₂ hd (Nat.cast_nonneg _) (Real.exp_pos _).le)
        (jets_m_upper D) (Nat.cast_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [hx])

private lemma jets_ramified_column {P : Parameters} (D : Data P) (σ : D.Φ) :
    D.nominalWeight σ + D.x ^ 60 ≤ (D.a : ℝ) / P.d / D.m := by
  have hd : 0 < (P.d : ℝ) := by exact_mod_cast (show 0 < P.d by have := P.lt_d; omega)
  have hm := jets_mpos D
  have hm1 : (1 : ℝ) ≤ D.m := by exact_mod_cast (show 1 ≤ D.m by have := jets_m_ge_two D; omega)
  have hdx : (2 : ℝ) * P.d ≤ D.x₁ :=
    (le_mul_of_one_le_right (by positivity) hm1).trans ((jets_d_m_room D).trans (jets_x_le_x₁ D))
  have h1 : D.nominalWeight σ ≤ (D.a : ℝ) / (2 * P.d) / D.m := by
    rw [div_div]
    exact (jets_weight_le_ax D σ).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos (by positivity) hm) (jets_d_m_room D))
  have h2 : D.x ^ 60 ≤ (D.a : ℝ) / (2 * P.d) / D.m :=
    (jets_scale_ratio D).trans (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hdx) hm.le)
  calc
    _ ≤ (D.a : ℝ) / (2 * P.d) / D.m + (D.a : ℝ) / (2 * P.d) / D.m := add_le_add h1 h2
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

private lemma jets_ramified_box {P : Parameters} (D : Data P) (σ : D.Φ)
    (hn : σ ∉ D.thick) :
    (D.k : ℝ) * D.nominalWeight σ + D.x ^ 60 ≤ (D.a : ℝ) / P.d / D.m := by
  have hd : 0 < (P.d : ℝ) := by exact_mod_cast (show 0 < P.d by have := P.lt_d; omega)
  have hm := jets_mpos D
  have hm1 : (1 : ℝ) ≤ D.m := by exact_mod_cast (show 1 ≤ D.m by have := jets_m_ge_two D; omega)
  have hx : 1 ≤ D.x := Real.one_le_exp (by linarith only [jets_scale D])
  have hk : (D.k : ℝ) ≤ D.x ^ 6 := (jets_dim_le D (show 0 < D.m by have := jets_m_ge_two D; omega)).2.1
  have hroom : (D.k : ℝ) * (2 * P.d * D.m) ≤ D.x₁ := calc
    _ ≤ D.x ^ 6 * D.x := mul_le_mul hk (jets_d_m_room D) (by positivity) (by positivity)
    _ = D.x ^ 7 := by rw [show D.x ^ (7 : ℕ) = D.x ^ 6 * D.x from pow_succ _ _]
    _ ≤ 2 * D.x ^ 7 := by nlinarith only [show 0 ≤ D.x ^ (7 : ℕ) by positivity]
    _ ≤ _ := jets_two_pow_le_x₁ D 7 (by decide)
  have hdx : (2 : ℝ) * P.d ≤ D.x₁ :=
    (le_mul_of_one_le_right (by positivity) hm1).trans ((jets_d_m_room D).trans (jets_x_le_x₁ D))
  have h1 : (D.k : ℝ) * D.nominalWeight σ ≤ (D.a : ℝ) / (2 * P.d) / D.m := by
    rw [Data.nominalWeight, if_neg hn, div_div]
    apply (le_div_iff₀ (mul_pos (by positivity) hm)).2
    calc
      _ = ((D.k : ℝ) * (2 * P.d * D.m)) * ((D.a : ℝ) / D.x₁) := by ring
      _ ≤ D.x₁ * ((D.a : ℝ) / D.x₁) := mul_le_mul_of_nonneg_right hroom (by positivity)
      _ = _ := by field_simp
  have h2 : D.x ^ 60 ≤ (D.a : ℝ) / (2 * P.d) / D.m :=
    (jets_scale_ratio D).trans (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hdx) hm.le)
  calc
    _ ≤ (D.a : ℝ) / (2 * P.d) / D.m + (D.a : ℝ) / (2 * P.d) / D.m := add_le_add h1 h2
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

private lemma jets_w_plus_x_le_a_m {P : Parameters} (D : Data P) (σ : D.Φ) :
    D.nominalWeight σ + D.x ^ 60 ≤ (D.a : ℝ) / D.m := by
  have hm := jets_mpos D
  have hx : (2 : ℝ) ≤ D.x₁ :=
    by linarith only [jets_scale D, D.scale.2.2.1, Real.add_one_le_exp D.logX₁]
  have h1 : D.nominalWeight σ ≤ (D.a : ℝ) / 2 / D.m := by
    rw [div_div]
    exact (jets_weight_le_ax D σ).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (jets_two_m D))
  have h2 : D.x ^ 60 ≤ (D.a : ℝ) / 2 / D.m :=
    (jets_scale_ratio D).trans (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hx) hm.le)
  calc
    _ ≤ (D.a : ℝ) / 2 / D.m + (D.a : ℝ) / 2 / D.m := add_le_add h1 h2
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

instance Data.instUbCastRealRrLogLx₁ [hq : Fact p.Prime] :
  D.HasLogUpper (D.ceilLogM p) (log D.logX₁) := D.hasLogUpper_of_le
  (A := D.s) (clog_le_of_le_pow (by grw [← hq.1.two_le]; exact jets_m_le_two_pow D))

/-- If the prime p is served, then m divides the order of the place named by −p in the group of
infinite places (ℤ/N₁)^×. -/
lemma Data.IsServed.m_dvd_orderOf [hq : Fact p.Prime] (h : D.IsServed p) :
  D.m ∣ orderOf (D.placeOfInt (-p)) := by
  obtain ⟨⟨⟩, i, _⟩ := D.m_pow, h
  have := @two_pow_dvd_or_of_pow_eq_one (-p) _ D.s (orderOf_pos (D.placeOfInt (-p)))
    (placeClass_placeOfInt (d := two_pow_dvd_N₁) (@isCoprime_N₀_of_not_dvd P 0 p _
    (by grind [chiK_eq_one_of_dvd, Fact])).neg_left ▸ mod_cast by simp [← map_pow])
  simp_all [IsShortPrime, ← Int.natAbs_dvd_natAbs, Int.natAbs_mul, padicValNat_dvd_iff]
  grind [padicValNat.mul]

lemma Data.le_loss p : D'.f * D'.logB ^ 2 * (D'.a / p) ≤ D'.loss p := by rw [loss]; bound [D'.le_m]

/-- For odd e and a top τ (`Data.tops`), the place (−p^e)τ is a top if and only if `Data.o₀` p
divides e. -/
lemma Data.placeOfInt_mul_mem_tops_iff (o : Odd e) : ∀ τ ∈ D'.tops,
  D'.placeOfInt (-p ^ e) * τ ∈ D'.tops ↔ D'.o₀ p ∣ e := by
  simp_all [o₀, tops, ← o.neg_pow, ← placeOfInt_pow, orderOf_dvd_iff_pow_eq_one]

variable {p : ℕ} [hq : Fact p.Prime] [PadicPlace p] {Λ : Finset (FinPlace D.E)} {l : FinPlace D.E}

lemma Data.p_mem_inducedPlace σ : ↑p ∈ (D'.inducedPlace σ).1 := natCast_mem_placeOfEmb _

lemma Data.inducedPlace_mul σ τ : D'.inducedPlace (σ * τ) =
  τ • inducedPlace σ := by ext; simp [inducedPlace, phi_mul]

attribute [local grind] Data.IsMarked Data.IsServed Data.p_mem_inducedPlace
  Data.inducedPlace_mul Nat.Prime.dvd_mul
  Nat.prime_dvd_prime_iff_eq not_dvd_N₁_mul_d_of_inert smul_eq_star_iff_inert star_star

/-- If p is inert in K and e is odd, the place (−p^e)σ induces the conjugate of the prime that σ
induces. -/
lemma Data.inducedPlace_neg_pow_mul_of_odd (h : chiK P.d p = -1) (he : Odd e) σ :
    D'.inducedPlace (D'.placeOfInt (-p ^ e) * σ) =
  star (inducedPlace σ) := by grind [mul_comm, placeOfInt_pow, he.neg_pow (p : ℤ)]

/-- For a served prime p < x₁ there is a marked set Λ (`Data.IsMarked`) such that every top
induces a prime in Λ or the conjugate of one. -/
lemma Data.exists_isMarked (D : Data P) (hp : p < D.x₁) (h : D.IsServed p) : ∃ Λ,
  D.IsFullMark Λ := by
  cases exists_wellFoundedLT (FinPlace D.E)
  use {l ∈ D.tops.image inducedPlace | l < star l}, by grind, fun τ a ↦ by grind [h.m_dvd_orderOf, →
    Even.trans_dvd, D.inducedPlace_mul τ 1, orderOf_dvd_of_pow_eq_one,
    inducedPlace_neg_pow_mul_of_odd, (D.placeOfInt_mul_mem_tops_iff h.2.2.1 τ a).2 dvd_rfl]

/-- If p is inert in K, the place σ induces the prime induced by τ or its conjugate if and only
if σ = (−p)^i τ for some i. -/
lemma Data.inducedPlace_eq_or_star_iff (h : chiK P.d p = -1) σ τ : D.inducedPlace σ =
  inducedPlace τ ∨ inducedPlace σ = star (inducedPlace τ) ↔ ∃ i, σ =
  D.placeOfInt (-p) ^ i * τ := by grind [mul_div_cancel τ σ, mul_comm, smul_eq_iff_inert]

lemma Data.IsMarked.card_le (h : D.IsMarked Λ) : #Λ ≤ D.f :=
  card_le_card_of_surjOn inducedPlace fun _ ↦ by grind

lemma Data.IsMarked.not_dvd_gProd_mul_N (h : D.IsMarked Λ) : ¬p ∣ D.gProd ∧ p ≠ D.N ∧
  ¬p ∣ D.gProd * D.N := by grind [gProd, hq.1, g_prime, N_prime,
  jets_level_order D, !(jets_g_order D)]

/-- If Λ is marked and the prime induced at ι by the infinite place σ, or its conjugate, lies in
Λ, then σ is not in `Data.thick`. -/
lemma Data.IsMarked.notMem_thick (h : D.IsMarked Λ) σ (a : inducedPlace σ ∈ Λ ∨
  star (inducedPlace σ) ∈ Λ) : σ ∉ D.thick := fun _ ↦ P.pow_d_ne_neg_one 0 (by
  let ⟨i, t, _, _, o, _⟩ : ∃ i, D.placeOfInt (-p) ^ i * σ ∈ D.tops ∧
    D.IsServed p := by grind [inducedPlace_eq_or_star_iff]
  simp_all [tops, placeClass_of_thick]
  simpa [o₀, pow_right_comm _ i, ↓o.neg_pow] using congr((-$t ^ D.o₀ p).1))

/-- Let Λ be marked and G(c, l) a real function vanishing for l outside Λ. Then ∑_τ G(w_j(τ),
l(τ)) = ∑_τ G(w_j(τ), conj l(τ)), with l(τ) the prime induced by τ at ι. -/
lemma Data.IsMarked.sum_inducedPlace_sub_star_eq_zero (h : D.IsMarked Λ) j (G : ℕ → _ → ℝ) : 0 =
  ∑ τ, (ite (inducedPlace τ ∈ Λ) (G (D.w j τ) (inducedPlace τ)) 0 - ite (star (inducedPlace τ) ∈ Λ)
  (G (D.w j τ) (star (inducedPlace τ))) 0) := by
  rw [sum_sub_distrib, Fintype.sum_equiv (.mulLeft (D.placeOfInt (-p))), sub_self]
  simp; grind [notMem_thick, (D.inducedPlace_neg_pow_mul_of_odd · odd_one)]

lemma Data.IsMarked.p_mem (h : D.IsMarked Λ) (a : l ∈ Λ) : ↑p ∈ l.1 := by grind

lemma Data.IsMarked.valuation_p (h : D.IsMarked Λ) (a : l ∈ Λ) : l.valuation D.E p = .exp (-1) := by
  erw [l.valuation_of_algebraMap p, intValuation_p] <;> grind

lemma Data.IsMarked.star_ne (h : D.IsMarked Λ) (a : l ∈ Λ) : l.IsSplit := by grind

lemma Data.IsMarked.maxCompactAt_le_columnLevel (h : D.IsMarked Λ) (a : l ∈ Λ) :
    maxCompactAt _ l ≤ D.columnLevel 0 := (inf_supportedOn_le_principalLevel
  (by grind [not_dvd_gProd_mul_N, =_ l.natCast_mem_iff_dvd, piGBar_mul_star, π_mul_star,
  l.2.mul_mem_iff_mem_or_mem, mem_star_place, star_mul])).trans (principalLevel_le_columnLevel ..)

/-- For p < x₁ and a marked prime l, the O_ι-linear operator p^{A_l} T_{l,𝔯} on columns, with
A_l = `Data.markExponent` and 𝔯 least with m ≤ p^𝔯. -/
noncomputable def Data.IsMarked.markOperator (h : D.IsMarked Λ) (l : Λ) :
  Module.End embValRing D.Column := .restrictScalars _
  <| (p : ℂ) ^ markExponent l.1 • (heckeSplit _ (h.star_ne l.2) (D.ceilLogM p)).restrict fun _ a ↦
  heckeSplit_mem_levelSpace _ _ (levelSpace_anti (h.maxCompactAt_le_columnLevel l.2) a) IsLevel.le a

/-- The number (1/(p−1) − ρ_p)L − ((1 − (p/d))/2)·C − fn³(⌊log_p L⌋ + 1), L the boxes in columns
of height below n, C a sum of coupling counts `couplingCount`; compare `norm_schurJet_le`. -/
noncomputable def Data.jetExponent p j ev := let n := D.n (j + 1); let N := boxes D.κ n
    (1 / (p - 1) - nonsplitWeight P.d p) * N + (chiK P.d p - 1) / 2 * ∑ e ≤ p.log N with Odd e ∨ p =
      P.d,
      ∑ σ, couplingCount p D.κ n ev σ (D.placeOfInt (-p ^ e) * σ) e - D.f * n ^ 3 * (p.log N + 1)

/-- If (τ, e) is a collision at p outside ev, then p ≠ d, e is odd and o₀ divides e. -/
lemma Data.IsCollision.ne_and_odd_and_dvd {p ev τ} (h : D.IsCollision p ev τ e) : p ≠ P.d ∧ Odd e ∧
  D.o₀ p ∣ e := by grind [IsCollision, tops, ne_d_of_placeClass_eq, placeOfInt_mul_mem_tops_iff]

variable {p : ℕ} [q : Fact p.Prime] {j : ℕ}

/-- For p prime, if every collision (τ, e) outside ev has e ≥ o, then `Data.collisionSum` p ev is at
most 2fa/p^o. -/
lemma Data.collisionSum_le {S o} (h : ∀ {τ e}, D.IsCollision p S τ e → o ≤ e) :
    D.collisionSum p S ≤ 2 * D.f * D.a / p ^ o := by
  grw [collisionSum, ((add_right_injective o).tsum_eq fun e a ↦ le.dest (by
    grind [Function.mem_support])).ge, le_norm_self (tsum _), tsum_of_norm_bounded
    (hasSum_geometric_two' (D.a / p ^ o * 2))]; simp [field]
  intro; split <;> simp [pow_add, ← div_div] <;> bound [cast_le (α := ℝ).2 q.1.two_le]

/-- Let p < x₁ be a prime with χ_K(p) ≠ 1 that is not served. Then m times the sum of a/p^e over
all collisions (τ, e), no place being excluded (`Data.collisionSum` at the empty set), is at
most `Data.loss` at p. -/
lemma Data.mul_collisionSum_le_loss (H : D.IsSmallNonsplit p) (h : ¬D.IsServed p) :
  D.m * D.collisionSum p ∅ ≤ D.loss p := by
  grw [loss, ← (jets_large_log D)]; split; grw [collisionSum_le (·.1.1)]; grind
  grw [collisionSum_le (o := D.ceilLogM p + 1) (by grind [IsServed, IsCollision.ne_and_odd_and_dvd,
    IsCollision, chiK_cases, Odd.of_dvd_nat,
    → le_of_dvd]), le_pow_clog q.1.one_lt D.m, ← ceilLogM]
  have := q.1.ne_zero; simp [pow_succ, field]

/-- If Λ is full (`Data.IsFullMark`), the sum `Data.collisionSum` of a/p^e over the collisions (τ,
e) outside the even places of Λ is zero. -/
lemma Data.IsFullMark.collisionSum_evenPlaces_eq_zero [PadicPlace p] (h : IsFullMark Λ) :
  D.collisionSum p (evenPlaces Λ) = 0 := by
  simp (disch := grind [IsCollision.ne_and_odd_and_dvd, IsCollision,
    inducedPlace_neg_pow_mul_of_odd, IsMarked, IsServed, IsFullMark]) [collisionSum, ite_eq_right]

/-- For j < m and every infinite place σ, with w = `Data.nominalWeight` σ: kw ≤ `Data.lowBoxes` j σ
≤ kw + x^60, and `Data.lowColumns` j σ ≤ w + x^60. -/
lemma Data.lowColumns_lowBoxes_bounds (hj : j < D.m) σ : D.k * D.nominalWeight σ ≤ D.lowBoxes j σ ∧
  D.lowColumns j σ ≤ D.nominalWeight σ + D.x ^ 60 ∧
  D.lowBoxes j σ ≤ D.k * D.nominalWeight σ + D.x ^ 60 := by
  obtain ⟨k : D.k ∈ range (D.n (j + 1)), _⟩ := by simp [n], D.hasLogUpper_of_le (D.n_mono hj)
  use by grw [lowBoxes, ← single_le_sum (by simp) k,
    nominalWeight_le_w_sub _ 1]; rify; gcongr; norm_cast; grind [κ]
  grw [lowColumns, lowBoxes, κ_le, κ_le]; simp [k, mul_add, ← sum_mul, sum_range_id]
  grw [D.w_le_nominalWeight_add (by have := jets_m_ge_two D; omega), Nat.div_le_self, sub_le]; simpa [add_assoc,
    mul_add] using jets_low_ranks D hj

/-- For a non-split prime p < x₁, j < m and any finite set ev of infinite places,
`Data.jetExponent` p j ev is at least gain(p)/m − coll + ½(1 − χ_K(p))·#(tops in ev)·a/x₁ −
f(log b)²a/(pm), with coll = `Data.collisionSum` p ev. -/
lemma Data.le_jetExponent (hj : j < D.m) (H : D.IsSmallNonsplit p) ev :
  D.gain p / D.m - D.collisionSum p ev + (1 - chiK P.d p) / 2 * #(D.tops ∩ ev) * (D.a / D.x₁) -
  D.f * D.logB ^ 2 * (D.a / p) / D.m ≤ D.jetExponent p j ev := by
  obtain ⟨o, _, hs⟩ := q.1.two_le, D.hasLogUpper_of_le (D.n_mono hj), lowColumns_lowBoxes_bounds hj
  rw [gain, mul_div_cancel_left₀ _ (mod_cast by lia), jetExponent, mul_div_assoc]; set N :=
    boxes D.κ _
  generalize v : (D.a / p / _ : ℝ) = u; have z : N = #D.tops * D.a + ∑ σ, (D.lowBoxes j σ : ℝ) := by
    simp [N, lowBoxes, sum_ite, filter_ne', (by grind [n] : 1 < D.n (j + 1))]
    simp [κ, Finset.univ_inter]
  have ⟨h3, _⟩ : D.x ^ 60 ≤ u ∧ 0 ≤ u := by grw [← v, H.1]; exact ⟨jets_scale_ratio D, by positivity⟩
  grw [h3.trans' (jets_n_cube D hj), ← show 5 * p.log N + 5 ≤ D.logB ^ 2 by
    grw [N.le_succ, natLog_le_logb, logb, ← o, ← one_sub_inv_le_log_of_pos, cast_succ, z, (hs
    _).2.2.trans (jets_boxes_le_g D _),
      card_le_univ] <;> norm_num; exact jets_count_log D]
  have := Fintype.sum_mono fun σ ↦ hasSum_le (fun e ↦ ?_) ((((hasSum_sum (s := Iic (p.log N)) fun e
    _ ↦ hasSum_ite_eq e (ite (Odd e ∨ p =
    P.d) (couplingCount p D.κ (D.n (j + 1)) ev σ (D.placeOfInt (-p ^ e) * σ)
    e) 0 - 4 * u)).add ((D.summable_localAsk H.2 D.a σ).hasSum.mul_left (ite (σ ∈ D.tops) 1 0))).add
    ((D.summable_localAsk H.2 (D.nominalWeight σ) σ).hasSum.mul_left ↑D.k)).add (hasSum_ite_eq 1
    (ite (σ ∈ D.tops ∩ ev) (D.a / D.x₁) 0))) ((hasSum_live_inv_pow H.2 (D.κ σ 1 + D.lowBoxes j
    σ)).add ((hasSum_live_inv_pow H.2 D.a).summable.indicator {e | D.IsCollision p ev σ e}).hasSum)
  have : 0 ≤ 4 * D.f * u * (p.log N + 1) + D.collisionSum p ev := by rw [collisionSum]; positivity
  obtain ⟨_, h⟩ | ⟨_, h | h⟩ := chiK_cases P.d p <;> simp +contextual [sum_filter, ← mul_sum,
    IsCollision, collisionSum, h, forcedPart, κ, z, @sum_comm ℕ, localAsk, ← sum_mul, -mem_inter,
    Set.indicator, IsSmallNonsplit, Finset.univ_inter] at * <;> norm_num at * <;> linarith
  simp [couplingCount, ↓← lowColumns.eq_1, ↓← lowBoxes.eq_1, add_div, ite_div, ite_and,
    posPart_eq_ite, κ, IsCollision, Set.indicator]; wlog h : Odd e ∨ p = P.d; grind; set σ' :=
    _ * σ; cases' e with e
  simp at h
  have h6 (τ : D.Φ) : (D.lowColumns j τ : ℝ) ≤ u :=
    ((hs τ).2.1.trans (jets_ramified_column D τ)).trans (h ▸ v.le)
  have h7 (τ : D.Φ) (hn : τ ∉ D.thick) : (D.lowBoxes j τ : ℝ) ≤ u :=
    ((hs τ).2.2.trans (jets_ramified_box D τ hn)).trans (h ▸ v.le)
  grind +splitImp [tops, placeClass_of_thick, @ne_d_of_placeClass_eq _ D p 0 σ]
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hp0 : 0 < (p : ℝ) := by linarith only [hp]
  have hzero : e = 0 → (D.a : ℝ) / D.x₁ ≤ D.a / (p : ℝ) ^ e.succ := by
    rintro rfl
    simpa only [pow_one] using div_le_div_of_nonneg_left (Nat.cast_nonneg D.a) hp0 H.1.le
  have hcols : (D.lowColumns j σ : ℝ) / (p : ℝ) ^ e.succ ≤ u := calc
    _ ≤ ((D.a : ℝ) / D.m) / (p : ℝ) ^ e.succ :=
      div_le_div_of_nonneg_right ((hs σ).2.1.trans (jets_w_plus_x_le_a_m D σ)) (by positivity)
    _ ≤ ((D.a : ℝ) / D.m) / p :=
      div_le_div_of_nonneg_left (by positivity) hp0 (by
        simpa only [pow_one] using pow_le_pow_right₀ hp (show 1 ≤ e.succ by omega))
    _ = u := by rw [div_right_comm, v]
  have hkw : 0 ≤ (D.k : ℝ) * D.nominalWeight σ' :=
    mul_nonneg (Nat.cast_nonneg _) (D.nominalWeight_nonneg σ')
  have d := monotone_div_right_of_nonneg (α := ℝ) (p ^ e.succ).cast_nonneg
  grind [d D.a.cast_nonneg, min_le_left, min_le_right, nominalWeight_nonneg, d (hs σ).1,
    D.nominalWeight_mem_Icc σ', d (D.lowBoxes j σ).cast_nonneg]


private lemma jets_clog_nat_le {P : Parameters} (D : Data P) {p : ℕ} (hp : 2 ≤ p) :
    D.ceilLogM p ≤ D.m := by
  apply Nat.clog_le_of_le_pow
  have h (n : ℕ) : n ≤ p ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      have hn : 0 < p ^ n := pow_pos (by omega) _
      have hh := Nat.mul_le_mul_left (p ^ n) hp
      omega
  exact h D.m

private lemma jets_mark_delta {P : Parameters} (D : Data P) {p : ℕ}
    (hp : 2 ≤ p) (hpx : (p : ℝ) ≤ D.x₁) (S : Finset D.Φ) :
    (D.f : ℝ) ^ 2 * (D.ceilLogM p : ℝ) * ((D.n D.m : ℝ) + (D.ceilLogM p : ℝ)) * p +
      (#S : ℝ) * (D.a : ℝ) / D.m ≤ (D.f : ℝ) * (D.a : ℝ) * D.logB ^ 2 / D.m := by
  have hx := jets_scale D
  have hm := jets_mpos D
  have hmx : (D.m : ℝ) ≤ D.x := by
    have ht := jets_two_m D
    linarith only [hm, ht]
  have hcx : (D.ceilLogM p : ℝ) ≤ D.x :=
    (show (D.ceilLogM p : ℝ) ≤ D.m by exact_mod_cast jets_clog_nat_le D hp).trans hmx
  have hf : (D.f : ℝ) ≤ D.x ^ 12 := by
    rw [← jets_xpow D 12]
    exact ((le_abs_self _).trans (inferInstance : D.HasLogUpper D.f
      (11 * D.logX + (D.logB.log / 5 + P.c))).out).trans
        (Real.exp_le_exp.mpr (by norm_num; linarith only [hx, D.scale.1, D.scale.2.1]))
  have hn : (D.n D.m : ℝ) ≤ D.x ^ 6 := by
    have hj : D.m - 1 < D.m := by have := jets_m_ge_two D; omega
    have hs : D.m - 1 + 1 = D.m := by omega
    simpa only [hs] using (jets_dim_le D hj).1
  have hxx : 1 ≤ D.x := Real.one_le_exp (by linarith only [hx])
  have hsum : (D.n D.m : ℝ) + (D.ceilLogM p : ℝ) ≤ D.x ^ 7 := by
    have hh : D.x ≤ D.x ^ 6 := by
      simpa only [pow_one] using pow_le_pow_right₀ hxx (show 1 ≤ (6 : ℕ) by decide)
    calc
      _ ≤ 2 * D.x ^ 6 := by linarith only [hn, hcx.trans hh]
      _ ≤ D.x * D.x ^ 6 := mul_le_mul_of_nonneg_right
        (by linarith only [hx, Real.add_one_le_exp D.logX]) (by positivity)
      _ = _ := (pow_succ' D.x 6).symm
  have hprod : (D.f : ℝ) * (D.ceilLogM p : ℝ) * ((D.n D.m : ℝ) + (D.ceilLogM p : ℝ)) * p ≤
      (D.a : ℝ) / D.m := by
    apply (le_div_iff₀ hm).2
    calc
      _ ≤ (D.x ^ 12 * D.x * D.x ^ 7 * D.x₁) * D.x :=
        mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul hf hcx (by positivity) (by positivity))
          hsum (by positivity) (by positivity)) hpx (by positivity) (by positivity))
          hmx (by positivity) (by positivity)
      _ = D.x ^ 21 * D.x₁ := by ring
      _ ≤ (D.x ^ 60 * (D.m : ℝ)) * D.x₁ := mul_le_mul_of_nonneg_right
        ((pow_le_pow_right₀ hxx (show 21 ≤ (60 : ℕ) by decide)).trans
          (le_mul_of_one_le_right (by positivity)
            (show (1 : ℝ) ≤ D.m by exact_mod_cast (show 1 ≤ D.m by have := jets_m_ge_two D; omega))))
        (Real.exp_pos _).le
      _ ≤ _ := (le_div_iff₀ (Real.exp_pos _)).1 ((le_div_iff₀ hm).1 (jets_scale_ratio D))
  have hcr : (#S : ℝ) ≤ D.f := by
    exact_mod_cast (show #S ≤ D.f from Finset.card_le_univ S)
  calc
    _ = (D.f : ℝ) * ((D.f : ℝ) * (D.ceilLogM p : ℝ) *
          ((D.n D.m : ℝ) + (D.ceilLogM p : ℝ)) * p) + (#S : ℝ) * (D.a : ℝ) / D.m := by ring
    _ ≤ (D.f : ℝ) * ((D.a : ℝ) / D.m) + (D.f : ℝ) * (D.a : ℝ) / D.m :=
      add_le_add (mul_le_mul_of_nonneg_left hprod (by positivity))
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcr (by positivity)) hm.le)
    _ = (D.f : ℝ) * (D.a : ℝ) * 2 / D.m := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (jets_large_log D) (by positivity)) hm.le

private lemma jets_mark_clog_col {P : Parameters} (D : Data P) {p : ℕ} (hp : 2 ≤ p) :
    (D.ceilLogM p : ℝ) * ((D.a : ℝ) / D.x₁ + D.x ^ 60) ≤ (D.a : ℝ) / D.m / D.m := by
  have hm := jets_mpos D
  have hmx : (D.m : ℝ) ≤ D.x := by linarith only [jets_two_m D, hm]
  have hcm : (D.ceilLogM p : ℝ) ≤ D.m := by exact_mod_cast jets_clog_nat_le D hp
  have hroom : (D.ceilLogM p : ℝ) * (D.m : ℝ) ^ 2 ≤ D.x ^ 3 := calc
    _ ≤ (D.m : ℝ) * (D.m : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hcm (by positivity)
    _ = (D.m : ℝ) ^ 3 := by ring
    _ ≤ _ := pow_le_pow_left₀ hm.le hmx 3
  have h1 : (D.ceilLogM p : ℝ) * ((D.a : ℝ) / D.x₁) ≤ (D.a : ℝ) / (2 * (D.m : ℝ)^2) := by
    apply (le_div_iff₀ (by positivity : 0 < (2 : ℝ) * (D.m : ℝ)^2)).2
    calc
      _ = (2 * ((D.ceilLogM p : ℝ) * (D.m : ℝ)^2)) * (D.a : ℝ) / D.x₁ := by ring
      _ ≤ D.x₁ * (D.a : ℝ) / D.x₁ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hroom (by norm_num)).trans
          (jets_two_pow_le_x₁ D 3 (by decide))) (by positivity)) (Real.exp_pos _).le
      _ = _ := by field_simp
  have h2 : (D.ceilLogM p : ℝ) * D.x ^ 60 ≤ (D.a : ℝ) / (2 * (D.m : ℝ)^2) := by
    apply (le_div_iff₀ (by positivity : 0 < (2 : ℝ) * (D.m : ℝ)^2)).2
    calc
      _ = (2 * ((D.ceilLogM p : ℝ) * (D.m : ℝ)^2)) * D.x ^ 60 := by ring
      _ ≤ (2 * D.x ^ 3) * D.x ^ 60 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hroom (by norm_num)) (by positivity)
      _ = 2 * D.x ^ 63 := by ring
      _ ≤ _ := jets_two_pow_le_a D 63 (by decide)
  calc
    _ = (D.ceilLogM p : ℝ) * ((D.a : ℝ) / D.x₁) + (D.ceilLogM p : ℝ) * D.x ^ 60 := by ring
    _ ≤ (D.a : ℝ) / (2 * (D.m : ℝ)^2) + (D.a : ℝ) / (2 * (D.m : ℝ)^2) := add_le_add h1 h2
    _ = _ := by simp only [pow_two, div_eq_mul_inv, mul_inv_rev]; ring

/-- For marked Λ and j < m: #Λ·δ_p + 𝔯·∑_σ `Data.lowColumns` j σ ≤ loss(p)/m + #(even tops)·a/x₁,
the sum over the even places σ (those inducing a prime in Λ), with δ_p = `Data.deltaP` p. -/
lemma Data.IsMarked.sum_lowColumns_le (hj : j < D.m) [PadicPlace p] (H :
  IsMarked Λ) : #Λ * D.deltaP p + D.ceilLogM p * ∑ σ
  ∈ evenPlaces Λ, D.lowColumns j σ ≤ D.loss p / D.m + #(D.tops ∩ evenPlaces Λ) * (D.a / D.x₁) := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast q.1.pos
  have hp2 : 2 ≤ p := q.1.two_le
  have hm0 := jets_mpos D
  grw [cast_sum, mul_sum, sum_le_sum (g := fun σ ↦ D.a / p / D.m + ite (σ ∈ D.tops)
    (D.a / D.x₁) 0) fun σ a ↦ ?_, ← le_loss, H.card_le, deltaP]
  · simp [inter_comm, ← add_assoc, field]
    have hδ := mul_le_mul_of_nonneg_right (jets_mark_delta D hp2 H.4.1.le (evenPlaces Λ)) hm0.le
    simpa [add_mul, hm0.ne'] using hδ
  simp at a
  grw [(lowColumns_lowBoxes_bounds hj σ).2.1, nominalWeight,
    ite_eq_right (H.notMem_thick σ (.inl a))]
  obtain ⟨⟨hneg, _, hodd, e⟩, c | c⟩ := H.2 ⟨_, a⟩, le_total p D.m
  · have hcmp : (D.a : ℝ) / D.m / D.m ≤ D.a / p / D.m :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp0
        (by exact_mod_cast c)) hm0.le
    exact (jets_mark_clog_col D hp2).trans (hcmp.trans (le_add_of_nonneg_right (by split <;> positivity)))
  · rw [ceilLogM, clog_eq_one (jets_m_ge_two D) c, Nat.cast_one, one_mul]
    have ht : σ ∈ D.tops := by
      have hc : D.ceilLogM p = 1 := Nat.clog_eq_one (jets_m_ge_two D) c
      rw [hc] at e
      have ho : D.o₀ p = 1 := by obtain ⟨t, h⟩ := hodd; omega
      have hclass : P.placeClass (P.N₀.dvd_mul_right _) (D.placeOfInt (-p)) = 1 :=
        orderOf_eq_one_iff.mp ho
      obtain ⟨τ, hτ, hτa⟩ := H.served_top _ a
      obtain ⟨k, heq⟩ := (Data.inducedPlace_eq_or_star_iff (D := D) hneg σ τ).mp (.inl hτa.symm)
      simp only [Data.tops, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      rw [heq, map_mul, map_pow, hclass, hτ, one_pow, mul_one]
    rw [if_pos ht]
    have hr : D.x ^ 60 ≤ (D.a : ℝ) / p / D.m :=
      (jets_scale_ratio D).trans (div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp0 H.4.1.le) hm0.le)
    exact (add_le_add le_rfl hr).trans_eq (add_comm _ _)

-- Adapted from grh-compact for this module tree. See THIRD_PARTY.md and third_party/grh-compact/NOTICE.
