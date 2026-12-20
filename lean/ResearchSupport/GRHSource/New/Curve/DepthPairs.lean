import ResearchSupport.GRHSource.New.Data.Weights
import ResearchSupport.GRHSource.New.Curve.LiveSum

/-! Part of: Some jet is no more divisible than predicted (see New.Rows.GluedFormTheta).

This file: Choice of admissible pairs and numerical bound against the predicted valuation F(p).
Pairs construction: Frobenius couplings force a large coefficient on six copies. -/

open Nat Finset Parameters Real
variable {P} (D : Data P) {p : ℕ}

/-- Admissible pairing data, with σ* = −p^{i_σ}σ: y_σ ≠ 0 forces i_σ odd and (p/d) = −1; if y_σ,
y_t ≠ 0, j ≤ i_σ odd, −p^j t = σ*, then (t,j) = (σ,i_σ); p^{i_t}y_t + ∑_{σ* = t} y_σ ≤ n_t. -/
def IsFrobPacking {s} (p : ℕ) (n i y : P.Φ s → ℕ) := let pr j σ := P.placeOfInt s (-p ^ j) * σ
  (∀ σ, y σ ≠ 0 → Odd (i σ) ∧ chiK P.d p = -1) ∧ (∀ σ t, ∀ j < i σ, y σ ≠ 0 → y t ≠ 0 → Odd j
           → pr j t ≠ pr (i σ) σ) ∧ ∀ t, p ^ i t * y t + ∑ σ with pr (i σ) σ = t, y σ ≤ n t

lemma Data.ne_d_of_placeClass_eq {e σ} (h : P.placeClass ⟨_, rfl⟩ (D.placeOfInt (-p ^ e) * σ) =
  P.placeClass ⟨_, rfl⟩ σ) : p ≠ P.d :=
  (pow_d_ne_neg_one e <| by simpa [·, Units.ext_iff, placeClass_placeOfInt, neg_eq_iff_eq_neg,
  (P.coprime_N₁_d 0).coprime_mul_right.symm.cast.pow_left.neg_left] using h)

lemma Data.summable_localAsk [Fact p.Prime] (h : chiK P.d p ≠ 1) y σ : Summable fun e ↦
  ite (0 < e ∧ (Odd e ∨ p = P.d)) (y / p ^ e - D.nominalWeight (D.placeOfInt (-p ^ e) * σ))⁺ 0 :=
  (hasSum_live_inv_pow h y).summable.norm.of_norm_bounded (by grind [posPart_def,
  nominalWeight_nonneg, norm_eq_abs])

/-- The square of ∏_{i=1}^{c} (l + i), where c = ⌈60b/k⌉ and l = max(n_s − c, 0). -/
noncomputable def Data.depthLossInt n := let c := ⌈60 * D.b / D.k⌉₊; (n - c + 1).ascFactorial c ^ 2

private lemma depth_x_large (D : Data P) : (1e6 : ℝ) ≤ D.logX := by
  linarith only [(Data.c_ge (P := P)).1, D.scale.1, D.scale.2.1]

private lemma depth_x42 (D : Data P) : D.x ^ 42 = exp (42 * D.logX) := by
  change exp D.logX ^ (42 : ℕ) = exp (42 * D.logX)
  rw [← Real.exp_nat_mul] <;> norm_num

private lemma depth_a_over_x₁ (D : Data P) : D.x ^ 42 + 1 ≤ (D.a : ℝ) / D.x₁ := by
  have ha0 : exp (D.logB + D.logX + 0) ≤ (D.a : ℝ) :=
    (inferInstance : D.HasLogLower D.a (D.logB + D.logX + 0)).out
  have ha : exp (D.logB + D.logX) ≤ (D.a : ℝ) := by simpa only [add_zero] using ha0
  apply (le_div_iff₀ (Real.exp_pos D.logX₁)).2
  change (D.x ^ 42 + 1) * exp D.logX₁ ≤ (D.a : ℝ)
  rw [depth_x42]
  have h := depth_x_large D
  calc
    (exp (42 * D.logX) + 1) * exp D.logX₁ ≤
        (exp (42 * D.logX) * 2) * exp D.logX₁ :=
      mul_le_mul_of_nonneg_right (by
        linarith only [Real.one_le_exp (by linarith only [h] : 0 ≤ 42 * D.logX)]) (Real.exp_pos _).le
    _ ≤ (exp (42 * D.logX) * exp D.logX) * exp D.logX₁ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by linarith only [h, Real.add_one_le_exp D.logX]) (Real.exp_pos _).le) (Real.exp_pos _).le
    _ ≤ exp (D.logB + D.logX) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [h, D.scale.2.2.1, D.scale.2.2.2.1])
    _ ≤ _ := ha

private lemma depth_d_le_k (D : Data P) : P.d ≤ D.k := by
  have hc : (P.d : ℝ) ≤ P.c := (Data.c_ge (P := P)).2.2.1
  have hk : exp (5 * D.logX + (-2)) ≤ (D.k : ℝ) :=
    (inferInstance : D.HasLogLower D.k (5 * D.logX + (-2))).out
  have h : P.c ≤ exp (5 * D.logX + (-2)) := by
    linarith only [(Data.c_ge (P := P)).1, D.scale.1, D.scale.2.1,
      Real.add_one_le_exp (5 * D.logX + (-2))]
  exact_mod_cast hc.trans (h.trans hk)

private lemma depth_short_arc (D : Data P) : (D.k + 1) * (324 * D.s) < (2 : ℕ) ^ D.s := by
  have hx := depth_x_large D
  have hks : (D.k : ℝ) ≤ (D.r : ℝ) := by exact_mod_cast D.k_le_r
  have hk : (D.k : ℝ) + 1 ≤ 4 * exp (5 * D.logX) := by
    have hr := hks.trans D.r_mem.2
    linarith only [hr, Real.one_le_exp (by linarith only [hx] : 0 ≤ 5 * D.logX)]
  have hs : 324 * (D.s : ℝ) ≤ 10368 * D.logX := by linarith only [D.s_le]
  have hSq : (3 * D.logX) ^ 2 ≤ exp (6 * D.logX) := by
    have he : 3 * D.logX ≤ exp (3 * D.logX) := by linarith only [Real.add_one_le_exp (3 * D.logX)]
    rw [pow_two]
    calc
      _ ≤ exp (3 * D.logX) * exp (3 * D.logX) :=
        mul_le_mul he he (by linarith only [hx]) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hE : 41472 * D.logX < exp (6 * D.logX) := by
    have h := mul_pos (by linarith only [hx] : 0 < D.logX) (by linarith only [hx] : 0 < 9 * D.logX - 41472)
    nlinarith only [h, hSq]
  have hsPow : (2 : ℝ) ^ D.s = (D.m : ℝ) ^ 22 := by
    exact_mod_cast (show (2 : ℕ) ^ D.s = D.m ^ 22 by cases D.m_pow; simp_all [pow_mul])
  have hbig : exp (11 * D.logX) ≤ (2 : ℝ) ^ D.s := by
    rw [hsPow, show exp (11 * D.logX) = exp (D.logX / 2) ^ (22 : ℕ) by
      rw [← Real.exp_nat_mul]; congr 1; ring]
    exact pow_le_pow_left₀ (Real.exp_pos _).le D.m_mem.1 22
  exact_mod_cast (show ((D.k : ℝ) + 1) * (324 * (D.s : ℝ)) < (2 : ℝ) ^ D.s by
    calc
      _ ≤ (4 * exp (5 * D.logX)) * (10368 * D.logX) :=
        mul_le_mul hk hs (by positivity) (by positivity)
      _ = (41472 * D.logX) * exp (5 * D.logX) := by ring
      _ < exp (6 * D.logX) * exp (5 * D.logX) := mul_lt_mul_of_pos_right hE (Real.exp_pos _)
      _ ≤ (2 : ℝ) ^ D.s := by
        rw [← Real.exp_add, show 6 * D.logX + 5 * D.logX = 11 * D.logX by ring]
        exact hbig)
  
private lemma depth_m22_bounds (D : Data P) :
    exp (11 * D.logX) ≤ (2 : ℝ) ^ D.s ∧ (2 : ℝ) ^ D.s ≤ exp (11 * D.logX + 44) := by
  have hsPow : (2 : ℝ) ^ D.s = (D.m : ℝ) ^ 22 := by
    exact_mod_cast (show (2 : ℕ) ^ D.s = D.m ^ 22 by cases D.m_pow; simp_all [pow_mul])
  rw [hsPow]
  constructor
  · rw [show exp (11 * D.logX) = exp (D.logX / 2) ^ (22 : ℕ) by
      rw [← Real.exp_nat_mul]; congr 1; ring]
    exact pow_le_pow_left₀ (Real.exp_pos _).le D.m_mem.1 22
  · have hm : (D.m : ℝ) ≤ exp (D.logX / 2 + 2) :=
      (le_abs_self _).trans (inferInstance : D.HasLogUpper D.m (D.logX / 2 + 2)).out
    rw [show exp (11 * D.logX + 44) = exp (D.logX / 2 + 2) ^ (22 : ℕ) by
      rw [← Real.exp_nat_mul]; congr 1; ring]
    exact pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) D.m) hm 22

private lemma depth_bound_k_upper (D : Data P) : (D.k : ℝ) ≤ exp (5 * D.logX + 3) :=
  (le_abs_self _).trans (inferInstance : D.HasLogUpper D.k (5 * D.logX + 3)).out

private lemma depth_ceil_x42 (D : Data P) {C : ℝ} (hC : 60 * D.b / (D.k : ℝ) ≤ C) :
    D.x ^ 42 ≤ C := by
  have hk : 0 < (D.k : ℝ) := Nat.cast_pos.mpr D.k_pos
  refine ((le_div_iff₀ hk).2 ?_).trans hC
  rw [depth_x42]
  calc
    exp (42 * D.logX) * (D.k : ℝ) ≤ exp (42 * D.logX) * exp (5 * D.logX + 3) :=
      mul_le_mul_of_nonneg_left (depth_bound_k_upper D) (Real.exp_pos _).le
    _ ≤ D.b := by
      change exp (42 * D.logX) * exp (5 * D.logX + 3) ≤ exp D.logB
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by
        linarith only [depth_x_large D, D.scale.2.2.1, D.scale.2.2.2.1])
    _ ≤ 60 * D.b := by linarith only [show 0 ≤ D.b from (Real.exp_pos _).le]

private lemma depth_theta_budget (D : Data P) {C : ℝ} (hC : 60 * D.b / (D.k : ℝ) ≤ C) :
    ((D.b₂ : ℝ) + (D.a : ℝ) / D.x₁) * 2 ≤ C / (D.k : ℝ) / 2 / (2 : ℝ) ^ D.s := by
  let U := D.logB - D.logX₁ + D.logX + 2
  have hK : 0 < (D.k : ℝ) := Nat.cast_pos.mpr D.k_pos
  have hP : 0 < (2 : ℝ) ^ D.s := by positivity
  have hCK := (div_le_iff₀ hK).1 hC
  have ha : (D.a : ℝ) / D.x₁ ≤ exp U := by
    apply (div_le_iff₀ (Real.exp_pos D.logX₁)).2
    change (D.a : ℝ) ≤ exp U * exp D.logX₁
    have hA : (D.a : ℝ) ≤ exp (D.logB + D.logX + 1) :=
      (le_abs_self _).trans (inferInstance : D.HasLogUpper D.a (D.logB + D.logX + 1)).out
    rw [← Real.exp_add]
    exact hA.trans (Real.exp_le_exp.mpr (by dsimp [U]; linarith))
  have hb : (D.b₂ : ℝ) ≤ exp U :=
    (le_abs_self _).trans (inferInstance : D.HasLogUpper D.b₂ U).out
  have hB : ((D.b₂ : ℝ) + (D.a : ℝ) / D.x₁) * 2 ≤ 4 * exp U := by linarith only [ha, hb]
  have hBp : 0 ≤ ((D.b₂ : ℝ) + (D.a : ℝ) / D.x₁) * 2 := by positivity
  have hbd : 0 ≤ 4 * exp U := by positivity
  have hKw := depth_bound_k_upper D
  have hKsq : (D.k : ℝ) ^ 2 ≤ exp (10 * D.logX + 6) := by
    rw [show exp (10 * D.logX + 6) = exp (5 * D.logX + 3) ^ (2 : ℕ) by
      rw [← Real.exp_nat_mul]; congr 1; ring]
    exact pow_le_pow_left₀ hK.le hKw 2
  apply (le_div_iff₀ hP).2
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  apply (le_div_iff₀ hK).2
  refine le_of_mul_le_mul_right ?_ hK
  calc
    _ = (((D.b₂ : ℝ) + (D.a : ℝ) / D.x₁) * 2 * (2 : ℝ) ^ D.s) * (D.k : ℝ) ^ 2 * 2 := by ring
    _ ≤ (4 * exp U * exp (11 * D.logX + 44)) * exp (10 * D.logX + 6) * 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul hB (depth_m22_bounds D).2 hP.le hbd) hKsq
          (pow_nonneg hK.le _) (by positivity)) (by norm_num)
    _ = 8 * exp (U + (11 * D.logX + 44) + (10 * D.logX + 6)) := by
      rw [Real.exp_add (U + (11 * D.logX + 44)) (10 * D.logX + 6),
        Real.exp_add U (11 * D.logX + 44)]
      ring
    _ ≤ 8 * D.b := by
      change _ ≤ 8 * exp D.logB
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      dsimp [U]
      linarith only [depth_x_large D, D.scale.2.2.1]
    _ ≤ 60 * D.b := by linarith only [show 0 ≤ D.b from (Real.exp_pos _).le]
    _ ≤ C * ↑D.k := hCK

private lemma depth_tail_budget (D : Data P) {C : ℝ} (hC : 60 * D.b / (D.k : ℝ) ≤ C) :
    (2 : ℝ) ^ 2 * D.b * (D.k : ℝ) ≤ (2 : ℝ) ^ D.s * C := by
  have hK : 0 < (D.k : ℝ) := Nat.cast_pos.mpr D.k_pos
  have hCK := (div_le_iff₀ hK).1 hC
  have hKsq : (D.k : ℝ) ^ 2 ≤ exp (10 * D.logX + 6) := by
    rw [show exp (10 * D.logX + 6) = exp (5 * D.logX + 3) ^ (2 : ℕ) by
      rw [← Real.exp_nat_mul]; congr 1; ring]
    exact pow_le_pow_left₀ hK.le (depth_bound_k_upper D) 2
  have h : (4 : ℝ) * (D.k : ℝ) ^ 2 ≤ 60 * (2 : ℝ) ^ D.s := calc
    _ ≤ 4 * exp (10 * D.logX + 6) := mul_le_mul_of_nonneg_left hKsq (by norm_num)
    _ ≤ 4 * (2 : ℝ) ^ D.s := mul_le_mul_of_nonneg_left
      ((Real.exp_le_exp.mpr (by linarith only [depth_x_large D])).trans (depth_m22_bounds D).1) (by norm_num)
    _ ≤ _ := by linarith only [show 0 ≤ (2 : ℝ) ^ D.s by positivity]
  refine le_of_mul_le_mul_right ?_ hK
  calc
    _ = (4 * (D.k : ℝ) ^ 2) * D.b := by ring
    _ ≤ (60 * (2 : ℝ) ^ D.s) * D.b := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = (2 : ℝ) ^ D.s * (60 * D.b) := by ring
    _ ≤ (2 : ℝ) ^ D.s * (C * (D.k : ℝ)) := mul_le_mul_of_nonneg_left hCK (by positivity)
    _ = _ := by ring

/-- Let w(σ) ≤ n_σ ≤ w(σ) + x^42, p prime, (p/d) ≠ 1, L = F(p) + ∑v_p(`Data.depthLossInt`). Some i,
y, admissible (`IsFrobPacking`, partners −p^jσ, y = 0 unless p is inert), have (p/d) = −1, i = 1,
∑(v_p(n_σ!) − y_σ) ≤ L, or else ∑((1/(p−1) − ρ_p)n_σ + 4b₂ − y_σ) ≤ L. -/
lemma Data.exists_isFrobPacking {n : _ → ℕ} (hn : ∀ σ, D.nominalWeight σ ≤ n σ ∧ n σ ≤
  D.nominalWeight σ + D.x ^ 42) (hp : p.Prime) (h : chiK P.d p ≠ 1) : ∃ i y,
  IsFrobPacking p n i y ∧ let L := D.forcedPart p + ∑ s, (padicValNat p (D.depthLossInt (n s)) : ℝ)
  chiK P.d p = -1 ∧ i = 1 ∧ ∑ s, (padicValNat p (n s)! - y s : ℝ) ≤ L ∨
               ∑ s, ((1 / (p - 1) - nonsplitWeight P.d p) * n s + D.b₂ * 4 - y s) ≤ L := by
  rcases P.thirteen_le_of_chiK_ne_one hp h, Fact.mk hp,
    (depth_a_over_x₁ D)
  obtain ⟨hl, v⟩ := chiK_cases P.d p, @factorization_le_factorization_of_dvd_right p, D.k_pos
  simp [IsFrobPacking, forcedPart, localAsk, depthLossInt, ← sum_add_distrib,
    factorization_def, padicValNat_def, *] at v hl ⊢
  set c := ⌈(_ : ℝ)⌉₊
  have hc : 60 * D.b / (D.k : ℝ) ≤ (c : ℝ) := Nat.le_ceil _
  have w m := @multiplicity_mul_div_factorial p m _ ▸ multiplicity_factorial_mul _
  by_cases! hk : D.k < p
  · have ⟨_, g⟩ := hl.resolve_left (hk.not_ge <| ·.1 ▸ depth_d_le_k D)
    have h0 s : (n s - c) / p ≤ c := by
      grw [← @cast_le ℝ, cast_div_le, sub_le, ← le_ceil, (hn _).2, nominalWeight_add_le, hk]; bound
    use 1, fun s ↦ n (D.placeOfInt (-p) * s) ⊓ (n s - c) / p, ?_,
      .inl ⟨g, rfl, sum_le_sum fun s _ ↦ ?_⟩
    · simp_all [← eq_inv_mul_iff_mul_eq, filter_eq']
      grw [min_le_right, mul_div_le]; grind
    grw [v (factorial_dvd_factorial le_tsub_add), ← factorial_mul_ascFactorial, Nat.multiplicity_mul, w,
      v (by grw [h0, (n s - c).succ.factorial_dvd_ascFactorial]), g,
      ← (D.summable_localAsk h ..).le_tsum 1 (by bound)]
    any_goals positivity
    grind [posPart_def, cast_div_le.trans (by grw [show ↑(n s - c) ≤ D.nominalWeight s by
      grind [cast_sub, cast_eq_zero, nominalWeight_nonneg, (depth_ceil_x42 D hc)]])]
  have hu e h := Odd.neg_pow h (p : ℤ) ▸ (@placeOfInt_pow P D.s _ e).symm
  have N s := PLift.up fun i j a b c d e f ↦ mt
    (@two_pow_le_of_pow_eq_one (-p) (by lia) i D.s a ∘ by simp [Units.ext_iff, placeClass_placeOfInt
    (isCoprime_N₀_of_not_dvd (h ∘ @chiK_eq_one_of_dvd P p 0 hp)).neg_left]) (by
    have H := (Nat.mul_le_mul (Nat.add_le_add_right hk 1) (b.le.trans c)).trans_lt (depth_short_arc D)
    simpa using H) (D.three_term i j a b c s d
    (D.placeOfInt (-p) ^ i * s) e (D.placeOfInt (-p) ^ j * s) f (by simp [pow_right_comm]))
  let Q s e := e < D.s ∧ Odd e ∧ p ≠ P.d ∧ s ∈ D.thick ∧ D.placeOfInt (-p) ^ e * s ∈ D.thick
  choose i y hyn hq H using fun s ↦ @by_cases (Exists (Q s)) (∃ i y, p ^ i * y ≤ n s ∧
    (y ≠ 0 → Q s i) ∧ ∀ e, Q s e → e = i ∧ y = n s / p ^ e) (.imp fun e h ↦
      ⟨_, mul_div_le .., (N s).rec (by grind)⟩) (by simp_all)
  refine have hy s s' β hl _ _ _ e := ?_; ⟨i, y, ⟨by grind, hy, fun t ↦ (forall_or_exists_not
    _).elim (sum_eq_zero (M := ℕ) · ▸ hyn t) fun ⟨s, h⟩ ↦ ?_⟩, .inr (sum_le_sum fun s _ ↦ ?_)⟩
  · rw [hu, hu, ← pow_mul_pow_sub _ hl.le, mul_assoc, mul_right_inj] at e <;> cases N s <;> grind
  · specialize hyn s; grw [← le_pow, ← hp.two_le] at hyn; rw [sum_eq_single s, show y t = 0 by
      grind [by simpa [pow_add, mul_assoc] using (N s).1 (i s) (i t + i s)]]
    rify at *; repeat grind [nominalWeight, D.nominalWeight_mem_Icc t, mul_right_inj]
  have hθ e (h : e ≤ D.s) : (D.b₂ + D.a / D.x₁) * 2 ≤ c / p / 2 / 2 ^ e := by
    grw [hk, h] <;> first | exact depth_theta_budget D hc | norm_num
  have := hasSum_le (fun e ↦ ?_) (hasSum_live_inv_pow h (n s))
    (((D.summable_localAsk h (D.nominalWeight s)
    s).hasSum.add (hasSum_ite_eq (i s) ↑(y s))).add (hasSum_geometric_two' (c / p)))
  · nth_grw 1 [← v (factorial_dvd_ascFactorial ..), w, ← le_add_left, ← @floor_div_eq_div ℝ,
      ← sub_one_lt_floor]
    any_goals positivity
    cases hl <;> simp [And.right ‹_›] at * <;> grind [hθ 0 bot_le]
  clear hy hq hyn; specialize H s e; split <;> try simp; bound
  have h1 := (@div_le_self ℝ _ _ _ · (p ^ e) _ · (by bound))
  by_cases! hL : D.s ≤ e
  · nth_grw 1 [← le_add_of_nonneg_left (by bound), (hn _).2, nominalWeight_add_le,
      ← (by lia : 2 * 2 ≤ p), hk, cast_mul]; simp [field, mul_pow]
    grw [← hL] <;> first | exact depth_tail_budget D hc | norm_num
  grind -ring [=_ @floor_div_eq_div ℝ, posPart_def, sub_one_lt_floor, nominalWeight,
    ne_d_of_placeClass_eq, h1 _ (sub_nonneg.2 (hn s).1), → placeClass_of_thick]

open MvPowerSeries IsLocalRing IsUltrametricDist Finsupp HasAntidiagonal

/-- Let (p/d) ≠ 1, Θ in `Parameters.thetaProducts` (δ = r = 1, one copy), Θ(0) = 1, Θ carried by one
copy and Θ⁻¹ by five (`IsCarriedBy`), (i, y) admissible for n (`IsFrobPacking`). Then some b, τ ≤ n
with
|b| = ∑y_σ(p^{i_σ} + 1), |τ| = ∑y_σ satisfy `HasLargeSplit` N 6 b (p^{(1 − 1/(p−1))|τ| +
ρ_p|b|}/|τ!|_p). -/
lemma exists_hasLargeSplit_of_pairs {P s p} [hp : Fact p.Prime] [PadicPlace p] (l :
  chiK (Parameters.d P) p ≠ 1)
  {N Θ i y} {n : _ →₀ ℕ} (A : IsFrobPacking p (fun σ ↦ n (σ, ())) i y) (h0 : IsCarriedBy N 1 Θ)
  (h1 : constantCoeff Θ = 1) (r : IsCarriedBy N 5 Θ⁻¹) (H : Θ ∈ P.thetaProducts s 1 1 _) : ∃ b ≤ n,
  ∃ τ ≤ n, b.degree = ∑ σ, y σ * (p ^ i σ + 1) ∧ τ.degree = ∑ σ, y σ ∧ HasLargeSplit N 6 b (p ^ ((1
  - 1 / (p - 1)) * τ.degree + nonsplitWeight P.d p * b.degree + ∑ x, ↑(padicValNat p (τ x)!))) := by
  obtain ⟨_, ϖ, _, hϖ, -, J⟩ := hp.1.pos, P.thetaProducts_normal_form s l
  let t σ := (P.placeOfInt s (-p ^ i σ) * σ, ())
  let F := Θ.rescale fun _ ↦ ϖ
  let τ (s : Finset (Σ σ, Fin (y σ))) := ∑ x ∈ s, fun₀ | t x.1 => 1
  have ⟨Q, _, u, q, g⟩ := @cons_induction _ (fun s ↦ ∃ Q, ∃ u ≠ 0, IsLowestTerm (if y ·.1 = 0 then
    p ^ iSup i else 1) (.map (residue (valRingCp p)) Q) (∑ x ∈ s, .single (x.1, ()) (p ^ i x.1)) u ∧
    ∀ P, (p ^ (1 - 1 / (p - 1) : ℝ)) ^ (τ s).degree * ‖jet _ P (seriesToCp Q * F)‖ =
    ‖jet _ (P * .monomial (τ s) 1) F‖) ⟨1, 1, by simp [IsLowestTerm, τ]⟩ ?_ ⊤
  have q : _ ≤ ‖(seriesToCp Q).coeff _‖ := (isUnit_integer_iff_norm_eq_one.1
    ((residue_ne_zero_iff_isUnit _).1 ((q _ le_rfl).trans_ne (by simpa)))).ge
  grw [← mul_one (seriesToCp Q), ← map_mul_eq_one (rescale fun _ ↦ ϖ) (Θ.inv_mul_cancel
    (by simp [*])), mul_left_comm, coeff_mul, (nonempty_antidiagonal _).norm_sum_le_sup'_norm] at q
  obtain ⟨γ, β, h, le⟩ := by simpa using q
  refine ⟨_, ?A, _, .trans (le_add_left le_add_self) ?A, ?_, ?_, ((r γ).mul (h0 (β + τ ⊤))).mono ?_⟩
  iterate 3 simp +zetaDelta [Fintype.sum_sigma, mul_add, -single_mul, le_def, h,
    single_apply, ← add_assoc, mul_comm, by simpa [sum_filter, mul_comm] using A.2.2]
  have e := (g (.monomial β 1)).le
  simp [prod_fintype, ← add_choose_mul_factorial_mul_factorial, field, F, mul_add,
    norm_natCast_eq_inv_pow_padicValNat,
    ← cast_sum, rpow_neg, rpow_add, prod_pow_eq_pow_sum, ← degree_eq_sum, rpow_mul, *] at e le ⊢
  grw [norm_natCast_le_one, prod_const_one, one_mul] at e; grw [le, ← e]; linear_combination
  rintro ⟨σ, _, e⟩ z m ⟨Q, _, u, q, g⟩
  obtain ⟨o, κ, Ψ, V, w, Ψ0, H, D⟩ := (A.1 σ e.ne_bot).imp_right ((J 1 le_rfl Θ H).2 · rfl)
  have k :=
    w.trans_gt (by apply one_lt_rpow <;> grw [← P.thirteen_le_of_chiK_ne_one hp.1 l] <;> norm_num)
  have ⟨G, v⟩ := (V.isUnit_iff_constantCoeff.2 (by
    simpa [h1, Ψ0] using congr(‖coeff 0 $H‖).symm)).dvd (a := V.pderiv (t σ))
  let R := Ψ.pderiv (t σ) * Q + C ⟨_, norm_inv κ ▸ inv_le_one_of_one_le₀ k.le⟩ *
    (Q.pderiv (t σ) + Q * G)
  refine ⟨R, _, mul_ne_zero ((D ..).2 (by use i σ, (σ, ()))) u, ?_, by simp [τ, ← mul_assoc, m, w,
    MvPolynomial.monomial_single_add, ← g, jet_mul_X, one_add, pow_succ,
    show (seriesToCp Q * F).pderiv (t σ) = κ • (seriesToCp R * F) by
    simp [R, F, *, PowerSeries.subst, add_mul, mul_add, ← map_pderiv, ← smul_eq_C_mul,
      ← PowerSeries.derivative.eq_def, PowerSeries.derivative_exp, ← norm_pos_iff, rpow_pos_of_pos]
    ring_nf]⟩
  simp [m, R, (residue_eq_zero_iff _).2, k.ne', map_pderiv]; refine .mul ?_ q
  simp +contextual [t, IsLowestTerm, coeff_monomial, eq_ite_iff, (D ..).not_right,
    or_iff_not_imp_left, weight_single, ← pow_add, @forall_comm (_ ≤ _)]
  clear * - A e; grind [IsFrobPacking, Finite.le_ciSup i σ, pow_le_pow_iff_right₀ hp.1.one_lt,
    mul_right_inj]

-- Adapted from grh-compact for this module tree. See THIRD_PARTY.md and third_party/grh-compact/NOTICE.
