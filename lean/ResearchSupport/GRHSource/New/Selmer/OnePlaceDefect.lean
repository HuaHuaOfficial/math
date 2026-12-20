import ResearchSupport.GRHSource.New.Selmer.CrystallineBound

/-! Part of: Crystalline losses above ℓ are affordable (see New.Selmer.RibetElement).

This file: Crystalline defect of the dual of a block at one place, by cases. -/

open Lift CoeffRing Module Nat Classical NeZero NumberField Data Finset

private lemma one_place_scale {P : Parameters} (D : Data P) : (1000 : ℝ) ≤ D.logX := by
  linarith only [(c_ge (P := P)).1, D.scale.1, D.scale.2.1]

private lemma one_place_conductor_le {P : Parameters} (D : Data P) : P.N₀ * P.d ≤ D.k * D.t := by
  have hc : P.c ≤ Real.exp D.logX := by
    linarith only [(c_ge (P := P)).1, D.scale.1, D.scale.2.1, Real.add_one_le_exp D.logX]
  have hK : Real.exp (5 * D.logX + (-2)) ≤ (D.k : ℝ) :=
    (inferInstance : D.HasLogLower D.k (5 * D.logX + (-2))).out
  have hT₀ : Real.exp (5 * D.logX + 0) ≤ (D.t : ℝ) :=
    (inferInstance : D.HasLogLower D.t (5 * D.logX + 0)).out
  have hT : Real.exp (5 * D.logX) ≤ (D.t : ℝ) := by simpa only [add_zero] using hT₀
  exact_mod_cast (show (P.N₀ : ℝ) * (P.d : ℝ) ≤ (D.k : ℝ) * D.t by
    calc
      _ ≤ Real.exp D.logX * Real.exp D.logX :=
        mul_le_mul ((c_ge (P := P)).2.1.trans hc) ((c_ge (P := P)).2.2.1.trans hc)
          (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ ≤ Real.exp (5 * D.logX + (-2)) * Real.exp (5 * D.logX) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith only [one_place_scale D])
      _ ≤ _ := mul_le_mul hK hT (Real.exp_pos _).le (Nat.cast_nonneg _))

private lemma one_place_three_t_le {P : Parameters} (D : Data P) : 3 * D.t ≤ D.h₂ := by
  have hT : (D.t : ℝ) ≤ Real.exp (5 * D.logX + 8) :=
    (le_abs_self _).trans (inferInstance : D.HasLogUpper D.t (5 * D.logX + 8)).out
  have hh : Real.exp (40 * D.logX + 0) ≤ (D.h₂ : ℝ) :=
    (inferInstance : D.HasLogLower D.h₂ (40 * D.logX + 0)).out
  exact_mod_cast (show 3 * (D.t : ℝ) ≤ (D.h₂ : ℝ) by
    calc
      _ ≤ Real.exp 2 * Real.exp (5 * D.logX + 8) :=
        mul_le_mul (by linarith only [Real.add_one_le_exp (2 : ℝ)]) hT
          (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ ≤ Real.exp (40 * D.logX + 0) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith only [one_place_scale D])
      _ ≤ _ := hh)

private lemma one_place_h₂_pow_bound {P : Parameters} (D : Data P) : D.h₂ ^ 3 ≤ ((2 : ℕ) ^ D.s) ^ 12 := by
  have hh : (D.h₂ : ℝ) ≤ Real.exp (40 * D.logX + 25) :=
    (le_abs_self _).trans (inferInstance : D.HasLogUpper D.h₂ (40 * D.logX + 25)).out
  have hPow : (2 : ℝ) ^ D.s = (D.m : ℝ) ^ 22 := by
    exact_mod_cast (show (2 : ℕ) ^ D.s = D.m ^ 22 by cases D.m_pow; simp_all [pow_mul])
  have hl : Real.exp (11 * D.logX) ≤ (2 : ℝ) ^ D.s := by
    rw [hPow, show Real.exp (11 * D.logX) = Real.exp (D.logX / 2) ^ (22 : ℕ) by
      rw [← Real.exp_nat_mul]; congr 1; ring]
    exact pow_le_pow_left₀ (Real.exp_pos _).le D.m_mem.1 22
  exact_mod_cast (show (D.h₂ : ℝ) ^ 3 ≤ ((2 : ℝ) ^ D.s) ^ 12 by
    calc
      _ ≤ Real.exp (40 * D.logX + 25) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hh 3
      _ = Real.exp (120 * D.logX + 75) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (132 * D.logX) :=
        Real.exp_le_exp.mpr (by linarith only [one_place_scale D])
      _ = Real.exp (11 * D.logX) ^ (12 : ℕ) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hl 12)

private lemma one_place_bound_mul {a b u v : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : a ≤ Real.exp u) (h₂ : b ≤ Real.exp v) : a * b ≤ Real.exp (u + v) := by
  rw [Real.exp_add]
  exact mul_le_mul h₁ h₂ hb (Real.exp_pos _).le

private lemma one_place_bound_add {a b u v : ℝ}
    (ha : a ≤ Real.exp u) (hb : b ≤ Real.exp u) (hu : u + 1 ≤ v) :
    a + b ≤ Real.exp v := calc
  _ ≤ 2 * Real.exp u := by linarith only [ha, hb]
  _ ≤ Real.exp (u + 1) := by
    rw [Real.exp_add, mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left Real.exp_one_gt_two.le (Real.exp_pos _).le
  _ ≤ _ := Real.exp_le_exp.mpr hu

private lemma one_place_bound_pow {a u v : ℝ} (k : ℕ) (ha : 0 ≤ a)
    (hle : a ≤ Real.exp u) (hscale : (k : ℝ) * u ≤ v) :
    a ^ k ≤ Real.exp v := calc
  _ ≤ Real.exp u ^ k := pow_le_pow_left₀ ha hle k
  _ = Real.exp ((k : ℝ) * u) := by rw [← Real.exp_nat_mul]
  _ ≤ _ := Real.exp_le_exp.mpr hscale

private lemma one_place_prime1 {P : Parameters} (D : Data P) (n : Fin 2) :
    ((((D.b₁ + ((D.m * D.h) + D.h₂)) + (6 * ((4 * D.t) + ((D.h₂ ^ 2) + 1)))) + ((D.r ^ 2) * ((((D.r + D.t) * D.r) + 1) ^ 2))) + 2) < D.g n := by
  have hx := one_place_scale D
  have hq5 : (D.b₁ : ℝ) ≤ Real.exp ((D.logB) + (2)) :=
    (le_abs_self _).trans (inferInstance : D.HasLogUpper D.b₁ (D.logB + 2)).out
  have hq8 : (D.m : ℝ) ≤ Real.exp ((D.logX / 2) + (2)) :=
    (le_abs_self _).trans (inferInstance : D.HasLogUpper D.m (D.logX / 2 + 2)).out
  have hq9 : (D.h : ℝ) ≤ Real.exp ((40 * D.logX) + (27)) :=
    (le_abs_self _).trans (inferInstance : D.HasLogUpper D.h (40 * D.logX + 27)).out
  have hq7 : ((D.m : ℝ) * (D.h : ℝ)) ≤ Real.exp ((40.5 * D.logX) + (29)) :=
    (one_place_bound_mul (by positivity) (by positivity) hq8 hq9).trans
      (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1]))
  have hq10 : (D.h₂ : ℝ) ≤ Real.exp ((40 * D.logX) + (25)) :=
    (le_abs_self _).trans (inferInstance : D.HasLogUpper D.h₂ (40 * D.logX + 25)).out
  have hq6 : (((D.m : ℝ) * (D.h : ℝ)) + (D.h₂ : ℝ)) ≤ Real.exp ((40.5 * D.logX) + (30)) :=
    one_place_bound_add (u := ((40.5 * D.logX) + (29)))
      (hq7.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (hq10.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])
  have hq4 : ((D.b₁ : ℝ) + (((D.m : ℝ) * (D.h : ℝ)) + (D.h₂ : ℝ))) ≤ Real.exp ((D.logB) + (3)) :=
    one_place_bound_add (u := ((D.logB) + (2)))
      (hq5.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (hq6.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])
  have hq12 : (6 : ℝ) ≤ Real.exp ((6)) :=
    by linarith only [Real.add_one_le_exp (6 : ℝ)]
  have hq15 : (4 : ℝ) ≤ Real.exp ((4)) :=
    by linarith only [Real.add_one_le_exp (4 : ℝ)]
  have hq16 : (D.t : ℝ) ≤ Real.exp ((5 * D.logX) + (8)) :=
    (le_abs_self _).trans (inferInstance : D.HasLogUpper D.t (5 * D.logX + 8)).out
  have hq14 : (4 * (D.t : ℝ)) ≤ Real.exp ((5 * D.logX) + (12)) :=
    (one_place_bound_mul (by positivity) (by positivity) hq15 hq16).trans
      (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1]))
  have hq18 : ((D.h₂ : ℝ) ^ 2) ≤ Real.exp ((80 * D.logX) + (50)) :=
    one_place_bound_pow 2 (by positivity) hq10 (by norm_num <;> ring_nf <;> linarith only [hx])
  have hq19 : (1 : ℝ) ≤ Real.exp (0) :=
    by rw [Real.exp_zero]
  have hq17 : (((D.h₂ : ℝ) ^ 2) + 1) ≤ Real.exp ((80 * D.logX) + (51)) :=
    one_place_bound_add (u := ((80 * D.logX) + (50)))
      (hq18.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (hq19.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])
  have hq13 : ((4 * (D.t : ℝ)) + (((D.h₂ : ℝ) ^ 2) + 1)) ≤ Real.exp ((80 * D.logX) + (52)) :=
    one_place_bound_add (u := ((80 * D.logX) + (51)))
      (hq14.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (hq17.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])
  have hq11 : (6 * ((4 * (D.t : ℝ)) + (((D.h₂ : ℝ) ^ 2) + 1))) ≤ Real.exp ((80 * D.logX) + (58)) :=
    (one_place_bound_mul (by positivity) (by positivity) hq12 hq13).trans
      (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1]))
  have hq3 : (((D.b₁ : ℝ) + (((D.m : ℝ) * (D.h : ℝ)) + (D.h₂ : ℝ))) + (6 * ((4 * (D.t : ℝ)) + (((D.h₂ : ℝ) ^ 2) + 1)))) ≤ Real.exp ((D.logB) + (4)) :=
    one_place_bound_add (u := ((D.logB) + (3)))
      (hq4.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (hq11.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])
  have hq22 : (D.r : ℝ) ≤ Real.exp ((5 * D.logX) + (3)) :=
    (le_abs_self _).trans (inferInstance : D.HasLogUpper D.r (5 * D.logX + 3)).out
  have hq21 : ((D.r : ℝ) ^ 2) ≤ Real.exp ((10 * D.logX) + (6)) :=
    one_place_bound_pow 2 (by positivity) hq22 (by norm_num <;> ring_nf <;> linarith only [hx])
  have hq26 : ((D.r : ℝ) + (D.t : ℝ)) ≤ Real.exp ((5 * D.logX) + (9)) :=
    one_place_bound_add (u := ((5 * D.logX) + (8)))
      (hq22.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (hq16.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])
  have hq25 : (((D.r : ℝ) + (D.t : ℝ)) * (D.r : ℝ)) ≤ Real.exp ((10 * D.logX) + (12)) :=
    (one_place_bound_mul (by positivity) (by positivity) hq26 hq22).trans
      (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1]))
  have hq24 : ((((D.r : ℝ) + (D.t : ℝ)) * (D.r : ℝ)) + 1) ≤ Real.exp ((10 * D.logX) + (13)) :=
    one_place_bound_add (u := ((10 * D.logX) + (12)))
      (hq25.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (hq19.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])
  have hq23 : (((((D.r : ℝ) + (D.t : ℝ)) * (D.r : ℝ)) + 1) ^ 2) ≤ Real.exp ((20 * D.logX) + (26)) :=
    one_place_bound_pow 2 (by positivity) hq24 (by norm_num <;> ring_nf <;> linarith only [hx])
  have hq20 : (((D.r : ℝ) ^ 2) * (((((D.r : ℝ) + (D.t : ℝ)) * (D.r : ℝ)) + 1) ^ 2)) ≤ Real.exp ((30 * D.logX) + (32)) :=
    (one_place_bound_mul (by positivity) (by positivity) hq21 hq23).trans
      (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1]))
  have hq2 : ((((D.b₁ : ℝ) + (((D.m : ℝ) * (D.h : ℝ)) + (D.h₂ : ℝ))) + (6 * ((4 * (D.t : ℝ)) + (((D.h₂ : ℝ) ^ 2) + 1)))) + (((D.r : ℝ) ^ 2) * (((((D.r : ℝ) + (D.t : ℝ)) * (D.r : ℝ)) + 1) ^ 2))) ≤ Real.exp ((D.logB) + (5)) :=
    one_place_bound_add (u := ((D.logB) + (4)))
      (hq3.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (hq20.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])
  have hq27 : (2 : ℝ) ≤ Real.exp ((2)) :=
    by linarith only [Real.add_one_le_exp (2 : ℝ)]
  have hq1 : (((((D.b₁ : ℝ) + (((D.m : ℝ) * (D.h : ℝ)) + (D.h₂ : ℝ))) + (6 * ((4 * (D.t : ℝ)) + (((D.h₂ : ℝ) ^ 2) + 1)))) + (((D.r : ℝ) ^ 2) * (((((D.r : ℝ) + (D.t : ℝ)) * (D.r : ℝ)) + 1) ^ 2))) + 2) ≤ Real.exp ((D.logB) + (6)) :=
    one_place_bound_add (u := ((D.logB) + (5)))
      (hq2.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (hq27.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])
  have hlow : Real.exp (10 * D.logB) ≤ (D.g n : ℝ) := (inferInstance : D.HasLogLower (D.g n) (10 * D.logB)).out
  exact_mod_cast (show (((((D.b₁ : ℝ) + (((D.m : ℝ) * (D.h : ℝ)) + (D.h₂ : ℝ))) + (6 * ((4 * (D.t : ℝ)) + (((D.h₂ : ℝ) ^ 2) + 1)))) + (((D.r : ℝ) ^ 2) * (((((D.r : ℝ) + (D.t : ℝ)) * (D.r : ℝ)) + 1) ^ 2))) + 2) < (D.g n : ℝ) from
    hq1.trans_lt
      ((Real.exp_lt_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])).trans_le hlow))

private lemma one_place_prime2 {P : Parameters} (D : Data P) (n : Fin 2) :
    ((((D.b₂ + ((D.m * D.h) + D.h₂)) + (6 * ((4 * D.t) + ((D.h₂ ^ 2) + 1)))) + ((D.r ^ 2) * ((((D.r + D.t) * D.r) + 1) ^ 2))) + 2) < D.g n := by
  have hx := one_place_scale D
  have hq5 : (D.b₂ : ℝ) ≤ Real.exp ((D.logB) - (D.logX₁) + (D.logX) + (2)) :=
    (le_abs_self _).trans (inferInstance : D.HasLogUpper D.b₂ (D.logB - D.logX₁ + D.logX + 2)).out
  have hq8 : (D.m : ℝ) ≤ Real.exp ((D.logX / 2) + (2)) :=
    (le_abs_self _).trans (inferInstance : D.HasLogUpper D.m (D.logX / 2 + 2)).out
  have hq9 : (D.h : ℝ) ≤ Real.exp ((40 * D.logX) + (27)) :=
    (le_abs_self _).trans (inferInstance : D.HasLogUpper D.h (40 * D.logX + 27)).out
  have hq7 : ((D.m : ℝ) * (D.h : ℝ)) ≤ Real.exp ((40.5 * D.logX) + (29)) :=
    (one_place_bound_mul (by positivity) (by positivity) hq8 hq9).trans
      (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1]))
  have hq10 : (D.h₂ : ℝ) ≤ Real.exp ((40 * D.logX) + (25)) :=
    (le_abs_self _).trans (inferInstance : D.HasLogUpper D.h₂ (40 * D.logX + 25)).out
  have hq6 : (((D.m : ℝ) * (D.h : ℝ)) + (D.h₂ : ℝ)) ≤ Real.exp ((40.5 * D.logX) + (30)) :=
    one_place_bound_add (u := ((40.5 * D.logX) + (29)))
      (hq7.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (hq10.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])
  have hq4 : ((D.b₂ : ℝ) + (((D.m : ℝ) * (D.h : ℝ)) + (D.h₂ : ℝ))) ≤ Real.exp ((D.logB) - (D.logX₁) + (D.logX) + (3)) :=
    one_place_bound_add (u := ((D.logB) - (D.logX₁) + (D.logX) + (2)))
      (hq5.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (hq6.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])
  have hq12 : (6 : ℝ) ≤ Real.exp ((6)) :=
    by linarith only [Real.add_one_le_exp (6 : ℝ)]
  have hq15 : (4 : ℝ) ≤ Real.exp ((4)) :=
    by linarith only [Real.add_one_le_exp (4 : ℝ)]
  have hq16 : (D.t : ℝ) ≤ Real.exp ((5 * D.logX) + (8)) :=
    (le_abs_self _).trans (inferInstance : D.HasLogUpper D.t (5 * D.logX + 8)).out
  have hq14 : (4 * (D.t : ℝ)) ≤ Real.exp ((5 * D.logX) + (12)) :=
    (one_place_bound_mul (by positivity) (by positivity) hq15 hq16).trans
      (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1]))
  have hq18 : ((D.h₂ : ℝ) ^ 2) ≤ Real.exp ((80 * D.logX) + (50)) :=
    one_place_bound_pow 2 (by positivity) hq10 (by norm_num <;> ring_nf <;> linarith only [hx])
  have hq19 : (1 : ℝ) ≤ Real.exp (0) :=
    by rw [Real.exp_zero]
  have hq17 : (((D.h₂ : ℝ) ^ 2) + 1) ≤ Real.exp ((80 * D.logX) + (51)) :=
    one_place_bound_add (u := ((80 * D.logX) + (50)))
      (hq18.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (hq19.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])
  have hq13 : ((4 * (D.t : ℝ)) + (((D.h₂ : ℝ) ^ 2) + 1)) ≤ Real.exp ((80 * D.logX) + (52)) :=
    one_place_bound_add (u := ((80 * D.logX) + (51)))
      (hq14.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (hq17.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])
  have hq11 : (6 * ((4 * (D.t : ℝ)) + (((D.h₂ : ℝ) ^ 2) + 1))) ≤ Real.exp ((80 * D.logX) + (58)) :=
    (one_place_bound_mul (by positivity) (by positivity) hq12 hq13).trans
      (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1]))
  have hq3 : (((D.b₂ : ℝ) + (((D.m : ℝ) * (D.h : ℝ)) + (D.h₂ : ℝ))) + (6 * ((4 * (D.t : ℝ)) + (((D.h₂ : ℝ) ^ 2) + 1)))) ≤ Real.exp ((D.logB) - (D.logX₁) + (D.logX) + (4)) :=
    one_place_bound_add (u := ((D.logB) - (D.logX₁) + (D.logX) + (3)))
      (hq4.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (hq11.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])
  have hq22 : (D.r : ℝ) ≤ Real.exp ((5 * D.logX) + (3)) :=
    (le_abs_self _).trans (inferInstance : D.HasLogUpper D.r (5 * D.logX + 3)).out
  have hq21 : ((D.r : ℝ) ^ 2) ≤ Real.exp ((10 * D.logX) + (6)) :=
    one_place_bound_pow 2 (by positivity) hq22 (by norm_num <;> ring_nf <;> linarith only [hx])
  have hq26 : ((D.r : ℝ) + (D.t : ℝ)) ≤ Real.exp ((5 * D.logX) + (9)) :=
    one_place_bound_add (u := ((5 * D.logX) + (8)))
      (hq22.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (hq16.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])
  have hq25 : (((D.r : ℝ) + (D.t : ℝ)) * (D.r : ℝ)) ≤ Real.exp ((10 * D.logX) + (12)) :=
    (one_place_bound_mul (by positivity) (by positivity) hq26 hq22).trans
      (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1]))
  have hq24 : ((((D.r : ℝ) + (D.t : ℝ)) * (D.r : ℝ)) + 1) ≤ Real.exp ((10 * D.logX) + (13)) :=
    one_place_bound_add (u := ((10 * D.logX) + (12)))
      (hq25.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (hq19.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])
  have hq23 : (((((D.r : ℝ) + (D.t : ℝ)) * (D.r : ℝ)) + 1) ^ 2) ≤ Real.exp ((20 * D.logX) + (26)) :=
    one_place_bound_pow 2 (by positivity) hq24 (by norm_num <;> ring_nf <;> linarith only [hx])
  have hq20 : (((D.r : ℝ) ^ 2) * (((((D.r : ℝ) + (D.t : ℝ)) * (D.r : ℝ)) + 1) ^ 2)) ≤ Real.exp ((30 * D.logX) + (32)) :=
    (one_place_bound_mul (by positivity) (by positivity) hq21 hq23).trans
      (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1]))
  have hq2 : ((((D.b₂ : ℝ) + (((D.m : ℝ) * (D.h : ℝ)) + (D.h₂ : ℝ))) + (6 * ((4 * (D.t : ℝ)) + (((D.h₂ : ℝ) ^ 2) + 1)))) + (((D.r : ℝ) ^ 2) * (((((D.r : ℝ) + (D.t : ℝ)) * (D.r : ℝ)) + 1) ^ 2))) ≤ Real.exp ((D.logB) - (D.logX₁) + (D.logX) + (5)) :=
    one_place_bound_add (u := ((D.logB) - (D.logX₁) + (D.logX) + (4)))
      (hq3.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (hq20.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])
  have hq27 : (2 : ℝ) ≤ Real.exp ((2)) :=
    by linarith only [Real.add_one_le_exp (2 : ℝ)]
  have hq1 : (((((D.b₂ : ℝ) + (((D.m : ℝ) * (D.h : ℝ)) + (D.h₂ : ℝ))) + (6 * ((4 * (D.t : ℝ)) + (((D.h₂ : ℝ) ^ 2) + 1)))) + (((D.r : ℝ) ^ 2) * (((((D.r : ℝ) + (D.t : ℝ)) * (D.r : ℝ)) + 1) ^ 2))) + 2) ≤ Real.exp ((D.logB) - (D.logX₁) + (D.logX) + (6)) :=
    one_place_bound_add (u := ((D.logB) - (D.logX₁) + (D.logX) + (5)))
      (hq2.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (hq27.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])
  have hlow : Real.exp (10 * D.logB) ≤ (D.g n : ℝ) := (inferInstance : D.HasLogLower (D.g n) (10 * D.logB)).out
  exact_mod_cast (show (((((D.b₂ : ℝ) + (((D.m : ℝ) * (D.h : ℝ)) + (D.h₂ : ℝ))) + (6 * ((4 * (D.t : ℝ)) + (((D.h₂ : ℝ) ^ 2) + 1)))) + (((D.r : ℝ) ^ 2) * (((((D.r : ℝ) + (D.t : ℝ)) * (D.r : ℝ)) + 1) ^ 2))) + 2) < (D.g n : ℝ) from
    hq1.trans_lt
      ((Real.exp_lt_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])).trans_le hlow))

private lemma one_place_tame_budget {P : Parameters} (D : Data P) :
    (((2 * ((3 * (((D.r : ℝ) ^ 2) * (((((D.r : ℝ) + (D.t : ℝ)) * (D.r : ℝ)) + 1) ^ 2))) + (150 * (((((D.h₂ : ℝ) ^ 2) + 1) + (4 * (D.t : ℝ))) + 1)))) * (D.k : ℝ)) * (D.t : ℝ)) ≤ (D.b₁ : ℝ) := by
  have hx := one_place_scale D
  have hq4 : (2 : ℝ) ≤ Real.exp ((2)) :=
    by linarith only [Real.add_one_le_exp (2 : ℝ)]
  have hq7 : (3 : ℝ) ≤ Real.exp ((3)) :=
    by linarith only [Real.add_one_le_exp (3 : ℝ)]
  have hq10 : (D.r : ℝ) ≤ Real.exp ((5 * D.logX) + (3)) :=
    (le_abs_self _).trans (inferInstance : D.HasLogUpper D.r (5 * D.logX + 3)).out
  have hq9 : ((D.r : ℝ) ^ 2) ≤ Real.exp ((10 * D.logX) + (6)) :=
    one_place_bound_pow 2 (by positivity) hq10 (by norm_num <;> ring_nf <;> linarith only [hx])
  have hq15 : (D.t : ℝ) ≤ Real.exp ((5 * D.logX) + (8)) :=
    (le_abs_self _).trans (inferInstance : D.HasLogUpper D.t (5 * D.logX + 8)).out
  have hq14 : ((D.r : ℝ) + (D.t : ℝ)) ≤ Real.exp ((5 * D.logX) + (9)) :=
    one_place_bound_add (u := ((5 * D.logX) + (8)))
      (hq10.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (hq15.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])
  have hq13 : (((D.r : ℝ) + (D.t : ℝ)) * (D.r : ℝ)) ≤ Real.exp ((10 * D.logX) + (12)) :=
    (one_place_bound_mul (by positivity) (by positivity) hq14 hq10).trans
      (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1]))
  have hq16 : (1 : ℝ) ≤ Real.exp (0) :=
    by rw [Real.exp_zero]
  have hq12 : ((((D.r : ℝ) + (D.t : ℝ)) * (D.r : ℝ)) + 1) ≤ Real.exp ((10 * D.logX) + (13)) :=
    one_place_bound_add (u := ((10 * D.logX) + (12)))
      (hq13.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (hq16.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])
  have hq11 : (((((D.r : ℝ) + (D.t : ℝ)) * (D.r : ℝ)) + 1) ^ 2) ≤ Real.exp ((20 * D.logX) + (26)) :=
    one_place_bound_pow 2 (by positivity) hq12 (by norm_num <;> ring_nf <;> linarith only [hx])
  have hq8 : (((D.r : ℝ) ^ 2) * (((((D.r : ℝ) + (D.t : ℝ)) * (D.r : ℝ)) + 1) ^ 2)) ≤ Real.exp ((30 * D.logX) + (32)) :=
    (one_place_bound_mul (by positivity) (by positivity) hq9 hq11).trans
      (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1]))
  have hq6 : (3 * (((D.r : ℝ) ^ 2) * (((((D.r : ℝ) + (D.t : ℝ)) * (D.r : ℝ)) + 1) ^ 2))) ≤ Real.exp ((30 * D.logX) + (35)) :=
    (one_place_bound_mul (by positivity) (by positivity) hq7 hq8).trans
      (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1]))
  have hq18 : (150 : ℝ) ≤ Real.exp ((150)) :=
    by linarith only [Real.add_one_le_exp (150 : ℝ)]
  have hq23 : (D.h₂ : ℝ) ≤ Real.exp ((40 * D.logX) + (25)) :=
    (le_abs_self _).trans (inferInstance : D.HasLogUpper D.h₂ (40 * D.logX + 25)).out
  have hq22 : ((D.h₂ : ℝ) ^ 2) ≤ Real.exp ((80 * D.logX) + (50)) :=
    one_place_bound_pow 2 (by positivity) hq23 (by norm_num <;> ring_nf <;> linarith only [hx])
  have hq21 : (((D.h₂ : ℝ) ^ 2) + 1) ≤ Real.exp ((80 * D.logX) + (51)) :=
    one_place_bound_add (u := ((80 * D.logX) + (50)))
      (hq22.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (hq16.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])
  have hq25 : (4 : ℝ) ≤ Real.exp ((4)) :=
    by linarith only [Real.add_one_le_exp (4 : ℝ)]
  have hq24 : (4 * (D.t : ℝ)) ≤ Real.exp ((5 * D.logX) + (12)) :=
    (one_place_bound_mul (by positivity) (by positivity) hq25 hq15).trans
      (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1]))
  have hq20 : ((((D.h₂ : ℝ) ^ 2) + 1) + (4 * (D.t : ℝ))) ≤ Real.exp ((80 * D.logX) + (52)) :=
    one_place_bound_add (u := ((80 * D.logX) + (51)))
      (hq21.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (hq24.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])
  have hq19 : (((((D.h₂ : ℝ) ^ 2) + 1) + (4 * (D.t : ℝ))) + 1) ≤ Real.exp ((80 * D.logX) + (53)) :=
    one_place_bound_add (u := ((80 * D.logX) + (52)))
      (hq20.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (hq16.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])
  have hq17 : (150 * (((((D.h₂ : ℝ) ^ 2) + 1) + (4 * (D.t : ℝ))) + 1)) ≤ Real.exp ((80 * D.logX) + (203)) :=
    (one_place_bound_mul (by positivity) (by positivity) hq18 hq19).trans
      (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1]))
  have hq5 : ((3 * (((D.r : ℝ) ^ 2) * (((((D.r : ℝ) + (D.t : ℝ)) * (D.r : ℝ)) + 1) ^ 2))) + (150 * (((((D.h₂ : ℝ) ^ 2) + 1) + (4 * (D.t : ℝ))) + 1))) ≤ Real.exp ((80 * D.logX) + (204)) :=
    one_place_bound_add (u := ((80 * D.logX) + (203)))
      (hq6.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (hq17.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])
  have hq3 : (2 * ((3 * (((D.r : ℝ) ^ 2) * (((((D.r : ℝ) + (D.t : ℝ)) * (D.r : ℝ)) + 1) ^ 2))) + (150 * (((((D.h₂ : ℝ) ^ 2) + 1) + (4 * (D.t : ℝ))) + 1)))) ≤ Real.exp ((80 * D.logX) + (206)) :=
    (one_place_bound_mul (by positivity) (by positivity) hq4 hq5).trans
      (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1]))
  have hq26 : (D.k : ℝ) ≤ Real.exp ((5 * D.logX) + (3)) :=
    (le_abs_self _).trans (inferInstance : D.HasLogUpper D.k (5 * D.logX + 3)).out
  have hq2 : ((2 * ((3 * (((D.r : ℝ) ^ 2) * (((((D.r : ℝ) + (D.t : ℝ)) * (D.r : ℝ)) + 1) ^ 2))) + (150 * (((((D.h₂ : ℝ) ^ 2) + 1) + (4 * (D.t : ℝ))) + 1)))) * (D.k : ℝ)) ≤ Real.exp ((85 * D.logX) + (209)) :=
    (one_place_bound_mul (by positivity) (by positivity) hq3 hq26).trans
      (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1]))
  have hq1 : (((2 * ((3 * (((D.r : ℝ) ^ 2) * (((((D.r : ℝ) + (D.t : ℝ)) * (D.r : ℝ)) + 1) ^ 2))) + (150 * (((((D.h₂ : ℝ) ^ 2) + 1) + (4 * (D.t : ℝ))) + 1)))) * (D.k : ℝ)) * (D.t : ℝ)) ≤ Real.exp ((90 * D.logX) + (217)) :=
    (one_place_bound_mul (by positivity) (by positivity) hq2 hq15).trans
      (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1]))
  have hlow : Real.exp (D.logB + (-2)) ≤ (D.b₁ : ℝ) := (inferInstance : D.HasLogLower D.b₁ (D.logB + (-2))).out
  exact hq1.trans
      ((Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])).trans hlow)

private lemma one_place_body_budget {P : Parameters} (D : Data P) :
    (99 * ((((((D.k * D.t) * (D.k * D.t)) + (((4 * D.t) + 1) * (D.k * D.t))) + (D.k * D.t)) + (4 * D.t)) + D.m)) ≤ D.h₂ := by
  have hx := one_place_scale D
  have hq2 : (99 : ℝ) ≤ Real.exp ((99)) :=
    by linarith only [Real.add_one_le_exp (99 : ℝ)]
  have hq9 : (D.k : ℝ) ≤ Real.exp ((5 * D.logX) + (3)) :=
    (le_abs_self _).trans (inferInstance : D.HasLogUpper D.k (5 * D.logX + 3)).out
  have hq10 : (D.t : ℝ) ≤ Real.exp ((5 * D.logX) + (8)) :=
    (le_abs_self _).trans (inferInstance : D.HasLogUpper D.t (5 * D.logX + 8)).out
  have hq8 : ((D.k : ℝ) * (D.t : ℝ)) ≤ Real.exp ((10 * D.logX) + (11)) :=
    (one_place_bound_mul (by positivity) (by positivity) hq9 hq10).trans
      (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1]))
  have hq7 : (((D.k : ℝ) * (D.t : ℝ)) * ((D.k : ℝ) * (D.t : ℝ))) ≤ Real.exp ((20 * D.logX) + (22)) :=
    (one_place_bound_mul (by positivity) (by positivity) hq8 hq8).trans
      (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1]))
  have hq14 : (4 : ℝ) ≤ Real.exp ((4)) :=
    by linarith only [Real.add_one_le_exp (4 : ℝ)]
  have hq13 : (4 * (D.t : ℝ)) ≤ Real.exp ((5 * D.logX) + (12)) :=
    (one_place_bound_mul (by positivity) (by positivity) hq14 hq10).trans
      (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1]))
  have hq15 : (1 : ℝ) ≤ Real.exp (0) :=
    by rw [Real.exp_zero]
  have hq12 : ((4 * (D.t : ℝ)) + 1) ≤ Real.exp ((5 * D.logX) + (13)) :=
    one_place_bound_add (u := ((5 * D.logX) + (12)))
      (hq13.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (hq15.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])
  have hq11 : (((4 * (D.t : ℝ)) + 1) * ((D.k : ℝ) * (D.t : ℝ))) ≤ Real.exp ((15 * D.logX) + (24)) :=
    (one_place_bound_mul (by positivity) (by positivity) hq12 hq8).trans
      (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1]))
  have hq6 : ((((D.k : ℝ) * (D.t : ℝ)) * ((D.k : ℝ) * (D.t : ℝ))) + (((4 * (D.t : ℝ)) + 1) * ((D.k : ℝ) * (D.t : ℝ)))) ≤ Real.exp ((20 * D.logX) + (23)) :=
    one_place_bound_add (u := ((20 * D.logX) + (22)))
      (hq7.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (hq11.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])
  have hq5 : (((((D.k : ℝ) * (D.t : ℝ)) * ((D.k : ℝ) * (D.t : ℝ))) + (((4 * (D.t : ℝ)) + 1) * ((D.k : ℝ) * (D.t : ℝ)))) + ((D.k : ℝ) * (D.t : ℝ))) ≤ Real.exp ((20 * D.logX) + (24)) :=
    one_place_bound_add (u := ((20 * D.logX) + (23)))
      (hq6.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (hq8.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])
  have hq4 : ((((((D.k : ℝ) * (D.t : ℝ)) * ((D.k : ℝ) * (D.t : ℝ))) + (((4 * (D.t : ℝ)) + 1) * ((D.k : ℝ) * (D.t : ℝ)))) + ((D.k : ℝ) * (D.t : ℝ))) + (4 * (D.t : ℝ))) ≤ Real.exp ((20 * D.logX) + (25)) :=
    one_place_bound_add (u := ((20 * D.logX) + (24)))
      (hq5.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (hq13.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])
  have hq16 : (D.m : ℝ) ≤ Real.exp ((D.logX / 2) + (2)) :=
    (le_abs_self _).trans (inferInstance : D.HasLogUpper D.m (D.logX / 2 + 2)).out
  have hq3 : (((((((D.k : ℝ) * (D.t : ℝ)) * ((D.k : ℝ) * (D.t : ℝ))) + (((4 * (D.t : ℝ)) + 1) * ((D.k : ℝ) * (D.t : ℝ)))) + ((D.k : ℝ) * (D.t : ℝ))) + (4 * (D.t : ℝ))) + (D.m : ℝ)) ≤ Real.exp ((20 * D.logX) + (26)) :=
    one_place_bound_add (u := ((20 * D.logX) + (25)))
      (hq4.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (hq16.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])
  have hq1 : (99 * (((((((D.k : ℝ) * (D.t : ℝ)) * ((D.k : ℝ) * (D.t : ℝ))) + (((4 * (D.t : ℝ)) + 1) * ((D.k : ℝ) * (D.t : ℝ)))) + ((D.k : ℝ) * (D.t : ℝ))) + (4 * (D.t : ℝ))) + (D.m : ℝ))) ≤ Real.exp ((20 * D.logX) + (125)) :=
    (one_place_bound_mul (by positivity) (by positivity) hq2 hq3).trans
      (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1]))
  have hlow : Real.exp (40 * D.logX + 0) ≤ (D.h₂ : ℝ) := (inferInstance : D.HasLogLower D.h₂ (40 * D.logX + 0)).out
  exact_mod_cast (show (99 * (((((((D.k : ℝ) * (D.t : ℝ)) * ((D.k : ℝ) * (D.t : ℝ))) + (((4 * (D.t : ℝ)) + 1) * ((D.k : ℝ) * (D.t : ℝ)))) + ((D.k : ℝ) * (D.t : ℝ))) + (4 * (D.t : ℝ))) + (D.m : ℝ))) ≤ (D.h₂ : ℝ) from
    hq1.trans
      ((Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])).trans hlow))

private lemma one_place_b2_budget {P : Parameters} (D : Data P) :
    (99 * (D.h₂ ^ 3)) ≤ D.b₂ := by
  have hx := one_place_scale D
  have hq2 : (99 : ℝ) ≤ Real.exp ((99)) :=
    by linarith only [Real.add_one_le_exp (99 : ℝ)]
  have hq4 : (D.h₂ : ℝ) ≤ Real.exp ((40 * D.logX) + (25)) :=
    (le_abs_self _).trans (inferInstance : D.HasLogUpper D.h₂ (40 * D.logX + 25)).out
  have hq3 : ((D.h₂ : ℝ) ^ 3) ≤ Real.exp ((120 * D.logX) + (75)) :=
    one_place_bound_pow 3 (by positivity) hq4 (by norm_num <;> ring_nf <;> linarith only [hx])
  have hq1 : (99 * ((D.h₂ : ℝ) ^ 3)) ≤ Real.exp ((120 * D.logX) + (174)) :=
    (one_place_bound_mul (by positivity) (by positivity) hq2 hq3).trans
      (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1]))
  have hlow : Real.exp (D.logB - D.logX₁ + D.logX + 0) ≤ (D.b₂ : ℝ) := (inferInstance : D.HasLogLower D.b₂ (D.logB - D.logX₁ + D.logX + 0)).out
  exact_mod_cast (show (99 * ((D.h₂ : ℝ) ^ 3)) ≤ (D.b₂ : ℝ) from
    hq1.trans
      ((Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])).trans hlow))

private lemma one_place_b1_budget {P : Parameters} (D : Data P) :
    (99 * (D.b₂ * ((D.h₂ ^ 3) + 1))) ≤ D.b₁ := by
  have hx := one_place_scale D
  have hq2 : (99 : ℝ) ≤ Real.exp ((99)) :=
    by linarith only [Real.add_one_le_exp (99 : ℝ)]
  have hq4 : (D.b₂ : ℝ) ≤ Real.exp ((D.logB) - (D.logX₁) + (D.logX) + (2)) :=
    (le_abs_self _).trans (inferInstance : D.HasLogUpper D.b₂ (D.logB - D.logX₁ + D.logX + 2)).out
  have hq7 : (D.h₂ : ℝ) ≤ Real.exp ((40 * D.logX) + (25)) :=
    (le_abs_self _).trans (inferInstance : D.HasLogUpper D.h₂ (40 * D.logX + 25)).out
  have hq6 : ((D.h₂ : ℝ) ^ 3) ≤ Real.exp ((120 * D.logX) + (75)) :=
    one_place_bound_pow 3 (by positivity) hq7 (by norm_num <;> ring_nf <;> linarith only [hx])
  have hq8 : (1 : ℝ) ≤ Real.exp (0) :=
    by rw [Real.exp_zero]
  have hq5 : (((D.h₂ : ℝ) ^ 3) + 1) ≤ Real.exp ((120 * D.logX) + (76)) :=
    one_place_bound_add (u := ((120 * D.logX) + (75)))
      (hq6.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (hq8.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])
  have hq3 : ((D.b₂ : ℝ) * (((D.h₂ : ℝ) ^ 3) + 1)) ≤ Real.exp ((D.logB) - (D.logX₁) + (121 * D.logX) + (78)) :=
    (one_place_bound_mul (by positivity) (by positivity) hq4 hq5).trans
      (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1]))
  have hq1 : (99 * ((D.b₂ : ℝ) * (((D.h₂ : ℝ) ^ 3) + 1))) ≤ Real.exp ((D.logB) - (D.logX₁) + (121 * D.logX) + (177)) :=
    (one_place_bound_mul (by positivity) (by positivity) hq2 hq3).trans
      (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1]))
  have hlow : Real.exp (D.logB + (-2)) ≤ (D.b₁ : ℝ) := (inferInstance : D.HasLogLower D.b₁ (D.logB + (-2))).out
  exact_mod_cast (show (99 * ((D.b₂ : ℝ) * (((D.h₂ : ℝ) ^ 3) + 1))) ≤ (D.b₁ : ℝ) from
    hq1.trans
      ((Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])).trans hlow))

private lemma one_place_jump_budget {P : Parameters} (D : Data P) :
    (99 * ((((((D.h₂ ^ 2) + 1) + (4 * D.t)) * (D.k * D.t)) + ((D.h₂ ^ 2) + 1)) + D.h₂)) ≤ D.h₂ ^ 3 := by
  have hx := one_place_scale D
  have hq2 : (99 : ℝ) ≤ Real.exp ((99)) :=
    by linarith only [Real.add_one_le_exp (99 : ℝ)]
  have hq9 : (D.h₂ : ℝ) ≤ Real.exp ((40 * D.logX) + (25)) :=
    (le_abs_self _).trans (inferInstance : D.HasLogUpper D.h₂ (40 * D.logX + 25)).out
  have hq8 : ((D.h₂ : ℝ) ^ 2) ≤ Real.exp ((80 * D.logX) + (50)) :=
    one_place_bound_pow 2 (by positivity) hq9 (by norm_num <;> ring_nf <;> linarith only [hx])
  have hq10 : (1 : ℝ) ≤ Real.exp (0) :=
    by rw [Real.exp_zero]
  have hq7 : (((D.h₂ : ℝ) ^ 2) + 1) ≤ Real.exp ((80 * D.logX) + (51)) :=
    one_place_bound_add (u := ((80 * D.logX) + (50)))
      (hq8.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (hq10.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])
  have hq12 : (4 : ℝ) ≤ Real.exp ((4)) :=
    by linarith only [Real.add_one_le_exp (4 : ℝ)]
  have hq13 : (D.t : ℝ) ≤ Real.exp ((5 * D.logX) + (8)) :=
    (le_abs_self _).trans (inferInstance : D.HasLogUpper D.t (5 * D.logX + 8)).out
  have hq11 : (4 * (D.t : ℝ)) ≤ Real.exp ((5 * D.logX) + (12)) :=
    (one_place_bound_mul (by positivity) (by positivity) hq12 hq13).trans
      (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1]))
  have hq6 : ((((D.h₂ : ℝ) ^ 2) + 1) + (4 * (D.t : ℝ))) ≤ Real.exp ((80 * D.logX) + (52)) :=
    one_place_bound_add (u := ((80 * D.logX) + (51)))
      (hq7.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (hq11.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])
  have hq15 : (D.k : ℝ) ≤ Real.exp ((5 * D.logX) + (3)) :=
    (le_abs_self _).trans (inferInstance : D.HasLogUpper D.k (5 * D.logX + 3)).out
  have hq14 : ((D.k : ℝ) * (D.t : ℝ)) ≤ Real.exp ((10 * D.logX) + (11)) :=
    (one_place_bound_mul (by positivity) (by positivity) hq15 hq13).trans
      (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1]))
  have hq5 : (((((D.h₂ : ℝ) ^ 2) + 1) + (4 * (D.t : ℝ))) * ((D.k : ℝ) * (D.t : ℝ))) ≤ Real.exp ((90 * D.logX) + (63)) :=
    (one_place_bound_mul (by positivity) (by positivity) hq6 hq14).trans
      (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1]))
  have hq4 : ((((((D.h₂ : ℝ) ^ 2) + 1) + (4 * (D.t : ℝ))) * ((D.k : ℝ) * (D.t : ℝ))) + (((D.h₂ : ℝ) ^ 2) + 1)) ≤ Real.exp ((90 * D.logX) + (64)) :=
    one_place_bound_add (u := ((90 * D.logX) + (63)))
      (hq5.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (hq7.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])
  have hq3 : (((((((D.h₂ : ℝ) ^ 2) + 1) + (4 * (D.t : ℝ))) * ((D.k : ℝ) * (D.t : ℝ))) + (((D.h₂ : ℝ) ^ 2) + 1)) + (D.h₂ : ℝ)) ≤ Real.exp ((90 * D.logX) + (65)) :=
    one_place_bound_add (u := ((90 * D.logX) + (64)))
      (hq4.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (hq9.trans (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])))
      (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])
  have hq1 : (99 * (((((((D.h₂ : ℝ) ^ 2) + 1) + (4 * (D.t : ℝ))) * ((D.k : ℝ) * (D.t : ℝ))) + (((D.h₂ : ℝ) ^ 2) + 1)) + (D.h₂ : ℝ))) ≤ Real.exp ((90 * D.logX) + (164)) :=
    (one_place_bound_mul (by positivity) (by positivity) hq2 hq3).trans
      (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1]))
  have hlow : Real.exp (120 * D.logX) ≤ ((D.h₂ : ℝ) ^ 3) := by
    rw [show Real.exp (120 * D.logX) = Real.exp (40 * D.logX + 0) ^ (3 : ℕ) by
      rw [← Real.exp_nat_mul]; congr 1; ring]
    exact pow_le_pow_left₀ (Real.exp_pos _).le
      (inferInstance : D.HasLogLower D.h₂ (40 * D.logX + 0)).out 3
  exact_mod_cast (show (99 * (((((((D.h₂ : ℝ) ^ 2) + 1) + (4 * (D.t : ℝ))) * ((D.k : ℝ) * (D.t : ℝ))) + (((D.h₂ : ℝ) ^ 2) + 1)) + (D.h₂ : ℝ))) ≤ ((D.h₂ : ℝ) ^ 3) from
    hq1.trans
      ((Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])).trans hlow))

private lemma one_place_card_budget {P : Parameters} (D : Data P) :
    (2 * D.f) ≤ D.h₂ := by
  have hx := one_place_scale D
  have hq2 : (2 : ℝ) ≤ Real.exp ((2)) :=
    by linarith only [Real.add_one_le_exp (2 : ℝ)]
  have hq3 : (D.f : ℝ) ≤ Real.exp ((11 * D.logX) + (D.logB.log / 5) + ((P.c : ℝ))) :=
    ((le_abs_self _).trans (inferInstance : D.HasLogUpper D.f (11 * D.logX + (D.logB.log / 5 + P.c))).out).trans
      (Real.exp_le_exp.mpr (by linarith))
  have hq1 : (2 * (D.f : ℝ)) ≤ Real.exp ((11 * D.logX) + (2) + (D.logB.log / 5) + ((P.c : ℝ))) :=
    (one_place_bound_mul (by positivity) (by positivity) hq2 hq3).trans
      (Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1]))
  have hlow : Real.exp (40 * D.logX + 0) ≤ (D.h₂ : ℝ) := (inferInstance : D.HasLogLower D.h₂ (40 * D.logX + 0)).out
  exact_mod_cast (show (2 * (D.f : ℝ)) ≤ (D.h₂ : ℝ) from
    hq1.trans
      ((Real.exp_le_exp.mpr (by linarith only [hx, D.scale.1, D.scale.2.1, D.scale.2.2.1, D.scale.2.2.2.1])).trans hlow))

private lemma one_place_delta_budget {P : Parameters} (D : Data P) :
    D.m * D.h + D.h₂ < D.h₂ ^ 2 + 1 := by
  have hx := one_place_scale D
  have hm : (D.m : ℝ) ≤ Real.exp (D.logX / 2 + 2) :=
    (le_abs_self _).trans (inferInstance : D.HasLogUpper D.m (D.logX / 2 + 2)).out
  have hh : (D.h : ℝ) ≤ Real.exp (40 * D.logX + 27) :=
    (le_abs_self _).trans (inferInstance : D.HasLogUpper D.h (40 * D.logX + 27)).out
  have hh₂ : (D.h₂ : ℝ) ≤ Real.exp (40 * D.logX + 25) :=
    (le_abs_self _).trans (inferInstance : D.HasLogUpper D.h₂ (40 * D.logX + 25)).out
  have hmH : (D.m : ℝ) * (D.h : ℝ) ≤ Real.exp (41 * D.logX) :=
    (one_place_bound_mul (by positivity) (by positivity) hm hh).trans
      (Real.exp_le_exp.mpr (by linarith only [hx]))
  have hhalf : (D.h₂ : ℝ) ≤ Real.exp (41 * D.logX) :=
    hh₂.trans (Real.exp_le_exp.mpr (by linarith only [hx]))
  have hbody : (D.m : ℝ) * (D.h : ℝ) + (D.h₂ : ℝ) ≤ Real.exp (42 * D.logX) :=
    one_place_bound_add hmH hhalf (by linarith only [hx])
  have htarget : Real.exp (80 * D.logX) ≤ (D.h₂ : ℝ) ^ (2 : ℕ) := by
    rw [show Real.exp (80 * D.logX) = Real.exp (40 * D.logX + 0) ^ (2 : ℕ) by
      rw [← Real.exp_nat_mul]; congr 1; ring]
    exact pow_le_pow_left₀ (Real.exp_pos _).le
      (inferInstance : D.HasLogLower D.h₂ (40 * D.logX + 0)).out 2
  exact_mod_cast (show (D.m : ℝ) * (D.h : ℝ) + (D.h₂ : ℝ) < (D.h₂ : ℝ) ^ 2 + 1 from
    (hbody.trans_lt ((Real.exp_lt_exp.mpr (by linarith only [hx])).trans_le htarget)).trans
      (by linarith))

private lemma one_place_g_dvd {P : Parameters} (D : Data P) (n : Fin 2) : D.g n ∣ D.gProd := by
  fin_cases n <;> simp [gProd]

private lemma one_place_m_log {P : Parameters} (D : Data P) :
    2 * Real.log (4 * (D.b₁ : ℝ)) < (D.m : ℝ) := by
  have hx := one_place_scale D
  have hX₁ : 0 < D.logX₁ := by linarith only [hx, D.scale.2.2.1]
  have hB : 0 < D.logB := by linarith only [hX₁, D.scale.2.2.2.1]
  have bpos : (0 : ℝ) < D.b₁ :=
    (Real.exp_pos _).trans_le (inferInstance : D.HasLogLower D.b₁ (D.logB + (-2))).out
  have hb : (D.b₁ : ℝ) ≤ Real.exp (D.logB + 2) :=
    (le_abs_self _).trans (inferInstance : D.HasLogUpper D.b₁ (D.logB + 2)).out
  have hj : 4 * (D.b₁ : ℝ) ≤ Real.exp (D.logB + 6) := calc
    _ ≤ Real.exp 4 * Real.exp (D.logB + 2) :=
      mul_le_mul (by linarith only [Real.add_one_le_exp (4 : ℝ)]) hb bpos.le (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hlog := (Real.log_le_iff_le_exp (mul_pos (by norm_num : (0 : ℝ) < 4) bpos)).2 hj
  have hbexp : D.logB ≤ Real.exp (D.logX / 100) := by
    rw [← Real.exp_log hB]
    exact Real.exp_le_exp.mpr (by linarith only [D.scale.2.1])
  have hExpOne : 1 ≤ Real.exp (D.logX / 100) := by
    linarith only [hx, Real.add_one_le_exp (D.logX / 100)]
  have hExpBig : 14 ≤ Real.exp (D.logX / 10) := by
    linarith only [hx, Real.add_one_le_exp (D.logX / 10)]
  calc
    _ ≤ 14 * Real.exp (D.logX / 100) := by linarith only [hlog, hbexp, hExpOne]
    _ ≤ Real.exp (D.logX / 10) * Real.exp (D.logX / 100) :=
      mul_le_mul_of_nonneg_right hExpBig (Real.exp_pos _).le
    _ < Real.exp (D.logX / 2) := by
      rw [← Real.exp_add]
      exact Real.exp_lt_exp.mpr (by linarith only [hx])
    _ ≤ _ := D.m_mem.1

private lemma one_place_tame_real {P : Parameters} (D : Data P) :
    2 * (3 * ((D.r : ℝ) ^ 2 * (((D.r : ℝ) + (D.t : ℝ)) * (D.r : ℝ) + 1) ^ 2) +
      150 * ((D.h₂ : ℝ) ^ 2 + 1 + 4 * (D.t : ℝ) + 1)) ≤
      10 ^ 6 * ((D.m : ℝ) / (D.k : ℝ) * ((D.b₁ : ℝ) * 1)) / (D.t : ℝ) := by
  let L : ℝ := 2 * (3 * ((D.r : ℝ) ^ 2 * (((D.r : ℝ) + (D.t : ℝ)) * (D.r : ℝ) + 1) ^ 2) +
      150 * ((D.h₂ : ℝ) ^ 2 + 1 + 4 * (D.t : ℝ) + 1))
  change L ≤ _
  have ht : (0 : ℝ) < (D.t : ℝ) := by exact_mod_cast D.t_odd.pos
  have hk : (0 : ℝ) < (D.k : ℝ) := by exact_mod_cast D.k_pos
  have hm : (1 : ℝ) ≤ (D.m : ℝ) :=
    (show 1 ≤ Real.exp (D.logX / 2) from
      by linarith only [one_place_scale D, Real.add_one_le_exp (D.logX / 2)]).trans D.m_mem.1
  apply (le_div_iff₀ ht).2
  have hnum : L * (D.t : ℝ) ≤ (D.b₁ : ℝ) / (D.k : ℝ) := (le_div_iff₀ hk).2 (by
    calc
      _ = L * (D.k : ℝ) * (D.t : ℝ) := by ring
      _ ≤ _ := one_place_tame_budget D)
  refine hnum.trans ?_
  rw [mul_one, div_mul_eq_mul_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (by nlinarith only [hm, mul_nonneg (show 0 ≤ (D.m : ℝ) - 1 by linarith) (Nat.cast_nonneg (α := ℝ) D.b₁),
      Nat.cast_nonneg (α := ℝ) D.b₁]) hk.le

/-- Local loss at one place above ℓ. For O large take lattices: one of rank r with row jumps J,
others with single jump c ∈ [0, t); and a class `Lift.InClass` with jumps among theirs, crystalline,
or tame for ℓ ∣ g. For L among them and in the class, Z_f(L^∨(1)) modulo `Lift.cupOrthogonal` has
normalised length ≤ [G_ℓ : j(Γ)]·rk L·loss/x, x = 1 for the row, else D.t.

Crystalline losses above ℓ are affordable. -/
lemma block_defect_le_at_place {P ℓ Γ} {D : Data P} [hp : ThePrime ℓ] [PadicIso ℓ] [Group Γ] [𝒥 :
  OverGp Γ ℓ] [TopologicalSpace Γ] {e r t J} (hJ : IsRowType D r t J) (hj :
  IsCompletionGroup e 𝒥.toGp) : ∀ᶠ O : CoeffRing ℓ in .atTop, ∀ {L : _ → GalLattice O Γ} {F K U},
  (∃ n, ℓ = D.g n ∧ ∀ s, IsWeilPair (toGp s) 0 → Lift.IsTameType ℓ D.r ((D.r + D.t) * D.r) (K s)) ∨
  F = ⊤ ∧ K = ⊥ → (∀ g, ∀ a ∈ U g, ∃ i, jump (L i).ρ g a ≠ 0) →
  (∀ i g, HasJumps (L i).ρ (coeffEmb O g) (i.elim (J (complexEmbOf e g)) fun c : Fin t ↦ {↑c})) →
  finrank O (L none) = r → ∀ c, let x := ite (c = none) 1 D.t; InClass F K U (L c) →
    O.normLength (relLength (crysCocycles (L c).tateDual.ρ) (cupOrthogonal (InClass F K U) _)) ≤
    𝒥.toGp.range.index * ↑(finrank O (L c) * (loss D ℓ / x)) := by
  obtain ⟨⟨k, -, he, un, y, A, hy⟩, N, ⟨i, a, m⟩⟩ := exists_kummer_chart Γ,
    (one_place_conductor_le D).trans' ∘
    le_of_dvd one_le ∘ hp.out.dvd_of_dvd_pow ∘ (dvd_trans · P.N₁_mul_d_dvd_M_omega), hJ.low_or_high,
    D.t_odd.pos, D.k_pos, hJ.t_le, (one_place_three_t_le D), D.h₂.le_mul_self
  filter_upwards [eventually_primitiveRoot (ℓ ^ k.f.val - 1)] with O ⟨ζ, z⟩ L F K U Y B T rfl c x H
  choose r R using @coeffEmb_surjective _ _ O; replace T i g a := R g ▸ T i _ a
  simp [T, Option.exists, Fin.exists_iff] at B
  have W g : let σ := complexEmbOf e (r g)
    let v := (IsInJumpWindow (D.h₂ ^ 2 + 1) · (ite (id (.mk σ ∈ D.thick)) D.b₁ D.b₂ + (i * D.h +
      D.h₂ - 2 * D.t)) (4 * D.t)); v (-cmSign σ) (U g) ∧ v (cmSign σ) ((U g).image (-· - 1)) := by
    intro σ; simpa [IsInJumpWindow, ← forall_and] using
      fun u h ↦ by obtain ⟨h, ⟨⟩⟩ := (B g u h).imp_left (m σ u),
      Int.units_eq_one_or (cmSign σ) <;> simp [*, w, abs_le] at h ⊢ <;> lia
  obtain ⟨hD, ⟨X⟩, ⟨n, ⟨⟩, Y⟩ | ⟨⟨⟩, ⟨⟩⟩⟩ := H.dual, (by lia : x ≤ D.t ∧ 0 < x), Y
  · have G g := (hj.2 g).2 (fixes_emb_of_fixes_rootsOfUnity fun z hz ↦
      (exists_apply_eq_pow (P.not_dvd_N₁_mul_d_of_modEq_one (D.g_modEq_one _)) hz
      g).elim (by simp [pow_eq_pow_of_modEq ((D.g_modEq_one _).pow _) hz]))
    refine normLength_defect_le hD.isPotCrys ?_ (tame_types_exponent (Γ :=
      ⟨Γ⟩) hj.1 G hD Y (hj.complexEmbOf_eq_iff.2
       (G (_ / 1)) ▸ W ·) (by
         grw [sub_le, a]
         split
         · exact one_place_prime1 D n
         · exact one_place_prime2 D n))
    grw [finrank_linearMap_self, loss]
    simp only [padicValNat_def]
    grw [← one_le_multiplicity_of_dvd out, ← le_self_add, X]
    gcongr
    all_goals first
      | exact one_place_g_dvd D n
      | exact Nat.mul_pos D.k_pos D.t_odd.pos
      | exact one_place_tame_real D
      | rify; exact one_place_tame_real D
  let F := (coeffEmb O · ζ)
  have C {g g' k} (this : F g' = F g ^ k) :=
    cycCharMod_eq_iff.1 (cycCharMod_eq_of_isPrimitiveRoot (g := g' * g⁻¹) (.map_of_injective
    (.coe_submonoidClass_iff.2 z) g.injective) (by simpa [coeffEmb, F, ← map_pow]))
  let w z g := ite (ℓ ∣ D.cycloConductor) (.mk (complexEmbOf e g) ∈ D.thick) (F g = z)
  have u h := un fun _ ↦
    (hj.2 _).2 ∘ fixes_emb_of_fixes_rootsOfUnity ∘ apply_eq_self_of_mem_inertiaGroup h
  have σ h g g' (H : F g = F g' ^ 1) :=
    hj.complexEmbOf_eq_iff.2 (k.chart_isChartOf _ ⟨(fixes_roots_iff_fixesLambda (g * g'⁻¹)).1
    (by simpa using C H), sub_eq_iff_eq_add.2 (u h).1 ▸ by simp [k.theta_E]⟩)
  refine crystalline_defect_le (Γ := ⟨Γ⟩) (D.k * D.t) D.m D.h₂ (finrank O (L c) * D.m / (D.k * x))
    (Nat.mul_pos D.k_pos D.t_odd.pos) (one_place_body_budget D) (one_place_b2_budget D)
    (by simpa only [mul_add, mul_one] using one_place_b1_budget D)
    (one_place_m_log D) (by grw [sub_le, a]; exact one_place_delta_budget D)
    (one_place_jump_budget D) (W · |>.1) (fun g _ h ↦ (W g).2 _
    (filter_subset (jump (L c).tateDual.ρ g · ≠ 0) _ h)) (hD.imp_right (by simp +contextual)) ?_ (by
    simp [loss, finrank_linearMap]; grw [cast_div_le, cast_div_le, ← X]; field
    norm_cast; clear * -
    lia) k ⟨ζ, by erw [card_units, card_flatFq, z.1]⟩ (∃ g, .mk (complexEmbOf e g) ∈ D.thick ∧
    F g = ·) (cmSign ∘ complexEmbOf e ∘ epsilon ∘ w) hj.1 he (by
    grw [Nat.le_mul_of_pos_right k.e k.f.pos, he, hj.index_eq_card_range, Finite.card_subtype_le]
    simpa [Embeddings.card, finrank_eq_two_mul_card_infinitePlace] using one_place_card_budget D)
    (fun g H ↦ by clear * - R σ H N C; grind [cmSign_eq_of_thick, @epsilon_spec _ (w (g ζ)) (by
    grind)]) (if h : _ then .inr ⟨N h, by simp [w, h]⟩ else .inl ⟨u h, le_of_not_ge (h ∘ (dvd_trans
    · (.trans (by cbv) ((P.3.mul_right _).mul_right _))) ∘ hp.out.dvd_primorial_iff.2)⟩) (by
    rintro h _ a p b q ⟨_, c, ⟨⟩⟩ ⟨_, _, E⟩ ⟨_, v, B⟩
    rcases (pow_sub_one_mul out _).trans (apply_eq_pow_of_isFrob hy (not_dvd_ordCompl hp.out out)
      ((P.isPrimitiveRoot_zeta.pow_of_dvd out (ordProj_dvd ..)).map_of_injective
      e.injective).1).symm,
      log_mono .refl hp.out.one_lt (one_place_h₂_pow_bound D) with X
    simp [(hj.2 _).1 A, P.isPrimitiveRoot_zeta.ne_zero out, ← pow_mul 2] at *
    apply not_thick_of_short_arc c v (C B _ X) (C (by rwa [E, ← pow_mul, ← pow_add]) _ X)
      h <;> omega)
  cases c <;> [left; right] <;> simp [jump_tateDual H.isPotCrys, x,
    Nat.le_div_iff_mul_le, *] <;> clear W T H hD C
  exact fun g ↦ ⟨by grind [Int.units_natAbs], (hJ.card_low_le _).trans' (by
    gcongr; induction J _ using Multiset.induction <;> simp [Multiset.count_cons,
    Multiset.countP_cons, sub_eq_iff_eq_add, neg_eq_iff_eq_neg]; lia)⟩
  grind

-- Adapted from grh-compact for this module tree. See THIRD_PARTY.md and third_party/grh-compact/NOTICE.
