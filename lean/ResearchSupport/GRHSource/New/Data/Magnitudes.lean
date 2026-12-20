import ResearchSupport.GRHSource.New.Data.AdmissibleData

/-! Set-up for this proof: size bookkeeping for the data of this proof.

This file: Logarithmic size calculus (upper and lower exponent bounds) for the parameters of the
data. -/

noncomputable section

open Real Set Finset Nat NeZero

namespace Data

variable {P} (D : Data P) {F G l l' c : ℝ} {A B : ℕ} {u}

/-- A bound on the size of the real F on a logarithmic scale: |F| ≤ exp(l) if u is true, and
exp(l) ≤ F if u is false. -/
class HasLogBound (D : Data P) (u : Bool) F (l :
  outParam ℝ) where out : ite u (|F| ≤ exp l) (exp l ≤ F)

lemma c_ge : 64 ≤ P.c ∧ P.N₀ ≤ P.c ∧ P.d ≤ P.c ∧ φ P.N₀ ≤ P.c := by
  grw [totient_le]; grind [Parameters.c, sum_nonneg, ofNat_lt_cast, P.lt_d]

attribute [local grind!] HasLogBound NeZero exp_pos exp_log exp_zero add_one_le_exp inv_anti₀
  one_le_cast ceil_lt_add_one le_ceil ceil_eq_zero s_le log_mul

lemma r_odd : Odd D.r := by grind [D.r_pow]

/-- The number m of the data is even. -/
lemma m_even : Even D.m := by grind [D.m_pow]

attribute [grind! .] c_ge r_odd m_even

lemma placeClass_of_thick : ∀ σ ∈ D.thick, P.placeClass ⟨_, rfl⟩ σ = -1 :=
  D.thick_eq_neg_one_mod _ ⟨_, rfl⟩

/-- For reals F and l, the statement that |F| ≤ exp(l). -/
abbrev HasLogUpper := D.HasLogBound true

/-- For reals F and l, the statement that exp(l) ≤ F. -/
abbrev HasLogLower := D.HasLogBound false

lemma HasLogBound.pos [D.HasLogLower F l] : 0 < F := by grind

section

variable {D}

private lemma scales_pos (D : Data P) : 0 < D.logX ∧ 0 < D.logX₁ ∧ 0 < D.logB := by
  have hx : 0 < D.logX := by linarith only [(c_ge (P := P)).1, D.scale.1, D.scale.2.1]
  have hx₁ : 0 < D.logX₁ := by linarith only [hx, D.scale.2.2.1]
  exact ⟨hx, hx₁, by linarith only [hx₁, D.scale.2.2.2.1]⟩

instance : HasLogBound D u D.logB D.logB.log := by
  have hb := (scales_pos D).2.2
  constructor
  cases u <;> simp [Real.exp_log hb, abs_of_pos hb]

instance : HasLogBound D u D.logX₁ D.logX₁.log := by
  have hx₁ := (scales_pos D).2.1
  constructor
  cases u <;> simp [Real.exp_log hx₁, abs_of_pos hx₁]

instance : D.HasLogUpper D.s D.logX₁.log := by
  constructor
  change |(D.s : ℝ)| ≤ exp D.logX₁.log
  rw [abs_of_nonneg (by positivity), Real.exp_log (scales_pos D).2.1]
  linarith only [D.s_le, (scales_pos D).1, D.scale.2.2.1]

variable [HasLogBound D u F l] [HasLogBound D u G l']

lemma HasLogBound.of_mem_Icc {l} (G H := F) [D.HasLogLower G l] [D.HasLogUpper H l'] (e :
  F ∈ Icc G H := by simp) (a : ite u (l' ≤ c)
  (c ≤ l) := by
    cases u <;> dsimp
    all_goals first
    | rfl
    | linarith only [(c_ge (P := P)).1, D.scale.1, D.scale.2.1,
        D.scale.2.2.1, D.scale.2.2.2.1, D.scale.2.2.2.2]
    | grind [D.scale]) : HasLogBound D u F c := by
  have hG : exp l ≤ G := (inferInstance : D.HasLogLower G l).out
  have hH : |H| ≤ exp l' := (inferInstance : D.HasLogUpper H l').out
  clear * - e a hG hH
  constructor
  cases u
  · change exp c ≤ F
    exact (Real.exp_le_exp.mpr a).trans (hG.trans e.1)
  · change |F| ≤ exp c
    rw [abs_of_nonneg ((Real.exp_pos l).le.trans (hG.trans e.1))]
    exact e.2.trans ((le_abs_self H).trans (hH.trans (Real.exp_le_exp.mpr a)))

instance (priority := low) hasLogBound_natCast [NeZero A] :
  HasLogBound D u A (ite u A 0) := by grind

instance (priority := low) [A.AtLeastTwo] : HasLogBound D u ofNat(A) (ite u ofNat(A) 0) :=
  hasLogBound_natCast

instance : HasLogBound D u 1 0 := by grind

instance : HasLogBound D u c.exp c := by grind

instance hasLogBound_mul : HasLogBound D u (F * G) (l + l') := by grind [exp_add, mul_le_mul]

instance hasLogBound_add : HasLogBound D u (F + G) (max l l' + ite u 1 0) := ⟨by
  split; grw [exp_add, ← exp_one_gt_two, exp_monotone.map_max]; repeat grind⟩

instance [D.HasLogLower F l] : D.HasLogUpper F⁻¹ (-l) := by grind [exp_neg]

instance [D.HasLogUpper F l] [D.HasLogLower F l'] : D.HasLogLower F⁻¹ (-l) := by grind [exp_neg]

instance [HasLogBound D u G⁻¹ l'] : HasLogBound D u (F / G) (l + l') := by
  rw [div_eq_mul_inv]
  exact hasLogBound_mul (D := D) (F := F) (G := G⁻¹) (l := l) (l' := l')

instance : HasLogBound D u (F ^ A) (A * l) := by grind [exp_nat_mul, pow_le_pow_left₀]

instance : HasLogBound D u √F (l / 2) := by grind [exp_half, abs_le_sqrt, Real.le_sqrt]

instance [HasLogBound D u (A * B) l] : HasLogBound D u ↑(A * B) l := by simpa

instance [HasLogBound D u (A + B) l] : HasLogBound D u ↑(A + B) l := by simpa

instance [HasLogBound D u (A ^ B) l] : HasLogBound D u ↑(A ^ B) l := by simpa

instance [D.HasLogUpper (|F| + 1) c] : HasLogBound D u ⌈F⌉₊ (ite u c l) := by grind

variable [D.HasLogUpper F l]

lemma hasLogUpper_of_abs_le : |G| ≤ F → D.HasLogUpper G l := by grind

lemma hasLogUpper_of_le_of_nonneg (e : G ≤ F) (h : 0 ≤ G := by positivity) :
  D.HasLogUpper G l := by grind

instance : D.HasLogUpper |F| l := by grind

instance [D.HasLogUpper G l'] : D.HasLogUpper (F - G) (max l l' + 1) :=
  hasLogUpper_of_abs_le (abs_sub ..)

instance (priority := low) [D.HasLogLower F l'] :
  D.HasLogUpper F.log (max (99 + D.logB.log) (max l (-l') - 99 *
  D.logB) + 1) := hasLogUpper_of_abs_le (F := 99 * D.logB + exp _) (by grind [exp_le_exp])

variable (D) [D.HasLogUpper A l] [D.HasLogLower G l'] [D.HasLogLower B l']
  (e : l < l' := by
    clear_aux_decl
    clear * - D
    (repeat clear ‹_›)
    first
    | linarith only [(c_ge (P := P)).1, D.scale.1, D.scale.2.1,
        D.scale.2.2.1, D.scale.2.2.2.1, D.scale.2.2.2.2]
    | grind (splits := 99) [D.scale])

lemma hasLogUpper_of_le : B ≤ A → D.HasLogUpper B l := by grind [cast_le]

lemma hasLogLower_of_le : G ≤ F → D.HasLogLower F l' := by grind

include D e

protected lemma lt_of_hasLogBound : F < G := by
  have hF : |F| ≤ exp l := (inferInstance : D.HasLogUpper F l).out
  have hG : exp l' ≤ G := (inferInstance : D.HasLogLower G l').out
  exact (le_abs_self F).trans_lt ((hF.trans_lt (Real.exp_lt_exp.mpr e)).trans_le hG)

/-- If |F| ≤ exp l, exp l' ≤ G and l < l', then F ≤ G. The exponents are found by instance search,
and l < l' is by default proved from the scale conditions of the data. -/
protected lemma le_of_hasLogBound : F ≤ G := (D.lt_of_hasLogBound e).le

lemma nat_lt_of_hasLogBound : A < B := cast_lt.1 (D.lt_of_hasLogBound e)

lemma nat_le_of_hasLogBound : A ≤ B := (D.nat_lt_of_hasLogBound e).le

end

instance : HasLogBound D u π (ite u 4 0) := by grind [two_le_pi, pi_le_four]

instance : HasLogBound D u D.m (D.logX / 2 + ite u 2 0) := .of_mem_Icc _ _ D.m_mem

instance : HasLogBound D u D.r (5 * D.logX + ite u 3 0) := .of_mem_Icc _ _ D.r_mem

instance : D.HasLogUpper P.c D.logB.log := by
  have hc : 0 ≤ P.c := by linarith only [(c_ge (P := P)).1]
  have hb := (scales_pos D).2.2
  constructor
  change |P.c| ≤ exp D.logB.log
  rw [abs_of_nonneg hc, Real.exp_log hb]
  linarith only [hc, D.scale.1, Real.log_le_self hb.le]

lemma le_m : 10000 ≤ D.m := by
  have hx : (10 ^ 6 : ℝ) ≤ D.logX := by
    linarith only [(c_ge (P := P)).1, D.scale.1, D.scale.2.1]
  have h : (10000 : ℝ) ≤ (D.m : ℝ) := calc
    (10000 : ℝ) ≤ D.logX / 2 + 1 := by linarith only [hx]
    _ ≤ exp (D.logX / 2) := Real.add_one_le_exp _
    _ ≤ (D.m : ℝ) := D.m_mem.1
  exact_mod_cast h

@[grind! .] lemma r_add : D.r + 1 = D.k + D.m := by
  have hx : (1 : ℝ) ≤ D.logX := by
    linarith only [(c_ge (P := P)).1, D.scale.1, D.scale.2.1]
  have htwo : (2 : ℝ) ≤ exp (5 * D.logX - D.logX / 2) :=
    (by linarith only [hx] : (2 : ℝ) ≤ (5 * D.logX - D.logX / 2) + 1).trans
      (Real.add_one_le_exp _)
  have hm : (D.m : ℝ) ≤ (D.r : ℝ) := calc
    (D.m : ℝ) ≤ 2 * exp (D.logX / 2) := D.m_mem.2
    _ ≤ exp (5 * D.logX - D.logX / 2) * exp (D.logX / 2) :=
      mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
    _ = exp (5 * D.logX) := by rw [← Real.exp_add, sub_add_cancel]
    _ ≤ (D.r : ℝ) := D.r_mem.1
  have hm' : D.m ≤ D.r := by exact_mod_cast hm
  exact (Nat.sub_add_cancel (hm'.trans (Nat.le_succ _))).symm

lemma k_le_r : D.k ≤ D.r := by grind [le_m]

private lemma twoHundred_mul_m_le_r (D : Data P) : 200 * D.m ≤ D.r := by
  have hx : (10 ^ 6 : ℝ) ≤ D.logX := by
    linarith only [(c_ge (P := P)).1, D.scale.1, D.scale.2.1]
  have he : (400 : ℝ) ≤ exp (5 * D.logX - D.logX / 2) := by
    linarith only [hx, Real.add_one_le_exp (5 * D.logX - D.logX / 2)]
  have hm : (200 : ℝ) * (D.m : ℝ) ≤ (D.r : ℝ) := calc
    (200 : ℝ) * (D.m : ℝ) ≤ 400 * exp (D.logX / 2) := by linarith only [D.m_mem.2]
    _ ≤ exp (5 * D.logX - D.logX / 2) * exp (D.logX / 2) :=
      mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = exp (5 * D.logX) := by rw [← Real.exp_add, sub_add_cancel]
    _ ≤ (D.r : ℝ) := D.r_mem.1
  exact_mod_cast hm

instance : HasLogBound D u D.k (5 * D.logX + ite u 3 (-2)) := by
  have hr_eq : (D.r : ℝ) + 1 = (D.k : ℝ) + (D.m : ℝ) := by exact_mod_cast D.r_add
  have hm_r : (200 : ℝ) * (D.m : ℝ) ≤ (D.r : ℝ) := by
    exact_mod_cast (twoHundred_mul_m_le_r D)
  have hm₀ : 0 ≤ (D.m : ℝ) := Nat.cast_nonneg _
  have hk_low : (D.r : ℝ) / 2 ≤ (D.k : ℝ) := by linarith only [hr_eq, hm_r, hm₀]
  have hk_high : (D.k : ℝ) ≤ (D.r : ℝ) := by exact_mod_cast D.k_le_r
  constructor
  cases u
  · change exp (5 * D.logX + (-2)) ≤ (D.k : ℝ)
    have he : (2 : ℝ) ≤ exp 2 := by linarith only [Real.add_one_le_exp (2 : ℝ)]
    have hhalf : exp (-2 : ℝ) ≤ (2 : ℝ)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by norm_num) he
    calc
      exp (5 * D.logX + (-2)) = exp (5 * D.logX) * exp (-2) := Real.exp_add _ _
      _ ≤ exp (5 * D.logX) * (2 : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left hhalf (Real.exp_pos _).le
      _ ≤ (D.r : ℝ) / 2 := by nlinarith only [D.r_mem.1]
      _ ≤ (D.k : ℝ) := hk_low
  · change |(D.k : ℝ)| ≤ exp (5 * D.logX + 3)
    rw [abs_of_nonneg (Nat.cast_nonneg _), Real.exp_add]
    have he : (3 : ℝ) ≤ exp 3 := by linarith only [Real.add_one_le_exp (3 : ℝ)]
    exact hk_high.trans (D.r_mem.2.trans (by
      rw [mul_comm (3 : ℝ)]
      exact mul_le_mul_of_nonneg_left he (Real.exp_pos _).le))

instance : HasLogBound D u D.t (5 * D.logX + ite u 8 0) := t.eq_1 D ▸ .of_mem_Icc

instance [HasLogBound D u (D.m ^ 22) l] :
  HasLogBound D u (ofNat(2) ^ D.s) l := by cases D.m_pow; simp_all [pow_mul]

private lemma towerDeg_bounds (D : Data P) :
    exp (11 * D.logX) ≤ (towerDeg D.s : ℝ) ∧
    (towerDeg D.s : ℝ) ≤ exp (11 * D.logX + D.logB.log / 5) := by
  have hx : (1 : ℝ) ≤ D.logX := by
    linarith only [(c_ge (P := P)).1, D.scale.1, D.scale.2.1]
  have hs₁ : (D.s : ℝ) + 1 ≤ D.logX₁ := by
    linarith only [D.s_le, hx, D.scale.2.2.1]
  have h₃ : (3 : ℝ) ^ Nat.log 3 D.s ≤ (D.s : ℝ) + 1 := by
    exact_mod_cast (Nat.pow_log_le_add_one 3 D.s)
  have hfactor : (3 : ℝ) ^ (Nat.log 3 D.s + 5) ≤ 243 * D.logX₁ := by
    rw [pow_add]
    norm_num
    linarith only [h₃, hs₁]
  have hpow : (2 : ℝ) ^ D.s = (D.m : ℝ) ^ 22 := by
    exact_mod_cast (show (2 : ℕ) ^ D.s = D.m ^ 22 by
      cases D.m_pow
      simp_all [pow_mul])
  have hexp : exp (D.logX / 2) ^ (22 : ℕ) = exp (11 * D.logX) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hml : exp (11 * D.logX) ≤ (D.m : ℝ) ^ 22 :=
    hexp ▸ pow_le_pow_left₀ (Real.exp_pos _).le D.m_mem.1 22
  have hmu : (D.m : ℝ) ^ 22 ≤ (2 : ℝ) ^ 22 * exp (11 * D.logX) := by
    have H := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) D.m) D.m_mem.2 22
    simpa only [mul_pow, hexp] using H
  have hX₁ : D.logX₁ ≤ exp (D.logB.log / 6) :=
    (Real.exp_log (scales_pos D).2.1).symm.le.trans (Real.exp_le_exp.mpr (by
      linarith only [D.scale.2.2.2.2]))
  have hC : (243 : ℝ) * (2 : ℝ) ^ 22 ≤ exp (D.logB.log / 30) := by
    have H := Real.add_one_le_exp (D.logB.log / 30)
    linarith only [H, (c_ge (P := P)).1, D.scale.1]
  have hF₁ : 1 ≤ (3 : ℝ) ^ (Nat.log 3 D.s + 5) := one_le_pow₀ (by norm_num)
  simp only [towerDeg, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hpow]
  constructor
  · exact hml.trans (calc
      (D.m : ℝ) ^ 22 = 1 * (D.m : ℝ) ^ 22 := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hF₁ (by positivity))
  · calc
      (3 : ℝ) ^ (Nat.log 3 D.s + 5) * (D.m : ℝ) ^ 22 ≤
          (243 * D.logX₁) * ((2 : ℝ) ^ 22 * exp (11 * D.logX)) :=
        mul_le_mul hfactor hmu (pow_nonneg (Nat.cast_nonneg (α := ℝ) D.m) _)
           (mul_nonneg (by norm_num : (0 : ℝ) ≤ 243) (scales_pos D).2.1.le)
      _ = ((243 * (2 : ℝ) ^ 22) * D.logX₁) * exp (11 * D.logX) := by ring
      _ ≤ (exp (D.logB.log / 30) * exp (D.logB.log / 6)) * exp (11 * D.logX) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hC hX₁ (scales_pos D).2.1.le
          (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = exp (11 * D.logX + D.logB.log / 5) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring

instance : HasLogBound D u (towerDeg D.s) (11 * D.logX + ite u (D.logB.log / 5) 0) := by
  constructor
  cases u
  · simpa using (towerDeg_bounds D).1
  · change |(towerDeg D.s : ℝ)| ≤ exp (11 * D.logX + D.logB.log / 5)
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (towerDeg D.s))]
    exact (towerDeg_bounds D).2

/-- `x¹¹ ≤ f ≤ e^c x¹¹ (log b)^{1/5}`. -/
instance hasLogBound_f : HasLogBound D u D.f (11 * D.logX + ite u (D.logB.log / 5 + P.c) 0) :=
  f.eq_1 D ▸ P.card_infinitePlace_E _ ▸ .of_mem_Icc

instance {S : Finset D.Φ} [D.HasLogUpper D.f l] : D.HasLogUpper #S l :=
  D.hasLogUpper_of_le (card_le_univ _)

private lemma rankAfterLifts_bounds (D : Data P) :
    exp (5.5 * D.logX) ≤ (D.n D.m : ℝ) ∧
    (D.n D.m : ℝ) ≤ exp (5.5 * D.logX + 12) := by
  let A := exp (5 * D.logX)
  let B := exp (D.logX / 2)
  have hA : 1 ≤ A := Real.one_le_exp (by linarith only [(scales_pos D).1])
  have hB : 1 ≤ B := Real.one_le_exp (by linarith only [(scales_pos D).1])
  have hB₀ : 0 ≤ B := (Real.exp_pos _).le
  have hA₀ : 0 ≤ A := (Real.exp_pos _).le
  have hr := D.r_mem
  have hm := D.m_mem
  have hkr : (D.k : ℝ) ≤ (D.r : ℝ) := by exact_mod_cast D.k_le_r
  have hr₀ : 0 ≤ (D.r : ℝ) := Nat.cast_nonneg _
  have hm₀ : 0 ≤ (D.m : ℝ) := Nat.cast_nonneg _
  have hk₀ : 0 ≤ (D.k : ℝ) := Nat.cast_nonneg _
  have hn : (D.n D.m : ℝ) = (D.k : ℝ) + (D.m : ℝ) * (5 * (D.r : ℝ) + 1) := by
    push_cast [n, t] <;> rfl
  have hAB : A * B = exp (5.5 * D.logX) := by
    dsimp [A, B]
    rw [← Real.exp_add]
    congr 1
    ring
  have hlo : A * B ≤ (D.n D.m : ℝ) := calc
    A * B ≤ (D.r : ℝ) * (D.m : ℝ) := mul_le_mul hr.1 hm.1 hB₀ hr₀
    _ ≤ (D.n D.m : ℝ) := by
      rw [hn]
      nlinarith only [mul_nonneg hr₀ hm₀, hm₀, hk₀]
  have hcoord : 5 * (D.r : ℝ) + 1 ≤ 16 * A := by linarith only [hr.2, hA]
  have hmul : (D.m : ℝ) * (5 * (D.r : ℝ) + 1) ≤ (2 * B) * (16 * A) :=
    mul_le_mul hm.2 hcoord (by positivity) (by positivity)
  have hK : (D.k : ℝ) ≤ (3 * A) * B :=
    hkr.trans (hr.2.trans (by
      simpa only [mul_one] using (mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 3 * A))))
  have hup : (D.n D.m : ℝ) ≤ 35 * (A * B) := by
    rw [hn]
    nlinarith only [hK, hmul]
  have h6 : (7 : ℝ) ≤ exp 6 := by linarith only [Real.add_one_le_exp (6 : ℝ)]
  have h12 : (35 : ℝ) ≤ exp 12 := by
    have H := mul_le_mul h6 h6 (by norm_num : (0 : ℝ) ≤ 7) (Real.exp_pos _).le
    rw [← Real.exp_add, (by norm_num : (6 : ℝ) + 6 = 12)] at H
    linarith only [H]
  rw [hAB] at hlo hup
  exact ⟨hlo, hup.trans (by
    rw [Real.exp_add, mul_comm (exp (5.5 * D.logX))]
    exact mul_le_mul_of_nonneg_right h12 (Real.exp_pos _).le)⟩

instance : HasLogBound D u (D.n D.m) (5.5 * D.logX + ite u 12 0) := by
  constructor
  cases u
  · simpa using (rankAfterLifts_bounds D).1
  · change |(D.n D.m : ℝ)| ≤ exp (5.5 * D.logX + 12)
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (D.n D.m))]
    exact (rankAfterLifts_bounds D).2

instance (i) : HasLogBound D u (D.g i) (ite u 11 10 * D.logB) := .of_mem_Icc _ _ (g_mem ..)

instance : HasLogBound D u D.gProd (ite u 22 20 * D.logB) := gProd.eq_1 D ▸ .of_mem_Icc

/-- If the real number F satisfies exp(l) ≤ F for some real l, so that F > 0, then the rounded
value N₁⌈F/N₁⌉ (`Data.roundUp`) lies in the closed interval [F, F + N₁]. -/
private lemma roundUp_mem_Icc_of_pos (D : Data P) {F : ℝ} (hF : 0 < F) :
    ↑(D.roundUp F) ∈ Icc F (F + D.N₁) := by
  let M := (D.N₁ : ℝ)
  have hm : 0 < M := by
    change 0 < ((P.N₀ * towerDeg D.s : ℕ) : ℝ)
    exact_mod_cast (Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne P.N₀))
      (Nat.pos_of_ne_zero (NeZero.ne (towerDeg D.s))))
  have hcancel : M * (F / M) = F := by rw [mul_comm, div_mul_cancel₀ _ hm.ne']
  have hlo := mul_le_mul_of_nonneg_left (Nat.le_ceil (F / M)) hm.le
  have hhi := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (div_nonneg hF.le hm.le)).le hm.le
  rw [hcancel] at hlo
  rw [mul_add, hcancel, mul_one] at hhi
  change F ≤ (D.roundUp F : ℝ) ∧ (D.roundUp F : ℝ) ≤ F + M
  rw [roundUp, Nat.cast_mul]
  exact ⟨hlo, hhi⟩

lemma roundUp_mem_Icc [D.HasLogLower F l] : ↑(D.roundUp F) ∈ Icc F (F + D.N₁) :=
  roundUp_mem_Icc_of_pos D (HasLogBound.pos D)

instance : HasLogBound D u D.h₂ (40 * D.logX + ite u 25 0) := h₂.eq_1 D ▸ .of_mem_Icc

instance : HasLogBound D u D.h (40 * D.logX + ite u 27 0) := h.eq_1 D ▸ .of_mem_Icc

private lemma N₁_exp_bound (D : Data P) :
    (D.N₁ : ℝ) ≤ exp (D.logB - D.logX₁) := by
  have hN₀ : (P.N₀ : ℝ) ≤ exp D.logB.log := by
    rw [Real.exp_log (scales_pos D).2.2]
    linarith only [(c_ge (P := P)).1, (c_ge (P := P)).2.1, D.scale.1, D.scale.2.1,
      D.scale.2.2.1, D.scale.2.2.2.1]
  calc
    (D.N₁ : ℝ) = (P.N₀ : ℝ) * (towerDeg D.s : ℝ) := Nat.cast_mul _ _
    _ ≤ exp D.logB.log * exp (11 * D.logX + D.logB.log / 5) :=
      mul_le_mul hN₀ (towerDeg_bounds D).2 (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ ≤ exp (D.logB - D.logX₁) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [(scales_pos D).1, (scales_pos D).2.1, D.scale.2.1,
        D.scale.2.2.1, D.scale.2.2.2.1]

private lemma roundUp_exp_bounds (D : Data P) {F L U : ℝ}
    (hlo : exp L ≤ F) (hhi : F ≤ exp U) (hN : (D.N₁ : ℝ) ≤ exp U) :
    exp L ≤ (D.roundUp F : ℝ) ∧ (D.roundUp F : ℝ) ≤ exp (U + 1) := by
  have hi := roundUp_mem_Icc_of_pos D ((Real.exp_pos L).trans_le hlo)
  refine ⟨hlo.trans hi.1, hi.2.trans ?_⟩
  rw [Real.exp_add]
  calc
    F + (D.N₁ : ℝ) ≤ exp U + exp U := add_le_add hhi hN
    _ = exp U * 2 := by ring
    _ ≤ exp U * exp 1 := mul_le_mul_of_nonneg_left (le_of_lt Real.exp_one_gt_two) (Real.exp_pos _).le

private lemma a_exp_bounds (D : Data P) :
    exp (D.logB + D.logX) ≤ (D.a : ℝ) ∧ (D.a : ℝ) ≤ exp (D.logB + D.logX + 1) := by
  have hN : (D.N₁ : ℝ) ≤ exp (D.logB + D.logX) :=
    (N₁_exp_bound D).trans (Real.exp_le_exp.mpr (by
      linarith only [(scales_pos D).1, (scales_pos D).2.1]))
  change exp (D.logB + D.logX) ≤ (D.roundUp (exp D.logX * exp D.logB) : ℝ) ∧
    (D.roundUp (exp D.logX * exp D.logB) : ℝ) ≤ exp (D.logB + D.logX + 1)
  rw [mul_comm (exp D.logX), ← Real.exp_add]
  exact roundUp_exp_bounds D le_rfl le_rfl hN

private lemma exp_div_bounds {A L U x : ℝ} (h : exp L ≤ A ∧ A ≤ exp U) :
    exp (L - x) ≤ A / exp x ∧ A / exp x ≤ exp (U - x) := by
  constructor
  · apply (le_div_iff₀ (Real.exp_pos x)).2
    rw [← Real.exp_add, sub_add_cancel]
    exact h.1
  · apply (div_le_iff₀ (Real.exp_pos x)).2
    rw [← Real.exp_add, sub_add_cancel]
    exact h.2

private lemma b₁_exp_bounds (D : Data P) :
    exp D.logB ≤ (D.b₁ : ℝ) ∧ (D.b₁ : ℝ) ≤ exp (D.logB + 2) := by
  have qa : exp D.logB ≤ (D.a : ℝ) / exp D.logX ∧
      (D.a : ℝ) / exp D.logX ≤ exp (D.logB + 1) := by
    have h := exp_div_bounds (x := D.logX) (a_exp_bounds D)
    rwa [show D.logB + D.logX - D.logX = D.logB by ring,
      show D.logB + D.logX + 1 - D.logX = D.logB + 1 by ring] at h
  have hN : (D.N₁ : ℝ) ≤ exp (D.logB + 1) :=
    (N₁_exp_bound D).trans (Real.exp_le_exp.mpr (by linarith only [(scales_pos D).2.1]))
  have h := roundUp_exp_bounds D qa.1 qa.2 hN
  rw [show D.logB + 1 + 1 = D.logB + 2 by ring] at h
  exact h

private lemma b₂_exp_bounds (D : Data P) :
    exp (D.logB - D.logX₁ + D.logX) ≤ (D.b₂ : ℝ) ∧
      (D.b₂ : ℝ) ≤ exp (D.logB - D.logX₁ + D.logX + 2) := by
  have qa : exp (D.logB - D.logX₁ + D.logX) ≤ (D.a : ℝ) / exp D.logX₁ ∧
      (D.a : ℝ) / exp D.logX₁ ≤ exp (D.logB - D.logX₁ + D.logX + 1) := by
    have h := exp_div_bounds (x := D.logX₁) (a_exp_bounds D)
    rwa [show D.logB + D.logX - D.logX₁ = D.logB - D.logX₁ + D.logX by ring,
      show D.logB + D.logX + 1 - D.logX₁ = D.logB - D.logX₁ + D.logX + 1 by ring] at h
  have hN : (D.N₁ : ℝ) ≤ exp (D.logB - D.logX₁ + D.logX + 1) :=
    (N₁_exp_bound D).trans (Real.exp_le_exp.mpr (by linarith only [(scales_pos D).1]))
  have h := roundUp_exp_bounds D qa.1 qa.2 hN
  rw [show D.logB - D.logX₁ + D.logX + 1 + 1 = D.logB - D.logX₁ + D.logX + 2 by ring] at h
  exact h

instance : HasLogBound D u D.a (D.logB + D.logX + ite u 1 0) := by
  constructor
  cases u
  · simpa using (a_exp_bounds D).1
  · change |(D.a : ℝ)| ≤ exp (D.logB + D.logX + 1)
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) D.a)]
    exact (a_exp_bounds D).2

instance : HasLogBound D u D.b₁ (D.logB + ite u 2 (-2)) := by
  constructor
  cases u
  · change exp (D.logB + (-2)) ≤ (D.b₁ : ℝ)
    exact (Real.exp_le_exp.mpr (by linarith)).trans (b₁_exp_bounds D).1
  · change |(D.b₁ : ℝ)| ≤ exp (D.logB + 2)
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) D.b₁)]
    exact (b₁_exp_bounds D).2

instance : HasLogBound D u D.b₂ (D.logB - D.logX₁ + D.logX + ite u 2 0) := by
  constructor
  cases u
  · simpa using (b₂_exp_bounds D).1
  · change |(D.b₂ : ℝ)| ≤ exp (D.logB - D.logX₁ + D.logX + 2)
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) D.b₂)]
    exact (b₂_exp_bounds D).2

instance {κ S} {v : κ → ℝ} [D.HasLogUpper #S l] [g : ∀ y, D.HasLogUpper (v y) l'] :
  D.HasLogUpper (∑ y ∈ S, v y) (l + l') :=
  hasLogUpper_of_abs_le (by simpa using norm_sum_le_of_le S (f := v) fun y _ ↦ (g y).1)

instance [D.HasLogUpper (|log F| + |log G|) l] : D.HasLogUpper (F * G).log l := by grind

instance [D.HasLogUpper (A * log F) l] : D.HasLogUpper (F ^ A).log l := by simpa

instance [D.HasLogUpper (A * .log A) l] : D.HasLogUpper (log A !) l :=
  hasLogUpper_of_le_of_nonneg (by grw [factorial_le_pow, cast_pow])

lemma hundred_mul_m_le_k : 100 * D.m ≤ D.k := by
  have h := twoHundred_mul_m_le_r D
  have e := D.r_add
  omega

@[simp] lemma k_pos : 0 < D.k := by
  have h := D.hundred_mul_m_le_k
  have hm := D.le_m
  omega

lemma n_mono : Monotone D.n := mul_left_mono.const_add _

lemma k_even : Even D.k := by grind

attribute [grind] t h w

lemma t_odd : Odd D.t := by grind

lemma r_add_six_le_t : D.r + 6 ≤ D.t := by grind [D.r_pow]

/-- The number k + t + 1 is at most the half-gap h₂ = r⁸. -/
lemma k_add_t_add_one_le_h₂ : D.k + D.t + 1 ≤ D.h₂ := by
  have hm := D.le_m
  have hr := twoHundred_mul_m_le_r D
  have h₇ : 7 ≤ D.r := by omega
  have hr₀ : 0 < D.r := by omega
  have hk := D.k_le_r
  have h₁ : D.k + D.t + 1 ≤ 7 * D.r := by rw [t]; omega
  have h₂ : 7 * D.r ≤ D.r ^ 2 := by
    simpa only [pow_two] using (Nat.mul_le_mul_right D.r h₇)
  exact h₁.trans (h₂.trans (Nat.pow_le_pow_right hr₀ (show 2 ≤ 8 by decide)))

attribute [grind! .] k_add_t_add_one_le_h₂ k_pos hundred_mul_m_le_k k_even t_odd k_le_r
  r_add_six_le_t

-- Adapted from grh-compact for this module tree. See THIRD_PARTY.md and third_party/grh-compact/NOTICE.
