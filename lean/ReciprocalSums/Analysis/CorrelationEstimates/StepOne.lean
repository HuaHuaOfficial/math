import ReciprocalSums.Analysis.CorrelationEstimates.ReducedVertical
import ReciprocalSums.AnalyticNumberTheory.ModelMinor
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Problem337 OAI.Problem337.Vaughan
open Conjectures.Goldbach.AnalyticLargeSieve_aux
open ReciprocalSums.FourierEstimates ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer ReciprocalSums.Analysis.BilinearSums ReciprocalSums.Analysis.ShortIntervals Finset Filter ReciprocalSums.CramerModel ReciprocalSums.MeanValues.Lattice
open scoped Classical BigOperators ArithmeticFunction
noncomputable section
namespace ReciprocalSums.Analysis.CorrelationEstimates
set_option autoImplicit false
set_option maxHeartbeats 2800000
attribute [local instance] NativeCyclicModel.lie NativeCyclicModel.algebra
  NativeCyclicModel.topology NativeCyclicModel.topologicalAdd
  NativeCyclicModel.continuousSMul NativeCyclicModel.hausdorff

/-! ### Phase identities and Lipschitz bound -/

theorem character_eq_Ex (x : ℝ) :
    CircleFourier.character (x : CircleFourier.Circle) = Ex x := by
  unfold CircleFourier.character Ex
  rw [AddCircle.toCircle, Function.Periodic.lift_coe, Circle.coe_exp]
  congr 1
  push_cast
  ring

theorem vaughan_phase_eq_Ex (x : ℝ) :
    VaughanBilinear.phase x = Ex x := by
  rw [VaughanBilinear.phase, Real.fourierChar_apply, Ex]

theorem norm_Ex (x : ℝ) : ‖Ex x‖ = 1 := by
  rw [← character_eq_Ex]
  exact CircleFourier.norm_character _

theorem Ex_add (x y : ℝ) : Ex (x + y) = Ex x * Ex y := by
  rw [← character_eq_Ex, ← character_eq_Ex, ← character_eq_Ex, AddCircle.coe_add,
    CircleFourier.character_add]

theorem Ex_int_add (x : ℝ) (k : ℤ) : Ex (x + (k : ℝ)) = Ex x := by
  rw [Ex_add]
  have h1 : Ex (k : ℝ) = 1 := by
    unfold Ex
    have : (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) =
        (k : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [this]
    exact Complex.exp_int_mul_two_pi_mul_I k
  rw [h1, mul_one]

theorem norm_Ex_sub_le (x y : ℝ) : ‖Ex x - Ex y‖ ≤ 2 * Real.pi * |x - y| := by
  have hmul : Ex x - Ex y = Ex y * (Ex (x - y) - 1) := by
    rw [mul_sub, mul_one, ← Ex_add, add_sub_cancel]
  rw [hmul, norm_mul, norm_Ex, one_mul]
  have heq : Ex (x - y) = Complex.exp (Complex.I * (2 * Real.pi * (x - y) : ℝ)) := by
    unfold Ex
    congr 1
    push_cast
    ring
  rw [heq, Complex.norm_exp_I_mul_ofReal_sub_one]
  change |2 * Real.sin ((2 * Real.pi * (x - y)) / 2)| ≤ 2 * Real.pi * |x - y|
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    2 * |Real.sin ((2 * Real.pi * (x - y)) / 2)|
      ≤ 2 * |(2 * Real.pi * (x - y)) / 2| :=
        mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = 2 * Real.pi * |x - y| := by
        rw [show (2 * Real.pi * (x - y)) / 2 = Real.pi * (x - y) by ring,
          abs_mul, abs_of_pos Real.pi_pos]
        ring

/-! ### Asymptotic scale helpers -/

theorem loss_small_frac (r A C k : ℕ) (hk : 0 < k) :
    ∀ᶠ H : ℕ in atTop, loss r A C H ≤ width H / (k : ℝ) := by
  let K : ℝ := 1 + 9 * ((2 ^ (r + 1) : ℕ) : ℝ) + ((A + 2 ^ (r + 1) : ℕ) : ℝ)
  have hK : 0 < K := by unfold K; positivity
  have ht : Tendsto (fun H : ℕ => Real.log (H : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have aux := (isLittleO_log_rpow_rpow_atTop (C : ℝ) (show (0 : ℝ) < 1 / 10 by norm_num)).bound
    (show 0 < 1 / ((k : ℝ) * K ^ C) by positivity)
  filter_upwards [ht.eventually aux, ht.eventually (eventually_ge_atTop 2),
    (Real.tendsto_log_atTop.comp ht).eventually
      (eventually_ge_atTop (2 + Real.log (expense r) + (C : ℝ)))] with H hs hl hb
  have hl' := show 2 ≤ Real.log H from hl
  have hx : 0 < Real.log H := by linarith
  have hy : 0 ≤ Real.log (Real.log H) := Real.log_nonneg (by linarith)
  change 2 + Real.log (expense r) + (C : ℝ) ≤ Real.log (Real.log H) at hb
  have he : 0 < expense r := lt_of_lt_of_le zero_lt_one (expense_one r)
  have htop : budgetP r A H + (C : ℝ) ≤ K * Real.log (Real.log H) := by
    unfold budgetP price K
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul he.ne' (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have hbase : 0 ≤ budgetP r A H + (C : ℝ) :=
    add_nonneg (le_trans (by norm_num) (ReciprocalSums.CyclicTransfer.price_bound r _ H hl').1) (Nat.cast_nonneg _)
  have hs' : Real.log (Real.log H) ^ C ≤ 1 / ((k : ℝ) * K ^ C) * width H := by
    simpa only [width, Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hy C),
      abs_of_nonneg (Real.rpow_nonneg hx.le (1 / 10))] using hs
  unfold ReciprocalSums.Analysis.InverseTheorem.loss
  refine (pow_le_pow_left₀ hbase htop C).trans ?_
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left hs' (pow_nonneg hK.le C)).trans_eq
  field_simp

theorem exp_width_div_dominates (k a : ℕ) (hk : 0 < k) (C : ℝ) (_hC : 0 ≤ C) :
    ∀ᶠ H : ℕ in atTop, C * (Real.log H) ^ a ≤ Real.exp (width H / (k : ℝ)) := by
  filter_upwards [dominates (a * k) (C ^ k), log_eventually 1] with H hd hl
  have hlog : 0 ≤ Real.log H := by linarith
  have hpow : (C * (Real.log H) ^ a) ^ k ≤ (Real.exp (width H / (k : ℝ))) ^ k := by
    rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul]
    have hmul : (k : ℝ) * (width H / (k : ℝ)) = width H :=
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne')
    rw [hmul]
    exact hd
  exact le_of_pow_le_pow_left₀ hk.ne' (Real.exp_nonneg _) hpow

/-! ### Step 0 (constant tests) -/

theorem const_not_osc {H : ℕ} {L : ℝ} {g : ZMod (6 * H + 1) → ℂ}
    (hR : 1 ≤ Real.sqrt (R H)) (hc : ∃ c : ℂ, ‖c‖ ≤ 1 ∧ ∀ x, g x = c)
    (ho : Oscillates H L g) : False := by
  obtain ⟨c, hcn, hge⟩ := hc
  have hlt := no_single ho Nat.zero_lt_one (by simpa using hR)
    (fun _ : ZMod 1 => star c) (fun _ => by simpa using hcn)
  have hzero : (∑ n ∈ Ioc 0 H, ‖against g n - star c‖) = 0 := by
    refine sum_eq_zero fun n _ => ?_
    simp [against, hge]
  rw [hzero] at hlt
  have hnn : 0 ≤ (H : ℝ) * Real.exp (-L) := by positivity
  linarith

/-! ### Step 1 (abelian torus -> single linear phase) -/

theorem stepOne_linear_phase {H : ℕ} {p : ℝ} {g : ZMod (6 * H + 1) → ℂ}
    (h1 : NonzeroTop 1 (6 * H + 1) p g) :
    ∃ (c : ℂ) (t : ℝ), ‖c‖ ≤ 1 ∧ t ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ n ∈ Ioc 0 H, against g n = c * Ex ((n : ℝ) * t) := by
  obtain ⟨M, _, η, _, _, hv, _, _⟩ := h1
  let α0 : ℝ := realifyFunctional η (VectorPolynomial.coefficients M.test.orbit.log 0)
  let α1 : ℝ := realifyFunctional η
    (VectorPolynomial.coefficients M.test.orbit.log (Finsupp.single () 1))
  let c0 : ℂ := M.test.observable (QuotientGroup.mk (1 : M.model.RealGroup)) *
    CircleFourier.character (α0 : CircleFourier.Circle)
  have hc0 : ‖c0‖ ≤ 1 := by
    dsimp [c0]
    rw [norm_mul, CircleFourier.norm_character, mul_one]
    exact (M.test.norm_le _).trans M.norm
  let t : ℝ := Int.fract (-α1)
  refine ⟨star c0, t, by simpa using hc0, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
  intro n hn
  have hlt : n < 6 * H + 1 := by have := (mem_Ioc.mp hn).2; omega
  have heval : g (n : ZMod (6 * H + 1)) = M.test.eval (fun _ => (n : ℤ)) := by
    rw [M.eval (n : ZMod (6 * H + 1))]
    exact M.test.evalCyclic_natCast (6 * H + 1) (fun _ => n) (fun _ => hlt)
  have haff := M.model.stepOne_niltest_eval_affine M.test η hv (fun _ => (n : ℤ))
  simp only [Fintype.sum_unique, Int.cast_natCast] at haff
  rw [against, heval, haff]
  change star (M.test.observable (QuotientGroup.mk 1) *
    CircleFourier.character ((α0 + (n : ℝ) * α1 : ℝ) : CircleFourier.Circle)) =
    star c0 * Ex ((n : ℝ) * t)
  rw [AddCircle.coe_add, CircleFourier.character_add, ← mul_assoc, star_mul, mul_comm (star _)]
  congr 1
  rw [← CircleFourier.character_neg, ← AddCircle.coe_neg, character_eq_Ex]
  have hsplit : -((n : ℝ) * α1) = (n : ℝ) * t + (((n : ℤ) * ⌊-α1⌋ : ℤ) : ℝ) := by
    change -((n : ℝ) * α1) = (n : ℝ) * Int.fract (-α1) + (((n : ℤ) * ⌊-α1⌋ : ℤ) : ℝ)
    rw [Int.fract, Int.cast_mul, Int.cast_natCast]
    ring
  rw [hsplit, Ex_int_add]

/-! ### Major arcs killed by `Oscillates` -/

private theorem partition_unique {H J n : ℕ} (hH : 0 < H) (hJ : 0 < J) (hn : n ∈ Ioc 0 H) :
    ∃! j : Fin J, n ∈ Ioc (j.val * H / J) ((j.val + 1) * H / J) := by
  obtain ⟨hn0, hnH⟩ := mem_Ioc.mp hn
  have hprod_pos : 0 < n * J := Nat.mul_pos hn0 hJ
  have hm_lt : n * J - 1 < H * J := by
    have : n * J ≤ H * J := Nat.mul_le_mul_right J hnH
    omega
  have hj_lt : (n * J - 1) / H < J := by
    rw [Nat.div_lt_iff_lt_mul hH, Nat.mul_comm J H]
    exact hm_lt
  refine ⟨⟨(n * J - 1) / H, hj_lt⟩, ?_, ?_⟩
  · dsimp only
    rw [mem_Ioc, Nat.div_lt_iff_lt_mul hJ, Nat.le_div_iff_mul_le hJ]
    have h1 : (n * J - 1) / H * H ≤ n * J - 1 := Nat.div_mul_le_self _ _
    have h2 : n * J - 1 < ((n * J - 1) / H + 1) * H := by
      have := Nat.lt_div_mul_add (a := n * J - 1) hH
      linarith
    omega
  · intro j hj
    rw [mem_Ioc, Nat.div_lt_iff_lt_mul hJ, Nat.le_div_iff_mul_le hJ] at hj
    ext
    dsimp only
    have h1 : j.val * H ≤ n * J - 1 := by omega
    have h2 : n * J - 1 < (j.val + 1) * H := by omega
    have hge : j.val ≤ (n * J - 1) / H := (Nat.le_div_iff_mul_le hH).mpr h1
    have hlt' : (n * J - 1) / H < j.val + 1 := (Nat.div_lt_iff_lt_mul hH).mpr h2
    omega

private theorem partition_step_le {H J j : ℕ} (hJ : 0 < J) :
    (j + 1) * H / J - j * H / J ≤ H / J + 1 := by
  have h1 := Nat.div_add_mod (j * H) J
  have h2 := Nat.div_add_mod H J
  have hm1 := Nat.mod_lt (j * H) hJ
  have hm2 := Nat.mod_lt H hJ
  have hsum : (j + 1) * H = j * H + H := by ring
  have hlt : (j + 1) * H < (j * H / J + H / J + 2) * J := by
    rw [hsum]
    nlinarith
  have hdiv : (j + 1) * H / J < j * H / J + H / J + 2 :=
    (Nat.div_lt_iff_lt_mul hJ).mpr hlt
  exact Nat.sub_le_of_le_add (by omega)

theorem major_linear_not_osc (r A C : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (g : ZMod (6 * H + 1) → ℂ) (c : ℂ) (t : ℝ),
      ‖c‖ ≤ 1 →
      (∀ n ∈ Ioc 0 H, against g n = c * Ex ((n : ℝ) * t)) →
      t ∈ plainArcs ⌊Real.exp (width H / 6)⌋₊ H →
      ¬ Oscillates H (loss r A C H) g := by
  filter_upwards [loss_small_frac r A C 24 (by decide),
    exp_width_div_dominates 12 0 (by decide) (20 * Real.pi + 10) (by positivity),
    exp_width_div_dominates 3 0 (by decide) 4 (by norm_num),
    R_eight, eventually_ge_atTop 1] with H hloss hbig12 hbig3 hR8 hH1
  simp only [pow_zero, mul_one] at hbig12 hbig3
  intro g c t hc hge hmaj ho
  let P : ℕ := ⌊Real.exp (width H / 6)⌋₊
  let J : ℕ := ⌊Real.exp (width H / 3)⌋₊
  have hJ_pos : 0 < J := by
    apply Nat.lt_of_lt_of_le (by norm_num : 0 < 4)
    exact Nat.le_floor hbig3
  have hJ_ge : Real.exp (width H / 3) / 2 ≤ (J : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.exp (width H / 3))
    change Real.exp (width H / 3) < (J : ℝ) + 1 at hlt
    linarith
  have hJ_le : (J : ℝ) ≤ Real.exp (width H / 3) := Nat.floor_le (Real.exp_nonneg _)
  have hP_le : (P : ℝ) ≤ Real.exp (width H / 6) := Nat.floor_le (Real.exp_nonneg _)
  obtain ⟨q, a, hq1, hqP, _, _, hdist⟩ := hmaj
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH1
  let piece : Fin J → Piece H := fun j =>
    { a := j.val * H / J
      b := (j.val + 1) * H / J
      ab := Nat.div_le_div_right (Nat.mul_le_mul_right H (Nat.le_succ _))
      hi := (Nat.div_le_div_right (Nat.mul_le_mul_right H j.isLt)).trans_eq
        (Nat.mul_div_cancel_left H hJ_pos)
      q := q
      pos := hq1
      tag := fun x =>
        c * Ex (((j.val * H / J : ℕ) : ℝ) * (t - (a : ℝ) / q)) *
          Ex (((x.val : ℝ) * (a : ℝ)) / q)
      bound := fun x => by
        rw [norm_mul, norm_mul, norm_Ex, norm_Ex, mul_one, mul_one]
        exact hc }
  have hqsum : (∑ j : Fin J, ((piece j).q : ℝ)) ≤ Real.sqrt (R H) := by
    simp only [piece, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hq_le : (q : ℝ) ≤ Real.exp (width H / 6) :=
      (Nat.cast_le.mpr hqP).trans hP_le
    calc
      (J : ℝ) * (q : ℝ) ≤ Real.exp (width H / 3) * Real.exp (width H / 6) :=
        mul_le_mul hJ_le hq_le (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (width H / 2) := by rw [← Real.exp_add]; congr 1; ring
      _ = Real.sqrt (R H) := by
          unfold R
          rw [← Real.exp_half]
  have hper : ∀ n ∈ Ioc 0 H, ‖against g n - approxSum piece n‖ ≤ Real.exp (-loss r A C H) := by
    intro n hn
    obtain ⟨j, hj, hj_uniq⟩ := partition_unique hH1 hJ_pos hn
    have happrox : approxSum piece n = (piece j).tag (n : ZMod q) := by
      unfold approxSum
      rw [Finset.sum_eq_single j]
      · simp [Piece.eval, piece, hj]
      · intro k _ hk
        have hnot : n ∉ Ioc (k.val * H / J) ((k.val + 1) * H / J) := fun hmem =>
          hk (hj_uniq k hmem)
        simp [Piece.eval, piece, hnot]
      · intro hmem; exact (hmem (mem_univ j)).elim
    rw [hge n hn, happrox]
    have hmod : Ex ((((n : ZMod q).val : ℝ) * (a : ℝ)) / q) = Ex ((n : ℝ) * ((a : ℝ) / q)) := by
      let _ : NeZero q := ⟨Nat.one_le_iff_ne_zero.mp hq1⟩
      let kq : ℕ := n / q
      have hv : ((n : ZMod q).val : ℕ) = n % q := ZMod.val_natCast (n := q) n
      have hdiv : q * kq + n % q = n := Nat.div_add_mod n q
      have hcast : ((n % q : ℕ) : ℝ) = (n : ℝ) - (q : ℝ) * (kq : ℝ) := by
        have : (q : ℝ) * (kq : ℝ) + ((n % q : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hdiv
        linarith
      have heq : ((((n : ZMod q).val : ℝ) * (a : ℝ)) / q) =
          (n : ℝ) * ((a : ℝ) / q) + (((-((a : ℤ) * (kq : ℤ)) : ℤ)) : ℝ) := by
        rw [hv, hcast]
        push_cast
        field_simp [hq_pos.ne']
        ring
      rw [heq, Ex_int_add]
    dsimp only [piece]
    rw [hmod, mul_assoc, ← Ex_add, ← mul_sub, norm_mul]
    have hsplit : (n : ℝ) * t = (n : ℝ) * (t - (a : ℝ) / q) + (n : ℝ) * ((a : ℝ) / q) := by ring
    rw [hsplit]
    have hstep := norm_Ex_sub_le ((n : ℝ) * (t - (a : ℝ) / q) + (n : ℝ) * ((a : ℝ) / q))
      (((j.val * H / J : ℕ) : ℝ) * (t - (a : ℝ) / q) + (n : ℝ) * ((a : ℝ) / q))
    have hsub_eq : ((n : ℝ) * (t - (a : ℝ) / q) + (n : ℝ) * ((a : ℝ) / q)) -
        (((j.val * H / J : ℕ) : ℝ) * (t - (a : ℝ) / q) + (n : ℝ) * ((a : ℝ) / q)) =
        (((n - j.val * H / J : ℕ) : ℝ)) * (t - (a : ℝ) / q) := by
      have hle : j.val * H / J ≤ n := (mem_Ioc.mp hj).1.le
      rw [Nat.cast_sub hle]
      ring
    rw [hsub_eq, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at hstep
    have hdiff_nat : n - j.val * H / J ≤ H / J + 1 :=
      (Nat.sub_le_sub_right (mem_Ioc.mp hj).2 _).trans (partition_step_le hJ_pos)
    have hdiff : ((n - j.val * H / J : ℕ) : ℝ) ≤ (H : ℝ) / (J : ℝ) + 1 := by
      have h1 : ((n - j.val * H / J : ℕ) : ℝ) ≤ ((H / J : ℕ) : ℝ) + 1 := by exact_mod_cast hdiff_nat
      have h2 : ((H / J : ℕ) : ℝ) ≤ (H : ℝ) / (J : ℝ) := Nat.cast_div_le
      linarith
    have hdist' : |t - (a : ℝ) / q| ≤ (P : ℝ) / (H : ℝ) := by
      refine hdist.trans ?_
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) hH_pos
      have : (1 : ℝ) ≤ q := by exact_mod_cast hq1
      nlinarith
    have hw_nn : 0 ≤ width H := by unfold width; positivity
    have hPH : (P : ℝ) / (H : ℝ) ≤ Real.exp (-(width H / 6)) := by
      have hR1 : 1 ≤ R H := Real.one_le_exp hw_nn
      have hPR : (P : ℝ) ≤ R H := hP_le.trans (Real.exp_le_exp.mpr (by linarith))
      have hR2 : (R H) ^ 2 ≤ (H : ℝ) :=
        (pow_le_pow_right₀ hR1 (by decide : 2 ≤ 8)).trans hR8
      rw [div_le_iff₀ hH_pos]
      calc
        (P : ℝ) ≤ R H := hPR
        _ = Real.exp (-(width H / 6)) * Real.exp (width H / 6) * R H := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        _ ≤ Real.exp (-(width H / 6)) * R H * R H := by
            gcongr
            exact Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (-(width H / 6)) * (R H) ^ 2 := by ring
        _ ≤ Real.exp (-(width H / 6)) * (H : ℝ) := by gcongr
    have hPJ : (P : ℝ) / (J : ℝ) ≤ 2 * Real.exp (-(width H / 6)) := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hJ_pos)]
      calc
        (P : ℝ) ≤ Real.exp (width H / 6) := hP_le
        _ = 2 * Real.exp (-(width H / 6)) * (Real.exp (width H / 3) / 2) := by
            ring_nf
            rw [← Real.exp_add]
            congr 1; ring
        _ ≤ 2 * Real.exp (-(width H / 6)) * (J : ℝ) := by gcongr
    have hbound : 2 * Real.pi * (((n - j.val * H / J : ℕ) : ℝ) * |t - (a : ℝ) / q|) ≤
        Real.exp (-loss r A C H) := by
      have hprod : ((n - j.val * H / J : ℕ) : ℝ) * |t - (a : ℝ) / q| ≤
          ((H : ℝ) / (J : ℝ) + 1) * ((P : ℝ) / (H : ℝ)) :=
        mul_le_mul hdiff hdist' (abs_nonneg _) (by positivity)
      have hsimp : ((H : ℝ) / (J : ℝ) + 1) * ((P : ℝ) / (H : ℝ)) =
          (P : ℝ) / (J : ℝ) + (P : ℝ) / (H : ℝ) := by field_simp [hH_pos.ne']
      have hcomb : 2 * Real.pi * (((n - j.val * H / J : ℕ) : ℝ) * |t - (a : ℝ) / q|) ≤
          6 * Real.pi * Real.exp (-(width H / 6)) := by
        calc
          _ ≤ 2 * Real.pi * ((P : ℝ) / (J : ℝ) + (P : ℝ) / (H : ℝ)) := by
              rw [← hsimp]; gcongr
          _ ≤ 2 * Real.pi * (2 * Real.exp (-(width H / 6)) + Real.exp (-(width H / 6))) := by
              gcongr
          _ = 6 * Real.pi * Real.exp (-(width H / 6)) := by ring
      have hexp_cmp : 6 * Real.pi * Real.exp (-(width H / 6)) ≤ Real.exp (-(width H / 24)) := by
        have h6pi : 6 * Real.pi ≤ Real.exp (width H / 12) := by linarith [Real.pi_pos]
        calc
          6 * Real.pi * Real.exp (-(width H / 6))
            ≤ Real.exp (width H / 12) * Real.exp (-(width H / 6)) := by gcongr
          _ = Real.exp (-(width H / 12)) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-(width H / 24)) := Real.exp_le_exp.mpr (by linarith)
      exact hcomb.trans (hexp_cmp.trans (Real.exp_le_exp.mpr (by linarith)))
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (hstep.trans hbound)
  have hsum : (∑ n ∈ Ioc 0 H, ‖against g n - approxSum piece n‖) ≤
      (H : ℝ) * Real.exp (-loss r A C H) := by
    calc
      _ ≤ ∑ _n ∈ Ioc 0 H, Real.exp (-loss r A C H) := sum_le_sum hper
      _ = (H : ℝ) * Real.exp (-loss r A C H) := by
          rw [sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
  exact not_lt_of_ge hsum (ho J piece hqsum)

/-! ### Minor arcs killed by Vaughan + Cramér minor bound -/

theorem minor_linear_bound (r A C : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (g : ZMod (6 * H + 1) → ℂ) (c : ℂ) (t : ℝ),
      ‖c‖ ≤ 1 →
      t ∈ Set.Icc (0 : ℝ) 1 →
      (∀ n ∈ Ioc 0 H, against g n = c * Ex ((n : ℝ) * t)) →
      t ∉ plainArcs ⌊Real.exp (width H / 6)⌋₊ H →
      ‖pair H (against g)‖ < cost r A C H / 2 := by
  filter_upwards [loss_small_frac r A C 24 (by decide),
    exp_width_div_dominates 24 0 (by decide) (200000 : ℝ) (by norm_num),
    exp_width_div_dominates 6 0 (by decide) 8 (by norm_num),
    big_u, level_le_H, weight_poly, R_eight, log_eventually 2,
    eventually_vonMangoldt_sum_log_bound] with H hloss hbig24 hbig6 hu hlev hwt hR8 hlog hvaugh
  simp only [pow_zero, mul_one] at hbig24 hbig6
  intro g c t hc ht hge hmin
  let P : ℕ := ⌊Real.exp (width H / 6)⌋₊
  have hH1 : 1 ≤ H := hu.1
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH1
  have hw_nn : 0 ≤ width H := by unfold width; positivity
  have hR1 : 1 ≤ R H := Real.one_le_exp hw_nn
  have hP_ge8 : 8 ≤ P := Nat.le_floor hbig6
  have hP_pos : 0 < P := by omega
  have hP_le : (P : ℝ) ≤ Real.exp (width H / 6) := Nat.floor_le (Real.exp_nonneg _)
  have hP_ge : Real.exp (width H / 6) / 2 ≤ (P : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.exp (width H / 6))
    change Real.exp (width H / 6) < (P : ℝ) + 1 at hlt
    linarith
  have hPR : (P : ℝ) ≤ R H := hP_le.trans (Real.exp_le_exp.mpr (by linarith))
  have hR2H : (R H) ^ 2 ≤ (H : ℝ) :=
    (pow_le_pow_right₀ hR1 (by decide : 2 ≤ 8)).trans hR8
  have h4P_le_H : 4 * P ≤ H := by
    have h1 : (4 : ℝ) * (P : ℝ) ≤ (P : ℝ) * (P : ℝ) := by
      have : (4 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (show 4 ≤ P by omega)
      nlinarith
    have h2 : (P : ℝ) * (P : ℝ) ≤ (R H) ^ 2 := by rw [sq]; exact mul_le_mul hPR hPR (by positivity) (by positivity)
    exact_mod_cast h1.trans (h2.trans hR2H)
  -- Pull out constant `c`
  let w : ℕ → ℂ := fun n => Ex ((n : ℝ) * t)
  have hw1 : ∀ n ∈ Ioc 0 H, ‖w n‖ ≤ 1 := fun n _ => (norm_Ex _).le
  have hpair_eq : pair H (against g) = c * pair H w := by
    unfold pair
    rw [Finset.mul_sum]
    refine sum_congr rfl fun n hn => ?_
    rw [hge n hn, mul_assoc]
  rw [hpair_eq, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) hc).trans_lt ?_
  -- Split `pair H w` into von Mangoldt sum, modelSum, and prime-power error
  have hmang := ReciprocalSums.Analysis.BilinearSums.mangoldt_error hH1 w hw1
  have htri : ‖pair H w‖ ≤ ‖weightedSum (Ioc 0 H) w Λ‖ + ‖model H w‖ + 2 * Real.sqrt H * Real.log H := by
    have h1 : ‖pair H w‖ ≤ ‖weightedSum (Ioc 0 H) w Λ - model H w‖ + 2 * Real.sqrt H * Real.log H := by
      have := norm_sub_le (weightedSum (Ioc 0 H) w Λ - model H w) (weightedSum (Ioc 0 H) w Λ - model H w - pair H w)
      rw [sub_sub_cancel] at this
      linarith
    have h2 : ‖weightedSum (Ioc 0 H) w Λ - model H w‖ ≤ ‖weightedSum (Ioc 0 H) w Λ‖ + ‖model H w‖ :=
      norm_sub_le _ _
    linarith
  -- Bound 1: Cramér model sum via ReciprocalSums.FourierEstimates.raw_minor
  have hQ_pos : 0 < upper H := one_upper H
  have hQ_le_z : upper H ≤ z H := upper_mono hH1 (by omega)
  have hmodel_eq : ReciprocalSums.Analysis.BilinearSums.model H w = modelSum H (upper H) t := rfl
  have hmod_raw := ReciprocalSums.FourierEstimates.raw_minor hH1 hu.2 hlev hQ_pos hQ_le_z hP_pos ht hmin
  rw [← hmodel_eq] at hmod_raw
  have hallow : allowance H ≤ 4 * (H : ℝ) * Real.exp (-(width H / 12)) := by
    unfold allowance
    rw [div_eq_mul_inv, ← Real.exp_neg]
    have hu_ge : width H / 12 ≤ u H :=
      (by linarith : width H / 12 ≤ width H).trans (width_mono hH1 (by omega))
    have hexp := Real.exp_le_exp.mpr (neg_le_neg hu_ge)
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have hwt_bound : ReciprocalSums.MeanEstimates.weight (upper H) ≤ (Real.log H) ^ 8 := hwt (upper H) hQ_pos hQ_le_z
  have hlog2 : 2 ≤ Real.log H := hlog
  have hmodel_bound : ‖model H w‖ ≤
      12 * (H : ℝ) * (Real.log H) ^ 9 * Real.exp (-(width H / 12)) := by
    have h1 : 1 + Real.log H ≤ 2 * Real.log H := by linarith
    have h2 : (H : ℝ) / (P : ℝ) ≤ 2 * (H : ℝ) * Real.exp (-(width H / 6)) := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hP_pos)]
      calc
        (H : ℝ) = (H : ℝ) * (Real.exp (-(width H / 6)) * Real.exp (width H / 6)) := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ = 2 * (H : ℝ) * Real.exp (-(width H / 6)) * (Real.exp (width H / 6) / 2) := by ring
        _ ≤ 2 * (H : ℝ) * Real.exp (-(width H / 6)) * (P : ℝ) := by gcongr
    have hexp6 : Real.exp (-(width H / 6)) ≤ Real.exp (-(width H / 12)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hlog9 : 1 ≤ (Real.log H) ^ 9 := one_le_pow₀ (by linarith)
    have hterm2 : ReciprocalSums.MeanEstimates.weight (upper H) * (((H : ℝ) / (P : ℝ)) * (1 + Real.log H)) ≤
        4 * (H : ℝ) * (Real.log H) ^ 9 * Real.exp (-(width H / 12)) := by
      calc
        _ ≤ (Real.log H) ^ 8 * ((2 * (H : ℝ) * Real.exp (-(width H / 12))) * (2 * Real.log H)) := by
          gcongr
          exact h2.trans (by gcongr)
        _ = 4 * (H : ℝ) * (Real.log H) ^ 9 * Real.exp (-(width H / 12)) := by
          rw [pow_succ]; ring
    have hterm1 : 2 * allowance H ≤ 8 * (H : ℝ) * (Real.log H) ^ 9 * Real.exp (-(width H / 12)) := by
      calc
        2 * allowance H ≤ 2 * (4 * (H : ℝ) * Real.exp (-(width H / 12))) := by gcongr
        _ = 8 * (H : ℝ) * 1 * Real.exp (-(width H / 12)) := by ring
        _ ≤ 8 * (H : ℝ) * (Real.log H) ^ 9 * Real.exp (-(width H / 12)) := by gcongr
    linarith
  -- Bound 2: von Mangoldt exponential sum via Dirichlet approx + Vaughan
  let D : ℕ := H / (2 * P) + 1
  have hD_pos : 0 < D := Nat.succ_pos _
  obtain ⟨q, a, hq1, hq2D, haq, hcop, hdist⟩ := ReciprocalSums.FourierEstimates.approx hD_pos t ht
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
  have hHP_le_2D : (H : ℝ) / (P : ℝ) ≤ (2 * D : ℝ) := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hP_pos)]
    have hmod := Nat.div_add_mod H (2 * P)
    have hlt := Nat.mod_lt H (show 0 < 2 * P by omega)
    have hnat : H ≤ 2 * D * P := by
      dsimp only [D]
      nlinarith
    exact_mod_cast hnat
  have hP_lt_q : P < q := by
    by_contra hle
    push Not at hle
    apply hmin
    refine ⟨q, a, hq1, hle, haq, hcop, hdist.trans ?_⟩
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : (H : ℝ) ≤ (2 * (D : ℝ)) * (P : ℝ) := (div_le_iff₀ (Nat.cast_pos.mpr hP_pos)).mp hHP_le_2D
    nlinarith
  have h2D_le_2HP : (2 * D : ℝ) ≤ 2 * (H : ℝ) / (P : ℝ) := by
    have hdiv : ((H / (2 * P) : ℕ) : ℝ) ≤ (H : ℝ) / (2 * (P : ℝ)) := by
      simpa [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_div_le (m := H) (n := 2 * P) (α := ℝ))
    have h2_le : (2 : ℝ) ≤ (H : ℝ) / (P : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hP_pos)]
      have : 2 * P ≤ H := by omega
      exact_mod_cast this
    have hcast : (2 * D : ℝ) = 2 * ((H / (2 * P) : ℕ) : ℝ) + 2 := by
      dsimp only [D]; push_cast; ring
    rw [hcast]
    have h2 : 2 * ((H : ℝ) / (2 * (P : ℝ))) = (H : ℝ) / (P : ℝ) := by field_simp
    have h3 : 2 * (H : ℝ) / (P : ℝ) = 2 * ((H : ℝ) / (P : ℝ)) := by ring
    linarith
  have hq2D_r : (q : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast hq2D
  have hq_le_H : q ≤ H := by
    have h1 : (q : ℝ) ≤ 2 * (H : ℝ) / (P : ℝ) := hq2D_r.trans h2D_le_2HP
    have h2 : 2 * (H : ℝ) / (P : ℝ) ≤ (H : ℝ) := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hP_pos)]
      have : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (show 2 ≤ P by omega)
      nlinarith
    exact_mod_cast h1.trans h2
  have hdist_sq : |t - ((a : ℤ) : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
    simpa only [Int.cast_natCast] using hdist.trans (by
      rw [sq]
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left hq2D_r hq_pos.le))
  have hv_raw := hvaugh t (a : ℤ) q hq1 (Nat.isCoprime_iff_coprime.mpr hcop) hdist_sq hq_le_H
  have hw_eq_v : weightedSum (Ioc 0 H) w Λ =
      weightedSum (Ioc 0 H) (fun k => VaughanBilinear.phase (t * k)) Λ := by
    unfold OAI.Problem337.Vaughan.weightedSum
    refine sum_congr rfl fun k _ => ?_
    dsimp only [w]
    rw [vaughan_phase_eq_Ex, mul_comm t (k : ℝ)]
  rw [← hw_eq_v] at hv_raw
  have hsqrtP : Real.exp (width H / 12) / 2 ≤ Real.sqrt (P : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, ← Real.exp_nat_mul]
    have hmul : (2 : ℝ) * (width H / 12) = width H / 6 := by ring
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, hmul]
    nlinarith [Real.exp_pos (width H / 6)]
  have htermA : (H : ℝ) / Real.sqrt (q : ℝ) ≤ 2 * (H : ℝ) * Real.exp (-(width H / 12)) := by
    have hsq : Real.sqrt (P : ℝ) ≤ Real.sqrt (q : ℝ) :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr hP_lt_q.le)
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hq_pos)]
    calc
      (H : ℝ) = (H : ℝ) * (Real.exp (-(width H / 12)) * Real.exp (width H / 12)) := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ = 2 * (H : ℝ) * Real.exp (-(width H / 12)) * (Real.exp (width H / 12) / 2) := by ring
      _ ≤ 2 * (H : ℝ) * Real.exp (-(width H / 12)) * Real.sqrt (P : ℝ) := by gcongr
      _ ≤ 2 * (H : ℝ) * Real.exp (-(width H / 12)) * Real.sqrt (q : ℝ) := by gcongr
  have htermC : Real.sqrt ((H : ℝ) * (q : ℝ)) ≤ 3 * (H : ℝ) * Real.exp (-(width H / 12)) := by
    have hHq : (H : ℝ) * (q : ℝ) ≤ 2 * (H : ℝ) ^ 2 / (P : ℝ) := by
      have hq' : (q : ℝ) ≤ 2 * (H : ℝ) / (P : ℝ) := hq2D_r.trans h2D_le_2HP
      calc
        (H : ℝ) * (q : ℝ) ≤ (H : ℝ) * (2 * (H : ℝ) / (P : ℝ)) := by gcongr
        _ = 2 * (H : ℝ) ^ 2 / (P : ℝ) := by ring
    apply (Real.sqrt_le_sqrt hHq).trans
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (Nat.cast_pos.mpr hP_pos)]
    calc
      2 * (H : ℝ) ^ 2
        = 2 * (H : ℝ) ^ 2 * (Real.exp (-(width H / 6)) * Real.exp (width H / 6)) := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ = 4 * (H : ℝ) ^ 2 * Real.exp (-(width H / 6)) * (Real.exp (width H / 6) / 2) := by ring
      _ ≤ 4 * (H : ℝ) ^ 2 * Real.exp (-(width H / 6)) * (P : ℝ) := by gcongr
      _ ≤ 9 * (H : ℝ) ^ 2 * Real.exp (-(width H / 6)) * (P : ℝ) := by
          have : 0 ≤ (H : ℝ) ^ 2 * Real.exp (-(width H / 6)) * (P : ℝ) := by positivity
          linarith
      _ = (3 * (H : ℝ) * Real.exp (-(width H / 12))) ^ 2 * (P : ℝ) := by
          rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
          have : (2 : ℕ) * (-(width H / 12)) = -(width H / 6) := by push_cast; ring
          rw [this]; ring
  have htermB : (H : ℝ) ^ (4 / 5 : ℝ) ≤ (H : ℝ) * Real.exp (-(width H / 12)) := by
    have hpow5 : ((H : ℝ) ^ (4 / 5 : ℝ) * Real.exp (width H / 12)) ^ (5 : ℕ) ≤ (H : ℝ) ^ (5 : ℕ) := by
      rw [mul_pow, ← Real.rpow_natCast ((H : ℝ) ^ (4 / 5 : ℝ)) 5,
        ← Real.rpow_mul hH_pos.le, show (4 / 5 : ℝ) * (5 : ℕ) = 4 by norm_num,
        Real.rpow_ofNat]
      have hexp5 : Real.exp (width H / 12) ^ 5 ≤ R H := by
        rw [← Real.exp_nat_mul]
        unfold R
        exact Real.exp_le_exp.mpr (by push_cast; linarith)
      have hRH : R H ≤ (H : ℝ) := (le_self_pow₀ hR1 (by decide : 8 ≠ 0)).trans hR8
      calc
        (H : ℝ) ^ 4 * Real.exp (width H / 12) ^ 5 ≤ (H : ℝ) ^ 4 * (H : ℝ) := by
          gcongr; exact hexp5.trans hRH
        _ = (H : ℝ) ^ 5 := by ring
    have hmul : (H : ℝ) ^ (4 / 5 : ℝ) * Real.exp (width H / 12) ≤ (H : ℝ) :=
      le_of_pow_le_pow_left₀ (by decide : (5 : ℕ) ≠ 0) hH_pos.le hpow5
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact hmul
  have henv : approximationEnvelope H q ≤ 6 * (H : ℝ) * Real.exp (-(width H / 12)) := by
    unfold approximationEnvelope
    linarith
  have hvaugh_bound : ‖weightedSum (Ioc 0 H) w Λ‖ ≤
      97200 * (H : ℝ) * (Real.log H) ^ 9 * Real.exp (-(width H / 12)) := by
    have hlog49 : (Real.log H) ^ 4 ≤ (Real.log H) ^ 9 :=
      pow_le_pow_right₀ (by linarith) (by decide)
    calc
      _ ≤ 16200 * (Real.log H) ^ 4 * (6 * (H : ℝ) * Real.exp (-(width H / 12))) :=
        hv_raw.trans (mul_le_mul_of_nonneg_left henv (by positivity))
      _ = 97200 * (H : ℝ) * (Real.log H) ^ 4 * Real.exp (-(width H / 12)) := by ring
      _ ≤ 97200 * (H : ℝ) * (Real.log H) ^ 9 * Real.exp (-(width H / 12)) := by gcongr
  -- Bound 3: prime-power error `2 * √H * log H`
  have hpp_bound : 2 * Real.sqrt H * Real.log H ≤
      2 * (H : ℝ) * (Real.log H) ^ 9 * Real.exp (-(width H / 12)) := by
    have hsq : Real.sqrt H * Real.exp (width H / 12) ≤ (H : ℝ) := by
      have hexp : Real.exp (width H / 12) ≤ Real.sqrt H := by
        apply Real.le_sqrt_of_sq_le
        have h1 : Real.exp (width H / 12) ^ 2 ≤ R H := by
          rw [← Real.exp_nat_mul]; unfold R; exact Real.exp_le_exp.mpr (by push_cast; linarith)
        exact h1.trans ((le_self_pow₀ hR1 (by decide : 8 ≠ 0)).trans hR8)
      calc
        Real.sqrt H * Real.exp (width H / 12) ≤ Real.sqrt H * Real.sqrt H := by gcongr
        _ = (H : ℝ) := Real.mul_self_sqrt hH_pos.le
    have hsq' : Real.sqrt H ≤ (H : ℝ) * Real.exp (-(width H / 12)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      exact hsq
    have hlog19 : Real.log H ≤ (Real.log H) ^ 9 := le_self_pow₀ (by linarith) (by decide)
    calc
      2 * Real.sqrt H * Real.log H
        ≤ 2 * ((H : ℝ) * Real.exp (-(width H / 12))) * (Real.log H) ^ 9 := by gcongr
      _ = 2 * (H : ℝ) * (Real.log H) ^ 9 * Real.exp (-(width H / 12)) := by ring
  -- Combine all three bounds against `cost r A C H / 2`
  have htotal : ‖pair H w‖ ≤
      100000 * (H : ℝ) * (Real.log H) ^ 9 * Real.exp (-(width H / 12)) := by
    linarith [htri, hmodel_bound, hvaugh_bound, hpp_bound,
      show 0 ≤ (H : ℝ) * (Real.log H) ^ 9 * Real.exp (-(width H / 12)) by positivity]
  have hcost_lo : (3 : ℝ) * (H : ℝ) * (Real.log H) ^ 10 * Real.exp (-(width H / 24)) ≤
      cost r A C H / 2 := by
    unfold cost
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have h6H : (6 : ℝ) * (H : ℝ) ≤ ((6 * H + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hexp_lo : Real.exp (-(width H / 24)) ≤ Real.exp (-loss r A C H) :=
      Real.exp_le_exp.mpr (by linarith)
    calc
      3 * (H : ℝ) * (Real.log H) ^ 10 * Real.exp (-(width H / 24)) * 2
        = 6 * (H : ℝ) * (Real.log H) ^ 10 * Real.exp (-(width H / 24)) := by ring
      _ ≤ ((6 * H + 1 : ℕ) : ℝ) * (Real.log H) ^ 10 * Real.exp (-loss r A C H) := by gcongr
  have hcmp : 100000 * (H : ℝ) * (Real.log H) ^ 9 * Real.exp (-(width H / 12)) <
      3 * (H : ℝ) * (Real.log H) ^ 10 * Real.exp (-(width H / 24)) := by
    have h1 : (100000 : ℝ) < 3 * Real.log H * Real.exp (width H / 24) := by
      have : (200000 : ℝ) ≤ Real.exp (width H / 24) := hbig24
      nlinarith
    have hpos : 0 < (H : ℝ) * (Real.log H) ^ 9 * Real.exp (-(width H / 12)) := by positivity
    calc
      100000 * (H : ℝ) * (Real.log H) ^ 9 * Real.exp (-(width H / 12))
        = 100000 * ((H : ℝ) * (Real.log H) ^ 9 * Real.exp (-(width H / 12))) := by ring
      _ < (3 * Real.log H * Real.exp (width H / 24)) *
            ((H : ℝ) * (Real.log H) ^ 9 * Real.exp (-(width H / 12))) := by gcongr
      _ = 3 * (H : ℝ) * (Real.log H) ^ 10 *
            (Real.exp (width H / 24) * Real.exp (-(width H / 12))) := by
            rw [pow_succ]; ring
      _ = 3 * (H : ℝ) * (Real.log H) ^ 10 * Real.exp (-(width H / 24)) := by
            rw [← Real.exp_add]; congr 2; ring
  linarith

/-! ### Complete discharge of step 0 and step 1 -/

theorem stepOne_discharged (r A C : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ g : ZMod (6 * H + 1) → ℂ,
      Oscillates H (loss r A C H) g →
      NonzeroTop 1 (6 * H + 1) (loss r A C H) g →
      ‖pair H (against g)‖ < cost r A C H / 2 := by
  filter_upwards [major_linear_not_osc r A C, minor_linear_bound r A C] with H hmaj hmin
  intro g ho h1
  obtain ⟨c, t, hc, ht, hge⟩ := stepOne_linear_phase h1
  by_cases ha : t ∈ plainArcs ⌊Real.exp (width H / 6)⌋₊ H
  · exact (hmaj g c t hc hge ha ho).elim
  · exact hmin g c t hc ht hge ha

/-- Remaining high-step (`2 ≤ k ≤ r`) strictly nonzero-top-frequency tests only. -/
def HighStepInput : Prop :=
  ∀ r : ℕ, Need r → ∀ A : ℕ, ∀ᶠ H : ℕ in atTop,
    ∀ g : ZMod (6 * H + 1) → ℂ,
      Oscillates H (loss r A (exponent r (reducedVertical r)) H) g →
      (∃ k : ℕ, 2 ≤ k ∧ k ≤ r ∧
        NonzeroTop k (6 * H + 1) (loss r A (exponent r (reducedVertical r)) H) g) →
      ‖pair H (against g)‖ < cost r A (exponent r (reducedVertical r)) H / 2

theorem full_highStep (ct : G5.CTSk.Corollary13ii) (h : HighStepInput) : ReciprocalSums.IntegerRepresentation.Full := by
  apply ReciprocalSums.Analysis.BilinearSums.full_local ct reducedVertical reducedVertical_inverse reducedVertical_bounded
  apply ReciprocalSums.Analysis.BilinearSums.osc_local
  intro r hr A
  let C := exponent r (reducedVertical r)
  filter_upwards [h r hr A, stepOne_discharged r A C, dominates 0 1] with H hh h1 hR
  simp only [pow_zero, mul_one] at hR
  have hsqrtR : 1 ≤ Real.sqrt (R H) := Real.le_sqrt_of_sq_le (by linarith)
  intro g hg ho
  rcases hg with hc | ⟨k, hk1, hkr, hnt⟩
  · exact (const_not_osc hsqrtR hc ho).elim
  · by_cases hk2 : 2 ≤ k
    · exact hh g ho ⟨k, hk2, hkr, hnt⟩
    · have hk_eq : k = 1 := by omega
      subst hk_eq
      exact h1 g ho hnt

end ReciprocalSums.Analysis.CorrelationEstimates
