import ReciprocalSums.Analysis.CorrelationEstimates.StepOne
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open ReciprocalSums.FourierEstimates ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer ReciprocalSums.Analysis.BilinearSums ReciprocalSums.Analysis.ShortIntervals Finset Filter ReciprocalSums.CramerModel ReciprocalSums.MeanValues.Lattice
open scoped Classical TensorProduct BigOperators
noncomputable section
namespace ReciprocalSums.Analysis.CorrelationEstimates
set_option autoImplicit false
set_option maxHeartbeats 3200000
attribute [local instance] NativeCyclicModel.lie NativeCyclicModel.algebra
  NativeCyclicModel.topology NativeCyclicModel.topologicalAdd
  NativeCyclicModel.continuousSMul NativeCyclicModel.hausdorff

/-! ### Elementary analytic helpers (no `Real.rpow` needed) -/

theorem harmonic_le (N : ℕ) (hN : 1 ≤ N) :
    (∑ d ∈ Ioc 0 N, (1 : ℝ) / (d : ℝ)) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      have hprev := ih hm1
      rw [sum_Ioc_succ_top (Nat.zero_le _)]
      have hpos1 : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr hm1
      have hpos2 : (0 : ℝ) < (m + 2 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
      have hratio : 0 < ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := div_pos hpos2 hpos1
      have hlog := Real.one_sub_inv_le_log_of_pos hratio
      rw [inv_div, Real.log_div hpos2.ne' hpos1.ne'] at hlog
      have hsub : 1 - ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) = 1 / ((m + 2 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      rw [hsub] at hlog
      linarith

theorem scale_bounds_gen (r A C c : ℕ) :
    ∀ᶠ H : ℕ in atTop,
      2 ≤ 2 * loss r A C H + 2 ∧
      loss r A C H ≤ 2 * loss r A C H + 2 ∧
      Real.exp (((2 * loss r A C H + 2) + (c : ℝ)) ^ c) ≤ Real.sqrt (R H) := by
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨D, _, hpoly⟩ := exists_natPolynomial_eval_budget
    ((2 * (X + Polynomial.C C) ^ C + 2 + Polynomial.C c) ^ c)
  filter_upwards [loss_small r A D, log_eventually 2] with H hh hl
  have ht : 0 ≤ budgetP r A H := le_trans (by norm_num) (ReciprocalSums.CyclicTransfer.price_bound r _ H hl).1
  have hw : 0 ≤ ReciprocalSums.Analysis.InverseTheorem.loss r A C H := by unfold ReciprocalSums.Analysis.InverseTheorem.loss; positivity
  refine ⟨by linarith, by linarith, ?_⟩
  have he : ((2 * loss r A C H + 2) + (c : ℝ)) ^ c ≤ loss r A D H := by
    simpa [X, ReciprocalSums.Analysis.InverseTheorem.loss, Polynomial.eval₂_pow] using hpoly (budgetP r A H) ht
  apply Real.le_sqrt_of_sq_le
  rw [sq, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

theorem sqrt_sqrt_ge_R :
    ∀ᶠ H : ℕ in atTop, R H ≤ (H.sqrt.sqrt : ℝ) ∧ 1 ≤ H.sqrt.sqrt := by
  filter_upwards [R_eight, dominates 0 2, eventually_ge_atTop 1] with H hR8 hR2 hH1
  simp only [pow_zero, mul_one] at hR2
  let V := H.sqrt.sqrt
  have hV1 : 1 ≤ V := Nat.le_sqrt.mpr (by simpa using Nat.le_sqrt.mpr (by simpa using hH1))
  have hlt1 : H < (H.sqrt + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt H
  have hlt2 : H.sqrt < (V + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt H.sqrt
  have hH_le : H ≤ (2 * V) ^ 4 := by
    have h1 : H.sqrt + 1 ≤ (V + 1) ^ 2 := hlt2
    have h2 : H ≤ (V + 1) ^ 4 := by
      have : (H.sqrt + 1) ^ 2 ≤ ((V + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
      rw [← pow_mul] at this
      exact hlt1.le.trans (by simpa using this)
    have h3 : V + 1 ≤ 2 * V := by omega
    exact h2.trans (Nat.pow_le_pow_left h3 4)
  have hR4_le : 16 * (R H) ^ 4 ≤ (H : ℝ) := by
    have h16 : (16 : ℝ) ≤ (R H) ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hR2 4
      norm_num at this
      exact this
    calc
      16 * (R H) ^ 4 ≤ (R H) ^ 4 * (R H) ^ 4 := by gcongr
      _ = (R H) ^ 8 := by ring
      _ ≤ (H : ℝ) := hR8
  have hpow4 : (R H) ^ 4 ≤ (V : ℝ) ^ 4 := by
    have hcast : (H : ℝ) ≤ 16 * (V : ℝ) ^ 4 := by
      have : (H : ℝ) ≤ ((2 * V : ℕ) : ℝ) ^ 4 := by exact_mod_cast hH_le
      push_cast at this
      linarith [show ((2 : ℝ) * (V : ℝ)) ^ 4 = 16 * (V : ℝ) ^ 4 by ring]
    linarith
  exact ⟨le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (Nat.cast_nonneg _) hpow4, hV1⟩

theorem depth_le_sqrt : ∀ᶠ H : ℕ in atTop, ReciprocalSums.Analysis.BilinearSums.depth H ≤ H.sqrt := by
  filter_upwards [large_width 10, eventually_ge_atTop 1] with H hu hH1
  have hu10 : 10 ≤ ReciprocalSums.FourierEstimates.u H := hu (2 * H) (by omega)
  have hu0 : 0 ≤ ReciprocalSums.FourierEstimates.u H := by linarith
  have hQ : (upper H : ℝ) ≤ Real.exp (ReciprocalSums.FourierEstimates.u H) :=
    (upper_le H).trans (Real.exp_le_exp.mpr (width_mono hH1 (by omega)))
  have hord : (ReciprocalSums.CramerModel.order (ReciprocalSums.FourierEstimates.u H) : ℝ) ≤ (ReciprocalSums.FourierEstimates.u H) ^ 2 + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hexp_bound : ((ReciprocalSums.Analysis.BilinearSums.depth H : ℕ) : ℝ) ^ 2 ≤ Real.exp (8 * (ReciprocalSums.FourierEstimates.u H) ^ 3) := by
    unfold ReciprocalSums.Analysis.BilinearSums.depth
    rw [Nat.cast_pow, ← pow_mul]
    calc
      (upper H : ℝ) ^ (2 * ReciprocalSums.CramerModel.order (ReciprocalSums.FourierEstimates.u H) * 2)
        ≤ (Real.exp (ReciprocalSums.FourierEstimates.u H)) ^ (2 * ReciprocalSums.CramerModel.order (ReciprocalSums.FourierEstimates.u H) * 2) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hQ _
      _ = Real.exp (((2 * ReciprocalSums.CramerModel.order (ReciprocalSums.FourierEstimates.u H) * 2 : ℕ) : ℝ) * ReciprocalSums.FourierEstimates.u H) :=
          (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (8 * (ReciprocalSums.FourierEstimates.u H) ^ 3) := by
          apply Real.exp_le_exp.mpr
          push_cast
          have h1 : (ReciprocalSums.CramerModel.order (ReciprocalSums.FourierEstimates.u H) : ℝ) ≤ 2 * (ReciprocalSums.FourierEstimates.u H) ^ 2 := by nlinarith
          nlinarith
  have hpoly : 8 * (ReciprocalSums.FourierEstimates.u H) ^ 3 + 1 ≤ (ReciprocalSums.FourierEstimates.u H) ^ 10 := by
    have h7 : (10 : ℝ) ^ 7 ≤ (ReciprocalSums.FourierEstimates.u H) ^ 7 := pow_le_pow_left₀ (by norm_num) hu10 7
    have h3 : (1 : ℝ) ≤ (ReciprocalSums.FourierEstimates.u H) ^ 3 := one_le_pow₀ (by linarith)
    have : (ReciprocalSums.FourierEstimates.u H) ^ 10 = (ReciprocalSums.FourierEstimates.u H) ^ 3 * (ReciprocalSums.FourierEstimates.u H) ^ 7 := by ring
    norm_num at h7
    nlinarith
  have h2H : 2 * ((ReciprocalSums.Analysis.BilinearSums.depth H : ℕ) : ℝ) ^ 2 ≤ ((2 * H : ℕ) : ℝ) := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexact : Real.exp ((ReciprocalSums.FourierEstimates.u H) ^ 10) = ((2 * H : ℕ) : ℝ) := width_exact (by omega)
    calc
      2 * ((ReciprocalSums.Analysis.BilinearSums.depth H : ℕ) : ℝ) ^ 2
        ≤ Real.exp 1 * Real.exp (8 * (ReciprocalSums.FourierEstimates.u H) ^ 3) := by gcongr
      _ = Real.exp (8 * (ReciprocalSums.FourierEstimates.u H) ^ 3 + 1) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((ReciprocalSums.FourierEstimates.u H) ^ 10) := Real.exp_le_exp.mpr hpoly
      _ = ((2 * H : ℕ) : ℝ) := hexact
  have hsq : ReciprocalSums.Analysis.BilinearSums.depth H * ReciprocalSums.Analysis.BilinearSums.depth H ≤ H := by
    have : ((ReciprocalSums.Analysis.BilinearSums.depth H : ℕ) : ℝ) ^ 2 ≤ (H : ℝ) := by push_cast at h2H; linarith
    exact_mod_cast (by simpa [sq] using this : ((ReciprocalSums.Analysis.BilinearSums.depth H : ℕ) : ℝ) * ReciprocalSums.Analysis.BilinearSums.depth H ≤ H)
  exact Nat.le_sqrt.mpr hsq

/-! ### Step-indexed canonical exponents for `k ≥ 2` -/

def stepIexp (k : ℕ) (hk : 2 ≤ k) : ℕ :=
  Nat.find (exists_translated_step_drop.{0, 0} k (by omega))

def stepIIexp (k : ℕ) (hk : 2 ≤ k) : ℕ :=
  Nat.find (correlations_le k hk)

/-! ### Pure exception predicates for Type I and Type II -/

section ExceptionDefs
variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {k d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L k d}

/-- A dilate `a` is Type-I exceptional if some long prefix of length
`h ∈ [(H/a)·e^{-p}, H/a]` triggers a controlled symbol factorization. -/
def TypeIExcept (T : Test D) (ω : Fin d → ℕ)
    (hf : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
    (η : L →ₗ[ℚ] ℚ) (p B : ℝ) (H a : ℕ) : Prop :=
  ∃ h : ℕ, ((H : ℝ) / (a : ℝ)) * Real.exp (-p) ≤ (h : ℝ) ∧ h ≤ H / a ∧ Factors T ω hf η a h B

/-- An off-diagonal pair `(a, b)` (`a ≠ b`) in dyadic shell `j` is Type-II exceptional
if its overlap has length `≥ 2^j·e^{-p}` and triggers a controlled pair factorization. -/
def TypeIIExcept (T : Test D) (η : L →ₗ[ℚ] ℚ) (p B : ℝ) (H U j a b : ℕ) : Prop :=
  a ≠ b ∧ (2 ^ j : ℝ) * Real.exp (-p) ≤ (len H U j a b : ℝ) ∧
    PairFactors T η a b (len H U j a b) p B

theorem boundedCost_le_nat (p B : ℝ) (h : ℕ) (P : Prop) (hp : 0 ≤ p) :
    boundedCost p B h P ≤ (h : ℝ) := by
  unfold boundedCost
  split_ifs
  · exact mul_le_of_le_one_right (Nat.cast_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))
  · exact le_rfl

theorem prefixCost_split (T : Test D) (ω : Fin d → ℕ)
    (hf : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
    (η : L →ₗ[ℚ] ℚ) {p B : ℝ} {H a : ℕ} (hp : 0 ≤ p)
    (hB : Real.exp B ≤ ((H : ℝ) / (a : ℝ)) * Real.exp (-p)) :
    prefixCost T ω hf η p B H a ≤
      ((H : ℝ) / (a : ℝ)) * Real.exp (-p) +
      if TypeIExcept T ω hf η p B H a then (H : ℝ) / (a : ℝ) else 0 := by
  unfold prefixCost
  apply Finset.sup'_le
  intro h hh
  have hle : h ≤ H / a := Nat.lt_succ_iff.mp (mem_range.mp hh)
  have hcast : (h : ℝ) ≤ (H : ℝ) / (a : ℝ) :=
    (Nat.cast_le.mpr hle).trans Nat.cast_div_le
  have h2 : 0 ≤ ((H : ℝ) / (a : ℝ)) * Real.exp (-p) := by positivity
  by_cases hex : TypeIExcept T ω hf η p B H a
  · rw [ite_eq_left hex]
    exact (boundedCost_le_nat p B h _ hp).trans (by linarith)
  · rw [ite_eq_right hex, add_zero]
    by_cases hsh : ((H : ℝ) / (a : ℝ)) * Real.exp (-p) ≤ (h : ℝ)
    · have hnf : ¬ Factors T ω hf η a h B := fun hfac => hex ⟨h, hsh, hle, hfac⟩
      unfold boundedCost
      rw [ite_eq_left ⟨hB.trans hsh, hnf⟩]
      gcongr
    · push Not at hsh
      exact (boundedCost_le_nat p B h _ hp).trans hsh.le

theorem len_le_pow (H U j a b : ℕ) : len H U j a b ≤ 2 ^ j := by
  unfold len left
  have hpow : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have h2 : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
  omega

theorem len_eq_zero_of_le (H U j a b : ℕ) (h : 2 ^ (j + 1) ≤ U + 1) :
    len H U j a b = 0 := by
  unfold len left
  omega

theorem pairCost_zero_of_le (T : Test D) (η : L →ₗ[ℚ] ℚ) (p B : ℝ) {H U V j : ℕ}
    (h : 2 ^ (j + 1) ≤ U + 1) : pairCost T η p B H U V j = 0 := by
  unfold pairCost
  refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
  simp [boundedCost, len_eq_zero_of_le H U j a b h]

theorem pairCost_split (T : Test D) (η : L →ₗ[ℚ] ℚ) {p B : ℝ} {H U V j : ℕ}
    (hp : 0 ≤ p) (hB : Real.exp B ≤ (2 ^ j : ℝ) * Real.exp (-p)) :
    let t := Ioc V (H / 2 ^ j)
    let E := ((t ×ˢ t).filter fun ab => TypeIIExcept T η p B H U j ab.1 ab.2).card
    pairCost T η p B H U V j ≤
      (H : ℝ) + ((H : ℝ) ^ 2 / (2 ^ j : ℝ)) * Real.exp (-p) + (2 ^ j : ℝ) * (E : ℝ) := by
  intro t E
  have hpow_pos : (0 : ℝ) < (2 ^ j : ℝ) := by positivity
  have ht_card : (t.card : ℝ) ≤ (H : ℝ) / (2 ^ j : ℝ) := by
    have h1 : t.card ≤ H / 2 ^ j := by
      dsimp [t]; rw [Nat.card_Ioc]; exact Nat.sub_le (H / 2 ^ j) V
    exact (Nat.cast_le.mpr h1).trans (by simpa [Nat.cast_pow] using (Nat.cast_div_le (m := H) (n := 2 ^ j) (α := ℝ)))
  have hterm : ∀ a ∈ t, ∀ b ∈ t,
      boundedCost p B (len H U j a b) (PairFactors T η a b (len H U j a b) p B) ≤
        (if a = b then (2 ^ j : ℝ) else 0) +
        (2 ^ j : ℝ) * Real.exp (-p) +
        (if TypeIIExcept T η p B H U j a b then (2 ^ j : ℝ) else 0) := by
    intro a _ b _
    have hl : (len H U j a b : ℝ) ≤ (2 ^ j : ℝ) := by exact_mod_cast len_le_pow H U j a b
    have hnn2 : 0 ≤ (2 ^ j : ℝ) * Real.exp (-p) := by positivity
    by_cases hab : a = b
    · rw [ite_eq_left hab]
      have hnn3 : 0 ≤ (if TypeIIExcept T η p B H U j a b then (2 ^ j : ℝ) else 0) := by
        split_ifs <;> positivity
      exact (boundedCost_le_nat p B _ _ hp).trans (by linarith)
    · rw [ite_eq_right hab, zero_add]
      by_cases hex : TypeIIExcept T η p B H U j a b
      · rw [ite_eq_left hex]
        exact (boundedCost_le_nat p B _ _ hp).trans (by linarith)
      · rw [ite_eq_right hex, add_zero]
        by_cases hsh : (2 ^ j : ℝ) * Real.exp (-p) ≤ (len H U j a b : ℝ)
        · have hnf : ¬ PairFactors T η a b (len H U j a b) p B := fun hf => hex ⟨hab, hsh, hf⟩
          unfold boundedCost
          rw [ite_eq_left ⟨hB.trans hsh, hnf⟩]
          gcongr
        · push Not at hsh
          exact (boundedCost_le_nat p B _ _ hp).trans hsh.le
  unfold pairCost
  change ∑ a ∈ t, ∑ b ∈ t, _ ≤ _
  have hsum := sum_le_sum fun a ha => sum_le_sum fun b hb => hterm a ha b hb
  simp only [sum_add_distrib] at hsum
  have hdiag : (∑ a ∈ t, ∑ b ∈ t, if a = b then (2 ^ j : ℝ) else 0) ≤ (H : ℝ) := by
    have heq : (∑ a ∈ t, ∑ b ∈ t, if a = b then (2 ^ j : ℝ) else 0) = (t.card : ℝ) * (2 ^ j : ℝ) := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun a ha => ?_
      rw [Finset.sum_ite_eq t a (fun _ => (2 ^ j : ℝ)), ite_eq_left ha]
    rw [heq]
    calc
      (t.card : ℝ) * (2 ^ j : ℝ) ≤ ((H : ℝ) / (2 ^ j : ℝ)) * (2 ^ j : ℝ) := by gcongr
      _ = (H : ℝ) := div_mul_cancel₀ _ hpow_pos.ne'
  have hconst (c : ℝ) : (∑ _a ∈ t, ∑ _b ∈ t, c) = (t.card : ℝ) ^ 2 * c := by
    simp [nsmul_eq_mul, sq, mul_assoc]
  have hlong : (∑ _a ∈ t, ∑ _b ∈ t, (2 ^ j : ℝ) * Real.exp (-p)) ≤
      ((H : ℝ) ^ 2 / (2 ^ j : ℝ)) * Real.exp (-p) := by
    rw [hconst]
    calc
      (t.card : ℝ) ^ 2 * ((2 ^ j : ℝ) * Real.exp (-p))
        ≤ ((H : ℝ) / (2 ^ j : ℝ)) ^ 2 * ((2 ^ j : ℝ) * Real.exp (-p)) := by gcongr
      _ = ((H : ℝ) ^ 2 / (2 ^ j : ℝ)) * Real.exp (-p) := by field_simp [hpow_pos.ne']
  have hexc : (∑ a ∈ t, ∑ b ∈ t, if TypeIIExcept T η p B H U j a b then (2 ^ j : ℝ) else 0) =
      (2 ^ j : ℝ) * (E : ℝ) := by
    rw [← sum_product', ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  linarith

/-- Explicit dense-factorization dichotomy at scale `H` with `V = H.sqrt.sqrt` and `p = 2L + 2`. -/
def DenseFactorization (T : Test D) (ω : Fin d → ℕ)
    (hf : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
    (η : L →ₗ[ℚ] ℚ) (Lval : ℝ) (cI cII H : ℕ) : Prop :=
  let p := 2 * Lval + 2
  let V := H.sqrt.sqrt
  (Real.exp (-Lval) <
      ∑ a ∈ (Ioc 0 H.sqrt).filter (TypeIExcept T ω hf η p ((p + cI) ^ cI) H), (1 : ℝ) / (a : ℝ)) ∨
  (∃ j ∈ range (Nat.log 2 H + 1),
      V + 1 < 2 ^ (j + 1) ∧ V < H / 2 ^ j ∧
      ((H : ℝ) / (2 ^ j : ℝ)) ^ 2 * Real.exp (-2 * Lval) <
        ((((Ioc V (H / 2 ^ j)) ×ˢ (Ioc V (H / 2 ^ j))).filter
          fun ab => TypeIIExcept T η p ((p + cII) ^ cII) H V j ab.1 ab.2).card : ℝ))

end ExceptionDefs

/-! ### If `DenseFactorization` fails, `pair H (against g)` is automatically small -/

theorem sparse_saving (r : ℕ) (hr : Need r) (A : ℕ) :
    let C := exponent r (reducedVertical r)
    ∀ᶠ H : ℕ in atTop, ∀ (k : ℕ) (hk2 : 2 ≤ k) (_hkr : k ≤ r)
      {L : Type} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {D : RationalFilteredNilmanifold L k d}
      (T : Test D) (ω : Fin d → ℕ)
      (hf : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
      (η : L →ₗ[ℚ] ℚ),
      T.ComplexityLE (loss r A C H) → T.normBound ≤ 1 →
      (∀ i, rationalLogHeight (η (D.basis i)) ≤ loss r A C H) → Vert T η →
      ¬ DenseFactorization T ω hf η (loss r A C H) (stepIexp k hk2) (stepIIexp k hk2) H →
      ‖pair H (seq T)‖ < cost r A C H / 2 := by
  intro C
  have hfin : ∀ᶠ H : ℕ in atTop, ∀ k ∈ Icc 2 r, ∀ hk2 : 2 ≤ k,
      (2 ≤ 2 * loss r A C H + 2 ∧
       loss r A C H ≤ 2 * loss r A C H + 2 ∧
       Real.exp (((2 * loss r A C H + 2) + (stepIexp k hk2 : ℝ)) ^ stepIexp k hk2) ≤ Real.sqrt (R H)) ∧
      (Real.exp (((2 * loss r A C H + 2) + (stepIIexp k hk2 : ℝ)) ^ stepIIexp k hk2) ≤ Real.sqrt (R H)) := by
    rw [Filter.eventually_all_finset]
    intro k hk
    by_cases hk2 : 2 ≤ k
    · filter_upwards [scale_bounds_gen r A C (stepIexp k hk2),
        scale_bounds_gen r A C (stepIIexp k hk2)] with H h1 h2
      exact fun _ => ⟨h1, h2.2.2⟩
    · exact Eventually.of_forall fun _ h => (hk2 h).elim
  filter_upwards [hfin, charge, charge_plain, room r A C, dominates 0 2,
    sqrt_sqrt_ge_R, depth_le_sqrt, loss_small_frac r A C 16 (by decide),
    exp_width_div_dominates 4 0 (by decide) (Real.exp 4) (by positivity),
    log_eventually 100, R_eight, eventually_ge_atTop 4] with
    H hsc hchg hpl hroom hR2 hV_ge hdep hloss4 hw4 hlog100 hR8 hH4
  simp only [pow_zero, mul_one] at hR2 hw4
  intro k hk2 hkr L _ _ d _ _ _ _ D T ω hf η hT hnorm hη hv hsparse
  obtain ⟨⟨hp2, hp_ge, hBI⟩, hBII⟩ := hsc k (mem_Icc.mpr ⟨hk2, hkr⟩) hk2
  let Lv := loss r A C H
  let p := 2 * Lv + 2
  let V := H.sqrt.sqrt
  let cI := stepIexp k hk2
  let cII := stepIIexp k hk2
  let BI := (p + (cI : ℝ)) ^ cI
  let BII := (p + (cII : ℝ)) ^ cII
  have hL0 : 0 ≤ Lv := by change 2 ≤ 2 * Lv + 2 at hp2; linarith
  have hp0 : 0 ≤ p := by linarith
  have hlog : 100 ≤ Real.log H := hlog100
  have hlog_pos : 0 < Real.log H := by linarith
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr (by omega)
  have hV_le_sq : V ≤ H.sqrt := Nat.sqrt_le_self _
  have hVV_le_sq : V * V ≤ H.sqrt := Nat.sqrt_le H.sqrt
  have hsq_le_H : H.sqrt ≤ H := Nat.sqrt_le_self _
  have hhd : TranslatedStepDropSpec.{0, 0} k cI :=
    (Nat.find_spec (exists_translated_step_drop.{0, 0} k (by omega))).2
  have hpre := prefixes_le hhd T ω hf η hp2 (hT.mono hp_ge) hnorm
    (fun i => (hη i).trans hp_ge) hv H
  have hcor := (Nat.find_spec (correlations_le k hk2)).2 T η hp2 (hT.mono hp_ge) hnorm hv H V V
  have hw1 : ∀ n ∈ Ioc 0 H, ‖seq T n‖ ≤ 1 := fun n _ => unit_bound hnorm n
  have h1 := hchg (seq T) hw1 V V hV_le_sq
  have h2 := hpl (seq T) _ hw1 hpre V V
  have h3 := ReciprocalSums.Analysis.ShortIntervals.total_bounds H V V (seq T)
    (prefixCost T ω hf η p BI H) (pairCost T η p BII H V V) hcor
  -- Unpack `¬ DenseFactorization`
  unfold DenseFactorization at hsparse
  dsimp only at hsparse
  push Not at hsparse
  obtain ⟨hTI_exc, hTII_exc⟩ := hsparse
  -- Helper: `√(R H) ≤ (R H / 2) * exp (-p)` so both Type I (`H/a ≥ √H ≥ R H`) and Type II (`2^j ≥ V/2 ≥ R H / 2`) clear `exp B`
  have hclear_R : Real.sqrt (R H) ≤ (R H / 2) * Real.exp (-p) := by
    have h4 : 4 ≤ width H / 4 := by
      have := Real.exp_le_exp.mp hw4
      exact this
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hsum : width H / 2 ≤ width H - 1 - p := by dsimp [p]; linarith
    have hexp : Real.exp (width H / 2) ≤ Real.exp (width H) * Real.exp (-1) * Real.exp (-p) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hhalf : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h2e
    unfold R
    rw [← Real.exp_half]
    calc
      Real.exp (width H / 2) ≤ Real.exp (width H) * Real.exp (-1) * Real.exp (-p) := hexp
      _ ≤ Real.exp (width H) * (1 / 2) * Real.exp (-p) := by gcongr
      _ = (Real.exp (width H) / 2) * Real.exp (-p) := by ring
  -- Bound Type I prefix sum on `Ioc 0 H.sqrt`
  have hpre_nn : ∀ a : ℕ, 0 ≤ prefixCost T ω hf η p BI H a := fun a => by
    unfold prefixCost
    refine le_trans ?_ (Finset.le_sup' (s := range (H / a + 1)) _
      (b := 0) (mem_range.mpr (Nat.succ_pos _)))
    simp [boundedCost]
  have hTI_sum : ∑ a ∈ Ioc 0 H.sqrt, prefixCost T ω hf η p BI H a ≤
      4 * (H : ℝ) * Real.log H * Real.exp (-Lv) := by
    have hsplit : ∑ a ∈ Ioc 0 H.sqrt, prefixCost T ω hf η p BI H a ≤
        ∑ a ∈ Ioc 0 H.sqrt, (((H : ℝ) / (a : ℝ)) * Real.exp (-p) +
          if TypeIExcept T ω hf η p BI H a then (H : ℝ) / (a : ℝ) else 0) := by
      refine sum_le_sum fun a ha => prefixCost_split T ω hf η hp0 (hBI.trans (hclear_R.trans ?_))
      have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (mem_Ioc.mp ha).1
      have ha_le : (a : ℝ) ≤ (H.sqrt : ℝ) := Nat.cast_le.mpr (mem_Ioc.mp ha).2
      have hsq_le : (H.sqrt : ℝ) ≤ Real.sqrt H := Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' H)
      have hR_le_sq : R H ≤ Real.sqrt H := by
        apply Real.le_sqrt_of_sq_le
        exact (pow_le_pow_right₀ (by linarith) (by decide : 2 ≤ 8)).trans hR8
      have hdiv : R H ≤ (H : ℝ) / (a : ℝ) := by
        rw [le_div_iff₀ ha_pos]
        calc
          R H * (a : ℝ) ≤ Real.sqrt H * Real.sqrt H := mul_le_mul hR_le_sq (ha_le.trans hsq_le) ha_pos.le (Real.sqrt_nonneg _)
          _ = (H : ℝ) := Real.mul_self_sqrt hH_pos.le
      have hhalf : R H / 2 ≤ R H := by linarith [Rpos H]
      exact mul_le_mul_of_nonneg_right (hhalf.trans hdiv) (Real.exp_nonneg _)
    simp only [sum_add_distrib] at hsplit
    have hharm : (∑ a ∈ Ioc 0 H.sqrt, (1 : ℝ) / (a : ℝ)) ≤ 2 * Real.log H := by
      have hsq1 : 1 ≤ H.sqrt := Nat.le_sqrt.mpr (by omega)
      have hh := harmonic_le H.sqrt hsq1
      have hl : Real.log (H.sqrt : ℝ) ≤ Real.log H :=
        Real.log_le_log (Nat.cast_pos.mpr hsq1) (Nat.cast_le.mpr hsq_le_H)
      linarith
    have hs2 : (∑ a ∈ Ioc 0 H.sqrt, ((H : ℝ) / (a : ℝ)) * Real.exp (-p)) ≤
        2 * (H : ℝ) * Real.log H * Real.exp (-Lv) := by
      have heq : (∑ a ∈ Ioc 0 H.sqrt, ((H : ℝ) / (a : ℝ)) * Real.exp (-p)) =
          (H : ℝ) * Real.exp (-p) * ∑ a ∈ Ioc 0 H.sqrt, (1 : ℝ) / (a : ℝ) := by
        rw [Finset.mul_sum]; refine sum_congr rfl fun a _ => by ring
      rw [heq]
      have hep : Real.exp (-p) ≤ Real.exp (-Lv) := Real.exp_le_exp.mpr (by linarith)
      calc
        (H : ℝ) * Real.exp (-p) * ∑ a ∈ Ioc 0 H.sqrt, (1 : ℝ) / (a : ℝ)
          ≤ (H : ℝ) * Real.exp (-Lv) * (2 * Real.log H) := by gcongr
        _ = 2 * (H : ℝ) * Real.log H * Real.exp (-Lv) := by ring
    have hs3 : (∑ a ∈ Ioc 0 H.sqrt, if TypeIExcept T ω hf η p BI H a then (H : ℝ) / (a : ℝ) else 0) ≤
        (H : ℝ) * Real.log H * Real.exp (-Lv) := by
      have heq : (∑ a ∈ Ioc 0 H.sqrt, if TypeIExcept T ω hf η p BI H a then (H : ℝ) / (a : ℝ) else 0) =
          (H : ℝ) * ∑ a ∈ (Ioc 0 H.sqrt).filter (TypeIExcept T ω hf η p BI H), (1 : ℝ) / (a : ℝ) := by
        rw [← sum_filter, Finset.mul_sum]; refine sum_congr rfl fun a _ => by ring
      rw [heq]
      calc
        _ ≤ (H : ℝ) * Real.exp (-Lv) := by gcongr
        _ = (H : ℝ) * 1 * Real.exp (-Lv) := by ring
        _ ≤ (H : ℝ) * Real.log H * Real.exp (-Lv) := by gcongr; linarith
    have hnn : 0 ≤ (H : ℝ) * Real.log H * Real.exp (-Lv) := by positivity
    linarith
  have hsub_sum : ∀ s : Finset ℕ, s ⊆ Ioc 0 H.sqrt →
      ∑ a ∈ s, prefixCost T ω hf η p BI H a ≤ 4 * (H : ℝ) * Real.log H * Real.exp (-Lv) :=
    fun s hs => (sum_le_sum_of_subset_of_nonneg hs fun a _ _ => hpre_nn a).trans hTI_sum
  have hTI_total :
      2 * Real.log H * (∑ d ∈ Ioc 0 (min V H), prefixCost T ω hf η p BI H d) +
      Real.log H * (∑ d ∈ Ioc 0 (min (V * V) H), prefixCost T ω hf η p BI H d) +
      (Real.log H) ^ 8 * (∑ d ∈ Icc 1 (ReciprocalSums.Analysis.BilinearSums.depth H), prefixCost T ω hf η p BI H d) ≤
      16 * (H : ℝ) * (Real.log H) ^ 9 * Real.exp (-Lv) := by
    have hb1 := hsub_sum (Ioc 0 (min V H)) (Ioc_subset_Ioc_right ((min_le_left _ _).trans hV_le_sq))
    have hb2 := hsub_sum (Ioc 0 (min (V * V) H)) (Ioc_subset_Ioc_right ((min_le_left _ _).trans hVV_le_sq))
    have hb3 := hsub_sum (Icc 1 (ReciprocalSums.Analysis.BilinearSums.depth H)) (by
      intro x hx; rw [mem_Icc] at hx; rw [mem_Ioc]; omega)
    have hlog18 : Real.log H ≤ (Real.log H) ^ 8 := le_self_pow₀ (by linarith) (by decide)
    have h1' : 2 * Real.log H * (∑ d ∈ Ioc 0 (min V H), prefixCost T ω hf η p BI H d) ≤
        8 * (H : ℝ) * (Real.log H) ^ 9 * Real.exp (-Lv) := by
      have hnn1 : 0 ≤ ∑ d ∈ Ioc 0 (min V H), prefixCost T ω hf η p BI H d :=
        sum_nonneg fun d _ => hpre_nn d
      calc
        _ ≤ 2 * (Real.log H) ^ 8 * (4 * (H : ℝ) * Real.log H * Real.exp (-Lv)) := by gcongr
        _ = 8 * (H : ℝ) * (Real.log H) ^ 9 * Real.exp (-Lv) := by rw [pow_succ]; ring
    have h2' : Real.log H * (∑ d ∈ Ioc 0 (min (V * V) H), prefixCost T ω hf η p BI H d) ≤
        4 * (H : ℝ) * (Real.log H) ^ 9 * Real.exp (-Lv) := by
      have hnn2 : 0 ≤ ∑ d ∈ Ioc 0 (min (V * V) H), prefixCost T ω hf η p BI H d :=
        sum_nonneg fun d _ => hpre_nn d
      calc
        _ ≤ (Real.log H) ^ 8 * (4 * (H : ℝ) * Real.log H * Real.exp (-Lv)) := by gcongr
        _ = 4 * (H : ℝ) * (Real.log H) ^ 9 * Real.exp (-Lv) := by rw [pow_succ]; ring
    have h3' : (Real.log H) ^ 8 * (∑ d ∈ Icc 1 (ReciprocalSums.Analysis.BilinearSums.depth H), prefixCost T ω hf η p BI H d) ≤
        4 * (H : ℝ) * (Real.log H) ^ 9 * Real.exp (-Lv) := by
      calc
        _ ≤ (Real.log H) ^ 8 * (4 * (H : ℝ) * Real.log H * Real.exp (-Lv)) := by gcongr
        _ = 4 * (H : ℝ) * (Real.log H) ^ 9 * Real.exp (-Lv) := by rw [pow_succ]; ring
    linarith
  -- Bound each Type II shell `j`
  have hTII_shell : ∀ j ∈ range (Nat.log 2 H + 1),
      Real.sqrt (((↑(2 ^ (j + 1) : ℕ) : ℝ) * (1 + Real.log (2 ^ (j + 1) : ℕ)) ^ 3 *
        ((Real.log H) ^ 2 * pairCost T η p BII H V V j))) ≤
      40 * (H : ℝ) * (Real.log H) ^ 3 * Real.exp (-Lv) := by
    intro j hj
    by_cases hsmall : 2 ^ (j + 1) ≤ V + 1
    · rw [pairCost_zero_of_le T η p BII hsmall, mul_zero, mul_zero, Real.sqrt_zero]
      positivity
    push Not at hsmall
    by_cases hempty : H / 2 ^ j ≤ V
    · have hz : pairCost T η p BII H V V j = 0 := by
        unfold pairCost
        have : Ioc V (H / 2 ^ j) = ∅ := Ioc_eq_empty (by omega)
        rw [this, sum_empty]
      rw [hz, mul_zero, mul_zero, Real.sqrt_zero]
      positivity
    push Not at hempty
    have hj_le : j ≤ Nat.log 2 H := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hpow_le : 2 ^ j ≤ H := (Nat.pow_le_pow_right (by norm_num) hj_le).trans
      (Nat.pow_log_le_self 2 (by omega))
    have hpow_pos : (0 : ℝ) < (2 ^ j : ℝ) := by positivity
    have hV_pos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr hV_ge.2
    have hlog_fac : (1 + Real.log (2 ^ (j + 1) : ℕ)) ^ 3 * (Real.log H) ^ 2 ≤
        27 * (Real.log H) ^ 6 := by
      have h2j : ((2 ^ (j + 1) : ℕ) : ℝ) ≤ (H : ℝ) ^ 2 := by
        have : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
        rw [this]; push_cast
        have h1 : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (show 2 ≤ H by omega)
        have h2 : (2 : ℝ) ^ j ≤ (H : ℝ) := by exact_mod_cast hpow_le
        nlinarith
      have hlj : Real.log (2 ^ (j + 1) : ℕ) ≤ 2 * Real.log H := by
        calc
          Real.log (2 ^ (j + 1) : ℕ) ≤ Real.log ((H : ℝ) ^ 2) :=
            Real.log_le_log (by positivity) h2j
          _ = 2 * Real.log H := by rw [Real.log_pow]; norm_num
      have h13 : 1 + Real.log (2 ^ (j + 1) : ℕ) ≤ 3 * Real.log H := by linarith
      have h56 : (Real.log H) ^ 5 ≤ (Real.log H) ^ 6 := pow_le_pow_right₀ (by linarith) (by decide)
      calc
        _ ≤ (3 * Real.log H) ^ 3 * (Real.log H) ^ 2 := by gcongr
        _ = 27 * (Real.log H) ^ 5 := by ring
        _ ≤ 27 * (Real.log H) ^ 6 := by gcongr
    have hV_le_2j1 : (V : ℝ) ≤ 2 * (2 ^ j : ℝ) := by
      have hpow2 : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
      have : V ≤ 2 * 2 ^ j := by omega
      exact_mod_cast this
    have hexc_j := hTII_exc j hj hsmall hempty
    have hps := pairCost_split T η (H := H) (U := V) (V := V) (j := j) hp0
      (hBII.trans (hclear_R.trans (mul_le_mul_of_nonneg_right
        (by linarith [hV_ge.1, hV_le_2j1]) (Real.exp_nonneg _))))
    dsimp only at hps
    have hexp_invR : 1 / R H ≤ Real.exp (-2 * Lv) := by
      rw [one_div, show R H = Real.exp (width H) from rfl, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    have h2j_lt_HV : (2 ^ j : ℝ) ≤ (H : ℝ) / (V : ℝ) := by
      rw [le_div_iff₀ hV_pos]
      have hmul : V * 2 ^ j ≤ H := (Nat.le_div_iff_mul_le (by positivity)).mp hempty.le
      exact_mod_cast (by rwa [mul_comm] : 2 ^ j * V ≤ H)
    have hmul_bound : (↑(2 ^ (j + 1) : ℕ) : ℝ) * pairCost T η p BII H V V j ≤
        12 * (H : ℝ) ^ 2 * Real.exp (-2 * Lv) := by
      have hc2 : (↑(2 ^ (j + 1) : ℕ) : ℝ) = 2 * (2 ^ j : ℝ) := by push_cast; ring
      rw [hc2]
      have hd1 : (2 ^ j : ℝ) * (H : ℝ) ≤ (H : ℝ) ^ 2 * Real.exp (-2 * Lv) := by
        calc
          (2 ^ j : ℝ) * (H : ℝ) ≤ ((H : ℝ) / (V : ℝ)) * (H : ℝ) := by gcongr
          _ = (H : ℝ) ^ 2 * (1 / (V : ℝ)) := by ring
          _ ≤ (H : ℝ) ^ 2 * (1 / R H) := by gcongr; exact hV_ge.1
          _ ≤ (H : ℝ) ^ 2 * Real.exp (-2 * Lv) := by gcongr
      have hd3 : (2 ^ j : ℝ) * (((H : ℝ) ^ 2 / (2 ^ j : ℝ)) * Real.exp (-p)) ≤
          (H : ℝ) ^ 2 * Real.exp (-2 * Lv) := by
        have heq : (2 ^ j : ℝ) * (((H : ℝ) ^ 2 / (2 ^ j : ℝ)) * Real.exp (-p)) =
            (H : ℝ) ^ 2 * Real.exp (-p) := by field_simp [hpow_pos.ne']
        rw [heq]
        have : Real.exp (-p) ≤ Real.exp (-2 * Lv) := Real.exp_le_exp.mpr (by linarith)
        gcongr
      have hd4 : (2 ^ j : ℝ) * ((2 ^ j : ℝ) *
          ((((Ioc V (H / 2 ^ j)) ×ˢ (Ioc V (H / 2 ^ j))).filter
            fun ab => TypeIIExcept T η p BII H V j ab.1 ab.2).card : ℝ)) ≤
          (H : ℝ) ^ 2 * Real.exp (-2 * Lv) := by
        calc
          _ ≤ (2 ^ j : ℝ) * ((2 ^ j : ℝ) * (((H : ℝ) / (2 ^ j : ℝ)) ^ 2 * Real.exp (-2 * Lv))) := by
            gcongr
          _ = (H : ℝ) ^ 2 * Real.exp (-2 * Lv) := by field_simp [hpow_pos.ne']
      have htot := mul_le_mul_of_nonneg_left hps (show 0 ≤ 2 * (2 ^ j : ℝ) by positivity)
      have hnn := show 0 ≤ (H : ℝ) ^ 2 * Real.exp (-2 * Lv) by positivity
      linarith
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have hrearr : (↑(2 ^ (j + 1) : ℕ) : ℝ) * (1 + Real.log (2 ^ (j + 1) : ℕ)) ^ 3 *
        ((Real.log H) ^ 2 * pairCost T η p BII H V V j) =
        ((1 + Real.log (2 ^ (j + 1) : ℕ)) ^ 3 * (Real.log H) ^ 2) *
        ((↑(2 ^ (j + 1) : ℕ) : ℝ) * pairCost T η p BII H V V j) := by ring
    rw [hrearr]
    have hpc_nn : 0 ≤ pairCost T η p BII H V V j := by
      unfold pairCost
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by unfold boundedCost; split_ifs <;> positivity
    calc
      _ ≤ (27 * (Real.log H) ^ 6) * (12 * (H : ℝ) ^ 2 * Real.exp (-2 * Lv)) :=
        mul_le_mul hlog_fac hmul_bound (by positivity) (by positivity)
      _ = 324 * (H : ℝ) ^ 2 * (Real.log H) ^ 6 * Real.exp (-2 * Lv) := by ring
      _ ≤ 1600 * (H : ℝ) ^ 2 * (Real.log H) ^ 6 * Real.exp (-2 * Lv) := by
          have : 0 ≤ (H : ℝ) ^ 2 * (Real.log H) ^ 6 * Real.exp (-2 * Lv) := by positivity
          linarith
      _ = (40 * (H : ℝ) * (Real.log H) ^ 3 * Real.exp (-Lv)) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, ← Real.exp_nat_mul]
          have : ((2 : ℕ) : ℝ) * (-Lv) = -2 * Lv := by push_cast; ring
          rw [this]; ring
  have hTII_total :
      ∑ j ∈ range (Nat.log 2 H + 1),
        Real.sqrt (((↑(2 ^ (j + 1) : ℕ) : ℝ) * (1 + Real.log (2 ^ (j + 1) : ℕ)) ^ 3 *
          ((Real.log H) ^ 2 * pairCost T η p BII H V V j))) ≤
      120 * (H : ℝ) * (Real.log H) ^ 4 * Real.exp (-Lv) := by
    have hcnt : ((Nat.log 2 H + 1 : ℕ) : ℝ) ≤ 3 * Real.log H := by
      have h2l : (2 : ℝ) ^ (Nat.log 2 H) ≤ (H : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hlg := Real.log_le_log (by positivity) h2l
      rw [Real.log_pow] at hlg
      have ht : (0.5 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 H)]
    calc
      _ ≤ ∑ _j ∈ range (Nat.log 2 H + 1), (40 * (H : ℝ) * (Real.log H) ^ 3 * Real.exp (-Lv)) :=
        sum_le_sum hTII_shell
      _ = ((Nat.log 2 H + 1 : ℕ) : ℝ) * (40 * (H : ℝ) * (Real.log H) ^ 3 * Real.exp (-Lv)) := by
        rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ (3 * Real.log H) * (40 * (H : ℝ) * (Real.log H) ^ 3 * Real.exp (-Lv)) := by gcongr
      _ = 120 * (H : ℝ) * (Real.log H) ^ 4 * Real.exp (-Lv) := by ring
  have htot_le : total H V V (prefixCost T ω hf η p BI H) (pairCost T η p BII H V V) ≤
      cost r A C H / 4 := by
    unfold total cost
    have hlog49 : (Real.log H) ^ 4 ≤ (Real.log H) ^ 9 := pow_le_pow_right₀ (by linarith) (by decide)
    have hsum136 : 16 * (H : ℝ) * (Real.log H) ^ 9 * Real.exp (-Lv) +
        120 * (H : ℝ) * (Real.log H) ^ 4 * Real.exp (-Lv) ≤
        136 * (H : ℝ) * (Real.log H) ^ 9 * Real.exp (-Lv) := by
      have : 120 * (H : ℝ) * (Real.log H) ^ 4 * Real.exp (-Lv) ≤
          120 * (H : ℝ) * (Real.log H) ^ 9 * Real.exp (-Lv) := by gcongr
      linarith
    have h6H : (6 : ℝ) * (H : ℝ) ≤ ((6 * H + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h136_lt : 4 * (136 * (H : ℝ) * (Real.log H) ^ 9 * Real.exp (-Lv)) ≤
        6 * (H : ℝ) * (Real.log H) ^ 10 * Real.exp (-Lv) := by
      have hfac : (544 : ℝ) ≤ 6 * Real.log H := by linarith
      calc
        _ = 544 * ((H : ℝ) * (Real.log H) ^ 9 * Real.exp (-Lv)) := by ring
        _ ≤ (6 * Real.log H) * ((H : ℝ) * (Real.log H) ^ 9 * Real.exp (-Lv)) := by gcongr
        _ = 6 * (H : ℝ) * (Real.log H) ^ 10 * Real.exp (-Lv) := by rw [pow_succ]; ring
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    have hrhs : 6 * (H : ℝ) * (Real.log H) ^ 10 * Real.exp (-Lv) ≤
        ((6 * H + 1 : ℕ) : ℝ) * (Real.log H) ^ 10 * Real.exp (-Lv) := by gcongr
    linarith
  have he : (H : ℝ) / R H ≤ (H : ℝ) / Real.sqrt (R H) :=
    div_le_div_of_nonneg_left hH_pos.le (Real.sqrt_pos.mpr (Rpos H))
      (Real.sqrt_le_iff.mpr ⟨(Rpos H).le, by nlinarith⟩)
  have ht0 : 0 < (H : ℝ) / Real.sqrt (R H) := by positivity
  linarith only [hroom, h1, h2, h3, htot_le, he, ht0]

/-! ### Final reduced analytic target and end-to-end assembly to `G = 5` -/

/-- Strictly reduced remaining hypothesis after discharging zero top vertical frequencies,
constants (`k = 0`), step-1 linear phases (`k = 1`), all short/non-factoring Type I sums,
all Type II diagonal terms, and all short/non-factoring off-diagonal Type II pairs. -/
def GenuineRemaining : Prop :=
  let C := fun r => exponent r (reducedVertical r)
  ∀ r : ℕ, Need r → ∀ A : ℕ, ∀ᶠ H : ℕ in atTop,
    ∀ (k : ℕ) (hk2 : 2 ≤ k), k ≤ r →
      ∀ (g : ZMod (6 * H + 1) → ℂ)
        (M : NativeCyclicModel k (6 * H + 1) (loss r A (C r) H) g)
        (ω : Fin M.dim → ℕ)
        (hf : ∀ j, M.model.filtration.layer j = Submodule.span ℚ (M.model.basis '' {i | j ≤ ω i}))
        (η : M.L →ₗ[ℚ] ℚ),
        (∀ i, rationalLogHeight (η (M.model.basis i)) ≤ loss r A (C r) H) →
        Vert M.test η →
        (∀ z : M.model.RealGroup, z ∈ M.model.filtration.realification.subgroup k →
          z ∈ M.model.realLattice → ∃ n : ℤ, realifyFunctional η z.coord = n) →
        (∃ x ∈ M.model.filtration.layer k, η x ≠ 0) →
        Oscillates H (loss r A (C r) H) g →
        DenseFactorization M.test ω hf η (loss r A (C r) H) (stepIexp k hk2) (stepIIexp k hk2) H →
        ‖pair H (against g)‖ < cost r A (C r) H / 2

theorem full_genuine_remaining (ct : G5.CTSk.Corollary13ii) (h : GenuineRemaining) :
    ReciprocalSums.IntegerRepresentation.Full := by
  apply full_highStep ct
  intro r hr A
  filter_upwards [h r hr A, sparse_saving r hr A] with H hrem hsp
  intro g ho ⟨k, hk2, hkr, M, ω, η, hf, hη, hv, hint, hne⟩
  by_cases hd : DenseFactorization M.test ω hf η
      (loss r A (exponent r (reducedVertical r)) H) (stepIexp k hk2) (stepIIexp k hk2) H
  · exact hrem k hk2 hkr g M ω hf η hη hv hint hne ho hd
  · rw [link g M.test M.eval]
    exact hsp k hk2 hkr M.test ω hf η M.complexity M.norm hη hv hd

end ReciprocalSums.Analysis.CorrelationEstimates
