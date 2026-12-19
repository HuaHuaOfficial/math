import ReciprocalSums.Analysis.Nilmanifolds.StrictPair
import ReciprocalSums.Analysis.DyadicTails.Tail
open Finset Filter ReciprocalSums.FourierEstimates ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer ReciprocalSums.Analysis.BilinearSums ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.Analysis.TorusEstimates ReciprocalSums.Analysis.DyadicTails ReciprocalSums.CramerModel ReciprocalSums.MeanValues.Lattice
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open scoped Classical TensorProduct
noncomputable section
namespace ReciprocalSums.Analysis.Nilmanifolds
set_option autoImplicit false
set_option maxHeartbeats 6500000
/- Adapted from StrictPair28 and ReciprocalSums.Analysis.DyadicTails.Tail27. Narrow exceptional pairs already
fit inside the per-pair geometric budget, including on the first active shell. -/
theorem wide_only (r A : ℕ) (hr : Need r) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ᶠ H : ℕ in atTop,
      ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {D : RationalFilteredNilmanifold L r d} (T : Test D) (η : L →ₗ[ℚ] ℚ),
      T.ComplexityLE (loss r A (power r) H) → T.normBound ≤ 1 → Vert T η →
      ∀ U V j K : ℕ, Real.sqrt (R H) ≤ (K : ℝ) →
      let S := longOffDiagPairs H U V j K
      let p := testScale r A H
      let E := S.filter (fun z =>
        (2:ℝ)^j * Real.exp (-p) < (len H U j z.1 z.2:ℝ) ∧
        StrictPairFactors T η z.1 z.2 (len H U j z.1 z.2) p ((p + C) ^ C))
      correlations H U V j (seq T) ≤
        H + (K : ℝ) * (shortPairs H U V j K).card +
          ((S.card : ℝ) * ((2 : ℝ) ^ j * Real.exp (-p)) +
            ∑ z ∈ E, (len H U j z.1 z.2 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := strict_pair_save r A hr
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with H hx
  intro L _ _ d _ _ _ _ D T η ht hn hv U V j K hk S p E
  let P := fun z : ℕ × ℕ => (2:ℝ)^j * Real.exp (-p) < (len H U j z.1 z.2:ℝ) ∧
        StrictPairFactors T η z.1 z.2 (len H U j z.1 z.2) p ((p + C) ^ C)
  refine (correlations_split_three_ways (H := H) (U := U) (V := V) (j := j) (Lcut := K)
    (w := seq T) (fun n _ => unit_bound hn n)).trans (add_le_add le_rfl ?_)
  calc
    _ ≤ ∑ z ∈ S, ((2 : ℝ) ^ j * Real.exp (-p) + if P z then (len H U j z.1 z.2 : ℝ) else 0) := by
      refine sum_le_sum fun z hz => ?_
      have hlen : (len H U j z.1 z.2 : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast len_le_pow H U j z.1 z.2
      have hb : K < len H U j z.1 z.2 := (mem_filter.mp hz).2.2
      by_cases he : P z
      · rw [ite_eq_left he]
        exact (cross_le hn z.1 z.2 (ReciprocalSums.Analysis.ShortIntervals.left U j) _).trans
          (le_add_of_nonneg_left (by positivity))
      · rw [ite_eq_right he, add_zero]
        by_cases hwide : (2:ℝ)^j * Real.exp (-p) < (len H U j z.1 z.2:ℝ)
        · exact (hx T η ht hv z.1 z.2 (ReciprocalSums.Analysis.ShortIntervals.left U j) _
          (hk.trans (Nat.cast_le.mpr hb.le)) (fun h => he ⟨hwide,h⟩)).le.trans
            (mul_le_mul_of_nonneg_right hlen (Real.exp_pos _).le)
        · exact (cross_le hn z.1 z.2 (ReciprocalSums.Analysis.ShortIntervals.left U j) _).trans (le_of_not_gt hwide)
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]

private lemma sqrt_add_le_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hsq : (Real.sqrt x + Real.sqrt y) ^ 2 = x + y + 2 * (Real.sqrt x * Real.sqrt y) := by
    calc
      (Real.sqrt x + Real.sqrt y) ^ 2
          = (Real.sqrt x) ^ 2 + (Real.sqrt y) ^ 2 + 2 * (Real.sqrt x * Real.sqrt y) := by ring
      _ = x + y + 2 * (Real.sqrt x * Real.sqrt y) := by rw [Real.sq_sqrt hx, Real.sq_sqrt hy]
  have hnn : 0 ≤ Real.sqrt x * Real.sqrt y := mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)
  linarith

theorem strict_tail (r A : ℕ) (hr : Need r) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ᶠ H : ℕ in atTop,
      ∀ U : ℕ, H.sqrt.sqrt ≤ U → U ≤ H.sqrt →
      let K := Nat.ceil (Real.sqrt (R H))
      let p := testScale r A H
      U ≤ H.sqrt ∧
      ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {D : RationalFilteredNilmanifold L r d} (T : Test D) (η : L →ₗ[ℚ] ℚ),
      T.ComplexityLE (loss r A (power r) H) → T.normBound ≤ 1 → Vert T η →
      (∑ j ∈ range (Nat.log 2 H + 1), Real.sqrt (energy H U U j (seq T))) ≤
        cost r A (power r) H / 64 +
        ∑ j ∈ range (Nat.log 2 H + 1),
          Real.sqrt (shellWeight H j *
            (∑ z ∈ (longOffDiagPairs H U U j K).filter (fun z => (2:ℝ)^j * Real.exp (-p) < (len H U j z.1 z.2:ℝ) ∧ StrictPairFactors T η z.1 z.2 (len H U j z.1 z.2) p ((p + C) ^ C)), (len H U j z.1 z.2:ℝ))) := by
  obtain ⟨C, hC, hlong⟩ := wide_only r A hr
  refine ⟨C, hC, ?_⟩
  filter_upwards [hlong, ReciprocalSums.Analysis.InverseTheorem.R_eight, ReciprocalSums.Analysis.InverseTheorem.dominates 0 2,
    ReciprocalSums.Analysis.InverseTheorem.dominates 7 288, ReciprocalSums.Analysis.InverseTheorem.dominates 14 ((1152 : ℝ) ^ 2),
    ReciprocalSums.Analysis.BilinearSums.loss_exp r A (power r), log_eventually 4, eventually_ge_atTop 1]
    with H hx hR8 hR2 hdom7 hdom14 hexp hlog4 hH1
  simp only [pow_zero, mul_one] at hR2
  intro U hu hu'
  let K := Nat.ceil (Real.sqrt (R H))
  let p := testScale r A H
  refine ⟨hu', ?_⟩
  intro L _ _ d _ _ _ _ D T η ht hn hv
  have hR_pos : 0 < R H := Rpos H
  have hsqR_pos : 0 < Real.sqrt (R H) := Real.sqrt_pos.mpr hR_pos
  have hlog_pos : 0 < Real.log H := by linarith
  have hlog2 : 2 ≤ Real.log H := by linarith
  have hlog1 : 1 ≤ Real.log H := by linarith
  have hH_pos : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  -- Lower bound on `U`: `(R H)^2 / 2 ≤ U`.
  have hR2_le_U1 : (R H) ^ 2 ≤ (U : ℝ) + 1 := by
    by_contra hlt
    have hlt' : (U : ℝ) + 1 < (R H) ^ 2 := lt_of_not_ge hlt
    have h4 : ((U : ℝ) + 1) ^ 4 < ((R H) ^ 2) ^ 4 :=
      pow_lt_pow_left₀ hlt' (by positivity) (by decide : 4 ≠ 0)
    have hH_lt : (H : ℝ) < ((U : ℝ) + 1) ^ 4 := by
      exact_mod_cast (lt_succ_sqrt_sqrt_pow_four H).trans_le (Nat.pow_le_pow_left (Nat.succ_le_succ hu) 4)
    have hR8' : ((R H) ^ 2) ^ 4 ≤ (H : ℝ) := by
      calc
        ((R H) ^ 2) ^ 4 = (R H) ^ 8 := by ring
        _ ≤ (H : ℝ) := hR8
    linarith
  have hU_ge : (R H) ^ 2 / 2 ≤ (U : ℝ) := by nlinarith
  have hU_pos : (0 : ℝ) < U := by nlinarith
  -- Bounds on `K = ⌈√(R H)⌉`.
  have hK_ge : Real.sqrt (R H) ≤ (K : ℝ) := Nat.le_ceil _
  have hK_le : (K : ℝ) ≤ 2 * Real.sqrt (R H) := by
    have h1 : (K : ℝ) < Real.sqrt (R H) + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
    have h2 : 1 ≤ Real.sqrt (R H) := Real.le_sqrt_of_sq_le (by linarith)
    linarith
  -- Square-root domination bound for Term 2.
  have hdom14_sqrt : 1152 * (Real.log H) ^ 7 ≤ Real.sqrt (R H) := by
    refine Real.le_sqrt_of_sq_le ?_
    calc
      (1152 * (Real.log H) ^ 7) ^ 2 = (1152 : ℝ) ^ 2 * (Real.log H) ^ 14 := by ring
      _ ≤ R H := hdom14
  -- Exponential decay bound for Term 3: `Real.exp (-p) ≤ (Real.exp (-loss))^2`.
  have hexp_p : Real.exp (-p) ≤ (Real.exp (-loss r A (power r) H)) ^ 2 := by
    rw [sq, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    unfold p testScale
    linarith
  -- Shell-by-shell upper bound.
  let cDiag : ℝ := (H : ℝ) / (3 * Real.log H * Real.sqrt (R H))
  let cNonExc : ℝ := 4 * (H : ℝ) * (Real.log H) ^ 3 * Real.exp (-loss r A (power r) H)
  let excTerm : ℕ → ℝ := fun j =>
    Real.sqrt (shellWeight H j *
      (∑ z ∈ (longOffDiagPairs H U U j K).filter (fun z => (2:ℝ)^j * Real.exp (-p) < (len H U j z.1 z.2:ℝ) ∧ StrictPairFactors T η z.1 z.2 (len H U j z.1 z.2) p ((p + C) ^ C)), (len H U j z.1 z.2:ℝ)))
  have hshell : ∀ j ∈ range (Nat.log 2 H + 1),
      Real.sqrt (energy H U U j (seq T)) ≤ cDiag + cDiag + cNonExc + excTerm j := by
    intro j hj_mem
    have hj_le : j ≤ Nat.log 2 H := Nat.lt_succ_iff.mp (mem_range.mp hj_mem)
    by_cases hleU : 2 ^ (j + 1) ≤ U
    · rw [energy_eq_shellWeight_mul, correlations_eq_zero_of_le_U hleU, mul_zero, Real.sqrt_zero]
      have : 0 ≤ cDiag := by unfold cDiag; positivity
      have : 0 ≤ cNonExc := by unfold cNonExc; positivity
      have : 0 ≤ excTerm j := Real.sqrt_nonneg _
      linarith
    · by_cases hdivU : H / 2 ^ j ≤ U
      · rw [energy_eq_shellWeight_mul, correlations_eq_zero_of_div_le_V hdivU, mul_zero, Real.sqrt_zero]
        have : 0 ≤ cDiag := by unfold cDiag; positivity
        have : 0 ≤ cNonExc := by unfold cNonExc; positivity
        have : 0 ≤ excTerm j := Real.sqrt_nonneg _
        linarith
      · have hleU' : U < 2 ^ (j + 1) := Nat.lt_of_not_le hleU
        have hdivU' : U < H / 2 ^ j := Nat.lt_of_not_le hdivU
        -- Non-empty shell: `U < 2^(j+1)` and `U < H / 2^j`.
        have h2j_lower : (U : ℝ) ≤ 2 * (2 : ℝ) ^ j := by
          have : U ≤ 2 * 2 ^ j := by rw [← pow_succ']; omega
          exact_mod_cast this
        have h2j_upper : (2 : ℝ) ^ j * (U : ℝ) ≤ (H : ℝ) := by
          have : 2 ^ j * U ≤ H := by
            have hlt : U ≤ H / 2 ^ j := hdivU'.le
            exact (Nat.mul_le_mul_left (2 ^ j) hlt).trans (Nat.mul_div_le H (2 ^ j))
          exact_mod_cast this
        have hW_le : shellWeight H j ≤ 16 * (2 : ℝ) ^ j * (Real.log H) ^ 5 :=
          shellWeight_le hH1 hlog2 hj_le
        have hW_nn : 0 ≤ shellWeight H j := shellWeight_nonneg H j
        have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
        -- Apply `ReciprocalSums.Analysis.TorusEstimates.long_only` on shell `j`.
        let S := longOffDiagPairs H U U j K
        let E := S.filter (fun z => (2:ℝ)^j * Real.exp (-p) < (len H U j z.1 z.2:ℝ) ∧ StrictPairFactors T η z.1 z.2 (len H U j z.1 z.2) p ((p + C) ^ C))
        have hcorr := hx T η ht hn hv U U j K hK_ge
        dsimp only at hcorr
        have hEn : energy H U U j (seq T) ≤
            shellWeight H j * (H : ℝ) +
            shellWeight H j * ((K : ℝ) * ((shortPairs H U U j K).card : ℝ)) +
            shellWeight H j * ((S.card : ℝ) * ((2 : ℝ) ^ j * Real.exp (-p))) +
            shellWeight H j * (∑ z ∈ E, (len H U j z.1 z.2:ℝ)) := by
          rw [energy_eq_shellWeight_mul]
          calc
            shellWeight H j * correlations H U U j (seq T)
                ≤ shellWeight H j *
                  ((H : ℝ) + (K : ℝ) * ((shortPairs H U U j K).card : ℝ) +
                    ((S.card : ℝ) * ((2 : ℝ) ^ j * Real.exp (-p)) +
                      (∑ z ∈ E, (len H U j z.1 z.2:ℝ)))) :=
                  mul_le_mul_of_nonneg_left hcorr hW_nn
            _ = _ := by ring
        -- Split square root into 4 pieces via `sqrt_add_le_of_nonneg`.
        have hsq_split : Real.sqrt (energy H U U j (seq T)) ≤
            Real.sqrt (shellWeight H j * (H : ℝ)) +
            Real.sqrt (shellWeight H j * ((K : ℝ) * ((shortPairs H U U j K).card : ℝ))) +
            Real.sqrt (shellWeight H j * ((S.card : ℝ) * ((2 : ℝ) ^ j * Real.exp (-p)))) +
            excTerm j := by
          have ha_nn : 0 ≤ shellWeight H j * (H : ℝ) := by positivity
          have hb_nn : 0 ≤ shellWeight H j * ((K : ℝ) * ((shortPairs H U U j K).card : ℝ)) := by positivity
          have hc_nn : 0 ≤ shellWeight H j * ((S.card : ℝ) * ((2 : ℝ) ^ j * Real.exp (-p))) := by positivity
          have hd_nn : 0 ≤ shellWeight H j * (∑ z ∈ E, (len H U j z.1 z.2:ℝ)) := by positivity
          have h1 := Real.sqrt_le_sqrt hEn
          have h2 := sqrt_add_le_of_nonneg (add_nonneg (add_nonneg ha_nn hb_nn) hc_nn) hd_nn
          have h3 := sqrt_add_le_of_nonneg (add_nonneg ha_nn hb_nn) hc_nn
          have h4 := sqrt_add_le_of_nonneg ha_nn hb_nn
          have hexc_eq : Real.sqrt (shellWeight H j * (∑ z ∈ E, (len H U j z.1 z.2:ℝ))) = excTerm j := by
            rfl
          linarith
        -- Term 1 (Diagonal): `√(W_j * H) ≤ cDiag`.
        have hT1 : Real.sqrt (shellWeight H j * (H : ℝ)) ≤ cDiag := by
          refine Real.sqrt_le_iff.mpr ⟨by unfold cDiag; positivity, ?_⟩
          have h2j_div : (2 : ℝ) ^ j ≤ (H : ℝ) / (U : ℝ) :=
            (le_div_iff₀ hU_pos).mpr h2j_upper
          have hinvU : 1 / (U : ℝ) ≤ 2 / (R H) ^ 2 := by
            rw [div_le_div_iff₀ hU_pos (by positivity)]
            linarith
          have hsq_eq : cDiag ^ 2 = (H : ℝ) ^ 2 / (9 * (Real.log H) ^ 2 * R H) := by
            unfold cDiag
            rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hR_pos.le]
            ring
          rw [hsq_eq]
          calc
            shellWeight H j * (H : ℝ)
                ≤ (16 * (2 : ℝ) ^ j * (Real.log H) ^ 5) * (H : ℝ) := by gcongr
            _ ≤ (16 * ((H : ℝ) / (U : ℝ)) * (Real.log H) ^ 5) * (H : ℝ) := by gcongr
            _ = 16 * (H : ℝ) ^ 2 * (Real.log H) ^ 5 * (1 / (U : ℝ)) := by ring
            _ ≤ 16 * (H : ℝ) ^ 2 * (Real.log H) ^ 5 * (2 / (R H) ^ 2) := by gcongr
            _ = (H : ℝ) ^ 2 * (32 * (Real.log H) ^ 5) / (R H) ^ 2 := by ring
            _ ≤ (H : ℝ) ^ 2 / (9 * (Real.log H) ^ 2 * R H) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have h288 : 288 * (Real.log H) ^ 7 ≤ R H := hdom7
              calc
                (H : ℝ) ^ 2 * (32 * (Real.log H) ^ 5) * (9 * (Real.log H) ^ 2 * R H)
                    = ((H : ℝ) ^ 2 * R H) * (288 * (Real.log H) ^ 7) := by ring
                _ ≤ ((H : ℝ) ^ 2 * R H) * R H :=
                    mul_le_mul_of_nonneg_left h288 (by positivity)
                _ = (H : ℝ) ^ 2 * (R H) ^ 2 := by ring
        -- Term 2 (Short-window): `√(W_j * K * #shortPairs) ≤ cDiag`.
        have hT2 : Real.sqrt (shellWeight H j * ((K : ℝ) * ((shortPairs H U U j K).card : ℝ))) ≤ cDiag := by
          refine Real.sqrt_le_iff.mpr ⟨by unfold cDiag; positivity, ?_⟩
          have hinv2j : 1 / (2 : ℝ) ^ j ≤ 2 / (U : ℝ) := by
            rw [div_le_div_iff₀ h2j_pos hU_pos]
            linarith
          have hKU : (K : ℝ) / (U : ℝ) ≤ 4 / (R H * Real.sqrt (R H)) := by
            rw [div_le_div_iff₀ hU_pos (by positivity)]
            calc
              (K : ℝ) * (R H * Real.sqrt (R H))
                  ≤ (2 * Real.sqrt (R H)) * (R H * Real.sqrt (R H)) :=
                    mul_le_mul_of_nonneg_right hK_le (by positivity)
              _ = 2 * R H * (Real.sqrt (R H) * Real.sqrt (R H)) := by ring
              _ = 2 * R H * R H := by rw [Real.mul_self_sqrt hR_pos.le]
              _ = 4 * ((R H) ^ 2 / 2) := by ring
              _ ≤ 4 * (U : ℝ) := by gcongr
          have hsq_eq : cDiag ^ 2 = (H : ℝ) ^ 2 / (9 * (Real.log H) ^ 2 * R H) := by
            unfold cDiag
            rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hR_pos.le]
            ring
          rw [hsq_eq]
          calc
            shellWeight H j * ((K : ℝ) * ((shortPairs H U U j K).card : ℝ))
                ≤ (16 * (2 : ℝ) ^ j * (Real.log H) ^ 5) *
                  ((K : ℝ) * ((H : ℝ) / (2 : ℝ) ^ j) ^ 2) := by
                    gcongr
                    exact card_shortPairs_le H U U j K
            _ = 16 * (H : ℝ) ^ 2 * (Real.log H) ^ 5 * (K : ℝ) * (1 / (2 : ℝ) ^ j) := by
                  field_simp
            _ ≤ 16 * (H : ℝ) ^ 2 * (Real.log H) ^ 5 * (K : ℝ) * (2 / (U : ℝ)) := by gcongr
            _ = 32 * (H : ℝ) ^ 2 * (Real.log H) ^ 5 * ((K : ℝ) / (U : ℝ)) := by ring
            _ ≤ 32 * (H : ℝ) ^ 2 * (Real.log H) ^ 5 * (4 / (R H * Real.sqrt (R H))) := by gcongr
            _ = (H : ℝ) ^ 2 * (128 * (Real.log H) ^ 5) / (R H * Real.sqrt (R H)) := by ring
            _ ≤ (H : ℝ) ^ 2 / (9 * (Real.log H) ^ 2 * R H) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              calc
                (H : ℝ) ^ 2 * (128 * (Real.log H) ^ 5) * (9 * (Real.log H) ^ 2 * R H)
                    = ((H : ℝ) ^ 2 * R H) * (1152 * (Real.log H) ^ 7) := by ring
                _ ≤ ((H : ℝ) ^ 2 * R H) * Real.sqrt (R H) :=
                    mul_le_mul_of_nonneg_left hdom14_sqrt (by positivity)
                _ = (H : ℝ) ^ 2 * (R H * Real.sqrt (R H)) := by ring
        -- Term 3 (Non-exceptional long off-diagonal): `√(W_j * #S * 2^j * e^(-p)) ≤ cNonExc`.
        have hT3 : Real.sqrt (shellWeight H j * ((S.card : ℝ) * ((2 : ℝ) ^ j * Real.exp (-p)))) ≤ cNonExc := by
          refine Real.sqrt_le_iff.mpr ⟨by unfold cNonExc; positivity, ?_⟩
          have hlog56 : (Real.log H) ^ 5 ≤ (Real.log H) ^ 6 :=
            pow_le_pow_right₀ hlog1 (by decide : 5 ≤ 6)
          calc
            shellWeight H j * ((S.card : ℝ) * ((2 : ℝ) ^ j * Real.exp (-p)))
                ≤ (16 * (2 : ℝ) ^ j * (Real.log H) ^ 5) *
                  (((H : ℝ) / (2 : ℝ) ^ j) ^ 2 * ((2 : ℝ) ^ j * Real.exp (-p))) := by
                    gcongr
                    exact card_longOffDiagPairs_le H U U j K
            _ = 16 * (H : ℝ) ^ 2 * (Real.log H) ^ 5 * Real.exp (-p) := by
                  field_simp
            _ ≤ 16 * (H : ℝ) ^ 2 * (Real.log H) ^ 6 * (Real.exp (-loss r A (power r) H)) ^ 2 := by
                  gcongr
            _ = cNonExc ^ 2 := by unfold cNonExc; ring
        linarith
  -- Sum over all shells `j ∈ range (Nat.log 2 H + 1)`.
  have hsum : (∑ j ∈ range (Nat.log 2 H + 1), Real.sqrt (energy H U U j (seq T))) ≤
      ((Nat.log 2 H + 1 : ℕ) : ℝ) * (2 * cDiag + cNonExc) +
      ∑ j ∈ range (Nat.log 2 H + 1), excTerm j := by
    calc
      ∑ j ∈ range (Nat.log 2 H + 1), Real.sqrt (energy H U U j (seq T))
          ≤ ∑ j ∈ range (Nat.log 2 H + 1), (cDiag + cDiag + cNonExc + excTerm j) :=
            sum_le_sum hshell
      _ = (∑ _j ∈ range (Nat.log 2 H + 1), (2 * cDiag + cNonExc)) +
          ∑ j ∈ range (Nat.log 2 H + 1), excTerm j := by
            rw [← sum_add_distrib]
            refine sum_congr rfl fun j _ => by ring
      _ = ((Nat.log 2 H + 1 : ℕ) : ℝ) * (2 * cDiag + cNonExc) +
          ∑ j ∈ range (Nat.log 2 H + 1), excTerm j := by
            rw [sum_const, card_range, nsmul_eq_mul]
  -- Absorb `((Nat.log 2 H + 1) : ℝ) * (2 * cDiag + cNonExc) ≤ cost / 64`.
  have hshells : ((Nat.log 2 H + 1 : ℕ) : ℝ) ≤ 3 * Real.log H :=
    nat_log2_add_one_le hH1 hlog1
  have hH_le_6H1 : (H : ℝ) ≤ ((6 * H + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show H ≤ 6 * H + 1 by omega)
  have hlog6 : (1536 : ℝ) ≤ (Real.log H) ^ 6 := by
    calc
      (1536 : ℝ) ≤ 4 ^ 6 := by norm_num
      _ ≤ (Real.log H) ^ 6 := pow_le_pow_left₀ (by norm_num) hlog4 6
  have hlog10 : (256 : ℝ) ≤ (Real.log H) ^ 10 := by
    calc
      (256 : ℝ) ≤ 4 ^ 10 := by norm_num
      _ ≤ (Real.log H) ^ 10 := pow_le_pow_left₀ (by norm_num) hlog4 10
  have htail1 : (3 * Real.log H) * (2 * cDiag) ≤ cost r A (power r) H / 128 := by
    have heq : (3 * Real.log H) * (2 * cDiag) = 2 * ((H : ℝ) * (1 / Real.sqrt (R H))) := by
      unfold cDiag
      field_simp
    rw [heq]
    unfold cost
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 128)]
    calc
      2 * ((H : ℝ) * (1 / Real.sqrt (R H))) * 128
          = (H : ℝ) * 256 * (1 / Real.sqrt (R H)) := by ring
      _ ≤ ((6 * H + 1 : ℕ) : ℝ) * (Real.log H) ^ 10 * Real.exp (-loss r A (power r) H) := by
            gcongr
  have htail2 : (3 * Real.log H) * cNonExc ≤ cost r A (power r) H / 128 := by
    unfold cNonExc cost
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 128)]
    calc
      3 * Real.log H * (4 * (H : ℝ) * (Real.log H) ^ 3 * Real.exp (-loss r A (power r) H)) * 128
          = (H : ℝ) * (1536 * (Real.log H) ^ 4) * Real.exp (-loss r A (power r) H) := by ring
      _ ≤ ((6 * H + 1 : ℕ) : ℝ) * ((Real.log H) ^ 6 * (Real.log H) ^ 4) *
            Real.exp (-loss r A (power r) H) := by gcongr
      _ = ((6 * H + 1 : ℕ) : ℝ) * (Real.log H) ^ 10 * Real.exp (-loss r A (power r) H) := by ring
  have htail : ((Nat.log 2 H + 1 : ℕ) : ℝ) * (2 * cDiag + cNonExc) ≤
      cost r A (power r) H / 64 := by
    have hnn : 0 ≤ 2 * cDiag + cNonExc := by unfold cDiag cNonExc; positivity
    calc
      ((Nat.log 2 H + 1 : ℕ) : ℝ) * (2 * cDiag + cNonExc)
          ≤ (3 * Real.log H) * (2 * cDiag + cNonExc) :=
            mul_le_mul_of_nonneg_right hshells hnn
      _ = (3 * Real.log H) * (2 * cDiag) + (3 * Real.log H) * cNonExc := by ring
      _ ≤ cost r A (power r) H / 128 + cost r A (power r) H / 128 := add_le_add htail1 htail2
      _ = cost r A (power r) H / 64 := by ring
  linarith

end ReciprocalSums.Analysis.Nilmanifolds
