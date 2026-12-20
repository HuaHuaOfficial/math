import ReciprocalSums.Analysis.Nilmanifolds.StrictTail
open Finset Filter ReciprocalSums.FourierEstimates ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer ReciprocalSums.Analysis.BilinearSums ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.Analysis.TorusEstimates ReciprocalSums.Analysis.DyadicTails ReciprocalSums.Analysis.Nilmanifolds ReciprocalSums.CramerModel ReciprocalSums.MeanValues.Lattice
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open scoped Classical TensorProduct
noncomputable section
namespace ReciprocalSums.Analysis.Nilmanifolds
set_option autoImplicit false
set_option maxHeartbeats 2600000

/- The endpoint bounds follow from the weighted tail estimate.
Only the comparison of the two length cutoffs is needed. -/
abbrev shellWeight28 := ReciprocalSums.Analysis.DyadicTails.shellWeight

def fullExcPairs {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d} (T : Test D) (η : L →ₗ[ℚ] ℚ)
    (H U V j M : ℕ) (p B : ℝ) : Finset (ℕ × ℕ) :=
  let I := Ioc V (H / 2 ^ j)
  (I ×ˢ I).filter (fun z =>
    z.1 ≠ z.2 ∧ 2 ^ j / M < len H U j z.1 z.2 ∧
    StrictPairFactors T η z.1 z.2 (len H U j z.1 z.2) p B)

/-- **Full-Length Strict Type II Reduction (Uniform over `H.sqrt.sqrt ≤ U ≤ H.sqrt`)**:
Discharges empty shells, narrow shells, diagonal, short-window, hyperbola-boundary strip
(`≤ 2^j / M`), and non-exceptional pairs into `cost r A (power r) H / 64`, leaving **only**
`fullExcPairs` (`2^j / M < len` and `StrictPairFactors`). -/
theorem strict_typeII_full_length_only (r A : ℕ) (hr : Need r) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ᶠ H : ℕ in atTop,
      let M := Nat.ceil (Real.exp (testScale r A H))
      let p := testScale r A H
      ∀ U : ℕ, H.sqrt.sqrt ≤ U → U ≤ H.sqrt →
      ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {D : RationalFilteredNilmanifold L r d} (T : Test D) (η : L →ₗ[ℚ] ℚ),
      T.ComplexityLE (loss r A (power r) H) → T.normBound ≤ 1 → Vert T η →
      (∑ j ∈ range (Nat.log 2 H + 1), Real.sqrt (energy H U U j (seq T))) ≤
        cost r A (power r) H / 64 +
        ∑ j ∈ range (Nat.log 2 H + 1),
          Real.sqrt (shellWeight28 H j *
            ((fullExcPairs T η H U U j M p ((p + C) ^ C)).card : ℝ) * (2 : ℝ) ^ j) := by
  obtain ⟨C,hC,h⟩ := strict_tail r A hr
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with H he
  intro M p U hU hU' L _ _ d _ _ _ _ D T η ht hn hv
  refine ((he U hU hU').2 T η ht hn hv).trans (add_le_add le_rfl ?_)
  refine sum_le_sum fun j _ => Real.sqrt_le_sqrt ?_
  let K := Nat.ceil (Real.sqrt (R H))
  let S := (longOffDiagPairs H U U j K).filter (fun z =>
     (2:ℝ)^j * Real.exp (-p) < (len H U j z.1 z.2:ℝ) ∧
     StrictPairFactors T η z.1 z.2 (len H U j z.1 z.2) p ((p+C)^C))
  have hsub : S ⊆ fullExcPairs T η H U U j M p ((p+C)^C) := by
    intro z hz
    obtain ⟨hz,hwide,hf⟩ := mem_filter.mp hz
    obtain ⟨hi,hne,_⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨hi,hne,?_,hf⟩
    have hm : Real.exp p ≤ (M:ℝ) := Nat.le_ceil _
    have hm0 := (Real.exp_pos _).trans_le hm
    rw [Real.exp_neg,←div_eq_mul_inv] at hwide
    apply Nat.cast_lt (α:=ℝ) |>.mp
    exact lt_of_le_of_lt (Nat.cast_div_le.trans
      (div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hm)) (by simpa using hwide)
  rw [mul_assoc (shellWeight28 H j)]
  refine mul_le_mul_of_nonneg_left ?_ (shellWeight_nonneg H j)
  calc
    (∑ z ∈ S, (len H U j z.1 z.2:ℝ)) ≤ ∑ _z ∈ S, (2:ℝ)^j :=
      sum_le_sum fun z _ => by exact_mod_cast len_le_pow H U j z.1 z.2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) (by positivity)

theorem strict_typeII_of_full_density (r A : ℕ) (hr : Need r) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ᶠ H : ℕ in atTop,
      let M := Nat.ceil (Real.exp (testScale r A H))
      let p := testScale r A H
      ∀ U : ℕ, H.sqrt.sqrt ≤ U → U ≤ H.sqrt →
      ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {D : RationalFilteredNilmanifold L r d} (T : Test D) (η : L →ₗ[ℚ] ℚ),
      T.ComplexityLE (loss r A (power r) H) → T.normBound ≤ 1 → Vert T η →
      (∀ j ∈ range (Nat.log 2 H + 1),
        ((fullExcPairs T η H U U j M p ((p + C) ^ C)).card : ℝ) ≤
          Real.exp (-2 * loss r A (power r) H) * ((H : ℝ) / (2 : ℝ) ^ j) ^ 2) →
      (∑ j ∈ range (Nat.log 2 H + 1), Real.sqrt (energy H U U j (seq T))) ≤
        cost r A (power r) H / 32 := by
  obtain ⟨C, hC, hfull⟩ := strict_typeII_full_length_only r A hr
  refine ⟨C, hC, ?_⟩
  filter_upwards [hfull, log_eventually 4, eventually_ge_atTop 1] with H hf hlog4 hH1
  intro M p U hU_lo hU_hi L _ _ d _ _ _ _ D T η ht hn hv hdens
  have h1 := hf U hU_lo hU_hi T η ht hn hv
  have hlog2 : 2 ≤ Real.log H := by linarith
  have hlog1 : 1 ≤ Real.log H := by linarith
  have hlog56 : (Real.log H) ^ 5 ≤ (Real.log H) ^ 6 := pow_le_pow_right₀ hlog1 (by decide : 5 ≤ 6)
  have hlog6 : (768 : ℝ) ≤ (Real.log H) ^ 6 := by
    calc
      (768 : ℝ) ≤ 4 ^ 6 := by norm_num
      _ ≤ (Real.log H) ^ 6 := pow_le_pow_left₀ (by norm_num) hlog4 6
  have hH_le : (H : ℝ) ≤ ((6 * H + 1 : ℕ) : ℝ) := by exact_mod_cast (show H ≤ 6 * H + 1 by omega)
  have hexp_sq : Real.exp (-2 * loss r A (power r) H) = (Real.exp (-loss r A (power r) H)) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hexc_shell : ∀ j ∈ range (Nat.log 2 H + 1),
      Real.sqrt (shellWeight28 H j *
        ((fullExcPairs T η H U U j M p ((p + C) ^ C)).card : ℝ) * (2 : ℝ) ^ j) ≤
      4 * (H : ℝ) * (Real.log H) ^ 3 * Real.exp (-loss r A (power r) H) := by
    intro j hj_mem
    have hj_le : j ≤ Nat.log 2 H := Nat.lt_succ_iff.mp (mem_range.mp hj_mem)
    have hW_le := shellWeight_le hH1 hlog2 hj_le
    have hW_nn := shellWeight_nonneg H j
    have hd := hdens j hj_mem
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc
      shellWeight28 H j * ((fullExcPairs T η H U U j M p ((p + C) ^ C)).card : ℝ) * (2 : ℝ) ^ j
          ≤ (16 * (2 : ℝ) ^ j * (Real.log H) ^ 5) *
            (Real.exp (-2 * loss r A (power r) H) * ((H : ℝ) / (2 : ℝ) ^ j) ^ 2) * (2 : ℝ) ^ j := by
              gcongr
      _ = 16 * (H : ℝ) ^ 2 * (Real.log H) ^ 5 * Real.exp (-2 * loss r A (power r) H) := by
            field_simp <;> ring
      _ ≤ 16 * (H : ℝ) ^ 2 * (Real.log H) ^ 6 * (Real.exp (-loss r A (power r) H)) ^ 2 := by
            rw [hexp_sq]; gcongr
      _ = (4 * (H : ℝ) * (Real.log H) ^ 3 * Real.exp (-loss r A (power r) H)) ^ 2 := by ring
  have hexc_sum : (∑ j ∈ range (Nat.log 2 H + 1),
      Real.sqrt (shellWeight28 H j *
        ((fullExcPairs T η H U U j M p ((p + C) ^ C)).card : ℝ) * (2 : ℝ) ^ j)) ≤
      cost r A (power r) H / 64 := by
    have hshells := nat_log2_add_one_le hH1 hlog1
    calc
      _ ≤ ∑ _j ∈ range (Nat.log 2 H + 1),
            (4 * (H : ℝ) * (Real.log H) ^ 3 * Real.exp (-loss r A (power r) H)) :=
            sum_le_sum hexc_shell
      _ = ((Nat.log 2 H + 1 : ℕ) : ℝ) *
            (4 * (H : ℝ) * (Real.log H) ^ 3 * Real.exp (-loss r A (power r) H)) := by
            rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ (3 * Real.log H) *
            (4 * (H : ℝ) * (Real.log H) ^ 3 * Real.exp (-loss r A (power r) H)) := by gcongr
      _ ≤ cost r A (power r) H / 64 := by
            unfold cost
            rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 64)]
            calc
              3 * Real.log H * (4 * (H : ℝ) * (Real.log H) ^ 3 * Real.exp (-loss r A (power r) H)) * 64
                  = (H : ℝ) * (768 * (Real.log H) ^ 4) * Real.exp (-loss r A (power r) H) := by ring
              _ ≤ ((6 * H + 1 : ℕ) : ℝ) * ((Real.log H) ^ 6 * (Real.log H) ^ 4) *
                    Real.exp (-loss r A (power r) H) := by gcongr
              _ = ((6 * H + 1 : ℕ) : ℝ) * (Real.log H) ^ 10 * Real.exp (-loss r A (power r) H) := by ring
  linarith only [h1,hexc_sum]

end ReciprocalSums.Analysis.Nilmanifolds
