import ReciprocalSums.Analysis.ShortIntervals.TypeIIBoundary
import ReciprocalSums.Analysis.ShortIntervals.Scale
open Finset Filter ReciprocalSums.FourierEstimates ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer ReciprocalSums.Analysis.BilinearSums ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.CramerModel ReciprocalSums.MeanValues.Lattice
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold OAI.Erdos3.CircleFourier
open scoped Classical TensorProduct NNReal
noncomputable section
namespace ReciprocalSums.Analysis.TorusEstimates
set_option autoImplicit false
set_option maxHeartbeats 2200000

/-- Count only genuinely long, off-diagonal exceptional pairs.
No lower bound on the width of the first shell is used. -/
theorem long_only (r A : ℕ) (hr : Need r) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ᶠ H : ℕ in atTop,
      ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {D : RationalFilteredNilmanifold L r d} (T : Test D) (η : L →ₗ[ℚ] ℚ),
      T.ComplexityLE (loss r A (power r) H) → T.normBound ≤ 1 → Vert T η →
      ∀ U V j K : ℕ, Real.sqrt (R H) ≤ (K:ℝ) →
      let S := longOffDiagPairs H U V j K
      let p := testScale r A H
      let E := S.filter (fun z => PairFactors T η z.1 z.2 (len H U j z.1 z.2) p ((p+C)^C))
      correlations H U V j (seq T) ≤
        H + (K:ℝ) * (shortPairs H U V j K).card +
          ((S.card:ℝ) * ((2:ℝ)^j * Real.exp (-p)) + (E.card:ℝ) * (2:ℝ)^j) := by
  obtain ⟨C,hC,h⟩ := pair_save r A hr
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with H hx
  intro L _ _ d _ _ _ _ D T η ht hn hv U V j K hk S p E
  let P := fun z : ℕ × ℕ => PairFactors T η z.1 z.2 (len H U j z.1 z.2) p ((p+C)^C)
  refine (correlations_split_three_ways (H:=H) (U:=U) (V:=V) (j:=j) (Lcut:=K)
    (w:=seq T) (fun n _ => unit_bound hn n)).trans (add_le_add le_rfl ?_)
  calc
    _ ≤ ∑ z ∈ S, ((2:ℝ)^j * Real.exp (-p) + if P z then (2:ℝ)^j else 0) := by
      refine sum_le_sum fun z hz => ?_
      have hlen : (len H U j z.1 z.2 : ℝ) ≤ (2:ℝ)^j := by exact_mod_cast len_le_pow H U j z.1 z.2
      have hb : K < len H U j z.1 z.2 := (mem_filter.mp hz).2.2
      by_cases he : P z
      · rw [if_pos he]
        exact ((cross_le hn z.1 z.2 (ReciprocalSums.Analysis.ShortIntervals.left U j) _).trans hlen).trans
          (le_add_of_nonneg_left (by positivity))
      · rw [if_neg he,add_zero]
        exact (hx T η ht hv z.1 z.2 (ReciprocalSums.Analysis.ShortIntervals.left U j) _
          (hk.trans (Nat.cast_le.mpr hb.le)) he).le.trans
          (mul_le_mul_of_nonneg_right hlen (Real.exp_pos _).le)
    _ = _ := by
      rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
end ReciprocalSums.Analysis.TorusEstimates
