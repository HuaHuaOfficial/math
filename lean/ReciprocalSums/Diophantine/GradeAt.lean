import ReciprocalSums.Diophantine.SparseAt
import ReciprocalSums.Analysis.Recurrence.Locked
open ReciprocalSums.Analysis.CorrelationEstimates ReciprocalSums.Analysis.Nilmanifolds
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open ReciprocalSums.FourierEstimates ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer ReciprocalSums.Analysis.BilinearSums ReciprocalSums.Analysis.ShortIntervals Finset Filter ReciprocalSums.CramerModel ReciprocalSums.MeanValues.Lattice
open scoped Classical TensorProduct BigOperators
noncomputable section
namespace ReciprocalSums.SynchronizedFactors
set_option autoImplicit false
set_option maxHeartbeats 3200000
attribute [local instance] NativeCyclicModel.lie NativeCyclicModel.algebra
  NativeCyclicModel.topology NativeCyclicModel.topologicalAdd
  NativeCyclicModel.continuousSMul NativeCyclicModel.hausdorff
open ReciprocalSums.JointRecurrence

/-- Arbitrary fixed power C, same test, no cyclicity or inverse theorem input. -/
theorem grade_at (r A C : ℕ) (hC1 : 1 ≤ C) :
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
      (∃ x ∈ D.filtration.layer k, η x ≠ 0) →
      cost r A C H / 2 ≤ ‖pair H (seq T)‖ →
      let B := (loss r A C H + (lockedExp k hk2 : ℝ)) ^ lockedExp k hk2
      GradeI T ω hf η H B ∨ GradeII T η (2 * loss r A C H + 2) H B := by
  filter_upwards [strict_sparse_at r A C, log_eventually 3, eventually_ge_atTop 2] with H hsp hlog3 hH2
  intro k hk2 hkr L _ _ d _ _ _ _ D T ω hf η hT hnorm hη hv hne hbig B
  have hdense : StrictDense T ω hf η (loss r A C H) (stepIexp k hk2) (strictStepIIexp k hk2) H := by
    by_contra hs
    exact (not_lt_of_ge hbig) (hsp k hk2 hkr T ω hf η hT hnorm hη hv hs)
  have hLv0 : 0 ≤ loss r A C H := (Nat.cast_nonneg (α:=ℝ) d).trans hT.1.1
  have hlog_exp : 3 * Real.log H ≤ Real.exp (loss r A C H + 2) := by
    have hbudget_ge : Real.log (Real.log H) ≤ budgetP r A H := by
      unfold budgetP ReciprocalSums.CyclicTransfer.price
      have he : 1 ≤ expense r := expense_one r
      have hl : 1 ≤ Real.log H := by linarith
      refine le_add_of_nonneg_of_le (by norm_num) (Real.log_le_log (by linarith) ?_)
      have h1 : Real.log H ≤ Real.log H ^ (A + 2 ^ (r + 1)) :=
        le_self_pow₀ hl (by positivity)
      have h2 : 1 ≤ (Real.log H ^ 9) ^ 2 ^ (r + 1) := one_le_pow₀ (one_le_pow₀ hl)
      have h3 : Real.log H ≤ (Real.log H ^ 9) ^ 2 ^ (r + 1) * Real.log H ^ (A + 2 ^ (r + 1)) := by
        calc
          Real.log H = 1 * Real.log H := (one_mul _).symm
          _ ≤ (Real.log H ^ 9) ^ 2 ^ (r + 1) * Real.log H ^ (A + 2 ^ (r + 1)) :=
            mul_le_mul h2 h1 (by linarith) (by positivity)
      nlinarith
    have hloss_ge : Real.log (Real.log H) ≤ loss r A C H := by
      unfold ReciprocalSums.Analysis.InverseTheorem.loss
      have hlog_nn : 0 ≤ Real.log (Real.log H) := Real.log_nonneg (by linarith : 1 ≤ Real.log H)
      have h1 : 1 ≤ budgetP r A H + (C : ℝ) := by
        linarith [(show (1 : ℝ) ≤ (C : ℝ) by exact_mod_cast hC1)]
      exact (by linarith : Real.log (Real.log H) ≤ budgetP r A H + (C : ℝ)).trans
        (le_self_pow₀ h1 (by omega))
    have h3e : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    rw [Real.exp_add]
    calc
      3 * Real.log H = Real.log H * 3 := by ring
      _ ≤ Real.exp (loss r A C H) * Real.exp 2 := by
        gcongr
        have := Real.exp_le_exp.mpr hloss_ge
        rwa [Real.exp_log (by linarith)] at this
  rcases hdense with hd1 | hd2
  · obtain ⟨_, hs1⟩ := Nat.find_spec (sync_typeI k hk2)
    let K1 := Nat.find (sync_typeI k hk2)
    have hK1_le : (K1 : ℝ) ≤ (lockedExp k hk2 : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
    have hB_le : (loss r A C H + (K1 : ℝ)) ^ K1 ≤
        (loss r A C H + (lockedExp k hk2 : ℝ)) ^ lockedExp k hk2 := by
      have hK1_2 : (2 : ℝ) ≤ (K1 : ℝ) := Nat.cast_le.mpr (Nat.find_spec (sync_typeI k hk2)).1
      exact (pow_le_pow_left₀ (by linarith) (by linarith) _).trans
        (pow_le_pow_right₀ (by linarith) (le_max_left _ _))
    exact Or.inl <| ReciprocalSums.JointRecurrence.from_I T ω hf η hne (SyncTypeI.mono (by omega) hB_le
      (hs1 T ω hf η (by omega) hLv0 hlog_exp hT hd1))
  · obtain ⟨j, hj, hsm, hne_j, hcard⟩ := hd2
    obtain ⟨_, hs2⟩ := Nat.find_spec (sync_locked k hk2)
    let K2 := Nat.find (sync_locked k hk2)
    have hK2_le : (K2 : ℝ) ≤ (lockedExp k hk2 : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    have hB_le : (loss r A C H + (K2 : ℝ)) ^ K2 ≤
        (loss r A C H + (lockedExp k hk2 : ℝ)) ^ lockedExp k hk2 := by
      have hK2_2 : (2 : ℝ) ≤ (K2 : ℝ) := Nat.cast_le.mpr (Nat.find_spec (sync_locked k hk2)).1
      exact (pow_le_pow_left₀ (by linarith) (by linarith) _).trans
        (pow_le_pow_right₀ (by linarith) (le_max_right _ _))
    exact Or.inr <| ReciprocalSums.JointRecurrence.from_II T η hne (LockedTypeII.mono hB_le
      (hs2 T η (by omega) hLv0 hT
        (Nat.lt_succ_iff.mp (mem_range.mp hj)) hsm hne_j hcard))

end ReciprocalSums.SynchronizedFactors
end
