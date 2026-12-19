import ReciprocalSums.Analysis.Factorization.Sync
open ReciprocalSums.Analysis.CorrelationEstimates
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

/- The high-step and low-step consumers are extracted from StepOne25
and Exception25 so that geometric hypotheses are not used for HighTail. -/
theorem high_of_step (h : HighStepInput) : ReciprocalSums.PrimesInNumberFields.HighTail := by
  have hl : ReciprocalSums.Analysis.BilinearSums.LocalInput reducedVertical := by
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
  exact high_band (fun r => exponent r (reducedVertical r)) reducedVertical
    (fun r hr => (exponent_spec (reducedVertical_inverse r (need_pos hr))).2)
    (fun r hr => to_band (reducedVertical_bounded r) (hl r hr))

theorem high_locked (h : LockedRemaining) : ReciprocalSums.PrimesInNumberFields.HighTail := by
  have h' := locked_to_genuine h
  apply high_of_step
  intro r hr A
  filter_upwards [h' r hr A, strict_sparse r hr A] with H hrem hsp
  intro g ho ⟨k, hk2, hkr, M, ω, η, hf, hη, hv, hint, hne⟩
  by_cases hd : StrictDense M.test ω hf η
      (loss r A (exponent r (reducedVertical r)) H) (stepIexp k hk2) (strictStepIIexp k hk2) H
  · exact hrem k hk2 hkr g M ω hf η hη hv hint hne ho hd
  · rw [link g M.test M.eval]
    exact hsp k hk2 hkr M.test ω hf η M.complexity M.norm hη hv hd


theorem high_sync (h : ReciprocalSums.Analysis.CorrelationEstimates.SyncRemaining) : ReciprocalSums.PrimesInNumberFields.HighTail := by
  apply high_of_step
  have h' : GenuineRemaining := by
    intro r hr A
    let C := exponent r (reducedVertical r)
    filter_upwards [h r hr A, log_eventually 3, eventually_ge_atTop 2] with H hrem hlog3 hH2
    intro k hk2 hkr g M ω hf η hη hv hint hne ho hdense
    have hLv0 : 0 ≤ loss r A C H := by
      have : (M.dim : ℝ) ≤ loss r A C H := M.complexity.1.1
      exact (Nat.cast_nonneg _).trans this
    have hlog_exp : 3 * Real.log H ≤ Real.exp (loss r A C H + 2) := by
      have hbudget_ge : Real.log (Real.log H) ≤ budgetP r A H := by
        unfold budgetP price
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
        have hC1 : 1 ≤ C := by
          dsimp [C, exponent]
          obtain ⟨D, hD, hinv⟩ := reducedVertical_inverse r (ReciprocalSums.Analysis.BilinearSums.need_pos hr)
          have hex : ∃ c, 2 ≤ c ∧ Inverse r c (reducedVertical r) := ⟨D, hD, hinv⟩
          rw [dite_eq_left hex]
          have := (Nat.find_spec hex).1
          omega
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
    exact hrem k hk2 hkr g M ω hf η hη hv hint hne ho <| by
      rcases hdense with hd1 | hd2
      · obtain ⟨_, hs1⟩ := Nat.find_spec (sync_typeI k hk2)
        let K1 := Nat.find (sync_typeI k hk2)
        have hK1_le : (K1 : ℝ) ≤ (syncExp k hk2 : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
        have hB_le : (loss r A C H + (K1 : ℝ)) ^ K1 ≤
            (loss r A C H + (syncExp k hk2 : ℝ)) ^ syncExp k hk2 := by
          have hK1_2 : (2 : ℝ) ≤ (K1 : ℝ) := Nat.cast_le.mpr (Nat.find_spec (sync_typeI k hk2)).1
          exact (pow_le_pow_left₀ (by linarith) (by linarith) _).trans
            (pow_le_pow_right₀ (by linarith) (le_max_left _ _))
        exact Or.inl (SyncTypeI.mono (by omega) hB_le
          (hs1 M.test ω hf η (by omega) hLv0 hlog_exp M.complexity hd1))
      · obtain ⟨j, hj, hsm, hne_j, hcard⟩ := hd2
        obtain ⟨_, hs2⟩ := Nat.find_spec (sync_typeII k hk2)
        let K2 := Nat.find (sync_typeII k hk2)
        have hK2_le : (K2 : ℝ) ≤ (syncExp k hk2 : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
        have hB_le : (loss r A C H + (K2 : ℝ)) ^ K2 ≤
            (loss r A C H + (syncExp k hk2 : ℝ)) ^ syncExp k hk2 := by
          have hK2_2 : (2 : ℝ) ≤ (K2 : ℝ) := Nat.cast_le.mpr (Nat.find_spec (sync_typeII k hk2)).1
          exact (pow_le_pow_left₀ (by linarith) (by linarith) _).trans
            (pow_le_pow_right₀ (by linarith) (le_max_right _ _))
        exact Or.inr (SyncTypeII.mono hB_le
          (hs2 M.test η (by omega) hLv0 M.complexity
            (Nat.lt_succ_iff.mp (mem_range.mp hj)) hsm hne_j hcard))

  intro r hr A
  filter_upwards [h' r hr A, sparse_saving r hr A] with H hrem hsp
  intro g ho ⟨k, hk2, hkr, M, ω, η, hf, hη, hv, hint, hne⟩
  by_cases hd : DenseFactorization M.test ω hf η
      (loss r A (exponent r (reducedVertical r)) H) (stepIexp k hk2) (stepIIexp k hk2) H
  · exact hrem k hk2 hkr g M ω hf η hη hv hint hne ho hd
  · rw [link g M.test M.eval]
    exact hsp k hk2 hkr M.test ω hf η M.complexity M.norm hη hv hd


end ReciprocalSums.SynchronizedFactors
