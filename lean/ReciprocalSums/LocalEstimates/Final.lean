import ReciprocalSums.Analysis.VerticalCharacters.Frozen
import ReciprocalSums.Analysis.BilinearSums.Native
import ReciprocalSums.Analysis.Recurrence.Patch

/-! Pass the actual same-length interval estimate directly to the native
inverse theorem.  In particular no form of GradeRemaining is assumed here. -/
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer ReciprocalSums.Analysis.BilinearSums ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.Analysis.VerticalCharacters Finset Filter ReciprocalSums.MeanValues.Lattice
open scoped Classical TensorProduct BigOperators
noncomputable section
namespace ReciprocalSums.LocalEstimates.Release
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 4400
attribute [local instance] NativeCyclicModel.lie NativeCyclicModel.algebra
  NativeCyclicModel.topology NativeCyclicModel.topologicalAdd
  NativeCyclicModel.continuousSMul NativeCyclicModel.hausdorff

section
variable (hcancel : ∀ (r A C k : ℕ), 1 ≤ k → k ≤ r →
  ∀ᶠ H : ℕ in atTop, ∀ f, ReciprocalSums.Analysis.VerticalCharacters.Realized k (loss r A C H) f →
    ‖pair H (fun n => f (fun _ => n))‖ < cost r A C H / 2)
include hcancel

/-- Only the equal-order instance is used. Resetting normBound to 1
does not change any sampled value, and costs at most one unit in the log. -/
theorem native_at (r A C : ℕ) (hr : 1 ≤ r) :
    ∀ᶠ H : ℕ in atTop, ∀ g ∈ ReciprocalSums.Analysis.BilinearSums.native r (6*H+1) (loss r A C H),
      ‖pair H (against g)‖ < cost r A C H / 2 := by
  let P : Polynomial ℕ := (Polynomial.X + Polynomial.C C)^C + 1
  obtain ⟨J,_,cap⟩ := exists_natPolynomial_eval_budget P
  filter_upwards [hcancel r A J r hr le_rfl,log_eventually 2] with H hsmall hl
  have hbase : 0 ≤ budgetP r A H := le_trans (by norm_num) (price_bound r _ H hl).1
  have hcost : loss r A C H + 1 ≤ loss r A J H := by
    simpa [P,ReciprocalSums.Analysis.InverseTheorem.loss,Polynomial.eval₂_pow] using cap (budgetP r A H) hbase
  intro g hg
  obtain ⟨M⟩ := hg
  have hbound : ∀ x, ‖M.test.observable x‖ ≤ 1 :=
    fun x => (M.test.norm_le x).trans M.norm
  have hf : ReciprocalSums.Analysis.VerticalCharacters.Realized r (loss r A J H) M.test.eval :=
    ⟨M.L,_,_,_,_,_,_,M.dim,M.model,M.test.withUnitBound hbound,rfl,
      (M.test.withUnitBound_complexity hbound M.complexity).mono hcost,
      M.test.withUnitBound_eval hbound⟩
  rw [ReciprocalSums.Analysis.ShortIntervals.link g M.test M.eval]
  apply (hsmall M.test.eval hf).trans_le
  unfold cost
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (by linarith)))
      (by positivity)) (by norm_num)

theorem high : ReciprocalSums.PrimesInNumberFields.HighTail := by
  apply ReciprocalSums.Analysis.InverseTheorem.high_band (fun r => exponent r (ReciprocalSums.Analysis.BilinearSums.native r)) ReciprocalSums.Analysis.BilinearSums.native ReciprocalSums.Analysis.BilinearSums.native_inverse
  intro r hr
  apply ReciprocalSums.Analysis.BilinearSums.to_band (ReciprocalSums.Analysis.BilinearSums.native_bounded r)
  intro A
  filter_upwards [native_at hcancel r A (exponent r (ReciprocalSums.Analysis.BilinearSums.native r)) (need_pos hr)] with H h
  intro g hg
  refine ⟨0,Fin.elim0,by rw [Fin.sum_univ_zero]; exact Real.sqrt_nonneg _,?_⟩
  have hz : approxSum (H:=H) (J:=0) Fin.elim0 = 0 := by funext n; exact Fin.sum_univ_zero _
  rw [hz,sub_zero]
  exact h g hg

theorem full (geo : ReciprocalSums.RecurrenceGap.PatchGap) : ReciprocalSums.IntegerRepresentation.Full :=
  ReciprocalSums.RecurrenceGap.full_patch geo (high hcancel)

theorem five (geo : ReciprocalSums.RecurrenceGap.PatchGap) : ReciprocalSums.IntegerRepresentation.OriginalFive :=
  (full hcancel geo).1
end

end ReciprocalSums.LocalEstimates.Release
end
