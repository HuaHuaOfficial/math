import ReciprocalSums.HigherOrderEstimates.Frozen
import ReciprocalSums.HigherOrderEstimates.Joint

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Module Finset Filter
open ReciprocalSums.CramerModel ReciprocalSums.FourierEstimates ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer ReciprocalSums.Analysis.BilinearSums ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.Analysis.CorrelationEstimates ReciprocalSums.SynchronizedFactors ReciprocalSums.JointRecurrence ReciprocalSums.StrictRecurrence ReciprocalSums.ReturnTimes ReciprocalSums.Analysis.VerticalCharacters ReciprocalSums.Analysis.Factorization
open scoped Classical TensorProduct BigOperators
noncomputable section
namespace ReciprocalSums.Diophantine.High
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5200

/-- Budget of physical orbit descent; the exponent is a function of the
degree alone. -/
def dropExponent (s : ℕ) := Classical.choose (controlled_frozen s)

theorem actual_price (r A c t : ℕ) :
    ∃ u : ℕ, 2 ≤ u ∧ c ≤ u ∧ ∀ᶠ H : ℕ in atTop,
      Real.exp (loss r A u H) ≤ (H:ℝ) ∧
      ∀ s : ℕ, s ≤ r → (ReciprocalSums.Analysis.Factorization.envelope r A t H + (dropExponent s:ℝ))^dropExponent s ≤ loss r A u H := by
  let K := (range (r+1)).sup dropExponent
  let X : Polynomial ℕ := Polynomial.X
  let P := (X + Polynomial.C (ReciprocalSums.Analysis.ShortIntervals.power r))^ReciprocalSums.Analysis.ShortIntervals.power r
  let Y := (2*P + 2 + Polynomial.C t)^t
  obtain ⟨b,hb,he⟩ := exists_natPolynomial_eval_budget ((Y + Polynomial.C K)^K)
  let u := max b c
  refine ⟨u,hb.trans (le_max_left _ _),le_max_right _ _,?_⟩
  filter_upwards [ReciprocalSums.MeanValues.Lattice.log_eventually 2,scale_bounds r A t,loss_small r A u,
    ReciprocalSums.Analysis.InverseTheorem.R_eight,ReciprocalSums.Analysis.InverseTheorem.dominates 0 1] with H hl hs hu h8 hd
  have hR : 1 ≤ ReciprocalSums.Analysis.InverseTheorem.R H := by simpa using hd
  have hH : ReciprocalSums.Analysis.InverseTheorem.R H ≤ (H:ℝ) :=
    (le_self_pow₀ hR (by decide : (8:ℕ) ≠ 0)).trans h8
  have hwidth : 0 ≤ width H := by
    exact Real.one_le_exp_iff.mp hR
  refine ⟨(Real.exp_le_exp.mpr (show loss r A u H ≤ width H by linarith)).trans hH,?_⟩
  intro s hsr
  have htest : 0 ≤ testScale r A H := by linarith [hs.1]
  have hp : 0 ≤ ReciprocalSums.Analysis.Factorization.envelope r A t H := by unfold ReciprocalSums.Analysis.Factorization.envelope; positivity
  have hK : dropExponent s ≤ K :=
    Finset.le_sup (f := dropExponent) (mem_range.mpr (by omega : s < r+1))
  have hcost : 1 ≤ dropExponent s := Nat.le_trans (by decide : 1 ≤ 2)
    (Classical.choose_spec (controlled_frozen s)).1
  have hbase : 0 ≤ budgetP r A H := le_trans (by norm_num) (ReciprocalSums.CyclicTransfer.price_bound r _ H hl).1
  apply (shifted_power_self_mono hp hcost hK).trans
  apply le_trans _ (show loss r A b H ≤ loss r A u H from
    shifted_power_self_mono hbase (by omega : 1 ≤ b) (le_max_left _ _))
  simpa [X,P,Y,ReciprocalSums.Analysis.Factorization.envelope,testScale,ReciprocalSums.Analysis.InverseTheorem.loss,Polynomial.eval₂_pow] using he (budgetP r A H) hbase

/-- No cyclicity, no new witnesses, no hidden model hypotheses: the original
GradeI/GradeII disjunction and verticality suffice for one genuine degree
drop, with the same cost exponent for every original k ≤ r. -/
theorem joint_frozen (r A C : ℕ) :
    ∃ u : ℕ, 2 ≤ u ∧ C ≤ u ∧ ∀ᶠ H : ℕ in atTop,
      let L := loss r A C H
      ∀ (k : ℕ) (hk : 2 ≤ k), k ≤ r →
      ∀ {V : Type} [LieRing V] [LieAlgebra ℚ V] {d : ℕ}
        [TopologicalSpace (ℝ ⊗[ℚ] V)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] V)]
        [ContinuousSMul ℝ (ℝ ⊗[ℚ] V)] [T2Space (ℝ ⊗[ℚ] V)]
        {D : RationalFilteredNilmanifold V k d} (T : Test D)
        (ω : Fin d → ℕ)
        (hf : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
        (η : V →ₗ[ℚ] ℚ),
        T.ComplexityLE L → T.normBound ≤ 1 → Vert T η →
        (GradeI T ω hf η H ((L + (lockedExp k hk : ℝ))^lockedExp k hk) ∨
         GradeII T η (2*L+2) H ((L + (lockedExp k hk : ℝ))^lockedExp k hk)) →
        Frozen (k-1) H (loss r A u H) T.eval := by
  obtain ⟨t,hjoint⟩ := joint_controlled r A C
  obtain ⟨u,hu,hcu,hprice⟩ := actual_price r A C t
  refine ⟨u,hu,hcu,?_⟩
  filter_upwards [hjoint,hprice] with H hcontrol hbudget
  intro L k hk hkr
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  intro V _ _ d _ _ _ _ D T ω hf η hc hn hv hg
  obtain ⟨hl,htrue⟩ := hcontrol.2 (s+1) hk hkr T ω hf η hc hg
  have hcap (x) : ‖T.observable x‖ ≤ 1 := (T.norm_le x).trans (by exact_mod_cast hn)
  have hcost := hbudget.2 s (by omega)
  have hH := (Real.exp_le_exp.mpr hcost).trans hbudget.1
  have out := (Classical.choose_spec (controlled_frozen s)).2 T ω hf η hv hcap hcontrol.1
    (hc.mono hl) hH htrue
  exact out.mono hcost

end ReciprocalSums.Diophantine.High
end
