import ReciprocalSums.Analysis.ShortIntervals.Count
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer ReciprocalSums.Analysis.BilinearSums Finset Filter ReciprocalSums.MeanValues.Lattice
open scoped Classical TensorProduct BigOperators
noncomputable section
namespace ReciprocalSums.Analysis.ShortIntervals
set_option autoImplicit false
set_option maxHeartbeats 1600000

def testScale (r A H : ℕ) := 2 * loss r A (power r) H + 2

theorem scale_bounds (r A c : ℕ) :
    ∀ᶠ H : ℕ in atTop, 2 ≤ testScale r A H ∧ loss r A (power r) H ≤ testScale r A H ∧
      Real.exp ((testScale r A H + (c:ℝ))^c) ≤ Real.sqrt (R H) := by
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨D,hD,hpoly⟩ := exists_natPolynomial_eval_budget
    ((2*(X + Polynomial.C (power r)) ^ (power r) + 2 + Polynomial.C c) ^ c)
  filter_upwards [loss_small r A D, log_eventually 2] with H hh hl
  have ht : 0 ≤ budgetP r A H := le_trans (by norm_num) (price_bound r _ H hl).1
  have hw : 0 ≤ ReciprocalSums.Analysis.InverseTheorem.loss r A (power r) H := by unfold ReciprocalSums.Analysis.InverseTheorem.loss; positivity
  refine ⟨by unfold testScale;linarith,by unfold testScale;linarith,?_⟩
  have he : (testScale r A H + (c:ℝ))^c ≤ loss r A D H := by
    simpa [X,testScale,ReciprocalSums.Analysis.InverseTheorem.loss,Polynomial.eval₂_pow] using hpoly (budgetP r A H) ht
  apply Real.le_sqrt_of_sq_le
  rw [sq,←Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

theorem pair_save (r A : ℕ) (hr : Need r) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ᶠ H : ℕ in atTop,
      ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {D : RationalFilteredNilmanifold L r d} (T : Test D) (η : L →ₗ[ℚ] ℚ),
      T.ComplexityLE (loss r A (power r) H) → Vert T η →
      ∀ a b l h : ℕ, Real.sqrt (R H) ≤ (h:ℝ) →
      ¬ PairFactors T η a b h (testScale r A H) ((testScale r A H+C)^C) →
      ‖cross T a b l h‖ < (h:ℝ)*Real.exp (-(testScale r A H)) := by
  obtain ⟨C,hC,step⟩ := large_pair r (order_ge hr)
  refine ⟨C,hC,?_⟩
  filter_upwards [scale_bounds r A C] with H hx
  intro L _ _ d _ _ _ _ D T η ht hv a b l h hl hno
  exact lt_of_not_ge fun hhi => hno (step T η hx.1 (ht.mono hx.2.1) hv a b l h
    (hx.2.2.trans hl) hhi)

theorem prefix_save (r A : ℕ) (hr : Need r) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ᶠ H : ℕ in atTop,
      ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {D : RationalFilteredNilmanifold L r d} (T : Test D) (ω : Fin d → ℕ)
      (hf : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
      (η : L →ₗ[ℚ] ℚ), T.ComplexityLE (loss r A (power r) H) →
      (∀ i, rationalLogHeight (η (D.basis i)) ≤ loss r A (power r) H) → Vert T η →
      ∀ a l h : ℕ, Real.sqrt (R H) ≤ (h:ℝ) →
      ¬ Factors T ω hf η a h ((testScale r A H+C)^C) →
      ‖∑ n ∈ Ioc l (l+h), seq T (a*n)‖ < (h:ℝ)*Real.exp (-(testScale r A H)) := by
  obtain ⟨C,hC,step⟩ := exists_translated_step_drop.{0,0} r (ReciprocalSums.Analysis.BilinearSums.need_pos hr)
  refine ⟨C,hC,?_⟩
  filter_upwards [scale_bounds r A C] with H hx
  intro L _ _ d _ _ _ _ D T ω hf η ht hη hv a l h hl hno
  exact lt_of_not_ge fun hhi => hno (large_dilate step T ω hf η
    ((by norm_num : (1:ℝ) ≤ 2).trans hx.1) (ht.mono hx.2.1)
    (fun i => (hη i).trans hx.2.1) hv a l h (hx.2.2.trans hl) hhi)
end ReciprocalSums.Analysis.ShortIntervals
