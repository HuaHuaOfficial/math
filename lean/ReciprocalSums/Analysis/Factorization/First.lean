import ReciprocalSums.Analysis.Factorization.Symbol
import ReciprocalSums.Analysis.Factorization.Rows
open OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration Module Finset VectorPolynomial ReciprocalSums.JointRecurrence
open scoped Classical TensorProduct
noncomputable section
namespace ReciprocalSums.Analysis.Factorization
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (c : Basis ι ℚ L) (w : ι → ℕ)
    (hf : ∀ j, F.layer j = Submodule.span ℚ (c '' {i | j ≤ w i}))
    (W : LieSubalgebra ℚ F.AssociatedGraded)


theorem initial {k : ℕ}
    (hl : ∀ i, w i < k → F.associatedGradedBasis c w hf i ∈ W)
    (X : Sym F) : Good F c w hf W k X := by
  intro j hj
  let b := (F.associatedGradedBasis c w hf).baseChange ℝ
  let x := basisGradeProjection b w j X.coord
  change x ∈ W.toSubmodule.baseChange ℝ
  rw [← b.sum_repr x]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : w i = j
  · apply Submodule.smul_mem
    unfold b
    rw [Basis.baseChange_apply]
    exact Submodule.tmul_mem_baseChange_of_mem _ (hl i (hi.trans_lt hj))
  · have hz : b.repr x i = 0 := by unfold x; rw [basisGradeProjection_repr,ite_eq_right hi]
    rw [hz,zero_smul]
    exact Submodule.zero_mem _

/-- At the first missing grade every synchronized factorization can
    be used simultaneously with all bounded rows of the annihilator. -/
theorem at_first {k : ℕ} (hs : 1 ≤ s)
    (hl : ∀ i, w i < k → F.associatedGradedBasis c w hf i ∈ W)
    {n : ℕ} {χ : Fin n → F.AssociatedGraded →ₗ[ℚ] ℚ}
    {Q : ℝ} (hrows : Rows (F.associatedGradedBasis c w hf) W.toSubmodule χ Q)
    {T : Unit → ℝ} (hT : ∀ i, 0 < T i) {B : ℝ} {m : ℕ} {X : Sym F}
    (h : F.SymbolFactorizationIn c w hf T X B m W) (i : Fin n) :
    ∃ a : ℤ, |(m:ℝ)*realifyFunctional (χ i)
       (coefficients (poly F c w hf X) (ReciprocalSums.Analysis.VerticalCharacters.atGrade k)) - a| ≤
         m * ((Fintype.card ι:ℝ) * (Real.exp B / monomialScale T (ReciprocalSums.Analysis.VerticalCharacters.atGrade k) * Q)) := by
  obtain ⟨E,P,R,rfl,hE,hR,hP⟩ := h
  exact near_row F c w hf W (χ i) (fun x hx => (hrows.2.2.1 x).mp hx i) hs
    (hrows.2.1 i) hT E P R (initial F c w hf W hl E) (initial F c w hf W hl R) hE hR hP

end ReciprocalSums.Analysis.Factorization
