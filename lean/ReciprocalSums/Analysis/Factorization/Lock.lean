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


theorem good_next {k : ℕ} (x : Sym F) (hx : Good F c w hf W k x)
    (h : coefficients (poly F c w hf x) (ReciprocalSums.Analysis.VerticalCharacters.atGrade k) ∈ realificationLieSubalgebra W) :
    Good F c w hf W (k+1) x := by
  intro i hi
  by_cases e : i=k
  · subst i
    rwa [←grade_eq F c w hf x k]
  exact hx i (by omega)

/-- Recover separate membership of the slow and rational coefficients
    from membership of the corrected product and the numerical bound. -/
theorem advance {n k : ℕ} {χ : Fin n → F.AssociatedGraded →ₗ[ℚ] ℚ}
    (hs : 1 ≤ s) {Q : ℝ} (hrows : Rows (F.associatedGradedBasis c w hf) W.toSubmodule χ Q)
    {T : Unit → ℝ} (hT : ∀ i, 0 < T i) {B : ℝ} {m : ℕ} (hm : 0 < m)
    (E P R : Sym F) (he : Good F c w hf W k E) (hr : Good F c w hf W k R)
    (hE : F.SymbolSlowBound c w hf (fun _ => 1) T (Real.exp B) E)
    (hR : F.SymbolRationalGrid c w hf (fun _ => 1) m R)
    (hP : P.coord ∈ realificationLieSubalgebra
      (F.symbolPointwiseSubalgebra c w hf (fun _ : Unit => 1) W))
    (hX : coefficients (poly F c w hf (E*P*R)) (ReciprocalSums.Analysis.VerticalCharacters.atGrade k) ∈ realificationLieSubalgebra W)
    (hsmall : (m:ℝ) * (Fintype.card ι * (Real.exp B / monomialScale T (ReciprocalSums.Analysis.VerticalCharacters.atGrade k) * Q)) < 1) :
    Good F c w hf W (k+1) E ∧ Good F c w hf W (k+1) R := by
  obtain ⟨_,hi,hq,hsep⟩ := hrows
  let α := ReciprocalSums.Analysis.VerticalCharacters.atGrade k
  let e := coefficients (poly F c w hf E) α
  let r := coefficients (poly F c w hf R) α
  have hadd : e + r ∈ W.toSubmodule.baseChange ℝ := by
    apply (hsep _).mpr
    intro i
    rw [map_add,←factor F c w hf W (χ i) (fun x hx => (hq x).mp hx i) hs E P R he hr hP]
    exact (hsep _).mp hX i
  have ha := fun i => pieces F c w hf (χ i) (hi i) hT E R hE hR α
  obtain ⟨a,b⟩ := ReciprocalSums.Analysis.VerticalCharacters.lock_family (W.toSubmodule.baseChange ℝ) (fun i => realifyFunctional (χ i))
    hsep hadd hm (fun i => (ha i).1) (fun i => (ha i).2.trans_lt hsmall)
  exact ⟨good_next F c w hf W E he a,good_next F c w hf W R hr b⟩

end ReciprocalSums.Analysis.Factorization
