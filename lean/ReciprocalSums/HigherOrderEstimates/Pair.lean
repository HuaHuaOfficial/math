import ReciprocalSums.HigherOrderEstimates.Height

open OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration OAI.Erdos3.RationalFilteredNilmanifold
open Module Finset VectorPolynomial ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.JointRecurrence ReciprocalSums.Analysis.VerticalCharacters
open scoped Classical TensorProduct BigOperators Matrix
noncomputable section
namespace ReciprocalSums.Diophantine.High
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 4800

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {D : RationalFilteredNilmanifold L s d}
  (w : Fin d → ℕ)
  (hf : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
  {ι : Type} [Fintype ι] (c : Basis ι ℚ (Fin 2 → L)) (ν : ι → ℕ)
  (hc : ∀ j, (pairF D).layer j = Submodule.span ℚ (c '' {i | j ≤ ν i}))


include w hf in
theorem axis_cross (x y : D.filtration.AssociatedGraded) :
    ⁅axis D 0 x,axis D 1 y⁆ = 0 := by
  let b := D.filtration.associatedGradedBasis D.basis w hf
  have h (i j : Fin d) : ⁅axis D 0 (b i),axis D 1 (b j)⁆ = 0 := by
    unfold b axis
    rw [← D.filtration.associatedGradedPieceMap_basis D.basis w hf (w i) i le_rfl rfl,
      ← D.filtration.associatedGradedPieceMap_basis D.basis w hf (w j) j le_rfl rfl,
      D.filtration.associatedGradedMap_piece, D.filtration.associatedGradedMap_piece,
      (pairF D).associatedGradedPieceMap_lie, (pairF D).associatedGradedPieceMap_eq_zero_iff]
    change ⁅(Pi.single 0 (D.basis i) : Fin 2 → L),
      (Pi.single 1 (D.basis j) : Fin 2 → L)⁆ ∈ (pairF D).layer (w i + w j + 1)
    have hz : ⁅(Pi.single 0 (D.basis i) : Fin 2 → L),
        (Pi.single 1 (D.basis j) : Fin 2 → L)⁆ = 0 := by
      funext t
      change ⁅(Pi.single 0 (D.basis i) : Fin 2 → L) t,
        (Pi.single 1 (D.basis j) : Fin 2 → L) t⁆ = 0
      fin_cases t <;> simp
    rw [hz]; exact Submodule.zero_mem _
  rw [← b.sum_repr x, ← b.sum_repr y]
  simp only [map_sum, map_smul, sum_lie, lie_sum, smul_lie, lie_smul, h, smul_zero, sum_const_zero]

/-- A multiplicative lift to both dilated axes. The adapted basis of the
pair need not be the product basis; the images commute in the graded Lie
algebra because the maps originate on disjoint factors. -/
def joined (w : Fin d → ℕ)
    (hf : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
    (z : ℕ × ℕ) :
    D.filtration.AssociatedGraded →ₗ⁅ℚ⁆ (pairF D).AssociatedGraded :=
  let a := D.filtration.polynomialSymbolDilation (fun _ : Unit => 1) (z.1:ℚ)
  let b := D.filtration.polynomialSymbolDilation (fun _ : Unit => 1) (z.2:ℚ)
  { toLinearMap := ((axis D 0).comp a).toLinearMap + ((axis D 1).comp b).toLinearMap
    map_lie' := by
      intro x y
      change axis D 0 (a ⁅x,y⁆) + axis D 1 (b ⁅x,y⁆) =
        ⁅axis D 0 (a x) + axis D 1 (b x),axis D 0 (a y) + axis D 1 (b y)⁆
      have h : ⁅axis D 1 (b x),axis D 0 (a y)⁆ = 0 := by
        rw [← lie_skew, axis_cross w hf, neg_zero]
      rw [LieHom.map_lie,LieHom.map_lie,LieHom.map_lie,LieHom.map_lie,
        add_lie,lie_add,lie_add,axis_cross w hf,h,add_zero,zero_add] }

def paired (z : ℕ × ℕ) : Sym D.filtration →* Sym (pairF D) :=
  NilpotentLieBCHGroup.realificationMap
    (hnil := D.filtration.polynomialSymbol_lowerCentralSeries_eq_bot (fun _ : Unit => 1))
    (hM := (pairF D).polynomialSymbol_lowerCentralSeries_eq_bot (fun _ : Unit => 1))
    (joined w hf z)

theorem paired_coord (z : ℕ × ℕ) (X : Sym D.filtration) :
    (paired w hf z X).coord =
      realificationLieHom (axis D 0)
        (D.filtration.realPolynomialSymbolDilation (fun _ : Unit => 1) (z.1:ℚ) X.coord) +
      realificationLieHom (axis D 1)
        (D.filtration.realPolynomialSymbolDilation (fun _ : Unit => 1) (z.2:ℚ) X.coord) := by
  rw [paired,NilpotentLieBCHGroup.realificationMap_coord]
  generalize X.coord = x
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    rw [realificationLieHom_tmul,D.filtration.realPolynomialSymbolDilation_tmul,
      D.filtration.realPolynomialSymbolDilation_tmul,realificationLieHom_tmul,
      realificationLieHom_tmul,← TensorProduct.tmul_add]
    rfl
  | add x y hx hy =>
    simp only [map_add,hx,hy]
    abel

omit [Fintype ι] in
theorem axis_coeff (t : Fin 2) (x : D.filtration.RealPolynomialSymbol (fun _ : Unit => 1))
    (α : Unit →₀ ℕ) :
    coefficients ((pairF D).realGradedSymbolPolynomial c ν hc (fun _ : Unit => 1)
      (realificationLieHom (axis D t) x)) α =
    realificationLieHom (axis D t) (coefficients (D.filtration.realGradedSymbolPolynomial
      D.basis w hf (fun _ : Unit => 1) x) α) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    rw [realificationLieHom_tmul, (pairF D).realGradedSymbolPolynomial_coefficient_tmul,
      D.filtration.realGradedSymbolPolynomial_coefficient_tmul, realificationLieHom_tmul]
    exact congrArg (fun y => a ⊗ₜ[ℚ] y)
      (D.filtration.gradedSymbolPolynomial_filteredMap_coefficient (pairF D) D.basis w hf c ν hc
        (liePiSingle (M := fun _ : Fin 2 => L) t) (axis_filtered D t) (fun _ : Unit => 1) x α)
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

theorem paired_coeff (z : ℕ × ℕ) (X : Sym D.filtration) (k : ℕ) :
    coefficients (poly (pairF D) c ν hc (paired w hf z X)) (atGrade k) =
      (z.1:ℝ)^k • realificationLieHom (axis D 0)
        (coefficients (poly D.filtration D.basis w hf X) (atGrade k)) +
      (z.2:ℝ)^k • realificationLieHom (axis D 1)
        (coefficients (poly D.filtration D.basis w hf X) (atGrade k)) := by
  unfold poly
  rw [paired_coord,map_add,map_add,Finsupp.add_apply,axis_coeff w hf,axis_coeff w hf,
    D.filtration.realGradedSymbolPolynomial_dilation_coefficient,
    D.filtration.realGradedSymbolPolynomial_dilation_coefficient,map_smul,map_smul]
  simp [atGrade,Finsupp.weight_single]

theorem paired_good {W : LieSubalgebra ℚ (pairF D).AssociatedGraded}
    (z : ℕ × ℕ) {X : Sym D.filtration} {k : ℕ}
    (h : ReciprocalSums.Analysis.Factorization.Good D.filtration D.basis w hf (pull D W) k X) :
    ReciprocalSums.Analysis.Factorization.Good (pairF D) c ν hc W k (paired w hf z X) := by
  intro i hi
  rw [← ReciprocalSums.Analysis.Factorization.grade_eq,paired_coeff w hf,ReciprocalSums.Analysis.Factorization.grade_eq]
  have hw := (pull_real W _).mp (h i hi)
  exact (realificationLieSubalgebra W).add_mem
    ((realificationLieSubalgebra W).smul_mem _ (hw 0))
    ((realificationLieSubalgebra W).smul_mem _ (hw 1))

theorem paired_row (z : ℕ × ℕ) (X : Sym D.filtration) (k : ℕ)
    (ψ : (pairF D).AssociatedGraded →ₗ[ℚ] ℚ) :
    let v := coefficients (poly D.filtration D.basis w hf X) (atGrade k)
    realifyFunctional ψ (coefficients (poly (pairF D) c ν hc (paired w hf z X)) (atGrade k)) =
      realifyFunctional (ReciprocalSums.FactorizationKernel.slice w hf c ν hc ψ k 0) v * (z.1:ℝ)^k +
      realifyFunctional (ReciprocalSums.FactorizationKernel.slice w hf c ν hc ψ k 1) v * (z.2:ℝ)^k := by
  dsimp only
  rw [paired_coeff w hf, map_add, map_smul, map_smul, slice_real, slice_real,
    ReciprocalSums.Analysis.Factorization.grade_eq, ReciprocalSums.Analysis.Factorization.proj_id]
  simp only [smul_eq_mul]
  ring

end ReciprocalSums.Diophantine.High
