import ReciprocalSums.HigherOrderEstimates.Align

open OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration OAI.Erdos3.RationalFilteredNilmanifold
open Module Finset VectorPolynomial ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.JointRecurrence ReciprocalSums.Analysis.VerticalCharacters
open scoped Classical TensorProduct BigOperators Matrix
noncomputable section
namespace ReciprocalSums.Diophantine.High
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4800

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {D : RationalFilteredNilmanifold L s d}
  (w : Fin d → ℕ)
  (hf : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
  {ι : Type} [Fintype ι] (c : Basis ι ℚ (Fin 2 → L)) (ν : ι → ℕ)
  (hc : ∀ j, (pairF D).layer j = Submodule.span ℚ (c '' {i | j ≤ ν i}))

def sliceCost (B : ℝ) (n : ℕ) : ℝ := ((max B (n:ℝ) + 2)^8 + 2)^4

/-- The hypothesis controls the forward basis change. The axis coefficients need
the inverse matrix, and cannot be estimated by reusing the forward bound. -/
theorem axis_height {B : ℝ}
    (he : ∀ i j, rationalLogHeight
      ((productFinBasis (fun _ : Fin 2 => D)).repr (c i) j) ≤ B)
    (t : Fin 2) (i : Fin d) (j : ι) :
    rationalLogHeight (c.repr (Pi.single t (D.basis i)) j) ≤
      (max B (Fintype.card ι:ℝ) + 2)^5 := by
  let e := productFinBasis (fun _ : Fin 2 => D)
  let a := Fintype.equivFin (Σ _ : Fin 2, Fin d) ⟨t,i⟩
  have ea : e a = Pi.single t (D.basis i) := by
    unfold e a productFinBasis
    rw [Basis.reindex_apply,Equiv.symm_apply_apply,Pi.basis_apply]
  let p := max B (Fintype.card ι:ℝ)
  let H := ⌊Real.exp p⌋₊
  have hn : (Fintype.card ι:ℝ) ≤ p := le_max_right _ _
  have hp : 0 ≤ p := (Nat.cast_nonneg _).trans hn
  have hH : 1 ≤ H := Nat.le_floor (by simpa using Real.one_le_exp hp)
  have hbase (i j) : RationalHeightLE (e.repr (c i) j) H := by
    obtain ⟨hx,hy⟩ := (rationalLogHeight_le_iff _ _).mp
      ((he i j).trans (show B ≤ p from le_max_left _ _))
    exact ⟨Nat.le_floor hx,Nat.le_floor hy⟩
  rw [←ea]
  exact rationalLogHeight_le_of_height (inverse_basis_entries_height e c hH hbase a j)
    (rationalSolveHeight_le_budget (Fintype.card ι) H hp hn (Nat.floor_le (Real.exp_pos _).le))

theorem slices_height {B : ℝ}
    (he : ∀ i j, rationalLogHeight
      ((productFinBasis (fun _ : Fin 2 => D)).repr (c i) j) ≤ B)
    {r : ℕ} {W : LieSubalgebra ℚ (pairF D).AssociatedGraded}
    {χ : Fin r → (pairF D).AssociatedGraded →ₗ[ℚ] ℚ}
    (hrows : ReciprocalSums.Analysis.Factorization.Rows ((pairF D).associatedGradedBasis c ν hc)
      W.toSubmodule χ (height B (Fintype.card ι)))
    (k : ℕ) (a : Fin r × Fin 2) (j : Fin d) :
    rationalLogHeight
      (ReciprocalSums.FactorizationKernel.slice w hf c ν hc (χ a.1) k a.2
        (D.filtration.associatedGradedBasis D.basis w hf j)) ≤
      sliceCost B (Fintype.card ι) := by
  let p := max B (Fintype.card ι:ℝ)
  have hn : (Fintype.card ι:ℝ) ≤ p := le_max_right _ _
  have hp : 0 ≤ p := (Nat.cast_nonneg _).trans hn
  have h8 : 0 ≤ (p+2)^8 := by positivity
  have h5 : (p+2)^5 ≤ (p+2)^8 := pow_le_pow_right₀ (by linarith : 1 ≤ p+2) (by decide)
  rw [ReciprocalSums.FactorizationKernel.slice,Basis.constr_basis]
  split_ifs
  · apply rational_functional_value_logHeight ((pairF D).associatedGradedBasis c ν hc)
      (χ a.1) h8 (hn.trans (le_power_budget hp (by decide : 1 ≤ 8)))
    · intro i
      obtain ⟨z,hz,hZ⟩ := hrows.2.1 a.1 i
      rw [hz,rationalLogHeight_le_iff,Rat.num_intCast,Rat.den_intCast,Nat.cast_one]
      exact ⟨hZ,Real.one_le_exp h8⟩
    · intro i
      rw [(pairF D).gradedPieceProjection_coordinate]
      split_ifs
      · exact (axis_height c he a.2 j i).trans h5
      · simpa [rationalLogHeight] using h8
  · have : 0 ≤ ((p+2)^8+2)^4 := by positivity
    simpa [rationalLogHeight,sliceCost,p] using this

theorem pull_real (W : LieSubalgebra ℚ (pairF D).AssociatedGraded)
    (x : ℝ ⊗[ℚ] D.filtration.AssociatedGraded) :
    x ∈ realificationLieSubalgebra (pull D W) ↔
      ∀ t : Fin 2, realificationLieHom (axis D t) x ∈ realificationLieSubalgebra W := by
  change x ∈ (W.toSubmodule.comap (axis D 0).toLinearMap ⊓
    W.toSubmodule.comap (axis D 1).toLinearMap).baseChange ℝ ↔ _
  rw [realification_inf, Submodule.mem_inf, realification_comap, realification_comap,
    Submodule.mem_comap, Submodule.mem_comap]
  constructor
  · rintro ⟨h0,h1⟩ t
    fin_cases t
    · exact h0
    · exact h1
  · intro h
    exact ⟨h 0,h 1⟩

theorem proj_tmul {κ V : Type*} [AddCommGroup V] [Module ℚ V]
    (b : Basis κ ℚ V) (u : κ → ℕ) (k : ℕ) (a : ℝ) (x : V) :
    basisGradeProjection (b.baseChange ℝ) u k (a ⊗ₜ[ℚ] x) =
      a ⊗ₜ[ℚ] basisGradeProjection b u k x := by
  apply (b.baseChange ℝ).repr.injective
  ext i
  rw [basisGradeProjection_repr, Basis.baseChange_repr_tmul, Basis.baseChange_repr_tmul,
    basisGradeProjection_repr]
  split_ifs <;> simp only [zero_smul]

theorem slice_real (ψ : (pairF D).AssociatedGraded →ₗ[ℚ] ℚ)
    (k : ℕ) (t : Fin 2) (x : ℝ ⊗[ℚ] D.filtration.AssociatedGraded) :
    realifyFunctional (ReciprocalSums.FactorizationKernel.slice w hf c ν hc ψ k t) x =
      realifyFunctional ψ (realificationLieHom (axis D t)
        (basisGradeProjection ((D.filtration.associatedGradedBasis D.basis w hf).baseChange ℝ)
          w k x)) := by
  induction x using TensorProduct.inductionOn with
  | tmul a v =>
    rw [proj_tmul,realificationLieHom_tmul,realifyFunctional_tmul,
      realifyFunctional_tmul,slice_eq,LinearMap.comp_apply]; rfl
  | add x y hx hy => simp only [map_add,hx,hy]

theorem pull_rows {r : ℕ} {W : LieSubalgebra ℚ (pairF D).AssociatedGraded}
    {χ : Fin r → (pairF D).AssociatedGraded →ₗ[ℚ] ℚ} {Q : ℝ}
    (hrows : ReciprocalSums.Analysis.Factorization.Rows ((pairF D).associatedGradedBasis c ν hc) W.toSubmodule χ Q)
    (k : ℕ) (x : ℝ ⊗[ℚ] D.filtration.AssociatedGraded) :
    basisGradeProjection ((D.filtration.associatedGradedBasis D.basis w hf).baseChange ℝ)
      w k x ∈ realificationLieSubalgebra (pull D W) ↔
      ∀ a : Fin r × Fin 2, realifyFunctional (ReciprocalSums.FactorizationKernel.slice w hf c ν hc (χ a.1) k a.2) x = 0 := by
  rw [pull_real]
  constructor
  · intro h a
    rw [slice_real]
    exact (hrows.2.2.2 _).mp (h a.2) a.1
  · intro h t
    apply (hrows.2.2.2 _).mpr
    intro i
    rw [←slice_real w hf c ν hc]
    exact h (i,t)

end ReciprocalSums.Diophantine.High
