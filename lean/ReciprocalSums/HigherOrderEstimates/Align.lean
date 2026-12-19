import ReciprocalSums.Analysis.Factorization.Ready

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

/-- The actual single-coordinate embedding preserves every layer of the
product filtration; it does not require the adapted product basis to split. -/
theorem axis_filtered (D : RationalFilteredNilmanifold L s d) (t : Fin 2) :
    ∀ j, ∀ x ∈ D.filtration.layer j,
      liePiSingle (M := fun _ : Fin 2 => L) t x ∈ (pairF D).layer j := by
  intro j x hx
  apply (mem_pi_layer (fun _ : Fin 2 => D.filtration) j _).mpr
  intro u
  change (Pi.single t x : Fin 2 → L) u ∈ D.filtration.layer j
  by_cases e : u = t
  · subst u
    rwa [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne e]
    exact Submodule.zero_mem _

def axis (D : RationalFilteredNilmanifold L s d) (t : Fin 2) :
    D.filtration.AssociatedGraded →ₗ⁅ℚ⁆ (pairF D).AssociatedGraded :=
  D.filtration.associatedGradedMap (pairF D)
    (liePiSingle (M := fun _ : Fin 2 => L) t) (axis_filtered D t)

omit [Fintype ι] in
/-- Naturality is only used on the true filtered layer, never on arbitrary
ambient coefficients whose lower layers may be nonzero. -/
theorem axis_project (k : ℕ) (t : Fin 2) {x : L} (hx : x ∈ D.filtration.layer k) :
    (pairF D).gradedPieceProjection c ν hc k (Pi.single t x) =
      axis D t (D.filtration.gradedPieceProjection D.basis w hf k x) := by
  have h1 := D.filtration.gradedPieceProjection_eq_pieceMap D.basis w hf k ⟨x,hx⟩
  have h2 := (pairF D).gradedPieceProjection_eq_pieceMap c ν hc k
    ⟨_,axis_filtered D t k x hx⟩
  change D.filtration.gradedPieceProjection D.basis w hf k x = _ at h1
  change (pairF D).gradedPieceProjection c ν hc k (Pi.single t x) = _ at h2
  rw [h1,h2,axis,D.filtration.associatedGradedMap_piece]

theorem side_tmul (t : Fin 2) (a : ℝ) (v : L) :
    realProductSingle (L := fun _ : Fin 2 => L) t (a ⊗ₜ[ℚ] v) =
      a ⊗ₜ[ℚ] (Pi.single t v : Fin 2 → L) := by
  unfold realProductSingle
  rw [LinearMap.baseChange_tmul]
  apply congrArg (fun y : Fin 2 → L => a ⊗ₜ[ℚ] y)
  funext i
  by_cases hi : i = t
  · subst i; simp
  · simp [hi]

omit [Fintype ι] in
theorem axis_real (k : ℕ) (t : Fin 2) {x : ℝ ⊗[ℚ] L}
    (hx : x ∈ D.filtration.realification.layer k) :
    ((pairF D).gradedPieceProjection c ν hc k).baseChange ℝ
      (realProductSingle (L := fun _ : Fin 2 => L) t x) =
    realificationLieHom (axis D t)
      ((D.filtration.gradedPieceProjection D.basis w hf k).baseChange ℝ x) := by
  let a := (((pairF D).gradedPieceProjection c ν hc k).baseChange ℝ).comp
    (realProductSingle (L := fun _ : Fin 2 => L) t)
  let b := (realificationLieHom (axis D t)).toLinearMap.comp
    ((D.filtration.gradedPieceProjection D.basis w hf k).baseChange ℝ)
  have h : (D.filtration.layer k).baseChange ℝ ≤ LinearMap.ker (a-b) := by
    rw [Submodule.baseChange_eq_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨v,hv,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
    change ((pairF D).gradedPieceProjection c ν hc k).baseChange ℝ
        (realProductSingle (L := fun _ : Fin 2 => L) t (1 ⊗ₜ[ℚ] v)) =
      realificationLieHom (axis D t)
        ((D.filtration.gradedPieceProjection D.basis w hf k).baseChange ℝ (1 ⊗ₜ[ℚ] v))
    rw [side_tmul,LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,
      realificationLieHom_tmul]
    exact congrArg (fun y => (1:ℝ) ⊗ₜ[ℚ] y) (axis_project w hf c ν hc k t hv)
  exact sub_eq_zero.mp (show a x - b x = 0 from h hx)

theorem slice_eq (ψ : (pairF D).AssociatedGraded →ₗ[ℚ] ℚ) (k : ℕ) (t : Fin 2) :
    ReciprocalSums.FactorizationKernel.slice w hf c ν hc ψ k t =
    (ψ.comp (axis D t).toLinearMap).comp
      (basisGradeProjection (D.filtration.associatedGradedBasis D.basis w hf) w k) := by
  apply (D.filtration.associatedGradedBasis D.basis w hf).ext
  intro i
  rw [ReciprocalSums.FactorizationKernel.slice,Basis.constr_basis,LinearMap.comp_apply,proj_basis]
  by_cases hi : w i = k
  · rw [ite_eq_left hi,ite_eq_left hi,LinearMap.comp_apply]
    have hi' : D.basis i ∈ D.filtration.layer k := by
      rw [hf k]; exact Submodule.subset_span ⟨i,hi.ge,rfl⟩
    have h := D.filtration.gradedPieceProjection_eq_pieceMap D.basis w hf k ⟨_,hi'⟩
    change D.filtration.gradedPieceProjection D.basis w hf k (D.basis i) = _ at h
    rw [axis_project w hf c ν hc k t hi', h,
      D.filtration.associatedGradedPieceMap_basis D.basis w hf k i hi.ge hi.symm]; rfl
  · rw [ite_eq_right hi,ite_eq_right hi,map_zero]

theorem slice_project_real (ψ : (pairF D).AssociatedGraded →ₗ[ℚ] ℚ)
    (k : ℕ) (t : Fin 2) (x : ℝ ⊗[ℚ] L) :
    realifyFunctional (ReciprocalSums.FactorizationKernel.slice w hf c ν hc ψ k t)
      ((D.filtration.gradedPieceProjection D.basis w hf k).baseChange ℝ x) =
    realifyFunctional ψ (realificationLieHom (axis D t)
      ((D.filtration.gradedPieceProjection D.basis w hf k).baseChange ℝ x)) := by
  induction x using TensorProduct.inductionOn with
  | tmul a v =>
    have h : basisGradeProjection (D.filtration.associatedGradedBasis D.basis w hf) w k
        (D.filtration.gradedPieceProjection D.basis w hf k v) =
        D.filtration.gradedPieceProjection D.basis w hf k v := by
      apply (D.filtration.associatedGradedBasis D.basis w hf).repr.injective
      ext i
      rw [basisGradeProjection_repr,D.filtration.gradedPieceProjection_coordinate]
      split_ifs <;> rfl
    rw [LinearMap.baseChange_tmul,realificationLieHom_tmul,realifyFunctional_tmul,
      realifyFunctional_tmul,slice_eq,LinearMap.comp_apply,h]; rfl
  | add x y hx hy => simp only [map_add,hx,hy]

/-- Require membership on both axes separately, not just on the diagonal. -/
def pull (D : RationalFilteredNilmanifold L s d)
    (W : LieSubalgebra ℚ (pairF D).AssociatedGraded) :
    LieSubalgebra ℚ D.filtration.AssociatedGraded :=
  W.comap (axis D 0) ⊓ W.comap (axis D 1)

omit [Fintype ι] in
theorem pull_graded (W : LieSubalgebra ℚ (pairF D).AssociatedGraded)
    (hW : BasisGradedSubmodule ((pairF D).associatedGradedBasis c ν hc) ν W.toSubmodule) :
    BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis w hf) w
      (pull D W).toSubmodule := by
  intro j x hx
  have h (t : Fin 2) (h : axis D t x ∈ W) :
      axis D t (basisGradeProjection (D.filtration.associatedGradedBasis D.basis w hf) w j x)
        ∈ W := by
    rw [axis,D.filtration.associatedGradedMap_gradeProjection (pairF D) D.basis w hf c ν hc]
    exact hW j _ h
  exact ⟨h 0 hx.1,h 1 hx.2⟩

omit [Fintype ι] in
theorem pull_top (W : LieSubalgebra ℚ (pairF D).AssociatedGraded) (η : L →ₗ[ℚ] ℚ)
    (ht : ∀ x ∈ W, basisGradeProjection ((pairF D).associatedGradedBasis c ν hc) ν s x = x →
      (pairF D).gradedFrequency c ν hc (piFrequency (L := fun _ : Fin 2 => L) ![η,-η]) x = 0) :
    ∀ x ∈ pull D W,
      basisGradeProjection (D.filtration.associatedGradedBasis D.basis w hf) w s x = x →
      D.filtration.gradedFrequency D.basis w hf η x = 0 := by
  let ξ := piFrequency (L := fun _ : Fin 2 => L) ![η,-η]
  let ι₀ := liePiSingle (M := fun _ : Fin 2 => L) 0
  have he : ξ.comp ι₀.toLinearMap = η := by
    ext x
    change ξ (Pi.single 0 x) = η x
    unfold ξ
    rw [piFrequency_apply,Fin.sum_univ_two,Pi.single_eq_same,
      Pi.single_eq_of_ne (fun he : (1 : Fin 2) = 0 => Nat.one_ne_zero (congrArg Fin.val he)),map_zero,add_zero]; rfl
  intro x hx hproj
  rw [←he]
  exact D.filtration.gradedFrequency_comap_top_zero (pairF D) D.basis w hf c ν hc
    ι₀ (axis_filtered D 0) ξ W ht x hx.1 hproj

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

/-- No replacement test and no new choice of synchronized rows. -/
theorem amplitude_eq_slice (T : Test D) (ψ : (pairF D).AssociatedGraded →ₗ[ℚ] ℚ)
    (k : ℕ) (t : Fin 2) :
    amplitude T c ν hc ψ (atGrade k) t =
      singleAmp T w hf (ReciprocalSums.FactorizationKernel.slice w hf c ν hc ψ k t) k := by
  have hw : Finsupp.weight (fun _ => 1) (atGrade k) = k := by
    simp [atGrade,Finsupp.weight_single]
  have hv : base T (atGrade k) ∈ D.filtration.realification.layer k := by
    have h := (D.filtration.realification.adapted_iff_coefficients _ _).mp
      (dil T 1).orbit.adapted (atGrade k)
    simpa only [dil_coeff,hw,Nat.cast_one,one_pow,one_smul] using h
  have h := hdilI T w hf (ReciprocalSums.FactorizationKernel.slice w hf c ν hc ψ k t) 1 k
  rw [Nat.cast_one,one_pow,mul_one] at h
  rw [← h]
  change amplitude T c ν hc ψ (atGrade k) t =
    realifyFunctional (ReciprocalSums.FactorizationKernel.slice w hf c ν hc ψ k t)
      (coefficients (D.filtration.realGradedSymbolPolynomial D.basis w hf (fun _ => 1)
        (D.filtration.realSymbolOfPolynomial D.basis w hf (fun _ => 1)
          (dil T 1).orbit.log)) (atGrade k))
  unfold amplitude side
  rw [D.filtration.realGradedSymbolPolynomial_coefficient_of_polynomial,dil_coeff,
    hw,Nat.cast_one,one_pow,one_smul,axis_real w hf c ν hc k t hv,
    slice_project_real w hf c ν hc]

/-- Convert the exact last conjunct of ReciprocalSums.Analysis.Factorization.typeII to simultaneous single-factor
row approximants. The same denominator works for every row and both axes. -/
theorem same_rows (T : Test D) {r k m q : ℕ}
    (χ : Fin r → (pairF D).AssociatedGraded →ₗ[ℚ] ℚ) {ε : ℝ}
    (h : ∀ i, ∀ v ∈ ({(m:ℝ)*amplitude T c ν hc (χ i) (atGrade k) 0,
          (m:ℝ)*amplitude T c ν hc (χ i) (atGrade k) 1} : Finset ℝ),
          ∃ z : ℤ, |(q:ℝ)*v-z| ≤ ε) :
    ∀ a : Fin r × Fin 2, ∃ z : ℤ,
      |((q*m:ℕ):ℝ) * singleAmp T w hf (ReciprocalSums.FactorizationKernel.slice w hf c ν hc (χ a.1) k a.2) k - z| ≤ ε := by
  rintro ⟨i,t⟩
  dsimp only
  rw [←amplitude_eq_slice w hf c ν hc,Nat.cast_mul,mul_assoc]
  apply h i
  fin_cases t <;> simp

end ReciprocalSums.Diophantine.High
