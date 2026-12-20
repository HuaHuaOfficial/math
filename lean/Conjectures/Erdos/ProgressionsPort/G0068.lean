import Conjectures.Erdos.ProgressionsPort.G0066

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.StrongRefiltrationReconstruction
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial

variable {σ ι κ L M : Type*} [LieRing L] [LieAlgebra ℚ L]
  [LieRing M] [LieAlgebra ℚ M] {s t : ℕ}
  (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
  (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (f : Basis κ ℚ M) (ν : κ → ℕ)
  (hG : ∀ j, G.layer j = Submodule.span ℚ (f '' {i | j ≤ ν i}))
  (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j) (w : σ → ℕ)

theorem symbolPointwiseSubalgebra_mono {U V : LieSubalgebra ℚ F.AssociatedGraded} (hUV : U ≤ V) :
    F.symbolPointwiseSubalgebra e ω hF w U ≤ F.symbolPointwiseSubalgebra e ω hF w V := by
  intro x hx
  exact fun α => hUV ((F.mem_symbolPointwiseSubalgebra_iff e ω hF w U x).mp hx α)

theorem symbolPointwiseSubalgebra_map_le (U : LieSubalgebra ℚ F.AssociatedGraded) :
    (F.symbolPointwiseSubalgebra e ω hF w U).map (F.filteredPolynomialSymbolMap G φ hφ w) ≤
      G.symbolPointwiseSubalgebra f ν hG w (U.map (F.associatedGradedMap G φ hφ)) := by
  rintro _ ⟨x, hx, rfl⟩
  apply (G.mem_symbolPointwiseSubalgebra_iff f ν hG w _ _).mpr
  intro α
  simp only [LieHom.coe_toLinearMap]
  have hm : F.associatedGradedMap G φ hφ (coefficients (F.gradedSymbolPolynomial e ω hF w x) α) ∈
      U.map (F.associatedGradedMap G φ hφ) :=
    ⟨_, (F.mem_symbolPointwiseSubalgebra_iff e ω hF w U x).mp hx α, rfl⟩
  rw [F.gradedSymbolPolynomial_filteredMap_coefficient G e ω hF f ν hG φ hφ w x α]
  exact hm

set_option maxRecDepth 4500 in
theorem symbolPointwiseSubalgebra_comap (U : LieSubalgebra ℚ G.AssociatedGraded) :
    (G.symbolPointwiseSubalgebra f ν hG w U).comap (F.filteredPolynomialSymbolMap G φ hφ w) =
      F.symbolPointwiseSubalgebra e ω hF w (U.comap (F.associatedGradedMap G φ hφ)) := by
  ext x
  constructor
  · intro hx
    simp only [LieSubalgebra.mem_comap] at hx
    apply (F.mem_symbolPointwiseSubalgebra_iff e ω hF w _ x).mpr
    intro α
    have hm := (G.mem_symbolPointwiseSubalgebra_iff f ν hG w U
      (F.filteredPolynomialSymbolMap G φ hφ w x)).mp hx α
    rw [F.gradedSymbolPolynomial_filteredMap_coefficient G e ω hF f ν hG φ hφ w x α] at hm
    exact hm
  · intro hx
    simp only [LieSubalgebra.mem_comap]
    apply (G.mem_symbolPointwiseSubalgebra_iff f ν hG w U _).mpr
    intro α
    have hm : F.associatedGradedMap G φ hφ (coefficients (F.gradedSymbolPolynomial e ω hF w x) α) ∈ U :=
      (F.mem_symbolPointwiseSubalgebra_iff e ω hF w _ x).mp hx α
    rw [F.gradedSymbolPolynomial_filteredMap_coefficient G e ω hF f ν hG φ hφ w x α]
    exact hm

theorem symbolPointwiseSubalgebra_map [Fintype (SymbolBasisIndex w ν)]
    (U : LieSubalgebra ℚ F.AssociatedGraded)
    (hU : BasisGradedSubmodule (F.associatedGradedBasis e ω hF) ω U.toSubmodule) :
    (F.symbolPointwiseSubalgebra e ω hF w U).map (F.filteredPolynomialSymbolMap G φ hφ w) =
      G.symbolPointwiseSubalgebra f ν hG w (U.map (F.associatedGradedMap G φ hφ)) := by
  classical
  apply le_antisymm (F.symbolPointwiseSubalgebra_map_le G e ω hF f ν hG φ hφ w U)
  intro x hx
  change x ∈ ((F.symbolPointwiseSubalgebra e ω hF w U).map
    (F.filteredPolynomialSymbolMap G φ hφ w)).toSubmodule
  rw [← sum_basisBlockProjection (G.polynomialSymbolBasis f ν hG w) (fun z => z.val.1) x]
  apply Submodule.sum_mem
  intro α _
  obtain ⟨v, hv, he⟩ := (G.mem_symbolPointwiseSubalgebra_iff f ν hG w _ x).mp hx α
  refine ⟨F.homogeneousSymbolLift e ω hF w α v,
    F.homogeneousSymbolLift_mem_pointwise e ω hF w U hU α v hv, ?_⟩
  change F.filteredPolynomialSymbolMap G φ hφ w (F.homogeneousSymbolLift e ω hF w α v) = _
  change F.associatedGradedMap G φ hφ v = _ at he
  rw [F.homogeneousSymbolLift_filteredMap G e ω hF f ν hG φ hφ w, he,
    G.homogeneousSymbolLift_coefficient]

theorem associatedGradedMap_image_graded (U : LieSubalgebra ℚ F.AssociatedGraded)
    (hU : BasisGradedSubmodule (F.associatedGradedBasis e ω hF) ω U.toSubmodule) :
    BasisGradedSubmodule (G.associatedGradedBasis f ν hG) ν
      (U.map (F.associatedGradedMap G φ hφ)).toSubmodule := by
  rintro j _ ⟨x, hx, rfl⟩
  exact ⟨basisGradeProjection (F.associatedGradedBasis e ω hF) ω j x, hU j x hx,
    F.associatedGradedMap_gradeProjection G e ω hF f ν hG φ hφ j x⟩

theorem associatedGradedMap_comap_graded (U : LieSubalgebra ℚ G.AssociatedGraded)
    (hU : BasisGradedSubmodule (G.associatedGradedBasis f ν hG) ν U.toSubmodule) :
    BasisGradedSubmodule (F.associatedGradedBasis e ω hF) ω
      (U.comap (F.associatedGradedMap G φ hφ)).toSubmodule := by
  intro j x hx
  change F.associatedGradedMap G φ hφ
    (basisGradeProjection (F.associatedGradedBasis e ω hF) ω j x) ∈ U
  rw [F.associatedGradedMap_gradeProjection G e ω hF f ν hG φ hφ]
  exact hU j _ hx

end Erdos3.NilpotentLieFiltration

end

section

universe u v

namespace Erdos3.RationalFilteredNilmanifold

variable {ι : Type v} {H : Type u} {L : ι → Type u}
  [LieRing H] [LieAlgebra ℚ H] [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]

theorem quotient_markedDiagram_injective {s : ℕ}
    (E : NilpotentLieFiltration H (s + 1)) (ψ : ∀ i, H →ₗ⁅ℚ⁆ L i)
    (hker : ∀ x : H, x ∈ E.layer (s + 1) → (∀ i, ψ i x = 0) → x = 0) :
    Function.Injective (optionProductMap (lieQuotientMap (E.layerIdeal (s + 1))) ψ) := by
  intro x y hxy
  apply sub_eq_zero.mp
  apply hker (x - y)
  · have hq : lieQuotientMap (E.layerIdeal (s + 1)) x =
        lieQuotientMap (E.layerIdeal (s + 1)) y := congrFun hxy none
    apply (E.mem_layerIdeal (s + 1) (x - y)).mp
    apply (lieQuotientMap_eq_zero (E.layerIdeal (s + 1)) (x - y)).mp
    rw [map_sub, hq, sub_self]
  · intro i
    have hi : ψ i x = ψ i y := congrFun hxy (some i)
    rw [map_sub, hi, sub_self]

theorem refiltered_markedDiagram_injective
    {A : Type u} [LieRing A] [LieAlgebra ℚ A] {s d e : ℕ}
    (D : RationalFilteredNilmanifold A (s + 1) d)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (E : RationalFilteredNilmanifold (D.filtration.gradedRefiltrationSubalgebra W)
      (s + 1) e)
    (hEF : E.filtration = D.filtration.gradedRefiltration W)
    (χ : ∀ i, A →ₗ⁅ℚ⁆ L i)
    (hker : ∀ x : A, x ∈ D.filtration.gradedRefiltrationLayer W (s + 1) →
      (∀ i, χ i x = 0) → x = 0) :
    Function.Injective (optionProductMap
      (lieQuotientMap (E.filtration.layerIdeal (s + 1)))
      (fun i => (χ i).comp (D.filtration.gradedRefiltrationSubalgebra W).incl)) := by
  apply quotient_markedDiagram_injective
  intro x hx hχ
  apply Subtype.ext
  apply hker (x : A)
  · rw [hEF] at hx
    exact (D.filtration.mem_gradedRefiltration_layer W (s + 1) x).mp hx
  · exact hχ

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.NilpotentLieFiltration
open Module
open scoped TensorProduct

variable {σ ι κ L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s t : ℕ}
    (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (c : Basis κ ℚ M) (ν : κ → ℕ)
    (hG : ∀ j, G.layer j = Submodule.span ℚ (c '' {i | j ≤ ν i}))
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j) (w : σ → ℕ)

 theorem real_symbolPointwiseSubalgebra_map_mem
    (U : LieSubalgebra ℚ F.AssociatedGraded) (x : F.RealPolynomialSymbol w)
    (hx : x ∈ realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF w U)) :
    realificationLieHom (F.filteredPolynomialSymbolMap G φ hφ w) x ∈
      realificationLieSubalgebra
        (G.symbolPointwiseSubalgebra c ν hG w (U.map (F.associatedGradedMap G φ hφ))) := by
  have hmap : realificationLieHom (F.filteredPolynomialSymbolMap G φ hφ w) x ∈
      realificationLieSubalgebra ((F.symbolPointwiseSubalgebra b ω hF w U).map
        (F.filteredPolynomialSymbolMap G φ hφ w)) := by
    rw [realificationLieSubalgebra_map]
    exact ⟨x, hx, rfl⟩
  exact Submodule.baseChange_mono ℝ
    (F.symbolPointwiseSubalgebra_map_le G b ω hF c ν hG φ hφ w U) hmap

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial

variable {σ ι κ L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s t : ℕ}
    (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (c : Basis κ ℚ M) (ν : κ → ℕ)
    (hG : ∀ j, G.layer j = Submodule.span ℚ (c '' {i | j ≤ ν i}))
    (hc : BasisHomogeneousBrackets c ν)
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)
    (w : σ → ℕ)

theorem homogeneousGradedProjection_image_eq
    (W : LieSubalgebra ℚ F.AssociatedGraded) :
    (W.map (F.associatedGradedMap G φ hφ)).map
      (G.homogeneousAssociatedGradedEquiv c ν hG hc).toLieHom =
      W.map (F.homogeneousGradedProjection G c ν hG hc φ hφ) := by
  ext y
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩

theorem projected_realSymbolRepresentative_mem_homogeneous_image
    (W : LieSubalgebra ℚ F.AssociatedGraded) (x : F.RealPolynomialSymbol w)
    (hx : x ∈ realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF w W))
    (u : σ → ℝ) :
    eval₂ u (G.realSymbolRepresentative c ν hG w
      (realificationLieHom (F.filteredPolynomialSymbolMap G φ hφ w) x)) ∈
      realificationLieSubalgebra (W.map (F.homogeneousGradedProjection G c ν hG hc φ hφ)) := by
  have hmap := F.real_symbolPointwiseSubalgebra_map_mem G b ω hF c ν hG φ hφ w W x hx
  have hvalue := (G.mem_real_symbolPointwiseSubalgebra_iff_values c ν hG w
    (W.map (F.associatedGradedMap G φ hφ))
    (realificationLieHom (F.filteredPolynomialSymbolMap G φ hφ w) x)).mp hmap u
  rw [G.realSymbolRepresentative_eval₂,
    ← F.homogeneousGradedProjection_image_eq G c ν hG hc φ hφ W,
    realificationLieSubalgebra_map]
  exact ⟨_, hvalue, rfl⟩

theorem projected_realSymbolRepresentative_coefficients_mem_homogeneous_image
    (W : LieSubalgebra ℚ F.AssociatedGraded) (x : F.RealPolynomialSymbol w)
    (hx : x ∈ realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF w W))
    (α : σ →₀ ℕ) :
    coefficients (G.realSymbolRepresentative c ν hG w
      (realificationLieHom (F.filteredPolynomialSymbolMap G φ hφ w) x)) α ∈
      realificationLieSubalgebra (W.map (F.homogeneousGradedProjection G c ν hG hc φ hφ)) := by
  have hmap := F.real_symbolPointwiseSubalgebra_map_mem G b ω hF c ν hG φ hφ w W x hx
  have hcoeff := (G.mem_real_symbolPointwiseSubalgebra_iff_coefficients c ν hG w
    (W.map (F.associatedGradedMap G φ hφ))
    (realificationLieHom (F.filteredPolynomialSymbolMap G φ hφ w) x)).mp hmap α
  rw [G.realSymbolRepresentative_coefficient_splitting,
    ← F.homogeneousGradedProjection_image_eq G c ν hG hc φ hφ W,
    realificationLieSubalgebra_map]
  exact ⟨_, hcoeff, rfl⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {ι κ L M : Type*} [LieRing L] [LieAlgebra ℚ L]
  [LieRing M] [LieAlgebra ℚ M] {s t : ℕ}
  (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
  (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (b : Basis κ ℚ M) (ν : κ → ℕ)
  (hG : ∀ j, G.layer j = Submodule.span ℚ (b '' {i | j ≤ ν i}))
  (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)

include b ν hG in

theorem gradedRefiltrationLayer_map (U : LieSubalgebra ℚ F.AssociatedGraded)
    (hU : BasisGradedSubmodule (F.associatedGradedBasis e ω hF) ω U.toSubmodule)
    (hsurj : ∀ j, ∀ y ∈ G.layer j, ∃ x ∈ F.layer j, φ x = y) (j : ℕ) :
    (F.gradedRefiltrationLayer U j).map φ.toLinearMap =
      G.gradedRefiltrationLayer (U.map (F.associatedGradedMap G φ hφ)) j := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hxF, hxU⟩ := (F.mem_gradedRefiltrationLayer U j x).mp hx
    apply (G.mem_gradedRefiltrationLayer _ j (φ x)).mpr
    refine ⟨hφ j x hxF, F.associatedGradedPieceMap j ⟨x, hxF⟩, hxU, ?_⟩
    exact F.associatedGradedMap_piece G φ hφ j ⟨x, hxF⟩
  · intro y hy
    obtain ⟨hyG, hyU⟩ := (G.mem_gradedRefiltrationLayer _ j y).mp hy
    obtain ⟨a, ha, haeq⟩ := hyU
    change F.associatedGradedMap G φ hφ a = G.associatedGradedPieceMap j ⟨y, hyG⟩ at haeq
    let a' := basisGradeProjection (F.associatedGradedBasis e ω hF) ω j a
    have ha'U : a' ∈ U := hU j a ha
    have ha'pure : basisGradeProjection (F.associatedGradedBasis e ω hF) ω j a' = a' := by
      apply (F.associatedGradedBasis e ω hF).repr.injective
      ext i
      simp only [a', basisGradeProjection_repr]
      split_ifs <;> rfl
    obtain ⟨x, hx⟩ := F.exists_associatedGradedPieceMap_of_pure e ω hF j a' ha'pure
    have hgraded : F.associatedGradedMap G φ hφ (F.associatedGradedPieceMap j x) =
        G.associatedGradedPieceMap j ⟨y, hyG⟩ := by
      rw [hx]
      change F.associatedGradedMap G φ hφ
        (basisGradeProjection (F.associatedGradedBasis e ω hF) ω j a) = _
      rw [F.associatedGradedMap_gradeProjection G e ω hF b ν hG φ hφ, haeq]
      exact G.associatedGradedPieceMap_grade_fixed b ν hG j ⟨y, hyG⟩
    have hδ : y - φ x ∈ G.layer (j + 1) := by
      apply (G.associatedGradedPieceMap_eq_zero_iff j
        ⟨y - φ x, (G.layer j).sub_mem hyG (hφ j x x.property)⟩).mp
      change G.associatedGradedPieceMap j
        (⟨y, hyG⟩ - ⟨φ x, hφ j x x.property⟩) = 0
      rw [map_sub, ← F.associatedGradedMap_piece G φ hφ j x, hgraded, sub_self]
    obtain ⟨z, hz, hzeq⟩ := hsurj (j + 1) (y - φ x) hδ
    refine ⟨(x : L) + z, (F.gradedRefiltrationLayer U j).add_mem ?_
      (F.layer_succ_le_gradedRefiltrationLayer U j hz), ?_⟩
    · exact (F.mem_gradedRefiltrationLayer U j x).mpr ⟨x.property, hx.symm ▸ ha'U⟩
    · change φ ((x : L) + z) = y
      rw [map_add, hzeq]
      abel

theorem gradedRefiltrationLayer_top_kernel_eq_zero
    (U : LieSubalgebra ℚ F.AssociatedGraded)
    (htop : ∀ a ∈ U,
      basisGradeProjection (F.associatedGradedBasis e ω hF) ω s a = a →
      F.associatedGradedMap G φ hφ a = 0 → a = 0)
    (x : L) (hx : x ∈ F.gradedRefiltrationLayer U s) (hzero : φ x = 0) : x = 0 := by
  obtain ⟨hxF, hxU⟩ := (F.mem_gradedRefiltrationLayer U s x).mp hx
  have hpiece : F.associatedGradedPieceMap s ⟨x, hxF⟩ = 0 := by
    apply htop _ hxU (F.associatedGradedPieceMap_grade_fixed e ω hF s ⟨x, hxF⟩)
    rw [F.associatedGradedMap_piece]
    have he : (⟨φ x, hφ s x hxF⟩ : G.layer s) = 0 := Subtype.ext hzero
    rw [he, map_zero]
  have hmem := (F.associatedGradedPieceMap_eq_zero_iff s ⟨x, hxF⟩).mp hpiece
  rw [F.terminal] at hmem
  exact hmem

theorem gradedRefiltrationLayer_map_mem (U : LieSubalgebra ℚ F.AssociatedGraded)
    (j : ℕ) (x : L) (hx : x ∈ F.gradedRefiltrationLayer U j) :
    φ x ∈ G.gradedRefiltrationLayer (U.map (F.associatedGradedMap G φ hφ)) j := by
  obtain ⟨hxF, hxU⟩ := (F.mem_gradedRefiltrationLayer U j x).mp hx
  apply (G.mem_gradedRefiltrationLayer _ j (φ x)).mpr
  exact ⟨hφ j x hxF, F.associatedGradedPieceMap j ⟨x, hxF⟩, hxU,
    F.associatedGradedMap_piece G φ hφ j ⟨x, hxF⟩⟩

noncomputable def gradedRefiltrationMap (U : LieSubalgebra ℚ F.AssociatedGraded) :
    F.gradedRefiltrationSubalgebra U →ₗ⁅ℚ⁆
      G.gradedRefiltrationSubalgebra (U.map (F.associatedGradedMap G φ hφ)) where
  toLinearMap :=
    { toFun x := ⟨φ x, F.gradedRefiltrationLayer_map_mem G φ hφ U 1 x x.property⟩
      map_add' x y := Subtype.ext (map_add φ (x : L) (y : L))
      map_smul' a x := Subtype.ext (map_smul φ a (x : L)) }
  map_lie' {x y} := Subtype.ext (LieHom.map_lie φ x y)

@[simp] theorem gradedRefiltrationMap_apply (U : LieSubalgebra ℚ F.AssociatedGraded)
    (x : F.gradedRefiltrationSubalgebra U) :
    (F.gradedRefiltrationMap G φ hφ U x : M) = φ x := rfl

theorem gradedRefiltrationMap_mem_layer (U : LieSubalgebra ℚ F.AssociatedGraded)
    (j : ℕ) (x : F.gradedRefiltrationSubalgebra U)
    (hx : x ∈ (F.gradedRefiltration U).layer j) :
    F.gradedRefiltrationMap G φ hφ U x ∈
      (G.gradedRefiltration (U.map (F.associatedGradedMap G φ hφ))).layer j :=
  F.gradedRefiltrationLayer_map_mem G φ hφ U j x hx

include e ω hF b ν hG in

theorem gradedRefiltrationMap_layer_surjective (U : LieSubalgebra ℚ F.AssociatedGraded)
    (hU : BasisGradedSubmodule (F.associatedGradedBasis e ω hF) ω U.toSubmodule)
    (hsurj : ∀ j, ∀ y ∈ G.layer j, ∃ x ∈ F.layer j, φ x = y)
    (j : ℕ) (y : G.gradedRefiltrationSubalgebra (U.map (F.associatedGradedMap G φ hφ)))
    (hy : y ∈ (G.gradedRefiltration (U.map (F.associatedGradedMap G φ hφ))).layer j) :
    ∃ x ∈ (F.gradedRefiltration U).layer j, F.gradedRefiltrationMap G φ hφ U x = y := by
  have lift (i : ℕ) (hi : 1 ≤ i)
      (hy' : (y : M) ∈ G.gradedRefiltrationLayer (U.map (F.associatedGradedMap G φ hφ)) i) :
      ∃ x ∈ (F.gradedRefiltration U).layer i, F.gradedRefiltrationMap G φ hφ U x = y := by
    rw [← F.gradedRefiltrationLayer_map G e ω hF b ν hG φ hφ U hU hsurj] at hy'
    obtain ⟨x, hx, hxy⟩ := hy'
    let x' : F.gradedRefiltrationSubalgebra U :=
      ⟨x, F.gradedRefiltrationLayer_antitone U hi hx⟩
    exact ⟨x', hx, Subtype.ext hxy⟩
  by_cases hj : 1 ≤ j
  · exact lift j hj hy
  · have hj0 : j = 0 := by omega
    subst j
    obtain ⟨x, hx, hxy⟩ := lift 1 le_rfl y.property
    exact ⟨x, (F.gradedRefiltration U).antitone (by omega : 0 ≤ 1) hx, hxy⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module

universe u

variable {L M : Type u} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d f nD : ℕ}
    (D : RationalFilteredNilmanifold L (s + 1) d)
    (Fmark : RationalFilteredNilmanifold M (s + 1) f)
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (Dref : RationalFilteredNilmanifold
      (D.filtration.gradedRefiltrationSubalgebra W) (s + 1) nD)

theorem allocatedMarkedDiagram_injective_of_top_kernel
    (hDref : Dref.filtration = D.filtration.gradedRefiltration W)
    (hker : ∀ x : L, x ∈ D.filtration.gradedRefiltrationLayer W (s + 1) →
      φ x = 0 → x = 0) :
    Function.Injective (optionProductMap
      (lieQuotientMap (Dref.filtration.layerIdeal (s + 1)))
      (fun _ : Unit => D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W)) := by
  apply quotient_markedDiagram_injective
  intro x hx hzero
  apply Subtype.ext
  apply hker (x : L)
  · rw [hDref] at hx
    exact (D.filtration.mem_gradedRefiltration_layer W (s + 1) x).mp hx
  · exact congrArg Subtype.val (hzero ())

theorem allocatedMarkedDiagram_injective_of_graded_top
    (hDref : Dref.filtration = D.filtration.gradedRefiltration W)
    {ι : Type*} (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hD : ∀ j, D.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (htop : ∀ a ∈ W,
      basisGradeProjection (D.filtration.associatedGradedBasis b ω hD) ω (s + 1) a = a →
      D.filtration.associatedGradedMap Fmark.filtration φ hφ a = 0 → a = 0) :
    Function.Injective (optionProductMap
      (lieQuotientMap (Dref.filtration.layerIdeal (s + 1)))
      (fun _ : Unit => D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W)) :=
  D.allocatedMarkedDiagram_injective_of_top_kernel Fmark φ hφ W Dref hDref
    (D.filtration.gradedRefiltrationLayer_top_kernel_eq_zero
      Fmark.filtration b ω hD φ hφ W htop)

end Erdos3.RationalFilteredNilmanifold

end

section

universe u v

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieFiltration

variable {J : Type v} [Fintype J] {L : Type u} {M : J → Type u} {Y : Type*}
  [LieRing L] [LieAlgebra ℚ L] [∀ j, LieRing (M j)] [∀ j, LieAlgebra ℚ (M j)]
  [LieRing Y] [LieAlgebra ℚ Y] {s d₀ dQ : ℕ} {d : J → ℕ}
  (D : RationalFilteredNilmanifold L s d₀)
  (E : ∀ j, RationalFilteredNilmanifold (M j) s (d j))
  (π : L →ₗ⁅ℚ⁆ Y) (eta : J → L →ₗ[ℚ] ℚ) (js : List J)
  (Q : RationalFilteredNilmanifold
    (L ⧸ D.filtration.pivotAnnihilatorIdeal π eta js) s dQ)
  (hQ : Q.filtration = D.filtration.quotientLie
    (D.filtration.pivotAnnihilatorIdeal π eta js)
    (by rw [D.filtration.terminal]; exact bot_le))

include hQ

theorem optionNativePivotQuotientMap_mem_layer (k : ℕ)
    (x : ∀ i : Option J, optionLieSpace L M i)
    (hx : x ∈ (optionProduct D E).filtration.layer k) :
    optionMarkedLieMap (L := M)
      (lieQuotientMap (D.filtration.pivotAnnihilatorIdeal π eta js)) x ∈
        (optionProduct Q E).filtration.layer k := by
  have hcoord := (mem_pi_layer (fun i => (optionFactors D E i).filtration) k x).mp hx
  apply (mem_pi_layer (fun i => (optionFactors Q E i).filtration) k _).mpr
  intro i
  cases i with
  | none =>
    change lieQuotientMap (D.filtration.pivotAnnihilatorIdeal π eta js) (x none) ∈
      Q.filtration.layer k
    rw [hQ]
    exact ⟨x none, hcoord none, rfl⟩
  | some j => exact hcoord (some j)

theorem optionNativePivotQuotientMap_layer_surjective (k : ℕ)
    (y : ∀ i : Option J,
      optionLieSpace (L ⧸ D.filtration.pivotAnnihilatorIdeal π eta js) M i)
    (hy : y ∈ (optionProduct Q E).filtration.layer k) :
    ∃ x ∈ (optionProduct D E).filtration.layer k,
      optionMarkedLieMap (L := M)
        (lieQuotientMap (D.filtration.pivotAnnihilatorIdeal π eta js)) x = y := by
  have hcoord := (mem_pi_layer (fun i => (optionFactors Q E i).filtration) k y).mp hy
  have hy₀ : y none ∈ Q.filtration.layer k := hcoord none
  rw [hQ] at hy₀
  obtain ⟨x₀, hx₀, hxy₀⟩ := hy₀
  let x : ∀ i : Option J, optionLieSpace L M i
    | none => x₀
    | some j => y (some j)
  refine ⟨x, ?_, ?_⟩
  · apply (mem_pi_layer (fun i => (optionFactors D E i).filtration) k x).mpr
    intro i
    cases i with
    | none => exact hx₀
    | some j => exact hcoord (some j)
  · funext i
    cases i with
    | none => exact hxy₀
    | some j => rfl

variable (U : LieSubalgebra ℚ (optionProduct D E).filtration.AssociatedGraded)

noncomputable def optionNativeCommonPivotQuotientFast :
    LieSubalgebra ℚ (optionProduct Q E).filtration.AssociatedGraded :=
  U.map ((optionProduct D E).filtration.associatedGradedMap
    (optionProduct Q E).filtration
    (optionMarkedLieMap (L := M)
      (lieQuotientMap (D.filtration.pivotAnnihilatorIdeal π eta js)))
    (optionNativePivotQuotientMap_mem_layer D E π eta js Q hQ))

variable {κ κQ : Type*}
  (e : Basis κ ℚ (∀ i : Option J, optionLieSpace L M i)) (μ : κ → ℕ)
  (hSource : ∀ k, (optionProduct D E).filtration.layer k =
    Submodule.span ℚ (e '' {i | k ≤ μ i}))
  (c : Basis κQ ℚ (∀ i : Option J,
    optionLieSpace (L ⧸ D.filtration.pivotAnnihilatorIdeal π eta js) M i))
  (ν : κQ → ℕ)
  (hTarget : ∀ k, (optionProduct Q E).filtration.layer k =
    Submodule.span ℚ (c '' {i | k ≤ ν i}))
  (hU : BasisGradedSubmodule
    ((optionProduct D E).filtration.associatedGradedBasis e μ hSource) μ U.toSubmodule)

include e μ hSource c ν hTarget hU in

theorem optionNativeCommonPivotQuotientFast_layer_eq (k : ℕ) :
    (optionProduct Q E).filtration.gradedRefiltrationLayer
      (optionNativeCommonPivotQuotientFast D E π eta js Q hQ U) k =
    ((optionProduct D E).filtration.gradedRefiltrationLayer U k).map
      (optionMarkedLieMap (L := M)
        (lieQuotientMap (D.filtration.pivotAnnihilatorIdeal π eta js))).toLinearMap := by
  symm
  exact (optionProduct D E).filtration.gradedRefiltrationLayer_map
    (optionProduct Q E).filtration e μ hSource c ν hTarget
    (optionMarkedLieMap (L := M)
      (lieQuotientMap (D.filtration.pivotAnnihilatorIdeal π eta js)))
    (optionNativePivotQuotientMap_mem_layer D E π eta js Q hQ) U hU
    (optionNativePivotQuotientMap_layer_surjective D E π eta js Q hQ) k

include e μ hSource c ν hTarget hU in

theorem optionNativeCommonPivotQuotientFast_graded :
    BasisGradedSubmodule
      ((optionProduct Q E).filtration.associatedGradedBasis c ν hTarget) ν
      (optionNativeCommonPivotQuotientFast D E π eta js Q hQ U).toSubmodule :=
  (optionProduct D E).filtration.associatedGradedMap_image_graded
    (optionProduct Q E).filtration e μ hSource c ν hTarget
    (optionMarkedLieMap (L := M)
      (lieQuotientMap (D.filtration.pivotAnnihilatorIdeal π eta js)))
    (optionNativePivotQuotientMap_mem_layer D E π eta js Q hQ) U hU

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {ι κ L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s : ℕ}
    (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M s)
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)
    (U : LieSubalgebra ℚ F.AssociatedGraded)

noncomputable abbrev refilteredProjectionFiberProduct :=
  lieQuotientFiberProduct ((F.gradedRefiltration U).layerIdeal s)
    ((G.gradedRefiltration (U.map (F.associatedGradedMap G φ hφ))).layerIdeal s)
    (F.gradedRefiltrationMap G φ hφ U)
    (F.gradedRefiltrationMap_mem_layer G φ hφ U s)

variable (e : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
    (b : Basis κ ℚ M) (ν : κ → ℕ)
    (hG : ∀ j, G.layer j = Submodule.span ℚ (b '' {i | j ≤ ν i}))
    (hU : BasisGradedSubmodule (F.associatedGradedBasis e ω hF) ω U.toSubmodule)
    (hsurj : ∀ j, ∀ y ∈ G.layer j, ∃ x ∈ F.layer j, φ x = y)
    (htop : ∀ a ∈ U,
      basisGradeProjection (F.associatedGradedBasis e ω hF) ω s a = a →
      F.associatedGradedMap G φ hφ a = 0 → a = 0)

noncomputable def refilteredProjectionFiberEquiv :
    F.gradedRefiltrationSubalgebra U ≃ₗ⁅ℚ⁆ F.refilteredProjectionFiberProduct G φ hφ U :=
  (F.gradedRefiltration U).quotientFiberEquiv
    (G.gradedRefiltration (U.map (F.associatedGradedMap G φ hφ)))
    (F.gradedRefiltrationMap G φ hφ U)
    (F.gradedRefiltrationMap_mem_layer G φ hφ U)
    (fun x hx hz => Subtype.ext
      (F.gradedRefiltrationLayer_top_kernel_eq_zero G e ω hF φ hφ U htop x hx
        (congrArg Subtype.val hz)))
    (F.gradedRefiltrationMap_layer_surjective G e ω hF b ν hG φ hφ U hU hsurj s)

@[simp] theorem refilteredProjectionFiberEquiv_apply
    (x : F.gradedRefiltrationSubalgebra U) :
    (F.refilteredProjectionFiberEquiv G φ hφ U e ω hF b ν hG hU hsurj htop x).val =
      (lieQuotientMap ((F.gradedRefiltration U).layerIdeal s) x,
        F.gradedRefiltrationMap G φ hφ U x) := rfl

theorem refilteredProjectionFiberEquiv_symm_components
    (z : F.refilteredProjectionFiberProduct G φ hφ U) :
    let x := (F.refilteredProjectionFiberEquiv G φ hφ U e ω hF b ν hG hU hsurj htop).symm z
    lieQuotientMap ((F.gradedRefiltration U).layerIdeal s) x = z.val.1 ∧
      F.gradedRefiltrationMap G φ hφ U x = z.val.2 := by
  intro x
  have hz := congrArg Subtype.val
    ((F.refilteredProjectionFiberEquiv G φ hφ U e ω hF b ν hG hU hsurj htop).apply_symm_apply z)
  exact ⟨congrArg Prod.fst hz, congrArg Prod.snd hz⟩

theorem refilteredProjectionFiberEquiv_layer_surjective
    (j : ℕ) (z : F.refilteredProjectionFiberProduct G φ hφ U)
    (hq : z.val.1 ∈ ((F.gradedRefiltration U).layer j).map
      (lieQuotientMap ((F.gradedRefiltration U).layerIdeal s)).toLinearMap)
    (hp : z.val.2 ∈
      (G.gradedRefiltration (U.map (F.associatedGradedMap G φ hφ))).layer j) :
    ∃ x ∈ (F.gradedRefiltration U).layer j,
      F.refilteredProjectionFiberEquiv G φ hφ U e ω hF b ν hG hU hsurj htop x = z := by
  exact (F.gradedRefiltration U).quotientFiberEquiv_layer_surjective
    (G.gradedRefiltration (U.map (F.associatedGradedMap G φ hφ)))
    (F.gradedRefiltrationMap G φ hφ U)
    (F.gradedRefiltrationMap_mem_layer G φ hφ U)
    (fun x hx hz => Subtype.ext
      (F.gradedRefiltrationLayer_top_kernel_eq_zero G e ω hF φ hφ U htop x hx
        (congrArg Subtype.val hz)))
    (F.gradedRefiltrationMap_layer_surjective G e ω hF b ν hG φ hφ U hU hsurj s) j z hq hp

theorem refilteredProjectionFiberEquiv_mem_layer_iff
    (j : ℕ) (x : F.gradedRefiltrationSubalgebra U) :
    x ∈ (F.gradedRefiltration U).layer j ↔
      (F.refilteredProjectionFiberEquiv G φ hφ U e ω hF b ν hG hU hsurj htop x).val.1 ∈
        ((F.gradedRefiltration U).layer j).map
          (lieQuotientMap ((F.gradedRefiltration U).layerIdeal s)).toLinearMap ∧
      (F.refilteredProjectionFiberEquiv G φ hφ U e ω hF b ν hG hU hsurj htop x).val.2 ∈
        (G.gradedRefiltration (U.map (F.associatedGradedMap G φ hφ))).layer j := by
  exact (F.gradedRefiltration U).mem_layer_iff_quotient_and_projection
    (G.gradedRefiltration (U.map (F.associatedGradedMap G φ hφ)))
    (F.gradedRefiltrationMap G φ hφ U)
    (F.gradedRefiltrationMap_mem_layer G φ hφ U)
    (fun y hy hz => Subtype.ext
      (F.gradedRefiltrationLayer_top_kernel_eq_zero G e ω hF φ hφ U htop y hy
        (congrArg Subtype.val hz))) j x

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.JoinedFrequencyRefilteredTop
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module

theorem graded_top_kernel_iff_refiltered_top_kernel
    {ι L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s : ℕ}
    (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M s)
    (e : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)
    (U : LieSubalgebra ℚ F.AssociatedGraded) :
    (∀ a ∈ U, basisGradeProjection (F.associatedGradedBasis e ω hF) ω s a = a →
      F.associatedGradedMap G φ hφ a = 0 → a = 0) ↔
    (∀ x ∈ F.gradedRefiltrationLayer U s, φ x = 0 → x = 0) := by
  constructor
  · exact fun htop => F.gradedRefiltrationLayer_top_kernel_eq_zero G e ω hF φ hφ U htop
  · intro htop a ha hpure hzero
    obtain ⟨x, hx⟩ := F.exists_associatedGradedPieceMap_of_pure e ω hF s a hpure
    have hxU : (x : L) ∈ F.gradedRefiltrationLayer U s := by
      apply (F.mem_gradedRefiltrationLayer U s x).mpr
      exact ⟨x.property, hx.symm ▸ ha⟩
    have hpiece : G.associatedGradedPieceMap s ⟨φ x, hφ s x x.property⟩ = 0 := by
      rw [← F.associatedGradedMap_piece G φ hφ s x, hx]
      exact hzero
    have hφzero : φ x = 0 := by
      have hmem := (G.associatedGradedPieceMap_eq_zero_iff s
        ⟨φ x, hφ s x x.property⟩).mp hpiece
      rw [G.terminal] at hmem
      exact hmem
    have hxzero : x = 0 := Subtype.ext (htop x hxU hφzero)
    rw [← hx, hxzero, map_zero]

theorem joinedFrequency_graded_refiltered_top_kernel
    {ι L Y W J : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing Y] [LieAlgebra ℚ Y] [LieRing W] [LieAlgebra ℚ W] {s : ℕ}
    (F : NilpotentLieFiltration L s) (π : L →ₗ⁅ℚ⁆ Y)
    (eta : J → L →ₗ[ℚ] ℚ) (js : List J) (partner : J → W →ₗ[ℚ] ℚ)
    (H : NilpotentLieFiltration ((L ⧸ F.pivotAnnihilatorIdeal π eta js) × W) s)
    (G : NilpotentLieFiltration (Y × W) s)
    (e : Basis ι ℚ ((L ⧸ F.pivotAnnihilatorIdeal π eta js) × W)) (ω : ι → ℕ)
    (hH : ∀ j, H.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
    (hφ : ∀ j, ∀ x ∈ H.layer j, F.pivotProductMarkedMap π eta js x ∈ G.layer j)
    (U : LieSubalgebra ℚ H.AssociatedGraded)
    (hjoined : H.gradedRefiltrationLayer U s ≤ F.joinedFrequencyQuotientTop π eta js partner) :
    ∀ a ∈ U, basisGradeProjection (H.associatedGradedBasis e ω hH) ω s a = a →
      H.associatedGradedMap G (F.pivotProductMarkedMap π eta js) hφ a = 0 → a = 0 := by
  apply (H.graded_top_kernel_iff_refiltered_top_kernel G e ω hH
    (F.pivotProductMarkedMap π eta js) hφ U).mpr
  intro x hx hzero
  exact F.joinedFrequencyQuotientTop_kernel_eq_zero π eta js partner x (hjoined hx) hzero

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CommonPivotQuotientTop
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

section Product

variable {L W : Type*} [LieRing L] [LieAlgebra ℚ L]
  [LieRing W] [LieAlgebra ℚ W] {s : ℕ}

def prod (F : NilpotentLieFiltration L s) (P : NilpotentLieFiltration W s) :
    NilpotentLieFiltration (L × W) s where
  layer j := (F.layer j).prod (P.layer j)
  antitone := by
    intro i j hij x hx
    exact ⟨F.antitone hij hx.1, P.antitone hij hx.2⟩
  one_eq_top := by rw [F.one_eq_top, P.one_eq_top, Submodule.prod_top]
  lie_mem := by
    intro i j x y hx hy
    exact ⟨F.lie_mem hx.1 hy.1, P.lie_mem hx.2 hy.2⟩
  terminal := by rw [F.terminal, P.terminal, Submodule.prod_bot]

@[simp] theorem prod_layer (F : NilpotentLieFiltration L s)
    (P : NilpotentLieFiltration W s) (j : ℕ) :
    (F.prod P).layer j = (F.layer j).prod (P.layer j) := rfl

@[simp] theorem mem_prod_layer (F : NilpotentLieFiltration L s)
    (P : NilpotentLieFiltration W s) (j : ℕ) (x : L × W) :
    x ∈ (F.prod P).layer j ↔ x.1 ∈ F.layer j ∧ x.2 ∈ P.layer j := Iff.rfl

end Product

variable {L Y W J : Type*} [LieRing L] [LieAlgebra ℚ L]
  [LieRing Y] [LieAlgebra ℚ Y] [LieRing W] [LieAlgebra ℚ W] {s : ℕ}
  (F : NilpotentLieFiltration L s) (π : L →ₗ⁅ℚ⁆ Y)
  (eta : J → L →ₗ[ℚ] ℚ) (js : List J)

noncomputable def pivotQuotientFiltration :
    NilpotentLieFiltration (L ⧸ F.pivotAnnihilatorIdeal π eta js) s :=
  F.quotientLie (F.pivotAnnihilatorIdeal π eta js) (by rw [F.terminal]; exact bot_le)

@[simp] theorem pivotQuotientFiltration_layer (j : ℕ) :
    (F.pivotQuotientFiltration π eta js).layer j =
      (F.layer j).map (lieQuotientMap (F.pivotAnnihilatorIdeal π eta js)).toLinearMap := rfl

noncomputable def pivotProductQuotientFiltration (P : NilpotentLieFiltration W s) :
    NilpotentLieFiltration ((L ⧸ F.pivotAnnihilatorIdeal π eta js) × W) s :=
  (F.pivotQuotientFiltration π eta js).prod P

theorem pivotProductQuotientMap_mem_layer (P : NilpotentLieFiltration W s)
    (j : ℕ) (x : L × W) (hx : x ∈ (F.prod P).layer j) :
    F.pivotProductQuotientMap π eta js x ∈
      (F.pivotProductQuotientFiltration π eta js P).layer j := by
  exact ⟨⟨x.1, hx.1, rfl⟩, hx.2⟩

theorem pivotProductQuotientMap_layer_surjective (P : NilpotentLieFiltration W s)
    (j : ℕ) (y : (L ⧸ F.pivotAnnihilatorIdeal π eta js) × W)
    (hy : y ∈ (F.pivotProductQuotientFiltration π eta js P).layer j) :
    ∃ x ∈ (F.prod P).layer j, F.pivotProductQuotientMap π eta js x = y := by
  obtain ⟨x, hx, hxy⟩ := hy.1
  exact ⟨(x, y.2), ⟨hx, hy.2⟩, Prod.ext hxy rfl⟩

theorem pivotProductQuotientMap_layer_map (P : NilpotentLieFiltration W s) (j : ℕ) :
    ((F.prod P).layer j).map (F.pivotProductQuotientMap π eta js).toLinearMap =
      (F.pivotProductQuotientFiltration π eta js P).layer j := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact F.pivotProductQuotientMap_mem_layer π eta js P j x hx
  · intro hy
    obtain ⟨x, hx, hxy⟩ := F.pivotProductQuotientMap_layer_surjective π eta js P j y hy
    exact ⟨x, hx, hxy⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped TensorProduct

theorem frequency_zero_on_refilteredLayer_of_real
    {V : Type*} [LieRing V] [LieAlgebra ℚ V] {s : ℕ}
    (H : NilpotentLieFiltration V s) (U : LieSubalgebra ℚ H.AssociatedGraded)
    (η : V →ₗ[ℚ] ℚ) (k : ℕ)
    (hzero : ∀ x ∈ H.realGradedRefiltrationLayer U k, realifyFunctional η x = 0)
    (x : V) (hx : x ∈ H.gradedRefiltrationLayer U k) : η x = 0 := by
  have hz := hzero ((1 : ℝ) ⊗ₜ[ℚ] x) (Submodule.tmul_mem_baseChange_of_mem 1 hx)
  simp only [realifyFunctional_tmul, one_mul] at hz
  exact_mod_cast hz

variable {L V Y J κ κQ : Type*} [LieRing L] [LieAlgebra ℚ L]
  [LieRing V] [LieAlgebra ℚ V] [LieRing Y] [LieAlgebra ℚ Y] {s : ℕ}
  (F : NilpotentLieFiltration L s) (P : NilpotentLieFiltration V s)
  (π : L →ₗ⁅ℚ⁆ Y) (eta : J → L →ₗ[ℚ] ℚ) (js : List J)
  (partner : J → V →ₗ[ℚ] ℚ)
  (U : LieSubalgebra ℚ (F.prod P).AssociatedGraded)

noncomputable def commonPivotQuotientFast :
    LieSubalgebra ℚ (F.pivotProductQuotientFiltration π eta js P).AssociatedGraded :=
  U.map ((F.prod P).associatedGradedMap (F.pivotProductQuotientFiltration π eta js P)
    (F.pivotProductQuotientMap π eta js)
    (F.pivotProductQuotientMap_mem_layer π eta js P))

variable
  (hzero : ∀ j ∈ js, ∀ x ∈ (F.prod P).realGradedRefiltrationLayer U s,
    realifyFunctional ((eta j).comp (LinearMap.fst ℚ L V) +
      (partner j).comp (LinearMap.snd ℚ L V)) x = 0)

include hzero in

theorem commonFastTop_le_joinedFrequencyTop :
    (F.prod P).gradedRefiltrationLayer U s ≤ F.joinedFrequencyTop eta js partner := by
  intro x hx
  apply (F.mem_joinedFrequencyTop eta js partner x).mpr
  refine ⟨((F.prod P).gradedRefiltrationLayer_le U s hx).1, ?_⟩
  intro j hj
  exact (F.prod P).frequency_zero_on_refilteredLayer_of_real U _ s (hzero j hj) x hx

include hzero in

theorem commonFastTop_quotient_le_joinedFrequencyQuotientTop :
    ((F.prod P).gradedRefiltrationLayer U s).map
      (F.pivotProductQuotientMap π eta js).toLinearMap ≤
      F.joinedFrequencyQuotientTop π eta js partner :=
  Submodule.map_mono (F.commonFastTop_le_joinedFrequencyTop P eta js partner U hzero)

include hzero in

theorem commonFastTop_quotient_kernel_eq_zero
    (x : (L ⧸ F.pivotAnnihilatorIdeal π eta js) × V)
    (hx : x ∈ ((F.prod P).gradedRefiltrationLayer U s).map
      (F.pivotProductQuotientMap π eta js).toLinearMap)
    (hkernel : F.pivotProductMarkedMap π eta js x = 0) : x = 0 :=
  F.joinedFrequencyQuotientTop_kernel_eq_zero π eta js partner x
    (F.commonFastTop_quotient_le_joinedFrequencyQuotientTop P π eta js partner U hzero hx)
    hkernel

variable (e : Basis κ ℚ (L × V)) (μ : κ → ℕ)
  (hH : ∀ k, (F.prod P).layer k = Submodule.span ℚ (e '' {i | k ≤ μ i}))
  (q : Basis κQ ℚ ((L ⧸ F.pivotAnnihilatorIdeal π eta js) × V)) (ν : κQ → ℕ)
  (hQ : ∀ k, (F.pivotProductQuotientFiltration π eta js P).layer k =
    Submodule.span ℚ (q '' {i | k ≤ ν i}))
  (hU : BasisGradedSubmodule ((F.prod P).associatedGradedBasis e μ hH) μ U.toSubmodule)

include e μ hH q ν hQ hU in

theorem commonPivotQuotientFast_layer_eq (k : ℕ) :
    (F.pivotProductQuotientFiltration π eta js P).gradedRefiltrationLayer
      (F.commonPivotQuotientFast P π eta js U) k =
    ((F.prod P).gradedRefiltrationLayer U k).map
      (F.pivotProductQuotientMap π eta js).toLinearMap := by
  symm
  exact (F.prod P).gradedRefiltrationLayer_map
    (F.pivotProductQuotientFiltration π eta js P) e μ hH q ν hQ
    (F.pivotProductQuotientMap π eta js) (F.pivotProductQuotientMap_mem_layer π eta js P)
    U hU (F.pivotProductQuotientMap_layer_surjective π eta js P) k

include e μ hH q ν hQ hU in
theorem commonPivotQuotientFast_graded :
    BasisGradedSubmodule
      ((F.pivotProductQuotientFiltration π eta js P).associatedGradedBasis q ν hQ) ν
      (F.commonPivotQuotientFast P π eta js U).toSubmodule :=
  (F.prod P).associatedGradedMap_image_graded
    (F.pivotProductQuotientFiltration π eta js P) e μ hH q ν hQ
    (F.pivotProductQuotientMap π eta js) (F.pivotProductQuotientMap_mem_layer π eta js P)
    U hU

include hzero e μ hH q ν hQ hU in

theorem commonPivotQuotientFast_top_le :
    (F.pivotProductQuotientFiltration π eta js P).gradedRefiltrationLayer
      (F.commonPivotQuotientFast P π eta js U) s ≤
      F.joinedFrequencyQuotientTop π eta js partner := by
  rw [F.commonPivotQuotientFast_layer_eq P π eta js U e μ hH q ν hQ hU s]
  exact F.commonFastTop_quotient_le_joinedFrequencyQuotientTop P π eta js partner U hzero

include hzero e μ hH q ν hQ hU in

theorem commonPivotQuotientFast_top_kernel_eq_zero
    (x : (L ⧸ F.pivotAnnihilatorIdeal π eta js) × V)
    (hx : x ∈ (F.pivotProductQuotientFiltration π eta js P).gradedRefiltrationLayer
      (F.commonPivotQuotientFast P π eta js U) s)
    (hkernel : F.pivotProductMarkedMap π eta js x = 0) : x = 0 :=
  F.joinedFrequencyQuotientTop_kernel_eq_zero π eta js partner x
    (F.commonPivotQuotientFast_top_le P π eta js partner U hzero e μ hH q ν hQ hU hx)
    hkernel

include hzero e μ hH q ν hQ hU in

theorem commonPivotQuotientFast_graded_top_kernel
    (G : NilpotentLieFiltration (Y × V) s)
    (hmarked : ∀ k, ∀ x ∈ (F.pivotProductQuotientFiltration π eta js P).layer k,
      F.pivotProductMarkedMap π eta js x ∈ G.layer k) :
    ∀ a ∈ F.commonPivotQuotientFast P π eta js U,
      basisGradeProjection
        ((F.pivotProductQuotientFiltration π eta js P).associatedGradedBasis q ν hQ) ν s a = a →
      (F.pivotProductQuotientFiltration π eta js P).associatedGradedMap G
        (F.pivotProductMarkedMap π eta js) hmarked a = 0 → a = 0 :=
  F.joinedFrequency_graded_refiltered_top_kernel π eta js partner
    (F.pivotProductQuotientFiltration π eta js P) G q ν hQ hmarked
    (F.commonPivotQuotientFast P π eta js U)
    (F.commonPivotQuotientFast_top_le P π eta js partner U hzero e μ hH q ν hQ hU)

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.WeightedTranslationTwistedNiltest
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial Module NilpotentLieBCHGroup
open scoped NNReal TensorProduct

variable {m : ℕ} (w : Fin m → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
    (hwd : ∀ i, w i ≤ d) [Fintype (WeightedBasisIndex w d)] (M : ℕ) (hM : 0 < M)

noncomputable def weightedTranslationTwistedObservable (Ψ : PatchKernel m)
    (D₀ : MvPolynomial (Fin m) ℝ)
    (T : (Fin m → ℝ) → (Fin m → ZMod M) → ℂ) :
    (weightedTranslationResidueNilmanifold w d hw hwd M hM).Space → ℂ :=
  twistedBufferedTranslationQuotientPhase M Ψ D₀ T ∘
    weightedTranslationResiduePhaseQuotientMap w d hw hwd M hM

@[simp] theorem weightedTranslationTwistedObservable_mk (Ψ : PatchKernel m)
    (D₀ : MvPolynomial (Fin m) ℝ)
    (T : (Fin m → ℝ) → (Fin m → ZMod M) → ℂ)
    (g : (weightedFiltration w d hwd).realification.Group) :
    weightedTranslationTwistedObservable w d hw hwd M hM Ψ D₀ T (QuotientGroup.mk g) =
      twistedBufferedTranslationPhase M Ψ D₀ T (bchRealTranslationHom w d hwd g) := rfl

theorem weightedTranslationTwistedObservable_norm_le_one (Ψ : PatchKernel m)
    (D₀ : MvPolynomial (Fin m) ℝ)
    (T : (Fin m → ℝ) → (Fin m → ZMod M) → ℂ) (hT : ∀ x r, ‖T x r‖ ≤ 1)
    (g : (weightedTranslationResidueNilmanifold w d hw hwd M hM).Space) :
    ‖weightedTranslationTwistedObservable w d hw hwd M hM Ψ D₀ T g‖ ≤ 1 :=
  twistedBufferedTranslationQuotientPhase_norm_le_one M Ψ D₀ T hT _

variable [TopologicalSpace (ℝ ⊗[ℚ] weightedSubalgebra w d)]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] weightedSubalgebra w d)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] weightedSubalgebra w d)]
    [T2Space (ℝ ⊗[ℚ] weightedSubalgebra w d)]

theorem weightedTranslationTwistedObservable_lipschitz
    (hd : 0 < d) (Ψ : PatchKernel m) (D₀ : MvPolynomial (Fin m) ℝ) (A K : ℝ≥0)
    (hdegree : D₀.totalDegree ≤ d) (hD : realPolynomialMass D₀ ≤ A)
    (T : (Fin m → ℝ) → (Fin m → ZMod M) → ℂ)
    (hT : ∀ x r, ‖T x r‖ ≤ 1) (hLip : ∀ r, LipschitzWith K (fun x => T x r)) :
    letI := (weightedTranslationResidueNilmanifold w d hw hwd M hM).metricSpace
    LipschitzWith (2 * twistedBufferedTranslationTermLip w d Ψ A K)
      (weightedTranslationTwistedObservable w d hw hwd M hM Ψ D₀ T) := by
  let e := (weightedOrderedBasis w d hw).baseChange ℝ
  let : FiniteDimensional ℝ (ℝ ⊗[ℚ] weightedSubalgebra w d) := e.finiteDimensional_of_finite
  let := rightMetricSpace
    (hnil := (weightedFiltration w d hwd).realification.lowerCentralSeries_eq_bot) e
  let := rightMetricSpace_isIsometricSMul
    (hnil := (weightedFiltration w d hwd).realification.lowerCentralSeries_eq_bot) e
  exact rightCosetMetricSpace_lipschitz_lift
    (weightedTranslationResidueNilmanifold w d hw hwd M hM).realLattice
    (weightedTranslationResidueNilmanifold w d hw hwd M hM).realLattice_closed_discrete.1
    (weightedTranslationTwistedObservable w d hw hwd M hM Ψ D₀ T)
    (twistedBufferedTranslationPhase_lipschitz w d hw hd hwd M Ψ D₀ A K hdegree hD T hT hLip)

noncomputable def weightedTranslationTwistedNiltest {U : Type*} (ω : U → ℕ)
    (hd : 0 < d) (Ψ : PatchKernel m) (D₀ : MvPolynomial (Fin m) ℝ) (A K : ℝ≥0)
    (hdegree : D₀.totalDegree ≤ d) (hD : realPolynomialMass D₀ ≤ A)
    (T : (Fin m → ℝ) → (Fin m → ZMod M) → ℂ)
    (hT : ∀ x r, ‖T x r‖ ≤ 1) (hLip : ∀ r, LipschitzWith K (fun x => T x r))
    (q : (weightedFiltration w d hwd).realification.PolynomialOrbit ω) :
    (weightedTranslationResidueNilmanifold w d hw hwd M hM).Niltest ω where
  orbit := q
  observable := weightedTranslationTwistedObservable w d hw hwd M hM Ψ D₀ T
  normBound := 1
  lipBound := 2 * twistedBufferedTranslationTermLip w d Ψ A K
  norm_le := weightedTranslationTwistedObservable_norm_le_one w d hw hwd M hM Ψ D₀ T hT
  lipschitz := weightedTranslationTwistedObservable_lipschitz
    w d hw hwd M hM hd Ψ D₀ A K hdegree hD T hT hLip

@[simp] theorem weightedTranslationTwistedNiltest_eval {U : Type*} (ω : U → ℕ)
    (hd : 0 < d) (Ψ : PatchKernel m) (D₀ : MvPolynomial (Fin m) ℝ) (A K : ℝ≥0)
    (hdegree : D₀.totalDegree ≤ d) (hD : realPolynomialMass D₀ ≤ A)
    (T : (Fin m → ℝ) → (Fin m → ZMod M) → ℂ)
    (hT : ∀ x r, ‖T x r‖ ≤ 1) (hLip : ∀ r, LipschitzWith K (fun x => T x r))
    (q : (weightedFiltration w d hwd).realification.PolynomialOrbit ω) (t : U → ℤ) :
    (weightedTranslationTwistedNiltest w d hw hwd M hM ω hd Ψ D₀ A K hdegree hD T hT hLip q).eval t =
      twistedBufferedTranslationPhase M Ψ D₀ T (bchRealTranslationHom w d hwd
        ((weightedFiltration w d hwd).realification.polynomialOrbitEval ω t q)) := rfl

@[simp] theorem weightedTranslationTwistedNiltest_evalReal {U : Type*} (ω : U → ℕ)
    (hd : 0 < d) (Ψ : PatchKernel m) (D₀ : MvPolynomial (Fin m) ℝ) (A K : ℝ≥0)
    (hdegree : D₀.totalDegree ≤ d) (hD : realPolynomialMass D₀ ≤ A)
    (T : (Fin m → ℝ) → (Fin m → ZMod M) → ℂ)
    (hT : ∀ x r, ‖T x r‖ ≤ 1) (hLip : ∀ r, LipschitzWith K (fun x => T x r))
    (q : (weightedFiltration w d hwd).realification.PolynomialOrbit ω) (t : U → ℝ) :
    (weightedTranslationTwistedNiltest w d hw hwd M hM ω hd Ψ D₀ A K hdegree hD T hT hLip q).evalReal t =
      twistedBufferedTranslationPhase M Ψ D₀ T (bchRealTranslationHom w d hwd
        ((weightedFiltration w d hwd).realification.polynomialOrbitRealEval ω t q)) := rfl

theorem weightedTranslationTwistedNiltest_complexity {U : Type*} (ω : U → ℕ)
    (hd : 0 < d) (Ψ : PatchKernel m) (D₀ : MvPolynomial (Fin m) ℝ) (A K : ℝ≥0)
    (hdegree : D₀.totalDegree ≤ d) (hD : realPolynomialMass D₀ ≤ A)
    (T : (Fin m → ℝ) → (Fin m → ZMod M) → ℂ)
    (hT : ∀ x r, ‖T x r‖ ≤ 1) (hLip : ∀ r, LipschitzWith K (fun x => T x r))
    (q : (weightedFiltration w d hwd).realification.PolynomialOrbit ω) {p : ℝ}
    (hgeometry : (weightedTranslationResidueNilmanifold w d hw hwd M hM).GeometryComplexityLE p)
    (hbound : Real.log (3 + (2 * twistedBufferedTranslationTermLip w d Ψ A K : ℝ≥0)) ≤ p) :
    (weightedTranslationTwistedNiltest w d hw hwd M hM ω hd Ψ D₀ A K hdegree hD T hT hLip q).ComplexityLE p := by
  refine ⟨hgeometry, ?_⟩
  simpa only [weightedTranslationTwistedNiltest, NNReal.coe_one,
    show (2 : ℝ) + 1 = 3 by norm_num] using hbound

end Erdos3.PolynomialTranslationLie

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ComparisonAmbient
noncomputable section
namespace OAI

section

namespace Erdos3.MultidegreeLieFiltration

open scoped TensorProduct

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)

noncomputable def realSquarefreeLayerMap (a : SquarefreeIndex ι) :
    (F.layer (blockDegree π a.val)).baseChange ℝ →ₗ[ℝ] (ℝ ⊗[ℚ] F.SquarefreeAlgebra π) :=
  ((F.squarefreeLayerMap π a).baseChange ℝ).comp
    (realificationSubmoduleEquiv (F.layer (blockDegree π a.val))).symm.toLinearMap

theorem realSquarefreeLayerMap_tmul (a : SquarefreeIndex ι) (r : ℝ)
    (v : F.layer (blockDegree π a.val)) :
    F.realSquarefreeLayerMap π a
      (realificationSubmoduleEquiv (F.layer (blockDegree π a.val)) (r ⊗ₜ[ℚ] v)) =
      r ⊗ₜ[ℚ] F.squarefreeLayerMap π a v := by
  simp only [realSquarefreeLayerMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul]

theorem realSquarefreeLayerMap_zero (a : SquarefreeIndex ι) (ha : a.val = 0)
    (v : (F.layer (blockDegree π a.val)).baseChange ℝ) :
    F.realSquarefreeLayerMap π a v = 0 := by
  obtain ⟨x, rfl⟩ := (realificationSubmoduleEquiv (F.layer (blockDegree π a.val))).surjective v
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    rw [F.realSquarefreeLayerMap_tmul, F.squarefreeLayerMap_zero π a ha,
      TensorProduct.tmul_zero]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

theorem realSquarefreeLayerMap_mem (a : SquarefreeIndex ι)
    (v : (F.layer (blockDegree π a.val)).baseChange ℝ) :
    F.realSquarefreeLayerMap π a v ∈
      (F.squarefreeMultidegreeLayer π (fun i => a.val i)).baseChange ℝ := by
  obtain ⟨x, rfl⟩ := (realificationSubmoduleEquiv (F.layer (blockDegree π a.val))).surjective v
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    rw [F.realSquarefreeLayerMap_tmul]
    exact Submodule.tmul_mem_baseChange_of_mem r (F.squarefreeLayerMap_mem π a x)
  | add x y hx hy =>
    simpa only [map_add] using
      ((F.squarefreeMultidegreeLayer π (fun i => a.val i)).baseChange ℝ).add_mem hx hy

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial
open scoped TensorProduct

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)

noncomputable def realBlockCoefficient (p : F.realification.adaptedLieSubalgebra)
    (a : SquarefreeIndex ι) : (F.layer (blockDegree π a.val)).baseChange ℝ :=
  ⟨coefficients p.val (blockExponent π a.val), p.property (blockExponent π a.val)⟩

noncomputable def realPolarizedCoefficient (p : F.realification.adaptedLieSubalgebra)
    (a : SquarefreeIndex ι) : ℝ ⊗[ℚ] F.SquarefreeAlgebra π :=
  (multidegreeFactorial (blockDegree π a.val) : ℚ) •
    F.realSquarefreeLayerMap π a (F.realBlockCoefficient π p a)

theorem realPolarizedCoefficient_zero (p : F.realification.adaptedLieSubalgebra)
    (a : SquarefreeIndex ι) (ha : a.val = 0) : F.realPolarizedCoefficient π p a = 0 := by
  rw [realPolarizedCoefficient, F.realSquarefreeLayerMap_zero π a ha, smul_zero]

theorem realPolarizedCoefficient_mem (p : F.realification.adaptedLieSubalgebra)
    (a : SquarefreeIndex ι) :
    F.realPolarizedCoefficient π p a ∈
      (F.squarefreeMultidegreeFiltration π).realification.layer (fun i => a.val i) :=
  ((F.squarefreeMultidegreeFiltration π).realification.layer _).smul_mem _
    (F.realSquarefreeLayerMap_mem π a (F.realBlockCoefficient π p a))

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open scoped TensorProduct

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)

noncomputable def realSquarefreeInclusion :
    (ℝ ⊗[ℚ] F.SquarefreeAlgebra π) →ₗ[ℝ] (ℝ ⊗[ℚ] SquarefreePolynomial ι L) :=
  (F.squarefreeAdaptedSubalgebra π).toSubmodule.subtype.baseChange ℝ

theorem realSquarefreeInclusion_injective : Function.Injective (F.realSquarefreeInclusion π) :=
  realification_subtype_injective (F.squarefreeAdaptedSubalgebra π).toSubmodule

theorem realSquarefreeInclusion_layerMap (a : SquarefreeIndex ι) (ha : a.val ≠ 0)
    (v : (F.layer (blockDegree π a.val)).baseChange ℝ) :
    F.realSquarefreeInclusion π (F.realSquarefreeLayerMap π a v) =
      (squarefreeMonomial a).baseChange ℝ v.val := by
  obtain ⟨x, rfl⟩ := (realificationSubmoduleEquiv (F.layer (blockDegree π a.val))).surjective v
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    rw [F.realSquarefreeLayerMap_tmul]
    change r ⊗ₜ[ℚ] (F.squarefreeLayerMap π a x).val = r ⊗ₜ[ℚ] squarefreeMonomial a x.val
    rw [F.squarefreeLayerMap_coe π a ha]
  | add x y hx hy => simpa only [map_add, Submodule.coe_add] using congrArg₂ (· + ·) hx hy

theorem realSquarefreeInclusion_permute (e : Equiv.Perm ι) (he : ∀ i, π (e i) = π i)
    (x : ℝ ⊗[ℚ] F.SquarefreeAlgebra π) :
    F.realSquarefreeInclusion π ((F.squarefreeBlockPermute π e he).toLinearMap.baseChange ℝ x) =
      (squarefreePermute (L := L) e).toLinearMap.baseChange ℝ (F.realSquarefreeInclusion π x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r x => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3

open VectorPolynomial
open scoped TensorProduct

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]

theorem realSquarefreePermute_monomial (e : Equiv.Perm ι) (a : SquarefreeIndex ι)
    (x : ℝ ⊗[ℚ] L) :
    (squarefreePermute (L := L) e).toLinearMap.baseChange ℝ
        ((squarefreeMonomial a).baseChange ℝ x) =
      (squarefreeMonomial (SquarefreeIndex.permute e a)).baseChange ℝ x := by
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    simp only [LinearMap.baseChange_tmul, LinearEquiv.coe_coe, squarefreePermute_monomial]
  | add x y hx hy => simp only [map_add, hx, hy]

namespace MultidegreeLieFiltration

variable {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)

theorem realPolarizedCoefficient_inclusion (p : F.realification.adaptedLieSubalgebra)
    (a : SquarefreeIndex ι) (ha : a.val ≠ 0) :
    F.realSquarefreeInclusion π (F.realPolarizedCoefficient π p a) =
      (multidegreeFactorial (blockDegree π a.val) : ℚ) •
        (squarefreeMonomial a).baseChange ℝ (coefficients p.val (blockExponent π a.val)) := by
  rw [realPolarizedCoefficient, LinearMap.map_smul_of_tower,
    F.realSquarefreeInclusion_layerMap π a ha]
  rfl

theorem realPolarizedCoefficient_permute (p : F.realification.adaptedLieSubalgebra)
    (e : Equiv.Perm ι) (he : ∀ i, π (e i) = π i) (a : SquarefreeIndex ι) :
    (F.squarefreeBlockPermute π e he).toLinearMap.baseChange ℝ (F.realPolarizedCoefficient π p a) =
      F.realPolarizedCoefficient π p (SquarefreeIndex.permute e a) := by
  by_cases ha : a.val = 0
  · rw [F.realPolarizedCoefficient_zero π p a ha,
      F.realPolarizedCoefficient_zero π p _ ((SquarefreeIndex.permute_zero_iff e a).mpr ha),
      map_zero]
  · have hea : (SquarefreeIndex.permute e a).val ≠ 0 :=
      fun h => ha ((SquarefreeIndex.permute_zero_iff e a).mp h)
    apply F.realSquarefreeInclusion_injective π
    rw [F.realSquarefreeInclusion_permute, F.realPolarizedCoefficient_inclusion π p a ha,
      F.realPolarizedCoefficient_inclusion π p _ hea, LinearMap.map_smul_of_tower,
      realSquarefreePermute_monomial, SquarefreeIndex.permute_blockDegree π e he a,
      blockExponent_permute π e he a]

end MultidegreeLieFiltration
end Erdos3

end

section

namespace Erdos3.MultidegreeLieFiltration

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)

noncomputable def comparisonSubalgebra : LieSubalgebra ℚ (L × F.SquarefreeAlgebra π) :=
  { F.comparisonLayer π 1 with
    lie_mem' := fun hx hy => F.comparisonLayer_antitone π (by decide : 1 ≤ 1 + 1)
      (F.comparisonLayer_lie_mem π hx hy) }

noncomputable def comparisonFiltration :
    NilpotentLieFiltration (F.comparisonSubalgebra π) (max s (Fintype.card ι)) where
  layer n := (F.comparisonLayer π n).comap (F.comparisonSubalgebra π).incl.toLinearMap
  antitone := fun _ _ h _ hx => F.comparisonLayer_antitone π h hx
  one_eq_top := by
    apply top_unique
    intro x _
    exact x.property
  lie_mem := fun hx hy => F.comparisonLayer_lie_mem π hx hy
  terminal := by
    apply bot_unique
    intro x hx
    change x = 0
    apply Subtype.ext
    change x.val = (0 : L × F.SquarefreeAlgebra π)
    have h : x.val ∈ F.comparisonLayer π (max s (Fintype.card ι) + 1) := hx
    simpa only [F.comparisonLayer_terminal, Submodule.mem_bot] using h

theorem mem_comparisonFiltration_layer (n : ℕ) (x : F.comparisonSubalgebra π) :
    x ∈ (F.comparisonFiltration π).layer n ↔ x.val ∈ F.comparisonLayer π n := Iff.rfl

noncomputable def comparisonFirst : F.comparisonSubalgebra π →ₗ⁅ℚ⁆ L :=
  (LieHom.fst ℚ L (F.SquarefreeAlgebra π)).comp (F.comparisonSubalgebra π).incl

noncomputable def comparisonSecond : F.comparisonSubalgebra π →ₗ⁅ℚ⁆ F.SquarefreeAlgebra π :=
  (LieHom.snd ℚ L (F.SquarefreeAlgebra π)).comp (F.comparisonSubalgebra π).incl

theorem comparisonFirst_mem_layer (n : ℕ) {x : F.comparisonSubalgebra π}
    (hx : x ∈ (F.comparisonFiltration π).layer n) : F.comparisonFirst π x ∈ F.ordinary.layer n :=
  (F.comparisonLayer_le_product π n hx).1

theorem comparisonSecond_mem_layer (n : ℕ) {x : F.comparisonSubalgebra π}
    (hx : x ∈ (F.comparisonFiltration π).layer n) :
    F.comparisonSecond π x ∈ F.squarefreeDegreeLayer π n :=
  (F.comparisonLayer_le_product π n hx).2

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open scoped BigOperators

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)

noncomputable def comparisonGraphLift (a : σ → ℕ) (ha : a ≠ 0) :
    F.layer a →ₗ[ℚ] F.comparisonSubalgebra π where
  toFun x := ⟨F.comparisonGraph π a ha x, F.comparisonGraph_mem_layer π 1 a ha (by
    by_contra h
    have hs : (∑ i, a i) = 0 := by omega
    apply ha
    funext i
    change a i = 0
    exact (Finset.sum_eq_zero_iff.mp hs) i (Finset.mem_univ i)) x⟩
  map_add' x y := Subtype.ext (map_add (F.comparisonGraph π a ha) x y)
  map_smul' r x := Subtype.ext (map_smul (F.comparisonGraph π a ha) r x)

theorem comparisonGraphLift_first (a : σ → ℕ) (ha : a ≠ 0) (x : F.layer a) :
    F.comparisonFirst π (F.comparisonGraphLift π a ha x) = x.val := rfl

theorem comparisonGraphLift_second (a : σ → ℕ) (ha : a ≠ 0) (x : F.layer a) :
    F.comparisonSecond π (F.comparisonGraphLift π a ha x) = F.blockLayerMap π a ha x := rfl

theorem comparisonGraphLift_mem_degree (a : σ → ℕ) (ha : a ≠ 0) (x : F.layer a) :
    F.comparisonGraphLift π a ha x ∈ (F.comparisonFiltration π).layer (∑ i, a i) :=
  F.comparisonGraph_mem_layer π _ a ha le_rfl x

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)

noncomputable def comparisonFiltrationLayerEquiv (n : ℕ) (hn : 1 ≤ n) :
    (F.comparisonFiltration π).layer n ≃ₗ[ℚ] F.comparisonLayer π n where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, F.comparisonLayer_antitone π hn x.property⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open scoped TensorProduct BigOperators

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)

noncomputable def realComparisonGraphLift (a : σ → ℕ) (ha : a ≠ 0) :
    (F.layer a).baseChange ℝ →ₗ[ℝ] (ℝ ⊗[ℚ] F.comparisonSubalgebra π) :=
  ((F.comparisonGraphLift π a ha).baseChange ℝ).comp
    (realificationSubmoduleEquiv (F.layer a)).symm.toLinearMap

theorem realComparisonGraphLift_tmul (a : σ → ℕ) (ha : a ≠ 0) (r : ℝ) (x : F.layer a) :
    F.realComparisonGraphLift π a ha (realificationSubmoduleEquiv (F.layer a) (r ⊗ₜ[ℚ] x)) =
      r ⊗ₜ[ℚ] F.comparisonGraphLift π a ha x := by
  simp only [realComparisonGraphLift, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul]

theorem realComparisonGraphLift_first (a : σ → ℕ) (ha : a ≠ 0)
    (x : (F.layer a).baseChange ℝ) :
    realificationLieHom (F.comparisonFirst π) (F.realComparisonGraphLift π a ha x) = x.val := by
  obtain ⟨y, rfl⟩ := (realificationSubmoduleEquiv (F.layer a)).surjective x
  induction y using TensorProduct.inductionOn with
  | tmul r y =>
    rw [F.realComparisonGraphLift_tmul, realificationLieHom_tmul, F.comparisonGraphLift_first]
    rfl
  | add y z hy hz => simpa only [map_add, Submodule.coe_add] using congrArg₂ (· + ·) hy hz

theorem realComparisonGraphLift_second (a : σ → ℕ) (ha : a ≠ 0)
    (x : (F.layer a).baseChange ℝ) :
    F.realSquarefreeInclusion π
        (realificationLieHom (F.comparisonSecond π) (F.realComparisonGraphLift π a ha x)) =
      (factorialBlockMonomial π a).baseChange ℝ x.val := by
  obtain ⟨y, rfl⟩ := (realificationSubmoduleEquiv (F.layer a)).surjective x
  induction y using TensorProduct.inductionOn with
  | tmul r y =>
    rw [F.realComparisonGraphLift_tmul, realificationLieHom_tmul, F.comparisonGraphLift_second]
    change r ⊗ₜ[ℚ] (F.blockLayerMap π a ha y).val = r ⊗ₜ[ℚ] factorialBlockMonomial π a y.val
    rw [F.blockLayerMap_coe]
  | add y z hy hz => simpa only [map_add, Submodule.coe_add] using congrArg₂ (· + ·) hy hz

theorem realComparisonGraphLift_mem_degree (a : σ → ℕ) (ha : a ≠ 0)
    (x : (F.layer a).baseChange ℝ) :
    F.realComparisonGraphLift π a ha x ∈ (F.comparisonFiltration π).realification.layer (∑ i, a i) := by
  change F.realComparisonGraphLift π a ha x ∈ ((F.comparisonFiltration π).layer (∑ i, a i)).baseChange ℝ
  obtain ⟨y, rfl⟩ := (realificationSubmoduleEquiv (F.layer a)).surjective x
  induction y using TensorProduct.inductionOn with
  | tmul r y =>
    rw [F.realComparisonGraphLift_tmul]
    exact Submodule.tmul_mem_baseChange_of_mem r (F.comparisonGraphLift_mem_degree π a ha y)
  | add y z hy hz =>
    simpa only [map_add] using (((F.comparisonFiltration π).layer (∑ i, a i)).baseChange ℝ).add_mem hy hz

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial
open scoped TensorProduct

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)

noncomputable def realComparisonCoefficient (p : F.realification.adaptedLieSubalgebra)
    (a : σ →₀ ℕ) : ℝ ⊗[ℚ] F.comparisonSubalgebra π := by
  classical
  exact if ha : a = 0 then 0 else
    F.realComparisonGraphLift π (fun i => a i)
      (fun h => ha (Finsupp.ext fun i => congrFun h i))
      ⟨coefficients p.val a, p.property a⟩

theorem realComparisonCoefficient_zero_index (p : F.realification.adaptedLieSubalgebra) :
    F.realComparisonCoefficient π p 0 = 0 := by
  simp [realComparisonCoefficient]

theorem realComparisonCoefficient_zero_value (p : F.realification.adaptedLieSubalgebra)
    (a : σ →₀ ℕ) (h : coefficients p.val a = 0) : F.realComparisonCoefficient π p a = 0 := by
  by_cases ha : a = 0
  · subst a
    exact F.realComparisonCoefficient_zero_index π p
  · rw [realComparisonCoefficient, dite_eq_right ha]
    have hz : (⟨coefficients p.val a, p.property a⟩ :
        (F.layer (fun i => a i)).baseChange ℝ) = 0 := Subtype.ext h
    rw [hz, map_zero]

theorem realComparisonCoefficient_mem (p : F.realification.adaptedLieSubalgebra) (a : σ →₀ ℕ) :
    F.realComparisonCoefficient π p a ∈
      (F.comparisonFiltration π).realification.layer (Finsupp.weight (fun _ => 1) a) := by
  by_cases ha : a = 0
  · subst a
    rw [F.realComparisonCoefficient_zero_index]
    exact Submodule.zero_mem _
  · rw [realComparisonCoefficient, dite_eq_right ha]
    have h := F.realComparisonGraphLift_mem_degree π (fun i => a i)
      (fun h => ha (Finsupp.ext fun i => congrFun h i))
      ⟨coefficients p.val a, p.property a⟩
    simpa only [Finsupp.weight_eq_sum, smul_eq_mul, mul_one] using h

end Erdos3.MultidegreeLieFiltration

end

section

universe u v

namespace Erdos3.RationalFilteredNilmanifold

variable {ι : Type v} [Fintype ι] {L₀ H : Type u} {L : ι → Type u}
  [LieRing L₀] [LieAlgebra ℚ L₀] [LieRing H] [LieAlgebra ℚ H]
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
  {s d₀ : ℕ} {d : ι → ℕ}
  (D₀ : RationalFilteredNilmanifold L₀ s d₀)
  (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))

theorem optionProductMap_point_logHeight
    (φ₀ : H →ₗ⁅ℚ⁆ L₀) (φ : ∀ i, H →ₗ⁅ℚ⁆ L i) (x : H) {p : ℝ}
    (h₀ : ∀ i, rationalLogHeight (D₀.basis.repr (φ₀ x) i) ≤ p)
    (hφ : ∀ a i, rationalLogHeight ((D a).basis.repr (φ a x) i) ≤ p) :
    ∀ i, rationalLogHeight
      ((optionProduct D₀ D).basis.repr (optionProductMap φ₀ φ x) i) ≤ p := by
  intro i
  dsimp only [optionProduct]
  rw [productFinBasis_repr]
  generalize hz : (Fintype.equivFin (Σ i : Option ι, Fin (optionDimension d₀ d i))).symm i = z
  rcases z with ⟨a, k⟩
  cases a with
  | none => exact h₀ k
  | some a => exact hφ a k

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.MultidegreeLieFiltration

open scoped TensorProduct

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)

theorem comparisonFirst_real_mem_layer (n : ℕ) (x : ℝ ⊗[ℚ] F.comparisonSubalgebra π)
    (hx : x ∈ (F.comparisonFiltration π).realification.layer n) :
    realificationLieHom (F.comparisonFirst π) x ∈ F.ordinary.realification.layer n :=
  (F.comparisonFiltration π).realificationLieHom_mem_layer F.ordinary (F.comparisonFirst π)
    (fun j _ hj => F.comparisonFirst_mem_layer π j hj) n x hx

theorem comparisonSecond_real_mem_layer (n : ℕ) (x : ℝ ⊗[ℚ] F.comparisonSubalgebra π)
    (hx : x ∈ (F.comparisonFiltration π).realification.layer n) :
    realificationLieHom (F.comparisonSecond π) x ∈
      (F.squarefreeOrdinaryFiltration π).realification.layer n :=
  (F.comparisonFiltration π).realificationLieHom_mem_layer (F.squarefreeOrdinaryFiltration π)
    (F.comparisonSecond π) (fun j _ hj => F.comparisonSecond_mem_layer π j hj) n x hx

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

variable {σ : Type} {L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound)

noncomputable def comparisonAmbient (p : ℝ) (B : ℕ) (hB : 0 < B)
    (hstable : M.SquarefreeGridStable p B) :=
  optionProduct (D.raiseStep (Nat.le_max_left s (Fintype.card (ReplicatedIndex bound))))
    (fun _ : PUnit.{1} => (M.squarefreeModel p B hB hstable).raiseStep
      (Nat.le_max_right s (Fintype.card (ReplicatedIndex bound))))

noncomputable def comparisonToAmbient :=
  optionProductMap (M.filtration.comparisonFirst (fun i : ReplicatedIndex bound => i.1))
    (fun _ : PUnit.{1} => M.filtration.comparisonSecond (fun i : ReplicatedIndex bound => i.1))

theorem comparisonToAmbient_injective : Function.Injective M.comparisonToAmbient := by
  intro x y h
  apply Subtype.ext
  exact Prod.ext (congrFun h none) (congrFun h (some PUnit.unit))

theorem comparisonAmbient_geometry {p q : ℝ} (B : ℕ) (hB : 0 < B)
    (hstable : M.SquarefreeGridStable p B) (hD : D.GeometryComplexityLE p)
    (hE : (M.squarefreeModel p B hB hstable).GeometryComplexityLE q) :
    (M.comparisonAmbient p B hB hstable).GeometryComplexityLE ((p + q + 4) ^ 2) := by
  have hp : 0 ≤ p := (Nat.cast_nonneg d).trans hD.1
  have hq : 0 ≤ q := (Nat.cast_nonneg _).trans hE.1
  have h := optionProduct_geometry
    (D.raiseStep (Nat.le_max_left s (Fintype.card (ReplicatedIndex bound))))
    (fun _ : PUnit.{1} => (M.squarefreeModel p B hB hstable).raiseStep
      (Nat.le_max_right s (Fintype.card (ReplicatedIndex bound))))
    (p := p + q + 1) (by linarith)
    (by simpa only [Fintype.card_punit, Nat.cast_one] using
      (show (1 : ℝ) ≤ p + q + 1 by linarith))
    ((D.raiseStep_geometry _ hD).mono _ (by linarith))
    (fun _ => ((M.squarefreeModel p B hB hstable).raiseStep_geometry _ hE).mono _ (by linarith))
  simpa only [comparisonAmbient, show p + q + 1 + 3 = p + q + 4 by ring] using h

theorem comparisonAmbient_point_logHeight (p : ℝ) (B : ℕ) (hB : 0 < B)
    (hstable : M.SquarefreeGridStable p B)
    (x : M.filtration.comparisonSubalgebra (fun i : ReplicatedIndex bound => i.1))
    {q : ℝ} (hx : ∀ k, rationalLogHeight
      ((D.basis.prod (M.squarefreeFinBasis p)).repr x.val k) ≤ q) :
    ∀ k, rationalLogHeight
      ((M.comparisonAmbient p B hB hstable).basis.repr (M.comparisonToAmbient x) k) ≤ q := by
  apply optionProductMap_point_logHeight
  · exact fun k => hx (Sum.inl k)
  · exact fun _ k => hx (Sum.inr k)

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.PivotAnnihilatorFrequencyCode
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open CircleFourier
open scoped TensorProduct BigOperators

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d}

theorem exists_positive_fourier_projection (T : D.Niltest (fun _ : Unit => 1))
    {p rho tau B : ℝ} (hp : 0 ≤ p) (hT : T.UnitIntervalValued) (hTc : T.ComplexityLE p)
    (hrho : 0 < rho) (hrhop : rho⁻¹ ≤ Real.exp p) (htau : 0 ≤ tau) (hB : 0 ≤ B)
    {N : ℕ} [NeZero N] (weight : ZMod N → ℂ) (hweight : ∀ x, ‖weight x‖ ≤ B) :
    ∃ (J : Type) (inst : Fintype J), letI := inst
    ∃ (eta : J → L →ₗ[ℚ] ℚ) (U : J → D.Niltest (fun _ : Unit => 1))
      (S : D.Niltest (fun _ : Unit => 1)),
      (Fintype.card J : ℝ) ≤ Real.exp (verticalDecompositionBudget p) ∧
      (∀ j i, rationalLogHeight (eta j (D.basis i)) ≤ verticalDecompositionBudget p) ∧
      (∀ j, (U j).ComplexityLE p ∧ (U j).orbit = T.orbit) ∧
      (∀ j (z : D.RealGroup), z ∈ D.filtration.realification.subgroup s → ∀ x,
        (U j).observable (z • x) =
          character ((realifyFunctional (eta j) z.coord : ℝ) : CircleFourier.Circle) * (U j).observable x) ∧
      (∀ x, ‖(∑ j, (U j).observable x) - T.observable x‖ ≤ rho) ∧
      S.UnitIntervalValued ∧ S.ComplexityLE p ∧ S.orbit = T.orbit ∧
      (∀ z : D.RealGroup, z ∈ D.filtration.realification.subgroup s →
        (∀ j, tau < ‖𝔼 n, weight n * (U j).evalCyclic N (fun _ => n)‖ →
          realifyFunctional (eta j) z.coord = 0) →
        ∀ x, S.observable (z • x) = S.observable x) ∧
      ‖(𝔼 n, weight n * T.evalCyclic N (fun _ => n)) -
        (𝔼 n, weight n * S.evalCyclic N (fun _ => n))‖ ≤
          2 * B * rho + Real.exp (verticalDecompositionBudget p) * tau := by
  obtain ⟨J, inst, eta, U, hcard, hheight, hU, hvertical, _, _, happrox, _⟩ :=
    T.exists_controlled_vertical_decomposition hp hTc rho hrho hrhop
  let := inst
  obtain ⟨S, hS, hSc, hSo, hinv, herr⟩ := T.exists_positive_frequency_projection_of_decomposition
    hT hTc eta U (fun j => (hU j).2) hvertical weight hB htau hweight
    (fun x => by simpa only [norm_sub_rev] using happrox x)
  refine ⟨J, inst, eta, U, S, hcard, hheight, hU, hvertical, happrox, hS, hSc, hSo, hinv, ?_⟩
  exact herr.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcard htau))

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3

open Module
open scoped Classical

variable {V J : Type*} [AddCommGroup V] [Module ℚ V]

def frequencyCodeKernel (P : Submodule ℚ V) (eta : J → V →ₗ[ℚ] ℚ)
    {D : ℕ} (code : Fin D → Option J) : Submodule ℚ V :=
  finiteFrequencyKernel P (fun i => (code i).elim 0 eta) (List.finRange D)

theorem mem_frequencyCodeKernel (P : Submodule ℚ V) (eta : J → V →ₗ[ℚ] ℚ)
    {D : ℕ} (code : Fin D → Option J) (v : V) :
    v ∈ frequencyCodeKernel P eta code ↔ v ∈ P ∧
      ∀ i j, code i = some j → eta j v = 0 := by
  simp only [frequencyCodeKernel, mem_finiteFrequencyKernel, List.mem_finRange, forall_true_left]
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro h i j hij
    simpa only [hij, Option.elim_some] using h i
  · intro h i
    cases hi : code i with
    | none => simp
    | some j => simpa only [Option.elim_some] using h i j hi

theorem exists_frequency_basis_code [FiniteDimensional ℚ V]
    (P : Submodule ℚ V) (eta : J → V →ₗ[ℚ] ℚ) (js : List J) :
    ∃ code : Fin (finrank ℚ P) → Option J,
      (∀ i j, code i = some j → j ∈ js) ∧
      finiteFrequencyKernel P eta js = frequencyCodeKernel P eta code := by
  obtain ⟨m, hm, index, hindex, hlin, hspan⟩ := exists_restricted_frequency_basis P eta js
  let code : Fin (finrank ℚ P) → Option J := fun i =>
    if hi : i.val < m then some (index ⟨i.val, hi⟩) else none
  have hkernel : finiteFrequencyKernel P eta js =
      finiteFrequencyKernel P (fun i => eta (index i)) (List.finRange m) := by
    apply finiteFrequencyKernel_eq_of_span_eq
    rw [restrictedFrequencySpan_finRange]
    exact hspan.symm
  refine ⟨code, ?_, ?_⟩
  · intro i j hij
    dsimp only [code] at hij
    split_ifs at hij with hi
    · cases hij
      exact hindex _
  · rw [hkernel]
    ext v
    rw [mem_finiteFrequencyKernel, mem_frequencyCodeKernel]
    simp only [List.mem_finRange, forall_true_left]
    refine and_congr_right (fun _ => ?_)
    constructor
    · intro h i j hij
      dsimp only [code] at hij
      split_ifs at hij with hi
      · cases hij
        exact h _
    · intro h i
      let k : Fin (finrank ℚ P) := ⟨i.val, lt_of_lt_of_le i.isLt hm⟩
      apply h k (index i)
      simp only [code, k, i.isLt, dite_true]

theorem exists_common_frequency_kernel [FiniteDimensional ℚ V]
    {Ω : Type*} [Fintype Ω] [Fintype J]
    (law : FiniteProbabilityWeights Ω) (productive : Finset Ω)
    (P : Submodule ℚ V) (eta : J → V →ₗ[ℚ] ℚ) (js : Ω → List J) :
    ∃ (code : Fin (finrank ℚ P) → Option J) (retained : Finset Ω),
      retained ⊆ productive ∧
      law.mass productive / (Fintype.card J + 1) ^ finrank ℚ P ≤ law.mass retained ∧
      ∀ a ∈ retained, (∀ i j, code i = some j → j ∈ js a) ∧
        finiteFrequencyKernel P eta (js a) = frequencyCodeKernel P eta code := by
  choose code hmem hkernel using fun a => exists_frequency_basis_code P eta (js a)
  obtain ⟨c, hc⟩ := law.exists_code_fiber_mass productive code
  refine ⟨c, productive.filter (fun a => code a = c), Finset.filter_subset _ _, ?_, ?_⟩
  · have hcard : (Fintype.card (Fin (finrank ℚ P) → Option J) : ℝ) =
        (Fintype.card J + 1 : ℝ) ^ finrank ℚ P := by simp
    rw [hcard] at hc
    convert hc using 1; try rfl
    congr 1
    ext a
    simp only [Finset.mem_filter]
  · intro a ha
    have he := (Finset.mem_filter.mp ha).2
    rw [← he]
    exact ⟨hmem a, hkernel a⟩

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct

theorem exists_restricted_frequency_basis_real_kernel
    {V J : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (P : Submodule ℚ V) (eta : J → V →ₗ[ℚ] ℚ) (js : List J) :
    ∃ m : ℕ, m ≤ finrank ℚ P ∧ ∃ indices : Fin m → J,
      (∀ i, indices i ∈ js) ∧
      LinearIndependent ℚ (fun i => (eta (indices i)).comp P.subtype) ∧
      ∀ x ∈ P.baseChange ℝ,
        (∀ j ∈ js, realifyFunctional (eta j) x = 0) ↔
          ∀ i, realifyFunctional (eta (indices i)) x = 0 := by
  obtain ⟨m, hm, indices, hmem, hlin, hspan⟩ := exists_restricted_frequency_basis P eta js
  have hK : finiteFrequencyKernel P eta js =
      finiteFrequencyKernel P (fun i => eta (indices i)) (List.finRange m) := by
    apply finiteFrequencyKernel_eq_of_span_eq
    rw [restrictedFrequencySpan_finRange]
    exact hspan.symm
  refine ⟨m, hm, indices, hmem, hlin, ?_⟩
  intro x hx
  constructor
  · intro h
    have hk := (mem_real_finiteFrequencyKernel P eta js x).mpr ⟨hx, h⟩
    rw [hK] at hk
    have hsel := (mem_real_finiteFrequencyKernel P (fun i => eta (indices i)) (List.finRange m) x).mp hk
    exact fun i => hsel.2 i (by simp)
  · intro h
    have hk := (mem_real_finiteFrequencyKernel P (fun i => eta (indices i)) (List.finRange m) x).mpr
      ⟨hx, fun i _ => h i⟩
    rw [← hK] at hk
    exact ((mem_real_finiteFrequencyKernel P eta js x).mp hk).2

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open Module CircleFourier
open scoped TensorProduct BigOperators

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d}

theorem exists_bounded_positive_fourier_basis (T : D.Niltest (fun _ : Unit => 1))
    {p rho tau B : ℝ} (hp : 0 ≤ p) (hT : T.UnitIntervalValued) (hTc : T.ComplexityLE p)
    (hcap : T.normBound ≤ 1) (hrho : 0 < rho) (hrhop : rho⁻¹ ≤ Real.exp p)
    (htau : 0 ≤ tau) (hB : 0 ≤ B) {N : ℕ} [NeZero N]
    (weight : ZMod N → ℂ) (hweight : ∀ x, ‖weight x‖ ≤ B) :
    ∃ (J : Type) (inst : Fintype J), letI := inst
    ∃ (eta : J → L →ₗ[ℚ] ℚ) (U : J → D.Niltest (fun _ : Unit => 1))
      (S : D.Niltest (fun _ : Unit => 1)) (m : ℕ) (indices : Fin m → J),
      (Fintype.card J : ℝ) ≤ Real.exp (verticalDecompositionBudget p) ∧
      (∀ j i, rationalLogHeight (eta j (D.basis i)) ≤ verticalDecompositionBudget p) ∧
      (∀ j, (U j).ComplexityLE p ∧ (U j).orbit = T.orbit ∧ (U j).normBound ≤ 1) ∧
      (∀ j z, z ∈ D.filtration.realification.subgroup s → ∀ x,
        (U j).observable (z • x) =
          character ((realifyFunctional (eta j) z.coord : ℝ) : CircleFourier.Circle) * (U j).observable x) ∧
      m ≤ d ∧
      (∀ i, tau < ‖𝔼 n, weight n * (U (indices i)).evalCyclic N (fun _ => n)‖) ∧
      LinearIndependent ℚ (fun i => (eta (indices i)).comp (D.filtration.layer s).subtype) ∧
      S.UnitIntervalValued ∧ S.ComplexityLE p ∧ S.orbit = T.orbit ∧
      (∀ z : D.RealGroup, z ∈ D.filtration.realification.subgroup s →
        (∀ i, realifyFunctional (eta (indices i)) z.coord = 0) →
        ∀ x, S.observable (z • x) = S.observable x) ∧
      ‖(𝔼 n, weight n * T.evalCyclic N (fun _ => n)) -
        (𝔼 n, weight n * S.evalCyclic N (fun _ => n))‖ ≤
          2 * B * rho + Real.exp (verticalDecompositionBudget p) * tau := by
  classical
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  obtain ⟨J, inst, eta, U, hcard, hheight, hU, hvertical, _, happrox, _⟩ :=
    T.exists_vertical_decomposition_preserving_bounds hp hTc hrho hrhop
  let := inst
  obtain ⟨S, hS, hSc, hSo, hinv, herr⟩ := T.exists_positive_frequency_projection_of_decomposition
    hT hTc eta U (fun j => (hU j).2.1) hvertical weight hB htau hweight
      (fun x => by simpa only [norm_sub_rev] using happrox x)
  let active : Finset J := Finset.univ.filter
    (fun j => tau < ‖𝔼 n, weight n * (U j).evalCyclic N (fun _ => n)‖)
  let js := active.toList
  obtain ⟨m, hm, indices, hindices, hlin, hkernel⟩ :=
    exists_restricted_frequency_basis_real_kernel (D.filtration.layer s) eta js
  have hmd : m ≤ d := hm.trans (by
    simpa only [finrank_eq_card_basis D.basis, Fintype.card_fin] using (D.filtration.layer s).finrank_le)
  refine ⟨J, inst, eta, U, S, m, indices, hcard, hheight, ?_, hvertical, hmd, ?_, hlin,
    hS, hSc, hSo, ?_, ?_⟩
  · intro j
    refine ⟨(hU j).1, (hU j).2.1, ?_⟩
    rw [(hU j).2.2.1]
    exact hcap
  · intro i
    simpa only [js, active, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
      using hindices i
  · intro z hz hbasis x
    apply hinv z hz _ x
    have hfull := (hkernel z.coord hz).mpr hbasis
    intro j hj
    exact hfull j (by simpa only [js, active, Finset.mem_toList, Finset.mem_filter,
      Finset.mem_univ, true_and] using hj)
  · exact herr.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcard htau))

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3

open Module
open scoped Classical TensorProduct

variable {V J : Type*} [AddCommGroup V] [Module ℚ V]

def frequencyCodeIndices {D : ℕ} (code : Fin D → Option J) : List J :=
  (List.ofFn code).filterMap id

theorem mem_frequencyCodeIndices {D : ℕ} (code : Fin D → Option J) (j : J) :
    j ∈ frequencyCodeIndices code ↔ ∃ i, code i = some j := by
  simp only [frequencyCodeIndices, List.mem_filterMap, List.mem_ofFn]
  constructor
  · rintro ⟨x, ⟨i, rfl⟩, hx⟩
    exact ⟨i, hx⟩
  · rintro ⟨i, hi⟩
    exact ⟨code i, ⟨i, rfl⟩, hi⟩

theorem finiteFrequencyKernel_codeIndices (P : Submodule ℚ V)
    (eta : J → V →ₗ[ℚ] ℚ) {D : ℕ} (code : Fin D → Option J) :
    finiteFrequencyKernel P eta (frequencyCodeIndices code) = frequencyCodeKernel P eta code := by
  ext x
  rw [mem_finiteFrequencyKernel, mem_frequencyCodeKernel]
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro h i j hij
    exact h j ((mem_frequencyCodeIndices code j).mpr ⟨i, hij⟩)
  · intro h j hj
    obtain ⟨i, hi⟩ := (mem_frequencyCodeIndices code j).mp hj
    exact h i j hi

theorem restrictedFrequencySpan_eq_of_kernel_eq [FiniteDimensional ℚ V]
    {I : Type*} (P : Submodule ℚ V) (eta : J → V →ₗ[ℚ] ℚ) (js : List J)
    (xi : I → V →ₗ[ℚ] ℚ) (is : List I)
    (hker : finiteFrequencyKernel P eta js = finiteFrequencyKernel P xi is) :
    restrictedFrequencySpan P eta js = restrictedFrequencySpan P xi is := by
  have hco : (restrictedFrequencySpan P eta js).dualCoannihilator =
      (restrictedFrequencySpan P xi is).dualCoannihilator := by
    ext x
    rw [mem_restrictedFrequencySpan_coannihilator,
      mem_restrictedFrequencySpan_coannihilator, hker]
  calc
    _ = (restrictedFrequencySpan P eta js).dualCoannihilator.dualAnnihilator :=
      Subspace.dualCoannihilator_dualAnnihilator_eq.symm
    _ = (restrictedFrequencySpan P xi is).dualCoannihilator.dualAnnihilator := by rw [hco]
    _ = _ := Subspace.dualCoannihilator_dualAnnihilator_eq

theorem exists_common_significant_frequency_basis [FiniteDimensional ℚ V]
    {H : Type*} [Fintype H] [Fintype J]
    (law : FiniteProbabilityWeights H) (productive : Finset H)
    (hproductive : 0 < law.mass productive)
    (P : Submodule ℚ V) (eta : J → V →ₗ[ℚ] ℚ) (significant : H → Finset J)
    (D : ℕ) (hD : finrank ℚ P ≤ D) :
    ∃ (m : ℕ) (indices : Fin m → J) (retained : Finset H),
      m ≤ finrank ℚ P ∧ m ≤ D ∧
      LinearIndependent ℚ (fun i => (eta (indices i)).comp P.subtype) ∧
      retained ⊆ productive ∧
      law.mass productive / (Fintype.card J + 1 : ℝ) ^ D ≤ law.mass retained ∧
      0 < law.mass retained ∧
      ∀ h ∈ retained,
        (∀ i, indices i ∈ significant h) ∧
        restrictedFrequencySpan P eta (significant h).toList =
          Submodule.span ℚ (Set.range (fun i => (eta (indices i)).comp P.subtype)) ∧
        finiteFrequencyKernel P eta (significant h).toList =
          finiteFrequencyKernel P (fun i => eta (indices i)) (List.finRange m) ∧
        ∀ x ∈ P.baseChange ℝ,
          (∀ j ∈ significant h, realifyFunctional (eta j) x = 0) ↔
            ∀ i, realifyFunctional (eta (indices i)) x = 0 := by
  obtain ⟨code, retained, hsub, hmass, hfixed⟩ :=
    exists_common_frequency_kernel law productive P eta (fun h => (significant h).toList)
  obtain ⟨m, hm, indices, hindices, hlin, hspan⟩ :=
    exists_restricted_frequency_basis P eta (frequencyCodeIndices code)
  have hkernel : finiteFrequencyKernel P eta (frequencyCodeIndices code) =
      finiteFrequencyKernel P (fun i => eta (indices i)) (List.finRange m) := by
    apply finiteFrequencyKernel_eq_of_span_eq
    rw [restrictedFrequencySpan_finRange]
    exact hspan.symm
  have hmass' : law.mass productive / (Fintype.card J + 1 : ℝ) ^ D ≤
      law.mass retained := by
    apply le_trans _ hmass
    apply div_le_div_of_nonneg_left (law.mass_nonneg productive) (by positivity)
    exact pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) hD
  refine ⟨m, indices, retained, hm, hm.trans hD, hlin, hsub, hmass',
    (div_pos hproductive (by positivity)).trans_le hmass', ?_⟩
  intro h hh
  have hk : finiteFrequencyKernel P eta (significant h).toList =
      finiteFrequencyKernel P (fun i => eta (indices i)) (List.finRange m) := by
    rw [(hfixed h hh).2, ← finiteFrequencyKernel_codeIndices]
    exact hkernel
  refine ⟨?_, ?_, hk, ?_⟩
  · intro i
    obtain ⟨k, hk⟩ := (mem_frequencyCodeIndices code (indices i)).mp (hindices i)
    exact Finset.mem_toList.mp ((hfixed h hh).1 k (indices i) hk)
  · have hs := restrictedFrequencySpan_eq_of_kernel_eq P eta (significant h).toList
      (fun i => eta (indices i)) (List.finRange m) hk
    simpa only [restrictedFrequencySpan_finRange] using hs
  · intro x hx
    have heq : x ∈ (finiteFrequencyKernel P eta (significant h).toList).baseChange ℝ ↔
        x ∈ (finiteFrequencyKernel P (fun i => eta (indices i)) (List.finRange m)).baseChange ℝ := by
      rw [hk]
    simpa only [mem_real_finiteFrequencyKernel, hx, true_and,
      Finset.mem_toList, List.mem_finRange, forall_true_left] using heq

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open Module CircleFourier
open scoped TensorProduct BigOperators

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d}

theorem exists_positive_fourier_projection_basis (T : D.Niltest (fun _ : Unit => 1))
    {p rho tau B : ℝ} (hp : 0 ≤ p) (hT : T.UnitIntervalValued) (hTc : T.ComplexityLE p)
    (hrho : 0 < rho) (hrhop : rho⁻¹ ≤ Real.exp p) (htau : 0 ≤ tau) (hB : 0 ≤ B)
    {N : ℕ} [NeZero N] (weight : ZMod N → ℂ) (hweight : ∀ x, ‖weight x‖ ≤ B) :
    ∃ (J : Type) (inst : Fintype J), letI := inst
    ∃ (eta : J → L →ₗ[ℚ] ℚ) (U : J → D.Niltest (fun _ : Unit => 1))
      (S : D.Niltest (fun _ : Unit => 1)) (m : ℕ) (indices : Fin m → J),
      (Fintype.card J : ℝ) ≤ Real.exp (verticalDecompositionBudget p) ∧
      (∀ j i, rationalLogHeight (eta j (D.basis i)) ≤ verticalDecompositionBudget p) ∧
      (∀ j, (U j).ComplexityLE p ∧ (U j).orbit = T.orbit) ∧
      (∀ j (z : D.RealGroup), z ∈ D.filtration.realification.subgroup s → ∀ x,
        (U j).observable (z • x) =
          character ((realifyFunctional (eta j) z.coord : ℝ) : CircleFourier.Circle) * (U j).observable x) ∧
      m ≤ d ∧
      (∀ i, tau < ‖𝔼 n, weight n * (U (indices i)).evalCyclic N (fun _ => n)‖) ∧
      LinearIndependent ℚ (fun i => (eta (indices i)).comp (D.filtration.layer s).subtype) ∧
      S.UnitIntervalValued ∧ S.ComplexityLE p ∧ S.orbit = T.orbit ∧
      (∀ z : D.RealGroup, z ∈ D.filtration.realification.subgroup s →
        (∀ i, realifyFunctional (eta (indices i)) z.coord = 0) →
        ∀ x, S.observable (z • x) = S.observable x) ∧
      ‖(𝔼 n, weight n * T.evalCyclic N (fun _ => n)) -
        (𝔼 n, weight n * S.evalCyclic N (fun _ => n))‖ ≤
          2 * B * rho + Real.exp (verticalDecompositionBudget p) * tau := by
  classical
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  obtain ⟨J, inst, eta, U, S, hcard, hheight, hU, hvertical, _, hS, hSc, hSo, hinv, herr⟩ :=
    T.exists_positive_fourier_projection hp hT hTc hrho hrhop htau hB weight hweight
  let := inst
  let active : Finset J := Finset.univ.filter
    (fun j => tau < ‖𝔼 n, weight n * (U j).evalCyclic N (fun _ => n)‖)
  let js := active.toList
  obtain ⟨m, hm, indices, hindices, hlin, hkernel⟩ :=
    exists_restricted_frequency_basis_real_kernel (D.filtration.layer s) eta js
  have hmd : m ≤ d := hm.trans (by
    simpa only [finrank_eq_card_basis D.basis, Fintype.card_fin] using (D.filtration.layer s).finrank_le)
  refine ⟨J, inst, eta, U, S, m, indices, hcard, hheight, hU, hvertical, hmd, ?_, hlin,
    hS, hSc, hSo, ?_, herr⟩
  · intro i
    simpa only [js, active, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
      using hindices i
  · intro z hz hbasis x
    apply hinv z hz _ x
    have hfull := (hkernel z.coord hz).mpr hbasis
    intro j hj
    exact hfull j (by simpa only [js, active, Finset.mem_toList, Finset.mem_filter,
      Finset.mem_univ, true_and] using hj)

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3.NilpotentLieFiltration

variable {L Y J : Type*} [LieRing L] [LieAlgebra ℚ L]
  [LieRing Y] [LieAlgebra ℚ Y] {s n : ℕ}
  (F : NilpotentLieFiltration L s) (π : L →ₗ⁅ℚ⁆ Y)
  (eta : J → L →ₗ[ℚ] ℚ) (code : Fin n → Option J)

theorem pivotAnnihilatorIdeal_codeIndices
    (hK : frequencyCodeKernel (F.layer s ⊓ LinearMap.ker π.toLinearMap) eta code ≤
      F.layer s) :
    F.pivotAnnihilatorIdeal π eta (frequencyCodeIndices code) =
      F.topSubspaceIdeal
        (frequencyCodeKernel (F.layer s ⊓ LinearMap.ker π.toLinearMap) eta code) hK := by
  ext x
  change x ∈ finiteFrequencyKernel (F.layer s ⊓ LinearMap.ker π.toLinearMap) eta
      (frequencyCodeIndices code) ↔
    x ∈ frequencyCodeKernel (F.layer s ⊓ LinearMap.ker π.toLinearMap) eta code
  rw [finiteFrequencyKernel_codeIndices]

theorem quotientLie_heq_of_ideal_eq {I I' : LieIdeal ℚ L} (h : I = I')
    {t : ℕ} (hI : F.layer (t + 1) ≤ I.toSubmodule)
    (hI' : F.layer (t + 1) ≤ I'.toSubmodule) :
    HEq (F.quotientLie I hI) (F.quotientLie I' hI') := by
  subst I'
  rfl

theorem pivotQuotientFiltration_codeIndices_heq
    (hK : frequencyCodeKernel (F.layer s ⊓ LinearMap.ker π.toLinearMap) eta code ≤
      F.layer s)
    (hI : F.layer (s + 1) ≤ (F.topSubspaceIdeal
      (frequencyCodeKernel (F.layer s ⊓ LinearMap.ker π.toLinearMap) eta code) hK).toSubmodule) :
    HEq (F.pivotQuotientFiltration π eta (frequencyCodeIndices code))
      (F.quotientLie (F.topSubspaceIdeal
        (frequencyCodeKernel (F.layer s ⊓ LinearMap.ker π.toLinearMap) eta code) hK) hI) :=
  F.quotientLie_heq_of_ideal_eq (F.pivotAnnihilatorIdeal_codeIndices π eta code hK) _ hI

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.ControlledReplicatedFrequency
noncomputable section
namespace OAI

section

namespace Erdos3.MultidegreeLieFiltration

open Module

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

noncomputable def replicatedFrequency (η : L →ₗ[ℚ] ℚ) :
    F.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1) →ₗ[ℚ] ℚ :=
  η.comp ((F.layer bound).subtype.comp F.replicatedTopCoefficient)

theorem replicatedFrequency_apply (η : L →ₗ[ℚ] ℚ)
    (x : F.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1)) :
    F.replicatedFrequency η x =
      η (squarefreePolynomialEquiv x.val (SquarefreeIndex.full (ReplicatedIndex bound))) := rfl

theorem replicatedFrequency_permute (η : L →ₗ[ℚ] ℚ) (e : Equiv.Perm (ReplicatedIndex bound))
    (he : ∀ j, (e j).1 = j.1)
    (x : F.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1)) :
    F.replicatedFrequency η (F.squarefreeBlockPermute (fun j : ReplicatedIndex bound => j.1) e he x) =
      F.replicatedFrequency η x := by
  change η (squarefreePolynomialEquiv (squarefreePermute e x.val) _) = _
  rw [squarefreePermute_coefficient, SquarefreeIndex.permute_symm, SquarefreeIndex.permute_full]
  rfl

variable {κ : SquarefreeIndex (ReplicatedIndex bound) → Type*}
  (b : ∀ a, Basis (κ a) ℚ (F.squarefreeCoefficientLayer (fun j : ReplicatedIndex bound => j.1) a))

theorem replicatedFrequency_basis_full (η : L →ₗ[ℚ] ℚ)
    (j : κ (SquarefreeIndex.full (ReplicatedIndex bound))) :
    F.replicatedFrequency η
        (F.squarefreeBasis (fun j : ReplicatedIndex bound => j.1) b ⟨SquarefreeIndex.full _, j⟩) =
      η (b (SquarefreeIndex.full _) j).val := by
  rw [F.replicatedFrequency_apply, F.squarefreeBasis_coefficient_self]

theorem replicatedFrequency_basis_ne (η : L →ₗ[ℚ] ℚ) (a : SquarefreeIndex (ReplicatedIndex bound))
    (ha : a ≠ SquarefreeIndex.full (ReplicatedIndex bound)) (j : κ a) :
    F.replicatedFrequency η (F.squarefreeBasis (fun j : ReplicatedIndex bound => j.1) b ⟨a, j⟩) = 0 := by
  rw [F.replicatedFrequency_apply, F.squarefreeBasis_coefficient_ne _ b a _ ha, map_zero]

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

theorem replicatedTopCoefficient_blockLayerMap (hb : bound ≠ 0) (x : F.layer bound) :
    F.replicatedTopCoefficient (F.blockLayerMap (fun j : ReplicatedIndex bound => j.1) bound hb x) =
      (multidegreeFactorial bound : ℚ) • x := by
  classical
  apply Subtype.ext
  rw [F.replicatedTopCoefficient_apply, F.blockLayerMap_coe,
    factorialBlockMonomial_coefficient, replicated_blockDegree_full, ite_eq_left rfl]
  rfl

theorem replicatedFrequency_blockLayerMap_top (η : L →ₗ[ℚ] ℚ)
    (hb : bound ≠ 0) (x : F.layer bound) :
    F.replicatedFrequency η (F.blockLayerMap (fun j : ReplicatedIndex bound => j.1) bound hb x) =
      (multidegreeFactorial bound : ℚ) * η x.val := by
  change η (F.replicatedTopCoefficient (F.blockLayerMap _ bound hb x)).val = _
  rw [F.replicatedTopCoefficient_blockLayerMap hb x]
  exact map_smul η _ x.val

theorem replicatedFrequency_blockLayerMap_ne (η : L →ₗ[ℚ] ℚ)
    (a : σ → ℕ) (ha : a ≠ 0) (hab : a ≠ bound) (x : F.layer a) :
    F.replicatedFrequency η (F.blockLayerMap (fun j : ReplicatedIndex bound => j.1) a ha x) = 0 := by
  classical
  rw [F.replicatedFrequency_apply, F.blockLayerMap_coe,
    factorialBlockMonomial_coefficient, replicated_blockDegree_full,
    ite_eq_right (Ne.symm hab), map_zero]

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open scoped BigOperators

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

theorem comparisonLayer_top_frequency (hstep : s = ∑ i, bound i) (η : L →ₗ[ℚ] ℚ)
    {z : L × F.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1)}
    (hz : z ∈ F.comparisonLayer (fun j : ReplicatedIndex bound => j.1) s) :
    (multidegreeFactorial bound : ℚ) * η z.1 = F.replicatedFrequency η z.2 := by
  have hterminal : F.comparisonProductLayer (fun j : ReplicatedIndex bound => j.1) (s + 1) = ⊥ := by
    have h := F.comparisonProductLayer_terminal (fun j : ReplicatedIndex bound => j.1)
    simpa only [replicatedIndex_card, ← hstep, max_self] using h
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hz
  have hu0 : u = 0 := by simpa only [hterminal, Submodule.mem_bot] using hu
  rw [hu0, zero_add]
  refine F.comparisonGraphLayer_induction (fun j : ReplicatedIndex bound => j.1) s
    (P := fun z => (multidegreeFactorial bound : ℚ) * η z.1 = F.replicatedFrequency η z.2) hv ?_ ?_ ?_
  · intro a ha hsa x
    by_cases hab : a ≤ bound
    · have heq : a = bound := by
        funext i
        apply le_antisymm (hab i)
        by_contra hi
        have hlt : a i < bound i := Nat.lt_of_not_ge hi
        have hsum : (∑ j, a j) < ∑ j, bound j :=
          Finset.sum_lt_sum (fun j _ => hab j) ⟨i, Finset.mem_univ i, hlt⟩
        omega
      subst a
      exact (F.replicatedFrequency_blockLayerMap_top η ha x).symm
    · have hx0 : x = 0 := by
        apply Subtype.ext
        have h : x.val ∈ (⊥ : Submodule ℚ L) := F.terminal a hab ▸ x.property
        exact (Submodule.mem_bot ℚ).mp h
      rw [hx0, map_zero]
      simp only [Prod.fst_zero, Prod.snd_zero, map_zero, mul_zero]
  · simp only [Prod.fst_zero, Prod.snd_zero, map_zero, mul_zero]
  · intro x y hx hy
    change (multidegreeFactorial bound : ℚ) * η (x.1 + y.1) = F.replicatedFrequency η (x.2 + y.2)
    rw [map_add, map_add, mul_add, hx, hy]

theorem comparisonTop_frequency (hstep : s = ∑ i, bound i) (η : L →ₗ[ℚ] ℚ)
    {z : F.comparisonSubalgebra (fun j : ReplicatedIndex bound => j.1)}
    (hz : z ∈ (F.comparisonFiltration (fun j : ReplicatedIndex bound => j.1)).layer s) :
    (multidegreeFactorial bound : ℚ) * η (F.comparisonFirst (fun j : ReplicatedIndex bound => j.1) z) =
      F.replicatedFrequency η (F.comparisonSecond (fun j : ReplicatedIndex bound => j.1) z) :=
  F.comparisonLayer_top_frequency hstep η hz

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open scoped TensorProduct BigOperators

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

theorem realComparisonTop_frequency (hstep : s = ∑ i, bound i) (η : L →ₗ[ℚ] ℚ)
    {z : ℝ ⊗[ℚ] F.comparisonSubalgebra (fun j : ReplicatedIndex bound => j.1)}
    (hz : z ∈ (F.comparisonFiltration (fun j : ReplicatedIndex bound => j.1)).realification.layer s) :
    (multidegreeFactorial bound : ℝ) * realifyFunctional η
        (realificationLieHom (F.comparisonFirst (fun j : ReplicatedIndex bound => j.1)) z) =
      realifyFunctional (F.replicatedFrequency η)
        (realificationLieHom (F.comparisonSecond (fun j : ReplicatedIndex bound => j.1)) z) := by
  change z ∈ ((F.comparisonFiltration (fun j : ReplicatedIndex bound => j.1)).layer s).baseChange ℝ at hz
  obtain ⟨y, rfl⟩ := hz
  induction y using TensorProduct.inductionOn with
  | tmul r y =>
    simp only [LinearMap.baseChange_tmul, realificationLieHom_tmul, realifyFunctional_tmul]
    change (multidegreeFactorial bound : ℝ) *
      (r * (η (F.comparisonFirst (fun j : ReplicatedIndex bound => j.1) y.val) : ℝ)) =
      r * (F.replicatedFrequency η
        (F.comparisonSecond (fun j : ReplicatedIndex bound => j.1) y.val) : ℝ)
    have h := F.comparisonTop_frequency hstep η y.property
    have hr : (multidegreeFactorial bound : ℝ) *
        (η (F.comparisonFirst (fun j : ReplicatedIndex bound => j.1) y.val) : ℝ) =
        (F.replicatedFrequency η
          (F.comparisonSecond (fun j : ReplicatedIndex bound => j.1) y.val) : ℝ) := by
      exact_mod_cast h
    rw [← hr]
    ring
  | add y w hy hw => simp only [map_add, mul_add, hy, hw]

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3

def replicatedFrequencyHeight (d H : ℕ) : ℕ := (d + 1) * (H * H) ^ d

theorem replicatedFrequencyHeight_pos (d : ℕ) {H : ℕ} (hH : 1 ≤ H) :
    0 < replicatedFrequencyHeight d H := by
  have hHpos : 0 < H := by omega
  unfold replicatedFrequencyHeight
  positivity

namespace RationalFilteredNilmanifold.MultidegreeStructure

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound)

theorem replicatedFrequency_basis_height {p : ℝ} (hM : M.ComplexityLE p) (η : L →ₗ[ℚ] ℚ)
    (hη : ∀ i, rationalLogHeight (η (D.basis i)) ≤ p) (j : M.SquarefreeBasisIndex) :
    RationalHeightLE (M.filtration.replicatedFrequency η (M.squarefreeBasis p j))
      (replicatedFrequencyHeight d ⌈Real.exp p⌉₊) := by
  rcases j with ⟨a, k⟩
  by_cases ha : a = SquarefreeIndex.full (ReplicatedIndex bound)
  · subst a
    change RationalHeightLE (M.filtration.replicatedFrequency η
      (M.filtration.squarefreeBasis _ (M.squarefreeCoefficientBasis p) ⟨_, k⟩)) _
    rw [M.filtration.replicatedFrequency_basis_full]
    have h := linearFunctional_coordinate_height D.basis η
      (fun i => rationalHeightLE_ceil_exp (hη i)) _ (M.squarefreeCoefficientBasis_height hM _ k)
    simp only [Fintype.card_fin] at h
    exact h
  · change RationalHeightLE (M.filtration.replicatedFrequency η
      (M.filtration.squarefreeBasis _ (M.squarefreeCoefficientBasis p) ⟨a, k⟩)) _
    rw [M.filtration.replicatedFrequency_basis_ne (M.squarefreeCoefficientBasis p) η a ha k]
    exact rationalHeightLE_zero (replicatedFrequencyHeight_pos d (one_le_ceil_exp p))

theorem replicatedFrequency_finBasis_height {p : ℝ} (hM : M.ComplexityLE p) (η : L →ₗ[ℚ] ℚ)
    (hη : ∀ i, rationalLogHeight (η (D.basis i)) ≤ p) (j) :
    RationalHeightLE (M.filtration.replicatedFrequency η (M.squarefreeFinBasis p j))
      (replicatedFrequencyHeight d ⌈Real.exp p⌉₊) := by
  rw [squarefreeFinBasis, Module.Basis.reindex_apply]
  exact M.replicatedFrequency_basis_height hM η hη _

theorem exists_replicatedFrequency_denominator {p : ℝ} (hM : M.ComplexityLE p) (η : L →ₗ[ℚ] ℚ)
    (hη : ∀ i, rationalLogHeight (η (D.basis i)) ≤ p) :
    ∃ l : ℕ, 0 < l ∧
      l ≤ replicatedFrequencyHeight d ⌈Real.exp p⌉₊ ^ Fintype.card M.SquarefreeBasisIndex ∧
      ∀ j : M.SquarefreeBasisIndex, ∃ n : ℤ,
        (l : ℚ) * M.filtration.replicatedFrequency η (M.squarefreeBasis p j) = n := by
  obtain ⟨l, hl, hbound, z, hz, _⟩ := exists_bounded_integer_array
    (fun j => M.filtration.replicatedFrequency η (M.squarefreeBasis p j))
    (M.replicatedFrequency_basis_height hM η hη)
  exact ⟨l, hl, hbound, fun j => ⟨z j, (hz j).symm⟩⟩

end RationalFilteredNilmanifold.MultidegreeStructure

end Erdos3

end

section

namespace Erdos3

noncomputable def replicatedFrequencyDenominatorBudget (t : ℕ) (p : ℝ) : ℝ :=
  (2 : ℝ) ^ t * (p + 3) ^ 5

theorem replicatedFrequencyHeight_le_exp (d H : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hd : (d : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p) :
    (replicatedFrequencyHeight d H : ℝ) ≤ Real.exp ((p + 2) ^ 4) := by
  have hprod : ((H * H : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ 2) := by
    calc
      _ ≤ Real.exp p * Real.exp p := by rw [Nat.cast_mul]; gcongr
      _ = Real.exp (2 * p) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
  exact rational_sum_cost_le_exp d (H * H) hp 2 1 hprod
    (by simpa only [pow_one] using hd.trans (by linarith))

theorem replicatedFrequencyHeight_ceil_exp (d : ℕ) {p : ℝ} (hp : 0 ≤ p) (hd : (d : ℝ) ≤ p) :
    (replicatedFrequencyHeight d ⌈Real.exp p⌉₊ : ℝ) ≤ Real.exp ((p + 3) ^ 4) := by
  have h := replicatedFrequencyHeight_le_exp d ⌈Real.exp p⌉₊
    (p := p + 1) (by linarith) (by linarith) (ceil_exp_le_exp_add_one hp)
  have heq : p + 1 + 2 = p + 3 := by ring
  simpa only [heq] using h

theorem replicatedFrequencyDenominator_le_exp (t N d l : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hd : (d : ℝ) ≤ p) (hN : N ≤ 2 ^ t * d)
    (hl : l ≤ replicatedFrequencyHeight d ⌈Real.exp p⌉₊ ^ N) :
    (l : ℝ) ≤ Real.exp (replicatedFrequencyDenominatorBudget t p) := by
  have hNr : (N : ℝ) ≤ (2 : ℝ) ^ t * (p + 3) := by
    calc
      _ ≤ (2 : ℝ) ^ t * d := by exact_mod_cast hN
      _ ≤ _ := mul_le_mul_of_nonneg_left (hd.trans (by linarith)) (by positivity)
  calc
    (l : ℝ) ≤ (replicatedFrequencyHeight d ⌈Real.exp p⌉₊ : ℝ) ^ N := by exact_mod_cast hl
    _ ≤ (Real.exp ((p + 3) ^ 4)) ^ N :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (replicatedFrequencyHeight_ceil_exp d hp hd) N
    _ = Real.exp ((N : ℝ) * (p + 3) ^ 4) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (((2 : ℝ) ^ t * (p + 3)) * (p + 3) ^ 4) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hNr (by positivity))
    _ = _ := by congr 1; unfold replicatedFrequencyDenominatorBudget; ring

end Erdos3

end

section

namespace Erdos3

noncomputable def squarefreeFrequencyInputBudget (t : ℕ) (p : ℝ) : ℝ :=
  squarefreeInputBudget t p + replicatedFrequencyDenominatorBudget t p

noncomputable def squarefreeFrequencyModelBudget (t : ℕ) (p : ℝ) : ℝ :=
  squarefreeFrequencyInputBudget t p +
    (squarefreeFrequencyInputBudget t p + (bchIntegralDenominatorBound t + 5 : ℕ)) ^
      (bchIntegralDenominatorBound t + 5)

theorem squarefreeInputBudget_le_frequency (t : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    squarefreeInputBudget t p ≤ squarefreeFrequencyInputBudget t p := by
  apply le_add_of_nonneg_right
  unfold replicatedFrequencyDenominatorBudget
  positivity

theorem squarefreeFrequencyInputBudget_nonneg (t : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ squarefreeFrequencyInputBudget t p :=
  (squarefreeInputBudget_nonneg t hp).trans (squarefreeInputBudget_le_frequency t hp)

theorem squarefreeFrequencyInputBudget_le_model (t : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    squarefreeFrequencyInputBudget t p ≤ squarefreeFrequencyModelBudget t p := by
  exact le_add_of_nonneg_right
    (pow_nonneg (add_nonneg (squarefreeFrequencyInputBudget_nonneg t hp) (Nat.cast_nonneg _)) _)

theorem squarefree_frequency_grid_budget (t N d l B : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hd : (d : ℝ) ≤ p) (hN : N ≤ 2 ^ t * d)
    (hl : (l : ℝ) ≤ Real.exp (replicatedFrequencyDenominatorBudget t p))
    (hB : B ≤ bchIntegralDenominatorBound t *
      squarefreeStructureHeight d ⌈Real.exp p⌉₊ ^ (N ^ 3) * l) :
    (B : ℝ) ≤ Real.exp (squarefreeFrequencyModelBudget t p) := by
  have hq := squarefreeFrequencyInputBudget_nonneg t hp
  have hbase := squarefreeInputBudget_le_frequency t hp
  have hNq : (N : ℝ) ≤ squarefreeFrequencyInputBudget t p := by
    apply le_trans _ hbase
    calc
      _ ≤ (2 : ℝ) ^ t * d := by exact_mod_cast hN
      _ ≤ (2 : ℝ) ^ t * p := mul_le_mul_of_nonneg_left hd (by positivity)
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  have hHq : (squarefreeStructureHeight d ⌈Real.exp p⌉₊ : ℝ) ≤
      Real.exp (squarefreeFrequencyInputBudget t p) :=
    (squarefreeStructureHeight_ceil_exp d hp hd).trans
      (Real.exp_le_exp.mpr ((le_add_of_nonneg_left (mul_nonneg (by positivity) hp)).trans hbase))
  have hlq : (l : ℝ) ≤ Real.exp (squarefreeFrequencyInputBudget t p) :=
    hl.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left (squarefreeInputBudget_nonneg t hp)))
  exact (Nat.cast_le.mpr hB).trans ((integral_grid_allowance_le_exp
    (bchIntegralDenominatorBound t) N _ l hq hNq hHq hlq).trans
      (Real.exp_le_exp.mpr (le_add_of_nonneg_left hq)))

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound)

theorem squarefreeLattice_frequency_integral (p : ℝ) (η : L →ₗ[ℚ] ℚ) (l B : ℕ)
    (hstable : M.SquarefreeGridStable p B) (hdiv : l ∣ B)
    (hη : ∀ j : M.SquarefreeBasisIndex, ∃ n : ℤ,
      (l : ℚ) * M.filtration.replicatedFrequency η (M.squarefreeBasis p j) = n)
    (g : (M.filtration.squarefreeOrdinaryFiltration (fun j : ReplicatedIndex bound => j.1)).Group)
    (hg : g ∈ M.squarefreeLattice p B hstable) :
    ∃ n : ℤ, M.filtration.replicatedFrequency η g.coord = n :=
  coordinateGrid_functional_integral (M.squarefreeBasis p) (M.filtration.replicatedFrequency η)
    l B hdiv hη hg

theorem squarefreeRealLattice_frequency_integral (p : ℝ) (η : L →ₗ[ℚ] ℚ) (l B : ℕ)
    (hB : 0 < B) (hstable : M.SquarefreeGridStable p B) (hdiv : l ∣ B)
    (hη : ∀ j : M.SquarefreeBasisIndex, ∃ n : ℤ,
      (l : ℚ) * M.filtration.replicatedFrequency η (M.squarefreeBasis p j) = n)
    (z : (M.squarefreeModel p B hB hstable).RealGroup)
    (hz : z ∈ (M.squarefreeModel p B hB hstable).realLattice) :
    ∃ n : ℤ, realifyFunctional (M.filtration.replicatedFrequency η) z.coord = n :=
  (M.squarefreeModel p B hB hstable).realLattice_functional_integral
    (M.filtration.replicatedFrequency η)
    (M.squarefreeLattice_frequency_integral p η l B hstable hdiv hη) z hz

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

section

namespace Erdos3

theorem exists_squarefreeFrequency_cost (t : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → squarefreeFrequencyModelBudget t p ≤ (p + C) ^ C := by
  let X : Polynomial ℕ := Polynomial.X
  let K := bchIntegralDenominatorBound t + 5
  let A := Polynomial.C (2 ^ t) * X + (X + 3) ^ 8 + Polynomial.C (2 ^ t) * (X + 3) ^ 5
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget (A + (A + Polynomial.C K) ^ K)
  refine ⟨C, hC, ?_⟩
  intro p hp
  simpa [X, K, A, squarefreeFrequencyModelBudget, squarefreeFrequencyInputBudget,
    squarefreeInputBudget, replicatedFrequencyDenominatorBudget, Polynomial.eval₂_pow] using hbound p hp

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open scoped BigOperators

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound)

theorem exists_controlled_replicated_frequency {p : ℝ} (hM : M.ComplexityLE p)
    (η : L →ₗ[ℚ] ℚ) (hη : ∀ i, rationalLogHeight (η (D.basis i)) ≤ p) :
    ∃ (B : ℕ) (hB : 0 < B) (hstable : M.SquarefreeGridStable p B),
      (M.squarefreeModelMultidegree p B hB hstable).ComplexityLE
        (squarefreeFrequencyModelBudget (∑ i, bound i) p) ∧
      (∀ i, rationalLogHeight (M.filtration.replicatedFrequency η
        ((M.squarefreeModel p B hB hstable).basis i)) ≤
          squarefreeFrequencyModelBudget (∑ i, bound i) p) ∧
      ∀ z : (M.squarefreeModel p B hB hstable).RealGroup,
        z ∈ (M.squarefreeModel p B hB hstable).realLattice →
          ∃ n : ℤ, realifyFunctional (M.filtration.replicatedFrequency η) z.coord = n := by
  let t := ∑ i, bound i
  have hp : 0 ≤ p := (Nat.cast_nonneg d).trans hM.1.1
  obtain ⟨l, hl, hlraw, hclear⟩ := M.exists_replicatedFrequency_denominator hM η hη
  have hN := M.squarefreeBasisIndex_card_le p
  have hlexp := replicatedFrequencyDenominator_le_exp t _ d l hp hM.1.1 hN hlraw
  obtain ⟨B, hB, hdiv, hBraw, hstable⟩ := M.exists_squarefree_stable_grid hM l hl
  rw [replicatedIndex_card] at hBraw
  have hbase : squarefreeInputBudget t p ≤ squarefreeFrequencyModelBudget t p :=
    (squarefreeInputBudget_le_frequency t hp).trans (squarefreeFrequencyInputBudget_le_model t hp)
  have hq : 0 ≤ squarefreeFrequencyModelBudget t p := (squarefreeInputBudget_nonneg t hp).trans hbase
  have hdq : (Fintype.card M.SquarefreeBasisIndex : ℝ) ≤ squarefreeFrequencyModelBudget t p := by
    apply le_trans _ hbase
    calc
      _ ≤ (2 : ℝ) ^ t * d := by exact_mod_cast hN
      _ ≤ (2 : ℝ) ^ t * p := mul_le_mul_of_nonneg_left hM.1.1 (by positivity)
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  have h8 : (p + 3) ^ 8 ≤ squarefreeFrequencyModelBudget t p :=
    (le_add_of_nonneg_left (mul_nonneg (by positivity) hp)).trans hbase
  have hHq : (squarefreeStructureHeight d ⌈Real.exp p⌉₊ : ℝ) ≤
      Real.exp (squarefreeFrequencyModelBudget t p) :=
    (squarefreeStructureHeight_ceil_exp d hp hM.1.1).trans (Real.exp_le_exp.mpr h8)
  have hGq : (replicatedFrequencyHeight d ⌈Real.exp p⌉₊ : ℝ) ≤
      Real.exp (squarefreeFrequencyModelBudget t p) :=
    (replicatedFrequencyHeight_ceil_exp d hp hM.1.1).trans (Real.exp_le_exp.mpr
      ((pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ p + 3) (by decide : 4 ≤ 8)).trans h8))
  refine ⟨B, hB, hstable, ?_, ?_, ?_⟩
  · exact M.squarefreeModel_complexity hM B hB hstable hq hdq
      (squarefree_frequency_grid_budget t _ d l B hp hM.1.1 hN hlexp hBraw) hHq
  · intro i
    exact rationalLogHeight_le_of_height (M.replicatedFrequency_finBasis_height hM η hη i) hGq
  · intro z hz
    exact M.squarefreeRealLattice_frequency_integral p η l B hB hstable hdiv hclear z hz

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ComparisonLattice
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

variable {σ : Type} {L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound)

noncomputable def comparisonLattice (p : ℝ) (B : ℕ) (hB : 0 < B)
    (hstable : M.SquarefreeGridStable p B) : Subgroup
      (M.filtration.comparisonFiltration (fun i : ReplicatedIndex bound => i.1)).Group :=
  (M.comparisonAmbient p B hB hstable).lattice.comap
    (NilpotentLieBCHGroup.mapOfSteps M.comparisonToAmbient)

theorem comparisonLattice_first (p : ℝ) (B : ℕ) (hB : 0 < B)
    (hstable : M.SquarefreeGridStable p B) :
    M.comparisonLattice p B hB hstable ≤ D.lattice.comap
      (NilpotentLieBCHGroup.mapOfSteps
        (M.filtration.comparisonFirst (fun i : ReplicatedIndex bound => i.1))) := by
  intro g hg
  have hg' : NilpotentLieBCHGroup.mapOfSteps M.comparisonToAmbient g ∈
      (M.comparisonAmbient p B hB hstable).lattice := hg
  have h := (mem_piBCHSubgroup _ _ _).mp hg' none
  exact D.raiseStep_lattice_back (Nat.le_max_left s (Fintype.card (ReplicatedIndex bound))) h

theorem comparisonLattice_second (p : ℝ) (B : ℕ) (hB : 0 < B)
    (hstable : M.SquarefreeGridStable p B) :
    M.comparisonLattice p B hB hstable ≤ (M.squarefreeModel p B hB hstable).lattice.comap
      (NilpotentLieBCHGroup.mapOfSteps
        (M.filtration.comparisonSecond (fun i : ReplicatedIndex bound => i.1))) := by
  intro g hg
  have hg' : NilpotentLieBCHGroup.mapOfSteps M.comparisonToAmbient g ∈
      (M.comparisonAmbient p B hB hstable).lattice := hg
  have h := (mem_piBCHSubgroup _ _ _).mp hg' (some PUnit.unit)
  exact (M.squarefreeModel p B hB hstable).raiseStep_lattice_back
    (Nat.le_max_right s (Fintype.card (ReplicatedIndex bound))) h

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.WeightedTranslationTwistedCentralFrequency
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open CircleFourier
open scoped TensorProduct BigOperators

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem exists_vertical_decomposition_preserving_bounds_and_characters (T : D.Niltest w)
    {p rho : ℝ} (hp : 0 ≤ p) (hT : T.ComplexityLE p) (hrho : 0 < rho)
    (hrhop : rho⁻¹ ≤ Real.exp p) :
    ∃ (J : Type) (inst : Fintype J), letI := inst
    ∃ (eta : J → L →ₗ[ℚ] ℚ) (U : J → D.Niltest w),
      (Fintype.card J : ℝ) ≤ Real.exp (verticalDecompositionBudget p) ∧
      (∀ j i, rationalLogHeight (eta j (D.basis i)) ≤ verticalDecompositionBudget p) ∧
      (∀ j, (U j).ComplexityLE p ∧ (U j).orbit = T.orbit ∧
        (U j).normBound = T.normBound ∧ (U j).lipBound = T.lipBound) ∧
      (∀ j (z : D.RealGroup), z ∈ D.filtration.realification.subgroup s → ∀ x,
        (U j).observable (z • x) =
          character ((realifyFunctional (eta j) z.coord : ℝ) : CircleFourier.Circle) * (U j).observable x) ∧
      (∀ j, (∃ x, (U j).observable x ≠ 0) → ∀ z : D.RealGroup,
        z ∈ D.filtration.realification.subgroup s → z ∈ D.realLattice →
          ∃ n : ℤ, realifyFunctional (eta j) z.coord = n) ∧
      (∀ (z : D.RealGroup) (c : ℂ), (∀ x, T.observable (z • x) = c * T.observable x) →
        ∀ j x, (U j).observable (z • x) = c * (U j).observable x) ∧
      (∀ x, ‖(∑ j, (U j).observable x) - T.observable x‖ ≤ rho) ∧
      ∀ x : σ → ℤ, ‖(∑ j, (U j).eval x) - T.eval x‖ ≤ rho := by
  let := D.metricSpace
  have hK : (T.lipBound : ℝ) ≤ Real.exp p := by
    have h := observable_budget hT
    have hB := T.normBound.coe_nonneg
    linarith
  obtain ⟨J, inst, eta, v, hcard, hheight, hv, hchar, hpres, herr⟩ :=
    D.exists_controlled_vertical_decomposition hp hT.1 T.observable T.lipBound T.normBound
      T.lipschitz T.norm_le hK rho hrho hrhop
  let U : J → D.Niltest w := fun j =>
    { orbit := T.orbit
      observable := v j
      normBound := T.normBound
      lipBound := T.lipBound
      norm_le := (hv j).2
      lipschitz := (hv j).1 }
  refine ⟨J, inst, eta, U, hcard, hheight, fun _ => ⟨hT, rfl, rfl, rfl⟩, hchar, ?_, hpres, herr, ?_⟩
  · intro j hne z hz hGamma
    exact vertical_frequency_integral_on_lattice D.filtration D.realLattice (eta j) (v j)
      (hchar j) hne z hz hGamma
  · intro x
    exact herr (QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval w x T.orbit))

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3

open CircleFourier
open scoped TensorProduct BigOperators

theorem exists_native_vertical_pair_preserving_characters_on_finset
    {X σ L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d e : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
    (D : RationalFilteredNilmanifold L s d) (D' : RationalFilteredNilmanifold M s e)
    {w : σ → ℕ} (Q : D.Niltest w) (R : D'.Niltest w)
    {p q delta rho eta : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hdelta : 0 < delta)
    (hrho : 0 < rho) (heta : 0 < eta) (hrhop : rho⁻¹ ≤ Real.exp p) (hetaq : eta⁻¹ ≤ Real.exp q)
    (hQc : Q.ComplexityLE p) (hRc : R.ComplexityLE q)
    (hQcap : (Q.normBound : ℝ) ≤ 1) (hRcap : (R.normBound : ℝ) ≤ 1)
    (hsmall : rho + Real.exp (verticalDecompositionBudget p) * eta ≤ delta / 2)
    (B : Finset X) (hB : B.Nonempty) (sample : X → σ → ℤ) (U : X → ℂ)
    (hU : ∀ x ∈ B, ‖U x‖ ≤ 1)
    (hcorr : delta ≤ ‖𝔼 x ∈ B, U x * Q.eval (sample x) * R.eval (sample x)‖) :
    ∃ (freq : L →ₗ[ℚ] ℚ) (freq' : M →ₗ[ℚ] ℚ) (V : D.Niltest w) (W : D'.Niltest w),
      V.ComplexityLE p ∧ V.orbit = Q.orbit ∧ V.normBound = Q.normBound ∧
      W.ComplexityLE q ∧ W.orbit = R.orbit ∧ W.normBound = R.normBound ∧
      (∀ i, rationalLogHeight (freq (D.basis i)) ≤ verticalDecompositionBudget p) ∧
      (∀ i, rationalLogHeight (freq' (D'.basis i)) ≤ verticalDecompositionBudget q) ∧
      (∀ z, z ∈ D.filtration.realification.subgroup s → ∀ x,
        V.observable (z • x) = character ((realifyFunctional freq z.coord : ℝ) : CircleFourier.Circle) *
          V.observable x) ∧
      (∀ z, z ∈ D'.filtration.realification.subgroup s → ∀ x,
        W.observable (z • x) = character ((realifyFunctional freq' z.coord : ℝ) : CircleFourier.Circle) *
          W.observable x) ∧
      (∀ (z : D.RealGroup) (c : ℂ),
        (∀ x, Q.observable (z • x) = c * Q.observable x) →
          ∀ x, V.observable (z • x) = c * V.observable x) ∧
      (∀ (z : D'.RealGroup) (c : ℂ),
        (∀ x, R.observable (z • x) = c * R.observable x) →
          ∀ x, W.observable (z • x) = c * W.observable x) ∧
      (∃ x, V.observable x ≠ 0) ∧ (∃ x, W.observable x ≠ 0) ∧
      (delta / 2) / (Real.exp (verticalDecompositionBudget p) * Real.exp (verticalDecompositionBudget q)) ≤
        ‖𝔼 x ∈ B, U x * V.eval (sample x) * W.eval (sample x)‖ := by
  obtain ⟨I, instI, freqV, V, hI, hheightV, hcertV, hvertV, _, hpresV, _, happroxV⟩ :=
    Q.exists_vertical_decomposition_preserving_bounds_and_characters hp hQc hrho hrhop
  let := instI
  obtain ⟨J, instJ, freqW, W, hJ, hheightW, hcertW, hvertW, _, hpresW, _, happroxW⟩ :=
    R.exists_vertical_decomposition_preserving_bounds_and_characters hq hRc heta hetaq
  let := instJ
  obtain ⟨i, j, hbias⟩ := exists_correlating_components_on_finset B hB U
    (fun x => Q.eval (sample x)) (fun x => R.eval (sample x))
    (fun i x => (V i).eval (sample x)) (fun j x => (W j).eval (sample x))
    hdelta (Real.exp_pos _) (Real.exp_pos _) hrho.le heta.le hI hJ hU
    (fun x _ => (R.norm_eval_le (sample x)).trans hRcap)
    (fun i x _ => ((V i).norm_eval_le (sample x)).trans (by rw [(hcertV i).2.2.1]; exact hQcap))
    (fun x _ => by simpa only [norm_sub_rev] using happroxV (sample x))
    (fun x _ => by simpa only [norm_sub_rev] using happroxW (sample x)) hsmall hcorr
  have hbiaspos : 0 < ‖𝔼 x ∈ B, U x * (V i).eval (sample x) * (W j).eval (sample x)‖ :=
    lt_of_lt_of_le (div_pos (div_pos hdelta (by norm_num))
      (mul_pos (Real.exp_pos _) (Real.exp_pos _))) hbias
  have hVne : ∃ x, (V i).observable x ≠ 0 := by
    by_contra! hzero
    have heval : ∀ x, (V i).eval (sample x) = 0 := fun x => hzero _
    simp [heval] at hbiaspos
  have hWne : ∃ x, (W j).observable x ≠ 0 := by
    by_contra! hzero
    have heval : ∀ x, (W j).eval (sample x) = 0 := fun x => hzero _
    simp [heval] at hbiaspos
  exact ⟨freqV i, freqW j, V i, W j, (hcertV i).1, (hcertV i).2.1, (hcertV i).2.2.1,
    (hcertW j).1, (hcertW j).2.1, (hcertW j).2.2.1, hheightV i, hheightW j, hvertV i, hvertW j,
    (fun z c hz => hpresV z c hz i), (fun z c hz => hpresW z c hz j), hVne, hWne, hbias⟩

end Erdos3

end

section

namespace Erdos3

open CircleFourier
open scoped TensorProduct BigOperators

theorem exists_native_vertical_pair_preserving_characters_power :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {X σ L M : Type*}
      [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M] {s d e : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
      (D : RationalFilteredNilmanifold L s d) (D' : RationalFilteredNilmanifold M s e)
      {w : σ → ℕ} (Q : D.Niltest w) (R : D'.Niltest w) (p : ℝ), 0 ≤ p →
      Q.ComplexityLE p → R.ComplexityLE p →
      (Q.normBound : ℝ) ≤ 1 → (R.normBound : ℝ) ≤ 1 →
      ∀ (B : Finset X), B.Nonempty → ∀ (sample : X → σ → ℤ) (U : X → ℂ),
      (∀ x ∈ B, ‖U x‖ ≤ 1) →
      Real.exp (-p) ≤ ‖𝔼 x ∈ B, U x * Q.eval (sample x) * R.eval (sample x)‖ →
      ∃ (freq : L →ₗ[ℚ] ℚ) (freq' : M →ₗ[ℚ] ℚ) (V : D.Niltest w) (W : D'.Niltest w),
        V.ComplexityLE ((p + C) ^ C) ∧ V.orbit = Q.orbit ∧ V.normBound = Q.normBound ∧
        W.ComplexityLE ((p + C) ^ C) ∧ W.orbit = R.orbit ∧ W.normBound = R.normBound ∧
        (∀ i, rationalLogHeight (freq (D.basis i)) ≤ (p + C) ^ C) ∧
        (∀ i, rationalLogHeight (freq' (D'.basis i)) ≤ (p + C) ^ C) ∧
        (∀ z, z ∈ D.filtration.realification.subgroup s → ∀ x,
          V.observable (z • x) = character ((realifyFunctional freq z.coord : ℝ) : CircleFourier.Circle) *
            V.observable x) ∧
        (∀ z, z ∈ D'.filtration.realification.subgroup s → ∀ x,
          W.observable (z • x) = character ((realifyFunctional freq' z.coord : ℝ) : CircleFourier.Circle) *
            W.observable x) ∧
        (∀ (z : D.RealGroup) (c : ℂ),
          (∀ x, Q.observable (z • x) = c * Q.observable x) →
            ∀ x, V.observable (z • x) = c * V.observable x) ∧
        (∀ (z : D'.RealGroup) (c : ℂ),
          (∀ x, R.observable (z • x) = c * R.observable x) →
            ∀ x, W.observable (z • x) = c * W.observable x) ∧
        (∃ x, V.observable x ≠ 0) ∧ (∃ x, W.observable x ≠ 0) ∧
        Real.exp (-((p + C) ^ C)) ≤ ‖𝔼 x ∈ B, U x * V.eval (sample x) * W.eval (sample x)‖ := by
  obtain ⟨C, hC, hprecision⟩ := exists_vertical_pair_precision
  refine ⟨C, hC, ?_⟩
  intro X σ L M _ _ _ _ s d e _ _ _ _ _ _ _ _ D D' w Q R p hp hQ hR hQcap hRcap
    B hB sample U hU hcorr
  obtain ⟨q, r, rho, eta, hpq, hpr, hqC, hrC, hVq, hVr, hrho, heta, hrhoq, hetar, hsmall, hloss⟩ :=
    hprecision p hp
  obtain ⟨freq, freq', V, W, hVc, hVo, hVn, hWc, hWo, hWn, hVheight, hWheight,
      hvertV, hvertW, hpresV, hpresW, hVne, hWne, hbias⟩ :=
    exists_native_vertical_pair_preserving_characters_on_finset D D' Q R
      (hp.trans hpq) (hp.trans hpr) (Real.exp_pos _) hrho heta hrhoq hetar
      (hQ.mono hpq) (hR.mono hpr) hQcap hRcap hsmall B hB sample U hU hcorr
  exact ⟨freq, freq', V, W, hVc.mono hqC, hVo, hVn, hWc.mono hrC, hWo, hWn,
    fun i => (hVheight i).trans hVq, fun i => (hWheight i).trans hVr,
    hvertV, hvertW, hpresV, hpresW, hVne, hWne, hloss.trans hbias⟩

end Erdos3

end

section

namespace Erdos3.PolynomialTranslationLie
open MvPolynomial CircleFourier
open scoped TensorProduct

variable {m : ℕ} (w : Fin m → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
    (hd : 0 < d) (hwd : ∀ i, w i ≤ d) [Fintype (WeightedBasisIndex w d)]

 theorem central_character_eq_fourierChar (t : ℝ) :
    character (t : CircleFourier.Circle) = (Real.fourierChar t : ℂ) := by
  rw [character_coe_exp, Real.fourierChar_apply]
  congr 1
  push_cast
  ring

theorem weightedTranslation_frequency_one_of_central
    {σ : Type*} [Fintype σ] (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
    (hd : 0 < d) (hwd : ∀ i, w i ≤ d)
    (Γ : Subgroup (weightedFiltration w d hwd).realification.Group)
    (η : weightedSubalgebra w d →ₗ[ℚ] ℚ)
    (f : (weightedFiltration w d hwd).realification.Group ⧸ Γ → ℂ)
    (hvert : ∀ z ∈ (weightedFiltration w d hwd).realification.subgroup d, ∀ x,
      f (z • x) = character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * f x)
    (hne : ∃ x, f x ≠ 0)
    (hline : ∀ t x, f (centralRealLine w d hw hd hwd t • x) =
      (Real.fourierChar t : ℂ) * f x) :
    η (centralRationalElement w d hd 1) = 1 := by
  apply vertical_frequency_eq_one_of_real_line (weightedFiltration w d hwd) Γ
    η f hvert hne _ (centralRationalElement_mem_top w d hd hwd 1)
  intro t x
  have he : (⟨t ⊗ₜ[ℚ] centralRationalElement w d hd 1⟩ :
      (weightedFiltration w d hwd).realification.Group) = centralRealLine w d hw hd hwd t := by
    apply NilpotentLieBCHGroup.ext
    exact (centralRealLine_coord w d hw hd hwd t).symm
  rw [he, central_character_eq_fourierChar]
  exact hline t x

theorem weightedTranslation_selected_frequency_one
    (Ψ : PatchKernel m) (D₀ : MvPolynomial (Fin m) ℝ)
    (η : weightedSubalgebra w d →ₗ[ℚ] ℚ)
    (f : (weightedTranslationNilmanifold w d hw hwd).Space → ℂ)
    (hvert : ∀ z ∈ (weightedFiltration w d hwd).realification.subgroup d, ∀ x,
      f (z • x) = character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * f x)
    (hne : ∃ x, f x ≠ 0)
    (hpres : ∀ (z : (weightedFiltration w d hwd).realification.Group) (c : ℂ),
      (∀ x, weightedTranslationBufferedObservable w d hw hwd Ψ D₀ (z • x) =
        c * weightedTranslationBufferedObservable w d hw hwd Ψ D₀ x) →
      ∀ x, f (z • x) = c * f x) :
    η (centralRationalElement w d hd 1) = 1 := by
  apply vertical_frequency_eq_one_of_real_line
    (weightedFiltration w d hwd) (weightedTranslationNilmanifold w d hw hwd).realLattice
    η f hvert hne _ (centralRationalElement_mem_top w d hd hwd 1)
  intro t x
  have he : (⟨t ⊗ₜ[ℚ] centralRationalElement w d hd 1⟩ :
      (weightedFiltration w d hwd).realification.Group) = centralRealLine w d hw hd hwd t := by
    apply NilpotentLieBCHGroup.ext
    exact (centralRealLine_coord w d hw hd hwd t).symm
  rw [he, central_character_eq_fourierChar]
  apply hpres
  intro y
  rw [weightedTranslationBufferedObservable_central w d hw hd hwd]
  exact mul_comm _ _

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial CircleFourier

variable {m : ℕ} (w : Fin m → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
    (hd : 0 < d) (hwd : ∀ i, w i ≤ d) [Fintype (WeightedBasisIndex w d)]
    (M : ℕ) (hM : 0 < M)

theorem weightedTranslationTwistedObservable_central
    (Ψ : PatchKernel m) (D₀ : MvPolynomial (Fin m) ℝ)
    (T : (Fin m → ℝ) → (Fin m → ZMod M) → ℂ) (t : ℝ)
    (x : (weightedTranslationResidueNilmanifold w d hw hwd M hM).Space) :
    weightedTranslationTwistedObservable w d hw hwd M hM Ψ D₀ T
      (centralRealLine w d hw hd hwd t • x) =
      weightedTranslationTwistedObservable w d hw hwd M hM Ψ D₀ T x *
        (Real.fourierChar t : ℂ) := by
  induction x using Quotient.inductionOn with
  | h g =>
    change weightedTranslationTwistedObservable w d hw hwd M hM Ψ D₀ T
      (QuotientGroup.mk (centralRealLine w d hw hd hwd t * g)) = _
    rw [(centralRealLine_commute w d hw hd hwd t g).eq]
    simp only [weightedTranslationTwistedObservable_mk, map_mul, centralRealLine_map]
    exact twistedBufferedTranslationPhase_central M Ψ D₀ T _ t

theorem weightedTranslation_twisted_selected_frequency_one
    (Ψ : PatchKernel m) (D₀ : MvPolynomial (Fin m) ℝ)
    (T : (Fin m → ℝ) → (Fin m → ZMod M) → ℂ)
    (η : weightedSubalgebra w d →ₗ[ℚ] ℚ)
    (f : (weightedTranslationResidueNilmanifold w d hw hwd M hM).Space → ℂ)
    (hvert : ∀ z ∈ (weightedFiltration w d hwd).realification.subgroup d, ∀ x,
      f (z • x) = character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * f x)
    (hne : ∃ x, f x ≠ 0)
    (hpres : ∀ (z : (weightedFiltration w d hwd).realification.Group) (c : ℂ),
      (∀ x, weightedTranslationTwistedObservable w d hw hwd M hM Ψ D₀ T (z • x) =
        c * weightedTranslationTwistedObservable w d hw hwd M hM Ψ D₀ T x) →
      ∀ x, f (z • x) = c * f x) :
    η (centralRationalElement w d hd 1) = 1 := by
  apply weightedTranslation_frequency_one_of_central w d hw hd hwd
    (weightedTranslationResidueNilmanifold w d hw hwd M hM).realLattice η f hvert hne
  intro t x
  apply hpres
  intro y
  rw [weightedTranslationTwistedObservable_central w d hw hd hwd M hM]
  exact mul_comm _ _

end Erdos3.PolynomialTranslationLie

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.BoundedFrequencyKernel
noncomputable section
namespace OAI

section

namespace Erdos3

open Module CircleFourier
open scoped TensorProduct

theorem realifyFunctional_zero {V : Type*} [AddCommGroup V] [Module ℚ V]
    (x : ℝ ⊗[ℚ] V) : realifyFunctional (0 : V →ₗ[ℚ] ℚ) x = 0 := by
  apply (mem_realified_frequency_kernel_iff (0 : V →ₗ[ℚ] ℚ) x).mp
  rw [LinearMap.ker_zero, Submodule.baseChange_top]
  trivial

theorem exists_linear_frequency_splitting
    {σ ι V : Type*} [Fintype σ] [DecidableEq σ] [AddCommGroup V] [Module ℚ V]
    (b : Basis ι ℚ V) (η : V →ₗ[ℚ] ℚ)
    {H : ℕ} (hH : 1 ≤ H) (hheight : ∀ i, RationalHeightLE (η (b i)) H)
    (T : σ → ℕ) (hT : ∀ i, 0 < T i) (a : σ → ℝ ⊗[ℚ] V)
    {δ : ℝ} (hδ : 0 < δ)
    (hbias : δ ≤ ‖linearPhaseMean T (fun i => (realifyFunctional η (a i) : CircleFourier.Circle))‖) :
    ∃ (m : ℕ) (e p r : σ → ℝ ⊗[ℚ] V),
      0 < m ∧ m ≤ H ∧ (∀ i, e i + p i + r i = a i) ∧
      (∀ i, realifyFunctional η (p i) = 0) ∧
      (∀ i j, |(b.baseChange ℝ).repr (e i) j| ≤ (H : ℝ) / (2 * T i * δ)) ∧
      (fun z : σ × ι => (b.baseChange ℝ).repr (r z.1) z.2) ∈ realDenominatorGrid m := by
  by_cases hη : η = 0
  · subst η
    refine ⟨1, 0, a, 0, Nat.zero_lt_one, hH, ?_, ?_, ?_, ?_⟩
    · intro i
      simp
    · intro i
      exact realifyFunctional_zero (a i)
    · intro i j
      simp only [Pi.zero_apply, map_zero, Finsupp.zero_apply, abs_zero]
      positivity
    · refine ⟨0, ?_⟩
      ext z
      simp
  · exact exists_biased_linear_coefficient_splitting b η hη hH hheight T hT a hδ hbias

theorem exists_bounded_frequency_kernel_spanning {ι V : Type*} [AddCommGroup V] [Module ℚ V]
    (b : Basis ι ℚ V) (η : V →ₗ[ℚ] ℚ)
    {H : ℕ} (hH : 1 ≤ H) (hheight : ∀ i, RationalHeightLE (η (b i)) H) :
    ∃ v : ι → V, Submodule.span ℚ (Set.range v) = LinearMap.ker η ∧
      ∀ i j, RationalHeightLE (b.repr (v i) j) (2 * H ^ 2) := by
  classical
  by_cases hη : η = 0
  · subst η
    refine ⟨b, ?_, ?_⟩
    · rw [LinearMap.ker_zero]
      exact b.span_eq
    · intro i j
      have hh : 1 ≤ 2 * H ^ 2 := (one_le_pow₀ hH).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
      rw [Basis.repr_self, Finsupp.single_apply]
      split_ifs
      · exact rationalHeightLE_one hh
      · exact rationalHeightLE_zero hh
  · obtain ⟨u, _, _, _, hu, huheight, _⟩ := exists_bounded_frequency_direction b η hη hH hheight
    exact ⟨fun i => b i - η (b i) • u, frequencyKernel_spanning b η u hu,
      frequencyKernel_spanning_height b η u hheight huheight⟩

end Erdos3

end

section

namespace Erdos3

open Module
open scoped Classical

theorem exists_frequency_kernel_basis_logHeight
    {V : Type*} [AddCommGroup V] [Module ℚ V] {d D : ℕ}
    (b : Basis (Fin d) ℚ V) (P : Submodule ℚ V)
    (vP : Fin d → V) (hP : Submodule.span ℚ (Set.range vP) = P)
    (eta : Fin D → V →ₗ[ℚ] ℚ) {p : ℝ} (hp : 0 ≤ p)
    (hd : (d : ℝ) ≤ p) (hD : (D : ℝ) ≤ p)
    (hvP : ∀ i j, rationalLogHeight (b.repr (vP i) j) ≤ p)
    (heta : ∀ i j, rationalLogHeight (eta i (b j)) ≤ p) :
    ∃ n : ℕ, n ≤ d ∧
      ∃ bk : Basis (Fin n) ℚ (finiteFrequencyKernel P eta (List.finRange D)),
        ∀ i j, rationalLogHeight (b.repr (bk i : V) j) ≤
          ((2 * p + 6) ^ 2 + 2) ^ 63 := by
  let H := ⌈Real.exp p⌉₊
  have hH : 1 ≤ H := one_le_ceil_exp p
  have hHp : (H : ℝ) ≤ Real.exp (p + 1) := ceil_exp_le_exp_add_one hp
  choose v hv hh using fun i => exists_bounded_frequency_kernel_spanning b (eta i) hH
    (fun j => rationalHeightLE_ceil_exp (heta i j))
  let U : Option (Fin D) → Submodule ℚ V := fun z => z.elim P (fun i => LinearMap.ker (eta i))
  let gen : Option (Fin D) → Fin d → V := fun z => z.elim vP v
  have hgen (z) : Submodule.span ℚ (Set.range (gen z)) = U z := by
    cases z with
    | none => exact hP
    | some i => exact hv i
  have hHmono : H ≤ 2 * H ^ 2 := by nlinarith
  have hHe : ((2 * H ^ 2 : ℕ) : ℝ) ≤ Real.exp (2 * p + 4) := by
    have h2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    calc
      _ = 2 * (H : ℝ) ^ 2 := by push_cast; rfl
      _ ≤ Real.exp 2 * (Real.exp (p + 1)) ^ 2 := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have hheight (z) (i j) : rationalLogHeight (b.repr (gen z i) j) ≤ 2 * p + 4 := by
    apply rationalLogHeight_le_of_height (H := 2 * H ^ 2) _ hHe
    cases z with
    | none => exact (rationalHeightLE_ceil_exp (hvP i j)).mono hHmono
    | some k => exact hh k i j
  have hcount : (Fintype.card (Option (Fin D)) : ℝ) ≤ 2 * p + 4 := by
    simp only [Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    linarith
  obtain ⟨n, hn, bk, hbk⟩ := exists_submodule_intersection_basis_logHeight b U gen hgen
    (by linarith : 0 ≤ 2 * p + 4)
    (by simpa only [Fintype.card_fin] using (show (d : ℝ) ≤ 2 * p + 4 by linarith))
    (by simpa only [Fintype.card_fin] using (show (d : ℝ) ≤ 2 * p + 4 by linarith))
    hcount hheight
  have hK : (⨅ z, U z) = finiteFrequencyKernel P eta (List.finRange D) := by
    ext x
    simp only [Submodule.mem_iInf, mem_finiteFrequencyKernel, List.mem_finRange, forall_true_left]
    constructor
    · intro h
      exact ⟨h none, fun i => h (some i)⟩
    · intro h z
      cases z with
      | none => exact h.1
      | some i => exact h.2 i
  refine ⟨n, by simpa only [Fintype.card_fin] using hn,
    bk.map (LinearEquiv.ofEq _ _ hK), ?_⟩
  intro i j
  simpa only [Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    show 2 * p + 4 + 2 = 2 * p + 6 by ring] using hbk i j

theorem exists_frequency_code_kernel_basis_logHeight
    {V J : Type*} [AddCommGroup V] [Module ℚ V] {d D : ℕ}
    (b : Basis (Fin d) ℚ V) (P : Submodule ℚ V)
    (vP : Fin d → V) (hP : Submodule.span ℚ (Set.range vP) = P)
    (eta : J → V →ₗ[ℚ] ℚ) (code : Fin D → Option J) {p : ℝ} (hp : 0 ≤ p)
    (hd : (d : ℝ) ≤ p) (hD : (D : ℝ) ≤ p)
    (hvP : ∀ i j, rationalLogHeight (b.repr (vP i) j) ≤ p)
    (heta : ∀ i j, rationalLogHeight (eta i (b j)) ≤ p) :
    ∃ n : ℕ, n ≤ d ∧ ∃ bk : Basis (Fin n) ℚ (frequencyCodeKernel P eta code),
      ∀ i j, rationalLogHeight (b.repr (bk i : V) j) ≤ ((2 * p + 6) ^ 2 + 2) ^ 63 := by
  apply exists_frequency_kernel_basis_logHeight b P vP hP
    (fun i => (code i).elim 0 eta) hp hd hD hvP
  intro i j
  cases code i with
  | none => simpa [rationalLogHeight] using hp
  | some k => exact heta k j

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ControlledComparisonModel
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module

variable {L K : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing K] [LieAlgebra ℚ K]
  {s t d r : ℕ} (D : RationalFilteredNilmanifold L s d)

theorem exists_model_of_bounded_embedding (F : NilpotentLieFiltration K t)
    (b : Basis (Fin r) ℚ K) (φ : K →ₗ⁅ℚ⁆ L) (hφ : Function.Injective φ)
    {H : ℕ} (hH : 1 ≤ H)
    (hb : ∀ j k, RationalHeightLE (D.basis.repr (φ (b j)) k) H)
    (hlayers : ∀ n : Fin (t + 1),
      ∃ a : Basis (Fin (finrank ℚ (F.layer (n.val + 1)))) ℚ (F.layer (n.val + 1)),
        ∀ j k, RationalHeightLE (D.basis.repr (φ (a j : K)) k) H)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants D.basis i j k) H)
    {p : ℝ} (hp : 0 ≤ p) (hd : (d : ℝ) ≤ p) (hr : (r : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hgrid : (D.grid : ℝ) ≤ Real.exp p) :
    ∃ E : RationalFilteredNilmanifold K t r,
      E.filtration = F ∧ E.basis = b ∧
      E.lattice = D.lattice.comap (NilpotentLieBCHGroup.mapOfSteps φ) ∧
      E.GeometryComplexityLE ((p + 2) ^ 11) := by
  classical
  have hd' : (Fintype.card (Fin d) : ℝ) ≤ p := by simpa only [Fintype.card_fin] using hd
  have hr' : (Fintype.card (Fin r) : ℝ) ≤ p := by simpa only [Fintype.card_fin] using hr
  have hmatrix : ∀ i j, RationalHeightLE (LinearMap.toMatrix b D.basis φ.toLinearMap i j) H := by
    intro i j
    rw [LinearMap.toMatrix_apply]
    exact hb j i
  obtain ⟨N, hN, hNb, hin, hout⟩ := exists_bchSubgroup_comap_grid_of_steps
    (hM := F.lowerCentralSeries_eq_bot) b D.basis φ hφ D.lattice hH D.grid_pos
    hmatrix D.inner_grid D.outer_grid hp hd' hr' hHp hgrid
  obtain ⟨_, _, _, hbracket⟩ := exists_bounded_lie_embedding_retraction b D.basis φ hφ hH hc hmatrix
  have hbracketBudget := rationalLieStructureHeight_inverse_budget d r H hp hd hr hHp
  choose a ha using hlayers
  have hLayer (n : Fin (t + 1)) (j) (k) :
      rationalLogHeight (b.repr (a n j : K) k) ≤ (p + 2) ^ 8 := by
    apply rationalLogHeight_le_of_height
      (embedding_basis_coordinate_height b D.basis φ.toLinearMap hφ hH
        (fun i j => hb j i) (a n j : K) (ha n j) k)
    simpa only [Fintype.card_fin] using
      embedding_coordinate_height_budget d r H H hp hd hr hHp hHp
  let E : RationalFilteredNilmanifold K t r :=
    { filtration := F
      basis := b
      layerBasis := a
      lattice := D.lattice.comap (NilpotentLieBCHGroup.mapOfSteps φ)
      grid := N
      grid_pos := hN
      inner_grid := hin
      outer_grid := hout }
  have hp1 : 1 ≤ p + 2 := by linarith
  have h9 : (p + 2) ^ 9 ≤ (p + 2) ^ 11 := pow_le_pow_right₀ hp1 (by decide)
  have h8 : (p + 2) ^ 8 ≤ (p + 2) ^ 11 := pow_le_pow_right₀ hp1 (by decide)
  refine ⟨E, rfl, rfl, rfl, hr.trans (le_power_budget hp (by decide)),
    hNb.trans (Real.exp_le_exp.mpr h9), ?_, ?_⟩
  · intro i j k
    apply rationalLogHeight_le_of_height (hbracket i j k)
    simpa only [Fintype.card_fin] using hbracketBudget
  · exact fun n j k => (hLayer n j k).trans h8

include D in
theorem embedding_basis_card_le (b : Basis (Fin r) ℚ K)
    (φ : K →ₗ⁅ℚ⁆ L) (hφ : Function.Injective φ) : r ≤ d := by
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  have h := LinearMap.finrank_le_finrank_of_injective (f := φ.toLinearMap) hφ
  simpa only [finrank_eq_card_basis b, finrank_eq_card_basis D.basis, Fintype.card_fin] using h

theorem exists_model_of_embedding_logHeight (F : NilpotentLieFiltration K t)
    (b : Basis (Fin r) ℚ K) (φ : K →ₗ⁅ℚ⁆ L) (hφ : Function.Injective φ)
    {p : ℝ} (hD : D.GeometryComplexityLE p)
    (hb : ∀ j k, rationalLogHeight (D.basis.repr (φ (b j)) k) ≤ p)
    (hlayers : ∀ n : Fin (t + 1),
      ∃ a : Basis (Fin (finrank ℚ (F.layer (n.val + 1)))) ℚ (F.layer (n.val + 1)),
        ∀ j k, rationalLogHeight (D.basis.repr (φ (a j : K)) k) ≤ p) :
    ∃ E : RationalFilteredNilmanifold K t r,
      E.filtration = F ∧ E.basis = b ∧
      E.lattice = D.lattice.comap (NilpotentLieBCHGroup.mapOfSteps φ) ∧
      E.GeometryComplexityLE ((p + 3) ^ 11) := by
  have hp : 0 ≤ p := (Nat.cast_nonneg d).trans hD.1
  have hr : (r : ℝ) ≤ p := (Nat.cast_le.mpr (D.embedding_basis_card_le b φ hφ)).trans hD.1
  have hLayer : ∀ n : Fin (t + 1),
      ∃ a : Basis (Fin (finrank ℚ (F.layer (n.val + 1)))) ℚ (F.layer (n.val + 1)),
        ∀ j k, RationalHeightLE (D.basis.repr (φ (a j : K)) k) ⌈Real.exp p⌉₊ := by
    intro n
    obtain ⟨a, ha⟩ := hlayers n
    exact ⟨a, fun j k => rationalHeightLE_ceil_exp (ha j k)⟩
  obtain ⟨E, hEF, hEb, hEL, hE⟩ := D.exists_model_of_bounded_embedding F b φ hφ
    (one_le_ceil_exp p) (fun j k => rationalHeightLE_ceil_exp (hb j k)) hLayer
    (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k))
    (by linarith : 0 ≤ p + 1) (hD.1.trans (by linarith)) (hr.trans (by linarith))
    (ceil_exp_le_exp_add_one hp) (hD.2.1.trans (Real.exp_le_exp.mpr (by linarith)))
  refine ⟨E, hEF, hEb, hEL, ?_⟩
  convert hE using 1
  ring

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L s d)

theorem exists_dilationPair_layer_basis (q : ℚ) (n : ℕ) (hn : 1 ≤ n)
    {p : ℝ} (hD : D.GeometryComplexityLE p) (hq : rationalLogHeight q ≤ p) :
    ∃ b : Basis (Fin (finrank ℚ (D.filtration.dilationPairLayer q n))) ℚ
        (D.filtration.dilationPairLayer q n),
      ∀ j k, rationalLogHeight (D.basis.repr (b j).val.1 k) ≤ (n + 1 : ℝ) * (p + 1) ∧
        rationalLogHeight (D.basis.repr (b j).val.2 k) ≤ (n + 1 : ℝ) * (p + 1) := by
  have hp : 0 ≤ p := (Nat.cast_nonneg d).trans hD.1
  let H := ⌈Real.exp p⌉₊
  have hH : 1 ≤ H := one_le_ceil_exp p
  obtain ⟨a, ha⟩ := D.exists_positive_layer_basis (n + 1) (by omega) hD
  obtain ⟨b, hb⟩ := D.exists_positive_layer_basis n hn hD
  obtain ⟨c, hc⟩ := exists_scaledPair_basis_height D.basis
    (D.filtration.layer n) (D.filtration.layer (n + 1)) (D.filtration.antitone (Nat.le_succ n))
    a b (q ^ n) hH (one_le_pow₀ hH) ((rationalHeightLE_ceil_exp hq).pow n)
    (fun j k => rationalHeightLE_ceil_exp (ha j k))
    (fun j k => rationalHeightLE_ceil_exp (hb j k))
  have hbound : ((H * H ^ n : ℕ) : ℝ) ≤ Real.exp ((n + 1 : ℝ) * (p + 1)) := by
    rw [← pow_succ']
    simpa only [Nat.cast_add, Nat.cast_one] using ceil_exp_power_le_exp hp (n + 1)
  exact ⟨c, fun j k => ⟨rationalLogHeight_le_of_height (hc j k).1 hbound,
    rationalLogHeight_le_of_height (hc j k).2 hbound⟩⟩

theorem exists_dilationPair_filtration_basis (q : ℚ) (n : ℕ) (hn : 1 ≤ n)
    {p : ℝ} (hD : D.GeometryComplexityLE p) (hq : rationalLogHeight q ≤ p) :
    ∃ b : Basis (Fin (finrank ℚ ((D.filtration.dilationPairFiltration q).layer n))) ℚ
        ((D.filtration.dilationPairFiltration q).layer n),
      ∀ j k, rationalLogHeight (D.basis.repr (b j).val.val.1 k) ≤ (n + 1 : ℝ) * (p + 1) ∧
        rationalLogHeight (D.basis.repr (b j).val.val.2 k) ≤ (n + 1 : ℝ) * (p + 1) := by
  obtain ⟨b, hb⟩ := D.exists_dilationPair_layer_basis q n hn hD hq
  let e := D.filtration.dilationPairFiltrationLayerEquiv q n hn
  let c := (b.map e.symm).reindex (finCongr e.finrank_eq.symm)
  have hval (j) :
      ((c j : D.filtration.dilationPairSubalgebra q) : L × L) =
        (b ((finCongr e.finrank_eq.symm).symm j)).val := by
    simp only [c, Basis.reindex_apply, Basis.map_apply, e,
      NilpotentLieFiltration.dilationPairFiltrationLayerEquiv]
    rfl
  refine ⟨c, fun j k => ?_⟩
  rw [hval]
  exact hb _ k

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

def pairToPi : (L × L) →ₗ⁅ℚ⁆ (Fin 2 → L) :=
  liePiMap ![LieHom.fst ℚ L L, LieHom.snd ℚ L L]

@[simp] theorem pairToPi_zero (x : L × L) : pairToPi x 0 = x.1 := rfl

@[simp] theorem pairToPi_one (x : L × L) : pairToPi x 1 = x.2 := rfl

theorem pairToPi_injective : Function.Injective (pairToPi (L := L)) := by
  intro x y h
  exact Prod.ext (congrFun h 0) (congrFun h 1)

namespace NilpotentLieFiltration

variable {s : ℕ} (F : NilpotentLieFiltration L s)

def dilationPairToPi (q : ℚ) : F.dilationPairSubalgebra q →ₗ⁅ℚ⁆ (Fin 2 → L) :=
  pairToPi.comp (F.dilationPairSubalgebra q).incl

theorem dilationPairToPi_injective (q : ℚ) : Function.Injective (F.dilationPairToPi q) :=
  fun _ _ h => Subtype.ext (pairToPi_injective h)

theorem dilationPairToPi_mem (q : ℚ) {n : ℕ} {x : F.dilationPairSubalgebra q}
    (hx : x ∈ (F.dilationPairFiltration q).layer n) :
    F.dilationPairToPi q x ∈ (pi (fun _ : Fin 2 => F)).layer n := by
  apply (mem_pi_layer _ _ _).mpr
  intro i
  fin_cases i
  · exact hx.1
  · exact hx.2.1

end NilpotentLieFiltration

namespace RationalFilteredNilmanifold

variable {s d : ℕ} (D : RationalFilteredNilmanifold L s d)

theorem pair_product_basis_logHeight (x : L × L) {p : ℝ}
    (hx : ∀ k, rationalLogHeight (D.basis.repr x.1 k) ≤ p ∧
      rationalLogHeight (D.basis.repr x.2 k) ≤ p)
    (k : Fin (Fintype.card (Σ _ : Fin 2, Fin d))) :
    rationalLogHeight ((pi (fun _ : Fin 2 => D)).basis.repr (pairToPi x) k) ≤ p := by
  have h (j : Fin 2) (l : Fin d) : rationalLogHeight (D.basis.repr (pairToPi x j) l) ≤ p := by
    fin_cases j
    · exact (hx l).1
    · exact (hx l).2
  rw [productFinBasis_repr]
  exact h _ _

end RationalFilteredNilmanifold

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L s d)

noncomputable def dilationPairLattice (q : ℚ) : Subgroup (D.filtration.dilationPairFiltration q).Group :=
  (pi (fun _ : Fin 2 => D)).lattice.comap
    (NilpotentLieBCHGroup.mapOfSteps (D.filtration.dilationPairToPi q))

theorem dilationPairLattice_mem (q : ℚ) (x : (D.filtration.dilationPairFiltration q).Group) :
    x ∈ D.dilationPairLattice q ↔
      (⟨x.coord.val.1⟩ : D.filtration.Group) ∈ D.lattice ∧
      (⟨x.coord.val.2⟩ : D.filtration.Group) ∈ D.lattice := by
  change (NilpotentLieBCHGroup.mapOfSteps (D.filtration.dilationPairToPi q) x) ∈
    piBCHSubgroup (fun _ : Fin 2 => D.filtration) (fun _ : Fin 2 => D.lattice) ↔ _
  rw [mem_piBCHSubgroup]
  constructor
  · intro h
    exact ⟨h 0, h 1⟩
  · intro h i
    fin_cases i
    · exact h.1
    · exact h.2

noncomputable def dilationPairGeometryBudget (s : ℕ) (p : ℝ) : ℝ :=
  ((p + 4) ^ 2 + (s + 2) * (p + 1) + 6) ^ 11

theorem exists_dilationPair_model (q : ℚ) {p : ℝ}
    (hD : D.GeometryComplexityLE p) (hq : rationalLogHeight q ≤ p) :
    ∃ E : RationalFilteredNilmanifold (D.filtration.dilationPairSubalgebra q) s
        (finrank ℚ (D.filtration.dilationPairSubalgebra q)),
      E.filtration = D.filtration.dilationPairFiltration q ∧
      E.lattice = D.dilationPairLattice q ∧
      E.GeometryComplexityLE (dilationPairGeometryBudget s p) ∧
      finrank ℚ (D.filtration.dilationPairSubalgebra q) ≤ 2 * d ∧
      ∀ j k, rationalLogHeight (D.basis.repr (E.basis j).val.1 k) ≤ 2 * (p + 1) ∧
        rationalLogHeight (D.basis.repr (E.basis j).val.2 k) ≤ 2 * (p + 1) := by
  have hp : 0 ≤ p := (Nat.cast_nonneg d).trans hD.1
  let P := pi (fun _ : Fin 2 => D)
  let K := D.filtration.dilationPairSubalgebra q
  let F := D.filtration.dilationPairFiltration q
  let φ := D.filtration.dilationPairToPi q
  let C : ℝ := (s + 2) * (p + 1)
  let R : ℝ := (p + 4) ^ 2 + C + 3
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hCR : C ≤ R := by dsimp [R]; nlinarith only [sq_nonneg (p + 4)]
  have hP : P.GeometryComplexityLE R := by
    have hh := pi_geometry (fun _ : Fin 2 => D) (by linarith : 0 ≤ p + 2)
      (by simpa using (show (2 : ℝ) ≤ p + 2 by linarith))
      (fun _ => hD.mono D (by linarith : p ≤ p + 2))
    have hgeom : P.GeometryComplexityLE ((p + 4) ^ 2) := by
      simpa only [show p + 2 + 2 = p + 4 by ring] using hh
    exact hgeom.mono P (by dsimp [R]; linarith)
  obtain ⟨b, hb⟩ := D.exists_dilationPair_layer_basis q 1 (by decide) hD hq
  let bK : Basis (Fin (finrank ℚ K)) ℚ K := b
  have hbase : 2 * (p + 1) ≤ C := by
    apply mul_le_mul_of_nonneg_right _ (by linarith : 0 ≤ p + 1)
    exact le_add_of_nonneg_left (Nat.cast_nonneg s)
  have hbK (j) (k) : rationalLogHeight (P.basis.repr (φ (bK j)) k) ≤ R := by
    apply D.pair_product_basis_logHeight
    intro l
    have hh := hb j l
    norm_num only [Nat.cast_one, one_add_one_eq_two] at hh
    exact ⟨hh.1.trans (hbase.trans hCR), hh.2.trans (hbase.trans hCR)⟩
  have hlayers (n : Fin (s + 1)) :
      ∃ a : Basis (Fin (finrank ℚ (F.layer (n.val + 1)))) ℚ (F.layer (n.val + 1)),
        ∀ j k, rationalLogHeight (P.basis.repr (φ (a j)) k) ≤ R := by
    obtain ⟨a, ha⟩ := D.exists_dilationPair_filtration_basis q (n.val + 1) (by omega) hD hq
    refine ⟨a, fun j k => ?_⟩
    have hn : ((n.val + 1 : ℕ) + 1 : ℝ) ≤ (s + 2 : ℝ) := by
      exact_mod_cast (show n.val + 1 + 1 ≤ s + 2 by omega)
    have hbound := mul_le_mul_of_nonneg_right hn (show 0 ≤ p + 1 by linarith)
    apply D.pair_product_basis_logHeight
    intro l
    exact ⟨(ha j l).1.trans (hbound.trans hCR), (ha j l).2.trans (hbound.trans hCR)⟩
  have hφ := D.filtration.dilationPairToPi_injective q
  obtain ⟨E, hEF, hEb, hEL, hE⟩ := P.exists_model_of_embedding_logHeight F bK φ hφ hP hbK hlayers
  have hdim : finrank ℚ K ≤ 2 * d := by
    have hh := P.embedding_basis_card_le bK φ hφ
    simpa only [Fintype.card_sigma, Fintype.card_fin, Finset.sum_const,
      Finset.card_univ, smul_eq_mul] using hh
  refine ⟨E, hEF, hEL, ?_, hdim, ?_⟩
  · simpa only [R, C, dilationPairGeometryBudget, add_assoc,
      show (3 : ℝ) + 3 = 6 by norm_num] using hE
  · intro j k
    rw [hEb]
    have hh := hb j k
    norm_num only [Nat.cast_one, one_add_one_eq_two] at hh
    exact hh

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L s d)

theorem exists_dilationPair_model_of_eq (F : NilpotentLieFiltration L s)
    (hF : F = D.filtration) (q : ℚ) {p : ℝ}
    (hD : D.GeometryComplexityLE p) (hq : rationalLogHeight q ≤ p) :
    ∃ E : RationalFilteredNilmanifold (F.dilationPairSubalgebra q) s
        (finrank ℚ (F.dilationPairSubalgebra q)),
      E.filtration = F.dilationPairFiltration q ∧
      E.lattice = (pi (fun _ : Fin 2 => D)).lattice.comap
        (NilpotentLieBCHGroup.mapOfSteps (F.dilationPairToPi q)) ∧
      E.GeometryComplexityLE (dilationPairGeometryBudget s p) ∧
      finrank ℚ (F.dilationPairSubalgebra q) ≤ 2 * d ∧
      ∀ j k, rationalLogHeight (D.basis.repr (E.basis j).val.1 k) ≤ 2 * (p + 1) ∧
        rationalLogHeight (D.basis.repr (E.basis j).val.2 k) ≤ 2 * (p + 1) := by
  subst F
  exact D.exists_dilationPair_model q hD hq

namespace MultidegreeStructure

variable {σ : Type*} [Fintype σ] {bound : σ → ℕ}
  {D : RationalFilteredNilmanifold L s d} (M : D.MultidegreeStructure bound)

noncomputable def dilationPairLattice (q : ℚ) :
    Subgroup (M.filtration.ordinary.dilationPairFiltration q).Group :=
  (pi (fun _ : Fin 2 => D)).lattice.comap
    (NilpotentLieBCHGroup.mapOfSteps (M.filtration.ordinary.dilationPairToPi q))

theorem dilationPairLattice_mem (q : ℚ)
    (x : (M.filtration.ordinary.dilationPairFiltration q).Group) :
    x ∈ M.dilationPairLattice q ↔
      (⟨x.coord.val.1⟩ : D.filtration.Group) ∈ D.lattice ∧
      (⟨x.coord.val.2⟩ : D.filtration.Group) ∈ D.lattice := by
  change (NilpotentLieBCHGroup.mapOfSteps (M.filtration.ordinary.dilationPairToPi q) x) ∈
    piBCHSubgroup (fun _ : Fin 2 => D.filtration) (fun _ : Fin 2 => D.lattice) ↔ _
  rw [mem_piBCHSubgroup]
  constructor
  · intro h
    exact ⟨h 0, h 1⟩
  · intro h j
    fin_cases j
    · exact h.1
    · exact h.2

theorem exists_dilationPair_model (q : ℚ) {p : ℝ}
    (hM : M.ComplexityLE p) (hq : rationalLogHeight q ≤ p) :
    ∃ E : RationalFilteredNilmanifold (M.filtration.ordinary.dilationPairSubalgebra q) s
        (finrank ℚ (M.filtration.ordinary.dilationPairSubalgebra q)),
      E.filtration = M.filtration.ordinary.dilationPairFiltration q ∧
      E.lattice = M.dilationPairLattice q ∧
      E.GeometryComplexityLE (dilationPairGeometryBudget s p) ∧
      finrank ℚ (M.filtration.ordinary.dilationPairSubalgebra q) ≤ 2 * d ∧
      ∀ j k, rationalLogHeight (D.basis.repr (E.basis j).val.1 k) ≤ 2 * (p + 1) ∧
        rationalLogHeight (D.basis.repr (E.basis j).val.2 k) ≤ 2 * (p + 1) :=
  D.exists_dilationPair_model_of_eq M.filtration.ordinary M.ordinary q hM.1 hq

end MultidegreeStructure

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open Module
open scoped BigOperators

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound)

theorem exists_comparison_layer_basis {p : ℝ} (hM : M.ComplexityLE p) (n : ℕ) :
    ∃ b : Basis (Fin (finrank ℚ
        (M.filtration.comparisonLayer (fun i : ReplicatedIndex bound => i.1) n))) ℚ
        (M.filtration.comparisonLayer (fun i : ReplicatedIndex bound => i.1) n),
      ∀ j k, rationalLogHeight
        ((D.basis.prod (M.squarefreeFinBasis p)).repr (b j).val k) ≤
        comparisonBasisBudget (∑ i, bound i) p := by
  have hp : 0 ≤ p := (Nat.cast_nonneg d).trans hM.1.1
  obtain ⟨b, hb⟩ := M.exists_comparison_layer_basis_height hM n
  exact ⟨b, fun j k => rationalLogHeight_le_of_height (hb j k)
    (comparisonBasisHeight_le_exp bound hp)⟩

theorem exists_comparison_filtration_basis {p : ℝ} (hM : M.ComplexityLE p)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ b : Basis (Fin (finrank ℚ
        ((M.filtration.comparisonFiltration (fun i : ReplicatedIndex bound => i.1)).layer n))) ℚ
        ((M.filtration.comparisonFiltration (fun i : ReplicatedIndex bound => i.1)).layer n),
      ∀ j k, rationalLogHeight
        ((D.basis.prod (M.squarefreeFinBasis p)).repr (b j).val.val k) ≤
        comparisonBasisBudget (∑ i, bound i) p := by
  obtain ⟨b, hb⟩ := M.exists_comparison_layer_basis hM n
  let e := M.filtration.comparisonFiltrationLayerEquiv
    (fun i : ReplicatedIndex bound => i.1) n hn
  let c := (b.map e.symm).reindex (finCongr e.finrank_eq.symm)
  have hval (j) : (c j).val.val = (b ((finCongr e.finrank_eq.symm).symm j)).val := by
    simp only [c, Basis.reindex_apply, Basis.map_apply, e,
      MultidegreeLieFiltration.comparisonFiltrationLayerEquiv]
    rfl
  refine ⟨c, fun j k => ?_⟩
  rw [hval]
  exact hb _ k

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open Module
open scoped BigOperators

variable {σ : Type} {L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound)

noncomputable def comparisonGeometryBudget (t : ℕ) (p q : ℝ) : ℝ :=
  ((p + q + 4) ^ 2 + comparisonBasisBudget t p + 6) ^ 11

theorem comparisonSubalgebra_finrank_le (p : ℝ) :
    finrank ℚ (M.filtration.comparisonSubalgebra (fun i : ReplicatedIndex bound => i.1)) ≤
      (2 ^ (∑ i, bound i) + 1) * d := by
  have hdim : finrank ℚ
      (M.filtration.comparisonSubalgebra (fun i : ReplicatedIndex bound => i.1)) ≤
        d + Fintype.card M.SquarefreeBasisIndex := by
    have h := lie_subalgebra_finrank_le (D.basis.prod (M.squarefreeFinBasis p))
      (M.filtration.comparisonSubalgebra (fun i : ReplicatedIndex bound => i.1))
    simpa only [Fintype.card_sum, Fintype.card_fin] using h
  have hcard := M.squarefreeBasisIndex_card_le p
  calc
    _ ≤ d + Fintype.card M.SquarefreeBasisIndex := hdim
    _ ≤ d + 2 ^ (∑ i, bound i) * d := Nat.add_le_add_left hcard d
    _ = _ := by ring

theorem exists_comparison_model {p q : ℝ} (hM : M.ComplexityLE p)
    (B : ℕ) (hB : 0 < B) (hstable : M.SquarefreeGridStable p B)
    (hE : (M.squarefreeModel p B hB hstable).GeometryComplexityLE q) :
    ∃ E : RationalFilteredNilmanifold
        (M.filtration.comparisonSubalgebra (fun i : ReplicatedIndex bound => i.1))
        (max s (Fintype.card (ReplicatedIndex bound)))
        (finrank ℚ (M.filtration.comparisonSubalgebra (fun i : ReplicatedIndex bound => i.1))),
      E.filtration = M.filtration.comparisonFiltration (fun i : ReplicatedIndex bound => i.1) ∧
      E.lattice = M.comparisonLattice p B hB hstable ∧
      E.GeometryComplexityLE (comparisonGeometryBudget (∑ i, bound i) p q) ∧
      ∀ j k, rationalLogHeight
        ((D.basis.prod (M.squarefreeFinBasis p)).repr (E.basis j).val k) ≤
        comparisonBasisBudget (∑ i, bound i) p := by
  have hp : 0 ≤ p := (Nat.cast_nonneg d).trans hM.1.1
  let P := M.comparisonAmbient p B hB hstable
  let K := M.filtration.comparisonSubalgebra (fun i : ReplicatedIndex bound => i.1)
  let F := M.filtration.comparisonFiltration (fun i : ReplicatedIndex bound => i.1)
  let C := comparisonBasisBudget (∑ i, bound i) p
  let R := (p + q + 4) ^ 2 + C + 3
  have hC : 0 ≤ C := by dsimp [C, comparisonBasisBudget]; positivity
  have hCR : C ≤ R := by dsimp [R]; nlinarith only [sq_nonneg (p + q + 4)]
  have hP : P.GeometryComplexityLE R :=
    (M.comparisonAmbient_geometry B hB hstable hM.1 hE).mono P
      (by dsimp [R]; linarith)
  obtain ⟨b, hb⟩ := M.exists_comparison_layer_basis hM 1
  let bK : Basis (Fin (finrank ℚ K)) ℚ K := b
  have hbK (j k) : rationalLogHeight (P.basis.repr (M.comparisonToAmbient (bK j)) k) ≤ R :=
    (M.comparisonAmbient_point_logHeight p B hB hstable (bK j) (hb j) k).trans hCR
  have hlayers (n : Fin (max s (Fintype.card (ReplicatedIndex bound)) + 1)) :
      ∃ a : Basis (Fin (finrank ℚ (F.layer (n.val + 1)))) ℚ (F.layer (n.val + 1)),
        ∀ j k, rationalLogHeight
          (P.basis.repr (M.comparisonToAmbient (a j : K)) k) ≤ R := by
    obtain ⟨a, ha⟩ := M.exists_comparison_filtration_basis hM (n.val + 1) (by omega)
    exact ⟨a, fun j k =>
      (M.comparisonAmbient_point_logHeight p B hB hstable (a j) (ha j) k).trans hCR⟩
  obtain ⟨E, hEF, hEb, hEL, hgeom⟩ := P.exists_model_of_embedding_logHeight F bK
    M.comparisonToAmbient M.comparisonToAmbient_injective hP hbK hlayers
  refine ⟨E, hEF, hEL, ?_, ?_⟩
  · simpa only [R, C, comparisonGeometryBudget, add_assoc,
      show (3 : ℝ) + 3 = 6 by norm_num] using hgeom
  · intro j k
    rw [hEb]
    exact hb j k

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

theorem exists_comparisonModel_cost (t : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      comparisonGeometryBudget t p (squarefreeFrequencyModelBudget t p) ≤ (p + C) ^ C := by
  let X : Polynomial ℕ := Polynomial.X
  let K := bchIntegralDenominatorBound t + 5
  let A := Polynomial.C (2 ^ t) * X + (X + 3) ^ 8 + Polynomial.C (2 ^ t) * (X + 3) ^ 5
  let Q := A + (A + Polynomial.C K) ^ K
  let B := X + 1 + Polynomial.C (t ^ 2)
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget (((X + Q + 4) ^ 2 + B + 6) ^ 11)
  refine ⟨C, hC, ?_⟩
  intro p hp
  simpa [X, K, A, Q, B, comparisonGeometryBudget, comparisonBasisBudget,
    squarefreeFrequencyModelBudget, squarefreeFrequencyInputBudget, squarefreeInputBudget,
    replicatedFrequencyDenominatorBudget, Polynomial.eval₂_pow] using hbound p hp

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open Module
open scoped BigOperators

variable {σ : Type} {L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound)

theorem exists_controlled_comparison_model {p : ℝ} (hM : M.ComplexityLE p)
    (η : L →ₗ[ℚ] ℚ) (hη : ∀ i, rationalLogHeight (η (D.basis i)) ≤ p) :
    ∃ (B : ℕ) (hB : 0 < B) (hstable : M.SquarefreeGridStable p B),
      (M.squarefreeModelMultidegree p B hB hstable).ComplexityLE
        (squarefreeFrequencyModelBudget (∑ i, bound i) p) ∧
      (∀ i, rationalLogHeight (M.filtration.replicatedFrequency η
        ((M.squarefreeModel p B hB hstable).basis i)) ≤
          squarefreeFrequencyModelBudget (∑ i, bound i) p) ∧
      (∀ z : (M.squarefreeModel p B hB hstable).RealGroup,
        z ∈ (M.squarefreeModel p B hB hstable).realLattice →
          ∃ n : ℤ, realifyFunctional (M.filtration.replicatedFrequency η) z.coord = n) ∧
      ∃ E : RationalFilteredNilmanifold
          (M.filtration.comparisonSubalgebra (fun i : ReplicatedIndex bound => i.1))
          (max s (Fintype.card (ReplicatedIndex bound)))
          (finrank ℚ (M.filtration.comparisonSubalgebra (fun i : ReplicatedIndex bound => i.1))),
        E.filtration = M.filtration.comparisonFiltration (fun i : ReplicatedIndex bound => i.1) ∧
        E.lattice = M.comparisonLattice p B hB hstable ∧
        E.GeometryComplexityLE (comparisonGeometryBudget (∑ i, bound i) p
          (squarefreeFrequencyModelBudget (∑ i, bound i) p)) ∧
        ∀ j k, rationalLogHeight
          ((D.basis.prod (M.squarefreeFinBasis p)).repr (E.basis j).val k) ≤
          comparisonBasisBudget (∑ i, bound i) p := by
  obtain ⟨B, hB, hstable, hE, hfreq, hint⟩ := M.exists_controlled_replicated_frequency hM η hη
  exact ⟨B, hB, hstable, hE, hfreq, hint, M.exists_comparison_model hM B hB hstable hE.1⟩

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RefilteredKernelConstantBounds
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open scoped TensorProduct

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
  [LieRing M] [LieAlgebra ℚ M] {s : ℕ}
  (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M s)
  (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)

include hφ in

theorem realificationLieHom_layer_surjective
    (hsurj : ∀ j, ∀ y ∈ G.layer j, ∃ x ∈ F.layer j, φ x = y)
    (j : ℕ) (y : ℝ ⊗[ℚ] M) (hy : y ∈ G.realification.layer j) :
    ∃ x ∈ F.realification.layer j, realificationLieHom φ x = y := by
  have hmap : (F.layer j).map φ.toLinearMap = G.layer j := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hφ j x hx
    · intro y hy
      obtain ⟨x, hx, hxy⟩ := hsurj j y hy
      exact ⟨x, hx, hxy⟩
  have hreal : ((F.layer j).baseChange ℝ).map (φ.toLinearMap.baseChange ℝ) =
      (G.layer j).baseChange ℝ := by
    rw [← realification_map, hmap]
  change y ∈ (G.layer j).baseChange ℝ at hy
  rw [← hreal] at hy
  obtain ⟨x, hx, hxy⟩ := hy
  exact ⟨x, hx, hxy⟩

theorem realificationLieHom_top_kernel_eq_zero
    (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)
    (hinj : ∀ x ∈ F.layer s, φ x = 0 → x = 0)
    (x : ℝ ⊗[ℚ] L) (hx : x ∈ F.realification.layer s)
    (hzero : realificationLieHom φ x = 0) : x = 0 := by
  let f := (G.layer s).subtype.comp (φ.toLinearMap.restrict (hφ s))
  have hker : LinearMap.ker f = ⊥ := by
    apply bot_unique
    intro z hz
    change z = 0
    exact Subtype.ext (hinj z z.property hz)
  have hkerReal : LinearMap.ker (f.baseChange ℝ) = ⊥ := by
    rw [← realification_ker, hker, Submodule.baseChange_bot]
  change x ∈ LinearMap.range ((F.layer s).subtype.baseChange ℝ) at hx
  obtain ⟨z, hz⟩ := hx
  have hfz : f.baseChange ℝ z = 0 := by
    rw [show f = φ.toLinearMap.comp (F.layer s).subtype from rfl, LinearMap.baseChange_comp]
    change φ.toLinearMap.baseChange ℝ ((F.layer s).subtype.baseChange ℝ z) = 0
    rw [hz]
    exact hzero
  have hz0 : z = 0 := by
    have hm : z ∈ LinearMap.ker (f.baseChange ℝ) := hfz
    rwa [hkerReal, Submodule.mem_bot] at hm
  rw [← hz, hz0, map_zero]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3
open Module
open scoped TensorProduct BigOperators

theorem realification_fractional_integer_split {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℚ V] (b : Basis ι ℚ V) (x : ℝ ⊗[ℚ] V) :
    ∃ (e : ℝ ⊗[ℚ] V) (r : V),
      x = e + (1 : ℝ) ⊗ₜ[ℚ] r ∧
      (∀ i, 0 ≤ (b.baseChange ℝ).repr e i ∧ (b.baseChange ℝ).repr e i < 1) ∧
      ∀ i, ∃ z : ℤ, b.repr r i = z := by
  let B := b.baseChange ℝ
  let r := b.equivFun.symm (fun i => (⌊B.repr x i⌋ : ℚ))
  let e := x - (1 : ℝ) ⊗ₜ[ℚ] r
  have hr (i) : b.repr r i = (⌊B.repr x i⌋ : ℚ) := by
    change b.equivFun (b.equivFun.symm _) i = _
    rw [LinearEquiv.apply_symm_apply]
  have he (i) : B.repr e i = Int.fract (B.repr x i) := by
    change B.repr (x - (1 : ℝ) ⊗ₜ[ℚ] r) i = _
    rw [map_sub, Finsupp.sub_apply, Module.Basis.baseChange_repr_tmul (S := ℝ), hr]
    simp only [Rat.smul_def, Rat.cast_intCast, mul_one]
    rfl
  refine ⟨e, r, by dsimp [e]; abel, ?_, fun i => ⟨⌊B.repr x i⌋, hr i⟩⟩
  intro i
  change 0 ≤ B.repr e i ∧ B.repr e i < 1
  rw [he]
  exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem exists_fractional_integer_kernel_correction
    {ι L M : Type*} [Fintype ι] [AddCommGroup L] [Module ℚ L]
    [AddCommGroup M] [Module ℚ M] (φ : L →ₗ[ℚ] M)
    (H : Submodule ℚ L) (b : Basis ι ℚ (LinearMap.ker φ))
    (x : ℝ ⊗[ℚ] L) (hx : φ.baseChange ℝ x ∈ (H.map φ).baseChange ℝ) :
    ∃ (e : ℝ ⊗[ℚ] LinearMap.ker φ) (r : LinearMap.ker φ),
      (∀ i, 0 ≤ (b.baseChange ℝ).repr e i ∧ (b.baseChange ℝ).repr e i < 1) ∧
      (∀ i, ∃ z : ℤ, b.repr r i = z) ∧
      x - (LinearMap.ker φ).subtype.baseChange ℝ e -
        (1 : ℝ) ⊗ₜ[ℚ] (r : L) ∈ H.baseChange ℝ := by
  rw [realification_map] at hx
  obtain ⟨y, hy, hxy⟩ := hx
  have hk : x - y ∈ (LinearMap.ker φ).baseChange ℝ := by
    rw [realification_ker, LinearMap.mem_ker, map_sub, hxy, sub_self]
  obtain ⟨k, hk⟩ := hk
  obtain ⟨e, r, heq, he, hr⟩ := realification_fractional_integer_split b k
  refine ⟨e, r, he, hr, ?_⟩
  have heq' := congrArg ((LinearMap.ker φ).subtype.baseChange ℝ) heq
  rw [hk, map_add, LinearMap.baseChange_tmul] at heq'
  change x - y = (LinearMap.ker φ).subtype.baseChange ℝ e + (1 : ℝ) ⊗ₜ[ℚ] (r : L) at heq'
  have hfinal : x - (LinearMap.ker φ).subtype.baseChange ℝ e -
      (1 : ℝ) ⊗ₜ[ℚ] (r : L) = y := by
    rw [show x = (x - y) + y by abel, heq']
    abel
  rwa [hfinal]

namespace NilpotentLieFiltration

variable {ι L M : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s t : ℕ}
    (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
    (φ : L →ₗ⁅ℚ⁆ M) (H : Submodule ℚ L) (hH : F.layer 2 ≤ H)
    (b : Basis ι ℚ (LinearMap.ker φ.toLinearMap))

include hH

theorem exists_kernel_constant_factors (g : F.realification.Group)
    (hg : realificationLieHom φ g.coord ∈ (H.map φ.toLinearMap).baseChange ℝ) :
    ∃ (e : ℝ ⊗[ℚ] LinearMap.ker φ.toLinearMap) (r : LinearMap.ker φ.toLinearMap),
      (∀ i, 0 ≤ (b.baseChange ℝ).repr e i ∧ (b.baseChange ℝ).repr e i < 1) ∧
      (∀ i, ∃ z : ℤ, b.repr r i = z) ∧
      let kE : F.realification.Group := ⟨(LinearMap.ker φ.toLinearMap).subtype.baseChange ℝ e⟩
      let kR : F.realification.Group := ⟨(1 : ℝ) ⊗ₜ[ℚ] (r : L)⟩
      NilpotentLieBCHGroup.realificationMap (hnil := F.lowerCentralSeries_eq_bot)
        (hM := G.lowerCentralSeries_eq_bot) φ kE = 1 ∧
      NilpotentLieBCHGroup.realificationMap (hnil := F.lowerCentralSeries_eq_bot)
        (hM := G.lowerCentralSeries_eq_bot) φ kR = 1 ∧
      (kE⁻¹ * g * kR⁻¹).coord ∈ H.baseChange ℝ := by
  obtain ⟨e, r, he, hr, hlin⟩ :=
    exists_fractional_integer_kernel_correction φ.toLinearMap H b g.coord hg
  refine ⟨e, r, he, hr, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · apply NilpotentLieBCHGroup.ext
    change φ.toLinearMap.baseChange ℝ
      ((LinearMap.ker φ.toLinearMap).subtype.baseChange ℝ e) = 0
    have hm : (LinearMap.ker φ.toLinearMap).subtype.baseChange ℝ e ∈
        (LinearMap.ker φ.toLinearMap).baseChange ℝ := ⟨e, rfl⟩
    rwa [realification_ker, LinearMap.mem_ker] at hm
  · apply NilpotentLieBCHGroup.ext
    change φ.toLinearMap.baseChange ℝ ((1 : ℝ) ⊗ₜ[ℚ] (r : L)) = 0
    rw [LinearMap.baseChange_tmul, show φ.toLinearMap (r : L) = 0 from r.property,
      TensorProduct.tmul_zero]
  · let a := (LinearMap.ker φ.toLinearMap).subtype.baseChange ℝ e
    let c := (1 : ℝ) ⊗ₜ[ℚ] (r : L)
    have hbch := F.realification.bch_triple_sub_sum_mem_next_layer 1 (-a) g.coord (-c)
      (by rw [F.realification.one_eq_top]; trivial)
      (by rw [F.realification.one_eq_top]; trivial)
    have hm : lieBCH s (lieBCH s (-a) g.coord) (-c) - (-a + g.coord + -c) ∈
        H.baseChange ℝ := Submodule.baseChange_mono ℝ hH hbch
    have hlin' : -a + g.coord + -c ∈ H.baseChange ℝ := by
      convert hlin using 1
      dsimp [a, c]
      abel
    have hh := (H.baseChange ℝ).add_mem hm hlin'
    simpa only [sub_add_cancel, NilpotentLieBCHGroup.coord_mul,
      NilpotentLieBCHGroup.coord_inv] using hh

end NilpotentLieFiltration

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct BigOperators

section Linear

variable {ι κ V L : Type*} [Fintype κ] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup L] [Module ℚ L]

theorem scalarExtension_coordinate_sum (b : Basis ι ℚ L) (bk : Basis κ ℚ V)
    (f : V →ₗ[ℚ] L) (x : ℝ ⊗[ℚ] V) (i : ι) :
    (b.baseChange ℝ).repr (f.baseChange ℝ x) i =
      ∑ j, (bk.baseChange ℝ).repr x j * (b.repr (f (bk j)) i : ℝ) := by
  classical
  conv_lhs => rw [← (bk.baseChange ℝ).sum_repr x]
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, smul_eq_mul, scalarExtension_basis_coordinates]

theorem scalarExtension_fractional_coordinates_bound
    (b : Basis ι ℚ L) (bk : Basis κ ℚ V) (f : V →ₗ[ℚ] L)
    (H : ℝ)
    (hentries : ∀ i j, |(b.repr (f (bk j)) i : ℝ)| ≤ H)
    (x : ℝ ⊗[ℚ] V)
    (hx : ∀ j, 0 ≤ (bk.baseChange ℝ).repr x j ∧ (bk.baseChange ℝ).repr x j < 1)
    (i : ι) :
    |(b.baseChange ℝ).repr (f.baseChange ℝ x) i| ≤ (Fintype.card κ : ℝ) * H := by
  rw [scalarExtension_coordinate_sum b bk f x i]
  calc
    _ ≤ ∑ j, |(bk.baseChange ℝ).repr x j * (b.repr (f (bk j)) i : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : κ, H := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_of_nonneg (hx j).1]
      exact (mul_le_mul (hx j).2.le (hentries i j) (abs_nonneg _) (by norm_num)).trans
        (by rw [one_mul])
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem integral_basis_image_denominatorGrid
    (b : Basis ι ℚ L) (bk : Basis κ ℚ V) (f : V →ₗ[ℚ] L)
    (q : ℕ) (hentries : ∀ j, (fun i => b.repr (f (bk j)) i) ∈ denominatorGrid q)
    (r : V) (hr : ∀ j, ∃ z : ℤ, bk.repr r j = z) :
    (fun i => b.repr (f r) i) ∈ denominatorGrid q := by
  classical
  choose z hz using hr
  choose a ha using hentries
  refine ⟨fun i => ∑ j, z j * a j i, ?_⟩
  intro i
  change (q : ℚ) * b.repr (f r) i = ((∑ j, z j * a j i : ℤ) : ℚ)
  conv_lhs => rw [← bk.sum_repr r]
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hj : (q : ℚ) * b.repr (f (bk j)) i = (a j i : ℚ) := ha j i
  rw [hz, ← hj]
  ring

theorem integral_basis_image_realDenominatorGrid
    (b : Basis ι ℚ L) (bk : Basis κ ℚ V) (f : V →ₗ[ℚ] L)
    (q : ℕ) (hentries : ∀ j, (fun i => b.repr (f (bk j)) i) ∈ denominatorGrid q)
    (r : V) (hr : ∀ j, ∃ z : ℤ, bk.repr r j = z) :
    (fun i => (b.baseChange ℝ).repr ((1 : ℝ) ⊗ₜ[ℚ] f r) i) ∈ realDenominatorGrid q := by
  have h := integral_basis_image_denominatorGrid b bk f q hentries r hr
  have hreal := (real_cast_mem_denominatorGrid_iff q (fun i => b.repr (f r) i)).mpr h
  simpa only [Basis.baseChange_repr_tmul (S := ℝ), Rat.smul_def, mul_one] using hreal

theorem exists_basis_image_bounds_of_height [Fintype ι]
    (b : Basis ι ℚ L) (bk : Basis κ ℚ V) (f : V →ₗ[ℚ] L)
    (H : ℕ) (hentries : ∀ i j, RationalHeightLE (b.repr (f (bk j)) i) H) :
    ∃ q : ℕ, 0 < q ∧ q ≤ H ^ (Fintype.card ι * Fintype.card κ) ∧
      (∀ i j, |(b.repr (f (bk j)) i : ℝ)| ≤ H) ∧
      ∀ j, (fun i => b.repr (f (bk j)) i) ∈ denominatorGrid q := by
  classical
  let A : Matrix ι κ ℚ := fun i j => b.repr (f (bk j)) i
  refine ⟨matrixDenominator A, matrixDenominator_pos A,
    matrixDenominator_le A hentries, fun i j => (hentries i j).abs_real_le, ?_⟩
  intro j
  refine ⟨fun i => clearedMatrix A i j, fun i => ?_⟩
  exact (congrFun (congrFun (clearedMatrix_cast A) i) j).symm

end Linear

namespace NilpotentLieFiltration

variable {ι κ L M : Type*} [Fintype κ] [LieRing L] [LieAlgebra ℚ L]
  [LieRing M] [LieAlgebra ℚ M] {s t : ℕ}

theorem exists_kernel_constant_factors_with_bounds
    (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
    (φ : L →ₗ⁅ℚ⁆ M) (S : Submodule ℚ L) (hS : F.layer 2 ≤ S)
    (b : Basis ι ℚ L) (bk : Basis κ ℚ (LinearMap.ker φ.toLinearMap))
    (H : ℝ) (q : ℕ)
    (hbound : ∀ i j, |(b.repr (bk j : L) i : ℝ)| ≤ H)
    (hgrid : ∀ j, (fun i => b.repr (bk j : L) i) ∈ denominatorGrid q)
    (g : F.realification.Group)
    (hg : realificationLieHom φ g.coord ∈ (S.map φ.toLinearMap).baseChange ℝ) :
    ∃ (e : ℝ ⊗[ℚ] LinearMap.ker φ.toLinearMap) (r : LinearMap.ker φ.toLinearMap),
      (∀ j, 0 ≤ (bk.baseChange ℝ).repr e j ∧ (bk.baseChange ℝ).repr e j < 1) ∧
      (∀ j, ∃ z : ℤ, bk.repr r j = z) ∧
      let kE : F.realification.Group := ⟨(LinearMap.ker φ.toLinearMap).subtype.baseChange ℝ e⟩
      let kR : F.realification.Group := ⟨(1 : ℝ) ⊗ₜ[ℚ] (r : L)⟩
      (∀ i, |(b.baseChange ℝ).repr kE.coord i| ≤ (Fintype.card κ : ℝ) * H) ∧
      (fun i => (b.baseChange ℝ).repr kR.coord i) ∈ realDenominatorGrid q ∧
      NilpotentLieBCHGroup.realificationMap (hnil := F.lowerCentralSeries_eq_bot)
        (hM := G.lowerCentralSeries_eq_bot) φ kE = 1 ∧
      NilpotentLieBCHGroup.realificationMap (hnil := F.lowerCentralSeries_eq_bot)
        (hM := G.lowerCentralSeries_eq_bot) φ kR = 1 ∧
      (kE⁻¹ * g * kR⁻¹).coord ∈ S.baseChange ℝ := by
  obtain ⟨e, r, he, hr, hfac⟩ := F.exists_kernel_constant_factors G φ S hS bk g hg
  refine ⟨e, r, he, hr, ?_⟩
  dsimp only
  refine ⟨?_, ?_, hfac⟩
  · exact scalarExtension_fractional_coordinates_bound b bk
      (LinearMap.ker φ.toLinearMap).subtype H hbound e he
  · exact integral_basis_image_realDenominatorGrid b bk
      (LinearMap.ker φ.toLinearMap).subtype q hgrid r hr

end NilpotentLieFiltration

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SampledNativeModel
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem detector_of_unit_detector {X : Type*} [Fintype X]
    (μ : FiniteProbabilityWeights X) (S : Seminorm ℂ (X → ℂ)) (atoms : Set (X → ℂ))
    {R δ β : ℝ} (hR : 0 < R)
    (hdetect : ∀ g : X → ℂ, (∀ x, ‖g x‖ ≤ 1) → δ / R ≤ S g →
      ∃ Q ∈ atoms, β ≤ ‖μ.correlation g Q‖)
    (f : X → ℂ) (hf : ∀ x, ‖f x‖ ≤ R) (hS : δ ≤ S f) :
    ∃ Q ∈ atoms, R * β ≤ ‖μ.correlation f Q‖ := by
  let g : X → ℂ := (R : ℂ)⁻¹ • f
  have hg (x : X) : ‖g x‖ ≤ 1 := by
    change ‖(R : ℂ)⁻¹ * f x‖ ≤ 1
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le]
    calc
      R⁻¹ * ‖f x‖ ≤ R⁻¹ * R := mul_le_mul_of_nonneg_left (hf x) (inv_nonneg.mpr hR.le)
      _ = 1 := inv_mul_cancel₀ hR.ne'
  have hSg : δ / R ≤ S g := by
    dsimp only [g]
    rw [map_smul_eq_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le]
    simpa only [div_eq_mul_inv, mul_comm] using
      mul_le_mul_of_nonneg_left hS (inv_nonneg.mpr hR.le)
  obtain ⟨Q, hQ, hcorr⟩ := hdetect g hg hSg
  have heq : μ.correlation g Q = (R : ℂ)⁻¹ * μ.correlation f Q := by
    simp only [FiniteProbabilityWeights.correlation, g, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [heq, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le] at hcorr
  refine ⟨Q, hQ, ?_⟩
  have h := mul_le_mul_of_nonneg_left hcorr hR.le
  simpa only [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul] using h

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

structure NativeSampleCorrelation {σ X : Type*} (w : σ → ℕ)
    (degree : ℕ) (p : ℝ) (S : Finset X) (sample : X → σ → ℤ) (f : X → ℂ) where
  L : Type
  [lie : LieRing L]
  [algebra : LieAlgebra ℚ L]
  dim : ℕ
  [topology : TopologicalSpace (ℝ ⊗[ℚ] L)]
  [topologicalAdd : IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [continuousSMul : ContinuousSMul ℝ (ℝ ⊗[ℚ] L)]
  [hausdorff : T2Space (ℝ ⊗[ℚ] L)]
  model : RationalFilteredNilmanifold L degree dim
  test : model.Niltest w
  complexity : test.ComplexityLE p
  correlation : Real.exp (-p) ≤ ‖𝔼 x ∈ S, f x * star (test.eval (sample x))‖

attribute [local instance] NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

namespace NativeSampleCorrelation

variable {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p q : ℝ}
  {S : Finset X} {sample : X → σ → ℤ} {f : X → ℂ}

noncomputable def mono (V : NativeSampleCorrelation w s p S sample f) (hpq : p ≤ q) :
    NativeSampleCorrelation w s q S sample f :=
  { V with
    complexity := V.complexity.mono hpq
    correlation := (Real.exp_le_exp.mpr (neg_le_neg hpq)).trans V.correlation }

theorem exists_of_expansion {eta : (σ → ℤ) → ℂ}
    (E : NativeIntegerExpansion w s p eta) (hq : 0 ≤ q)
    (hcorr : Real.exp (-q) ≤ ‖𝔼 x ∈ S, f x * star (eta (sample x))‖) :
    Nonempty (NativeSampleCorrelation w s (q + p) S sample f) := by
  obtain ⟨i, hi⟩ := E.select_sample_correlation S sample f hcorr
  exact ⟨{
    L := E.L i
    dim := E.dim i
    model := E.model i
    test := E.test i
    complexity := (E.complexity i).mono (le_add_of_nonneg_left hq)
    correlation := hi }⟩

end NativeSampleCorrelation

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct Pointwise BigOperators

structure NativeSampleModel {σ X : Type*} (w : σ → ℕ) (degree : ℕ) (p : ℝ)
    (sample : X → σ → ℤ) (f : X → ℂ) where
  L : Type
  [lie : LieRing L]
  [algebra : LieAlgebra ℚ L]
  dim : ℕ
  [topology : TopologicalSpace (ℝ ⊗[ℚ] L)]
  [topologicalAdd : IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [continuousSMul : ContinuousSMul ℝ (ℝ ⊗[ℚ] L)]
  [hausdorff : T2Space (ℝ ⊗[ℚ] L)]
  model : RationalFilteredNilmanifold L degree dim
  test : model.Niltest w
  norm : test.normBound ≤ 1
  complexity : test.ComplexityLE p
  eval : ∀ x, f x = test.eval (sample x)

attribute [local instance] NativeSampleModel.lie NativeSampleModel.algebra
  NativeSampleModel.topology NativeSampleModel.topologicalAdd
  NativeSampleModel.continuousSMul NativeSampleModel.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

variable {σ X : Type*} {w : σ → ℕ} {degree : ℕ} {p : ℝ}
  {sample : X → σ → ℤ} {f : X → ℂ}

noncomputable def NativeSampleModel.constOne (hp : 2 ≤ p) :
    NativeSampleModel w degree p sample (fun _ => 1) where
  L := RationalTorus.Algebra 0
  dim := 0
  model := RationalTorus.trivialNilmanifold degree
  test := RationalFilteredNilmanifold.Niltest.const (RationalTorus.trivialNilmanifold degree) w 1
  norm := by simp [RationalFilteredNilmanifold.Niltest.const]
  complexity := RationalTorus.trivialNilmanifold_const_one_complexity degree w hp
  eval _ := rfl

noncomputable def NativeSampleCorrelation.ofMean {S : Finset X} (hp : 2 ≤ p)
    (hmean : Real.exp (-p) ≤ ‖𝔼 x ∈ S, f x‖) :
    NativeSampleCorrelation w degree p S sample f where
  L := RationalTorus.Algebra 0
  dim := 0
  model := RationalTorus.trivialNilmanifold degree
  test := RationalFilteredNilmanifold.Niltest.const (RationalTorus.trivialNilmanifold degree) w 1
  complexity := RationalTorus.trivialNilmanifold_const_one_complexity degree w hp
  correlation := by simpa only [RationalFilteredNilmanifold.Niltest.eval_const, star_one, mul_one] using hmean

noncomputable def NativeSampleModel.smul (F : NativeSampleModel w degree p sample f)
    (c : ℂ) (hc : ‖c‖ ≤ 1) : NativeSampleModel w degree p sample (c • f) where
  L := F.L
  dim := F.dim
  model := F.model
  test := F.test.scaleComplex c
  norm := (F.test.scaleComplex_norm hc).trans F.norm
  complexity := F.test.scaleComplex_complexity hc F.complexity
  eval x := by change c * f x = c * F.test.eval (sample x); rw [F.eval]

theorem NativeSampleModel.norm_le (F : NativeSampleModel w degree p sample f) (x : X) :
    ‖f x‖ ≤ 1 := by
  rw [F.eval]
  exact (F.test.norm_eval_le _).trans F.norm

noncomputable def NativeSampleCorrelation.toSampleModel {S : Finset X}
    (V : NativeSampleCorrelation w degree p S sample f) (hV : V.test.normBound ≤ 1) :
    NativeSampleModel w degree p sample (fun x => V.test.eval (sample x)) where
  L := V.L
  dim := V.dim
  model := V.model
  test := V.test
  norm := hV
  complexity := V.complexity
  eval _ := rfl

def twistedNativeSampleFunctions {I : Type*} (w : σ → ℕ) (degree : ℕ) (p : ℝ)
    (sample : X → σ → ℤ) (twist : I → X → ℂ) : Set (X → ℂ) :=
  {f | f = 0 ∨ ∃ i g, Nonempty (NativeSampleModel w degree p sample g) ∧
    f = fun x => star (twist i x) * g x}

theorem twistedNativeSampleFunctions_zero {I : Type*} (twist : I → X → ℂ) :
    (0 : X → ℂ) ∈ twistedNativeSampleFunctions w degree p sample twist := Or.inl rfl

theorem twistedNativeSampleFunctions_balanced {I : Type*} (twist : I → X → ℂ) :
    Balanced ℂ (twistedNativeSampleFunctions w degree p sample twist) := by
  rintro c hc _ ⟨f, hf, rfl⟩
  rcases hf with rfl | ⟨i, g, ⟨G⟩, rfl⟩
  · exact Or.inl (smul_zero c)
  · refine Or.inr ⟨i, c • g, ⟨G.smul c hc⟩, ?_⟩
    funext x
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

theorem twistedNativeSampleFunctions_norm {I : Type*} (twist : I → X → ℂ)
    (htwist : ∀ i x, ‖twist i x‖ ≤ 1)
    (hf : f ∈ twistedNativeSampleFunctions w degree p sample twist) (x : X) : ‖f x‖ ≤ 1 := by
  rcases hf with rfl | ⟨i, g, ⟨G⟩, rfl⟩
  · simp
  · rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (htwist i x)).trans (G.norm_le x)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

attribute [local instance] NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

theorem nativeCorrelation_restrict_model {A σ : Type*}
    (S : Finset A) (hS : S.Nonempty)
    (w : σ → ℕ) (degree : ℕ) (p : ℝ) (sample : A → σ → ℤ)
    (f twist : A → ℂ)
    (V : NativeSampleCorrelation w degree p S sample
      (fun x => f x * twist x))
    (hV : V.test.normBound ≤ 1) :
    ∃ G : S → ℂ, Nonempty (NativeSampleModel w degree p (fun x => sample x.val) G) ∧
      Real.exp (-p) ≤ ‖(FiniteProbabilityWeights.uniformFinset S hS).correlation (fun x => f x.val)
        (fun x => star (twist x.val) * G x)‖ := by
  let G : S → ℂ := fun x => V.test.eval (sample x.val)
  refine ⟨G, ⟨?_⟩, ?_⟩
  · exact {
      L := V.L
      dim := V.dim
      model := V.model
      test := V.test
      norm := hV
      complexity := V.complexity
      eval := fun _ => rfl }
  have hc := V.correlation
  rw [← FiniteProbabilityWeights.uniformFinset_complexMean S hS
    (fun x => (f x * twist x) * star (V.test.eval (sample x)))] at hc
  simpa only [G, FiniteProbabilityWeights.correlation, FiniteProbabilityWeights.complexMean,
    star_mul, star_star, mul_assoc, mul_left_comm, mul_comm] using hc

theorem nativeCorrelation_finite_site_model {A σ : Type*}
    (S : Finset A) (hS : S.Nonempty) [Nonempty S]
    (w : σ → ℕ) (degree : ℕ) (p : ℝ) (sample : A → σ → ℤ)
    (g : S → ℂ) (twist : A → ℂ)
    (V : NativeSampleCorrelation w degree p S sample
      (fun x => finiteSiteExtension Subtype.val g x * twist x))
    (hV : V.test.normBound ≤ 1) :
    ∃ G : S → ℂ, Nonempty (NativeSampleModel w degree p (fun x => sample x.val) G) ∧
      Real.exp (-p) ≤ ‖(FiniteProbabilityWeights.uniformFinset S hS).correlation g
        (fun x => star (twist x.val) * G x)‖ := by
  obtain ⟨G, hG, hc⟩ := nativeCorrelation_restrict_model S hS w degree p sample
    (finiteSiteExtension Subtype.val g) twist V hV
  refine ⟨G, hG, ?_⟩
  simpa only [finiteSiteExtension_apply Subtype.val Subtype.val_injective] using hc

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct

theorem commonStridePoint_index_of_mem {I : Type*} [Fintype I] [DecidableEq I]
    (c : I → ℤ) (m : ℕ) (len : I → ℕ) {y : I → ℤ}
    (hy : y ∈ commonStrideBox c m len) :
    commonStridePoint c m (commonStrideIndex c m y) = y := by
  rw [commonStrideBox_eq_image] at hy
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
  change commonStridePoint c m (commonStrideIndex c m (commonStridePoint c m x)) =
    commonStridePoint c m x
  by_cases hm : m = 0
  · subst m
    funext i
    change c i + (0 : ℤ) * _ = c i + (0 : ℤ) * x i
    simp only [zero_mul, add_zero]
  · rw [commonStrideIndex_point c (Nat.pos_of_ne_zero hm)]

namespace RationalFilteredNilmanifold.Niltest

variable {I L : Type*} [Fintype I] [DecidableEq I] [LieRing L] [LieAlgebra ℚ L]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] {degree dim : ℕ}
  {D : RationalFilteredNilmanifold L degree dim}

noncomputable def commonStridePullback (T : D.Niltest (fun _ : I => 1))
    (c : I → ℤ) (m : ℕ) : D.Niltest (fun _ : I => 1) :=
  T.affinePullback (residueStepMatrix (fun _ : I => m)) c

@[simp] theorem commonStridePullback_observable (T : D.Niltest (fun _ : I => 1))
    (c : I → ℤ) (m : ℕ) :
    (T.commonStridePullback c m).observable = T.observable := rfl

@[simp] theorem commonStridePullback_normBound (T : D.Niltest (fun _ : I => 1))
    (c : I → ℤ) (m : ℕ) :
    (T.commonStridePullback c m).normBound = T.normBound := rfl

@[simp] theorem commonStridePullback_lipBound (T : D.Niltest (fun _ : I => 1))
    (c : I → ℤ) (m : ℕ) :
    (T.commonStridePullback c m).lipBound = T.lipBound := rfl

@[simp] theorem commonStridePullback_complexityLE (T : D.Niltest (fun _ : I => 1))
    (c : I → ℤ) (m : ℕ) (p : ℝ) :
    (T.commonStridePullback c m).ComplexityLE p ↔ T.ComplexityLE p := Iff.rfl

theorem commonStridePullback_eval (T : D.Niltest (fun _ : I => 1))
    (c : I → ℤ) (m : ℕ) (x : I → ℤ) :
    (T.commonStridePullback c m).eval x = T.eval (commonStridePoint c m x) := by
  rw [commonStridePullback, eval_affinePullback, integerAffineMap_residueStepMatrix]
  rfl

theorem commonStridePullback_eval_index_of_modEq (T : D.Niltest (fun _ : I => 1))
    (c : I → ℤ) (m : ℕ) (y : I → ℤ)
    (hy : ∀ i, y i ≡ c i [ZMOD (m : ℤ)]) :
    (T.commonStridePullback c m).eval (commonStrideIndex c m y) = T.eval y := by
  rw [commonStridePullback_eval, commonStridePoint_index_of_modEq c m y hy]

theorem commonStridePullback_eval_index_of_mem (T : D.Niltest (fun _ : I => 1))
    (c : I → ℤ) (m : ℕ) (len : I → ℕ) (y : I → ℤ)
    (hy : y ∈ commonStrideBox c m len) :
    (T.commonStridePullback c m).eval (commonStrideIndex c m y) = T.eval y := by
  rw [commonStridePullback_eval, commonStridePoint_index_of_mem c m len hy]

end RationalFilteredNilmanifold.Niltest

namespace RationalFilteredNilmanifold.Niltest

variable {I Ω : Type*} {L : Type} [Fintype I] [DecidableEq I]
  [LieRing L] [LieAlgebra ℚ L]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] {degree dim : ℕ}
  {D : RationalFilteredNilmanifold L degree dim} {p : ℝ}

noncomputable def commonStrideSampleModelOfModEq (T : D.Niltest (fun _ : I => 1))
    (hnorm : T.normBound ≤ 1) (hcomplexity : T.ComplexityLE p)
    (c : I → ℤ) (m : ℕ) (site : Ω → I → ℤ)
    (hsite : ∀ x i, site x i ≡ c i [ZMOD (m : ℤ)]) :
    NativeSampleModel (fun _ : I => 1) degree p
      (fun x => commonStrideIndex c m (site x)) (fun x => T.eval (site x)) where
  L := L
  dim := dim
  model := D
  test := T.commonStridePullback c m
  norm := hnorm
  complexity := hcomplexity
  eval x := (T.commonStridePullback_eval_index_of_modEq c m (site x) (hsite x)).symm

noncomputable def commonStrideSampleModel (T : D.Niltest (fun _ : I => 1))
    (hnorm : T.normBound ≤ 1) (hcomplexity : T.ComplexityLE p)
    (c : I → ℤ) (m : ℕ) (len : I → ℕ) :
    NativeSampleModel (fun _ : I => 1) degree p
      (fun y : commonStrideBox c m len => commonStrideIndex c m y.val)
      (fun y => T.eval y.val) where
  L := L
  dim := dim
  model := D
  test := T.commonStridePullback c m
  norm := hnorm
  complexity := hcomplexity
  eval y := (T.commonStridePullback_eval_index_of_mem c m len y.val y.property).symm

noncomputable def residueSliceSampleModel (T : D.Niltest (fun _ : I => 1))
    (hnorm : T.normBound ≤ 1) (hcomplexity : T.ComplexityLE p)
    {N : I → ℕ} {m : ℕ} (slice : ResidueBoxSlice N m) :
    NativeSampleModel (fun _ : I => 1) degree p
      (fun y : slice.integerPoints =>
        commonStrideIndex (fun i => (slice.start i : ℤ)) m y.val)
      (fun y => T.eval y.val) where
  L := L
  dim := dim
  model := D
  test := T.commonStridePullback (fun i => (slice.start i : ℤ)) m
  norm := hnorm
  complexity := hcomplexity
  eval y := by
    apply (T.commonStridePullback_eval_index_of_mem
      (fun i => (slice.start i : ℤ)) m slice.length y.val _).symm
    rw [← slice.integerPoints_eq_commonStrideBox]
    exact y.property

end RationalFilteredNilmanifold.Niltest

end Erdos3

end

section

namespace Erdos3.NativeSampleModel

open CircleFourier
open scoped TensorProduct BigOperators

attribute [local instance] NativeSampleModel.lie NativeSampleModel.algebra
  NativeSampleModel.topology NativeSampleModel.topologicalAdd
  NativeSampleModel.continuousSMul NativeSampleModel.hausdorff

variable {σ X : Type*} {w : σ → ℕ} {degree : ℕ} {p : ℝ}
  {sample : X → σ → ℤ} {f : X → ℂ}

structure VerticalExpansion (native : NativeSampleModel w degree p sample f)
    (q rho : ℝ) where
  I : Type
  [finite : Fintype I]
  frequency : I → native.L →ₗ[ℚ] ℚ
  component : I → native.model.Niltest w
  card_le : (Fintype.card I : ℝ) ≤ Real.exp (verticalDecompositionBudget q)
  height_le : ∀ i j, rationalLogHeight (frequency i (native.model.basis j)) ≤
    verticalDecompositionBudget q
  orbit_eq : ∀ i, (component i).orbit = native.test.orbit
  norm_eq : ∀ i, (component i).normBound = native.test.normBound
  lip_eq : ∀ i, (component i).lipBound = native.test.lipBound
  vertical : ∀ i (z : native.model.RealGroup),
    z ∈ native.model.filtration.realification.subgroup degree → ∀ x,
      (component i).observable (z • x) =
        character ((realifyFunctional (frequency i) z.coord : ℝ) : CircleFourier.Circle) *
          (component i).observable x
  integral : ∀ i, (∃ x, (component i).observable x ≠ 0) →
    ∀ z : native.model.RealGroup,
      z ∈ native.model.filtration.realification.subgroup degree →
      z ∈ native.model.realLattice → ∃ n : ℤ, realifyFunctional (frequency i) z.coord = n
  preserves_character : ∀ (z : native.model.RealGroup) (c : ℂ),
    (∀ x, native.test.observable (z • x) = c * native.test.observable x) →
      ∀ i x, (component i).observable (z • x) = c * (component i).observable x
  observable_error : ∀ x,
    ‖(∑ i, (component i).observable x) - native.test.observable x‖ ≤ rho

attribute [instance] VerticalExpansion.finite

theorem exists_verticalExpansion (native : NativeSampleModel w degree p sample f)
    {q rho : ℝ} (hq : 0 ≤ q) (hpq : p ≤ q) (hrho : 0 < rho)
    (hrhoq : rho⁻¹ ≤ Real.exp q) : Nonempty (native.VerticalExpansion q rho) := by
  obtain ⟨I, inst, frequency, component, hcard, hheight, hcert,
      hvert, hint, hpres, herr, _⟩ :=
    native.test.exists_vertical_decomposition_preserving_bounds_and_characters hq
      (native.complexity.mono hpq) hrho hrhoq
  exact ⟨{
    I := I
    finite := inst
    frequency := frequency
    component := component
    card_le := hcard
    height_le := hheight
    orbit_eq := fun i => (hcert i).2.1
    norm_eq := fun i => (hcert i).2.2.1
    lip_eq := fun i => (hcert i).2.2.2
    vertical := hvert
    integral := hint
    preserves_character := hpres
    observable_error := herr }⟩

theorem exists_verticalExpansion_exp_error (native : NativeSampleModel w degree p sample f)
    {r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) :
    Nonempty (native.VerticalExpansion (p + r) (Real.exp (-r))) := by
  apply native.exists_verticalExpansion (add_nonneg hp hr) (le_add_of_nonneg_right hr)
    (Real.exp_pos _)
  rw [Real.exp_neg, inv_inv]
  exact Real.exp_le_exp.mpr (le_add_of_nonneg_left hp)

namespace VerticalExpansion

variable {native : NativeSampleModel w degree p sample f} {q rho : ℝ}
  (E : native.VerticalExpansion q rho)

theorem complexity (i : E.I) : (E.component i).ComplexityLE p := by
  refine ⟨native.complexity.1, ?_⟩
  rw [E.norm_eq, E.lip_eq]
  exact native.complexity.2

theorem normBound_le (i : E.I) : (E.component i).normBound ≤ 1 := by
  rw [E.norm_eq]
  exact native.norm

theorem eval_error (x : σ → ℤ) :
    ‖(∑ i, (E.component i).eval x) - native.test.eval x‖ ≤ rho := by
  simpa only [RationalFilteredNilmanifold.Niltest.eval, E.orbit_eq] using
    E.observable_error (QuotientGroup.mk
      (native.model.filtration.realification.polynomialOrbitEval w x native.test.orbit))

theorem evalReal_error (x : σ → ℝ) :
    ‖(∑ i, (E.component i).evalReal x) - native.test.evalReal x‖ ≤ rho := by
  simpa only [RationalFilteredNilmanifold.Niltest.evalReal, E.orbit_eq] using
    E.observable_error (QuotientGroup.mk
      (native.model.filtration.realification.polynomialOrbitRealEval w x native.test.orbit))

theorem sample_error (x : X) :
    ‖(∑ i, (E.component i).eval (sample x)) - f x‖ ≤ rho := by
  rw [native.eval]
  exact E.eval_error (sample x)

theorem norm_eval_le (i : E.I) (x : σ → ℤ) : ‖(E.component i).eval x‖ ≤ 1 :=
  ((E.component i).norm_eval_le x).trans (E.normBound_le i)

theorem norm_evalReal_le (i : E.I) (x : σ → ℝ) : ‖(E.component i).evalReal x‖ ≤ 1 :=
  ((E.component i).norm_evalReal_le x).trans (E.normBound_le i)

noncomputable def sampleModel (i : E.I) :
    NativeSampleModel w degree p sample (fun x => (E.component i).eval (sample x)) where
  L := native.L
  dim := native.dim
  model := native.model
  test := E.component i
  norm := E.normBound_le i
  complexity := E.complexity i
  eval _ := rfl

theorem coefficient_mass :
    (∑ _i : E.I, ‖(1 : ℂ)‖) ≤ Real.exp (verticalDecompositionBudget q) := by
  simpa using E.card_le

end VerticalExpansion
end Erdos3.NativeSampleModel

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_sampled_native_model {Ω T X σ I : Type*}
    [Fintype Ω] [Fintype T] [Nonempty T] [Fintype X]
    {J : Ω → Type*} [∀ z, Nonempty (J z)]
    (μ : FiniteProbabilityWeights Ω) (F : Ω → T → X)
    (slices : ∀ z, J z → Finset T) (tests : ∀ z, J z → T → ℂ)
    (r : FiniteProbabilityWeights X) (hr : ∀ x, 0 < r.weight x)
    (w : σ → ℕ) (degree : ℕ) (complexity : ℝ) (sample : X → σ → ℤ)
    (twist : I → X → ℂ) (htwist : ∀ i x, ‖twist i x‖ ≤ 1)
    {K C B beta tau ε : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hB : 0 < B) (hbeta : 0 < beta) (htau : 0 < tau)
    (hsize : ∀ z j, (Fintype.card T : ℝ) / (slices z j).card ≤ K)
    (htests : ∀ z j t, ‖tests z j t‖ ≤ 1)
    (hdetect : ∀ g : X → ℂ, (∀ x, ‖g x‖ ≤ 1) →
      (tau / B ^ 2) / max 1 (K * (2 * C) / tau) ≤ sampledSliceSeminorm μ F slices tests g →
      ∃ (i : I) (G : X → ℂ), Nonempty (NativeSampleModel w degree complexity sample G) ∧
        beta ≤ ‖r.correlation g (fun x => star (twist i x) * G x)‖)
    (hexcess : r.excessMass (μ.siteLaw F) C ≤ ε)
    (b : X → ℂ) (hb : ∀ x, ‖b x‖ ≤ B) :
    ∃ (n : ℕ) (_ : 0 < n) (Q : Fin n → (X → ℂ)) (c : Fin n → ℝ) (e : X → ℂ),
      (∀ i, Q i ∈ twistedNativeSampleFunctions w degree complexity sample twist) ∧
      b = (∑ i, c i • Q i) + e ∧
      (∑ i, |c i|) ≤ 2 / beta ∧
      sampledSliceSeminorm μ F slices tests e ≤ 2 * tau + 2 * K * (B + 2 / beta) * ε ∧
      (n : ℝ) ≤ 1 + 4 * (K * (2 * C)) ^ 2 / (beta ^ 2 * tau ^ 2) := by
  let atoms := twistedNativeSampleFunctions w degree complexity sample twist
  let cap := max 1 (K * (2 * C) / tau)
  have hcap : 1 ≤ cap := le_max_left _ _
  have hdetector (g : X → ℂ) (hg : ∀ x, ‖g x‖ ≤ K * (2 * C) / tau)
      (hlarge : tau / B ^ 2 ≤ sampledSliceSeminorm μ F slices tests g) :
      ∃ Q ∈ atoms, beta ≤ ‖r.correlation g Q‖ := by
    have hunit (v : X → ℂ) (hv : ∀ x, ‖v x‖ ≤ 1)
        (hX : (tau / B ^ 2) / cap ≤ sampledSliceSeminorm μ F slices tests v) :
        ∃ Q ∈ atoms, beta ≤ ‖r.correlation v Q‖ := by
      obtain ⟨i, G, hG, hcorr⟩ := hdetect v hv hX
      exact ⟨_, Or.inr ⟨i, G, hG, rfl⟩, hcorr⟩
    obtain ⟨Q, hQ, hc⟩ := detector_of_unit_detector r
      (sampledSliceSeminorm μ F slices tests) atoms (lt_of_lt_of_le zero_lt_one hcap)
      hunit g (fun x => (hg x).trans (le_max_right _ _)) hlarge
    have hscale : beta ≤ cap * beta := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hcap hbeta.le
    exact ⟨Q, hQ, hscale.trans hc⟩
  exact exists_sampled_slice_model μ F slices tests r hr
    (twistedNativeSampleFunctions_balanced twist) ⟨0, twistedNativeSampleFunctions_zero twist⟩
    (fun Q hQ x => twistedNativeSampleFunctions_norm twist htwist hQ x)
    hK hC hB hbeta htau hsize htests hdetector hexcess b hb

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SourceUnitCover
noncomputable section
namespace OAI

section

namespace Erdos3.RationalTorus

open scoped BigOperators

variable {σ : Type*} [Fintype σ]

def trivialMultidegreeFiltration (s : ℕ) (bound : σ → ℕ) :
    MultidegreeLieFiltration σ (Algebra 0) s bound where
  ordinary := trivialFiltration s
  layer _ := ⊤
  antitone _ _ _ := le_rfl
  zero_eq_top := rfl
  lie_mem _ _ := Submodule.mem_top
  terminal _ _ := by
    ext x
    rw [Subsingleton.elim x 0]
    simp only [Submodule.zero_mem]
  degree_eq _ := by
    ext x
    rw [Subsingleton.elim x 0]
    simp only [Submodule.zero_mem]

noncomputable def trivialMultidegreeStructure (s : ℕ) (bound : σ → ℕ) :
    (trivialNilmanifold s).MultidegreeStructure bound := by
  letI := (basis 0).finiteDimensional_of_finite
  exact {
    filtration := trivialMultidegreeFiltration s bound
    ordinary := rfl
    basis := fun _ => Module.finBasis ℚ _
  }

theorem trivialMultidegreeStructure_complexity (s : ℕ) (bound : σ → ℕ) {p : ℝ}
    (hp : 0 ≤ p) : (trivialMultidegreeStructure s bound).ComplexityLE p := by
  refine ⟨trivialNilmanifold_geometry s hp, ?_⟩
  intro a j k
  exact Fin.elim0 k

end Erdos3.RationalTorus

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct BigOperators NNReal

variable {L I : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype I] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

structure UnitVerticalObservable (D : RationalFilteredNilmanifold L s d)
    (T : Subgroup D.RealGroup) (I : Type*) [Fintype I] (p : ℝ) where
  observable : I → D.Space → ℂ
  unit : ∀ x, ∑ i, ‖observable i x‖ ^ 2 = 1
  norm : ∀ i x, ‖observable i x‖ ≤ 1
  lipBound : ℝ≥0
  lip_bound : (lipBound : ℝ) ≤ Real.exp p
  lipschitz : letI := D.metricSpace; ∀ i, LipschitzWith lipBound (observable i)
  frequency : L →ₗ[ℚ] ℚ
  height : ∀ i, rationalLogHeight (frequency (D.basis i)) ≤ p
  vertical : ∀ i z, z ∈ T → ∀ x, observable i (z • x) =
    CircleFourier.character ((realifyFunctional frequency z.coord : ℝ) : CircleFourier.Circle) *
      observable i x
  integral : ∀ z : D.RealGroup, z ∈ T → z ∈ D.realLattice →
    ∃ n : ℤ, realifyFunctional frequency z.coord = n

namespace UnitVerticalObservable

variable {D : RationalFilteredNilmanifold L s d} {T : Subgroup D.RealGroup} {p q : ℝ}

noncomputable def mono (V : D.UnitVerticalObservable T I p) (hpq : p ≤ q) :
    D.UnitVerticalObservable T I q :=
  { V with
    lip_bound := V.lip_bound.trans (Real.exp_le_exp.mpr hpq)
    height := fun i => (V.height i).trans hpq }

noncomputable def constOne (D : RationalFilteredNilmanifold L s d) (T : Subgroup D.RealGroup)
    (hp : 0 ≤ p) : D.UnitVerticalObservable T (Fin 1) p where
  observable _ _ := 1
  unit _ := by simp
  norm _ _ := by simp
  lipBound := 0
  lip_bound := (Real.exp_pos p).le
  lipschitz := by
    let := D.metricSpace
    exact fun _ => LipschitzWith.const 1
  frequency := 0
  height _ := by simpa [rationalLogHeight] using hp
  vertical _ _ _ _ := by simp only [realifyFunctional_zero, AddCircle.coe_zero,
    CircleFourier.character_zero, one_mul]
  integral _ _ _ := ⟨0, by simp only [realifyFunctional_zero, Int.cast_zero]⟩

end UnitVerticalObservable

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3

open scoped TensorProduct BigOperators NNReal

theorem frozen_quotient_map_smul {G : Type*} [Group G]
    (Γ Λ : Subgroup G) (a r : G) (f : G ⧸ Γ → G ⧸ Λ)
    (hf : ∀ x : G, f (QuotientGroup.mk x) = QuotientGroup.mk (a * x * r))
    (z : G) (hz : Commute z a) (x : G ⧸ Γ) : f (z • x) = z • f x := by
  induction x using Quotient.inductionOn with
  | h x =>
    change f (QuotientGroup.mk (z * x)) = z • f (QuotientGroup.mk x)
    rw [hf, hf]
    change (QuotientGroup.mk (a * (z * x) * r) : G ⧸ Λ) = QuotientGroup.mk (z * (a * x * r))
    congr 1
    calc
      _ = (a * z) * x * r := by group
      _ = (z * a) * x * r := by rw [hz.eq]
      _ = _ := by group

namespace RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d r : ℕ}
  {D : RationalFilteredNilmanifold L s d}

namespace DegreeRankStructure

noncomputable def withLattice (R : D.DegreeRankStructure r)
    (Λ : Subgroup D.filtration.Group) (N : ℕ) (hN : 0 < N)
    (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates D.basis Λ)
    (hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid N) :
    (D.withLattice Λ N hN hin hout).DegreeRankStructure r where
  filtration := R.filtration
  associated := R.associated
  basis := R.basis

theorem withLattice_complexity (R : D.DegreeRankStructure r)
    (Λ : Subgroup D.filtration.Group) (N : ℕ) (hN : 0 < N)
    (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates D.basis Λ)
    (hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid N)
    {p P : ℝ} (hR : R.ComplexityLE p) (hpP : p ≤ P)
    (hQ : (D.withLattice Λ N hN hin hout).GeometryComplexityLE P) :
    (R.withLattice Λ N hN hin hout).ComplexityLE P :=
  ⟨hQ, fun i j a k => (hR.2 i j a k).trans hpP⟩

theorem top_realSubgroup_commute (R : D.DegreeRankStructure r)
    {z : D.RealGroup} (hz : z ∈ R.realSubgroup s r) (x : D.RealGroup) : Commute z x := by
  apply commute_of_lie_eq_zero
  exact D.filtration.realification.top_layer_central (R.realSubgroup_le_degree s r hz) x.coord

end DegreeRankStructure

variable {I : Type*} [Fintype I]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

namespace UnitVerticalObservable

noncomputable def frozenCover (R : D.DegreeRankStructure r) {p P : ℝ}
    (V : D.UnitVerticalObservable (R.realSubgroup s r) I p)
    (Λ : Subgroup D.filtration.Group) (hΛ : Λ ≤ D.lattice)
    (N : ℕ) (hN : 0 < N)
    (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates D.basis Λ)
    (hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid N)
    (a u : D.RealGroup) (f : (D.withLattice Λ N hN hin hout).Space → D.Space)
    (hf : ∀ x : D.RealGroup, f (QuotientGroup.mk x) = QuotientGroup.mk (a * x * u))
    (K : ℝ≥0)
    (hLip : letI := (D.withLattice Λ N hN hin hout).metricSpace;
      letI := D.metricSpace; LipschitzWith K f)
    (hpP : p ≤ P) (hK : (V.lipBound * K : ℝ≥0) ≤ Real.exp P) :
    (D.withLattice Λ N hN hin hout).UnitVerticalObservable
      ((R.withLattice Λ N hN hin hout).realSubgroup s r) I P where
  observable i x := V.observable i (f x)
  unit x := V.unit (f x)
  norm i x := V.norm i (f x)
  lipBound := V.lipBound * K
  lip_bound := hK
  lipschitz := by
    let := (D.withLattice Λ N hN hin hout).metricSpace
    let := D.metricSpace
    exact fun i => (V.lipschitz i).comp hLip
  frequency := V.frequency
  height i := (V.height i).trans hpP
  vertical i z hz x := by
    rw [frozen_quotient_map_smul _ _ a u f hf z (R.top_realSubgroup_commute hz a)]
    exact V.vertical i z hz (f x)
  integral z hz hlat := by
    have hsub : (D.withLattice Λ N hN hin hout).realLattice ≤ D.realLattice := Subgroup.map_mono hΛ
    exact V.integral z hz (hsub hlat)

end UnitVerticalObservable
end RationalFilteredNilmanifold
end Erdos3

end

section

namespace Erdos3

open CircleFourier
open scoped BigOperators NNReal TensorProduct

noncomputable def invariantVerticalBudget (m : ℕ) (p : ℝ) : ℝ :=
  symmetricUnitBudget m (2 * p) + p + m + 1

namespace RationalFilteredNilmanifold.UnitVerticalObservable

variable {Γ I L : Type*} [Group Γ] [Fintype Γ] [Fintype I]
  [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {T : Subgroup D.RealGroup} {p : ℝ}
  [MulAction Γ D.Space]

theorem exists_invariant (V : D.UnitVerticalObservable T I p) (hp : 0 ≤ p)
    (hI : (Fintype.card I : ℝ) ≤ Real.exp p) (A : ℝ≥0) (hA : (A : ℝ) ≤ Real.exp p)
    (hact : letI := D.metricSpace; ∀ a : Γ, LipschitzWith A (fun x : D.Space => a • x))
    (hcomm : ∀ (a : Γ) (z : D.RealGroup), z ∈ T → ∀ x : D.Space,
      a • (z • x) = z • (a • x)) :
    ∃ W : D.UnitVerticalObservable T (SymmetricEvaluationIndex (Fintype.card Γ) I)
        (invariantVerticalBudget (Fintype.card Γ) p),
      W.frequency = Fintype.card Γ • V.frequency ∧
      (∀ (a : Γ) k x, W.observable k (a • x) = W.observable k x) ∧
      (Fintype.card (SymmetricEvaluationIndex (Fintype.card Γ) I) : ℝ) ≤
        Real.exp (invariantVerticalBudget (Fintype.card Γ) p) := by
  let := D.metricSpace
  let m := Fintype.card Γ
  have hp2 : 0 ≤ 2 * p := by positivity
  have hbudget : 0 ≤ symmetricUnitBudget m (2 * p) := by
    unfold symmetricUnitBudget
    positivity
  have hbase : symmetricUnitBudget m (2 * p) ≤ invariantVerticalBudget m p := by
    unfold invariantVerticalBudget
    have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hfreq : p + m + 1 ≤ invariantVerticalBudget m p := by
    unfold invariantVerticalBudget
    linarith
  have hIA : (Fintype.card I : ℝ) ≤ Real.exp (2 * p) :=
    hI.trans (Real.exp_le_exp.mpr (by linarith))
  have hKA : ((V.lipBound * A : ℝ≥0) : ℝ) ≤ Real.exp (2 * p) := by
    simpa only [NNReal.coe_mul, ← Real.exp_add, two_mul] using
      mul_le_mul V.lip_bound hA A.coe_nonneg (Real.exp_pos _).le
  obtain ⟨hcard, hLip⟩ := symmetricUnitBudget_bounds m (Fintype.card I) (V.lipBound * A) hp2 hIA hKA
  obtain ⟨g, hgunit, hgnorm, hglip, hginv, hgphase⟩ :=
    exists_invariant_unit_family (Γ := Γ) V.observable V.lipschitz V.unit hact
  refine ⟨{
    observable := g
    unit := hgunit
    norm := hgnorm
    lipBound := symmetricUnitFamilyLip m (Fintype.card I) (V.lipBound * A)
    lip_bound := hLip.trans (Real.exp_le_exp.mpr hbase)
    lipschitz := hglip
    frequency := m • V.frequency
    height := ?_
    vertical := ?_
    integral := ?_
  }, rfl, hginv, ?_⟩
  · intro i
    exact (show rationalLogHeight ((m • V.frequency) (D.basis i)) ≤ p + m + 1 by
      simpa only [LinearMap.smul_apply, nsmul_eq_mul] using
        rationalLogHeight_nat_mul m (V.height i)).trans hfreq
  · intro k z hz x
    have h := hgphase (z • x) x
      (character ((realifyFunctional V.frequency z.coord : ℝ) : CircleFourier.Circle))
      (norm_character _) (fun a j => by rw [hcomm a z hz, V.vertical j z hz]) k
    simpa only [realifyFunctional_nsmul, AddCircle.coe_nsmul, character_nsmul] using h
  · intro z hz hL
    obtain ⟨n, hn⟩ := V.integral z hz hL
    refine ⟨(m : ℤ) * n, ?_⟩
    rw [realifyFunctional_nsmul, hn]
    simp only [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  · rw [symmetricEvaluationIndex_card]
    exact hcard.trans (Real.exp_le_exp.mpr hbase)

end RationalFilteredNilmanifold.UnitVerticalObservable

theorem exists_invariantVertical_cost (m : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → invariantVerticalBudget m p ≤ (p + C) ^ C := by
  let X : Polynomial ℕ := Polynomial.X
  let P := Polynomial.C (2 * m + 2) * (2 * X + 1) + Polynomial.C (symmetricUnitConstant m) +
    X + Polynomial.C m + 1
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro p hp
  simpa [X, P, invariantVerticalBudget, symmetricUnitBudget] using hbound p hp

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

structure NativeMultidegreeNilcharacter {σ : Type*} [Fintype σ] (bound : σ → ℕ) (p : ℝ) where
  L : Type
  [lie : LieRing L]
  [algebra : LieAlgebra ℚ L]
  dim : ℕ
  [topology : TopologicalSpace (ℝ ⊗[ℚ] L)]
  [topologicalAdd : IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [continuousSMul : ContinuousSMul ℝ (ℝ ⊗[ℚ] L)]
  [hausdorff : T2Space (ℝ ⊗[ℚ] L)]
  model : RationalFilteredNilmanifold L (∑ i, bound i) dim
  multi : model.MultidegreeStructure bound
  complexity : multi.ComplexityLE p
  orbit : multi.filtration.realification.PolynomialOrbit
  outputDim : ℕ
  output_pos : 0 < outputDim
  output_bound : (outputDim : ℝ) ≤ Real.exp p
  vertical : model.UnitVerticalObservable (multi.realSubgroup bound) (Fin outputDim) p

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff

namespace NativeMultidegreeNilcharacter

variable {σ : Type*} [Fintype σ] {bound : σ → ℕ} {p q : ℝ}
  (W : NativeMultidegreeNilcharacter bound p)

noncomputable def eval (i : Fin W.outputDim) (x : σ → ℤ) : ℂ :=
  W.vertical.observable i (QuotientGroup.mk
    (W.multi.filtration.realification.polynomialOrbitEval x W.orbit))

noncomputable def evalCyclic (N : ℕ) [NeZero N] (i : Fin W.outputDim) (x : σ → ZMod N) : ℂ :=
  W.eval i (fun j => ((x j).val : ℤ))

theorem unit_eval (x : σ → ℤ) : ∑ i, ‖W.eval i x‖ ^ 2 = 1 := W.vertical.unit _

theorem norm_eval (i : Fin W.outputDim) (x : σ → ℤ) : ‖W.eval i x‖ ≤ 1 := W.vertical.norm i _

noncomputable def mono (hpq : p ≤ q) : NativeMultidegreeNilcharacter bound q :=
  { W with
    complexity := W.complexity.mono W.multi hpq
    output_bound := W.output_bound.trans (Real.exp_le_exp.mpr hpq)
    vertical := W.vertical.mono hpq }

theorem mono_eval (hpq : p ≤ q) (i : Fin W.outputDim) (x : σ → ℤ) :
    (W.mono hpq).eval i x = W.eval i x := rfl

noncomputable def constOne (bound : σ → ℕ) (hp : 0 ≤ p) :
    NativeMultidegreeNilcharacter bound p where
  L := RationalTorus.Algebra 0
  dim := 0
  model := RationalTorus.trivialNilmanifold (∑ i, bound i)
  multi := RationalTorus.trivialMultidegreeStructure (∑ i, bound i) bound
  complexity := RationalTorus.trivialMultidegreeStructure_complexity _ _ hp
  orbit := 1
  outputDim := 1
  output_pos := by omega
  output_bound := by simpa only [Nat.cast_one] using Real.one_le_exp hp
  vertical := RationalFilteredNilmanifold.UnitVerticalObservable.constOne _ _ hp

@[simp] theorem constOne_eval (bound : σ → ℕ) (hp : 0 ≤ p) (i : Fin 1) (x : σ → ℤ) :
    (constOne bound hp).eval i x = 1 := rfl

@[simp] theorem constOne_evalCyclic (bound : σ → ℕ) (hp : 0 ≤ p) (N : ℕ) [NeZero N]
    (i : Fin 1) (x : σ → ZMod N) : (constOne bound hp).evalCyclic N i x = 1 := rfl

end NativeMultidegreeNilcharacter

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold.UnitVerticalObservable

open NilpotentLieBCHGroup
open scoped TensorProduct NNReal

variable {L M I : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [Fintype I] {s t d e : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
  {D : RationalFilteredNilmanifold L s d} {E : RationalFilteredNilmanifold M t e}
  {T : Subgroup E.RealGroup} {p q : ℝ} (V : E.UnitVerticalObservable T I p)
  (φ : L →ₗ⁅ℚ⁆ M)
  (hφ : D.lattice ≤ E.lattice.comap (mapOfSteps
    (hL := D.filtration.lowerCentralSeries_eq_bot) (hM := E.filtration.lowerCentralSeries_eq_bot) φ))
  (S : Subgroup D.RealGroup)
  (hS : S ≤ T.comap (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
    (hM := E.filtration.lowerCentralSeries_eq_bot) φ))
  (K : ℝ≥0)
  (hLip : letI := D.metricSpace; letI := E.metricSpace;
    LipschitzWith K (D.nativeSpaceMap E φ hφ))
  (hK : ((V.lipBound * K : ℝ≥0) : ℝ) ≤ Real.exp q)
  (hfreq : ∀ i, rationalLogHeight (V.frequency (φ (D.basis i))) ≤ q)

noncomputable def pullback : D.UnitVerticalObservable S I q where
  observable i x := V.observable i (D.nativeSpaceMap E φ hφ x)
  unit x := V.unit (D.nativeSpaceMap E φ hφ x)
  norm i x := V.norm i (D.nativeSpaceMap E φ hφ x)
  lipBound := V.lipBound * K
  lip_bound := hK
  lipschitz := by
    let := D.metricSpace
    let := E.metricSpace
    exact fun i => (V.lipschitz i).comp hLip
  frequency := V.frequency.comp φ.toLinearMap
  height := hfreq
  vertical i z hz x := by
    rw [D.nativeSpaceMap_smul E φ hφ z x, realifyFunctional_comp]
    exact V.vertical i
      (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := E.filtration.lowerCentralSeries_eq_bot) φ z) (hS hz) _
  integral z hz hlat := by
    obtain ⟨n, hn⟩ := V.integral
      (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := E.filtration.lowerCentralSeries_eq_bot) φ z)
      (hS hz) ((realificationMap_subgroup φ D.lattice E.lattice hφ) hlat)
    refine ⟨n, ?_⟩
    rw [realifyFunctional_comp]
    exact hn

theorem pullback_frequency :
    (V.pullback φ hφ S hS K hLip hK hfreq).frequency = V.frequency.comp φ.toLinearMap := rfl

theorem pullback_observable_mk (i : I) (x : D.RealGroup) :
    (V.pullback φ hφ S hS K hLip hK hfreq).observable i (QuotientGroup.mk x) =
      V.observable i (QuotientGroup.mk
        (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := E.filtration.lowerCentralSeries_eq_bot) φ x)) := rfl

end Erdos3.RationalFilteredNilmanifold.UnitVerticalObservable

end

section

namespace Erdos3.RationalFilteredNilmanifold.UnitVerticalObservable

open scoped TensorProduct

variable {L I : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype I] {s r d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} (R : D.DegreeRankStructure r) {p : ℝ}
  (V : D.UnitVerticalObservable (R.realSubgroup s r) I p)
  (Λ : Subgroup D.filtration.Group) (hΛ : Λ ≤ D.lattice)
  (m : ℕ) (hm : 0 < m)
  (hin : scaledIntegerGrid m ⊆ bchSubgroupCoordinates D.basis Λ)
  (hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid m)

noncomputable def onSublattice :
    (D.withLattice Λ m hm hin hout).UnitVerticalObservable
      ((R.withLattice Λ m hm hin hout).realSubgroup s r) I p where
  observable i := V.observable i ∘ sublatticeProjection D (D.withLattice Λ m hm hin hout) hΛ
  unit x := V.unit _
  norm i x := V.norm i _
  lipBound := V.lipBound
  lip_bound := V.lip_bound
  lipschitz := fun i => sublattice_pullback_lipschitz D (D.withLattice Λ m hm hin hout)
    hΛ rfl (V.observable i) (V.lipschitz i)
  frequency := V.frequency
  height := V.height
  vertical i z hz x := by
    induction x using Quotient.inductionOn with
    | h x => exact V.vertical i z hz (QuotientGroup.mk x)
  integral z hz hlat := V.integral z hz (Subgroup.map_mono hΛ hlat)

theorem onSublattice_frequency :
    (V.onSublattice R Λ hΛ m hm hin hout).frequency = V.frequency := rfl

theorem onSublattice_lipBound :
    (V.onSublattice R Λ hΛ m hm hin hout).lipBound = V.lipBound := rfl

theorem onSublattice_observable_mk (i : I) (x : D.RealGroup) :
    (V.onSublattice R Λ hΛ m hm hin hout).observable i (QuotientGroup.mk x) =
      V.observable i (QuotientGroup.mk x) := rfl

theorem onSublattice_orbit_eval {σ : Type*} (w : σ → ℕ)
    (g : D.filtration.realification.PolynomialOrbit w) (i : I) (x : σ → ℤ) :
    (V.onSublattice R Λ hΛ m hm hin hout).observable i (QuotientGroup.mk
      ((D.withLattice Λ m hm hin hout).filtration.realification.polynomialOrbitEval w x g)) =
      V.observable i (QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval w x g)) := rfl

end Erdos3.RationalFilteredNilmanifold.UnitVerticalObservable

end

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct

theorem exists_native_source_unit_cover :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M I : Type*} [LieRing L] [LieAlgebra ℚ L]
      [LieRing M] [LieAlgebra ℚ M] [Fintype I]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] {s t d e r : ℕ}
      (D : RationalFilteredNilmanifold L s d) (R : D.DegreeRankStructure r)
      (E : RationalFilteredNilmanifold M t e) (φ : L →ₗ⁅ℚ⁆ M) {p : ℝ},
      0 ≤ p → R.ComplexityLE p → E.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (E.basis.repr (φ (D.basis j)) i) ≤ p) →
      ∃ Λ : Subgroup D.filtration.Group,
        Λ ≤ D.lattice ∧ (Λ.subgroupOf D.lattice).Characteristic ∧
        (Λ.subgroupOf D.lattice).Normal ∧ (Λ.subgroupOf D.lattice).FiniteIndex ∧
        (Λ.relIndex D.lattice : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ (N : ℕ) (hN : 0 < N)
          (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates D.basis Λ)
          (hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid N),
          (R.withLattice Λ N hN hin hout).ComplexityLE ((p + C) ^ C) ∧
          Λ ≤ E.lattice.comap (mapOfSteps (hL := D.filtration.lowerCentralSeries_eq_bot)
            (hM := E.filtration.lowerCentralSeries_eq_bot) φ) ∧
          ∀ V : D.UnitVerticalObservable (R.realSubgroup s r) I p,
            ∃ U : (D.withLattice Λ N hN hin hout).UnitVerticalObservable
                ((R.withLattice Λ N hN hin hout).realSubgroup s r) I ((p + C) ^ C),
              U.frequency = V.frequency ∧ U.lipBound = V.lipBound ∧
              ∀ i x, U.observable i (QuotientGroup.mk x) = V.observable i (QuotientGroup.mk x) := by
  obtain ⟨C, hC, hcover⟩ := exists_native_source_cover
  refine ⟨C, hC, ?_⟩
  intro L M I _ _ _ _ _ _ _ _ _ s t d e r D R E φ p hp hR hE hentries
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast (show 1 ≤ C by omega)
  have hpC : p ≤ (p + C) ^ C := by
    calc
      p ≤ p + C := le_add_of_nonneg_right (Nat.cast_nonneg _)
      _ = (p + C) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega : 1 ≤ C)
  obtain ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex, N, hN, hin, hout, hgeometry, hmap⟩ :=
    hcover D E φ hp hR.1 hE hentries
  refine ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex, N, hN, hin, hout,
    R.withLattice_complexity Λ N hN hin hout hR hpC hgeometry, hmap, ?_⟩
  intro V
  exact ⟨(V.onSublattice R Λ hΛ N hN hin hout).mono hpC, rfl, rfl, fun _ _ => rfl⟩

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeCrossFactorization
noncomputable section
namespace OAI

section

namespace Erdos3

variable {G : Type*} [Add G]

noncomputable def fourPointProduct (f₁ f₂ f₃ f₄ : G → ℂ) (a x : G) : ℂ :=
  star (f₁ x) * f₂ (x + a) * f₃ x * star (f₄ (x + a))

theorem fourPointProduct_mul (f₁ f₂ f₃ f₄ g₁ g₂ g₃ g₄ : G → ℂ) (a x : G) :
    fourPointProduct (fun x => f₁ x * g₁ x) (fun x => f₂ x * g₂ x)
      (fun x => f₃ x * g₃ x) (fun x => f₄ x * g₄ x) a x =
      fourPointProduct f₁ f₂ f₃ f₄ a x * fourPointProduct g₁ g₂ g₃ g₄ a x := by
  simp only [fourPointProduct, star_mul]
  ring

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

structure NativeVectorCorrelation {I : Type*} (degree N : ℕ) [NeZero N] (p : ℝ)
    (f : I → ZMod N → ℂ) where
  L : Type
  [lie : LieRing L]
  [algebra : LieAlgebra ℚ L]
  dim : ℕ
  [topology : TopologicalSpace (ℝ ⊗[ℚ] L)]
  [topologicalAdd : IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [continuousSMul : ContinuousSMul ℝ (ℝ ⊗[ℚ] L)]
  [hausdorff : T2Space (ℝ ⊗[ℚ] L)]
  model : RationalFilteredNilmanifold L degree dim
  test : model.Niltest (fun _ : Unit => 1)
  complexity : test.ComplexityLE p
  coordinate : I
  correlation : Real.exp (-p) ≤
    ‖𝔼 x, f coordinate x * star (test.evalCyclic N (fun _ => x))‖

attribute [local instance] NativeVectorCorrelation.lie NativeVectorCorrelation.algebra
  NativeVectorCorrelation.topology NativeVectorCorrelation.topologicalAdd
  NativeVectorCorrelation.continuousSMul NativeVectorCorrelation.hausdorff

namespace NativeVectorCorrelation

noncomputable def mono {I : Type*} {degree N : ℕ} [NeZero N] {p q : ℝ}
    {f : I → ZMod N → ℂ} (W : NativeVectorCorrelation degree N p f) (hpq : p ≤ q) :
    NativeVectorCorrelation degree N q f :=
  { W with
    complexity := W.complexity.mono hpq
    correlation := (Real.exp_le_exp.mpr (neg_le_neg hpq)).trans W.correlation }

theorem exists_of_mean {I : Type*} (degree N : ℕ) [NeZero N] {p : ℝ}
    (f : I → ZMod N → ℂ) (hp : 2 ≤ p) (h : ∃ i, Real.exp (-p) ≤ ‖𝔼 x, f i x‖) :
    Nonempty (NativeVectorCorrelation degree N p f) := by
  obtain ⟨i, hi⟩ := h
  refine ⟨{
    L := RationalTorus.Algebra 0
    dim := 0
    model := RationalTorus.trivialNilmanifold degree
    test := RationalFilteredNilmanifold.Niltest.const _ (fun _ : Unit => 1) 1
    complexity := RationalTorus.trivialNilmanifold_const_one_complexity degree _ hp
    coordinate := i
    correlation := ?_
  }⟩
  simpa only [RationalFilteredNilmanifold.Niltest.evalCyclic,
    RationalFilteredNilmanifold.Niltest.eval, RationalFilteredNilmanifold.Niltest.const,
    star_one, mul_one] using hi

theorem exists_reindex {I J : Type*} {degree N : ℕ} [NeZero N] {p : ℝ}
    {f : I → ZMod N → ℂ} (W : NativeVectorCorrelation degree N p f)
    (e : J → I) (he : Function.Surjective e) :
    Nonempty (NativeVectorCorrelation degree N p (fun j => f (e j))) := by
  obtain ⟨j, hj⟩ := he W.coordinate
  refine ⟨{ W with coordinate := j, correlation := ?_ }⟩
  simpa only [hj] using W.correlation

end NativeVectorCorrelation

end Erdos3

end

section

namespace Erdos3.NativeVectorCorrelation

open scoped TensorProduct BigOperators

attribute [local instance] NativeVectorCorrelation.lie NativeVectorCorrelation.algebra
  NativeVectorCorrelation.topology NativeVectorCorrelation.topologicalAdd
  NativeVectorCorrelation.continuousSMul NativeVectorCorrelation.hausdorff

theorem exists_of_mean_approx {I : Type*} {degree N : ℕ} [NeZero N] {p : ℝ}
    {f : I → ZMod N → ℂ} (W : NativeVectorCorrelation degree N p f)
    (g : I → ZMod N → ℂ)
    (herr : (𝔼 x, ‖f W.coordinate x - g W.coordinate x‖) ≤ Real.exp (-(2 * p)) / 2) :
    Nonempty (NativeVectorCorrelation degree N (p + 1) g) := by
  let b (x : ZMod N) := star (W.test.evalCyclic N (fun _ => x))
  have hb (x : ZMod N) : ‖b x‖ ≤ Real.exp p := by
    simpa only [b, norm_star, RationalFilteredNilmanifold.Niltest.evalCyclic] using W.test.eval_budget W.complexity
      (fun _ : Unit => (x.val : ℤ))
  have he := mean_error_mul_bounded (f W.coordinate) (g W.coordinate) b
    (Real.exp_pos p).le hb herr
  have hexp : Real.exp p * (Real.exp (-(2 * p)) / 2) = Real.exp (-p) / 2 := by
    rw [← mul_div_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hexp] at he
  have hdiff : ‖(𝔼 x, f W.coordinate x * b x) -
      (𝔼 x, g W.coordinate x * b x)‖ ≤ Real.exp (-p) / 2 := by
    rw [← Finset.expect_sub_distrib]
    exact (RCLike.norm_expect_le (K := ℂ)).trans he
  have hretain : Real.exp (-p) / 2 ≤ ‖𝔼 x, g W.coordinate x * b x‖ := by
    have htri := norm_le_norm_add_norm_sub
      (𝔼 x, g W.coordinate x * b x) (𝔼 x, f W.coordinate x * b x)
    rw [norm_sub_rev] at htri
    have hc : Real.exp (-p) ≤ ‖𝔼 x, f W.coordinate x * b x‖ := W.correlation
    linarith
  refine ⟨{ W with complexity := W.complexity.mono (by linarith), correlation := ?_ }⟩
  have ht : Real.exp (-(p + 1)) ≤ Real.exp (-p) / 2 := by
    simpa only [neg_add, sub_eq_add_neg] using exp_sub_one_le_half_exp (-p)
  exact ht.trans hretain

theorem exists_of_uniform_approx {I : Type*} {degree N : ℕ} [NeZero N] {p : ℝ}
    {f : I → ZMod N → ℂ} (W : NativeVectorCorrelation degree N p f)
    (g : I → ZMod N → ℂ)
    (herr : ∀ i x, ‖f i x - g i x‖ ≤ Real.exp (-(2 * p)) / 2) :
    Nonempty (NativeVectorCorrelation degree N (p + 1) g) := by
  apply W.exists_of_mean_approx g
  calc
    _ ≤ 𝔼 _x : ZMod N, Real.exp (-(2 * p)) / 2 :=
      Finset.expect_le_expect (fun x _ => herr W.coordinate x)
    _ = _ := by simp

end Erdos3.NativeVectorCorrelation

end

section

namespace Erdos3

open scoped BigOperators TensorProduct

noncomputable def nativeCrossResidual {N : ℕ} (f₀ f₁ : ZMod N → ℂ)
    (m : ZMod N → ZMod N → ℂ) (h : ZMod N) (_ : Unit) (x : ZMod N) : ℂ :=
  f₀ x * star (f₁ (x + h)) * star (m h x)

abbrev NativeCrossWitnesses (s N : ℕ) [NeZero N] (p : ℝ)
    (f₀ f₁ : ZMod N → ℂ) (m : ZMod N → ZMod N → ℂ) (H : Finset (ZMod N)) :=
  ∀ h : H, NativeVectorCorrelation s N p (nativeCrossResidual f₀ f₁ m h.val)

namespace NativeCrossWitnesses

attribute [local instance] NativeVectorCorrelation.lie NativeVectorCorrelation.algebra
  NativeVectorCorrelation.topology NativeVectorCorrelation.topologicalAdd
  NativeVectorCorrelation.continuousSMul NativeVectorCorrelation.hausdorff

variable {s N : ℕ} [NeZero N] {p q : ℝ} {f₀ f₁ : ZMod N → ℂ}
  {m : ZMod N → ZMod N → ℂ} {H : Finset (ZMod N)}
  (U : NativeCrossWitnesses s N p f₀ f₁ m H)

noncomputable def product (h : H) (x : ZMod N) : ℂ :=
  m h.val x * (U h).test.evalCyclic N (fun _ => x)

noncomputable def extension (h x : ZMod N) : ℂ :=
  if hh : h ∈ H then U.product ⟨h, hh⟩ x else 0

theorem extension_of_mem (h : ZMod N) (hh : h ∈ H) (x : ZMod N) :
    U.extension h x = U.product ⟨h, hh⟩ x := by
  simp only [extension, dite_eq_left hh]

theorem extension_of_not_mem (h : ZMod N) (hh : h ∉ H) (x : ZMod N) :
    U.extension h x = 0 := by
  simp only [extension, dite_eq_right hh]

theorem product_norm (hm : ∀ h x, ‖m h x‖ ≤ 1) (h : H) (x : ZMod N) :
    ‖U.product h x‖ ≤ Real.exp p := by
  have hT := (U h).test.eval_budget (U h).complexity (fun _ : Unit => (x.val : ℤ))
  change ‖(U h).test.evalCyclic N (fun _ => x)‖ ≤ Real.exp p at hT
  rw [product, norm_mul]
  simpa only [one_mul] using mul_le_mul (hm h.val x) hT (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)

theorem extension_norm (hm : ∀ h x, ‖m h x‖ ≤ 1) (h x : ZMod N) :
    ‖U.extension h x‖ ≤ Real.exp p := by
  by_cases hh : h ∈ H
  · rw [U.extension_of_mem h hh]
    exact U.product_norm hm ⟨h, hh⟩ x
  · rw [U.extension_of_not_mem h hh, norm_zero]
    exact Real.exp_nonneg _

theorem product_correlation (h : H) :
    Real.exp (-p) ≤
      ‖𝔼 x, (f₀ x * star (f₁ (x + h.val))) * star (U.product h x)‖ := by
  simpa only [product, nativeCrossResidual, star_mul, mul_assoc, mul_left_comm, mul_comm]
    using (U h).correlation

noncomputable def mono (hpq : p ≤ q) : NativeCrossWitnesses s N q f₀ f₁ m H :=
  fun h => (U h).mono hpq

theorem mono_extension (hpq : p ≤ q) : (U.mono hpq).extension = U.extension := rfl

end NativeCrossWitnesses

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

attribute [local instance] NativeVectorCorrelation.lie NativeVectorCorrelation.algebra
  NativeVectorCorrelation.topology NativeVectorCorrelation.topologicalAdd
  NativeVectorCorrelation.continuousSMul NativeVectorCorrelation.hausdorff

theorem exists_native_two_unit_comparison {A I J : Type*} [Fintype I] [Fintype J]
    {degree N : ℕ} [NeZero N] {p q r : ℝ}
    (f : A → ZMod N → ℂ) (v a : I → ZMod N → ℂ) (b : J → ZMod N → ℂ)
    (ha : ∀ x, ∑ i, ‖a i x‖ ^ 2 = 1) (hb : ∀ x, ∑ j, ‖b j x‖ ^ 2 = 1)
    (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hI : (Fintype.card I : ℝ) ≤ Real.exp q) (hJ : (Fintype.card J : ℝ) ≤ Real.exp r)
    (W : NativeVectorCorrelation degree N p (fun ai : A × I => fun x => f ai.1 x * star (v ai.2 x))) :
    Nonempty (NativeVectorCorrelation degree N (p + q + r)
      (fun aij : A × ((I × I) × (I × J)) => fun x =>
        f aij.1 x * star (b aij.2.2.2 x) *
          star (v aij.2.1.1 x * star (a aij.2.1.2 x)) *
          star (a aij.2.2.1 x * star (b aij.2.2.2 x)))) := by
  classical
  let F (x : ZMod N) := f W.coordinate.1 x * star (W.test.evalCyclic N (fun _ => x))
  let P (j : I) (x : ZMod N) := star (a j x)
  let ψ (j : I) (_ : Unit) (x : ZMod N) := star (v W.coordinate.2 x * star (a j x))
  have hcorr : Real.exp (-p) ≤ ‖𝔼 x ∈ (Finset.univ : Finset (ZMod N)), F x * star (v W.coordinate.2 x)‖ := by
    simpa only [F, mul_assoc, mul_left_comm, mul_comm] using W.correlation
  obtain ⟨j, _, hj⟩ := exists_unit_expansion_correlation Finset.univ F
    (fun x => star (v W.coordinate.2 x)) P (fun (_ : I) (_ : Unit) => (1 : ℂ)) ψ
    (fun x _ => by simpa only [P, norm_star] using ha x)
    (fun j x _ => by simp only [P, ψ, star_star, star_mul, Fintype.sum_unique, one_mul, mul_comm])
    (Real.exp_pos (-p)) (Real.exp_pos q) (by norm_num : (0 : ℝ) < 1) hI (fun _ => by simp) hcorr
  have hfrac : Real.exp (-p) / (Real.exp q * 1) = Real.exp (-(p + q)) := by
    rw [mul_one, ← Real.exp_sub]
    congr 1
    ring
  rw [hfrac] at hj
  let F' (x : ZMod N) := F x * ψ j () x
  let P' (k : J) (x : ZMod N) := star (b k x)
  let ψ' (k : J) (_ : Unit) (x : ZMod N) := star (a j x * star (b k x))
  have hj' : Real.exp (-(p + q)) ≤
      ‖𝔼 x ∈ (Finset.univ : Finset (ZMod N)), F' x * star (a j x)‖ := by
    simpa only [F', P, mul_assoc, mul_left_comm, mul_comm] using hj
  obtain ⟨k, _, hk⟩ := exists_unit_expansion_correlation Finset.univ F'
    (fun x => star (a j x)) P' (fun (_ : J) (_ : Unit) => (1 : ℂ)) ψ'
    (fun x _ => by simpa only [P', norm_star] using hb x)
    (fun k x _ => by simp only [P', ψ', star_star, star_mul, Fintype.sum_unique, one_mul, mul_comm])
    (Real.exp_pos (-(p + q))) (Real.exp_pos r) (by norm_num : (0 : ℝ) < 1) hJ (fun _ => by simp) hj'
  have hfrac' : Real.exp (-(p + q)) / (Real.exp r * 1) = Real.exp (-(p + q + r)) := by
    rw [mul_one, ← Real.exp_sub]
    congr 1
    ring
  rw [hfrac'] at hk
  exact ⟨{
    L := W.L
    dim := W.dim
    model := W.model
    test := W.test
    complexity := W.complexity.mono (by linarith)
    coordinate := (W.coordinate.1, (W.coordinate.2, j), (j, k))
    correlation := by simpa only [F, F', P', ψ, ψ', mul_assoc, mul_left_comm, mul_comm] using hk
  }⟩

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

theorem le_productNiltestBudget {p : ℝ} (hp : 0 ≤ p) : p ≤ productNiltestBudget p := by
  apply le_trans _ (productNiltestBudget_geometry hp)
  nlinarith [sq_nonneg p]

namespace NativeVectorCorrelation

attribute [local instance] NativeVectorCorrelation.lie NativeVectorCorrelation.algebra
  NativeVectorCorrelation.topology NativeVectorCorrelation.topologicalAdd
  NativeVectorCorrelation.continuousSMul NativeVectorCorrelation.hausdorff

theorem exists_absorb {I J : Type*} {L : Type} [LieRing L] [LieAlgebra ℚ L]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {s d N : ℕ} [NeZero N] {p : ℝ} (D : RationalFilteredNilmanifold L s d)
    (T : J → D.Niltest (fun _ : Unit => 1)) (f : I → ZMod N → ℂ) (hp : 2 ≤ p)
    (hT : ∀ j, (T j).ComplexityLE p)
    (W : NativeVectorCorrelation s N p
      (fun ij : I × J => fun x => f ij.1 x * star ((T ij.2).evalCyclic N (fun _ => x)))) :
    Nonempty (NativeVectorCorrelation s N (productNiltestBudget p) f) := by
  have hp0 : 0 ≤ p := by linarith
  let K : Bool → Type := BoolLieFamily L W.L
  let dims : Bool → ℕ := fun b => Bool.rec W.dim d b
  let models : ∀ b, RationalFilteredNilmanifold (K b) s (dims b) := fun b => by
    cases b
    · exact W.model
    · exact D
  let tests : ∀ b, (models b).Niltest (fun _ : Unit => 1) := fun b => by
    cases b
    · exact W.test
    · exact T W.coordinate.2
  have htests : ∀ b, (tests b).ComplexityLE p := by
    intro b
    cases b
    · exact W.complexity
    · exact hT _
  have hcard : (Fintype.card Bool : ℝ) ≤ p := by
    simpa only [Fintype.card_bool, Nat.cast_ofNat] using hp
  let : FiniteDimensional ℚ (∀ b, K b) :=
    (RationalFilteredNilmanifold.productFinBasis models).finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ b, K b))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ b, K b)) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (∀ b, K b)) :=
    realification_moduleTopology_t2 (RationalFilteredNilmanifold.productFinBasis models)
  let S := RationalFilteredNilmanifold.piNiltest models tests hp0 hcard htests
  have heval (x : ZMod N) : S.evalCyclic N (fun _ => x) =
      (T W.coordinate.2).evalCyclic N (fun _ => x) * W.test.evalCyclic N (fun _ => x) := by
    change (RationalFilteredNilmanifold.piNiltest models tests hp0 hcard htests).eval
      (fun _ : Unit => (x.val : ℤ)) = _
    rw [RationalFilteredNilmanifold.piNiltest_eval, Fintype.prod_bool]
    rfl
  refine ⟨{
    L := ∀ b, K b
    dim := _
    model := RationalFilteredNilmanifold.pi models
    test := S
    complexity := RationalFilteredNilmanifold.piNiltest_complexity models tests hp0 hcard htests
    coordinate := W.coordinate.1
    correlation := ?_
  }⟩
  have hcorr := (Real.exp_le_exp.mpr (neg_le_neg (le_productNiltestBudget hp0))).trans W.correlation
  simpa only [heval, star_mul, mul_assoc, mul_left_comm, mul_comm] using hcorr

end NativeVectorCorrelation

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

theorem positive_le_vector_norm_iff {I : Type*} [Fintype I] (v : I → ℂ) {η : ℝ}
    (hη : 0 < η) : η ≤ ‖v‖ ↔ ∃ i, η ≤ ‖v i‖ := by
  classical
  constructor
  · intro h
    by_contra hn
    push Not at hn
    exact (not_lt_of_ge h) ((pi_norm_lt_iff hη).mpr hn)
  · rintro ⟨i, hi⟩
    exact hi.trans (norm_le_pi_norm v i)

namespace NativeVectorCorrelation

attribute [local instance] NativeVectorCorrelation.lie NativeVectorCorrelation.algebra
  NativeVectorCorrelation.topology NativeVectorCorrelation.topologicalAdd
  NativeVectorCorrelation.continuousSMul NativeVectorCorrelation.hausdorff

theorem norm_correlation {I : Type*} [Fintype I] {degree N : ℕ} [NeZero N] {p : ℝ}
    {f : I → ZMod N → ℂ} (W : NativeVectorCorrelation degree N p f) :
    Real.exp (-p) ≤ ‖fun i => 𝔼 x, f i x * star (W.test.evalCyclic N (fun _ => x))‖ :=
  W.correlation.trans (norm_le_pi_norm
    (fun i => 𝔼 x, f i x * star (W.test.evalCyclic N (fun _ => x))) W.coordinate)

theorem exists_of_norm {I : Type*} {L : Type} [Fintype I] [LieRing L] [LieAlgebra ℚ L]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {degree d N : ℕ} [NeZero N] {p : ℝ} (f : I → ZMod N → ℂ)
    (D : RationalFilteredNilmanifold L degree d) (T : D.Niltest (fun _ : Unit => 1))
    (hT : T.ComplexityLE p)
    (h : Real.exp (-p) ≤ ‖fun i => 𝔼 x, f i x * star (T.evalCyclic N (fun _ => x))‖) :
    Nonempty (NativeVectorCorrelation degree N p f) := by
  obtain ⟨i, hi⟩ := (positive_le_vector_norm_iff _ (Real.exp_pos (-p))).mp h
  exact ⟨{
    L := L
    dim := d
    model := D
    test := T
    complexity := hT
    coordinate := i
    correlation := hi
  }⟩

end NativeVectorCorrelation

end Erdos3

end

section

namespace Erdos3.NativeCrossWitnesses

open scoped TensorProduct BigOperators

attribute [local instance] NativeVectorCorrelation.lie NativeVectorCorrelation.algebra
  NativeVectorCorrelation.topology NativeVectorCorrelation.topologicalAdd
  NativeVectorCorrelation.continuousSMul NativeVectorCorrelation.hausdorff

variable {s N : ℕ} [NeZero N] {p : ℝ} {f₀ f₁ : ZMod N → ℂ}
  {m : ZMod N → ZMod N → ℂ} {H : Finset (ZMod N)}
  (U : NativeCrossWitnesses s N p f₀ f₁ m H)

noncomputable def lower (h : H) (x : ZMod N) : ℂ := (U h).test.evalCyclic N (fun _ => x)

set_option maxHeartbeats 420000 in
theorem extension_quadruple_factored (a h k : ZMod N)
    (h₁ : h ∈ H) (h₂ : h - a ∈ H) (h₃ : k ∈ H) (h₄ : k - a ∈ H) :
    additiveQuadrupleCorrelation U.extension a h k =
      ‖𝔼 x, fourPointProduct (m h) (m (h - a)) (m k) (m (k - a)) a x *
        fourPointProduct (U.lower ⟨h, h₁⟩) (U.lower ⟨h - a, h₂⟩)
          (U.lower ⟨k, h₃⟩) (U.lower ⟨k - a, h₄⟩) a x‖ := by
  unfold additiveQuadrupleCorrelation
  apply congrArg (fun z : ℂ => ‖z‖)
  apply Finset.expect_congr rfl
  intro x _
  rw [U.extension_of_mem h h₁, U.extension_of_mem (h - a) h₂,
    U.extension_of_mem k h₃, U.extension_of_mem (k - a) h₄]
  exact fourPointProduct_mul (m h) (m (h - a)) (m k) (m (k - a))
    (U.lower ⟨h, h₁⟩) (U.lower ⟨h - a, h₂⟩) (U.lower ⟨k, h₃⟩)
    (U.lower ⟨k - a, h₄⟩) a x

set_option maxHeartbeats 420000 in
theorem extension_quadruple_of_product (A B : ZMod N → ZMod N → ℂ)
    (hprod : ∀ h x, m h x = A h x * B h x) (a h k : ZMod N)
    (h₁ : h ∈ H) (h₂ : h - a ∈ H) (h₃ : k ∈ H) (h₄ : k - a ∈ H) :
    additiveQuadrupleCorrelation U.extension a h k =
      ‖𝔼 x, fourPointProduct (A h) (A (h - a)) (A k) (A (k - a)) a x *
        fourPointProduct (B h) (B (h - a)) (B k) (B (k - a)) a x *
        fourPointProduct (U.lower ⟨h, h₁⟩) (U.lower ⟨h - a, h₂⟩)
          (U.lower ⟨k, h₃⟩) (U.lower ⟨k - a, h₄⟩) a x‖ := by
  rw [U.extension_quadruple_factored a h k h₁ h₂ h₃ h₄]
  apply congrArg (fun z : ℂ => ‖z‖)
  apply Finset.expect_congr rfl
  intro x _
  have hmfun (z : ZMod N) : m z = fun y => A z y * B z y := funext (hprod z)
  rw [hmfun h, hmfun (h - a), hmfun k, hmfun (k - a), fourPointProduct_mul]

end Erdos3.NativeCrossWitnesses

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeOptionOriginalOrbit
noncomputable section
namespace OAI

section

universe u v

namespace Erdos3

open scoped TensorProduct

variable {ι : Type v} {L₀ : Type u} {L : ι → Type u}
  [LieRing L₀] [∀ i, LieRing (L i)] [LieAlgebra ℚ L₀] [∀ i, LieAlgebra ℚ (L i)]

instance optionRealificationTopology
    [TopologicalSpace (ℝ ⊗[ℚ] L₀)] [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] (i : Option ι) :
    TopologicalSpace (ℝ ⊗[ℚ] optionLieSpace L₀ L i) := by
  cases i with
  | none => exact (inferInstance : TopologicalSpace (ℝ ⊗[ℚ] L₀))
  | some i => exact (inferInstance : TopologicalSpace (ℝ ⊗[ℚ] L i))

instance optionRealificationTopologicalAddGroup
    [TopologicalSpace (ℝ ⊗[ℚ] L₀)] [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] L₀)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
    (i : Option ι) : IsTopologicalAddGroup (ℝ ⊗[ℚ] optionLieSpace L₀ L i) := by
  cases i with
  | none => exact (inferInstance : IsTopologicalAddGroup (ℝ ⊗[ℚ] L₀))
  | some i => exact (inferInstance : IsTopologicalAddGroup (ℝ ⊗[ℚ] L i))

instance optionRealificationContinuousSMul
    [TopologicalSpace (ℝ ⊗[ℚ] L₀)] [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L₀)] [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)]
    (i : Option ι) : ContinuousSMul ℝ (ℝ ⊗[ℚ] optionLieSpace L₀ L i) := by
  cases i with
  | none => exact (inferInstance : ContinuousSMul ℝ (ℝ ⊗[ℚ] L₀))
  | some i => exact (inferInstance : ContinuousSMul ℝ (ℝ ⊗[ℚ] L i))

instance optionRealificationT2Space
    [TopologicalSpace (ℝ ⊗[ℚ] L₀)] [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)]
    [T2Space (ℝ ⊗[ℚ] L₀)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
    (i : Option ι) : T2Space (ℝ ⊗[ℚ] optionLieSpace L₀ L i) := by
  cases i with
  | none => exact (inferInstance : T2Space (ℝ ⊗[ℚ] L₀))
  | some i => exact (inferInstance : T2Space (ℝ ⊗[ℚ] L i))

end Erdos3

end

section

universe u v

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieFiltration
open scoped TensorProduct BigOperators

variable {ι : Type v} [Fintype ι] {L₀ : Type u} {L : ι → Type u}
  [LieRing L₀] [∀ i, LieRing (L i)] [LieAlgebra ℚ L₀] [∀ i, LieAlgebra ℚ (L i)]
  {s d₀ : ℕ} {d : ι → ℕ}
  (D₀ : RationalFilteredNilmanifold L₀ s d₀)
  (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))

noncomputable def optionOriginalSpaceProjection : (optionProduct D₀ D).Space → D₀.Space :=
  productProjection (optionFactors D₀ D) none

@[simp] theorem optionOriginalSpaceProjection_mk (z : (optionProduct D₀ D).RealGroup) :
    optionOriginalSpaceProjection D₀ D (QuotientGroup.mk z) =
      QuotientGroup.mk (productProjectionHom (optionFactors D₀ D) none z) := rfl

@[simp] theorem optionOriginalSpaceProjection_piRealOrbit {σ : Type*} {w : σ → ℕ}
    (g : ∀ i, (optionFactors D₀ D i).filtration.realification.PolynomialOrbit w)
    (x : σ → ℤ) :
    optionOriginalSpaceProjection D₀ D
      (QuotientGroup.mk ((optionProduct D₀ D).filtration.realification.polynomialOrbitEval w x
        (piRealOrbit (fun i => (optionFactors D₀ D i).filtration) g))) =
      QuotientGroup.mk (D₀.filtration.realification.polynomialOrbitEval w x (g none)) :=
  congrArg (fun z : D₀.RealGroup => (QuotientGroup.mk z : D₀.Space))
    (piRealOrbit_eval (fun i => (optionFactors D₀ D i).filtration) g x none)

noncomputable def optionOriginalObservable {P : Type*} (observable : P → D₀.Space → ℂ) :
    P → (optionProduct D₀ D).Space → ℂ :=
  fun a z => observable a (optionOriginalSpaceProjection D₀ D z)

@[simp] theorem optionOriginalObservable_apply {P : Type*}
    (observable : P → D₀.Space → ℂ) (a : P) (z : (optionProduct D₀ D).Space) :
    optionOriginalObservable D₀ D observable a z =
      observable a (optionOriginalSpaceProjection D₀ D z) := rfl

@[simp] theorem optionOriginalObservable_piRealOrbit {P σ : Type*} {w : σ → ℕ}
    (observable : P → D₀.Space → ℂ)
    (g : ∀ i, (optionFactors D₀ D i).filtration.realification.PolynomialOrbit w)
    (a : P) (x : σ → ℤ) :
    optionOriginalObservable D₀ D observable a
      (QuotientGroup.mk ((optionProduct D₀ D).filtration.realification.polynomialOrbitEval w x
        (piRealOrbit (fun i => (optionFactors D₀ D i).filtration) g))) =
      observable a (QuotientGroup.mk
        (D₀.filtration.realification.polynomialOrbitEval w x (g none))) := by
  rw [optionOriginalObservable_apply, optionOriginalSpaceProjection_piRealOrbit]

theorem optionOriginalObservable_score {P σ T : Type*} {w : σ → ℕ}
    (observable : P → D₀.Space → ℂ)
    (g : ∀ i, (optionFactors D₀ D i).filtration.realification.PolynomialOrbit w)
    (sites : Finset T) (physical : T → P) (point : T → σ → ℤ) (weight : T → ℂ) :
    (𝔼 t ∈ sites, weight t * optionOriginalObservable D₀ D observable (physical t)
      (QuotientGroup.mk ((optionProduct D₀ D).filtration.realification.polynomialOrbitEval w (point t)
        (piRealOrbit (fun i => (optionFactors D₀ D i).filtration) g)))) =
    𝔼 t ∈ sites, weight t * observable (physical t)
      (QuotientGroup.mk (D₀.filtration.realification.polynomialOrbitEval w (point t) (g none))) := by
  simp only [optionOriginalObservable_piRealOrbit]

section Metric

variable [TopologicalSpace (ℝ ⊗[ℚ] L₀)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L₀)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L₀)] [T2Space (ℝ ⊗[ℚ] L₀)]
  [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
  [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
  [TopologicalSpace (ℝ ⊗[ℚ] (∀ i : Option ι, optionLieSpace L₀ L i))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i : Option ι, optionLieSpace L₀ L i))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i : Option ι, optionLieSpace L₀ L i))]
  [T2Space (ℝ ⊗[ℚ] (∀ i : Option ι, optionLieSpace L₀ L i))]

theorem optionOriginalSpaceProjection_lipschitz :
    letI := (optionProduct D₀ D).metricSpace
    letI := D₀.metricSpace
    LipschitzWith (coordinateLipschitzBound d₀
      (Fintype.card (Σ i : Option ι, Fin (optionDimension d₀ d i))) 1)
      (optionOriginalSpaceProjection D₀ D) := by
  exact productProjection_lipschitz (optionFactors D₀ D) none

end Metric

end Erdos3.RationalFilteredNilmanifold

end

section

universe u v

namespace Erdos3.RationalFilteredNilmanifold

open VectorPolynomial NilpotentLieFiltration NilpotentLieBCHGroup
open scoped TensorProduct BigOperators

variable {ι : Type v} [Fintype ι] {L₀ : Type u} {L : ι → Type u}
  [LieRing L₀] [∀ i, LieRing (L i)] [LieAlgebra ℚ L₀] [∀ i, LieAlgebra ℚ (L i)]
  {s d₀ : ℕ} {d : ι → ℕ}
  (D₀ : RationalFilteredNilmanifold L₀ s d₀)
  (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))

theorem optionOriginalProjection_layers (k : ℕ)
    (x : ∀ i : Option ι, optionLieSpace L₀ L i)
    (hx : x ∈ (optionProduct D₀ D).filtration.layer k) :
    liePiEval (R := ℚ) none x ∈ D₀.filtration.layer k :=
  (mem_pi_layer (fun i => (optionFactors D₀ D i).filtration) k x).mp hx none

noncomputable def optionOriginalOrbit {σ : Type*} {w : σ → ℕ}
    (g : (optionProduct D₀ D).filtration.realification.PolynomialOrbit w) :
    D₀.filtration.realification.PolynomialOrbit w :=
  (D₀.filtration.realification.polynomialOrbitCoordinates w).symm
    ((optionProduct D₀ D).filtration.realPolynomialGroupMap D₀.filtration
      (liePiEval none) (optionOriginalProjection_layers D₀ D) w
      ((optionProduct D₀ D).filtration.realification.polynomialOrbitCoordinates w g))

attribute [local irreducible] realPolynomialGroupMap

@[simp] theorem optionOriginalOrbit_log {σ : Type*} {w : σ → ℕ}
    (g : (optionProduct D₀ D).filtration.realification.PolynomialOrbit w) :
    (optionOriginalOrbit D₀ D g).log =
      VectorPolynomial.map ((realificationLieHom (liePiEval (R := ℚ)
        (M := optionLieSpace L₀ L) none)).toLinearMap.restrictScalars ℚ) g.log := by
  unfold optionOriginalOrbit
  rw [polynomialOrbitCoordinates_symm_log]
  exact (optionProduct D₀ D).filtration.realPolynomialGroupMap_log D₀.filtration
    (liePiEval none) (optionOriginalProjection_layers D₀ D) w
    ((optionProduct D₀ D).filtration.realification.polynomialOrbitCoordinates w g)

@[simp] theorem optionOriginalOrbit_eval {σ : Type*} {w : σ → ℕ}
    (g : (optionProduct D₀ D).filtration.realification.PolynomialOrbit w) (x : σ → ℤ) :
    D₀.filtration.realification.polynomialOrbitEval w x (optionOriginalOrbit D₀ D g) =
      productProjectionHom (optionFactors D₀ D) none
        ((optionProduct D₀ D).filtration.realification.polynomialOrbitEval w x g) := by
  apply NilpotentLieBCHGroup.ext
  change VectorPolynomial.eval (fun i => (x i : ℚ)) (optionOriginalOrbit D₀ D g).log =
    realificationLieHom (liePiEval none) (VectorPolynomial.eval (fun i => (x i : ℚ)) g.log)
  rw [optionOriginalOrbit_log]
  exact VectorPolynomial.eval_map _ _ _

@[simp] theorem optionOriginalOrbit_value {σ : Type*} {w : σ → ℕ}
    (g : (optionProduct D₀ D).filtration.realification.PolynomialOrbit w) (x : σ → ℤ) :
    optionOriginalSpaceProjection D₀ D
      (QuotientGroup.mk ((optionProduct D₀ D).filtration.realification.polynomialOrbitEval w x g)) =
    QuotientGroup.mk (D₀.filtration.realification.polynomialOrbitEval w x
      (optionOriginalOrbit D₀ D g)) :=
  congrArg (fun z : D₀.RealGroup => (QuotientGroup.mk z : D₀.Space))
    (optionOriginalOrbit_eval D₀ D g x).symm

@[simp] theorem optionOriginalOrbit_piRealOrbit {σ : Type*} {w : σ → ℕ}
    (g : ∀ i, (optionFactors D₀ D i).filtration.realification.PolynomialOrbit w) :
    optionOriginalOrbit D₀ D (piRealOrbit (fun i => (optionFactors D₀ D i).filtration) g) =
      g none := by
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  change (optionOriginalOrbit D₀ D (piRealOrbit
    (fun i => (optionFactors D₀ D i).filtration) g)).log = (g none).log
  exact (optionOriginalOrbit_log D₀ D
    (piRealOrbit (fun i => (optionFactors D₀ D i).filtration) g)).trans
      (piRealOrbit_project_log (fun i => (optionFactors D₀ D i).filtration) g none)

theorem optionOriginalOrbit_score {P σ T : Type*} {w : σ → ℕ}
    (g : (optionProduct D₀ D).filtration.realification.PolynomialOrbit w)
    (observable : P → D₀.Space → ℂ)
    (sites : Finset T) (physical : T → P) (point : T → σ → ℤ) (weight : T → ℂ) :
    (𝔼 t ∈ sites, weight t * optionOriginalObservable D₀ D observable (physical t)
      (QuotientGroup.mk ((optionProduct D₀ D).filtration.realification.polynomialOrbitEval w (point t) g))) =
    𝔼 t ∈ sites, weight t * observable (physical t)
      (QuotientGroup.mk (D₀.filtration.realification.polynomialOrbitEval w (point t)
        (optionOriginalOrbit D₀ D g))) := by
  simp only [optionOriginalObservable_apply, optionOriginalOrbit_value]

theorem optionOriginalOrbit_mark_eval {M₀ : Type u} [LieRing M₀] [LieAlgebra ℚ M₀]
    (Fmark : NilpotentLieFiltration M₀ s) (φ : L₀ →ₗ⁅ℚ⁆ M₀)
    {σ τ : Type*} {w : σ → ℕ} {v : τ → ℕ}
    (g : (optionProduct D₀ D).filtration.realification.PolynomialOrbit w)
    (marked : ∀ i, (optionFiltrations Fmark (fun j => (D j).filtration) i).realification.PolynomialOrbit v)
    (x : σ → ℤ) (y : τ → ℤ)
    (hmark : realificationMap (hnil := (optionProduct D₀ D).filtration.lowerCentralSeries_eq_bot)
      (hM := (NilpotentLieFiltration.pi
        (optionFiltrations Fmark (fun j => (D j).filtration))).lowerCentralSeries_eq_bot)
      (optionMarkedLieMap (L := L) φ)
      ((optionProduct D₀ D).filtration.realification.polynomialOrbitEval w x g) =
        (NilpotentLieFiltration.pi (optionFiltrations Fmark (fun j => (D j).filtration))).realification.polynomialOrbitEval
          v y (piRealOrbit (optionFiltrations Fmark (fun j => (D j).filtration)) marked)) :
    realificationMap (hnil := D₀.filtration.lowerCentralSeries_eq_bot)
      (hM := Fmark.lowerCentralSeries_eq_bot) φ
      (D₀.filtration.realification.polynomialOrbitEval w x (optionOriginalOrbit D₀ D g)) =
        Fmark.realification.polynomialOrbitEval v y (marked none) := by
  rw [optionOriginalOrbit_eval]
  apply NilpotentLieBCHGroup.ext
  have hc := congrArg (fun z : (NilpotentLieFiltration.pi
      (optionFiltrations Fmark (fun j => (D j).filtration))).realification.Group =>
        realificationLieHom (liePiEval none) z.coord) hmark
  have hp := congrArg NilpotentLieBCHGroup.coord
    (piRealOrbit_eval (optionFiltrations Fmark (fun j => (D j).filtration)) marked y none)
  exact (realification_optionMarkedLieMap_none φ
    ((optionProduct D₀ D).filtration.realification.polynomialOrbitEval w x g).coord).symm.trans
      (hc.trans hp)

theorem optionOriginalOrbit_mark_log {M₀ : Type u} [LieRing M₀] [LieAlgebra ℚ M₀]
    (Fmark : NilpotentLieFiltration M₀ s) (φ : L₀ →ₗ⁅ℚ⁆ M₀)
    {σ : Type*} {w : σ → ℕ}
    (g : (optionProduct D₀ D).filtration.realification.PolynomialOrbit w)
    (marked : ∀ i, (optionFiltrations Fmark (fun j => (D j).filtration) i).realification.PolynomialOrbit w)
    (hmark : VectorPolynomial.map
      ((realificationLieHom (optionMarkedLieMap (L := L) φ)).toLinearMap.restrictScalars ℚ) g.log =
        (piRealOrbit (optionFiltrations Fmark (fun j => (D j).filtration)) marked).log) :
    VectorPolynomial.map ((realificationLieHom φ).toLinearMap.restrictScalars ℚ)
      (optionOriginalOrbit D₀ D g).log = (marked none).log :=
  (congrArg (VectorPolynomial.map ((realificationLieHom φ).toLinearMap.restrictScalars ℚ))
    (optionOriginalOrbit_log D₀ D g)).trans
      (optionMarkedPolynomialProjection_none g.log φ Fmark (fun j => (D j).filtration) marked hmark)

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SampledSliceFixedModelPartners
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

theorem exists_fixed_sampled_slice_model_partners
    {Ω T X K : Type*} {J : Ω → Type*} {I : K → Type*}
    [Fintype Ω] [Fintype T] [Nonempty T] [Fintype K]
    [∀ k, Fintype (I k)] [∀ k, Nonempty (I k)]
    (outer : FiniteProbabilityWeights Ω) (productive : Finset Ω)
    (physical : Ω → T → X) (slices : ∀ z, J z → Finset T)
    (weight : ∀ z, J z → T → ℂ) (selected : ∀ z, K → J z)
    (hS : ∀ z j, (slices z j).Nonempty) {cap : ℝ}
    (hsize : ∀ z j, (Fintype.card T : ℝ) / (slices z j).card ≤ cap)
    (hweight : ∀ z j t, ‖weight z j t‖ ≤ 1)
    (v e : K → X → ℂ) (Q : ∀ k, I k → X → ℂ) (c : ∀ k, I k → ℂ)
    (hmodel : ∀ k, v k = (∑ i, c k i • Q k i) + e k)
    {delta M kappa : ℝ} (hdelta : 0 < delta) (hM : 0 < M)
    (hc : ∀ k, (∑ i, ‖c k i‖) ≤ M)
    (hproductive : kappa ≤ outer.mass productive)
    (herror : (∑ k, sampledSliceSeminorm outer physical slices weight (e k)) ≤ kappa * delta / 8)
    (hscore : ∀ z ∈ productive, ∀ k,
      delta ≤ ‖𝔼 t ∈ slices z (selected z k), v k (physical z t) * weight z (selected z k) t‖) :
    ∃ (partner : ∀ k, I k) (retained : Finset Ω),
      retained ⊆ productive ∧
      (3 * kappa / 4) / (∏ k, (Fintype.card (I k) : ℝ)) ≤ outer.mass retained ∧
      ∀ z ∈ retained, ∀ k, delta / (2 * M) ≤
        ‖𝔼 t ∈ slices z (selected z k), Q k (partner k) (physical z t) * weight z (selected z k) t‖ := by
  let W := fun z j => normalizedSliceTest (slices z j) (weight z j)
  let test := fun z k => sampledTestLinearMap (physical z) (W z (selected z k))
  let err := fun k z => (⨆ j, sampledSingleTestSeminorm (physical z) (W z j)) (e k)
  have hW (z) (j) (t) : ‖W z j t‖ ≤ cap :=
    normalizedSliceTest_norm_le _ _ (hsize z j) (hweight z j) t
  have htest (z) (_hz : z ∈ productive) (k) : ‖test z k (e k)‖ ≤ err k z := by
    change sampledSingleTestSeminorm (physical z) (W z (selected z k)) (e k) ≤ _
    dsimp only [err]
    have hb := sampledSingleTestSeminorm_bddAbove physical W hW z
    rw [Seminorm.iSup_apply hb]
    exact le_ciSup (Seminorm.bddAbove_range_iff.mp hb (e k)) (selected z k)
  have hmean : (∑ k, outer.mean (err k)) ≤ kappa * (delta / 2) / 4 := by
    change (∑ k, sampledSliceSeminorm outer physical slices weight (e k)) ≤ _
    convert herror using 1; ring
  have heval (z) (k) (f : X → ℂ) :
      test z k f = 𝔼 t ∈ slices z (selected z k), f (physical z t) * weight z (selected z k) t :=
    normalizedSliceTest_mean _ (hS z (selected z k)) _ _
  obtain ⟨partner, retained, hsub, hmass, hlocal⟩ := exists_fixed_linear_model_partners
    outer productive v e Q c test err hmodel hdelta hM hc
    (fun _ _ => apply_nonneg _ _) htest hproductive hmean
    (by intro z hz k; rw [heval]; exact hscore z hz k)
  refine ⟨partner, retained, hsub, hmass, ?_⟩
  intro z hz k
  simpa only [heval] using hlocal z hz k

theorem exists_fixed_sampled_slice_native_partners
    {Ω T X K σ Θ : Type*} {J : Ω → Type*} {I : K → Type*}
    [Fintype Ω] [Fintype T] [Nonempty T] [Fintype K]
    [∀ k, Fintype (I k)] [∀ k, Nonempty (I k)]
    (outer : FiniteProbabilityWeights Ω) (productive : Finset Ω)
    (physical : Ω → T → X) (slices : ∀ z, J z → Finset T)
    (weight : ∀ z, J z → T → ℂ) (selected : ∀ z, K → J z)
    (hS : ∀ z j, (slices z j).Nonempty) {cap : ℝ}
    (hsize : ∀ z j, (Fintype.card T : ℝ) / (slices z j).card ≤ cap)
    (hweight : ∀ z j t, ‖weight z j t‖ ≤ 1)
    (v e : K → X → ℂ) (Q : ∀ k, I k → X → ℂ) (c : ∀ k, I k → ℂ)
    (hmodel : ∀ k, v k = (∑ i, c k i • Q k i) + e k)
    {delta M kappa : ℝ} (hdelta : 0 < delta) (hM : 0 < M)
    (hc : ∀ k, (∑ i, ‖c k i‖) ≤ M)
    (hproductive : kappa ≤ outer.mass productive)
    (herror : (∑ k, sampledSliceSeminorm outer physical slices weight (e k)) ≤ kappa * delta / 8)
    (hkappa : 0 < kappa)
    (w : σ → ℕ) (degree : ℕ) (budget : ℝ) (sample : X → σ → ℤ) (twist : Θ → X → ℂ)
    (hQ : ∀ k i, Q k i ∈ twistedNativeSampleFunctions w degree budget sample twist)
    (hscore : ∀ z ∈ productive, ∀ k,
      delta ≤ ‖𝔼 t ∈ slices z (selected z k), v k (physical z t) * weight z (selected z k) t‖) :
    ∃ (fixedTwist : K → Θ) (nativeValue : K → X → ℂ)
      (_native : ∀ k, NativeSampleModel w degree budget sample (nativeValue k))
      (retained : Finset Ω),
      retained ⊆ productive ∧ 0 < outer.mass retained ∧
      (3 * kappa / 4) / (∏ k, (Fintype.card (I k) : ℝ)) ≤ outer.mass retained ∧
      ∀ z ∈ retained, ∀ k, delta / (2 * M) ≤
        ‖𝔼 t ∈ slices z (selected z k),
          (star (twist (fixedTwist k) (physical z t)) * nativeValue k (physical z t)) *
            weight z (selected z k) t‖ := by
  obtain ⟨partner, retained, hsub, hmass, hlocal⟩ := exists_fixed_sampled_slice_model_partners
    outer productive physical slices weight selected hS hsize hweight v e Q c hmodel
    hdelta hM hc hproductive herror hscore
  have hmasspos : 0 < outer.mass retained := (div_pos
    (by positivity : 0 < 3 * kappa / 4)
    (Finset.prod_pos (fun k _ => Nat.cast_pos.mpr Fintype.card_pos))).trans_le hmass
  have hne : retained.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
    intro he
    simp only [he, FiniteProbabilityWeights.mass, Finset.sum_empty] at hmasspos
    linarith)
  obtain ⟨z₀, hz₀⟩ := hne
  have hchosen (k) : ∃ (t : Θ) (g : X → ℂ),
      Nonempty (NativeSampleModel w degree budget sample g) ∧
      Q k (partner k) = fun x => star (twist t x) * g x := by
    rcases hQ k (partner k) with hzero | hnative
    · have hn := hlocal z₀ hz₀ k
      rw [hzero] at hn
      simp only [Pi.zero_apply, zero_mul] at hn
      have hpos : 0 < delta / (2 * M) := div_pos hdelta (by positivity)
      simp at hn
      linarith
    · exact hnative
  choose fixedTwist nativeValue hnative heq using hchosen
  let native := fun k => Classical.choice (hnative k)
  refine ⟨fixedTwist, nativeValue, native, retained, hsub, hmasspos, hmass, ?_⟩
  intro z hz k
  simpa only [heq k] using hlocal z hz k

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CommonRefilteredFactorization
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped BigOperators

theorem coordinate_spanning_range {ι κ V : Type*} [Fintype ι] [Fintype κ]
    [AddCommGroup V] [Module ℚ V] (b : Basis ι ℚ V) (v : κ → V) (U : Submodule ℚ V)
    (hv : Submodule.span ℚ (Set.range v) = U) :
    LinearMap.range (Matrix.mulVecLin (fun i k => b.equivFun (v k) i)) =
      U.map b.equivFun.toLinearMap := by
  rw [← hv, Submodule.map_span, ← Set.range_comp]
  exact (Matrix.range_mulVecLin _)

theorem exists_intersection_spanning_logHeight {ι κ J V : Type*}
    [Fintype ι] [Fintype κ] [Fintype J] [LieRing V] [LieAlgebra ℚ V]
    (b : Basis ι ℚ V) (U : J → LieSubalgebra ℚ V) (v : J → κ → V)
    (hv : ∀ j, Submodule.span ℚ (Set.range (v j)) = (U j).toSubmodule)
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hκ : (Fintype.card κ : ℝ) ≤ p) (hJ : (Fintype.card J : ℝ) ≤ p)
    (hheight : ∀ j a i, rationalLogHeight (b.repr (v j a) i) ≤ p) :
    ∃ w : Fin (Fintype.card ι) → V,
      Submodule.span ℚ (Set.range w) = (⨅ j, U j).toSubmodule ∧
      ∀ a i, rationalLogHeight (b.repr (w a) i) ≤ ((p + 2) ^ 2 + 2) ^ 63 + 1 := by
  classical
  let A : J → Matrix ι κ ℚ := fun j i k => b.equivFun (v j k) i
  let W := ⨅ j, U j
  let Wc : Submodule ℚ (ι → ℚ) := ⨅ j, LinearMap.range (A j).mulVecLin
  have hA (j : J) : LinearMap.range (A j).mulVecLin = (U j).toSubmodule.map b.equivFun.toLinearMap :=
    coordinate_spanning_range b (v j) (U j).toSubmodule (hv j)
  have hmem (x : V) : b.equivFun x ∈ Wc ↔ x ∈ W := by
    constructor
    · intro hx
      simp only [Wc, Submodule.mem_iInf] at hx
      apply (lieSubalgebra_mem_iInf U x).mpr
      intro j
      have hxj := hx j
      rw [hA j] at hxj
      obtain ⟨y, hy, he⟩ := hxj
      have he' : y = x := b.equivFun.injective he
      exact he' ▸ hy
    · intro hx
      simp only [Wc, Submodule.mem_iInf]
      intro j
      rw [hA j]
      exact ⟨x, (lieSubalgebra_mem_iInf U x).mp hx j, rfl⟩
  let e : W ≃ₗ[ℚ] Wc :=
    { toFun := fun x => ⟨b.equivFun x, (hmem x).mpr x.property⟩
      invFun := fun x => ⟨b.equivFun.symm x, (hmem _).mp (by
        simpa only [LinearEquiv.apply_symm_apply] using x.property)⟩
      map_add' := fun x y => Subtype.ext (b.equivFun.map_add x y)
      map_smul' := fun c x => Subtype.ext (b.equivFun.map_smul c x)
      left_inv := fun x => Subtype.ext (b.equivFun.symm_apply_apply x)
      right_inv := fun x => Subtype.ext (b.equivFun.apply_symm_apply x) }
  let q := (p + 2) ^ 2
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := by dsimp [q]; nlinarith [sq_nonneg p]
  have hp1q : p + 1 ≤ q := by dsimp [q]; nlinarith [sq_nonneg p]
  have hcols : ((∑ _j : J, Fintype.card κ : ℕ) : ℝ) ≤ q := by
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.cast_mul]
    have hprod := mul_le_mul hJ hκ (Nat.cast_nonneg _) hp
    dsimp [q]
    nlinarith
  obtain ⟨bc, hbc⟩ := exists_image_intersection_basis_exp_height A (one_le_ceil_exp p)
    (fun j i k => rationalHeightLE_ceil_exp (hheight j k i)) hq
    (hJ.trans hpq) (hι.trans hpq) hcols
    ((ceil_exp_le_exp_add_one hp).trans (Real.exp_le_exp.mpr hp1q))
  let bw := bc.map e.symm
  let H := ⌈Real.exp ((q + 2) ^ 63)⌉₊
  have hH : 1 ≤ H := one_le_ceil_exp _
  have hbheight (a : Fin (finrank ℚ Wc)) (i : ι) : RationalHeightLE (b.repr (bw a : V) i) H := by
    have hb := rationalHeightLE_ceil_exp ((rationalLogHeight_le_iff _ _).mpr (hbc a i))
    change RationalHeightLE (b.repr (b.equivFun.symm (bc a : ι → ℚ)) i) H
    simpa only [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply] using hb
  obtain ⟨w, hw, hh⟩ := exists_bounded_ambient_spanning b W bw bw.span_eq hH hbheight
  refine ⟨w, hw, ?_⟩
  intro a i
  exact rationalLogHeight_le_of_height (hh a i) (ceil_exp_le_exp_add_one (by positivity))

end Erdos3

end

section

namespace Erdos3

open Module

theorem exists_binary_intersection_basis_logHeight
    {ι α β L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
    (e : Basis ι ℚ L) (U V : LieSubalgebra ℚ L)
    (bU : Basis α ℚ U) (bV : Basis β ℚ V)
    {p : ℝ} (hp : 0 ≤ p) (hd : (Fintype.card ι : ℝ) ≤ p)
    (hU : ∀ a i, rationalLogHeight (e.repr (bU a : L) i) ≤ p)
    (hV : ∀ a i, rationalLogHeight (e.repr (bV a : L) i) ≤ p) :
    ∃ b : Basis (Fin (finrank ℚ (U ⊓ V : LieSubalgebra ℚ L))) ℚ
        (U ⊓ V : LieSubalgebra ℚ L),
      ∀ a i, rationalLogHeight (e.repr (b a : L) i) ≤ ((p + 4) ^ 2 + 2) ^ 63 + 2 := by
  classical
  obtain ⟨u, hu, hhu⟩ := exists_bounded_ambient_spanning e U bU bU.span_eq
    (one_le_ceil_exp p) (fun a i => rationalHeightLE_ceil_exp (hU a i))
  obtain ⟨v, hv, hhv⟩ := exists_bounded_ambient_spanning e V bV bV.span_eq
    (one_le_ceil_exp p) (fun a i => rationalHeightLE_ceil_exp (hV a i))
  let W : Bool → LieSubalgebra ℚ L := fun j => if j then U else V
  let z : Bool → Fin (Fintype.card ι) → L := fun j => if j then u else v
  have hz (j : Bool) : Submodule.span ℚ (Set.range (z j)) = (W j).toSubmodule := by
    cases j
    · exact hv
    · exact hu
  have hh (j : Bool) (a) (i) : rationalLogHeight (e.repr (z j a) i) ≤ p + 2 := by
    have hceil := ceil_exp_le_exp_add_one hp
    cases j
    · exact (rationalLogHeight_le_of_height (hhv a i) hceil).trans (by linarith)
    · exact (rationalLogHeight_le_of_height (hhu a i) hceil).trans (by linarith)
  obtain ⟨w, hw, hhw⟩ := exists_intersection_spanning_logHeight e W z hz
    (by linarith : 0 ≤ p + 2) (hd.trans (by linarith))
    (by simpa only [Fintype.card_fin] using hd.trans (show p ≤ p + 2 by linarith))
    (by simpa using (show (2 : ℝ) ≤ p + 2 by linarith)) hh
  have hW : (⨅ j, W j) = U ⊓ V := by
    ext x
    simp [lieSubalgebra_mem_iInf, W, Bool.forall_bool, and_comm]
  rw [hW] at hw
  obtain ⟨b, hb⟩ := exists_bounded_submodule_basis_from_spanning e
    (U ⊓ V).toSubmodule w hw (fun a i => rationalHeightLE_ceil_exp (hhw a i))
  refine ⟨b, fun a i => ?_⟩
  have h := rationalLogHeight_le_of_height (hb a i)
    (ceil_exp_le_exp_add_one (by positivity : 0 ≤ ((p + 2 + 2) ^ 2 + 2) ^ 63 + 1))
  simpa only [show p + 2 + 2 = p + 4 by ring, add_assoc, one_add_one_eq_two] using h

end Erdos3

end

section

namespace Erdos3

open Module

namespace MultidegreeLieFiltration

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

noncomputable def weightedLayerEquiv (c : σ → ℕ) (n : ℕ) (hn : 1 ≤ n) :
    (F.weightedFiltration c).layer n ≃ₗ[ℚ] F.weightedLayer c n where
  toFun x := ⟨x.val.val, (F.mem_weightedFiltration_layer c n hn x.val).mp x.property⟩
  invFun x := ⟨⟨x.val, F.weightedLayer_antitone c hn x.property⟩,
    (F.mem_weightedFiltration_layer c n hn _).mpr x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem exists_weighted_layer_coordinate_basis {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : σ → ℕ) (e : Basis ι ℚ L) (b : Basis κ ℚ (F.weightedSubalgebra c))
    (n : ℕ) (hn : 1 ≤ n)
    (a : Basis (Fin (finrank ℚ (F.weightedLayer c n))) ℚ (F.weightedLayer c n))
    {H : ℕ} (hH : 1 ≤ H)
    (hb : ∀ i k, RationalHeightLE (e.repr (b i : L) k) H)
    (ha : ∀ i k, RationalHeightLE (e.repr (a i : L) k) H)
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hκ : (Fintype.card κ : ℝ) ≤ p) (hHp : (H : ℝ) ≤ Real.exp p) :
    ∃ a' : Basis (Fin (finrank ℚ ((F.weightedFiltration c).layer n))) ℚ
        ((F.weightedFiltration c).layer n),
      ∀ i k, rationalLogHeight (b.repr (a' i : F.weightedSubalgebra c) k) ≤ (p + 2) ^ 8 := by
  let E := F.weightedLayerEquiv c n hn
  let a' := (a.map E.symm).reindex (finCongr E.finrank_eq.symm)
  have hval (i) : ((a' i : F.weightedSubalgebra c) : L) =
      (a ((finCongr E.finrank_eq.symm).symm i) : L) := by
    simp only [a', Basis.reindex_apply, Basis.map_apply, E, weightedLayerEquiv]
    rfl
  refine ⟨a', fun i k => ?_⟩
  apply rationalLogHeight_le_of_height
    (embedding_basis_coordinate_height b e (F.weightedSubalgebra c).incl.toLinearMap
      (fun _ _ h => Subtype.ext h) hH (fun k i => hb i k)
      (a' i : F.weightedSubalgebra c) (K := H) (fun k => by
        change RationalHeightLE (e.repr ((a' i : F.weightedSubalgebra c) : L) k) H
        rw [hval]
        exact ha _ k) k)
  exact embedding_coordinate_height_budget _ _ H H hp hι hκ hHp hHp

end MultidegreeLieFiltration

namespace RationalFilteredNilmanifold.MultidegreeStructure

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound)

theorem exists_weighted_layer_basis (c : σ → ℕ) (n : ℕ) {H : ℕ}
    (hM : ∀ a i k, RationalHeightLE (D.basis.repr (M.basis a i : L) k) H) :
    ∃ b : Basis (Fin (finrank ℚ (M.filtration.weightedLayer c n))) ℚ
        (M.filtration.weightedLayer c n),
      ∀ i k, RationalHeightLE (D.basis.repr (b i : L) k) H := by
  apply exists_bounded_submodule_basis_from_spanning D.basis
    (M.filtration.weightedLayer c n).toSubmodule
    (fun a : Σ a : {a : ∀ i, Fin (bound i + 1) //
        n ≤ multidegreeWeight c (fun i => (a i).val)},
        Fin (finrank ℚ (M.filtration.layer (fun i => (a.val i).val))) =>
      (M.basis a.1.val a.2 : L)) (M.weightedLayer_span c n).symm
  exact fun a k => hM a.1.val a.2 k

end RationalFilteredNilmanifold.MultidegreeStructure

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open Module

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound)

theorem exists_coordinate_active_basis (i : σ) (hi : 1 ≤ bound i)
    (n : Fin (s + 1)) {p : ℝ} (hM : M.ComplexityLE p) :
    ∃ b : Basis (Fin (finrank ℚ (M.filtration.coordinateActiveLayer i (n.val + 1)))) ℚ
        (M.filtration.coordinateActiveLayer i (n.val + 1)),
      ∀ j k, rationalLogHeight (D.basis.repr (b j : L) k) ≤ ((p + 4) ^ 2 + 2) ^ 63 + 2 := by
  have hsingle : Pi.single i 1 ≤ bound := by
    intro j
    by_cases hji : j = i
    · subst j
      simpa only [Pi.single_eq_same] using hi
    · simpa only [Pi.single_eq_of_ne hji] using Nat.zero_le (bound j)
  obtain ⟨a, ha⟩ := M.exists_layer_basis (Pi.single i 1) hsingle hM
  obtain ⟨b, hb⟩ := M.exists_ordinary_layer_basis n hM
  exact exists_binary_intersection_basis_logHeight D.basis
    (M.filtration.layerIdeal (Pi.single i 1)).toLieSubalgebra
    (M.filtration.ordinary.layerIdeal (n.val + 1)).toLieSubalgebra a b
    ((Nat.cast_nonneg d).trans hM.1.1)
    (by simpa only [Fintype.card_fin] using hM.1.1) ha hb

theorem le_triple_basis_budget {p : ℝ} (hp : 0 ≤ p) :
    p ≤ ((p + 4) ^ 2 + 2) ^ 63 := by
  have hb : 1 ≤ (p + 4) ^ 2 + 2 := by nlinarith [sq_nonneg (p + 4)]
  have hpow : (p + 4) ^ 2 + 2 ≤ ((p + 4) ^ 2 + 2) ^ 63 := by
    simpa only [pow_one] using pow_le_pow_right₀ hb (by decide : 1 ≤ 63)
  exact (show p ≤ (p + 4) ^ 2 + 2 by nlinarith [sq_nonneg p]).trans hpow

theorem exists_additiveTriple_layer_basis_logHeight (i : σ) (hi : 1 ≤ bound i)
    (c : σ → ℕ) (n : Fin (s + 1)) {p : ℝ} (hM : M.ComplexityLE p) :
    ∃ q : Basis (Fin (finrank ℚ (M.filtration.additiveTripleLayer i c (n.val + 1)))) ℚ
        (M.filtration.additiveTripleLayer i c (n.val + 1)),
      ∀ j k, rationalLogHeight (D.basis.repr (q j).val.1 k) ≤ ((p + 4) ^ 2 + 2) ^ 63 + 3 ∧
        rationalLogHeight (D.basis.repr (q j).val.2.1 k) ≤ ((p + 4) ^ 2 + 2) ^ 63 + 3 ∧
        rationalLogHeight (D.basis.repr (q j).val.2.2 k) ≤ ((p + 4) ^ 2 + 2) ^ 63 + 3 := by
  have hp : 0 ≤ p := (Nat.cast_nonneg d).trans hM.1.1
  let P := ((p + 4) ^ 2 + 2) ^ 63 + 2
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hpP : p + 1 ≤ P := add_le_add (le_triple_basis_budget hp) (by norm_num)
  obtain ⟨a, ha⟩ := M.exists_weighted_layer_basis c (n.val + 1)
    (fun a j k => rationalHeightLE_ceil_exp (hM.2 a j k))
  obtain ⟨b, hb⟩ := M.exists_coordinate_active_basis i hi n hM
  have ha' (j) (k) : RationalHeightLE (D.basis.repr (a j : L) k) ⌈Real.exp P⌉₊ :=
    rationalHeightLE_ceil_exp
      ((rationalLogHeight_le_of_height (ha j k) (ceil_exp_le_exp_add_one hp)).trans hpP)
  obtain ⟨q, hq⟩ := M.filtration.exists_additiveTriple_layer_basis D.basis i c (n.val + 1)
    a b (one_le_ceil_exp P) ha' (fun j k => rationalHeightLE_ceil_exp (hb j k))
  refine ⟨q, fun j k => ?_⟩
  have hceil : (⌈Real.exp P⌉₊ : ℝ) ≤ Real.exp (((p + 4) ^ 2 + 2) ^ 63 + 3) := by
    simpa only [P, add_assoc, show (2 : ℝ) + 1 = 3 by norm_num] using ceil_exp_le_exp_add_one hP
  exact ⟨rationalLogHeight_le_of_height (hq j k).1 hceil,
    rationalLogHeight_le_of_height (hq j k).2.1 hceil,
    rationalLogHeight_le_of_height (hq j k).2.2 hceil⟩

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open Module

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound)

theorem exists_weighted_model_of_bases (c : σ → ℕ)
    (b : Basis (Fin (finrank ℚ (M.filtration.weightedSubalgebra c))) ℚ
      (M.filtration.weightedSubalgebra c))
    {H : ℕ} (hH : 1 ≤ H)
    (hb : ∀ i k, RationalHeightLE (D.basis.repr (b i : L) k) H)
    (hlayers : ∀ n, 1 ≤ n →
      ∃ a : Basis (Fin (finrank ℚ (M.filtration.weightedLayer c n))) ℚ
        (M.filtration.weightedLayer c n),
        ∀ i k, RationalHeightLE (D.basis.repr (a i : L) k) H)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants D.basis i j k) H)
    {p : ℝ} (hp : 0 ≤ p) (hd : (d : ℝ) ≤ p) (hHp : (H : ℝ) ≤ Real.exp p)
    (hgrid : (D.grid : ℝ) ≤ Real.exp p) :
    ∃ E : RationalFilteredNilmanifold (M.filtration.weightedSubalgebra c)
        (multidegreeWeight c bound) (finrank ℚ (M.filtration.weightedSubalgebra c)),
      E.filtration = M.filtration.weightedFiltration c ∧ E.basis = b ∧
      E.lattice = D.lattice.comap
        (NilpotentLieBCHGroup.mapOfSteps (M.filtration.weightedSubalgebra c).incl) ∧
      E.GeometryComplexityLE ((p + 2) ^ 11) := by
  classical
  let K := M.filtration.weightedSubalgebra c
  let F := M.filtration.weightedFiltration c
  have hr : (finrank ℚ K : ℝ) ≤ p :=
    (Nat.cast_le.mpr (lie_subalgebra_finrank_le D.basis K)).trans
      (by simpa only [Fintype.card_fin] using hd)
  have hd' : (Fintype.card (Fin d) : ℝ) ≤ p := by simpa only [Fintype.card_fin] using hd
  have hr' : (Fintype.card (Fin (finrank ℚ K)) : ℝ) ≤ p := by
    simpa only [Fintype.card_fin] using hr
  have hmatrix : ∀ i j, RationalHeightLE (LinearMap.toMatrix b D.basis K.incl.toLinearMap i j) H := by
    intro i j
    rw [LinearMap.toMatrix_apply]
    change RationalHeightLE (D.basis.repr (b j : L) i) H
    exact hb j i
  obtain ⟨N, hN, hNb, hin, hout⟩ := exists_bchSubgroup_comap_grid_of_steps
    (hM := F.lowerCentralSeries_eq_bot) b D.basis K.incl
    (fun _ _ h => Subtype.ext h) D.lattice hH D.grid_pos hmatrix D.inner_grid D.outer_grid
    hp hd' hr' hHp hgrid
  obtain ⟨_, _, _, hbracket⟩ := exists_bounded_lie_embedding_retraction b D.basis K.incl
    (fun _ _ h => Subtype.ext h) hH hc hmatrix
  have hbracketBudget := rationalLieStructureHeight_inverse_budget d (finrank ℚ K) H hp hd hr hHp
  have hLayer : ∀ i : Fin (multidegreeWeight c bound + 1),
      ∃ a : Basis (Fin (finrank ℚ (F.layer (i.val + 1)))) ℚ (F.layer (i.val + 1)),
        ∀ j k, rationalLogHeight (b.repr (a j : K) k) ≤ (p + 2) ^ 8 := by
    intro i
    obtain ⟨a, ha⟩ := hlayers (i.val + 1) (Nat.le_add_left 1 _)
    exact M.filtration.exists_weighted_layer_coordinate_basis c D.basis b (i.val + 1)
      (Nat.le_add_left 1 _) a hH hb ha hp hd' hr' hHp
  choose a ha using hLayer
  let E : RationalFilteredNilmanifold K (multidegreeWeight c bound) (finrank ℚ K) :=
    { filtration := F
      basis := b
      layerBasis := a
      lattice := D.lattice.comap (NilpotentLieBCHGroup.mapOfSteps K.incl)
      grid := N
      grid_pos := hN
      inner_grid := hin
      outer_grid := hout }
  have hp1 : 1 ≤ p + 2 := by linarith
  have h9 : (p + 2) ^ 9 ≤ (p + 2) ^ 11 := pow_le_pow_right₀ hp1 (by decide)
  have h8 : (p + 2) ^ 8 ≤ (p + 2) ^ 11 := pow_le_pow_right₀ hp1 (by decide)
  refine ⟨E, rfl, rfl, rfl, hr.trans (le_power_budget hp (by decide)),
    hNb.trans (Real.exp_le_exp.mpr h9), ?_, ?_⟩
  · intro i j k
    apply rationalLogHeight_le_of_height (hbracket i j k)
    simpa only [Fintype.card_fin] using hbracketBudget
  · intro i j k
    exact (ha i j k).trans h8

theorem exists_weighted_model (c : σ → ℕ) {p : ℝ} (hM : M.ComplexityLE p) :
    ∃ E : RationalFilteredNilmanifold (M.filtration.weightedSubalgebra c)
        (multidegreeWeight c bound) (finrank ℚ (M.filtration.weightedSubalgebra c)),
      E.filtration = M.filtration.weightedFiltration c ∧
      E.lattice = D.lattice.comap
        (NilpotentLieBCHGroup.mapOfSteps (M.filtration.weightedSubalgebra c).incl) ∧
      E.GeometryComplexityLE ((p + 3) ^ 11) ∧
      ∀ i k, rationalLogHeight (D.basis.repr (E.basis i : L) k) ≤ p + 1 := by
  have hp : 0 ≤ p := (Nat.cast_nonneg d).trans hM.1.1
  let H := ⌈Real.exp p⌉₊
  have hH : 1 ≤ H := one_le_ceil_exp p
  have hHp : (H : ℝ) ≤ Real.exp (p + 1) := ceil_exp_le_exp_add_one hp
  have hheight : ∀ a i k, RationalHeightLE (D.basis.repr (M.basis a i : L) k) H :=
    fun a i k => rationalHeightLE_ceil_exp (hM.2 a i k)
  obtain ⟨b, hb⟩ := M.exists_weighted_layer_basis c 1 hheight
  obtain ⟨E, hEF, hEb, hElattice, hEgeom⟩ := M.exists_weighted_model_of_bases c b hH hb
    (fun n _ => M.exists_weighted_layer_basis c n hheight)
    (fun i j k => rationalHeightLE_ceil_exp (hM.1.2.2.1 i j k))
    (by linarith : 0 ≤ p + 1) (hM.1.1.trans (by linarith)) hHp
    (hM.1.2.1.trans (Real.exp_le_exp.mpr (by linarith)))
  refine ⟨E, hEF, hElattice, ?_, ?_⟩
  · convert hEgeom using 1
    ring
  · intro i k
    rw [hEb]
    exact rationalLogHeight_le_of_height (hb i k) hHp

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open Module

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound)

noncomputable def additiveTripleLattice (i : σ) (hi : bound i ≤ 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1) :
    Subgroup (M.filtration.additiveTripleFiltration i hi c hc).Group :=
  (pi (fun _ : Fin 3 => D)).lattice.comap
    (NilpotentLieBCHGroup.mapOfSteps (M.filtration.additiveTripleToPi i hi c hc))

theorem additiveTripleLattice_mem (i : σ) (hi : bound i ≤ 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1)
    (x : (M.filtration.additiveTripleFiltration i hi c hc).Group) :
    x ∈ M.additiveTripleLattice i hi c hc ↔
      (⟨x.coord.val.1⟩ : D.filtration.Group) ∈ D.lattice ∧
      (⟨x.coord.val.2.1⟩ : D.filtration.Group) ∈ D.lattice ∧
      (⟨x.coord.val.2.2⟩ : D.filtration.Group) ∈ D.lattice := by
  change (NilpotentLieBCHGroup.mapOfSteps (M.filtration.additiveTripleToPi i hi c hc) x) ∈
    piBCHSubgroup (fun _ : Fin 3 => D.filtration) (fun _ : Fin 3 => D.lattice) ↔ _
  rw [mem_piBCHSubgroup]
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2⟩
  · intro h j
    fin_cases j
    · exact h.1
    · exact h.2.1
    · exact h.2.2

theorem exists_additiveTriple_filtration_basis_logHeight (i : σ) (hi : bound i = 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1) (n : Fin (s + 1))
    {p : ℝ} (hM : M.ComplexityLE p) :
    ∃ a : Basis (Fin (finrank ℚ
        ((M.filtration.additiveTripleFiltration i hi.le c hc).layer (n.val + 1)))) ℚ
        ((M.filtration.additiveTripleFiltration i hi.le c hc).layer (n.val + 1)),
      ∀ j k, rationalLogHeight ((pi (fun _ : Fin 3 => D)).basis.repr
        (M.filtration.additiveTripleToPi i hi.le c hc (a j)) k) ≤
          ((p + 4) ^ 2 + 2) ^ 63 + 3 := by
  obtain ⟨q, hq⟩ := M.exists_additiveTriple_layer_basis_logHeight i hi.ge c n hM
  let e := M.filtration.additiveTripleFiltrationLayerEquiv i hi.le c hc
    (n.val + 1) (Nat.le_add_left 1 _)
  let a := (q.map e.symm).reindex (finCongr e.finrank_eq.symm)
  have hval (j) : ((a j : M.filtration.additiveTripleSubalgebra i hi.le c hc) : L × L × L) =
      (q ((finCongr e.finrank_eq.symm).symm j)).val := by
    simp only [a, Basis.reindex_apply, Basis.map_apply, e,
      MultidegreeLieFiltration.additiveTripleFiltrationLayerEquiv]
    rfl
  refine ⟨a, fun j k => ?_⟩
  change rationalLogHeight ((pi (fun _ : Fin 3 => D)).basis.repr
    (tripleToPi ((a j : M.filtration.additiveTripleSubalgebra i hi.le c hc) : L × L × L)) k) ≤ _
  rw [hval]
  exact D.triple_product_basis_logHeight _ (hq _) k

noncomputable def additiveTripleGeometryBudget (p : ℝ) : ℝ :=
  ((p + 6) ^ 2 + ((p + 4) ^ 2 + 2) ^ 63 + 6) ^ 11

theorem exists_additiveTriple_model (i : σ) (hi : bound i = 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1) {p : ℝ} (hM : M.ComplexityLE p) :
    ∃ E : RationalFilteredNilmanifold (M.filtration.additiveTripleSubalgebra i hi.le c hc) s
        (finrank ℚ (M.filtration.additiveTripleSubalgebra i hi.le c hc)),
      E.filtration = M.filtration.additiveTripleFiltration i hi.le c hc ∧
      E.lattice = M.additiveTripleLattice i hi.le c hc ∧
      E.GeometryComplexityLE (additiveTripleGeometryBudget p) ∧
      finrank ℚ (M.filtration.additiveTripleSubalgebra i hi.le c hc) ≤ 3 * d ∧
      ∀ j k, rationalLogHeight (D.basis.repr (E.basis j).val.1 k) ≤ ((p + 4) ^ 2 + 2) ^ 63 + 3 ∧
        rationalLogHeight (D.basis.repr (E.basis j).val.2.1 k) ≤ ((p + 4) ^ 2 + 2) ^ 63 + 3 ∧
        rationalLogHeight (D.basis.repr (E.basis j).val.2.2 k) ≤ ((p + 4) ^ 2 + 2) ^ 63 + 3 := by
  let P := pi (fun _ : Fin 3 => D)
  let K := M.filtration.additiveTripleSubalgebra i hi.le c hc
  let F := M.filtration.additiveTripleFiltration i hi.le c hc
  let φ := M.filtration.additiveTripleToPi i hi.le c hc
  let C := ((p + 4) ^ 2 + 2) ^ 63
  let q := (p + 6) ^ 2 + C + 3
  have hp : 0 ≤ p := (Nat.cast_nonneg d).trans hM.1.1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hCq : C + 3 ≤ q := by
    have h : C + 3 ≤ (p + 6) ^ 2 + (C + 3) := le_add_of_nonneg_left (sq_nonneg (p + 6))
    simpa only [q, add_assoc] using h
  have hP : P.GeometryComplexityLE q := by
    have hh := pi_geometry (fun _ : Fin 3 => D) (by linarith : 0 ≤ p + 3)
      (by simpa using (show (3 : ℝ) ≤ p + 3 by linarith))
      (fun _ => hM.1.mono D (by linarith : p ≤ p + 3))
    apply hh.mono P
    have hsq : (p + 3 + 2) ^ 2 ≤ (p + 6) ^ 2 := by nlinarith only [hp]
    exact hsq.trans ((le_add_of_nonneg_right hC).trans (le_add_of_nonneg_right (by norm_num)))
  obtain ⟨b, hb⟩ := M.exists_additiveTriple_layer_basis_logHeight i hi.ge c
    (⟨0, Nat.succ_pos s⟩ : Fin (s + 1)) hM
  let bK : Basis (Fin (finrank ℚ K)) ℚ K := b
  have hb' (j) (k) : rationalLogHeight (P.basis.repr (φ (bK j)) k) ≤ q :=
    (D.triple_product_basis_logHeight _ (hb j) k).trans hCq
  have hlayers (n : Fin (s + 1)) :
      ∃ a : Basis (Fin (finrank ℚ (F.layer (n.val + 1)))) ℚ (F.layer (n.val + 1)),
        ∀ j k, rationalLogHeight (P.basis.repr (φ (a j)) k) ≤ q := by
    obtain ⟨a, ha⟩ := M.exists_additiveTriple_filtration_basis_logHeight i hi c hc n hM
    exact ⟨a, fun j k => (ha j k).trans hCq⟩
  have hφ := M.filtration.additiveTripleToPi_injective i hi.le c hc
  obtain ⟨E, hEF, hEb, hEL, hE⟩ := P.exists_model_of_embedding_logHeight F bK φ hφ hP hb' hlayers
  have hdim : finrank ℚ K ≤ 3 * d := by
    have hh := P.embedding_basis_card_le bK φ hφ
    simpa only [Fintype.card_sigma, Fintype.card_fin, Finset.sum_const,
      Finset.card_univ, smul_eq_mul] using hh
  refine ⟨E, hEF, hEL, ?_, hdim, ?_⟩
  · simpa only [q, C, additiveTripleGeometryBudget, add_assoc, show (3 : ℝ) + 3 = 6 by norm_num] using hE
  · intro j k
    rw [hEb]
    exact hb j k

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

theorem exists_common_refiltered_factorization (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι J L : Type*} [Fintype σ] [Fintype ι] [Fintype J]
      [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (w : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ w i}))
      (eta : J → L →ₗ[ℚ] ℚ) (p : ℝ), 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p → (Fintype.card J : ℝ) ≤ p →
      (∀ i j k, rationalLogHeight (b.repr ⁅b i, b j⁆ k) ≤ p) →
      ∀ T : σ → ℝ, (∀ i, Real.exp ((p + 2) ^ C) ≤ T i) →
      ∀ g : (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group,
      (∀ j, F.ControlledSymbolFactorization b w hF (eta j) T
        (F.realPolynomialSymbolHom b w hF (fun _ => 1) g) p) →
      ∃ (W : LieSubalgebra ℚ F.AssociatedGraded) (v : Fin (Fintype.card ι) → F.AssociatedGraded)
        (m : ℕ) (e₀ p₀ r₀ : (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group),
        Submodule.span ℚ (Set.range v) = W.toSubmodule ∧
        BasisGradedSubmodule (F.associatedGradedBasis b w hF) w W.toSubmodule ∧
        (∀ i k, rationalLogHeight ((F.associatedGradedBasis b w hF).repr (v i) k) ≤
          ((p + 2) ^ 2 + 2) ^ 63 + 1) ∧
        (∀ j x, x ∈ F.realGradedRefiltrationLayer W s → realifyFunctional (eta j) x = 0) ∧
        0 < m ∧ (m : ℝ) ≤ Real.exp ((p + 2) ^ C) ∧ e₀ * p₀ * r₀ = g ∧
        (∀ t : σ → ℝ, eval₂ t (F.realGradedSymbolPolynomial b w hF (fun _ => 1)
          (F.realPolynomialSymbolHom b w hF (fun _ => 1) p₀).coord) ∈ realificationLieSubalgebra W) ∧
        (∀ α i, |(b.baseChange ℝ).repr
          (coefficients (e₀.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α) i| ≤
            Real.exp ((p + 2) ^ C) / monomialScale T α) ∧
        ((fun z : (σ →₀ ℕ) × ι => (b.baseChange ℝ).repr
          (coefficients (r₀.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) z.1) z.2) ∈ realDenominatorGrid m) ∧
        coefficients (e₀.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 ∧
        coefficients (r₀.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 ∧
        coefficients (p₀.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 =
          coefficients (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 ∧
        (coefficients (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 →
          ∀ t : σ → ℝ, eval₂ t (p₀.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) ∈
            realificationLieSubalgebra (F.gradedRefiltrationSubalgebra W)) := by
  obtain ⟨C, hC, hcommon⟩ := exists_common_polynomial_step_drop_factors s
  refine ⟨C, hC, ?_⟩
  intro σ ι J L _ _ _ _ _ F b w hF eta p hp hι hσ hJ hstructure T hT g hfactor
  obtain ⟨U, v, m, e₀, p₀, r₀, hv, hU, hheight, hfreq, hm, hmp, hepr,
      hmid, he, hr, he0, hr0, hp0⟩ :=
    hcommon F b w hF eta p hp hι hσ hJ hstructure T hT g hfactor
  let W := ⨅ j, U j
  obtain ⟨v₀, hv₀, hheight₀⟩ := exists_intersection_spanning_logHeight
    (F.associatedGradedBasis b w hF) U v hv hp hι hι hJ hheight
  have hW : BasisGradedSubmodule (F.associatedGradedBasis b w hF) w W.toSubmodule := by
    intro k x hx
    apply (lieSubalgebra_mem_iInf U _).mpr
    intro j
    exact hU j k x ((lieSubalgebra_mem_iInf U x).mp hx j)
  refine ⟨W, v₀, m, e₀, p₀, r₀, hv₀, hW, hheight₀, ?_, hm, hmp, hepr,
    hmid, he, hr, he0, hr0, hp0, ?_⟩
  · intro j
    exact F.real_frequency_zero_on_refiltered_top b w hF W (eta j) (hfreq j)
  · intro hzero
    exact F.pointwise_refiltered_values_mem b w hF (fun _ => 1) W (fun _ => Nat.zero_lt_one)
      p₀.coord (hp0.trans hzero) hmid

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PrescribedFastPolynomialFactorization
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (w : σ → ℕ)

noncomputable def realPolynomialSymbolQuotientLinear :
    F.realification.PolynomialSymbol w →ₗ[ℚ] F.RealPolynomialSymbol w :=
  (F.realification.shiftedAdaptedIdeal w).toSubmodule.liftQ
    (F.realPolynomialSymbolMap b ω hlayers w).toLinearMap (by
      intro p hp
      apply (F.realPolynomialSymbolMap_eq_zero_iff b ω hlayers w p).mpr
      exact (F.realification.polynomialSymbolMap_eq_zero_iff w p).mpr hp)

@[simp] theorem realPolynomialSymbolQuotientLinear_map
    (p : F.realification.adaptedLieSubalgebra w) :
    F.realPolynomialSymbolQuotientLinear b ω hlayers w
      (F.realification.polynomialSymbolMap w p) = F.realPolynomialSymbolMap b ω hlayers w p := rfl

noncomputable def realPolynomialSymbolQuotientHom :
    F.realification.PolynomialSymbol w →ₗ⁅ℚ⁆ F.RealPolynomialSymbol w where
  toLinearMap := F.realPolynomialSymbolQuotientLinear b ω hlayers w
  map_lie' {x y} := by
    obtain ⟨p, rfl⟩ := F.realification.polynomialSymbolMap_surjective w x
    obtain ⟨q, rfl⟩ := F.realification.polynomialSymbolMap_surjective w y
    change F.realPolynomialSymbolQuotientLinear b ω hlayers w
      ⁅F.realification.polynomialSymbolMap w p, F.realification.polynomialSymbolMap w q⁆ = _
    rw [← LieHom.map_lie, F.realPolynomialSymbolQuotientLinear_map]
    exact (F.realPolynomialSymbolMap b ω hlayers w).map_lie p q

theorem realPolynomialSymbolQuotientHom_bijective :
    Function.Bijective (F.realPolynomialSymbolQuotientHom b ω hlayers w) := by
  constructor
  · intro x y hxy
    obtain ⟨p, rfl⟩ := F.realification.polynomialSymbolMap_surjective w x
    obtain ⟨q, rfl⟩ := F.realification.polynomialSymbolMap_surjective w y
    apply (F.realSymbolOfPolynomial_eq_iff_symbolMap_eq b ω hlayers w p q).mp
    exact hxy
  · intro x
    obtain ⟨p, hp⟩ := F.realPolynomialSymbolMap_surjective b ω hlayers w x
    exact ⟨F.realification.polynomialSymbolMap w p, hp⟩

noncomputable def realPolynomialSymbolQuotientEquiv :
    F.realification.PolynomialSymbol w ≃ₗ⁅ℚ⁆ F.RealPolynomialSymbol w :=
  LieEquiv.ofBijective (F.realPolynomialSymbolQuotientHom b ω hlayers w)
    (F.realPolynomialSymbolQuotientHom_bijective b ω hlayers w)

@[simp] theorem realPolynomialSymbolQuotientEquiv_map
    (p : F.realification.adaptedLieSubalgebra w) :
    F.realPolynomialSymbolQuotientEquiv b ω hlayers w
      (F.realification.polynomialSymbolMap w p) = F.realPolynomialSymbolMap b ω hlayers w p := rfl

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

theorem exists_bounded_polynomial_normalization (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (w : σ → ℕ) (Γ : Subgroup F.Group) (l H : ℕ) (p : ℝ),
      0 < l → scaledIntegerGrid l ⊆ bchSubgroupCoordinates b Γ →
      (∀ i j k, RationalHeightLE (lieStructureConstants b i j k) H) →
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      ∀ g : (F.realification.adaptedPolynomialFiltration w).Group,
      ∃ (r γ : F.realification.Group) (q : (F.realification.adaptedPolynomialFiltration w).Group),
        (∀ i, |(b.baseChange ℝ).repr r.coord i| ≤ Real.exp ((p + C) ^ C)) ∧
        γ ∈ Γ.map NilpotentLieBCHGroup.realificationHom ∧
        F.realification.adaptedConstantGroupHom w r * q *
          F.realification.adaptedConstantGroupHom w γ = g ∧
        coefficients (q.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 ∧
        F.realPolynomialSymbolHom b ω hlayers w q = F.realPolynomialSymbolHom b ω hlayers w g := by
  obtain ⟨C, hC, hrep⟩ := exists_realification_representatives_exp_bound s
  refine ⟨C, hC, ?_⟩
  intro σ ι L _ _ _ _ _ _ F b ω hlayers w Γ l H p hl hinner hb hp hd hH hlp g
  obtain ⟨r, hr, γ, hγ, hconst⟩ := hrep b F.lowerCentralSeries_eq_bot Γ l H p hl hinner hb hp hd hH hlp
    (F.realification.adaptedPolynomialConstantHom w g)
  obtain ⟨q, hfactor, hzero, hsymbol⟩ := F.realification.exists_constant_normalized_polynomial w g r γ hconst
  refine ⟨r, γ, q, hr, hγ, hfactor, hzero, ?_⟩
  apply NilpotentLieBCHGroup.ext
  exact congrArg (F.realPolynomialSymbolQuotientEquiv b ω hlayers w)
    (congrArg NilpotentLieBCHGroup.coord hsymbol)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

open Module NilpotentLieFiltration VectorPolynomial
open scoped TensorProduct

theorem exists_native_polynomial_normalization (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) (weight : Fin d → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ weight i}))
      (w : σ → ℕ) (p : ℝ), 0 ≤ p → D.GeometryComplexityLE p →
      ∀ g : (D.filtration.realification.adaptedPolynomialFiltration w).Group,
      ∃ (a κ : D.RealGroup) (q : (D.filtration.realification.adaptedPolynomialFiltration w).Group),
        (∀ i, |(D.basis.baseChange ℝ).repr a.coord i| ≤ Real.exp ((p + C) ^ C)) ∧
        κ ∈ D.realLattice ∧
        D.filtration.realification.adaptedConstantGroupHom w a * q *
          D.filtration.realification.adaptedConstantGroupHom w κ = g ∧
        coefficients (q.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 ∧
        D.filtration.realPolynomialSymbolHom D.basis weight hF w q =
          D.filtration.realPolynomialSymbolHom D.basis weight hF w g := by
  obtain ⟨c, _, hnormalize⟩ := exists_bounded_polynomial_normalization s
  let P : Polynomial ℕ := (Polynomial.X + 1 + Polynomial.C c) ^ c
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ d _ _ _ D weight hF w p hp hD g
  have hbound : (p + 1 + c) ^ c ≤ (p + C) ^ C := by
    simpa [P, Polynomial.eval₂_pow] using hbudget p hp
  obtain ⟨a, κ, q, ha, hκ, hfactor, hzero, hsymbol⟩ :=
    hnormalize D.filtration D.basis weight hF w D.lattice D.grid ⌈Real.exp p⌉₊ (p + 1)
      D.grid_pos D.inner_grid
      (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k)) (by linarith)
      (by simpa only [Fintype.card_fin] using hD.1.trans (by linarith : p ≤ p + 1))
      (ceil_exp_le_exp_add_one hp) (hD.2.1.trans (Real.exp_le_exp.mpr (by linarith))) g
  exact ⟨a, κ, q, fun i => (ha i).trans (Real.exp_le_exp.mpr hbound), hκ,
    hfactor, hzero, hsymbol⟩

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι κ L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s : ℕ}
    (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M s)
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (c : Basis κ ℚ M) (τ : κ → ℕ)
    (hG : ∀ j, G.layer j = Submodule.span ℚ (c '' {i | j ≤ τ i}))
    (w : σ → ℕ)

theorem realPolynomialSymbolQuotientEquiv_natural
    (x : F.realification.PolynomialSymbol w) :
    G.realPolynomialSymbolQuotientEquiv c τ hG w
      (F.realification.filteredPolynomialSymbolMap G.realification
        (realLieHomToRat (realificationLieHom φ))
        (F.realificationLieHom_mem_layer G φ hφ) w x) =
      (F.filteredPolynomialSymbolMap G φ hφ w).toLinearMap.baseChange ℝ
        (F.realPolynomialSymbolQuotientEquiv b ω hF w x) := by
  obtain ⟨p, rfl⟩ := F.realification.polynomialSymbolMap_surjective w x
  exact (F.realFilteredPolynomialSymbolMap_polynomial G φ hφ b ω hF c τ hG w p).symm

theorem exists_real_polynomial_lift_with_symbol
    (hsurj : ∀ j, ∀ y ∈ G.layer j, ∃ x ∈ F.layer j, φ x = y)
    (x : F.RealPolynomialSymbol w) (q : G.realification.adaptedLieSubalgebra w)
    (hcompat : (F.filteredPolynomialSymbolMap G φ hφ w).toLinearMap.baseChange ℝ x =
      G.realPolynomialSymbolMap c τ hG w q) :
    ∃ p : F.realification.adaptedLieSubalgebra w,
      F.realPolynomialSymbolMap b ω hF w p = x ∧
      F.realification.filteredPolynomialMap G.realification
        (realLieHomToRat (realificationLieHom φ))
        (F.realificationLieHom_mem_layer G φ hφ) w p = q := by
  let e := F.realPolynomialSymbolQuotientEquiv b ω hF w
  have hc : F.realification.filteredPolynomialSymbolMap G.realification
      (realLieHomToRat (realificationLieHom φ))
      (F.realificationLieHom_mem_layer G φ hφ) w (e.symm x) =
        G.realification.polynomialSymbolMap w q := by
    apply (G.realPolynomialSymbolQuotientEquiv c τ hG w).injective
    calc
      _ = (F.filteredPolynomialSymbolMap G φ hφ w).toLinearMap.baseChange ℝ
          (e (e.symm x)) :=
        F.realPolynomialSymbolQuotientEquiv_natural G φ hφ b ω hF c τ hG w _
      _ = (F.filteredPolynomialSymbolMap G φ hφ w).toLinearMap.baseChange ℝ x := by
        rw [e.apply_symm_apply]
      _ = _ := hcompat
  obtain ⟨p, hp, hq⟩ := F.realification.exists_polynomial_lift_with_symbol G.realification
    (realLieHomToRat (realificationLieHom φ)) (F.realificationLieHom_mem_layer G φ hφ) w
    (F.realificationLieHom_layer_surjective G φ hφ hsurj) (e.symm x) q hc
  refine ⟨p, ?_, hq⟩
  have he := congrArg e hp
  exact he.trans (e.apply_symm_apply x)

theorem exists_real_polynomial_group_lift_with_symbol
    (hsurj : ∀ j, ∀ y ∈ G.layer j, ∃ x ∈ F.layer j, φ x = y)
    (x : F.RealPolynomialSymbolGroup w)
    (q : (G.realification.adaptedPolynomialFiltration w).Group)
    (hcompat : (F.filteredPolynomialSymbolMap G φ hφ w).toLinearMap.baseChange ℝ x.coord =
      (G.realPolynomialSymbolHom c τ hG w q).coord) :
    ∃ p : (F.realification.adaptedPolynomialFiltration w).Group,
      F.realPolynomialSymbolHom b ω hF w p = x ∧
      F.realPolynomialGroupMap G φ hφ w p = q := by
  obtain ⟨p, hp, hq⟩ := F.exists_real_polynomial_lift_with_symbol G φ hφ b ω hF c τ hG w
    hsurj x.coord q.coord hcompat
  exact ⟨⟨p⟩, NilpotentLieBCHGroup.ext hp, NilpotentLieBCHGroup.ext hq⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι κ L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s : ℕ}
    (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M s)
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (c : Basis κ ℚ M) (τ : κ → ℕ)
    (hG : ∀ j, G.layer j = Submodule.span ℚ (c '' {i | j ≤ τ i}))
    (w : σ → ℕ)

theorem exists_prescribed_marked_polynomial_factorization
    (hsurj : ∀ j, ∀ y ∈ G.layer j, ∃ x ∈ F.layer j, φ x = y)
    (g : (F.realification.adaptedPolynomialFiltration w).Group)
    (E P R : F.RealPolynomialSymbolGroup w)
    (hprod : E * P * R = F.realPolynomialSymbolHom b ω hF w g)
    (EF RF : (G.realification.adaptedPolynomialFiltration w).Group)
    (hE : (F.filteredPolynomialSymbolMap G φ hφ w).toLinearMap.baseChange ℝ E.coord =
      (G.realPolynomialSymbolHom c τ hG w EF).coord)
    (hR : (F.filteredPolynomialSymbolMap G φ hφ w).toLinearMap.baseChange ℝ R.coord =
      (G.realPolynomialSymbolHom c τ hG w RF).coord) :
    ∃ e p r : (F.realification.adaptedPolynomialFiltration w).Group,
      e * p * r = g ∧
      F.realPolynomialSymbolHom b ω hF w e = E ∧
      F.realPolynomialSymbolHom b ω hF w p = P ∧
      F.realPolynomialSymbolHom b ω hF w r = R ∧
      F.realPolynomialGroupMap G φ hφ w e = EF ∧
      F.realPolynomialGroupMap G φ hφ w r = RF ∧
      F.realPolynomialGroupMap G φ hφ w p =
        EF⁻¹ * F.realPolynomialGroupMap G φ hφ w g * RF⁻¹ := by
  obtain ⟨e, he, heF⟩ := F.exists_real_polynomial_group_lift_with_symbol G φ hφ
    b ω hF c τ hG w hsurj E EF hE
  obtain ⟨r, hr, hrF⟩ := F.exists_real_polynomial_group_lift_with_symbol G φ hφ
    b ω hF c τ hG w hsurj R RF hR
  refine ⟨e, e⁻¹ * g * r⁻¹, r, by group, he, ?_, hr, heF, hrF, ?_⟩
  · rw [map_mul, map_mul, map_inv, map_inv, he, hr, ← hprod]
    group
  · rw [map_mul, map_mul, map_inv, map_inv, heF, hrF]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {σ ι κ L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s : ℕ}
    (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M s)
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)
    (w : σ → ℕ)

noncomputable def realFilteredSymbolGroupMap :
    F.RealPolynomialSymbolGroup w →* G.RealPolynomialSymbolGroup w :=
  NilpotentLieBCHGroup.realificationMap
    (hnil := F.polynomialSymbol_lowerCentralSeries_eq_bot w)
    (hM := G.polynomialSymbol_lowerCentralSeries_eq_bot w)
    (F.filteredPolynomialSymbolMap G φ hφ w)

theorem exists_prescribed_fast_polynomial_factorization
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (c : Basis κ ℚ M) (τ : κ → ℕ)
    (hG : ∀ j, G.layer j = Submodule.span ℚ (c '' {i | j ≤ τ i}))
    (hsurj : ∀ j, ∀ y ∈ G.layer j, ∃ x ∈ F.layer j, φ x = y)
    (U : LieSubalgebra ℚ (F.PolynomialSymbol w))
    (g : (F.realification.adaptedPolynomialFiltration w).Group)
    (E P R : F.RealPolynomialSymbolGroup w)
    (hprod : E * P * R = F.realPolynomialSymbolHom b ω hF w g)
    (hP : P.coord ∈ realificationLieSubalgebra U)
    (EF RF : (G.realification.adaptedPolynomialFiltration w).Group)
    (hleft : ((F.realFilteredSymbolGroupMap G φ hφ w E)⁻¹ *
      G.realPolynomialSymbolHom c τ hG w EF).coord ∈
        realificationLieSubalgebra (U.map (F.filteredPolynomialSymbolMap G φ hφ w)))
    (hright : (G.realPolynomialSymbolHom c τ hG w RF *
      (F.realFilteredSymbolGroupMap G φ hφ w R)⁻¹).coord ∈
        realificationLieSubalgebra (U.map (F.filteredPolynomialSymbolMap G φ hφ w))) :
    ∃ e p r : (F.realification.adaptedPolynomialFiltration w).Group,
      e * p * r = g ∧
      (F.realPolynomialSymbolHom b ω hF w p).coord ∈ realificationLieSubalgebra U ∧
      F.realPolynomialGroupMap G φ hφ w e = EF ∧
      F.realPolynomialGroupMap G φ hφ w r = RF ∧
      F.realPolynomialGroupMap G φ hφ w p =
        EF⁻¹ * F.realPolynomialGroupMap G φ hφ w g * RF⁻¹ := by
  obtain ⟨A, D, _, _, hprod', hfast, hEF, hRF⟩ :=
    NilpotentLieBCHGroup.exists_real_prescribed_image_factors
      (hL := F.polynomialSymbol_lowerCentralSeries_eq_bot w)
      (hM := G.polynomialSymbol_lowerCentralSeries_eq_bot w)
      (F.filteredPolynomialSymbolMap G φ hφ w) U E P R
      (G.realPolynomialSymbolHom c τ hG w EF)
      (G.realPolynomialSymbolHom c τ hG w RF) hP hleft hright
  have hE : (F.filteredPolynomialSymbolMap G φ hφ w).toLinearMap.baseChange ℝ
      (E * A).coord = (G.realPolynomialSymbolHom c τ hG w EF).coord :=
    congrArg NilpotentLieBCHGroup.coord hEF
  have hR : (F.filteredPolynomialSymbolMap G φ hφ w).toLinearMap.baseChange ℝ
      (D * R).coord = (G.realPolynomialSymbolHom c τ hG w RF).coord :=
    congrArg NilpotentLieBCHGroup.coord hRF
  obtain ⟨e, p, r, hepr, _, hp, _, heF, hrF, hpF⟩ :=
    F.exists_prescribed_marked_polynomial_factorization G φ hφ b ω hF c τ hG w
      hsurj g (E * A) (A⁻¹ * P * D⁻¹) (D * R) (hprod'.trans hprod) EF RF hE hR
  refine ⟨e, p, r, hepr, ?_, heF, hrF, hpF⟩
  rw [hp]
  exact hfast

end Erdos3.NilpotentLieFiltration

end

end OAI
end

