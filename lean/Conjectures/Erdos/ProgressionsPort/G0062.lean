import Conjectures.Erdos.ProgressionsPort.G0057
import Conjectures.Erdos.ProgressionsPort.G0058
import Conjectures.Erdos.ProgressionsPort.G0059

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Polynomial.RealSquarePolynomialFactors
noncomputable section
namespace OAI

section

namespace Erdos3

open Module VectorPolynomial
open scoped TensorProduct

namespace NilpotentLieFiltration

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem realifiedSquarePolynomial_fst
    (p : VectorPolynomial σ ℚ F.realification.squareLieSubalgebra) :
    VectorPolynomial.map ((realificationLieHom F.squareFst).toLinearMap.restrictScalars ℚ)
      (VectorPolynomial.map F.realifiedSquareEquiv.symm.toLinearMap p) =
        VectorPolynomial.map F.realification.squareFst.toLinearMap p := by
  apply coefficients.injective
  ext α
  simp only [coefficients_map, LinearMap.restrictScalars_apply, LinearEquiv.coe_coe]
  have h := F.realifiedSquareEquiv_fst (F.realifiedSquareEquiv.symm (coefficients p α))
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

theorem realifiedSquarePolynomial_snd
    (p : VectorPolynomial σ ℚ F.realification.squareLieSubalgebra) :
    VectorPolynomial.map ((realificationLieHom F.squareSnd).toLinearMap.restrictScalars ℚ)
      (VectorPolynomial.map F.realifiedSquareEquiv.symm.toLinearMap p) =
        VectorPolynomial.map F.realification.squareSnd.toLinearMap p := by
  apply coefficients.injective
  ext α
  simp only [coefficients_map, LinearMap.restrictScalars_apply, LinearEquiv.coe_coe]
  have h := F.realifiedSquareEquiv_snd (F.realifiedSquareEquiv.symm (coefficients p α))
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

theorem realifiedSquarePolynomial_adapted (w : σ → ℕ)
    (p : VectorPolynomial σ ℚ F.realification.squareLieSubalgebra)
    (hp : F.realification.squareFiltration.Adapted w p) :
    F.squareFiltration.realification.Adapted w
      (VectorPolynomial.map F.realifiedSquareEquiv.symm.toLinearMap p) :=
  F.realification.squareFiltration.adapted_map F.squareFiltration.realification
    F.realifiedSquareEquiv.symm.toLinearMap
    (fun j x hx => (F.realifiedSquareEquiv_symm_mem_layer j x).mpr hx) w hp

end NilpotentLieFiltration

theorem exists_bounded_realified_square_polynomial (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) (p : ℝ),
      0 ≤ p → D.GeometryComplexityLE p → ∀ (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ (h : σ → ℚ) (f : D.filtration.realification.PolynomialOrbit w),
      ∃ ε γ : D.RealGroup, γ ∈ D.realLattice ∧
        (∀ i, |(D.basis.baseChange ℝ).repr ε.coord i| ≤ Real.exp ((p + 1 + C) ^ C)) ∧
        ∃ r : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra),
          D.filtration.squareFiltration.realification.Adapted w r ∧
          VectorPolynomial.map
            ((realificationLieHom D.filtration.squareFst).toLinearMap.restrictScalars ℚ) r =
              normalizedShiftLog s h (-ε.coord) (-γ.coord) f.log ∧
          VectorPolynomial.map
            ((realificationLieHom D.filtration.squareSnd).toLinearMap.restrictScalars ℚ) r = f.log := by
  obtain ⟨C, hC, hnorm⟩ := exists_bounded_normalized_square s
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ d _ _ _ D p hp hD w hw h f
  obtain ⟨ε, γ, hγ, hε, r, hr, hf, hs⟩ := hnorm D p hp hD w hw h f
  refine ⟨ε, γ, hγ, hε, VectorPolynomial.map D.filtration.realifiedSquareEquiv.symm.toLinearMap r,
    D.filtration.realifiedSquarePolynomial_adapted w r hr, ?_, ?_⟩
  · rw [D.filtration.realifiedSquarePolynomial_fst]
    exact hf
  · rw [D.filtration.realifiedSquarePolynomial_snd]
    exact hs

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module NilpotentLieBCHGroup VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (w : σ → ℕ)

noncomputable def realSquareFstPolynomialHom :
    F.squareFiltration.RealAdaptedPolynomialGroup w →* F.RealAdaptedPolynomialGroup w :=
  realificationMap (hnil := (F.squareFiltration.adaptedPolynomialFiltration w).lowerCentralSeries_eq_bot)
    (hM := (F.adaptedPolynomialFiltration w).lowerCentralSeries_eq_bot) (F.squareFstPolynomialMap w)

noncomputable def realSquareSndPolynomialHom :
    F.squareFiltration.RealAdaptedPolynomialGroup w →* F.RealAdaptedPolynomialGroup w :=
  realificationMap (hnil := (F.squareFiltration.adaptedPolynomialFiltration w).lowerCentralSeries_eq_bot)
    (hM := (F.adaptedPolynomialFiltration w).lowerCentralSeries_eq_bot) (F.squareSndPolynomialMap w)

theorem realSquareFstPolynomialHom_polynomial (r : F.squareFiltration.RealAdaptedPolynomialGroup w) :
    F.realAdaptedPolynomialMap w (F.realSquareFstPolynomialHom w r).coord =
      VectorPolynomial.map ((realificationLieHom F.squareFst).toLinearMap.restrictScalars ℚ)
        (F.squareFiltration.realAdaptedPolynomialMap w r.coord) :=
  F.squareFiltration.realFilteredPolynomialMap_polynomial F F.squareFst (fun _ _ hx => hx.1) w r.coord

theorem realSquareSndPolynomialHom_polynomial (r : F.squareFiltration.RealAdaptedPolynomialGroup w) :
    F.realAdaptedPolynomialMap w (F.realSquareSndPolynomialHom w r).coord =
      VectorPolynomial.map ((realificationLieHom F.squareSnd).toLinearMap.restrictScalars ℚ)
        (F.squareFiltration.realAdaptedPolynomialMap w r.coord) :=
  F.squareFiltration.realFilteredPolynomialMap_polynomial F F.squareSnd (fun _ _ hx => hx.2.1) w r.coord

theorem realSquarePolynomial_ext {r q : F.squareFiltration.RealAdaptedPolynomialGroup w}
    (hf : F.realSquareFstPolynomialHom w r = F.realSquareFstPolynomialHom w q)
    (hs : F.realSquareSndPolynomialHom w r = F.realSquareSndPolynomialHom w q) : r = q := by
  let P := (F.squareFstPolynomialMap w).toLinearMap.prod (F.squareSndPolynomialMap w).toLinearMap
  have hP : Function.Injective P := by
    intro x y hxy
    exact F.square_polynomial_ext w (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)
  let : Module.Free ℚ ℝ := Module.Free.of_divisionRing ℚ ℝ
  have hPR := Module.Flat.lTensor_preserves_injective_linearMap (M := ℝ) P hP
  apply NilpotentLieBCHGroup.ext
  apply hPR
  apply (TensorProduct.prodRight ℚ ℝ ℝ (F.adaptedLieSubalgebra w) (F.adaptedLieSubalgebra w)).injective
  change TensorProduct.prodRight ℚ ℝ ℝ _ _ (P.baseChange ℝ r.coord) =
    TensorProduct.prodRight ℚ ℝ ℝ _ _ (P.baseChange ℝ q.coord)
  rw [realification_prod, realification_prod]
  exact Prod.ext (congrArg NilpotentLieBCHGroup.coord hf) (congrArg NilpotentLieBCHGroup.coord hs)

variable (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

include b ω hF in
theorem exists_realSquarePolynomial_lift (p : F.squareFiltration.realification.adaptedLieSubalgebra w) :
    ∃ r : F.squareFiltration.RealAdaptedPolynomialGroup w,
      F.squareFiltration.realAdaptedPolynomialMap w r.coord = p.val ∧
      F.realAdaptedPolynomialMap w (F.realSquareFstPolynomialHom w r).coord =
        VectorPolynomial.map ((realificationLieHom F.squareFst).toLinearMap.restrictScalars ℚ) p.val ∧
      F.realAdaptedPolynomialMap w (F.realSquareSndPolynomialHom w r).coord =
        VectorPolynomial.map ((realificationLieHom F.squareSnd).toLinearMap.restrictScalars ℚ) p.val := by
  obtain ⟨x, hx⟩ := F.squareFiltration.realAdaptedPolynomialTensor_surjective w
    (F.adaptedSquareBasis b ω (hF 2)) (squareBasisWeight ω) (F.adaptedSquareBasis_layers b ω hF) p
  have hp := congrArg (fun z : F.squareFiltration.realification.adaptedLieSubalgebra w => z.val) hx
  change F.squareFiltration.realAdaptedPolynomialMap w x = p.val at hp
  refine ⟨⟨x⟩, hp, ?_, ?_⟩
  · rw [F.realSquareFstPolynomialHom_polynomial, hp]
  · rw [F.realSquareSndPolynomialHom_polynomial, hp]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})) (w : σ → ℕ)

theorem realAdaptedPolynomialMap_coefficient
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra w) (α : σ →₀ ℕ) :
    coefficients (F.realAdaptedPolynomialMap w x) α = (F.adaptedCoefficientMap w α).baseChange ℝ x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  | tmul r p => rw [F.realAdaptedPolynomialMap_coefficient_tmul]; rfl

include b ω hF in
theorem realNormalizedRelative_mem_iff_tensor
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra w) :
    x ∈ (F.normalizedRelativeSubmodule w).baseChange ℝ ↔
      F.realAdaptedPolynomialTensor w x ∈ F.realification.normalizedRelativeSubmodule w := by
  change x ∈ ((F.shiftedAdaptedIdeal w).toSubmodule ⊓
    (F.layer 2).comap (F.adaptedCoefficientMap w 0)).baseChange ℝ ↔ _
  rw [realification_inf, realification_comap]
  change (x ∈ F.realShiftedCoefficientSubmodule w 1 ∧
    (F.adaptedCoefficientMap w 0).baseChange ℝ x ∈ F.realification.layer 2) ↔
    (F.realAdaptedPolynomialTensor w x ∈ F.realification.shiftedPolynomialIdeal w 1 ∧
      coefficients (F.realAdaptedPolynomialMap w x) 0 ∈ F.realification.layer 2)
  rw [F.realShiftedCoefficient_mem_iff_tensor b ω hF,
    F.realAdaptedPolynomialMap_coefficient]

include b ω hF in
theorem realNormalizedRelative_polynomial_surjective
    (p : F.realification.normalizedRelativeSubmodule w) :
    ∃ x : ℝ ⊗[ℚ] F.normalizedRelativeSubmodule w,
      F.realAdaptedPolynomialTensor w ((F.normalizedRelativeSubmodule w).subtype.baseChange ℝ x) = p.val := by
  obtain ⟨x, hx⟩ := F.realAdaptedPolynomialTensor_surjective w b ω hF p.val
  have hmem : x ∈ (F.normalizedRelativeSubmodule w).baseChange ℝ := by
    apply (F.realNormalizedRelative_mem_iff_tensor b ω hF w x).mpr
    rw [hx]
    exact p.property
  let y := (realificationSubmoduleEquiv (F.normalizedRelativeSubmodule w)).symm ⟨x, hmem⟩
  have hy : (F.normalizedRelativeSubmodule w).subtype.baseChange ℝ y = x :=
    congrArg Subtype.val ((realificationSubmoduleEquiv (F.normalizedRelativeSubmodule w)).apply_symm_apply ⟨x, hmem⟩)
  exact ⟨y, by rw [hy]; exact hx⟩

theorem realFirstCoefficientOfPolynomial_normalized
    (x : ℝ ⊗[ℚ] F.normalizedRelativeSubmodule w) :
    F.realFirstCoefficientOfPolynomial b ω hF w
      (F.realAdaptedPolynomialMap w ((F.normalizedRelativeSubmodule w).subtype.baseChange ℝ x)) =
      F.realNormalizedFirstCoefficientMap w x := by
  rw [F.realNormalizedFirstCoefficientMap_eq, ← F.realNormalizedRelativeInFirst_coe]
  exact F.realFirstCoefficientOfPolynomial_map b ω hF w _

theorem realReducedRelativeCoefficient_of_polynomial (hw : ∀ i, 0 < w i)
    (g : F.squareFiltration.quotientTop.RealPolynomialSymbolGroup w)
    (x : ℝ ⊗[ℚ] F.normalizedRelativeSubmodule w)
    (hx : F.realReducedRelativeSquareSymbolMap w hw x = (F.reducedSquareRealRelativePart w g).coord) :
    F.realReducedRelativeCoefficient w hw g =
      F.realFirstCoefficientOfPolynomial b ω hF w
        (F.realAdaptedPolynomialMap w ((F.normalizedRelativeSubmodule w).subtype.baseChange ℝ x)) := by
  rw [F.realFirstCoefficientOfPolynomial_normalized]
  exact (F.realReducedRelativeCoefficient_of_preimage w hw g x hx).symm

variable [Fintype σ]

include b ω hF in
theorem exists_real_normalizedRelative_preimage (h : σ → ℚ) (e m : ℝ ⊗[ℚ] L)
    (g : F.RealAdaptedPolynomialGroup (fun _ : σ => 1))
    (hzero : coefficients (normalizedShiftLog (s + 1) h (-e) (-m)
      (F.realAdaptedPolynomialMap (fun _ => 1) g.coord) -
        F.realAdaptedPolynomialMap (fun _ => 1) g.coord) 0 ∈ F.realification.layer 2) :
    ∃ x : ℝ ⊗[ℚ] F.normalizedRelativeSubmodule (fun _ : σ => 1),
      F.realAdaptedPolynomialTensor (fun _ => 1)
        ((F.normalizedRelativeSubmodule (fun _ => 1)).subtype.baseChange ℝ x) =
          F.realification.normalizedRelativeLog h e m
            (F.realAdaptedPolynomialTensor (fun _ => 1) g.coord) ∧
      F.realNormalizedFirstCoefficientMap (fun _ => 1) x =
        F.realFirstCoefficientDirectionMap g.coord (fun i => (h i : ℝ)) -
          F.realFirstCoefficientConstant (fun _ => 1) e -
          F.realFirstCoefficientAdjoint (fun _ => 1) g (F.realFirstCoefficientConstant (fun _ => 1) m) := by
  have hmem := F.realification.normalizedRelativeLog_mem h e m
    (F.realAdaptedPolynomialTensor (fun _ => 1) g.coord) hzero
  obtain ⟨x, hx⟩ := F.realNormalizedRelative_polynomial_surjective b ω hF (fun _ => 1) ⟨_, hmem⟩
  refine ⟨x, hx, ?_⟩
  have hc := congrArg (fun p : F.realification.adaptedLieSubalgebra (fun _ : σ => 1) => p.val) hx
  have he := F.realFirstCoefficientOfPolynomial_normalized b ω hF (fun _ => 1) x
  change F.realAdaptedPolynomialMap (fun _ => 1)
      ((F.normalizedRelativeSubmodule (fun _ => 1)).subtype.baseChange ℝ x) =
    (F.realification.normalizedRelativeLog h e m
      (F.realAdaptedPolynomialTensor (fun _ => 1) g.coord)).val at hc
  rw [hc] at he
  exact he.symm.trans (F.realFirstCoefficientOfPolynomial_normalizedRelativeLog b ω hF h e m g)

include b ω hF in
theorem real_normalized_square_coefficient_identity (h : σ → ℚ) (e m : ℝ ⊗[ℚ] L)
    (g : F.RealAdaptedPolynomialGroup (fun _ : σ => 1))
    (Q : F.squareFiltration.quotientTop.RealPolynomialSymbolGroup (fun _ : σ => 1))
    (x : ℝ ⊗[ℚ] F.normalizedRelativeSubmodule (fun _ : σ => 1))
    (hQ : F.realReducedRelativeSquareSymbolMap (fun _ => 1) (fun _ => Nat.zero_lt_one) x =
      (F.reducedSquareRealRelativePart (fun _ => 1) Q).coord)
    (hx : F.realAdaptedPolynomialTensor (fun _ => 1)
        ((F.normalizedRelativeSubmodule (fun _ => 1)).subtype.baseChange ℝ x) =
      F.realification.normalizedRelativeLog h e m (F.realAdaptedPolynomialTensor (fun _ => 1) g.coord)) :
    F.realFirstCoefficientDirectionMap g.coord (fun i => (h i : ℝ)) -
        F.realFirstCoefficientConstant (fun _ => 1) e -
        F.realFirstCoefficientAdjoint (fun _ => 1) g (F.realFirstCoefficientConstant (fun _ => 1) m) =
      F.realReducedRelativeCoefficient (fun _ => 1) (fun _ => Nat.zero_lt_one) Q := by
  rw [F.realReducedRelativeCoefficient_of_polynomial b ω hF (fun _ => 1) (fun _ => Nat.zero_lt_one) Q x hQ]
  have hc := congrArg (fun p : F.realification.adaptedLieSubalgebra (fun _ : σ => 1) => p.val) hx
  change F.realAdaptedPolynomialMap (fun _ => 1)
      ((F.normalizedRelativeSubmodule (fun _ => 1)).subtype.baseChange ℝ x) =
    (F.realification.normalizedRelativeLog h e m
      (F.realAdaptedPolynomialTensor (fun _ => 1) g.coord)).val at hc
  rw [hc]
  exact (F.realFirstCoefficientOfPolynomial_normalizedRelativeLog b ω hF h e m g).symm

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module NilpotentLieBCHGroup VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (w : σ → ℕ)

noncomputable def realSquareDiagonalPolynomialHom :
    F.RealAdaptedPolynomialGroup w →* F.squareFiltration.RealAdaptedPolynomialGroup w :=
  realificationMap (hnil := (F.adaptedPolynomialFiltration w).lowerCentralSeries_eq_bot)
    (hM := (F.squareFiltration.adaptedPolynomialFiltration w).lowerCentralSeries_eq_bot)
    (F.squareDiagonalPolynomialMap w)

noncomputable def realRelativeSquarePolynomial (hw : ∀ i, 0 < w i)
    (x : ℝ ⊗[ℚ] F.normalizedRelativeSubmodule w) :
    F.squareFiltration.RealAdaptedPolynomialGroup w :=
  ⟨(F.relativeSquareLift w hw).baseChange ℝ x⟩

theorem realSquareFstPolynomialHom_diagonal (g : F.RealAdaptedPolynomialGroup w) :
    F.realSquareFstPolynomialHom w (F.realSquareDiagonalPolynomialHom w g) = g := by
  have hcomp : (F.squareFstPolynomialMap w).toLinearMap.comp
      (F.squareDiagonalPolynomialMap w).toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro p
    exact F.squareFstPolynomialMap_diagonal w p
  apply NilpotentLieBCHGroup.ext
  change (F.squareFstPolynomialMap w).toLinearMap.baseChange ℝ
    ((F.squareDiagonalPolynomialMap w).toLinearMap.baseChange ℝ g.coord) = g.coord
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hcomp, LinearMap.baseChange_id,
    LinearMap.id_apply]

theorem realSquareSndPolynomialHom_diagonal (g : F.RealAdaptedPolynomialGroup w) :
    F.realSquareSndPolynomialHom w (F.realSquareDiagonalPolynomialHom w g) = g := by
  have hcomp : (F.squareSndPolynomialMap w).toLinearMap.comp
      (F.squareDiagonalPolynomialMap w).toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro p
    exact F.squareSndPolynomialMap_diagonal w p
  apply NilpotentLieBCHGroup.ext
  change (F.squareSndPolynomialMap w).toLinearMap.baseChange ℝ
    ((F.squareDiagonalPolynomialMap w).toLinearMap.baseChange ℝ g.coord) = g.coord
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hcomp, LinearMap.baseChange_id,
    LinearMap.id_apply]

theorem realSquareFstPolynomialHom_relative (hw : ∀ i, 0 < w i)
    (x : ℝ ⊗[ℚ] F.normalizedRelativeSubmodule w) :
    F.realSquareFstPolynomialHom w (F.realRelativeSquarePolynomial w hw x) =
      (⟨(F.normalizedRelativeSubmodule w).subtype.baseChange ℝ x⟩ : F.RealAdaptedPolynomialGroup w) := by
  have hcomp : (F.squareFstPolynomialMap w).toLinearMap.comp (F.relativeSquareLift w hw) =
      (F.normalizedRelativeSubmodule w).subtype := by
    apply LinearMap.ext
    intro p
    exact F.squareFstPolynomialMap_relative w hw p
  apply NilpotentLieBCHGroup.ext
  change (F.squareFstPolynomialMap w).toLinearMap.baseChange ℝ
    ((F.relativeSquareLift w hw).baseChange ℝ x) = _
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hcomp]

theorem realSquareSndPolynomialHom_relative (hw : ∀ i, 0 < w i)
    (x : ℝ ⊗[ℚ] F.normalizedRelativeSubmodule w) :
    F.realSquareSndPolynomialHom w (F.realRelativeSquarePolynomial w hw x) = 1 := by
  have hcomp : (F.squareSndPolynomialMap w).toLinearMap.comp (F.relativeSquareLift w hw) = 0 := by
    apply LinearMap.ext
    intro p
    exact F.squareSndPolynomialMap_relative w hw p
  apply NilpotentLieBCHGroup.ext
  change (F.squareSndPolynomialMap w).toLinearMap.baseChange ℝ
    ((F.relativeSquareLift w hw).baseChange ℝ x) = 0
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hcomp, LinearMap.baseChange_zero,
    LinearMap.zero_apply]

theorem realSquarePolynomial_factorization (hw : ∀ i, 0 < w i)
    (r : F.squareFiltration.RealAdaptedPolynomialGroup w) (g : F.RealAdaptedPolynomialGroup w)
    (x : ℝ ⊗[ℚ] F.normalizedRelativeSubmodule w)
    (hf : F.realSquareFstPolynomialHom w r =
      (⟨(F.normalizedRelativeSubmodule w).subtype.baseChange ℝ x⟩ : F.RealAdaptedPolynomialGroup w) * g)
    (hs : F.realSquareSndPolynomialHom w r = g) :
    r = F.realRelativeSquarePolynomial w hw x * F.realSquareDiagonalPolynomialHom w g := by
  apply F.realSquarePolynomial_ext w
  · rw [map_mul, F.realSquareFstPolynomialHom_relative, F.realSquareFstPolynomialHom_diagonal, hf]
  · rw [map_mul, F.realSquareSndPolynomialHom_relative, F.realSquareSndPolynomialHom_diagonal, one_mul, hs]

theorem realSquareDifference_mem_two (x : ℝ ⊗[ℚ] F.squareLieSubalgebra) :
    realificationLieHom F.squareFst x - realificationLieHom F.squareSnd x ∈ F.realification.layer 2 := by
  rw [← F.realifiedSquareEquiv_fst, ← F.realifiedSquareEquiv_snd]
  exact (F.realification.mem_squareLieSubalgebra (F.realifiedSquareEquiv x).val).mp
    (F.realifiedSquareEquiv x).property

theorem realSquarePolynomial_horizontal (r : F.squareFiltration.RealAdaptedPolynomialGroup w) :
    coefficients (F.realAdaptedPolynomialMap w (F.realSquareFstPolynomialHom w r).coord -
      F.realAdaptedPolynomialMap w (F.realSquareSndPolynomialHom w r).coord) 0 ∈ F.realification.layer 2 := by
  rw [map_sub, Finsupp.sub_apply, F.realSquareFstPolynomialHom_polynomial,
    F.realSquareSndPolynomialHom_polynomial, coefficients_map, coefficients_map]
  exact F.realSquareDifference_mem_two _

variable (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

include b ω hF in
theorem realAdaptedPolynomialGroupHom_injective :
    Function.Injective (F.realAdaptedPolynomialGroupHom w) := by
  intro g h hgh
  apply NilpotentLieBCHGroup.ext
  apply F.realAdaptedPolynomialTensor_injective b ω hF w
  exact congrArg NilpotentLieBCHGroup.coord hgh

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FormalCurrentDerivativeAdvance
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

variable {μ σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis μ ℚ L) (w : μ → ℕ)
  (hlayers : ∀ d, F.layer d = Submodule.span ℚ (b '' {i | d ≤ w i}))

include hlayers in
theorem formal_current_derivative_advance
    (U : LieSubalgebra ℚ (ℝ ⊗[ℚ] L)) (V : Submodule ℝ (ℝ ⊗[ℚ] L))
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V)
    (hV : BasisGradedSubmodule (b.baseChange ℝ) w V) (j : ℕ)
    (A B : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot)
    (hAU : ∀ α, coefficients A.coord α ∈ U) (hBU : ∀ α, coefficients B.coord α ∈ U)
    (hA : ∀ α, coefficients A.coord α ∈ F.realification.layer j)
    (hB : ∀ α, coefficients B.coord α ∈ F.realification.layer j)
    (small rational : σ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hsmall : ∀ i α, coefficients (small i) α ∈ V ⊔ (F.realLayer j).toSubmodule)
    (hrational : ∀ i α, coefficients (rational i) α ∈ V ⊔ (F.realLayer j).toSubmodule)
    (hvanish : ∀ i α, coefficients
        (VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ)
          (dualAdjoint A⁻¹ (small i - formalLogDerivative i A))) α ∈ V ∧
      coefficients (VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ)
          (dualAdjoint B (rational i) - formalLogDerivative i B)) α ∈ V) :
    ∀ i α,
      coefficients (dualAdjoint A⁻¹ (small i - formalLogDerivative i A)) α ∈
        V ⊔ (F.realLayer (j + 1)).toSubmodule ∧
      coefficients (dualAdjoint B (rational i) - formalLogDerivative i B) α ∈
        V ⊔ (F.realLayer (j + 1)).toSubmodule := by
  let W := V.restrictScalars ℚ ⊔ F.realification.layer j
  have hWiff (x : ℝ ⊗[ℚ] L) : x ∈ W ↔ x ∈ V ⊔ (F.realLayer j).toSubmodule := by
    change x ∈ V.restrictScalars ℚ ⊔ (F.realLayer j).toSubmodule.restrictScalars ℚ ↔ _
    rw [← Submodule.restrictScalars_sup]
    rfl
  have advance (x : ℝ ⊗[ℚ] L) (hx : x ∈ W)
      (hπ : basisGradeProjection (b.baseChange ℝ) w j x ∈ V) :
      x ∈ V ⊔ (F.realLayer (j + 1)).toSubmodule := by
    have hrem := F.real_sub_grade_mem_sup_next b w hlayers V hV j x ((hWiff x).mp hx)
    have h := (V ⊔ (F.realLayer (j + 1)).toSubmodule).add_mem hrem (Submodule.mem_sup_left hπ)
    simpa only [sub_add_cancel] using h
  intro i α
  have hpres := polynomial_derivative_removal_preserves_coefficients U W
    (F.realification.invariant_sup_layer U (V.restrictScalars ℚ) hUV j)
    i A B (small i) (rational i) hAU hBU
    (fun β => Submodule.mem_sup_right (hA β)) (fun β => Submodule.mem_sup_right (hB β))
    (fun β => (hWiff _).mpr (hsmall i β)) (fun β => (hWiff _).mpr (hrational i β))
  have hv := hvanish i α
  simp only [coefficients_map, LinearMap.restrictScalars_apply] at hv
  exact ⟨advance _ (hpres.1 α) hv.1, advance _ (hpres.2 α) hv.2⟩

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RealNormalizedSquareFactorization
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module NilpotentLieBCHGroup VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

include b ω hF in
theorem exists_real_normalized_square_factors (h : σ → ℚ) (e m : ℝ ⊗[ℚ] L)
    (g : F.RealAdaptedPolynomialGroup (fun _ : σ => 1))
    (r : F.squareFiltration.RealAdaptedPolynomialGroup (fun _ : σ => 1))
    (hf : F.realAdaptedPolynomialMap (fun _ => 1) (F.realSquareFstPolynomialHom (fun _ => 1) r).coord =
      normalizedShiftLog (s + 1) h (-e) (-m) (F.realAdaptedPolynomialMap (fun _ => 1) g.coord))
    (hs : F.realAdaptedPolynomialMap (fun _ => 1) (F.realSquareSndPolynomialHom (fun _ => 1) r).coord =
      F.realAdaptedPolynomialMap (fun _ => 1) g.coord) :
    ∃ x : ℝ ⊗[ℚ] F.normalizedRelativeSubmodule (fun _ : σ => 1),
      F.realAdaptedPolynomialTensor (fun _ => 1)
        ((F.normalizedRelativeSubmodule (fun _ => 1)).subtype.baseChange ℝ x) =
          F.realification.normalizedRelativeLog h e m
            (F.realAdaptedPolynomialTensor (fun _ => 1) g.coord) ∧
      r = F.realRelativeSquarePolynomial (fun _ => 1) (fun _ => Nat.zero_lt_one) x *
        F.realSquareDiagonalPolynomialHom (fun _ => 1) g ∧
      F.realNormalizedFirstCoefficientMap (fun _ => 1) x =
        F.realFirstCoefficientDirectionMap g.coord (fun i => (h i : ℝ)) -
          F.realFirstCoefficientConstant (fun _ => 1) e -
          F.realFirstCoefficientAdjoint (fun _ => 1) g (F.realFirstCoefficientConstant (fun _ => 1) m) := by
  have hzero := F.realSquarePolynomial_horizontal (fun _ : σ => 1) r
  rw [hf, hs] at hzero
  obtain ⟨x, hx, hcoeff⟩ := F.exists_real_normalizedRelative_preimage b ω hF h e m g hzero
  let y : F.RealAdaptedPolynomialGroup (fun _ : σ => 1) :=
    ⟨(F.normalizedRelativeSubmodule (fun _ => 1)).subtype.baseChange ℝ x⟩
  have hshift : F.realAdaptedPolynomialTensor (fun _ => 1)
      (F.realSquareFstPolynomialHom (fun _ => 1) r).coord =
        F.realification.normalizedShiftAdapted h (-e) (-m)
          (F.realAdaptedPolynomialTensor (fun _ => 1) g.coord) := Subtype.ext hf
  have hy : F.realAdaptedPolynomialGroupHom (fun _ => 1) y =
      F.realAdaptedPolynomialGroupHom (fun _ => 1) (F.realSquareFstPolynomialHom (fun _ => 1) r) *
        (F.realAdaptedPolynomialGroupHom (fun _ => 1) g)⁻¹ := by
    apply NilpotentLieBCHGroup.ext
    change F.realAdaptedPolynomialTensor (fun _ => 1)
        ((F.normalizedRelativeSubmodule (fun _ => 1)).subtype.baseChange ℝ x) =
      lieBCH (s + 1)
        (F.realAdaptedPolynomialTensor (fun _ => 1) (F.realSquareFstPolynomialHom (fun _ => 1) r).coord)
        (-(F.realAdaptedPolynomialTensor (fun _ => 1) g.coord))
    rw [hshift]
    exact hx
  have hfirst : F.realSquareFstPolynomialHom (fun _ => 1) r = y * g := by
    apply F.realAdaptedPolynomialGroupHom_injective (fun _ => 1) b ω hF
    rw [map_mul, hy]
    group
  have hsecond : F.realSquareSndPolynomialHom (fun _ => 1) r = g := by
    apply F.realAdaptedPolynomialGroupHom_injective (fun _ => 1) b ω hF
    apply NilpotentLieBCHGroup.ext
    exact Subtype.ext hs
  exact ⟨x, hx, F.realSquarePolynomial_factorization (fun _ => 1)
    (fun _ => Nat.zero_lt_one) r g x hfirst hsecond, hcoeff⟩

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.BracketArrayEquation
noncomputable section
namespace OAI

section

namespace Erdos3

open Module VectorPolynomial
open scoped TensorProduct

variable {σ κ ι L : Type*} [Fintype κ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {V : Submodule ℚ L}

theorem liftQuotientArray_neg (f : Basis ι ℚ (L ⧸ V))
    (S : κ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) :
    liftQuotientArray f (fun t => -S t) = -liftQuotientArray f S := by
  apply coefficients.injective
  apply Finsupp.ext
  intro α
  funext bi
  simp only [coefficients_liftQuotientArray, map_neg, Finsupp.neg_apply, Pi.neg_apply]

theorem liftQuotientArray_norm_bound (f : Basis ι ℚ (L ⧸ V))
    (S : κ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) (α : σ →₀ ℕ)
    {M : ℝ} (hM : 0 ≤ M)
    (hS : ∀ t, ‖realQuotientCoordinateMap f (coefficients (S t) α)‖ ≤ M) :
    ‖coefficients (liftQuotientArray f S) α‖ ≤ M := by
  apply (pi_norm_le_iff_of_nonneg hM).mpr
  intro bi
  rw [coefficients_liftQuotientArray]
  exact (norm_le_pi_norm (realQuotientCoordinateMap f (coefficients (S bi.1) α)) bi.2).trans (hS bi.1)

theorem liftQuotientArray_grid (f : Basis ι ℚ (L ⧸ V))
    (S : κ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) (α : σ →₀ ℕ) (l : ℕ)
    (hS : ∀ t, realQuotientCoordinateMap f (coefficients (S t) α) ∈ realDenominatorGrid l) :
    coefficients (liftQuotientArray f S) α ∈ realDenominatorGrid l := by
  classical
  have hex : ∀ t, ∃ z : ι → ℤ,
      (fun i => (z i : ℝ)) = (l : ℝ) • realQuotientCoordinateMap f (coefficients (S t) α) := hS
  choose z hz using hex
  refine ⟨fun bi => z bi.1 bi.2, ?_⟩
  funext bi
  change (z bi.1 bi.2 : ℝ) = (l : ℝ) * coefficients (liftQuotientArray f S) α bi
  rw [coefficients_liftQuotientArray]
  exact congrFun (hz bi.1) bi.2

theorem bracket_array_equation_of_current_relation
    (f : Basis ι ℚ (L ⧸ V)) (k : κ → L) (π : (ℝ ⊗[ℚ] L) →ₗ[ℝ] (ℝ ⊗[ℚ] L))
    (P : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (S R : κ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hcurrent : ∀ t α, ⁅coefficients P α, (1 : ℝ) ⊗ₜ[ℚ] k t⁆ -
      (π (coefficients (S t) α) - π (coefficients (R t) α)) ∈ V.baseChange ℝ) :
    ∀ α, realBracketSystem f k (coefficients P α) =
      coefficients (liftQuotientArray f (fun t => map (π.restrictScalars ℚ)
        (S t - monomial 0 ((1 : ℝ) ⊗ₜ[ℚ] k t)))) α +
      coefficients (liftQuotientArray f (fun t => map (π.restrictScalars ℚ)
        (-(R t - monomial 0 ((1 : ℝ) ⊗ₜ[ℚ] k t))))) α := by
  intro α
  funext bi
  have hi := congrFun ((realQuotientCoordinateMap_eq_zero_iff f _).mpr (hcurrent bi.1 α)) bi.2
  simp only [map_sub, Pi.sub_apply, Pi.zero_apply] at hi
  change realQuotientCoordinateMap f ⁅coefficients P α, (1 : ℝ) ⊗ₜ[ℚ] k bi.1⁆ bi.2 = _
  simp only [Pi.add_apply, coefficients_liftQuotientArray, coefficients_map,
    LinearMap.restrictScalars_apply, map_neg, map_sub, Finsupp.sub_apply,
    Finsupp.neg_apply, Pi.sub_apply, Pi.neg_apply]
  linear_combination hi

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.UniformFormalCurrentLayerStep
noncomputable section
namespace OAI

section

namespace Erdos3

open Module VectorPolynomial
open scoped TensorProduct

theorem controlled_zero_sum_separation {ι : Type*} [Fintype ι]
    {l : ℕ} (hl : 0 < l) {p : ℝ} (hp : 0 ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p) (hlp : (l : ℝ) ≤ Real.exp p)
    (a b : ι → ℝ) (ha : ‖a‖ ≤ Real.exp p / Real.exp (separationBudget p))
    (hb : b ∈ realDenominatorGrid l) (hsum : a + b = 0) : a = 0 ∧ b = 0 := by
  have h := controlled_small_vector_separation (0 : Matrix ι Empty ℚ)
    (H := 1) (by omega) hl (by intro i j; exact j.elim) hp hι
    (by simpa using hp) (by simpa using Real.one_le_exp hp) hlp a b ha hb
    (by rw [hsum]; exact Submodule.zero_mem _)
  simpa only [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] using h

theorem current_derivative_polynomials_separate
    {L ι σ : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι]
    (V : Submodule ℚ L) (f : Basis ι ℚ (L ⧸ V))
    {l : ℕ} (hl : 0 < l) {p : ℝ} (hp : 0 ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p) (hlp : (l : ℝ) ≤ Real.exp p)
    (T : σ → ℝ) (hT : ∀ i, Real.exp (separationBudget p) ≤ T i)
    (S R : σ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hsmall : ∀ i α, ‖realQuotientCoordinateMap f (coefficients (S i) α)‖ ≤
      Real.exp p / (T i * monomialScale T α))
    (hrational : ∀ i α, realQuotientCoordinateMap f (coefficients (R i) α) ∈
      realDenominatorGrid l)
    (hsum : ∀ i α, coefficients (S i + R i) α ∈ V.baseChange ℝ) :
    ∀ i α, coefficients (S i) α ∈ V.baseChange ℝ ∧
      coefficients (R i) α ∈ V.baseChange ℝ := by
  have hTone (i : σ) : 1 ≤ T i :=
    (Real.one_le_exp (separationBudget_nonneg hp)).trans (hT i)
  intro i α
  have hscale : Real.exp (separationBudget p) ≤ T i * monomialScale T α :=
    (hT i).trans (le_mul_of_one_le_right (zero_le_one.trans (hTone i))
      (one_le_monomialScale T hTone α))
  have hnorm : ‖realQuotientCoordinateMap f (coefficients (S i) α)‖ ≤
      Real.exp p / Real.exp (separationBudget p) :=
    (hsmall i α).trans (div_le_div_of_nonneg_left (Real.exp_nonneg _) (Real.exp_pos _) hscale)
  have hzero : realQuotientCoordinateMap f (coefficients (S i) α) +
      realQuotientCoordinateMap f (coefficients (R i) α) = 0 := by
    have h := (realQuotientCoordinateMap_eq_zero_iff f _).mpr (hsum i α)
    simpa only [map_add, Finsupp.add_apply] using h
  obtain ⟨hS, hR⟩ := controlled_zero_sum_separation hl hp hι hlp _ _ hnorm (hrational i α) hzero
  exact ⟨(realQuotientCoordinateMap_eq_zero_iff f _).mp hS,
    (realQuotientCoordinateMap_eq_zero_iff f _).mp hR⟩

theorem current_derivative_terms_vanish_of_invariant_polynomial
    {L ι σ : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι]
    (V : Submodule ℚ L) (f : Basis ι ℚ (L ⧸ V))
    {l : ℕ} (hl : 0 < l) {p : ℝ} (hp : 0 ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p) (hlp : (l : ℝ) ≤ Real.exp p)
    (T : σ → ℝ) (hT : ∀ i, Real.exp (separationBudget p) ≤ T i)
    (P : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hP : ∀ α, coefficients P α ∈ V.baseChange ℝ)
    (S R : σ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hsmall : ∀ i α, ‖realQuotientCoordinateMap f (coefficients (S i) α)‖ ≤
      Real.exp p / (T i * monomialScale T α))
    (hrational : ∀ i α, realQuotientCoordinateMap f (coefficients (R i) α) ∈
      realDenominatorGrid l)
    (hsplit : ∀ i α, coefficients
      ((MvPolynomial.pderiv i).toLinearMap.rTensor (ℝ ⊗[ℚ] L) P - S i - R i) α ∈ V.baseChange ℝ) :
    ∀ i α, coefficients (S i) α ∈ V.baseChange ℝ ∧
      coefficients (R i) α ∈ V.baseChange ℝ := by
  apply current_derivative_polynomials_separate V f hl hp hι hlp T hT S R hsmall hrational
  intro i α
  have hD : coefficients ((MvPolynomial.pderiv i).toLinearMap.rTensor (ℝ ⊗[ℚ] L) P) α ∈
      V.baseChange ℝ := by
    rw [coefficients_pderiv]
    exact ((V.baseChange ℝ).restrictScalars ℚ).smul_mem _ (hP _)
  have h := (V.baseChange ℝ).sub_mem hD (hsplit i α)
  simp only [map_sub, Finsupp.sub_apply] at h
  simp only [map_add, Finsupp.add_apply]
  convert h using 1
  abel

end Erdos3

end

section

namespace Erdos3

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

theorem eval₂_lie_mem_of_coefficients {σ L : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieAlgebra ℝ L] [IsScalarTower ℚ ℝ L]
    (V : Submodule ℝ L) (P : VectorPolynomial σ ℚ L) (x : L)
    (hP : ∀ α, ⁅coefficients P α, x⁆ ∈ V) (t : σ → ℝ) : ⁅eval₂ t P, x⁆ ∈ V := by
  classical
  rw [← sum_monomial_coefficients P]
  simp only [Finsupp.sum, map_sum, eval₂_monomial, sum_lie, smul_lie]
  exact V.sum_mem (fun α _ => V.smul_mem _ (hP α))

namespace NilpotentLieFiltration

variable {ι L σ : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (w : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ w i}))

include hlayers in
theorem formal_current_layer_derivative_equation (hs : 2 ≤ s)
    (U : LieSubalgebra ℝ (ℝ ⊗[ℚ] L)) (V K : Submodule ℝ (ℝ ⊗[ℚ] L))
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V)
    (hV : BasisGradedSubmodule (b.baseChange ℝ) w V) {j : ℕ} (hj : 2 ≤ j)
    (P : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot)
    (hU : ∀ α, coefficients P.coord α ∈ U)
    (hK : ∀ α, basisGradeProjection (b.baseChange ℝ) w 1 (coefficients P.coord α) ∈ K)
    (hlower : ∀ α d, 2 ≤ d → d < j →
      basisGradeProjection (b.baseChange ℝ) w d (coefficients P.coord α) ∈ V)
    (hbracket : ∀ α k, k ∈ K →
      ⁅coefficients P.coord α, k⁆ ∈ V ⊔ (F.realLayer (j + 1)).toSubmodule)
    (small rational extra : σ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hrational : ∀ i α, coefficients (rational i) α ∈ V ⊔ (F.realLayer j).toSubmodule)
    (hextra : ∀ i α, coefficients (extra i - VectorPolynomial.map
      ((basisGradeProjection (b.baseChange ℝ) w 1).restrictScalars ℚ)
      ((MvPolynomial.pderiv i).toLinearMap.rTensor (ℝ ⊗[ℚ] L) P.coord)) α ∈
        V ⊔ (F.realLayer (j + 1)).toSubmodule)
    (hsystem : PolynomialDerivativeSystem P small rational extra) :
    ∀ i α, coefficients
      ((MvPolynomial.pderiv i).toLinearMap.rTensor (ℝ ⊗[ℚ] L)
          (VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) P.coord) -
        VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) (small i) -
        VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) (rational i)) α ∈ V := by
  let Uq : LieSubalgebra ℚ (ℝ ⊗[ℚ] L) :=
    { U.toSubmodule.restrictScalars ℚ with lie_mem' := fun hx hy => U.lie_mem hx hy }
  have hUvalue (t : σ → ℝ) : eval₂ t P.coord ∈ Uq :=
    (eval₂_mem_iff_coefficients U.toSubmodule P.coord).mpr hU t
  apply F.real_current_layer_polynomial_derivative_equation b w hlayers hs Uq V K hUV hV hj
    P.coord hUvalue hK hlower
    (fun t k hk => eval₂_lie_mem_of_coefficients _ P.coord k (fun α => hbracket α k hk) t)
    small rational hrational (fun i t => eval₂ t (extra i))
    (fun i t => realPolynomialJet i t P)
    (fun i t => realPolynomialJet_base i t P) (fun i t => realPolynomialJet_tangent i t P)
  · intro i t
    have h := (eval₂_mem_iff_coefficients _ _).mpr (hextra i) t
    simpa only [map_sub, eval₂_map] using h
  · intro i t
    simpa only [realPolynomialJet_baseHom] using
      PolynomialDerivativeSystem.real_evaluation P small rational extra hsystem i t

end NilpotentLieFiltration
end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

variable {ι L σ : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (w : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ w i}))

include hlayers in
theorem formal_current_layer_derivative_equation_mod (hs : 2 ≤ s)
    (U : LieSubalgebra ℝ (ℝ ⊗[ℚ] L)) (V K : Submodule ℝ (ℝ ⊗[ℚ] L))
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V)
    (hV : BasisGradedSubmodule (b.baseChange ℝ) w V) {j : ℕ} (hj : 2 ≤ j)
    (P : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot)
    (hU : ∀ α, coefficients P.coord α ∈ U)
    (hK : ∀ α, basisGradeProjection (b.baseChange ℝ) w 1 (coefficients P.coord α) ∈ K)
    (hlower : ∀ α d, 2 ≤ d → d < j →
      basisGradeProjection (b.baseChange ℝ) w d (coefficients P.coord α) ∈ V)
    (hbracket : ∀ α k, k ∈ K →
      ⁅coefficients P.coord α, k⁆ ∈ V ⊔ (F.realLayer (j + 1)).toSubmodule)
    (small rational extra : σ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hrational : ∀ i α, coefficients (rational i) α ∈ V ⊔ (F.realLayer j).toSubmodule)
    (hextra : ∀ i α, coefficients (extra i - VectorPolynomial.map
      ((basisGradeProjection (b.baseChange ℝ) w 1).restrictScalars ℚ)
      ((MvPolynomial.pderiv i).toLinearMap.rTensor (ℝ ⊗[ℚ] L) P.coord)) α ∈
        V ⊔ (F.realLayer (j + 1)).toSubmodule)
    (hsystem : PolynomialDerivativeSystemMod (V.restrictScalars ℚ) P small rational extra) :
    ∀ i α, coefficients
      ((MvPolynomial.pderiv i).toLinearMap.rTensor (ℝ ⊗[ℚ] L)
          (VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) P.coord) -
        VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) (small i) -
        VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) (rational i)) α ∈ V := by
  obtain ⟨error, herror, hexact⟩ := PolynomialDerivativeSystemMod.exact_system
    (V.restrictScalars ℚ) P small rational extra hsystem
  apply F.formal_current_layer_derivative_equation b w hlayers hs U V K hUV hV hj
    P hU hK hlower hbracket small rational (fun i => extra i + error i) hrational _ hexact
  intro i α
  have heq : extra i + error i - VectorPolynomial.map
      ((basisGradeProjection (b.baseChange ℝ) w 1).restrictScalars ℚ)
      ((MvPolynomial.pderiv i).toLinearMap.rTensor (ℝ ⊗[ℚ] L) P.coord) =
      (extra i - VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w 1).restrictScalars ℚ)
        ((MvPolynomial.pderiv i).toLinearMap.rTensor (ℝ ⊗[ℚ] L) P.coord)) + error i := by abel
  rw [heq, map_add, Finsupp.add_apply]
  exact Submodule.add_mem _ (hextra i α) (Submodule.mem_sup_left (herror i α))

theorem formal_current_layer_correction_preserves_lifts_mod {κ : Type*} (hs : 2 ≤ s)
    (U : LieSubalgebra ℚ (ℝ ⊗[ℚ] L)) (V : Submodule ℚ (ℝ ⊗[ℚ] L))
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V) (j : ℕ)
    (P A B : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot)
    (hAU : ∀ α, coefficients A.coord α ∈ U)
    (hA : ∀ α, coefficients A.coord α ∈ F.realification.layer j)
    (hB : ∀ α, coefficients B.coord α ∈ F.realification.layer j)
    (S R : κ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) (k : κ → ℝ ⊗[ℚ] L)
    (hSR : PolynomialLiftSystemMod V P S R)
    (hS : ∀ t α, coefficients (S t - monomial 0 (k t)) α ∈ V ⊔ F.realification.layer (j + 1))
    (hR : ∀ t α, coefficients (R t - monomial 0 (k t)) α ∈ V ⊔ F.realification.layer (j + 1)) :
    PolynomialLiftSystemMod V (A⁻¹ * P * B⁻¹)
        (fun t => dualAdjoint A⁻¹ (S t)) (fun t => dualAdjoint B (R t)) ∧
      ∀ t α,
        coefficients (dualAdjoint A⁻¹ (S t) - monomial 0 (k t)) α ∈ V ⊔ F.realification.layer (j + 1) ∧
        coefficients (dualAdjoint B (R t) - monomial 0 (k t)) α ∈ V ⊔ F.realification.layer (j + 1) := by
  refine ⟨PolynomialLiftSystemMod.remove U V hUV P A B hAU S R hSR, ?_⟩
  have hAi : ∀ α, coefficients (A⁻¹).coord α ∈ F.realification.layer j :=
    (coefficientSubmodule (F.realification.layer j)).neg_mem hA
  intro t α
  have hleft := F.realification.polynomialFiltration.adjoint_correction_sub_mem_layer hs j A⁻¹ hAi (S t)
  have hright := F.realification.polynomialFiltration.adjoint_correction_sub_mem_layer hs j B hB (R t)
  constructor
  · have h := (V ⊔ F.realification.layer (j + 1)).add_mem (Submodule.mem_sup_right (hleft α)) (hS t α)
    convert h using 1
    simp only [map_sub, Finsupp.sub_apply]
    abel
  · have h := (V ⊔ F.realification.layer (j + 1)).add_mem (Submodule.mem_sup_right (hright α)) (hR t α)
    convert h using 1
    simp only [map_sub, Finsupp.sub_apply]
    abel

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.VectorPolynomial

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L]

theorem homogeneous_pderiv_coordinate_bound [Fintype σ] [Fintype ι]
    (q : L →ₗ[ℚ] (ι → ℝ)) (P : VectorPolynomial σ ℚ L) (j : ℕ)
    (hP : ∀ α, Finsupp.weight (fun _ : σ => (1 : ℕ)) α ≠ j → coefficients P α = 0)
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ α, ‖q (coefficients P α)‖ ≤ M / monomialScale T α)
    (i : σ) (α : σ →₀ ℕ) :
    ‖q (coefficients ((MvPolynomial.pderiv i).toLinearMap.rTensor L P) α)‖ ≤
      j * M / (T i * monomialScale T α) := by
  classical
  apply (pi_norm_le_iff_of_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg j) hM)
    (mul_pos (hT i) (monomialScale_pos T hT α)).le)).mpr
  intro n
  let f := (LinearMap.proj n).comp q
  have hdegree : ∀ (β : σ →₀ ℕ) k, j < β k → f (coefficients P β) = 0 := by
    intro β k hk
    have hw := Finsupp.le_weight (fun _ : σ => (1 : ℕ)) (s := k) (by decide) β
    have hne : Finsupp.weight (fun _ : σ => (1 : ℕ)) β ≠ j := by omega
    rw [hP β hne, map_zero]
  have hcoord (β : σ →₀ ℕ) : |f (coefficients P β)| ≤ M / monomialScale T β := by
    exact (norm_le_pi_norm (q (coefficients P β)) n).trans (hbound β)
  have h := directionalDerivative_single_scaled_bound f P j hdegree T hT M hM hcoord i α
  rw [directionalDerivative_single] at h
  change |f (coefficients ((MvPolynomial.pderiv i).toLinearMap.rTensor L P) α)| ≤ _
  convert h using 1
  ring

theorem pderiv_coordinate_grid (q : L →ₗ[ℚ] (ι → ℝ)) (P : VectorPolynomial σ ℚ L) (l : ℕ)
    (hP : ∀ α, q (coefficients P α) ∈ realDenominatorGrid l) (i : σ) (α : σ →₀ ℕ) :
    q (coefficients ((MvPolynomial.pderiv i).toLinearMap.rTensor L P) α) ∈ realDenominatorGrid l := by
  obtain ⟨z, hz⟩ := hP (α + Finsupp.single i 1)
  rw [coefficients_pderiv, map_smul]
  refine ⟨fun n => (α i + 1 : ℤ) * z n, ?_⟩
  funext n
  have hzn : (z n : ℝ) = (l : ℝ) * q (coefficients P (α + Finsupp.single i 1)) n := congrFun hz n
  change (((α i + 1 : ℤ) * z n : ℤ) : ℝ) =
    (l : ℝ) * (((α i + 1 : ℚ) : ℝ) * q (coefficients P (α + Finsupp.single i 1)) n)
  simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one,
    Rat.cast_add, Rat.cast_natCast, Rat.cast_one, hzn]
  ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem formal_correction_sub_mem_layer (j : ℕ)
    (P A B : PolynomialGroup σ F.lowerCentralSeries_eq_bot)
    (hA : ∀ α, coefficients A.coord α ∈ F.layer j)
    (hB : ∀ α, coefficients B.coord α ∈ F.layer j) :
    ∀ α, coefficients ((A⁻¹ * P * B⁻¹).coord - P.coord) α ∈ F.layer j := by
  have h := F.polynomialFiltration.correction_removal_preserves_lower_layers (j := j + 1)
    A P B (by rw [Nat.add_sub_cancel]; exact hA)
    (by rw [Nat.add_sub_cancel]; exact hB) (by omega)
  rw [Nat.add_sub_cancel] at h
  exact h

theorem formal_correction_preserves_bracket_remainder (V : Submodule ℚ L) (j : ℕ)
    (P A B : PolynomialGroup σ F.lowerCentralSeries_eq_bot)
    (hA : ∀ α, coefficients A.coord α ∈ F.layer j)
    (hB : ∀ α, coefficients B.coord α ∈ F.layer j)
    (x : L) (hbracket : ∀ α, ⁅coefficients P.coord α, x⁆ ∈ V ⊔ F.layer (j + 1)) :
    ∀ α, ⁅coefficients (A⁻¹ * P * B⁻¹).coord α, x⁆ ∈ V ⊔ F.layer (j + 1) := by
  intro α
  have hx : x ∈ F.layer 1 := by rw [F.one_eq_top]; trivial
  have hdiff := F.formal_correction_sub_mem_layer j P A B hA hB α
  have hlie := F.lie_mem hdiff hx
  have h := (V ⊔ F.layer (j + 1)).add_mem (Submodule.mem_sup_right hlie) (hbracket α)
  simp only [map_sub, Finsupp.sub_apply, sub_lie, sub_add_cancel] at h
  exact h

variable {μ : Type*} (b : Basis μ ℚ L) (w : μ → ℕ)
  (hlayers : ∀ d, F.layer d = Submodule.span ℚ (b '' {i | d ≤ w i}))

include hlayers in
theorem formal_correction_preserves_projected_log {j : ℕ}
    (P A B : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot)
    (hA : ∀ α, coefficients A.coord α ∈ F.realification.layer j)
    (hB : ∀ α, coefficients B.coord α ∈ F.realification.layer j) :
    ∀ d < j, VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w d).restrictScalars ℚ)
        (A⁻¹ * P * B⁻¹).coord =
      VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w d).restrictScalars ℚ) P.coord := by
  intro d hd
  apply F.polynomial_grade_eq_of_sub_mem_next b w hlayers d
  intro α
  exact F.realification.antitone (Nat.succ_le_of_lt hd)
    (F.realification.formal_correction_sub_mem_layer j P A B hA hB α)

include hlayers in
theorem formal_correction_advances_log_conditions {j : ℕ} (hj : 2 ≤ j)
    (V K : Submodule ℝ (ℝ ⊗[ℚ] L))
    (P A B : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot)
    (hA : ∀ α, coefficients A.coord α ∈ F.realification.layer j)
    (hB : ∀ α, coefficients B.coord α ∈ F.realification.layer j)
    (hK : ∀ α, basisGradeProjection (b.baseChange ℝ) w 1 (coefficients P.coord α) ∈ K)
    (hlower : ∀ α d, 2 ≤ d → d < j →
      basisGradeProjection (b.baseChange ℝ) w d (coefficients P.coord α) ∈ V)
    (hcurrent : ∀ α, coefficients (VectorPolynomial.map
      ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) (A⁻¹ * P * B⁻¹).coord) α ∈ V) :
    (∀ α, basisGradeProjection (b.baseChange ℝ) w 1 (coefficients (A⁻¹ * P * B⁻¹).coord α) ∈ K) ∧
      ∀ α d, 2 ≤ d → d < j + 1 →
        basisGradeProjection (b.baseChange ℝ) w d (coefficients (A⁻¹ * P * B⁻¹).coord α) ∈ V := by
  have hbelow := F.formal_correction_preserves_projected_log b w hlayers P A B hA hB
  have hcoef (d : ℕ) (hd : d < j) (α : σ →₀ ℕ) :
      basisGradeProjection (b.baseChange ℝ) w d (coefficients (A⁻¹ * P * B⁻¹).coord α) =
        basisGradeProjection (b.baseChange ℝ) w d (coefficients P.coord α) := by
    have h := congrArg (fun X : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L) => coefficients X α) (hbelow d hd)
    simp only [coefficients_map, LinearMap.restrictScalars_apply] at h
    exact h
  constructor
  · intro α
    rw [hcoef 1 (by omega)]
    exact hK α
  · intro α d hd hdj
    rcases lt_or_eq_of_le (show d ≤ j by omega) with hlt | rfl
    · rw [hcoef d hlt]
      exact hlower α d hd hlt
    · have h := hcurrent α
      simp only [coefficients_map, LinearMap.restrictScalars_apply] at h
      exact h

include hlayers in
theorem formal_correction_preserves_horizontal_extra (hs : 2 ≤ s) {j : ℕ} (hj : 2 ≤ j)
    (V : Submodule ℝ (ℝ ⊗[ℚ] L))
    (P A B : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot)
    (hA : ∀ α, coefficients A.coord α ∈ F.realification.layer j)
    (hB : ∀ α, coefficients B.coord α ∈ F.realification.layer j)
    (extra : σ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hextra : ∀ i α, coefficients (extra i - VectorPolynomial.map
      ((basisGradeProjection (b.baseChange ℝ) w 1).restrictScalars ℚ)
      ((MvPolynomial.pderiv i).toLinearMap.rTensor (ℝ ⊗[ℚ] L) P.coord)) α ∈
        V ⊔ (F.realLayer (j + 1)).toSubmodule) :
    ∀ i α, coefficients (dualAdjoint A⁻¹ (extra i) - VectorPolynomial.map
      ((basisGradeProjection (b.baseChange ℝ) w 1).restrictScalars ℚ)
      ((MvPolynomial.pderiv i).toLinearMap.rTensor (ℝ ⊗[ℚ] L) (A⁻¹ * P * B⁻¹).coord)) α ∈
        V ⊔ (F.realLayer (j + 1)).toSubmodule := by
  have hlow := F.formal_correction_preserves_projected_log b w hlayers P A B hA hB 1 (by omega)
  have hAi : ∀ α, coefficients (A⁻¹).coord α ∈ F.realification.layer j :=
    (coefficientSubmodule (F.realification.layer j)).neg_mem hA
  intro i α
  rw [← pderiv_map, hlow, pderiv_map]
  have hdiff := F.realification.polynomialFiltration.adjoint_correction_sub_mem_layer hs j A⁻¹ hAi (extra i)
  have h := (V ⊔ (F.realLayer (j + 1)).toSubmodule).add_mem
    (Submodule.mem_sup_right (hdiff α)) (hextra i α)
  convert h using 1
  simp only [map_sub, Finsupp.sub_apply]
  abel

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

variable {μ ι σ L : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype σ] [Fintype ι] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis μ ℚ L) (w : μ → ℕ)
  (hlayers : ∀ d, F.layer d = Submodule.span ℚ (b '' {i | d ≤ w i}))

include hlayers in
theorem current_correction_derivative_terms_vanish (hs : 2 ≤ s)
    (V : Submodule ℚ L) (f : Basis ι ℚ (L ⧸ V)) {j l m : ℕ} (hj : 0 < j)
    (P A B : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot)
    (hA : ∀ α, basisGradeProjection (b.baseChange ℝ) w j (coefficients A.coord α) = coefficients A.coord α)
    (hB : ∀ α, basisGradeProjection (b.baseChange ℝ) w j (coefficients B.coord α) = coefficients B.coord α)
    (hAhom : ∀ α, Finsupp.weight (fun _ : σ => (1 : ℕ)) α ≠ j → coefficients A.coord α = 0)
    (small rational : σ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hsplit : ∀ i α, coefficients
      ((MvPolynomial.pderiv i).toLinearMap.rTensor (ℝ ⊗[ℚ] L)
        (VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) P.coord) -
        VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) (small i) -
        VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) (rational i)) α ∈ V.baseChange ℝ)
    (hnew : ∀ α, coefficients
      (VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ)
        (A⁻¹ * P * B⁻¹).coord) α ∈ V.baseChange ℝ)
    {p M C : ℝ} (hp : 0 ≤ p) (hC : 0 ≤ C)
    (hdim : (Fintype.card ι : ℝ) ≤ p) (hl : 0 < l) (hm : 0 < m)
    (hden : ((l * m : ℕ) : ℝ) ≤ Real.exp p) (hsize : M + j * C ≤ Real.exp p)
    (T : σ → ℝ) (hT : ∀ i, Real.exp (separationBudget p) ≤ T i)
    (hsmall : ∀ i α, ‖realQuotientCoordinateMap f (coefficients
      (VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) (small i)) α)‖ ≤
        M / (T i * monomialScale T α))
    (hrational : ∀ i α, realQuotientCoordinateMap f (coefficients
      (VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) (rational i)) α) ∈
        realDenominatorGrid l)
    (hAnorm : ∀ α, ‖realQuotientCoordinateMap f (coefficients A.coord α)‖ ≤ C / monomialScale T α)
    (hBgrid : ∀ α, realQuotientCoordinateMap f (coefficients B.coord α) ∈ realDenominatorGrid m) :
    ∀ i α, coefficients
      (VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ)
        (dualAdjoint A⁻¹ (small i - formalLogDerivative i A))) α ∈ V.baseChange ℝ ∧
      coefficients (VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ)
        (dualAdjoint B (rational i) - formalLogDerivative i B)) α ∈ V.baseChange ℝ := by
  let π := VectorPolynomial.map (σ := σ) ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ)
  let q := (realQuotientCoordinateMap f).restrictScalars ℚ
  let small' := fun i => π (dualAdjoint A⁻¹ (small i - formalLogDerivative i A))
  let rational' := fun i => π (dualAdjoint B (rational i) - formalLogDerivative i B)
  have hTpos (i : σ) : 0 < T i := (Real.exp_pos _).trans_le (hT i)
  have hparts (i : σ) := F.current_derivative_removal_projection b w hlayers hs hj i A B hA hB (small i) (rational i)
  have hsmall' : ∀ i α, ‖realQuotientCoordinateMap f (coefficients (small' i) α)‖ ≤
      Real.exp p / (T i * monomialScale T α) := by
    intro i α
    have hD := homogeneous_pderiv_coordinate_bound q A.coord j hAhom T hTpos hC hAnorm i α
    have he : small' i = π (small i) - (MvPolynomial.pderiv i).toLinearMap.rTensor (ℝ ⊗[ℚ] L) A.coord :=
      (hparts i).1
    rw [he, map_sub, Finsupp.sub_apply, map_sub]
    calc
      _ ≤ ‖realQuotientCoordinateMap f (coefficients (π (small i)) α)‖ +
          ‖realQuotientCoordinateMap f (coefficients
            ((MvPolynomial.pderiv i).toLinearMap.rTensor (ℝ ⊗[ℚ] L) A.coord) α)‖ := norm_sub_le _ _
      _ ≤ M / (T i * monomialScale T α) + j * C / (T i * monomialScale T α) := add_le_add (hsmall i α) hD
      _ = (M + j * C) / (T i * monomialScale T α) := by ring
      _ ≤ Real.exp p / (T i * monomialScale T α) :=
        div_le_div_of_nonneg_right hsize (mul_pos (hTpos i) (monomialScale_pos T hTpos α)).le
  have hrational' : ∀ i α, realQuotientCoordinateMap f (coefficients (rational' i) α) ∈
      realDenominatorGrid (l * m) := by
    intro i α
    have he : rational' i = π (rational i) - (MvPolynomial.pderiv i).toLinearMap.rTensor (ℝ ⊗[ℚ] L) B.coord :=
      (hparts i).2
    rw [he, map_sub, Finsupp.sub_apply, map_sub]
    exact realDenominatorGrid_sub_product l m _ _ (hrational i α)
      (pderiv_coordinate_grid q B.coord m hBgrid i α)
  apply current_derivative_terms_vanish_of_invariant_polynomial V f (Nat.mul_pos hl hm) hp hdim hden T hT
    (π (A⁻¹ * P * B⁻¹).coord) hnew small' rational' hsmall' hrational'
  intro i α
  have he := F.current_derivative_defect_preserved b w hlayers hs hj i P A B hA hB (small i) (rational i)
  change coefficients
    ((MvPolynomial.pderiv i).toLinearMap.rTensor (ℝ ⊗[ℚ] L) (π (A⁻¹ * P * B⁻¹).coord) - small' i - rational' i) α ∈ _
  rw [he]
  exact hsplit i α

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

variable {L μ ι ν σ : Type*} [LieRing L] [LieAlgebra ℚ L]
  [Fintype μ] [Fintype ι] [Fintype ν] [Fintype σ] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis μ ℚ L) (w : μ → ℕ)
  (hlayers : ∀ d, F.layer d = Submodule.span ℚ (b '' {i | d ≤ w i}))
  {E V : Submodule ℚ L}

include hlayers in
theorem exists_controlled_formal_current_layer_step
    (hgraded : BasisHomogeneousBrackets b w) (hs : 2 ≤ s)
    (U : LieSubalgebra ℝ (ℝ ⊗[ℚ] L)) (K : Submodule ℝ (ℝ ⊗[ℚ] L))
    (hUV : ∀ u ∈ U, ∀ v ∈ V.baseChange ℝ, ⁅u, v⁆ ∈ V.baseChange ℝ)
    (hV : BasisGradedSubmodule (b.baseChange ℝ) w (V.baseChange ℝ))
    (e : Basis ν ℚ E) (f : Basis ι ℚ (L ⧸ V))
    {j H J Q l : ℕ} (hj : 2 ≤ j)
    (hE : ∀ x ∈ E.baseChange ℝ, basisGradeProjection (b.baseChange ℝ) w j x = x)
    (hEU : ∀ x ∈ E.baseChange ℝ, x ∈ U)
    (hH : 1 ≤ H) (hl : 0 < l)
    (hA : ∀ i n, RationalHeightLE (subspaceQuotientMatrix e f i n) H)
    (he : ∀ i n, RationalHeightLE (b.repr (e n : L) i) J)
    (hf : ∀ i n, RationalHeightLE (f.repr (V.mkQ (b n)) i) Q)
    {p q M : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hM : 0 ≤ M)
    (hrows : (Fintype.card ι : ℝ) ≤ p) (hcols : (Fintype.card ν : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hlp : ((l * j : ℕ) : ℝ) ≤ Real.exp p)
    (hbudget : (Fintype.card σ : ℝ) / j * M ≤ Real.exp p)
    (hrowsq : (Fintype.card ι : ℝ) ≤ q)
    (hden : ((l * matrixDenominator (quotientCoordinateMatrix b f) *
        matrixDenominator (bracketLiftMatrix b e) : ℕ) : ℝ) * Real.exp ((p + 2) ^ 36) ≤ Real.exp q)
    (hsize : M + j * ((((Fintype.card μ : ℝ) + 1) * (Q + 1)) *
        (((Fintype.card ν : ℝ) + 1) * (J + 1)) * Real.exp ((p + 2) ^ 18 + p)) ≤ Real.exp q)
    (T : σ → ℝ) (hT : ∀ i, Real.exp (separationBudget p) ≤ T i)
    (hTq : ∀ i, Real.exp (separationBudget q) ≤ T i)
    (P : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot)
    (hPU : ∀ α, coefficients P.coord α ∈ U)
    (hPgraded : P.coord ∈ gradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1))
    (hPE : ∀ α, basisGradeProjection (b.baseChange ℝ) w j (coefficients P.coord α) ∈ E.baseChange ℝ)
    (hK : ∀ α, basisGradeProjection (b.baseChange ℝ) w 1 (coefficients P.coord α) ∈ K)
    (hlower : ∀ α d, 2 ≤ d → d < j →
      basisGradeProjection (b.baseChange ℝ) w d (coefficients P.coord α) ∈ V.baseChange ℝ)
    (hbracket : ∀ α k, k ∈ K →
      ⁅coefficients P.coord α, k⁆ ∈ V.baseChange ℝ ⊔ (F.realLayer (j + 1)).toSubmodule)
    (small rational extra : σ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hsmall : ∀ i α, coefficients (small i) α ∈ V.baseChange ℝ ⊔ (F.realLayer j).toSubmodule)
    (hrational : ∀ i α, coefficients (rational i) α ∈ V.baseChange ℝ ⊔ (F.realLayer j).toSubmodule)
    (hextra : ∀ i α, coefficients (extra i - VectorPolynomial.map
      ((basisGradeProjection (b.baseChange ℝ) w 1).restrictScalars ℚ)
      ((MvPolynomial.pderiv i).toLinearMap.rTensor (ℝ ⊗[ℚ] L) P.coord)) α ∈
        V.baseChange ℝ ⊔ (F.realLayer (j + 1)).toSubmodule)
    (hsystem : PolynomialDerivativeSystemMod ((V.baseChange ℝ).restrictScalars ℚ) P small rational extra)
    (hSgraded : ∀ i, small i ∈ shiftedGradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) 1)
    (hRgraded : ∀ i, rational i ∈ shiftedGradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) 1)
    (hslow : ∀ i α, ‖realQuotientCoordinateMap f (coefficients
      (VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) (small i)) α)‖ ≤
        M / (T i * monomialScale T α))
    (hgrid : ∀ i α, realQuotientCoordinateMap f (coefficients
      (VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) (rational i)) α) ∈
        realDenominatorGrid l) :
    ∃ (m : ℕ) (A B : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot),
      0 < m ∧ (m : ℝ) ≤ Real.exp ((p + 2) ^ 36) ∧
      (∀ α, coefficients A.coord α ∈ E.baseChange ℝ ∧ coefficients B.coord α ∈ E.baseChange ℝ) ∧
      (∀ α, Finsupp.weight (fun _ : σ => (1 : ℕ)) α ≠ j → coefficients A.coord α = 0) ∧
      (∀ α, Finsupp.weight (fun _ : σ => (1 : ℕ)) α ≠ j → coefficients B.coord α = 0) ∧
      (∀ α, ‖(b.baseChange ℝ).equivFun (coefficients A.coord α)‖ ≤
        (((Fintype.card ν : ℝ) + 1) * (J + 1)) * Real.exp ((p + 2) ^ 18 + p) / monomialScale T α) ∧
      (∀ α, (b.baseChange ℝ).equivFun (coefficients B.coord α) ∈
        realDenominatorGrid (matrixDenominator (bracketLiftMatrix b e) * m)) ∧
      let P' := A⁻¹ * P * B⁻¹
      let small' := fun i => dualAdjoint A⁻¹ (small i - formalLogDerivative i A)
      let rational' := fun i => dualAdjoint B (rational i) - formalLogDerivative i B
      let extra' := fun i => dualAdjoint A⁻¹ (extra i)
      A * P' * B = P ∧ coefficients P'.coord 0 = coefficients P.coord 0 ∧
        P'.coord ∈ gradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) ∧
        (∀ α, coefficients P'.coord α ∈ U) ∧
        (∀ α, coefficients (VectorPolynomial.map
          ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) P'.coord) α ∈ (E ⊓ V).baseChange ℝ) ∧
        (∀ d < j, VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w d).restrictScalars ℚ) P'.coord =
          VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w d).restrictScalars ℚ) P.coord) ∧
        PolynomialDerivativeSystemMod ((V.baseChange ℝ).restrictScalars ℚ) P' small' rational' extra' ∧
        (∀ i, small' i ∈ shiftedGradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) 1 ∧
          rational' i ∈ shiftedGradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) 1) ∧
        (∀ i α, coefficients (small' i) α ∈ V.baseChange ℝ ⊔ (F.realLayer (j + 1)).toSubmodule ∧
          coefficients (rational' i) α ∈ V.baseChange ℝ ⊔ (F.realLayer (j + 1)).toSubmodule) ∧
        (∀ α, basisGradeProjection (b.baseChange ℝ) w 1 (coefficients P'.coord α) ∈ K) ∧
        (∀ α d, 2 ≤ d → d < j + 1 →
          basisGradeProjection (b.baseChange ℝ) w d (coefficients P'.coord α) ∈ V.baseChange ℝ) ∧
        (∀ α k, k ∈ K → ⁅coefficients P'.coord α, k⁆ ∈
          V.baseChange ℝ ⊔ (F.realLayer (j + 1)).toSubmodule) ∧
        ∀ i α, coefficients (extra' i - VectorPolynomial.map
          ((basisGradeProjection (b.baseChange ℝ) w 1).restrictScalars ℚ)
          ((MvPolynomial.pderiv i).toLinearMap.rTensor (ℝ ⊗[ℚ] L) P'.coord)) α ∈
            V.baseChange ℝ ⊔ (F.realLayer (j + 1)).toSubmodule := by
  let Uq : LieSubalgebra ℚ (ℝ ⊗[ℚ] L) :=
    { U.toSubmodule.restrictScalars ℚ with lie_mem' := fun hx hy => U.lie_mem hx hy }
  let π := VectorPolynomial.map (σ := σ) ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ)
  have hjpos : 0 < j := by omega
  have hsplit := F.formal_current_layer_derivative_equation_mod b w hlayers hs U (V.baseChange ℝ) K
    hUV hV hj P hPU hK hlower hbracket small rational extra hrational hextra hsystem
  have h := F.exists_controlled_current_layer_polynomial_step b w hlayers Uq e f (hgraded.baseChange b w)
    hjpos hE hEU hH hl hA he hp hrows hcols hHp hlp T hT P.coord (π P.coord) hPU hPgraded rfl
    (fun α => by rw [coefficients_map]; exact hPE α) (fun i => π (small i)) (fun i => π (rational i))
    (fun i => shifted_one_projection_homogeneous (b.baseChange ℝ) w _ (hSgraded i) hjpos)
    (fun i => shifted_one_projection_homogeneous (b.baseChange ℝ) w _ (hRgraded i) hjpos)
    hsplit hM hbudget
    (fun i α n => (norm_le_pi_norm (realQuotientCoordinateMap f (coefficients (π (small i)) α)) n).trans (hslow i α)) hgrid
  obtain ⟨m, a, c, Pnew, hm, hmp, hac, hahom, hchom, hanorm, hcgrid,
    hremove, _, hconstant, hnewgraded, hnewU, hnewV, hbelow⟩ := h
  let A : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot := ⟨a⟩
  let B : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot := ⟨c⟩
  let P' := A⁻¹ * P * B⁻¹
  have hcoord : P'.coord = Pnew := hremove.symm
  have hApure : ∀ α, basisGradeProjection (b.baseChange ℝ) w j (coefficients A.coord α) = coefficients A.coord α :=
    fun α => hE _ (hac α).1
  have hBpure : ∀ α, basisGradeProjection (b.baseChange ℝ) w j (coefficients B.coord α) = coefficients B.coord α :=
    fun α => hE _ (hac α).2
  have hAU : ∀ α, coefficients A.coord α ∈ Uq := fun α => hEU _ (hac α).1
  have hBU : ∀ α, coefficients B.coord α ∈ Uq := fun α => hEU _ (hac α).2
  have hAlayer : ∀ α, coefficients A.coord α ∈ F.realification.layer j := by
    intro α
    rw [← hApure α]
    exact F.realGradeProjection_mem_layer b w hlayers j _
  have hBlayer : ∀ α, coefficients B.coord α ∈ F.realification.layer j := by
    intro α
    rw [← hBpure α]
    exact F.realGradeProjection_mem_layer b w hlayers j _
  let C : ℝ := (((Fintype.card μ : ℝ) + 1) * (Q + 1)) *
    (((Fintype.card ν : ℝ) + 1) * (J + 1)) * Real.exp ((p + 2) ^ 18 + p)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hAnorm : ∀ α, ‖realQuotientCoordinateMap f (coefficients A.coord α)‖ ≤ C / monomialScale T α := by
    intro α
    calc
      _ ≤ (((Fintype.card μ : ℝ) + 1) * (Q + 1)) * ‖(b.baseChange ℝ).equivFun (coefficients a α)‖ :=
        realQuotientCoordinateMap_norm_bound b f hf _
      _ ≤ (((Fintype.card μ : ℝ) + 1) * (Q + 1)) *
          ((((Fintype.card ν : ℝ) + 1) * (J + 1)) * Real.exp ((p + 2) ^ 18 + p) / monomialScale T α) :=
        mul_le_mul_of_nonneg_left (hanorm α) (by positivity)
      _ = C / monomialScale T α := by dsimp [C]; ring
  let n := matrixDenominator (quotientCoordinateMatrix b f) * (matrixDenominator (bracketLiftMatrix b e) * m)
  have hn : 0 < n := Nat.mul_pos (matrixDenominator_pos _) (Nat.mul_pos (matrixDenominator_pos _) hm)
  have hBgrid : ∀ α, realQuotientCoordinateMap f (coefficients B.coord α) ∈ realDenominatorGrid n :=
    fun α => realQuotientCoordinateMap_grid b f _ _ (hcgrid α)
  have hden' : ((l * n : ℕ) : ℝ) ≤ Real.exp q := by
    calc
      _ = ((l * matrixDenominator (quotientCoordinateMatrix b f) *
          matrixDenominator (bracketLiftMatrix b e) : ℕ) : ℝ) * (m : ℝ) := by
        dsimp [n]
        push_cast
        ring
      _ ≤ ((l * matrixDenominator (quotientCoordinateMatrix b f) *
          matrixDenominator (bracketLiftMatrix b e) : ℕ) : ℝ) * Real.exp ((p + 2) ^ 36) :=
        mul_le_mul_of_nonneg_left hmp (by positivity)
      _ ≤ Real.exp q := hden
  have hnew : ∀ α, coefficients (π P'.coord) α ∈ V.baseChange ℝ := by
    intro α
    rw [hcoord]
    exact Submodule.baseChange_mono ℝ inf_le_right (hnewV α)
  have hvanish := F.current_correction_derivative_terms_vanish b w hlayers hs V f hjpos P A B
    hApure hBpure hahom small rational hsplit hnew hq hC hrowsq hl hn hden' hsize T hTq hslow hgrid hAnorm hBgrid
  have hadvance := F.formal_current_derivative_advance b w hlayers Uq (V.baseChange ℝ) hUV hV j A B
    hAU hBU hAlayer hBlayer small rational hsmall hrational hvanish
  have hAgraded := homogeneous_mem_gradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1)
    j a hahom hApure
  have hBgraded := homogeneous_mem_gradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1)
    j c hchom hBpure
  have hlog := F.formal_correction_advances_log_conditions b w hlayers hj (V.baseChange ℝ) K
    P A B hAlayer hBlayer hK hlower hnew
  have hWiff (x : ℝ ⊗[ℚ] L) :
      x ∈ (V.baseChange ℝ).restrictScalars ℚ ⊔ F.realification.layer (j + 1) ↔
        x ∈ V.baseChange ℝ ⊔ (F.realLayer (j + 1)).toSubmodule := by
    change x ∈ (V.baseChange ℝ).restrictScalars ℚ ⊔
      (F.realLayer (j + 1)).toSubmodule.restrictScalars ℚ ↔ _
    rw [← Submodule.restrictScalars_sup]
    rfl
  have hbracket' : ∀ α k, k ∈ K → ⁅coefficients P'.coord α, k⁆ ∈
      V.baseChange ℝ ⊔ (F.realLayer (j + 1)).toSubmodule := by
    intro α k hk
    exact (hWiff _).mp (F.realification.formal_correction_preserves_bracket_remainder
      ((V.baseChange ℝ).restrictScalars ℚ) j P A B hAlayer hBlayer k
      (fun β => (hWiff _).mpr (hbracket β k hk)) α)
  refine ⟨m, A, B, hm, hmp, hac, hahom, hchom, hanorm, hcgrid, ?_, ?_, ?_, ?_, ?_, ?_,
    PolynomialDerivativeSystemMod.remove Uq ((V.baseChange ℝ).restrictScalars ℚ) hUV P A B hAU
      small rational extra hsystem, ?_, hadvance, hlog.1, hlog.2, hbracket',
    F.formal_correction_preserves_horizontal_extra b w hlayers hs hj (V.baseChange ℝ)
      P A B hAlayer hBlayer extra hextra⟩
  · group
  · change coefficients P'.coord 0 = _
    rw [hcoord]
    exact hconstant
  · change P'.coord ∈ _
    rw [hcoord]
    exact hnewgraded
  · intro α
    change coefficients P'.coord α ∈ _
    rw [hcoord]
    exact hnewU α
  · intro α
    change coefficients (π P'.coord) α ∈ _
    rw [hcoord]
    exact hnewV α
  · intro d hd
    change VectorPolynomial.map _ P'.coord = _
    rw [hcoord]
    exact hbelow d hd
  · intro i
    exact polynomial_derivative_removal_preserves_shifted_grading (b.baseChange ℝ) w (hgraded.baseChange b w)
      i A B (small i) (rational i) hAgraded hBgraded (hSgraded i) (hRgraded i)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

theorem exists_uniform_formal_current_layer_step :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L μ ι ν σ : Type*} [LieRing L] [LieAlgebra ℚ L]
    [Fintype μ] [Fintype ι] [Fintype ν] [Fintype σ] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis μ ℚ L) (w : μ → ℕ)
    (_hlayers : ∀ d, F.layer d = Submodule.span ℚ (b '' {i | d ≤ w i}))
    {E V : Submodule ℚ L}
    (_hgraded : BasisHomogeneousBrackets b w) (_hs : 2 ≤ s)
    (U : LieSubalgebra ℝ (ℝ ⊗[ℚ] L)) (K : Submodule ℝ (ℝ ⊗[ℚ] L))
    (_hUV : ∀ u ∈ U, ∀ v ∈ V.baseChange ℝ, ⁅u, v⁆ ∈ V.baseChange ℝ)
    (_hV : BasisGradedSubmodule (b.baseChange ℝ) w (V.baseChange ℝ))
    (e : Basis ν ℚ E) (f : Basis ι ℚ (L ⧸ V))
    {j H J Q l : ℕ} (_hj : 2 ≤ j)
    (_hE : ∀ x ∈ E.baseChange ℝ, basisGradeProjection (b.baseChange ℝ) w j x = x)
    (_hEU : ∀ x ∈ E.baseChange ℝ, x ∈ U)
    (_hH : 1 ≤ H) (_hl : 0 < l)
    (_hA : ∀ i n, RationalHeightLE (subspaceQuotientMatrix e f i n) H)
    (_he : ∀ i n, RationalHeightLE (b.repr (e n : L) i) J)
    (_hf : ∀ i n, RationalHeightLE (f.repr (V.mkQ (b n)) i) Q)
    {p M : ℝ} (_hp : 0 ≤ p) (_hM : 0 ≤ M)
    (_hambient : (Fintype.card μ : ℝ) ≤ p) (_hrows : (Fintype.card ι : ℝ) ≤ p)
    (_hcols : (Fintype.card ν : ℝ) ≤ p) (_hvariables : (Fintype.card σ : ℝ) ≤ p)
    (_hjp : (j : ℝ) ≤ p)
    (_hHp : (H : ℝ) ≤ Real.exp p) (_hJp : (J : ℝ) ≤ Real.exp p) (_hQp : (Q : ℝ) ≤ Real.exp p)
    (_hlp : (l : ℝ) ≤ Real.exp p) (_hMp : M ≤ Real.exp p)
    (T : σ → ℝ) (_hT : ∀ i, Real.exp ((p + C) ^ C) ≤ T i)
    (P : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot)
    (_hPU : ∀ α, coefficients P.coord α ∈ U)
    (_hPgraded : P.coord ∈ gradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1))
    (_hPE : ∀ α, basisGradeProjection (b.baseChange ℝ) w j (coefficients P.coord α) ∈ E.baseChange ℝ)
    (_hK : ∀ α, basisGradeProjection (b.baseChange ℝ) w 1 (coefficients P.coord α) ∈ K)
    (_hlower : ∀ α d, 2 ≤ d → d < j →
      basisGradeProjection (b.baseChange ℝ) w d (coefficients P.coord α) ∈ V.baseChange ℝ)
    (_hbracket : ∀ α k, k ∈ K →
      ⁅coefficients P.coord α, k⁆ ∈ V.baseChange ℝ ⊔ (F.realLayer (j + 1)).toSubmodule)
    (small rational extra : σ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (_hsmall : ∀ i α, coefficients (small i) α ∈ V.baseChange ℝ ⊔ (F.realLayer j).toSubmodule)
    (_hrational : ∀ i α, coefficients (rational i) α ∈ V.baseChange ℝ ⊔ (F.realLayer j).toSubmodule)
    (_hextra : ∀ i α, coefficients (extra i - VectorPolynomial.map
      ((basisGradeProjection (b.baseChange ℝ) w 1).restrictScalars ℚ)
      ((MvPolynomial.pderiv i).toLinearMap.rTensor (ℝ ⊗[ℚ] L) P.coord)) α ∈
        V.baseChange ℝ ⊔ (F.realLayer (j + 1)).toSubmodule)
    (_hsystem : PolynomialDerivativeSystemMod ((V.baseChange ℝ).restrictScalars ℚ) P small rational extra)
    (_hSgraded : ∀ i, small i ∈ shiftedGradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) 1)
    (_hRgraded : ∀ i, rational i ∈ shiftedGradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) 1)
    (_hslow : ∀ i α, ‖realQuotientCoordinateMap f (coefficients
      (VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) (small i)) α)‖ ≤
        M / (T i * monomialScale T α))
    (_hgrid : ∀ i α, realQuotientCoordinateMap f (coefficients
      (VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) (rational i)) α) ∈
        realDenominatorGrid l),
    ∃ (n : ℕ) (A B : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot),
      0 < n ∧ (n : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
      (∀ α, coefficients A.coord α ∈ E.baseChange ℝ ∧ coefficients B.coord α ∈ E.baseChange ℝ) ∧
      (∀ α, Finsupp.weight (fun _ : σ => (1 : ℕ)) α ≠ j → coefficients A.coord α = 0) ∧
      (∀ α, Finsupp.weight (fun _ : σ => (1 : ℕ)) α ≠ j → coefficients B.coord α = 0) ∧
      (∀ α, ‖(b.baseChange ℝ).equivFun (coefficients A.coord α)‖ ≤
        Real.exp ((p + C) ^ C) / monomialScale T α) ∧
      (∀ α, (b.baseChange ℝ).equivFun (coefficients B.coord α) ∈
        realDenominatorGrid n) ∧
      let P' := A⁻¹ * P * B⁻¹
      let small' := fun i => dualAdjoint A⁻¹ (small i - formalLogDerivative i A)
      let rational' := fun i => dualAdjoint B (rational i) - formalLogDerivative i B
      let extra' := fun i => dualAdjoint A⁻¹ (extra i)
      A * P' * B = P ∧ coefficients P'.coord 0 = coefficients P.coord 0 ∧
        P'.coord ∈ gradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) ∧
        (∀ α, coefficients P'.coord α ∈ U) ∧
        (∀ α, coefficients (VectorPolynomial.map
          ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) P'.coord) α ∈ (E ⊓ V).baseChange ℝ) ∧
        (∀ d < j, VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w d).restrictScalars ℚ) P'.coord =
          VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w d).restrictScalars ℚ) P.coord) ∧
        PolynomialDerivativeSystemMod ((V.baseChange ℝ).restrictScalars ℚ) P' small' rational' extra' ∧
        (∀ i, small' i ∈ shiftedGradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) 1 ∧
          rational' i ∈ shiftedGradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) 1) ∧
        (∀ i α, coefficients (small' i) α ∈ V.baseChange ℝ ⊔ (F.realLayer (j + 1)).toSubmodule ∧
          coefficients (rational' i) α ∈ V.baseChange ℝ ⊔ (F.realLayer (j + 1)).toSubmodule) ∧
        (∀ α, basisGradeProjection (b.baseChange ℝ) w 1 (coefficients P'.coord α) ∈ K) ∧
        (∀ α d, 2 ≤ d → d < j + 1 →
          basisGradeProjection (b.baseChange ℝ) w d (coefficients P'.coord α) ∈ V.baseChange ℝ) ∧
        (∀ α k, k ∈ K → ⁅coefficients P'.coord α, k⁆ ∈
          V.baseChange ℝ ⊔ (F.realLayer (j + 1)).toSubmodule) ∧
        ∀ i α, coefficients (extra' i - VectorPolynomial.map
          ((basisGradeProjection (b.baseChange ℝ) w 1).restrictScalars ℚ)
          ((MvPolynomial.pderiv i).toLinearMap.rTensor (ℝ ⊗[ℚ] L) P'.coord)) α ∈
            V.baseChange ℝ ⊔ (F.realLayer (j + 1)).toSubmodule := by
  obtain ⟨C, hC, hCbound⟩ := exists_current_layer_uniform_budget
  refine ⟨C, hC, ?_⟩
  intro L μ ι ν σ _ _ _ _ _ _ s F b w hlayers E V
    hgraded hs U K hUV hV e f j H J Q l hj hE hEU hH hl hA he hf
    p M hp hM hambient hrows hcols hvariables hjp hHp hJp hQp hlp hMp T hT
    P hPU hPgraded hPE hK hlower hbracket small rational extra hsmall hrational hextra
    hsystem hSgraded hRgraded hslow hgrid
  let t := currentLayerConstructionBudget p
  let q := currentLayerRemovalBudget p
  have ht : 0 ≤ t := currentLayerConstructionBudget_nonneg hp
  have hq : 0 ≤ q := currentLayerRemovalBudget_nonneg hp
  have hpt : p ≤ t := le_currentLayerConstructionBudget hp
  have hEt : Real.exp p ≤ Real.exp t := Real.exp_le_exp.mpr hpt
  have hconstruction := current_layer_construction_budget_bounds hM (Fintype.card σ) j l
    hvariables (by omega) hjp hlp hMp
  have hpplus : Real.exp p ≤ Real.exp ((p + 2) ^ 1) := by
    apply Real.exp_le_exp.mpr
    simp only [pow_one]
    linarith
  have hD := matrixDenominator_le_exp_power (quotientCoordinateMatrix b f) hp 1 hrows hambient (fun i n => by
    have hden : (((quotientCoordinateMatrix b f i n).den) : ℝ) ≤ Q := Nat.cast_le.mpr (hf i n).2
    exact (hden.trans hQp).trans hpplus)
  have hEden := matrixDenominator_le_exp_power (bracketLiftMatrix b e) hp 1 hambient hcols (fun i n => by
    have hden : (((bracketLiftMatrix b e i n).den) : ℝ) ≤ J := Nat.cast_le.mpr (he i n).2
    exact (hden.trans hJp).trans hpplus)
  obtain ⟨hpq, hden, hsize, _, haCap, hbCap⟩ := current_layer_removal_budget_bounds hp
    (Fintype.card μ) (Fintype.card ν) j J Q l
    (matrixDenominator (quotientCoordinateMatrix b f)) (matrixDenominator (bracketLiftMatrix b e))
    hambient hcols hjp hJp hQp hlp hMp hD hEden
  have hCval : separationBudget t + separationBudget q + q ≤ (p + C) ^ C := hCbound p hp
  have hst := separationBudget_nonneg ht
  have hsq := separationBudget_nonneg hq
  have htCut : separationBudget t ≤ (p + C) ^ C := by linarith
  have hqCut : separationBudget q ≤ (p + C) ^ C := by linarith
  have hqBound : q ≤ (p + C) ^ C := by linarith
  have hTt : ∀ i, Real.exp (separationBudget t) ≤ T i :=
    fun i => (Real.exp_le_exp.mpr htCut).trans (hT i)
  have hTq : ∀ i, Real.exp (separationBudget q) ≤ T i :=
    fun i => (Real.exp_le_exp.mpr hqCut).trans (hT i)
  have hTpos : ∀ i, 0 < T i := fun i => (Real.exp_pos _).trans_le (hT i)
  have hstep := F.exists_controlled_formal_current_layer_step b w hlayers (p := t) (q := q)
    hgraded hs U K hUV hV e f hj hE hEU hH hl hA he hf ht hq hM
    (hrows.trans hpt) (hcols.trans hpt) (hHp.trans hEt) hconstruction.1 hconstruction.2
    (hrows.trans hpq) hden hsize T hTt hTq P hPU hPgraded hPE hK hlower hbracket
    small rational extra hsmall hrational hextra hsystem hSgraded hRgraded hslow hgrid
  obtain ⟨m, A, B, hm, hmp, hAB, hAhom, hBhom, hAnorm, hBgrid,
    hprod, hconstant, hnewgraded, hnewU, hnewV, hbelow, hnewsystem, hnewshift,
    hnewderivative, hnewK, hnewlower, hnewbracket, hnewextra⟩ := hstep
  let n := matrixDenominator (bracketLiftMatrix b e) * m
  have hn : 0 < n := Nat.mul_pos (matrixDenominator_pos _) hm
  have hnbound : (n : ℝ) ≤ Real.exp ((p + C) ^ C) := by
    calc
      _ = (matrixDenominator (bracketLiftMatrix b e) : ℝ) * (m : ℝ) := by dsimp [n]; rw [Nat.cast_mul]
      _ ≤ (matrixDenominator (bracketLiftMatrix b e) : ℝ) * Real.exp ((t + 2) ^ 36) :=
        mul_le_mul_of_nonneg_left hmp (Nat.cast_nonneg _)
      _ ≤ Real.exp q := hbCap
      _ ≤ _ := Real.exp_le_exp.mpr hqBound
  refine ⟨n, A, B, hn, hnbound, hAB, hAhom, hBhom, ?_, hBgrid,
    hprod, hconstant, hnewgraded, hnewU, hnewV, hbelow, hnewsystem, hnewshift,
    hnewderivative, hnewK, hnewlower, hnewbracket, hnewextra⟩
  intro α
  exact (hAnorm α).trans (div_le_div_of_nonneg_right
    (haCap.trans (Real.exp_le_exp.mpr hqBound)) (monomialScale_pos T hTpos α).le)

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.NativePolynomialOrbit
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (w : σ → ℕ)

noncomputable def nativePolynomialOrbit (g : F.RealAdaptedPolynomialGroup w) :
    F.realification.PolynomialOrbit w :=
  polynomialOrbitOfLog (F.realAdaptedPolynomialMap w g.coord)
    (F.realAdaptedPolynomialMap_adapted w g.coord)

@[simp] theorem nativePolynomialOrbit_log (g : F.RealAdaptedPolynomialGroup w) :
    (F.nativePolynomialOrbit w g).log = F.realAdaptedPolynomialMap w g.coord := rfl

theorem nativePolynomialOrbit_surjective (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})) :
    Function.Surjective (F.nativePolynomialOrbit w) := by
  intro q
  obtain ⟨g, hg⟩ := F.realAdaptedPolynomialGroupHom_surjective w b ω hF ⟨⟨q.log, q.property⟩⟩
  refine ⟨g, ?_⟩
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  exact congrArg (fun z : (F.realification.adaptedPolynomialFiltration w).Group => z.coord.val) hg

variable (F : NilpotentLieFiltration L (s + 1))

noncomputable def nativeReducedPolynomialOrbit (g : F.RealAdaptedPolynomialGroup w) :
    F.quotientTop.realification.PolynomialOrbit w :=
  F.realQuotientPolynomialOrbit (F.layerIdeal (s + 1)) le_rfl (F.nativePolynomialOrbit w g)

theorem nativeReducedPolynomialOrbit_log (g : F.RealAdaptedPolynomialGroup w) :
    (F.nativeReducedPolynomialOrbit w g).log =
      F.quotientTop.realAdaptedPolynomialMap w
        ((F.quotientTopPolynomialMap w).toLinearMap.baseChange ℝ g.coord) := by
  exact (F.realFilteredPolynomialMap_polynomial F.quotientTop
    (lieQuotientMap (F.layerIdeal (s + 1)))
    (fun _ _ hx => F.quotientLie_mem _ le_rfl hx) w g.coord).symm

theorem nativeReducedPolynomialOrbit_symbol
    (b : Basis ι ℚ (L ⧸ F.layerIdeal (s + 1))) (ω : ι → ℕ)
    (hF : ∀ j, F.quotientTop.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (g : F.RealAdaptedPolynomialGroup w) :
    F.quotientTop.realPolynomialSymbolHom b ω hF w
      ⟨⟨(F.nativeReducedPolynomialOrbit w g).log,
        (F.nativeReducedPolynomialOrbit w g).property⟩⟩ =
      F.adaptedReducedRealSymbolHom w g := by
  apply NilpotentLieBCHGroup.ext
  change F.quotientTop.realSymbolOfPolynomial b ω hF w
    (F.nativeReducedPolynomialOrbit w g).log = _
  rw [F.nativeReducedPolynomialOrbit_log,
    F.quotientTop.realSymbolOfPolynomial_realAdaptedPolynomialMap]
  have hmap : (F.quotientTop.polynomialSymbolMap w).toLinearMap.comp
      (F.quotientTopPolynomialMap w).toLinearMap = (F.adaptedReducedSymbolMap w).toLinearMap := by
    apply LinearMap.ext
    intro p
    rfl
  change (F.quotientTop.polynomialSymbolMap w).toLinearMap.baseChange ℝ
    ((F.quotientTopPolynomialMap w).toLinearMap.baseChange ℝ g.coord) =
      (F.adaptedReducedSymbolMap w).toLinearMap.baseChange ℝ g.coord
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hmap]

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.FormalPolynomialOperationBounds
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

theorem exists_formal_polynomial_operation_bound (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι L : Type*} [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (_hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (H : ℕ) (p : ℝ), 1 ≤ H → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (b.repr ⁅b i, b j⁆ k) H) →
      ∀ (T : σ → ℝ), (∀ i, 0 < T i) →
      (∀ A : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot,
        A.coord ∈ F.realification.adaptedLieSubalgebra (fun _ => 1) →
        CoefficientBound (b.baseChange ℝ) T (Real.exp ((p + 2) ^ a)) A.coord →
        ∀ M : ℝ, 0 ≤ M → ∀ Q : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L),
        Q ∈ F.realification.adaptedLieSubalgebra (fun _ => 1) →
        CoefficientBound (b.baseChange ℝ) T M Q →
        CoefficientBound (b.baseChange ℝ) T (Real.exp ((p + C) ^ C) * M) (dualAdjoint A Q)) ∧
      (∀ A : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot,
        A.coord ∈ F.realification.adaptedLieSubalgebra (fun _ => 1) →
        CoefficientBound (b.baseChange ℝ) T (Real.exp ((p + 2) ^ a)) A.coord →
        ∀ i : σ, CoefficientBound (b.baseChange ℝ) T
          (Real.exp ((p + C) ^ C) * ((s : ℝ) * Real.exp ((p + 2) ^ a) / T i))
          (formalLogDerivative i A)) := by
  obtain ⟨C, hC, hoperations⟩ := exists_scaled_polynomial_dual_bound s a
  refine ⟨C, hC, ?_⟩
  intro σ ι L _ _ _ _ F b ω hF H p hH hp hι hσ hHp hc T hT
  classical
  have hN : (1 : ℝ) ≤ Real.exp ((p + 2) ^ a) := Real.one_le_exp (by positivity)
  have hops := hoperations F b ω hF (fun _ : σ => 1) (fun _ => Nat.zero_lt_one)
    H p hH hp hι hσ hHp hc T hT
  constructor
  · intro A hA hAbound M hM Q hQ hQbound
    obtain ⟨x, hx⟩ := F.exists_real_adapted_representation b ω hF (fun _ : σ => 1) A.coord hA
    obtain ⟨y, hy⟩ := F.exists_real_adapted_representation b ω hF (fun _ : σ => 1) Q hQ
    let G : F.RealAdaptedPolynomialGroup (fun _ : σ => 1) := ⟨x⟩
    have hG : F.realFullPolynomialHom (fun _ : σ => 1) G = A := NilpotentLieBCHGroup.ext hx
    have hxbound : F.RealAdaptedCoefficientBound b ω hF (fun _ : σ => 1) T (Real.exp ((p + 2) ^ a)) x := by
      apply (F.realAdaptedCoefficientBound_iff_formal b ω hF _ T hT (Real.exp_nonneg _) x).mpr
      rwa [hx]
    have hybound : F.RealAdaptedCoefficientBound b ω hF (fun _ : σ => 1) T M y := by
      apply (F.realAdaptedCoefficientBound_iff_formal b ω hF _ T hT hM y).mpr
      rwa [hy]
    have hunit : ∀ z, F.RealAdaptedCoefficientBound b ω hF (fun _ : σ => 1) T 1 z →
        F.RealAdaptedCoefficientBound b ω hF (fun _ : σ => 1) T (Real.exp ((p + C) ^ C)) (dualAdjoint G z) := by
      intro z hz
      exact hops.2 G z hxbound (F.realAdaptedCoefficientBound_mono b ω hF _ T hT hN z hz)
    have hout : F.RealAdaptedCoefficientBound b ω hF (fun _ : σ => 1) T
        (Real.exp ((p + C) ^ C) * M) (dualAdjoint G y) :=
      weighted_linear_bound_of_unit
        ((F.adaptedMonomialBasis b ω hF (fun _ : σ => 1)).baseChange ℝ)
        ((F.adaptedMonomialBasis b ω hF (fun _ : σ => 1)).baseChange ℝ)
        (fun z => monomialScale T z.val.1) (fun z => monomialScale T z.val.1)
        (dualAdjointRealLinearEquiv G).toLinearMap _ hunit hM y hybound
    have hf := (F.realAdaptedCoefficientBound_iff_formal b ω hF _ T hT
      (mul_nonneg (Real.exp_nonneg _) hM) _).mp hout
    rw [F.realAdaptedAdjoint_eq_formal, hG, hy] at hf
    exact hf
  · intro A hA hAbound i
    obtain ⟨x, hx⟩ := F.exists_real_adapted_representation b ω hF (fun _ : σ => 1) A.coord hA
    have hxbound : F.RealAdaptedCoefficientBound b ω hF (fun _ : σ => 1) T (Real.exp ((p + 2) ^ a)) x := by
      apply (F.realAdaptedCoefficientBound_iff_formal b ω hF _ T hT (Real.exp_nonneg _) x).mpr
      rwa [hx]
    let Φ := dualRealLogarithmicDifferential
      (hnil := (F.adaptedPolynomialFiltration (fun _ : σ => 1)).realification.lowerCentralSeries_eq_bot) x
    have hunit : ∀ y, F.RealAdaptedCoefficientBound b ω hF (fun _ : σ => 1) T 1 y →
        F.RealAdaptedCoefficientBound b ω hF (fun _ : σ => 1) T (Real.exp ((p + C) ^ C)) (Φ y) := by
      intro y hy
      have hy' := F.realAdaptedCoefficientBound_mono b ω hF _ T hT hN y hy
      change F.RealAdaptedCoefficientBound b ω hF (fun _ : σ => 1) T (Real.exp ((p + C) ^ C))
        (dualLogDerivative ⟨dualConstantLie x + dualInfinitesimal y⟩)
      apply hops.1
      · simpa only [map_add, dualBaseLinear_constant, dualBaseLinear_infinitesimal, add_zero] using hxbound
      · simpa only [map_add, dualTangentLinear_constant, dualTangentLinear_infinitesimal, zero_add] using hy'
    have hderivative := F.realAdaptedDirectionalDerivative_single_bound b ω hF T hT
      (Real.exp_nonneg _) x hxbound i
    have hfactor : 0 ≤ (s : ℝ) * Real.exp ((p + 2) ^ a) / T i :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _)) (hT i).le
    have hout : F.RealAdaptedCoefficientBound b ω hF (fun _ : σ => 1) T
        (Real.exp ((p + C) ^ C) * ((s : ℝ) * Real.exp ((p + 2) ^ a) / T i))
        (F.realAdaptedLogDerivative (Pi.single i 1) x) :=
      weighted_linear_bound_of_unit
        ((F.adaptedMonomialBasis b ω hF (fun _ : σ => 1)).baseChange ℝ)
        ((F.adaptedMonomialBasis b ω hF (fun _ : σ => 1)).baseChange ℝ)
        (fun z => monomialScale T z.val.1) (fun z => monomialScale T z.val.1)
        Φ _ hunit hfactor _ hderivative
    have hf := (F.realAdaptedCoefficientBound_iff_formal b ω hF _ T hT
      (mul_nonneg (Real.exp_nonneg _) hfactor) _).mp hout
    rw [F.realAdaptedLogDerivative_eq_formal, hx] at hf
    exact hf

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.RealReducedSquarePolynomial
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module NilpotentLieBCHGroup VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (w : σ → ℕ)

theorem adaptedReducedRealSymbolHom_square_diagonal (g : F.RealAdaptedPolynomialGroup w) :
    F.squareFiltration.adaptedReducedRealSymbolHom w (F.realSquareDiagonalPolynomialHom w g) =
      F.reducedSquareRealDiagonalHom w (F.adaptedReducedRealSymbolHom w g) := by
  have hcomp : (F.squareFiltration.adaptedReducedSymbolMap w).toLinearMap.comp
      (F.squareDiagonalPolynomialMap w).toLinearMap =
        (F.reducedSquareDiagonalSymbolMap w).toLinearMap.comp (F.adaptedReducedSymbolMap w).toLinearMap := by
    apply LinearMap.ext
    intro p
    change F.reducedSquareSymbolMap w
        (F.squareFiltration.polynomialSymbolMap w (F.squareDiagonalPolynomialMap w p)) =
      F.reducedSquareDiagonalSymbolMap w (F.quotientTopSymbolMap w (F.polynomialSymbolMap w p))
    rw [← F.squareDiagonalSymbolMap_symbol, F.reducedSquareDiagonalSymbolMap_quotient]
  apply NilpotentLieBCHGroup.ext
  change (F.squareFiltration.adaptedReducedSymbolMap w).toLinearMap.baseChange ℝ
    ((F.squareDiagonalPolynomialMap w).toLinearMap.baseChange ℝ g.coord) =
      (F.reducedSquareDiagonalSymbolMap w).toLinearMap.baseChange ℝ
        ((F.adaptedReducedSymbolMap w).toLinearMap.baseChange ℝ g.coord)
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hcomp, LinearMap.baseChange_comp,
    LinearMap.comp_apply]

theorem adaptedReducedRealSymbolHom_square_relative (hw : ∀ i, 0 < w i)
    (x : ℝ ⊗[ℚ] F.normalizedRelativeSubmodule w) :
    F.squareFiltration.adaptedReducedRealSymbolHom w (F.realRelativeSquarePolynomial w hw x) =
      (⟨F.realReducedRelativeSquareSymbolMap w hw x⟩ :
        F.squareFiltration.quotientTop.RealPolynomialSymbolGroup w) := by
  have hcomp : (F.squareFiltration.adaptedReducedSymbolMap w).toLinearMap.comp
      (F.relativeSquareLift w hw) = F.reducedRelativeSquareSymbolMap w hw := by
    apply LinearMap.ext
    intro p
    rfl
  apply NilpotentLieBCHGroup.ext
  change (F.squareFiltration.adaptedReducedSymbolMap w).toLinearMap.baseChange ℝ
    ((F.relativeSquareLift w hw).baseChange ℝ x) = (F.reducedRelativeSquareSymbolMap w hw).baseChange ℝ x
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hcomp]

theorem adaptedReducedRealSymbolHom_square_projection
    (r : F.squareFiltration.RealAdaptedPolynomialGroup w) :
    F.reducedSquareRealSymbolHom w (F.squareFiltration.adaptedReducedRealSymbolHom w r) =
      F.adaptedReducedRealSymbolHom w (F.realSquareSndPolynomialHom w r) := by
  have hcomp : (F.reducedSquareSndSymbolMap w).toLinearMap.comp
      (F.squareFiltration.adaptedReducedSymbolMap w).toLinearMap =
        (F.adaptedReducedSymbolMap w).toLinearMap.comp (F.squareSndPolynomialMap w).toLinearMap := by
    apply LinearMap.ext
    intro p
    change F.reducedSquareSndSymbolMap w
        (F.reducedSquareSymbolMap w (F.squareFiltration.polynomialSymbolMap w p)) =
      F.quotientTopSymbolMap w (F.polynomialSymbolMap w (F.squareSndPolynomialMap w p))
    rw [F.reducedSquareSndSymbolMap_quotient, F.squareSndSymbolMap_symbol]
  apply NilpotentLieBCHGroup.ext
  change (F.reducedSquareSndSymbolMap w).toLinearMap.baseChange ℝ
    ((F.squareFiltration.adaptedReducedSymbolMap w).toLinearMap.baseChange ℝ r.coord) =
      (F.adaptedReducedSymbolMap w).toLinearMap.baseChange ℝ
        ((F.squareSndPolynomialMap w).toLinearMap.baseChange ℝ r.coord)
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hcomp, LinearMap.baseChange_comp,
    LinearMap.comp_apply]

theorem realReducedRelativeSquareSymbolMap_of_square_factorization (hw : ∀ i, 0 < w i)
    (r : F.squareFiltration.RealAdaptedPolynomialGroup w) (g : F.RealAdaptedPolynomialGroup w)
    (x : ℝ ⊗[ℚ] F.normalizedRelativeSubmodule w)
    (hr : r = F.realRelativeSquarePolynomial w hw x * F.realSquareDiagonalPolynomialHom w g) :
    F.realReducedRelativeSquareSymbolMap w hw x =
      (F.reducedSquareRealRelativePart w (F.squareFiltration.adaptedReducedRealSymbolHom w r)).coord := by
  rw [hr, map_mul, F.adaptedReducedRealSymbolHom_square_relative,
    F.adaptedReducedRealSymbolHom_square_diagonal]
  let k : F.squareFiltration.quotientTop.RealPolynomialSymbolGroup w :=
    ⟨F.realReducedRelativeSquareSymbolMap w hw x⟩
  have hk : F.reducedSquareRealSymbolHom w k = 1 := by
    apply NilpotentLieBCHGroup.ext
    exact F.realReducedRelativeSquareSymbolMap_projection w hw x
  have he := F.reducedSquareRealRelativePart_of_factors w k (F.adaptedReducedRealSymbolHom w g) hk
  exact (congrArg NilpotentLieBCHGroup.coord he).symm

variable [Fintype σ] (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

include b ω hF in
theorem normalized_real_square_derivative_identity (h : σ → ℚ) (e m : ℝ ⊗[ℚ] L)
    (g : F.RealAdaptedPolynomialGroup (fun _ : σ => 1))
    (r : F.squareFiltration.RealAdaptedPolynomialGroup (fun _ : σ => 1))
    (hf : F.realAdaptedPolynomialMap (fun _ => 1) (F.realSquareFstPolynomialHom (fun _ => 1) r).coord =
      normalizedShiftLog (s + 1) h (-e) (-m) (F.realAdaptedPolynomialMap (fun _ => 1) g.coord))
    (hs : F.realAdaptedPolynomialMap (fun _ => 1) (F.realSquareSndPolynomialHom (fun _ => 1) r).coord =
      F.realAdaptedPolynomialMap (fun _ => 1) g.coord) :
    F.realFirstCoefficientDirectionMap g.coord (fun i => (h i : ℝ)) -
        F.realFirstCoefficientConstant (fun _ => 1) e -
        F.realFirstCoefficientAdjoint (fun _ => 1) g (F.realFirstCoefficientConstant (fun _ => 1) m) =
      F.realReducedRelativeCoefficient (fun _ => 1) (fun _ => Nat.zero_lt_one)
        (F.squareFiltration.adaptedReducedRealSymbolHom (fun _ => 1) r) := by
  obtain ⟨x, hx, hr, _⟩ := F.exists_real_normalized_square_factors b ω hF h e m g r hf hs
  exact F.real_normalized_square_coefficient_identity b ω hF h e m g _ x
    (F.realReducedRelativeSquareSymbolMap_of_square_factorization (fun _ => 1)
      (fun _ => Nat.zero_lt_one) r g x hr) hx

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FormalCurrentInputBounds
noncomputable section
namespace OAI

section

namespace Erdos3

open Module VectorPolynomial
open scoped TensorProduct

theorem projected_lift_residual_eq {σ μ L : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieAlgebra ℝ L] [IsScalarTower ℚ ℝ L]
    (b : Basis μ ℝ L) (w : μ → ℕ) {j : ℕ} (hj : j ≠ 1)
    (S : VectorPolynomial σ ℚ L) (k : L) (hk : basisGradeProjection b w 1 k = k) :
    map ((basisGradeProjection b w j).restrictScalars ℚ) (S - monomial 0 k) =
      map ((basisGradeProjection b w j).restrictScalars ℚ) S := by
  have hz := basisGradeProjection_other b w hj k
  rw [hk] at hz
  rw [map_sub, map_monomial]
  change map ((basisGradeProjection b w j).restrictScalars ℚ) S -
    monomial 0 (basisGradeProjection b w j k) = _
  rw [hz]
  simp only [monomial, TensorProduct.tmul_zero, sub_zero]

variable {σ κ ι μ L : Type*} [Fintype κ] [Fintype ι] [Fintype μ]
  [LieRing L] [LieAlgebra ℚ L] {V : Submodule ℚ L}

omit [Fintype μ] in
theorem projected_lift_array_homogeneous (b : Basis μ ℚ L) (w : μ → ℕ)
    (f : Basis ι ℚ (L ⧸ V)) (k : κ → L) {j : ℕ} (hj : 2 ≤ j)
    (hk : ∀ t, basisGradeProjection (b.baseChange ℝ) w 1 ((1 : ℝ) ⊗ₜ[ℚ] k t) =
      (1 : ℝ) ⊗ₜ[ℚ] k t)
    (S : κ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hS : ∀ t, S t ∈ shiftedGradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) 1) :
    ∀ α, Finsupp.weight (fun _ : σ => (1 : ℕ)) α ≠ j - 1 →
      coefficients (liftQuotientArray f (fun t =>
        map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ)
          (S t - monomial 0 ((1 : ℝ) ⊗ₜ[ℚ] k t)))) α = 0 := by
  intro α hα
  apply liftQuotientArray_coefficient_eq_zero
  intro t
  rw [projected_lift_residual_eq (b.baseChange ℝ) w (by omega) (S t) _ (hk t)]
  exact shifted_one_projection_homogeneous (b.baseChange ℝ) w (S t) (hS t) (by omega) α hα

theorem projected_lift_array_bound (b : Basis μ ℚ L) (w : μ → ℕ)
    (f : Basis ι ℚ (L ⧸ V)) (k : κ → L) {j H : ℕ} (hj : 2 ≤ j)
    (hk : ∀ t, basisGradeProjection (b.baseChange ℝ) w 1 ((1 : ℝ) ⊗ₜ[ℚ] k t) =
      (1 : ℝ) ⊗ₜ[ℚ] k t)
    (hf : ∀ i n, RationalHeightLE (f.repr (V.mkQ (b n)) i) H)
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) {M : ℝ} (hM : 0 ≤ M)
    (S : κ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hS : ∀ t α, ‖(b.baseChange ℝ).equivFun (coefficients (S t) α)‖ ≤ M / monomialScale T α) :
    ∀ α, ‖coefficients (liftQuotientArray f (fun t =>
        map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ)
          (S t - monomial 0 ((1 : ℝ) ⊗ₜ[ℚ] k t)))) α‖ ≤
      (((Fintype.card μ : ℝ) + 1) * (H + 1)) * M / monomialScale T α := by
  intro α
  let C : ℝ := ((Fintype.card μ : ℝ) + 1) * (H + 1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  apply liftQuotientArray_norm_bound f _ α (div_nonneg (mul_nonneg hC hM) (monomialScale_pos T hT α).le)
  intro t
  rw [projected_lift_residual_eq (b.baseChange ℝ) w (by omega) (S t) _ (hk t), coefficients_map]
  change ‖realQuotientCoordinateMap f
    (basisGradeProjection (b.baseChange ℝ) w j (coefficients (S t) α))‖ ≤ C * M / monomialScale T α
  calc
    _ ≤ C * ‖(b.baseChange ℝ).equivFun
        (basisGradeProjection (b.baseChange ℝ) w j (coefficients (S t) α))‖ :=
      realQuotientCoordinateMap_norm_bound b f hf _
    _ ≤ C * ‖(b.baseChange ℝ).equivFun (coefficients (S t) α)‖ :=
      mul_le_mul_of_nonneg_left (basisCoordinateProjection_norm_le (b.baseChange ℝ) {n | w n = j} _) hC
    _ ≤ C * (M / monomialScale T α) := mul_le_mul_of_nonneg_left (hS t α) hC
    _ = C * M / monomialScale T α := (mul_div_assoc C M (monomialScale T α)).symm

theorem projected_lift_array_grid (b : Basis μ ℚ L) (w : μ → ℕ)
    (f : Basis ι ℚ (L ⧸ V)) (k : κ → L) {j : ℕ} (hj : 2 ≤ j)
    (hk : ∀ t, basisGradeProjection (b.baseChange ℝ) w 1 ((1 : ℝ) ⊗ₜ[ℚ] k t) =
      (1 : ℝ) ⊗ₜ[ℚ] k t)
    (l : ℕ) (R : κ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hR : ∀ t α, (b.baseChange ℝ).equivFun (coefficients (R t) α) ∈ realDenominatorGrid l) :
    ∀ α, coefficients (liftQuotientArray f (fun t =>
        map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ)
          (R t - monomial 0 ((1 : ℝ) ⊗ₜ[ℚ] k t)))) α ∈
      realDenominatorGrid (matrixDenominator (quotientCoordinateMatrix b f) * l) := by
  intro α
  apply liftQuotientArray_grid
  intro t
  rw [projected_lift_residual_eq (b.baseChange ℝ) w (by omega) (R t) _ (hk t), coefficients_map]
  apply realQuotientCoordinateMap_grid b f l
  exact basisCoordinateProjection_real_grid (b.baseChange ℝ) {n | w n = j} l _ (hR t α)

theorem liftQuotientArray_map_neg (f : Basis ι ℚ (L ⧸ V))
    (π : (ℝ ⊗[ℚ] L) →ₗ[ℚ] (ℝ ⊗[ℚ] L))
    (R : κ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) :
    liftQuotientArray f (fun t => map π (-(R t))) = -liftQuotientArray f (fun t => map π (R t)) := by
  simp only [map_neg]
  exact liftQuotientArray_neg f _

end Erdos3

end

section

namespace Erdos3

open Module VectorPolynomial
open scoped TensorProduct

variable {L μ ι σ : Type*} [LieRing L] [LieAlgebra ℚ L]
  [Fintype μ] [Fintype ι] {V : Submodule ℚ L}

theorem projected_polynomial_coefficient_bound (b : Basis μ ℚ L) (w : μ → ℕ)
    (f : Basis ι ℚ (L ⧸ V)) (j : ℕ) {H : ℕ}
    (hf : ∀ i z, RationalHeightLE (f.repr (V.mkQ (b z)) i) H)
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) {M : ℝ} (hM : 0 ≤ M)
    (P : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) (hP : CoefficientBound (b.baseChange ℝ) T M P)
    (α : σ →₀ ℕ) :
    ‖realQuotientCoordinateMap f (coefficients
      (map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) P) α)‖ ≤
      (((Fintype.card μ : ℝ) + 1) * (H + 1)) * M / monomialScale T α := by
  rw [coefficients_map]
  let C : ℝ := ((Fintype.card μ : ℝ) + 1) * (H + 1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hb := (coefficientBound_iff_norm (b.baseChange ℝ) T hT hM P).mp hP α
  calc
    _ ≤ C * ‖(b.baseChange ℝ).equivFun
        (basisGradeProjection (b.baseChange ℝ) w j (coefficients P α))‖ :=
      realQuotientCoordinateMap_norm_bound b f hf _
    _ ≤ C * ‖(b.baseChange ℝ).equivFun (coefficients P α)‖ :=
      mul_le_mul_of_nonneg_left (basisCoordinateProjection_norm_le (b.baseChange ℝ) {z | w z = j} _) hC
    _ ≤ C * (M / monomialScale T α) := mul_le_mul_of_nonneg_left hb hC
    _ = _ := by ring

theorem projected_polynomial_coefficient_grid (b : Basis μ ℚ L) (w : μ → ℕ)
    (f : Basis ι ℚ (L ⧸ V)) (j l : ℕ)
    (P : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) (hP : CoefficientGrid (b.baseChange ℝ) l P)
    (α : σ →₀ ℕ) :
    realQuotientCoordinateMap f (coefficients
      (map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) P) α) ∈
      realDenominatorGrid (matrixDenominator (quotientCoordinateMatrix b f) * l) := by
  rw [coefficients_map]
  apply realQuotientCoordinateMap_grid b f l
  exact basisCoordinateProjection_real_grid (b.baseChange ℝ) {z | w z = j} l _ (hP α)

theorem uniform_current_layer_inputs_from_ambient (b : Basis μ ℚ L) (w : μ → ℕ)
    (f : Basis ι ℚ (L ⧸ V)) (j : ℕ) {H l : ℕ}
    (hl : 0 < l) (hf : ∀ i z, RationalHeightLE (f.repr (V.mkQ (b z)) i) H)
    {p : ℝ} (hp : 0 ≤ p) (hambient : (Fintype.card μ : ℝ) ≤ p)
    (hquotient : (Fintype.card ι : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hlp : (l : ℝ) ≤ Real.exp p)
    (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    (small rational : σ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hsmall : ∀ i, CoefficientBound (b.baseChange ℝ) T (Real.exp p / T i) (small i))
    (hrational : ∀ i, CoefficientGrid (b.baseChange ℝ) l (rational i)) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ Real.exp (bracketConstructionBudget p) ∧
      (∀ i α, ‖realQuotientCoordinateMap f (coefficients
        (map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) (small i)) α)‖ ≤
          Real.exp (bracketConstructionBudget p) / (T i * monomialScale T α)) ∧
      ∀ i α, realQuotientCoordinateMap f (coefficients
        (map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) (rational i)) α) ∈
          realDenominatorGrid n := by
  let n := matrixDenominator (quotientCoordinateMatrix b f) * l
  have hn : 0 < n := Nat.mul_pos (matrixDenominator_pos _) hl
  obtain ⟨_, _, hdenCap, hnormCap⟩ := bracket_construction_budget_bounds hp
  have hD := matrixDenominator_le_exp_power (quotientCoordinateMatrix b f) hp 1 hquotient hambient
    (fun i z => (show (((quotientCoordinateMatrix b f i z).den) : ℝ) ≤ H from Nat.cast_le.mpr (hf i z).2).trans
      (hHp.trans (Real.exp_le_exp.mpr (by simp only [pow_one]; linarith))))
  have hnbound : (n : ℝ) ≤ Real.exp (bracketConstructionBudget p) := by
    calc
      _ = (matrixDenominator (quotientCoordinateMatrix b f) : ℝ) * (l : ℝ) := Nat.cast_mul _ _
      _ ≤ Real.exp ((p + 2) ^ 3) * Real.exp p :=
        mul_le_mul hD hlp (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp ((p + 2) ^ 3 + p) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr hdenCap
  have hfactor : (((Fintype.card μ : ℝ) + 1) * (H + 1)) * Real.exp p ≤
      Real.exp (bracketConstructionBudget p) := by
    calc
      _ ≤ Real.exp (2 * p + 1) * Real.exp p :=
        mul_le_mul_of_nonneg_right (current_layer_coordinate_factor_bound hp _ H hambient hHp) (Real.exp_nonneg _)
      _ = Real.exp (3 * p + 1) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr hnormCap
  refine ⟨n, hn, hnbound, ?_, fun i α => projected_polynomial_coefficient_grid b w f j l _ (hrational i) α⟩
  intro i α
  have h := projected_polynomial_coefficient_bound b w f j hf T hT
    (div_nonneg (Real.exp_nonneg p) (hT i).le) (small i) (hsmall i) α
  calc
    _ ≤ (((Fintype.card μ : ℝ) + 1) * (H + 1)) * (Real.exp p / T i) / monomialScale T α := h
    _ = ((((Fintype.card μ : ℝ) + 1) * (H + 1)) * Real.exp p) / (T i * monomialScale T α) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hfactor (mul_nonneg (hT i).le (monomialScale_pos T hT α).le)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.UniformControlledCurrentStage
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

theorem exists_formal_derivative_removal_control (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι L : Type*} [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (_hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})),
      BasisHomogeneousBrackets b ω →
      ∀ (H : ℕ) (p : ℝ), 1 ≤ H → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (b.repr ⁅b i, b j⁆ k) H) →
      ∀ l : ℕ, 0 < l → (l : ℝ) ≤ Real.exp p →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
      ∀ (T : σ → ℝ), (∀ i, 0 < T i) →
      ∀ A B : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot,
      A.coord ∈ gradedPolynomialSubmodule (b.baseChange ℝ) ω (fun _ => 1) →
      B.coord ∈ gradedPolynomialSubmodule (b.baseChange ℝ) ω (fun _ => 1) →
      CoefficientBound (b.baseChange ℝ) T (Real.exp ((p + 2) ^ a)) A.coord →
      CoefficientGrid (b.baseChange ℝ) l B.coord →
      ∀ {κ : Type*} (S R : κ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
        (small rational : σ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)),
      (∀ k, S k ∈ shiftedGradedPolynomialSubmodule (b.baseChange ℝ) ω (fun _ => 1) 1) →
      (∀ k, R k ∈ shiftedGradedPolynomialSubmodule (b.baseChange ℝ) ω (fun _ => 1) 1) →
      (∀ i, small i ∈ shiftedGradedPolynomialSubmodule (b.baseChange ℝ) ω (fun _ => 1) 1) →
      (∀ i, rational i ∈ shiftedGradedPolynomialSubmodule (b.baseChange ℝ) ω (fun _ => 1) 1) →
      (∀ k, CoefficientBound (b.baseChange ℝ) T (Real.exp ((p + 2) ^ a)) (S k)) →
      (∀ k, CoefficientGrid (b.baseChange ℝ) l (R k)) →
      (∀ i, CoefficientBound (b.baseChange ℝ) T (Real.exp ((p + 2) ^ a) / T i) (small i)) →
      (∀ i, CoefficientGrid (b.baseChange ℝ) l (rational i)) →
      (∀ k, CoefficientBound (b.baseChange ℝ) T (Real.exp ((p + C) ^ C)) (dualAdjoint A⁻¹ (S k)) ∧
        CoefficientGrid (b.baseChange ℝ) m (dualAdjoint B (R k))) ∧
      (∀ i, CoefficientBound (b.baseChange ℝ) T (Real.exp ((p + C) ^ C) / T i)
          (dualAdjoint A⁻¹ (small i - formalLogDerivative i A)) ∧
        CoefficientGrid (b.baseChange ℝ) m (dualAdjoint B (rational i) - formalLogDerivative i B)) ∧
      (∀ k, dualAdjoint A⁻¹ (S k) ∈ shiftedGradedPolynomialSubmodule (b.baseChange ℝ) ω (fun _ => 1) 1 ∧
        dualAdjoint B (R k) ∈ shiftedGradedPolynomialSubmodule (b.baseChange ℝ) ω (fun _ => 1) 1) ∧
      ∀ i, dualAdjoint A⁻¹ (small i - formalLogDerivative i A) ∈
          shiftedGradedPolynomialSubmodule (b.baseChange ℝ) ω (fun _ => 1) 1 ∧
        dualAdjoint B (rational i) - formalLogDerivative i B ∈
          shiftedGradedPolynomialSubmodule (b.baseChange ℝ) ω (fun _ => 1) 1 := by
  obtain ⟨D, _, hbound⟩ := exists_formal_polynomial_operation_bound s a
  obtain ⟨E, _, hgrid⟩ := exists_formal_polynomial_operation_grid s
  let P : Polynomial ℕ := 2 * (Polynomial.X + Polynomial.C D) ^ D +
    (Polynomial.X + 2) ^ a + (Polynomial.X + Polynomial.C E) ^ E + Polynomial.C (s + 2)
  obtain ⟨C, hC, hCbound⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro σ ι L _ _ _ _ F b ω hF hgraded H p hH hp hι hσ hHp hc l hl hlp
  have hbig : 2 * (p + D) ^ D + (p + 2) ^ a + (p + E) ^ E + (s + 2 : ℝ) ≤ (p + C) ^ C := by
    simpa [P, Polynomial.eval₂_pow] using hCbound p hp
  let d := (p + D) ^ D
  let n := (p + 2) ^ a
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hn : 0 ≤ n := by dsimp [n]; positivity
  have he : 0 ≤ (p + E) ^ E := by positivity
  have hgridCap : (p + E) ^ E ≤ (p + C) ^ C := by
    have hs : 0 ≤ (s : ℝ) := Nat.cast_nonneg _
    change 2 * d + n + (p + E) ^ E + (s + 2 : ℝ) ≤ _ at hbig
    linarith
  have hliftCap : d + n ≤ (p + C) ^ C := by
    have hs : 0 ≤ (s : ℝ) := Nat.cast_nonneg _
    change 2 * d + n + (p + E) ^ E + (s + 2 : ℝ) ≤ _ at hbig
    linarith
  have hremCap : 2 * d + n + (s + 1 : ℝ) ≤ (p + C) ^ C := by
    change 2 * d + n + (p + E) ^ E + (s + 2 : ℝ) ≤ _ at hbig
    linarith
  have hslowCap : Real.exp d * (Real.exp n + Real.exp d * ((s : ℝ) * Real.exp n)) ≤
      Real.exp ((p + C) ^ C) := by
    have h1 : 1 ≤ Real.exp d := Real.one_le_exp hd
    calc
      _ = Real.exp d * Real.exp n * (1 + Real.exp d * s) := by ring
      _ ≤ Real.exp d * Real.exp n * (Real.exp d * (1 + s)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith
      _ = (Real.exp d * Real.exp d * Real.exp n) * (s + 1) := by ring
      _ ≤ (Real.exp d * Real.exp d * Real.exp n) * Real.exp (s + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (s + 1 : ℝ)]) (by positivity)
      _ = Real.exp (2 * d + n + (s + 1 : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := Real.exp_le_exp.mpr hremCap
  obtain ⟨m, hm, hmp, hlm, hlogGrid, hadGrid⟩ := hgrid F b ω hF H p hH hp hι hσ hHp hc l hl hlp
  refine ⟨m, hm, hmp.trans (Real.exp_le_exp.mpr hgridCap), hlm, ?_⟩
  intro T hT A B hA hB hAbound hBgrid κ S R small rational hS hR hsmall hrational hSbound hRgrid hsmallBound hrationalGrid
  have hg := hgraded.baseChange b ω
  have hAi : A⁻¹.coord ∈ gradedPolynomialSubmodule (b.baseChange ℝ) ω (fun _ : σ => 1) :=
    (gradedPolynomialSubmodule (b.baseChange ℝ) ω _).neg_mem hA
  have hAa := F.gradedPolynomial_mem_adapted b ω hF (fun _ : σ => 1) A.coord hA
  have hAia := F.gradedPolynomial_mem_adapted b ω hF (fun _ : σ => 1) A⁻¹.coord hAi
  have hBa := F.gradedPolynomial_mem_adapted b ω hF (fun _ : σ => 1) B.coord hB
  have hAib : CoefficientBound (b.baseChange ℝ) T (Real.exp n) A⁻¹.coord :=
    CoefficientBound.neg _ _ hAbound
  have hoperations := hbound F b ω hF H p hH hp hι hσ hHp hc T hT
  have hYA (i : σ) := formalLogDerivative_mem_shiftedGradedPolynomialSubmodule
    (b.baseChange ℝ) ω hg i A hA
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    have hslow := hoperations.1 A⁻¹ hAia hAib (Real.exp n) (Real.exp_nonneg _) (S k)
      (F.shiftedGradedPolynomial_mem_adapted b ω hF _ 1 _ (hS k)) (hSbound k)
    have hfactor : Real.exp d * Real.exp n ≤ Real.exp ((p + C) ^ C) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr hliftCap
    exact ⟨CoefficientBound.mono _ T hT hslow hfactor,
      hadGrid B (R k) hBa (F.shiftedGradedPolynomial_mem_adapted b ω hF _ 1 _ (hR k)) hBgrid (hRgrid k)⟩
  · intro i
    have hyBound := hoperations.2 A hAa hAbound i
    have hdiff := CoefficientBound.sub (b.baseChange ℝ) T (hsmallBound i) hyBound
    have hdiffGrade := (shiftedGradedPolynomialSubmodule (b.baseChange ℝ) ω (fun _ : σ => 1) 1).sub_mem
      (hsmall i) (hYA i)
    have hslow := hoperations.1 A⁻¹ hAia hAib
      (Real.exp n / T i + Real.exp d * ((s : ℝ) * Real.exp n / T i)) (by have hTi := hT i; positivity)
      (small i - formalLogDerivative i A)
      (F.shiftedGradedPolynomial_mem_adapted b ω hF _ 1 _ hdiffGrade) hdiff
    have hfactor : Real.exp d * (Real.exp n / T i + Real.exp d * ((s : ℝ) * Real.exp n / T i)) ≤
        Real.exp ((p + C) ^ C) / T i := by
      calc
        _ = (Real.exp d * (Real.exp n + Real.exp d * ((s : ℝ) * Real.exp n))) / T i := by ring
        _ ≤ _ := div_le_div_of_nonneg_right hslowCap (hT i).le
    exact ⟨CoefficientBound.mono _ T hT hslow hfactor,
      CoefficientGrid.sub _ m
        (hadGrid B (rational i) hBa (F.shiftedGradedPolynomial_mem_adapted b ω hF _ 1 _ (hrational i))
          hBgrid (hrationalGrid i)) (hlogGrid B hBa hBgrid i)⟩
  · intro k
    exact ⟨dualAdjoint_mem_shiftedGradedPolynomialSubmodule (b.baseChange ℝ) ω hg _ 1 A⁻¹ (S k) hAi (hS k),
      dualAdjoint_mem_shiftedGradedPolynomialSubmodule (b.baseChange ℝ) ω hg _ 1 B (R k) hB (hR k)⟩
  · intro i
    exact polynomial_derivative_removal_preserves_shifted_grading (b.baseChange ℝ) ω hg i A B
      (small i) (rational i) hA hB (hsmall i) (hrational i)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

theorem exists_uniform_controlled_current_stage (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L μ ι ν σ : Type*} [LieRing L] [LieAlgebra ℚ L]
    [Fintype μ] [Fintype ι] [Fintype ν] [Fintype σ]
    (F : NilpotentLieFiltration L s) (b : Basis μ ℚ L) (w : μ → ℕ)
    (_hlayers : ∀ d, F.layer d = Submodule.span ℚ (b '' {i | d ≤ w i}))
    {E V : Submodule ℚ L}
    (_hgraded : BasisHomogeneousBrackets b w) (_hs : 2 ≤ s)
    (U : LieSubalgebra ℝ (ℝ ⊗[ℚ] L)) (K : Submodule ℝ (ℝ ⊗[ℚ] L))
    (_hUV : ∀ u ∈ U, ∀ v ∈ V.baseChange ℝ, ⁅u, v⁆ ∈ V.baseChange ℝ)
    (_hV : BasisGradedSubmodule (b.baseChange ℝ) w (V.baseChange ℝ))
    (e : Basis ν ℚ E) (f : Basis ι ℚ (L ⧸ V))
    {j H J Q l : ℕ} (_hj : 2 ≤ j)
    (_hE : ∀ x ∈ E.baseChange ℝ, basisGradeProjection (b.baseChange ℝ) w j x = x)
    (_hEU : ∀ x ∈ E.baseChange ℝ, x ∈ U)
    (_hH : 1 ≤ H) (_hl : 0 < l)
    (_hA : ∀ i n, RationalHeightLE (subspaceQuotientMatrix e f i n) H)
    (_he : ∀ i n, RationalHeightLE (b.repr (e n : L) i) J)
    (_hf : ∀ i n, RationalHeightLE (f.repr (V.mkQ (b n)) i) Q)
    (_hstructure : ∀ i j k, RationalHeightLE (b.repr ⁅b i, b j⁆ k) H)
    {p M : ℝ} (_hp : 0 ≤ p) (_hM : 0 ≤ M)
    (_hambient : (Fintype.card μ : ℝ) ≤ p) (_hrows : (Fintype.card ι : ℝ) ≤ p)
    (_hcols : (Fintype.card ν : ℝ) ≤ p) (_hvariables : (Fintype.card σ : ℝ) ≤ p)
    (_hjp : (j : ℝ) ≤ p)
    (_hHp : (H : ℝ) ≤ Real.exp p) (_hJp : (J : ℝ) ≤ Real.exp p) (_hQp : (Q : ℝ) ≤ Real.exp p)
    (_hlp : (l : ℝ) ≤ Real.exp p) (_hMp : M ≤ Real.exp p)
    (T : σ → ℝ) (_hT : ∀ i, Real.exp ((p + C) ^ C) ≤ T i)
    (P : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot)
    (_hPU : ∀ α, coefficients P.coord α ∈ U)
    (_hPgraded : P.coord ∈ gradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1))
    (_hPE : ∀ α, basisGradeProjection (b.baseChange ℝ) w j (coefficients P.coord α) ∈ E.baseChange ℝ)
    (_hK : ∀ α, basisGradeProjection (b.baseChange ℝ) w 1 (coefficients P.coord α) ∈ K)
    (_hlower : ∀ α d, 2 ≤ d → d < j →
      basisGradeProjection (b.baseChange ℝ) w d (coefficients P.coord α) ∈ V.baseChange ℝ)
    (_hbracket : ∀ α k, k ∈ K →
      ⁅coefficients P.coord α, k⁆ ∈ V.baseChange ℝ ⊔ (F.realLayer (j + 1)).toSubmodule)
    (small rational extra : σ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (_hsmall : ∀ i α, coefficients (small i) α ∈ V.baseChange ℝ ⊔ (F.realLayer j).toSubmodule)
    (_hrational : ∀ i α, coefficients (rational i) α ∈ V.baseChange ℝ ⊔ (F.realLayer j).toSubmodule)
    (_hextra : ∀ i α, coefficients (extra i - VectorPolynomial.map
      ((basisGradeProjection (b.baseChange ℝ) w 1).restrictScalars ℚ)
      ((MvPolynomial.pderiv i).toLinearMap.rTensor (ℝ ⊗[ℚ] L) P.coord)) α ∈
        V.baseChange ℝ ⊔ (F.realLayer (j + 1)).toSubmodule)
    (_hsystem : PolynomialDerivativeSystemMod ((V.baseChange ℝ).restrictScalars ℚ) P small rational extra)
    (_hSgraded : ∀ i, small i ∈ shiftedGradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) 1)
    (_hRgraded : ∀ i, rational i ∈ shiftedGradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) 1)
    (_hslow : ∀ i α, ‖realQuotientCoordinateMap f (coefficients
      (VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) (small i)) α)‖ ≤
        M / (T i * monomialScale T α))
    (_hgrid : ∀ i α, realQuotientCoordinateMap f (coefficients
      (VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) (rational i)) α) ∈
        realDenominatorGrid l)
    {κ : Type*} (S R : κ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) (k : κ → ℝ ⊗[ℚ] L)
    (_hS : ∀ t, S t ∈ shiftedGradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ => 1) 1)
    (_hR : ∀ t, R t ∈ shiftedGradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ => 1) 1)
    (_hSR : PolynomialLiftSystemMod ((V.baseChange ℝ).restrictScalars ℚ) P S R)
    (_hSres : ∀ t α, coefficients (S t - monomial 0 (k t)) α ∈ V.baseChange ℝ ⊔ (F.realLayer (j + 1)).toSubmodule)
    (_hRres : ∀ t α, coefficients (R t - monomial 0 (k t)) α ∈ V.baseChange ℝ ⊔ (F.realLayer (j + 1)).toSubmodule)
    (_hSbound : ∀ t, CoefficientBound (b.baseChange ℝ) T (Real.exp p) (S t))
    (_hRgrid : ∀ t, CoefficientGrid (b.baseChange ℝ) l (R t))
    (_hsmallBound : ∀ i, CoefficientBound (b.baseChange ℝ) T (Real.exp p / T i) (small i))
    (_hrationalGrid : ∀ i, CoefficientGrid (b.baseChange ℝ) l (rational i)),
    ∃ (n : ℕ) (A B : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot),
      0 < n ∧ (n : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
      (∀ α, coefficients A.coord α ∈ E.baseChange ℝ ∧ coefficients B.coord α ∈ E.baseChange ℝ) ∧
      (∀ α, Finsupp.weight (fun _ : σ => (1 : ℕ)) α ≠ j → coefficients A.coord α = 0) ∧
      (∀ α, Finsupp.weight (fun _ : σ => (1 : ℕ)) α ≠ j → coefficients B.coord α = 0) ∧
      (∀ α, ‖(b.baseChange ℝ).equivFun (coefficients A.coord α)‖ ≤
        Real.exp ((p + C) ^ C) / monomialScale T α) ∧
      (∀ α, (b.baseChange ℝ).equivFun (coefficients B.coord α) ∈
        realDenominatorGrid n) ∧
      let P' := A⁻¹ * P * B⁻¹
      let small' := fun i => dualAdjoint A⁻¹ (small i - formalLogDerivative i A)
      let rational' := fun i => dualAdjoint B (rational i) - formalLogDerivative i B
      let extra' := fun i => dualAdjoint A⁻¹ (extra i)
      A * P' * B = P ∧ coefficients P'.coord 0 = coefficients P.coord 0 ∧
        P'.coord ∈ gradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) ∧
        (∀ α, coefficients P'.coord α ∈ U) ∧
        (∀ α, coefficients (VectorPolynomial.map
          ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) P'.coord) α ∈ (E ⊓ V).baseChange ℝ) ∧
        (∀ d < j, VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w d).restrictScalars ℚ) P'.coord =
          VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w d).restrictScalars ℚ) P.coord) ∧
        PolynomialDerivativeSystemMod ((V.baseChange ℝ).restrictScalars ℚ) P' small' rational' extra' ∧
        (∀ i, small' i ∈ shiftedGradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) 1 ∧
          rational' i ∈ shiftedGradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) 1) ∧
        (∀ i α, coefficients (small' i) α ∈ V.baseChange ℝ ⊔ (F.realLayer (j + 1)).toSubmodule ∧
          coefficients (rational' i) α ∈ V.baseChange ℝ ⊔ (F.realLayer (j + 1)).toSubmodule) ∧
        (∀ α, basisGradeProjection (b.baseChange ℝ) w 1 (coefficients P'.coord α) ∈ K) ∧
        (∀ α d, 2 ≤ d → d < j + 1 →
          basisGradeProjection (b.baseChange ℝ) w d (coefficients P'.coord α) ∈ V.baseChange ℝ) ∧
        (∀ α k, k ∈ K → ⁅coefficients P'.coord α, k⁆ ∈
          V.baseChange ℝ ⊔ (F.realLayer (j + 1)).toSubmodule) ∧
        (∀ i α, coefficients (extra' i - VectorPolynomial.map
          ((basisGradeProjection (b.baseChange ℝ) w 1).restrictScalars ℚ)
          ((MvPolynomial.pderiv i).toLinearMap.rTensor (ℝ ⊗[ℚ] L) P'.coord)) α ∈
            V.baseChange ℝ ⊔ (F.realLayer (j + 1)).toSubmodule) ∧
        PolynomialLiftSystemMod ((V.baseChange ℝ).restrictScalars ℚ) P'
          (fun t => dualAdjoint A⁻¹ (S t)) (fun t => dualAdjoint B (R t)) ∧
        (∀ t α, coefficients (dualAdjoint A⁻¹ (S t) - monomial 0 (k t)) α ∈
            V.baseChange ℝ ⊔ (F.realLayer (j + 1)).toSubmodule ∧
          coefficients (dualAdjoint B (R t) - monomial 0 (k t)) α ∈
            V.baseChange ℝ ⊔ (F.realLayer (j + 1)).toSubmodule) ∧
        (∀ t, CoefficientBound (b.baseChange ℝ) T (Real.exp ((p + C) ^ C)) (dualAdjoint A⁻¹ (S t)) ∧
          CoefficientGrid (b.baseChange ℝ) n (dualAdjoint B (R t)) ∧
          dualAdjoint A⁻¹ (S t) ∈ shiftedGradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ => 1) 1 ∧
          dualAdjoint B (R t) ∈ shiftedGradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ => 1) 1) ∧
        ∀ i, CoefficientBound (b.baseChange ℝ) T (Real.exp ((p + C) ^ C) / T i) (small' i) ∧
          CoefficientGrid (b.baseChange ℝ) n (rational' i) := by
  obtain ⟨D, _, hstage⟩ := exists_uniform_formal_current_layer_step
  obtain ⟨E, _, hremove⟩ := exists_formal_derivative_removal_control s 1
  let Q : Polynomial ℕ := Polynomial.X + (Polynomial.X + Polynomial.C D) ^ D
  let B : Polynomial ℕ := (Polynomial.X + Polynomial.C D) ^ D + (Q + Polynomial.C E) ^ E + 1
  obtain ⟨C, hC, hCbound⟩ := exists_natPolynomial_eval_budget B
  refine ⟨C, hC, ?_⟩
  intro L μ ι ν σ _ _ _ _ _ _ F b w hF Vsource V hgraded hs U K hUV hV e f j H J Qheight l
    hj hE hEU hH hl hA he hf hstructure p M hp hM hambient hrows hcols hvariables hjp
    hHp hJp hQp hlp hMp T hT P hPU hPgraded hPE hK hlower hbracket small rational extra
    hsmall hrational hextra hsystem hSgraded hRgraded hslow hgrid κ S R k hS hR hSR hSres hRres
    hSbound hRgrid hsmallBound hrationalGrid
  let d := (p + D) ^ D
  let q := p + d
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := by dsimp [q]; linarith
  have hqE : 0 ≤ (q + E) ^ E := by positivity
  have htotal : d + (q + E) ^ E + 1 ≤ (p + C) ^ C := by
    simpa [B, Q, q, d, Polynomial.eval₂_pow] using hCbound p hp
  have hdCap : d ≤ (p + C) ^ C := by linarith
  have hremCap : (q + E) ^ E ≤ (p + C) ^ C := by linarith
  have hTpos : ∀ i, 0 < T i := fun i => (Real.exp_pos _).trans_le (hT i)
  have hTD : ∀ i, Real.exp ((p + D) ^ D) ≤ T i :=
    fun i => (Real.exp_le_exp.mpr hdCap).trans (hT i)
  obtain ⟨n₀, A, Bcorr, hn₀, hn₀bound, hAB, hAhom, hBhom, hAnorm, hBgrid,
    hprod, hconstant, hnewgraded, hnewU, hnewV, hbelow, hnewsystem, hnewshift,
    hnewderivative, hnewK, hnewlower, hnewbracket, hnewextra⟩ :=
    hstage F b w hF hgraded hs U K hUV hV e f hj hE hEU hH hl hA he hf hp hM
      hambient hrows hcols hvariables hjp hHp hJp hQp hlp hMp T hTD
      P hPU hPgraded hPE hK hlower hbracket small rational extra hsmall hrational hextra
      hsystem hSgraded hRgraded hslow hgrid
  let Lden := l * n₀
  have hLden : 0 < Lden := Nat.mul_pos hl hn₀
  have hLbound : (Lden : ℝ) ≤ Real.exp q := by
    calc
      _ = (l : ℝ) * (n₀ : ℝ) := Nat.cast_mul _ _
      _ ≤ Real.exp p * Real.exp d := mul_le_mul hlp hn₀bound (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp q := (Real.exp_add _ _).symm
  obtain ⟨m, hm, hmbound, hLm, hcontrol⟩ := hremove F b w hF hgraded H q hH hq
    (hambient.trans hpq) (hvariables.trans hpq) (hHp.trans (Real.exp_le_exp.mpr hpq))
    hstructure Lden hLden hLbound
  have hlL : l ∣ Lden := dvd_mul_right l n₀
  have hnL : n₀ ∣ Lden := dvd_mul_left n₀ l
  have hAg := homogeneous_mem_gradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1)
    j A.coord hAhom (fun α => hE _ (hAB α).1)
  have hBg := homogeneous_mem_gradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1)
    j Bcorr.coord hBhom (fun α => hE _ (hAB α).2)
  have hAraw : CoefficientBound (b.baseChange ℝ) T (Real.exp d) A.coord :=
    (coefficientBound_iff_norm _ T hTpos (Real.exp_nonneg _) A.coord).mpr hAnorm
  have hAinput : CoefficientBound (b.baseChange ℝ) T (Real.exp ((q + 2) ^ 1)) A.coord := by
    apply CoefficientBound.mono _ T hTpos hAraw
    apply Real.exp_le_exp.mpr
    simp only [pow_one]
    dsimp [q]
    linarith
  have hBinput : CoefficientGrid (b.baseChange ℝ) Lden Bcorr.coord :=
    fun α => realDenominatorGrid_subset_of_dvd hn₀ hnL (hBgrid α)
  have hinputCap : Real.exp p ≤ Real.exp ((q + 2) ^ 1) := by
    apply Real.exp_le_exp.mpr
    simp only [pow_one]
    linarith
  obtain ⟨hboundLifts, hboundDerivative, hshiftLifts, _⟩ := hcontrol T hTpos A Bcorr hAg hBg hAinput hBinput
    S R small rational hS hR hSgraded hRgraded
    (fun t => CoefficientBound.mono _ T hTpos (hSbound t) hinputCap)
    (fun t α => realDenominatorGrid_subset_of_dvd hl hlL (hRgrid t α))
    (fun i => CoefficientBound.mono _ T hTpos (hsmallBound i)
      (div_le_div_of_nonneg_right hinputCap (hTpos i).le))
    (fun i α => realDenominatorGrid_subset_of_dvd hl hlL (hrationalGrid i α))
  let Uq : LieSubalgebra ℚ (ℝ ⊗[ℚ] L) :=
    { U.toSubmodule.restrictScalars ℚ with lie_mem' := fun hx hy => U.lie_mem hx hy }
  have hAlayer : ∀ α, coefficients A.coord α ∈ F.realification.layer j := by
    intro α
    rw [← hE _ (hAB α).1]
    exact F.realGradeProjection_mem_layer b w hF j _
  have hBlayer : ∀ α, coefficients Bcorr.coord α ∈ F.realification.layer j := by
    intro α
    rw [← hE _ (hAB α).2]
    exact F.realGradeProjection_mem_layer b w hF j _
  have hWiff (x : ℝ ⊗[ℚ] L) :
      x ∈ (V.baseChange ℝ).restrictScalars ℚ ⊔ F.realification.layer (j + 1) ↔
        x ∈ V.baseChange ℝ ⊔ (F.realLayer (j + 1)).toSubmodule := by
    change x ∈ (V.baseChange ℝ).restrictScalars ℚ ⊔
      (F.realLayer (j + 1)).toSubmodule.restrictScalars ℚ ↔ _
    rw [← Submodule.restrictScalars_sup]
    rfl
  have hkeep := F.formal_current_layer_correction_preserves_lifts_mod hs Uq
    ((V.baseChange ℝ).restrictScalars ℚ) hUV j P A Bcorr
    (fun α => hEU _ (hAB α).1) hAlayer hBlayer S R k hSR
    (fun t α => (hWiff _).mpr (hSres t α)) (fun t α => (hWiff _).mpr (hRres t α))
  have hfinalCap : Real.exp ((q + E) ^ E) ≤ Real.exp ((p + C) ^ C) := Real.exp_le_exp.mpr hremCap
  refine ⟨m, A, Bcorr, hm, hmbound.trans hfinalCap, hAB, hAhom, hBhom, ?_, ?_,
    hprod, hconstant, hnewgraded, hnewU, hnewV, hbelow, hnewsystem, hnewshift,
    hnewderivative, hnewK, hnewlower, hnewbracket, hnewextra, hkeep.1, ?_, ?_, ?_⟩
  · intro α
    exact (hAnorm α).trans (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hdCap)
      (monomialScale_pos T hTpos α).le)
  · intro α
    exact realDenominatorGrid_subset_of_dvd hn₀ (dvd_trans hnL hLm) (hBgrid α)
  · intro t α
    exact ⟨(hWiff _).mp (hkeep.2 t α).1, (hWiff _).mp (hkeep.2 t α).2⟩
  · intro t
    exact ⟨CoefficientBound.mono _ T hTpos (hboundLifts t).1 hfinalCap,
      (hboundLifts t).2, (hshiftLifts t).1, (hshiftLifts t).2⟩
  · intro i
    exact ⟨CoefficientBound.mono _ T hTpos (hboundDerivative i).1
      (div_le_div_of_nonneg_right hfinalCap (hTpos i).le), (hboundDerivative i).2⟩

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeSquareOrbit
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (w : σ → ℕ)

theorem nativeSquareOrbit_fst (r : F.squareFiltration.RealAdaptedPolynomialGroup w) (x : σ → ℤ) :
    F.realSquareFstHom (F.squareFiltration.realification.polynomialOrbitEval w x
      (F.squareFiltration.nativePolynomialOrbit w r)) =
        F.realification.polynomialOrbitEval w x
          (F.nativePolynomialOrbit w (F.realSquareFstPolynomialHom w r)) := by
  apply NilpotentLieBCHGroup.ext
  have h := congrArg (eval (fun i => (x i : ℚ))) (F.realSquareFstPolynomialHom_polynomial w r)
  rw [eval_map] at h
  exact h.symm

theorem nativeSquareOrbit_snd (r : F.squareFiltration.RealAdaptedPolynomialGroup w) (x : σ → ℤ) :
    F.realSquareSndHom (F.squareFiltration.realification.polynomialOrbitEval w x
      (F.squareFiltration.nativePolynomialOrbit w r)) =
        F.realification.polynomialOrbitEval w x
          (F.nativePolynomialOrbit w (F.realSquareSndPolynomialHom w r)) := by
  apply NilpotentLieBCHGroup.ext
  have h := congrArg (eval (fun i => (x i : ℚ))) (F.realSquareSndPolynomialHom_polynomial w r)
  rw [eval_map] at h
  exact h.symm

theorem nativeNormalizedSquareOrbit_fst (h : σ → ℤ) (ε γ : F.realification.Group)
    (g : F.RealAdaptedPolynomialGroup w) (r : F.squareFiltration.RealAdaptedPolynomialGroup w)
    (hf : F.realAdaptedPolynomialMap w (F.realSquareFstPolynomialHom w r).coord =
      normalizedShiftLog s (fun i => (h i : ℚ)) (-ε.coord) (-γ.coord)
        (F.realAdaptedPolynomialMap w g.coord)) (x : σ → ℤ) :
    F.realSquareFstHom (F.squareFiltration.realification.polynomialOrbitEval w x
      (F.squareFiltration.nativePolynomialOrbit w r)) =
        ε⁻¹ * F.realification.polynomialOrbitEval w (fun i => x i + h i)
          (F.nativePolynomialOrbit w g) * γ⁻¹ := by
  rw [F.nativeSquareOrbit_fst, mul_assoc]
  apply NilpotentLieBCHGroup.ext
  have hh := congrArg (eval (fun i => (x i : ℚ))) hf
  rw [eval_normalizedShiftLog] at hh
  change eval (fun i => (x i : ℚ))
      (F.realAdaptedPolynomialMap w (F.realSquareFstPolynomialHom w r).coord) =
    lieBCH s (-ε.coord)
      (lieBCH s (eval (fun i => ((x i + h i : ℤ) : ℚ))
        (F.realAdaptedPolynomialMap w g.coord)) (-γ.coord))
  simpa only [Int.cast_add] using hh

theorem nativeNormalizedSquareObservable_product (Γ : Subgroup F.Group)
    (h : σ → ℤ) (ε γ : F.realification.Group)
    (hγ : γ ∈ Γ.map NilpotentLieBCHGroup.realificationHom)
    (u : F.realification.Group ⧸ Γ.map NilpotentLieBCHGroup.realificationHom → ℂ)
    (g : F.RealAdaptedPolynomialGroup w) (r : F.squareFiltration.RealAdaptedPolynomialGroup w)
    (hf : F.realAdaptedPolynomialMap w (F.realSquareFstPolynomialHom w r).coord =
      normalizedShiftLog s (fun i => (h i : ℚ)) (-ε.coord) (-γ.coord)
        (F.realAdaptedPolynomialMap w g.coord))
    (hs : F.realSquareSndPolynomialHom w r = g) (x : σ → ℤ) :
    F.realSquareObservable Γ ε u
      (QuotientGroup.mk (F.squareFiltration.realification.polynomialOrbitEval w x
        (F.squareFiltration.nativePolynomialOrbit w r))) =
      u (QuotientGroup.mk (F.realification.polynomialOrbitEval w (fun i => x i + h i)
        (F.nativePolynomialOrbit w g))) *
      star (u (QuotientGroup.mk (F.realification.polynomialOrbitEval w x
        (F.nativePolynomialOrbit w g)))) := by
  apply F.realSquareObservable_recovers_product Γ ε γ _ _ hγ u
  · exact F.nativeNormalizedSquareOrbit_fst w h ε γ g r hf x
  · rw [F.nativeSquareOrbit_snd, hs]

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NormalizedCommonFamily
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module NilpotentLieBCHGroup

universe uσ uι uL

def CoefficientCorrectionSpec (s C : ℕ) : Prop :=
  ∀ {σ : Type uσ} {ι : Type uι} {L : Type uL}
    [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
    (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
    (H : ℕ) (p : ℝ) (_hH : 1 ≤ H) (_hp : 0 ≤ p)
    (_hι : (Fintype.card ι : ℝ) ≤ p) (_hσ : (Fintype.card σ : ℝ) ≤ p)
    (_hHp : (H : ℝ) ≤ Real.exp p)
    (_hstructure : ∀ i j k, RationalHeightLE (e.repr ⁅e i, e j⁆ k) H)
    (l : ℕ) (_hl : 0 < l) (_hlp : (l : ℝ) ≤ Real.exp p),
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
      ∀ (T : σ → ℝ) (_hT : ∀ i, 0 < T i)
        (A D : F.RealAdaptedPolynomialGroup (fun _ : σ => 1))
        (_hA : F.RealAdaptedCoefficientBound e ω hF (fun _ => 1) T (Real.exp p) A.coord)
        (_hD : F.RealAdaptedCoefficientGrid e ω hF (fun _ => 1) l D.coord)
        (h : σ → ℤ) (_hh : ∀ i, |(h i : ℝ)| ≤ T i)
        (ε u μ v : F.RealFirstCoefficientModule (fun _ : σ => 1))
        (_hε : F.FirstCoefficientSlowBound e ω hF (fun _ => 1) T (Real.exp p) ε)
        (_hu : F.FirstCoefficientSlowBound e ω hF (fun _ => 1) T (Real.exp p) u)
        (_hμ : F.FirstCoefficientGrid e ω hF (fun _ => 1) l μ)
        (_hv : F.FirstCoefficientGrid e ω hF (fun _ => 1) l v),
        F.FirstCoefficientSlowBound e ω hF (fun _ => 1) T (Real.exp ((p + C) ^ C))
          (F.coefficientSlowCorrection A (fun i => (h i : ℝ)) ε u) ∧
        F.FirstCoefficientGrid e ω hF (fun _ => 1) m
          (F.coefficientGridCorrection D (fun i => (h i : ℝ)) μ v)

theorem exists_coefficient_correction_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ CoefficientCorrectionSpec.{uσ, uι, uL} s C := by
  obtain ⟨a, _, hadjoint⟩ := exists_firstCoefficient_adjoint_bound.{uσ, uι, uL} (s + 1) 1
  obtain ⟨d, _, hderivative⟩ := exists_firstCoefficient_direction_bound.{uσ, uι, uL} (s + 1) 1
  obtain ⟨r, _, hgrid⟩ := exists_firstCoefficient_operation_grid.{uσ, uι, uL} (s + 1)
  obtain ⟨C, hC, hbudget⟩ := exists_synchronizedCorrection_budget a d r
  refine ⟨C, hC, ?_⟩
  intro σ ι L _ _ _ _ F e ω hF H p hH hp hι hσ hHp hstructure l hl hlp
  have hgrids := hgrid F e ω hF H p hH hp hι hσ hHp hstructure l hl hlp
  obtain ⟨m, hm, hmp, hlm, hAdjointGrid, hDerivativeGrid⟩ := hgrids
  refine ⟨m, hm, hmp.trans (Real.exp_le_exp.mpr (hbudget p hp).2), hlm, ?_⟩
  intro T hT A D hA hD h hh ε u μ v hε hu hμ hv
  have hinput : Real.exp p ≤ Real.exp ((p + 2) ^ 1) :=
    Real.exp_le_exp.mpr (by rw [pow_one]; linarith)
  have hA' := F.realAdaptedCoefficientBound_mono e ω hF (fun _ => 1) T hT hinput A.coord hA
  have hAi : F.RealAdaptedCoefficientBound e ω hF (fun _ : σ => 1) T (Real.exp ((p + 2) ^ 1)) A⁻¹.coord := by
    intro i
    simpa only [coord_inv, map_neg, Finsupp.neg_apply, abs_neg] using hA' i
  have hdir := hderivative F e ω hF H p hH hp hι hσ hHp hstructure T hT A hA' h hh
  have hsum := F.firstCoefficientSlowBound_add e ω hF (fun _ => 1) T (Real.exp p) (Real.exp p) ε u hε hu
  have hdiff := F.firstCoefficientSlowBound_sub e ω hF (fun _ => 1) T
    (Real.exp p + Real.exp p) (Real.exp ((p + d) ^ d)) _ _ hsum hdir
  have hslow := hadjoint F e ω hF (fun _ : σ => 1) (fun _ => Nat.zero_lt_one)
    H p hH hp hι hσ hHp hstructure T hT A⁻¹ hAi
    (Real.exp p + Real.exp p + Real.exp ((p + d) ^ d)) (by positivity) _ hdiff
  have hsize : Real.exp ((p + a) ^ a) * (Real.exp p + Real.exp p + Real.exp ((p + d) ^ d)) ≤
      Real.exp ((p + C) ^ C) := by
    calc
      _ ≤ Real.exp ((p + a) ^ a) * Real.exp (p + (p + d) ^ d + 2) :=
        mul_le_mul_of_nonneg_left (exp_repeated_add_le hp (by positivity)) (Real.exp_nonneg _)
      _ = Real.exp ((p + a) ^ a + p + (p + d) ^ d + 2) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (hbudget p hp).1
  constructor
  · exact F.firstCoefficientSlowBound_mono e ω hF (fun _ => 1) T hT hsize _ hslow
  · have hv' := F.firstCoefficientGrid_mono e ω hF (fun _ => 1) hl hlm v hv
    have hsumGrid := F.firstCoefficientGrid_add e ω hF (fun _ => 1) m _ _ hv'
      (hAdjointGrid D μ hD hμ)
    exact F.firstCoefficientGrid_sub e ω hF (fun _ => 1) m _ _ hsumGrid (hDerivativeGrid D.coord hD h)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

open Module NilpotentLieFiltration VectorPolynomial
open scoped TensorProduct

universe uσ uι uL

def NativeNormalizedSquareSpec (s C : ℕ) : Prop :=
  ∀ {σ : Type uσ} {ι : Type uι} {L : Type uL}
    [Fintype σ] [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L (s + 1) d)
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (_hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (p : ℝ) (_hp : 0 ≤ p) (_hD : D.GeometryComplexityLE p)
    (h : σ → ℚ) (g : D.filtration.RealAdaptedPolynomialGroup (fun _ : σ => 1)),
    ∃ ε γ : D.RealGroup, γ ∈ D.realLattice ∧
      (∀ i, |(D.basis.baseChange ℝ).repr ε.coord i| ≤ Real.exp ((p + 1 + C) ^ C)) ∧
      ∃ r : D.filtration.squareFiltration.RealAdaptedPolynomialGroup (fun _ : σ => 1),
        D.filtration.realAdaptedPolynomialMap (fun _ => 1)
            (D.filtration.realSquareFstPolynomialHom (fun _ => 1) r).coord =
          normalizedShiftLog (s + 1) h (-ε.coord) (-γ.coord)
            (D.filtration.realAdaptedPolynomialMap (fun _ => 1) g.coord) ∧
        D.filtration.realSquareSndPolynomialHom (fun _ => 1) r = g ∧
        D.filtration.realFirstCoefficientDirectionMap g.coord (fun i => (h i : ℝ)) -
            D.filtration.realFirstCoefficientConstant (fun _ => 1) ε.coord -
            D.filtration.realFirstCoefficientAdjoint (fun _ => 1) g
              (D.filtration.realFirstCoefficientConstant (fun _ => 1) γ.coord) =
          D.filtration.realReducedRelativeCoefficient (fun _ => 1) (fun _ => Nat.zero_lt_one)
            (D.filtration.squareFiltration.adaptedReducedRealSymbolHom (fun _ => 1) r)

theorem exists_native_normalized_square (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ NativeNormalizedSquareSpec.{uσ, uι, uL} s C := by
  obtain ⟨C, hC, hnorm⟩ := exists_bounded_realified_square_polynomial.{uσ, uL} (s + 1)
  refine ⟨C, hC, ?_⟩
  intro σ ι L _ _ _ d _ _ _ D b ω hF p hp hD h g
  let f : D.filtration.realification.PolynomialOrbit (fun _ : σ => 1) :=
    polynomialOrbitOfLog (D.filtration.realAdaptedPolynomialMap (fun _ => 1) g.coord)
      (D.filtration.realAdaptedPolynomialMap_adapted (fun _ => 1) g.coord)
  obtain ⟨ε, γ, hγ, hε, q, hq, hfst, hsnd⟩ := hnorm D p hp hD (fun _ : σ => 1)
    (fun _ => Nat.zero_lt_one) h f
  let q' : D.filtration.squareFiltration.realification.adaptedLieSubalgebra (fun _ : σ => 1) :=
    ⟨q, (D.filtration.squareFiltration.realification.mem_adaptedSubmodule (fun _ => 1) q).mpr hq⟩
  obtain ⟨r, _, hrf, hrs⟩ := D.filtration.exists_realSquarePolynomial_lift (fun _ => 1) b ω hF q'
  have hf : D.filtration.realAdaptedPolynomialMap (fun _ => 1)
        (D.filtration.realSquareFstPolynomialHom (fun _ => 1) r).coord =
      normalizedShiftLog (s + 1) h (-ε.coord) (-γ.coord)
        (D.filtration.realAdaptedPolynomialMap (fun _ => 1) g.coord) := hrf.trans hfst
  have hs : D.filtration.realAdaptedPolynomialMap (fun _ => 1)
        (D.filtration.realSquareSndPolynomialHom (fun _ => 1) r).coord =
      D.filtration.realAdaptedPolynomialMap (fun _ => 1) g.coord := hrs.trans hsnd
  refine ⟨ε, γ, hγ, hε, r, hf, ?_, ?_⟩
  · apply D.filtration.realAdaptedPolynomialGroupHom_injective (fun _ => 1) b ω hF
    apply NilpotentLieBCHGroup.ext
    exact Subtype.ext hs
  · exact D.filtration.normalized_real_square_derivative_identity b ω hF h ε.coord γ.coord g r hf hs

end Erdos3

end

section

namespace Erdos3

theorem exists_synchronizedSquare_budget (r a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      (p + (p + r) ^ r + a) ^ a ≤ (p + C) ^ C := by
  let P : Polynomial ℕ :=
    (Polynomial.X + (Polynomial.X + Polynomial.C r) ^ r + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro p hp
  simpa [P, Polynomial.eval₂_pow] using hbudget p hp

namespace NilpotentLieFiltration

open Module

universe uσ uι uL

def SynchronizedSquareBoundSpec (s C : ℕ) : Prop :=
  ∀ {σ : Type uσ} {ι : Type uι} {L : Type uL}
    [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
    (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
    (H : ℕ) (p : ℝ) (_hH : 1 ≤ H) (_hp : 0 ≤ p)
    (_hι : (Fintype.card ι : ℝ) ≤ p) (_hσ : (Fintype.card σ : ℝ) ≤ p)
    (_hHp : (H : ℝ) ≤ Real.exp p)
    (_hstructure : ∀ i j k, RationalHeightLE (e.repr ⁅e i, e j⁆ k) H)
    (l : ℕ) (_hl : 0 < l) (_hlp : (l : ℝ) ≤ Real.exp p),
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
      ∀ (T : σ → ℝ) (_hT : ∀ i, 0 < T i)
        (A D : F.RealAdaptedPolynomialGroup (fun _ : σ => 1))
        (_hA : F.RealAdaptedCoefficientBound e ω hF (fun _ => 1) T (Real.exp p) A.coord)
        (_hD : F.RealAdaptedCoefficientGrid e ω hF (fun _ => 1) l D.coord)
        (h : σ → ℤ) (_hh : ∀ i, |(h i : ℝ)| ≤ T i)
        (E R : F.squareFiltration.quotientTop.RealPolynomialSymbolGroup (fun _ : σ => 1))
        (_hE : F.squareFiltration.quotientTop.SymbolSlowBound (F.reducedSquareBasis e ω hF)
          (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers e ω hF)
          (fun _ => 1) T (Real.exp p) E)
        (_hR : F.squareFiltration.quotientTop.SymbolRationalGrid (F.reducedSquareBasis e ω hF)
          (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers e ω hF)
          (fun _ => 1) l R)
        (ε μ : F.RealFirstCoefficientModule (fun _ : σ => 1))
        (_hε : F.FirstCoefficientSlowBound e ω hF (fun _ => 1) T (Real.exp p) ε)
        (_hμ : F.FirstCoefficientGrid e ω hF (fun _ => 1) l μ),
        F.FirstCoefficientSlowBound e ω hF (fun _ => 1) T (Real.exp ((p + C) ^ C))
          (F.coefficientSlowCorrection A (fun i => (h i : ℝ)) ε
            (F.realReducedRelativeCoefficient (fun _ => 1) (fun _ => Nat.zero_lt_one) E)) ∧
        F.FirstCoefficientGrid e ω hF (fun _ => 1) m
          (F.coefficientGridCorrection D (fun i => (h i : ℝ)) μ
            (F.realReducedRelativeCoefficient (fun _ => 1) (fun _ => Nat.zero_lt_one) R))

theorem exists_synchronizedSquare_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ SynchronizedSquareBoundSpec.{uσ, uι, uL} s C := by
  obtain ⟨r, _, hrelative⟩ := exists_reducedRelativeCoefficient_bound.{uσ, uι, uL} s
  obtain ⟨a, _, hcorrection⟩ := exists_coefficient_correction_bound.{uσ, uι, uL} s
  obtain ⟨C, hC, hbudget⟩ := exists_synchronizedSquare_budget r a
  refine ⟨C, hC, ?_⟩
  intro σ ι L _ _ _ _ F e ω hF H p hH hp hι hσ hHp hstructure l hl hlp
  obtain ⟨n, hn, hnp, hln, hrelative⟩ := hrelative F e ω hF H p hH hp hι hσ hHp hstructure l hl hlp
  let q : ℝ := p + (p + r) ^ r
  have hpow : 0 ≤ (p + r) ^ r := by positivity
  have hq : 0 ≤ q := add_nonneg hp hpow
  have hpq : p ≤ q := le_add_of_nonneg_right hpow
  have hrq : (p + r) ^ r ≤ q := le_add_of_nonneg_left hp
  have hpqExp := Real.exp_le_exp.mpr hpq
  have hrqExp := Real.exp_le_exp.mpr hrq
  obtain ⟨m, hm, hmp, hnm, hcorrection⟩ := hcorrection F e ω hF H q hH hq
    (hι.trans hpq) (hσ.trans hpq) (hHp.trans hpqExp) hstructure n hn (hnp.trans hrqExp)
  refine ⟨m, hm, hmp.trans (Real.exp_le_exp.mpr (hbudget p hp)), hln.trans hnm, ?_⟩
  intro T hT A D hA hD h hh E R hE hR ε μ hε hμ
  obtain ⟨hu, hv⟩ := hrelative T hT E R hE hR
  have hA' := F.realAdaptedCoefficientBound_mono e ω hF (fun _ => 1) T hT hpqExp A.coord hA
  have hD' := F.realAdaptedCoefficientGrid_mono e ω hF (fun _ => 1) hl hln D.coord hD
  have hε' := F.firstCoefficientSlowBound_mono e ω hF (fun _ => 1) T hT hpqExp ε hε
  have hu' := F.firstCoefficientSlowBound_mono e ω hF (fun _ => 1) T hT hrqExp _ hu
  have hμ' := F.firstCoefficientGrid_mono e ω hF (fun _ => 1) hl hln μ hμ
  obtain ⟨hleft, hright⟩ := hcorrection T hT A D hA' hD' h hh ε _ μ _ hε' hu' hμ' hv
  exact ⟨F.firstCoefficientSlowBound_mono e ω hF (fun _ => 1) T hT
    (Real.exp_le_exp.mpr (hbudget p hp)) _ hleft, hright⟩

end NilpotentLieFiltration
end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

include b ω hF in
theorem synchronized_normalized_coefficient_common_derivative
    (h : σ → ℚ) (ε μ : ℝ ⊗[ℚ] L)
    (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol (fun _ : σ => 1)))
    (A B D : F.RealAdaptedPolynomialGroup (fun _ : σ => 1))
    (r : F.squareFiltration.RealAdaptedPolynomialGroup (fun _ : σ => 1))
    (E P R P₀ : F.squareFiltration.quotientTop.RealPolynomialSymbolGroup (fun _ : σ => 1))
    (hf : F.realAdaptedPolynomialMap (fun _ => 1) (F.realSquareFstPolynomialHom (fun _ => 1) r).coord =
      normalizedShiftLog (s + 1) h (-ε) (-μ) (F.realAdaptedPolynomialMap (fun _ => 1) (A * B * D).coord))
    (hs : F.realAdaptedPolynomialMap (fun _ => 1) (F.realSquareSndPolynomialHom (fun _ => 1) r).coord =
      F.realAdaptedPolynomialMap (fun _ => 1) (A * B * D).coord)
    (hr : F.squareFiltration.adaptedReducedRealSymbolHom (fun _ => 1) r = E * P * R)
    (hA : F.adaptedReducedRealSymbolHom (fun _ => 1) A = F.reducedSquareRealSymbolHom (fun _ => 1) E)
    (hB : F.adaptedReducedRealSymbolHom (fun _ => 1) B = F.reducedSquareRealSymbolHom (fun _ => 1) P)
    (hP : P.coord ∈ realificationLieSubalgebra U)
    (hP₀ : P₀.coord ∈ realificationLieSubalgebra U)
    (hdiag : F.reducedSquareRealSymbolHom (fun _ => 1) P = F.reducedSquareRealSymbolHom (fun _ => 1) P₀) :
    F.realFirstCoefficientDirectionMap B.coord (fun i => (h i : ℝ)) -
      (F.coefficientSlowCorrection A (fun i => (h i : ℝ)) (F.realFirstCoefficientConstant (fun _ => 1) ε)
          (F.realReducedRelativeCoefficient (fun _ => 1) (fun _ => Nat.zero_lt_one) E) +
        F.realFirstCoefficientAdjoint (fun _ => 1) B
          (F.coefficientGridCorrection D (fun i => (h i : ℝ)) (F.realFirstCoefficientConstant (fun _ => 1) μ)
            (F.realReducedRelativeCoefficient (fun _ => 1) (fun _ => Nat.zero_lt_one) R)) +
        F.realReducedRelativeCoefficient (fun _ => 1) (fun _ => Nat.zero_lt_one) P₀) ∈
      F.realFirstCoefficientFastSubmodule (fun _ => 1) (fun _ => Nat.zero_lt_one)
        (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U) := by
  apply F.synchronized_coefficient_common_derivative b ω hF h U A B D E P R P₀
    (F.realFirstCoefficientConstant (fun _ => 1) ε) (F.realFirstCoefficientConstant (fun _ => 1) μ)
    hA hB hP hP₀ hdiag
  have hderivative := F.normalized_real_square_derivative_identity b ω hF h ε μ (A * B * D) r hf hs
  rwa [hr] at hderivative

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

universe uσ uι uL

variable {σ : Type uσ} {ι : Type uι} {L : Type uL}
  [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol (fun _ : σ => 1)))

local notation "J" => F.realFirstCoefficientFastSubmodule (fun _ : σ => 1) (fun _ => Nat.zero_lt_one)
  (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U)
local notation "E₁" => F.RealFirstCoefficientModule (fun _ : σ => 1)
local notation "SGroup" => F.squareFiltration.quotientTop.RealPolynomialSymbolGroup (fun _ : σ => 1)

def NormalizedCommonFamilySpec (C : ℕ) : Prop :=
  ∀ (H : ℕ) (p : ℝ) (_hH : 1 ≤ H) (_hp : 0 ≤ p)
    (_hι : (Fintype.card ι : ℝ) ≤ p) (_hσ : (Fintype.card σ : ℝ) ≤ p)
    (_hHp : (H : ℝ) ≤ Real.exp p)
    (_hstructure : ∀ i j k, RationalHeightLE (b.repr ⁅b i, b j⁆ k) H)
    (l : ℕ) (_hl : 0 < l) (_hlp : (l : ℝ) ≤ Real.exp p),
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
      ∀ (T : σ → ℝ) (_hT : ∀ i, 0 < T i)
        (A B D : F.RealAdaptedPolynomialGroup (fun _ : σ => 1))
        (_hA : F.RealAdaptedCoefficientBound b ω hF (fun _ => 1) T (Real.exp p) A.coord)
        (_hD : F.RealAdaptedCoefficientGrid b ω hF (fun _ => 1) l D.coord)
        (Hshifts : Finset (σ → ℤ))
        (r : (σ → ℤ) → F.squareFiltration.RealAdaptedPolynomialGroup (fun _ : σ => 1))
        (E P R : (σ → ℤ) → SGroup) (P₀ : SGroup)
        (ε μ : (σ → ℤ) → ℝ ⊗[ℚ] L)
        (_hbox : ∀ h ∈ Hshifts, ∀ i, |(h i : ℝ)| ≤ T i)
        (_hf : ∀ h ∈ Hshifts,
          F.realAdaptedPolynomialMap (fun _ => 1) (F.realSquareFstPolynomialHom (fun _ => 1) (r h)).coord =
            normalizedShiftLog (s + 1) (fun i => (h i : ℚ)) (-ε h) (-μ h)
              (F.realAdaptedPolynomialMap (fun _ => 1) (A * B * D).coord))
        (_hs : ∀ h ∈ Hshifts,
          F.realAdaptedPolynomialMap (fun _ => 1) (F.realSquareSndPolynomialHom (fun _ => 1) (r h)).coord =
            F.realAdaptedPolynomialMap (fun _ => 1) (A * B * D).coord)
        (_hr : ∀ h ∈ Hshifts, F.squareFiltration.adaptedReducedRealSymbolHom (fun _ => 1) (r h) =
          E h * P h * R h)
        (_hleft : ∀ h ∈ Hshifts, F.adaptedReducedRealSymbolHom (fun _ => 1) A =
          F.reducedSquareRealSymbolHom (fun _ => 1) (E h))
        (_hmiddle : ∀ h ∈ Hshifts, F.adaptedReducedRealSymbolHom (fun _ => 1) B =
          F.reducedSquareRealSymbolHom (fun _ => 1) (P h))
        (_hP : ∀ h ∈ Hshifts, (P h).coord ∈ realificationLieSubalgebra U)
        (_hP₀ : P₀.coord ∈ realificationLieSubalgebra U)
        (_hdiag : ∀ h ∈ Hshifts, F.reducedSquareRealSymbolHom (fun _ => 1) (P h) =
          F.reducedSquareRealSymbolHom (fun _ => 1) P₀)
        (_hE : ∀ h ∈ Hshifts, F.squareFiltration.quotientTop.SymbolSlowBound (F.reducedSquareBasis b ω hF)
          (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers b ω hF)
          (fun _ => 1) T (Real.exp p) (E h))
        (_hR : ∀ h ∈ Hshifts, F.squareFiltration.quotientTop.SymbolRationalGrid (F.reducedSquareBasis b ω hF)
          (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers b ω hF)
          (fun _ => 1) l (R h))
        (_hε : ∀ h ∈ Hshifts, ∀ i, |(b.baseChange ℝ).repr (ε h) i| ≤ Real.exp p)
        (_hμ : ∀ h ∈ Hshifts, (fun i => (b.baseChange ℝ).repr (μ h) i) ∈ realDenominatorGrid l),
        ∃ S K : (σ → ℤ) → E₁, ∀ h ∈ Hshifts,
          (F.realFirstCoefficientDirectionMap B.coord (fun i => (h i : ℝ)) -
            (S h + F.realFirstCoefficientAdjoint (fun _ => 1) B (K h) +
              F.realReducedRelativeCoefficient (fun _ => 1) (fun _ => Nat.zero_lt_one) P₀) ∈ J) ∧
          F.FirstCoefficientSlowBound b ω hF (fun _ => 1) T (Real.exp ((p + C) ^ C)) (S h) ∧
          F.FirstCoefficientGrid b ω hF (fun _ => 1) m (K h)

theorem exists_normalized_common_family (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
      ∀ {σ : Type uσ} {ι : Type uι} {L : Type uL}
        [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
        (F : NilpotentLieFiltration L (s + 1)) (b : Basis ι ℚ L) (ω : ι → ℕ)
        (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
        (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol (fun _ : σ => 1))),
        F.NormalizedCommonFamilySpec b ω hF U C := by
  obtain ⟨C, hC, hbound⟩ := exists_synchronizedSquare_bound.{uσ, uι, uL} s
  refine ⟨C, hC, ?_⟩
  intro σ ι L _ _ _ _ F b ω hF U H p hH hp hι hσ hHp hstructure l hl hlp
  obtain ⟨m, hm, hmp, hlm, hcorrect⟩ := hbound F b ω hF H p hH hp hι hσ hHp hstructure l hl hlp
  refine ⟨m, hm, hmp, hlm, ?_⟩
  intro T hT A B D hA hD Hshifts r E P R P₀ ε μ hbox hf hs hr hleft hmiddle hP hP₀ hdiag hE hR hε hμ
  let S : (σ → ℤ) → F.RealFirstCoefficientModule (fun _ : σ => 1) := fun h =>
    F.coefficientSlowCorrection A (fun i => (h i : ℝ)) (F.realFirstCoefficientConstant (fun _ => 1) (ε h))
      (F.realReducedRelativeCoefficient (fun _ => 1) (fun _ => Nat.zero_lt_one) (E h))
  let K : (σ → ℤ) → F.RealFirstCoefficientModule (fun _ : σ => 1) := fun h =>
    F.coefficientGridCorrection D (fun i => (h i : ℝ)) (F.realFirstCoefficientConstant (fun _ => 1) (μ h))
      (F.realReducedRelativeCoefficient (fun _ => 1) (fun _ => Nat.zero_lt_one) (R h))
  refine ⟨S, K, ?_⟩
  intro h hh
  have hε' := F.realFirstCoefficientConstant_slow (fun _ => 1) b ω hF T hT
    (Real.exp p) (Real.exp_nonneg _) (ε h) (hε h hh)
  have hμ' := F.realFirstCoefficientConstant_grid (fun _ : σ => 1) b ω hF l (μ h) (hμ h hh)
  have hbounds := hcorrect T hT A D hA hD h (hbox h hh) (E h) (R h) (hE h hh) (hR h hh)
    (F.realFirstCoefficientConstant (fun _ : σ => 1) (ε h))
    (F.realFirstCoefficientConstant (fun _ : σ => 1) (μ h)) hε' hμ'
  refine ⟨?_, hbounds.1, hbounds.2⟩
  have hcommon := F.synchronized_normalized_coefficient_common_derivative b ω hF
    (fun i => (h i : ℚ)) (ε h) (μ h) U A B D (r h) (E h) (P h) (R h) P₀
    (hf h hh) (hs h hh) (hr h hh) (hleft h hh) (hmiddle h hh) (hP h hh) hP₀ (hdiag h hh)
  simpa only [Rat.cast_intCast] using hcommon

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.UniformControlledBracketStage
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct Matrix

variable {L μ ι κ ν σ : Type*} [LieRing L] [LieAlgebra ℚ L]
  [Fintype μ] [Fintype ι] [Fintype κ] [Fintype ν] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis μ ℚ L) (w : μ → ℕ)
  (hlayers : ∀ d, F.layer d = Submodule.span ℚ (b '' {i | d ≤ w i}))
  {E V : Submodule ℚ L}

include hlayers in
theorem exists_controlled_bracket_polynomial_step
    (U : LieSubalgebra ℚ (ℝ ⊗[ℚ] L)) (e : Basis ν ℚ E) (f : Basis ι ℚ (L ⧸ V)) (k : κ → L)
    (hgraded : BasisHomogeneousBrackets (b.baseChange ℝ) w)
    {d H J l : ℕ} (hd : 0 < d)
    (hE : ∀ x ∈ E.baseChange ℝ, basisGradeProjection (b.baseChange ℝ) w d x = x)
    (hEU : ∀ x ∈ E.baseChange ℝ, x ∈ U)
    (hH : 1 ≤ H) (hl : 0 < l)
    (hA : ∀ i n, RationalHeightLE (bracketSystemMatrix e f k i n) H)
    (he : ∀ i n, RationalHeightLE (b.repr (e n : L) i) J)
    {p : ℝ} (hp : 0 ≤ p) (hrows : (Fintype.card (κ × ι) : ℝ) ≤ p)
    (hcols : (Fintype.card ν : ℝ) ≤ p) (hHp : (H : ℝ) ≤ Real.exp p)
    (hlp : (l : ℝ) ≤ Real.exp p)
    (T : σ → ℝ) (hT : ∀ i, Real.exp (separationBudget p) ≤ T i)
    (P Pd : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hPU : ∀ α, coefficients P α ∈ U)
    (hPgraded : P ∈ gradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1))
    (hPd : Pd = map ((basisGradeProjection (b.baseChange ℝ) w d).restrictScalars ℚ) P)
    (hPdE : ∀ α, coefficients Pd α ∈ E.baseChange ℝ)
    (small rational : VectorPolynomial σ ℚ (κ × ι → ℝ))
    (hsmallhom : ∀ α, Finsupp.weight (fun _ : σ => (1 : ℕ)) α ≠ d → coefficients small α = 0)
    (hrationalhom : ∀ α, Finsupp.weight (fun _ : σ => (1 : ℕ)) α ≠ d → coefficients rational α = 0)
    (hsmall : ∀ α, ‖coefficients small α‖ ≤ Real.exp p / monomialScale T α)
    (hrational : ∀ α, coefficients rational α ∈ realDenominatorGrid l)
    (heq : ∀ α, realBracketSystem f k (coefficients Pd α) =
      coefficients small α + coefficients rational α) :
    ∃ (m : ℕ) (A B P' : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)),
      0 < m ∧ (m : ℝ) ≤ Real.exp ((p + 2) ^ 36) ∧
      map ((realBracketSystem f k).restrictScalars ℚ) A = small ∧
      map ((realBracketSystem f k).restrictScalars ℚ) B = rational ∧
      (∀ α, coefficients A α ∈ E.baseChange ℝ ∧ coefficients B α ∈ E.baseChange ℝ) ∧
      (∀ α, Finsupp.weight (fun _ : σ => (1 : ℕ)) α ≠ d → coefficients A α = 0) ∧
      (∀ α, Finsupp.weight (fun _ : σ => (1 : ℕ)) α ≠ d → coefficients B α = 0) ∧
      (∀ α, ‖(b.baseChange ℝ).equivFun (coefficients A α)‖ ≤
        (((Fintype.card ν : ℝ) + 1) * (J + 1)) *
          Real.exp ((p + 2) ^ 18 + p) / monomialScale T α) ∧
      (∀ α, (b.baseChange ℝ).equivFun (coefficients B α) ∈
        realDenominatorGrid (matrixDenominator (bracketLiftMatrix b e) * m)) ∧
      P' = bchRemove s A P B ∧ lieBCH s (lieBCH s A P') B = P ∧
      coefficients P' 0 = coefficients P 0 ∧
      P' ∈ gradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) ∧
      (∀ α, coefficients P' α ∈ U) ∧
      (∀ α t, ⁅coefficients (map ((basisGradeProjection (b.baseChange ℝ) w d).restrictScalars ℚ) P') α,
        (1 : ℝ) ⊗ₜ[ℚ] k t⁆ ∈ V.baseChange ℝ) ∧
      ∀ r < d, map ((basisGradeProjection (b.baseChange ℝ) w r).restrictScalars ℚ) P' =
        map ((basisGradeProjection (b.baseChange ℝ) w r).restrictScalars ℚ) P := by
  obtain ⟨Q, hQ, hQzero⟩ := exists_subspace_coordinate_polynomial e Pd hPdE
  have hPd0 : coefficients Pd 0 = 0 := by
    rw [hPd]
    exact gradedPolynomialSubmodule_projection_homogeneous (b.baseChange ℝ) w (fun _ => 1)
      P hPgraded d 0 (by simpa using Nat.ne_of_lt hd)
  have hcoeff (α : σ →₀ ℕ) : bracketSystemLift e (coefficients Q α) = coefficients Pd α := by
    have h := congrArg (fun p => coefficients p α) hQ
    simpa only [coefficients_map, LinearMap.restrictScalars_apply] using h
  have hsmall0 : coefficients small 0 = 0 := hsmallhom 0 (by simpa using Nat.ne_of_lt hd)
  have hrational0 : coefficients rational 0 = 0 := hrationalhom 0 (by simpa using Nat.ne_of_lt hd)
  have h := exists_ambient_bracket_correction_polynomials b e f k hH hl hA he hp hrows hcols hHp hlp
    T hT Q small rational (hQzero 0 hPd0) hsmall0 hrational0 hsmall hrational
    (fun α => by rw [hcoeff]; exact heq α)
  obtain ⟨m, A, B, hm, hmp, hAQ, hBQ, hAB, hAzero, hBzero, hAnorm, hBgrid, hres⟩ := h
  have hAhom : ∀ α, Finsupp.weight (fun _ : σ => (1 : ℕ)) α ≠ d → coefficients A α = 0 :=
    fun α hα => hAzero α (hsmallhom α hα)
  have hBhom : ∀ α, Finsupp.weight (fun _ : σ => (1 : ℕ)) α ≠ d → coefficients B α = 0 :=
    fun α hα => hBzero α (hrationalhom α hα)
  have hgrades := F.polynomial_bchRemove_grades b w hlayers (E.baseChange ℝ) d hE A P B
    (fun α => (hAB α).1) (fun α => (hAB α).2)
  have hAgraded := homogeneous_mem_gradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ => 1)
    d A hAhom (fun α => hE _ (hAB α).1)
  have hBgraded := homogeneous_mem_gradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ => 1)
    d B hBhom (fun α => hE _ (hAB α).2)
  refine ⟨m, A, B, bchRemove s A P B, hm, hmp, hAQ, hBQ, hAB, hAhom, hBhom, hAnorm, hBgrid,
    rfl, bchRemove_factorization F.realification.lowerCentralSeries_eq_bot A P B,
    bchRemove_constant F.realification.lowerCentralSeries_eq_bot A P B
      (hAzero 0 hsmall0) (hBzero 0 hrational0),
    bchRemove_mem_gradedPolynomialSubmodule (b.baseChange ℝ) w hgraded (fun _ => 1) s A P B
      hAgraded hPgraded hBgraded,
    bchRemove_coefficients_mem U s A P B (fun α => hEU _ (hAB α).1) hPU
      (fun α => hEU _ (hAB α).2), ?_, hgrades.2⟩
  intro α t
  rw [hgrades.1, ← hPd]
  simpa only [hQ] using hres α t

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

variable {ι L σ κ : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (w : ι → ℕ)
  (hlayers : ∀ d, F.layer d = Submodule.span ℚ (b '' {i | d ≤ w i}))

include hlayers in
theorem formal_bracket_induction_step (hgraded : BasisHomogeneousBrackets b w) (hs : 2 ≤ s)
    (U : LieSubalgebra ℚ (ℝ ⊗[ℚ] L)) (V : Submodule ℝ (ℝ ⊗[ℚ] L))
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V)
    (hV : BasisGradedSubmodule (b.baseChange ℝ) w V)
    (k : κ → ℝ ⊗[ℚ] L) (hk : ∀ t, basisGradeProjection (b.baseChange ℝ) w 1 (k t) = k t)
    {j : ℕ} (hj : 2 ≤ j)
    (P A B : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot)
    (hPU : ∀ α, coefficients P.coord α ∈ U)
    (hAU : ∀ α, coefficients A.coord α ∈ U)
    (hBU : ∀ α, coefficients B.coord α ∈ U)
    (hA : ∀ α, basisGradeProjection (b.baseChange ℝ) w (j - 1) (coefficients A.coord α) =
      coefficients A.coord α)
    (hB : ∀ α, basisGradeProjection (b.baseChange ℝ) w (j - 1) (coefficients B.coord α) =
      coefficients B.coord α)
    (S R : κ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) (hSR : PolynomialLiftSystem P S R)
    (hR : ∀ t α, coefficients (R t - monomial 0 (k t)) α ∈ V ⊔ (F.realLayer j).toSubmodule)
    (hlower : ∀ d < j - 1, ∀ t α,
      ⁅basisGradeProjection (b.baseChange ℝ) w d (coefficients P.coord α), k t⁆ ∈ V)
    (hleft : ∀ t α, coefficients (S t - monomial 0 (k t) - ⁅A.coord, monomial 0 (k t)⁆) α ∈
      V ⊔ (F.realLayer (j + 1)).toSubmodule)
    (hright : ∀ t α, coefficients (R t - monomial 0 (k t) + ⁅B.coord, monomial 0 (k t)⁆) α ∈
      V ⊔ (F.realLayer (j + 1)).toSubmodule) :
    let P' := A⁻¹ * P * B⁻¹
    let S' := fun t => dualAdjoint A⁻¹ (S t)
    let R' := fun t => dualAdjoint B (R t)
    A * P' * B = P ∧ (∀ α, coefficients P'.coord α ∈ U) ∧
      (∀ d < j - 1,
        VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w d).restrictScalars ℚ) P'.coord =
        VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w d).restrictScalars ℚ) P.coord) ∧
      (∀ d < j, ∀ t α,
        ⁅basisGradeProjection (b.baseChange ℝ) w d (coefficients P'.coord α), k t⁆ ∈ V) ∧
      PolynomialLiftSystem P' S' R' ∧
      ∀ t α,
        coefficients (S' t - monomial 0 (k t)) α ∈ V ⊔ (F.realLayer (j + 1)).toSubmodule ∧
        coefficients (R' t - monomial 0 (k t)) α ∈ V ⊔ (F.realLayer (j + 1)).toSubmodule ∧
        ⁅coefficients P'.coord α, k t⁆ ∈ V ⊔ (F.realLayer (j + 1)).toSubmodule := by
  intro P' S' R'
  let Vq := V.restrictScalars ℚ
  let p := VectorPolynomial.map
    ((basisGradeProjection (b.baseChange ℝ) w (j - 1)).restrictScalars ℚ) P.coord
  have hW (d : ℕ) (x : ℝ ⊗[ℚ] L) :
      x ∈ Vq ⊔ F.realification.layer d ↔ x ∈ V ⊔ (F.realLayer d).toSubmodule := by
    change x ∈ V.restrictScalars ℚ ⊔ (F.realLayer d).toSubmodule.restrictScalars ℚ ↔ _
    rw [← Submodule.restrictScalars_sup]
    rfl
  have hp : p ∈ F.realification.polynomialFiltration.layer (j - 1) := by
    intro α
    rw [coefficients_map]
    exact F.realGradeProjection_mem_layer b w hlayers (j - 1) _
  have ha : A.coord ∈ F.realification.polynomialFiltration.layer (j - 1) := by
    intro α
    rw [← hA α]
    exact F.realGradeProjection_mem_layer b w hlayers (j - 1) _
  have hb : B.coord ∈ F.realification.polynomialFiltration.layer (j - 1) := by
    intro α
    rw [← hB α]
    exact F.realGradeProjection_mem_layer b w hlayers (j - 1) _
  have hkl (t : κ) : k t ∈ F.realification.layer 1 := by
    rw [F.realification.one_eq_top]
    trivial
  have hstep : j - 1 + 2 = j + 1 := by omega
  have hrem (t : κ) (α : σ →₀ ℕ) :
      coefficients (⁅P.coord - p, monomial (R := ℚ) 0 (k t)⁆ :
        VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α ∈ V ⊔ (F.realLayer (j + 1)).toSubmodule := by
    have h := F.real_current_bracket_remainder b w hlayers V (j - 1)
      (coefficients P.coord α) (k t) (hkl t) (fun d hd => hlower d hd t α)
    rw [hstep] at h
    simpa only [p, coefficients_lie_constant, map_sub, Finsupp.sub_apply, coefficients_map,
      LinearMap.restrictScalars_apply] using h
  have hnorm := F.realification.polynomialFiltration.current_layer_normalization hs
    (coefficientLieSubalgebra U) (coefficientSubmodule Vq)
    (fun X hX Y hY => coefficientSubmodule_invariant U Vq hUV X Y hX hY)
    hj P A B hPU hAU hBU ha hb S R (fun t => monomial 0 (k t)) p hp hSR
    (fun t => (mem_coefficient_sup_polynomialLayer F.realification Vq j _).mpr
      (fun α => (hW j _).mpr (hR t α)))
    (fun t => (mem_coefficient_sup_polynomialLayer F.realification Vq (j + 1) _).mpr
      (fun α => (hW (j + 1) _).mpr (hrem t α)))
    (fun t => (mem_coefficient_sup_polynomialLayer F.realification Vq (j + 1) _).mpr
      (fun α => (hW (j + 1) _).mpr (hleft t α)))
    (fun t => (mem_coefficient_sup_polynomialLayer F.realification Vq (j + 1) _).mpr
      (fun α => (hW (j + 1) _).mpr (hright t α)))
  obtain ⟨hprod, hP'U, _, _, hS'R', hcurrent⟩ := hnorm
  let E := LinearMap.ker (basisGradeProjection (b.baseChange ℝ) w (j - 1) - LinearMap.id)
  have hE : ∀ x ∈ E, basisGradeProjection (b.baseChange ℝ) w (j - 1) x = x := by
    intro x hx
    exact sub_eq_zero.mp hx
  have haE : ∀ α, coefficients A.coord α ∈ E := fun α => sub_eq_zero.mpr (hA α)
  have hbE : ∀ α, coefficients B.coord α ∈ E := fun α => sub_eq_zero.mpr (hB α)
  have hgrades := F.polynomial_bchRemove_grades b w hlayers E (j - 1) hE A.coord P.coord B.coord haE hbE
  have hgrade : VectorPolynomial.map
      ((basisGradeProjection (b.baseChange ℝ) w (j - 1)).restrictScalars ℚ) P'.coord =
      p - A.coord - B.coord := hgrades.1
  have hcur (t : κ) (α : σ →₀ ℕ) :
      ⁅basisGradeProjection (b.baseChange ℝ) w (j - 1) (coefficients P'.coord α), k t⁆ ∈ V := by
    apply F.real_mem_of_homogeneous_mem_sup_next b w hlayers V hV j
    · have h := (hgraded.baseChange b w).projection_lie (b.baseChange ℝ) w
        (basisCoordinateProjection_idempotent (b.baseChange ℝ) {i | w i = j - 1}
          (coefficients P'.coord α)) (hk t)
      simp only [Nat.sub_add_cancel (by omega : 1 ≤ j)] at h
      exact h
    · have h := (hW (j + 1) _).mp
        ((mem_coefficient_sup_polynomialLayer F.realification Vq (j + 1) _).mp
          (hcurrent t).2.2 α)
      rw [← hgrade, coefficients_lie_constant, coefficients_map] at h
      exact h
  have hall (d : ℕ) (hd : d < j) (t : κ) (α : σ →₀ ℕ) :
      ⁅basisGradeProjection (b.baseChange ℝ) w d (coefficients P'.coord α), k t⁆ ∈ V := by
    rcases lt_or_eq_of_le (show d ≤ j - 1 by omega) with hlt | rfl
    · have h := congrArg (fun Q => coefficients Q α) (hgrades.2 d hlt)
      simp only [coefficients_map, LinearMap.restrictScalars_apply] at h
      have he : basisGradeProjection (b.baseChange ℝ) w d (coefficients P'.coord α) =
          basisGradeProjection (b.baseChange ℝ) w d (coefficients P.coord α) := h
      rw [he]
      exact hlower d hlt t α
    · exact hcur t α
  refine ⟨hprod, hP'U, hgrades.2, hall, hS'R', fun t α => ⟨?_, ?_, ?_⟩⟩
  · exact (hW (j + 1) _).mp
      ((mem_coefficient_sup_polynomialLayer F.realification Vq (j + 1) _).mp (hcurrent t).1 α)
  · exact (hW (j + 1) _).mp
      ((mem_coefficient_sup_polynomialLayer F.realification Vq (j + 1) _).mp (hcurrent t).2.1 α)
  · have h := F.real_current_bracket_remainder b w hlayers V (j - 1)
      (coefficients P'.coord α) (k t) (hkl t) (fun d hd => hall d (by omega) t α)
    rw [hstep] at h
    have ht := (V ⊔ (F.realLayer (j + 1)).toSubmodule).add_mem h
      (Submodule.mem_sup_left (hcur t α))
    simpa only [sub_lie, sub_add_cancel] using ht

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {μ ι κ σ L : Type*} [Fintype ι] [Fintype κ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} (F : NilpotentLieFiltration L s) (b : Basis μ ℚ L) (w : μ → ℕ)
  (hlayers : ∀ d, F.layer d = Submodule.span ℚ (b '' {i | d ≤ w i}))
  {V : Submodule ℚ L}

include hlayers in
theorem bracket_array_matching_remainder
    (hV : BasisGradedSubmodule (b.baseChange ℝ) w (V.baseChange ℝ))
    (f : Basis ι ℚ (L ⧸ V)) (k : κ → L) (j : ℕ)
    (X : κ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (A : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hX : ∀ t α, coefficients (X t) α ∈ V.baseChange ℝ ⊔ (F.realLayer j).toSubmodule)
    (hA : map ((realBracketSystem f k).restrictScalars ℚ) A =
      liftQuotientArray f (fun t =>
        map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) (X t))) :
    ∀ t α, coefficients (X t - ⁅A, monomial 0 ((1 : ℝ) ⊗ₜ[ℚ] k t)⁆) α ∈
      V.baseChange ℝ ⊔ (F.realLayer (j + 1)).toSubmodule := by
  have hmatch := bracket_system_matches_lift_array f k A _ hA
  intro t
  exact F.polynomial_lift_matching_remainder b w hlayers (V.baseChange ℝ) hV j
    (X t) _ (hX t) (hmatch t)

include hlayers in
theorem bracket_arrays_match_lifts
    (hV : BasisGradedSubmodule (b.baseChange ℝ) w (V.baseChange ℝ))
    (f : Basis ι ℚ (L ⧸ V)) (k : κ → L) (j : ℕ)
    (S R : κ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (A B : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hS : ∀ t α, coefficients (S t - monomial 0 ((1 : ℝ) ⊗ₜ[ℚ] k t)) α ∈
      V.baseChange ℝ ⊔ (F.realLayer j).toSubmodule)
    (hR : ∀ t α, coefficients (R t - monomial 0 ((1 : ℝ) ⊗ₜ[ℚ] k t)) α ∈
      V.baseChange ℝ ⊔ (F.realLayer j).toSubmodule)
    (hA : map ((realBracketSystem f k).restrictScalars ℚ) A =
      liftQuotientArray f (fun t => map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ)
        (S t - monomial 0 ((1 : ℝ) ⊗ₜ[ℚ] k t))))
    (hB : map ((realBracketSystem f k).restrictScalars ℚ) B =
      liftQuotientArray f (fun t => map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ)
        (-(R t - monomial 0 ((1 : ℝ) ⊗ₜ[ℚ] k t))))) :
    (∀ t α, coefficients (S t - monomial 0 ((1 : ℝ) ⊗ₜ[ℚ] k t) -
      ⁅A, monomial 0 ((1 : ℝ) ⊗ₜ[ℚ] k t)⁆) α ∈ V.baseChange ℝ ⊔ (F.realLayer (j + 1)).toSubmodule) ∧
    ∀ t α, coefficients (R t - monomial 0 ((1 : ℝ) ⊗ₜ[ℚ] k t) +
      ⁅B, monomial 0 ((1 : ℝ) ⊗ₜ[ℚ] k t)⁆) α ∈ V.baseChange ℝ ⊔ (F.realLayer (j + 1)).toSubmodule := by
  refine ⟨F.bracket_array_matching_remainder b w hlayers hV f k j _ A hS hA, ?_⟩
  have hneg : ∀ t α, coefficients (-(R t - monomial 0 ((1 : ℝ) ⊗ₜ[ℚ] k t))) α ∈
      V.baseChange ℝ ⊔ (F.realLayer j).toSubmodule := by
    intro t α
    rw [map_neg, Finsupp.neg_apply]
    exact Submodule.neg_mem _ (hR t α)
  have hmatch := F.bracket_array_matching_remainder b w hlayers hV f k j _ B hneg hB
  intro t α
  have he : R t - monomial 0 ((1 : ℝ) ⊗ₜ[ℚ] k t) + ⁅B, monomial 0 ((1 : ℝ) ⊗ₜ[ℚ] k t)⁆ =
      -(-(R t - monomial 0 ((1 : ℝ) ⊗ₜ[ℚ] k t)) - ⁅B, monomial 0 ((1 : ℝ) ⊗ₜ[ℚ] k t)⁆) := by abel
  rw [he, map_neg, Finsupp.neg_apply]
  exact Submodule.neg_mem _ (hmatch t α)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

variable {ι L σ κ : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (w : ι → ℕ)
  (hlayers : ∀ d, F.layer d = Submodule.span ℚ (b '' {i | d ≤ w i}))

include hlayers in
theorem formal_current_bracket_equation (hgraded : BasisHomogeneousBrackets b w) (hs : 2 ≤ s)
    (U : LieSubalgebra ℚ (ℝ ⊗[ℚ] L)) (V : Submodule ℝ (ℝ ⊗[ℚ] L))
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V)
    (hV : BasisGradedSubmodule (b.baseChange ℝ) w V)
    (k : κ → ℝ ⊗[ℚ] L) (hk : ∀ t, basisGradeProjection (b.baseChange ℝ) w 1 (k t) = k t)
    {j : ℕ} (hj : 2 ≤ j) (P : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot)
    (hPU : ∀ α, coefficients P.coord α ∈ U)
    (S R : κ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) (hSR : PolynomialLiftSystem P S R)
    (hR : ∀ t α, coefficients (R t - monomial 0 (k t)) α ∈ V ⊔ (F.realLayer j).toSubmodule)
    (hlower : ∀ d < j - 1, ∀ t α,
      ⁅basisGradeProjection (b.baseChange ℝ) w d (coefficients P.coord α), k t⁆ ∈ V) :
    ∀ t α, ⁅basisGradeProjection (b.baseChange ℝ) w (j - 1) (coefficients P.coord α), k t⁆ -
      (basisGradeProjection (b.baseChange ℝ) w j (coefficients (S t) α) -
        basisGradeProjection (b.baseChange ℝ) w j (coefficients (R t) α)) ∈ V := by
  let Vq := V.restrictScalars ℚ
  let p := VectorPolynomial.map
    ((basisGradeProjection (b.baseChange ℝ) w (j - 1)).restrictScalars ℚ) P.coord
  have hW (d : ℕ) (x : ℝ ⊗[ℚ] L) :
      x ∈ Vq ⊔ F.realification.layer d ↔ x ∈ V ⊔ (F.realLayer d).toSubmodule := by
    change x ∈ V.restrictScalars ℚ ⊔ (F.realLayer d).toSubmodule.restrictScalars ℚ ↔ _
    rw [← Submodule.restrictScalars_sup]
    rfl
  have hp : p ∈ F.realification.polynomialFiltration.layer (j - 1) := by
    intro α
    rw [coefficients_map]
    exact F.realGradeProjection_mem_layer b w hlayers (j - 1) _
  have hk1 (t : κ) : k t ∈ F.realification.layer 1 := by
    rw [F.realification.one_eq_top]
    trivial
  have hstep : j - 1 + 2 = j + 1 := by omega
  intro t α
  have hrem : (⁅P.coord - p, monomial (R := ℚ) 0 (k t)⁆ : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) ∈
      coefficientSubmodule Vq ⊔ F.realification.polynomialFiltration.layer (j + 1) := by
    apply (mem_coefficient_sup_polynomialLayer F.realification Vq (j + 1) _).mpr
    intro β
    apply (hW (j + 1) _).mpr
    have h := F.real_current_bracket_remainder b w hlayers V (j - 1)
      (coefficients P.coord β) (k t) (hk1 t) (fun d hd => hlower d hd t β)
    rw [hstep] at h
    simpa only [p, coefficients_lie_constant, map_sub, Finsupp.sub_apply,
      coefficients_map, LinearMap.restrictScalars_apply] using h
  have hconst : monomial (R := ℚ) (0 : σ →₀ ℕ) (k t) ∈ F.realification.polynomialFiltration.layer 1 :=
    F.realification.monomial_mem_polynomialLayer 1 0 (hk1 t)
  have h := F.realification.polynomialFiltration.adjoint_current_layer_relation
    (coefficientLieSubalgebra U) (coefficientSubmodule Vq)
    (fun X hX Y hY => coefficientSubmodule_invariant U Vq hUV X Y hX hY)
    hs (by omega) P hPU (R t) (monomial 0 (k t)) p hp hconst
    ((mem_coefficient_sup_polynomialLayer F.realification Vq j _).mpr
      (fun β => (hW j _).mpr (hR t β))) hrem
  rw [← hSR t] at h
  have hc := (hW (j + 1) _).mp
    ((mem_coefficient_sup_polynomialLayer F.realification Vq (j + 1) _).mp h α)
  have hscalar : ⁅basisGradeProjection (b.baseChange ℝ) w (j - 1) (coefficients P.coord α), k t⁆ -
      (coefficients (S t) α - coefficients (R t) α) ∈ V ⊔ (F.realLayer (j + 1)).toSubmodule := by
    simpa only [p, map_sub, Finsupp.sub_apply, coefficients_lie_constant,
      coefficients_map, LinearMap.restrictScalars_apply] using hc
  have hhom : basisGradeProjection (b.baseChange ℝ) w j
      ⁅basisGradeProjection (b.baseChange ℝ) w (j - 1) (coefficients P.coord α), k t⁆ =
      ⁅basisGradeProjection (b.baseChange ℝ) w (j - 1) (coefficients P.coord α), k t⁆ := by
    have hh := (hgraded.baseChange b w).projection_lie (b.baseChange ℝ) w
      (basisCoordinateProjection_idempotent (b.baseChange ℝ) {i | w i = j - 1}
        (coefficients P.coord α)) (hk t)
    simp only [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hh
    exact hh
  have hproj := F.realGradeProjection_mem_of_mem_sup_next b w hlayers V hV j _ hscalar
  simpa only [map_sub, hhom] using hproj

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

variable {ι L σ κ : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (w : ι → ℕ)
  (hlayers : ∀ d, F.layer d = Submodule.span ℚ (b '' {i | d ≤ w i}))

include hlayers in
theorem formal_current_bracket_equation_mod (hgraded : BasisHomogeneousBrackets b w) (hs : 2 ≤ s)
    (U : LieSubalgebra ℚ (ℝ ⊗[ℚ] L)) (V : Submodule ℝ (ℝ ⊗[ℚ] L))
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V)
    (hV : BasisGradedSubmodule (b.baseChange ℝ) w V)
    (k : κ → ℝ ⊗[ℚ] L) (hk : ∀ t, basisGradeProjection (b.baseChange ℝ) w 1 (k t) = k t)
    {j : ℕ} (hj : 2 ≤ j) (P : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot)
    (hPU : ∀ α, coefficients P.coord α ∈ U)
    (S R : κ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hSR : PolynomialLiftSystemMod (V.restrictScalars ℚ) P S R)
    (hR : ∀ t α, coefficients (R t - monomial 0 (k t)) α ∈ V ⊔ (F.realLayer j).toSubmodule)
    (hlower : ∀ d < j - 1, ∀ t α,
      ⁅basisGradeProjection (b.baseChange ℝ) w d (coefficients P.coord α), k t⁆ ∈ V) :
    ∀ t α, ⁅basisGradeProjection (b.baseChange ℝ) w (j - 1) (coefficients P.coord α), k t⁆ -
      (basisGradeProjection (b.baseChange ℝ) w j (coefficients (S t) α) -
        basisGradeProjection (b.baseChange ℝ) w j (coefficients (R t) α)) ∈ V := by
  obtain ⟨S₀, hS₀, herror⟩ := PolynomialLiftSystemMod.exact_left (V.restrictScalars ℚ) P S R hSR
  have hcurrent := F.formal_current_bracket_equation b w hlayers hgraded hs U V hUV hV
    k hk hj P hPU S₀ R hS₀ hR hlower
  intro t α
  have he := hV j (coefficients (S t - S₀ t) α) (herror t α)
  simp only [map_sub, Finsupp.sub_apply] at he
  have h := V.sub_mem (hcurrent t α) he
  convert h using 1
  abel

include hlayers in
theorem formal_bracket_induction_step_mod (hgraded : BasisHomogeneousBrackets b w) (hs : 2 ≤ s)
    (U : LieSubalgebra ℚ (ℝ ⊗[ℚ] L)) (V : Submodule ℝ (ℝ ⊗[ℚ] L))
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V)
    (hV : BasisGradedSubmodule (b.baseChange ℝ) w V)
    (k : κ → ℝ ⊗[ℚ] L) (hk : ∀ t, basisGradeProjection (b.baseChange ℝ) w 1 (k t) = k t)
    {j : ℕ} (hj : 2 ≤ j)
    (P A B : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot)
    (hPU : ∀ α, coefficients P.coord α ∈ U)
    (hAU : ∀ α, coefficients A.coord α ∈ U) (hBU : ∀ α, coefficients B.coord α ∈ U)
    (hA : ∀ α, basisGradeProjection (b.baseChange ℝ) w (j - 1) (coefficients A.coord α) = coefficients A.coord α)
    (hB : ∀ α, basisGradeProjection (b.baseChange ℝ) w (j - 1) (coefficients B.coord α) = coefficients B.coord α)
    (S R : κ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hSR : PolynomialLiftSystemMod (V.restrictScalars ℚ) P S R)
    (hR : ∀ t α, coefficients (R t - monomial 0 (k t)) α ∈ V ⊔ (F.realLayer j).toSubmodule)
    (hlower : ∀ d < j - 1, ∀ t α,
      ⁅basisGradeProjection (b.baseChange ℝ) w d (coefficients P.coord α), k t⁆ ∈ V)
    (hleft : ∀ t α, coefficients (S t - monomial 0 (k t) - ⁅A.coord, monomial 0 (k t)⁆) α ∈
      V ⊔ (F.realLayer (j + 1)).toSubmodule)
    (hright : ∀ t α, coefficients (R t - monomial 0 (k t) + ⁅B.coord, monomial 0 (k t)⁆) α ∈
      V ⊔ (F.realLayer (j + 1)).toSubmodule) :
    let P' := A⁻¹ * P * B⁻¹
    let S' := fun t => dualAdjoint A⁻¹ (S t)
    let R' := fun t => dualAdjoint B (R t)
    A * P' * B = P ∧ (∀ α, coefficients P'.coord α ∈ U) ∧
      (∀ d < j - 1,
        VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w d).restrictScalars ℚ) P'.coord =
        VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w d).restrictScalars ℚ) P.coord) ∧
      (∀ d < j, ∀ t α,
        ⁅basisGradeProjection (b.baseChange ℝ) w d (coefficients P'.coord α), k t⁆ ∈ V) ∧
      PolynomialLiftSystemMod (V.restrictScalars ℚ) P' S' R' ∧
      ∀ t α,
        coefficients (S' t - monomial 0 (k t)) α ∈ V ⊔ (F.realLayer (j + 1)).toSubmodule ∧
        coefficients (R' t - monomial 0 (k t)) α ∈ V ⊔ (F.realLayer (j + 1)).toSubmodule ∧
        ⁅coefficients P'.coord α, k t⁆ ∈ V ⊔ (F.realLayer (j + 1)).toSubmodule := by
  intro P' S' R'
  obtain ⟨S₀, hS₀, herror⟩ := PolynomialLiftSystemMod.exact_left (V.restrictScalars ℚ) P S R hSR
  have hleft₀ (t : κ) (α : σ →₀ ℕ) :
      coefficients (S₀ t - monomial 0 (k t) - ⁅A.coord, monomial 0 (k t)⁆) α ∈
        V ⊔ (F.realLayer (j + 1)).toSubmodule := by
    have h := (V ⊔ (F.realLayer (j + 1)).toSubmodule).sub_mem
      (hleft t α) (Submodule.mem_sup_left (herror t α))
    simp only [map_sub, Finsupp.sub_apply] at h ⊢
    convert h using 1
    abel
  have hstep := F.formal_bracket_induction_step b w hlayers hgraded hs U V hUV hV k hk hj
    P A B hPU hAU hBU hA hB S₀ R hS₀ hR hlower hleft₀ hright
  obtain ⟨hprod, hU, hbelow, hbracket, _, hnext⟩ := hstep
  have hAi : ∀ α, coefficients (A⁻¹).coord α ∈ U := (coefficientLieSubalgebra U).neg_mem hAU
  refine ⟨hprod, hU, hbelow, hbracket,
    PolynomialLiftSystemMod.remove U (V.restrictScalars ℚ) hUV P A B hAU S R hSR,
    fun t α => ⟨?_, (hnext t α).2.1, (hnext t α).2.2⟩⟩
  have he := dualAdjoint_mem_coefficientSubmodule U (V.restrictScalars ℚ) hUV A⁻¹
    (S t - S₀ t) hAi (herror t)
  have heq : dualAdjoint A⁻¹ (S t) - monomial 0 (k t) =
      dualAdjoint A⁻¹ (S t - S₀ t) + (dualAdjoint A⁻¹ (S₀ t) - monomial 0 (k t)) := by
    rw [dualAdjoint_sub]
    abel
  change coefficients (dualAdjoint A⁻¹ (S t) - monomial 0 (k t)) α ∈ _
  rw [heq, map_add, Finsupp.add_apply]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (he α)) (hnext t α).1

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

variable {L μ ι κ ν σ : Type*} [LieRing L] [LieAlgebra ℚ L]
  [Fintype μ] [Fintype ι] [Fintype κ] [Fintype ν] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis μ ℚ L) (w : μ → ℕ)
  (hlayers : ∀ d, F.layer d = Submodule.span ℚ (b '' {i | d ≤ w i}))
  {E V : Submodule ℚ L}

include hlayers in
theorem exists_controlled_formal_bracket_step
    (hgraded : BasisHomogeneousBrackets b w) (hs : 2 ≤ s)
    (U : LieSubalgebra ℚ (ℝ ⊗[ℚ] L))
    (hUV : ∀ u ∈ U, ∀ v ∈ V.baseChange ℝ, ⁅u, v⁆ ∈ V.baseChange ℝ)
    (hV : BasisGradedSubmodule (b.baseChange ℝ) w (V.baseChange ℝ))
    (e : Basis ν ℚ E) (f : Basis ι ℚ (L ⧸ V)) (k : κ → L)
    (hk : ∀ t, basisGradeProjection (b.baseChange ℝ) w 1 ((1 : ℝ) ⊗ₜ[ℚ] k t) =
      (1 : ℝ) ⊗ₜ[ℚ] k t)
    {j H J Q l : ℕ} (hj : 2 ≤ j)
    (hE : ∀ x ∈ E.baseChange ℝ, basisGradeProjection (b.baseChange ℝ) w (j - 1) x = x)
    (hEU : ∀ x ∈ E.baseChange ℝ, x ∈ U)
    (hH : 1 ≤ H) (hl : 0 < l)
    (hA : ∀ i n, RationalHeightLE (bracketSystemMatrix e f k i n) H)
    (he : ∀ i n, RationalHeightLE (b.repr (e n : L) i) J)
    (hf : ∀ i n, RationalHeightLE (f.repr (V.mkQ (b n)) i) Q)
    {p M : ℝ} (hp : 0 ≤ p) (hM : 0 ≤ M)
    (hrows : (Fintype.card (κ × ι) : ℝ) ≤ p) (hcols : (Fintype.card ν : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p)
    (hlp : ((matrixDenominator (quotientCoordinateMatrix b f) * l : ℕ) : ℝ) ≤ Real.exp p)
    (hMp : (((Fintype.card μ : ℝ) + 1) * (Q + 1)) * M ≤ Real.exp p)
    (T : σ → ℝ) (hT : ∀ i, Real.exp (separationBudget p) ≤ T i)
    (P : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot)
    (hPU : ∀ α, coefficients P.coord α ∈ U)
    (hPgraded : P.coord ∈ gradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1))
    (hPE : ∀ α, basisGradeProjection (b.baseChange ℝ) w (j - 1) (coefficients P.coord α) ∈ E.baseChange ℝ)
    (S R : κ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hSR : PolynomialLiftSystemMod ((V.baseChange ℝ).restrictScalars ℚ) P S R)
    (hSgraded : ∀ t, S t ∈ shiftedGradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) 1)
    (hRgraded : ∀ t, R t ∈ shiftedGradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) 1)
    (hS : ∀ t α, coefficients (S t - monomial 0 ((1 : ℝ) ⊗ₜ[ℚ] k t)) α ∈
      V.baseChange ℝ ⊔ (F.realLayer j).toSubmodule)
    (hR : ∀ t α, coefficients (R t - monomial 0 ((1 : ℝ) ⊗ₜ[ℚ] k t)) α ∈
      V.baseChange ℝ ⊔ (F.realLayer j).toSubmodule)
    (hlower : ∀ d < j - 1, ∀ t α,
      ⁅basisGradeProjection (b.baseChange ℝ) w d (coefficients P.coord α), (1 : ℝ) ⊗ₜ[ℚ] k t⁆ ∈ V.baseChange ℝ)
    (hsmall : ∀ t α, ‖(b.baseChange ℝ).equivFun (coefficients (S t) α)‖ ≤ M / monomialScale T α)
    (hrational : ∀ t α, (b.baseChange ℝ).equivFun (coefficients (R t) α) ∈ realDenominatorGrid l) :
    ∃ (m : ℕ) (A B : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot),
      0 < m ∧ (m : ℝ) ≤ Real.exp ((p + 2) ^ 36) ∧
      (∀ α, coefficients A.coord α ∈ E.baseChange ℝ ∧ coefficients B.coord α ∈ E.baseChange ℝ) ∧
      (∀ α, Finsupp.weight (fun _ : σ => (1 : ℕ)) α ≠ j - 1 → coefficients A.coord α = 0) ∧
      (∀ α, Finsupp.weight (fun _ : σ => (1 : ℕ)) α ≠ j - 1 → coefficients B.coord α = 0) ∧
      (∀ α, ‖(b.baseChange ℝ).equivFun (coefficients A.coord α)‖ ≤
        (((Fintype.card ν : ℝ) + 1) * (J + 1)) * Real.exp ((p + 2) ^ 18 + p) / monomialScale T α) ∧
      (∀ α, (b.baseChange ℝ).equivFun (coefficients B.coord α) ∈
        realDenominatorGrid (matrixDenominator (bracketLiftMatrix b e) * m)) ∧
      let P' := A⁻¹ * P * B⁻¹
      let S' := fun t => dualAdjoint A⁻¹ (S t)
      let R' := fun t => dualAdjoint B (R t)
      A * P' * B = P ∧ coefficients P'.coord 0 = coefficients P.coord 0 ∧
        P'.coord ∈ gradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) ∧
        (∀ α, coefficients P'.coord α ∈ U) ∧
        (∀ d < j - 1,
          VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w d).restrictScalars ℚ) P'.coord =
          VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w d).restrictScalars ℚ) P.coord) ∧
        (∀ d < j, ∀ t α,
          ⁅basisGradeProjection (b.baseChange ℝ) w d (coefficients P'.coord α), (1 : ℝ) ⊗ₜ[ℚ] k t⁆ ∈ V.baseChange ℝ) ∧
        PolynomialLiftSystemMod ((V.baseChange ℝ).restrictScalars ℚ) P' S' R' ∧
        ∀ t α,
          coefficients (S' t - monomial 0 ((1 : ℝ) ⊗ₜ[ℚ] k t)) α ∈ V.baseChange ℝ ⊔ (F.realLayer (j + 1)).toSubmodule ∧
          coefficients (R' t - monomial 0 ((1 : ℝ) ⊗ₜ[ℚ] k t)) α ∈ V.baseChange ℝ ⊔ (F.realLayer (j + 1)).toSubmodule ∧
          ⁅coefficients P'.coord α, (1 : ℝ) ⊗ₜ[ℚ] k t⁆ ∈ V.baseChange ℝ ⊔ (F.realLayer (j + 1)).toSubmodule := by
  let π := (basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ
  let Pd := VectorPolynomial.map
    ((basisGradeProjection (b.baseChange ℝ) w (j - 1)).restrictScalars ℚ) P.coord
  let small := liftQuotientArray f (fun t => VectorPolynomial.map π (S t - monomial 0 ((1 : ℝ) ⊗ₜ[ℚ] k t)))
  let rational := liftQuotientArray f (fun t => VectorPolynomial.map π (-(R t - monomial 0 ((1 : ℝ) ⊗ₜ[ℚ] k t))))
  have hTpos (i : σ) : 0 < T i := (Real.exp_pos _).trans_le (hT i)
  have hcurrent := F.formal_current_bracket_equation_mod b w hlayers hgraded hs U (V.baseChange ℝ)
    hUV hV (fun t => (1 : ℝ) ⊗ₜ[ℚ] k t) hk hj P hPU S R hSR hR hlower
  have harr := bracket_array_equation_of_current_relation f k
    (basisGradeProjection (b.baseChange ℝ) w j) Pd S R (fun t α => by
      rw [coefficients_map]
      exact hcurrent t α)
  have hsmallhom := projected_lift_array_homogeneous b w f k hj hk S hSgraded
  have hrhom : ∀ α, Finsupp.weight (fun _ : σ => (1 : ℕ)) α ≠ j - 1 → coefficients rational α = 0 := by
    intro α hα
    change coefficients (liftQuotientArray f (fun t => VectorPolynomial.map π (-(R t - monomial 0 ((1 : ℝ) ⊗ₜ[ℚ] k t))))) α = 0
    rw [liftQuotientArray_map_neg, map_neg, Finsupp.neg_apply]
    rw [projected_lift_array_homogeneous b w f k hj hk R hRgraded α hα, neg_zero]
  have hsbound (α : σ →₀ ℕ) : ‖coefficients small α‖ ≤ Real.exp p / monomialScale T α :=
    (projected_lift_array_bound b w f k hj hk hf T hTpos hM S hsmall α).trans
      (div_le_div_of_nonneg_right hMp (monomialScale_pos T hTpos α).le)
  have hrgrid (α : σ →₀ ℕ) : coefficients rational α ∈
      realDenominatorGrid (matrixDenominator (quotientCoordinateMatrix b f) * l) := by
    change coefficients (liftQuotientArray f (fun t => VectorPolynomial.map π (-(R t - monomial 0 ((1 : ℝ) ⊗ₜ[ℚ] k t))))) α ∈ _
    rw [liftQuotientArray_map_neg, map_neg, Finsupp.neg_apply]
    exact realDenominatorGrid_neg _ (projected_lift_array_grid b w f k hj hk l R hrational α)
  have h := F.exists_controlled_bracket_polynomial_step b w hlayers U e f k (hgraded.baseChange b w)
    (by omega : 0 < j - 1) hE hEU hH (Nat.mul_pos (matrixDenominator_pos _) hl)
    hA he hp hrows hcols hHp hlp T hT P.coord Pd hPU hPgraded rfl
    (fun α => by rw [coefficients_map]; exact hPE α) small rational hsmallhom hrhom hsbound hrgrid harr
  obtain ⟨m, a, c, Pnew, hm, hmp, haQ, hcQ, hac, hahom, hchom, hanorm, hcgrid,
    hremove, _, hconstant, hnewgraded, _, _, _⟩ := h
  have hmatching := F.bracket_arrays_match_lifts b w hlayers hV f k j S R a c hS hR haQ hcQ
  have hstep := F.formal_bracket_induction_step_mod b w hlayers hgraded hs U (V.baseChange ℝ) hUV hV
    (fun t => (1 : ℝ) ⊗ₜ[ℚ] k t) hk hj P ⟨a⟩ ⟨c⟩ hPU
    (fun α => hEU _ (hac α).1) (fun α => hEU _ (hac α).2)
    (fun α => hE _ (hac α).1) (fun α => hE _ (hac α).2) S R hSR hR hlower hmatching.1 hmatching.2
  obtain ⟨hprod, hnewU, hbelow, hbrackets, hlifts, hrems⟩ := hstep
  refine ⟨m, ⟨a⟩, ⟨c⟩, hm, hmp, hac, hahom, hchom, hanorm, hcgrid,
    hprod, ?_, ?_, hnewU, hbelow, hbrackets, hlifts, hrems⟩
  · change coefficients (bchRemove s a P.coord c) 0 = coefficients P.coord 0
    rw [← hremove]
    exact hconstant
  · change bchRemove s a P.coord c ∈ gradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1)
    rw [← hremove]
    exact hnewgraded

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

theorem exists_uniform_formal_bracket_step :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L μ ι κ ν σ : Type*} [LieRing L] [LieAlgebra ℚ L]
    [Fintype μ] [Fintype ι] [Fintype κ] [Fintype ν] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis μ ℚ L) (w : μ → ℕ)
    (_hF : ∀ d, F.layer d = Submodule.span ℚ (b '' {i | d ≤ w i}))
    {E V : Submodule ℚ L}
    (_hgraded : BasisHomogeneousBrackets b w) (_hs : 2 ≤ s)
    (U : LieSubalgebra ℝ (ℝ ⊗[ℚ] L))
    (_hUV : ∀ u ∈ U, ∀ v ∈ V.baseChange ℝ, ⁅u, v⁆ ∈ V.baseChange ℝ)
    (_hV : BasisGradedSubmodule (b.baseChange ℝ) w (V.baseChange ℝ))
    (e : Basis ν ℚ E) (f : Basis ι ℚ (L ⧸ V)) (k : κ → L)
    (_hk : ∀ z, basisGradeProjection (b.baseChange ℝ) w 1 ((1 : ℝ) ⊗ₜ[ℚ] k z) = (1 : ℝ) ⊗ₜ[ℚ] k z)
    {j H J Q l : ℕ} (_hj : 2 ≤ j)
    (_hE : ∀ x ∈ E.baseChange ℝ, basisGradeProjection (b.baseChange ℝ) w (j - 1) x = x)
    (_hEU : ∀ x ∈ E.baseChange ℝ, x ∈ U)
    (_hH : 1 ≤ H) (_hl : 0 < l)
    (_hA : ∀ i n, RationalHeightLE (bracketSystemMatrix e f k i n) H)
    (_he : ∀ i n, RationalHeightLE (b.repr (e n : L) i) J)
    (_hf : ∀ i n, RationalHeightLE (f.repr (V.mkQ (b n)) i) Q)
    {p M : ℝ} (_hp : 0 ≤ p) (_hM : 0 ≤ M)
    (_hambient : (Fintype.card μ : ℝ) ≤ p) (_hquotient : (Fintype.card ι : ℝ) ≤ p)
    (_hkernel : (Fintype.card κ : ℝ) ≤ p) (_hsource : (Fintype.card ν : ℝ) ≤ p)
    (_hHp : (H : ℝ) ≤ Real.exp p) (_hJp : (J : ℝ) ≤ Real.exp p) (_hQp : (Q : ℝ) ≤ Real.exp p)
    (_hlp : (l : ℝ) ≤ Real.exp p) (_hMp : M ≤ Real.exp p)
    (T : σ → ℝ) (_hT : ∀ i, Real.exp ((p + C) ^ C) ≤ T i)
    (P : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot)
    (_hPU : ∀ α, coefficients P.coord α ∈ U)
    (_hPgraded : P.coord ∈ gradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1))
    (_hPE : ∀ α, basisGradeProjection (b.baseChange ℝ) w (j - 1) (coefficients P.coord α) ∈ E.baseChange ℝ)
    (S R : κ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (_hSR : PolynomialLiftSystemMod ((V.baseChange ℝ).restrictScalars ℚ) P S R)
    (_hSgraded : ∀ z, S z ∈ shiftedGradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) 1)
    (_hRgraded : ∀ z, R z ∈ shiftedGradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) 1)
    (_hS : ∀ z α, coefficients (S z - monomial 0 ((1 : ℝ) ⊗ₜ[ℚ] k z)) α ∈
      V.baseChange ℝ ⊔ (F.realLayer j).toSubmodule)
    (_hR : ∀ z α, coefficients (R z - monomial 0 ((1 : ℝ) ⊗ₜ[ℚ] k z)) α ∈
      V.baseChange ℝ ⊔ (F.realLayer j).toSubmodule)
    (_hlower : ∀ d < j - 1, ∀ z α,
      ⁅basisGradeProjection (b.baseChange ℝ) w d (coefficients P.coord α), (1 : ℝ) ⊗ₜ[ℚ] k z⁆ ∈ V.baseChange ℝ)
    (_hsmall : ∀ z α, ‖(b.baseChange ℝ).equivFun (coefficients (S z) α)‖ ≤ M / monomialScale T α)
    (_hrational : ∀ z α, (b.baseChange ℝ).equivFun (coefficients (R z) α) ∈ realDenominatorGrid l),
    ∃ (n : ℕ) (A B : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot),
      0 < n ∧ (n : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
      (∀ α, coefficients A.coord α ∈ E.baseChange ℝ ∧ coefficients B.coord α ∈ E.baseChange ℝ) ∧
      (∀ α, Finsupp.weight (fun _ : σ => (1 : ℕ)) α ≠ j - 1 → coefficients A.coord α = 0) ∧
      (∀ α, Finsupp.weight (fun _ : σ => (1 : ℕ)) α ≠ j - 1 → coefficients B.coord α = 0) ∧
      (∀ α, ‖(b.baseChange ℝ).equivFun (coefficients A.coord α)‖ ≤
        Real.exp ((p + C) ^ C) / monomialScale T α) ∧
      (∀ α, (b.baseChange ℝ).equivFun (coefficients B.coord α) ∈ realDenominatorGrid n) ∧
      let P' := A⁻¹ * P * B⁻¹
      let S' := fun z => dualAdjoint A⁻¹ (S z)
      let R' := fun z => dualAdjoint B (R z)
      A * P' * B = P ∧ coefficients P'.coord 0 = coefficients P.coord 0 ∧
        P'.coord ∈ gradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) ∧
        (∀ α, coefficients P'.coord α ∈ U) ∧
        (∀ d < j - 1,
          VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w d).restrictScalars ℚ) P'.coord =
          VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w d).restrictScalars ℚ) P.coord) ∧
        (∀ d < j, ∀ z α,
          ⁅basisGradeProjection (b.baseChange ℝ) w d (coefficients P'.coord α), (1 : ℝ) ⊗ₜ[ℚ] k z⁆ ∈ V.baseChange ℝ) ∧
        PolynomialLiftSystemMod ((V.baseChange ℝ).restrictScalars ℚ) P' S' R' ∧
        ∀ z α,
          coefficients (S' z - monomial 0 ((1 : ℝ) ⊗ₜ[ℚ] k z)) α ∈ V.baseChange ℝ ⊔ (F.realLayer (j + 1)).toSubmodule ∧
          coefficients (R' z - monomial 0 ((1 : ℝ) ⊗ₜ[ℚ] k z)) α ∈ V.baseChange ℝ ⊔ (F.realLayer (j + 1)).toSubmodule ∧
          ⁅coefficients P'.coord α, (1 : ℝ) ⊗ₜ[ℚ] k z⁆ ∈ V.baseChange ℝ ⊔ (F.realLayer (j + 1)).toSubmodule := by
  obtain ⟨C, hC, hCbound⟩ := exists_bracket_uniform_budget
  refine ⟨C, hC, ?_⟩
  intro L μ ι κ ν σ _ _ _ _ _ _ s F b w hF E V hgraded hs U hUV hV e f k hk j H J Q l
    hj hE hEU hH hl hA he hf p M hp hM hambient hquotient hkernel hsource
    hHp hJp hQp hlp hMp T hT P hPU hPgraded hPE S R hSR hSgraded hRgraded hS hR hlower hsmall hrational
  let q := bracketConstructionBudget p
  let r := bracketCorrectionBudget p
  have hq : 0 ≤ q := bracketConstructionBudget_nonneg hp
  have hr : 0 ≤ r := bracketCorrectionBudget_nonneg hp
  obtain ⟨hpq, hrowsq, hdenq, hnormq⟩ := bracket_construction_budget_bounds hp
  have hrows : (Fintype.card (κ × ι) : ℝ) ≤ q := by
    apply le_trans _ hrowsq
    rw [Fintype.card_prod, Nat.cast_mul, pow_two]
    exact mul_le_mul (hkernel.trans (by linarith)) (hquotient.trans (by linarith))
      (Nat.cast_nonneg _) (by linarith)
  have hpplus : Real.exp p ≤ Real.exp ((p + 2) ^ 1) := by
    apply Real.exp_le_exp.mpr
    simp only [pow_one]
    linarith
  have hD := matrixDenominator_le_exp_power (quotientCoordinateMatrix b f) hp 1 hquotient hambient (fun i z =>
    (show (((quotientCoordinateMatrix b f i z).den) : ℝ) ≤ Q from Nat.cast_le.mpr (hf i z).2).trans
      (hQp.trans hpplus))
  have hEden := matrixDenominator_le_exp_power (bracketLiftMatrix b e) hp 1 hambient hsource (fun i z =>
    (show (((bracketLiftMatrix b e i z).den) : ℝ) ≤ J from Nat.cast_le.mpr (he i z).2).trans
      (hJp.trans hpplus))
  have hden : ((matrixDenominator (quotientCoordinateMatrix b f) * l : ℕ) : ℝ) ≤ Real.exp q := by
    rw [Nat.cast_mul]
    calc
      _ ≤ Real.exp ((p + 2) ^ 3) * Real.exp p :=
        mul_le_mul hD hlp (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp ((p + 2) ^ 3 + p) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr hdenq
  have hnorm : (((Fintype.card μ : ℝ) + 1) * (Q + 1)) * M ≤ Real.exp q := by
    calc
      _ ≤ Real.exp (2 * p + 1) * Real.exp p :=
        mul_le_mul (current_layer_coordinate_factor_bound hp (Fintype.card μ) Q hambient hQp)
          hMp hM (Real.exp_nonneg _)
      _ = Real.exp (3 * p + 1) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr hnormq
  have htotal : separationBudget q + r ≤ (p + C) ^ C := hCbound p hp
  have hcut : separationBudget q ≤ (p + C) ^ C := by linarith
  have hout : r ≤ (p + C) ^ C := by linarith [separationBudget_nonneg hq]
  have hTq : ∀ i, Real.exp (separationBudget q) ≤ T i :=
    fun i => (Real.exp_le_exp.mpr hcut).trans (hT i)
  let Uq : LieSubalgebra ℚ (ℝ ⊗[ℚ] L) :=
    { U.toSubmodule.restrictScalars ℚ with lie_mem' := fun hx hy => U.lie_mem hx hy }
  obtain ⟨m, A, B, hm, hmbound, hAB, hAhom, hBhom, hAnorm, hBgrid,
    hprod, hconstant, hnewgraded, hnewU, hbelow, hbrackets, hlifts, hremainders⟩ :=
    F.exists_controlled_formal_bracket_step b w hF hgraded hs Uq hUV hV e f k hk hj hE hEU
      hH hl hA he hf hq hM hrows (hsource.trans hpq) (hHp.trans (Real.exp_le_exp.mpr hpq))
      hden hnorm T hTq P hPU hPgraded hPE S R hSR hSgraded hRgraded hS hR hlower hsmall hrational
  have houtputs := bracket_correction_budget_bounds hp (Fintype.card ν) J
    (matrixDenominator (bracketLiftMatrix b e)) hsource hJp hEden
  let n := matrixDenominator (bracketLiftMatrix b e) * m
  have hnbound : (n : ℝ) ≤ Real.exp ((p + C) ^ C) := by
    calc
      _ = (matrixDenominator (bracketLiftMatrix b e) : ℝ) * (m : ℝ) := Nat.cast_mul _ _
      _ ≤ (matrixDenominator (bracketLiftMatrix b e) : ℝ) * Real.exp ((q + 2) ^ 36) :=
        mul_le_mul_of_nonneg_left hmbound (Nat.cast_nonneg _)
      _ ≤ Real.exp r := houtputs.2
      _ ≤ _ := Real.exp_le_exp.mpr hout
  refine ⟨n, A, B, Nat.mul_pos (matrixDenominator_pos _) hm, hnbound,
    hAB, hAhom, hBhom, ?_, hBgrid, hprod, hconstant, hnewgraded, hnewU,
    hbelow, hbrackets, hlifts, hremainders⟩
  intro α
  have hTpos : ∀ i, 0 < T i := fun i => (Real.exp_pos _).trans_le (hT i)
  exact (hAnorm α).trans (div_le_div_of_nonneg_right
    (houtputs.1.trans (Real.exp_le_exp.mpr hout)) (monomialScale_pos T hTpos α).le)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

theorem exists_uniform_controlled_bracket_stage (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L μ ι κ ν σ : Type*} [LieRing L] [LieAlgebra ℚ L]
    [Fintype μ] [Fintype ι] [Fintype κ] [Fintype ν] [Fintype σ]
    (F : NilpotentLieFiltration L s) (b : Basis μ ℚ L) (w : μ → ℕ)
    (_hF : ∀ d, F.layer d = Submodule.span ℚ (b '' {i | d ≤ w i}))
    {E V : Submodule ℚ L}
    (_hgraded : BasisHomogeneousBrackets b w) (_hs : 2 ≤ s)
    (U : LieSubalgebra ℝ (ℝ ⊗[ℚ] L))
    (_hUV : ∀ u ∈ U, ∀ v ∈ V.baseChange ℝ, ⁅u, v⁆ ∈ V.baseChange ℝ)
    (_hV : BasisGradedSubmodule (b.baseChange ℝ) w (V.baseChange ℝ))
    (e : Basis ν ℚ E) (f : Basis ι ℚ (L ⧸ V)) (k : κ → L)
    (_hk : ∀ z, basisGradeProjection (b.baseChange ℝ) w 1 ((1 : ℝ) ⊗ₜ[ℚ] k z) = (1 : ℝ) ⊗ₜ[ℚ] k z)
    {j H J Q l : ℕ} (_hj : 2 ≤ j)
    (_hE : ∀ x ∈ E.baseChange ℝ, basisGradeProjection (b.baseChange ℝ) w (j - 1) x = x)
    (_hEU : ∀ x ∈ E.baseChange ℝ, x ∈ U)
    (_hH : 1 ≤ H) (_hl : 0 < l)
    (_hA : ∀ i n, RationalHeightLE (bracketSystemMatrix e f k i n) H)
    (_he : ∀ i n, RationalHeightLE (b.repr (e n : L) i) J)
    (_hf : ∀ i n, RationalHeightLE (f.repr (V.mkQ (b n)) i) Q)
    (_hstructure : ∀ i j k, RationalHeightLE (b.repr ⁅b i, b j⁆ k) H)
    {p : ℝ} (_hp : 0 ≤ p)
    (_hambient : (Fintype.card μ : ℝ) ≤ p) (_hquotient : (Fintype.card ι : ℝ) ≤ p)
    (_hkernel : (Fintype.card κ : ℝ) ≤ p) (_hsource : (Fintype.card ν : ℝ) ≤ p)
    (_hvariables : (Fintype.card σ : ℝ) ≤ p)
    (_hHp : (H : ℝ) ≤ Real.exp p) (_hJp : (J : ℝ) ≤ Real.exp p) (_hQp : (Q : ℝ) ≤ Real.exp p)
    (_hlp : (l : ℝ) ≤ Real.exp p)
    (T : σ → ℝ) (_hT : ∀ i, Real.exp ((p + C) ^ C) ≤ T i)
    (P : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot)
    (_hPU : ∀ α, coefficients P.coord α ∈ U)
    (_hPgraded : P.coord ∈ gradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1))
    (_hPE : ∀ α, basisGradeProjection (b.baseChange ℝ) w (j - 1) (coefficients P.coord α) ∈ E.baseChange ℝ)
    (S R : κ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (_hSR : PolynomialLiftSystemMod ((V.baseChange ℝ).restrictScalars ℚ) P S R)
    (_hSgraded : ∀ z, S z ∈ shiftedGradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) 1)
    (_hRgraded : ∀ z, R z ∈ shiftedGradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) 1)
    (_hS : ∀ z α, coefficients (S z - monomial 0 ((1 : ℝ) ⊗ₜ[ℚ] k z)) α ∈
      V.baseChange ℝ ⊔ (F.realLayer j).toSubmodule)
    (_hR : ∀ z α, coefficients (R z - monomial 0 ((1 : ℝ) ⊗ₜ[ℚ] k z)) α ∈
      V.baseChange ℝ ⊔ (F.realLayer j).toSubmodule)
    (_hlower : ∀ d < j - 1, ∀ z α,
      ⁅basisGradeProjection (b.baseChange ℝ) w d (coefficients P.coord α), (1 : ℝ) ⊗ₜ[ℚ] k z⁆ ∈ V.baseChange ℝ)
    (_hsmall : ∀ z, CoefficientBound (b.baseChange ℝ) T (Real.exp p) (S z))
    (_hrational : ∀ z, CoefficientGrid (b.baseChange ℝ) l (R z))
    (small rational extra : σ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (_hsystem : PolynomialDerivativeSystemMod ((V.baseChange ℝ).restrictScalars ℚ) P small rational extra)
    (_hsmallShift : ∀ i, small i ∈ shiftedGradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) 1)
    (_hrationalShift : ∀ i, rational i ∈ shiftedGradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) 1)
    (_hsmallBound : ∀ i, CoefficientBound (b.baseChange ℝ) T (Real.exp p / T i) (small i))
    (_hrationalGrid : ∀ i, CoefficientGrid (b.baseChange ℝ) l (rational i)),
    ∃ (n : ℕ) (A B : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot),
      0 < n ∧ (n : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
      (∀ α, coefficients A.coord α ∈ E.baseChange ℝ ∧ coefficients B.coord α ∈ E.baseChange ℝ) ∧
      (∀ α, Finsupp.weight (fun _ : σ => (1 : ℕ)) α ≠ j - 1 → coefficients A.coord α = 0) ∧
      (∀ α, Finsupp.weight (fun _ : σ => (1 : ℕ)) α ≠ j - 1 → coefficients B.coord α = 0) ∧
      (∀ α, ‖(b.baseChange ℝ).equivFun (coefficients A.coord α)‖ ≤
        Real.exp ((p + C) ^ C) / monomialScale T α) ∧
      (∀ α, (b.baseChange ℝ).equivFun (coefficients B.coord α) ∈ realDenominatorGrid n) ∧
      let P' := A⁻¹ * P * B⁻¹
      let S' := fun z => dualAdjoint A⁻¹ (S z)
      let R' := fun z => dualAdjoint B (R z)
      let small' := fun i => dualAdjoint A⁻¹ (small i - formalLogDerivative i A)
      let rational' := fun i => dualAdjoint B (rational i) - formalLogDerivative i B
      let extra' := fun i => dualAdjoint A⁻¹ (extra i)
      A * P' * B = P ∧ coefficients P'.coord 0 = coefficients P.coord 0 ∧
        P'.coord ∈ gradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) ∧
        (∀ α, coefficients P'.coord α ∈ U) ∧
        (∀ d < j - 1,
          VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w d).restrictScalars ℚ) P'.coord =
          VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w d).restrictScalars ℚ) P.coord) ∧
        (∀ d < j, ∀ z α,
          ⁅basisGradeProjection (b.baseChange ℝ) w d (coefficients P'.coord α), (1 : ℝ) ⊗ₜ[ℚ] k z⁆ ∈ V.baseChange ℝ) ∧
        PolynomialLiftSystemMod ((V.baseChange ℝ).restrictScalars ℚ) P' S' R' ∧
        (∀ z α,
          coefficients (S' z - monomial 0 ((1 : ℝ) ⊗ₜ[ℚ] k z)) α ∈ V.baseChange ℝ ⊔ (F.realLayer (j + 1)).toSubmodule ∧
          coefficients (R' z - monomial 0 ((1 : ℝ) ⊗ₜ[ℚ] k z)) α ∈ V.baseChange ℝ ⊔ (F.realLayer (j + 1)).toSubmodule ∧
          ⁅coefficients P'.coord α, (1 : ℝ) ⊗ₜ[ℚ] k z⁆ ∈ V.baseChange ℝ ⊔ (F.realLayer (j + 1)).toSubmodule) ∧
        PolynomialDerivativeSystemMod ((V.baseChange ℝ).restrictScalars ℚ) P' small' rational' extra' ∧
        (∀ z, CoefficientBound (b.baseChange ℝ) T (Real.exp ((p + C) ^ C)) (S' z) ∧
          CoefficientGrid (b.baseChange ℝ) n (R' z) ∧
          S' z ∈ shiftedGradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) 1 ∧
          R' z ∈ shiftedGradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) 1) ∧
        ∀ i, CoefficientBound (b.baseChange ℝ) T (Real.exp ((p + C) ^ C) / T i) (small' i) ∧
          CoefficientGrid (b.baseChange ℝ) n (rational' i) ∧
          small' i ∈ shiftedGradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) 1 ∧
          rational' i ∈ shiftedGradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) 1 := by
  obtain ⟨D, _, hstage⟩ := exists_uniform_formal_bracket_step
  obtain ⟨E, _, hremove⟩ := exists_formal_derivative_removal_control s 1
  let Q : Polynomial ℕ := Polynomial.X + (Polynomial.X + Polynomial.C D) ^ D
  let B : Polynomial ℕ := (Polynomial.X + Polynomial.C D) ^ D + (Q + Polynomial.C E) ^ E + 1
  obtain ⟨C, hC, hCbound⟩ := exists_natPolynomial_eval_budget B
  refine ⟨C, hC, ?_⟩
  intro L μ ι κ ν σ _ _ _ _ _ _ _ F b w hF Esource V hgraded hs U hUV hV e f k hk
    j H J Qheight l hj hE hEU hH hl hA he hf hstructure p hp
    hambient hquotient hkernel hsource hvariables hHp hJp hQp hlp T hT P hPU hPgraded hPE
    S R hSR hSgraded hRgraded hS hR hlower hsmall hrational
    small rational extra hsystem hsmallShift hrationalShift hsmallBound hrationalGrid
  let d := (p + D) ^ D
  let q := p + d
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := by dsimp [q]; linarith
  have hqE : 0 ≤ (q + E) ^ E := by positivity
  have htotal : d + (q + E) ^ E + 1 ≤ (p + C) ^ C := by
    simpa [B, Q, q, d, Polynomial.eval₂_pow] using hCbound p hp
  have hdCap : d ≤ (p + C) ^ C := by linarith
  have hremCap : (q + E) ^ E ≤ (p + C) ^ C := by linarith
  have hTpos : ∀ i, 0 < T i := fun i => (Real.exp_pos _).trans_le (hT i)
  have hTD : ∀ i, Real.exp ((p + D) ^ D) ≤ T i :=
    fun i => (Real.exp_le_exp.mpr hdCap).trans (hT i)
  obtain ⟨n₀, A, Bcorr, hn₀, hn₀bound, hAB, hAhom, hBhom, hAnorm, hBgrid,
    hprod, hconstant, hnewgraded, hnewU, hbelow, hbrackets, hlifts, hremainders⟩ :=
    hstage F b w hF hgraded hs U hUV hV e f k hk hj hE hEU hH hl hA he hf hp
      (Real.exp_nonneg p) hambient hquotient hkernel hsource hHp hJp hQp hlp le_rfl
      T hTD P hPU hPgraded hPE S R hSR hSgraded hRgraded hS hR hlower
      (fun z => (coefficientBound_iff_norm (b.baseChange ℝ) T hTpos (Real.exp_nonneg p) (S z)).mp (hsmall z))
      hrational
  let Lden := l * n₀
  have hLden : 0 < Lden := Nat.mul_pos hl hn₀
  have hLbound : (Lden : ℝ) ≤ Real.exp q := by
    calc
      _ = (l : ℝ) * (n₀ : ℝ) := Nat.cast_mul _ _
      _ ≤ Real.exp p * Real.exp d := mul_le_mul hlp hn₀bound (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp q := (Real.exp_add _ _).symm
  obtain ⟨m, hm, hmbound, hLm, hcontrol⟩ := hremove F b w hF hgraded H q hH hq
    (hambient.trans hpq) (hvariables.trans hpq) (hHp.trans (Real.exp_le_exp.mpr hpq))
    hstructure Lden hLden hLbound
  have hlL : l ∣ Lden := dvd_mul_right l n₀
  have hnL : n₀ ∣ Lden := dvd_mul_left n₀ l
  have hAg := homogeneous_mem_gradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1)
    (j - 1) A.coord hAhom (fun α => hE _ (hAB α).1)
  have hBg := homogeneous_mem_gradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1)
    (j - 1) Bcorr.coord hBhom (fun α => hE _ (hAB α).2)
  have hAraw : CoefficientBound (b.baseChange ℝ) T (Real.exp d) A.coord :=
    (coefficientBound_iff_norm _ T hTpos (Real.exp_nonneg _) A.coord).mpr hAnorm
  have hAinput : CoefficientBound (b.baseChange ℝ) T (Real.exp ((q + 2) ^ 1)) A.coord := by
    apply CoefficientBound.mono _ T hTpos hAraw
    apply Real.exp_le_exp.mpr
    simp only [pow_one]
    dsimp [q]
    linarith
  have hBinput : CoefficientGrid (b.baseChange ℝ) Lden Bcorr.coord :=
    fun α => realDenominatorGrid_subset_of_dvd hn₀ hnL (hBgrid α)
  have hinputCap : Real.exp p ≤ Real.exp ((q + 2) ^ 1) := by
    apply Real.exp_le_exp.mpr
    simp only [pow_one]
    linarith
  obtain ⟨hboundLifts, hboundDerivative, hshiftLifts, hshiftDerivative⟩ :=
    hcontrol T hTpos A Bcorr hAg hBg hAinput hBinput S R small rational
      hSgraded hRgraded hsmallShift hrationalShift
      (fun z => CoefficientBound.mono _ T hTpos (hsmall z) hinputCap)
      (fun z α => realDenominatorGrid_subset_of_dvd hl hlL (hrational z α))
      (fun i => CoefficientBound.mono _ T hTpos (hsmallBound i)
        (div_le_div_of_nonneg_right hinputCap (hTpos i).le))
      (fun i α => realDenominatorGrid_subset_of_dvd hl hlL (hrationalGrid i α))
  let Uq : LieSubalgebra ℚ (ℝ ⊗[ℚ] L) :=
    { U.toSubmodule.restrictScalars ℚ with lie_mem' := fun hx hy => U.lie_mem hx hy }
  have hsystem' := PolynomialDerivativeSystemMod.remove Uq ((V.baseChange ℝ).restrictScalars ℚ)
    hUV P A Bcorr (fun α => hEU _ (hAB α).1) small rational extra hsystem
  have hfinalCap : Real.exp ((q + E) ^ E) ≤ Real.exp ((p + C) ^ C) := Real.exp_le_exp.mpr hremCap
  refine ⟨m, A, Bcorr, hm, hmbound.trans hfinalCap, hAB, hAhom, hBhom, ?_, ?_,
    hprod, hconstant, hnewgraded, hnewU, hbelow, hbrackets, hlifts, hremainders,
    hsystem', ?_, ?_⟩
  · intro α
    exact (hAnorm α).trans (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hdCap)
      (monomialScale_pos T hTpos α).le)
  · intro α
    exact realDenominatorGrid_subset_of_dvd hn₀ (dvd_trans hnL hLm) (hBgrid α)
  · intro z
    exact ⟨CoefficientBound.mono _ T hTpos (hboundLifts z).1 hfinalCap,
      (hboundLifts z).2, (hshiftLifts z).1, (hshiftLifts z).2⟩
  · intro i
    exact ⟨CoefficientBound.mono _ T hTpos (hboundDerivative i).1
      (div_le_div_of_nonneg_right hfinalCap (hTpos i).le),
      (hboundDerivative i).2, (hshiftDerivative i).1, (hshiftDerivative i).2⟩

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RationalFormalStageGeometry
noncomputable section
namespace OAI

section

namespace Erdos3

def formalBracketMatrixHeight (n H : ℕ) : ℕ :=
  (n + 1) * (((n ^ 2 + 1) * (H * H * H) ^ (n ^ 2)) * H) ^ n

def formalCurrentMatrixHeight (n H : ℕ) : ℕ := (n + 1) * (H * H) ^ n

def formalGeometryHeight (n r H : ℕ) : ℕ :=
  let M := max H (homogeneousIntersectionBasisHeight n r H)
  max M (max (formalCurrentMatrixHeight n M) (formalBracketMatrixHeight n M))

namespace NilpotentLieFiltration

open Module
open scoped TensorProduct

theorem exists_rational_formal_stage_geometry
    {L μ υ χ ι κ : Type*} [LieRing L] [LieAlgebra ℚ L]
    [Fintype μ] [Fintype υ] [Fintype χ] [Fintype ι] [Fintype κ]
    (b : Basis μ ℚ L) (w : μ → ℕ) (U : LieSubalgebra ℚ L) (V K : Submodule ℚ L)
    (hU : BasisGradedSubmodule b w U.toSubmodule)
    (fU : Basis υ ℚ (L ⧸ U.toSubmodule)) (fK : Basis χ ℚ (L ⧸ K))
    (f : Basis ι ℚ (L ⧸ V)) (eK : Basis κ ℚ K) {H r : ℕ} (hH : 1 ≤ H)
    (hrU : 2 * Fintype.card υ + Fintype.card μ ≤ r)
    (hrK : Fintype.card υ + Fintype.card χ + Fintype.card μ ≤ r)
    (hrV : Fintype.card υ + Fintype.card ι + Fintype.card μ ≤ r)
    (hQU : ∀ i z, RationalHeightLE (fU.repr (U.toSubmodule.mkQ (b z)) i) H)
    (hQK : ∀ i z, RationalHeightLE (fK.repr (K.mkQ (b z)) i) H)
    (hQV : ∀ i z, RationalHeightLE (f.repr (V.mkQ (b z)) i) H)
    (hK : ∀ i z, RationalHeightLE (b.repr (eK z : L) i) H)
    (hstructure : ∀ i z k, RationalHeightLE (b.repr ⁅b i, b z⁆ k) H)
    (j : ℕ) (hj : 2 ≤ j) :
    ∃ G : FormalStageGeometry b w (realificationLieSubalgebra U) V K eK f j
      (formalGeometryHeight (Fintype.card μ) r H),
      G.bracketRank ≤ Fintype.card μ ∧ G.currentRank ≤ Fintype.card μ := by
  classical
  let J := homogeneousIntersectionBasisHeight (Fintype.card μ) r H
  let M := max H J
  let B := if j = 2 then K else V
  let Ebr := homogeneousIntersection b w (j - 1) U.toSubmodule B
  let Ecur := homogeneousIntersection b w j U.toSubmodule U.toSubmodule
  have hMout : M ≤ formalGeometryHeight (Fintype.card μ) r H := Nat.le_max_left _ _
  have hHout : H ≤ formalGeometryHeight (Fintype.card μ) r H := (Nat.le_max_left H J).trans hMout
  have hJout : J ≤ formalGeometryHeight (Fintype.card μ) r H := (Nat.le_max_right H J).trans hMout
  obtain ⟨eBr, heBr⟩ : ∃ e : Basis (Fin (Module.finrank ℚ Ebr)) ℚ Ebr,
      ∀ i z, RationalHeightLE (b.repr (e z : L) i) J := by
    by_cases hj2 : j = 2
    · obtain ⟨e, he⟩ := exists_homogeneousIntersection_basis b w (j - 1) U.toSubmodule K fU fK hH hrK hQU hQK
      have hE : Ebr = homogeneousIntersection b w (j - 1) U.toSubmodule K :=
        congrArg (homogeneousIntersection b w (j - 1) U.toSubmodule) (show B = K from ite_eq_left hj2)
      rw [hE]
      exact ⟨e, fun i z => he z i⟩
    · obtain ⟨e, he⟩ := exists_homogeneousIntersection_basis b w (j - 1) U.toSubmodule V fU f hH hrV hQU hQV
      have hE : Ebr = homogeneousIntersection b w (j - 1) U.toSubmodule V :=
        congrArg (homogeneousIntersection b w (j - 1) U.toSubmodule) (show B = V from ite_eq_right hj2)
      rw [hE]
      exact ⟨e, fun i z => he z i⟩
  obtain ⟨eCur, heCur⟩ := exists_homogeneousIntersection_basis b w j U.toSubmodule U.toSubmodule fU fU (r := r)
    hH (by omega) hQU hQU
  have hbrmem (x : ℝ ⊗[ℚ] L) : x ∈ Ebr.baseChange ℝ ↔
      x ∈ realificationLieSubalgebra U ∧ x ∈ B.baseChange ℝ ∧
      basisGradeProjection (b.baseChange ℝ) w (j - 1) x = x := by
    rw [homogeneousIntersection_baseChange]
    exact mem_homogeneousIntersection _ _ _ _ _ _
  have hcurmem (x : ℝ ⊗[ℚ] L) : x ∈ Ecur.baseChange ℝ ↔
      x ∈ realificationLieSubalgebra U ∧ x ∈ realificationLieSubalgebra U ∧
      basisGradeProjection (b.baseChange ℝ) w j x = x := by
    rw [homogeneousIntersection_baseChange]
    exact mem_homogeneousIntersection _ _ _ _ _ _
  let G : FormalStageGeometry b w (realificationLieSubalgebra U) V K eK f j
      (formalGeometryHeight (Fintype.card μ) r H) := {
    bracketSpace := Ebr
    currentSpace := Ecur
    bracketRank := Module.finrank ℚ Ebr
    currentRank := Module.finrank ℚ Ecur
    bracketBasis := eBr
    currentBasis := eCur
    bracket_grade := fun x hx => (hbrmem x).mp hx |>.2.2
    bracket_U := fun x hx => (hbrmem x).mp hx |>.1
    bracket_K := by
      intro h x hx
      simpa only [B, ite_eq_left h] using ((hbrmem x).mp hx).2.1
    bracket_V := by
      intro h x hx
      simpa only [B, ite_eq_right (show j ≠ 2 by omega)] using ((hbrmem x).mp hx).2.1
    bracket_complete := by
      intro x hx hgrade hKx hVx
      apply (hbrmem x).mpr
      refine ⟨hx, ?_, hgrade⟩
      by_cases h : j = 2
      · simpa only [B, ite_eq_left h] using hKx h
      · simpa only [B, ite_eq_right h] using hVx (by omega)
    current_grade := fun x hx => (hcurmem x).mp hx |>.2.2
    current_U := fun x hx => (hcurmem x).mp hx |>.1
    current_projection := by
      intro x hx
      apply (hcurmem _).mpr
      have hp := hU.baseChange b w U.toSubmodule j x hx
      exact ⟨hp, hp, basisCoordinateProjection_idempotent (b.baseChange ℝ) {i | w i = j} x⟩
    bracket_matrix_height := by
      intro i z
      have h := bracketSystemMatrix_height b eBr f (fun k => (eK k : L))
        (fun i j k => (hstructure i j k).mono (Nat.le_max_left H J))
        (fun z i => (heBr i z).mono (Nat.le_max_right H J))
        (fun z i => (hK i z).mono (Nat.le_max_left H J))
        (fun i k => (hQV k i).mono (Nat.le_max_left H J)) i z
      exact h.mono ((Nat.le_max_right (formalCurrentMatrixHeight (Fintype.card μ) M)
        (formalBracketMatrixHeight (Fintype.card μ) M)).trans (Nat.le_max_right _ _))
    current_matrix_height := by
      intro i z
      have h := subspaceQuotientMatrix_height b eCur f
        (fun i k => (hQV k i).mono (Nat.le_max_left H J))
        (fun z i => (heCur z i).mono (Nat.le_max_right H J)) i z
      exact h.mono ((Nat.le_max_left (formalCurrentMatrixHeight (Fintype.card μ) M)
        (formalBracketMatrixHeight (Fintype.card μ) M)).trans (Nat.le_max_right _ _))
    bracket_basis_height := fun i z => (heBr i z).mono hJout
    current_basis_height := fun i z => (heCur z i).mono hJout }
  exact ⟨G, homogeneousIntersection_finrank_le b w (j - 1) U.toSubmodule B,
    homogeneousIntersection_finrank_le b w j U.toSubmodule U.toSubmodule⟩

end NilpotentLieFiltration
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeMeanRowCorrelation
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators TensorProduct

theorem exists_large_nonnegative_weighted_term {I : Type*} [Fintype I]
    (w z : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, 0 ≤ z i)
    {ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 < M)
    (hcost : ∑ i, w i ≤ M) (hmass : ρ ≤ ∑ i, w i * z i) :
    ∃ i, ρ / M ≤ z i := by
  classical
  have hI : (Finset.univ : Finset I).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hmass
    linarith
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ z hI
  refine ⟨i, (div_le_iff₀ hM).mpr ?_⟩
  calc
    ρ ≤ ∑ j, w j * z j := hmass
    _ ≤ ∑ j, w j * z i := Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ j)) (hw j))
    _ = (∑ j, w j) * z i := (Finset.sum_mul _ _ _).symm
    _ ≤ M * z i := mul_le_mul_of_nonneg_right hcost (hz i)
    _ = z i * M := mul_comm _ _

theorem mean_row_weighted_sum_norm_le {H X I : Type*} [Fintype H] [Fintype X] [Fintype I]
    (c : I → ℂ) (F : I → H → X → ℂ) :
    (𝔼 h, ‖𝔼 x, ∑ i, c i * F i h x‖) ≤ ∑ i, ‖c i‖ * (𝔼 h, ‖𝔼 x, F i h x‖) := by
  have hp (h : H) : ‖𝔼 x, ∑ i, c i * F i h x‖ ≤ ∑ i, ‖c i‖ * ‖𝔼 x, F i h x‖ := by
    simp_rw [Finset.expect_sum_comm, ← Finset.mul_expect]
    exact (norm_sum_le _ _).trans_eq (by simp only [norm_mul])
  have hm := Finset.expect_le_expect (s := Finset.univ) (fun h _ => hp h)
  simpa only [Finset.expect_sum_comm, ← Finset.mul_expect] using hm

theorem exists_mean_row_weighted_term {H X I : Type*} [Fintype H] [Fintype X] [Fintype I]
    (c : I → ℂ) (F : I → H → X → ℂ) {ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 < M)
    (hcost : ∑ i, ‖c i‖ ≤ M) (hmass : ρ ≤ 𝔼 h, ‖𝔼 x, ∑ i, c i * F i h x‖) :
    ∃ i, ρ / M ≤ 𝔼 h, ‖𝔼 x, F i h x‖ :=
  exists_large_nonnegative_weighted_term (fun i => ‖c i‖) (fun i => 𝔼 h, ‖𝔼 x, F i h x‖)
    (fun _ => norm_nonneg _) (fun _ => Finset.expect_nonneg (fun _ _ => norm_nonneg _))
    hρ hM hcost (hmass.trans (mean_row_weighted_sum_norm_le c F))

namespace NativeIntegerExpansion

attribute [local instance] NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem select_mean_row_correlation {σ H X : Type*} [Fintype H] [Fintype X]
    {w : σ → ℕ} {s : ℕ} {p : ℝ} {g : (σ → ℤ) → ℂ}
    (E : NativeIntegerExpansion w s p g) (sample : H → X → σ → ℤ) (f : H → X → ℂ)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hmass : ρ ≤ 𝔼 h, ‖𝔼 x, f h x * star (g (sample h x))‖) :
    ∃ i : Fin E.count, ρ / Real.exp p ≤
      𝔼 h, ‖𝔼 x, f h x * star ((E.test i).eval (sample h x))‖ := by
  let F (i : Fin E.count) (h : H) (x : X) := f h x * star ((E.test i).eval (sample h x))
  have heq (h : H) (x : X) : f h x * star (g (sample h x)) =
      ∑ i, star (E.coefficient i) * F i h x := by
    rw [E.eval, star_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [F, star_mul]
    ring
  simp only [heq] at hmass
  exact exists_mean_row_weighted_term (fun i => star (E.coefficient i)) F hρ (Real.exp_pos _)
    (by simpa only [norm_star] using E.cost) hmass

end NativeIntegerExpansion
end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem mean_row_correlation_scale {H X : Type*} [Fintype H] [Fintype X]
    (f g : H → X → ℂ) {a : ℝ} (ha : 0 ≤ a) :
    (𝔼 h, ‖𝔼 x, f h x * star ((a : ℂ) * g h x)‖) =
      a * (𝔼 h, ‖𝔼 x, f h x * star (g h x)‖) := by
  have heq (h : H) : (𝔼 x, f h x * star ((a : ℂ) * g h x)) =
      (a : ℂ) * (𝔼 x, f h x * star (g h x)) := by
    rw [Finset.mul_expect]
    apply Finset.expect_congr rfl
    intro x _
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  simp only [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha,
    ← Finset.mul_expect]

theorem exists_large_value_of_mean_row_correlation {H X : Type*}
    [Fintype H] [Nonempty H] [Fintype X] [Nonempty X]
    (f g : H → X → ℂ) (hf : ∀ h x, ‖f h x‖ ≤ 1) {ρ : ℝ}
    (hcorr : ρ ≤ 𝔼 h, ‖𝔼 x, f h x * star (g h x)‖) :
    ∃ h x, ρ ≤ ‖g h x‖ := by
  have hb : ρ ≤ 𝔼 h, 𝔼 x, ‖g h x‖ := by
    apply hcorr.trans
    apply Finset.expect_le_expect
    intro h _
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    apply Finset.expect_le_expect
    intro x _
    rw [norm_mul, norm_star]
    exact mul_le_of_le_one_left (norm_nonneg _) (hf h x)
  obtain ⟨h, _, hh⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty hb
  obtain ⟨x, _, hx⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty hh
  exact ⟨h, x, hx⟩

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

structure NativeMeanRowCorrelation {σ H X : Type*} [Fintype H] [Fintype X]
    (w : σ → ℕ) (degree : ℕ) (p : ℝ) (sample : H → X → σ → ℤ) (f : H → X → ℂ) where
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
  correlation : Real.exp (-p) ≤ 𝔼 h, ‖𝔼 x, f h x * star (test.eval (sample h x))‖

attribute [local instance] NativeMeanRowCorrelation.lie NativeMeanRowCorrelation.algebra
  NativeMeanRowCorrelation.topology NativeMeanRowCorrelation.topologicalAdd
  NativeMeanRowCorrelation.continuousSMul NativeMeanRowCorrelation.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

namespace NativeMeanRowCorrelation

variable {σ H X : Type*} [Fintype H] [Fintype X] {w : σ → ℕ} {s : ℕ} {p q : ℝ}
  {sample : H → X → σ → ℤ} {f : H → X → ℂ}

noncomputable def mono (V : NativeMeanRowCorrelation w s p sample f) (hpq : p ≤ q) :
    NativeMeanRowCorrelation w s q sample f :=
  { V with
    complexity := V.complexity.mono hpq
    correlation := (Real.exp_le_exp.mpr (neg_le_neg hpq)).trans V.correlation }

theorem exists_of_expansion {g : (σ → ℤ) → ℂ}
    (E : NativeIntegerExpansion w s p g) (hq : 0 ≤ q)
    (hcorr : Real.exp (-q) ≤ 𝔼 h, ‖𝔼 x, f h x * star (g (sample h x))‖) :
    Nonempty (NativeMeanRowCorrelation w s (q + p) sample f) := by
  obtain ⟨i, hi⟩ := E.select_mean_row_correlation sample f (Real.exp_pos _) hcorr
  refine ⟨{
    L := E.L i
    dim := E.dim i
    model := E.model i
    test := E.test i
    complexity := (E.complexity i).mono (le_add_of_nonneg_left hq)
    correlation := ?_ }⟩
  have heq : Real.exp (-q) / Real.exp p = Real.exp (-(q + p)) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rwa [heq] at hi

end NativeMeanRowCorrelation
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.StepDropBasisBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

theorem stepDropBracketHeight_le_exp (n H : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hn : (n : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p) :
    (stepDropBracketHeight n H : ℝ) ≤ Real.exp ((p + 2) ^ 5) := by
  have hh : (H : ℝ) * H ≤ Real.exp (2 * p) := by
    rw [show 2 * p = p + p by ring, Real.exp_add]
    exact mul_le_mul hH hH (Nat.cast_nonneg _) (Real.exp_nonneg _)
  have hpow := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg H) (Nat.cast_nonneg H)) hh (n ^ 2)
  rw [← Real.exp_nat_mul] at hpow
  have hinner : (((n ^ 2 + 1) * (H * H) ^ (n ^ 2)) * H : ℕ) ≤
      Real.exp ((n : ℝ) ^ 2 + n ^ 2 * (2 * p) + p) := by
    push_cast
    rw [Real.exp_add, Real.exp_add]
    apply mul_le_mul _ hH (Nat.cast_nonneg H) (by positivity)
    exact mul_le_mul (Real.add_one_le_exp ((n : ℝ) ^ 2))
      (by simpa only [Nat.cast_pow] using hpow) (by positivity) (Real.exp_nonneg _)
  have hout := pow_le_pow_left₀
    (Nat.cast_nonneg (((n ^ 2 + 1) * (H * H) ^ (n ^ 2)) * H)) hinner n
  rw [← Real.exp_nat_mul] at hout
  have htotal : (stepDropBracketHeight n H : ℝ) ≤
      Real.exp ((n : ℝ) + n * (n ^ 2 + n ^ 2 * (2 * p) + p)) := by
    unfold stepDropBracketHeight
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Real.exp_add]
    exact mul_le_mul (Real.add_one_le_exp n) hout (by positivity) (Real.exp_nonneg _)
  apply htotal.trans (Real.exp_le_exp.mpr ?_)
  calc
    (n : ℝ) + n * (n ^ 2 + n ^ 2 * (2 * p) + p) ≤
        p + p * (p ^ 2 + p ^ 2 * (2 * p) + p) := by gcongr
    _ ≤ (p + 2) ^ 5 := by
      have h : 0 ≤ p ^ 5 + 8 * p ^ 4 + 39 * p ^ 3 + 79 * p ^ 2 + 79 * p + 32 := by positivity
      nlinarith

theorem exists_stepDrop_basis_uniform_budget :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L μ υ χ κ ν : Type*} [LieRing L] [LieAlgebra ℚ L]
    [Fintype μ] [Fintype υ] [Fintype χ] [Fintype κ] [Fintype ν]
    (b : Basis μ ℚ L) (w : μ → ℕ) (U : LieSubalgebra ℚ L) (V K : Submodule ℚ L)
    (fU : Basis υ ℚ (L ⧸ U.toSubmodule)) (fK : Basis χ ℚ (L ⧸ K))
    (fV : Basis ν ℚ (L ⧸ V)) (eK : Basis κ ℚ K) {H : ℕ} (_hH : 1 ≤ H)
    (_hU : ∀ i j, RationalHeightLE (fU.repr (U.toSubmodule.mkQ (b j)) i) H)
    (_hK : ∀ i j, RationalHeightLE (fK.repr (K.mkQ (b j)) i) H)
    (_hV : ∀ i j, RationalHeightLE (fV.repr (V.mkQ (b j)) i) H)
    (_heK : ∀ i j, RationalHeightLE (b.repr (eK j : L) i) H)
    (_hstructure : ∀ i j z, RationalHeightLE (b.repr ⁅b i, b j⁆ z) H)
    {p : ℝ} (_hp : 0 ≤ p)
    (_hμ : (Fintype.card μ : ℝ) ≤ p) (_hυ : (Fintype.card υ : ℝ) ≤ p)
    (_hχ : (Fintype.card χ : ℝ) ≤ p) (_hκ : (Fintype.card κ : ℝ) ≤ p)
    (_hν : (Fintype.card ν : ℝ) ≤ p) (_hHp : (H : ℝ) ≤ Real.exp p),
    ∃ e : Basis (Fin (Module.finrank ℚ (stepDropSubmodule b w U V K)))
      ℚ (stepDropSubmodule b w U V K), ∀ i j,
      (((b.repr (e i : L) j).num.natAbs : ℝ) ≤ Real.exp ((p + C) ^ C)) ∧
      (((b.repr (e i : L) j).den : ℝ) ≤ Real.exp ((p + C) ^ C)) := by
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (((Polynomial.X + 2) ^ 5 + 2) ^ 9)
  refine ⟨C, hC, ?_⟩
  intro L μ υ χ κ ν _ _ _ _ _ _ _ b w U V K fU fK fV eK H hH hU hK hV heK hstructure
    p hp hμ hυ hχ hκ hν hHp
  let q := (p + 2) ^ 5
  let J := max H (stepDropBracketHeight (Fintype.card μ) H)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := by
    have hp2 : p ≤ p + 2 := by linarith
    apply hp2.trans
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ p + 2) (by decide : 1 ≤ 5)
  have hrows : (Fintype.card (StepDropRow υ χ κ ν) : ℝ) ≤ q := by
    simp only [StepDropRow, Fintype.card_sum, Fintype.card_prod, Nat.cast_add, Nat.cast_mul]
    have hprod : (Fintype.card κ : ℝ) * Fintype.card ν ≤ p * p :=
      mul_le_mul hκ hν (Nat.cast_nonneg _) hp
    have hpoly : p ^ 2 + 3 * p ≤ (p + 2) ^ 5 := by
      have h : 0 ≤ p ^ 5 + 10 * p ^ 4 + 40 * p ^ 3 + 79 * p ^ 2 + 77 * p + 32 := by positivity
      nlinarith
    dsimp [q]
    nlinarith
  have hJ : 1 ≤ J := hH.trans (Nat.le_max_left _ _)
  have hJq : (J : ℝ) ≤ Real.exp q := by
    rw [Nat.cast_max]
    exact max_le (hHp.trans (Real.exp_le_exp.mpr hpq))
      (stepDropBracketHeight_le_exp (Fintype.card μ) H hp hμ hHp)
  obtain ⟨e, he⟩ := exists_stepDrop_basis_exp_height b w U V K fU fK fV eK hJ
    (fun i j => (hU i j).mono (Nat.le_max_left _ _))
    (fun i j => (hK i j).mono (Nat.le_max_left _ _))
    (fun i j => (hV i j).mono (Nat.le_max_left _ _))
    (fun i j z => (stepDrop_bracket_height b V K fV eK hV heK hstructure i j z).mono (Nat.le_max_right _ _))
    hq (hμ.trans hpq) hrows hJq
  have hcap : (q + 2) ^ 9 ≤ (p + C) ^ C := by
    simpa [q, Polynomial.eval₂_pow] using hbudget p hp
  exact ⟨e, fun i j => ⟨(he i j).1.trans (Real.exp_le_exp.mpr hcap),
    (he i j).2.trans (Real.exp_le_exp.mpr hcap)⟩⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.FormalGeometryBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem formalGeometryHeight_ge_input (n r H : ℕ) : H ≤ formalGeometryHeight n r H :=
  (Nat.le_max_left H _).trans (Nat.le_max_left _ _)

theorem formalBracketMatrixHeight_le_exp (n H : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hn : (n : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p) :
    (formalBracketMatrixHeight n H : ℝ) ≤ Real.exp ((p + 2) ^ 5) := by
  have hh : (H : ℝ) * H * H ≤ Real.exp (3 * p) := by
    calc
      _ ≤ Real.exp p * Real.exp p * Real.exp p :=
        mul_le_mul (mul_le_mul hH hH (Nat.cast_nonneg _) (Real.exp_nonneg _)) hH
          (Nat.cast_nonneg _) (by positivity)
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hpow := pow_le_pow_left₀
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg H) (Nat.cast_nonneg H)) (Nat.cast_nonneg H)) hh (n ^ 2)
  rw [← Real.exp_nat_mul] at hpow
  have hinner : (((n ^ 2 + 1) * (H * H * H) ^ (n ^ 2)) * H : ℕ) ≤
      Real.exp ((n : ℝ) ^ 2 + n ^ 2 * (3 * p) + p) := by
    push_cast
    rw [Real.exp_add, Real.exp_add]
    apply mul_le_mul _ hH (Nat.cast_nonneg H) (by positivity)
    exact mul_le_mul (Real.add_one_le_exp ((n : ℝ) ^ 2))
      (by simpa only [Nat.cast_pow] using hpow) (by positivity) (Real.exp_nonneg _)
  have hout := pow_le_pow_left₀
    (Nat.cast_nonneg (((n ^ 2 + 1) * (H * H * H) ^ (n ^ 2)) * H)) hinner n
  rw [← Real.exp_nat_mul] at hout
  have htotal : (formalBracketMatrixHeight n H : ℝ) ≤
      Real.exp ((n : ℝ) + n * (n ^ 2 + n ^ 2 * (3 * p) + p)) := by
    unfold formalBracketMatrixHeight
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Real.exp_add]
    exact mul_le_mul (Real.add_one_le_exp n) hout (by positivity) (Real.exp_nonneg _)
  apply htotal.trans (Real.exp_le_exp.mpr ?_)
  calc
    (n : ℝ) + n * (n ^ 2 + n ^ 2 * (3 * p) + p) ≤
        p + p * (p ^ 2 + p ^ 2 * (3 * p) + p) := by gcongr
    _ ≤ (p + 2) ^ 5 := by
      have h : 0 ≤ p ^ 5 + 7 * p ^ 4 + 39 * p ^ 3 + 79 * p ^ 2 + 79 * p + 32 := by positivity
      nlinarith

theorem formalCurrentMatrixHeight_le_exp (n H : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hn : (n : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p) :
    (formalCurrentMatrixHeight n H : ℝ) ≤ Real.exp ((p + 2) ^ 3) := by
  have hh : (H : ℝ) * H ≤ Real.exp (2 * p) := by
    rw [show 2 * p = p + p by ring, Real.exp_add]
    exact mul_le_mul hH hH (Nat.cast_nonneg _) (Real.exp_nonneg _)
  have hpow := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg H) (Nat.cast_nonneg H)) hh n
  rw [← Real.exp_nat_mul] at hpow
  have htotal : (formalCurrentMatrixHeight n H : ℝ) ≤ Real.exp ((n : ℝ) + n * (2 * p)) := by
    unfold formalCurrentMatrixHeight
    push_cast
    rw [Real.exp_add]
    exact mul_le_mul (Real.add_one_le_exp n) hpow (by positivity) (Real.exp_nonneg _)
  apply htotal.trans (Real.exp_le_exp.mpr ?_)
  have hnp : (n : ℝ) * (2 * p) ≤ p * (2 * p) := mul_le_mul_of_nonneg_right hn (by positivity)
  have h : 0 ≤ p ^ 3 + 4 * p ^ 2 + 11 * p + 8 := by positivity
  nlinarith

theorem formalGeometryHeight_le_exp (n r H : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hn : (n : ℝ) ≤ p) (hr : (r : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p) :
    (formalGeometryHeight n r H : ℝ) ≤ Real.exp ((((p + 2) ^ 9) + 2) ^ 5) := by
  let q := (p + 2) ^ 9
  let M := max H (homogeneousIntersectionBasisHeight n r H)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := le_power_budget hp (by decide : 1 ≤ 9)
  have hMq : (M : ℝ) ≤ Real.exp q := by
    rw [Nat.cast_max]
    exact max_le (hH.trans (Real.exp_le_exp.mpr hpq)) (stepDrop_basis_height_budget n r H hp hn hr hH)
  have hq5 : q ≤ (q + 2) ^ 5 := le_power_budget hq (by decide : 1 ≤ 5)
  have h35 : (q + 2) ^ 3 ≤ (q + 2) ^ 5 :=
    pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ q + 2) (by decide : 3 ≤ 5)
  change ((max M (max (formalCurrentMatrixHeight n M) (formalBracketMatrixHeight n M)) : ℕ) : ℝ) ≤ _
  rw [Nat.cast_max M (max (formalCurrentMatrixHeight n M) (formalBracketMatrixHeight n M)),
    Nat.cast_max (formalCurrentMatrixHeight n M) (formalBracketMatrixHeight n M)]
  exact max_le (hMq.trans (Real.exp_le_exp.mpr hq5))
    (max_le ((formalCurrentMatrixHeight_le_exp n M hq (hn.trans hpq) hMq).trans
      (Real.exp_le_exp.mpr h35)) (formalBracketMatrixHeight_le_exp n M hq (hn.trans hpq) hMq))

theorem exists_formal_geometry_uniform_budget :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (n r H : ℕ) (p : ℝ), 0 ≤ p →
      (n : ℝ) ≤ p → (r : ℝ) ≤ 5 * p → (H : ℝ) ≤ Real.exp p →
      (formalGeometryHeight n r H : ℝ) ≤ Real.exp ((p + C) ^ C) := by
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget
    (((((Polynomial.X + 2) ^ 3 + 2) ^ 9) + 2) ^ 5)
  refine ⟨C, hC, fun n r H p hp hn hr hH => ?_⟩
  let t := (p + 2) ^ 3
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hpt : p ≤ t := le_power_budget hp (by decide : 1 ≤ 3)
  have hrt : (r : ℝ) ≤ t := by
    have h : 0 ≤ p ^ 3 + 6 * p ^ 2 + 7 * p + 8 := by positivity
    dsimp [t]
    nlinarith
  have hcap : ((t + 2) ^ 9 + 2) ^ 5 ≤ (p + C) ^ C := by
    simpa [t, Polynomial.eval₂_pow] using hbound p hp
  exact (formalGeometryHeight_le_exp n r H ht (hn.trans hpt) hrt
    (hH.trans (Real.exp_le_exp.mpr hpt))).trans (Real.exp_le_exp.mpr hcap)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.UniformFastCoefficientSpec
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped Matrix

def UniformFastCoefficientCoordinateSpec (s C : ℕ) : Prop :=
  ∀ {σ ι κ L : Type*} [Fintype σ] [Fintype ι] [Fintype κ] [LieRing L] [LieAlgebra ℚ L]
    (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i})) (w : σ → ℕ)
    (hw : ∀ i, 0 < w i)
    (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))
    (_hU : BasisBlockInvariant (F.reducedSquareSymbolBasis e ω hF w) (fun i => i.val.1) U.toSubmodule)
    (v : κ → F.squareFiltration.quotientTop.PolynomialSymbol w)
    (_hspan : Submodule.span ℚ (Set.range v) = U.toSubmodule) {H : ℕ} (_hH : 1 ≤ H)
    (_hv : ∀ i j, RationalHeightLE ((F.reducedSquareSymbolBasis e ω hF w).repr (v i) j) H)
    {p : ℝ} (_hp : 0 ≤ p)
    (_hι : (Fintype.card ι : ℝ) ≤ p) (_hσ : (Fintype.card σ : ℝ) ≤ p)
    (_hκ : (Fintype.card κ : ℝ) ≤ p)
    (_hHp : (H : ℝ) ≤ Real.exp p),
    ∃ d : ℕ, d ≤ Fintype.card ι * (s + 2) * (Fintype.card σ + 1) ^ (s + 1) ∧
      ∃ rows : Fin d → FirstCoefficientIndex w ω, Function.Injective rows ∧
      ∃ b : Basis (Fin d) ℝ (F.RealFirstCoefficientModule w ⧸
        F.realFirstCoefficientFastSubmodule w hw (F.reducedSquareFastRelativeSubmodule w U)),
      ∃ R : (Fin d → ℝ) →ₗ[ℝ] F.RealFirstCoefficientModule w,
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        (∀ l x, F.FirstCoefficientGrid e ω hF w l x →
          b.equivFun ((F.realFirstCoefficientFastSubmodule w hw
            (F.reducedSquareFastRelativeSubmodule w U)).mkQ x) ∈ realDenominatorGrid (m * l)) ∧
        (∀ l (y : Fin d → ℝ), y ∈ realDenominatorGrid l →
          F.FirstCoefficientGrid e ω hF w (m * l) (R y)) ∧
        (∀ y : Fin d → ℝ, (F.realFirstCoefficientFastSubmodule w hw
          (F.reducedSquareFastRelativeSubmodule w U)).mkQ (R y) = b.equivFun.symm y) ∧
        (∀ (T : σ → ℝ), (∀ i, 0 < T i) → ∀ M : ℝ, 0 ≤ M →
          (∀ x, F.FirstCoefficientSlowBound e ω hF w T M x → ∀ i,
            |b.equivFun ((F.realFirstCoefficientFastSubmodule w hw
              (F.reducedSquareFastRelativeSubmodule w U)).mkQ x) i| ≤
                Real.exp ((p + C) ^ C) * M / monomialScale T (rows i).val.1) ∧
          (∀ y : Fin d → ℝ, (∀ i, |y i| ≤ M / monomialScale T (rows i).val.1) →
            F.FirstCoefficientSlowBound e ω hF w T (Real.exp ((p + C) ^ C) * M) (R y))) ∧
        (∀ i j, (rows j).val.1 ≠ i.val.1 →
          b.repr ((F.realFirstCoefficientFastSubmodule w hw
            (F.reducedSquareFastRelativeSubmodule w U)).mkQ
              (F.realFirstCoefficientBasis e ω hF w i)) j = 0) ∧
        ∀ (g : F.RealAdaptedPolynomialGroup w)
          (hg : (F.adaptedReducedRealSymbolHom w g).coord ∈
            realificationLieSubalgebra (F.reducedSquareFastDiagonalSubalgebra w U))
          (a c : Fin d), ω (rows a).val.2 ≤ ω (rows c).val.2 →
            LinearMap.toMatrix b b (F.realFastCoefficientAdjoint w hw U g hg).toLinearMap a c =
              (1 : Matrix (Fin d) (Fin d) ℝ) a c

theorem exists_uniform_fast_coefficient_coordinate_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ UniformFastCoefficientCoordinateSpec s C := by
  obtain ⟨C, hC, hspec⟩ := exists_fast_coefficient_coordinate_bound s
  refine ⟨C, hC, ?_⟩
  intro σ ι κ L _ _ _ _ _ F e ω hF w hw U hU v hspan H hH hv p hp hι hσ hκ hHp
  have hOne : ((1 : ℕ) : ℝ) ≤ Real.exp p := by simpa only [Nat.cast_one] using Real.one_le_exp hp
  have hraw := hspec F e ω hF w hw U hU v hspan hH hv hp hι hσ hκ hHp 1 (by decide) hOne
  obtain ⟨d, hdim, rows, hinj, b, R, m, hm, hmp, _, hproj, hlift, hright, hweighted, hblock, haction⟩ := hraw
  classical
  let : Fintype (FirstCoefficientIndex w ω) :=
    firstCoefficientIndexFintype w ω (s + 1) hw (F.adaptedBasis_weight_le_step e ω hF)
  refine ⟨d, hdim, rows, hinj, b, R, m, hm, hmp, ?_, ?_, hright, hweighted, hblock, haction⟩
  · intro l x hx
    exact linearMap_grid_of_integer (F.realFirstCoefficientBasis e ω hF w).equivFun.toLinearMap
      (b.equivFun.toLinearMap.comp (F.realFirstCoefficientFastSubmodule w hw
        (F.reducedSquareFastRelativeSubmodule w U)).mkQ) m hproj l x hx
  · intro l y hy
    exact linearMap_grid_of_integer (LinearMap.id : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
      ((F.realFirstCoefficientBasis e ω hF w).equivFun.toLinearMap.comp R) m hlift l y hy

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ReducedProjectedComparison
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {σ ι κ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))

theorem quotientTopBasis_structure_height {H : ℕ}
    (hc : ∀ i j k, RationalHeightLE (e.repr ⁅e i, e j⁆ k) H)
    (a b k : QuotientTopBasisIndex s ω) :
    RationalHeightLE (lieStructureConstants (F.quotientTopBasis e ω hF) a b k) H := by
  have hspan : (F.layerIdeal (s + 1)).toSubmodule =
      Submodule.span ℚ (e '' {i | s + 1 ≤ ω i}) := hF (s + 1)
  have he : lieStructureConstants (F.quotientTopBasis e ω hF) a b k =
      lieStructureConstants e a.val b.val k.val :=
    supportedQuotientBasis_lieStructure e (F.layerIdeal (s + 1))
      {i | s + 1 ≤ ω i} hspan a b k
  rw [he]
  exact hc a.val b.val k.val

theorem reducedSquareSndSymbolMap_span (w : σ → ℕ)
    (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))
    (v : κ → F.squareFiltration.quotientTop.PolynomialSymbol w)
    (hv : Submodule.span ℚ (Set.range v) = U.toSubmodule) :
    Submodule.span ℚ (Set.range (fun i => F.reducedSquareSndSymbolMap w (v i))) =
      (U.map (F.reducedSquareSndSymbolMap w)).toSubmodule := by
  change _ = U.toSubmodule.map (F.reducedSquareSndSymbolMap w).toLinearMap
  rw [← hv, Submodule.map_span, ← Set.range_comp]
  rfl

theorem reducedSquareSndSymbolMap_spanning_height (w : σ → ℕ)
    (v : κ → F.squareFiltration.quotientTop.PolynomialSymbol w) {H : ℕ}
    (hv : ∀ i z, RationalHeightLE ((F.reducedSquareSymbolBasis e ω hF w).repr (v i) z) H)
    (i : κ) (z : QuotientTopSymbolIndex s w ω) :
    RationalHeightLE ((F.quotientTopSymbolBasis e ω hF w).repr
      (F.reducedSquareSndSymbolMap w (v i)) z) H := by
  rw [F.reducedSquareSndSymbolMap_repr e ω hF]
  exact hv i _

theorem reducedSquareRealSymbolHom_fast (w : σ → ℕ)
    (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))
    (g : F.squareFiltration.quotientTop.RealPolynomialSymbolGroup w)
    (hg : g.coord ∈ realificationLieSubalgebra U) :
    (F.reducedSquareRealSymbolHom w g).coord ∈
      realificationLieSubalgebra (U.map (F.reducedSquareSndSymbolMap w)) := by
  rw [realificationLieSubalgebra_map]
  exact ⟨g.coord, hg, rfl⟩

theorem exists_reduced_projected_comparison (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι κ L : Type*} [Fintype σ] [Fintype ι] [Fintype κ] [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
      (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))
        (v : κ → F.squareFiltration.quotientTop.PolynomialSymbol w),
      Submodule.span ℚ (Set.range v) = U.toSubmodule →
      ∀ (H l : ℕ) (p : ℝ), 1 ≤ H → 0 < l → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p → (Fintype.card κ : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (e.repr ⁅e i, e j⁆ k) H) →
      (∀ i z, RationalHeightLE ((F.reducedSquareSymbolBasis e ω hF w).repr (v i) z) H) →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
        ∀ T : σ → ℝ, (∀ i, Real.exp ((p + C) ^ C) ≤ T i) →
        ∀ (E P R : F.squareFiltration.quotientTop.RealPolynomialSymbolGroup w)
          (A B D : F.quotientTop.RealPolynomialSymbolGroup w),
          P.coord ∈ realificationLieSubalgebra U →
          B.coord ∈ realificationLieSubalgebra (U.map (F.reducedSquareSndSymbolMap w)) →
          A * B * D = F.reducedSquareRealSymbolHom w (E * P * R) →
          F.squareFiltration.quotientTop.SymbolSlowBound (F.reducedSquareBasis e ω hF)
            (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers e ω hF) w T
            (Real.exp ((p + 2) ^ a)) E →
          F.quotientTop.SymbolSlowBound (F.quotientTopBasis e ω hF)
            (fun i => ω i.val) (F.quotientTopBasis_layers e ω hF) w T
            (Real.exp ((p + 2) ^ a)) A →
          F.squareFiltration.quotientTop.SymbolRationalGrid (F.reducedSquareBasis e ω hF)
            (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers e ω hF) w l R →
          F.quotientTop.SymbolRationalGrid (F.quotientTopBasis e ω hF)
            (fun i => ω i.val) (F.quotientTopBasis_layers e ω hF) w l D →
          (A⁻¹ * F.reducedSquareRealSymbolHom w E).coord ∈
            realificationLieSubalgebra (U.map (F.reducedSquareSndSymbolMap w)) ∧
          (F.reducedSquareRealSymbolHom w R * D⁻¹).coord ∈
            realificationLieSubalgebra (U.map (F.reducedSquareSndSymbolMap w)) ∧
          F.quotientTop.SymbolSlowBound (F.quotientTopBasis e ω hF)
            (fun i => ω i.val) (F.quotientTopBasis_layers e ω hF) w T
            (Real.exp ((p + C) ^ C)) (A⁻¹ * F.reducedSquareRealSymbolHom w E) ∧
          F.quotientTop.SymbolRationalGrid (F.quotientTopBasis e ω hF)
            (fun i => ω i.val) (F.quotientTopBasis_layers e ω hF) w m
            (F.reducedSquareRealSymbolHom w R * D⁻¹) := by
  have hcomparisonExists := exists_bounded_symbol_comparison s a
  obtain ⟨C, hC, hcomparison⟩ := hcomparisonExists
  refine ⟨C, hC, ?_⟩
  intro σ ι κ L _ _ _ _ _ F e ω hF w hw U v hspan H l p hH hl hp hι hσ hκ hHp hlp hc hv
  have hdim : (Fintype.card (QuotientTopBasisIndex s ω) : ℝ) ≤ p :=
    (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans hι
  have hdata := hcomparison F.quotientTop (F.quotientTopBasis e ω hF)
    (fun i => ω i.val) (F.quotientTopBasis_layers e ω hF) w hw
    (U.map (F.reducedSquareSndSymbolMap w)) (fun i => F.reducedSquareSndSymbolMap w (v i))
    (F.reducedSquareSndSymbolMap_span w U v hspan) H l p hH hl hp hdim hσ hκ hHp hlp
    (F.quotientTopBasis_structure_height e ω hF hc)
    (F.reducedSquareSndSymbolMap_spanning_height e ω hF w v hv)
  obtain ⟨m, hm, hmp, hlm, hcompare⟩ := hdata
  refine ⟨m, hm, hmp, hlm, ?_⟩
  intro T hT E P R A B D hP hB heq hE hA hR hD
  exact hcompare T hT A B D (F.reducedSquareRealSymbolHom w E)
    (F.reducedSquareRealSymbolHom w P) (F.reducedSquareRealSymbolHom w R)
    hB (F.reducedSquareRealSymbolHom_fast w U P hP)
    (by simpa only [map_mul] using heq) hA (F.reducedSquareRealSymbolHom_slow e ω hF w T _ E hE)
    hD (F.reducedSquareRealSymbolHom_grid e ω hF w l R hR)

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.CompatibleReducedFastReset
noncomputable section
namespace OAI

section

namespace Erdos3

def reducedResetParameter (a : ℕ) (p : ℝ) : ℝ :=
  ((p + 2) ^ 10 + 2) ^ 36 + (p + 2) ^ a + p + 2

theorem reducedResetParameter_nonneg (a : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ reducedResetParameter a p := by
  unfold reducedResetParameter
  positivity

theorem le_reducedResetParameter (a : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    p ≤ reducedResetParameter a p := by
  have h₁ : 0 ≤ ((p + 2) ^ 10 + 2) ^ 36 := by positivity
  have h₂ : 0 ≤ (p + 2) ^ a := by positivity
  exact (le_add_of_nonneg_left (add_nonneg h₁ h₂)).trans
    (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2))

theorem reducedResetParameter_controls (a : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    (p + 2) ^ a ≤ reducedResetParameter a p + 2 ∧
      ((p + 2) ^ 10 + 2) ^ 36 ≤ reducedResetParameter a p ∧
      ((p + 2) ^ 10 + 2) ^ 18 + (p + 2) ^ a ≤ reducedResetParameter a p + 2 := by
  have h₁ : 0 ≤ ((p + 2) ^ 10 + 2) ^ 36 := by positivity
  have h₂ : 0 ≤ (p + 2) ^ a := by positivity
  have hbase : 1 ≤ (p + 2) ^ 10 + 2 := by
    exact (by norm_num : (1 : ℝ) ≤ 2).trans
      (le_add_of_nonneg_left (by positivity : 0 ≤ (p + 2) ^ 10))
  have hpow := pow_le_pow_right₀ hbase (by decide : 18 ≤ 36)
  have hsum : ((p + 2) ^ 10 + 2) ^ 36 + (p + 2) ^ a ≤ reducedResetParameter a p :=
    (le_add_of_nonneg_right hp).trans (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2))
  have hplus : reducedResetParameter a p ≤ reducedResetParameter a p + 2 :=
    le_add_of_nonneg_right (by norm_num)
  exact ⟨(le_add_of_nonneg_left h₁).trans (hsum.trans hplus),
    (le_add_of_nonneg_right h₂).trans hsum,
    (add_le_add hpow (le_refl ((p + 2) ^ a))).trans (hsum.trans hplus)⟩

theorem exists_reduced_reset_budget (a cs cr : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      (reducedResetParameter a p + cs) ^ cs ≤ (p + C) ^ C ∧
      (reducedResetParameter a p + cr) ^ cr ≤ (p + C) ^ C := by
  let Z : Polynomial ℕ := ((Polynomial.X + 2) ^ 10 + 2) ^ 36 +
    (Polynomial.X + 2) ^ a + Polynomial.X + 2
  let B := (Z + Polynomial.C cs) ^ cs + (Z + Polynomial.C cr) ^ cr
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget B
  refine ⟨C, hC, ?_⟩
  intro p hp
  have hz := reducedResetParameter_nonneg a hp
  have hs : 0 ≤ (reducedResetParameter a p + cs) ^ cs := by positivity
  have hr : 0 ≤ (reducedResetParameter a p + cr) ^ cr := by positivity
  have hh : (reducedResetParameter a p + cs) ^ cs +
      (reducedResetParameter a p + cr) ^ cr ≤ (p + C) ^ C := by
    simpa [B, Z, reducedResetParameter, Polynomial.eval₂_pow] using hbound p hp
  exact ⟨(le_add_of_nonneg_right hr).trans hh, (le_add_of_nonneg_left hs).trans hh⟩

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

def ControlledReducedFastResetSpec (s a C : ℕ) : Prop :=
    ∀ {σ ι κ L : Type*} [Fintype σ] [Fintype ι] [Fintype κ] [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
      (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ [Fintype (ReducedSquareSymbolIndex s w ω)] [Fintype (QuotientTopSymbolIndex s w ω)]
      (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))
      (v : κ → F.squareFiltration.quotientTop.PolynomialSymbol w),
      Submodule.span ℚ (Set.range v) = U.toSubmodule →
      BasisBlockInvariant (F.reducedSquareSymbolBasis e ω hF w) (fun z => z.val.1) U.toSubmodule →
      ∀ (H l : ℕ) (p : ℝ), 1 ≤ H → 0 < l → 0 ≤ p →
      2 * (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p →
      (Fintype.card (ReducedSquareSymbolIndex s w ω ⊕ QuotientTopSymbolIndex s w ω) : ℝ) ≤ p →
      ((Fintype.card (ReducedSquareSymbolIndex s w ω) * Fintype.card κ : ℕ) : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (e.repr ⁅e i, e j⁆ k) H) →
      (∀ j i, RationalHeightLE ((F.reducedSquareSymbolBasis e ω hF w).repr (v j) i) H) →
      ∃ (S : F.quotientTop.PolynomialSymbol w →ₗ[ℚ] F.squareFiltration.quotientTop.PolynomialSymbol w)
        (m : ℕ), 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
        ∀ (T : σ → ℝ), (∀ i, 0 < T i) →
        ∀ (E P R : F.squareFiltration.quotientTop.RealPolynomialSymbolGroup w)
          (A D : F.quotientTop.RealPolynomialSymbolGroup w),
        P.coord ∈ realificationLieSubalgebra U →
        (A⁻¹ * F.reducedSquareRealSymbolHom w E).coord ∈
          realificationLieSubalgebra (U.map (F.reducedSquareSndSymbolMap w)) →
        (F.reducedSquareRealSymbolHom w R * D⁻¹).coord ∈
          realificationLieSubalgebra (U.map (F.reducedSquareSndSymbolMap w)) →
        F.squareFiltration.quotientTop.SymbolSlowBound (F.reducedSquareBasis e ω hF)
          (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers e ω hF) w T
          (Real.exp ((p + 2) ^ a)) E →
        F.squareFiltration.quotientTop.SymbolRationalGrid (F.reducedSquareBasis e ω hF)
          (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers e ω hF) w l R →
        F.quotientTop.SymbolSlowBound (F.quotientTopBasis e ω hF)
          (fun i => ω i.val) (F.quotientTopBasis_layers e ω hF) w T
          (Real.exp ((p + 2) ^ a)) (A⁻¹ * F.reducedSquareRealSymbolHom w E) →
        F.quotientTop.SymbolRationalGrid (F.quotientTopBasis e ω hF)
          (fun i => ω i.val) (F.quotientTopBasis_layers e ω hF) w l
          (F.reducedSquareRealSymbolHom w R * D⁻¹) →
        let c := F.reducedSquareRealLinearLift w S (A⁻¹ * F.reducedSquareRealSymbolHom w E)
        let d := F.reducedSquareRealLinearLift w S (F.reducedSquareRealSymbolHom w R * D⁻¹)
        (E * c⁻¹) * (c * P * d) * (d⁻¹ * R) = E * P * R ∧
          (c * P * d).coord ∈ realificationLieSubalgebra U ∧
          F.reducedSquareRealSymbolHom w (E * c⁻¹) = A ∧
          F.reducedSquareRealSymbolHom w (d⁻¹ * R) = D ∧
          F.reducedSquareRealSymbolHom w (c * P * d) =
            A⁻¹ * F.reducedSquareRealSymbolHom w (E * P * R) * D⁻¹ ∧
          F.squareFiltration.quotientTop.SymbolSlowBound (F.reducedSquareBasis e ω hF)
            (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers e ω hF) w T
            (Real.exp ((p + C) ^ C)) (E * c⁻¹) ∧
          F.squareFiltration.quotientTop.SymbolRationalGrid (F.reducedSquareBasis e ω hF)
            (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers e ω hF) w m (d⁻¹ * R)

def ReducedFastResetSpec (s a C : ℕ) : Prop :=
    ∀ {σ ι κ L : Type*} [Fintype σ] [Fintype ι] [Fintype κ] [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
      (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))
      (v : κ → F.squareFiltration.quotientTop.PolynomialSymbol w),
      Submodule.span ℚ (Set.range v) = U.toSubmodule →
      BasisBlockInvariant (F.reducedSquareSymbolBasis e ω hF w) (fun z => z.val.1) U.toSubmodule →
      ∀ (H l : ℕ) (p : ℝ), 1 ≤ H → 0 < l → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p → (Fintype.card κ : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (e.repr ⁅e i, e j⁆ k) H) →
      (∀ j i, RationalHeightLE ((F.reducedSquareSymbolBasis e ω hF w).repr (v j) i) H) →
      ∃ (S : F.quotientTop.PolynomialSymbol w →ₗ[ℚ] F.squareFiltration.quotientTop.PolynomialSymbol w)
        (m : ℕ), 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
        ∀ (T : σ → ℝ), (∀ i, 0 < T i) →
        ∀ (E P R : F.squareFiltration.quotientTop.RealPolynomialSymbolGroup w)
          (A D : F.quotientTop.RealPolynomialSymbolGroup w),
        P.coord ∈ realificationLieSubalgebra U →
        (A⁻¹ * F.reducedSquareRealSymbolHom w E).coord ∈
          realificationLieSubalgebra (U.map (F.reducedSquareSndSymbolMap w)) →
        (F.reducedSquareRealSymbolHom w R * D⁻¹).coord ∈
          realificationLieSubalgebra (U.map (F.reducedSquareSndSymbolMap w)) →
        F.squareFiltration.quotientTop.SymbolSlowBound (F.reducedSquareBasis e ω hF)
          (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers e ω hF) w T
          (Real.exp ((p + 2) ^ a)) E →
        F.squareFiltration.quotientTop.SymbolRationalGrid (F.reducedSquareBasis e ω hF)
          (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers e ω hF) w l R →
        F.quotientTop.SymbolSlowBound (F.quotientTopBasis e ω hF)
          (fun i => ω i.val) (F.quotientTopBasis_layers e ω hF) w T
          (Real.exp ((p + 2) ^ a)) (A⁻¹ * F.reducedSquareRealSymbolHom w E) →
        F.quotientTop.SymbolRationalGrid (F.quotientTopBasis e ω hF)
          (fun i => ω i.val) (F.quotientTopBasis_layers e ω hF) w l
          (F.reducedSquareRealSymbolHom w R * D⁻¹) →
        let c := F.reducedSquareRealLinearLift w S (A⁻¹ * F.reducedSquareRealSymbolHom w E)
        let d := F.reducedSquareRealLinearLift w S (F.reducedSquareRealSymbolHom w R * D⁻¹)
        (E * c⁻¹) * (c * P * d) * (d⁻¹ * R) = E * P * R ∧
          (c * P * d).coord ∈ realificationLieSubalgebra U ∧
          F.reducedSquareRealSymbolHom w (E * c⁻¹) = A ∧
          F.reducedSquareRealSymbolHom w (d⁻¹ * R) = D ∧
          F.reducedSquareRealSymbolHom w (c * P * d) =
            A⁻¹ * F.reducedSquareRealSymbolHom w (E * P * R) * D⁻¹ ∧
          F.squareFiltration.quotientTop.SymbolSlowBound (F.reducedSquareBasis e ω hF)
            (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers e ω hF) w T
            (Real.exp ((p + C) ^ C)) (E * c⁻¹) ∧
          F.squareFiltration.quotientTop.SymbolRationalGrid (F.reducedSquareBasis e ω hF)
            (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers e ω hF) w m (d⁻¹ * R)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

theorem exists_controlled_reduced_fast_reset (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ControlledReducedFastResetSpec s a C := by
  obtain ⟨cs, _, hprodSlow⟩ := exists_symbol_slow_mul_inv_bound s
  obtain ⟨cr, _, hprodRat⟩ := exists_symbol_rational_inv_mul_bound s
  obtain ⟨C, hC, hbudget⟩ := exists_reduced_reset_budget a cs cr
  refine ⟨C, hC, ?_⟩
  intro σ ι κ L _ _ _ _ _ F e ω hF w hw _ _ U v hspan hU H l p hH hl hp
    hdim hσ hrows hcols hHp hlp hc hv
  let G := F.squareFiltration.quotientTop
  let b := F.reducedSquareBasis e ω hF
  let ν : ReducedSquareBasisIndex s ω → ℕ := fun i => squareBasisWeight ω i.val
  have hG := F.reducedSquareBasis_layers e ω hF
  have hstruct := F.reducedSquareBasis_structure_height e ω hF hH hc
  have hcard : Fintype.card (ReducedSquareBasisIndex s ω) ≤ 2 * Fintype.card ι :=
    (Fintype.card_subtype_le _).trans (card_squareBasis_index_le ω)
  have hd : (Fintype.card (ReducedSquareBasisIndex s ω) : ℝ) ≤ p :=
    (Nat.cast_le.mpr hcard).trans (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hdim)
  let z := reducedResetParameter a p
  have hz : 0 ≤ z := reducedResetParameter_nonneg a hp
  have hpz : p ≤ z := le_reducedResetParameter a hp
  have hinput := (reducedResetParameter_controls a hp).1
  have hden := (reducedResetParameter_controls a hp).2.1
  have hgain := (reducedResetParameter_controls a hp).2.2
  have hlifts := F.exists_controlled_reduced_fast_lift w e ω hF U v hspan hU hH hl hv hp hrows hcols hHp hlp
  obtain ⟨S, n, hn, hnp, hln, hlift, hliftSlow, hliftRat⟩ := hlifts
  have hnz : (n : ℝ) ≤ Real.exp z := hnp.trans (Real.exp_le_exp.mpr hden)
  have hRats := hprodRat G b ν hG w hw H z hH hz
    (hd.trans hpz) (hσ.trans hpz) (hHp.trans (Real.exp_le_exp.mpr hpz)) hstruct n hn hnz
  obtain ⟨m, hmdata⟩ := hRats
  have hm := hmdata.1
  have hmp := hmdata.2.1
  have hnm := hmdata.2.2.1
  have hRat := hmdata.2.2.2
  have hbud := hbudget p hp
  refine ⟨S, m, hm, hmp.trans (Real.exp_le_exp.mpr hbud.2), hln.trans hnm, ?_⟩
  intro T hT E P R A D hP hleft hright hE hR hLeftSlow hRightRat
  let c := F.reducedSquareRealLinearLift w S (A⁻¹ * F.reducedSquareRealSymbolHom w E)
  let d := F.reducedSquareRealLinearLift w S (F.reducedSquareRealSymbolHom w R * D⁻¹)
  have hc := (hlift _ hleft).1
  have hcq := (hlift _ hleft).2
  have hdmem := (hlift _ hright).1
  have hdq := (hlift _ hright).2
  have hreset := synchronize_splitting_projection (F.reducedSquareRealSymbolHom w)
    (NilpotentLieBCHGroup.realificationSubgroup
      (hnil := G.polynomialSymbol_lowerCentralSeries_eq_bot w) U) E P R c d A D hP hc hdmem hcq hdq
  refine ⟨hreset.1, hreset.2.1, hreset.2.2.1, hreset.2.2.2.1, hreset.2.2.2.2, ?_, ?_⟩
  · have hE' : G.SymbolSlowBound b ν hG w T (Real.exp (z + 2)) E := by
      apply G.symbolSlowBound_mono b ν hG w T hT _ E hE
      exact Real.exp_le_exp.mpr hinput
    have hcSlow := hliftSlow T hT (Real.exp ((p + 2) ^ a)) (Real.exp_nonneg _) _ hLeftSlow
    have hc' : G.SymbolSlowBound b ν hG w T (Real.exp (z + 2)) c := by
      apply G.symbolSlowBound_mono b ν hG w T hT _ c hcSlow
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr hgain
    have hproduct := hprodSlow G b ν hG w hw H z hH hz (hd.trans hpz) (hσ.trans hpz)
      (hHp.trans (Real.exp_le_exp.mpr hpz)) hstruct T hT E c hE' hc'
    exact G.symbolSlowBound_mono b ν hG w T hT (Real.exp_le_exp.mpr hbud.1) _ hproduct
  · have hRn : G.SymbolRationalGrid b ν hG w n R :=
      G.symbolRationalGrid_mono b ν hG w hl hln R hR
    have hdn : G.SymbolRationalGrid b ν hG w n d := hliftRat _ hRightRat
    exact hRat d R hdn hRn

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

theorem exists_reduced_fast_reset (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ReducedFastResetSpec s a C := by
  have hresetExists := exists_controlled_reduced_fast_reset s a
  obtain ⟨c, _, hreset⟩ := hresetExists
  let Q : Polynomial ℕ := 3 * (Polynomial.X + Polynomial.C (s + 2)) ^ (s + 2) *
    (Polynomial.X + 1) + 2 * Polynomial.X + 2
  let B := (Q + Polynomial.C c) ^ c
  have hboundExists := exists_natPolynomial_eval_budget B
  obtain ⟨C, hC, hbound⟩ := hboundExists
  refine ⟨C, hC, ?_⟩
  intro σ ι κ L _ _ _ _ _ F e ω hF w hw U v hspan hU H l p hH hl hp hι hσ hκ hHp hlp hc hv
  let : Finite (ReducedSquareSymbolIndex s w ω) := F.reducedSquareSymbolIndex_finite e ω hF w hw
  let : Fintype (ReducedSquareSymbolIndex s w ω) := Fintype.ofFinite _
  let : Finite (QuotientTopSymbolIndex s w ω) := F.quotientTopSymbolIndex_finite e ω hF w hw
  let : Fintype (QuotientTopSymbolIndex s w ω) := Fintype.ofFinite _
  let q := reducedMatrixParameter s p
  have hq : 0 ≤ q := reducedMatrixParameter_nonneg s hp
  have hpq : p ≤ q := le_reducedMatrixParameter s hp
  have hdims := F.reduced_lift_matrix_dimensions e ω hF w hw hp hι hσ hκ
  have hfinal : (q + c) ^ c ≤ (p + C) ^ C := by
    simpa [B, Q, q, reducedMatrixParameter, Polynomial.eval₂_pow] using hbound p hp
  have hrawExists := hreset F e ω hF w hw U v hspan hU H l q hH hl hq
    hdims.1 (hσ.trans hpq) hdims.2.1 hdims.2.2 (hHp.trans (Real.exp_le_exp.mpr hpq))
    (hlp.trans (Real.exp_le_exp.mpr hpq)) hc hv
  obtain ⟨S, m, hm, hmp, hlm, hraw⟩ := hrawExists
  refine ⟨S, m, hm, hmp.trans (Real.exp_le_exp.mpr hfinal), hlm, ?_⟩
  intro T hT E P R A D hP hleft hright hE hR hLeftSlow hRightRat
  have hinput : Real.exp ((p + 2) ^ a) ≤ Real.exp ((q + 2) ^ a) :=
    Real.exp_le_exp.mpr (pow_le_pow_left₀ (by positivity) (by linarith) a)
  have hE' := F.squareFiltration.quotientTop.symbolSlowBound_mono (F.reducedSquareBasis e ω hF)
    (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers e ω hF) w T hT hinput E hE
  have hLeftSlow' := F.quotientTop.symbolSlowBound_mono (F.quotientTopBasis e ω hF)
    (fun i => ω i.val) (F.quotientTopBasis_layers e ω hF) w T hT hinput _ hLeftSlow
  have hresult := hraw T hT E P R A D hP hleft hright hE' hR hLeftSlow' hRightRat
  obtain ⟨hprod, hfast, hA, hD, hmid, hslow, hgrid⟩ := hresult
  refine ⟨hprod, hfast, hA, hD, hmid, ?_, hgrid⟩
  exact F.squareFiltration.quotientTop.symbolSlowBound_mono (F.reducedSquareBasis e ω hF)
    (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers e ω hF) w T hT
    (Real.exp_le_exp.mpr hfinal) _ hslow

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

def CompatibleReducedFastResetSpec (s a C : ℕ) : Prop :=
    ∀ {σ ι κ L : Type*} [Fintype σ] [Fintype ι] [Fintype κ] [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
      (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))
      (v : κ → F.squareFiltration.quotientTop.PolynomialSymbol w),
      Submodule.span ℚ (Set.range v) = U.toSubmodule →
      BasisBlockInvariant (F.reducedSquareSymbolBasis e ω hF w) (fun z => z.val.1) U.toSubmodule →
      ∀ (H l : ℕ) (p : ℝ), 1 ≤ H → 0 < l → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p → (Fintype.card κ : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (e.repr ⁅e i, e j⁆ k) H) →
      (∀ j i, RationalHeightLE ((F.reducedSquareSymbolBasis e ω hF w).repr (v j) i) H) →
      ∃ (S : F.quotientTop.PolynomialSymbol w →ₗ[ℚ] F.squareFiltration.quotientTop.PolynomialSymbol w)
        (m : ℕ), 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
        ∀ (T : σ → ℝ), (∀ i, Real.exp ((p + C) ^ C) ≤ T i) →
        ∀ (E P R : F.squareFiltration.quotientTop.RealPolynomialSymbolGroup w)
          (A B D : F.quotientTop.RealPolynomialSymbolGroup w),
        P.coord ∈ realificationLieSubalgebra U →
        B.coord ∈ realificationLieSubalgebra (U.map (F.reducedSquareSndSymbolMap w)) →
        A * B * D = F.reducedSquareRealSymbolHom w (E * P * R) →
        F.squareFiltration.quotientTop.SymbolSlowBound (F.reducedSquareBasis e ω hF)
          (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers e ω hF) w T
          (Real.exp ((p + 2) ^ a)) E →
        F.squareFiltration.quotientTop.SymbolRationalGrid (F.reducedSquareBasis e ω hF)
          (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers e ω hF) w l R →
        F.quotientTop.SymbolSlowBound (F.quotientTopBasis e ω hF)
          (fun i => ω i.val) (F.quotientTopBasis_layers e ω hF) w T
          (Real.exp ((p + 2) ^ a)) A →
        F.quotientTop.SymbolRationalGrid (F.quotientTopBasis e ω hF)
          (fun i => ω i.val) (F.quotientTopBasis_layers e ω hF) w l D →
        let c := F.reducedSquareRealLinearLift w S (A⁻¹ * F.reducedSquareRealSymbolHom w E)
        let d := F.reducedSquareRealLinearLift w S (F.reducedSquareRealSymbolHom w R * D⁻¹)
        (E * c⁻¹) * (c * P * d) * (d⁻¹ * R) = E * P * R ∧
          (c * P * d).coord ∈ realificationLieSubalgebra U ∧
          F.reducedSquareRealSymbolHom w (E * c⁻¹) = A ∧
          F.reducedSquareRealSymbolHom w (d⁻¹ * R) = D ∧
          F.reducedSquareRealSymbolHom w (c * P * d) = B ∧
          F.squareFiltration.quotientTop.SymbolSlowBound (F.reducedSquareBasis e ω hF)
            (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers e ω hF) w T
            (Real.exp ((p + C) ^ C)) (E * c⁻¹) ∧
          F.squareFiltration.quotientTop.SymbolRationalGrid (F.reducedSquareBasis e ω hF)
            (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers e ω hF) w m (d⁻¹ * R)

theorem exists_compatible_reduced_fast_reset (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ CompatibleReducedFastResetSpec s a C := by
  have hcomparisonExists := exists_reduced_projected_comparison s a
  obtain ⟨cc, _, hcomparison⟩ := hcomparisonExists
  have hresetExists := exists_reduced_fast_reset s 1
  obtain ⟨cr, _, hreset⟩ := hresetExists
  let Q : Polynomial ℕ := (Polynomial.X + Polynomial.C cc) ^ cc +
    (Polynomial.X + 2) ^ a + Polynomial.X + 2
  let B : Polynomial ℕ := (Polynomial.X + Polynomial.C cc) ^ cc +
    (Q + Polynomial.C cr) ^ cr
  have hboundExists := exists_natPolynomial_eval_budget B
  obtain ⟨C, hC, hbound⟩ := hboundExists
  refine ⟨C, hC, ?_⟩
  intro σ ι κ L _ _ _ _ _ F e ω hF w hw U v hspan hU H l p hH hl hp hι hσ hκ hHp hlp hc hv
  let q := (p + cc) ^ cc + (p + 2) ^ a + p + 2
  have hc0 : 0 ≤ (p + cc) ^ cc := by positivity
  have ha0 : 0 ≤ (p + 2) ^ a := by positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := by dsimp [q]; linarith
  have hcq : (p + cc) ^ cc ≤ q := by dsimp [q]; linarith
  have haq : (p + 2) ^ a ≤ q + 2 := by dsimp [q]; linarith
  have hsum : (p + cc) ^ cc + (q + cr) ^ cr ≤ (p + C) ^ C := by
    simpa [B, Q, q, Polynomial.eval₂_pow] using hbound p hp
  have hr0 : 0 ≤ (q + cr) ^ cr := by positivity
  have hcb : (p + cc) ^ cc ≤ (p + C) ^ C := (le_add_of_nonneg_right hr0).trans hsum
  have hrb : (q + cr) ^ cr ≤ (p + C) ^ C := (le_add_of_nonneg_left hc0).trans hsum
  have hcompdata := hcomparison F e ω hF w hw U v hspan H l p hH hl hp hι hσ hκ hHp hlp hc hv
  obtain ⟨n, hn, hnp, hln, hcompare⟩ := hcompdata
  have hresetdata := hreset F e ω hF w hw U v hspan hU H n q hH hn hq
    (hι.trans hpq) (hσ.trans hpq) (hκ.trans hpq) (hHp.trans (Real.exp_le_exp.mpr hpq))
    (hnp.trans (Real.exp_le_exp.mpr hcq)) hc hv
  obtain ⟨S, m, hm, hmp, hnm, hresetFactors⟩ := hresetdata
  refine ⟨S, m, hm, hmp.trans (Real.exp_le_exp.mpr hrb), hln.trans hnm, ?_⟩
  intro T hT E P R A B D hP hB heq hE hR hA hD
  have hTpos : ∀ i, 0 < T i := fun i => (Real.exp_pos _).trans_le (hT i)
  have hcomp := hcompare T (fun i => (Real.exp_le_exp.mpr hcb).trans (hT i))
    E P R A B D hP hB heq hE hA hR hD
  have hE' := F.squareFiltration.quotientTop.symbolSlowBound_mono (F.reducedSquareBasis e ω hF)
    (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers e ω hF) w T hTpos
    (Real.exp_le_exp.mpr haq) E hE
  have hA' := F.quotientTop.symbolSlowBound_mono (F.quotientTopBasis e ω hF)
    (fun i => ω i.val) (F.quotientTopBasis_layers e ω hF) w T hTpos
    (Real.exp_le_exp.mpr (hcq.trans
      (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2)))) _ hcomp.2.2.1
  have hR' := F.squareFiltration.quotientTop.symbolRationalGrid_mono (F.reducedSquareBasis e ω hF)
    (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers e ω hF) w hl hln R hR
  have hresult := hresetFactors T hTpos E P R A D hP hcomp.1 hcomp.2.1
    (by simpa only [pow_one] using hE') hR' (by simpa only [pow_one] using hA') hcomp.2.2.2
  refine ⟨hresult.1, hresult.2.1, hresult.2.2.1, hresult.2.2.2.1, ?_, ?_, hresult.2.2.2.2.2.2⟩
  · rw [hresult.2.2.2.2.1, ← heq]
    group
  · exact F.squareFiltration.quotientTop.symbolSlowBound_mono (F.reducedSquareBasis e ω hF)
      (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers e ω hF) w T hTpos
      (Real.exp_le_exp.mpr hrb) _ hresult.2.2.2.2.2.1

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.BoundedDependentCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

noncomputable def dependentCoordinateBudget (p : ℝ) : ℝ :=
  preimageBasisBudget (p + sparseGeneratorBudget (4 * p + 1))

theorem dependentCoordinateBudget_nonneg {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ dependentCoordinateBudget p := by
  apply preimageBasisBudget_nonneg
  exact add_nonneg hp (sparseGeneratorBudget_nonneg (by positivity))

theorem exists_dependent_coordinate_basis
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (J : Submodule ℚ (Fin 4 → ι → ℚ)) (v : κ → Fin 4 → ι → ℚ)
    (hv : Submodule.span ℚ (Set.range v) = J)
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hvH : ∀ a k i, rationalLogHeight (v a k i) ≤ p) :
    ∃ b : Basis (Fin (finrank ℚ (fourDependentProjection J))) ℚ (fourDependentProjection J),
      ∀ a i, rationalLogHeight ((b a : ι → ℚ) i) ≤ dependentCoordinateBudget p := by
  classical
  let q := 4 * p + 1
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hpq : p + 1 ≤ q := by dsimp only [q]; linarith
  have hrows (S : Finset (Fin 4)) : (Fintype.card (Σ _ : S, ι) : ℝ) ≤ q := by
    have hS : Fintype.card S ≤ 4 := by
      simpa only [Fintype.card_coe, Fintype.card_fin] using S.card_le_univ
    have hc : Fintype.card (Σ _ : S, ι) ≤ 4 * Fintype.card ι := by
      simpa using Nat.mul_le_mul_right (Fintype.card ι) hS
    calc
      _ ≤ (4 : ℝ) * Fintype.card ι := by exact_mod_cast hc
      _ ≤ 4 * p := mul_le_mul_of_nonneg_left hι (by norm_num)
      _ ≤ q := by dsimp only [q]; linarith
  have hκq : (Fintype.card κ : ℝ) ≤ q := hκ.trans ((by linarith : p ≤ p + 1).trans hpq)
  have hHq : (⌈Real.exp p⌉₊ : ℝ) ≤ Real.exp q :=
    (ceil_exp_le_exp_add_one hp).trans (Real.exp_le_exp.mpr hpq)
  obtain ⟨M, _, hM, u, hu, huH⟩ := exists_sparse_generators_exp_height J {1, 2} v hv
    (one_le_ceil_exp p) (fun a k i => rationalHeightLE_ceil_exp (hvH a k i))
    hq (hrows {1, 2}) hκq hHq
  obtain ⟨M', _, hM', u', hu', huH'⟩ := exists_sparse_generators_exp_height J {1, 3} v hv
    (one_le_ceil_exp p) (fun a k i => rationalHeightLE_ceil_exp (hvH a k i))
    hq (hrows {1, 3}) hκq hHq
  let t := p + sparseGeneratorBudget q
  have hpt : p ≤ t := le_add_of_nonneg_right (sparseGeneratorBudget_nonneg hq)
  have ht : 0 ≤ t := hp.trans hpt
  have huB (a : κ) (i : ι) : rationalLogHeight (u a i) ≤ t :=
    (rationalLogHeight_le_of_height (huH a i) hM).trans (le_add_of_nonneg_left hp)
  have huB' (a : κ) (i : ι) : rationalLogHeight (u' a i) ≤ t :=
    (rationalLogHeight_le_of_height (huH' a i) hM').trans (le_add_of_nonneg_left hp)
  obtain ⟨b, hb⟩ := exists_preimage_basis_logHeight (Pi.basisFun ℚ ι) (Pi.basisFun ℚ ι)
    (fourSparseFirstProjection J {1, 2}) (fourSparseFirstProjection J {1, 3})
    (LinearMap.id : (ι → ℚ) →ₗ[ℚ] (ι → ℚ)) u u' hu hu' ht
    (hι.trans hpt) (hκ.trans hpt) (hκ.trans hpt)
    (by simpa only [Pi.basisFun_repr] using huB)
    (by simpa only [Pi.basisFun_repr] using huB')
    (by simpa only [Pi.basisFun_repr, LinearMap.id_apply] using huB)
  change Basis (Fin (finrank ℚ (fourDependentProjection J))) ℚ (fourDependentProjection J) at b
  refine ⟨b, fun a i => ?_⟩
  exact hb a i

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialShiftStructure
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

noncomputable def shiftPolynomialLayer (k : ℕ) : Submodule ℚ (VectorPolynomial σ ℚ L) where
  carrier := {p | ∀ α, coefficients p α ∈
    F.layer ((k + Finsupp.weight (fun _ : σ => 1) α + 1) / 2)}
  zero_mem' := by intro α; simp only [map_zero, Finsupp.zero_apply, Submodule.zero_mem]
  add_mem' hp hq := by
    intro α
    simpa only [map_add, Finsupp.add_apply] using (F.layer _).add_mem (hp α) (hq α)
  smul_mem' c p hp := by
    intro α
    simpa only [map_smul, Finsupp.smul_apply] using (F.layer _).smul_mem c (hp α)

theorem shiftPolynomialLayer_antitone : Antitone (F.shiftPolynomialLayer (σ := σ)) := by
  intro i j hij p hp α
  exact F.antitone (by omega) (hp α)

theorem adapted_mem_shiftPolynomialLayer_one
    (p : F.adaptedLieSubalgebra (fun _ : σ => 1)) :
    p.val ∈ F.shiftPolynomialLayer 1 := by
  intro α
  by_cases hα : Finsupp.weight (fun _ : σ => 1) α = 0
  · simp only [hα, Nat.add_zero, Nat.reduceAdd, Nat.reduceDiv, F.one_eq_top,
      Submodule.mem_top]
  · exact F.antitone (by omega) (p.property α)

theorem monomial_mem_shiftPolynomialLayer (k : ℕ) (α : σ →₀ ℕ) {x : L}
    (hx : x ∈ F.layer ((k + Finsupp.weight (fun _ : σ => 1) α + 1) / 2)) :
    monomial (R := ℚ) α x ∈ F.shiftPolynomialLayer k := by
  classical
  intro β
  by_cases h : α = β
  · subst β
    simpa only [coefficients_monomial, Finsupp.single_eq_same] using hx
  · simp only [coefficients_monomial, Finsupp.single_eq_of_ne (Ne.symm h), Submodule.zero_mem]

theorem shiftPolynomialLayer_lie {i j : ℕ} {p q : VectorPolynomial σ ℚ L}
    (hp : p ∈ F.shiftPolynomialLayer i) (hq : q ∈ F.shiftPolynomialLayer j) :
    ⁅p, q⁆ ∈ F.shiftPolynomialLayer (i + j) := by
  classical
  rw [← sum_monomial_coefficients p, ← sum_monomial_coefficients q]
  simp only [Finsupp.sum, sum_lie_sum]
  apply (F.shiftPolynomialLayer (i + j)).sum_mem
  intro α _
  apply (F.shiftPolynomialLayer (i + j)).sum_mem
  intro β _
  rw [lie_monomial]
  apply F.monomial_mem_shiftPolynomialLayer
  apply F.antitone _ (F.lie_mem (hp α) (hq β))
  rw [map_add]
  omega

theorem directionalDerivative_mem_shiftPolynomialLayer [Fintype σ] (h : σ → ℚ)
    {k : ℕ} {p : VectorPolynomial σ ℚ L} (hp : p ∈ F.shiftPolynomialLayer k) :
    directionalDerivative h p ∈ F.shiftPolynomialLayer (k + 1) := by
  intro α
  rw [coefficients_directionalDerivative]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  apply Submodule.smul_mem
  have hi := hp (α + Finsupp.single i 1)
  simpa only [map_add, Finsupp.weight_single, one_smul, Nat.add_assoc, Nat.add_left_comm,
    Nat.add_comm] using hi

theorem shiftPolynomialLayer_terminal :
    F.shiftPolynomialLayer (σ := σ) (2 * s + 1) = ⊥ := by
  apply bot_unique
  intro p hp
  change p = 0
  apply coefficients.injective
  ext α
  have h := F.antitone (show s + 1 ≤
    (2 * s + 1 + Finsupp.weight (fun _ : σ => 1) α + 1) / 2 by omega) (hp α)
  simpa only [F.terminal, Submodule.mem_bot, map_zero, Finsupp.zero_apply] using h

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L]

theorem pderiv_commute (i j : σ) (p : VectorPolynomial σ ℚ L) :
    (MvPolynomial.pderiv i).toLinearMap.rTensor L
        ((MvPolynomial.pderiv j).toLinearMap.rTensor L p) =
      (MvPolynomial.pderiv j).toLinearMap.rTensor L
        ((MvPolynomial.pderiv i).toLinearMap.rTensor L p) := by
  classical
  by_cases hij : i = j
  · subst j
    rfl
  apply coefficients.injective
  ext α
  simp only [coefficients_pderiv, Finsupp.add_apply,
    Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne (Ne.symm hij),
    Nat.add_zero, smul_smul]
  congr 1
  · ring
  · congr 1
    abel

theorem directionalDerivative_commute [Fintype σ]
    (h k : σ → ℚ) (p : VectorPolynomial σ ℚ L) :
    directionalDerivative h (directionalDerivative k p) =
      directionalDerivative k (directionalDerivative h p) := by
  simp only [directionalDerivative, LinearMap.sum_apply, LinearMap.smul_apply,
    map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [pderiv_commute, mul_comm]

noncomputable def directionalLieDerivation [Fintype σ] (h : σ → ℚ) :
    LieDerivation ℚ (VectorPolynomial σ ℚ L) (VectorPolynomial σ ℚ L) where
  toLinearMap := directionalDerivative h
  leibniz' p q := by
    rw [directionalDerivative_lie, sub_eq_add_neg, ← lie_skew]
    exact add_comm _ _

@[simp] theorem directionalLieDerivation_apply [Fintype σ]
    (h : σ → ℚ) (p : VectorPolynomial σ ℚ L) :
    directionalLieDerivation h p = directionalDerivative h p := rfl

noncomputable def directionalDerivationLinear [Fintype σ] :
    (σ → ℚ) →ₗ[ℚ] LieDerivation ℚ (VectorPolynomial σ ℚ L) (VectorPolynomial σ ℚ L) where
  toFun := directionalLieDerivation
  map_add' h k := by
    apply LieDerivation.ext
    intro p
    exact directionalDerivative_direction_add h k p
  map_smul' r h := by
    apply LieDerivation.ext
    intro p
    exact directionalDerivative_direction_smul r h p

@[simp] theorem directionalDerivationLinear_apply [Fintype σ]
    (h : σ → ℚ) (p : VectorPolynomial σ ℚ L) :
    directionalDerivationLinear h p = directionalDerivative h p := rfl

theorem directionalLieDerivation_lie_eq_zero [Fintype σ] (h k : σ → ℚ) :
    ⁅directionalLieDerivation (L := L) h, directionalLieDerivation (L := L) k⁆ = 0 := by
  apply LieDerivation.ext
  intro p
  simp only [LieDerivation.lie_apply, directionalLieDerivation_apply,
    directionalDerivative_commute h k p, sub_self, LieDerivation.zero_apply]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

noncomputable def adaptedShiftDerivation (h : σ → ℚ) :
    LieDerivation ℚ (F.adaptedLieSubalgebra (fun _ : σ => 1))
      (F.adaptedLieSubalgebra (fun _ : σ => 1)) where
  toLinearMap := F.adaptedDirectionalDerivative h
  leibniz' p q := by
    rw [F.adaptedDirectionalDerivative_lie, sub_eq_add_neg, ← lie_skew]
    exact add_comm _ _

@[simp] theorem adaptedShiftDerivation_coe (h : σ → ℚ)
    (p : F.adaptedLieSubalgebra (fun _ : σ => 1)) :
    (F.adaptedShiftDerivation h p : VectorPolynomial σ ℚ L) =
      directionalDerivative h p.val := rfl

noncomputable def adaptedShiftDerivationLinear :
    (σ → ℚ) →ₗ[ℚ] LieDerivation ℚ (F.adaptedLieSubalgebra (fun _ : σ => 1))
      (F.adaptedLieSubalgebra (fun _ : σ => 1)) where
  toFun := F.adaptedShiftDerivation
  map_add' h k := by
    apply LieDerivation.ext
    intro p
    apply Subtype.ext
    exact directionalDerivative_direction_add h k p.val
  map_smul' r h := by
    apply LieDerivation.ext
    intro p
    apply Subtype.ext
    exact directionalDerivative_direction_smul r h p.val

theorem adaptedShiftDerivation_commute (h k : σ → ℚ)
    (p : F.adaptedLieSubalgebra (fun _ : σ => 1)) :
    F.adaptedShiftDerivation h (F.adaptedShiftDerivation k p) =
      F.adaptedShiftDerivation k (F.adaptedShiftDerivation h p) := by
  apply Subtype.ext
  exact directionalDerivative_commute h k p.val

omit [Fintype σ] in
noncomputable def adaptedShiftAction (d : ℕ) :
    RationalTorus.Algebra d →ₗ⁅ℚ⁆
      LieDerivation ℚ (F.adaptedLieSubalgebra (fun _ : Fin d => 1))
        (F.adaptedLieSubalgebra (fun _ : Fin d => 1)) where
  toLinearMap := F.adaptedShiftDerivationLinear
  map_lie' {h k} := by
    apply LieDerivation.ext
    intro p
    rw [RationalTorus.lie_eq_zero]
    change (F.adaptedShiftDerivationLinear (0 : Fin d → ℚ)) p = _
    rw [map_zero, LieDerivation.zero_apply, LieDerivation.lie_apply]
    exact (sub_eq_zero.mpr (F.adaptedShiftDerivation_commute h k p)).symm

omit [Fintype σ] in
@[simp] theorem adaptedShiftAction_coe (d : ℕ) (h : RationalTorus.Algebra d)
    (p : F.adaptedLieSubalgebra (fun _ : Fin d => 1)) :
    (F.adaptedShiftAction d h p : VectorPolynomial (Fin d) ℚ L) =
      directionalDerivative h p.val := rfl

omit [Fintype σ] in

abbrev PolynomialShiftAlgebra (d : ℕ) :=
  LieAlgebra.SemiDirectSum (F.adaptedLieSubalgebra (fun _ : Fin d => 1))
    (RationalTorus.Algebra d) (F.adaptedShiftAction d)

omit [Fintype σ] in
theorem polynomialShift_bracket (d : ℕ) (x y : F.PolynomialShiftAlgebra d) :
    ⁅x, y⁆ = ⟨⁅x.left, y.left⁆ + F.adaptedDirectionalDerivative x.right y.left -
      F.adaptedDirectionalDerivative y.right x.left, 0⟩ := rfl

omit [Fintype σ] in
theorem polynomialShift_direction_bracket (d : ℕ) (h : RationalTorus.Algebra d)
    (p : F.adaptedLieSubalgebra (fun _ : Fin d => 1)) :
    ⁅(⟨0, h⟩ : F.PolynomialShiftAlgebra d), (⟨p, 0⟩ : F.PolynomialShiftAlgebra d)⁆ =
      ⟨F.adaptedDirectionalDerivative h p, 0⟩ := by
  rw [F.polynomialShift_bracket]
  simp only [zero_lie, zero_add, map_zero, sub_zero]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (hω : ∀ i, ω i ≤ s)

include b hF hω in
theorem polynomialShift_finiteDimensional (d : ℕ) :
    FiniteDimensional ℚ (F.PolynomialShiftAlgebra d) := by
  let w : Fin d → ℕ := fun _ => 1
  let : Finite (AdaptedBasisIndex w ω) := adaptedBasisIndex_finite w ω s (by simp [w]) hω
  let : FiniteDimensional ℚ (F.adaptedLieSubalgebra w) :=
    (F.adaptedMonomialBasis b ω hF w).finiteDimensional_of_finite
  let : FiniteDimensional ℚ (RationalTorus.Algebra d) :=
    (RationalTorus.basis d).finiteDimensional_of_finite
  exact FiniteDimensional.of_injective
    (LieAlgebra.SemiDirectSum.toProdl (F.adaptedShiftAction d)).toLinearMap
    (LieAlgebra.SemiDirectSum.toProdl (F.adaptedShiftAction d)).injective

include b hF hω in
theorem polynomialShift_finrank_le (d : ℕ) :
    finrank ℚ (F.PolynomialShiftAlgebra d) ≤
      Fintype.card ι * (s + 1) * (d + 1) ^ s + d := by
  let w : Fin d → ℕ := fun _ => 1
  let : Fintype (AdaptedBasisIndex w ω) :=
    adaptedBasisIndexFintype w ω s (by simp [w]) hω
  let : FiniteDimensional ℚ (F.adaptedLieSubalgebra w) :=
    (F.adaptedMonomialBasis b ω hF w).finiteDimensional_of_finite
  let : FiniteDimensional ℚ (RationalTorus.Algebra d) :=
    (RationalTorus.basis d).finiteDimensional_of_finite
  rw [(LieAlgebra.SemiDirectSum.toProdl (F.adaptedShiftAction d)).finrank_eq,
    Module.finrank_prod, finrank_eq_card_basis (F.adaptedMonomialBasis b ω hF w),
    finrank_eq_card_basis (RationalTorus.basis d), Fintype.card_fin]
  exact Nat.add_le_add_right
    (by simpa only [Fintype.card_fin] using adaptedBasisIndex_card_le w ω s (by simp [w]) hω) d

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

noncomputable def polynomialShiftLayer (d k : ℕ) : Submodule ℚ (F.PolynomialShiftAlgebra d) where
  carrier := {x | x.left.val ∈ F.shiftPolynomialLayer k ∧
    x.right ∈ (RationalTorus.filtration d).layer k}
  zero_mem' := ⟨(F.shiftPolynomialLayer k).zero_mem, Submodule.zero_mem _⟩
  add_mem' hx hy := ⟨(F.shiftPolynomialLayer k).add_mem hx.1 hy.1,
    Submodule.add_mem _ hx.2 hy.2⟩
  smul_mem' c _ hx := ⟨(F.shiftPolynomialLayer k).smul_mem c hx.1,
    Submodule.smul_mem _ c hx.2⟩

theorem polynomialShiftLayer_antitone (d : ℕ) : Antitone (F.polynomialShiftLayer d) := by
  intro i j hij x hx
  exact ⟨F.shiftPolynomialLayer_antitone hij hx.1,
    (RationalTorus.filtration d).antitone hij hx.2⟩

theorem polynomialShiftLayer_one (d : ℕ) : F.polynomialShiftLayer d 1 = ⊤ := by
  apply top_unique
  intro x _
  exact ⟨F.adapted_mem_shiftPolynomialLayer_one x.left,
    by rw [(RationalTorus.filtration d).one_eq_top]; trivial⟩

theorem shift_directionalDerivative_mem (d : ℕ) {i j : ℕ}
    {h : RationalTorus.Algebra d} {p : VectorPolynomial (Fin d) ℚ L}
    (hh : h ∈ (RationalTorus.filtration d).layer i) (hp : p ∈ F.shiftPolynomialLayer j) :
    directionalDerivative h p ∈ F.shiftPolynomialLayer (i + j) := by
  by_cases hi : i ≤ 1
  · exact F.shiftPolynomialLayer_antitone (by omega)
      (F.directionalDerivative_mem_shiftPolynomialLayer h hp)
  · have hz : h = 0 := by
      simpa only [RationalTorus.filtration, hi, ite_false, Submodule.mem_bot] using hh
    rw [hz]
    change directionalDerivative (0 : Fin d → ℚ) p ∈ _
    simp only [directionalDerivative, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
      LinearMap.zero_apply, Submodule.zero_mem]

theorem polynomialShiftLayer_lie (d : ℕ) {i j : ℕ} {x y : F.PolynomialShiftAlgebra d}
    (hx : x ∈ F.polynomialShiftLayer d i) (hy : y ∈ F.polynomialShiftLayer d j) :
    ⁅x, y⁆ ∈ F.polynomialShiftLayer d (i + j) := by
  constructor
  · change ⁅x.left.val, y.left.val⁆ + directionalDerivative x.right y.left.val -
      directionalDerivative y.right x.left.val ∈ F.shiftPolynomialLayer (i + j)
    apply (F.shiftPolynomialLayer (i + j)).sub_mem
    · exact (F.shiftPolynomialLayer (i + j)).add_mem
        (F.shiftPolynomialLayer_lie hx.1 hy.1) (F.shift_directionalDerivative_mem d hx.2 hy.1)
    · simpa only [Nat.add_comm] using F.shift_directionalDerivative_mem d hy.2 hx.1
  · exact Submodule.zero_mem _

theorem polynomialShiftLayer_terminal (d : ℕ) :
    F.polynomialShiftLayer d (max 1 (2 * s) + 1) = ⊥ := by
  apply bot_unique
  intro x hx
  change x = 0
  apply LieAlgebra.SemiDirectSum.ext
  · apply Subtype.ext
    change (x.left : VectorPolynomial (Fin d) ℚ L) = 0
    have h := F.shiftPolynomialLayer_antitone (show 2 * s + 1 ≤ max 1 (2 * s) + 1 by omega) hx.1
    simpa only [F.shiftPolynomialLayer_terminal, Submodule.mem_bot] using h
  · change x.right = 0
    have hi : ¬max 1 (2 * s) + 1 ≤ 1 := by omega
    simpa only [RationalTorus.filtration, hi, ite_false, Submodule.mem_bot] using hx.2

noncomputable def polynomialShiftFiltration (d : ℕ) :
    NilpotentLieFiltration (F.PolynomialShiftAlgebra d) (max 1 (2 * s)) where
  layer := F.polynomialShiftLayer d
  antitone := F.polynomialShiftLayer_antitone d
  one_eq_top := F.polynomialShiftLayer_one d
  lie_mem := F.polynomialShiftLayer_lie d
  terminal := F.polynomialShiftLayer_terminal d

theorem polynomialShift_lowerCentralSeries_eq_bot (d : ℕ) :
    LieModule.lowerCentralSeries ℚ (F.PolynomialShiftAlgebra d)
      (F.PolynomialShiftAlgebra d) (max 1 (2 * s)) = ⊥ :=
  (F.polynomialShiftFiltration d).lowerCentralSeries_eq_bot

abbrev PolynomialShiftGroup (d : ℕ) := (F.polynomialShiftFiltration d).Group

theorem polynomialShiftGroup_nilpotencyClass_le (d : ℕ) :
    _root_.Group.nilpotencyClass (F.PolynomialShiftGroup d) ≤ max 1 (2 * s) :=
  (F.polynomialShiftFiltration d).nilpotencyClass_le

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial

variable {ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

noncomputable def polynomialShiftBasis (t : ℕ) :
    Basis (AdaptedBasisIndex (fun _ : Fin t => 1) ω ⊕ Fin t) ℚ (F.PolynomialShiftAlgebra t) :=
  ((F.adaptedMonomialBasis b ω hF (fun _ : Fin t => 1)).prod (RationalTorus.basis t)).map
    (LieAlgebra.SemiDirectSum.toProdl (F.adaptedShiftAction t)).symm

theorem polynomialShiftBasis_repr_inl (t : ℕ) (x : F.PolynomialShiftAlgebra t)
    (z : AdaptedBasisIndex (fun _ : Fin t => 1) ω) :
    (F.polynomialShiftBasis b ω hF t).repr x (.inl z) =
      b.repr (coefficients x.left.val z.val.1) z.val.2 := by
  change (F.adaptedMonomialBasis b ω hF (fun _ : Fin t => 1)).repr x.left z = _
  exact F.adaptedMonomialBasis_repr b ω hF (fun _ : Fin t => 1) x.left z

theorem polynomialShiftBasis_repr_inr (t : ℕ) (x : F.PolynomialShiftAlgebra t) (i : Fin t) :
    (F.polynomialShiftBasis b ω hF t).repr x (.inr i) = x.right i := by
  change (RationalTorus.basis t).repr x.right i = x.right i
  rfl

theorem polynomialShiftBasis_inl_left (t : ℕ)
    (z : AdaptedBasisIndex (fun _ : Fin t => 1) ω) :
    ((F.polynomialShiftBasis b ω hF t) (.inl z)).left =
      F.adaptedMonomialBasis b ω hF (fun _ : Fin t => 1) z := by
  change (((F.adaptedMonomialBasis b ω hF (fun _ : Fin t => 1)).prod
    (RationalTorus.basis t)) (.inl z)).1 = _
  exact Basis.prod_apply_inl_fst _ _ z

theorem polynomialShiftBasis_inl_right (t : ℕ)
    (z : AdaptedBasisIndex (fun _ : Fin t => 1) ω) :
    ((F.polynomialShiftBasis b ω hF t) (.inl z)).right = 0 := by
  change (((F.adaptedMonomialBasis b ω hF (fun _ : Fin t => 1)).prod
    (RationalTorus.basis t)) (.inl z)).2 = _
  exact Basis.prod_apply_inl_snd _ _ z

theorem polynomialShiftBasis_inr_left (t : ℕ) (i : Fin t) :
    ((F.polynomialShiftBasis b ω hF t) (.inr i)).left = 0 := by
  change (((F.adaptedMonomialBasis b ω hF (fun _ : Fin t => 1)).prod
    (RationalTorus.basis t)) (.inr i)).1 = _
  exact Basis.prod_apply_inr_fst _ _ i

theorem polynomialShiftBasis_inr_right (t : ℕ) (i : Fin t) :
    ((F.polynomialShiftBasis b ω hF t) (.inr i)).right = RationalTorus.basis t i := by
  change (((F.adaptedMonomialBasis b ω hF (fun _ : Fin t => 1)).prod
    (RationalTorus.basis t)) (.inr i)).2 = _
  exact Basis.prod_apply_inr_snd _ _ i

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

open Module VectorPolynomial
open scoped BigOperators

namespace VectorPolynomial

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

theorem coefficients_torusDerivative {t : ℕ} (i : Fin t)
    (p : VectorPolynomial (Fin t) ℚ L) (α : Fin t →₀ ℕ) :
    coefficients (directionalDerivative (RationalTorus.basis t i) p) α =
      (α i + 1 : ℚ) • coefficients p (α + Finsupp.single i 1) := by
  have hdir (j : Fin t) : (RationalTorus.basis t i) j = if i = j then 1 else 0 := by
    rw [← RationalTorus.basis_repr t (RationalTorus.basis t i) j,
      (RationalTorus.basis t).repr_self, Finsupp.single_apply]
  change coefficients (directionalDerivative (fun j : Fin t => (RationalTorus.basis t i) j) p) α = _
  rw [coefficients_directionalDerivative]
  simp_rw [hdir]
  simp

theorem torusDerivative_monomial_height {ι : Type*} (b : Basis ι ℚ L)
    {s t : ℕ} (β : Fin t →₀ ℕ) (hβ : Finsupp.weight (fun _ : Fin t => 1) β ≤ s)
    (i : Fin t) (j : ι) (α : Fin t →₀ ℕ) (k : ι) :
    RationalHeightLE (b.repr (coefficients
      (directionalDerivative (RationalTorus.basis t i) (monomial (R := ℚ) β (b j))) α) k) (s + 1) := by
  classical
  rw [coefficients_torusDerivative, coefficients_monomial]
  by_cases he : β = α + Finsupp.single i 1
  · rw [he, Finsupp.single_eq_same, map_smul, Finsupp.smul_apply, b.repr_self]
    have hi := (Finsupp.le_weight (fun _ : Fin t => 1) (s := i) (by norm_num) β).trans hβ
    rw [he, Finsupp.add_apply, Finsupp.single_eq_same] at hi
    have hn : RationalHeightLE ((α i + 1 : ℕ) : ℚ) (s + 1) := by
      constructor
      · simpa only [Rat.num_natCast, Int.natAbs_natCast] using hi.trans (Nat.le_succ s)
      · simp only [Rat.den_natCast]
        omega
    by_cases hj : j = k
    · subst k
      simpa only [Finsupp.single_eq_same, smul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one] using hn
    · rw [Finsupp.single_eq_of_ne (Ne.symm hj), smul_zero]
      exact rationalHeightLE_zero (by omega)
  · rw [Finsupp.single_eq_of_ne (Ne.symm he), smul_zero, map_zero, Finsupp.zero_apply]
    exact rationalHeightLE_zero (by omega)

end VectorPolynomial

namespace NilpotentLieFiltration

variable {ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem polynomialShiftBasis_inl (t : ℕ) (i : AdaptedBasisIndex (fun _ : Fin t => 1) ω) :
    F.polynomialShiftBasis b ω hF t (.inl i) =
      LieAlgebra.SemiDirectSum.inl (F.adaptedShiftAction t)
        (F.adaptedMonomialBasis b ω hF (fun _ : Fin t => 1) i) := by
  apply LieAlgebra.SemiDirectSum.ext
  · exact F.polynomialShiftBasis_inl_left b ω hF t i
  · exact F.polynomialShiftBasis_inl_right b ω hF t i

theorem polynomialShiftBasis_inr (t : ℕ) (i : Fin t) :
    F.polynomialShiftBasis b ω hF t (.inr i) =
      LieAlgebra.SemiDirectSum.inr (F.adaptedShiftAction t) (RationalTorus.basis t i) := by
  apply LieAlgebra.SemiDirectSum.ext
  · exact F.polynomialShiftBasis_inr_left b ω hF t i
  · exact F.polynomialShiftBasis_inr_right b ω hF t i

theorem polynomialShiftBasis_mixed_height (hω : ∀ i, ω i ≤ s) (t : ℕ) (i : Fin t)
    (j : AdaptedBasisIndex (fun _ : Fin t => 1) ω)
    (k : AdaptedBasisIndex (fun _ : Fin t => 1) ω ⊕ Fin t) :
    RationalHeightLE ((F.polynomialShiftBasis b ω hF t).repr
      ⁅F.polynomialShiftBasis b ω hF t (.inr i), F.polynomialShiftBasis b ω hF t (.inl j)⁆ k) (s + 1) := by
  rw [F.polynomialShiftBasis_inr, F.polynomialShiftBasis_inl]
  rw [LieAlgebra.SemiDirectSum.inr_eq_mk, LieAlgebra.SemiDirectSum.inl_eq_mk,
    F.polynomialShift_direction_bracket]
  rcases k with k | k
  · rw [F.polynomialShiftBasis_repr_inl]
    change RationalHeightLE (b.repr (coefficients
      (directionalDerivative (RationalTorus.basis t i)
        (F.adaptedMonomialBasis b ω hF (fun _ : Fin t => 1) j).val) k.val.1) k.val.2) _
    rw [F.adaptedMonomialBasis_coe]
    exact torusDerivative_monomial_height b j.val.1 (j.property.trans (hω j.val.2)) i j.val.2 k.val.1 k.val.2
  · rw [F.polynomialShiftBasis_repr_inr]
    exact rationalHeightLE_zero (by omega)

theorem polynomialShiftBasis_structure_height (hω : ∀ i, ω i ≤ s) {H : ℕ} (hH : 1 ≤ H)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants b i j k) H) (t : ℕ)
    (i j k : AdaptedBasisIndex (fun _ : Fin t => 1) ω ⊕ Fin t) :
    RationalHeightLE (lieStructureConstants (F.polynomialShiftBasis b ω hF t) i j k) (max H (s + 1)) := by
  change RationalHeightLE ((F.polynomialShiftBasis b ω hF t).repr
    ⁅F.polynomialShiftBasis b ω hF t i, F.polynomialShiftBasis b ω hF t j⁆ k) _
  rcases i with i | i <;> rcases j with j | j
  · rw [F.polynomialShiftBasis_inl, F.polynomialShiftBasis_inl,
      ← (LieAlgebra.SemiDirectSum.inl (F.adaptedShiftAction t)).map_lie]
    rcases k with k | k
    · rw [F.polynomialShiftBasis_repr_inl]
      simp only [LieAlgebra.SemiDirectSum.inl_eq_mk]
      simpa only [F.adaptedMonomialBasis_repr] using
        (F.adaptedMonomialBasis_bracket_height b ω hF (fun _ : Fin t => 1) hH hc i j k).mono
          (Nat.le_max_left H (s + 1))
    · rw [F.polynomialShiftBasis_repr_inr]
      exact rationalHeightLE_zero (hH.trans (Nat.le_max_left _ _))
  · rw [← lie_skew, map_neg, Finsupp.neg_apply]
    exact ((F.polynomialShiftBasis_mixed_height b ω hF hω t j i k).mono (Nat.le_max_right _ _)).neg
  · exact (F.polynomialShiftBasis_mixed_height b ω hF hω t i j k).mono (Nat.le_max_right _ _)
  · rw [F.polynomialShiftBasis_inr, F.polynomialShiftBasis_inr,
      ← (LieAlgebra.SemiDirectSum.inr (F.adaptedShiftAction t)).map_lie,
      RationalTorus.lie_eq_zero, map_zero, map_zero, Finsupp.zero_apply]
    exact rationalHeightLE_zero (hH.trans (Nat.le_max_left _ _))

end NilpotentLieFiltration
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.MultidegreeBasisConstruction
noncomputable section
namespace OAI

section

namespace Erdos3.MultidegreeLieFiltration

open Module
open scoped BigOperators

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)
  (b : ∀ a, Basis (Fin (finrank ℚ (F.layer a))) ℚ (F.layer a))

theorem ordinaryLayer_eq_span_multidegree_bases (n : ℕ) :
    F.ordinary.layer n = Submodule.span ℚ
      (Set.range (fun z : Σ a : {a : σ → ℕ // n ≤ ∑ i, a i},
          Fin (finrank ℚ (F.layer a.val)) => ((b z.1.val) z.2).val)) := by
  rw [F.degree_eq]
  apply le_antisymm
  · apply iSup_le
    intro a
    apply iSup_le
    intro ha
    rw [← span_submodule_basis (F.layer a) (b a)]
    apply Submodule.span_le.mpr
    rintro x ⟨j, rfl⟩
    exact Submodule.subset_span ⟨⟨⟨a, ha⟩, j⟩, rfl⟩
  · apply Submodule.span_le.mpr
    rintro x ⟨⟨a, j⟩, rfl⟩
    have hle : F.layer a.val ≤ ⨆ (u : σ → ℕ) (_hu : n ≤ ∑ i, u i), F.layer u :=
      le_iSup_of_le a.val (le_iSup_of_le a.property le_rfl)
    exact hle ((b a.val) j).property

theorem exists_bounded_ordinaryLayer_basis {ι : Type*} [Fintype ι]
    (e : Basis ι ℚ L) {H : ℕ}
    (hb : ∀ a i j, RationalHeightLE (e.repr ((b a) i).val j) H) (n : ℕ) :
    ∃ c : Basis (Fin (finrank ℚ (F.ordinary.layer n))) ℚ (F.ordinary.layer n),
      ∀ i j, RationalHeightLE (e.repr (c i).val j) H := by
  apply exists_bounded_submodule_basis_from_spanning e (F.ordinary.layer n)
    (fun z : Σ a : {a : σ → ℕ // n ≤ ∑ i, a i},
      Fin (finrank ℚ (F.layer a.val)) => ((b z.1.val) z.2).val)
    (F.ordinaryLayer_eq_span_multidegree_bases b n).symm
  exact fun z j => hb z.1.val z.2 j

end Erdos3.MultidegreeLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CoefficientTensorApproximation
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem norm_prod_sub_prod_le_sum_error {I : Type*} (S : Finset I) (f g : I → ℂ)
    {B : ℝ} (hB : 1 ≤ B) (hf : ∀ i ∈ S, ‖f i‖ ≤ B) (hg : ∀ i ∈ S, ‖g i‖ ≤ B) :
    ‖(∏ i ∈ S, f i) - ∏ i ∈ S, g i‖ ≤ B ^ S.card * ∑ i ∈ S, ‖f i - g i‖ := by
  classical
  revert hf hg
  induction S using Finset.induction_on with
  | empty => intro _ _; simp
  | @insert i S hi ih =>
    intro hf hg
    have hrec := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      (fun j hj => hg j (Finset.mem_insert_of_mem hj))
    have hprod : ‖∏ j ∈ S, g j‖ ≤ B ^ S.card := by
      rw [norm_prod]
      calc
        _ ≤ ∏ _j ∈ S, B := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
          (fun j hj => hg j (Finset.mem_insert_of_mem hj))
        _ = _ := by simp
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      Finset.sum_insert hi]
    calc
      _ = ‖f i * ((∏ j ∈ S, f j) - ∏ j ∈ S, g j) +
          (f i - g i) * ∏ j ∈ S, g j‖ := by congr 1; ring
      _ ≤ ‖f i‖ * ‖(∏ j ∈ S, f j) - ∏ j ∈ S, g j‖ +
          ‖f i - g i‖ * ‖∏ j ∈ S, g j‖ := by
        simpa only [norm_mul] using norm_add_le
          (f i * ((∏ j ∈ S, f j) - ∏ j ∈ S, g j)) ((f i - g i) * ∏ j ∈ S, g j)
      _ ≤ B * (B ^ S.card * ∑ j ∈ S, ‖f j - g j‖) + ‖f i - g i‖ * B ^ S.card :=
        add_le_add (mul_le_mul (hf i (Finset.mem_insert_self _ _)) hrec
          (norm_nonneg _) (zero_le_one.trans hB))
          (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))
      _ = B ^ (S.card + 1) * (∑ j ∈ S, ‖f j - g j‖) + ‖f i - g i‖ * B ^ S.card := by
        rw [pow_succ]
        ring
      _ ≤ B ^ (S.card + 1) * (∑ j ∈ S, ‖f j - g j‖) + ‖f i - g i‖ * B ^ (S.card + 1) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hB (Nat.le_succ _)) (norm_nonneg _))
      _ = _ := by ring

theorem mean_prod_error_le {I X : Type*} [Fintype I] [Fintype X]
    (f g : I → X → ℂ) {B ε : ℝ} (hB : 1 ≤ B)
    (hf : ∀ i x, ‖f i x‖ ≤ B) (hg : ∀ i x, ‖g i x‖ ≤ B)
    (herr : ∀ i, (𝔼 x, ‖f i x - g i x‖) ≤ ε) :
    (𝔼 x, ‖(∏ i, f i x) - ∏ i, g i x‖) ≤ B ^ Fintype.card I * ((Fintype.card I : ℝ) * ε) := by
  calc
    _ ≤ 𝔼 x, B ^ Fintype.card I * ∑ i, ‖f i x - g i x‖ :=
      Finset.expect_le_expect (fun x _ => by
        simpa only [Finset.card_univ] using norm_prod_sub_prod_le_sum_error Finset.univ
          (fun i => f i x) (fun i => g i x) hB (fun i _ => hf i x) (fun i _ => hg i x))
    _ = B ^ Fintype.card I * ∑ i, 𝔼 x, ‖f i x - g i x‖ := by
      rw [← Finset.mul_expect, Finset.expect_sum_comm]
    _ ≤ B ^ Fintype.card I * ∑ _ : I, ε :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => herr i))
        (pow_nonneg (zero_le_one.trans hB) _)
    _ = _ := by simp

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

theorem coefficientProductDensity_fourier_approximation {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    {F : CoefficientSlot K m → Type*} [∀ s, Fintype (F s)]
    (f : ∀ s : CoefficientSlot K m, SubspaceArrayTorus Unit (U s.1) → ℝ)
    (frequency : ∀ s : CoefficientSlot K m, F s → J s.1 → ℤ) (c : ∀ s, F s → ℂ)
    {B η : ℝ} (hB : 1 ≤ B)
    (hf : ∀ s x, 0 ≤ f s x ∧ f s x ≤ B)
    (hc : ∀ s, (∑ a, ‖c s a‖) ≤ B)
    (happrox : ∀ s x, ‖(f s x : ℂ) - ∑ a, c s a *
      subspaceArrayCharacter (U s.1) (fun _ t => frequency s a t) x‖ ≤ η)
    (x : CoefficientTorus (K := K) U) :
    ‖(coefficientProductDensity U f x : ℂ) -
      coefficientTorusFourierSum U
        (fun a : ∀ s, F s => coefficientSlotFrequency (fun s => frequency s (a s)))
        (fun a => ∏ s, c s (a s)) x‖ ≤
      B ^ Fintype.card (CoefficientSlot K m) * ((Fintype.card (CoefficientSlot K m) : ℝ) * η) := by
  let g : ∀ s : CoefficientSlot K m, SubspaceArrayTorus Unit (U s.1) → ℂ := fun s y =>
    ∑ a, c s a * subspaceArrayCharacter (U s.1) (fun _ t => frequency s a t) y
  have hg (s : CoefficientSlot K m) (y : SubspaceArrayTorus Unit (U s.1)) : ‖g s y‖ ≤ B := by
    apply (norm_sum_le _ _).trans
    calc
      _ = ∑ a, ‖c s a‖ := by
        apply Finset.sum_congr rfl
        intro a _
        exact (norm_mul _ _).trans ((congrArg (fun t => ‖c s a‖ * t)
          (subspaceArrayCharacter_norm (U s.1) (Matrix.of (fun (_ : Unit) t => frequency s a t)) y)).trans
            (mul_one _))
      _ ≤ B := hc s
  have hf' (s : CoefficientSlot K m) : ‖(f s (coefficientCoordinateTorus U x s) : ℂ)‖ ≤ B := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf s _).1] using (hf s _).2
  rw [← coefficientTensorFourier_eq]
  simp only [coefficientProductDensity, Complex.ofReal_prod]
  apply (norm_prod_sub_prod_le_sum_error Finset.univ
    (fun s => (f s (coefficientCoordinateTorus U x s) : ℂ))
    (fun s => g s (coefficientCoordinateTorus U x s)) hB
    (fun s _ => hf' s) (fun s _ => hg s _)).trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (zero_le_one.trans hB) _)
  calc
    _ ≤ ∑ _s : CoefficientSlot K m, η := Finset.sum_le_sum (fun s _ => happrox s _)
    _ = _ := by simp

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.MajorTranslationIntegerEvaluation
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial

variable {U B : Type*} [Fintype B]

theorem majorTranslationPolynomialOrbit_integerEval
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (F : MvPolynomial (U ⊕ B) ℝ)
    (hF : F ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
    (A : B → MvPolynomial U ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i)
    (x : U → ℤ) :
    bchRealTranslationHom w d hwd
      ((weightedFiltration w d hwd).realification.polynomialOrbitEval
        (fun _ : U => 1) x (majorTranslationPolynomialOrbit w d hw hwd F hF A hA)) =
      algebraicMajorSymbol F (specializeMajorParameters (RingHom.id ℝ) F 0) A
        (fun i => (x i : ℝ)) := by
  rw [← NilpotentLieFiltration.polynomialOrbitRealEval_integer]
  exact majorTranslationPolynomialOrbit_realEval w d hw hwd F hF A hA _

end Erdos3.PolynomialTranslationLie

end

end OAI
end

