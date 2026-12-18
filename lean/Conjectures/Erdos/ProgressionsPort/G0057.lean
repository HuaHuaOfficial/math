import Conjectures.Erdos.ProgressionsPort.G0052
import Conjectures.Erdos.ProgressionsPort.G0053

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Probability.CoefficientProductLaw
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical

noncomputable def coefficientProductDensity {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ))
    (f : ∀ s : CoefficientSlot K m, SubspaceArrayTorus Unit (U s.1) → ℝ)
    (x : CoefficientTorus (K := K) U) : ℝ := ∏ s, f s (coefficientCoordinateTorus U x s)

theorem coefficientProductDensity_nonneg {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ))
    (f : ∀ s : CoefficientSlot K m, SubspaceArrayTorus Unit (U s.1) → ℝ)
    (hf : ∀ s x, 0 ≤ f s x) (x : CoefficientTorus (K := K) U) :
    0 ≤ coefficientProductDensity U f x := Finset.prod_nonneg (fun s _ => hf s _)

theorem coefficientProductDensity_bound {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ))
    (f : ∀ s : CoefficientSlot K m, SubspaceArrayTorus Unit (U s.1) → ℝ)
    (B : CoefficientSlot K m → ℝ) (hf : ∀ s x, 0 ≤ f s x) (hB : ∀ s x, f s x ≤ B s)
    (x : CoefficientTorus (K := K) U) : coefficientProductDensity U f x ≤ ∏ s, B s :=
  Finset.prod_le_prod₀ (fun s _ => hf s _) (fun s _ => hB s _)

theorem coefficientProductDensity_ne_zero_factors {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ))
    (f : ∀ s : CoefficientSlot K m, SubspaceArrayTorus Unit (U s.1) → ℝ)
    {x : CoefficientTorus (K := K) U} (hx : coefficientProductDensity U f x ≠ 0)
    (s : CoefficientSlot K m) : f s (coefficientCoordinateTorus U x s) ≠ 0 :=
  (Finset.prod_ne_zero_iff.mp hx) s (Finset.mem_univ s)

theorem coefficientProductDensity_probability {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := K) U)]
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    [∀ s : CoefficientSlot K m, MeasurableSpace (SubspaceArrayTorus Unit (U s.1))]
    [∀ s : CoefficientSlot K m, BorelSpace (SubspaceArrayTorus Unit (U s.1))]
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ s : CoefficientSlot K m, Measure (SubspaceArrayTorus Unit (U s.1)))
    [∀ s, (ν s).IsAddLeftInvariant] [∀ s, IsProbabilityMeasure (ν s)]
    (f : ∀ s : CoefficientSlot K m, SubspaceArrayTorus Unit (U s.1) → ℝ)
    (hf : ∀ s, Integrable (f s) (ν s)) (hf0 : ∀ s x, 0 ≤ f s x)
    (hmass : ∀ s, (∫ x, f s x ∂ν s) = 1) :
    Integrable (coefficientProductDensity U f) μ ∧
      (∀ x, 0 ≤ coefficientProductDensity U f x) ∧
      (∫ x, coefficientProductDensity U f x ∂μ) = 1 := by
  let g : CoefficientCoordinateTori (K := K) U → ℝ := fun y => ∏ s, f s (y s)
  have hg : Integrable g (Measure.pi ν) := Integrable.fintype_prod_dep hf
  have hp := coefficientCoordinateTorus_measurePreserving U μ ν
  refine ⟨hp.integrable_comp_of_integrable hg, coefficientProductDensity_nonneg U f hf0, ?_⟩
  have hg' : AEStronglyMeasurable g (Measure.map (coefficientCoordinateTorus U) μ) := by
    simpa only [hp.map_eq] using hg.aestronglyMeasurable
  calc
    (∫ x, coefficientProductDensity U f x ∂μ) = ∫ y, g y ∂Measure.pi ν := by
      simpa only [hp.map_eq, g, coefficientProductDensity] using
        (integral_map hp.measurable.aemeasurable hg').symm
    _ = ∏ s, ∫ x, f s x ∂ν s := integral_fintype_prod_eq_prod f
    _ = 1 := by simp only [hmass, Finset.prod_const_one]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators

theorem coefficientProductDensity_coordinate_law {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := K) U)]
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    [∀ s : CoefficientSlot K m, MeasurableSpace (SubspaceArrayTorus Unit (U s.1))]
    [∀ s : CoefficientSlot K m, BorelSpace (SubspaceArrayTorus Unit (U s.1))]
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ s : CoefficientSlot K m, Measure (SubspaceArrayTorus Unit (U s.1)))
    [∀ s, (ν s).IsAddLeftInvariant] [∀ s, IsProbabilityMeasure (ν s)]
    (f : ∀ s : CoefficientSlot K m, SubspaceArrayTorus Unit (U s.1) → ℝ)
    (hf : ∀ s, Measurable (f s)) (hfi : ∀ s, Integrable (f s) (ν s))
    (hf0 : ∀ s x, 0 ≤ f s x) :
    (realDensityMeasure μ (coefficientProductDensity U f)).map (coefficientCoordinateTorus U) =
      Measure.pi (fun s => realDensityMeasure (ν s) (f s)) := by
  let _ : ∀ s, SigmaFinite (ν s) := fun s => inferInstance
  let D : CoefficientCoordinateTori (K := K) U → ℝ := fun x => ∏ s, f s (x s)
  have hD : Measurable D := Finset.measurable_prod _ (fun s _ => (hf s).comp (measurable_pi_apply s))
  have hDi : Integrable D (Measure.pi ν) := Integrable.fintype_prod_dep hfi
  have hD0 (x) : 0 ≤ D x := Finset.prod_nonneg (fun s _ => hf0 s _)
  have hp := coefficientCoordinateTorus_measurePreserving U μ ν
  have ht := measurePreserving_realDensity_map μ (Measure.pi ν) (coefficientCoordinateTorus U)
    hp D hD hDi hD0
  have he : Measure.pi (fun s => realDensityMeasure (ν s) (f s)) = realDensityMeasure (Measure.pi ν) D :=
    realDensityMeasure_pi ν f hfi hf0
  exact ht.trans he.symm

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.WeightedTranslationBaseGrading
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial
variable {σ τ : Type*} [Fintype σ] [Fintype τ]

noncomputable def baseLinear : PolynomialTranslationLie σ →ₗ[ℚ] (σ → ℚ) where
  toFun x := x.base
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def baseRange (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) :
    LieSubalgebra ℚ (PolynomialTranslationLie σ) :=
  { A.range.comap baseLinear with
    lie_mem' := by
      intro x y _ _
      change (0 : σ → ℚ) ∈ A.range
      exact Submodule.zero_mem _ }

omit [Fintype τ] in
@[simp] theorem mem_baseRange (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ))
    (x : PolynomialTranslationLie σ) : x ∈ baseRange A ↔ x.base ∈ A.range := Iff.rfl

noncomputable def baseRangeBase (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) :
    baseRange A →ₗ[ℚ] A.range where
  toFun x := ⟨x.val.base, x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def projectedBaseCoordinates (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ))
    (hA : Function.Injective A) : baseRange A →ₗ[ℚ] (τ → ℚ) :=
  (LinearEquiv.ofInjective A hA).symm.toLinearMap.comp (baseRangeBase A)

omit [Fintype τ] in
@[simp] theorem apply_projectedBaseCoordinates (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ))
    (hA : Function.Injective A) (x : baseRange A) :
    A (projectedBaseCoordinates A hA x) = x.val.base := by
  exact congrArg Subtype.val ((LinearEquiv.ofInjective A hA).apply_symm_apply
    ⟨x.val.base, x.property⟩)

noncomputable def projectedRestriction (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ))
    (hA : Function.Injective A) : baseRange A →ₗ⁅ℚ⁆ PolynomialTranslationLie τ where
  toFun x := ⟨projectedBaseCoordinates A hA x, polynomialLinearRestriction A x.val.polynomial⟩
  map_add' x y := by
    apply PolynomialTranslationLie.ext
    · exact map_add _ _ _
    · exact map_add _ _ _
  map_smul' r x := by
    apply PolynomialTranslationLie.ext
    · exact map_smul _ _ _
    · exact map_smul _ _ _
  map_lie' := by
    intro x y
    apply PolynomialTranslationLie.ext
    · apply hA
      rw [apply_projectedBaseCoordinates]
      change (0 : σ → ℚ) = A 0
      exact (map_zero A).symm
    · change polynomialLinearRestriction A (scalarDirectionalDerivative x.val.base y.val.polynomial -
        scalarDirectionalDerivative y.val.base x.val.polynomial) =
        scalarDirectionalDerivative (projectedBaseCoordinates A hA x)
          (polynomialLinearRestriction A y.val.polynomial) -
        scalarDirectionalDerivative (projectedBaseCoordinates A hA y)
          (polynomialLinearRestriction A x.val.polynomial)
      rw [map_sub, scalarDirectionalDerivative_linearRestriction,
        scalarDirectionalDerivative_linearRestriction,
        apply_projectedBaseCoordinates, apply_projectedBaseCoordinates]

@[simp] theorem projectedRestriction_base (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ))
    (hA : Function.Injective A) (x : baseRange A) :
    (projectedRestriction A hA x).base = projectedBaseCoordinates A hA x := rfl

@[simp] theorem projectedRestriction_polynomial (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ))
    (hA : Function.Injective A) (x : baseRange A) :
    (projectedRestriction A hA x).polynomial = polynomialLinearRestriction A x.val.polynomial := rfl

theorem projectedRestriction_base_surjective
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (hA : Function.Injective A)
    (U : LieSubalgebra ℚ (baseRange A))
    (hbase : ∀ z : τ → ℚ, ∃ x ∈ U, x.val.base = A z) :
    ∀ z : τ → ℚ, ∃ x ∈ U.map (projectedRestriction A hA), x.base = z := by
  intro z
  obtain ⟨x,hx,hxz⟩ := hbase z
  refine ⟨projectedRestriction A hA x, ⟨x,hx,rfl⟩, ?_⟩
  apply hA
  rw [projectedRestriction_base, apply_projectedBaseCoordinates, hxz]

theorem projectedRestriction_eq_zero_iff
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (hA : Function.Injective A) (x : baseRange A) :
    projectedRestriction A hA x = 0 ↔
      x.val.base = 0 ∧ polynomialLinearRestriction A x.val.polynomial = 0 := by
  constructor
  · intro hx
    have hb : projectedBaseCoordinates A hA x = 0 := congrArg PolynomialTranslationLie.base hx
    refine ⟨?_, congrArg PolynomialTranslationLie.polynomial hx⟩
    rw [← apply_projectedBaseCoordinates A hA x, hb, map_zero]
  · rintro ⟨hb,hp⟩
    apply PolynomialTranslationLie.ext
    · apply hA
      rw [projectedRestriction_base, apply_projectedBaseCoordinates, hb, base_zero, map_zero]
    · exact hp

theorem eval_projectedRestriction
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (hA : Function.Injective A)
    (x : baseRange A) (z : τ → ℚ) :
    eval z (projectedRestriction A hA x).polynomial = eval (A z) x.val.polynomial :=
  eval_polynomialLinearRestriction A z x.val.polynomial

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial

variable {σ τ : Type*} [Fintype σ] [Fintype τ] [DecidableEq τ]

theorem projectedRestriction_mem_weightedLayer
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (hA : Function.Injective A)
    (v : τ → ℕ) (w : σ → ℕ)
    (hweight : ∀ j i, v j ≠ w i → A (Pi.single j 1) i = 0)
    (d j : ℕ) (x : baseRange A) (hx : x.val ∈ weightedLayer w d j) :
    projectedRestriction A hA x ∈ weightedLayer v d j := by
  constructor
  · apply linearMap_reflects_weighted_base_layer A v w hweight hA j
    rw [projectedRestriction_base, apply_projectedBaseCoordinates]
    exact hx.1
  · exact polynomialLinearRestriction_mem_weightedSupportDrop A v w hweight hx.2

theorem projectedRestriction_mem_weightedSubalgebra
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (hA : Function.Injective A)
    (v : τ → ℕ) (w : σ → ℕ)
    (hweight : ∀ j i, v j ≠ w i → A (Pi.single j 1) i = 0)
    (d : ℕ) (x : baseRange A) (hx : x.val ∈ weightedSubalgebra w d) :
    projectedRestriction A hA x ∈ weightedSubalgebra v d :=
  projectedRestriction_mem_weightedLayer A hA v w hweight d 1 x hx

theorem weightedBasis_projection_mem_baseRange
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (v : τ → ℕ) (w : σ → ℕ)
    (hweight : ∀ j i, v j ≠ w i → A (Pi.single j 1) i = 0)
    (d j : ℕ) (hw : ∀ i, 0 < w i) (x : weightedSubalgebra w d)
    (hx : x.val ∈ baseRange A) :
    (basisGradeProjection (weightedBasis w d hw) (weightedBasisGrade w d) j x).val ∈
      baseRange A := by
  obtain ⟨z, hz⟩ := hx
  refine ⟨fun k => if v k = j then z k else 0, ?_⟩
  rw [linearMap_coordinateGradeProjection A v w hweight, hz]
  funext i
  exact (weightedBasis_projection_base w d j hw x i).symm

theorem projectedBaseCoordinates_basisGradeProjection
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (hA : Function.Injective A)
    (v : τ → ℕ) (w : σ → ℕ)
    (hweight : ∀ j i, v j ≠ w i → A (Pi.single j 1) i = 0)
    (d j : ℕ) (hw : ∀ i, 0 < w i) (x : weightedSubalgebra w d)
    (hx : x.val ∈ baseRange A) :
    projectedBaseCoordinates A hA
      ⟨(basisGradeProjection (weightedBasis w d hw) (weightedBasisGrade w d) j x).val,
        weightedBasis_projection_mem_baseRange A v w hweight d j hw x hx⟩ =
      fun k => if v k = j then projectedBaseCoordinates A hA ⟨x.val, hx⟩ k else 0 := by
  apply hA
  rw [apply_projectedBaseCoordinates, linearMap_coordinateGradeProjection A v w hweight,
    apply_projectedBaseCoordinates]
  funext i
  exact weightedBasis_projection_base w d j hw x i

theorem projectedRestriction_basisGradeProjection
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (hA : Function.Injective A)
    (v : τ → ℕ) (w : σ → ℕ)
    (hweight : ∀ j i, v j ≠ w i → A (Pi.single j 1) i = 0)
    (d j : ℕ) (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i)
    (hwd : ∀ i, w i ≤ d) (hvd : ∀ i, v i ≤ d)
    (x : weightedSubalgebra w d) (hx : x.val ∈ baseRange A) :
    projectedRestriction A hA
      ⟨(basisGradeProjection (weightedBasis w d hw) (weightedBasisGrade w d) j x).val,
        weightedBasis_projection_mem_baseRange A v w hweight d j hw x hx⟩ =
      (basisGradeProjection (weightedBasis v d hv) (weightedBasisGrade v d) j
        ⟨projectedRestriction A hA ⟨x.val, hx⟩,
          projectedRestriction_mem_weightedSubalgebra A hA v w hweight d
            ⟨x.val, hx⟩ x.property⟩).val := by
  apply PolynomialTranslationLie.ext
  · rw [projectedRestriction_base,
      projectedBaseCoordinates_basisGradeProjection A hA v w hweight d j hw x hx]
    funext i
    symm
    exact weightedBasis_projection_base v d j hv _ i
  · rw [projectedRestriction_polynomial]
    dsimp only
    by_cases hj : j ≤ d
    · rw [weightedBasis_projection_polynomial_eq_component w d j hw hj,
        weightedBasis_projection_polynomial_eq_component v d j hv hj,
        polynomialLinearRestriction_weightedHomogeneousComponent A v w hweight]
      rfl
    · rw [weightedBasis_projection_eq_zero_of_lt w d j hw hwd (by omega),
        weightedBasis_projection_eq_zero_of_lt v d j hv hvd (by omega)]
      exact map_zero _

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie

open Module
open scoped TensorProduct

variable {B : Type*} [Fintype B]

theorem weightedTranslationBase_projection
    (w : B → ℕ) (d j : ℕ) (hw : ∀ i, 0 < w i)
    (x : weightedSubalgebra w d) :
    (baseLinear.comp (weightedSubalgebra w d).subtype)
        (basisGradeProjection (weightedBasis w d hw) (weightedBasisGrade w d) j x) =
      basisGradeProjection (Pi.basisFun ℚ B) w j x.val.base := by
  funext i
  have h := basisGradeProjection_repr (Pi.basisFun ℚ B) w j x.val.base i
  simp only [Pi.basisFun_repr] at h
  change (basisGradeProjection (weightedBasis w d hw) (weightedBasisGrade w d) j x).val.base i = _
  rw [weightedBasis_projection_base]
  exact h.symm

theorem weightedTranslationBase_image_graded
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
    (U : Submodule ℚ (weightedSubalgebra w d))
    (hU : BasisGradedSubmodule (weightedBasis w d hw) (weightedBasisGrade w d) U) :
    BasisGradedSubmodule (Pi.basisFun ℚ B) w
      (U.map (baseLinear.comp (weightedSubalgebra w d).subtype)) := by
  intro j y hy
  obtain ⟨x, hx, rfl⟩ := hy
  refine ⟨basisGradeProjection (weightedBasis w d hw) (weightedBasisGrade w d) j x,
    hU j x hx, ?_⟩
  exact weightedTranslationBase_projection w d j hw x

theorem weightedTranslationBase_mask_mem
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
    (U : Submodule ℚ (weightedSubalgebra w d))
    (hU : BasisGradedSubmodule (weightedBasis w d hw) (weightedBasisGrade w d) U)
    (j : ℕ) (x : B → ℚ)
    (hx : x ∈ U.map (baseLinear.comp (weightedSubalgebra w d).subtype)) :
    (fun i => if w i = j then x i else 0) ∈
      U.map (baseLinear.comp (weightedSubalgebra w d).subtype) := by
  have h := weightedTranslationBase_image_graded w d hw U hU j x hx
  have he : basisGradeProjection (Pi.basisFun ℚ B) w j x =
      (fun i => if w i = j then x i else 0) := by
    funext i
    simpa only [Pi.basisFun_repr] using
      basisGradeProjection_repr (Pi.basisFun ℚ B) w j x i
  rwa [he] at h

theorem weightedTranslationBase_real_image_graded
    {J : Type*} (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
    (U : Submodule ℚ (weightedSubalgebra w d))
    (hU : BasisGradedSubmodule (weightedBasis w d hw) (weightedBasisGrade w d) U)
    (g : J → weightedSubalgebra w d) (hg : Submodule.span ℚ (Set.range g) = U) :
    BasisGradedSubmodule (Pi.basisFun ℝ B) w
      ((U.baseChange ℝ).map
        (realifyCoordinateMap (baseLinear.comp (weightedSubalgebra w d).subtype))) := by
  let ℓ := baseLinear.comp (weightedSubalgebra w d).subtype
  rw [realifyCoordinateMap_image_eq_span U g hg ℓ]
  intro j z hz
  let K := Submodule.span ℝ (Set.range (fun a i => ((g a).val.base i : ℝ)))
  change basisGradeProjection (Pi.basisFun ℝ B) w j z ∈ K
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, rfl⟩ := hz
    have hga : g a ∈ U := by rw [← hg]; exact Submodule.subset_span ⟨a, rfl⟩
    have hproj := hU j (g a) hga
    have ht := Submodule.tmul_mem_baseChange_of_mem (1 : ℝ) hproj
    have hm := realifyCoordinateMap_mem_span U g hg ℓ ht
    change _ ∈ K at hm
    convert hm using 1
    funext i
    have hp := basisGradeProjection_repr (Pi.basisFun ℝ B) w j
      (fun i => ((g a).val.base i : ℝ)) i
    simp only [Pi.basisFun_repr] at hp
    change (basisGradeProjection (Pi.basisFun ℝ B) w j
      (fun i => ((g a).val.base i : ℝ))) i = _
    rw [hp, realifyCoordinateMap_tmul, one_mul]
    change (if w i = j then ((g a).val.base i : ℝ) else 0) =
      ((basisGradeProjection (weightedBasis w d hw) (weightedBasisGrade w d) j (g a)).val.base i : ℝ)
    rw [weightedBasis_projection_base]
    split_ifs <;> simp
  | zero => simpa only [map_zero] using K.zero_mem
  | add x y hx hy hxp hyp =>
    rw [map_add]
    exact K.add_mem hxp hyp
  | smul c x hx hxp =>
    rw [map_smul]
    exact K.smul_mem c hxp

end Erdos3.PolynomialTranslationLie

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RankQuotientHeightBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

variable {ι κ V : Type*} [AddCommGroup V] [Module ℚ V] [Fintype ι] [Fintype κ]

theorem exists_bounded_submodule_quotient_basis (b : Basis ι ℚ V) (U : Submodule ℚ V)
    (v : κ → V) (hspan : Submodule.span ℚ (Set.range v) = U)
    {H : ℕ} (hH : 1 ≤ H) (hv : ∀ j i, RationalHeightLE (b.repr (v j) i) H) :
    ∃ t : ℕ, t ≤ Fintype.card κ ∧ ∃ d : ℕ, d ≤ Fintype.card ι ∧
      ∃ f : Basis (Fin d) ℚ (V ⧸ U),
        ∀ i j, RationalHeightLE (f.repr (U.mkQ (b j)) i) (rationalKernelHeight t H) := by
  classical
  let A : Matrix ι κ ℚ := fun i j => b.repr (v j) i
  have hA : LinearMap.range A.mulVecLin = U.map b.equivFun.toLinearMap := by
    rw [Matrix.range_mulVecLin, ← hspan, Submodule.map_span, ← Set.range_comp]
    rfl
  obtain ⟨t, ht, d, hd, D, hsurj, hker, hD⟩ :=
    exists_bounded_image_equations A hH (fun i j => hv j i)
  have hkerD := hker.trans hA
  let f := submoduleQuotientCoordinateBasis b U D hkerD hsurj
  have hf : LinearMap.toMatrix b f U.mkQ = D :=
    submoduleQuotientCoordinateBasis_matrix b U D hkerD hsurj
  refine ⟨t, ht, d, hd, f, fun i j => ?_⟩
  have hij := congrFun (congrFun hf i) j
  rw [LinearMap.toMatrix_apply] at hij
  rw [hij]
  exact hD i j

theorem exists_submodule_quotient_basis_exp (b : Basis ι ℚ V) (U : Submodule ℚ V)
    (v : κ → V) (hspan : Submodule.span ℚ (Set.range v) = U)
    {H : ℕ} (hH : 1 ≤ H) (hv : ∀ j i, RationalHeightLE (b.repr (v j) i) H)
    {p : ℝ} (hp : 0 ≤ p) (hm : (Fintype.card κ : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) :
    ∃ H' : ℕ, 1 ≤ H' ∧ (H' : ℝ) ≤ Real.exp ((p + 2) ^ 7) ∧
      ∃ d : ℕ, d ≤ Fintype.card ι ∧ ∃ f : Basis (Fin d) ℚ (V ⧸ U),
        ∀ i j, RationalHeightLE (f.repr (U.mkQ (b j)) i) H' := by
  obtain ⟨t, ht, d, hd, f, hf⟩ := exists_bounded_submodule_quotient_basis b U v hspan hH hv
  exact ⟨rationalKernelHeight t H, rationalKernelHeight_pos t hH,
    rationalKernelHeight_le_budget t H hp ((Nat.cast_le.mpr ht).trans hm) hHp,
    d, hd, f, hf⟩

end Erdos3

end

section

namespace Erdos3

open Module

variable {ν L : Type*} [AddCommGroup L] [Module ℚ L] [FiniteDimensional ℚ L]
  (e : Basis ν ℚ L) (H : ℕ)

noncomputable def chosenBoundedSubmoduleBasis (U : Submodule ℚ L) :
    Basis (Fin (finrank ℚ U)) ℚ U := by
  classical
  exact if h : ∃ b : Basis (Fin (finrank ℚ U)) ℚ U,
      ∀ j k, RationalHeightLE (e.repr (b j).val k) H then h.choose else Module.finBasis ℚ U

theorem chosenBoundedSubmoduleBasis_height (U : Submodule ℚ L)
    (h : ∃ b : Basis (Fin (finrank ℚ U)) ℚ U,
      ∀ j k, RationalHeightLE (e.repr (b j).val k) H) (j k) :
    RationalHeightLE (e.repr (chosenBoundedSubmoduleBasis e H U j).val k) H := by
  classical
  unfold chosenBoundedSubmoduleBasis
  rw [dite_eq_left h]
  exact h.choose_spec j k

theorem chosenBoundedSubmoduleBasis_range {U V : Submodule ℚ L} (h : U = V) :
    Set.range (fun j => (chosenBoundedSubmoduleBasis e H U j).val) =
      Set.range (fun j => (chosenBoundedSubmoduleBasis e H V j).val) := by
  subst V
  rfl

end Erdos3

end

section

namespace Erdos3

open Module
open scoped Matrix

theorem exists_bounded_submodule_basis_from_spanning
    {L μ κ : Type*} [AddCommGroup L] [Module ℚ L] [Fintype μ]
    (b : Basis μ ℚ L) (V : Submodule ℚ L) (v : κ → L)
    (hspan : Submodule.span ℚ (Set.range v) = V) {H : ℕ}
    (hv : ∀ i j, RationalHeightLE (b.repr (v i) j) H) :
    ∃ e : Basis (Fin (Module.finrank ℚ V)) ℚ V,
      ∀ i j, RationalHeightLE (b.repr (e i : L) j) H := by
  classical
  let : FiniteDimensional ℚ L := b.finiteDimensional_of_finite
  have hex := Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range v)
  rw [hspan] at hex
  obtain ⟨z, hz, hzspan, hzli⟩ := hex
  refine ⟨(Basis.span hzli).map (LinearEquiv.ofEq _ _ hzspan), ?_⟩
  intro i j
  simp only [Basis.map_apply, LinearEquiv.coe_ofEq_apply, Basis.coe_span_apply]
  obtain ⟨k, hk⟩ := hz i
  rw [← hk]
  exact hv k j

variable {L μ υ χ κ ν : Type*} [LieRing L] [LieAlgebra ℚ L]
  [Fintype μ] [Fintype υ] [Fintype χ] [Fintype κ] [Fintype ν]

theorem exists_stepDrop_bounded_basis (b : Basis μ ℚ L) (w : μ → ℕ)
    (U : LieSubalgebra ℚ L) (V K : Submodule ℚ L)
    (fU : Basis υ ℚ (L ⧸ U.toSubmodule)) (fK : Basis χ ℚ (L ⧸ K))
    (fV : Basis ν ℚ (L ⧸ V)) (eK : Basis κ ℚ K) {H B : ℕ} (hH : 1 ≤ H)
    (hU : ∀ i j, RationalHeightLE (fU.repr (U.toSubmodule.mkQ (b j)) i) H)
    (hK : ∀ i j, RationalHeightLE (fK.repr (K.mkQ (b j)) i) H)
    (hV : ∀ i j, RationalHeightLE (fV.repr (V.mkQ (b j)) i) H)
    (hbr : ∀ i j z, RationalHeightLE (fV.repr (V.mkQ ⁅b j, (eK z : L)⁆) i) B) :
    ∃ r : ℕ, r ≤ Fintype.card (StepDropRow υ χ κ ν) ∧
      ∃ e : Basis (Fin (Module.finrank ℚ (stepDropSubmodule b w U V K)))
        ℚ (stepDropSubmodule b w U V K),
        ∀ i j, RationalHeightLE (b.repr (e i : L) j)
          ((Fintype.card μ + 1) * rationalKernelHeight r (max H B) ^ Fintype.card μ) := by
  classical
  let P := stepDropSystem b w U V K fU fK fV eK
  have hP : ∀ i j, RationalHeightLE ((Pi.basisFun ℚ (StepDropRow υ χ κ ν)).repr (P (b i)) j) (max H B) := by
    intro i j
    change RationalHeightLE (P (b i) j) _
    exact stepDropSystem_basis_height b w U V K fU fK fV eK hH hU hK hV hbr j i
  obtain ⟨r, hr, v, hspan, hv⟩ := exists_bounded_span_kernel_generators b
    (Pi.basisFun ℚ (StepDropRow υ χ κ ν)) P b
    (hH.trans (Nat.le_max_left H B)) (basis_repr_height_one b) hP
  have hspan' : Submodule.span ℚ (Set.range v) = stepDropSubmodule b w U V K := by
    simpa only [b.span_eq, top_inf_eq, P, stepDropSystem_ker] using hspan
  have hv' : ∀ i j, RationalHeightLE (b.repr (v i) j)
      ((Fintype.card μ + 1) * rationalKernelHeight r (max H B) ^ Fintype.card μ) := by
    simpa only [mul_one] using hv
  obtain ⟨e, he⟩ := exists_bounded_submodule_basis_from_spanning b _ v hspan' hv'
  exact ⟨r, hr, e, he⟩

def stepDropBracketHeight (n H : ℕ) : ℕ :=
  (n + 1) * (((n ^ 2 + 1) * (H * H) ^ (n ^ 2)) * H) ^ n

omit [Fintype κ] [Fintype ν] in
theorem stepDrop_bracket_height (b : Basis μ ℚ L) (V K : Submodule ℚ L)
    (fV : Basis ν ℚ (L ⧸ V)) (eK : Basis κ ℚ K) {H : ℕ}
    (hV : ∀ i j, RationalHeightLE (fV.repr (V.mkQ (b j)) i) H)
    (heK : ∀ i j, RationalHeightLE (b.repr (eK j : L) i) H)
    (hstructure : ∀ i j z, RationalHeightLE (b.repr ⁅b i, b j⁆ z) H) (i : ν) (j : μ) (z : κ) :
    RationalHeightLE (fV.repr (V.mkQ ⁅b j, (eK z : L)⁆) i) (stepDropBracketHeight (Fintype.card μ) H) := by
  have hbr := lie_bracket_coordinate_height b hstructure (b j) (eK z : L)
    (basis_repr_height_one b j) (fun k => heK k z)
  have h := linearMap_coordinate_height b fV V.mkQ (fun a c => hV c a) _ hbr i
  simpa only [stepDropBracketHeight, mul_one] using h

theorem stepDrop_basis_height_budget (n r H : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hn : (n : ℝ) ≤ p) (hr : (r : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p) :
    (((n + 1) * rationalKernelHeight r H ^ n : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ 9) := by
  have hkernel := rationalKernelHeight_le_budget r H hp hr hH
  have hfront : (n + 1 : ℝ) ≤ Real.exp n := Real.add_one_le_exp n
  have hpower := pow_le_pow_left₀ (Nat.cast_nonneg (rationalKernelHeight r H)) hkernel n
  rw [← Real.exp_nat_mul] at hpower
  have h : (((n + 1) * rationalKernelHeight r H ^ n : ℕ) : ℝ) ≤
      Real.exp ((n : ℝ) + n * (p + 2) ^ 7) := by
    push_cast
    rw [Real.exp_add]
    exact mul_le_mul hfront hpower (by positivity) (Real.exp_nonneg _)
  apply h.trans (Real.exp_le_exp.mpr ?_)
  have ht : (1 : ℝ) ≤ p + 2 := by linarith
  have hpow : p + 2 ≤ (p + 2) ^ 8 := by
    simpa only [pow_one] using pow_le_pow_right₀ ht (by decide : 1 ≤ 8)
  calc
    (n : ℝ) + n * (p + 2) ^ 7 ≤ p + p * (p + 2) ^ 7 := by gcongr
    _ ≤ (p + 2) + (p + 2) * (p + 2) ^ 7 := by gcongr <;> linarith
    _ = (p + 2) + (p + 2) ^ 8 := by ring
    _ ≤ 2 * (p + 2) ^ 8 := by linarith
    _ ≤ (p + 2) * (p + 2) ^ 8 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (p + 2) ^ 9 := by ring

theorem exists_stepDrop_basis_exp_height (b : Basis μ ℚ L) (w : μ → ℕ)
    (U : LieSubalgebra ℚ L) (V K : Submodule ℚ L)
    (fU : Basis υ ℚ (L ⧸ U.toSubmodule)) (fK : Basis χ ℚ (L ⧸ K))
    (fV : Basis ν ℚ (L ⧸ V)) (eK : Basis κ ℚ K) {H : ℕ} (hH : 1 ≤ H)
    (hU : ∀ i j, RationalHeightLE (fU.repr (U.toSubmodule.mkQ (b j)) i) H)
    (hK : ∀ i j, RationalHeightLE (fK.repr (K.mkQ (b j)) i) H)
    (hV : ∀ i j, RationalHeightLE (fV.repr (V.mkQ (b j)) i) H)
    (hbr : ∀ i j z, RationalHeightLE (fV.repr (V.mkQ ⁅b j, (eK z : L)⁆) i) H)
    {p : ℝ} (hp : 0 ≤ p) (hμ : (Fintype.card μ : ℝ) ≤ p)
    (hrows : (Fintype.card (StepDropRow υ χ κ ν) : ℝ) ≤ p) (hHp : (H : ℝ) ≤ Real.exp p) :
    ∃ e : Basis (Fin (Module.finrank ℚ (stepDropSubmodule b w U V K)))
      ℚ (stepDropSubmodule b w U V K), ∀ i j,
      (((b.repr (e i : L) j).num.natAbs : ℝ) ≤ Real.exp ((p + 2) ^ 9)) ∧
      (((b.repr (e i : L) j).den : ℝ) ≤ Real.exp ((p + 2) ^ 9)) := by
  obtain ⟨r, hr, e, he⟩ := exists_stepDrop_bounded_basis b w U V K fU fK fV eK hH hU hK hV hbr
  have hrp : (r : ℝ) ≤ p := (Nat.cast_le.mpr hr).trans hrows
  have hb := stepDrop_basis_height_budget (Fintype.card μ) r H hp hμ hrp hHp
  refine ⟨e, fun i j => ?_⟩
  have hij : RationalHeightLE (b.repr (e i : L) j)
      ((Fintype.card μ + 1) * rationalKernelHeight r H ^ Fintype.card μ) := by
    simpa only [max_self] using he i j
  exact ⟨(Nat.cast_le.mpr hij.1).trans hb, (Nat.cast_le.mpr hij.2).trans hb⟩

end Erdos3

end

section

namespace Erdos3

open Module

noncomputable def preimageBasisBudget (p : ℝ) : ℝ :=
  sparseGeneratorBudget (p + (p + (p + 3) ^ 7 + 2) ^ 4 + 1)

theorem preimageBasisBudget_nonneg {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ preimageBasisBudget p := by
  apply sparseGeneratorBudget_nonneg
  positivity

theorem exists_preimage_basis_logHeight
    {V W μ ν ι κ : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] [Fintype μ] [Fintype ν] [Fintype ι] [Fintype κ]
    (e : Basis μ ℚ V) (f : Basis ν ℚ W) (U : Submodule ℚ V) (K : Submodule ℚ W)
    (T : V →ₗ[ℚ] W) (u : ι → V) (v : κ → W)
    (hu : Submodule.span ℚ (Set.range u) = U)
    (hv : Submodule.span ℚ (Set.range v) = K)
    {p : ℝ} (hp : 0 ≤ p) (hν : (Fintype.card ν : ℝ) ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (huH : ∀ a i, rationalLogHeight (e.repr (u a) i) ≤ p)
    (hvH : ∀ a i, rationalLogHeight (f.repr (v a) i) ≤ p)
    (hTu : ∀ a i, rationalLogHeight (f.repr (T (u a)) i) ≤ p) :
    ∃ b : Basis (Fin (finrank ℚ (U ⊓ K.comap T : Submodule ℚ V))) ℚ
        (U ⊓ K.comap T : Submodule ℚ V),
      ∀ a i, rationalLogHeight (e.repr (b a : V) i) ≤ preimageBasisBudget p := by
  obtain ⟨H, _, hH, d, hd, g, hg⟩ := exists_submodule_quotient_basis_exp f K v hv
    (one_le_ceil_exp p) (fun a i => rationalHeightLE_ceil_exp (hvH a i))
    (show 0 ≤ p + 1 by linarith) (hκ.trans (by linarith)) (ceil_exp_le_exp_add_one hp)
  have hgH (i : ν) (j : Fin d) :
      rationalLogHeight (g.repr (K.mkQ (f i)) j) ≤ (p + 3) ^ 7 := by
    have h := rationalLogHeight_le_of_height (hg j i) hH
    simpa only [show p + 1 + 2 = p + 3 by ring] using h
  let q := p + (p + 3) ^ 7
  have hpq : p ≤ q := le_add_of_nonneg_right (by positivity)
  have hq : 0 ≤ q := hp.trans hpq
  have hquot (a : ι) (j : Fin d) :
      rationalLogHeight (g.repr (K.mkQ (T (u a))) j) ≤ (q + 2) ^ 4 :=
    linearMap_coordinate_logHeight f g K.mkQ hq (hν.trans hpq)
      (fun i j => (hgH i j).trans (le_add_of_nonneg_left hp))
      (T (u a)) (fun i => (hTu a i).trans hpq) j
  let Q := p + (q + 2) ^ 4
  have hpQ : p ≤ Q := le_add_of_nonneg_right (by positivity)
  have hQ : 0 ≤ Q := hp.trans hpQ
  let B := ⌈Real.exp Q⌉₊
  obtain ⟨t, ht, z, hz, hzH⟩ := exists_bounded_span_kernel_generators e g
    (K.mkQ.comp T) u (one_le_ceil_exp Q)
    (fun a i => rationalHeightLE_ceil_exp ((huH a i).trans hpQ))
    (fun a i => rationalHeightLE_ceil_exp
      ((hquot a i).trans (le_add_of_nonneg_left hp)))
  have hker : LinearMap.ker (K.mkQ.comp T) = K.comap T := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  rw [hu, hker] at hz
  obtain ⟨b, hb⟩ := exists_bounded_submodule_basis_from_spanning e _ z hz hzH
  have ht' : (t : ℝ) ≤ p := by
    exact (Nat.cast_le.mpr ((show t ≤ d by simpa only [Fintype.card_fin] using ht).trans hd)).trans hν
  have hcost : (((Fintype.card ι + 1) * (rationalKernelHeight t B * B) ^
      Fintype.card ι : ℕ) : ℝ) ≤ Real.exp (preimageBasisBudget p) :=
    sparseGeneratorHeight_bound (show 0 ≤ Q + 1 by linarith) t (Fintype.card ι) B
      (ht'.trans (hpQ.trans (by linarith))) (hι.trans (hpQ.trans (by linarith)))
      (ceil_exp_le_exp_add_one hQ)
  exact ⟨b, fun a i => rationalLogHeight_le_of_height (hb a i) hcost⟩

end Erdos3

end

section

namespace Erdos3

open Module

def rankQuotientLayerHeight (n m H : ℕ) : ℕ :=
  (n + 1) * (H * rationalKernelHeight m H) ^ n

def rankQuotientFrequencyHeight (n m u H : ℕ) : ℕ :=
  (u + 1) * (rationalSolveHeight u (rankQuotientLayerHeight n m H) *
    ((n + 1) * (H * H) ^ n)) ^ u

def rankQuotientHeight (n m q u H : ℕ) : ℕ :=
  max 1 (max (rationalKernelHeight m H)
    (max (rationalLieStructureHeight n (max H (max (rationalKernelHeight m H)
      (rationalSolveHeight q (rationalKernelHeight m H)))))
      (max (rankQuotientLayerHeight n m H) (rankQuotientFrequencyHeight n m u H))))

theorem exists_bounded_rank_quotient_data
    {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r n t : ℕ}
    (F : DegreeRankLieFiltration L s r) (e : Basis (Fin n) ℚ L)
    (b : ∀ i : Fin (s + 1), Basis (Fin (finrank ℚ (F.associatedDegree.layer (i.val + 1))))
      ℚ (F.associatedDegree.layer (i.val + 1)))
    (c : ∀ i j : Fin (s + 1), Basis (Fin (finrank ℚ (F.layer i.val j.val)))
      ℚ (F.layer i.val j.val))
    (I : LieIdeal ℚ L) (a : Basis (Fin t) ℚ I)
    (η : L →ₗ[ℚ] ℚ) (hann : F.layer s r ⊓ I.toSubmodule ≤ η.ker)
    {H : ℕ} (hH : 1 ≤ H)
    (hb : ∀ i a j, RationalHeightLE (e.repr (b i a).val j) H)
    (hc : ∀ i j a k, RationalHeightLE (e.repr (c i j a).val k) H)
    (ha : ∀ i j, RationalHeightLE (e.repr (a i).val j) H)
    (hbracket : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H)
    (hη : ∀ i, RationalHeightLE (η (e i)) H) :
    ∃ m : ℕ, m ≤ t ∧ ∃ q : ℕ, q ≤ n ∧ ∃ u : ℕ, u ≤ q ∧
      ∃ f : Basis (Fin q) ℚ (L ⧸ I),
        (∀ i j, RationalHeightLE (f.repr (lieQuotientMap I (e j)) i)
          (rankQuotientHeight n m q u H)) ∧
        (∀ i j k, RationalHeightLE (lieStructureConstants f i j k)
          (rankQuotientHeight n m q u H)) ∧
        (∀ i : Fin (s + 1), ∃ b' : Basis
            (Fin (finrank ℚ ((F.associatedDegree.layer (i.val + 1)).map (lieQuotientMap I).toLinearMap)))
            ℚ ((F.associatedDegree.layer (i.val + 1)).map (lieQuotientMap I).toLinearMap),
          ∀ a j, RationalHeightLE (f.repr (b' a).val j) (rankQuotientHeight n m q u H)) ∧
        (∀ i j : Fin (s + 1), ∃ c' : Basis
            (Fin (finrank ℚ ((F.layer i.val j.val).map (lieQuotientMap I).toLinearMap)))
            ℚ ((F.layer i.val j.val).map (lieQuotientMap I).toLinearMap),
          ∀ a k, RationalHeightLE (f.repr (c' a).val k) (rankQuotientHeight n m q u H)) ∧
        ∃ ξ : (L ⧸ I) →ₗ[ℚ] ℚ,
          (∀ x ∈ F.layer s r, ξ (lieQuotientMap I x) = η x) ∧
          ∀ i, RationalHeightLE (ξ (f i)) (rankQuotientHeight n m q u H) := by
  classical
  obtain ⟨m, hm, q, hq, f, A, _, hmatrix, _, hA, _, hstructure⟩ :=
    exists_bounded_lie_quotient_with_structure e I (fun i => (a i).val)
      (span_submodule_basis I.toSubmodule a) hH (fun i j => ha j i) hbracket
  have hm' : m ≤ t := by simpa only [Fintype.card_fin] using hm
  have hq' : q ≤ n := by simpa only [Fintype.card_fin] using hq
  let π := (lieQuotientMap I).toLinearMap
  let Q := rationalKernelHeight m H
  let E := rankQuotientLayerHeight n m H
  have hQ : 1 ≤ Q := rationalKernelHeight_pos m hH
  have hE : 1 ≤ E := by
    have : 0 < H := by omega
    have : 0 < Q := by omega
    change 1 ≤ (n + 1) * (H * Q) ^ n
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hproj (i j) : RationalHeightLE (f.repr (π (e j)) i) Q := by
    have h := hA i j
    rw [← hmatrix, LinearMap.toMatrix_apply] at h
    exact h
  have himage (P : Submodule ℚ L)
      (bP : Basis (Fin (finrank ℚ P)) ℚ P)
      (hP : ∀ i j, RationalHeightLE (e.repr (bP i).val j) H) :
      ∃ b' : Basis (Fin (finrank ℚ (P.map π))) ℚ (P.map π),
        ∀ i j, RationalHeightLE (f.repr (b' i).val j) E := by
    have hspan : Submodule.span ℚ (Set.range (fun i => π (bP i).val)) = P.map π := by
      change Submodule.span ℚ (Set.range (π ∘ (fun i => (bP i).val))) = _
      rw [Set.range_comp, ← Submodule.map_span, span_submodule_basis]
    apply exists_bounded_submodule_basis_from_spanning f _ (fun i => π (bP i).val) hspan
    intro i j
    simpa only [Fintype.card_fin, E, Q, rankQuotientLayerHeight] using
      linearMap_coordinate_height e f π (fun i j => hproj j i) (bP i).val (hP i) j
  let u := finrank ℚ ((F.layer s r).map π)
  let _ : FiniteDimensional ℚ (L ⧸ I) := f.finiteDimensional_of_finite
  have hu : u ≤ q := by
    have hfq : finrank ℚ (L ⧸ I) = q := by
      simpa only [Fintype.card_fin] using finrank_eq_card_basis f
    exact (Submodule.finrank_le _).trans_eq hfq
  let cs := c ⟨s, Nat.lt_succ_self s⟩ ⟨r, Nat.lt_succ_of_le F.rank_le_degree⟩
  obtain ⟨ξ, hξ, hξH⟩ := exists_bounded_quotient_functional (F.layer s r) I.toSubmodule f
    (fun i => (cs i).val) (span_submodule_basis _ cs) η hann hE
    (fun i j => by
      change RationalHeightLE (f.repr (π (cs i).val) j) E
      simpa only [Fintype.card_fin, E, Q, rankQuotientLayerHeight] using linearMap_coordinate_height e f π
        (fun i j => hproj j i) (cs i).val (hc _ _ i) j)
    (fun i => by
      simpa only [Fintype.card_fin] using
        linearFunctional_coordinate_height e η hη (cs i).val (hc _ _ i))
  let K := rankQuotientHeight n m q u H
  have hQK : Q ≤ K := by dsimp only [K, rankQuotientHeight, Q]; omega
  have hEK : E ≤ K := by dsimp only [K, rankQuotientHeight, E]; omega
  have hSK : rationalLieStructureHeight n
      (max H (max Q (rationalSolveHeight q Q))) ≤ K := by
    dsimp only [K, rankQuotientHeight, Q]; omega
  have hFK : rankQuotientFrequencyHeight n m u H ≤ K := by
    dsimp only [K, rankQuotientHeight]; omega
  refine ⟨m, hm', q, hq', u, hu, f, fun i j => (hproj i j).mono hQK,
    ?_, ?_, ?_, ξ, hξ, fun i => (hξH i).mono hFK⟩
  · intro i j k
    have h : RationalHeightLE (lieStructureConstants f i j k)
        (rationalLieStructureHeight n (max H (max Q (rationalSolveHeight q Q)))) := by
      simpa only [Fintype.card_fin] using hstructure i j k
    exact h.mono hSK
  · intro i
    obtain ⟨b', hb'⟩ := himage _ (b i) (hb i)
    exact ⟨b', fun a j => (hb' a j).mono hEK⟩
  · intro i j
    obtain ⟨c', hc'⟩ := himage _ (c i j) (hc i j)
    exact ⟨c', fun a k => (hc' a k).mono hEK⟩

end Erdos3

end

section

namespace Erdos3

open Module

variable {ν L : Type*} [AddCommGroup L] [Module ℚ L] [FiniteDimensional ℚ L]

theorem chosenBasis_smul_coordinate_height (e : Basis ν ℚ L) (H : ℕ)
    (U V : Submodule ℚ L) (hUV : U = V)
    (j : Fin (finrank ℚ U)) (v : V) (q : ℚ) {K : ℕ}
    (hq : RationalHeightLE q K)
    (hv : v.val = q • (chosenBoundedSubmoduleBasis e H U j).val)
    (k : Fin (finrank ℚ V)) :
    RationalHeightLE ((chosenBoundedSubmoduleBasis e H V).repr v k) K := by
  subst V
  have he : v = q • chosenBoundedSubmoduleBasis e H U j := Subtype.ext hv
  rw [he, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hb : RationalHeightLE ((chosenBoundedSubmoduleBasis e H U).repr
      (chosenBoundedSubmoduleBasis e H U j) k) 1 := by
    classical
    rw [Basis.repr_self]
    by_cases hkj : k = j <;> simp [hkj, RationalHeightLE]
  simpa only [Nat.mul_one] using hq.mul hb

end Erdos3

end

section

namespace Erdos3

open Module

variable {L μ υ ν : Type*} [LieRing L] [LieAlgebra ℚ L]

noncomputable def homogeneousIntersectionSystem (b : Basis μ ℚ L) (w : μ → ℕ) (j : ℕ)
    (U V : Submodule ℚ L) (fU : Basis υ ℚ (L ⧸ U)) (fV : Basis ν ℚ (L ⧸ V)) :
    L →ₗ[ℚ] (υ ⊕ ν ⊕ μ → ℚ) :=
  LinearMap.pi fun
    | .inl i => (fU.coord i).comp U.mkQ
    | .inr (.inl i) => (fV.coord i).comp V.mkQ
    | .inr (.inr i) => (b.coord i).comp (basisGradeProjection b w j - LinearMap.id)

theorem homogeneousIntersectionSystem_ker (b : Basis μ ℚ L) (w : μ → ℕ) (j : ℕ)
    (U V : Submodule ℚ L) (fU : Basis υ ℚ (L ⧸ U)) (fV : Basis ν ℚ (L ⧸ V)) :
    LinearMap.ker (homogeneousIntersectionSystem b w j U V fU fV) = homogeneousIntersection b w j U V := by
  ext x
  rw [LinearMap.mem_ker, mem_homogeneousIntersection]
  constructor
  · intro hx
    refine ⟨(stepDrop_quotient_mem_iff U fU x).mpr (fun i => congrFun hx (.inl i)),
      (stepDrop_quotient_mem_iff V fV x).mpr (fun i => congrFun hx (.inr (.inl i))), ?_⟩
    apply sub_eq_zero.mp
    apply b.repr.injective
    ext i
    have hi := congrFun hx (.inr (.inr i))
    change b.repr (basisGradeProjection b w j x - x) i = 0 at hi
    simpa only [map_zero, Finsupp.zero_apply] using hi
  · rintro ⟨hU, hV, hj⟩
    funext i
    rcases i with i | i | i
    · exact (stepDrop_quotient_mem_iff U fU x).mp hU i
    · exact (stepDrop_quotient_mem_iff V fV x).mp hV i
    · change b.repr (basisGradeProjection b w j x - x) i = 0
      rw [hj, sub_self, map_zero]
      rfl

theorem homogeneousIntersectionSystem_basis_height (b : Basis μ ℚ L) (w : μ → ℕ) (j : ℕ)
    (U V : Submodule ℚ L) (fU : Basis υ ℚ (L ⧸ U)) (fV : Basis ν ℚ (L ⧸ V))
    {H : ℕ} (hH : 1 ≤ H)
    (hU : ∀ i k, RationalHeightLE (fU.repr (U.mkQ (b k)) i) H)
    (hV : ∀ i k, RationalHeightLE (fV.repr (V.mkQ (b k)) i) H)
    (i : υ ⊕ ν ⊕ μ) (k : μ) :
    RationalHeightLE (homogeneousIntersectionSystem b w j U V fU fV (b k) i) H := by
  classical
  rcases i with i | i | i
  · exact hU i k
  · exact hV i k
  · change RationalHeightLE (b.repr (basisGradeProjection b w j (b k) - b k) i) H
    have hp : basisGradeProjection b w j (b k) = if w k = j then b k else 0 :=
      basisCoordinateProjection_basis b {i | w i = j} k
    rw [hp]
    split_ifs
    · simpa only [sub_self, map_zero, Finsupp.zero_apply] using rationalHeightLE_zero hH
    · simpa only [zero_sub, map_neg, Finsupp.neg_apply] using (basis_repr_height_one b k i).neg.mono hH

def homogeneousIntersectionBasisHeight (n r H : ℕ) : ℕ :=
  (n + 1) * rationalKernelHeight r H ^ n

theorem exists_homogeneousIntersection_basis [Fintype μ] [Fintype υ] [Fintype ν]
    (b : Basis μ ℚ L) (w : μ → ℕ) (j : ℕ) (U V : Submodule ℚ L)
    (fU : Basis υ ℚ (L ⧸ U)) (fV : Basis ν ℚ (L ⧸ V)) {H r : ℕ}
    (hH : 1 ≤ H) (hr : Fintype.card υ + Fintype.card ν + Fintype.card μ ≤ r)
    (hU : ∀ i k, RationalHeightLE (fU.repr (U.mkQ (b k)) i) H)
    (hV : ∀ i k, RationalHeightLE (fV.repr (V.mkQ (b k)) i) H) :
    ∃ e : Basis (Fin (Module.finrank ℚ (homogeneousIntersection b w j U V)))
      ℚ (homogeneousIntersection b w j U V), ∀ i k,
      RationalHeightLE (b.repr (e i : L) k) (homogeneousIntersectionBasisHeight (Fintype.card μ) r H) := by
  classical
  let P := homogeneousIntersectionSystem b w j U V fU fV
  have hP : ∀ i k, RationalHeightLE ((Pi.basisFun ℚ (υ ⊕ ν ⊕ μ)).repr (P (b i)) k) H := by
    intro i k
    change RationalHeightLE (P (b i) k) H
    exact homogeneousIntersectionSystem_basis_height b w j U V fU fV hH hU hV k i
  obtain ⟨t, ht, v, hspan, hv⟩ := exists_bounded_span_kernel_generators b
    (Pi.basisFun ℚ (υ ⊕ ν ⊕ μ)) P b hH (basis_repr_height_one b) hP
  have htr : t ≤ r := by
    simp only [Fintype.card_sum] at ht
    omega
  have hspan' : Submodule.span ℚ (Set.range v) = homogeneousIntersection b w j U V := by
    simpa only [b.span_eq, top_inf_eq, P, homogeneousIntersectionSystem_ker] using hspan
  have hv' : ∀ i k, RationalHeightLE (b.repr (v i) k)
      (homogeneousIntersectionBasisHeight (Fintype.card μ) r H) := by
    intro i k
    apply (hv i k).mono
    simp only [homogeneousIntersectionBasisHeight, mul_one]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (rationalKernelHeight_mono hH htr) _)
  exact exists_bounded_submodule_basis_from_spanning b _ v hspan' hv'

end Erdos3

end

section

namespace Erdos3

theorem rankQuotientHeight_le_exp (n m q u H : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hn : (n : ℝ) ≤ p) (hm : (m : ℝ) ≤ p) (hq : (q : ℝ) ≤ p)
    (hu : (u : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p) :
    (rankQuotientHeight n m q u H : ℝ) ≤ Real.exp ((p + 2) ^ 424) := by
  let Q := rationalKernelHeight m H
  let E := rankQuotientLayerHeight n m H
  let V := (n + 1) * (H * H) ^ n
  let P := (p + 2) ^ 51
  have hpP : p ≤ P := le_power_budget hp (by decide : 1 ≤ 51)
  have hP : 0 ≤ P := hp.trans hpP
  have hbase : 1 ≤ p + 2 := by linarith
  have hQ : (Q : ℝ) ≤ Real.exp ((p + 2) ^ 7) := rationalKernelHeight_le_budget m H hp hm hH
  have hH7 : (H : ℝ) ≤ Real.exp ((p + 2) ^ 7) :=
    hH.trans (Real.exp_le_exp.mpr (le_power_budget hp (by decide)))
  have hprod {A B : ℕ} (hA : (A : ℝ) ≤ Real.exp ((p + 2) ^ 7))
      (hB : (B : ℝ) ≤ Real.exp ((p + 2) ^ 7)) :
      ((A * B : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ 8) := by
    rw [Nat.cast_mul]
    calc
      _ ≤ Real.exp ((p + 2) ^ 7) * Real.exp ((p + 2) ^ 7) :=
        mul_le_mul hA hB (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (2 * (p + 2) ^ 7) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by
        calc
          _ ≤ (p + 2) * (p + 2) ^ 7 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = _ := by ring)
  have hE10 : (E : ℝ) ≤ Real.exp ((p + 2) ^ 10) := by
    exact rational_sum_cost_le_exp n (H * Q) hp 8 1 (hprod hH7 hQ)
      (by simpa only [pow_one] using hn.trans (show p ≤ p + 2 by linarith))
  have hV10 : (V : ℝ) ≤ Real.exp ((p + 2) ^ 10) := by
    exact rational_sum_cost_le_exp n (H * H) hp 8 1 (hprod hH7 hH7)
      (by simpa only [pow_one] using hn.trans (show p ≤ p + 2 by linarith))
  have hEP : (E : ℝ) ≤ Real.exp P :=
    hE10.trans (Real.exp_le_exp.mpr (pow_le_pow_right₀ hbase (by decide : 10 ≤ 51)))
  have hVP : (V : ℝ) ≤ Real.exp P :=
    hV10.trans (Real.exp_le_exp.mpr (pow_le_pow_right₀ hbase (by decide : 10 ≤ 51)))
  have hfreq0 := embedding_coordinate_height_budget u u E V hP
    (hu.trans hpP) (hu.trans hpP) hEP hVP
  have hfreq : (rankQuotientFrequencyHeight n m u H : ℝ) ≤ Real.exp ((p + 2) ^ 424) :=
    exponential_budget_comp hp hP 51 8 le_rfl hfreq0
  have h51 : P ≤ (p + 2) ^ 424 := pow_le_pow_right₀ hbase (by decide : 51 ≤ 424)
  have hstructure := rationalLieQuotientStructureHeight_le_exp n m q H hp hn hm hq hH
  simp only [rankQuotientHeight, Nat.cast_max, Nat.cast_one]
  refine max_le (Real.one_le_exp (by positivity)) (max_le ?_ (max_le ?_ (max_le ?_ hfreq)))
  · exact hQ.trans (Real.exp_le_exp.mpr (pow_le_pow_right₀ hbase (by decide : 7 ≤ 424)))
  · exact hstructure.trans (Real.exp_le_exp.mpr h51)
  · exact hEP.trans (Real.exp_le_exp.mpr h51)

theorem dependentQuotientHeight_le_exp (s n m q u H : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hn : (n : ℝ) ≤ p) (hm : (m : ℝ) ≤ p) (hq : (q : ℝ) ≤ p)
    (hu : (u : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p) :
    (rankQuotientHeight n m q u (lieTreeHeight n H s) : ℝ) ≤
      Real.exp ((p + 2) ^ ((6 * s + 4) * 424)) := by
  let P := (p + 2) ^ (6 * s + 2)
  have hpP : p ≤ P := le_power_budget hp (by omega : 1 ≤ 6 * s + 2)
  have hP : 0 ≤ P := hp.trans hpP
  have h := rankQuotientHeight_le_exp n m q u (lieTreeHeight n H s) hP
    (hn.trans hpP) (hm.trans hpP) (hq.trans hpP) (hu.trans hpP)
    (lieTreeHeight_le_exp n H s hp hn hH)
  have hc := exponential_budget_comp hp hP (6 * s + 2) 424 le_rfl h
  simpa only [show 6 * s + 2 + 2 = 6 * s + 4 by omega] using hc

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.WeightedTranslationRealBCHCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial
variable {σ : Type*} [Fintype σ]

theorem exponentialElement_action_eq_shear (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (x : weightedSubalgebra w d) :
    PolynomialTranslationGroup.actionMonoidHom
      (PolynomialTranslationGroup.exponentialElement x.val.base x.val.polynomial) =
      (polynomialShearExpAut (weightedShearEmbedding w d x)).val := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply MvPolynomial.algHom_ext
  intro i
  cases i with
  | inl i =>
      change PolynomialTranslationGroup.actionHom _ (X (Sum.inl i)) =
        (polynomialShearExpAut (weightedShearEmbedding w d x)).val (X (Sum.inl i))
      rw [PolynomialTranslationGroup.actionHom_X_inl, weightedShearExp_X_inl]
      rfl
  | inr u =>
      cases u
      change PolynomialTranslationGroup.actionHom _ (X (Sum.inr ())) =
        (polynomialShearExpAut (weightedShearEmbedding w d x)).val (X (Sum.inr ()))
      rw [PolynomialTranslationGroup.actionHom_X_inr,
        weightedShearExp_X_inr w d x (d+1) (Nat.le_succ d)]
      congr 2
      exact polynomialTranslate_exponentialCoordinate_series w hw x.val.base
        (weightedSupportDrop_le x.property.2)

noncomputable def bchTranslationHom (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d) :
    (weightedFiltration w d hwd).Group →* PolynomialTranslationGroup σ where
  toFun g := PolynomialTranslationGroup.exponentialElement g.coord.val.base g.coord.val.polynomial
  map_one' := by
    apply PolynomialTranslationGroup.actionMonoidHom_injective
    change PolynomialTranslationGroup.actionMonoidHom
      (PolynomialTranslationGroup.exponentialElement (0 : weightedSubalgebra w d).val.base
        (0 : weightedSubalgebra w d).val.polynomial) = PolynomialTranslationGroup.actionMonoidHom 1
    rw [exponentialElement_action_eq_shear w d hw 0]
    change (weightedShearGroupHom w d hwd 1).val = PolynomialTranslationGroup.actionMonoidHom 1
    rw [map_one, map_one]
    rfl
  map_mul' g h := by
    apply PolynomialTranslationGroup.actionMonoidHom_injective
    rw [map_mul, exponentialElement_action_eq_shear w d hw,
      exponentialElement_action_eq_shear w d hw, exponentialElement_action_eq_shear w d hw]
    change (weightedShearGroupHom w d hwd (g*h)).val =
      (weightedShearGroupHom w d hwd g).val * (weightedShearGroupHom w d hwd h).val
    rw [map_mul]
    rfl

@[simp] theorem bchTranslationHom_apply (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (g : (weightedFiltration w d hwd).Group) :
    bchTranslationHom w d hw hwd g =
      PolynomialTranslationGroup.exponentialElement g.coord.val.base g.coord.val.polynomial := rfl

@[simp] theorem bchTranslationHom_action (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (g : (weightedFiltration w d hwd).Group) :
    PolynomialTranslationGroup.actionMonoidHom (bchTranslationHom w d hw hwd g) =
      (weightedShearGroupHom w d hwd g).val :=
  exponentialElement_action_eq_shear w d hw g.coord

theorem bchTranslationHom_injective (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d) :
    Function.Injective (bchTranslationHom w d hw hwd) := by
  intro g h heq
  apply weightedShearGroupHom_injective w d hwd
  apply Subtype.ext
  rw [← bchTranslationHom_action w d hw hwd, ← bchTranslationHom_action w d hw hwd, heq]

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3

open MvPolynomial

private theorem eval_translate_rational {σ : Type*} (z h : σ → ℚ)
    (P : MvPolynomial σ ℚ) :
    eval z (polynomialTranslate h P) = eval (z + h) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, Pi.add_apply]

theorem polynomialExponentialCoordinate_eval_potential_on_submodule
    {σ : Type*} [Fintype σ] (K : Submodule ℚ (σ → ℚ))
    (x : σ → ℚ) (hx : x ∈ K) (P V : MvPolynomial σ ℚ)
    (hderiv : ∀ z ∈ K, eval z (scalarDirectionalDerivative x V) = eval z P)
    (z : σ → ℚ) (hz : z ∈ K) :
    eval z (polynomialExponentialCoordinate x P) = eval z V - eval (z - x) V := by
  classical
  let A : (Fin 2 → ℚ) →ₗ[ℚ] (σ → ℚ) :=
    { toFun := fun t => t 0 • x + t 1 • z
      map_add' := by intros; simp only [Pi.add_apply, add_smul]; abel
      map_smul' := by
        intros
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul] }
  have hAx : A ![1, 0] = x := by simp [A]
  have hAz : A ![0, 1] = z := by simp [A]
  have hAK (t : Fin 2 → ℚ) : A t ∈ K :=
    K.add_mem (K.smul_mem _ hx) (K.smul_mem _ hz)
  have hres : scalarDirectionalDerivative ![1, 0] (polynomialLinearRestriction A V) =
      polynomialLinearRestriction A P := by
    apply MvPolynomial.funext
    intro t
    rw [scalarDirectionalDerivative_linearRestriction, hAx,
      eval_polynomialLinearRestriction, eval_polynomialLinearRestriction]
    exact hderiv _ (hAK t)
  have h := polynomialLinearRestriction_exponentialCoordinate A ![1, 0] P
  rw [hAx, ← hres, polynomialExponentialCoordinate_potential] at h
  have he := congrArg (eval ![0, 1]) h
  rw [eval_polynomialLinearRestriction, hAz, map_sub,
    eval_polynomialLinearRestriction, hAz, eval_translate_rational,
    eval_polynomialLinearRestriction, map_add, map_neg, hAz, hAx] at he
  simpa only [sub_eq_add_neg] using he

namespace PolynomialTranslationLie

theorem bchTranslationHom_eval_potential_on_base_image
    {σ : Type*} [Fintype σ] (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (U : LieSubalgebra ℚ (PolynomialTranslationLie σ)) (V : MvPolynomial σ ℚ)
    (hderiv : ∀ x ∈ U, ∀ z ∈ U.toSubmodule.map baseLinear,
      eval z (scalarDirectionalDerivative x.base V) = eval z x.polynomial)
    (g : (weightedFiltration w d hwd).Group) (hg : g.coord.val ∈ U)
    (z : σ → ℚ) (hz : z ∈ U.toSubmodule.map baseLinear) :
    eval z (bchTranslationHom w d hw hwd g).polynomial =
      eval z V - eval (z - (bchTranslationHom w d hw hwd g).base) V := by
  exact polynomialExponentialCoordinate_eval_potential_on_submodule
    (U.toSubmodule.map baseLinear) g.coord.val.base ⟨g.coord.val, hg, rfl⟩
    g.coord.val.polynomial V (hderiv _ hg) z hz

end PolynomialTranslationLie
end Erdos3

end

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial
open scoped TensorProduct

variable {σ : Type*} [Fintype σ]

theorem existsUnique_bchRealTranslation (w : σ → ℕ) (d : ℕ)
    (hwd : ∀ i, w i ≤ d) (g : (weightedFiltration w d hwd).realification.Group) :
    ∃! q : PolynomialTranslationGroupOver ℝ σ,
      PolynomialTranslationGroupOver.actionMonoidHom q = (weightedShearRealGroupHom w d hwd g).val := by
  obtain ⟨b, P, hb, hP⟩ := realShearEmbedding_shape w d g.coord
  exact existsUnique_translation_of_shear_exp (realShearEmbedding w d g.coord) b P hb hP

noncomputable def bchRealTranslationElement (w : σ → ℕ) (d : ℕ)
    (hwd : ∀ i, w i ≤ d) (g : (weightedFiltration w d hwd).realification.Group) :
    PolynomialTranslationGroupOver ℝ σ :=
  (existsUnique_bchRealTranslation w d hwd g).exists.choose

theorem bchRealTranslationElement_action (w : σ → ℕ) (d : ℕ)
    (hwd : ∀ i, w i ≤ d) (g : (weightedFiltration w d hwd).realification.Group) :
    PolynomialTranslationGroupOver.actionMonoidHom (bchRealTranslationElement w d hwd g) =
      (weightedShearRealGroupHom w d hwd g).val :=
  (existsUnique_bchRealTranslation w d hwd g).exists.choose_spec

noncomputable def bchRealTranslationHom (w : σ → ℕ) (d : ℕ) (hwd : ∀ i, w i ≤ d) :
    (weightedFiltration w d hwd).realification.Group →* PolynomialTranslationGroupOver ℝ σ where
  toFun := bchRealTranslationElement w d hwd
  map_one' := by
    apply PolynomialTranslationGroupOver.actionMonoidHom_injective
    rw [bchRealTranslationElement_action, map_one, map_one]
    rfl
  map_mul' g h := by
    apply PolynomialTranslationGroupOver.actionMonoidHom_injective
    rw [map_mul, bchRealTranslationElement_action, bchRealTranslationElement_action,
      bchRealTranslationElement_action, map_mul]
    rfl

@[simp] theorem bchRealTranslationHom_action (w : σ → ℕ) (d : ℕ)
    (hwd : ∀ i, w i ≤ d) (g : (weightedFiltration w d hwd).realification.Group) :
    PolynomialTranslationGroupOver.actionMonoidHom (bchRealTranslationHom w d hwd g) =
      (weightedShearRealGroupHom w d hwd g).val :=
  bchRealTranslationElement_action w d hwd g

theorem bchRealTranslationHom_injective (w : σ → ℕ) (d : ℕ) (hwd : ∀ i, w i ≤ d) :
    Function.Injective (bchRealTranslationHom w d hwd) := by
  intro g h heq
  apply weightedShearRealGroupHom_injective w d hwd
  apply Subtype.ext
  rw [← bchRealTranslationHom_action, ← bchRealTranslationHom_action, heq]

theorem bchRealTranslationHom_rational (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (g : (weightedFiltration w d hwd).Group) :
    bchRealTranslationHom w d hwd (NilpotentLieBCHGroup.realificationHom g) =
      PolynomialTranslationGroupOver.map (algebraMap ℚ ℝ)
        (PolynomialTranslationGroupOver.rationalEquiv (bchTranslationHom w d hw hwd g)) := by
  apply PolynomialTranslationGroupOver.actionMonoidHom_injective
  rw [bchRealTranslationHom_action]
  apply AlgEquiv.coe_toAlgHom_injective
  apply MvPolynomial.algHom_ext
  intro i
  have hrat : PolynomialTranslationGroupOver.actionMonoidHom
      (PolynomialTranslationGroupOver.rationalEquiv (bchTranslationHom w d hw hwd g)) =
      (weightedShearGroupHom w d hwd g).val := by
    rw [PolynomialTranslationGroupOver.rationalEquiv_action, bchTranslationHom_action]
  have hmap := PolynomialTranslationGroupOver.map_actionHom (algebraMap ℚ ℝ)
    (PolynomialTranslationGroupOver.rationalEquiv (bchTranslationHom w d hw hwd g)) (X i)
  have hreal := weightedShearRealGroupHom_rational w d hwd g (X i)
  simp only [MvPolynomial.map_X] at hmap hreal
  change (weightedShearRealGroupHom w d hwd
    (NilpotentLieBCHGroup.realificationHom g)).val (X i) =
    PolynomialTranslationGroupOver.actionHom _ (X i)
  rw [hreal, ← hmap]
  congr 1
  exact (congrArg (fun f : MvPolynomial (σ ⊕ Unit) ℚ ≃ₐ[ℚ]
    MvPolynomial (σ ⊕ Unit) ℚ => f (X i)) hrat).symm

end Erdos3.PolynomialTranslationLie

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeSquarefreeCoefficientBases
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open Module

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound)

theorem exists_squarefree_coefficient_basis (a : SquarefreeIndex (ReplicatedIndex bound))
    {p : ℝ} (hM : M.ComplexityLE p) :
    ∃ b : Basis (Fin (finrank ℚ
        (M.filtration.squarefreeCoefficientLayer (fun j : ReplicatedIndex bound => j.1) a))) ℚ
        (M.filtration.squarefreeCoefficientLayer (fun j : ReplicatedIndex bound => j.1) a),
      ∀ j k, RationalHeightLE (D.basis.repr (b j).val k) ⌈Real.exp p⌉₊ := by
  classical
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  by_cases ha : a.val = 0
  · have hU : M.filtration.squarefreeCoefficientLayer (fun j : ReplicatedIndex bound => j.1) a = ⊥ := by
      simp only [MultidegreeLieFiltration.squarefreeCoefficientLayer, ha, ite_true]
    rw [hU]
    refine ⟨Module.finBasis ℚ (⊥ : Submodule ℚ L), ?_⟩
    intro j k
    have hz : (Module.finBasis ℚ (⊥ : Submodule ℚ L) j).val = 0 :=
      (Module.finBasis ℚ (⊥ : Submodule ℚ L) j).property
    rw [hz, map_zero, Finsupp.zero_apply]
    exact rationalHeightLE_zero (one_le_ceil_exp p)
  · have hU : M.filtration.squarefreeCoefficientLayer (fun j : ReplicatedIndex bound => j.1) a =
        M.filtration.layer (blockDegree (fun j : ReplicatedIndex bound => j.1) a.val) := by
      simp only [MultidegreeLieFiltration.squarefreeCoefficientLayer, ha, ite_false]
    rw [hU]
    obtain ⟨b, hb⟩ := M.exists_layer_basis _ (replicated_blockDegree_le bound a) hM
    exact ⟨b, fun j k => rationalHeightLE_ceil_exp (hb j k)⟩

noncomputable def squarefreeCoefficientBasis (p : ℝ) (a : SquarefreeIndex (ReplicatedIndex bound)) :
    Basis (Fin (finrank ℚ
      (M.filtration.squarefreeCoefficientLayer (fun j : ReplicatedIndex bound => j.1) a))) ℚ
      (M.filtration.squarefreeCoefficientLayer (fun j : ReplicatedIndex bound => j.1) a) := by
  letI : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  exact chosenBoundedSubmoduleBasis D.basis ⌈Real.exp p⌉₊ _

theorem squarefreeCoefficientBasis_height {p : ℝ} (hM : M.ComplexityLE p)
    (a : SquarefreeIndex (ReplicatedIndex bound)) (j k) :
    RationalHeightLE (D.basis.repr (M.squarefreeCoefficientBasis p a j).val k) ⌈Real.exp p⌉₊ := by
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  exact chosenBoundedSubmoduleBasis_height D.basis ⌈Real.exp p⌉₊ _
    (M.exists_squarefree_coefficient_basis a hM) j k

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SquarefreeLayerBases
noncomputable section
namespace OAI

section

namespace Erdos3.MultidegreeLieFiltration

open Module
open scoped BigOperators

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)
  {κ : SquarefreeIndex ι → Type*} [∀ a, Fintype (κ a)]
  (b : ∀ a, Basis (κ a) ℚ (F.squarefreeCoefficientLayer π a))

noncomputable def squarefreeSupportedFinBasis (P : SquarefreeIndex ι → Prop) :
    Basis (Fin (finrank ℚ
      ((squarefreeSupportModule P).comap (F.squarefreeAdaptedSubalgebra π).incl.toLinearMap))) ℚ
      ((squarefreeSupportModule P).comap (F.squarefreeAdaptedSubalgebra π).incl.toLinearMap) := by
  classical
  exact (F.squarefreeSupportedBasis π b P).reindex
    (Fintype.equivFinOfCardEq (finrank_eq_card_basis (F.squarefreeSupportedBasis π b P)).symm)

theorem squarefreeSupportedFinBasis_height (P : SquarefreeIndex ι → Prop) (j k) :
    RationalHeightLE ((F.squarefreeBasis π b).repr (F.squarefreeSupportedFinBasis π b P j).val k) 1 := by
  classical
  unfold squarefreeSupportedFinBasis
  rw [Basis.reindex_apply, F.squarefreeSupportedBasis_coe]
  exact basis_repr_height_one _ _ _

noncomputable def squarefreeMultidegreeBasis (c : ι → ℕ) :
    Basis (Fin (finrank ℚ (F.squarefreeMultidegreeLayer π c))) ℚ (F.squarefreeMultidegreeLayer π c) :=
  F.squarefreeSupportedFinBasis π b (fun a => c ≤ fun i => a.val i)

theorem squarefreeMultidegreeBasis_height (c : ι → ℕ) (j k) :
    RationalHeightLE ((F.squarefreeBasis π b).repr (F.squarefreeMultidegreeBasis π b c j).val k) 1 :=
  F.squarefreeSupportedFinBasis_height π b _ j k

noncomputable def squarefreeDegreeBasis (n : ℕ) :
    Basis (Fin (finrank ℚ (F.squarefreeDegreeLayer π n))) ℚ (F.squarefreeDegreeLayer π n) :=
  F.squarefreeSupportedFinBasis π b (fun a => n ≤ ∑ i, a.val i)

theorem squarefreeDegreeBasis_height (n : ℕ) (j k) :
    RationalHeightLE ((F.squarefreeBasis π b).repr (F.squarefreeDegreeBasis π b n j).val k) 1 :=
  F.squarefreeSupportedFinBasis_height π b _ j k

end Erdos3.MultidegreeLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialTranslationIntegralAction
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialTranslationGroup

open MvPolynomial
variable {σ : Type*}

noncomputable def fromInteger :
    PolynomialTranslationGroupOver ℤ σ →* PolynomialTranslationGroup σ :=
  PolynomialTranslationGroupOver.rationalEquiv.symm.toMonoidHom.comp
    (PolynomialTranslationGroupOver.map (Int.castRingHom ℚ))

@[simp] theorem fromInteger_base (g : PolynomialTranslationGroupOver ℤ σ) (i : σ) :
    (fromInteger g).base i = (g.base i : ℚ) := rfl

@[simp] theorem fromInteger_polynomial (g : PolynomialTranslationGroupOver ℤ σ) :
    (fromInteger g).polynomial = MvPolynomial.map (Int.castRingHom ℚ) g.polynomial := rfl

noncomputable def integralGroup : Subgroup (PolynomialTranslationGroup σ) := fromInteger.range

theorem mem_integralGroup_iff (g : PolynomialTranslationGroup σ) :
    g ∈ integralGroup ↔ (∀ i, ∃ z : ℤ, g.base i = (z : ℚ)) ∧
      g.polynomial ∈ integerCoefficientPolynomials σ := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨fun i => ⟨h.base i, rfl⟩, ⟨h.polynomial, rfl⟩⟩
  · rintro ⟨hb, P, hP⟩
    choose b hb using hb
    refine ⟨⟨b, P⟩, ?_⟩
    apply PolynomialTranslationGroup.ext
    · exact (funext hb).symm
    · exact hP

theorem integralGroup_action_integral {g : PolynomialTranslationGroup σ}
    (hg : g ∈ integralGroup) (i : σ ⊕ Unit) :
    actionMonoidHom g (X i) ∈ integerCoefficientPolynomials (σ ⊕ Unit) := by
  obtain ⟨h, rfl⟩ := hg
  refine ⟨PolynomialTranslationGroupOver.actionHom h (X i), ?_⟩
  change MvPolynomial.map (Int.castRingHom ℚ)
    (PolynomialTranslationGroupOver.actionHom h (X i)) = _
  rw [PolynomialTranslationGroupOver.map_actionHom, MvPolynomial.map_X]
  rfl

theorem mem_integralGroup_iff_action (g : PolynomialTranslationGroup σ) :
    g ∈ integralGroup ↔
      ∀ i, actionMonoidHom g (X i) ∈ integerCoefficientPolynomials (σ ⊕ Unit) := by
  refine ⟨fun hg => integralGroup_action_integral hg, ?_⟩
  intro hg
  apply (mem_integralGroup_iff g).mpr
  have hb : ∀ i, ∃ z : ℤ, g.base i = (z : ℚ) := by
    intro i
    apply (integerCoefficientPolynomials_C_iff (σ := σ ⊕ Unit) (g.base i)).mp
    have h := (integerCoefficientPolynomials (σ ⊕ Unit)).sub_mem
      (hg (Sum.inl i)) (integerCoefficientPolynomials_X (Sum.inl i))
    change actionHom g (X (Sum.inl i)) - X (Sum.inl i) ∈ _ at h
    simpa only [actionHom_X_inl, add_sub_cancel_left] using h
  refine ⟨hb, ?_⟩
  apply (integerCoefficientPolynomials_translate_iff g.base hb g.polynomial).mp
  apply (integerCoefficientPolynomials_rename_iff Sum.inl Sum.inl_injective _).mp
  have h := (integerCoefficientPolynomials (σ ⊕ Unit)).sub_mem
    (hg (Sum.inr ())) (integerCoefficientPolynomials_X (Sum.inr ()))
  change actionHom g (X (Sum.inr ())) - X (Sum.inr ()) ∈ _ at h
  simpa only [actionHom_X_inr, add_sub_cancel_left] using h

theorem mem_integralGroup_iff_action_and_inverse (g : PolynomialTranslationGroup σ) :
    g ∈ integralGroup ↔
      (∀ i, actionMonoidHom g (X i) ∈ integerCoefficientPolynomials (σ ⊕ Unit)) ∧
      (∀ i, (actionMonoidHom g).symm (X i) ∈ integerCoefficientPolynomials (σ ⊕ Unit)) := by
  constructor
  · intro hg
    refine ⟨integralGroup_action_integral hg, ?_⟩
    intro i
    have h := integralGroup_action_integral (integralGroup.inv_mem hg) i
    simpa only [map_inv, AlgEquiv.aut_inv] using h
  · intro h
    exact (mem_integralGroup_iff_action g).mpr h.1

end Erdos3.PolynomialTranslationGroup

namespace Erdos3.PolynomialTranslationLie

variable {σ : Type*} [Fintype σ]

theorem bchTranslationHom_mem_integralGroup_iff (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (g : (weightedFiltration w d hwd).Group) :
    bchTranslationHom w d hw hwd g ∈ PolynomialTranslationGroup.integralGroup ↔
      weightedShearGroupHom w d hwd g ∈ integerWeightedLoweringSubgroup (shearWeight w d) := by
  rw [PolynomialTranslationGroup.mem_integralGroup_iff_action, bchTranslationHom_action]
  rfl

theorem bchTranslation_integral_comap (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d) :
    PolynomialTranslationGroup.integralGroup.comap (bchTranslationHom w d hw hwd) =
      (integerWeightedLoweringSubgroup (shearWeight w d)).comap (weightedShearGroupHom w d hwd) := by
  ext g
  exact bchTranslationHom_mem_integralGroup_iff w d hw hwd g

end Erdos3.PolynomialTranslationLie

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.ComparisonChosenLayerBasis
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open Module
open scoped BigOperators

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound)

abbrev SquarefreeBasisIndex := Σ a : SquarefreeIndex (ReplicatedIndex bound),
  Fin (finrank ℚ (M.filtration.squarefreeCoefficientLayer (fun j : ReplicatedIndex bound => j.1) a))

noncomputable def squarefreeBasis (p : ℝ) : Basis M.SquarefreeBasisIndex ℚ
    (M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1)) :=
  M.filtration.squarefreeBasis _ (M.squarefreeCoefficientBasis p)

theorem squarefreeBasisIndex_card_le (p : ℝ) :
    Fintype.card M.SquarefreeBasisIndex ≤ 2 ^ (∑ i, bound i) * d := by
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  rw [← finrank_eq_card_basis (M.squarefreeBasis p)]
  simpa only [replicatedIndex_card, finrank_eq_card_basis D.basis, Fintype.card_fin] using
    M.filtration.squarefreeAlgebra_finrank_le (fun j : ReplicatedIndex bound => j.1)

theorem squarefreeCoefficientBasis_card_le (a : SquarefreeIndex (ReplicatedIndex bound)) :
    finrank ℚ (M.filtration.squarefreeCoefficientLayer (fun j : ReplicatedIndex bound => j.1) a) ≤ d := by
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  simpa only [finrank_eq_card_basis D.basis, Fintype.card_fin] using
    (M.filtration.squarefreeCoefficientLayer (fun j : ReplicatedIndex bound => j.1) a).finrank_le

theorem squarefreeBasis_structure_height {p : ℝ} (hM : M.ComplexityLE p)
    (i j k : M.SquarefreeBasisIndex) :
    RationalHeightLE (lieStructureConstants (M.squarefreeBasis p) i j k)
      (squarefreeStructureHeight d ⌈Real.exp p⌉₊) := by
  have h := M.filtration.squarefreeBasis_structure_height
    (fun j : ReplicatedIndex bound => j.1) (M.squarefreeCoefficientBasis p) D.basis
    (one_le_ceil_exp p) (M.squarefreeCoefficientBasis_height hM)
    (fun i j k => rationalHeightLE_ceil_exp (hM.1.2.2.1 i j k))
    (fun a => by simpa only [Fintype.card_fin] using M.squarefreeCoefficientBasis_card_le a) i j k
  simp only [Fintype.card_fin] at h
  exact h

theorem squarefreeBasis_permute (p : ℝ) (e : Equiv.Perm (ReplicatedIndex bound))
    (he : ∀ j, (e j).1 = j.1) (j : M.SquarefreeBasisIndex) :
    ∃ k, M.filtration.squarefreeBlockPermute (fun j : ReplicatedIndex bound => j.1) e he
      (M.squarefreeBasis p j) = M.squarefreeBasis p k := by
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  exact M.filtration.squarefreeBasis_permute (fun j : ReplicatedIndex bound => j.1)
    (chosenBoundedSubmoduleBasis D.basis ⌈Real.exp p⌉₊) e he j

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open Module

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound)

noncomputable def comparisonLayerBasis (p : ℝ) (a : σ → ℕ) :
    Basis (Fin (finrank ℚ (M.filtration.layer a))) ℚ (M.filtration.layer a) := by
  letI : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  exact chosenBoundedSubmoduleBasis D.basis ⌈Real.exp p⌉₊ _

theorem comparisonLayerBasis_height {p : ℝ} (hM : M.ComplexityLE p)
    (a : σ → ℕ) (ha : a ≤ bound) (j k) :
    RationalHeightLE (D.basis.repr (M.comparisonLayerBasis p a j).val k) ⌈Real.exp p⌉₊ := by
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  apply chosenBoundedSubmoduleBasis_height
  obtain ⟨b, hb⟩ := M.exists_layer_basis a ha hM
  exact ⟨b, fun j k => rationalHeightLE_ceil_exp (hb j k)⟩

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.WeightedTranslationLattice
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial
variable {σ : Type*} [Fintype σ]

noncomputable def weightedTranslationLattice (w : σ → ℕ) (d : ℕ)
    (hwd : ∀ i, w i ≤ d) : Subgroup (weightedFiltration w d hwd).Group :=
  (integerWeightedLoweringSubgroup (shearWeight w d)).comap (weightedShearGroupHom w d hwd)

@[simp] theorem mem_weightedTranslationLattice (w : σ → ℕ) (d : ℕ)
    (hwd : ∀ i, w i ≤ d) (g : (weightedFiltration w d hwd).Group) :
    g ∈ weightedTranslationLattice w d hwd ↔
      polynomialShearExpAut (weightedShearEmbedding w d g.coord) ∈
        integerWeightedLoweringSubgroup (shearWeight w d) := Iff.rfl

theorem weightedTranslationLattice_eq_integral_preimage (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d) :
    weightedTranslationLattice w d hwd =
      PolynomialTranslationGroup.integralGroup.comap (bchTranslationHom w d hw hwd) :=
  (bchTranslation_integral_comap w d hw hwd).symm

variable (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
  (hwd : ∀ i, w i ≤ d) [Fintype (WeightedBasisIndex w d)]

theorem weightedTranslationLattice_inner_grid :
    scaledIntegerGrid d.factorial ⊆
      bchSubgroupCoordinates (weightedBasis w d hw) (weightedTranslationLattice w d hwd) := by
  intro x hx
  let X := (weightedBasis w d hw).equivFun.symm x
  have hX : (weightedBasis w d hw).equivFun X ∈ scaledIntegerGrid d.factorial := by
    simpa only [X,LinearEquiv.apply_symm_apply] using hx
  have hI := weightedBasis_scaledGrid_normalize w d hw d.factorial (Nat.factorial_pos d) X hX
  have he := polynomialShear_factorial_exp_integral d (shearWeight_le w d hwd)
    ((d.factorial : ℚ)⁻¹ • weightedShearEmbedding w d X) hI
  have hc : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  rw [smul_smul,mul_inv_cancel₀ hc,one_smul] at he
  exact he

theorem weightedTranslationLattice_outer_grid :
    bchSubgroupCoordinates (weightedBasis w d hw) (weightedTranslationLattice w d hwd) ⊆
      denominatorGrid d.factorial := by
  intro x hx
  let X := (weightedBasis w d hw).equivFun.symm x
  have hE : polynomialShearExpAut (weightedShearEmbedding w d X) ∈
      integerWeightedLoweringSubgroup (shearWeight w d) := hx
  have hI (i : σ ⊕ Unit) := polynomialShear_factorial_log_integral d (shearWeight_le w d hwd)
    (polynomialShearExpAut (weightedShearEmbedding w d X)) hE i
  simp only [polynomialShearLog_exp] at hI
  have h := (weightedBasis_denominatorGrid_iff w d hw d.factorial X).mpr hI
  simpa only [X,LinearEquiv.apply_symm_apply] using h

end Erdos3.PolynomialTranslationLie

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.NativeSquarefreeGrids
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open Module

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound)

theorem squarefreeGrid_permute (p : ℝ) (e : Equiv.Perm (ReplicatedIndex bound))
    (he : ∀ j, (e j).1 = j.1) (B : ℕ)
    {x : M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1)}
    (hx : x ∈ coordinateGridModule (M.squarefreeBasis p) B) :
    M.filtration.squarefreeBlockPermute (fun j : ReplicatedIndex bound => j.1) e he x ∈
      coordinateGridModule (M.squarefreeBasis p) B :=
  coordinateGridModule_map_of_basis (M.squarefreeBasis p) (M.squarefreeBasis p)
    (M.filtration.squarefreeBlockPermute (fun j : ReplicatedIndex bound => j.1) e he).toLinearEquiv.toLinearMap
    (M.squarefreeBasis_permute p e he) B hx

theorem squarefreeGrid_permute_iff (p : ℝ) (e : Equiv.Perm (ReplicatedIndex bound))
    (he : ∀ j, (e j).1 = j.1) (B : ℕ)
    (x : M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1)) :
    M.filtration.squarefreeBlockPermute (fun j : ReplicatedIndex bound => j.1) e he x ∈
      coordinateGridModule (M.squarefreeBasis p) B ↔ x ∈ coordinateGridModule (M.squarefreeBasis p) B := by
  constructor
  · intro hx
    have h := M.squarefreeGrid_permute p e.symm
      (MultidegreeLieFiltration.blockPermutation_symm _ e he) B hx
    have heq : M.filtration.squarefreeBlockPermute (fun j : ReplicatedIndex bound => j.1) e.symm
        (MultidegreeLieFiltration.blockPermutation_symm _ e he)
        (M.filtration.squarefreeBlockPermute (fun j : ReplicatedIndex bound => j.1) e he x) = x :=
      Subtype.ext (squarefreePermute_symm_apply e x.val)
    rwa [heq] at h
  · exact M.squarefreeGrid_permute p e he B

theorem exists_squarefree_stable_grid {p : ℝ} (hM : M.ComplexityLE p) (l : ℕ) (hl : 0 < l) :
    ∃ B : ℕ, 0 < B ∧ l ∣ B ∧
      B ≤ bchIntegralDenominatorBound (Fintype.card (ReplicatedIndex bound)) *
        squarefreeStructureHeight d ⌈Real.exp p⌉₊ ^ (Fintype.card M.SquarefreeBasisIndex ^ 3) * l ∧
      ∀ x ∈ coordinateGridModule (M.squarefreeBasis p) B,
        ∀ y ∈ coordinateGridModule (M.squarefreeBasis p) B,
          lieBCH (Fintype.card (ReplicatedIndex bound)) x y ∈ coordinateGridModule (M.squarefreeBasis p) B :=
  exists_bch_stable_integral_grid (M.squarefreeBasis p)
    (M.filtration.squarefreeOrdinaryFiltration (fun j : ReplicatedIndex bound => j.1)).lowerCentralSeries_eq_bot
    l hl (M.squarefreeBasis_structure_height hM)

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.WeightedTranslationNilmanifold
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialTranslationLie

open Module
variable {σ : Type*} [Fintype σ] (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
    (hwd : ∀ i, w i ≤ d) [Fintype (WeightedBasisIndex w d)]

theorem weightedOrderedBasis_inner_grid :
    scaledIntegerGrid d.factorial ⊆
      bchSubgroupCoordinates (weightedOrderedBasis w d hw) (weightedTranslationLattice w d hwd) :=
  bchSubgroup_inner_grid_reindex (weightedBasis w d hw) (weightedIndexOrder w d) _
    (weightedTranslationLattice_inner_grid w d hw hwd)

theorem weightedOrderedBasis_outer_grid :
    bchSubgroupCoordinates (weightedOrderedBasis w d hw) (weightedTranslationLattice w d hwd) ⊆
      denominatorGrid d.factorial :=
  bchSubgroup_outer_grid_reindex (weightedBasis w d hw) (weightedIndexOrder w d) _
    (weightedTranslationLattice_outer_grid w d hw hwd)

noncomputable def weightedTranslationNilmanifold :
    RationalFilteredNilmanifold (weightedSubalgebra w d) d (Fintype.card (WeightedBasisIndex w d)) where
  filtration := weightedFiltration w d hwd
  basis := weightedOrderedBasis w d hw
  layerBasis i := weightedLayerFinBasis w d hw hwd (i.val+1)
  lattice := weightedTranslationLattice w d hwd
  grid := d.factorial
  grid_pos := Nat.factorial_pos d
  inner_grid := weightedOrderedBasis_inner_grid w d hw hwd
  outer_grid := weightedOrderedBasis_outer_grid w d hw hwd

theorem weightedTranslationNilmanifold_complexity {p : ℝ} (hp : 0 ≤ p)
    (hdim : (Fintype.card (WeightedBasisIndex w d) : ℝ) ≤ p)
    (hgrid : (d.factorial : ℝ) ≤ Real.exp p)
    (hstructure : ((2*d+1 : ℕ) : ℝ) ≤ Real.exp p) :
    (weightedTranslationNilmanifold w d hw hwd).GeometryComplexityLE p := by
  refine ⟨hdim,hgrid,?_,?_⟩
  · intro i j k
    exact rationalLogHeight_le_of_height (weightedOrderedBasis_structure_height w d hw i j k) hstructure
  · intro i j k
    exact rationalLogHeight_le_of_height (weightedLayerFinBasis_height w d hw hwd (i.val+1) j k)
      (by simpa using Real.one_le_exp_iff.mpr hp)

theorem weightedTranslationNilmanifold_complexity_budget :
    (weightedTranslationNilmanifold w d hw hwd).GeometryComplexityLE
      ((Fintype.card σ + (Fintype.card σ + 1)^d + d.factorial + 2*d + 1 : ℕ) : ℝ) := by
  let n := Fintype.card σ + (Fintype.card σ + 1)^d + d.factorial + 2*d + 1
  have hdim : (Fintype.card (WeightedBasisIndex w d) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (weightedBasisIndex_card_le w d hw).trans
      (show Fintype.card σ + (Fintype.card σ + 1)^d ≤ n by dsimp [n]; omega)
  have hf : (d.factorial : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show d.factorial ≤ n by dsimp [n]; omega)
  have hs : ((2*d+1 : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show 2*d+1 ≤ n by dsimp [n]; omega)
  have he : (n : ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
  exact weightedTranslationNilmanifold_complexity w d hw hwd (Nat.cast_nonneg n)
    hdim (hf.trans he) (hs.trans he)

end Erdos3.PolynomialTranslationLie

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.NativeSquarefreeLattice
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound)

def SquarefreeGridStable (p : ℝ) (B : ℕ) : Prop :=
  ∀ x ∈ coordinateGridModule (M.squarefreeBasis p) B,
    ∀ y ∈ coordinateGridModule (M.squarefreeBasis p) B,
      lieBCH (Fintype.card (ReplicatedIndex bound)) x y ∈ coordinateGridModule (M.squarefreeBasis p) B

noncomputable def squarefreeLattice (p : ℝ) (B : ℕ) (hstable : M.SquarefreeGridStable p B) :
    Subgroup (M.filtration.squarefreeOrdinaryFiltration (fun j : ReplicatedIndex bound => j.1)).Group :=
  coordinateGridBCHSubgroup (M.squarefreeBasis p) B
    (M.filtration.squarefreeOrdinaryFiltration (fun j : ReplicatedIndex bound => j.1)).lowerCentralSeries_eq_bot
    hstable

theorem squarefreeLattice_coordinates (p : ℝ) (B : ℕ) (hstable : M.SquarefreeGridStable p B) :
    bchSubgroupCoordinates (M.squarefreeBasis p) (M.squarefreeLattice p B hstable) = scaledIntegerGrid B :=
  coordinateGridBCHSubgroup_coordinates _ _ _ hstable

theorem squarefreeLattice_permute (p : ℝ) (B : ℕ) (hstable : M.SquarefreeGridStable p B)
    (e : Equiv.Perm (ReplicatedIndex bound)) (he : ∀ j, (e j).1 = j.1)
    (g : (M.filtration.squarefreeOrdinaryFiltration (fun j : ReplicatedIndex bound => j.1)).Group) :
    NilpotentLieBCHGroup.map
        (M.filtration.squarefreeBlockPermute (fun j : ReplicatedIndex bound => j.1) e he).toLieHom g ∈
        M.squarefreeLattice p B hstable ↔ g ∈ M.squarefreeLattice p B hstable :=
  M.squarefreeGrid_permute_iff p e he B g.coord

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.WeightedTranslationResidueLattice
noncomputable section
namespace OAI

section

namespace Erdos3

variable {B : Type*}

noncomputable def integerTranslationResidueSubgroup (M : ℕ) :
    Subgroup (PolynomialTranslationGroupOver ℤ B) where
  carrier := {γ | ∀ i, (γ.base i : ZMod M) = 0}
  one_mem' := by intro i; simp
  mul_mem' := by
    intro a b ha hb i
    simp only [PolynomialTranslationGroupOver.base_mul, Pi.add_apply, Int.cast_add,
      ha i, hb i, add_zero]
  inv_mem' := by
    intro a ha i
    simp only [PolynomialTranslationGroupOver.base_inv, Pi.neg_apply, Int.cast_neg,
      ha i, neg_zero]

@[simp] theorem mem_integerTranslationResidueSubgroup (M : ℕ)
    (γ : PolynomialTranslationGroupOver ℤ B) :
    γ ∈ integerTranslationResidueSubgroup M ↔ ∀ i, (γ.base i : ZMod M) = 0 := Iff.rfl

noncomputable def integerPolynomialTranslationResidueCover (M : ℕ) :
    Subgroup (PolynomialTranslationGroupOver ℝ B) :=
  (integerTranslationResidueSubgroup (B := B) M).map
    (PolynomialTranslationGroupOver.map (Int.castRingHom ℝ))

theorem integerPolynomialTranslationResidueCover_le (M : ℕ) :
    integerPolynomialTranslationResidueCover (B := B) M ≤ integerPolynomialTranslationSubgroup := by
  rintro g ⟨γ, _, rfl⟩
  exact ⟨γ, rfl⟩

theorem integerTranslationResidueSubgroup_of_multiple (M : ℕ)
    (z : B → ℤ) (Q : MvPolynomial B ℤ) :
    (⟨fun i => (M : ℤ) * z i, Q⟩ : PolynomialTranslationGroupOver ℤ B) ∈
      integerTranslationResidueSubgroup M := by
  intro i
  change (((M : ℤ) * z i : ℤ) : ZMod M) = 0
  simp

end Erdos3

end

section

namespace Erdos3.PolynomialTranslationLie

variable {σ : Type*} [Fintype σ]

noncomputable def weightedTranslationResidueLattice (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d) (M : ℕ) :
    Subgroup (weightedFiltration w d hwd).Group :=
  ((integerTranslationResidueSubgroup (B := σ) M).map PolynomialTranslationGroup.fromInteger).comap
    (bchTranslationHom w d hw hwd)

theorem weightedTranslationResidueLattice_le (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d) (M : ℕ) :
    weightedTranslationResidueLattice w d hw hwd M ≤ weightedTranslationLattice w d hwd := by
  rw [weightedTranslationLattice_eq_integral_preimage w d hw hwd]
  rintro g ⟨z, _, hz⟩
  exact ⟨z, hz⟩

omit [Fintype σ] in
private theorem integerTranslation_base_pow
    (γ : PolynomialTranslationGroupOver ℤ σ) (n : ℕ) (i : σ) :
    (γ ^ n).base i = (n : ℤ) * γ.base i := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [pow_succ, PolynomialTranslationGroupOver.base_mul, Pi.add_apply, ih,
        Nat.cast_add, Nat.cast_one, add_mul, one_mul]

theorem weightedTranslationResidueLattice_contains_power_cover
    (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d) (M : ℕ) :
    subgroupPowerCover (weightedTranslationLattice w d hwd) M ≤
      weightedTranslationResidueLattice w d hw hwd M := by
  apply (subgroupPowerCover_le_iff _ _ M).mpr
  intro g hg
  rw [weightedTranslationLattice_eq_integral_preimage w d hw hwd] at hg
  obtain ⟨γ, hγ⟩ := hg
  refine ⟨γ ^ M, ?_, ?_⟩
  · intro i
    rw [integerTranslation_base_pow]
    simp
  · rw [map_pow, map_pow, hγ]

variable (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
  (hwd : ∀ i, w i ≤ d) [Fintype (WeightedBasisIndex w d)]

theorem weightedTranslationResidueLattice_inner_grid (M : ℕ) :
    scaledIntegerGrid (d.factorial * M) ⊆
      bchSubgroupCoordinates (weightedOrderedBasis w d hw)
        (weightedTranslationResidueLattice w d hw hwd M) := by
  have hinner := subgroupPowerCover_inner_grid (weightedOrderedBasis w d hw)
    (weightedTranslationLattice w d hwd) d.factorial M (weightedOrderedBasis_inner_grid w d hw hwd)
  intro x hx
  apply weightedTranslationResidueLattice_contains_power_cover w d hw hwd M
  apply hinner
  simpa only [Nat.mul_comm] using hx

theorem weightedTranslationResidueLattice_outer_grid (M : ℕ) :
    bchSubgroupCoordinates (weightedOrderedBasis w d hw)
      (weightedTranslationResidueLattice w d hw hwd M) ⊆
        denominatorGrid (d.factorial * M) := by
  intro x hx
  have h0 := weightedOrderedBasis_outer_grid w d hw hwd
    (weightedTranslationResidueLattice_le w d hw hwd M hx)
  simpa only [Nat.mul_comm] using denominator_grid_subset_mul d.factorial M h0

end Erdos3.PolynomialTranslationLie

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SquarefreeRealAction
noncomputable section
namespace OAI

section

namespace Erdos3.MultidegreeLieFiltration

open scoped BigOperators

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)

noncomputable def comparisonGraph (a : σ → ℕ) (ha : a ≠ 0) :
    F.layer a →ₗ[ℚ] (L × F.SquarefreeAlgebra π) :=
  (F.layer a).subtype.prod (F.blockLayerMap π a ha)

theorem comparisonGraph_apply (a : σ → ℕ) (ha : a ≠ 0) (x : F.layer a) :
    F.comparisonGraph π a ha x = (x.val, F.blockLayerMap π a ha x) := rfl

theorem comparisonGraph_mem_degree (a : σ → ℕ) (ha : a ≠ 0) (x : F.layer a)
    (n : ℕ) (hn : n ≤ ∑ i, a i) :
    F.comparisonGraph π a ha x ∈ (F.ordinary.layer n).prod (F.squarefreeDegreeLayer π n) :=
  ⟨F.ordinary.antitone hn (F.layer_le_ordinary a x.property),
    F.squarefreeDegreeLayer_antitone π hn (F.blockLayerMap_mem_degree π a ha x)⟩

theorem comparisonGraph_lie (a b : σ → ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0)
    (x : F.layer a) (y : F.layer b) :
    ⁅F.comparisonGraph π a ha x, F.comparisonGraph π b hb y⁆ =
      F.comparisonGraph π (a + b) hab ⟨⁅x.val, y.val⁆, F.lie_mem x.property y.property⟩ :=
  Prod.ext rfl (F.blockLayerMap_lie π a b ha hb hab x y)

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open scoped BigOperators

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)

noncomputable def comparisonGraphLayer (n : ℕ) : Submodule ℚ (L × F.SquarefreeAlgebra π) := by
  classical
  exact ⨆ a : {a : σ → ℕ // a ≠ 0},
    if n ≤ ∑ i, a.val i then LinearMap.range (F.comparisonGraph π a.val a.property) else ⊥

theorem comparisonGraph_mem_graphLayer (n : ℕ) (a : σ → ℕ) (ha : a ≠ 0)
    (hn : n ≤ ∑ i, a i) (x : F.layer a) :
    F.comparisonGraph π a ha x ∈ F.comparisonGraphLayer π n := by
  classical
  have hle : LinearMap.range (F.comparisonGraph π a ha) ≤ F.comparisonGraphLayer π n := by
    unfold comparisonGraphLayer
    apply le_iSup_of_le (⟨a, ha⟩ : {a : σ → ℕ // a ≠ 0})
    rw [ite_eq_left hn]
  exact hle ⟨x, rfl⟩

theorem comparisonGraphLayer_induction (n : ℕ) {P : L × F.SquarefreeAlgebra π → Prop}
    {x : L × F.SquarefreeAlgebra π} (hx : x ∈ F.comparisonGraphLayer π n)
    (hgraph : ∀ (a : σ → ℕ) (ha : a ≠ 0), n ≤ ∑ i, a i →
      ∀ y : F.layer a, P (F.comparisonGraph π a ha y))
    (hzero : P 0) (hadd : ∀ x y, P x → P y → P (x + y)) : P x := by
  classical
  refine Submodule.iSup_induction (motive := P) _ hx ?_ hzero hadd
  intro a y hy
  by_cases hn : n ≤ ∑ i, a.val i
  · rw [ite_eq_left hn] at hy
    obtain ⟨z, rfl⟩ := hy
    exact hgraph a.val a.property hn z
  · rw [ite_eq_right hn, Submodule.mem_bot] at hy
    simpa only [hy] using hzero

theorem comparisonGraphLayer_antitone : Antitone (F.comparisonGraphLayer π) := by
  intro n m hnm x hx
  apply F.comparisonGraphLayer_induction π m hx
  · intro a ha hm y
    exact F.comparisonGraph_mem_graphLayer π n a ha (hnm.trans hm) y
  · exact Submodule.zero_mem _
  · intro x y hx hy
    exact Submodule.add_mem _ hx hy

theorem comparisonGraphLayer_le_degree (n : ℕ) :
    F.comparisonGraphLayer π n ≤ (F.ordinary.layer n).prod (F.squarefreeDegreeLayer π n) := by
  intro x hx
  apply F.comparisonGraphLayer_induction π n hx
  · intro a ha hn y
    exact F.comparisonGraph_mem_degree π a ha y n hn
  · exact Submodule.zero_mem _
  · intro x y hx hy
    exact Submodule.add_mem _ hx hy

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open scoped BigOperators

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)

noncomputable def comparisonLayer (n : ℕ) : Submodule ℚ (L × F.SquarefreeAlgebra π) :=
  F.comparisonProductLayer π (n + 1) ⊔ F.comparisonGraphLayer π n

theorem comparisonLayer_antitone : Antitone (F.comparisonLayer π) := by
  intro n m h
  exact sup_le_sup (F.comparisonProductLayer_antitone π (Nat.add_le_add_right h 1))
    (F.comparisonGraphLayer_antitone π h)

theorem comparisonLayer_le_product (n : ℕ) :
    F.comparisonLayer π n ≤ F.comparisonProductLayer π n :=
  sup_le (F.comparisonProductLayer_antitone π (Nat.le_succ n)) (F.comparisonGraphLayer_le_degree π n)

theorem comparisonLayer_zero : F.comparisonLayer π 0 = ⊤ := by
  rw [comparisonLayer, zero_add, F.comparisonProductLayer_one, top_sup_eq]

theorem comparisonLayer_terminal : F.comparisonLayer π (max s (Fintype.card ι) + 1) = ⊥ := by
  apply bot_unique
  exact (F.comparisonLayer_le_product π _).trans (F.comparisonProductLayer_terminal π).le

theorem comparisonGraph_mem_layer (n : ℕ) (a : σ → ℕ) (ha : a ≠ 0)
    (hn : n ≤ ∑ i, a i) (x : F.layer a) :
    F.comparisonGraph π a ha x ∈ F.comparisonLayer π n :=
  (le_sup_right : F.comparisonGraphLayer π n ≤ F.comparisonLayer π n)
    (F.comparisonGraph_mem_graphLayer π n a ha hn x)

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3

open Module
open scoped BigOperators

theorem map_mem_submodule_of_basis {κ V W : Type*} [Fintype κ]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (b : Basis κ ℚ V) (f : V →ₗ[ℚ] W) (P : Submodule ℚ W)
    (h : ∀ i, f (b i) ∈ P) (x : V) : f x ∈ P := by
  rw [← b.sum_repr x, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  exact P.smul_mem _ (h i)

namespace MultidegreeLieFiltration

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)

theorem comparisonLayer_le_of_generators (n : ℕ) (P : Submodule ℚ (L × F.SquarefreeAlgebra π))
    (hfirst : ∀ x ∈ F.ordinary.layer (n + 1), (x, 0) ∈ P)
    (hsecond : ∀ y ∈ F.squarefreeDegreeLayer π (n + 1), (0, y) ∈ P)
    (hgraph : ∀ (a : σ → ℕ) (ha : a ≠ 0), a ≤ bound → n ≤ ∑ i, a i →
      ∀ x : F.layer a, F.comparisonGraph π a ha x ∈ P) :
    F.comparisonLayer π n ≤ P := by
  intro z hz
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hz
  apply P.add_mem
  · simpa only [Prod.mk_add_mk, add_zero, zero_add] using
      P.add_mem (hfirst u.1 hu.1) (hsecond u.2 hu.2)
  · refine F.comparisonGraphLayer_induction π n (P := fun v => v ∈ P) hv ?_ P.zero_mem ?_
    · intro a ha hn x
      by_cases hab : a ≤ bound
      · exact hgraph a ha hab hn x
      · have hx : x = 0 := by
          apply Subtype.ext
          exact (Submodule.mem_bot ℚ).mp (F.terminal a hab ▸ x.property)
        rw [hx, map_zero]
        exact P.zero_mem
    · exact fun x y hx hy => P.add_mem hx hy

end MultidegreeLieFiltration
end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open Module

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound)

noncomputable def squarefreeFinBasis (p : ℝ) : Basis (Fin (Fintype.card M.SquarefreeBasisIndex)) ℚ
    (M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1)) :=
  (M.squarefreeBasis p).reindex (Fintype.equivFin M.SquarefreeBasisIndex)

theorem squarefreeFinBasis_structure_height {p : ℝ} (hM : M.ComplexityLE p) (i j k) :
    RationalHeightLE (lieStructureConstants (M.squarefreeFinBasis p) i j k)
      (squarefreeStructureHeight d ⌈Real.exp p⌉₊) := by
  rw [squarefreeFinBasis, lieStructureConstants_reindex]
  exact M.squarefreeBasis_structure_height hM _ _ _

theorem squarefreeFinBasis_multidegree_height (p : ℝ) (c : ReplicatedIndex bound → ℕ) (j k) :
    RationalHeightLE ((M.squarefreeFinBasis p).repr
      (M.filtration.squarefreeMultidegreeBasis (fun j : ReplicatedIndex bound => j.1)
        (M.squarefreeCoefficientBasis p) c j).val k) 1 := by
  rw [squarefreeFinBasis, Basis.repr_reindex_apply]
  exact M.filtration.squarefreeMultidegreeBasis_height _ (M.squarefreeCoefficientBasis p) c j _

theorem squarefreeFinBasis_degree_height (p : ℝ) (n : ℕ) (j k) :
    RationalHeightLE ((M.squarefreeFinBasis p).repr
      (M.filtration.squarefreeDegreeBasis (fun j : ReplicatedIndex bound => j.1)
        (M.squarefreeCoefficientBasis p) n j).val k) 1 := by
  rw [squarefreeFinBasis, Basis.repr_reindex_apply]
  exact M.filtration.squarefreeDegreeBasis_height _ (M.squarefreeCoefficientBasis p) n j _

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open Module

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound)

theorem blockLayerMap_chosen_height (p : ℝ) (a : σ → ℕ) (ha : a ≠ 0)
    (j : Fin (finrank ℚ (M.filtration.layer a))) (k : M.SquarefreeBasisIndex) :
    RationalHeightLE ((M.squarefreeBasis p).repr
      (M.filtration.blockLayerMap (fun i : ReplicatedIndex bound => i.1) a ha
        (M.comparisonLayerBasis p a j)) k) (multidegreeFactorial a) := by
  classical
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  let π := fun i : ReplicatedIndex bound => i.1
  let v := M.filtration.squarefreeAlgebraEquiv π
    (M.filtration.blockLayerMap π a ha (M.comparisonLayerBasis p a j)) k.1
  change RationalHeightLE
    ((chosenBoundedSubmoduleBasis D.basis ⌈Real.exp p⌉₊
      (M.filtration.squarefreeCoefficientLayer π k.1)).repr v k.2) _
  by_cases hka : blockDegree π k.1.val = a
  · have hk : k.1.val ≠ 0 := by
      intro h
      apply ha
      rw [h, blockDegree_zero] at hka
      exact hka.symm
    have hUV : M.filtration.layer a = M.filtration.squarefreeCoefficientLayer π k.1 := by
      simp only [MultidegreeLieFiltration.squarefreeCoefficientLayer, ite_eq_right hk, hka]
    have hq : RationalHeightLE (multidegreeFactorial a : ℚ) (multidegreeFactorial a) := by
      constructor
      · simp
      · simpa using Nat.succ_le_of_lt (multidegreeFactorial_pos a)
    apply chosenBasis_smul_coordinate_height D.basis ⌈Real.exp p⌉₊
      (M.filtration.layer a) (M.filtration.squarefreeCoefficientLayer π k.1)
      hUV j v (multidegreeFactorial a) hq
    change squarefreePolynomialEquiv
      (M.filtration.blockLayerMap π a ha (M.comparisonLayerBasis p a j)).val k.1 = _
    rw [M.filtration.blockLayerMap_coe, factorialBlockMonomial_coefficient, ite_eq_left hka]
    rfl
  · have hv : v = 0 := by
      apply Subtype.ext
      change squarefreePolynomialEquiv
        (M.filtration.blockLayerMap π a ha (M.comparisonLayerBasis p a j)).val k.1 = 0
      rw [M.filtration.blockLayerMap_coe, factorialBlockMonomial_coefficient, ite_eq_right hka]
    rw [hv, map_zero, Finsupp.zero_apply]
    exact rationalHeightLE_zero (multidegreeFactorial_pos a)

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open Module

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound)

theorem comparisonGraph_chosen_height {p : ℝ} (hM : M.ComplexityLE p)
    (a : σ → ℕ) (ha : a ≠ 0) (hab : a ≤ bound)
    (j : Fin (finrank ℚ (M.filtration.layer a)))
    (k : Fin d ⊕ Fin (Fintype.card M.SquarefreeBasisIndex)) :
    RationalHeightLE ((D.basis.prod (M.squarefreeFinBasis p)).repr
      (M.filtration.comparisonGraph (fun i : ReplicatedIndex bound => i.1) a ha
        (M.comparisonLayerBasis p a j)) k) (comparisonBasisHeight bound p) := by
  cases k with
  | inl k =>
      exact (M.comparisonLayerBasis_height hM a hab j k).mono
        (comparisonBasisHeight_ge_ceil bound p)
  | inr k =>
      change RationalHeightLE ((M.squarefreeFinBasis p).repr
        (M.filtration.blockLayerMap (fun i : ReplicatedIndex bound => i.1) a ha
          (M.comparisonLayerBasis p a j)) k) _
      rw [squarefreeFinBasis, Basis.repr_reindex_apply]
      exact (M.blockLayerMap_chosen_height p a ha j _).mono
        ((multidegreeFactorial_mono hab).trans (comparisonBasisHeight_ge_factorial bound p))

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound)

noncomputable def squarefreeModel (p : ℝ) (B : ℕ) (hB : 0 < B) (hstable : M.SquarefreeGridStable p B) :
    RationalFilteredNilmanifold (M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1))
      (Fintype.card (ReplicatedIndex bound)) (Fintype.card M.SquarefreeBasisIndex) where
  filtration := M.filtration.squarefreeOrdinaryFiltration (fun j : ReplicatedIndex bound => j.1)
  basis := M.squarefreeFinBasis p
  layerBasis i := M.filtration.squarefreeDegreeBasis (fun j : ReplicatedIndex bound => j.1)
    (M.squarefreeCoefficientBasis p) (i.val + 1)
  lattice := M.squarefreeLattice p B hstable
  grid := B
  grid_pos := hB
  inner_grid := by
    apply bchSubgroup_inner_grid_reindex
    rw [M.squarefreeLattice_coordinates]
  outer_grid := by
    apply bchSubgroup_outer_grid_reindex
    rw [M.squarefreeLattice_coordinates]
    exact fun _ hx => scaledIntegerGrid_mem_denominatorGrid B B hx

noncomputable def squarefreeModelMultidegree (p : ℝ) (B : ℕ) (hB : 0 < B)
    (hstable : M.SquarefreeGridStable p B) :
    (M.squarefreeModel p B hB hstable).MultidegreeStructure (fun _ : ReplicatedIndex bound => 1) where
  filtration := M.filtration.squarefreeMultidegreeFiltration (fun j : ReplicatedIndex bound => j.1)
  ordinary := rfl
  basis a := M.filtration.squarefreeMultidegreeBasis (fun j : ReplicatedIndex bound => j.1)
    (M.squarefreeCoefficientBasis p) (fun j => (a j).val)

theorem squarefreeModel_complexity {p q : ℝ} (hM : M.ComplexityLE p) (B : ℕ) (hB : 0 < B)
    (hstable : M.SquarefreeGridStable p B) (hq : 0 ≤ q)
    (hd : (Fintype.card M.SquarefreeBasisIndex : ℝ) ≤ q) (hBq : (B : ℝ) ≤ Real.exp q)
    (hHq : (squarefreeStructureHeight d ⌈Real.exp p⌉₊ : ℝ) ≤ Real.exp q) :
    (M.squarefreeModelMultidegree p B hB hstable).ComplexityLE q := by
  have hone : ((1 : ℕ) : ℝ) ≤ Real.exp q := by
    rw [Nat.cast_one]
    exact Real.one_le_exp_iff.mpr hq
  refine ⟨⟨hd, hBq, ?_, ?_⟩, ?_⟩
  · intro i j k
    exact rationalLogHeight_le_of_height (M.squarefreeFinBasis_structure_height hM i j k) hHq
  · intro i j k
    exact rationalLogHeight_le_of_height (M.squarefreeFinBasis_degree_height p (i.val + 1) j k) hone
  · intro a j k
    exact rationalLogHeight_le_of_height
      (M.squarefreeFinBasis_multidegree_height p (fun i => (a i).val) j k) hone

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open Module

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound)

theorem exists_comparison_layer_basis_height {p : ℝ} (hM : M.ComplexityLE p) (n : ℕ) :
    ∃ b : Basis (Fin (finrank ℚ
        (M.filtration.comparisonLayer (fun i : ReplicatedIndex bound => i.1) n))) ℚ
        (M.filtration.comparisonLayer (fun i : ReplicatedIndex bound => i.1) n),
      ∀ j k, RationalHeightLE
        ((D.basis.prod (M.squarefreeFinBasis p)).repr (b j).val k)
        (comparisonBasisHeight bound p) := by
  classical
  let π := fun i : ReplicatedIndex bound => i.1
  let A := M.filtration.SquarefreeAlgebra π
  let e := D.basis.prod (M.squarefreeFinBasis p)
  let U := M.filtration.comparisonLayer π n
  let S : Set (L × A) := {z | z ∈ U ∧ ∀ k,
    RationalHeightLE (e.repr z k) (comparisonBasisHeight bound p)}
  have hpos := comparisonBasisHeight_pos bound p
  have hspan : Submodule.span ℚ S = U := by
    apply le_antisymm
    · exact Submodule.span_le.mpr (fun z hz => hz.1)
    · apply M.filtration.comparisonLayer_le_of_generators π n
      · intro x hx
        obtain ⟨b, hb⟩ : ∃ b : Basis
            (Fin (finrank ℚ (M.filtration.ordinary.layer (n + 1)))) ℚ
            (M.filtration.ordinary.layer (n + 1)),
            ∀ j k, rationalLogHeight (D.basis.repr (b j).val k) ≤ p := by
          rw [M.ordinary]
          exact D.exists_positive_layer_basis (n + 1) (by omega) hM.1
        let f := (LinearMap.inl ℚ L A).comp (M.filtration.ordinary.layer (n + 1)).subtype
        apply map_mem_submodule_of_basis b f (Submodule.span ℚ S) _ ⟨x, hx⟩
        intro j
        apply Submodule.subset_span
        refine ⟨?_, ?_⟩
        · exact (le_sup_left : M.filtration.comparisonProductLayer π (n + 1) ≤ U)
            ⟨(b j).property, Submodule.zero_mem _⟩
        · intro k
          cases k with
          | inl k =>
              exact (rationalHeightLE_ceil_exp (hb j k)).mono
                (comparisonBasisHeight_ge_ceil bound p)
          | inr k =>
              change RationalHeightLE ((M.squarefreeFinBasis p).repr 0 k) _
              simpa only [map_zero, Finsupp.zero_apply] using rationalHeightLE_zero hpos
      · intro y hy
        let b := M.filtration.squarefreeDegreeBasis π (M.squarefreeCoefficientBasis p) (n + 1)
        let f := (LinearMap.inr ℚ L A).comp (M.filtration.squarefreeDegreeLayer π (n + 1)).subtype
        apply map_mem_submodule_of_basis b f (Submodule.span ℚ S) _ ⟨y, hy⟩
        intro j
        apply Submodule.subset_span
        refine ⟨?_, ?_⟩
        · exact (le_sup_left : M.filtration.comparisonProductLayer π (n + 1) ≤ U)
            ⟨Submodule.zero_mem _, (b j).property⟩
        · intro k
          cases k with
          | inl k =>
              change RationalHeightLE (D.basis.repr 0 k) _
              simpa only [map_zero, Finsupp.zero_apply] using rationalHeightLE_zero hpos
          | inr k =>
              exact (M.squarefreeFinBasis_degree_height p (n + 1) j k).mono hpos
      · intro a ha hab hn x
        apply map_mem_submodule_of_basis (M.comparisonLayerBasis p a)
          (M.filtration.comparisonGraph π a ha) (Submodule.span ℚ S) _ x
        intro j
        exact Submodule.subset_span
          ⟨M.filtration.comparisonGraph_mem_layer π n a ha hn _,
            M.comparisonGraph_chosen_height hM a ha hab j⟩
  have hrange : Set.range (Subtype.val : S → L × A) = S := by
    ext z
    simp only [Subtype.range_coe_subtype, Set.mem_ofPred_eq]
  exact exists_bounded_submodule_basis_from_spanning e U
    (Subtype.val : S → L × A) (by rw [hrange]; exact hspan) (fun z => z.property.2)

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open scoped BigOperators

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound)

theorem exists_controlled_squarefree_model {p : ℝ} (hM : M.ComplexityLE p)
    (l : ℕ) (hl : 0 < l) (hlp : (l : ℝ) ≤ Real.exp p) :
    ∃ (B : ℕ) (hB : 0 < B) (hstable : M.SquarefreeGridStable p B), l ∣ B ∧
      (M.squarefreeModelMultidegree p B hB hstable).ComplexityLE
        (squarefreeModelBudget (∑ i, bound i) p) := by
  have hp : 0 ≤ p := (Nat.cast_nonneg d).trans hM.1.1
  obtain ⟨B, hB, hdiv, hraw, hstable⟩ := M.exists_squarefree_stable_grid hM l hl
  rw [replicatedIndex_card] at hraw
  refine ⟨B, hB, hstable, hdiv, ?_⟩
  have hq := squarefreeInputBudget_nonneg (∑ i, bound i) hp
  have hqq := squarefreeInputBudget_le_model (∑ i, bound i) hp
  have hdq : (Fintype.card M.SquarefreeBasisIndex : ℝ) ≤ squarefreeInputBudget (∑ i, bound i) p := by
    calc
      _ ≤ (2 : ℝ) ^ (∑ i, bound i) * d := by exact_mod_cast M.squarefreeBasisIndex_card_le p
      _ ≤ (2 : ℝ) ^ (∑ i, bound i) * p := mul_le_mul_of_nonneg_left hM.1.1 (by positivity)
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  apply M.squarefreeModel_complexity hM B hB hstable (hq.trans hqq) (hdq.trans hqq)
  · exact squarefree_grid_budget _ _ d l B hp hM.1.1 (M.squarefreeBasisIndex_card_le p) hlp hraw
  · exact (squarefreeStructureHeight_ceil_exp d hp hM.1.1).trans
      (Real.exp_le_exp.mpr ((le_add_of_nonneg_left (mul_nonneg (by positivity) hp)).trans hqq))

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open NilpotentLieBCHGroup
open scoped TensorProduct

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound) (p : ℝ) (B : ℕ) (hB : 0 < B)
  (hstable : M.SquarefreeGridStable p B)

noncomputable def squarefreeRealPermute (e : ReplicatedPermutation bound) :
    (M.squarefreeModel p B hB hstable).RealGroup →*
      (M.squarefreeModel p B hB hstable).RealGroup :=
  realificationMap
    (hnil := (M.squarefreeModel p B hB hstable).filtration.lowerCentralSeries_eq_bot)
    (hM := (M.squarefreeModel p B hB hstable).filtration.lowerCentralSeries_eq_bot)
    (M.filtration.replicatedLiePermute e).toLieHom

theorem squarefreeRealPermute_one (g : (M.squarefreeModel p B hB hstable).RealGroup) :
    M.squarefreeRealPermute p B hB hstable 1 g = g := by
  apply NilpotentLieBCHGroup.ext
  exact realificationLieHom_eq_self _ M.filtration.replicatedLiePermute_one g.coord

theorem squarefreeRealPermute_mul (e f : ReplicatedPermutation bound)
    (g : (M.squarefreeModel p B hB hstable).RealGroup) :
    M.squarefreeRealPermute p B hB hstable (e * f) g =
      M.squarefreeRealPermute p B hB hstable e (M.squarefreeRealPermute p B hB hstable f g) := by
  apply NilpotentLieBCHGroup.ext
  exact realificationLieHom_comp_apply _ _ _ (M.filtration.replicatedLiePermute_mul e f) g.coord

theorem squarefreeRealPermute_lattice (e : ReplicatedPermutation bound) :
    (M.squarefreeModel p B hB hstable).realLattice ≤
      (M.squarefreeModel p B hB hstable).realLattice.comap
        (M.squarefreeRealPermute p B hB hstable e) := by
  apply realificationMap_subgroup
  intro g hg
  exact (M.squarefreeLattice_permute p B hstable (replicatedPermutation bound e)
    (replicatedPermutation_block bound e) g).mpr hg

theorem squarefreeRealPermute_top (e : ReplicatedPermutation bound)
    (g : (M.squarefreeModel p B hB hstable).RealGroup)
    (hg : g ∈ (M.squarefreeModel p B hB hstable).filtration.realification.subgroup
      (Fintype.card (ReplicatedIndex bound))) :
    M.squarefreeRealPermute p B hB hstable e g = g := by
  apply NilpotentLieBCHGroup.ext
  exact realificationLieHom_eq_self_on _ _
    (M.filtration.replicatedLiePermute_ordinary_top e) g.coord hg

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.TwistedBufferedTranslationPhase
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators

variable {m : ℕ}

noncomputable def bufferedTranslationTerm (Ψ : PatchKernel m)
    (D₀ : MvPolynomial (Fin m) ℝ)
    (g : PolynomialTranslationGroupOver ℝ (Fin m)) (β : Fin m → ℤ) : ℂ :=
  (Ψ.value (fun i => g.base i - (β i : ℝ)) : ℂ) *
    (Real.fourierChar (translationPhaseArgument D₀ g (fun i => (β i : ℝ))) : ℂ)

noncomputable def bufferedTranslationPhase (Ψ : PatchKernel m)
    (D₀ : MvPolynomial (Fin m) ℝ)
    (g : PolynomialTranslationGroupOver ℝ (Fin m)) : ℂ :=
  ∑' β : Fin m → ℤ, bufferedTranslationTerm Ψ D₀ g β

theorem bufferedTranslationTerm_nonzero_iff (Ψ : PatchKernel m)
    (D₀ : MvPolynomial (Fin m) ℝ)
    (g : PolynomialTranslationGroupOver ℝ (Fin m)) (β : Fin m → ℤ) :
    bufferedTranslationTerm Ψ D₀ g β ≠ 0 ↔
      Ψ.value (fun i => g.base i - (β i : ℝ)) ≠ 0 := by
  simp only [bufferedTranslationTerm, ne_eq, mul_eq_zero, Complex.ofReal_eq_zero,
    Circle.coe_ne_zero, or_false]

theorem bufferedTranslationTerm_unique (Ψ : PatchKernel m)
    (D₀ : MvPolynomial (Fin m) ℝ)
    (g : PolynomialTranslationGroupOver ℝ (Fin m)) (β γ : Fin m → ℤ)
    (hβ : bufferedTranslationTerm Ψ D₀ g β ≠ 0)
    (hγ : bufferedTranslationTerm Ψ D₀ g γ ≠ 0) : β = γ := by
  have hβ' := (bufferedTranslationTerm_nonzero_iff Ψ D₀ g β).mp hβ
  have hγ' := (bufferedTranslationTerm_nonzero_iff Ψ D₀ g γ).mp hγ
  exact (Ψ.buffered_lift_unique g.base β γ
    (fun i => (Ψ.support _ hβ' i).trans (by norm_num)) hγ').symm

theorem bufferedTranslationPhase_eq_chart (Ψ : PatchKernel m)
    (D₀ : MvPolynomial (Fin m) ℝ)
    (g : PolynomialTranslationGroupOver ℝ (Fin m)) (β : Fin m → ℤ)
    (hβ : ∀ i, |g.base i - (β i : ℝ)| ≤ 1 / 2) :
    bufferedTranslationPhase Ψ D₀ g = bufferedTranslationTerm Ψ D₀ g β := by
  classical
  apply tsum_eq_single β
  intro γ hγ
  by_contra hn
  exact hγ (Ψ.buffered_lift_unique g.base β γ hβ
    ((bufferedTranslationTerm_nonzero_iff Ψ D₀ g γ).mp hn))

theorem bufferedTranslationPhase_eq_on_support (Ψ : PatchKernel m)
    (D₀ : MvPolynomial (Fin m) ℝ)
    (g : PolynomialTranslationGroupOver ℝ (Fin m)) (β : Fin m → ℤ)
    (hβ : Ψ.value (fun i => g.base i - (β i : ℝ)) ≠ 0) :
    bufferedTranslationPhase Ψ D₀ g = bufferedTranslationTerm Ψ D₀ g β :=
  bufferedTranslationPhase_eq_chart Ψ D₀ g β
    (fun i => (Ψ.support _ hβ i).trans (by norm_num))

theorem bufferedTranslationPhase_norm_le_one (Ψ : PatchKernel m)
    (D₀ : MvPolynomial (Fin m) ℝ)
    (g : PolynomialTranslationGroupOver ℝ (Fin m)) :
    ‖bufferedTranslationPhase Ψ D₀ g‖ ≤ 1 := by
  rw [bufferedTranslationPhase_eq_chart Ψ D₀ g (nearestIntegerLift g.base)
    (nearestIntegerLift_close g.base)]
  simp only [bufferedTranslationTerm, norm_mul, Circle.norm_coe, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Ψ.nonneg _)]
  exact Ψ.le_one _

theorem bufferedTranslationPhase_eq_phaseFunction (Ψ : PatchKernel m)
    (D₀ : MvPolynomial (Fin m) ℝ)
    (g : PolynomialTranslationGroupOver ℝ (Fin m)) :
    bufferedTranslationPhase Ψ D₀ g =
      (Ψ.value (fun i => g.base i - (⌊g.base i + 1 / 2⌋ : ℝ)) : ℂ) *
        translationPhaseFunction D₀ g := by
  apply bufferedTranslationPhase_eq_chart Ψ D₀ g (fun i => ⌊g.base i + 1 / 2⌋)
  intro i
  apply abs_le.mpr
  have hl := Int.floor_le (g.base i + 1 / 2)
  have hu := Int.lt_floor_add_one (g.base i + 1 / 2)
  constructor <;> linarith

theorem bufferedTranslationPhase_majorSymbol {U : Type*} (Ψ : PatchKernel m)
    (D : MvPolynomial (U ⊕ Fin m) ℝ) (D₀ : MvPolynomial (Fin m) ℝ)
    (A : Fin m → MvPolynomial U ℝ) (u : U → ℝ) (β : Fin m → ℤ)
    (hβ : ∀ i, |eval u (A i) - (β i : ℝ)| ≤ 1 / 2) :
    bufferedTranslationPhase Ψ D₀ (algebraicMajorSymbol D D₀ A u) =
      (Ψ.value (fun i => eval u (A i) - (β i : ℝ)) : ℂ) *
        (Real.fourierChar (eval (Sum.elim u (fun i => (β i : ℝ))) D) : ℂ) := by
  rw [bufferedTranslationPhase_eq_chart Ψ D₀ _ β hβ]
  unfold bufferedTranslationTerm
  rw [translationPhaseArgument_majorSymbol]
  rfl

theorem bufferedTranslationPhase_majorSymbol_on_support {U : Type*} (Ψ : PatchKernel m)
    (D : MvPolynomial (U ⊕ Fin m) ℝ) (D₀ : MvPolynomial (Fin m) ℝ)
    (A : Fin m → MvPolynomial U ℝ) (u : U → ℝ) (β : Fin m → ℤ)
    (hβ : Ψ.value (fun i => eval u (A i) - (β i : ℝ)) ≠ 0) :
    bufferedTranslationPhase Ψ D₀ (algebraicMajorSymbol D D₀ A u) =
      (Ψ.value (fun i => eval u (A i) - (β i : ℝ)) : ℂ) *
        (Real.fourierChar (eval (Sum.elim u (fun i => (β i : ℝ))) D) : ℂ) :=
  bufferedTranslationPhase_majorSymbol Ψ D D₀ A u β
    (fun i => (Ψ.support _ hβ i).trans (by norm_num))

set_option maxHeartbeats 420000 in
theorem bufferedTranslationTerm_integer_lattice (Ψ : PatchKernel m)
    (D₀ : MvPolynomial (Fin m) ℝ)
    (g : PolynomialTranslationGroupOver ℝ (Fin m))
    (γ : PolynomialTranslationGroupOver ℤ (Fin m)) (β : Fin m → ℤ) :
    bufferedTranslationTerm Ψ D₀
      (g * PolynomialTranslationGroupOver.map (Int.castRingHom ℝ) γ) (β + γ.base) =
        bufferedTranslationTerm Ψ D₀ g β := by
  unfold bufferedTranslationTerm
  have hweight : (fun i =>
      (g * PolynomialTranslationGroupOver.map (Int.castRingHom ℝ) γ).base i -
        ((β + γ.base) i : ℝ)) = (fun i => g.base i - (β i : ℝ)) := by
    funext i
    simp only [PolynomialTranslationGroupOver.base_mul, Pi.add_apply,
      PolynomialTranslationGroupOver.map_base, Int.cast_add]
    change g.base i + (γ.base i : ℝ) - ((β i : ℝ) + (γ.base i : ℝ)) = _
    ring
  rw [hweight]
  apply congrArg (fun z : ℂ => (Ψ.value (fun i => g.base i - (β i : ℝ)) : ℂ) * z)
  exact translationPhaseArgument_fourier_integer D₀ g γ.base β γ.polynomial

theorem bufferedTranslationPhase_integer_lattice (Ψ : PatchKernel m)
    (D₀ : MvPolynomial (Fin m) ℝ)
    (g : PolynomialTranslationGroupOver ℝ (Fin m))
    (γ : PolynomialTranslationGroupOver ℤ (Fin m)) :
    bufferedTranslationPhase Ψ D₀
      (g * PolynomialTranslationGroupOver.map (Int.castRingHom ℝ) γ) =
        bufferedTranslationPhase Ψ D₀ g := by
  unfold bufferedTranslationPhase
  have he := (Equiv.addRight γ.base).tsum_eq (bufferedTranslationTerm Ψ D₀
    (g * PolynomialTranslationGroupOver.map (Int.castRingHom ℝ) γ))
  refine he.symm.trans (tsum_congr fun β => ?_)
  exact bufferedTranslationTerm_integer_lattice Ψ D₀ g γ β

theorem bufferedTranslationPhase_integerSubgroup (Ψ : PatchKernel m)
    (D₀ : MvPolynomial (Fin m) ℝ)
    (g γ : PolynomialTranslationGroupOver ℝ (Fin m))
    (hγ : γ ∈ integerPolynomialTranslationSubgroup) :
    bufferedTranslationPhase Ψ D₀ (g * γ) = bufferedTranslationPhase Ψ D₀ g := by
  obtain ⟨γ, rfl⟩ := hγ
  exact bufferedTranslationPhase_integer_lattice Ψ D₀ g γ

theorem bufferedTranslationPhase_central (Ψ : PatchKernel m)
    (D₀ : MvPolynomial (Fin m) ℝ)
    (g : PolynomialTranslationGroupOver ℝ (Fin m)) (a : ℝ) :
    bufferedTranslationPhase Ψ D₀ (g * ⟨0, C a⟩) =
      bufferedTranslationPhase Ψ D₀ g * (Real.fourierChar a : ℂ) := by
  rw [bufferedTranslationPhase_eq_phaseFunction, bufferedTranslationPhase_eq_phaseFunction,
    translationPhaseFunction_central]
  have hb : (g * (⟨0, C a⟩ : PolynomialTranslationGroupOver ℝ (Fin m))).base = g.base := by simp
  rw [hb, mul_assoc]

noncomputable def bufferedTranslationQuotientPhase (Ψ : PatchKernel m)
    (D₀ : MvPolynomial (Fin m) ℝ) :
    (PolynomialTranslationGroupOver ℝ (Fin m) ⧸ integerPolynomialTranslationSubgroup) → ℂ :=
  Quotient.lift (bufferedTranslationPhase Ψ D₀) (fun g h hgh => by
    have hi := bufferedTranslationPhase_integerSubgroup Ψ D₀ g (g⁻¹ * h)
      (QuotientGroup.leftRel_apply.mp hgh)
    simpa only [mul_inv_cancel_left] using hi.symm)

@[simp] theorem bufferedTranslationQuotientPhase_mk (Ψ : PatchKernel m)
    (D₀ : MvPolynomial (Fin m) ℝ) (g : PolynomialTranslationGroupOver ℝ (Fin m)) :
    bufferedTranslationQuotientPhase Ψ D₀ (QuotientGroup.mk g) = bufferedTranslationPhase Ψ D₀ g := rfl

theorem bufferedTranslationQuotientPhase_norm_le_one (Ψ : PatchKernel m)
    (D₀ : MvPolynomial (Fin m) ℝ)
    (g : PolynomialTranslationGroupOver ℝ (Fin m) ⧸ integerPolynomialTranslationSubgroup) :
    ‖bufferedTranslationQuotientPhase Ψ D₀ g‖ ≤ 1 := by
  refine Quotient.inductionOn g ?_
  exact bufferedTranslationPhase_norm_le_one Ψ D₀

end Erdos3

end

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators

variable {m : ℕ} (M : ℕ)

noncomputable def twistedBufferedTranslationTerm (Ψ : PatchKernel m)
    (D₀ : MvPolynomial (Fin m) ℝ)
    (T : (Fin m → ℝ) → (Fin m → ZMod M) → ℂ)
    (g : PolynomialTranslationGroupOver ℝ (Fin m)) (β : Fin m → ℤ) : ℂ :=
  T (fun i => g.base i - (β i : ℝ)) (fun i => (β i : ZMod M)) *
    bufferedTranslationTerm Ψ D₀ g β

noncomputable def twistedBufferedTranslationPhase (Ψ : PatchKernel m)
    (D₀ : MvPolynomial (Fin m) ℝ)
    (T : (Fin m → ℝ) → (Fin m → ZMod M) → ℂ)
    (g : PolynomialTranslationGroupOver ℝ (Fin m)) : ℂ :=
  ∑' β : Fin m → ℤ, twistedBufferedTranslationTerm M Ψ D₀ T g β

theorem twistedBufferedTranslationTerm_unique (Ψ : PatchKernel m)
    (D₀ : MvPolynomial (Fin m) ℝ)
    (T : (Fin m → ℝ) → (Fin m → ZMod M) → ℂ)
    (g : PolynomialTranslationGroupOver ℝ (Fin m)) (β γ : Fin m → ℤ)
    (hβ : twistedBufferedTranslationTerm M Ψ D₀ T g β ≠ 0)
    (hγ : twistedBufferedTranslationTerm M Ψ D₀ T g γ ≠ 0) : β = γ :=
  bufferedTranslationTerm_unique Ψ D₀ g β γ
    (mul_ne_zero_iff.mp hβ).2 (mul_ne_zero_iff.mp hγ).2

theorem twistedBufferedTranslationPhase_eq_chart (Ψ : PatchKernel m)
    (D₀ : MvPolynomial (Fin m) ℝ)
    (T : (Fin m → ℝ) → (Fin m → ZMod M) → ℂ)
    (g : PolynomialTranslationGroupOver ℝ (Fin m)) (β : Fin m → ℤ)
    (hβ : ∀ i, |g.base i - (β i : ℝ)| ≤ 1 / 2) :
    twistedBufferedTranslationPhase M Ψ D₀ T g = twistedBufferedTranslationTerm M Ψ D₀ T g β := by
  classical
  apply tsum_eq_single β
  intro γ hγ
  by_contra hn
  have hb := (mul_ne_zero_iff.mp hn).2
  exact hγ (Ψ.buffered_lift_unique g.base β γ hβ
    ((bufferedTranslationTerm_nonzero_iff Ψ D₀ g γ).mp hb))

theorem twistedBufferedTranslationTerm_norm_le_one (Ψ : PatchKernel m)
    (D₀ : MvPolynomial (Fin m) ℝ)
    (T : (Fin m → ℝ) → (Fin m → ZMod M) → ℂ) (hT : ∀ x r, ‖T x r‖ ≤ 1)
    (g : PolynomialTranslationGroupOver ℝ (Fin m)) (β : Fin m → ℤ) :
    ‖twistedBufferedTranslationTerm M Ψ D₀ T g β‖ ≤ 1 := by
  have hb : ‖bufferedTranslationTerm Ψ D₀ g β‖ ≤ 1 := by
    simp only [bufferedTranslationTerm, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Ψ.nonneg _)]
    exact Ψ.le_one _
  rw [twistedBufferedTranslationTerm, norm_mul]
  exact (mul_le_mul (hT _ _) hb (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem twistedBufferedTranslationPhase_norm_le_one (Ψ : PatchKernel m)
    (D₀ : MvPolynomial (Fin m) ℝ)
    (T : (Fin m → ℝ) → (Fin m → ZMod M) → ℂ) (hT : ∀ x r, ‖T x r‖ ≤ 1)
    (g : PolynomialTranslationGroupOver ℝ (Fin m)) :
    ‖twistedBufferedTranslationPhase M Ψ D₀ T g‖ ≤ 1 := by
  rw [twistedBufferedTranslationPhase_eq_chart M Ψ D₀ T g (nearestIntegerLift g.base)
    (nearestIntegerLift_close g.base)]
  exact twistedBufferedTranslationTerm_norm_le_one M Ψ D₀ T hT g _

theorem twistedBufferedTranslationPhase_majorSymbol {U : Type*} (Ψ : PatchKernel m)
    (D : MvPolynomial (U ⊕ Fin m) ℝ) (D₀ : MvPolynomial (Fin m) ℝ)
    (T : (Fin m → ℝ) → (Fin m → ZMod M) → ℂ)
    (A : Fin m → MvPolynomial U ℝ) (u : U → ℝ) (β : Fin m → ℤ)
    (hβ : ∀ i, |eval u (A i) - (β i : ℝ)| ≤ 1 / 2) :
    twistedBufferedTranslationPhase M Ψ D₀ T (algebraicMajorSymbol D D₀ A u) =
      T (fun i => eval u (A i) - (β i : ℝ)) (fun i => (β i : ZMod M)) *
        (Ψ.value (fun i => eval u (A i) - (β i : ℝ)) : ℂ) *
        (Real.fourierChar (eval (Sum.elim u (fun i => (β i : ℝ))) D) : ℂ) := by
  rw [twistedBufferedTranslationPhase_eq_chart M Ψ D₀ T _ β hβ]
  unfold twistedBufferedTranslationTerm bufferedTranslationTerm
  rw [translationPhaseArgument_majorSymbol, mul_assoc]
  rfl

theorem twistedBufferedTranslationTerm_integer_lattice (Ψ : PatchKernel m)
    (D₀ : MvPolynomial (Fin m) ℝ)
    (T : (Fin m → ℝ) → (Fin m → ZMod M) → ℂ)
    (g : PolynomialTranslationGroupOver ℝ (Fin m))
    (γ : PolynomialTranslationGroupOver ℤ (Fin m))
    (hγ : γ ∈ integerTranslationResidueSubgroup M) (β : Fin m → ℤ) :
    twistedBufferedTranslationTerm M Ψ D₀ T
      (g * PolynomialTranslationGroupOver.map (Int.castRingHom ℝ) γ) (β + γ.base) =
        twistedBufferedTranslationTerm M Ψ D₀ T g β := by
  rw [twistedBufferedTranslationTerm, bufferedTranslationTerm_integer_lattice]
  have hx : (fun i =>
      (g * PolynomialTranslationGroupOver.map (Int.castRingHom ℝ) γ).base i -
        ((β + γ.base) i : ℝ)) = (fun i => g.base i - (β i : ℝ)) := by
    funext i
    simp only [PolynomialTranslationGroupOver.base_mul, Pi.add_apply,
      PolynomialTranslationGroupOver.map_base, Int.cast_add]
    change g.base i + (γ.base i : ℝ) - ((β i : ℝ) + (γ.base i : ℝ)) = _
    ring
  have hr : (fun i => ((β + γ.base) i : ZMod M)) = (fun i => (β i : ZMod M)) := by
    funext i
    simp only [Pi.add_apply, Int.cast_add, hγ i, add_zero]
  rw [hx, hr]
  rfl

theorem twistedBufferedTranslationPhase_integer_lattice (Ψ : PatchKernel m)
    (D₀ : MvPolynomial (Fin m) ℝ)
    (T : (Fin m → ℝ) → (Fin m → ZMod M) → ℂ)
    (g : PolynomialTranslationGroupOver ℝ (Fin m))
    (γ : PolynomialTranslationGroupOver ℤ (Fin m))
    (hγ : γ ∈ integerTranslationResidueSubgroup M) :
    twistedBufferedTranslationPhase M Ψ D₀ T
      (g * PolynomialTranslationGroupOver.map (Int.castRingHom ℝ) γ) =
        twistedBufferedTranslationPhase M Ψ D₀ T g := by
  unfold twistedBufferedTranslationPhase
  have he := (Equiv.addRight γ.base).tsum_eq (twistedBufferedTranslationTerm M Ψ D₀ T
    (g * PolynomialTranslationGroupOver.map (Int.castRingHom ℝ) γ))
  exact he.symm.trans (tsum_congr fun β =>
    twistedBufferedTranslationTerm_integer_lattice M Ψ D₀ T g γ hγ β)

theorem twistedBufferedTranslationPhase_residueCover (Ψ : PatchKernel m)
    (D₀ : MvPolynomial (Fin m) ℝ)
    (T : (Fin m → ℝ) → (Fin m → ZMod M) → ℂ)
    (g γ : PolynomialTranslationGroupOver ℝ (Fin m))
    (hγ : γ ∈ integerPolynomialTranslationResidueCover M) :
    twistedBufferedTranslationPhase M Ψ D₀ T (g * γ) =
      twistedBufferedTranslationPhase M Ψ D₀ T g := by
  obtain ⟨γ, hγ, rfl⟩ := hγ
  exact twistedBufferedTranslationPhase_integer_lattice M Ψ D₀ T g γ hγ

theorem twistedBufferedTranslationTerm_central (Ψ : PatchKernel m)
    (D₀ : MvPolynomial (Fin m) ℝ)
    (T : (Fin m → ℝ) → (Fin m → ZMod M) → ℂ)
    (g : PolynomialTranslationGroupOver ℝ (Fin m)) (a : ℝ) (β : Fin m → ℤ) :
    twistedBufferedTranslationTerm M Ψ D₀ T (g * ⟨0, C a⟩) β =
      twistedBufferedTranslationTerm M Ψ D₀ T g β * (Real.fourierChar a : ℂ) := by
  unfold twistedBufferedTranslationTerm bufferedTranslationTerm
  have hb : (g * (⟨0, C a⟩ : PolynomialTranslationGroupOver ℝ (Fin m))).base = g.base := by simp
  rw [hb]
  have ha := translationPhaseArgument_mul D₀ g
    (⟨0, C a⟩ : PolynomialTranslationGroupOver ℝ (Fin m)) (fun i => (β i : ℝ))
  simp only [add_zero, eval_C] at ha
  rw [ha, Real.fourierChar.map_add_eq_mul]
  simp only [Circle.coe_mul, mul_assoc]

theorem twistedBufferedTranslationPhase_central (Ψ : PatchKernel m)
    (D₀ : MvPolynomial (Fin m) ℝ)
    (T : (Fin m → ℝ) → (Fin m → ZMod M) → ℂ)
    (g : PolynomialTranslationGroupOver ℝ (Fin m)) (a : ℝ) :
    twistedBufferedTranslationPhase M Ψ D₀ T (g * ⟨0, C a⟩) =
      twistedBufferedTranslationPhase M Ψ D₀ T g * (Real.fourierChar a : ℂ) := by
  unfold twistedBufferedTranslationPhase
  simp_rw [twistedBufferedTranslationTerm_central]
  exact tsum_mul_right

noncomputable def twistedBufferedTranslationQuotientPhase (Ψ : PatchKernel m)
    (D₀ : MvPolynomial (Fin m) ℝ)
    (T : (Fin m → ℝ) → (Fin m → ZMod M) → ℂ) :
    (PolynomialTranslationGroupOver ℝ (Fin m) ⧸ integerPolynomialTranslationResidueCover M) → ℂ :=
  Quotient.lift (twistedBufferedTranslationPhase M Ψ D₀ T) (fun g h hgh => by
    have hi := twistedBufferedTranslationPhase_residueCover M Ψ D₀ T g (g⁻¹ * h)
      (QuotientGroup.leftRel_apply.mp hgh)
    simpa only [mul_inv_cancel_left] using hi.symm)

@[simp] theorem twistedBufferedTranslationQuotientPhase_mk (Ψ : PatchKernel m)
    (D₀ : MvPolynomial (Fin m) ℝ)
    (T : (Fin m → ℝ) → (Fin m → ZMod M) → ℂ)
    (g : PolynomialTranslationGroupOver ℝ (Fin m)) :
    twistedBufferedTranslationQuotientPhase M Ψ D₀ T (QuotientGroup.mk g) =
      twistedBufferedTranslationPhase M Ψ D₀ T g := rfl

theorem twistedBufferedTranslationQuotientPhase_norm_le_one (Ψ : PatchKernel m)
    (D₀ : MvPolynomial (Fin m) ℝ)
    (T : (Fin m → ℝ) → (Fin m → ZMod M) → ℂ) (hT : ∀ x r, ‖T x r‖ ≤ 1)
    (g : PolynomialTranslationGroupOver ℝ (Fin m) ⧸ integerPolynomialTranslationResidueCover M) :
    ‖twistedBufferedTranslationQuotientPhase M Ψ D₀ T g‖ ≤ 1 := by
  refine Quotient.inductionOn g ?_
  exact twistedBufferedTranslationPhase_norm_le_one M Ψ D₀ T hT

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SquarefreeQuotientAction
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open NilpotentLieBCHGroup

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound) (p : ℝ) (B : ℕ) (hB : 0 < B)
  (hstable : M.SquarefreeGridStable p B)

noncomputable def squarefreeSpacePermute (e : ReplicatedPermutation bound) :
    (M.squarefreeModel p B hB hstable).Space → (M.squarefreeModel p B hB hstable).Space :=
  cosetMap _ _ (M.squarefreeRealPermute p B hB hstable e)
    (M.squarefreeRealPermute_lattice p B hB hstable e)

theorem squarefreeSpacePermute_mk (e : ReplicatedPermutation bound)
    (g : (M.squarefreeModel p B hB hstable).RealGroup) :
    M.squarefreeSpacePermute p B hB hstable e (QuotientGroup.mk g) =
      QuotientGroup.mk (M.squarefreeRealPermute p B hB hstable e g) := rfl

theorem squarefreeSpacePermute_one (x : (M.squarefreeModel p B hB hstable).Space) :
    M.squarefreeSpacePermute p B hB hstable 1 x = x := by
  induction x using Quotient.inductionOn with
  | h g => rw [M.squarefreeSpacePermute_mk, M.squarefreeRealPermute_one]

theorem squarefreeSpacePermute_mul (e f : ReplicatedPermutation bound)
    (x : (M.squarefreeModel p B hB hstable).Space) :
    M.squarefreeSpacePermute p B hB hstable (e * f) x =
      M.squarefreeSpacePermute p B hB hstable e (M.squarefreeSpacePermute p B hB hstable f x) := by
  induction x using Quotient.inductionOn with
  | h g =>
    rw [M.squarefreeSpacePermute_mk, M.squarefreeSpacePermute_mk,
      M.squarefreeSpacePermute_mk, M.squarefreeRealPermute_mul]

@[instance_reducible]
noncomputable def squarefreeSpaceAction :
    MulAction (ReplicatedPermutation bound) (M.squarefreeModel p B hB hstable).Space where
  smul := M.squarefreeSpacePermute p B hB hstable
  one_smul := M.squarefreeSpacePermute_one p B hB hstable
  mul_smul := M.squarefreeSpacePermute_mul p B hB hstable

theorem squarefreeSpacePermute_smul (e : ReplicatedPermutation bound)
    (g : (M.squarefreeModel p B hB hstable).RealGroup)
    (x : (M.squarefreeModel p B hB hstable).Space) :
    M.squarefreeSpacePermute p B hB hstable e (g • x) =
      M.squarefreeRealPermute p B hB hstable e g • M.squarefreeSpacePermute p B hB hstable e x :=
  cosetMap_smul _ _ _ _ _ _

theorem squarefreeSpacePermute_commutes_top (e : ReplicatedPermutation bound)
    (g : (M.squarefreeModel p B hB hstable).RealGroup)
    (hg : g ∈ (M.squarefreeModel p B hB hstable).filtration.realification.subgroup
      (Fintype.card (ReplicatedIndex bound))) (x : (M.squarefreeModel p B hB hstable).Space) :
    M.squarefreeSpacePermute p B hB hstable e (g • x) =
      g • M.squarefreeSpacePermute p B hB hstable e x := by
  rw [M.squarefreeSpacePermute_smul, M.squarefreeRealPermute_top p B hB hstable e g hg]

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.BufferedTranslationIncrement
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial

variable {m : ℕ}

theorem translation_cutoff_increment_bound (Ψ : PatchKernel m)
    (z g : PolynomialTranslationGroupOver ℝ (Fin m)) (β : Fin m → ℤ)
    {ε : ℝ} (hε : 0 ≤ ε) (hbase : ∀ i, |z.base i| ≤ ε) :
    |Ψ.value (fun i => (z * g).base i - (β i : ℝ)) -
      Ψ.value (fun i => g.base i - (β i : ℝ))| ≤ Ψ.lip * ε := by
  have hdist : dist (fun i => (z * g).base i - (β i : ℝ))
      (fun i => g.base i - (β i : ℝ)) ≤ ε := by
    apply (dist_pi_le_iff hε).mpr
    intro i
    simp only [Real.dist_eq, PolynomialTranslationGroupOver.base_mul, Pi.add_apply]
    rw [show z.base i + g.base i - (β i : ℝ) - (g.base i - (β i : ℝ)) = z.base i by ring]
    exact hbase i
  exact (Ψ.lipschitz.dist_le_mul _ _).trans
    (mul_le_mul_of_nonneg_left hdist Ψ.lip.coe_nonneg)

theorem bufferedTranslationTerm_increment_bound (Ψ : PatchKernel m)
    (D₀ : MvPolynomial (Fin m) ℝ)
    (z g : PolynomialTranslationGroupOver ℝ (Fin m)) (β : Fin m → ℤ)
    {d : ℕ} {M ε : ℝ} (hε : 0 ≤ ε) (hεsmall : ε ≤ 1 / 4)
    (hdegree : D₀.totalDegree ≤ d) (hD : realPolynomialMass D₀ ≤ M)
    (hbase : ∀ i, |z.base i| ≤ ε)
    (heval : ∀ x : Fin m → ℝ, (∀ i, |x i| ≤ 1) → |eval x z.polynomial| ≤ ε) :
    ‖bufferedTranslationTerm Ψ D₀ (z * g) β - bufferedTranslationTerm Ψ D₀ g β‖ ≤
      (Ψ.lip + (2 * Real.pi) * (1 + M * m * d)) * ε := by
  let a := Ψ.value (fun i => (z * g).base i - (β i : ℝ))
  let b := Ψ.value (fun i => g.base i - (β i : ℝ))
  let v : ℂ := Real.fourierChar (translationPhaseArgument D₀ (z * g) (fun i => (β i : ℝ)))
  let u : ℂ := Real.fourierChar (translationPhaseArgument D₀ g (fun i => (β i : ℝ)))
  have hv : ‖v‖ = 1 := Circle.norm_coe _
  have hdiff : |a - b| ≤ Ψ.lip * ε := translation_cutoff_increment_bound Ψ z g β hε hbase
  have hM : 0 ≤ M := (realPolynomialMass_nonneg D₀).trans hD
  change ‖(a : ℂ) * v - (b : ℂ) * u‖ ≤ _
  by_cases hb : b = 0
  · rw [hb, Complex.ofReal_zero, zero_mul, sub_zero, norm_mul, hv, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    have ha : |a| ≤ Ψ.lip * ε := by simpa only [hb, sub_zero] using hdiff
    apply ha.trans
    have hn : 0 ≤ (2 * Real.pi) * (1 + M * m * d) := by positivity
    nlinarith
  · have hres (i : Fin m) : |(β i : ℝ) - g.base i| ≤ 1 / 4 := by
      rw [abs_sub_comm]
      exact Ψ.support _ hb i
    have he : |eval ((fun i => (β i : ℝ)) - g.base) z.polynomial| ≤ ε :=
      heval _ (fun i => (hres i).trans (by norm_num))
    have hc : ‖v - u‖ ≤ (2 * Real.pi) * (1 + M * m * d) * ε := by
      simpa only [Fintype.card_fin] using
        translationPhaseCharacter_left_increment_quarter_point_bound D₀ z g
          (fun i => (β i : ℝ)) hε hεsmall hdegree hD hres hbase he
    have hid : (a : ℂ) * v - (b : ℂ) * u = ((a - b : ℝ) : ℂ) * v + (b : ℂ) * (v - u) := by
      push_cast
      ring
    rw [hid]
    have h1 : ‖((a - b : ℝ) : ℂ) * v‖ ≤ Ψ.lip * ε := by
      simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, hv, mul_one] using hdiff
    have h2 : ‖(b : ℂ) * (v - u)‖ ≤ (2 * Real.pi) * (1 + M * m * d) * ε := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Ψ.nonneg _)]
      exact (mul_le_mul_of_nonneg_right (Ψ.le_one _) (norm_nonneg _)).trans
        (by simpa only [one_mul] using hc)
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SquarefreeActionMetric
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct

theorem nativeMap_dist_le
    {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)] {s t d e : ℕ}
    (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M t e)
    (φ : L →ₗ⁅ℚ⁆ M)
    (hlattice : D.lattice ≤ E.lattice.comap (mapOfSteps
      (hL := D.filtration.lowerCentralSeries_eq_bot) (hM := E.filtration.lowerCentralSeries_eq_bot) φ))
    {p : ℝ} (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p) (hE : E.GeometryComplexityLE p)
    (hφ : ∀ i j, rationalLogHeight (E.basis.repr (φ (D.basis j)) i) ≤ p)
    (u v : D.RealGroup) :
    letI := D.metricSpace
    letI := E.metricSpace
    dist (QuotientGroup.mk (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := E.filtration.lowerCentralSeries_eq_bot) φ u) : E.Space)
      (QuotientGroup.mk (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := E.filtration.lowerCentralSeries_eq_bot) φ v)) ≤
          Real.exp ((p + 3) ^ 2) * dist (QuotientGroup.mk u : D.Space) (QuotientGroup.mk v) := by
  let := D.metricSpace
  let := E.metricSpace
  let := realificationQuotientMetricSpace D.basis D.lattice D.grid D.grid_pos D.outer_grid
  let := realificationQuotientMetricSpace E.basis E.lattice E.grid E.grid_pos E.outer_grid
  obtain ⟨K, _, hK, hLip⟩ := exists_realificationMap_quotient_lipschitz_exp_bound
    D.basis E.basis φ D.lattice E.lattice hlattice
    D.grid E.grid D.grid_pos E.grid_pos D.outer_grid E.outer_grid ⌈Real.exp p⌉₊
    (by linarith : 0 ≤ p + 1)
    (by simpa only [Fintype.card_fin] using hD.1.trans (by linarith : p ≤ p + 1))
    (by simpa only [Fintype.card_fin] using hE.1.trans (by linarith : p ≤ p + 1))
    (ceil_exp_le_exp_add_one hp) (fun i j => rationalHeightLE_ceil_exp (hφ i j))
  have hd := hLip.dist_le_mul (QuotientGroup.mk u) (QuotientGroup.mk v)
  change dist (QuotientGroup.mk (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := E.filtration.lowerCentralSeries_eq_bot) φ u) : E.Space)
    (QuotientGroup.mk (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := E.filtration.lowerCentralSeries_eq_bot) φ v)) ≤
        (K : ℝ) * dist (QuotientGroup.mk u : D.Space) (QuotientGroup.mk v) at hd
  apply hd.trans
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  simpa only [show p + 1 + 2 = p + 3 by ring] using hK

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound)

theorem squarefreeFinBasis_permute (p : ℝ) (e : ReplicatedPermutation bound)
    (j : Fin (Fintype.card M.SquarefreeBasisIndex)) :
    ∃ k, M.filtration.replicatedLiePermute e (M.squarefreeFinBasis p j) = M.squarefreeFinBasis p k := by
  obtain ⟨k, hk⟩ := M.squarefreeBasis_permute p (replicatedPermutation bound e)
    (replicatedPermutation_block bound e) ((Fintype.equivFin M.SquarefreeBasisIndex).symm j)
  refine ⟨Fintype.equivFin M.SquarefreeBasisIndex k, ?_⟩
  simpa only [squarefreeFinBasis, Basis.reindex_apply, Equiv.symm_apply_apply,
    MultidegreeLieFiltration.replicatedLiePermute] using hk

theorem squarefreePermute_coordinate_height (p : ℝ) (e : ReplicatedPermutation bound)
    {q : ℝ} (hq : 0 ≤ q) (i j : Fin (Fintype.card M.SquarefreeBasisIndex)) :
    rationalLogHeight ((M.squarefreeFinBasis p).repr
      (M.filtration.replicatedLiePermute e (M.squarefreeFinBasis p j)) i) ≤ q := by
  obtain ⟨k, hk⟩ := M.squarefreeFinBasis_permute p e j
  rw [hk]
  simp only [Basis.repr_self, Finsupp.single_apply]
  split_ifs <;> simpa [rationalLogHeight] using hq

variable (p : ℝ) (B : ℕ) (hB : 0 < B) (hstable : M.SquarefreeGridStable p B)
  [TopologicalSpace (ℝ ⊗[ℚ] M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1))]
  [T2Space (ℝ ⊗[ℚ] M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1))]

theorem squarefreeSpacePermute_lipschitz {q : ℝ} (hq : 0 ≤ q)
    (hE : (M.squarefreeModel p B hB hstable).GeometryComplexityLE q)
    (e : ReplicatedPermutation bound) :
    letI := (M.squarefreeModel p B hB hstable).metricSpace
    LipschitzWith ⟨Real.exp ((q + 3) ^ 2), (Real.exp_pos _).le⟩
      (M.squarefreeSpacePermute p B hB hstable e) := by
  let := (M.squarefreeModel p B hB hstable).metricSpace
  apply LipschitzWith.of_dist_le_mul
  intro x y
  induction x using Quotient.inductionOn with
  | h x =>
    induction y using Quotient.inductionOn with
    | h y =>
      exact nativeMap_dist_le (M.squarefreeModel p B hB hstable) (M.squarefreeModel p B hB hstable)
        (M.filtration.replicatedLiePermute e).toLieHom
        (fun g hg => (M.squarefreeLattice_permute p B hstable (replicatedPermutation bound e)
          (replicatedPermutation_block bound e) g).mpr hg)
        hq hE hE (M.squarefreePermute_coordinate_height p e hq) x y

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.WeightedTranslationBufferedCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial

variable {σ : Type*} [Fintype σ]

theorem weightedShearEmbedding_coordinate_row (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (a : PolynomialShearIndex (shearWeight w d)) :
    (∀ x, (polynomialShearBasis (R := ℚ) (shearWeight w d)).repr
      (weightedShearEmbedding w d x) a = 0) ∨
    ∃ i : WeightedBasisIndex w d, ∀ x,
      (polynomialShearBasis (R := ℚ) (shearWeight w d)).repr
        (weightedShearEmbedding w d x) a = (weightedBasis w d hw).repr x i := by
  classical
  rcases a with ⟨i, a, ha⟩
  cases i with
  | inl i =>
      by_cases ha0 : a = 0
      · right
        refine ⟨Sum.inl i, fun x => ?_⟩
        rw [polynomialShearBasis_repr, weightedBasis_repr_inl]
        change (shearDerivation x.val (X (Sum.inl i))).coeff a = _
        rw [shearDerivation_X_inl, ha0]
        simp
      · left
        intro x
        rw [polynomialShearBasis_repr]
        change (shearDerivation x.val (X (Sum.inl i))).coeff a = 0
        rw [shearDerivation_X_inl]
        simp [MvPolynomial.coeff_C, Ne.symm ha0]
  | inr u =>
      by_cases hb : ∃ b : σ →₀ ℕ, b.mapDomain Sum.inl = a
      · obtain ⟨b, rfl⟩ := hb
        have hweight : Finsupp.weight (shearWeight w d) (b.mapDomain Sum.inl) =
            Finsupp.weight w b := by
          change Finsupp.linearCombination ℕ (shearWeight w d) (b.mapDomain Sum.inl) =
            Finsupp.linearCombination ℕ w b
          rw [Finsupp.linearCombination_mapDomain]
          rfl
        have hb : Finsupp.weight w b < d := by
          change Finsupp.weight (shearWeight w d) (b.mapDomain Sum.inl) + 1 ≤ d at ha
          rw [hweight] at ha
          omega
        right
        refine ⟨Sum.inr ⟨b, hb⟩, fun x => ?_⟩
        rw [polynomialShearBasis_repr, weightedBasis_repr_inr]
        change (shearDerivation x.val (X (Sum.inr u))).coeff (b.mapDomain Sum.inl) = _
        rw [shearDerivation_X_inr, coeff_rename_mapDomain Sum.inl Sum.inl_injective]
      · left
        intro x
        rw [polynomialShearBasis_repr]
        change (shearDerivation x.val (X (Sum.inr u))).coeff a = 0
        rw [shearDerivation_X_inr]
        apply coeff_rename_eq_zero
        intro b hba
        exact (hb ⟨b, hba⟩).elim

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3

open Module
open scoped TensorProduct

variable {ι κ L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]

theorem realificationLieHom_repr_zero (e : Basis κ ℚ M) (φ : L →ₗ⁅ℚ⁆ M)
    (k : κ) (h : ∀ x, e.repr (φ x) k = 0) (x : ℝ ⊗[ℚ] L) :
    (e.baseChange ℝ).repr (realificationLieHom φ x) k = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul r x => simp only [realificationLieHom_tmul, Basis.baseChange_repr_tmul, h, zero_smul]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy, add_zero]

theorem realificationLieHom_repr_coordinate (e : Basis ι ℚ L) (f : Basis κ ℚ M)
    (φ : L →ₗ⁅ℚ⁆ M) (k : κ) (i : ι)
    (h : ∀ x, f.repr (φ x) k = e.repr x i) (x : ℝ ⊗[ℚ] L) :
    (f.baseChange ℝ).repr (realificationLieHom φ x) k = (e.baseChange ℝ).repr x i := by
  induction x using TensorProduct.inductionOn with
  | tmul r x => simp only [realificationLieHom_tmul, Basis.baseChange_repr_tmul, h]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct

namespace PolynomialTranslationLie

variable {σ : Type*} [Fintype σ]

theorem realShearEmbedding_repr (w : σ → ℕ) (d : ℕ)
    (x : ℝ ⊗[ℚ] weightedSubalgebra w d) (a : PolynomialShearIndex (shearWeight w d)) :
    (polynomialShearBasis (R := ℝ) (shearWeight w d)).repr (realShearEmbedding w d x) a =
      ((polynomialShearBasis (R := ℚ) (shearWeight w d)).baseChange ℝ).repr
        (realificationLieHom (weightedShearEmbedding w d) x) a := by
  exact congrArg (fun c => c a) (polynomialShearRealificationEquiv_repr (shearWeight w d)
    (realificationLieHom (weightedShearEmbedding w d) x))

theorem realShearEmbedding_coordinate_row (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (a : PolynomialShearIndex (shearWeight w d)) :
    (∀ x, (polynomialShearBasis (R := ℝ) (shearWeight w d)).repr
      (realShearEmbedding w d x) a = 0) ∨
    ∃ i : WeightedBasisIndex w d, ∀ x,
      (polynomialShearBasis (R := ℝ) (shearWeight w d)).repr
        (realShearEmbedding w d x) a = ((weightedBasis w d hw).baseChange ℝ).repr x i := by
  rcases weightedShearEmbedding_coordinate_row w d hw a with hzero | ⟨i, hi⟩
  · left
    intro x
    rw [realShearEmbedding_repr]
    exact realificationLieHom_repr_zero (polynomialShearBasis (shearWeight w d))
      (weightedShearEmbedding w d) a hzero x
  · right
    refine ⟨i, fun x => ?_⟩
    rw [realShearEmbedding_repr]
    exact realificationLieHom_repr_coordinate (weightedBasis w d hw)
      (polynomialShearBasis (shearWeight w d)) (weightedShearEmbedding w d) a i hi x

theorem realShearEmbedding_coordinate_abs_le (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (x : ℝ ⊗[ℚ] weightedSubalgebra w d)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hx : ∀ i, |((weightedBasis w d hw).baseChange ℝ).repr x i| ≤ δ)
    (a : PolynomialShearIndex (shearWeight w d)) :
    |(polynomialShearBasis (R := ℝ) (shearWeight w d)).repr (realShearEmbedding w d x) a| ≤
      δ := by
  rcases realShearEmbedding_coordinate_row w d hw a with hzero | ⟨i, hi⟩
  · simpa only [hzero x, abs_zero] using hδ
  · rw [hi x]
    exact hx i

theorem realShearEmbedding_coefficient_abs_le (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (x : ℝ ⊗[ℚ] weightedSubalgebra w d)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hx : ∀ i, |((weightedBasis w d hw).baseChange ℝ).repr x i| ≤ δ)
    (i : σ ⊕ Unit) (a : (σ ⊕ Unit) →₀ ℕ) :
    |((realShearEmbedding w d x).val (MvPolynomial.X i)).coeff a| ≤ δ := by
  by_cases ha : Finsupp.weight (shearWeight w d) a + 1 ≤ shearWeight w d i
  · exact realShearEmbedding_coordinate_abs_le w d hw x hδ hx ⟨i, a, ha⟩
  · have hz : ((realShearEmbedding w d x).val (MvPolynomial.X i)).coeff a = 0 := by
      by_contra hne
      exact ha ((realShearEmbedding w d x).property i (MvPolynomial.mem_support_iff.mpr hne))
    simpa only [hz, abs_zero] using hδ

end PolynomialTranslationLie
end Erdos3

end

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial Module NilpotentLieBCHGroup
open scoped NNReal TensorProduct

variable {σ : Type*} [Fintype σ]

theorem bchRealTranslation_inverse_action_X (w : σ → ℕ) (d : ℕ)
    (hwd : ∀ i, w i ≤ d) (g : (weightedFiltration w d hwd).realification.Group)
    (i : σ ⊕ Unit) :
    (PolynomialTranslationGroupOver.actionMonoidHom (bchRealTranslationHom w d hwd g)).symm (X i) =
      polynomialShearExp (-(realShearEmbedding w d g.coord)) (X i) := by
  calc
    _ = PolynomialTranslationGroupOver.actionMonoidHom
        (bchRealTranslationHom w d hwd g⁻¹) (X i) := by
      rw [map_inv, map_inv]
      rfl
    _ = (weightedShearRealGroupHom w d hwd g⁻¹).val (X i) := by
      rw [bchRealTranslationHom_action]
    _ = _ := by
      change polynomialShearExp (realShearEmbedding w d g⁻¹.coord) (X i) = _
      rw [coord_inv, map_neg]

theorem bchRealTranslation_bounds_of_shear_coordinates (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (hd : 0 < d) (hwd : ∀ i, w i ≤ d)
    (g : (weightedFiltration w d hwd).realification.Group)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδone : δ ≤ 1)
    (hg : ∀ a, |(polynomialShearBasis (R := ℝ) (shearWeight w d)).repr
      (realShearEmbedding w d g.coord) a| ≤ δ) :
    let K := polynomialShearDisplacementBound d (Fintype.card (σ ⊕ Unit)) 1
    (∀ i, |(bchRealTranslationHom w d hwd g).base i| ≤ (K : ℝ) * δ) ∧
      ∀ x : σ → ℝ, (∀ i, |x i| ≤ 1) →
        |eval x (bchRealTranslationHom w d hwd g).polynomial| ≤ (K : ℝ) * δ := by
  let K := polynomialShearDisplacementBound d (Fintype.card (σ ⊕ Unit)) 1
  have hpos : ∀ i, 1 ≤ shearWeight w d i := by
    intro i; cases i with
    | inl i => exact hw i
    | inr _ => exact hd
  have hgn (a) : |(polynomialShearBasis (R := ℝ) (shearWeight w d)).repr
      (-(realShearEmbedding w d g.coord)) a| ≤ δ := by
    simpa only [map_neg, Finsupp.neg_apply, abs_neg] using hg a
  have hpoint (x : σ → ℝ) (hx : ∀ i, |x i| ≤ 1) (i : σ ⊕ Unit) :
      |eval (Sum.elim x (fun _ : Unit => (0 : ℝ)))
        ((PolynomialTranslationGroupOver.actionMonoidHom
          (bchRealTranslationHom w d hwd g)).symm (X i)) -
        Sum.elim x (fun _ : Unit => (0 : ℝ)) i| ≤ (K : ℝ) * δ := by
    rw [bchRealTranslation_inverse_action_X]
    have hh := polynomialShearExp_X_displacement (-(realShearEmbedding w d g.coord))
      hpos (shearWeight_le w d hwd) hδ hδone le_rfl hgn
      (Sum.elim x (fun _ : Unit => (0 : ℝ))) (by
        intro j; cases j with
        | inl j => exact hx j
        | inr _ => simp) i
    convert hh using 1
    · simp only [aeval_eq_eval]
    · simp [K, polynomialShearDisplacementBound, mul_assoc, mul_left_comm, mul_comm]
  constructor
  · intro i
    have hh := hpoint 0 (by simp) (Sum.inl i)
    rw [PolynomialTranslationGroupOver.action_inverse_X_inl_eval] at hh
    simpa [K] using hh
  · intro x hx
    have hh := hpoint x hx (Sum.inr ())
    rw [PolynomialTranslationGroupOver.action_inverse_X_inr_eval] at hh
    simpa [K] using hh

section Metric

variable (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
  [Fintype (WeightedBasisIndex w d)]
  [TopologicalSpace (ℝ ⊗[ℚ] weightedSubalgebra w d)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] weightedSubalgebra w d)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] weightedSubalgebra w d)]
  [T2Space (ℝ ⊗[ℚ] weightedSubalgebra w d)]

theorem weightedBasis_real_log_coordinates_bound (hwd : ∀ i, w i ≤ d)
    (g : (weightedFiltration w d hwd).realification.Group) :
    letI := rightMetricSpace
      (hnil := (weightedFiltration w d hwd).realification.lowerCentralSeries_eq_bot)
      ((weightedOrderedBasis w d hw).baseChange ℝ)
    let C := bchLogMetricConstant d (Fintype.card (WeightedBasisIndex w d)) (2*d+1) 1
    (C : ℝ) * dist 1 g < 1 →
      ∀ a, |((weightedBasis w d hw).baseChange ℝ).repr g.coord a| ≤ (C : ℝ) * dist 1 g := by
  let := rightMetricSpace
    (hnil := (weightedFiltration w d hwd).realification.lowerCentralSeries_eq_bot)
    ((weightedOrderedBasis w d hw).baseChange ℝ)
  let C := bchLogMetricConstant d (Fintype.card (WeightedBasisIndex w d)) (2*d+1) 1
  dsimp only
  intro hnear a
  have hlog : ‖basisHomeomorph ((weightedOrderedBasis w d hw).baseChange ℝ) g‖ ≤
      (C : ℝ) * dist 1 g := by
    have hh := norm_coordinates_le_of_near_one
      (hnil := (weightedFiltration w d hwd).realification.lowerCentralSeries_eq_bot)
      ((weightedOrderedBasis w d hw).baseChange ℝ)
      (lieStructureConstants (weightedOrderedBasis w d hw))
      (fun i j k => (realLieBasis_structure (weightedOrderedBasis w d hw) i j k).symm)
      (weightedOrderedBasis_structure_height w d hw) 1 le_rfl g
    simp only [Fintype.card_fin, NNReal.coe_one] at hh
    exact hh hnear
  have hh := (norm_le_pi_norm
    (basisHomeomorph ((weightedOrderedBasis w d hw).baseChange ℝ) g)
    (weightedIndexOrder w d a)).trans hlog
  have he : (weightedOrderedBasis w d hw).baseChange ℝ =
      ((weightedBasis w d hw).baseChange ℝ).reindex (weightedIndexOrder w d) := by
    ext j
    simp only [weightedOrderedBasis, Basis.baseChange_apply, Basis.reindex_apply]
  simpa only [basisHomeomorph_apply, Basis.equivFun_apply, Real.norm_eq_abs,
    he, Basis.repr_reindex_apply, Equiv.symm_apply_apply] using hh

noncomputable def weightedTranslationDisplacementConstant (d n m : ℕ) : ℝ :=
  2 * ((polynomialShearDisplacementBound d (n+1) 1 : ℝ) + 1) *
    ((bchLogMetricConstant d m (2*d+1) 1 : ℝ) + 1)

theorem weightedTranslationDisplacementConstant_pos (d n m : ℕ) :
    0 < weightedTranslationDisplacementConstant d n m := by
  unfold weightedTranslationDisplacementConstant
  positivity

theorem bchRealTranslation_bounds_near_one (hd : 0 < d) (hwd : ∀ i, w i ≤ d)
    (g : (weightedFiltration w d hwd).realification.Group) :
    letI := rightMetricSpace
      (hnil := (weightedFiltration w d hwd).realification.lowerCentralSeries_eq_bot)
      ((weightedOrderedBasis w d hw).baseChange ℝ)
    let C := weightedTranslationDisplacementConstant d (Fintype.card σ)
      (Fintype.card (WeightedBasisIndex w d))
    dist 1 g ≤ 1 / C →
      (∀ i, |(bchRealTranslationHom w d hwd g).base i| ≤ C * dist 1 g) ∧
      ∀ x : σ → ℝ, (∀ i, |x i| ≤ 1) →
        |eval x (bchRealTranslationHom w d hwd g).polynomial| ≤ C * dist 1 g := by
  let := rightMetricSpace
    (hnil := (weightedFiltration w d hwd).realification.lowerCentralSeries_eq_bot)
    ((weightedOrderedBasis w d hw).baseChange ℝ)
  let K : ℝ := polynomialShearDisplacementBound d (Fintype.card σ + 1) 1
  let L : ℝ := bchLogMetricConstant d (Fintype.card (WeightedBasisIndex w d)) (2*d+1) 1
  let C := weightedTranslationDisplacementConstant d (Fintype.card σ)
    (Fintype.card (WeightedBasisIndex w d))
  have hK : 0 ≤ K := NNReal.coe_nonneg _
  have hL : 0 ≤ L := NNReal.coe_nonneg _
  have hC : 0 < C := weightedTranslationDisplacementConstant_pos _ _ _
  have hCeq : C = 2 * (K+1) * (L+1) := rfl
  have hLC : 2 * L ≤ C := by nlinarith [mul_nonneg hK hL]
  have hKC : K * L ≤ C := by nlinarith [mul_nonneg hK hL]
  dsimp only
  intro hnear
  have hdist : 0 ≤ dist 1 g := dist_nonneg
  have hCd : C * dist 1 g ≤ 1 := by
    have hh := (le_div_iff₀ hC).mp hnear
    simpa only [mul_comm] using hh
  have hlognear : L * dist 1 g < 1 := by
    have hh := mul_le_mul_of_nonneg_right hLC hdist
    nlinarith
  have hcoords := weightedBasis_real_log_coordinates_bound w d hw hwd g hlognear
  have hshear := realShearEmbedding_coordinate_abs_le w d hw g.coord
    (mul_nonneg hL hdist) hcoords
  have hbounds := bchRealTranslation_bounds_of_shear_coordinates w d hw hd hwd g
    (mul_nonneg hL hdist) hlognear.le hshear
  have hprod : K * (L * dist 1 g) ≤ C * dist 1 g := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hKC hdist
  constructor
  · intro i
    apply le_trans ?_ hprod
    simpa [K] using hbounds.1 i
  · intro x hx
    apply le_trans ?_ hprod
    simpa [K] using hbounds.2 x hx

end Metric

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial Module
open scoped NNReal TensorProduct

variable {m : ℕ}

theorem buffered_translation_term_of_shear_coordinates
    (w : Fin m → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hd : 0 < d)
    (hwd : ∀ i, w i ≤ d) (Ψ : PatchKernel m) (D₀ : MvPolynomial (Fin m) ℝ)
    {M : ℝ} (hdegree : D₀.totalDegree ≤ d) (hD : realPolynomialMass D₀ ≤ M)
    (z g : (weightedFiltration w d hwd).realification.Group)
    (β : Fin m → ℤ) {δ : ℝ} (hδ : 0 ≤ δ) (hδone : δ ≤ 1)
    (hz : ∀ a, |(polynomialShearBasis (R := ℝ) (shearWeight w d)).repr
      (realShearEmbedding w d z.coord) a| ≤ δ)
    (hsmall : (polynomialShearDisplacementBound d (Fintype.card (Fin m ⊕ Unit)) 1 : ℝ) * δ ≤ 1 / 4) :
    ‖bufferedTranslationTerm Ψ D₀ (bchRealTranslationHom w d hwd (z * g)) β -
      bufferedTranslationTerm Ψ D₀ (bchRealTranslationHom w d hwd g) β‖ ≤
      (Ψ.lip + (2 * Real.pi) * (1 + M * m * d)) *
        (polynomialShearDisplacementBound d (Fintype.card (Fin m ⊕ Unit)) 1 : ℝ) * δ := by
  obtain ⟨hbase, heval⟩ := bchRealTranslation_bounds_of_shear_coordinates w d hw hd hwd
    z hδ hδone hz
  rw [map_mul]
  have h := bufferedTranslationTerm_increment_bound Ψ D₀
    (bchRealTranslationHom w d hwd z) (bchRealTranslationHom w d hwd g) β
    (mul_nonneg (NNReal.coe_nonneg _) hδ) hsmall hdegree hD hbase heval
  exact h.trans_eq (by ring)

end Erdos3.PolynomialTranslationLie

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.MajorTranslationPureFactorValues
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial
open scoped TensorProduct

theorem translationShear_derivation_rename_eq_zero
    {σ : Type*} {w : σ ⊕ Unit → ℕ}
    (D : PolynomialShearLieAlgebra w ℝ)
    (hD : ∀ i, D.val (X (Sum.inl i)) = 0) (P : MvPolynomial σ ℝ) :
    D.val (rename Sum.inl P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ, add_zero]
  | mul_X P i hP =>
    simp only [map_mul, rename_X, D.val.leibniz, hD, hP, smul_zero, add_zero]

namespace PolynomialTranslationLie

variable {B : Type*} [Fintype B]

theorem bchRealTranslationHom_pure_base_of_shape
    (w : B → ℕ) (d : ℕ) (hwd : ∀ i, w i ≤ d)
    (v : ℝ ⊗[ℚ] weightedSubalgebra w d) (b : B → ℝ)
    (hb : ∀ i, (realShearEmbedding w d v).val (X (Sum.inl i)) = C (b i))
    (hP : (realShearEmbedding w d v).val (X (Sum.inr ())) = 0) :
    bchRealTranslationHom w d hwd ⟨v⟩ = ⟨b, 0⟩ := by
  apply PolynomialTranslationGroupOver.actionMonoidHom_injective
  rw [bchRealTranslationHom_action]
  change (polynomialShearExpAut (realShearEmbedding w d v)).val = _
  have h := PolynomialTranslationGroupOver.action_eq_of_shape
    (polynomialShearExpAut (realShearEmbedding w d v)).val b 0
    (fun i => polynomialShearExp_X_of_derivation_eq_C _ _ _ (hb i)) ?_
  · simpa only [PolynomialTranslationGroupOver.actionElement, map_zero] using h.symm
  · change polynomialShearExp (realShearEmbedding w d v) (X (Sum.inr ())) = _
    simpa only [map_zero] using polynomialShearExp_X_of_derivation_eq_C
      (realShearEmbedding w d v) (Sum.inr ()) 0 (by simpa only [map_zero] using hP)

theorem bchRealTranslationHom_pure_polynomial_of_shape
    (w : B → ℕ) (d : ℕ) (hwd : ∀ i, w i ≤ d)
    (v : ℝ ⊗[ℚ] weightedSubalgebra w d) (P : MvPolynomial B ℝ)
    (hb : ∀ i, (realShearEmbedding w d v).val (X (Sum.inl i)) = 0)
    (hP : (realShearEmbedding w d v).val (X (Sum.inr ())) = rename Sum.inl P) :
    bchRealTranslationHom w d hwd ⟨v⟩ = ⟨0, P⟩ := by
  apply PolynomialTranslationGroupOver.actionMonoidHom_injective
  rw [bchRealTranslationHom_action]
  change (polynomialShearExpAut (realShearEmbedding w d v)).val = _
  have hsq : ((realShearEmbedding w d v).val.toLinearMap ^ 2) (X (Sum.inr ())) = 0 := by
    change (realShearEmbedding w d v).val ((realShearEmbedding w d v).val (X (Sum.inr ()))) = 0
    rw [hP]
    exact translationShear_derivation_rename_eq_zero _ hb P
  have h := PolynomialTranslationGroupOver.action_eq_of_shape
    (polynomialShearExpAut (realShearEmbedding w d v)).val 0 P
    (fun i => polynomialShearExp_X_of_derivation_eq_C _ _ _
      (by simpa only [Pi.zero_apply, map_zero] using hb i))
    (by change polynomialShearExp _ _ = _
        rw [polynomialShearExp_eq_add_of_sq_eq_zero _ hsq, hP])
  simpa only [PolynomialTranslationGroupOver.actionElement, neg_zero,
    polynomialTranslate_zero_ring] using h.symm

end PolynomialTranslationLie
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeSpaceMap
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct NNReal

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s t d e : ℕ} (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M t e)
  (φ : L →ₗ⁅ℚ⁆ M)
  (hφ : D.lattice ≤ E.lattice.comap (mapOfSteps
    (hL := D.filtration.lowerCentralSeries_eq_bot) (hM := E.filtration.lowerCentralSeries_eq_bot) φ))

noncomputable def nativeSpaceMap : D.Space → E.Space :=
  cosetMap D.realLattice E.realLattice
    (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := E.filtration.lowerCentralSeries_eq_bot) φ)
    (realificationMap_subgroup φ D.lattice E.lattice hφ)

theorem nativeSpaceMap_mk (x : D.RealGroup) :
    D.nativeSpaceMap E φ hφ (QuotientGroup.mk x) =
      QuotientGroup.mk (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := E.filtration.lowerCentralSeries_eq_bot) φ x) := rfl

theorem nativeSpaceMap_smul (z : D.RealGroup) (x : D.Space) :
    D.nativeSpaceMap E φ hφ (z • x) =
      realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := E.filtration.lowerCentralSeries_eq_bot) φ z • D.nativeSpaceMap E φ hφ x :=
  cosetMap_smul _ _ _ _ z x

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]

theorem nativeSpaceMap_lipschitz {p : ℝ} (hp : 0 ≤ p)
    (hD : D.GeometryComplexityLE p) (hE : E.GeometryComplexityLE p)
    (hentries : ∀ i j, rationalLogHeight (E.basis.repr (φ (D.basis j)) i) ≤ p) :
    letI := D.metricSpace
    letI := E.metricSpace
    LipschitzWith ⟨Real.exp ((p + 3) ^ 2), (Real.exp_pos _).le⟩ (D.nativeSpaceMap E φ hφ) := by
  let := D.metricSpace
  let := E.metricSpace
  apply LipschitzWith.of_dist_le_mul
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro u v
  exact D.nativeMap_dist_le E φ hφ hp hD hE hentries u v

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.WeightedTranslationRealPureFactors
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial Module
open scoped TensorProduct

variable {σ : Type*} [Fintype σ]

noncomputable def baseRealElement (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
    (b : σ → ℝ) : ℝ ⊗[ℚ] weightedSubalgebra w d := by
  letI := weightedBasisIndex_finite w d hw
  exact ((weightedBasis w d hw).baseChange ℝ).equivFun.symm (Sum.elim b (fun _ => 0))

noncomputable def polynomialRealElement (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
    (P : weightedSupportLT (R := ℝ) w d) : ℝ ⊗[ℚ] weightedSubalgebra w d := by
  letI := weightedBasisIndex_finite w d hw
  exact ((weightedBasis w d hw).baseChange ℝ).equivFun.symm
    (Sum.elim (fun _ => 0) (fun a => P.val.coeff a.val))

@[simp] theorem baseRealElement_repr (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
    (b : σ → ℝ) (a : WeightedBasisIndex w d) :
    ((weightedBasis w d hw).baseChange ℝ).repr (baseRealElement w d hw b) a =
      Sum.elim b (fun _ => 0) a := by
  let := weightedBasisIndex_finite w d hw
  exact congrFun (((weightedBasis w d hw).baseChange ℝ).equivFun.apply_symm_apply _) a

@[simp] theorem polynomialRealElement_repr (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
    (P : weightedSupportLT (R := ℝ) w d) (a : WeightedBasisIndex w d) :
    ((weightedBasis w d hw).baseChange ℝ).repr (polynomialRealElement w d hw P) a =
      Sum.elim (fun _ => 0) (fun a => P.val.coeff a.val) a := by
  let := weightedBasisIndex_finite w d hw
  exact congrFun (((weightedBasis w d hw).baseChange ℝ).equivFun.apply_symm_apply _) a

theorem realShearEmbedding_base_coeff (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
    (x : ℝ ⊗[ℚ] weightedSubalgebra w d) (i : σ) :
    ((realShearEmbedding w d x).val (X (Sum.inl i))).coeff 0 =
      ((weightedBasis w d hw).baseChange ℝ).repr x (Sum.inl i) := by
  let a : PolynomialShearIndex (shearWeight w d) := ⟨Sum.inl i, 0, by
    change Finsupp.weight (shearWeight w d) 0 + 1 ≤ w i
    simpa using Nat.succ_le_of_lt (hw i)⟩
  change (polynomialShearBasis (R := ℝ) (shearWeight w d)).repr (realShearEmbedding w d x) a = _
  rw [realShearEmbedding_repr]
  apply realificationLieHom_repr_coordinate (weightedBasis w d hw) _ _ a (Sum.inl i) _ x
  intro y
  rw [polynomialShearBasis_repr, weightedBasis_repr_inl]
  change (shearDerivation y.val (X (Sum.inl i))).coeff 0 = _
  rw [shearDerivation_X_inl]
  simp

theorem realShearEmbedding_extra_coeff (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
    (x : ℝ ⊗[ℚ] weightedSubalgebra w d)
    (a : {a : σ →₀ ℕ | Finsupp.weight w a < d}) :
    ((realShearEmbedding w d x).val (X (Sum.inr ()))).coeff (a.val.mapDomain Sum.inl) =
      ((weightedBasis w d hw).baseChange ℝ).repr x (Sum.inr a) := by
  have hweight : Finsupp.weight (shearWeight w d) (a.val.mapDomain Sum.inl) =
      Finsupp.weight w a.val := by
    change Finsupp.linearCombination ℕ (shearWeight w d) (a.val.mapDomain Sum.inl) = _
    rw [Finsupp.linearCombination_mapDomain]
    rfl
  let j : PolynomialShearIndex (shearWeight w d) := ⟨Sum.inr (), a.val.mapDomain Sum.inl, by
    change Finsupp.weight (shearWeight w d) (a.val.mapDomain Sum.inl) + 1 ≤ d
    rw [hweight]
    exact a.property⟩
  change (polynomialShearBasis (R := ℝ) (shearWeight w d)).repr (realShearEmbedding w d x) j = _
  rw [realShearEmbedding_repr]
  apply realificationLieHom_repr_coordinate (weightedBasis w d hw) _ _ j (Sum.inr a) _ x
  intro y
  rw [polynomialShearBasis_repr, weightedBasis_repr_inr]
  change (shearDerivation y.val (X (Sum.inr ()))).coeff (a.val.mapDomain Sum.inl) = _
  rw [shearDerivation_X_inr, coeff_rename_mapDomain Sum.inl Sum.inl_injective]

theorem realShearEmbedding_polynomial_mem (w : σ → ℕ) (d : ℕ)
    (x : ℝ ⊗[ℚ] weightedSubalgebra w d) (P : MvPolynomial σ ℝ)
    (hP : (realShearEmbedding w d x).val (X (Sum.inr ())) = rename Sum.inl P) :
    P ∈ weightedSupportLT w d := by
  intro a ha
  have hcoeff : ((realShearEmbedding w d x).val (X (Sum.inr ()))).coeff
      (a.mapDomain Sum.inl) ≠ 0 := by
    rw [hP, coeff_rename_mapDomain Sum.inl Sum.inl_injective]
    exact MvPolynomial.mem_support_iff.mp ha
  have h := (realShearEmbedding w d x).property (Sum.inr ())
    (MvPolynomial.mem_support_iff.mpr hcoeff)
  change Finsupp.weight (shearWeight w d) (a.mapDomain Sum.inl) + 1 ≤ d at h
  change Finsupp.weight w a < d
  change Finsupp.linearCombination ℕ (shearWeight w d) (a.mapDomain Sum.inl) + 1 ≤ d at h
  rw [Finsupp.linearCombination_mapDomain] at h
  exact h

theorem realShearEmbedding_shape_of_coordinates (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (x : ℝ ⊗[ℚ] weightedSubalgebra w d)
    (b : σ → ℝ) (P : weightedSupportLT (R := ℝ) w d)
    (hb : ∀ i, ((weightedBasis w d hw).baseChange ℝ).repr x (Sum.inl i) = b i)
    (hP : ∀ a, ((weightedBasis w d hw).baseChange ℝ).repr x (Sum.inr a) = P.val.coeff a.val) :
    (∀ i, (realShearEmbedding w d x).val (X (Sum.inl i)) = C (b i)) ∧
      (realShearEmbedding w d x).val (X (Sum.inr ())) = rename Sum.inl P.val := by
  classical
  obtain ⟨b', P', hb', hP'⟩ := realShearEmbedding_shape w d x
  have hbq (i : σ) : b' i = b i := by
    have h := realShearEmbedding_base_coeff w d hw x i
    rw [hb', hb] at h
    simpa using h
  have hPq : P' = P.val := by
    have hmem := realShearEmbedding_polynomial_mem w d x P' hP'
    apply MvPolynomial.ext
    intro a
    by_cases ha : Finsupp.weight w a < d
    · have h := realShearEmbedding_extra_coeff w d hw x ⟨a, ha⟩
      rw [hP', coeff_rename_mapDomain Sum.inl Sum.inl_injective, hP] at h
      exact h
    · have hz (Q : MvPolynomial σ ℝ) (hQ : Q ∈ weightedSupportLT w d) : Q.coeff a = 0 := by
        by_contra hc
        exact ha (hQ (MvPolynomial.mem_support_iff.mpr hc))
      rw [hz P' hmem, hz P.val P.property]
  exact ⟨fun i => (hb' i).trans (congrArg C (hbq i)), hP'.trans (congrArg (rename Sum.inl) hPq)⟩

theorem baseRealElement_shear_base (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
    (b : σ → ℝ) (i : σ) :
    (realShearEmbedding w d (baseRealElement w d hw b)).val (X (Sum.inl i)) = C (b i) :=
  (realShearEmbedding_shape_of_coordinates w d hw _ b 0 (by simp) (by simp)).1 i

theorem baseRealElement_shear_extra (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
    (b : σ → ℝ) :
    (realShearEmbedding w d (baseRealElement w d hw b)).val (X (Sum.inr ())) = 0 := by
  simpa using (realShearEmbedding_shape_of_coordinates w d hw
    (baseRealElement w d hw b) b 0 (by simp) (by simp)).2

theorem polynomialRealElement_shear_base (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
    (P : weightedSupportLT (R := ℝ) w d) (i : σ) :
    (realShearEmbedding w d (polynomialRealElement w d hw P)).val (X (Sum.inl i)) = 0 := by
  simpa using (realShearEmbedding_shape_of_coordinates w d hw
    (polynomialRealElement w d hw P) 0 P (by simp) (by simp)).1 i

theorem polynomialRealElement_shear_extra (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
    (P : weightedSupportLT (R := ℝ) w d) :
    (realShearEmbedding w d (polynomialRealElement w d hw P)).val (X (Sum.inr ())) =
      rename Sum.inl P.val :=
  (realShearEmbedding_shape_of_coordinates w d hw _ 0 P (by simp) (by simp)).2

end Erdos3.PolynomialTranslationLie

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.WeightedTranslationLatticePhase
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial
variable {σ : Type*} [Fintype σ] (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
    (hwd : ∀ i, w i ≤ d) [Fintype (WeightedBasisIndex w d)]

theorem realLattice_translation_integral
    {g : (weightedFiltration w d hwd).realification.Group}
    (hg : g ∈ (weightedTranslationNilmanifold w d hw hwd).realLattice) :
    bchRealTranslationHom w d hwd g ∈ integerPolynomialTranslationSubgroup := by
  change g ∈ (weightedTranslationLattice w d hwd).map NilpotentLieBCHGroup.realificationHom at hg
  obtain ⟨r,hr,rfl⟩ := hg
  have hi : bchTranslationHom w d hw hwd r ∈ PolynomialTranslationGroup.integralGroup :=
    (bchTranslationHom_mem_integralGroup_iff w d hw hwd r).mpr hr
  obtain ⟨z,hz⟩ := hi
  refine ⟨z,?_⟩
  rw [bchRealTranslationHom_rational w d hw hwd, ← hz]
  apply PolynomialTranslationGroupOver.ext
  · funext i
    change (z.base i : ℝ) = ((z.base i : ℚ) : ℝ)
    simp
  · change MvPolynomial.map (Int.castRingHom ℝ) z.polynomial =
      MvPolynomial.map (algebraMap ℚ ℝ) (MvPolynomial.map (Int.castRingHom ℚ) z.polynomial)
    rw [MvPolynomial.map_map]
    congr 1

noncomputable def weightedTranslationPhaseQuotientMap :
    (weightedTranslationNilmanifold w d hw hwd).Space →
      (PolynomialTranslationGroupOver ℝ σ ⧸ integerPolynomialTranslationSubgroup) :=
  Quotient.map (bchRealTranslationHom w d hwd) (by
    intro a b hab
    apply QuotientGroup.leftRel_apply.mpr
    have h := realLattice_translation_integral w d hw hwd (QuotientGroup.leftRel_apply.mp hab)
    simpa only [map_mul,map_inv] using h)

@[simp] theorem weightedTranslationPhaseQuotientMap_mk
    (g : (weightedFiltration w d hwd).realification.Group) :
    weightedTranslationPhaseQuotientMap w d hw hwd (QuotientGroup.mk g) =
      QuotientGroup.mk (bchRealTranslationHom w d hwd g) := rfl

noncomputable def weightedTranslationQuotientPhase (D₀ : MvPolynomial σ ℝ) :
    (weightedTranslationNilmanifold w d hw hwd).Space → ℂ :=
  translationQuotientPhase D₀ ∘ weightedTranslationPhaseQuotientMap w d hw hwd

@[simp] theorem weightedTranslationQuotientPhase_mk (D₀ : MvPolynomial σ ℝ)
    (g : (weightedFiltration w d hwd).realification.Group) :
    weightedTranslationQuotientPhase w d hw hwd D₀ (QuotientGroup.mk g) =
      translationPhaseFunction D₀ (bchRealTranslationHom w d hwd g) := rfl

theorem weightedTranslationQuotientPhase_norm (D₀ : MvPolynomial σ ℝ)
    (g : (weightedTranslationNilmanifold w d hw hwd).Space) :
    ‖weightedTranslationQuotientPhase w d hw hwd D₀ g‖ = 1 :=
  translationQuotientPhase_norm D₀ _

end Erdos3.PolynomialTranslationLie

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.BohrNiltestBudget
noncomputable section
namespace OAI

section

namespace Erdos3.RationalTorus

open Module

def Algebra (d : ℕ) := Fin d → ℚ

instance (d : ℕ) : AddCommGroup (Algebra d) :=
  inferInstanceAs (AddCommGroup (Fin d → ℚ))

instance (d : ℕ) : Module ℚ (Algebra d) :=
  inferInstanceAs (Module ℚ (Fin d → ℚ))

instance (d : ℕ) : LieRing (Algebra d) where
  toAddCommGroup := inferInstanceAs (AddCommGroup (Fin d → ℚ))
  bracket _ _ := 0
  add_lie _ _ _ := by simp
  lie_add _ _ _ := by simp
  lie_self _ := rfl
  leibniz_lie _ _ _ := by simp

instance (d : ℕ) : LieAlgebra ℚ (Algebra d) where
  toModule := inferInstanceAs (Module ℚ (Fin d → ℚ))
  lie_smul _ _ _ := by
    change (0 : Algebra d) = _ • (0 : Algebra d)
    exact (smul_zero _).symm

theorem lie_eq_zero {d : ℕ} (x y : Algebra d) : ⁅x, y⁆ = 0 := rfl

noncomputable def basis (d : ℕ) : Basis (Fin d) ℚ (Algebra d) := by
  change Basis (Fin d) ℚ (Fin d → ℚ)
  exact Pi.basisFun ℚ (Fin d)

theorem basis_repr (d : ℕ) (x : Algebra d) (i : Fin d) : (basis d).repr x i = x i := by
  change Fin d → ℚ at x
  exact Pi.basisFun_repr ℚ (Fin d) x i

theorem basis_equivFun (d : ℕ) (x : Algebra d) : (basis d).equivFun x = x := by
  ext i
  exact basis_repr d x i

theorem basis_equivFun_symm (d : ℕ) (x : Fin d → ℚ) : (basis d).equivFun.symm x = x := by
  have h := basis_equivFun d ((basis d).equivFun.symm x)
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

def filtration (d : ℕ) : NilpotentLieFiltration (Algebra d) 1 where
  layer j := if j ≤ 1 then ⊤ else ⊥
  antitone := by
    intro i j hij
    by_cases hj : j ≤ 1
    · have hi := hij.trans hj
      simp only [hi, hj, ite_true, le_refl]
    · simp only [hj, ite_false, bot_le]
  one_eq_top := by simp
  lie_mem := by
    intro i j a b _ _
    rw [lie_eq_zero]
    exact Submodule.zero_mem _
  terminal := by simp

theorem basis_layers (d j : ℕ) :
    (filtration d).layer j = Submodule.span ℚ ((basis d) '' {_i : Fin d | j ≤ (1 : ℕ)}) := by
  by_cases hj : j ≤ 1
  · simpa only [filtration, hj, ite_true, Set.ofPred_true, Set.image_univ] using (basis d).span_eq.symm
  · simp only [filtration, hj, ite_false, Set.ofPred_false, Set.image_empty, Submodule.span_empty]

end Erdos3.RationalTorus

end

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct NNReal

theorem exists_native_step_one_character :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] {d : ℕ}
      (D : RationalFilteredNilmanifold L 1 d) {p : ℝ},
      0 ≤ p → D.GeometryComplexityLE p → ∀ η : L →ₗ[ℚ] ℚ,
      (∀ i, rationalLogHeight (η (D.basis i)) ≤ p) →
      (∀ z : D.RealGroup, z ∈ D.realLattice → ∃ n : ℤ, realifyFunctional η z.coord = n) →
      ∃ f : D.Space → ℂ,
        (letI := D.metricSpace; LipschitzWith ⟨Real.exp ((p + C) ^ C), Real.exp_nonneg _⟩ f) ∧
        (∀ x, ‖f x‖ = 1) ∧
        ∀ z : D.RealGroup, f (QuotientGroup.mk z) = logCharacter (realifyFunctional η) z := by
  obtain ⟨C, hC, hseed⟩ := exists_native_central_seed 1
  refine ⟨C, hC, ?_⟩
  intro L _ _ _ _ _ _ d D p hp hD η hη hint
  let := D.metricSpace
  obtain ⟨K, hK, f, hLip, _, heq⟩ := hseed D hp hD η hη hint
  have heq' (z : D.RealGroup) : f (QuotientGroup.mk z) = logCharacter (realifyFunctional η) z :=
    heq z (by rw [D.filtration.realification.subgroup_one]; trivial)
  refine ⟨f, hLip.weaken hK, ?_, heq'⟩
  intro x
  induction x using Quotient.inductionOn with
  | h z => rw [heq', logCharacter_norm]

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalTorus

open Module

noncomputable def lattice (d : ℕ) : Subgroup (filtration d).Group where
  carrier := {g | IntegralVector g.coord}
  one_mem' := ⟨0, fun _ => rfl⟩
  mul_mem' := by
    intro a b ha hb
    obtain ⟨z, hz⟩ := ha
    obtain ⟨w, hw⟩ := hb
    refine ⟨z + w, ?_⟩
    intro i
    rw [(filtration d).stepOne_coord_mul]
    change a.coord i + b.coord i = ((z + w) i : ℚ)
    simp only [Pi.add_apply, Int.cast_add, hz, hw]
  inv_mem' := by
    intro a ha
    obtain ⟨z, hz⟩ := ha
    refine ⟨-z, ?_⟩
    intro i
    change -(a.coord i) = ((-z) i : ℚ)
    simp only [Pi.neg_apply, Int.cast_neg, hz]

theorem lattice_coordinates (d : ℕ) :
    bchSubgroupCoordinates (basis d) (lattice d) = {x | IntegralVector x} := by
  ext x
  change IntegralVector ((basis d).equivFun.symm x) ↔ IntegralVector x
  rw [basis_equivFun_symm]

theorem lattice_inner_grid (d : ℕ) :
    scaledIntegerGrid 1 ⊆ bchSubgroupCoordinates (basis d) (lattice d) := by
  rw [lattice_coordinates]
  rintro x ⟨z, rfl⟩
  exact ⟨z, fun i => by simp⟩

theorem lattice_outer_grid (d : ℕ) :
    bchSubgroupCoordinates (basis d) (lattice d) ⊆ denominatorGrid 1 := by
  rw [lattice_coordinates]
  intro x hx
  simpa only [denominatorGrid, Set.mem_ofPred_eq, Nat.cast_one, one_smul] using hx

noncomputable def nilmanifold (d : ℕ) : RationalFilteredNilmanifold (Algebra d) 1 d :=
  (filtration d).ofAdaptedBasis (basis d) (fun _ => 1) (basis_layers d)
    (lattice d) 1 (by decide) (lattice_inner_grid d) (lattice_outer_grid d)

theorem nilmanifold_geometry (d : ℕ) {p : ℝ} (hp : 0 ≤ p) (hd : (d : ℝ) ≤ p) :
    (nilmanifold d).GeometryComplexityLE p := by
  apply (filtration d).ofAdaptedBasis_geometry (basis d) (fun _ => 1) (basis_layers d)
    (lattice d) 1 (by decide) (lattice_inner_grid d) (lattice_outer_grid d) hp hd
  · simpa only [Nat.cast_one] using Real.one_le_exp hp
  · intro i j k
    simpa [lieStructureConstants, lie_eq_zero, rationalLogHeight] using hp

end Erdos3.RationalTorus

end

section

namespace Erdos3.RationalTorus

open scoped TensorProduct

noncomputable instance instRealTopology (d : ℕ) : TopologicalSpace (ℝ ⊗[ℚ] Algebra d) :=
  moduleTopology ℝ (ℝ ⊗[ℚ] Algebra d)

instance instRealTopologicalAddGroup (d : ℕ) : IsTopologicalAddGroup (ℝ ⊗[ℚ] Algebra d) :=
  IsModuleTopology.isTopologicalAddGroup ℝ _

instance instRealContinuousSMul (d : ℕ) : ContinuousSMul ℝ (ℝ ⊗[ℚ] Algebra d) :=
  ModuleTopology.continuousSMul ℝ _

instance instRealT2Space (d : ℕ) : T2Space (ℝ ⊗[ℚ] Algebra d) :=
  realification_moduleTopology_t2 (basis d)

end Erdos3.RationalTorus

end

section

namespace Erdos3.RationalTorus

open scoped TensorProduct

noncomputable def phaseCoordinates (d : ℕ) (g : (nilmanifold d).RealGroup) :
    Fin d → CircleFourier.Circle :=
  fun i => (((basis d).baseChange ℝ).repr g.coord i : CircleFourier.Circle)

theorem phaseCoordinates_one (d : ℕ) :
    phaseCoordinates d 1 = 0 := by
  ext i
  simp [phaseCoordinates]

theorem phaseCoordinates_mul (d : ℕ) (g h : (nilmanifold d).RealGroup) :
    phaseCoordinates d (g * h) = phaseCoordinates d g + phaseCoordinates d h := by
  ext i
  simp only [phaseCoordinates, (nilmanifold d).filtration.realification.stepOne_coord_mul,
    map_add, Finsupp.add_apply, AddCircle.coe_add, Pi.add_apply]

theorem phaseCoordinates_inv (d : ℕ) (g : (nilmanifold d).RealGroup) :
    phaseCoordinates d g⁻¹ = -phaseCoordinates d g := by
  ext i
  simp [phaseCoordinates]

theorem phaseCoordinates_lattice (d : ℕ) (g : (nilmanifold d).RealGroup)
    (hg : g ∈ (nilmanifold d).realLattice) : phaseCoordinates d g = 0 := by
  obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hg
  obtain ⟨z, hz⟩ : IntegralVector a.coord := ha
  ext i
  change ((((basis d).baseChange ℝ).equivFun
    (NilpotentLieBCHGroup.realificationHom a).coord) i : CircleFourier.Circle) = 0
  rw [NilpotentLieBCHGroup.realificationHom_coordinates]
  dsimp only
  rw [basis_repr, hz]
  apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
  refine ⟨z i, ?_⟩
  simp

noncomputable def phaseProjection (d : ℕ) :
    (nilmanifold d).Space → (Fin d → CircleFourier.Circle) :=
  Quotient.lift (phaseCoordinates d) (fun a b hab => by
    have h := phaseCoordinates_lattice d (a⁻¹ * b) (QuotientGroup.leftRel_apply.mp hab)
    apply Eq.symm
    apply sub_eq_zero.mp
    simpa only [phaseCoordinates_mul, phaseCoordinates_inv, sub_eq_add_neg, add_comm] using h)

@[simp] theorem phaseProjection_mk (d : ℕ) (g : (nilmanifold d).RealGroup) :
    phaseProjection d (QuotientGroup.mk g) = phaseCoordinates d g := rfl

end Erdos3.RationalTorus

end

section

namespace Erdos3.RationalTorus

open Module NilpotentLieBCHGroup RationalFilteredNilmanifold
open scoped TensorProduct NNReal

abbrev BottomQuotient (d : ℕ) := Algebra d ⧸ (⊥ : LieIdeal ℚ (Algebra d))

theorem exists_bottom_quotient_character :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (d : ℕ)
      [TopologicalSpace (ℝ ⊗[ℚ] BottomQuotient d)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] BottomQuotient d)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] BottomQuotient d)]
      [T2Space (ℝ ⊗[ℚ] BottomQuotient d)] (i₀ : Fin d) {p : ℝ},
      0 ≤ p → (d : ℝ) ≤ p →
      ∃ (e : ℕ) (E : RationalFilteredNilmanifold (BottomQuotient d) 1 e),
        E.GeometryComplexityLE p ∧
        (∀ i j, rationalLogHeight (E.basis.repr
          (lieQuotientMap (⊥ : LieIdeal ℚ (Algebra d)) (basis d j)) i) ≤ p) ∧
        ∃ (η : BottomQuotient d →ₗ[ℚ] ℚ) (V : E.Space → ℂ),
          (∀ x, η (lieQuotientMap (⊥ : LieIdeal ℚ (Algebra d)) x) = x i₀) ∧
          (letI := E.metricSpace;
            LipschitzWith ⟨Real.exp ((p + C) ^ C), Real.exp_nonneg _⟩ V) ∧
          (∀ x, ‖V x‖ = 1) ∧
          ∀ z : E.RealGroup, V (QuotientGroup.mk z) = logCharacter (realifyFunctional η) z := by
  obtain ⟨C, hC, hcharacter⟩ := exists_native_step_one_character
  refine ⟨C, hC, ?_⟩
  intro d _ _ _ _ i₀ p hp hd
  classical
  have hI : (filtration d).layer (1 + 1) ≤ (⊥ : LieIdeal ℚ (Algebra d)).toSubmodule := by
    rw [(filtration d).terminal]
    exact bot_le
  have hspan : (⊥ : LieIdeal ℚ (Algebra d)).toSubmodule =
      Submodule.span ℚ (basis d '' (∅ : Set (Fin d))) := by simp
  let E := (filtration d).coordinateQuotientModel (basis d) (fun _ => 1) (basis_layers d)
    (⊥ : LieIdeal ℚ (Algebra d)) hI ∅ hspan (lattice d) 1 (by decide)
    (lattice_inner_grid d) (lattice_outer_grid d)
  have hE : E.GeometryComplexityLE p := by
    apply (filtration d).coordinateQuotientModel_geometry (basis d) (fun _ => 1) (basis_layers d)
      (⊥ : LieIdeal ℚ (Algebra d)) hI ∅ hspan (lattice d) 1 (by decide)
      (lattice_inner_grid d) (lattice_outer_grid d) hp
    · simpa only [Fintype.card_fin] using hd
    · simpa only [Nat.cast_one] using Real.one_le_exp hp
    · intro i j k
      simpa [lieStructureConstants, lie_eq_zero, rationalLogHeight] using hp
  let η : BottomQuotient d →ₗ[ℚ] ℚ :=
    (⊥ : Submodule ℚ (Algebra d)).liftQ ((basis d).coord i₀) bot_le
  have hη (x : Algebra d) : η (lieQuotientMap (⊥ : LieIdeal ℚ (Algebra d)) x) = x i₀ :=
    basis_repr d x i₀
  have hproj (i) (j) : rationalLogHeight (E.basis.repr
      (lieQuotientMap (⊥ : LieIdeal ℚ (Algebra d)) (basis d j)) i) ≤ p := by
    change rationalLogHeight (((supportedQuotientBasis (basis d)
      (⊥ : Submodule ℚ (Algebra d)) ∅ hspan).reindex (Fintype.equivFin _)).repr
        ((⊥ : Submodule ℚ (Algebra d)).mkQ (basis d j)) i) ≤ p
    rw [Basis.repr_reindex_apply, supportedQuotientBasis_repr_mk]
    exact rationalLogHeight_le_of_height (basis_repr_height_one _ _ _)
      (by simpa only [Nat.cast_one] using Real.one_le_exp hp)
  have hheight (i) : rationalLogHeight (η (E.basis i)) ≤ p := by
    change rationalLogHeight (η (((supportedQuotientBasis (basis d)
      (⊥ : Submodule ℚ (Algebra d)) ∅ hspan).reindex (Fintype.equivFin _)) i)) ≤ p
    rw [Basis.reindex_apply, supportedQuotientBasis_apply]
    change rationalLogHeight ((basis d).repr (basis d _) i₀) ≤ p
    exact rationalLogHeight_le_of_height (basis_repr_height_one _ _ _)
      (by simpa only [Nat.cast_one] using Real.one_le_exp hp)
  have hint : ∀ z : E.RealGroup, z ∈ E.realLattice →
      ∃ n : ℤ, realifyFunctional η z.coord = n := by
    apply E.realLattice_functional_integral η
    intro z hz
    obtain ⟨g, hg, rfl⟩ := hz
    obtain ⟨a, ha⟩ := hg
    refine ⟨a i₀, ?_⟩
    change η (lieQuotientMap (⊥ : LieIdeal ℚ (Algebra d)) g.coord) = _
    rw [hη]
    exact ha i₀
  obtain ⟨V, hLip, hnorm, heq⟩ := hcharacter E hp hE η hheight hint
  exact ⟨_, E, hE, hproj, η, V, hη, hLip, hnorm, heq⟩

end Erdos3.RationalTorus

end

section

namespace Erdos3.CircleFourier

theorem real_phase_map_lipschitz {ι : Type*} [Fintype ι] :
    LipschitzWith 1 (fun v : ι → ℝ => fun i => (v i : Circle)) := by
  apply LipschitzWith.of_dist_le_mul
  intro v w
  rw [NNReal.coe_one, one_mul, dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg dist_nonneg).mpr
  intro i
  change ‖(v i : Circle) - (w i : Circle)‖ ≤ dist v w
  calc
    _ = ‖((v i - w i : ℝ) : Circle)‖ := rfl
    _ ≤ ‖v i - w i‖ := QuotientAddGroup.norm_mk_le_norm
    _ = dist (v i) (w i) := rfl
    _ ≤ dist v w := dist_le_pi_dist v w i

end Erdos3.CircleFourier

namespace Erdos3.RationalTorus

open Module NilpotentLieBCHGroup
open scoped TensorProduct

variable (d : ℕ)
  [TopologicalSpace (ℝ ⊗[ℚ] Algebra d)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] Algebra d)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] Algebra d)] [T2Space (ℝ ⊗[ℚ] Algebra d)]

theorem phaseCoordinates_lipschitz :
    letI := rightMetricSpace
      (hnil := (nilmanifold d).filtration.realification.lowerCentralSeries_eq_bot)
      ((basis d).baseChange ℝ)
    LipschitzWith 1 (phaseCoordinates d) := by
  let := rightMetricSpace
    (hnil := (nilmanifold d).filtration.realification.lowerCentralSeries_eq_bot)
    ((basis d).baseChange ℝ)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hc := ((nilmanifold d).filtration.realification.stepOne_coordinates_lipschitz
    ((basis d).baseChange ℝ)).dist_le_mul x y
  simp only [NNReal.coe_one, one_mul, basisHomeomorph_apply] at hc
  have hphase : dist (phaseCoordinates d x) (phaseCoordinates d y) ≤
      dist (((basis d).baseChange ℝ).equivFun x.coord)
        (((basis d).baseChange ℝ).equivFun y.coord) := by
    change dist
      (fun i : Fin d => (((basis d).baseChange ℝ).repr x.coord i : CircleFourier.Circle))
      (fun i : Fin d => (((basis d).baseChange ℝ).repr y.coord i : CircleFourier.Circle)) ≤ _
    simpa only [NNReal.coe_one, one_mul, Basis.equivFun_apply] using
      CircleFourier.real_phase_map_lipschitz.dist_le_mul
        (((basis d).baseChange ℝ).equivFun x.coord)
        (((basis d).baseChange ℝ).equivFun y.coord)
  simpa only [NNReal.coe_one, one_mul] using hphase.trans hc

theorem phaseProjection_lipschitz :
    letI := (nilmanifold d).metricSpace
    LipschitzWith 1 (phaseProjection d) := by
  let : FiniteDimensional ℝ (ℝ ⊗[ℚ] Algebra d) :=
    ((basis d).baseChange ℝ).finiteDimensional_of_finite
  let := rightMetricSpace
    (hnil := (nilmanifold d).filtration.realification.lowerCentralSeries_eq_bot)
    ((basis d).baseChange ℝ)
  let := rightMetricSpace_isIsometricSMul
    (hnil := (nilmanifold d).filtration.realification.lowerCentralSeries_eq_bot)
    ((basis d).baseChange ℝ)
  exact rightCosetMetricSpace_lipschitz_lift (nilmanifold d).realLattice
    (nilmanifold d).realLattice_closed_discrete.1 (phaseProjection d)
    (phaseCoordinates_lipschitz d)

end Erdos3.RationalTorus

end

section

namespace Erdos3

open NilpotentLieBCHGroup
open scoped TensorProduct NNReal

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d t : ℕ}

noncomputable def torusPhaseLinear (φ : L →ₗ⁅ℚ⁆ RationalTorus.Algebra t) :
    (ℝ ⊗[ℚ] L) →ₗ[ℝ] (Fin t → ℝ) :=
  ((RationalTorus.basis t).baseChange ℝ).equivFun.toLinearMap.comp (φ.toLinearMap.baseChange ℝ)

theorem torusPhaseLinear_tmul (φ : L →ₗ⁅ℚ⁆ RationalTorus.Algebra t)
    (a : ℝ) (x : L) (i : Fin t) :
    torusPhaseLinear φ (a ⊗ₜ[ℚ] x) i = a * (φ x i : ℝ) := by
  change ((RationalTorus.basis t).baseChange ℝ).repr
    (φ.toLinearMap.baseChange ℝ (a ⊗ₜ[ℚ] x)) i = _
  rw [LinearMap.baseChange_tmul, Module.Basis.baseChange_repr_tmul, RationalTorus.basis_repr]
  simpa [Algebra.smul_def] using mul_comm (φ x i : ℝ) a

variable (D : RationalFilteredNilmanifold L s d) (φ : L →ₗ⁅ℚ⁆ RationalTorus.Algebra t)

theorem torusPhaseLinear_mul (g h : D.RealGroup) :
    torusPhaseLinear φ (g * h).coord = torusPhaseLinear φ g.coord + torusPhaseLinear φ h.coord := by
  let f := realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
    (hM := (RationalTorus.nilmanifold t).filtration.lowerCentralSeries_eq_bot) φ
  change ((RationalTorus.basis t).baseChange ℝ).equivFun (f (g * h)).coord =
    ((RationalTorus.basis t).baseChange ℝ).equivFun (f g).coord +
      ((RationalTorus.basis t).baseChange ℝ).equivFun (f h).coord
  rw [f.map_mul, (RationalTorus.nilmanifold t).filtration.realification.stepOne_coord_mul, map_add]

theorem torusPhaseLinear_inv (g : D.RealGroup) :
    torusPhaseLinear φ g⁻¹.coord = -torusPhaseLinear φ g.coord :=
  (torusPhaseLinear φ).map_neg g.coord

variable (hphase : ∀ z : D.filtration.Group, z ∈ D.lattice → IntegralVector (φ z.coord))

include hphase in
theorem torusPhase_lattice_map :
    D.lattice ≤ (RationalTorus.nilmanifold t).lattice.comap
      (mapOfSteps (hL := D.filtration.lowerCentralSeries_eq_bot)
        (hM := (RationalTorus.nilmanifold t).filtration.lowerCentralSeries_eq_bot) φ) := by
  intro z hz
  exact hphase z hz

noncomputable def nativeTorusProjection : D.Space → (Fin t → CircleFourier.Circle) :=
  (RationalTorus.phaseProjection t) ∘
    D.nativeSpaceMap (RationalTorus.nilmanifold t) φ (torusPhase_lattice_map D φ hphase)

theorem nativeTorusProjection_mk (g : D.RealGroup) (i : Fin t) :
    nativeTorusProjection D φ hphase (QuotientGroup.mk g) i =
      (torusPhaseLinear φ g.coord i : CircleFourier.Circle) := rfl

noncomputable def nativeTorusLocalLift : D.Space → (Fin t → ℝ) :=
  centeredTorusLift ∘ nativeTorusProjection D φ hphase

theorem nativeTorusLocalLift_mk (g : D.RealGroup)
    (hg : ∀ i, |torusPhaseLinear φ g.coord i| ≤ 1 / 4) :
    nativeTorusLocalLift D φ hphase (QuotientGroup.mk g) = torusPhaseLinear φ g.coord := by
  funext i
  exact centeredCircleLift_coe (hg i)

include hphase in
theorem torusPhaseLinear_eq_of_small (g h : D.RealGroup)
    (hg : ∀ i, |torusPhaseLinear φ g.coord i| ≤ 1 / 4)
    (hh : ∀ i, |torusPhaseLinear φ h.coord i| ≤ 1 / 4)
    (heq : (QuotientGroup.mk g : D.Space) = QuotientGroup.mk h) :
    torusPhaseLinear φ g.coord = torusPhaseLinear φ h.coord := by
  rw [← nativeTorusLocalLift_mk D φ hphase g hg, ← nativeTorusLocalLift_mk D φ hphase h hh, heq]

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem nativeTorusProjection_lipschitz {p : ℝ} (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p)
    (ht : (t : ℝ) ≤ p) (hcoords : ∀ i j, rationalLogHeight (φ (D.basis j) i) ≤ p) :
    letI := D.metricSpace
    LipschitzWith ⟨Real.exp ((p + 3) ^ 2), (Real.exp_pos _).le⟩
      (nativeTorusProjection D φ hphase) := by
  let := D.metricSpace
  let := (RationalTorus.nilmanifold t).metricSpace
  have hmap := D.nativeSpaceMap_lipschitz (RationalTorus.nilmanifold t) φ
    (torusPhase_lattice_map D φ hphase) hp hD (RationalTorus.nilmanifold_geometry t hp ht)
    (fun i j => by
      change rationalLogHeight ((RationalTorus.basis t).repr (φ (D.basis j)) i) ≤ p
      rw [RationalTorus.basis_repr]
      exact hcoords i j)
  have h : LipschitzWith ((1 : ℝ≥0) * ⟨Real.exp ((p + 3) ^ 2), (Real.exp_pos _).le⟩)
      (nativeTorusProjection D φ hphase) := (RationalTorus.phaseProjection_lipschitz t).comp hmap
  exact h.weaken (le_of_eq (_root_.one_mul
    (⟨Real.exp ((p + 3) ^ 2), (Real.exp_pos _).le⟩ : ℝ≥0)))

theorem nativeTorusLocalLift_lipschitzOn {p : ℝ} (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p)
    (ht : (t : ℝ) ≤ p) (hcoords : ∀ i j, rationalLogHeight (φ (D.basis j) i) ≤ p) :
    letI := D.metricSpace
    LipschitzOnWith ⟨Real.exp ((p + 3) ^ 2), (Real.exp_pos _).le⟩
      (nativeTorusLocalLift D φ hphase)
      {x | ∀ i, ‖nativeTorusProjection D φ hphase x i‖ ≤ 1 / 4} := by
  let := D.metricSpace
  have hmap := nativeTorusProjection_lipschitz D φ hphase hp hD ht hcoords
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have h := centeredTorusLift_lipschitzOn.dist_le_mul
    (nativeTorusProjection D φ hphase x) hx (nativeTorusProjection D φ hphase y) hy
  simp only [NNReal.coe_one, _root_.one_mul] at h
  exact h.trans (hmap.dist_le_mul x y)

end Erdos3

end

section

namespace Erdos3.RationalTorus

open scoped BigOperators TensorProduct NNReal

variable {σ : Type*} [Fintype σ] (d : ℕ)

noncomputable def affineOrbit (b : Fin d → ℝ) (a : σ → Fin d → ℝ) :
    (nilmanifold d).filtration.realification.PolynomialOrbit (fun _ : σ => 1) :=
  (nilmanifold d).filtration.realification.affinePolynomialOrbit
    (((basis d).baseChange ℝ).equivFun.symm b)
    (fun j => ((basis d).baseChange ℝ).equivFun.symm (a j))

theorem affineOrbit_coordinates (b : Fin d → ℝ) (a : σ → Fin d → ℝ) (x : σ → ℤ) :
    ((basis d).baseChange ℝ).equivFun
        ((nilmanifold d).filtration.realification.polynomialOrbitEval (fun _ => 1) x
          (affineOrbit d b a)).coord =
      b + ∑ j, (x j : ℝ) • a j := by
  unfold affineOrbit
  rw [NilpotentLieFiltration.affinePolynomialOrbit_integer_coord, map_add, map_sum]
  simp only [map_smul, LinearEquiv.apply_symm_apply]

theorem affineOrbit_phases (b : Fin d → ℝ) (a : σ → Fin d → ℝ) (x : σ → ℤ) :
    phaseCoordinates d
        ((nilmanifold d).filtration.realification.polynomialOrbitEval (fun _ => 1) x
          (affineOrbit d b a)) =
      fun i => ((b + ∑ j, (x j : ℝ) • a j) i : CircleFourier.Circle) := by
  change (fun i => (((basis d).baseChange ℝ).equivFun
    ((nilmanifold d).filtration.realification.polynomialOrbitEval (fun _ => 1) x
      (affineOrbit d b a)).coord i : CircleFourier.Circle)) = _
  rw [affineOrbit_coordinates]

variable [TopologicalSpace (ℝ ⊗[ℚ] Algebra d)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] Algebra d)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] Algebra d)] [T2Space (ℝ ⊗[ℚ] Algebra d)]
  (b : Fin d → ℝ) (a : σ → Fin d → ℝ)
  (Ψ : (Fin d → CircleFourier.Circle) → ℂ) (M K : ℝ≥0)
  (hΨ : ∀ v, ‖Ψ v‖ ≤ M) (hLip : LipschitzWith K Ψ)

noncomputable def affineNiltest : (nilmanifold d).Niltest (fun _ : σ => 1) where
  orbit := affineOrbit d b a
  observable := Ψ ∘ phaseProjection d
  normBound := M
  lipBound := K
  norm_le x := hΨ (phaseProjection d x)
  lipschitz := by
    let := (nilmanifold d).metricSpace
    simpa only [mul_one] using hLip.comp (phaseProjection_lipschitz d)

theorem affineNiltest_eval (x : σ → ℤ) :
    (affineNiltest d b a Ψ M K hΨ hLip).eval x =
      Ψ (fun i => ((b + ∑ j, (x j : ℝ) • a j) i : CircleFourier.Circle)) := by
  change Ψ (phaseCoordinates d
    ((nilmanifold d).filtration.realification.polynomialOrbitEval (fun _ => 1) x
      (affineOrbit d b a))) = _
  rw [affineOrbit_phases]

theorem affineNiltest_evalCyclic (N : ℕ) [NeZero N] (x : σ → ZMod N) :
    (affineNiltest d b a Ψ M K hΨ hLip).evalCyclic N x =
      Ψ (fun i => ((b + ∑ j, ((x j).val : ℝ) • a j) i : CircleFourier.Circle)) := by
  rw [RationalFilteredNilmanifold.Niltest.evalCyclic, affineNiltest_eval]
  simp only [Int.cast_natCast]

theorem affineNiltest_complexity {p : ℝ} (hp : 0 ≤ p) (hd : (d : ℝ) ≤ p)
    (hbudget : Real.log (2 + (M : ℝ) + (K : ℝ)) ≤ p) :
    (affineNiltest d b a Ψ M K hΨ hLip).ComplexityLE p :=
  ⟨nilmanifold_geometry d hp hd, hbudget⟩

end Erdos3.RationalTorus

end

section

namespace Erdos3

open RationalFilteredNilmanifold CircleFourier
open scoped TensorProduct NNReal

theorem exists_cyclic_character_niltest {N : ℕ} [NeZero N] (χ : AddChar (ZMod N) ℂ) :
    ∃ T : (RationalTorus.nilmanifold 1).Niltest (fun _ : Unit => 1),
      T.normBound ≤ 1 ∧ T.ComplexityLE 12 ∧
      ∀ x : ZMod N, T.evalCyclic N (fun _ => x) = χ x := by
  obtain ⟨r, hr⟩ := AddChar.zmodAddEquiv.surjective χ
  obtain ⟨theta, htheta⟩ := CyclicBohr.exists_real_frequency_phase r
  have hphase (x : ZMod N) :
      character (((x.val : ℝ) * theta : ℝ) : CircleFourier.Circle) = χ x := by
    rw [htheta]
    exact congrArg (fun ψ : AddChar (ZMod N) ℂ => ψ x) hr
  let Ψ : (Fin 1 → CircleFourier.Circle) → ℂ := fun v => character (v 0)
  have hΨ (v) : ‖Ψ v‖ ≤ (1 : ℝ≥0) := by
    exact le_of_eq (norm_character (v 0))
  have hLip : LipschitzWith characterLipConstant Ψ := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact (character_lipschitz.dist_le_mul (x 0) (y 0)).trans
      (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y 0) characterLipConstant.coe_nonneg)
  let T := RationalTorus.affineNiltest 1 0 (fun _ : Unit => fun _ => theta)
    Ψ 1 characterLipConstant hΨ hLip
  have hT : T.ComplexityLE 12 := by
    apply RationalTorus.affineNiltest_complexity 1 0 (fun _ : Unit => fun _ => theta)
      Ψ 1 characterLipConstant hΨ hLip (by norm_num) (by norm_num)
    change Real.log (2 + 1 + 2 * Real.pi) ≤ 12
    have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 + 1 + 2 * Real.pi)
    linarith [Real.pi_lt_four]
  refine ⟨T, le_rfl, hT, ?_⟩
  intro x
  simpa [T, Ψ, RationalTorus.affineNiltest_evalCyclic] using hphase x

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct NNReal

theorem torus_reindex_lipschitz {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι → κ) :
    LipschitzWith 1 (fun v : κ → CircleFourier.Circle => fun i => v (e i)) := by
  apply LipschitzWith.of_dist_le_mul
  intro v w
  rw [NNReal.coe_one, one_mul, dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg dist_nonneg).mpr
  intro i
  change ‖v (e i) - w (e i)‖ ≤ dist v w
  rw [← dist_eq_norm]
  exact dist_le_pi_dist v w (e i)

namespace RationalTorus

variable {ι : Type*} [Fintype ι] {d : ℕ} (e : ι ≃ Fin d)
  (Ψ : (ι → CircleFourier.Circle) → ℝ)

noncomputable def reindexedRealObservable : (Fin d → CircleFourier.Circle) → ℂ :=
  fun v => (Ψ (fun i => v (e i)) : ℂ)

omit [Fintype ι] in
theorem reindexedRealObservable_norm (hΨ : ∀ v, 0 ≤ Ψ v ∧ Ψ v ≤ 1)
    (v : Fin d → CircleFourier.Circle) : ‖reindexedRealObservable e Ψ v‖ ≤ (1 : ℝ≥0) := by
  change ‖(Ψ (fun i => v (e i)) : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hΨ _).1]
  exact (hΨ _).2

theorem reindexedRealObservable_lipschitz {K : ℝ≥0} (hLip : LipschitzWith K Ψ) :
    LipschitzWith K (reindexedRealObservable e Ψ) := by
  change LipschitzWith K (fun v : Fin d → CircleFourier.Circle => (Ψ (fun i => v (e i)) : ℂ))
  simpa only [one_mul, mul_one, Function.comp_def] using
    Complex.isometry_ofReal.lipschitzWith.comp (hLip.comp (torus_reindex_lipschitz e))

variable [TopologicalSpace (ℝ ⊗[ℚ] Algebra d)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] Algebra d)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] Algebra d)] [T2Space (ℝ ⊗[ℚ] Algebra d)]
  (b a : ι → ℝ) (K : ℝ≥0)
  (hΨ : ∀ v, 0 ≤ Ψ v ∧ Ψ v ≤ 1) (hLip : LipschitzWith K Ψ)

noncomputable def realAffineNiltest : (nilmanifold d).Niltest (fun _ : Unit => 1) :=
  affineNiltest d (fun i => b (e.symm i)) (fun _ : Unit => fun i => a (e.symm i))
    (reindexedRealObservable e Ψ) 1 K (reindexedRealObservable_norm e Ψ hΨ)
    (reindexedRealObservable_lipschitz e Ψ hLip)

theorem realAffineNiltest_unitInterval :
    (realAffineNiltest e Ψ b a K hΨ hLip).UnitIntervalValued := by
  intro z
  change 0 = 0 ∧ 0 ≤ Ψ (fun i => phaseProjection d z (e i)) ∧
    Ψ (fun i => phaseProjection d z (e i)) ≤ 1
  exact ⟨rfl, hΨ _⟩

theorem realAffineNiltest_evalCyclic (N : ℕ) [NeZero N] (x : ZMod N) :
    (realAffineNiltest e Ψ b a K hΨ hLip).evalCyclic N (fun _ => x) =
      (Ψ (fun i => ((b i + (x.val : ℝ) * a i : ℝ) : CircleFourier.Circle)) : ℂ) := by
  unfold realAffineNiltest
  rw [affineNiltest_evalCyclic]
  simp [reindexedRealObservable]

theorem realAffineNiltest_complexity {p : ℝ} (hp : 0 ≤ p) (hd : (d : ℝ) ≤ p)
    (hbudget : Real.log (3 + (K : ℝ)) ≤ p) :
    (realAffineNiltest e Ψ b a K hΨ hLip).ComplexityLE p := by
  apply affineNiltest_complexity _ _ _ _ _ _ _ _ hp hd
  simpa only [NNReal.coe_one, show (2 : ℝ) + 1 = 3 by norm_num] using hbudget

end RationalTorus
end Erdos3

end

section

namespace Erdos3.CyclicBohr.Set

open scoped NNReal

variable {N : ℕ} [NeZero N]

noncomputable def approximationLipBound (B : Set N) (rho : ℝ≥0) : ℝ≥0 :=
  ((B.rank : ℝ≥0) * (B.approximationWidth rho)⁻¹) * CircleFourier.characterLipConstant

noncomputable def approximationComplexity (B : Set N) (rho : ℝ≥0) : ℝ :=
  max (B.rank : ℝ) (Real.log (3 + (B.approximationLipBound rho : ℝ)))

theorem approximationComplexity_nonneg (B : Set N) (rho : ℝ≥0) :
    0 ≤ B.approximationComplexity rho :=
  (Nat.cast_nonneg B.rank).trans (le_max_left _ _)

theorem exists_upperApprox_niltest (B : Set N) (hB : 0 < B.radius)
    (rho : ℝ≥0) (hrho : 0 < rho) (z : ZMod N) :
    ∃ T : (RationalTorus.nilmanifold B.rank).Niltest (fun _ : Unit => 1),
      T.UnitIntervalValued ∧ T.ComplexityLE (B.approximationComplexity rho) ∧
      ∀ x : ZMod N, T.evalCyclic N (fun _ => x) = (B.upperApprox rho (x - z) : ℂ) := by
  obtain ⟨theta, htheta⟩ := B.exists_torus_approximation_orbit rho
  have hΨ : ∀ v, 0 ≤ B.torusUpperApprox rho v ∧ B.torusUpperApprox rho v ≤ 1 :=
    fun v => (B.torus_approximation_ranges rho v).1
  have hLip : LipschitzWith (B.approximationLipBound rho) (B.torusUpperApprox rho) :=
    (B.torus_approximations_lipschitz hB rho hrho).1
  let e : B.frequencies ≃ Fin B.rank := B.frequencies.equivFin
  let b : B.frequencies → ℝ := fun r => -(z.val : ℝ) * theta r
  let T := RationalTorus.realAffineNiltest e (B.torusUpperApprox rho) b theta
    (B.approximationLipBound rho) hΨ hLip
  refine ⟨T, ?_, ?_, ?_⟩
  · exact RationalTorus.realAffineNiltest_unitInterval e (B.torusUpperApprox rho) b theta
      (B.approximationLipBound rho) hΨ hLip
  · exact RationalTorus.realAffineNiltest_complexity e (B.torusUpperApprox rho) b theta
      (B.approximationLipBound rho) hΨ hLip (B.approximationComplexity_nonneg rho)
      (le_max_left _ _) (le_max_right _ _)
  · intro x
    dsimp only [T]
    rw [RationalTorus.realAffineNiltest_evalCyclic]
    have hphase : (fun r => ((b r + (x.val : ℝ) * theta r : ℝ) : CircleFourier.Circle)) =
        (fun r => ((((x.val : ℝ) - (z.val : ℝ)) * theta r : ℝ) : CircleFourier.Circle)) := by
      funext r
      congr 1
      dsimp [b]
      ring
    rw [hphase, (htheta x z).1]

theorem exists_lowerApprox_niltest (B : Set N) (hB : 0 < B.radius)
    (rho : ℝ≥0) (hrho : 0 < rho) (z : ZMod N) :
    ∃ T : (RationalTorus.nilmanifold B.rank).Niltest (fun _ : Unit => 1),
      T.UnitIntervalValued ∧ T.ComplexityLE (B.approximationComplexity rho) ∧
      ∀ x : ZMod N, T.evalCyclic N (fun _ => x) = (B.lowerApprox rho (x - z) : ℂ) := by
  obtain ⟨theta, htheta⟩ := B.exists_torus_approximation_orbit rho
  have hΨ : ∀ v, 0 ≤ B.torusLowerApprox rho v ∧ B.torusLowerApprox rho v ≤ 1 :=
    fun v => (B.torus_approximation_ranges rho v).2
  have hLip : LipschitzWith (B.approximationLipBound rho) (B.torusLowerApprox rho) :=
    (B.torus_approximations_lipschitz hB rho hrho).2
  let e : B.frequencies ≃ Fin B.rank := B.frequencies.equivFin
  let b : B.frequencies → ℝ := fun r => -(z.val : ℝ) * theta r
  let T := RationalTorus.realAffineNiltest e (B.torusLowerApprox rho) b theta
    (B.approximationLipBound rho) hΨ hLip
  refine ⟨T, ?_, ?_, ?_⟩
  · exact RationalTorus.realAffineNiltest_unitInterval e (B.torusLowerApprox rho) b theta
      (B.approximationLipBound rho) hΨ hLip
  · exact RationalTorus.realAffineNiltest_complexity e (B.torusLowerApprox rho) b theta
      (B.approximationLipBound rho) hΨ hLip (B.approximationComplexity_nonneg rho)
      (le_max_left _ _) (le_max_right _ _)
  · intro x
    dsimp only [T]
    rw [RationalTorus.realAffineNiltest_evalCyclic]
    have hphase : (fun r => ((b r + (x.val : ℝ) * theta r : ℝ) : CircleFourier.Circle)) =
        (fun r => ((((x.val : ℝ) - (z.val : ℝ)) * theta r : ℝ) : CircleFourier.Circle)) := by
      funext r
      congr 1
      dsimp [b]
      ring
    rw [hphase, (htheta x z).2]

end Erdos3.CyclicBohr.Set

end

section

namespace Erdos3.CyclicBohr.Set

open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N]

theorem upperApprox_comparison_of_niltests
    (B : Set N) (hB : 0 < B.radius) (rho : ℝ≥0) (hrho : 0 < rho)
    (f g : ZMod N → ℝ) {P epsilon : ℝ}
    (hbudget : B.approximationComplexity rho ≤ P)
    (hcompare : CyclicNiltestUpperComparison.{0} 1 N P epsilon f g) (z : ZMod N) :
    (𝔼 x, B.upperApprox rho (x - z) * (f x - g x)) ≤ epsilon := by
  obtain ⟨T, hunit, hT, hEval⟩ := B.exists_upperApprox_niltest hB rho hrho z
  have h := hcompare (RationalTorus.nilmanifold B.rank) le_rfl T hunit (hT.mono hbudget)
  simpa only [hEval, Complex.ofReal_re, mul_comm] using h

theorem average_sub_le_of_niltest_comparison
    (B : Set N) (hBpos : 0 < B.radius) (hB : B.IsRankRegular) (rho : ℝ≥0) (hrho : 0 < rho)
    (hsmall : rho ≤ 1 / (100 * (2 * max B.rank 1 : ℕ) : ℝ≥0))
    (f g : ZMod N → ℝ) {W P epsilon : ℝ} (hW : 0 ≤ W)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, g x ≤ W)
    (hbudget : B.approximationComplexity rho ≤ P)
    (hcompare : CyclicNiltestUpperComparison.{0} 1 N P epsilon f g) (z : ZMod N) :
    (𝔼 x ∈ B.carrier, (f (z + x) - g (z + x))) ≤
      (N : ℝ) / B.carrier.card * epsilon + W * (400 * (max B.rank 1 : ℕ) * (rho : ℝ)) :=
  B.average_sub_le_of_upperApprox hBpos hB rho hrho hsmall f g hW hf hg z
    (B.upperApprox_comparison_of_niltests hBpos rho hrho f g hbudget hcompare z)

theorem sum_average_sub_le_of_niltest_comparison
    (B : Set N) (hBpos : 0 < B.radius) (hB : B.IsRankRegular) (rho : ℝ≥0) (hrho : 0 < rho)
    (hsmall : rho ≤ 1 / (100 * (2 * max B.rank 1 : ℕ) : ℝ≥0))
    (f g : ZMod N → ℝ) {W P epsilon : ℝ} (hW : 0 ≤ W)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, g x ≤ W)
    (hbudget : B.approximationComplexity rho ≤ P)
    (hcompare : CyclicNiltestUpperComparison.{0} 1 N P epsilon f g) (z : ZMod N) :
    (𝔼 s ∈ B.carrier, 𝔼 t ∈ B.carrier, (f (z + s + t) - g (z + s + t))) ≤
      (N : ℝ) / B.carrier.card * epsilon + W * (400 * (max B.rank 1 : ℕ) * (rho : ℝ)) :=
  B.sum_average_sub_le_of_upperApprox hBpos hB rho hrho hsmall f g hW hf hg
    (B.upperApprox_comparison_of_niltests hBpos rho hrho f g hbudget hcompare) z

theorem small_sum_average_of_niltest_comparison
    (B : Set N) (hBpos : 0 < B.radius) (hB : B.IsRankRegular)
    (f g : ZMod N → ℝ) {W eta P epsilon : ℝ} (hW : 0 ≤ W) (heta : 0 < eta)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, g x ≤ W)
    (hepsilon : epsilon ≤ (eta / 2) * ((B.carrier.card : ℝ) / N))
    (hbudget : B.approximationComplexity (localizedAverageScale B.rank W (eta / 2)) ≤ P)
    (hcompare : CyclicNiltestUpperComparison.{0} 1 N P epsilon f g) (z : ZMod N) :
    (𝔼 s ∈ B.carrier, 𝔼 t ∈ B.carrier, (f (z + s + t) - g (z + s + t))) ≤ eta := by
  apply B.small_sum_average_of_upperApprox hBpos hB f g hW heta hf hg hepsilon
  intro y
  exact B.upperApprox_comparison_of_niltests hBpos _
    (localizedAverageScale_spec B.rank hW (by positivity)).1 f g hbudget hcompare y

end Erdos3.CyclicBohr.Set

end

section

namespace Erdos3.CyclicBohr.Set

open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N]

theorem coe_approximationLipBound (B : Set N) (rho : ℝ≥0) :
    (B.approximationLipBound rho : ℝ) =
      (B.rank : ℝ) / ((rho : ℝ) * B.radius) * (2 * Real.pi) := by
  have hwidth : (B.approximationWidth rho : ℝ) = (rho : ℝ) * B.radius := rfl
  unfold approximationLipBound
  rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_inv,
    hwidth, CircleFourier.coe_characterLipConstant, div_eq_mul_inv]

theorem approximationComplexity_exp_le (B : Set N) (rho : ℝ≥0) {Q R : ℝ}
    (hQ : 0 ≤ Q) (hR : 0 ≤ R)
    (hrho : Real.exp (-Q) ≤ (rho : ℝ)) (hwidth : Real.exp (-R) ≤ B.radius) :
    B.approximationComplexity rho ≤ (B.rank : ℝ) + Q + R + 12 := by
  have hrhopos : 0 < (rho : ℝ) := (Real.exp_pos _).trans_le hrho
  have hwpos : 0 < B.radius := (Real.exp_pos _).trans_le hwidth
  have hprod : Real.exp (-(Q + R)) ≤ (rho : ℝ) * B.radius := by
    calc
      _ = Real.exp (-Q) * Real.exp (-R) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul hrho hwidth (Real.exp_nonneg _) hrhopos.le
  have hinv : ((rho : ℝ) * B.radius)⁻¹ ≤ Real.exp (Q + R) := by
    have h := one_div_le_one_div_of_le (Real.exp_pos _) hprod
    simpa only [one_div, Real.exp_neg, inv_inv] using h
  have hrank : (B.rank : ℝ) ≤ Real.exp (B.rank : ℝ) := by
    linarith [Real.add_one_le_exp (B.rank : ℝ)]
  have hpi : 2 * Real.pi ≤ (8 : ℝ) := by linarith [Real.pi_lt_four]
  have hK : (B.approximationLipBound rho : ℝ) ≤
      8 * Real.exp ((B.rank : ℝ) + Q + R) := by
    rw [coe_approximationLipBound, div_eq_mul_inv]
    calc
      _ ≤ Real.exp (B.rank : ℝ) * Real.exp (Q + R) * 8 := by gcongr
      _ = _ := by rw [← Real.exp_add, ← add_assoc, mul_comm]
  have hone : 1 ≤ Real.exp ((B.rank : ℝ) + Q + R) :=
    Real.one_le_exp (by positivity)
  change max (B.rank : ℝ) (Real.log (3 + (B.approximationLipBound rho : ℝ))) ≤ _
  apply max_le
  · linarith
  · apply (Real.log_le_iff_le_exp (by positivity)).mpr
    calc
      _ ≤ 11 * Real.exp ((B.rank : ℝ) + Q + R) := by linarith
      _ ≤ Real.exp 12 * Real.exp ((B.rank : ℝ) + Q + R) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        linarith [Real.add_one_le_exp 12]
      _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem card_ratio_ge_exp_width (B : Set N) (hB1 : B.radius ≤ 1) {R : ℝ}
    (hwidth : Real.exp (-R) ≤ B.radius) :
    Real.exp (-((B.rank : ℝ) * (R + 10))) ≤ (B.carrier.card : ℝ) / N := by
  have hB : 0 < B.radius := (Real.exp_pos _).trans_le hwidth
  have hbase : Real.exp (-(R + 10)) ≤ B.radius / 10 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 10)).mpr
    calc
      _ ≤ Real.exp (-(R + 10)) * Real.exp 10 := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        linarith [Real.add_one_le_exp 10]
      _ = Real.exp (-R) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := hwidth
  have hpower : Real.exp (-((B.rank : ℝ) * (R + 10))) ≤ (B.radius / 10) ^ B.rank := by
    calc
      _ = Real.exp (-(R + 10)) ^ B.rank := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_nonneg _) hbase _
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  apply (le_div_iff₀ hN).mpr
  exact (mul_le_mul_of_nonneg_right hpower hN.le).trans (card_lower_bound B hB hB1)

theorem small_sum_average_of_exponential_niltest_comparison
    (B : Set N) (hB : B.IsRankRegular) (hB1 : B.radius ≤ 1)
    (f g : ZMod N → ℝ) {W A E R P : ℝ}
    (hW : 0 ≤ W) (hA : 0 ≤ A) (hE : 0 ≤ E) (hR : 0 ≤ R)
    (hWcap : W ≤ Real.exp A) (hwidth : Real.exp (-R) ≤ B.radius)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, g x ≤ W)
    (hcomplexity : 2 * (B.rank : ℝ) + A + E + R + 1612 ≤ P)
    (hprecision : E + 2 + (B.rank : ℝ) * (R + 10) ≤ P)
    (hcompare : CyclicNiltestUpperComparison.{0} 1 N P (Real.exp (-P)) f g) (z : ZMod N) :
    (𝔼 s ∈ B.carrier, 𝔼 t ∈ B.carrier, (f (z + s + t) - g (z + s + t))) ≤ Real.exp (-E) := by
  have hBpos : 0 < B.radius := (Real.exp_pos _).trans_le hwidth
  have hbudget : B.approximationComplexity
      (localizedAverageScale B.rank W (Real.exp (-E) / 2)) ≤ P := by
    have h := B.approximationComplexity_exp_le _
      (show 0 ≤ (B.rank : ℝ) + A + E + 1600 by positivity) hR
      (localizedAverageScale_exp_lower B.rank hW hWcap hA hE) hwidth
    exact h.trans (by linarith)
  have hhalf : Real.exp (-(E + 2)) ≤ Real.exp (-E) / 2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    calc
      _ ≤ Real.exp (-(E + 2)) * Real.exp 2 := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        linarith [Real.add_one_le_exp 2]
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have herror : Real.exp (-P) ≤ (Real.exp (-E) / 2) * ((B.carrier.card : ℝ) / N) := by
    calc
      _ ≤ Real.exp (-(E + 2 + (B.rank : ℝ) * (R + 10))) :=
        Real.exp_le_exp.mpr (neg_le_neg hprecision)
      _ = Real.exp (-(E + 2)) * Real.exp (-((B.rank : ℝ) * (R + 10))) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := mul_le_mul hhalf (B.card_ratio_ge_exp_width hB1 hwidth)
        (Real.exp_nonneg _) (by positivity)
  exact B.small_sum_average_of_niltest_comparison hBpos hB f g hW (Real.exp_pos _)
    hf hg herror hbudget hcompare z

end Erdos3.CyclicBohr.Set

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.WeightedTwistedTranslationLipschitz
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial Module NilpotentLieBCHGroup
open scoped NNReal TensorProduct

variable {m : ℕ} (w : Fin m → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
  [Fintype (WeightedBasisIndex w d)]
  [TopologicalSpace (ℝ ⊗[ℚ] weightedSubalgebra w d)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] weightedSubalgebra w d)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] weightedSubalgebra w d)]
  [T2Space (ℝ ⊗[ℚ] weightedSubalgebra w d)]

noncomputable def translationDisplacementNN : ℝ≥0 :=
  ⟨weightedTranslationDisplacementConstant d m (Fintype.card (WeightedBasisIndex w d)),
    (weightedTranslationDisplacementConstant_pos _ _ _).le⟩

noncomputable def bufferedTranslationTermLip (Ψ : PatchKernel m) (M : ℝ≥0) : ℝ≥0 :=
  let C := translationDisplacementNN w d
  max (8 * C) ((Ψ.lip + ⟨2 * Real.pi, by positivity⟩ * (1 + M * m * d)) * C)

theorem bufferedTranslationTerm_lipschitz
    (hd : 0 < d) (hwd : ∀ i, w i ≤ d)
    (Ψ : PatchKernel m) (D₀ : MvPolynomial (Fin m) ℝ) (M : ℝ≥0)
    (hdegree : D₀.totalDegree ≤ d) (hD : realPolynomialMass D₀ ≤ M)
    (β : Fin m → ℤ) :
    letI := rightMetricSpace
      (hnil := (weightedFiltration w d hwd).realification.lowerCentralSeries_eq_bot)
      ((weightedOrderedBasis w d hw).baseChange ℝ)
    LipschitzWith (bufferedTranslationTermLip w d Ψ M)
      (fun g => bufferedTranslationTerm Ψ D₀ (bchRealTranslationHom w d hwd g) β) := by
  let := rightMetricSpace
    (hnil := (weightedFiltration w d hwd).realification.lowerCentralSeries_eq_bot)
    ((weightedOrderedBasis w d hw).baseChange ℝ)
  let C := translationDisplacementNN w d
  let L : ℝ≥0 := (Ψ.lip + ⟨2 * Real.pi, by positivity⟩ * (1 + M * m * d)) * C
  have hC : 0 < (C : ℝ) := weightedTranslationDisplacementConstant_pos _ _ _
  have heq : bufferedTranslationTermLip w d Ψ M = max (2 * (4 * C)) L := by
    dsimp [bufferedTranslationTermLip, L]
    congr 1
    ring
  rw [heq]
  apply lipschitzWith_of_complex_unit_near _ (4 * C) L
  · intro g
    simp only [bufferedTranslationTerm, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Ψ.nonneg _)]
    exact Ψ.le_one _
  · intro x y hnear
    let z := x * y⁻¹
    have hz : z * y = x := by dsimp [z]; group
    have hdist : dist 1 z = dist x y := by
      have hh := (rightMetricSpace_isometry_mul_right
        ((weightedOrderedBasis w d hw).baseChange ℝ) y⁻¹).dist_eq y x
      simpa only [z, mul_inv_cancel, dist_comm y x] using hh
    have hsmall : (C : ℝ) * dist x y ≤ 1 / 4 := by
      simp only [NNReal.coe_mul, NNReal.coe_ofNat] at hnear
      linarith
    have hnearz : dist 1 z ≤ 1 / (C : ℝ) := by
      rw [hdist, le_div_iff₀ hC]
      nlinarith
    have hnearz' : dist 1 z ≤ 1 / weightedTranslationDisplacementConstant d m
        (Fintype.card (WeightedBasisIndex w d)) := hnearz
    have hb := bchRealTranslation_bounds_near_one w d hw hd hwd z
      (by simpa only [Fintype.card_fin] using hnearz')
    simp only [Fintype.card_fin] at hb
    change (∀ i, |(bchRealTranslationHom w d hwd z).base i| ≤ (C : ℝ) * dist 1 z) ∧
      ∀ a : Fin m → ℝ, (∀ i, |a i| ≤ 1) →
        |eval a (bchRealTranslationHom w d hwd z).polynomial| ≤ (C : ℝ) * dist 1 z at hb
    rw [hdist] at hb
    have h := bufferedTranslationTerm_increment_bound Ψ D₀
      (bchRealTranslationHom w d hwd z) (bchRealTranslationHom w d hwd y) β
      (mul_nonneg hC.le dist_nonneg) hsmall hdegree hD hb.1 hb.2
    rw [← map_mul, hz] at h
    change _ ≤ ((Ψ.lip : ℝ) + 2 * Real.pi * (1 + (M : ℝ) * m * d)) *
      (C : ℝ) * dist x y
    simpa only [mul_assoc] using h

theorem bufferedTranslationPhase_lipschitz
    (hd : 0 < d) (hwd : ∀ i, w i ≤ d)
    (Ψ : PatchKernel m) (D₀ : MvPolynomial (Fin m) ℝ) (M : ℝ≥0)
    (hdegree : D₀.totalDegree ≤ d) (hD : realPolynomialMass D₀ ≤ M) :
    letI := rightMetricSpace
      (hnil := (weightedFiltration w d hwd).realification.lowerCentralSeries_eq_bot)
      ((weightedOrderedBasis w d hw).baseChange ℝ)
    LipschitzWith (2 * bufferedTranslationTermLip w d Ψ M)
      (fun g => bufferedTranslationPhase Ψ D₀ (bchRealTranslationHom w d hwd g)) := by
  let := rightMetricSpace
    (hnil := (weightedFiltration w d hwd).realification.lowerCentralSeries_eq_bot)
    ((weightedOrderedBasis w d hw).baseChange ℝ)
  exact separated_complex_tsum_lipschitz
    (fun β g => bufferedTranslationTerm Ψ D₀ (bchRealTranslationHom w d hwd g) β)
    (fun β => bufferedTranslationTerm_lipschitz w d hw hd hwd Ψ D₀ M hdegree hD β)
    (fun g β γ => bufferedTranslationTerm_unique Ψ D₀ (bchRealTranslationHom w d hwd g) β γ)

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3

private theorem complex_mul_sub_mul_le_unit (a b c e : ℂ)
    (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    ‖a * b - c * e‖ ≤ ‖a - c‖ + ‖b - e‖ := by
  rw [show a * b - c * e = (a - c) * b + c * (b - e) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul]
  exact add_le_add
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hb (norm_nonneg (a - c)))
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (norm_nonneg (b - e)))

namespace PolynomialTranslationLie

open MvPolynomial NilpotentLieBCHGroup
open scoped NNReal TensorProduct

variable {m : ℕ} (w : Fin m → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
    [Fintype (WeightedBasisIndex w d)]
    [TopologicalSpace (ℝ ⊗[ℚ] weightedSubalgebra w d)]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] weightedSubalgebra w d)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] weightedSubalgebra w d)]
    [T2Space (ℝ ⊗[ℚ] weightedSubalgebra w d)]

noncomputable def twistedBufferedTranslationTermLip (Ψ : PatchKernel m) (A K : ℝ≥0) : ℝ≥0 :=
  max (2 * translationDisplacementNN w d)
    (bufferedTranslationTermLip w d Ψ A + K * translationDisplacementNN w d)

theorem twistedBufferedTranslationTerm_lipschitz (hd : 0 < d) (hwd : ∀ i, w i ≤ d)
    (M : ℕ) (Ψ : PatchKernel m) (D₀ : MvPolynomial (Fin m) ℝ) (A K : ℝ≥0)
    (hdegree : D₀.totalDegree ≤ d) (hD : realPolynomialMass D₀ ≤ A)
    (T : (Fin m → ℝ) → (Fin m → ZMod M) → ℂ)
    (hT : ∀ x r, ‖T x r‖ ≤ 1) (hLip : ∀ r, LipschitzWith K (fun x => T x r))
    (β : Fin m → ℤ) :
    letI := rightMetricSpace
      (hnil := (weightedFiltration w d hwd).realification.lowerCentralSeries_eq_bot)
      ((weightedOrderedBasis w d hw).baseChange ℝ)
    LipschitzWith (twistedBufferedTranslationTermLip w d Ψ A K)
      (fun g => twistedBufferedTranslationTerm M Ψ D₀ T (bchRealTranslationHom w d hwd g) β) := by
  let := rightMetricSpace
    (hnil := (weightedFiltration w d hwd).realification.lowerCentralSeries_eq_bot)
    ((weightedOrderedBasis w d hw).baseChange ℝ)
  let C := translationDisplacementNN w d
  let B := bufferedTranslationTermLip w d Ψ A
  let ρ := bchRealTranslationHom w d hwd
  have hC : 0 < (C : ℝ) := weightedTranslationDisplacementConstant_pos _ _ _
  apply lipschitzWith_of_complex_unit_near _ C (B + K * C)
  · intro g
    exact twistedBufferedTranslationTerm_norm_le_one M Ψ D₀ T hT (ρ g) β
  · intro x y hnear
    let z := x * y⁻¹
    have hz : z * y = x := by dsimp [z]; group
    have hdist : dist 1 z = dist x y := by
      have hh := (rightMetricSpace_isometry_mul_right
        ((weightedOrderedBasis w d hw).baseChange ℝ) y⁻¹).dist_eq y x
      simpa only [z, mul_inv_cancel, dist_comm y x] using hh
    have hnearz : dist 1 z ≤ 1 / (C : ℝ) := by
      rw [hdist, le_div_iff₀ hC]
      simpa only [mul_comm] using hnear.le
    have hbounds := bchRealTranslation_bounds_near_one w d hw hd hwd z
    simp only [Fintype.card_fin] at hbounds
    have hb := (hbounds hnearz).1
    change ∀ i, |(ρ z).base i| ≤ (C : ℝ) * dist 1 z at hb
    rw [hdist] at hb
    let rx := fun i => (ρ x).base i - (β i : ℝ)
    let ry := fun i => (ρ y).base i - (β i : ℝ)
    have hres : dist rx ry ≤ (C : ℝ) * dist x y := by
      apply (dist_pi_le_iff (mul_nonneg C.coe_nonneg dist_nonneg)).mpr
      intro i
      have hbase : (ρ x).base i = (ρ z).base i + (ρ y).base i := by
        rw [← hz, map_mul]
        rfl
      dsimp [rx, ry]
      rw [Real.dist_eq, hbase]
      rw [show (ρ z).base i + (ρ y).base i - (β i : ℝ) -
        ((ρ y).base i - (β i : ℝ)) = (ρ z).base i by ring]
      exact hb i
    have hmult : ‖T rx (fun i => (β i : ZMod M)) - T ry (fun i => (β i : ZMod M))‖ ≤
        (K : ℝ) * ((C : ℝ) * dist x y) := by
      simpa only [dist_eq_norm] using
        ((hLip (fun i => (β i : ZMod M))).dist_le_mul rx ry).trans
          (mul_le_mul_of_nonneg_left hres K.coe_nonneg)
    have hphase : ‖bufferedTranslationTerm Ψ D₀ (ρ x) β -
        bufferedTranslationTerm Ψ D₀ (ρ y) β‖ ≤ (B : ℝ) * dist x y := by
      simpa only [dist_eq_norm] using
        (bufferedTranslationTerm_lipschitz w d hw hd hwd Ψ D₀ A hdegree hD β).dist_le_mul x y
    have hbx : ‖bufferedTranslationTerm Ψ D₀ (ρ x) β‖ ≤ 1 := by
      simp only [bufferedTranslationTerm, norm_mul, Circle.norm_coe, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Ψ.nonneg _)]
      exact Ψ.le_one _
    have hmul := complex_mul_sub_mul_le_unit
      (T rx (fun i => (β i : ZMod M))) (bufferedTranslationTerm Ψ D₀ (ρ x) β)
      (T ry (fun i => (β i : ZMod M))) (bufferedTranslationTerm Ψ D₀ (ρ y) β)
      hbx (hT _ _)
    apply hmul.trans
    apply (add_le_add hmult hphase).trans_eq
    simp only [NNReal.coe_add, NNReal.coe_mul]
    ring

theorem twistedBufferedTranslationPhase_lipschitz (hd : 0 < d) (hwd : ∀ i, w i ≤ d)
    (M : ℕ) (Ψ : PatchKernel m) (D₀ : MvPolynomial (Fin m) ℝ) (A K : ℝ≥0)
    (hdegree : D₀.totalDegree ≤ d) (hD : realPolynomialMass D₀ ≤ A)
    (T : (Fin m → ℝ) → (Fin m → ZMod M) → ℂ)
    (hT : ∀ x r, ‖T x r‖ ≤ 1) (hLip : ∀ r, LipschitzWith K (fun x => T x r)) :
    letI := rightMetricSpace
      (hnil := (weightedFiltration w d hwd).realification.lowerCentralSeries_eq_bot)
      ((weightedOrderedBasis w d hw).baseChange ℝ)
    LipschitzWith (2 * twistedBufferedTranslationTermLip w d Ψ A K)
      (fun g => twistedBufferedTranslationPhase M Ψ D₀ T (bchRealTranslationHom w d hwd g)) := by
  let := rightMetricSpace
    (hnil := (weightedFiltration w d hwd).realification.lowerCentralSeries_eq_bot)
    ((weightedOrderedBasis w d hw).baseChange ℝ)
  exact separated_complex_tsum_lipschitz
    (fun β g => twistedBufferedTranslationTerm M Ψ D₀ T (bchRealTranslationHom w d hwd g) β)
    (fun β => twistedBufferedTranslationTerm_lipschitz w d hw hd hwd M Ψ D₀ A K
      hdegree hD T hT hLip β)
    (fun g β γ => twistedBufferedTranslationTerm_unique M Ψ D₀ T
      (bchRealTranslationHom w d hwd g) β γ)

end PolynomialTranslationLie

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.MajorTranslationDegreeSymbol
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial

variable {U B : Type*}

theorem majorTranslationJointPolynomial_sub_degree_top_lower (w : B → ℕ)
    {d : ℕ} {D : MvPolynomial (U ⊕ B) ℝ}
    (hD : D ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
    (A : B → MvPolynomial U ℝ) (hA : ∀ j, (A j).totalDegree ≤ w j) :
    majorTranslationJointPolynomial D A -
      majorTranslationJointPolynomial
        (weightedHomogeneousComponent (Sum.elim (fun _ : U => 1) w) d D) A ∈
      weightedSupportLT (Sum.elim (fun _ : U => 1) w) d := by
  rw [← majorTranslationJointPolynomial_sub]
  exact majorTranslationJointPolynomial_lower w
    (weightedTopPart_remainder_lt (Sum.elim (fun _ : U => 1) w) hD) A hA

theorem majorTranslationJointPolynomial_degree_weightedHomogeneousComponent (w : B → ℕ)
    {d : ℕ} {D : MvPolynomial (U ⊕ B) ℝ}
    (hD : D ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
    (A : B → MvPolynomial U ℝ) (hA : ∀ j, (A j).totalDegree ≤ w j) :
    weightedHomogeneousComponent (Sum.elim (fun _ : U => 1) w) d
        (majorTranslationJointPolynomial D A) =
      majorTranslationJointPolynomial
        (weightedHomogeneousComponent (Sum.elim (fun _ : U => 1) w) d D)
        (majorTranslationTopCoordinates w A) := by
  have hlower := majorTranslationJointPolynomial_sub_degree_top_lower w hD A hA
  have hzero : weightedHomogeneousComponent (Sum.elim (fun _ : U => 1) w) d
      (majorTranslationJointPolynomial D A -
        majorTranslationJointPolynomial
          (weightedHomogeneousComponent (Sum.elim (fun _ : U => 1) w) d D) A) = 0 :=
    weightedHomogeneousComponent_eq_zero' d _ (fun α hα => (hlower hα).ne)
  rw [map_sub, sub_eq_zero] at hzero
  rw [hzero]
  exact majorTranslationJointPolynomial_weightedHomogeneousComponent w
    (weightedHomogeneousComponent_isWeightedHomogeneous _ _) A hA

theorem majorTranslationJointPolynomial_degree_slot_top (w : B → ℕ)
    {d : ℕ} {D : MvPolynomial (U ⊕ B) ℝ}
    (hD : D ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
    (A : B → MvPolynomial U ℝ) (hA : ∀ j, (A j).totalDegree ≤ w j) (α : B →₀ ℕ) :
    weightedHomogeneousComponent (fun _ : U => 1) (d - Finsupp.weight w α)
        (polynomialSlotCoefficient α (majorTranslationJointPolynomial D A)) =
      polynomialSlotCoefficient α
        (majorTranslationJointPolynomial
          (weightedHomogeneousComponent (Sum.elim (fun _ : U => 1) w) d D)
          (majorTranslationTopCoordinates w A)) := by
  rw [polynomialSlotCoefficient_weightedHomogeneousComponent (fun _ : U => 1) w
    (majorTranslationJointPolynomial_degree w hD A hA),
    majorTranslationJointPolynomial_degree_weightedHomogeneousComponent w hD A hA]

end Erdos3

end

section

namespace Erdos3

open Module VectorPolynomial
open scoped TensorProduct

theorem ofCoordinates_mem_gradedPolynomialSubmodule
    {σ ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
    [IsScalarTower ℚ ℝ L] (b : Basis ι ℝ L) (ω : ι → ℕ) (v : σ → ℕ)
    (P : ι → MvPolynomial σ ℝ)
    (hP : ∀ i, (P i).IsWeightedHomogeneous v (ω i)) :
    ofCoordinates (R := ℚ) b P ∈ gradedPolynomialSubmodule b ω v := by
  classical
  intro α
  change basisGradeProjection b ω (Finsupp.weight v α)
    (coefficients (ofCoordinates (R := ℚ) b P) α) = _
  apply b.repr.injective
  ext i
  have hc : b.repr (coefficients (ofCoordinates (R := ℚ) b P) α) i =
      (P i).coeff α := by
    change (b.coord i).toAddMonoidHom (coefficients (ofCoordinates (R := ℚ) b P) α) = _
    rw [← coeff_coordinate, coordinate_ofCoordinates]
  rw [basisGradeProjection_repr, hc]
  by_cases hi : ω i = Finsupp.weight v α
  · rw [ite_eq_left hi]
  · rw [ite_eq_right hi, (hP i).coeff_eq_zero α (Ne.symm hi)]

namespace NilpotentLieFiltration

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (v : σ → ℕ)

theorem realSymbolRepresentative_of_gradedPolynomial
    (P : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hP : P ∈ gradedPolynomialSubmodule (b.baseChange ℝ) ω v) :
    F.realSymbolRepresentative b ω hlayers v (F.realSymbolOfPolynomial b ω hlayers v P) = P := by
  apply coefficients.injective
  ext α
  apply (b.baseChange ℝ).repr.injective
  ext i
  by_cases h : Finsupp.weight v α = ω i
  · rw [F.realSymbolRepresentative_coefficient b ω hlayers v
      (F.realSymbolOfPolynomial b ω hlayers v P) ⟨(α, i), h⟩]
    exact F.realSymbolOfPolynomial_coordinate b ω hlayers v P ⟨(α, i), h⟩
  · rw [F.realSymbolRepresentative_coefficient_of_ne b ω hlayers v _ α i h]
    have hi := congrArg (fun x => (b.baseChange ℝ).repr x i) (hP α)
    simp only [LinearMap.restrictScalars_apply] at hi
    rw [basisGradeProjection_repr, ite_eq_right (Ne.symm h)] at hi
    exact hi

theorem realSymbolRepresentative_polynomialOrbit
    (p : F.realification.PolynomialOrbit v)
    (hp : p.log ∈ gradedPolynomialSubmodule (b.baseChange ℝ) ω v) :
    F.realSymbolRepresentative b ω hlayers v
      ((F.realPolynomialSymbolHom b ω hlayers v
        (F.realification.polynomialOrbitCoordinates v p)).coord) = p.log := by
  rw [F.realPolynomialSymbolHom_coord, F.realPolynomialSymbolMap_apply,
    F.realification.polynomialOrbitCoordinates_log]
  exact F.realSymbolRepresentative_of_gradedPolynomial b ω hlayers v p.log hp

theorem realCoordinatePolynomialOrbit_log_mem_graded [Fintype ι]
    (P : ι → MvPolynomial σ ℝ)
    (hP : ∀ i, P i ∈ weightedSupportLE v (ω i))
    (hhom : ∀ i, (P i).IsWeightedHomogeneous v (ω i)) :
    (F.realCoordinatePolynomialOrbit b ω hlayers v P hP).log ∈
      gradedPolynomialSubmodule (b.baseChange ℝ) ω v := by
  rw [F.realCoordinatePolynomialOrbit_log]
  exact ofCoordinates_mem_gradedPolynomialSubmodule (b.baseChange ℝ) ω v P hhom

end NilpotentLieFiltration
end Erdos3

end

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial Module
open scoped TensorProduct

variable {U B : Type*} [Fintype B]

theorem exists_translation_coordinate_polynomialOrbit
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (A : B → MvPolynomial U ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i)
    (P : MvPolynomial (U ⊕ B) ℝ)
    (hP : P ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
    (hPslot : ∀ u : U → ℝ,
      specializeMajorParameters (RingHom.id ℝ) P u ∈ weightedSupportLT w d) :
    ∃ p : (weightedFiltration w d hwd).realification.PolynomialOrbit (fun _ : U => 1),
      ∀ u : U → ℝ,
        bchRealTranslationHom w d hwd
          ((weightedFiltration w d hwd).realification.polynomialOrbitRealEval
            (fun _ : U => 1) u p) =
          ⟨fun i => eval u (A i), specializeMajorParameters (RingHom.id ℝ) P u⟩ := by
  classical
  let := weightedBasisIndex_finite w d hw
  let : Fintype (WeightedBasisIndex w d) := Fintype.ofFinite _
  let F := weightedFiltration w d hwd
  let b := weightedBasis w d hw
  let ω := weightedBasisGrade w d
  have hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}) :=
    weightedFiltration_layer_eq_span w d hw hwd
  let Acoord : WeightedBasisIndex w d → MvPolynomial U ℝ := Sum.elim A (fun _ => 0)
  let Pcoord : WeightedBasisIndex w d → MvPolynomial U ℝ :=
    Sum.elim (fun _ => 0) (fun α => polynomialSlotCoefficient α.val P)
  have hAcoord : ∀ i, Acoord i ∈ weightedSupportLE (fun _ : U => 1) (ω i) := by
    intro i
    cases i with
    | inl i => exact (mem_weightedSupportLE_one_iff _ _).mpr (hA i)
    | inr α => exact Submodule.zero_mem _
  have hPcoord : ∀ i, Pcoord i ∈ weightedSupportLE (fun _ : U => 1) (ω i) := by
    intro i
    cases i with
    | inl i => exact Submodule.zero_mem _
    | inr α => exact polynomialSlotCoefficient_degree (fun _ : U => 1) w hP α.val
  let a := F.realCoordinatePolynomialOrbit b ω hlayers (fun _ : U => 1) Acoord hAcoord
  let q := F.realCoordinatePolynomialOrbit b ω hlayers (fun _ : U => 1) Pcoord hPcoord
  have ha (u : U → ℝ) : bchRealTranslationHom w d hwd
      (F.realification.polynomialOrbitRealEval (fun _ : U => 1) u a) =
        ⟨fun i => eval u (A i), 0⟩ := by
    let g := F.realification.polynomialOrbitRealEval (fun _ : U => 1) u a
    have hs := realShearEmbedding_shape_of_coordinates w d hw g.coord
      (fun i => eval u (A i)) (0 : weightedSupportLT (R := ℝ) w d) ?_ ?_
    · exact bchRealTranslationHom_pure_base_of_shape w d hwd g.coord _ hs.1
        (by simpa only [ZeroMemClass.coe_zero, map_zero] using hs.2)
    · intro i
      exact F.realCoordinatePolynomialOrbit_eval_coordinates b ω hlayers _ Acoord hAcoord u (Sum.inl i)
    · intro α
      have h := F.realCoordinatePolynomialOrbit_eval_coordinates b ω hlayers _ Acoord hAcoord u (Sum.inr α)
      simpa only [Acoord, Sum.elim_inr, map_zero, ZeroMemClass.coe_zero,
        AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using h
  have hq (u : U → ℝ) : bchRealTranslationHom w d hwd
      (F.realification.polynomialOrbitRealEval (fun _ : U => 1) u q) =
        ⟨0, specializeMajorParameters (RingHom.id ℝ) P u⟩ := by
    let g := F.realification.polynomialOrbitRealEval (fun _ : U => 1) u q
    let Pu : weightedSupportLT (R := ℝ) w d :=
      ⟨specializeMajorParameters (RingHom.id ℝ) P u, hPslot u⟩
    have hs := realShearEmbedding_shape_of_coordinates w d hw g.coord 0 Pu ?_ ?_
    · exact bchRealTranslationHom_pure_polynomial_of_shape w d hwd g.coord Pu.val
        (fun i => by simpa only [Pi.zero_apply, map_zero] using hs.1 i) hs.2
    · intro i
      have h := F.realCoordinatePolynomialOrbit_eval_coordinates b ω hlayers _ Pcoord hPcoord u (Sum.inl i)
      simpa only [Pcoord, Sum.elim_inl, map_zero, Pi.zero_apply] using h
    · intro α
      have h := F.realCoordinatePolynomialOrbit_eval_coordinates b ω hlayers _ Pcoord hPcoord u (Sum.inr α)
      change (b.baseChange ℝ).repr g.coord (Sum.inr α) = eval u (polynomialSlotCoefficient α.val P) at h
      rw [h]
      simpa only [MvPolynomial.aeval_eq_eval, Pu, specializeMajorParameters,
        RingHom.comp_id, MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq,
        Algebra.algebraMap_self, MvPolynomial.eval₂_id, MvPolynomial.coe_eval₂Hom] using
        polynomialSlotCoefficient_eval u α.val P
  refine ⟨a * q, fun u => ?_⟩
  rw [map_mul, map_mul, ha, hq]
  apply PolynomialTranslationGroupOver.ext <;> simp

theorem exists_majorTranslation_polynomialOrbit_of_degree
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (D : MvPolynomial (U ⊕ B) ℝ)
    (hD : D ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
    (A : B → MvPolynomial U ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i) :
    ∃ p : (weightedFiltration w d hwd).realification.PolynomialOrbit (fun _ : U => 1),
      ∀ u : U → ℝ,
        bchRealTranslationHom w d hwd
          ((weightedFiltration w d hwd).realification.polynomialOrbitRealEval
            (fun _ : U => 1) u p) =
          algebraicMajorSymbol D (specializeMajorParameters (RingHom.id ℝ) D 0) A u := by
  obtain ⟨p, hp⟩ := exists_translation_coordinate_polynomialOrbit w d hw hwd A hA
    (majorTranslationJointPolynomial D A)
    (majorTranslationJointPolynomial_degree w hD A hA)
    (majorTranslationJointPolynomial_specialize_lower w hw hD A)
  refine ⟨p, fun u => ?_⟩
  rw [hp u, majorTranslationJointPolynomial_specialize]
  rfl

theorem exists_majorTranslation_polynomialOrbit
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (D : MvPolynomial (U ⊕ B) ℝ)
    (hD : D.IsWeightedHomogeneous (Sum.elim (fun _ : U => 1) w) d)
    (A : B → MvPolynomial U ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i) :
    ∃ p : (weightedFiltration w d hwd).realification.PolynomialOrbit (fun _ : U => 1),
      ∀ u : U → ℝ,
        bchRealTranslationHom w d hwd
          ((weightedFiltration w d hwd).realification.polynomialOrbitRealEval
            (fun _ : U => 1) u p) =
          algebraicMajorSymbol D (specializeMajorParameters (RingHom.id ℝ) D 0) A u :=
  exists_majorTranslation_polynomialOrbit_of_degree w d hw hwd D
    (fun _ hα => (hD (mem_support_iff.mp hα)).le) A hA

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial

variable {U B : Type*}

noncomputable def translationBaseCoordinatePolynomial
    (w : B → ℕ) (d : ℕ) (A : B → MvPolynomial U ℝ) :
    WeightedBasisIndex w d → MvPolynomial U ℝ :=
  Sum.elim A (fun _ => 0)

noncomputable def translationPolynomialCoordinatePolynomial
    (w : B → ℕ) (d : ℕ) (P : MvPolynomial (U ⊕ B) ℝ) :
    WeightedBasisIndex w d → MvPolynomial U ℝ :=
  Sum.elim (fun _ => 0) (fun α => polynomialSlotCoefficient α.val P)

theorem translationBaseCoordinatePolynomial_adapted
    (w : B → ℕ) (d : ℕ) (A : B → MvPolynomial U ℝ)
    (hA : ∀ i, (A i).totalDegree ≤ w i) (i : WeightedBasisIndex w d) :
    translationBaseCoordinatePolynomial w d A i ∈
      weightedSupportLE (fun _ : U => 1) (weightedBasisGrade w d i) := by
  cases i with
  | inl i => exact (mem_weightedSupportLE_one_iff _ _).mpr (hA i)
  | inr α => exact Submodule.zero_mem _

theorem translationPolynomialCoordinatePolynomial_adapted
    (w : B → ℕ) (d : ℕ) (P : MvPolynomial (U ⊕ B) ℝ)
    (hP : P ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
    (i : WeightedBasisIndex w d) :
    translationPolynomialCoordinatePolynomial w d P i ∈
      weightedSupportLE (fun _ : U => 1) (weightedBasisGrade w d i) := by
  cases i with
  | inl i => exact Submodule.zero_mem _
  | inr α => exact polynomialSlotCoefficient_degree (fun _ : U => 1) w hP α.val

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial Module
open scoped TensorProduct

variable {U B : Type*} [Fintype B]

noncomputable def translationBasePolynomialOrbit
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (A : B → MvPolynomial U ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i) :
    (weightedFiltration w d hwd).realification.PolynomialOrbit (fun _ : U => 1) := by
  letI := weightedBasisIndex_finite w d hw
  letI : Fintype (WeightedBasisIndex w d) := Fintype.ofFinite _
  exact (weightedFiltration w d hwd).realCoordinatePolynomialOrbit
    (weightedBasis w d hw) (weightedBasisGrade w d)
    (weightedFiltration_layer_eq_span w d hw hwd) (fun _ : U => 1)
    (translationBaseCoordinatePolynomial w d A)
    (translationBaseCoordinatePolynomial_adapted w d A hA)

noncomputable def translationPurePolynomialOrbit
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (P : MvPolynomial (U ⊕ B) ℝ)
    (hP : P ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d) :
    (weightedFiltration w d hwd).realification.PolynomialOrbit (fun _ : U => 1) := by
  letI := weightedBasisIndex_finite w d hw
  letI : Fintype (WeightedBasisIndex w d) := Fintype.ofFinite _
  exact (weightedFiltration w d hwd).realCoordinatePolynomialOrbit
    (weightedBasis w d hw) (weightedBasisGrade w d)
    (weightedFiltration_layer_eq_span w d hw hwd) (fun _ : U => 1)
    (translationPolynomialCoordinatePolynomial w d P)
    (translationPolynomialCoordinatePolynomial_adapted w d P hP)

noncomputable def translationCoordinatePolynomialOrbit
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (A : B → MvPolynomial U ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i)
    (P : MvPolynomial (U ⊕ B) ℝ)
    (hP : P ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d) :
    (weightedFiltration w d hwd).realification.PolynomialOrbit (fun _ : U => 1) :=
  translationBasePolynomialOrbit w d hw hwd A hA *
    translationPurePolynomialOrbit w d hw hwd P hP

@[simp] theorem translationBasePolynomialOrbit_log
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (A : B → MvPolynomial U ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i) :
    letI := weightedBasisIndex_finite w d hw
    letI : Fintype (WeightedBasisIndex w d) := Fintype.ofFinite _
    (translationBasePolynomialOrbit w d hw hwd A hA).log =
      VectorPolynomial.ofCoordinates (R := ℚ) ((weightedBasis w d hw).baseChange ℝ)
        (translationBaseCoordinatePolynomial w d A) := rfl

@[simp] theorem translationPurePolynomialOrbit_log
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (P : MvPolynomial (U ⊕ B) ℝ)
    (hP : P ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d) :
    letI := weightedBasisIndex_finite w d hw
    letI : Fintype (WeightedBasisIndex w d) := Fintype.ofFinite _
    (translationPurePolynomialOrbit w d hw hwd P hP).log =
      VectorPolynomial.ofCoordinates (R := ℚ) ((weightedBasis w d hw).baseChange ℝ)
        (translationPolynomialCoordinatePolynomial w d P) := rfl

@[simp] theorem translationBasePolynomialOrbit_coordinate
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (A : B → MvPolynomial U ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i)
    (i : WeightedBasisIndex w d) :
    VectorPolynomial.coordinate (((weightedBasis w d hw).baseChange ℝ).coord i).toAddMonoidHom
      (translationBasePolynomialOrbit w d hw hwd A hA).log =
        translationBaseCoordinatePolynomial w d A i := by
  let := weightedBasisIndex_finite w d hw
  let : Fintype (WeightedBasisIndex w d) := Fintype.ofFinite _
  exact (weightedFiltration w d hwd).realCoordinatePolynomialOrbit_coordinate
    (weightedBasis w d hw) (weightedBasisGrade w d)
    (weightedFiltration_layer_eq_span w d hw hwd) (fun _ : U => 1)
    (translationBaseCoordinatePolynomial w d A)
    (translationBaseCoordinatePolynomial_adapted w d A hA) i

@[simp] theorem translationPurePolynomialOrbit_coordinate
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (P : MvPolynomial (U ⊕ B) ℝ)
    (hP : P ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
    (i : WeightedBasisIndex w d) :
    VectorPolynomial.coordinate (((weightedBasis w d hw).baseChange ℝ).coord i).toAddMonoidHom
      (translationPurePolynomialOrbit w d hw hwd P hP).log =
        translationPolynomialCoordinatePolynomial w d P i := by
  let := weightedBasisIndex_finite w d hw
  let : Fintype (WeightedBasisIndex w d) := Fintype.ofFinite _
  exact (weightedFiltration w d hwd).realCoordinatePolynomialOrbit_coordinate
    (weightedBasis w d hw) (weightedBasisGrade w d)
    (weightedFiltration_layer_eq_span w d hw hwd) (fun _ : U => 1)
    (translationPolynomialCoordinatePolynomial w d P)
    (translationPolynomialCoordinatePolynomial_adapted w d P hP) i

theorem translationBasePolynomialOrbit_eval_coordinates
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (A : B → MvPolynomial U ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i)
    (u : U → ℝ) (i : WeightedBasisIndex w d) :
    ((weightedBasis w d hw).baseChange ℝ).repr
      ((weightedFiltration w d hwd).realification.polynomialOrbitRealEval
        (fun _ : U => 1) u (translationBasePolynomialOrbit w d hw hwd A hA)).coord i =
      eval u (translationBaseCoordinatePolynomial w d A i) := by
  let := weightedBasisIndex_finite w d hw
  let : Fintype (WeightedBasisIndex w d) := Fintype.ofFinite _
  exact (weightedFiltration w d hwd).realCoordinatePolynomialOrbit_eval_coordinates
    (weightedBasis w d hw) (weightedBasisGrade w d)
    (weightedFiltration_layer_eq_span w d hw hwd) (fun _ : U => 1)
    (translationBaseCoordinatePolynomial w d A)
    (translationBaseCoordinatePolynomial_adapted w d A hA) u i

theorem translationPurePolynomialOrbit_eval_coordinates
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (P : MvPolynomial (U ⊕ B) ℝ)
    (hP : P ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
    (u : U → ℝ) (i : WeightedBasisIndex w d) :
    ((weightedBasis w d hw).baseChange ℝ).repr
      ((weightedFiltration w d hwd).realification.polynomialOrbitRealEval
        (fun _ : U => 1) u (translationPurePolynomialOrbit w d hw hwd P hP)).coord i =
      eval u (translationPolynomialCoordinatePolynomial w d P i) := by
  let := weightedBasisIndex_finite w d hw
  let : Fintype (WeightedBasisIndex w d) := Fintype.ofFinite _
  exact (weightedFiltration w d hwd).realCoordinatePolynomialOrbit_eval_coordinates
    (weightedBasis w d hw) (weightedBasisGrade w d)
    (weightedFiltration_layer_eq_span w d hw hwd) (fun _ : U => 1)
    (translationPolynomialCoordinatePolynomial w d P)
    (translationPolynomialCoordinatePolynomial_adapted w d P hP) u i

theorem translationBasePolynomialOrbit_realEval
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (A : B → MvPolynomial U ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i)
    (u : U → ℝ) :
    bchRealTranslationHom w d hwd
      ((weightedFiltration w d hwd).realification.polynomialOrbitRealEval
        (fun _ : U => 1) u (translationBasePolynomialOrbit w d hw hwd A hA)) =
      ⟨fun i => eval u (A i), 0⟩ := by
  let g := (weightedFiltration w d hwd).realification.polynomialOrbitRealEval
    (fun _ : U => 1) u (translationBasePolynomialOrbit w d hw hwd A hA)
  have hs := realShearEmbedding_shape_of_coordinates w d hw g.coord
    (fun i => eval u (A i)) (0 : weightedSupportLT (R := ℝ) w d) ?_ ?_
  · exact bchRealTranslationHom_pure_base_of_shape w d hwd g.coord _ hs.1
      (by simpa only [ZeroMemClass.coe_zero, map_zero] using hs.2)
  · intro i
    exact translationBasePolynomialOrbit_eval_coordinates w d hw hwd A hA u (Sum.inl i)
  · intro α
    simpa only [translationBaseCoordinatePolynomial, Sum.elim_inr, map_zero,
      ZeroMemClass.coe_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using
      translationBasePolynomialOrbit_eval_coordinates w d hw hwd A hA u (Sum.inr α)

theorem translationPurePolynomialOrbit_realEval
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (P : MvPolynomial (U ⊕ B) ℝ)
    (hP : P ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
    (hPslot : ∀ u : U → ℝ,
      specializeMajorParameters (RingHom.id ℝ) P u ∈ weightedSupportLT w d)
    (u : U → ℝ) :
    bchRealTranslationHom w d hwd
      ((weightedFiltration w d hwd).realification.polynomialOrbitRealEval
        (fun _ : U => 1) u (translationPurePolynomialOrbit w d hw hwd P hP)) =
      ⟨0, specializeMajorParameters (RingHom.id ℝ) P u⟩ := by
  let g := (weightedFiltration w d hwd).realification.polynomialOrbitRealEval
    (fun _ : U => 1) u (translationPurePolynomialOrbit w d hw hwd P hP)
  let Pu : weightedSupportLT (R := ℝ) w d :=
    ⟨specializeMajorParameters (RingHom.id ℝ) P u, hPslot u⟩
  have hs := realShearEmbedding_shape_of_coordinates w d hw g.coord 0 Pu ?_ ?_
  · exact bchRealTranslationHom_pure_polynomial_of_shape w d hwd g.coord Pu.val
      (fun i => by simpa only [Pi.zero_apply, map_zero] using hs.1 i) hs.2
  · intro i
    simpa only [translationPolynomialCoordinatePolynomial, Sum.elim_inl, map_zero,
      Pi.zero_apply] using
      translationPurePolynomialOrbit_eval_coordinates w d hw hwd P hP u (Sum.inl i)
  · intro α
    have h := translationPurePolynomialOrbit_eval_coordinates w d hw hwd P hP u (Sum.inr α)
    change ((weightedBasis w d hw).baseChange ℝ).repr g.coord (Sum.inr α) =
      eval u (polynomialSlotCoefficient α.val P) at h
    rw [h]
    simpa only [MvPolynomial.aeval_eq_eval, Pu, specializeMajorParameters,
      RingHom.comp_id, MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq,
      Algebra.algebraMap_self, MvPolynomial.eval₂_id, MvPolynomial.coe_eval₂Hom] using
      polynomialSlotCoefficient_eval u α.val P

theorem translationCoordinatePolynomialOrbit_realEval
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (A : B → MvPolynomial U ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i)
    (P : MvPolynomial (U ⊕ B) ℝ)
    (hP : P ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
    (hPslot : ∀ u : U → ℝ,
      specializeMajorParameters (RingHom.id ℝ) P u ∈ weightedSupportLT w d)
    (u : U → ℝ) :
    bchRealTranslationHom w d hwd
      ((weightedFiltration w d hwd).realification.polynomialOrbitRealEval
        (fun _ : U => 1) u (translationCoordinatePolynomialOrbit w d hw hwd A hA P hP)) =
      ⟨fun i => eval u (A i), specializeMajorParameters (RingHom.id ℝ) P u⟩ := by
  rw [translationCoordinatePolynomialOrbit, map_mul, map_mul,
    translationBasePolynomialOrbit_realEval, translationPurePolynomialOrbit_realEval
      w d hw hwd P hP hPslot]
  apply PolynomialTranslationGroupOver.ext <;> simp

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial Module VectorPolynomial
open NilpotentLieFiltration
open scoped TensorProduct

variable {U B : Type*} [Fintype B]

noncomputable def translationPolynomialSymbolHom
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d) :
    (weightedFiltration w d hwd).realification.PolynomialOrbit (fun _ : U => 1) →*
      (weightedFiltration w d hwd).RealPolynomialSymbolGroup (fun _ : U => 1) :=
  ((weightedFiltration w d hwd).realPolynomialSymbolHom
    (weightedBasis w d hw) (weightedBasisGrade w d)
    (weightedFiltration_layer_eq_span w d hw hwd) (fun _ : U => 1)).comp
      ((weightedFiltration w d hwd).realification.polynomialOrbitCoordinates
        (fun _ : U => 1)).toMonoidHom

@[simp] theorem translationPolynomialSymbolHom_coord
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (p : (weightedFiltration w d hwd).realification.PolynomialOrbit (fun _ : U => 1)) :
    (translationPolynomialSymbolHom w d hw hwd p).coord =
      (weightedFiltration w d hwd).realSymbolOfPolynomial
        (weightedBasis w d hw) (weightedBasisGrade w d)
        (weightedFiltration_layer_eq_span w d hw hwd) (fun _ : U => 1) p.log := rfl

noncomputable def translationPolynomialSymbolLift
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (x : (weightedFiltration w d hwd).RealPolynomialSymbolGroup (fun _ : U => 1)) :
    (weightedFiltration w d hwd).realification.PolynomialOrbit (fun _ : U => 1) :=
  ((weightedFiltration w d hwd).realification.polynomialOrbitCoordinates
    (fun _ : U => 1)).symm
      ((weightedFiltration w d hwd).realPolynomialSymbolLift
        (weightedBasis w d hw) (weightedBasisGrade w d)
        (weightedFiltration_layer_eq_span w d hw hwd) (fun _ : U => 1) x)

@[simp] theorem translationPolynomialSymbolLift_log
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (x : (weightedFiltration w d hwd).RealPolynomialSymbolGroup (fun _ : U => 1)) :
    (translationPolynomialSymbolLift w d hw hwd x).log =
      (weightedFiltration w d hwd).realSymbolRepresentative
        (weightedBasis w d hw) (weightedBasisGrade w d)
        (weightedFiltration_layer_eq_span w d hw hwd) (fun _ : U => 1) x.coord := rfl

@[simp] theorem translationPolynomialSymbolHom_lift
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (x : (weightedFiltration w d hwd).RealPolynomialSymbolGroup (fun _ : U => 1)) :
    translationPolynomialSymbolHom w d hw hwd
      (translationPolynomialSymbolLift w d hw hwd x) = x := by
  simp only [translationPolynomialSymbolHom, translationPolynomialSymbolLift,
    MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply,
    realPolynomialSymbolHom_lift]

theorem translationBasePolynomialOrbit_symbol_top
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (A : B → MvPolynomial U ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i) :
    translationPolynomialSymbolHom w d hw hwd
      (translationBasePolynomialOrbit w d hw hwd A hA) =
    translationPolynomialSymbolHom w d hw hwd
      (translationBasePolynomialOrbit w d hw hwd (majorTranslationTopCoordinates w A)
        (majorTranslationTopCoordinates_degree w A)) := by
  let := weightedBasisIndex_finite w d hw
  let : Fintype (WeightedBasisIndex w d) := Fintype.ofFinite _
  have hcoords : (fun i : WeightedBasisIndex w d =>
      weightedHomogeneousComponent (fun _ : U => 1) (weightedBasisGrade w d i)
        (translationBaseCoordinatePolynomial w d A i)) =
      translationBaseCoordinatePolynomial w d (majorTranslationTopCoordinates w A) := by
    funext i
    cases i with
    | inl i => rfl
    | inr α => exact map_zero _
  apply NilpotentLieBCHGroup.ext
  simp only [translationPolynomialSymbolHom_coord, translationBasePolynomialOrbit_log]
  rw [(weightedFiltration w d hwd).realSymbolOfPolynomial_ofCoordinates_top
    (weightedBasis w d hw) (weightedBasisGrade w d)
    (weightedFiltration_layer_eq_span w d hw hwd) (fun _ : U => 1)
    (translationBaseCoordinatePolynomial w d A)]
  rw [hcoords]

theorem translationPurePolynomialOrbit_symbol_eq_of_top
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (P Q : MvPolynomial (U ⊕ B) ℝ)
    (hP : P ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
    (hQ : Q ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
    (htop : ∀ α : B →₀ ℕ,
      weightedHomogeneousComponent (fun _ : U => 1) (d - Finsupp.weight w α)
        (polynomialSlotCoefficient α P) = polynomialSlotCoefficient α Q) :
    translationPolynomialSymbolHom w d hw hwd
      (translationPurePolynomialOrbit w d hw hwd P hP) =
    translationPolynomialSymbolHom w d hw hwd
      (translationPurePolynomialOrbit w d hw hwd Q hQ) := by
  let := weightedBasisIndex_finite w d hw
  let : Fintype (WeightedBasisIndex w d) := Fintype.ofFinite _
  have hcoords : (fun i : WeightedBasisIndex w d =>
      weightedHomogeneousComponent (fun _ : U => 1) (weightedBasisGrade w d i)
        (translationPolynomialCoordinatePolynomial w d P i)) =
      translationPolynomialCoordinatePolynomial w d Q := by
    funext i
    cases i with
    | inl i => exact map_zero _
    | inr α => exact htop α.val
  apply NilpotentLieBCHGroup.ext
  simp only [translationPolynomialSymbolHom_coord, translationPurePolynomialOrbit_log]
  rw [(weightedFiltration w d hwd).realSymbolOfPolynomial_ofCoordinates_top
    (weightedBasis w d hw) (weightedBasisGrade w d)
    (weightedFiltration_layer_eq_span w d hw hwd) (fun _ : U => 1)
    (translationPolynomialCoordinatePolynomial w d P)]
  rw [hcoords]

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial Module
open scoped TensorProduct

variable {U B : Type*} [Fintype B]

noncomputable def majorTranslationPolynomialOrbit
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (D : MvPolynomial (U ⊕ B) ℝ)
    (hD : D ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
    (A : B → MvPolynomial U ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i) :
    (weightedFiltration w d hwd).realification.PolynomialOrbit (fun _ : U => 1) :=
  translationCoordinatePolynomialOrbit w d hw hwd A hA
    (majorTranslationJointPolynomial D A) (majorTranslationJointPolynomial_degree w hD A hA)

theorem majorTranslationPolynomialOrbit_realEval
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (D : MvPolynomial (U ⊕ B) ℝ)
    (hD : D ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
    (A : B → MvPolynomial U ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i)
    (u : U → ℝ) :
    bchRealTranslationHom w d hwd
      ((weightedFiltration w d hwd).realification.polynomialOrbitRealEval
        (fun _ : U => 1) u (majorTranslationPolynomialOrbit w d hw hwd D hD A hA)) =
      algebraicMajorSymbol D (specializeMajorParameters (RingHom.id ℝ) D 0) A u := by
  rw [majorTranslationPolynomialOrbit, translationCoordinatePolynomialOrbit_realEval
    w d hw hwd A hA _ _ (majorTranslationJointPolynomial_specialize_lower w hw hD A),
    majorTranslationJointPolynomial_specialize]
  rfl

theorem majorTranslationPolynomialOrbit_top_log_graded
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (D : MvPolynomial (U ⊕ B) ℝ)
    (hD : D.IsWeightedHomogeneous (Sum.elim (fun _ : U => 1) w) d)
    (A : B → MvPolynomial U ℝ) :
    (majorTranslationPolynomialOrbit w d hw hwd D
      (fun _ hα => (hD (mem_support_iff.mp hα)).le)
      (majorTranslationTopCoordinates w A) (majorTranslationTopCoordinates_degree w A)).log ∈
      gradedPolynomialSubmodule ((weightedBasis w d hw).baseChange ℝ)
        (weightedBasisGrade w d) (fun _ : U => 1) := by
  let := weightedBasisIndex_finite w d hw
  let : Fintype (WeightedBasisIndex w d) := Fintype.ofFinite _
  apply (weightedFiltration w d hwd).realPolynomialOrbit_log_mul_mem_graded
    (weightedBasis w d hw) (weightedBasisGrade w d) (fun _ : U => 1)
    (weightedBasis_homogeneous_brackets w d hw)
  · rw [translationBasePolynomialOrbit_log]
    apply ofCoordinates_mem_gradedPolynomialSubmodule
    intro i
    cases i with
    | inl i => exact majorTranslationTopCoordinates_homogeneous w A i
    | inr α => exact isWeightedHomogeneous_zero ℝ _ _
  · rw [translationPurePolynomialOrbit_log]
    apply ofCoordinates_mem_gradedPolynomialSubmodule
    intro i
    cases i with
    | inl i => exact isWeightedHomogeneous_zero ℝ _ _
    | inr α =>
      change (polynomialSlotCoefficient α.val
        (majorTranslationJointPolynomial D (majorTranslationTopCoordinates w A))).IsWeightedHomogeneous
          (fun _ : U => 1) (d - Finsupp.weight w α.val)
      have htop := majorTranslationJointPolynomial_top_homogeneous w hD A
      have hle : majorTranslationJointPolynomial D (majorTranslationTopCoordinates w A) ∈
          weightedSupportLE (Sum.elim (fun _ : U => 1) w) d :=
        fun _ hβ => (htop (mem_support_iff.mp hβ)).le
      have he := polynomialSlotCoefficient_weightedHomogeneousComponent
        (fun _ : U => 1) w hle α.val
      rw [htop.weightedHomogeneousComponent_same] at he
      rw [← he]
      exact weightedHomogeneousComponent_isWeightedHomogeneous _ _

theorem majorTranslationPolynomialOrbit_symbol_top
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (D : MvPolynomial (U ⊕ B) ℝ)
    (hD : D.IsWeightedHomogeneous (Sum.elim (fun _ : U => 1) w) d)
    (A : B → MvPolynomial U ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i) :
    translationPolynomialSymbolHom w d hw hwd
      (majorTranslationPolynomialOrbit w d hw hwd D
        (fun _ hα => (hD (mem_support_iff.mp hα)).le) A hA) =
    translationPolynomialSymbolHom w d hw hwd
      (majorTranslationPolynomialOrbit w d hw hwd D
        (fun _ hα => (hD (mem_support_iff.mp hα)).le)
        (majorTranslationTopCoordinates w A) (majorTranslationTopCoordinates_degree w A)) := by
  simp only [majorTranslationPolynomialOrbit, translationCoordinatePolynomialOrbit, map_mul]
  rw [translationBasePolynomialOrbit_symbol_top w d hw hwd A hA]
  rw [translationPurePolynomialOrbit_symbol_eq_of_top w d hw hwd
    (majorTranslationJointPolynomial D A)
    (majorTranslationJointPolynomial D (majorTranslationTopCoordinates w A))
    (majorTranslationJointPolynomial_degree w
      (fun _ hα => (hD (mem_support_iff.mp hα)).le) A hA)
    (majorTranslationJointPolynomial_degree w
      (fun _ hα => (hD (mem_support_iff.mp hα)).le)
      (majorTranslationTopCoordinates w A) (majorTranslationTopCoordinates_degree w A))
    (majorTranslationJointPolynomial_slot_top w hD A hA)]

theorem majorTranslationPolynomialOrbit_symbol_representative
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (D : MvPolynomial (U ⊕ B) ℝ)
    (hD : D.IsWeightedHomogeneous (Sum.elim (fun _ : U => 1) w) d)
    (A : B → MvPolynomial U ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i) :
    (weightedFiltration w d hwd).realSymbolRepresentative
      (weightedBasis w d hw) (weightedBasisGrade w d)
      (weightedFiltration_layer_eq_span w d hw hwd) (fun _ : U => 1)
      (translationPolynomialSymbolHom w d hw hwd
        (majorTranslationPolynomialOrbit w d hw hwd D
          (fun _ hα => (hD (mem_support_iff.mp hα)).le) A hA)).coord =
    (majorTranslationPolynomialOrbit w d hw hwd D
      (fun _ hα => (hD (mem_support_iff.mp hα)).le)
      (majorTranslationTopCoordinates w A) (majorTranslationTopCoordinates_degree w A)).log := by
  rw [majorTranslationPolynomialOrbit_symbol_top w d hw hwd D hD A hA]
  rw [translationPolynomialSymbolHom_coord]
  exact (weightedFiltration w d hwd).realSymbolRepresentative_of_gradedPolynomial
    (weightedBasis w d hw) (weightedBasisGrade w d)
    (weightedFiltration_layer_eq_span w d hw hwd) (fun _ : U => 1) _
    (majorTranslationPolynomialOrbit_top_log_graded w d hw hwd D hD A)

theorem majorTranslationPolynomialOrbit_symbolLift_eq
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (D : MvPolynomial (U ⊕ B) ℝ)
    (hD : D.IsWeightedHomogeneous (Sum.elim (fun _ : U => 1) w) d)
    (A : B → MvPolynomial U ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i) :
    translationPolynomialSymbolLift w d hw hwd
      (translationPolynomialSymbolHom w d hw hwd
        (majorTranslationPolynomialOrbit w d hw hwd D
          (fun _ hα => (hD (mem_support_iff.mp hα)).le) A hA)) =
    majorTranslationPolynomialOrbit w d hw hwd D
      (fun _ hα => (hD (mem_support_iff.mp hα)).le)
      (majorTranslationTopCoordinates w A) (majorTranslationTopCoordinates_degree w A) := by
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  change (translationPolynomialSymbolLift w d hw hwd
    (translationPolynomialSymbolHom w d hw hwd
      (majorTranslationPolynomialOrbit w d hw hwd D
        (fun _ hα => (hD (mem_support_iff.mp hα)).le) A hA))).log =
    (majorTranslationPolynomialOrbit w d hw hwd D
      (fun _ hα => (hD (mem_support_iff.mp hα)).le)
      (majorTranslationTopCoordinates w A) (majorTranslationTopCoordinates_degree w A)).log
  rw [translationPolynomialSymbolLift_log,
    majorTranslationPolynomialOrbit_symbol_representative w d hw hwd D hD A hA]

theorem majorTranslationPolynomialOrbit_symbolLift_realEval
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (D : MvPolynomial (U ⊕ B) ℝ)
    (hD : D.IsWeightedHomogeneous (Sum.elim (fun _ : U => 1) w) d)
    (A : B → MvPolynomial U ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i)
    (u : U → ℝ) :
    bchRealTranslationHom w d hwd
      ((weightedFiltration w d hwd).realification.polynomialOrbitRealEval
        (fun _ : U => 1) u
        (translationPolynomialSymbolLift w d hw hwd
          (translationPolynomialSymbolHom w d hw hwd
            (majorTranslationPolynomialOrbit w d hw hwd D
              (fun _ hα => (hD (mem_support_iff.mp hα)).le) A hA)))) =
      algebraicMajorSymbol D (specializeMajorParameters (RingHom.id ℝ) D 0)
        (majorTranslationTopCoordinates w A) u := by
  rw [majorTranslationPolynomialOrbit_symbolLift_eq w d hw hwd D hD A hA]
  exact majorTranslationPolynomialOrbit_realEval w d hw hwd D _ _ _ u

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie
open MvPolynomial Module
open scoped TensorProduct

variable {U B : Type*} [Fintype B]

 theorem majorTranslationPolynomialOrbit_symbol_degree_top
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (D : MvPolynomial (U ⊕ B) ℝ)
    (hD : D ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
    (A : B → MvPolynomial U ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i) :
    translationPolynomialSymbolHom w d hw hwd
      (majorTranslationPolynomialOrbit w d hw hwd D hD A hA) =
    translationPolynomialSymbolHom w d hw hwd
      (majorTranslationPolynomialOrbit w d hw hwd
        (weightedHomogeneousComponent (Sum.elim (fun _ : U => 1) w) d D)
        (fun _ hα => ((weightedHomogeneousComponent_isWeightedHomogeneous _ _)
          (mem_support_iff.mp hα)).le)
        (majorTranslationTopCoordinates w A) (majorTranslationTopCoordinates_degree w A)) := by
  simp only [majorTranslationPolynomialOrbit, translationCoordinatePolynomialOrbit, map_mul]
  rw [translationBasePolynomialOrbit_symbol_top w d hw hwd A hA]
  rw [translationPurePolynomialOrbit_symbol_eq_of_top w d hw hwd
    (majorTranslationJointPolynomial D A)
    (majorTranslationJointPolynomial
      (weightedHomogeneousComponent (Sum.elim (fun _ : U => 1) w) d D)
      (majorTranslationTopCoordinates w A))
    (majorTranslationJointPolynomial_degree w hD A hA)
    (majorTranslationJointPolynomial_degree w
      (fun _ hα => ((weightedHomogeneousComponent_isWeightedHomogeneous _ _)
        (mem_support_iff.mp hα)).le)
      (majorTranslationTopCoordinates w A) (majorTranslationTopCoordinates_degree w A))
    (majorTranslationJointPolynomial_degree_slot_top w hD A hA)]

 theorem majorTranslationPolynomialOrbit_degree_symbol_representative
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (D : MvPolynomial (U ⊕ B) ℝ)
    (hD : D ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
    (A : B → MvPolynomial U ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i) :
    (weightedFiltration w d hwd).realSymbolRepresentative
      (weightedBasis w d hw) (weightedBasisGrade w d)
      (weightedFiltration_layer_eq_span w d hw hwd) (fun _ : U => 1)
      (translationPolynomialSymbolHom w d hw hwd
        (majorTranslationPolynomialOrbit w d hw hwd D hD A hA)).coord =
    (majorTranslationPolynomialOrbit w d hw hwd
      (weightedHomogeneousComponent (Sum.elim (fun _ : U => 1) w) d D)
      (fun _ hα => ((weightedHomogeneousComponent_isWeightedHomogeneous _ _)
        (mem_support_iff.mp hα)).le)
      (majorTranslationTopCoordinates w A) (majorTranslationTopCoordinates_degree w A)).log := by
  rw [majorTranslationPolynomialOrbit_symbol_degree_top w d hw hwd D hD A hA,
    translationPolynomialSymbolHom_coord]
  exact (weightedFiltration w d hwd).realSymbolRepresentative_of_gradedPolynomial
    (weightedBasis w d hw) (weightedBasisGrade w d)
    (weightedFiltration_layer_eq_span w d hw hwd) (fun _ : U => 1) _
    (majorTranslationPolynomialOrbit_top_log_graded w d hw hwd _
      (weightedHomogeneousComponent_isWeightedHomogeneous _ _) A)

 theorem majorTranslationPolynomialOrbit_degree_symbolLift_eq
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (D : MvPolynomial (U ⊕ B) ℝ)
    (hD : D ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
    (A : B → MvPolynomial U ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i) :
    translationPolynomialSymbolLift w d hw hwd
      (translationPolynomialSymbolHom w d hw hwd
        (majorTranslationPolynomialOrbit w d hw hwd D hD A hA)) =
    majorTranslationPolynomialOrbit w d hw hwd
      (weightedHomogeneousComponent (Sum.elim (fun _ : U => 1) w) d D)
      (fun _ hα => ((weightedHomogeneousComponent_isWeightedHomogeneous _ _)
        (mem_support_iff.mp hα)).le)
      (majorTranslationTopCoordinates w A) (majorTranslationTopCoordinates_degree w A) := by
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  change (translationPolynomialSymbolLift w d hw hwd
    (translationPolynomialSymbolHom w d hw hwd
      (majorTranslationPolynomialOrbit w d hw hwd D hD A hA))).log = _
  rw [translationPolynomialSymbolLift_log,
    majorTranslationPolynomialOrbit_degree_symbol_representative w d hw hwd D hD A hA]
  rfl

 theorem majorTranslationPolynomialOrbit_degree_symbolLift_realEval
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (D : MvPolynomial (U ⊕ B) ℝ)
    (hD : D ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
    (A : B → MvPolynomial U ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i)
    (u : U → ℝ) :
    bchRealTranslationHom w d hwd
      ((weightedFiltration w d hwd).realification.polynomialOrbitRealEval
        (fun _ : U => 1) u
        (translationPolynomialSymbolLift w d hw hwd
          (translationPolynomialSymbolHom w d hw hwd
            (majorTranslationPolynomialOrbit w d hw hwd D hD A hA)))) =
      algebraicMajorSymbol
        (weightedHomogeneousComponent (Sum.elim (fun _ : U => 1) w) d D)
        (specializeMajorParameters (RingHom.id ℝ)
          (weightedHomogeneousComponent (Sum.elim (fun _ : U => 1) w) d D) 0)
        (majorTranslationTopCoordinates w A) u := by
  rw [majorTranslationPolynomialOrbit_degree_symbolLift_eq w d hw hwd D hD A hA]
  exact majorTranslationPolynomialOrbit_realEval w d hw hwd _ _ _ _ u

end Erdos3.PolynomialTranslationLie

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.WeightedTranslationResidueNilmanifold
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialTranslationLie

variable {σ : Type*} [Fintype σ] (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
    (hwd : ∀ i, w i ≤ d) [Fintype (WeightedBasisIndex w d)]

noncomputable def weightedTranslationResidueNilmanifold (M : ℕ) (hM : 0 < M) :
    RationalFilteredNilmanifold (weightedSubalgebra w d) d (Fintype.card (WeightedBasisIndex w d)) where
  filtration := weightedFiltration w d hwd
  basis := weightedOrderedBasis w d hw
  layerBasis i := weightedLayerFinBasis w d hw hwd (i.val+1)
  lattice := weightedTranslationResidueLattice w d hw hwd M
  grid := d.factorial * M
  grid_pos := Nat.mul_pos (Nat.factorial_pos d) hM
  inner_grid := weightedTranslationResidueLattice_inner_grid w d hw hwd M
  outer_grid := weightedTranslationResidueLattice_outer_grid w d hw hwd M

theorem weightedTranslationResidueNilmanifold_complexity_add_log
    (M : ℕ) (hM : 0 < M) {p : ℝ}
    (hG : (weightedTranslationNilmanifold w d hw hwd).GeometryComplexityLE p) :
    (weightedTranslationResidueNilmanifold w d hw hwd M hM).GeometryComplexityLE
      (p + Real.log (M : ℝ)) := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hlog : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (Nat.succ_le_of_lt hM))
  have hp : p ≤ p + Real.log (M : ℝ) := le_add_of_nonneg_right hlog
  obtain ⟨hdim, hgrid, hstructure, hlayer⟩ := hG
  refine ⟨hdim.trans hp, ?_, fun i j k => (hstructure i j k).trans hp,
    fun i j k => (hlayer i j k).trans hp⟩
  change ((d.factorial * M : ℕ) : ℝ) ≤ Real.exp (p + Real.log (M : ℝ))
  rw [Nat.cast_mul, Real.exp_add, Real.exp_log hMr]
  exact mul_le_mul_of_nonneg_right hgrid hMr.le

theorem weightedTranslationResidueNilmanifold_complexity_budget (M : ℕ) (hM : 0 < M) :
    (weightedTranslationResidueNilmanifold w d hw hwd M hM).GeometryComplexityLE
      (((Fintype.card σ + (Fintype.card σ + 1)^d + d.factorial + 2*d + 1 : ℕ) : ℝ) +
        Real.log (M : ℝ)) :=
  weightedTranslationResidueNilmanifold_complexity_add_log w d hw hwd M hM
    (weightedTranslationNilmanifold_complexity_budget w d hw hwd)

end Erdos3.PolynomialTranslationLie

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.ComparisonLayerBracket
noncomputable section
namespace OAI

section

namespace Erdos3.MultidegreeLieFiltration

open scoped BigOperators

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)

theorem comparisonGraphLayer_lie_mem {i j : ℕ} {x y : L × F.SquarefreeAlgebra π}
    (hx : x ∈ F.comparisonGraphLayer π i) (hy : y ∈ F.comparisonGraphLayer π j) :
    ⁅x, y⁆ ∈ F.comparisonGraphLayer π (i + j) := by
  refine F.comparisonGraphLayer_induction π i
    (P := fun z => ⁅z, y⁆ ∈ F.comparisonGraphLayer π (i + j)) hx ?_ ?_ ?_
  · intro a ha hia u
    refine F.comparisonGraphLayer_induction π j
      (P := fun z => ⁅F.comparisonGraph π a ha u, z⁆ ∈ F.comparisonGraphLayer π (i + j)) hy ?_ ?_ ?_
    · intro b hb hjb v
      have hab : a + b ≠ 0 := by
        intro h
        apply ha
        funext k
        change a k = 0
        have hk : a k + b k = 0 := congrFun h k
        omega
      rw [F.comparisonGraph_lie π a b ha hb hab u v]
      apply F.comparisonGraph_mem_graphLayer π (i + j) (a + b) hab
      simpa only [Pi.add_apply, Finset.sum_add_distrib] using Nat.add_le_add hia hjb
    · rw [lie_zero]
      exact Submodule.zero_mem _
    · intro v w hv hw
      rw [lie_add]
      exact Submodule.add_mem _ hv hw
  · rw [zero_lie]
    exact Submodule.zero_mem _
  · intro u v hu hv
    rw [add_lie]
    exact Submodule.add_mem _ hu hv

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)

theorem comparison_deep_lie_mem {i j : ℕ} {x y : L × F.SquarefreeAlgebra π}
    (hx : x ∈ F.comparisonProductLayer π (i + 1)) (hy : y ∈ F.comparisonLayer π j) :
    ⁅x, y⁆ ∈ F.comparisonLayer π (i + j) := by
  apply (le_sup_left : F.comparisonProductLayer π (i + j + 1) ≤ F.comparisonLayer π (i + j))
  simpa only [Nat.add_right_comm i 1 j] using
    F.comparisonProductLayer_lie_mem π hx (F.comparisonLayer_le_product π j hy)

theorem comparison_lie_deep_mem {i j : ℕ} {x y : L × F.SquarefreeAlgebra π}
    (hx : x ∈ F.comparisonLayer π i) (hy : y ∈ F.comparisonProductLayer π (j + 1)) :
    ⁅x, y⁆ ∈ F.comparisonLayer π (i + j) := by
  apply (le_sup_left : F.comparisonProductLayer π (i + j + 1) ≤ F.comparisonLayer π (i + j))
  simpa only [Nat.add_assoc] using
    F.comparisonProductLayer_lie_mem π (F.comparisonLayer_le_product π i hx) hy

theorem comparisonLayer_lie_mem {i j : ℕ} {x y : L × F.SquarefreeAlgebra π}
    (hx : x ∈ F.comparisonLayer π i) (hy : y ∈ F.comparisonLayer π j) :
    ⁅x, y⁆ ∈ F.comparisonLayer π (i + j) := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
  rw [add_lie]
  apply Submodule.add_mem _ (F.comparison_deep_lie_mem π hu hy)
  obtain ⟨z, hz, w, hw, rfl⟩ := Submodule.mem_sup.mp hy
  rw [lie_add]
  apply Submodule.add_mem _
    (F.comparison_lie_deep_mem π
      ((le_sup_right : F.comparisonGraphLayer π i ≤ F.comparisonLayer π i) hv) hz)
  exact (le_sup_right : F.comparisonGraphLayer π (i + j) ≤ F.comparisonLayer π (i + j))
    (F.comparisonGraphLayer_lie_mem π hv hw)

end Erdos3.MultidegreeLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.WeightedTranslationResiduePhase
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial
variable {σ : Type*} [Fintype σ]

theorem bchRealTranslationHom_rational_residue
    (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (M : ℕ) (r : (weightedFiltration w d hwd).Group)
    (hr : bchTranslationHom w d hw hwd r ∈
      (integerTranslationResidueSubgroup M).map PolynomialTranslationGroup.fromInteger) :
    bchRealTranslationHom w d hwd (NilpotentLieBCHGroup.realificationHom r) ∈
      integerPolynomialTranslationResidueCover M := by
  obtain ⟨z, hz, he⟩ := hr
  refine ⟨z, hz, ?_⟩
  rw [bchRealTranslationHom_rational w d hw hwd, ← he]
  apply PolynomialTranslationGroupOver.ext
  · funext i
    change (z.base i : ℝ) = ((z.base i : ℚ) : ℝ)
    simp
  · change MvPolynomial.map (Int.castRingHom ℝ) z.polynomial =
      MvPolynomial.map (algebraMap ℚ ℝ) (MvPolynomial.map (Int.castRingHom ℚ) z.polynomial)
    rw [MvPolynomial.map_map]
    congr 1

theorem realResidueLattice_translation_residue_map
    (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (M : ℕ) {g : (weightedFiltration w d hwd).realification.Group}
    (hg : g ∈ (weightedTranslationResidueLattice w d hw hwd M).map
      NilpotentLieBCHGroup.realificationHom) :
    bchRealTranslationHom w d hwd g ∈ integerPolynomialTranslationResidueCover M := by
  obtain ⟨r, hr, rfl⟩ := hg
  exact bchRealTranslationHom_rational_residue w d hw hwd M r hr

noncomputable def weightedTranslationResidueQuotientMap
    (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d) (M : ℕ) :
    ((weightedFiltration w d hwd).realification.Group ⧸
      (weightedTranslationResidueLattice w d hw hwd M).map NilpotentLieBCHGroup.realificationHom) →
      (PolynomialTranslationGroupOver ℝ σ ⧸ integerPolynomialTranslationResidueCover M) :=
  Quotient.map (bchRealTranslationHom w d hwd) (by
    intro a b hab
    apply QuotientGroup.leftRel_apply.mpr
    have h := realResidueLattice_translation_residue_map w d hw hwd M
      (QuotientGroup.leftRel_apply.mp hab)
    simpa only [map_mul, map_inv] using h)

@[simp] theorem weightedTranslationResidueQuotientMap_mk
    (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d) (M : ℕ)
    (g : (weightedFiltration w d hwd).realification.Group) :
    weightedTranslationResidueQuotientMap w d hw hwd M (QuotientGroup.mk g) =
      QuotientGroup.mk (bchRealTranslationHom w d hwd g) := rfl

section Nilmanifold

variable (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    [Fintype (WeightedBasisIndex w d)] (M : ℕ) (hM : 0 < M)

theorem realResidueLattice_translation_residue
    {g : (weightedFiltration w d hwd).realification.Group}
    (hg : g ∈ (weightedTranslationResidueNilmanifold w d hw hwd M hM).realLattice) :
    bchRealTranslationHom w d hwd g ∈ integerPolynomialTranslationResidueCover M :=
  realResidueLattice_translation_residue_map w d hw hwd M hg

noncomputable def weightedTranslationResiduePhaseQuotientMap :
    (weightedTranslationResidueNilmanifold w d hw hwd M hM).Space →
      (PolynomialTranslationGroupOver ℝ σ ⧸ integerPolynomialTranslationResidueCover M) :=
  weightedTranslationResidueQuotientMap w d hw hwd M

@[simp] theorem weightedTranslationResiduePhaseQuotientMap_mk
    (g : (weightedFiltration w d hwd).realification.Group) :
    weightedTranslationResiduePhaseQuotientMap w d hw hwd M hM (QuotientGroup.mk g) =
      QuotientGroup.mk (bchRealTranslationHom w d hwd g) := rfl

end Nilmanifold

end Erdos3.PolynomialTranslationLie

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.LinearCoefficientSplitting
noncomputable section
namespace OAI

section

namespace Erdos3

open Module CircleFourier
open scoped TensorProduct

theorem exists_biased_linear_coefficient_splitting
    {σ ι V : Type*} [Fintype σ] [DecidableEq σ] [AddCommGroup V] [Module ℚ V]
    (b : Basis ι ℚ V) (η : V →ₗ[ℚ] ℚ) (hη : η ≠ 0)
    {H : ℕ} (hH : 1 ≤ H) (hheight : ∀ i, RationalHeightLE (η (b i)) H)
    (T : σ → ℕ) (hT : ∀ i, 0 < T i) (a : σ → ℝ ⊗[ℚ] V)
    {δ : ℝ} (hδ : 0 < δ)
    (hbias : δ ≤ ‖linearPhaseMean T (fun i => (realifyFunctional η (a i) : CircleFourier.Circle))‖) :
    ∃ (m : ℕ) (e p r : σ → ℝ ⊗[ℚ] V),
      0 < m ∧ m ≤ H ∧
      (∀ i, e i + p i + r i = a i) ∧
      (∀ i, realifyFunctional η (p i) = 0) ∧
      (∀ i j, |(b.baseChange ℝ).repr (e i) j| ≤ (H : ℝ) / (2 * T i * δ)) ∧
      (fun z : σ × ι => (b.baseChange ℝ).repr (r z.1) z.2) ∈ realDenominatorGrid m := by
  classical
  obtain ⟨v, m, hm, hmH, hv, hvheight, z, hz⟩ := exists_bounded_frequency_direction b η hη hH hheight
  let vR : ℝ ⊗[ℚ] V := (1 : ℝ) ⊗ₜ[ℚ] v
  let c : σ → ℝ := fun i => realifyFunctional η (a i)
  let n : σ → ℤ := fun i => round (c i)
  let e := fun i => (c i - (n i : ℝ)) • vR
  let p := fun i => a i - c i • vR
  let r := fun i => (n i : ℝ) • vR
  have hvR : realifyFunctional η vR = 1 := by simp only [vR, realifyFunctional_tmul, hv, Rat.cast_one, one_mul]
  have hcoord (j : ι) : (b.baseChange ℝ).repr vR j = (b.repr v j : ℝ) := by
    simp only [vR, Basis.baseChange_repr_tmul, Rat.smul_def, mul_one]
  have hnear : ∀ i, |c i - (n i : ℝ)| ≤ 1 / (2 * T i * δ) :=
    linear_phase_near_integers T hT c hδ hbias
  refine ⟨m, e, p, r, hm, hmH, ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp [e, p, r]
    rw [sub_smul]
    abel
  · intro i
    simp only [p, map_sub, map_smul, hvR, smul_eq_mul, mul_one, c, sub_self]
  · intro i j
    change |(b.baseChange ℝ).repr ((c i - (n i : ℝ)) • vR) j| ≤ _
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, abs_mul, hcoord]
    calc
      _ ≤ |c i - (n i : ℝ)| * H :=
        mul_le_mul_of_nonneg_left (hvheight j).abs_real_le (abs_nonneg _)
      _ ≤ (1 / (2 * T i * δ)) * H := mul_le_mul_of_nonneg_right (hnear i) (Nat.cast_nonneg H)
      _ = _ := by ring
  · refine ⟨fun ij => n ij.1 * z ij.2, ?_⟩
    funext ij
    change ((n ij.1 * z ij.2 : ℤ) : ℝ) = (m : ℝ) * (b.baseChange ℝ).repr ((n ij.1 : ℝ) • vR) ij.2
    rw [Int.cast_mul, map_smul, Finsupp.smul_apply, smul_eq_mul, hcoord]
    have hz' : (m : ℝ) * (b.repr v ij.2 : ℝ) = (z ij.2 : ℝ) := by exact_mod_cast hz ij.2
    calc
      (n ij.1 : ℝ) * (z ij.2 : ℝ) = (n ij.1 : ℝ) * ((m : ℝ) * (b.repr v ij.2 : ℝ)) := by rw [hz']
      _ = _ := by ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.BoundedSubmoduleIntersection
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

variable {ι L : Type*} [Fintype ι] [AddCommGroup L] [Module ℚ L]
  (b : Basis ι ℚ L)

noncomputable def coordinateArraySpan (m : ℕ) (c : Fin m × ι → ℚ) : Submodule ℚ L :=
  Submodule.span ℚ (Set.range fun a : Fin m => b.equivFun.symm (fun i => c (a, i)))

noncomputable def heightBoundedSubspaces (m H : ℕ) : Set (Submodule ℚ L) :=
  coordinateArraySpan b m '' {c : Fin m × ι → ℚ | ∀ z, RationalHeightLE (c z) H}

theorem mem_heightBoundedSubspaces (m H : ℕ) (U : Submodule ℚ L) :
    U ∈ heightBoundedSubspaces b m H ↔
      ∃ v : Fin m → L, Submodule.span ℚ (Set.range v) = U ∧
        ∀ a i, RationalHeightLE (b.repr (v a) i) H := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun a => b.equivFun.symm (fun i => c (a, i)), rfl, ?_⟩
    intro a i
    simpa only [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply] using hc (a, i)
  · rintro ⟨v, hv, hh⟩
    refine ⟨fun z => b.repr (v z.1) z.2, (fun z => hh z.1 z.2), ?_⟩
    have he : (fun a : Fin m => b.equivFun.symm (fun i => b.repr (v a) i)) = v := by
      funext a
      apply b.equivFun.injective
      simp only [LinearEquiv.apply_symm_apply, Basis.equivFun_apply]
    change Submodule.span ℚ (Set.range (fun a : Fin m => b.equivFun.symm (fun i => b.repr (v a) i))) = U
    rw [he, hv]

theorem finite_card_heightBoundedSubspaces (m H : ℕ) :
    (heightBoundedSubspaces b m H).Finite ∧
      (heightBoundedSubspaces b m H).ncard ≤ ((2 * H + 1) * (H + 1)) ^ (m * Fintype.card ι) := by
  let S : Set (Fin m × ι → ℚ) := {c | ∀ z, RationalHeightLE (c z) H}
  obtain ⟨hfin, hcard⟩ := finite_card_bounded_height_arrays S H (fun _ hc => hc)
  refine ⟨hfin.image (coordinateArraySpan b m), ?_⟩
  have hh := (Set.ncard_image_le (f := coordinateArraySpan b m) hfin).trans hcard
  rw [Fintype.card_prod, Fintype.card_fin] at hh
  exact hh

section Lie

variable {A : Type*} [LieRing A] [LieAlgebra ℚ A] (e : Basis ι ℚ A)

noncomputable def heightBoundedLieSubalgebras (m H : ℕ) : Set (LieSubalgebra ℚ A) :=
  {K | K.toSubmodule ∈ heightBoundedSubspaces e m H}

theorem finite_card_heightBoundedLieSubalgebras (m H : ℕ) :
    (heightBoundedLieSubalgebras e m H).Finite ∧
      (heightBoundedLieSubalgebras e m H).ncard ≤
        ((2 * H + 1) * (H + 1)) ^ (m * Fintype.card ι) := by
  classical
  obtain ⟨hfin, hcard⟩ := finite_card_heightBoundedSubspaces e m H
  let f : heightBoundedLieSubalgebras e m H → heightBoundedSubspaces e m H :=
    fun K => ⟨K.val.toSubmodule, K.property⟩
  have hf : Function.Injective f := by
    intro K J h
    exact Subtype.ext (LieSubalgebra.toSubmodule_injective (congrArg Subtype.val h))
  let : Fintype (heightBoundedSubspaces e m H) := hfin.fintype
  let : Finite (heightBoundedLieSubalgebras e m H) := Finite.of_injective f hf
  have hc := Nat.card_le_card_of_injective f hf
  refine ⟨Set.toFinite _, ?_⟩
  exact (show (heightBoundedLieSubalgebras e m H).ncard ≤ (heightBoundedSubspaces e m H).ncard by
    simpa only [Nat.card_coe_set_eq] using hc).trans hcard

end Lie
end Erdos3

end

section

namespace Erdos3

open Module

variable {ι η L : Type*} [Fintype ι] [AddCommGroup L] [Module ℚ L]
  (e : Basis ι ℚ L) (K : Submodule ℚ L)

theorem exists_bounded_submodule_ambient_spanning (v : η → L)
    (hspan : Submodule.span ℚ (Set.range v) = K) {H : ℕ} (hH : 1 ≤ H)
    (hv : ∀ a i, RationalHeightLE (e.repr (v a) i) H) :
    ∃ w : Fin (Fintype.card ι) → L,
      Submodule.span ℚ (Set.range w) = K ∧
        ∀ a i, RationalHeightLE (e.repr (w a) i) H := by
  classical
  let : FiniteDimensional ℚ L := e.finiteDimensional_of_finite
  obtain ⟨b, hb⟩ := exists_bounded_submodule_basis_from_spanning e K v hspan hv
  have hr : finrank ℚ K ≤ Fintype.card ι := by
    simpa only [finrank_eq_card_basis e] using K.finrank_le
  let w : Fin (Fintype.card ι) → L := fun a =>
    if ha : a.val < finrank ℚ K then (b ⟨a.val, ha⟩ : L) else 0
  have hw (i : Fin (finrank ℚ K)) :
      w ⟨i.val, lt_of_lt_of_le i.isLt hr⟩ = (b i : L) := by
    simp only [w, dite_eq_left i.isLt]
  refine ⟨w, ?_, ?_⟩
  · apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro x ⟨a, rfl⟩
      dsimp only [w]
      split_ifs with ha
      · exact (b ⟨a.val, ha⟩).property
      · exact K.zero_mem
    · have htop : (⊤ : Submodule ℚ K) ≤
          (Submodule.span ℚ (Set.range w)).comap K.subtype := by
        rw [← b.span_eq]
        apply Submodule.span_le.mpr
        rintro y ⟨i, rfl⟩
        change (b i : L) ∈ Submodule.span ℚ (Set.range w)
        rw [← hw i]
        exact Submodule.subset_span ⟨_, rfl⟩
      intro x hx
      exact htop (show (⟨x, hx⟩ : K) ∈ (⊤ : Submodule ℚ K) by trivial)
  · intro a i
    dsimp only [w]
    split_ifs with ha
    · exact hb ⟨a.val, ha⟩ i
    · simpa only [map_zero, Finsupp.zero_apply] using rationalHeightLE_zero hH

theorem bounded_submodule_spanning_mem_candidates (v : η → L)
    (hspan : Submodule.span ℚ (Set.range v) = K) {H : ℕ} (hH : 1 ≤ H)
    (hv : ∀ a i, RationalHeightLE (e.repr (v a) i) H) :
    K ∈ heightBoundedSubspaces e (Fintype.card ι) H := by
  obtain ⟨w, hw, hh⟩ := exists_bounded_submodule_ambient_spanning e K v hspan hH hv
  exact (mem_heightBoundedSubspaces e (Fintype.card ι) H K).mpr ⟨w, hw, hh⟩

end Erdos3

end

section

namespace Erdos3

open Module
open scoped BigOperators

theorem exists_submodule_intersection_basis_logHeight
    {ι κ J V : Type*} [Fintype ι] [Fintype κ] [Fintype J]
    [AddCommGroup V] [Module ℚ V]
    (b : Basis ι ℚ V) (U : J → Submodule ℚ V) (v : J → κ → V)
    (hv : ∀ j, Submodule.span ℚ (Set.range (v j)) = U j)
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hκ : (Fintype.card κ : ℝ) ≤ p) (hJ : (Fintype.card J : ℝ) ≤ p)
    (hheight : ∀ j a i, rationalLogHeight (b.repr (v j a) i) ≤ p) :
    ∃ n : ℕ, n ≤ Fintype.card ι ∧ ∃ bw : Basis (Fin n) ℚ ↥(⨅ j, U j : Submodule ℚ V),
      ∀ a i, rationalLogHeight (b.repr (bw a : V) i) ≤ ((p + 2) ^ 2 + 2) ^ 63 := by
  classical
  let A : J → Matrix ι κ ℚ := fun j i k => b.equivFun (v j k) i
  let W := ⨅ j, U j
  let Wc : Submodule ℚ (ι → ℚ) := ⨅ j, LinearMap.range (A j).mulVecLin
  have hA (j : J) : LinearMap.range (A j).mulVecLin = (U j).map b.equivFun.toLinearMap := by
    rw [← hv j, Submodule.map_span, ← Set.range_comp]
    exact Matrix.range_mulVecLin _
  have hmem (x : V) : b.equivFun x ∈ Wc ↔ x ∈ W := by
    simp only [Wc, W, Submodule.mem_iInf]
    constructor
    · intro hx j
      obtain ⟨y, hy, he⟩ := hA j ▸ hx j
      exact b.equivFun.injective he ▸ hy
    · intro hx j
      rw [hA j]
      exact ⟨x, hx j, rfl⟩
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
  refine ⟨finrank ℚ Wc, ?_, bc.map e.symm, ?_⟩
  · simpa using Submodule.finrank_le Wc
  · intro a i
    change rationalLogHeight (b.repr (b.equivFun.symm (bc a : ι → ℚ)) i) ≤ _
    rw [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    exact (rationalLogHeight_le_iff _ _).mpr (hbc a i)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.MultiaffineTripleLayerBasis
noncomputable section
namespace OAI

section

namespace Erdos3.MultidegreeLieFiltration

open Module

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

noncomputable def additiveTripleLayerEquiv (i : σ) (c : σ → ℕ) (n : ℕ) :
    (F.weightedLayer c n × F.coordinateActiveLayer i n × F.coordinateActiveLayer i n)
      ≃ₗ[ℚ] F.additiveTripleLayer i c n where
  toFun x := ⟨tripleAssemble (x.1 : L) (x.2.1 : L) (x.2.2 : L), by
    rw [F.mem_additiveTripleLayer, tripleNeutral_assemble, tripleLeft_assemble,
      tripleRight_assemble]
    exact ⟨x.1.property, x.2.1.property, x.2.2.property⟩⟩
  invFun x := (⟨tripleNeutral x.val, x.property.1⟩,
    ⟨tripleLeft x.val, x.property.2.1⟩, ⟨tripleRight x.val, x.property.2.2⟩)
  left_inv x := by
    apply Prod.ext
    · exact Subtype.ext (tripleNeutral_assemble _ _ _)
    · exact Prod.ext (Subtype.ext (tripleLeft_assemble _ _ _))
        (Subtype.ext (tripleRight_assemble _ _ _))
  right_inv x := Subtype.ext (tripleAssemble_decompose x.val)
  map_add' x y := by
    apply Subtype.ext
    ext <;> simp only [tripleAssemble, Prod.fst_add, Prod.snd_add,
      Submodule.coe_add, LieSubmodule.coe_add] <;> abel
  map_smul' r x := by
    apply Subtype.ext
    ext <;> simp [tripleAssemble, smul_add]

theorem exists_additiveTriple_layer_basis {ι α β : Type*}
    [Fintype ι] [Fintype α] [Fintype β]
    (e : Basis ι ℚ L) (i : σ) (c : σ → ℕ) (n : ℕ)
    (a : Basis α ℚ (F.weightedLayer c n))
    (b : Basis β ℚ (F.coordinateActiveLayer i n))
    {H : ℕ} (hH : 1 ≤ H)
    (ha : ∀ j k, RationalHeightLE (e.repr (a j : L) k) H)
    (hb : ∀ j k, RationalHeightLE (e.repr (b j : L) k) H) :
    ∃ q : Basis (Fin (finrank ℚ (F.additiveTripleLayer i c n))) ℚ
        (F.additiveTripleLayer i c n),
      ∀ j k, RationalHeightLE (e.repr (q j).val.1 k) H ∧
        RationalHeightLE (e.repr (q j).val.2.1 k) H ∧
        RationalHeightLE (e.repr (q j).val.2.2 k) H := by
  classical
  let q := (a.prod (b.prod b)).map (F.additiveTripleLayerEquiv i c n)
  have hzero (k : ι) : RationalHeightLE (e.repr 0 k) H := by
    simpa only [map_zero, Finsupp.zero_apply] using rationalHeightLE_zero hH
  have hq (j : α ⊕ (β ⊕ β)) (k : ι) :
      RationalHeightLE (e.repr (q j).val.1 k) H ∧
        RationalHeightLE (e.repr (q j).val.2.1 k) H ∧
        RationalHeightLE (e.repr (q j).val.2.2 k) H := by
    rcases j with j | j | j
    · simpa [q, Basis.prod_apply, additiveTripleLayerEquiv, tripleAssemble] using
        (show RationalHeightLE (e.repr (a j : L) k) H ∧
          RationalHeightLE (e.repr (a j : L) k) H ∧
          RationalHeightLE (e.repr (a j : L) k) H from ⟨ha j k, ha j k, ha j k⟩)
    · simpa [q, Basis.prod_apply, additiveTripleLayerEquiv, tripleAssemble] using
        (show RationalHeightLE (e.repr (b j : L) k) H ∧
          RationalHeightLE (e.repr (b j : L) k) H ∧
          RationalHeightLE (e.repr 0 k) H from ⟨hb j k, hb j k, hzero k⟩)
    · simpa [q, Basis.prod_apply, additiveTripleLayerEquiv, tripleAssemble] using
        (show RationalHeightLE (e.repr (b j : L) k) H ∧
          RationalHeightLE (e.repr 0 k) H ∧
          RationalHeightLE (e.repr (b j : L) k) H from ⟨hb j k, hzero k, hb j k⟩)
  let r := q.reindex (Fintype.equivFinOfCardEq (finrank_eq_card_basis q).symm)
  refine ⟨r, fun j k => ?_⟩
  simpa only [r, Basis.reindex_apply] using hq _ k

noncomputable def additiveTripleFiltrationLayerEquiv (i : σ) (hi : bound i ≤ 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1) (n : ℕ) (hn : 1 ≤ n) :
    (F.additiveTripleFiltration i hi c hc).layer n ≃ₗ[ℚ] F.additiveTripleLayer i c n where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, F.additiveTripleLayer_antitone i c hn x.property⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Erdos3.MultidegreeLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.BoundedSpanningPadding
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

variable {ι η L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  (e : Basis ι ℚ L) (K : LieSubalgebra ℚ L)

theorem exists_bounded_ambient_spanning (v : η → K)
    (hspan : Submodule.span ℚ (Set.range v) = ⊤) {H : ℕ} (hH : 1 ≤ H)
    (hv : ∀ a i, RationalHeightLE (e.repr (v a : L) i) H) :
    ∃ w : Fin (Fintype.card ι) → L,
      Submodule.span ℚ (Set.range w) = K.toSubmodule ∧
        ∀ a i, RationalHeightLE (e.repr (w a) i) H := by
  classical
  obtain ⟨b, hb⟩ := exists_bounded_lie_subalgebra_basis e K v hspan hv
  have hr := lie_subalgebra_finrank_le e K
  let w : Fin (Fintype.card ι) → L := fun a =>
    if ha : a.val < Module.finrank ℚ K then (b ⟨a.val, ha⟩ : L) else 0
  have hw (i : Fin (Module.finrank ℚ K)) :
      w ⟨i.val, lt_of_lt_of_le i.isLt hr⟩ = (b i : L) := by
    simp only [w, dite_eq_left i.isLt]
  refine ⟨w, ?_, ?_⟩
  · apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro x ⟨a, rfl⟩
      dsimp only [w]
      split_ifs with ha
      · exact (b ⟨a.val, ha⟩).property
      · exact K.zero_mem
    · have htop : (⊤ : Submodule ℚ K) ≤
          (Submodule.span ℚ (Set.range w)).comap K.incl.toLinearMap := by
        rw [← b.span_eq]
        apply Submodule.span_le.mpr
        rintro y ⟨i, rfl⟩
        change (b i : L) ∈ Submodule.span ℚ (Set.range w)
        rw [← hw i]
        exact Submodule.subset_span ⟨_, rfl⟩
      intro x hx
      exact htop (show (⟨x, hx⟩ : K) ∈ (⊤ : Submodule ℚ K) by trivial)
  · intro a i
    dsimp only [w]
    split_ifs with ha
    · exact hb ⟨a.val, ha⟩ i
    · simpa only [map_zero, Finsupp.zero_apply] using rationalHeightLE_zero hH

theorem bounded_spanning_mem_heightBoundedLieSubalgebras (v : η → K)
    (hspan : Submodule.span ℚ (Set.range v) = ⊤) {H : ℕ} (hH : 1 ≤ H)
    (hv : ∀ a i, RationalHeightLE (e.repr (v a : L) i) H) :
    K ∈ heightBoundedLieSubalgebras e (Fintype.card ι) H := by
  obtain ⟨w, hw, hh⟩ := exists_bounded_ambient_spanning e K v hspan hH hv
  exact (mem_heightBoundedSubspaces e (Fintype.card ι) H K.toSubmodule).mpr ⟨w, hw, hh⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.NativeIntervalCoordinate
noncomputable section
namespace OAI

section

namespace Erdos3.RationalTorus

open scoped TensorProduct NNReal

noncomputable def intervalOrbit (N : ℕ) :
    (nilmanifold 1).filtration.realification.PolynomialOrbit (fun _ : Unit => 1) :=
  affineOrbit 1 (fun _ => 0) (fun _ : Unit => fun _ => 1 / (N : ℝ))

theorem intervalOrbit_phase (N : ℕ) [NeZero N] (x : ZMod N) :
    phaseProjection 1 ((nilmanifold 1).cyclicOrbitPoint (intervalOrbit N) N (fun _ : Unit => x)) 0 =
      ZMod.toAddCircle x := by
  unfold RationalFilteredNilmanifold.cyclicOrbitPoint intervalOrbit
  rw [phaseProjection_mk, affineOrbit_phases]
  simp [ZMod.toAddCircle_apply, div_eq_mul_inv]

theorem intervalCoordinate_lipschitz :
    letI := (nilmanifold 1).metricSpace
    LipschitzWith 1 (fun z => phaseProjection 1 z 0) := by
  let := (nilmanifold 1).metricSpace
  apply LipschitzWith.of_dist_le_mul
  intro x y
  exact (dist_le_pi_dist (phaseProjection 1 x) (phaseProjection 1 y) 0).trans
    ((phaseProjection_lipschitz 1).dist_le_mul x y)

end Erdos3.RationalTorus

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.NativeResidueNiltests
noncomputable section
namespace OAI

section

namespace Erdos3.RationalTorus

open CircleFourier
open scoped TensorProduct NNReal

theorem residueObservable_lipschitz {q : ℕ} [NeZero q] (j : ZMod q) :
    LipschitzWith (q : ℝ≥0) (fun v : Fin 1 → CircleFourier.Circle => residueCutoff j (v 0)) := by
  apply LipschitzWith.of_dist_le_mul
  intro v w
  exact ((residueCutoff_lipschitz j).dist_le_mul _ _).trans
    (mul_le_mul_of_nonneg_left (dist_le_pi_dist v w 0) (Nat.cast_nonneg q))

variable [TopologicalSpace (ℝ ⊗[ℚ] Algebra 1)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] Algebra 1)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] Algebra 1)] [T2Space (ℝ ⊗[ℚ] Algebra 1)]

noncomputable def residueNiltest {q : ℕ} [NeZero q] (j : ZMod q) :
    (nilmanifold 1).Niltest (fun _ : Unit => 1) :=
  realAffineNiltest (Equiv.refl (Fin 1)) (fun v => residueCutoff j (v 0))
    (fun _ => 0) (fun _ => 1 / (q : ℝ)) (q : ℝ≥0)
    (fun v => residueCutoff_unit_interval j (v 0)) (residueObservable_lipschitz j)

theorem residueNiltest_unit_interval {q : ℕ} [NeZero q] (j : ZMod q) :
    (residueNiltest j).UnitIntervalValued := by
  unfold residueNiltest
  apply realAffineNiltest_unitInterval

theorem residueNiltest_complexity {q : ℕ} [NeZero q] (j : ZMod q) {p : ℝ}
    (hp : 0 ≤ p) (hq : (q : ℝ) ≤ Real.exp p) :
    (residueNiltest j).ComplexityLE (p + 2) := by
  unfold residueNiltest
  apply realAffineNiltest_complexity _ _ _ _ _ _ _ (by linarith) (by norm_num; linarith)
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  have h1 := Real.one_le_exp hp
  have h2 : (4 : ℝ) ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.exp_add]
  change 3 + (q : ℝ) ≤ Real.exp p * Real.exp 2
  nlinarith [mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg p)]

theorem residueNiltest_evalCyclic {q : ℕ} [NeZero q] (j : ZMod q)
    (N : ℕ) [NeZero N] (x : ZMod N) :
    (residueNiltest j).evalCyclic N (fun _ : Unit => x) =
      if (x.val : ZMod q) = j then 1 else 0 := by
  classical
  unfold residueNiltest
  rw [realAffineNiltest_evalCyclic]
  simp only [zero_add, mul_one_div]
  rw [← ZMod.toAddCircle_natCast, residueCutoff_at_grid]
  split_ifs <;> rfl

theorem sum_residueNiltest_evalCyclic {q : ℕ} [NeZero q]
    (N : ℕ) [NeZero N] (x : ZMod N) :
    ∑ j : ZMod q, ((residueNiltest j).evalCyclic N (fun _ : Unit => x)).re = 1 := by
  classical
  simp [residueNiltest_evalCyclic, apply_ite]

theorem residueNiltest_positive_iff {q : ℕ} [NeZero q] (j : ZMod q)
    (N : ℕ) [NeZero N] (x : ZMod N) :
    0 < ((residueNiltest j).evalCyclic N (fun _ : Unit => x)).re ↔ (x.val : ZMod q) = j := by
  classical
  rw [residueNiltest_evalCyclic]
  split_ifs <;> simp_all

end Erdos3.RationalTorus

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.RationalConstraintCountBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

theorem rational_height_count_le_cube (H : ℕ) : (2 * H + 1) * (H + 1) ≤ (H + 1) ^ 3 := by
  have h : 2 * H + 1 ≤ (H + 1) ^ 2 := by nlinarith
  calc
    _ ≤ (H + 1) ^ 2 * (H + 1) := Nat.mul_le_mul_right _ h
    _ = _ := by ring

theorem rational_height_count_exp_bound (H N : ℕ) {A : ℝ}
    (hA : 0 ≤ A) (hH : (H : ℝ) ≤ Real.exp A) :
    ((((2 * H + 1) * (H + 1)) ^ N : ℕ) : ℝ) ≤ Real.exp (3 * N * (A + 1)) := by
  have h1 : 1 ≤ Real.exp A := by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hA
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hH1 : (H : ℝ) + 1 ≤ Real.exp (A + 1) := by
    calc
      _ ≤ Real.exp A + Real.exp A := add_le_add hH h1
      _ = 2 * Real.exp A := by ring
      _ ≤ Real.exp 1 * Real.exp A := mul_le_mul_of_nonneg_right htwo (Real.exp_pos A).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hcount : (((2 * H + 1) * (H + 1) : ℕ) : ℝ) ≤ Real.exp (3 * (A + 1)) := by
    calc
      _ ≤ ((H + 1 : ℕ) : ℝ) ^ 3 := by exact_mod_cast rational_height_count_le_cube H
      _ ≤ Real.exp (A + 1) ^ 3 := by
        apply pow_le_pow_left₀ (by positivity)
        simpa only [Nat.cast_add, Nat.cast_one] using hH1
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  rw [Nat.cast_pow]
  calc
    _ ≤ Real.exp (3 * (A + 1)) ^ N := pow_le_pow_left₀ (by positivity) hcount N
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

theorem rational_log_height_count_exp_bound (N : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ((((2 * ⌈Real.exp A⌉₊ + 1) * (⌈Real.exp A⌉₊ + 1)) ^ N : ℕ) : ℝ) ≤
      Real.exp (3 * N * (A + 2)) := by
  have he := rational_height_count_exp_bound ⌈Real.exp A⌉₊ N
    (A := A + 1) (by linarith) (ceil_exp_le_exp_add_one hA)
  convert he using 1
  congr 1
  ring

theorem heightBoundedLieSubalgebras_ncard_exp_bound
    {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
    (e : Basis ι ℚ L) (m : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ((heightBoundedLieSubalgebras e m ⌈Real.exp A⌉₊).ncard : ℝ) ≤
      Real.exp (3 * (m : ℝ) * Fintype.card ι * (A + 2)) := by
  have hc := (finite_card_heightBoundedLieSubalgebras e m ⌈Real.exp A⌉₊).2
  have he := rational_log_height_count_exp_bound (m * Fintype.card ι) hA
  have hr := (Nat.cast_le.mpr hc).trans he
  simpa only [Nat.cast_mul, mul_assoc] using hr

end Erdos3

end

section

namespace Erdos3

theorem rationalConstraint_base_count_le_exp (m n d : ℕ) {p : ℝ}
    (hp : 0 ≤ p) (hm : (m : ℝ) ≤ p) (hn : (n : ℝ) ≤ p) (hd : (d : ℝ) ≤ p) :
    ((m * (n + 1) * (((2 * ⌈Real.exp p⌉₊ + 1) * (⌈Real.exp p⌉₊ + 1)) ^ (n * d)) : ℕ) : ℝ) ≤
      Real.exp (2 * p + 3 * p ^ 2 * (p + 2)) := by
  have hpower := rational_log_height_count_exp_bound (n * d) hp
  have hnd : (n : ℝ) * d ≤ p ^ 2 := by
    simpa only [pow_two] using mul_le_mul hn hd (Nat.cast_nonneg d) hp
  have hpower' :
      (((((2 * ⌈Real.exp p⌉₊ + 1) * (⌈Real.exp p⌉₊ + 1)) ^ (n * d)) : ℕ) : ℝ) ≤
        Real.exp (3 * p ^ 2 * (p + 2)) := by
    apply hpower.trans (Real.exp_le_exp.mpr _)
    rw [Nat.cast_mul]
    nlinarith [mul_le_mul_of_nonneg_right hnd (show 0 ≤ 3 * (p + 2) by positivity)]
  have hmexp : (m : ℝ) ≤ Real.exp p := hm.trans (by linarith [Real.add_one_le_exp p])
  have hnexp : ((n + 1 : ℕ) : ℝ) ≤ Real.exp p := by
    rw [Nat.cast_add, Nat.cast_one]
    exact (add_le_add hn (le_refl 1)).trans (Real.add_one_le_exp p)
  calc
    _ ≤ Real.exp p * Real.exp p * Real.exp (3 * p ^ 2 * (p + 2)) := by
      rw [Nat.cast_mul, Nat.cast_mul]
      exact mul_le_mul (mul_le_mul hmexp hnexp (by positivity) (Real.exp_nonneg _))
        hpower' (by positivity) (by positivity)
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

theorem rationalConstraint_list_count_le_exp (m n d N : ℕ) {p : ℝ}
    (hp : 0 ≤ p) (hm : (m : ℝ) ≤ p) (hn : (n : ℝ) ≤ p)
    (hd : (d : ℝ) ≤ p) (hN : (N : ℝ) ≤ p) :
    (((m * (n + 1) * (((2 * ⌈Real.exp p⌉₊ + 1) * (⌈Real.exp p⌉₊ + 1)) ^ (n * d)) + 1) ^
      (N + 1) : ℕ) : ℝ) ≤ Real.exp ((p + 8) ^ 8) := by
  let M := m * (n + 1) * (((2 * ⌈Real.exp p⌉₊ + 1) * (⌈Real.exp p⌉₊ + 1)) ^ (n * d))
  let F := 2 * p + 3 * p ^ 2 * (p + 2)
  have hM : (M : ℝ) ≤ Real.exp F := rationalConstraint_base_count_le_exp m n d hp hm hn hd
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have h1 : 1 ≤ Real.exp F := Real.one_le_exp hF
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hM1 : ((M + 1 : ℕ) : ℝ) ≤ Real.exp (F + 1) := by
    calc
      _ ≤ 2 * Real.exp F := by push_cast; linarith
      _ ≤ Real.exp 1 * Real.exp F := mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add, add_comm]
  have hpoly : F + 1 ≤ (p + 8) ^ 4 := by
    dsimp only [F]
    nlinarith [pow_nonneg hp 3, pow_nonneg hp 4]
  have hN1 : ((N + 1 : ℕ) : ℝ) ≤ p + 8 := by push_cast; linarith
  have ht : 1 ≤ p + 8 := by linarith
  change (((M + 1) ^ (N + 1) : ℕ) : ℝ) ≤ _
  rw [Nat.cast_pow]
  calc
    _ ≤ (Real.exp (F + 1)) ^ (N + 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hM1 _
    _ = Real.exp (((N + 1 : ℕ) : ℝ) * (F + 1)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp ((p + 8) ^ 5) := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ (p + 8) * (p + 8) ^ 4 := mul_le_mul hN1 hpoly (by positivity) (by positivity)
        _ = _ := by ring
    _ ≤ _ := Real.exp_le_exp.mpr (pow_le_pow_right₀ ht (by norm_num))

theorem rationalConstraint_list_count_le_exp_of_le (M m n d N : ℕ) {p : ℝ}
    (hp : 0 ≤ p) (hm : (m : ℝ) ≤ p) (hn : (n : ℝ) ≤ p)
    (hd : (d : ℝ) ≤ p) (hN : (N : ℝ) ≤ p)
    (hM : M ≤ m * (n + 1) *
      (((2 * ⌈Real.exp p⌉₊ + 1) * (⌈Real.exp p⌉₊ + 1)) ^ (n * d))) :
    (((M + 1) ^ (N + 1) : ℕ) : ℝ) ≤ Real.exp ((p + 8) ^ 8) := by
  apply le_trans _ (rationalConstraint_list_count_le_exp m n d N hp hm hn hd hN)
  exact_mod_cast Nat.pow_le_pow_left (Nat.add_le_add_right hM 1) (N + 1)

theorem rationalConstraint_floor_list_count_le_exp (m d N : ℕ) {p : ℝ}
    (hp : 0 ≤ p) (hm : (m : ℝ) ≤ p) (hd : (d : ℝ) ≤ p) (hN : (N : ℝ) ≤ p) :
    (((m * (⌊p⌋₊ + 1) * (((2 * ⌈Real.exp p⌉₊ + 1) * (⌈Real.exp p⌉₊ + 1)) ^ (⌊p⌋₊ * d)) + 1) ^
      (N + 1) : ℕ) : ℝ) ≤ Real.exp ((p + 8) ^ 8) :=
  rationalConstraint_list_count_le_exp m ⌊p⌋₊ d N hp hm (Nat.floor_le hp) hd hN

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialLiftMatching
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {ι L σ : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (w : ι → ℕ)
  (hlayers : ∀ d, F.layer d = Submodule.span ℚ (b '' {i | d ≤ w i}))

include hlayers in
theorem real_sub_grade_mem_sup_next (V : Submodule ℝ (ℝ ⊗[ℚ] L))
    (hV : BasisGradedSubmodule (b.baseChange ℝ) w V) (j : ℕ) (x : ℝ ⊗[ℚ] L)
    (hx : x ∈ V ⊔ (F.realLayer j).toSubmodule) :
    x - basisGradeProjection (b.baseChange ℝ) w j x ∈ V ⊔ (F.realLayer (j + 1)).toSubmodule := by
  obtain ⟨v, hv, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  have ht : basisBelowProjection (b.baseChange ℝ) w j z = 0 := by
    have hz' : z - 0 ∈ F.realification.layer j := by rw [sub_zero]; exact hz
    have h := (F.realGradeTruncation_eq_iff b w hlayers j z 0).mpr hz'
    simpa only [map_zero] using h
  have hhigh := F.sub_realGradeTruncation_mem b w hlayers (j + 1) z
  rw [basisBelowProjection_succ, ht, zero_add] at hhigh
  have h := (V ⊔ (F.realLayer (j + 1)).toSubmodule).add_mem
    (Submodule.mem_sup_left (V.sub_mem hv (hV j v hv))) (Submodule.mem_sup_right hhigh)
  simpa only [map_add, add_sub_add_comm] using h

include hlayers in
theorem real_matching_grade_remainder (V : Submodule ℝ (ℝ ⊗[ℚ] L))
    (hV : BasisGradedSubmodule (b.baseChange ℝ) w V) (j : ℕ) (x y : ℝ ⊗[ℚ] L)
    (hx : x ∈ V ⊔ (F.realLayer j).toSubmodule)
    (hmatch : basisGradeProjection (b.baseChange ℝ) w j x - y ∈ V) :
    x - y ∈ V ⊔ (F.realLayer (j + 1)).toSubmodule := by
  have h := (V ⊔ (F.realLayer (j + 1)).toSubmodule).add_mem
    (F.real_sub_grade_mem_sup_next b w hlayers V hV j x hx) (Submodule.mem_sup_left hmatch)
  simpa only [sub_add_sub_cancel] using h

include hlayers in
theorem polynomial_lift_matching_remainder (V : Submodule ℝ (ℝ ⊗[ℚ] L))
    (hV : BasisGradedSubmodule (b.baseChange ℝ) w V) (j : ℕ)
    (X Y : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hX : ∀ α, coefficients X α ∈ V ⊔ (F.realLayer j).toSubmodule)
    (hmatch : ∀ α, coefficients
      (map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) X - Y) α ∈ V) :
    ∀ α, coefficients (X - Y) α ∈ V ⊔ (F.realLayer (j + 1)).toSubmodule := by
  intro α
  rw [map_sub, Finsupp.sub_apply]
  apply F.real_matching_grade_remainder b w hlayers V hV j _ _ (hX α)
  have h := hmatch α
  simpa only [map_sub, Finsupp.sub_apply, coefficients_map, LinearMap.restrictScalars_apply] using h

end Erdos3.NilpotentLieFiltration

end

end OAI
end

