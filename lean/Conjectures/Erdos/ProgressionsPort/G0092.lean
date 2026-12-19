import Conjectures.Erdos.ProgressionsPort.G0086
import Conjectures.Erdos.ProgressionsPort.G0087
import Conjectures.Erdos.ProgressionsPort.G0088

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Probability.AllocatedWholeDeckLaw
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical Matrix

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v w : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "root" v => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u v)
local notation "dirs" v => allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u v)

omit [∀ j, Fintype (O j)] in
theorem allocatedPartitionedJetMatrix_kernel_range_le (j : Fin m) :
    (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range ≤
      (allocatedPartitionedJetMatrix B U b S x u v rows j).mulVecLin.range := by
  have he := allocatedKernelJet_full_image B U b S j x
    (principalTupleIntegers u) (principalTupleIntegers v) (rows j)
  change _ = (allocatedPartitionedJetMatrix B U b S x u v rows j).mulVecLin.range at he
  rw [← he, integerMatrix_fromCols_range]
  exact le_sup_left

theorem allocatedPartitionedJetMatrix_image_eq_of_residue (M : ℕ)
    (hperiod : ∀ j, integerScalarLattice (O j) (M : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (hvw : principalResidueLabel M v = principalResidueLabel M w) (j : Fin m) :
    (allocatedPartitionedJetMatrix B U b S x u v rows j).mulVecLin.range =
      (allocatedPartitionedJetMatrix B U b S x u w rows j).mulVecLin.range := by
  apply integerMatrixImage_eq_of_residueMatrix _ _ M
  · exact (hperiod j).trans (allocatedPartitionedJetMatrix_kernel_range_le B U b S x u v rows j)
  · exact (hperiod j).trans (allocatedPartitionedJetMatrix_kernel_range_le B U b S x u w rows j)
  · apply integerMappedJetMatrix_residue
    exact congrArg principalTupleResidues hvw

theorem allocatedPhysicalDeckJet_law_eq_of_residue
    (Q : Fin m → Type*) [∀ j, Fintype (Q j)] (M : ℕ)
    (hperiod : ∀ j, integerScalarLattice (O j) (M : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (hvw : principalResidueLabel M v = principalResidueLabel M w) (d : ℕ) [NeZero d] :
    (PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) Q d)).map
      (coefficientDeckJetMap (root v) (dirs v) rows d) =
      (PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) Q d)).map
        (coefficientDeckJetMap (root w) (dirs w) rows d) := by
  have hr (j : Fin m) :
      (boundedCoefficientJetMatrix (root v) (dirs v) (j.val + 1) (rows j)).mulVecLin.range =
        (boundedCoefficientJetMatrix (root w) (dirs w) (j.val + 1) (rows j)).mulVecLin.range := by
    rw [← allocatedPartitionedJetMatrix_eq_physical B U b S x u v rows j,
      ← allocatedPartitionedJetMatrix_eq_physical B U b S x u w rows j]
    exact allocatedPartitionedJetMatrix_image_eq_of_residue B U b S x u v w rows M hperiod hvw j
  exact uniformPMF_map_hom_eq_of_range_eq _ _
    (coefficientDeckJetMap_range_eq_of_integer_range_eq
      (α := α) (K := LayerSamplerVariables G I n B) (O := O) (B := Q)
      (root v) (dirs v) rows (root w) (dirs w) hr d)

theorem allocatedPhysicalDeckJet_joint_law_eq_of_residue
    (Q : Fin m → Type*) [∀ j, Fintype (Q j)] (M : ℕ)
    (hperiod : ∀ j, integerScalarLattice (O j) (M : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (hvw : principalResidueLabel M v = principalResidueLabel M w) (d : ℕ) [NeZero d]
    {X : Type*} [MeasurableSpace X] (ρ : Measure X) [SFinite ρ] :
    (ρ.prod (PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) Q d)).toMeasure).map
      (fun p => (p.1, coefficientDeckJetMap (root v) (dirs v) rows d p.2)) =
      (ρ.prod (PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) Q d)).toMeasure).map
        (fun p => (p.1, coefficientDeckJetMap (root w) (dirs w) rows d p.2)) := by
  calc
    _ = ρ.prod ((PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) Q d)).map
        (coefficientDeckJetMap (root v) (dirs v) rows d)).toMeasure :=
      uniformPMF_product_image ρ (coefficientDeckJetMap (root v) (dirs v) rows d)
    _ = ρ.prod ((PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) Q d)).map
        (coefficientDeckJetMap (root w) (dirs w) rows d)).toMeasure :=
      congrArg (fun p : PMF (∀ j, O j → Q j → ZMod d) => ρ.prod p.toMeasure)
        (allocatedPhysicalDeckJet_law_eq_of_residue B U b S x u v w rows Q M hperiod hvw d)
    _ = _ := (uniformPMF_product_image ρ (coefficientDeckJetMap (root w) (dirs w) rows d)).symm

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped Matrix Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (y y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α
  (allocatedPrincipalSides B U b S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "root" z => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x z
local notation "dirs" z => allocatedPhysicalCubeDirections B U b S x z

omit [∀ j, Fintype (O j)] in
theorem allocatedWholeJetMatrix_kernel_range_le (j : Fin m) :
    (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range ≤
      (boundedCoefficientJetMatrix (root y) (dirs y) (j.val + 1) (rows j)).mulVecLin.range := by
  have h := allocatedPartitionedJetMatrix_kernel_range_le B U b S x
    (principalAxisRestrict grid y) (principalAxisRestrict (fun a => ¬grid a) y) rows j
  rw [allocatedPartitionedJetMatrix_eq_physical, principalAxisJoin_restrict] at h
  exact h

omit [∀ j, Fintype (O j)] in
theorem allocatedWholeJetMatrix_residue (M : ℕ)
    (hlabel : principalResidueLabel M y = principalResidueLabel M y₀) (j : Fin m) :
    integerResidueMatrix (boundedCoefficientJetMatrix (root y) (dirs y) (j.val + 1) (rows j)) M =
      integerResidueMatrix (boundedCoefficientJetMatrix (root y₀) (dirs y₀) (j.val + 1) (rows j)) M := by
  have h := allocatedPhysicalCube_residue_of_whole_label B U b S (fun _ => 0) x y y₀ M hlabel
  have hroot : integerResidueMap _ M (root y) = integerResidueMap _ M (root y₀) := by
    funext k
    exact congrFun (congrFun h (.inl ())) (some k)
  have hdirs : integerResidueMatrix (dirs y) M = integerResidueMatrix (dirs y₀) M := by
    funext i k
    exact congrFun (congrFun h (.inr i)) (some k)
  apply integerJetMatrix_residue_eq
  intro _ t _
  exact integerAffineCube_residue_eq _ _ _ _ M hroot hdirs t

theorem allocatedWholeJetMatrix_image_eq (M : ℕ)
    (hperiod : ∀ j, integerScalarLattice (O j) (M : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (hlabel : principalResidueLabel M y = principalResidueLabel M y₀) (j : Fin m) :
    (boundedCoefficientJetMatrix (root y) (dirs y) (j.val + 1) (rows j)).mulVecLin.range =
      (boundedCoefficientJetMatrix (root y₀) (dirs y₀) (j.val + 1) (rows j)).mulVecLin.range := by
  exact integerMatrixImage_eq_of_residueMatrix _ _ M
    ((hperiod j).trans (allocatedWholeJetMatrix_kernel_range_le B U b S x y rows j))
    ((hperiod j).trans (allocatedWholeJetMatrix_kernel_range_le B U b S x y₀ rows j))
    (allocatedWholeJetMatrix_residue B U b S x y y₀ rows M hlabel j)

omit [∀ j, Fintype (O j)] in
theorem allocatedWholeNonkernelJetMatrix_eq (j : Fin m) :
    allocatedNonkernelJetMatrix B U b S x (principalAxisRestrict grid y) rows j
      (principalAxisRestrict (fun a => ¬grid a) y) =
    (boundedCoefficientJetMatrix (root y) (dirs y) (j.val + 1) (rows j)).submatrix id Subtype.val := by
  have he := allocatedPartitionedJetMatrix_eq_physical B U b S x
    (principalAxisRestrict grid y) (principalAxisRestrict (fun a => ¬grid a) y) rows j
  rw [principalAxisJoin_restrict] at he
  rw [← he]
  rfl

omit [∀ j, Fintype (O j)] in
theorem allocatedWholeNonkernelJetMatrix_residue (M : ℕ)
    (hlabel : principalResidueLabel M y = principalResidueLabel M y₀) (j : Fin m) :
    integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x (principalAxisRestrict grid y)
      rows j (principalAxisRestrict (fun a => ¬grid a) y)) M =
    integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x (principalAxisRestrict grid y₀)
      rows j (principalAxisRestrict (fun a => ¬grid a) y₀)) M := by
  rw [allocatedWholeNonkernelJetMatrix_eq, allocatedWholeNonkernelJetMatrix_eq]
  have h := allocatedWholeJetMatrix_residue B U b S x y y₀ rows M hlabel j
  funext o k
  exact congrFun (congrFun h o) k.val

theorem allocatedWholeDeckJet_law_eq (Q : Fin m → Type*) [∀ j, Fintype (Q j)] (M : ℕ)
    (hperiod : ∀ j, integerScalarLattice (O j) (M : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (hlabel : principalResidueLabel M y = principalResidueLabel M y₀) (d : ℕ) [NeZero d] :
    (PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) Q d)).map
      (coefficientDeckJetMap (root y) (dirs y) rows d) =
    (PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) Q d)).map
      (coefficientDeckJetMap (root y₀) (dirs y₀) rows d) := by
  exact uniformPMF_map_hom_eq_of_range_eq _ _
    (coefficientDeckJetMap_range_eq_of_integer_range_eq
      (α := α) (K := LayerSamplerVariables G I n B) (O := O) (B := Q)
      (root y) (dirs y) rows (root y₀) (dirs y₀)
      (allocatedWholeJetMatrix_image_eq B U b S x y y₀ rows M hperiod hlabel) d)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedCoveredFixedTest
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

theorem finitePMF_integral_measurable {X T : Type*} [MeasurableSpace X]
    [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T]
    (p : PMF T) (f : X → T → ℂ) (hf : ∀ t, Measurable (fun x => f x t)) :
    Measurable (fun x => ∫ t, f x t ∂p.toMeasure) := by
  simp only [PMF.integral_eq_sum, Complex.real_smul]
  exact Finset.measurable_sum _ (fun t _ => (hf t).const_mul ((p t).toReal : ℂ))

theorem finitePMF_integral_norm_le {T : Type*} [MeasurableSpace T]
    (p : PMF T) (f : T → ℂ) {C : ℝ} (hf : ∀ t, ‖f t‖ ≤ C) :
    ‖∫ t, f t ∂p.toMeasure‖ ≤ C := by
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (ae_of_all p.toMeasure hf)

theorem finitePMF_integral_comp {T Y : Type*} [Fintype T] [Fintype Y]
    [MeasurableSpace T] [MeasurableSingletonClass T]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF T) (f : T → Y) (φ : Y → ℂ) :
    (∫ t, φ (f t) ∂p.toMeasure) = ∫ y, φ y ∂(p.map f).toMeasure := by
  rw [← PMF.toMeasure_map f p (measurable_of_finite f)]
  exact (integral_map (measurable_of_finite f).aemeasurable
    (measurable_of_finite φ).aestronglyMeasurable).symm

theorem probabilityProduct_finiteMean {X Y T : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Fintype T]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (w : FiniteProbabilityWeights T) (f : T → X × Y → ℂ)
    (hf : ∀ t, Measurable (f t)) {C : ℝ} (hb : ∀ t p, ‖f t p‖ ≤ C) :
    (∫ p, w.complexMean (fun t => f t p) ∂μ.prod ν) =
      ∫ x, w.complexMean (fun t => ∫ y, f t (x, y) ∂ν) ∂μ := by
  have hi (t) : Integrable (f t) (μ.prod ν) :=
    Integrable.of_bound (hf t).aestronglyMeasurable C (ae_of_all _ (hb t))
  rw [integral_prod _ (w.complexMean_integrable _ _ hi)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  apply w.integral_complexMean
  intro t
  exact Integrable.of_bound ((hf t).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    C (ae_of_all _ (fun y => hb t (x, y)))

private theorem mixedDeckProductMean {X D V A T E : Type*}
    [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace T] [Fintype V]
    [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]
    [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E]
    (μ : Measure X) [IsProbabilityMeasure μ] (p : PMF D) (w : FiniteProbabilityWeights V)
    (a : X → A) (t : V → X → T) (f : V → D → E) (g : D → E)
    (ha : Measurable a) (ht : ∀ v, Measurable (t v))
    (hfg : ∀ v, w.weight v ≠ 0 → p.map (f v) = p.map g)
    (φ : (A × T) × E → ℂ) (hφ : Measurable φ) {C : ℝ} (hbound : ∀ q, ‖φ q‖ ≤ C) :
    (∫ q, w.complexMean (fun v => φ ((a q.1, t v q.1), f v q.2)) ∂μ.prod p.toMeasure) =
      ∫ x, w.complexMean (fun v => ∫ r, φ ((a x, t v x), g r) ∂p.toMeasure) ∂μ := by
  have htest (v : V) : Measurable (fun q : X × D => φ ((a q.1, t v q.1), f v q.2)) :=
    hφ.comp (((ha.comp measurable_fst).prodMk ((ht v).comp measurable_fst)).prodMk
      ((measurable_of_finite (f v)).comp measurable_snd))
  refine (probabilityProduct_finiteMean μ p.toMeasure w _ htest (fun _ _ => hbound _)).trans ?_
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  apply w.complexMean_congr_support
  intro v hv
  let F := fun e => φ ((a x, t v x), e)
  exact (finitePMF_integral_comp p (f v) F).trans
    ((congrArg (fun q : PMF E => ∫ e, F e ∂q.toMeasure) (hfg v hv)).trans
      (finitePMF_integral_comp p g F).symm)

private theorem triangularTest_measurable {A X T : Type*}
    [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace T]
    (f : A → T → ℂ) (g : A → X → T)
    (hf : Measurable (fun p : A × T => f p.1 p.2))
    (hg : Measurable (fun p : A × X => g p.1 p.2)) :
    Measurable (fun p : A × X => f p.1 (g p.1 p.2)) :=
  hf.comp (measurable_fst.prodMk hg)

end Erdos3

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory
open scoped Classical

variable {α K : Type*} [DecidableEq α] [Fintype K]
variable {m : ℕ} {O B : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, Fintype (B j)]

theorem coefficientDeckJetDensity_integral
    (root : K → ℤ) (A : Matrix α K ℤ) (rows : ∀ j, O j → Finset α)
    (d : ℕ) [NeZero d] (φ : (∀ j, O j → B j → ZMod d) → ℂ) :
    (∫ r, φ (coefficientDeckJetMap root A rows d r)
      ∂(PMF.uniformOnFinite (CoefficientDeckResidues (K := K) B d)).toMeasure) =
    ∫ r, (coefficientDeckJetDensity root A rows d r : ℂ) * φ r
      ∂(PMF.uniformOnFinite (∀ j, O j → B j → ZMod d)).toMeasure := by
  rw [finitePMF_integral_comp _ (coefficientDeckJetMap root A rows d) φ,
    coefficientDeckJetDensity_law root A rows d,
    realDensityMeasure_integral_complex _ _ (measurable_of_finite _)
      (coefficientDeckJetDensity_nonneg root A rows d)]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v w : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable {O : Fin m → Type*} (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "axis" => coefficientJetAxisEquiv O I n
local notation "join" => MeasurableEquiv.piEquivPiSubtypeProd (CoefficientJetAxisRow O) grid
local notation "split" => allocatedCoefficientSplit B U b S
local notation "root" v => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u v)
local notation "dirs" v => allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u v)

noncomputable def allocatedMixedJetReconstruct
    (a₀ : AllocatedFrozenCoefficients B U b S) (z : AllocatedLongJetRows B U b S O) :
    ∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ) :=
  (axis).symm ((join).symm (allocatedFrozenJetMap B U b S x u w rows a₀, z))

theorem allocatedMixedJetReconstruct_measurable [∀ j, Fintype (O j)] :
    Measurable (fun p : AllocatedFrozenCoefficients B U b S × AllocatedLongJetRows B U b S O =>
      allocatedMixedJetReconstruct B U b S x u w rows p.1 p.2) :=
  (axis).symm.measurable.comp ((join).symm.measurable.comp
    (((allocatedFrozenJetMap_measurable B U b S x u w rows).comp measurable_fst).prodMk measurable_snd))

theorem allocatedMixedJetReconstruct_physical
    (a₀ : AllocatedFrozenCoefficients B U b S) (a₁ : AllocatedLongCoefficients B U b S)
    (ha : AllocatedFrozenSupported B U b hR hσ S a₀) :
    allocatedMixedJetReconstruct B U b S x u w rows a₀
        (allocatedLongJetMap B U b S x u v rows a₁) =
      canonicalCoefficientJetArrays (root v) (dirs v) rows ((split).symm (a₀, a₁)) := by
  apply (axis).injective
  apply (join).injective
  simp only [allocatedMixedJetReconstruct, MeasurableEquiv.apply_symm_apply]
  apply Prod.ext
  · funext i
    change allocatedFrozenJetMap B U b S x u w rows a₀ i =
      axis (canonicalCoefficientJetArrays (root v) (dirs v) rows ((split).symm (a₀, a₁))) i.val
    rw [allocatedPhysicalJet_grid_reconstruct]
    exact congrFun (allocatedFrozenJetMap_eq_of_supported B U b hR hσ S x u w v rows a₀ ha) i
  · funext i
    change allocatedLongJetMap B U b S x u v rows a₁ i =
      allocatedPhysicalLongJetMap B U b S x u v rows ((split).symm (a₀, a₁)) i
    exact congrFun (allocatedPhysicalLongJetMap_reconstruct B U b S x u v rows a₀ a₁).symm i

theorem allocatedMixedJetReconstruct_physical_split
    (a : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (ha : AllocatedFrozenSupported B U b hR hσ S (split a).1) :
    allocatedMixedJetReconstruct B U b S x u w rows (split a).1
        (allocatedPhysicalLongJetMap B U b S x u v rows a) =
      canonicalCoefficientJetArrays (root v) (dirs v) rows a := by
  rw [allocatedPhysicalLongJetMap_split]
  simpa only [Prod.mk.eta, MeasurableEquiv.symm_apply_apply] using
    allocatedMixedJetReconstruct_physical B U b hR hσ S x u v w rows (split a).1 (split a).2 ha

set_option maxHeartbeats 540000 in
theorem allocatedCoefficientSource_frozen_supported :
    ∀ᵐ a ∂allocatedCoefficientSource B U b hR hσ S,
      AllocatedFrozenSupported B U b hR hσ S (split a).1 := by
  let : IsProbabilityMeasure (allocatedLongCoefficientSource B U b hR hσ S) :=
    allocatedLongCoefficientSource_probability B U b hR hσ S
  exact (allocatedCoefficientSplit_measurePreserving B U b hR hσ S).quasiMeasurePreserving.ae
      (p := fun y => AllocatedFrozenSupported B U b hR hσ S y.1)
    (Measure.quasiMeasurePreserving_fst.ae
      (p := AllocatedFrozenSupported B U b hR hσ S) (allocatedFrozenCoefficientSource_supported B U b hR hσ S))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v₀ : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α) (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0)
variable (hσ1 : ∀ j, σ j ≤ 1)
variable [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)]

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U b S
local notation "split" => allocatedCoefficientSplit B U b S
local notation "source" => allocatedCoefficientSource B U b hR hσ S
local notation "frozenSource" => allocatedFrozenCoefficientSource B U b hR hσ S
local notation "reference" => allocatedLongJetReference B U b S O
local notation "root" v => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u v)
local notation "dirs" v => allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u v)

theorem allocatedPhysicalMixedJet_test_mean
    (weights : FiniteProbabilityWeights (PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides))
    (φ : AllocatedFrozenCoefficients B U b S →
      (∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ)) → ℂ)
    (hφ : Measurable (fun p : AllocatedFrozenCoefficients B U b S ×
      (∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ)) => φ p.1 p.2))
    {C : ℝ} (hbound : ∀ a t, ‖φ a t‖ ≤ C) :
    (∫ a, weights.complexMean (fun v => φ (split a).1
      (canonicalCoefficientJetArrays (root v) (dirs v) rows a)) ∂source) =
      ∫ a₀, ∫ z,
        (weights.mean (fun v => allocatedLongJetDensity B U b hR hσ S x u v rows s hA hσ1 z) : ℂ) *
          φ a₀ (allocatedMixedJetReconstruct B U b S x u v₀ rows a₀ z) ∂reference ∂frozenSource := by
  have htest : Measurable (fun p : AllocatedFrozenCoefficients B U b S × AllocatedLongJetRows B U b S O =>
      φ p.1 (allocatedMixedJetReconstruct B U b S x u v₀ rows p.1 p.2)) :=
    hφ.comp (measurable_fst.prodMk (allocatedMixedJetReconstruct_measurable B U b S x u v₀ rows))
  calc
    _ = ∫ a, weights.complexMean (fun v => φ (split a).1
        (allocatedMixedJetReconstruct B U b S x u v₀ rows (split a).1
          (allocatedPhysicalLongJetMap B U b S x u v rows a))) ∂source := by
      apply integral_congr_ae
      filter_upwards [allocatedCoefficientSource_frozen_supported B U b hR hσ S] with a ha
      apply congrArg weights.complexMean
      funext v
      rw [allocatedMixedJetReconstruct_physical_split B U b hR hσ S x u v v₀ rows a ha]
    _ = ∫ a₀, ∫ z, weights.complexMean (fun v =>
        (allocatedLongJetDensity B U b hR hσ S x u v rows s hA hσ1 z : ℂ) *
          φ a₀ (allocatedMixedJetReconstruct B U b S x u v₀ rows a₀ z)) ∂reference ∂frozenSource :=
      allocatedPhysicalLongJet_variable_test_mean B U b hR hσ S x u rows s hA hσ1 weights
        (fun _ a₀ z => φ a₀ (allocatedMixedJetReconstruct B U b S x u v₀ rows a₀ z))
        (fun _ => htest) (fun _ a₀ z => hbound a₀ _)
    _ = _ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro a₀
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro z
      exact weights.complexMean_ofReal_mul _ _

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v₀ : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (Q : Fin m → Type*) [∀ j, Fintype (Q j)] (d : ℕ) [NeZero d]

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U b S
local notation "split" => allocatedCoefficientSplit B U b S
local notation "source" => allocatedCoefficientSource B U b hR hσ S
local notation "frozenSource" => allocatedFrozenCoefficientSource B U b hR hσ S
local notation "reference" => allocatedLongJetReference B U b S O
local notation "root" v => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u v)
local notation "dirs" v => allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u v)
local notation "deck" => PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) Q d)

variable (φ : (AllocatedFrozenCoefficients B U b S ×
  (∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ))) × (∀ j, O j → Q j → ZMod d) → ℂ)

noncomputable def allocatedDeckMixedTest (a₀ : AllocatedFrozenCoefficients B U b S)
    (t : ∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ)) : ℂ :=
  ∫ r, φ ((a₀, t), coefficientDeckJetMap (root v₀) (dirs v₀) rows d r) ∂(deck).toMeasure

omit [Fintype α] [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)] in
theorem allocatedDeckMixedTest_measurable (hφ : Measurable φ) :
    Measurable (fun p : AllocatedFrozenCoefficients B U b S ×
      (∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ)) =>
        allocatedDeckMixedTest B U b S x u v₀ rows Q d φ p.1 p.2) :=
  finitePMF_integral_measurable deck _ (fun _ => hφ.comp (measurable_id.prodMk measurable_const))

omit [Fintype α] [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)] in
theorem allocatedDeckMixedTest_norm_le {C : ℝ} (hφ : ∀ p, ‖φ p‖ ≤ C)
    (a₀ : AllocatedFrozenCoefficients B U b S)
    (t : ∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ)) :
    ‖allocatedDeckMixedTest B U b S x u v₀ rows Q d φ a₀ t‖ ≤ C :=
  finitePMF_integral_norm_le deck _ (fun _ => hφ _)

variable [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)]
variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0)
variable (hσ1 : ∀ j, σ j ≤ 1)

theorem allocatedPhysicalMixedDeck_test_mean
    (weights : FiniteProbabilityWeights (PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides))
    (M : ℕ) (hperiod : ∀ j, integerScalarLattice (O j) (M : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (hresidue : ∀ v, weights.weight v ≠ 0 → principalResidueLabel M v = principalResidueLabel M v₀)
    (hφ : Measurable φ) {C : ℝ} (hbound : ∀ p, ‖φ p‖ ≤ C) :
    (∫ p, weights.complexMean (fun v =>
      φ (((split p.1).1, canonicalCoefficientJetArrays (root v) (dirs v) rows p.1),
        coefficientDeckJetMap (root v) (dirs v) rows d p.2)) ∂(source).prod (deck).toMeasure) =
      ∫ a₀, ∫ z,
        (weights.mean (fun v => allocatedLongJetDensity B U b hR hσ S x u v rows s hA hσ1 z) : ℂ) *
          allocatedDeckMixedTest B U b S x u v₀ rows Q d φ a₀
            (allocatedMixedJetReconstruct B U b S x u v₀ rows a₀ z) ∂reference ∂frozenSource := by
  let : IsProbabilityMeasure source := allocatedCoefficientSource_probability B U b hR hσ S
  have hs := mixedDeckProductMean source deck weights
    (fun a => (split a).1)
    (fun v => canonicalCoefficientJetArrays (root v) (dirs v) rows)
    (fun v => coefficientDeckJetMap (B := Q) (root v) (dirs v) rows d)
    (coefficientDeckJetMap (B := Q) (root v₀) (dirs v₀) rows d)
    (split).measurable.fst
    (fun v => canonicalCoefficientJetArrays_measurable (root v) (dirs v) rows)
    (fun v hv => allocatedPhysicalDeckJet_law_eq_of_residue B U b S x u v v₀ rows Q M hperiod
      (hresidue v hv) d) φ hφ hbound
  exact hs.trans (allocatedPhysicalMixedJet_test_mean B U b hR hσ S x u v₀ rows s hA hσ1 weights
    (allocatedDeckMixedTest B U b S x u v₀ rows Q d φ)
    (allocatedDeckMixedTest_measurable B U b S x u v₀ rows Q d φ hφ)
    (allocatedDeckMixedTest_norm_le B U b S x u v₀ rows Q d φ hbound))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule
open scoped Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v₀ : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (Q : Fin m → Type*) [∀ j, Fintype (Q j)]
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (F : AllocatedFrozenCoefficients B U b S × EuclideanJetLayers U O → ℂ)

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U b S
local notation "split" => allocatedCoefficientSplit B U b S
local notation "source" => allocatedCoefficientSource B U b hR hσ S
local notation "frozenSource" => allocatedFrozenCoefficientSource B U b hR hσ S
local notation "reference" => allocatedLongJetReference B U b S O
local notation "root" v => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u v)
local notation "dirs" v => allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u v)
local notation "deck" => PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) Q d)
local notation "pullback" => (fun p : (AllocatedFrozenCoefficients B U b S ×
  (∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ))) × (∀ j, O j → Q j → ZMod d) =>
  F (Prod.fst (Prod.fst p), coveredJetChart U b hb bW d
    (mixedCoveredJetCoordinates U o d (Prod.snd (Prod.fst p), Prod.snd p))))

omit [Fintype α] [DecidableEq α] [∀ j, DecidableEq (O j)] in
theorem allocatedCoveredPullback_measurable (hF : Measurable F) : Measurable pullback := by
  have hchart := (coveredJetChart_continuous (O := O) U b hb bW d).measurable.comp
    (mixedCoveredJetCoordinates_measurable (O := O) (B := Q) (n := n) U o d)
  exact hF.comp ((measurable_fst.comp measurable_fst).prodMk
    (hchart.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))

noncomputable def allocatedCoveredFixedTest
    (a₀ : AllocatedFrozenCoefficients B U b S) (z : AllocatedLongJetRows B U b S O) : ℂ :=
  allocatedDeckMixedTest B U b S x u v₀ rows Q d pullback a₀
    (allocatedMixedJetReconstruct B U b S x u v₀ rows a₀ z)

omit [Fintype α] [∀ j, DecidableEq (O j)] in
theorem allocatedCoveredFixedTest_measurable (hF : Measurable F) :
    Measurable (fun p : AllocatedFrozenCoefficients B U b S × AllocatedLongJetRows B U b S O =>
      allocatedCoveredFixedTest B U b S x u v₀ rows Q hb o bW d F p.1 p.2) :=
  triangularTest_measurable (allocatedDeckMixedTest B U b S x u v₀ rows Q d pullback)
    (allocatedMixedJetReconstruct B U b S x u v₀ rows)
    (allocatedDeckMixedTest_measurable B U b S x u v₀ rows Q d pullback
      (allocatedCoveredPullback_measurable B U b S Q hb o bW d F hF))
    (allocatedMixedJetReconstruct_measurable B U b S x u v₀ rows)

omit [Fintype α] [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)] in
theorem allocatedCoveredFixedTest_norm_le {C : ℝ} (hF : ∀ p, ‖F p‖ ≤ C)
    (a₀ : AllocatedFrozenCoefficients B U b S) (z : AllocatedLongJetRows B U b S O) :
    ‖allocatedCoveredFixedTest B U b S x u v₀ rows Q hb o bW d F a₀ z‖ ≤ C :=
  allocatedDeckMixedTest_norm_le B U b S x u v₀ rows Q d pullback (fun _ => hF _) a₀ _

variable [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)]
variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0)
variable (hσ1 : ∀ j, σ j ≤ 1)

theorem allocatedPhysicalCovered_test_mean
    (weights : FiniteProbabilityWeights (PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides))
    (M : ℕ) (hperiod : ∀ j, integerScalarLattice (O j) (M : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (hresidue : ∀ v, weights.weight v ≠ 0 → principalResidueLabel M v = principalResidueLabel M v₀)
    (hF : Measurable F) {C : ℝ} (hbound : ∀ p, ‖F p‖ ≤ C) :
    (∫ p, weights.complexMean (fun v => F ((split p.1).1,
      euclideanCoefficientJetMap U (root v) (dirs v) rows
        (canonicalCoefficientDeckSample U bW b hb o d (Nat.pos_of_ne_zero (NeZero.ne d)) p.1 p.2)))
        ∂(source).prod (deck).toMeasure) =
      ∫ a₀, ∫ z,
        (weights.mean (fun v => allocatedLongJetDensity B U b hR hσ S x u v rows s hA hσ1 z) : ℂ) *
          allocatedCoveredFixedTest B U b S x u v₀ rows Q hb o bW d F a₀ z ∂reference ∂frozenSource := by
  have he := allocatedPhysicalMixedDeck_test_mean B U b hR hσ S x u v₀ rows Q d pullback
    s hA hσ1 weights M hperiod hresidue
    (allocatedCoveredPullback_measurable B U b S Q hb o bW d F hF) (fun p => hbound _)
  calc
    _ = ∫ p, weights.complexMean (fun v =>
        pullback (((split p.1).1, canonicalCoefficientJetArrays (root v) (dirs v) rows p.1),
          coefficientDeckJetMap (root v) (dirs v) rows d p.2)) ∂(source).prod (deck).toMeasure := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro p
      apply congrArg weights.complexMean
      funext v
      rw [canonicalCoefficientDeckSample_chart U o (root v) (dirs v) rows b hb bW d]
    _ = _ := he

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.SimultaneousNiltestFactorization
noncomputable section
namespace OAI

section

namespace Erdos3

open Module NilpotentLieFiltration
open scoped TensorProduct BigOperators

theorem exists_niltest_family_step_drop (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ J L : Type*} [Fintype σ] [DecidableEq σ]
      [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) (w : Fin d → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
      (T0 : D.Niltest (fun _ : σ => 1)) (T : J → D.Niltest (fun _ : σ => 1))
      (_hOrbit : ∀ j, (T j).orbit = T0.orbit) (eta : J → L →ₗ[ℚ] ℚ)
      (p : ℝ), 0 ≤ p → (Fintype.card σ : ℝ) ≤ p →
      (∀ j, (T j).ComplexityLE p) →
      (∀ j i, rationalLogHeight (eta j (D.basis i)) ≤ p) →
      (∀ j z, z ∈ D.filtration.realification.subgroup s → ∀ x,
        (T j).observable (z • x) =
          CircleFourier.character ((realifyFunctional (eta j) z.coord : ℝ) : CircleFourier.Circle) *
            (T j).observable x) →
      ∀ (origin : J → σ → ℤ) (lengths : J → σ → ℕ),
      (∀ j i, 0 < lengths j i) →
      (∀ j, Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox (origin j) (lengths j), (T j).eval x‖) →
      ∀ A : σ → ℝ, (∀ i, Real.exp ((p + C) ^ C) ≤ A i) →
      (∀ j i, Real.exp (-p) * A i ≤ lengths j i) →
      ∀ j, D.filtration.ControlledSymbolFactorization D.basis w hF (eta j) A
        (T0.symbol D.basis w hF) ((p + C) ^ C) := by
  obtain ⟨c, hc, hstep⟩ := exists_translated_step_drop s hs
  let B : Polynomial ℕ := (Polynomial.X + Polynomial.C c) ^ c +
    Polynomial.C s * Polynomial.X + Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget B
  refine ⟨C, hC, ?_⟩
  intro σ J L _ _ _ _ d _ _ _ _ D w hF T0 T hOrbit eta p hp hσ hT hη hvert
    origin lengths hlengths hbias A hA hrelative j
  have hbound : (p + c) ^ c + s * p + p ≤ (p + C) ^ C := by
    simpa [B, Polynomial.eval₂_pow] using hbudget p hp
  have hsp : 0 ≤ (s : ℝ) * p := mul_nonneg (Nat.cast_nonneg _) hp
  have hlength (i : σ) : Real.exp ((p + c) ^ c) ≤ (lengths j i : ℝ) := by
    calc
      _ = Real.exp (-p) * Real.exp ((p + c) ^ c + p) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp (-p) * A i := mul_le_mul_of_nonneg_left
        ((Real.exp_le_exp.mpr (by linarith : (p + c) ^ c + p ≤ (p + C) ^ C)).trans (hA i))
        (Real.exp_nonneg _)
      _ ≤ _ := hrelative j i
  have hsingle := hstep D w hF p hp hσ (T j) (hT j) (eta j) (hη j) (hvert j)
    (origin j) (lengths j) (hlengths j) hlength (hbias j)
  have hsymbol : (T j).symbol D.basis w hF = T0.symbol D.basis w hF := by
    unfold RationalFilteredNilmanifold.Niltest.symbol
    apply congrArg (D.filtration.realPolynomialSymbolHom D.basis w hF (fun _ => 1))
    apply NilpotentLieBCHGroup.ext
    apply Subtype.ext
    exact congrArg (fun q : D.filtration.realification.PolynomialOrbit (fun _ : σ => 1) => q.log)
      (hOrbit j)
  rw [hsymbol] at hsingle
  have hApos : ∀ i, 0 < A i := fun i => (Real.exp_pos _).trans_le (hA i)
  have hrescaled := ControlledSymbolFactorization.rescale D.filtration D.basis w hF hsingle
    (fun i => by exact_mod_cast hlengths j i) hApos hp (hrelative j)
  exact ControlledSymbolFactorization.mono D.filtration D.basis w hF hrescaled (by linarith) hApos

end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieFiltration VectorPolynomial
open scoped TensorProduct BigOperators

theorem exists_lattice_normalized_niltest_factorization (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ J L : Type*} [Fintype σ] [DecidableEq σ] [Fintype J]
      [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) (w : Fin d → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
      (T0 : D.Niltest (fun _ : σ => 1)) (T : J → D.Niltest (fun _ : σ => 1))
      (_hOrbit : ∀ j, (T j).orbit = T0.orbit) (eta : J → L →ₗ[ℚ] ℚ)
      (p : ℝ), 0 ≤ p → D.GeometryComplexityLE p →
      (Fintype.card σ : ℝ) ≤ p → (Fintype.card J : ℝ) ≤ p →
      (∀ j, (T j).ComplexityLE p) →
      (∀ j i, rationalLogHeight (eta j (D.basis i)) ≤ p) →
      (∀ j z, z ∈ D.filtration.realification.subgroup s → ∀ x,
        (T j).observable (z • x) =
          CircleFourier.character ((realifyFunctional (eta j) z.coord : ℝ) : CircleFourier.Circle) *
            (T j).observable x) →
      ∀ (origin : J → σ → ℤ) (lengths : J → σ → ℕ), (∀ j i, 0 < lengths j i) →
      (∀ j, Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox (origin j) (lengths j), (T j).eval x‖) →
      ∀ A : σ → ℝ, (∀ i, Real.exp ((p + C) ^ C) ≤ A i) →
      (∀ j i, Real.exp (-p) * A i ≤ lengths j i) →
      let g : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group :=
        ⟨⟨T0.orbit.log, T0.orbit.property⟩⟩
      ∃ (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
        (v : Fin d → D.filtration.AssociatedGraded) (m : ℕ) (κ : D.RealGroup)
        (E b R : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group),
        Submodule.span ℚ (Set.range v) = W.toSubmodule ∧
        BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis w hF) w W.toSubmodule ∧
        (∀ i k, rationalLogHeight ((D.filtration.associatedGradedBasis D.basis w hF).repr (v i) k) ≤
          (p + C) ^ C) ∧
        (∀ j x, x ∈ D.filtration.realGradedRefiltrationLayer W s → realifyFunctional (eta j) x = 0) ∧
        0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ κ ∈ D.realLattice ∧
        E * b * R * D.filtration.realification.adaptedConstantGroupHom (fun _ => 1) κ = g ∧
        (∀ α i, |(D.basis.baseChange ℝ).repr
          (coefficients (E.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α) i| ≤
            Real.exp ((p + C) ^ C) / monomialScale A α) ∧
        ((fun z : (σ →₀ ℕ) × Fin d => (D.basis.baseChange ℝ).repr
          (coefficients (R.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) z.1) z.2) ∈ realDenominatorGrid m) ∧
        coefficients (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 ∧
        coefficients (R.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 ∧
        (∀ α, coefficients (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α ∈
          D.filtration.realGradedRefiltrationLayer W (Finsupp.weight (fun _ => 1) α)) ∧
        (∀ t : σ → ℝ, eval₂ t (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) ∈
          realificationLieSubalgebra (D.filtration.gradedRefiltrationSubalgebra W)) := by
  obtain ⟨c, hc, hfamily⟩ := exists_niltest_family_step_drop s hs
  obtain ⟨k, _, hnormalize⟩ := exists_lattice_normalized_refiltered_factorization s
  let Q : Polynomial ℕ := (Polynomial.X + Polynomial.C c) ^ c
  let P : Polynomial ℕ := Q + (Q + Polynomial.C k) ^ k
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro σ J L _ _ _ _ _ d _ _ _ _ D w hF T0 T hOrbit eta p hp hD hσ hJ hT hη hvert
    origin lengths hlengths hbias A hA hrelative
  let q := (p + c) ^ c
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := by
    have hc1 : 1 ≤ c := by omega
    have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
    have hpbase : 1 ≤ p + c := by linarith
    exact (le_add_of_nonneg_right (Nat.cast_nonneg c)).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hpbase hc1)
  have hbound : q + (q + k) ^ k ≤ (p + C) ^ C := by
    simpa [P, Q, q, Polynomial.eval₂_pow] using hbudget p hp
  have hk0 : 0 ≤ (q + k) ^ k := by positivity
  have hqC : q ≤ (p + C) ^ C := by linarith
  have hkC : (q + k) ^ k ≤ (p + C) ^ C := by linarith
  let g : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group :=
    ⟨⟨T0.orbit.log, T0.orbit.property⟩⟩
  have hfactor : ∀ j, D.filtration.ControlledSymbolFactorization D.basis w hF (eta j) A
      (D.filtration.realPolynomialSymbolHom D.basis w hF (fun _ => 1) g) q :=
    hfamily D w hF T0 T hOrbit eta p hp hσ hT hη hvert origin lengths hlengths hbias A
      (fun i => (Real.exp_le_exp.mpr hqC).trans (hA i)) hrelative
  obtain ⟨W, v, m, κ, E, b, R, hv, hW, hheight, hfreq, hm, hmp, hκ, hebr,
      hE, hR, hb0, hR0, hcoeff, hvalues⟩ :=
    hnormalize D w hF eta q hq (RationalFilteredNilmanifold.GeometryComplexityLE.mono D hD hpq)
      (hσ.trans hpq) (hJ.trans hpq) A
      (fun i => (Real.exp_le_exp.mpr hkC).trans (hA i)) g hfactor
  refine ⟨W, v, m, κ, E, b, R, hv, hW, (fun i j => (hheight i j).trans hkC), hfreq,
    hm, hmp.trans (Real.exp_le_exp.mpr hkC), hκ, hebr, ?_, hR, hb0, hR0, hcoeff, hvalues⟩
  intro α i
  exact (hE α i).trans (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hkC)
    (monomialScale_pos A (fun i => (Real.exp_pos _).trans_le (hA i)) α).le)

end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieFiltration VectorPolynomial
open scoped TensorProduct BigOperators

theorem exists_simultaneous_niltest_factorization (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ J L : Type*} [Fintype σ] [DecidableEq σ] [Fintype J]
      [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) (w : Fin d → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
      (T0 : D.Niltest (fun _ : σ => 1)) (T : J → D.Niltest (fun _ : σ => 1))
      (_hOrbit : ∀ j, (T j).orbit = T0.orbit) (eta : J → L →ₗ[ℚ] ℚ)
      (p : ℝ), 0 ≤ p → D.GeometryComplexityLE p →
      (Fintype.card σ : ℝ) ≤ p → (Fintype.card J : ℝ) ≤ p →
      (∀ j, (T j).ComplexityLE p) →
      (∀ j i, rationalLogHeight (eta j (D.basis i)) ≤ p) →
      (∀ j z, z ∈ D.filtration.realification.subgroup s → ∀ x,
        (T j).observable (z • x) =
          CircleFourier.character ((realifyFunctional (eta j) z.coord : ℝ) : CircleFourier.Circle) *
            (T j).observable x) →
      ∀ (origin : J → σ → ℤ) (lengths : J → σ → ℕ), (∀ j i, 0 < lengths j i) →
      (∀ j, Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox (origin j) (lengths j), (T j).eval x‖) →
      ∀ A : σ → ℝ, (∀ i, Real.exp ((p + C) ^ C) ≤ A i) →
      (∀ j i, Real.exp (-p) * A i ≤ lengths j i) →
      let g : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group :=
        ⟨⟨T0.orbit.log, T0.orbit.property⟩⟩
      ∃ (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
        (v : Fin d → D.filtration.AssociatedGraded) (m : ℕ)
        (e₀ p₀ r₀ : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group),
        Submodule.span ℚ (Set.range v) = W.toSubmodule ∧
        BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis w hF) w W.toSubmodule ∧
        (∀ i k, rationalLogHeight ((D.filtration.associatedGradedBasis D.basis w hF).repr (v i) k) ≤
          (p + C) ^ C) ∧
        (∀ j x, x ∈ D.filtration.realGradedRefiltrationLayer W s → realifyFunctional (eta j) x = 0) ∧
        0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ e₀ * p₀ * r₀ = g ∧
        (∀ t : σ → ℝ, eval₂ t (D.filtration.realGradedSymbolPolynomial D.basis w hF (fun _ => 1)
          (D.filtration.realPolynomialSymbolHom D.basis w hF (fun _ => 1) p₀).coord) ∈ realificationLieSubalgebra W) ∧
        (∀ α i, |(D.basis.baseChange ℝ).repr
          (coefficients (e₀.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α) i| ≤
            Real.exp ((p + C) ^ C) / monomialScale A α) ∧
        ((fun z : (σ →₀ ℕ) × Fin d => (D.basis.baseChange ℝ).repr
          (coefficients (r₀.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) z.1) z.2) ∈ realDenominatorGrid m) ∧
        coefficients (e₀.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 ∧
        coefficients (r₀.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 ∧
        coefficients (p₀.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 =
          coefficients (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 ∧
        (coefficients (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 →
          ∀ t : σ → ℝ, eval₂ t (p₀.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) ∈
            realificationLieSubalgebra (D.filtration.gradedRefiltrationSubalgebra W)) := by
  obtain ⟨c, hc, hfamily⟩ := exists_niltest_family_step_drop s hs
  obtain ⟨k, _, hcommon⟩ := exists_common_refiltered_factorization s
  let Q : Polynomial ℕ := (Polynomial.X + Polynomial.C c) ^ c
  let H : Polynomial ℕ := ((Q + 2) ^ 2 + 2) ^ 63 + 1
  let P : Polynomial ℕ := (Q + 2) ^ k + H + Q
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro σ J L _ _ _ _ _ d _ _ _ _ D w hF T0 T hOrbit eta p hp hD hσ hJ hT hη hvert
    origin lengths hlengths hbias A hA hrelative
  let q := (p + c) ^ c
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := by
    have hc1 : 1 ≤ c := by omega
    have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
    have hpbase : 1 ≤ p + c := by linarith
    exact (le_add_of_nonneg_right (Nat.cast_nonneg c)).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hpbase hc1)
  have hbound : (q + 2) ^ k + (((q + 2) ^ 2 + 2) ^ 63 + 1) + q ≤ (p + C) ^ C := by
    simpa [P, H, Q, q, Polynomial.eval₂_pow] using hbudget p hp
  have hf0 : 0 ≤ (q + 2) ^ k := by positivity
  have hi0 : 0 ≤ ((q + 2) ^ 2 + 2) ^ 63 + 1 := by positivity
  have hqC : q ≤ (p + C) ^ C := by linarith
  have hfC : (q + 2) ^ k ≤ (p + C) ^ C := by linarith
  have hiC : ((q + 2) ^ 2 + 2) ^ 63 + 1 ≤ (p + C) ^ C := by linarith
  let g : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group :=
    ⟨⟨T0.orbit.log, T0.orbit.property⟩⟩
  have hfactor : ∀ j, D.filtration.ControlledSymbolFactorization D.basis w hF (eta j) A
      (D.filtration.realPolynomialSymbolHom D.basis w hF (fun _ => 1) g) q :=
    hfamily D w hF T0 T hOrbit eta p hp hσ hT hη hvert origin lengths hlengths hbias A
      (fun i => (Real.exp_le_exp.mpr hqC).trans (hA i)) hrelative
  have hresult :=
    hcommon D.filtration D.basis w hF eta q hq
      (by simpa only [Fintype.card_fin] using hD.1.trans hpq) (hσ.trans hpq) (hJ.trans hpq)
      (fun i j l => (hD.2.2.1 i j l).trans hpq) A
      (fun i => (Real.exp_le_exp.mpr hfC).trans (hA i)) g hfactor
  obtain ⟨W, v, m, e₀, p₀, r₀, hv, hW, hheight, hfreq, hm, hmp, hepr,
      hmid, he, hr, he0, hr0, hp0, hvalues⟩ := hresult
  let e := Fintype.equivFin (Fin d)
  have hrange : Set.range (fun i => v (e i)) = Set.range v := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e i, rfl⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := e.surjective i
      exact ⟨j, congrArg v hj⟩
  have hv' : Submodule.span ℚ (Set.range (fun i => v (e i))) = W.toSubmodule := by
    rw [hrange]
    exact hv
  refine ⟨W, (fun i => v (e i)), m, e₀, p₀, r₀, hv', hW, ?_, hfreq, hm,
    hmp.trans (Real.exp_le_exp.mpr hfC), hepr, hmid, ?_, hr, he0, hr0, hp0, hvalues⟩
  · intro i j
    exact (hheight (e i) j).trans hiC
  · intro α i
    exact (he α i).trans (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hfC)
      (monomialScale_pos A (fun i => (Real.exp_pos _).trans_le (hA i)) α).le)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AllocatedFixedDensityProjection
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem trimmedSpatialWidths_antitone_budget {K X : Type*} {W W' τ : ℝ}
    (hW : 0 ≤ W) (hWW' : W ≤ W') (hτ : 0 ≤ τ) (N : X → ℕ)
    (z : Option K × X) :
    trimmedSpatialWidths W' τ N z ≤ trimmedSpatialWidths W τ N z := by
  rcases z with ⟨k, i⟩
  cases k with
  | none => exact le_rfl
  | some k =>
    dsimp only [trimmedSpatialWidths, centeredSpatialWidths]
    gcongr

theorem spatialWidthFraction_le_allocated_width {K X : Type*} {P W τ : ℝ}
    (hP : 0 ≤ P) (hW : 0 ≤ W) (hWP : W ≤ Real.exp P) (hτ : 0 ≤ τ)
    (N : X → ℕ) (z : Option K × X) :
    spatialWidthFraction P τ * (N z.2 : ℝ) ≤ trimmedSpatialWidths W τ N z := by
  exact (spatialWidthFraction_le_trimmed_width P hτ N z).trans
    (trimmedSpatialWidths_antitone_budget hW
      (hWP.trans (Real.exp_le_exp.mpr (by linarith))) hτ N z)

namespace VectorPolynomial

open BooleanCubeKernel

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable (c : LayerSamplerVariables G I n B → ℤ)

theorem allocatedPhysicalRootBudget_constant_le (k : LayerSamplerVariables G I n B) :
    |(c k : ℝ)| ≤ allocatedPhysicalRootBudget B U basis S c := by
  classical
  apply (Finset.single_le_sum (fun k _ => abs_nonneg (c k : ℝ)) (Finset.mem_univ k)).trans
  exact le_add_of_nonneg_right (by positivity)

theorem allocatedPhysicalCube_site_le_exp {q : ℕ}
    (x : G → IntegerScalarCubeBox (Fin q) S.value)
    (y : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin q)
      (allocatedPrincipalSides B U basis S))
    {P : ℝ} (hroot : allocatedPhysicalRootBudget B U basis S c ≤ Real.exp P)
    (hL : (S.value : ℝ) ≤ Real.exp P) (s : Finset (Fin q)) (k : LayerSamplerVariables G I n B) :
    |((affineSite (allocatedPhysicalCubeRoot B U basis S c x y)
      (allocatedPhysicalCubeDirections B U basis S x y) s (some k) : ℤ) : ℝ)| ≤
      Real.exp (P + (q + 2 : ℕ)) := by
  have hs : (s.card : ℝ) ≤ q := by
    exact_mod_cast (show s.card ≤ q from by simpa only [Fintype.card_fin] using s.card_le_univ)
  have hd (i) : |(allocatedPhysicalCubeDirections B U basis S x y i k : ℝ)| ≤ Real.exp P :=
    (allocatedPhysicalCube_directions_bound B U basis S x y i k).trans hL
  have hr : |(allocatedPhysicalCubeRoot B U basis S c x y k : ℝ)| ≤ Real.exp P :=
    (allocatedPhysicalCube_root_budget B U basis S c x y k).trans hroot
  have hsum : |∑ i ∈ s, (allocatedPhysicalCubeDirections B U basis S x y i k : ℝ)| ≤
      (q : ℝ) * Real.exp P := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _i ∈ s, Real.exp P := Finset.sum_le_sum (fun i _ => hd i)
      _ = (s.card : ℝ) * Real.exp P := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hs (Real.exp_nonneg P)
  calc
    _ ≤ Real.exp P + (q : ℝ) * Real.exp P := by
      simp only [affineSite, Int.cast_add, Int.cast_sum]
      exact (abs_add_le _ _).trans (add_le_add hr hsum)
    _ ≤ Real.exp ((q : ℝ) + 2) * Real.exp P := by
      have hq : (q : ℝ) + 1 ≤ Real.exp ((q : ℝ) + 2) := by
        linarith [Real.add_one_le_exp ((q : ℝ) + 2)]
      nlinarith [Real.exp_pos P]
    _ = _ := by rw [← Real.exp_add]; congr 1; push_cast; ring

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Polynomial
open scoped BigOperators

theorem exists_allocated_fixed_density_projection (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {G : Type*} [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
    (c : LayerSamplerVariables G I n B → ℤ) (x : G → IntegerScalarCubeBox (Fin q) S.value)
    {P W : ℝ} (_hP : 0 ≤ P) (_hG : (Fintype.card G : ℝ) ≤ P) (_hW : 0 ≤ W)
    (_hbudget : allocatedPhysicalRootBudget B U basis S c ≤ W)
    (_hWP : W ≤ Real.exp P) (_hL : (S.value : ℝ) ≤ Real.exp P)
    {M : ℕ} (_hperiod : HasBoundedScalarPeriod (scalarCubeDifferenceMatrix x).mulVecLin.range M),
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ Real.exp ((P + A) ^ A) ∧
    ∀ (y : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin q) (allocatedPrincipalSides B U basis S))
    {X : Type*} [Fintype X] [DecidableEq X]
    (_hX : (Fintype.card X : ℝ) ≤ P)
    (_hdim : (Fintype.card (Option (LayerSamplerVariables G I n B) × X) : ℝ) ≤ P)
    {F : Type*} [Fintype F]
    (frequency : F → ∀ j, (LayerSamplerVariables G I n B →₀ ℕ) → J j → ℤ)
    (_hfrequency : ∀ a j d, d.degree ≤ j.val + 1 → ∀ t, |(frequency a j d t : ℝ)| ≤ Real.exp P),
    ∃ b : F → ∀ j, Matrix (Finset (Fin q)) (J j) ℤ,
      (∀ a j s t, |(b a j s t : ℝ)| ≤ Real.exp ((P + A) ^ A)) ∧
    ∀ (coeff : F → ℂ) (_hcoeff : (∑ a, ‖coeff a‖) ≤ Real.exp P)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j) (base : X → ℤ)
    (stride : X → ℕ) (_hs : ∀ d, 0 < stride d) (_hsP : ∀ d, (stride d : ℝ) ≤ Real.exp P)
    {τ δ : ℝ} (_hτ : 0 < τ) (_hτP : τ⁻¹ ≤ Real.exp P)
    (_hδ : 0 < δ) (_hδP : δ⁻¹ ≤ Real.exp P)
    (N : X → ℕ) (_hsize : ∀ d, Real.exp ((P + A) ^ A) ≤ (N d : ℝ))
    {rank : ℝ} (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun d => (N d : ℝ)) rank (U j) (p j))
    (_hRank : Real.exp ((P + A) ^ A) ≤ rank)
    (test : Finset (Fin q) → (X → ℝ) → ℂ) (_htest : ∀ s v, ‖test s v‖ ≤ 1)
    (T : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)) (_hT : T.Nonempty)
    (density : CoefficientTorus (K := LayerSamplerVariables G I n B) U → ℝ)
    {η : ℝ} (_hη : 0 ≤ η)
    (_happrox : ∀ v, ‖(density v : ℂ) - coefficientTorusFourierSum U frequency coeff v‖ ≤ η),
    let V := trimmedSpatialWidths (K := LayerSamplerVariables G I n B) W τ N
    let root := allocatedPhysicalCubeRoot B U basis S c x y
    let dirs := allocatedPhysicalCubeDirections B U basis S x y
    let pa := fun j => translate (fun d => (base d : ℝ)) (p j)
    let hma := fun j => coefficients_translate_mem (U j) (fun d => (base d : ℝ)) (p j) (hm j)
    ∃ (hV : ∀ z, 0 < V z) (hZ : 0 < ∑' z, selectedResidueSmoothWeight stride T V z),
      ‖(∑' z, ((selectedResidueSmoothPMF stride T V hV hZ z).toReal : ℂ) *
        (physicalCubeSiteTest test (physicalCubeRootDifferences root dirs base z) *
          (density (affineSampleCoefficientTorus U pa hma (fun k d => (z (k, d) : ℝ))) : ℂ))) -
        ∑' z, ((selectedResidueSmoothPMF stride T V hV hZ z).toReal : ℂ) *
          physicalCubeCoveredTest U root dirs D p hm frequency b coeff test
            (physicalCubeRootDifferences root dirs base z)‖ ≤ η + δ := by
  obtain ⟨A₀, _, hprojection⟩ := exists_fixed_kernel_density_projection m q
  obtain ⟨A, hA, hbudget⟩ := exists_natPolynomial_eval_budget ((4 * X + C (q + 130 + A₀)) ^ A₀)
  refine ⟨A, hA, ?_⟩
  intro G _ I _ n B _ J _ U basis R σ S c x P W hP hG hW hroot hWP hL M hperiod
  let Q := spatialSamplingBudget P + (q + 2 : ℕ)
  have hPQ : P ≤ Q := by
    dsimp [Q, spatialSamplingBudget]
    linarith [Nat.cast_nonneg (α := ℝ) (q + 2)]
  have hQ : 0 ≤ Q := hP.trans hPQ
  have hsiteQ : P + (q + 2 : ℕ) ≤ Q := by dsimp [Q, spatialSamplingBudget]; linarith
  have hcost : (Q + A₀) ^ A₀ ≤ (P + A) ^ A := by
    calc
      _ = (4 * P + (q + 130 + A₀ : ℕ)) ^ A₀ := by
        congr 1
        dsimp [Q, spatialSamplingBudget]
        push_cast
        ring
      _ ≤ _ := by simpa [Polynomial.eval₂_pow] using hbudget P hP
  have hExp := Real.exp_le_exp.mpr hPQ
  obtain ⟨a, ha, _, hperiod⟩ := hperiod
  obtain ⟨D, hD, hDP, hrows⟩ := hprojection (fun g => c (.inl g) + (x g none : ℤ))
    (fun i g => (x g (some i) : ℤ)) (a : ℤ) (by exact_mod_cast ha.ne') hperiod
    hQ (hG.trans hPQ) (fun s g =>
      (kernelCubeBox_site_le_exp (fun g => c (.inl g)) x
        (fun g => (allocatedPhysicalRootBudget_constant_le B U basis S c (.inl g)).trans (hroot.trans hWP))
        hL s g).trans (Real.exp_le_exp.mpr hsiteQ))
  refine ⟨D, hD, hDP.trans (Real.exp_le_exp.mpr hcost), ?_⟩
  intro y X _ _ hX hdim F _ frequency hfrequency
  obtain ⟨b, hb, hproj⟩ := hrows (hX.trans hPQ) (hdim.trans hPQ) U
    (allocatedPhysicalCubeRoot B U basis S c x y) (allocatedPhysicalCubeDirections B U basis S x y)
    Sum.inl (fun _ => rfl) (fun _ _ => rfl)
    (Real.exp_nonneg Q) (Real.exp_nonneg Q) le_rfl le_rfl
    (fun s k => (allocatedPhysicalCube_site_le_exp B U basis S c x y (hroot.trans hWP) hL s k).trans
      (Real.exp_le_exp.mpr hsiteQ)) frequency (fun a j d hd t => (hfrequency a j d hd t).trans hExp)
  refine ⟨b, fun a j s t => (hb a j s t).trans (Real.exp_le_exp.mpr hcost), ?_⟩
  intro coeff hcoeff p hp hm base stride hs hsP τ δ hτ hτP hδ hδP N hsize rank hrank hRank
    test htest T hT density η hη happrox
  have hN (d) : 0 < N d := by exact_mod_cast (Real.exp_pos _).trans_le (hsize d)
  have hV := trimmedSpatialWidths_pos (K := LayerSamplerVariables G I n B) hW hτ N hN
  have hρP : 1 / spatialWidthFraction P τ ≤ Real.exp Q :=
    (spatialWidthFraction_inv_le hP hτ hτP).trans
      (Real.exp_le_exp.mpr (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  obtain ⟨hZ, he⟩ := hproj coeff (Real.exp_nonneg Q) le_rfl (hcoeff.trans hExp)
    p hp hm base stride hs (Real.exp_nonneg Q) le_rfl (spatialWidthFraction_pos P hτ) hδ
    hρP (by simpa only [one_div] using hδP.trans hExp) (fun d => (hsP d).trans hExp)
    (fun d => (N d : ℝ)) (fun d => (Real.exp_le_exp.mpr hcost).trans (hsize d)) hrank
    ((Real.exp_le_exp.mpr hcost).trans hRank) test htest T hT
    (trimmedSpatialWidths W τ N) hV (spatialWidthFraction_le_allocated_width hP hW hWP hτ.le N)
    density hη happrox
  exact ⟨hV, hZ, he⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.BufferedActiveIdealSiteSupport
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal Classical

theorem exists_supported_buffered_active_ideal_site_approximation
    {D G Z α U : Type*} [Fintype D] [Fintype G] [Fintype α] [DecidableEq α]
    [PseudoMetricSpace U] {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
    (h : D → ℕ) (P : D → Prop) [DecidablePred P]
    (sets : ∀ d : {d // ¬P d}, O d.val → Finset α)
    (δ : ℝ≥0) (hδ : 0 < δ)
    {R ε p : ℝ} (hR : 0 < R) (hε : 0 < ε) (hp : 0 ≤ p)
    (hRp : R ≤ Real.exp p) (hεp : ε⁻¹ ≤ Real.exp p) (hδp : (δ : ℝ)⁻¹ ≤ Real.exp p)
    (y : Finset α → U → D → ℝ) (χ : Finset α → U → ℂ) {L C : ℝ≥0}
    (hy : ∀ s, LipschitzWith L (y s)) (hχ : ∀ s, LipschitzWith C (χ s))
    (hχ1 : ∀ s u, ‖χ s u‖ ≤ 1) (hsupport : ∀ s u, χ s u ≠ 0 → ∀ d, |y s u d| ≤ R) :
    let Q := idealSiteLogBudget (Fintype.card (Σ d, O d)) (Fintype.card α) p
    ∃ n : ℕ, (n : ℝ) ≤ Real.exp (4 * Q + 8) ∧
      ∃ (a : (Finset α × D → Fin n) → ℂ) (f : (Finset α × D → Fin n) → Finset α → U → ℂ),
        (∑ k, ‖a k‖) ≤ Real.exp ((Fintype.card (Finset α) * Fintype.card D : ℕ) * (4 * Q + 8) + Q) ∧
        (∀ k s u, ‖f k s u‖ ≤ 1) ∧
        (∀ k s, LipschitzWith (⟨Real.exp (Fintype.card D + 6 * Q + 12), Real.exp_nonneg _⟩ * L + C) (f k s)) ∧
        (∀ k s u, χ s u = 0 → f k s u = 0) ∧
        ∀ u : Finset α → U,
          ‖(∏ s, χ s (u s)) * (activeAveragedProfileIdeal (G := G) (B := B) Z h P sets δ
              (booleanSiteJets sets (fun s d => y s (u s) d.val)) : ℂ) -
            ∑ k, a k * ∏ s, f k s (u s)‖ ≤ ε := by
  obtain ⟨n, hn, a, f, ha, hf, hLip, herr⟩ :=
    exists_active_ideal_site_approximation (G := G) (Z := Z) (B := B) h P sets δ hδ hR hε hp hRp hεp hδp
  dsimp only
  refine ⟨n, hn, a, bufferedSiteFactor y χ f, ha, ?_, ?_, ?_, ?_⟩
  · exact bufferedSiteFactor_bound y χ f hχ1 hf
  · exact bufferedSiteFactor_lipschitz y χ f hy hχ hLip hχ1 hf
  · intro k s u hu
    simp only [bufferedSiteFactor, hu, zero_mul]
  · intro u
    exact bufferedSiteExpansion_error y χ
      (activeAveragedIdealSiteFunction (G := G) (Z := Z) (B := B) h P sets δ)
      a f hε.le hχ1 hsupport herr u

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.IdealSiteEnvelopeBudget
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def idealSiteEnvelopeRadius (α : Type*) [Fintype α] (degree : ℕ) : ℝ :=
  (2 : ℝ) ^ Fintype.card α * (2 * idealSiteBoxRadius α degree)

theorem idealSiteEnvelopeRadius_pos (α : Type*) [Fintype α] (degree : ℕ) :
    0 < idealSiteEnvelopeRadius α degree := by
  have h := idealSiteBoxRadius_pos α degree
  unfold idealSiteEnvelopeRadius
  positivity

theorem idealSiteEnvelopeRadius_le_exp (α : Type*) [Fintype α] (degree : ℕ) :
    idealSiteEnvelopeRadius α degree ≤
      Real.exp (((degree : ℝ) + 3) * Fintype.card α + 3) := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hp : (2 : ℝ) ^ Fintype.card α ≤ Real.exp (Fintype.card α : ℝ) := by
    calc
      _ ≤ (Real.exp 1) ^ Fintype.card α := pow_le_pow_left₀ (by norm_num) htwo _
      _ = _ := by rw [← Real.exp_nat_mul]; simp only [mul_one]
  unfold idealSiteEnvelopeRadius
  calc
    _ ≤ Real.exp (Fintype.card α : ℝ) *
        Real.exp (((degree : ℝ) + 2) * Fintype.card α + 3) :=
      mul_le_mul hp (idealSiteBoxRadius_buffer_le_exp α degree)
        (mul_nonneg (by norm_num) (idealSiteBoxRadius_pos α degree).le) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem idealSiteEnvelopeRadius_volume_le_exp (α : Type*) [Fintype α] (degree N : ℕ) :
    (2 * idealSiteEnvelopeRadius α degree + 1) ^ N ≤
      Real.exp ((N : ℝ) * (((degree : ℝ) + 3) * Fintype.card α + 5)) := by
  let L : ℝ := ((degree : ℝ) + 3) * Fintype.card α + 3
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hT : idealSiteEnvelopeRadius α degree ≤ Real.exp L := idealSiteEnvelopeRadius_le_exp α degree
  have hunit : 1 ≤ Real.exp L := Real.one_le_exp_iff.mpr hL
  have hthree : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hbase : 2 * idealSiteEnvelopeRadius α degree + 1 ≤ Real.exp (L + 2) := by
    calc
      _ ≤ 3 * Real.exp L := by linarith
      _ ≤ Real.exp 2 * Real.exp L := mul_le_mul_of_nonneg_right hthree (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, add_comm]
  calc
    _ ≤ (Real.exp (L + 2)) ^ N :=
      pow_le_pow_left₀ (by linarith [idealSiteEnvelopeRadius_pos α degree]) hbase N
    _ = _ := by
      rw [← Real.exp_nat_mul]
      congr 1
      dsimp only [L]
      ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PhysicalIdealCapBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal

theorem physicalActiveProfileIdeal_exp_bound
    {D G α : Type*} [Fintype D] [Fintype G] [Fintype α] [DecidableEq α]
    (Z : Type*) {B : D → Type*} [∀ d, Fintype (B d)] (h : D → ℕ)
    (P : D → Prop) [DecidablePred P]
    {O : {d // ¬P d} → Type*} [∀ d, Fintype (O d)] (sets : ∀ d, O d → Finset α)
    (R : D → ℝ) (hR : ∀ d, 0 < R d)
    {N p e : ℝ} (hp : 0 ≤ p) (he : 0 ≤ e)
    (hcard : (Fintype.card (Σ d, O d) : ℝ) ≤ N)
    (hRi : ∀ d, (R d)⁻¹ ≤ Real.exp p)
    (δ : ℝ≥0) (hδ : 0 < δ) (hδe : (δ : ℝ)⁻¹ ≤ Real.exp e)
    (v : (Σ d, O d) → ℝ) :
    |physicalActiveProfileIdeal (G := G) (B := B) Z h P sets R hR δ v| ≤
      Real.exp (N * (p + e)) := by
  have hprod0 : 0 ≤ (∏ q : Σ d, O d, R q.1.val)⁻¹ :=
    inv_nonneg.mpr (Finset.prod_nonneg (fun q _ => (hR q.1.val).le))
  have hprod : (∏ q : Σ d, O d, R q.1.val)⁻¹ ≤ Real.exp (N * p) := by
    calc
      _ = ‖(∏ q : Σ d, O d, R q.1.val)⁻¹‖ := (Real.norm_of_nonneg hprod0).symm
      _ ≤ Real.exp ((Fintype.card (Σ d, O d) : ℝ) * p) :=
        inverseProduct_norm_le_exp (fun q : Σ d, O d => R q.1.val)
          (fun q => (hR q.1.val).le) (fun q => hRi q.1.val)
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcard hp)
  have hnoise : ((δ⁻¹ ^ Fintype.card (Σ d, O d) : ℝ≥0) : ℝ) ≤ Real.exp (N * e) := by
    simp only [NNReal.coe_pow, NNReal.coe_inv]
    calc
      _ ≤ (Real.exp e) ^ Fintype.card (Σ d, O d) :=
        pow_le_pow_left₀ (inv_nonneg.mpr δ.coe_nonneg) hδe _
      _ = Real.exp ((Fintype.card (Σ d, O d) : ℝ) * e) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcard he)
  calc
    _ ≤ _ := physicalActiveProfileIdeal_bound Z h P sets R hR δ hδ v
    _ ≤ Real.exp (N * p) * Real.exp (N * e) :=
      mul_le_mul hprod hnoise (by positivity) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.PhysicalActiveProfileRelativeSupport
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal BigOperators

variable {D G α : Type*} [Fintype D] [Fintype G] [Fintype α] [DecidableEq α]
  (Z : Type*) [Fintype Z] {B : D → Type*} [∀ d, Fintype (B d)] (h : D → ℕ)
  (P : D → Prop) [DecidablePred P]
  {O : {d // ¬P d} → Type*} [∀ d, Fintype (O d)] (sets : ∀ d, O d → Finset α)
  (R : D → ℝ) (hR : ∀ d, 0 < R d)

theorem physicalActiveProfileIdeal_normalized_support {degree : ℕ}
    (hdegree : ∀ d, h d ≤ degree) (δ : ℝ≥0) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (v : (Σ d, O d) → ℝ)
    (hv : physicalActiveProfileIdeal (G := G) (B := B) Z h P sets R hR δ v ≠ 0) :
    ‖fun o : Σ d, O d => v o / R o.1.val‖ ≤ partitionedIdealRadius α degree + 1 := by
  apply le_of_not_gt
  intro hlarge
  apply hv
  rw [physicalActiveProfileIdeal_eq,
    activeAveragedProfileIdeal_zero_outside Z h P sets hdegree δ hδ hδ1 _ hlarge,
    mul_zero]

theorem physicalActiveProfileIdeal_relative_support {degree : ℕ}
    (hdegree : ∀ d, h d ≤ degree) (δ : ℝ≥0) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (v : (Σ d, O d) → ℝ)
    (hv : physicalActiveProfileIdeal (G := G) (B := B) Z h P sets R hR δ v ≠ 0)
    (o : Σ d, O d) :
    |v o| ≤ (partitionedIdealRadius α degree + 1) * R o.1.val := by
  have hs := physicalActiveProfileIdeal_normalized_support Z h P sets R hR hdegree δ hδ hδ1 v hv
  have hc := (norm_le_pi_norm (fun q : Σ d, O d => v q / R q.1.val) o).trans hs
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (hR o.1.val)] at hc
  exact (div_le_iff₀ (hR o.1.val)).mp hc

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.PrincipalSupportedUnitBlockLaw
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem principalSupportedResidue_unit_block_law
    {D α : Type*} [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
    (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
    (h : D → ℕ) (L : PrincipalTupleIndex B h → ℕ) (hL : ∀ t, 0 < L t)
    (q : ℕ) (hq : 0 < q) (r : PrincipalTupleIndex B h → Option α → ZMod q)
    (a : D)
    (hsize : ∀ b v, (Fintype.card α + 1) * q ≤ L ⟨a, b, v⟩)
    (hcell : 0 < (principalTupleWeights (α := α) B h L hL).mass
      (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
    (rows : Finset (Finset α)) (shift : rows → ℤ) :
    let s := principalSupportedAxisSources B h L hL q hq r a hsize
    (FiniteProbabilityWeights.pi (fun b => FiniteProbabilityWeights.pi (fun v => (s b v).source))).toPMF.map
      (fun z => shift + ∑ b, fun t : rows => integerBooleanBlockJet (fun v k => (z b v k : ℤ)) t) =
      ((principalTupleWeights (α := α) B h L hL).condition
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)) hcell).toPMF.map
          (fun y => shift + ∑ b, fun t : rows => integerBooleanBlockJet
            (fun v k => (y ⟨a, b, v⟩ k : ℤ)) t) := by
  dsimp only
  let s := principalSupportedAxisSources B h L hL q hq r a hsize
  have houter :
      (FiniteProbabilityWeights.pi (fun b => FiniteProbabilityWeights.pi (fun v => (s b v).source))).toPMF =
        dependentProductPMF (fun b => (FiniteProbabilityWeights.pi (fun v => (s b v).source)).toPMF) :=
    FiniteProbabilityWeights.toPMF_pi _
  have hinner (b : B a) : (FiniteProbabilityWeights.pi (fun v => (s b v).source)).toPMF =
      dependentProductPMF (fun v => (s b v).source.toPMF) := FiniteProbabilityWeights.toPMF_pi _
  rw [houter]
  simp_rw [hinner]
  have hp := principalSupportedResidue_axis_marginal B h L hL q hq r a hsize hcell
  have hmap := congrArg (fun p => p.map (fun y => shift + ∑ b, fun t : rows =>
    integerBooleanBlockJet (fun v k => (y b v k : ℤ)) t)) hp
  simp only [PMF.map_comp, Function.comp_def] at hmap
  convert hmap.symm using 1
  congr 1

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedInactiveResidueScale
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (j : Fin m) (i : Fin (n j)) (q : ℕ) (hq : 0 < q)
variable (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hsize : ∀ (a : B ⟨j, Sum.inr i⟩) (v : Fin (j.val + 1)),
  (Fintype.card α + 1) * q ≤ allocatedPrincipalSides B U b S ⟨⟨j, Sum.inr i⟩, a, v⟩)

noncomputable def allocatedLocalResidueSources
    (a : B ⟨j, Sum.inr i⟩) (v : Fin (j.val + 1)) : NormalizedScalarCubeSource α :=
  principalSupportedAxisSources B (layerSamplerDegree I n)
    (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    q hq r ⟨j, Sum.inr i⟩ hsize a v

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
theorem allocatedLocalResidueSources_length (a : B ⟨j, Sum.inr i⟩) (v : Fin (j.val + 1)) :
    (allocatedLocalResidueSources B U b S j i q hq r hsize a v).length =
      integerAxisSideLength (j.val + 1) (basisAxisScale (b j) i) S.value
        (principalProfileSize (R j) (layerIntegerPrincipalSlots (G := G) B j i).card) := by
  rw [layerIntegerPrincipalSlots_card]
  rfl

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
theorem allocatedLocalResidueSources_primitive
    (a : B ⟨j, Sum.inr i⟩) (v : Fin (j.val + 1)) (A : ℝ≥0) :
    ScalarCubePrimitiveBudget (allocatedLocalResidueSources B U b S j i q hq r hsize a v)
      A (scalarCubePrimitiveEnvelope α A 1 0 q) :=
  principalSupportedAxisSources_primitive B (layerSamplerDegree I n)
    (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    q hq r ⟨j, Sum.inr i⟩ hsize a v A

variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
theorem allocatedInactivePrincipalPMF
    (hsmall : basisAxisScale (b j) i ≤ S.value ^ (j.val + 1)) (a : B ⟨j, Sum.inr i⟩) :
    allocatedLayerIntegerPMFs B U b hR hσ S j i
      (principalCoefficientSlot (G := G) (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ a) =
    PMF.pure (inactivePrincipalCoefficient (basisAxisScale (b j) i)
      (inactiveDenominator (principalProfileSize (R j) (layerIntegerPrincipalSlots (G := G) B j i).card))) := by
  have hmem : principalCoefficientSlot (G := G) (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ a ∈
      layerIntegerPrincipalSlots (G := G) B j i := (mem_principalCoefficientSlots _ _ _).mpr ⟨a, rfl⟩
  have hne : principalCoefficientSlot (G := G) (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ a ≠
      constantCoefficientSlot (LayerSamplerVariables G I n B) (j.val + 1) := by
    intro he
    exact (layerIntegerPrincipalSlots_not_constant B j i) (he ▸ hmem)
  simp only [allocatedLayerIntegerPMFs, allocatedProjectionPMFs,
    allocatedIntegerPolynomialCoordinatePMF, integerPolynomialCoordinatePMF]
  split_ifs with hc hp
  · exact False.elim (hne hc)
  · exact integerAxisPrincipalPMF_inactive (Nat.zero_lt_succ _)
      (basisAxisScale_pos (b j) i) S.positive (principalProfileSize_pos (hR j) _) (S.gap j i) hsmall
  · exact False.elim (hp hmem)

theorem allocatedInactiveResidueJetPMF_source
    (hsmall : basisAxisScale (b j) i ≤ S.value ^ (j.val + 1))
    (hlarge : 2 * inactiveDenominator
      (principalProfileSize (R j) (layerIntegerPrincipalSlots (G := G) B j i).card) ≤ basisAxisScale (b j) i)
    (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
    (rows : Finset (Finset α)) (shift : rows → ℤ) :
    let s := allocatedLocalResidueSources B U b S j i q hq r hsize
    (weightedCubeIntegerSource s).toPMF.map (weightedCubeIntegerJetSum s rows shift) =
      allocatedSupportedResidueJetPMF B U b hR hσ S q r hcell j i rows shift := by
  have hcoeff : (dependentProductPMF (fun a : B ⟨j, Sum.inr i⟩ =>
      allocatedLayerIntegerPMFs B U b hR hσ S j i
        (principalCoefficientSlot (G := G) (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ a))) =
      PMF.pure (fun _ : B ⟨j, Sum.inr i⟩ => (1 : ℤ)) := by
    ext c
    rw [dependentProductPMF_apply]
    simp_rw [allocatedInactivePrincipalPMF B U b S j i hR hσ hsmall, inactivePrincipal_large hlarge]
    by_cases hc : c = fun _ => (1 : ℤ)
    · subst c
      simp
    · obtain ⟨a, ha⟩ : ∃ a, c a ≠ 1 := by
        by_contra hn
        apply hc
        funext a
        exact not_not.mp (fun h => hn ⟨a, h⟩)
      rw [PMF.pure_apply_of_ne _ _ hc]
      exact Finset.prod_eq_zero (Finset.mem_univ a) (PMF.pure_apply_of_ne _ _ ha)
  unfold allocatedSupportedResidueJetPMF
  rw [hcoeff, PMF.pure_bind]
  simp only [one_mul]
  exact principalSupportedResidue_unit_block_law B (layerSamplerDegree I n)
    (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    q hq r ⟨j, Sum.inr i⟩ hsize hcell rows shift

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (j : Fin m) (i : Fin (n j)) (q : ℕ) (hq : 0 < q)
variable (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hsize : ∀ (a : B ⟨j, Sum.inr i⟩) (v : Fin (j.val + 1)),
  (Fintype.card α + 1) * q ≤ allocatedPrincipalSides B U b S ⟨⟨j, Sum.inr i⟩, a, v⟩)

local notation "height" => basisAxisScale (b j) i
local notation "degree" => Fin.val j + 1
local notation "denom" => inactiveDenominator
  (principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i)))
local notation "source" => allocatedLocalResidueSources B U b S j i q hq r hsize

theorem allocatedInactiveResidueSources_scale
    (hsmall : height ≤ S.value ^ degree) (hlarge : 2 * denom ≤ height) :
    (∀ a, (∏ v, ((source a v).length : ℝ)) ≤ height) ∧
    (∀ a, (height : ℝ) ≤ ((denom : ℝ) * 2 ^ degree) * ∏ v, ((source a v).length : ℝ)) ∧
    (∀ a v, (height : ℝ) ≤ ((denom : ℝ) * 2 ^ degree) * ((source a v).length : ℝ) ^ degree) := by
  let T := inactiveSideLength degree height denom
  have hlen (a : B ⟨j, Sum.inr i⟩) (v : Fin degree) : (source a v).length = T := by
    rw [allocatedLocalResidueSources_length]
    simp only [integerAxisSideLength, Nat.not_lt.mpr hsmall, ite_false, T]
  have hprod (a : B ⟨j, Sum.inr i⟩) : (∏ v, ((source a v).length : ℝ)) = (T : ℝ) ^ degree := by
    simp only [hlen, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hu : T ^ degree ≤ height :=
    (inactiveSideLength_power (Nat.zero_lt_succ _) hlarge).trans (Nat.div_le_self _ _)
  have hl : height ≤ denom * 2 ^ degree * T ^ degree :=
    (inactiveSideLength_lower_power (Nat.zero_lt_succ _) (inactiveDenominator_pos _) hlarge).le
  refine ⟨?_, ?_, ?_⟩
  · intro a
    rw [hprod]
    exact_mod_cast hu
  · intro a
    rw [hprod]
    exact_mod_cast hl
  · intro a v
    rw [hlen]
    exact_mod_cast hl

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.AllocatedInactiveGridSpectrum
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (j : Fin m) (i : Fin (n j)) (q : ℕ) (hq : 0 < q)
variable (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hsize : ∀ (a : B ⟨j, Sum.inr i⟩) (v : Fin (j.val + 1)),
  (Fintype.card α + 1) * q ≤ allocatedPrincipalSides B U b S ⟨⟨j, Sum.inr i⟩, a, v⟩)

local notation "height" => basisAxisScale (b j) i
local notation "degree" => Fin.val j + 1
local notation "denom" => inactiveDenominator
  (principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i)))
local notation "cost" => (denom : ℝ) * 2 ^ degree
local notation "source" => allocatedLocalResidueSources B U b S j i q hq r hsize
local notation "torus" => blockTorusFactor (Fintype.card α) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 1

theorem exists_allocated_inactive_grid_spectrum
    [Nonempty (B ⟨j, Sum.inr i⟩)]
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (hsmall : height ≤ S.value ^ degree) (hlarge : 2 * denom ≤ height)
    (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) (P ε : ℝ)
    (hP : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ degree)
    (hB : uniformSpectrumBlockCount j.val rows.card (degree * rows.card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩)) :
    letI : NeZero height := ⟨(basisAxisScale_pos (b j) i).ne'⟩
    let ζ := uniformBlockRetainedBias j.val rows.card (degree * rows.card) P
      ((torus : ℝ) * cost) (((torus : ℝ) * cost) ^ rows.card) ε
    ∃ F : Finset (rows → Fin (torus * height)),
      (F.card : ℝ) ≤ uniformSpectrumSizeConstant j.val rows.card (degree * rows.card) P
        ((torus : ℝ) * cost) (((torus : ℝ) * cost) ^ rows.card) /
          ε ^ max (majorArcSpectrumExponent j.val rows.card) (majorArcLengthExponent j.val * (degree * rows.card)) ∧
      (∑ k, ‖∏ a, weightedCubeGridCoefficient (source a) (torus * height) rows k‖) ≤
        uniformSpectrumAbsoluteCap j.val rows.card (degree * rows.card) P
          ((torus : ℝ) * cost) (((torus : ℝ) * cost) ^ rows.card) ∧
      (∀ k ∈ F, ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤
        uniformCharacterDenominatorBound j.val rows.card (degree * rows.card) P
          ((torus : ℝ) * cost) (((torus : ℝ) * cost) ^ rows.card) ζ ∧
        ∃ (a : rows → ℤ) (ξ : rows → ℝ),
          (∀ t, |ξ t| ≤ 2 * majorArcCoverConstant j.val rows.card P ((torus : ℝ) * cost) /
            ζ ^ majorArcCoverExponent j.val rows.card) ∧
          ∀ t, ((k t).val : ℝ) / (torus * height) = (a t : ℝ) / d + ξ t / height) ∧
      ∀ shift z : rows → ℤ,
        (∀ t, |(z t : ℝ) - shift t| ≤ blockJetScaleBound (Fintype.card α) degree
          (Fintype.card (B ⟨j, Sum.inr i⟩)) 1 * height) →
        ‖(((height : ℝ) ^ rows.card *
            (allocatedSupportedResidueJetPMF B U b hR hσ S q r hcell j i rows shift z).toReal : ℝ) : ℂ) -
          weightedCubeGridApproximation source height (torus * height) rows shift z F‖ ≤ ε := by
  let : NeZero height := ⟨(basisAxisScale_pos (b j) i).ne'⟩
  have hs (a : B ⟨j, Sum.inr i⟩) (v : Fin degree) : ScalarCubePrimitiveBudget (source a v) A P :=
    (allocatedLocalResidueSources_primitive B U b S j i q hq r hsize a v A).mono hP
  have hP1 : 1 ≤ P :=
    (hs (Classical.choice (inferInstance : Nonempty (B ⟨j, Sum.inr i⟩))) ⟨0, Nat.zero_lt_succ _⟩).one_le
  obtain ⟨hu, hl, hp⟩ := allocatedInactiveResidueSources_scale B U b S j i q hq r hsize hsmall hlarge
  obtain ⟨F, hcard, hcap, hchar, herr⟩ := weightedCube_integer_density_approximation (K := height)
    source A hA hP1 zero_le_one (by positivity) (by positivity) hε hε1 hs
    (fun a => by simpa only [one_mul] using hu a) hl degree hp rows hrows hB
  refine ⟨F, hcard, hcap, hchar, ?_⟩
  intro shift z hz
  have h := herr shift z hz
  rw [finiteImageMass_eq_toPMF,
    allocatedInactiveResidueJetPMF_source B U b S j i q hq r hsize hR hσ hsmall hlarge hcell rows shift] at h
  exact h

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AllocatedKernelSlowBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "budget" => allocatedPhysicalRootBudget B U basis S (fun _ => 0)

theorem allocatedKernelNormalizedSlope_nonneg :
    0 ≤ (S.value : ℝ) / (1 + budget) :=
  div_nonneg (Nat.cast_nonneg _) (by
    have h := allocatedPhysicalRootBudget_nonneg B U basis S (fun _ => 0)
    linarith)

theorem allocatedKernelSlowBudget_le_one :
    (Fintype.card G : ℝ) * (S.value : ℝ) / (1 + budget) ≤ 1 := by
  have hcard : Fintype.card G ≤ Fintype.card (LayerSamplerVariables G I n B) :=
    Fintype.card_le_of_injective (Sum.inl : G → LayerSamplerVariables G I n B) Sum.inl_injective
  have hc : (Fintype.card G : ℝ) ≤ Fintype.card (LayerSamplerVariables G I n B) :=
    Nat.cast_le.mpr hcard
  have hden : 0 < 1 + budget := by
    have h := allocatedPhysicalRootBudget_nonneg B U basis S (fun _ => 0)
    linarith
  apply (div_le_one hden).mpr
  rw [allocatedPhysicalRootBudget_zero]
  exact (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)).trans (le_add_of_nonneg_left zero_le_one)

theorem allocatedKernelSlowBudget_abs_le_one :
    (Fintype.card G : ℝ) * |(S.value : ℝ) / (1 + budget)| ≤ 1 := by
  rw [abs_of_nonneg (allocatedKernelNormalizedSlope_nonneg B U basis S), ← mul_div_assoc]
  exact allocatedKernelSlowBudget_le_one B U basis S

theorem allocatedKernelSlowBudget_abs_bounds :
    0 ≤ (Fintype.card G : ℝ) * |(S.value : ℝ) / (1 + budget)| ∧
      (Fintype.card G : ℝ) * |(S.value : ℝ) / (1 + budget)| ≤ 1 :=
  ⟨mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _), allocatedKernelSlowBudget_abs_le_one B U basis S⟩

theorem allocatedKernelSlowBudget_toNNReal_le_one :
    Real.toNNReal ((Fintype.card G : ℝ) * |(S.value : ℝ) / (1 + budget)|) ≤ 1 := by
  exact Real.toNNReal_le_one.mpr
    (allocatedKernelSlowBudget_abs_le_one B U basis S)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ForecastInactiveFiberLaw
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

variable {D α : Type*} [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
variable (B : D → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable (degree : D → ℕ)
variable (L : PrincipalTupleIndex B (fun a => degree a + 1) → ℕ) (hL : ∀ t, 0 < L t)
variable (q : ℕ) (hq : 0 < q)
variable (r : PrincipalTupleIndex B (fun a => degree a + 1) → Option α → ZMod q) (a : D)
variable (hsize : ∀ b v, (Fintype.card α + 1) * q ≤ L ⟨a, b, v⟩)
variable (hcell : 0 < (principalTupleWeights (α := α) B (fun a => degree a + 1) L hL).mass (Finset.univ.filter (fun y => principalResidueLabel q y = r)))

include hcell in

theorem forecastInactive_fiber_image
    (rows : Finset (Finset α)) (shift z : rows → ℤ) :
    (principalTupleWeights (α := α) B (fun a => degree a + 1) L hL).fiberMean (principalResidueLabel q) r
      (fun y => if (shift + ∑ b, fun t : rows => integerBooleanBlockJet
        (fun v k => (y ⟨a, b, v⟩ k : ℤ)) t) = z then 1 else 0) =
      (principalTupleWeights (α := α) B (fun a => degree a + 1) L hL).mass (Finset.univ.filter (fun y => principalResidueLabel q y = r)) * finiteImageMass (weightedCubeIntegerSource (principalSupportedAxisSources B (fun a => degree a + 1) L hL q hq r a hsize))
        (weightedCubeIntegerJetSum (principalSupportedAxisSources B (fun a => degree a + 1) L hL q hq r a hsize) rows shift) z := by
  rw [FiniteProbabilityWeights.fiberMean_eq_mass_mul_condition _ _ _ _ hcell]
  congr 1
  change finiteImageMass ((principalTupleWeights (α := α) B (fun a => degree a + 1) L hL).condition (Finset.univ.filter (fun y => principalResidueLabel q y = r)) hcell)
    (fun y => shift + ∑ b, fun t : rows => integerBooleanBlockJet
      (fun v k => (y ⟨a, b, v⟩ k : ℤ)) t) z = _
  rw [finiteImageMass_eq_toPMF, finiteImageMass_eq_toPMF]
  have heq := principalSupportedResidue_unit_block_law B (fun a => degree a + 1) L hL q hq r a hsize hcell rows shift
  exact congrArg (fun p : PMF (rows → ℤ) => (p z).toReal) heq.symm

theorem forecastInactive_fiber_image_all
    (rows : Finset (Finset α)) (shift z : rows → ℤ) :
    (principalTupleWeights (α := α) B (fun a => degree a + 1) L hL).fiberMean (principalResidueLabel q) r
      (fun y => if (shift + ∑ b, fun t : rows => integerBooleanBlockJet
        (fun v k => (y ⟨a, b, v⟩ k : ℤ)) t) = z then 1 else 0) =
      (principalTupleWeights (α := α) B (fun a => degree a + 1) L hL).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)) *
        finiteImageMass (weightedCubeIntegerSource
          (principalSupportedAxisSources B (fun a => degree a + 1) L hL q hq r a hsize))
          (weightedCubeIntegerJetSum
            (principalSupportedAxisSources B (fun a => degree a + 1) L hL q hq r a hsize) rows shift) z := by
  let p := principalTupleWeights (α := α) B (fun a => degree a + 1) L hL
  let cell : Finset (PrincipalIntegerTuples B (fun a => degree a + 1) α L) :=
    Finset.univ.filter (fun y => principalResidueLabel q y = r)
  by_cases hc : 0 < p.mass cell
  · exact forecastInactive_fiber_image B degree L hL q hq r a hsize hc rows shift z
  · have hz : p.mass cell = 0 := le_antisymm (le_of_not_gt hc) (p.mass_nonneg _)
    change p.fiberMean _ _ _ = p.mass cell * _
    rw [hz, zero_mul]
    simpa only [FiniteProbabilityWeights.fiberMean, cell, Finset.mem_filter,
      Finset.mem_univ, true_and] using p.mean_mask_zero cell hz
        (fun y => if (shift + ∑ b, fun t : rows => integerBooleanBlockJet
          (fun v k => (y ⟨a, b, v⟩ k : ℤ)) t) = z then 1 else 0)

omit [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
  [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)] in

theorem forecastInactive_fiber_kernel
    {Ω Z R : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq R]
    (p : FiniteProbabilityWeights Ω) (residue : Ω → R) (r : R)
    (hr : 0 < p.mass (Finset.univ.filter (fun x => residue x = r)))
    (kernel : Ω → PMF Z) (z : Z) :
    p.fiberMean residue r (fun x => (kernel x z).toReal) =
      p.mass (Finset.univ.filter (fun x => residue x = r)) *
        (((p.condition (Finset.univ.filter (fun x => residue x = r)) hr).toPMF.bind kernel) z).toReal := by
  rw [FiniteProbabilityWeights.fiberMean_eq_mass_mul_condition _ _ _ _ hr,
    FiniteProbabilityWeights.toPMF_bind_toReal]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ControlledSingleRefilteredReconstruction
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct NNReal

theorem exists_single_refiltered_reconstruction (s k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      (D : RationalFilteredNilmanifold L (s + 1) d)
      (W : LieSubalgebra ℚ D.filtration.AssociatedGraded),
      let H := D.filtration.gradedRefiltrationSubalgebra W
      ∀ {e n : ℕ} (E : RationalFilteredNilmanifold H (s + 1) e)
        (Q : RationalFilteredNilmanifold (H ⧸ E.filtration.layerIdeal (s + 1)) s n),
      ∀ [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
        [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
        [TopologicalSpace (ℝ ⊗[ℚ] H)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] H)]
        [ContinuousSMul ℝ (ℝ ⊗[ℚ] H)] [T2Space (ℝ ⊗[ℚ] H)]
        [TopologicalSpace (ℝ ⊗[ℚ] (H ⧸ E.filtration.layerIdeal (s + 1)))]
        [IsTopologicalAddGroup (ℝ ⊗[ℚ] (H ⧸ E.filtration.layerIdeal (s + 1)))]
        [ContinuousSMul ℝ (ℝ ⊗[ℚ] (H ⧸ E.filtration.layerIdeal (s + 1)))]
        [T2Space (ℝ ⊗[ℚ] (H ⧸ E.filtration.layerIdeal (s + 1)))] (p : ℝ),
      E.filtration = D.filtration.gradedRefiltration W →
      0 ≤ p → E.GeometryComplexityLE p → D.GeometryComplexityLE p → Q.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (D.basis.repr (H.incl (E.basis j)) i) ≤ p) →
      (∀ i j, rationalLogHeight (Q.basis.repr
        (lieQuotientMap (E.filtration.layerIdeal (s + 1)) (E.basis j)) i) ≤ p) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
      let T := Q.raiseStep (Nat.le_succ s)
      ∃ Λ : Subgroup T.filtration.Group, Λ ≤ T.lattice ∧
        (Λ.subgroupOf T.lattice).Characteristic ∧ (Λ.subgroupOf T.lattice).Normal ∧
        (Λ.subgroupOf T.lattice).FiniteIndex ∧ (Λ.relIndex T.lattice : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ (B : ℕ) (hB : 0 < B)
          (hin : scaledIntegerGrid B ⊆ bchSubgroupCoordinates Q.basis Λ)
          (hout : bchSubgroupCoordinates Q.basis Λ ⊆ denominatorGrid B),
          let V := Q.loweredCover (Nat.le_succ s) Λ B hB hin hout
          V.filtration = Q.filtration ∧ V.lattice ≤ Q.lattice ∧
          V.GeometryComplexityLE ((p + C) ^ C) ∧
          ∀ l r : D.RealGroup,
            (∀ i, |(D.basis.baseChange ℝ).repr l.coord i| ≤ Real.exp ((p + 2) ^ k)) →
            (D.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid q →
            ∀ (S : D.Space → ℂ) (ℓ : ℝ≥0), (ℓ : ℝ) ≤ Real.exp p →
              (let := D.metricSpace; LipschitzWith ℓ S) →
              (∀ x, (S x).im = 0 ∧ 0 ≤ (S x).re ∧ (S x).re ≤ 1) →
              (∀ z : D.RealGroup, z.coord ∈ D.filtration.realGradedRefiltrationLayer W (s + 1) →
                ∀ x, S (z • x) = S x) →
              ∃ (v : V.Space → ℂ) (K : ℝ≥0),
                (K : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ (let := V.metricSpace; LipschitzWith K v) ∧
                (∀ x, (v x).im = 0 ∧ 0 ≤ (v x).re ∧ (v x).re ≤ 1) ∧ (∀ x, ‖v x‖ ≤ 1) ∧
                ∀ x : E.RealGroup,
                  v (QuotientGroup.mk (realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
                    (hM := V.filtration.lowerCentralSeries_eq_bot)
                    (lieQuotientMap (E.filtration.layerIdeal (s + 1))) x)) =
                  S (QuotientGroup.mk (l * realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
                    (hM := D.filtration.lowerCentralSeries_eq_bot) H.incl x * r)) := by
  obtain ⟨a, _, hrec⟩ := exists_uniform_frozen_reconstruction (s + 1) k
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (Polynomial.X + (Polynomial.X + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro L _ _ d D W H e n E Q _ _ _ _ _ _ _ _ _ _ _ _ p hEF hp hE hD hQ hφ hψ q hq hqp T
  have hsum : p + (p + a) ^ a ≤ (p + C) ^ C := by
    simpa [Polynomial.eval₂_pow] using hbudget p hp
  have ha0 : 0 ≤ (p + a) ^ a := by positivity
  have hpC : p ≤ (p + C) ^ C := by linarith
  have haC : (p + a) ^ a ≤ (p + C) ^ C := by linarith
  obtain ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex, B, hB, hin, hout, hV, hfrozen⟩ :=
    hrec E D T H.incl (lieQuotientMap (E.filtration.layerIdeal (s + 1))) p hp hE hD
      (Q.raiseStep_geometry (Nat.le_succ s) hQ) hφ hψ q hq hqp
  let V := Q.loweredCover (Nat.le_succ s) Λ B hB hin hout
  have hVlow : V.GeometryComplexityLE ((p + C) ^ C) :=
    Q.loweredCover_geometry (Nat.le_succ s) Λ B hB hin hout hQ hpC
      (hV.2.1.trans (Real.exp_le_exp.mpr haC))
  refine ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex.trans (Real.exp_le_exp.mpr haC),
    B, hB, hin, hout, rfl, Q.lowerCoverLattice_le (Nat.le_succ s) Λ hΛ, hVlow, ?_⟩
  intro l r hl hr S ℓ hℓ hS hunit hinvariant
  have hkernel : ∀ z ∈ (realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
      (hM := T.filtration.lowerCentralSeries_eq_bot)
      (lieQuotientMap (E.filtration.layerIdeal (s + 1)))).ker, ∀ x : E.RealGroup,
      S (QuotientGroup.mk (l * realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
        (hM := D.filtration.lowerCentralSeries_eq_bot) H.incl (z * x) * r)) =
      S (QuotientGroup.mk (l * realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
        (hM := D.filtration.lowerCentralSeries_eq_bot) H.incl x * r)) := by
    intro z hz x
    apply single_refiltered_frozen_invariant D W E hEF S hinvariant l r z x
    exact congrArg NilpotentLieBCHGroup.coord (MonoidHom.mem_ker.mp hz)
  obtain ⟨v, K, hK, hv, hpos, hcap, heval⟩ := hfrozen l r hl hr S ℓ hℓ hS hunit hkernel
  let lower := Q.loweredCoverMap (Nat.le_succ s) Λ B hB hin hout
  let := V.metricSpace
  let := (T.withLattice Λ B hB hin hout).metricSpace
  have hLip : LipschitzWith K (v ∘ lower) := by
    simpa only [mul_one] using hv.comp (Q.loweredCoverMap_lipschitz (Nat.le_succ s) Λ B hB hin hout)
  refine ⟨v ∘ lower, K, hK.trans (Real.exp_le_exp.mpr haC), hLip,
    (fun x => hpos (lower x)), (fun x => hcap (lower x)), ?_⟩
  intro x
  have hmap := Q.loweredCoverMap_mk (Nat.le_succ s) Λ B hB hin hout
    (realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
      (hM := Q.filtration.lowerCentralSeries_eq_bot)
      (lieQuotientMap (E.filtration.layerIdeal (s + 1))) x)
  exact (congrArg v hmap).trans (heval x)

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d e n : ℕ}
  (D : RationalFilteredNilmanifold L (s + 1) d)
  (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
  (E : RationalFilteredNilmanifold (D.filtration.gradedRefiltrationSubalgebra W) (s + 1) e)
  (Q : RationalFilteredNilmanifold
    ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ E.filtration.layerIdeal (s + 1)) s n)
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

noncomputable def SingleRefilteredRecoveryFamily (p : ℝ) (q k : ℕ) (cost : ℝ) : Prop :=
  let H := D.filtration.gradedRefiltrationSubalgebra W
  let N := H ⧸ E.filtration.layerIdeal (s + 1)
  let := moduleTopology ℝ (ℝ ⊗[ℚ] N)
  let := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] N)
  let := realification_moduleTopology_t2 Q.basis
  let T := Q.raiseStep (Nat.le_succ s)
  ∃ Λ : Subgroup T.filtration.Group, Λ ≤ T.lattice ∧
    (Λ.subgroupOf T.lattice).Characteristic ∧ (Λ.subgroupOf T.lattice).Normal ∧
    (Λ.subgroupOf T.lattice).FiniteIndex ∧ (Λ.relIndex T.lattice : ℝ) ≤ Real.exp cost ∧
    ∃ (B : ℕ) (hB : 0 < B)
      (hin : scaledIntegerGrid B ⊆ bchSubgroupCoordinates Q.basis Λ)
      (hout : bchSubgroupCoordinates Q.basis Λ ⊆ denominatorGrid B),
      let V := Q.loweredCover (Nat.le_succ s) Λ B hB hin hout
      V.filtration = Q.filtration ∧ V.lattice ≤ Q.lattice ∧
      V.GeometryComplexityLE cost ∧
      ∀ l r : D.RealGroup,
        (∀ i, |(D.basis.baseChange ℝ).repr l.coord i| ≤ Real.exp ((p + 2) ^ k)) →
        (D.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid q →
        ∀ (S : D.Space → ℂ) (ℓ : ℝ≥0), (ℓ : ℝ) ≤ Real.exp p →
          (let := D.metricSpace; LipschitzWith ℓ S) →
          (∀ x, (S x).im = 0 ∧ 0 ≤ (S x).re ∧ (S x).re ≤ 1) →
          (∀ z : D.RealGroup, z.coord ∈ D.filtration.realGradedRefiltrationLayer W (s + 1) →
            ∀ x, S (z • x) = S x) →
          ∃ (v : V.Space → ℂ) (K : ℝ≥0),
            (K : ℝ) ≤ Real.exp cost ∧ (let := V.metricSpace; LipschitzWith K v) ∧
            (∀ x, (v x).im = 0 ∧ 0 ≤ (v x).re ∧ (v x).re ≤ 1) ∧ (∀ x, ‖v x‖ ≤ 1) ∧
            ∀ x : E.RealGroup,
              v (QuotientGroup.mk (realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
                (hM := V.filtration.lowerCentralSeries_eq_bot)
                (lieQuotientMap (E.filtration.layerIdeal (s + 1))) x)) =
              S (QuotientGroup.mk (l * realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
                (hM := D.filtration.lowerCentralSeries_eq_bot) H.incl x * r))

theorem SingleRefilteredRecoveryFamily.mono {p p' cost cost' : ℝ} {q k : ℕ}
    (h : SingleRefilteredRecoveryFamily D W E Q p q k cost)
    (hp' : 0 ≤ p') (hpp : p' ≤ p) (hc : cost ≤ cost') :
    SingleRefilteredRecoveryFamily D W E Q p' q k cost' := by
  obtain ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex, B, hB, hin, hout,
    hVF, hVL, hV, hfrozen⟩ := h
  refine ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex.trans (Real.exp_le_exp.mpr hc),
    B, hB, hin, hout, hVF, hVL, hV.mono _ hc, ?_⟩
  intro l r hl hr S ℓ hℓ hS hunit hinvariant
  have hl' : ∀ i, |(D.basis.baseChange ℝ).repr l.coord i| ≤ Real.exp ((p + 2) ^ k) := by
    intro i
    exact (hl i).trans (Real.exp_le_exp.mpr (pow_le_pow_left₀ (by linarith) (by linarith) k))
  obtain ⟨v, K, hK, hv, hpos, hcap, heval⟩ := hfrozen l r hl' hr S ℓ
    (hℓ.trans (Real.exp_le_exp.mpr hpp)) hS hunit hinvariant
  exact ⟨v, K, hK.trans (Real.exp_le_exp.mpr hc), hv, hpos, hcap, heval⟩

theorem exists_uniform_single_refilteredRecoveryFamily (s k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      (D : RationalFilteredNilmanifold L (s + 1) d)
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (W : LieSubalgebra ℚ D.filtration.AssociatedGraded) {e n : ℕ}
      (E : RationalFilteredNilmanifold (D.filtration.gradedRefiltrationSubalgebra W) (s + 1) e)
      (Q : RationalFilteredNilmanifold
        ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ E.filtration.layerIdeal (s + 1)) s n)
      (p : ℝ), E.filtration = D.filtration.gradedRefiltration W →
      0 ≤ p → E.GeometryComplexityLE p → D.GeometryComplexityLE p → Q.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (D.basis.repr
        ((D.filtration.gradedRefiltrationSubalgebra W).incl (E.basis j)) i) ≤ p) →
      (∀ i j, rationalLogHeight (Q.basis.repr
        (lieQuotientMap (E.filtration.layerIdeal (s + 1)) (E.basis j)) i) ≤ p) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
      SingleRefilteredRecoveryFamily D W E Q p q k ((p + C) ^ C) := by
  obtain ⟨C, hC, hrec⟩ := exists_single_refiltered_reconstruction s k
  refine ⟨C, hC, ?_⟩
  intro L _ _ d D _ _ _ _ W e n E Q p hEF hp hE hD hQ hφ hψ q hq hqp
  let H := D.filtration.gradedRefiltrationSubalgebra W
  let N := H ⧸ E.filtration.layerIdeal (s + 1)
  let := moduleTopology ℝ (ℝ ⊗[ℚ] H)
  let := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] H)
  let := realification_moduleTopology_t2 E.basis
  let := moduleTopology ℝ (ℝ ⊗[ℚ] N)
  let := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] N)
  let := realification_moduleTopology_t2 Q.basis
  exact hrec D W E Q p hEF hp hE hD hQ hφ hψ q hq hqp

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct NNReal

def FixedPositiveNiltestRealization {σ K : Type*} [LieRing K] [LieAlgebra ℚ K]
    [TopologicalSpace (ℝ ⊗[ℚ] K)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)] [T2Space (ℝ ⊗[ℚ] K)] {t d : ℕ}
    (V : RationalFilteredNilmanifold K t d) {w : σ → ℕ}
    (g : V.filtration.realification.PolynomialOrbit w) (cost : ℝ) (f : (σ → ℤ) → ℂ) : Prop :=
  ∃ U : V.Niltest w, U.orbit = g ∧ U.UnitIntervalValued ∧ U.ComplexityLE cost ∧
    ∀ x, U.eval x = f x

theorem SingleRefilteredRecoveryFamily.exists_fixed_child
    {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d e n : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L (s + 1) d)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (E : RationalFilteredNilmanifold (D.filtration.gradedRefiltrationSubalgebra W) (s + 1) e)
    (Q : RationalFilteredNilmanifold
      ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ E.filtration.layerIdeal (s + 1)) s n)
    (hEF : E.filtration = D.filtration.gradedRefiltration W)
    (hQF : Q.filtration = E.filtration.quotientTop)
    (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (b : (D.filtration.realification.adaptedPolynomialFiltration w).Group)
    (hb : ∀ α, coefficients (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α ∈
      D.filtration.realGradedRefiltrationLayer W (Finsupp.weight w α))
    (hb0 : coefficients (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0)
    {p cost : ℝ} {q k : ℕ} (hcost : 0 ≤ cost)
    (h : SingleRefilteredRecoveryFamily D W E Q p q k cost) :
    let H := D.filtration.gradedRefiltrationSubalgebra W
    let N := H ⧸ E.filtration.layerIdeal (s + 1)
    let := moduleTopology ℝ (ℝ ⊗[ℚ] N)
    let := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] N)
    let := realification_moduleTopology_t2 Q.basis
    let T := Q.raiseStep (Nat.le_succ s)
    ∃ Λ : Subgroup T.filtration.Group, Λ ≤ T.lattice ∧
      (Λ.subgroupOf T.lattice).Characteristic ∧ (Λ.subgroupOf T.lattice).Normal ∧
      (Λ.subgroupOf T.lattice).FiniteIndex ∧ (Λ.relIndex T.lattice : ℝ) ≤ Real.exp cost ∧
      ∃ (B : ℕ) (hB : 0 < B)
        (hin : scaledIntegerGrid B ⊆ bchSubgroupCoordinates Q.basis Λ)
        (hout : bchSubgroupCoordinates Q.basis Λ ⊆ denominatorGrid B),
        let V := Q.loweredCover (Nat.le_succ s) Λ B hB hin hout
        V.filtration = Q.filtration ∧ V.lattice ≤ Q.lattice ∧ V.GeometryComplexityLE cost ∧
        ∃ child : V.filtration.realification.PolynomialOrbit w,
          DegreeLE w s child.log ∧
          ∀ l r : D.RealGroup,
            (∀ i, |(D.basis.baseChange ℝ).repr l.coord i| ≤ Real.exp ((p + 2) ^ k)) →
            (D.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid q →
            ∀ (S : D.Space → ℂ) (ℓ : ℝ≥0), (ℓ : ℝ) ≤ Real.exp p →
              (let := D.metricSpace; LipschitzWith ℓ S) →
              (∀ x, (S x).im = 0 ∧ 0 ≤ (S x).re ∧ (S x).re ≤ 1) →
              (∀ z : D.RealGroup, z.coord ∈ D.filtration.realGradedRefiltrationLayer W (s + 1) →
                ∀ x, S (z • x) = S x) →
              V.FixedPositiveNiltestRealization child (cost + 4) (fun x =>
                S (QuotientGroup.mk (l *
                  D.filtration.adaptedPolynomialRealValueHom w (fun i => (x i : ℝ)) b * r))) := by
  intro H N _ _ _ T
  obtain ⟨g, hg⟩ := D.filtration.exists_model_refiltered_polynomial W E hEF w hw b hb hb0
  let gbar := E.topQuotientOrbit Q hQF g
  obtain ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex, B, hB, hin, hout, hVF, hVL, hV, hfrozen⟩ := h
  let V := Q.loweredCover (Nat.le_succ s) Λ B hB hin hout
  let child : V.filtration.realification.PolynomialOrbit w := gbar
  refine ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex, B, hB, hin, hout, hVF, hVL, hV,
    child, child.degreeLE, ?_⟩
  intro l r hl hr S ℓ hℓ hS hunit hinvariant
  obtain ⟨v, K, hK, hv, hpos, hcap, heval⟩ := hfrozen l r hl hr S ℓ hℓ hS hunit hinvariant
  let U : V.Niltest w := {
    orbit := child
    observable := v
    normBound := 1
    lipBound := K
    norm_le := hcap
    lipschitz := hv }
  have hUc : U.ComplexityLE (cost + 4) := by
    refine ⟨hV.mono V (by linarith), ?_⟩
    change Real.log (2 + (1 : ℝ) + (K : ℝ)) ≤ cost + 4
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    calc
      _ ≤ 4 * Real.exp cost := by linarith [Real.one_le_exp hcost]
      _ ≤ Real.exp 4 * Real.exp cost := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (4 : ℝ)]) (Real.exp_nonneg _)
      _ = Real.exp (cost + 4) := by rw [← Real.exp_add, add_comm]
  refine ⟨U, rfl, hpos, hUc, ?_⟩
  intro x
  have hquot := E.topQuotientOrbit_eval Q hQF g x
  have hfirst := congrArg (fun y : Q.RealGroup => v (QuotientGroup.mk y)) hquot
  have hsecond := heval (E.filtration.realification.polynomialOrbitEval w x g)
  have hthird := congrArg (fun y : D.RealGroup => S (QuotientGroup.mk (l * y * r))) (hg x)
  exact hfirst.trans (hsecond.trans hthird)

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct BigOperators

theorem FixedPositiveNiltestRealization.transfer_discrepancy
    {σ K X Y : Type*} [LieRing K] [LieAlgebra ℚ K]
    [TopologicalSpace (ℝ ⊗[ℚ] K)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)] [T2Space (ℝ ⊗[ℚ] K)] {t d : ℕ}
    {V : RationalFilteredNilmanifold K t d} {w : σ → ℕ}
    {child : V.filtration.realification.PolynomialOrbit w} {cost : ℝ} {f : (σ → ℤ) → ℂ}
    (h : V.FixedPositiveNiltestRealization child cost f)
    (A : Finset X) (B : Finset Y) (x : X → σ → ℤ) (y : Y → σ → ℤ)
    {Δ : ℝ} (hgap : Δ ≤ ‖(𝔼 i ∈ A, f (x i)) - (𝔼 j ∈ B, f (y j))‖) :
    ∃ U : V.Niltest w, U.orbit = child ∧ U.UnitIntervalValued ∧ U.ComplexityLE cost ∧
      Δ ≤ ‖(𝔼 i ∈ A, U.eval (x i)) - (𝔼 j ∈ B, U.eval (y j))‖ := by
  obtain ⟨U, hU, hunit, hcost, heval⟩ := h
  refine ⟨U, hU, hunit, hcost, ?_⟩
  simpa only [heval] using hgap

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

theorem exists_controlled_single_refiltered_reconstruction (s k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L κ : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype κ]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L (s + 1) d) (w : Fin d → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
      (W : LieSubalgebra ℚ D.filtration.AssociatedGraded) (v₀ : κ → D.filtration.AssociatedGraded)
      (_hspan : Submodule.span ℚ (Set.range v₀) = W.toSubmodule) {p : ℝ},
      0 ≤ p → D.GeometryComplexityLE p → (Fintype.card κ : ℝ) ≤ p →
      (∀ i j, rationalLogHeight ((D.filtration.associatedGradedBasis D.basis w hF).repr (v₀ i) j) ≤ p) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
      ∃ E : RationalFilteredNilmanifold (D.filtration.gradedRefiltrationSubalgebra W) (s + 1)
          (finrank ℚ (D.filtration.gradedRefiltrationSubalgebra W)),
        E.filtration = D.filtration.gradedRefiltration W ∧
        E.lattice = D.lattice.comap
          (NilpotentLieBCHGroup.map
            (hnil := (D.filtration.gradedRefiltration W).lowerCentralSeries_eq_bot)
            (D.filtration.gradedRefiltrationSubalgebra W).incl) ∧
        E.GeometryComplexityLE ((p + C) ^ C) ∧
        ∃ n : ℕ, n ≤ finrank ℚ (D.filtration.gradedRefiltrationSubalgebra W) ∧
          ∃ Q : RationalFilteredNilmanifold
              ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ E.filtration.layerIdeal (s + 1)) s n,
            Q.filtration = E.filtration.quotientTop ∧
            Q.lattice = E.lattice.map
              (E.filtration.quotientStepHom (E.filtration.layerIdeal (s + 1)) le_rfl) ∧
            Q.GeometryComplexityLE ((p + C) ^ C) ∧
            SingleRefilteredRecoveryFamily D W E Q p q k ((p + C) ^ C) := by
  obtain ⟨A, _, hmodels⟩ := exists_single_refiltered_models
  obtain ⟨B, _, hrec⟩ := exists_uniform_single_refilteredRecoveryFamily s k
  let X : Polynomial ℕ := Polynomial.X
  let R := X + (X + Polynomial.C A) ^ A
  let P := R + (R + Polynomial.C B) ^ B
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro L κ _ _ _ _ _ _ _ d D w hF W v₀ hspan p hp hD hκ hv q hq hqp
  obtain ⟨E, hEF, hEL, hE, hinc, n, hn, Q, hQF, hQL, hQ, hproj⟩ :=
    hmodels D w hF W v₀ hspan hp hD hκ hv
  let t := p + (p + A) ^ A
  have hpt : p ≤ t := le_add_of_nonneg_right (pow_nonneg (add_nonneg hp (Nat.cast_nonneg A)) _)
  have ht : 0 ≤ t := hp.trans hpt
  have hAt : (p + A) ^ A ≤ t := le_add_of_nonneg_left hp
  have hsum : t + (t + B) ^ B ≤ (p + C) ^ C := by
    simpa [P, R, X, t, Polynomial.eval₂_pow] using hbudget p hp
  have htC : t ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (pow_nonneg (add_nonneg ht (Nat.cast_nonneg B)) _)).trans hsum
  have hcost : (t + B) ^ B ≤ (p + C) ^ C := (le_add_of_nonneg_left ht).trans hsum
  have hfamily := hrec D W E Q t hEF ht (hE.mono E hAt) (hD.mono D hpt)
    (hQ.mono Q hAt) (fun i j => (hinc i j).trans hAt) (fun i j => (hproj i j).trans hAt)
    q hq (hqp.trans (Real.exp_le_exp.mpr hpt))
  exact ⟨E, hEF, hEL, hE.mono E (hAt.trans htC), n, hn, Q, hQF, hQL,
    hQ.mono Q (hAt.trans htC), SingleRefilteredRecoveryFamily.mono D W E Q hfamily hp hpt hcost⟩

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.FixedAffineResidueDescent
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial

theorem scalarAffinePolynomial_integer {σ : Type*} (a : ℤ) (shift : σ → ℤ) (i : σ) :
    scalarAffinePolynomial (a : ℚ) (fun j => (shift j : ℚ)) i ∈ integerCoefficientPolynomials σ := by
  exact (integerCoefficientPolynomials σ).add_mem (integerCoefficientPolynomials_C (shift i))
    ((integerCoefficientPolynomials σ).mul_mem (integerCoefficientPolynomials_C a)
      (integerCoefficientPolynomials_X i))

theorem scalarAffine_monomial_integer_coefficients {σ : Type*}
    (a : ℤ) (shift : σ → ℤ) (α β : σ →₀ ℕ) :
    ∃ z : ℤ, (MvPolynomial.aeval (R := ℚ)
      (scalarAffinePolynomial (a : ℚ) (fun i => (shift i : ℚ))) (monomial β 1)).coeff α =
        (z : ℚ) := by
  apply (mem_integerCoefficientPolynomials_iff _).mp ?_ α
  apply integerPolynomialHom_preserves
    (MvPolynomial.aeval (R := ℚ) (scalarAffinePolynomial (a : ℚ) (fun i => (shift i : ℚ))))
  · intro i
    simpa only [aeval_X] using scalarAffinePolynomial_integer a shift i
  · refine ⟨monomial β (1 : ℤ), ?_⟩
    simp

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

noncomputable def scalarAffineAdaptedHom {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (r : ℚ) (h : σ → ℚ) :
    (F.adaptedPolynomialFiltration (fun _ : σ => 1)).Group →*
      (F.adaptedPolynomialFiltration (fun _ : σ => 1)).Group :=
  (F.polynomialOrbitCoordinates (fun _ => 1)).toMonoidHom.comp
    ((F.polynomialOrbitSubstitute (scalarAffinePolynomial r h) (scalarAffinePolynomial_support r h)).comp
      (F.polynomialOrbitCoordinates (fun _ => 1)).symm.toMonoidHom)

theorem scalarAffineAdaptedHom_coord {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (r : ℚ) (h : σ → ℚ)
    (g : (F.adaptedPolynomialFiltration (fun _ : σ => 1)).Group) :
    ((F.scalarAffineAdaptedHom r h g).coord : VectorPolynomial σ ℚ L) =
      weightedDilation (fun _ : σ => 1) r (translate h (g.coord : VectorPolynomial σ ℚ L)) := by
  change substitute (scalarAffinePolynomial r h) (g.coord : VectorPolynomial σ ℚ L) = _
  exact substitute_scalarAffinePolynomial r h _

theorem PolynomialSlowBound.scalarAffine {σ ι L : Type*} [Fintype σ]
    [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (T A : σ → ℝ)
    (hT : ∀ i, 0 < T i) (hA : ∀ i, 0 < A i) {M B : ℝ}
    (g : (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group)
    (hg : F.PolynomialSlowBound b (fun _ => 1) T M g) (hM : 0 ≤ M) (hB : 1 ≤ B)
    (r : ℚ) (h : σ → ℚ)
    (hphysical : ∀ i, |(h i : ℝ)| + |(r : ℝ)| * A i ≤ B * T i) :
    F.PolynomialSlowBound b (fun _ => 1) A
      (((s : ℝ) + 1) * ((Fintype.card σ : ℝ) + 1) ^ s * M * B ^ s)
      (F.realification.scalarAffineAdaptedHom r h g) := by
  have hdegree : DegreeLE (fun _ : σ => 1) s (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) :=
    (F.realification.adaptedBCHToOrbit (fun _ => 1) g).degreeLE
  change CoefficientBound (b.baseChange ℝ) A _
    ((F.realification.scalarAffineAdaptedHom r h g).coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
  rw [scalarAffineAdaptedHom_coord]
  exact CoefficientBound.scalarAffine (b.baseChange ℝ) T A hT hA hg hM hB hdegree r h hphysical

theorem exists_scalarAffine_slow_bound (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ ι L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (p : ℝ),
      0 ≤ p → (Fintype.card σ : ℝ) ≤ p →
      ∀ T A : σ → ℝ, (∀ i, 0 < T i) → (∀ i, 0 < A i) →
      ∀ g : (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group,
      F.PolynomialSlowBound b (fun _ => 1) T (Real.exp ((p + 2) ^ a)) g →
      ∀ (r : ℚ) (h : σ → ℚ), (∀ i, |(h i : ℝ)| ≤ T i) →
      (∀ i, |(r : ℝ)| * A i ≤ T i) →
      F.PolynomialSlowBound b (fun _ => 1) A (Real.exp ((p + C) ^ C))
        (F.realification.scalarAffineAdaptedHom r h g) := by
  let P : Polynomial ℕ := Polynomial.C ((s + 1) * 2 ^ s) * (Polynomial.X + 1) ^ s +
    (Polynomial.X + 2) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro σ ι L _ _ _ F b p hp hσ T A hT hA g hg r h hh hr
  have hbound := PolynomialSlowBound.scalarAffine F b T A hT hA g hg
    (Real.exp_nonneg _) (by norm_num : (1 : ℝ) ≤ 2) r h (fun i => by linarith [hh i, hr i])
  let K := ((s : ℝ) + 1) * (p + 1) ^ s * 2 ^ s
  have hK : ((s : ℝ) + 1) * ((Fintype.card σ : ℝ) + 1) ^ s * 2 ^ s ≤ K := by
    dsimp [K]
    gcongr
  have hKe : K ≤ Real.exp K := by linarith [Real.add_one_le_exp K]
  have hcost : K + (p + 2) ^ a ≤ (p + C) ^ C := by
    simpa [P, K, Polynomial.eval₂_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, mul_assoc,
      mul_left_comm, mul_comm] using hbudget p hp
  apply F.polynomialSlowBound_mono b (fun _ => 1) A hA _ _ hbound
  calc
    ((s : ℝ) + 1) * ((Fintype.card σ : ℝ) + 1) ^ s * Real.exp ((p + 2) ^ a) * 2 ^ s =
        (((s : ℝ) + 1) * ((Fintype.card σ : ℝ) + 1) ^ s * 2 ^ s) * Real.exp ((p + 2) ^ a) := by ring
    _ ≤ K * Real.exp ((p + 2) ^ a) := mul_le_mul_of_nonneg_right hK (Real.exp_nonneg _)
    _ ≤ Real.exp K * Real.exp ((p + 2) ^ a) := mul_le_mul_of_nonneg_right hKe (Real.exp_nonneg _)
    _ = Real.exp (K + (p + 2) ^ a) := (Real.exp_add _ _).symm
    _ ≤ Real.exp ((p + C) ^ C) := Real.exp_le_exp.mpr hcost

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct BigOperators

theorem polynomialRationalGrid_scalarAffine_integer {σ ι L : Type*}
    [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (q : ℕ)
    (g : (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group)
    (hg : F.PolynomialRationalGrid b (fun _ : σ => 1) q g)
    (a : ℤ) (shift : σ → ℤ) :
    F.PolynomialRationalGrid b (fun _ : σ => 1) q
      (F.realification.scalarAffineAdaptedHom (a : ℚ) (fun i => (shift i : ℚ)) g) := by
  classical
  obtain ⟨u, hu⟩ := hg
  choose c hc using fun α β => scalarAffine_monomial_integer_coefficients a shift α β
  refine ⟨fun z => ∑ β ∈ (coefficients (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))).support,
    c z.1 β * u (β, z.2), ?_⟩
  funext z
  change ((∑ β ∈ (coefficients (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))).support,
    c z.1 β * u (β, z.2) : ℤ) : ℝ) = (q : ℝ) * (b.baseChange ℝ).repr
      (coefficients ((F.realification.scalarAffineAdaptedHom (a : ℚ)
        (fun i => (shift i : ℚ)) g).coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) z.1) z.2
  rw [scalarAffineAdaptedHom_coord, ← substitute_scalarAffinePolynomial, coefficients_substitute]
  simp only [Int.cast_sum, Int.cast_mul, map_sum, Finsupp.finsetSum_apply,
    map_rat_smul, Finsupp.smul_apply, Rat.smul_def, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro β _
  rw [hc z.1 β]
  have hβ := congrFun hu (β, z.2)
  change (u (β, z.2) : ℝ) = (q : ℝ) * (b.baseChange ℝ).repr
    (coefficients (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) β) z.2 at hβ
  rw [hβ]
  push_cast
  ring

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

open VectorPolynomial
open scoped TensorProduct

namespace NilpotentLieFiltration

theorem scalarAffineAdaptedHom_constant {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (r : ℚ) (h : σ → ℚ) (κ : F.Group) :
    F.scalarAffineAdaptedHom r h (F.adaptedConstantGroupHom (fun _ : σ => 1) κ) =
      F.adaptedConstantGroupHom (fun _ : σ => 1) κ := by
  apply NilpotentLieBCHGroup.ext
  apply Subtype.ext
  change substitute (scalarAffinePolynomial r h) (monomial 0 κ.coord) = monomial 0 κ.coord
  simp [monomial]

end NilpotentLieFiltration

namespace RationalFilteredNilmanifold.Niltest

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d}

theorem scalarAffinePullback_normalized_factorization (S : D.Niltest (fun _ : σ => 1))
    (E b R : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group)
    (κ : D.RealGroup)
    (hprod : E * b * R * D.filtration.realification.adaptedConstantGroupHom (fun _ : σ => 1) κ =
      ⟨⟨S.orbit.log, S.orbit.property⟩⟩)
    (r : ℚ) (h : σ → ℚ) :
    D.filtration.realification.scalarAffineAdaptedHom r h E *
      D.filtration.realification.scalarAffineAdaptedHom r h b *
      D.filtration.realification.scalarAffineAdaptedHom r h R *
      D.filtration.realification.adaptedConstantGroupHom (fun _ : σ => 1) κ =
        ⟨⟨(S.scalarAffinePullback r h).orbit.log, (S.scalarAffinePullback r h).orbit.property⟩⟩ := by
  have heq := congrArg (D.filtration.realification.scalarAffineAdaptedHom r h) hprod
  simp only [map_mul, NilpotentLieFiltration.scalarAffineAdaptedHom_constant] at heq
  refine heq.trans ?_
  apply NilpotentLieBCHGroup.ext
  apply Subtype.ext
  rw [NilpotentLieFiltration.scalarAffineAdaptedHom_coord]
  exact (S.scalarAffinePullback_log r h).symm

end RationalFilteredNilmanifold.Niltest
end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial
open scoped TensorProduct

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem scalarAffineAdaptedHom_value (r : ℚ) (h : σ → ℚ) (x : σ → ℝ)
    (g : (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group) :
    F.adaptedPolynomialRealValueHom (fun _ : σ => 1) x
        (F.realification.scalarAffineAdaptedHom r h g) =
      F.adaptedPolynomialRealValueHom (fun _ : σ => 1)
        (fun i => (h i : ℝ) + (r : ℝ) * x i) g := by
  apply NilpotentLieBCHGroup.ext
  rw [adaptedPolynomialRealValueHom_coord, adaptedPolynomialRealValueHom_coord,
    scalarAffineAdaptedHom_coord, ← substitute_scalarAffinePolynomial, eval₂_substitute]
  apply congrArg (fun y : σ → ℝ => eval₂ y (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)))
  funext i
  simp [scalarAffinePolynomial]

theorem scalarAffineAdaptedHom_value_integer (r : ℚ) (h : σ → ℚ) (x y : σ → ℤ)
    (hxy : ∀ i, h i + r * (x i : ℚ) = (y i : ℚ))
    (g : (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group) :
    F.adaptedPolynomialRealValueHom (fun _ : σ => 1) (fun i => (x i : ℝ))
        (F.realification.scalarAffineAdaptedHom r h g) =
      F.adaptedPolynomialRealValueHom (fun _ : σ => 1) (fun i => (y i : ℝ)) g := by
  rw [scalarAffineAdaptedHom_value]
  have heq : (fun i => (h i : ℝ) + (r : ℝ) * (x i : ℝ)) = (fun i => (y i : ℝ)) := by
    funext i
    exact_mod_cast hxy i
  rw [heq]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open NilpotentLieBCHGroup
open scoped TensorProduct

theorem exists_scalarAffine_factor_freezing (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d) (p : ℝ),
      0 ≤ p → (Fintype.card σ : ℝ) ≤ p →
      ∀ S : D.Niltest (fun _ : σ => 1), S.ComplexityLE p →
      ∀ (E b R : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group)
        (κ : D.RealGroup), κ ∈ D.realLattice →
        E * b * R * D.filtration.realification.adaptedConstantGroupHom (fun _ : σ => 1) κ =
          ⟨⟨S.orbit.log, S.orbit.property⟩⟩ →
        ∀ T A : σ → ℝ, (∀ i, 0 < T i) → (∀ i, 0 < A i) →
          D.filtration.PolynomialSlowBound D.basis (fun _ : σ => 1) T
            (Real.exp ((p + 2) ^ a)) E →
          ∀ (r : ℚ) (h : σ → ℚ), (∀ i, |(h i : ℝ)| ≤ T i) →
            (∀ i, |(r : ℝ)| * A i ≤ T i) →
            ∀ (x : σ → ℤ) (z : σ → ℝ) (r₀ : D.RealGroup) (δ : ℝ), 0 ≤ δ →
              (∀ i, |(x i : ℝ)| ≤ A i) → (∀ i, |z i| ≤ A i) →
              (∀ i, |(x i : ℝ) - z i| ≤ A i * δ) →
              (QuotientGroup.mk (D.filtration.adaptedPolynomialRealValueHom (fun _ : σ => 1)
                (fun i => (x i : ℝ)) (D.filtration.realification.scalarAffineAdaptedHom r h R)) :
                  D.Space) = QuotientGroup.mk r₀ →
              ‖(S.scalarAffinePullback r h).eval x - S.observable (QuotientGroup.mk
                (D.filtration.adaptedPolynomialRealValueHom (fun _ : σ => 1) z
                    (D.filtration.realification.scalarAffineAdaptedHom r h E) *
                  D.filtration.adaptedPolynomialRealValueHom (fun _ : σ => 1) (fun i => (x i : ℝ))
                    (D.filtration.realification.scalarAffineAdaptedHom r h b) * r₀))‖ ≤
                Real.exp ((p + C) ^ C) * δ := by
  obtain ⟨u, _, hslow⟩ := NilpotentLieFiltration.exists_scalarAffine_slow_bound s a
  obtain ⟨v, _, hfreeze⟩ := exists_slow_factor_freezing s 1
  let P : Polynomial ℕ := (Polynomial.X + (Polynomial.X + Polynomial.C u) ^ u + Polynomial.C v) ^ v
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ _ _ _ _ _ d D p hp hσ S hS E b R κ hκ hprod T A hT hA hE r h hh hr x z r₀ δ hδ hx hz hxz hR
  let q := p + (p + u) ^ u
  have hpq : p ≤ q := le_add_of_nonneg_right (pow_nonneg (by positivity) _)
  have hq : 0 ≤ q := hp.trans hpq
  have hE' := hslow D.filtration D.basis p hp hσ T A hT hA E hE r h hh hr
  have hcost : (p + u) ^ u ≤ (q + 2) ^ (1 : ℕ) := by
    dsimp [q]
    rw [pow_one]
    linarith
  have hE'' := D.filtration.polynomialSlowBound_mono D.basis (fun _ : σ => 1) A hA
    (Real.exp_le_exp.mpr hcost) _ hE'
  have hS' : (S.scalarAffinePullback r h).ComplexityLE q :=
    (S.scalarAffinePullback_complexityLE r h q).mpr (hS.mono hpq)
  have hprod' := S.scalarAffinePullback_normalized_factorization E b R κ hprod r h
  have hbound := hfreeze D (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) q hq (hσ.trans hpq)
    (S.scalarAffinePullback r h) hS'
    (D.filtration.realification.scalarAffineAdaptedHom r h E)
    (D.filtration.realification.scalarAffineAdaptedHom r h b)
    (D.filtration.realification.scalarAffineAdaptedHom r h R) κ hκ hprod' A hA hE''
    x z r₀ δ hδ hx hz hxz hR
  apply hbound.trans
  apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr _) hδ
  simpa [P, q, Polynomial.eval₂_pow] using hbudget p hp

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open NilpotentLieBCHGroup
open scoped TensorProduct

theorem exists_periodic_scalarAffine_freezing (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d) (p : ℝ),
      0 ≤ p → D.GeometryComplexityLE p → (Fintype.card σ : ℝ) ≤ p →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
      ∃ M : ℕ, 0 < M ∧ (M : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
      ∀ S : D.Niltest (fun _ : σ => 1), S.ComplexityLE p →
      ∀ (E b R : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group)
        (κ : D.RealGroup), κ ∈ D.realLattice →
        E * b * R * D.filtration.realification.adaptedConstantGroupHom (fun _ : σ => 1) κ =
          ⟨⟨S.orbit.log, S.orbit.property⟩⟩ →
        D.filtration.PolynomialRationalGrid D.basis (fun _ : σ => 1) q R →
        ∀ T A : σ → ℝ, (∀ i, 0 < T i) → (∀ i, 0 < A i) →
          D.filtration.PolynomialSlowBound D.basis (fun _ : σ => 1) T
            (Real.exp ((p + 2) ^ a)) E →
          ∀ (r : ℚ) (h : σ → ℚ), (∀ i, |(h i : ℝ)| ≤ T i) →
            (∀ i, |(r : ℝ)| * A i ≤ T i) →
            ∀ (x : σ → ℤ) (z : σ → ℝ) (y t : σ → ℤ) (δ : ℝ), 0 ≤ δ →
              (∀ i, h i + r * (x i : ℚ) = (y i : ℚ)) →
              (∀ i, (M : ℤ) ∣ y i - t i) →
              (∀ i, |(x i : ℝ)| ≤ A i) → (∀ i, |z i| ≤ A i) →
              (∀ i, |(x i : ℝ) - z i| ≤ A i * δ) →
              let r₀ := D.filtration.adaptedPolynomialRealValueHom (fun _ : σ => 1)
                (fun i => (t i : ℝ)) R
              (D.basis.baseChange ℝ).equivFun r₀.coord ∈ realDenominatorGrid q ∧
              ‖(S.scalarAffinePullback r h).eval x - S.observable (QuotientGroup.mk
                (D.filtration.adaptedPolynomialRealValueHom (fun _ : σ => 1) z
                    (D.filtration.realification.scalarAffineAdaptedHom r h E) *
                  D.filtration.adaptedPolynomialRealValueHom (fun _ : σ => 1) (fun i => (x i : ℝ))
                    (D.filtration.realification.scalarAffineAdaptedHom r h b) * r₀))‖ ≤
                Real.exp ((p + C) ^ C) * δ := by
  obtain ⟨u, _, hperiod⟩ := exists_native_rational_period s
  obtain ⟨v, _, hfreeze⟩ := exists_scalarAffine_factor_freezing s a
  let P : Polynomial ℕ := (Polynomial.X + Polynomial.C u) ^ u +
    (Polynomial.X + Polynomial.C v) ^ v
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ _ _ _ _ _ d D p hp hD hσ q hq hqp
  have hcost : (p + u) ^ u + (p + v) ^ v ≤ (p + C) ^ C := by
    simpa [P, Polynomial.eval₂_pow] using hbudget p hp
  have hucost : (p + u) ^ u ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (by positivity)).trans hcost
  have hvcost : (p + v) ^ v ≤ (p + C) ^ C :=
    (le_add_of_nonneg_left (by positivity)).trans hcost
  obtain ⟨M, hM, hMb, hcoset⟩ := hperiod D (fun _ : σ => 1) (fun _ => Nat.zero_lt_one)
    p hp hD hσ q hq hqp
  refine ⟨M, hM, hMb.trans (Real.exp_le_exp.mpr hucost), ?_⟩
  intro S hS E b R κ hκ hprod hgrid T A hT hA hE r h hh hr x z y t δ hδ hxy hcongr hx hz hxz r₀
  have hR : (QuotientGroup.mk (D.filtration.adaptedPolynomialRealValueHom (fun _ : σ => 1)
      (fun i => (x i : ℝ)) (D.filtration.realification.scalarAffineAdaptedHom r h R)) : D.Space) =
      QuotientGroup.mk r₀ := by
    rw [D.filtration.scalarAffineAdaptedHom_value_integer r h x y hxy]
    exact (hcoset R hgrid y t hcongr).1
  refine ⟨D.filtration.polynomialRationalGrid_value D.basis (fun _ : σ => 1) q R hgrid t, ?_⟩
  have hb := hfreeze D p hp hσ S hS E b R κ hκ hprod T A hT hA hE r h hh hr x z r₀ δ hδ hx hz hxz hR
  exact hb.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hvcost) hδ)

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3

open scoped TensorProduct

namespace NilpotentLieFiltration

noncomputable def scalarAffineOrbitHom {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (r : ℚ) (h : σ → ℚ) :
    F.PolynomialOrbit (fun _ : σ => 1) →* F.PolynomialOrbit (fun _ : σ => 1) :=
  F.polynomialOrbitSubstitute (scalarAffinePolynomial r h) (scalarAffinePolynomial_support r h)

end NilpotentLieFiltration

namespace RationalFilteredNilmanifold

theorem FixedPositiveNiltestRealization.scalarAffine
    {σ L : Type*} [LieRing L] [LieAlgebra ℚ L]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] {s d : ℕ}
    {D : RationalFilteredNilmanifold L s d}
    {child : D.filtration.realification.PolynomialOrbit (fun _ : σ => 1)}
    {cost : ℝ} {f : (σ → ℤ) → ℂ}
    (h : D.FixedPositiveNiltestRealization child cost f) (a : ℤ) (shift : σ → ℤ) :
    D.FixedPositiveNiltestRealization
      (D.filtration.realification.scalarAffineOrbitHom (a : ℚ) (fun i => (shift i : ℚ)) child)
      cost (fun x => f (fun i => a * x i + shift i)) := by
  obtain ⟨U, hU, hunit, hcost, heval⟩ := h
  refine ⟨U.scalarAffinePullback (a : ℚ) (fun i => (shift i : ℚ)), ?_, hunit, hcost, ?_⟩
  · change D.filtration.realification.scalarAffineOrbitHom (a : ℚ) (fun i => (shift i : ℚ)) U.orbit = _
    rw [hU]
  · intro x
    rw [U.scalarAffinePullback_eval_integer]
    exact heval _

end RationalFilteredNilmanifold

end Erdos3

end

section

namespace Erdos3

namespace NilpotentLieFiltration

theorem scalarAffineOrbitHom_comp {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (g : F.PolynomialOrbit (fun _ : σ => 1))
    (r₀ r₁ : ℚ) (h₀ h₁ : σ → ℚ) :
    F.scalarAffineOrbitHom r₁ h₁ (F.scalarAffineOrbitHom r₀ h₀ g) =
      F.scalarAffineOrbitHom (r₀ * r₁) (fun i => r₀ * h₁ i + h₀ i) g := by
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  change VectorPolynomial.substitute (scalarAffinePolynomial r₁ h₁)
      (VectorPolynomial.substitute (scalarAffinePolynomial r₀ h₀) g.log) =
    VectorPolynomial.substitute (scalarAffinePolynomial (r₀ * r₁) (fun i => r₀ * h₁ i + h₀ i)) g.log
  rw [VectorPolynomial.substitute_comp]
  simp only [scalarAffinePolynomial_comp]

end NilpotentLieFiltration

theorem commonStrideIndex_refinement_tower {σ : Type*} (u v w : σ → ℤ)
    {A B : ℕ} (hA : 0 < A) (hAB : A ∣ B)
    (huv : ∀ i, v i ≡ u i [ZMOD (A : ℤ)])
    (hvw : ∀ i, w i ≡ v i [ZMOD (B : ℤ)]) :
    commonStrideIndex u A w = fun i =>
      ((B / A : ℕ) : ℤ) * commonStrideIndex v B w i + commonStrideIndex u A v i := by
  have h := commonStrideIndex_of_refinement u v hA hAB huv (commonStrideIndex v B w)
  simpa only [commonStridePoint_index_of_modEq v B w hvw] using h

theorem residue_refinement_scale_tower {A B C : ℕ} (hAB : A ∣ B) (hBC : B ∣ C) :
    ((B / A : ℕ) : ℚ) * (C / B : ℕ) = (C / A : ℕ) := by
  exact_mod_cast (show B / A * (C / B) = C / A by
    rw [mul_comm]
    exact Nat.div_mul_div hBC hAB)

namespace NilpotentLieFiltration

theorem scalarAffineOrbitHom_refinement_tower {σ L : Type*}
    [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (g : F.PolynomialOrbit (fun _ : σ => 1))
    (u v w : σ → ℤ) {A B C : ℕ} (hA : 0 < A) (hAB : A ∣ B) (hBC : B ∣ C)
    (huv : ∀ i, v i ≡ u i [ZMOD (A : ℤ)])
    (hvw : ∀ i, w i ≡ v i [ZMOD (B : ℤ)]) :
    F.scalarAffineOrbitHom (C / B : ℕ) (fun i => (commonStrideIndex v B w i : ℚ))
      (F.scalarAffineOrbitHom (B / A : ℕ) (fun i => (commonStrideIndex u A v i : ℚ)) g) =
      F.scalarAffineOrbitHom (C / A : ℕ) (fun i => (commonStrideIndex u A w i : ℚ)) g := by
  rw [scalarAffineOrbitHom_comp, residue_refinement_scale_tower hAB hBC]
  have hshift : (fun i => ((B / A : ℕ) : ℚ) * (commonStrideIndex v B w i : ℚ) +
      (commonStrideIndex u A v i : ℚ)) = (fun i => (commonStrideIndex u A w i : ℚ)) := by
    funext i
    have h := congrFun (commonStrideIndex_refinement_tower u v w hA hAB huv hvw) i
    have hc := congrArg (fun z : ℤ => (z : ℚ)) h.symm
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using hc
  rw [hshift]

end NilpotentLieFiltration

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct BigOperators

noncomputable def FixedResidueDescent {σ L K : Type*} [Fintype σ] [DecidableEq σ]
    [LieRing L] [LieAlgebra ℚ L] [LieRing K] [LieAlgebra ℚ K]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    [TopologicalSpace (ℝ ⊗[ℚ] K)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)] [T2Space (ℝ ⊗[ℚ] K)] {s d t e : ℕ}
    (D : RationalFilteredNilmanifold L s d)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (V : RationalFilteredNilmanifold K t e) (w : σ → ℕ)
    (b : (D.filtration.realification.adaptedPolynomialFiltration w).Group)
    (child : V.filtration.realification.PolynomialOrbit w)
    (p : ℝ) (q P : ℕ) (hP : 0 < P) (C a : ℕ) (cost : ℝ) : Prop :=
  ∀ S : D.Niltest w, S.ComplexityLE p → S.UnitIntervalValued →
    (∀ z : D.RealGroup, z.coord ∈ D.filtration.realGradedRefiltrationLayer W s →
      ∀ x, S.observable (z • x) = S.observable x) →
    ∀ (E R : (D.filtration.realification.adaptedPolynomialFiltration w).Group)
      (κ : D.RealGroup), κ ∈ D.realLattice →
      E * b * R * D.filtration.realification.adaptedConstantGroupHom w κ =
        ⟨⟨S.orbit.log, S.orbit.property⟩⟩ →
      D.filtration.PolynomialRationalGrid D.basis w q R →
      ∀ A : σ → ℝ, (∀ i, 0 < A i) →
        D.filtration.PolynomialSlowBound D.basis w A (Real.exp ((p + 2) ^ a)) E →
        ∀ (M : ℕ) (hM : 0 < M) (lo : σ → ℤ) (N H : σ → ℕ)
          (hH : ∀ i, 0 < H i) (hHN : ∀ i, H i ≤ N i) (u v : σ → ℤ) (J : σ → ℕ),
          (∀ i, 0 < J i) → ∀ (hv : ∀ i, v i ≡ u i [ZMOD (M : ℤ)]),
          (∀ i, (M * (M * P)).Coprime (J i)) →
          ∀ (δ ε : ℝ), 0 ≤ δ → ε < 1 / 2 →
          (∀ i, 2 * (H i : ℝ) ≤ (M : ℝ) * A i * δ) →
          (∀ i, (u i : ℝ) - (M : ℝ) * A i ≤ (lo i : ℝ) ∧
            (lo i : ℝ) + (N i : ℝ) ≤ (u i : ℝ) + (M : ℝ) * A i) →
          (∑ i, ((Nat.lcm M (M * P) * J i : ℕ) : ℝ) / (H i : ℝ)) ≤ ε →
          let Q := comparableBoxPartitions N H hH hHN
          let c₀ := baseAuxiliaryBoxCell lo N Q (fun _ => M) (fun _ => M * P)
            (fun _ => Nat.mul_pos hM hP) u
          let c₁ := refinedAuxiliaryBoxCell lo N Q (fun _ => M) (fun _ => M * P) J
            (fun _ => Nat.mul_pos hM hP) u v hv
          let F : IntegerResidueBox lo (fun i => lo i + N i) (fun _ => (M : ℤ)) u → ℂ :=
            residueBoxStrideValue S.eval u M
          let G : IntegerResidueBox lo (fun i => lo i + N i) (fun i => (M * J i : ℕ)) v → ℂ :=
            residueBoxStrideValue S.eval u M
          ∃ k : AuxiliaryBoxLabels Q (fun _ => M) (fun _ => M * P) u,
            0 < (partitionCell c₀ k).card ∧ 0 < (partitionCell c₁ k).card ∧
            ∃ U : V.Niltest w, U.orbit = child ∧ U.UnitIntervalValued ∧ U.ComplexityLE cost ∧
              ‖(𝔼 x, F x) - (𝔼 x, G x)‖ - 8 * ε - 2 * (Real.exp ((p + 2) ^ C) * δ) ≤
                ‖(𝔼 x ∈ partitionCell c₀ k, residueBoxStrideValue U.eval u M x) -
                  (𝔼 x ∈ partitionCell c₁ k, residueBoxStrideValue U.eval u M x)‖

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct

noncomputable def FixedAffineResidueDescent {σ L K : Type*} [Fintype σ] [DecidableEq σ]
    [LieRing L] [LieAlgebra ℚ L] [LieRing K] [LieAlgebra ℚ K]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    [TopologicalSpace (ℝ ⊗[ℚ] K)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)] [T2Space (ℝ ⊗[ℚ] K)] {s d t e : ℕ}
    (D : RationalFilteredNilmanifold L s d)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (V : RationalFilteredNilmanifold K t e)
    (b : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group)
    (child : V.filtration.realification.PolynomialOrbit (fun _ : σ => 1))
    (p : ℝ) (q P : ℕ) (hP : 0 < P) (C a : ℕ) (cost : ℝ) : Prop :=
  ∀ (scale : ℤ) (shift : σ → ℤ),
    FixedResidueDescent D W V (fun _ : σ => 1)
      (D.filtration.realification.scalarAffineAdaptedHom (scale : ℚ) (fun i => (shift i : ℚ)) b)
      (V.filtration.realification.scalarAffineOrbitHom (scale : ℚ) (fun i => (shift i : ℚ)) child)
      p q P hP C a cost

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.TranslatedStabilityStep
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {σ ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem gradedFast_finrank_inf_lt (V U : LieSubalgebra ℚ F.AssociatedGraded)
    (eta : L →ₗ[ℚ] ℚ)
    (hU : ∀ x ∈ U, basisGradeProjection (F.associatedGradedBasis b ω hF) ω s x = x →
      F.gradedFrequency b ω hF eta x = 0)
    (hV : ∃ x ∈ V, basisGradeProjection (F.associatedGradedBasis b ω hF) ω s x = x ∧
      F.gradedFrequency b ω hF eta x ≠ 0) :
    finrank ℚ ↥(V ⊓ U) < finrank ℚ V := by
  let : FiniteDimensional ℚ F.AssociatedGraded :=
    (F.associatedGradedBasis b ω hF).finiteDimensional_of_finite
  change finrank ℚ ↥(V.toSubmodule ⊓ U.toSubmodule) < finrank ℚ V.toSubmodule
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne inf_le_left ?_
  intro heq
  obtain ⟨x, hx, hgrade, hnonzero⟩ := hV
  have hxinf : x ∈ V.toSubmodule ⊓ U.toSubmodule := heq.symm ▸ hx
  exact hnonzero (hU x hxinf.2 hgrade)

omit [Fintype ι] in
theorem exists_graded_top_frequency_ne_zero (V : LieSubalgebra ℚ F.AssociatedGraded)
    (eta : L →ₗ[ℚ] ℚ) (hV : ∃ x ∈ F.gradedRefiltrationLayer V s, eta x ≠ 0) :
    ∃ x ∈ V, basisGradeProjection (F.associatedGradedBasis b ω hF) ω s x = x ∧
      F.gradedFrequency b ω hF eta x ≠ 0 := by
  obtain ⟨v, hv, hne⟩ := hV
  obtain ⟨hvs, hvV⟩ := (F.mem_gradedRefiltrationLayer V s v).mp hv
  refine ⟨F.associatedGradedPieceMap s ⟨v, hvs⟩, hvV,
    F.associatedGradedPieceMap_grade_fixed b ω hF s ⟨v, hvs⟩, ?_⟩
  simpa only [F.gradedFrequency_top_piece b ω hF eta] using hne

theorem ControlledSymbolFactorization.exists_dimension_drop
    {eta : L →ₗ[ℚ] ℚ} {T : σ → ℝ}
    {X : F.RealPolynomialSymbolGroup (fun _ : σ => 1)} {p : ℝ}
    (h : F.ControlledSymbolFactorization b ω hF eta T X p)
    (V : LieSubalgebra ℚ F.AssociatedGraded)
    (hV : ∃ x ∈ F.gradedRefiltrationLayer V s, eta x ≠ 0) :
    ∃ (l : ℕ) (U : LieSubalgebra ℚ F.AssociatedGraded) (u : ι → F.AssociatedGraded),
      0 < l ∧ (l : ℝ) ≤ Real.exp p ∧ Submodule.span ℚ (Set.range u) = U.toSubmodule ∧
      BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω U.toSubmodule ∧
      (∀ i j, rationalLogHeight ((F.associatedGradedBasis b ω hF).repr (u i) j) ≤ p) ∧
      (∀ x ∈ U, basisGradeProjection (F.associatedGradedBasis b ω hF) ω s x = x →
        F.gradedFrequency b ω hF eta x = 0) ∧
      finrank ℚ ↥(V ⊓ U) < finrank ℚ V ∧ F.SymbolFactorizationIn b ω hF T X p l U := by
  obtain ⟨l, U, u, hl, hlp, hspan, hgraded, hheight, hkill, hfactor⟩ :=
    ControlledSymbolFactorization.exists_in F b ω hF h
  exact ⟨l, U, u, hl, hlp, hspan, hgraded, hheight, hkill,
    F.gradedFast_finrank_inf_lt b ω hF V U eta hkill
      (F.exists_graded_top_frequency_ne_zero b ω hF V eta hV), hfactor⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

open Module CircleFourier NilpotentLieFiltration
open scoped TensorProduct BigOperators

theorem exists_translated_stability_step (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [Fintype σ] [DecidableEq σ]
      [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) (ω : Fin d → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
      (p q rho : ℝ), 0 ≤ p → p ≤ q → (Fintype.card σ : ℝ) ≤ q →
      verticalDecompositionBudget p ≤ q → 0 < rho → rho⁻¹ ≤ Real.exp p →
      ∀ (T : D.Niltest (fun _ : σ => 1)), T.UnitIntervalValued → T.ComplexityLE p →
      ∀ (V : LieSubalgebra ℚ D.filtration.AssociatedGraded)
        {β : Type*} (origin : β → σ → ℤ) (lengths : β → σ → ℕ),
      (∀ a i, 0 < lengths a i) →
      (∀ a i, Real.exp ((q + C) ^ C) ≤ (lengths a i : ℝ)) →
      (∃ (a : β) (l : ℕ) (U : LieSubalgebra ℚ D.filtration.AssociatedGraded)
          (u : Fin d → D.filtration.AssociatedGraded),
        0 < l ∧ (l : ℝ) ≤ Real.exp ((q + C) ^ C) ∧
        Submodule.span ℚ (Set.range u) = U.toSubmodule ∧
        BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis ω hF) ω U.toSubmodule ∧
        (∀ i j, rationalLogHeight ((D.filtration.associatedGradedBasis D.basis ω hF).repr (u i) j) ≤
          (q + C) ^ C) ∧
        finrank ℚ ↥(V ⊓ U) < finrank ℚ V ∧
        D.filtration.SymbolFactorizationIn D.basis ω hF (fun i => (lengths a i : ℝ))
          (T.symbol D.basis ω hF) ((q + C) ^ C) l U) ∨
      (∃ S : D.Niltest (fun _ : σ => 1),
        S.UnitIntervalValued ∧ S.ComplexityLE p ∧ S.orbit = T.orbit ∧
        (∀ z : D.RealGroup, z.coord ∈ (D.filtration.gradedRefiltrationLayer V s).baseChange ℝ →
          ∀ x, S.observable (z • x) = S.observable x) ∧
        ∀ a, ‖(𝔼 x ∈ translatedIntegerBox (origin a) (lengths a), T.eval x) -
          (𝔼 x ∈ translatedIntegerBox (origin a) (lengths a), S.eval x)‖ ≤
            2 * rho + Real.exp (verticalDecompositionBudget p - q)) := by
  classical
  obtain ⟨C, hC, hstep⟩ := exists_translated_step_drop s hs
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ _ _ d _ _ _ _ D ω hF p q rho hp hpq hσ hfreq hrho hrhop
    T hunit hTc V β origin lengths hlength hlarge
  obtain ⟨J, inst, eta, U, hcard, hheight, hU, hvertical, _, _, happrox, _⟩ :=
    T.exists_controlled_vertical_decomposition hp hTc rho hrho hrhop
  let := inst
  let K := D.filtration.gradedRefiltrationLayer V s
  by_cases hevent : ∃ (j : J) (a : β),
      Real.exp (-q) < ‖𝔼 x ∈ translatedIntegerBox (origin a) (lengths a), (U j).eval x‖ ∧
      ∃ v ∈ K, eta j v ≠ 0
  · left
    obtain ⟨j, a, hbias, hnonzero⟩ := hevent
    have hfactor := hstep D ω hF q (hp.trans hpq) hσ (U j) ((hU j).1.mono hpq)
      (eta j) (fun i => (hheight j i).trans hfreq) (hvertical j)
      (origin a) (lengths a) (hlength a) (hlarge a) hbias.le
    have hsymbol : (U j).symbol D.basis ω hF = T.symbol D.basis ω hF := by
      unfold RationalFilteredNilmanifold.Niltest.symbol
      apply congrArg (D.filtration.realPolynomialSymbolHom D.basis ω hF (fun _ => 1))
      apply NilpotentLieBCHGroup.ext
      apply Subtype.ext
      exact congrArg (fun o : D.filtration.realification.PolynomialOrbit (fun _ : σ => 1) => o.log)
        (hU j).2
    rw [hsymbol] at hfactor
    obtain ⟨l, W, u, hl, hlp, hspan, hgraded, hheightW, _hkill, hdim, hfixed⟩ :=
      ControlledSymbolFactorization.exists_dimension_drop D.filtration D.basis ω hF hfactor V hnonzero
    exact ⟨a, l, W, u, hl, hlp, hspan, hgraded, hheightW, hdim, hfixed⟩
  · right
    have hkill : ∀ j, (∃ a, Real.exp (-q) <
        ‖𝔼 x ∈ translatedIntegerBox (origin a) (lengths a), (U j).eval x‖) →
        ∀ v ∈ K, eta j v = 0 := by
      intro j ⟨a, ha⟩ v hv
      by_contra hne
      exact hevent ⟨j, a, ha, v, hv, hne⟩
    have hboxes (a : β) : (translatedIntegerBox (origin a) (lengths a)).Nonempty := by
      refine ⟨origin a, (mem_translatedIntegerBox (origin a) (lengths a) (origin a)).mpr ?_⟩
      intro i
      have hi := hlength a i
      exact ⟨le_rfl, by omega⟩
    obtain ⟨S, hS, hSc, hSo, hinv, herr⟩ := T.exists_finset_kernel_projection_family
      hunit hTc K (D.filtration.gradedRefiltrationLayer_le V s) eta U (fun j => (hU j).2)
      hvertical (fun a => translatedIntegerBox (origin a) (lengths a)) hboxes
      (fun _ => Real.exp (-q)) hrho.le (fun _ => (Real.exp_pos _).le)
      (fun x => by simpa only [norm_sub_rev] using happrox x) hkill
    refine ⟨S, hS, hSc, hSo, hinv, ?_⟩
    intro a
    apply (herr a).trans
    apply add_le_add le_rfl
    calc
      (Fintype.card J : ℝ) * Real.exp (-q) ≤
          Real.exp (verticalDecompositionBudget p) * Real.exp (-q) :=
        mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
      _ = Real.exp (verticalDecompositionBudget p - q) := by rw [← Real.exp_add, sub_eq_add_neg]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.HalfResidueDescent
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_residue_descent_precision (C : ℕ) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ p : ℝ, 0 ≤ p → ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 → Δ⁻¹ ≤ Real.exp p →
      ∃ ε δ : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ 0 < δ ∧ δ ≤ 1 ∧
        ε⁻¹ ≤ Real.exp ((p + 2) ^ K) ∧ δ⁻¹ ≤ Real.exp ((p + 2) ^ K) ∧
        8 * ε + 2 * (Real.exp ((p + 2) ^ C) * δ) = Δ / 2 := by
  let B : Polynomial ℕ := (Polynomial.X + 2) ^ C + Polynomial.X + Polynomial.C 32
  obtain ⟨K, hK, hbudget⟩ := exists_natPolynomial_fixed_power_budget B
  refine ⟨K, hK, ?_⟩
  intro p hp Δ hΔ hΔone hΔinv
  let E := Real.exp ((p + 2) ^ C)
  let ε := Δ / 32
  let δ := Δ / (8 * E)
  have hE : 0 < E := Real.exp_pos _
  have hEone : 1 ≤ E := Real.one_le_exp (pow_nonneg (by linarith) _)
  have hε : 0 < ε := div_pos hΔ (by norm_num)
  have hδ : 0 < δ := div_pos hΔ (mul_pos (by norm_num) hE)
  have htotal : (p + 2) ^ C + p + 32 ≤ (p + 2) ^ K := by
    simpa [B, Polynomial.eval₂_pow] using hbudget p hp
  have hεinv : ε⁻¹ = 32 * Δ⁻¹ := by
    change (Δ / 32)⁻¹ = 32 * Δ⁻¹
    rw [inv_div, div_eq_mul_inv]
  have hδinv : δ⁻¹ = 8 * E * Δ⁻¹ := by
    change (Δ / (8 * E))⁻¹ = 8 * E * Δ⁻¹
    rw [inv_div, div_eq_mul_inv]
  have h32 : (32 : ℝ) ≤ Real.exp 32 := by linarith [Real.add_one_le_exp (32 : ℝ)]
  have h8 : (8 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
  have hεbound : ε⁻¹ ≤ Real.exp ((p + 2) ^ K) := by
    rw [hεinv]
    calc
      32 * Δ⁻¹ ≤ 32 * Real.exp p := mul_le_mul_of_nonneg_left hΔinv (by norm_num)
      _ ≤ Real.exp 32 * Real.exp p := mul_le_mul_of_nonneg_right h32 (Real.exp_nonneg _)
      _ = Real.exp (32 + p) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [pow_nonneg (by linarith : 0 ≤ p + 2) C])
  have hδbound : δ⁻¹ ≤ Real.exp ((p + 2) ^ K) := by
    rw [hδinv]
    calc
      8 * E * Δ⁻¹ ≤ 8 * E * Real.exp p := mul_le_mul_of_nonneg_left hΔinv (by positivity)
      _ ≤ Real.exp 8 * E * Real.exp p := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h8 hE.le) (Real.exp_nonneg _)
      _ = Real.exp (8 + (p + 2) ^ C + p) := by
        dsimp only [E]
        rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hcancel : E * δ = Δ / 8 := by
    dsimp only [δ]
    field_simp
  refine ⟨ε, δ, hε, ?_, hδ, ?_, hεbound, hδbound, ?_⟩
  · dsimp only [ε]
    linarith
  · apply (div_le_one (mul_pos (by norm_num) hE)).mpr
    linarith
  · change 8 * ε + 2 * (E * δ) = Δ / 2
    rw [hcancel]
    dsimp only [ε]
    ring

end Erdos3

end

section

namespace Erdos3

theorem exists_residue_event_descent_precision (C : ℕ) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ p : ℝ, 0 ≤ p → ∀ Δ : ℝ,
      0 < Δ → Δ ≤ 1 → Δ⁻¹ ≤ Real.exp p →
      ∃ rho q ε δ : ℝ,
        p + 16 ≤ q ∧ verticalDecompositionBudget (p + 16) ≤ q ∧ q ≤ (p + 2) ^ K ∧
        0 < rho ∧ rho⁻¹ ≤ Real.exp (p + 16) ∧
        0 < ε ∧ ε < 1 / 2 ∧ 0 < δ ∧ δ ≤ 1 ∧
        ε⁻¹ ≤ Real.exp ((p + 2) ^ K) ∧ δ⁻¹ ≤ Real.exp ((p + 2) ^ K) ∧
        2 * (2 * rho + Real.exp (verticalDecompositionBudget (p + 16) - q)) ≤ Δ / 2 ∧
        8 * ε + 2 * (Real.exp (((p + 16) + 2) ^ C) * δ) = Δ / 4 := by
  obtain ⟨C₀, _, hvertical⟩ := exists_verticalDecompositionBudget_bound
  obtain ⟨K₀, _, hprecision⟩ := exists_residue_descent_precision C
  let P : Polynomial ℕ := (Polynomial.X + 18) ^ K₀ +
    (Polynomial.X + Polynomial.C (16 + C₀)) ^ C₀ + Polynomial.X + 32
  obtain ⟨K, hK, hbudget⟩ := exists_natPolynomial_fixed_power_budget P
  refine ⟨K, hK, ?_⟩
  intro p hp Δ hΔ hΔone hΔinv
  have hp16 : 0 ≤ p + 16 := by linarith
  have h16 : (16 : ℝ) ≤ Real.exp 16 := by linarith [Real.add_one_le_exp (16 : ℝ)]
  have hdouble : (Δ / 2)⁻¹ ≤ Real.exp (p + 16) := by
    rw [inv_div, div_eq_mul_inv]
    calc
      2 * Δ⁻¹ ≤ 2 * Real.exp p := mul_le_mul_of_nonneg_left hΔinv (by norm_num)
      _ ≤ Real.exp 16 * Real.exp p := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
      _ = Real.exp (p + 16) := by rw [← Real.exp_add]; congr 1; ring
  obtain ⟨ε, δ, hε, hεhalf, hδ, hδone, hεbound, hδbound, herror⟩ :=
    hprecision (p + 16) hp16 (Δ / 2) (by positivity) (by linarith) hdouble
  let rho := Δ / 16
  let q := verticalDecompositionBudget (p + 16) + p + 32
  have hfreq0 : 0 ≤ verticalDecompositionBudget (p + 16) :=
    verticalDecompositionBudget_nonneg hp16
  have hpoly : (p + 18) ^ K₀ + (p + (16 + C₀ : ℕ)) ^ C₀ + p + 32 ≤ (p + 2) ^ K := by
    simpa [P, Polynomial.eval₂_pow] using hbudget p hp
  have hfreq : verticalDecompositionBudget (p + 16) ≤ (p + (16 + C₀ : ℕ)) ^ C₀ := by
    simpa [Nat.cast_add, Nat.cast_ofNat, add_assoc] using hvertical (p + 16) hp16
  have hpow : ((p + 16) + 2) ^ K₀ ≤ (p + 2) ^ K := by
    have hother : 0 ≤ (p + (16 + C₀ : ℕ)) ^ C₀ := by positivity
    have heq : (p + 16) + 2 = p + 18 := by ring
    rw [heq]
    linarith
  have hq : q ≤ (p + 2) ^ K := by
    have hother : 0 ≤ (p + 18) ^ K₀ := by positivity
    dsimp only [q]
    linarith
  have hrho : rho⁻¹ ≤ Real.exp (p + 16) := by
    change (Δ / 16)⁻¹ ≤ Real.exp (p + 16)
    rw [inv_div, div_eq_mul_inv]
    calc
      16 * Δ⁻¹ ≤ 16 * Real.exp p := mul_le_mul_of_nonneg_left hΔinv (by norm_num)
      _ ≤ Real.exp 16 * Real.exp p := mul_le_mul_of_nonneg_right h16 (Real.exp_nonneg _)
      _ = Real.exp (p + 16) := by rw [← Real.exp_add]; congr 1; ring
  have hsmall : Real.exp (-p) ≤ Δ := by
    rw [Real.exp_neg]
    exact (inv_le_comm₀ hΔ (Real.exp_pos p)).mp hΔinv
  have h32 : (8 : ℝ) ≤ Real.exp 32 := by linarith [Real.add_one_le_exp (32 : ℝ)]
  have htail : Real.exp (-32 : ℝ) ≤ 1 / 8 := by
    rw [Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8) h32
  have htailbound : Real.exp (verticalDecompositionBudget (p + 16) - q) ≤ Δ / 8 := by
    have heq : verticalDecompositionBudget (p + 16) - q = -p + (-32) := by
      dsimp only [q]
      ring
    rw [heq, Real.exp_add]
    calc
      Real.exp (-p) * Real.exp (-32) ≤ Δ * (1 / 8) :=
        mul_le_mul hsmall htail (Real.exp_nonneg _) hΔ.le
      _ = _ := by ring
  refine ⟨rho, q, ε, δ, ?_, ?_, hq, by dsimp only [rho]; positivity, hrho,
    hε, hεhalf, hδ, hδone, hεbound.trans (Real.exp_le_exp.mpr hpow),
    hδbound.trans (Real.exp_le_exp.mpr hpow), ?_, ?_⟩
  · dsimp only [q]
    linarith
  · dsimp only [q]
    linarith
  · dsimp only [rho]
    linarith
  · linarith

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem residue_descent_size_bounds {σ : Type*} [Fintype σ]
    (N : σ → ℕ) (M P : ℕ) (J : σ → ℕ) (E Q ε δ : ℝ)
    (hE : 1 ≤ E) (hQ : Q ≤ E) (hM : (M : ℝ) ≤ E) (hP : (P : ℝ) ≤ E)
    (hJ : ∀ i, (J i : ℝ) ≤ E) (hcard : (Fintype.card σ : ℝ) ≤ E)
    (hε : 0 < ε) (hδ : 0 < δ) (hεinv : ε⁻¹ ≤ E) (hδinv : δ⁻¹ ≤ E)
    (hN : ∀ i, 8 * E ^ 6 ≤ (N i : ℝ)) :
    (∀ i, ((M * J i : ℕ) : ℝ) * (Q + 1) ≤ (N i : ℝ)) ∧
    (∀ i, 8 ≤ δ * (N i : ℝ)) ∧
    (∑ i, ((Nat.lcm M (M * P) * J i : ℕ) : ℝ) / (N i : ℝ)) ≤ δ * ε / 8 := by
  have hE0 : 0 < E := by linarith
  have hsize0 : 0 < 8 * E ^ 6 := by positivity
  have hN0 : ∀ i, 0 < (N i : ℝ) := fun i => hsize0.trans_le (hN i)
  have hεlower : E⁻¹ ≤ ε := (inv_le_comm₀ hε hE0).mp hεinv
  have hδlower : E⁻¹ ≤ δ := (inv_le_comm₀ hδ hE0).mp hδinv
  have hδmul : 1 ≤ δ * E :=
    (div_le_iff₀ hE0).mp (by simpa only [one_div] using hδlower)
  have hE16 : E ≤ E ^ 6 := by
    simpa only [pow_one] using pow_le_pow_right₀ hE (by norm_num : 1 ≤ 6)
  have hE36 : E ^ 3 ≤ E ^ 6 := pow_le_pow_right₀ hE (by norm_num : 3 ≤ 6)
  have hpair : ∀ i, ((M * J i : ℕ) : ℝ) ≤ E ^ 2 := by
    intro i
    simpa only [Nat.cast_mul, pow_two] using
      mul_le_mul hM (hJ i) (Nat.cast_nonneg (J i)) hE0.le
  have hlcm : Nat.lcm M (M * P) = M * P :=
    Nat.lcm_eq_right_iff_dvd.mpr (Nat.dvd_mul_right M P)
  have htriple : ∀ i, ((Nat.lcm M (M * P) * J i : ℕ) : ℝ) ≤ E ^ 3 := by
    intro i
    rw [hlcm, Nat.cast_mul, Nat.cast_mul]
    calc
      (M : ℝ) * P * J i ≤ (E * E) * E :=
        mul_le_mul (mul_le_mul hM hP (Nat.cast_nonneg P) hE0.le)
          (hJ i) (Nat.cast_nonneg (J i)) (by positivity)
      _ = E ^ 3 := by ring
  refine ⟨?_, ?_, ?_⟩
  · intro i
    calc
      ((M * J i : ℕ) : ℝ) * (Q + 1) ≤ ((M * J i : ℕ) : ℝ) * (E + 1) :=
        mul_le_mul_of_nonneg_left (add_le_add hQ (le_refl 1)) (Nat.cast_nonneg _)
      _ ≤ E ^ 2 * (E + 1) := mul_le_mul_of_nonneg_right (hpair i) (by positivity)
      _ ≤ E ^ 2 * (2 * E) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * E ^ 3 := by ring
      _ ≤ 8 * E ^ 6 := by nlinarith [pow_nonneg hE0.le 6]
      _ ≤ (N i : ℝ) := hN i
  · intro i
    have hn : 8 * E ≤ (N i : ℝ) :=
      (mul_le_mul_of_nonneg_left hE16 (by norm_num)).trans (hN i)
    calc
      8 ≤ δ * (8 * E) := by nlinarith
      _ ≤ δ * (N i : ℝ) := mul_le_mul_of_nonneg_left hn hδ.le
  · have hterm : ∀ i, ((Nat.lcm M (M * P) * J i : ℕ) : ℝ) / (N i : ℝ) ≤
        E ^ 3 / (8 * E ^ 6) := by
      intro i
      exact (div_le_div_of_nonneg_right (htriple i) (hN0 i).le).trans
        (div_le_div_of_nonneg_left (by positivity) hsize0 (hN i))
    calc
      (∑ i, ((Nat.lcm M (M * P) * J i : ℕ) : ℝ) / (N i : ℝ)) ≤
          ∑ _ : σ, E ^ 3 / (8 * E ^ 6) := Finset.sum_le_sum (fun i _ => hterm i)
      _ = (Fintype.card σ : ℝ) * (E ^ 3 / (8 * E ^ 6)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ E * (E ^ 3 / (8 * E ^ 6)) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = E⁻¹ * E⁻¹ / 8 := by field_simp
      _ ≤ δ * ε / 8 := div_le_div_of_nonneg_right
        (mul_le_mul hδlower hεlower (by positivity) hδ.le) (by norm_num)

end Erdos3

end

section

namespace Erdos3

theorem exists_separated_residue_precision :
    ∃ Kevent : ℕ, 2 ≤ Kevent ∧ ∀ C : ℕ, ∃ Kfreeze : ℕ, 2 ≤ Kfreeze ∧
      ∀ p : ℝ, 0 ≤ p → ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 → Δ⁻¹ ≤ Real.exp p →
      ∃ rho q : ℝ,
        p + 16 ≤ q ∧ verticalDecompositionBudget (p + 16) ≤ q ∧ q ≤ (p + 2) ^ Kevent ∧
        0 < rho ∧ rho⁻¹ ≤ Real.exp (p + 16) ∧
        2 * (2 * rho + Real.exp (verticalDecompositionBudget (p + 16) - q)) ≤ Δ / 2 ∧
        ∀ work : ℝ, p + 16 ≤ work → ∃ ε δ : ℝ,
          0 < ε ∧ ε < 1 / 2 ∧ 0 < δ ∧ δ ≤ 1 ∧
          ε⁻¹ ≤ Real.exp ((work + 2) ^ Kfreeze) ∧ δ⁻¹ ≤ Real.exp ((work + 2) ^ Kfreeze) ∧
          8 * ε + 2 * (Real.exp ((work + 2) ^ C) * δ) = Δ / 4 := by
  obtain ⟨Kevent, hKevent, hevent⟩ := exists_residue_event_descent_precision 0
  refine ⟨Kevent, hKevent, ?_⟩
  intro C
  obtain ⟨Kfreeze, hKfreeze, hfreeze⟩ := exists_residue_descent_precision C
  refine ⟨Kfreeze, hKfreeze, ?_⟩
  intro p hp Δ hΔ hΔone hΔinv
  obtain ⟨rho, q, _, _, hpq, hfreq, hq, hrho, hrhop, _, _, _, _, _, _, hprojection, _⟩ :=
    hevent p hp Δ hΔ hΔone hΔinv
  refine ⟨rho, q, hpq, hfreq, hq, hrho, hrhop, hprojection, ?_⟩
  intro work hwork
  have h16 : (2 : ℝ) ≤ Real.exp 16 := by linarith [Real.add_one_le_exp (16 : ℝ)]
  have hdouble : (Δ / 2)⁻¹ ≤ Real.exp work := by
    rw [inv_div, div_eq_mul_inv]
    calc
      2 * Δ⁻¹ ≤ 2 * Real.exp p := mul_le_mul_of_nonneg_left hΔinv (by norm_num)
      _ ≤ Real.exp 16 * Real.exp p := mul_le_mul_of_nonneg_right h16 (Real.exp_nonneg _)
      _ = Real.exp (p + 16) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp work := Real.exp_le_exp.mpr hwork
  obtain ⟨ε, δ, hε, hεhalf, hδ, hδone, hεbound, hδbound, herror⟩ :=
    hfreeze work (by linarith) (Δ / 2) (by positivity) (by linarith) hdouble
  exact ⟨ε, δ, hε, hεhalf, hδ, hδone, hεbound, hδbound, by linarith⟩

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct BigOperators NNReal

theorem exists_fixed_child_residue_descent (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [Fintype σ] [DecidableEq σ]
      [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L (s + 1) d) (w : σ → ℕ),
      (∀ i, 0 < w i) → ∀ p : ℝ, 0 ≤ p → D.GeometryComplexityLE p →
      (Fintype.card σ : ℝ) ≤ p → ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
      ∃ (P : ℕ) (hP : 0 < P), (P : ℝ) ≤ Real.exp ((p + 2) ^ C) ∧
      ∀ (W : LieSubalgebra ℚ D.filtration.AssociatedGraded) {e n : ℕ}
        (E : RationalFilteredNilmanifold (D.filtration.gradedRefiltrationSubalgebra W) (s + 1) e)
        (Q : RationalFilteredNilmanifold
          ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ E.filtration.layerIdeal (s + 1)) s n)
        (_hEF : E.filtration = D.filtration.gradedRefiltration W)
        (_hQF : Q.filtration = E.filtration.quotientTop)
        (b : (D.filtration.realification.adaptedPolynomialFiltration w).Group),
        (∀ α, coefficients (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α ∈
          D.filtration.realGradedRefiltrationLayer W (Finsupp.weight w α)) →
        coefficients (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 →
        ∀ cost : ℝ, 0 ≤ cost → SingleRefilteredRecoveryFamily D W E Q p q C cost →
        let H := D.filtration.gradedRefiltrationSubalgebra W
        let N := H ⧸ E.filtration.layerIdeal (s + 1)
        let := moduleTopology ℝ (ℝ ⊗[ℚ] N)
        let := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] N)
        let := realification_moduleTopology_t2 Q.basis
        let T := Q.raiseStep (Nat.le_succ s)
        ∃ Λ : Subgroup T.filtration.Group, Λ ≤ T.lattice ∧
          (Λ.subgroupOf T.lattice).Characteristic ∧ (Λ.subgroupOf T.lattice).Normal ∧
          (Λ.subgroupOf T.lattice).FiniteIndex ∧ (Λ.relIndex T.lattice : ℝ) ≤ Real.exp cost ∧
          ∃ (B : ℕ) (hB : 0 < B)
            (hin : scaledIntegerGrid B ⊆ bchSubgroupCoordinates Q.basis Λ)
            (hout : bchSubgroupCoordinates Q.basis Λ ⊆ denominatorGrid B),
            let V := Q.loweredCover (Nat.le_succ s) Λ B hB hin hout
            V.filtration = Q.filtration ∧ V.lattice ≤ Q.lattice ∧ V.GeometryComplexityLE cost ∧
            ∃ child : V.filtration.realification.PolynomialOrbit w,
              DegreeLE w s child.log ∧
              FixedResidueDescent D W V w b child p q P hP C a (cost + 4) := by
  obtain ⟨C, hC, hfreezing⟩ := Niltest.exists_auxiliary_frozen_discrepancy (s + 1) a
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ _ _ _ _ _ _ d D w hw p hp hD hσ q hq hqp
  obtain ⟨P, hP, hPb, hfreeze⟩ := hfreezing D w hw p hp hD hσ q hq hqp
  refine ⟨P, hP, hPb, ?_⟩
  intro W e n E Q hEF hQF b hb hb0 cost hcost hfamily H N _ _ _ T
  obtain ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex, B, hB, hin, hout, hVF, hVL, hV,
    child, hdegree, hrealize⟩ :=
    SingleRefilteredRecoveryFamily.exists_fixed_child D W E Q hEF hQF w hw b hb hb0 hcost hfamily
  let V := Q.loweredCover (Nat.le_succ s) Λ B hB hin hout
  refine ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex, B, hB, hin, hout, hVF, hVL, hV,
    child, hdegree, ?_⟩
  change FixedResidueDescent D W V w b child p q P hP C a (cost + 4)
  intro S hS hunit hinvariant slow rational κ hκ hprod hgrid A hA hslow M hM lo length width
    hwidth hwidthN u v J hJ hv hcop δ ε hδ hε hsize hphysical hsmall cells c₀ c₁ F G
  obtain ⟨k, hk₀, hk₁, l₀, r₀, hl₀, hr₀, hgap⟩ :=
    hfreeze S hS hunit slow b rational κ hκ hprod hgrid A hA hslow
      M hM lo length width hwidth hwidthN u v J hJ hv hcop δ ε hδ hε hsize hphysical hsmall
  have hℓ : (S.lipBound : ℝ) ≤ Real.exp p := by
    linarith [S.observable_budget hS, S.normBound.coe_nonneg]
  have hreal := hrealize l₀ r₀ hl₀ hr₀ S.observable S.lipBound hℓ S.lipschitz hunit hinvariant
  obtain ⟨U, hU, hunitU, hcostU, hgapU⟩ := hreal.transfer_discrepancy
    (partitionCell c₀ k) (partitionCell c₁ k)
    (fun x => commonStrideIndex u M (fun i => (x i).val))
    (fun x => commonStrideIndex u M (fun i => (x i).val)) hgap
  exact ⟨k, hk₀, hk₁, U, hU, hunitU, hcostU, hgapU⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct BigOperators

theorem FixedResidueDescent.half_discrepancy
    {σ L K : Type*} [Fintype σ] [DecidableEq σ]
    [LieRing L] [LieAlgebra ℚ L] [LieRing K] [LieAlgebra ℚ K]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    [TopologicalSpace (ℝ ⊗[ℚ] K)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)] [T2Space (ℝ ⊗[ℚ] K)] {s d t e : ℕ}
    {D : RationalFilteredNilmanifold L s d}
    {W : LieSubalgebra ℚ D.filtration.AssociatedGraded}
    {V : RationalFilteredNilmanifold K t e} {w : σ → ℕ}
    {b : (D.filtration.realification.adaptedPolynomialFiltration w).Group}
    {child : V.filtration.realification.PolynomialOrbit w}
    {p cost : ℝ} {q P C a : ℕ} {hP : 0 < P}
    (hdesc : FixedResidueDescent D W V w b child p q P hP C a cost)
    (S : D.Niltest w) (hS : S.ComplexityLE p) (hunit : S.UnitIntervalValued)
    (hinvariant : ∀ z : D.RealGroup, z.coord ∈ D.filtration.realGradedRefiltrationLayer W s →
      ∀ x, S.observable (z • x) = S.observable x)
    (E R : (D.filtration.realification.adaptedPolynomialFiltration w).Group)
    (κ : D.RealGroup) (hκ : κ ∈ D.realLattice)
    (hprod : E * b * R * D.filtration.realification.adaptedConstantGroupHom w κ =
      ⟨⟨S.orbit.log, S.orbit.property⟩⟩)
    (hgrid : D.filtration.PolynomialRationalGrid D.basis w q R)
    (A : σ → ℝ) (hA : ∀ i, 0 < A i)
    (hE : D.filtration.PolynomialSlowBound D.basis w A (Real.exp ((p + 2) ^ a)) E)
    (M : ℕ) (hM : 0 < M) (lo : σ → ℤ) (N : σ → ℕ) (u v : σ → ℤ) (J : σ → ℕ)
    (hJ : ∀ i, 0 < J i) (hv : ∀ i, v i ≡ u i [ZMOD (M : ℤ)])
    (hcop : ∀ i, (M * (M * P)).Coprime (J i)) (Δ ε δ : ℝ)
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hε : ε < 1 / 2)
    (hprecision : 8 * ε + 2 * (Real.exp ((p + 2) ^ C) * δ) ≤ Δ / 2)
    (hlarge : ∀ i, 8 ≤ δ * (N i : ℝ))
    (hphysical : ∀ i, (u i : ℝ) - (M : ℝ) * A i ≤ (lo i : ℝ) ∧
      (lo i : ℝ) + (N i : ℝ) ≤ (u i : ℝ) + (M : ℝ) * A i)
    (hcount : (∑ i, ((Nat.lcm M (M * P) * J i : ℕ) : ℝ) / (N i : ℝ)) ≤ δ * ε / 8)
    (hgap : Δ ≤
      ‖(𝔼 x : IntegerResidueBox lo (fun i => lo i + N i) (fun _ => (M : ℤ)) u,
          residueBoxStrideValue S.eval u M x) -
        (𝔼 x : IntegerResidueBox lo (fun i => lo i + N i) (fun i => (M * J i : ℕ)) v,
          residueBoxStrideValue S.eval u M x)‖) :
    ∃ (H : σ → ℕ) (hH : ∀ i, 0 < H i) (hHN : ∀ i, H i ≤ N i),
      (∀ i, δ * (N i : ℝ) / 8 ≤ (H i : ℝ)) ∧
      (∀ i, (H i : ℝ) ≤ δ * (N i : ℝ) / 4) ∧
      let Q := comparableBoxPartitions N H hH hHN
      let c₀ := baseAuxiliaryBoxCell lo N Q (fun _ => M) (fun _ => M * P)
        (fun _ => Nat.mul_pos hM hP) u
      let c₁ := refinedAuxiliaryBoxCell lo N Q (fun _ => M) (fun _ => M * P) J
        (fun _ => Nat.mul_pos hM hP) u v hv
      ∃ k : AuxiliaryBoxLabels Q (fun _ => M) (fun _ => M * P) u,
        0 < (partitionCell c₀ k).card ∧ 0 < (partitionCell c₁ k).card ∧
        ∃ U : V.Niltest w, U.orbit = child ∧ U.UnitIntervalValued ∧ U.ComplexityLE cost ∧
          Δ / 2 ≤
            ‖(𝔼 x ∈ partitionCell c₀ k, residueBoxStrideValue U.eval u M x) -
              (𝔼 x ∈ partitionCell c₁ k, residueBoxStrideValue U.eval u M x)‖ := by
  have hsize : ∀ i, (N i : ℝ) ≤ 2 * (M : ℝ) * A i := by
    intro i
    linarith [(hphysical i).1, (hphysical i).2]
  obtain ⟨H, hH, hHN, hlo, hhi, hfreeze, hcounts⟩ := exists_descent_partition_lengths N M A δ hδ hδone
    hsize hlarge (fun i => ((Nat.lcm M (M * P) * J i : ℕ) : ℝ))
    (fun _ => Nat.cast_nonneg _) ε hcount
  refine ⟨H, hH, hHN, hlo, hhi, ?_⟩
  intro Q c₀ c₁
  obtain ⟨k, hk₀, hk₁, U, hU, hunitU, hcostU, hchild⟩ := hdesc S hS hunit hinvariant
    E R κ hκ hprod hgrid A hA hE M hM lo N H hH hHN u v J hJ hv hcop
    δ ε hδ.le hε hfreeze hphysical hcounts
  refine ⟨k, hk₀, hk₁, U, hU, hunitU, hcostU, ?_⟩
  linarith

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ResidueEventOrDescent
noncomputable section
namespace OAI

section

namespace Erdos3

open Module CircleFourier NilpotentLieFiltration
open scoped TensorProduct BigOperators

theorem exists_affine_stability_step (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ τ L : Type*} [Fintype τ] [DecidableEq τ]
      [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) (ω : Fin d → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
      (p q rho : ℝ), 0 ≤ p → p ≤ q → (Fintype.card τ : ℝ) ≤ q →
      verticalDecompositionBudget p ≤ q → 0 < rho → rho⁻¹ ≤ Real.exp p →
      ∀ (T : D.Niltest (fun _ : σ => 1)), T.UnitIntervalValued → T.ComplexityLE p →
      ∀ (V : LieSubalgebra ℚ D.filtration.AssociatedGraded)
        {β : Type*} (A : β → σ → τ → ℤ) (b : β → σ → ℤ)
        (origin : β → τ → ℤ) (lengths : β → τ → ℕ),
      (∀ a i, 0 < lengths a i) →
      (∀ a i, Real.exp ((q + C) ^ C) ≤ (lengths a i : ℝ)) →
      (∃ (a : β) (l : ℕ) (U : LieSubalgebra ℚ D.filtration.AssociatedGraded)
          (u : Fin d → D.filtration.AssociatedGraded),
        0 < l ∧ (l : ℝ) ≤ Real.exp ((q + C) ^ C) ∧
        Submodule.span ℚ (Set.range u) = U.toSubmodule ∧
        BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis ω hF) ω U.toSubmodule ∧
        (∀ i j, rationalLogHeight ((D.filtration.associatedGradedBasis D.basis ω hF).repr (u i) j) ≤
          (q + C) ^ C) ∧
        finrank ℚ ↥(V ⊓ U) < finrank ℚ V ∧
        D.filtration.SymbolFactorizationIn D.basis ω hF (fun i => (lengths a i : ℝ))
          ((T.affinePullback (A a) (b a)).symbol D.basis ω hF) ((q + C) ^ C) l U) ∨
      (∃ S : D.Niltest (fun _ : σ => 1),
        S.UnitIntervalValued ∧ S.ComplexityLE p ∧ S.orbit = T.orbit ∧
        (∀ z : D.RealGroup, z.coord ∈ (D.filtration.gradedRefiltrationLayer V s).baseChange ℝ →
          ∀ x, S.observable (z • x) = S.observable x) ∧
        ∀ a, ‖(𝔼 x ∈ translatedIntegerBox (origin a) (lengths a),
            (T.affinePullback (A a) (b a)).eval x) -
          (𝔼 x ∈ translatedIntegerBox (origin a) (lengths a),
            (S.affinePullback (A a) (b a)).eval x)‖ ≤
              2 * rho + Real.exp (verticalDecompositionBudget p - q)) := by
  classical
  obtain ⟨C, hC, hstep⟩ := exists_translated_step_drop s hs
  refine ⟨C, hC, ?_⟩
  intro σ τ L _ _ _ _ d _ _ _ _ D ω hF p q rho hp hpq hτ hfreq hrho hrhop
    T hunit hTc V β A b origin lengths hlength hlarge
  obtain ⟨J, inst, eta, U, hcard, hheight, hU, hvertical, _, _, happrox, _⟩ :=
    T.exists_controlled_vertical_decomposition hp hTc rho hrho hrhop
  let := inst
  let K := D.filtration.gradedRefiltrationLayer V s
  by_cases hevent : ∃ (j : J) (a : β),
      Real.exp (-q) < ‖𝔼 x ∈ translatedIntegerBox (origin a) (lengths a),
        ((U j).affinePullback (A a) (b a)).eval x‖ ∧ ∃ v ∈ K, eta j v ≠ 0
  · left
    obtain ⟨j, a, hbias, hnonzero⟩ := hevent
    have hfactor := hstep D ω hF q (hp.trans hpq) hτ ((U j).affinePullback (A a) (b a))
      ((hU j).1.mono hpq) (eta j) (fun i => (hheight j i).trans hfreq) (hvertical j)
      (origin a) (lengths a) (hlength a) (hlarge a) hbias.le
    have horbit := (U j).affinePullback_orbit_eq_of_orbit_eq T (hU j).2 (A a) (b a)
    have hsymbol := ((U j).affinePullback (A a) (b a)).symbol_eq_of_orbit_eq
      (T.affinePullback (A a) (b a)) horbit D.basis ω hF
    rw [hsymbol] at hfactor
    obtain ⟨l, W, u, hl, hlp, hspan, hgraded, hheightW, _hkill, hdim, hfixed⟩ :=
      ControlledSymbolFactorization.exists_dimension_drop D.filtration D.basis ω hF hfactor V hnonzero
    exact ⟨a, l, W, u, hl, hlp, hspan, hgraded, hheightW, hdim, hfixed⟩
  · right
    have hkill : ∀ j, (∃ a, Real.exp (-q) <
        ‖𝔼 x ∈ translatedIntegerBox (origin a) (lengths a),
          ((U j).affinePullback (A a) (b a)).eval x‖) →
        ∀ v ∈ K, eta j v = 0 := by
      intro j ⟨a, ha⟩ v hv
      by_contra hne
      exact hevent ⟨j, a, ha, v, hv, hne⟩
    have hboxes (a : β) : (translatedIntegerBox (origin a) (lengths a)).Nonempty := by
      refine ⟨origin a, (mem_translatedIntegerBox (origin a) (lengths a) (origin a)).mpr ?_⟩
      intro i
      have hi := hlength a i
      exact ⟨le_rfl, by omega⟩
    obtain ⟨S, hS, hSc, hSo, hinv, herr⟩ := T.exists_affine_finset_kernel_projection_family
      hunit hTc K (D.filtration.gradedRefiltrationLayer_le V s) eta U (fun j => (hU j).2)
      hvertical A b (fun a => translatedIntegerBox (origin a) (lengths a)) hboxes
      (fun _ => Real.exp (-q)) hrho.le (fun _ => (Real.exp_pos _).le)
      (fun x => by simpa only [norm_sub_rev] using happrox x) hkill
    refine ⟨S, hS, hSc, hSo, hinv, ?_⟩
    intro a
    apply (herr a).trans
    apply add_le_add le_rfl
    calc
      (Fintype.card J : ℝ) * Real.exp (-q) ≤
          Real.exp (verticalDecompositionBudget p) * Real.exp (-q) :=
        mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
      _ = Real.exp (verticalDecompositionBudget p - q) := by rw [← Real.exp_add, sub_eq_add_neg]

end Erdos3

end

section

namespace Erdos3

open Module CircleFourier NilpotentLieFiltration
open scoped TensorProduct BigOperators

theorem exists_residue_law_stability_step (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [Fintype σ] [DecidableEq σ]
      [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) (ω : Fin d → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
      (p q rho : ℝ), 0 ≤ p → p ≤ q → (Fintype.card σ : ℝ) ≤ q →
      verticalDecompositionBudget p ≤ q → 0 < rho → rho⁻¹ ≤ Real.exp p →
      ∀ T : D.Niltest (fun _ : σ => 1), T.UnitIntervalValued → T.ComplexityLE p →
      ∀ (V : LieSubalgebra ℚ D.filtration.AssociatedGraded) {β : Type*}
        (lo hi : β → σ → ℤ) (M : β → ℕ) (u v : β → σ → ℤ) (J : β → σ → ℕ),
      (∀ a, 0 < M a) → (∀ a i, 0 < J a i) →
      (∀ a i, v a i ≡ u a i [ZMOD (M a : ℤ)]) →
      (∀ a i, ((M a * J a i : ℕ) : ℝ) * (Real.exp ((q + C) ^ C) + 1) ≤
        ((hi a i - lo a i : ℤ) : ℝ)) →
      let lawMean : D.Niltest (fun _ : σ => 1) → β → ℂ := fun F a =>
        𝔼 x : IntegerResidueBox (lo a) (hi a) (fun i => (M a * J a i : ℕ)) (v a),
          residueBoxStrideValue F.eval (u a) (M a) x
      (∃ (a : β) (l : ℕ) (U : LieSubalgebra ℚ D.filtration.AssociatedGraded)
          (z : Fin d → D.filtration.AssociatedGraded),
        0 < l ∧ (l : ℝ) ≤ Real.exp ((q + C) ^ C) ∧
        Submodule.span ℚ (Set.range z) = U.toSubmodule ∧
        BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis ω hF) ω U.toSubmodule ∧
        (∀ i j, rationalLogHeight ((D.filtration.associatedGradedBasis D.basis ω hF).repr (z i) j) ≤
          (q + C) ^ C) ∧
        finrank ℚ ↥(V ⊓ U) < finrank ℚ V ∧
        D.filtration.SymbolFactorizationIn D.basis ω hF
          (fun i => (residueIndexLength (lo a i) (hi a i) (M a * J a i : ℕ) (v a i) : ℝ))
          ((T.affinePullback (residueStepMatrix (J a)) (commonStrideIndex (u a) (M a) (v a))).symbol
            D.basis ω hF) ((q + C) ^ C) l U) ∨
      (∃ S : D.Niltest (fun _ : σ => 1),
        S.UnitIntervalValued ∧ S.ComplexityLE p ∧ S.orbit = T.orbit ∧
        (∀ z : D.RealGroup, z.coord ∈ D.filtration.realGradedRefiltrationLayer V s →
          ∀ x, S.observable (z • x) = S.observable x) ∧
        (∀ a, ‖lawMean T a - lawMean S a‖ ≤
          2 * rho + Real.exp (verticalDecompositionBudget p - q)) ∧
        ∀ a b, ‖lawMean T a - lawMean T b‖ -
          2 * (2 * rho + Real.exp (verticalDecompositionBudget p - q)) ≤
            ‖lawMean S a - lawMean S b‖) := by
  obtain ⟨C, hC, hstep⟩ := exists_affine_stability_step s hs
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ _ _ d _ _ _ _ D ω hF p q rho hp hpq hσ hfreq hrho hrhop
    T hunit hT V β lo hi M u v J hM hJ hv hlarge lawMean
  have hcounts : ∀ a i, Real.exp ((q + C) ^ C) ≤
      (residueIndexLength (lo a i) (hi a i) (M a * J a i : ℕ) (v a i) : ℝ) := by
    intro a i
    exact residueIndexLength_ge_of_width (lo a i) (hi a i) (M a * J a i : ℕ) (v a i)
      (by exact_mod_cast Nat.mul_pos (hM a) (hJ a i)) _ (Real.exp_nonneg _) (by
        simpa only [Int.cast_natCast] using hlarge a i)
  have hpositive : ∀ a i, 0 < residueIndexLength (lo a i) (hi a i) (M a * J a i : ℕ) (v a i) := by
    intro a i
    have h := (Real.exp_pos _).trans_le (hcounts a i)
    exact_mod_cast h
  let origin : β → σ → ℤ := fun a i => residueIndexLower (lo a i) (M a * J a i : ℕ) (v a i)
  let lengths : β → σ → ℕ := fun a i => residueIndexLength (lo a i) (hi a i) (M a * J a i : ℕ) (v a i)
  rcases hstep D ω hF p q rho hp hpq hσ hfreq hrho hrhop T hunit hT V
    (fun a => residueStepMatrix (J a)) (fun a => commonStrideIndex (u a) (M a) (v a))
    origin lengths hpositive hcounts with hevent | hprojection
  · exact Or.inl hevent
  · obtain ⟨S, hS, hSc, hSo, hinvariant, hmeans⟩ := hprojection
    have hm : ∀ a, ‖lawMean T a - lawMean S a‖ ≤
        2 * rho + Real.exp (verticalDecompositionBudget p - q) := by
      intro a
      dsimp only [lawMean]
      rw [T.residueBoxStride_mean (lo a) (hi a) (M a) (hM a) (u a) (v a) (J a) (hJ a) (hv a),
        S.residueBoxStride_mean (lo a) (hi a) (M a) (hM a) (u a) (v a) (J a) (hJ a) (hv a)]
      exact hmeans a
    refine Or.inr ⟨S, hS, hSc, hSo, hinvariant, hm, ?_⟩
    intro a b
    have h₁ := norm_sub_le_norm_sub_add_norm_sub (lawMean T a) (lawMean S a) (lawMean T b)
    have h₂ := norm_sub_le_norm_sub_add_norm_sub (lawMean S a) (lawMean S b) (lawMean T b)
    rw [norm_sub_rev (lawMean S b) (lawMean T b)] at h₂
    linarith [hm a, hm b]

end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieFiltration
open scoped TensorProduct BigOperators

def residuePairStep {I : Type*} (J : I → ℕ) (flag : Bool) : I → ℕ :=
  if flag then J else fun _ => 1

def residuePairValue {I : Type*} (u v : I → ℤ) (flag : Bool) : I → ℤ :=
  if flag then v else u

noncomputable def residuePairMean {I : Type*} [Fintype I] [DecidableEq I]
    (f : (I → ℤ) → ℂ) (lo : I → ℤ) (N : I → ℕ) (M : ℕ) (u v : I → ℤ)
    (J : I → ℕ) (flag : Bool) : ℂ :=
  𝔼 x : IntegerResidueBox lo (fun i => lo i + N i)
    (fun i => (M * residuePairStep J flag i : ℕ)) (residuePairValue u v flag),
    residueBoxStrideValue f u M x

@[simp] theorem residuePairMean_false {I : Type*} [Fintype I] [DecidableEq I]
    (f : (I → ℤ) → ℂ) (lo : I → ℤ) (N : I → ℕ) (M : ℕ) (u v : I → ℤ) (J : I → ℕ) :
    residuePairMean f lo N M u v J false =
      𝔼 x : IntegerResidueBox lo (fun i => lo i + N i) (fun _ => (M : ℤ)) u,
        residueBoxStrideValue f u M x := by
  exact congrArg
    (fun r : I → ℤ => 𝔼 x : IntegerResidueBox lo (fun i => lo i + N i) r u,
      residueBoxStrideValue f u M x)
    (show (fun _ : I => ((M * 1 : ℕ) : ℤ)) = (fun _ => (M : ℤ)) by
      funext i
      rw [Nat.mul_one])

@[simp] theorem residuePairMean_true {I : Type*} [Fintype I] [DecidableEq I]
    (f : (I → ℤ) → ℂ) (lo : I → ℤ) (N : I → ℕ) (M : ℕ) (u v : I → ℤ) (J : I → ℕ) :
    residuePairMean f lo N M u v J true =
      𝔼 x : IntegerResidueBox lo (fun i => lo i + N i) (fun i => (M * J i : ℕ)) v,
        residueBoxStrideValue f u M x := rfl

noncomputable def ResiduePairDimensionDrop {σ L : Type*} [Fintype σ] [DecidableEq σ]
    [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L s d) (ω : Fin d → ℕ)
    (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
    (T : D.Niltest (fun _ : σ => 1)) (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (u v : σ → ℤ) (J : σ → ℕ) (B : ℝ) : Prop :=
  ∃ (flag : Bool) (l : ℕ) (U : LieSubalgebra ℚ D.filtration.AssociatedGraded)
      (z : Fin d → D.filtration.AssociatedGraded),
    0 < l ∧ (l : ℝ) ≤ Real.exp B ∧
    Submodule.span ℚ (Set.range z) = U.toSubmodule ∧
    BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis ω hF) ω U.toSubmodule ∧
    (∀ i j, rationalLogHeight ((D.filtration.associatedGradedBasis D.basis ω hF).repr (z i) j) ≤ B) ∧
    finrank ℚ ↥(W ⊓ U) < finrank ℚ W ∧
    D.filtration.SymbolFactorizationIn D.basis ω hF
      (fun i => (residueIndexLength (lo i) (lo i + N i) (M * residuePairStep J flag i : ℕ)
        (residuePairValue u v flag i) : ℝ))
      ((T.affinePullback (residueStepMatrix (residuePairStep J flag))
        (commonStrideIndex u M (residuePairValue u v flag))).symbol D.basis ω hF) B l U

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

theorem auxiliary_piece_residue_pair {σ L : Type*} [Fintype σ] [DecidableEq σ]
    [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d} (T : D.Niltest (fun _ : σ => 1))
    (lo : σ → ℤ) (N : σ → ℕ) (cells : ∀ i, FiniteProgressionPartition (N i))
    (hstep : ∀ i k, (cells i).step k = 1) (hpos : ∀ i k, 0 < (cells i).length k)
    (M P : ℕ) (hM : 0 < M) (hP : 0 < P) (u v : σ → ℤ) (J : σ → ℕ)
    (hv : ∀ i, v i ≡ u i [ZMOD (M : ℤ)]) (hcop : ∀ i, (M * (M * P)).Coprime (J i))
    (k : AuxiliaryBoxLabels cells (fun _ => M) (fun _ => M * P) u)
    (hk₀ : 0 < (partitionCell (baseAuxiliaryBoxCell lo N cells (fun _ => M) (fun _ => M * P)
      (fun _ => Nat.mul_pos hM hP) u) k).card)
    (hk₁ : 0 < (partitionCell (refinedAuxiliaryBoxCell lo N cells (fun _ => M) (fun _ => M * P) J
      (fun _ => Nat.mul_pos hM hP) u v hv) k).card) :
    let Q := Nat.lcm M (M * P)
    let w : σ → ℤ := fun i => (k i).2.baseValue
    let z : σ → ℤ := fun i => (k i).2.refinedValue (hcop i) (v i)
    let lo' : σ → ℤ := fun i => intervalCellLower (lo i) (cells i) (k i).1
    let N' : σ → ℕ := fun i => (cells i).length (k i).1
    let S := T.scalarAffinePullback (Q / M : ℕ) (fun i => (commonStrideIndex u M w i : ℚ))
    (∀ i, z i ≡ w i [ZMOD (Q : ℤ)]) ∧
    Nonempty (IntegerResidueBox lo' (fun i => lo' i + N' i) (fun _ => (Q : ℤ)) w) ∧
    Nonempty (IntegerResidueBox lo' (fun i => lo' i + N' i) (fun i => (Q * J i : ℕ)) z) ∧
    (𝔼 x ∈ partitionCell (baseAuxiliaryBoxCell lo N cells (fun _ => M) (fun _ => M * P)
      (fun _ => Nat.mul_pos hM hP) u) k, residueBoxStrideValue T.eval u M x) =
      residuePairMean S.eval lo' N' Q w z J false ∧
    (𝔼 x ∈ partitionCell (refinedAuxiliaryBoxCell lo N cells (fun _ => M) (fun _ => M * P) J
      (fun _ => Nat.mul_pos hM hP) u v hv) k, residueBoxStrideValue T.eval u M x) =
      residuePairMean S.eval lo' N' Q w z J true := by
  intro Q w z lo' N' S
  have hw : ∀ i, w i ≡ u i [ZMOD (M : ℤ)] := fun i => (k i).2.baseValue_spec.1
  have hz : ∀ i, z i ≡ w i [ZMOD (Q : ℤ)] := by
    intro i
    have h := (k i).2.refinedValue_spec (hcop i) (v i)
    exact ((k i).2.baseConstraint_iff (z i)).mp ⟨h.1, h.2.1⟩
  have hMQ : M ∣ Q := Nat.dvd_lcm_left M (M * P)
  refine ⟨hz, ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := Finset.card_pos.mp hk₀
    exact ⟨boxAuxiliaryCellEquiv lo N cells hstep hpos (fun _ => M) (fun _ => M * P)
      (fun _ => Nat.mul_pos hM hP) u (fun _ => (M : ℤ)) u (fun _ _ hx => hx) k
      (fun _ => (Q : ℤ)) w (fun i => (k i).2.baseConstraint_iff) ⟨x, hx⟩⟩
  · obtain ⟨x, hx⟩ := Finset.card_pos.mp hk₁
    exact ⟨boxAuxiliaryCellEquiv lo N cells hstep hpos (fun _ => M) (fun _ => M * P)
      (fun _ => Nat.mul_pos hM hP) u (fun i => (M * J i : ℕ)) v
      (fun i => refinedResidue_implies_base M (J i) (u i) (v i) (hv i)) k
      (fun i => (Q * J i : ℕ)) z (fun i => (k i).2.refinedConstraint_iff (hcop i) (v i) (hv i)) ⟨x, hx⟩⟩
  · rw [residuePairMean_false]
    exact (baseAuxiliaryBoxCell_expect lo N cells hstep hpos (fun _ => M) (fun _ => M * P)
      (fun _ => Nat.mul_pos hM hP) u k (fun y => T.eval (commonStrideIndex u M y))).trans
      (T.residueBoxStride_rebase lo' (fun i => lo' i + N' i) (fun _ => (Q : ℤ)) w u w
        hM hMQ hw (fun _ _ hx => hx))
  · rw [residuePairMean_true]
    exact (refinedAuxiliaryBoxCell_expect lo N cells hstep hpos (fun _ => M) (fun _ => M * P) J
      (fun _ => Nat.mul_pos hM hP) u v hv hcop k (fun y => T.eval (commonStrideIndex u M y))).trans
      (T.residueBoxStride_rebase lo' (fun i => lo' i + N' i) (fun i => (Q * J i : ℕ)) z u w
        hM hMQ hw (fun i => refinedResidue_implies_base Q (J i) (w i) (z i) (hz i)))

end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieFiltration
open scoped TensorProduct

theorem residuePairStep_const {σ : Type*} (J : ℕ) (flag : Bool) :
    residuePairStep (fun _ : σ => J) flag = fun _ => if flag then J else 1 := by
  cases flag <;> rfl

namespace RationalFilteredNilmanifold.Niltest

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] {s d : ℕ}
  {D : RationalFilteredNilmanifold L s d}

theorem residue_scalar_composed_symbol (T : D.Niltest (fun _ : σ => 1))
    (ω : Fin d → ℕ)
    (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
    (r : ℚ) (h : σ → ℚ) (J : ℕ) (shift : σ → ℤ) :
    ((T.scalarAffinePullback r h).affinePullback (residueStepMatrix (fun _ : σ => J)) shift).symbol
        D.basis ω hF =
      (T.scalarAffinePullback (r * J) (fun i => r * (shift i : ℚ) + h i)).symbol D.basis ω hF := by
  rw [(T.scalarAffinePullback r h).residue_scalar_affine_symbol ω hF J shift]
  exact ((T.scalarAffinePullback r h).scalarAffinePullback (J : ℚ) (fun i => (shift i : ℚ))).symbol_eq_of_orbit_eq
    (T.scalarAffinePullback (r * J) (fun i => r * (shift i : ℚ) + h i))
    (T.scalarAffinePullback_comp_orbit r (J : ℚ) h (fun i => (shift i : ℚ))) D.basis ω hF

end RationalFilteredNilmanifold.Niltest

theorem ResiduePairDimensionDrop.scalar_record {σ L : Type*} [Fintype σ] [DecidableEq σ]
    [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L s d) (ω : Fin d → ℕ)
    (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
    (T : D.Niltest (fun _ : σ => 1)) (r : ℚ) (h : σ → ℚ)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (lo : σ → ℤ) (N : σ → ℕ) (M J : ℕ) (u v : σ → ℤ) (B : ℝ)
    (hevent : ResiduePairDimensionDrop D ω hF (T.scalarAffinePullback r h) W lo N M u v
      (fun _ => J) B) :
    ∃ (flag : Bool) (l : ℕ) (U : LieSubalgebra ℚ D.filtration.AssociatedGraded)
        (z : Fin d → D.filtration.AssociatedGraded),
      0 < l ∧ (l : ℝ) ≤ Real.exp B ∧
      Submodule.span ℚ (Set.range z) = U.toSubmodule ∧
      BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis ω hF) ω U.toSubmodule ∧
      (∀ i j, rationalLogHeight ((D.filtration.associatedGradedBasis D.basis ω hF).repr (z i) j) ≤ B) ∧
      finrank ℚ ↥(W ⊓ U) < finrank ℚ W ∧
      D.filtration.SymbolFactorizationIn D.basis ω hF
        (fun i => (residueIndexLength (lo i) (lo i + N i) (M * (if flag then J else 1) : ℕ)
          (residuePairValue u v flag i) : ℝ))
        ((T.scalarAffinePullback (r * (if flag then J else 1 : ℕ))
          (fun i => r * (commonStrideIndex u M (residuePairValue u v flag) i : ℚ) + h i)).symbol
            D.basis ω hF) B l U := by
  obtain ⟨flag, l, U, z, hl, hlB, hz, hgraded, hheight, hdrop, hfactor⟩ := hevent
  rw [residuePairStep_const] at hfactor
  rw [T.residue_scalar_composed_symbol] at hfactor
  exact ⟨flag, l, U, z, hl, hlB, hz, hgraded, hheight, hdrop, hfactor⟩

end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieFiltration
open scoped TensorProduct BigOperators

theorem exists_residue_pair_stability_step (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [Fintype σ] [DecidableEq σ]
      [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) (ω : Fin d → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
      (p q rho : ℝ), 0 ≤ p → p ≤ q → (Fintype.card σ : ℝ) ≤ q →
      verticalDecompositionBudget p ≤ q → 0 < rho → rho⁻¹ ≤ Real.exp p →
      ∀ T : D.Niltest (fun _ : σ => 1), T.UnitIntervalValued → T.ComplexityLE p →
      ∀ (W : LieSubalgebra ℚ D.filtration.AssociatedGraded) (lo : σ → ℤ) (N : σ → ℕ)
        (M : ℕ) (u v : σ → ℤ) (J : σ → ℕ),
      0 < M → (∀ i, 0 < J i) → (∀ i, v i ≡ u i [ZMOD (M : ℤ)]) →
      (∀ i, ((M * J i : ℕ) : ℝ) * (Real.exp ((q + C) ^ C) + 1) ≤ (N i : ℝ)) →
      let eta := 2 * rho + Real.exp (verticalDecompositionBudget p - q)
      ResiduePairDimensionDrop D ω hF T W lo N M u v J ((q + C) ^ C) ∨
      ∃ S : D.Niltest (fun _ : σ => 1),
        S.UnitIntervalValued ∧ S.ComplexityLE p ∧ S.orbit = T.orbit ∧
        (∀ z : D.RealGroup, z.coord ∈ D.filtration.realGradedRefiltrationLayer W s →
          ∀ x, S.observable (z • x) = S.observable x) ∧
        (∀ flag, ‖residuePairMean T.eval lo N M u v J flag -
          residuePairMean S.eval lo N M u v J flag‖ ≤ eta) ∧
        ‖residuePairMean T.eval lo N M u v J false - residuePairMean T.eval lo N M u v J true‖ -
          2 * eta ≤
          ‖residuePairMean S.eval lo N M u v J false - residuePairMean S.eval lo N M u v J true‖ := by
  obtain ⟨C, hC, hstep⟩ := exists_residue_law_stability_step s hs
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ _ _ d _ _ _ _ D ω hF p q rho hp hpq hσ hfreq hrho hrhop
    T hunit hT W lo N M u v J hM hJ hv hlarge eta
  have hpositive : ∀ flag i, 0 < residuePairStep J flag i := by
    intro flag i
    cases flag
    · exact Nat.zero_lt_one
    · exact hJ i
  have hcompat : ∀ flag i, residuePairValue u v flag i ≡ u i [ZMOD (M : ℤ)] := by
    intro flag i
    cases flag
    · exact Int.ModEq.refl (u i)
    · exact hv i
  have hwidth : ∀ flag i, ((M * residuePairStep J flag i : ℕ) : ℝ) *
      (Real.exp ((q + C) ^ C) + 1) ≤ ((lo i + N i - lo i : ℤ) : ℝ) := by
    intro flag i
    simp only [add_sub_cancel_left, Int.cast_natCast]
    cases flag
    · change ((M * 1 : ℕ) : ℝ) * (Real.exp ((q + C) ^ C) + 1) ≤ (N i : ℝ)
      rw [Nat.mul_one]
      have hm : (M : ℝ) ≤ (M * J i : ℕ) := by exact_mod_cast Nat.le_mul_of_pos_right M (hJ i)
      exact (mul_le_mul_of_nonneg_right hm (by positivity)).trans (hlarge i)
    · exact hlarge i
  rcases hstep D ω hF p q rho hp hpq hσ hfreq hrho hrhop T hunit hT W
    (fun _ : Bool => lo) (fun _ i => lo i + N i) (fun _ => M) (fun _ => u)
    (residuePairValue u v) (residuePairStep J) (fun _ => hM) hpositive hcompat hwidth with hevent | hprojection
  · exact Or.inl hevent
  · obtain ⟨S, hS, hSc, hSo, hinvariant, hmeans, hgap⟩ := hprojection
    exact Or.inr ⟨S, hS, hSc, hSo, hinvariant, hmeans, hgap false true⟩

end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieFiltration
open scoped TensorProduct

theorem ResiduePairDimensionDrop.of_orbit_eq {σ L : Type*} [Fintype σ] [DecidableEq σ]
    [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L s d) (ω : Fin d → ℕ)
    (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
    (T S : D.Niltest (fun _ : σ => 1)) (hTS : T.orbit = S.orbit)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (u v : σ → ℤ) (J : σ → ℕ) (B : ℝ)
    (hevent : ResiduePairDimensionDrop D ω hF T W lo N M u v J B) :
    ResiduePairDimensionDrop D ω hF S W lo N M u v J B := by
  obtain ⟨flag, l, U, z, hl, hlB, hz, hgraded, hheight, hdrop, hfactor⟩ := hevent
  have horbit := T.affinePullback_orbit_eq_of_orbit_eq S hTS
    (residueStepMatrix (residuePairStep J flag)) (commonStrideIndex u M (residuePairValue u v flag))
  have hsymbol := (T.affinePullback (residueStepMatrix (residuePairStep J flag))
      (commonStrideIndex u M (residuePairValue u v flag))).symbol_eq_of_orbit_eq
    (S.affinePullback (residueStepMatrix (residuePairStep J flag))
      (commonStrideIndex u M (residuePairValue u v flag))) horbit D.basis ω hF
  rw [hsymbol] at hfactor
  exact ⟨flag, l, U, z, hl, hlB, hz, hgraded, hheight, hdrop, hfactor⟩

end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieBCHGroup NilpotentLieFiltration RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

theorem exists_residue_event_or_child_descent (s : ℕ) (hs : 1 ≤ s) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ {σ L K : Type*} [Fintype σ] [DecidableEq σ]
      [LieRing L] [LieAlgebra ℚ L] [LieRing K] [LieAlgebra ℚ K]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] K)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)] [T2Space (ℝ ⊗[ℚ] K)] {d t e : ℕ}
      (D : RationalFilteredNilmanifold L s d) (V : RationalFilteredNilmanifold K t e)
      (ω : Fin d → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
      (p q rho : ℝ), 0 ≤ p → p ≤ q → (Fintype.card σ : ℝ) ≤ q →
      verticalDecompositionBudget p ≤ q → 0 < rho → rho⁻¹ ≤ Real.exp p →
      ∀ (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
        (b : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group)
        (child : V.filtration.realification.PolynomialOrbit (fun _ : σ => 1))
        (q₀ P C a : ℕ) (hP : 0 < P) (cost : ℝ),
      FixedResidueDescent D W V (fun _ : σ => 1) b child p q₀ P hP C a cost →
      ∀ T : D.Niltest (fun _ : σ => 1), T.UnitIntervalValued → T.ComplexityLE p →
      ∀ (E R : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group)
        (κ : D.RealGroup), κ ∈ D.realLattice →
        E * b * R * D.filtration.realification.adaptedConstantGroupHom (fun _ : σ => 1) κ =
          ⟨⟨T.orbit.log, T.orbit.property⟩⟩ →
        D.filtration.PolynomialRationalGrid D.basis (fun _ : σ => 1) q₀ R →
        ∀ A : σ → ℝ, (∀ i, 0 < A i) →
          D.filtration.PolynomialSlowBound D.basis (fun _ : σ => 1) A (Real.exp ((p + 2) ^ a)) E →
          ∀ (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (hM : 0 < M) (u v : σ → ℤ) (J : σ → ℕ),
          (∀ i, 0 < J i) → ∀ hv : ∀ i, v i ≡ u i [ZMOD (M : ℤ)],
          (∀ i, (M * (M * P)).Coprime (J i)) →
          (∀ i, ((M * J i : ℕ) : ℝ) * (Real.exp ((q + B) ^ B) + 1) ≤ (N i : ℝ)) →
          ∀ Δ ε δ : ℝ, 0 < δ → δ ≤ 1 → ε < 1 / 2 →
          2 * (2 * rho + Real.exp (verticalDecompositionBudget p - q)) ≤ Δ / 2 →
          8 * ε + 2 * (Real.exp ((p + 2) ^ C) * δ) ≤ Δ / 4 →
          (∀ i, 8 ≤ δ * (N i : ℝ)) →
          (∀ i, (u i : ℝ) - (M : ℝ) * A i ≤ (lo i : ℝ) ∧
            (lo i : ℝ) + (N i : ℝ) ≤ (u i : ℝ) + (M : ℝ) * A i) →
          (∑ i, ((Nat.lcm M (M * P) * J i : ℕ) : ℝ) / (N i : ℝ)) ≤ δ * ε / 8 →
          Δ ≤ ‖residuePairMean T.eval lo N M u v J false - residuePairMean T.eval lo N M u v J true‖ →
          ResiduePairDimensionDrop D ω hF T W lo N M u v J ((q + B) ^ B) ∨
          ∃ (H : σ → ℕ) (hH : ∀ i, 0 < H i) (hHN : ∀ i, H i ≤ N i),
            (∀ i, δ * (N i : ℝ) / 8 ≤ (H i : ℝ)) ∧
            (∀ i, (H i : ℝ) ≤ δ * (N i : ℝ) / 4) ∧
            let Q := comparableBoxPartitions N H hH hHN
            let c₀ := baseAuxiliaryBoxCell lo N Q (fun _ => M) (fun _ => M * P)
              (fun _ => Nat.mul_pos hM hP) u
            let c₁ := refinedAuxiliaryBoxCell lo N Q (fun _ => M) (fun _ => M * P) J
              (fun _ => Nat.mul_pos hM hP) u v hv
            ∃ k : AuxiliaryBoxLabels Q (fun _ => M) (fun _ => M * P) u,
              0 < (partitionCell c₀ k).card ∧ 0 < (partitionCell c₁ k).card ∧
              ∃ U : V.Niltest (fun _ : σ => 1),
                U.orbit = child ∧ U.UnitIntervalValued ∧ U.ComplexityLE cost ∧
                Δ / 4 ≤ ‖(𝔼 x ∈ partitionCell c₀ k, residueBoxStrideValue U.eval u M x) -
                  (𝔼 x ∈ partitionCell c₁ k, residueBoxStrideValue U.eval u M x)‖ := by
  obtain ⟨B, hB, hstep⟩ := exists_residue_pair_stability_step s hs
  refine ⟨B, hB, ?_⟩
  intro σ L K _ _ _ _ _ _ _ _ _ _ _ _ _ _ d t e D V ω hF p q rho hp hpq hσ hfreq hrho hrhop
    W b child q₀ P C a hP cost hdesc T hunit hT E R κ hκ hprod hgrid A hA hE
    lo N M hM u v J hJ hv hcop hsteplarge Δ ε δ hδ hδone hε hprojection hfreezing
    hlarge hphysical hcount hgap
  rcases hstep D ω hF p q rho hp hpq hσ hfreq hrho hrhop T hunit hT W lo N M u v J
    hM hJ hv hsteplarge with hevent | hprojected
  · exact Or.inl hevent
  · obtain ⟨S, hunitS, hS, hSo, hinvariant, _, hSgap⟩ := hprojected
    have hprodS : E * b * R * D.filtration.realification.adaptedConstantGroupHom (fun _ : σ => 1) κ =
        ⟨⟨S.orbit.log, S.orbit.property⟩⟩ := by
      simpa only [hSo] using hprod
    have hgapS : Δ / 2 ≤
        ‖residuePairMean S.eval lo N M u v J false - residuePairMean S.eval lo N M u v J true‖ := by
      linarith
    simp only [residuePairMean_false, residuePairMean_true] at hgapS
    have hresult := hdesc.half_discrepancy S hS hunitS hinvariant E R κ hκ hprodS hgrid A hA hE
      M hM lo N u v J hJ hv hcop (Δ / 2) ε δ hδ hδone hε
      (by nlinarith : 8 * ε + 2 * (Real.exp ((p + 2) ^ C) * δ) ≤ (Δ / 2) / 2)
      hlarge hphysical hcount hgapS
    right
    simpa only [show (Δ / 2) / 2 = Δ / 4 by ring] using hresult

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.RetainedAffineResidueEpoch
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct BigOperators NNReal

theorem exists_fixed_child_affine_residue_descent (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [Fintype σ] [DecidableEq σ]
      [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L (s + 1) d),
      ∀ p : ℝ, 0 ≤ p → D.GeometryComplexityLE p →
      (Fintype.card σ : ℝ) ≤ p → ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
      ∃ (P : ℕ) (hP : 0 < P), (P : ℝ) ≤ Real.exp ((p + 2) ^ C) ∧
      ∀ (W : LieSubalgebra ℚ D.filtration.AssociatedGraded) {e n : ℕ}
        (E : RationalFilteredNilmanifold (D.filtration.gradedRefiltrationSubalgebra W) (s + 1) e)
        (Q : RationalFilteredNilmanifold
          ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ E.filtration.layerIdeal (s + 1)) s n)
        (_hEF : E.filtration = D.filtration.gradedRefiltration W)
        (_hQF : Q.filtration = E.filtration.quotientTop)
        (b : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group),
        (∀ α, coefficients (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α ∈
          D.filtration.realGradedRefiltrationLayer W (Finsupp.weight (fun _ => 1) α)) →
        coefficients (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 →
        ∀ cost : ℝ, 0 ≤ cost → SingleRefilteredRecoveryFamily D W E Q p q C cost →
        let H := D.filtration.gradedRefiltrationSubalgebra W
        let N := H ⧸ E.filtration.layerIdeal (s + 1)
        let := moduleTopology ℝ (ℝ ⊗[ℚ] N)
        let := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] N)
        let := realification_moduleTopology_t2 Q.basis
        let T := Q.raiseStep (Nat.le_succ s)
        ∃ Λ : Subgroup T.filtration.Group, Λ ≤ T.lattice ∧
          (Λ.subgroupOf T.lattice).Characteristic ∧ (Λ.subgroupOf T.lattice).Normal ∧
          (Λ.subgroupOf T.lattice).FiniteIndex ∧ (Λ.relIndex T.lattice : ℝ) ≤ Real.exp cost ∧
          ∃ (B : ℕ) (hB : 0 < B)
            (hin : scaledIntegerGrid B ⊆ bchSubgroupCoordinates Q.basis Λ)
            (hout : bchSubgroupCoordinates Q.basis Λ ⊆ denominatorGrid B),
            let V := Q.loweredCover (Nat.le_succ s) Λ B hB hin hout
            V.filtration = Q.filtration ∧ V.lattice ≤ Q.lattice ∧ V.GeometryComplexityLE cost ∧
            ∃ child : V.filtration.realification.PolynomialOrbit (fun _ : σ => 1),
              DegreeLE (fun _ => 1) s child.log ∧
              FixedAffineResidueDescent D W V b child p q P hP C a (cost + 4) := by
  obtain ⟨C, hC, hfreezing⟩ := Niltest.exists_auxiliary_frozen_discrepancy (s + 1) a
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ _ _ _ _ _ _ d D p hp hD hσ q hq hqp
  obtain ⟨P, hP, hPb, hfreeze⟩ := hfreezing D (fun _ : σ => 1) (fun _ => Nat.zero_lt_one)
    p hp hD hσ q hq hqp
  refine ⟨P, hP, hPb, ?_⟩
  intro W e n E Q hEF hQF b hb hb0 cost hcost hfamily H N _ _ _ T
  obtain ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex, B, hB, hin, hout, hVF, hVL, hV,
    child, hdegree, hrealize⟩ :=
    SingleRefilteredRecoveryFamily.exists_fixed_child D W E Q hEF hQF
      (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) b hb hb0 hcost hfamily
  let V := Q.loweredCover (Nat.le_succ s) Λ B hB hin hout
  refine ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex, B, hB, hin, hout, hVF, hVL, hV,
    child, hdegree, ?_⟩
  intro scale shift S hS hunit hinvariant slow rational κ hκ hprod hgrid A hA hslow M hM lo length width
    hwidth hwidthN u v J hJ hv hcop δ ε hδ hε hsize hphysical hsmall cells c₀ c₁ F G
  let middle := D.filtration.realification.scalarAffineAdaptedHom (scale : ℚ) (fun i => (shift i : ℚ)) b
  obtain ⟨k, hk₀, hk₁, l₀, r₀, hl₀, hr₀, hgap⟩ :=
    hfreeze S hS hunit slow middle rational κ hκ hprod hgrid A hA hslow
      M hM lo length width hwidth hwidthN u v J hJ hv hcop δ ε hδ hε hsize hphysical hsmall
  have hℓ : (S.lipBound : ℝ) ≤ Real.exp p := by
    linarith [S.observable_budget hS, S.normBound.coe_nonneg]
  have hreal := (hrealize l₀ r₀ hl₀ hr₀ S.observable S.lipBound hℓ S.lipschitz hunit hinvariant).scalarAffine scale shift
  have heq : (fun x : σ → ℤ => S.observable (QuotientGroup.mk
      (l₀ * D.filtration.adaptedPolynomialRealValueHom (fun _ : σ => 1)
        (fun i => (x i : ℝ)) middle * r₀))) =
      (fun x : σ → ℤ => S.observable (QuotientGroup.mk
        (l₀ * D.filtration.adaptedPolynomialRealValueHom (fun _ : σ => 1)
          (fun i => ((scale * x i + shift i : ℤ) : ℝ)) b * r₀))) := by
    funext x
    exact congrArg (fun z : D.RealGroup => S.observable (QuotientGroup.mk (l₀ * z * r₀)))
      (D.filtration.scalarAffineAdaptedHom_value_integer (scale : ℚ)
        (fun i => (shift i : ℚ)) x (fun i => scale * x i + shift i)
        (fun i => by push_cast; ring) b)
  rw [← heq] at hreal
  obtain ⟨U, hU, hunitU, hcostU, hgapU⟩ := hreal.transfer_discrepancy
    (partitionCell c₀ k) (partitionCell c₁ k)
    (fun x => commonStrideIndex u M (fun i => (x i).val))
    (fun x => commonStrideIndex u M (fun i => (x i).val)) hgap
  exact ⟨k, hk₀, hk₁, U, hU, hunitU, hcostU, hgapU⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module VectorPolynomial
open scoped TensorProduct

noncomputable def HasFixedAffineResidueChild {σ L : Type*} [Fintype σ] [DecidableEq σ]
    [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L (s + 1) d)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (b : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group)
    (p : ℝ) (q P : ℕ) (hP : 0 < P) (C a : ℕ) (cost : ℝ) : Prop :=
  ∃ E : RationalFilteredNilmanifold (D.filtration.gradedRefiltrationSubalgebra W) (s + 1)
      (finrank ℚ (D.filtration.gradedRefiltrationSubalgebra W)),
    E.filtration = D.filtration.gradedRefiltration W ∧
    ∃ (n : ℕ) (_hn : n ≤ d)
      (Q : RationalFilteredNilmanifold
        ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ E.filtration.layerIdeal (s + 1)) s n),
      Q.filtration = E.filtration.quotientTop ∧
      let H := D.filtration.gradedRefiltrationSubalgebra W
      let N := H ⧸ E.filtration.layerIdeal (s + 1)
      let := moduleTopology ℝ (ℝ ⊗[ℚ] N)
      let := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] N)
      let := realification_moduleTopology_t2 Q.basis
      ∃ V : RationalFilteredNilmanifold N s n,
        V.filtration = Q.filtration ∧ V.lattice ≤ Q.lattice ∧ V.GeometryComplexityLE cost ∧
        ∃ child : V.filtration.realification.PolynomialOrbit (fun _ : σ => 1),
          DegreeLE (fun _ => 1) s child.log ∧
          FixedAffineResidueDescent D W V b child p q P hP C a cost

theorem exists_controlled_affine_residue_child (s a : ℕ) :
    ∃ C K : ℕ, 2 ≤ C ∧ 2 ≤ K ∧ ∀ {σ L : Type*} [Fintype σ] [DecidableEq σ]
      [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L (s + 1) d) (ω : Fin d → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
      (p : ℝ), 0 ≤ p → D.GeometryComplexityLE p → (Fintype.card σ : ℝ) ≤ p →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
      ∃ (P : ℕ) (hP : 0 < P), (P : ℝ) ≤ Real.exp ((p + 2) ^ C) ∧
        ∀ (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
          (v : Fin d → D.filtration.AssociatedGraded),
          Submodule.span ℚ (Set.range v) = W.toSubmodule →
          (∀ i j, rationalLogHeight ((D.filtration.associatedGradedBasis D.basis ω hF).repr (v i) j) ≤ p) →
          ∀ b : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group,
          (∀ α, coefficients (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α ∈
            D.filtration.realGradedRefiltrationLayer W (Finsupp.weight (fun _ => 1) α)) →
          coefficients (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 →
          ∃ cost : ℝ, 0 ≤ cost ∧ cost ≤ (p + 2) ^ K ∧
            HasFixedAffineResidueChild D W b p q P hP C a cost := by
  obtain ⟨C, hC, hchild⟩ := exists_fixed_child_affine_residue_descent s a
  obtain ⟨R, _, hmodels⟩ := exists_controlled_single_refiltered_reconstruction s C
  let B : Polynomial ℕ := (Polynomial.X + Polynomial.C R) ^ R + 4
  obtain ⟨K, hK, hbudget⟩ := exists_natPolynomial_fixed_power_budget B
  refine ⟨C, K, hC, hK, ?_⟩
  intro σ L _ _ _ _ d _ _ _ _ D ω hF p hp hD hσ q hq hqp
  obtain ⟨P, hP, hPb, hdesc⟩ := hchild D p hp hD hσ q hq hqp
  refine ⟨P, hP, hPb, ?_⟩
  intro W v hspan hv b hb hb0
  have hd : (Fintype.card (Fin d) : ℝ) ≤ p := by simpa only [Fintype.card_fin] using hD.1
  obtain ⟨E, hEF, _, _, n, hn, Q, hQF, _, _, hfamily⟩ :=
    hmodels D ω hF W v hspan hp hD hd hv q hq hqp
  have hcost0 : 0 ≤ (p + R) ^ R := by positivity
  have hcost : (p + R) ^ R + 4 ≤ (p + 2) ^ K := by
    simpa [B, Polynomial.eval₂_pow] using hbudget p hp
  have hnD : n ≤ d := by
    have hh := lie_subalgebra_finrank_le D.basis (D.filtration.gradedRefiltrationSubalgebra W)
    simpa only [Fintype.card_fin] using hn.trans hh
  have hfixed := hdesc W E Q hEF hQF b hb hb0 ((p + R) ^ R) hcost0 hfamily
  refine ⟨(p + R) ^ R + 4, by positivity, hcost, E, hEF, n, hnD, Q, hQF, ?_⟩
  intro H N _ _ _
  obtain ⟨Λ, _, _, _, _, _, B₀, hB₀, hin, hout, hVF, hVL, hV, child, hdegree, hresidue⟩ := hfixed
  let V := Q.loweredCover (Nat.le_succ s) Λ B₀ hB₀ hin hout
  exact ⟨V, hVF, hVL, hV.mono V (by linarith), child, hdegree, hresidue⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3

open Module NilpotentLieFiltration VectorPolynomial RationalFilteredNilmanifold
open scoped TensorProduct

noncomputable def RetainedAffineResidueEpoch {σ L : Type*} [Fintype σ] [DecidableEq σ]
    [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L (s + 1) d) (ω : Fin d → ℕ)
    (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (T : D.Niltest (fun _ : σ => 1)) (A : σ → ℝ) (p cost : ℝ) (C : ℕ) : Prop :=
  ∃ (v : Fin d → D.filtration.AssociatedGraded) (q P : ℕ) (hP : 0 < P)
      (κ : D.RealGroup)
      (E b R : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group),
    Submodule.span ℚ (Set.range v) = W.toSubmodule ∧
    BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis ω hF) ω W.toSubmodule ∧
    (∀ i j, rationalLogHeight ((D.filtration.associatedGradedBasis D.basis ω hF).repr (v i) j) ≤ p) ∧
    0 < q ∧ (q : ℝ) ≤ Real.exp p ∧ (P : ℝ) ≤ Real.exp ((p + 2) ^ C) ∧ κ ∈ D.realLattice ∧
    E * b * R * D.filtration.realification.adaptedConstantGroupHom (fun _ : σ => 1) κ =
      ⟨⟨T.orbit.log, T.orbit.property⟩⟩ ∧
    D.filtration.PolynomialSlowBound D.basis (fun _ : σ => 1) A (Real.exp (p + 2)) E ∧
    (∀ B : σ → ℝ, (∀ i, 0 < B i) → ∀ (r : ℚ) (h : σ → ℚ),
      (∀ i, |(h i : ℝ)| ≤ A i) → (∀ i, |(r : ℝ)| * B i ≤ A i) →
      D.filtration.PolynomialSlowBound D.basis (fun _ : σ => 1) B (Real.exp (p + 2))
        (D.filtration.realification.scalarAffineAdaptedHom r h E)) ∧
    D.filtration.PolynomialRationalGrid D.basis (fun _ : σ => 1) q R ∧
    coefficients (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 ∧
    coefficients (R.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 ∧
    (∀ α, coefficients (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α ∈
      D.filtration.realGradedRefiltrationLayer W (Finsupp.weight (fun _ => 1) α)) ∧
    HasFixedAffineResidueChild D W b p q P hP C 1 cost

theorem exists_retained_affine_residue_epoch (s : ℕ) :
    ∃ C K : ℕ, 2 ≤ C ∧ 2 ≤ K ∧ ∀ {σ J L : Type*} [Fintype σ] [DecidableEq σ] [Fintype J]
      [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L (s + 1) d) (ω : Fin d → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
      (U : J → LieSubalgebra ℚ D.filtration.AssociatedGraded)
      (v : J → Fin d → D.filtration.AssociatedGraded) (n aux oldModulus : J → ℕ)
      (M : ℕ) (p : ℝ), 0 ≤ p → D.GeometryComplexityLE p →
      (Fintype.card σ : ℝ) ≤ p → (Fintype.card J : ℝ) ≤ p →
      (∀ j, Submodule.span ℚ (Set.range (v j)) = (U j).toSubmodule) →
      (∀ j, BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis ω hF) ω (U j).toSubmodule) →
      (∀ j i k, rationalLogHeight ((D.filtration.associatedGradedBasis D.basis ω hF).repr (v j i) k) ≤ p) →
      (∀ j, 0 < n j) → (∀ j, 0 < aux j) → (∀ j, 0 < oldModulus j) → 0 < M →
      (∀ j, oldModulus j ∣ M) → (∀ j, (n j : ℝ) ≤ Real.exp p) →
      (∀ j, (aux j : ℝ) ≤ Real.exp p) →
      ∀ W A : σ → ℝ, (∀ i, Real.exp ((p + 2) ^ K) ≤ A i) →
      ∀ (T : D.Niltest (fun _ : σ => 1)) (shift : σ → ℚ)
        (oldShift : J → σ → ℚ) (oldSides : J → σ → ℝ),
      (∀ j i, 0 < oldSides j i) → (∀ i, (M : ℝ) * A i ≤ W i) →
      (∀ j i, Real.exp (-p) * W i ≤ ((oldModulus j : ℝ) * aux j) * oldSides j i) →
      (∀ j, D.filtration.SymbolFactorizationIn D.basis ω hF (oldSides j)
        ((T.scalarAffinePullback ((oldModulus j : ℚ) * aux j) (oldShift j)).symbol D.basis ω hF)
        p (n j) (U j)) →
      ∃ work cost : ℝ, p + 16 ≤ work ∧ work ≤ (p + 2) ^ K ∧ 0 ≤ cost ∧ cost ≤ (p + 2) ^ K ∧
        RetainedAffineResidueEpoch D ω hF (⨅ j, U j) (T.scalarAffinePullback (M : ℚ) shift) A work cost C := by
  obtain ⟨F, hFmin, hnormalize⟩ := exists_retained_physical_lower_degree_factorization s
  obtain ⟨S, _, hslow⟩ := exists_scalarAffine_slow_bound (s + 1) ((F + 1) * F)
  obtain ⟨C, D₀, hC, _, hchild⟩ := exists_controlled_affine_residue_child s 1
  let Q : Polynomial ℕ := Polynomial.X + (Polynomial.X + Polynomial.C F) ^ F +
    (Polynomial.X + Polynomial.C S) ^ S + 16
  let R : Polynomial ℕ := (Polynomial.X + Polynomial.C F) ^ F + Q + (Q + 2) ^ D₀
  obtain ⟨K, hK, hbudget⟩ := exists_natPolynomial_fixed_power_budget R
  refine ⟨C, K, hC, hK, ?_⟩
  intro σ J L _ _ _ _ _ d _ _ _ _ D ω hF U v n aux oldModulus M p hp hD hσ hJ
    hv hgraded hheight hn haux hOld hM hdiv hnp hauxp W A hA T shift oldShift oldSides
    hSides hcurrent hphysical hold
  let work := p + (p + F) ^ F + (p + S) ^ S + 16
  have hF0 : 0 ≤ (p + F) ^ F := by positivity
  have hS0 : 0 ≤ (p + S) ^ S := by positivity
  have hpwork16 : p + 16 ≤ work := by dsimp only [work]; linarith
  have hpwork : p ≤ work := by linarith
  have hwork0 : 0 ≤ work := hp.trans hpwork
  have hFwork : (p + F) ^ F ≤ work := by dsimp only [work]; linarith
  have hSwork : (p + S) ^ S ≤ work := by dsimp only [work]; linarith
  have htotal : (p + F) ^ F + work + (work + 2) ^ D₀ ≤ (p + 2) ^ K := by
    simpa [R, Q, work, Polynomial.eval₂_pow] using hbudget p hp
  have hpower0 : 0 ≤ (work + 2) ^ D₀ := by positivity
  have hFbound : (p + F) ^ F ≤ (p + 2) ^ K := by linarith
  have hworkbound : work ≤ (p + 2) ^ K := by linarith
  have hchildbound : (work + 2) ^ D₀ ≤ (p + 2) ^ K := by linarith
  have hApos : ∀ i, 0 < A i := fun i => (Real.exp_pos _).trans_le (hA i)
  obtain ⟨v₀, m, κ, E, b, R₀, hv₀, hWgraded, hvheight, hm, hmp, _, hκ, hprod,
    hE, hR, hb0, hR0, hcoeff, _, _⟩ :=
    hnormalize D ω hF U v n aux oldModulus M p hp hD hσ hJ hv hgraded hheight
      hn haux hOld hM hdiv hnp hauxp W A
      (fun i => (Real.exp_le_exp.mpr hFbound).trans (hA i))
      T shift oldShift oldSides hSides hcurrent hphysical hold
  have hmpwork : (m : ℝ) ≤ Real.exp work := hmp.trans (Real.exp_le_exp.mpr hFwork)
  obtain ⟨P, hP, hPb, hconstruct⟩ := hchild D ω hF work hwork0 (hD.mono D hpwork)
    (hσ.trans hpwork) m hm hmpwork
  obtain ⟨cost, hcost0, hcost, hfixed⟩ := hconstruct (⨅ j, U j) v₀ hv₀
    (fun i j => (hvheight i j).trans hFwork) b hcoeff hb0
  have hEcoeff := D.filtration.polynomialSlowBound_mono D.basis (fun _ : σ => 1) A hApos
    (Real.exp_le_exp.mpr (shifted_power_le_fixed_base hp F hFmin)) E hE
  refine ⟨work, cost, hpwork16, hworkbound, hcost0, hcost.trans hchildbound,
    v₀, m, P, hP, κ, E, b, R₀, hv₀, hWgraded, fun i j => (hvheight i j).trans hFwork,
    hm, hmpwork, hPb, hκ, hprod, ?_, ?_, hR, hb0, hR0, hcoeff, hfixed⟩
  · exact D.filtration.polynomialSlowBound_mono D.basis (fun _ : σ => 1) A hApos
      (Real.exp_le_exp.mpr (by linarith)) E hE
  · intro B hB r h hh hr
    have hpull := hslow D.filtration D.basis p hp hσ A B hApos hB E hEcoeff r h hh hr
    exact D.filtration.polynomialSlowBound_mono D.basis (fun _ : σ => 1) B hB
      (Real.exp_le_exp.mpr (by linarith)) _ hpull

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AdaptedAnchoredComparison
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct BigOperators

theorem anchored_auxiliary_piece_residue_pair {σ L : Type*} [Fintype σ] [DecidableEq σ]
    [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d} (T : D.Niltest (fun _ : σ => 1))
    (lo : σ → ℤ) (N : σ → ℕ) (cells : ∀ i, FiniteProgressionPartition (N i))
    (hstep : ∀ i k, (cells i).step k = 1) (hpos : ∀ i k, 0 < (cells i).length k)
    (M P : ℕ) (hM : 0 < M) (hP : 0 < P) (u v : σ → ℤ) (J : σ → ℕ)
    (hv : ∀ i, v i ≡ u i [ZMOD (M : ℤ)]) (hcop : ∀ i, (M * (M * P)).Coprime (J i))
    (k : AuxiliaryBoxLabels cells (fun _ => M) (fun _ => M * P) u)
    (hk₀ : 0 < (partitionCell (baseAuxiliaryBoxCell lo N cells (fun _ => M) (fun _ => M * P)
      (fun _ => Nat.mul_pos hM hP) u) k).card)
    (hk₁ : 0 < (partitionCell (refinedAuxiliaryBoxCell lo N cells (fun _ => M) (fun _ => M * P) J
      (fun _ => Nat.mul_pos hM hP) u v hv) k).card) :
    let Q := Nat.lcm M (M * P)
    let lo' : σ → ℤ := fun i => intervalCellLower (lo i) (cells i) (k i).1
    let N' : σ → ℕ := fun i => (cells i).length (k i).1
    ∃ w z : σ → ℤ,
      (∀ i, lo' i ≤ w i ∧ w i < lo' i + N' i) ∧
      (∀ i, lo' i ≤ z i ∧ z i < lo' i + N' i) ∧
      (∀ i, w i ≡ u i [ZMOD (M : ℤ)]) ∧
      (∀ i, z i ≡ v i [ZMOD (M * J i : ℕ)]) ∧
      (∀ i, z i ≡ w i [ZMOD (Q : ℤ)]) ∧
      Nonempty (IntegerResidueBox lo' (fun i => lo' i + N' i) (fun _ => (Q : ℤ)) w) ∧
      Nonempty (IntegerResidueBox lo' (fun i => lo' i + N' i) (fun i => (Q * J i : ℕ)) z) ∧
      let S := T.scalarAffinePullback (Q / M : ℕ) (fun i => (commonStrideIndex u M w i : ℚ))
      (𝔼 x ∈ partitionCell (baseAuxiliaryBoxCell lo N cells (fun _ => M) (fun _ => M * P)
        (fun _ => Nat.mul_pos hM hP) u) k, residueBoxStrideValue T.eval u M x) =
        residuePairMean S.eval lo' N' Q w z J false ∧
      (𝔼 x ∈ partitionCell (refinedAuxiliaryBoxCell lo N cells (fun _ => M) (fun _ => M * P) J
        (fun _ => Nat.mul_pos hM hP) u v hv) k, residueBoxStrideValue T.eval u M x) =
        residuePairMean S.eval lo' N' Q w z J true := by
  intro Q lo' N'
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hk₀
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hk₁
  let w : σ → ℤ := fun i => (x i).val
  let z : σ → ℤ := fun i => (y i).val
  have hx' := (mem_boxAuxiliaryCell_iff lo N cells hstep (fun _ => M) (fun _ => M * P)
    (fun _ => Nat.mul_pos hM hP) u (fun _ => (M : ℤ)) u (fun _ _ ht => ht) k x).mp hx
  have hy' := (mem_boxAuxiliaryCell_iff lo N cells hstep (fun _ => M) (fun _ => M * P)
    (fun _ => Nat.mul_pos hM hP) u (fun i => (M * J i : ℕ)) v
    (fun i => refinedResidue_implies_base M (J i) (u i) (v i) (hv i)) k y).mp hy
  have hw : ∀ i, w i ≡ u i [ZMOD (M : ℤ)] := fun i => (Finset.mem_filter.mp (x i).property).2
  have hz : ∀ i, z i ≡ v i [ZMOD (M * J i : ℕ)] := fun i => (Finset.mem_filter.mp (y i).property).2
  have hcombine₀ : ∀ i (t : ℤ),
      (t ≡ u i [ZMOD (M : ℤ)] ∧ t ≡ ((k i).2.val.val : ℤ) [ZMOD (M * P : ℕ)]) ↔
        t ≡ w i [ZMOD (Q : ℤ)] := by
    intro i t
    exact residue_constraints_iff_lcm (hw i) (hx' i).2 t
  have hcombine₁ : ∀ i (t : ℤ),
      (t ≡ v i [ZMOD (M * J i : ℕ)] ∧ t ≡ ((k i).2.val.val : ℤ) [ZMOD (M * P : ℕ)]) ↔
        t ≡ z i [ZMOD (Q * J i : ℕ)] := by
    intro i t
    have hc := ((k i).2.refinedConstraint_iff (hcop i) (v i) (hv i) (z i)).mp ⟨hz i, (hy' i).2⟩
    exact ((k i).2.refinedConstraint_iff (hcop i) (v i) (hv i) t).trans
      ⟨fun ht => ht.trans hc.symm, fun ht => ht.trans hc⟩
  have hzw : ∀ i, z i ≡ w i [ZMOD (Q : ℤ)] := fun i => (hcombine₀ i (z i)).mp
    ⟨refinedResidue_implies_base M (J i) (u i) (v i) (hv i) (z i) (hz i), (hy' i).2⟩
  have hMQ : M ∣ Q := Nat.dvd_lcm_left M (M * P)
  refine ⟨w, z, fun i => (hx' i).1, fun i => (hy' i).1, hw, hz, hzw, ?_, ?_, ?_⟩
  · exact ⟨fun i => ⟨w i, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (hx' i).1, Int.ModEq.refl _⟩⟩⟩
  · exact ⟨fun i => ⟨z i, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (hy' i).1, Int.ModEq.refl _⟩⟩⟩
  · intro S
    constructor
    · rw [residuePairMean_false]
      exact (boxAuxiliaryCell_expect lo N cells hstep hpos (fun _ => M) (fun _ => M * P)
        (fun _ => Nat.mul_pos hM hP) u (fun _ => (M : ℤ)) u (fun _ _ ht => ht) k
        (fun _ => (Q : ℤ)) w hcombine₀ (fun t => T.eval (commonStrideIndex u M t))).trans
        (T.residueBoxStride_rebase lo' (fun i => lo' i + N' i) (fun _ => (Q : ℤ)) w u w
          hM hMQ hw (fun _ _ ht => ht))
    · rw [residuePairMean_true]
      exact (boxAuxiliaryCell_expect lo N cells hstep hpos (fun _ => M) (fun _ => M * P)
        (fun _ => Nat.mul_pos hM hP) u (fun i => (M * J i : ℕ)) v
        (fun i => refinedResidue_implies_base M (J i) (u i) (v i) (hv i)) k
        (fun i => (Q * J i : ℕ)) z hcombine₁ (fun t => T.eval (commonStrideIndex u M t))).trans
        (T.residueBoxStride_rebase lo' (fun i => lo' i + N' i) (fun i => (Q * J i : ℕ)) z u w
          hM hMQ hw (fun i => refinedResidue_implies_base Q (J i) (w i) (z i) (hzw i)))

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

noncomputable def AnchoredChildResidueComparison {σ K : Type*} [Fintype σ] [DecidableEq σ]
    [LieRing K] [LieAlgebra ℚ K] {t e : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] K)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)] [T2Space (ℝ ⊗[ℚ] K)]
    (V : RationalFilteredNilmanifold K t e)
    (child : V.filtration.realification.PolynomialOrbit (fun _ : σ => 1))
    (cost η δ : ℝ) (lo : σ → ℤ) (N : σ → ℕ) (M P : ℕ) (u v : σ → ℤ) (J : σ → ℕ) : Prop :=
  let Q := Nat.lcm M (M * P)
  ∃ (lo' : σ → ℤ) (N' : σ → ℕ) (w z : σ → ℤ) (U : V.Niltest (fun _ : σ => 1)),
    (∀ i, lo i ≤ lo' i ∧ lo' i + N' i ≤ lo i + N i) ∧
    (∀ i, 0 < N' i) ∧
    (∀ i, δ * (N i : ℝ) / 8 ≤ (N' i : ℝ) ∧ (N' i : ℝ) ≤ δ * (N i : ℝ) / 2) ∧
    (∀ i, lo' i ≤ w i ∧ w i < lo' i + N' i) ∧
    (∀ i, lo' i ≤ z i ∧ z i < lo' i + N' i) ∧
    (∀ i, w i ≡ u i [ZMOD (M : ℤ)]) ∧
    (∀ i, z i ≡ v i [ZMOD (M * J i : ℕ)]) ∧
    (∀ i, z i ≡ w i [ZMOD (Q : ℤ)]) ∧
    Nonempty (IntegerResidueBox lo' (fun i => lo' i + N' i) (fun _ => (Q : ℤ)) w) ∧
    Nonempty (IntegerResidueBox lo' (fun i => lo' i + N' i) (fun i => (Q * J i : ℕ)) z) ∧
    U.orbit = V.filtration.realification.scalarAffineOrbitHom (Q / M : ℕ)
      (fun i => (commonStrideIndex u M w i : ℚ)) child ∧
    U.UnitIntervalValued ∧ U.ComplexityLE cost ∧
    η ≤ ‖residuePairMean U.eval lo' N' Q w z J false - residuePairMean U.eval lo' N' Q w z J true‖

theorem anchored_child_comparison_of_piece {σ K : Type*} [Fintype σ] [DecidableEq σ]
    [LieRing K] [LieAlgebra ℚ K] {t e : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] K)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)] [T2Space (ℝ ⊗[ℚ] K)]
    (V : RationalFilteredNilmanifold K t e)
    (child : V.filtration.realification.PolynomialOrbit (fun _ : σ => 1))
    (cost η δ : ℝ) (lo : σ → ℤ) (N H : σ → ℕ)
    (hH : ∀ i, 0 < H i) (hHN : ∀ i, H i ≤ N i)
    (hlower : ∀ i, δ * (N i : ℝ) / 8 ≤ (H i : ℝ))
    (hupper : ∀ i, (H i : ℝ) ≤ δ * (N i : ℝ) / 4)
    (M P : ℕ) (hM : 0 < M) (hP : 0 < P) (u v : σ → ℤ) (J : σ → ℕ)
    (hv : ∀ i, v i ≡ u i [ZMOD (M : ℤ)]) (hcop : ∀ i, (M * (M * P)).Coprime (J i))
    (k : AuxiliaryBoxLabels (comparableBoxPartitions N H hH hHN) (fun _ => M) (fun _ => M * P) u)
    (hk₀ : 0 < (partitionCell (baseAuxiliaryBoxCell lo N (comparableBoxPartitions N H hH hHN)
      (fun _ => M) (fun _ => M * P) (fun _ => Nat.mul_pos hM hP) u) k).card)
    (hk₁ : 0 < (partitionCell (refinedAuxiliaryBoxCell lo N (comparableBoxPartitions N H hH hHN)
      (fun _ => M) (fun _ => M * P) J (fun _ => Nat.mul_pos hM hP) u v hv) k).card)
    (U : V.Niltest (fun _ : σ => 1)) (hU : U.orbit = child) (hunit : U.UnitIntervalValued)
    (hcost : U.ComplexityLE cost)
    (hgap : η ≤ ‖(𝔼 x ∈ partitionCell (baseAuxiliaryBoxCell lo N (comparableBoxPartitions N H hH hHN)
        (fun _ => M) (fun _ => M * P) (fun _ => Nat.mul_pos hM hP) u) k, residueBoxStrideValue U.eval u M x) -
      (𝔼 x ∈ partitionCell (refinedAuxiliaryBoxCell lo N (comparableBoxPartitions N H hH hHN)
        (fun _ => M) (fun _ => M * P) J (fun _ => Nat.mul_pos hM hP) u v hv) k, residueBoxStrideValue U.eval u M x)‖) :
    AnchoredChildResidueComparison V child cost η δ lo N M P u v J := by
  let cells := comparableBoxPartitions N H hH hHN
  have hstep : ∀ i j, (cells i).step j = 1 := comparableBoxPartitions_step N H hH hHN
  have hpos : ∀ i j, 0 < (cells i).length j := fun i j =>
    (hH i).trans_le (comparableBoxPartitions_length N H hH hHN i j).1
  obtain ⟨w, z, hwpos, hzpos, hw, hz, hzw, hbase, hfine, hmean₀, hmean₁⟩ :=
    anchored_auxiliary_piece_residue_pair U lo N cells hstep hpos M P hM hP u v J hv hcop k hk₀ hk₁
  let Q := Nat.lcm M (M * P)
  let lo' : σ → ℤ := fun i => intervalCellLower (lo i) (cells i) (k i).1
  let N' : σ → ℕ := fun i => (cells i).length (k i).1
  let S := U.scalarAffinePullback (Q / M : ℕ) (fun i => (commonStrideIndex u M w i : ℚ))
  refine ⟨lo', N', w, z, S, ?_, fun i => hpos i (k i).1, ?_, hwpos, hzpos, hw, hz, hzw,
    hbase, hfine, ?_, hunit, hcost, ?_⟩
  · intro i
    have hend := (cells i).end_le_of_step_one (hstep i) (k i).1 (hpos i (k i).1)
    have hend' : ((cells i).start (k i).1 : ℤ) + (cells i).length (k i).1 ≤ N i := by exact_mod_cast hend
    have hstart : (0 : ℤ) ≤ (cells i).start (k i).1 := Int.natCast_nonneg _
    dsimp only [lo', N', intervalCellLower]
    constructor <;> omega
  · intro i
    have hlen := comparableBoxPartitions_length N H hH hHN i (k i).1
    have hlo : (H i : ℝ) ≤ (N' i : ℝ) := by exact_mod_cast hlen.1
    have hhi : (N' i : ℝ) < 2 * (H i : ℝ) := by exact_mod_cast hlen.2
    exact ⟨(hlower i).trans hlo, by linarith [hupper i]⟩
  · change V.filtration.realification.scalarAffineOrbitHom (Q / M : ℕ)
      (fun i => (commonStrideIndex u M w i : ℚ)) U.orbit = _
    rw [hU]
  · exact hgap.trans_eq (congrArg norm (congrArg₂ (fun a b : ℂ => a - b) hmean₀ hmean₁))

end Erdos3

end

section

namespace Erdos3

open Module RationalFilteredNilmanifold
open scoped TensorProduct

theorem AnchoredChildResidueComparison.rebase
    {σ K : Type*} [Fintype σ] [DecidableEq σ] [LieRing K] [LieAlgebra ℚ K] {t e : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] K)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)] [T2Space (ℝ ⊗[ℚ] K)]
    (V : RationalFilteredNilmanifold K t e) (F : V.AdaptedModelData) (H : ℕ)
    (hH : ∀ i j, RationalHeightLE (V.basis.repr (F.basis i) j) H)
    (child : V.filtration.realification.PolynomialOrbit (fun _ : σ => 1))
    (cost cost' η δ : ℝ) (lo : σ → ℤ) (N : σ → ℕ) (M P : ℕ) (u v : σ → ℤ) (J : σ → ℕ)
    (hcomplex : ∀ U : V.Niltest (fun _ : σ => 1), U.ComplexityLE cost →
      (F.rebaseNiltest H hH U).ComplexityLE cost')
    (hcomparison : AnchoredChildResidueComparison V child cost η δ lo N M P u v J) :
    AnchoredChildResidueComparison F.model child cost' η δ lo N M P u v J := by
  obtain ⟨lo', N', w, z, U, hsub, hpos, hlength, hw, hz, hwu, hzv, hzw,
    hbase, hfine, horbit, hunit, hcost, hgap⟩ := hcomparison
  exact ⟨lo', N', w, z, F.rebaseNiltest H hH U, hsub, hpos, hlength, hw, hz, hwu, hzv, hzw,
    hbase, hfine, horbit, F.rebaseNiltest_unit_interval H hH U hunit, hcomplex U hcost, hgap⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.RetainedEpochRefinement
noncomputable section
namespace OAI

section

namespace Erdos3

open Module NilpotentLieFiltration RationalFilteredNilmanifold
open scoped TensorProduct

theorem RetainedAffineResidueEpoch.compatible_refinement
    {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L (s + 1) d) (ω : Fin d → ℕ)
    (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (T : D.Niltest (fun _ : σ => 1)) (u : σ → ℤ) (M : ℕ) (hM : 0 < M)
    (A : σ → ℝ) (p cost : ℝ) (C : ℕ)
    (hepoch : RetainedAffineResidueEpoch D ω hF W
      (T.scalarAffinePullback (M : ℚ) (fun i => (u i : ℚ))) A p cost C) :
    ∃ (q P : ℕ) (hP : 0 < P) (κ : D.RealGroup)
      (E b R : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group),
      0 < q ∧ (q : ℝ) ≤ Real.exp p ∧ (P : ℝ) ≤ Real.exp ((p + 2) ^ C) ∧ κ ∈ D.realLattice ∧
      HasFixedAffineResidueChild D W b p q P hP C 1 cost ∧
      ∀ (N : ℕ) (v : σ → ℤ), M ∣ N → (∀ i, v i ≡ u i [ZMOD (M : ℤ)]) →
      ∀ B : σ → ℝ, (∀ i, 0 < B i) →
      (∀ i, |(v i : ℝ) - (u i : ℝ)| ≤ (M : ℝ) * A i) →
      (∀ i, (N : ℝ) * B i ≤ (M : ℝ) * A i) →
      let r : ℚ := (N / M : ℕ)
      let delta : σ → ℚ := fun i => (commonStrideIndex u M v i : ℚ)
      let E' := D.filtration.realification.scalarAffineAdaptedHom r delta E
      let b' := D.filtration.realification.scalarAffineAdaptedHom r delta b
      let R' := D.filtration.realification.scalarAffineAdaptedHom r delta R
      E' * b' * R' * D.filtration.realification.adaptedConstantGroupHom (fun _ : σ => 1) κ =
        ⟨⟨(T.scalarAffinePullback (N : ℚ) (fun i => (v i : ℚ))).orbit.log,
          (T.scalarAffinePullback (N : ℚ) (fun i => (v i : ℚ))).orbit.property⟩⟩ ∧
      D.filtration.PolynomialSlowBound D.basis (fun _ : σ => 1) B (Real.exp (p + 2)) E' ∧
      D.filtration.PolynomialRationalGrid D.basis (fun _ : σ => 1) q R' := by
  obtain ⟨v₀, q, P, hP, κ, E, b, R, _, _, _, hq, hqp, hPb, hκ, hprod,
    _, hslow, hgrid, _, _, _, hchild⟩ := hepoch
  refine ⟨q, P, hP, κ, E, b, R, hq, hqp, hPb, hκ, hchild, ?_⟩
  intro N v hMN hv B hB hoffset hspan r delta E' b' R'
  have hbounds := residue_refinement_parameter_bounds u v hM hMN hv A B hoffset hspan
  have horbit : ((T.scalarAffinePullback (M : ℚ) (fun i => (u i : ℚ))).scalarAffinePullback r delta).orbit =
      (T.scalarAffinePullback (N : ℚ) (fun i => (v i : ℚ))).orbit :=
    T.scalarAffinePullback_refinement_orbit u v hMN hv
  have hprod' := (T.scalarAffinePullback (M : ℚ) (fun i => (u i : ℚ))).scalarAffinePullback_normalized_factorization
    E b R κ hprod r delta
  refine ⟨?_, ?_, ?_⟩
  · simpa only [horbit] using hprod'
  · exact hslow B hB r delta
      (fun i => by simpa only [delta, Rat.cast_intCast] using hbounds.1 i)
      (fun i => by simpa only [r, Rat.cast_natCast] using hbounds.2 i)
  · simpa only [Int.cast_natCast] using D.filtration.polynomialRationalGrid_scalarAffine_integer
      D.basis q R hgrid ((N / M : ℕ) : ℤ) (commonStrideIndex u M v)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.ResidueDegreeZero
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct BigOperators

theorem residue_pair_discrepancy_step_zero {σ K : Type*} [Fintype σ] [DecidableEq σ]
    [LieRing K] [LieAlgebra ℚ K] {e : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] K)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)] [T2Space (ℝ ⊗[ℚ] K)]
    (V : RationalFilteredNilmanifold K 0 e) (T : V.Niltest (fun _ : σ => 1))
    (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (u v : σ → ℤ) (J : σ → ℕ)
    (hbase : Nonempty (IntegerResidueBox lo (fun i => lo i + N i) (fun _ => (M : ℤ)) u))
    (hfine : Nonempty (IntegerResidueBox lo (fun i => lo i + N i) (fun i => (M * J i : ℕ)) v)) :
    ‖residuePairMean T.eval lo N M u v J false - residuePairMean T.eval lo N M u v J true‖ = 0 := by
  let := hbase
  let := hfine
  rw [residuePairMean_false, residuePairMean_true]
  simp only [residueBoxStrideValue, RationalFilteredNilmanifold.Niltest.eval_step_zero,
    Fintype.expect_const, sub_self, norm_zero]

theorem not_anchored_child_comparison_step_zero {σ K : Type*} [Fintype σ] [DecidableEq σ]
    [LieRing K] [LieAlgebra ℚ K] {e : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] K)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)] [T2Space (ℝ ⊗[ℚ] K)]
    (V : RationalFilteredNilmanifold K 0 e)
    (child : V.filtration.realification.PolynomialOrbit (fun _ : σ => 1))
    (cost η δ : ℝ) (hη : 0 < η) (lo : σ → ℤ) (N : σ → ℕ)
    (M P : ℕ) (u v : σ → ℤ) (J : σ → ℕ) :
    ¬ AnchoredChildResidueComparison V child cost η δ lo N M P u v J := by
  rintro ⟨lo', N', w, z, U, _, _, _, _, _, _, _, _, hbase, hfine, _, _, _, hgap⟩
  have hzero := residue_pair_discrepancy_step_zero V U lo' N' (Nat.lcm M (M * P)) w z J hbase hfine
  rw [hzero] at hgap
  linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.EpochPhysicalRebase
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

theorem scalarAffineOrbitHom_physical_rebase {σ L : Type*}
    [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (g : F.PolynomialOrbit (fun _ : σ => 1))
    (u v : σ → ℤ) {M N : ℕ} (hM : 0 < M) (hMN : M ∣ N)
    (hv : ∀ i, v i ≡ u i [ZMOD (M : ℤ)]) :
    F.scalarAffineOrbitHom (N : ℚ) (fun i => (v i : ℚ))
      (F.scalarAffineOrbitHom (1 / (M : ℚ)) (fun i => -(u i : ℚ) / M) g) =
      F.scalarAffineOrbitHom (N / M : ℕ) (fun i => (commonStrideIndex u M v i : ℚ)) g := by
  have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [scalarAffineOrbitHom_comp]
  have hscale : (1 / (M : ℚ)) * N = (N / M : ℕ) := by
    calc
      (1 / (M : ℚ)) * N = (N : ℚ) / M := by ring
      _ = (N / M : ℕ) := (div_eq_iff hMq).mpr (by
        exact_mod_cast (show N / M * M = N by rw [mul_comm]; exact Nat.mul_div_cancel' hMN).symm)
  have hshift : (fun i => (1 / (M : ℚ)) * (v i : ℚ) + -(u i : ℚ) / M) =
      (fun i => (commonStrideIndex u M v i : ℚ)) := by
    funext i
    have hi := residue_refinement_offset_identity u v M hv i
    calc
      (1 / (M : ℚ)) * (v i : ℚ) + -(u i : ℚ) / M = ((v i : ℚ) - (u i : ℚ)) / M := by ring
      _ = (commonStrideIndex u M v i : ℚ) := (div_eq_iff hMq).mpr (by nlinarith)
  rw [hscale, hshift]

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.FixedAffineEpochTransition
noncomputable section
namespace OAI

section

namespace Erdos3

open Module NilpotentLieBCHGroup NilpotentLieFiltration RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

theorem exists_separated_residue_event_or_child (s : ℕ) (hs : 1 ≤ s) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ {σ L K : Type*} [Fintype σ] [DecidableEq σ]
      [LieRing L] [LieAlgebra ℚ L] [LieRing K] [LieAlgebra ℚ K]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] K)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)] [T2Space (ℝ ⊗[ℚ] K)] {d t e : ℕ}
      (D : RationalFilteredNilmanifold L s d) (V : RationalFilteredNilmanifold K t e)
      (ω : Fin d → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
      (p work q rho : ℝ), 0 ≤ p → p ≤ work → p ≤ q → (Fintype.card σ : ℝ) ≤ q →
      verticalDecompositionBudget p ≤ q → 0 < rho → rho⁻¹ ≤ Real.exp p →
      ∀ (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
        (b : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group)
        (child : V.filtration.realification.PolynomialOrbit (fun _ : σ => 1))
        (q₀ P C a : ℕ) (hP : 0 < P) (cost : ℝ),
      FixedResidueDescent D W V (fun _ : σ => 1) b child work q₀ P hP C a cost →
      ∀ T : D.Niltest (fun _ : σ => 1), T.UnitIntervalValued → T.ComplexityLE p →
      ∀ (E R : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group)
        (κ : D.RealGroup), κ ∈ D.realLattice →
        E * b * R * D.filtration.realification.adaptedConstantGroupHom (fun _ : σ => 1) κ =
          ⟨⟨T.orbit.log, T.orbit.property⟩⟩ →
        D.filtration.PolynomialRationalGrid D.basis (fun _ : σ => 1) q₀ R →
        ∀ A : σ → ℝ, (∀ i, 0 < A i) →
          D.filtration.PolynomialSlowBound D.basis (fun _ : σ => 1) A (Real.exp ((work + 2) ^ a)) E →
          ∀ (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (_hM : 0 < M) (u v : σ → ℤ) (J : σ → ℕ),
          (∀ i, 0 < J i) → ∀ _hv : ∀ i, v i ≡ u i [ZMOD (M : ℤ)],
          (∀ i, (M * (M * P)).Coprime (J i)) →
          (∀ i, ((M * J i : ℕ) : ℝ) * (Real.exp ((q + B) ^ B) + 1) ≤ (N i : ℝ)) →
          ∀ Δ ε δ : ℝ, 0 < δ → δ ≤ 1 → ε < 1 / 2 →
          2 * (2 * rho + Real.exp (verticalDecompositionBudget p - q)) ≤ Δ / 2 →
          8 * ε + 2 * (Real.exp ((work + 2) ^ C) * δ) ≤ Δ / 4 →
          (∀ i, 8 ≤ δ * (N i : ℝ)) →
          (∀ i, (u i : ℝ) - (M : ℝ) * A i ≤ (lo i : ℝ) ∧
            (lo i : ℝ) + (N i : ℝ) ≤ (u i : ℝ) + (M : ℝ) * A i) →
          (∑ i, ((Nat.lcm M (M * P) * J i : ℕ) : ℝ) / (N i : ℝ)) ≤ δ * ε / 8 →
          Δ ≤ ‖residuePairMean T.eval lo N M u v J false - residuePairMean T.eval lo N M u v J true‖ →
          ResiduePairDimensionDrop D ω hF T W lo N M u v J ((q + B) ^ B) ∨
          AnchoredChildResidueComparison V child cost (Δ / 4) δ lo N M P u v J := by
  obtain ⟨B, hB, hstep⟩ := exists_residue_pair_stability_step s hs
  refine ⟨B, hB, ?_⟩
  intro σ L K _ _ _ _ _ _ _ _ _ _ _ _ _ _ d t e D V ω hF p work q rho hp hpwork hpq hσ hfreq hrho hrhop
    W b child q₀ P C a hP cost hdesc T hunit hT E R κ hκ hprod hgrid A hA hE
    lo N M hM u v J hJ hv hcop hsteplarge Δ ε δ hδ hδone hε hprojection hfreezing
    hlarge hphysical hcount hgap
  rcases hstep D ω hF p q rho hp hpq hσ hfreq hrho hrhop T hunit hT W lo N M u v J
    hM hJ hv hsteplarge with hevent | hprojected
  · exact Or.inl hevent
  · obtain ⟨S, hunitS, hS, hSo, hinvariant, _, hSgap⟩ := hprojected
    have hprodS : E * b * R * D.filtration.realification.adaptedConstantGroupHom (fun _ : σ => 1) κ =
        ⟨⟨S.orbit.log, S.orbit.property⟩⟩ := by
      simpa only [hSo] using hprod
    have hgapS : Δ / 2 ≤
        ‖residuePairMean S.eval lo N M u v J false - residuePairMean S.eval lo N M u v J true‖ := by
      linarith
    simp only [residuePairMean_false, residuePairMean_true] at hgapS
    have hresult := hdesc.half_discrepancy S (hS.mono hpwork) hunitS hinvariant E R κ hκ hprodS hgrid A hA hE
      M hM lo N u v J hJ hv hcop (Δ / 2) ε δ hδ hδone hε
      (by nlinarith : 8 * ε + 2 * (Real.exp ((work + 2) ^ C) * δ) ≤ (Δ / 2) / 2)
      hlarge hphysical hcount hgapS
    obtain ⟨H, hH, hHN, hlower, hupper, k, hk₀, hk₁, U, hU, hunitU, hcostU, hgapU⟩ := hresult
    exact Or.inr (anchored_child_comparison_of_piece V child cost (Δ / 4) δ lo N H hH hHN
      hlower hupper M P hM hP u v J hv hcop k hk₀ hk₁ U hU hunitU hcostU
      (by simpa only [show (Δ / 2) / 2 = Δ / 4 by ring] using hgapU))

end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieFiltration RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

noncomputable def FixedAffineEpochTransition
    {σ L K : Type*} [Fintype σ] [DecidableEq σ]
    [LieRing L] [LieAlgebra ℚ L] [LieRing K] [LieAlgebra ℚ K]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    [TopologicalSpace (ℝ ⊗[ℚ] K)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)] [T2Space (ℝ ⊗[ℚ] K)] {s d t e : ℕ}
    (D : RationalFilteredNilmanifold L s d)
    (ω : Fin d → ℕ)
    (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (T : D.Niltest (fun _ : σ => 1)) (A : σ → ℝ)
    (V : RationalFilteredNilmanifold K t e)
    (child : V.filtration.realification.PolynomialOrbit (fun _ : σ => 1))
    (work cost : ℝ) (P C B : ℕ) : Prop :=
  ∀ p : ℝ, 0 ≤ p → p ≤ work → ∀ (r : ℤ) (h : σ → ℤ) (A' : σ → ℝ),
    (∀ i, 0 < A' i) → (∀ i, |(h i : ℝ)| ≤ A i) →
    (∀ i, |(r : ℝ)| * A' i ≤ A i) →
    ∀ S : D.Niltest (fun _ : σ => 1),
      S.orbit = D.filtration.realification.scalarAffineOrbitHom (r : ℚ)
        (fun i => (h i : ℚ)) T.orbit →
      S.UnitIntervalValued → S.ComplexityLE p →
      ∀ q rho : ℝ, p ≤ q → (Fintype.card σ : ℝ) ≤ q →
        verticalDecompositionBudget p ≤ q → 0 < rho → rho⁻¹ ≤ Real.exp p →
        ∀ (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ), 0 < M →
          ∀ (u v : σ → ℤ) (J : σ → ℕ), (∀ i, 0 < J i) →
          (∀ i, v i ≡ u i [ZMOD (M : ℤ)]) →
          (∀ i, (M * (M * P)).Coprime (J i)) →
          (∀ i, ((M * J i : ℕ) : ℝ) * (Real.exp ((q + B) ^ B) + 1) ≤ (N i : ℝ)) →
          ∀ Δ ε δ : ℝ, 0 < δ → δ ≤ 1 → ε < 1 / 2 →
          2 * (2 * rho + Real.exp (verticalDecompositionBudget p - q)) ≤ Δ / 2 →
          8 * ε + 2 * (Real.exp ((work + 2) ^ C) * δ) ≤ Δ / 4 →
          (∀ i, 8 ≤ δ * (N i : ℝ)) →
          (∀ i, (u i : ℝ) - (M : ℝ) * A' i ≤ (lo i : ℝ) ∧
            (lo i : ℝ) + (N i : ℝ) ≤ (u i : ℝ) + (M : ℝ) * A' i) →
          (∑ i, ((Nat.lcm M (M * P) * J i : ℕ) : ℝ) / (N i : ℝ)) ≤ δ * ε / 8 →
          Δ ≤ ‖residuePairMean S.eval lo N M u v J false - residuePairMean S.eval lo N M u v J true‖ →
          ResiduePairDimensionDrop D ω hF S W lo N M u v J ((q + B) ^ B) ∨
          AnchoredChildResidueComparison V
            (V.filtration.realification.scalarAffineOrbitHom (r : ℚ) (fun i => (h i : ℚ)) child)
            cost (Δ / 4) δ lo N M P u v J

theorem exists_fixed_affine_epoch_transition (s : ℕ) (hs : 1 ≤ s) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ {σ L K : Type*} [Fintype σ] [DecidableEq σ]
      [LieRing L] [LieAlgebra ℚ L] [LieRing K] [LieAlgebra ℚ K]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] K)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)] [T2Space (ℝ ⊗[ℚ] K)] {d t e : ℕ}
      (D : RationalFilteredNilmanifold L s d) (V : RationalFilteredNilmanifold K t e)
      (ω : Fin d → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
      (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
      (T : D.Niltest (fun _ : σ => 1)) (A : σ → ℝ)
      (work cost : ℝ) (q₀ P C : ℕ) (hP : 0 < P), 0 ≤ work →
      ∀ (E b R : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group)
        (κ : D.RealGroup),
      κ ∈ D.realLattice →
      E * b * R * D.filtration.realification.adaptedConstantGroupHom (fun _ : σ => 1) κ =
        ⟨⟨T.orbit.log, T.orbit.property⟩⟩ →
      D.filtration.PolynomialRationalGrid D.basis (fun _ : σ => 1) q₀ R →
      (∀ A' : σ → ℝ, (∀ i, 0 < A' i) → ∀ (r : ℚ) (h : σ → ℚ),
        (∀ i, |(h i : ℝ)| ≤ A i) → (∀ i, |(r : ℝ)| * A' i ≤ A i) →
        D.filtration.PolynomialSlowBound D.basis (fun _ : σ => 1) A' (Real.exp (work + 2))
          (D.filtration.realification.scalarAffineAdaptedHom r h E)) →
      ∀ child : V.filtration.realification.PolynomialOrbit (fun _ : σ => 1),
      FixedAffineResidueDescent D W V b child work q₀ P hP C 1 cost →
      FixedAffineEpochTransition D ω hF W T A V child work cost P C B := by
  obtain ⟨B, hB, hstep⟩ := exists_separated_residue_event_or_child s hs
  refine ⟨B, hB, ?_⟩
  intro σ L K _ _ _ _ _ _ _ _ _ _ _ _ _ _ d t e D V ω hF W T A work cost q₀ P C hP _hwork
    E b R κ hκ hprod hgrid hslow child hchild p hp hpwork r h A' hA' hh hr S hS hunit hcost q rho hpq hσ hfreq hrho hrhop
    lo N M hM u v J hJ hv hcop hsteplarge Δ ε δ hδ hδone hε hprojection hfreezing
    hlarge hphysical hcount hgap
  let E' := D.filtration.realification.scalarAffineAdaptedHom (r : ℚ) (fun i => (h i : ℚ)) E
  let b' := D.filtration.realification.scalarAffineAdaptedHom (r : ℚ) (fun i => (h i : ℚ)) b
  let R' := D.filtration.realification.scalarAffineAdaptedHom (r : ℚ) (fun i => (h i : ℚ)) R
  have horbit : (T.scalarAffinePullback (r : ℚ) (fun i => (h i : ℚ))).orbit = S.orbit := hS.symm
  have hprod' : E' * b' * R' *
      D.filtration.realification.adaptedConstantGroupHom (fun _ : σ => 1) κ =
        ⟨⟨S.orbit.log, S.orbit.property⟩⟩ := by
    simpa only [horbit] using T.scalarAffinePullback_normalized_factorization E b R κ hprod
      (r : ℚ) (fun i => (h i : ℚ))
  have hgrid' := D.filtration.polynomialRationalGrid_scalarAffine_integer D.basis q₀ R hgrid r h
  have hslow' := hslow A' hA' (r : ℚ) (fun i => (h i : ℚ))
    (fun i => by simpa only [Rat.cast_intCast] using hh i)
    (fun i => by simpa only [Rat.cast_intCast] using hr i)
  exact hstep D V ω hF p work q rho hp hpwork hpq hσ hfreq hrho hrhop W b'
    (V.filtration.realification.scalarAffineOrbitHom (r : ℚ) (fun i => (h i : ℚ)) child)
    q₀ P C 1 hP cost (hchild r h) S hunit hcost E' R' κ hκ hprod' hgrid' A' hA'
    (by simpa only [pow_one] using hslow') lo N M hM u v J hJ hv hcop hsteplarge
    Δ ε δ hδ hδone hε hprojection hfreezing hlarge hphysical hcount hgap

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PhysicalEpochComparison
noncomputable section
namespace OAI

section

namespace Erdos3

open Module NilpotentLieFiltration
open scoped TensorProduct

variable {σ L : Type*}
  [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

structure EpochSymbolRecord (D : RationalFilteredNilmanifold L s d) (ω : Fin d → ℕ)
    (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
    (T : D.Niltest (fun _ : σ => 1)) where
  fast : LieSubalgebra ℚ D.filtration.AssociatedGraded
  spanning : Fin d → D.filtration.AssociatedGraded
  budget : ℝ
  denominator : ℕ
  modulus : ℕ
  auxiliary : ℕ
  shift : σ → ℚ
  sides : σ → ℝ
  denominator_pos : 0 < denominator
  modulus_pos : 0 < modulus
  auxiliary_pos : 0 < auxiliary
  sides_pos : ∀ i, 0 < sides i
  denominator_le : (denominator : ℝ) ≤ Real.exp budget
  span_eq : Submodule.span ℚ (Set.range spanning) = fast.toSubmodule
  graded : BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis ω hF) ω fast.toSubmodule
  height_le : ∀ i j, rationalLogHeight
    ((D.filtration.associatedGradedBasis D.basis ω hF).repr (spanning i) j) ≤ budget
  factorization : D.filtration.SymbolFactorizationIn D.basis ω hF sides
    ((T.scalarAffinePullback ((modulus : ℚ) * auxiliary) shift).symbol D.basis ω hF)
    budget denominator fast

namespace EpochSymbolRecord

variable {D : RationalFilteredNilmanifold L s d} {ω : Fin d → ℕ}
  {hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i})}
  {T : D.Niltest (fun _ : σ => 1)}

def Controlled (r : EpochSymbolRecord D ω hF T) (W : σ → ℝ) (p : ℝ) : Prop :=
  r.budget ≤ p ∧ (r.auxiliary : ℝ) ≤ Real.exp p ∧
    ∀ i, Real.exp (-p) * W i ≤ ((r.modulus : ℝ) * r.auxiliary) * r.sides i

theorem transport (r : EpochSymbolRecord D ω hF T) (W : σ → ℝ) (p : ℝ)
    (hp : 0 ≤ p) (hr : r.Controlled W p)
    (M : ℕ) (hM : 0 < M) (hdiv : r.modulus ∣ M)
    (shift : σ → ℚ) (A : σ → ℝ) (hA : ∀ i, 0 < A i)
    (hcurrent : ∀ i, (M : ℝ) * A i ≤ W i) :
    D.filtration.SymbolFactorizationIn D.basis ω hF A
      ((T.scalarAffinePullback (M : ℚ) shift).symbol D.basis ω hF)
      (p + (s : ℝ) * p) (r.denominator * r.auxiliary ^ s) r.fast := by
  have h := T.scalarAffinePullback_residue_factorization D.basis ω hF
    r.modulus_pos hM r.auxiliary_pos hdiv r.shift shift r.factorization r.sides_pos hA hp hr.2.2 hcurrent
  exact h.mono D.filtration D.basis ω hF (by linarith [hr.1]) hA

end EpochSymbolRecord

end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieFiltration
open scoped TensorProduct

variable {σ L : Type*}
  [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {ω : Fin d → ℕ}
  {hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i})}
  {T : D.Niltest (fun _ : σ => 1)}

noncomputable def epochRecordIntersection : List (EpochSymbolRecord D ω hF T) →
    LieSubalgebra ℚ D.filtration.AssociatedGraded
  | [] => ⊤
  | r :: rs => r.fast ⊓ epochRecordIntersection rs

inductive EpochRecordHistory : List (EpochSymbolRecord D ω hF T) → Prop
  | nil : EpochRecordHistory []
  | cons {r : EpochSymbolRecord D ω hF T} {rs : List (EpochSymbolRecord D ω hF T)}
      (history : EpochRecordHistory rs)
      (drop : finrank ℚ ↥(epochRecordIntersection rs ⊓ r.fast) <
        finrank ℚ (epochRecordIntersection rs)) : EpochRecordHistory (r :: rs)

theorem epochRecordIntersection_eq_iInf (rs : List (EpochSymbolRecord D ω hF T)) :
    epochRecordIntersection rs = ⨅ i : Fin rs.length, (rs.get i).fast := by
  induction rs with
  | nil => simp [epochRecordIntersection]
  | cons r rs ih =>
    change r.fast ⊓ epochRecordIntersection rs = ⨅ i : Fin (r :: rs).length, ((r :: rs).get i).fast
    apply le_antisymm
    · apply le_iInf
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact inf_le_left
      · have hle : epochRecordIntersection rs ≤ (rs.get j).fast := by rw [ih]; exact iInf_le _ j
        exact inf_le_right.trans hle
    · apply le_inf
      · exact iInf_le _ (0 : Fin (r :: rs).length)
      · rw [ih]
        exact le_iInf fun j => iInf_le _ j.succ

theorem EpochRecordHistory.length_add_finrank_le {rs : List (EpochSymbolRecord D ω hF T)}
    (h : EpochRecordHistory rs) :
    rs.length + finrank ℚ (epochRecordIntersection rs) ≤
      finrank ℚ (⊤ : LieSubalgebra ℚ D.filtration.AssociatedGraded) := by
  induction rs with
  | nil =>
    simp only [List.length_nil, epochRecordIntersection, Nat.zero_add]
    exact Nat.le_refl _
  | cons r rs ih =>
    cases h with
    | cons history drop =>
      have htail := ih history
      change rs.length + 1 + finrank ℚ ↥(r.fast ⊓ epochRecordIntersection rs) ≤ _
      rw [inf_comm r.fast]
      omega

theorem EpochRecordHistory.length_le_dimension {rs : List (EpochSymbolRecord D ω hF T)}
    (h : EpochRecordHistory rs) : rs.length ≤ d := by
  have hrank := h.length_add_finrank_le
  have htop := lie_subalgebra_finrank_le (D.filtration.associatedGradedBasis D.basis ω hF)
    (⊤ : LieSubalgebra ℚ D.filtration.AssociatedGraded)
  simp only [Fintype.card_fin] at htop
  omega

theorem EpochRecordHistory.prepend_stack_event
    {r : EpochSymbolRecord D ω hF T} {rs : List (EpochSymbolRecord D ω hF T)}
    (hdrop : finrank ℚ ↥(epochRecordIntersection rs ⊓ r.fast) <
      finrank ℚ (epochRecordIntersection rs))
    {oldTail newTail : List ℕ} (hlen : newTail.length = oldTail.length)
    (hbounded : ∀ q ∈ newTail, q ≤ d) :
    EpochStackEvent d (finrank ℚ (epochRecordIntersection rs) :: oldTail)
      (finrank ℚ (epochRecordIntersection (r :: rs)) :: newTail) := by
  apply EpochStackEvent.head _ hlen hbounded
  change finrank ℚ ↥(r.fast ⊓ epochRecordIntersection rs) < _
  rw [inf_comm r.fast]
  exact hdrop

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct

universe u v

structure PhysicalEpochSource (σ : Type u) [Fintype σ] (s bound : ℕ) where
  Carrier : Type v
  [lieRing : LieRing Carrier]
  [lieAlgebra : LieAlgebra ℚ Carrier]
  [topology : TopologicalSpace (ℝ ⊗[ℚ] Carrier)]
  [topologicalAddGroup : IsTopologicalAddGroup (ℝ ⊗[ℚ] Carrier)]
  [continuousSMul : ContinuousSMul ℝ (ℝ ⊗[ℚ] Carrier)]
  [t2Space : T2Space (ℝ ⊗[ℚ] Carrier)]
  dimension : ℕ
  dimension_le : dimension ≤ bound
  model : RationalFilteredNilmanifold Carrier s dimension
  weights : Fin dimension → ℕ
  adapted : ∀ j, model.filtration.layer j = Submodule.span ℚ (model.basis '' {i | j ≤ weights i})
  fixedMap : model.Niltest (fun _ : σ => 1)
  lower : σ → ℤ
  sides : σ → ℕ
  sides_pos : ∀ i, 0 < sides i
  incomingBudget : ℝ
  recordBudget : ℝ
  incoming_nonneg : 0 ≤ incomingBudget
  incoming_le_record : incomingBudget ≤ recordBudget
  geometry : model.GeometryComplexityLE incomingBudget
  coordinates_le : (Fintype.card σ : ℝ) ≤ incomingBudget

attribute [instance] PhysicalEpochSource.lieRing PhysicalEpochSource.lieAlgebra
  PhysicalEpochSource.topology PhysicalEpochSource.topologicalAddGroup
  PhysicalEpochSource.continuousSMul PhysicalEpochSource.t2Space

structure PhysicalEpochRecords {σ : Type u} [Fintype σ] {s bound : ℕ}
    (base : PhysicalEpochSource.{u, v} σ s bound) where
  records : List (EpochSymbolRecord base.model base.weights base.adapted base.fixedMap)
  history : EpochRecordHistory records
  controlled : ∀ r ∈ records, r.Controlled (fun i => (base.sides i : ℝ)) base.recordBudget

namespace PhysicalEpochRecords

variable {σ : Type u} [Fintype σ] {s bound : ℕ} {base : PhysicalEpochSource.{u, v} σ s bound}

def empty (base : PhysicalEpochSource.{u, v} σ s bound) : PhysicalEpochRecords base where
  records := []
  history := .nil
  controlled := by simp

noncomputable def dimension (state : PhysicalEpochRecords base) : ℕ :=
  finrank ℚ (epochRecordIntersection state.records)

theorem dimension_le (state : PhysicalEpochRecords base) : state.dimension ≤ bound := by
  have h := lie_subalgebra_finrank_le
    (base.model.filtration.associatedGradedBasis base.model.basis base.weights base.adapted)
    (epochRecordIntersection state.records)
  have hdim : state.dimension ≤ base.dimension := by simpa only [dimension, Fintype.card_fin] using h
  exact hdim.trans base.dimension_le

end PhysicalEpochRecords

end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieFiltration
open scoped TensorProduct

theorem exists_retained_epoch_from_records (s : ℕ) :
    ∃ C K : ℕ, 2 ≤ C ∧ 2 ≤ K ∧ ∀ {σ L : Type*} [Fintype σ] [DecidableEq σ]
      [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L (s + 1) d) (ω : Fin d → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
      (T : D.Niltest (fun _ : σ => 1))
      (rs : List (EpochSymbolRecord D ω hF T)), EpochRecordHistory rs →
      ∀ (p : ℝ), 0 ≤ p → D.GeometryComplexityLE p → (Fintype.card σ : ℝ) ≤ p →
      ∀ W : σ → ℝ, (∀ r ∈ rs, r.Controlled W p) →
      ∀ M : ℕ, 0 < M → (∀ r ∈ rs, r.modulus ∣ M) →
      ∀ A : σ → ℝ, (∀ i, Real.exp ((p + 2) ^ K) ≤ A i) →
      (∀ i, (M : ℝ) * A i ≤ W i) → ∀ shift : σ → ℚ,
      ∃ work cost : ℝ, p + 16 ≤ work ∧ work ≤ (p + 2) ^ K ∧ 0 ≤ cost ∧ cost ≤ (p + 2) ^ K ∧
        RetainedAffineResidueEpoch D ω hF (epochRecordIntersection rs)
          (T.scalarAffinePullback (M : ℚ) shift) A work cost C := by
  obtain ⟨C, K, hC, hK, hconstruct⟩ := exists_retained_affine_residue_epoch s
  refine ⟨C, K, hC, hK, ?_⟩
  intro σ L _ _ _ _ d _ _ _ _ D ω hF T rs history p hp hD hσ W hcontrolled M hM hdiv A hA hcurrent shift
  let recordAt : Fin rs.length → EpochSymbolRecord D ω hF T := fun i => rs.get i
  have hmem : ∀ i, recordAt i ∈ rs := fun i => List.get_mem rs i
  have hcontrol : ∀ i, (recordAt i).Controlled W p := fun i => hcontrolled (recordAt i) (hmem i)
  have hcount : (Fintype.card (Fin rs.length) : ℝ) ≤ p := by
    have hc : (rs.length : ℝ) ≤ d := by exact_mod_cast history.length_le_dimension
    simpa only [Fintype.card_fin] using hc.trans hD.1
  have hfactor : ∀ i, D.filtration.SymbolFactorizationIn D.basis ω hF (recordAt i).sides
      ((T.scalarAffinePullback (((recordAt i).modulus : ℚ) * (recordAt i).auxiliary) (recordAt i).shift).symbol D.basis ω hF)
      p (recordAt i).denominator (recordAt i).fast := by
    intro i
    exact (recordAt i).factorization.mono D.filtration D.basis ω hF (hcontrol i).1 (recordAt i).sides_pos
  have hresult := hconstruct D ω hF (fun i => (recordAt i).fast) (fun i => (recordAt i).spanning)
    (fun i => (recordAt i).denominator) (fun i => (recordAt i).auxiliary) (fun i => (recordAt i).modulus)
    M p hp hD hσ hcount (fun i => (recordAt i).span_eq) (fun i => (recordAt i).graded)
    (fun i j k => ((recordAt i).height_le j k).trans (hcontrol i).1)
    (fun i => (recordAt i).denominator_pos) (fun i => (recordAt i).auxiliary_pos) (fun i => (recordAt i).modulus_pos)
    hM (fun i => hdiv (recordAt i) (hmem i))
    (fun i => (recordAt i).denominator_le.trans (Real.exp_le_exp.mpr (hcontrol i).1))
    (fun i => (hcontrol i).2.1) W A hA T shift (fun i => (recordAt i).shift) (fun i => (recordAt i).sides)
    (fun i => (recordAt i).sides_pos) hcurrent (fun i => (hcontrol i).2.2) hfactor
  simpa only [epochRecordIntersection_eq_iInf] using hresult

end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieFiltration
open scoped TensorProduct

theorem ResiduePairDimensionDrop.physical_record
    {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L s d) (ω : Fin d → ℕ)
    (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
    (T S : D.Niltest (fun _ : σ => 1))
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (lo : σ → ℤ) (N : σ → ℕ) (m a J : ℕ) (hm : 0 < m) (ha : 0 < a) (hJ : 0 < J)
    (u v : σ → ℤ) (B : ℝ)
    (hS : S.orbit = (T.scalarAffinePullback (m * a : ℕ) (fun i => (u i : ℚ))).orbit)
    (hv : ∀ i, v i ≡ u i [ZMOD (m * a : ℕ)])
    (hwide : ∀ i, 2 * ((m * a * J : ℕ) : ℝ) ≤ (N i : ℝ))
    (hevent : ResiduePairDimensionDrop D ω hF S W lo N (m * a) u v (fun _ => J) B) :
    ∃ r : EpochSymbolRecord D ω hF T,
      r.budget = B ∧ r.auxiliary = a ∧ r.modulus ∣ m * J ∧
      finrank ℚ ↥(W ⊓ r.fast) < finrank ℚ W ∧
      ∀ i, (N i : ℝ) / 2 ≤ ((r.modulus : ℝ) * r.auxiliary) * r.sides i := by
  have hevent' := hevent.of_orbit_eq D ω hF S
    (T.scalarAffinePullback (m * a : ℕ) (fun i => (u i : ℚ))) hS W lo N (m * a) u v (fun _ => J) B
  obtain ⟨flag, l, U, z, hl, hlB, hz, hgraded, hheight, hdrop, hfactor⟩ :=
    hevent'.scalar_record D ω hF T (m * a : ℕ) (fun i => (u i : ℚ)) W lo N (m * a) J u v B
  let f : ℕ := if flag then J else 1
  have hf : 0 < f := by cases flag <;> simp only [f, Bool.false_eq_true, ite_false, ite_true] <;> omega
  have hfJ : f ≤ J := by cases flag <;> simp only [f, Bool.false_eq_true, ite_false, ite_true] <;> omega
  have hpair : ∀ i, residuePairValue u v flag i ≡ u i [ZMOD (m * a : ℕ)] := by
    cases flag
    · exact fun i => Int.ModEq.refl _
    · exact hv
  have hshift : (fun i => ((m * a : ℕ) : ℚ) *
      (commonStrideIndex u (m * a) (residuePairValue u v flag) i : ℚ) + (u i : ℚ)) =
      (fun i => (residuePairValue u v flag i : ℚ)) :=
    funext (residue_refinement_offset_identity u (residuePairValue u v flag) (m * a) hpair)
  have hscale : ((m * a : ℕ) : ℚ) * f = ((m * f : ℕ) : ℚ) * a := by push_cast; ring
  change D.filtration.SymbolFactorizationIn D.basis ω hF
    (fun i => (residueIndexLength (lo i) (lo i + N i) (m * a * f : ℕ)
      (residuePairValue u v flag i) : ℝ))
    ((T.scalarAffinePullback (((m * a : ℕ) : ℚ) * f)
      (fun i => ((m * a : ℕ) : ℚ) * (commonStrideIndex u (m * a) (residuePairValue u v flag) i : ℚ) + (u i : ℚ))).symbol
      D.basis ω hF) B l U at hfactor
  rw [hscale, hshift] at hfactor
  have hlen : ∀ i, 0 < residueIndexLength (lo i) (lo i + N i) (m * a * f : ℕ)
        (residuePairValue u v flag i) ∧
      (N i : ℝ) / 2 ≤ ((m * a * f : ℕ) : ℝ) *
        (residueIndexLength (lo i) (lo i + N i) (m * a * f : ℕ) (residuePairValue u v flag i) : ℝ) := by
    intro i
    apply residueIndexLength_half_width (lo i) (residuePairValue u v flag i) (N i) (m * a * f)
      (Nat.mul_pos (Nat.mul_pos hm ha) hf)
    have hmf : ((m * a * f : ℕ) : ℝ) ≤ (m * a * J : ℕ) := by
      exact_mod_cast Nat.mul_le_mul_left (m * a) hfJ
    linarith [hwide i]
  let r : EpochSymbolRecord D ω hF T := {
    fast := U
    spanning := z
    budget := B
    denominator := l
    modulus := m * f
    auxiliary := a
    shift := fun i => (residuePairValue u v flag i : ℚ)
    sides := fun i => (residueIndexLength (lo i) (lo i + N i) (m * a * f : ℕ)
      (residuePairValue u v flag i) : ℝ)
    denominator_pos := hl
    modulus_pos := Nat.mul_pos hm hf
    auxiliary_pos := ha
    sides_pos := fun i => by exact_mod_cast (hlen i).1
    denominator_le := hlB
    span_eq := hz
    graded := hgraded
    height_le := hheight
    factorization := hfactor }
  refine ⟨r, rfl, rfl, ?_, hdrop, ?_⟩
  · change m * f ∣ m * J
    cases flag <;> simp [f]
  · intro i
    change (N i : ℝ) / 2 ≤ (((m * f : ℕ) : ℝ) * a) * _
    have heq : ((m * f : ℕ) : ℝ) * a = (m * a * f : ℕ) := by push_cast; ring
    rw [heq]
    exact (hlen i).2

end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieFiltration
open scoped TensorProduct

theorem EpochRecordHistory.extend_of_event
    {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L s d) (ω : Fin d → ℕ)
    (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
    (T S : D.Niltest (fun _ : σ => 1)) (W : σ → ℝ) (p B : ℝ)
    (rs : List (EpochSymbolRecord D ω hF T)) (history : EpochRecordHistory rs)
    (hcontrolled : ∀ r ∈ rs, r.Controlled W p)
    (lo : σ → ℤ) (N : σ → ℕ) (m a J : ℕ) (hm : 0 < m) (ha : 0 < a) (hJ : 0 < J)
    (hdiv : ∀ r ∈ rs, r.modulus ∣ m) (hB : B ≤ p) (haB : (a : ℝ) ≤ Real.exp p)
    (u v : σ → ℤ)
    (hS : S.orbit = (T.scalarAffinePullback (m * a : ℕ) (fun i => (u i : ℚ))).orbit)
    (hv : ∀ i, v i ≡ u i [ZMOD (m * a : ℕ)])
    (hwide : ∀ i, 2 * ((m * a * J : ℕ) : ℝ) ≤ (N i : ℝ))
    (hphysical : ∀ i, 2 * (Real.exp (-p) * W i) ≤ (N i : ℝ))
    (hevent : ResiduePairDimensionDrop D ω hF S (epochRecordIntersection rs)
      lo N (m * a) u v (fun _ => J) B) :
    ∃ r : EpochSymbolRecord D ω hF T,
      EpochRecordHistory (r :: rs) ∧
      (∀ t ∈ r :: rs, t.Controlled W p) ∧
      (∀ t ∈ r :: rs, t.modulus ∣ m * J) ∧
      finrank ℚ (epochRecordIntersection (r :: rs)) < finrank ℚ (epochRecordIntersection rs) := by
  obtain ⟨r, hrB, hra, hrdiv, hdrop, hspan⟩ := hevent.physical_record D ω hF T S
    (epochRecordIntersection rs) lo N m a J hm ha hJ u v B hS hv hwide
  have hr : r.Controlled W p := ⟨by simpa only [hrB] using hB,
    by simpa only [hra] using haB, fun i => by linarith [hspan i, hphysical i]⟩
  refine ⟨r, .cons history hdrop, ?_, ?_, ?_⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hr
    · exact hcontrolled t ht
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hrdiv
    · exact (hdiv t ht).trans (dvd_mul_right m J)
  · change finrank ℚ ↥(r.fast ⊓ epochRecordIntersection rs) < _
    rw [inf_comm]
    exact hdrop

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct

universe u v

structure PhysicalEpochComparison {σ : Type u} [Fintype σ] [DecidableEq σ] {s bound : ℕ}
    (base : PhysicalEpochSource.{u, v} σ s bound) (m a J : ℕ) (gap : ℝ) where
  selected_pos : 0 < m
  auxiliary_pos : 0 < a
  pending_pos : 0 < J
  lower : σ → ℤ
  sides : σ → ℕ
  sides_pos : ∀ i, 0 < sides i
  contained : ∀ i, base.lower i ≤ lower i ∧ lower i + sides i ≤ base.lower i + base.sides i
  anchor : σ → ℤ
  refined : σ → ℤ
  anchor_inside : ∀ i, lower i ≤ anchor i ∧ anchor i < lower i + sides i
  refined_inside : ∀ i, lower i ≤ refined i ∧ refined i < lower i + sides i
  compatible : ∀ i, refined i ≡ anchor i [ZMOD (m * a : ℕ)]
  test : base.model.Niltest (fun _ : σ => 1)
  orbit : test.orbit = (base.fixedMap.scalarAffinePullback (m * a : ℕ) (fun i => (anchor i : ℚ))).orbit
  positive : test.UnitIntervalValued
  complexity : test.ComplexityLE base.incomingBudget
  gap_pos : 0 < gap
  gap_le_one : gap ≤ 1
  gap_inverse : gap⁻¹ ≤ Real.exp base.incomingBudget
  discrepancy : gap ≤ ‖residuePairMean test.eval lower sides (m * a) anchor refined (fun _ => J) false -
    residuePairMean test.eval lower sides (m * a) anchor refined (fun _ => J) true‖

namespace PhysicalEpochComparison

variable {σ : Type u} [Fintype σ] [DecidableEq σ] {s bound m a J : ℕ} {gap : ℝ}
  {base : PhysicalEpochSource.{u, v} σ s bound}

theorem base_nonempty (c : PhysicalEpochComparison base m a J gap) :
    Nonempty (IntegerResidueBox c.lower (fun i => c.lower i + c.sides i) (fun _ => (m * a : ℕ)) c.anchor) :=
  ⟨fun i => ⟨c.anchor i, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (c.anchor_inside i), Int.ModEq.refl _⟩⟩⟩

theorem refined_nonempty (c : PhysicalEpochComparison base m a J gap) :
    Nonempty (IntegerResidueBox c.lower (fun i => c.lower i + c.sides i) (fun _ => (m * a * J : ℕ)) c.refined) :=
  ⟨fun i => ⟨c.refined i, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (c.refined_inside i), Int.ModEq.refl _⟩⟩⟩

theorem impossible_at_zero {base : PhysicalEpochSource.{u, v} σ 0 bound}
    (c : PhysicalEpochComparison base m a J gap) : False := by
  have hzero := residue_pair_discrepancy_step_zero base.model c.test c.lower c.sides (m * a)
    c.anchor c.refined (fun _ => J) c.base_nonempty c.refined_nonempty
  have hgap := c.discrepancy
  rw [hzero] at hgap
  linarith [c.gap_pos]

end PhysicalEpochComparison

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PhysicalOrbitRecovery
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

theorem scalarAffineOrbitHom_one_zero {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (g : F.PolynomialOrbit (fun _ : σ => 1)) :
    F.scalarAffineOrbitHom 1 (fun _ => 0) g = g := by
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  change VectorPolynomial.substitute (scalarAffinePolynomial 1 (fun _ => 0)) g.log = g.log
  have h : scalarAffinePolynomial (σ := σ) 1 (fun _ => 0) = fun i => MvPolynomial.X i := by
    funext i
    simp [scalarAffinePolynomial]
  rw [h, VectorPolynomial.substitute_X]

theorem scalarAffineOrbitHom_inverse_recover {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (g : F.PolynomialOrbit (fun _ : σ => 1))
    (M : ℕ) (hM : 0 < M) (u : σ → ℤ) :
    F.scalarAffineOrbitHom (M : ℚ) (fun i => (u i : ℚ))
      (F.scalarAffineOrbitHom (1 / (M : ℚ)) (fun i => -(u i : ℚ) / M) g) = g := by
  rw [scalarAffineOrbitHom_comp]
  have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hscale : (1 / (M : ℚ)) * M = 1 := by field_simp
  have hshift : (fun i => (1 / (M : ℚ)) * (u i : ℚ) + -(u i : ℚ) / M) = fun _ => 0 := by
    funext i
    ring
  rw [hscale, hshift, scalarAffineOrbitHom_one_zero]

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AnchoredEpochVisit
noncomputable section
namespace OAI

section

namespace Erdos3

open Module NilpotentLieFiltration RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

theorem FixedAffineEpochTransition.on_anchored_box
    {σ L K : Type*} [Fintype σ] [DecidableEq σ]
    [LieRing L] [LieAlgebra ℚ L] [LieRing K] [LieAlgebra ℚ K]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    [TopologicalSpace (ℝ ⊗[ℚ] K)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)] [T2Space (ℝ ⊗[ℚ] K)] {s d t e : ℕ}
    (D : RationalFilteredNilmanifold L s d)
    (ω : Fin d → ℕ)
    (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (T : D.Niltest (fun _ : σ => 1))
    (V : RationalFilteredNilmanifold K t e)
    (child : V.filtration.realification.PolynomialOrbit (fun _ : σ => 1))
    (work cost : ℝ) (P C B : ℕ)
    (lo₀ u₀ : σ → ℤ) (N₀ : σ → ℕ) (M₀ : ℕ) (hM₀ : 0 < M₀)
    (hu₀ : ∀ i, lo₀ i ≤ u₀ i ∧ u₀ i < lo₀ i + N₀ i)
    (htransition : FixedAffineEpochTransition D ω hF W T
      (fun i => (N₀ i : ℝ) / M₀) V child work cost P C B)
    (p : ℝ) (hp : 0 ≤ p) (hpwork : p ≤ work)
    (lo u v : σ → ℤ) (N : σ → ℕ) (M : ℕ) (J : σ → ℕ) (hM : 0 < M)
    (hdiv : M₀ ∣ M) (hucompat : ∀ i, u i ≡ u₀ i [ZMOD (M₀ : ℤ)])
    (hu : ∀ i, lo i ≤ u i ∧ u i < lo i + N i)
    (hsub : ∀ i, lo₀ i ≤ lo i ∧ lo i + N i ≤ lo₀ i + N₀ i)
    (hN : ∀ i, 0 < N i)
    (S : D.Niltest (fun _ : σ => 1))
    (hS : S.orbit = D.filtration.realification.scalarAffineOrbitHom (M / M₀ : ℕ)
      (fun i => (commonStrideIndex u₀ M₀ u i : ℚ)) T.orbit)
    (hunit : S.UnitIntervalValued) (hcost : S.ComplexityLE p)
    (q rho : ℝ) (hpq : p ≤ q) (hσ : (Fintype.card σ : ℝ) ≤ q)
    (hfreq : verticalDecompositionBudget p ≤ q) (hrho : 0 < rho) (hrhop : rho⁻¹ ≤ Real.exp p)
    (hJ : ∀ i, 0 < J i) (hv : ∀ i, v i ≡ u i [ZMOD (M : ℤ)])
    (hcop : ∀ i, (M * (M * P)).Coprime (J i))
    (hsteplarge : ∀ i, ((M * J i : ℕ) : ℝ) * (Real.exp ((q + B) ^ B) + 1) ≤ (N i : ℝ))
    (Δ ε δ : ℝ) (hδ : 0 < δ) (hδone : δ ≤ 1) (hε : ε < 1 / 2)
    (hprojection : 2 * (2 * rho + Real.exp (verticalDecompositionBudget p - q)) ≤ Δ / 2)
    (hfreezing : 8 * ε + 2 * (Real.exp ((work + 2) ^ C) * δ) ≤ Δ / 4)
    (hlarge : ∀ i, 8 ≤ δ * (N i : ℝ))
    (hcount : (∑ i, ((Nat.lcm M (M * P) * J i : ℕ) : ℝ) / (N i : ℝ)) ≤ δ * ε / 8)
    (hgap : Δ ≤ ‖residuePairMean S.eval lo N M u v J false - residuePairMean S.eval lo N M u v J true‖) :
    ResiduePairDimensionDrop D ω hF S W lo N M u v J ((q + B) ^ B) ∨
    AnchoredChildResidueComparison V
      (V.filtration.realification.scalarAffineOrbitHom (M / M₀ : ℕ)
        (fun i => (commonStrideIndex u₀ M₀ u i : ℚ)) child)
      cost (Δ / 4) δ lo N M P u v J := by
  obtain ⟨hA, hshift, hscale, hphysical⟩ := anchored_residue_refinement_bounds
    lo₀ lo u₀ u N₀ N hM₀ hM hdiv hucompat hu₀ hsub hu hN
  have h := htransition p hp hpwork ((M / M₀ : ℕ) : ℤ) (commonStrideIndex u₀ M₀ u)
    (fun i => (N i : ℝ) / M) hA hshift
    (fun i => by simpa only [Int.cast_natCast] using hscale i) S
    (by simpa only [Int.cast_natCast] using hS) hunit hcost q rho hpq hσ hfreq hrho hrhop
    lo N M hM u v J hJ hv hcop hsteplarge Δ ε δ hδ hδone hε hprojection hfreezing
    hlarge hphysical hcount hgap
  simpa only [Int.cast_natCast] using h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.ControlledAdaptedEpochChild
noncomputable section
namespace OAI

section

namespace Erdos3

open Module RationalFilteredNilmanifold
open scoped TensorProduct

variable {σ L K : Type*} [Fintype σ] [DecidableEq σ]
  [LieRing L] [LieAlgebra ℚ L] [LieRing K] [LieAlgebra ℚ K]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [TopologicalSpace (ℝ ⊗[ℚ] K)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)] [T2Space (ℝ ⊗[ℚ] K)] {s d t e : ℕ}

theorem FixedAffineEpochTransition.rebase_child
    (D : RationalFilteredNilmanifold L s d) (ω : Fin d → ℕ)
    (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (T : D.Niltest (fun _ : σ => 1)) (A : σ → ℝ)
    (V : RationalFilteredNilmanifold K t e) (F : V.AdaptedModelData) (H : ℕ)
    (hH : ∀ i j, RationalHeightLE (V.basis.repr (F.basis i) j) H)
    (child : V.filtration.realification.PolynomialOrbit (fun _ : σ => 1))
    (work cost cost' : ℝ) (P C B : ℕ)
    (hcomplex : ∀ U : V.Niltest (fun _ : σ => 1), U.ComplexityLE cost →
      (F.rebaseNiltest H hH U).ComplexityLE cost')
    (htransition : FixedAffineEpochTransition D ω hF W T A V child work cost P C B) :
    FixedAffineEpochTransition D ω hF W T A F.model child work cost' P C B := by
  intro p hp hpwork r h A' hA' hh hr S hS hunit hcost q rho hpq hσ hfreq hrho hrhop
    lo N M hM u v J hJ hv hcop hsteplarge Δ ε δ hδ hδone hε hprojection hfreezing
    hlarge hphysical hcount hgap
  rcases htransition p hp hpwork r h A' hA' hh hr S hS hunit hcost q rho hpq hσ hfreq hrho hrhop
    lo N M hM u v J hJ hv hcop hsteplarge Δ ε δ hδ hδone hε hprojection hfreezing
    hlarge hphysical hcount hgap with hevent | hchild
  · exact Or.inl hevent
  · exact Or.inr (hchild.rebase V F H hH _ cost cost' (Δ / 4) δ lo N M P u v J hcomplex)

end Erdos3

end

section

namespace Erdos3

open Module RationalFilteredNilmanifold
open scoped TensorProduct

theorem exists_controlled_adapted_epoch_child :
    ∃ R : ℕ, 2 ≤ R ∧ ∀ {σ L K : Type*} [Fintype σ] [DecidableEq σ]
      [LieRing L] [LieAlgebra ℚ L] [LieRing K] [LieAlgebra ℚ K]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] K)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)] [T2Space (ℝ ⊗[ℚ] K)] {s d t e : ℕ}
      (D : RationalFilteredNilmanifold L s d) (ω : Fin d → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
      (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
      (T : D.Niltest (fun _ : σ => 1)) (A : σ → ℝ)
      (V : RationalFilteredNilmanifold K t e)
      (child : V.filtration.realification.PolynomialOrbit (fun _ : σ => 1))
      (work cost : ℝ) (P C B : ℕ), 0 ≤ cost → V.GeometryComplexityLE cost →
      FixedAffineEpochTransition D ω hF W T A V child work cost P C B →
      ∃ F : V.AdaptedModelData,
        finrank ℚ K = e ∧ F.model.GeometryComplexityLE ((cost + R) ^ R) ∧
        FixedAffineEpochTransition D ω hF W T A F.model child work ((cost + R) ^ R) P C B := by
  obtain ⟨R, hR, hrebase⟩ := exists_controlled_adapted_rebase
  refine ⟨R, hR, ?_⟩
  intro σ L K _ _ _ _ _ _ _ _ _ _ _ _ _ _ s d t e D ω hF W T A V child work cost P C B
    hcost hV htransition
  obtain ⟨F, H, hH, _, hgeom, hcomplex, _⟩ := hrebase V hcost hV
  refine ⟨F, ?_, hgeom, ?_⟩
  · simpa only [Fintype.card_fin] using finrank_eq_card_basis V.basis
  · exact htransition.rebase_child D ω hF W T A V F H hH child work cost ((cost + R) ^ R)
      P C B (fun U hU => hcomplex U hU)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.RetainedEpochTransition
noncomputable section
namespace OAI

section

namespace Erdos3

open Module NilpotentLieFiltration VectorPolynomial RationalFilteredNilmanifold
open scoped TensorProduct

theorem exists_retained_affine_epoch_transition (s : ℕ) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ {σ L : Type*} [Fintype σ] [DecidableEq σ]
      [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L (s + 1) d) (ω : Fin d → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
      (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
      (T : D.Niltest (fun _ : σ => 1)) (A : σ → ℝ) (p cost : ℝ) (C : ℕ),
      0 ≤ p → RetainedAffineResidueEpoch D ω hF W T A p cost C →
      ∃ P : ℕ, 0 < P ∧ (P : ℝ) ≤ Real.exp ((p + 2) ^ C) ∧
      ∃ E : RationalFilteredNilmanifold (D.filtration.gradedRefiltrationSubalgebra W) (s + 1)
          (finrank ℚ (D.filtration.gradedRefiltrationSubalgebra W)),
        E.filtration = D.filtration.gradedRefiltration W ∧
        ∃ (n : ℕ) (_hn : n ≤ d)
          (Q : RationalFilteredNilmanifold
            ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ E.filtration.layerIdeal (s + 1)) s n),
          Q.filtration = E.filtration.quotientTop ∧
          let H := D.filtration.gradedRefiltrationSubalgebra W
          let N := H ⧸ E.filtration.layerIdeal (s + 1)
          let := moduleTopology ℝ (ℝ ⊗[ℚ] N)
          let := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] N)
          let := realification_moduleTopology_t2 Q.basis
          ∃ V : RationalFilteredNilmanifold N s n,
            V.filtration = Q.filtration ∧ V.lattice ≤ Q.lattice ∧ V.GeometryComplexityLE cost ∧
            ∃ child : V.filtration.realification.PolynomialOrbit (fun _ : σ => 1),
              DegreeLE (fun _ => 1) s child.log ∧
              FixedAffineEpochTransition D ω hF W T A V child p cost P C B := by
  obtain ⟨B, hB, htransition⟩ := exists_fixed_affine_epoch_transition (s + 1) (by omega)
  refine ⟨B, hB, ?_⟩
  intro σ L _ _ _ _ d _ _ _ _ D ω hF W T A p cost C hp hepoch
  obtain ⟨v, q, P, hP, κ, E, b, R, _, _, _, _, _, hPb, hκ, hprod,
    _, hslow, hgrid, _, _, _, hchild⟩ := hepoch
  obtain ⟨E₀, hE₀, n, hn, Q, hQ, hfixed⟩ := hchild
  refine ⟨P, hP, hPb, E₀, hE₀, n, hn, Q, hQ, ?_⟩
  intro H N _ _ _
  obtain ⟨V, hVF, hVL, hV, child, hdegree, hdescent⟩ := hfixed
  exact ⟨V, hVF, hVL, hV, child, hdegree,
    htransition D V ω hF W T A p cost q P C hP hp E b R κ hκ hprod hgrid hslow child hdescent⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PhysicalChildComparison
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct

universe u v

theorem quarter_discrepancy_inverse {gap p q : ℝ}
    (hgap : gap⁻¹ ≤ Real.exp p) (hpq : p + 16 ≤ q) :
    (gap / 4)⁻¹ ≤ Real.exp q := by
  have hfour : (4 : ℝ) ≤ Real.exp 16 := by linarith [Real.add_one_le_exp (16 : ℝ)]
  rw [inv_div, div_eq_mul_inv]
  calc
    4 * gap⁻¹ ≤ 4 * Real.exp p := mul_le_mul_of_nonneg_left hgap (by norm_num)
    _ ≤ Real.exp 16 * Real.exp p := mul_le_mul_of_nonneg_right hfour (Real.exp_nonneg _)
    _ = Real.exp (p + 16) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp q := Real.exp_le_exp.mpr hpq

theorem physical_comparison_of_anchored
    {σ : Type u} [Fintype σ] [DecidableEq σ] {s bound : ℕ}
    (base : PhysicalEpochSource.{u, v} σ s bound) (m a J P : ℕ)
    (hm : 0 < m) (ha : 0 < a) (hJ : 0 < J) (hP : 0 < P)
    (lo : σ → ℤ) (N : σ → ℕ) (u z : σ → ℤ) (cost gap δ : ℝ)
    (hcost : cost ≤ base.incomingBudget) (hgap : 0 < gap) (hgapOne : gap ≤ 1)
    (hgapInv : gap⁻¹ ≤ Real.exp base.incomingBudget)
    (hcontained : ∀ i, base.lower i ≤ lo i ∧ lo i + N i ≤ base.lower i + base.sides i)
    (hcomparison : AnchoredChildResidueComparison base.model
      (base.fixedMap.scalarAffinePullback (m * a : ℕ) (fun i => (u i : ℚ))).orbit
      cost gap δ lo N (m * a) P u z (fun _ => J)) :
    ∃ c : PhysicalEpochComparison base m (a * P) J gap,
      (∀ i, lo i ≤ c.lower i ∧ c.lower i + c.sides i ≤ lo i + N i) ∧
      (∀ i, δ * (N i : ℝ) / 8 ≤ (c.sides i : ℝ) ∧ (c.sides i : ℝ) ≤ δ * (N i : ℝ) / 2) ∧
      (∀ i, c.anchor i ≡ u i [ZMOD (m * a : ℕ)]) ∧
      (∀ i, c.refined i ≡ z i [ZMOD (m * a * J : ℕ)]) := by
  obtain ⟨lo', N', w, z', U, hsub, hpos, hlength, hwInside, hzInside, hw, hz, hzw,
    _, _, hU, hunit, hUcost, hUgap⟩ := hcomparison
  have hQ : Nat.lcm (m * a) (m * a * P) = m * (a * P) := by
    rw [Nat.lcm_eq_right_iff_dvd.mpr (Nat.dvd_mul_right (m * a) P), Nat.mul_assoc]
  have hphysical := base.fixedMap.scalarAffinePullback_refinement_orbit u w
    (Nat.dvd_lcm_left (m * a) (m * a * P)) hw
  have hUphysical := hU.trans hphysical
  rw [hQ] at hUphysical hzw hUgap
  let c : PhysicalEpochComparison base m (a * P) J gap := {
    selected_pos := hm
    auxiliary_pos := Nat.mul_pos ha hP
    pending_pos := hJ
    lower := lo'
    sides := N'
    sides_pos := hpos
    contained := fun i => ⟨(hcontained i).1.trans (hsub i).1, (hsub i).2.trans (hcontained i).2⟩
    anchor := w
    refined := z'
    anchor_inside := hwInside
    refined_inside := hzInside
    compatible := hzw
    test := U
    orbit := hUphysical
    positive := hunit
    complexity := hUcost.mono hcost
    gap_pos := hgap
    gap_le_one := hgapOne
    gap_inverse := hgapInv
    discrepancy := hUgap }
  exact ⟨c, hsub, hlength, hw, hz⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.UniformPhysicalFrameConstruction
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped TensorProduct

universe u v

structure PhysicalEpochFrame {σ : Type u} [Fintype σ] [DecidableEq σ] {s bound : ℕ}
    (base : PhysicalEpochSource.{u, v} σ (s + 1) bound) where
  state : PhysicalEpochRecords base
  modulus : ℕ
  modulus_pos : 0 < modulus
  anchor : σ → ℤ
  anchor_inside : ∀ i, base.lower i ≤ anchor i ∧ anchor i < base.lower i + base.sides i
  record_moduli : ∀ r ∈ state.records, r.modulus ∣ modulus
  work : ℝ
  incoming_le_work : base.incomingBudget + 16 ≤ work
  record_le_work : base.recordBudget + 16 ≤ work
  period : ℕ
  period_pos : 0 < period
  freezePower : ℕ
  eventPower : ℕ
  period_le : (period : ℝ) ≤ Real.exp ((work + 2) ^ freezePower)
  child : PhysicalEpochSource.{u, v} σ s bound
  child_lower : child.lower = base.lower
  child_sides : child.sides = base.sides
  child_dimension_le : child.dimension ≤ base.dimension
  childCost : ℝ
  childCost_nonneg : 0 ≤ childCost
  childCost_le : childCost ≤ child.incomingBudget
  incoming_le_child : base.incomingBudget + 16 ≤ child.incomingBudget
  work_le_child : work ≤ child.incomingBudget
  transition : FixedAffineEpochTransition base.model base.weights base.adapted
    (epochRecordIntersection state.records)
    (base.fixedMap.scalarAffinePullback (modulus : ℚ) (fun i => (anchor i : ℚ)))
    (fun i => (base.sides i : ℝ) / modulus)
    child.model (child.fixedMap.scalarAffinePullback (modulus : ℚ) (fun i => (anchor i : ℚ))).orbit
    work childCost period freezePower eventPower

end Erdos3

end

section

namespace Erdos3

universe u v

theorem exists_physical_frame_precision :
    ∃ Ke : ℕ, 2 ≤ Ke ∧ ∀ C : ℕ, ∃ Kf : ℕ, 2 ≤ Kf ∧
      ∀ {σ : Type u} [Fintype σ] [DecidableEq σ] {s bound m a J : ℕ} {gap : ℝ}
        {base : PhysicalEpochSource.{u, v} σ (s + 1) bound}
        (frame : PhysicalEpochFrame base) (_c : PhysicalEpochComparison base m a J gap),
      frame.freezePower ≤ C → ∃ rho q ε δ : ℝ,
        base.incomingBudget + 16 ≤ q ∧ verticalDecompositionBudget (base.incomingBudget + 16) ≤ q ∧
        q ≤ (base.incomingBudget + 2) ^ Ke ∧ 0 < rho ∧ rho⁻¹ ≤ Real.exp (base.incomingBudget + 16) ∧
        0 < ε ∧ ε < 1 / 2 ∧ 0 < δ ∧ δ ≤ 1 ∧
        ε⁻¹ ≤ Real.exp ((frame.work + 2) ^ Kf) ∧ δ⁻¹ ≤ Real.exp ((frame.work + 2) ^ Kf) ∧
        2 * (2 * rho + Real.exp (verticalDecompositionBudget (base.incomingBudget + 16) - q)) ≤ gap / 2 ∧
        8 * ε + 2 * (Real.exp ((frame.work + 2) ^ frame.freezePower) * δ) ≤ gap / 4 := by
  obtain ⟨Ke, hKe, hprecision⟩ := exists_separated_residue_precision
  refine ⟨Ke, hKe, ?_⟩
  intro C
  obtain ⟨Kf, hKf, hstep⟩ := hprecision C
  refine ⟨Kf, hKf, ?_⟩
  intro σ _ _ s bound m a J gap base frame c hC
  obtain ⟨rho, q, hpq, hfreq, hq, hrho, hrhop, hprojection, hfreezing⟩ :=
    hstep base.incomingBudget base.incoming_nonneg gap c.gap_pos c.gap_le_one c.gap_inverse
  obtain ⟨ε, δ, hε, hεhalf, hδ, hδone, hεbound, hδbound, herror⟩ :=
    hfreezing frame.work frame.incoming_le_work
  refine ⟨rho, q, ε, δ, hpq, hfreq, hq, hrho, hrhop, hε, hεhalf, hδ, hδone,
    hεbound, hδbound, hprojection, ?_⟩
  have hwork : 0 ≤ frame.work := by linarith [frame.incoming_le_work, base.incoming_nonneg]
  have hpow : (frame.work + 2) ^ frame.freezePower ≤ (frame.work + 2) ^ C :=
    pow_le_pow_right₀ (by linarith) hC
  calc
    8 * ε + 2 * (Real.exp ((frame.work + 2) ^ frame.freezePower) * δ) ≤
        8 * ε + 2 * (Real.exp ((frame.work + 2) ^ C) * δ) := by gcongr
    _ = gap / 4 := herror

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct BigOperators

universe u v

theorem PhysicalEpochFrame.visit
    {σ : Type u} [Fintype σ] [DecidableEq σ] {s bound m a J : ℕ} {gap : ℝ}
    {base : PhysicalEpochSource.{u, v} σ (s + 1) bound}
    (frame : PhysicalEpochFrame base) (c : PhysicalEpochComparison base m a J gap)
    (hdiv : frame.modulus ∣ m * a)
    (hcompat : ∀ i, c.anchor i ≡ frame.anchor i [ZMOD (frame.modulus : ℤ)])
    (q rho ε δ : ℝ) (hpq : base.incomingBudget + 16 ≤ q)
    (hfreq : verticalDecompositionBudget (base.incomingBudget + 16) ≤ q)
    (hrho : 0 < rho) (hrhop : rho⁻¹ ≤ Real.exp (base.incomingBudget + 16))
    (hcop : (m * a * (m * a * frame.period)).Coprime J)
    (hsteplarge : ∀ i, ((m * a * J : ℕ) : ℝ) *
      (Real.exp ((q + frame.eventPower) ^ frame.eventPower) + 1) ≤ (c.sides i : ℝ))
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hε : ε < 1 / 2)
    (hprojection : 2 * (2 * rho + Real.exp (verticalDecompositionBudget (base.incomingBudget + 16) - q)) ≤ gap / 2)
    (hfreezing : 8 * ε + 2 * (Real.exp ((frame.work + 2) ^ frame.freezePower) * δ) ≤ gap / 4)
    (hlarge : ∀ i, 8 ≤ δ * (c.sides i : ℝ))
    (hcount : (∑ i, ((Nat.lcm (m * a) (m * a * frame.period) * J : ℕ) : ℝ) / (c.sides i : ℝ)) ≤ δ * ε / 8) :
    ResiduePairDimensionDrop base.model base.weights base.adapted c.test
      (epochRecordIntersection frame.state.records) c.lower c.sides (m * a) c.anchor c.refined
      (fun _ => J) ((q + frame.eventPower) ^ frame.eventPower) ∨
    ∃ next : PhysicalEpochComparison frame.child m (a * frame.period) J (gap / 4),
      (∀ i, c.lower i ≤ next.lower i ∧ next.lower i + next.sides i ≤ c.lower i + c.sides i) ∧
      (∀ i, δ * (c.sides i : ℝ) / 8 ≤ (next.sides i : ℝ) ∧ (next.sides i : ℝ) ≤ δ * (c.sides i : ℝ) / 2) ∧
      (∀ i, next.anchor i ≡ c.anchor i [ZMOD (m * a : ℕ)]) ∧
      (∀ i, next.refined i ≡ c.refined i [ZMOD (m * a * J : ℕ)]) := by
  have hparent := base.fixedMap.scalarAffinePullback_refinement_orbit frame.anchor c.anchor hdiv hcompat
  have hinput : c.test.orbit = base.model.filtration.realification.scalarAffineOrbitHom (m * a / frame.modulus : ℕ)
      (fun i => (commonStrideIndex frame.anchor frame.modulus c.anchor i : ℚ))
      (base.fixedMap.scalarAffinePullback (frame.modulus : ℚ) (fun i => (frame.anchor i : ℚ))).orbit :=
    c.orbit.trans hparent.symm
  have hresult := FixedAffineEpochTransition.on_anchored_box
    base.model base.weights base.adapted (epochRecordIntersection frame.state.records)
    (base.fixedMap.scalarAffinePullback (frame.modulus : ℚ) (fun i => (frame.anchor i : ℚ)))
    frame.child.model (frame.child.fixedMap.scalarAffinePullback (frame.modulus : ℚ) (fun i => (frame.anchor i : ℚ))).orbit
    frame.work frame.childCost frame.period frame.freezePower frame.eventPower
    base.lower frame.anchor base.sides frame.modulus frame.modulus_pos frame.anchor_inside frame.transition
    (base.incomingBudget + 16) (by linarith [base.incoming_nonneg]) frame.incoming_le_work
    c.lower c.anchor c.refined c.sides (m * a) (fun _ => J) (Nat.mul_pos c.selected_pos c.auxiliary_pos)
    hdiv hcompat c.anchor_inside c.contained c.sides_pos c.test hinput c.positive
    (c.complexity.mono (by linarith)) q rho hpq (base.coordinates_le.trans (by linarith))
    hfreq hrho hrhop (fun _ => c.pending_pos) c.compatible (fun _ => hcop) hsteplarge
    gap ε δ hδ hδone hε hprojection hfreezing hlarge hcount c.discrepancy
  rcases hresult with hevent | hchild
  · exact Or.inl hevent
  · have hchildOrbit := frame.child.fixedMap.scalarAffinePullback_refinement_orbit
      frame.anchor c.anchor hdiv hcompat
    have hchild' : AnchoredChildResidueComparison frame.child.model
        (frame.child.fixedMap.scalarAffinePullback (m * a : ℕ) (fun i => (c.anchor i : ℚ))).orbit
        frame.childCost (gap / 4) δ c.lower c.sides (m * a) frame.period c.anchor c.refined (fun _ => J) := by
      rw [← hchildOrbit]
      exact hchild
    exact Or.inr (physical_comparison_of_anchored frame.child m a J frame.period
      c.selected_pos c.auxiliary_pos c.pending_pos frame.period_pos c.lower c.sides c.anchor c.refined
      frame.childCost (gap / 4) δ frame.childCost_le (div_pos c.gap_pos (by norm_num)) (by linarith [c.gap_le_one])
      (quarter_discrepancy_inverse c.gap_inverse frame.incoming_le_child)
      (fun i => by simpa only [frame.child_lower, frame.child_sides] using c.contained i) hchild')

end Erdos3

end

section

namespace Erdos3

open Module RationalFilteredNilmanifold
open scoped TensorProduct

universe u v

theorem exists_physical_epoch_frame (s : ℕ) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ {σ : Type u} [Fintype σ] [DecidableEq σ] {bound : ℕ}
      (base : PhysicalEpochSource.{u, v} σ (s + 1) bound) (state : PhysicalEpochRecords base)
      (M : ℕ), 0 < M → ∀ anchor : σ → ℤ,
      (∀ i, base.lower i ≤ anchor i ∧ anchor i < base.lower i + base.sides i) →
      (∀ r ∈ state.records, r.modulus ∣ M) →
      ∀ inflate : ℝ → ℝ, (∀ p, 0 ≤ p → p ≤ inflate p) →
      (∀ i, Real.exp ((base.recordBudget + 2) ^ K) ≤ (base.sides i : ℝ) / M) →
      ∃ frame : PhysicalEpochFrame base,
        frame.state = state ∧ frame.modulus = M ∧ frame.anchor = anchor ∧
        frame.work ≤ (base.recordBudget + 2) ^ K ∧
        frame.child.incomingBudget ≤ (base.recordBudget + 2) ^ K ∧
        frame.child.recordBudget = inflate frame.child.incomingBudget ∧
        (frame.period : ℝ) ≤ Real.exp ((base.recordBudget + 2) ^ K) ∧
        frame.freezePower ≤ K ∧ frame.eventPower ≤ K := by
  obtain ⟨C, K₀, _, _, hretained⟩ := exists_retained_epoch_from_records s
  obtain ⟨B, _, htransition⟩ := exists_retained_affine_epoch_transition s
  obtain ⟨R, _, hadapted⟩ := exists_controlled_adapted_epoch_child
  let Q : Polynomial ℕ := (Polynomial.X + 2) ^ K₀ +
    ((Polynomial.X + 2) ^ K₀ + Polynomial.C R) ^ R + Polynomial.X + 16 +
    ((Polynomial.X + 2) ^ K₀ + 2) ^ C
  obtain ⟨K₁, hK₁, hbudget⟩ := exists_natPolynomial_fixed_power_budget Q
  let K := max K₁ (max B C)
  refine ⟨K, hK₁.trans (le_max_left _ _), ?_⟩
  intro σ _ _ bound base state M hM anchor hanchor hdiv inflate hinflate hlarge
  let p := base.recordBudget
  have hp : 0 ≤ p := base.incoming_nonneg.trans base.incoming_le_record
  have hK₁K : (p + 2) ^ K₁ ≤ (p + 2) ^ K :=
    pow_le_pow_right₀ (by linarith : 1 ≤ p + 2) (le_max_left _ _)
  have hsum : (p + 2) ^ K₀ + ((p + 2) ^ K₀ + R) ^ R + p + 16 +
      ((p + 2) ^ K₀ + 2) ^ C ≤ (p + 2) ^ K := by
    have h := hbudget p hp
    simp only [Q, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_ofNat, Polynomial.eval₂_C] at h
    exact h.trans hK₁K
  have hpow0 : 0 ≤ (p + 2) ^ K₀ := by positivity
  have hpowR : 0 ≤ ((p + 2) ^ K₀ + R) ^ R := by positivity
  have hperiodPow0 : 0 ≤ ((p + 2) ^ K₀ + 2) ^ C := by positivity
  have hsize : (p + 2) ^ K₀ ≤ (p + 2) ^ K := by linarith
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hspan : ∀ i, (M : ℝ) * ((base.sides i : ℝ) / M) ≤ (base.sides i : ℝ) := by
    intro i
    apply le_of_eq
    field_simp
  obtain ⟨work, cost, hpwork, hwork, hcost0, hcost, hepoch⟩ :=
    hretained base.model base.weights base.adapted base.fixedMap state.records state.history
      p hp (base.geometry.mono base.model base.incoming_le_record)
      (base.coordinates_le.trans base.incoming_le_record)
      (fun i => (base.sides i : ℝ)) state.controlled M hM hdiv
      (fun i => (base.sides i : ℝ) / M)
      (fun i => (Real.exp_le_exp.mpr hsize).trans (hlarge i)) hspan (fun i => (anchor i : ℚ))
  obtain ⟨P, hP, hPb, E, hE, n, hn, V₀, hV₀, hchild⟩ :=
    htransition base.model base.weights base.adapted (epochRecordIntersection state.records)
      (base.fixedMap.scalarAffinePullback (M : ℚ) (fun i => (anchor i : ℚ)))
      (fun i => (base.sides i : ℝ) / M) work cost C (by linarith) hepoch
  let N := (base.model.filtration.gradedRefiltrationSubalgebra (epochRecordIntersection state.records)) ⧸
    E.filtration.layerIdeal (s + 1)
  let := moduleTopology ℝ (ℝ ⊗[ℚ] N)
  let := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] N)
  let := realification_moduleTopology_t2 V₀.basis
  obtain ⟨V, _, _, hV, childOrbit, _, hstep⟩ := hchild
  obtain ⟨F, hdimension, hgeometry, hstep'⟩ := hadapted base.model base.weights base.adapted
    (epochRecordIntersection state.records)
    (base.fixedMap.scalarAffinePullback (M : ℚ) (fun i => (anchor i : ℚ)))
    (fun i => (base.sides i : ℝ) / M) V childOrbit work cost P C B hcost0 hV hstep
  let childCost := (cost + R) ^ R
  let next := base.incomingBudget + work + childCost + 16
  have hwork0 : 0 ≤ work := by linarith
  have hchildCost0 : 0 ≤ childCost := by dsimp only [childCost]; positivity
  have hnext0 : 0 ≤ next := by dsimp only [next]; linarith [base.incoming_nonneg]
  have hchildCost : childCost ≤ ((p + 2) ^ K₀ + R) ^ R := by
    dsimp only [childCost]
    gcongr
  have hnext : next ≤ (p + 2) ^ K := by
    dsimp only [next]
    linarith [base.incoming_le_record]
  let physicalOrbit := F.model.filtration.realification.scalarAffineOrbitHom (1 / (M : ℚ))
    (fun i => -(anchor i : ℚ) / M) childOrbit
  let child : PhysicalEpochSource.{u, v} σ s bound := {
    Carrier := N
    dimension := finrank ℚ N
    dimension_le := (by rw [hdimension]; exact hn.trans base.dimension_le)
    model := F.model
    weights := F.weight
    adapted := F.model_layers
    fixedMap := (RationalFilteredNilmanifold.Niltest.const F.model (fun _ : σ => 1) 0).withOrbit physicalOrbit
    lower := base.lower
    sides := base.sides
    sides_pos := base.sides_pos
    incomingBudget := next
    recordBudget := inflate next
    incoming_nonneg := hnext0
    incoming_le_record := hinflate next hnext0
    geometry := hgeometry.mono F.model (by change childCost ≤ next; dsimp only [next]; linarith [base.incoming_nonneg])
    coordinates_le := base.coordinates_le.trans (by dsimp only [next]; linarith) }
  have hrecover : (child.fixedMap.scalarAffinePullback (M : ℚ) (fun i => (anchor i : ℚ))).orbit = childOrbit := by
    change F.model.filtration.realification.scalarAffineOrbitHom (M : ℚ) (fun i => (anchor i : ℚ))
      (F.model.filtration.realification.scalarAffineOrbitHom (1 / (M : ℚ))
        (fun i => -(anchor i : ℚ) / M) childOrbit) = childOrbit
    exact F.model.filtration.realification.scalarAffineOrbitHom_inverse_recover childOrbit M hM anchor
  let frame : PhysicalEpochFrame base := {
    state := state
    modulus := M
    modulus_pos := hM
    anchor := anchor
    anchor_inside := hanchor
    record_moduli := hdiv
    work := work
    incoming_le_work := by linarith [base.incoming_le_record]
    record_le_work := hpwork
    period := P
    period_pos := hP
    freezePower := C
    eventPower := B
    period_le := hPb
    child := child
    child_lower := rfl
    child_sides := rfl
    child_dimension_le := by change finrank ℚ N ≤ base.dimension; rw [hdimension]; exact hn
    childCost := childCost
    childCost_nonneg := hchildCost0
    childCost_le := by change childCost ≤ next; dsimp only [next]; linarith [base.incoming_nonneg]
    incoming_le_child := by change base.incomingBudget + 16 ≤ next; dsimp only [next]; linarith
    work_le_child := by change work ≤ next; dsimp only [next]; linarith [base.incoming_nonneg]
    transition := by rw [hrecover]; exact hstep' }
  have hperiodWork : (work + 2) ^ C ≤ ((p + 2) ^ K₀ + 2) ^ C := by
    have hwork0 : 0 ≤ work := by linarith
    gcongr
  have hperiodBound : (P : ℝ) ≤ Real.exp ((p + 2) ^ K) :=
    hPb.trans (Real.exp_le_exp.mpr (hperiodWork.trans (by linarith)))
  exact ⟨frame, rfl, rfl, rfl, hwork.trans hsize, hnext, rfl, hperiodBound,
    (le_max_right B C).trans (le_max_right K₁ (max B C)),
    (le_max_left B C).trans (le_max_right K₁ (max B C))⟩

end Erdos3

end

section

namespace Erdos3

universe u v

def PhysicalFrameConstructionBound (s K : ℕ) : Prop :=
  ∀ {σ : Type u} [Fintype σ] [DecidableEq σ] {bound : ℕ}
    (base : PhysicalEpochSource.{u, v} σ (s + 1) bound) (state : PhysicalEpochRecords base)
    (M : ℕ), 0 < M → ∀ anchor : σ → ℤ,
    (∀ i, base.lower i ≤ anchor i ∧ anchor i < base.lower i + base.sides i) →
    (∀ r ∈ state.records, r.modulus ∣ M) →
    ∀ inflate : ℝ → ℝ, (∀ p, 0 ≤ p → p ≤ inflate p) →
    (∀ i, Real.exp ((base.recordBudget + 2) ^ K) ≤ (base.sides i : ℝ) / M) →
    ∃ frame : PhysicalEpochFrame base,
      frame.state = state ∧ frame.modulus = M ∧ frame.anchor = anchor ∧
      frame.work ≤ (base.recordBudget + 2) ^ K ∧
      frame.child.incomingBudget ≤ (base.recordBudget + 2) ^ K ∧
      frame.child.recordBudget = inflate frame.child.incomingBudget ∧
      (frame.period : ℝ) ≤ Real.exp ((base.recordBudget + 2) ^ K) ∧
      frame.freezePower ≤ K ∧ frame.eventPower ≤ K

theorem PhysicalFrameConstructionBound.mono {s K L : ℕ}
    (h : PhysicalFrameConstructionBound.{u, v} s K) (hKL : K ≤ L) :
    PhysicalFrameConstructionBound.{u, v} s L := by
  intro σ _ _ bound base state M hM anchor hanchor hmod inflate hinflate hlarge
  have hp : 0 ≤ base.recordBudget := base.incoming_nonneg.trans base.incoming_le_record
  have hpow : (base.recordBudget + 2) ^ K ≤ (base.recordBudget + 2) ^ L :=
    pow_le_pow_right₀ (by linarith) hKL
  obtain ⟨frame, hs, hm, ha, hw, hi, hr, hperiod, hf, he⟩ :=
    h base state M hM anchor hanchor hmod inflate hinflate
      (fun i => (Real.exp_le_exp.mpr hpow).trans (hlarge i))
  exact ⟨frame, hs, hm, ha, hw.trans hpow, hi.trans hpow, hr,
    hperiod.trans (Real.exp_le_exp.mpr hpow), hf.trans hKL, he.trans hKL⟩

theorem exists_uniform_physical_frame_construction (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ t : ℕ, t ≤ s → PhysicalFrameConstructionBound.{u, v} t C := by
  induction s with
  | zero =>
    obtain ⟨C, hC, hframe⟩ := exists_physical_epoch_frame 0
    refine ⟨C, hC, ?_⟩
    intro t ht
    have : t = 0 := by omega
    subst t
    exact @hframe
  | succ s ih =>
    obtain ⟨C, hC, hframes⟩ := ih
    obtain ⟨K, hK, htop⟩ := exists_physical_epoch_frame (s + 1)
    refine ⟨max C K, hC.trans (le_max_left _ _), ?_⟩
    intro t ht
    by_cases hts : t ≤ s
    · exact PhysicalFrameConstructionBound.mono (@hframes t hts) (le_max_left _ _)
    · have heq : t = s + 1 := by omega
      subst t
      exact PhysicalFrameConstructionBound.mono (@htop) (le_max_right _ _)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.FixedSpatialDensityBudget
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped NNReal

theorem factorial_le_exp_square (n : ℕ) {P : ℝ} (hP : 0 ≤ P) (hn : (n : ℝ) ≤ P) :
    (n.factorial : ℝ) ≤ Real.exp (P ^ 2) := by
  have hfac : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast n.factorial_le_pow
  have hbase : (n : ℝ) ≤ Real.exp P := hn.trans (le_trans (by linarith) (Real.add_one_le_exp P))
  calc
    _ ≤ (n : ℝ) ^ n := hfac
    _ ≤ (Real.exp P) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg _) hbase _
    _ = Real.exp (P * n) := by simpa only [mul_comm] using (Real.exp_nat_mul P n).symm
    _ ≤ Real.exp (P ^ 2) := Real.exp_le_exp.mpr (by nlinarith)

theorem fixedSpatialDensityLipschitz_exp_budget (n : ℕ) {P B H κ0 κ1 : ℝ}
    (hP : 0 ≤ P) (hn : (n : ℝ) ≤ P) (hH : 0 ≤ H) (hH1 : H ≤ 1)
    (hκ0 : 0 < κ0) (hκ1 : 0 < κ1)
    (hi0 : κ0⁻¹ ≤ Real.exp B) (hi1 : κ1⁻¹ ≤ Real.exp B) :
    2 * (n : ℝ) * κ1⁻¹ * (n * (n.factorial * H ^ (n - 1) / κ0)) ≤
      Real.exp (2 * B + P ^ 2 + 2 * P + 2) := by
  have hfac := factorial_le_exp_square n hP hn
  have hp : H ^ (n - 1) ≤ 1 := pow_le_one₀ hH hH1
  have hnexp : (n : ℝ) ≤ Real.exp P := hn.trans
    (le_trans (by linarith) (Real.add_one_le_exp P))
  have h2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
  have hinner : (n.factorial : ℝ) * H ^ (n - 1) / κ0 ≤ Real.exp (P ^ 2) * Real.exp B := by
    rw [div_eq_mul_inv]
    apply mul_le_mul _ hi0 (inv_nonneg.mpr hκ0.le) (Real.exp_nonneg _)
    exact (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)).trans (by simpa using hfac)
  calc
    _ ≤ (Real.exp 2 * Real.exp P) * Real.exp B *
        (Real.exp P * (Real.exp (P ^ 2) * Real.exp B)) := by
      apply mul_le_mul
      · exact mul_le_mul (mul_le_mul h2 hnexp (Nat.cast_nonneg _) (Real.exp_nonneg _)) hi1
          (inv_nonneg.mpr hκ1.le) (by positivity)
      · exact mul_le_mul hnexp hinner (by positivity) (Real.exp_nonneg _)
      · positivity
      · positivity
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
      ← Real.exp_add, ← Real.exp_add]; congr 1; ring

end Erdos3

end

end OAI
end

