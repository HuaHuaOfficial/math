import Conjectures.Erdos.ProgressionsPort.G0096
import Conjectures.Erdos.ProgressionsPort.G0098

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Probability.AllocatedPrescribedRefinedDensity
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module
open scoped BigOperators Classical Matrix

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U b S
local notation "root" => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u v)
local notation "dirs" => allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u v)
local notation "axis" => coefficientJetAxisEquiv O I n

local notation "rootAt" => (fun w => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u w))
local notation "dirsAt" => (fun w => allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u w))
local notation "scale" => (∏ a, allocatedLongJetOutputScale B U b S (O := O) a)

variable (Q : Fin m → Type*) [∀ j, Fintype (Q j)] (d : ℕ) [NeZero d]

noncomputable def allocatedCoveredFixedFactor
    (z : ∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ))
    (r : ∀ j, O j → Q j → ZMod d) : ℝ :=
  allocatedGridJetDensity B U b hR hσ S x u v rows (fun a => axis z a.val) *
    coefficientDeckJetDensity root dirs rows d r / coveredJetArrayScale (O := O) U

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

omit [Fintype α] [∀ j, DecidableEq (O j)] in
theorem allocatedCoveredFixedFactor_nonneg
    (z : ∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ))
    (r : ∀ j, O j → Q j → ZMod d) :
    0 ≤ allocatedCoveredFixedFactor B U b hR hσ S x u v rows Q d z r :=
  div_nonneg (mul_nonneg (allocatedGridJetDensity_mem_Icc B U b hR hσ S x u v rows _).1
    (coefficientDeckJetDensity_nonneg root dirs rows d r)) (coveredJetArrayScale_pos U).le

omit [Fintype α]
  [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))] in
theorem allocatedPhysicalDeckDensity_eq
    (v₀ : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides)
    (M : ℕ) (hperiod : ∀ j, integerScalarLattice (O j) (M : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (hv : principalResidueLabel M v = principalResidueLabel M v₀)
    (r : ∀ j, O j → Q j → ZMod d) :
    coefficientDeckJetDensity root dirs rows d r =
      coefficientDeckJetDensity (rootAt v₀) (dirsAt v₀) rows d r := by
  unfold coefficientDeckJetDensity
  have heq := allocatedPhysicalDeckJet_law_eq_of_residue B U b S x u v v₀ rows Q M hperiod hv d
  have hval := congrArg (fun p : PMF (∀ j, O j → Q j → ZMod d) =>
    (Fintype.card (∀ j, O j → Q j → ZMod d) : ℝ) * (p r).toReal) heq
  convert hval using 6

omit [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))] in
theorem allocatedPhysicalCoveredDensity_factorization
    (v₀ : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides)
    (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
    (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0)
    (pivot : ∀ j, O j ↪ BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1))
    (hpivot : ∀ j, ((boundedCoefficientJetMatrix root dirs (j.val + 1) (rows j)).submatrix id (pivot j)).det ≠ 0)
    (hσ1 : ∀ j, σ j ≤ 1)
    (M : ℕ) (hperiod : ∀ j, integerScalarLattice (O j) (M : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (hv : principalResidueLabel M v = principalResidueLabel M v₀)
    (z : ∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ))
    (r : ∀ j, O j → Q j → ZMod d) :
    canonicalCoveredArrayDensity U root dirs rows pivot hpivot
      (allocatedLayerCenters B U b S) (allocatedLayerWidths B U b S)
      (allocatedLayerIntegerPMFs B U b hR hσ S) d (z, r) =
    allocatedCoveredFixedFactor B U b hR hσ S x u v₀ rows Q d z r *
      allocatedLongJetDensity B U b hR hσ S x u v rows s hA hσ1 (fun a => axis z a.val) := by
  rw [canonicalCoveredArrayDensity,
    allocatedPhysicalMixedDensity_factorization B U b hR hσ S x u v rows v₀ s hA pivot hpivot hσ1 z,
    allocatedPhysicalDeckDensity_eq B U b S x u v rows Q d v₀ M hperiod hv r]
  unfold allocatedCoveredFixedFactor
  ring

variable [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)]

omit [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))] in
theorem allocatedPhysicalCoveredDensity_mean
    (weights : FiniteProbabilityWeights (PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides))
    (v₀ : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides)
    (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
    (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0)
    (pivot : ∀ j, O j ↪ BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1))
    (hpivot : ∀ w j, ((boundedCoefficientJetMatrix (rootAt w) (dirsAt w)
      (j.val + 1) (rows j)).submatrix id (pivot j)).det ≠ 0)
    (hσ1 : ∀ j, σ j ≤ 1)
    (M : ℕ) (hperiod : ∀ j, integerScalarLattice (O j) (M : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (hresidue : ∀ w, weights.weight w ≠ 0 → principalResidueLabel M w = principalResidueLabel M v₀)
    (z : ∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ))
    (r : ∀ j, O j → Q j → ZMod d) :
    weights.mean (fun w => canonicalCoveredArrayDensity U (rootAt w) (dirsAt w) rows pivot (hpivot w)
      (allocatedLayerCenters B U b S) (allocatedLayerWidths B U b S)
      (allocatedLayerIntegerPMFs B U b hR hσ S) d (z, r)) =
    allocatedCoveredFixedFactor B U b hR hσ S x u v₀ rows Q d z r *
      weights.mean (fun w => allocatedLongJetDensity B U b hR hσ S x u w rows s hA hσ1
        (fun a => axis z a.val)) := by
  rw [← weights.mean_const_mul]
  exact weights.mean_congr_on_support (fun w hw =>
    allocatedPhysicalCoveredDensity_factorization B U b hR hσ S x u w rows Q d
      v₀ s hA pivot (hpivot w) hσ1 M hperiod (hresidue w hw) z r)

theorem allocatedPhysicalCoveredDensity_residue_comparison
    (M : ℕ) (hM : 0 < M)
    (label : PrincipalTupleIndex (fun a : {a // ¬grid a} => B a.val)
      (fun a => layerSamplerDegree I n a.val) → Option α → ZMod M)
    (hsize : ∀ t, (Fintype.card α + 1) * M ≤ principalAxisLength (fun a => ¬grid a) sides t)
    (v₀ : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides)
    (hv₀ : principalResidueLabel M v₀ = label)
    (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
    (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0)
    (pivot : ∀ j, O j ↪ BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1))
    (hpivot : ∀ w j, ((boundedCoefficientJetMatrix (rootAt w) (dirsAt w)
      (j.val + 1) (rows j)).submatrix id (pivot j)).det ≠ 0)
    (hσ1 : ∀ j, σ j ≤ 1)
    (hperiod : ∀ j, integerScalarLattice (O j) (M : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod M))
    {ε : ℝ} (hpoint : ∀ z, |(allocatedLongResidueWeights B U b S M hM label hsize).mean
      (fun w => scale * allocatedLongJetDensity B U b hR hσ S x u w rows s hA hσ1 z) -
        allocatedLongJetProxy B U b S x u rows s hA M residue z| ≤ ε)
    (z : ∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ))
    (r : ∀ j, O j → Q j → ZMod d) :
    |(allocatedLongResidueWeights B U b S M hM label hsize).mean
      (fun w => canonicalCoveredArrayDensity U (rootAt w) (dirsAt w) rows pivot (hpivot w)
        (allocatedLayerCenters B U b S) (allocatedLayerWidths B U b S)
        (allocatedLayerIntegerPMFs B U b hR hσ S) d (z, r)) -
      allocatedCoveredFixedFactor B U b hR hσ S x u v₀ rows Q d z r *
        (allocatedLongJetProxy B U b S x u rows s hA M residue (fun a => axis z a.val) / scale)| ≤
      allocatedCoveredFixedFactor B U b hR hσ S x u v₀ rows Q d z r * (ε / scale) := by
  let weights := allocatedLongResidueWeights B U b S M hM label hsize
  have hresidue (w) (hw : weights.weight w ≠ 0) :
      principalResidueLabel M w = principalResidueLabel M v₀ :=
    (allocatedLongResidueWeights_support_label B U b S M hM label hsize w hw).trans hv₀.symm
  rw [allocatedPhysicalCoveredDensity_mean B U b hR hσ S x u rows Q d
    weights v₀ s hA pivot hpivot hσ1 M hperiod hresidue z r,
    ← mul_sub, abs_mul, abs_of_nonneg (allocatedCoveredFixedFactor_nonneg B U b hR hσ S x u v₀ rows Q d z r)]
  apply mul_le_mul_of_nonneg_left _ (allocatedCoveredFixedFactor_nonneg B U b hR hσ S x u v₀ rows Q d z r)
  have hscale : 0 < scale := Finset.prod_pos (fun a _ => allocatedLongJetOutputScale_pos B U b S a)
  have he := hpoint (fun a => axis z a.val)
  rw [weights.mean_const_mul] at he
  calc
    _ = |(scale * weights.mean (fun w => allocatedLongJetDensity B U b hR hσ S x u w rows s hA hσ1
        (fun a => axis z a.val)) - allocatedLongJetProxy B U b S x u rows s hA M residue
          (fun a => axis z a.val)) / scale| := by congr 1; field_simp [hscale.ne']
    _ ≤ ε / scale := by
      rw [abs_div, abs_of_pos hscale]
      exact div_le_div_of_nonneg_right he hscale.le

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {α : Type*} [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] (rows : ∀ j, O j → Finset α)
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit O I n grid
local notation "scale" => (∏ a, allocatedLongJetOutputScale B U b S (O := O) a)
local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (O := O) (E := Q) U o b d
  (fun j _ => standardLatticeClosedQuarterBox (J j))
local notation "haar" => Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))

theorem allocatedRestrictedCoefficientError_mass_of_box {T η : ℝ}
    (hT : 0 ≤ T) (hη : 0 ≤ η)
    (hbox : ∀ z ∈ region, (split z.1).2 ∈ allocatedLongJetBox B U b S O T) :
    (∫⁻ y, ENNReal.ofReal (restrictedChartDensity chart region 1
      (fun z : MixedCoveredJetSource I O Q n d =>
        allocatedCoveredFixedFactor B U b hR hσ S x u v rows Q d z.1 z.2 * (η / scale)) y) ∂haar) ≤
      ENNReal.ofReal (η * (2 * T + 1) ^ Fintype.card (Σ a : LayerSamplerAxis I n, O a.1)) := by
  let μf := allocatedFrozenJetReference B U b S O
  let μl := allocatedLongJetReference B U b S O
  let μd := (PMF.uniformOnFinite (∀ j, O j → Q j → ZMod d)).toMeasure
  let μraw := (Measure.pi (fun j => mixedArrayReference (I j) (Fin (n j)) (O j))).prod μd
  let box := allocatedLongJetBox B U b S O T
  let fg := allocatedGridJetDensity B U b hR hσ S x u v rows
  let fd : (∀ j, O j → Q j → ZMod d) → ℝ := coefficientDeckJetDensity
    (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u v))
    (allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u v)) rows d
  let e := MeasurableEquiv.prodCongr split (MeasurableEquiv.refl (∀ j, O j → Q j → ZMod d))
  let f := fun z : MixedCoveredJetSource I O Q n d => fg ((split z.1).1) * fd z.2 * (η / scale)
  let k := box.indicator (fun _ => η / scale)
  let F := fun z : (AllocatedFrozenJetRows B U b S O × AllocatedLongJetRows B U b S O) ×
      (∀ j, O j → Q j → ZMod d) => fg z.1.1 * k z.1.2 * fd z.2
  have hscale : 0 < scale := Finset.prod_pos (fun a _ => allocatedLongJetOutputScale_pos B U b S a)
  have hfg : Integrable fg μf ∧ (∫ z, fg z ∂μf) = 1 :=
    allocatedGridJetDensity_probability_data B U b S O hR hσ x u v rows
  have hfg0 (z) : 0 ≤ fg z := (allocatedGridJetDensity_mem_Icc B U b hR hσ S x u v rows z).1
  let : IsProbabilityMeasure (realDensityMeasure μd fd) := coefficientDeckJetDensity_probability _ _ rows d
  have hfd := boundedDensity_mass μd fd (measurable_of_finite _) (coefficientDeckJetDensity_nonneg _ _ rows d)
    (coefficientDeckJetDensity_le_card _ _ rows d)
  have hki : Integrable k μl := (integrableOn_const (allocatedLongJetBox_measure_lt_top B U b S O T).ne).integrable_indicator
    (allocatedLongJetBox_measurable B U b S O T)
  have hFi : Integrable F ((μf.prod μl).prod μd) := (hfg.1.mul_prod hki).mul_prod hfd.1
  have hk0 (z) : 0 ≤ k z := Set.indicator_nonneg (fun _ _ => div_nonneg hη hscale.le) z
  have hF0 (z) : 0 ≤ F z := mul_nonneg (mul_nonneg (hfg0 _) (hk0 _))
    (coefficientDeckJetDensity_nonneg _ _ rows d _)
  have hFm : (∫ z, F z ∂(μf.prod μl).prod μd) = (η / scale) * μl.real box := by
    dsimp only [F]
    rw [integral_prod_mul (μ := μf.prod μl) (ν := μd)
      (fun z : AllocatedFrozenJetRows B U b S O × AllocatedLongJetRows B U b S O => fg z.1 * k z.2) fd,
      integral_prod_mul (μ := μf) (ν := μl) fg k, hfg.2, hfd.2, one_mul, mul_one]
    dsimp only [k]
    rw [integral_indicator (allocatedLongJetBox_measurable B U b S O T), setIntegral_const, smul_eq_mul]
    ring
  have hbound : (η / scale) * μl.real box ≤
      η * (2 * T + 1) ^ Fintype.card (Σ a : LayerSamplerAxis I n, O a.1) := by
    calc
      _ ≤ (η / scale) * ((2 * T + 1) ^ Fintype.card (Σ a : LayerSamplerAxis I n, O a.1) * scale) :=
        mul_le_mul_of_nonneg_left (allocatedLongJetBox_measure_bound B U b S O hT) (div_nonneg hη hscale.le)
      _ = _ := by field_simp [hscale.ne']
  have he : MeasurePreserving e μraw ((μf.prod μl).prod μd) :=
    (coefficientJetAxisSplit_measurePreserving O I n grid).prod (MeasurePreserving.id μd)
  have hregion : MeasurableSet region :=
    (coveredJetSourceRegion_measurable U b d _ (fun j _ => (standardLatticeClosedQuarterBox_isCompact (J j)).measurableSet)).preimage
      (mixedCoveredJetCoordinates_measurable (O := O) (B := Q) (n := n) U o d)
  have hident : (fun z : MixedCoveredJetSource I O Q n d =>
      allocatedCoveredFixedFactor B U b hR hσ S x u v rows Q d z.1 z.2 * (η / scale)) =
      (fun z => f z / coveredJetArrayScale (O := O) U) := by
    funext z
    change (fg ((split z.1).1) * fd z.2 / coveredJetArrayScale (O := O) U) * (η / scale) =
      (fg ((split z.1).1) * fd z.2 * (η / scale)) / coveredJetArrayScale (O := O) U
    ring
  rw [hident, mixedCoveredJet_normalized_lintegral U o b hb bW d ν _
    (fun j _ => (standardLatticeClosedQuarterBox_isCompact (J j)).measurableSet)
    (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))]
  calc
    _ = ∫⁻ z in region, ENNReal.ofReal (F (e z)) ∂μraw := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hregion] with z hz
      congr 1
      change fg ((split z.1).1) * fd z.2 * (η / scale) = fg ((split z.1).1) * k ((split z.1).2) * fd z.2
      dsimp only [k]
      rw [Set.indicator_of_mem (hbox z hz)]
      ring
    _ ≤ ∫⁻ z, ENNReal.ofReal (F (e z)) ∂μraw := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ∫⁻ z, ENNReal.ofReal (F z) ∂(μf.prod μl).prod μd :=
      he.lintegral_comp_emb e.measurableEmbedding (fun z => ENNReal.ofReal (F z))
    _ = ENNReal.ofReal ((η / scale) * μl.real box) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hFi (Filter.Eventually.of_forall hF0), hFm]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hbound

theorem allocatedRestrictedCoefficientError_mass (C : Fin m → ℝ)
    (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    {η : ℝ} (hη : 0 ≤ η) :
    (∫⁻ y, ENNReal.ofReal (restrictedChartDensity chart region 1
      (fun z : MixedCoveredJetSource I O Q n d =>
        allocatedCoveredFixedFactor B U b hR hσ S x u v rows Q d z.1 z.2 * (η / scale)) y) ∂haar) ≤
      ENNReal.ofReal (η * (2 * (∑ j, C j * ((Fintype.card (J j) : ℝ) + 1)) + 1) ^
        Fintype.card (Σ a : LayerSamplerAxis I n, O a.1)) := by
  let T := ∑ j, C j * ((Fintype.card (J j) : ℝ) + 1)
  have hT : 0 ≤ T := Finset.sum_nonneg (fun j _ => mul_nonneg (hC j) (by positivity))
  have hCT (j) : C j * ((Fintype.card (J j) : ℝ) + 1) ≤ T :=
    Finset.single_le_sum (f := fun i : Fin m => C i * ((Fintype.card (J i) : ℝ) + 1))
      (fun i _ => mul_nonneg (hC i) (by positivity)) (Finset.mem_univ j)
  exact allocatedRestrictedCoefficientError_mass_of_box B U b S hR hσ x u v rows o hb bW d ν hT hη
    (fun z hz => allocatedChart_long_rows_box B U b S O Q d o hC hT hchart hCT z hz)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule
open scoped BigOperators Classical Matrix

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U b S
local notation "rootAt" => (fun w => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u w))
local notation "dirsAt" => (fun w => allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u w))
local notation "axis" => coefficientJetAxisEquiv O I n
local notation "scale" => (∏ a, allocatedLongJetOutputScale B U b S (O := O) a)

noncomputable def allocatedPhysicalKernelPivot
    (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1)) :
    ∀ j, O j ↪ BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) :=
  fun j => (s j).trans (kernelExponentEmbedding G (PrincipalTupleIndex B (layerSamplerDegree I n)) (j.val + 1))

omit [Fintype α] in
theorem allocatedPhysicalKernelPivot_det
    (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
    (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0)
    (v : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides) (j : Fin m) :
    ((boundedCoefficientJetMatrix (rootAt v) (dirsAt v) (j.val + 1) (rows j)).submatrix
      id (allocatedPhysicalKernelPivot B s j)).det ≠ 0 := by
  rw [allocatedPhysicalKernelPivot, allocatedPhysicalJetMatrix_pivot B U b S x u v rows j]
  exact hA j

variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0)
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hσ1 : ∀ j, σ j ≤ 1) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
variable (hsmall : ∀ j, R j ≤ allocatedPhysicalChartRadius (G := G) B α C 1 j)
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
variable [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
variable (g : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S) → EuclideanJetLayers U O → ℝ)
variable (hg : ∀ w, Continuous (g w)) (hg0 : ∀ w z, 0 ≤ g w z)
variable (hlaw : ∀ w, (realDensityMeasure μ (fun z => allocatedCoefficientDensity B U b hb o hR hσ S
    (quotientIntegerCover (coefficientIntegerLattice (K := LayerSamplerVariables G I n B) U) d z))).map
    (euclideanCoefficientJetMap U
      (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin (allocatedGridAxis (I := I) U b S.value) u w))
      (allocatedPhysicalCubeDirections B U b S x (principalAxisJoin (allocatedGridAxis (I := I) U b S.value) u w)) rows) =
    realDensityMeasure (Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))) (g w))

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (O := O) (E := E) U o b d
  (fun j _ => standardLatticeClosedQuarterBox (J j))
local notation "fullPivot" => allocatedPhysicalKernelPivot B s
local notation "fullPivot_det" => allocatedPhysicalKernelPivot_det B U b S x u rows s hA
local notation "rawDensity" => (fun w z => canonicalCoveredArrayDensity U (rootAt w) (dirsAt w) rows fullPivot
  (fullPivot_det w) (allocatedLayerCenters B U b S) (allocatedLayerWidths B U b S)
  (allocatedLayerIntegerPMFs B U b hR hσ S) d z)

include hσ1 hC hchart hsmall hg hg0 hlaw in
theorem allocatedPhysicalDensityFamily_restricted
    (w : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides) :
    g w = restrictedChartDensity chart region 1 (rawDensity w) := by
  have h := allocatedPhysicalCoveredDensity_global B U b hb o hR hσ S (fun _ => 0) x
    (principalAxisJoin grid u w) rows fullPivot (fullPivot_det w) hσ1 C hC hchart
    (H := 1) le_rfl (allocatedPhysicalRootAllowance_zero B U b S).le hsmall bW d μ ν
    (g w) (hg w) (hg0 w) (hlaw w)
  apply restrictedChartDensity_eq_of_values chart region
    (mixedCoveredJetChart_injOn U o b hb bW d _ (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j)))
  · intro z hz
    exact h.1 z (mixedCoveredJetRegion_mono U o b d
      (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j)) hz)
  · intro y hy
    rw [mixedCoveredJetChart_image U o b hb bW d] at hy
    exact h.2 y hy

variable [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)]

include hσ1 hC hchart hsmall hg hg0 hlaw in
theorem allocatedPhysicalDensityFamily_residue_comparison
    (M : ℕ) (hM : 0 < M)
    (label : PrincipalTupleIndex (fun a : {a // ¬grid a} => B a.val)
      (fun a => layerSamplerDegree I n a.val) → Option α → ZMod M)
    (hsize : ∀ t, (Fintype.card α + 1) * M ≤ principalAxisLength (fun a => ¬grid a) sides t)
    (v₀ : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides)
    (hv₀ : principalResidueLabel M v₀ = label)
    (hperiod : ∀ j, integerScalarLattice (O j) (M : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod M))
    {ε : ℝ} (hpoint : ∀ z, |(allocatedLongResidueWeights B U b S M hM label hsize).mean
      (fun w => scale * allocatedLongJetDensity B U b hR hσ S x u w rows s hA hσ1 z) -
        allocatedLongJetProxy B U b S x u rows s hA M residue z| ≤ ε)
    (y : EuclideanJetLayers U O) :
    |(allocatedLongResidueWeights B U b S M hM label hsize).mean (fun w => g w y) -
      restrictedChartDensity chart region 1 (fun z : MixedCoveredJetSource I O E n d =>
        allocatedCoveredFixedFactor B U b hR hσ S x u v₀ rows E d z.1 z.2 *
          (allocatedLongJetProxy B U b S x u rows s hA M residue (fun a => axis z.1 a.val) / scale)) y| ≤
      restrictedChartDensity chart region 1 (fun z : MixedCoveredJetSource I O E n d =>
        allocatedCoveredFixedFactor B U b hR hσ S x u v₀ rows E d z.1 z.2 * (ε / scale)) y := by
  have hfamily := allocatedPhysicalDensityFamily_restricted B U b hR hσ S x u rows s hA
    hb o hσ1 C hC hchart hsmall bW d μ ν g hg hg0 hlaw
  have hinj := mixedCoveredJetChart_injOn (O := O) U o b hb bW d _
    (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))
  let weights := allocatedLongResidueWeights B U b S M hM label hsize
  apply restrictedChartDensity_mean_comparison chart region hinj weights g
  · intro z hz
    have hv (w) : g w (chart z) = rawDensity w z := by
      rw [hfamily w, restrictedChartDensity_apply chart region 1 _ hinj hz, one_mul]
    have he := weights.mean_congr_on_support (fun w _ => hv w)
    rw [he]
    exact allocatedPhysicalCoveredDensity_residue_comparison B U b hR hσ S x u rows E d
      M hM label hsize v₀ hv₀ s hA fullPivot fullPivot_det hσ1 hperiod residue hpoint z.1 z.2
  · intro w t ht
    rw [hfamily w]
    exact restrictedChartDensity_zero chart region 1 _ ht

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule
open scoped BigOperators Classical Matrix

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U b S
local notation "rootAt" => (fun w => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u w))
local notation "dirsAt" => (fun w => allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u w))
local notation "axis" => coefficientJetAxisEquiv O I n
local notation "scale" => (∏ a, allocatedLongJetOutputScale B U b S (O := O) a)

variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0)
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hσ1 : ∀ j, σ j ≤ 1) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
variable (hsmall : ∀ j, R j ≤ allocatedPhysicalChartRadius (G := G) B α C 1 j)
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
variable [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
variable (g : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S) → EuclideanJetLayers U O → ℝ)
variable (hg : ∀ w, Continuous (g w)) (hg0 : ∀ w z, 0 ≤ g w z)
variable (hlaw : ∀ w, (realDensityMeasure μ (fun z => allocatedCoefficientDensity B U b hb o hR hσ S
    (quotientIntegerCover (coefficientIntegerLattice (K := LayerSamplerVariables G I n B) U) d z))).map
    (euclideanCoefficientJetMap U
      (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin (allocatedGridAxis (I := I) U b S.value) u w))
      (allocatedPhysicalCubeDirections B U b S x (principalAxisJoin (allocatedGridAxis (I := I) U b S.value) u w)) rows) =
    realDensityMeasure (Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))) (g w))

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (O := O) (E := E) U o b d
  (fun j _ => standardLatticeClosedQuarterBox (J j))
variable [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)]

include hσ1 hC hchart hsmall hg hg0 hlaw in
theorem allocatedPhysicalDensityFamily_refined_comparison
    (M : ℕ) (hM : 0 < M)
    (label : PrincipalTupleIndex (fun a : {a // ¬grid a} => B a.val)
      (fun a => layerSamplerDegree I n a.val) → Option α → ZMod M)
    (hsize : ∀ t, (Fintype.card α + 1) * M ≤ principalAxisLength (fun a => ¬grid a) sides t)
    (v₀ : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides)
    (hv₀ : principalResidueLabel M v₀ = label)
    (period : ℕ) (hdiv : period ∣ M)
    (hperiod : ∀ j, integerScalarLattice (O j) (period : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod period))
    (hresidue : ∀ w, (allocatedLongResidueWeights B U b S M hM label hsize).weight w ≠ 0 → ∀ j,
      integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u rows j w) period = residue j)
    {ε : ℝ} (hpoint : ∀ z, |(allocatedLongResidueWeights B U b S M hM label hsize).mean
      (fun w => scale * allocatedLongJetDensity B U b hR hσ S x u w rows s hA hσ1 z) -
        allocatedLongJetProxy B U b S x u rows s hA period residue z| ≤ ε)
    (y : EuclideanJetLayers U O) :
    |(allocatedLongResidueWeights B U b S M hM label hsize).mean (fun w => g w y) -
      restrictedChartDensity chart region 1 (fun z : MixedCoveredJetSource I O E n d =>
        allocatedCoveredFixedFactor B U b hR hσ S x u v₀ rows E d z.1 z.2 *
          (allocatedLongJetProxy B U b S x u rows s hA period residue (fun a => axis z.1 a.val) / scale)) y| ≤
      restrictedChartDensity chart region 1 (fun z : MixedCoveredJetSource I O E n d =>
        allocatedCoveredFixedFactor B U b hR hσ S x u v₀ rows E d z.1 z.2 * (ε / scale)) y := by
  let refinedResidue := fun j => integerResidueMatrix
    (allocatedNonkernelJetMatrix B U b S x u rows j v₀) M
  have hp : ∀ j, integerScalarLattice (O j) (M : ℤ) ≤
      (scalarKernelIntegerJet x (j.val+1) (rows j)).mulVecLin.range :=
    fun j => (integerScalarLattice_nat_refinement (O j) hdiv).trans (hperiod j)
  have href := allocatedLongResidueWeights_reference_matrix B U b S x rows u
    M hM label hsize v₀ hv₀ period hdiv residue hresidue
  have heq := allocatedLongJetProxy_eq_of_periods B U b S x rows u v₀ s hA
    period M residue refinedResidue hperiod hp href (fun _ => rfl)
  have hpoint' : ∀ z, |(allocatedLongResidueWeights B U b S M hM label hsize).mean
      (fun w => scale * allocatedLongJetDensity B U b hR hσ S x u w rows s hA hσ1 z) -
        allocatedLongJetProxy B U b S x u rows s hA M refinedResidue z| ≤ ε := by
    rw [← heq]
    exact hpoint
  have h := allocatedPhysicalDensityFamily_residue_comparison B U b hR hσ S x u rows s hA
    hb o hσ1 C hC hchart hsmall bW d μ ν g hg hg0 hlaw
    M hM label hsize v₀ hv₀ hp refinedResidue hpoint' y
  simpa only [← heq] using h

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

variable {A : Type*} [Fintype A] (p : FiniteProbabilityWeights A)

theorem norm_spatial_density_product_error (w : A → ℂ) (q : ℂ)
    (f : A → ℝ) (g δ C e : ℝ) (hδ : 0 ≤ δ)
    (hw : ∀ a, p.weight a ≠ 0 → ‖w a - q‖ ≤ δ)
    (hf : ∀ a, p.weight a ≠ 0 → |f a| ≤ C)
    (he : |p.mean f - g| ≤ e) :
    ‖p.complexMean (fun a => w a * (f a : ℂ)) - q * (g : ℂ)‖ ≤ δ * C + ‖q‖ * e := by
  have hfirst := p.norm_complexMean_sub_le (fun a => w a * (f a : ℂ))
    (fun a => q * (f a : ℂ)) (fun _ => δ * C) (fun a ha => by
      rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hw a ha) (hf a ha) (abs_nonneg _) hδ)
  rw [p.mean_const, p.complexMean_mul_left, p.complexMean_ofReal] at hfirst
  have hsecond : ‖q * (p.mean f : ℂ) - q * (g : ℂ)‖ ≤ ‖q‖ * e := by
    rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left he (norm_nonneg _)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (q * (p.mean f : ℂ)) _).trans
    (add_le_add hfirst hsecond)

theorem norm_spatial_density_sum_error {V : Type*} [Fintype V]
    (w : A → V → ℂ) (q : V → ℂ) (f : A → V → ℝ) (g : V → ℝ)
    (test : V → ℂ) (δ C e : V → ℝ) (hδ : ∀ v, 0 ≤ δ v)
    (htest : ∀ v, ‖test v‖ ≤ 1)
    (hw : ∀ a, p.weight a ≠ 0 → ∀ v, ‖w a v - q v‖ ≤ δ v)
    (hf : ∀ a, p.weight a ≠ 0 → ∀ v, |f a v| ≤ C v)
    (he : ∀ v, |p.mean (fun a => f a v) - g v| ≤ e v) :
    ‖p.complexMean (fun a => ∑ v, test v * (w a v * (f a v : ℂ))) -
      ∑ v, test v * (q v * (g v : ℂ))‖ ≤ ∑ v, (δ v * C v + ‖q v‖ * e v) := by
  rw [p.complexMean_sum]
  simp_rw [p.complexMean_mul_left]
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro v _
  rw [norm_mul]
  have hstep := p.norm_spatial_density_product_error
    (fun a => w a v) (q v) (fun a => f a v) (g v) (δ v) (C v) (e v) (hδ v)
    (fun a ha => hw a ha v) (fun a ha => hf a ha v) (he v)
  exact (mul_le_mul_of_nonneg_right (htest v) (norm_nonneg _)).trans
    (by simpa only [one_mul] using hstep)

theorem norm_spatial_density_sum_error_normalized {V : Type*} [Fintype V]
    (w : A → V → ℂ) (q : V → ℂ) (f : A → V → ℝ) (g : V → ℝ)
    (test : V → ℂ) (δ C e : V → ℝ) (hδ : ∀ v, 0 ≤ δ v)
    (htest : ∀ v, ‖test v‖ ≤ 1)
    (hw : ∀ a, p.weight a ≠ 0 → ∀ v, ‖w a v - q v‖ ≤ δ v)
    (hf : ∀ a, p.weight a ≠ 0 → ∀ v, |f a v| ≤ C v)
    (he : ∀ v, |p.mean (fun a => f a v) - g v| ≤ e v)
    {Z : ℝ} (hZ : 0 < Z) :
    ‖p.complexMean (fun a => ∑ v, test v * (w a v * (f a v : ℂ))) / (Z : ℂ) -
      (∑ v, test v * (q v * (g v : ℂ))) / (Z : ℂ)‖ ≤
        (∑ v, (δ v * C v + ‖q v‖ * e v)) / Z := by
  rw [← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ]
  exact div_le_div_of_nonneg_right
    (p.norm_spatial_density_sum_error w q f g test δ C e hδ htest hw hf he) hZ.le

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule
open scoped BigOperators Classical Matrix

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U b S
local notation "rootAt" => (fun w => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u w))
local notation "dirsAt" => (fun w => allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u w))
local notation "axis" => coefficientJetAxisEquiv O I n
local notation "scale" => (∏ a, allocatedLongJetOutputScale B U b S (O := O) a)

variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0)
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hσ1 : ∀ j, σ j ≤ 1) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
variable (hsmall : ∀ j, R j ≤ allocatedPhysicalChartRadius (G := G) B α C 1 j)
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
variable [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
variable (g : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S) → EuclideanJetLayers U O → ℝ)
variable (hg : ∀ w, Continuous (g w)) (hg0 : ∀ w z, 0 ≤ g w z)
variable (hlaw : ∀ w, (realDensityMeasure μ (fun z => allocatedCoefficientDensity B U b hb o hR hσ S
    (quotientIntegerCover (coefficientIntegerLattice (K := LayerSamplerVariables G I n B) U) d z))).map
    (euclideanCoefficientJetMap U
      (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin (allocatedGridAxis (I := I) U b S.value) u w))
      (allocatedPhysicalCubeDirections B U b S x (principalAxisJoin (allocatedGridAxis (I := I) U b S.value) u w)) rows) =
    realDensityMeasure (Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))) (g w))

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (O := O) (E := E) U o b d
  (fun j _ => standardLatticeClosedQuarterBox (J j))
variable [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)]

open BooleanCubeKernel
variable [DecidableEq G]
local notation "vars" => LayerSamplerVariables G I n B
local notation "ker" => (fun a => (0 : ℤ) + (x a none : ℤ))

include hσ1 hC hchart hsmall hg hg0 hlaw in
theorem allocatedOriginal_refined_density_comparison
    (M : ℕ) (hM : 0 < M)
    (label : PrincipalTupleIndex (fun a : {a // ¬grid a} => B a.val)
      (fun a => layerSamplerDegree I n a.val) → Option α → ZMod M)
    (hsize : ∀ t, (Fintype.card α+1)*M ≤ principalAxisLength (fun a => ¬grid a) sides t)
    (v₀ : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides)
    (hv₀ : principalResidueLabel M v₀ = label)
    (period : ℕ) [NeZero period] (hdiv : period ∣ M)
    (hperiod : ∀ j, integerScalarLattice (O j) (period : ℤ) ≤
      (scalarKernelIntegerJet x (j.val+1) (rows j)).mulVecLin.range)
    (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod period))
    (hresidue : ∀ w, (allocatedLongResidueWeights B U b S M hM label hsize).weight w ≠ 0 → ∀ j,
      integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u rows j w) period = residue j)
    {ε : ℝ} (hpoint : ∀ z, |(allocatedLongResidueWeights B U b S M hM label hsize).mean
      (fun w => scale * allocatedLongJetDensity B U b hR hσ S x u w rows s hA hσ1 z) -
        allocatedLongJetProxy B U b S x u rows s hA period residue z| ≤ ε)
    (selection : α ↪ G) {K : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (hx : GoodScalarKernelTuple selection κ K x)
    {X : Type*} [Fintype X] (N q : X → ℕ) (hN : ∀ t, 0 < N t) (hq : ∀ t, 0 < q t)
    {W τ C₀ ρ ξ δ mesh : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hρ : 0 < ρ)
    (hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
    (hC₀ : 1 ≤ C₀) (hLC : (S.value : ℝ) ≤ C₀) (hWC : W ≤ C₀)
    (hξ : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hphysicalSize : ∀ t, 8*(1+W)*(q t : ℝ)*ρ ≤ (ξ*τ)*(N t : ℝ))
    (hmeshSize : anisotropicSpatialMeshThreshold selection (PrincipalTupleIndex B (layerSamplerDegree I n)) C₀ ≤ ρ)
    (hρ8 : 8*(probabilityProfileLipschitz : ℝ) ≤ ρ)
    (hspatialPeriod : integerScalarLattice (Unit ⊕ α) (period : ℤ) ≤
      pivotFullImage (selectedSpatialPivot ker (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns ker (scalarCubeDifferenceMatrix x) selection))
    (hstride : ∀ t, q t * period ∣ M) (hδ : 0 ≤ δ)
    (hρshift : 2 * (Fintype.card (Option vars) *
      (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0))) ≤ ρ)
    (hρmove : Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) *
      (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0)) ≤ δ*ρ)
    (hmesh : 0 < mesh) (base : X → ℤ)
    (cells : Finset (ColumnResiduePattern (Option vars) X q))
    (hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
    (point : (X → (Unit ⊕ α) → ℤ) → EuclideanJetLayers U O)
    (test : (X → (Unit ⊕ α) → ℤ) → ℂ) (htest : ∀ v, ‖test v‖ ≤ 1)
    {Cg Z : ℝ} (hCg : 0 ≤ Cg) (hZ : 0 < Z)
    (hcap : ∀ w, (allocatedLongResidueWeights B U b S M hM label hsize).weight w ≠ 0 →
      ∀ v, g w (point v) ≤ Cg) :
    let H := trimmedSpatialRootScale τ N q
    let T := trimmedSpatialSlopeScale W τ N q
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    let hV := narrowTrimmedSpatialWidths_pos hW hτ hξ N hN
    let hp := goodScalarKernelTuple_spatial_det_ne_zero selection x ker hκ hx
    let f := canonicalSpatialSiteDensity selection ker (scalarCubeDifferenceMatrix x) hp W S.value
      hW (Nat.cast_pos.mpr S.positive)
    let ψ := fun v : X → (Unit ⊕ α) → ℤ => ∏ t,
      spatialSiteApprox (selectedSpatialPivot ker (scalarCubeDifferenceMatrix x) selection)
        (Matrix.fromCols (selectedSpatialFreeColumns ker (scalarCubeDifferenceMatrix x) selection)
          (liftResidueMatrix (integerResidueMatrix
            (principalSpatialColumns (fun _ => (0 : ℤ)) id (principalAxisJoin grid u v₀)) period)))
        period f (H t) 4 mesh (v t)
    let A := ∏ t, ∏ i, physicalSpatialOutputScale α (H t) (T t) S.value i
    let E₀ := anisotropicSpatialError selection (PrincipalTupleIndex B (layerSamplerDegree I n)) K κ C₀ ρ ξ
    let Γ := (period : ℝ)^Fintype.card (Unit ⊕ α)
    let E₁ := E₀ + Γ*(anisotropicSpatialDensityLip selection κ*(1+W))*δ
    let Esite := Fintype.card X*(E₁ + 4*Γ*(anisotropicSpatialDensityLip selection κ*(1+W))*mesh)*
      (1 + Γ*anisotropicSpatialDensityCap selection κ + E₁)^Fintype.card X
    let window := spatialWindow H 4
    let F := fun a : cells => physicalResidueReconstruction (rootAt v₀) (dirsAt v₀) base
      (boundedColumnResidueRepresentative q a.val) q
    let spatialBudget := fun w : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides =>
      Cg*(24*(probabilityProfileLipschitz : ℝ)*Fintype.card (Option vars × X)/ρ)/Z +
        (∑ a : cells, selectedResidueCellWeight q cells V a *
          ((Esite/A) * ∑ v ∈ window, ‖test (F a v)‖ * g w (point (F a v)))) / Z
    let factor := fun t : cells × window =>
      (selectedResidueCellWeight q cells V t.1 : ℂ) * (ψ t.2.val / (A : ℂ)) * test (F t.1 t.2.val)
    let proxy := restrictedChartDensity chart region 1 (fun z : MixedCoveredJetSource I O E n d =>
      allocatedCoveredFixedFactor B U b hR hσ S x u v₀ rows E d z.1 z.2 *
        (allocatedLongJetProxy B U b S x u rows s hA period residue (fun a => axis z.1 a.val) / scale))
    let error := restrictedChartDensity chart region 1 (fun z : MixedCoveredJetSource I O E n d =>
      allocatedCoveredFixedFactor B U b hR hσ S x u v₀ rows E d z.1 z.2 * (ε/scale))
    let source := fun w : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides =>
      ∑' z, ((selectedResidueSmoothPMF q cells V hV hmass z).toReal : ℂ) *
        (test (physicalCubeRootDifferences (rootAt w) (dirsAt w) base z) *
          (g w (point (physicalCubeRootDifferences (rootAt w) (dirsAt w) base z)) : ℂ))
    ‖(allocatedLongResidueWeights B U b S M hM label hsize).complexMean source / (Z : ℂ) -
      (∑ t : cells × window, factor t * (proxy (point (F t.1 t.2.val)) : ℂ)) / (Z : ℂ)‖ ≤
      (allocatedLongResidueWeights B U b S M hM label hsize).mean spatialBudget +
        (∑ t : cells × window, ‖factor t‖ * error (point (F t.1 t.2.val))) / Z := by
  intro H T V hV hp f ψ A E₀ Γ E₁ Esite window F spatialBudget factor proxy error source
  let weights := allocatedLongResidueWeights B U b S M hM label hsize
  have hfirst (w) (hw : weights.weight w ≠ 0) :
      ‖source w / (Z : ℂ) -
        (∑ t : cells × window, factor t * (g w (point (F t.1 t.2.val)) : ℂ)) / (Z : ℂ)‖ ≤
      spatialBudget w := by
    have hφ (v) : ‖test v * (g w (point v) : ℂ)‖ ≤ Cg := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hg0 w (point v))]
      exact (mul_le_mul_of_nonneg_right (htest v) (hg0 w (point v))).trans
        (by simpa only [one_mul] using hcap w hw v)
    have hl := (allocatedLongResidueWeights_support_label B U b S M hM label hsize w hw).trans hv₀.symm
    have h := allocatedNarrowTrimmed_reference_mass_test B U b S (fun _ => 0) x u w v₀
      selection N q hN hq hW hτ hκ hρ hx hbudget hC₀ hLC hWC hξ hξ1
      hphysicalSize hmeshSize hρ8 period hspatialPeriod M hstride hl hδ hρshift hρmove hmesh base cells hmass
      (fun v => test v * (g w (point v) : ℂ)) hCg hφ hZ
    have hsum : (∑ t : cells × window, factor t * (g w (point (F t.1 t.2.val)) : ℂ)) =
        ∑ a : cells, (selectedResidueCellWeight q cells V a : ℂ) *
          ∑ v ∈ window, (ψ v / (A : ℂ)) * (test (F a v) * (g w (point (F a v)) : ℂ)) := by
      simp only [factor, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_coe_sort window (fun v => (selectedResidueCellWeight q cells V a : ℂ) *
        (ψ v / (A : ℂ) * (test (F a v) * (g w (point (F a v)) : ℂ))))
    have hn (v) : ‖test v * (g w (point v) : ℂ)‖ = ‖test v‖ * g w (point v) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hg0 w (point v))]
    simp_rw [hn] at h
    rw [hsum]
    exact h
  apply weights.norm_reference_density_variable_error_normalized source factor
    (fun w t => g w (point (F t.1 t.2.val)))
    (fun t => proxy (point (F t.1 t.2.val))) (fun t => error (point (F t.1 t.2.val))) spatialBudget hZ hfirst
  intro t
  exact allocatedPhysicalDensityFamily_refined_comparison B U b hR hσ S x u rows s hA
    hb o hσ1 C hC hchart hsmall bW d μ ν g hg hg0 hlaw
    M hM label hsize v₀ hv₀ period hdiv hperiod residue hresidue hpoint (point (F t.1 t.2.val))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Matrix NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable [∀ j : Fin m, DecidableEq (BoundedIntegerExponent G (j.val+1))]
variable [∀ j : Fin m, DecidableEq (AllocatedNonkernelCoefficient (G := G) B j)]
variable (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U b S
local notation "lengths" => principalAxisLength (fun a => ¬grid a) sides

variable (X : Type*) [Fintype X]

theorem allocatedGoodKernel_prescribed_refined_density {M : ℕ} (hM : 0 < M)
    (selection : α ↪ G) (hx : GoodScalarKernelTuple selection (1/(M : ℝ)) M x)
    (hq : Fintype.card α ≤ m+1) (hinj : ∀ j, Function.Injective (rows j))
    (hrows : ∀ j o, (rows j o).card ≤ j.val+1) (hσ1 : ∀ j, σ j ≤ 1)
    {P E T η : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) (hT : 0 ≤ T) (hη : 0 < η) (hη1 : η ≤ 1)
    (hMP : (M : ℝ) ≤ Real.exp P) (hRP : ∀ j, R j ≤ Real.exp P)
    (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ)+1 ≤ Real.exp P)
    (hηE : η⁻¹ ≤ Real.exp E)
    (hlarge : Real.exp (allocatedRefinedJointLengthLog (G := G) B α O P E
      ((m+1 : ℕ)*P + Fintype.card X*T)) ≤ S.value) :
    ∃ (modulus : ℕ) (hm : 0 < modulus),
      let : NeZero modulus := ⟨hm.ne'⟩
      modulus ≤ M^(m+1) ∧
      (∀ root : G → ℤ, integerScalarLattice (Unit ⊕ α) (modulus : ℤ) ≤
        pivotFullImage (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) selection)
          (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) selection)) ∧
      (∀ j, integerScalarLattice (O j) (modulus : ℤ) ≤
        (scalarKernelIntegerJet x (j.val+1) (rows j)).mulVecLin.range) ∧
      ∃ (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
        (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0),
      (∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val+1) (rows j) (s j) (hA j) (1/(M : ℝ))) ∧
      ∀ (q : X → ℕ), (∀ d, 0 < q d) → (∀ d, (q d : ℝ) ≤ Real.exp T) →
      let refined := residueRefinedPeriod modulus q
      ∃ hRefined : 0 < refined,
      (∀ d, q d * modulus ∣ refined) ∧
      (refined : ℝ) ≤ Real.exp ((m+1 : ℕ)*P + Fintype.card X*T) ∧
      ∃ hsize : ∀ d, (Fintype.card α+1)*refined ≤ lengths d,
      ∀ (u : PrincipalAxisTuples (α := α) grid sides)
        (r : PrincipalTupleIndex (fun a : {a // ¬grid a} => B a.val)
          (fun a => layerSamplerDegree I n a.val) → Option α → ZMod refined),
      ∃ (reference : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides)
        (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus)),
        principalResidueLabel refined reference = r ∧
        (∀ v, (allocatedLongResidueWeights B U b S refined hRefined r hsize).weight v ≠ 0 → ∀ j,
          integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u rows j v) modulus = residue j) ∧
        ∀ [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
        [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
        [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
        [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
        (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
        (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
        (C : Fin m → ℝ) (_hC : ∀ j, 0 ≤ C j)
        (_hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
        (_hsmall : ∀ j, R j ≤ allocatedPhysicalChartRadius (G := G) B α C 1 j)
        {Kcov : Fin m → Type*} [∀ j, Fintype (Kcov j)]
        (bW : ∀ j, Module.Basis (Kcov j) ℤ
          (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
        (d : ℕ) [NeZero d]
        (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
        [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
        (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
          (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
        [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
        (g : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides → EuclideanJetLayers U O → ℝ)
        (_hg : ∀ w, Continuous (g w)) (_hg0 : ∀ w z, 0 ≤ g w z)
        (_hlaw : ∀ w, (realDensityMeasure μ (fun z => allocatedCoefficientDensity B U b hb o hR hσ S
          (quotientIntegerCover (coefficientIntegerLattice (K := LayerSamplerVariables G I n B) U) d z))).map
          (euclideanCoefficientJetMap U
            (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u w))
            (allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u w)) rows) =
          realDensityMeasure (Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))) (g w))
        (N : X → ℕ) (hN : ∀ t, 0 < N t)
    {W τ C₀ ρ ξ δ mesh : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (_hρ : 0 < ρ)
    (_hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
    (_hC₀ : 1 ≤ C₀) (_hLC : (S.value : ℝ) ≤ C₀) (_hWC : W ≤ C₀)
    (hξ : 0 < ξ) (_hξ1 : ξ ≤ 1)
    (_hphysicalSize : ∀ t, 8*(1+W)*(q t : ℝ)*ρ ≤ (ξ*τ)*(N t : ℝ))
    (_hmeshSize : anisotropicSpatialMeshThreshold selection (PrincipalTupleIndex B (layerSamplerDegree I n)) C₀ ≤ ρ)
    (_hρ8 : 8*(probabilityProfileLipschitz : ℝ) ≤ ρ)
    (_hδ : 0 ≤ δ)
    (_hρshift : 2 * (Fintype.card (Option (LayerSamplerVariables G I n B)) *
      (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0))) ≤ ρ)
    (_hρmove : Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) *
      (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0)) ≤ δ*ρ)
    (_hmesh : 0 < mesh) (base : X → ℤ)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
    (hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
    (point : (X → (Unit ⊕ α) → ℤ) → EuclideanJetLayers U O)
    (test : (X → (Unit ⊕ α) → ℤ) → ℂ) (_htest : ∀ v, ‖test v‖ ≤ 1)
    {Cg Z : ℝ} (_hCg : 0 ≤ Cg) (_hZ : 0 < Z)
    (_hcap : ∀ w, (allocatedLongResidueWeights B U b S refined hRefined r hsize).weight w ≠ 0 →
      ∀ v, g w (point v) ≤ Cg),
    let coefficientScale := ∏ a, allocatedLongJetOutputScale B U b S (O := O) a
    let chart := mixedCoveredJetChart U o b hb bW d
    let region := mixedCoveredJetRegion (O := O) (E := Kcov) U o b d
      (fun j _ => standardLatticeClosedQuarterBox (J j))
    let H := trimmedSpatialRootScale τ N q
    let T := trimmedSpatialSlopeScale W τ N q
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    let hV := narrowTrimmedSpatialWidths_pos hW hτ hξ N hN
    let hp := goodScalarKernelTuple_spatial_det_ne_zero selection x (fun a => (0 : ℤ) + (x a none : ℤ))
      (one_div_pos.mpr (Nat.cast_pos.mpr hM)) hx
    let f := canonicalSpatialSiteDensity selection (fun a => (0 : ℤ) + (x a none : ℤ)) (scalarCubeDifferenceMatrix x) hp W S.value
      hW (Nat.cast_pos.mpr S.positive)
    let ψ := fun v : X → (Unit ⊕ α) → ℤ => ∏ t,
      spatialSiteApprox (selectedSpatialPivot (fun a => (0 : ℤ) + (x a none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
        (Matrix.fromCols (selectedSpatialFreeColumns (fun a => (0 : ℤ) + (x a none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
          (liftResidueMatrix (integerResidueMatrix
            (principalSpatialColumns (fun _ => (0 : ℤ)) id (principalAxisJoin grid u reference)) modulus)))
        modulus f (H t) 4 mesh (v t)
    let A := ∏ t, ∏ i, physicalSpatialOutputScale α (H t) (T t) S.value i
    let E₀ := anisotropicSpatialError selection (PrincipalTupleIndex B (layerSamplerDegree I n)) M (1/(M : ℝ)) C₀ ρ ξ
    let Γ := (modulus : ℝ)^Fintype.card (Unit ⊕ α)
    let E₁ := E₀ + Γ*(anisotropicSpatialDensityLip selection (1/(M : ℝ))*(1+W))*δ
    let Esite := Fintype.card X*(E₁ + 4*Γ*(anisotropicSpatialDensityLip selection (1/(M : ℝ))*(1+W))*mesh)*
      (1 + Γ*anisotropicSpatialDensityCap selection (1/(M : ℝ)) + E₁)^Fintype.card X
    let window := spatialWindow H 4
    let F := fun a : cells => physicalResidueReconstruction (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u reference)) (allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u reference)) base
      (boundedColumnResidueRepresentative q a.val) q
    let spatialBudget := fun w : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides =>
      Cg*(24*(probabilityProfileLipschitz : ℝ)*Fintype.card (Option (LayerSamplerVariables G I n B) × X)/ρ)/Z +
        (∑ a : cells, selectedResidueCellWeight q cells V a *
          ((Esite/A) * ∑ v ∈ window, ‖test (F a v)‖ * g w (point (F a v)))) / Z
    let factor := fun t : cells × window =>
      (selectedResidueCellWeight q cells V t.1 : ℂ) * (ψ t.2.val / (A : ℂ)) * test (F t.1 t.2.val)
    let proxy := restrictedChartDensity chart region 1 (fun z : MixedCoveredJetSource I O Kcov n d =>
      allocatedCoveredFixedFactor B U b hR hσ S x u reference rows Kcov d z.1 z.2 *
        (allocatedLongJetProxy B U b S x u rows s hA modulus residue (fun a => coefficientJetAxisEquiv O I n z.1 a.val) / coefficientScale))
    let error := restrictedChartDensity chart region 1 (fun z : MixedCoveredJetSource I O Kcov n d =>
      allocatedCoveredFixedFactor B U b hR hσ S x u reference rows Kcov d z.1 z.2 * (η/coefficientScale))
    let source := fun w : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides =>
      ∑' z, ((selectedResidueSmoothPMF q cells V hV hmass z).toReal : ℂ) *
        (test (physicalCubeRootDifferences (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u w)) (allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u w)) base z) *
          (g w (point (physicalCubeRootDifferences (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u w)) (allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u w)) base z)) : ℂ))
    ‖(allocatedLongResidueWeights B U b S refined hRefined r hsize).complexMean source / (Z : ℂ) -
      (∑ t : cells × window, factor t * (proxy (point (F t.1 t.2.val)) : ℂ)) / (Z : ℂ)‖ ≤
      (allocatedLongResidueWeights B U b S refined hRefined r hsize).mean spatialBudget +
        (∑ t : cells × window, ‖factor t‖ * error (point (F t.1 t.2.val))) / Z := by
  obtain ⟨modulus, hm, hmod, hspatial, hperiod, s, hA, hi, hstrideData⟩ :=
    allocatedGoodKernel_stride_refined_spatial_data B U b hR hσ S x rows X
      hM selection hx hq hinj hrows hσ1 hP hE hT hη hη1 hMP hRP hRi hσi hcount hηE hlarge
  let : NeZero modulus := ⟨hm.ne'⟩
  refine ⟨modulus, hm, hmod, hspatial, hperiod, s, hA, hi, ?_⟩
  intro q hqpos hqbound
  obtain ⟨hRefined, hstride, hbound, hsize, hdata⟩ := hstrideData q hqpos hqbound
  refine ⟨hRefined, hstride, hbound, hsize, ?_⟩
  intro u r
  obtain ⟨reference, residue, href, hresidue, hpoint⟩ := hdata u r
  refine ⟨reference, residue, href, hresidue, ?_⟩
  intro _ _ _ _ hb o C hC hchart hsmall Kcov _ bW d _ μ _ _ ν _ _ g hg hg0 hlaw
    N hN W τ C₀ ρ ξ δ mesh hW hτ hρ hbudget hC₀ hLC hWC hξ hξ1
    hphysicalSize hmeshSize hρ8 hδ hρshift hρmove hmesh base cells hmass point test htest Cg Z hCg hZ hcap
  have hdiv : modulus ∣ residueRefinedPeriod modulus q := ⟨∏ t, q t, rfl⟩
  exact allocatedOriginal_refined_density_comparison B U b hR hσ S x u rows s hA
    hb o hσ1 C hC hchart hsmall bW d μ ν g hg hg0 hlaw
    (residueRefinedPeriod modulus q) hRefined r hsize reference href modulus hdiv hperiod residue hresidue hpoint
    selection (one_div_pos.mpr (Nat.cast_pos.mpr hM)) hx N q hN hqpos
    hW hτ hρ hbudget hC₀ hLC hWC hξ hξ1 hphysicalSize hmeshSize hρ8
    (hspatial _) hstride hδ hρshift hρmove hmesh base cells hmass point test htest hCg hZ hcap

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedSlicedEndpointIdentity
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory VectorPolynomial
open scoped BigOperators NNReal

variable {D G E : Type*} [Fintype D] [Fintype G] [Fintype E]
variable {B : D → Type*} [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
variable (h : D → ℕ) (axis : E → D)

local notation "Input" => (Σ e, B (axis e) × Fin (h (axis e)))
local notation "Output" => (Σ _e : E, Unit)

noncomputable def jointSlicedProfileValue
    (ρ γ ε : D → ℝ) (r : ∀ e, SamplerCoefficientSlot G B h (axis e) → ℝ)
    (ξ : E → SamplerTupleIndex G B h → MvPolynomial Input ℝ)
    (t : ℝ) (x : Input → ℝ) (o : Output) : ℝ :=
  MvPolynomial.eval (fun k => MvPolynomial.eval x (ξ o.1 k))
    (monomialArrayPolynomial Subtype.val (fun j : SamplerCoefficientSlot G B h (axis o.1) =>
      coefficientProfileCenter (principalCoefficientSlots h (axis o.1)) (γ (axis o.1)) j +
        coefficientProfileWidth (principalCoefficientSlots h (axis o.1)) (constantCoefficientSlot _ _)
          (ρ (axis o.1)) (γ (axis o.1)) (t * ε (axis o.1)) j * r o.1 j))

noncomputable def jointSlicedProfilePrincipal
    (γ : D → ℝ) (r : ∀ e, SamplerCoefficientSlot G B h (axis e) → ℝ)
    (e : E) (b : B (axis e)) : ℝ :=
  3 * γ (axis e) / 2 + γ (axis e) / 2 * r e (principalCoefficientSlot h (axis e) b)

omit [Fintype E] [∀ index, DecidableEq (B index)] in
theorem jointSlicedProfileValue_mul
    (R ρ γ ε : D → ℝ) (r : ∀ e, SamplerCoefficientSlot G B h (axis e) → ℝ)
    (ξ : E → SamplerTupleIndex G B h → MvPolynomial Input ℝ) (t : ℝ) (x : Input → ℝ) :
    jointSlicedProfileValue h axis (fun d => R d * ρ d) (fun d => R d * γ d)
        (fun d => R d * ε d) r ξ t x =
      fun o => R (axis o.1) * jointSlicedProfileValue h axis ρ γ ε r ξ t x o := by
  classical
  funext o
  have hs : t * (R (axis o.1) * ε (axis o.1)) = R (axis o.1) * (t * ε (axis o.1)) := by ring
  unfold jointSlicedProfileValue
  simp_rw [hs, coefficientProfileCenter_mul, coefficientProfileWidth_mul, monomialArrayPolynomial_eval]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  ring

omit [Fintype E] [∀ index, DecidableEq (B index)] in
theorem jointSlicedProfileValue_unit_scale
    (R : D → ℝ) (r : ∀ e, SamplerCoefficientSlot G B h (axis e) → ℝ)
    (ξ : E → SamplerTupleIndex G B h → MvPolynomial Input ℝ) (t : ℝ) (x : Input → ℝ) :
    jointSlicedProfileValue h axis (fun d => R d / 4)
        (fun d => principalProfileSize (R d) (Fintype.card (B d)))
        (fun d => tailProfileSize (R d) 1 (Fintype.card (SamplerCoefficientSlot G B h d))) r ξ t x =
      fun o => R (axis o.1) * jointSlicedProfileValue h axis (fun _ => 1 / 4)
        (unitProfilePrincipalSize (B := B)) (unitProfileTailSize (G := G) (B := B) h) r ξ t x o := by
  have hp (d : D) : principalProfileSize (R d) (Fintype.card (B d)) =
      R d * unitProfilePrincipalSize (B := B) d := by
    simpa only [unitProfilePrincipalSize, mul_one] using principalProfileSize_mul (R d) 1 (Fintype.card (B d))
  have ht (d : D) : tailProfileSize (R d) 1 (Fintype.card (SamplerCoefficientSlot G B h d)) =
      R d * unitProfileTailSize (G := G) (B := B) h d := by
    simpa only [unitProfileTailSize, mul_one] using tailProfileSize_mul (R d) 1 1
      (Fintype.card (SamplerCoefficientSlot G B h d))
  simp_rw [hp, ht, div_eq_mul_inv, one_mul]
  exact jointSlicedProfileValue_mul h axis R (fun _ => 4⁻¹) _ _ r ξ t x

noncomputable def jointSlicedProfileShift
    (ρ : D → ℝ) (r : ∀ e, SamplerCoefficientSlot G B h (axis e) → ℝ) (o : Output) : ℝ :=
  ρ (axis o.1) * r o.1 (constantCoefficientSlot _ _)

noncomputable def jointSlicedProfileTail
    (ε : D → ℝ) (r : ∀ e, SamplerCoefficientSlot G B h (axis e) → ℝ)
    (ξ : E → SamplerTupleIndex G B h → MvPolynomial Input ℝ) (o : Output) : MvPolynomial Input ℝ :=
  slicedProfileTailPolynomial h (axis o.1) (ε (axis o.1)) (r o.1) (ξ o.1)

omit [Fintype E] [∀ index, DecidableEq (B index)] in
theorem jointSlicedProfileValue_split
    (hh : ∀ e, 0 < h (axis e)) (ρ γ ε : D → ℝ)
    (r : ∀ e, SamplerCoefficientSlot G B h (axis e) → ℝ)
    (ξ : E → SamplerTupleIndex G B h → MvPolynomial Input ℝ)
    (lower width : ∀ e, B (axis e) × Fin (h (axis e)) → ℝ)
    (hξ : ∀ e b i, ξ e (.inr ⟨axis e, b, i⟩) =
      MvPolynomial.C (lower e (b, i)) + MvPolynomial.C (width e (b, i)) * MvPolynomial.X ⟨e, b, i⟩)
    (t : ℝ) :
    jointSlicedProfileValue h axis ρ γ ε r ξ t = fun x =>
      jointSlicedProfileShift h axis ρ r +
        jointSlicedPrincipal (jointSlicedProfilePrincipal h axis γ r) lower width x +
        t • polynomialVectorMap (jointSlicedProfileTail h axis ε r ξ) x := by
  funext x o
  rw [jointSlicedProfileValue, slicedProfile_eval_split h (axis o.1) (hh o.1)]
  simp only [hξ, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  rfl

omit [Fintype D] [Fintype G] [Fintype E] [∀ index, DecidableEq (B index)] in
theorem jointSlicedProfilePrincipal_unit_bounds
    (r : ∀ e, SamplerCoefficientSlot G B h (axis e) → ℝ) (hr : ∀ e j, |r e j| ≤ 1)
    (e : E) (b : B (axis e)) :
    unitProfilePrincipalSize (B := B) (axis e) ≤
      |jointSlicedProfilePrincipal h axis (unitProfilePrincipalSize (B := B)) r e b| ∧
    |jointSlicedProfilePrincipal h axis (unitProfilePrincipalSize (B := B)) r e b| ≤
      2 * unitProfilePrincipalSize (B := B) (axis e) := by
  have hγ := unitProfilePrincipalSize_pos (B := B) (axis e)
  obtain ⟨hl, hu⟩ := abs_le.mp (hr e (principalCoefficientSlot h (axis e) b))
  have hlo : unitProfilePrincipalSize (B := B) (axis e) ≤
      jointSlicedProfilePrincipal h axis (unitProfilePrincipalSize (B := B)) r e b := by
    unfold jointSlicedProfilePrincipal
    nlinarith
  rw [abs_of_nonneg (hγ.le.trans hlo)]
  refine ⟨hlo, ?_⟩
  unfold jointSlicedProfilePrincipal
  nlinarith

omit [Fintype D] [Fintype G] [Fintype E] [∀ index, DecidableEq (B index)] in
theorem jointSlicedProfilePrincipal_unit_mass
    (r : ∀ e, SamplerCoefficientSlot G B h (axis e) → ℝ) (hr : ∀ e j, |r e j| ≤ 1)
    (e : E) :
    (∑ b, |jointSlicedProfilePrincipal h axis (unitProfilePrincipalSize (B := B)) r e b|) ≤ 1 := by
  have hb := allocatedProfile_budget (R := 1) (σ := 1) zero_le_one le_rfl
    (Fintype.card (B (axis e))) 0
  simp only [Nat.cast_zero, mul_zero, add_zero] at hb
  calc
    _ ≤ ∑ _b : B (axis e), 2 * unitProfilePrincipalSize (B := B) (axis e) :=
      Finset.sum_le_sum (fun b _ => (jointSlicedProfilePrincipal_unit_bounds h axis r hr e b).2)
    _ = 2 * principalProfileSize 1 (Fintype.card (B (axis e))) * Fintype.card (B (axis e)) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, unitProfilePrincipalSize]
      ring
    _ ≤ 1 := by linarith

theorem jointSlicedProfileValue_unit_comparison
    {m : ℕ} (hh : ∀ e, 0 < h (axis e)) (hm : ∀ e, h (axis e) ≤ m)
    (ρ : D → ℝ) (r : ∀ e, SamplerCoefficientSlot G B h (axis e) → ℝ)
    (hr : ∀ e j, |r e j| ≤ 1)
    (ξ : E → SamplerTupleIndex G B h → MvPolynomial Input ℝ)
    (hξdegree : ∀ e k, (ξ e k).totalDegree ≤ 1)
    (hξmass : ∀ e k, realPolynomialMass (ξ e k) ≤ 1)
    (lower width : ∀ e, B (axis e) × Fin (h (axis e)) → ℝ)
    (hξ : ∀ e b i, ξ e (.inr ⟨axis e, b, i⟩) =
      MvPolynomial.C (lower e (b, i)) + MvPolynomial.C (width e (b, i)) * MvPolynomial.X ⟨e, b, i⟩)
    (hwidth : ∀ e p, |lower e p| + |width e p| ≤ 1)
    (b : ∀ e, B (axis e)) (i : ∀ e, Fin (h (axis e)))
    {a δ η : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδone : δ ≤ 1) (hη : 0 < η)
    (hprincipal : ∀ e, a ≤ unitProfilePrincipalSize (B := B) (axis e))
    (hw : ∀ e j, δ ≤ width e (b e, j))
    (hlower : ∀ e j, j ≠ i e → 0 ≤ lower e (b e, j))
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    (t : ℝ)
    (ht : |t| * polynomialMassC2Budget (Fintype.card Input) m 1 ≤
      slicedPrincipalC2Tolerance (Fintype.card Input) (Fintype.card E) m 1 a δ A η)
    (φ : (Output → ℝ) → ℝ) (hφ : Measurable φ) (hφone : ∀ y, ‖φ y‖ ≤ 1) :
    |mappedTest (unitBoxMeasure Input)
        (fun x => jointSlicedProfileShift h axis ρ r +
          jointSlicedPrincipal (jointSlicedProfilePrincipal h axis (unitProfilePrincipalSize (B := B)) r)
            lower width x) φ -
      mappedTest (unitBoxMeasure Input)
        (jointSlicedProfileValue h axis ρ (unitProfilePrincipalSize (B := B))
          (unitProfileTailSize (G := G) (B := B) h) r ξ t) φ| ≤ η := by
  classical
  rw [jointSlicedProfileValue_split h axis hh ρ _ _ r ξ lower width hξ t]
  apply jointSlicedPrincipal_polynomial_tail_comparison _ lower width b i
    (by simpa only [Fintype.card_fin] using hm) zero_le_one zero_le_one ha hδ hδone hη A hA hwidth
    (jointSlicedProfilePrincipal_unit_mass h axis r hr)
    (fun e => (hprincipal e).trans (jointSlicedProfilePrincipal_unit_bounds h axis r hr e (b e)).1)
    hw hlower _ _ _ t ht _ φ hφ hφone
  · intro o v
    exact (MvPolynomial.degreeOf_le_totalDegree _ _).trans
      ((slicedProfileTailPolynomial_degree h (axis o.1) _ (r o.1) (ξ o.1) (hξdegree o.1)).trans (hm o.1))
  · intro o
    exact slicedProfileTailPolynomial_unit_mass h (axis o.1) (r o.1) (hr o.1) (ξ o.1) (hξmass o.1)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {D G : Type*} {B : D → Type*} (h : D → ℕ)
variable (P : D → Prop) [DecidablePred P]

abbrev OneCubeActiveRow := Bool × {d // ¬P d}
abbrev OneCubeActiveEndpoint := Σ e : OneCubeActiveRow P, B e.2.val × Fin (h e.2.val)

variable (lower width : ∀ d : {d // ¬P d}, B d.val × Fin (h d.val) → ℝ)

noncomputable def oneCubeProfileSubstitution
    (frozen : Bool → SamplerTupleIndex G B h → ℝ)
    (e : OneCubeActiveRow P) : SamplerTupleIndex G B h → MvPolynomial (OneCubeActiveEndpoint (B := B) h P) ℝ
  | .inl g => MvPolynomial.C (frozen e.1 (.inl g))
  | .inr ⟨d, b, i⟩ =>
      if hd : P d then MvPolynomial.C (frozen e.1 (.inr ⟨d, b, i⟩)) else
        MvPolynomial.C (lower ⟨d, hd⟩ (b, i)) + MvPolynomial.C (width ⟨d, hd⟩ (b, i)) *
          MvPolynomial.X ⟨(e.1, ⟨d, hd⟩), b, i⟩

theorem oneCubeProfileSubstitution_principal
    (frozen : Bool → SamplerTupleIndex G B h → ℝ)
    (e : OneCubeActiveRow P) (b : B e.2.val) (i : Fin (h e.2.val)) :
    oneCubeProfileSubstitution h P lower width frozen e (.inr ⟨e.2.val, b, i⟩) =
      MvPolynomial.C (lower e.2 (b, i)) + MvPolynomial.C (width e.2 (b, i)) * MvPolynomial.X ⟨e, b, i⟩ := by
  simp only [oneCubeProfileSubstitution, e.2.property, ↓reduceDIte]

theorem oneCubeProfileSubstitution_degree
    (frozen : Bool → SamplerTupleIndex G B h → ℝ)
    (e : OneCubeActiveRow P) (k : SamplerTupleIndex G B h) :
    (oneCubeProfileSubstitution h P lower width frozen e k).totalDegree ≤ 1 := by
  rcases k with g | ⟨d, b, i⟩
  · simp [oneCubeProfileSubstitution]
  · by_cases hd : P d
    · simp [oneCubeProfileSubstitution, hd]
    · simp only [oneCubeProfileSubstitution, hd, ↓reduceDIte]
      apply (MvPolynomial.totalDegree_add _ _).trans
      apply max_le (by simp)
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

theorem oneCubeProfileSubstitution_mass
    (hwidth : ∀ d p, |lower d p| + |width d p| ≤ 1)
    (frozen : Bool → SamplerTupleIndex G B h → ℝ) (hfrozen : ∀ e k, |frozen e k| ≤ 1)
    (e : OneCubeActiveRow P) (k : SamplerTupleIndex G B h) :
    realPolynomialMass (oneCubeProfileSubstitution h P lower width frozen e k) ≤ 1 := by
  rcases k with g | ⟨d, b, i⟩
  · simpa only [oneCubeProfileSubstitution, realPolynomialMass_C] using hfrozen e.1 (.inl g)
  · by_cases hd : P d
    · simpa only [oneCubeProfileSubstitution, hd, ↓reduceDIte, realPolynomialMass_C]
        using hfrozen e.1 (.inr ⟨d, b, i⟩)
    · simp only [oneCubeProfileSubstitution, hd, ↓reduceDIte]
      apply (realPolynomialMass_add_le _ _).trans
      apply le_trans _ (hwidth ⟨d, hd⟩ (b, i))
      rw [realPolynomialMass_C]
      apply add_le_add le_rfl
      simpa only [realPolynomialMass_X, mul_one] using
        realPolynomialMass_C_mul_le (width ⟨d, hd⟩ (b, i))
          (MvPolynomial.X (⟨(e.1, ⟨d, hd⟩), b, i⟩ : OneCubeActiveEndpoint (B := B) h P))

def oneCubeSlicedParameter (x : OneCubeActiveEndpoint (B := B) h P → ℝ)
    (j : PrincipalAxisParameter (B := B) (h := h) (α := Fin 1) (fun d => ¬P d)) : ℝ :=
  match j.2.2.2 with
  | none => lower j.1 (j.2.1, j.2.2.1) + width j.1 (j.2.1, j.2.2.1) *
      x ⟨(false, j.1), j.2.1, j.2.2.1⟩
  | some _ => width j.1 (j.2.1, j.2.2.1) *
      (x ⟨(true, j.1), j.2.1, j.2.2.1⟩ - x ⟨(false, j.1), j.2.1, j.2.2.1⟩)

def oneCubeVertex (e : Bool) : Finset (Fin 1) := if e then {0} else ∅

theorem oneCubeProfileSubstitution_eval
    {Z : Type*} (extra : G → Option (Fin 1) → Z)
    (z : Z ⊕ PrincipalAxisParameter (B := B) (h := h) (α := Fin 1) P → ℝ)
    (x : OneCubeActiveEndpoint (B := B) h P → ℝ)
    (e : OneCubeActiveRow P) (k : SamplerTupleIndex G B h) :
    MvPolynomial.eval x (oneCubeProfileSubstitution h P lower width
      (fun β k => normalizedCubeTuple (partitionedPrincipalInput P extra) z (fun _ => 0)
        (oneCubeVertex β) k) e k) =
      normalizedCubeTuple (partitionedPrincipalInput P extra) z
        (oneCubeSlicedParameter h P lower width x) (oneCubeVertex e.1) k := by
  rcases k with g | ⟨d, b, i⟩
  · simp only [oneCubeProfileSubstitution, MvPolynomial.eval_C, normalizedCubeTuple,
      partitionedPrincipalInput, Sum.elim_inl]
  · by_cases hd : P d
    · simp only [oneCubeProfileSubstitution, hd, ↓reduceDIte, MvPolynomial.eval_C,
        normalizedCubeTuple, partitionedPrincipalInput, Sum.elim_inl]
    · rcases e with ⟨β, e⟩
      cases β <;>
        simp [oneCubeProfileSubstitution, hd, normalizedCubeTuple, partitionedPrincipalInput,
          oneCubeSlicedParameter, oneCubeVertex, booleanFeature, Fintype.sum_option]
      ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem booleanCoefficient_oneCube_reconstruct (f : Finset (Fin 1) → ℝ) (β : Bool) :
    (if β then booleanCoefficient f ∅ + booleanCoefficient f {0}
      else booleanCoefficient f ∅) = f (oneCubeVertex β) := by
  have hpow : ({0} : Finset (Fin 1)).powerset = {∅, {0}} := by decide
  cases β <;> simp [oneCubeVertex, booleanCoefficient, hpow]

variable {D G Z : Type*} [Fintype D] [Fintype G]
variable {B : D → Type*} [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
variable (h : D → ℕ) (P : D → Prop) [DecidablePred P]
variable (extra : G → Option (Fin 1) → Z)

def oneCubeJointJetEndpoints
    (v : (Σ _d : {d // ¬P d}, Finset (Fin 1)) → ℝ)
    (o : Σ _e : OneCubeActiveRow P, Unit) : ℝ :=
  if o.1.1 then v ⟨o.1.2, ∅⟩ + v ⟨o.1.2, {0}⟩ else v ⟨o.1.2, ∅⟩

omit [Fintype D] [DecidablePred P] in
theorem oneCubeJointJetEndpoints_measurable : Measurable (oneCubeJointJetEndpoints P) := by
  apply Measurable.of_eval
  intro o
  unfold oneCubeJointJetEndpoints
  split <;> fun_prop

noncomputable def oneCubeProfileFrozenEndpoints
    (y : PartitionedProfileNoiseIndex G Z (Fin 1) B h P → ℝ)
    (β : Bool) (k : SamplerTupleIndex G B h) : ℝ :=
  normalizedCubeTuple (partitionedPrincipalInput P extra) (fun j => y (.inl j))
    (fun _ => 0) (oneCubeVertex β) k

noncomputable def oneCubeProfileEndpointNoise
    (y : PartitionedProfileNoiseIndex G Z (Fin 1) B h P → ℝ)
    (e : OneCubeActiveRow P) (j : SamplerCoefficientSlot G B h e.2.val) : ℝ :=
  y (.inr ⟨e.2.val, j⟩)

omit [∀ index, DecidableEq (B index)] in
theorem oneCubeProfileSubstitution_jet_identity
    (ρ γ ε : D → ℝ) (t : ℝ)
    (y : PartitionedProfileNoiseIndex G Z (Fin 1) B h P → ℝ)
    (lower width : ∀ d : {d // ¬P d}, B d.val × Fin (h d.val) → ℝ)
    (x : OneCubeActiveEndpoint (B := B) h P → ℝ) :
    jointSlicedProfileValue h (fun e : OneCubeActiveRow P => e.2.val) ρ γ ε
        (oneCubeProfileEndpointNoise h P y)
        (oneCubeProfileSubstitution h P lower width (oneCubeProfileFrozenEndpoints h P extra y)) t x =
      oneCubeJointJetEndpoints P
        (partitionedProfileJet h P extra (fun _ => id) ρ γ ε t y
          (oneCubeSlicedParameter h P lower width x)) := by
  funext o
  change MvPolynomial.eval _ _ =
    (if o.1.1 then booleanCoefficient _ ∅ + booleanCoefficient _ {0} else booleanCoefficient _ ∅)
  rw [booleanCoefficient_oneCube_reconstruct]
  unfold oneCubeProfileEndpointNoise
  congr 1
  apply congrArg MvPolynomial.eval
  funext k
  rw [partitionedProfileInput_source]
  exact oneCubeProfileSubstitution_eval h P lower width extra (fun j => y (.inl j)) x o.1 k

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

variable (A : Type*) [Fintype A]

def oneCubeJetIndexEquiv : (Σ _ : A, Finset (Fin 1)) ≃ Fin 2 × A where
  toFun j := (if j.2 = ∅ then 0 else 1, j.1)
  invFun j := ⟨j.2, if j.1 = 0 then ∅ else {0}⟩
  left_inv j := by
    rcases j with ⟨a, t⟩
    fin_cases t <;> rfl
  right_inv j := by
    rcases j with ⟨i, a⟩
    fin_cases i <;> rfl

def oneCubeEndpointIndexEquiv : (Σ _ : Bool × A, Unit) ≃ Fin 2 × A where
  toFun j := (finTwoEquiv.symm j.1.1, j.1.2)
  invFun j := ⟨(finTwoEquiv j.1, j.2), ()⟩
  left_inv j := by rcases j with ⟨⟨β,a⟩,u⟩; cases u; simp
  right_inv j := by rcases j with ⟨i,a⟩; simp

def oneCubeArrayPairEquiv : (Fin 2 × A → ℝ) ≃ᵐ ((A → ℝ) × (A → ℝ)) :=
  (MeasurableEquiv.curry (Fin 2) A ℝ).trans MeasurableEquiv.finTwoArrow

theorem oneCubeArrayPairEquiv_volume : MeasurePreserving (oneCubeArrayPairEquiv A) volume volume := by
  have hc := (finiteArray_uncurry_measurePreserving (fun (_ : Fin 2) (_ : A) => (volume : Measure ℝ))).symm
    (MeasurableEquiv.curry (Fin 2) A ℝ).symm
  exact (volume_preserving_finTwoArrow (A → ℝ)).comp hc

def oneCubePairShear : ((A → ℝ) × (A → ℝ)) ≃ᵐ ((A → ℝ) × (A → ℝ)) where
  toFun p := (p.1, p.1 + p.2)
  invFun p := (p.1, p.2 - p.1)
  left_inv p := by ext a <;> simp
  right_inv p := by ext a <;> simp
  measurable_toFun := measurable_fst.prodMk (measurable_fst.add measurable_snd)
  measurable_invFun := measurable_fst.prodMk (measurable_snd.sub measurable_fst)

def oneCubeJetEndpointEquiv : ((Σ _ : A, Finset (Fin 1)) → ℝ) ≃ᵐ
    ((Σ _ : Bool × A, Unit) → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 × A => ℝ) (oneCubeJetIndexEquiv A)).trans
    ((oneCubeArrayPairEquiv A).trans ((oneCubePairShear A).trans
      ((oneCubeArrayPairEquiv A).symm.trans
        (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 × A => ℝ) (oneCubeEndpointIndexEquiv A)).symm)))

theorem oneCubeJetEndpointEquiv_volume : MeasurePreserving (oneCubeJetEndpointEquiv A) volume volume := by
  have h₁ := volume_measurePreserving_piCongrLeft (fun _ : Fin 2 × A => ℝ) (oneCubeJetIndexEquiv A)
  have h₂ := oneCubeArrayPairEquiv_volume A
  have h₃ : MeasurePreserving (oneCubePairShear A) volume volume := measurePreserving_prod_add volume volume
  have h₄ := h₂.symm (oneCubeArrayPairEquiv A)
  have h₅ := (volume_measurePreserving_piCongrLeft (fun _ : Fin 2 × A => ℝ)
    (oneCubeEndpointIndexEquiv A)).symm
      (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 × A => ℝ) (oneCubeEndpointIndexEquiv A))
  exact h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))

omit [Fintype A] in
theorem oneCubeJetEndpointEquiv_apply (z : (Σ _ : A, Finset (Fin 1)) → ℝ)
    (β : Bool) (a : A) :
    oneCubeJetEndpointEquiv A z ⟨(β,a),()⟩ =
      if β then z ⟨a,∅⟩ + z ⟨a,{0}⟩ else z ⟨a,∅⟩ := by
  cases β <;> rfl

theorem oneCubeJointJetEndpoints_equiv {D : Type*} [Fintype D] (P : D → Prop) [DecidablePred P] :
    oneCubeJointJetEndpoints P = oneCubeJetEndpointEquiv {d // ¬P d} := by
  funext z o
  rcases o with ⟨⟨β,a⟩,u⟩
  cases u
  exact (oneCubeJetEndpointEquiv_apply _ z β a).symm

theorem oneCubeJointJetEndpoints_volume {D : Type*} [Fintype D] (P : D → Prop) [DecidablePred P] :
    MeasurePreserving (oneCubeJointJetEndpoints P) volume volume := by
  rw [oneCubeJointJetEndpoints_equiv]
  exact oneCubeJetEndpointEquiv_volume _

end Erdos3

end

section

namespace Erdos3
open scoped NNReal

variable {D : Type*} [Fintype D] (P : D → Prop) [DecidablePred P]

def oneCubeSiteRestriction (x : Finset (Fin 1) → D → ℝ) :
    (Σ _ : OneCubeActiveRow P, Unit) → ℝ :=
  fun o => x (oneCubeVertex o.1.1) o.1.2.val

theorem oneCubeSiteRestriction_lipschitz : LipschitzWith 1 (oneCubeSiteRestriction P) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro o
  exact (dist_le_pi_dist (x (oneCubeVertex o.1.1)) (y (oneCubeVertex o.1.1)) o.1.2.val).trans
    (dist_le_pi_dist x y (oneCubeVertex o.1.1))

theorem oneCubeSiteRestriction_complex_lipschitz
    (f : ((Σ _ : OneCubeActiveRow P, Unit) → ℝ) → ℝ) {K : ℝ≥0} (hf : LipschitzWith K f) :
    LipschitzWith K (fun x => (f (oneCubeSiteRestriction P x) : ℂ)) := by
  have he := Complex.isometry_ofReal.lipschitzWith.comp (hf.comp (oneCubeSiteRestriction_lipschitz P))
  simpa only [one_mul, mul_one, Function.comp_def] using he

omit [Fintype D] [DecidablePred P] in
theorem oneCubeJointJetEndpoints_booleanSiteJets (x : Finset (Fin 1) → D → ℝ) :
    oneCubeJointJetEndpoints P (booleanSiteJets (fun _ : {d // ¬P d} => id)
      (fun t d => x t d.val)) = oneCubeSiteRestriction P x := by
  funext o
  rcases o with ⟨⟨β, d⟩, u⟩
  have hps : ({0} : Finset (Fin 1)).powerset = {∅, {0}} := by decide
  cases β <;> simp [oneCubeJointJetEndpoints, booleanSiteJets, booleanCoefficient,
    oneCubeSiteRestriction, oneCubeVertex, hps]

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

variable (A : Type*) [Fintype A]

theorem oneCubeJetEndpointEquiv_lipschitz : LipschitzWith 2 (oneCubeJetEndpointEquiv A) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  apply (dist_pi_le_iff (mul_nonneg (by norm_num) dist_nonneg)).mpr
  intro o
  rcases o with ⟨⟨β,a⟩,u⟩
  cases u
  simp only [oneCubeJetEndpointEquiv_apply, NNReal.coe_ofNat]
  cases β with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have he := dist_le_pi_dist x y (⟨a,∅⟩ : Σ _ : A, Finset (Fin 1))
    linarith [dist_nonneg (x := x) (y := y)]
  | true =>
    simp only [↓reduceIte]
    exact (dist_add_add_le _ _ _ _).trans (by
      have he₀ := dist_le_pi_dist x y (⟨a,∅⟩ : Σ _ : A, Finset (Fin 1))
      have he₁ := dist_le_pi_dist x y (⟨a,{0}⟩ : Σ _ : A, Finset (Fin 1))
      linarith)

theorem oneCubeJet_norm_le (z : (Σ _ : A, Finset (Fin 1)) → ℝ) :
    ‖z‖ ≤ 2 * ‖oneCubeJetEndpointEquiv A z‖ := by
  have h₀ (a : A) : |z ⟨a,∅⟩| ≤ ‖oneCubeJetEndpointEquiv A z‖ := by
    simpa only [oneCubeJetEndpointEquiv_apply, Bool.false_eq_true, ↓reduceIte, Real.norm_eq_abs]
      using norm_le_pi_norm (oneCubeJetEndpointEquiv A z) ⟨(false,a),()⟩
  have h₁ (a : A) : |z ⟨a,∅⟩ + z ⟨a,{0}⟩| ≤ ‖oneCubeJetEndpointEquiv A z‖ := by
    simpa only [oneCubeJetEndpointEquiv_apply, ↓reduceIte, Real.norm_eq_abs]
      using norm_le_pi_norm (oneCubeJetEndpointEquiv A z) ⟨(true,a),()⟩
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  rintro ⟨a,t⟩
  fin_cases t
  · change |z ⟨a,∅⟩| ≤ _
    linarith [h₀ a, norm_nonneg (oneCubeJetEndpointEquiv A z)]
  · change |z ⟨a,{0}⟩| ≤ _
    have he : |z ⟨a,{0}⟩| ≤ |z ⟨a,∅⟩ + z ⟨a,{0}⟩| + |z ⟨a,∅⟩| := by
      have h := abs_sub_le (z ⟨a,∅⟩ + z ⟨a,{0}⟩) 0 (z ⟨a,∅⟩)
      simpa only [add_sub_cancel_left, sub_zero, zero_sub, abs_neg] using h
    linarith [h₀ a, h₁ a]

end Erdos3

end

section

namespace Erdos3
open scoped NNReal

variable {D : Type*} [Fintype D] (P : D → Prop) [DecidablePred P] (R : D → ℝ)

noncomputable def oneCubeNormalizedSites
    (z : (Σ _d : {d // ¬P d}, Finset (Fin 1)) → ℝ) (t : Finset (Fin 1)) (d : D) : ℝ :=
  if hd : ¬P d then
    (if (0 : Fin 1) ∈ t then z ⟨⟨d,hd⟩, ∅⟩ + z ⟨⟨d,hd⟩, {0}⟩ else z ⟨⟨d,hd⟩, ∅⟩) / R d
  else 0

omit [Fintype D] in
theorem oneCubeNormalizedSites_restriction
    (z : (Σ _d : {d // ¬P d}, Finset (Fin 1)) → ℝ) :
    oneCubeSiteRestriction P (oneCubeNormalizedSites P R z) =
      fun o => oneCubeJointJetEndpoints P z o / R o.1.2.val := by
  funext o
  rcases o with ⟨⟨β,d⟩,u⟩
  cases β <;> simp [oneCubeSiteRestriction, oneCubeNormalizedSites, oneCubeVertex,
    oneCubeJointJetEndpoints, d.property]

theorem oneCubeNormalizedSites_bound
    (z : (Σ _d : {d // ¬P d}, Finset (Fin 1)) → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hz : ‖fun o : (Σ _e : OneCubeActiveRow P, Unit) =>
      oneCubeJointJetEndpoints P z o / R o.1.2.val‖ ≤ r) :
    ∀ t d, |oneCubeNormalizedSites P R z t d| ≤ r := by
  intro t d
  by_cases hd : ¬P d
  · by_cases ht : (0 : Fin 1) ∈ t
    · have he := (norm_le_pi_norm (fun o : (Σ _e : OneCubeActiveRow P, Unit) =>
        oneCubeJointJetEndpoints P z o / R o.1.2.val) ⟨(true, ⟨d,hd⟩), ()⟩).trans hz
      change |(z ⟨⟨d,hd⟩, ∅⟩ + z ⟨⟨d,hd⟩, {0}⟩) / R d| ≤ r at he
      rw [oneCubeNormalizedSites, dite_eq_left hd, ite_eq_left ht]
      exact he
    · have he := (norm_le_pi_norm (fun o : (Σ _e : OneCubeActiveRow P, Unit) =>
        oneCubeJointJetEndpoints P z o / R o.1.2.val) ⟨(false, ⟨d,hd⟩), ()⟩).trans hz
      change |z ⟨⟨d,hd⟩, ∅⟩ / R d| ≤ r at he
      rw [oneCubeNormalizedSites, dite_eq_left hd, ite_eq_right ht]
      exact he
  · simpa only [oneCubeNormalizedSites, hd, dite_false, abs_zero] using hr

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

def oneCubeBoundedJetEquiv (h : ℕ) (hh : 1 ≤ h) : Finset (Fin 1) ≃ BoundedBooleanJet (Fin 1) h where
  toFun t := ⟨t, (Finset.card_le_univ t).trans (by simpa using hh)⟩
  invFun t := t.val
  left_inv _ := rfl
  right_inv _ := rfl

theorem boundedBooleanJetRows_oneCube (h : ℕ) (hh : 1 ≤ h) :
    boundedBooleanJetRows (Fin 1) h = Finset.univ := by
  ext t
  simp only [mem_boundedBooleanJetRows, Finset.mem_univ, iff_true]
  exact (oneCubeBoundedJetEquiv h hh t).property

theorem realBoundedSiteReconstruction_oneCube (h : ℕ) (hh : 1 ≤ h)
    (v : BoundedBooleanJet (Fin 1) h → ℝ) (t : Finset (Fin 1)) :
    realBoundedSiteReconstruction h v t =
      v (oneCubeBoundedJetEquiv h hh ∅) +
        if (0 : Fin 1) ∈ t then v (oneCubeBoundedJetEquiv h hh {0}) else 0 := by
  unfold realBoundedSiteReconstruction
  rw [← Fintype.sum_equiv (oneCubeBoundedJetEquiv h hh)
    (fun s => v (oneCubeBoundedJetEquiv h hh s) * (if s ⊆ t then 1 else 0))
    (fun s => v s * (if s.val ⊆ t then 1 else 0)) (fun _ => rfl)]
  have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  rw [huniv]
  by_cases ht : (0 : Fin 1) ∈ t <;> simp [ht]

theorem oneCubeNormalizedSites_bounded_coordinates {D : Type*} [Fintype D]
    (P : D → Prop) [DecidablePred P] (R : D → ℝ) (h : D → ℕ) (hh : ∀ d, 1 ≤ h d)
    (v : (Σ d : {d // ¬P d}, BoundedBooleanJet (Fin 1) (h d.val)) → ℝ) :
    oneCubeNormalizedSites P R (fun q => v ⟨q.1, oneCubeBoundedJetEquiv (h q.1.val) (hh q.1.val) q.2⟩) =
      realSitesFromBoundedJets h (fun q => if hd : ¬P q.1 then v ⟨⟨q.1,hd⟩, q.2⟩ / R q.1 else 0) := by
  funext t d
  change oneCubeNormalizedSites P R _ t d = realBoundedSiteReconstruction (h d) _ t
  rw [realBoundedSiteReconstruction_oneCube (h d) (hh d)]
  by_cases hd : ¬P d
  · rw [oneCubeNormalizedSites, dite_eq_left hd]
    by_cases ht : (0 : Fin 1) ∈ t
    · simp only [dite_eq_left hd, ite_eq_left ht, add_div]
    · simp only [dite_eq_left hd, ite_eq_right ht, add_zero]
  · simp only [oneCubeNormalizedSites, dite_eq_right hd, ite_self, zero_add]

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

 theorem oneCube_endpoint_scale_product {D : Type*} [Fintype D] (R : D → ℝ) :
    (∏ o : (Σ _e : Bool × D, Unit), R o.1.2) = ∏ d, (R d)^2 := by
  simp only [Fintype.prod_sigma, Fintype.prod_prod_type,
    Finset.prod_const, Finset.card_univ, Fintype.card_bool, Fintype.card_unit, pow_one, ← Finset.prod_pow]

 theorem oneCube_bounded_scale_product {D : Type*} [Fintype D] (R : D → ℝ)
    (h : D → ℕ) (hh : ∀ d, 1 ≤ h d) :
    (∏ o : (Σ d, BoundedBooleanJet (Fin 1) (h d)), R o.1) = ∏ d, (R d)^2 := by
  have hc (d) : Fintype.card (BoundedBooleanJet (Fin 1) (h d)) = 2 := by
    rw [← Fintype.card_congr (oneCubeBoundedJetEquiv (h d) (hh d))]
    simp
  simp only [Fintype.prod_sigma, Finset.prod_const, Finset.card_univ, hc]

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable (x : G → IntegerScalarCubeBox (Fin 1) S.value)
variable (u : PrincipalAxisTuples (α := Fin 1) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Coeff" => ActiveProfileCoefficientIndex G B degree grid
local notation "Endpoint" => OneCubeActiveEndpoint (B := B) degree grid
local notation "extra" => (fun g a => (g, a) : G → Option (Fin 1) → G × Option (Fin 1))

noncomputable def allocatedSlicedOneCubeEndpointMap
    (lower width : ∀ a : {a // ¬grid a}, B a.val × Fin (degree a.val) → ℝ)
    (r : Coeff → ℝ) (y : Endpoint → ℝ) : (Σ _e : OneCubeActiveRow grid, Unit) → ℝ :=
  oneCubeJointJetEndpoints grid
    (allocatedNormalizedLongJetMap B U basis S x u (fun _ => id)
      (oneCubeSlicedParameter degree grid lower width y) r)

noncomputable def allocatedSlicedEndpointNoise (t : ℝ) (r : Coeff → ℝ) :
    PartitionedProfileNoiseIndex G (G × Option (Fin 1)) (Fin 1) B degree grid → ℝ :=
  profileNoiseWithActive degree grid (allocatedProfileFrozenNoise B U basis S x u)
    (activeTailRescale degree grid (fun a => σ a.1 / t) r)

omit [∀ index, DecidableEq (B index)] in
theorem allocatedSlicedOneCubeEndpointMap_eq
    (lower width : ∀ a : {a // ¬grid a}, B a.val × Fin (degree a.val) → ℝ)
    (r : Coeff → ℝ) {t : ℝ} (ht : t ≠ 0) :
    allocatedSlicedOneCubeEndpointMap B U basis S x u lower width r =
      jointSlicedProfileValue degree (fun e : OneCubeActiveRow grid => e.2.val)
        (fun a => R a.1 / 4)
        (fun a => principalProfileSize (R a.1) (Fintype.card (B a)))
        (fun a => tailProfileSize (R a.1) 1 (Fintype.card (SamplerCoefficientSlot G B degree a)))
        (oneCubeProfileEndpointNoise degree grid (allocatedSlicedEndpointNoise B U basis S x u t r))
        (oneCubeProfileSubstitution degree grid lower width
          (oneCubeProfileFrozenEndpoints degree grid extra (allocatedSlicedEndpointNoise B U basis S x u t r))) t := by
  funext y
  rw [oneCubeProfileSubstitution_jet_identity]
  unfold allocatedSlicedOneCubeEndpointMap
  apply congrArg (oneCubeJointJetEndpoints grid)
  exact (allocatedTailProfileJet_eq B U basis S x u (fun _ => id) ht r
    (oneCubeSlicedParameter degree grid lower width y)).symm

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedErrorInterpolation
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "longScale" => (∏ a, allocatedLongJetOutputScale B U b S (O := O) a)

noncomputable def allocatedGridJetScale : ℝ :=
  ∏ a : {a // grid a}, (allocatedGridAxisScale B U b S a : ℝ) ^ Fintype.card (O a.val.1)

theorem allocatedGridJetScale_pos : 0 < allocatedGridJetScale B U b S (O := O) :=
  Finset.prod_pos (fun a _ => pow_pos
    (lt_of_lt_of_le zero_lt_one (by exact_mod_cast (allocatedGridAxisScale_bounds B U b S a).1)) _)

theorem allocatedGridLongJetScale_product :
    allocatedGridJetScale B U b S (O := O) * longScale =
      ∏ j, (∏ i, (basisAxisScale (b j) i : ℝ)) ^ Fintype.card (O j) := by
  let f : LayerSamplerAxis I n → ℝ := fun a =>
    match a with
    | ⟨_, .inl _⟩ => 1
    | ⟨j, .inr i⟩ => (basisAxisScale (b j) i : ℝ) ^ Fintype.card (O j)
  have hg : (∏ a : {a // grid a}, f a.val) = allocatedGridJetScale B U b S (O := O) := by
    apply Finset.prod_congr rfl
    intro a _
    rcases a with ⟨⟨j, i | i⟩, ha⟩
    · exact False.elim ha
    · rfl
  have hl : (∏ a : {a // ¬grid a}, f a.val) = longScale := by
    apply Finset.prod_congr rfl
    intro a _
    rcases a with ⟨⟨j, i | i⟩, ha⟩ <;> rfl
  rw [← hg, ← hl, Fintype.prod_subtype_mul_prod_subtype]
  change (∏ a : Σ j, I j ⊕ Fin (n j), f a) = _
  rw [Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro j _
  rw [Fintype.prod_sum_type]
  simp only [f, Finset.prod_const_one, one_mul, Finset.prod_pow]

theorem allocatedGridLongJetScale_covolume :
    (allocatedGridJetScale B U b S (O := O) * longScale * coveredJetArrayScale (O := O) U)⁻¹ =
      ∏ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ^ Fintype.card (O j) := by
  rw [allocatedGridLongJetScale_product, coveredJetArrayScale, ← Finset.prod_mul_distrib,
    ← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [← mul_pow, ← inv_pow, mul_inv_rev, inv_inv, mixedDensityCovolumeRatio, div_eq_mul_inv]

variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {α : Type*} [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable (rows : ∀ j, O j → Finset α)
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (Q : Fin m → Type*) [∀ j, Fintype (Q j)] (d : ℕ) [NeZero d]

theorem allocatedCoefficientError_interpolation (η : ℝ)
    (z : ∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ))
    (r : ∀ j, O j → Q j → ZMod d) :
    allocatedCoveredFixedFactor B U b hR hσ S x u v rows Q d z r * (η / longScale) =
      η * coefficientDeckJetDensity
        (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u v))
        (allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u v)) rows d r *
      (∏ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ^ Fintype.card (O j)) *
      allocatedGridJetInterpolation B U b S hR hσ x u v rows
        (allocatedGridNormalizedRows B U b S (fun a => coefficientJetAxisEquiv O I n z a.val)) := by
  rw [allocatedGridJetInterpolation_grid, ← allocatedGridLongJetScale_covolume B U b S]
  change (_ * _ / coveredJetArrayScale (O := O) U) * (η / longScale) =
    η * _ * (allocatedGridJetScale B U b S (O := O) * longScale * coveredJetArrayScale (O := O) U)⁻¹ *
      (allocatedGridJetScale B U b S (O := O) * _)
  have hg := (allocatedGridJetScale_pos B U b S (O := O)).ne'
  have hl : longScale ≠ 0 := (Finset.prod_pos
    (fun a _ => allocatedLongJetOutputScale_pos B U b S (O := O) a)).ne'
  have hc := (coveredJetArrayScale_pos (O := O) U).ne'
  field_simp

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedOneCubeCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]

local notation "jets" => (fun j : Fin m => BoundedBooleanJet α ((j : ℕ) + 1))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "hLayer" => layerSamplerDegree I n

noncomputable def allocatedIdealSiteCoordinates
    (z : AllocatedLongJetRows B U b S jets) : Finset α → LayerSamplerAxis I n → ℝ :=
  realSitesFromBoundedJets (fun a : LayerSamplerAxis I n => (a.1 : ℕ) + 1) (fun q =>
    if ha : ¬grid q.1 then
      allocatedLongJetRealCoordinates B U b S z ⟨⟨q.1, ha⟩, q.2⟩ / R q.1.1
    else 0)

theorem allocatedIdealSiteCoordinates_jet
    (z : AllocatedLongJetRows B U b S jets) (a : {a // ¬grid a}) (r : jets a.val.1) :
    booleanCoefficient (fun s => allocatedIdealSiteCoordinates B U b S z s a.val) r.val =
      allocatedLongJetRealCoordinates B U b S z ⟨a, r⟩ / R a.val.1 := by
  unfold allocatedIdealSiteCoordinates realSitesFromBoundedJets
  rw [realBoundedSiteReconstruction_coefficient]
  simp only [dite_eq_left a.property]

theorem allocatedIdealSiteCoordinates_physical_jets (hR : ∀ j, 0 < R j)
    (z : AllocatedLongJetRows B U b S jets) :
    booleanSiteJets (fun a : {a // ¬grid a} =>
      (Subtype.val : jets a.val.1 → Finset α))
      (fun s a => R a.val.1 * allocatedIdealSiteCoordinates B U b S z s a.val) =
      allocatedLongJetRealCoordinates B U b S z := by
  funext q
  change booleanCoefficient (fun s => R q.1.val.1 * allocatedIdealSiteCoordinates B U b S z s q.1.val)
    q.2.val = _
  rw [booleanCoefficient_const_mul, allocatedIdealSiteCoordinates_jet]
  field_simp [(hR q.1.val.1).ne']

theorem allocatedIdealSiteCoordinates_density (hR : ∀ j, 0 < R j)
    (δ : ℝ≥0) (z : AllocatedLongJetRows B U b S jets) :
    (∏ q : (Σ a : {a // ¬grid a}, jets a.val.1), R q.1.val.1) *
      physicalActiveProfileIdeal (G := G) (B := B) (G × Option α) hLayer grid
        (fun a => (Subtype.val : jets a.val.1 → Finset α))
        (fun a => R a.1) (fun a => hR a.1) δ (allocatedLongJetRealCoordinates B U b S z) =
      activeAveragedProfileIdeal (G := G) (B := B) (G × Option α) hLayer grid
        (fun a => (Subtype.val : jets a.val.1 → Finset α)) δ
        (booleanSiteJets (fun a : {a // ¬grid a} => (Subtype.val : jets a.val.1 → Finset α))
          (fun s a => allocatedIdealSiteCoordinates B U b S z s a.val)) := by
  have h := physicalActiveProfileIdeal_normalized_sites (G := G) (Z := G × Option α) (B := B)
    (O := fun a : LayerSamplerAxis I n => jets a.1)
    hLayer grid (fun a => (Subtype.val : jets a.val.1 → Finset α))
    (fun a => R a.1) (fun a => hR a.1) δ (allocatedIdealSiteCoordinates B U b S z)
  rw [allocatedIdealSiteCoordinates_physical_jets B U b S hR z] at h
  exact h

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]

local notation "jets" => (fun j : Fin m => BoundedBooleanJet α ((j : ℕ) + 1))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "hLayer" => layerSamplerDegree I n

theorem allocatedIdealSiteCoordinates_bound_of_ne_zero
    (hR : ∀ j, 0 < R j) (δ : ℝ≥0) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (z : AllocatedLongJetRows B U b S jets)
    (hne : physicalActiveProfileIdeal (G := G) (B := B) (G × Option α) hLayer grid
      (fun a => (Subtype.val : jets a.val.1 → Finset α))
      (fun a => R a.1) (fun a => hR a.1) δ (allocatedLongJetRealCoordinates B U b S z) ≠ 0)
    (s : Finset α) (a : LayerSamplerAxis I n) :
    |allocatedIdealSiteCoordinates B U b S z s a| ≤
      (2 : ℝ) ^ Fintype.card α * (partitionedIdealRadius α m + 1) := by
  let v : (Σ a : {a // ¬grid a}, jets a.val.1) → ℝ :=
    fun q => allocatedLongJetRealCoordinates B U b S z q / R q.1.val.1
  have hactive : activeAveragedProfileIdeal (G := G) (B := B) (G × Option α) hLayer grid
      (fun a => (Subtype.val : jets a.val.1 → Finset α)) δ v ≠ 0 := by
    intro hz
    apply hne
    rw [physicalActiveProfileIdeal_eq]
    change _ * activeAveragedProfileIdeal (G := G) (B := B) (G × Option α) hLayer grid
      (fun a => (Subtype.val : jets a.val.1 → Finset α)) δ v = 0
    rw [hz, mul_zero]
  have hv : ‖v‖ ≤ partitionedIdealRadius α m + 1 := by
    apply le_of_not_gt
    intro hv
    exact hactive (activeAveragedProfileIdeal_zero_outside (G × Option α) hLayer grid
      (fun a => (Subtype.val : jets a.val.1 → Finset α))
      (fun a => Nat.succ_le_of_lt a.1.isLt) δ hδ hδ1 v hv)
  have hrad : 0 ≤ partitionedIdealRadius α m + 1 := by
    have h := partitionedIdealRadius_nonneg α m
    linarith
  unfold allocatedIdealSiteCoordinates
  apply realSitesFromBoundedJets_bound (fun a : LayerSamplerAxis I n => (a.1 : ℕ) + 1) _ hrad
  intro q
  split_ifs with ha
  · simpa only [abs_zero] using hrad
  · have hcoord : |v ⟨⟨q.1, ha⟩, q.2⟩| ≤ ‖v‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm v ⟨⟨q.1, ha⟩, q.2⟩
    exact hcoord.trans hv

theorem allocatedIdealSiteCoordinates_zero_outside
    (hR : ∀ j, 0 < R j) (δ : ℝ≥0) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (z : AllocatedLongJetRows B U b S jets) (s : Finset α) (a : LayerSamplerAxis I n)
    (hlarge : (2 : ℝ) ^ Fintype.card α * (partitionedIdealRadius α m + 1) <
      |allocatedIdealSiteCoordinates B U b S z s a|) :
    physicalActiveProfileIdeal (G := G) (B := B) (G × Option α) hLayer grid
      (fun a => (Subtype.val : jets a.val.1 → Finset α))
      (fun a => R a.1) (fun a => hR a.1) δ (allocatedLongJetRealCoordinates B U b S z) = 0 := by
  by_contra hne
  exact (not_lt_of_ge (allocatedIdealSiteCoordinates_bound_of_ne_zero B U b S hR δ hδ hδ1 z hne s a)) hlarge

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin 1) (Fin.val j + 1))
local notation "Jet" => (Σ _a : {a // ¬grid a}, Finset (Fin 1))

noncomputable def allocatedOneCubeFullLongJets (z : AllocatedLongJetRows B U basis S jets) : Jet → ℝ :=
  fun q => allocatedLongJetRealCoordinates B U basis S z
    ⟨q.1, oneCubeBoundedJetEquiv (q.1.val.1.val + 1) (Nat.le_add_left 1 _) q.2⟩

theorem allocatedOneCubeNormalizedSites_eq (z : AllocatedLongJetRows B U basis S jets) :
    oneCubeNormalizedSites grid (fun a => R a.1) (allocatedOneCubeFullLongJets B U basis S z) =
      allocatedIdealSiteCoordinates B U basis S z := by
  exact oneCubeNormalizedSites_bounded_coordinates grid (fun a => R a.1)
    (fun a : LayerSamplerAxis I n => a.1.val + 1) (fun a => Nat.le_add_left 1 _)
    (allocatedLongJetRealCoordinates B U basis S z)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AllocatedErrorAmbientKernel
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {α : Type*} [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable (rows : ∀ j, O j → Finset α)

noncomputable def allocatedErrorAmbientKernel (η A : ℝ≥0) (z : JetAmbientIndex O J → ℝ) : ℝ :=
  (η : ℝ) * A *
    (∏ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ^ Fintype.card (O j)) *
    (smallBoxCutoff z * allocatedGridJetInterpolation B U b S hR hσ x u v rows
      (allocatedGridAmbientCoordinates B U b S o z))

theorem allocatedErrorAmbientKernel_support (η A : ℝ≥0) (z : JetAmbientIndex O J → ℝ)
    (hz : allocatedErrorAmbientKernel B U b S o hR hσ x u v rows η A z ≠ 0) :
    ∀ i, |z i| < 1 / 2 := by
  apply smallBoxCutoff_support z
  intro he
  exact hz (by simp only [allocatedErrorAmbientKernel, he, zero_mul, mul_zero])

theorem allocatedErrorAmbientKernel_quarter (η A : ℝ≥0)
    (z : ∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ))
    (hz : ∀ i, |mixedJetAmbientPoint U b o z i| ≤ 1 / 4) :
    allocatedErrorAmbientKernel B U b S o hR hσ x u v rows η A (mixedJetAmbientPoint U b o z) =
      (η : ℝ) * A *
      (∏ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ^ Fintype.card (O j)) *
      allocatedGridJetInterpolation B U b S hR hσ x u v rows
        (allocatedGridNormalizedRows B U b S (fun a => coefficientJetAxisEquiv O I n z a.val)) := by
  rw [allocatedErrorAmbientKernel, smallBoxCutoff_one _ hz, one_mul,
    allocatedGridAmbientCoordinates_point]

theorem allocatedErrorAmbientKernel_bounds (η A : ℝ≥0) (C V : Fin m → ℝ≥0)
    (hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j) :
    let K : ℝ≥0 := (S.value : ℝ≥0) ^ (layerTailDegree m + 1)
    let D := Fintype.card (Σ a : LayerSamplerAxis I n, O a.1)
    let N := Fintype.card {a // allocatedGridAxis (I := I) U b S.value a}
    let M : ℝ≥0 := (K ^ D) ^ N
    let L : ℝ≥0 := N * (D * (2 * K ^ 2) * K ^ D) * M
    let W : ℝ≥0 := η * A * ∏ j, V j ^ Fintype.card (O j)
    (∀ z, 0 ≤ allocatedErrorAmbientKernel B U b S o hR hσ x u v rows η A z ∧
      allocatedErrorAmbientKernel B U b S o hR hσ x u v rows η A z ≤ W * M) ∧
    LipschitzWith (W * (L * (∑ j, C j * Fintype.card (J j)) + M * 8))
      (allocatedErrorAmbientKernel B U b S o hR hσ x u v rows η A) := by
  intro K D N M L W
  let F := allocatedGridJetInterpolation B U b S hR hσ x u v rows
  let c : ℝ := (η : ℝ) * A *
    ∏ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ^ Fintype.card (O j)
  have hc0 : 0 ≤ c := mul_nonneg (mul_nonneg η.coe_nonneg A.coe_nonneg)
    (Finset.prod_nonneg (fun j _ => pow_nonneg (hV j).1 _))
  have hc : c ≤ W := by
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg η.coe_nonneg A.coe_nonneg)
    exact_mod_cast Finset.prod_le_prod₀ (fun j _ => pow_nonneg (hV j).1 _)
      (fun j _ => pow_le_pow_left₀ (hV j).1 (hV j).2 _)
  have hf := allocatedGridJetInterpolation_uniform_bounds B U b S hR hσ x u v rows
  have hf0 (z) : 0 ≤ F z := (hf.1 z).1
  have hfcap (z) : |F z| ≤ (M : ℝ) := by
    rw [abs_of_nonneg (hf0 z)]
    simpa only [M, K, D, N, NNReal.coe_pow] using (hf.1 z).2
  have hfl : LipschitzWith (L * (∑ j, C j * Fintype.card (J j)))
      (fun z => F (allocatedGridAmbientCoordinates B U b S o z)) :=
    hf.2.comp (allocatedGridAmbientCoordinates_lipschitz B U b S o C hC)
  have hcut := smallBoxCutoff_mul_lipschitz _ hfl
    (fun z => hfcap (allocatedGridAmbientCoordinates B U b S o z))
  have hcut0 (z : JetAmbientIndex O J → ℝ) :
      0 ≤ smallBoxCutoff z * F (allocatedGridAmbientCoordinates B U b S o z) :=
    mul_nonneg (smallBoxCutoff_range z).1 (hf0 _)
  have hcutcap (z : JetAmbientIndex O J → ℝ) :
      |smallBoxCutoff z * F (allocatedGridAmbientCoordinates B U b S o z)| ≤ (M : ℝ) := by
    rw [abs_of_nonneg (hcut0 z)]
    exact (mul_le_mul_of_nonneg_right (smallBoxCutoff_range z).2 (hf0 _)).trans
      (by simpa only [one_mul, abs_of_nonneg (hf0 _)] using hfcap (allocatedGridAmbientCoordinates B U b S o z))
  refine ⟨fun z => ⟨mul_nonneg hc0 (hcut0 z), ?_⟩, ?_⟩
  · change c * (smallBoxCutoff z * F (allocatedGridAmbientCoordinates B U b S o z)) ≤
      (W : ℝ) * (M : ℝ)
    exact mul_le_mul hc ((le_abs_self _).trans (hcutcap z)) (hcut0 z) W.coe_nonneg
  · have h := lipschitz_real_mul_of_bounds (Bf := W) (Bg := M) (fun _ => c)
      (fun z => smallBoxCutoff z * F (allocatedGridAmbientCoordinates B U b S o z))
      (LipschitzWith.const c) hcut (fun _ => by rwa [abs_of_nonneg hc0]) hcutcap
    apply LipschitzWith.of_dist_le_mul
    intro z w
    change dist (c * (smallBoxCutoff z * F (allocatedGridAmbientCoordinates B U b S o z)))
      (c * (smallBoxCutoff w * F (allocatedGridAmbientCoordinates B U b S o w))) ≤ _
    have hh := h.dist_le_mul z w
    simpa only [mul_zero, add_zero] using hh

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedIdealSiteReconstruction
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "jets" => (fun j : Fin m => BoundedBooleanJet α ((j : ℕ) + 1))

noncomputable def allocatedNormalizedMixedSiteValue
    (w : ∀ j : Fin m, (I j → ℝ) × (Fin (n j) → ℤ)) : LayerSamplerAxis I n → ℝ
  | ⟨j, .inl i⟩ => if grid ⟨j, .inl i⟩ then 0 else (w j).1 i / R j
  | ⟨j, .inr i⟩ => if grid ⟨j, .inr i⟩ then 0 else ((w j).2 i : ℝ) / (basisAxisScale (b j) i : ℝ) / R j

theorem allocatedIdealSiteCoordinates_mixed_value
    (z : ∀ j : Fin m, (I j → jets j → ℝ) × (Fin (n j) → jets j → ℤ))
    (s : Finset α) :
    allocatedIdealSiteCoordinates B U b S ((coefficientJetAxisSplit jets I n grid z).2) s =
      allocatedNormalizedMixedSiteValue B U b S (mixedBooleanSiteValue z s) := by
  funext a
  rcases a with ⟨j, i | i⟩
  · change realBoundedSiteReconstruction (j.val + 1)
      (fun r => if _h : ¬grid ⟨j, Sum.inl i⟩ then (z j).1 i r / R j else 0) s =
      (if grid ⟨j, Sum.inl i⟩ then 0 else (mixedBooleanSiteValue z s j).1 i / R j)
    by_cases hg : grid ⟨j, Sum.inl i⟩
    · simp only [hg, not_true_eq_false, dite_false, ite_true, realBoundedSiteReconstruction,
        zero_mul, Finset.sum_const_zero]
    · simp only [hg, not_false_eq_true, dite_true, ite_false,
        realBoundedSiteReconstruction_div, mixedBooleanSiteValue_real]
  · change realBoundedSiteReconstruction (j.val + 1)
      (fun r => if _h : ¬grid ⟨j, Sum.inr i⟩ then
        ((z j).2 i r : ℝ) / (basisAxisScale (b j) i : ℝ) / R j else 0) s =
      (if grid ⟨j, Sum.inr i⟩ then 0 else
        ((mixedBooleanSiteValue z s j).2 i : ℝ) / (basisAxisScale (b j) i : ℝ) / R j)
    by_cases hg : grid ⟨j, Sum.inr i⟩
    · simp only [hg, not_true_eq_false, dite_false, ite_true, realBoundedSiteReconstruction,
        zero_mul, Finset.sum_const_zero]
    · simp only [hg, not_false_eq_true, dite_true, ite_false,
        realBoundedSiteReconstruction_div, mixedBooleanSiteValue_integer]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PhysicalJetCoverCancellation
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]

theorem allocatedLongJetOutputScale_one_le
    (a : {a // ¬allocatedGridAxis (I := I) U b S.value a}) :
    1 ≤ allocatedLongJetOutputScale B U b S (O := O) a := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact le_rfl
  · apply one_le_pow₀
    exact_mod_cast Nat.succ_le_of_lt (basisAxisScale_pos (b j) i)

noncomputable def coefficientErrorCap (Q : Fin m → Type*) [∀ j, Fintype (Q j)]
    (period : ℕ) : ℝ := coefficientDeckPeriodCap O Q period / coveredJetArrayScale (O := O) U

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

theorem coefficientErrorCap_nonneg (Q : Fin m → Type*) [∀ j, Fintype (Q j)] (period : ℕ) :
    0 ≤ coefficientErrorCap (O := O) U Q period :=
  div_nonneg (coefficientDeckPeriodCap_nonneg O Q period) (coveredJetArrayScale_pos U).le

variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {α : Type*} [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S))
variable (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a) (allocatedPrincipalSides B U b S))
variable (rows : ∀ j, O j → Finset α)
variable (Q : Fin m → Type*) [∀ j, Fintype (Q j)] (d period : ℕ) [NeZero d] [NeZero period]
variable (hperiod : ∀ j, integerScalarLattice (O j) (period : ℤ) ≤
  (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)

include hperiod

theorem allocatedCoveredFixedFactor_bound
    (z : ∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ))
    (r : ∀ j, O j → Q j → ZMod d) :
    allocatedCoveredFixedFactor B U b hR hσ S x u v rows Q d z r ≤
      coefficientErrorCap (O := O) U Q period := by
  have hp (j : Fin m) : integerScalarLattice (O j) (period : ℤ) ≤
      (boundedCoefficientJetMatrix (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x
        (principalAxisJoin (allocatedGridAxis (I := I) U b S.value) u v))
        (allocatedPhysicalCubeDirections B U b S x
          (principalAxisJoin (allocatedGridAxis (I := I) U b S.value) u v))
        (j.val + 1) (rows j)).mulVecLin.range := by
    rw [← allocatedPartitionedJetMatrix_eq_physical B U b S x u v rows j]
    exact (hperiod j).trans (allocatedPartitionedJetMatrix_kernel_range_le B U b S x u v rows j)
  have hd := coefficientDeckJetDensity_period_bound _ _ rows d period hp r
  unfold allocatedCoveredFixedFactor coefficientErrorCap
  apply div_le_div_of_nonneg_right _ (coveredJetArrayScale_pos U).le
  calc
    _ ≤ coefficientDeckJetDensity _ _ rows d r := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (allocatedGridJetDensity_mem_Icc B U b hR hσ S x u v rows _).2
        (coefficientDeckJetDensity_nonneg _ _ rows d r)
    _ ≤ _ := hd

theorem allocatedRestrictedCoefficientError_bound
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    {η : ℝ} (hη : 0 ≤ η) (y : EuclideanJetLayers U O) :
    restrictedChartDensity (mixedCoveredJetChart U o b hb bW d)
      (mixedCoveredJetRegion (O := O) (E := Q) U o b d (fun j _ => standardLatticeClosedQuarterBox (J j)))
      1 (fun z : MixedCoveredJetSource I O Q n d =>
        allocatedCoveredFixedFactor B U b hR hσ S x u v rows Q d z.1 z.2 *
          (η / (∏ a, allocatedLongJetOutputScale B U b S (O := O) a))) y ≤
      η * coefficientErrorCap (O := O) U Q period := by
  have hscale : 1 ≤ ∏ a, allocatedLongJetOutputScale B U b S (O := O) a :=
    Finset.one_le_prod₀ (fun a _ => allocatedLongJetOutputScale_one_le B U b S a)
  have hscale0 : 0 < ∏ a, allocatedLongJetOutputScale B U b S (O := O) a :=
    lt_of_lt_of_le zero_lt_one hscale
  have hfrac : η / (∏ a, allocatedLongJetOutputScale B U b S (O := O) a) ≤ η :=
    (div_le_iff₀ hscale0).mpr (by nlinarith)
  apply restrictedChartDensity_bound _ _
    (mixedCoveredJetChart_injOn U o b hb bW d _
      (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))) _
    (mul_nonneg hη (coefficientErrorCap_nonneg U Q period)) _ y
  intro z _
  have h := mul_le_mul
    (allocatedCoveredFixedFactor_bound B U b S hR hσ x u v rows Q d period hperiod z.1 z.2)
    hfrac (div_nonneg hη hscale0.le) (coefficientErrorCap_nonneg U Q period)
  simpa only [mul_comm] using h

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory
open scoped BigOperators Classical Matrix

noncomputable def coefficientTailSpatialFactor {α G : Type*} [Fintype α] [Fintype G]
    (X : Type*) [Fintype X] (selection : α ↪ G) (M period : ℕ) (W L : ℝ) : ℝ :=
  ((period : ℝ) ^ Fintype.card (Unit ⊕ α) * anisotropicSpatialDensityCap selection (1 / (M : ℝ))) ^
      Fintype.card X *
    (9 ^ Fintype.card (X × (Unit ⊕ α)) * (((1 + W) / L) ^ Fintype.card α) ^ Fintype.card X)

theorem coefficientTailSpatialFactor_bound {α G : Type*} [Fintype α] [Fintype G]
    (X : Type*) [Fintype X] (selection : α ↪ G) (M period : ℕ)
    {W L D : ℝ} (hW : 0 ≤ W) (hL : 1 ≤ L) (hWL : W ≤ D * L) :
    coefficientTailSpatialFactor X selection M period W L ≤
      coefficientTailSpatialFactor X selection M period D 1 := by
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hratio : (1 + W) / L ≤ 1 + D := (div_le_iff₀ hL0).mpr (by nlinarith)
  have hC := anisotropicSpatialDensityCap_nonneg selection (by positivity : 0 ≤ 1 / (M : ℝ))
  unfold coefficientTailSpatialFactor
  simp only [div_one]
  gcongr

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S))
variable (v₀ : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a) (allocatedPrincipalSides B U b S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]
variable (rows : ∀ j, O j → Finset α)
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

theorem allocatedReferenceCoefficientTail_bound
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d period : ℕ) [NeZero d] [NeZero period]
    (hperiod : ∀ j, integerScalarLattice (O j) (period : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    {M : ℕ} (hM : 0 < M) (selection : α ↪ G)
    (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
    (hspatial : integerScalarLattice (Unit ⊕ α) (period : ℤ) ≤
      pivotFullImage (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ))
        (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection))
    {X : Type*} [Fintype X] (H T : X → ℝ) (hH : ∀ t, 1 ≤ H t) (hT : ∀ t, 0 < T t)
    {W : ℝ} (hW : 0 ≤ W) (hscale : ∀ t, H t = (1 + W) * T t)
    (hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
    (stride : X → ℕ) (base : X → ℤ)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
    (V : Option (LayerSamplerVariables G I n B) × X → ℝ) (hV : ∀ z, 0 < V z)
    (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells V z)
    (point : (X → (Unit ⊕ α) → ℤ) → EuclideanJetLayers U O)
    (test : (X → (Unit ⊕ α) → ℤ) → ℂ) (htest : ∀ w, ‖test w‖ ≤ 1)
    {η mesh : ℝ} (hη : 0 ≤ η) (hmesh : 0 < mesh) :
    let y₀ := principalAxisJoin (allocatedGridAxis (I := I) U b S.value) u v₀
    let ker := fun g => (0 : ℤ) + (x g none : ℤ)
    let hp := goodScalarKernelTuple_spatial_det_ne_zero selection x ker
      (one_div_pos.mpr (Nat.cast_pos.mpr hM)) hx
    let f := canonicalSpatialSiteDensity selection ker (scalarCubeDifferenceMatrix x) hp W S.value
      hW (Nat.cast_pos.mpr S.positive)
    let ψ := fun w : X → (Unit ⊕ α) → ℤ => ∏ t,
      spatialSiteApprox (selectedSpatialPivot ker (scalarCubeDifferenceMatrix x) selection)
        (Matrix.fromCols (selectedSpatialFreeColumns ker (scalarCubeDifferenceMatrix x) selection)
          (liftResidueMatrix (integerResidueMatrix (principalSpatialColumns (fun _ => (0 : ℤ)) id y₀) period)))
        period f (H t) 4 mesh (w t)
    let A := ∏ t, ∏ i, physicalSpatialOutputScale α (H t) (T t) S.value i
    let window := spatialWindow H 4
    let F := fun a : cells => physicalResidueReconstruction (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y₀)
      (allocatedPhysicalCubeDirections B U b S x y₀) base (boundedColumnResidueRepresentative stride a.val) stride
    let error := restrictedChartDensity (mixedCoveredJetChart U o b hb bW d)
      (mixedCoveredJetRegion (O := O) (E := Q) U o b d (fun j _ => standardLatticeClosedQuarterBox (J j)))
      1 (fun z : MixedCoveredJetSource I O Q n d =>
        allocatedCoveredFixedFactor B U b hR hσ S x u v₀ rows Q d z.1 z.2 *
          (η / (∏ a, allocatedLongJetOutputScale B U b S (O := O) a)))
    (∑ t : cells × window,
      ‖(selectedResidueCellWeight stride cells V t.1 : ℂ) * (ψ t.2.val / (A : ℂ)) *
        test (F t.1 t.2.val)‖ * error (point (F t.1 t.2.val))) ≤
      η * coefficientErrorCap (O := O) U Q period * coefficientTailSpatialFactor X selection M period W S.value := by
  intro y₀ ker hp f ψ A window F error
  have hHpos (t) : 0 < H t := lt_of_lt_of_le zero_lt_one (hH t)
  have hκ : 0 < 1 / (M : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hM)
  have hC := anisotropicSpatialDensityCap_nonneg selection hκ.le
  have hroot (g : G) : |(ker g : ℝ)| ≤ 1 + W := by
    have h := (allocatedPhysicalCube_root_budget B U b S (fun _ => 0) x y₀ (.inl g)).trans hbudget
    change |(ker g : ℝ)| ≤ W at h
    linarith
  have hD (i : α) (g : G) : |(scalarCubeDifferenceMatrix x i g : ℝ)| ≤ S.value :=
    allocatedPhysicalCube_directions_bound B U b S x y₀ i (.inl g)
  have hminor : 1 / (M : ℝ) ≤
      |(Matrix.of (fun i j => (scalarCubeDifferenceMatrix x i (selection j) : ℝ) / (S.value : ℝ))).det| := by
    change 1 / (M : ℝ) ≤ |(normalizedScalarCubePivot selection x).det|
    rw [normalizedScalarCubePivot_det]
    exact hx.1.le
  have hf := (canonicalSpatialSiteDensity_bounds selection ker (scalarCubeDifferenceMatrix x) hp
    hW (Nat.cast_pos.mpr S.positive) (by exact_mod_cast S.positive) hκ hroot hD hminor).1
  have hψ (w) (hw : w ∈ window) : ‖ψ w‖ ≤
      ((period : ℝ) ^ Fintype.card (Unit ⊕ α) * anisotropicSpatialDensityCap selection (1 / (M : ℝ))) ^ Fintype.card X := by
    apply residueSpatialSite_norm_le _ _ period hspatial (fun _ => f) H (by norm_num) hmesh hC
      (fun _ => hf) (fun _ => integerResidueMatrix (principalSpatialColumns (fun _ => (0 : ℤ)) id y₀) period) w
    exact (mem_spatialWindow_scaled_iff H hHpos 4 w).mp hw
  have hA : 0 < A := Finset.prod_pos (fun t _ => Finset.prod_pos (fun i _ =>
    physicalSpatialOutputScale_pos α (hHpos t) (hT t) (Nat.cast_pos.mpr S.positive) i))
  have hcard := spatialWindow_card_anisotropic (α := α) H T hH (by norm_num : (0 : ℝ) ≤ 4)
    (Nat.cast_ne_zero.mpr S.positive.ne') hscale
  norm_num only [show 2 * (4 : ℝ) + 1 = 9 by norm_num] at hcard
  have he (a : cells) (w) : error (point (F a w)) ≤ η * coefficientErrorCap (O := O) U Q period :=
    allocatedRestrictedCoefficientError_bound B U b S hR hσ x u v₀ rows Q d period hperiod hb o bW hη _
  have h := selectedResidue_coefficient_tail stride cells V hV hmass window ψ
    (fun a w => test (F a w)) (fun a w => error (point (F a w))) hA (by positivity)
    (mul_nonneg hη (coefficientErrorCap_nonneg U Q period)) hψ (fun a w => htest (F a w)) he hcard
  convert h using 1
  unfold coefficientTailSpatialFactor
  ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]

noncomputable def allocatedErrorKernelCap (η A : ℝ≥0) (V : Fin m → ℝ≥0) : ℝ≥0 :=
  let K : ℝ≥0 := (S.value : ℝ≥0) ^ (layerTailDegree m + 1)
  let D := Fintype.card (Σ a : LayerSamplerAxis I n, O a.1)
  let N := Fintype.card {a // allocatedGridAxis (I := I) U b S.value a}
  (η * A * ∏ j, V j ^ Fintype.card (O j)) * ((K ^ D) ^ N)

noncomputable def allocatedErrorKernelLip (η A : ℝ≥0) (C V : Fin m → ℝ≥0) : ℝ≥0 :=
  let K : ℝ≥0 := (S.value : ℝ≥0) ^ (layerTailDegree m + 1)
  let D := Fintype.card (Σ a : LayerSamplerAxis I n, O a.1)
  let N := Fintype.card {a // allocatedGridAxis (I := I) U b S.value a}
  let M := (K ^ D) ^ N
  (η * A * ∏ j, V j ^ Fintype.card (O j)) *
    ((N * (D * (2 * K ^ 2) * K ^ D) * M) * (∑ j, C j * Fintype.card (J j)) + M * 8)

variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {α : Type*} [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable (rows : ∀ j, O j → Finset α)

noncomputable def allocatedErrorTorusKernel (η A : ℝ≥0) : (JetAmbientIndex O J → UnitAddCircle) → ℝ :=
  smallBoxTorusKernel (allocatedErrorAmbientKernel B U b S o hR hσ x u v rows η A)

noncomputable def allocatedCoefficientErrorMajorant (η A : ℝ≥0) (d : ℕ)
    (y : EuclideanJetLayers U O) : ℝ :=
  allocatedErrorTorusKernel B U b S o hR hσ x u v rows η A (coveredJetAmbientTorus U d y)

theorem allocatedErrorTorusKernel_bounds (η A : ℝ≥0) (C V : Fin m → ℝ≥0)
    (hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j) :
    (∀ z, 0 ≤ allocatedErrorTorusKernel B U b S o hR hσ x u v rows η A z ∧
      allocatedErrorTorusKernel B U b S o hR hσ x u v rows η A z ≤
        allocatedErrorKernelCap B U b S (O := O) η A V) ∧
    LipschitzWith (allocatedErrorKernelLip B U b S (O := O) η A C V)
      (allocatedErrorTorusKernel B U b S o hR hσ x u v rows η A) := by
  have h := allocatedErrorAmbientKernel_bounds B U b S o hR hσ x u v rows η A C V hC hV
  exact ⟨smallBoxTorusKernel_range _ (NNReal.coe_nonneg _) h.1
      (allocatedErrorAmbientKernel_support B U b S o hR hσ x u v rows η A),
    smallBoxTorusKernel_lipschitz _ h.2 (fun z => (h.1 z).1)
      (allocatedErrorAmbientKernel_support B U b S o hR hσ x u v rows η A)⟩

theorem allocatedCoefficientErrorMajorant_continuous (η A : ℝ≥0) (d : ℕ) (C V : Fin m → ℝ≥0)
    (hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j) :
    Continuous (allocatedCoefficientErrorMajorant B U b S o hR hσ x u v rows η A d) :=
  (allocatedErrorTorusKernel_bounds B U b S o hR hσ x u v rows η A C V hC hV).2.continuous.comp
    (coveredJetAmbientTorus_continuous U d)

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

theorem allocatedCoefficientError_le_majorant
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d period : ℕ) [NeZero d] [NeZero period]
    (hperiod : ∀ j, integerScalarLattice (O j) (period : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (η : ℝ≥0) (C V : Fin m → ℝ≥0)
    (hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (y : EuclideanJetLayers U O) :
    restrictedChartDensity (mixedCoveredJetChart U o b hb bW d)
      (mixedCoveredJetRegion (O := O) (E := Q) U o b d (fun j _ => standardLatticeClosedQuarterBox (J j)))
      1 (fun z : MixedCoveredJetSource I O Q n d =>
        allocatedCoveredFixedFactor B U b hR hσ S x u v rows Q d z.1 z.2 *
          ((η : ℝ) / (∏ a, allocatedLongJetOutputScale B U b S (O := O) a))) y ≤
      allocatedCoefficientErrorMajorant B U b S o hR hσ x u v rows η
        (Real.toNNReal (coefficientDeckPeriodCap O Q period)) d y := by
  let chart := mixedCoveredJetChart (O := O) U o b hb bW d
  let region := mixedCoveredJetRegion (O := O) (E := Q) U o b d
    (fun j _ => standardLatticeClosedQuarterBox (J j))
  let A := Real.toNNReal (coefficientDeckPeriodCap O Q period)
  by_cases hy : y ∈ chart '' region
  · obtain ⟨z, hz, rfl⟩ := hy
    have hquarter : ∀ a, |mixedJetAmbientPoint U b o z.1 a| ≤ 1 / 4 := by
      intro a
      exact (hz a.1 (Set.mem_univ _) a.2.1 (Set.mem_univ _)).1 a.2.2
    rw [restrictedChartDensity_apply chart region 1 _
      (mixedCoveredJetChart_injOn U o b hb bW d _
        (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))) hz, one_mul]
    change _ ≤ allocatedErrorTorusKernel B U b S o hR hσ x u v rows η A
      (coveredJetAmbientTorus U d (mixedCoveredJetChart U o b hb bW d z))
    rw [coveredJetAmbientTorus_chart, allocatedErrorTorusKernel,
      smallBoxTorusKernel_local _ (allocatedErrorAmbientKernel_support B U b S o hR hσ x u v rows η A)
        _ (fun a => lt_of_le_of_lt (hquarter a) (by norm_num)),
      allocatedErrorAmbientKernel_quarter _ _ _ _ _ _ _ _ _ _ _ η A z.1 hquarter,
      allocatedCoefficientError_interpolation]
    have hp (j) : integerScalarLattice (O j) (period : ℤ) ≤
        (boundedCoefficientJetMatrix
          (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin (allocatedGridAxis (I := I) U b S.value) u v))
          (allocatedPhysicalCubeDirections B U b S x (principalAxisJoin (allocatedGridAxis (I := I) U b S.value) u v))
          (j.val + 1) (rows j)).mulVecLin.range := by
      rw [← allocatedPartitionedJetMatrix_eq_physical B U b S x u v rows j]
      exact (hperiod j).trans (allocatedPartitionedJetMatrix_kernel_range_le B U b S x u v rows j)
    have hd := coefficientDeckJetDensity_period_bound _ _ rows d period hp z.2
    have hA : coefficientDeckPeriodCap O Q period = (A : ℝ) :=
      (Real.coe_toNNReal _ (coefficientDeckPeriodCap_nonneg O Q period)).symm
    rw [hA] at hd
    apply mul_le_mul_of_nonneg_right _
      ((allocatedGridJetInterpolation_uniform_bounds B U b S hR hσ x u v rows).1 _).1
    apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg (fun j _ => pow_nonneg (hV j).1 _))
    exact mul_le_mul_of_nonneg_left hd η.coe_nonneg
  · rw [restrictedChartDensity_zero chart region 1 _ hy]
    exact ((allocatedErrorTorusKernel_bounds B U b S o hR hσ x u v rows η A C V hC hV).1 _).1

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators Classical NNReal

theorem coefficientDeckPeriodCap_exp_bound {m : ℕ} (O Q : Fin m → Type*)
    [∀ j, Fintype (O j)] [∀ j, Fintype (Q j)] (period : ℕ)
    {D E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E) (hm : (m : ℝ) ≤ D)
    (hO : ∀ j, (Fintype.card (O j) : ℝ) ≤ D)
    (hQ : ∀ j, (Fintype.card (Q j) : ℝ) ≤ D)
    (hperiod : (period : ℝ) ≤ Real.exp E) :
    coefficientDeckPeriodCap O Q period ≤ Real.exp (D ^ 3 * E) := by
  have hrow (j : Fin m) : (period : ℝ) ^ Fintype.card (O j) ≤ Real.exp (D * E) :=
    pow_le_exp_mul_of_le_exp (Nat.cast_nonneg _) hperiod hE _ (hO j)
  have hlayer (j : Fin m) : ((period : ℝ) ^ Fintype.card (O j)) ^ Fintype.card (Q j) ≤
      Real.exp (D ^ 2 * E) := by
    exact (pow_le_exp_mul_of_le_exp (by positivity) (hrow j) (mul_nonneg hD hE) _ (hQ j)).trans_eq
      (congrArg Real.exp (by ring))
  unfold coefficientDeckPeriodCap
  simp only [Finset.prod_const, Finset.card_univ]
  calc
    _ ≤ ∏ _j : Fin m, Real.exp (D ^ 2 * E) :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => hlayer j)
    _ = Real.exp ((m : ℝ) * (D ^ 2 * E)) := by simp [Real.exp_nat_mul]
    _ ≤ _ := Real.exp_le_exp.mpr (by
      nlinarith [mul_le_mul_of_nonneg_right hm (show 0 ≤ D ^ 2 * E by positivity)])

theorem coefficientLatticeBasis_card_le {m : ℕ} {J Q : Fin m → Type*}
    [∀ j, Fintype (J j)] [∀ j, Fintype (Q j)] {n : Fin m → ℕ}
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (j : Fin m) : Fintype.card (Q j) ≤ Fintype.card (J j) := by
  have h := standardLatticeCoordinates_card (euclideanSubspace (U j)) (bW j) (b j) (hb j)
  rw [Fintype.card_sum, Fintype.card_fin] at h
  omega

theorem jetAmbientIndex_card_le {m : ℕ} (O J : Fin m → Type*)
    [∀ j, Fintype (O j)] [∀ j, Fintype (J j)] {D : ℝ} (hD : 0 ≤ D)
    (hm : (m : ℝ) ≤ D) (hO : ∀ j, (Fintype.card (O j) : ℝ) ≤ D)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ D) :
    (Fintype.card (JetAmbientIndex O J) : ℝ) ≤ D ^ 3 := by
  calc
    _ = ∑ j, (Fintype.card (O j) : ℝ) * Fintype.card (J j) := by
      simp only [JetAmbientIndex, Fintype.card_sigma, Fintype.card_prod, Nat.cast_sum, Nat.cast_mul]
    _ ≤ ∑ _j : Fin m, D * D := Finset.sum_le_sum (fun j _ =>
      mul_le_mul (hO j) (hJ j) (by positivity) hD)
    _ = (m : ℝ) * (D * D) := by simp
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hm (sq_nonneg D)]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators Classical NNReal

def allocatedErrorKernelLog {A : Type*} [Semiring A] (P : A) : A :=
  3 * P ^ 3 + P ^ 2 + 8 * P + 11

theorem allocatedErrorKernelLog_nonneg {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ allocatedErrorKernelLog P := by
  unfold allocatedErrorKernelLog
  positivity

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]

theorem allocatedErrorKernel_exp_bounds (η A : ℝ≥0) (C V : Fin m → ℝ≥0)
    {P : ℝ} (hP : 0 ≤ P) (hm : (m : ℝ) ≤ P)
    (haxes : (Fintype.card (LayerSamplerAxis I n) : ℝ) ≤ P)
    (hout : (Fintype.card (Σ a : LayerSamplerAxis I n, O a.1) : ℝ) ≤ P)
    (hO : ∀ j, (Fintype.card (O j) : ℝ) ≤ P)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (hη : η ≤ 1) (hA : (A : ℝ) ≤ Real.exp P)
    (hK : (S.value : ℝ) ^ (layerTailDegree m + 1) ≤ Real.exp P)
    (hC : ∀ j, (C j : ℝ) ≤ Real.exp P) (hV : ∀ j, (V j : ℝ) ≤ Real.exp P) :
    (allocatedErrorKernelCap B U b S (O := O) η A V : ℝ) ≤
      Real.exp (allocatedErrorKernelLog P) ∧
    (allocatedErrorKernelLip B U b S (O := O) η A C V : ℝ) ≤
      Real.exp (allocatedErrorKernelLog P) := by
  let K : ℝ := (S.value : ℝ) ^ (layerTailDegree m + 1)
  let D := Fintype.card (Σ a : LayerSamplerAxis I n, O a.1)
  let N := Fintype.card {a // allocatedGridAxis (I := I) U b S.value a}
  have hK0 : 0 ≤ K := by positivity
  have hN : (N : ℝ) ≤ P :=
    (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans haxes
  have hNE : (N : ℝ) ≤ Real.exp P := hN.trans (by linarith [Real.add_one_le_exp P])
  have hDE : (D : ℝ) ≤ Real.exp P := hout.trans (by linarith [Real.add_one_le_exp P])
  have hmE : (m : ℝ) ≤ Real.exp P := hm.trans (by linarith [Real.add_one_le_exp P])
  have hKD : K ^ D ≤ Real.exp (P ^ 2) := by
    simpa only [pow_two] using pow_le_exp_mul_of_le_exp hK0 hK hP D hout
  have hM : (K ^ D) ^ N ≤ Real.exp (P ^ 3) := by
    exact (pow_le_exp_mul_of_le_exp (pow_nonneg hK0 D) hKD (sq_nonneg P) N hN).trans_eq
      (congrArg Real.exp (by ring))
  have hK2 : K ^ 2 ≤ Real.exp (2 * P) := by
    exact (pow_le_pow_left₀ hK0 hK 2).trans_eq (Real.exp_nat_mul P 2).symm
  have hprod : (∏ j, (V j : ℝ) ^ Fintype.card (O j)) ≤ Real.exp (P ^ 3) := by
    calc
      _ ≤ ∏ _j : Fin m, Real.exp (P ^ 2) := Finset.prod_le_prod₀
        (fun _ _ => by positivity) (fun j _ => by
          simpa only [pow_two] using pow_le_exp_mul_of_le_exp (V j).coe_nonneg (hV j) hP _ (hO j))
      _ = Real.exp ((m : ℝ) * P ^ 2) := by simp [Real.exp_nat_mul]
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hm (sq_nonneg P)])
  have hfactor : (η : ℝ) * A * (∏ j, (V j : ℝ) ^ Fintype.card (O j)) ≤
      Real.exp (P + P ^ 3) := by
    calc
      _ ≤ 1 * Real.exp P * Real.exp (P ^ 3) := by
        gcongr
        exact_mod_cast hη
      _ = _ := by rw [one_mul, ← Real.exp_add]
  have hsum : (∑ j, (C j : ℝ) * Fintype.card (J j)) ≤ Real.exp (3 * P) := by
    calc
      _ ≤ ∑ _j : Fin m, Real.exp (2 * P) := Finset.sum_le_sum (fun j _ => by
        calc
          _ ≤ Real.exp P * Real.exp P := mul_le_mul (hC j)
            ((hJ j).trans (by linarith [Real.add_one_le_exp P])) (by positivity) (by positivity)
          _ = _ := by rw [← Real.exp_add]; congr 1; ring)
      _ = (m : ℝ) * Real.exp (2 * P) := by simp
      _ ≤ Real.exp P * Real.exp (2 * P) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have h2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have h8 : (8 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
  have hfirst : ((N : ℝ) * (D * (2 * K ^ 2) * K ^ D) * (K ^ D) ^ N) *
      (∑ j, (C j : ℝ) * Fintype.card (J j)) ≤ Real.exp (P ^ 3 + P ^ 2 + 7 * P + 2) := by
    calc
      _ ≤ (Real.exp P * (Real.exp P * (Real.exp 2 * Real.exp (2 * P)) * Real.exp (P ^ 2)) *
          Real.exp (P ^ 3)) * Real.exp (3 * P) := by gcongr
      _ = _ := by simp only [← Real.exp_add]; congr 1; ring
  have hsecond : (K ^ D) ^ N * 8 ≤ Real.exp (P ^ 3 + 8) := by
    calc
      _ ≤ Real.exp (P ^ 3) * Real.exp 8 := by gcongr
      _ = _ := by rw [← Real.exp_add]
  have hinside := add_le_exp_add_one (by positivity) (by positivity) hfirst hsecond
  constructor
  · simp only [allocatedErrorKernelCap, NNReal.coe_mul, NNReal.coe_prod,
      NNReal.coe_pow, NNReal.coe_natCast]
    change (η : ℝ) * A * (∏ j, (V j : ℝ) ^ Fintype.card (O j)) * (K ^ D) ^ N ≤ _
    calc
      _ ≤ Real.exp (P + P ^ 3) * Real.exp (P ^ 3) := by gcongr
      _ = Real.exp (2 * P ^ 3 + P) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by
        unfold allocatedErrorKernelLog
        nlinarith [pow_nonneg hP 3, sq_nonneg P])
  · simp only [allocatedErrorKernelLip, NNReal.coe_mul, NNReal.coe_prod,
      NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_sum, NNReal.coe_ofNat]
    change (η : ℝ) * A * (∏ j, (V j : ℝ) ^ Fintype.card (O j)) *
      (((N : ℝ) * (D * (2 * K ^ 2) * K ^ D) * (K ^ D) ^ N) *
        (∑ j, (C j : ℝ) * Fintype.card (J j)) + (K ^ D) ^ N * 8) ≤ _
    calc
      _ ≤ Real.exp (P + P ^ 3) *
          Real.exp ((P ^ 3 + P ^ 2 + 7 * P + 2) + (P ^ 3 + 8) + 1) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; unfold allocatedErrorKernelLog; ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial
open scoped BigOperators Classical

theorem physicalCubeCoveredSample_cover {X : Type*} {m q : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (d : ℕ) [NeZero d]
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j e, coefficients (p j) e ∈ U j) (v : X → (Unit ⊕ Fin q) → ℤ) :
    d • physicalCubeCoveredSample U d p hm v = physicalCubeCoveredSample U 1 p hm v := by
  funext j
  change quotientIntegerCover (subspaceArrayIntegerLattice (Finset (Fin q)) (U j)) d
    (QuotientAddGroup.mk' _ ((d : ℝ)⁻¹ • _)) = _
  rw [quotientIntegerCover_mk, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne d)), one_smul]
  simp only [physicalCubeCoveredSample, Nat.cast_one, inv_one, one_smul]

theorem physicalCubeEuclideanSample_cover {X : Type*} {m q : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (d : ℕ) [NeZero d]
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j e, coefficients (p j) e ∈ U j) (v : X → (Unit ⊕ Fin q) → ℤ) :
    d • physicalCubeEuclideanSample U d p hm v = physicalCubeEuclideanSample U 1 p hm v := by
  unfold physicalCubeEuclideanSample
  rw [← map_nsmul, ← map_nsmul, physicalCubeCoveredSample_cover]

end Erdos3.BooleanCubeKernel

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

theorem coveredJetAmbientTorus_nsmul {m : ℕ} {O J : Fin m → Type*}
    [∀ j, Fintype (O j)] [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (d : ℕ) (y : EuclideanJetLayers U O) :
    coveredJetAmbientTorus U d y = coveredJetAmbientTorus U 1 (d • y) := by
  funext a
  change subspaceAmbientTorus (U a.1) (euclideanSubspaceTorusEquiv (U a.1) (d • y a.1 a.2.1)) a.2.2 =
    subspaceAmbientTorus (U a.1) (euclideanSubspaceTorusEquiv (U a.1) (1 • (d • y a.1 a.2.1))) a.2.2
  rw [one_nsmul]

end Erdos3.VectorPolynomial

namespace Erdos3.BooleanCubeKernel

open Module Submodule VectorPolynomial
open scoped BigOperators Classical NNReal

theorem coveredJetAmbientTorus_sample {X : Type*} {m q : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (d : ℕ) [NeZero d]
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j e, coefficients (p j) e ∈ U j) (v : X → (Unit ⊕ Fin q) → ℤ) :
    coveredJetAmbientTorus U d (physicalCubeEuclideanSample U d p hm v) =
      coveredJetAmbientTorus U 1 (physicalCubeEuclideanSample U 1 p hm v) := by
  rw [coveredJetAmbientTorus_nsmul, physicalCubeEuclideanSample_cover]

theorem allocatedCoefficientErrorMajorant_sample {m q : ℕ} {G X : Type*} [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    {α : Type*} [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
    (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
      (allocatedPrincipalSides B U b S))
    (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
      (allocatedPrincipalSides B U b S))
    (rows : ∀ j : Fin m, BoundedBooleanJet (Fin q) (j.val + 1) → Finset α)
    (η A : ℝ≥0) (d : ℕ) [NeZero d]
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j e, coefficients (p j) e ∈ U j) (z : X → (Unit ⊕ Fin q) → ℤ) :
    allocatedCoefficientErrorMajorant B U b S o hR hσ x u v rows η A d
        (physicalCubeEuclideanSample U d p hm z) =
      allocatedCoefficientErrorMajorant B U b S o hR hσ x u v rows η A 1
        (physicalCubeEuclideanSample U 1 p hm z) := by
  unfold allocatedCoefficientErrorMajorant
  rw [coveredJetAmbientTorus_sample]

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedAmbientSiteCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "output" => (Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a)))

noncomputable def allocatedLongAmbientCoordinates (z : JetAmbientIndex O J → ℝ) : output → ℝ
  | ⟨⟨⟨j, .inl i⟩, _⟩, t⟩ => (mixedRealCoordinates (euclideanSubspace (U j)) (b j) (o j)
      ((EuclideanSpace.equiv (J j) ℝ).symm (fun k => z ⟨j, t, k⟩))).1 i
  | ⟨⟨⟨j, .inr i⟩, _⟩, t⟩ => (mixedRealCoordinates (euclideanSubspace (U j)) (b j) (o j)
      ((EuclideanSpace.equiv (J j) ℝ).symm (fun k => z ⟨j, t, k⟩))).2 i

omit [∀ j, Fintype (O j)] in
theorem allocatedLongAmbientCoordinates_point
    (z : ∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ)) :
    allocatedLongAmbientCoordinates B U b S o (mixedJetAmbientPoint U b o z) =
      allocatedLongJetRealCoordinates B U b S (fun a => coefficientJetAxisEquiv O I n z a.val) := by
  funext a
  rcases a with ⟨⟨⟨j, i | i⟩, ha⟩, t⟩
  · change (mixedRealCoordinates (euclideanSubspace (U j)) (b j) (o j)
      ((EuclideanSpace.equiv (J j) ℝ).symm ((EuclideanSpace.equiv (J j) ℝ)
        (normalizedLatticePoint (euclideanSubspace (U j)) (b j)
          (orthonormalMixedChart (o j) (mixedArrayRegroup _ _ _ (z j) t)))))).1 i = _
    rw [ContinuousLinearEquiv.symm_apply_apply, mixedRealCoordinates_integer]
    rfl
  · change (mixedRealCoordinates (euclideanSubspace (U j)) (b j) (o j)
      ((EuclideanSpace.equiv (J j) ℝ).symm ((EuclideanSpace.equiv (J j) ℝ)
        (normalizedLatticePoint (euclideanSubspace (U j)) (b j)
          (orthonormalMixedChart (o j) (mixedArrayRegroup _ _ _ (z j) t)))))).2 i = _
    rw [ContinuousLinearEquiv.symm_apply_apply, mixedRealCoordinates_integer]
    rfl

theorem allocatedLongAmbientCoordinates_lipschitz (C : Fin m → ℝ≥0)
    (hC : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ C j * ‖v‖) :
    LipschitzWith (∑ j, C j * Fintype.card (J j)) (allocatedLongAmbientCoordinates B U b S (O := O) o) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  apply (dist_pi_le_iff (by positivity)).mpr
  intro a
  rcases a with ⟨⟨⟨j, i⟩, ha⟩, t⟩
  have hrow := ((mixedRealCoordinates_lipschitz (euclideanSubspace (U j)) (b j) (o j) (hC j)).comp
    (euclideanFromCoordinates_lipschitz (D := J j))).dist_le_mul
      (fun k => z ⟨j, t, k⟩) (fun k => w ⟨j, t, k⟩)
  have hin : dist (fun k => z ⟨j, t, k⟩) (fun k => w ⟨j, t, k⟩) ≤ dist z w :=
    (dist_pi_le_iff dist_nonneg).mpr (fun k => dist_le_pi_dist z w ⟨j, t, k⟩)
  let pz := mixedRealCoordinates (euclideanSubspace (U j)) (b j) (o j)
    ((EuclideanSpace.equiv (J j) ℝ).symm (fun k => z ⟨j, t, k⟩))
  let pw := mixedRealCoordinates (euclideanSubspace (U j)) (b j) (o j)
    ((EuclideanSpace.equiv (J j) ℝ).symm (fun k => w ⟨j, t, k⟩))
  have hout : dist (allocatedLongAmbientCoordinates B U b S o z ⟨⟨⟨j, i⟩, ha⟩, t⟩)
      (allocatedLongAmbientCoordinates B U b S o w ⟨⟨⟨j, i⟩, ha⟩, t⟩) ≤ dist pz pw := by
    cases i with
    | inl i => exact (dist_le_pi_dist pz.1 pw.1 i).trans (le_max_left _ _)
    | inr i => exact (dist_le_pi_dist pz.2 pw.2 i).trans (le_max_right _ _)
  have hc : C j * Fintype.card (J j) ≤ ∑ j, C j * Fintype.card (J j) :=
    Finset.single_le_sum (f := fun k => C k * Fintype.card (J k))
      (fun _ _ => by positivity) (Finset.mem_univ j)
  exact (hout.trans hrow).trans ((mul_le_mul_of_nonneg_right
    (by exact_mod_cast hc) (dist_nonneg (x := z) (y := w))).trans'
      (mul_le_mul_of_nonneg_left hin (NNReal.coe_nonneg _)))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))

local notation "single" => (fun _ : Fin m => Unit)
local notation "grid" => allocatedGridAxis (I := I) U b S.value

noncomputable def allocatedAmbientSiteCoordinates
    (z : JetAmbientIndex single J → ℝ) : LayerSamplerAxis I n → ℝ :=
  fun a => if h : ¬grid a then
    allocatedLongAmbientCoordinates B U b S o z ⟨⟨a, h⟩, ()⟩ / R a.1 else 0

theorem allocatedAmbientSiteCoordinates_point
    (z : ∀ j, (I j → Unit → ℝ) × (Fin (n j) → Unit → ℤ)) :
    allocatedAmbientSiteCoordinates B U b S o (mixedJetAmbientPoint U b o z) =
      allocatedNormalizedMixedSiteValue B U b S (fun j => mixedArrayRegroup _ _ _ (z j) ()) := by
  funext a
  rcases a with ⟨j, i | i⟩
  · by_cases h : grid ⟨j, Sum.inl i⟩
    · simp only [allocatedAmbientSiteCoordinates, allocatedNormalizedMixedSiteValue, h,
        not_true_eq_false, dite_false, ite_true]
    · simp only [allocatedAmbientSiteCoordinates, allocatedNormalizedMixedSiteValue, h,
        not_false_eq_true, dite_true, ite_false, allocatedLongAmbientCoordinates_point]
      rfl
  · by_cases h : grid ⟨j, Sum.inr i⟩
    · simp only [allocatedAmbientSiteCoordinates, allocatedNormalizedMixedSiteValue, h,
        not_true_eq_false, dite_false, ite_true]
    · simp only [allocatedAmbientSiteCoordinates, allocatedNormalizedMixedSiteValue, h,
        not_false_eq_true, dite_true, ite_false, allocatedLongAmbientCoordinates_point]
      rfl

theorem allocatedAmbientSiteCoordinates_lipschitz (hR : ∀ j, 0 < R j)
    (C : Fin m → ℝ≥0)
    (hC : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ C j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K) :
    LipschitzWith (K * ∑ j, C j * Fintype.card (J j)) (allocatedAmbientSiteCoordinates B U b S o) := by
  have hlong := allocatedLongAmbientCoordinates_lipschitz B U b S (O := single) o C hC
  apply LipschitzWith.of_dist_le_mul
  intro z w
  apply (dist_pi_le_iff (by positivity)).mpr
  intro a
  by_cases h : ¬grid a
  · have hd := (dist_le_pi_dist (allocatedLongAmbientCoordinates B U b S o z)
        (allocatedLongAmbientCoordinates B U b S o w) ⟨⟨a, h⟩, ()⟩).trans (hlong.dist_le_mul z w)
    simp only [allocatedAmbientSiteCoordinates, dite_eq_left h, Real.dist_eq, ← sub_div,
      abs_div, abs_of_pos (hR a.1)]
    rw [Real.dist_eq] at hd
    calc
      _ ≤ (((∑ j, C j * Fintype.card (J j) : ℝ≥0) : ℝ) * dist z w) / R a.1 :=
        div_le_div_of_nonneg_right hd (hR a.1).le
      _ = (R a.1)⁻¹ * (((∑ j, C j * Fintype.card (J j) : ℝ≥0) : ℝ) * dist z w) := by ring
      _ ≤ (K : ℝ) * (((∑ j, C j * Fintype.card (J j) : ℝ≥0) : ℝ) * dist z w) :=
        mul_le_mul_of_nonneg_right (hK a.1) (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)
      _ = _ := by simp only [NNReal.coe_mul]; ring
  · simp only [allocatedAmbientSiteCoordinates, dite_eq_right h, dist_self]
    positivity

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedProfileDimensions
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Matrix NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable [∀ j : Fin m, DecidableEq (BoundedIntegerExponent G (j.val+1))]
variable [∀ j : Fin m, DecidableEq (AllocatedNonkernelCoefficient (G := G) B j)]
variable (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U basis (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U basis S
local notation "lengths" => principalAxisLength (fun a => ¬grid a) sides

theorem allocatedGoodKernel_prescribed_comparison {M : ℕ} (hM : 0 < M)
    (selection : α ↪ G) (hx : GoodScalarKernelTuple selection (1/(M : ℝ)) M x)
    (hq : Fintype.card α ≤ m+1) (hinj : ∀ j, Function.Injective (rows j))
    (hrows : ∀ j o, (rows j o).card ≤ j.val+1) (hσ1 : ∀ j, σ j ≤ 1)
    {P E η : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) (hη : 0 < η) (hη1 : η ≤ 1)
    (hMP : (M : ℝ) ≤ Real.exp P) (hRP : ∀ j, R j ≤ Real.exp P)
    (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ)+1 ≤ Real.exp P)
    (hηE : η⁻¹ ≤ Real.exp E)
    (hlarge : Real.exp (allocatedJointLengthLog (G := G) B α O P E) ≤ S.value) :
    ∃ (modulus : ℕ) (hm : 0 < modulus), modulus ≤ M^(m+1) ∧
      (∀ root : G → ℤ, integerScalarLattice (Unit ⊕ α) (modulus : ℤ) ≤
        pivotFullImage (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) selection)
          (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) selection)) ∧
      (∀ j, integerScalarLattice (O j) (modulus : ℤ) ≤
        (scalarKernelIntegerJet x (j.val+1) (rows j)).mulVecLin.range) ∧
      ∃ (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
        (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0),
      (∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val+1) (rows j) (s j) (hA j) (1/(M : ℝ))) ∧
      ∃ hsize : ∀ d, (Fintype.card α+1)*modulus ≤ lengths d,
      ∀ (u : PrincipalAxisTuples (α := α) grid sides)
        (r : PrincipalTupleIndex (fun a : {a // ¬grid a} => B a.val)
          (fun a => layerSamplerDegree I n a.val) → Option α → ZMod modulus),
      ∃ residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus),
        (∀ v, (allocatedLongResidueWeights B U basis S modulus hm r hsize).weight v ≠ 0 → ∀ j,
          integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u rows j v) modulus = residue j) ∧
        ∀ z : AllocatedLongJetRows B U basis S O,
        |(allocatedLongResidueWeights B U basis S modulus hm r hsize).mean
            (fun v => (∏ a, allocatedLongJetOutputScale B U basis S (O := O) a) *
              allocatedLongJetDensity B U basis hR hσ S x u v rows s hA hσ1 z) -
          (∏ a, allocatedLongJetMask B U basis S x rows modulus residue a (z a)) *
            (∫ y, (∏ a, allocatedLongJetTarget B U basis S x u rows s hA y a (z a))
              ∂jointBooleanSource (fun a : {a // ¬grid a} => layerSamplerDegree I n a.val))| ≤ η := by
  obtain ⟨hcoefficient, htuple⟩ := allocatedJointLengthLog_spec (G := G) B α O hP hE hMP hη hηE hlarge
  obtain ⟨hε, _, hεe⟩ := allocatedJointAccuracy_spec (G := G) B α O hP hMP hη hη1 hηE
  have he := allocatedJointAccuracyLog_nonneg (G := G) B α O hP hE
  obtain ⟨modulus, hm, hmB, hspatial, hperiod, s, hA, hi, hcompare⟩ :=
    allocatedGoodKernel_principal_comparison B U basis hR hσ S x rows hM selection hx hq hinj hrows hσ1
      hP he hε hMP hRP hRi hσi hcount hεe hcoefficient
  obtain ⟨hsize, hsmall, herror⟩ :=
    allocatedJointTupleCutoff_spec B U basis S O hP hM hη hη1 hmB htuple
  refine ⟨modulus, hm, hmB, hspatial, hperiod, s, hA, hi, hsize, ?_⟩
  intro u r
  obtain ⟨residue, hr, hz⟩ := hcompare u r hsize hsmall
  exact ⟨residue, hr, fun z => (hz z).trans herror⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Matrix

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]

noncomputable def allocatedJetTestLog (α : Type*) [Fintype α]
    (O : Fin m → Type*) [∀ j, Fintype (O j)] (P E : ℝ) : ℝ :=
  E + Fintype.card (Σ a : LayerSamplerAxis I n, O a.1) *
    (allocatedJetSupportLog (G := G) B α O P + 2)

theorem allocatedJetTestLog_nonneg (α : Type*) [Fintype α]
    (O : Fin m → Type*) [∀ j, Fintype (O j)] {P E : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) :
    0 ≤ allocatedJetTestLog (G := G) B α O P E := by
  have hS := (allocatedJetSupportLog_bounds (G := G) B α O hP).1
  unfold allocatedJetTestLog
  positivity

theorem allocatedJetTestAccuracy_spec (α : Type*) [Fintype α]
    (O : Fin m → Type*) [∀ j, Fintype (O j)] {P E η : ℝ}
    (hP : 0 ≤ P) (hη : 0 < η) (hη1 : η ≤ 1) (hηE : η⁻¹ ≤ Real.exp E) :
    let V := (2*Real.exp (allocatedJetSupportLog (G := G) B α O P)+1)^
      Fintype.card (Σ a : LayerSamplerAxis I n, O a.1)
    0 < η/V ∧ η/V ≤ 1 ∧ (η/V)⁻¹ ≤ Real.exp (allocatedJetTestLog (G := G) B α O P E) ∧ V*(η/V) = η := by
  dsimp only
  let b := allocatedJetSupportLog (G := G) B α O P
  let D := Fintype.card (Σ a : LayerSamplerAxis I n, O a.1)
  have hb : 0 ≤ b := (allocatedJetSupportLog_bounds (G := G) B α O hP).1
  have hT : (1 : ℝ) ≤ Real.exp b := Real.one_le_exp_iff.mpr hb
  have hV : (1 : ℝ) ≤ (2*Real.exp b+1)^D := one_le_pow₀ (by linarith)
  have hVp : (0 : ℝ) < (2*Real.exp b+1)^D := zero_lt_one.trans_le hV
  have hvexp : (2*Real.exp b+1)^D ≤ Real.exp (D*(b+2)) := by
    rw [Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by positivity)
    calc
      _ ≤ 3*Real.exp b := by linarith
      _ ≤ Real.exp 2*Real.exp b :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (2 : ℝ)]) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, add_comm]
  refine ⟨div_pos hη hVp, (div_le_one hVp).mpr (hη1.trans hV), ?_, ?_⟩
  · rw [inv_div, div_eq_mul_inv]
    calc
      _ ≤ Real.exp (D*(b+2))*Real.exp E :=
        mul_le_mul hvexp hηE (inv_nonneg.mpr hη.le) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; unfold allocatedJetTestLog; dsimp [D, b]; ring
  · change (2*Real.exp b+1)^D * (η/(2*Real.exp b+1)^D) = η
    field_simp [hVp.ne']

variable [DecidableEq G] [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable [∀ j : Fin m, DecidableEq (BoundedIntegerExponent G (j.val+1))]
variable [∀ j : Fin m, DecidableEq (AllocatedNonkernelCoefficient (G := G) B j)]
variable (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U basis (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U basis S
local notation "lengths" => principalAxisLength (fun a => ¬grid a) sides
local notation "scale" => ∏ a, allocatedLongJetOutputScale B U basis S (O := O) a

theorem allocatedGoodKernel_prescribed_test {M : ℕ} (hM : 0 < M)
    (selection : α ↪ G) (hx : GoodScalarKernelTuple selection (1/(M : ℝ)) M x)
    (hq : Fintype.card α ≤ m+1) (hinj : ∀ j, Function.Injective (rows j))
    (hrows : ∀ j o, (rows j o).card ≤ j.val+1) (hσ1 : ∀ j, σ j ≤ 1)
    {P E η : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) (hη : 0 < η) (hη1 : η ≤ 1)
    (hMP : (M : ℝ) ≤ Real.exp P) (hRP : ∀ j, R j ≤ Real.exp P)
    (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ)+1 ≤ Real.exp P)
    (hηE : η⁻¹ ≤ Real.exp E)
    (hlarge : Real.exp (allocatedJointLengthLog (G := G) B α O P
      (allocatedJetTestLog (G := G) B α O P E)) ≤ S.value) :
    ∃ (modulus : ℕ) (hm : 0 < modulus), modulus ≤ M^(m+1) ∧
      (∀ root : G → ℤ, integerScalarLattice (Unit ⊕ α) (modulus : ℤ) ≤
        pivotFullImage (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) selection)
          (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) selection)) ∧
      (∀ j, integerScalarLattice (O j) (modulus : ℤ) ≤
        (scalarKernelIntegerJet x (j.val+1) (rows j)).mulVecLin.range) ∧
      ∃ (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
        (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0),
      (∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val+1) (rows j) (s j) (hA j) (1/(M : ℝ))) ∧
      ∃ hsize : ∀ d, (Fintype.card α+1)*modulus ≤ lengths d,
      ∀ (u : PrincipalAxisTuples (α := α) grid sides)
        (r : PrincipalTupleIndex (fun a : {a // ¬grid a} => B a.val)
          (fun a => layerSamplerDegree I n a.val) → Option α → ZMod modulus),
      let w := allocatedLongResidueWeights B U basis S modulus hm r hsize
      ∃ residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus),
        (∀ v, w.weight v ≠ 0 → ∀ j,
          integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u rows j v) modulus = residue j) ∧
        ∀ (φ : AllocatedLongJetRows B U basis S O → ℂ), Measurable φ → (∀ z, ‖φ z‖ ≤ 1) →
        ‖(∫ c, w.complexMean (fun v => φ (allocatedLongJetMap B U basis S x u v rows c))
            ∂allocatedLongCoefficientSource B U basis hR hσ S) -
          ∫ z, ((allocatedLongJetProxy B U basis S x u rows s hA modulus residue z/scale : ℝ) : ℂ)*φ z
            ∂allocatedLongJetReference B U basis S O‖ ≤ η := by
  obtain ⟨hδ, hδ1, hδE, hVδ⟩ := allocatedJetTestAccuracy_spec (G := G) B α O hP hη hη1 hηE
  obtain ⟨modulus, hm, hmB, hspatial, hperiod, s, hA, hi, hsize, hcompare⟩ :=
    allocatedGoodKernel_prescribed_comparison B U basis hR hσ S x rows hM selection hx hq hinj hrows hσ1
      hP (allocatedJetTestLog_nonneg (G := G) B α O hP hE) hδ hδ1 hMP hRP hRi hσi hcount hδE hlarge
  refine ⟨modulus, hm, hmB, hspatial, hperiod, s, hA, hi, hsize, ?_⟩
  intro u r
  obtain ⟨residue, hr, hpoint⟩ := hcompare u r
  refine ⟨residue, hr, ?_⟩
  intro φ hφ hb
  have ht := allocatedLongJet_test_comparison B U basis hR hσ S x u rows s hA
    hM hi hP hMP hRP hRi hσi hcount hσ1
    (allocatedLongResidueWeights B U basis S modulus hm r hsize) modulus residue hδ.le hpoint φ hφ hb
  exact ht.trans_eq hVδ

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]

structure AllocatedComparisonDimensions (α : Type*) [Fintype α]
    (O : Fin m → Type*) [∀ j, Fintype (O j)] (D : ℝ) : Prop where
  nonneg : 0 ≤ D
  degree : (m : ℝ) ≤ D
  kernel_variables : (Fintype.card G : ℝ) ≤ D
  cube : (Fintype.card α : ℝ) ≤ D
  axes : (Fintype.card (LayerSamplerAxis I n) : ℝ) ≤ D
  tuples : (Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) : ℝ) ≤ D
  parameters : (Fintype.card (JointBlockParameter B (layerSamplerDegree I n) α) : ℝ) ≤ D
  outputs : (Fintype.card (Σ a : LayerSamplerAxis I n, O a.1) : ℝ) ≤ D
  rows : ∀ j, (Fintype.card (O j) : ℝ) ≤ D
  coefficients : ∀ j : Fin m,
    (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ) ≤ D
  profile : (probabilityProfileLipschitz : ℝ) ≤ D

variable {α : Type*} [Fintype α] {O : Fin m → Type*} [∀ j, Fintype (O j)] {D : ℝ}

theorem AllocatedComparisonDimensions.kernel_coefficients
    (h : AllocatedComparisonDimensions (G := G) B α O D) (j : Fin m) :
    (Fintype.card (BoundedIntegerExponent G (j.val+1)) : ℝ) ≤ D := by
  have hc := Fintype.card_congr (allocatedKernelCoefficientEquiv (G := G) B j)
  rw [Fintype.card_sum] at hc
  exact (Nat.cast_le.mpr (by omega)).trans (h.coefficients j)

theorem AllocatedComparisonDimensions.nonkernel_coefficients
    (h : AllocatedComparisonDimensions (G := G) B α O D) (j : Fin m) :
    (Fintype.card (AllocatedNonkernelCoefficient (G := G) B j) : ℝ) ≤ D := by
  have hc := Fintype.card_congr (allocatedKernelCoefficientEquiv (G := G) B j)
  rw [Fintype.card_sum] at hc
  exact (Nat.cast_le.mpr (by omega)).trans (h.coefficients j)

theorem AllocatedComparisonDimensions.layer_degree
    (h : AllocatedComparisonDimensions (G := G) B α O D) (j : Fin m) :
    ((j.val+1 : ℕ) : ℝ) ≤ D :=
  (Nat.cast_le.mpr (Nat.succ_le_of_lt j.isLt)).trans h.degree

section Envelopes

variable {A : Type*} [Semiring A]

def allocatedKernelEnvelope (m : ℕ) (D p : A) : A :=
  p+(m*2^(m+1) : ℕ)*p+D*(m+1)+m*kernelInverseEnvelope D p

def allocatedDensityEnvelope (m : ℕ) (D p : A) : A :=
  1+m*kernelOutputEnvelope D (4*(p+8))+p+m*(D+3*D*D+D*(D+1))

def allocatedSupportEnvelope (m : ℕ) (D p : A) : A :=
  allocatedDensityEnvelope m D p+p+m*(D+D*(D+1))

def allocatedTestEnvelope (m : ℕ) (D p e : A) : A :=
  e+D*(allocatedSupportEnvelope m D p+2)

def allocatedAccuracyEnvelope (m : ℕ) (D p e : A) : A :=
  e+D+3+D*(2+(m*2^(m+1) : ℕ)*p+allocatedDensityEnvelope m D p)

def allocatedFrontEnvelope (m : ℕ) (D p e : A) : A :=
  let C := allocatedKernelEnvelope m D p+D+(D+D+(D+1)*(4*(p+8)))
  2*D^2+(2*D+4)*C+(D+2*D)*(C+4)+4+e+1

def allocatedTupleEnvelope (m : ℕ) (D p e : A) : A :=
  let R := (D+1)^2+4*D+3
  R+D+D+(m+1)*p+
    (D*((m*2^(m+1) : ℕ)*p+allocatedDensityEnvelope m D p)+R+D+
      allocatedDensityEnvelope m D p+1)+(e+2)+1

def allocatedJointLengthEnvelope (m : ℕ) (D p e : A) : A :=
  m*allocatedFrontEnvelope m D p (allocatedAccuracyEnvelope m D p e)+
    allocatedTupleEnvelope m D p e

def allocatedTestLengthEnvelope (m : ℕ) (D p e : A) : A :=
  allocatedJointLengthEnvelope m D p (allocatedTestEnvelope m D p e)

end Envelopes

theorem allocatedDensityEnvelope_nonneg (m : ℕ) {D p : ℝ} (hD : 0 ≤ D) (hp : 0 ≤ p) :
    0 ≤ allocatedDensityEnvelope m D p := by
  have ho := kernelOutputEnvelope_nonneg hD (show 0 ≤ 4*(p+8) by positivity)
  unfold allocatedDensityEnvelope
  positivity

theorem allocatedSupportEnvelope_nonneg (m : ℕ) {D p : ℝ} (hD : 0 ≤ D) (hp : 0 ≤ p) :
    0 ≤ allocatedSupportEnvelope m D p := by
  have hd := allocatedDensityEnvelope_nonneg m hD hp
  unfold allocatedSupportEnvelope
  positivity

theorem allocatedTestEnvelope_nonneg (m : ℕ) {D p e : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (he : 0 ≤ e) : 0 ≤ allocatedTestEnvelope m D p e := by
  have hs := allocatedSupportEnvelope_nonneg m hD hp
  unfold allocatedTestEnvelope
  positivity

theorem allocatedTestLengthEnvelope_nonneg (m : ℕ) {D p e : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (he : 0 ≤ e) : 0 ≤ allocatedTestLengthEnvelope m D p e := by
  have hi := kernelInverseEnvelope_nonneg hD hp
  have hd := allocatedDensityEnvelope_nonneg m hD hp
  have ht := allocatedTestEnvelope_nonneg m hD hp he
  dsimp only [allocatedTestLengthEnvelope, allocatedJointLengthEnvelope, allocatedFrontEnvelope,
    allocatedKernelEnvelope, allocatedAccuracyEnvelope, allocatedTupleEnvelope]
  positivity

variable (h : AllocatedComparisonDimensions (G := G) B α O D) {p e : ℝ} (hp : 0 ≤ p)

include h hp

theorem allocatedKernelLog_le_envelope :
    allocatedKernelLog G α O p ≤ allocatedKernelEnvelope m D p := by
  have hi (j : Fin m) := kernelInverseLog_le_envelope h.nonneg hp h.cube h.kernel_variables
    (h.rows j) (h.layer_degree B j)
  have hs : (∑ j : Fin m, kernelInverseLog (Fintype.card α) (Fintype.card G)
      (Fintype.card (O j)) (j.val+1) p) ≤ (m : ℝ)*kernelInverseEnvelope D p := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      using Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin m))) => hi j)
  unfold allocatedKernelLog allocatedKernelEnvelope
  gcongr
  exact h.cube

theorem allocatedDensityLog_le_envelope :
    allocatedDensityLog (G := G) B α O p ≤ allocatedDensityEnvelope m D p := by
  have hD := h.nonneg
  have ht : 0 ≤ 4*(p+8) := by positivity
  have hk (j : Fin m) := kernelRowOutputLog_le_envelope h.nonneg ht h.cube h.kernel_variables
    (h.rows j) (h.kernel_coefficients B j) (h.nonkernel_coefficients B j)
    (h.layer_degree B j) h.profile
  have hsum : (∑ j : Fin m, kernelRowOutputLog (Fintype.card α) (Fintype.card G)
      (Fintype.card (O j)) (Fintype.card (BoundedIntegerExponent G (j.val+1)))
      (Fintype.card (AllocatedNonkernelCoefficient (G := G) B j)) (j.val+1) (4*(p+8))) ≤
      (m : ℝ)*kernelOutputEnvelope D (4*(p+8)) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      using Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin m))) => hk j)
  have hc (j : Fin m) : allocatedDensityColumnLog (G := G) B α j ≤ D+3*D*D+D*(D+1) := by
    have hd := h.layer_degree B j
    have hn := h.nonkernel_coefficients B j
    have hparam := h.parameters
    have hq := h.cube
    have hplus : (j.val : ℝ)+2 ≤ D+1 := by
      push_cast at hd
      linarith
    unfold allocatedDensityColumnLog
    push_cast at hd ⊢
    gcongr
  have hcols : (∑ j : Fin m, allocatedDensityColumnLog (G := G) B α j) ≤
      (m : ℝ)*(D+3*D*D+D*(D+1)) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      using Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin m))) => hc j)
  unfold allocatedDensityLog allocatedDensityEnvelope kernelFamilyOutputLog
  linarith

theorem allocatedJetSupportLog_le_envelope :
    allocatedJetSupportLog (G := G) B α O p ≤ allocatedSupportEnvelope m D p := by
  have hD := h.nonneg
  have hden := allocatedDensityLog_le_envelope B h hp
  have hc (j : Fin m) :
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ)+
        (Fintype.card α : ℝ)*((j.val+1 : ℕ)+1) ≤ D+D*(D+1) := by
    have hd := h.layer_degree B j
    have hn := h.coefficients j
    have hq := h.cube
    gcongr
  have hs : (∑ j : Fin m,
      ((Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ)+
        (Fintype.card α : ℝ)*((j.val+1 : ℕ)+1))) ≤ (m : ℝ)*(D+D*(D+1)) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      using Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin m))) => hc j)
  unfold allocatedJetSupportLog allocatedSupportEnvelope
  linarith

theorem allocatedJetTestLog_le_envelope :
    allocatedJetTestLog (G := G) B α O p e ≤ allocatedTestEnvelope m D p e := by
  have hD := h.nonneg
  have hs := allocatedJetSupportLog_le_envelope B h hp
  have hs0 := (allocatedJetSupportLog_bounds (G := G) B α O hp).1
  have ho := h.outputs
  unfold allocatedJetTestLog allocatedTestEnvelope
  gcongr

theorem allocatedJointAccuracyLog_le_envelope :
    allocatedJointAccuracyLog (G := G) B α O p e ≤ allocatedAccuracyEnvelope m D p e := by
  have hD := h.nonneg
  have hd := allocatedDensityLog_le_envelope B h hp
  have hd0 := (allocatedDensityLog_bounds (G := G) B α O hp).1
  have ha := h.axes
  unfold allocatedJointAccuracyLog allocatedAccuracyEnvelope
  gcongr

theorem allocatedCoefficientFrontLog_le_envelope (j : Fin m) :
    coefficientFrontLog (Fintype.card (O j))
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)))
      (allocatedKernelLog G α O p) (4*(p+8)) e ≤ allocatedFrontEnvelope m D p e := by
  have hD := h.nonneg
  have hk := allocatedKernelLog_le_envelope B h hp
  have hk0 := (allocatedKernelLog_bounds G α O hp).1
  have hn := h.coefficients j
  have hj := h.rows j
  have hf := h.profile
  have ht : 0 ≤ 4*(p+8) := by positivity
  have hc : affineCoefficientCommonBudget
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)))
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)))
      (allocatedKernelLog G α O p) (4*(p+8)) ≤
      allocatedKernelEnvelope m D p+D+(D+D+(D+1)*(4*(p+8))) := by
    unfold affineCoefficientCommonBudget affineProfileLogBound
    gcongr
  have hc0 := affineCoefficientCommonBudget_nonneg
    (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)))
    (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1))) hk0 ht
  dsimp only [coefficientFrontLog, allocatedFrontEnvelope, coefficientLogAllowance]
  gcongr

theorem allocatedKernelReplacementLog_le_envelope :
    allocatedKernelReplacementLog (G := G) B α O p e ≤ (m : ℝ)*allocatedFrontEnvelope m D p e := by
  unfold allocatedKernelReplacementLog
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin m))) =>
      allocatedCoefficientFrontLog_le_envelope B h hp j (e := e))

theorem allocatedTupleLog_le_envelope :
    scalarTupleToleranceLog (Fintype.card α) (Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)))
      ((m+1 : ℕ)*p)
      (maskedJointTupleLog (Fintype.card α) (Fintype.card (LayerSamplerAxis I n))
        ((m*2^(m+1) : ℕ)*p) (allocatedDensityLog (G := G) B α O p)) (e+2) ≤
      allocatedTupleEnvelope m D p e := by
  have hD := h.nonneg
  have hd := allocatedDensityLog_le_envelope B h hp
  have hd0 := (allocatedDensityLog_bounds (G := G) B α O hp).1
  have ha := h.axes
  have hc := h.cube
  have ht := h.tuples
  dsimp only [scalarTupleToleranceLog, maskedJointTupleLog, scalarCubeGridRatioLog,
    allocatedTupleEnvelope]
  push_cast
  gcongr

theorem allocatedJointLengthLog_le_envelope (he : 0 ≤ e) :
    allocatedJointLengthLog (G := G) B α O p e ≤ allocatedJointLengthEnvelope m D p e := by
  have ha := allocatedJointAccuracyLog_le_envelope B h hp (e := e)
  have hf := allocatedKernelReplacementLog_le_envelope B h hp
    (e := allocatedJointAccuracyLog (G := G) B α O p e)
  have hl : allocatedKernelReplacementLog (G := G) B α O p
      (allocatedJointAccuracyLog (G := G) B α O p e) ≤
      (m : ℝ)*allocatedFrontEnvelope m D p (allocatedAccuracyEnvelope m D p e) := by
    apply hf.trans
    dsimp only [allocatedFrontEnvelope]
    gcongr
  have hr := allocatedTupleLog_le_envelope B h hp (e := e)
  have hD := h.nonneg
  have hd := allocatedDensityEnvelope_nonneg m hD hp
  have hi := kernelInverseEnvelope_nonneg hD hp
  have hf0 : 0 ≤ (m : ℝ)*allocatedFrontEnvelope m D p (allocatedAccuracyEnvelope m D p e) := by
    dsimp only [allocatedFrontEnvelope, allocatedKernelEnvelope, allocatedAccuracyEnvelope]
    positivity
  have ht0 : 0 ≤ allocatedTupleEnvelope m D p e := by
    dsimp only [allocatedTupleEnvelope]
    positivity
  unfold allocatedJointLengthLog allocatedJointLengthEnvelope
  exact max_le (hl.trans (le_add_of_nonneg_right ht0)) (hr.trans (le_add_of_nonneg_left hf0))

theorem allocatedTestLengthLog_le_envelope (he : 0 ≤ e) :
    allocatedJointLengthLog (G := G) B α O p (allocatedJetTestLog (G := G) B α O p e) ≤
      allocatedTestLengthEnvelope m D p e := by
  have ht := allocatedJetTestLog_le_envelope B h hp (e := e)
  have hj := allocatedJointLengthLog_le_envelope B h hp
    (allocatedJetTestLog_nonneg (G := G) B α O hp he)
  apply hj.trans
  dsimp only [allocatedTestLengthEnvelope, allocatedJointLengthEnvelope, allocatedFrontEnvelope,
    allocatedAccuracyEnvelope, allocatedTupleEnvelope]
  gcongr

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

noncomputable def comparisonProfileBound : ℕ := ⌈(probabilityProfileLipschitz : ℝ)⌉₊+1

noncomputable def allocatedComparisonDimension {A : Type*} [Semiring A] (m : ℕ) (p : A) : A :=
  (m+1 : ℕ)+p+((m+1 : ℕ)*(p+1)^(m+1)+1)+(2^(m+1) : ℕ)+
    (m+2 : ℕ)*p+(2*m : ℕ)*p+(2*m : ℕ)*p*(2^(m+1) : ℕ)+comparisonProfileBound

theorem allocatedComparisonDimension_bounds (m : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    let D := allocatedComparisonDimension m p
    0 ≤ D ∧ ((m+1 : ℕ) : ℝ) ≤ D ∧ p ≤ D ∧ ((2^(m+1) : ℕ) : ℝ) ≤ D ∧
      geometricSiteBudget m 0 p ≤ D ∧ ((m+2 : ℕ) : ℝ)*p ≤ D ∧
      ((2*m : ℕ) : ℝ)*p ≤ D ∧ ((2*m : ℕ) : ℝ)*p*(2^(m+1) : ℕ) ≤ D ∧
      (comparisonProfileBound : ℝ) ≤ D := by
  have hC : 0 ≤ ((m+1 : ℕ) : ℝ)*(p+1)^(m+1)+1 := by positivity
  have hpa : 0 ≤ ((m+2 : ℕ) : ℝ)*p := by positivity
  have ha : 0 ≤ ((2*m : ℕ) : ℝ)*p := by positivity
  have ho : 0 ≤ ((2*m : ℕ) : ℝ)*p*(2^(m+1) : ℕ) := by positivity
  have hm : (0 : ℝ) ≤ (m+1 : ℕ) := Nat.cast_nonneg _
  have hq : (0 : ℝ) ≤ (2^(m+1) : ℕ) := Nat.cast_nonneg _
  have hf : (0 : ℝ) ≤ comparisonProfileBound := Nat.cast_nonneg _
  dsimp only [allocatedComparisonDimension]
  simp only [geometricSiteBudget, pow_zero]
  push_cast at *
  constructor
  · positivity
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]

theorem allocatedPrincipalIndex_card_le_variables :
    Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) ≤
      Fintype.card (LayerSamplerVariables G I n B) := by
  change _ ≤ Fintype.card (G ⊕ PrincipalTupleIndex B (layerSamplerDegree I n))
  rw [Fintype.card_sum]
  omega

theorem allocatedKernelVariables_card_le_variables :
    Fintype.card G ≤ Fintype.card (LayerSamplerVariables G I n B) := by
  change _ ≤ Fintype.card (G ⊕ PrincipalTupleIndex B (layerSamplerDegree I n))
  rw [Fintype.card_sum]
  omega

theorem allocatedJointParameter_card (α : Type*) [Fintype α] :
    Fintype.card (JointBlockParameter B (layerSamplerDegree I n) α) =
      Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n))*(Fintype.card α+1) := by
  simp only [JointBlockParameter, BlockParameter, PrincipalTupleIndex, Fintype.card_sigma,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem allocatedAxes_card_le {p : ℝ}
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p) :
    (Fintype.card (LayerSamplerAxis I n) : ℝ) ≤ ((2*m : ℕ) : ℝ)*p := by
  calc
    _ = ∑ j : Fin m, ((Fintype.card (I j) : ℝ)+(n j : ℝ)) := by
      simp only [LayerSamplerAxis, Fintype.card_sigma, Fintype.card_sum, Fintype.card_fin,
        Nat.cast_sum, Nat.cast_add]
    _ ≤ ∑ _ : Fin m, (p+p) := Finset.sum_le_sum (fun j _ => add_le_add (hI j) (hn j))
    _ = _ := by simp; ring

theorem allocatedComparisonDimensions_of_primitive
    {α : Type*} [Fintype α] {O : Fin m → Type*} [∀ j, Fintype (O j)]
    (rows : ∀ j, O j → Finset α) (hq : Fintype.card α ≤ m+1)
    (hinj : ∀ j, Function.Injective (rows j)) {p : ℝ} (hp : 0 ≤ p)
    (hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p) :
    AllocatedComparisonDimensions (G := G) B α O (allocatedComparisonDimension m p) := by
  obtain ⟨hD, hm, hpD, hqD, hCD, hpaD, haD, hoD, hfD⟩ := allocatedComparisonDimension_bounds m hp
  have hqreal : (Fintype.card α : ℝ) ≤ (m+1 : ℕ) := Nat.cast_le.mpr hq
  have hrow (j : Fin m) : Fintype.card (O j) ≤ 2^(m+1) := by
    have hc := Fintype.card_le_of_injective (rows j) (hinj j)
    rw [Fintype.card_finset] at hc
    exact hc.trans (Nat.pow_le_pow_right (by omega) hq)
  have htuple : (Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) : ℝ) ≤ p :=
    (Nat.cast_le.mpr (allocatedPrincipalIndex_card_le_variables (G := G) B)).trans hK
  have haxes := allocatedAxes_card_le (I := I) (n := n) hI hn
  refine ⟨hD, (Nat.cast_le.mpr (Nat.le_succ m)).trans hm,
    (Nat.cast_le.mpr (allocatedKernelVariables_card_le_variables (G := G) B)).trans (hK.trans hpD),
    hqreal.trans hm, haxes.trans haD, htuple.trans hpD, ?_, ?_,
    fun j => (Nat.cast_le.mpr (hrow j)).trans hqD, ?_, ?_⟩
  · rw [allocatedJointParameter_card, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    apply le_trans _ hpaD
    calc
      _ ≤ p*((m+1 : ℕ)+1) :=
        mul_le_mul htuple (by linarith) (by positivity) hp
      _ = _ := by push_cast; ring
  · apply le_trans _ hoD
    calc
      _ = ∑ a : LayerSamplerAxis I n, (Fintype.card (O a.1) : ℝ) := by
        simp only [Fintype.card_sigma, Nat.cast_sum]
      _ ≤ ∑ _ : LayerSamplerAxis I n, ((2^(m+1) : ℕ) : ℝ) :=
        Finset.sum_le_sum (fun a _ => Nat.cast_le.mpr (hrow a.1))
      _ = (Fintype.card (LayerSamplerAxis I n) : ℝ)*(2^(m+1) : ℕ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right haxes (Nat.cast_nonneg _)
  · intro j
    exact (boundedCoefficientExponent_card_le_geometricSiteBudget m 0
      (Nat.succ_le_of_lt j.isLt) hp hK).trans hCD
  · apply le_trans _ hfD
    exact (Nat.le_ceil _).trans (by unfold comparisonProfileBound; push_cast; linarith)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators

def allocatedWitnessScaleLog (P Qw : ℝ) : ℝ :=
  allocatedScaleLog P + P ^ 2 * Qw

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)

theorem exists_allocatedWitnessScale_of_bounded_source
    (R σ : Fin m → ℝ) (S0 : LayerSamplerScale (G := G) B U b R σ)
    {α : Type*} [Fintype α] {O : Fin m → Type*} [∀ j, Fintype (O j)]
    {D P W Qw : ℝ}
    (hdim : AllocatedComparisonDimensions (G := G) B α O D)
    (hDQ : D ≤ P) (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
    (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hS0 : (S0.value : ℝ) ≤ Real.exp P)
    (hW : 1 ≤ W) (hQw : 0 ≤ Qw) (hWexp : W ≤ Real.exp Qw) :
    ∃ S : LayerSamplerScale (G := G) B U b R σ,
      S0.value ≤ S.value ∧
      (S.value : ℝ) ≤ Real.exp (allocatedWitnessScaleLog P Qw) ∧
      ∀ j i, S.value ^ (j.val + 1) < basisAxisScale (b j) i →
        8 * (probabilityProfileLipschitz : ℝ) * W ≤
          (layerSamplerGapWidth (G := G) B R ⟨j, i⟩ / 2) *
            ((basisAxisScale (b j) i : ℝ) / (S.value : ℝ) ^ (j.val + 1)) := by
  have hP : 0 ≤ P := hdim.nonneg.trans hDQ
  have hm : (m : ℝ) ≤ P := hdim.degree.trans hDQ
  have hn (j : Fin m) : (n j : ℝ) ≤ P := by
    have hi : Function.Injective (fun i : Fin (n j) =>
        (⟨j, Sum.inr i⟩ : LayerSamplerAxis I n)) := by
      intro a b hab
      simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and, Sum.inr.injEq] using hab
    have hc := Fintype.card_le_of_injective _ hi
    exact (Nat.cast_le.mpr (by simpa only [Fintype.card_fin] using hc)).trans
      (hdim.axes.trans hDQ)
  have haxes : (Fintype.card (Σ j : Fin m, Fin (n j)) : ℝ) ≤ P ^ 2 := by
    calc
      _ = ∑ j : Fin m, (n j : ℝ) := by simp [Fintype.card_sigma, Nat.cast_sum]
      _ ≤ ∑ _j : Fin m, P := Finset.sum_le_sum (fun j _ => hn j)
      _ = (m : ℝ) * P := by simp
      _ ≤ P ^ 2 := by nlinarith
  have hA : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P :=
    (hdim.profile.trans hDQ).trans (by linarith [Real.add_one_le_exp P])
  obtain ⟨ht, hg⟩ := layerSamplerWidths_inverse_exp_bounds B R σ hP hR hσ hRi hσi
    (fun j => (hdim.coefficients j).trans hDQ)
  have hbound := layerSamplerWitnessScaleBound_exp_bound B R σ hR hσ S0.value
    (lt_of_lt_of_le zero_lt_one hW) hP (show 0 ≤ 4 * (P + 8) by positivity)
    (show 0 ≤ 4 * (P + 8) by positivity) hQw hA hS0 ht hg hWexp
  obtain ⟨S, hle, hS, hwidth⟩ :=
    exists_layerSamplerWitnessScale (G := G) B U b R σ hR hσ S0.value hW
  refine ⟨S, hle, (Nat.cast_le.mpr hS).trans (hbound.trans ?_), hwidth⟩
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ (P + 4 * (P + 8) + 17) + P ^ 2 * (P + (4 * (P + 8) + Qw) + 17) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right haxes
        (show 0 ≤ P + (4 * (P + 8) + Qw) + 17 by positivity))
    _ = allocatedWitnessScaleLog P Qw := by
      unfold allocatedWitnessScaleLog allocatedScaleLog
      ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]

theorem allocatedComparisonDimensions_of_primitive_with_cutoff_unboosted
    (d : ℕ) {α : Type*} [Fintype α] {O : Fin m → Type*} [∀ j, Fintype (O j)]
    (rows : ∀ j, O j → Finset α) (hq : Fintype.card α ≤ d+1)
    (hinj : ∀ j, Function.Injective (rows j)) {p : ℝ} (hp : 0 ≤ p)
    (hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p) :
    AllocatedComparisonDimensions (G := G) B α O
      (allocatedComparisonDimension (max m d) p) := by
  let M := max m d
  have hmM : m ≤ M := Nat.le_max_left _ _
  have hdM : d ≤ M := Nat.le_max_right _ _
  have hqM : Fintype.card α ≤ M+1 := hq.trans (Nat.add_le_add_right hdM 1)
  obtain ⟨hD, hM, hpD, hqD, hCD, hpaD, haD, hoD, hfD⟩ :=
    allocatedComparisonDimension_bounds M hp
  have hqreal : (Fintype.card α : ℝ) ≤ (M+1 : ℕ) := Nat.cast_le.mpr hqM
  have hrow (j : Fin m) : Fintype.card (O j) ≤ 2^(M+1) := by
    have hc := Fintype.card_le_of_injective (rows j) (hinj j)
    rw [Fintype.card_finset] at hc
    exact hc.trans (Nat.pow_le_pow_right (by omega) hqM)
  have htuple : (Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) : ℝ) ≤ p :=
    (Nat.cast_le.mpr (allocatedPrincipalIndex_card_le_variables (G := G) B)).trans hK
  have haxes : (Fintype.card (LayerSamplerAxis I n) : ℝ) ≤ ((2*M : ℕ) : ℝ)*p := by
    apply (allocatedAxes_card_le (I := I) (n := n) hI hn).trans
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.mul_le_mul_left 2 hmM)) hp
  refine ⟨hD, (Nat.cast_le.mpr (hmM.trans (Nat.le_succ M))).trans hM,
    (Nat.cast_le.mpr (allocatedKernelVariables_card_le_variables (G := G) B)).trans (hK.trans hpD),
    hqreal.trans hM, haxes.trans haD, htuple.trans hpD, ?_, ?_,
    fun j => (Nat.cast_le.mpr (hrow j)).trans hqD, ?_, ?_⟩
  · rw [allocatedJointParameter_card, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    apply le_trans _ hpaD
    calc
      _ ≤ p*((M+1 : ℕ)+1) :=
        mul_le_mul htuple (by linarith) (by positivity) hp
      _ = _ := by push_cast; ring
  · apply le_trans _ hoD
    calc
      _ = ∑ a : LayerSamplerAxis I n, (Fintype.card (O a.1) : ℝ) := by
        simp only [Fintype.card_sigma, Nat.cast_sum]
      _ ≤ ∑ _ : LayerSamplerAxis I n, ((2^(M+1) : ℕ) : ℝ) :=
        Finset.sum_le_sum (fun a _ => Nat.cast_le.mpr (hrow a.1))
      _ = (Fintype.card (LayerSamplerAxis I n) : ℝ)*(2^(M+1) : ℕ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right haxes (Nat.cast_nonneg _)
  · intro j
    exact (boundedCoefficientExponent_card_le_geometricSiteBudget M 0
      ((Nat.succ_le_of_lt j.isLt).trans hmM) hp hK).trans hCD
  · apply le_trans _ hfD
    exact (Nat.le_ceil _).trans (by unfold comparisonProfileBound; push_cast; linarith)

theorem allocatedComparisonDimensions_of_primitive_with_cutoff
    (d : ℕ) {α : Type*} [Fintype α] {O : Fin m → Type*} [∀ j, Fintype (O j)]
    (rows : ∀ j, O j → Finset α) (hq : Fintype.card α ≤ d+1)
    (hinj : ∀ j, Function.Injective (rows j)) {p : ℝ} (hp : 0 ≤ p)
    (hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p) :
    AllocatedComparisonDimensions (G := G) B α O
      (allocatedComparisonDimension (max m d) (p+(d+1 : ℕ))) := by
  have hpp : p ≤ p+(d+1 : ℕ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  exact allocatedComparisonDimensions_of_primitive_with_cutoff_unboosted B d rows hq hinj
    (hp.trans hpp) (hK.trans hpp) (fun j => (hI j).trans hpp) (fun j => (hn j).trans hpp)

theorem allocatedComparisonDimensions_of_primitive_withCutoff
    {d : ℕ} {α : Type*} [Fintype α] {O : Fin m → Type*} [∀ j, Fintype (O j)]
    (rows : ∀ j, O j → Finset α) (hq : Fintype.card α ≤ d+1)
    (hinj : ∀ j, Function.Injective (rows j)) {p : ℝ} (hp : 0 ≤ p)
    (hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p) :
    AllocatedComparisonDimensions (G := G) B α O
      (allocatedComparisonDimension (max m d) p) :=
  allocatedComparisonDimensions_of_primitive_with_cutoff_unboosted B d rows hq hinj hp hK hI hn

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, IsEmpty (I j)]
variable {n : Fin m → ℕ} [∀ j, IsEmpty (Fin (n j))]
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]

theorem emptyLayerSamplerVariables_card :
    Fintype.card (LayerSamplerVariables G I n B) = Fintype.card G := by
  simp only [LayerSamplerVariables, SamplerTupleIndex, Fintype.card_sum]
  have hzero : Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) = 0 := by
    let : IsEmpty (PrincipalTupleIndex B (layerSamplerDegree I n)) :=
      ⟨fun a => a.1.2.elim isEmptyElim isEmptyElim⟩
    exact Fintype.card_eq_zero
  rw [hzero, Nat.add_zero]

theorem emptyLayerCoefficientCount_le (j : Fin m) :
    (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      (j.val + 1)) : ℝ) ≤ allocatedComparisonDimension m (Fintype.card G : ℝ) := by
  have hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤
      (Fintype.card G : ℝ) := by rw [emptyLayerSamplerVariables_card B]
  exact (boundedCoefficientExponent_card_le_geometricSiteBudget m 0
    (Nat.succ_le_of_lt j.isLt) (Nat.cast_nonneg _) hvars).trans
    (allocatedComparisonDimension_bounds m (Nat.cast_nonneg (Fintype.card G))).2.2.2.2.1

theorem emptyLayerCoefficientCount_le_exp (j : Fin m) :
    4 * ((Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      (j.val + 1)) : ℝ) + 1) ≤
        Real.exp (allocatedComparisonDimension m (Fintype.card G : ℝ) + 4) := by
  have hcount := emptyLayerCoefficientCount_le (G := G) B j
  have hcountExp : (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      (j.val + 1)) : ℝ) + 1 ≤
        Real.exp (allocatedComparisonDimension m (Fintype.card G : ℝ)) := by
    linarith [Real.add_one_le_exp (allocatedComparisonDimension m (Fintype.card G : ℝ))]
  calc
    _ ≤ 4 * Real.exp (allocatedComparisonDimension m (Fintype.card G : ℝ)) := by
      gcongr
    _ ≤ Real.exp 4 * Real.exp (allocatedComparisonDimension m (Fintype.card G : ℝ)) := by
      exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (4 : ℝ)])
        (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule
open scoped BigOperators

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)

theorem exists_allocatedWitnessScale_with_late_floor
    (R σ : Fin m → ℝ) (S0 : LayerSamplerScale (G := G) B U b R σ) (Lmin : ℕ)
    {α : Type*} [Fintype α] {O : Fin m → Type*} [∀ j, Fintype (O j)]
    {D P W Qw Pmin : ℝ}
    (hdim : AllocatedComparisonDimensions (G := G) B α O D)
    (hDP : D ≤ P) (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
    (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hS0 : (S0.value : ℝ) ≤ Real.exp P)
    (hW : 1 ≤ W) (hQw : 0 ≤ Qw) (hWexp : W ≤ Real.exp Qw)
    (hPmin : 0 ≤ Pmin) (hLmin : (Lmin : ℝ) ≤ Real.exp Pmin) :
    ∃ S : LayerSamplerScale (G := G) B U b R σ,
      S0.value ≤ S.value ∧ Lmin ≤ S.value ∧
      (S.value : ℝ) ≤ Real.exp (allocatedWitnessScaleLog P Qw + (1 + P ^ 2) * Pmin) ∧
      ∀ j i, S.value ^ (j.val + 1) < basisAxisScale (b j) i →
        8 * (probabilityProfileLipschitz : ℝ) * W ≤
          (layerSamplerGapWidth (G := G) B R ⟨j, i⟩ / 2) *
            ((basisAxisScale (b j) i : ℝ) / (S.value : ℝ) ^ (j.val + 1)) := by
  have hP : 0 ≤ P := hdim.nonneg.trans hDP
  have hm : (m : ℝ) ≤ P := hdim.degree.trans hDP
  have hn (j : Fin m) : (n j : ℝ) ≤ P := by
    have hi : Function.Injective (fun i : Fin (n j) =>
        (⟨j, Sum.inr i⟩ : LayerSamplerAxis I n)) := by
      intro a b hab
      simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and, Sum.inr.injEq] using hab
    have hc := Fintype.card_le_of_injective _ hi
    exact (Nat.cast_le.mpr (by simpa only [Fintype.card_fin] using hc)).trans
      (hdim.axes.trans hDP)
  have haxes : (Fintype.card (Σ j : Fin m, Fin (n j)) : ℝ) ≤ P ^ 2 := by
    calc
      _ = ∑ j : Fin m, (n j : ℝ) := by simp [Fintype.card_sigma, Nat.cast_sum]
      _ ≤ ∑ _j : Fin m, P := Finset.sum_le_sum (fun j _ => hn j)
      _ = (m : ℝ) * P := by simp
      _ ≤ P ^ 2 := by nlinarith
  have hA0 : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P :=
    (hdim.profile.trans hDP).trans (by linarith [Real.add_one_le_exp P])
  have hA : (probabilityProfileLipschitz : ℝ) ≤ Real.exp (P + Pmin) :=
    hA0.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right hPmin))
  have hL : ((max S0.value Lmin : ℕ) : ℝ) ≤ Real.exp (P + Pmin) := by
    rw [Nat.cast_max]
    exact max_le
      (hS0.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right hPmin)))
      (hLmin.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left hP)))
  obtain ⟨ht, hg⟩ := layerSamplerWidths_inverse_exp_bounds B R σ hP hR hσ hRi hσi
    (fun j => (hdim.coefficients j).trans hDP)
  have hbound := layerSamplerWitnessScaleBound_exp_bound B R σ hR hσ (max S0.value Lmin)
    (lt_of_lt_of_le zero_lt_one hW) (add_nonneg hP hPmin)
    (show 0 ≤ 4 * (P + 8) by positivity)
    (show 0 ≤ 4 * (P + 8) by positivity) hQw hA hL ht hg hWexp
  obtain ⟨S, hlo, hhi, hprincipal⟩ :=
    exists_layerSamplerWitnessScale (G := G) B U b R σ hR hσ (max S0.value Lmin) hW
  refine ⟨S, (le_max_left _ _).trans hlo, (le_max_right _ _).trans hlo,
    (Nat.cast_le.mpr hhi).trans (hbound.trans ?_), hprincipal⟩
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ (P + Pmin + 4 * (P + 8) + 17) +
        P ^ 2 * (P + Pmin + (4 * (P + 8) + Qw) + 17) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right haxes (by positivity))
    _ = allocatedWitnessScaleLog P Qw + (1 + P ^ 2) * Pmin := by
      unfold allocatedWitnessScaleLog allocatedScaleLog
      ring

theorem exists_allocatedWitnessScale_with_exponential_floor
    (R σ : Fin m → ℝ) (S0 : LayerSamplerScale (G := G) B U b R σ)
    {α : Type*} [Fintype α] {O : Fin m → Type*} [∀ j, Fintype (O j)]
    {D P W Qw Pmin : ℝ}
    (hdim : AllocatedComparisonDimensions (G := G) B α O D)
    (hDP : D ≤ P) (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
    (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hS0 : (S0.value : ℝ) ≤ Real.exp P)
    (hW : 1 ≤ W) (hQw : 0 ≤ Qw) (hWexp : W ≤ Real.exp Qw)
    (hPmin : 0 ≤ Pmin) :
    ∃ S : LayerSamplerScale (G := G) B U b R σ,
      S0.value ≤ S.value ∧ Real.exp Pmin ≤ (S.value : ℝ) ∧
      (S.value : ℝ) ≤ Real.exp (allocatedWitnessScaleLog P Qw + (1 + P ^ 2) * (Pmin + 1)) ∧
      ∀ j i, S.value ^ (j.val + 1) < basisAxisScale (b j) i →
        8 * (probabilityProfileLipschitz : ℝ) * W ≤
          (layerSamplerGapWidth (G := G) B R ⟨j, i⟩ / 2) *
            ((basisAxisScale (b j) i : ℝ) / (S.value : ℝ) ^ (j.val + 1)) := by
  obtain ⟨S, hS0S, hfloor, hS, hprincipal⟩ :=
    exists_allocatedWitnessScale_with_late_floor B U b R σ S0 ⌈Real.exp Pmin⌉₊
      hdim hDP hR hσ hRi hσi hS0 hW hQw hWexp
      (show 0 ≤ Pmin + 1 by linarith)
      (natCeil_le_exp_succ (Real.exp_nonneg Pmin) hPmin le_rfl)
  exact ⟨S, hS0S, (Nat.le_ceil _).trans (Nat.cast_le.mpr hfloor), hS, hprincipal⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators Classical

variable {m : ℕ} {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))

include U b o

theorem allocatedAmbientDimension_eq (j : Fin m) :
    Fintype.card (I j) + n j = Fintype.card (J j) := by
  have h := (euclideanSubspace (U j)).finrank_add_finrank_orthogonal
  rw [finrank_eq_card_basis (o j).toBasis, finrank_eq_card_basis (b j), finrank_euclideanSpace] at h
  simpa only [Fintype.card_fin] using h

theorem allocatedAmbientDimension_le_axes (j : Fin m) :
    Fintype.card (J j) ≤ Fintype.card (LayerSamplerAxis I n) := by
  rw [← allocatedAmbientDimension_eq U b o j]
  have h := Finset.single_le_sum (f := fun i : Fin m => Fintype.card (I i ⊕ Fin (n i)))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  simpa only [LayerSamplerAxis, Fintype.card_sigma, Fintype.card_sum, Fintype.card_fin] using h

theorem allocatedLatticeDimension_eq
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (j : Fin m) : Fintype.card (Q j) = Fintype.card (I j) := by
  have h := standardLatticeCoordinates_card (euclideanSubspace (U j)) (bW j) (b j) (hb j)
  rw [Fintype.card_sum, Fintype.card_fin, ← allocatedAmbientDimension_eq U b o j] at h
  omega

theorem allocatedProfile_dimensions
    {G : Type*} [Fintype G] (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {α : Type*} [Fintype α] {O : Fin m → Type*} [∀ j, Fintype (O j)]
    {D : ℝ} (hd : AllocatedComparisonDimensions (G := G) B α O D)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))) :
    (∀ j, (Fintype.card (J j) : ℝ) ≤ D) ∧ (∀ j, (Fintype.card (Q j) : ℝ) ≤ D) := by
  have hJ (j) : (Fintype.card (J j) : ℝ) ≤ D :=
    (Nat.cast_le.mpr (allocatedAmbientDimension_le_axes U b o j)).trans hd.axes
  exact ⟨hJ, fun j => (Nat.cast_le.mpr (coefficientLatticeBasis_card_le U b hb bW j)).trans (hJ j)⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.AllocatedErrorStandardFourier
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {α : Type*} [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable (rows : ∀ j, O j → Finset α)

theorem exists_allocated_error_fourier (η A : ℝ≥0) (C V : Fin m → ℝ≥0)
    (hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    {δ P : ℝ} (hδ : 0 < δ) (hP : 0 ≤ P)
    (hdim : (Fintype.card (JetAmbientIndex O J) : ℝ) ≤ P)
    (hLip : (allocatedErrorKernelLip B U b S (O := O) η A C V : ℝ) ≤ Real.exp P)
    (hδP : δ⁻¹ ≤ Real.exp P) :
    ∃ (F : Type) (inst : Fintype F), letI := inst
    ∃ (frequency : F → JetAmbientIndex O J → ℤ) (c : F → ℂ),
      (Fintype.card F : ℝ) ≤ Real.exp (2 * P * (2 * P + 2) ^ 4) ∧
      (∀ a i, |(frequency a i : ℝ)| ≤ Real.exp ((2 * P + 2) ^ 4)) ∧
      (∑ a, ‖c a‖) ≤ Real.exp (2 * P * (2 * P + 2) ^ 4) *
        allocatedErrorKernelCap B U b S (O := O) η A V ∧
      ∀ y, ‖(allocatedErrorTorusKernel B U b S o hR hσ x u v rows η A y : ℂ) -
        ∑ a, c a * ∏ i, CircleFourier.character (frequency a i • y i)‖ ≤ δ := by
  have h := allocatedErrorTorusKernel_bounds B U b S o hR hσ x u v rows η A C V hC hV
  have hl : LipschitzWith (allocatedErrorKernelLip B U b S (O := O) η A C V)
      (fun y => (allocatedErrorTorusKernel B U b S o hR hσ x u v rows η A y : ℂ)) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    rw [Complex.isometry_ofReal.dist_eq]
    exact h.2.dist_le_mul y z
  exact exists_ambient_torus_fourier_approximation _ _ _ hl
    (fun y => by simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h.1 y).1] using (h.1 y).2)
    hδ hP hdim hLip hδP

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

theorem allocatedCoefficientError_fourier_upper
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d period : ℕ) [NeZero d] [NeZero period]
    (hperiod : ∀ j, integerScalarLattice (O j) (period : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (η : ℝ≥0) (C V : Fin m → ℝ≥0)
    (hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    {F : Type*} [Fintype F] (frequency : F → JetAmbientIndex O J → ℤ) (c : F → ℂ) {δ : ℝ}
    (happrox : ∀ y, ‖(allocatedErrorTorusKernel B U b S o hR hσ x u v rows η
      (Real.toNNReal (coefficientDeckPeriodCap O Q period)) y : ℂ) -
        ∑ a, c a * ∏ i, CircleFourier.character (frequency a i • y i)‖ ≤ δ)
    (y : EuclideanJetLayers U O) :
    restrictedChartDensity (mixedCoveredJetChart U o b hb bW d)
      (mixedCoveredJetRegion (O := O) (E := Q) U o b d (fun j _ => standardLatticeClosedQuarterBox (J j)))
      1 (fun z : MixedCoveredJetSource I O Q n d =>
        allocatedCoveredFixedFactor B U b hR hσ S x u v rows Q d z.1 z.2 *
          ((η : ℝ) / (∏ a, allocatedLongJetOutputScale B U b S (O := O) a))) y ≤
      (∑ a, c a * ∏ i, CircleFourier.character (frequency a i • coveredJetAmbientTorus U d y i)).re + δ := by
  have h := allocatedCoefficientError_le_majorant B U b S o hR hσ x u v rows hb bW d period hperiod η C V hC hV y
  have hnorm := happrox (coveredJetAmbientTorus U d y)
  have hre := (Complex.re_le_norm _).trans hnorm
  simp only [Complex.sub_re, Complex.ofReal_re] at hre
  dsimp only [allocatedCoefficientErrorMajorant] at h
  exact h.trans (by linarith)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.BooleanCubeKernel

open Module Submodule VectorPolynomial
open scoped BigOperators Classical NNReal

variable {m q : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {α : Type*} [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable (rows : ∀ j : Fin m, BoundedBooleanJet (Fin q) (j.val + 1) → Finset α)

local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin q) ((j : ℕ) + 1))

theorem exists_allocated_error_standard_fourier (d : ℕ) (η A : ℝ≥0) (C V : Fin m → ℝ≥0)
    (hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    {δ P : ℝ} (hδ : 0 < δ) (hP : 0 ≤ P)
    (hdim : (Fintype.card (JetAmbientIndex jets J) : ℝ) ≤ P)
    (hLip : (allocatedErrorKernelLip B U b S (O := jets) η A C V : ℝ) ≤ Real.exp P)
    (hδP : δ⁻¹ ≤ Real.exp P) :
    ∃ (F : Type) (inst : Fintype F), letI := inst
    ∃ (frequency : F → ∀ j, (Fin q →₀ ℕ) → J j → ℤ) (c : F → ℂ),
      (Fintype.card F : ℝ) ≤ Real.exp (2 * P * (2 * P + 2) ^ 4) ∧
      (∀ a j e, e.degree ≤ j.val + 1 → ∀ i,
        |(frequency a j e i : ℝ)| ≤ Real.exp ((2 * P + 2) ^ 4) * d) ∧
      (∑ a, ‖c a‖) ≤ Real.exp (2 * P * (2 * P + 2) ^ 4) *
        allocatedErrorKernelCap B U b S (O := jets) η A V ∧
      ∀ y, ‖(allocatedCoefficientErrorMajorant B U b S o hR hσ x u v rows η A d
        (standardPhysicalJetMap U y) : ℂ) - coefficientTorusFourierSum U frequency c y‖ ≤ δ := by
  obtain ⟨F, inst, frequency, c, hcard, hfreq, hsum, herr⟩ :=
    exists_allocated_error_fourier B U b S o hR hσ x u v rows η A C V hC hV hδ hP hdim hLip hδP
  let _ := inst
  refine ⟨F, inst, fun a => standardJetFrequency d (frequency a), c, hcard, ?_, hsum, ?_⟩
  · intro a j e he i
    exact standardJetFrequency_bound d (frequency a) (hfreq a) j e he i
  · intro y
    change ‖(allocatedErrorTorusKernel B U b S o hR hσ x u v rows η A
      (coveredJetAmbientTorus U d (standardPhysicalJetMap U y)) : ℂ) -
        ∑ a, c a * coefficientTorusCharacter U (standardJetFrequency d (frequency a)) y‖ ≤ δ
    simpa only [standardJetFrequency_character] using
      herr (coveredJetAmbientTorus U d (standardPhysicalJetMap U y))

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedProbabilityMajorantMass
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (p : ∀ a : {a // allocatedGridAxis (I := I) U b S.value a}, PMF (CoefficientJetAxisRow O a.val))

noncomputable def allocatedProbabilityAmbientKernel (η A : ℝ≥0) (z : JetAmbientIndex O J → ℝ) : ℝ :=
  (η : ℝ) * A *
    (∏ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ^ Fintype.card (O j)) *
    (smallBoxCutoff z * allocatedProbabilityGridInterpolation B U b S p
      (allocatedGridAmbientCoordinates B U b S o z))

theorem allocatedProbabilityAmbientKernel_support (η A : ℝ≥0) (z : JetAmbientIndex O J → ℝ)
    (hz : allocatedProbabilityAmbientKernel B U b S o p η A z ≠ 0) :
    ∀ i, |z i| < 1 / 2 := by
  apply smallBoxCutoff_support z
  intro he
  exact hz (by simp only [allocatedProbabilityAmbientKernel, he, zero_mul, mul_zero])

theorem allocatedProbabilityAmbientKernel_quarter (η A : ℝ≥0)
    (z : ∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ))
    (hz : ∀ i, |mixedJetAmbientPoint U b o z i| ≤ 1 / 4) :
    allocatedProbabilityAmbientKernel B U b S o p η A (mixedJetAmbientPoint U b o z) =
      (η : ℝ) * A *
      (∏ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ^ Fintype.card (O j)) *
      allocatedProbabilityGridInterpolation B U b S p
        (allocatedGridNormalizedRows B U b S (fun a => coefficientJetAxisEquiv O I n z a.val)) := by
  rw [allocatedProbabilityAmbientKernel, smallBoxCutoff_one _ hz, one_mul,
    allocatedGridAmbientCoordinates_point]

theorem allocatedProbabilityAmbientKernel_bounds (η A : ℝ≥0) (C V : Fin m → ℝ≥0)
    (hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j) :
    let K : ℝ≥0 := (S.value : ℝ≥0) ^ (layerTailDegree m + 1)
    let D := Fintype.card (Σ a : LayerSamplerAxis I n, O a.1)
    let N := Fintype.card {a // allocatedGridAxis (I := I) U b S.value a}
    let M : ℝ≥0 := (K ^ D) ^ N
    let L : ℝ≥0 := N * (D * (2 * K ^ 2) * K ^ D) * M
    let W : ℝ≥0 := η * A * ∏ j, V j ^ Fintype.card (O j)
    (∀ z, 0 ≤ allocatedProbabilityAmbientKernel B U b S o p η A z ∧
      allocatedProbabilityAmbientKernel B U b S o p η A z ≤ W * M) ∧
    LipschitzWith (W * (L * (∑ j, C j * Fintype.card (J j)) + M * 8))
      (allocatedProbabilityAmbientKernel B U b S o p η A) := by
  intro K D N M L W
  let F := allocatedProbabilityGridInterpolation B U b S p
  let c : ℝ := (η : ℝ) * A *
    ∏ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ^ Fintype.card (O j)
  have hc0 : 0 ≤ c := mul_nonneg (mul_nonneg η.coe_nonneg A.coe_nonneg)
    (Finset.prod_nonneg (fun j _ => pow_nonneg (hV j).1 _))
  have hc : c ≤ W := by
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg η.coe_nonneg A.coe_nonneg)
    exact_mod_cast Finset.prod_le_prod₀ (fun j _ => pow_nonneg (hV j).1 _)
      (fun j _ => pow_le_pow_left₀ (hV j).1 (hV j).2 _)
  have hf := allocatedProbabilityGridInterpolation_uniform_bounds B U b S p
  have hf0 (z) : 0 ≤ F z := (hf.1 z).1
  have hfcap (z) : |F z| ≤ (M : ℝ) := by
    rw [abs_of_nonneg (hf0 z)]
    simpa only [M, K, D, N, NNReal.coe_pow] using (hf.1 z).2
  have hfl : LipschitzWith (L * (∑ j, C j * Fintype.card (J j)))
      (fun z => F (allocatedGridAmbientCoordinates B U b S o z)) :=
    hf.2.comp (allocatedGridAmbientCoordinates_lipschitz B U b S o C hC)
  have hcut := smallBoxCutoff_mul_lipschitz _ hfl
    (fun z => hfcap (allocatedGridAmbientCoordinates B U b S o z))
  have hcut0 (z : JetAmbientIndex O J → ℝ) :
      0 ≤ smallBoxCutoff z * F (allocatedGridAmbientCoordinates B U b S o z) :=
    mul_nonneg (smallBoxCutoff_range z).1 (hf0 _)
  have hcutcap (z : JetAmbientIndex O J → ℝ) :
      |smallBoxCutoff z * F (allocatedGridAmbientCoordinates B U b S o z)| ≤ (M : ℝ) := by
    rw [abs_of_nonneg (hcut0 z)]
    exact (mul_le_mul_of_nonneg_right (smallBoxCutoff_range z).2 (hf0 _)).trans
      (by simpa only [one_mul, abs_of_nonneg (hf0 _)] using hfcap (allocatedGridAmbientCoordinates B U b S o z))
  refine ⟨fun z => ⟨mul_nonneg hc0 (hcut0 z), ?_⟩, ?_⟩
  · change c * (smallBoxCutoff z * F (allocatedGridAmbientCoordinates B U b S o z)) ≤
      (W : ℝ) * (M : ℝ)
    exact mul_le_mul hc ((le_abs_self _).trans (hcutcap z)) (hcut0 z) W.coe_nonneg
  · have h := lipschitz_real_mul_of_bounds (Bf := W) (Bg := M) (fun _ => c)
      (fun z => smallBoxCutoff z * F (allocatedGridAmbientCoordinates B U b S o z))
      (LipschitzWith.const c) hcut (fun _ => by rwa [abs_of_nonneg hc0]) hcutcap
    apply LipschitzWith.of_dist_le_mul
    intro z w
    change dist (c * (smallBoxCutoff z * F (allocatedGridAmbientCoordinates B U b S o z)))
      (c * (smallBoxCutoff w * F (allocatedGridAmbientCoordinates B U b S o w))) ≤ _
    have hh := h.dist_le_mul z w
    simpa only [mul_zero, add_zero] using hh

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]

variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (p : ∀ a : {a // allocatedGridAxis (I := I) U b S.value a}, PMF (CoefficientJetAxisRow O a.val))

noncomputable def allocatedProbabilityTorusKernel (η A : ℝ≥0) : (JetAmbientIndex O J → UnitAddCircle) → ℝ :=
  smallBoxTorusKernel (allocatedProbabilityAmbientKernel B U b S o p η A)

noncomputable def allocatedProbabilityMajorant (η A : ℝ≥0) (d : ℕ)
    (y : EuclideanJetLayers U O) : ℝ :=
  allocatedProbabilityTorusKernel B U b S o p η A (coveredJetAmbientTorus U d y)

theorem allocatedProbabilityTorusKernel_bounds (η A : ℝ≥0) (C V : Fin m → ℝ≥0)
    (hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j) :
    (∀ z, 0 ≤ allocatedProbabilityTorusKernel B U b S o p η A z ∧
      allocatedProbabilityTorusKernel B U b S o p η A z ≤
        allocatedErrorKernelCap B U b S (O := O) η A V) ∧
    LipschitzWith (allocatedErrorKernelLip B U b S (O := O) η A C V)
      (allocatedProbabilityTorusKernel B U b S o p η A) := by
  have h := allocatedProbabilityAmbientKernel_bounds B U b S o p η A C V hC hV
  exact ⟨smallBoxTorusKernel_range _ (NNReal.coe_nonneg _) h.1
      (allocatedProbabilityAmbientKernel_support B U b S o p η A),
    smallBoxTorusKernel_lipschitz _ h.2 (fun z => (h.1 z).1)
      (allocatedProbabilityAmbientKernel_support B U b S o p η A)⟩

theorem allocatedProbabilityMajorant_continuous (η A : ℝ≥0) (d : ℕ) (C V : Fin m → ℝ≥0)
    (hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j) :
    Continuous (allocatedProbabilityMajorant B U b S o p η A d) :=
  (allocatedProbabilityTorusKernel_bounds B U b S o p η A C V hC hV).2.continuous.comp
    (coveredJetAmbientTorus_continuous U d)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (p : ∀ a : {a // allocatedGridAxis (I := I) U b S.value a}, PMF (CoefficientJetAxisRow O a.val))

local notation "scale" => (∏ a, allocatedLongJetOutputScale B U b S (O := O) a)

noncomputable def allocatedProbabilityRawDensity (η A : ℝ≥0)
    (z : ∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ)) : ℝ :=
  allocatedProbabilityGridDensity B U b S p (fun a => coefficientJetAxisEquiv O I n z a.val) *
    ((η : ℝ) * A / scale) * smallBoxCutoff (mixedJetAmbientPoint U b o z)

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

theorem allocatedProbabilityAmbientKernel_mixed_point (η A : ℝ≥0)
    (z : ∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ)) :
    allocatedProbabilityAmbientKernel B U b S o p η A (mixedJetAmbientPoint U b o z) =
      allocatedProbabilityRawDensity B U b S o p η A z / coveredJetArrayScale (O := O) U := by
  rw [allocatedProbabilityAmbientKernel, allocatedGridAmbientCoordinates_point,
    allocatedProbabilityGridInterpolation_grid, ← allocatedGridLongJetScale_covolume B U b S]
  change (η : ℝ) * A * (allocatedGridJetScale B U b S (O := O) * scale * coveredJetArrayScale (O := O) U)⁻¹ *
    (smallBoxCutoff _ * (allocatedGridJetScale B U b S (O := O) * _)) = _
  unfold allocatedProbabilityRawDensity
  have hg := (allocatedGridJetScale_pos B U b S (O := O)).ne'
  have hl : scale ≠ 0 := (Finset.prod_pos (fun a _ => allocatedLongJetOutputScale_pos B U b S (O := O) a)).ne'
  have hc := (coveredJetArrayScale_pos (O := O) U).ne'
  field_simp

variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (O := O) (E := Q) U o b d
  (fun j _ => standardLatticeSmallBox (J j))

theorem allocatedProbabilityMajorant_chart (η A : ℝ≥0) :
    allocatedProbabilityMajorant B U b S o p η A d =
      restrictedChartDensity chart region 1
        (fun z => allocatedProbabilityRawDensity B U b S o p η A z.1 /
          coveredJetArrayScale (O := O) U) := by
  apply restrictedChartDensity_eq_of_values chart region
    (mixedCoveredJetChart_injOn U o b hb bW d _ (fun _ _ => Subset.rfl))
  · intro z hz
    change allocatedProbabilityTorusKernel B U b S o p η A
      (coveredJetAmbientTorus U d (chart z)) = _
    rw [coveredJetAmbientTorus_chart, allocatedProbabilityTorusKernel,
      smallBoxTorusKernel_local _ (allocatedProbabilityAmbientKernel_support B U b S o p η A)]
    · exact allocatedProbabilityAmbientKernel_mixed_point B U b S o p η A z.1
    · intro a
      exact (hz a.1 (mem_univ _) a.2.1 (mem_univ _)).1 a.2.2
  · intro y hy
    by_contra h
    obtain ⟨z, hz, hzn⟩ := smallBoxTorusKernel_recover
      (allocatedProbabilityAmbientKernel B U b S o p η A)
      (coveredJetAmbientTorus U d y) h
    exact hy (coveredJetAmbientTorus_smallBox_mem_chart U b hb o bW d y z hz
      (allocatedProbabilityAmbientKernel_support B U b S o p η A z hzn))

theorem allocatedProbabilityQuarter_le_majorant
    (η A : ℝ≥0) (C V : Fin m → ℝ≥0)
    (hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (y : EuclideanJetLayers U O) :
    restrictedChartDensity (mixedCoveredJetChart U o b hb bW d)
      (mixedCoveredJetRegion (O := O) (E := Q) U o b d
        (fun j _ => standardLatticeClosedQuarterBox (J j))) 1
      (fun z : MixedCoveredJetSource I O Q n d =>
        allocatedProbabilityGridDensity B U b S p
          (fun a => coefficientJetAxisEquiv O I n z.1 a.val) *
          (((η : ℝ) * A) / scale) / coveredJetArrayScale (O := O) U) y ≤
      allocatedProbabilityMajorant B U b S o p η A d y := by
  let small := mixedCoveredJetRegion (O := O) (E := Q) U o b d
    (fun j _ => standardLatticeClosedQuarterBox (J j))
  by_cases hy : y ∈ (mixedCoveredJetChart U o b hb bW d) '' small
  · obtain ⟨z, hz, rfl⟩ := hy
    have hquarter : ∀ a, |mixedJetAmbientPoint U b o z.1 a| ≤ 1 / 4 := by
      intro a
      exact (hz a.1 (Set.mem_univ _) a.2.1 (Set.mem_univ _)).1 a.2.2
    rw [restrictedChartDensity_apply (mixedCoveredJetChart U o b hb bW d) small 1 _
      (mixedCoveredJetChart_injOn U o b hb bW d _
        (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))) hz, one_mul]
    change _ ≤ allocatedProbabilityTorusKernel B U b S o p η A
      (coveredJetAmbientTorus U d (mixedCoveredJetChart U o b hb bW d z))
    rw [coveredJetAmbientTorus_chart, allocatedProbabilityTorusKernel,
      smallBoxTorusKernel_local _ (allocatedProbabilityAmbientKernel_support B U b S o p η A)
        _ (fun a => lt_of_le_of_lt (hquarter a) (by norm_num)),
      allocatedProbabilityAmbientKernel_mixed_point]
    simp only [allocatedProbabilityRawDensity, smallBoxCutoff_one _ hquarter, mul_one, le_refl]
  · rw [restrictedChartDensity_zero (mixedCoveredJetChart U o b hb bW d) small 1 _ hy]
    exact ((allocatedProbabilityTorusKernel_bounds B U b S o p η A C V hC hV).1 _).1

variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

include hb bW in
theorem allocatedProbabilityMajorant_lintegral (η A : ℝ≥0) :
    (∫⁻ y, ENNReal.ofReal (allocatedProbabilityMajorant B U b S o p η A d y)
      ∂Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))) =
    ∫⁻ z in region, ENNReal.ofReal (allocatedProbabilityRawDensity B U b S o p η A z.1)
      ∂mixedCoveredJetRawReference (I := I) (O := O) (E := Q) (n := n) d := by
  rw [allocatedProbabilityMajorant_chart B U b S o p hb bW d]
  exact mixedCoveredJet_normalized_lintegral U o b hb bW d ν _
    (fun j _ => (standardLatticeSmallBox_isOpen (J j)).measurableSet) (fun _ _ => Subset.rfl) _

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (p : ∀ a : {a // allocatedGridAxis (I := I) U b S.value a}, PMF (CoefficientJetAxisRow O a.val))

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit O I n grid
local notation "scale" => (∏ a, allocatedLongJetOutputScale B U b S (O := O) a)
local notation "region" => mixedCoveredJetRegion (O := O) (E := Q) U o b d
  (fun j _ => standardLatticeSmallBox (J j))
local notation "haar" => Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))

include hb bW

theorem allocatedProbabilityMajorant_mass_of_box (η A : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T)
    (hbox : ∀ z ∈ region, (split z.1).2 ∈ allocatedLongJetBox B U b S O T) :
    (∫⁻ y, ENNReal.ofReal (allocatedProbabilityMajorant B U b S o p η A d y) ∂haar) ≤
      ENNReal.ofReal ((η : ℝ) * A * (2 * T + 1) ^ Fintype.card (Σ a : LayerSamplerAxis I n, O a.1)) := by
  let μf := allocatedFrozenJetReference B U b S O
  let μl := allocatedLongJetReference B U b S O
  let μd := (PMF.uniformOnFinite (∀ j, O j → Q j → ZMod d)).toMeasure
  let μraw := (Measure.pi (fun j => mixedArrayReference (I j) (Fin (n j)) (O j))).prod μd
  let box := allocatedLongJetBox B U b S O T
  let fg := allocatedProbabilityGridDensity B U b S p
  let e := MeasurableEquiv.prodCongr split (MeasurableEquiv.refl (∀ j, O j → Q j → ZMod d))
  let k := box.indicator (fun _ => (η : ℝ) * A / scale)
  let F := fun z : (AllocatedFrozenJetRows B U b S O × AllocatedLongJetRows B U b S O) ×
      (∀ j, O j → Q j → ZMod d) => fg z.1.1 * k z.1.2 * (1 : ℝ)
  have hscale : 0 < scale := Finset.prod_pos (fun a _ => allocatedLongJetOutputScale_pos B U b S a)
  have hfg : Integrable fg μf ∧ (∫ z, fg z ∂μf) = 1 :=
    allocatedProbabilityGridDensity_mass B U b S p
  have hfg0 (z) : 0 ≤ fg z := allocatedProbabilityGridDensity_nonneg B U b S p z
  have hki : Integrable k μl := (integrableOn_const (allocatedLongJetBox_measure_lt_top B U b S O T).ne).integrable_indicator
    (allocatedLongJetBox_measurable B U b S O T)
  have hFi : Integrable F ((μf.prod μl).prod μd) := (hfg.1.mul_prod hki).mul_prod (integrable_const 1)
  have hk0 (z) : 0 ≤ k z := Set.indicator_nonneg (fun _ _ => by positivity) z
  have hF0 (z) : 0 ≤ F z := mul_nonneg (mul_nonneg (hfg0 _) (hk0 _)) zero_le_one
  have hone : (∫ _ : (∀ j, O j → Q j → ZMod d), (1 : ℝ) ∂μd) = 1 := by simp
  have hFm : (∫ z, F z ∂(μf.prod μl).prod μd) = ((η : ℝ) * A / scale) * μl.real box := by
    dsimp only [F]
    rw [integral_prod_mul (μ := μf.prod μl) (ν := μd)
      (fun z : AllocatedFrozenJetRows B U b S O × AllocatedLongJetRows B U b S O => fg z.1 * k z.2)
      (fun _ : (∀ j, O j → Q j → ZMod d) => (1 : ℝ)),
      hone, integral_prod_mul (μ := μf) (ν := μl) fg k, hfg.2, one_mul, mul_one]
    dsimp only [k]
    rw [integral_indicator (allocatedLongJetBox_measurable B U b S O T), setIntegral_const, smul_eq_mul]
    ring
  have hbound : ((η : ℝ) * A / scale) * μl.real box ≤
      (η : ℝ) * A * (2 * T + 1) ^ Fintype.card (Σ a : LayerSamplerAxis I n, O a.1) := by
    calc
      _ ≤ ((η : ℝ) * A / scale) * ((2 * T + 1) ^ Fintype.card (Σ a : LayerSamplerAxis I n, O a.1) * scale) :=
        mul_le_mul_of_nonneg_left (allocatedLongJetBox_measure_bound B U b S O hT) (by positivity)
      _ = _ := by field_simp [hscale.ne']
  have he : MeasurePreserving e μraw ((μf.prod μl).prod μd) :=
    (coefficientJetAxisSplit_measurePreserving O I n grid).prod (MeasurePreserving.id μd)
  have hregion : MeasurableSet region :=
    (coveredJetSourceRegion_measurable U b d _ (fun j _ => (standardLatticeSmallBox_isOpen (J j)).measurableSet)).preimage
      (mixedCoveredJetCoordinates_measurable (O := O) (B := Q) (n := n) U o d)
  rw [allocatedProbabilityMajorant_lintegral B U b S o p hb bW d ν]
  calc
    _ ≤ ∫⁻ z in region, ENNReal.ofReal (F (e z)) ∂μraw := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hregion] with z hz
      apply ENNReal.ofReal_le_ofReal
      change fg ((split z.1).1) * ((η : ℝ) * A / scale) * smallBoxCutoff (mixedJetAmbientPoint U b o z.1) ≤
        fg ((split z.1).1) * k ((split z.1).2) * 1
      dsimp only [k]
      rw [Set.indicator_of_mem (hbox z hz), mul_one]
      exact mul_le_of_le_one_right (mul_nonneg (hfg0 _) (by positivity)) (smallBoxCutoff_range _).2
    _ ≤ ∫⁻ z, ENNReal.ofReal (F (e z)) ∂μraw := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ∫⁻ z, ENNReal.ofReal (F z) ∂(μf.prod μl).prod μd :=
      he.lintegral_comp_emb e.measurableEmbedding (fun z => ENNReal.ofReal (F z))
    _ = ENNReal.ofReal (((η : ℝ) * A / scale) * μl.real box) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hFi (Filter.Eventually.of_forall hF0), hFm]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hbound

theorem allocatedProbabilityMajorant_mass (η A : ℝ≥0) (C : Fin m → ℝ)
    (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖) :
    (∫⁻ y, ENNReal.ofReal (allocatedProbabilityMajorant B U b S o p η A d y) ∂haar) ≤
      ENNReal.ofReal ((η : ℝ) * A *
        (2 * (∑ j, C j * ((Fintype.card (J j) : ℝ) + 1)) + 1) ^
          Fintype.card (Σ a : LayerSamplerAxis I n, O a.1)) := by
  let T := ∑ j, C j * ((Fintype.card (J j) : ℝ) + 1)
  have hT : 0 ≤ T := Finset.sum_nonneg (fun j _ => mul_nonneg (hC j) (by positivity))
  have hCT (j) : C j * ((Fintype.card (J j) : ℝ) + 1) ≤ T :=
    Finset.single_le_sum (f := fun i => C i * ((Fintype.card (J i) : ℝ) + 1))
      (fun i _ => mul_nonneg (hC i) (by positivity)) (Finset.mem_univ j)
  apply allocatedProbabilityMajorant_mass_of_box B U b S o p hb bW d ν η A hT
  intro z hz
  apply allocatedAmbient_long_rows_box B U b S O o hC hT hchart hCT z.1
  intro a
  exact ((hz a.1 (mem_univ _) a.2.1 (mem_univ _)).1 a.2.2).le.trans (by norm_num)

theorem allocatedProbabilityMajorant_integrable_mass (η A : ℝ≥0) (C V : Fin m → ℝ≥0)
    (hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j) :
    Integrable (allocatedProbabilityMajorant B U b S o p η A d) haar ∧
    (∫ y, allocatedProbabilityMajorant B U b S o p η A d y ∂haar) ≤
      (η : ℝ) * A * (2 * (∑ j, (C j : ℝ) * ((Fintype.card (J j) : ℝ) + 1)) + 1) ^
        Fintype.card (Σ a : LayerSamplerAxis I n, O a.1) := by
  let g := allocatedProbabilityMajorant B U b S o p η A d
  have hp := allocatedProbabilityTorusKernel_bounds B U b S o p η A C V hC hV
  have hg0 (y) : 0 ≤ g y := (hp.1 (coveredJetAmbientTorus U d y)).1
  have hgc : Continuous g :=
    allocatedProbabilityMajorant_continuous B U b S o p η A d C V hC hV
  have hgi : Integrable g haar := by
    apply (integrable_const (allocatedErrorKernelCap B U b S (O := O) η A V : ℝ)).mono'
      hgc.measurable.aestronglyMeasurable
    filter_upwards [] with y
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 y)]
    exact (hp.1 (coveredJetAmbientTorus U d y)).2
  refine ⟨hgi, ?_⟩
  have hmass := allocatedProbabilityMajorant_mass B U b S o p hb bW d ν η A
    (fun j => (C j : ℝ)) (fun j => (C j).coe_nonneg) hC
  change (∫⁻ y, ENNReal.ofReal (g y) ∂haar) ≤ _ at hmass
  rw [← ofReal_integral_eq_lintegral_ofReal hgi (Filter.Eventually.of_forall hg0)] at hmass
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmass

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedResidueSpatialDensity
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule
open scoped BigOperators Classical Matrix

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U b S
local notation "rootAt" => (fun w => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u w))
local notation "dirsAt" => (fun w => allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u w))
local notation "axis" => coefficientJetAxisEquiv O I n
local notation "scale" => (∏ a, allocatedLongJetOutputScale B U b S (O := O) a)

variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0)
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hσ1 : ∀ j, σ j ≤ 1) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
variable (hsmall : ∀ j, R j ≤ allocatedPhysicalChartRadius (G := G) B α C 1 j)
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
variable [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
variable (g : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S) → EuclideanJetLayers U O → ℝ)
variable (hg : ∀ w, Continuous (g w)) (hg0 : ∀ w z, 0 ≤ g w z)
variable (hlaw : ∀ w, (realDensityMeasure μ (fun z => allocatedCoefficientDensity B U b hb o hR hσ S
    (quotientIntegerCover (coefficientIntegerLattice (K := LayerSamplerVariables G I n B) U) d z))).map
    (euclideanCoefficientJetMap U
      (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin (allocatedGridAxis (I := I) U b S.value) u w))
      (allocatedPhysicalCubeDirections B U b S x (principalAxisJoin (allocatedGridAxis (I := I) U b S.value) u w)) rows) =
    realDensityMeasure (Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))) (g w))

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (O := O) (E := E) U o b d
  (fun j _ => standardLatticeClosedQuarterBox (J j))

variable [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)]

include hσ1 hC hchart hsmall hg hg0 hlaw in
theorem allocatedResidue_spatial_density_comparison
    (M : ℕ) (hM : 0 < M)
    (label : PrincipalTupleIndex (fun a : {a // ¬grid a} => B a.val)
      (fun a => layerSamplerDegree I n a.val) → Option α → ZMod M)
    (hsize : ∀ t, (Fintype.card α + 1) * M ≤ principalAxisLength (fun a => ¬grid a) sides t)
    (v₀ : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides)
    (hv₀ : principalResidueLabel M v₀ = label)
    (hperiod : ∀ j, integerScalarLattice (O j) (M : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod M))
    {ε : ℝ} (hpoint : ∀ z, |(allocatedLongResidueWeights B U b S M hM label hsize).mean
      (fun w => scale * allocatedLongJetDensity B U b hR hσ S x u w rows s hA hσ1 z) -
        allocatedLongJetProxy B U b S x u rows s hA M residue z| ≤ ε)
    {V : Type*} [Fintype V] (point : V → EuclideanJetLayers U O)
    (spatial : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides → V → ℂ)
    (spatialProxy test : V → ℂ) (δ cap : V → ℝ)
    (hδ : ∀ t, 0 ≤ δ t) (htest : ∀ t, ‖test t‖ ≤ 1)
    (hspatial : ∀ w, (allocatedLongResidueWeights B U b S M hM label hsize).weight w ≠ 0 →
      ∀ t, ‖spatial w t - spatialProxy t‖ ≤ δ t)
    (hcap : ∀ w, (allocatedLongResidueWeights B U b S M hM label hsize).weight w ≠ 0 →
      ∀ t, g w (point t) ≤ cap t)
    {Z : ℝ} (hZ : 0 < Z) :
    let proxy := restrictedChartDensity chart region 1 (fun z : MixedCoveredJetSource I O E n d =>
      allocatedCoveredFixedFactor B U b hR hσ S x u v₀ rows E d z.1 z.2 *
        (allocatedLongJetProxy B U b S x u rows s hA M residue (fun a => axis z.1 a.val) / scale))
    let error := restrictedChartDensity chart region 1 (fun z : MixedCoveredJetSource I O E n d =>
      allocatedCoveredFixedFactor B U b hR hσ S x u v₀ rows E d z.1 z.2 * (ε / scale))
    ‖(allocatedLongResidueWeights B U b S M hM label hsize).complexMean
        (fun w => ∑ t, test t * (spatial w t * (g w (point t) : ℂ))) / (Z : ℂ) -
      (∑ t, test t * (spatialProxy t * (proxy (point t) : ℂ))) / (Z : ℂ)‖ ≤
      (∑ t, (δ t * cap t + ‖spatialProxy t‖ * error (point t))) / Z := by
  intro proxy error
  refine (allocatedLongResidueWeights B U b S M hM label hsize).norm_spatial_density_sum_error_normalized
    spatial spatialProxy (fun w t => g w (point t)) (fun t => proxy (point t))
    test δ cap (fun t => error (point t)) hδ htest hspatial ?_ ?_ hZ
  · intro w hw t
    rw [abs_of_nonneg (hg0 w (point t))]
    exact hcap w hw t
  · intro t
    exact allocatedPhysicalDensityFamily_residue_comparison B U b hR hσ S x u rows s hA
      hb o hσ1 C hC hchart hsmall bW d μ ν g hg hg0 hlaw
      M hM label hsize v₀ hv₀ hperiod residue hpoint (point t)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.CoefficientMajorantMassBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators NNReal

def coefficientMajorantMassLog {A : Type*} [Semiring A] (P : A) : A :=
  P ^ 5 + P * (3 * P + 3)

theorem coefficientMajorantMassLog_nonneg {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ coefficientMajorantMassLog P := by
  unfold coefficientMajorantMassLog
  positivity

theorem coefficientMajorantMassFactor_exp_bound {m : ℕ} (O Q J : Fin m → Type*)
    [∀ j, Fintype (O j)] [∀ j, Fintype (Q j)] [∀ j, Fintype (J j)]
    (C : Fin m → ℝ≥0) (period N : ℕ) {P : ℝ} (hP : 0 ≤ P) (hm : (m : ℝ) ≤ P)
    (hO : ∀ j, (Fintype.card (O j) : ℝ) ≤ P)
    (hQ : ∀ j, (Fintype.card (Q j) : ℝ) ≤ P)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P) (hN : (N : ℝ) ≤ P)
    (hC : ∀ j, (C j : ℝ) ≤ Real.exp P) (hperiod : (period : ℝ) ≤ Real.exp (P ^ 2)) :
    coefficientDeckPeriodCap O Q period *
        (2 * (∑ j, (C j : ℝ) * ((Fintype.card (J j) : ℝ) + 1)) + 1) ^ N ≤
      Real.exp (coefficientMajorantMassLog P) := by
  let T := ∑ j, (C j : ℝ) * ((Fintype.card (J j) : ℝ) + 1)
  have hT : T ≤ Real.exp (3 * P) := by
    calc
      _ ≤ ∑ _j : Fin m, Real.exp (2 * P) := Finset.sum_le_sum (fun j _ => by
        calc
          _ ≤ Real.exp P * Real.exp P := mul_le_mul (hC j)
            (by linarith [hJ j, Real.add_one_le_exp P]) (by positivity) (by positivity)
          _ = _ := by rw [← Real.exp_add]; congr 1; ring)
      _ = (m : ℝ) * Real.exp (2 * P) := by simp
      _ ≤ Real.exp P * Real.exp (2 * P) :=
        mul_le_mul_of_nonneg_right (hm.trans (by linarith [Real.add_one_le_exp P])) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have htwice : 2 * T ≤ Real.exp (3 * P + 2) := by
    calc
      _ ≤ Real.exp 2 * Real.exp (3 * P) := mul_le_mul
        (by linarith [Real.add_one_le_exp (2 : ℝ)]) hT (by dsimp [T]; positivity) (by positivity)
      _ = _ := by rw [← Real.exp_add, add_comm]
  have hbox : 2 * T + 1 ≤ Real.exp (3 * P + 3) := by
    have h := one_add_le_exp_succ (by positivity : 0 ≤ 3 * P + 2) htwice
    calc
      _ = 1 + 2 * T := add_comm _ _
      _ ≤ Real.exp (3 * P + 2 + 1) := h
      _ = _ := congrArg Real.exp (by ring)
  have hp := pow_le_exp_mul_of_le_exp (by dsimp [T]; positivity) hbox
    (by positivity : 0 ≤ 3 * P + 3) N hN
  have hd : coefficientDeckPeriodCap O Q period ≤ Real.exp (P ^ 5) :=
    (coefficientDeckPeriodCap_exp_bound O Q period hP (sq_nonneg P) hm hO hQ hperiod).trans_eq
      (congrArg Real.exp (by ring))
  calc
    _ ≤ Real.exp (P ^ 5) * Real.exp (P * (3 * P + 3)) := by gcongr
    _ = _ := by rw [← Real.exp_add]; rfl

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedIdealGridEnvelope
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators NNReal

section Envelopes

variable {A : Type*} [Semiring A]

def allocatedIdealRadiusEnvelope (m : ℕ) (D p : A) : A :=
  allocatedSupportEnvelope m D p + p + (m + 1) * D + 2

def allocatedProxyLipEnvelope (m : ℕ) (D p : A) : A :=
  D + (D + 1) * allocatedDensityEnvelope m D p

def allocatedIdealLipEnvelope (D p e : A) : A :=
  D * p + 2 * D + (D + 1) * e + p

def allocatedIdealGridEnvelope (m : ℕ) (D p e : A) : A :=
  allocatedIdealRadiusEnvelope m D p + allocatedProxyLipEnvelope m D p +
    allocatedIdealLipEnvelope D p e + 1

def allocatedIdealMeshEnvelope (m : ℕ) (D p e : A) : A :=
  D * (allocatedIdealGridEnvelope m D p e + 4) + allocatedIdealGridEnvelope m D p e

def allocatedIdealVolumeEnvelope (m : ℕ) (D p : A) : A :=
  D * (allocatedSupportEnvelope m D p + 2)

end Envelopes

theorem allocatedIdealGridEnvelope_nonneg (m : ℕ) {D p e : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (he : 0 ≤ e) :
    0 ≤ allocatedIdealGridEnvelope m D p e := by
  have hs := allocatedSupportEnvelope_nonneg m hD hp
  have hd := allocatedDensityEnvelope_nonneg m hD hp
  unfold allocatedIdealGridEnvelope allocatedIdealRadiusEnvelope
    allocatedProxyLipEnvelope allocatedIdealLipEnvelope
  positivity

theorem allocatedIdealGridEnvelope_bounds (m : ℕ) {D p e : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (he : 0 ≤ e) :
    allocatedIdealRadiusEnvelope m D p ≤ allocatedIdealGridEnvelope m D p e ∧
    allocatedProxyLipEnvelope m D p + allocatedIdealLipEnvelope D p e + 1 ≤
      allocatedIdealGridEnvelope m D p e := by
  have hs := allocatedSupportEnvelope_nonneg m hD hp
  have hd := allocatedDensityEnvelope_nonneg m hD hp
  have hr : 0 ≤ allocatedIdealRadiusEnvelope m D p := by
    unfold allocatedIdealRadiusEnvelope; positivity
  have hpr : 0 ≤ allocatedProxyLipEnvelope m D p := by
    unfold allocatedProxyLipEnvelope; positivity
  have hi : 0 ≤ allocatedIdealLipEnvelope D p e := by
    unfold allocatedIdealLipEnvelope; positivity
  unfold allocatedIdealGridEnvelope
  constructor <;> linarith

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] {O : Fin m → Type*} [∀ j, Fintype (O j)]
variable {D p : ℝ} (h : AllocatedComparisonDimensions (G := G) B α O D) (hp : 0 ≤ p)

include h hp

theorem allocatedIdealRadius_le_exp :
    (Real.toNNReal (max (Real.exp (allocatedJetSupportLog (G := G) B α O p))
      (Real.exp p * (partitionedIdealRadius α m + 1))) : ℝ) ≤
      Real.exp (allocatedIdealRadiusEnvelope m D p) := by
  have hs := allocatedSupportEnvelope_nonneg m h.nonneg hp
  have hD := h.nonneg
  apply coe_toNNReal_le_exp
  apply max_le
  · apply Real.exp_le_exp.mpr
    apply (allocatedJetSupportLog_le_envelope B h hp).trans
    unfold allocatedIdealRadiusEnvelope
    nlinarith [Nat.cast_nonneg m (α := ℝ)]
  · calc
      _ ≤ Real.exp p * Real.exp (((m : ℝ) + 1) * (Fintype.card α : ℝ) + 2) :=
        mul_le_mul_of_nonneg_left (partitionedIdealRadius_add_one_le_exp α m) (Real.exp_pos p).le
      _ = Real.exp (p + ((m : ℝ) + 1) * (Fintype.card α : ℝ) + 2) := by
        rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hc := mul_le_mul_of_nonneg_left h.cube (show 0 ≤ (m : ℝ) + 1 by positivity)
        unfold allocatedIdealRadiusEnvelope
        linarith

theorem allocatedProxyLip_le_exp :
    let bound : ℝ≥0 := ⟨Real.exp (allocatedDensityLog (G := G) B α O p), (Real.exp_pos _).le⟩
    ((Fintype.card (LayerSamplerAxis I n) : ℝ≥0) * bound *
      bound ^ Fintype.card (LayerSamplerAxis I n) : ℝ≥0) ≤
      Real.exp (allocatedProxyLipEnvelope m D p) := by
  dsimp only
  simp only [NNReal.coe_mul]
  apply (jointDensityLip_le_exp _ _).trans
  apply Real.exp_le_exp.mpr
  have hd := (allocatedDensityLog_bounds (G := G) B α O hp).1
  have hb := allocatedDensityLog_le_envelope B h hp
  have ha := h.axes
  have hD := h.nonneg
  unfold allocatedProxyLipEnvelope
  gcongr

theorem allocatedCoefficientErrorVolume_le_exp :
    (2 * Real.exp (allocatedJetSupportLog (G := G) B α O p) + 1) ^
      Fintype.card (Σ a : LayerSamplerAxis I n, O a.1) ≤
      Real.exp (allocatedIdealVolumeEnvelope m D p) := by
  have hv := (allocatedJetTestAccuracy_spec (G := G) B α O hp
    (η := 1) (E := 0) (by norm_num) (by norm_num) (by simp)).2.2.1
  have ht := hv.trans (Real.exp_le_exp.mpr (allocatedJetTestLog_le_envelope B h hp))
  simpa only [one_div, inv_inv, allocatedTestEnvelope, zero_add,
    allocatedIdealVolumeEnvelope] using ht

theorem allocatedIdealGridAllowance_le_exp {Q J : Type*} [Fintype Q] [Fintype J]
    (s : J ↪ Q) (R : Q → ℝ) (hR : ∀ q, 0 ≤ R q)
    {δ : ℝ≥0} {e : ℝ} (he : 0 ≤ e)
    (hQ : (Fintype.card Q : ℝ) ≤ D)
    (hRi : ∀ q, (R q)⁻¹ ≤ Real.exp p) (hδ : (δ : ℝ)⁻¹ ≤ Real.exp e) :
    let bound : ℝ≥0 := ⟨Real.exp (allocatedDensityLog (G := G) B α O p), (Real.exp_pos _).le⟩
    let Kp : ℝ≥0 := Fintype.card (LayerSamplerAxis I n) * bound *
      bound ^ Fintype.card (LayerSamplerAxis I n)
    let Ki : ℝ≥0 := ‖(∏ q, R q)⁻¹‖₊ *
      (affineProductProfileLip Q δ * NNReal.mk (Real.exp p) (Real.exp_pos p).le)
    let Ro := Real.toNNReal (max (Real.exp (allocatedJetSupportLog (G := G) B α O p))
      (Real.exp p * (partitionedIdealRadius α m + 1)))
    mixedOutputGridAllowance s Ro ((Kp : ℝ) + Ki) ≤
      Real.exp (allocatedIdealMeshEnvelope m D p e) := by
  dsimp only
  have hg := allocatedIdealGridEnvelope_bounds m h.nonneg hp he
  have hr := (allocatedIdealRadius_le_exp B h hp).trans (Real.exp_le_exp.mpr hg.1)
  have hk := (add_le_exp_add_one
    (show 0 ≤ allocatedProxyLipEnvelope m D p by
      have hd := allocatedDensityEnvelope_nonneg m h.nonneg hp
      have hD := h.nonneg
      unfold allocatedProxyLipEnvelope; positivity)
    (show 0 ≤ allocatedIdealLipEnvelope D p e by
      have hD := h.nonneg
      unfold allocatedIdealLipEnvelope; positivity)
    (allocatedProxyLip_le_exp B h hp)
    (diagonalProfileLip_le_exp R hR hp he hQ h.profile hRi hδ)).trans
      (Real.exp_le_exp.mpr hg.2)
  apply (mixedOutputGridAllowance_le_exp s (NNReal.coe_nonneg _) (by positivity)
    (allocatedIdealGridEnvelope_nonneg m h.nonneg hp he) hr hk).trans
  apply Real.exp_le_exp.mpr
  unfold allocatedIdealMeshEnvelope
  have hL : 0 ≤ allocatedIdealGridEnvelope m D p e + 4 := by
    linarith [allocatedIdealGridEnvelope_nonneg m h.nonneg hp he]
  exact add_le_add (mul_le_mul_of_nonneg_right hQ hL) le_rfl

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AllocatedProbabilityProfileKernel
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "output" => (Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a)))

noncomputable def allocatedProfileErrorCap (A Cf Cg : ℝ≥0) (V : Fin m → ℝ≥0) : ℝ≥0 :=
  allocatedErrorKernelCap B U b S (O := O) 1 A V * (Cf + Cg)

noncomputable def allocatedProfileErrorLip (A Cf Cg Kf Kg : ℝ≥0) (C V : Fin m → ℝ≥0) : ℝ≥0 :=
  allocatedErrorKernelCap B U b S (O := O) 1 A V *
      ((Kf + Kg) * (∑ j, C j * Fintype.card (J j))) +
    (Cf + Cg) * allocatedErrorKernelLip B U b S (O := O) 1 A C V

variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {α : Type*} [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S))
variable (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a) (allocatedPrincipalSides B U b S))
variable (rows : ∀ j, O j → Finset α)

noncomputable def allocatedProfileErrorAmbientKernel (A : ℝ≥0)
    (f g : (output → ℝ) → ℝ) (z : JetAmbientIndex O J → ℝ) : ℝ :=
  allocatedErrorAmbientKernel B U b S o hR hσ x u v rows 1 A z *
    |f (allocatedLongAmbientCoordinates B U b S o z) - g (allocatedLongAmbientCoordinates B U b S o z)|

theorem allocatedProfileErrorAmbientKernel_support (A : ℝ≥0)
    (f g : (output → ℝ) → ℝ) (z : JetAmbientIndex O J → ℝ)
    (hz : allocatedProfileErrorAmbientKernel B U b S o hR hσ x u v rows A f g z ≠ 0) :
    ∀ i, |z i| < 1 / 2 := by
  apply allocatedErrorAmbientKernel_support B U b S o hR hσ x u v rows 1 A z
  intro he
  exact hz (by simp only [allocatedProfileErrorAmbientKernel, he, zero_mul])

theorem allocatedProfileErrorAmbientKernel_bounds (A : ℝ≥0)
    (f g : (output → ℝ) → ℝ) {Cf Cg Kf Kg : ℝ≥0}
    (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g)
    (hfb : ∀ z, |f z| ≤ Cf) (hgb : ∀ z, |g z| ≤ Cg)
    (C V : Fin m → ℝ≥0)
    (hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j) :
    (∀ z, 0 ≤ allocatedProfileErrorAmbientKernel B U b S o hR hσ x u v rows A f g z ∧
      allocatedProfileErrorAmbientKernel B U b S o hR hσ x u v rows A f g z ≤
        allocatedProfileErrorCap B U b S (O := O) A Cf Cg V) ∧
    LipschitzWith (allocatedProfileErrorLip B U b S (O := O) A Cf Cg Kf Kg C V)
      (allocatedProfileErrorAmbientKernel B U b S o hR hσ x u v rows A f g) := by
  have hb := allocatedErrorAmbientKernel_bounds B U b S o hR hσ x u v rows 1 A C V hC hV
  have hd : LipschitzWith ((Kf + Kg) * (∑ j, C j * Fintype.card (J j)))
      (fun z => |f (allocatedLongAmbientCoordinates B U b S o z) -
        g (allocatedLongAmbientCoordinates B U b S o z)|) := by
    simpa only [Real.norm_eq_abs, Function.comp_def, Pi.sub_apply, one_mul] using
      ((lipschitzWith_one_norm.comp (hf.sub hg)).comp (allocatedLongAmbientCoordinates_lipschitz B U b S o C hC))
  have hdb (z : output → ℝ) : |f z - g z| ≤ (Cf + Cg : ℝ≥0) :=
    (abs_sub (f z) (g z)).trans (add_le_add (hfb z) (hgb z))
  refine ⟨fun z => ⟨mul_nonneg (hb.1 z).1 (abs_nonneg _), ?_⟩, ?_⟩
  · exact mul_le_mul (hb.1 z).2 (hdb _) (abs_nonneg _) (NNReal.coe_nonneg _)
  · exact lipschitz_real_mul_of_bounds _ _ hb.2 hd
      (fun z => by rw [abs_of_nonneg (hb.1 z).1]; exact (hb.1 z).2)
      (fun z => by rw [abs_abs]; exact hdb _)

noncomputable def allocatedProfileErrorTorusKernel (A : ℝ≥0) (f g : (output → ℝ) → ℝ) :
    (JetAmbientIndex O J → UnitAddCircle) → ℝ :=
  smallBoxTorusKernel (allocatedProfileErrorAmbientKernel B U b S o hR hσ x u v rows A f g)

noncomputable def allocatedProfileErrorMajorant (A : ℝ≥0) (f g : (output → ℝ) → ℝ)
    (d : ℕ) (y : EuclideanJetLayers U O) : ℝ :=
  allocatedProfileErrorTorusKernel B U b S o hR hσ x u v rows A f g (coveredJetAmbientTorus U d y)

theorem allocatedProfileErrorTorusKernel_bounds (A : ℝ≥0)
    (f g : (output → ℝ) → ℝ) {Cf Cg Kf Kg : ℝ≥0}
    (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g)
    (hfb : ∀ z, |f z| ≤ Cf) (hgb : ∀ z, |g z| ≤ Cg)
    (C V : Fin m → ℝ≥0)
    (hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j) :
    (∀ z, 0 ≤ allocatedProfileErrorTorusKernel B U b S o hR hσ x u v rows A f g z ∧
      allocatedProfileErrorTorusKernel B U b S o hR hσ x u v rows A f g z ≤
        allocatedProfileErrorCap B U b S (O := O) A Cf Cg V) ∧
    LipschitzWith (allocatedProfileErrorLip B U b S (O := O) A Cf Cg Kf Kg C V)
      (allocatedProfileErrorTorusKernel B U b S o hR hσ x u v rows A f g) := by
  have h := allocatedProfileErrorAmbientKernel_bounds B U b S o hR hσ x u v rows A f g hf hg hfb hgb C V hC hV
  exact ⟨smallBoxTorusKernel_range _ (NNReal.coe_nonneg _) h.1
      (allocatedProfileErrorAmbientKernel_support B U b S o hR hσ x u v rows A f g),
    smallBoxTorusKernel_lipschitz _ h.2 (fun z => (h.1 z).1)
      (allocatedProfileErrorAmbientKernel_support B U b S o hR hσ x u v rows A f g)⟩

theorem exists_allocated_profile_error_fourier (A : ℝ≥0)
    (f g : (output → ℝ) → ℝ) {Cf Cg Kf Kg : ℝ≥0}
    (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g)
    (hfb : ∀ z, |f z| ≤ Cf) (hgb : ∀ z, |g z| ≤ Cg)
    (C V : Fin m → ℝ≥0)
    (hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    {δ P : ℝ} (hδ : 0 < δ) (hP : 0 ≤ P)
    (hdim : (Fintype.card (JetAmbientIndex O J) : ℝ) ≤ P)
    (hLip : (allocatedProfileErrorLip B U b S (O := O) A Cf Cg Kf Kg C V : ℝ) ≤ Real.exp P)
    (hδP : δ⁻¹ ≤ Real.exp P) :
    ∃ (F : Type) (inst : Fintype F), let _ : Fintype F := inst
    ∃ (frequency : F → JetAmbientIndex O J → ℤ) (c : F → ℂ),
      (Fintype.card F : ℝ) ≤ Real.exp (2 * P * (2 * P + 2) ^ 4) ∧
      (∀ a i, |(frequency a i : ℝ)| ≤ Real.exp ((2 * P + 2) ^ 4)) ∧
      (∑ a, ‖c a‖) ≤ Real.exp (2 * P * (2 * P + 2) ^ 4) *
        allocatedProfileErrorCap B U b S (O := O) A Cf Cg V ∧
      ∀ y, ‖(allocatedProfileErrorTorusKernel B U b S o hR hσ x u v rows A f g y : ℂ) -
        ∑ a, c a * ∏ i, CircleFourier.character (frequency a i • y i)‖ ≤ δ := by
  have h := allocatedProfileErrorTorusKernel_bounds B U b S o hR hσ x u v rows A f g hf hg hfb hgb C V hC hV
  have hl : LipschitzWith (allocatedProfileErrorLip B U b S (O := O) A Cf Cg Kf Kg C V)
      (fun y => (allocatedProfileErrorTorusKernel B U b S o hR hσ x u v rows A f g y : ℂ)) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    rw [Complex.isometry_ofReal.dist_eq]
    exact h.2.dist_le_mul y z
  exact exists_ambient_torus_fourier_approximation _ _ _ hl
    (fun y => by simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h.1 y).1] using (h.1 y).2)
    hδ hP hdim hLip hδP

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "output" => (Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a)))

variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (p : ∀ a : {a // allocatedGridAxis (I := I) U b S.value a}, PMF (CoefficientJetAxisRow O a.val))

noncomputable def allocatedProbabilityProfileAmbientKernel (A : ℝ≥0)
    (f g : (output → ℝ) → ℝ) (z : JetAmbientIndex O J → ℝ) : ℝ :=
  allocatedProbabilityAmbientKernel B U b S o p 1 A z *
    |f (allocatedLongAmbientCoordinates B U b S o z) - g (allocatedLongAmbientCoordinates B U b S o z)|

theorem allocatedProbabilityProfileAmbientKernel_support (A : ℝ≥0)
    (f g : (output → ℝ) → ℝ) (z : JetAmbientIndex O J → ℝ)
    (hz : allocatedProbabilityProfileAmbientKernel B U b S o p A f g z ≠ 0) :
    ∀ i, |z i| < 1 / 2 := by
  apply allocatedProbabilityAmbientKernel_support B U b S o p 1 A z
  intro he
  exact hz (by simp only [allocatedProbabilityProfileAmbientKernel, he, zero_mul])

theorem allocatedProbabilityProfileAmbientKernel_bounds (A : ℝ≥0)
    (f g : (output → ℝ) → ℝ) {Cf Cg Kf Kg : ℝ≥0}
    (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g)
    (hfb : ∀ z, |f z| ≤ Cf) (hgb : ∀ z, |g z| ≤ Cg)
    (C V : Fin m → ℝ≥0)
    (hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j) :
    (∀ z, 0 ≤ allocatedProbabilityProfileAmbientKernel B U b S o p A f g z ∧
      allocatedProbabilityProfileAmbientKernel B U b S o p A f g z ≤
        allocatedProfileErrorCap B U b S (O := O) A Cf Cg V) ∧
    LipschitzWith (allocatedProfileErrorLip B U b S (O := O) A Cf Cg Kf Kg C V)
      (allocatedProbabilityProfileAmbientKernel B U b S o p A f g) := by
  have hb := allocatedProbabilityAmbientKernel_bounds B U b S o p 1 A C V hC hV
  have hd : LipschitzWith ((Kf + Kg) * (∑ j, C j * Fintype.card (J j)))
      (fun z => |f (allocatedLongAmbientCoordinates B U b S o z) -
        g (allocatedLongAmbientCoordinates B U b S o z)|) := by
    simpa only [Real.norm_eq_abs, Function.comp_def, Pi.sub_apply, one_mul] using
      ((lipschitzWith_one_norm.comp (hf.sub hg)).comp (allocatedLongAmbientCoordinates_lipschitz B U b S o C hC))
  have hdb (z : output → ℝ) : |f z - g z| ≤ (Cf + Cg : ℝ≥0) :=
    (abs_sub (f z) (g z)).trans (add_le_add (hfb z) (hgb z))
  refine ⟨fun z => ⟨mul_nonneg (hb.1 z).1 (abs_nonneg _), ?_⟩, ?_⟩
  · exact mul_le_mul (hb.1 z).2 (hdb _) (abs_nonneg _) (NNReal.coe_nonneg _)
  · exact lipschitz_real_mul_of_bounds _ _ hb.2 hd
      (fun z => by rw [abs_of_nonneg (hb.1 z).1]; exact (hb.1 z).2)
      (fun z => by rw [abs_abs]; exact hdb _)

noncomputable def allocatedProbabilityProfileTorusKernel (A : ℝ≥0) (f g : (output → ℝ) → ℝ) :
    (JetAmbientIndex O J → UnitAddCircle) → ℝ :=
  smallBoxTorusKernel (allocatedProbabilityProfileAmbientKernel B U b S o p A f g)

noncomputable def allocatedProbabilityProfileMajorant (A : ℝ≥0) (f g : (output → ℝ) → ℝ)
    (d : ℕ) (y : EuclideanJetLayers U O) : ℝ :=
  allocatedProbabilityProfileTorusKernel B U b S o p A f g (coveredJetAmbientTorus U d y)

theorem allocatedProbabilityProfileTorusKernel_bounds (A : ℝ≥0)
    (f g : (output → ℝ) → ℝ) {Cf Cg Kf Kg : ℝ≥0}
    (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g)
    (hfb : ∀ z, |f z| ≤ Cf) (hgb : ∀ z, |g z| ≤ Cg)
    (C V : Fin m → ℝ≥0)
    (hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j) :
    (∀ z, 0 ≤ allocatedProbabilityProfileTorusKernel B U b S o p A f g z ∧
      allocatedProbabilityProfileTorusKernel B U b S o p A f g z ≤
        allocatedProfileErrorCap B U b S (O := O) A Cf Cg V) ∧
    LipschitzWith (allocatedProfileErrorLip B U b S (O := O) A Cf Cg Kf Kg C V)
      (allocatedProbabilityProfileTorusKernel B U b S o p A f g) := by
  have h := allocatedProbabilityProfileAmbientKernel_bounds B U b S o p A f g hf hg hfb hgb C V hC hV
  exact ⟨smallBoxTorusKernel_range _ (NNReal.coe_nonneg _) h.1
      (allocatedProbabilityProfileAmbientKernel_support B U b S o p A f g),
    smallBoxTorusKernel_lipschitz _ h.2 (fun z => (h.1 z).1)
      (allocatedProbabilityProfileAmbientKernel_support B U b S o p A f g)⟩

theorem exists_allocated_probability_profile_fourier (A : ℝ≥0)
    (f g : (output → ℝ) → ℝ) {Cf Cg Kf Kg : ℝ≥0}
    (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g)
    (hfb : ∀ z, |f z| ≤ Cf) (hgb : ∀ z, |g z| ≤ Cg)
    (C V : Fin m → ℝ≥0)
    (hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    {δ P : ℝ} (hδ : 0 < δ) (hP : 0 ≤ P)
    (hdim : (Fintype.card (JetAmbientIndex O J) : ℝ) ≤ P)
    (hLip : (allocatedProfileErrorLip B U b S (O := O) A Cf Cg Kf Kg C V : ℝ) ≤ Real.exp P)
    (hδP : δ⁻¹ ≤ Real.exp P) :
    ∃ (F : Type) (inst : Fintype F), let _ : Fintype F := inst
    ∃ (frequency : F → JetAmbientIndex O J → ℤ) (c : F → ℂ),
      (Fintype.card F : ℝ) ≤ Real.exp (2 * P * (2 * P + 2) ^ 4) ∧
      (∀ a i, |(frequency a i : ℝ)| ≤ Real.exp ((2 * P + 2) ^ 4)) ∧
      (∑ a, ‖c a‖) ≤ Real.exp (2 * P * (2 * P + 2) ^ 4) *
        allocatedProfileErrorCap B U b S (O := O) A Cf Cg V ∧
      ∀ y, ‖(allocatedProbabilityProfileTorusKernel B U b S o p A f g y : ℂ) -
        ∑ a, c a * ∏ i, CircleFourier.character (frequency a i • y i)‖ ≤ δ := by
  have h := allocatedProbabilityProfileTorusKernel_bounds B U b S o p A f g hf hg hfb hgb C V hC hV
  have hl : LipschitzWith (allocatedProfileErrorLip B U b S (O := O) A Cf Cg Kf Kg C V)
      (fun y => (allocatedProbabilityProfileTorusKernel B U b S o p A f g y : ℂ)) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    rw [Complex.isometry_ofReal.dist_eq]
    exact h.2.dist_le_mul y z
  exact exists_ambient_torus_fourier_approximation _ _ _ hl
    (fun y => by simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h.1 y).1] using (h.1 y).2)
    hδ hP hdim hLip hδP

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedSpatialLawDensity
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule
open scoped BigOperators Classical Matrix

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U b S
local notation "rootAt" => (fun w => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u w))
local notation "dirsAt" => (fun w => allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u w))
local notation "axis" => coefficientJetAxisEquiv O I n
local notation "scale" => (∏ a, allocatedLongJetOutputScale B U b S (O := O) a)

variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0)
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hσ1 : ∀ j, σ j ≤ 1) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
variable (hsmall : ∀ j, R j ≤ allocatedPhysicalChartRadius (G := G) B α C 1 j)
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
variable [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
variable (g : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S) → EuclideanJetLayers U O → ℝ)
variable (hg : ∀ w, Continuous (g w)) (hg0 : ∀ w z, 0 ≤ g w z)
variable (hlaw : ∀ w, (realDensityMeasure μ (fun z => allocatedCoefficientDensity B U b hb o hR hσ S
    (quotientIntegerCover (coefficientIntegerLattice (K := LayerSamplerVariables G I n B) U) d z))).map
    (euclideanCoefficientJetMap U
      (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin (allocatedGridAxis (I := I) U b S.value) u w))
      (allocatedPhysicalCubeDirections B U b S x (principalAxisJoin (allocatedGridAxis (I := I) U b S.value) u w)) rows) =
    realDensityMeasure (Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))) (g w))

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (O := O) (E := E) U o b d
  (fun j _ => standardLatticeClosedQuarterBox (J j))

variable [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)]

variable [DecidableEq G] {D N : Type*} [Fintype D] [Fintype N] [DecidableEq N]
variable (c : D → N → ℤ) (index : D → N → PrincipalTupleIndex B (layerSamplerDegree I n))
variable (spatialRoot : G → ℤ) (selection : α ↪ G)
variable (hP : (selectedSpatialPivot spatialRoot (scalarCubeDifferenceMatrix x) selection).det ≠ 0)
variable (H : D → ℝ) (Q : D → N → ℝ) (hH : ∀ t, 0 < H t) (hQ : ∀ t j, 0 < Q t j)

local notation "spatialScale" => (∏ t, ∏ _i : Unit ⊕ α, H t : ℝ)
local notation "spatialLaw" => allocatedSpatialOutputLaw B U b S u c index x spatialRoot H Q hH hQ

include hσ1 hC hchart hsmall hg hg0 hlaw in
theorem allocatedSpatialLaw_density_comparison
    {M : ℕ} (hM : 0 < M) (hx : GoodScalarKernelTuple selection (1/(M : ℝ)) M x)
    (hroot : ∀ j, |spatialRoot j| ≤ (S.value : ℤ))
    (modulus : ℕ) [NeZero modulus] (hm : 0 < modulus)
    (hp : integerScalarLattice (Unit ⊕ α) (modulus : ℤ) ≤
      pivotFullImage (selectedSpatialPivot spatialRoot (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns spatialRoot (scalarCubeDifferenceMatrix x) selection))
    (label : PrincipalTupleIndex (fun a : {a // ¬grid a} => B a.val)
      (fun a => layerSamplerDegree I n a.val) → Option α → ZMod modulus)
    (hsize : ∀ t, (Fintype.card α + 1) * modulus ≤ principalAxisLength (fun a => ¬grid a) sides t)
    (v₀ : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides)
    (hv₀ : principalResidueLabel modulus v₀ = label)
    (hperiod : ∀ j, integerScalarLattice (O j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
    {ε : ℝ} (hpoint : ∀ z, |(allocatedLongResidueWeights B U b S modulus hm label hsize).mean
      (fun w => scale * allocatedLongJetDensity B U b hR hσ S x u w rows s hA hσ1 z) -
        allocatedLongJetProxy B U b S x u rows s hA modulus residue z| ≤ ε)
    {ρ ξ mesh : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (hwidth : ∀ t j, ((|c t j| : ℤ)+(sides (index t j) : ℤ) : ℝ)*Q t j ≤ ξ*H t)
    (hρ : 0 < ρ) (hscale : ∀ t, ρ ≤ H t/S.value) (hscaleQ : ∀ t j, ρ ≤ Q t j)
    (hlarge : smoothSpatialMeshThreshold α G N S.value ≤ ρ) (hmesh : 0 < mesh)
    (tv : Finset (D → (Unit ⊕ α) → ℤ))
    (htv : ∀ v ∈ tv, ∀ t i, |((spatialStar (v t) i : ℤ) : ℝ)/H t| ≤ 1)
    (point : (D → (Unit ⊕ α) → ℤ) → EuclideanJetLayers U O)
    (test : (D → (Unit ⊕ α) → ℤ) → ℂ) (htest : ∀ v ∈ tv, ‖test v‖ ≤ 1)
    (cap : (D → (Unit ⊕ α) → ℤ) → ℝ)
    (hcap : ∀ w, (allocatedLongResidueWeights B U b S modulus hm label hsize).weight w ≠ 0 →
      ∀ v ∈ tv, g w (point v) ≤ cap v)
    {Z : ℝ} (hZ : 0 < Z) :
    let spatialProxy := fun v => allocatedSpatialProxy B U b S u c index x spatialRoot selection hP H hH
      modulus label mesh v / (spatialScale : ℂ)
    let δ := smoothVectorSpatialError D N selection M S.value modulus ρ ξ mesh / spatialScale
    let proxy := restrictedChartDensity chart region 1 (fun z : MixedCoveredJetSource I O E n d =>
      allocatedCoveredFixedFactor B U b hR hσ S x u v₀ rows E d z.1 z.2 *
        (allocatedLongJetProxy B U b S x u rows s hA modulus residue (fun a => axis z.1 a.val) / scale))
    let error := restrictedChartDensity chart region 1 (fun z : MixedCoveredJetSource I O E n d =>
      allocatedCoveredFixedFactor B U b hR hσ S x u v₀ rows E d z.1 z.2 * (ε / scale))
    ‖(allocatedLongResidueWeights B U b S modulus hm label hsize).complexMean
        (fun w => ∑ v : tv, test v.val * (((spatialLaw w v.val).toReal : ℂ) * (g w (point v.val) : ℂ))) /
        (Z : ℂ) - (∑ v : tv, test v.val * (spatialProxy v.val * (proxy (point v.val) : ℂ))) / (Z : ℂ)‖ ≤
      (∑ v : tv, (δ * cap v.val + ‖spatialProxy v.val‖ * error (point v.val))) / Z := by
  intro spatialProxy δ proxy error
  have hspatialScale : 0 < spatialScale :=
    Finset.prod_pos (fun t _ => Finset.prod_pos (fun _ _ => hH t))
  have hspatialScaleC : (spatialScale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hspatialScale.ne'
  have hδ : 0 ≤ δ := div_nonneg
    (smoothVectorSpatialError_nonneg D N selection M S.value modulus hρ.le hξ0 hmesh.le) hspatialScale.le
  have hspatial (w) (hw : (allocatedLongResidueWeights B U b S modulus hm label hsize).weight w ≠ 0)
      (v : tv) : ‖((spatialLaw w v.val).toReal : ℂ) - spatialProxy v.val‖ ≤ δ := by
    have he := allocatedSpatial_site_error B U b S u c index x spatialRoot selection hP H Q hH hQ
      hM hx hroot modulus hp hξ0 hξ1 hwidth hρ hscale hscaleQ hlarge hmesh w v.val (htv v.val v.property)
    rw [allocatedLongResidueWeights_support_label B U b S modulus hm label hsize w hw] at he
    have hid (a : ℝ) (b : ℂ) : (a : ℂ) - b / (spatialScale : ℂ) =
        ((spatialScale * a : ℝ) - b) / (spatialScale : ℂ) := by
      rw [Complex.ofReal_mul, sub_div, mul_div_cancel_left₀ _ hspatialScaleC]
    change ‖((spatialLaw w v.val).toReal : ℂ) - _ / (spatialScale : ℂ)‖ ≤ δ
    rw [hid, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hspatialScale]
    exact div_le_div_of_nonneg_right he hspatialScale.le
  exact allocatedResidue_spatial_density_comparison B U b hR hσ S x u rows s hA
    hb o hσ1 C hC hchart hsmall bW d μ ν g hg hg0 hlaw modulus hm label hsize v₀ hv₀ hperiod residue hpoint
    (fun v : tv => point v.val) (fun w (v : tv) => ((spatialLaw w v.val).toReal : ℂ))
    (fun v : tv => spatialProxy v.val) (fun v : tv => test v.val) (fun _ => δ) (fun v : tv => cap v.val)
    (fun _ => hδ) (fun v => htest v.val v.property) hspatial
    (fun w hw v => hcap w hw v.val v.property) hZ

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedProxyAccuracy
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

def coefficientErrorAccuracyLog {A : Type*} [Semiring A] (P E : A) : A :=
  coefficientErrorSpatialLog P + coefficientMajorantMassLog P + E + 3

noncomputable def coefficientErrorAccuracy (P E : ℝ) : ℝ :=
  Real.exp (-coefficientErrorAccuracyLog P E)

theorem coefficientErrorAccuracy_bounds {P E : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) :
    0 < coefficientErrorAccuracy P E ∧ coefficientErrorAccuracy P E ≤ 1 ∧
      (coefficientErrorAccuracy P E)⁻¹ = Real.exp (coefficientErrorAccuracyLog P E) := by
  have hs := coefficientErrorSpatialLog_nonneg hP
  have hm := coefficientMajorantMassLog_nonneg hP
  have hlog : 0 ≤ coefficientErrorAccuracyLog P E := by
    unfold coefficientErrorAccuracyLog
    positivity
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hlog), ?_⟩
  rw [coefficientErrorAccuracy, ← Real.exp_neg, neg_neg]

theorem coefficientErrorAccuracy_loss_bound {P E S H : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E)
    (hH0 : 0 ≤ H) (hS : S ≤ Real.exp (coefficientErrorSpatialLog P))
    (hH : H ≤ Real.exp (coefficientMajorantMassLog P)) :
    S * (coefficientErrorAccuracy P E * H + 2 * coefficientErrorAccuracy P E +
      coefficientErrorAccuracy P E) ≤ Real.exp (-E) := by
  let a := coefficientErrorAccuracy P E
  have ha : 0 ≤ a := (coefficientErrorAccuracy_bounds hP hE).1.le
  have hmass : 1 ≤ Real.exp (coefficientMajorantMassLog P) :=
    Real.one_le_exp (coefficientMajorantMassLog_nonneg hP)
  have haMass : a ≤ a * Real.exp (coefficientMajorantMassLog P) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hmass ha
  have h4 : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  change S * (a * H + 2 * a + a) ≤ _
  calc
    _ ≤ Real.exp (coefficientErrorSpatialLog P) *
        (a * Real.exp (coefficientMajorantMassLog P) + 2 * a + a) := by gcongr
    _ ≤ Real.exp (coefficientErrorSpatialLog P) *
        (4 * a * Real.exp (coefficientMajorantMassLog P)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (Real.exp_pos _).le
    _ = 4 * (Real.exp (coefficientErrorSpatialLog P) *
        Real.exp (-coefficientErrorAccuracyLog P E) * Real.exp (coefficientMajorantMassLog P)) := by
      unfold a coefficientErrorAccuracy
      ring
    _ = 4 * Real.exp (-E - 3) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      congr 1
      unfold coefficientErrorAccuracyLog
      ring
    _ ≤ Real.exp 3 * Real.exp (-E - 3) := mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem coefficientError_normalized_exp_bound {error E Z : ℝ}
    (herror : error ≤ Real.exp (-(E + 1))) (hZ : 1 / 2 ≤ Z) :
    error / Z ≤ Real.exp (-E) := by
  have hZ0 : 0 < Z := by linarith
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he : 2 * Real.exp (-(E + 1)) ≤ Real.exp (-E) := by
    calc
      _ ≤ Real.exp 1 * Real.exp (-(E + 1)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  apply (div_le_iff₀ hZ0).mpr
  calc
    error ≤ Real.exp (-(E + 1)) := herror
    _ = Real.exp (-(E + 1)) * 2 * (1 / 2) := by ring
    _ ≤ Real.exp (-E) * (1 / 2) := by nlinarith
    _ ≤ Real.exp (-E) * Z := mul_le_mul_of_nonneg_left hZ (Real.exp_pos _).le

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators Classical NNReal

noncomputable def allocatedCoefficientAccuracyLog (m : ℕ) (p E : ℝ) : ℝ :=
  coefficientErrorAccuracyLog (allocatedComparisonDimension m p + 1) E

noncomputable def allocatedCoefficientAccuracy (m : ℕ) (p E : ℝ) : ℝ :=
  coefficientErrorAccuracy (allocatedComparisonDimension m p + 1) E

theorem allocatedCoefficientAccuracy_bounds (m : ℕ) {p E : ℝ} (hp : 0 ≤ p) (hE : 0 ≤ E) :
    0 < allocatedCoefficientAccuracy m p E ∧ allocatedCoefficientAccuracy m p E ≤ 1 ∧
      (allocatedCoefficientAccuracy m p E)⁻¹ = Real.exp (allocatedCoefficientAccuracyLog m p E) := by
  have hD := (allocatedComparisonDimension_bounds m hp).1
  exact coefficientErrorAccuracy_bounds (by positivity) hE

theorem exists_allocatedCoefficientAccuracyLog_bound (m : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ {p E : ℝ}, 0 ≤ p → 0 ≤ E →
      allocatedCoefficientAccuracyLog m p E ≤ (p + E + a) ^ a := by
  let poly : Polynomial ℕ :=
    coefficientErrorAccuracyLog (allocatedComparisonDimension m Polynomial.X + 1) Polynomial.X
  obtain ⟨a, ha, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro p E hp hE
  have hmono : allocatedCoefficientAccuracyLog m p E ≤
      allocatedCoefficientAccuracyLog m (p + E) (p + E) := by
    have hpq : p ≤ p + E := le_add_of_nonneg_right hE
    have hEq : E ≤ p + E := le_add_of_nonneg_left hp
    unfold allocatedCoefficientAccuracyLog coefficientErrorAccuracyLog coefficientErrorSpatialLog
      coefficientErrorVolumeLog anisotropicSpatialCapLog coefficientMajorantMassLog
      allocatedComparisonDimension
    gcongr
  apply hmono.trans
  simpa [poly, allocatedCoefficientAccuracyLog, coefficientErrorAccuracyLog,
    coefficientErrorSpatialLog, coefficientErrorVolumeLog, anisotropicSpatialCapLog,
    coefficientMajorantMassLog, allocatedComparisonDimension, Polynomial.eval₂_pow]
    using hbound (p + E) (add_nonneg hp hE)

theorem exists_allocatedCoefficientAccuracy_budget (m : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ {p E : ℝ}, 0 ≤ p → 0 ≤ E →
      0 < allocatedCoefficientAccuracy m p E ∧ allocatedCoefficientAccuracy m p E ≤ 1 ∧
        (allocatedCoefficientAccuracy m p E)⁻¹ ≤ Real.exp ((p + E + a) ^ a) := by
  obtain ⟨a, ha, hlog⟩ := exists_allocatedCoefficientAccuracyLog_bound m
  refine ⟨a, ha, ?_⟩
  intro p E hp hE
  obtain ⟨hpos, hone, hinv⟩ := allocatedCoefficientAccuracy_bounds m hp hE
  exact ⟨hpos, hone, hinv.le.trans (Real.exp_le_exp.mpr (hlog hp hE))⟩

theorem allocatedCoefficientErrorAccuracy_bound {m dim : ℕ} {G : Type*} [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    {O : Fin m → Type*} [∀ j, Fintype (O j)]
    (rows : ∀ j, O j → Finset (Fin dim)) (hdim : dim ≤ m + 1)
    (hinj : ∀ j, Function.Injective (rows j))
    (X : Type*) [Fintype X] (selection : Fin dim ↪ G) (C : Fin m → ℝ≥0)
    {p E : ℝ} (hp : 0 ≤ p) (hE : 0 ≤ E)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p) (hX : (Fintype.card X : ℝ) ≤ p)
    (hC : ∀ j, (C j : ℝ) ≤ Real.exp p)
    {M period : ℕ} (hM : 0 < M) (hMP : (M : ℝ) ≤ Real.exp p)
    (hperiod : period ≤ M ^ (m + 1))
    {D W L : ℝ} (hD : D ≤ Real.exp p) (hL : 1 ≤ L) (hW : 0 ≤ W) (hWL : W ≤ D * L) :
    let a := allocatedCoefficientAccuracy m p E
    let Aerr := coefficientDeckPeriodCap O Q period
    let Cψ := ((period : ℝ) ^ Fintype.card (Unit ⊕ Fin dim) *
      anisotropicSpatialDensityCap selection (1 / (M : ℝ))) ^ Fintype.card X
    let Vsp := (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
      (((1 + W) / L) ^ dim) ^ Fintype.card X
    let Merr := a * Aerr *
      (2 * (∑ j, (C j : ℝ) * ((Fintype.card (J j) : ℝ) + 1)) + 1) ^
        Fintype.card (Σ a : LayerSamplerAxis I n, O a.1)
    Cψ * (Vsp * (Merr + 2 * a + a)) ≤ Real.exp (-E) := by
  intro a Aerr Cψ Vsp Merr
  let F := allocatedComparisonDimension m p
  let P := F + 1
  have hdim' : Fintype.card (Fin dim) ≤ m + 1 := by simpa only [Fintype.card_fin] using hdim
  have hd := allocatedComparisonDimensions_of_primitive B rows hdim' hinj hp hvars hI hn
  have hP : 0 ≤ P := by dsimp [P, F]; linarith [hd.nonneg]
  have hFP : F ≤ P := by dsimp [P]; linarith
  have hpP : p ≤ P := ((allocatedComparisonDimension_bounds m hp).2.2.1).trans hFP
  have hmP : ((m + 1 : ℕ) : ℝ) ≤ P := by
    have hm := hd.degree
    dsimp [P, F]
    push_cast
    linarith
  have hqP : ((dim + 1 : ℕ) : ℝ) ≤ P := by
    have hq : (dim : ℝ) ≤ F := by simpa only [Fintype.card_fin] using hd.cube
    dsimp [P]
    push_cast
    linarith
  have he := Real.exp_le_exp.mpr hpP
  have hper := coefficientErrorPeriod_exp_sq hP hmP (hMP.trans he) hperiod
  obtain ⟨_hspatial0, hspatial⟩ := coefficientErrorSpatialFactor_exp_bound dim X selection hP hM
    (hMP.trans he) hper hqP (hd.kernel_variables.trans hFP) (hX.trans hpP) hL hW (hD.trans he) hWL
  have hQP (j : Fin m) : (Fintype.card (Q j) : ℝ) ≤ P :=
    (Nat.cast_le.mpr (coefficientLatticeBasis_card_le U b hb bW j)).trans ((hJ j).trans hpP)
  have hmass := coefficientMajorantMassFactor_exp_bound O Q J C period
    (Fintype.card (Σ a : LayerSamplerAxis I n, O a.1)) hP (hd.degree.trans hFP)
    (fun j => (hd.rows j).trans hFP) hQP (fun j => (hJ j).trans hpP) (hd.outputs.trans hFP)
    (fun j => (hC j).trans he) hper
  have hmass0 : 0 ≤ Aerr *
      (2 * (∑ j, (C j : ℝ) * ((Fintype.card (J j) : ℝ) + 1)) + 1) ^
        Fintype.card (Σ a : LayerSamplerAxis I n, O a.1) :=
    mul_nonneg (coefficientDeckPeriodCap_nonneg O Q period) (by positivity)
  have hsmall := coefficientErrorAccuracy_loss_bound hP hE hmass0 hspatial hmass
  calc
    _ = (Cψ * Vsp) * (a * (Aerr *
        (2 * (∑ j, (C j : ℝ) * ((Fintype.card (J j) : ℝ) + 1)) + 1) ^
          Fintype.card (Σ a : LayerSamplerAxis I n, O a.1)) + 2 * a + a) := by dsimp [Merr]; ring
    _ ≤ _ := hsmall

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators Classical NNReal

theorem allocatedCoefficientAccuracy_proxy_error {m dim : ℕ} {G : Type*} [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    {O : Fin m → Type*} [∀ j, Fintype (O j)]
    (rows : ∀ j, O j → Finset (Fin dim)) (hdim : dim ≤ m + 1)
    (hinj : ∀ j, Function.Injective (rows j))
    (C : Fin m → ℝ≥0)
    {p E : ℝ} (hp : 0 ≤ p) (hE : 0 ≤ E)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p)
    (hC : ∀ j, (C j : ℝ) ≤ Real.exp p)
    {M period : ℕ} (hMP : (M : ℝ) ≤ Real.exp p)
    (hperiod : period ≤ M ^ (m + 1)) :
    let a := allocatedCoefficientAccuracy m p E
    let H := coefficientDeckPeriodCap O Q period *
      (2 * (∑ j, (C j : ℝ) * ((Fintype.card (J j) : ℝ) + 1)) + 1) ^
        Fintype.card (Σ a : LayerSamplerAxis I n, O a.1)
    a * H + 2 * a + a ≤ Real.exp (-E) := by
  intro a H
  let F := allocatedComparisonDimension m p
  let P := F + 1
  have hdim' : Fintype.card (Fin dim) ≤ m + 1 := by simpa only [Fintype.card_fin] using hdim
  have hd := allocatedComparisonDimensions_of_primitive B rows hdim' hinj hp hvars hI hn
  have hP : 0 ≤ P := by dsimp [P, F]; linarith [hd.nonneg]
  have hFP : F ≤ P := by dsimp [P]; linarith
  have hpP : p ≤ P := ((allocatedComparisonDimension_bounds m hp).2.2.1).trans hFP
  have hmP : ((m + 1 : ℕ) : ℝ) ≤ P := by
    have hm := hd.degree
    dsimp [P, F]
    push_cast
    linarith
  have he := Real.exp_le_exp.mpr hpP
  have hper := coefficientErrorPeriod_exp_sq hP hmP (hMP.trans he) hperiod
  have hQP (j : Fin m) : (Fintype.card (Q j) : ℝ) ≤ P :=
    (Nat.cast_le.mpr (coefficientLatticeBasis_card_le U b hb bW j)).trans ((hJ j).trans hpP)
  have hmass := coefficientMajorantMassFactor_exp_bound O Q J C period
    (Fintype.card (Σ a : LayerSamplerAxis I n, O a.1)) hP (hd.degree.trans hFP)
    (fun j => (hd.rows j).trans hFP) hQP (fun j => (hJ j).trans hpP) (hd.outputs.trans hFP)
    (fun j => (hC j).trans he) hper
  have hmass0 : 0 ≤ H :=
    mul_nonneg (coefficientDeckPeriodCap_nonneg O Q period) (by positivity)
  have hsmall := coefficientErrorAccuracy_loss_bound hP hE hmass0
    (Real.one_le_exp (coefficientErrorSpatialLog_nonneg hP)) hmass
  simpa only [one_mul, a, P, F, allocatedCoefficientAccuracy] using hsmall

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedPrescribedSpatialData
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Matrix NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable [∀ j : Fin m, DecidableEq (BoundedIntegerExponent G (j.val+1))]
variable [∀ j : Fin m, DecidableEq (AllocatedNonkernelCoefficient (G := G) B j)]
variable (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U b S
local notation "lengths" => principalAxisLength (fun a => ¬grid a) sides

theorem allocatedGoodKernel_prescribed_spatial_data {M : ℕ} (hM : 0 < M)
    (selection : α ↪ G) (hx : GoodScalarKernelTuple selection (1/(M : ℝ)) M x)
    (hq : Fintype.card α ≤ m+1) (hinj : ∀ j, Function.Injective (rows j))
    (hrows : ∀ j o, (rows j o).card ≤ j.val+1) (hσ1 : ∀ j, σ j ≤ 1)
    {P E η : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) (hη : 0 < η) (hη1 : η ≤ 1)
    (hMP : (M : ℝ) ≤ Real.exp P) (hRP : ∀ j, R j ≤ Real.exp P)
    (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ)+1 ≤ Real.exp P)
    (hηE : η⁻¹ ≤ Real.exp E)
    (hlarge : Real.exp (allocatedJointLengthLog (G := G) B α O P E) ≤ S.value) :
    ∃ (modulus : ℕ) (hm : 0 < modulus), modulus ≤ M^(m+1) ∧
      (∀ root : G → ℤ, integerScalarLattice (Unit ⊕ α) (modulus : ℤ) ≤
        pivotFullImage (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) selection)
          (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) selection)) ∧
      (∀ j, integerScalarLattice (O j) (modulus : ℤ) ≤
        (scalarKernelIntegerJet x (j.val+1) (rows j)).mulVecLin.range) ∧
      ∃ (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
        (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0),
      (∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val+1) (rows j) (s j) (hA j) (1/(M : ℝ))) ∧
      ∃ hsize : ∀ d, (Fintype.card α+1)*modulus ≤ lengths d,
      ∀ (u : PrincipalAxisTuples (α := α) grid sides)
        (r : PrincipalTupleIndex (fun a : {a // ¬grid a} => B a.val)
          (fun a => layerSamplerDegree I n a.val) → Option α → ZMod modulus),
      ∃ (reference : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides)
        (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus)),
        principalResidueLabel modulus reference = r ∧
        (∀ v, (allocatedLongResidueWeights B U b S modulus hm r hsize).weight v ≠ 0 → ∀ j,
          integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u rows j v) modulus = residue j) ∧
        ∀ z : AllocatedLongJetRows B U b S O,
        |(allocatedLongResidueWeights B U b S modulus hm r hsize).mean
            (fun v => (∏ a, allocatedLongJetOutputScale B U b S (O := O) a) *
              allocatedLongJetDensity B U b hR hσ S x u v rows s hA hσ1 z) -
          allocatedLongJetProxy B U b S x u rows s hA modulus residue z| ≤ η := by
  obtain ⟨modulus, hm, hmod, hspatial, hperiod, s, hA, hi, hsize, hdata⟩ :=
    allocatedGoodKernel_prescribed_comparison B U b hR hσ S x rows hM selection hx
      hq hinj hrows hσ1 hP hE hη hη1 hMP hRP hRi hσi hcount hηE hlarge
  refine ⟨modulus, hm, hmod, hspatial, hperiod, s, hA, hi, hsize, ?_⟩
  intro u r
  obtain ⟨reference, href⟩ := exists_allocatedLongResidueReference B U b S modulus hm r hsize
  obtain ⟨residue, hr, he⟩ := hdata u r
  exact ⟨reference, residue, href, hr, he⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedProfileErrorLogBounds
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators Classical NNReal

def allocatedProfileErrorLog {A : Type*} [Semiring A] (P : A) : A :=
  2 * allocatedErrorKernelLog P + 7 * P + 3

theorem allocatedProfileErrorLog_nonneg {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ allocatedProfileErrorLog P := by
  have h := allocatedErrorKernelLog_nonneg hP
  unfold allocatedProfileErrorLog
  positivity

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]

theorem allocatedProfileError_exp_bounds (A Cf Cg Kf Kg : ℝ≥0) (C V : Fin m → ℝ≥0)
    {P : ℝ} (hP : 0 ≤ P) (hm : (m : ℝ) ≤ P)
    (haxes : (Fintype.card (LayerSamplerAxis I n) : ℝ) ≤ P)
    (hout : (Fintype.card (Σ a : LayerSamplerAxis I n, O a.1) : ℝ) ≤ P)
    (hO : ∀ j, (Fintype.card (O j) : ℝ) ≤ P)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (hA : (A : ℝ) ≤ Real.exp P)
    (hK : (S.value : ℝ) ^ (layerTailDegree m + 1) ≤ Real.exp P)
    (hC : ∀ j, (C j : ℝ) ≤ Real.exp P) (hV : ∀ j, (V j : ℝ) ≤ Real.exp P)
    (hCf : (Cf : ℝ) ≤ Real.exp P) (hCg : (Cg : ℝ) ≤ Real.exp P)
    (hKf : (Kf : ℝ) ≤ Real.exp P) (hKg : (Kg : ℝ) ≤ Real.exp P) :
    (allocatedProfileErrorCap B U b S (O := O) A Cf Cg V : ℝ) ≤
      Real.exp (allocatedProfileErrorLog P) ∧
    (allocatedProfileErrorLip B U b S (O := O) A Cf Cg Kf Kg C V : ℝ) ≤
      Real.exp (allocatedProfileErrorLog P) := by
  have hb := allocatedErrorKernel_exp_bounds B U b S 1 A C V hP hm haxes hout hO hJ
    le_rfl hA hK hC hV
  have hlog := allocatedErrorKernelLog_nonneg hP
  have hcap : (Cf : ℝ) + Cg ≤ Real.exp (2 * P + 1) := by
    simpa only [two_mul] using add_le_exp_add_one hP hP hCf hCg
  have hlip : (Kf : ℝ) + Kg ≤ Real.exp (2 * P + 1) := by
    simpa only [two_mul] using add_le_exp_add_one hP hP hKf hKg
  have hmE : (m : ℝ) ≤ Real.exp P := hm.trans (by linarith [Real.add_one_le_exp P])
  have hsum : (∑ j, (C j : ℝ) * Fintype.card (J j)) ≤ Real.exp (3 * P) := by
    calc
      _ ≤ ∑ _j : Fin m, Real.exp (2 * P) := Finset.sum_le_sum (fun j _ => by
        calc
          _ ≤ Real.exp P * Real.exp P := mul_le_mul (hC j)
            ((hJ j).trans (by linarith [Real.add_one_le_exp P])) (by positivity) (by positivity)
          _ = _ := by rw [← Real.exp_add]; congr 1; ring)
      _ = (m : ℝ) * Real.exp (2 * P) := by simp
      _ ≤ Real.exp P * Real.exp (2 * P) := mul_le_mul_of_nonneg_right hmE (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hfirst : (allocatedErrorKernelCap B U b S (O := O) 1 A V : ℝ) *
      (((Kf : ℝ) + Kg) * (∑ j, (C j : ℝ) * Fintype.card (J j))) ≤
      Real.exp (allocatedErrorKernelLog P + 5 * P + 1) := by
    calc
      _ ≤ Real.exp (allocatedErrorKernelLog P) * (Real.exp (2 * P + 1) * Real.exp (3 * P)) := by
        gcongr
        exact hb.1
      _ = _ := by simp only [← Real.exp_add]; congr 1; ring
  have hsecond : ((Cf : ℝ) + Cg) * (allocatedErrorKernelLip B U b S (O := O) 1 A C V : ℝ) ≤
      Real.exp (allocatedErrorKernelLog P + 2 * P + 1) := by
    calc
      _ ≤ Real.exp (2 * P + 1) * Real.exp (allocatedErrorKernelLog P) := by
        gcongr
        exact hb.2
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  constructor
  · unfold allocatedProfileErrorCap
    simp only [NNReal.coe_mul, NNReal.coe_add]
    calc
      _ ≤ Real.exp (allocatedErrorKernelLog P) * Real.exp (2 * P + 1) := by
        gcongr
        exact hb.1
      _ = Real.exp (allocatedErrorKernelLog P + (2 * P + 1)) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by unfold allocatedProfileErrorLog; linarith)
  · unfold allocatedProfileErrorLip
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sum, NNReal.coe_natCast]
    have h := add_le_exp_add_one (by positivity) (by positivity) hfirst hsecond
    exact h.trans_eq (congrArg Real.exp (by unfold allocatedProfileErrorLog; ring))

def allocatedProfileFourierInput {A : Type*} [Semiring A] (P : A) : A :=
  P + P ^ 3 + allocatedProfileErrorLog P

def allocatedProfileFourierOutput {A : Type*} [Semiring A] (P : A) : A :=
  let L := allocatedProfileFourierInput P
  P + 2 * L * (2 * L + 2) ^ 4 + L + (2 * L + 2) ^ 4

theorem allocatedProfileError_fourier_budget (A Cf Cg Kf Kg : ℝ≥0) (C V : Fin m → ℝ≥0)
    {P δ : ℝ} (hP : 0 ≤ P) (hm : (m : ℝ) ≤ P)
    (haxes : (Fintype.card (LayerSamplerAxis I n) : ℝ) ≤ P)
    (hout : (Fintype.card (Σ a : LayerSamplerAxis I n, O a.1) : ℝ) ≤ P)
    (hO : ∀ j, (Fintype.card (O j) : ℝ) ≤ P)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (hA : (A : ℝ) ≤ Real.exp P)
    (hK : (S.value : ℝ) ^ (layerTailDegree m + 1) ≤ Real.exp P)
    (hC : ∀ j, (C j : ℝ) ≤ Real.exp P) (hV : ∀ j, (V j : ℝ) ≤ Real.exp P)
    (hCf : (Cf : ℝ) ≤ Real.exp P) (hCg : (Cg : ℝ) ≤ Real.exp P)
    (hKf : (Kf : ℝ) ≤ Real.exp P) (hKg : (Kg : ℝ) ≤ Real.exp P)
    (hδ : δ⁻¹ ≤ Real.exp P) :
    let L := allocatedProfileFourierInput P
    let Q := allocatedProfileFourierOutput P
    0 ≤ L ∧ P ≤ Q ∧ (Fintype.card (JetAmbientIndex O J) : ℝ) ≤ L ∧
      δ⁻¹ ≤ Real.exp L ∧
      (allocatedProfileErrorLip B U b S (O := O) A Cf Cg Kf Kg C V : ℝ) ≤ Real.exp L ∧
      Real.exp ((2 * L + 2) ^ 4) ≤ Real.exp Q ∧
      Real.exp (2 * L * (2 * L + 2) ^ 4) * allocatedProfileErrorCap B U b S (O := O) A Cf Cg V ≤ Real.exp Q := by
  have hl := allocatedProfileErrorLog_nonneg hP
  have hL : 0 ≤ allocatedProfileFourierInput P := by unfold allocatedProfileFourierInput; positivity
  have hPL : P ≤ allocatedProfileFourierInput P := by
    unfold allocatedProfileFourierInput; nlinarith [pow_nonneg hP 3]
  have h3L : P ^ 3 ≤ allocatedProfileFourierInput P := by unfold allocatedProfileFourierInput; linarith
  have hlogL : allocatedProfileErrorLog P ≤ allocatedProfileFourierInput P := by
    unfold allocatedProfileFourierInput; nlinarith [pow_nonneg hP 3]
  have hb := allocatedProfileError_exp_bounds B U b S A Cf Cg Kf Kg C V hP hm haxes hout hO hJ
    hA hK hC hV hCf hCg hKf hKg
  have hF0 : 0 ≤ (2 * allocatedProfileFourierInput P + 2) ^ 4 := by positivity
  have hC0 : 0 ≤ 2 * allocatedProfileFourierInput P * (2 * allocatedProfileFourierInput P + 2) ^ 4 := by positivity
  have hQ : P ≤ allocatedProfileFourierOutput P := by unfold allocatedProfileFourierOutput; linarith
  have hfreq : (2 * allocatedProfileFourierInput P + 2) ^ 4 ≤ allocatedProfileFourierOutput P := by
    unfold allocatedProfileFourierOutput; linarith
  have hcoeff : 2 * allocatedProfileFourierInput P * (2 * allocatedProfileFourierInput P + 2) ^ 4 +
      allocatedProfileFourierInput P ≤ allocatedProfileFourierOutput P := by
    unfold allocatedProfileFourierOutput; nlinarith [sq_nonneg ((2 * allocatedProfileFourierInput P + 2) ^ 2)]
  refine ⟨hL, hQ, (jetAmbientIndex_card_le O J hP hm hO hJ).trans h3L,
    hδ.trans (Real.exp_le_exp.mpr hPL), hb.2.trans (Real.exp_le_exp.mpr hlogL),
    Real.exp_le_exp.mpr hfreq, ?_⟩
  calc
    _ ≤ Real.exp (2 * allocatedProfileFourierInput P * (2 * allocatedProfileFourierInput P + 2) ^ 4) *
        Real.exp (allocatedProfileFourierInput P) :=
      mul_le_mul_of_nonneg_left (hb.1.trans (Real.exp_le_exp.mpr hlogL)) (Real.exp_pos _).le
    _ = Real.exp (2 * allocatedProfileFourierInput P * (2 * allocatedProfileFourierInput P + 2) ^ 4 +
        allocatedProfileFourierInput P) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr hcoeff

theorem exists_allocatedProfileFourierOutput_bound :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ P : ℝ, 0 ≤ P → allocatedProfileFourierOutput P ≤ (P + a) ^ a := by
  let poly : Polynomial ℕ := allocatedProfileFourierOutput Polynomial.X
  obtain ⟨a, ha, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro P hP
  simpa [poly, allocatedProfileFourierOutput, allocatedProfileFourierInput,
    allocatedProfileErrorLog, allocatedErrorKernelLog, Polynomial.eval₂_pow] using hbound P hP

end Erdos3.VectorPolynomial

end

end OAI
end

