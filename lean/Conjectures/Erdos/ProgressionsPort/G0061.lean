import Conjectures.Erdos.ProgressionsPort.G0056
import Conjectures.Erdos.ProgressionsPort.G0057
import Conjectures.Erdos.ProgressionsPort.G0058

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Geometry.CoefficientDeckCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule

variable {K : Type*} {m : ℕ} {J B : Fin m → Type*}
variable [∀ j, Fintype (J j)] [∀ j, Fintype (B j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))

abbrev CoefficientDeckResidues (B : Fin m → Type*) (d : ℕ) :=
  ∀ j : Fin m, BoundedCoefficientExponent K (j.val + 1) → B j → ZMod d

noncomputable def coefficientKernelCoordinates (d : ℕ) :
    (quotientIntegerCover (coefficientIntegerLattice (K := K) U) d).ker ≃+
      ∀ j : Fin m, BoundedCoefficientExponent K (j.val + 1) →
        (quotientIntegerCover
          (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup d).ker :=
  (nsmulKernelCongr (G := CoefficientTorus (K := K) U)
    (H := EuclideanCoefficientLayers (K := K) U) (euclideanCoefficientEquiv (K := K) U) d).trans
    ((nsmulKernelPiEquiv (fun j : Fin m => BoundedCoefficientExponent K (j.val + 1) →
        euclideanSubspace (U j) ⧸
          (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup) d).trans
      (AddEquiv.piCongrRight fun j => nsmulKernelPiEquiv
        (fun _ : BoundedCoefficientExponent K (j.val + 1) => euclideanSubspace (U j) ⧸
          (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup) d))

theorem coefficientKernelCoordinates_val (d : ℕ)
    (x : (quotientIntegerCover (coefficientIntegerLattice (K := K) U) d).ker)
    (j : Fin m) (e : BoundedCoefficientExponent K (j.val + 1)) :
    (coefficientKernelCoordinates U d x j e).val = euclideanCoefficientEquiv U x.val j e := rfl

variable (bW : ∀ j, Basis (B j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

noncomputable def coefficientDeckKernelEquiv (d : ℕ) (hd : 0 < d) :
    CoefficientDeckResidues (K := K) B d ≃+
      (quotientIntegerCover (coefficientIntegerLattice (K := K) U) d).ker :=
  (AddEquiv.piCongrRight fun j : Fin m => AddEquiv.piCongrRight
    fun _ : BoundedCoefficientExponent K (j.val + 1) =>
      coverKernelBasisEquiv
        (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup
        (bW j) d hd).trans (coefficientKernelCoordinates U d).symm

theorem coefficientDeckKernelEquiv_coordinate (d : ℕ) (hd : 0 < d)
    (r : CoefficientDeckResidues (K := K) B d)
    (j : Fin m) (e : BoundedCoefficientExponent K (j.val + 1)) :
    euclideanCoefficientEquiv U (coefficientDeckKernelEquiv U bW d hd r).val j e =
      (coverKernelBasisEquiv
        (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup
        (bW j) d hd (r j e)).val := by
  change euclideanCoefficientEquiv U ((euclideanCoefficientEquiv U).symm _) j e = _
  rw [AddEquiv.apply_symm_apply]
  rfl

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CoefficientJetCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem arrayCoordinateTorus_integerMatrix {I S J : Type*} [Fintype I]
    (U : Submodule ℝ (J → ℝ)) (A : Matrix S I ℤ) (x : SubspaceArrayTorus I U) (s : S) :
    arrayCoordinateTorus U (integerMatrixTorusMap U A x) s =
      ∑ i, A s i • arrayCoordinateTorus U x i := by
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective (subspaceArrayIntegerLattice I U) x
  simp only [integerMatrixTorusMap_mk, arrayCoordinateTorus_mk]
  let a : S → I → ℤ := A
  let q := QuotientAddGroup.mk' (subspaceArrayIntegerLattice Unit U)
  change q (fun _ => matrixModuleAction (fun s i => (a s i : ℝ)) v s) =
    ∑ i, a s i • q (fun _ => v i)
  have he : (fun _ : Unit => matrixModuleAction (fun s i => (a s i : ℝ)) v s) =
      ∑ i, a s i • (fun _ : Unit => v i) := by
    funext u
    simp only [Finset.sum_apply, Pi.smul_apply]
    change (∑ i, (a s i : ℝ) • v i) = ∑ i, a s i • v i
    exact Finset.sum_congr rfl (fun i _ => Int.cast_smul_eq_zsmul ℝ (a s i) (v i))
  rw [he, map_sum]
  exact Finset.sum_congr rfl (fun i _ => map_zsmul q _ _)

namespace VectorPolynomial

theorem arrayCoordinateTorus_coefficientLayer {K : Type*} {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (x : CoefficientTorus (K := K) U)
    (j : Fin m) (e : BoundedCoefficientExponent K (j.val + 1)) :
    arrayCoordinateTorus (U j) (coefficientLayerTorus U j x) e =
      coefficientCoordinateTorus U x ⟨j, e⟩ := by
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective (coefficientIntegerLattice U) x
  rfl

theorem coefficientBooleanJetTorusMap_layer {α K : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] {m : ℕ} {O J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (root : K → ℤ) (D : Matrix α K ℤ)
    (rows : ∀ j, O j → Finset α) (x : CoefficientTorus (K := K) U) (j : Fin m) :
    coefficientBooleanJetTorusMap U root D rows x j =
      integerMatrixTorusMap (U j) (boundedCoefficientJetMatrix root D (j.val + 1) (rows j))
        (coefficientLayerTorus U j x) := by
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective (coefficientIntegerLattice U) x
  rw [coefficientBooleanJetTorusMap_mk]
  rfl

theorem euclideanCoefficientJetMap_apply {α K : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] {m : ℕ} {O J : Fin m → Type*}
    [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (root : K → ℤ) (D : Matrix α K ℤ) (rows : ∀ j, O j → Finset α)
    (x : CoefficientTorus (K := K) U) (j : Fin m) (o : O j) :
    euclideanCoefficientJetMap U root D rows x j o =
      ∑ e, boundedCoefficientJetMatrix root D (j.val + 1) (rows j) o e •
        euclideanCoefficientEquiv U x j e := by
  change (euclideanSubspaceTorusEquiv (U j)).symm
    (arrayCoordinateTorus (U j) (coefficientBooleanJetTorusMap U root D rows x j) o) = _
  rw [coefficientBooleanJetTorusMap_layer, arrayCoordinateTorus_integerMatrix, map_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [map_zsmul, arrayCoordinateTorus_coefficientLayer]
  rfl

end VectorPolynomial
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.OptionComplementCover
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct NNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {L : Option ι → Type*} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
  {s : ℕ} {d : Option ι → ℕ}
  (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))

noncomputable def optionProductSpaceEquiv :
    (pi D).Space ≃ (D none).Space × (pi (fun i => D (some i))).Space :=
  ((productSpaceEquiv D).trans Equiv.piOptionEquivProd).trans
    (Equiv.prodCongr (Equiv.refl _) (productSpaceEquiv (fun i => D (some i))).symm)

theorem optionProductSpaceEquiv_apply (x : (pi D).Space) :
    optionProductSpaceEquiv D x =
      (productSpaceEquiv D x none,
        (productSpaceEquiv (fun i => D (some i))).symm (fun i => productSpaceEquiv D x (some i))) := rfl

theorem optionProductSpaceEquiv_symm_apply
    (x : (D none).Space × (pi (fun i => D (some i))).Space) :
    (optionProductSpaceEquiv D).symm x =
      (productSpaceEquiv D).symm
        (Equiv.piOptionEquivProd.symm (x.1, productSpaceEquiv (fun i => D (some i)) x.2)) := rfl

variable [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
  [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
  [TopologicalSpace (ℝ ⊗[ℚ] (∀ i, L i))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L i))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, L i))] [T2Space (ℝ ⊗[ℚ] (∀ i, L i))]
  [TopologicalSpace (ℝ ⊗[ℚ] (∀ i, L (some i)))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L (some i)))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, L (some i)))]
  [T2Space (ℝ ⊗[ℚ] (∀ i, L (some i)))]

theorem optionProductSpaceEquiv_lipschitz :
    letI := (pi D).metricSpace
    letI := (D none).metricSpace
    letI := (pi (fun i => D (some i))).metricSpace
    LipschitzWith ((1 + productMetricBound (fun i => d (some i))) * productMetricBound d)
      (optionProductSpaceEquiv D) := by
  let : ∀ i, MetricSpace (D i).Space := fun i => (D i).metricSpace
  let := (pi D).metricSpace
  let := (pi (fun i => D (some i))).metricSpace
  have hpair : LipschitzWith (1 + productMetricBound (fun i => d (some i)))
      (fun x : (D none).Space × (∀ i, (D (some i)).Space) =>
        (x.1, (productSpaceEquiv (fun i => D (some i))).symm x.2)) := by
    have h := (LipschitzWith.prod_fst (α := (D none).Space)
      (β := ∀ i, (D (some i)).Space)).prodMk
      ((productSpaceEquiv_symm_lipschitz (fun i => D (some i))).comp
        (LipschitzWith.prod_snd (α := (D none).Space)))
    apply h.weaken
    simp only [mul_one]
    exact max_le (le_add_of_nonneg_right zero_le) (le_add_of_nonneg_left zero_le)
  have h := hpair.comp (piOptionEquivProd_isometry.lipschitzWith.comp (productSpaceEquiv_lipschitz D))
  have heq : (optionProductSpaceEquiv D : (pi D).Space → _) =
      (fun x => ((Equiv.piOptionEquivProd (productSpaceEquiv D x)).1,
        (productSpaceEquiv (fun i => D (some i))).symm
          (Equiv.piOptionEquivProd (productSpaceEquiv D x)).2)) := rfl
  rw [heq]
  simpa only [one_mul, Function.comp_def] using h

theorem optionProductSpaceEquiv_symm_lipschitz :
    letI := (pi D).metricSpace
    letI := (D none).metricSpace
    letI := (pi (fun i => D (some i))).metricSpace
    LipschitzWith ((1 + productMetricBound (fun i => d (some i))) * productMetricBound d)
      (optionProductSpaceEquiv D).symm := by
  let : ∀ i, MetricSpace (D i).Space := fun i => (D i).metricSpace
  let := (pi D).metricSpace
  let := (pi (fun i => D (some i))).metricSpace
  have hpair : LipschitzWith (1 + productMetricBound (fun i => d (some i)))
      (fun x : (D none).Space × (pi (fun i => D (some i))).Space =>
        (x.1, productSpaceEquiv (fun i => D (some i)) x.2)) := by
    have h := (LipschitzWith.prod_fst (α := (D none).Space)
      (β := (pi (fun i => D (some i))).Space)).prodMk
      ((productSpaceEquiv_lipschitz (fun i => D (some i))).comp
        (LipschitzWith.prod_snd (α := (D none).Space)))
    apply h.weaken
    simp only [mul_one]
    exact max_le (le_add_of_nonneg_right zero_le) (le_add_of_nonneg_left zero_le)
  have h := (productSpaceEquiv_symm_lipschitz D).comp
    ((optionPiIsometryEquiv (X := fun i => (D i).Space)).symm.isometry.lipschitzWith.comp hpair)
  have heq : ((optionProductSpaceEquiv D).symm : _ → (pi D).Space) =
      (fun x => (productSpaceEquiv D).symm
        ((optionPiIsometryEquiv (X := fun i => (D i).Space)).symm
          (x.1, productSpaceEquiv (fun i => D (some i)) x.2))) := rfl
  rw [heq]
  simpa only [one_mul, mul_comm, Function.comp_def] using h

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct

variable {ι H : Type*} [Fintype ι] [DecidableEq ι] [LieRing H] [LieAlgebra ℚ H]
  {L : ι → Type*} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
  {r t : ℕ} {d : ι → ℕ} (F : NilpotentLieFiltration H r)
  (D : ∀ i, RationalFilteredNilmanifold (L i) t (d i))

omit [DecidableEq ι] in
theorem productProjectionHom_realificationMap (φ : ∀ i, H →ₗ⁅ℚ⁆ L i)
    (x : F.realification.Group) (i : ι) :
    productProjectionHom D i
      (realificationMap (hnil := F.lowerCentralSeries_eq_bot)
        (hM := (pi D).filtration.lowerCentralSeries_eq_bot) (liePiMap φ) x) =
      realificationMap (hnil := F.lowerCentralSeries_eq_bot)
        (hM := (D i).filtration.lowerCentralSeries_eq_bot) (φ i) x := by
  apply NilpotentLieBCHGroup.ext
  exact realification_liePiEval_liePiMap φ x.coord i

end Erdos3.RationalFilteredNilmanifold

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct

variable {ι H : Type*} [Fintype ι] [DecidableEq ι] [LieRing H] [LieAlgebra ℚ H]
  {L : Option ι → Type*} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
  {r t : ℕ} {d : Option ι → ℕ} (F : NilpotentLieFiltration H r)
  (D : ∀ i, RationalFilteredNilmanifold (L i) t (d i))

theorem optionProductSpaceEquiv_realificationMap (φ : ∀ i, H →ₗ⁅ℚ⁆ L i)
    (x : F.realification.Group) :
    optionProductSpaceEquiv D
      (QuotientGroup.mk (realificationMap (hnil := F.lowerCentralSeries_eq_bot)
        (hM := (pi D).filtration.lowerCentralSeries_eq_bot) (liePiMap φ) x)) =
      (QuotientGroup.mk (realificationMap (hnil := F.lowerCentralSeries_eq_bot)
          (hM := (D none).filtration.lowerCentralSeries_eq_bot) (φ none) x),
        QuotientGroup.mk (realificationMap (hnil := F.lowerCentralSeries_eq_bot)
          (hM := (pi (fun i => D (some i))).filtration.lowerCentralSeries_eq_bot)
          (liePiMap (fun i => φ (some i))) x)) := by
  rw [optionProductSpaceEquiv_apply]
  apply Prod.ext
  · simp only [productSpaceEquiv_mk, productProjectionHom_realificationMap]
  · apply (productSpaceEquiv (fun i => D (some i))).injective
    rw [Equiv.apply_symm_apply]
    funext i
    simp only [productSpaceEquiv_mk, productProjectionHom_realificationMap]

omit [DecidableEq ι] in
theorem lowered_productProjectionHom_realificationMap {s n : ℕ}
    (Q : RationalFilteredNilmanifold (L none) s n) (φ : ∀ i, H →ₗ⁅ℚ⁆ L i)
    (x : F.realification.Group) :
    changeStep (D none).filtration.realification.lowerCentralSeries_eq_bot
      Q.filtration.realification.lowerCentralSeries_eq_bot
      (productProjectionHom D none (realificationMap (hnil := F.lowerCentralSeries_eq_bot)
        (hM := (pi D).filtration.lowerCentralSeries_eq_bot) (liePiMap φ) x)) =
      realificationMap (hnil := F.lowerCentralSeries_eq_bot)
        (hM := Q.filtration.lowerCentralSeries_eq_bot) (φ none) x := by
  rw [productProjectionHom_realificationMap]
  rfl

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct NNReal

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    (E : RationalFilteredNilmanifold L s d)

noncomputable def singletonProductSpace (y : E.Space) :
    (pi (fun _ : Unit => E)).Space :=
  (productSpaceEquiv (fun _ : Unit => E)).symm (fun _ => y)

@[simp] theorem productSpaceEquiv_singletonProductSpace (y : E.Space) (i : Unit) :
    productSpaceEquiv (fun _ : Unit => E) (E.singletonProductSpace y) i = y := by
  simp only [singletonProductSpace, Equiv.apply_symm_apply]

theorem productMetricBound_singleton (d : ℕ) :
    productMetricBound (fun _ : Unit => d) = coordinateLipschitzBound d d 1 := by
  simp [productMetricBound, Fintype.card_sigma]

theorem productMetricBound_singleton_le_exp {p : ℝ} (hp : 0 ≤ p) (hd : (d : ℝ) ≤ p) :
    (productMetricBound (fun _ : Unit => d) : ℝ) ≤ Real.exp ((p + 2) ^ 2) := by
  rw [productMetricBound_singleton]
  exact coordinateLipschitzBound_le_exp d d 1 hp hd hd
    (by simpa only [NNReal.coe_one] using Real.one_le_exp hp)

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    [TopologicalSpace (ℝ ⊗[ℚ] (Unit → L))]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] (Unit → L))]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] (Unit → L))] [T2Space (ℝ ⊗[ℚ] (Unit → L))]

theorem singletonProductSpace_lipschitz :
    letI := E.metricSpace
    letI := (pi (fun _ : Unit => E)).metricSpace
    LipschitzWith (productMetricBound (fun _ : Unit => d)) E.singletonProductSpace := by
  let := E.metricSpace
  let : ∀ _ : Unit, MetricSpace E.Space := fun _ => E.metricSpace
  let := (pi (fun _ : Unit => E)).metricSpace
  have hconstant : LipschitzWith 1 (fun y : E.Space => fun _ : Unit => y) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    apply (dist_pi_le_iff (by positivity)).mpr
    intro i
    simp only [NNReal.coe_one, one_mul, le_refl]
  have h := (productSpaceEquiv_symm_lipschitz (fun _ : Unit => E)).comp hconstant
  rw [mul_one] at h
  exact h

omit [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    [TopologicalSpace (ℝ ⊗[ℚ] (Unit → L))]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] (Unit → L))]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] (Unit → L))] [T2Space (ℝ ⊗[ℚ] (Unit → L))] in

theorem singletonProductSpace_realificationMap
    {H : Type*} [LieRing H] [LieAlgebra ℚ H] {r : ℕ}
    (F : NilpotentLieFiltration H r) (φ : H →ₗ⁅ℚ⁆ L)
    (x : F.realification.Group) :
    E.singletonProductSpace
        (QuotientGroup.mk (realificationMap (hnil := F.lowerCentralSeries_eq_bot)
          (hM := E.filtration.lowerCentralSeries_eq_bot) φ x)) =
      QuotientGroup.mk (realificationMap (hnil := F.lowerCentralSeries_eq_bot)
        (hM := (pi (fun _ : Unit => E)).filtration.lowerCentralSeries_eq_bot)
        (liePiMap (fun _ : Unit => φ)) x) := by
  apply (productSpaceEquiv (fun _ : Unit => E)).injective
  rw [singletonProductSpace, Equiv.apply_symm_apply]
  funext i
  rw [productSpaceEquiv_mk, productProjectionHom_realificationMap]

end Erdos3.RationalFilteredNilmanifold

end

section

universe u v

namespace Erdos3

open Module NilpotentLieBCHGroup
open scoped TensorProduct

variable {ι : Type v} {L₀ : Type u} {L : ι → Type u}
  [LieRing L₀] [LieAlgebra ℚ L₀] [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]

def optionComplementMaps : ∀ j : {j : Option ι // j ≠ none},
    (∀ i, L i) →ₗ⁅ℚ⁆ optionLieSpace L₀ L j.val
  | ⟨none, h⟩ => False.elim (h rfl)
  | ⟨some i, _⟩ => liePiEval i

def optionComplementMap : (∀ i, L i) →ₗ⁅ℚ⁆
    (∀ j : {j : Option ι // j ≠ none}, optionLieSpace L₀ L j.val) :=
  liePiMap (optionComplementMaps (L₀ := L₀) (L := L))

theorem optionComplementMap_some (x : ∀ i, L i) (i : ι) (h : some i ≠ (none : Option ι)) :
    optionComplementMap (L₀ := L₀) x ⟨some i, h⟩ = x i := rfl

theorem optionComplementMap_comp_someProjection :
    (optionComplementMap (L₀ := L₀) (L := L)).comp
      (liePiMap (fun i => (liePiEval (some i) :
        (∀ j : Option ι, optionLieSpace L₀ L j) →ₗ⁅ℚ⁆ L i))) =
      liePiMap (fun j : {j : Option ι // j ≠ none} => liePiEval j.val) := by
  ext x j
  rcases j with ⟨j, hj⟩
  cases j with
  | none => exact False.elim (hj rfl)
  | some i => rfl

namespace RationalFilteredNilmanifold

variable [Fintype ι] [DecidableEq ι] {s d₀ : ℕ} {d : ι → ℕ}
  (D₀ : RationalFilteredNilmanifold L₀ s d₀)
  (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))

noncomputable def optionComplementFactors : ∀ j : {j : Option ι // j ≠ none},
    RationalFilteredNilmanifold (optionLieSpace L₀ L j.val) s (optionDimension d₀ d j.val) :=
  fun j => optionFactors D₀ D j.val

omit [DecidableEq ι] in
theorem optionComplementMap_logHeight
    (i : Fin (Fintype.card (Σ j : {j : Option ι // j ≠ none}, Fin (optionDimension d₀ d j.val))))
    (j : Fin (Fintype.card (Σ i, Fin (d i)))) :
    rationalLogHeight ((pi (optionComplementFactors D₀ D)).basis.repr
      (optionComplementMap (L₀ := L₀) ((pi D).basis j)) i) = 0 := by
  rw [productFinBasis_repr]
  generalize heq : (Fintype.equivFin
    (Σ j : {j : Option ι // j ≠ none}, Fin (optionDimension d₀ d j.val))).symm i = z
  rcases z with ⟨⟨z, hz⟩, k⟩
  cases z with
  | none => exact False.elim (hz rfl)
  | some a =>
    change Fin (d a) at k
    change rationalLogHeight ((D a).basis.repr (((pi D).basis j) a) k) = 0
    rw [productFinBasis_repr_component D, Basis.repr_self]
    by_cases h : j = Fintype.equivFin (Σ i, Fin (d i)) ⟨a, k⟩ <;> simp [h, rationalLogHeight]

omit [DecidableEq ι] in
theorem optionComplementMap_lattice :
    (pi D).lattice ≤ (pi (optionComplementFactors D₀ D)).lattice.comap
      (mapOfSteps (hL := (pi D).filtration.lowerCentralSeries_eq_bot)
        (hM := (pi (optionComplementFactors D₀ D)).filtration.lowerCentralSeries_eq_bot)
        (optionComplementMap (L₀ := L₀))) := by
  intro x hx
  apply (mem_piBCHSubgroup _ _ _).mpr
  rintro ⟨j, hj⟩
  cases j with
  | none => exact False.elim (hj rfl)
  | some i => exact (mem_piBCHSubgroup _ _ x).mp hx i

noncomputable def optionComplementOrbits {σ : Type*} {w : σ → ℕ}
    (g : ∀ i, (D i).filtration.realification.PolynomialOrbit w) :
    ∀ j, ((optionComplementFactors D₀ D) j).filtration.realification.PolynomialOrbit w
  | ⟨none, h⟩ => False.elim (h rfl)
  | ⟨some i, _⟩ => g i

theorem optionComplementMap_piRealOrbit_eval {σ : Type*} {w : σ → ℕ}
    (g : ∀ i, (D i).filtration.realification.PolynomialOrbit w) (x : σ → ℤ) :
    realificationMap (hnil := (pi D).filtration.lowerCentralSeries_eq_bot)
      (hM := (pi (optionComplementFactors D₀ D)).filtration.lowerCentralSeries_eq_bot)
      (optionComplementMap (L₀ := L₀))
      ((pi D).filtration.realification.polynomialOrbitEval w x
        (NilpotentLieFiltration.piRealOrbit (fun i => (D i).filtration) g)) =
      (pi (optionComplementFactors D₀ D)).filtration.realification.polynomialOrbitEval w x
        (NilpotentLieFiltration.piRealOrbit
          (fun j => ((optionComplementFactors D₀ D) j).filtration) (optionComplementOrbits D₀ D g)) := by
  apply (realBCHPiEquiv (fun j => ((optionComplementFactors D₀ D) j).filtration)).injective
  funext j
  change productProjectionHom (optionComplementFactors D₀ D) j
      (realificationMap (optionComplementMap (L₀ := L₀)) _) = _
  rw [optionComplementMap, productProjectionHom_realificationMap]
  rcases j with ⟨j, hj⟩
  cases j with
  | none => exact False.elim (hj rfl)
  | some i =>
    exact (NilpotentLieFiltration.piRealOrbit_eval (fun i => (D i).filtration) g x i).trans
      (NilpotentLieFiltration.piRealOrbit_eval
        (fun j => ((optionComplementFactors D₀ D) j).filtration) (optionComplementOrbits D₀ D g) x
        ⟨some i, hj⟩).symm

end RationalFilteredNilmanifold
end Erdos3

end

section

universe u v

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup NilpotentLieFiltration
open scoped TensorProduct

theorem exists_option_complement_cover :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι : Type v} [Fintype ι] [DecidableEq ι]
      {L₀ : Type u} {L : ι → Type u}
      [LieRing L₀] [LieAlgebra ℚ L₀] [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
      {s d₀ : ℕ} {d : ι → ℕ}
      (D₀ : RationalFilteredNilmanifold L₀ s d₀)
      (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i)),
      let Z₀ := pi (optionComplementFactors D₀ D)
      ∀ (Λ : Subgroup Z₀.filtration.Group) (n : ℕ) (hn : 0 < n)
        (hin : scaledIntegerGrid n ⊆ bchSubgroupCoordinates Z₀.basis Λ)
        (hout : bchSubgroupCoordinates Z₀.basis Λ ⊆ denominatorGrid n),
      let V := Z₀.withLattice Λ n hn hin hout
      ∀ {p : ℝ}, 0 ≤ p → (pi D).GeometryComplexityLE p → V.GeometryComplexityLE p →
      ∃ Γ : Subgroup (pi D).filtration.Group,
        Γ ≤ (pi D).lattice ∧ (Γ.subgroupOf (pi D).lattice).Characteristic ∧
        (Γ.subgroupOf (pi D).lattice).Normal ∧ (Γ.subgroupOf (pi D).lattice).FiniteIndex ∧
        (Γ.relIndex (pi D).lattice : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ (m : ℕ) (hm : 0 < m)
          (hmin : scaledIntegerGrid m ⊆ bchSubgroupCoordinates (pi D).basis Γ)
          (hmout : bchSubgroupCoordinates (pi D).basis Γ ⊆ denominatorGrid m),
          let W := (pi D).withLattice Γ m hm hmin hmout
          W.GeometryComplexityLE ((p + C) ^ C) ∧
          Γ ≤ V.lattice.comap (mapOfSteps (hL := W.filtration.lowerCentralSeries_eq_bot)
            (hM := V.filtration.lowerCentralSeries_eq_bot) (optionComplementMap (L₀ := L₀))) ∧
          ∀ [TopologicalSpace (ℝ ⊗[ℚ] (∀ i, L i))]
            [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L i))]
            [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, L i))]
            [T2Space (ℝ ⊗[ℚ] (∀ i, L i))]
            [TopologicalSpace (ℝ ⊗[ℚ] (∀ j : {j : Option ι // j ≠ none}, optionLieSpace L₀ L j.val))]
            [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ j : {j : Option ι // j ≠ none}, optionLieSpace L₀ L j.val))]
            [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ j : {j : Option ι // j ≠ none}, optionLieSpace L₀ L j.val))]
            [T2Space (ℝ ⊗[ℚ] (∀ j : {j : Option ι // j ≠ none}, optionLieSpace L₀ L j.val))],
          letI := W.metricSpace
          letI := V.metricSpace
          ∀ {σ : Type*} {w : σ → ℕ}
            (g : ∀ i, (D i).filtration.realification.PolynomialOrbit w) (x y : σ → ℤ),
            dist (QuotientGroup.mk (Z₀.filtration.realification.polynomialOrbitEval w x
                (piRealOrbit (fun j => ((optionComplementFactors D₀ D) j).filtration)
                  (optionComplementOrbits D₀ D g))) : V.Space)
              (QuotientGroup.mk (Z₀.filtration.realification.polynomialOrbitEval w y
                (piRealOrbit (fun j => ((optionComplementFactors D₀ D) j).filtration)
                  (optionComplementOrbits D₀ D g)))) ≤
                Real.exp ((p + C) ^ C) *
                  dist (QuotientGroup.mk ((pi D).filtration.realification.polynomialOrbitEval w x
                    (piRealOrbit (fun i => (D i).filtration) g)) : W.Space)
                    (QuotientGroup.mk ((pi D).filtration.realification.polynomialOrbitEval w y
                      (piRealOrbit (fun i => (D i).filtration) g))) := by
  obtain ⟨F, _, hcover⟩ := exists_native_source_cover
  let X : Polynomial ℕ := Polynomial.X
  let T := X + (X + Polynomial.C F) ^ F
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (T + (T + 3) ^ 2)
  refine ⟨C, hC, ?_⟩
  dsimp only
  intro ι _ _ L₀ L _ _ _ _ s d₀ d D₀ D Λ n hn hin hout p hp hD hV
  let V := (pi (optionComplementFactors D₀ D)).withLattice Λ n hn hin hout
  have hφ (i j) : rationalLogHeight (V.basis.repr
      (optionComplementMap (L₀ := L₀) ((pi D).basis j)) i) ≤ p := by
    change rationalLogHeight ((pi (optionComplementFactors D₀ D)).basis.repr
      (optionComplementMap (L₀ := L₀) ((pi D).basis j)) i) ≤ p
    rw [optionComplementMap_logHeight]
    exact hp
  obtain ⟨Γ, hΓ, hchar, hnormal, hfinite, hindex, m, hm, hmin, hmout, hW, hmap⟩ :=
    hcover (pi D) V (optionComplementMap (L₀ := L₀)) hp hD hV hφ
  let W := (pi D).withLattice Γ m hm hmin hmout
  let t := p + (p + F) ^ F
  have hpt : p ≤ t := le_add_of_nonneg_right (pow_nonneg (by positivity) _)
  have ht : 0 ≤ t := hp.trans hpt
  have hFt : (p + F) ^ F ≤ t := le_add_of_nonneg_left hp
  have htotal : t + (t + 3) ^ 2 ≤ (p + C) ^ C := by
    simpa [T, X, t, Polynomial.eval₂_pow] using hbudget p hp
  have htC : t ≤ (p + C) ^ C := by nlinarith [sq_nonneg (t + 3)]
  have hmetric : (t + 3) ^ 2 ≤ (p + C) ^ C := by linarith
  refine ⟨Γ, hΓ, hchar, hnormal, hfinite,
    hindex.trans (Real.exp_le_exp.mpr (hFt.trans htC)), m, hm, hmin, hmout,
    hW.mono W (hFt.trans htC), hmap, ?_⟩
  intro _ _ _ _ _ _ _ _
  let := W.metricSpace
  let := V.metricSpace
  intro σ w g x y
  have hh := nativeMap_dist_le W V (optionComplementMap (L₀ := L₀)) hmap ht
    (hW.mono W hFt) (hV.mono V hpt) (fun i j => (hφ i j).trans hpt)
    ((pi D).filtration.realification.polynomialOrbitEval w x
      (piRealOrbit (fun i => (D i).filtration) g))
    ((pi D).filtration.realification.polynomialOrbitEval w y
      (piRealOrbit (fun i => (D i).filtration) g))
  rw [optionComplementMap_piRealOrbit_eval, optionComplementMap_piRealOrbit_eval] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hmetric) dist_nonneg)

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.SplitCoverProjection
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D E : RationalFilteredNilmanifold L s d)

noncomputable def sublatticeProjection (h : E.lattice ≤ D.lattice) : E.Space → D.Space :=
  cosetMap E.realLattice D.realLattice (MonoidHom.id _) (Subgroup.map_mono h)

@[simp] theorem sublatticeProjection_mk (h : E.lattice ≤ D.lattice) (x : E.RealGroup) :
    sublatticeProjection D E h (QuotientGroup.mk x) = QuotientGroup.mk x := rfl

theorem sublatticeProjection_surjective (h : E.lattice ≤ D.lattice) :
    Function.Surjective (sublatticeProjection D E h) :=
  cosetMap_surjective E.realLattice D.realLattice (MonoidHom.id _) (Subgroup.map_mono h)
    Function.surjective_id

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem sublatticeProjection_lipschitz (h : E.lattice ≤ D.lattice) (hb : E.basis = D.basis) :
    letI := E.metricSpace
    letI := D.metricSpace
    LipschitzWith 1 (sublatticeProjection D E h) := by
  let : FiniteDimensional ℝ (ℝ ⊗[ℚ] L) := (D.basis.baseChange ℝ).finiteDimensional_of_finite
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
  let := rightMetricSpace_isIsometricSMul (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  have hLip : LipschitzWith 1 (MonoidHom.id D.RealGroup) := LipschitzWith.id
  have hc := lipschitz_cosetMap E.realLattice D.realLattice E.realLattice_closed_discrete.1
    D.realLattice_closed_discrete.1 (MonoidHom.id _) (Subgroup.map_mono h) hLip
  change @LipschitzWith E.Space D.Space
    (quotientMetricSpace (E.basis.baseChange ℝ) E.realLattice
      E.realLattice_closed_discrete.1).toEMetricSpace.toPseudoEMetricSpace
    (quotientMetricSpace (D.basis.baseChange ℝ) D.realLattice
      D.realLattice_closed_discrete.1).toEMetricSpace.toPseudoEMetricSpace
    1 (sublatticeProjection D E h)
  rw [hb]
  exact hc

theorem sublattice_pullback_lipschitz (h : E.lattice ≤ D.lattice) (hb : E.basis = D.basis)
    (u : D.Space → ℂ) {K : ℝ≥0} (hu : letI := D.metricSpace; LipschitzWith K u) :
    letI := E.metricSpace
    LipschitzWith K (u ∘ sublatticeProjection D E h) := by
  let := E.metricSpace
  let := D.metricSpace
  simpa only [mul_one] using hu.comp (sublatticeProjection_lipschitz D E h hb)

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct NNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {L : Option ι → Type*} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
  {s : ℕ} {d : Option ι → ℕ}
  (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))
  (V : RationalFilteredNilmanifold (∀ i, L i) s (Fintype.card (Σ i, Fin (d i))))
  (hsub : (pi D).lattice ≤ V.lattice)

noncomputable def splitCoverProjection :
    (D none).Space × (pi (fun i => D (some i))).Space → V.Space :=
  sublatticeProjection V (pi D) hsub ∘ (optionProductSpaceEquiv D).symm

theorem splitCoverProjection_surjective : Function.Surjective (splitCoverProjection D V hsub) :=
  (sublatticeProjection_surjective V (pi D) hsub).comp (optionProductSpaceEquiv D).symm.surjective

theorem splitCoverProjection_mk (x : (pi D).RealGroup) :
    splitCoverProjection D V hsub (optionProductSpaceEquiv D (QuotientGroup.mk x)) =
      QuotientGroup.mk x := by
  simp only [splitCoverProjection, Function.comp_apply, Equiv.symm_apply_apply,
    sublatticeProjection_mk]

variable [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
  [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
  [TopologicalSpace (ℝ ⊗[ℚ] (∀ i, L i))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L i))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, L i))] [T2Space (ℝ ⊗[ℚ] (∀ i, L i))]
  [TopologicalSpace (ℝ ⊗[ℚ] (∀ i, L (some i)))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L (some i)))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, L (some i)))]
  [T2Space (ℝ ⊗[ℚ] (∀ i, L (some i)))]

theorem splitCoverProjection_lipschitz (hb : (pi D).basis = V.basis) :
    letI := (D none).metricSpace
    letI := (pi (fun i => D (some i))).metricSpace
    letI := V.metricSpace
    LipschitzWith ((1 + productMetricBound (fun i => d (some i))) * productMetricBound d)
      (splitCoverProjection D V hsub) := by
  let := (D none).metricSpace
  let := (pi (fun i => D (some i))).metricSpace
  let := (pi D).metricSpace
  let := V.metricSpace
  simpa only [one_mul, splitCoverProjection] using
    (sublatticeProjection_lipschitz V (pi D) hsub hb).comp (optionProductSpaceEquiv_symm_lipschitz D)

theorem splitCoverProjection_pullback (hb : (pi D).basis = V.basis)
    (u : V.Space → ℂ) {K : ℝ≥0} (hu : letI := V.metricSpace; LipschitzWith K u)
    (hpositive : ∀ x, (u x).im = 0 ∧ 0 ≤ (u x).re ∧ (u x).re ≤ 1) :
    letI := (D none).metricSpace
    letI := (pi (fun i => D (some i))).metricSpace
    let v := u ∘ splitCoverProjection D V hsub
    LipschitzWith (K * ((1 + productMetricBound (fun i => d (some i))) * productMetricBound d)) v ∧
      (∀ x, (v x).im = 0 ∧ 0 ≤ (v x).re ∧ (v x).re ≤ 1) ∧
      ∀ x : (pi D).RealGroup, v (optionProductSpaceEquiv D (QuotientGroup.mk x)) =
        u (QuotientGroup.mk x) := by
  let := (D none).metricSpace
  let := (pi (fun i => D (some i))).metricSpace
  let := V.metricSpace
  exact ⟨hu.comp (splitCoverProjection_lipschitz D V hsub hb),
    fun x => hpositive _, fun x => congrArg u (splitCoverProjection_mk D V hsub x)⟩

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.TranslatedShiftTesting
noncomputable section
namespace OAI

universe u

section

namespace Erdos3

theorem exists_cyclic_partition_offsets {I : Type*} {N : ℕ} [NeZero N]
    (A : I → ZMod N → ℝ) (h : ZMod N) {ρ : ℝ} (hρ : 0 < ρ)
    (hdiam : ∀ i x y, 0 < A i x → 0 < A i y →
      dist (ZMod.toAddCircle x) (ZMod.toAddCircle y) ≤ ρ) :
    ∃ b : I → ℤ, ∀ i x, x ∉ cyclicWrapExceptional h ρ → 0 < A i x →
      ((h + x).val : ℤ) = (x.val : ℤ) + b i := by
  classical
  have hlocal (i : I) : ∃ b : ℤ, ∀ x, x ∉ cyclicWrapExceptional h ρ → 0 < A i x →
      ((h + x).val : ℤ) = (x.val : ℤ) + b := by
    by_cases hex : ∃ y, y ∉ cyclicWrapExceptional h ρ ∧ 0 < A i y
    · obtain ⟨y, hy, hAy⟩ := hex
      refine ⟨((h + y).val : ℤ) - (y.val : ℤ), ?_⟩
      intro x hx hAx
      have he := cyclic_representative_difference_of_good_circle h x y hρ hx hy
        (hdiam i x y hAx hAy)
      linarith
    · exact ⟨0, fun x hx hAx => False.elim (hex ⟨x, hx, hAx⟩)⟩
  choose b hb using hlocal
  exact ⟨b, hb⟩

end Erdos3

end

section

namespace Erdos3.PositiveCyclicNiltest

open scoped TensorProduct BigOperators

theorem mul {degree N : ℕ} [NeZero N] {p : ℝ} {f g : ZMod N → ℝ}
    (hf : PositiveCyclicNiltest.{u} degree N p f)
    (hg : PositiveCyclicNiltest.{u} degree N p g) (hp : 0 ≤ p) :
    PositiveCyclicNiltest.{u} degree N (productNiltestBudget (raisedNiltestBudget p))
      (fun x => f x * g x) := by
  rcases hf with @⟨L₁, lie₁, alg₁, s₁, dim₁, top₁, add₁, smul₁, t2₁, D₁, hs₁, A, hA, hAc, hevalA⟩
  rcases hg with @⟨L₂, lie₂, alg₂, s₂, dim₂, top₂, add₂, smul₂, t2₂, D₂, hs₂, B, hB, hBc, hevalB⟩
  let K : Bool → Type u := BoolLieFamily L₁ L₂
  let dims : Bool → ℕ := fun b => Bool.rec dim₂ dim₁ b
  let D : ∀ b, RationalFilteredNilmanifold (K b) degree (dims b) := fun b => by
    cases b
    · exact D₂.raiseStep hs₂
    · exact D₁.raiseStep hs₁
  let U : ∀ b, (D b).Niltest (fun _ : Unit => 1) := fun b => by
    cases b
    · exact B.raiseStep hs₂
    · exact A.raiseStep hs₁
  have hUc : ∀ b, (U b).ComplexityLE (raisedNiltestBudget p) := by
    intro b
    cases b
    · exact B.raiseStep_complexity hs₂ hp hBc
    · exact A.raiseStep_complexity hs₁ hp hAc
  have hU : ∀ b, (U b).UnitIntervalValued := by
    intro b
    cases b
    · exact B.raiseStep_unit_interval hs₂ hB
    · exact A.raiseStep_unit_interval hs₁ hA
  have hp' : 0 ≤ raisedNiltestBudget p := hp.trans (le_raisedNiltestBudget p)
  have hcard : (Fintype.card Bool : ℝ) ≤ raisedNiltestBudget p := by
    norm_num only [Fintype.card_bool, Nat.cast_ofNat]
    unfold raisedNiltestBudget
    nlinarith [sq_nonneg (p + 2)]
  let : FiniteDimensional ℚ (∀ b, K b) :=
    (RationalFilteredNilmanifold.productFinBasis D).finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ b, K b))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ b, K b)) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (∀ b, K b)) :=
    realification_moduleTopology_t2 (RationalFilteredNilmanifold.productFinBasis D)
  let S := RationalFilteredNilmanifold.piNiltest D U hp' hcard hUc
  have hSc := RationalFilteredNilmanifold.piNiltest_complexity D U hp' hcard hUc
  have hSu := RationalFilteredNilmanifold.piNiltest_unit_interval D U hp' hcard hUc hU
  have heval (x : ZMod N) : S.evalCyclic N (fun _ : Unit => x) =
      A.evalCyclic N (fun _ : Unit => x) * B.evalCyclic N (fun _ : Unit => x) := by
    change (RationalFilteredNilmanifold.piNiltest D U hp' hcard hUc).eval
      (fun _ : Unit => (x.val : ℤ)) = _
    rw [RationalFilteredNilmanifold.piNiltest_eval, Fintype.prod_bool]
    change (A.raiseStep hs₁).eval (fun _ : Unit => (x.val : ℤ)) *
      (B.raiseStep hs₂).eval (fun _ : Unit => (x.val : ℤ)) = _
    rw [RationalFilteredNilmanifold.Niltest.raiseStep_eval,
      RationalFilteredNilmanifold.Niltest.raiseStep_eval]
    rfl
  refine .of_test (RationalFilteredNilmanifold.pi D) le_rfl S hSu hSc ?_
  intro x
  rw [heval, Complex.mul_re, (A.unit_interval_evalCyclic hA N (fun _ => x)).1,
    (B.unit_interval_evalCyclic hB N (fun _ => x)).1, zero_mul, sub_zero, hevalA x, hevalB x]

end Erdos3.PositiveCyclicNiltest

end

section

namespace Erdos3

open scoped TensorProduct

theorem exists_interval_circle_partition (a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (N : ℕ) [NeZero N] {p ρ : ℝ},
      0 ≤ p → 0 < ρ → 1 / ρ ≤ Real.exp ((p + 2) ^ a) →
      ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ A : Fin n → ZMod N → ℝ,
          (∀ j, PositiveCyclicNiltest.{0} 1 N ((p + C) ^ C) (A j)) ∧
          (∀ x, ∑ j, A j x = 1) ∧
          ∀ j x y, 0 < A j x → 0 < A j y →
            dist (ZMod.toAddCircle x) (ZMod.toAddCircle y) ≤ ρ := by
  obtain ⟨B, _, hpartition⟩ := RationalFilteredNilmanifold.exists_native_niltest_partition 1 a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((Polynomial.X + 1 + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro N _ p ρ hp hρ hρinv
  let D := RationalTorus.nilmanifold 1
  let G := RationalTorus.intervalOrbit N
  have hD : D.GeometryComplexityLE (p + 1) :=
    RationalTorus.nilmanifold_geometry 1 (by linarith) (by norm_num; linarith)
  have hρinv' : 1 / ρ ≤ Real.exp (((p + 1) + 2) ^ a) :=
    hρinv.trans (Real.exp_le_exp.mpr (pow_le_pow_left₀ (by linarith) (by linarith) _))
  obtain ⟨n, hn, hnb, tests, horbit, hunit, hcomplexity, hsum, hdiam⟩ :=
    hpartition D (fun _ : Unit => 1) (by linarith) hD hρ hρinv' G
  have hcost : (p + 1 + B) ^ B ≤ (p + C) ^ C := by
    simpa [Polynomial.eval₂_pow] using hbudget p hp
  let A : Fin n → ZMod N → ℝ := fun j x => ((tests j).evalCyclic N (fun _ : Unit => x)).re
  have heval (j : Fin n) (x : ZMod N) :
      A j x = ((tests j).observable (D.cyclicOrbitPoint G N (fun _ : Unit => x))).re := by
    change ((tests j).observable (QuotientGroup.mk
      (D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
        (fun _ => (x.val : ℤ)) (tests j).orbit))).re = _
    rw [horbit j]
    rfl
  refine ⟨n, hn, hnb.trans (Real.exp_le_exp.mpr hcost), A, ?_, ?_, ?_⟩
  · intro j
    exact .of_test D le_rfl (tests j) (hunit j) ((hcomplexity j).mono hcost) (fun _ => rfl)
  · intro x
    simpa only [heval] using hsum (D.cyclicOrbitPoint G N (fun _ : Unit => x))
  · let := D.metricSpace
    intro j x y hx hy
    have hd := hdiam j _ _ ((heval j x) ▸ hx) ((heval j y) ▸ hy)
    have hp := RationalTorus.intervalCoordinate_lipschitz.dist_le_mul
      (D.cyclicOrbitPoint G N (fun _ : Unit => x)) (D.cyclicOrbitPoint G N (fun _ : Unit => y))
    change dist (RationalTorus.phaseProjection 1 (D.cyclicOrbitPoint G N (fun _ : Unit => x)) 0)
      (RationalTorus.phaseProjection 1 (D.cyclicOrbitPoint G N (fun _ : Unit => y)) 0) ≤
      (1 : ℝ) * dist (D.cyclicOrbitPoint G N (fun _ : Unit => x))
        (D.cyclicOrbitPoint G N (fun _ : Unit => y)) at hp
    rw [RationalTorus.intervalOrbit_phase, RationalTorus.intervalOrbit_phase, one_mul] at hp
    exact hp.trans hd

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

theorem exists_positive_translation_partition {I : Type*} [Fintype I]
    {degree N : ℕ} [NeZero N] {p ρ : ℝ} (hp : 0 ≤ p) (hρ : 0 < ρ)
    (f : ZMod N → ℝ) (hf : PositiveCyclicNiltest.{0} degree N p f)
    (A : I → ZMod N → ℝ) (hA : ∀ i, PositiveCyclicNiltest.{0} degree N p (A i))
    (hsum : ∀ x, ∑ i, A i x = 1)
    (hdiam : ∀ i x y, 0 < A i x → 0 < A i y →
      dist (ZMod.toAddCircle x) (ZMod.toAddCircle y) ≤ ρ) (h : ZMod N) :
    ∃ U : I → ZMod N → ℝ,
      (∀ i, PositiveCyclicNiltest.{0} degree N
        (productNiltestBudget (raisedNiltestBudget p)) (U i)) ∧
      (∀ x, 0 ≤ ∑ i, U i x ∧ ∑ i, U i x ≤ 1) ∧
      (∀ x, x ∉ cyclicWrapExceptional h ρ → f (h + x) = ∑ i, U i x) ∧
      (𝔼 x, |f (h + x) - ∑ i, U i x|) ≤ 6 * ρ + 3 / N := by
  classical
  have hfunit (x) := hf.unit_interval x
  obtain ⟨b, hb⟩ := exists_cyclic_partition_offsets A h hρ hdiam
  rcases hf with @⟨L, lie, alg, s, dim, top, add, smul, t2, D, hs, T, hT, hTc, heval⟩
  let g : I → ZMod N → ℝ := fun i x => (T.eval (fun _ => (x.val : ℤ) + b i)).re
  have hg (i) : PositiveCyclicNiltest.{0} degree N p (g i) := by
    refine .of_test D hs (T.translate (fun _ => Nat.zero_lt_one) (fun _ => b i)) hT hTc ?_
    intro x
    simp only [g, RationalFilteredNilmanifold.Niltest.evalCyclic,
      RationalFilteredNilmanifold.Niltest.eval_translate]
    rfl
  let U : I → ZMod N → ℝ := fun i x => A i x * g i x
  have hgood (x) (hx : x ∉ cyclicWrapExceptional h ρ) : f (h + x) = ∑ i, U i x := by
    have heach (i) : A i x * g i x = A i x * f (h + x) := by
      by_cases hzero : A i x = 0
      · simp only [hzero, zero_mul]
      · have hpos : 0 < A i x := lt_of_le_of_ne ((hA i).unit_interval x).1 (Ne.symm hzero)
        have he : g i x = f (h + x) := by
          rw [heval]
          change (T.eval (fun _ => (x.val : ℤ) + b i)).re =
            (T.eval (fun _ => ((h + x).val : ℤ))).re
          rw [hb i x hx hpos]
        rw [he]
    simp only [U, heach, ← Finset.sum_mul, hsum, one_mul]
  refine ⟨U, fun i => (hA i).mul (hg i) hp, ?_, hgood, ?_⟩
  · intro x
    exact positive_partition_sum_unit_interval (fun i => A i x) (fun i => g i x)
      (fun i => ((hA i).unit_interval x).1) (hsum x) (fun i => (hg i).unit_interval x)
  · have hm := positive_partition_approximation_mean_error (cyclicWrapExceptional h ρ)
      A g (fun x => f (h + x)) (by norm_num : (0 : ℝ) ≤ 0)
      (fun i x => ((hA i).unit_interval x).1) hsum
      (fun i x => (hg i).unit_interval x) (fun x => hfunit (h + x))
      (fun x hx => by
        change |f (h + x) - ∑ i, U i x| ≤ 0
        simp only [← hgood x hx, sub_self, abs_zero, le_refl])
    have hm' : (𝔼 x, |f (h + x) - ∑ i, U i x|) ≤
        ((cyclicWrapExceptional h ρ).card : ℝ) / N := by
      simpa only [U, zero_add, ZMod.card] using hm
    exact hm'.trans (cyclicWrapExceptional_density_le h hρ.le)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_interval_refined_partition (a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {I : Type*} [Fintype I] {s N : ℕ} [NeZero N]
      (A : I → ZMod N → ℝ) {p ρ : ℝ},
      1 ≤ s → 0 ≤ p → (Fintype.card I : ℝ) ≤ Real.exp p →
      (∀ i, PositiveCyclicNiltest.{0} s N p (A i)) → (∀ x, ∑ i, A i x = 1) →
      0 < ρ → 1 / ρ ≤ Real.exp ((p + 2) ^ a) →
      ∃ n : ℕ, 0 < n ∧ (Fintype.card (I × Fin n) : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ U : (I × Fin n) → ZMod N → ℝ,
          (∀ j, PositiveCyclicNiltest.{0} s N ((p + C) ^ C) (U j)) ∧
          (∀ x, ∑ j, U j x = 1) ∧
          (∀ j x, 0 < U j x → 0 < A j.1 x) ∧
          (∀ j x y, 0 < U j x → 0 < U j y →
            dist (ZMod.toAddCircle x) (ZMod.toAddCircle y) ≤ ρ) ∧
          (∀ h : ZMod N, ((cyclicWrapExceptional h ρ).card : ℝ) / N ≤ 6 * ρ + 3 / N) ∧
          ∀ h j x y, x ∉ cyclicWrapExceptional h ρ → y ∉ cyclicWrapExceptional h ρ →
            0 < U j x → 0 < U j y →
            |(x.val : ℝ) / N - (y.val : ℝ) / N| ≤ ρ ∧
              (N - h.val ≤ x.val ↔ N - h.val ≤ y.val) ∧
              ((h + x).val : ℤ) - ((h + y).val : ℤ) = (x.val : ℤ) - (y.val : ℤ) := by
  obtain ⟨B, _, hinterval⟩ := exists_interval_circle_partition a
  let X : Polynomial ℕ := Polynomial.X
  let T := X + (X + Polynomial.C B) ^ B
  let R := T + (T + 2) ^ 2 + 3
  let Q := (R + 2) ^ 2 + R + (R + (R ^ 2 + R + 3) ^ 2) + R ^ 2 + 4
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (2 * T + Q)
  refine ⟨C, hC, ?_⟩
  intro I _ s N _ A p ρ hs hp hcard hA hsum hρ hρinv
  obtain ⟨n, hn, hnb, V, hV, hVsum, hdiam⟩ := hinterval N hp hρ hρinv
  let t := p + (p + B) ^ B
  have hpt : p ≤ t := le_add_of_nonneg_right (pow_nonneg (by positivity) _)
  have ht : 0 ≤ t := hp.trans hpt
  have hBt : (p + B) ^ B ≤ t := le_add_of_nonneg_left hp
  have hcost : 2 * t + productNiltestBudget (raisedNiltestBudget t) ≤ (p + C) ^ C := by
    simpa [T, X, R, Q, t, Polynomial.eval₂_pow, productNiltestBudget,
      productObservableLipBudget, raisedNiltestBudget] using hbudget p hp
  have hQ0 : 0 ≤ productNiltestBudget (raisedNiltestBudget t) := by
    unfold productNiltestBudget productObservableLipBudget raisedNiltestBudget
    positivity
  have hproduct : productNiltestBudget (raisedNiltestBudget t) ≤ (p + C) ^ C := by linarith
  have htC : t ≤ (p + C) ^ C := by linarith
  let U : (I × Fin n) → ZMod N → ℝ := fun j x => A j.1 x * V j.2 x
  have hpositive (j : I × Fin n) (x : ZMod N) (hx : 0 < U j x) :
      0 < A j.1 x ∧ 0 < V j.2 x := by
    change 0 < A j.1 x * V j.2 x at hx
    rcases mul_pos_iff.mp hx with h | h
    · exact h
    · linarith [((hA j.1).unit_interval x).1]
  refine ⟨n, hn, ?_, U, ?_, ?_, fun j x hx => (hpositive j x hx).1,
    fun j x y hx hy => hdiam j.2 x y (hpositive j x hx).2 (hpositive j y hy).2,
    fun h => cyclicWrapExceptional_density_le h hρ.le, ?_⟩
  · calc
      _ = (Fintype.card I : ℝ) * n := by rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      _ ≤ Real.exp p * Real.exp ((p + B) ^ B) :=
        mul_le_mul hcard hnb (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp t := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr htC
  · intro j
    exact (((hA j.1).mono le_rfl hpt).mul ((hV j.2).mono hs hBt) ht).mono le_rfl hproduct
  · intro x
    simp only [U, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hVsum, mul_one]
    exact hsum x
  · intro h j x y hx hy hUx hUy
    have hxy := hdiam j.2 x y (hpositive j x hUx).2 (hpositive j y hUy).2
    exact ⟨good_circle_observations_control_representatives h x y hρ hx hy hxy,
      cyclic_wrap_branch_eq_of_good_circle h x y hρ hx hy hxy,
      cyclic_representative_difference_of_good_circle h x y hρ hx hy hxy⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem PositiveCyclicNiltest.eq_of_degree_zero {N : ℕ} [NeZero N] {p : ℝ}
    {f : ZMod N → ℝ} (hf : PositiveCyclicNiltest.{u} 0 N p f) (x y : ZMod N) :
    f x = f y := by
  rcases hf with ⟨D, hs, T, _, _, heval⟩
  have hz : _ = 0 := Nat.eq_zero_of_le_zero hs
  subst hz
  rw [heval x, heval y]
  exact congrArg Complex.re ((RationalFilteredNilmanifold.Niltest.eval_step_zero D T _).trans
    (RationalFilteredNilmanifold.Niltest.eval_step_zero D T _).symm)

theorem exists_positive_cyclic_translation_approximation (a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {s N : ℕ} [NeZero N] {p ρ : ℝ},
      0 ≤ p → 0 < ρ → 1 / ρ ≤ Real.exp ((p + 2) ^ a) →
      ∀ f : ZMod N → ℝ, PositiveCyclicNiltest.{0} s N p f → ∀ h : ZMod N,
      ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ U : Fin n → ZMod N → ℝ,
          (∀ i, PositiveCyclicNiltest.{0} s N ((p + C) ^ C) (U i)) ∧
          (∀ x, 0 ≤ ∑ i, U i x ∧ ∑ i, U i x ≤ 1) ∧
          (∀ x, x ∉ cyclicWrapExceptional h ρ → f (h + x) = ∑ i, U i x) ∧
          (𝔼 x, |f (h + x) - ∑ i, U i x|) ≤ 6 * ρ + 3 / N := by
  obtain ⟨B, _, hinterval⟩ := exists_interval_circle_partition a
  let X : Polynomial ℕ := Polynomial.X
  let T := X + (X + Polynomial.C B) ^ B
  let R := T + (T + 2) ^ 2 + 3
  let Q := (R + 2) ^ 2 + R + (R + (R ^ 2 + R + 3) ^ 2) + R ^ 2 + 4
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (2 * T + Q)
  refine ⟨C, hC, ?_⟩
  intro s N _ p ρ hp hρ hρinv f hf h
  let t := p + (p + B) ^ B
  have hpt : p ≤ t := le_add_of_nonneg_right (pow_nonneg (by positivity) _)
  have ht : 0 ≤ t := hp.trans hpt
  have hBt : (p + B) ^ B ≤ t := le_add_of_nonneg_left hp
  have hcost : 2 * t + productNiltestBudget (raisedNiltestBudget t) ≤ (p + C) ^ C := by
    simpa [T, X, R, Q, t, Polynomial.eval₂_pow, productNiltestBudget,
      productObservableLipBudget, raisedNiltestBudget] using hbudget p hp
  have hQ0 : 0 ≤ productNiltestBudget (raisedNiltestBudget t) := by
    unfold productNiltestBudget productObservableLipBudget raisedNiltestBudget
    positivity
  have hproduct : productNiltestBudget (raisedNiltestBudget t) ≤ (p + C) ^ C := by linarith
  have htC : t ≤ (p + C) ^ C := by linarith
  cases s with
  | zero =>
    refine ⟨1, by norm_num, ?_, fun _ => f, ?_, ?_, ?_, ?_⟩
    · simpa only [Nat.cast_one] using Real.one_le_exp_iff.mpr (ht.trans htC)
    · intro i
      exact hf.mono le_rfl (hpt.trans htC)
    · intro x
      simpa using hf.unit_interval x
    · intro x _
      simpa using hf.eq_of_degree_zero (h + x) x
    · have he (x) : f (h + x) = f x := hf.eq_of_degree_zero _ _
      simpa [he] using (show (0 : ℝ) ≤ 6 * ρ + 3 / N by positivity)
  | succ s =>
    obtain ⟨n, hn, hnb, A, hA, hsum, hdiam⟩ := hinterval N hp hρ hρinv
    obtain ⟨U, hU, hrange, hgood, hmean⟩ := exists_positive_translation_partition ht hρ f
      (hf.mono le_rfl hpt) A (fun i => (hA i).mono (by omega) hBt) hsum hdiam h
    exact ⟨n, hn, hnb.trans (Real.exp_le_exp.mpr (hBt.trans htC)), U,
      fun i => (hU i).mono le_rfl hproduct, hrange, hgood, hmean⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem expect_weighted_sum_approximation_le {X I : Type*} [Fintype X] [Fintype I]
    (w f : X → ℝ) (U : I → X → ℝ) {M delta error : ℝ} (hM : 0 ≤ M)
    (hw : ∀ x, |w x| ≤ M) (happrox : (𝔼 x, |f x - ∑ i, U i x|) ≤ delta)
    (hpiece : ∀ i, (𝔼 x, w x * U i x) ≤ error) :
    (𝔼 x, w x * f x) ≤ (Fintype.card I : ℝ) * error + M * delta := by
  have hpoint (x) : w x * f x ≤ (∑ i, w x * U i x) + M * |f x - ∑ i, U i x| := by
    have he : w x * (f x - ∑ i, U i x) ≤ M * |f x - ∑ i, U i x| := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hw x) (abs_nonneg _)
    rw [← Finset.mul_sum]
    nlinarith
  calc
    _ ≤ (𝔼 x, ((∑ i, w x * U i x) + M * |f x - ∑ i, U i x|)) :=
      Finset.expect_le_expect (fun x _ => hpoint x)
    _ = (∑ i, 𝔼 x, w x * U i x) + M * (𝔼 x, |f x - ∑ i, U i x|) := by
      rw [Finset.expect_add_distrib, Finset.expect_sum_comm, ← Finset.mul_expect]
    _ ≤ (Fintype.card I : ℝ) * error + M * delta := by
      apply add_le_add
      · calc
          _ ≤ ∑ _i : I, error := Finset.sum_le_sum (fun i _ => hpiece i)
          _ = _ := by simp
      · exact mul_le_mul_of_nonneg_left happrox hM

theorem exists_translated_shift_testing_bound (a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {s N : ℕ} [NeZero N] {p rho R error M : ℝ},
      0 ≤ p → 0 < rho → 1 / rho ≤ Real.exp ((p + 2) ^ a) →
      (p + C) ^ C ≤ R → 0 ≤ error → 0 ≤ M →
      ∀ (v J : ZMod N → ℝ) (E : Finset (ZMod N)),
      CyclicNiltestShiftBound.{0} s N R error v J E →
      ∀ h ∉ E, (∀ x, |v x * J (x + h)| ≤ M) →
      ∀ f : ZMod N → ℝ, PositiveCyclicNiltest.{0} s N p f → ∀ b : ZMod N,
      (𝔼 x, v x * J (x + h) * f (b + x)) ≤
        Real.exp ((p + C) ^ C) * error + M * (6 * rho + 3 / N) := by
  obtain ⟨C, hC, htranslation⟩ := exists_positive_cyclic_translation_approximation a
  refine ⟨C, hC, ?_⟩
  intro s N _ p rho R error M hp hrho hrhoinv hR herror hM v J E hbound h hh hw f hf b
  obtain ⟨n, _, hn, U, hU, _, _, hmean⟩ := htranslation hp hrho hrhoinv f hf b
  have hpiece (i) : (𝔼 x, (v x * J (x + h)) * U i x) ≤ error :=
    ((hU i).mono le_rfl hR).apply_shiftBound hbound hh
  apply (expect_weighted_sum_approximation_le (fun x => v x * J (x + h))
    (fun x => f (b + x)) U hM hw hmean hpiece).trans
  simpa only [Fintype.card_fin] using add_le_add
    (mul_le_mul_of_nonneg_right hn herror) (le_refl (M * (6 * rho + 3 / N)))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.FixedObservationRefinement
noncomputable section
namespace OAI

section

universe u v

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct

theorem exists_fixed_observation_partition (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
      {L : ι → Type v} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
      [TopologicalSpace (ℝ ⊗[ℚ] (∀ i, L i))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L i))]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, L i))] [T2Space (ℝ ⊗[ℚ] (∀ i, L i))]
      {d : ι → ℕ} (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))
      (g : ∀ i, (D i).filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
      (N : ℕ) [NeZero N] {p ρ : ℝ},
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (∀ i, (D i).GeometryComplexityLE p) →
      0 < ρ → 1 / ρ ≤ Real.exp ((p + 2) ^ a) →
      ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ A : Fin n → ZMod N → ℝ,
          (∀ j, PositiveCyclicNiltest.{max u v} s N ((p + C) ^ C) (A j)) ∧
          (∀ x, ∑ j, A j x = 1) ∧
          (letI : ∀ i, MetricSpace (D i).Space := fun i => (D i).metricSpace
           ∀ j x y, 0 < A j x → 0 < A j y → ∀ i,
             dist ((D i).cyclicOrbitPoint (g i) N (fun _ : Unit => x))
               ((D i).cyclicOrbitPoint (g i) N (fun _ : Unit => y)) ≤ ρ) := by
  obtain ⟨C, hC, hpartition⟩ := exists_native_product_partition s a
  refine ⟨C, hC, ?_⟩
  intro ι _ _ L _ _ _ _ _ _ _ _ _ _ d D g N _ p ρ hp hι hD hρ hρinv
  let G := NilpotentLieFiltration.piRealOrbit (fun i => (D i).filtration) g
  obtain ⟨n, hn, hnb, tests, horbit, hunit, hcomplexity, hsum, hdiam⟩ :=
    hpartition D (fun _ : Unit => 1) hp hι hD hρ hρinv G
  let A : Fin n → ZMod N → ℝ := fun j x => ((tests j).evalCyclic N (fun _ : Unit => x)).re
  have heval (j : Fin n) (x : ZMod N) :
      A j x = ((tests j).observable ((pi D).cyclicOrbitPoint G N (fun _ : Unit => x))).re := by
    change ((tests j).observable (QuotientGroup.mk
      ((pi D).filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
        (fun _ => (x.val : ℤ)) (tests j).orbit))).re = _
    rw [horbit j]
    rfl
  have hpoint (i : ι) (x : ZMod N) :
      productProjection D i ((pi D).cyclicOrbitPoint G N (fun _ : Unit => x)) =
        (D i).cyclicOrbitPoint (g i) N (fun _ : Unit => x) := by
    exact congrArg (fun z : (D i).RealGroup => (QuotientGroup.mk z : (D i).Space))
      (NilpotentLieFiltration.piRealOrbit_eval (fun i => (D i).filtration) g
        (fun _ : Unit => (x.val : ℤ)) i)
  refine ⟨n, hn, hnb, A, ?_, ?_, ?_⟩
  · intro j
    exact .of_test (pi D) le_rfl (tests j) (hunit j) (hcomplexity j) (fun _ => rfl)
  · intro x
    simpa only [heval] using hsum ((pi D).cyclicOrbitPoint G N (fun _ : Unit => x))
  · let : ∀ i, MetricSpace (D i).Space := fun i => (D i).metricSpace
    intro j x y hx hy i
    have hd := hdiam j _ _ ((heval j x) ▸ hx) ((heval j y) ▸ hy) i
    simpa only [hpoint] using hd

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct

theorem exists_fixed_shifted_observation_partition (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      {L : ι → Type} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
      {d : ι → ℕ} (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))
      (g : ∀ i, (D i).filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
      (N : ℕ) [NeZero N] {p ρ : ℝ},
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (∀ i, (D i).GeometryComplexityLE p) →
      0 < ρ → 1 / ρ ≤ Real.exp ((p + 2) ^ a) →
      ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ A : Fin n → ZMod N → ℝ,
          (∀ j, PositiveCyclicNiltest.{0} s N ((p + C) ^ C) (A j)) ∧
          (∀ x, ∑ j, A j x = 1) ∧
          (letI : ∀ i, MetricSpace (D i).Space := fun i => (D i).metricSpace
           ∀ j x y, 0 < A j x → 0 < A j y → ∀ i (t : ℤ), |t| ≤ 1 →
             dist ((D i).integerOrbitPoint (g i) ((x.val : ℤ) + t * N))
               ((D i).integerOrbitPoint (g i) ((y.val : ℤ) + t * N)) ≤ ρ) := by
  obtain ⟨B, _, hpartition⟩ := exists_fixed_observation_partition.{0, 0} s a
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((3 * X + 3 + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro ι _ _ L _ _ _ _ _ _ d D g N _ p ρ hp hι hD hρ hρinv
  let E := fun k : ι × Fin 3 => D k.1
  let G := fun k : ι × Fin 3 =>
    (g k.1).translate (fun _ => Nat.zero_lt_one) (fun _ => ((k.2.val : ℤ) - 1) * N)
  let : FiniteDimensional ℚ (∀ k : ι × Fin 3, L k.1) :=
    (productFinBasis E).finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ k : ι × Fin 3, L k.1))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ k : ι × Fin 3, L k.1)) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (∀ k : ι × Fin 3, L k.1)) :=
    realification_moduleTopology_t2 (productFinBasis E)
  let r := 3 * p + 3
  have hpr : p ≤ r := by dsimp [r]; linarith
  have hr : 0 ≤ r := hp.trans hpr
  have hcount : (Fintype.card (ι × Fin 3) : ℝ) ≤ r := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
    dsimp [r]
    linarith
  have hinv : 1 / ρ ≤ Real.exp ((r + 2) ^ a) :=
    hρinv.trans (Real.exp_le_exp.mpr (pow_le_pow_left₀ (by positivity) (by linarith) a))
  obtain ⟨n, hn, hnb, A, hA, hsum, hdiam⟩ :=
    hpartition E G N hr hcount (fun k => (hD k.1).mono (D k.1) hpr) hρ hinv
  have hcost : (r + B) ^ B ≤ (p + C) ^ C := by
    simpa [X, r, Polynomial.eval₂_pow] using hbudget p hp
  refine ⟨n, hn, hnb.trans (Real.exp_le_exp.mpr hcost), A,
    fun j => (hA j).mono le_rfl hcost, hsum, ?_⟩
  let : ∀ i, MetricSpace (D i).Space := fun i => (D i).metricSpace
  intro j x y hx hy i t ht
  have ht' := abs_le.mp ht
  let k : Fin 3 := ⟨(t + 1).toNat, by omega⟩
  have hk : (k.val : ℤ) - 1 = t := by dsimp [k]; omega
  simpa only [E, G, cyclicOrbitPoint_translate, hk] using hdiam j x y hx hy (i, k)

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct

theorem exists_fixed_observation_refinement (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I]
      {L : ι → Type} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
      {d : ι → ℕ} (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))
      (g : ∀ i, (D i).filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
      {degree N : ℕ} [NeZero N] (A : I → ZMod N → ℝ) {p ρ : ℝ},
      s ≤ degree → 0 ≤ p → (Fintype.card ι : ℝ) ≤ p →
      (∀ i, (D i).GeometryComplexityLE p) →
      (Fintype.card I : ℝ) ≤ Real.exp p →
      (∀ j, PositiveCyclicNiltest.{0} degree N p (A j)) → (∀ x, ∑ j, A j x = 1) →
      0 < ρ → 1 / ρ ≤ Real.exp ((p + 2) ^ a) →
      ∃ n : ℕ, 0 < n ∧ (Fintype.card (I × Fin n) : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ U : (I × Fin n) → ZMod N → ℝ,
          (∀ j, PositiveCyclicNiltest.{0} degree N ((p + C) ^ C) (U j)) ∧
          (∀ x, ∑ j, U j x = 1) ∧
          (∀ j x, 0 < U j x → 0 < A j.1 x) ∧
          (∀ (h : ZMod N) j k x, 0 < U j x * U k (x + h) →
            0 < A j.1 x * A k.1 (x + h)) ∧
          letI : ∀ i, MetricSpace (D i).Space := fun i => (D i).metricSpace
          ∀ j x y, 0 < U j x → 0 < U j y → ∀ i,
            dist ((D i).cyclicOrbitPoint (g i) N (fun _ : Unit => x))
              ((D i).cyclicOrbitPoint (g i) N (fun _ : Unit => y)) ≤ ρ := by
  obtain ⟨B, _, hpartition⟩ := exists_fixed_observation_partition s a
  let X : Polynomial ℕ := Polynomial.X
  let V := X + (X + Polynomial.C B) ^ B
  let R := V + (V + 2) ^ 2 + 3
  let P := (R + 2) ^ 2 + R + (R + (R ^ 2 + R + 3) ^ 2) + R ^ 2 + 4
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (V + P)
  refine ⟨C, hC, ?_⟩
  intro ι I _ _ _ L _ _ _ _ _ _ d D g degree N _ A p ρ hs hp hι hD hcard hA hsum hρ hρinv
  let : FiniteDimensional ℚ (∀ i, L i) := (productFinBasis D).finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i, L i))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L i)) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (∀ i, L i)) := realification_moduleTopology_t2 (productFinBasis D)
  obtain ⟨n, hn, hnb, W, hW, hWsum, hWdiam⟩ := hpartition D g N hp hι hD hρ hρinv
  let t := p + (p + B) ^ B
  have hpt : p ≤ t := le_add_of_nonneg_right (pow_nonneg (by positivity) _)
  have ht : 0 ≤ t := hp.trans hpt
  have hBt : (p + B) ^ B ≤ t := le_add_of_nonneg_left hp
  have hcost : t + productNiltestBudget (raisedNiltestBudget t) ≤ (p + C) ^ C := by
    simpa [X, V, R, P, t, Polynomial.eval₂_pow, productNiltestBudget,
      productObservableLipBudget, raisedNiltestBudget] using hbudget p hp
  have hP : 0 ≤ productNiltestBudget (raisedNiltestBudget t) := by
    unfold productNiltestBudget productObservableLipBudget raisedNiltestBudget
    positivity
  have htC : t ≤ (p + C) ^ C := (le_add_of_nonneg_right hP).trans hcost
  have hPC : productNiltestBudget (raisedNiltestBudget t) ≤ (p + C) ^ C :=
    (le_add_of_nonneg_left ht).trans hcost
  let U : (I × Fin n) → ZMod N → ℝ := fun j x => A j.1 x * W j.2 x
  have hpositive j x (hx : 0 < U j x) : 0 < A j.1 x ∧ 0 < W j.2 x := by
    change 0 < A j.1 x * W j.2 x at hx
    rcases mul_pos_iff.mp hx with h | h
    · exact h
    · linarith [((hA j.1).unit_interval x).1]
  have hU j : PositiveCyclicNiltest.{0} degree N ((p + C) ^ C) (U j) :=
    (((hA j.1).mono le_rfl hpt).mul ((hW j.2).mono hs hBt) ht).mono le_rfl hPC
  refine ⟨n, hn, ?_, U, hU, ?_, fun j x hx => (hpositive j x hx).1, ?_, ?_⟩
  · calc
      _ = (Fintype.card I : ℝ) * n := by rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      _ ≤ Real.exp p * Real.exp ((p + B) ^ B) :=
        mul_le_mul hcard hnb (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp t := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr htC
  · intro x
    simp only [U, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hWsum, mul_one]
    exact hsum x
  · intro h j k x hx
    have hpos : 0 < U j x ∧ 0 < U k (x + h) := by
      rcases mul_pos_iff.mp hx with h | h
      · exact h
      · linarith [((hU j).unit_interval x).1]
    exact mul_pos (hpositive j x hpos.1).1 (hpositive k (x + h) hpos.2).1
  · let : ∀ i, MetricSpace (D i).Space := fun i => (D i).metricSpace
    intro j x y hx hy i
    exact hWdiam j.2 x y (hpositive j x hx).2 (hpositive j y hy).2 i

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.NativeIntervalResiduePartition
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem residue_indicator_positiveCyclicNiltest {q N : ℕ} [NeZero q] [NeZero N]
    (j : ZMod q) {p : ℝ} (hp : 0 ≤ p) (hq : (q : ℝ) ≤ Real.exp p) :
    PositiveCyclicNiltest.{0} 1 N (p + 2)
      (fun x => if (x.val : ZMod q) = j then 1 else 0) := by
  classical
  refine .of_test (RationalTorus.nilmanifold 1) le_rfl (RationalTorus.residueNiltest j)
    (RationalTorus.residueNiltest_unit_interval j) (RationalTorus.residueNiltest_complexity j hp hq) ?_
  intro x
  rw [RationalTorus.residueNiltest_evalCyclic]
  split_ifs <;> rfl

theorem refine_positive_partition_by_residue {I : Type*} [Fintype I]
    {degree q N : ℕ} [NeZero q] [NeZero N] (A : I → ZMod N → ℝ) {p : ℝ}
    (hp : 0 ≤ p) (hdegree : 1 ≤ degree) (hq : (q : ℝ) ≤ Real.exp p)
    (hA : ∀ i, PositiveCyclicNiltest.{0} degree N p (A i)) (hsum : ∀ x, ∑ i, A i x = 1) :
    ∃ B : (I × ZMod q) → ZMod N → ℝ,
      (∀ j, PositiveCyclicNiltest.{0} degree N
        (productNiltestBudget (raisedNiltestBudget (p + 2))) (B j)) ∧
      (∀ x, ∑ j, B j x = 1) ∧
      (∀ j x, 0 < B j x → 0 < A j.1 x ∧ (x.val : ZMod q) = j.2) := by
  classical
  let B : (I × ZMod q) → ZMod N → ℝ := fun j x =>
    A j.1 x * if (x.val : ZMod q) = j.2 then 1 else 0
  refine ⟨B, ?_, ?_, ?_⟩
  · intro j
    exact ((hA j.1).mono le_rfl (by linarith)).mul
      ((residue_indicator_positiveCyclicNiltest j.2 hp hq).mono hdegree le_rfl) (by linarith)
  · intro x
    simpa [B, Fintype.sum_prod_type, mul_ite] using hsum x
  · intro j x hx
    by_cases h : (x.val : ZMod q) = j.2
    · exact ⟨by simpa only [B, h, ↓reduceIte, mul_one] using hx, h⟩
    · simp only [B, h, ↓reduceIte, mul_zero, lt_self_iff_false] at hx

theorem exists_controlled_residue_refinement :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {I : Type*} [Fintype I]
      {degree q N : ℕ} [NeZero q] [NeZero N] (A : I → ZMod N → ℝ) {p : ℝ},
      0 ≤ p → 1 ≤ degree → (Fintype.card I : ℝ) ≤ Real.exp p → (q : ℝ) ≤ Real.exp p →
      (∀ i, PositiveCyclicNiltest.{0} degree N p (A i)) → (∀ x, ∑ i, A i x = 1) →
      ∃ B : (I × ZMod q) → ZMod N → ℝ,
        (Fintype.card (I × ZMod q) : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        (∀ j, PositiveCyclicNiltest.{0} degree N ((p + C) ^ C) (B j)) ∧
        (∀ x, ∑ j, B j x = 1) ∧
        ∀ j x, 0 < B j x → 0 < A j.1 x ∧ (x.val : ZMod q) = j.2 := by
  let X : Polynomial ℕ := Polynomial.X
  let R := (X + 2) + (X + 4) ^ 2 + 3
  let Q := (R + 2) ^ 2 + R + (R + (R ^ 2 + R + 3) ^ 2) + R ^ 2 + 4
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (2 * X + Q)
  refine ⟨C, hC, ?_⟩
  intro I _ degree q N _ _ A p hp hdegree hcard hq hA hsum
  obtain ⟨B, hB, hBsum, hsupport⟩ := refine_positive_partition_by_residue A hp hdegree hq hA hsum
  have hcost : 2 * p + productNiltestBudget (raisedNiltestBudget (p + 2)) ≤ (p + C) ^ C := by
    simpa [X, Q, R, Polynomial.eval₂_pow, raisedNiltestBudget, productNiltestBudget,
      productObservableLipBudget, show p + 2 + 2 = p + 4 by ring] using hbudget p hp
  have hnonneg : 0 ≤ productNiltestBudget (raisedNiltestBudget (p + 2)) := by
    unfold productNiltestBudget productObservableLipBudget raisedNiltestBudget
    positivity
  refine ⟨B, ?_, fun j => (hB j).mono le_rfl (by linarith), hBsum, hsupport⟩
  calc
    _ = (Fintype.card I : ℝ) * q := by rw [Fintype.card_prod, ZMod.card, Nat.cast_mul]
    _ ≤ Real.exp p * Real.exp p := mul_le_mul hcard hq (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (2 * p) := by rw [← Real.exp_add, two_mul]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct

theorem exists_fixed_observation_residue_partition (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      {L : ι → Type} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
      [TopologicalSpace (ℝ ⊗[ℚ] (∀ i, L i))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L i))]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, L i))] [T2Space (ℝ ⊗[ℚ] (∀ i, L i))]
      {d : ι → ℕ} (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))
      (g : ∀ i, (D i).filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
      (q N : ℕ) [NeZero q] [NeZero N] {p ρ : ℝ},
      1 ≤ s → 0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (∀ i, (D i).GeometryComplexityLE p) →
      (q : ℝ) ≤ Real.exp p → 0 < ρ → 1 / ρ ≤ Real.exp ((p + 2) ^ a) →
      ∃ n : ℕ, 0 < n ∧ ((n * q : ℕ) : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ A : (Fin n × ZMod q) → ZMod N → ℝ,
          (∀ j, PositiveCyclicNiltest.{0} s N ((p + C) ^ C) (A j)) ∧
          (∀ x, ∑ j, A j x = 1) ∧
          (∀ j x, 0 < A j x → (x.val : ZMod q) = j.2) ∧
          (letI : ∀ i, MetricSpace (D i).Space := fun i => (D i).metricSpace
           ∀ j x y, 0 < A j x → 0 < A j y → ∀ i,
             dist ((D i).cyclicOrbitPoint (g i) N (fun _ : Unit => x))
               ((D i).cyclicOrbitPoint (g i) N (fun _ : Unit => y)) ≤ ρ) := by
  obtain ⟨B, _, hpartition⟩ := exists_fixed_observation_partition.{0, 0} s a
  obtain ⟨R, _, hrefine⟩ := exists_controlled_residue_refinement
  let X : Polynomial ℕ := Polynomial.X
  let T := X + (X + Polynomial.C B) ^ B
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (T + (T + Polynomial.C R) ^ R)
  refine ⟨C, hC, ?_⟩
  intro ι _ _ L _ _ _ _ _ _ _ _ _ _ d D g q N _ _ p ρ hs hp hι hD hq hρ hρinv
  obtain ⟨n, hn, hnb, A, hA, hsum, hdiam⟩ := hpartition D g N hp hι hD hρ hρinv
  let t := p + (p + B) ^ B
  have hpt : p ≤ t := le_add_of_nonneg_right (pow_nonneg (by positivity) _)
  have ht : 0 ≤ t := hp.trans hpt
  have hBt : (p + B) ^ B ≤ t := le_add_of_nonneg_left hp
  obtain ⟨U, hcount, hU, hUsum, hsupport⟩ := hrefine (q := q) A ht hs
    (by simpa only [Fintype.card_fin] using hnb.trans (Real.exp_le_exp.mpr hBt))
    (hq.trans (Real.exp_le_exp.mpr hpt)) (fun j => (hA j).mono le_rfl hBt) hsum
  have hsumcost : t + (t + R) ^ R ≤ (p + C) ^ C := by
    simpa [T, X, t, Polynomial.eval₂_pow] using hbudget p hp
  have hcost : (t + R) ^ R ≤ (p + C) ^ C := (le_add_of_nonneg_left ht).trans hsumcost
  refine ⟨n, hn, ?_, U, fun j => (hU j).mono le_rfl hcost, hUsum,
    fun j x hx => (hsupport j x hx).2, ?_⟩
  · simpa only [Fintype.card_prod, Fintype.card_fin, ZMod.card] using
      hcount.trans (Real.exp_le_exp.mpr hcost)
  · let : ∀ i, MetricSpace (D i).Space := fun i => (D i).metricSpace
    intro j x y hx hy i
    exact hdiam j.1 x y (hsupport j x hx).1 (hsupport j y hy).1 i

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct

theorem exists_fixed_shifted_residue_partition (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      {L : ι → Type} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
      {d : ι → ℕ} (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))
      (g : ∀ i, (D i).filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
      (q N : ℕ) [NeZero q] [NeZero N] {p ρ : ℝ},
      1 ≤ s → 0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (∀ i, (D i).GeometryComplexityLE p) →
      (q : ℝ) ≤ Real.exp p → 0 < ρ → 1 / ρ ≤ Real.exp ((p + 2) ^ a) →
      ∃ n : ℕ, 0 < n ∧ ((n * q : ℕ) : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ A : (Fin n × ZMod q) → ZMod N → ℝ,
          (∀ j, PositiveCyclicNiltest.{0} s N ((p + C) ^ C) (A j)) ∧
          (∀ x, ∑ j, A j x = 1) ∧
          (∀ j x, 0 < A j x → (x.val : ZMod q) = j.2) ∧
          (letI : ∀ i, MetricSpace (D i).Space := fun i => (D i).metricSpace
           ∀ j x y, 0 < A j x → 0 < A j y → ∀ i (t : ℤ), |t| ≤ 1 →
             dist ((D i).integerOrbitPoint (g i) ((x.val : ℤ) + t * N))
               ((D i).integerOrbitPoint (g i) ((y.val : ℤ) + t * N)) ≤ ρ) := by
  obtain ⟨B, _, hpartition⟩ := exists_fixed_shifted_observation_partition s a
  obtain ⟨R, _, hrefine⟩ := exists_controlled_residue_refinement
  let X : Polynomial ℕ := Polynomial.X
  let T := X + (X + Polynomial.C B) ^ B
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (T + (T + Polynomial.C R) ^ R)
  refine ⟨C, hC, ?_⟩
  intro ι _ _ L _ _ _ _ _ _ d D g q N _ _ p ρ hs hp hι hD hq hρ hρinv
  obtain ⟨n, hn, hnb, A, hA, hsum, hdiam⟩ := hpartition D g N hp hι hD hρ hρinv
  let t := p + (p + B) ^ B
  have hpt : p ≤ t := le_add_of_nonneg_right (pow_nonneg (by positivity) _)
  have ht : 0 ≤ t := hp.trans hpt
  have hBt : (p + B) ^ B ≤ t := le_add_of_nonneg_left hp
  obtain ⟨U, hcount, hU, hUsum, hsupport⟩ := hrefine (q := q) A ht hs
    (by simpa only [Fintype.card_fin] using hnb.trans (Real.exp_le_exp.mpr hBt))
    (hq.trans (Real.exp_le_exp.mpr hpt)) (fun j => (hA j).mono le_rfl hBt) hsum
  have hsumcost : t + (t + R) ^ R ≤ (p + C) ^ C := by
    simpa [T, X, t, Polynomial.eval₂_pow] using hbudget p hp
  have hcost : (t + R) ^ R ≤ (p + C) ^ C := (le_add_of_nonneg_left ht).trans hsumcost
  refine ⟨n, hn, ?_, U, fun j => (hU j).mono le_rfl hcost, hUsum,
    fun j x hx => (hsupport j x hx).2, ?_⟩
  · simpa only [Fintype.card_prod, Fintype.card_fin, ZMod.card] using
      hcount.trans (Real.exp_le_exp.mpr hcost)
  · let : ∀ i, MetricSpace (D i).Space := fun i => (D i).metricSpace
    intro j x y hx hy i t ht
    exact hdiam j.1 x y (hsupport j x hx).1 (hsupport j y hy).1 i t ht

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_interval_residue_partition (a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (N M : ℕ) [NeZero N] [NeZero M] {p ρ : ℝ},
      0 ≤ p → (M : ℝ) ≤ Real.exp p → 0 < ρ →
      1 / ρ ≤ Real.exp ((p + 2) ^ a) →
      ∃ n : ℕ, 0 < n ∧ (Fintype.card (Fin n × ZMod M) : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ A : (Fin n × ZMod M) → ZMod N → ℝ,
          (∀ j, PositiveCyclicNiltest.{0} 1 N ((p + C) ^ C) (A j)) ∧
          (∀ x, ∑ j, A j x = 1) ∧
          ∀ j x y, x ∉ cyclicWrapExceptional 0 ρ → y ∉ cyclicWrapExceptional 0 ρ →
            0 < A j x → 0 < A j y →
            |(x.val : ℝ) - y.val| ≤ N * ρ ∧ (M : ℤ) ∣ (x.val : ℤ) - y.val := by
  obtain ⟨b, _, hpart⟩ := exists_interval_circle_partition a
  obtain ⟨c, _, hrefine⟩ := exists_controlled_residue_refinement
  let B : Polynomial ℕ := Polynomial.X + (Polynomial.X + Polynomial.C b) ^ b
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((B + Polynomial.C c) ^ c)
  refine ⟨C, hC, ?_⟩
  intro N M _ _ p ρ hp hM hρ hprec
  classical
  obtain ⟨n, hn, hnb, V, hV, hsum, hdiam⟩ := hpart N hp hρ hprec
  let t := p + (p + b) ^ b
  have hpt : p ≤ t := le_add_of_nonneg_right (pow_nonneg (by positivity) _)
  have hbt : (p + b) ^ b ≤ t := le_add_of_nonneg_left hp
  have hcost : (t + c) ^ c ≤ (p + C) ^ C := by
    simpa [B, t, Polynomial.eval₂_pow] using hbudget p hp
  obtain ⟨A, hcard, hA, hAsum, hsupport⟩ := hrefine V (hp.trans hpt) le_rfl
    (by simpa only [Fintype.card_fin] using hnb.trans (Real.exp_le_exp.mpr hbt))
    (hM.trans (Real.exp_le_exp.mpr hpt)) (fun j => (hV j).mono le_rfl hbt) hsum
  refine ⟨n, hn, hcard.trans (Real.exp_le_exp.mpr hcost), A,
    fun j => (hA j).mono le_rfl hcost, hAsum, ?_⟩
  intro j x y hx hy hAx hAy
  obtain ⟨hVx, hMx⟩ := hsupport j x hAx
  obtain ⟨hVy, hMy⟩ := hsupport j y hAy
  have hnear := good_circle_observations_control_representatives 0 x y hρ hx hy
    (hdiam j.1 x y hVx hVy)
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [← sub_div, abs_div, abs_of_pos hN] at hnear
  refine ⟨by simpa only [mul_comm] using (div_le_iff₀ hN).mp hnear, ?_⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ((x.val : ℤ) - y.val) M).mp
  push_cast
  rw [hMx, hMy, sub_self]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RationalTagConstraintSpaces
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

structure RationalTagConstraint {m : ℕ} (J : Fin m → Type*) where
  tag : Fin m
  count : ℕ
  generators : Fin count → J tag → ℚ

namespace RationalTagConstraint

variable {m : ℕ} {J : Fin m → Type*}

def member (c : RationalTagConstraint J) {X : Type*}
    (point : (X ⊕ (Σ j, J j)) → ℝ) : Prop :=
  (fun i => point (Sum.inr ⟨c.tag, i⟩)) ∈
    Submodule.span ℝ (Set.range (fun a i => (c.generators a i : ℝ)))

def BudgetLE (c : RationalTagConstraint J) (B : ℝ) : Prop :=
  (c.count : ℝ) ≤ B ∧ ∀ a i, rationalLogHeight (c.generators a i) ≤ B

theorem BudgetLE.mono {c : RationalTagConstraint J} {B B' : ℝ}
    (h : c.BudgetLE B) (hBB' : B ≤ B') : c.BudgetLE B' :=
  ⟨h.1.trans hBB', fun a i => (h.2 a i).trans hBB'⟩

end RationalTagConstraint

def RationalTaggedConstraintCertificate {m : ℕ} (J : Fin m → Type*) {X : Type*}
    (Kinitial K : Set ((X ⊕ (Σ j, J j)) → ℝ)) (B : ℝ) (Cblocks : ℕ) : Prop :=
  ∃ cs : List (RationalTagConstraint J), cs.length ≤ Cblocks ∧
    (∀ c ∈ cs, c.BudgetLE B) ∧
    K = Kinitial ∩ {t | ∀ c ∈ cs, c.member t}

namespace RationalTaggedConstraintCertificate

variable {m : ℕ} {J : Fin m → Type*} {X : Type*}
  {K₀ K₁ K₂ : Set ((X ⊕ (Σ j, J j)) → ℝ)} {B B' : ℝ} {C C₁ C₂ : ℕ}

theorem empty (K : Set ((X ⊕ (Σ j, J j)) → ℝ)) (B : ℝ) :
    RationalTaggedConstraintCertificate J K K B 0 := by
  refine ⟨[], le_rfl, ?_, ?_⟩
  · simp
  · simp

theorem monoB (h : RationalTaggedConstraintCertificate J K₀ K₁ B C)
    (hBB' : B ≤ B') : RationalTaggedConstraintCertificate J K₀ K₁ B' C := by
  obtain ⟨cs, hlength, hbudget, hK⟩ := h
  exact ⟨cs, hlength, fun c hc => (hbudget c hc).mono hBB', hK⟩

theorem monoBlocks (h : RationalTaggedConstraintCertificate J K₀ K₁ B C₁)
    (hC : C₁ ≤ C₂) : RationalTaggedConstraintCertificate J K₀ K₁ B C₂ := by
  obtain ⟨cs, hlength, hbudget, hK⟩ := h
  exact ⟨cs, hlength.trans hC, hbudget, hK⟩

theorem subset (h : RationalTaggedConstraintCertificate J K₀ K₁ B C) : K₁ ⊆ K₀ := by
  obtain ⟨cs, _, _, rfl⟩ := h
  exact Set.inter_subset_left

theorem singleton (c : RationalTagConstraint J) (hc : c.BudgetLE B)
    (K : Set ((X ⊕ (Σ j, J j)) → ℝ)) :
    RationalTaggedConstraintCertificate J K (K ∩ {t | c.member t}) B 1 := by
  refine ⟨[c], le_rfl, ?_, ?_⟩
  · simpa using hc
  · simp

theorem trans (h₁ : RationalTaggedConstraintCertificate J K₀ K₁ B C₁)
    (h₂ : RationalTaggedConstraintCertificate J K₁ K₂ B C₂) :
    RationalTaggedConstraintCertificate J K₀ K₂ B (C₁ + C₂) := by
  obtain ⟨cs, hcs, hcb, hK₁⟩ := h₁
  obtain ⟨ds, hds, hdb, hK₂⟩ := h₂
  refine ⟨cs ++ ds, ?_, ?_, ?_⟩
  · simpa only [List.length_append] using Nat.add_le_add hcs hds
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hcb c hc
    · exact hdb c hc
  · rw [hK₂, hK₁]
    ext t
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, List.mem_append,
      or_imp, forall_and]
    exact and_assoc

theorem inter (h₁ : RationalTaggedConstraintCertificate J K₀ K₁ B C₁)
    (h₂ : RationalTaggedConstraintCertificate J K₀ K₂ B C₂) :
    RationalTaggedConstraintCertificate J K₀ (K₁ ∩ K₂) B (C₁ + C₂) := by
  obtain ⟨cs, hcs, hcb, hK₁⟩ := h₁
  obtain ⟨ds, hds, hdb, hK₂⟩ := h₂
  refine ⟨cs ++ ds, ?_, ?_, ?_⟩
  · simpa only [List.length_append] using Nat.add_le_add hcs hds
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hcb c hc
    · exact hdb c hc
  · rw [hK₁, hK₂]
    ext t
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, List.mem_append,
      or_imp, forall_and]
    tauto

end RationalTaggedConstraintCertificate

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial.RationalTagConstraint

variable {m : ℕ} {J : Fin m → Type*} {X : Type*}

theorem retained_le_span (c : RationalTagConstraint J)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    {K : Set ((X ⊕ (Σ j, J j)) → ℝ)}
    (hretained : ∀ point, (∀ j, (fun i => point (Sum.inr ⟨j, i⟩)) ∈ U j) → point ∈ K)
    (hmember : ∀ point ∈ K, c.member point) :
    U c.tag ≤ Submodule.span ℝ (Set.range (fun a i => (c.generators a i : ℝ))) := by
  classical
  intro v hv
  let tags : ∀ j, J j → ℝ := Function.update (fun j => (0 : J j → ℝ)) c.tag v
  let point : (X ⊕ (Σ j, J j)) → ℝ := Sum.elim 0 (fun a => tags a.1 a.2)
  have hpoint : point ∈ K := by
    apply hretained
    intro j
    change tags j ∈ U j
    by_cases hj : j = c.tag
    · subst j
      simpa only [tags, Function.update_self] using hv
    · simpa only [tags, Function.update_of_ne hj] using (U j).zero_mem
  have hc := hmember point hpoint
  simpa only [member, point, Sum.elim_inr, tags, Function.update_self] using hc

end Erdos3.VectorPolynomial.RationalTagConstraint

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

variable {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]

theorem exists_finite_rational_tag_constraints
    (p : ℝ) (_hp : 0 ≤ p) (d : ℕ) (hJ : ∀ j, Fintype.card (J j) ≤ d) :
    ∃ n : ℕ,
      n ≤ m * (⌊p⌋₊ + 1) *
        (((2 * ⌈Real.exp p⌉₊ + 1) * (⌈Real.exp p⌉₊ + 1)) ^ (⌊p⌋₊ * d)) ∧
      ∃ candidate : Fin n → RationalTagConstraint J,
        (∀ i, (candidate i).BudgetLE p) ∧
        ∀ c : RationalTagConstraint J, c.BudgetLE p → ∃ i, candidate i = c := by
  classical
  let N := ⌊p⌋₊
  let H := ⌈Real.exp p⌉₊
  let R := boundedRationalCandidates H
  let Code := Σ j : Fin m, Σ n : Fin (N + 1), (Fin n.val × J j → R)
  let raw : Code → RationalTagConstraint J := fun c =>
    { tag := c.1, count := c.2.1.val,
      generators := fun a i => (c.2.2 (a, i)).val }
  have hR : R.card ≤ (2 * H + 1) * (H + 1) := boundedRationalCandidates_card H
  have hcard : Fintype.card Code ≤
      m * (N + 1) * (((2 * H + 1) * (H + 1)) ^ (N * d)) := by
    dsimp only [Code]
    simp only [Fintype.card_sigma, Fintype.card_fun, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_coe]
    calc
      _ ≤ ∑ _j : Fin m, ∑ _n : Fin (N + 1),
          ((2 * H + 1) * (H + 1)) ^ (N * d) := by
        apply Finset.sum_le_sum
        intro j _
        apply Finset.sum_le_sum
        intro n _
        exact (Nat.pow_le_pow_left hR _).trans
          (Nat.pow_le_pow_right (by positivity)
            (Nat.mul_le_mul (Nat.le_of_lt_succ n.isLt) (hJ j)))
      _ = _ := by simp [Nat.mul_assoc]
  let e := Fintype.equivFin Code
  let candidates := fun i : Fin (Fintype.card Code) => raw (e.symm i)
  have hcover (c : RationalTagConstraint J) (hc : c.BudgetLE p) :
      ∃ i, candidates i = c := by
    have hcN : c.count ≤ N := Nat.le_floor hc.1
    let v : Code := ⟨c.tag, ⟨c.count, Nat.lt_succ_of_le hcN⟩,
      fun a => ⟨c.generators a.1 a.2,
        mem_boundedRationalCandidates (rationalHeightLE_ceil_exp (hc.2 a.1 a.2))⟩⟩
    refine ⟨e v, ?_⟩
    simp only [candidates, Equiv.symm_apply_apply]
    rfl
  obtain ⟨n, hn, candidate, hvalid, _, hcomplete⟩ :=
    exists_filtered_finite_enumeration candidates (fun c => c.BudgetLE p)
  exact ⟨n, hn.trans hcard, candidate, hvalid, fun c hc => hcomplete c hc (hcover c hc)⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

variable {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]

theorem exists_finite_rational_tag_constraint_lists
    (p : ℝ) (hp : 0 ≤ p) (N : ℕ)
    (hm : (m : ℝ) ≤ p) (hJ : (Fintype.card (Σ j, J j) : ℝ) ≤ p)
    (hN : (N : ℝ) ≤ p) :
    ∃ n : ℕ, (n : ℝ) ≤ Real.exp ((p + 8) ^ 8) ∧
      ∃ candidate : Fin n → List (RationalTagConstraint J),
        (∀ i, (candidate i).length ≤ N) ∧
        (∀ i c, c ∈ candidate i → c.BudgetLE p) ∧
        ∀ cs : List (RationalTagConstraint J), cs.length ≤ N →
          (∀ c ∈ cs, c.BudgetLE p) → ∃ i, candidate i = cs := by
  classical
  let d := Fintype.card (Σ j, J j)
  have hdim (j : Fin m) : Fintype.card (J j) ≤ d :=
    Fintype.card_le_of_injective (Sigma.mk j) sigma_mk_injective
  obtain ⟨M, hM, entries, hentries, hcover⟩ :=
    exists_finite_rational_tag_constraints p hp d hdim
  obtain ⟨n, hn, candidate, hlen, hvalid, hcomplete⟩ :=
    exists_finite_bounded_list_enumeration entries (fun c => c.BudgetLE p) hentries hcover N
  have hcount : (n : ℝ) ≤ Real.exp ((p + 8) ^ 8) := by
    apply le_trans _ (rationalConstraint_list_count_le_exp_of_le M m ⌊p⌋₊ d N
      hp hm (Nat.floor_le hp) hJ hN hM)
    exact_mod_cast hn.trans (Nat.pow_le_pow_right (by omega : 0 < M + 1) (Nat.le_succ N))
  exact ⟨n, hcount, candidate, hlen, hvalid, hcomplete⟩

theorem exists_finite_rational_tagged_certificate_sets
    {X : Type*} (Kinitial : Set ((X ⊕ (Σ j, J j)) → ℝ))
    (p : ℝ) (hp : 0 ≤ p) (N : ℕ)
    (hm : (m : ℝ) ≤ p) (hJ : (Fintype.card (Σ j, J j) : ℝ) ≤ p)
    (hN : (N : ℝ) ≤ p) :
    ∃ n : ℕ, (n : ℝ) ≤ Real.exp ((p + 8) ^ 8) ∧
      ∃ candidate : Fin n → Set ((X ⊕ (Σ j, J j)) → ℝ),
        (∀ i, RationalTaggedConstraintCertificate J Kinitial (candidate i) p N) ∧
        ∀ K, RationalTaggedConstraintCertificate J Kinitial K p N →
          ∃ i, candidate i = K := by
  obtain ⟨n, hn, lists, hlen, hvalid, hcomplete⟩ :=
    exists_finite_rational_tag_constraint_lists p hp N hm hJ hN
  let sets := fun i : Fin n => Kinitial ∩ {t | ∀ c ∈ lists i, c.member t}
  refine ⟨n, hn, sets, ?_, ?_⟩
  · intro i
    exact ⟨lists i, hlen i, hvalid i, rfl⟩
  · intro K hK
    obtain ⟨cs, hcs, hbudget, hidentity⟩ := hK
    obtain ⟨i, hi⟩ := hcomplete cs hcs hbudget
    refine ⟨i, ?_⟩
    dsimp only [sets]
    rw [hi]
    exact hidentity.symm

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

variable {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]

theorem exists_finite_rational_stage_branches {X : Type*}
    (Kinitial : Set ((X ⊕ (Σ j, J j)) → ℝ)) (p qlog : ℝ) (hp : 0 ≤ p)
    (N : ℕ) (hm : (m : ℝ) ≤ p) (hJ : (Fintype.card (Σ j, J j) : ℝ) ≤ p)
    (hN : (N : ℝ) ≤ p) :
    ∃ n : ℕ, (n : ℝ) ≤ Real.exp (qlog + (p + 8) ^ 8) ∧
      ∃ candidate : Fin n → ℕ × Set ((X ⊕ (Σ j, J j)) → ℝ),
        (∀ i, 0 < (candidate i).1 ∧ (candidate i).1 ≤ ⌊Real.exp qlog⌋₊ ∧
          RationalTaggedConstraintCertificate J Kinitial (candidate i).2 p N) ∧
        ∀ (q : ℕ) K, 0 < q → (q : ℝ) ≤ Real.exp qlog →
          RationalTaggedConstraintCertificate J Kinitial K p N →
          ∃ i, candidate i = (q, K) := by
  classical
  obtain ⟨nK, hnK, spaces, hspace, hcover⟩ :=
    exists_finite_rational_tagged_certificate_sets Kinitial p hp N hm hJ hN
  let Q : ℕ := ⌊Real.exp qlog⌋₊
  let Index := Fin Q × Fin nK
  let e : Index ≃ Fin (Fintype.card Index) := Fintype.equivFin Index
  let candidate := fun i : Fin (Fintype.card Index) =>
    ((e.symm i).1.val + 1, spaces (e.symm i).2)
  refine ⟨Fintype.card Index, ?_, candidate, ?_, ?_⟩
  · have hQ : (Q : ℝ) ≤ Real.exp qlog := Nat.floor_le (Real.exp_nonneg _)
    change ((Fintype.card (Fin Q × Fin nK) : ℕ) : ℝ) ≤ _
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
    exact (mul_le_mul hQ hnK (Nat.cast_nonneg _) (Real.exp_nonneg _)).trans_eq
      (Real.exp_add _ _).symm
  · intro i
    refine ⟨Nat.succ_pos _, ?_, hspace _⟩
    exact (e.symm i).1.isLt
  · intro q K hq hqcap hK
    obtain ⟨j, hj⟩ := hcover K hK
    have hqQ : q ≤ Q := Nat.le_floor hqcap
    let code : Index := (⟨q - 1, by omega⟩, j)
    refine ⟨e code, ?_⟩
    change ((e.symm (e code)).1.val + 1, spaces (e.symm (e code)).2) = (q, K)
    rw [Equiv.symm_apply_apply]
    exact Prod.ext (by dsimp [code]; omega) hj

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial.RationalTagConstraint

open Module

variable {m : ℕ} {J : Fin m → Type*}

noncomputable def rationalSpace (c : RationalTagConstraint J) (j : Fin m) :
    Submodule ℚ (J j → ℚ) :=
  if h : j = c.tag then h.symm ▸ Submodule.span ℚ (Set.range c.generators) else ⊤

@[simp] theorem rationalSpace_self (c : RationalTagConstraint J) :
    c.rationalSpace c.tag = Submodule.span ℚ (Set.range c.generators) := by
  simp [rationalSpace]

theorem rationalSpace_of_ne (c : RationalTagConstraint J) {j : Fin m} (hj : j ≠ c.tag) :
    c.rationalSpace j = ⊤ := by
  simp only [rationalSpace, dite_eq_right hj]

private theorem exists_function_spanning_logHeight
    {B η : Type*} [Fintype B] (U : Submodule ℚ (B → ℚ)) (v : η → B → ℚ)
    (hspan : Submodule.span ℚ (Set.range v) = U) {p : ℝ} (hp : 0 ≤ p)
    (hv : ∀ a i, rationalLogHeight (v a i) ≤ p) :
    ∃ w : Fin (Fintype.card B) → B → ℚ,
      Submodule.span ℚ (Set.range w) = U ∧ ∀ a i, rationalLogHeight (w a i) ≤ p := by
  let H := ⌊Real.exp p⌋₊
  have hH : 1 ≤ H := (Nat.le_floor_iff (Real.exp_nonneg p)).mpr (by
    simpa using Real.exp_le_exp.mpr hp)
  have hentry (a : η) (i : B) : RationalHeightLE (v a i) H := by
    obtain ⟨hn, hd⟩ := (rationalLogHeight_le_iff (v a i) p).mp (hv a i)
    exact ⟨(Nat.le_floor_iff (Real.exp_nonneg p)).mpr hn,
      (Nat.le_floor_iff (Real.exp_nonneg p)).mpr hd⟩
  obtain ⟨w, hw, hwH⟩ := exists_bounded_submodule_ambient_spanning
    (Pi.basisFun ℚ B) U v hspan hH hentry
  exact ⟨w, hw, fun a i => rationalLogHeight_le_of_height (hwH a i)
    (Nat.floor_le (Real.exp_nonneg p))⟩

theorem exists_rationalSpace_spanning [∀ j, Fintype (J j)]
    (c : RationalTagConstraint J) (j : Fin m) {p : ℝ} (hp : 0 ≤ p) (hc : c.BudgetLE p) :
    ∃ w : Fin (Fintype.card (J j)) → J j → ℚ,
      Submodule.span ℚ (Set.range w) = c.rationalSpace j ∧
      ∀ a i, rationalLogHeight (w a i) ≤ p := by
  classical
  by_cases hj : j = c.tag
  · subst j
    rw [rationalSpace_self]
    exact exists_function_spanning_logHeight _ c.generators rfl hp hc.2
  · rw [c.rationalSpace_of_ne hj]
    apply exists_function_spanning_logHeight ⊤ (Pi.basisFun ℚ (J j))
      (Pi.basisFun ℚ (J j)).span_eq hp
    intro a i
    by_cases hai : i = a
    · subst i
      simpa [Pi.basisFun_apply, rationalLogHeight] using hp
    · simpa [Pi.basisFun_apply, Pi.single_apply, hai, rationalLogHeight] using hp

end Erdos3.VectorPolynomial.RationalTagConstraint

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RationalTagConstraintBasis
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped TensorProduct

variable {η B κ : Type*} [Fintype η] [Fintype B]

theorem realRationalCoordinateSpan_iInf (U : η → Submodule ℚ (B → ℚ)) :
    realRationalCoordinateSpan (⨅ a, U a) = ⨅ a, realRationalCoordinateSpan (U a) := by
  unfold realRationalCoordinateSpan
  rw [real_baseChange_iInf]
  apply Submodule.map_iInf_of_ker_le realRationalCoordinateEquiv.surjective
  rw [LinearMap.ker_eq_bot.mpr realRationalCoordinateEquiv.injective]
  exact bot_le

theorem realRationalCoordinateSpan_top :
    realRationalCoordinateSpan (⊤ : Submodule ℚ (B → ℚ)) = ⊤ := by
  unfold realRationalCoordinateSpan
  rw [Submodule.baseChange_top, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr realRationalCoordinateEquiv.surjective

theorem realRationalCoordinateSpan_iInf_basis (U : η → Submodule ℚ (B → ℚ))
    (b : Basis κ ℚ ↥(⨅ a, U a)) :
    Submodule.span ℝ (Set.range (fun i j => ((b i : B → ℚ) j : ℝ))) =
      ⨅ a, realRationalCoordinateSpan (U a) := by
  have hb : Submodule.span ℚ (Set.range (fun i => (b i : B → ℚ))) = ⨅ a, U a := by
    simpa only [Submodule.map_span, ← Set.range_comp, Function.comp_def, Submodule.subtype_apply,
      Submodule.map_top, Submodule.range_subtype] using
      congrArg (Submodule.map (⨅ a, U a).subtype) b.span_eq
  exact (realRationalCoordinateSpan_span (fun i => (b i : B → ℚ))).symm.trans
    ((congrArg realRationalCoordinateSpan hb).trans (realRationalCoordinateSpan_iInf U))

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open Module

variable {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]

noncomputable def rationalTagConstraintIntersection (cs : List (RationalTagConstraint J))
    (j : Fin m) : Submodule ℚ (J j → ℚ) :=
  ⨅ i : Fin cs.length, (cs.get i).rationalSpace j

theorem exists_rationalTagConstraintList_basis
    (cs : List (RationalTagConstraint J)) (j : Fin m) {p : ℝ}
    (hp : 0 ≤ p) (hdim : (Fintype.card (J j) : ℝ) ≤ p)
    (hlen : (cs.length : ℝ) ≤ p) (hcs : ∀ c ∈ cs, c.BudgetLE p) :
    ∃ n : ℕ, n ≤ Fintype.card (J j) ∧
      ∃ b : Basis (Fin n) ℚ (rationalTagConstraintIntersection cs j),
        ∀ a i, rationalLogHeight ((b a : J j → ℚ) i) ≤ ((p + 2) ^ 2 + 2) ^ 63 := by
  classical
  choose v hv hheight using fun i : Fin cs.length =>
    (cs.get i).exists_rationalSpace_spanning j hp (hcs _ (List.get_mem _ _))
  obtain ⟨n, hn, b, hb⟩ := exists_submodule_intersection_basis_logHeight
    (Pi.basisFun ℚ (J j)) (fun i : Fin cs.length => (cs.get i).rationalSpace j)
    v hv hp hdim (by simpa only [Fintype.card_fin] using hdim)
    (by simpa only [Fintype.card_fin] using hlen) hheight
  exact ⟨n, hn, b, hb⟩

private theorem constraint_realSpaces_member_iff {X : Type*}
    (c : RationalTagConstraint J) (point : (X ⊕ (Σ j, J j)) → ℝ) :
    (∀ j, (fun i => point (Sum.inr ⟨j, i⟩)) ∈ realRationalCoordinateSpan (c.rationalSpace j)) ↔
      c.member point := by
  constructor
  · intro h
    simpa only [RationalTagConstraint.rationalSpace_self, realRationalCoordinateSpan_span,
      RationalTagConstraint.member] using h c.tag
  · intro h j
    by_cases hj : j = c.tag
    · subst j
      simpa only [RationalTagConstraint.rationalSpace_self, realRationalCoordinateSpan_span,
        RationalTagConstraint.member] using h
    · rw [c.rationalSpace_of_ne hj, realRationalCoordinateSpan_top]
      trivial

theorem rationalTagConstraintList_basis_member_iff {X : Type*}
    (cs : List (RationalTagConstraint J)) (n : Fin m → ℕ)
    (b : ∀ j, Basis (Fin (n j)) ℚ (rationalTagConstraintIntersection cs j))
    (point : (X ⊕ (Σ j, J j)) → ℝ) :
    (∀ j, (fun i => point (Sum.inr ⟨j, i⟩)) ∈
      Submodule.span ℝ (Set.range (fun a i => ((b j a : J j → ℚ) i : ℝ)))) ↔
      ∀ c ∈ cs, c.member point := by
  have hspan (j : Fin m) :
      Submodule.span ℝ (Set.range (fun a i => ((b j a : J j → ℚ) i : ℝ))) =
        ⨅ k : Fin cs.length, realRationalCoordinateSpan ((cs.get k).rationalSpace j) :=
    realRationalCoordinateSpan_iInf_basis
      (fun k : Fin cs.length => (cs.get k).rationalSpace j) (b j)
  simp_rw [hspan, Submodule.mem_iInf]
  constructor
  · intro h c hc
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp hc
    apply (constraint_realSpaces_member_iff c point).mp
    intro j
    simpa only [hk] using h j k
  · intro h j k
    exact (constraint_realSpaces_member_iff (cs.get k) point).mpr
      (h _ (List.get_mem _ _)) j

theorem RationalTaggedConstraintCertificate.exists_bounded_tag_bases {X : Type*}
    {Kinitial K : Set ((X ⊕ (Σ j, J j)) → ℝ)} {p : ℝ} {Cblocks : ℕ}
    (hcert : RationalTaggedConstraintCertificate J Kinitial K p Cblocks)
    (hp : 0 ≤ p) (hdim : ∀ j, (Fintype.card (J j) : ℝ) ≤ p)
    (hblocks : (Cblocks : ℝ) ≤ p) :
    ∃ (W : ∀ j, Submodule ℚ (J j → ℚ)) (n : Fin m → ℕ)
      (b : ∀ j, Basis (Fin (n j)) ℚ (W j)),
      (∀ j, n j ≤ Fintype.card (J j)) ∧
      (∀ j a i, rationalLogHeight ((b j a : J j → ℚ) i) ≤ ((p + 2) ^ 2 + 2) ^ 63) ∧
      K = Kinitial ∩ {point | ∀ j, (fun i => point (Sum.inr ⟨j, i⟩)) ∈
        Submodule.span ℝ (Set.range (fun a i => ((b j a : J j → ℚ) i : ℝ)))} := by
  classical
  obtain ⟨cs, hlen, hbudget, hK⟩ := hcert
  have hl : (cs.length : ℝ) ≤ p := (Nat.cast_le.mpr hlen).trans hblocks
  choose n hn b hb using fun j =>
    exists_rationalTagConstraintList_basis cs j hp (hdim j) hl hbudget
  refine ⟨rationalTagConstraintIntersection cs, n, b, hn, hb, ?_⟩
  rw [hK]
  ext point
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq,
    rationalTagConstraintList_basis_member_iff cs n b point]

theorem RationalTaggedConstraintCertificate.exists_bounded_tag_bases_univ {X : Type*}
    {K : Set ((X ⊕ (Σ j, J j)) → ℝ)} {p : ℝ} {Cblocks : ℕ}
    (hcert : RationalTaggedConstraintCertificate J Set.univ K p Cblocks)
    (hp : 0 ≤ p) (hdim : ∀ j, (Fintype.card (J j) : ℝ) ≤ p)
    (hblocks : (Cblocks : ℝ) ≤ p) :
    ∃ (W : ∀ j, Submodule ℚ (J j → ℚ)) (n : Fin m → ℕ)
      (b : ∀ j, Basis (Fin (n j)) ℚ (W j)),
      (∀ j, n j ≤ Fintype.card (J j)) ∧
      (∀ j a i, rationalLogHeight ((b j a : J j → ℚ) i) ≤ ((p + 2) ^ 2 + 2) ^ 63) ∧
      K = {point | ∀ j, (fun i => point (Sum.inr ⟨j, i⟩)) ∈
        Submodule.span ℝ (Set.range (fun a i => ((b j a : J j → ℚ) i : ℝ)))} := by
  obtain ⟨W, n, b, hn, hb, hK⟩ := hcert.exists_bounded_tag_bases hp hdim hblocks
  exact ⟨W, n, b, hn, hb, by simpa only [Set.univ_inter] using hK⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RationalTagConstraintChartBasis
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped TensorProduct

variable {κ V : Type*} [AddCommGroup V] [Module ℚ V]
  (K : Submodule ℚ V) (b : Basis κ ℚ K)

noncomputable def realSubmoduleBasis : Basis κ ℝ (K.baseChange ℝ) :=
  (b.baseChange ℝ).map (realificationSubmoduleEquiv K)

theorem realSubmoduleBasis_coe (i : κ) :
    (realSubmoduleBasis K b i : ℝ ⊗[ℚ] V) = (1 : ℝ) ⊗ₜ[ℚ] (b i : V) := by
  rw [realSubmoduleBasis, Basis.map_apply, Basis.baseChange_apply, realificationSubmoduleEquiv_tmul]

variable [Fintype κ]

noncomputable def realSubmoduleParameterization : (κ → ℝ) ≃ₗ[ℝ] K.baseChange ℝ :=
  (realSubmoduleBasis K b).equivFun.symm

theorem realSubmoduleParameterization_basis (i : κ) :
    realSubmoduleParameterization K b (Pi.basisFun ℝ κ i) = realSubmoduleBasis K b i := by
  classical
  apply (realSubmoduleBasis K b).equivFun.injective
  rw [realSubmoduleParameterization, LinearEquiv.apply_symm_apply]
  ext j
  simp [Pi.basisFun_apply, Pi.single_apply, eq_comm]

end Erdos3

end

section

namespace Erdos3

theorem exists_rational_matrix_of_grid_columns {ι κ : Type*}
    (B : Matrix ι κ ℝ) (l : ℕ) (hl : 0 < l)
    (hB : ∀ j, B.col j ∈ realDenominatorGrid l) :
    ∃ Q : Matrix ι κ ℚ, (∀ j, Q.col j ∈ denominatorGrid l) ∧
      ∀ j, (fun i => (Q i j : ℝ)) = B.col j := by
  choose q hq he using fun j => realDenominatorGrid_exists_rational l hl (B.col j) (hB j)
  exact ⟨fun i j => q j i, hq, he⟩

theorem basis_projection_range_eq_span {E ι κ : Type*}
    [AddCommGroup E] [Module ℝ E] (b : Module.Basis κ ℝ E)
    (P : E →ₗ[ℝ] (ι → ℝ)) :
    LinearMap.range P = Submodule.span ℝ (Set.range (fun j => P (b j))) := by
  rw [← Submodule.map_top, ← b.span_eq, Submodule.map_span, ← Set.range_comp]
  rfl

theorem exists_rational_basis_projection {E ι κ : Type*}
    [AddCommGroup E] [Module ℝ E] (b : Module.Basis κ ℝ E)
    (P : E →ₗ[ℝ] (ι → ℝ)) (l : ℕ) (hl : 0 < l)
    (hgrid : ∀ j, P (b j) ∈ realDenominatorGrid l) :
    ∃ Q : Matrix ι κ ℚ, (∀ j, Q.col j ∈ denominatorGrid l) ∧
      (∀ j, (fun i => (Q i j : ℝ)) = P (b j)) ∧
      LinearMap.range P = Submodule.span ℝ (Set.range (fun j => fun i => (Q i j : ℝ))) := by
  obtain ⟨Q, hQ, he⟩ := exists_rational_matrix_of_grid_columns
    (Matrix.of (fun i j => P (b j) i)) l hl hgrid
  refine ⟨Q, hQ, he, ?_⟩
  rw [basis_projection_range_eq_span b P]
  congr 2
  funext j
  exact (he j).symm

end Erdos3

end

section

namespace Erdos3

theorem exists_bounded_normalized_rational_image_basis {E ι : Type*} {k : ℕ}
    [AddCommGroup E] [Module ℝ E]
    (b : Module.Basis (Fin k) ℝ E) (P : E →ₗ[ℝ] (ι → ℝ))
    (l : ℕ) (hl : 0 < l) (hgrid : ∀ j, P (b j) ∈ realDenominatorGrid l)
    (p : Fin k → ι) (hp : (Matrix.of (fun i j => P (b j) (p i))).det ≠ 0)
    (C : ℝ) (hminor : ∀ q : Fin k → ι, |(Matrix.of (fun i j => P (b j) (q i))).det| ≤ C) :
    ∃ Q : Matrix ι (Fin k) ℚ,
      LinearIndependent ℚ Q.col ∧ LinearIndependent ℝ (Q.map (Rat.castHom ℝ)).col ∧
      (∀ i j, RationalHeightLE (Q i j) (Nat.ceil (C * (l : ℝ) ^ k))) ∧
      LinearMap.range P = Submodule.span ℝ (Set.range (Q.map (Rat.castHom ℝ)).col) := by
  let H := Matrix.of (fun i j => P (b j) i)
  obtain ⟨Q, hQ, hheight, hidentity⟩ :=
    exists_bounded_rational_row_normalization H l hl hgrid p hp C hminor
  have hrealidentity : (Q.map (Rat.castHom ℝ)).submatrix p id = 1 := by
    have h := congrArg (fun M : Matrix (Fin k) (Fin k) ℚ => M.map (Rat.castHom ℝ)) hidentity
    rw [Matrix.map_one _ (map_zero _) (map_one _)] at h
    calc
      _ = (Q.submatrix p id).map (Rat.castHom ℝ) := rfl
      _ = 1 := h
  refine ⟨Q, independent_columns_of_identity_minor Q p hidentity,
    independent_columns_of_identity_minor _ p hrealidentity, hheight, ?_⟩
  rw [hQ, row_normalization_col_span H p hp]
  exact basis_projection_range_eq_span b P

end Erdos3

end

section

namespace Erdos3

theorem exists_bounded_rational_projection_lift
    {E F α β : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype α] {k : ℕ}
    (b : Module.Basis (Fin k) ℝ E) (P : E →ₗ[ℝ] (α → ℝ))
    (hP : Function.Injective P) (g : E →ₗ[ℝ] (β → ℝ))
    (e : α → β) (hhor : ∀ v i, g v (e i) = P v i)
    (W : (β → ℝ) →ₗ[ℝ] F) (C : ℝ)
    (hbound : ∀ v, ‖W (g v)‖ ≤ C * ‖P v‖)
    (B : Matrix β (Fin k) ℝ) (hB : ∀ i j, B i j = g (b j) i)
    (p : Fin k → α) (hp : (B.submatrix (e ∘ p) id).det ≠ 0)
    (Q : Matrix β (Fin k) ℚ)
    (hQ : Q.map (Rat.castHom ℝ) = B * (B.submatrix (e ∘ p) id)⁻¹)
    (hQid : Q.submatrix (e ∘ p) id = 1) :
    let QH := Q.submatrix e id
    ∃ R : LinearMap.range P →ₗ[ℝ] (β → ℝ),
      (∀ x i, R x (e i) = x.val i) ∧
      (∀ x, ‖W (R x)‖ ≤ C * ‖x‖) ∧
      (∀ v, R ⟨P v, v, rfl⟩ = g v) ∧
      LinearMap.range P = Submodule.span ℝ (Set.range (QH.map (Rat.castHom ℝ)).col) ∧
      LinearIndependent ℝ (QH.map (Rat.castHom ℝ)).col ∧
      LinearIndependent ℚ QH.col ∧
      (∀ j, ∃ x : LinearMap.range P,
        x.val = (QH.map (Rat.castHom ℝ)).col j ∧ R x = (Q.map (Rat.castHom ℝ)).col j) := by
  let J := (LinearEquiv.ofInjective P hP).symm.toLinearMap
  have hJ (x : LinearMap.range P) : P (J x) = x.val :=
    congrArg Subtype.val ((LinearEquiv.ofInjective P hP).apply_symm_apply x)
  let R := g.comp J
  let H := B.submatrix e id
  let QH := Q.submatrix e id
  have hHcol : H.col = fun j => P (b j) := by
    funext j i
    exact (hB (e i) j).trans (hhor (b j) i)
  have hQH : QH.map (Rat.castHom ℝ) = H * (H.submatrix p id)⁻¹ := by
    ext i j
    exact congrArg (fun M : Matrix β (Fin k) ℝ => M (e i) j) hQ
  have hQHid : QH.submatrix p id = 1 := hQid
  have hrealid : (QH.map (Rat.castHom ℝ)).submatrix p id = 1 := by
    rw [hQH]
    exact row_normalization_submatrix H p hp
  refine ⟨R, ?_, ?_, ?_, ?_, independent_columns_of_identity_minor _ p hrealid,
    independent_columns_of_identity_minor QH p hQHid, ?_⟩
  · intro x i
    exact (hhor (J x) i).trans (congrFun (hJ x) i)
  · intro x
    have h := hbound (J x)
    rw [hJ x] at h
    exact h
  · intro v
    have h : J ⟨P v, v, rfl⟩ = v := hP (hJ ⟨P v, v, rfl⟩)
    change g (J ⟨P v, v, rfl⟩) = g v
    rw [h]
  · change LinearMap.range P = Submodule.span ℝ (Set.range (QH.map (Rat.castHom ℝ)).col)
    rw [hQH, row_normalization_col_span H p hp, hHcol]
    exact basis_projection_range_eq_span b P
  · intro j
    obtain ⟨v, hv⟩ := exists_normalized_basis_vector b g B hB
      (B.submatrix (e ∘ p) id)⁻¹ j
    have hv' : g v = (Q.map (Rat.castHom ℝ)).col j := by
      rw [hQ]
      exact hv
    let x : LinearMap.range P := ⟨P v, v, rfl⟩
    refine ⟨x, ?_, ?_⟩
    · funext i
      exact (hhor v i).symm.trans (congrFun hv' (e i))
    · have hx : J x = v := hP (hJ x)
      change g (J x) = _
      rw [hx]
      exact hv'

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct

variable {ι κ V : Type*} [Fintype ι] [AddCommGroup V] [Module ℚ V]
  (e : Basis ι ℚ V) (K : Submodule ℚ V) (b : Basis κ ℚ K)

noncomputable def submoduleBasisMatrix : Matrix ι κ ℚ :=
  fun i j => e.repr (b j).val i

theorem realSubmoduleBasis_matrix_coordinates (j : κ) :
    (e.baseChange ℝ).equivFun (realSubmoduleBasis K b j).val =
      ((submoduleBasisMatrix e K b).map (Rat.castHom ℝ)).col j := by
  funext i
  rw [Basis.equivFun_apply, realSubmoduleBasis_coe, Basis.baseChange_repr_tmul]
  simp [submoduleBasisMatrix, Matrix.col, Algebra.smul_def]

theorem realSubmoduleBasis_matrix_span :
    Submodule.span ℝ (Set.range ((submoduleBasisMatrix e K b).map (Rat.castHom ℝ)).col) =
      (K.baseChange ℝ).map (e.baseChange ℝ).equivFun.toLinearMap := by
  let f := (e.baseChange ℝ).equivFun.toLinearMap.comp (K.baseChange ℝ).subtype
  have he : (f ∘ realSubmoduleBasis K b) =
      ((submoduleBasisMatrix e K b).map (Rat.castHom ℝ)).col := by
    funext j
    exact realSubmoduleBasis_matrix_coordinates e K b j
  have hs := congrArg (fun U : Submodule ℝ (K.baseChange ℝ) => U.map f)
    (realSubmoduleBasis K b).span_eq
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, he] at hs
  exact hs.trans (by simp only [f, LinearMap.range_comp, Submodule.range_subtype])

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct

variable {B I : Type*} [Fintype B]
  (U : Submodule ℚ (B → ℚ)) (b : Basis I ℚ U)

noncomputable def rationalCoordinateRealBasis : Basis I ℝ (realRationalCoordinateSpan U) :=
  (realSubmoduleBasis U b).map (realRationalCoordinateEquiv.submoduleMap (U.baseChange ℝ))

@[simp] theorem rationalCoordinateRealBasis_apply (i : I) (j : B) :
    (rationalCoordinateRealBasis U b i : B → ℝ) j = ((b i : B → ℚ) j : ℝ) := by
  change realRationalCoordinateEquiv (realSubmoduleBasis U b i : ℝ ⊗[ℚ] (B → ℚ)) j = _
  rw [realSubmoduleBasis_coe, realRationalCoordinateEquiv_tmul, one_mul]

theorem realRationalCoordinateSpan_basis :
    Submodule.span ℝ (Set.range (fun i j => ((b i : B → ℚ) j : ℝ))) =
      realRationalCoordinateSpan U := by
  have hb : Submodule.span ℚ (Set.range (fun i => (b i : B → ℚ))) = U := by
    change Submodule.span ℚ (Set.range (U.subtype ∘ b)) = U
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq,
      Submodule.map_top, Submodule.range_subtype]
  exact (realRationalCoordinateSpan_span (fun i => (b i : B → ℚ))).symm.trans
    (congrArg realRationalCoordinateSpan hb)

end Erdos3

end

section

namespace Erdos3

theorem euclideanDerivative_bounded_horizontal_basis
    {σ : Type*} [Fintype σ] {m : ℕ}
    (T : σ → ℝ) (hT : ∀ i, T i ≠ 0)
    (scale : Fin m → ℝ) (hscale : ∀ j, 1 ≤ scale j)
    (Y : (σ → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (A : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ))
    (hA : ∀ i j, i < j → (LinearMap.toMatrix' A.toLinearMap) i j = 0)
    (hdiag : ∀ i, (LinearMap.toMatrix' A.toLinearMap) i i = 1)
    (l : ℕ) (hl : 0 < l) (R : ℝ) (a : ℕ) (ha : a ≤ m) (Tmin C : ℝ)
    (hscalehor : ∀ j, j.val < a → scale j = 1)
    (hblock : ∀ i j, i.val < a → j.val < a →
      (LinearMap.toMatrix' A.toLinearMap) i j = (1 : Matrix (Fin m) (Fin m) ℝ) i j)
    (hfar : ∀ i, a ≤ i.val → Tmin ≤ scale i) (hlarge : C * (l : ℝ) ^ m < Tmin) :
    let hs0 : ∀ j, scale j ≠ 0 := fun j => (lt_of_lt_of_le zero_lt_one (hscale j)).ne'
    let Λ := euclideanDerivativeLattice T hT scale hs0 Y A l hl
    let Z := shortVectorSpan Λ R
    let π := (euclideanDerivativeShiftMap T hT).comp Z.subtype
    let V := LinearMap.ker π
    let L := latticeKernel (shortVectorLattice Λ R) π
    let P := (euclideanHorizontalProjection a ha).comp (Z.subtype.comp V.subtype)
    let k := Module.finrank ℝ V
    ZLattice.covolume L (MeasureTheory.volume (α := V)) ≤ C →
      Function.Injective P ∧ ∃ Q : Matrix (Fin a) (Fin k) ℚ,
        LinearIndependent ℚ Q.col ∧ LinearIndependent ℝ (Q.map (Rat.castHom ℝ)).col ∧
        (∀ i j, RationalHeightLE (Q i j) (Nat.ceil (C * (l : ℝ) ^ k))) ∧
        LinearMap.range P = Submodule.span ℝ (Set.range (Q.map (Rat.castHom ℝ)).col) := by
  let hs0 : ∀ j, scale j ≠ 0 := fun j => (lt_of_lt_of_le zero_lt_one (hscale j)).ne'
  let Λ := euclideanDerivativeLattice T hT scale hs0 Y A l hl
  let Z := shortVectorSpan Λ R
  let π := (euclideanDerivativeShiftMap T hT).comp Z.subtype
  let V := LinearMap.ker π
  let L := latticeKernel (shortVectorLattice Λ R) π
  let P := (euclideanHorizontalProjection a ha).comp (Z.subtype.comp V.subtype)
  dsimp only
  intro hupper
  have hinj : Function.Injective P := euclideanDerivative_horizontal_injective
    T hT scale hscale Y A hA hdiag l hl R a ha Tmin C hscalehor hblock hfar hlarge hupper
  refine ⟨hinj, ?_⟩
  let : IsZLattice ℝ L := euclideanDerivative_vertical_lattice_full T hT scale hs0 Y A l hl R
  obtain ⟨b, B, _, hgrid, hrep, p, _, hdet⟩ := euclideanDerivative_horizontal_basis_data
    T hT scale hscale Y A hA hdiag l hl R a ha Tmin C hfar hlarge hupper
  let bR := b.ofZLatticeBasis ℝ L
  let f : V →ₗᵢ[ℝ] EuclideanSpace ℝ (σ ⊕ Fin m) := Z.subtypeₗᵢ.comp V.subtypeₗᵢ
  let e : Fin a → σ ⊕ Fin m := fun i => Sum.inr (Fin.castLE ha i)
  have he : Function.Injective e := by
    intro i j hij
    have h : Fin.castLE ha i = Fin.castLE ha j := Sum.inr.inj hij
    exact Fin.ext (congrArg (fun u : Fin m => u.val) h)
  have hcoord (j) (i : Fin a) : P (bR j) i = B (Fin.castLE ha i) j := by
    simp only [bR, Module.Basis.ofZLatticeBasis_apply]
    change (b j).val.val.val (Sum.inr (Fin.castLE ha i)) = B (Fin.castLE ha i) j
    rw [hrep]
    exact euclideanVerticalMap_horizontal scale hs0 hscalehor A hA hblock (B.col j)
      (Fin.castLE ha i) i.isLt
  have hPgrid (j) : P (bR j) ∈ realDenominatorGrid l := by
    obtain ⟨z, hz⟩ := hgrid j
    refine ⟨fun i => z (Fin.castLE ha i), ?_⟩
    funext i
    change (z (Fin.castLE ha i) : ℝ) = (l : ℝ) * P (bR j) i
    rw [hcoord]
    exact congrFun hz (Fin.castLE ha i)
  have hp : (Matrix.of (fun i j => P (bR j) (p i))).det ≠ 0 := by
    have hm : Matrix.of (fun i j => P (bR j) (p i)) = B.submatrix (Fin.castLE ha ∘ p) id := by
      ext i j
      exact hcoord j (p i)
    rw [hm]
    exact hdet
  apply exists_bounded_normalized_rational_image_basis bR P l hl hPgrid p hp C
  let H := Matrix.of (fun i j => P (bR j) i)
  have hH (i j) : H i j = f (b j).val (e i) := by
    simp only [H, Matrix.of_apply, bR, Module.Basis.ofZLatticeBasis_apply]
    rfl
  intro q
  exact (lattice_projection_all_minors_bound L b f e he H hH q).trans hupper

end Erdos3

end

section

namespace Erdos3

theorem euclideanDerivative_rational_lift_matrix_data
    {σ : Type*} [Fintype σ] {m : ℕ}
    (T : σ → ℝ) (hT : ∀ i, T i ≠ 0)
    (scale : Fin m → ℝ) (hscale : ∀ j, 1 ≤ scale j)
    (Y : (σ → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (A : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ))
    (hA : ∀ i j, i < j → (LinearMap.toMatrix' A.toLinearMap) i j = 0)
    (hdiag : ∀ i, (LinearMap.toMatrix' A.toLinearMap) i i = 1)
    (l : ℕ) (hl : 0 < l) (R : ℝ) (a : ℕ) (ha : a ≤ m) (Tmin C : ℝ)
    (hscalehor : ∀ j, j.val < a → scale j = 1)
    (hblock : ∀ i j, i.val < a → j.val < a →
      (LinearMap.toMatrix' A.toLinearMap) i j = (1 : Matrix (Fin m) (Fin m) ℝ) i j)
    (hfar : ∀ i, a ≤ i.val → Tmin ≤ scale i) (hlarge : C * (l : ℝ) ^ m < Tmin) :
    let hs0 : ∀ j, scale j ≠ 0 := fun j => (lt_of_lt_of_le zero_lt_one (hscale j)).ne'
    let Λ := euclideanDerivativeLattice T hT scale hs0 Y A l hl
    let Z := shortVectorSpan Λ R
    let π := (euclideanDerivativeShiftMap T hT).comp Z.subtype
    let V := LinearMap.ker π
    let L := latticeKernel (shortVectorLattice Λ R) π
    let k := Module.finrank ℝ V
    ZLattice.covolume L (MeasureTheory.volume (α := V)) ≤ C →
      ∃ b : Module.Basis (Fin k) ℤ L, ∃ B : Matrix (Fin m) (Fin k) ℝ,
        ∃ p : Fin k → Fin a,
          (∀ j, B.col j ∈ realDenominatorGrid l) ∧
          (∀ j, (b j).val.val.val = euclideanVerticalMap scale hs0 A (B.col j)) ∧
          (B.submatrix (Fin.castLE ha ∘ p) id).det ≠ 0 ∧
          ∃ D : ℕ, 0 < D ∧ D ≤ Nat.ceil (C * (l : ℝ) ^ k) ∧
            ∃ Q : Matrix (Fin m) (Fin k) ℚ,
              (∀ j, Q.col j ∈ denominatorGrid D) ∧
              Q.map (Rat.castHom ℝ) = B * (B.submatrix (Fin.castLE ha ∘ p) id)⁻¹ ∧
              Q.submatrix (Fin.castLE ha ∘ p) id = 1 ∧
              (∀ i j, RationalHeightLE (Q (Fin.castLE ha i) j)
                (Nat.ceil (C * (l : ℝ) ^ k))) := by
  let hs0 : ∀ j, scale j ≠ 0 := fun j => (lt_of_lt_of_le zero_lt_one (hscale j)).ne'
  let Λ := euclideanDerivativeLattice T hT scale hs0 Y A l hl
  let Z := shortVectorSpan Λ R
  let π := (euclideanDerivativeShiftMap T hT).comp Z.subtype
  let V := LinearMap.ker π
  let L := latticeKernel (shortVectorLattice Λ R) π
  dsimp only
  intro hupper
  let : IsZLattice ℝ L := euclideanDerivative_vertical_lattice_full T hT scale hs0 Y A l hl R
  obtain ⟨b, B, _, hgrid, hrep, p, _, hdet⟩ := euclideanDerivative_horizontal_basis_data
    T hT scale hscale Y A hA hdiag l hl R a ha Tmin C hfar hlarge hupper
  refine ⟨b, B, p, hgrid, hrep, hdet, ?_⟩
  apply exists_partially_bounded_grid_normalization B l hl hgrid (Fin.castLE ha) p hdet C
  let f : V →ₗᵢ[ℝ] EuclideanSpace ℝ (σ ⊕ Fin m) := Z.subtypeₗᵢ.comp V.subtypeₗᵢ
  let e : Fin a → σ ⊕ Fin m := fun i => Sum.inr (Fin.castLE ha i)
  have he : Function.Injective e := by
    intro i j hij
    have h : Fin.castLE ha i = Fin.castLE ha j := Sum.inr.inj hij
    exact Fin.ext (congrArg (fun u : Fin m => u.val) h)
  let H := B.submatrix (Fin.castLE ha) id
  have hH (i j) : H i j = f (b j).val (e i) := by
    change B (Fin.castLE ha i) j = (b j).val.val.val (Sum.inr (Fin.castLE ha i))
    rw [hrep]
    exact (euclideanVerticalMap_horizontal scale hs0 hscalehor A hA hblock (B.col j)
      (Fin.castLE ha i) i.isLt).symm
  intro q
  exact (lattice_projection_all_minors_bound L b f e he H hH q).trans hupper

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open Module

variable {m : ℕ} {J : Fin m → Type*}

noncomputable def rationalTagChartMatrix
    (W : ∀ j, Submodule ℚ (J j → ℚ)) (n : Fin m → ℕ)
    (b : ∀ j, Basis (Fin (n j)) ℚ (W j)) :
    (Σ j, Fin (n j)) → (Σ j, J j) → ℚ :=
  fun a x => (Pi.single (M := fun j => J j → ℚ) a.1
    (b a.1 a.2 : J a.1 → ℚ)) x.1 x.2

theorem rationalTagChartMatrix_same
    (W : ∀ j, Submodule ℚ (J j → ℚ)) (n : Fin m → ℕ)
    (b : ∀ j, Basis (Fin (n j)) ℚ (W j)) (j : Fin m) (a : Fin (n j)) (i : J j) :
    rationalTagChartMatrix W n b ⟨j, a⟩ ⟨j, i⟩ = (b j a : J j → ℚ) i := by
  simp [rationalTagChartMatrix]

theorem rationalTagChartMatrix_of_ne
    (W : ∀ j, Submodule ℚ (J j → ℚ)) (n : Fin m → ℕ)
    (b : ∀ j, Basis (Fin (n j)) ℚ (W j)) (a : Σ j, Fin (n j)) (x : Σ j, J j)
    (h : x.1 ≠ a.1) : rationalTagChartMatrix W n b a x = 0 := by
  simp [rationalTagChartMatrix, Pi.single_eq_of_ne h]

theorem rationalTagChartMatrix_height
    (W : ∀ j, Submodule ℚ (J j → ℚ)) (n : Fin m → ℕ)
    (b : ∀ j, Basis (Fin (n j)) ℚ (W j)) {P : ℝ} (hP : 0 ≤ P)
    (hb : ∀ j a i, rationalLogHeight ((b j a : J j → ℚ) i) ≤ P) :
    ∀ a x, rationalLogHeight (rationalTagChartMatrix W n b a x) ≤ P := by
  rintro ⟨j, a⟩ ⟨k, i⟩
  by_cases h : k = j
  · subst k
    rw [rationalTagChartMatrix_same]
    exact hb j a i
  · rw [rationalTagChartMatrix_of_ne W n b ⟨j, a⟩ ⟨k, i⟩ h]
    simpa [rationalLogHeight] using hP

theorem RationalTaggedConstraintCertificate.exists_bounded_chart_tag_basis {X : Type*}
    [∀ j, Fintype (J j)]
    {K : Set ((X ⊕ (Σ j, J j)) → ℝ)} {p : ℝ} {Cblocks : ℕ}
    (hcert : RationalTaggedConstraintCertificate J Set.univ K p Cblocks)
    (hp : 0 ≤ p) (hdim : ∀ j, (Fintype.card (J j) : ℝ) ≤ p)
    (hblocks : (Cblocks : ℝ) ≤ p) :
    ∃ (n : Fin m → ℕ) (Ktag : Submodule ℝ ((Σ j, J j) → ℝ))
      (b : Basis (Σ j, Fin (n j)) ℝ Ktag)
      (matrix : (Σ j, Fin (n j)) → (Σ j, J j) → ℚ),
      (∀ j, n j ≤ Fintype.card (J j)) ∧
      (∀ a x, (b a : (Σ j, J j) → ℝ) x = (matrix a x : ℝ)) ∧
      (∀ a x, x.1 ≠ a.1 → matrix a x = 0) ∧
      (∀ a x, rationalLogHeight (matrix a x) ≤ ((p + 2) ^ 2 + 2) ^ 63) ∧
      K = {point | (fun x => point (Sum.inr x)) ∈ Ktag} ∧
      ∀ (U : ∀ j, Submodule ℝ (J j → ℝ)),
        (∀ point, (∀ j, (fun i => point (Sum.inr ⟨j, i⟩)) ∈ U j) → point ∈ K) →
        ∀ v : (Σ j, J j) → ℝ, (∀ j, (fun i => v ⟨j, i⟩) ∈ U j) → v ∈ Ktag := by
  classical
  obtain ⟨W, n, b, hn, hb, hK⟩ := hcert.exists_bounded_tag_bases_univ hp hdim hblocks
  let R := fun j => realRationalCoordinateSpan (W j)
  let br := fun j => rationalCoordinateRealBasis (W j) (b j)
  let Ktag := taggedSubmodule R
  let basis : Basis (Σ j, Fin (n j)) ℝ Ktag := taggedSubmoduleBasis R br
  let matrix := rationalTagChartMatrix W n b
  have hentry (a : Σ j, Fin (n j)) (x : Σ j, J j) :
      (basis a : (Σ j, J j) → ℝ) x = (matrix a x : ℝ) := by
    rcases a with ⟨j, a⟩
    rcases x with ⟨k, i⟩
    by_cases h : k = j
    · subst k
      change ((taggedSubmoduleBasis R br ⟨j, a⟩ : (Σ j, J j) → ℝ) ⟨j, i⟩) = _
      rw [taggedSubmoduleBasis_same]
      dsimp only [matrix]
      rw [rationalTagChartMatrix_same]
      exact rationalCoordinateRealBasis_apply (W j) (b j) a i
    · rw [show (basis ⟨j, a⟩ : (Σ j, J j) → ℝ) ⟨k, i⟩ = 0 from
        taggedSubmoduleBasis_of_ne R br j a k i h]
      rw [show matrix ⟨j, a⟩ ⟨k, i⟩ = 0 from
        rationalTagChartMatrix_of_ne W n b ⟨j, a⟩ ⟨k, i⟩ h, Rat.cast_zero]
  have htag : K = {point | (fun x => point (Sum.inr x)) ∈ Ktag} := by
    rw [hK]
    ext point
    change (∀ j, (fun i => point (Sum.inr ⟨j, i⟩)) ∈
      Submodule.span ℝ (Set.range (fun a i => ((b j a : J j → ℚ) i : ℝ)))) ↔
      ∀ j, (fun i => point (Sum.inr ⟨j, i⟩)) ∈ realRationalCoordinateSpan (W j)
    simp_rw [realRationalCoordinateSpan_basis]
  refine ⟨n, Ktag, basis, matrix, hn, hentry,
    rationalTagChartMatrix_of_ne W n b,
    rationalTagChartMatrix_height W n b (by positivity) hb, htag, ?_⟩
  intro U hret v hv
  have hpoint := hret (Sum.elim (fun _ : X => (0 : ℝ)) v) (by simpa using hv)
  simpa only [htag, Set.mem_ofPred_eq, Sum.elim_inr] using hpoint

theorem retained_tag_polynomial_coefficients_mem {X V : Type*}
    (K : Set ((X ⊕ (Σ j, J j)) → ℝ)) (Ktag : Submodule ℝ ((Σ j, J j) → ℝ))
    (hK : K = {point | (fun x => point (Sum.inr x)) ∈ Ktag})
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (hret : ∀ point, (∀ j, (fun i => point (Sum.inr ⟨j, i⟩)) ∈ U j) → point ∈ K)
    (A : (Σ j, J j) → MvPolynomial V ℝ)
    (hA : ∀ α j, (fun i => (A ⟨j, i⟩).coeff α) ∈ U j) :
    ∀ α, (fun x => (A x).coeff α) ∈ Ktag := by
  intro α
  have h := hret (Sum.elim (fun _ : X => (0 : ℝ)) (fun x => (A x).coeff α))
    (by simpa using hA α)
  simpa only [hK, Set.mem_ofPred_eq, Sum.elim_inr] using h

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.DerivativeHorizontalLifts
noncomputable section
namespace OAI

section

namespace Erdos3

structure RationalHorizontalLift {E : Type*} [AddCommGroup E] [Module ℝ E]
    {m a : ℕ} (k : ℕ) (P : E →ₗ[ℝ] (Fin a → ℝ)) (ha : a ≤ m)
    (A : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)) (scale : Fin m → ℝ)
    (normBound : ℝ) (heightBound : ℕ) where
  denominator : ℕ
  denominator_pos : 0 < denominator
  denominator_le : denominator ≤ heightBound
  basisMatrix : Matrix (Fin a) (Fin k) ℚ
  basis_height : ∀ i j, RationalHeightLE (basisMatrix i j) heightBound
  independent_rat : LinearIndependent ℚ basisMatrix.col
  independent_real : LinearIndependent ℝ (basisMatrix.map (Rat.castHom ℝ)).col
  span_eq : LinearMap.range P =
    Submodule.span ℝ (Set.range (basisMatrix.map (Rat.castHom ℝ)).col)
  rationalLift : LinearMap.range P →ₗ[ℝ] (Fin m → ℝ)
  geometricLift : LinearMap.range P →ₗ[ℝ] (Fin m → ℝ)
  factorization : geometricLift = A.toLinearMap.comp rationalLift
  rational_horizontal : ∀ x i, rationalLift x (Fin.castLE ha i) = x.val i
  geometric_horizontal : ∀ x i, geometricLift x (Fin.castLE ha i) = x.val i
  norm_scaled : ∀ x,
    ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (fun j => scale j * geometricLift x j)‖ ≤
      normBound * ‖x‖
  rational_on_basis : ∀ j, ∃ x : LinearMap.range P,
    x.val = (basisMatrix.map (Rat.castHom ℝ)).col j ∧
    rationalLift x ∈ realDenominatorGrid denominator

end Erdos3

end

section

namespace Erdos3

theorem exists_basis_linear_lift {K E F G ι : Type*} [Field K]
    [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    [AddCommGroup G] [Module K G]
    (b : Module.Basis ι K E) (f : E →ₗ[K] F) (W : G →ₗ[K] F)
    (v : ι → G) (hrep : ∀ j, f (b j) = W (v j)) :
    ∃ g : E →ₗ[K] G, (∀ j, g (b j) = v j) ∧ W.comp g = f := by
  refine ⟨b.constr K v, fun j => b.constr_basis K v j, ?_⟩
  apply b.ext
  intro j
  change W ((b.constr K v) (b j)) = f (b j)
  rw [Module.Basis.constr_basis]
  exact (hrep j).symm

theorem euclideanVerticalMap_norm_eq {σ κ : Type*} [Fintype σ] [Fintype κ]
    (scale : κ → ℝ) (hscale : ∀ j, scale j ≠ 0)
    (A : (κ → ℝ) ≃ₗ[ℝ] (κ → ℝ)) (x : κ → ℝ) :
    ‖euclideanVerticalMap (σ := σ) scale hscale A x‖ =
      ‖(EuclideanSpace.equiv κ ℝ).symm (fun j => scale j * A x j)‖ := by
  have hs : ‖euclideanVerticalMap (σ := σ) scale hscale A x‖ ^ 2 =
      ‖(EuclideanSpace.equiv κ ℝ).symm (fun j => scale j * A x j)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [Fintype.sum_sum_type, euclideanVerticalMap_apply_inl,
      euclideanVerticalMap_apply_inr, norm_zero, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero, zero_add]
    rfl
  nlinarith [norm_nonneg (euclideanVerticalMap (σ := σ) scale hscale A x),
    norm_nonneg ((EuclideanSpace.equiv κ ℝ).symm (fun j => scale j * A x j))]

end Erdos3

end

section

namespace Erdos3

theorem graph_derivative_decomposition
    {σ : Type*} [Fintype σ] {m a k : ℕ}
    (T : σ → ℝ) (hT : ∀ i, T i ≠ 0)
    (scale : Fin m → ℝ) (hs : ∀ j, scale j ≠ 0)
    (Y : (σ → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (A : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ))
    (Z : Submodule ℝ (EuclideanSpace ℝ (σ ⊕ Fin m)))
    (ha : a ≤ m) (N : ℝ) (H : ℕ) :
    let π := (euclideanDerivativeShiftMap T hT).comp Z.subtype
    let V := LinearMap.ker π
    let P := (euclideanHorizontalProjection a ha).comp (Z.subtype.comp V.subtype)
    ∀ (lifts : RationalHorizontalLift k P ha A scale N H),
      (∀ v : V, euclideanVerticalMap scale hs A (lifts.rationalLift ⟨P v, v, rfl⟩) = v.val.val) →
      ∀ (G : (σ → ℝ) →ₗ[ℝ] Z), (∀ y i, (G y).val (Sum.inl i) = y i) →
      ∀ (x : Z) (y : σ → ℝ) (r : Fin m → ℝ),
        (∀ j, x.val (Sum.inr j) = scale j * (Y y j - A r j)) →
        ∃ (s : Fin m → ℝ) (q : LinearMap.range P),
          Y y = s + A r + lifts.geometricLift q ∧
          ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (fun j => scale j * s j)‖ ≤
            ‖G (fun i => x.val (Sum.inl i))‖ := by
  let π := (euclideanDerivativeShiftMap T hT).comp Z.subtype
  let V := LinearMap.ker π
  let P := (euclideanHorizontalProjection a ha).comp (Z.subtype.comp V.subtype)
  dsimp only
  intro lifts hrecovers G hG x y r hx
  let w := G (fun i => x.val (Sum.inl i))
  let v : V := ⟨x - w, euclidean_graph_residual_mem_kernel T hT Z G hG x⟩
  let q : LinearMap.range P := ⟨P v, v, rfl⟩
  let s : Fin m → ℝ := fun j => w.val (Sum.inr j) / scale j
  have hscale (j) : scale j * s j = w.val (Sum.inr j) := mul_div_cancel₀ _ (hs j)
  have hS (j) : scale j * lifts.geometricLift q j =
      x.val (Sum.inr j) - w.val (Sum.inr j) := by
    calc
      _ = euclideanVerticalMap scale hs A (lifts.rationalLift q) (Sum.inr j) := by
        rw [lifts.factorization]
        rfl
      _ = v.val.val (Sum.inr j) := congrArg (fun z => z (Sum.inr j)) (hrecovers v)
      _ = _ := rfl
  refine ⟨s, q, ?_, ?_⟩
  · funext j
    change Y y j = s j + A r j + lifts.geometricLift q j
    apply mul_left_cancel₀ (hs j)
    nlinarith [hS j, hscale j, hx j]
  · have he : (fun j => scale j * s j) = fun j => w.val (Sum.inr j) := funext hscale
    rw [he]
    exact euclideanVerticalProjection_norm_le w.val

end Erdos3

end

section

namespace Erdos3

theorem assemble_rational_horizontal_lift
    {E σ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype σ]
    {m a k : ℕ} (b : Module.Basis (Fin k) ℝ E)
    (f : E →ₗᵢ[ℝ] EuclideanSpace ℝ (σ ⊕ Fin m))
    (P : E →ₗ[ℝ] (Fin a → ℝ)) (hPinj : Function.Injective P) (ha : a ≤ m)
    (hP : ∀ v i, P v i = f v (Sum.inr (Fin.castLE ha i)))
    (A : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ))
    (hAhor : ∀ x i, A x (Fin.castLE ha i) = x (Fin.castLE ha i))
    (scale : Fin m → ℝ) (hs0 : ∀ j, scale j ≠ 0)
    (hscalehor : ∀ i : Fin a, scale (Fin.castLE ha i) = 1)
    (B : Matrix (Fin m) (Fin k) ℝ)
    (hrep : ∀ j, f (b j) = euclideanVerticalMap scale hs0 A (B.col j))
    (p : Fin k → Fin a) (hp : (B.submatrix (Fin.castLE ha ∘ p) id).det ≠ 0)
    (Q : Matrix (Fin m) (Fin k) ℚ)
    (hQ : Q.map (Rat.castHom ℝ) = B * (B.submatrix (Fin.castLE ha ∘ p) id)⁻¹)
    (hQid : Q.submatrix (Fin.castLE ha ∘ p) id = 1)
    (D H : ℕ) (hD : 0 < D) (hDH : D ≤ H)
    (hgrid : ∀ j, Q.col j ∈ denominatorGrid D)
    (hheight : ∀ i j, RationalHeightLE (Q (Fin.castLE ha i) j) H)
    (N : ℝ) (hnorm : ∀ v, ‖v‖ ≤ N * ‖P v‖) :
    ∃ lifts : RationalHorizontalLift k P ha A scale N H,
      ∀ v, euclideanVerticalMap scale hs0 A (lifts.rationalLift ⟨P v, v, rfl⟩) = f v := by
  let W := euclideanVerticalMap (σ := σ) scale hs0 A
  obtain ⟨g, hgb, hgf⟩ := exists_basis_linear_lift b f.toLinearMap W B.col hrep
  have hW (v) : W (g v) = f v := LinearMap.congr_fun hgf v
  have hhor (v) (i : Fin a) : g v (Fin.castLE ha i) = P v i := by
    calc
      _ = A (g v) (Fin.castLE ha i) := (hAhor (g v) i).symm
      _ = W (g v) (Sum.inr (Fin.castLE ha i)) := by
        change _ = scale (Fin.castLE ha i) * A (g v) (Fin.castLE ha i)
        rw [hscalehor, one_mul]
      _ = f v (Sum.inr (Fin.castLE ha i)) := congrArg (fun z => z (Sum.inr (Fin.castLE ha i))) (hW v)
      _ = P v i := (hP v i).symm
  have hbound (v) : ‖W (g v)‖ ≤ N * ‖P v‖ := by
    rw [hW, f.norm_map]
    exact hnorm v
  have hB (i j) : B i j = g (b j) i := (congrFun (hgb j) i).symm
  obtain ⟨R, hRhor, hRbound, hRsection, hspan, hLIreal, hLIrat, hRbasis⟩ :=
    exists_bounded_rational_projection_lift b P hPinj g (Fin.castLE ha) hhor W N hbound
      B hB p hp Q hQ hQid
  refine ⟨{
    denominator := D
    denominator_pos := hD
    denominator_le := hDH
    basisMatrix := Q.submatrix (Fin.castLE ha) id
    basis_height := hheight
    independent_rat := hLIrat
    independent_real := hLIreal
    span_eq := hspan
    rationalLift := R
    geometricLift := A.toLinearMap.comp R
    factorization := rfl
    rational_horizontal := hRhor
    geometric_horizontal := ?_
    norm_scaled := ?_
    rational_on_basis := ?_
  }, ?_⟩
  · intro x i
    change A (R x) (Fin.castLE ha i) = x.val i
    rw [hAhor, hRhor]
  · intro x
    have h := hRbound x
    change ‖euclideanVerticalMap (σ := σ) scale hs0 A (R x)‖ ≤ N * ‖x‖ at h
    rw [euclideanVerticalMap_norm_eq] at h
    exact h
  · intro j
    obtain ⟨x, hx, hrx⟩ := hRbasis j
    refine ⟨x, hx, ?_⟩
    rw [hrx]
    exact (real_cast_mem_denominatorGrid_iff D (Q.col j)).mpr (hgrid j)
  · intro v
    change W (R ⟨P v, v, rfl⟩) = f v
    rw [hRsection]
    exact hW v

end Erdos3

end

section

namespace Erdos3

theorem indexed_derivative_decomposition
    {σ : Type*} [Fintype σ] [DecidableEq σ] {m a k : ℕ}
    (T : σ → ℝ) (hT : ∀ i, T i ≠ 0) (hTpos : ∀ i, 0 < T i)
    (scale : Fin m → ℝ) (hs : ∀ j, scale j ≠ 0)
    (Y : (σ → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (A : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)) (l : ℕ) (hl : 0 < l)
    (Z : Submodule ℝ (EuclideanSpace ℝ (σ ⊕ Fin m)))
    (ha : a ≤ m) (N B : ℝ) (H : ℕ) :
    let π := (euclideanDerivativeShiftMap T hT).comp Z.subtype
    let V := LinearMap.ker π
    let P := (euclideanHorizontalProjection a ha).comp (Z.subtype.comp V.subtype)
    ∀ (lifts : RationalHorizontalLift k P ha A scale N H),
      (∀ v : V, euclideanVerticalMap scale hs A (lifts.rationalLift ⟨P v, v, rfl⟩) = v.val.val) →
      ∀ (G : (σ → ℝ) →ₗ[ℝ] Z), (∀ y i, (G y).val (Sum.inl i) = y i) →
      (∀ i, ‖G (Pi.basisFun ℝ σ i)‖ ≤ B) →
      ∀ (I : ℕ), 0 < I →
      (∀ i, ∃ v : Z, v.val ∈ euclideanDerivativeLattice T hT scale hs Y A l hl ∧
        euclideanDerivativeShiftMap T hT v.val = (I : ℝ) • Pi.basisFun ℝ σ i) →
      ∀ i, ∃ (s r : Fin m → ℝ) (q : LinearMap.range P),
        Y (Pi.basisFun ℝ σ i) = s + A r + lifts.geometricLift q ∧
        r ∈ realDenominatorGrid (l * I) ∧
        ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (fun j => scale j * s j)‖ ≤ B / T i := by
  let π := (euclideanDerivativeShiftMap T hT).comp Z.subtype
  let V := LinearMap.ker π
  let P := (euclideanHorizontalProjection a ha).comp (Z.subtype.comp V.subtype)
  dsimp only
  intro lifts hrecovers G hG hGB I hI hI_lifts i
  obtain ⟨v, hv, hshift⟩ := hI_lifts i
  let x : Z := (I : ℝ)⁻¹ • v
  obtain ⟨r, hr, hright⟩ := divided_derivative_lattice_coordinates T hT scale hs Y A l hl
    I hI (Pi.basisFun ℝ σ i) v.val hv hshift
  obtain ⟨s, q, heq, hsmall⟩ := graph_derivative_decomposition T hT scale hs Y A Z ha N H
    lifts hrecovers G hG x (Pi.basisFun ℝ σ i) r hright
  refine ⟨s, r, q, heq, hr, ?_⟩
  have hleft : (fun j => x.val (Sum.inl j)) =
      fun j => (Pi.basisFun ℝ σ i) j / T j :=
    funext (divided_derivative_horizontal_coordinates T hT I hI (Pi.basisFun ℝ σ i) v.val hshift)
  rw [hleft] at hsmall
  exact hsmall.trans (linearMap_divided_basis_norm_le G T i (hTpos i) B (hGB i))

end Erdos3

end

section

namespace Erdos3

theorem euclideanDerivative_horizontal_norm_bound
    {σ : Type*} [Fintype σ] {m : ℕ}
    (T : σ → ℝ) (hT : ∀ i, T i ≠ 0)
    (scale : Fin m → ℝ) (hscale : ∀ j, 1 ≤ scale j)
    (Y : (σ → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (A : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ))
    (hA : ∀ i j, i < j → (LinearMap.toMatrix' A.toLinearMap) i j = 0)
    (hdiag : ∀ i, (LinearMap.toMatrix' A.toLinearMap) i i = 1)
    (l : ℕ) (hl : 0 < l) (R : ℝ) (a : ℕ) (ha : a ≤ m) (Tmin C : ℝ)
    (hscalehor : ∀ j, j.val < a → scale j = 1)
    (hblock : ∀ i j, i.val < a → j.val < a →
      (LinearMap.toMatrix' A.toLinearMap) i j = (1 : Matrix (Fin m) (Fin m) ℝ) i j)
    (hfar : ∀ i, a ≤ i.val → Tmin ≤ scale i) (hlarge : C * (l : ℝ) ^ m < Tmin) :
    let hs0 : ∀ j, scale j ≠ 0 := fun j => (lt_of_lt_of_le zero_lt_one (hscale j)).ne'
    let Λ := euclideanDerivativeLattice T hT scale hs0 Y A l hl
    let Z := shortVectorSpan Λ R
    let π := (euclideanDerivativeShiftMap T hT).comp Z.subtype
    let V := LinearMap.ker π
    let L := latticeKernel (shortVectorLattice Λ R) π
    let P := (euclideanHorizontalProjection a ha).comp (Z.subtype.comp V.subtype)
    let k := Module.finrank ℝ V
    ZLattice.covolume L (MeasureTheory.volume (α := V)) ≤ C →
      ∀ v : V, ‖v‖ ≤ (Fintype.card (σ ⊕ Fin m) : ℝ) * k *
        (C * (l : ℝ) ^ k) * ‖P v‖ := by
  let hs0 : ∀ j, scale j ≠ 0 := fun j => (lt_of_lt_of_le zero_lt_one (hscale j)).ne'
  let Λ := euclideanDerivativeLattice T hT scale hs0 Y A l hl
  let Z := shortVectorSpan Λ R
  let π := (euclideanDerivativeShiftMap T hT).comp Z.subtype
  let V := LinearMap.ker π
  let L := latticeKernel (shortVectorLattice Λ R) π
  let P := (euclideanHorizontalProjection a ha).comp (Z.subtype.comp V.subtype)
  let k := Module.finrank ℝ V
  change ZLattice.covolume L (MeasureTheory.volume (α := V)) ≤ C →
    ∀ v : V, ‖v‖ ≤ (Fintype.card (σ ⊕ Fin m) : ℝ) * k *
      (C * (l : ℝ) ^ k) * ‖P v‖
  intro hupper v
  let : IsZLattice ℝ L := euclideanDerivative_vertical_lattice_full T hT scale hs0 Y A l hl R
  obtain ⟨b, B, _, hgrid, hrep, p, _, hdet⟩ := euclideanDerivative_horizontal_basis_data
    T hT scale hscale Y A hA hdiag l hl R a ha Tmin C hfar hlarge hupper
  let f : V →ₗᵢ[ℝ] EuclideanSpace ℝ (σ ⊕ Fin m) := Z.subtypeₗᵢ.comp V.subtypeₗᵢ
  let e : Fin a → σ ⊕ Fin m := fun i => Sum.inr (Fin.castLE ha i)
  let H := B.submatrix (Fin.castLE ha) id
  have hH (i j) : H i j = f (b j).val (e i) := by
    change B (Fin.castLE ha i) j = (b j).val.val.val (Sum.inr (Fin.castLE ha i))
    rw [hrep]
    exact (euclideanVerticalMap_horizontal scale hs0 hscalehor A hA hblock (B.col j)
      (Fin.castLE ha i) i.isLt).symm
  have hHgrid (j) : H.col j ∈ realDenominatorGrid l := by
    obtain ⟨z, hz⟩ := hgrid j
    refine ⟨fun i => z (Fin.castLE ha i), ?_⟩
    funext i
    exact congrFun hz (Fin.castLE ha i)
  have hdetH : (H.submatrix p id).det ≠ 0 := hdet
  have hn := lattice_norm_le_projection_of_grid_minor
    (ι := σ ⊕ Fin m) (κ := Fin a) (E := V) (k := k)
    L b f e l hl H hH hHgrid p hdetH C hupper v
  have heP : (fun i => f v (e i)) = P v := rfl
  rw [heP] at hn
  exact hn

end Erdos3

end

section

namespace Erdos3

theorem euclideanDerivative_horizontal_lifts
    {σ : Type*} [Fintype σ] {m : ℕ}
    (T : σ → ℝ) (hT : ∀ i, T i ≠ 0)
    (scale : Fin m → ℝ) (hscale : ∀ j, 1 ≤ scale j)
    (Y : (σ → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (A : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ))
    (hA : ∀ i j, i < j → (LinearMap.toMatrix' A.toLinearMap) i j = 0)
    (hdiag : ∀ i, (LinearMap.toMatrix' A.toLinearMap) i i = 1)
    (l : ℕ) (hl : 0 < l) (R : ℝ) (a : ℕ) (ha : a ≤ m) (Tmin C : ℝ)
    (hscalehor : ∀ j, j.val < a → scale j = 1)
    (hblock : ∀ i j, i.val < a → j.val < a →
      (LinearMap.toMatrix' A.toLinearMap) i j = (1 : Matrix (Fin m) (Fin m) ℝ) i j)
    (hfar : ∀ i, a ≤ i.val → Tmin ≤ scale i) (hlarge : C * (l : ℝ) ^ m < Tmin) :
    let hs0 : ∀ j, scale j ≠ 0 := fun j => (lt_of_lt_of_le zero_lt_one (hscale j)).ne'
    let Λ := euclideanDerivativeLattice T hT scale hs0 Y A l hl
    let Z := shortVectorSpan Λ R
    let π := (euclideanDerivativeShiftMap T hT).comp Z.subtype
    let V := LinearMap.ker π
    let L := latticeKernel (shortVectorLattice Λ R) π
    let P := (euclideanHorizontalProjection a ha).comp (Z.subtype.comp V.subtype)
    let k := Module.finrank ℝ V
    let N := (Fintype.card (σ ⊕ Fin m) : ℝ) * k * (C * (l : ℝ) ^ k)
    let H := Nat.ceil (C * (l : ℝ) ^ k)
    ZLattice.covolume L (MeasureTheory.volume (α := V)) ≤ C →
      ∃ lifts : RationalHorizontalLift k P ha A scale N H,
        ∀ v : V, euclideanVerticalMap scale hs0 A (lifts.rationalLift ⟨P v, v, rfl⟩) = v.val.val := by
  let hs0 : ∀ j, scale j ≠ 0 := fun j => (lt_of_lt_of_le zero_lt_one (hscale j)).ne'
  let Λ := euclideanDerivativeLattice T hT scale hs0 Y A l hl
  let Z := shortVectorSpan Λ R
  let π := (euclideanDerivativeShiftMap T hT).comp Z.subtype
  let V := LinearMap.ker π
  let L := latticeKernel (shortVectorLattice Λ R) π
  let P := (euclideanHorizontalProjection a ha).comp (Z.subtype.comp V.subtype)
  let k := Module.finrank ℝ V
  let N := (Fintype.card (σ ⊕ Fin m) : ℝ) * k * (C * (l : ℝ) ^ k)
  let H := Nat.ceil (C * (l : ℝ) ^ k)
  change ZLattice.covolume L (MeasureTheory.volume (α := V)) ≤ C →
    ∃ lifts : RationalHorizontalLift k P ha A scale N H,
      ∀ v : V, euclideanVerticalMap scale hs0 A (lifts.rationalLift ⟨P v, v, rfl⟩) = v.val.val
  intro hupper
  let : IsZLattice ℝ L := euclideanDerivative_vertical_lattice_full T hT scale hs0 Y A l hl R
  obtain ⟨b, B, p, _, hrep, hp, D, hD, hDH, Q, hgrid, hQ, hQid, hheight⟩ :=
    euclideanDerivative_rational_lift_matrix_data T hT scale hscale Y A hA hdiag
      l hl R a ha Tmin C hscalehor hblock hfar hlarge hupper
  let bR := b.ofZLatticeBasis ℝ L
  let f : V →ₗᵢ[ℝ] EuclideanSpace ℝ (σ ⊕ Fin m) := Z.subtypeₗᵢ.comp V.subtypeₗᵢ
  have hbrep (j) : f (bR j) = euclideanVerticalMap scale hs0 A (B.col j) := by
    simp only [bR, Module.Basis.ofZLatticeBasis_apply]
    exact hrep j
  have hP : ∀ v i, P v i = f v (Sum.inr (Fin.castLE ha i)) := fun _ _ => rfl
  have hPinj : Function.Injective P := euclideanDerivative_horizontal_injective
    T hT scale hscale Y A hA hdiag l hl R a ha Tmin C hscalehor hblock hfar hlarge hupper
  have hAhor (x) (i : Fin a) : A x (Fin.castLE ha i) = x (Fin.castLE ha i) := by
    have h := euclideanVerticalMap_horizontal (σ := σ) scale hs0 hscalehor A hA hblock
      x (Fin.castLE ha i) i.isLt
    rw [euclideanVerticalMap_apply_inr, hscalehor (Fin.castLE ha i) i.isLt, one_mul] at h
    exact h
  have hn : ∀ v : V, ‖v‖ ≤ N * ‖P v‖ := euclideanDerivative_horizontal_norm_bound
    T hT scale hscale Y A hA hdiag l hl R a ha Tmin C hscalehor hblock hfar hlarge hupper
  exact assemble_rational_horizontal_lift (E := V) (σ := σ) (m := m) (a := a) (k := k)
    bR f P hPinj ha hP A hAhor scale hs0 (fun i => hscalehor _ i.isLt)
    B hbrep p hp Q hQ hQid D H hD hDH hgrid hheight N hn

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.UniformDerivativeLatticeExtraction
noncomputable section
namespace OAI

section

namespace Erdos3

theorem derivative_covolume_budget_le_exp (d n : ℕ) (R δ p : ℝ)
    (hp : 0 ≤ p) (hd : (d : ℝ) ≤ p) (hn : (n : ℝ) ≤ p)
    (hR0 : 0 ≤ R) (hR : R ≤ Real.exp p) (hδ : 0 < δ)
    (hδinv : δ⁻¹ ≤ Real.exp p) :
    (((d : ℝ) + 2) * ((n : ℝ) * R)) ^ d / δ ≤ Real.exp (3 * p ^ 2 + 2 * p) := by
  have hd2 : (d : ℝ) + 2 ≤ Real.exp (p + 1) := by
    exact (by linarith : (d : ℝ) + 2 ≤ (p + 1) + 1).trans (Real.add_one_le_exp (p + 1))
  have hnexp : (n : ℝ) ≤ Real.exp p :=
    hn.trans ((show p ≤ p + 1 by linarith).trans (Real.add_one_le_exp p))
  have hbase : ((d : ℝ) + 2) * ((n : ℝ) * R) ≤ Real.exp (3 * p + 1) := by
    calc
      _ ≤ Real.exp (p + 1) * (Real.exp p * Real.exp p) := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc
    _ ≤ Real.exp (3 * p + 1) ^ d * Real.exp p := by
      rw [div_eq_mul_inv]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hbase d) hδinv
        (inv_nonneg.mpr hδ.le) (by positivity)
    _ = Real.exp ((d : ℝ) * (3 * p + 1) + p) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
    _ ≤ Real.exp (3 * p ^ 2 + 2 * p) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ 3 * p + 1)]

theorem derivative_extended_budget_le_exp (k l : ℕ) (C p : ℝ)
    (hp : 0 ≤ p) (hk : (k : ℝ) ≤ p) (hl : (l : ℝ) ≤ Real.exp p)
    (hC : C ≤ Real.exp (3 * p ^ 2 + 2 * p)) :
    C * (l : ℝ) ^ k ≤ Real.exp (4 * p ^ 2 + 2 * p) := by
  calc
    _ ≤ Real.exp (3 * p ^ 2 + 2 * p) * Real.exp p ^ k := by
      exact mul_le_mul hC (pow_le_pow_left₀ (Nat.cast_nonneg l) hl k)
        (pow_nonneg (Nat.cast_nonneg l) k) (Real.exp_nonneg _)
    _ = Real.exp (3 * p ^ 2 + 2 * p + (k : ℝ) * p) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
    _ ≤ Real.exp (4 * p ^ 2 + 2 * p) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hk hp]

theorem derivative_output_exponent_le {p : ℝ} (hp : 0 ≤ p) :
    4 * p ^ 2 + 4 * p + 1 ≤ (p + 2) ^ 3 := by
  nlinarith [pow_nonneg hp 3]

theorem derivative_output_budgets_le_exp (n k l : ℕ) (B p : ℝ)
    (hp : 0 ≤ p) (hn : (n : ℝ) ≤ p) (hk : (k : ℝ) ≤ p)
    (hl : (l : ℝ) ≤ Real.exp p) (hB : B ≤ Real.exp (4 * p ^ 2 + 2 * p)) :
    B ≤ Real.exp ((p + 2) ^ 3) ∧
      (n : ℝ) * k * B ≤ Real.exp ((p + 2) ^ 3) ∧
      (l : ℝ) * B ≤ Real.exp ((p + 2) ^ 3) ∧
      (Nat.ceil B : ℝ) ≤ Real.exp ((p + 2) ^ 3) := by
  have hne : (n : ℝ) ≤ Real.exp p :=
    hn.trans ((show p ≤ p + 1 by linarith).trans (Real.add_one_le_exp p))
  have hke : (k : ℝ) ≤ Real.exp p :=
    hk.trans ((show p ≤ p + 1 by linarith).trans (Real.add_one_le_exp p))
  have hpoly := derivative_output_exponent_le hp
  have h0 : 4 * p ^ 2 + 2 * p ≤ (p + 2) ^ 3 := by linarith
  have h1 : 4 * p ^ 2 + 3 * p ≤ (p + 2) ^ 3 := by linarith
  have h2 : 4 * p ^ 2 + 4 * p ≤ (p + 2) ^ 3 := by linarith
  have h3 : 4 * p ^ 2 + 2 * p + 1 ≤ (p + 2) ^ 3 := by linarith
  refine ⟨hB.trans (Real.exp_le_exp.mpr h0), ?_, ?_, ?_⟩
  · calc
      _ ≤ (n : ℝ) * k * Real.exp (4 * p ^ 2 + 2 * p) := by gcongr
      _ ≤ Real.exp p * Real.exp p * Real.exp (4 * p ^ 2 + 2 * p) := by gcongr
      _ = Real.exp (4 * p ^ 2 + 4 * p) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr h2
  · calc
      _ ≤ (l : ℝ) * Real.exp (4 * p ^ 2 + 2 * p) := by gcongr
      _ ≤ Real.exp p * Real.exp (4 * p ^ 2 + 2 * p) := by gcongr
      _ = Real.exp (4 * p ^ 2 + 3 * p) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr h1
  · calc
      (Nat.ceil B : ℝ) ≤ Nat.ceil (Real.exp (4 * p ^ 2 + 2 * p)) := by
        exact_mod_cast Nat.ceil_mono hB
      _ ≤ Real.exp (4 * p ^ 2 + 2 * p + 1) := ceil_exp_le_exp_add_one (by positivity)
      _ ≤ _ := Real.exp_le_exp.mpr h3

theorem derivative_projection_budget_le_exp (n : ℕ) (R δ p : ℝ)
    (hp : 0 ≤ p) (hn : (n : ℝ) ≤ p) (hR0 : 0 ≤ R) (hR : R ≤ Real.exp p)
    (hδ : 0 < δ) (hδinv : δ⁻¹ ≤ Real.exp p) :
    (3 * R) ^ (n - 1) / δ ≤ Real.exp ((p + 2) ^ 3) := by
  have hthree : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hbase : 3 * R ≤ Real.exp (p + 2) := by
    calc
      _ ≤ Real.exp 2 * Real.exp p := mul_le_mul hthree hR hR0 (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add, add_comm]
  have hn' : ((n - 1 : ℕ) : ℝ) ≤ p :=
    (Nat.cast_le.mpr (Nat.sub_le n 1)).trans hn
  calc
    _ ≤ Real.exp (p + 2) ^ (n - 1) * Real.exp p := by
      rw [div_eq_mul_inv]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hbase _) hδinv
        (inv_nonneg.mpr hδ.le) (by positivity)
    _ = Real.exp (((n - 1 : ℕ) : ℝ) * (p + 2) + p) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
    _ ≤ Real.exp (p ^ 2 + 3 * p) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hn' (by positivity : 0 ≤ p + 2)]
    _ ≤ Real.exp ((p + 2) ^ 3) := by
      apply Real.exp_le_exp.mpr
      nlinarith [derivative_output_exponent_le hp, sq_nonneg p]

end Erdos3

end

section

namespace Erdos3

theorem lattice_subspace_budgets_le_exp
    {σ : Type*} [Fintype σ] {m : ℕ}
    (Z : Submodule ℝ (EuclideanSpace ℝ (σ ⊕ Fin m))) (V : Submodule ℝ Z)
    (l : ℕ) (R δ p : ℝ) (hp : 0 ≤ p)
    (hdim : ((Fintype.card σ + Fintype.card (Fin m) : ℕ) : ℝ) ≤ p)
    (hl : (l : ℝ) ≤ Real.exp p) (hR0 : 0 ≤ R) (hR : R ≤ Real.exp p)
    (hδ : 0 < δ) (hδinv : δ⁻¹ ≤ Real.exp p) :
    let n := Fintype.card σ + Fintype.card (Fin m)
    let d := Module.finrank ℝ Z
    let k := Module.finrank ℝ V
    let C := (((d : ℝ) + 2) * ((n : ℝ) * R)) ^ d / δ
    let B := C * (l : ℝ) ^ k
    C * (l : ℝ) ^ m ≤ Real.exp ((p + 2) ^ 3) ∧
      B ≤ Real.exp ((p + 2) ^ 3) ∧
      (n : ℝ) * k * B ≤ Real.exp ((p + 2) ^ 3) ∧
      (l : ℝ) * B ≤ Real.exp ((p + 2) ^ 3) ∧
      (Nat.ceil B : ℝ) ≤ Real.exp ((p + 2) ^ 3) := by
  let n := Fintype.card σ + Fintype.card (Fin m)
  let d := Module.finrank ℝ Z
  let k := Module.finrank ℝ V
  let C := (((d : ℝ) + 2) * ((n : ℝ) * R)) ^ d / δ
  let B := C * (l : ℝ) ^ k
  have hdn : d ≤ n := by
    simpa only [finrank_euclideanSpace, Fintype.card_sum] using Z.finrank_le
  have hdp : (d : ℝ) ≤ p := (Nat.cast_le.mpr hdn).trans hdim
  have hkp : (k : ℝ) ≤ p := (Nat.cast_le.mpr V.finrank_le).trans hdp
  have hmp : (m : ℝ) ≤ p := by
    have hmn : m ≤ n := by simp [n]
    exact (Nat.cast_le.mpr hmn).trans hdim
  have hC : C ≤ Real.exp (3 * p ^ 2 + 2 * p) :=
    derivative_covolume_budget_le_exp d n R δ p hp hdp hdim hR0 hR hδ hδinv
  have hB : B ≤ Real.exp (4 * p ^ 2 + 2 * p) :=
    derivative_extended_budget_le_exp k l C p hp hkp hl hC
  have hthreshold : C * (l : ℝ) ^ m ≤ Real.exp ((p + 2) ^ 3) := by
    apply (derivative_extended_budget_le_exp m l C p hp hmp hl hC).trans
    apply Real.exp_le_exp.mpr
    have he := derivative_output_exponent_le hp
    linarith
  exact ⟨hthreshold, derivative_output_budgets_le_exp n k l B p hp hdim hkp hl hB⟩

end Erdos3

end

section

namespace Erdos3

theorem euclideanDerivative_lattice_extraction
    {σ : Type*} [Fintype σ] [DecidableEq σ] {m : ℕ}
    (T : σ → ℝ) (hT : ∀ i, 1 ≤ T i)
    (scale : Fin m → ℝ) (hscale : ∀ j, 1 ≤ scale j)
    (Y : (σ → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (A : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ))
    (hA : ∀ i j, i < j → (LinearMap.toMatrix' A.toLinearMap) i j = 0)
    (hdiag : ∀ i, (LinearMap.toMatrix' A.toLinearMap) i i = 1)
    (l : ℕ) (hl : 0 < l) (R δ : ℝ) (hR : 1 ≤ R) (hδ : 0 < δ)
    (H : Finset (σ → ℤ)) (r : (σ → ℤ) → Fin m → ℝ)
    (hr : ∀ h ∈ H, r h ∈ realDenominatorGrid l)
    (hnorm : ∀ h ∈ H,
      ‖derivativeGridPoint T scale Y (LinearMap.toMatrix' A.toLinearMap) h (r h)‖ ≤ R)
    (hdense : δ * ∏ i, T i ≤ (H.card : ℝ))
    (hlarge : ∀ i, (3 * R) ^ (Fintype.card σ - 1) < δ * T i)
    (a : ℕ) (ha : a ≤ m) (Tmin : ℝ)
    (hscalehor : ∀ j, j.val < a → scale j = 1)
    (hblock : ∀ i j, i.val < a → j.val < a →
      (LinearMap.toMatrix' A.toLinearMap) i j = (1 : Matrix (Fin m) (Fin m) ℝ) i j)
    (hfar : ∀ i, a ≤ i.val → Tmin ≤ scale i) :
    let hT0 : ∀ i, T i ≠ 0 := fun i => (lt_of_lt_of_le zero_lt_one (hT i)).ne'
    let hs0 : ∀ j, scale j ≠ 0 := fun j => (lt_of_lt_of_le zero_lt_one (hscale j)).ne'
    let ρ := ((Fintype.card σ + Fintype.card (Fin m) : ℕ) : ℝ) * R
    let Λ := euclideanDerivativeLattice T hT0 scale hs0 Y A l hl
    let Z := shortVectorSpan Λ ρ
    let π := (euclideanDerivativeShiftMap T hT0).comp Z.subtype
    let V := LinearMap.ker π
    let P := (euclideanHorizontalProjection a ha).comp (Z.subtype.comp V.subtype)
    let k := Module.finrank ℝ V
    let C := (((Module.finrank ℝ Z : ℝ) + 2) * ρ) ^ Module.finrank ℝ Z / δ
    let B := C * (l : ℝ) ^ k
    let N := (Fintype.card (σ ⊕ Fin m) : ℝ) * k * B
    C * (l : ℝ) ^ m < Tmin →
      ∃ lifts : RationalHorizontalLift k P ha A scale N (Nat.ceil B),
        ∃ I : ℕ, 0 < I ∧ (I : ℝ) ≤ B ∧
          ∀ i, ∃ (s r' : Fin m → ℝ) (q : LinearMap.range P),
            Y (Pi.basisFun ℝ σ i) = s + A r' + lifts.geometricLift q ∧
            r' ∈ realDenominatorGrid (l * I) ∧
            ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (fun j => scale j * s j)‖ ≤ B / T i := by
  let hT0 : ∀ i, T i ≠ 0 := fun i => (lt_of_lt_of_le zero_lt_one (hT i)).ne'
  let hs0 : ∀ j, scale j ≠ 0 := fun j => (lt_of_lt_of_le zero_lt_one (hscale j)).ne'
  let ρ := ((Fintype.card σ + Fintype.card (Fin m) : ℕ) : ℝ) * R
  let Λ := euclideanDerivativeLattice T hT0 scale hs0 Y A l hl
  let Z := shortVectorSpan Λ ρ
  let π := (euclideanDerivativeShiftMap T hT0).comp Z.subtype
  let V := LinearMap.ker π
  let P := (euclideanHorizontalProjection a ha).comp (Z.subtype.comp V.subtype)
  let k := Module.finrank ℝ V
  let C := (((Module.finrank ℝ Z : ℝ) + 2) * ρ) ^ Module.finrank ℝ Z / δ
  let B := C * (l : ℝ) ^ k
  let N := (Fintype.card (σ ⊕ Fin m) : ℝ) * k * B
  let I := (latticeImage (shortVectorLattice Λ ρ) π).toAddSubgroup.relIndex
    integerCoordinateLattice.toAddSubgroup
  change C * (l : ℝ) ^ m < Tmin →
    ∃ lifts : RationalHorizontalLift k P ha A scale N (Nat.ceil B),
      ∃ I : ℕ, 0 < I ∧ (I : ℝ) ≤ B ∧
        ∀ i, ∃ (s r' : Fin m → ℝ) (q : LinearMap.range P),
          Y (Pi.basisFun ℝ σ i) = s + A r' + lifts.geometricLift q ∧
          r' ∈ realDenominatorGrid (l * I) ∧
          ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (fun j => scale j * s j)‖ ≤ B / T i
  intro hvertical
  obtain ⟨hI, G, hG, _, hcov, hIB, hGB⟩ := euclideanDerivative_index_graph_bounds
    T hT scale hscale Y A hA hdiag l hl R δ hR hδ H r hr hnorm hdense hlarge
  obtain ⟨lifts, hrecovers⟩ := euclideanDerivative_horizontal_lifts T hT0 scale hscale
    Y A hA hdiag l hl ρ a ha Tmin C hscalehor hblock hfar hvertical hcov
  refine ⟨lifts, I, hI, hIB, ?_⟩
  have hGbasis (i) : ‖G (Pi.basisFun ℝ σ i)‖ ≤ B :=
    (euclidean_section_basis_norm_le_gram_sqrt Z G hG i).trans hGB
  have hI_lifts (i) : ∃ v : Z, v.val ∈ Λ ∧
      euclideanDerivativeShiftMap T hT0 v.val = (I : ℝ) • Pi.basisFun ℝ σ i := by
    obtain ⟨v, hv, hπv⟩ := latticeImage_basis_lifts (shortVectorLattice Λ ρ) π i
    exact ⟨v, hv, hπv⟩
  exact indexed_derivative_decomposition (σ := σ) (m := m) (a := a) (k := k)
    T hT0 (fun i => lt_of_lt_of_le zero_lt_one (hT i)) scale hs0 Y A l hl Z ha N B
    (Nat.ceil B) lifts hrecovers G hG hGbasis I hI hI_lifts

end Erdos3

end

section

namespace Erdos3

theorem euclideanDerivative_uniform_lattice_extraction
    {σ : Type*} [Fintype σ] [DecidableEq σ] {m : ℕ}
    (T : σ → ℝ) (hT : ∀ i, 1 ≤ T i)
    (scale : Fin m → ℝ) (hscale : ∀ j, 1 ≤ scale j)
    (Y : (σ → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (A : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ))
    (hA : ∀ i j, i < j → (LinearMap.toMatrix' A.toLinearMap) i j = 0)
    (hdiag : ∀ i, (LinearMap.toMatrix' A.toLinearMap) i i = 1)
    (l : ℕ) (hl : 0 < l) (R δ : ℝ) (hR : 1 ≤ R) (hδ : 0 < δ)
    (H : Finset (σ → ℤ)) (r : (σ → ℤ) → Fin m → ℝ)
    (hr : ∀ h ∈ H, r h ∈ realDenominatorGrid l)
    (hnorm : ∀ h ∈ H,
      ‖derivativeGridPoint T scale Y (LinearMap.toMatrix' A.toLinearMap) h (r h)‖ ≤ R)
    (hdense : δ * ∏ i, T i ≤ (H.card : ℝ))
    (a : ℕ) (ha : a ≤ m) (Tmin : ℝ)
    (hscalehor : ∀ j, j.val < a → scale j = 1)
    (hblock : ∀ i j, i.val < a → j.val < a →
      (LinearMap.toMatrix' A.toLinearMap) i j = (1 : Matrix (Fin m) (Fin m) ℝ) i j)
    (hfar : ∀ i, a ≤ i.val → Tmin ≤ scale i)
    (p : ℝ) (hp : 0 ≤ p)
    (hdim : ((Fintype.card σ + Fintype.card (Fin m) : ℕ) : ℝ) ≤ p)
    (hlcap : (l : ℝ) ≤ Real.exp p) (hRcap : R ≤ Real.exp p)
    (hδcap : δ⁻¹ ≤ Real.exp p)
    (hmin : Real.exp ((p + 2) ^ 3) < Tmin) (hside : ∀ i, Tmin ≤ T i) :
    let hT0 : ∀ i, T i ≠ 0 := fun i => (lt_of_lt_of_le zero_lt_one (hT i)).ne'
    let hs0 : ∀ j, scale j ≠ 0 := fun j => (lt_of_lt_of_le zero_lt_one (hscale j)).ne'
    let ρ := ((Fintype.card σ + Fintype.card (Fin m) : ℕ) : ℝ) * R
    let Λ := euclideanDerivativeLattice T hT0 scale hs0 Y A l hl
    let Z := shortVectorSpan Λ ρ
    let π := (euclideanDerivativeShiftMap T hT0).comp Z.subtype
    let V := LinearMap.ker π
    let P := (euclideanHorizontalProjection a ha).comp (Z.subtype.comp V.subtype)
    let k := Module.finrank ℝ V
    let C := (((Module.finrank ℝ Z : ℝ) + 2) * ρ) ^ Module.finrank ℝ Z / δ
    let B := C * (l : ℝ) ^ k
    let N := (Fintype.card (σ ⊕ Fin m) : ℝ) * k * B
    let E := Real.exp ((p + 2) ^ 3)
    ∃ lifts : RationalHorizontalLift k P ha A scale N (Nat.ceil B),
      N ≤ E ∧ (Nat.ceil B : ℝ) ≤ E ∧
        ∃ I : ℕ, 0 < I ∧ ((l * I : ℕ) : ℝ) ≤ E ∧
          ∀ i, ∃ (s r' : Fin m → ℝ) (q : LinearMap.range P),
            Y (Pi.basisFun ℝ σ i) = s + A r' + lifts.geometricLift q ∧
            r' ∈ realDenominatorGrid (l * I) ∧
            ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (fun j => scale j * s j)‖ ≤ E / T i := by
  let hT0 : ∀ i, T i ≠ 0 := fun i => (lt_of_lt_of_le zero_lt_one (hT i)).ne'
  let hs0 : ∀ j, scale j ≠ 0 := fun j => (lt_of_lt_of_le zero_lt_one (hscale j)).ne'
  let ρ := ((Fintype.card σ + Fintype.card (Fin m) : ℕ) : ℝ) * R
  let Λ := euclideanDerivativeLattice T hT0 scale hs0 Y A l hl
  let Z := shortVectorSpan Λ ρ
  let π := (euclideanDerivativeShiftMap T hT0).comp Z.subtype
  let V := LinearMap.ker π
  let P := (euclideanHorizontalProjection a ha).comp (Z.subtype.comp V.subtype)
  let k := Module.finrank ℝ V
  let C := (((Module.finrank ℝ Z : ℝ) + 2) * ρ) ^ Module.finrank ℝ Z / δ
  let B := C * (l : ℝ) ^ k
  let N := (Fintype.card (σ ⊕ Fin m) : ℝ) * k * B
  let E := Real.exp ((p + 2) ^ 3)
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  obtain ⟨hthreshold, hBE, hNE, hlBE, hheight⟩ :=
    lattice_subspace_budgets_le_exp Z V l R δ p hp hdim hlcap hR0 hRcap hδ hδcap
  have hN : N ≤ E := by
    simpa only [N, Fintype.card_sum] using hNE
  have hσ : (Fintype.card σ : ℝ) ≤ p := by
    have hd : (Fintype.card σ : ℝ) + Fintype.card (Fin m) ≤ p := by exact_mod_cast hdim
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (Fin m))]
  have hprojection := derivative_projection_budget_le_exp (Fintype.card σ) R δ p
    hp hσ hR0 hRcap hδ hδcap
  have hlarge : ∀ i, (3 * R) ^ (Fintype.card σ - 1) < δ * T i := by
    intro i
    have hi := (div_lt_iff₀ hδ).mp (hprojection.trans_lt (hmin.trans_le (hside i)))
    simpa only [mul_comm] using hi
  have hvertical : C * (l : ℝ) ^ m < Tmin := hthreshold.trans_lt hmin
  obtain ⟨lifts, I, hI, hIB, hdecomp⟩ := euclideanDerivative_lattice_extraction
    T hT scale hscale Y A hA hdiag l hl R δ hR hδ H r hr hnorm hdense hlarge
    a ha Tmin hscalehor hblock hfar hvertical
  refine ⟨lifts, hN, hheight, I, hI, ?_, ?_⟩
  · rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left hIB (Nat.cast_nonneg l)).trans hlBE
  · intro i
    obtain ⟨s, r', q, heq, hr', hs⟩ := hdecomp i
    refine ⟨s, r', q, heq, hr', ?_⟩
    exact hs.trans (div_le_div_of_nonneg_right hBE (zero_le_one.trans (hT i)))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.WeightedCoordinateExtraction
noncomputable section
namespace OAI

section

namespace Erdos3

structure CoordinateDerivativeSystem {σ : Type*} [Fintype σ] [DecidableEq σ] {m a : ℕ}
    (ha : a ≤ m)
    (T : σ → ℝ) (Y : (σ → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (A : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)) (scale : Fin m → ℝ) (bound : ℝ) where
  K : Submodule ℝ (Fin a → ℝ)
  k : ℕ
  heightBound : ℕ
  height_le : (heightBound : ℝ) ≤ bound
  basisMatrix : Matrix (Fin a) (Fin k) ℚ
  basis_height : ∀ i j, RationalHeightLE (basisMatrix i j) heightBound
  independent_rat : LinearIndependent ℚ basisMatrix.col
  independent_real : LinearIndependent ℝ (basisMatrix.map (Rat.castHom ℝ)).col
  span_eq : K = Submodule.span ℝ (Set.range (basisMatrix.map (Rat.castHom ℝ)).col)
  rationalLift : K →ₗ[ℝ] (Fin m → ℝ)
  geometricLift : K →ₗ[ℝ] (Fin m → ℝ)
  factorization : geometricLift = A.toLinearMap.comp rationalLift
  rational_horizontal : ∀ x i, rationalLift x (Fin.castLE ha i) = x.val i
  geometric_horizontal : ∀ x i, geometricLift x (Fin.castLE ha i) = x.val i
  norm_scaled : ∀ x,
    ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (fun j => scale j * geometricLift x j)‖ ≤ bound * ‖x‖
  liftDenominator : ℕ
  liftDenominator_pos : 0 < liftDenominator
  liftDenominator_le : (liftDenominator : ℝ) ≤ bound
  rational_on_basis : ∀ j, ∃ x : K,
    x.val = (basisMatrix.map (Rat.castHom ℝ)).col j ∧ rationalLift x ∈ realDenominatorGrid liftDenominator
  derivativeDenominator : ℕ
  derivativeDenominator_pos : 0 < derivativeDenominator
  derivativeDenominator_le : (derivativeDenominator : ℝ) ≤ bound
  slow : σ → Fin m → ℝ
  rational : σ → Fin m → ℝ
  horizontal : σ → K
  derivative_eq : ∀ i, Y (Pi.basisFun ℝ σ i) = slow i + A (rational i) + geometricLift (horizontal i)
  derivative_grid : ∀ i, rational i ∈ realDenominatorGrid derivativeDenominator
  slow_bound : ∀ i,
    ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (fun j => scale j * slow i j)‖ ≤ bound / T i

theorem coordinateDerivativeSystem_of_lifts
    {σ E : Type*} [Fintype σ] [DecidableEq σ] [AddCommGroup E] [Module ℝ E]
    {m a k H : ℕ} (T : σ → ℝ) (Y : (σ → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (A : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)) (scale : Fin m → ℝ)
    (P : E →ₗ[ℝ] (Fin a → ℝ)) (ha : a ≤ m) (N bound : ℝ)
    (lifts : RationalHorizontalLift k P ha A scale N H)
    (hN : N ≤ bound) (hH : (H : ℝ) ≤ bound)
    (D : ℕ) (hD : 0 < D) (hDb : (D : ℝ) ≤ bound)
    (hderiv : ∀ i, ∃ (s r : Fin m → ℝ) (q : LinearMap.range P),
      Y (Pi.basisFun ℝ σ i) = s + A r + lifts.geometricLift q ∧
      r ∈ realDenominatorGrid D ∧
      ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (fun j => scale j * s j)‖ ≤ bound / T i) :
    Nonempty (CoordinateDerivativeSystem ha T Y A scale bound) := by
  choose s r q heq hgrid hsmall using hderiv
  exact ⟨{
    K := LinearMap.range P
    k := k
    heightBound := H
    height_le := hH
    basisMatrix := lifts.basisMatrix
    basis_height := lifts.basis_height
    independent_rat := lifts.independent_rat
    independent_real := lifts.independent_real
    span_eq := lifts.span_eq
    rationalLift := lifts.rationalLift
    geometricLift := lifts.geometricLift
    factorization := lifts.factorization
    rational_horizontal := lifts.rational_horizontal
    geometric_horizontal := lifts.geometric_horizontal
    norm_scaled := fun x => (lifts.norm_scaled x).trans (mul_le_mul_of_nonneg_right hN (norm_nonneg x))
    liftDenominator := lifts.denominator
    liftDenominator_pos := lifts.denominator_pos
    liftDenominator_le := (Nat.cast_le.mpr lifts.denominator_le).trans hH
    rational_on_basis := lifts.rational_on_basis
    derivativeDenominator := D
    derivativeDenominator_pos := hD
    derivativeDenominator_le := hDb
    slow := s
    rational := r
    horizontal := q
    derivative_eq := heq
    derivative_grid := hgrid
    slow_bound := hsmall
  }⟩

end Erdos3

end

section

namespace Erdos3

open Module

theorem transport_coordinate_derivative_system
    {σ E H : Type*} [Fintype σ] [DecidableEq σ]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup H] [Module ℝ H]
    {a d : ℕ} (ha : a ≤ d) (b : Basis (Fin d) ℝ E)
    (η : (Fin a → ℝ) ≃ₗ[ℝ] H) (P : E →ₗ[ℝ] H)
    (hP : ∀ x, η (fun i => b.equivFun x (Fin.castLE ha i)) = P x)
    (T : σ → ℝ) (Y : (σ → ℝ) →ₗ[ℝ] E) (f : E ≃ₗ[ℝ] E)
    (scale : Fin d → ℝ) (bound : ℝ)
    (D : CoordinateDerivativeSystem ha T (b.equivFun.toLinearMap.comp Y)
      (b.equivFun.symm.trans (f.trans b.equivFun)) scale bound) :
    let K := D.K.map η.toLinearMap
    K = Submodule.span ℝ (Set.range (fun j => η ((D.basisMatrix.map (Rat.castHom ℝ)).col j))) ∧
    ∃ R S : K →ₗ[ℝ] E,
      S = f.toLinearMap.comp R ∧
      (∀ x, P (R x) = x.val) ∧ (∀ x, P (S x) = x.val) ∧
      (∀ x, ‖(EuclideanSpace.equiv (Fin d) ℝ).symm
        (fun j => scale j * b.equivFun (S x) j)‖ ≤ bound * ‖η.symm x.val‖) ∧
      (∀ j, ∃ x : K, x.val = η ((D.basisMatrix.map (Rat.castHom ℝ)).col j) ∧
        b.equivFun (R x) ∈ realDenominatorGrid D.liftDenominator) ∧
      ∀ i, ∃ (s r : E) (k : K),
        Y (Pi.basisFun ℝ σ i) = s + f r + S k ∧
        b.equivFun r ∈ realDenominatorGrid D.derivativeDenominator ∧
        ‖(EuclideanSpace.equiv (Fin d) ℝ).symm
          (fun j => scale j * b.equivFun s j)‖ ≤ bound / T i := by
  let K := D.K.map η.toLinearMap
  let eK : D.K ≃ₗ[ℝ] K := η.submoduleMap D.K
  let R : K →ₗ[ℝ] E := b.equivFun.symm.toLinearMap.comp
    (D.rationalLift.comp eK.symm.toLinearMap)
  let S : K →ₗ[ℝ] E := b.equivFun.symm.toLinearMap.comp
    (D.geometricLift.comp eK.symm.toLinearMap)
  have hR (x : K) : b.equivFun (R x) = D.rationalLift (eK.symm x) :=
    b.equivFun.apply_symm_apply _
  have hS (x : K) : b.equivFun (S x) = D.geometricLift (eK.symm x) :=
    b.equivFun.apply_symm_apply _
  have heK (x : K) : (eK.symm x).val = η.symm x.val := rfl
  constructor
  · rw [D.span_eq, Submodule.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨_, ⟨j, rfl⟩, rfl⟩
  refine ⟨R, S, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    apply b.equivFun.injective
    rw [hS, D.factorization]
    change b.equivFun (f (b.equivFun.symm (D.rationalLift (eK.symm x)))) =
      b.equivFun (f (R x))
    rfl
  · intro x
    rw [← hP, hR]
    have h : (fun i => D.rationalLift (eK.symm x) (Fin.castLE ha i)) =
        (eK.symm x).val := funext (D.rational_horizontal (eK.symm x))
    rw [h, heK, LinearEquiv.apply_symm_apply]
  · intro x
    rw [← hP, hS]
    have h : (fun i => D.geometricLift (eK.symm x) (Fin.castLE ha i)) =
        (eK.symm x).val := funext (D.geometric_horizontal (eK.symm x))
    rw [h, heK, LinearEquiv.apply_symm_apply]
  · intro x
    simp only [hS]
    exact D.norm_scaled (eK.symm x)
  · intro j
    obtain ⟨x, hx, hgrid⟩ := D.rational_on_basis j
    refine ⟨eK x, ?_, ?_⟩
    · change η x.val = _
      rw [hx]
    · rw [hR, LinearEquiv.symm_apply_apply]
      exact hgrid
  · intro i
    refine ⟨b.equivFun.symm (D.slow i), b.equivFun.symm (D.rational i),
      eK (D.horizontal i), ?_, ?_, ?_⟩
    · apply b.equivFun.injective
      simp only [map_add, LinearEquiv.apply_symm_apply, hS, LinearEquiv.symm_apply_apply]
      exact D.derivative_eq i
    · simpa only [LinearEquiv.apply_symm_apply] using D.derivative_grid i
    · simpa only [LinearEquiv.apply_symm_apply] using D.slow_bound i

end Erdos3

end

section

namespace Erdos3

theorem exists_uniform_coordinate_derivative_system
    {σ : Type*} [Fintype σ] [DecidableEq σ] {m : ℕ}
    (T : σ → ℝ) (hT : ∀ i, 1 ≤ T i)
    (scale : Fin m → ℝ) (hscale : ∀ j, 1 ≤ scale j)
    (Y : (σ → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (A : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ))
    (hA : ∀ i j, i < j → (LinearMap.toMatrix' A.toLinearMap) i j = 0)
    (hdiag : ∀ i, (LinearMap.toMatrix' A.toLinearMap) i i = 1)
    (l : ℕ) (hl : 0 < l) (R δ : ℝ) (hR : 1 ≤ R) (hδ : 0 < δ)
    (H : Finset (σ → ℤ)) (r : (σ → ℤ) → Fin m → ℝ)
    (hr : ∀ h ∈ H, r h ∈ realDenominatorGrid l)
    (hnorm : ∀ h ∈ H,
      ‖derivativeGridPoint T scale Y (LinearMap.toMatrix' A.toLinearMap) h (r h)‖ ≤ R)
    (hdense : δ * ∏ i, T i ≤ (H.card : ℝ))
    (a : ℕ) (ha : a ≤ m) (Tmin : ℝ)
    (hscalehor : ∀ j, j.val < a → scale j = 1)
    (hblock : ∀ i j, i.val < a → j.val < a →
      (LinearMap.toMatrix' A.toLinearMap) i j = (1 : Matrix (Fin m) (Fin m) ℝ) i j)
    (hfar : ∀ i, a ≤ i.val → Tmin ≤ scale i)
    (p : ℝ) (hp : 0 ≤ p)
    (hdim : ((Fintype.card σ + Fintype.card (Fin m) : ℕ) : ℝ) ≤ p)
    (hlcap : (l : ℝ) ≤ Real.exp p) (hRcap : R ≤ Real.exp p)
    (hδcap : δ⁻¹ ≤ Real.exp p)
    (hmin : Real.exp ((p + 2) ^ 3) < Tmin) (hside : ∀ i, Tmin ≤ T i) :
    Nonempty (CoordinateDerivativeSystem ha T Y A scale (Real.exp ((p + 2) ^ 3))) := by
  obtain ⟨lifts, hN, hheight, I, hI, hIcap, hdecomp⟩ :=
    euclideanDerivative_uniform_lattice_extraction T hT scale hscale Y A hA hdiag
      l hl R δ hR hδ H r hr hnorm hdense a ha Tmin hscalehor hblock hfar
      p hp hdim hlcap hRcap hδcap hmin hside
  exact coordinateDerivativeSystem_of_lifts T Y A scale _ ha _ _ lifts hN hheight
    (l * I) (Nat.mul_pos hl hI) hIcap hdecomp

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

theorem firstCoefficient_coordinate_system
    {σ ι E : Type*} [Fintype σ] [DecidableEq σ] [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (ω : ι → ℕ) (rows : Fin d → FirstCoefficientIndex (fun _ : σ => 1) ω)
    (b : Basis (Fin d) ℝ E) (Y : (σ → ℝ) →ₗ[ℝ] E) (f : E ≃ₗ[ℝ] E)
    (hf : ∀ i j, ω (rows i).val.2 ≤ ω (rows j).val.2 →
      LinearMap.toMatrix b b f.toLinearMap i j = (1 : Matrix (Fin d) (Fin d) ℝ) i j)
    (T : σ → ℝ) (hT : ∀ i, 1 ≤ T i) (l : ℕ) (hl : 0 < l)
    (R δ : ℝ) (hR : 1 ≤ R) (hδ : 0 < δ) (H : Finset (σ → ℤ))
    (r : (σ → ℤ) → Fin d → ℝ) (hr : ∀ h ∈ H, r h ∈ realDenominatorGrid l)
    (hnorm : ∀ h ∈ H,
      ‖derivativeGridPoint T (fun i => monomialScale T (rows i).val.1)
        (b.equivFun.toLinearMap.comp Y) (LinearMap.toMatrix b b f.toLinearMap) h (r h)‖ ≤ R)
    (hdense : δ * ∏ i, T i ≤ (H.card : ℝ))
    (p : ℝ) (hp : 0 ≤ p)
    (hdim : ((Fintype.card σ + Fintype.card (Fin d) : ℕ) : ℝ) ≤ p)
    (hlcap : (l : ℝ) ≤ Real.exp p) (hRcap : R ≤ Real.exp p) (hδcap : δ⁻¹ ≤ Real.exp p)
    (Tmin : ℝ) (hmin : Real.exp ((p + 2) ^ 3) < Tmin) (hside : ∀ i, Tmin ≤ T i) :
    ∃ (e : Equiv.Perm (Fin d)) (a : ℕ) (ha : a ≤ d),
      (∀ i, i.val < a ↔ (rows (e i)).val.1 = 0) ∧
      let b' := b.reindex e.symm
      let Y' := b'.equivFun.toLinearMap.comp Y
      let A' := b'.equivFun.symm.trans (f.trans b'.equivFun)
      Nonempty (CoordinateDerivativeSystem ha T Y' A'
        (fun i => monomialScale T (rows (e i)).val.1) (Real.exp ((p + 2) ^ 3))) := by
  obtain ⟨e, a, ha, hzero, haction⟩ := exists_lattice_ready_firstCoefficient_basis ω rows b
  obtain ⟨htri, hdiag, hblock⟩ := haction f hf
  let b' := b.reindex e.symm
  let Y' := b'.equivFun.toLinearMap.comp Y
  let A' := b'.equivFun.symm.trans (f.trans b'.equivFun)
  let scale := fun i => monomialScale T (rows (e i)).val.1
  let r' := fun h => r h ∘ e
  have hY : Y' = (LinearMap.funLeft ℝ ℝ e).comp (b.equivFun.toLinearMap.comp Y) := by
    apply LinearMap.ext
    intro x
    funext i
    exact congrFun (basis_reindex_equivFun b e (Y x)) i
  have hA : LinearMap.toMatrix' A'.toLinearMap =
      (LinearMap.toMatrix b b f.toLinearMap).submatrix e e := by
    rw [basis_coordinate_linearEquiv_matrix]
    ext i j
    exact basis_reindex_toMatrix b e f.toLinearMap i j
  have hscale : ∀ i, 1 ≤ scale i := fun i => one_le_monomialScale T hT _
  have hTmin : 1 ≤ Tmin := (Real.one_le_exp (by positivity)).trans hmin.le
  obtain ⟨hhor, hfar⟩ := sorted_firstCoefficient_scale_bounds ω (rows ∘ e) hzero T Tmin hTmin hside
  have hr' : ∀ h ∈ H, r' h ∈ realDenominatorGrid l :=
    fun h hh => realDenominatorGrid_comp l (r h) (hr h hh) e
  have hnorm' : ∀ h ∈ H, ‖derivativeGridPoint T scale Y' (LinearMap.toMatrix' A'.toLinearMap)
      h (r' h)‖ ≤ R := by
    intro h hh
    rw [hY, hA]
    exact (derivativeGridPoint_reindex_norm T (fun i => monomialScale T (rows i).val.1)
      (b.equivFun.toLinearMap.comp Y) (LinearMap.toMatrix b b f.toLinearMap) e h (r h)).le.trans
        (hnorm h hh)
  refine ⟨e, a, ha, hzero, ?_⟩
  exact exists_uniform_coordinate_derivative_system T hT scale hscale Y' A' htri hdiag
    l hl R δ hR hδ H r' hr' hnorm' hdense a ha Tmin hhor hblock hfar
    p hp hdim hlcap hRcap hδcap hmin hside

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RationalSpanDerivativeSystem
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E]

noncomputable def basisWeightedCoordinates (b : Basis ι ℝ E) (scale : ι → ℝ) :
    E →ₗ[ℝ] (ι → ℝ) :=
  LinearMap.pi (fun i => scale i • b.coord i)

@[simp] theorem basisWeightedCoordinates_apply (b : Basis ι ℝ E) (scale : ι → ℝ)
    (x : E) (i : ι) :
    basisWeightedCoordinates b scale x i = scale i * b.repr x i := rfl

theorem basisWeightedCoordinates_norm_le_iff [Fintype ι]
    (b : Basis ι ℝ E) (scale : ι → ℝ) (hscale : ∀ i, 0 < scale i)
    {M : ℝ} (hM : 0 ≤ M) (x : E) :
    ‖basisWeightedCoordinates b scale x‖ ≤ M ↔ ∀ i, |b.equivFun x i| ≤ M / scale i := by
  constructor
  · intro hx i
    apply (le_div_iff₀ (hscale i)).mpr
    have hi := (norm_le_pi_norm (basisWeightedCoordinates b scale x) i).trans hx
    simpa only [basisWeightedCoordinates_apply, Real.norm_eq_abs, abs_mul,
      abs_of_pos (hscale i), Basis.equivFun_apply, mul_comm] using hi
  · intro hx
    apply (pi_norm_le_iff_of_nonneg hM).mpr
    intro i
    have hi := (le_div_iff₀ (hscale i)).mp (hx i)
    simpa only [basisWeightedCoordinates_apply, Real.norm_eq_abs, abs_mul,
      abs_of_pos (hscale i), Basis.equivFun_apply, mul_comm] using hi

theorem basisWeightedCoordinates_operator_bound [Fintype ι]
    (b : Basis ι ℝ E) (scale : ι → ℝ) (hscale : ∀ i, 0 < scale i)
    (A : E →ₗ[ℝ] E) (C : ℝ) (hC : 0 ≤ C)
    (hA : ∀ M, 0 ≤ M → ∀ x, (∀ i, |b.equivFun x i| ≤ M / scale i) →
      ∀ i, |b.equivFun (A x) i| ≤ C * M / scale i) (x : E) :
    ‖basisWeightedCoordinates b scale (A x)‖ ≤ C * ‖basisWeightedCoordinates b scale x‖ := by
  apply (basisWeightedCoordinates_norm_le_iff b scale hscale
    (mul_nonneg hC (norm_nonneg _)) (A x)).mpr
  exact hA _ (norm_nonneg _) x
    ((basisWeightedCoordinates_norm_le_iff b scale hscale (norm_nonneg _) x).mp le_rfl)

theorem basisWeightedCoordinates_norm_le_euclidean [Fintype ι]
    (b : Basis ι ℝ E) (scale : ι → ℝ) (x : E) :
    ‖basisWeightedCoordinates b scale x‖ ≤
      ‖(EuclideanSpace.equiv ι ℝ).symm (basisWeightedCoordinates b scale x)‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  exact PiLp.norm_apply_le
    ((EuclideanSpace.equiv ι ℝ).symm (basisWeightedCoordinates b scale x)) i

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct

theorem transport_coordinate_derivatives_to_rational_span
    {σ E V : Type*} [Fintype σ] [DecidableEq σ]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℚ V]
    {a d : ℕ} (ha : a ≤ d) (b : Basis (Fin d) ℝ E)
    (η : (Fin a → ℝ) ≃ₗ[ℝ] (ℝ ⊗[ℚ] V)) (P : E →ₗ[ℝ] (ℝ ⊗[ℚ] V))
    (hP : ∀ x, η (fun i => b.equivFun x (Fin.castLE ha i)) = P x)
    (T : σ → ℝ) (Y : (σ → ℝ) →ₗ[ℝ] E) (f : E ≃ₗ[ℝ] E)
    (scale : Fin d → ℝ) (bound : ℝ)
    (D : CoordinateDerivativeSystem ha T (b.equivFun.toLinearMap.comp Y)
      (b.equivFun.symm.trans (f.trans b.equivFun)) scale bound)
    (K : Submodule ℚ V) (bK : Basis (Fin D.k) ℚ K)
    (hspan : D.K.map η.toLinearMap = K.baseChange ℝ)
    (hbasis : ∀ j, (1 : ℝ) ⊗ₜ[ℚ] (bK j : V) = η ((D.basisMatrix.map (Rat.castHom ℝ)).col j)) :
    ∃ S R : (K.baseChange ℝ) →ₗ[ℝ] E,
      S = f.toLinearMap.comp R ∧ P.comp S = (K.baseChange ℝ).subtype ∧
      P.comp R = (K.baseChange ℝ).subtype ∧
      (∀ x, ‖basisWeightedCoordinates b scale (S x)‖ ≤ bound * ‖η.symm x.val‖) ∧
      (∀ j, b.equivFun (R (realSubmoduleBasis K bK j)) ∈ realDenominatorGrid D.liftDenominator) ∧
      ∃ (small rational : σ → E) (k : σ → K.baseChange ℝ),
        (∀ i, Y (Pi.single i 1) = small i + f (rational i) + S (k i)) ∧
        (∀ i, b.equivFun (rational i) ∈ realDenominatorGrid D.derivativeDenominator) ∧
        (∀ i, ‖basisWeightedCoordinates b scale (small i)‖ ≤ bound / T i) := by
  have hraw := transport_coordinate_derivative_system ha b η P hP T Y f scale bound D
  obtain ⟨_, R₀, S₀, hSR₀, hR₀, hS₀, hnorm₀, hgrid₀, hsystem₀⟩ := hraw
  let eK : (K.baseChange ℝ) ≃ₗ[ℝ] D.K.map η.toLinearMap :=
    LinearEquiv.ofEq _ _ hspan.symm
  have heK (x : K.baseChange ℝ) : (eK x).val = x.val :=
    LinearEquiv.coe_ofEq_apply hspan.symm x
  let S := S₀.comp eK.toLinearMap
  let R := R₀.comp eK.toLinearMap
  have hSR : S = f.toLinearMap.comp R := by
    apply LinearMap.ext
    intro x
    exact LinearMap.congr_fun hSR₀ (eK x)
  have hS : P.comp S = (K.baseChange ℝ).subtype := by
    apply LinearMap.ext
    intro x
    exact (hS₀ (eK x)).trans (heK x)
  have hR : P.comp R = (K.baseChange ℝ).subtype := by
    apply LinearMap.ext
    intro x
    exact (hR₀ (eK x)).trans (heK x)
  refine ⟨S, R, hSR, hS, hR, ?_, ?_, ?_⟩
  · intro x
    have h := (basisWeightedCoordinates_norm_le_euclidean b scale (S x)).trans (hnorm₀ (eK x))
    simpa only [heK] using h
  · intro j
    obtain ⟨x, hx, hg⟩ := hgrid₀ j
    have he : eK (realSubmoduleBasis K bK j) = x := by
      apply Subtype.ext
      exact (heK _).trans ((realSubmoduleBasis_coe K bK j).trans ((hbasis j).trans hx.symm))
    exact (congrArg (fun z => b.equivFun (R₀ z) ∈ realDenominatorGrid D.liftDenominator) he).mpr hg
  · choose small rational k₀ hsystem hgrid hsmall using hsystem₀
    refine ⟨small, rational, fun i => eK.symm (k₀ i), ?_, hgrid, ?_⟩
    · intro i
      have he : S (eK.symm (k₀ i)) = S₀ (k₀ i) :=
        congrArg S₀ (eK.apply_symm_apply (k₀ i))
      have hi : Pi.basisFun ℝ σ i = (Pi.single i 1 : σ → ℝ) := Pi.basisFun_apply ℝ σ i
      exact (congrArg Y hi).symm.trans
        ((hsystem i).trans (congrArg (fun z => small i + f (rational i) + z) he.symm))
    · intro i
      exact (basisWeightedCoordinates_norm_le_euclidean b scale (small i)).trans (hsmall i)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FastHorizontalFactorization
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))

noncomputable def realLayerOneLieSection :
    (ℝ ⊗[ℚ] (L ⧸ F.layer 2)) →ₗ[ℝ] (ℝ ⊗[ℚ] L) :=
  (supportedQuotientSection e (F.layer 2) {i | 2 ≤ ω i} (hF 2)).baseChange ℝ

theorem realLayerOneLieSection_rightInverse (x : ℝ ⊗[ℚ] (L ⧸ F.layer 2)) :
    (F.layer 2).mkQ.baseChange ℝ (F.realLayerOneLieSection e ω hF x) = x :=
  realSupportedQuotientSection_rightInverse e (F.layer 2) {i | 2 ≤ ω i} (hF 2) x

theorem realLayerOneLieSection_coordinate
    (x : ℝ ⊗[ℚ] (L ⧸ F.layer 2)) (i : LayerOneBasisIndex ω) :
    (e.baseChange ℝ).repr (F.realLayerOneLieSection e ω hF x) i =
      ((F.layerOneBasis e ω hF).baseChange ℝ).repr x i :=
  realSupportedQuotientSection_coordinate e (F.layer 2) {i | 2 ≤ ω i} (hF 2) x i

theorem realLayerOneLieSection_coordinate_zero
    (x : ℝ ⊗[ℚ] (L ⧸ F.layer 2)) (i : ι) (hi : 2 ≤ ω i) :
    (e.baseChange ℝ).repr (F.realLayerOneLieSection e ω hF x) i = 0 :=
  realSupportedQuotientSection_coordinate_zero e (F.layer 2) {i | 2 ≤ ω i} (hF 2) x i hi

theorem realLayerOneLieSection_norm [Fintype ι] (x : ℝ ⊗[ℚ] (L ⧸ F.layer 2)) :
    ‖(e.baseChange ℝ).equivFun (F.realLayerOneLieSection e ω hF x)‖ =
      ‖((F.layerOneBasis e ω hF).baseChange ℝ).equivFun x‖ :=
  realSupportedQuotientSection_norm e (F.layer 2) {i | 2 ≤ ω i} (hF 2) x

theorem realLayerOneLieSection_grid [Fintype ι] (l : ℕ)
    (x : ℝ ⊗[ℚ] (L ⧸ F.layer 2))
    (hx : ((F.layerOneBasis e ω hF).baseChange ℝ).equivFun x ∈ realDenominatorGrid l) :
    (e.baseChange ℝ).equivFun (F.realLayerOneLieSection e ω hF x) ∈ realDenominatorGrid l :=
  realSupportedQuotientSection_grid e (F.layer 2) {i | 2 ≤ ω i} (hF 2) l x hx

variable [Fintype σ]

noncomputable def layerOnePolynomialCorrection (a : σ → ℝ ⊗[ℚ] (L ⧸ F.layer 2)) :
    (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group :=
  F.realification.linearPolynomialGroup (fun i => F.realLayerOneLieSection e ω hF (a i))

theorem layerOnePolynomialCorrection_log (a : σ → ℝ ⊗[ℚ] (L ⧸ F.layer 2)) :
    ((F.layerOnePolynomialCorrection e ω hF a).coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) =
      linearPolynomial (fun i => F.realLayerOneLieSection e ω hF (a i)) := rfl

theorem layerOnePolynomialCorrection_horizontal (a : σ → ℝ ⊗[ℚ] (L ⧸ F.layer 2)) (i : σ) :
    (F.layer 2).mkQ.baseChange ℝ
      (coefficients ((F.layerOnePolynomialCorrection e ω hF a).coord :
        VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) (Finsupp.single i 1)) = a i := by
  rw [F.layerOnePolynomialCorrection_log, coefficients_linearPolynomial_single,
    F.realLayerOneLieSection_rightInverse]

theorem layerOnePolynomialCorrection_constant (a : σ → ℝ ⊗[ℚ] (L ⧸ F.layer 2)) :
    coefficients ((F.layerOnePolynomialCorrection e ω hF a).coord :
      VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 := by
  rw [F.layerOnePolynomialCorrection_log, coefficients_linearPolynomial_zero]

theorem layerOnePolynomialCorrection_slow [Fintype ι]
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) {M : ℝ} (hM : 0 ≤ M)
    (a : σ → ℝ ⊗[ℚ] (L ⧸ F.layer 2))
    (ha : ∀ i, ‖((F.layerOneBasis e ω hF).baseChange ℝ).equivFun (a i)‖ ≤ M / T i) :
    F.PolynomialSlowBound e (fun _ => 1) T M (F.layerOnePolynomialCorrection e ω hF a) := by
  apply F.polynomialSlowBound_linear e T hT hM
  intro i j
  have h := norm_le_pi_norm ((e.baseChange ℝ).equivFun (F.realLayerOneLieSection e ω hF (a i))) j
  rw [F.realLayerOneLieSection_norm] at h
  exact h.trans (ha i)

theorem layerOnePolynomialCorrection_grid (l : ℕ)
    (a : σ → ℝ ⊗[ℚ] (L ⧸ F.layer 2))
    (ha : (fun z : σ × LayerOneBasisIndex ω =>
      ((F.layerOneBasis e ω hF).baseChange ℝ).repr (a z.1) z.2) ∈ realDenominatorGrid l) :
    F.PolynomialRationalGrid e (fun _ => 1) l (F.layerOnePolynomialCorrection e ω hF a) := by
  apply F.polynomialRationalGrid_linear
  classical
  obtain ⟨v, hv⟩ := ha
  refine ⟨fun z => if hz : 2 ≤ ω z.2 then 0 else v (z.1, ⟨z.2, hz⟩), ?_⟩
  funext z
  change ((if hz : 2 ≤ ω z.2 then 0 else v (z.1, ⟨z.2, hz⟩) : ℤ) : ℝ) =
    (l : ℝ) * (e.baseChange ℝ).repr (F.realLayerOneLieSection e ω hF (a z.1)) z.2
  by_cases hz : 2 ≤ ω z.2
  · rw [dite_eq_left hz, F.realLayerOneLieSection_coordinate_zero e ω hF _ _ hz]
    simp only [Int.cast_zero, mul_zero]
  · rw [dite_eq_right hz, F.realLayerOneLieSection_coordinate e ω hF _ ⟨z.2, hz⟩]
    exact congrFun hv (z.1, ⟨z.2, hz⟩)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))

noncomputable def realLayerOneCorrection (a : σ → ℝ ⊗[ℚ] (L ⧸ F.layer 2)) :
    F.RealAdaptedPolynomialGroup (fun _ : σ => 1) :=
  F.realAdaptedPolynomialGroupLift (fun _ => 1) e ω hF (F.layerOnePolynomialCorrection e ω hF a)

theorem realLayerOneCorrection_realize (a : σ → ℝ ⊗[ℚ] (L ⧸ F.layer 2)) :
    F.realAdaptedPolynomialGroupHom (fun _ => 1) (F.realLayerOneCorrection e ω hF a) =
      F.layerOnePolynomialCorrection e ω hF a :=
  F.realAdaptedPolynomialGroupHom_lift (fun _ => 1) e ω hF _

theorem realLayerOneCorrection_log (a : σ → ℝ ⊗[ℚ] (L ⧸ F.layer 2)) :
    F.realAdaptedPolynomialMap (fun _ => 1) (F.realLayerOneCorrection e ω hF a).coord =
      linearPolynomial (fun i => F.realLayerOneLieSection e ω hF (a i)) := by
  have he := congrArg (fun g : (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group =>
    (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))) (F.realLayerOneCorrection_realize e ω hF a)
  exact he

theorem realLayerOneCorrection_slow [Fintype ι]
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) {M : ℝ} (hM : 0 ≤ M)
    (a : σ → ℝ ⊗[ℚ] (L ⧸ F.layer 2))
    (ha : ∀ i, ‖((F.layerOneBasis e ω hF).baseChange ℝ).equivFun (a i)‖ ≤ M / T i) :
    F.RealAdaptedCoefficientBound e ω hF (fun _ => 1) T M (F.realLayerOneCorrection e ω hF a).coord := by
  apply (F.realAdaptedCoefficientBound_polynomial_iff e ω hF (fun _ => 1) T hT hM _).mpr
  rw [F.realLayerOneCorrection_realize]
  exact F.layerOnePolynomialCorrection_slow e ω hF T hT hM a ha

theorem realLayerOneCorrection_grid (l : ℕ)
    (a : σ → ℝ ⊗[ℚ] (L ⧸ F.layer 2))
    (ha : (fun z : σ × LayerOneBasisIndex ω =>
      ((F.layerOneBasis e ω hF).baseChange ℝ).repr (a z.1) z.2) ∈ realDenominatorGrid l) :
    F.RealAdaptedCoefficientGrid e ω hF (fun _ => 1) l (F.realLayerOneCorrection e ω hF a).coord := by
  apply (F.realAdaptedCoefficientGrid_polynomial_iff e ω hF (fun _ => 1) l _).mpr
  rw [F.realLayerOneCorrection_realize]
  exact F.layerOnePolynomialCorrection_grid e ω hF l a ha

omit [Fintype σ] in
theorem realLayerOneProjection_coordinate (x : ℝ ⊗[ℚ] L) (i : LayerOneBasisIndex ω) :
    ((F.layerOneBasis e ω hF).baseChange ℝ).repr ((F.layer 2).mkQ.baseChange ℝ x) i =
      (e.baseChange ℝ).repr x i :=
  baseChange_coordinate_eq e (F.layerOneBasis e ω hF) (F.layer 2).mkQ Subtype.val
    (F.layerOneBasis_repr_mk e ω hF) x i

theorem realAdaptedLogDerivative_constant_unit [DecidableEq σ] (i : σ)
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra (fun _ : σ => 1))
    (hx : coefficients (F.realAdaptedPolynomialMap (fun _ => 1) x) 0 = 0) :
    coefficients (F.realAdaptedPolynomialMap (fun _ => 1)
      (F.realAdaptedLogDerivative (Pi.single i 1) x)) 0 =
      coefficients (F.realAdaptedPolynomialMap (fun _ => 1) x) (Finsupp.single i 1) := by
  have he := congrArg
    (fun q : F.realification.adaptedLieSubalgebra (fun _ : σ => 1) => coefficients q.val 0)
    (F.realAdaptedLogDerivative_tensor (Pi.single i 1) x)
  exact he.trans (F.realification.adaptedLogDerivative_constant_unit i
    (F.realAdaptedPolynomialTensor (fun _ => 1) x) hx)

include e ω hF in
theorem realFirstCoefficientDirectionMap_horizontal_unit [DecidableEq σ] (i : σ)
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra (fun _ : σ => 1))
    (hx : coefficients (F.realAdaptedPolynomialMap (fun _ => 1) x) 0 = 0) :
    F.realFirstCoefficientHorizontal (fun _ => 1)
      (F.realFirstCoefficientDirectionMap x (Pi.single i 1)) =
      (F.layer 2).mkQ.baseChange ℝ
        (coefficients (F.realAdaptedPolynomialMap (fun _ => 1) x) (Finsupp.single i 1)) := by
  classical
  have hunit : (Pi.single i (1 : ℝ)) = (fun j => (((Pi.single i (1 : ℚ) : σ → ℚ) j) : ℝ)) := by
    ext j
    simp only [Pi.single_apply]
    split_ifs <;> norm_num
  apply ((F.layerOneBasis e ω hF).baseChange ℝ).repr.injective
  ext j
  rw [F.realFirstCoefficientHorizontal_coordinates e ω hF, hunit,
    F.realFirstCoefficientDirectionMap_rat, F.realFirstCoefficientBasis_polynomial_coordinate]
  change (e.baseChange ℝ).repr (coefficients (F.realAdaptedPolynomialMap (fun _ => 1)
    (F.realAdaptedLogDerivative (Pi.single i 1) x)) 0) j.val = _
  rw [F.realAdaptedLogDerivative_constant_unit i x hx, F.realLayerOneProjection_coordinate]

theorem realLayerOneCorrection_horizontal_derivative [DecidableEq σ]
    (a : σ → ℝ ⊗[ℚ] (L ⧸ F.layer 2)) (i : σ) :
    F.realFirstCoefficientHorizontal (fun _ => 1)
      (F.realFirstCoefficientDirectionMap (F.realLayerOneCorrection e ω hF a).coord (Pi.single i 1)) =
      a i := by
  have hz : coefficients (F.realAdaptedPolynomialMap (fun _ => 1)
      (F.realLayerOneCorrection e ω hF a).coord) 0 = 0 := by
    rw [F.realLayerOneCorrection_log, coefficients_linearPolynomial_zero]
  rw [F.realFirstCoefficientDirectionMap_horizontal_unit e ω hF i _ hz,
    F.realLayerOneCorrection_log, coefficients_linearPolynomial_single,
    F.realLayerOneLieSection_rightInverse]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

open Module VectorPolynomial
open scoped TensorProduct

namespace VectorPolynomial

theorem homogeneous_one_eq_linearPolynomial {σ R V : Type*} [Fintype σ]
    [CommRing R] [AddCommGroup V] [Module R V] (P : VectorPolynomial σ R V)
    (hP : ∀ α, Finsupp.weight (fun _ : σ => (1 : ℕ)) α ≠ 1 → coefficients P α = 0) :
    P = linearPolynomial (fun i => coefficients P (Finsupp.single i 1)) := by
  have hdegree : DegreeLE (fun _ : σ => 1) 1 P := fun α hα => hP α (by omega)
  have hzero : coefficients P 0 = 0 := hP 0 (by simp)
  have h := eq_affine_of_degreeLE_one P hdegree
  simpa only [hzero, monomial, TensorProduct.tmul_zero, zero_add] using h

end VectorPolynomial

namespace NilpotentLieFiltration

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))

theorem realLayerOneLieSection_of_grade (x : ℝ ⊗[ℚ] L)
    (hx : basisGradeProjection (e.baseChange ℝ) ω 1 x = x) :
    F.realLayerOneLieSection e ω hF ((F.layer 2).mkQ.baseChange ℝ x) = x := by
  apply (e.baseChange ℝ).repr.injective
  apply Finsupp.ext
  intro i
  by_cases hi : 2 ≤ ω i
  · rw [F.realLayerOneLieSection_coordinate_zero e ω hF _ i hi]
    have h := congrArg (fun y => (e.baseChange ℝ).repr y i) hx
    rw [basisGradeProjection_repr, ite_eq_right (by omega)] at h
    exact h
  · rw [F.realLayerOneLieSection_coordinate e ω hF _ ⟨i, hi⟩,
      F.realLayerOneProjection_coordinate e ω hF x ⟨i, hi⟩]

theorem homogeneous_one_eq_realLayerOneCorrection_log [Fintype σ]
    (P : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hP : ∀ α, Finsupp.weight (fun _ : σ => (1 : ℕ)) α ≠ 1 → coefficients P α = 0)
    (hgrade : ∀ α, basisGradeProjection (e.baseChange ℝ) ω 1 (coefficients P α) = coefficients P α) :
    F.realAdaptedPolynomialMap (fun _ => 1)
      (F.realLayerOneCorrection e ω hF
        (fun i => (F.layer 2).mkQ.baseChange ℝ (coefficients P (Finsupp.single i 1)))).coord = P := by
  rw [F.realLayerOneCorrection_log]
  have hcoeff : (fun i => F.realLayerOneLieSection e ω hF
      ((F.layer 2).mkQ.baseChange ℝ (coefficients P (Finsupp.single i 1)))) =
        fun i => coefficients P (Finsupp.single i 1) := by
    funext i
    exact F.realLayerOneLieSection_of_grade e ω hF _ (hgrade _)
  rw [hcoeff]
  exact (homogeneous_one_eq_linearPolynomial P hP).symm

end NilpotentLieFiltration
end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))

noncomputable def layerOneGradedMap : (L ⧸ F.layer 2) →ₗ[ℚ] F.AssociatedGraded :=
  (F.gradedPieceProjection e ω hF 1).comp
    (supportedQuotientSection e (F.layer 2) {i | 2 ≤ ω i} (hF 2))

theorem layerOneGradedMap_mk (x : L) :
    F.layerOneGradedMap e ω hF ((F.layer 2).mkQ x) = F.gradedPieceProjection e ω hF 1 x := by
  apply (F.associatedGradedBasis e ω hF).repr.injective
  ext i
  change (F.associatedGradedBasis e ω hF).repr
    (F.gradedPieceProjection e ω hF 1
      (supportedQuotientSection e (F.layer 2) {i | 2 ≤ ω i} (hF 2) ((F.layer 2).mkQ x))) i = _
  rw [F.gradedPieceProjection_coordinate, F.gradedPieceProjection_coordinate]
  by_cases hi : ω i = 1
  · rw [ite_eq_left hi, ite_eq_left hi]
    have hni : ¬2 ≤ ω i := by omega
    exact (supportedQuotientSection_coordinate e (F.layer 2) {i | 2 ≤ ω i}
      (hF 2) ((F.layer 2).mkQ x) ⟨i, hni⟩).trans
        (supportedQuotientBasis_repr_mk e (F.layer 2) {i | 2 ≤ ω i} (hF 2) x ⟨i, hni⟩)
  · rw [ite_eq_right hi, ite_eq_right hi]

theorem realLayerOneGradedMap_mk (x : ℝ ⊗[ℚ] L) :
    (F.layerOneGradedMap e ω hF).baseChange ℝ ((F.layer 2).mkQ.baseChange ℝ x) =
      (F.gradedPieceProjection e ω hF 1).baseChange ℝ x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r x =>
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
      LinearMap.baseChange_tmul, F.layerOneGradedMap_mk]

theorem realLayerOneGradedMap_section (x : ℝ ⊗[ℚ] (L ⧸ F.layer 2)) :
    (F.layerOneGradedMap e ω hF).baseChange ℝ x =
      (F.gradedPieceProjection e ω hF 1).baseChange ℝ (F.realLayerOneLieSection e ω hF x) := by
  change ((F.gradedPieceProjection e ω hF 1).comp
    (supportedQuotientSection e (F.layer 2) {i | 2 ≤ ω i} (hF 2))).baseChange ℝ x = _
  rw [LinearMap.baseChange_comp]
  rfl

noncomputable def layerOneGradedSubmodule (U : LieSubalgebra ℚ F.AssociatedGraded) :
    Submodule ℚ (L ⧸ F.layer 2) :=
  U.toSubmodule.comap (F.layerOneGradedMap e ω hF)

theorem mem_realLayerOneGradedSubmodule (U : LieSubalgebra ℚ F.AssociatedGraded)
    (x : ℝ ⊗[ℚ] (L ⧸ F.layer 2)) :
    x ∈ (F.layerOneGradedSubmodule e ω hF U).baseChange ℝ ↔
      (F.layerOneGradedMap e ω hF).baseChange ℝ x ∈ realificationLieSubalgebra U := by
  rw [layerOneGradedSubmodule, realification_comap]
  rfl

theorem mem_realLayerOneGradedSubmodule_mk (U : LieSubalgebra ℚ F.AssociatedGraded)
    (x : ℝ ⊗[ℚ] L) :
    (F.layer 2).mkQ.baseChange ℝ x ∈ (F.layerOneGradedSubmodule e ω hF U).baseChange ℝ ↔
      (F.gradedPieceProjection e ω hF 1).baseChange ℝ x ∈ realificationLieSubalgebra U := by
  rw [F.mem_realLayerOneGradedSubmodule, F.realLayerOneGradedMap_mk]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (U : LieSubalgebra ℚ F.AssociatedGraded)

theorem realLayerOneCorrection_mem_pointwise (a : σ → ℝ ⊗[ℚ] (L ⧸ F.layer 2))
    (ha : ∀ i, a i ∈ (F.layerOneGradedSubmodule e ω hF U).baseChange ℝ) :
    F.realExtendedSymbolMap (fun _ => 1) (F.realLayerOneCorrection e ω hF a).coord ∈
      realificationLieSubalgebra (F.symbolPointwiseSubalgebra e ω hF (fun _ => 1) U) := by
  apply (F.mem_real_symbolPointwiseSubalgebra_iff_coefficients e ω hF (fun _ => 1) U _).mpr
  intro α
  rw [← F.realSymbolOfPolynomial_realAdaptedPolynomialMap e ω hF,
    F.realGradedSymbolPolynomial_coefficient_of_polynomial,
    F.realLayerOneCorrection_log]
  by_cases hα : ∃ i, Finsupp.single i 1 = α
  · obtain ⟨i, rfl⟩ := hα
    rw [coefficients_linearPolynomial_single]
    simp only [Finsupp.weight_single, one_smul]
    rw [← F.realLayerOneGradedMap_section]
    exact (F.mem_realLayerOneGradedSubmodule e ω hF U (a i)).mp (ha i)
  · rw [coefficients_linearPolynomial_of_ne _ α (by simpa only [not_exists] using hα), map_zero]
    exact (realificationLieSubalgebra U).zero_mem

omit [Fintype σ] in
theorem pointwise_horizontal_coefficient_mem
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra (fun _ : σ => 1))
    (hx : F.realExtendedSymbolMap (fun _ => 1) x ∈
      realificationLieSubalgebra (F.symbolPointwiseSubalgebra e ω hF (fun _ => 1) U)) (i : σ) :
    (F.layer 2).mkQ.baseChange ℝ
      (coefficients (F.realAdaptedPolynomialMap (fun _ => 1) x) (Finsupp.single i 1)) ∈
        (F.layerOneGradedSubmodule e ω hF U).baseChange ℝ := by
  apply (F.mem_realLayerOneGradedSubmodule_mk e ω hF U _).mpr
  have h := (F.mem_real_symbolPointwiseSubalgebra_iff_coefficients e ω hF (fun _ => 1) U _).mp hx
    (Finsupp.single i 1)
  rw [← F.realSymbolOfPolynomial_realAdaptedPolynomialMap e ω hF,
    F.realGradedSymbolPolynomial_coefficient_of_polynomial] at h
  simpa only [Finsupp.weight_single, one_smul] using h

theorem pointwise_horizontal_derivative_mem [DecidableEq σ]
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra (fun _ : σ => 1))
    (hx : F.realExtendedSymbolMap (fun _ => 1) x ∈
      realificationLieSubalgebra (F.symbolPointwiseSubalgebra e ω hF (fun _ => 1) U))
    (hzero : coefficients (F.realAdaptedPolynomialMap (fun _ => 1) x) 0 = 0) (i : σ) :
    F.realFirstCoefficientHorizontal (fun _ => 1)
      (F.realFirstCoefficientDirectionMap x (Pi.single i 1)) ∈
        (F.layerOneGradedSubmodule e ω hF U).baseChange ℝ := by
  rw [F.realFirstCoefficientDirectionMap_horizontal_unit e ω hF i x hzero]
  exact F.pointwise_horizontal_coefficient_mem e ω hF U x hx i

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1))
  (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol (fun _ : σ => 1)))

noncomputable def realFastCoefficientDirectionMap
    (g : F.RealAdaptedPolynomialGroup (fun _ : σ => 1)) :
    (σ → ℝ) →ₗ[ℝ] F.RealFastCoefficientModule (fun _ => 1) (fun _ => Nat.zero_lt_one) U :=
  (F.realFirstCoefficientFastSubmodule (fun _ => 1) (fun _ => Nat.zero_lt_one)
    (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U)).mkQ.comp
      (F.realFirstCoefficientDirectionMap g.coord)

variable {ι : Type*} (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))

include e ω hF

theorem realFastCoefficientDirectionMap_mul
    (g h : F.realFastDiagonalSubgroup (fun _ : σ => 1) U) (v : σ → ℝ) :
    F.realFastCoefficientDirectionMap U (g * h).val v =
      F.realFastCoefficientDirectionMap U g.val v +
        F.realFastCoefficientAction (fun _ => 1) (fun _ => Nat.zero_lt_one) U g
          (F.realFastCoefficientDirectionMap U h.val v) := by
  change (F.realFirstCoefficientFastSubmodule (fun _ => 1) (fun _ => Nat.zero_lt_one)
    (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U)).mkQ
      (F.realFirstCoefficientDirectionMap (g.val * h.val).coord v) = _
  rw [F.realFirstCoefficientDirectionMap_mul e ω hF, map_add]
  rfl

theorem realFastCoefficientDirectionMap_triple
    (a b c : F.realFastDiagonalSubgroup (fun _ : σ => 1) U) (v : σ → ℝ) :
    F.realFastCoefficientDirectionMap U (a * b * c).val v =
      F.realFastCoefficientDirectionMap U a.val v +
        F.realFastCoefficientAction (fun _ => 1) (fun _ => Nat.zero_lt_one) U a
          (F.realFastCoefficientDirectionMap U b.val v) +
        F.realFastCoefficientAction (fun _ => 1) (fun _ => Nat.zero_lt_one) U a
          (F.realFastCoefficientAction (fun _ => 1) (fun _ => Nat.zero_lt_one) U b
            (F.realFastCoefficientDirectionMap U c.val v)) := by
  exact linear_cocycle_triple (F.realFastCoefficientAction (fun _ : σ => 1)
    (fun _ => Nat.zero_lt_one) U)
    (fun g => F.realFastCoefficientDirectionMap U g.val v)
    (fun g h => F.realFastCoefficientDirectionMap_mul U e ω hF g h v) a b c

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped TensorProduct

variable {σ ι L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1))
  (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol (fun _ : σ => 1)))
  (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))

include e ω hF

theorem realFastCoefficient_remove_derivative
    (a b c : F.realFastDiagonalSubgroup (fun _ : σ => 1) U) (v : σ → ℝ)
    (small rational z : F.RealFastCoefficientModule (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) U)
    (hsystem : F.realFastCoefficientDirectionMap U (a * b * c).val v = small +
      F.realFastCoefficientAction (fun _ => 1) (fun _ => Nat.zero_lt_one) U (a * b * c) rational + z) :
    F.realFastCoefficientDirectionMap U b.val v =
      (F.realFastCoefficientAction (fun _ => 1) (fun _ => Nat.zero_lt_one) U a).symm
        (small - F.realFastCoefficientDirectionMap U a.val v) +
      F.realFastCoefficientAction (fun _ => 1) (fun _ => Nat.zero_lt_one) U b
        (F.realFastCoefficientAction (fun _ => 1) (fun _ => Nat.zero_lt_one) U c rational -
          F.realFastCoefficientDirectionMap U c.val v) +
      (F.realFastCoefficientAction (fun _ => 1) (fun _ => Nat.zero_lt_one) U a).symm z := by
  let ρ := F.realFastCoefficientAction (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) U
  apply linear_derivative_remove (ρ a) (ρ c) (ρ (a * b * c)) (ρ b)
    (linear_action_triple ρ a b c)
    _ _ _ _ small rational z
    (F.realFastCoefficientDirectionMap_triple U e ω hF a b c v) hsystem

omit e ω hF [Fintype σ] in
theorem realFastCoefficient_remove_lifts {K : Type*} [AddCommGroup K] [Module ℝ K]
    (a b c : F.realFastDiagonalSubgroup (fun _ : σ => 1) U)
    (S R : K →ₗ[ℝ] F.RealFastCoefficientModule (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) U)
    (hSR : S = (F.realFastCoefficientAction (fun _ => 1) (fun _ => Nat.zero_lt_one) U (a * b * c)).toLinearMap.comp R) :
    (F.realFastCoefficientAction (fun _ => 1) (fun _ => Nat.zero_lt_one) U a).symm.toLinearMap.comp S =
      (F.realFastCoefficientAction (fun _ => 1) (fun _ => Nat.zero_lt_one) U b).toLinearMap.comp
        ((F.realFastCoefficientAction (fun _ => 1) (fun _ => Nat.zero_lt_one) U c).toLinearMap.comp R) := by
  let ρ := F.realFastCoefficientAction (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) U
  exact linear_lift_remove (ρ a) (ρ c) (ρ (a * b * c)) (ρ b)
    (linear_action_triple ρ a b c) S R hSR

omit [Fintype σ] in
theorem realFastCoefficient_remove_horizontal_lifts {K : Type*}
    [AddCommGroup K] [Module ℝ K]
    (a c : F.realFastDiagonalSubgroup (fun _ : σ => 1) U)
    (S R : K →ₗ[ℝ] F.RealFastCoefficientModule (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) U)
    (I : K →ₗ[ℝ] (ℝ ⊗[ℚ] (L ⧸ F.layer 2)))
    (hS : (F.realFastCoefficientHorizontal (fun _ => 1) (fun _ => Nat.zero_lt_one)
      (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U)).comp S = I)
    (hR : (F.realFastCoefficientHorizontal (fun _ => 1) (fun _ => Nat.zero_lt_one)
      (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U)).comp R = I) :
    let P := F.realFastCoefficientHorizontal (fun _ => 1) (fun _ => Nat.zero_lt_one)
      (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U)
    P.comp ((F.realFastCoefficientAction (fun _ => 1) (fun _ => Nat.zero_lt_one) U a).symm.toLinearMap.comp S) = I ∧
      P.comp ((F.realFastCoefficientAction (fun _ => 1) (fun _ => Nat.zero_lt_one) U c).toLinearMap.comp R) = I := by
  exact horizontal_lift_remove _ _ _
    (F.realFastCoefficientAction_horizontal (fun _ => 1) (fun _ => Nat.zero_lt_one) U e ω hF a)
    (F.realFastCoefficientAction_horizontal (fun _ => 1) (fun _ => Nat.zero_lt_one) U e ω hF c) S R I hS hR

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module NilpotentLieBCHGroup
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (w : σ → ℕ) (U : LieSubalgebra ℚ F.AssociatedGraded)

noncomputable def realPointwisePolynomialSubgroup : Subgroup (F.RealAdaptedPolynomialGroup w) :=
  (show Subgroup (F.RealPolynomialSymbolGroup w) from
    realLieSubgroup (realificationLieSubalgebra (F.symbolPointwiseSubalgebra e ω hF w U))).comap
      ((F.realPolynomialSymbolHom e ω hF w).comp (F.realAdaptedPolynomialGroupHom w))

theorem mem_realPointwisePolynomialSubgroup (g : F.RealAdaptedPolynomialGroup w) :
    g ∈ F.realPointwisePolynomialSubgroup e ω hF w U ↔
      F.realExtendedSymbolMap w g.coord ∈
        realificationLieSubalgebra (F.symbolPointwiseSubalgebra e ω hF w U) := by
  change F.realSymbolOfPolynomial e ω hF w (F.realAdaptedPolynomialMap w g.coord) ∈
    realificationLieSubalgebra (F.symbolPointwiseSubalgebra e ω hF w U) ↔ _
  rw [F.realSymbolOfPolynomial_realAdaptedPolynomialMap]

omit w in
theorem realLayerOneCorrection_mem_pointwiseSubgroup [Fintype σ]
    (a : σ → ℝ ⊗[ℚ] (L ⧸ F.layer 2))
    (ha : ∀ i, a i ∈ (F.layerOneGradedSubmodule e ω hF U).baseChange ℝ) :
    F.realLayerOneCorrection e ω hF a ∈ F.realPointwisePolynomialSubgroup e ω hF (fun _ => 1) U := by
  apply (F.mem_realPointwisePolynomialSubgroup e ω hF (fun _ => 1) U _).mpr
  exact F.realLayerOneCorrection_mem_pointwise e ω hF U a ha

end Erdos3.NilpotentLieFiltration

namespace Erdos3.NilpotentLieFiltration

open Module NilpotentLieBCHGroup
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (w : σ → ℕ) (U : LieSubalgebra ℚ F.AssociatedGraded)
  (W : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))

theorem adaptedReducedRealSymbolHom_coord (g : F.RealAdaptedPolynomialGroup w) :
    (F.adaptedReducedRealSymbolHom w g).coord =
      (F.quotientTopSymbolMap w).toLinearMap.baseChange ℝ (F.realExtendedSymbolMap w g.coord) := by
  change ((F.quotientTopSymbolMap w).toLinearMap.comp
    (F.polynomialSymbolMap w).toLinearMap).baseChange ℝ g.coord = _
  rw [LinearMap.baseChange_comp]
  rfl

theorem realPointwisePolynomialSubgroup_le_fast
    (hU : (F.symbolPointwiseSubalgebra e ω hF w U).map (F.quotientTopSymbolMap w) ≤
      F.reducedSquareFastDiagonalSubalgebra w W) :
    F.realPointwisePolynomialSubgroup e ω hF w U ≤ F.realFastDiagonalSubgroup w W := by
  intro g hg
  have hs := (F.mem_realPointwisePolynomialSubgroup e ω hF w U g).mp hg
  apply (F.mem_realFastDiagonalSubgroup w W g).mpr
  rw [F.adaptedReducedRealSymbolHom_coord]
  have hm : (F.quotientTopSymbolMap w).toLinearMap.baseChange ℝ
      (F.realExtendedSymbolMap w g.coord) ∈
      ((F.symbolPointwiseSubalgebra e ω hF w U).toSubmodule.map
        (F.quotientTopSymbolMap w).toLinearMap).baseChange ℝ := by
    rw [realification_map]
    exact ⟨_, hs, rfl⟩
  exact Submodule.baseChange_mono ℝ hU hm

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module NilpotentLieBCHGroup

theorem realAdaptedCoefficientBound_inv {σ ι L : Type*}
    [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
    (w : σ → ℕ) (T : σ → ℝ) (M : ℝ) (g : F.RealAdaptedPolynomialGroup w)
    (hg : F.RealAdaptedCoefficientBound e ω hF w T M g.coord) :
    F.RealAdaptedCoefficientBound e ω hF w T M (g⁻¹).coord := by
  simpa only [RealAdaptedCoefficientBound, coord_inv, map_neg, Finsupp.neg_apply, abs_neg] using hg

theorem realFastCoefficientAction_symm {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L (s + 1)) (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))
    (g : F.realFastDiagonalSubgroup w U) (x : F.RealFastCoefficientModule w hw U) :
    (F.realFastCoefficientAction w hw U g).symm x = F.realFastCoefficientAction w hw U g⁻¹ x :=
  congrArg (fun A : F.RealFastCoefficientModule w hw U ≃ₗ[ℝ] F.RealFastCoefficientModule w hw U => A x)
    (map_inv (F.realFastCoefficientAction w hw U) g).symm

theorem fastCoefficientAdjoint_norm_bound {σ ι κ L : Type*}
    [Fintype κ] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
    (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))
    (b : Basis κ ℝ (F.RealFastCoefficientModule w hw U))
    (R : (κ → ℝ) →ₗ[ℝ] F.RealFirstCoefficientModule w)
    (hR : ∀ y, (F.realFirstCoefficientFastSubmodule w hw
      (F.reducedSquareFastRelativeSubmodule w U)).mkQ (R y) = b.equivFun.symm y)
    (rows : κ → FirstCoefficientIndex w ω) (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    (Cproj Clift D : ℝ) (hCproj : 0 ≤ Cproj) (hClift : 0 ≤ Clift) (hD : 0 ≤ D)
    (hproj : ∀ M, 0 ≤ M → ∀ x, F.FirstCoefficientSlowBound e ω hF w T M x →
      ∀ i, |b.equivFun ((F.realFirstCoefficientFastSubmodule w hw
        (F.reducedSquareFastRelativeSubmodule w U)).mkQ x) i| ≤
          Cproj * M / monomialScale T (rows i).val.1)
    (hlift : ∀ M, 0 ≤ M → ∀ y, (∀ i, |y i| ≤ M / monomialScale T (rows i).val.1) →
      F.FirstCoefficientSlowBound e ω hF w T (Clift * M) (R y))
    (g : F.realFastDiagonalSubgroup w U)
    (had : ∀ M, 0 ≤ M → ∀ x, F.FirstCoefficientSlowBound e ω hF w T M x →
      F.FirstCoefficientSlowBound e ω hF w T (D * M) (F.realFirstCoefficientAdjoint w g.val x))
    (x : F.RealFastCoefficientModule w hw U) :
    ‖basisWeightedCoordinates b (fun i => monomialScale T (rows i).val.1)
        (F.realFastCoefficientAction w hw U g x)‖ ≤
      (Cproj * D * Clift) * ‖basisWeightedCoordinates b (fun i => monomialScale T (rows i).val.1) x‖ := by
  apply basisWeightedCoordinates_operator_bound b (fun i => monomialScale T (rows i).val.1)
    (fun i => monomialScale_pos T hT _) (F.realFastCoefficientAction w hw U g).toLinearMap
    (Cproj * D * Clift) (mul_nonneg (mul_nonneg hCproj hD) hClift)
  intro M hM y hy
  exact F.fastCoefficientAdjoint_weighted_bound e ω hF w hw U b R hR rows T
    Cproj Clift D hClift hD hproj hlift g had hM y hy

theorem fastCoefficientDirection_norm_bound {σ ι κ L : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype κ] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
    (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol (fun _ : σ => 1)))
    (b : Basis κ ℝ (F.RealFastCoefficientModule (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) U))
    (rows : κ → FirstCoefficientIndex (fun _ : σ => 1) ω)
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) (Cproj D : ℝ) (hCproj : 0 ≤ Cproj) (hD : 0 ≤ D)
    (hproj : ∀ M, 0 ≤ M → ∀ x, F.FirstCoefficientSlowBound e ω hF (fun _ : σ => 1) T M x →
      ∀ j, |b.equivFun ((F.realFirstCoefficientFastSubmodule (fun _ => 1) (fun _ => Nat.zero_lt_one)
        (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U)).mkQ x) j| ≤
          Cproj * M / monomialScale T (rows j).val.1)
    (g : F.RealAdaptedPolynomialGroup (fun _ : σ => 1))
    (hg : ∀ i, F.FirstCoefficientSlowBound e ω hF (fun _ => 1) T (D / T i)
      (F.realFirstCoefficientDirectionMap g.coord (Pi.single i 1))) (i : σ) :
    ‖basisWeightedCoordinates b (fun j => monomialScale T (rows j).val.1)
        (F.realFastCoefficientDirectionMap U g (Pi.single i 1))‖ ≤ Cproj * D / T i := by
  apply (basisWeightedCoordinates_norm_le_iff b (fun j => monomialScale T (rows j).val.1)
    (fun j => monomialScale_pos T hT _) (div_nonneg (mul_nonneg hCproj hD) (hT i).le) _).mpr
  intro j
  have h := hproj (D / T i) (div_nonneg hD (hT i).le) _ (hg i) j
  change |b.equivFun ((F.realFirstCoefficientFastSubmodule (fun _ => 1) (fun _ => Nat.zero_lt_one)
    (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U)).mkQ
      (F.realFirstCoefficientDirectionMap g.coord (Pi.single i 1))) j| ≤ _
  simpa only [mul_div_assoc] using h

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (U : LieSubalgebra ℚ F.AssociatedGraded)
  (W : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol (fun _ : σ => 1)))
  (hU : (F.symbolPointwiseSubalgebra e ω hF (fun _ : σ => 1) U).map
    (F.quotientTopSymbolMap (fun _ => 1)) ≤ F.reducedSquareFastDiagonalSubalgebra (fun _ => 1) W)

local notation "𝓗" => ℝ ⊗[ℚ] (L ⧸ F.layer 2)
local notation "𝓔" => F.RealFastCoefficientModule (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) W
local notation "𝓖" => F.realFastDiagonalSubgroup (fun _ : σ => 1) W
local notation "𝓟" => F.realFastCoefficientHorizontal (fun _ : σ => 1) (fun _ => Nat.zero_lt_one)
  (F.reducedSquareFastRelativeSubmodule (fun _ => 1) W)

noncomputable def realFastLayerOneCorrection (a : σ → 𝓗)
    (ha : ∀ i, a i ∈ (F.layerOneGradedSubmodule e ω hF U).baseChange ℝ) : 𝓖 :=
  ⟨F.realLayerOneCorrection e ω hF a,
    F.realPointwisePolynomialSubgroup_le_fast e ω hF (fun _ => 1) U W hU
      (F.realLayerOneCorrection_mem_pointwiseSubgroup e ω hF U a ha)⟩

theorem realFastLayerOneCorrection_horizontal [DecidableEq σ] (a : σ → 𝓗)
    (ha : ∀ i, a i ∈ (F.layerOneGradedSubmodule e ω hF U).baseChange ℝ) (i : σ) :
    𝓟 (F.realFastCoefficientDirectionMap W
      (F.realFastLayerOneCorrection e ω hF U W hU a ha).val (Pi.single i 1)) = a i := by
  change F.realFirstCoefficientHorizontal (fun _ => 1)
    (F.realFirstCoefficientDirectionMap (F.realLayerOneCorrection e ω hF a).coord (Pi.single i 1)) = _
  exact F.realLayerOneCorrection_horizontal_derivative e ω hF a i

theorem realFastLayerOneCorrection_slow [Fintype ι]
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) {M : ℝ} (hM : 0 ≤ M) (a : σ → 𝓗)
    (ha : ∀ i, a i ∈ (F.layerOneGradedSubmodule e ω hF U).baseChange ℝ)
    (hbound : ∀ i, ‖((F.layerOneBasis e ω hF).baseChange ℝ).equivFun (a i)‖ ≤ M / T i) :
    F.RealAdaptedCoefficientBound e ω hF (fun _ => 1) T M
      (F.realFastLayerOneCorrection e ω hF U W hU a ha).val.coord :=
  F.realLayerOneCorrection_slow e ω hF T hT hM a hbound

theorem realFastLayerOneCorrection_grid (l : ℕ) (a : σ → 𝓗)
    (ha : ∀ i, a i ∈ (F.layerOneGradedSubmodule e ω hF U).baseChange ℝ)
    (hgrid : (fun z : σ × LayerOneBasisIndex ω =>
      ((F.layerOneBasis e ω hF).baseChange ℝ).repr (a z.1) z.2) ∈ realDenominatorGrid l) :
    F.RealAdaptedCoefficientGrid e ω hF (fun _ => 1) l
      (F.realFastLayerOneCorrection e ω hF U W hU a ha).val.coord :=
  F.realLayerOneCorrection_grid e ω hF l a hgrid

include hU in
theorem realFast_horizontal_normalization [DecidableEq σ]
    (B : 𝓖) (K : Submodule ℝ 𝓗) (S R : K →ₗ[ℝ] 𝓔)
    (hSR : S = (F.realFastCoefficientAction (fun _ => 1) (fun _ => Nat.zero_lt_one) W B).toLinearMap.comp R)
    (hS : (𝓟).comp S = K.subtype) (hR : (𝓟).comp R = K.subtype)
    (small rational : σ → 𝓔) (k : σ → K)
    (hsystem : ∀ i, F.realFastCoefficientDirectionMap W B.val (Pi.single i 1) = small i +
      F.realFastCoefficientAction (fun _ => 1) (fun _ => Nat.zero_lt_one) W B (rational i) + S (k i))
    (hsmall : ∀ i, 𝓟 (small i) ∈ (F.layerOneGradedSubmodule e ω hF U).baseChange ℝ)
    (hrational : ∀ i, 𝓟 (rational i) ∈ (F.layerOneGradedSubmodule e ω hF U).baseChange ℝ)
    (hk : ∀ i, (k i).val ∈ (F.layerOneGradedSubmodule e ω hF U).baseChange ℝ) :
    ∃ a B' c : 𝓖,
      a.val = F.realLayerOneCorrection e ω hF (fun i => 𝓟 (small i)) ∧
      c.val = F.realLayerOneCorrection e ω hF (fun i => 𝓟 (rational i)) ∧
      (B.val ∈ F.realPointwisePolynomialSubgroup e ω hF (fun _ => 1) U →
        B'.val ∈ F.realPointwisePolynomialSubgroup e ω hF (fun _ => 1) U) ∧
      coefficients (F.realAdaptedPolynomialMap (fun _ => 1) B'.val.coord) 0 =
        coefficients (F.realAdaptedPolynomialMap (fun _ => 1) B.val.coord) 0 ∧
      (coefficients (F.realAdaptedPolynomialMap (fun _ => 1) B.val.coord) 0 = 0 →
        ∀ i, (F.layer 2).mkQ.baseChange ℝ
          (coefficients (F.realAdaptedPolynomialMap (fun _ => 1) B'.val.coord) (Finsupp.single i 1)) =
          (k i).val) ∧
      let ρ := F.realFastCoefficientAction (fun _ => 1) (fun _ => Nat.zero_lt_one) W
      let Y := fun (g : 𝓖) i => F.realFastCoefficientDirectionMap W g.val (Pi.single i 1)
      let S' := (ρ a).symm.toLinearMap.comp S
      let R' := (ρ c).toLinearMap.comp R
      let small' := fun i => (ρ a).symm (small i - Y a i)
      let rational' := fun i => ρ c (rational i) - Y c i
      a * B' * c = B ∧ S' = (ρ B').toLinearMap.comp R' ∧
        (𝓟).comp S' = K.subtype ∧ (𝓟).comp R' = K.subtype ∧
        ∀ i, Y B' i = small' i + ρ B' (rational' i) + S' (k i) ∧
          𝓟 (small' i) = 0 ∧ 𝓟 (rational' i) = 0 ∧ 𝓟 (Y B' i) = (k i).val ∧
          𝓟 (Y B' i) ∈ (F.layerOneGradedSubmodule e ω hF U).baseChange ℝ ⊓ K := by
  let a := F.realFastLayerOneCorrection e ω hF U W hU (fun i => 𝓟 (small i)) hsmall
  let c := F.realFastLayerOneCorrection e ω hF U W hU (fun i => 𝓟 (rational i)) hrational
  let ρ := F.realFastCoefficientAction (fun _ => 1) (fun _ => Nat.zero_lt_one) W
  let Y := fun (g : 𝓖) i => F.realFastCoefficientDirectionMap W g.val (Pi.single i 1)
  have hdata := cocycle_horizontal_normalization ρ Y
    (fun g h i => F.realFastCoefficientDirectionMap_mul W e ω hF g h (Pi.single i 1))
    𝓟 (F.realFastCoefficientAction_horizontal (fun _ => 1) (fun _ => Nat.zero_lt_one) W e ω hF)
    ((F.layerOneGradedSubmodule e ω hF U).baseChange ℝ) K B a c S R hSR hS hR small rational k hsystem
    (fun i => F.realFastLayerOneCorrection_horizontal e ω hF U W hU _ hsmall i)
    (fun i => F.realFastLayerOneCorrection_horizontal e ω hF U W hU _ hrational i) hk
  have hpointwise : B.val ∈ F.realPointwisePolynomialSubgroup e ω hF (fun _ => 1) U →
      (a⁻¹ * B * c⁻¹).val ∈ F.realPointwisePolynomialSubgroup e ω hF (fun _ => 1) U := by
    intro hB
    let G := F.realPointwisePolynomialSubgroup e ω hF (fun _ : σ => 1) U
    exact G.mul_mem (G.mul_mem (G.inv_mem
      (F.realLayerOneCorrection_mem_pointwiseSubgroup e ω hF U _ hsmall)) hB)
        (G.inv_mem (F.realLayerOneCorrection_mem_pointwiseSubgroup e ω hF U _ hrational))
  have hzeroa : coefficients (F.realAdaptedPolynomialMap (fun _ => 1) a.val.coord) 0 = 0 := by
    change coefficients (F.realAdaptedPolynomialMap (fun _ => 1)
      (F.realLayerOneCorrection e ω hF _).coord) 0 = 0
    rw [F.realLayerOneCorrection_log, coefficients_linearPolynomial_zero]
  have hzeroc : coefficients (F.realAdaptedPolynomialMap (fun _ => 1) c.val.coord) 0 = 0 := by
    change coefficients (F.realAdaptedPolynomialMap (fun _ => 1)
      (F.realLayerOneCorrection e ω hF _).coord) 0 = 0
    rw [F.realLayerOneCorrection_log, coefficients_linearPolynomial_zero]
  have hconst := F.realAdapted_factor_middle_constant (fun _ => 1) B.val a.val
    (a⁻¹ * B * c⁻¹).val c.val (congrArg Subtype.val hdata.1) hzeroa hzeroc
  have hlinear : coefficients (F.realAdaptedPolynomialMap (fun _ => 1) B.val.coord) 0 = 0 →
      ∀ i, (F.layer 2).mkQ.baseChange ℝ
        (coefficients (F.realAdaptedPolynomialMap (fun _ => 1) (a⁻¹ * B * c⁻¹).val.coord)
          (Finsupp.single i 1)) = (k i).val := by
    intro hz i
    have hd := F.realFirstCoefficientDirectionMap_horizontal_unit e ω hF i
      (a⁻¹ * B * c⁻¹).val.coord (hconst.trans hz)
    have he : 𝓟 (Y (a⁻¹ * B * c⁻¹) i) = (F.layer 2).mkQ.baseChange ℝ
        (coefficients (F.realAdaptedPolynomialMap (fun _ => 1) (a⁻¹ * B * c⁻¹).val.coord)
          (Finsupp.single i 1)) := hd
    exact he.symm.trans (hdata.2.2.2.2 i).2.2.2.1
  exact ⟨a, a⁻¹ * B * c⁻¹, c, rfl, rfl, hpointwise, hconst, hlinear, hdata⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [Fintype σ] [Fintype ι] [DecidableEq σ]
  [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (U : LieSubalgebra ℚ F.AssociatedGraded)
  (W : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol (fun _ : σ => 1)))

local notation "𝓗" => ℝ ⊗[ℚ] (L ⧸ F.layer 2)
local notation "𝓔" => F.RealFastCoefficientModule (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) W
local notation "𝓖" => F.realFastDiagonalSubgroup (fun _ : σ => 1) W
local notation "𝓟" => F.realFastCoefficientHorizontal (fun _ : σ => 1) (fun _ => Nat.zero_lt_one)
  (F.reducedSquareFastRelativeSubmodule (fun _ => 1) W)
local notation "𝓤" => Submodule.baseChange ℝ (F.layerOneGradedSubmodule e ω hF U)
local notation "cH" => Basis.equivFun (Basis.baseChange ℝ (F.layerOneBasis e ω hF))
local notation "ρ" => F.realFastCoefficientAction (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) W
local notation "Y" => (fun (g : 𝓖) i => F.realFastCoefficientDirectionMap W (Subtype.val g) (Pi.single i 1))

theorem realFast_bounded_horizontal_normalization
    (hU : (F.symbolPointwiseSubalgebra e ω hF (fun _ : σ => 1) U).map
      (F.quotientTopSymbolMap (fun _ => 1)) ≤ F.reducedSquareFastDiagonalSubalgebra (fun _ => 1) W)
    (g : 𝓖) (hzero : coefficients (F.realAdaptedPolynomialMap (fun _ => 1) g.val.coord) 0 = 0)
    (K : Submodule ℝ 𝓗) (S R : K →ₗ[ℝ] 𝓔) (hSR : S = (ρ g).toLinearMap.comp R)
    (hS : (𝓟).comp S = K.subtype) (hR : (𝓟).comp R = K.subtype)
    (small rational : σ → 𝓔) (k : σ → K)
    (hsystem : ∀ i, Y g i = small i + ρ g (rational i) + S (k i))
    (hsmall : ∀ i, 𝓟 (small i) ∈ 𝓤) (hrational : ∀ i, 𝓟 (rational i) ∈ 𝓤)
    (hk : ∀ i, (k i).val ∈ 𝓤)
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ i, ‖cH (𝓟 (small i))‖ ≤ M / T i)
    (l : ℕ) (hgrid : ∀ i, cH (𝓟 (rational i)) ∈ realDenominatorGrid l) :
    ∃ a g' q : 𝓖,
      a.val = F.realLayerOneCorrection e ω hF (fun i => 𝓟 (small i)) ∧
      q.val = F.realLayerOneCorrection e ω hF (fun i => 𝓟 (rational i)) ∧
      F.RealAdaptedCoefficientBound e ω hF (fun _ => 1) T M a.val.coord ∧
      F.RealAdaptedCoefficientGrid e ω hF (fun _ => 1) l q.val.coord ∧
      coefficients (F.realAdaptedPolynomialMap (fun _ => 1) g'.val.coord) 0 = 0 ∧
      (∀ i, (F.layer 2).mkQ.baseChange ℝ
        (coefficients (F.realAdaptedPolynomialMap (fun _ => 1) g'.val.coord) (Finsupp.single i 1)) =
          (k i).val) ∧
      let S' := (ρ a).symm.toLinearMap.comp S
      let R' := (ρ q).toLinearMap.comp R
      let small' := fun i => (ρ a).symm (small i - Y a i)
      let rational' := fun i => ρ q (rational i) - Y q i
      a * g' * q = g ∧ S' = (ρ g').toLinearMap.comp R' ∧
        (𝓟).comp S' = K.subtype ∧ (𝓟).comp R' = K.subtype ∧
        ∀ i, Y g' i = small' i + ρ g' (rational' i) + S' (k i) ∧
          𝓟 (small' i) = 0 ∧ 𝓟 (rational' i) = 0 ∧ 𝓟 (Y g' i) = (k i).val ∧
          𝓟 (Y g' i) ∈ 𝓤 ⊓ K := by
  classical
  have h := F.realFast_horizontal_normalization (σ := σ) (ι := ι) e ω hF U W hU
    g K S R hSR hS hR small rational k hsystem hsmall hrational hk
  obtain ⟨a, g', q, ha, hq, _, hconst, hlinear, hnew⟩ := h
  refine ⟨a, g', q, ha, hq, ?_, ?_, hconst.trans hzero, hlinear hzero, hnew⟩
  · rw [ha]
    exact F.realLayerOneCorrection_slow e ω hF T hT hM (fun i => 𝓟 (small i)) hbound
  · rw [hq]
    apply F.realLayerOneCorrection_grid e ω hF
    choose z hz using hgrid
    refine ⟨fun x => z x.1 x.2, ?_⟩
    funext x
    exact congrFun (hz x.1) x.2

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [Fintype σ] [Fintype ι] [DecidableEq σ]
  [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (U : LieSubalgebra ℚ F.AssociatedGraded)
  (W : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol (fun _ : σ => 1)))

local notation "𝓗" => ℝ ⊗[ℚ] (L ⧸ F.layer 2)
local notation "𝓔" => F.RealFastCoefficientModule (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) W
local notation "𝓖" => F.realFastDiagonalSubgroup (fun _ : σ => 1) W
local notation "𝓟" => F.realFastCoefficientHorizontal (fun _ : σ => 1) (fun _ => Nat.zero_lt_one)
  (F.reducedSquareFastRelativeSubmodule (fun _ => 1) W)
local notation "𝓤" => Submodule.baseChange ℝ (F.layerOneGradedSubmodule e ω hF U)
local notation "cH" => Basis.equivFun (Basis.baseChange ℝ (F.layerOneBasis e ω hF))
local notation "ρ" => F.realFastCoefficientAction (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) W
local notation "Y" => (fun (g : 𝓖) i => F.realFastCoefficientDirectionMap W (Subtype.val g) (Pi.single i 1))

theorem realFast_controlled_horizontal_factorization
    (hU : (F.symbolPointwiseSubalgebra e ω hF (fun _ : σ => 1) U).map
      (F.quotientTopSymbolMap (fun _ => 1)) ≤ F.reducedSquareFastDiagonalSubalgebra (fun _ => 1) W)
    (g₀ : 𝓖) (hzero : coefficients (F.realAdaptedPolynomialMap (fun _ => 1) g₀.val.coord) 0 = 0)
    (K : Submodule ℝ 𝓗) (S R : K →ₗ[ℝ] 𝓔) (hSR : S = (ρ g₀).toLinearMap.comp R)
    (hS : (𝓟).comp S = K.subtype) (hR : (𝓟).comp R = K.subtype)
    (small rational : σ → 𝓔) (k : σ → K)
    (hsystem : ∀ i, Y g₀ i = small i + ρ g₀ (rational i) + S (k i))
    (hsmall : ∀ i, 𝓟 (small i) ∈ 𝓤) (hrational : ∀ i, 𝓟 (rational i) ∈ 𝓤)
    (hk : ∀ i, (k i).val ∈ 𝓤)
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ i, ‖cH (𝓟 (small i))‖ ≤ M / T i)
    (l : ℕ) (hgrid : ∀ i, cH (𝓟 (rational i)) ∈ realDenominatorGrid l) :
    ∃ a g c : 𝓖, a * g * c = g₀ ∧
      F.RealAdaptedCoefficientBound e ω hF (fun _ => 1) T M a.val.coord ∧
      F.RealAdaptedCoefficientGrid e ω hF (fun _ => 1) l c.val.coord ∧
      (∀ i, (F.layer 2).mkQ.baseChange ℝ
        (coefficients (F.realAdaptedPolynomialMap (fun _ => 1) g.val.coord) (Finsupp.single i 1)) =
          (k i).val) ∧
      (∀ i, 𝓟 (Y a i) = 𝓟 (small i)) ∧ (∀ i, 𝓟 (Y c i) = 𝓟 (rational i)) := by
  have hnorm := F.realFast_bounded_horizontal_normalization e ω hF U W hU
    g₀ hzero K S R hSR hS hR small rational k hsystem hsmall hrational hk T hT M hM hbound l hgrid
  obtain ⟨a, g, c, ha, hc, habound, hcgrid, _, hlinear, hnew⟩ := hnorm
  refine ⟨a, g, c, hnew.1, habound, hcgrid, hlinear, ?_, ?_⟩
  · intro i
    change F.realFirstCoefficientHorizontal (fun _ : σ => 1)
      (F.realFirstCoefficientDirectionMap a.val.coord (Pi.single i 1)) = _
    rw [ha]
    exact F.realLayerOneCorrection_horizontal_derivative e ω hF (fun j => 𝓟 (small j)) i
  · intro i
    change F.realFirstCoefficientHorizontal (fun _ : σ => 1)
      (F.realFirstCoefficientDirectionMap c.val.coord (Pi.single i 1)) = _
    rw [hc]
    exact F.realLayerOneCorrection_horizontal_derivative e ω hF (fun j => 𝓟 (rational j)) i

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PositivePolynomialLayerBases
noncomputable section
namespace OAI

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

noncomputable def positiveCoefficientLayer (a : BoxedDegreeIndex bound) : Submodule ℚ L := by
  classical
  exact if boxedDegreeMonomial a = 0 then ⊥ else F.layer (fun i => (a i).val)

theorem mem_positiveCoefficientLayer (a : BoxedDegreeIndex bound) (x : L) :
    x ∈ F.positiveCoefficientLayer a ↔
      x ∈ F.layer (fun i => (a i).val) ∧ (boxedDegreeMonomial a = 0 → x = 0) := by
  classical
  by_cases ha : boxedDegreeMonomial a = 0
  · have hzero : (fun i => (a i).val) = 0 := by
      funext i
      have h := congrArg (fun b : σ →₀ ℕ => b i) ha
      simpa only [boxedDegreeMonomial_apply, Finsupp.zero_apply, Pi.zero_apply] using h
    simp [positiveCoefficientLayer, ha, hzero, F.zero_eq_top]
  · simp [positiveCoefficientLayer, ha]

theorem boxedPolynomial_positive (f : ∀ a : BoxedDegreeIndex bound, F.positiveCoefficientLayer a) :
    boxedPolynomial (fun a => (f a).val) ∈ F.positivePolynomialAlgebra := by
  constructor
  · intro a
    by_cases ha : (fun i => a i) ≤ bound
    · obtain ⟨b, rfl⟩ := exists_boxedDegreeMonomial a ha
      rw [boxedPolynomial_coefficient]
      simpa only [boxedDegreeMonomial_apply] using
        ((F.mem_positiveCoefficientLayer b (f b).val).mp (f b).property).1
    · rw [boxedPolynomial_coefficient_outside _ a ha]
      exact Submodule.zero_mem _
  · obtain ⟨b, hb⟩ := exists_boxedDegreeMonomial (bound := bound) 0 (fun i => Nat.zero_le _)
    rw [← hb, boxedPolynomial_coefficient]
    exact ((F.mem_positiveCoefficientLayer b (f b).val).mp (f b).property).2 hb

noncomputable def positivePolynomialCoefficientEquiv :
    F.positivePolynomialAlgebra ≃ₗ[ℚ] (∀ a : BoxedDegreeIndex bound, F.positiveCoefficientLayer a) where
  toFun p a := ⟨coefficients p.val (boxedDegreeMonomial a),
    (F.mem_positiveCoefficientLayer a _).mpr ⟨by
      simpa only [boxedDegreeMonomial_apply] using p.property.1 (boxedDegreeMonomial a),
      fun ha => by rw [ha]; exact p.property.2⟩⟩
  invFun f := ⟨boxedPolynomial (fun a => (f a).val), F.boxedPolynomial_positive f⟩
  left_inv p := by
    apply F.positivePolynomialCoordinates_injective
    funext a
    exact boxedPolynomial_coefficient _ a
  right_inv f := by
    funext a
    apply Subtype.ext
    exact boxedPolynomial_coefficient _ a
  map_add' p q := by ext a; simp
  map_smul' c p := by ext a; simp

theorem positivePolynomialCoefficientEquiv_apply
    (p : F.positivePolynomialAlgebra) (a : BoxedDegreeIndex bound) :
    (F.positivePolynomialCoefficientEquiv p a).val = coefficients p.val (boxedDegreeMonomial a) := rfl

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open Module VectorPolynomial

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)
  {κ : BoxedDegreeIndex bound → Type*}
  (b : ∀ a, Basis (κ a) ℚ (F.positiveCoefficientLayer a))

noncomputable def positivePolynomialBasis : Basis (Σ a, κ a) ℚ F.positivePolynomialAlgebra := by
  classical
  exact (Pi.basis b).map F.positivePolynomialCoefficientEquiv.symm

theorem positivePolynomialBasis_repr (p : F.positivePolynomialAlgebra) (j : Σ a, κ a) :
    (F.positivePolynomialBasis b).repr p j =
      (b j.1).repr (F.positivePolynomialCoefficientEquiv p j.1) j.2 := by
  classical
  rfl

theorem positivePolynomialBasis_coefficient_self (a : BoxedDegreeIndex bound) (j : κ a) :
    coefficients (F.positivePolynomialBasis b ⟨a, j⟩).val (boxedDegreeMonomial a) = (b a j).val := by
  classical
  change (F.positivePolynomialCoefficientEquiv (F.positivePolynomialBasis b ⟨a, j⟩) a).val = _
  simp only [positivePolynomialBasis, Basis.map_apply, LinearEquiv.apply_symm_apply,
    Pi.basis_apply, Pi.single_eq_same]

theorem positivePolynomialBasis_coefficient_ne (a c : BoxedDegreeIndex bound)
    (h : a ≠ c) (j : κ a) :
    coefficients (F.positivePolynomialBasis b ⟨a, j⟩).val (boxedDegreeMonomial c) = 0 := by
  classical
  change (F.positivePolynomialCoefficientEquiv (F.positivePolynomialBasis b ⟨a, j⟩) c).val = _
  simp only [positivePolynomialBasis, Basis.map_apply, LinearEquiv.apply_symm_apply,
    Pi.basis_apply, Pi.single_eq_of_ne (Ne.symm h), ZeroMemClass.coe_zero]

theorem positivePolynomialBasis_monomial (j : Σ a, κ a) :
    (F.positivePolynomialBasis b j).val = monomial (boxedDegreeMonomial j.1) (b j.1 j.2).val := by
  classical
  apply coefficients.injective
  ext a
  by_cases ha : (fun i => a i) ≤ bound
  · obtain ⟨c, rfl⟩ := exists_boxedDegreeMonomial a ha
    by_cases hc : j.1 = c
    · subst c
      rw [F.positivePolynomialBasis_coefficient_self, coefficients_monomial, Finsupp.single_eq_same]
    · rw [F.positivePolynomialBasis_coefficient_ne b _ _ hc]
      simp [boxedDegreeMonomial_injective.ne hc]
  · have hp : coefficients (F.positivePolynomialBasis b j).val a = 0 := by
      simpa only [F.terminal _ ha, Submodule.mem_bot] using
        (F.positivePolynomialBasis b j).property.1 a
    have hne : boxedDegreeMonomial j.1 ≠ a := by
      intro h
      apply ha
      simpa only [h] using boxedDegreeMonomial_le j.1
    simp [hp, hne]

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open Module VectorPolynomial

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)
  {κ : BoxedDegreeIndex bound → Type*}
  (b : ∀ a, Basis (κ a) ℚ (F.positiveCoefficientLayer a))

noncomputable def positivePolynomialSupport (S : Set (σ →₀ ℕ)) : Submodule ℚ F.positivePolynomialAlgebra :=
  (coefficientSupport S).comap F.positivePolynomialAlgebra.incl.toLinearMap

theorem positivePolynomialSupport_eq_span (S : Set (σ →₀ ℕ)) :
    F.positivePolynomialSupport S =
      Submodule.span ℚ (F.positivePolynomialBasis b '' {j | boxedDegreeMonomial j.1 ∈ S}) := by
  ext p
  rw [basis_mem_span_image_iff]
  constructor
  · intro hp j hj
    have hz : F.positivePolynomialCoefficientEquiv p j.1 = 0 := Subtype.ext (hp _ hj)
    rw [F.positivePolynomialBasis_repr, hz, map_zero, Finsupp.zero_apply]
  · intro hp a ha
    change coefficients p.val a = 0
    by_cases hbox : (fun i => a i) ≤ bound
    · obtain ⟨c, rfl⟩ := exists_boxedDegreeMonomial a hbox
      have hz : F.positivePolynomialCoefficientEquiv p c = 0 := by
        apply (b c).repr.injective
        ext j
        simpa only [F.positivePolynomialBasis_repr, map_zero, Finsupp.zero_apply] using hp ⟨c, j⟩ ha
      exact congrArg Subtype.val hz
    · simpa only [F.terminal _ hbox, Submodule.mem_bot] using p.property.1 a

noncomputable def positivePolynomialSupportedBasis (S : Set (σ →₀ ℕ)) :
    Basis {j : Σ a, κ a // boxedDegreeMonomial j.1 ∈ S} ℚ (F.positivePolynomialSupport S) :=
  supportedSubmoduleBasis (F.positivePolynomialBasis b) _ _ (F.positivePolynomialSupport_eq_span b S)

theorem positivePolynomialSupportedBasis_coe (S : Set (σ →₀ ℕ))
    (j : {j : Σ a, κ a // boxedDegreeMonomial j.1 ∈ S}) :
    (F.positivePolynomialSupportedBasis b S j).val = F.positivePolynomialBasis b j.val :=
  supportedSubmoduleBasis_coe (F.positivePolynomialBasis b) _ _ (F.positivePolynomialSupport_eq_span b S) j

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open Module VectorPolynomial

variable {σ ν L : Type*} [Fintype σ] [Fintype ν] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)
  {κ : BoxedDegreeIndex bound → Type*}
  (b : ∀ a, Basis (κ a) ℚ (F.positiveCoefficientLayer a))
  (e : Basis ν ℚ L) {H : ℕ} (hH : 1 ≤ H)
  (hb : ∀ a j k, RationalHeightLE (e.repr (b a j).val k) H)
  (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H)

include hH hb hc in
theorem positivePolynomialBasis_bracket_coefficient_height
    (x y : Σ a, κ a) (a : BoxedDegreeIndex bound) (k : ν) :
    RationalHeightLE (e.repr
      (F.positivePolynomialCoefficientEquiv ⁅F.positivePolynomialBasis b x,
        F.positivePolynomialBasis b y⁆ a).val k)
      (squarefreeBracketHeight (Fintype.card ν) H) := by
  classical
  rw [F.positivePolynomialCoefficientEquiv_apply]
  change RationalHeightLE (e.repr (coefficients
    ⁅(F.positivePolynomialBasis b x).val, (F.positivePolynomialBasis b y).val⁆
    (boxedDegreeMonomial a)) k) _
  rw [F.positivePolynomialBasis_monomial, F.positivePolynomialBasis_monomial, lie_monomial]
  by_cases ha : boxedDegreeMonomial x.1 + boxedDegreeMonomial y.1 = boxedDegreeMonomial a
  · rw [ha, coefficients_monomial, Finsupp.single_eq_same]
    exact lie_bracket_coordinate_height e hc _ _ (hb x.1 x.2) (hb y.1 y.2) k
  · simp only [coefficients_monomial, Finsupp.single_apply, ha, ite_false, map_zero, Finsupp.zero_apply]
    exact rationalHeightLE_zero (squarefreeBracketHeight_pos _ hH)

include hH hb hc in
theorem positivePolynomialBasis_structure_height [∀ a, Fintype (κ a)]
    (hκ : ∀ a, Fintype.card (κ a) ≤ Fintype.card ν) (x y z : Σ a, κ a) :
    RationalHeightLE (lieStructureConstants (F.positivePolynomialBasis b) x y z)
      (squarefreeStructureHeight (Fintype.card ν) H) := by
  change RationalHeightLE ((F.positivePolynomialBasis b).repr
    ⁅F.positivePolynomialBasis b x, F.positivePolynomialBasis b y⁆ z) _
  rw [F.positivePolynomialBasis_repr]
  have h := submodule_basis_coordinate_height (F.positiveCoefficientLayer z.1) (b z.1) e hH
    (fun i j => hb z.1 j i)
    (F.positivePolynomialCoefficientEquiv ⁅F.positivePolynomialBasis b x,
      F.positivePolynomialBasis b y⁆ z.1)
    (fun k => F.positivePolynomialBasis_bracket_coefficient_height b e hH hb hc x y z.1 k) z.2
  apply h.mono
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul_right _ (rationalSolveHeight_mono hH (hκ z.1))) _)

theorem positivePolynomialBasis_evaluation (j : Σ a, κ a) :
    F.positivePolynomialEvaluation (F.positivePolynomialBasis b j) = (b j.1 j.2).val := by
  rw [F.positivePolynomialEvaluation_apply, F.positivePolynomialBasis_monomial]
  simp [eval_monomial, Finsupp.prod]

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open Module VectorPolynomial
open scoped BigOperators

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)
  {κ : BoxedDegreeIndex bound → Type*}
  (b : ∀ a, Basis (κ a) ℚ (F.positiveCoefficientLayer a))
  (J : Set (σ →₀ ℕ)) (hJ : IsLowerSet J)

theorem positivePolynomialDownsetIdeal_eq_support :
    (restrictedOutsideDownsetIdeal F.positivePolynomialAlgebra J hJ).toSubmodule =
      F.positivePolynomialSupport Jᶜ := rfl

theorem positivePolynomialDownsetIdeal_eq_span :
    (restrictedOutsideDownsetIdeal F.positivePolynomialAlgebra J hJ).toSubmodule =
      Submodule.span ℚ (F.positivePolynomialBasis b '' {j | boxedDegreeMonomial j.1 ∉ J}) :=
  (F.positivePolynomialDownsetIdeal_eq_support J hJ).trans
    (F.positivePolynomialSupport_eq_span b Jᶜ)

noncomputable def positivePolynomialDownsetBasis :
    Basis {j : Σ a, κ a // j ∉ {k | boxedDegreeMonomial k.1 ∉ J}} ℚ
      (F.positivePolynomialAlgebra ⧸ restrictedOutsideDownsetIdeal F.positivePolynomialAlgebra J hJ) :=
  supportedQuotientBasis (F.positivePolynomialBasis b) _ _
    (F.positivePolynomialDownsetIdeal_eq_span b J hJ)

theorem positivePolynomialDownsetBasis_apply (j) :
    F.positivePolynomialDownsetBasis b J hJ j =
      lieQuotientMap (restrictedOutsideDownsetIdeal F.positivePolynomialAlgebra J hJ)
        (F.positivePolynomialBasis b j.val) :=
  supportedQuotientBasis_apply _ _ _ _ j

theorem positivePolynomialDownsetBasis_repr (x : F.positivePolynomialAlgebra) (j) :
    (F.positivePolynomialDownsetBasis b J hJ).repr
      (lieQuotientMap (restrictedOutsideDownsetIdeal F.positivePolynomialAlgebra J hJ) x) j =
        (F.positivePolynomialBasis b).repr x j.val :=
  supportedQuotientBasis_repr_mk _ _ _ _ x j

theorem positivePolynomialDownset_multidegree_span (a : σ → ℕ) :
    (F.positivePolynomialDownsetQuotient J hJ).layer a =
      Submodule.span ℚ (F.positivePolynomialDownsetBasis b J hJ ''
        {j | a ≤ fun i => boxedDegreeMonomial j.val.1 i}) := by
  change (F.positivePolynomialSupport {c : σ →₀ ℕ | a ≤ fun i => c i}).map
    (restrictedOutsideDownsetIdeal F.positivePolynomialAlgebra J hJ).toSubmodule.mkQ = _
  rw [F.positivePolynomialSupport_eq_span b]
  exact supportedQuotientBasis_map_span _ _ _ _ _

theorem positivePolynomialDownset_degree_span (n : ℕ) :
    (F.positivePolynomialDownsetQuotient J hJ).ordinary.layer n =
      Submodule.span ℚ (F.positivePolynomialDownsetBasis b J hJ ''
        {j | n ≤ ∑ i, boxedDegreeMonomial j.val.1 i}) := by
  change (F.positivePolynomialSupport {c : σ →₀ ℕ | n ≤ ∑ i, c i}).map
    (restrictedOutsideDownsetIdeal F.positivePolynomialAlgebra J hJ).toSubmodule.mkQ = _
  rw [F.positivePolynomialSupport_eq_span b]
  exact supportedQuotientBasis_map_span _ _ _ _ _

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped BigOperators

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)
  {κ : BoxedDegreeIndex bound → Type*}
  (b : ∀ a, Basis (κ a) ℚ (F.positiveCoefficientLayer a))

include b in
theorem positivePolynomial_downset_basis_cover (J K : Set (σ →₀ ℕ))
    (hcover : ∀ a, a ≠ 0 → a ∉ J ∪ K → F.layer (fun i => a i) = ⊥)
    (j : Σ a, κ a) : boxedDegreeMonomial j.1 ∈ J ∨ boxedDegreeMonomial j.1 ∈ K := by
  classical
  rcases j with ⟨a, j⟩
  by_contra hc
  have hz := F.positivePolynomial_support_of_layers (J ∪ K) hcover
    (F.positivePolynomialBasis b ⟨a, j⟩) (boxedDegreeMonomial a) hc
  change coefficients (F.positivePolynomialBasis b ⟨a, j⟩).val (boxedDegreeMonomial a) = 0 at hz
  rw [F.positivePolynomialBasis_coefficient_self] at hz
  exact (b a).ne_zero j (Subtype.ext hz)

noncomputable def positivePolynomialDownsetCosetMap
    (J : Set (σ →₀ ℕ)) (hJ : IsLowerSet J)
    (Γ : Subgroup F.positivePolynomialMultidegree.ordinary.Group) :=
  F.positivePolynomialMultidegree.ordinary.realQuotientCosetMap
    (restrictedOutsideDownsetIdeal F.positivePolynomialAlgebra J hJ)
    (t := ∑ i, bound i) (by
      rw [F.positivePolynomialMultidegree.ordinary.terminal]
      exact bot_le) Γ

variable [DecidableEq σ] [∀ a, Fintype (κ a)]

theorem positivePolynomial_downset_coset_pair_injective
    (J K : Set (σ →₀ ℕ)) (hJ : IsLowerSet J) (hK : IsLowerSet K)
    (hcover : ∀ a, a ≠ 0 → a ∉ J ∪ K → F.layer (fun i => a i) = ⊥)
    (Γ : Subgroup F.positivePolynomialMultidegree.ordinary.Group) (B : ℕ)
    (hgrid : bchSubgroupCoordinates (F.positivePolynomialBasis b) Γ = scaledIntegerGrid B) :
    Function.Injective (fun x =>
      (F.positivePolynomialDownsetCosetMap J hJ Γ x,
        F.positivePolynomialDownsetCosetMap K hK Γ x)) := by
  classical
  apply F.positivePolynomialMultidegree.ordinary.realQuotientCosetPair_injective
    (F.positivePolynomialBasis b)
    (restrictedOutsideDownsetIdeal F.positivePolynomialAlgebra J hJ) _
    {j | boxedDegreeMonomial j.1 ∉ J} (F.positivePolynomialDownsetIdeal_eq_span b J hJ)
    (restrictedOutsideDownsetIdeal F.positivePolynomialAlgebra K hK) _
    {j | boxedDegreeMonomial j.1 ∉ K} (F.positivePolynomialDownsetIdeal_eq_span b K hK)
    _ Γ B hgrid
  intro i
  simpa only [Set.mem_ofPred_eq, not_not] using F.positivePolynomial_downset_basis_cover b J K hcover i

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped BigOperators

variable {α σ L : Type*} [Fintype α] [DecidableEq α] [Fintype σ]
  [LieRing L] [LieAlgebra ℚ L] {s : ℕ} {bound : σ → ℕ}
  (F : MultidegreeLieFiltration σ L s bound)
  (J : α → Set (σ →₀ ℕ)) (hJ : ∀ a, IsLowerSet (J a))

noncomputable def positivePolynomialQuotientProduct :=
  NilpotentLieFiltration.pi (fun a => (F.positivePolynomialDownsetQuotient (J a) (hJ a)).ordinary)

noncomputable def positivePolynomialQuotientProductMap :
    F.positivePolynomialAlgebra →ₗ⁅ℚ⁆
      (∀ a, F.positivePolynomialAlgebra ⧸ restrictedOutsideDownsetIdeal F.positivePolynomialAlgebra (J a) (hJ a)) :=
  liePiMap (fun a => lieQuotientMap (restrictedOutsideDownsetIdeal F.positivePolynomialAlgebra (J a) (hJ a)))

noncomputable def positivePolynomialQuotientProductRealMap :
    F.positivePolynomialMultidegree.ordinary.realification.Group →*
      (F.positivePolynomialQuotientProduct J hJ).realification.Group :=
  realificationMap (hnil := F.positivePolynomialMultidegree.ordinary.lowerCentralSeries_eq_bot)
    (hM := (F.positivePolynomialQuotientProduct J hJ).lowerCentralSeries_eq_bot)
    (F.positivePolynomialQuotientProductMap J hJ)

noncomputable def positivePolynomialQuotientProductLattice
    (Γ : Subgroup F.positivePolynomialMultidegree.ordinary.Group) :
    Subgroup (F.positivePolynomialQuotientProduct J hJ).Group :=
  piBCHSubgroup (fun a => (F.positivePolynomialDownsetQuotient (J a) (hJ a)).ordinary)
    (fun a => Γ.map (F.positivePolynomialMultidegree.ordinary.quotientStepHom
      (restrictedOutsideDownsetIdeal F.positivePolynomialAlgebra (J a) (hJ a))
      (by rw [F.positivePolynomialMultidegree.ordinary.terminal]; exact bot_le)))

theorem positivePolynomialQuotientProductRealMap_component
    (g : F.positivePolynomialMultidegree.ordinary.realification.Group) (a : α) :
    realBCHPiEquiv (fun a => (F.positivePolynomialDownsetQuotient (J a) (hJ a)).ordinary)
      (F.positivePolynomialQuotientProductRealMap J hJ g) a =
        F.positivePolynomialMultidegree.ordinary.realQuotientStepHom
          (restrictedOutsideDownsetIdeal F.positivePolynomialAlgebra (J a) (hJ a))
          (by rw [F.positivePolynomialMultidegree.ordinary.terminal]; exact bot_le) g := by
  apply NilpotentLieBCHGroup.ext
  exact realification_liePiEval_liePiMap _ g.coord a

variable {κ : BoxedDegreeIndex bound → Type*}
  (b : ∀ c, Basis (κ c) ℚ (F.positiveCoefficientLayer c))

omit [Fintype α] [DecidableEq α] in
include b in
theorem positivePolynomial_quotient_family_basis_cover
    (hcover : ∀ c, c ≠ 0 → (∀ a, c ∉ J a) → F.layer (fun i => c i) = ⊥)
    (j : Σ c, κ c) : ∃ a, boxedDegreeMonomial j.1 ∈ J a := by
  classical
  rcases j with ⟨c, j⟩
  by_contra hnone
  have hs : ∀ c, c ≠ 0 → c ∉ ⋃ a, J a → F.layer (fun i => c i) = ⊥ := by
    intro c hc hnot
    exact hcover c hc (fun a ha => hnot (Set.mem_iUnion.mpr ⟨a, ha⟩))
  have hz := F.positivePolynomial_support_of_layers (⋃ a, J a) hs
    (F.positivePolynomialBasis b ⟨c, j⟩) (boxedDegreeMonomial c)
    (fun h => hnone (Set.mem_iUnion.mp h))
  change coefficients (F.positivePolynomialBasis b ⟨c, j⟩).val (boxedDegreeMonomial c) = 0 at hz
  rw [F.positivePolynomialBasis_coefficient_self] at hz
  exact (b c).ne_zero j (Subtype.ext hz)

variable [DecidableEq σ] [∀ c, Fintype (κ c)]

omit [DecidableEq σ] [∀ c, Fintype (κ c)] in
include b in
theorem positivePolynomialQuotientProductRealMap_injective
    (hcover : ∀ c, c ≠ 0 → (∀ a, c ∉ J a) → F.layer (fun i => c i) = ⊥) :
    Function.Injective (F.positivePolynomialQuotientProductRealMap J hJ) := by
  classical
  have hcov (j : Σ c, κ c) : ∃ a, j ∉ {k | boxedDegreeMonomial k.1 ∉ J a} := by
    simpa only [Set.mem_ofPred_eq, not_not] using F.positivePolynomial_quotient_family_basis_cover J b hcover j
  intro g h heq
  apply F.positivePolynomialMultidegree.ordinary.realQuotientFamily_joint_injective
    (t := ∑ i, bound i)
    (F.positivePolynomialBasis b)
    (fun a => restrictedOutsideDownsetIdeal F.positivePolynomialAlgebra (J a) (hJ a))
    (fun a => by rw [F.positivePolynomialMultidegree.ordinary.terminal]; exact bot_le)
    (fun a => {k | boxedDegreeMonomial k.1 ∉ J a})
    (fun a => F.positivePolynomialDownsetIdeal_eq_span b (J a) (hJ a)) hcov
  funext a
  simpa only [F.positivePolynomialQuotientProductRealMap_component] using
    congrArg (fun x => realBCHPiEquiv
      (fun a => (F.positivePolynomialDownsetQuotient (J a) (hJ a)).ordinary) x a) heq

theorem positivePolynomialQuotientProduct_lattice_detect
    (hcover : ∀ c, c ≠ 0 → (∀ a, c ∉ J a) → F.layer (fun i => c i) = ⊥)
    (Γ : Subgroup F.positivePolynomialMultidegree.ordinary.Group) (B : ℕ)
    (hgrid : bchSubgroupCoordinates (F.positivePolynomialBasis b) Γ = scaledIntegerGrid B)
    (g : F.positivePolynomialMultidegree.ordinary.realification.Group)
    (hg : F.positivePolynomialQuotientProductRealMap J hJ g ∈
      (F.positivePolynomialQuotientProductLattice J hJ Γ).map realificationHom) :
    g ∈ Γ.map realificationHom := by
  classical
  apply F.positivePolynomialMultidegree.ordinary.realQuotientFamily_lattice_detect
    (t := ∑ i, bound i)
    (F.positivePolynomialBasis b)
    (fun a => restrictedOutsideDownsetIdeal F.positivePolynomialAlgebra (J a) (hJ a))
    (fun a => by rw [F.positivePolynomialMultidegree.ordinary.terminal]; exact bot_le)
    (fun a => {k | boxedDegreeMonomial k.1 ∉ J a})
    (fun a => F.positivePolynomialDownsetIdeal_eq_span b (J a) (hJ a))
    (fun j => by simpa only [Set.mem_ofPred_eq, not_not] using
      F.positivePolynomial_quotient_family_basis_cover J b hcover j) Γ B hgrid g
  intro a
  have ha := (realBCHPiEquiv_mem_lattice
    (fun a => (F.positivePolynomialDownsetQuotient (J a) (hJ a)).ordinary) _ _).mp hg a
  simpa only [F.positivePolynomialQuotientProductRealMap_component] using ha

theorem positivePolynomialQuotientProduct_lattice_cover
    (hcover : ∀ c, c ≠ 0 → (∀ a, c ∉ J a) → F.layer (fun i => c i) = ⊥)
    (Γ : Subgroup F.positivePolynomialMultidegree.ordinary.Group) (B : ℕ)
    (hgrid : bchSubgroupCoordinates (F.positivePolynomialBasis b) Γ = scaledIntegerGrid B) :
    (F.positivePolynomialQuotientProductLattice J hJ Γ).map realificationHom ⊓
      (F.positivePolynomialQuotientProductRealMap J hJ).range ≤
        (Γ.map realificationHom).map (F.positivePolynomialQuotientProductRealMap J hJ) := by
  rintro y ⟨hy, g, rfl⟩
  exact Subgroup.mem_map.mpr ⟨g,
    F.positivePolynomialQuotientProduct_lattice_detect J hJ b hcover Γ B hgrid g hy, rfl⟩

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open Module
open scoped BigOperators

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)
  {κ : BoxedDegreeIndex bound → Type*} [∀ a, Fintype (κ a)]
  (b : ∀ a, Basis (κ a) ℚ (F.positiveCoefficientLayer a))
  (J : Set (σ →₀ ℕ)) (hJ : IsLowerSet J)

noncomputable def positivePolynomialDownsetMultidegreeBasis (a : σ → ℕ) :
    Basis (Fin (finrank ℚ ((F.positivePolynomialDownsetQuotient J hJ).layer a))) ℚ
      ((F.positivePolynomialDownsetQuotient J hJ).layer a) := by
  classical
  let c := supportedSubmoduleBasis (F.positivePolynomialDownsetBasis b J hJ) _ _
    (F.positivePolynomialDownset_multidegree_span b J hJ a)
  exact c.reindex (Fintype.equivFinOfCardEq (finrank_eq_card_basis c).symm)

theorem positivePolynomialDownsetMultidegreeBasis_height (a : σ → ℕ) (j k) :
    RationalHeightLE ((F.positivePolynomialDownsetBasis b J hJ).repr
      (F.positivePolynomialDownsetMultidegreeBasis b J hJ a j).val k) 1 := by
  classical
  unfold positivePolynomialDownsetMultidegreeBasis
  rw [Basis.reindex_apply, supportedSubmoduleBasis_coe]
  exact basis_repr_height_one _ _ _

noncomputable def positivePolynomialDownsetDegreeBasis (n : ℕ) :
    Basis (Fin (finrank ℚ ((F.positivePolynomialDownsetQuotient J hJ).ordinary.layer n))) ℚ
      ((F.positivePolynomialDownsetQuotient J hJ).ordinary.layer n) := by
  classical
  let c := supportedSubmoduleBasis (F.positivePolynomialDownsetBasis b J hJ) _ _
    (F.positivePolynomialDownset_degree_span b J hJ n)
  exact c.reindex (Fintype.equivFinOfCardEq (finrank_eq_card_basis c).symm)

theorem positivePolynomialDownsetDegreeBasis_height (n : ℕ) (j k) :
    RationalHeightLE ((F.positivePolynomialDownsetBasis b J hJ).repr
      (F.positivePolynomialDownsetDegreeBasis b J hJ n j).val k) 1 := by
  classical
  unfold positivePolynomialDownsetDegreeBasis
  rw [Basis.reindex_apply, supportedSubmoduleBasis_coe]
  exact basis_repr_height_one _ _ _

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open Module
open scoped BigOperators

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)
  {κ : BoxedDegreeIndex bound → Type*} [∀ a, Fintype (κ a)]
  (b : ∀ a, Basis (κ a) ℚ (F.positiveCoefficientLayer a))

noncomputable def positivePolynomialSupportedFinBasis (S : Set (σ →₀ ℕ)) :
    Basis (Fin (finrank ℚ (F.positivePolynomialSupport S))) ℚ (F.positivePolynomialSupport S) := by
  classical
  exact (F.positivePolynomialSupportedBasis b S).reindex
    (Fintype.equivFinOfCardEq (finrank_eq_card_basis (F.positivePolynomialSupportedBasis b S)).symm)

theorem positivePolynomialSupportedFinBasis_height (S : Set (σ →₀ ℕ)) (j k) :
    RationalHeightLE ((F.positivePolynomialBasis b).repr
      (F.positivePolynomialSupportedFinBasis b S j).val k) 1 := by
  classical
  unfold positivePolynomialSupportedFinBasis
  rw [Basis.reindex_apply, F.positivePolynomialSupportedBasis_coe]
  exact basis_repr_height_one _ _ _

noncomputable def positivePolynomialMultidegreeBasis (a : σ → ℕ) :
    Basis (Fin (finrank ℚ (F.positivePolynomialMultidegreeLayer a))) ℚ
      (F.positivePolynomialMultidegreeLayer a) :=
  F.positivePolynomialSupportedFinBasis b {c : σ →₀ ℕ | a ≤ fun i => c i}

theorem positivePolynomialMultidegreeBasis_height (a : σ → ℕ) (j k) :
    RationalHeightLE ((F.positivePolynomialBasis b).repr
      (F.positivePolynomialMultidegreeBasis b a j).val k) 1 :=
  F.positivePolynomialSupportedFinBasis_height b _ j k

noncomputable def positivePolynomialDegreeBasis (n : ℕ) :
    Basis (Fin (finrank ℚ (F.positivePolynomialDegreeLayer n))) ℚ
      (F.positivePolynomialDegreeLayer n) :=
  F.positivePolynomialSupportedFinBasis b {c : σ →₀ ℕ | n ≤ ∑ i, c i}

theorem positivePolynomialDegreeBasis_height (n : ℕ) (j k) :
    RationalHeightLE ((F.positivePolynomialBasis b).repr
      (F.positivePolynomialDegreeBasis b n j).val k) 1 :=
  F.positivePolynomialSupportedFinBasis_height b _ j k

end Erdos3.MultidegreeLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.FirstCoefficientPolynomialDerivative
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})) (w : σ → ℕ)

noncomputable def adaptedShiftedGradedPolynomial (k : ℕ) :
    F.adaptedLieSubalgebra w →ₗ[ℚ] VectorPolynomial σ ℚ F.AssociatedGraded :=
  (F.shiftedGradedPolynomial b ω hF w k).comp (F.adaptedLieSubalgebra w).incl.toLinearMap

@[simp] theorem adaptedShiftedGradedPolynomial_apply (k : ℕ) (p : F.adaptedLieSubalgebra w) :
    F.adaptedShiftedGradedPolynomial b ω hF w k p =
      F.shiftedGradedPolynomial b ω hF w k p.val := rfl

noncomputable def adaptedGradedPolynomialLie :
    F.adaptedLieSubalgebra w →ₗ⁅ℚ⁆ VectorPolynomial σ ℚ F.AssociatedGraded :=
  (F.gradedSymbolPolynomialLie b ω hF w).comp (F.polynomialSymbolMap w)

theorem adaptedGradedPolynomialLie_apply (p : F.adaptedLieSubalgebra w) :
    F.adaptedGradedPolynomialLie b ω hF w p = F.adaptedShiftedGradedPolynomial b ω hF w 0 p := by
  exact (F.shiftedGradedPolynomial_zero b ω hF w p).symm

theorem adaptedShiftedGradedPolynomial_lie (p q : F.adaptedLieSubalgebra w)
    (hq : q ∈ F.shiftedPolynomialIdeal w 1) :
    F.adaptedShiftedGradedPolynomial b ω hF w 1 ⁅p, q⁆ =
      ⁅F.adaptedGradedPolynomialLie b ω hF w p, F.adaptedShiftedGradedPolynomial b ω hF w 1 q⁆ := by
  have hp : p.val ∈ F.shiftedAdaptedSubmodule w 0 := by
    intro α
    simpa only [Nat.add_zero] using p.property α
  rw [F.adaptedGradedPolynomialLie_apply]
  have hq' : q.val ∈ F.shiftedAdaptedSubmodule w 1 := hq
  rw [F.adaptedShiftedGradedPolynomial_apply, F.adaptedShiftedGradedPolynomial_apply,
    F.adaptedShiftedGradedPolynomial_apply, LieSubalgebra.coe_bracket]
  have he := F.shiftedGradedPolynomial_lie b ω hF w (i := 0) (j := 1)
    (p := p.val) (q := q.val) hp hq'
  rw [Nat.zero_add] at he
  rw [he]

noncomputable def firstCoefficientGradedPolynomial :
    F.FirstCoefficientModule w →ₗ[ℚ] VectorPolynomial σ ℚ F.AssociatedGraded :=
  ((F.shiftedPolynomialIdeal w 2).toSubmodule.comap
    (F.shiftedPolynomialIdeal w 1).toSubmodule.subtype).liftQ
      ((F.adaptedShiftedGradedPolynomial b ω hF w 1).comp
        (F.shiftedPolynomialIdeal w 1).toSubmodule.subtype) (by
          intro p hp
          rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply,
            F.adaptedShiftedGradedPolynomial_apply]
          have hp' : p.val.val ∈ F.shiftedAdaptedSubmodule w 1 := p.property
          have hp'' : p.val.val ∈ F.shiftedAdaptedSubmodule w 2 := hp
          exact (F.shiftedGradedPolynomial_eq_zero_iff b ω hF w 1 hp').mpr hp'')

@[simp] theorem firstCoefficientGradedPolynomial_map (p : F.shiftedPolynomialIdeal w 1) :
    F.firstCoefficientGradedPolynomial b ω hF w (F.firstCoefficientMap w p) =
      F.adaptedShiftedGradedPolynomial b ω hF w 1 p.val := by
  unfold firstCoefficientGradedPolynomial firstCoefficientMap
  rw [Submodule.mkQ_apply, Submodule.liftQ_apply]
  rfl

theorem firstCoefficientGradedPolynomial_coordinate (x : F.FirstCoefficientModule w)
    (α : σ →₀ ℕ) (i : ι) :
    (F.associatedGradedBasis b ω hF).repr
      (coefficients (F.firstCoefficientGradedPolynomial b ω hF w x) α) i =
      if h : Finsupp.weight w α + 1 = ω i then
        (F.firstCoefficientBasis b ω hF w).repr x ⟨(α, i), h⟩ else 0 := by
  classical
  obtain ⟨p, rfl⟩ := F.firstCoefficientMap_surjective w x
  rw [F.firstCoefficientGradedPolynomial_map, F.adaptedShiftedGradedPolynomial_apply,
    F.shiftedGradedPolynomial_coefficient, F.gradedPieceProjection_coordinate]
  by_cases h : Finsupp.weight w α + 1 = ω i
  · rw [dite_eq_left h, ite_eq_left h.symm, F.firstCoefficientBasis_repr_map]
  · rw [dite_eq_right h, ite_eq_right (Ne.symm h)]

theorem firstCoefficientGradedPolynomial_injective :
    Function.Injective (F.firstCoefficientGradedPolynomial b ω hF w) := by
  intro x y hxy
  apply (F.firstCoefficientBasis b ω hF w).repr.injective
  ext z
  have h := congrArg (fun P => (F.associatedGradedBasis b ω hF).repr (coefficients P z.val.1) z.val.2) hxy
  simpa only [F.firstCoefficientGradedPolynomial_coordinate, dite_eq_left z.property] using h

theorem firstCoefficientGradedPolynomial_homogeneous (x : F.FirstCoefficientModule w) (α : σ →₀ ℕ) :
    basisGradeProjection (F.associatedGradedBasis b ω hF) ω (Finsupp.weight w α + 1)
      (coefficients (F.firstCoefficientGradedPolynomial b ω hF w x) α) =
        coefficients (F.firstCoefficientGradedPolynomial b ω hF w x) α := by
  apply (F.associatedGradedBasis b ω hF).repr.injective
  ext i
  rw [basisGradeProjection_repr]
  by_cases hi : ω i = Finsupp.weight w α + 1
  · rw [ite_eq_left hi]
  · rw [ite_eq_right hi, F.firstCoefficientGradedPolynomial_coordinate, dite_eq_right (Ne.symm hi)]

theorem firstCoefficientGradedPolynomial_horizontal (x : F.FirstCoefficientModule w) :
    coefficients (F.firstCoefficientGradedPolynomial b ω hF w x) 0 =
      F.layerOneGradedMap b ω hF (F.firstCoefficientHorizontal w x) := by
  obtain ⟨p, rfl⟩ := F.firstCoefficientMap_surjective w x
  rw [F.firstCoefficientGradedPolynomial_map, F.adaptedShiftedGradedPolynomial_apply,
    F.shiftedGradedPolynomial_coefficient, F.firstCoefficientHorizontal_map, F.layerOneGradedMap_mk]
  simp only [map_zero, zero_add]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})) (w : σ → ℕ)

noncomputable def realFirstCoefficientGradedPolynomial :
    F.RealFirstCoefficientModule w →ₗ[ℝ] VectorPolynomial σ ℚ (ℝ ⊗[ℚ] F.AssociatedGraded) :=
  realificationRealLinearEquiv.toLinearMap.comp
    (((F.firstCoefficientGradedPolynomial b ω hF w).baseChange ℝ).comp
      (F.firstCoefficientRealEquiv w).symm.toLinearMap)

theorem realFirstCoefficientGradedPolynomial_realEquiv (x : ℝ ⊗[ℚ] F.FirstCoefficientModule w) :
    F.realFirstCoefficientGradedPolynomial b ω hF w (F.firstCoefficientRealEquiv w x) =
      realificationRealLinearEquiv ((F.firstCoefficientGradedPolynomial b ω hF w).baseChange ℝ x) := by
  simp only [realFirstCoefficientGradedPolynomial, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]

theorem realFirstCoefficientGradedPolynomial_tmul (a : ℝ) (x : F.FirstCoefficientModule w)
    (α : σ →₀ ℕ) :
    coefficients (F.realFirstCoefficientGradedPolynomial b ω hF w
      (F.firstCoefficientRealEquiv w (a ⊗ₜ[ℚ] x))) α =
      a ⊗ₜ[ℚ] coefficients (F.firstCoefficientGradedPolynomial b ω hF w x) α := by
  rw [F.realFirstCoefficientGradedPolynomial_realEquiv, LinearMap.baseChange_tmul,
    realificationRealLinearEquiv_apply, coefficients_realificationLinearEquiv_tmul]

theorem realFirstCoefficientGradedPolynomial_coordinate (x : F.RealFirstCoefficientModule w)
    (z : FirstCoefficientIndex w ω) :
    ((F.associatedGradedBasis b ω hF).baseChange ℝ).repr
      (coefficients (F.realFirstCoefficientGradedPolynomial b ω hF w x) z.val.1) z.val.2 =
      (F.realFirstCoefficientBasis b ω hF w).repr x z := by
  obtain ⟨y, rfl⟩ := (F.firstCoefficientRealEquiv w).surjective x
  rw [F.firstCoefficientRealEquiv_coordinates]
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  | tmul a x =>
    rw [F.realFirstCoefficientGradedPolynomial_tmul, Basis.baseChange_repr_tmul,
      F.firstCoefficientGradedPolynomial_coordinate, dite_eq_left z.property,
      Basis.baseChange_repr_tmul]

theorem realFirstCoefficientGradedPolynomial_coordinate_of_ne (x : F.RealFirstCoefficientModule w)
    (α : σ →₀ ℕ) (i : ι) (h : Finsupp.weight w α + 1 ≠ ω i) :
    ((F.associatedGradedBasis b ω hF).baseChange ℝ).repr
      (coefficients (F.realFirstCoefficientGradedPolynomial b ω hF w x) α) i = 0 := by
  obtain ⟨y, rfl⟩ := (F.firstCoefficientRealEquiv w).surjective x
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy, add_zero]
  | tmul a x =>
    rw [F.realFirstCoefficientGradedPolynomial_tmul, Basis.baseChange_repr_tmul,
      F.firstCoefficientGradedPolynomial_coordinate, dite_eq_right h, zero_smul]

theorem realFirstCoefficientGradedPolynomial_injective :
    Function.Injective (F.realFirstCoefficientGradedPolynomial b ω hF w) := by
  intro x y hxy
  apply (F.realFirstCoefficientBasis b ω hF w).repr.injective
  ext z
  rw [← F.realFirstCoefficientGradedPolynomial_coordinate,
    ← F.realFirstCoefficientGradedPolynomial_coordinate, hxy]

theorem realFirstCoefficientGradedPolynomial_homogeneous (x : F.RealFirstCoefficientModule w) :
    F.realFirstCoefficientGradedPolynomial b ω hF w x ∈
      shiftedGradedPolynomialSubmodule ((F.associatedGradedBasis b ω hF).baseChange ℝ) ω w 1 := by
  intro α
  apply ((F.associatedGradedBasis b ω hF).baseChange ℝ).repr.injective
  ext i
  rw [LinearMap.restrictScalars_apply, basisGradeProjection_repr]
  by_cases hi : ω i = Finsupp.weight w α + 1
  · rw [ite_eq_left hi]
  · rw [ite_eq_right hi, F.realFirstCoefficientGradedPolynomial_coordinate_of_ne b ω hF w x α i (Ne.symm hi)]

theorem realFirstCoefficientGradedPolynomial_bound (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    {M : ℝ} (hM : 0 ≤ M) (x : F.RealFirstCoefficientModule w)
    (hx : F.FirstCoefficientSlowBound b ω hF w T M x) :
    CoefficientBound ((F.associatedGradedBasis b ω hF).baseChange ℝ) T M
      (F.realFirstCoefficientGradedPolynomial b ω hF w x) := by
  intro α i
  by_cases hi : Finsupp.weight w α + 1 = ω i
  · rw [F.realFirstCoefficientGradedPolynomial_coordinate b ω hF w x ⟨(α, i), hi⟩]
    exact hx ⟨(α, i), hi⟩
  · rw [F.realFirstCoefficientGradedPolynomial_coordinate_of_ne b ω hF w x α i hi, abs_zero]
    exact div_nonneg hM (monomialScale_pos T hT α).le

theorem realFirstCoefficientGradedPolynomial_grid (l : ℕ) (x : F.RealFirstCoefficientModule w)
    (hx : F.FirstCoefficientGrid b ω hF w l x) :
    CoefficientGrid ((F.associatedGradedBasis b ω hF).baseChange ℝ) l
      (F.realFirstCoefficientGradedPolynomial b ω hF w x) := by
  classical
  obtain ⟨v, hv⟩ := hx
  intro α
  refine ⟨fun i => if h : Finsupp.weight w α + 1 = ω i then v ⟨(α, i), h⟩ else 0, ?_⟩
  funext i
  change ((if h : Finsupp.weight w α + 1 = ω i then v ⟨(α, i), h⟩ else 0 : ℤ) : ℝ) =
    (l : ℝ) * ((F.associatedGradedBasis b ω hF).baseChange ℝ).repr
      (coefficients (F.realFirstCoefficientGradedPolynomial b ω hF w x) α) i
  by_cases hi : Finsupp.weight w α + 1 = ω i
  · rw [dite_eq_left hi, F.realFirstCoefficientGradedPolynomial_coordinate b ω hF w x ⟨(α, i), hi⟩]
    exact congrFun hv ⟨(α, i), hi⟩
  · rw [dite_eq_right hi, Int.cast_zero,
      F.realFirstCoefficientGradedPolynomial_coordinate_of_ne b ω hF w x α i hi, mul_zero]

theorem realFirstCoefficientGradedPolynomial_horizontal (x : F.RealFirstCoefficientModule w) :
    coefficients (F.realFirstCoefficientGradedPolynomial b ω hF w x) 0 =
      (F.layerOneGradedMap b ω hF).baseChange ℝ (F.realFirstCoefficientHorizontal w x) := by
  obtain ⟨y, rfl⟩ := (F.firstCoefficientRealEquiv w).surjective x
  change _ = (F.layerOneGradedMap b ω hF).baseChange ℝ
    ((F.firstCoefficientHorizontal w).baseChange ℝ ((F.firstCoefficientRealEquiv w).symm
      (F.firstCoefficientRealEquiv w y)))
  rw [LinearEquiv.symm_apply_apply]
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  | tmul a x =>
    rw [F.realFirstCoefficientGradedPolynomial_tmul, LinearMap.baseChange_tmul,
      LinearMap.baseChange_tmul, F.firstCoefficientGradedPolynomial_horizontal]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})) (w : σ → ℕ)

noncomputable def realAdaptedShiftedGradedPolynomial (k : ℕ) :
    (ℝ ⊗[ℚ] F.adaptedLieSubalgebra w) →ₗ[ℝ]
      VectorPolynomial σ ℚ (ℝ ⊗[ℚ] F.AssociatedGraded) :=
  realificationRealLinearEquiv.toLinearMap.comp
    ((F.adaptedShiftedGradedPolynomial b ω hF w k).baseChange ℝ)

noncomputable def realAdaptedGradedPolynomialLie :
    (ℝ ⊗[ℚ] F.adaptedLieSubalgebra w) →ₗ⁅ℚ⁆
      VectorPolynomial σ ℚ (ℝ ⊗[ℚ] F.AssociatedGraded) :=
  realificationLieEquiv.toLieHom.comp
    (realLieHomToRat (realificationLieHom (F.adaptedGradedPolynomialLie b ω hF w)))

theorem realAdaptedShiftedGradedPolynomial_tensor (k : ℕ)
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra w) :
    F.realAdaptedShiftedGradedPolynomial b ω hF w k x =
      realificationRealLinearEquiv ((F.adaptedShiftedGradedPolynomial b ω hF w k).baseChange ℝ x) := rfl

theorem realAdaptedGradedPolynomialLie_tensor (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra w) :
    F.realAdaptedGradedPolynomialLie b ω hF w x =
      realificationLieEquiv (realificationLieHom (F.adaptedGradedPolynomialLie b ω hF w) x) := rfl

theorem realAdaptedGradedPolynomialLie_apply (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra w) :
    F.realAdaptedGradedPolynomialLie b ω hF w x =
      F.realAdaptedShiftedGradedPolynomial b ω hF w 0 x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a p =>
    rw [F.realAdaptedGradedPolynomialLie_tensor, realificationLieHom_tmul,
      F.realAdaptedShiftedGradedPolynomial_tensor, LinearMap.baseChange_tmul,
      F.adaptedGradedPolynomialLie_apply]
    apply coefficients.injective
    ext α
    rw [coefficients_realificationLieEquiv_tmul, realificationRealLinearEquiv_apply,
      coefficients_realificationLinearEquiv_tmul]

theorem realAdaptedGradedPolynomialLie_symbol (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra w) :
    F.realAdaptedGradedPolynomialLie b ω hF w x =
      F.realGradedSymbolPolynomial b ω hF w
        (realificationLieHom (F.polynomialSymbolMap w) x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a p =>
    rw [F.realAdaptedGradedPolynomialLie_tensor, realificationLieHom_tmul,
      realificationLieHom_tmul]
    apply coefficients.injective
    ext α
    rw [coefficients_realificationLieEquiv_tmul, F.realGradedSymbolPolynomial_coefficient_tmul]
    rw [F.adaptedGradedPolynomialLie_apply, F.adaptedShiftedGradedPolynomial_apply,
      F.shiftedGradedPolynomial_zero]

theorem realAdaptedShiftedGradedPolynomial_lie
    (x y : ℝ ⊗[ℚ] F.adaptedLieSubalgebra w)
    (hy : y ∈ F.realShiftedCoefficientSubmodule w 1) :
    F.realAdaptedShiftedGradedPolynomial b ω hF w 1 ⁅x, y⁆ =
      ⁅F.realAdaptedGradedPolynomialLie b ω hF w x,
        F.realAdaptedShiftedGradedPolynomial b ω hF w 1 y⁆ := by
  change realificationLieEquiv
      ((F.adaptedShiftedGradedPolynomial b ω hF w 1).baseChange ℝ ⁅x, y⁆) =
    ⁅realificationLieEquiv (realificationLieHom (F.adaptedGradedPolynomialLie b ω hF w) x),
      realificationLieEquiv ((F.adaptedShiftedGradedPolynomial b ω hF w 1).baseChange ℝ y)⁆
  rw [realification_ideal_intertwining (F.shiftedPolynomialIdeal w 1)
    (F.adaptedGradedPolynomialLie b ω hF w) (F.adaptedShiftedGradedPolynomial b ω hF w 1)
    (F.adaptedShiftedGradedPolynomial_lie b ω hF w) x y hy, LieEquiv.map_lie]

theorem realFirstCoefficientGradedPolynomial_map (x : F.realShiftedCoefficientSubmodule w 1) :
    F.realFirstCoefficientGradedPolynomial b ω hF w (F.realFirstCoefficientMap w x) =
      F.realAdaptedShiftedGradedPolynomial b ω hF w 1 x.val := by
  obtain ⟨y, rfl⟩ := (realificationSubmoduleEquiv (F.shiftedPolynomialIdeal w 1).toSubmodule).surjective x
  rw [← F.firstCoefficientRealEquiv_map, F.realFirstCoefficientGradedPolynomial_realEquiv]
  have he : (F.firstCoefficientGradedPolynomial b ω hF w).comp (F.firstCoefficientMap w) =
      (F.adaptedShiftedGradedPolynomial b ω hF w 1).comp
        (F.shiftedPolynomialIdeal w 1).toSubmodule.subtype := by
    apply LinearMap.ext
    intro p
    exact F.firstCoefficientGradedPolynomial_map b ω hF w p
  change realificationRealLinearEquiv
      ((F.firstCoefficientGradedPolynomial b ω hF w).baseChange ℝ
        ((F.firstCoefficientMap w).baseChange ℝ y)) =
    realificationRealLinearEquiv
      ((F.adaptedShiftedGradedPolynomial b ω hF w 1).baseChange ℝ
        ((F.shiftedPolynomialIdeal w 1).toSubmodule.subtype.baseChange ℝ y))
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, he,
    LinearMap.baseChange_comp, LinearMap.comp_apply]

noncomputable def realAdaptedGradedPolynomialHom :
    F.RealAdaptedPolynomialGroup w →*
      PolynomialGroup σ F.associatedGradedFiltration.realification.lowerCentralSeries_eq_bot :=
  NilpotentLieBCHGroup.map (F.realAdaptedGradedPolynomialLie b ω hF w)

theorem realAdaptedShiftedGradedPolynomial_adjoint
    (g : F.RealAdaptedPolynomialGroup w) (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra w)
    (hx : x ∈ F.realShiftedCoefficientSubmodule w 1) :
    F.realAdaptedShiftedGradedPolynomial b ω hF w 1 (dualAdjoint g x) =
      dualAdjoint (F.realAdaptedGradedPolynomialHom b ω hF w g)
        (F.realAdaptedShiftedGradedPolynomial b ω hF w 1 x) := by
  let I : LieIdeal ℚ (ℝ ⊗[ℚ] F.adaptedLieSubalgebra w) :=
    { (F.realShiftedCoefficientSubmodule w 1).restrictScalars ℚ with
      lie_mem := fun {a y} hy => F.realShiftedCoefficient_lie_mem w 1 a y hy }
  exact dualLinearLift_adjoint
    (VectorPolynomial.lowerCentralSeries_eq_bot
      F.associatedGradedFiltration.realification.lowerCentralSeries_eq_bot)
    I (F.realAdaptedGradedPolynomialLie b ω hF w)
    ((F.realAdaptedShiftedGradedPolynomial b ω hF w 1).restrictScalars ℚ)
    (F.realAdaptedShiftedGradedPolynomial_lie b ω hF w) g x hx

theorem realFirstCoefficientGradedPolynomial_adjoint
    (g : F.RealAdaptedPolynomialGroup w) (x : F.RealFirstCoefficientModule w) :
    F.realFirstCoefficientGradedPolynomial b ω hF w (F.realFirstCoefficientAdjoint w g x) =
      dualAdjoint (F.realAdaptedGradedPolynomialHom b ω hF w g)
        (F.realFirstCoefficientGradedPolynomial b ω hF w x) := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective
    ((F.realShiftedCoefficientSubmodule w 2).comap (F.realShiftedCoefficientSubmodule w 1).subtype) x
  change F.realFirstCoefficientGradedPolynomial b ω hF w
      (F.realFirstCoefficientAdjoint w g (F.realFirstCoefficientMap w y)) =
    dualAdjoint (F.realAdaptedGradedPolynomialHom b ω hF w g)
      (F.realFirstCoefficientGradedPolynomial b ω hF w (F.realFirstCoefficientMap w y))
  rw [F.realFirstCoefficientAdjoint_map, F.realFirstCoefficientGradedPolynomial_map,
    F.realFirstCoefficientGradedPolynomial_map]
  exact F.realAdaptedShiftedGradedPolynomial_adjoint b ω hF w g y.val y.property

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

variable {σ ι L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem adaptedShiftedGradedPolynomial_directionalDerivative (h : σ → ℚ) (k : ℕ)
    (p : F.adaptedLieSubalgebra (fun _ : σ => 1)) :
    F.adaptedShiftedGradedPolynomial b ω hF (fun _ : σ => 1) (k + 1)
        (F.adaptedDirectionalDerivative h p) =
      directionalDerivative h (F.adaptedShiftedGradedPolynomial b ω hF (fun _ : σ => 1) k p) := by
  rw [F.adaptedShiftedGradedPolynomial_apply, F.adaptedDirectionalDerivative_coe,
    F.adaptedShiftedGradedPolynomial_apply]
  exact F.shiftedGradedPolynomial_directionalDerivative b ω hF h k p.val

theorem realAdaptedShiftedGradedPolynomial_directionalDerivative (h : σ → ℚ)
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra (fun _ : σ => 1)) :
    F.realAdaptedShiftedGradedPolynomial b ω hF (fun _ : σ => 1) 1
        (F.realAdaptedDirectionalDerivative h x) =
      directionalDerivative h (F.realAdaptedGradedPolynomialLie b ω hF (fun _ : σ => 1) x) := by
  rw [F.realAdaptedGradedPolynomialLie_apply]
  apply coefficients.injective
  apply Finsupp.ext
  intro α
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  | tmul a p =>
    have hd : F.realAdaptedDirectionalDerivative h (a ⊗ₜ[ℚ] p) =
        a ⊗ₜ[ℚ] F.adaptedDirectionalDerivative h p := rfl
    rw [hd, F.realAdaptedShiftedGradedPolynomial_tensor, F.realAdaptedShiftedGradedPolynomial_tensor,
      LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
    rw [realificationRealLinearEquiv_apply, coefficients_realificationLinearEquiv_tmul,
      F.adaptedShiftedGradedPolynomial_directionalDerivative b ω hF h 0]
    rw [coefficients_directionalDerivative, coefficients_directionalDerivative]
    simp only [realificationRealLinearEquiv_apply, coefficients_realificationLinearEquiv_tmul,
      TensorProduct.tmul_sum, TensorProduct.tmul_smul]

variable [DecidableEq σ]

theorem realAdaptedGradedPolynomial_firstJet (i : σ)
    (g : F.RealAdaptedPolynomialGroup (fun _ : σ => 1)) :
    dualLinearLift (F.realAdaptedGradedPolynomialLie b ω hF (fun _ : σ => 1))
        ((F.realAdaptedShiftedGradedPolynomial b ω hF (fun _ : σ => 1) 1).restrictScalars ℚ)
        (F.realAdaptedPolynomialJet (Pi.single i 1) g.coord).coord =
      (formalPolynomialJetHom i (F.realAdaptedGradedPolynomialHom b ω hF (fun _ : σ => 1) g)).coord := by
  classical
  apply dual_ext
  · rw [dualLinearLift_base, F.realAdaptedPolynomialJet_base, formalPolynomialJet_base]
    rfl
  · rw [dualLinearLift_tangent, F.realAdaptedPolynomialJet_tangent, formalPolynomialJet_tangent,
      LinearMap.restrictScalars_apply, F.realAdaptedShiftedGradedPolynomial_directionalDerivative,
      directionalDerivative_single]
    rfl

theorem realAdaptedGradedPolynomial_logDerivative (i : σ)
    (g : F.RealAdaptedPolynomialGroup (fun _ : σ => 1)) :
    F.realAdaptedShiftedGradedPolynomial b ω hF (fun _ : σ => 1) 1
        (F.realAdaptedLogDerivative (Pi.single i 1) g.coord) =
      formalLogDerivative i (F.realAdaptedGradedPolynomialHom b ω hF (fun _ : σ => 1) g) := by
  classical
  let I : LieIdeal ℚ (ℝ ⊗[ℚ] F.adaptedLieSubalgebra (fun _ : σ => 1)) :=
    { (F.realShiftedCoefficientSubmodule (fun _ : σ => 1) 1).restrictScalars ℚ with
      lie_mem := fun {a y} hy => F.realShiftedCoefficient_lie_mem (fun _ : σ => 1) 1 a y hy }
  apply dualLinearLift_logDerivative_eq
    (VectorPolynomial.lowerCentralSeries_eq_bot
      F.associatedGradedFiltration.realification.lowerCentralSeries_eq_bot)
    I (F.realAdaptedGradedPolynomialLie b ω hF (fun _ : σ => 1))
    ((F.realAdaptedShiftedGradedPolynomial b ω hF (fun _ : σ => 1) 1).restrictScalars ℚ)
    (F.realAdaptedShiftedGradedPolynomial_lie b ω hF (fun _ : σ => 1))
    (F.realAdaptedPolynomialJet (Pi.single i 1) g.coord) _
    (formalPolynomialJetHom i (F.realAdaptedGradedPolynomialHom b ω hF (fun _ : σ => 1) g))
  · exact F.realAdaptedGradedPolynomial_firstJet b ω hF i g
  · rw [F.realAdaptedPolynomialJet_tangent]
    exact F.realAdaptedDirectionalDerivative_mem_first (Pi.single i 1) g.coord

theorem realFirstCoefficientGradedPolynomial_direction (i : σ)
    (g : F.RealAdaptedPolynomialGroup (fun _ : σ => 1)) :
    F.realFirstCoefficientGradedPolynomial b ω hF (fun _ : σ => 1)
        (F.realFirstCoefficientDirectionMap g.coord (Pi.single i 1)) =
      formalLogDerivative i (F.realAdaptedGradedPolynomialHom b ω hF (fun _ : σ => 1) g) := by
  classical
  have he : (Pi.single i (1 : ℝ) : σ → ℝ) =
      (fun j => (((Pi.single i (1 : ℚ) : σ → ℚ) j) : ℝ)) := by
    ext j
    simp only [Pi.single_apply]
    split_ifs <;> norm_num
  rw [he, F.realFirstCoefficientDirectionMap_rat, F.realFirstCoefficientGradedPolynomial_map]
  exact F.realAdaptedGradedPolynomial_logDerivative b ω hF i g

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CommonPositivePartitionRefinement
noncomputable section
namespace OAI

section

universe u

namespace Erdos3

open scoped TensorProduct

structure PositiveCyclicModel (degree N : ℕ) [NeZero N] (p : ℝ) (f : ZMod N → ℝ) where
  L : Type u
  [lie : LieRing L]
  [algebra : LieAlgebra ℚ L]
  dim : ℕ
  [topology : TopologicalSpace (ℝ ⊗[ℚ] L)]
  [topologicalAdd : IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [continuousSMul : ContinuousSMul ℝ (ℝ ⊗[ℚ] L)]
  [hausdorff : T2Space (ℝ ⊗[ℚ] L)]
  model : RationalFilteredNilmanifold L degree dim
  test : model.Niltest (fun _ : Unit => 1)
  positive : test.UnitIntervalValued
  complexity : test.ComplexityLE p
  eval : ∀ x, f x = (test.evalCyclic N (fun _ => x)).re

theorem PositiveCyclicNiltest.model_nonempty {degree N : ℕ} [NeZero N] {p : ℝ}
    {f : ZMod N → ℝ} (hf : PositiveCyclicNiltest.{u} degree N p f) (hp : 0 ≤ p) :
    Nonempty (PositiveCyclicModel.{u} degree N (raisedNiltestBudget p) f) := by
  rcases hf with @⟨L, lie, algebra, s, dim, topology, topologicalAdd, continuousSMul,
    hausdorff, D, hdegree, T, hpositive, hcomplexity, heval⟩
  refine ⟨{
    L := L
    lie := lie
    algebra := algebra
    dim := dim
    topology := topology
    topologicalAdd := topologicalAdd
    continuousSMul := continuousSMul
    hausdorff := hausdorff
    model := D.raiseStep hdegree
    test := T.raiseStep hdegree
    positive := T.raiseStep_unit_interval hdegree hpositive
    complexity := T.raiseStep_complexity hdegree hp hcomplexity
    eval := ?_ }⟩
  intro x
  rw [RationalFilteredNilmanifold.Niltest.raiseStep_evalCyclic]
  exact heval x

end Erdos3

end

section

universe u

namespace Erdos3.PositiveCyclicNiltest

open scoped TensorProduct

theorem prod {ι : Type} [Fintype ι] {degree N : ℕ} [NeZero N] {p : ℝ}
    {f : ι → ZMod N → ℝ} (hf : ∀ i, PositiveCyclicNiltest.{u} degree N p (f i))
    (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p) :
    PositiveCyclicNiltest.{u} degree N (productNiltestBudget (raisedNiltestBudget p))
      (fun x => ∏ i, f i x) := by
  classical
  let R := fun i => Classical.choice ((hf i).model_nonempty hp)
  let L := fun i => (R i).L
  let : ∀ i, LieRing (L i) := fun i => (R i).lie
  let : ∀ i, LieAlgebra ℚ (L i) := fun i => (R i).algebra
  let : ∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i) := fun i => (R i).topology
  let : ∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i) := fun i => (R i).topologicalAdd
  let : ∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i) := fun i => (R i).continuousSMul
  let : ∀ i, T2Space (ℝ ⊗[ℚ] L i) := fun i => (R i).hausdorff
  let D := fun i => (R i).model
  let T := fun i => (R i).test
  let : FiniteDimensional ℚ (∀ i, L i) :=
    (RationalFilteredNilmanifold.productFinBasis D).finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i, L i))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L i)) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (∀ i, L i)) :=
    realification_moduleTopology_t2 (RationalFilteredNilmanifold.productFinBasis D)
  have hp' : 0 ≤ raisedNiltestBudget p := hp.trans (le_raisedNiltestBudget p)
  have hι' : (Fintype.card ι : ℝ) ≤ raisedNiltestBudget p := hι.trans (le_raisedNiltestBudget p)
  let S := RationalFilteredNilmanifold.piNiltest D T hp' hι' (fun i => (R i).complexity)
  refine .of_test (RationalFilteredNilmanifold.pi D) le_rfl S
    (RationalFilteredNilmanifold.piNiltest_unit_interval D T hp' hι'
      (fun i => (R i).complexity) (fun i => (R i).positive))
    (RationalFilteredNilmanifold.piNiltest_complexity D T hp' hι' (fun i => (R i).complexity)) ?_
  intro x
  have he (i : ι) : (T i).eval (fun _ : Unit => (x.val : ℤ)) = (f i x : ℂ) := by
    apply Complex.ext
    · change ((R i).test.evalCyclic N (fun _ : Unit => x)).re = f i x
      exact ((R i).eval x).symm
    · simpa only [Complex.ofReal_im] using ((T i).unit_interval_eval (R i).positive _).1
  change (∏ i, f i x) = ((RationalFilteredNilmanifold.piNiltest D T hp' hι'
    (fun i => (R i).complexity)).eval (fun _ : Unit => (x.val : ℤ))).re
  rw [RationalFilteredNilmanifold.piNiltest_eval]
  simp_rw [he]
  rw [← Complex.ofReal_prod]
  rfl

end Erdos3.PositiveCyclicNiltest

end

section

universe u

namespace Erdos3

open scoped BigOperators

theorem real_shift_weighted_mean {N : ℕ} [NeZero N] (a J : ZMod N → ℝ)
    (T : ZMod N → ℂ) (h : ZMod N) :
    (𝔼 n, ((a n * J (n + h) : ℝ) : ℂ) * T n).re =
      𝔼 n, a n * J (n + h) * (T n).re := by
  simp only [expect_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

theorem shift_violation_weight_cap {N : ℕ} {p epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon) (hepsilon1 : epsilon ≤ 1)
    (f g J : ZMod N → ℝ)
    (hf : ∀ n, 0 ≤ f n ∧ f n ≤ Real.exp p)
    (hg : ∀ n, 0 ≤ g n ∧ g n ≤ Real.exp p)
    (hJ : ∀ n, 0 ≤ J n ∧ J n ≤ Real.exp p) (h n : ZMod N) :
    ‖((((f n - (1 + epsilon) * g n) * J (n + h)) : ℝ) : ℂ)‖ ≤
      Real.exp (2 * p + 2) := by
  have ha : |f n - (1 + epsilon) * g n| ≤ 2 * Real.exp p := by
    apply abs_le.mpr
    have hprod : (1 + epsilon) * g n ≤ 2 * Real.exp p :=
      (mul_le_mul_of_nonneg_right (by linarith : 1 + epsilon ≤ 2) (hg n).1).trans
        (mul_le_mul_of_nonneg_left (hg n).2 (by norm_num))
    have hprod0 : 0 ≤ (1 + epsilon) * g n := mul_nonneg (by linarith) (hg n).1
    constructor <;> linarith [(hf n).1, (hf n).2, Real.exp_pos p]
  have htwo : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ _).1]
  calc
    _ ≤ (2 * Real.exp p) * Real.exp p := mul_le_mul ha (hJ _).2 (hJ _).1 (by positivity)
    _ ≤ (Real.exp 2 * Real.exp p) * Real.exp p := by gcongr
    _ = Real.exp (2 * p + 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

theorem exists_many_positive_cyclic_violations {degree N : ℕ} [NeZero N]
    (a J : ZMod N → ℝ) {p error sigma : ℝ} (hsigma : 0 ≤ sigma)
    (hfailure : ¬ ∃ E : Finset (ZMod N), (E.card : ℝ) ≤ sigma * N ∧
      CyclicNiltestShiftBound.{u} degree N p error a J E) :
    ∃ (H : Finset (ZMod N)) (T : ZMod N → ZMod N → ℝ),
      H.Nonempty ∧ sigma * N < (H.card : ℝ) ∧
      (∀ h, PositiveCyclicNiltest.{u} degree N p (T h)) ∧
      ∀ h ∈ H, error < 𝔼 n, a n * J (n + h) * T h n := by
  classical
  let H : Finset (ZMod N) := Finset.univ.filter fun h =>
    ∃ T : ZMod N → ℝ, PositiveCyclicNiltest.{u} degree N p T ∧
      error < 𝔼 n, a n * J (n + h) * T n
  have hbound : CyclicNiltestShiftBound.{u} degree N p error a J H := by
    intro h hh L _ _ s d _ _ _ _ D hs T hT hTc
    by_contra hbad
    apply hh
    simp only [H, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun n => (T.evalCyclic N (fun _ => n)).re,
      PositiveCyclicNiltest.of_test D hs T hT hTc (fun _ => rfl), lt_of_not_ge hbad⟩
  have hlarge : sigma * N < (H.card : ℝ) :=
    lt_of_not_ge (fun hsmall => hfailure ⟨H, hsmall, hbound⟩)
  have hH : H.Nonempty := by
    apply Finset.card_pos.mp
    exact_mod_cast (lt_of_le_of_lt (mul_nonneg hsigma (Nat.cast_nonneg N)) hlarge)
  obtain ⟨h₀, hh₀⟩ := hH
  let pick (h : ZMod N) := if h ∈ H then h else h₀
  have hpick (h : ZMod N) : pick h ∈ H := by
    dsimp only [pick]
    split_ifs with hh
    · exact hh
    · exact hh₀
  have hchoices (h : ZMod N) : ∃ T : ZMod N → ℝ,
      PositiveCyclicNiltest.{u} degree N p T ∧
      error < 𝔼 n, a n * J (n + pick h) * T n := by
    simpa only [H, Finset.mem_filter, Finset.mem_univ, true_and] using hpick h
  choose T hT hcorr using hchoices
  refine ⟨H, T, ⟨h₀, hh₀⟩, hlarge, hT, ?_⟩
  intro h hh
  simpa only [pick, ite_eq_left hh] using hcorr h

end Erdos3

end

section

namespace Erdos3

theorem exists_common_positive_partition :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      {I : ι → Type} [∀ i, Fintype (I i)] {degree N : ℕ} [NeZero N]
      (A : ∀ i, I i → ZMod N → ℝ) {p : ℝ},
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p →
      (∀ i, (Fintype.card (I i) : ℝ) ≤ Real.exp p) →
      (∀ i j, PositiveCyclicNiltest.{0} degree N p (A i j)) →
      (∀ i x, ∑ j, A i j x = 1) →
      ∃ U : (∀ i, I i) → ZMod N → ℝ,
        (Fintype.card (∀ i, I i) : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        (∀ j, PositiveCyclicNiltest.{0} degree N ((p + C) ^ C) (U j)) ∧
        (∀ x, ∑ j, U j x = 1) ∧
        (∀ j x, 0 < U j x → ∀ i, 0 < A i (j i) x) ∧
        ∀ (h : ZMod N) j k x, 0 < U j x * U k (x + h) →
          ∀ i, 0 < A i (j i) x * A i (k i) (x + h) := by
  let X : Polynomial ℕ := Polynomial.X
  let R := X + (X + 2) ^ 2 + 3
  let P := (R + 2) ^ 2 + R + (R + (R ^ 2 + R + 3) ^ 2) + R ^ 2 + 4
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (X ^ 2 + P)
  refine ⟨C, hC, ?_⟩
  intro ι _ _ I _ degree N _ A p hp hι hcard hA hsum
  classical
  have hcost : p ^ 2 + productNiltestBudget (raisedNiltestBudget p) ≤ (p + C) ^ C := by
    simpa [X, R, P, Polynomial.eval₂_pow, productNiltestBudget,
      productObservableLipBudget, raisedNiltestBudget] using hbudget p hp
  have hP : 0 ≤ productNiltestBudget (raisedNiltestBudget p) := by
    unfold productNiltestBudget productObservableLipBudget raisedNiltestBudget
    positivity
  have hproduct : productNiltestBudget (raisedNiltestBudget p) ≤ (p + C) ^ C :=
    (le_add_of_nonneg_left (sq_nonneg p)).trans hcost
  have hsquare : p ^ 2 ≤ (p + C) ^ C := (le_add_of_nonneg_right hP).trans hcost
  let U : (∀ i, I i) → ZMod N → ℝ := fun j x => ∏ i, A i (j i) x
  have hU (j : ∀ i, I i) : PositiveCyclicNiltest.{0} degree N ((p + C) ^ C) (U j) :=
    ((PositiveCyclicNiltest.prod (fun i => hA i (j i)) hp hι)).mono le_rfl hproduct
  have hsupport (j : ∀ i, I i) (x : ZMod N) (hx : 0 < U j x) (i : ι) :
      0 < A i (j i) x := by
    have hne : A i (j i) x ≠ 0 := by
      intro hz
      have hzero : U j x = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hz
      linarith
    exact lt_of_le_of_ne ((hA i (j i)).unit_interval x).1 (Ne.symm hne)
  refine ⟨U, ?_, hU, ?_, hsupport, ?_⟩
  · rw [Fintype.card_pi, Nat.cast_prod]
    calc
      _ ≤ ∏ _i : ι, Real.exp p :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hcard i)
      _ = Real.exp (Fintype.card ι * p) := by simp only [Finset.prod_const, Finset.card_univ, Real.exp_nat_mul]
      _ ≤ Real.exp (p ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
      _ ≤ _ := Real.exp_le_exp.mpr hsquare
  · intro x
    change (∑ j : ∀ i, I i, ∏ i, A i (j i) x) = 1
    rw [← Fintype.prod_sum (fun i (j : I i) => A i j x)]
    simp only [hsum, Finset.prod_const_one]
  · intro h j k x hx i
    have hpos : 0 < U j x ∧ 0 < U k (x + h) := by
      rcases mul_pos_iff.mp hx with h | h
      · exact h
      · linarith [((hU j).unit_interval x).1]
    exact mul_pos (hsupport j x hpos.1 i) (hsupport k (x + h) hpos.2 i)

end Erdos3

end

section

namespace Erdos3

theorem exists_common_positive_partition_refinement (a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      {I : ι → Type} [∀ i, Fintype (I i)] {degree q N : ℕ} [NeZero q] [NeZero N]
      (A : ∀ i, I i → ZMod N → ℝ) {p ρ : ℝ},
      1 ≤ degree → 0 ≤ p → (Fintype.card ι : ℝ) ≤ p →
      (∀ i, (Fintype.card (I i) : ℝ) ≤ Real.exp p) →
      (∀ i j, PositiveCyclicNiltest.{0} degree N p (A i j)) →
      (∀ i x, ∑ j, A i j x = 1) → (q : ℝ) ≤ Real.exp p →
      0 < ρ → 1 / ρ ≤ Real.exp ((p + 2) ^ a) →
      ∃ n : ℕ, 0 < n ∧
        (Fintype.card (((∀ i, I i) × ZMod q) × Fin n) : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ U : (((∀ i, I i) × ZMod q) × Fin n) → ZMod N → ℝ,
          (∀ j, PositiveCyclicNiltest.{0} degree N ((p + C) ^ C) (U j)) ∧
          (∀ x, ∑ j, U j x = 1) ∧
          (∀ j x, 0 < U j x → (x.val : ZMod q) = j.1.2) ∧
          (∀ j x y, 0 < U j x → 0 < U j y →
            dist (ZMod.toAddCircle x) (ZMod.toAddCircle y) ≤ ρ) ∧
          (∀ h : ZMod N, ((cyclicWrapExceptional h ρ).card : ℝ) / N ≤ 6 * ρ + 3 / N) ∧
          (∀ j x, 0 < U j x → ∀ i, 0 < A i (j.1.1 i) x) ∧
          ∀ (h : ZMod N) j k x, 0 < U j x * U k (x + h) →
            ∀ i, 0 < A i (j.1.1 i) x * A i (k.1.1 i) (x + h) := by
  obtain ⟨B, _, hcommon⟩ := exists_common_positive_partition
  obtain ⟨R, _, hresidue⟩ := exists_controlled_residue_refinement
  obtain ⟨S, _, hinterval⟩ := exists_interval_refined_partition a
  let X : Polynomial ℕ := Polynomial.X
  let T := X + (X + Polynomial.C B) ^ B
  let V := T + (T + Polynomial.C R) ^ R
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (V + (V + Polynomial.C S) ^ S)
  refine ⟨C, hC, ?_⟩
  intro ι _ _ I _ degree q N _ _ A p ρ hdegree hp hι hcard hA hsum hq hρ hρinv
  let t := p + (p + B) ^ B
  have hpt : p ≤ t := le_add_of_nonneg_right (pow_nonneg (by positivity) _)
  have ht : 0 ≤ t := hp.trans hpt
  have hBt : (p + B) ^ B ≤ t := le_add_of_nonneg_left hp
  let r := t + (t + R) ^ R
  have htr : t ≤ r := le_add_of_nonneg_right (pow_nonneg (by positivity) _)
  have hr : 0 ≤ r := ht.trans htr
  have hRr : (t + R) ^ R ≤ r := le_add_of_nonneg_left ht
  have htotal : r + (r + S) ^ S ≤ (p + C) ^ C := by
    simpa [X, T, V, t, r, Polynomial.eval₂_pow] using hbudget p hp
  have hSC : (r + S) ^ S ≤ (p + C) ^ C := (le_add_of_nonneg_left hr).trans htotal
  obtain ⟨U₀, hcount₀, hU₀, hsum₀, hsupport₀, _⟩ := hcommon A hp hι hcard hA hsum
  obtain ⟨U₁, hcount₁, hU₁, hsum₁, hsupport₁⟩ :=
    hresidue U₀ ht hdegree (hcount₀.trans (Real.exp_le_exp.mpr hBt))
      (hq.trans (Real.exp_le_exp.mpr hpt)) (fun j => (hU₀ j).mono le_rfl hBt) hsum₀
  obtain ⟨n, hn, hcount, U, hU, hUsum, hsupport₂, hcircle, hbad, _⟩ :=
    hinterval U₁ hdegree hr (hcount₁.trans (Real.exp_le_exp.mpr hRr))
      (fun j => (hU₁ j).mono le_rfl hRr) hsum₁ hρ
      (hρinv.trans (Real.exp_le_exp.mpr
        (pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ p + 2)
          (by linarith : p + 2 ≤ r + 2) a)))
  have hsupport j x (hx : 0 < U j x) : ∀ i, 0 < A i (j.1.1 i) x :=
    hsupport₀ j.1.1 x (hsupport₁ j.1 x (hsupport₂ j x hx)).1
  refine ⟨n, hn, hcount.trans (Real.exp_le_exp.mpr hSC), U,
    fun j => (hU j).mono le_rfl hSC, hUsum,
    fun j x hx => (hsupport₁ j.1 x (hsupport₂ j x hx)).2,
    hcircle, hbad, hsupport, ?_⟩
  intro h j k x hx i
  have hpos : 0 < U j x ∧ 0 < U k (x + h) := by
    rcases mul_pos_iff.mp hx with h | h
    · exact h
    · linarith [((hU j).unit_interval x).1]
  exact mul_pos (hsupport j x hpos.1 i) (hsupport k (x + h) hpos.2 i)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativePositiveCoefficientBases
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open Module MultidegreeLieFiltration

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound)

theorem exists_positive_coefficient_basis (a : BoxedDegreeIndex bound) {p : ℝ}
    (hM : M.ComplexityLE p) :
    ∃ b : Basis (Fin (finrank ℚ (M.filtration.positiveCoefficientLayer a))) ℚ
        (M.filtration.positiveCoefficientLayer a),
      ∀ j k, RationalHeightLE (D.basis.repr (b j).val k) ⌈Real.exp p⌉₊ := by
  classical
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  by_cases ha : boxedDegreeMonomial a = 0
  · have hU : M.filtration.positiveCoefficientLayer a = ⊥ := by
      simp only [MultidegreeLieFiltration.positiveCoefficientLayer, ha, ite_true]
    rw [hU]
    refine ⟨Module.finBasis ℚ (⊥ : Submodule ℚ L), ?_⟩
    intro j k
    have hz : (Module.finBasis ℚ (⊥ : Submodule ℚ L) j).val = 0 :=
      (Module.finBasis ℚ (⊥ : Submodule ℚ L) j).property
    rw [hz, map_zero, Finsupp.zero_apply]
    exact rationalHeightLE_zero (one_le_ceil_exp p)
  · have hU : M.filtration.positiveCoefficientLayer a = M.filtration.layer (fun i => (a i).val) := by
      simp only [MultidegreeLieFiltration.positiveCoefficientLayer, ha, ite_false]
    rw [hU]
    obtain ⟨b, hb⟩ := M.exists_layer_basis (fun i => (a i).val)
      (fun i => Nat.le_of_lt_succ (a i).isLt) hM
    exact ⟨b, fun j k => rationalHeightLE_ceil_exp (hb j k)⟩

noncomputable def positiveCoefficientBasis (p : ℝ) (a : BoxedDegreeIndex bound) :
    Basis (Fin (finrank ℚ (M.filtration.positiveCoefficientLayer a))) ℚ
      (M.filtration.positiveCoefficientLayer a) := by
  letI : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  exact chosenBoundedSubmoduleBasis D.basis ⌈Real.exp p⌉₊ _

theorem positiveCoefficientBasis_height {p : ℝ} (hM : M.ComplexityLE p)
    (a : BoxedDegreeIndex bound) (j k) :
    RationalHeightLE (D.basis.repr (M.positiveCoefficientBasis p a j).val k) ⌈Real.exp p⌉₊ := by
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  exact chosenBoundedSubmoduleBasis_height D.basis ⌈Real.exp p⌉₊ _
    (M.exists_positive_coefficient_basis a hM) j k

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.PositiveCyclicCoordinateProduct
noncomputable section
namespace OAI

section

universe u

namespace Erdos3.PositiveCyclicModel

open scoped TensorProduct

attribute [local instance] PositiveCyclicModel.lie PositiveCyclicModel.algebra
  PositiveCyclicModel.topology PositiveCyclicModel.topologicalAdd
  PositiveCyclicModel.continuousSMul PositiveCyclicModel.hausdorff

variable {s N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℝ}
  (R : PositiveCyclicModel.{u} s N p f) {σ : Type*} [Fintype σ]

noncomputable def coordinateTest (i : σ) : R.model.Niltest (fun _ : σ => 1) :=
  R.test.linearPullbackHom (fun _ : Unit =>
    { toFun := fun x => x i, map_zero' := rfl, map_add' := fun _ _ => rfl })

theorem coordinateTest_eval (i : σ) (x : σ → ℤ) :
    (R.coordinateTest i).eval x = R.test.eval (fun _ => x i) := by
  exact R.test.eval_linearPullbackHom _ x

theorem coordinateTest_complexity (i : σ) :
    (R.coordinateTest i).ComplexityLE p := R.complexity

theorem coordinateTest_evalCyclic (i : σ) (x : σ → ZMod N) :
    (R.coordinateTest i).evalCyclic N x = (f (x i) : ℂ) := by
  change (R.coordinateTest i).eval (fun j => ((x j).val : ℤ)) = _
  rw [R.coordinateTest_eval]
  apply Complex.ext
  · exact (R.eval (x i)).symm
  · simpa only [Complex.ofReal_im] using
      (R.test.unit_interval_eval R.positive (fun _ => ((x i).val : ℤ))).1

end Erdos3.PositiveCyclicModel

end

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] PositiveCyclicModel.lie PositiveCyclicModel.algebra
  PositiveCyclicModel.topology PositiveCyclicModel.topologicalAdd
  PositiveCyclicModel.continuousSMul PositiveCyclicModel.hausdorff

theorem exists_positive_coordinate_product {σ : Type} [Fintype σ]
    {s N : ℕ} [NeZero N] {p : ℝ} {f : σ → ZMod N → ℝ}
    (hp : 0 ≤ p) (hσ : (Fintype.card σ : ℝ) ≤ p)
    (hf : ∀ i, PositiveCyclicNiltest.{0} s N p (f i)) :
    ∃ g : (σ → ℤ) → ℂ,
      Nonempty (NativeIntegerExpansion (fun _ : σ => 1) s
        (productNiltestBudget (raisedNiltestBudget p)) g) ∧
      ∀ x : σ → ZMod N, g (fun i => ((x i).val : ℤ)) = ∏ i, (f i (x i) : ℂ) := by
  classical
  let R := fun i => Classical.choice ((hf i).model_nonempty hp)
  let D := fun i => (R i).model
  let T := fun i => (R i).coordinateTest i
  let : FiniteDimensional ℚ (∀ i, (R i).L) := (productFinBasis D).finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i, (R i).L))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, (R i).L)) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (∀ i, (R i).L)) := realification_moduleTopology_t2 (productFinBasis D)
  have hp' : 0 ≤ raisedNiltestBudget p := hp.trans (le_raisedNiltestBudget p)
  have hσ' : (Fintype.card σ : ℝ) ≤ raisedNiltestBudget p := hσ.trans (le_raisedNiltestBudget p)
  have hT : ∀ i, (T i).ComplexityLE (raisedNiltestBudget p) :=
    fun i => (R i).coordinateTest_complexity i
  let S := piNiltest D T hp' hσ' hT
  refine ⟨S.eval, ⟨NativeIntegerExpansion.ofTest S
    (piNiltest_complexity D T hp' hσ' hT) (fun _ => rfl)⟩, ?_⟩
  intro x
  change (piNiltest D T hp' hσ' hT).eval _ = _
  rw [piNiltest_eval]
  apply Finset.prod_congr rfl
  intro i _
  exact (R i).coordinateTest_evalCyclic i x

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.NativeCoverNiltest
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open scoped TensorProduct

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}
  (T : D.Niltest w) (Λ : Subgroup D.filtration.Group) (m : ℕ) (hm : 0 < m)
  (hin : scaledIntegerGrid m ⊆ bchSubgroupCoordinates D.basis Λ)
  (hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid m) (hΛ : Λ ≤ D.lattice)

noncomputable def onSublattice : (D.withLattice Λ m hm hin hout).Niltest w where
  orbit := T.orbit
  observable := T.observable ∘ sublatticeProjection D (D.withLattice Λ m hm hin hout) hΛ
  normBound := T.normBound
  lipBound := T.lipBound
  norm_le _ := T.norm_le _
  lipschitz := sublattice_pullback_lipschitz D (D.withLattice Λ m hm hin hout) hΛ rfl
    T.observable T.lipschitz

theorem onSublattice_orbit : (T.onSublattice Λ m hm hin hout hΛ).orbit = T.orbit := rfl

theorem onSublattice_normBound :
    (T.onSublattice Λ m hm hin hout hΛ).normBound = T.normBound := rfl

theorem onSublattice_lipBound :
    (T.onSublattice Λ m hm hin hout hΛ).lipBound = T.lipBound := rfl

theorem onSublattice_eval (x : σ → ℤ) :
    (T.onSublattice Λ m hm hin hout hΛ).eval x = T.eval x := rfl

theorem onSublattice_evalCyclic (N : ℕ) [NeZero N] (x : σ → ZMod N) :
    (T.onSublattice Λ m hm hin hout hΛ).evalCyclic N x = T.evalCyclic N x := rfl

theorem onSublattice_complexity {p : ℝ} (hT : T.ComplexityLE p)
    (hD : (D.withLattice Λ m hm hin hout).GeometryComplexityLE p) :
    (T.onSublattice Λ m hm hin hout hΛ).ComplexityLE p := ⟨hD, hT.2⟩

theorem onSublattice_unit_interval (hT : T.UnitIntervalValued) :
    (T.onSublattice Λ m hm hin hout hΛ).UnitIntervalValued := fun _ => hT _

theorem onSublattice_vertical (χ : D.RealGroup → CircleFourier.Circle)
    (hT : ∀ z ∈ D.filtration.realification.subgroup s, ∀ x,
      T.observable (z • x) = CircleFourier.character (χ z) * T.observable x)
    (z : D.RealGroup) (hz : z ∈ D.filtration.realification.subgroup s)
    (x : (D.withLattice Λ m hm hin hout).Space) :
    (T.onSublattice Λ m hm hin hout hΛ).observable (z • x) =
      CircleFourier.character (χ z) * (T.onSublattice Λ m hm hin hout hΛ).observable x := by
  induction x using Quotient.inductionOn with
  | _ x => exact hT z hz (QuotientGroup.mk x)

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open NilpotentLieFiltration
open scoped TensorProduct

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}
    (T : D.Niltest w) (E : RationalFilteredNilmanifold L s d)
    (hfil : E.filtration = D.filtration) (hb : E.basis = D.basis)
    (hΛ : E.lattice ≤ D.lattice)

noncomputable def onNativeCover : E.Niltest w where
  orbit := polynomialOrbitOfLog T.orbit.log (by rw [hfil]; exact T.orbit.adapted)
  observable := T.observable ∘ sublatticeProjection D E hΛ
  normBound := T.normBound
  lipBound := T.lipBound
  norm_le _ := T.norm_le _
  lipschitz := sublattice_pullback_lipschitz D E hΛ hb T.observable T.lipschitz

@[simp] theorem onNativeCover_log :
    (T.onNativeCover E hfil hb hΛ).orbit.log = T.orbit.log := rfl

@[simp] theorem onNativeCover_normBound :
    (T.onNativeCover E hfil hb hΛ).normBound = T.normBound := rfl

@[simp] theorem onNativeCover_lipBound :
    (T.onNativeCover E hfil hb hΛ).lipBound = T.lipBound := rfl

@[simp] theorem onNativeCover_eval (x : σ → ℤ) :
    (T.onNativeCover E hfil hb hΛ).eval x = T.eval x := rfl

@[simp] theorem onNativeCover_evalCyclic (N : ℕ) [NeZero N] (x : σ → ZMod N) :
    (T.onNativeCover E hfil hb hΛ).evalCyclic N x = T.evalCyclic N x := rfl

theorem onNativeCover_complexity {p : ℝ} (hT : T.ComplexityLE p)
    (hE : E.GeometryComplexityLE p) :
    (T.onNativeCover E hfil hb hΛ).ComplexityLE p := ⟨hE, hT.2⟩

theorem onNativeCover_unit_interval (hT : T.UnitIntervalValued) :
    (T.onNativeCover E hfil hb hΛ).UnitIntervalValued := fun _ => hT _

theorem onNativeCover_vertical (χ : D.RealGroup → CircleFourier.Circle)
    (hT : ∀ z ∈ D.filtration.realification.subgroup s, ∀ x,
      T.observable (z • x) = CircleFourier.character (χ z) * T.observable x)
    (z : D.RealGroup) (hz : z ∈ D.filtration.realification.subgroup s)
    (x : E.Space) :
    (T.onNativeCover E hfil hb hΛ).observable (z • x) =
      CircleFourier.character (χ z) * (T.onNativeCover E hfil hb hΛ).observable x := by
  induction x using Quotient.inductionOn with
  | _ x => exact hT z hz (QuotientGroup.mk x)

end Erdos3.RationalFilteredNilmanifold.Niltest

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.FormalKernelAbsorption
noncomputable section
namespace OAI

section

namespace Erdos3

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

namespace VectorPolynomial

theorem homogeneous_one_pderiv {σ L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (P : VectorPolynomial σ ℚ L)
    (hP : ∀ α, Finsupp.weight (fun _ : σ => (1 : ℕ)) α ≠ 1 → coefficients P α = 0)
    (i : σ) :
    (MvPolynomial.pderiv i).toLinearMap.rTensor L P = monomial 0 (coefficients P (Finsupp.single i 1)) := by
  classical
  apply coefficients.injective
  apply Finsupp.ext
  intro α
  rw [coefficients_pderiv, coefficients_monomial]
  by_cases hα : α = 0
  · subst α
    simp only [Finsupp.zero_apply, Nat.cast_zero, zero_add, one_smul, Finsupp.single_eq_same]
  · have hp := NilpotentLieFiltration.positive_weight_of_ne_zero (fun _ : σ => 1) (by simp) hα
    have hweight : Finsupp.weight (fun _ : σ => (1 : ℕ)) (α + Finsupp.single i 1) ≠ 1 := by
      rw [map_add, Finsupp.weight_single]
      simp only [one_smul]
      omega
    rw [hP _ hweight, smul_zero, Finsupp.single_eq_of_ne hα]

end VectorPolynomial

namespace NilpotentLieBCHGroup

variable {σ K L : Type*} [AddCommGroup K] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem PolynomialDerivativeSystemMod.absorb (V : Submodule ℚ L)
    (P : PolynomialGroup σ hnil) (S R : K →+ VectorPolynomial σ ℚ L)
    (small rational : σ → VectorPolynomial σ ℚ L) (k a b : σ → K)
    (hSR : PolynomialLiftSystemMod V P S R)
    (hsystem : PolynomialDerivativeSystemMod V P small rational (fun i => S (k i))) :
    PolynomialDerivativeSystemMod V P
      (fun i => small i + S (a i)) (fun i => rational i + R (b i))
      (fun i => S (k i - a i - b i)) := by
  intro i
  have h := (coefficientSubmodule V).add_mem (hsystem i) (hSR (b i))
  change formalLogDerivative i P -
    ((small i + S (a i)) + dualAdjoint P (rational i + R (b i)) + S (k i - a i - b i)) ∈ _
  convert h using 1
  simp only [map_sub, dualAdjoint_add]
  abel

theorem formal_remove_and_absorb (U : LieSubalgebra ℚ L) (V : Submodule ℚ L)
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V)
    (P A B : PolynomialGroup σ hnil) (hA : ∀ α, coefficients A.coord α ∈ U)
    (S R : K →+ VectorPolynomial σ ℚ L)
    (small rational : σ → VectorPolynomial σ ℚ L) (k a b : σ → K)
    (hSR : PolynomialLiftSystemMod V P S R)
    (hsystem : PolynomialDerivativeSystemMod V P small rational (fun i => S (k i))) :
    let S' := (dualAdjointAddEquiv A⁻¹).toAddMonoidHom.comp S
    let R' := (dualAdjointAddEquiv B).toAddMonoidHom.comp R
    PolynomialLiftSystemMod V (A⁻¹ * P * B⁻¹) S' R' ∧
      PolynomialDerivativeSystemMod V (A⁻¹ * P * B⁻¹)
        (fun i => dualAdjoint A⁻¹ (small i - formalLogDerivative i A) + S' (a i))
        (fun i => dualAdjoint B (rational i) - formalLogDerivative i B + R' (b i))
        (fun i => S' (k i - a i - b i)) := by
  intro S' R'
  have hlifts : PolynomialLiftSystemMod V (A⁻¹ * P * B⁻¹) S' R' :=
    PolynomialLiftSystemMod.remove U V hUV P A B hA S R hSR
  have hderivative := PolynomialDerivativeSystemMod.remove U V hUV P A B hA
    small rational (fun i => S (k i)) hsystem
  exact ⟨hlifts, PolynomialDerivativeSystemMod.absorb V (A⁻¹ * P * B⁻¹) S' R'
    _ _ k a b hlifts hderivative⟩

end NilpotentLieBCHGroup
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CommonSubspaceFamily
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

theorem heightBoundedSubspaces_ncard_exp_bound
    {ι L : Type*} [Fintype ι] [AddCommGroup L] [Module ℚ L]
    (e : Basis ι ℚ L) (m : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ((heightBoundedSubspaces e m ⌈Real.exp A⌉₊).ncard : ℝ) ≤
      Real.exp (3 * (m : ℝ) * Fintype.card ι * (A + 2)) := by
  have hc := (finite_card_heightBoundedSubspaces e m ⌈Real.exp A⌉₊).2
  have he := rational_log_height_count_exp_bound (m * Fintype.card ι) hA
  have hr := (Nat.cast_le.mpr hc).trans he
  simpa only [Nat.cast_mul, mul_assoc] using hr

theorem exists_common_height_bounded_subspace_family
    {α ι κ L : Type*} [Fintype ι] [Fintype κ] [AddCommGroup L] [Module ℚ L]
    (e : Basis ι ℚ L) (S : Finset α) (hS : S.Nonempty)
    (K : α → κ → Submodule ℚ L) (m : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (hK : ∀ a ∈ S, ∀ k, K a k ∈ heightBoundedSubspaces e m ⌈Real.exp A⌉₊) :
    ∃ a₀ ∈ S, ∃ T : Finset α, T ⊆ S ∧ a₀ ∈ T ∧ (∀ a ∈ T, K a = K a₀) ∧
      Real.exp (-(3 * (m : ℝ) * Fintype.card ι * (A + 2)) * Fintype.card κ) * S.card ≤
        (T.card : ℝ) := by
  classical
  let C := heightBoundedSubspaces e m ⌈Real.exp A⌉₊
  let : Fintype C := (finite_card_heightBoundedSubspaces e m ⌈Real.exp A⌉₊).1.fintype
  have hcard : Fintype.card C = C.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hcount : (Fintype.card C : ℝ) ≤ Real.exp (3 * (m : ℝ) * Fintype.card ι * (A + 2)) := by
    rw [hcard]
    exact heightBoundedSubspaces_ncard_exp_bound e m hA
  obtain ⟨labels, T, hsub, hnonempty, hsize, hconst⟩ := exists_large_fixed_choices S hS
    (fun a k (u : C) => K a k = u.val)
    (fun a ha k => ⟨⟨K a k, hK a ha k⟩, rfl⟩) hcount
  obtain ⟨a₀, ha₀⟩ := hnonempty
  refine ⟨a₀, hsub ha₀, T, hsub, ha₀, ?_, hsize⟩
  intro a ha
  funext k
  exact (hconst a ha k).trans (hconst a₀ ha₀ k).symm

end Erdos3

end

end OAI
end

