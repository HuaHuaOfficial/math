import Conjectures.Erdos.ProgressionsPort.G0023
import Conjectures.Erdos.ProgressionsPort.G0024

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Nilpotent.BCHConjugationLinear
noncomputable section
namespace OAI

section

namespace Erdos3

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s t : ℕ}

attribute [local instance] LieRing.ofAssociativeRing

theorem lieBCH_eq_of_step_le (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (hst : s ≤ t) (a b : L) : lieBCH t a b = lieBCH s a b := by
  let x : Fin 2 → FreeLieAlgebra ℚ (Fin 2) := FreeLieAlgebra.of ℚ
  let F := truncatedSeriesFiltration (A := FreeAlgebra ℚ (Fin 2)) s
  have hx (i : Fin 2) : scaledFreeGenerator s i ∈ F.layer 1 := scaledFreeGenerator_mem_layer s i
  have h : scaledFreeLieEval s (lieBCH t (x 0) (x 1)) =
      scaledFreeLieEval s (lieBCH s (x 0) (x 1)) := by
    simp only [map_lieBCH, x, scaledFreeLieEval_of]
    rw [(F.extend hst).lieBCH_eq (hx 0) (hx 1), F.lieBCH_eq (hx 0) (hx 1)]
  have he := lie_lift_eq_of_scaledFreeLieEval_eq ![a, b] hnil h
  simpa only [map_lieBCH, x, FreeLieAlgebra.lift_of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] using he

theorem lieBCH_eq_of_nilpotent_steps (hs : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (ht : LieModule.lowerCentralSeries ℚ L L t = ⊥) (a b : L) : lieBCH s a b = lieBCH t a b := by
  rcases le_total s t with hst | hts
  · exact (lieBCH_eq_of_step_le hs hst a b).symm
  · exact lieBCH_eq_of_step_le ht hts a b

theorem map_lieBCH_of_nilpotent_steps (φ : L →ₗ⁅ℚ⁆ M)
    (hs : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (ht : LieModule.lowerCentralSeries ℚ M M t = ⊥) (a b : L) :
    φ (lieBCH s a b) = lieBCH t (φ a) (φ b) := by
  rcases le_total s t with hst | hts
  · rw [← lieBCH_eq_of_step_le hs hst, map_lieBCH]
  · rw [map_lieBCH, lieBCH_eq_of_step_le ht hts]

end Erdos3

end

section

namespace Erdos3.NilpotentLieBCHGroup

variable {L M N : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [LieRing N] [LieAlgebra ℚ N] {s t u : ℕ}
  {hL : LieModule.lowerCentralSeries ℚ L L s = ⊥}
  {hM : LieModule.lowerCentralSeries ℚ M M t = ⊥}
  {hN : LieModule.lowerCentralSeries ℚ N N u = ⊥}

noncomputable def mapOfSteps (φ : L →ₗ⁅ℚ⁆ M) :
    NilpotentLieBCHGroup L s hL →* NilpotentLieBCHGroup M t hM where
  toFun g := ⟨φ g.coord⟩
  map_one' := ext (map_zero φ)
  map_mul' g h := ext (map_lieBCH_of_nilpotent_steps φ hL hM g.coord h.coord)

@[simp] theorem mapOfSteps_coord (φ : L →ₗ⁅ℚ⁆ M) (g : NilpotentLieBCHGroup L s hL) :
    (mapOfSteps (hM := hM) φ g).coord = φ g.coord := rfl

theorem mapOfSteps_injective (φ : L →ₗ⁅ℚ⁆ M) (hφ : Function.Injective φ) :
    Function.Injective (mapOfSteps (hL := hL) (hM := hM) φ) := by
  intro g h heq
  exact ext (hφ (congrArg coord heq))

theorem mapOfSteps_surjective (φ : L →ₗ⁅ℚ⁆ M) (hφ : Function.Surjective φ) :
    Function.Surjective (mapOfSteps (hL := hL) (hM := hM) φ) := by
  intro g
  obtain ⟨x, hx⟩ := hφ g.coord
  exact ⟨⟨x⟩, ext hx⟩

theorem mapOfSteps_comp (φ : L →ₗ⁅ℚ⁆ M) (ψ : M →ₗ⁅ℚ⁆ N) :
    (mapOfSteps (hL := hM) (hM := hN) ψ).comp (mapOfSteps (hL := hL) (hM := hM) φ) =
      mapOfSteps (hL := hL) (hM := hN) (ψ.comp φ) := by
  ext g
  rfl

noncomputable def changeStep (hs : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (ht : LieModule.lowerCentralSeries ℚ L L t = ⊥) :
    NilpotentLieBCHGroup L s hs ≃* NilpotentLieBCHGroup L t ht where
  toFun g := ⟨g.coord⟩
  invFun g := ⟨g.coord⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' g h := ext (lieBCH_eq_of_nilpotent_steps hs ht g.coord h.coord)

@[simp] theorem changeStep_coord (hs : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (ht : LieModule.lowerCentralSeries ℚ L L t = ⊥) (g : NilpotentLieBCHGroup L s hs) :
    (changeStep hs ht g).coord = g.coord := rfl

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3

open Module
open scoped Matrix

variable {ι κ L M : Type*} [Fintype ι] [Fintype κ]
  [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s t : ℕ} {hL : LieModule.lowerCentralSeries ℚ L L s = ⊥}
  {hM : LieModule.lowerCentralSeries ℚ M M t = ⊥}

theorem bchSubgroupCoordinates_comap_of_steps [DecidableEq κ]
    (b : Basis κ ℚ M) (e : Basis ι ℚ L)
    (φ : M →ₗ⁅ℚ⁆ L) (Γ : Subgroup (NilpotentLieBCHGroup L s hL)) :
    bchSubgroupCoordinates b (Γ.comap (NilpotentLieBCHGroup.mapOfSteps (hL := hM) φ)) =
      (LinearMap.toMatrix b e φ.toLinearMap).mulVec ⁻¹' bchSubgroupCoordinates e Γ := by
  ext x
  change ((⟨φ (b.equivFun.symm x)⟩ : NilpotentLieBCHGroup L s hL) ∈ Γ) ↔
    ((⟨e.equivFun.symm (LinearMap.toMatrix b e φ.toLinearMap *ᵥ x)⟩ :
      NilpotentLieBCHGroup L s hL) ∈ Γ)
  rw [basisMatrix_mulVec, LinearEquiv.symm_apply_apply]
  rfl

theorem exists_bchSubgroup_comap_grid_of_steps [DecidableEq ι] [DecidableEq κ]
    (b : Basis κ ℚ M) (e : Basis ι ℚ L) (φ : M →ₗ⁅ℚ⁆ L) (hφ : Function.Injective φ)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hL)) {H l : ℕ} (hHpos : 1 ≤ H) (hlpos : 0 < l)
    (hB : ∀ i j, RationalHeightLE (LinearMap.toMatrix b e φ.toLinearMap i j) H)
    (hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (houter : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l)
    {p : ℝ} (hp : 0 ≤ p) (hd : (Fintype.card ι : ℝ) ≤ p) (hr : (Fintype.card κ : ℝ) ≤ p)
    (hH : (H : ℝ) ≤ Real.exp p) (hl : (l : ℝ) ≤ Real.exp p) :
    ∃ N : ℕ, 0 < N ∧ (N : ℝ) ≤ Real.exp ((p + 2) ^ 9) ∧
      scaledIntegerGrid N ⊆ bchSubgroupCoordinates b
        (Γ.comap (NilpotentLieBCHGroup.mapOfSteps (hL := hM) φ)) ∧
      bchSubgroupCoordinates b
        (Γ.comap (NilpotentLieBCHGroup.mapOfSteps (hL := hM) φ)) ⊆ denominatorGrid N := by
  rw [bchSubgroupCoordinates_comap_of_steps b e φ Γ]
  exact exists_preimage_grid_exp_bound (LinearMap.toMatrix b e φ.toLinearMap)
    (Matrix.mulVec_injective_iff.mp (basisMatrix_injective b e φ.toLinearMap hφ))
    hHpos hlpos hB _ hinner houter hp hd hr hH hl

end Erdos3

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped Manifold ContDiff

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

variable (e : Basis ι ℝ L)

noncomputable def rightTranslate (g : NilpotentLieBCHGroup L s hnil) (x : ι → ℝ) : ι → ℝ :=
  basisHomeomorph e ((basisHomeomorph e).symm x * g)

@[simp] theorem rightTranslate_coordinates (g h : NilpotentLieBCHGroup L s hnil) :
    rightTranslate e h (basisHomeomorph e g) = basisHomeomorph e (g * h) := by
  simp only [rightTranslate, Homeomorph.symm_apply_apply]

@[simp] theorem rightTranslate_one : rightTranslate (hnil := hnil) e 1 = id := by
  funext x
  simp only [rightTranslate, mul_one, Homeomorph.apply_symm_apply, id_eq]

theorem rightTranslate_comp (g h : NilpotentLieBCHGroup L s hnil) :
    rightTranslate e h ∘ rightTranslate e g = rightTranslate e (g * h) := by
  funext x
  simp only [Function.comp_apply, rightTranslate, Homeomorph.symm_apply_apply, mul_assoc]

variable [IsScalarTower ℚ ℝ L]

theorem contDiff_rightTranslate (g : NilpotentLieBCHGroup L s hnil) (n : ℕ∞ω) :
    ContDiff ℝ n (rightTranslate e g) := by
  let := basisChartedSpace (hnil := hnil) e
  let := lieGroup_basis (hnil := hnil) e n
  exact ((contMDiff_basisHomeomorph e n).comp
    ((contMDiff_basisHomeomorph_symm e n).mul contMDiff_const)).contDiff

theorem rightTranslate_fderiv_leftInverse (g : NilpotentLieBCHGroup L s hnil) (x : ι → ℝ) :
    (fderiv ℝ (rightTranslate e g⁻¹) (rightTranslate e g x)).comp
      (fderiv ℝ (rightTranslate e g) x) = ContinuousLinearMap.id ℝ (ι → ℝ) := by
  have hg := (contDiff_rightTranslate e g 1).differentiable (by decide)
  have hi := (contDiff_rightTranslate e g⁻¹ 1).differentiable (by decide)
  rw [← fderiv_comp x hi.differentiableAt hg.differentiableAt,
    rightTranslate_comp, mul_inv_cancel, rightTranslate_one, fderiv_id]

theorem rightTranslate_fderiv_injective (g : NilpotentLieBCHGroup L s hnil) (x : ι → ℝ) :
    Function.Injective (fderiv ℝ (rightTranslate e g) x) := by
  intro v w hvw
  have h := congrArg (fderiv ℝ (rightTranslate e g⁻¹) (rightTranslate e g x)) hvw
  simpa only [← ContinuousLinearMap.comp_apply, rightTranslate_fderiv_leftInverse,
    ContinuousLinearMap.id_apply] using h

noncomputable def rightVelocity (g : NilpotentLieBCHGroup L s hnil) :
    (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  fderiv ℝ (rightTranslate e g⁻¹) (basisHomeomorph e g)

theorem rightVelocity_injective (g : NilpotentLieBCHGroup L s hnil) :
    Function.Injective (rightVelocity e g) :=
  rightTranslate_fderiv_injective e g⁻¹ (basisHomeomorph e g)

omit [IsScalarTower ℚ ℝ L] in
@[simp] theorem rightVelocity_one :
    rightVelocity (hnil := hnil) e 1 = ContinuousLinearMap.id ℝ (ι → ℝ) := by
  simp only [rightVelocity, inv_one, rightTranslate_one, fderiv_id]

theorem rightVelocity_mul (g h : NilpotentLieBCHGroup L s hnil) :
    (rightVelocity e (g * h)).comp (fderiv ℝ (rightTranslate e h) (basisHomeomorph e g)) =
      rightVelocity e g := by
  have hh := (contDiff_rightTranslate e h 1).differentiable (by decide)
  have hi := (contDiff_rightTranslate e (g * h)⁻¹ 1).differentiable (by decide)
  unfold rightVelocity
  rw [← rightTranslate_coordinates e g h, ← fderiv_comp _ hi.differentiableAt hh.differentiableAt,
    rightTranslate_comp]
  simp only [mul_inv_rev, mul_inv_cancel_left]

theorem contDiff_rightVelocity :
    ContDiff ℝ ∞ (fun x : ι → ℝ => rightVelocity (hnil := hnil) e ((basisHomeomorph e).symm x)) := by
  have h : ContDiff ℝ ∞ (fun p : (ι → ℝ) × (ι → ℝ) =>
      e.equivFun (lieBCH s (e.equivFun.symm p.2) (e.equivFun.symm (-p.1)))) :=
    ContDiff.comp
      (g := fun z : (ι → ℝ) × (ι → ℝ) =>
        e.equivFun (lieBCH s (e.equivFun.symm z.1) (e.equivFun.symm z.2)))
      (f := fun p : (ι → ℝ) × (ι → ℝ) => (p.2, -p.1))
      (contDiff_coordinateBCH (n := ∞) e s) (contDiff_snd.prodMk contDiff_fst.neg)
  have hd : ContDiff ℝ ∞ (fun x : ι → ℝ =>
      fderiv ℝ (fun y => e.equivFun (lieBCH s (e.equivFun.symm y) (e.equivFun.symm (-x)))) x) :=
    h.fderiv contDiff_id (by simp)
  convert hd using 1
  funext x
  unfold rightVelocity
  rw [Homeomorph.apply_symm_apply]
  apply congrArg (fun f : (ι → ℝ) → (ι → ℝ) => fderiv ℝ f x)
  funext y
  change e.equivFun (lieBCH s (e.equivFun.symm y) (-e.equivFun.symm x)) = _
  rw [map_neg]

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3

open scoped ContDiff

noncomputable def coordinateDotForm {ι : Type*} [Fintype ι] :
    (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ :=
  ∑ i, (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
    (ContinuousLinearMap.proj i) (ContinuousLinearMap.proj i)

@[simp] theorem coordinateDotForm_apply {ι : Type*} [Fintype ι] (v w : ι → ℝ) :
    coordinateDotForm v w = ∑ i, v i * w i := by
  simp [coordinateDotForm]

theorem contDiff_bilinearComp_self {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞ω}
    (B : F →L[ℝ] F →L[ℝ] ℝ) (T : E → F →L[ℝ] F) (hT : ContDiff ℝ n T) :
    ContDiff ℝ n (fun x => B.bilinearComp (T x) (T x)) := by
  have hflip : ContDiff ℝ n (fun A : F →L[ℝ] F →L[ℝ] ℝ => A.flip) :=
    (show IsBoundedLinearMap ℝ (fun A : F →L[ℝ] F →L[ℝ] ℝ => A.flip) from
      { map_add := ContinuousLinearMap.flip_add
        map_smul := ContinuousLinearMap.flip_smul
        bound := ⟨1, zero_lt_one, fun A => by simp only [one_mul, ContinuousLinearMap.opNorm_flip, le_refl]⟩ }).contDiff
  exact hflip.comp ((hflip.comp (contDiff_const.clm_comp hT)).clm_comp hT)

end Erdos3

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped ContDiff

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

variable (e : Basis ι ℝ L)

noncomputable def rightInnerForm (g : NilpotentLieBCHGroup L s hnil) :
    (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ :=
  coordinateDotForm.bilinearComp (rightVelocity e g) (rightVelocity e g)

theorem rightInnerForm_apply (g : NilpotentLieBCHGroup L s hnil) (v w : ι → ℝ) :
    rightInnerForm e g v w = ∑ i, rightVelocity e g v i * rightVelocity e g w i := by
  simp only [rightInnerForm, ContinuousLinearMap.bilinearComp_apply, coordinateDotForm_apply]

theorem rightInnerForm_symm (g : NilpotentLieBCHGroup L s hnil) (v w : ι → ℝ) :
    rightInnerForm e g v w = rightInnerForm e g w v := by
  simp only [rightInnerForm_apply, mul_comm]

@[simp] theorem rightInnerForm_one : rightInnerForm (hnil := hnil) e 1 = coordinateDotForm := by
  ext v w
  simp only [rightInnerForm, rightVelocity_one, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.id_apply]

variable [IsScalarTower ℚ ℝ L]

theorem rightInnerForm_pos (g : NilpotentLieBCHGroup L s hnil) (v : ι → ℝ) (hv : v ≠ 0) :
    0 < rightInnerForm e g v v := by
  have hne : rightVelocity e g v ≠ 0 := by
    intro h
    apply hv
    exact (rightVelocity_injective e g) (h.trans (map_zero _).symm)
  obtain ⟨i, hi⟩ : ∃ i, rightVelocity e g v i ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  rw [rightInnerForm_apply]
  exact (Finset.sum_pos_iff_of_nonneg (fun j _ => mul_self_nonneg _)).mpr
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

theorem rightInnerForm_right_invariant (g h : NilpotentLieBCHGroup L s hnil) (v w : ι → ℝ) :
    rightInnerForm e (g * h)
      (fderiv ℝ (rightTranslate e h) (basisHomeomorph e g) v)
      (fderiv ℝ (rightTranslate e h) (basisHomeomorph e g) w) = rightInnerForm e g v w := by
  have hv := congrArg (fun T : (ι → ℝ) →L[ℝ] (ι → ℝ) => T v) (rightVelocity_mul e g h)
  have hw := congrArg (fun T : (ι → ℝ) →L[ℝ] (ι → ℝ) => T w) (rightVelocity_mul e g h)
  simp only [ContinuousLinearMap.comp_apply] at hv hw
  simp only [rightInnerForm_apply, hv, hw]

theorem contDiff_rightInnerForm :
    ContDiff ℝ ∞ (fun x : ι → ℝ => rightInnerForm (hnil := hnil) e ((basisHomeomorph e).symm x)) :=
  contDiff_bilinearComp_self (E := ι → ℝ) (F := ι → ℝ) (n := ∞) coordinateDotForm
    (fun x => rightVelocity (hnil := hnil) e ((basisHomeomorph e).symm x))
    (contDiff_rightVelocity (hnil := hnil) e)

theorem rightInnerForm_isVonNBounded (g : NilpotentLieBCHGroup L s hnil) :
    Bornology.IsVonNBounded ℝ {v : ι → ℝ | rightInnerForm e g v v < 1} := by
  let A := fderiv ℝ (rightTranslate e g)
    (rightTranslate e g⁻¹ (basisHomeomorph e g))
  have hleft : A.comp (rightVelocity e g) = ContinuousLinearMap.id ℝ (ι → ℝ) := by
    simpa only [inv_inv, A, rightVelocity] using
      rightTranslate_fderiv_leftInverse e g⁻¹ (basisHomeomorph e g)
  apply (NormedSpace.isVonNBounded_iff' ℝ).mpr
  refine ⟨‖A‖, ?_⟩
  intro v hv
  change rightInnerForm e g v v < 1 at hv
  have hTv : ‖rightVelocity e g v‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    have hi : rightVelocity e g v i * rightVelocity e g v i ≤ rightInnerForm e g v v := by
      rw [rightInnerForm_apply]
      exact Finset.single_le_sum (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    constructor <;> nlinarith
  have heq : A (rightVelocity e g v) = v := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
      congrArg (fun T : (ι → ℝ) →L[ℝ] (ι → ℝ) => T v) hleft
  calc
    ‖v‖ = ‖A (rightVelocity e g v)‖ := congrArg norm heq.symm
    _ ≤ ‖A‖ * ‖rightVelocity e g v‖ := A.le_opNorm _
    _ ≤ ‖A‖ := mul_le_of_le_one_right (norm_nonneg _) hTv

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3

open Module MvPolynomial
open scoped NNReal Topology

theorem lieBCH_right_coordinates_sub_bound {ι L : Type*} [Fintype ι]
    [LieRing L] [LieAlgebra ℝ L] [LieAlgebra ℚ L] [IsScalarTower ℚ ℝ L]
    (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ) {H s : ℕ}
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (x y z : L) {B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (hx : ∀ i, |e.repr x i| ≤ B) (hy : ∀ i, |e.repr y i| ≤ B)
    (hz : ∀ i, |e.repr z i| ≤ B) (hxy : ∀ i, |e.repr x i - e.repr y i| ≤ δ) (k : ι) :
    |e.repr (lieBCH s x z) k - e.repr (lieBCH s y z) k| ≤
      bchBoxCoordinateBound s (Fintype.card ι) H B * δ := by
  classical
  let P := bchCoordinatePolynomial c s k
  let v : Fin 2 × ι → ℝ := fun i => e.repr (![x, z] i.1) i.2
  let w : Fin 2 × ι → ℝ := fun i => e.repr (![y, z] i.1) i.2
  have hdegree : P.totalDegree ≤ s := bchCoordinatePolynomial_totalDegree c s k
  have hv (i : Fin 2 × ι) : |v i| ≤ B := by
    rcases i with ⟨j, i⟩
    fin_cases j
    · exact hx i
    · exact hz i
  have hw (i : Fin 2 × ι) : |w i| ≤ B := by
    rcases i with ⟨j, i⟩
    fin_cases j
    · exact hy i
    · exact hz i
  have hvw (i : Fin 2 × ι) : |v i - w i| ≤ δ := by
    rcases i with ⟨j, i⟩
    fin_cases j
    · exact hxy i
    · simpa [v, w] using hδ
  have hcoeff (m) : |((P.coeff m : ℚ) : ℝ)| ≤ bchCoordinateHeight s (Fintype.card ι) H :=
    (bchCoordinatePolynomial_height c hc s k m).abs_real_le
  have h := abs_aeval_sub_aeval_box_bound P v w (Nat.cast_nonneg _) hB hδ hcoeff hv hw hvw hdegree
  have hevalv : aeval v P = e.repr (lieBCH s x z) k :=
    bchCoordinatePolynomial_eval_over e c hstructure s x z k
  have hevalw : aeval w P = e.repr (lieBCH s y z) k :=
    bchCoordinatePolynomial_eval_over e c hstructure s y z k
  rw [hevalv, hevalw] at h
  have hcard := polynomial_support_card_le P hdegree
  apply h.trans
  dsimp only [bchBoxCoordinateBound]
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
  gcongr
  exact_mod_cast hcard

namespace NilpotentLieBCHGroup

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℝ L] [LieAlgebra ℚ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s H : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem lipschitzOn_rightTranslate_box (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (g : NilpotentLieBCHGroup L s hnil) (B : ℝ) (hB : 1 ≤ B)
    (hg : ∀ i, |e.repr g.coord i| ≤ B) :
    LipschitzOnWith ⟨bchBoxCoordinateBound s (Fintype.card ι) H B,
      bchBoxCoordinateBound_nonneg _ _ _ (by linarith)⟩
      (rightTranslate e g) {v | ∀ i, |v i| ≤ B} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro v hv w hw
  change ∀ i, |v i| ≤ B at hv
  change ∀ i, |w i| ≤ B at hw
  apply (dist_pi_le_iff (mul_nonneg
    (bchBoxCoordinateBound_nonneg _ _ _ (by linarith : 0 ≤ B)) dist_nonneg)).mpr
  intro k
  rw [Real.dist_eq]
  change |e.equivFun (lieBCH s (e.equivFun.symm v) g.coord) k -
    e.equivFun (lieBCH s (e.equivFun.symm w) g.coord) k| ≤ _
  simp only [Basis.equivFun_apply]
  apply lieBCH_right_coordinates_sub_bound e c hstructure hc _ _ _ hB dist_nonneg
  · simpa only [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply] using hv
  · simpa only [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply] using hw
  · exact hg
  · intro i
    simpa only [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply, Real.dist_eq] using
      dist_le_pi_dist v w i

theorem norm_fderiv_rightTranslate_zero_le (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (g : NilpotentLieBCHGroup L s hnil) (B : ℝ) (hB : 1 ≤ B)
    (hg : ∀ i, |e.repr g.coord i| ≤ B) :
    ‖fderiv ℝ (rightTranslate e g) 0‖ ≤ bchBoxCoordinateBound s (Fintype.card ι) H B := by
  apply norm_fderiv_le_of_lipschitzOn ℝ ?_ (lipschitzOn_rightTranslate_box e c hstructure hc g B hB hg)
  apply Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ι → ℝ) (by linarith : 0 < B))
  intro v hv i
  have hi := norm_le_pi_norm v i
  rw [Metric.mem_ball, dist_zero_right] at hv
  exact (show |v i| ≤ ‖v‖ by simpa only [Real.norm_eq_abs] using hi).trans hv.le

end NilpotentLieBCHGroup
end Erdos3

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module Bundle
open scoped Manifold ContDiff

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

variable (e : Basis ι ℝ L)

noncomputable def rightRiemannianMetric :
    letI := basisChartedSpace (hnil := hnil) e
    RiemannianMetric (fun g : NilpotentLieBCHGroup L s hnil => TangentSpace 𝓘(ℝ, ι → ℝ) g) := by
  letI := basisChartedSpace (hnil := hnil) e
  refine
    { inner := fun g => ?_
      symm := ?_
      pos := ?_
      continuousAt := ?_
      isVonNBounded := ?_ }
  · exact rightInnerForm e g
  · intro g v w
    exact rightInnerForm_symm e g v w
  · intro g v hv
    exact rightInnerForm_pos e g v hv
  · intro g
    exact ((rightInnerForm e g).continuous.clm_apply continuous_id).continuousAt
  · intro g
    exact rightInnerForm_isVonNBounded e g

omit [IsScalarTower ℚ ℝ L] in
theorem basisChart_mem_source (x y : NilpotentLieBCHGroup L s hnil) :
    letI := basisChartedSpace (hnil := hnil) e
    y ∈ (chartAt (ι → ℝ) x).source := by
  let := basisChartedSpace (hnil := hnil) e
  change y ∈ ((basisHomeomorph e).isOpenEmbedding.toOpenPartialHomeomorph (basisHomeomorph e)).source
  simp

omit [IsScalarTower ℚ ℝ L] in
theorem basis_tangentCoordChange (x y z : NilpotentLieBCHGroup L s hnil) :
    letI := basisChartedSpace (hnil := hnil) e
    letI := isManifold_basis (hnil := hnil) e 1
    tangentCoordChange 𝓘(ℝ, ι → ℝ) x y z = ContinuousLinearMap.id ℝ (ι → ℝ) := by
  let := basisChartedSpace (hnil := hnil) e
  let := isManifold_basis (hnil := hnil) e 1
  apply ContinuousLinearMap.ext
  intro v
  change tangentCoordChange 𝓘(ℝ, ι → ℝ) x x z v = v
  apply tangentCoordChange_self
  rw [extChartAt_source]
  exact basisChart_mem_source e x z

omit [IsScalarTower ℚ ℝ L] in
theorem basis_tangent_trivialization (x y : NilpotentLieBCHGroup L s hnil) (v : ι → ℝ) :
    letI := basisChartedSpace (hnil := hnil) e
    letI := isManifold_basis (hnil := hnil) e 1
    (trivializationAt (ι → ℝ) (TangentSpace 𝓘(ℝ, ι → ℝ)) x ⟨y, v⟩).2 = v := by
  let := basisChartedSpace (hnil := hnil) e
  let := isManifold_basis (hnil := hnil) e 1
  change tangentCoordChange 𝓘(ℝ, ι → ℝ) y x y v = v
  rw [basis_tangentCoordChange]
  rfl

omit [IsScalarTower ℚ ℝ L] in
theorem basis_tangent_symmL (x y : NilpotentLieBCHGroup L s hnil) (v : ι → ℝ) :
    letI := basisChartedSpace (hnil := hnil) e
    letI := isManifold_basis (hnil := hnil) e 1
    (trivializationAt (ι → ℝ) (TangentSpace 𝓘(ℝ, ι → ℝ)) x).symmL ℝ y v = v := by
  let := basisChartedSpace (hnil := hnil) e
  let := isManifold_basis (hnil := hnil) e 1
  rw [TangentBundle.symmL_trivializationAt_eq_core (basisChart_mem_source e x y)]
  change tangentCoordChange 𝓘(ℝ, ι → ℝ) x y y v = v
  rw [basis_tangentCoordChange]
  rfl

theorem contMDiff_rightInnerForm :
    letI := basisChartedSpace (hnil := hnil) e
    ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ) ∞
      (rightInnerForm (hnil := hnil) e) := by
  let := basisChartedSpace (hnil := hnil) e
  have h := (contDiff_rightInnerForm (hnil := hnil) e).contMDiff.comp
    (contMDiff_basisHomeomorph (hnil := hnil) e ∞)
  simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using h

noncomputable def rightSmoothRiemannianMetric :
    letI := basisChartedSpace (hnil := hnil) e
    letI := isManifold_basis (hnil := hnil) e ∞
    ContMDiffRiemannianMetric 𝓘(ℝ, ι → ℝ) ∞ (ι → ℝ)
      (fun g : NilpotentLieBCHGroup L s hnil => TangentSpace 𝓘(ℝ, ι → ℝ) g) := by
  letI := basisChartedSpace (hnil := hnil) e
  letI := isManifold_basis (hnil := hnil) e ∞
  refine
    { __ := rightRiemannianMetric (hnil := hnil) e
      contMDiff := ?_ }
  intro x
  rw [contMDiffAt_section]
  convert (contMDiff_rightInnerForm (hnil := hnil) e).contMDiffAt (x := x) using 1; try rfl
  funext y
  ext v w
  simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    rightRiemannianMetric, Trivialization.continuousLinearMapAt_apply]
  have hy : y ∈ (trivializationAt (ι → ℝ) (TangentSpace 𝓘(ℝ, ι → ℝ)) x).baseSet :=
    basisChart_mem_source e x y
  have hw : (trivializationAt (ι → ℝ) (TangentSpace 𝓘(ℝ, ι → ℝ)) x).symm y w = w :=
    (Trivialization.symmL_apply (R := ℝ) _ hy w).symm.trans (basis_tangent_symmL e x y w)
  change rightInnerForm e y
    ((trivializationAt (ι → ℝ) (TangentSpace 𝓘(ℝ, ι → ℝ)) x).symmL ℝ y v)
    ((trivializationAt (ι → ℝ) (TangentSpace 𝓘(ℝ, ι → ℝ)) x).symm y w) = rightInnerForm e y v w
  exact congrArg₂ (fun a b : ι → ℝ => rightInnerForm e y a b)
    (basis_tangent_symmL e x y v) hw

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3

open _root_.Set
open scoped ENNReal Topology

theorem edist_ne_top_of_preconnected {X : Type*} [PseudoEMetricSpace X] [PreconnectedSpace X]
    (x y : X) : edist x y ≠ ⊤ := by
  have ho : IsOpen (Metric.eball x ⊤)ᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    apply Filter.mem_of_superset (Metric.eball_mem_nhds z zero_lt_one)
    intro w hw hfin
    apply hz
    change edist z x < ⊤
    have hzw : edist z w < ⊤ := by
      have hw' : edist w z < 1 := hw
      rw [edist_comm]
      exact hw'.trans (by simp)
    exact (edist_triangle z w x).trans_lt (ENNReal.add_lt_top.mpr ⟨hzw, hfin⟩)
  have hall : Metric.eball x ⊤ = univ :=
    (show IsClopen (Metric.eball x ⊤) from ⟨isOpen_compl_iff.mp ho, Metric.isOpen_eball⟩).eq_univ
      ⟨x, by simp⟩
  have hy : y ∈ Metric.eball x ⊤ := by rw [hall]; trivial
  have hxy : edist y x < ⊤ := hy
  exact (by simpa only [edist_comm] using hxy.ne)

end Erdos3

namespace Erdos3.NilpotentLieBCHGroup

open Module Bundle
open scoped Manifold ContDiff

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

variable (e : Basis ι ℝ L)

@[instance_reducible]
noncomputable def rightRiemannianBundle :
    letI := basisChartedSpace (hnil := hnil) e
    RiemannianBundle (fun g : NilpotentLieBCHGroup L s hnil => TangentSpace 𝓘(ℝ, ι → ℝ) g) := by
  letI := basisChartedSpace (hnil := hnil) e
  letI := isManifold_basis (hnil := hnil) e ∞
  exact ⟨(rightSmoothRiemannianMetric (hnil := hnil) e).toRiemannianMetric⟩

theorem rightRiemannianBundle_continuous :
    letI := basisChartedSpace (hnil := hnil) e
    letI := isManifold_basis (hnil := hnil) e ∞
    letI := rightRiemannianBundle (hnil := hnil) e
    IsContinuousRiemannianBundle (ι → ℝ)
      (fun g : NilpotentLieBCHGroup L s hnil => TangentSpace 𝓘(ℝ, ι → ℝ) g) := by
  let := basisChartedSpace (hnil := hnil) e
  let := isManifold_basis (hnil := hnil) e ∞
  let := rightRiemannianBundle (hnil := hnil) e
  exact ⟨(rightSmoothRiemannianMetric e).inner,
    (rightSmoothRiemannianMetric e).contMDiff.continuous, fun _ _ _ => rfl⟩

@[instance_reducible]
noncomputable def rightEMetricSpace : EMetricSpace (NilpotentLieBCHGroup L s hnil) := by
  letI := basisChartedSpace (hnil := hnil) e
  letI := isManifold_basis (hnil := hnil) e ∞
  letI := rightRiemannianBundle (hnil := hnil) e
  letI := rightRiemannianBundle_continuous (hnil := hnil) e
  letI : T3Space (NilpotentLieBCHGroup L s hnil) := (basisHomeomorph e).isEmbedding.t3Space
  exact EMetricSpace.ofRiemannianMetric 𝓘(ℝ, ι → ℝ) (NilpotentLieBCHGroup L s hnil)

theorem rightEMetricSpace_topology :
    (rightEMetricSpace (hnil := hnil) e).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (NilpotentLieBCHGroup L s hnil)) := rfl

@[instance_reducible]
noncomputable def rightMetricSpace : MetricSpace (NilpotentLieBCHGroup L s hnil) := by
  letI := rightEMetricSpace (hnil := hnil) e
  exact EMetricSpace.toMetricSpace edist_ne_top_of_preconnected

theorem rightMetricSpace_topology :
    (rightMetricSpace (hnil := hnil) e).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (NilpotentLieBCHGroup L s hnil)) := rfl

theorem rightMetricSpace_isRiemannian :
    letI := basisChartedSpace (hnil := hnil) e
    letI := isManifold_basis (hnil := hnil) e ∞
    letI := rightRiemannianBundle (hnil := hnil) e
    letI := rightMetricSpace (hnil := hnil) e
    IsRiemannianManifold 𝓘(ℝ, ι → ℝ) (NilpotentLieBCHGroup L s hnil) := by
  let := basisChartedSpace (hnil := hnil) e
  let := isManifold_basis (hnil := hnil) e ∞
  let := rightRiemannianBundle (hnil := hnil) e
  let := rightMetricSpace (hnil := hnil) e
  exact ⟨fun _ _ => rfl⟩

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module Bundle Manifold
open scoped Manifold ContDiff Bundle

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

variable (e : Basis ι ℝ L)

theorem basis_extChartAt_apply (g x : NilpotentLieBCHGroup L s hnil) :
    letI := basisChartedSpace (hnil := hnil) e
    extChartAt 𝓘(ℝ, ι → ℝ) g x = basisHomeomorph e x := rfl

theorem basis_extChartAt_symm_apply (g : NilpotentLieBCHGroup L s hnil) (x : ι → ℝ) :
    letI := basisChartedSpace (hnil := hnil) e
    (extChartAt 𝓘(ℝ, ι → ℝ) g).symm x = (basisHomeomorph e).symm x := by
  let := basisChartedSpace (hnil := hnil) e
  have hs : (basisHomeomorph e).symm x ∈ (extChartAt 𝓘(ℝ, ι → ℝ) g).source := by
    rw [extChartAt_source]
    exact basisChart_mem_source e g _
  have h := (extChartAt 𝓘(ℝ, ι → ℝ) g).left_inv hs
  rw [basis_extChartAt_apply, Homeomorph.apply_symm_apply] at h
  exact h

variable [IsScalarTower ℚ ℝ L]

theorem mfderiv_mul_right_coordinates (g h : NilpotentLieBCHGroup L s hnil) (v : ι → ℝ) :
    letI := basisChartedSpace (hnil := hnil) e
    mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) (fun x => x * h) g v =
      fderiv ℝ (rightTranslate e h) (basisHomeomorph e g) v := by
  let := basisChartedSpace (hnil := hnil) e
  let := lieGroup_basis (hnil := hnil) e 1
  have hm : MDifferentiableAt 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) (fun x => x * h) g :=
    contMDiff_mul_right.mdifferentiableAt one_ne_zero
  rw [hm.mfderiv_abuse]
  simp only [writtenInExtChartAt, Function.comp_def, basis_extChartAt_apply,
    basis_extChartAt_symm_apply, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  rfl

theorem enorm_mfderiv_mul_right (g h : NilpotentLieBCHGroup L s hnil) :
    letI := basisChartedSpace (hnil := hnil) e
    letI := rightRiemannianBundle (hnil := hnil) e
    ∀ v : TangentSpace 𝓘(ℝ, ι → ℝ) g,
      ‖mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) (fun x => x * h) g v‖ₑ = ‖v‖ₑ := by
  let := basisChartedSpace (hnil := hnil) e
  let := rightRiemannianBundle (hnil := hnil) e
  intro v
  have hn : ‖mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) (fun x => x * h) g v‖ = ‖v‖ := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
    congr 1
    change rightInnerForm e (g * h)
      (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) (fun x => x * h) g v)
      (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) (fun x => x * h) g v) = rightInnerForm e g v v
    have hv := mfderiv_mul_right_coordinates e g h v
    exact (congrArg₂ (fun a b : ι → ℝ => rightInnerForm e (g * h) a b) hv hv).trans
      (rightInnerForm_right_invariant e g h v v)
  exact enorm_eq_iff_norm_eq.mpr hn

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module Bundle Manifold
open scoped Manifold ContDiff Bundle

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

variable (e : Basis ι ℝ L)

theorem riemannianEDist_mul_right_le (x y h : NilpotentLieBCHGroup L s hnil) :
    letI := basisChartedSpace (hnil := hnil) e
    letI := rightRiemannianBundle (hnil := hnil) e
    riemannianEDist 𝓘(ℝ, ι → ℝ) (x * h) (y * h) ≤ riemannianEDist 𝓘(ℝ, ι → ℝ) x y := by
  let := basisChartedSpace (hnil := hnil) e
  let := rightRiemannianBundle (hnil := hnil) e
  let := lieGroup_basis (hnil := hnil) e 1
  exact riemannianEDist_le_of_mfderiv_norm_le contMDiff_mul_right
    (fun z v => (enorm_mfderiv_mul_right e z h v).le) x y

theorem riemannianEDist_mul_right (x y h : NilpotentLieBCHGroup L s hnil) :
    letI := basisChartedSpace (hnil := hnil) e
    letI := rightRiemannianBundle (hnil := hnil) e
    riemannianEDist 𝓘(ℝ, ι → ℝ) (x * h) (y * h) = riemannianEDist 𝓘(ℝ, ι → ℝ) x y := by
  let := basisChartedSpace (hnil := hnil) e
  let := rightRiemannianBundle (hnil := hnil) e
  apply le_antisymm (riemannianEDist_mul_right_le e x y h)
  simpa only [mul_inv_cancel_right] using riemannianEDist_mul_right_le e (x * h) (y * h) h⁻¹

theorem rightMetricSpace_isometry_mul_right (h : NilpotentLieBCHGroup L s hnil) :
    letI := rightMetricSpace (hnil := hnil) e
    Isometry (fun x => x * h) := by
  let := basisChartedSpace (hnil := hnil) e
  let := rightRiemannianBundle (hnil := hnil) e
  let := rightMetricSpace (hnil := hnil) e
  intro x y
  exact riemannianEDist_mul_right e x y h

theorem rightMetricSpace_isIsometricSMul :
    letI := rightMetricSpace (hnil := hnil) e
    IsIsometricSMul (NilpotentLieBCHGroup L s hnil)ᵐᵒᵖ (NilpotentLieBCHGroup L s hnil) := by
  let := rightMetricSpace (hnil := hnil) e
  exact ⟨fun h => rightMetricSpace_isometry_mul_right e h.unop⟩

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3

open Module

noncomputable def basisCoordinateMap {ι κ L M : Type*} [Fintype ι] [Fintype κ]
    [AddCommGroup L] [Module ℝ L] [AddCommGroup M] [Module ℝ M]
    (e : Basis ι ℝ L) (f : Basis κ ℝ M) (φ : L →ₗ[ℝ] M) : (ι → ℝ) →L[ℝ] (κ → ℝ) :=
  LinearMap.toContinuousLinearMap
    (f.equivFun.toLinearMap.comp (φ.comp e.equivFun.symm.toLinearMap))

@[simp] theorem basisCoordinateMap_apply {ι κ L M : Type*} [Fintype ι] [Fintype κ]
    [AddCommGroup L] [Module ℝ L] [AddCommGroup M] [Module ℝ M]
    (e : Basis ι ℝ L) (f : Basis κ ℝ M) (φ : L →ₗ[ℝ] M) (x : ι → ℝ) :
    basisCoordinateMap e f φ x = f.equivFun (φ (e.equivFun.symm x)) := rfl

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L] [IsScalarTower ℚ ℝ L]
  [LieRing M] [LieAlgebra ℚ M] [LieAlgebra ℝ M] [IsScalarTower ℚ ℝ M]

def realLieHomToRat (φ : L →ₗ⁅ℝ⁆ M) : L →ₗ⁅ℚ⁆ M where
  toLinearMap := φ.toLinearMap.restrictScalars ℚ
  map_lie' {x y} := φ.map_lie x y

namespace NilpotentLieBCHGroup

variable {s t : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}
  {hM : LieModule.lowerCentralSeries ℚ M M t = ⊥}

noncomputable def mapReal (φ : L →ₗ⁅ℝ⁆ M) :
    NilpotentLieBCHGroup L s hnil →* NilpotentLieBCHGroup M t hM :=
  mapOfSteps (realLieHomToRat φ)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul ℝ M] [T2Space M]

open scoped Manifold ContDiff

variable (e : Basis ι ℝ L) (f : Basis κ ℝ M) (φ : L →ₗ⁅ℝ⁆ M)

theorem mapReal_basisHomeomorph (g : NilpotentLieBCHGroup L s hnil) :
    basisHomeomorph f (mapReal (hM := hM) φ g) =
      basisCoordinateMap e f φ.toLinearMap (basisHomeomorph e g) := by
  change f.equivFun (φ g.coord) = f.equivFun (φ (e.equivFun.symm (e.equivFun g.coord)))
  rw [LinearEquiv.symm_apply_apply]

theorem mapReal_basisHomeomorph_symm (x : ι → ℝ) :
    mapReal (hnil := hnil) (hM := hM) φ ((basisHomeomorph e).symm x) =
      (basisHomeomorph f).symm (basisCoordinateMap e f φ.toLinearMap x) := by
  apply (basisHomeomorph f).injective
  rw [mapReal_basisHomeomorph e f, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

theorem contMDiff_mapReal (n : ℕ∞ω) :
    letI := basisChartedSpace (hnil := hnil) e
    letI := basisChartedSpace (hnil := hM) f
    ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, κ → ℝ) n (mapReal (hnil := hnil) (hM := hM) φ) := by
  let := basisChartedSpace (hnil := hnil) e
  let := basisChartedSpace (hnil := hM) f
  apply ContMDiff.of_comp_isOpenEmbedding (basisHomeomorph f).isOpenEmbedding
  have hc := (basisCoordinateMap e f φ.toLinearMap).contDiff.contMDiff.comp
    (contMDiff_basisHomeomorph (hnil := hnil) e n)
  convert hc using 1; try rfl
  funext g
  exact mapReal_basisHomeomorph e f φ g

theorem mfderiv_mapReal_coordinates (g : NilpotentLieBCHGroup L s hnil) (v : ι → ℝ) :
    letI := basisChartedSpace (hnil := hnil) e
    letI := basisChartedSpace (hnil := hM) f
    mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, κ → ℝ) (mapReal (hnil := hnil) (hM := hM) φ) g v =
      basisCoordinateMap e f φ.toLinearMap v := by
  let := basisChartedSpace (hnil := hnil) e
  let := basisChartedSpace (hnil := hM) f
  have hm := (contMDiff_mapReal (hnil := hnil) (hM := hM) e f φ 1).mdifferentiableAt
    (x := g) one_ne_zero
  have heq : writtenInExtChartAt 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, κ → ℝ) g (mapReal (hM := hM) φ) =
      basisCoordinateMap e f φ.toLinearMap := by
    funext x
    simp only [writtenInExtChartAt, Function.comp_apply, basis_extChartAt_apply,
      basis_extChartAt_symm_apply, mapReal_basisHomeomorph e f, Homeomorph.apply_symm_apply]
  rw [hm.mfderiv_abuse, heq]
  simp only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ,
    ContinuousLinearMap.fderiv]
  rfl

theorem basisCoordinateMap_rightTranslate (g : NilpotentLieBCHGroup L s hnil) (x : ι → ℝ) :
    basisCoordinateMap e f φ.toLinearMap (rightTranslate e g x) =
      rightTranslate f (mapReal (hM := hM) φ g) (basisCoordinateMap e f φ.toLinearMap x) := by
  change basisCoordinateMap e f φ.toLinearMap
    (basisHomeomorph e ((basisHomeomorph e).symm x * g)) = _
  rw [← mapReal_basisHomeomorph e f φ, map_mul, mapReal_basisHomeomorph_symm e f φ]
  rfl

end NilpotentLieBCHGroup
end Erdos3

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module

variable {ι κ L M : Type*} [Fintype ι] [Fintype κ]
  [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [LieRing M] [LieAlgebra ℚ M] [LieAlgebra ℝ M]
  [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul ℝ M] [T2Space M]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}
  {hM : LieModule.lowerCentralSeries ℚ M M s = ⊥}

variable (e : Basis ι ℝ L) (f : Basis κ ℝ M)
  (φ : NilpotentLieBCHGroup L s hnil →* NilpotentLieBCHGroup M s hM)

noncomputable def homCoordinates (v : ι → ℝ) : κ → ℝ :=
  basisHomeomorph f (φ ((basisHomeomorph e).symm v))

theorem homCoordinates_apply (g : NilpotentLieBCHGroup L s hnil) :
    homCoordinates e f φ (basisHomeomorph e g) = basisHomeomorph f (φ g) := by
  simp only [homCoordinates, Homeomorph.symm_apply_apply]

theorem homCoordinates_rightTranslate (g : NilpotentLieBCHGroup L s hnil) (v : ι → ℝ) :
    homCoordinates e f φ (rightTranslate e g v) =
      rightTranslate f (φ g) (homCoordinates e f φ v) := by
  simp only [homCoordinates, rightTranslate, Homeomorph.symm_apply_apply, map_mul]

theorem homCoordinates_continuous (hφ : Continuous φ) : Continuous (homCoordinates e f φ) :=
  (basisHomeomorph f).continuous.comp (hφ.comp (basisHomeomorph e).symm.continuous)

@[simp] theorem homCoordinates_zero : homCoordinates e f φ 0 = 0 := by
  have he : (basisHomeomorph (hnil := hnil) e).symm 0 = 1 := by
    apply ext
    exact map_zero e.equivFun.symm
  simp only [homCoordinates, he, map_one]
  exact map_zero f.equivFun

theorem basisHomeomorph_pow (g : NilpotentLieBCHGroup L s hnil) (n : ℕ) :
    basisHomeomorph e (g ^ n) = n • basisHomeomorph e g := by
  change e.equivFun (g ^ n).coord = n • e.equivFun g.coord
  rw [coord_pow, map_nsmul]

theorem basisHomeomorph_zpow (g : NilpotentLieBCHGroup L s hnil) (n : ℤ) :
    basisHomeomorph e (g ^ n) = n • basisHomeomorph e g := by
  change e.equivFun (g ^ n).coord = n • e.equivFun g.coord
  rw [coord_zpow, map_zsmul]

theorem homCoordinates_nsmul (n : ℕ) (v : ι → ℝ) :
    homCoordinates e f φ (n • v) = n • homCoordinates e f φ v := by
  have he : (basisHomeomorph (hnil := hnil) e).symm (n • v) =
      ((basisHomeomorph e).symm v) ^ n := by
    apply (basisHomeomorph e).injective
    simp only [Homeomorph.apply_symm_apply, basisHomeomorph_pow]
  simp only [homCoordinates, he, map_pow, basisHomeomorph_pow]

theorem homCoordinates_zsmul (n : ℤ) (v : ι → ℝ) :
    homCoordinates e f φ (n • v) = n • homCoordinates e f φ v := by
  have he : (basisHomeomorph (hnil := hnil) e).symm (n • v) =
      ((basisHomeomorph e).symm v) ^ n := by
    apply (basisHomeomorph e).injective
    simp only [Homeomorph.apply_symm_apply, basisHomeomorph_zpow]
  simp only [homCoordinates, he, map_zpow, basisHomeomorph_zpow]

theorem homCoordinates_natCast_smul (n : ℕ) (v : ι → ℝ) :
    homCoordinates e f φ ((n : ℝ) • v) = (n : ℝ) • homCoordinates e f φ v := by
  simpa only [Nat.cast_smul_eq_nsmul] using homCoordinates_nsmul e f φ n v

theorem homCoordinates_intCast_smul (n : ℤ) (v : ι → ℝ) :
    homCoordinates e f φ ((n : ℝ) • v) = (n : ℝ) • homCoordinates e f φ v := by
  simpa only [Int.cast_smul_eq_zsmul] using homCoordinates_zsmul e f φ n v

theorem homCoordinates_ratCast_smul (q : ℚ) (v : ι → ℝ) :
    homCoordinates e f φ ((q : ℝ) • v) = (q : ℝ) • homCoordinates e f φ v := by
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hq : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
    rw [Rat.cast_def]
    field_simp
  apply smul_right_injective (κ → ℝ) hd
  dsimp only
  rw [← homCoordinates_natCast_smul, smul_smul, hq, homCoordinates_intCast_smul,
    smul_smul, hq]

theorem homCoordinates_smul (hφ : Continuous φ) (t : ℝ) (v : ι → ℝ) :
    homCoordinates e f φ (t • v) = t • homCoordinates e f φ v := by
  have heq : (fun t : ℝ => homCoordinates e f φ (t • v)) =
      fun t : ℝ => t • homCoordinates e f φ v :=
    (Rat.denseRange_cast : DenseRange ((↑) : ℚ → ℝ)).equalizer
      ((homCoordinates_continuous e f φ hφ).comp (continuous_id.smul continuous_const))
      (continuous_id.smul continuous_const)
      (funext fun q => homCoordinates_ratCast_smul e f φ q v)
  exact congrFun heq t

theorem homCoordinates_eq_fderiv (hφ : Continuous φ)
    (hd : DifferentiableAt ℝ (homCoordinates e f φ) 0) (v : ι → ℝ) :
    homCoordinates e f φ v = fderiv ℝ (homCoordinates e f φ) 0 v := by
  have hline : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hD : HasFDerivAt (homCoordinates e f φ) (fderiv ℝ (homCoordinates e f φ) 0)
      ((0 : ℝ) • v) := by simpa using hd.hasFDerivAt
  have hcomp := hD.comp_hasDerivAt (0 : ℝ) hline
  have heq : homCoordinates e f φ ∘ (fun t : ℝ => t • v) =
      fun t : ℝ => t • homCoordinates e f φ v :=
    funext fun t => homCoordinates_smul e f φ hφ t v
  rw [heq] at hcomp
  have hlin : HasDerivAt (fun t : ℝ => t • homCoordinates e f φ v)
      (homCoordinates e f φ v) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (homCoordinates e f φ v)
  exact hlin.unique hcomp

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped Manifold ContDiff

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

variable (e : Basis ι ℝ L) (a : NilpotentLieBCHGroup L s hnil)

include e in
theorem continuous_conjugation : Continuous ((MulAut.conj a).toMonoidHom) := by
  let : FiniteDimensional ℝ L := e.finiteDimensional_of_finite
  exact (continuous_const.mul continuous_id).mul continuous_const

theorem contDiff_conjugationCoordinates (n : ℕ∞ω) :
    ContDiff ℝ n (homCoordinates e e (MulAut.conj a).toMonoidHom) := by
  let := basisChartedSpace (hnil := hnil) e
  let := lieGroup_basis (hnil := hnil) e n
  exact ((contMDiff_basisHomeomorph e n).comp
    ((contMDiff_const.mul (contMDiff_basisHomeomorph_symm e n)).mul contMDiff_const)).contDiff

noncomputable def conjugationLinearMap : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  fderiv ℝ (homCoordinates e e (MulAut.conj a).toMonoidHom) 0

theorem homCoordinates_conjugation_eq :
    homCoordinates e e (MulAut.conj a).toMonoidHom = conjugationLinearMap e a := by
  funext v
  exact homCoordinates_eq_fderiv e e (MulAut.conj a).toMonoidHom (continuous_conjugation e a)
    ((contDiff_conjugationCoordinates e a 1).differentiable one_ne_zero).differentiableAt v

theorem conjugationLinearMap_coordinates (x : NilpotentLieBCHGroup L s hnil) :
    conjugationLinearMap e a (basisHomeomorph e x) = basisHomeomorph e (a * x * a⁻¹) := by
  rw [← homCoordinates_conjugation_eq, homCoordinates_apply]
  rfl

theorem conjugationLinearMap_basis [DecidableEq ι] (i k : ι) :
    conjugationLinearMap e a (Pi.single i 1) k =
      e.repr (a * (⟨e i⟩ : NilpotentLieBCHGroup L s hnil) * a⁻¹).coord k := by
  have he : basisHomeomorph (hnil := hnil) e ⟨e i⟩ = Pi.single i 1 := by
    funext j
    simpa only [basisHomeomorph_apply, Pi.single_apply, eq_comm] using e.equivFun_self i j
  rw [← he, conjugationLinearMap_coordinates]
  rfl

end Erdos3.NilpotentLieBCHGroup

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.MultilinearSlicePolynomial
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem squarefree_polynomial_expansion {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (P : MvPolynomial ι R)
    (hP : ∀ d ∈ P.support, SquarefreeExponent d) :
    P = ∑ S : Finset ι, MvPolynomial.monomial (SquarefreeIndex.ofFinset S).val
      (P.coeff (SquarefreeIndex.ofFinset S).val) := by
  apply MvPolynomial.ext
  intro d
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hd : SquarefreeExponent d
  · have he : (SquarefreeIndex.ofFinset d.support).val = d :=
      congrArg Subtype.val (SquarefreeIndex.ofFinset_support ⟨d,hd⟩)
    rw [Finset.sum_eq_single d.support]
    · simp [he]
    · intro S _ hS
      have hne : (SquarefreeIndex.ofFinset S).val ≠ d := by
        intro h
        apply hS
        have hs := congrArg Finsupp.support h
        rwa [SquarefreeIndex.support_ofFinset] at hs
      simp [hne]
    · simp
  · have hz : P.coeff d = 0 := by
      by_contra h
      exact hd (hP d (MvPolynomial.mem_support_iff.mpr h))
    rw [hz]
    symm
    apply Finset.sum_eq_zero
    intro S _
    have hne : (SquarefreeIndex.ofFinset S).val ≠ d := by
      intro h
      exact hd (h ▸ (SquarefreeIndex.ofFinset S).property)
    simp [hne]

theorem squarefree_polynomial_eval {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (P : MvPolynomial ι R)
    (hP : ∀ d ∈ P.support, SquarefreeExponent d) (x : ι → R) :
    MvPolynomial.eval x P = ∑ S : Finset ι, P.coeff (SquarefreeIndex.ofFinset S).val *
      ∏ i, if i ∈ S then x i else 1 := by
  conv_lhs => rw [squarefree_polynomial_expansion P hP]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [MvPolynomial.eval_monomial]
  congr 1
  rw [Finsupp.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  rw [SquarefreeIndex.ofFinset_apply]
  split_ifs <;> simp

theorem multiaffinePolynomial_eval {R : Type*} [CommRing R] {n : ℕ}
    (P : MvPolynomial (Fin n) R) (hP : ∀ i, P.degreeOf i ≤ 1) (x : Fin n → R) :
    MvPolynomial.eval x P =
      multiaffineExpansion (fun S => P.coeff (SquarefreeIndex.ofFinset S).val) x := by
  exact squarefree_polynomial_eval P
    (fun d hd i => (MvPolynomial.le_degreeOf_of_mem_support i hd).trans (hP i)) x

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

noncomputable def subsetPolynomial {I R : Type*} [Fintype I] [CommRing R]
    (c : Finset I → R) : MvPolynomial I R :=
  ∑ S, MvPolynomial.monomial (SquarefreeIndex.ofFinset S).val (c S)

theorem subsetPolynomial_coefficient {I R : Type*} [Fintype I] [CommRing R]
    (c : Finset I → R) (S : Finset I) :
    (subsetPolynomial c).coeff (SquarefreeIndex.ofFinset S).val = c S := by
  simp only [subsetPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single S]
  · simp
  · intro T _ hT
    have hne : (SquarefreeIndex.ofFinset T).val ≠ (SquarefreeIndex.ofFinset S).val := by
      intro h
      apply hT
      simpa only [SquarefreeIndex.support_ofFinset] using congrArg Finsupp.support h
    simp [hne]
  · simp

theorem subsetPolynomial_degree {I R : Type*} [Fintype I] [CommRing R]
    (c : Finset I → R) (i : I) : (subsetPolynomial c).degreeOf i ≤ 1 := by
  unfold subsetPolynomial
  apply (MvPolynomial.degreeOf_sum_le i Finset.univ _).trans
  apply Finset.sup_le
  intro S _
  by_cases hc : c S = 0
  · simp [hc]
  · rw [MvPolynomial.degreeOf_monomial_eq _ _ hc]
    exact (SquarefreeIndex.ofFinset S).property i

theorem subsetPolynomial_eval {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
    (c : Finset I → R) (x : I → R) :
    MvPolynomial.eval x (subsetPolynomial c) = ∑ S, c S * ∏ i ∈ S, x i := by
  rw [subsetPolynomial, map_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [MvPolynomial.eval_monomial]
  congr 1
  rw [Finsupp.prod_pow]
  have he : (fun i => x i ^ (SquarefreeIndex.ofFinset S).val i) =
      (fun i => if i ∈ S then x i else 1) := by
    funext i
    rw [SquarefreeIndex.ofFinset_apply]
    split_ifs <;> simp
  rw [he, Finset.prod_ite_mem_eq]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

noncomputable def multilinearSlicePolynomial {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {n : ℕ}
    (F : MultilinearMap (RingHom.id R) (fun _ : Fin n => M) R) (b w : Fin n → M) :
    MvPolynomial (Fin n) R := subsetPolynomial (fun S => F (S.piecewise w b))

theorem multilinearSlicePolynomial_eval {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {n : ℕ}
    (F : MultilinearMap (RingHom.id R) (fun _ : Fin n => M) R) (b w : Fin n → M) (x : Fin n → R) :
    MvPolynomial.eval x (multilinearSlicePolynomial F b w) =
      F (fun i => b i + x i • w i) := by
  rw [multilinearSlicePolynomial, subsetPolynomial_eval]
  exact (multilinear_affine_expansion F b w x).symm

theorem multilinearSlicePolynomial_degree {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {n : ℕ}
    (F : MultilinearMap (RingHom.id R) (fun _ : Fin n => M) R) (b w : Fin n → M) (i : Fin n) :
    (multilinearSlicePolynomial F b w).degreeOf i ≤ 1 := subsetPolynomial_degree _ _

theorem multilinearSlicePolynomial_top {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {n : ℕ}
    (F : MultilinearMap (RingHom.id R) (fun _ : Fin n => M) R) (b w : Fin n → M) :
    (multilinearSlicePolynomial F b w).coeff
      (SquarefreeIndex.ofFinset (Finset.univ : Finset (Fin n))).val = F w := by
  rw [multilinearSlicePolynomial, subsetPolynomial_coefficient, Finset.piecewise_univ]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.DualIdealSteps
noncomputable section
namespace OAI


namespace Erdos3

open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

theorem dualConstant_infinitesimal_lie (x y : L) :
    ⁅dualConstantLie x, dualInfinitesimal y⁆ = dualInfinitesimal ⁅x, y⁆ := by
  change ⁅(1 : DualNumber ℚ) ⊗ₜ[ℚ] x, DualNumber.eps ⊗ₜ[ℚ] y⁆ = _
  rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul]
  rfl

theorem dualInfinitesimal_constant_lie (x y : L) :
    ⁅dualInfinitesimal x, dualConstantLie y⁆ = dualInfinitesimal ⁅x, y⁆ := by
  change ⁅DualNumber.eps ⊗ₜ[ℚ] x, (1 : DualNumber ℚ) ⊗ₜ[ℚ] y⁆ = _
  rw [LieAlgebra.ExtendScalars.bracket_tmul, mul_one]
  rfl

theorem dualTangentLinear_lie (x y : DualLieAlgebra L) :
    dualTangentLinear ⁅x, y⁆ =
      ⁅dualBaseLinear x, dualTangentLinear y⁆ + ⁅dualTangentLinear x, dualBaseLinear y⁆ := by
  have he := congrArg₂ (fun a b : DualLieAlgebra L => ⁅a, b⁆)
    (dualLie_decomposition x) (dualLie_decomposition y)
  calc
    _ = dualTangentLinear ⁅dualConstantLie (dualBaseLinear x) + dualInfinitesimal (dualTangentLinear x),
      dualConstantLie (dualBaseLinear y) + dualInfinitesimal (dualTangentLinear y)⁆ :=
      congrArg dualTangentLinear he
    _ = _ := by
      rw [LieRing.add_lie (dualConstantLie (dualBaseLinear x)) (dualInfinitesimal (dualTangentLinear x))
        (dualConstantLie (dualBaseLinear y) + dualInfinitesimal (dualTangentLinear y))]
      rw [LieRing.lie_add (dualConstantLie (dualBaseLinear x)) (dualConstantLie (dualBaseLinear y))
        (dualInfinitesimal (dualTangentLinear y))]
      rw [LieRing.lie_add (dualInfinitesimal (dualTangentLinear x)) (dualConstantLie (dualBaseLinear y))
        (dualInfinitesimal (dualTangentLinear y))]
      rw [dualConstant_infinitesimal_lie, dualInfinitesimal_constant_lie, dualInfinitesimal_lie,
        ← dualConstantLie.map_lie]
      simp only [map_add, dualTangentLinear_constant, dualTangentLinear_infinitesimal,
        zero_add, add_zero]

noncomputable def dualIdealSubalgebra (I : LieIdeal ℚ L) : LieSubalgebra ℚ (DualLieAlgebra L) :=
  { I.toSubmodule.comap dualTangentLinear with
    lie_mem' := by
      intro x y hx hy
      change dualTangentLinear ⁅x, y⁆ ∈ I
      rw [dualTangentLinear_lie]
      exact I.add_mem (I.lie_mem hy) (lie_mem_left ℚ L I _ _ hx) }

@[simp] theorem mem_dualIdealSubalgebra (I : LieIdeal ℚ L) (x : DualLieAlgebra L) :
    x ∈ dualIdealSubalgebra I ↔ dualTangentLinear x ∈ I := Iff.rfl

noncomputable def dualIdealRealization (I J : LieIdeal ℚ L)
    (hIJ : ∀ x ∈ I, ∀ y ∈ I, ⁅x, y⁆ ∈ J) : dualIdealSubalgebra I →ₗ⁅ℚ⁆ L ⧸ J :=
  { toLinearMap := (lieQuotientMap J).toLinearMap.comp
      ((dualBaseLinear + dualTangentLinear).comp (dualIdealSubalgebra I).incl.toLinearMap)
    map_lie' := by
      intro x y
      change lieQuotientMap J (dualBaseLinear ⁅x.val, y.val⁆ + dualTangentLinear ⁅x.val, y.val⁆) =
        ⁅lieQuotientMap J (dualBaseLinear x.val + dualTangentLinear x.val),
          lieQuotientMap J (dualBaseLinear y.val + dualTangentLinear y.val)⁆
      rw [← (lieQuotientMap J).map_lie]
      rw [← sub_eq_zero, ← map_sub]
      apply (lieQuotientMap_eq_zero J _).mpr
      rw [dualBaseLinear_lie, dualTangentLinear_lie, LieRing.add_lie, LieRing.lie_add,
        LieRing.lie_add]
      have he : ⁅dualBaseLinear x.val, dualBaseLinear y.val⁆ +
          (⁅dualBaseLinear x.val, dualTangentLinear y.val⁆ +
            ⁅dualTangentLinear x.val, dualBaseLinear y.val⁆) -
          (⁅dualBaseLinear x.val, dualBaseLinear y.val⁆ +
            ⁅dualBaseLinear x.val, dualTangentLinear y.val⁆ +
              (⁅dualTangentLinear x.val, dualBaseLinear y.val⁆ +
                ⁅dualTangentLinear x.val, dualTangentLinear y.val⁆)) =
          -⁅dualTangentLinear x.val, dualTangentLinear y.val⁆ := by abel
      rw [he]
      exact J.neg_mem (hIJ _ x.property _ y.property) }

@[simp] theorem dualIdealRealization_apply (I J : LieIdeal ℚ L)
    (hIJ : ∀ x ∈ I, ∀ y ∈ I, ⁅x, y⁆ ∈ J) (x : dualIdealSubalgebra I) :
    dualIdealRealization I J hIJ x =
      lieQuotientMap J (dualBaseLinear x.val + dualTangentLinear x.val) := rfl

noncomputable def dualQuotientEvaluate (J : LieIdeal ℚ L) : DualLieAlgebra L →ₗ[ℚ] L ⧸ J :=
  (lieQuotientMap J).toLinearMap.comp (dualBaseLinear + dualTangentLinear)

@[simp] theorem dualQuotientEvaluate_apply (J : LieIdeal ℚ L) (x : DualLieAlgebra L) :
    dualQuotientEvaluate J x = lieQuotientMap J (dualBaseLinear x + dualTangentLinear x) := rfl

@[simp] theorem dualQuotientEvaluate_constant (J : LieIdeal ℚ L) (x : L) :
    dualQuotientEvaluate J (dualConstantLie x) = lieQuotientMap J x := by
  rw [dualQuotientEvaluate_apply, dualBaseLinear_constant, dualTangentLinear_constant, add_zero]

@[simp] theorem dualQuotientEvaluate_infinitesimal (J : LieIdeal ℚ L) (x : L) :
    dualQuotientEvaluate J (dualInfinitesimal x) = lieQuotientMap J x := by
  rw [dualQuotientEvaluate_apply, dualBaseLinear_infinitesimal, dualTangentLinear_infinitesimal, zero_add]

theorem dualQuotientEvaluate_lieBCH (I J : LieIdeal ℚ L)
    (hIJ : ∀ x ∈ I, ∀ y ∈ I, ⁅x, y⁆ ∈ J) (s : ℕ) {x y : DualLieAlgebra L}
    (hx : x ∈ dualIdealSubalgebra I) (hy : y ∈ dualIdealSubalgebra I) :
    dualQuotientEvaluate J (lieBCH s x y) =
      lieBCH s (dualQuotientEvaluate J x) (dualQuotientEvaluate J y) := by
  let a : dualIdealSubalgebra I := ⟨x, hx⟩
  let b : dualIdealSubalgebra I := ⟨y, hy⟩
  calc
    _ = dualQuotientEvaluate J ((dualIdealSubalgebra I).incl (lieBCH s a b)) :=
      congrArg (dualQuotientEvaluate J) (map_lieBCH (dualIdealSubalgebra I).incl s a b).symm
    _ = _ := map_lieBCH (dualIdealRealization I J hIJ) s a b

end Erdos3


namespace Erdos3.NilpotentLieBCHGroup

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem dualAdjoint_conjugation_mod (I J : LieIdeal ℚ L)
    (hIJ : ∀ a ∈ I, ∀ b ∈ I, ⁅a, b⁆ ∈ J)
    (g : NilpotentLieBCHGroup L s hnil) (x : L) (hx : x ∈ I) :
    lieQuotientMap J (dualAdjoint g x) =
      lieQuotientMap J (g * (⟨x⟩ : NilpotentLieBCHGroup L s hnil) * g⁻¹).coord := by
  have hc : dualConstantLie g.coord ∈ dualIdealSubalgebra I := by
    change dualTangentLinear (dualConstantLie g.coord) ∈ I
    rw [dualTangentLinear_constant]
    exact I.zero_mem
  have ht : dualInfinitesimal x ∈ dualIdealSubalgebra I := by
    change dualTangentLinear (dualInfinitesimal x) ∈ I
    rwa [dualTangentLinear_infinitesimal]
  calc
    _ = dualQuotientEvaluate J
        (dualConstantHom g * dualTangentElement x * (dualConstantHom g)⁻¹).coord := by
      rw [dualAdjoint_spec]
      exact (dualQuotientEvaluate_infinitesimal J _).symm
    _ = _ := by
      change dualQuotientEvaluate J
        (lieBCH s (lieBCH s (dualConstantLie g.coord) (dualInfinitesimal x))
          (-dualConstantLie g.coord)) =
        lieQuotientMap J (lieBCH s (lieBCH s g.coord x) (-g.coord))
      rw [dualQuotientEvaluate_lieBCH I J hIJ s
        (lieBCH_mem (dualIdealSubalgebra I) s hc ht) ((dualIdealSubalgebra I).neg_mem hc),
        dualQuotientEvaluate_lieBCH I J hIJ s hc ht,
        map_neg, dualQuotientEvaluate_constant, dualQuotientEvaluate_infinitesimal,
        map_lieBCH, map_lieBCH, map_neg]

theorem dualAdjoint_eq_conjugation_of_abelian_ideal (I : LieIdeal ℚ L)
    (hI : ∀ a ∈ I, ∀ b ∈ I, ⁅a, b⁆ = 0)
    (g : NilpotentLieBCHGroup L s hnil) (x : L) (hx : x ∈ I) :
    dualAdjoint g x = (g * (⟨x⟩ : NilpotentLieBCHGroup L s hnil) * g⁻¹).coord := by
  have he := dualAdjoint_conjugation_mod I ⊥
    (fun a ha b hb => (Submodule.mem_bot ℚ).mpr (hI a ha b hb)) g x hx
  have hz : lieQuotientMap (⊥ : LieIdeal ℚ L)
      (dualAdjoint g x - (g * (⟨x⟩ : NilpotentLieBCHGroup L s hnil) * g⁻¹).coord) = 0 := by
    rw [map_sub, he, sub_self]
  exact sub_eq_zero.mp ((Submodule.mem_bot ℚ).mp ((lieQuotientMap_eq_zero _ _).mp hz))

end Erdos3.NilpotentLieBCHGroup


namespace Erdos3

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

noncomputable def dualCoordinates : DualLieAlgebra L ≃ₗ[ℚ] L × L where
  toLinearMap := dualBaseLinear.prod dualTangentLinear
  invFun x := dualConstantLie x.1 + dualInfinitesimal x.2
  left_inv x := (dualLie_decomposition x).symm
  right_inv x := by ext <;> simp

@[simp] theorem dualCoordinates_apply (x : DualLieAlgebra L) :
    dualCoordinates x = (dualBaseLinear x, dualTangentLinear x) := rfl

@[simp] theorem dualCoordinates_symm_apply (x : L × L) :
    dualCoordinates.symm x = dualConstantLie x.1 + dualInfinitesimal x.2 := rfl

end Erdos3


namespace Erdos3

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

noncomputable def dualFirstOrderIdeal (I J : LieIdeal ℚ L)
    (hIJ : ∀ x ∈ I, ∀ y ∈ I, ⁅x, y⁆ ∈ J) : LieIdeal ℚ (dualIdealSubalgebra I) :=
  { (I.toSubmodule.comap (dualBaseLinear.comp (dualIdealSubalgebra I).incl.toLinearMap)) ⊓
      (J.toSubmodule.comap (dualTangentLinear.comp (dualIdealSubalgebra I).incl.toLinearMap)) with
    lie_mem := by
      intro x y hy
      change dualBaseLinear ⁅x.val, y.val⁆ ∈ I ∧ dualTangentLinear ⁅x.val, y.val⁆ ∈ J
      rw [dualBaseLinear_lie, dualTangentLinear_lie]
      exact ⟨I.lie_mem hy.1, J.add_mem (J.lie_mem hy.2) (hIJ _ x.property _ hy.1)⟩ }

def DualFirstOrderCongruent (I J : LieIdeal ℚ L) (x y : DualLieAlgebra L) : Prop :=
  dualBaseLinear (x - y) ∈ I ∧ dualTangentLinear (x - y) ∈ J

theorem dualFirstOrderCongruent_lieBCH (I J : LieIdeal ℚ L)
    (hIJ : ∀ x ∈ I, ∀ y ∈ I, ⁅x, y⁆ ∈ J) (s : ℕ)
    {a b c d : DualLieAlgebra L}
    (ha : a ∈ dualIdealSubalgebra I) (hb : b ∈ dualIdealSubalgebra I)
    (hc : c ∈ dualIdealSubalgebra I) (hd : d ∈ dualIdealSubalgebra I)
    (hac : DualFirstOrderCongruent I J a c) (hbd : DualFirstOrderCongruent I J b d) :
    DualFirstOrderCongruent I J (lieBCH s a b) (lieBCH s c d) := by
  let K := dualFirstOrderIdeal I J hIJ
  let a' : dualIdealSubalgebra I := ⟨a, ha⟩
  let b' : dualIdealSubalgebra I := ⟨b, hb⟩
  let c' : dualIdealSubalgebra I := ⟨c, hc⟩
  let d' : dualIdealSubalgebra I := ⟨d, hd⟩
  have heac : lieQuotientMap K a' = lieQuotientMap K c' := by
    rw [← sub_eq_zero, ← map_sub]
    exact (lieQuotientMap_eq_zero K _).mpr hac
  have hebd : lieQuotientMap K b' = lieQuotientMap K d' := by
    rw [← sub_eq_zero, ← map_sub]
    exact (lieQuotientMap_eq_zero K _).mpr hbd
  have he : lieBCH s a' b' - lieBCH s c' d' ∈ K := by
    apply (lieQuotientMap_eq_zero K _).mp
    rw [map_sub, map_lieBCH, map_lieBCH, heac, hebd, sub_self]
  have hv : (lieBCH s a' b' - lieBCH s c' d').val = lieBCH s a b - lieBCH s c d := by
    change (dualIdealSubalgebra I).incl (lieBCH s a' b' - lieBCH s c' d') = _
    rw [map_sub, map_lieBCH, map_lieBCH]
    rfl
  change dualBaseLinear (lieBCH s a' b' - lieBCH s c' d').val ∈ I ∧
    dualTangentLinear (lieBCH s a' b' - lieBCH s c' d').val ∈ J at he
  rw [hv] at he
  exact he

theorem dualFirstOrderCongruent_constant (I J : LieIdeal ℚ L) {x y : L}
    (hxy : x - y ∈ I) : DualFirstOrderCongruent I J (dualConstantLie x) (dualConstantLie y) := by
  constructor
  · simpa only [map_sub, dualBaseLinear_constant] using hxy
  · simp only [map_sub, dualTangentLinear_constant, sub_self]
    exact J.zero_mem

theorem dualFirstOrderCongruent_infinitesimal (I J : LieIdeal ℚ L) {x y : L}
    (hxy : x - y ∈ J) : DualFirstOrderCongruent I J (dualInfinitesimal x) (dualInfinitesimal y) := by
  constructor
  · simp only [map_sub, dualBaseLinear_infinitesimal, sub_self]
    exact I.zero_mem
  · simpa only [map_sub, dualTangentLinear_infinitesimal] using hxy

namespace NilpotentLieBCHGroup

variable {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem dualLogDerivative_sub_mem (I J : LieIdeal ℚ L)
    (hIJ : ∀ x ∈ I, ∀ y ∈ I, ⁅x, y⁆ ∈ J) (z z' : DualGroup hnil)
    (hz : dualTangentLinear z.coord ∈ I) (hz' : dualTangentLinear z'.coord ∈ I)
    (he : DualFirstOrderCongruent I J z.coord z'.coord) :
    dualLogDerivative z - dualLogDerivative z' ∈ J := by
  have hbase : -dualBaseLinear z.coord - -dualBaseLinear z'.coord ∈ I := by
    have hh := I.neg_mem he.1
    rw [map_sub, neg_sub] at hh
    rw [neg_sub_neg]
    exact hh
  have hconst := dualFirstOrderCongruent_constant I J hbase
  rw [map_neg, map_neg] at hconst
  have hc (x : L) : -dualConstantLie x ∈ dualIdealSubalgebra I := by
    change dualTangentLinear (-dualConstantLie x) ∈ I
    rw [map_neg, dualTangentLinear_constant, neg_zero]
    exact I.zero_mem
  have hh := dualFirstOrderCongruent_lieBCH I J hIJ s hz (hc _) hz' (hc _) he hconst
  have ht := hh.2
  rw [map_sub] at ht
  exact ht

theorem dualAdjoint_sub_mem (I J : LieIdeal ℚ L)
    (hIJ : ∀ x ∈ I, ∀ y ∈ I, ⁅x, y⁆ ∈ J)
    (g g' : NilpotentLieBCHGroup L s hnil) (x x' : L)
    (hx : x ∈ I) (hx' : x' ∈ I) (hg : g.coord - g'.coord ∈ I) (hxx' : x - x' ∈ J) :
    dualAdjoint g x - dualAdjoint g' x' ∈ J := by
  have hc (a : L) : dualConstantLie a ∈ dualIdealSubalgebra I := by
    change dualTangentLinear (dualConstantLie a) ∈ I
    rw [dualTangentLinear_constant]
    exact I.zero_mem
  have ht : dualInfinitesimal x ∈ dualIdealSubalgebra I := by
    change dualTangentLinear (dualInfinitesimal x) ∈ I
    rwa [dualTangentLinear_infinitesimal]
  have ht' : dualInfinitesimal x' ∈ dualIdealSubalgebra I := by
    change dualTangentLinear (dualInfinitesimal x') ∈ I
    rwa [dualTangentLinear_infinitesimal]
  have hcc := dualFirstOrderCongruent_constant I J hg
  have htt := dualFirstOrderCongruent_infinitesimal I J hxx'
  have hp := dualFirstOrderCongruent_lieBCH I J hIJ s (hc _) ht (hc _) ht' hcc htt
  have hneg : -g.coord - -g'.coord ∈ I := by
    rw [neg_sub_neg]
    have hh := I.neg_mem hg
    rwa [neg_sub] at hh
  have hcc' := dualFirstOrderCongruent_constant I J hneg
  rw [map_neg, map_neg] at hcc'
  have hh := dualFirstOrderCongruent_lieBCH I J hIJ s
    (lieBCH_mem (dualIdealSubalgebra I) s (hc _) ht) ((dualIdealSubalgebra I).neg_mem (hc _))
    (lieBCH_mem (dualIdealSubalgebra I) s (hc _) ht') ((dualIdealSubalgebra I).neg_mem (hc _)) hp hcc'
  have he := hh.2
  rw [map_sub] at he
  exact he

end NilpotentLieBCHGroup
end Erdos3


namespace Erdos3

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]

theorem dual_ext {x y : DualLieAlgebra M}
    (hb : dualBaseLinear x = dualBaseLinear y) (ht : dualTangentLinear x = dualTangentLinear y) : x = y := by
  calc
    x = dualConstantLie (dualBaseLinear x) + dualInfinitesimal (dualTangentLinear x) := dualLie_decomposition x
    _ = dualConstantLie (dualBaseLinear y) + dualInfinitesimal (dualTangentLinear y) := by rw [hb, ht]
    _ = y := (dualLie_decomposition y).symm

noncomputable def dualLinearLift (B : L →ₗ⁅ℚ⁆ M) (T : L →ₗ[ℚ] M) :
    DualLieAlgebra L →ₗ[ℚ] DualLieAlgebra M :=
  dualConstantLie.toLinearMap.comp (B.toLinearMap.comp dualBaseLinear) +
    dualInfinitesimal.comp (T.comp dualTangentLinear)

@[simp] theorem dualLinearLift_apply (B : L →ₗ⁅ℚ⁆ M) (T : L →ₗ[ℚ] M) (x : DualLieAlgebra L) :
    dualLinearLift B T x = dualConstantLie (B (dualBaseLinear x)) +
      dualInfinitesimal (T (dualTangentLinear x)) := rfl

@[simp] theorem dualLinearLift_base (B : L →ₗ⁅ℚ⁆ M) (T : L →ₗ[ℚ] M) (x : DualLieAlgebra L) :
    dualBaseLinear (dualLinearLift B T x) = B (dualBaseLinear x) := by
  rw [dualLinearLift_apply, map_add, dualBaseLinear_constant, dualBaseLinear_infinitesimal, add_zero]

@[simp] theorem dualLinearLift_tangent (B : L →ₗ⁅ℚ⁆ M) (T : L →ₗ[ℚ] M) (x : DualLieAlgebra L) :
    dualTangentLinear (dualLinearLift B T x) = T (dualTangentLinear x) := by
  rw [dualLinearLift_apply, map_add, dualTangentLinear_constant, dualTangentLinear_infinitesimal, zero_add]

@[simp] theorem dualLinearLift_constant (B : L →ₗ⁅ℚ⁆ M) (T : L →ₗ[ℚ] M) (x : L) :
    dualLinearLift B T (dualConstantLie x) = dualConstantLie (B x) := by
  rw [dualLinearLift_apply, dualBaseLinear_constant, dualTangentLinear_constant, map_zero,
    map_zero, add_zero]

@[simp] theorem dualLinearLift_infinitesimal (B : L →ₗ⁅ℚ⁆ M) (T : L →ₗ[ℚ] M) (x : L) :
    dualLinearLift B T (dualInfinitesimal x) = dualInfinitesimal (T x) := by
  rw [dualLinearLift_apply, dualBaseLinear_infinitesimal, dualTangentLinear_infinitesimal, map_zero,
    map_zero, zero_add]

variable (I : LieIdeal ℚ L) (B : L →ₗ⁅ℚ⁆ M) (T : L →ₗ[ℚ] M)
  (hT : ∀ x y, y ∈ I → T ⁅x, y⁆ = ⁅B x, T y⁆)

include hT in
theorem dualIdealMorphism_left {x y : L} (hx : x ∈ I) : T ⁅x, y⁆ = ⁅T x, B y⁆ := by
  calc
    T ⁅x, y⁆ = T (-⁅y, x⁆) := congrArg T (lie_skew x y).symm
    _ = -⁅B y, T x⁆ := by rw [map_neg, hT y x hx]
    _ = ⁅T x, B y⁆ := lie_skew _ _

noncomputable def dualIdealMorphism : dualIdealSubalgebra I →ₗ⁅ℚ⁆ DualLieAlgebra M :=
  { toLinearMap := (dualLinearLift B T).comp (dualIdealSubalgebra I).incl.toLinearMap
    map_lie' := by
      intro x y
      apply dual_ext
      · change dualBaseLinear (dualLinearLift B T ⁅x.val, y.val⁆) =
          dualBaseLinear ⁅dualLinearLift B T x.val, dualLinearLift B T y.val⁆
        rw [dualLinearLift_base, dualBaseLinear_lie, dualBaseLinear_lie,
          dualLinearLift_base, dualLinearLift_base, B.map_lie]
      · change dualTangentLinear (dualLinearLift B T ⁅x.val, y.val⁆) =
          dualTangentLinear ⁅dualLinearLift B T x.val, dualLinearLift B T y.val⁆
        rw [dualLinearLift_tangent, dualTangentLinear_lie, dualTangentLinear_lie,
          dualLinearLift_base, dualLinearLift_base, dualLinearLift_tangent, dualLinearLift_tangent,
          map_add, hT _ _ y.property, dualIdealMorphism_left I B T hT x.property] }

include hT in
theorem dualLinearLift_lieBCH (s : ℕ) {x y : DualLieAlgebra L}
    (hx : x ∈ dualIdealSubalgebra I) (hy : y ∈ dualIdealSubalgebra I) :
    dualLinearLift B T (lieBCH s x y) = lieBCH s (dualLinearLift B T x) (dualLinearLift B T y) := by
  let a : dualIdealSubalgebra I := ⟨x, hx⟩
  let b : dualIdealSubalgebra I := ⟨y, hy⟩
  calc
    _ = dualLinearLift B T ((dualIdealSubalgebra I).incl (lieBCH s a b)) :=
      congrArg (dualLinearLift B T) (map_lieBCH (dualIdealSubalgebra I).incl s a b).symm
    _ = _ := map_lieBCH (dualIdealMorphism I B T hT) s a b

end Erdos3


namespace Erdos3

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]

noncomputable instance dualRealModule : Module ℝ (DualLieAlgebra L) :=
  (dualCoordinates (L := L)).toAddEquiv.module ℝ

noncomputable def dualRealCoordinates : DualLieAlgebra L ≃ₗ[ℝ] L × L :=
  (dualCoordinates (L := L)).toAddEquiv.linearEquiv ℝ

@[simp] theorem dualRealCoordinates_apply (x : DualLieAlgebra L) :
    dualRealCoordinates x = (dualBaseLinear x, dualTangentLinear x) := rfl

@[simp] theorem dualRealCoordinates_symm_apply (x : L × L) :
    dualRealCoordinates.symm x = dualConstantLie x.1 + dualInfinitesimal x.2 := rfl

@[simp] theorem dualBaseLinear_smul_real (r : ℝ) (x : DualLieAlgebra L) :
    dualBaseLinear (r • x) = r • dualBaseLinear x :=
  congrArg Prod.fst (dualRealCoordinates.map_smul r x)

@[simp] theorem dualTangentLinear_smul_real (r : ℝ) (x : DualLieAlgebra L) :
    dualTangentLinear (r • x) = r • dualTangentLinear x :=
  congrArg Prod.snd (dualRealCoordinates.map_smul r x)

instance dualRealScalarTower [IsScalarTower ℚ ℝ L] : IsScalarTower ℚ ℝ (DualLieAlgebra L) where
  smul_assoc q r x := by
    apply dualCoordinates.injective
    ext <;> simp [smul_assoc]

noncomputable instance dualRealLieAlgebra : LieAlgebra ℝ (DualLieAlgebra L) where
  lie_smul r x y := by
    apply dualCoordinates.injective
    ext
    · simp only [dualCoordinates_apply, dualBaseLinear_lie, dualBaseLinear_smul_real, lie_smul]
    · simp only [dualCoordinates_apply, dualTangentLinear_lie, dualTangentLinear_smul_real,
        dualBaseLinear_smul_real, lie_smul, smul_add]

end Erdos3


namespace Erdos3.NilpotentLieBCHGroup

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s : ℕ} {hL : LieModule.lowerCentralSeries ℚ L L s = ⊥}
  (hM : LieModule.lowerCentralSeries ℚ M M s = ⊥)
  (I : LieIdeal ℚ L) (B : L →ₗ⁅ℚ⁆ M) (T : L →ₗ[ℚ] M)
  (hT : ∀ x y, y ∈ I → T ⁅x, y⁆ = ⁅B x, T y⁆)

theorem map_coord (f : L →ₗ⁅ℚ⁆ M) (g : NilpotentLieBCHGroup L s hL) :
    (map (hM := hM) f g).coord = f g.coord := rfl

include hT in
theorem dualLinearLift_logDerivative (z : DualGroup hL)
    (hz : dualTangentLinear z.coord ∈ I) :
    T (dualLogDerivative z) =
      dualLogDerivative (hnil := hM) (⟨dualLinearLift B T z.coord⟩ : DualGroup hM) := by
  have hc : -dualConstantLie (dualBaseLinear z.coord) ∈ dualIdealSubalgebra I := by
    change dualTangentLinear (-dualConstantLie (dualBaseLinear z.coord)) ∈ I
    rw [map_neg, dualTangentLinear_constant, neg_zero]
    exact I.zero_mem
  have hh := dualLinearLift_lieBCH I B T hT s hz hc
  have ht := congrArg dualTangentLinear hh
  rw [dualLinearLift_tangent, map_neg, dualLinearLift_constant] at ht
  change T (dualLogDerivative z) =
    dualTangentLinear (lieBCH s (dualLinearLift B T z.coord)
      (-dualConstantLie (dualBaseLinear (dualLinearLift B T z.coord))))
  rw [dualLinearLift_base]
  exact ht

include hT in
theorem dualLinearLift_adjoint (g : NilpotentLieBCHGroup L s hL) (x : L) (hx : x ∈ I) :
    T (dualAdjoint g x) = dualAdjoint (map (hM := hM) B g) (T x) := by
  have hc : dualConstantLie g.coord ∈ dualIdealSubalgebra I := by
    change dualTangentLinear (dualConstantLie g.coord) ∈ I
    rw [dualTangentLinear_constant]
    exact I.zero_mem
  have ht : dualInfinitesimal x ∈ dualIdealSubalgebra I := by
    change dualTangentLinear (dualInfinitesimal x) ∈ I
    rwa [dualTangentLinear_infinitesimal]
  have hh := dualLinearLift_lieBCH I B T hT s
    (lieBCH_mem (dualIdealSubalgebra I) s hc ht) ((dualIdealSubalgebra I).neg_mem hc)
  rw [dualLinearLift_lieBCH I B T hT s hc ht, dualLinearLift_constant,
    dualLinearLift_infinitesimal, map_neg, dualLinearLift_constant] at hh
  have he := congrArg dualTangentLinear hh
  rw [dualLinearLift_tangent] at he
  exact he

include hT in
theorem dualLinearLift_logDerivative_eq (z : DualGroup hL)
    (hz : dualTangentLinear z.coord ∈ I) (z' : DualGroup hM)
    (he : dualLinearLift B T z.coord = z'.coord) :
    T (dualLogDerivative z) = dualLogDerivative (hnil := hM) z' := by
  have hg : (⟨dualLinearLift B T z.coord⟩ : DualGroup hM) = z' := NilpotentLieBCHGroup.ext he
  exact (dualLinearLift_logDerivative hM I B T hT z hz).trans
    (congrArg (dualLogDerivative (hnil := hM)) hg)

include hT in
theorem dualLinearLift_adjoint_eq (g : NilpotentLieBCHGroup L s hL) (x : L) (hx : x ∈ I)
    (g' : NilpotentLieBCHGroup M s hM) (x' : M)
    (hg : B g.coord = g'.coord) (hxx' : T x = x') :
    T (dualAdjoint g x) = dualAdjoint g' x' := by
  have hmap : map (hM := hM) B g = g' := NilpotentLieBCHGroup.ext hg
  have he := dualLinearLift_adjoint hM I B T hT g x hx
  rw [hmap, hxx'] at he
  exact he

end Erdos3.NilpotentLieBCHGroup


namespace Erdos3

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

noncomputable def dualInvariantSubalgebra (U : LieSubalgebra ℚ L) (V : Submodule ℚ L)
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V) : LieSubalgebra ℚ (DualLieAlgebra L) :=
  { U.toSubmodule.comap dualBaseLinear ⊓ V.comap dualTangentLinear with
    lie_mem' := by
      intro x y hx hy
      constructor
      · change dualBaseLinear ⁅x, y⁆ ∈ U
        rw [dualBaseLinear_lie]
        exact U.lie_mem hx.1 hy.1
      · change dualTangentLinear ⁅x, y⁆ ∈ V
        rw [dualTangentLinear_lie]
        apply V.add_mem (hUV _ hx.1 _ hy.2)
        rw [← lie_skew]
        exact V.neg_mem (hUV _ hy.1 _ hx.2) }

@[simp] theorem mem_dualInvariantSubalgebra (U : LieSubalgebra ℚ L) (V : Submodule ℚ L)
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V) (x : DualLieAlgebra L) :
    x ∈ dualInvariantSubalgebra U V hUV ↔ dualBaseLinear x ∈ U ∧ dualTangentLinear x ∈ V :=
  Iff.rfl

namespace NilpotentLieBCHGroup

variable {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem dualAdjoint_mem_of_invariant (U : LieSubalgebra ℚ L) (V : Submodule ℚ L)
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V)
    (g : NilpotentLieBCHGroup L s hnil) (hg : g.coord ∈ U) (x : L) (hx : x ∈ V) :
    dualAdjoint g x ∈ V := by
  let S := dualInvariantSubalgebra U V hUV
  have hc : dualConstantLie g.coord ∈ S := by
    change dualBaseLinear (dualConstantLie g.coord) ∈ U ∧
      dualTangentLinear (dualConstantLie g.coord) ∈ V
    simpa only [dualBaseLinear_constant, dualTangentLinear_constant] using And.intro hg V.zero_mem
  have ht : dualInfinitesimal x ∈ S := by
    change dualBaseLinear (dualInfinitesimal x) ∈ U ∧ dualTangentLinear (dualInfinitesimal x) ∈ V
    simpa only [dualBaseLinear_infinitesimal, dualTangentLinear_infinitesimal] using And.intro U.zero_mem hx
  exact (lieBCH_mem S s (lieBCH_mem S s hc ht) (S.neg_mem hc)).2

theorem dualLogDerivative_mem_of_invariant (U : LieSubalgebra ℚ L) (V : Submodule ℚ L)
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V) (z : DualGroup hnil)
    (hb : dualBaseLinear z.coord ∈ U) (ht : dualTangentLinear z.coord ∈ V) :
    dualLogDerivative z ∈ V := by
  let S := dualInvariantSubalgebra U V hUV
  have hz : z.coord ∈ S := ⟨hb, ht⟩
  have hc : dualConstantLie (dualBaseLinear z.coord) ∈ S := by
    change dualBaseLinear (dualConstantLie (dualBaseLinear z.coord)) ∈ U ∧
      dualTangentLinear (dualConstantLie (dualBaseLinear z.coord)) ∈ V
    simpa only [dualBaseLinear_constant, dualTangentLinear_constant] using And.intro hb V.zero_mem
  exact (lieBCH_mem S s hz (S.neg_mem hc)).2

theorem dualAdjoint_mem_ideal (I : LieIdeal ℚ L) (g : NilpotentLieBCHGroup L s hnil)
    (x : L) (hx : x ∈ I) : dualAdjoint g x ∈ I :=
  dualAdjoint_mem_of_invariant ⊤ I.toSubmodule (fun _ _ _ hv => I.lie_mem hv) g (by trivial) x hx

theorem dualLogDerivative_mem_ideal (I : LieIdeal ℚ L) (z : DualGroup hnil)
    (ht : dualTangentLinear z.coord ∈ I) : dualLogDerivative z ∈ I :=
  dualLogDerivative_mem_of_invariant ⊤ I.toSubmodule (fun _ _ _ hv => I.lie_mem hv) z (by trivial) ht

end NilpotentLieBCHGroup
end Erdos3


namespace Erdos3

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s t : ℕ} (hL : LieModule.lowerCentralSeries ℚ L L s = ⊥)
  (hM : LieModule.lowerCentralSeries ℚ M M t = ⊥)
  (I : LieIdeal ℚ L) (B : L →ₗ⁅ℚ⁆ M) (T : L →ₗ[ℚ] M)
  (hT : ∀ x y, y ∈ I → T ⁅x, y⁆ = ⁅B x, T y⁆)

include hL hM hT in
theorem dualLinearLift_lieBCH_of_steps {x y : DualLieAlgebra L}
    (hx : x ∈ dualIdealSubalgebra I) (hy : y ∈ dualIdealSubalgebra I) :
    dualLinearLift B T (lieBCH s x y) =
      lieBCH t (dualLinearLift B T x) (dualLinearLift B T y) := by
  let a : dualIdealSubalgebra I := ⟨x, hx⟩
  let b : dualIdealSubalgebra I := ⟨y, hy⟩
  calc
    _ = dualLinearLift B T ((dualIdealSubalgebra I).incl (lieBCH s a b)) :=
      congrArg (dualLinearLift B T) (map_lieBCH (dualIdealSubalgebra I).incl s a b).symm
    _ = _ := map_lieBCH_of_nilpotent_steps (dualIdealMorphism I B T hT)
      (lie_subalgebra_lowerCentralSeries_eq_bot (dualLie_lowerCentralSeries_eq_bot hL)
        (dualIdealSubalgebra I))
      (dualLie_lowerCentralSeries_eq_bot hM) a b

namespace NilpotentLieBCHGroup

include hT in
theorem dualLinearLift_adjoint_of_steps (g : NilpotentLieBCHGroup L s hL)
    (x : L) (hx : x ∈ I) :
    T (dualAdjoint g x) = dualAdjoint (mapOfSteps (hM := hM) B g) (T x) := by
  have hc : dualConstantLie g.coord ∈ dualIdealSubalgebra I := by
    change dualTangentLinear (dualConstantLie g.coord) ∈ I
    rw [dualTangentLinear_constant]
    exact I.zero_mem
  have ht : dualInfinitesimal x ∈ dualIdealSubalgebra I := by
    change dualTangentLinear (dualInfinitesimal x) ∈ I
    rwa [dualTangentLinear_infinitesimal]
  have hh := dualLinearLift_lieBCH_of_steps hL hM I B T hT
    (lieBCH_mem (dualIdealSubalgebra I) s hc ht) ((dualIdealSubalgebra I).neg_mem hc)
  rw [dualLinearLift_lieBCH_of_steps hL hM I B T hT hc ht, dualLinearLift_constant,
    dualLinearLift_infinitesimal, map_neg, dualLinearLift_constant] at hh
  have he := congrArg dualTangentLinear hh
  rw [dualLinearLift_tangent] at he
  exact he

theorem mapOfSteps_dualAdjoint (g : NilpotentLieBCHGroup L s hL) (x : L) :
    B (dualAdjoint g x) = dualAdjoint (mapOfSteps (hM := hM) B g) (B x) :=
  dualLinearLift_adjoint_of_steps hL hM ⊤ B B.toLinearMap
    (fun a b _ => B.map_lie a b) g x (by trivial)

end NilpotentLieBCHGroup
end Erdos3

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.MultiaffineBias
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem nearInteger_rational_approximation {θ ε : ℝ} {q : ℕ} (hq : 0 < q)
    (hnear : NearInteger ε ((q : ℝ)*θ)) :
    ∃ m : ℤ, |θ-(m : ℝ)/q| ≤ ε := by
  obtain ⟨m,hm⟩ := hnear
  have hqp : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have he : θ-(m : ℝ)/q = ((q : ℝ)*θ-m)/q := by field_simp
  refine ⟨m, ?_⟩
  rw [he, abs_div, abs_of_pos hqp]
  exact (div_le_div_of_nonneg_right hm hqp.le).trans
    (div_le_self ((abs_nonneg _).trans hm) hq1)

theorem multiaffine_bias_approximation {n : ℕ} (N : Fin n → ℕ) (M : ℕ)
    (a b : Finset (Fin n) → ℝ) (u : Fin n → ℝ) (w : ℝ)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hN : ∀ i, multiaffineBiasBudget n ζ ≤ N i)
    (hM : multiaffineBiasBudget n ζ ≤ M)
    (hbias : ζ ≤ ‖𝔼 x : ∀ i, Fin (N i), 𝔼 t : Fin M,
      multiaffineIntervalPhase a b u w x t‖) :
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ multiaffineBiasBudget n ζ ∧
      ∃ m : ℤ, |a Finset.univ-(m : ℝ)/q| ≤
        multiaffineBiasBudget n ζ / ((M : ℝ)*∏ i, (N i : ℝ)) := by
  have hQ := multiaffineBiasBudget_pos n hζ
  have hNp : ∀ i, 0 < N i := fun i => by exact_mod_cast hQ.trans_le (hN i)
  have hMp : 0 < M := by exact_mod_cast hQ.trans_le hM
  have hp : 0 < ζ^(2^n) := pow_pos hζ _
  have hp1 : ζ^(2^n) ≤ 1 := pow_le_one₀ hζ.le hζ1
  obtain ⟨hLQ,hQmul⟩ := multiaffineBiasBudget_bounds n hζ hζ1
  have hMlarge : denseProductDensityBudget n (ζ^(2^n)/(2*3^n)) ≤ (M : ℝ)*ζ^(2^n) := by
    rw [← hQmul]
    exact mul_le_mul_of_nonneg_right hM hp.le
  obtain ⟨q,hq,hqL,hnear⟩ := product_difference_bias_approximation n N M hMp hp hp1
    (fun i => hLQ.trans (hN i)) hMlarge
    (multiaffine_phase_box_bias N hNp M hMp a b u w hζ.le hbias)
  refine ⟨q,hq,hqL.trans hLQ,nearInteger_rational_approximation hq ?_⟩
  convert hnear using 1
  unfold multiaffineBiasBudget
  ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.KernelScaleIndependence
noncomputable section
namespace OAI


namespace Erdos3

theorem realKernelJet_exists_minor {α K O : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] [Fintype O] [DecidableEq O]
    (root : K → ℝ) (difference : α → K → ℝ) (selection : α → K)
    (hroot : ∀ j, |root (selection j)| ≤ 1)
    (hentry : ∀ i j, |difference i (selection j)| ≤ 1)
    {κ : ℝ} (hκ : 0 < κ) (hd : κ ≤ |(realDifferencePivot difference selection).det|)
    (h : ℕ) (rows : O → Finset α) (hr : Function.Injective rows)
    (hrows : ∀ o, (rows o).card ≤ h) :
    ∃ p : O → BoundedIntegerExponent K h, Function.Injective p ∧
      kernelJetMinorThreshold (Fintype.card α) (Fintype.card K) (Fintype.card O) h κ ≤
        |((boundedDegreeRealJetMatrix root difference h rows).submatrix id p).det| := by
  classical
  let Q := kernelJetInterpolationAllowance (Fintype.card α) h κ
  have hQ : 0 < Q := kernelJetInterpolationAllowance_pos _ _ hκ
  have hdet : (realDifferencePivot difference selection).det ≠ 0 :=
    abs_pos.mp (hκ.trans_le hd)
  obtain ⟨p, hp, hminor⟩ := boundedRightInverse_exists_minor
    (boundedDegreeRealJetMatrix root difference h rows)
    (realKernelJetRightInverse root difference selection h rows)
    (realKernelJetRightInverse_spec root difference selection hdet h rows hr hrows)
    hQ (realKernelJetRightInverse_entry_bound root difference selection hroot hentry hκ hd h rows hrows)
  refine ⟨p, hp, le_trans ?_ hminor⟩
  have hc : (Fintype.card (BoundedIntegerExponent K h) : ℝ) ≤
      ((Fintype.card K : ℝ) + 1) ^ h := by
    exact_mod_cast boundedIntegerExponent_card_le K h
  have hcard : (Fintype.card (O → BoundedIntegerExponent K h) : ℝ) ≤
      (((Fintype.card K : ℝ) + 1) ^ h) ^ Fintype.card O := by
    simp only [Fintype.card_fun, Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) hc _
  have hpos : (0 : ℝ) < Fintype.card (O → BoundedIntegerExponent K h) := by
    exact_mod_cast Fintype.card_pos
  change 1 / ((((Fintype.card K : ℝ) + 1) ^ h) * Q) ^ Fintype.card O ≤ _
  rw [mul_pow]
  apply one_div_le_one_div_of_le (mul_pos hpos (pow_pos hQ _))
  exact mul_le_mul_of_nonneg_right hcard (pow_nonneg hQ.le _)

theorem realKernelJet_exists_controlled_pivot {α K O : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] [Fintype O] [DecidableEq O]
    (root : K → ℝ) (difference : α → K → ℝ) (selection : α → K)
    (hroot : ∀ k, |root k| ≤ 1) (hentry : ∀ i k, |difference i k| ≤ 1)
    {κ : ℝ} (hκ : 0 < κ) (hd : κ ≤ |(realDifferencePivot difference selection).det|)
    (h : ℕ) (rows : O → Finset α) (hr : Function.Injective rows)
    (hrows : ∀ o, (rows o).card ≤ h) :
    ∃ p : O → BoundedIntegerExponent K h, Function.Injective p ∧
      (matrixSupCLM ((boundedDegreeRealJetMatrix root difference h rows).submatrix id p)).IsInvertible ∧
      ‖(matrixSupCLM ((boundedDegreeRealJetMatrix root difference h rows).submatrix id p)).inverse‖ ≤
        kernelJetInverseAllowance (Fintype.card α) (Fintype.card K) (Fintype.card O) h κ := by
  obtain ⟨p, hp, hminor⟩ := realKernelJet_exists_minor root difference selection
    (fun j => hroot (selection j)) (fun i j => hentry i (selection j)) hκ hd h rows hr hrows
  refine ⟨p, hp, ?_⟩
  exact matrixSupCLM_inverse_norm_le _ (kernelJetEntryAllowance_pos _ _).le
    (fun i j => boundedDegreeRealJetMatrix_entry_bound root difference hroot hentry h rows i (p j))
    (kernelJetMinorThreshold_pos _ _ _ _ hκ) hminor


open scoped BigOperators

theorem monomialScale_le_uniform_pow {K : Type*} (T : K → ℝ)
    (hT : ∀ k, 0 ≤ T k) {L : ℝ} (hL : 1 ≤ L) (hTL : ∀ k, T k ≤ L)
    (e : K →₀ ℕ) {h : ℕ} (he : e.sum (fun _ n => n) ≤ h) :
    monomialScale T e ≤ L ^ h := by
  classical
  change (∏ k ∈ e.support, T k ^ e k) ≤ _
  calc
    _ ≤ ∏ k ∈ e.support, L ^ e k :=
      Finset.prod_le_prod₀ (fun k _ => pow_nonneg (hT k) _)
        (fun k _ => pow_le_pow_left₀ (hT k) (hTL k) _)
    _ = L ^ e.sum (fun _ n => n) := by rw [Finset.prod_pow_eq_pow_sum]; rfl
    _ ≤ L ^ h := pow_le_pow_right₀ hL he

theorem kernelCoefficientScale_lower {K : Type*} (T : K → ℝ)
    (hT : ∀ k, 0 < T k) {H L : ℝ} (hH : 0 ≤ H) (hL : 1 ≤ L)
    (hTL : ∀ k, T k ≤ L) (e : K →₀ ℕ) {h : ℕ}
    (he : e.sum (fun _ n => n) ≤ h) :
    H / L ^ h ≤ H / monomialScale T e :=
  div_le_div_of_nonneg_left hH (monomialScale_pos T hT e)
    (monomialScale_le_uniform_pow T (fun k => (hT k).le) hL hTL e he)

theorem boundedDegreeIntegerJetMatrix_entry_bound {α K O : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] [Fintype O] [DecidableEq O]
    (root : K → ℤ) (difference : Matrix α K ℤ) (T : K → ℝ)
    (hT : ∀ k, 0 < T k) {L : ℝ} (hL : 1 ≤ L) (hTL : ∀ k, T k ≤ L)
    (hroot : ∀ k, |(root k : ℝ) / T k| ≤ 1)
    (hentry : ∀ i k, |(difference i k : ℝ) / T k| ≤ 1)
    (h : ℕ) (rows : O → Finset α) (o : O) (e : BoundedIntegerExponent K h) :
    |(boundedDegreeIntegerJetMatrix root difference h rows o e : ℝ)| ≤
      (2 ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ h) * L ^ h := by
  have he := congrFun (congrFun
    (normalizedBoundedIntegerJetMatrix_eq root difference h rows T (H := 1) one_ne_zero) o) e
  rw [normalizedIntegerColumns_entry_div] at he
  have hbound := boundedDegreeRealJetMatrix_entry_bound _ _ hroot hentry h rows o e
  rw [← he] at hbound
  have hs := monomialScale_pos T hT e.val
  have hquot : |(boundedDegreeIntegerJetMatrix root difference h rows o e : ℝ)| /
      monomialScale T e.val ≤ 2 ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ h := by
    simpa only [div_one, mul_one_div, abs_div, abs_of_pos hs] using hbound
  exact ((div_le_iff₀ hs).mp hquot).trans
    (mul_le_mul_of_nonneg_left
      (monomialScale_le_uniform_pow T (fun k => (hT k).le) hL hTL e.val e.property) (by positivity))

end Erdos3


namespace Erdos3

theorem normalizedIntegerColumns_submatrix {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℤ) (S : J → ℝ) (P : I → ℝ) (p : I → J) :
    (normalizedIntegerColumns A S P).submatrix id p =
      normalizedIntegerPivot (A.submatrix id p) (fun i => S (p i)) P := by
  ext i j
  simp only [Matrix.submatrix_apply, id_eq, normalizedIntegerColumns_entry_div,
    normalizedIntegerPivot_entry]

theorem integerPivot_det_ne_zero_of_normalized {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℤ) (S P : I → ℝ) (hS : ∀ i, 0 < S i) (hP : ∀ i, 0 < P i)
    (hd : (normalizedIntegerPivot A S P).det ≠ 0) : A.det ≠ 0 := by
  intro hz
  have he := normalizedIntegerPivot_abs_det A S P hS hP
  rw [hz] at he
  simp only [Int.natAbs_zero, Nat.cast_zero, zero_mul, zero_div] at he
  exact hd (abs_eq_zero.mp he)

theorem normalizedBoundedIntegerJet_exists_pivot {α K O : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] [Fintype O] [DecidableEq O]
    (root : K → ℤ) (difference : Matrix α K ℤ) (T : K → ℝ) (hT : ∀ k, 0 < T k)
    (selection : α → K)
    (hroot : ∀ k, |(root k : ℝ) / T k| ≤ 1)
    (hentry : ∀ i k, |(difference i k : ℝ) / T k| ≤ 1)
    {κ H : ℝ} (hκ : 0 < κ) (hH : 0 < H)
    (hd : κ ≤ |(realDifferencePivot (fun i k => (difference i k : ℝ) / T k) selection).det|)
    (h : ℕ) (rows : O → Finset α) (hr : Function.Injective rows)
    (hrows : ∀ o, (rows o).card ≤ h) :
    ∃ p : O → BoundedIntegerExponent K h, Function.Injective p ∧
      ((boundedDegreeIntegerJetMatrix root difference h rows).submatrix id p).det ≠ 0 ∧
      (matrixSupCLM (normalizedIntegerPivot
        ((boundedDegreeIntegerJetMatrix root difference h rows).submatrix id p)
        (fun o => H / monomialScale T (p o).val) (fun _ => H))).IsInvertible ∧
      ‖(matrixSupCLM (normalizedIntegerPivot
        ((boundedDegreeIntegerJetMatrix root difference h rows).submatrix id p)
        (fun o => H / monomialScale T (p o).val) (fun _ => H))).inverse‖ ≤
          kernelJetInverseAllowance (Fintype.card α) (Fintype.card K) (Fintype.card O) h κ := by
  obtain ⟨p, hp, hminor⟩ := realKernelJet_exists_minor
    (fun k => (root k : ℝ) / T k) (fun i k => (difference i k : ℝ) / T k) selection
    (fun j => hroot (selection j)) (fun i j => hentry i (selection j)) hκ hd h rows hr hrows
  have he := congrArg (fun A : Matrix O (BoundedIntegerExponent K h) ℝ => A.submatrix id p)
    (normalizedBoundedIntegerJetMatrix_eq root difference h rows T hH.ne')
  rw [normalizedIntegerColumns_submatrix] at he
  have hn := matrixSupCLM_inverse_norm_le
    ((boundedDegreeRealJetMatrix (fun k => (root k : ℝ) / T k)
      (fun i k => (difference i k : ℝ) / T k) h rows).submatrix id p)
    (kernelJetEntryAllowance_pos (Fintype.card α) h).le
    (fun i j => boundedDegreeRealJetMatrix_entry_bound _ _ hroot hentry h rows i (p j))
    (kernelJetMinorThreshold_pos _ _ _ _ hκ) hminor
  rw [← he] at hn
  refine ⟨p, hp, ?_, hn⟩
  apply integerPivot_det_ne_zero_of_normalized _ _ _
    (fun o => div_pos hH (monomialScale_pos T hT (p o).val)) (fun _ => hH)
  rw [he]
  exact abs_pos.mp ((kernelJetMinorThreshold_pos _ _ _ _ hκ).trans_le hminor)


open scoped Matrix

def remainingMatrixColumns {I J R : Type*} (A : Matrix I J R) (s : I ↪ J) :
    Matrix I (UnselectedColumn s) R := A.submatrix id Subtype.val

theorem selectedMatrix_fromCols {I J R : Type*} [Fintype I]
    (A : Matrix I J R) (s : I ↪ J) :
    Matrix.fromCols (A.submatrix id s) (remainingMatrixColumns A s) =
      A.submatrix id (selectedColumnEquiv s) := by
  ext i j
  cases j <;> rfl

theorem selectedMatrix_full_image {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℤ) (s : I ↪ J) :
    pivotFullImage (A.submatrix id s) (remainingMatrixColumns A s) = A.mulVecLin.range := by
  rw [pivotFullImage_eq_range, selectedMatrix_fromCols]
  exact integerColumnEquiv_range _ _

theorem selectedMatrix_smooth_law {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℤ) (s : I ↪ J) (S : J → ℝ) (hS : ∀ j, 0 < S j) :
    smoothIntegerImagePMF (A.submatrix id s) (remainingMatrixColumns A s)
      (fun i => S (s i)) (fun j => S j.val) (fun i => hS (s i)) (fun j => hS j.val) =
        smoothMatrixImagePMF A S hS := by
  rw [smoothIntegerImagePMF_eq_matrix, selectedMatrix_fromCols]
  have he : Sum.elim (fun i => S (s i)) (fun j : UnselectedColumn s => S j.val) =
      S ∘ selectedColumnEquiv s := by
    funext j
    cases j <;> rfl
  simp only [he]
  exact smoothMatrixImagePMF_reindex A (selectedColumnEquiv s) S hS

theorem normalized_remainingMatrixColumns {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℤ) (s : I ↪ J) (S : J → ℝ) (P : I → ℝ) :
    normalizedIntegerColumns (remainingMatrixColumns A s) (fun j => S j.val) P =
      remainingMatrixColumns (normalizedIntegerColumns A S P) s := by
  classical
  ext i j
  simp only [remainingMatrixColumns, Matrix.submatrix_apply, id_eq,
    normalizedIntegerColumns_entry_div]

theorem normalized_remainingMatrixColumns_norm {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℤ) (s : I ↪ J) (S : J → ℝ) (P : I → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hentry : ∀ i j, |normalizedIntegerColumns A S P i j| ≤ C) :
    ‖matrixSupCLM (normalizedIntegerColumns (remainingMatrixColumns A s)
      (fun j => S j.val) P)‖ ≤ Fintype.card (UnselectedColumn s) * C := by
  classical
  rw [normalized_remainingMatrixColumns]
  exact matrixSupCLM_norm_le _ hC (fun i j => hentry i j.val)

end Erdos3


namespace Erdos3

noncomputable def normalizedScalarKernelJet {I J O : Type*}
    [DecidableEq I] {L : ℕ} (x : J → IntegerScalarCubeBox I L)
    (h : ℕ) (rows : O → Finset I) : Matrix O (BoundedIntegerExponent J h) ℝ :=
  boundedDegreeRealJetMatrix (fun j => (x j none : ℝ) / L)
    (fun i j => (x j (some i) : ℝ) / L) h rows

theorem goodScalarKernelTuple_jet_pivot {I J O : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype O] [DecidableEq O] {L : ℕ}
    (hL : 0 < L) (selection : I → J) (κ : ℝ) (B : ℕ) (hκ : 0 < κ)
    (x : J → IntegerScalarCubeBox I L) (hx : GoodScalarKernelTuple selection κ B x)
    (h : ℕ) (rows : O → Finset I) (hr : Function.Injective rows)
    (hrows : ∀ o, (rows o).card ≤ h) :
    ∃ p : O → BoundedIntegerExponent J h, Function.Injective p ∧
      (matrixSupCLM ((normalizedScalarKernelJet x h rows).submatrix id p)).IsInvertible ∧
      ‖(matrixSupCLM ((normalizedScalarKernelJet x h rows).submatrix id p)).inverse‖ ≤
        kernelJetInverseAllowance (Fintype.card I) (Fintype.card J) (Fintype.card O) h κ := by
  have hc (j : J) (i : Option I) : |(x j i : ℝ) / L| ≤ 1 := by
    exact (norm_le_pi_norm (fun i => (x j i : ℝ) / L) i).trans
      (integerScalarCubeBox_normalized_norm_le hL (x j))
  have hd : κ ≤ |(realDifferencePivot
      (fun i j => (x j (some i) : ℝ) / L) selection).det| := by
    change κ ≤ |(normalizedScalarCubePivot selection x).det|
    rw [normalizedScalarCubePivot_det]
    exact hx.1.le
  exact realKernelJet_exists_controlled_pivot _ _ selection
    (fun j => hc j none) (fun i j => hc j (some i)) hκ hd h rows hr hrows


noncomputable def scalarKernelIntegerJet {I J O : Type*} [DecidableEq I] [Fintype J]
    {L : ℕ} (x : J → IntegerScalarCubeBox I L) (h : ℕ) (rows : O → Finset I) :
    Matrix O (BoundedIntegerExponent J h) ℤ :=
  boundedDegreeIntegerJetMatrix (fun j => (x j none : ℤ)) (scalarCubeDifferenceMatrix x) h rows

theorem normalizedScalarKernelJet_eq {I J O : Type*}
    [DecidableEq I] [Fintype J] [Fintype O] [DecidableEq O] {L : ℕ}
    (x : J → IntegerScalarCubeBox I L) (h : ℕ) (rows : O → Finset I)
    {H : ℝ} (hH : H ≠ 0) :
    normalizedIntegerColumns (scalarKernelIntegerJet x h rows)
      (fun e => H / monomialScale (fun _ => (L : ℝ)) e.val) (fun _ => H) =
      normalizedScalarKernelJet x h rows :=
  normalizedBoundedIntegerJetMatrix_eq _ _ _ _ _ hH

theorem goodScalarKernelTuple_integer_jet_pivot {I J O : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype O] [DecidableEq O] {L B : ℕ} {κ H : ℝ}
    (hL : 0 < L) (selection : I → J) (hκ : 0 < κ) (hH : 0 < H)
    (x : J → IntegerScalarCubeBox I L) (hx : GoodScalarKernelTuple selection κ B x)
    (h : ℕ) (rows : O → Finset I) (hr : Function.Injective rows)
    (hrows : ∀ o, (rows o).card ≤ h) :
    ∃ p : O → BoundedIntegerExponent J h, Function.Injective p ∧
      ((scalarKernelIntegerJet x h rows).submatrix id p).det ≠ 0 ∧
      (matrixSupCLM (normalizedIntegerPivot ((scalarKernelIntegerJet x h rows).submatrix id p)
        (fun o => H / monomialScale (fun _ => (L : ℝ)) (p o).val) (fun _ => H))).IsInvertible ∧
      ‖(matrixSupCLM (normalizedIntegerPivot ((scalarKernelIntegerJet x h rows).submatrix id p)
        (fun o => H / monomialScale (fun _ => (L : ℝ)) (p o).val) (fun _ => H))).inverse‖ ≤
          kernelJetInverseAllowance (Fintype.card I) (Fintype.card J) (Fintype.card O) h κ := by
  have hc (j : J) (i : Option I) : |(x j i : ℝ) / L| ≤ 1 :=
    (norm_le_pi_norm (fun i => (x j i : ℝ) / L) i).trans
      (integerScalarCubeBox_normalized_norm_le hL (x j))
  have hd : κ ≤ |(realDifferencePivot
      (fun i j => (scalarCubeDifferenceMatrix x i j : ℝ) / L) selection).det| := by
    change κ ≤ |(normalizedScalarCubePivot selection x).det|
    rw [normalizedScalarCubePivot_det]
    exact hx.1.le
  exact normalizedBoundedIntegerJet_exists_pivot _ _ (fun _ => (L : ℝ))
    (fun _ => by exact_mod_cast hL) selection (fun j => hc j none)
    (fun i j => hc j (some i)) hκ hH hd h rows hr hrows


noncomputable def kernelJetCoefficientScale (J : Type*) (h : ℕ) (L H : ℝ)
    (e : BoundedIntegerExponent J h) : ℝ := H / monomialScale (fun _ => L) e.val

theorem kernelJetCoefficientScale_pos (J : Type*) (h : ℕ) {L H : ℝ}
    (hL : 0 < L) (hH : 0 < H) (e : BoundedIntegerExponent J h) :
    0 < kernelJetCoefficientScale J h L H e :=
  div_pos hH (monomialScale_pos _ (fun _ => hL) e.val)

theorem kernelJetCoefficientScale_lower (J : Type*) (h : ℕ) {L H : ℝ}
    (hL : 1 ≤ L) (hH : 0 ≤ H) (e : BoundedIntegerExponent J h) :
    H / L ^ h ≤ kernelJetCoefficientScale J h L H e :=
  kernelCoefficientScale_lower _ (fun _ => zero_lt_one.trans_le hL) hH hL (fun _ => le_rfl) e.val e.property

theorem normalized_scalarKernel_pivot {I J O : Type*} [DecidableEq I] [Fintype J]
    [Fintype O] [DecidableEq O] {L : ℕ} (x : J → IntegerScalarCubeBox I L)
    (h : ℕ) (rows : O → Finset I) (p : O → BoundedIntegerExponent J h)
    {H : ℝ} (hH : H ≠ 0) :
    normalizedIntegerPivot ((scalarKernelIntegerJet x h rows).submatrix id p)
      (fun o => kernelJetCoefficientScale J h L H (p o)) (fun _ => H) =
      (normalizedScalarKernelJet x h rows).submatrix id p := by
  have he := congrArg (fun A : Matrix O (BoundedIntegerExponent J h) ℝ => A.submatrix id p)
    (normalizedScalarKernelJet_eq x h rows hH)
  rw [normalizedIntegerColumns_submatrix] at he
  exact he

theorem goodScalarKernelTuple_fixed_jet_pivot {I J O : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype O] [DecidableEq O] {L B : ℕ} {κ : ℝ}
    (hL : 0 < L) (selection : I → J) (hκ : 0 < κ)
    (x : J → IntegerScalarCubeBox I L) (hx : GoodScalarKernelTuple selection κ B x)
    (h : ℕ) (rows : O → Finset I) (hr : Function.Injective rows) (hrows : ∀ o, (rows o).card ≤ h) :
    ∃ s : O ↪ BoundedIntegerExponent J h,
      ((scalarKernelIntegerJet x h rows).submatrix id s).det ≠ 0 ∧
      ∀ H : ℝ, H ≠ 0 →
        ‖(matrixSupCLM (normalizedIntegerPivot ((scalarKernelIntegerJet x h rows).submatrix id s)
          (fun o => kernelJetCoefficientScale J h L H (s o)) (fun _ => H))).inverse‖ ≤
            kernelJetInverseAllowance (Fintype.card I) (Fintype.card J) (Fintype.card O) h κ := by
  obtain ⟨p, hp, hd, _, hn⟩ := goodScalarKernelTuple_integer_jet_pivot hL selection hκ
    (show (0 : ℝ) < 1 by norm_num) x hx h rows hr hrows
  refine ⟨⟨p, hp⟩, hd, fun H hH => ?_⟩
  change ‖(matrixSupCLM (normalizedIntegerPivot ((scalarKernelIntegerJet x h rows).submatrix id p)
    (fun o => kernelJetCoefficientScale J h L H (p o)) (fun _ => H))).inverse‖ ≤ _
  rw [normalized_scalarKernel_pivot x h rows p hH]
  change ‖(matrixSupCLM (normalizedIntegerPivot ((scalarKernelIntegerJet x h rows).submatrix id p)
    (fun o => kernelJetCoefficientScale J h L 1 (p o)) (fun _ => 1))).inverse‖ ≤ _ at hn
  rwa [normalized_scalarKernel_pivot x h rows p one_ne_zero] at hn

theorem fromCols_left_pivot {O J N R : Type*} (A : Matrix O J R) (C : Matrix O N R)
    (s : O ↪ J) :
    (Matrix.fromCols A C).submatrix id (s.trans Function.Embedding.inl) = A.submatrix id s := by
  ext i j
  rfl

theorem scalarKernelJet_extended_period {I J O N : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [Fintype O] [Fintype N]
    {L B : ℕ} {κ : ℝ} (selection : I → J) (x : J → IntegerScalarCubeBox I L)
    (hx : GoodScalarKernelTuple selection κ B x) (h : ℕ) (rows : O → Finset I)
    (hr : Function.Injective rows) (hrows : ∀ o, (rows o).card ≤ h) (C : Matrix O N ℤ) :
    HasBoundedScalarPeriod (Matrix.fromCols (scalarKernelIntegerJet x h rows) C).mulVecLin.range (B ^ h) := by
  obtain ⟨a, ha, haB, hp⟩ := hx.2
  refine ⟨a ^ h, pow_pos ha h, Nat.pow_le_pow_left haB h, ?_⟩
  rw [integerMatrix_fromCols_range, Nat.cast_pow]
  exact (boundedDegreeIntegerJetMatrix_period _ _ (a : ℤ) hp h rows hr hrows).trans le_sup_left

theorem scalarKernelJet_extended_index {I J O N : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [Fintype O] [Fintype N]
    {L B : ℕ} {κ : ℝ} (selection : I → J) (x : J → IntegerScalarCubeBox I L)
    (hx : GoodScalarKernelTuple selection κ B x) (h : ℕ) (rows : O → Finset I)
    (hr : Function.Injective rows) (hrows : ∀ o, (rows o).card ≤ h) (C : Matrix O N ℤ) :
    (Matrix.fromCols (scalarKernelIntegerJet x h rows) C).mulVecLin.range.toAddSubgroup.index ≤
      (B ^ h) ^ Fintype.card O :=
  hasBoundedScalarPeriod_index_le _ _ (scalarKernelJet_extended_period selection x hx h rows hr hrows C)


noncomputable def scalarKernelFixedPivot {α J O : Type*}
    [Fintype α] [DecidableEq α] [Fintype J] [DecidableEq J]
    [Fintype O] [DecidableEq O] {L : ℕ}
    (hL : 0 < L) (x : J → IntegerScalarCubeBox α L) (degree : ℕ)
    (rows : O → Finset α) (s : O ↪ BoundedIntegerExponent J degree)
    (hs : ((scalarKernelIntegerJet x degree rows).submatrix id s).det ≠ 0) :
    (O → ℝ) ≃L[ℝ] (O → ℝ) :=
  normalizedPivotEquiv _ hs (fun i => kernelJetCoefficientScale J degree L 1 (s i))
    (fun _ => 1) (fun i => kernelJetCoefficientScale_pos J degree (by exact_mod_cast hL) zero_lt_one (s i))
    (fun _ => zero_lt_one)

noncomputable def scalarKernelFixedFree {α J O : Type*}
    [Fintype α] [DecidableEq α] [Fintype J] [DecidableEq J]
    [Fintype O] [DecidableEq O] {L : ℕ}
    (x : J → IntegerScalarCubeBox α L) (degree : ℕ)
    (rows : O → Finset α) (s : O ↪ BoundedIntegerExponent J degree) :
    (UnselectedColumn s → ℝ) →L[ℝ] (O → ℝ) :=
  matrixSupCLM (remainingMatrixColumns (normalizedScalarKernelJet x degree rows) s)

theorem scalarKernel_pivot_scale_independent {α J O : Type*}
    [Fintype α] [DecidableEq α] [Fintype J] [DecidableEq J]
    [Fintype O] [DecidableEq O] {L : ℕ}
    (hL : 0 < L) (x : J → IntegerScalarCubeBox α L) (degree : ℕ)
    (rows : O → Finset α) (s : O ↪ BoundedIntegerExponent J degree)
    (hs : ((scalarKernelIntegerJet x degree rows).submatrix id s).det ≠ 0)
    {H : ℝ} (hH : 0 < H) :
    normalizedPivotEquiv _ hs (fun i => kernelJetCoefficientScale J degree L H (s i))
      (fun _ => H) (fun i => kernelJetCoefficientScale_pos J degree (by exact_mod_cast hL) hH (s i))
      (fun _ => hH) = scalarKernelFixedPivot hL x degree rows s hs := by
  ext v i
  change ((normalizedPivotEquiv _ hs _ _ _ _).toContinuousLinearMap v) i =
    ((scalarKernelFixedPivot hL x degree rows s hs).toContinuousLinearMap v) i
  simp only [scalarKernelFixedPivot, normalizedPivotEquiv_coe,
    normalized_scalarKernel_pivot x degree rows s hH.ne',
    normalized_scalarKernel_pivot x degree rows s one_ne_zero]

theorem scalarKernel_free_scale_independent {α J O : Type*}
    [Fintype α] [DecidableEq α] [Fintype J] [DecidableEq J]
    [Fintype O] [DecidableEq O] {L : ℕ}
    (x : J → IntegerScalarCubeBox α L) (degree : ℕ)
    (rows : O → Finset α) (s : O ↪ BoundedIntegerExponent J degree)
    {H : ℝ} (hH : H ≠ 0) :
    matrixSupCLM (normalizedIntegerColumns (remainingMatrixColumns (scalarKernelIntegerJet x degree rows) s)
      (fun j => kernelJetCoefficientScale J degree L H j.val) (fun _ => H)) =
      scalarKernelFixedFree x degree rows s := by
  rw [normalized_remainingMatrixColumns]
  unfold scalarKernelFixedFree
  apply congrArg matrixSupCLM
  ext i j
  change normalizedIntegerColumns (scalarKernelIntegerJet x degree rows)
    (kernelJetCoefficientScale J degree L H) (fun _ => H) i j.val =
      normalizedScalarKernelJet x degree rows i j.val
  have he := congrFun (congrFun (normalizedScalarKernelJet_eq x degree rows hH) i) j.val
  simpa only [normalizedIntegerColumns_entry_div, kernelJetCoefficientScale] using he

end Erdos3

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ShiftedSmoothSelectedMarginal
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem pmf_map_finite_sum {X Y : Type*} [DecidableEq Y]
    (p : PMF X) (S : Finset X) (hp : ∀ x ∉ S, (p x).toReal = 0)
    (F : X → Y) (y : Y) :
    (p.map F y).toReal = ∑ x ∈ S, (p x).toReal * (if F x = y then 1 else 0) := by
  rw [pmf_map_toReal_indicator]
  exact (hasSum_sum_of_ne_finset_zero (fun x hx => by rw [hp x hx, zero_mul])).tsum_eq

theorem pmf_image_finite_expectation {X Y : Type*} [DecidableEq Y]
    (p : PMF X) (S : Finset X) (hp : ∀ x ∉ S, (p x).toReal = 0)
    (F : X → Y) (T : Finset Y) (hT : ∀ x ∈ S, F x ∈ T) (φ : Y → ℂ) :
    (∑' x, ((p x).toReal : ℂ) * φ (F x)) =
      ∑ y ∈ T, ((p.map F y).toReal : ℂ) * φ y := by
  have hs : (∑' x, ((p x).toReal : ℂ) * φ (F x)) =
      ∑ x ∈ S, ((p x).toReal : ℂ) * φ (F x) :=
    (hasSum_sum_of_ne_finset_zero (fun x hx => by
      rw [hp x hx, Complex.ofReal_zero, zero_mul])).tsum_eq
  rw [hs]
  simp_rw [pmf_map_finite_sum p S hp F, Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_eq_single (F x)]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · intro hn
    exact (hn (hT x hx)).elim

theorem pmf_image_finite_test_error {X Y : Type*} [DecidableEq Y]
    (p : PMF X) (S : Finset X) (hp : ∀ x ∉ S, (p x).toReal = 0)
    (F : X → Y) (T : Finset Y) (hT : ∀ x ∈ S, F x ∈ T)
    (ψ φ : Y → ℂ) {A E : ℝ} (hA : 0 < A)
    (he : ∀ y ∈ T, ‖((A * (p.map F y).toReal : ℝ) : ℂ) - ψ y‖ ≤ E) :
    ‖(∑' x, ((p x).toReal : ℂ) * φ (F x)) -
      ∑ y ∈ T, (ψ y / (A : ℂ)) * φ y‖ ≤
        (E / A) * ∑ y ∈ T, ‖φ y‖ := by
  rw [pmf_image_finite_expectation p S hp F T hT φ, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ y ∈ T, (E / A) * ‖φ y‖ := by
      apply Finset.sum_le_sum
      intro y hy
      have hid : ((p.map F y).toReal : ℂ) - ψ y / (A : ℂ) =
          (((A * (p.map F y).toReal : ℝ) : ℂ) - ψ y) / (A : ℂ) := by
        rw [Complex.ofReal_mul, sub_div, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hA.ne')]
      rw [← sub_mul, norm_mul, hid, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (he y hy) hA.le) (norm_nonneg _)
    _ = _ := (Finset.mul_sum _ _ _).symm

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem pmf_image_finite_real_mean {X Y : Type*} [DecidableEq Y]
    (p : PMF X) (S : Finset X) (hp : ∀ x ∉ S, (p x).toReal = 0)
    (F : X → Y) (T : Finset Y) (hT : ∀ x ∈ S, F x ∈ T) (φ : Y → ℝ) :
    (∑' x, (p x).toReal * φ (F x)) = ∑ y ∈ T, (p.map F y).toReal * φ y := by
  have hs : (∑' x, (p x).toReal * φ (F x)) = ∑ x ∈ S, (p x).toReal * φ (F x) :=
    (hasSum_sum_of_ne_finset_zero (fun x hx => by rw [hp x hx, zero_mul])).tsum_eq
  rw [hs]
  simp_rw [pmf_map_finite_sum p S hp F, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_eq_single (F x)]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · intro hn
    exact (hn (hT x hx)).elim

theorem pmf_image_energy_of_point_cap {X Y : Type*} [DecidableEq Y]
    (p : PMF X) (S : Finset X) (hp : ∀ x ∉ S, (p x).toReal = 0)
    (F : X → Y) (T : Finset Y) (e : Y → ℝ) (he : ∀ y ∉ T, e y = 0)
    {C : ℝ} (hcap : ∀ y, (p.map F y).toReal ≤ C) :
    (∑' x, (p x).toReal * e (F x) ^ 2) ≤ C * ∑ y ∈ T, e y ^ 2 := by
  let U := T ∪ S.image F
  have hU : ∀ x ∈ S, F x ∈ U := by
    intro x hx
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  have hsum : (∑ y ∈ U, e y ^ 2) = ∑ y ∈ T, e y ^ 2 := by
    symm
    apply Finset.sum_subset Finset.subset_union_left
    intro y _ hy
    rw [he y hy, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
  rw [pmf_image_finite_real_mean p S hp F U hU (fun y => e y ^ 2)]
  calc
    _ ≤ ∑ y ∈ U, C * e y ^ 2 :=
      Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_right (hcap y) (sq_nonneg _))
    _ = _ := by rw [← Finset.mul_sum, hsum]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem pmf_map_add_right {Y : Type*} [AddGroup Y] (p : PMF Y) (s y : Y) :
    p.map (fun v => v + s) y = p (y - s) := by
  have h := pmf_map_injective_at p (fun v => v + s) (fun _ _ h => add_right_cancel h) (y-s)
  simpa only [sub_add_cancel] using h

theorem pmf_map_image_add_right {X Y : Type*} [AddGroup Y]
    (p : PMF X) (F : X → Y) (s y : Y) :
    p.map (fun x => F x + s) y = p.map F (y-s) := by
  rw [show (fun x => F x + s) = (fun v => v+s) ∘ F from rfl, ← PMF.map_comp]
  exact pmf_map_add_right (p.map F) s y

theorem pmf_image_shifted_finite_expectation {X Y : Type*} [AddGroup Y] [DecidableEq Y]
    (p : PMF X) (S : Finset X) (hp : ∀ x ∉ S, (p x).toReal = 0)
    (F : X → Y) (s : Y) (T : Finset Y) (hT : ∀ x ∈ S, F x + s ∈ T) (φ : Y → ℂ) :
    (∑' x, ((p x).toReal : ℂ) * φ (F x + s)) =
      ∑ y ∈ T, ((p.map F (y-s)).toReal : ℂ) * φ y := by
  simpa only [pmf_map_image_add_right] using
    pmf_image_finite_expectation p S hp (fun x => F x+s) T hT φ

theorem pmf_image_shifted_finite_test_error {X Y : Type*} [AddGroup Y] [DecidableEq Y]
    (p : PMF X) (S : Finset X) (hp : ∀ x ∉ S, (p x).toReal = 0)
    (F : X → Y) (s : Y) (T : Finset Y) (hT : ∀ x ∈ S, F x + s ∈ T)
    (ψ φ : Y → ℂ) {A E : ℝ} (hA : 0 < A)
    (he : ∀ y ∈ T, ‖((A * (p.map F (y-s)).toReal : ℝ) : ℂ) - ψ y‖ ≤ E) :
    ‖(∑' x, ((p x).toReal : ℂ) * φ (F x+s)) -
      ∑ y ∈ T, (ψ y / (A : ℂ)) * φ y‖ ≤ (E/A) * ∑ y ∈ T, ‖φ y‖ := by
  apply pmf_image_finite_test_error p S hp (fun x => F x+s) T hT ψ φ hA
  simpa only [pmf_map_image_add_right] using he

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem shiftedSmoothProductMass_coordinate_pos {I : Type*} [Fintype I]
    (a S : I → ℝ) (hS : ∀ i, 0 < S i) (hZ : 0 < shiftedSmoothProductMass a S) (i : I) :
    0 < shiftedSmoothSampleSum (a i) (S i) := by
  have hp : (∏ j, shiftedSmoothSampleSum (a j) (S j)) ≠ 0 := by
    rw [← shiftedSmoothProductMass_eq_prod a S hS]
    exact hZ.ne'
  have hn := (Finset.prod_ne_zero_iff.mp hp) i (Finset.mem_univ i)
  have h0 : 0 ≤ shiftedSmoothSampleSum (a i) (S i) :=
    tsum_nonneg (fun k => (smoothProbabilityProfile_range _).1)
  exact lt_of_le_of_ne h0 hn.symm

theorem shiftedSmoothProductPMF_eq_independent {I : Type*} [Fintype I]
    (a S : I → ℝ) (hS : ∀ i, 0 < S i) (hZ : 0 < shiftedSmoothProductMass a S) :
    shiftedSmoothProductPMF a S hS hZ = independentProductPMF
      (fun i => shiftedSmoothCoefficientPMF (a i) (S i) (hS i)
        (shiftedSmoothProductMass_coordinate_pos a S hS hZ i)) := by
  ext x
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [shiftedSmoothProductPMF_toReal, independentProductPMF_toReal]
  simp_rw [shiftedSmoothCoefficientPMF_apply]
  rw [Finset.prod_div_distrib, ← shiftedSmoothProductMass_eq_prod a S hS]
  rfl

theorem shiftedSmoothProductPMF_base_cap {K I Y : Type*} [Fintype K] [Fintype I]
    (a S : Option K × I → ℝ) (hS : ∀ z, 0 < S z) (hZ : 0 < shiftedSmoothProductMass a S)
    (f : (Option K × I → ℤ) → Y)
    (hf : ∀ tail, Function.Injective (fun base => f (baseArrayJoin tail base)))
    (hbase : ∀ i, 8*(probabilityProfileLipschitz : ℝ) ≤ S (none,i)) (y : Y) :
    ((shiftedSmoothProductPMF a S hS hZ).map f y).toReal ≤ ∏ i, 2 / S (none,i) := by
  rw [shiftedSmoothProductPMF_eq_independent]
  apply independentProductPMF_base_cap _ f hf (fun i => 2 / S (none,i))
    (fun i => div_nonneg (by norm_num) (hS (none,i)).le)
  intro i k
  exact shiftedSmoothCoefficientPMF_le (a (none,i)) (hbase i) k

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

theorem smoothProbabilityProfile_inner_lower (x : ℝ) (hx : |x| ≤ 1 / 2) :
    (1 / 2 : ℝ) ≤ smoothProbabilityProfile x := by
  have hx' : probabilityProfileBump x = 1 := probabilityProfileBump.one_of_mem_closedBall
    (by simpa [probabilityProfileBump, Real.dist_eq] using hx)
  have hi := probabilityProfileBump.integral_le_measure_closedBall volume
  norm_num [probabilityProfileBump] at hi
  change (∫ y, probabilityProfileBump y) ≤ 3 / 2 at hi
  change (1 / 2 : ℝ) ≤ probabilityProfileBump x / ∫ y, probabilityProfileBump y
  rw [hx']
  apply (le_div_iff₀ probabilityProfileBump.integral_pos).mpr
  linarith

theorem shiftedSmoothCoefficientPMF_inner_lower (a : ℝ) {S : ℝ}
    (hscale : 8 * (probabilityProfileLipschitz : ℝ) ≤ S)
    (hS : 0 < S) (hZ : 0 < shiftedSmoothSampleSum a S) (k : ℤ)
    (hk : |(k : ℝ) - a| ≤ S / 2) :
    1 / (3 * S) ≤ (shiftedSmoothCoefficientPMF a S hS hZ k).toReal := by
  have hk' : |((k : ℝ) - a) / S| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hS]
    exact (div_le_iff₀ hS).mpr (by linarith)
  rw [shiftedSmoothCoefficientPMF_apply]
  have hp := smoothProbabilityProfile_inner_lower _ hk'
  have hb := (shiftedSmoothSampleSum_bounds a hscale).2
  apply (div_le_div_iff₀ (by positivity : 0 < 3 * S) hZ).mpr
  nlinarith

theorem shiftedSmoothProductPMF_inner_lower {I : Type*} [Fintype I]
    (a S : I → ℝ) (hS : ∀ i, 0 < S i) (hZ : 0 < shiftedSmoothProductMass a S)
    (hscale : ∀ i, 8 * (probabilityProfileLipschitz : ℝ) ≤ S i)
    (z : I → ℤ) (hz : ∀ i, |(z i : ℝ) - a i| ≤ S i / 2) :
    (∏ i, 1 / (3 * S i)) ≤ (shiftedSmoothProductPMF a S hS hZ z).toReal := by
  rw [shiftedSmoothProductPMF_eq_independent, independentProductPMF_toReal]
  apply Finset.prod_le_prod₀
  · intro i _
    exact div_nonneg zero_le_one (mul_nonneg (by norm_num) (hS i).le)
  · intro i _
    exact shiftedSmoothCoefficientPMF_inner_lower (a i) (hscale i) (hS i)
      (shiftedSmoothProductMass_coordinate_pos a S hS hZ i) (z i) (hz i)

theorem shiftedSmoothProductPMF_inner_mass {I : Type*} [Fintype I]
    (a S : I → ℝ) (hS : ∀ i, 0 < S i) (hZ : 0 < shiftedSmoothProductMass a S)
    (hscale : ∀ i, 8 * (probabilityProfileLipschitz : ℝ) ≤ S i)
    (z : I → ℤ) (hz : ∀ i, |(z i : ℝ) - a i| ≤ S i / 2) :
    1 ≤ (∏ i, 3 * S i) * (shiftedSmoothProductPMF a S hS hZ z).toReal := by
  have hprod : 0 < ∏ i, 3 * S i :=
    Finset.prod_pos (fun i _ => mul_pos (by norm_num) (hS i))
  have h := shiftedSmoothProductPMF_inner_lower a S hS hZ hscale z hz
  rw [Finset.prod_div_distrib] at h
  simp only [Finset.prod_const_one] at h
  exact (div_le_iff₀ hprod).mp h |>.trans_eq (mul_comm _ _)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem smoothProductPMF_eq_independent {I : Type*} [Fintype I]
    (S : I → ℝ) (hS : ∀ i, 0 < S i) :
    smoothProductPMF S hS = independentProductPMF (fun i => smoothCoefficientPMF (S i) (hS i)) := by
  ext z
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [smoothProductPMF_apply, independentProductPMF_toReal]

theorem smoothProductPMF_rows {J I : Type*} [Fintype J] [Fintype I]
    (S : J × I → ℝ) (hS : ∀ i, 0 < S i) :
    (smoothProductPMF S hS).map independentArrayRows =
      independentProductPMF (fun i => smoothProductPMF (fun j => S (j, i)) (fun j => hS (j, i))) := by
  simp only [smoothProductPMF_eq_independent]
  exact independentProductPMF_rows _

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

theorem shiftedSmoothProductMass_restrict_pos {A J : Type*} [Fintype A] [Fintype J]
    (e : A → J) (a S : J → ℝ) (hS : ∀ j, 0 < S j)
    (hZ : 0 < shiftedSmoothProductMass a S) :
    0 < shiftedSmoothProductMass (fun i => a (e i)) (fun i => S (e i)) := by
  rw [shiftedSmoothProductMass_eq_prod _ _ (fun i => hS (e i))]
  exact Finset.prod_pos (fun i _ => shiftedSmoothProductMass_coordinate_pos a S hS hZ (e i))

theorem shiftedSmoothProductPMF_selected_factorization
    {A J : Type*} [Fintype A] [Fintype J]
    (e : A ↪ J) (a S : J → ℝ) (hS : ∀ j, 0 < S j)
    (hZ : 0 < shiftedSmoothProductMass a S) :
    shiftedSmoothProductPMF a S hS hZ =
      (shiftedSmoothProductPMF
        (fun k : SelectedCoefficientComplement e => a k.val)
        (fun k : SelectedCoefficientComplement e => S k.val)
        (fun k => hS k.val)
        (shiftedSmoothProductMass_restrict_pos Subtype.val a S hS hZ)).bind
      (fun tail =>
        (shiftedSmoothProductPMF (fun i => a (e i)) (fun i => S (e i))
          (fun i => hS (e i)) (shiftedSmoothProductMass_restrict_pos e a S hS hZ)).map
          (selectedCoefficientJoin e (0 : ℤ) tail)) := by
  simp only [shiftedSmoothProductPMF_eq_independent]
  rw [Subsingleton.elim (unselectedColumnFintype e)
    (Subtype.fintype (fun j => j ∉ Set.range e))]
  exact independentProductPMF_selected_split e (0 : ℤ)
    (fun j => shiftedSmoothCoefficientPMF (a j) (S j) (hS j)
      (shiftedSmoothProductMass_coordinate_pos a S hS hZ j))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def smoothInputSplit {I J D X : Type*} (e : (I ⊕ J) ≃ D) (z : D → X) :
    (I → X) × (J → X) := (fun i => z (e (.inl i)), fun j => z (e (.inr j)))

def smoothInputJoin {I J D X : Type*} (e : (I ⊕ J) ≃ D) (p : (I → X) × (J → X)) : D → X :=
  fun d => Sum.elim p.1 p.2 (e.symm d)

theorem smoothInputSplit_join {I J D X : Type*} (e : (I ⊕ J) ≃ D) (p : (I → X) × (J → X)) :
    smoothInputSplit e (smoothInputJoin e p) = p := by
  ext <;> simp [smoothInputSplit, smoothInputJoin]

theorem smoothInputJoin_split {I J D X : Type*} (e : (I ⊕ J) ≃ D) (z : D → X) :
    smoothInputJoin e (smoothInputSplit e z) = z := by
  funext d
  obtain ⟨c, rfl⟩ := e.surjective d
  cases c <;> simp [smoothInputSplit, smoothInputJoin]

theorem smoothInputSplit_injective {I J D X : Type*} (e : (I ⊕ J) ≃ D) :
    Function.Injective (smoothInputSplit (X := X) e) := by
  intro x y h
  have h' := congrArg (smoothInputJoin e) h
  simpa only [smoothInputJoin_split] using h'

theorem smoothInputSplit_law {I J D : Type*} [Fintype I] [Fintype J] [Fintype D]
    (e : (I ⊕ J) ≃ D) (S : D → ℝ) (hS : ∀ d, 0 < S d)
    (hM : 0 < scaledInputMass (splitSmoothProductProfile J I)
      (fun i => S (e (.inl i))) (fun j => S (e (.inr j)))) :
    (smoothProductPMF S hS).map (smoothInputSplit e) =
      scaledInputPMF (splitSmoothProductProfile J I)
        (fun z => (splitSmoothProductProfile_range J I z).1)
        (fun i => S (e (.inl i))) (fun j => S (e (.inr j)))
        (fun i => hS (e (.inl i))) (fun j => hS (e (.inr j)))
        (splitSmoothProductProfile_zero_outside J I) hM := by
  ext p
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  nth_rw 1 [← smoothInputSplit_join e p]
  rw [pmf_map_injective_at _ _ (smoothInputSplit_injective e),
    scaledInputPMF_splitSmoothProductProfile, smoothProductPMF_apply,
    smoothProductPMF_apply, smoothProductPMF_apply]
  rw [← e.prod_comp]
  simp only [Fintype.prod_sum_type, smoothInputJoin, Equiv.symm_apply_apply, Sum.elim_inl,
    Sum.elim_inr]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem pmf_map_finite_expectation {X Y : Type*}
    (p : PMF X) (S : Finset X) (hp : ∀ x ∉ S, (p x).toReal = 0)
    (F : X → Y) (φ : Y → ℂ) :
    (∑' y, ((p.map F y).toReal : ℂ) * φ y) =
      ∑' x, ((p x).toReal : ℂ) * φ (F x) := by
  rw [pmf_image_finite_expectation p S hp F (S.image F)
    (fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩) φ]
  apply (hasSum_sum_of_ne_finset_zero _).tsum_eq
  intro y hy
  have hz : (p.map F y).toReal = 0 := by
    rw [pmf_map_finite_sum p S hp F]
    apply Finset.sum_eq_zero
    intro x hx
    have hxy : F x ≠ y := fun he => hy (Finset.mem_image.mpr ⟨x, hx, he⟩)
    simp only [hxy, ite_false, mul_zero]
  rw [hz, Complex.ofReal_zero, zero_mul]

theorem shiftedSmoothProductPMF_selected_marginal
    {A J : Type*} [Fintype A] [Fintype J]
    (e : A ↪ J) (a S : J → ℝ) (hS : ∀ j, 0 < S j)
    (hZ : 0 < shiftedSmoothProductMass a S) :
    (shiftedSmoothProductPMF a S hS hZ).map (fun z i => z (e i)) =
      shiftedSmoothProductPMF (fun i => a (e i)) (fun i => S (e i))
        (fun i => hS (e i)) (shiftedSmoothProductMass_restrict_pos e a S hS hZ) := by
  simp only [shiftedSmoothProductPMF_eq_independent]
  exact independentProductPMF_marginal _ e e.injective

theorem shiftedSmoothProductPMF_selected_map
    {A J Y : Type*} [Fintype A] [Fintype J]
    (e : A ↪ J) (a S : J → ℝ) (hS : ∀ j, 0 < S j)
    (hZ : 0 < shiftedSmoothProductMass a S) (f : (A → ℤ) → Y) :
    (shiftedSmoothProductPMF a S hS hZ).map (fun z => f (fun i => z (e i))) =
      (shiftedSmoothProductPMF (fun i => a (e i)) (fun i => S (e i))
        (fun i => hS (e i)) (shiftedSmoothProductMass_restrict_pos e a S hS hZ)).map f := by
  rw [← shiftedSmoothProductPMF_selected_marginal e a S hS hZ, PMF.map_comp]
  rfl

theorem shiftedSmoothProductPMF_selected_expectation
    {A J : Type*} [Fintype A] [Fintype J]
    (e : A ↪ J) (a S : J → ℝ) (hS : ∀ j, 0 < S j)
    (hZ : 0 < shiftedSmoothProductMass a S) (φ : (A → ℤ) → ℂ) :
    (∑' z, ((shiftedSmoothProductPMF a S hS hZ z).toReal : ℂ) *
      φ (fun i => z (e i))) =
      ∑' z, ((shiftedSmoothProductPMF (fun i => a (e i)) (fun i => S (e i))
        (fun i => hS (e i)) (shiftedSmoothProductMass_restrict_pos e a S hS hZ) z).toReal : ℂ) *
          φ z := by
  rw [← shiftedSmoothProductPMF_selected_marginal e a S hS hZ]
  exact (pmf_map_finite_expectation (shiftedSmoothProductPMF a S hS hZ)
    (rectangularWeightIndices a S 1) (shiftedSmoothProductPMF_toReal_zero_off a S hS hZ)
    (fun z i => z (e i)) φ).symm

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.MultiaffineOptionExpansion
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem multiaffineExpansion_affine {n : ℕ} (a b : Finset (Fin n) → ℝ)
    (x : Fin n → ℝ) (t : ℝ) :
    multiaffineExpansion (fun S => a S*t+b S) x =
      multiaffineExpansion a x*t + multiaffineExpansion b x := by
  unfold multiaffineExpansion
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _
  ring

theorem optionLinearCoefficient_squarefree {n : ℕ}
    (P : MvPolynomial (Option (Fin n)) ℝ) (hP : ∀ i, P.degreeOf i ≤ 1) (j : ℕ) :
    ∀ d ∈ ((MvPolynomial.optionEquivLeft ℝ (Fin n) P).coeff j).support,
      SquarefreeExponent d := by
  intro d hd i
  have hd' : d.optionElim j ∈ P.support :=
    (MvPolynomial.mem_support_coeff_optionEquivLeft ℝ).mp hd
  have h := (MvPolynomial.le_degreeOf_of_mem_support (some i) hd').trans (hP (some i))
  simpa using h

theorem multiaffineOption_eval {n : ℕ} (P : MvPolynomial (Option (Fin n)) ℝ)
    (hP : ∀ i, P.degreeOf i ≤ 1) (x : Fin n → ℝ) (t : ℝ) :
    MvPolynomial.eval (fun i => Option.elim i t x) P =
      multiaffineExpansion
        (fun S => P.coeff ((SquarefreeIndex.ofFinset S).val.optionElim 1)*t +
          P.coeff ((SquarefreeIndex.ofFinset S).val.optionElim 0)) x := by
  let Q := MvPolynomial.optionEquivLeft ℝ (Fin n) P
  have hQ : Q.natDegree ≤ 1 := by
    rw [MvPolynomial.natDegree_optionEquivLeft]
    exact hP none
  have he (j : ℕ) : MvPolynomial.eval x (Q.coeff j) =
      multiaffineExpansion (fun S => P.coeff ((SquarefreeIndex.ofFinset S).val.optionElim j)) x := by
    rw [squarefree_polynomial_eval (Q.coeff j) (optionLinearCoefficient_squarefree P hP j)]
    simp only [multiaffineExpansion, Q, MvPolynomial.optionEquivLeft_coeff_coeff]
  rw [MvPolynomial.optionEquivLeft_elim_eval, multiaffineExpansion_affine]
  change Polynomial.eval t (Polynomial.map (MvPolynomial.eval x) Q) = _
  rw [Polynomial.eq_X_add_C_of_natDegree_le_one hQ]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  rw [he 1, he 0]

theorem optionSquarefree_full_exponent {n : ℕ} :
    (SquarefreeIndex.ofFinset (Finset.univ : Finset (Fin n))).val.optionElim 1 =
      (SquarefreeIndex.ofFinset (Finset.univ : Finset (Option (Fin n)))).val := by
  ext i
  cases i <;> simp [SquarefreeIndex.ofFinset_apply]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.DualAdjointFiltration
noncomputable section
namespace OAI


namespace Erdos3

namespace NilpotentLieBCHGroup

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s : ℕ} {hL : LieModule.lowerCentralSeries ℚ L L s = ⊥}
  {hM : LieModule.lowerCentralSeries ℚ M M s = ⊥}

theorem map_dualAdjoint (φ : L →ₗ⁅ℚ⁆ M) (g : NilpotentLieBCHGroup L s hL) (x : L) :
    φ (dualAdjoint g x) = dualAdjoint (map (hM := hM) φ g) (φ x) :=
  dualLinearLift_adjoint hM ⊤ φ φ.toLinearMap (fun a b _ => φ.map_lie a b) g x (by trivial)

theorem dualAdjoint_eq_self_of_lie_eq_zero (g : NilpotentLieBCHGroup L s hL) (x : L)
    (hgx : ⁅g.coord, x⁆ = 0) : dualAdjoint g x = x := by
  have hc : Commute (dualConstantHom g) (dualTangentElement x) := by
    apply commute_of_lie_eq_zero
    change ⁅dualConstantLie g.coord, dualInfinitesimal x⁆ = 0
    rw [dualConstant_infinitesimal_lie, hgx, map_zero]
  apply dualTangentElement_injective (hnil := hL)
  rw [← dualAdjoint_spec, hc.eq, mul_assoc, mul_inv_cancel, mul_one]

theorem dualAdjoint_sub_mem_ideal (I : LieIdeal ℚ L) (g : NilpotentLieBCHGroup L s hL)
    (x : L) (hgx : ⁅g.coord, x⁆ ∈ I) : dualAdjoint g x - x ∈ I := by
  have hz : ⁅(quotientHom I g).coord, lieQuotientMap I x⁆ = 0 := by
    rw [quotientHom_coord, ← LieHom.map_lie]
    exact (lieQuotientMap_eq_zero I _).mpr hgx
  apply (lieQuotientMap_eq_zero I _).mp
  rw [map_sub, map_dualAdjoint (hM := lie_quotient_lowerCentralSeries_eq_bot hL I)]
  exact sub_eq_zero.mpr (dualAdjoint_eq_self_of_lie_eq_zero (quotientHom I g) _ hz)

end NilpotentLieBCHGroup

namespace NilpotentLieFiltration

open NilpotentLieBCHGroup

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ} (F : NilpotentLieFiltration L s)

theorem dualAdjoint_sub_mem_layer {i j : ℕ} (g : F.Group) (hg : g.coord ∈ F.layer i)
    (x : L) (hx : x ∈ F.layer j) : dualAdjoint g x - x ∈ F.layer (i + j) :=
  dualAdjoint_sub_mem_ideal (F.layerIdeal (i + j)) g x (F.lie_mem hg hx)

theorem dualAdjoint_mem_layer (j : ℕ) (g : F.Group) (x : L) (hx : x ∈ F.layer j) :
    dualAdjoint g x ∈ F.layer j := dualAdjoint_mem_ideal (F.layerIdeal j) g x hx

theorem dualAdjoint_sub_mem_next_layer (j : ℕ) (g : F.Group) (x : L) (hx : x ∈ F.layer j) :
    dualAdjoint g x - x ∈ F.layer (j + 1) := by
  have hg : g.coord ∈ F.layer 1 := by rw [F.one_eq_top]; trivial
  simpa only [Nat.add_comm 1 j] using F.dualAdjoint_sub_mem_layer g hg x hx

end NilpotentLieFiltration
end Erdos3

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.ShiftedProductCoordinateLaw
noncomputable section
namespace OAI


namespace Erdos3

open scoped Matrix

noncomputable def coefficientWeight {J : Type*} (f : (J → ℝ) → ℝ)
    (S : J → ℝ) (z : J → ℤ) : ℝ := f (fun j => (z j : ℝ) / S j)

noncomputable def coefficientWeightSum {J : Type*} (f : (J → ℝ) → ℝ) (S : J → ℝ) : ℝ :=
  ∑' z : J → ℤ, coefficientWeight f S z

theorem coefficientWeight_summable {J : Type*} [Fintype J]
    (f : (J → ℝ) → ℝ) (S : J → ℝ) (hS : ∀ j, 0 < S j)
    {R : ℝ} (hsupport : ∀ x, R < ‖x‖ → f x = 0) : Summable (coefficientWeight f S) := by
  convert rectangularWeight_summable f (fun _ => 0) S hS hsupport using 1
  funext z
  change f (fun j => (z j : ℝ) / S j) = f (rectangularLatticePoint (fun _ => 0) S z)
  congr 1
  funext j
  simp only [rectangularLatticePoint, sub_zero]

noncomputable def coefficientPMF {J : Type*} [Fintype J]
    (f : (J → ℝ) → ℝ) (hf : ∀ x, 0 ≤ f x) (S : J → ℝ) (hS : ∀ j, 0 < S j)
    {R : ℝ} (hsupport : ∀ x, R < ‖x‖ → f x = 0) (hZ : 0 < coefficientWeightSum f S) :
    PMF (J → ℤ) :=
  realWeightPMF (coefficientWeight f S) (fun _ => hf _)
    (coefficientWeight_summable f S hS hsupport) hZ

noncomputable def coefficientImagePMF {I J : Type*} [Fintype J]
    (A : Matrix I J ℤ) (f : (J → ℝ) → ℝ) (hf : ∀ x, 0 ≤ f x)
    (S : J → ℝ) (hS : ∀ j, 0 < S j) {R : ℝ}
    (hsupport : ∀ x, R < ‖x‖ → f x = 0) (hZ : 0 < coefficientWeightSum f S) : PMF (I → ℤ) :=
  (coefficientPMF f hf S hS hsupport hZ).map (fun z => A *ᵥ z)

theorem selectedCoefficientEquiv_normalize {I J : Type*} [Fintype I]
    (s : I ↪ J) (S : J → ℝ) (p : (UnselectedColumn s → ℤ) × (I → ℤ)) :
    selectedCoefficientEquiv s ℝ
      ((fun j => (p.1 j : ℝ) / S j.val), (fun i => (p.2 i : ℝ) / S (s i))) =
      fun j => (selectedCoefficientEquiv s ℤ p j : ℝ) / S j := by
  funext j
  obtain ⟨k, rfl⟩ := (selectedFreeFirstEquiv s).surjective j
  simp only [selectedCoefficientEquiv_apply, Equiv.symm_apply_apply]
  cases k <;> rfl

noncomputable def selectedIntegerCoefficientEquiv {I J : Type*} [Fintype I]
    (s : I ↪ J) : (I → ℤ) × (UnselectedColumn s → ℤ) ≃ (J → ℤ) :=
  (Equiv.prodComm _ _).trans (selectedCoefficientEquiv s ℤ)

theorem selectedIntegerCoefficient_weight {I J : Type*} [Fintype I]
    (s : I ↪ J) (f : (J → ℝ) → ℝ) (S : J → ℝ)
    (p : (I → ℤ) × (UnselectedColumn s → ℤ)) :
    coefficientWeight f S (selectedIntegerCoefficientEquiv s p) =
      scaledIntegerWeight (selectedCoefficientProfile s f)
        (fun i => S (s i)) (fun j => S j.val) p := by
  exact (congrArg f (selectedCoefficientEquiv_normalize s S (p.2, p.1))).symm

theorem selectedCoefficient_weight_sum {I J : Type*} [Fintype I] [Fintype J]
    (s : I ↪ J) (f : (J → ℝ) → ℝ) (S : J → ℝ) :
    scaledInputWeightSum (selectedCoefficientProfile s f)
      (fun i => S (s i)) (fun j => S j.val) = coefficientWeightSum f S := by
  rw [scaledInputWeightSum, coefficientWeightSum]
  simp only [← selectedIntegerCoefficient_weight]
  exact (selectedIntegerCoefficientEquiv s).tsum_eq _

theorem selectedCoefficient_weight_sum_pos {I J : Type*} [Fintype I] [Fintype J]
    (s : I ↪ J) (f : (J → ℝ) → ℝ) (S : J → ℝ) (hS : ∀ j, 0 < S j)
    (hM : 0 < scaledInputMass (selectedCoefficientProfile s f)
      (fun i => S (s i)) (fun j => S j.val)) : 0 < coefficientWeightSum f S := by
  rw [← selectedCoefficient_weight_sum s]
  exact scaledInputWeightSum_pos _ _ _ (fun i => hS (s i)) (fun j => hS j.val) hM

end Erdos3


namespace Erdos3

open MeasureTheory
open scoped Matrix

theorem dependentProductPMF_toMeasure {Q : Type*} [Fintype Q] {X : Q → Type*}
    [∀ q, Countable (X q)] [∀ q, MeasurableSpace (X q)] [∀ q, MeasurableSingletonClass (X q)]
    (p : ∀ q, PMF (X q)) :
    (dependentProductPMF p).toMeasure = Measure.pi (fun q => (p q).toMeasure) :=
  Measure.toPMF_toMeasure _

theorem dependentProductPMF_image_law {Q : Type*} [Fintype Q] {X Y : Q → Type*}
    [∀ q, Countable (X q)] [∀ q, MeasurableSpace (X q)] [∀ q, MeasurableSingletonClass (X q)]
    [∀ q, Countable (Y q)] [∀ q, MeasurableSpace (Y q)] [∀ q, MeasurableSingletonClass (Y q)]
    (p : ∀ q, PMF (X q)) (F : ∀ q, X q → Y q) (hF : ∀ q, Measurable (F q)) :
    (dependentProductPMF p).toMeasure.map (fun x q => F q (x q)) =
      (dependentProductPMF (fun q => (p q).map (F q))).toMeasure := by
  rw [dependentProductPMF_toMeasure, dependentProductPMF_toMeasure,
    Measure.pi_map_pi (fun q => (hF q).aemeasurable)]
  congr 1
  funext q
  exact PMF.toMeasure_map (F q) (p q) (hF q)

theorem jointCoefficientImage_law {Q : Type*} [Fintype Q] {I J : Q → Type*}
    [∀ q, Fintype (I q)] [∀ q, Fintype (J q)]
    (A : ∀ q, Matrix (I q) (J q) ℤ) (f : ∀ q, (J q → ℝ) → ℝ)
    (hf : ∀ q x, 0 ≤ f q x) (S : ∀ q, J q → ℝ) (hS : ∀ q j, 0 < S q j)
    (R : Q → ℝ) (hsupport : ∀ q x, R q < ‖x‖ → f q x = 0)
    (hZ : ∀ q, 0 < coefficientWeightSum (f q) (S q)) :
    (dependentProductPMF (fun q => coefficientPMF (f q) (hf q) (S q) (hS q)
      (hsupport q) (hZ q))).toMeasure.map (fun x q => A q *ᵥ x q) =
      (dependentProductPMF (fun q => coefficientImagePMF (A q) (f q) (hf q) (S q) (hS q)
        (hsupport q) (hZ q))).toMeasure :=
  dependentProductPMF_image_law _ _ (fun _ => measurable_of_countable _)

end Erdos3


namespace Erdos3

open scoped Matrix

theorem coefficientPMF_apply {J : Type*} [Fintype J]
    (f : (J → ℝ) → ℝ) (hf : ∀ x, 0 ≤ f x) (S : J → ℝ) (hS : ∀ j, 0 < S j)
    {R : ℝ} (hsupport : ∀ x, R < ‖x‖ → f x = 0) (hZ : 0 < coefficientWeightSum f S)
    (z : J → ℤ) :
    (coefficientPMF f hf S hS hsupport hZ z).toReal = coefficientWeight f S z / coefficientWeightSum f S :=
  realWeightPMF_apply _ _ _ _ z

theorem selectedCoefficient_input_law {I J : Type*} [Fintype I] [Fintype J]
    (s : I ↪ J) (f : (J → ℝ) → ℝ) (hf : ∀ x, 0 ≤ f x)
    (S : J → ℝ) (hS : ∀ j, 0 < S j) {R : ℝ}
    (hsupport : ∀ x, R < ‖x‖ → f x = 0)
    (hM : 0 < scaledInputMass (selectedCoefficientProfile s f)
      (fun i => S (s i)) (fun j => S j.val)) :
    (scaledInputPMF (selectedCoefficientProfile s f) (selectedCoefficientProfile_nonneg s hf)
      (fun i => S (s i)) (fun j => S j.val) (fun i => hS (s i)) (fun j => hS j.val)
      (selectedCoefficientProfile_zero_outside s hsupport) hM).map (selectedIntegerCoefficientEquiv s) =
    coefficientPMF f hf S hS hsupport (selectedCoefficient_weight_sum_pos s f S hS hM) := by
  ext z
  rw [pmf_map_equiv_apply]
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [scaledInputPMF_apply, coefficientPMF_apply, selectedCoefficient_weight_sum]
  rw [← selectedIntegerCoefficient_weight, Equiv.apply_symm_apply]

theorem selectedIntegerCoefficient_mulVec {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℤ) (s : I ↪ J) (p : (I → ℤ) × (UnselectedColumn s → ℤ)) :
    A *ᵥ selectedIntegerCoefficientEquiv s p =
      A.submatrix id s *ᵥ p.1 + remainingMatrixColumns A s *ᵥ p.2 := by
  have he : selectedIntegerCoefficientEquiv s p =
      Sum.elim p.1 p.2 ∘ (selectedColumnEquiv s).symm := by
    funext j
    change Sum.elim p.2 p.1 ((Equiv.sumComm _ _) ((selectedColumnEquiv s).symm j)) =
      Sum.elim p.1 p.2 ((selectedColumnEquiv s).symm j)
    cases (selectedColumnEquiv s).symm j <;> rfl
  rw [he]
  have hm := Matrix.submatrix_mulVec_equiv A (Sum.elim p.1 p.2) id (selectedColumnEquiv s)
  rw [← selectedMatrix_fromCols, Matrix.fromCols_mulVec] at hm
  exact hm.symm

theorem selectedCoefficient_image_law {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℤ) (s : I ↪ J) (f : (J → ℝ) → ℝ) (hf : ∀ x, 0 ≤ f x)
    (S : J → ℝ) (hS : ∀ j, 0 < S j) {R : ℝ}
    (hsupport : ∀ x, R < ‖x‖ → f x = 0)
    (hM : 0 < scaledInputMass (selectedCoefficientProfile s f)
      (fun i => S (s i)) (fun j => S j.val)) :
    integerImagePMF (A.submatrix id s) (remainingMatrixColumns A s)
      (selectedCoefficientProfile s f) (selectedCoefficientProfile_nonneg s hf)
      (fun i => S (s i)) (fun j => S j.val) (fun i => hS (s i)) (fun j => hS j.val)
      (selectedCoefficientProfile_zero_outside s hsupport) hM =
    coefficientImagePMF A f hf S hS hsupport (selectedCoefficient_weight_sum_pos s f S hS hM) := by
  unfold coefficientImagePMF
  rw [← selectedCoefficient_input_law s f hf S hS hsupport hM, PMF.map_comp]
  unfold integerImagePMF
  congr 1
  funext p
  exact (selectedIntegerCoefficient_mulVec A s p).symm

end Erdos3


namespace Erdos3

open MeasureTheory
open scoped BigOperators

def spatialCoordinateArrayEquiv (K X : Type*) : (K × X → ℤ) ≃ (X → K → ℤ) where
  toFun z x k := z (k, x)
  invFun z p := z p.2 p.1
  left_inv _ := rfl
  right_inv _ := rfl

theorem shiftedSmoothProductMass_grouped {K X : Type*} [Fintype K] [Fintype X]
    (a S : K × X → ℝ) (hS : ∀ z, 0 < S z) :
    shiftedSmoothProductMass a S =
      ∏ x, shiftedSmoothProductMass (fun k => a (k, x)) (fun k => S (k, x)) := by
  rw [shiftedSmoothProductMass_eq_prod a S hS]
  simp_rw [shiftedSmoothProductMass_eq_prod _ _ (fun k => hS (k, _))]
  rw [Fintype.prod_prod_type]
  exact Finset.prod_comm

theorem shiftedSmoothProductMass_slice_pos {K X : Type*} [Fintype K] [Fintype X]
    (a S : K × X → ℝ) (hS : ∀ z, 0 < S z)
    (hZ : 0 < shiftedSmoothProductMass a S) (x : X) :
    0 < shiftedSmoothProductMass (fun k => a (k, x)) (fun k => S (k, x)) := by
  rw [shiftedSmoothProductMass_eq_prod _ _ (fun k => hS (k, x))]
  exact Finset.prod_pos (fun k _ => shiftedSmoothProductMass_coordinate_pos a S hS hZ (k, x))

theorem shiftedSmoothProductPMF_grouped {K X : Type*} [Fintype K] [Fintype X]
    (a S : K × X → ℝ) (hS : ∀ z, 0 < S z) (hZ : 0 < shiftedSmoothProductMass a S) :
    (shiftedSmoothProductPMF a S hS hZ).map (spatialCoordinateArrayEquiv K X) =
      dependentProductPMF (fun x => shiftedSmoothProductPMF
        (fun k => a (k, x)) (fun k => S (k, x)) (fun k => hS (k, x))
        (shiftedSmoothProductMass_slice_pos a S hS hZ x)) := by
  ext z
  have hm := pmf_map_injective_at (shiftedSmoothProductPMF a S hS hZ)
    (spatialCoordinateArrayEquiv K X) (spatialCoordinateArrayEquiv K X).injective
    ((spatialCoordinateArrayEquiv K X).symm z)
  rw [Equiv.apply_symm_apply] at hm
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [hm, shiftedSmoothProductPMF_toReal, dependentProductPMF_apply, ENNReal.toReal_prod]
  simp_rw [shiftedSmoothProductPMF_toReal]
  rw [Finset.prod_div_distrib, shiftedSmoothProductMass_grouped a S hS]
  congr 1
  simp only [rectangularWeight, smoothProductProfile, rectangularLatticePoint,
    spatialCoordinateArrayEquiv, Equiv.coe_fn_symm_mk, Fintype.prod_prod_type]
  exact Finset.prod_comm

theorem shiftedSmoothProductPMF_grouped_expectation {K X : Type*} [Fintype K] [Fintype X]
    (a S : K × X → ℝ) (hS : ∀ z, 0 < S z) (hZ : 0 < shiftedSmoothProductMass a S)
    (φ : (K × X → ℤ) → ℂ) :
    (∑' z, ((shiftedSmoothProductPMF a S hS hZ z).toReal : ℂ) * φ z) =
      ∑' z, ((dependentProductPMF (fun x => shiftedSmoothProductPMF
        (fun k => a (k, x)) (fun k => S (k, x)) (fun k => hS (k, x))
        (shiftedSmoothProductMass_slice_pos a S hS hZ x)) z).toReal : ℂ) *
          φ ((spatialCoordinateArrayEquiv K X).symm z) := by
  rw [← shiftedSmoothProductPMF_grouped a S hS hZ,
    pmf_map_injective_expectation _ _ (spatialCoordinateArrayEquiv K X).injective]
  simp only [Equiv.symm_apply_apply]

theorem dependentProductPMF_map_of_image_law {Q : Type*} [Fintype Q] {X Y : Q → Type*}
    [∀ q, Countable (X q)] [∀ q, MeasurableSpace (X q)] [∀ q, MeasurableSingletonClass (X q)]
    [∀ q, Countable (Y q)] [∀ q, MeasurableSpace (Y q)] [∀ q, MeasurableSingletonClass (Y q)]
    (p : ∀ q, PMF (X q)) (F : ∀ q, X q → Y q) :
    (dependentProductPMF p).map (fun x q => F q (x q)) =
      dependentProductPMF (fun q => (p q).map (F q)) := by
  let f : (∀ q, X q) → (∀ q, Y q) := fun x q => F q (x q)
  have h : (dependentProductPMF p).toMeasure.map f =
      (dependentProductPMF (fun q => (p q).map (F q))).toMeasure :=
    dependentProductPMF_image_law p F (fun _ => measurable_of_countable _)
  rw [PMF.toMeasure_map f (dependentProductPMF p) (measurable_of_countable f)] at h
  exact PMF.toMeasure_injective h

end Erdos3

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.MultiaffinePolynomialBias
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical
open CircleFourier

theorem norm_real_phase_double_mean_le_one {X Y : Type*}
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] (F : X → Y → ℝ) :
    ‖𝔼 x, 𝔼 y, character (F x y : CircleFourier.Circle)‖ ≤ 1 := by
  calc
    _ ≤ 𝔼 x, ‖𝔼 y, character (F x y : CircleFourier.Circle)‖ :=
      RCLike.norm_expect_le (K := ℂ)
    _ ≤ 𝔼 x, 𝔼 y, ‖character (F x y : CircleFourier.Circle)‖ :=
      Finset.expect_le_expect (fun x _ => RCLike.norm_expect_le (K := ℂ))
    _ = 1 := by simp

theorem multiaffine_polynomial_bias {n : ℕ} (P : MvPolynomial (Option (Fin n)) ℝ)
    (hP : ∀ i, P.degreeOf i ≤ 1) (N : Fin n → ℕ) (M : ℕ)
    (u : Fin n → ℝ) (w : ℝ) {ζ : ℝ} (hζ : 0 < ζ)
    (hN : ∀ i, multiaffineBiasBudget n ζ ≤ N i)
    (hM : multiaffineBiasBudget n ζ ≤ M)
    (hbias : ζ ≤ ‖𝔼 x : (∀ i, Fin (N i)), 𝔼 t : Fin M,
      character ((MvPolynomial.eval
        (fun i => Option.elim i (w+(t.val : ℝ)) (fun j => u j+((x j).val : ℝ))) P : ℝ) :
        CircleFourier.Circle)‖) :
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ multiaffineBiasBudget n ζ ∧
      ∃ m : ℤ, |P.coeff (SquarefreeIndex.ofFinset (Finset.univ : Finset (Option (Fin n)))).val-
        (m : ℝ)/q| ≤ multiaffineBiasBudget n ζ / ((M : ℝ)*∏ i, (N i : ℝ)) := by
  have hQ := multiaffineBiasBudget_pos n hζ
  have hNp : ∀ i, 0 < N i := fun i => by exact_mod_cast hQ.trans_le (hN i)
  have hMp : 0 < M := by exact_mod_cast hQ.trans_le hM
  let : ∀ i, Nonempty (Fin (N i)) := fun i => ⟨⟨0, hNp i⟩⟩
  let : Nonempty (Fin M) := ⟨⟨0,hMp⟩⟩
  have hζ1 : ζ ≤ 1 := hbias.trans (norm_real_phase_double_mean_le_one _)
  let a := fun S : Finset (Fin n) => P.coeff ((SquarefreeIndex.ofFinset S).val.optionElim 1)
  let b := fun S : Finset (Fin n) => P.coeff ((SquarefreeIndex.ofFinset S).val.optionElim 0)
  have hphase (x : ∀ i, Fin (N i)) (t : Fin M) :
      character ((MvPolynomial.eval
        (fun i => Option.elim i (w+(t.val : ℝ)) (fun j => u j+((x j).val : ℝ))) P : ℝ) :
        CircleFourier.Circle) = multiaffineIntervalPhase a b u w x t := by
    rw [multiaffineOption_eval P hP]
    rfl
  simp_rw [hphase] at hbias
  have h := multiaffine_bias_approximation N M a b u w hζ hζ1 hN hM hbias
  simpa only [a, optionSquarefree_full_exponent] using h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.FilteredAdjointFirstBracket
noncomputable section
namespace OAI

section

namespace Erdos3

namespace NilpotentAlgebraFiltration

variable {A : Type*} [Ring A] [Algebra ℚ A] (F : NilpotentAlgebraFiltration A 2)

theorem mul_eq_zero_of_degrees {i j : ℕ} {a b : A}
    (ha : a ∈ F.layer i) (hb : b ∈ F.layer j) (hij : 3 ≤ i + j) : a * b = 0 := by
  have h := F.antitone hij (F.mul_mem ha hb)
  simpa only [F.terminal, Submodule.mem_bot] using h

theorem exp_eq_quadratic {a : A} (ha : a ∈ F.layer 1) :
    IsNilpotent.exp a = 1 + a + (1 / 2 : ℚ) • a ^ 2 := by
  rw [IsNilpotent.exp_eq_sum (F.pow_eq_zero le_rfl ha)]
  norm_num [Finset.sum_range_succ]

theorem nilpotentBCH_eq_quadratic {a b : A} (ha : a ∈ F.layer 1)
    (hb : b ∈ F.layer 1) :
    nilpotentBCH a b = a + b + (1 / 2 : ℚ) • (a * b - b * a) := by
  have ha2 : a ^ 2 ∈ F.layer 2 := by simpa using F.pow_mem ha 2
  have hb2 : b ^ 2 ∈ F.layer 2 := by simpa using F.pow_mem hb 2
  have hab2 := F.mul_eq_zero_of_degrees ha hb2 (by decide)
  have ha2b := F.mul_eq_zero_of_degrees ha2 hb (by decide)
  have ha2b2 := F.mul_eq_zero_of_degrees ha2 hb2 (by decide)
  let q := (1 / 2 : ℚ) • a ^ 2 + a * b + (1 / 2 : ℚ) • b ^ 2
  have hq : q ∈ F.layer 2 :=
    (F.layer 2).add_mem ((F.layer 2).add_mem ((F.layer 2).smul_mem _ ha2)
      (F.mul_mem ha hb)) ((F.layer 2).smul_mem _ hb2)
  have hab : a + b ∈ F.layer 1 := (F.layer 1).add_mem ha hb
  have hp : IsNilpotent.exp a * IsNilpotent.exp b - 1 = a + b + q := by
    rw [F.exp_eq_quadratic ha, F.exp_eq_quadratic hb]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      hab2, ha2b, ha2b2, smul_zero]
    dsimp [q]
    module
  have hq1 : q ∈ F.layer 1 := F.antitone (by decide) hq
  have hp2 : (a + b + q) ^ 2 = (a + b) ^ 2 := by
    rw [pow_two, add_mul (a + b) q (a + b + q),
      mul_add (a + b) (a + b) q, mul_add q (a + b) q,
      F.mul_eq_zero_of_degrees hab hq (by decide),
      F.mul_eq_zero_of_degrees hq hab (by decide),
      F.mul_eq_zero_of_degrees hq hq (by decide)]
    simp only [add_zero, pow_two]
  rw [nilpotentBCH, hp,
    nilpotentLog_eq_sum (F.pow_eq_zero le_rfl ((F.layer 1).add_mem hab hq1))]
  norm_num [Finset.sum_range_succ, hp2]
  dsimp [q]
  simp only [pow_two, add_mul, mul_add, smul_add, smul_sub]
  module

end NilpotentAlgebraFiltration

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]
attribute [local instance] LieRing.ofAssociativeRing

theorem lieBCH_eq_quadratic_of_step_two {s : ℕ} (hs : 2 ≤ s)
    (hnil : LieModule.lowerCentralSeries ℚ L L 2 = ⊥) (a b : L) :
    lieBCH s a b = a + b + (1 / 2 : ℚ) • ⁅a, b⁆ := by
  let x : Fin 2 → FreeLieAlgebra ℚ (Fin 2) := FreeLieAlgebra.of ℚ
  let F := truncatedSeriesFiltration (A := FreeAlgebra ℚ (Fin 2)) 2
  have hx (i : Fin 2) : scaledFreeGenerator 2 i ∈ F.layer 1 :=
    scaledFreeGenerator_mem_layer 2 i
  have h : scaledFreeLieEval 2 (lieBCH s (x 0) (x 1)) =
      scaledFreeLieEval 2 (x 0 + x 1 + (1 / 2 : ℚ) • ⁅x 0, x 1⁆) := by
    simp only [map_lieBCH, map_add, map_smul, LieHom.map_lie, x, scaledFreeLieEval_of]
    rw [(F.extend hs).lieBCH_eq (hx 0) (hx 1)]
    exact F.nilpotentBCH_eq_quadratic (hx 0) (hx 1)
  have he := lie_lift_eq_of_scaledFreeLieEval_eq ![a, b] hnil h
  simpa only [map_lieBCH, map_add, map_smul, LieHom.map_lie, x,
    FreeLieAlgebra.lift_of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using he

end Erdos3

end

section

namespace Erdos3

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

def centralPairSpan (a b : L) : Submodule ℚ L :=
  Submodule.span ℚ {a, b, ⁅a, b⁆}

theorem centralPairSpan_lie_mem (a b : L) (ha : ⁅a, ⁅a, b⁆⁆ = 0)
    (hb : ⁅b, ⁅a, b⁆⁆ = 0) {x y : L}
    (hx : x ∈ centralPairSpan a b) (hy : y ∈ centralPairSpan a b) :
    ⁅x, y⁆ ∈ Submodule.span ℚ {⁅a, b⁆} := by
  let W := Submodule.span ℚ {⁅a, b⁆}
  have hc : ⁅a, b⁆ ∈ W := Submodule.subset_span (by simp)
  have hba : ⁅b, a⁆ = -⁅a, b⁆ := (lie_skew b a).symm
  have hca : ⁅⁅a, b⁆, a⁆ = 0 := by rw [← lie_skew ⁅a, b⁆ a, ha, neg_zero]
  have hcb : ⁅⁅a, b⁆, b⁆ = 0 := by rw [← lie_skew ⁅a, b⁆ b, hb, neg_zero]
  change x ∈ Submodule.span ℚ {a, b, ⁅a, b⁆} at hx
  change y ∈ Submodule.span ℚ {a, b, ⁅a, b⁆} at hy
  change ⁅x, y⁆ ∈ W
  induction hx using Submodule.span_induction generalizing y with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        try simp only [lie_self, ha, hb, hba, hca, hcb]
      all_goals first | exact W.zero_mem | exact hc | exact W.neg_mem hc
    | zero => simpa only [lie_zero] using W.zero_mem
    | add y z _ _ hy hz => simpa only [lie_add] using W.add_mem hy hz
    | smul r y _ hy => simpa only [lie_smul] using W.smul_mem r hy
  | zero => simpa only [zero_lie] using W.zero_mem
  | add x z _ _ hx hz => simpa only [add_lie] using W.add_mem (hx hy) (hz hy)
  | smul r x _ hx => simpa only [smul_lie] using W.smul_mem r (hx hy)

theorem centralPairSpan_lie_eq_zero (a b : L) (ha : ⁅a, ⁅a, b⁆⁆ = 0)
    (hb : ⁅b, ⁅a, b⁆⁆ = 0) {x y : L}
    (hx : x ∈ centralPairSpan a b) (hy : y ∈ Submodule.span ℚ {⁅a, b⁆}) :
    ⁅x, y⁆ = 0 := by
  have hc : ⁅x, ⁅a, b⁆⁆ = 0 := by
    change x ∈ Submodule.span ℚ {a, b, ⁅a, b⁆} at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact lie_self _
    | zero => exact zero_lie _
    | add x y _ _ hx hy => rw [add_lie, hx, hy, add_zero]
    | smul r x _ hx => rw [smul_lie, hx, smul_zero]
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [lie_smul, hc, smul_zero]

def centralPairSubalgebra (a b : L) (ha : ⁅a, ⁅a, b⁆⁆ = 0)
    (hb : ⁅b, ⁅a, b⁆⁆ = 0) : LieSubalgebra ℚ L :=
  { centralPairSpan a b with
    lie_mem' := fun hx hy =>
      (Submodule.span_mono (by simp)) (centralPairSpan_lie_mem a b ha hb hx hy) }

theorem centralPairSubalgebra_step_two (a b : L) (ha : ⁅a, ⁅a, b⁆⁆ = 0)
    (hb : ⁅b, ⁅a, b⁆⁆ = 0) :
    let K := centralPairSubalgebra a b ha hb
    LieModule.lowerCentralSeries ℚ K K 2 = ⊥ := by
  intro K
  have hcenter : LieModule.lowerCentralSeries ℚ K K 1 ≤ LieAlgebra.center ℚ K := by
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_le_iff]
    intro x _ y _
    rw [LieModule.mem_maxTrivSubmodule]
    intro z
    apply Subtype.ext
    exact centralPairSpan_lie_eq_zero a b ha hb z.property
      (centralPairSpan_lie_mem a b ha hb x.property y.property)
  apply bot_unique
  rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_le_iff]
  intro x _ y hy
  exact (LieSubmodule.mem_bot _).mpr ((hcenter hy) x)

theorem lieBCH_eq_quadratic_of_central_commutator {s : ℕ} (hs : 2 ≤ s)
    (a b : L) (ha : ⁅a, ⁅a, b⁆⁆ = 0) (hb : ⁅b, ⁅a, b⁆⁆ = 0) :
    lieBCH s a b = a + b + (1 / 2 : ℚ) • ⁅a, b⁆ := by
  let K := centralPairSubalgebra a b ha hb
  have haK : a ∈ K := Submodule.subset_span (by simp)
  have hbK : b ∈ K := Submodule.subset_span (by simp)
  have h := congrArg K.incl (lieBCH_eq_quadratic_of_step_two hs
    (centralPairSubalgebra_step_two a b ha hb) (⟨a, haK⟩ : K) (⟨b, hbK⟩ : K))
  simp only [map_lieBCH, map_add, map_smul, LieHom.map_lie] at h
  exact h

theorem lieBCH_conjugation_of_central_commutator {s : ℕ} (hs : 2 ≤ s)
    (a b : L) (ha : ⁅a, ⁅a, b⁆⁆ = 0) (hb : ⁅b, ⁅a, b⁆⁆ = 0) :
    lieBCH s (lieBCH s a b) (-a) = b + ⁅a, b⁆ := by
  have hba : ⁅b, a⁆ = -⁅a, b⁆ := (lie_skew b a).symm
  have hca : ⁅⁅a, b⁆, a⁆ = 0 := by rw [← lie_skew ⁅a, b⁆ a, ha, neg_zero]
  have hc : ⁅a + b + (1 / 2 : ℚ) • ⁅a, b⁆, -a⁆ = ⁅a, b⁆ := by
    simp only [add_lie, lie_neg, lie_self, smul_lie, hca,
      smul_zero, hba, neg_neg, zero_add, add_zero]
  have hu : ⁅a + b + (1 / 2 : ℚ) • ⁅a, b⁆, ⁅a, b⁆⁆ = 0 := by
    simp only [add_lie, ha, hb, smul_lie, lie_self, smul_zero, add_zero]
  rw [lieBCH_eq_quadratic_of_central_commutator hs a b ha hb,
    lieBCH_eq_quadratic_of_central_commutator hs _ _
      (by rw [hc, hu]) (by rw [hc, neg_lie, ha, neg_zero]), hc]
  module

theorem lieBCH_conjugation_sub_mem {s : ℕ} (hs : 2 ≤ s) (I : LieIdeal ℚ L)
    (a b : L) (ha : ⁅a, ⁅a, b⁆⁆ ∈ I) (hb : ⁅b, ⁅a, b⁆⁆ ∈ I) :
    lieBCH s (lieBCH s a b) (-a) - (b + ⁅a, b⁆) ∈ I := by
  apply (lieQuotientMap_eq_zero I _).mp
  rw [map_sub, map_add, map_lieBCH, map_lieBCH, map_neg, LieHom.map_lie]
  apply sub_eq_zero.mpr
  apply lieBCH_conjugation_of_central_commutator hs
  · rw [← LieHom.map_lie, ← LieHom.map_lie]
    exact (lieQuotientMap_eq_zero I _).mpr ha
  · rw [← LieHom.map_lie, ← LieHom.map_lie]
    exact (lieQuotientMap_eq_zero I _).mpr hb

end Erdos3

end

section

namespace Erdos3

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

noncomputable def dualBaseSubalgebra (U : LieSubalgebra ℚ L) :
    LieSubalgebra ℚ (DualLieAlgebra L) :=
  dualInvariantSubalgebra U ⊤ (fun _ _ _ _ => trivial)

noncomputable def dualInvariantTangentIdeal (U : LieSubalgebra ℚ L) (V : Submodule ℚ L)
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V) : LieIdeal ℚ (dualBaseSubalgebra U) :=
  { (dualBaseLinear.comp (dualBaseSubalgebra U).incl.toLinearMap).ker ⊓
      V.comap (dualTangentLinear.comp (dualBaseSubalgebra U).incl.toLinearMap) with
    lie_mem := by
      intro x y hy
      change dualBaseLinear ⁅x.val, y.val⁆ = 0 ∧ dualTangentLinear ⁅x.val, y.val⁆ ∈ V
      change dualBaseLinear y.val = 0 ∧ dualTangentLinear y.val ∈ V at hy
      simp only [dualBaseLinear_lie, dualTangentLinear_lie, hy.1, lie_zero, add_zero]
      exact ⟨trivial, hUV _ x.property.1 _ hy.2⟩ }

@[simp] theorem mem_dualInvariantTangentIdeal (U : LieSubalgebra ℚ L)
    (V : Submodule ℚ L) (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V)
    (z : dualBaseSubalgebra U) :
    z ∈ dualInvariantTangentIdeal U V hUV ↔
      dualBaseLinear z.val = 0 ∧ dualTangentLinear z.val ∈ V := Iff.rfl

namespace NilpotentLieBCHGroup

variable {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem dualAdjoint_eq_add_lie (hs : 2 ≤ s)
    (g : NilpotentLieBCHGroup L s hnil) (x : L) (hgx : ⁅g.coord, ⁅g.coord, x⁆⁆ = 0) :
    dualAdjoint g x = x + ⁅g.coord, x⁆ := by
  change dualTangentLinear
    (lieBCH s (lieBCH s (dualConstantLie g.coord) (dualInfinitesimal x))
      (-dualConstantLie g.coord)) = _
  rw [lieBCH_conjugation_of_central_commutator hs _ _
    (by rw [dualConstant_infinitesimal_lie, dualConstant_infinitesimal_lie, hgx, map_zero])
    (by rw [dualConstant_infinitesimal_lie, dualInfinitesimal_lie]),
    dualConstant_infinitesimal_lie, map_add, dualTangentLinear_infinitesimal,
    dualTangentLinear_infinitesimal]

theorem dualAdjoint_sub_first_bracket_mem (hs : 2 ≤ s)
    (U : LieSubalgebra ℚ L) (V : Submodule ℚ L)
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V)
    (g : NilpotentLieBCHGroup L s hnil) (hg : g.coord ∈ U) (x : L)
    (hgx : ⁅g.coord, ⁅g.coord, x⁆⁆ ∈ V) :
    dualAdjoint g x - (x + ⁅g.coord, x⁆) ∈ V := by
  let S := dualBaseSubalgebra U
  let I := dualInvariantTangentIdeal U V hUV
  let a : S := ⟨dualConstantLie g.coord, by
    change dualBaseLinear (dualConstantLie g.coord) ∈ U ∧ _
    exact ⟨by simpa only [dualBaseLinear_constant] using hg, by trivial⟩⟩
  let b : S := ⟨dualInfinitesimal x, by
    change dualBaseLinear (dualInfinitesimal x) ∈ U ∧ _
    exact ⟨by simpa only [dualBaseLinear_infinitesimal] using U.zero_mem, by trivial⟩⟩
  have ha : ⁅a, ⁅a, b⁆⁆ ∈ I := by
    change dualBaseLinear ⁅dualConstantLie g.coord,
        ⁅dualConstantLie g.coord, dualInfinitesimal x⁆⁆ = 0 ∧
      dualTangentLinear ⁅dualConstantLie g.coord,
        ⁅dualConstantLie g.coord, dualInfinitesimal x⁆⁆ ∈ V
    rw [dualConstant_infinitesimal_lie, dualConstant_infinitesimal_lie,
      dualBaseLinear_infinitesimal, dualTangentLinear_infinitesimal]
    exact ⟨rfl, hgx⟩
  have hb : ⁅b, ⁅a, b⁆⁆ ∈ I := by
    have he : ⁅b, ⁅a, b⁆⁆ = 0 := by
      apply Subtype.ext
      change ⁅dualInfinitesimal x, ⁅dualConstantLie g.coord, dualInfinitesimal x⁆⁆ = 0
      rw [dualConstant_infinitesimal_lie, dualInfinitesimal_lie]
    rw [he]
    exact I.zero_mem
  have h := (lieBCH_conjugation_sub_mem hs I a b ha hb).2
  change dualTangentLinear (S.incl
    (lieBCH s (lieBCH s a b) (-a) - (b + ⁅a, b⁆))) ∈ V at h
  simp only [map_sub, map_add, map_lieBCH, map_neg, LieHom.map_lie] at h
  change dualTangentLinear
      (lieBCH s (lieBCH s (dualConstantLie g.coord) (dualInfinitesimal x))
        (-dualConstantLie g.coord)) -
    (dualTangentLinear (dualInfinitesimal x) +
      dualTangentLinear ⁅dualConstantLie g.coord, dualInfinitesimal x⁆) ∈ V at h
  simp only [dualConstant_infinitesimal_lie, dualTangentLinear_infinitesimal] at h
  exact h

theorem dualAdjoint_current_bracket_relation (hs : 2 ≤ s)
    (U : LieSubalgebra ℚ L) (V : Submodule ℚ L)
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V)
    (g : NilpotentLieBCHGroup L s hnil) (hg : g.coord ∈ U) (r k p : L)
    (hr : ⁅g.coord, r - k⁆ ∈ V) (hp : ⁅g.coord - p, k⁆ ∈ V)
    (hk : ⁅g.coord, ⁅g.coord, k⁆⁆ ∈ V) :
    ⁅p, k⁆ - (dualAdjoint g r - r) ∈ V := by
  have hdouble : ⁅g.coord, ⁅g.coord, r⁆⁆ ∈ V := by
    have h := V.add_mem (hUV _ hg _ hr) hk
    simp only [lie_sub] at h
    simpa only [sub_add_cancel] using h
  have hmain := dualAdjoint_sub_first_bracket_mem hs U V hUV g hg r hdouble
  have hdelta : ⁅g.coord, r⁆ - ⁅p, k⁆ ∈ V := by
    have h := V.add_mem hr hp
    simp only [lie_sub, sub_lie] at h
    convert h using 1; abel
  convert V.neg_mem (V.add_mem hmain hdelta) using 1; abel

end NilpotentLieBCHGroup

namespace NilpotentLieFiltration

open NilpotentLieBCHGroup

variable {s : ℕ} (F : NilpotentLieFiltration L s)

theorem dualAdjoint_sub_first_bracket_mem_layer (hs : 2 ≤ s) {i j : ℕ}
    (g : F.Group) (hg : g.coord ∈ F.layer i) (x : L) (hx : x ∈ F.layer j) :
    dualAdjoint g x - (x + ⁅g.coord, x⁆) ∈ F.layer (2 * i + j) := by
  apply dualAdjoint_sub_first_bracket_mem hs ⊤ (F.layerIdeal (2 * i + j)).toSubmodule
    (fun _ _ _ hv => (F.layerIdeal _).lie_mem hv) g (by trivial) x
  change ⁅g.coord, ⁅g.coord, x⁆⁆ ∈ F.layer (2 * i + j)
  simpa only [two_mul, Nat.add_assoc] using F.lie_mem hg (F.lie_mem hg hx)

end NilpotentLieFiltration
end Erdos3

end

section

namespace Erdos3

open VectorPolynomial
open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

noncomputable def polynomialDualEval : VectorPolynomial Unit ℚ L →ₗ⁅ℚ⁆ DualLieAlgebra L where
  toLinearMap := (MvPolynomial.aeval (fun _ : Unit => (DualNumber.eps : DualNumber ℚ))).toLinearMap.rTensor L
  map_lie' {p q} := by
    let e : VectorPolynomial Unit ℚ L →ₗ[ℚ] DualLieAlgebra L :=
      (MvPolynomial.aeval (fun _ : Unit => (DualNumber.eps : DualNumber ℚ))).toLinearMap.rTensor L
    change e ⁅p, q⁆ = ⁅e p, e q⁆
    induction p using TensorProduct.inductionOn with
    | tmul a x =>
      induction q using TensorProduct.inductionOn with
      | tmul b y =>
        simp only [e, LieAlgebra.ExtendScalars.bracket_tmul, LinearMap.rTensor_tmul,
          AlgHom.toLinearMap_apply, map_mul]
      | add q q' hq hq' =>
        simp only [LieRing.lie_add, map_add, hq, hq']
        exact (LieRing.lie_add (e (a ⊗ₜ[ℚ] x)) (e q) (e q')).symm
    | add p p' hp hp' =>
      simp only [LieRing.add_lie, map_add, hp, hp']
      exact (LieRing.add_lie (e p) (e p') (e q)).symm

theorem polynomialDualEval_constant (x : L) :
    polynomialDualEval (monomial (0 : Unit →₀ ℕ) x) = dualConstantLie x := by
  change MvPolynomial.aeval (fun _ : Unit => (DualNumber.eps : DualNumber ℚ))
    (1 : MvPolynomial Unit ℚ) ⊗ₜ[ℚ] x = _
  rw [map_one]
  rfl

theorem polynomialDualEval_linear (x : L) :
    polynomialDualEval (monomial (Finsupp.single () 1) x) = dualInfinitesimal x := by
  change MvPolynomial.aeval (fun _ : Unit => (DualNumber.eps : DualNumber ℚ))
    (MvPolynomial.X ()) ⊗ₜ[ℚ] x = _
  rw [MvPolynomial.aeval_X]
  rfl

namespace NilpotentLieBCHGroup

variable {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem conjugation_polynomial (g : NilpotentLieBCHGroup L s hnil) (x : L) :
    lieBCH s (lieBCH s (monomial (R := ℚ) (0 : Unit →₀ ℕ) g.coord)
      (monomial (Finsupp.single () 1) x)) (-monomial 0 g.coord) =
        monomial (Finsupp.single () 1) (conjugationCoord g x) := by
  apply sub_eq_zero.mp
  apply eq_zero_of_eval_zero
  intro a
  simp only [map_sub, eval_lieBCH, map_neg, eval_monomial,
    Finsupp.prod_zero_index, one_smul, Finsupp.prod_single_index, pow_zero, pow_one]
  exact sub_eq_zero.mpr (conjugationCoord_rat_smul g (a ()) x)

theorem dualAdjoint_eq_conjugationCoord (g : NilpotentLieBCHGroup L s hnil) (x : L) :
    dualAdjoint g x = conjugationCoord g x := by
  have he := congrArg (polynomialDualEval (L := L)) (conjugation_polynomial g x)
  rw [map_lieBCH, map_lieBCH, map_neg, polynomialDualEval_constant,
    polynomialDualEval_linear, polynomialDualEval_linear] at he
  have ht := congrArg (dualTangentLinear (L := L)) he
  exact ht.trans (dualTangentLinear_infinitesimal _)

theorem conjugationCoord_eq_add_lie (hs : 2 ≤ s)
    (g : NilpotentLieBCHGroup L s hnil) (x : L) (hx : ⁅g.coord, ⁅g.coord, x⁆⁆ = 0) :
    conjugationCoord g x = x + ⁅g.coord, x⁆ := by
  rw [← dualAdjoint_eq_conjugationCoord]
  exact dualAdjoint_eq_add_lie hs g x hx

end NilpotentLieBCHGroup
end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open NilpotentLieBCHGroup

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)
  (U : LieSubalgebra ℚ L) (V : Submodule ℚ L)
  (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V)

include hUV

theorem invariant_sup_layer (j : ℕ) :
    ∀ u ∈ U, ∀ v ∈ V ⊔ F.layer j, ⁅u, v⁆ ∈ V ⊔ F.layer j := by
  intro u hu v hv
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
  rw [lie_add]
  exact (V ⊔ F.layer j).add_mem (Submodule.mem_sup_left (hUV _ hu _ hx))
    (Submodule.mem_sup_right ((F.layerIdeal j).lie_mem hy))

theorem lie_mem_invariant_sup_next_layer (j : ℕ) {u v : L} (hu : u ∈ U)
    (hv : v ∈ V ⊔ F.layer j) : ⁅u, v⁆ ∈ V ⊔ F.layer (j + 1) := by
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
  rw [lie_add]
  apply (V ⊔ F.layer (j + 1)).add_mem (Submodule.mem_sup_left (hUV _ hu _ hx))
  apply Submodule.mem_sup_right
  have hu1 : u ∈ F.layer 1 := by rw [F.one_eq_top]; trivial
  simpa only [Nat.add_comm 1 j] using F.lie_mem hu1 hy

theorem adjoint_current_layer_relation (hs : 2 ≤ s) {j : ℕ} (hj : 1 ≤ j)
    (g : F.Group) (hg : g.coord ∈ U) (r k p : L)
    (hp : p ∈ F.layer (j - 1)) (hk : k ∈ F.layer 1)
    (hr : r - k ∈ V ⊔ F.layer j)
    (hlower : ⁅g.coord - p, k⁆ ∈ V ⊔ F.layer (j + 1)) :
    ⁅p, k⁆ - (dualAdjoint g r - r) ∈ V ⊔ F.layer (j + 1) := by
  have hW := F.invariant_sup_layer U V hUV (j + 1)
  apply dualAdjoint_current_bracket_relation hs U (V ⊔ F.layer (j + 1)) hW g hg r k p
    (F.lie_mem_invariant_sup_next_layer U V hUV j hg hr) hlower
  have hpk : ⁅p, k⁆ ∈ F.layer j := by
    simpa only [Nat.sub_add_cancel hj] using F.lie_mem hp hk
  have hg1 : g.coord ∈ F.layer 1 := by rw [F.one_eq_top]; trivial
  have hhigh : ⁅g.coord, ⁅p, k⁆⁆ ∈ F.layer (j + 1) := by
    simpa only [Nat.add_comm 1 j] using F.lie_mem hg1 hpk
  have h := (V ⊔ F.layer (j + 1)).add_mem (hW _ hg _ hlower) (Submodule.mem_sup_right hhigh)
  simpa only [sub_lie, lie_sub, sub_add_cancel] using h

theorem adjoint_current_layer_quotient (hs : 2 ≤ s) {j : ℕ} (hj : 1 ≤ j)
    (g : F.Group) (hg : g.coord ∈ U) (r k p : L)
    (hp : p ∈ F.layer (j - 1)) (hk : k ∈ F.layer 1)
    (hr : r - k ∈ V ⊔ F.layer j)
    (hlower : ⁅g.coord - p, k⁆ ∈ V ⊔ F.layer (j + 1))
    (t : L) (ht : t = dualAdjoint g r) :
    (V ⊔ F.layer (j + 1)).mkQ ⁅p, k⁆ = (V ⊔ F.layer (j + 1)).mkQ (t - r) := by
  rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, ht]
  exact F.adjoint_current_layer_relation U V hUV hs hj g hg r k p hp hk hr hlower

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CoefficientRowReindex
noncomputable section
namespace OAI


namespace Erdos3

theorem enormousCoefficient_mesh_conditions {j h : ℕ} {D Z L H : ℝ}
    (hD : 0 ≤ D) (hZ : 0 ≤ Z) (hL : 0 < L) (hH : 0 < H)
    (hlarge : 2 * (1 + Z) * D * L ^ (h * (j + 1)) ≤ H) :
    D * L ^ (h * j) ≤ H / L ^ h ∧
      Z * (D * L ^ (h * j) / (H / L ^ h)) ≤ 1 / 2 := by
  have hp : L ^ (h * (j + 1)) = L ^ (h * j) * L ^ h := by
    rw [Nat.mul_add, Nat.mul_one, pow_add]
  have hprod : D * L ^ (h * j) * L ^ h ≤ H := by
    rw [hp] at hlarge
    have hnon : 0 ≤ D * L ^ (h * j) * L ^ h := by positivity
    nlinarith
  refine ⟨(le_div_iff₀ (pow_pos hL h)).mpr hprod, ?_⟩
  have he : Z * (D * L ^ (h * j) / (H / L ^ h)) =
      Z * D * L ^ (h * (j + 1)) / H := by rw [hp]; field_simp
  rw [he]
  apply (div_le_iff₀ hH).mpr
  have hnon : 0 ≤ D * L ^ (h * (j + 1)) := by positivity
  nlinarith

theorem enormousCoefficient_error_rate {j h : ℕ} (C L H : ℝ) :
    C * L ^ (h * j) / (H / L ^ h) = C * L ^ (h * (j + 1)) / H := by
  rw [Nat.mul_add, Nat.mul_one, pow_add, div_div_eq_mul_div]
  ring


open MeasureTheory
open scoped BigOperators NNReal

noncomputable def coefficientImageMask {I J : Type*} [Fintype J]
    (A : Matrix I J ℤ) (P : I → ℝ) (f : (I → ℝ) → ℝ) (v : I → ℤ) : ℝ := by
  classical
  exact if v ∈ A.mulVecLin.range then
    (A.mulVecLin.range.toAddSubgroup.index : ℝ) * f (fun i => (v i : ℝ) / P i) else 0

noncomputable def selectedCoefficientDensity {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℤ) (s : I ↪ J) (hA : (A.submatrix id s).det ≠ 0)
    (S : J → ℝ) (P : I → ℝ) (hS : ∀ j, 0 < S j) (hP : ∀ i, 0 < P i)
    (f : (J → ℝ) → ℝ) : (I → ℝ) → ℝ :=
  normalizedFiberDensity (A.submatrix id s) hA (remainingMatrixColumns A s)
    (fun i => S (s i)) P (fun j => S j.val) (fun i => hS (s i)) hP (selectedCoefficientProfile s f)

theorem selectedCoefficient_mask {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℤ) (s : I ↪ J) (P : I → ℝ) (f : (I → ℝ) → ℝ) :
    maskedIntegerImageDensity (A.submatrix id s) (remainingMatrixColumns A s) P f =
      coefficientImageMask A P f := by
  classical
  funext v
  simp only [maskedIntegerImageDensity, coefficientImageMask, selectedMatrix_full_image]

theorem coefficientImage_polynomial_error {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℤ) (s : I ↪ J) (hA : (A.submatrix id s).det ≠ 0)
    (S : J → ℝ) (P : I → ℝ) (hS : ∀ j, 0 < S j) (hP : ∀ i, 0 < P i)
    (f : (J → ℝ) → ℝ) (hf0 : ∀ x, 0 ≤ f x) {K : ℝ≥0} (hf : LipschitzWith K f)
    {R G U V C L ρ H : ℝ} (h : ℕ) (hR : 0 ≤ R) (hρ : 0 < ρ) (hH : 0 ≤ H)
    (hscale : ∀ j, ρ ≤ S j) (hsmall : ((A.submatrix id s).det.natAbs : ℝ) ≤ ρ)
    (hcoeff : ∀ i j, |(A i (s j) : ℝ)| ≤ C * L ^ h)
    (hsupport : ∀ x, R < ‖x‖ → f x = 0) (hmass : (∫ x, f x) = 1)
    (hsmallMass : (2 * R + 2) ^ (Fintype.card I + Fintype.card (UnselectedColumn s)) * K *
      (((A.submatrix id s).det.natAbs : ℝ) / ρ) ≤ 1 / 2)
    (hbound : ∀ x, ‖f x‖ ≤ H) (hindex : (A.mulVecLin.range.toAddSubgroup.index : ℝ) ≤ G)
    (hinv : ‖(matrixSupCLM (normalizedIntegerPivot (A.submatrix id s)
      (fun i => S (s i)) P)).inverse‖ ≤ U)
    (hcol : ‖matrixSupCLM (normalizedIntegerColumns (remainingMatrixColumns A s)
      (fun j => S j.val) P)‖ ≤ V) :
    ∃ hZ : 0 < coefficientWeightSum f S, ∀ v,
      |(∏ i, P i) * (coefficientImagePMF A f hf0 S hS hsupport hZ v).toReal -
        coefficientImageMask A P (selectedCoefficientDensity A s hA S P hS hP f) v| ≤
      (normalizedFiberErrorConstant (Fintype.card I) (Fintype.card (UnselectedColumn s))
        G U V R H K * ((Fintype.card I).factorial * C ^ Fintype.card I)) *
          L ^ (h * Fintype.card I) / ρ := by
  classical
  have hmass' : (∫ p, selectedCoefficientProfile s f p) = 1 :=
    (selectedCoefficientProfile_integral s f).trans hmass
  have hindex' := hindex
  rw [← selectedMatrix_full_image A s] at hindex'
  obtain ⟨hM, herror⟩ := normalizedIntegerImage_polynomial_error (U := U)
    (A.submatrix id s) hA (remainingMatrixColumns A s)
    (fun i => S (s i)) P (fun j => S j.val) (fun i => hS (s i)) hP (fun j => hS j.val)
    (selectedCoefficientProfile s f) (selectedCoefficientProfile_nonneg s hf0)
    (selectedCoefficientProfile_lipschitz s hf) h hR hρ hH
    (fun i => hscale (s i)) (fun j => hscale j.val) hsmall hcoeff
    (selectedCoefficientProfile_zero_outside s hsupport) hmass' hsmallMass
    (selectedCoefficientProfile_norm_le s hbound) hindex'
    (by rwa [normalizedPivotEquiv_inverse_eq]) hcol
  refine ⟨selectedCoefficient_weight_sum_pos s f S hS hM, fun v => ?_⟩
  have he := herror v
  rw [selectedCoefficient_image_law A s f hf0 S hS hsupport hM, selectedCoefficient_mask] at he
  exact he

end Erdos3


namespace Erdos3

open MeasureTheory
open scoped BigOperators NNReal

theorem coefficientImage_enormous_error {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℤ) (s : I ↪ J) (hA : (A.submatrix id s).det ≠ 0)
    (S : J → ℝ) (hS : ∀ j, 0 < S j)
    (f : (J → ℝ) → ℝ) (hf0 : ∀ x, 0 ≤ f x) {K : ℝ≥0} (hf : LipschitzWith K f)
    {R G U C L Hcap H : ℝ} (h : ℕ) (hR : 0 ≤ R) (hL : 0 < L)
    (hH : 0 < H) (hcap : 0 ≤ Hcap) (hC : 0 ≤ C)
    (hscale : ∀ j, H / L ^ h ≤ S j)
    (hcoeff : ∀ i j, |(A i (s j) : ℝ)| ≤ C * L ^ h)
    (hentry : ∀ i j, |normalizedIntegerColumns A S (fun _ => H) i j| ≤ C)
    (hsupport : ∀ x, R < ‖x‖ → f x = 0) (hmass : (∫ x, f x) = 1)
    (hbound : ∀ x, ‖f x‖ ≤ Hcap) (hindex : (A.mulVecLin.range.toAddSubgroup.index : ℝ) ≤ G)
    (hinv : ‖(matrixSupCLM (normalizedIntegerPivot (A.submatrix id s)
      (fun i => S (s i)) (fun _ => H))).inverse‖ ≤ U)
    (hlarge : 2 * (1 + (2 * R + 2) ^ (Fintype.card I + Fintype.card (UnselectedColumn s)) * K) *
      ((Fintype.card I).factorial * C ^ Fintype.card I) * L ^ (h * (Fintype.card I + 1)) ≤ H) :
    ∃ hZ : 0 < coefficientWeightSum f S, ∀ v,
      |H ^ Fintype.card I * (coefficientImagePMF A f hf0 S hS hsupport hZ v).toReal -
        coefficientImageMask A (fun _ => H)
          (selectedCoefficientDensity A s hA S (fun _ => H) hS (fun _ => hH) f) v| ≤
      (normalizedFiberErrorConstant (Fintype.card I) (Fintype.card (UnselectedColumn s))
        G U (Fintype.card (UnselectedColumn s) * C) R Hcap K *
        ((Fintype.card I).factorial * C ^ Fintype.card I)) *
          L ^ (h * (Fintype.card I + 1)) / H := by
  classical
  have hρ : 0 < H / L ^ h := div_pos hH (pow_pos hL h)
  have hm := enormousCoefficient_mesh_conditions (j := Fintype.card I) (h := h)
    (D := (Fintype.card I).factorial * C ^ Fintype.card I)
    (Z := (2 * R + 2) ^ (Fintype.card I + Fintype.card (UnselectedColumn s)) * K)
    (by positivity) (by positivity) hL hH hlarge
  have hd := integerPivot_polynomial_period_bound (A.submatrix id s) h hcoeff
  have hsmall := hd.trans hm.1
  have hsmallMass : (2 * R + 2) ^ (Fintype.card I + Fintype.card (UnselectedColumn s)) * K *
      (((A.submatrix id s).det.natAbs : ℝ) / (H / L ^ h)) ≤ 1 / 2 := by
    apply le_trans _ hm.2
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hd hρ.le) (by positivity)
  obtain ⟨hZ, he⟩ := coefficientImage_polynomial_error A s hA S (fun _ => H) hS (fun _ => hH)
    f hf0 hf h hR hρ hcap hscale hsmall hcoeff hsupport hmass hsmallMass hbound hindex hinv
    (normalized_remainingMatrixColumns_norm A s S (fun _ => H) hC hentry)
  refine ⟨hZ, fun v => ?_⟩
  simpa only [Finset.prod_const, Finset.card_univ, enormousCoefficient_error_rate] using he v

end Erdos3


namespace Erdos3

noncomputable def coefficientImageMultiplier {I J : Type*} [Fintype J]
    (A : Matrix I J ℤ) (v : I → ℤ) : ℝ := by
  classical
  exact if v ∈ A.mulVecLin.range then (A.mulVecLin.range.toAddSubgroup.index : ℝ) else 0

theorem coefficientImageMask_eq_multiplier {I J : Type*} [Fintype J]
    (A : Matrix I J ℤ) (P : I → ℝ) (f : (I → ℝ) → ℝ) (v : I → ℤ) :
    coefficientImageMask A P f v = coefficientImageMultiplier A v * f (fun i => (v i : ℝ)/P i) := by
  classical
  by_cases hv : v ∈ A.mulVecLin.range <;> simp [coefficientImageMask, coefficientImageMultiplier, hv]

theorem coefficientImageMultiplier_nonneg {I J : Type*} [Fintype J]
    (A : Matrix I J ℤ) (v : I → ℤ) : 0 ≤ coefficientImageMultiplier A v := by
  classical
  unfold coefficientImageMultiplier
  split <;> positivity

theorem coefficientImageMultiplier_le_index {I J : Type*} [Fintype J]
    (A : Matrix I J ℤ) (v : I → ℤ) :
    coefficientImageMultiplier A v ≤ (A.mulVecLin.range.toAddSubgroup.index : ℝ) := by
  classical
  unfold coefficientImageMultiplier
  split <;> simp

theorem integerFromCols_image_eq_of_kernel_residues {I J N : Type*}
    [Fintype I] [Fintype J] [Fintype N]
    (A : Matrix I J ℤ) (C D : Matrix I N ℤ) (m : ℕ)
    (hperiod : integerScalarLattice I (m : ℤ) ≤ A.mulVecLin.range)
    (hCD : integerResidueMatrix C m = integerResidueMatrix D m) :
    (Matrix.fromCols A C).mulVecLin.range = (Matrix.fromCols A D).mulVecLin.range := by
  apply integerMatrixImage_eq_of_residueMatrix _ _ m
  · rw [integerMatrix_fromCols_range]
    exact hperiod.trans le_sup_left
  · rw [integerMatrix_fromCols_range]
    exact hperiod.trans le_sup_left
  · simp only [integerResidueMatrix_fromCols, hCD]

noncomputable def coefficientResidueMultiplier {I J N : Type*} [Fintype J] [Fintype N]
    (A : Matrix I J ℤ) {m : ℕ} (r : Matrix I N (ZMod m)) (v : I → ℤ) : ℝ :=
  coefficientImageMultiplier (Matrix.fromCols A (liftResidueMatrix r)) v

theorem coefficientImageMultiplier_eq_residue {I J N : Type*}
    [Fintype I] [Fintype J] [Fintype N]
    (A : Matrix I J ℤ) (C : Matrix I N ℤ) (m : ℕ) (r : Matrix I N (ZMod m))
    (hperiod : integerScalarLattice I (m : ℤ) ≤ A.mulVecLin.range)
    (hr : integerResidueMatrix C m = r) (v : I → ℤ) :
    coefficientImageMultiplier (Matrix.fromCols A C) v = coefficientResidueMultiplier A r v := by
  classical
  have he := integerFromCols_image_eq_of_kernel_residues A C (liftResidueMatrix r) m hperiod
    (by rw [liftResidueMatrix_residue, hr])
  unfold coefficientImageMultiplier coefficientResidueMultiplier
  simp only [coefficientImageMultiplier, he]

theorem coefficientResidueMultiplier_bounds {I J N : Type*}
    [Fintype I] [Fintype J] [Fintype N]
    (A : Matrix I J ℤ) (C : Matrix I N ℤ) (m : ℕ) (r : Matrix I N (ZMod m))
    (hperiod : integerScalarLattice I (m : ℤ) ≤ A.mulVecLin.range)
    (hr : integerResidueMatrix C m = r) {G : ℝ}
    (hG : ((Matrix.fromCols A C).mulVecLin.range.toAddSubgroup.index : ℝ) ≤ G) (v : I → ℤ) :
    0 ≤ coefficientResidueMultiplier A r v ∧ coefficientResidueMultiplier A r v ≤ G := by
  rw [← coefficientImageMultiplier_eq_residue A C m r hperiod hr v]
  exact ⟨coefficientImageMultiplier_nonneg _ _, (coefficientImageMultiplier_le_index _ _).trans hG⟩

theorem monomialCoefficientMatrix_residue_eq {α K I N : Type*} [DecidableEq α]
    (e : N → K →₀ ℕ) (vertices vertices' : Finset α → K → ℤ) (rows : I → Finset α) (m : ℕ)
    (hv : ∀ t, integerResidueMap K m (vertices t) = integerResidueMap K m (vertices' t)) :
    integerResidueMatrix (integerJetMatrix (fun n => MvPolynomial.monomial (e n) 1) vertices rows) m =
      integerResidueMatrix (integerJetMatrix (fun n => MvPolynomial.monomial (e n) 1) vertices' rows) m :=
  integerJetMatrix_residue_eq _ _ _ _ _ (fun _ t _ => hv t)


open MeasureTheory
open scoped BigOperators NNReal

structure CoefficientFiberControl {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℤ) (s : I ↪ J) (S : J → ℝ) (H L : ℝ) (h : ℕ) (C U G : ℝ) : Prop where
  det_ne_zero : (A.submatrix id s).det ≠ 0
  scale_lower : ∀ j, H / L ^ h ≤ S j
  integer_entry_bound : ∀ i j, |(A i (s j) : ℝ)| ≤ C * L ^ h
  normalized_entry_bound : ∀ i j, |normalizedIntegerColumns A S (fun _ => H) i j| ≤ C
  inverse_bound : ‖(matrixSupCLM (normalizedIntegerPivot (A.submatrix id s)
    (fun i => S (s i)) (fun _ => H))).inverse‖ ≤ U
  index_bound : (A.mulVecLin.range.toAddSubgroup.index : ℝ) ≤ G

theorem coefficientImage_enormous_of_control {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℤ) (s : I ↪ J) (S : J → ℝ) (hS : ∀ j, 0 < S j)
    {H L C U G : ℝ} (h : ℕ) (ctrl : CoefficientFiberControl A s S H L h C U G)
    (hL : 0 < L) (hH : 0 < H) (hC : 0 ≤ C)
    (f : (J → ℝ) → ℝ) (hf0 : ∀ x, 0 ≤ f x) {K : ℝ≥0} (hf : LipschitzWith K f)
    {R Hcap : ℝ} (hR : 0 ≤ R) (hcap : 0 ≤ Hcap)
    (hsupport : ∀ x, R < ‖x‖ → f x = 0) (hmass : (∫ x, f x) = 1)
    (hbound : ∀ x, ‖f x‖ ≤ Hcap)
    (hlarge : 2 * (1 + (2 * R + 2) ^ (Fintype.card I + Fintype.card (UnselectedColumn s)) * K) *
      ((Fintype.card I).factorial * C ^ Fintype.card I) * L ^ (h * (Fintype.card I + 1)) ≤ H) :
    ∃ hZ : 0 < coefficientWeightSum f S, ∀ v,
      |H ^ Fintype.card I * (coefficientImagePMF A f hf0 S hS hsupport hZ v).toReal -
        coefficientImageMask A (fun _ => H)
          (selectedCoefficientDensity A s ctrl.det_ne_zero S (fun _ => H) hS (fun _ => hH) f) v| ≤
      (normalizedFiberErrorConstant (Fintype.card I) (Fintype.card (UnselectedColumn s))
        G U (Fintype.card (UnselectedColumn s) * C) R Hcap K *
        ((Fintype.card I).factorial * C ^ Fintype.card I)) *
          L ^ (h * (Fintype.card I + 1)) / H :=
  coefficientImage_enormous_error A s ctrl.det_ne_zero S hS f hf0 hf h hR hL hH hcap hC
    ctrl.scale_lower ctrl.integer_entry_bound ctrl.normalized_entry_bound hsupport hmass
    hbound ctrl.index_bound ctrl.inverse_bound hlarge

end Erdos3


namespace Erdos3

theorem coefficientImageMultiplier_eq_of_output_residue
    {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℤ) (period : ℕ)
    (hperiod : integerScalarLattice I (period : ℤ) ≤ A.mulVecLin.range)
    (v w : I → ℤ) (hvw : integerResidueMap I period v = integerResidueMap I period w) :
    coefficientImageMultiplier A v = coefficientImageMultiplier A w := by
  classical
  have hmem : v ∈ A.mulVecLin.range ↔ w ∈ A.mulVecLin.range := by
    simp only [integerMatrixImage_residue_iff A period hperiod, hvw]
  simp only [coefficientImageMultiplier, hmem]

theorem coefficientResidueMultiplier_eq_of_output_residue
    {I J N : Type*} [Fintype I] [Fintype J] [Fintype N]
    (A : Matrix I J ℤ) {modulus : ℕ} (r : Matrix I N (ZMod modulus)) (period : ℕ)
    (hperiod : integerScalarLattice I (period : ℤ) ≤ A.mulVecLin.range)
    (v w : I → ℤ) (hvw : integerResidueMap I period v = integerResidueMap I period w) :
    coefficientResidueMultiplier A r v = coefficientResidueMultiplier A r w := by
  apply coefficientImageMultiplier_eq_of_output_residue _ period _ v w hvw
  rw [integerMatrix_fromCols_range]
  exact hperiod.trans le_sup_left


theorem integerScalarLattice_le_of_dvd (I : Type*) [Fintype I]
    {a b : ℤ} (h : a ∣ b) : integerScalarLattice I b ≤ integerScalarLattice I a := by
  obtain ⟨t, rfl⟩ := h
  rintro v ⟨z, rfl⟩
  refine ⟨t • z, ?_⟩
  change a • (t • z) = (a*t) • z
  rw [mul_smul]

theorem integerScalarLattice_nat_refinement (I : Type*) [Fintype I]
    {m n : ℕ} (h : m ∣ n) : integerScalarLattice I (n : ℤ) ≤ integerScalarLattice I (m : ℤ) :=
  integerScalarLattice_le_of_dvd I (by exact_mod_cast h)

theorem coefficientResidueMultiplier_eq_of_periods {I J N : Type*}
    [Fintype I] [Fintype J] [Fintype N]
    (A : Matrix I J ℤ) (C : Matrix I N ℤ) (m n : ℕ)
    (r : Matrix I N (ZMod m)) (s : Matrix I N (ZMod n))
    (hm : integerScalarLattice I (m : ℤ) ≤ A.mulVecLin.range)
    (hn : integerScalarLattice I (n : ℤ) ≤ A.mulVecLin.range)
    (hr : integerResidueMatrix C m = r) (hs : integerResidueMatrix C n = s) (v : I → ℤ) :
    coefficientResidueMultiplier A r v = coefficientResidueMultiplier A s v :=
  (coefficientImageMultiplier_eq_residue A C m r hm hr v).symm.trans
    (coefficientImageMultiplier_eq_residue A C n s hn hs v)


open scoped Matrix

variable {I I' J : Type*} [Fintype J]

theorem coefficientImageMultiplier_reindex_rows
    (e : I' ≃ I) (A : Matrix I J ℤ) (v : I → ℤ) :
    coefficientImageMultiplier (A.submatrix e id) (fun i => v (e i)) =
      coefficientImageMultiplier A v := by
  classical
  let E := (LinearEquiv.funCongrLeft ℤ ℤ e).toAddEquiv
  have hr : (A.submatrix e id).mulVecLin.range.toAddSubgroup =
      A.mulVecLin.range.toAddSubgroup.map E.toAddMonoidHom := by
    ext w
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨A *ᵥ z, ⟨z, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨z, rfl⟩, rfl⟩
      exact ⟨z, rfl⟩
  have hi : (A.submatrix e id).mulVecLin.range.toAddSubgroup.index =
      A.mulVecLin.range.toAddSubgroup.index := by
    rw [hr]
    exact AddSubgroup.index_map_equiv _ E
  have hm : (fun i => v (e i)) ∈ (A.submatrix e id).mulVecLin.range ↔
      v ∈ A.mulVecLin.range := by
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨z, ?_⟩
      funext i
      obtain ⟨i, rfl⟩ := e.surjective i
      exact congrFun hz i
    · rintro ⟨z, rfl⟩
      exact ⟨z, rfl⟩
  simp only [coefficientImageMultiplier, hm, hi]

theorem coefficientResidueMultiplier_reindex_rows {N : Type*} [Fintype N]
    (e : I' ≃ I) (A : Matrix I J ℤ) {m : ℕ} (r : Matrix I N (ZMod m)) (v : I → ℤ) :
    coefficientResidueMultiplier (A.submatrix e id) (r.submatrix e id) (fun i => v (e i)) =
      coefficientResidueMultiplier A r v := by
  exact coefficientImageMultiplier_reindex_rows e (Matrix.fromCols A (liftResidueMatrix r)) v

end Erdos3

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.AdaptedPolynomialSubstitution
noncomputable section
namespace OAI


namespace Erdos3

open MvPolynomial
open scoped BigOperators Classical

noncomputable def parameterLinearCoordinate {I K : Type*} [Fintype K] (j : I) :
    MvPolynomial (K × I) (MvPolynomial K ℝ) := ∑ k, C (X k) * X (k, j)

noncomputable def parameterPolynomialPullback {I K : Type*} [Fintype K] :
    MvPolynomial I ℝ →ₐ[ℝ] MvPolynomial (K × I) (MvPolynomial K ℝ) :=
  aeval parameterLinearCoordinate

theorem parameterPolynomialPullback_degree {I K : Type*} [Fintype K]
    (P : MvPolynomial I ℝ) {d : ℕ} (hP : P.totalDegree ≤ d) :
    (parameterPolynomialPullback (K := K) P).totalDegree ≤ d := by
  have hc (j : I) : (parameterLinearCoordinate (K := K) j).totalDegree ≤ 1 := by
    apply totalDegree_finsetSum_le
    intro k _
    exact (totalDegree_mul _ _).trans (by simp)
  simpa only [parameterPolynomialPullback, Nat.mul_one] using
    aeval_polynomial_totalDegree_le P parameterLinearCoordinate hP hc

theorem parameterPolynomialPullback_eval {I K : Type*} [Fintype K]
    (P : MvPolynomial I ℝ) (v : K → I → ℝ) :
    eval (fun z => C (v z.1 z.2)) (parameterPolynomialPullback P) =
      aeval (fun j => rowPolynomial (fun k => v k j)) P := by
  let E : MvPolynomial (K × I) (MvPolynomial K ℝ) →ₐ[ℝ] MvPolynomial K ℝ :=
    (aeval (fun z : K × I => C (v z.1 z.2))).restrictScalars ℝ
  have he : E.comp parameterPolynomialPullback =
      aeval (fun j => rowPolynomial (fun k => v k j)) := by
    apply algHom_ext
    intro j
    simp [E, parameterPolynomialPullback, parameterLinearCoordinate, rowPolynomial, mul_comm]
  exact AlgHom.congr_fun he P

end Erdos3


namespace Erdos3.VectorPolynomial

open scoped TensorProduct BigOperators

variable {σ τ υ R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

noncomputable def substitute (f : σ → MvPolynomial τ R) :
    VectorPolynomial σ R V →ₗ[R] VectorPolynomial τ R V :=
  (MvPolynomial.aeval (R := R) f).toLinearMap.rTensor V

@[simp] theorem substitute_tmul (f : σ → MvPolynomial τ R) (p : MvPolynomial σ R) (v : V) :
    substitute f (p ⊗ₜ[R] v) = MvPolynomial.aeval (R := R) f p ⊗ₜ[R] v := rfl

theorem coefficients_substitute_monomial (f : σ → MvPolynomial τ R)
    (α : σ →₀ ℕ) (β : τ →₀ ℕ) (v : V) :
    coefficients (substitute f (monomial α v)) β =
      (MvPolynomial.aeval (R := R) f (MvPolynomial.monomial α 1)).coeff β • v := by
  rw [monomial, substitute_tmul, coefficients_tmul]

theorem coefficients_substitute (f : σ → MvPolynomial τ R) (p : VectorPolynomial σ R V)
    (α : τ →₀ ℕ) :
    coefficients (substitute f p) α = ∑ β ∈ (coefficients p).support,
      (MvPolynomial.aeval (R := R) f (MvPolynomial.monomial β 1)).coeff α • coefficients p β := by
  conv_lhs => rw [← sum_monomial_coefficients p]
  simp only [Finsupp.sum, map_sum, Finsupp.finsetSum_apply, coefficients_substitute_monomial]

theorem eval_substitute (f : σ → MvPolynomial τ R) (x : τ → R) (p : VectorPolynomial σ R V) :
    eval x (substitute f p) = eval (fun i => MvPolynomial.aeval (R := R) x (f i)) p := by
  induction p using TensorProduct.inductionOn with
  | tmul q v =>
    simp only [substitute_tmul, eval_tmul]
    rw [MvPolynomial.comp_aeval_apply]
  | add p q hp hq => simp only [map_add, hp, hq]

theorem map_substitute (f : σ → MvPolynomial τ R) (g : V →ₗ[R] W)
    (p : VectorPolynomial σ R V) :
    map g (substitute f p) = substitute f (map g p) := by
  induction p using TensorProduct.inductionOn with
  | tmul q v => rfl
  | add p q hp hq => simp only [map_add, hp, hq]

theorem substitute_comp (f : σ → MvPolynomial τ R) (g : τ → MvPolynomial υ R)
    (p : VectorPolynomial σ R V) :
    substitute g (substitute f p) = substitute (fun i => MvPolynomial.aeval (R := R) g (f i)) p := by
  induction p using TensorProduct.inductionOn with
  | tmul q v =>
    simp only [substitute_tmul]
    rw [MvPolynomial.comp_aeval_apply]
  | add p q hp hq => simp only [map_add, hp, hq]

theorem substitute_X (p : VectorPolynomial σ R V) :
    substitute (fun i => MvPolynomial.X i) p = p := by
  induction p using TensorProduct.inductionOn with
  | tmul q v => simp only [substitute_tmul, MvPolynomial.aeval_X_left_apply]
  | add p q hp hq => simp only [map_add, hp, hq]

noncomputable def substituteLie {L : Type*} [LieRing L] [LieAlgebra R L]
    (f : σ → MvPolynomial τ R) :
    VectorPolynomial σ R L →ₗ⁅R⁆ VectorPolynomial τ R L where
  toLinearMap := substitute f
  map_lie' {p q} := by
    change substitute f ⁅p, q⁆ = ⁅substitute f p, substitute f q⁆
    induction p using TensorProduct.inductionOn with
    | tmul a v =>
      induction q using TensorProduct.inductionOn with
      | tmul b w => simp only [LieAlgebra.ExtendScalars.bracket_tmul, substitute_tmul, map_mul]
      | add p q hp hq => rw [LieRing.lie_add, map_add, hp, hq, map_add, LieRing.lie_add]
    | add p q hp hq => rw [LieRing.add_lie, map_add, hp, hq, map_add, LieRing.add_lie]

end Erdos3.VectorPolynomial


namespace Erdos3.VectorPolynomial

open scoped BigOperators TensorProduct Classical

noncomputable def coefficientModePolynomial {I K W : Type*} [Fintype K]
    [AddCommGroup W] [Module ℝ W]
    (L : VectorPolynomial K ℝ W →ₗ[ℝ] ℝ) (p : VectorPolynomial I ℝ W) :
    MvPolynomial (K × I) ℝ :=
  ∑ d ∈ (coefficients p).support,
    mapPolynomialCoefficients ((TensorProduct.curry L).flip (coefficients p d))
      (parameterPolynomialPullback (MvPolynomial.monomial d 1))

theorem coefficientModePolynomial_eval {I K W : Type*} [Fintype K]
    [AddCommGroup W] [Module ℝ W]
    (L : VectorPolynomial K ℝ W →ₗ[ℝ] ℝ) (p : VectorPolynomial I ℝ W)
    (v : K → I → ℝ) :
    MvPolynomial.eval (fun z => v z.1 z.2) (coefficientModePolynomial L p) =
      L (substitute (fun j => rowPolynomial (fun k => v k j)) p) := by
  unfold coefficientModePolynomial
  rw [map_sum]
  conv_rhs => rw [← sum_monomial_coefficients p]
  simp only [Finsupp.sum, map_sum, monomial, substitute_tmul,
    mapPolynomialCoefficients_eval, MvPolynomial.algebraMap_eq, parameterPolynomialPullback_eval]
  rfl

theorem coefficientModePolynomial_degree {I K W : Type*} [Fintype K]
    [AddCommGroup W] [Module ℝ W]
    (L : VectorPolynomial K ℝ W →ₗ[ℝ] ℝ) (p : VectorPolynomial I ℝ W)
    {h : ℕ} (hp : Homogeneous h p) :
    (coefficientModePolynomial L p).totalDegree ≤ h := by
  unfold coefficientModePolynomial
  apply MvPolynomial.totalDegree_finsetSum_le
  intro d hd
  apply (mapPolynomialCoefficients_degree _ _).trans
  apply parameterPolynomialPullback_degree
  have hsum : d.sum (fun _ n => n) = h := by
    simpa only [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Pi.one_def,
      smul_eq_mul, mul_one] using homogeneous_support_degree hp hd
  exact (MvPolynomial.totalDegree_monomial_le d 1).trans_eq hsum

end Erdos3.VectorPolynomial


namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L M : Type*} [LieRing L] [LieAlgebra ℚ L]
  [LieRing M] [LieAlgebra ℚ M] {s t : ℕ}
  (F : NilpotentLieFiltration L s)

def Adapted (w : σ → ℕ) (p : VectorPolynomial σ ℚ L) : Prop :=
  ∀ i, DegreeLE w i (VectorPolynomial.map (F.layer (i + 1)).mkQ p)

theorem adapted_iff_coefficients (w : σ → ℕ) (p : VectorPolynomial σ ℚ L) :
    F.Adapted w p ↔ ∀ α, coefficients p α ∈ F.layer (Finsupp.weight w α) := by
  constructor
  · intro hp α
    generalize hd : Finsupp.weight w α = d
    cases d with
    | zero =>
      apply F.antitone (Nat.zero_le 1)
      simp [F.one_eq_top]
    | succ d =>
      have h := hp d α (by rw [hd]; exact Nat.lt_succ_self d)
      rw [coefficients_map] at h
      exact (Submodule.Quotient.mk_eq_zero _).mp h
  · intro hp i α hα
    rw [coefficients_map]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (F.antitone hα (hp α))

noncomputable def adaptedSubmodule (w : σ → ℕ) : Submodule ℚ (VectorPolynomial σ ℚ L) where
  carrier := {p | ∀ α, coefficients p α ∈ F.layer (Finsupp.weight w α)}
  zero_mem' := by intro α; simp
  add_mem' hp hq := by
    intro α
    simpa only [map_add, Finsupp.add_apply] using (F.layer _).add_mem (hp α) (hq α)
  smul_mem' c p hp := by
    intro α
    simpa only [map_smul, Finsupp.smul_apply] using (F.layer _).smul_mem c (hp α)

theorem mem_adaptedSubmodule (w : σ → ℕ) (p : VectorPolynomial σ ℚ L) :
    p ∈ F.adaptedSubmodule w ↔ F.Adapted w p := (F.adapted_iff_coefficients w p).symm

theorem monomial_mem_adaptedSubmodule (w : σ → ℕ) (α : σ →₀ ℕ) {a : L}
    (ha : a ∈ F.layer (Finsupp.weight w α)) :
    monomial (R := ℚ) α a ∈ F.adaptedSubmodule w := by
  classical
  intro β
  by_cases h : α = β
  · subst β
    simpa using ha
  · simp [h]

theorem lie_mem_adaptedSubmodule (w : σ → ℕ) {p q : VectorPolynomial σ ℚ L}
    (hp : p ∈ F.adaptedSubmodule w) (hq : q ∈ F.adaptedSubmodule w) :
    ⁅p, q⁆ ∈ F.adaptedSubmodule w := by
  classical
  rw [← sum_monomial_coefficients p, ← sum_monomial_coefficients q]
  simp only [Finsupp.sum]
  rw [sum_lie_sum (coefficients p).support (coefficients q).support
    (fun α => monomial (R := ℚ) α (coefficients p α))
    (fun β => monomial (R := ℚ) β (coefficients q β))]
  apply Submodule.sum_mem
  intro α _
  apply Submodule.sum_mem
  intro β _
  rw [lie_monomial]
  apply F.monomial_mem_adaptedSubmodule
  rw [map_add]
  exact F.lie_mem (hp α) (hq β)

noncomputable def adaptedLieSubalgebra (w : σ → ℕ) : LieSubalgebra ℚ (VectorPolynomial σ ℚ L) :=
  { F.adaptedSubmodule w with lie_mem' := F.lie_mem_adaptedSubmodule w }

theorem adapted_bch (w : σ → ℕ) {p q : VectorPolynomial σ ℚ L}
    (hp : F.Adapted w p) (hq : F.Adapted w q) : F.Adapted w (lieBCH s p q) := by
  apply (F.mem_adaptedSubmodule w _).mp
  exact lieBCH_mem (F.adaptedLieSubalgebra w) s
    ((F.mem_adaptedSubmodule w _).mpr hp) ((F.mem_adaptedSubmodule w _).mpr hq)

theorem adapted_neg (w : σ → ℕ) {p : VectorPolynomial σ ℚ L}
    (hp : F.Adapted w p) : F.Adapted w (-p) := by
  exact (F.mem_adaptedSubmodule w _).mp
    ((F.adaptedSubmodule w).neg_mem ((F.mem_adaptedSubmodule w _).mpr hp))

theorem adapted_degreeLE (w : σ → ℕ) {p : VectorPolynomial σ ℚ L}
    (hp : F.Adapted w p) : DegreeLE w s p := by
  intro α hα
  have h := F.antitone hα ((F.adapted_iff_coefficients w p).mp hp α)
  simpa only [F.terminal, Submodule.mem_bot] using h

theorem adapted_map (H : NilpotentLieFiltration M t) (f : L →ₗ[ℚ] M)
    (hf : ∀ i, ∀ a ∈ F.layer i, f a ∈ H.layer i)
    (w : σ → ℕ) {p : VectorPolynomial σ ℚ L} (hp : F.Adapted w p) :
    H.Adapted w (VectorPolynomial.map f p) := by
  apply (H.adapted_iff_coefficients w _).mpr
  intro α
  rw [coefficients_map]
  exact hf _ _ ((F.adapted_iff_coefficients w p).mp hp α)

theorem exists_adapted_lift (H : NilpotentLieFiltration M t)
    (π : L →ₗ[ℚ] M) (j : M →ₗ[ℚ] L) (hj : Function.RightInverse j π)
    (hlayer : ∀ i, ∀ b ∈ H.layer i, j b ∈ F.layer i)
    (w : σ → ℕ) (p : VectorPolynomial σ ℚ M) (hp : H.Adapted w p) :
    ∃ q : VectorPolynomial σ ℚ L, F.Adapted w q ∧ VectorPolynomial.map π q = p := by
  refine ⟨VectorPolynomial.map j p, H.adapted_map F j hlayer w hp, ?_⟩
  apply coefficients.injective
  ext α
  simp only [coefficients_map]
  exact hj _

end Erdos3.NilpotentLieFiltration


namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L M : Type*} [LieRing L] [LieAlgebra ℚ L]
  [LieRing M] [LieAlgebra ℚ M] {s t : ℕ}
  (F : NilpotentLieFiltration L s)

noncomputable def polynomialSubgroup (w : σ → ℕ) :
    Subgroup (NilpotentLieBCHGroup (VectorPolynomial σ ℚ L) s
      (VectorPolynomial.lowerCentralSeries_eq_bot F.lowerCentralSeries_eq_bot)) :=
  NilpotentLieBCHGroup.subgroup (F.adaptedLieSubalgebra w)

abbrev PolynomialOrbit (w : σ → ℕ) : Type _ := ↥(F.polynomialSubgroup w)

variable {F}

def PolynomialOrbit.log {w : σ → ℕ} (p : F.PolynomialOrbit w) : VectorPolynomial σ ℚ L :=
  p.val.coord

theorem PolynomialOrbit.adapted {w : σ → ℕ} (p : F.PolynomialOrbit w) : F.Adapted w p.log :=
  (F.mem_adaptedSubmodule w p.log).mp p.property

theorem PolynomialOrbit.degreeLE {w : σ → ℕ} (p : F.PolynomialOrbit w) :
    DegreeLE w s p.log := F.adapted_degreeLE w p.adapted

def polynomialOrbitOfLog {w : σ → ℕ} (p : VectorPolynomial σ ℚ L) (hp : F.Adapted w p) :
    F.PolynomialOrbit w := ⟨⟨p⟩, (F.mem_adaptedSubmodule w p).mpr hp⟩

@[simp] theorem polynomialOrbitOfLog_log {w : σ → ℕ}
    (p : VectorPolynomial σ ℚ L) (hp : F.Adapted w p) :
    (polynomialOrbitOfLog p hp).log = p := rfl

variable (F)

noncomputable def polynomialOrbitEval (w : σ → ℕ) (x : σ → ℤ) :
    F.PolynomialOrbit w →* F.Group :=
  (NilpotentLieBCHGroup.map (evalLie (fun i => (x i : ℚ)))).comp
    (F.polynomialSubgroup w).subtype

@[simp] theorem polynomialOrbitEval_coord (w : σ → ℕ)
    (p : F.PolynomialOrbit w) (x : σ → ℤ) :
    (F.polynomialOrbitEval w x p).coord = eval (fun i => (x i : ℚ)) p.log := rfl

theorem polynomialOrbitEval_mul (w : σ → ℕ)
    (p q : F.PolynomialOrbit w) (x : σ → ℤ) :
    F.polynomialOrbitEval w x (p * q) = F.polynomialOrbitEval w x p * F.polynomialOrbitEval w x q :=
  map_mul (F.polynomialOrbitEval w x) p q

theorem polynomialOrbitEval_inv (w : σ → ℕ) (p : F.PolynomialOrbit w) (x : σ → ℤ) :
    F.polynomialOrbitEval w x p⁻¹ = (F.polynomialOrbitEval w x p)⁻¹ :=
  map_inv (F.polynomialOrbitEval w x) p

theorem exists_polynomialOrbit_lift (H : NilpotentLieFiltration M t)
    (π : L →ₗ[ℚ] M) (j : M →ₗ[ℚ] L) (hj : Function.RightInverse j π)
    (hlayer : ∀ i, ∀ b ∈ H.layer i, j b ∈ F.layer i)
    (w : σ → ℕ) (p : H.PolynomialOrbit w) :
    ∃ q : F.PolynomialOrbit w,
      ∀ x : σ → ℤ, π (F.polynomialOrbitEval w x q).coord = (H.polynomialOrbitEval w x p).coord := by
  refine ⟨polynomialOrbitOfLog (VectorPolynomial.map j p.log)
    (H.adapted_map F j hlayer w p.adapted), ?_⟩
  intro x
  simp only [polynomialOrbitEval_coord, polynomialOrbitOfLog_log, eval_map]
  exact hj _

theorem polynomialOrbitEval_step_zero (F : NilpotentLieFiltration L 0)
    (w : σ → ℕ) (p : F.PolynomialOrbit w) (x : σ → ℤ) :
    F.polynomialOrbitEval w x p = 1 := by
  apply NilpotentLieBCHGroup.ext
  change (F.polynomialOrbitEval w x p).coord = 0
  have h : (F.polynomialOrbitEval w x p).coord ∈ F.layer 1 := by simp [F.one_eq_top]
  simpa only [F.terminal, Submodule.mem_bot] using h

end Erdos3.NilpotentLieFiltration


namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

def restrictLieSubalgebra (K : LieSubalgebra ℚ L) : NilpotentLieFiltration K s where
  layer i := (F.layer i).comap K.incl.toLinearMap
  antitone := fun _ _ hij _ hx => F.antitone hij hx
  one_eq_top := by simp only [F.one_eq_top, Submodule.comap_top]
  lie_mem := fun ha hb => F.lie_mem ha hb
  terminal := by
    ext a
    change (a : L) ∈ F.layer (s + 1) ↔ a = 0
    rw [F.terminal, Submodule.mem_bot]
    constructor
    · intro h
      exact Subtype.val_injective h
    · intro h
      rw [h]
      rfl

noncomputable def polynomialLayer (i : ℕ) : Submodule ℚ (VectorPolynomial σ ℚ L) where
  carrier := {p | ∀ α, coefficients p α ∈ F.layer i}
  zero_mem' := by intro α; simp
  add_mem' hp hq := by
    intro α
    simpa only [map_add, Finsupp.add_apply] using (F.layer i).add_mem (hp α) (hq α)
  smul_mem' c p hp := by
    intro α
    simpa only [map_smul, Finsupp.smul_apply] using (F.layer i).smul_mem c (hp α)

theorem monomial_mem_polynomialLayer (i : ℕ) (α : σ →₀ ℕ) {a : L} (ha : a ∈ F.layer i) :
    monomial (R := ℚ) α a ∈ F.polynomialLayer i := by
  classical
  intro β
  by_cases h : α = β
  · subst β
    simpa using ha
  · simp [h]

theorem lie_mem_polynomialLayer {i j : ℕ} {p q : VectorPolynomial σ ℚ L}
    (hp : p ∈ F.polynomialLayer i) (hq : q ∈ F.polynomialLayer j) :
    ⁅p, q⁆ ∈ F.polynomialLayer (i + j) := by
  classical
  rw [← sum_monomial_coefficients p, ← sum_monomial_coefficients q]
  simp only [Finsupp.sum]
  rw [sum_lie_sum (coefficients p).support (coefficients q).support
    (fun α => monomial (R := ℚ) α (coefficients p α))
    (fun β => monomial (R := ℚ) β (coefficients q β))]
  apply Submodule.sum_mem
  intro α _
  apply Submodule.sum_mem
  intro β _
  rw [lie_monomial]
  exact F.monomial_mem_polynomialLayer _ _ (F.lie_mem (hp α) (hq β))

noncomputable def polynomialFiltration : NilpotentLieFiltration (VectorPolynomial σ ℚ L) s where
  layer := F.polynomialLayer
  antitone := fun _ _ hij _ hp α => F.antitone hij (hp α)
  one_eq_top := by
    apply top_unique
    intro p _ α
    simp [F.one_eq_top]
  lie_mem := F.lie_mem_polynomialLayer
  terminal := by
    apply bot_unique
    intro p hp
    change p = 0
    apply coefficients.injective
    ext α
    have h := hp α
    simpa only [F.terminal, Submodule.mem_bot, map_zero, Finsupp.zero_apply] using h

noncomputable def adaptedPolynomialFiltration (w : σ → ℕ) :
    NilpotentLieFiltration (F.adaptedLieSubalgebra w) s :=
  F.polynomialFiltration.restrictLieSubalgebra (F.adaptedLieSubalgebra w)

end Erdos3.NilpotentLieFiltration


namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ τ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem adapted_substitute (w : σ → ℕ) (v : τ → ℕ) (f : σ → MvPolynomial τ ℚ)
    (hf : ∀ i, f i ∈ weightedSupportLE v (w i))
    {p : VectorPolynomial σ ℚ L} (hp : F.Adapted w p) :
    F.Adapted v (VectorPolynomial.substitute f p) := by
  apply (F.adapted_iff_coefficients v _).mpr
  intro α
  rw [coefficients_substitute]
  apply Submodule.sum_mem
  intro β _
  by_cases hc : (MvPolynomial.aeval (R := ℚ) f (MvPolynomial.monomial β 1)).coeff α = 0
  · rw [hc, zero_smul]
    exact Submodule.zero_mem _
  · apply Submodule.smul_mem
    apply F.antitone _ ((F.adapted_iff_coefficients w p).mp hp β)
    exact aeval_monomial_weightedSupport f w v hf β (MvPolynomial.mem_support_iff.mpr hc)

noncomputable def polynomialOrbitSubstitute {w : σ → ℕ} {v : τ → ℕ}
    (f : σ → MvPolynomial τ ℚ) (hf : ∀ i, f i ∈ weightedSupportLE v (w i)) :
    F.PolynomialOrbit w →* F.PolynomialOrbit v where
  toFun p := polynomialOrbitOfLog (VectorPolynomial.substitute f p.log)
    (F.adapted_substitute w v f hf p.adapted)
  map_one' := by
    apply Subtype.ext
    apply NilpotentLieBCHGroup.ext
    exact map_zero (VectorPolynomial.substitute f)
  map_mul' p q := by
    apply Subtype.ext
    apply NilpotentLieBCHGroup.ext
    exact map_lieBCH (VectorPolynomial.substituteLie f) s p.log q.log

@[simp] theorem polynomialOrbitSubstitute_log {w : σ → ℕ} {v : τ → ℕ}
    (f : σ → MvPolynomial τ ℚ) (hf : ∀ i, f i ∈ weightedSupportLE v (w i))
    (p : F.PolynomialOrbit w) :
    (F.polynomialOrbitSubstitute f hf p).log = VectorPolynomial.substitute f p.log := rfl

theorem polynomialOrbitSubstitute_eval {w : σ → ℕ} {v : τ → ℕ}
    (f : σ → MvPolynomial τ ℚ) (hf : ∀ i, f i ∈ weightedSupportLE v (w i))
    (p : F.PolynomialOrbit w) (x : τ → ℤ) (y : σ → ℤ)
    (hxy : ∀ i, MvPolynomial.aeval (R := ℚ) (fun j => (x j : ℚ)) (f i) = (y i : ℚ)) :
    F.polynomialOrbitEval v x (F.polynomialOrbitSubstitute f hf p) = F.polynomialOrbitEval w y p := by
  apply NilpotentLieBCHGroup.ext
  change VectorPolynomial.eval (fun j => (x j : ℚ)) (VectorPolynomial.substitute f p.log) = _
  rw [VectorPolynomial.eval_substitute]
  simp only [hxy]
  rfl

end Erdos3.NilpotentLieFiltration

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.StrideProductBounds
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem additiveBoxDifference_const_mul {R Z : Type*} [CommRing R]
    (n : ℕ) {X : Fin n → Type*} (a : R) (F : (∀ i, X i) → Z → R)
    (u v : ∀ i, X i) (z : Z) :
    additiveBoxDifference n (fun x t => a*F x t) u v z =
      a*additiveBoxDifference n F u v z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [additiveBoxDifference, ← mul_sub]
    exact ih _ (Fin.tail u) (Fin.tail v)

theorem additiveBoxDifference_booleanCoefficient {R Z α : Type*} [CommRing R]
    [DecidableEq α] (n : ℕ) {X : Fin n → Type*}
    (F : Finset α → (∀ i, X i) → Z → R) (s : Finset α)
    (u v : ∀ i, X i) (z : Z) :
    additiveBoxDifference n (fun x t => booleanCoefficient (fun r => F r x t) s) u v z =
      booleanCoefficient (fun r => additiveBoxDifference n (F r) u v z) s := by
  unfold booleanCoefficient
  rw [additiveBoxDifference_sum]
  simp_rw [additiveBoxDifference_const_mul]

theorem full_coefficient_eq_mixed_difference {n : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (hP : ∀ i, P.degreeOf i ≤ 1) :
    P.coeff (SquarefreeIndex.ofFinset (Finset.univ : Finset (Fin n))).val =
      additiveBoxDifference n (fun x (_ : Unit) => MvPolynomial.eval x P)
        (fun _ => 1) (fun _ => 0) () := by
  have he : (fun x (_ : Unit) => MvPolynomial.eval x P) =
      (fun x (_ : Unit) => multiaffineExpansion
        (fun S => P.coeff (SquarefreeIndex.ofFinset S).val) x) := by
    funext x t
    exact multiaffinePolynomial_eval P hP x
  rw [he]
  have h := multiaffineExpansion_box_difference n (X := fun _ => ℝ)
    (fun S (_ : Unit) => P.coeff (SquarefreeIndex.ofFinset S).val)
    (fun _ (x : ℝ) => x) (fun _ => 1) (fun _ => 0) ()
  simpa using h.symm

theorem affine_product_full_difference (n : ℕ) (a b : Fin n → ℝ) :
    additiveBoxDifference n (fun x (_ : Unit) => ∏ i, (a i*x i+b i))
      (fun _ => 1) (fun _ => 0) () = ∏ i, a i := by
  have h := additiveBoxDifference_product n (X := fun _ => ℝ) (fun _ : Unit => (1 : ℝ))
    (fun i (x : ℝ) => a i*x+b i) (fun _ => 1) (fun _ => 0) ()
  simpa using h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem frozenBooleanBlock_full_difference {α : Type*} [Fintype α] [DecidableEq α]
    (n : ℕ) (label : Fin n → Option α) (c : Fin n → Option α → ℝ) (t : Finset α) :
    additiveBoxDifference n
      (fun x (_ : Unit) => booleanBlockValue (resampleGroupCoordinates label c x) t)
      (fun _ => 1) (fun _ => 0) () = ∏ i, (booleanFeature (label i) t : ℝ) := by
  simp_rw [booleanBlockValue_resample]
  exact affine_product_full_difference n _ _

theorem frozenBooleanJet_full_difference {α : Type*} [Fintype α] [DecidableEq α]
    (n : ℕ) (label : Fin n → Option α) (c : Fin n → Option α → ℝ)
    (S s : Finset α) (hlabel : ∀ a, (∃ i, label i = some a) ↔ a ∈ S) :
    additiveBoxDifference n
      (fun x (_ : Unit) => booleanCoefficient
        (fun t => booleanBlockValue (resampleGroupCoordinates label c x) t) s)
      (fun _ => 1) (fun _ => 0) () = if s=S then 1 else 0 := by
  rw [additiveBoxDifference_booleanCoefficient]
  simp_rw [frozenBooleanBlock_full_difference, booleanFeature_product label S hlabel]
  exact booleanCoefficient_monomial S s

theorem frozenBooleanPhase_full_difference {α : Type*} [Fintype α] [DecidableEq α]
    (n : ℕ) (label : Fin n → Option α) (c : Fin n → Option α → ℝ)
    (ξ : Finset α → ℝ) (S : Finset α)
    (hlabel : ∀ a, (∃ i, label i = some a) ↔ a ∈ S) :
    additiveBoxDifference n
      (fun x (_ : Unit) => booleanBlockPhase ξ (resampleGroupCoordinates label c x))
      (fun _ => 1) (fun _ => 0) () = ξ S := by
  unfold booleanBlockPhase
  rw [additiveBoxDifference_sum]
  simp_rw [additiveBoxDifference_const_mul,
    frozenBooleanJet_full_difference n label c S _ hlabel]
  simp

theorem frozenBooleanPhasePolynomial_coefficient {α : Type*} [Fintype α] [DecidableEq α]
    (n : ℕ) (label : Fin n → Option α) (c : Fin n → Option α → ℝ)
    (ξ : Finset α → ℝ) (S : Finset α)
    (hlabel : ∀ a, (∃ i, label i = some a) ↔ a ∈ S) :
    (frozenBooleanPhasePolynomial label c ξ).coeff
      (SquarefreeIndex.ofFinset (Finset.univ : Finset (Fin n))).val = ξ S := by
  rw [full_coefficient_eq_mixed_difference _ (frozenBooleanPhasePolynomial_degree label c ξ)]
  have he : (fun x (_ : Unit) => MvPolynomial.eval x (frozenBooleanPhasePolynomial label c ξ)) =
      (fun x (_ : Unit) => booleanBlockPhase ξ (resampleGroupCoordinates label c x)) := by
    funext x t
    exact frozenBooleanPhasePolynomial_eval label c ξ x
  rw [he]
  exact frozenBooleanPhase_full_difference n label c ξ S hlabel

end Erdos3

end

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators Classical

theorem full_mixed_difference_of_totalDegree {R : Type*} [CommRing R] {n : ℕ}
    (P : MvPolynomial (Fin n) R) (hP : P.totalDegree ≤ n) (u v : Fin n → R) :
    additiveBoxDifference n (fun x (_ : Unit) => eval x P) u v () =
      P.coeff (fullShiftExponent n) * ∏ i, (u i - v i) := by
  have he : (fun x (_ : Unit) => eval x P) =
      (fun x (_ : Unit) => ∑ d ∈ P.support, P.coeff d * ∏ i, x i ^ d i) := by
    funext x _
    conv_lhs => rw [P.as_sum]
    simp only [map_sum, eval_monomial, Finsupp.prod_pow]
  rw [he, additiveBoxDifference_sum]
  have hm (d : Fin n →₀ ℕ) :
      additiveBoxDifference n (fun x (_ : Unit) => P.coeff d * ∏ i, x i ^ d i) u v () =
        P.coeff d * ∏ i, (u i ^ d i - v i ^ d i) :=
    additiveBoxDifference_product n (fun _ : Unit => P.coeff d) (fun i x => x ^ d i) u v ()
  simp_rw [hm]
  rw [Finset.sum_eq_single (fullShiftExponent n)]
  · simp only [fullShiftExponent_apply, pow_one]
  · intro d hd hne
    obtain ⟨i, hi⟩ := (exponent_eq_full_or_missing d ((le_totalDegree hd).trans hP)).resolve_left hne
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [hi, pow_zero, sub_self]), mul_zero]
  · intro hnot
    rw [notMem_support_iff.mp hnot, zero_mul]

theorem full_coefficient_eq_mixed_difference_of_totalDegree {R : Type*} [CommRing R] {n : ℕ}
    (P : MvPolynomial (Fin n) R) (hP : P.totalDegree ≤ n) :
    P.coeff (fullShiftExponent n) =
      additiveBoxDifference n (fun x (_ : Unit) => eval x P) (fun _ => 1) (fun _ => 0) () := by
  rw [full_mixed_difference_of_totalDegree P hP]
  simp

theorem mixed_difference_eq_zero_of_totalDegree_lt {R : Type*} [CommRing R] {n : ℕ}
    (P : MvPolynomial (Fin n) R) (hP : P.totalDegree < n) (u v : Fin n → R) :
    additiveBoxDifference n (fun x (_ : Unit) => eval x P) u v () = 0 := by
  have hz : P.coeff (fullShiftExponent n) = 0 := by
    apply coeff_eq_zero_of_totalDegree_lt
    change P.totalDegree < (fullShiftExponent n).sum (fun _ e => e)
    rwa [fullShiftExponent_sum]
  rw [full_mixed_difference_of_totalDegree P hP.le, hz, zero_mul]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

noncomputable def diagonalMultiaffineScaling {n : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (s : Fin n → ℝ) : MvPolynomial (Fin n) ℝ :=
  subsetPolynomial (fun S => P.coeff (SquarefreeIndex.ofFinset S).val * ∏ i ∈ S, s i)

theorem diagonalMultiaffineScaling_degree {n : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (s : Fin n → ℝ) (i : Fin n) : (diagonalMultiaffineScaling P s).degreeOf i ≤ 1 :=
  subsetPolynomial_degree _ _

theorem diagonalMultiaffineScaling_top {n : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (s : Fin n → ℝ) :
    (diagonalMultiaffineScaling P s).coeff
      (SquarefreeIndex.ofFinset (Finset.univ : Finset (Fin n))).val =
      P.coeff (SquarefreeIndex.ofFinset (Finset.univ : Finset (Fin n))).val * ∏ i, s i := by
  exact subsetPolynomial_coefficient _ _

theorem diagonalMultiaffineScaling_eval {n : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (hP : ∀ i, P.degreeOf i ≤ 1) (s x : Fin n → ℝ) :
    MvPolynomial.eval x (diagonalMultiaffineScaling P s) =
      MvPolynomial.eval (fun i => s i*x i) P := by
  rw [diagonalMultiaffineScaling, subsetPolynomial_eval, multiaffinePolynomial_eval P hP]
  unfold multiaffineExpansion
  simp only [Finset.prod_ite_mem_eq]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.prod_mul_distrib]
  ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical
open CircleFourier

theorem fullSquarefreeExponent_map_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) :
    (SquarefreeIndex.ofFinset (Finset.univ : Finset ι)).val.mapDomain e =
      (SquarefreeIndex.ofFinset (Finset.univ : Finset κ)).val := by
  ext j
  obtain ⟨i,rfl⟩ := e.surjective j
  rw [Finsupp.mapDomain_apply_of_injective e.injective]
  simp [SquarefreeIndex.ofFinset_apply]

theorem fin_multiaffine_polynomial_bias {n : ℕ} (P : MvPolynomial (Fin (n+1)) ℝ)
    (hP : ∀ i, P.degreeOf i ≤ 1) (N : Fin (n+1) → ℕ) (u : Fin (n+1) → ℝ)
    {ζ : ℝ} (hζ : 0 < ζ) (hN : ∀ i, multiaffineBiasBudget n ζ ≤ N i)
    (hbias : ζ ≤ ‖𝔼 x : ∀ i, Fin (N i),
      character ((MvPolynomial.eval (fun i => u i+((x i).val : ℝ)) P : ℝ) : CircleFourier.Circle)‖) :
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ multiaffineBiasBudget n ζ ∧
      ∃ m : ℤ, |P.coeff (SquarefreeIndex.ofFinset (Finset.univ : Finset (Fin (n+1)))).val-
        (m : ℝ)/q| ≤ multiaffineBiasBudget n ζ / ∏ i, (N i : ℝ) := by
  let e := _root_.finSuccEquiv n
  let Q := MvPolynomial.rename e P
  have hQ : ∀ j, Q.degreeOf j ≤ 1 := by
    intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [MvPolynomial.degreeOf_rename_of_injective e.injective]
    exact hP i
  have heval (x : ∀ i : Fin n, Fin (N i.succ)) (t : Fin (N 0)) :
      MvPolynomial.eval
        (fun j => Option.elim j (u 0+(t.val : ℝ)) (fun i => u i.succ+((x i).val : ℝ))) Q =
      MvPolynomial.eval
        (fun i => u i+(((Fin.cons t x : ∀ j : Fin (n+1), Fin (N j)) i).val : ℝ)) P := by
    rw [MvPolynomial.eval_rename]
    apply congrArg (fun z : Fin (n+1) → ℝ => MvPolynomial.eval z P)
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [e]
    · simp [e]
  rw [expect_dependent_fin_cons, Finset.expect_comm] at hbias
  simp_rw [← heval] at hbias
  have h := multiaffine_polynomial_bias Q hQ (fun i => N i.succ) (N 0)
    (fun i => u i.succ) (u 0) hζ (fun i => hN i.succ) (hN 0) hbias
  have hcoeff : Q.coeff (SquarefreeIndex.ofFinset (Finset.univ : Finset (Option (Fin n)))).val =
      P.coeff (SquarefreeIndex.ofFinset (Finset.univ : Finset (Fin (n+1)))).val := by
    rw [← fullSquarefreeExponent_map_equiv e, MvPolynomial.coeff_rename_mapDomain e e.injective]
  simpa only [hcoeff, Fin.prod_univ_succ] using h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical
open CircleFourier

theorem booleanBlockPhase_selected_entry {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (N : Fin (n+1) → Option α → ℕ) (u : Fin (n+1) → Option α → ℝ)
    (ξ : Finset α → ℝ) (label : Fin (n+1) → Option α) (S : Finset α)
    (hlabel : ∀ a, (∃ i, label i = some a) ↔ a ∈ S)
    (hNpos : ∀ g r, 0 < N g r) {ζ : ℝ} (hζ : 0 < ζ)
    (hN : ∀ g, multiaffineBiasBudget n ζ ≤ N g (label g))
    (hbias : ζ ≤ ‖𝔼 x : ∀ g r, Fin (N g r),
      character ((booleanBlockPhase ξ (fun g r => u g r+((x g r).val : ℝ)) : ℝ) :
        CircleFourier.Circle)‖) :
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ multiaffineBiasBudget n ζ ∧
      ∃ m : ℤ, |ξ S-(m : ℝ)/q| ≤
        multiaffineBiasBudget n ζ / ∏ g, (N g (label g) : ℝ) := by
  let : ∀ g r, Nonempty (Fin (N g r)) := fun g r => ⟨⟨0,hNpos g r⟩⟩
  let F := fun x : ∀ g r, Fin (N g r) =>
    character ((booleanBlockPhase ξ (fun g r => u g r+((x g r).val : ℝ)) : ℝ) :
      CircleFourier.Circle)
  obtain ⟨c,hc⟩ := exists_frozen_group_bias label F hbias
  let b := fun g r => u g r+((c g r).val : ℝ)
  let P := frozenBooleanPhasePolynomial label b ξ
  have hphase (t : ∀ g, Fin (N g (label g))) :
      F (resampleGroupCoordinates label c t) =
        character ((MvPolynomial.eval (fun g => u g (label g)+((t g).val : ℝ)) P : ℝ) :
          CircleFourier.Circle) := by
    dsimp only [F,P]
    rw [frozenBooleanPhasePolynomial_eval]
    dsimp only [b]
    rw [intervalCoordinates_resample]
  simp_rw [hphase] at hc
  have h := fin_multiaffine_polynomial_bias P (frozenBooleanPhasePolynomial_degree label b ξ)
    (fun g => N g (label g)) (fun g => u g (label g)) hζ hN hc
  simpa only [P, frozenBooleanPhasePolynomial_coefficient (n+1) label b ξ S hlabel] using h

theorem booleanBlockPhase_entry_approximation {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (N : Fin (n+1) → ℕ) (u : Fin (n+1) → Option α → ℝ) (ξ : Finset α → ℝ)
    (S : Finset α) (hS : S.card ≤ n+1) {ζ : ℝ} (hζ : 0 < ζ)
    (hN : ∀ g, multiaffineBiasBudget n ζ ≤ N g)
    (hbias : ζ ≤ ‖𝔼 x : ∀ g, Option α → Fin (N g),
      character ((booleanBlockPhase ξ (fun g r => u g r+((x g r).val : ℝ)) : ℝ) :
        CircleFourier.Circle)‖) :
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ multiaffineBiasBudget n ζ ∧
      ∃ m : ℤ, |ξ S-(m : ℝ)/q| ≤ multiaffineBiasBudget n ζ / ∏ g, (N g : ℝ) := by
  obtain ⟨label,hlabel⟩ := exists_padded_boolean_labels S (n+1) hS
  have hNp : ∀ g, 0 < N g := fun g => by
    exact_mod_cast (multiaffineBiasBudget_pos n hζ).trans_le (hN g)
  exact booleanBlockPhase_selected_entry (fun g _ => N g) u ξ label S hlabel
    (fun g _ => hNp g) hζ hN hbias

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical
open CircleFourier

theorem fin_multiaffine_strided_bias {n : ℕ} (P : MvPolynomial (Fin (n+1)) ℝ)
    (hP : ∀ i, P.degreeOf i ≤ 1) (N s : Fin (n+1) → ℕ) (hs : ∀ i, 0 < s i)
    (u : Fin (n+1) → ℝ) {ζ : ℝ} (hζ : 0 < ζ)
    (hN : ∀ i, multiaffineBiasBudget n ζ ≤ N i)
    (hbias : ζ ≤ ‖𝔼 x : ∀ i, Fin (N i),
      character ((MvPolynomial.eval (fun i => u i+(s i : ℝ)*((x i).val : ℝ)) P : ℝ) :
        CircleFourier.Circle)‖) :
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ multiaffineBiasBudget n ζ * ∏ i, (s i : ℝ) ∧
      ∃ m : ℤ, |P.coeff (SquarefreeIndex.ofFinset (Finset.univ : Finset (Fin (n+1)))).val-
        (m : ℝ)/D| ≤ multiaffineBiasBudget n ζ / ∏ i, ((s i : ℝ)*(N i : ℝ)) := by
  let A := diagonalMultiaffineScaling P (fun i => (s i : ℝ))
  have hsr : ∀ i, (0 : ℝ) < s i := fun i => by exact_mod_cast hs i
  have heval (x : ∀ i, Fin (N i)) :
      MvPolynomial.eval (fun i => u i/(s i : ℝ)+((x i).val : ℝ)) A =
      MvPolynomial.eval (fun i => u i+(s i : ℝ)*((x i).val : ℝ)) P := by
    rw [diagonalMultiaffineScaling_eval P hP]
    apply congrArg (fun z : Fin (n+1) → ℝ => MvPolynomial.eval z P)
    funext i
    rw [mul_add, mul_div_cancel₀ _ (hsr i).ne']
  obtain ⟨q,hq,hqQ,m,hm⟩ := fin_multiaffine_polynomial_bias A
    (diagonalMultiaffineScaling_degree P _) N (fun i => u i/(s i : ℝ)) hζ hN
    (by simpa only [heval] using hbias)
  let S := ∏ i, s i
  have hSp : 0 < S := Finset.prod_pos (fun i _ => hs i)
  have hSr : (0 : ℝ) < S := by exact_mod_cast hSp
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have happrox : |P.coeff (SquarefreeIndex.ofFinset (Finset.univ : Finset (Fin (n+1)))).val*
      (S : ℝ)-(m : ℝ)/q| ≤ multiaffineBiasBudget n ζ / ∏ i, (N i : ℝ) := by
    simpa only [A, diagonalMultiaffineScaling_top, S, Nat.cast_prod] using hm
  refine ⟨q*S,Nat.mul_pos hq hSp,?_,m,?_⟩
  · simpa only [Nat.cast_mul, S, Nat.cast_prod] using mul_le_mul_of_nonneg_right hqQ hSr.le
  · have he : P.coeff (SquarefreeIndex.ofFinset (Finset.univ : Finset (Fin (n+1)))).val-
        (m : ℝ)/(q*S : ℕ) =
        (P.coeff (SquarefreeIndex.ofFinset (Finset.univ : Finset (Fin (n+1)))).val*
          (S : ℝ)-(m : ℝ)/q)/S := by
      push_cast
      field_simp
    rw [he, abs_div, abs_of_pos hSr]
    apply (div_le_div_of_nonneg_right happrox hSr.le).trans_eq
    rw [div_div, Finset.prod_mul_distrib]
    simp only [S, Nat.cast_prod]
    congr 1
    ring

end Erdos3

end

section

namespace Erdos3

open CircleFourier
open scoped BigOperators Classical

theorem multilinear_slice_bias_approximation {M : Type*} [AddCommGroup M] [Module ℝ M]
    {n : ℕ} (F : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (n + 1) => M) ℝ)
    (b w : Fin (n + 1) → M) (N s : Fin (n + 1) → ℕ)
    (hs : ∀ i, 0 < s i) (u : Fin (n + 1) → ℝ) {ζ : ℝ} (hζ : 0 < ζ)
    (hN : ∀ i, multiaffineBiasBudget n ζ ≤ N i)
    (hbias : ζ ≤ ‖𝔼 x : ∀ i, Fin (N i),
      character ((F (fun i => b i + (u i + (s i : ℝ) * ((x i).val : ℝ)) • w i) : ℝ) :
        CircleFourier.Circle)‖) :
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ multiaffineBiasBudget n ζ * ∏ i, (s i : ℝ) ∧
      ∃ m : ℤ, |F w - (m : ℝ) / D| ≤
        multiaffineBiasBudget n ζ / ∏ i, ((s i : ℝ) * (N i : ℝ)) := by
  have hb : ζ ≤ ‖𝔼 x : ∀ i, Fin (N i),
      character ((MvPolynomial.eval (fun i => u i + (s i : ℝ) * ((x i).val : ℝ))
        (multilinearSlicePolynomial F b w) : ℝ) : CircleFourier.Circle)‖ := by
    simpa only [multilinearSlicePolynomial_eval] using hbias
  have h := fin_multiaffine_strided_bias (multilinearSlicePolynomial F b w)
    (multilinearSlicePolynomial_degree F b w) N s hs u hζ hN hb
  simpa only [multilinearSlicePolynomial_top] using h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical
open CircleFourier

theorem booleanBlockPhase_strided_selected_entry {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α]
    (N s : Fin (n+1) → Option α → ℕ) (u : Fin (n+1) → Option α → ℝ)
    (ξ : Finset α → ℝ) (label : Fin (n+1) → Option α) (S : Finset α)
    (hlabel : ∀ a, (∃ i, label i = some a) ↔ a ∈ S)
    (hNpos : ∀ g r, 0 < N g r) (hs : ∀ g, 0 < s g (label g))
    {ζ : ℝ} (hζ : 0 < ζ) (hN : ∀ g, multiaffineBiasBudget n ζ ≤ N g (label g))
    (hbias : ζ ≤ ‖𝔼 x : ∀ g r, Fin (N g r),
      character ((booleanBlockPhase ξ (fun g r => u g r+(s g r : ℝ)*((x g r).val : ℝ)) : ℝ) :
        CircleFourier.Circle)‖) :
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ multiaffineBiasBudget n ζ * ∏ g, (s g (label g) : ℝ) ∧
      ∃ m : ℤ, |ξ S-(m : ℝ)/D| ≤ multiaffineBiasBudget n ζ /
        ∏ g, ((s g (label g) : ℝ)*(N g (label g) : ℝ)) := by
  let : ∀ g r, Nonempty (Fin (N g r)) := fun g r => ⟨⟨0,hNpos g r⟩⟩
  let F := fun x : ∀ g r, Fin (N g r) =>
    character ((booleanBlockPhase ξ (fun g r => u g r+(s g r : ℝ)*((x g r).val : ℝ)) : ℝ) :
      CircleFourier.Circle)
  obtain ⟨c,hc⟩ := exists_frozen_group_bias label F hbias
  let b := fun g r => u g r+(s g r : ℝ)*((c g r).val : ℝ)
  let P := frozenBooleanPhasePolynomial label b ξ
  have hphase (t : ∀ g, Fin (N g (label g))) :
      F (resampleGroupCoordinates label c t) =
        character ((MvPolynomial.eval
          (fun g => u g (label g)+(s g (label g) : ℝ)*((t g).val : ℝ)) P : ℝ) :
          CircleFourier.Circle) := by
    dsimp only [F,P]
    rw [frozenBooleanPhasePolynomial_eval]
    dsimp only [b]
    rw [progressionCoordinates_resample]
  simp_rw [hphase] at hc
  have h := fin_multiaffine_strided_bias P (frozenBooleanPhasePolynomial_degree label b ξ)
    (fun g => N g (label g)) (fun g => s g (label g)) hs (fun g => u g (label g)) hζ hN hc
  simpa only [P, frozenBooleanPhasePolynomial_coefficient (n+1) label b ξ S hlabel] using h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem stride_product_le {I : Type*} [Fintype I] (s : I → ℕ) {R : ℝ}
    (hs : ∀ i, (s i : ℝ) ≤ R) : (∏ i, (s i : ℝ)) ≤ R^Fintype.card I := by
  calc
    _ ≤ ∏ _i : I, R := Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => hs i)
    _ = _ := by simp

theorem stride_product_error_le {I : Type*} [Fintype I] (N s : I → ℕ)
    (hN : ∀ i, 0 < N i) (hs : ∀ i, 0 < s i) {C A : ℝ} (hC : 0 < C) (hA : 0 ≤ A) :
    A/(C*∏ i, ((s i : ℝ)*(N i : ℝ))) ≤ A/(C*∏ i, (N i : ℝ)) := by
  have hp : (0 : ℝ) < ∏ i, (N i : ℝ) :=
    Finset.prod_pos (fun i _ => by exact_mod_cast hN i)
  apply div_le_div_of_nonneg_left hA (mul_pos hC hp)
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _)
  intro i _
  have hsi : (1 : ℝ) ≤ s i := by exact_mod_cast hs i
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) hsi

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.DualDerivativeRemoval
noncomputable section
namespace OAI

section

namespace Erdos3

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

namespace NilpotentLieBCHGroup

variable {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem dualLogDerivative_sub_tangent_mem (hs : 1 ≤ s)
    (U : LieSubalgebra ℚ L) (V : Submodule ℚ L)
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V)
    (z : DualGroup hnil) (hb : dualBaseLinear z.coord ∈ U)
    (hbr : ⁅dualBaseLinear z.coord, dualTangentLinear z.coord⁆ ∈ V) :
    dualLogDerivative z - dualTangentLinear z.coord ∈ V := by
  let S := dualBaseSubalgebra U
  let I := dualInvariantTangentIdeal U V hUV
  let a : S := ⟨z.coord, ⟨hb, by trivial⟩⟩
  let b : S := ⟨-dualConstantLie (dualBaseLinear z.coord), by
    change dualBaseLinear (-dualConstantLie (dualBaseLinear z.coord)) ∈ U ∧ _
    constructor
    · rw [map_neg, dualBaseLinear_constant]
      exact U.neg_mem hb
    · trivial⟩
  have hab : ⁅a, b⁆ ∈ I := by
    change dualBaseLinear ⁅z.coord, -dualConstantLie (dualBaseLinear z.coord)⁆ = 0 ∧
      dualTangentLinear ⁅z.coord, -dualConstantLie (dualBaseLinear z.coord)⁆ ∈ V
    simp only [dualBaseLinear_lie, dualTangentLinear_lie, map_neg,
      dualBaseLinear_constant, dualTangentLinear_constant, neg_zero, lie_zero,
      zero_add, lie_neg, lie_self]
    rw [lie_skew]
    exact ⟨trivial, hbr⟩
  have he : lieBCH s a b - (a + b) ∈ I := by
    apply (lieQuotientMap_eq_zero I _).mp
    rw [map_sub, map_add, map_lieBCH]
    have hzero : ⁅lieQuotientMap I a, lieQuotientMap I b⁆ = 0 := by
      rw [← LieHom.map_lie]
      exact (lieQuotientMap_eq_zero I _).mpr hab
    rw [lieBCH_eq_add_of_lie_eq_zero_pos hs hzero, sub_self]
  have h := he.2
  change dualTangentLinear (S.incl (lieBCH s a b - (a + b))) ∈ V at h
  simp only [map_sub, map_add, map_lieBCH] at h
  change dualTangentLinear
      (lieBCH s z.coord (-dualConstantLie (dualBaseLinear z.coord))) -
    (dualTangentLinear z.coord +
      dualTangentLinear (-dualConstantLie (dualBaseLinear z.coord))) ∈ V at h
  simp only [map_neg, dualTangentLinear_constant, neg_zero, add_zero] at h
  exact h

end NilpotentLieBCHGroup

namespace NilpotentLieFiltration

open NilpotentLieBCHGroup

variable {s : ℕ} (F : NilpotentLieFiltration L s)

theorem dualLogDerivative_sub_tangent_mem_layer (hs : 1 ≤ s) {i j : ℕ}
    (z : DualGroup F.lowerCentralSeries_eq_bot)
    (hb : dualBaseLinear z.coord ∈ F.layer i)
    (ht : dualTangentLinear z.coord ∈ F.layer j) :
    dualLogDerivative z - dualTangentLinear z.coord ∈ F.layer (i + j) := by
  exact dualLogDerivative_sub_tangent_mem hs ⊤ (F.layerIdeal (i + j)).toSubmodule
    (fun _ _ _ hv => (F.layerIdeal _).lie_mem hv) z (by trivial) (F.lie_mem hb ht)

theorem logDerivative_current_layer_relation (hs : 1 ≤ s)
    (U : LieSubalgebra ℚ L) (V : Submodule ℚ L)
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V) (j : ℕ)
    (z : DualGroup F.lowerCentralSeries_eq_bot) (hb : dualBaseLinear z.coord ∈ U)
    (hbr : ⁅dualBaseLinear z.coord, dualTangentLinear z.coord⁆ ∈ V ⊔ F.layer (j + 1)) :
    dualLogDerivative z - dualTangentLinear z.coord ∈ V ⊔ F.layer (j + 1) :=
  dualLogDerivative_sub_tangent_mem hs U (V ⊔ F.layer (j + 1))
    (F.invariant_sup_layer U V hUV (j + 1)) z hb hbr

end NilpotentLieFiltration
end Erdos3

end

section

namespace Erdos3

namespace NilpotentLieBCHGroup

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

@[simp] theorem dualLogDerivative_one : dualLogDerivative (1 : DualGroup hnil) = 0 := by
  simp only [dualLogDerivative, map_one, inv_one, mul_one, coord_one, map_zero]

theorem dualLogDerivative_inv (z : DualGroup hnil) :
    dualLogDerivative z⁻¹ = -dualAdjoint (dualBaseHom z)⁻¹ (dualLogDerivative z) := by
  have h := dualLogDerivative_mul z z⁻¹
  rw [mul_inv_cancel, dualLogDerivative_one] at h
  have he := congrArg (dualAdjoint (dualBaseHom z)⁻¹) h
  rw [dualAdjoint_zero, dualAdjoint_add, dualAdjoint_inv_cancel] at he
  apply eq_neg_iff_add_eq_zero.mpr
  simpa only [add_comm] using he.symm

theorem dualLogDerivative_remove (a z c : DualGroup hnil) :
    dualLogDerivative (a⁻¹ * z * c⁻¹) =
      dualAdjoint (dualBaseHom a)⁻¹ (dualLogDerivative z - dualLogDerivative a) -
        dualAdjoint (dualBaseHom (a⁻¹ * z * c⁻¹)) (dualLogDerivative c) := by
  simp only [dualLogDerivative_mul, dualLogDerivative_inv, map_mul, map_inv,
    dualAdjoint_mul, dualAdjoint_neg, dualAdjoint_sub]
  abel

theorem dualDerivativeSystem_remove (a z c : DualGroup hnil) (small rational extra : L)
    (hsystem : dualLogDerivative z = small + dualAdjoint (dualBaseHom z) rational + extra) :
    dualLogDerivative (a⁻¹ * z * c⁻¹) =
      dualAdjoint (dualBaseHom a)⁻¹ (small - dualLogDerivative a) +
        dualAdjoint (dualBaseHom (a⁻¹ * z * c⁻¹))
          (dualAdjoint (dualBaseHom c) rational - dualLogDerivative c) +
        dualAdjoint (dualBaseHom a)⁻¹ extra := by
  rw [dualLogDerivative_remove, hsystem]
  simp only [map_mul, map_inv, dualAdjoint_mul, dualAdjoint_add, dualAdjoint_sub,
    dualAdjoint_inv_cancel]
  abel

end NilpotentLieBCHGroup

namespace NilpotentLieFiltration

open NilpotentLieBCHGroup

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem derivative_removal_preserves_quotient_layers
    (U : LieSubalgebra ℚ L) (V : Submodule ℚ L)
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V) (j : ℕ)
    (a c : DualGroup F.lowerCentralSeries_eq_bot)
    (haU : dualBaseLinear a.coord ∈ U) (hcU : dualBaseLinear c.coord ∈ U)
    (haV : dualTangentLinear a.coord ∈ V) (hcV : dualTangentLinear c.coord ∈ V)
    (small rational : L) (hsmall : small ∈ V ⊔ F.layer j)
    (hrational : rational ∈ V ⊔ F.layer j) :
    dualAdjoint (dualBaseHom a)⁻¹ (small - dualLogDerivative a) ∈ V ⊔ F.layer j ∧
      dualAdjoint (dualBaseHom c) rational - dualLogDerivative c ∈ V ⊔ F.layer j := by
  have hYa := dualLogDerivative_mem_of_invariant U V hUV a haU haV
  have hYc := dualLogDerivative_mem_of_invariant U V hUV c hcU hcV
  have hW := F.invariant_sup_layer U V hUV j
  constructor
  · apply dualAdjoint_mem_of_invariant U (V ⊔ F.layer j) hW _ (U.neg_mem haU)
    exact (V ⊔ F.layer j).sub_mem hsmall (Submodule.mem_sup_left hYa)
  · exact (V ⊔ F.layer j).sub_mem
      (dualAdjoint_mem_of_invariant U (V ⊔ F.layer j) hW _ hcU rational hrational)
      (Submodule.mem_sup_left hYc)

end NilpotentLieFiltration
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.SitePhaseCauchySchwarz
noncomputable section
namespace OAI

section

namespace Erdos3

open CircleFourier
open scoped BigOperators Classical

theorem boxPhaseMoment_character {X : Type*} [Fintype X] (h : ℕ)
    (P : (Fin h → X) → ℝ) :
    boxPhaseMoment h (fun x => character (P x : CircleFourier.Circle)) =
      𝔼 u, 𝔼 v, character
        ((additiveBoxDifference h (fun x (_ : Unit) => P x) u v () : ℝ) : CircleFourier.Circle) := by
  unfold boxPhaseMoment
  simp_rw [iteratedBoxDifference_character]

theorem assigned_phase_cauchySchwarz {h : ℕ} {S X : Type*}
    [Fintype S] [Fintype X] [Nonempty X] (hh : 0 < h)
    (P : (Fin h → X) → ℝ) (assignment : S → Fin h)
    (U : S → (Fin h → X) → ℂ) (hU : ∀ s x, ‖U s x‖ ≤ 1)
    (hmiss : ∀ s, MissesBoxCoordinate (U s) (assignment s)) :
    ‖𝔼 x, character (P x : CircleFourier.Circle) * ∏ s, U s x‖ ^ (2 ^ h) ≤
      ‖𝔼 u, 𝔼 v, character
        ((additiveBoxDifference h (fun x (_ : Unit) => P x) u v () : ℝ) : CircleFourier.Circle)‖ := by
  have hc := assigned_site_cauchySchwarz hh
    (fun x => character (P x : CircleFourier.Circle)) assignment U hU hmiss
  rw [boxPhaseMoment_character] at hc
  exact hc.trans (Complex.re_le_norm _)

theorem assigned_phase_bias {h : ℕ} {S X : Type*}
    [Fintype S] [Fintype X] [Nonempty X] (hh : 0 < h)
    (P : (Fin h → X) → ℝ) (assignment : S → Fin h)
    (U : S → (Fin h → X) → ℂ) (hU : ∀ s x, ‖U s x‖ ≤ 1)
    (hmiss : ∀ s, MissesBoxCoordinate (U s) (assignment s))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hbias : δ ≤ ‖𝔼 x, character (P x : CircleFourier.Circle) * ∏ s, U s x‖) :
    δ ^ (2 ^ h) ≤ ‖𝔼 u, 𝔼 v, character
      ((additiveBoxDifference h (fun x (_ : Unit) => P x) u v () : ℝ) : CircleFourier.Circle)‖ :=
  (pow_le_pow_left₀ hδ hbias _).trans (assigned_phase_cauchySchwarz hh P assignment U hU hmiss)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.UniformResidueSmallPeriod
noncomputable section
namespace OAI


namespace Erdos3

open scoped BigOperators Classical Matrix

theorem uniformPMF_map_fiber {G H : Type*} [Fintype G] [Nonempty G]
    [DecidableEq H] (f : G → H) (y : H) :
    ((PMF.uniformOnFinite G).map f y).toReal =
      ((Finset.univ.filter (fun x => f x = y)).card : ℝ) / Fintype.card G := by
  classical
  rw [pmf_map_toReal_indicator, tsum_fintype]
  simp only [PMF.uniformOnFinite_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

theorem uniformPMF_map_hom_image {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] (f : G →+ H) (y : H) :
    ((PMF.uniformOnFinite G).map f y).toReal =
      if y ∈ f.range then (Nat.card f.range : ℝ)⁻¹ else 0 := by
  classical
  rw [uniformPMF_map_fiber]
  by_cases hy : y ∈ f.range
  · simp only [hy, ite_true]
    have he := AddMonoidHom.card_fiber_eq_of_mem_range f hy
      (show (0 : H) ∈ Set.range f from ⟨0, f.map_zero⟩)
    have hk : (Finset.univ.filter (fun x => f x = 0)).card = Fintype.card f.ker := by
      simp [Fintype.card_subtype, AddMonoidHom.mem_ker]
    have hc : Fintype.card f.ker * Fintype.card f.range = Fintype.card G := by
      simpa only [AddSubgroup.index_ker, Nat.card_eq_fintype_card] using f.ker.card_mul_index
    rw [he, hk, ← hc, Nat.cast_mul, Nat.card_eq_fintype_card]
    have hkn : (Fintype.card f.ker : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp
  · simp only [hy, ite_false]
    have hz : Finset.univ.filter (fun x => f x = y) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hy ⟨x, (Finset.mem_filter.mp hx).2⟩
    simp [hz]

theorem uniformPMF_map_hom_index {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] (f : G →+ H) (y : H) :
    ((PMF.uniformOnFinite G).map f y).toReal =
      (if y ∈ f.range then (f.range.index : ℝ) else 0) / Fintype.card H := by
  classical
  rw [uniformPMF_map_hom_image]
  by_cases hy : y ∈ f.range
  · simp only [hy, ite_true]
    have hcard : (Nat.card f.range : ℝ) * f.range.index = Fintype.card H := by
      have h := f.range.card_mul_index
      rw [Nat.card_eq_fintype_card (α := H)] at h
      exact_mod_cast h
    have hn : (Nat.card f.range : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    have hh : (Fintype.card H : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    apply (eq_div_iff hh).mpr
    rw [← hcard, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  · simp [hy]

theorem uniformResidueMatrix_image_mask {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℤ) (d : ℕ) [NeZero d]
    (hperiod : integerScalarLattice I (d : ℤ) ≤ A.mulVecLin.range) (v : I → ℤ) :
    ((PMF.uniformOnFinite (J → ZMod d)).map
      (fun x => integerResidueMatrix A d *ᵥ x) (integerResidueMap I d v)).toReal =
        coefficientImageMultiplier A v / (d : ℝ) ^ Fintype.card I := by
  classical
  let f := (integerResidueMatrix A d).mulVecLin.toAddMonoidHom
  have hr : f.range = (residueLatticeImage A.mulVecLin.range d).toAddSubgroup := by
    ext y
    exact (integerMatrixResidue_mem A d y).symm
  have hm : integerResidueMap I d v ∈ f.range ↔ v ∈ A.mulVecLin.range := by
    rw [hr]
    exact (residueLatticeImage_mem_iff _ _ hperiod v).symm
  have hi : f.range.index = A.mulVecLin.range.toAddSubgroup.index := by
    rw [hr, residueLatticeImage_index _ _ hperiod]
  change ((PMF.uniformOnFinite (J → ZMod d)).map f _).toReal = _
  rw [uniformPMF_map_hom_index]
  simp only [hm, hi, coefficientImageMultiplier, Fintype.card_fun, ZMod.card, Nat.cast_pow]

end Erdos3


namespace Erdos3

open scoped BigOperators Classical Matrix

theorem residueLatticeImage_index_le_period {I : Type*} [Fintype I]
    (L : Submodule ℤ (I → ℤ)) (d m : ℕ) [NeZero m]
    (hperiod : integerScalarLattice I (m : ℤ) ≤ L) :
    (residueLatticeImage L d).toAddSubgroup.index ≤ m ^ Fintype.card I := by
  have hcard := residueLatticeImage_card_mul_index L m hperiod
  have hn : L.toAddSubgroup.index ≠ 0 := by
    intro h
    rw [h, mul_zero] at hcard
    exact pow_ne_zero _ (NeZero.ne m) hcard.symm
  have hd := L.toAddSubgroup.index_map_dvd (f := (integerResidueMap I d).toAddMonoidHom)
    (integerResidueMap_surjective I d)
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd).trans
    (residueLatticeImage_index_le L m hperiod)

theorem uniformResidueMatrix_density_bound {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℤ) (d m : ℕ) [NeZero d] [NeZero m]
    (hperiod : integerScalarLattice I (m : ℤ) ≤ A.mulVecLin.range) (r : I → ZMod d) :
    (d : ℝ) ^ Fintype.card I *
      (((PMF.uniformOnFinite (J → ZMod d)).map
        (fun x => integerResidueMatrix A d *ᵥ x)) r).toReal ≤ (m : ℝ) ^ Fintype.card I := by
  let f := (integerResidueMatrix A d).mulVecLin.toAddMonoidHom
  have hr : f.range = (residueLatticeImage A.mulVecLin.range d).toAddSubgroup := by
    ext y
    exact (integerMatrixResidue_mem A d y).symm
  have hi : (f.range.index : ℝ) ≤ (m : ℝ) ^ Fintype.card I := by
    rw [hr]
    exact_mod_cast residueLatticeImage_index_le_period A.mulVecLin.range d m hperiod
  have hc : (Fintype.card (I → ZMod d) : ℝ) = (d : ℝ) ^ Fintype.card I := by
    simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow]
  have hc0 : (Fintype.card (I → ZMod d) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  change (d : ℝ) ^ Fintype.card I * (((PMF.uniformOnFinite (J → ZMod d)).map f) r).toReal ≤ _
  rw [uniformPMF_map_hom_index, ← hc]
  by_cases h : r ∈ f.range
  · simp only [h, ite_true]
    convert hi using 1
    field_simp
  · simp only [h, ite_false, zero_div, mul_zero]
    positivity

theorem uniformResidueMatrix_family_density_bound {T : Type*} [Fintype T]
    {I J B : T → Type*} [∀ t, Fintype (I t)] [∀ t, Fintype (J t)]
    [∀ t, DecidableEq (J t)] [∀ t, Fintype (B t)]
    (A : ∀ t, Matrix (I t) (J t) ℤ) (d period : ℕ) [NeZero d] [NeZero period]
    (hperiod : ∀ t, integerScalarLattice (I t) (period : ℤ) ≤ (A t).mulVecLin.range)
    (r : ∀ t, I t → B t → ZMod d) :
    (∏ t, ∏ i : B t, (d : ℝ) ^ Fintype.card (I t) *
      (((PMF.uniformOnFinite (J t → ZMod d)).map
        (fun z => integerResidueMatrix (A t) d *ᵥ z)) (fun x => r t x i)).toReal) ≤
      ∏ t, ∏ _i : B t, (period : ℝ) ^ Fintype.card (I t) := by
  apply Finset.prod_le_prod₀
  · intro t _
    positivity
  · intro t _
    apply Finset.prod_le_prod₀
    · intro i _
      positivity
    · intro i _
      exact uniformResidueMatrix_density_bound (A t) d period (hperiod t) (fun x => r t x i)

end Erdos3


namespace Erdos3

open scoped BigOperators Classical Matrix

theorem uniformPMF_map_hom_toReal_eq_of_sub_mem {G H : Type*}
    [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
    (f : G →+ H) {x y : H} (hxy : x - y ∈ f.range) :
    (((PMF.uniformOnFinite G).map f) x).toReal =
      (((PMF.uniformOnFinite G).map f) y).toReal := by
  have hmem : x ∈ f.range ↔ y ∈ f.range := by
    constructor
    · intro hx
      simpa only [sub_sub_cancel] using f.range.sub_mem hx hxy
    · intro hy
      simpa only [sub_add_cancel] using f.range.add_mem hxy hy
  simp only [uniformPMF_map_hom_image, hmem]

theorem uniformResidueMatrix_toReal_eq_of_period {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℤ) (d period : ℕ) [NeZero d]
    (hperiod : integerScalarLattice I (period : ℤ) ≤ A.mulVecLin.range)
    (v w : I → ℤ) (hvw : integerResidueMap I period v = integerResidueMap I period w) :
    (((PMF.uniformOnFinite (J → ZMod d)).map
      (fun z => integerResidueMatrix A d *ᵥ z)) (integerResidueMap I d v)).toReal =
    (((PMF.uniformOnFinite (J → ZMod d)).map
      (fun z => integerResidueMatrix A d *ᵥ z)) (integerResidueMap I d w)).toReal := by
  have hdiff : v - w ∈ A.mulVecLin.range := by
    apply hperiod
    rw [← integerResidueMap_ker, LinearMap.mem_ker, map_sub, hvw, sub_self]
  have himage : integerResidueMap I d (v - w) ∈ residueLatticeImage A.mulVecLin.range d :=
    ⟨v - w, hdiff, rfl⟩
  obtain ⟨z, hz⟩ := (integerMatrixResidue_mem A d _).mp himage
  apply uniformPMF_map_hom_toReal_eq_of_sub_mem (integerResidueMatrix A d).mulVecLin.toAddMonoidHom
  exact ⟨z, hz.trans (map_sub (integerResidueMap I d) v w)⟩

noncomputable def uniformResidueSmallPeriodDensity {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq J] (A : Matrix I J ℤ) (d period : ℕ) [NeZero d]
    (r : I → ZMod period) : ℝ :=
  (d : ℝ) ^ Fintype.card I *
    (((PMF.uniformOnFinite (J → ZMod d)).map
      (fun z => integerResidueMatrix A d *ᵥ z))
        (fun i => ((r i).val : ZMod d))).toReal

theorem uniformResidueSmallPeriodDensity_apply {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℤ) (d period : ℕ) [NeZero d] [NeZero period]
    (hperiod : integerScalarLattice I (period : ℤ) ≤ A.mulVecLin.range) (v : I → ℤ) :
    uniformResidueSmallPeriodDensity A d period (integerResidueMap I period v) =
      (d : ℝ) ^ Fintype.card I *
        (((PMF.uniformOnFinite (J → ZMod d)).map
          (fun z => integerResidueMatrix A d *ᵥ z)) (integerResidueMap I d v)).toReal := by
  unfold uniformResidueSmallPeriodDensity
  congr 1
  have h := uniformResidueMatrix_toReal_eq_of_period A d period hperiod
    (fun i => (((v i : ZMod period).val : ℕ) : ℤ)) v (by
      ext i
      simp only [integerResidueMap_apply, Int.cast_natCast, ZMod.natCast_zmod_val])
  simpa only [integerResidueMap, LinearMap.coe_mk, AddHom.coe_mk, Int.cast_natCast] using h

theorem uniformResidueSmallPeriodDensity_bounds {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℤ) (d period : ℕ) [NeZero d] [NeZero period]
    (hperiod : integerScalarLattice I (period : ℤ) ≤ A.mulVecLin.range) (r : I → ZMod period) :
    0 ≤ uniformResidueSmallPeriodDensity A d period r ∧
      uniformResidueSmallPeriodDensity A d period r ≤ (period : ℝ) ^ Fintype.card I := by
  constructor
  · exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) ENNReal.toReal_nonneg
  · exact uniformResidueMatrix_density_bound A d period hperiod _

end Erdos3

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.TopSupportSubstitution
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators Classical

theorem mem_weightedSupportLE_one_iff {σ R : Type*} [CommRing R]
    (P : MvPolynomial σ R) (d : ℕ) :
    P ∈ weightedSupportLE (1 : σ → ℕ) d ↔ P.totalDegree ≤ d := by
  simpa only [weightedTotalDegree_one] using mem_weightedSupportLE_iff (1 : σ → ℕ) d P

theorem weightedSupportLT_aeval {σ τ R : Type*} [CommRing R]
    (w : σ → ℕ) (v : τ → ℕ) (f : σ → MvPolynomial τ R)
    (hf : ∀ i, f i ∈ weightedSupportLE v (w i))
    {P : MvPolynomial σ R} {d : ℕ} (hP : P ∈ weightedSupportLT w d) :
    aeval f P ∈ weightedSupportLT v d := by
  rw [← P.support_sum_monomial_coeff, map_sum]
  apply (weightedSupportLT v d).sum_mem
  intro a ha b hb
  have hap : Finsupp.weight w a < d := hP ha
  exact (weightedSupportLE_aeval_monomial w v f hf a _ hb).trans_lt hap

theorem polynomialTranslate_sub_mem_weightedSupportLT {σ R : Type*} [CommRing R]
    (base : σ → R) (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    {P : MvPolynomial σ R} {d : ℕ} (hP : P ∈ weightedSupportLE w d) :
    polynomialTranslate base P - P ∈ weightedSupportLT w d := by
  have hexp : P = ∑ a ∈ P.support, P.coeff a • monomial a (1 : R) := by
    simpa only [smul_monomial, smul_eq_mul, mul_one] using P.as_sum
  have he := congrArg (fun Q => polynomialTranslate base Q - Q) hexp
  simp only [map_sum, map_smul, ← Finset.sum_sub_distrib, ← smul_sub] at he
  rw [he]
  apply (weightedSupportLT w d).sum_mem
  intro a ha
  apply (weightedSupportLT w d).smul_mem
  intro b hb
  have hap : Finsupp.weight w a ≤ d := hP ha
  exact ((polynomialTranslate_monomial_bounds base w hw a).2 hb).trans_le hap

theorem fullShiftExponent_weight (n : ℕ) :
    Finsupp.weight (1 : Fin n → ℕ) (fullShiftExponent n) = n := by
  simpa only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] using
    fullShiftExponent_sum n

theorem full_coefficient_zero_of_lower_support {R : Type*} [CommRing R] {n : ℕ}
    {P : MvPolynomial (Fin n) R} (hP : P ∈ weightedSupportLT (1 : Fin n → ℕ) n) :
    P.coeff (fullShiftExponent n) = 0 := by
  by_contra hn
  have hlt : Finsupp.weight (1 : Fin n → ℕ) (fullShiftExponent n) < n :=
    hP (mem_support_iff.mpr hn)
  rw [fullShiftExponent_weight] at hlt
  exact (lt_irrefl n) hlt

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.AffineShiftPolynomial
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators Classical

noncomputable def affineShiftCoordinate {I : Type*} {n : ℕ}
    (base : I → ℝ) (direction : Fin n → I → ℝ) (i : I) : MvPolynomial (Fin n) ℝ :=
  C (base i) + ∑ j, C (direction j i) * X j

noncomputable def affineShiftPullback {I : Type*} {n : ℕ}
    (base : I → ℝ) (direction : Fin n → I → ℝ) :
    MvPolynomial I ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  aeval (affineShiftCoordinate base direction)

theorem affineShiftPullback_eval {I : Type*} {n : ℕ}
    (base : I → ℝ) (direction : Fin n → I → ℝ)
    (P : MvPolynomial I ℝ) (t : Fin n → ℝ) :
    eval t (affineShiftPullback base direction P) =
      eval (fun i => base i + ∑ j, direction j i * t j) P := by
  change (aeval t) ((aeval (affineShiftCoordinate base direction)) P) =
    (aeval (fun i => base i + ∑ j, direction j i * t j)) P
  rw [comp_aeval_apply]
  simp only [affineShiftCoordinate, map_add, map_sum, map_mul, aeval_C, aeval_X,
    Algebra.algebraMap_self_apply]

theorem affineShiftCoordinate_degree {I : Type*} {n : ℕ}
    (base : I → ℝ) (direction : Fin n → I → ℝ) (i : I) :
    (affineShiftCoordinate base direction i).totalDegree ≤ 1 := by
  apply (totalDegree_add _ _).trans
  apply max_le
  · simp only [totalDegree_C, zero_le]
  · apply totalDegree_finsetSum_le
    intro j _
    exact (totalDegree_mul _ _).trans (by simp)

theorem affineShiftPullback_degree {I : Type*} {n d : ℕ}
    (base : I → ℝ) (direction : Fin n → I → ℝ)
    (P : MvPolynomial I ℝ) (hP : P.totalDegree ≤ d) :
    (affineShiftPullback base direction P).totalDegree ≤ d := by
  simpa only [affineShiftPullback, aeval_eq_eval₂Hom, algebraMap_eq, Nat.mul_one] using polynomial_substitution_totalDegree_le P
    (affineShiftCoordinate base direction) (affineShiftCoordinate_degree base direction) hP

theorem affineShift_full_difference {I : Type*} {n : ℕ}
    (base : I → ℝ) (direction : Fin n → I → ℝ)
    (P : MvPolynomial I ℝ) (hP : P.totalDegree ≤ n) (u v : Fin n → ℝ) :
    additiveBoxDifference n
      (fun t (_ : Unit) => eval (fun i => base i + ∑ j, direction j i * t j) P) u v () =
      (affineShiftPullback base direction P).coeff (fullShiftExponent n) * ∏ i, (u i - v i) := by
  simpa only [affineShiftPullback_eval] using full_mixed_difference_of_totalDegree
    (affineShiftPullback base direction P) (affineShiftPullback_degree base direction P hP) u v

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.RealPolynomialChartSubstitution
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct BigOperators

variable {σ : Type*}

noncomputable def dualScalarEval (t h : σ → ℚ) : MvPolynomial σ ℚ →ₐ[ℚ] DualNumber ℚ :=
  MvPolynomial.aeval (fun i => algebraMap ℚ (DualNumber ℚ) (t i) + h i • DualNumber.eps)

@[simp] theorem dualScalarEval_X (t h : σ → ℚ) (i : σ) :
    dualScalarEval t h (MvPolynomial.X i) =
      algebraMap ℚ (DualNumber ℚ) (t i) + h i • DualNumber.eps := by
  simp only [dualScalarEval, MvPolynomial.aeval_X]

@[simp] theorem dualScalarEval_fst (t h : σ → ℚ) (p : MvPolynomial σ ℚ) :
    (dualScalarEval t h p).fst = MvPolynomial.aeval t p := by
  have he : (TrivSqZeroExt.fstHom ℚ ℚ ℚ).comp (dualScalarEval t h) = MvPolynomial.aeval t := by
    ext i
    simp [dualScalarEval, TrivSqZeroExt.algebraMap_eq_inl]
  exact congrArg (fun f : MvPolynomial σ ℚ →ₐ[ℚ] ℚ => f p) he

theorem dualScalarEval_snd [Fintype σ] (t h : σ → ℚ) (p : MvPolynomial σ ℚ) :
    (dualScalarEval t h p).snd = ∑ i, h i * MvPolynomial.aeval t (MvPolynomial.pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp [dualScalarEval, TrivSqZeroExt.algebraMap_eq_inl]
  | add p q hp hq =>
    simp only [map_add, TrivSqZeroExt.snd_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, DualNumber.snd_mul, dualScalarEval_fst, dualScalarEval_X,
      TrivSqZeroExt.snd_add, DualNumber.fst_eps, DualNumber.snd_eps,
      Algebra.smul_def, hp, MvPolynomial.pderiv_mul, map_add, map_mul,
      MvPolynomial.aeval_X, mul_add, Finset.sum_add_distrib]
    simp [MvPolynomial.pderiv_X, Pi.single_apply, TrivSqZeroExt.algebraMap_eq_inl, mul_comm]
    simp only [Finset.mul_sum, mul_left_comm]

namespace VectorPolynomial

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

noncomputable def dualEvalLie (t h : σ → ℚ) : VectorPolynomial σ ℚ L →ₗ⁅ℚ⁆ DualLieAlgebra L :=
  LieAlgebra.ExtendScalars.map (dualScalarEval t h) (LieHom.id : L →ₗ⁅ℚ⁆ L)

@[simp] theorem dualEvalLie_tmul (t h : σ → ℚ) (p : MvPolynomial σ ℚ) (x : L) :
    dualEvalLie t h (p ⊗ₜ[ℚ] x) = dualScalarEval t h p ⊗ₜ[ℚ] x := rfl

theorem dualEvalLie_base (t h : σ → ℚ) (p : VectorPolynomial σ ℚ L) :
    dualBaseLinear (dualEvalLie t h p) = eval t p := by
  induction p using TensorProduct.inductionOn with
  | tmul q x => rw [dualEvalLie_tmul, dualBaseLinear_tmul, dualScalarEval_fst, eval_tmul]
  | add p q hp hq => simp only [map_add, hp, hq]

noncomputable def directionalDerivative [Fintype σ] (h : σ → ℚ) :
    VectorPolynomial σ ℚ L →ₗ[ℚ] VectorPolynomial σ ℚ L :=
  ∑ i, h i • (MvPolynomial.pderiv i).toLinearMap.rTensor L

@[simp] theorem directionalDerivative_tmul [Fintype σ]
    (h : σ → ℚ) (p : MvPolynomial σ ℚ) (x : L) :
    directionalDerivative h (p ⊗ₜ[ℚ] x) =
      ∑ i, h i • (MvPolynomial.pderiv i p ⊗ₜ[ℚ] x) := by
  simp [directionalDerivative]

theorem dualEvalLie_tangent [Fintype σ] (t h : σ → ℚ) (p : VectorPolynomial σ ℚ L) :
    dualTangentLinear (dualEvalLie t h p) = eval t (directionalDerivative h p) := by
  induction p using TensorProduct.inductionOn with
  | tmul q x =>
    rw [dualEvalLie_tmul, dualTangentLinear_tmul, dualScalarEval_snd, directionalDerivative_tmul]
    simp only [Finset.sum_smul, map_sum, map_smul, eval_tmul, smul_smul]
  | add p q hp hq => simp only [map_add, hp, hq]

theorem dualEvalLie_eq_value_add_derivative [Fintype σ] (t h : σ → ℚ)
    (p : VectorPolynomial σ ℚ L) :
    dualEvalLie t h p = dualConstantLie (eval t p) +
      dualInfinitesimal (eval t (directionalDerivative h p)) := by
  have he := dualLie_decomposition (dualEvalLie t h p)
  rwa [dualEvalLie_base, dualEvalLie_tangent] at he

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped TensorProduct

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L]

theorem pderiv_lie (i : σ) (p q : VectorPolynomial σ ℚ L) :
    (MvPolynomial.pderiv i).toLinearMap.rTensor L ⁅p, q⁆ =
      ⁅(MvPolynomial.pderiv i).toLinearMap.rTensor L p, q⁆ +
        ⁅p, (MvPolynomial.pderiv i).toLinearMap.rTensor L q⁆ := by
  induction p using TensorProduct.inductionOn with
  | tmul a x =>
    induction q using TensorProduct.inductionOn with
    | tmul b y =>
      simp only [LieAlgebra.ExtendScalars.bracket_tmul, LinearMap.rTensor_tmul]
      change MvPolynomial.pderiv i (a * b) ⊗ₜ[ℚ] ⁅x, y⁆ =
        (MvPolynomial.pderiv i a * b) ⊗ₜ[ℚ] ⁅x, y⁆ +
          (a * MvPolynomial.pderiv i b) ⊗ₜ[ℚ] ⁅x, y⁆
      rw [MvPolynomial.pderiv_mul, TensorProduct.add_tmul]
    | add q r hq hr =>
      simp only [LieRing.lie_add, map_add, hq, hr]
      abel
  | add p r hp hr =>
    simp only [LieRing.add_lie, map_add, hp, hr]
    abel

theorem directionalDerivative_lie [Fintype σ] (h : σ → ℚ) (p q : VectorPolynomial σ ℚ L) :
    directionalDerivative h ⁅p, q⁆ =
      ⁅directionalDerivative h p, q⁆ + ⁅p, directionalDerivative h q⁆ := by
  simp only [directionalDerivative, LinearMap.sum_apply, LinearMap.smul_apply,
    pderiv_lie, smul_add, Finset.sum_add_distrib,
    sum_lie (L := VectorPolynomial σ ℚ L) (M := VectorPolynomial σ ℚ L),
    lie_sum (L := VectorPolynomial σ ℚ L) (M := VectorPolynomial σ ℚ L),
    smul_lie (R := ℚ) (L := VectorPolynomial σ ℚ L) (M := VectorPolynomial σ ℚ L),
    lie_smul (R := ℚ) (L := VectorPolynomial σ ℚ L) (M := VectorPolynomial σ ℚ L)]

theorem directionalDerivative_direction_add [Fintype σ]
    (h k : σ → ℚ) (p : VectorPolynomial σ ℚ L) :
    directionalDerivative (h + k) p = directionalDerivative h p + directionalDerivative k p := by
  simp only [directionalDerivative, Pi.add_apply, add_smul, Finset.sum_add_distrib,
    LinearMap.add_apply]

theorem directionalDerivative_direction_smul [Fintype σ]
    (r : ℚ) (h : σ → ℚ) (p : VectorPolynomial σ ℚ L) :
    directionalDerivative (r • h) p = r • directionalDerivative h p := by
  simp only [directionalDerivative, Pi.smul_apply, smul_eq_mul, mul_smul,
    ← Finset.smul_sum, LinearMap.smul_apply]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.NilpotentLieBCHGroup

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

abbrev PolynomialGroup (σ : Type*) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) :=
  NilpotentLieBCHGroup (VectorPolynomial σ ℚ L) s (VectorPolynomial.lowerCentralSeries_eq_bot hnil)

noncomputable def polynomialValueHom (t : σ → ℚ) :
    PolynomialGroup σ hnil →* NilpotentLieBCHGroup L s hnil :=
  NilpotentLieBCHGroup.map (evalLie t)

noncomputable def polynomialFirstJetHom (t h : σ → ℚ) : PolynomialGroup σ hnil →* DualGroup hnil :=
  NilpotentLieBCHGroup.map (dualEvalLie t h)

@[simp] theorem polynomialFirstJet_base (t h : σ → ℚ) (P : PolynomialGroup σ hnil) :
    dualBaseHom (polynomialFirstJetHom t h P) = polynomialValueHom t P := by
  apply ext
  exact dualEvalLie_base t h P.coord

theorem polynomialFirstJet_coord [Fintype σ] (t h : σ → ℚ) (P : PolynomialGroup σ hnil) :
    (polynomialFirstJetHom t h P).coord = dualConstantLie (eval t P.coord) +
      dualInfinitesimal (eval t (directionalDerivative h P.coord)) :=
  dualEvalLie_eq_value_add_derivative t h P.coord

noncomputable def polynomialLogDerivative (t h : σ → ℚ) (P : PolynomialGroup σ hnil) : L :=
  dualLogDerivative (polynomialFirstJetHom t h P)

theorem polynomialLogDerivative_mul (t h : σ → ℚ) (P Q : PolynomialGroup σ hnil) :
    polynomialLogDerivative t h (P * Q) = polynomialLogDerivative t h P +
      dualAdjoint (polynomialValueHom t P) (polynomialLogDerivative t h Q) := by
  simp only [polynomialLogDerivative, map_mul, dualLogDerivative_mul, polynomialFirstJet_base]

theorem polynomialLogDerivative_triple (t h : σ → ℚ) (A B D : PolynomialGroup σ hnil) :
    polynomialLogDerivative t h (A * B * D) =
      polynomialLogDerivative t h A + dualAdjoint (polynomialValueHom t A) (polynomialLogDerivative t h B) +
        dualAdjoint (polynomialValueHom t A * polynomialValueHom t B) (polynomialLogDerivative t h D) := by
  rw [polynomialLogDerivative_mul, polynomialLogDerivative_mul, map_mul]

theorem polynomialFirstJet_insertion_identity (t h : σ → ℚ) (P : PolynomialGroup σ hnil) (e m : L) :
    dualTangentElement (-e) * polynomialFirstJetHom t h P * dualTangentElement (-m) *
        (dualConstantHom (polynomialValueHom t P))⁻¹ =
      dualTangentElement (polynomialLogDerivative t h P - e - dualAdjoint (polynomialValueHom t P) m) := by
  simpa only [polynomialFirstJet_base, polynomialLogDerivative] using
    dualBCH_insertion_identity (polynomialFirstJetHom t h P) e m

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieBCHGroup

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

noncomputable def formalPolynomialJetLie (i : σ) :
    VectorPolynomial σ ℚ L →ₗ⁅ℚ⁆ DualLieAlgebra (VectorPolynomial σ ℚ L) where
  toLinearMap := dualConstantLie.toLinearMap +
    dualInfinitesimal.comp ((MvPolynomial.pderiv i).toLinearMap.rTensor L)
  map_lie' {P Q} := by
    change dualConstantLie ⁅P, Q⁆ +
      dualInfinitesimal ((MvPolynomial.pderiv i).toLinearMap.rTensor L ⁅P, Q⁆) =
      ⁅dualConstantLie P + dualInfinitesimal ((MvPolynomial.pderiv i).toLinearMap.rTensor L P),
        dualConstantLie Q + dualInfinitesimal ((MvPolynomial.pderiv i).toLinearMap.rTensor L Q)⁆
    apply dual_ext
    · simp only [map_add, dualBaseLinear_constant, dualBaseLinear_infinitesimal,
        add_zero, dualBaseLinear_lie]
    · simp only [map_add, dualTangentLinear_constant, dualTangentLinear_infinitesimal,
        zero_add, dualTangentLinear_lie, dualBaseLinear_constant,
        dualBaseLinear_infinitesimal, add_zero]
      rw [pderiv_lie]
      exact add_comm _ _

noncomputable def formalPolynomialJetHom (i : σ) :
    PolynomialGroup σ hnil →* DualGroup (VectorPolynomial.lowerCentralSeries_eq_bot (σ := σ) hnil) :=
  NilpotentLieBCHGroup.map (formalPolynomialJetLie i)

@[simp] theorem formalPolynomialJet_base (i : σ) (P : PolynomialGroup σ hnil) :
    dualBaseLinear (formalPolynomialJetHom i P).coord = P.coord := by
  change dualBaseLinear (dualConstantLie P.coord +
    dualInfinitesimal ((MvPolynomial.pderiv i).toLinearMap.rTensor L P.coord)) = _
  rw [map_add, dualBaseLinear_constant, dualBaseLinear_infinitesimal, add_zero]

@[simp] theorem formalPolynomialJet_tangent (i : σ) (P : PolynomialGroup σ hnil) :
    dualTangentLinear (formalPolynomialJetHom i P).coord =
      (MvPolynomial.pderiv i).toLinearMap.rTensor L P.coord := by
  change dualTangentLinear (dualConstantLie P.coord +
    dualInfinitesimal ((MvPolynomial.pderiv i).toLinearMap.rTensor L P.coord)) = _
  rw [map_add, dualTangentLinear_constant, dualTangentLinear_infinitesimal, zero_add]

@[simp] theorem formalPolynomialJet_baseHom (i : σ) (P : PolynomialGroup σ hnil) :
    dualBaseHom (formalPolynomialJetHom i P) = P :=
  NilpotentLieBCHGroup.ext (formalPolynomialJet_base i P)

noncomputable def formalLogDerivative (i : σ) (P : PolynomialGroup σ hnil) :
    VectorPolynomial σ ℚ L := dualLogDerivative (formalPolynomialJetHom i P)

theorem formalLogDerivative_mul (i : σ) (P Q : PolynomialGroup σ hnil) :
    formalLogDerivative i (P * Q) = formalLogDerivative i P +
      dualAdjoint P (formalLogDerivative i Q) := by
  simp only [formalLogDerivative, map_mul, dualLogDerivative_mul, formalPolynomialJet_baseHom]

@[simp] theorem formalLogDerivative_one (i : σ) :
    formalLogDerivative i (1 : PolynomialGroup σ hnil) = 0 := by
  simp only [formalLogDerivative, map_one, dualLogDerivative_one]

theorem formalLogDerivative_inv (i : σ) (P : PolynomialGroup σ hnil) :
    formalLogDerivative i P⁻¹ = -dualAdjoint P⁻¹ (formalLogDerivative i P) := by
  simp only [formalLogDerivative, map_inv, dualLogDerivative_inv, formalPolynomialJet_baseHom]

theorem formalLogDerivative_remove (i : σ) (A P B : PolynomialGroup σ hnil) :
    formalLogDerivative i (A⁻¹ * P * B⁻¹) =
      dualAdjoint A⁻¹ (formalLogDerivative i P - formalLogDerivative i A) -
        dualAdjoint (A⁻¹ * P * B⁻¹) (formalLogDerivative i B) := by
  have h := dualLogDerivative_remove
    (formalPolynomialJetHom i A) (formalPolynomialJetHom i P) (formalPolynomialJetHom i B)
  simpa only [map_mul, map_inv, formalPolynomialJet_baseHom, formalLogDerivative] using h

theorem formalLogDerivative_mem_of_invariant
    (U : LieSubalgebra ℚ (VectorPolynomial σ ℚ L))
    (V : Submodule ℚ (VectorPolynomial σ ℚ L))
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V)
    (i : σ) (P : PolynomialGroup σ hnil) (hP : P.coord ∈ U)
    (hD : (MvPolynomial.pderiv i).toLinearMap.rTensor L P.coord ∈ V) :
    formalLogDerivative i P ∈ V := by
  apply dualLogDerivative_mem_of_invariant U V hUV (formalPolynomialJetHom i P)
  · simpa only [formalPolynomialJet_base] using hP
  · simpa only [formalPolynomialJet_tangent] using hD

def PolynomialDerivativeSystem (P : PolynomialGroup σ hnil)
    (small rational extra : σ → VectorPolynomial σ ℚ L) : Prop :=
  ∀ i, formalLogDerivative i P = small i + dualAdjoint P (rational i) + extra i

theorem PolynomialDerivativeSystem.remove (P A B : PolynomialGroup σ hnil)
    (small rational extra : σ → VectorPolynomial σ ℚ L)
    (hsystem : PolynomialDerivativeSystem P small rational extra) :
    PolynomialDerivativeSystem (A⁻¹ * P * B⁻¹)
      (fun i => dualAdjoint A⁻¹ (small i - formalLogDerivative i A))
      (fun i => dualAdjoint B (rational i) - formalLogDerivative i B)
      (fun i => dualAdjoint A⁻¹ (extra i)) := by
  intro i
  have h := dualDerivativeSystem_remove
    (formalPolynomialJetHom i A) (formalPolynomialJetHom i P) (formalPolynomialJetHom i B)
    (small i) (rational i) (extra i) (by
      simpa only [formalPolynomialJet_baseHom, formalLogDerivative] using hsystem i)
  simpa only [map_mul, map_inv, formalPolynomialJet_baseHom, formalLogDerivative] using h

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieBCHGroup

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

noncomputable def realPolynomialValueHom (t : σ → ℝ) :
    PolynomialGroup σ hnil →* NilpotentLieBCHGroup L s hnil :=
  NilpotentLieBCHGroup.map (eval₂Lie (R := ℚ) (S := ℝ) (L := L) t)

@[simp] theorem realPolynomialValueHom_coord (t : σ → ℝ) (P : PolynomialGroup σ hnil) :
    (realPolynomialValueHom t P).coord = eval₂ t P.coord := rfl

noncomputable def realPolynomialJet (i : σ) (t : σ → ℝ) (P : PolynomialGroup σ hnil) :
    DualGroup hnil :=
  ⟨dualConstantLie (eval₂ t P.coord) +
    dualInfinitesimal (eval₂ t ((MvPolynomial.pderiv i).toLinearMap.rTensor L P.coord))⟩

@[simp] theorem realPolynomialJet_base (i : σ) (t : σ → ℝ) (P : PolynomialGroup σ hnil) :
    dualBaseLinear (realPolynomialJet i t P).coord = eval₂ t P.coord := by
  change dualBaseLinear (dualConstantLie _ + dualInfinitesimal _) = _
  rw [map_add, dualBaseLinear_constant, dualBaseLinear_infinitesimal, add_zero]

@[simp] theorem realPolynomialJet_tangent (i : σ) (t : σ → ℝ) (P : PolynomialGroup σ hnil) :
    dualTangentLinear (realPolynomialJet i t P).coord =
      eval₂ t ((MvPolynomial.pderiv i).toLinearMap.rTensor L P.coord) := by
  change dualTangentLinear (dualConstantLie _ + dualInfinitesimal _) = _
  rw [map_add, dualTangentLinear_constant, dualTangentLinear_infinitesimal, zero_add]

@[simp] theorem realPolynomialJet_baseHom (i : σ) (t : σ → ℝ) (P : PolynomialGroup σ hnil) :
    dualBaseHom (realPolynomialJet i t P) = realPolynomialValueHom t P :=
  NilpotentLieBCHGroup.ext (realPolynomialJet_base i t P)

theorem eval₂_formalLogDerivative (i : σ) (t : σ → ℝ) (P : PolynomialGroup σ hnil) :
    eval₂ t (formalLogDerivative i P) = dualLogDerivative (realPolynomialJet i t P) := by
  have h := dualLinearLift_logDerivative hnil ⊤ (eval₂Lie (R := ℚ) (S := ℝ) (L := L) t)
    (eval₂ t) (fun a b _ => (eval₂Lie (R := ℚ) (S := ℝ) (L := L) t).map_lie a b)
    (formalPolynomialJetHom i P) (by trivial)
  simp only [dualLinearLift_apply, formalPolynomialJet_base, formalPolynomialJet_tangent,
    eval₂Lie_apply] at h
  exact h

theorem eval₂_dualAdjoint (t : σ → ℝ) (P : PolynomialGroup σ hnil)
    (Q : VectorPolynomial σ ℚ L) :
    eval₂ t (dualAdjoint P Q) = dualAdjoint (realPolynomialValueHom t P) (eval₂ t Q) := by
  have h := map_dualAdjoint (hM := hnil) (eval₂Lie (R := ℚ) (S := ℝ) (L := L) t) P Q
  simp only [eval₂Lie_apply] at h
  exact h

theorem PolynomialDerivativeSystem.real_evaluation (P : PolynomialGroup σ hnil)
    (small rational extra : σ → VectorPolynomial σ ℚ L)
    (hsystem : PolynomialDerivativeSystem P small rational extra) (i : σ) (t : σ → ℝ) :
    dualLogDerivative (realPolynomialJet i t P) = eval₂ t (small i) +
      dualAdjoint (realPolynomialValueHom t P) (eval₂ t (rational i)) + eval₂ t (extra i) := by
  have h := congrArg (eval₂ t) (hsystem i)
  simpa only [eval₂_formalLogDerivative, map_add, eval₂_dualAdjoint] using h

theorem PolynomialDerivativeSystem.of_real_evaluation (P : PolynomialGroup σ hnil)
    (small rational extra : σ → VectorPolynomial σ ℚ L)
    (hsystem : ∀ i (t : σ → ℝ), dualLogDerivative (realPolynomialJet i t P) =
      eval₂ t (small i) + dualAdjoint (realPolynomialValueHom t P) (eval₂ t (rational i)) +
        eval₂ t (extra i)) : PolynomialDerivativeSystem P small rational extra := by
  intro i
  apply sub_eq_zero.mp
  apply eq_zero_of_eval₂_zero (K := ℝ)
  intro t
  simp only [map_sub, map_add, eval₂_formalLogDerivative, eval₂_dualAdjoint]
  exact sub_eq_zero.mpr (hsystem i t)

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.VectorPolynomial

open scoped TensorProduct

variable {σ τ υ V : Type*} [AddCommGroup V] [Module ℚ V] [Module ℝ V]
  [IsScalarTower ℚ ℝ V]

noncomputable def realCoefficientEquiv :
    VectorPolynomial σ ℚ V ≃ₗ[ℚ] VectorPolynomial σ ℝ V :=
  (coefficients (σ := σ) (R := ℚ) (V := V)).trans
    ((coefficients (σ := σ) (R := ℝ) (V := V)).restrictScalars ℚ).symm

@[simp] theorem coefficients_realCoefficientEquiv (p : VectorPolynomial σ ℚ V) :
    coefficients (realCoefficientEquiv p) = coefficients p := by
  simp [realCoefficientEquiv]

@[simp] theorem coefficients_realCoefficientEquiv_symm (p : VectorPolynomial σ ℝ V) :
    coefficients (realCoefficientEquiv.symm p) = coefficients p := by
  simp [realCoefficientEquiv]

@[simp] theorem realCoefficientEquiv_monomial (α : σ →₀ ℕ) (v : V) :
    realCoefficientEquiv (monomial (R := ℚ) α v) = monomial (R := ℝ) α v := by
  apply coefficients.injective
  simp

theorem eval_realCoefficientEquiv (x : σ → ℝ) (p : VectorPolynomial σ ℚ V) :
    eval x (realCoefficientEquiv p) = eval₂ x p := by
  classical
  rw [← sum_monomial_coefficients p]
  simp only [Finsupp.sum, map_sum, realCoefficientEquiv_monomial, eval_monomial, eval₂_monomial]

theorem eval₂_realCoefficientEquiv_symm (x : σ → ℝ) (p : VectorPolynomial σ ℝ V) :
    eval₂ x (realCoefficientEquiv.symm p) = eval x p := by
  obtain ⟨q, rfl⟩ := realCoefficientEquiv.surjective p
  rw [LinearEquiv.symm_apply_apply, eval_realCoefficientEquiv]

noncomputable def realChartSubstitute (f : σ → MvPolynomial τ ℝ) :
    VectorPolynomial σ ℚ V →ₗ[ℚ] VectorPolynomial τ ℚ V :=
  realCoefficientEquiv.symm.toLinearMap.comp
    (((substitute f).restrictScalars ℚ).comp realCoefficientEquiv.toLinearMap)

theorem coefficients_realChartSubstitute (f : σ → MvPolynomial τ ℝ)
    (p : VectorPolynomial σ ℚ V) (α : τ →₀ ℕ) :
    coefficients (realChartSubstitute f p) α =
      ∑ β ∈ (coefficients p).support,
        (MvPolynomial.aeval f (MvPolynomial.monomial β (1 : ℝ))).coeff α •
          coefficients p β := by
  simp only [realChartSubstitute, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.restrictScalars_apply, coefficients_realCoefficientEquiv_symm,
    coefficients_substitute, coefficients_realCoefficientEquiv]

theorem eval₂_realChartSubstitute (f : σ → MvPolynomial τ ℝ)
    (x : τ → ℝ) (p : VectorPolynomial σ ℚ V) :
    eval₂ x (realChartSubstitute f p) =
      eval₂ (fun i => MvPolynomial.eval x (f i)) p := by
  simp only [realChartSubstitute, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.restrictScalars_apply, eval₂_realCoefficientEquiv_symm,
    eval_substitute, MvPolynomial.aeval_eq_eval, eval_realCoefficientEquiv]

theorem realChartSubstitute_comp (f : σ → MvPolynomial τ ℝ)
    (g : τ → MvPolynomial υ ℝ) (p : VectorPolynomial σ ℚ V) :
    realChartSubstitute g (realChartSubstitute f p) =
      realChartSubstitute (fun i => MvPolynomial.aeval g (f i)) p := by
  apply sub_eq_zero.mp
  apply eq_zero_of_eval₂_zero (K := ℝ)
  intro x
  rw [map_sub, eval₂_realChartSubstitute, eval₂_realChartSubstitute,
    eval₂_realChartSubstitute]
  apply sub_eq_zero.mpr
  congr 2
  funext i
  change MvPolynomial.aeval (fun j => MvPolynomial.eval x (g j)) (f i) =
    MvPolynomial.aeval x (MvPolynomial.aeval g (f i))
  rw [MvPolynomial.comp_aeval_apply]
  rfl

theorem realChartSubstitute_X (p : VectorPolynomial σ ℚ V) :
    realChartSubstitute (fun i => MvPolynomial.X i) p = p := by
  apply sub_eq_zero.mp
  apply eq_zero_of_eval₂_zero (K := ℝ)
  intro x
  simp only [map_sub, eval₂_realChartSubstitute, MvPolynomial.eval_X, sub_self]

theorem eval₂_normalizedRealPolynomialChart {U B : Type*}
    (H : U → ℝ) (A : B → MvPolynomial U ℝ)
    (u : U → ℝ) (b : B → ℝ) (p : VectorPolynomial (U ⊕ B) ℚ V) :
    eval₂ (Sum.elim u b) (realChartSubstitute (normalizedRealPolynomialChart H A) p) =
      eval₂ (Sum.elim (fun i => u i / H i) (fun j => b j - MvPolynomial.eval u (A j))) p := by
  rw [eval₂_realChartSubstitute]
  simp only [normalizedRealPolynomialChart_eval]

end Erdos3.VectorPolynomial

namespace Erdos3.VectorPolynomial

variable {σ τ L : Type*} [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L]

theorem realChartSubstitute_lie (f : σ → MvPolynomial τ ℝ)
    (p q : VectorPolynomial σ ℚ L) :
    realChartSubstitute f ⁅p, q⁆ = ⁅realChartSubstitute f p, realChartSubstitute f q⁆ := by
  apply sub_eq_zero.mp
  apply eq_zero_of_eval₂_zero (K := ℝ)
  intro x
  rw [map_sub]
  apply sub_eq_zero.mpr
  rw [eval₂_realChartSubstitute]
  change eval₂Lie (R := ℚ) (fun i => MvPolynomial.eval x (f i)) ⁅p, q⁆ =
    eval₂Lie (R := ℚ) x ⁅realChartSubstitute f p, realChartSubstitute f q⁆
  rw [LieHom.map_lie, LieHom.map_lie]
  simp only [eval₂Lie_apply, eval₂_realChartSubstitute]

attribute [local irreducible] realChartSubstitute

private def lieHomOfLinearMap {A B : Type*} [LieRing A] [LieAlgebra ℚ A]
    [LieRing B] [LieAlgebra ℚ B] (g : A →ₗ[ℚ] B)
    (hg : ∀ x y, g ⁅x, y⁆ = ⁅g x, g y⁆) : A →ₗ⁅ℚ⁆ B :=
  ⟨g, fun {x y} => hg x y⟩

noncomputable def realChartSubstituteLie (f : σ → MvPolynomial τ ℝ) :
    VectorPolynomial σ ℚ L →ₗ⁅ℚ⁆ VectorPolynomial τ ℚ L :=
  lieHomOfLinearMap (realChartSubstitute f) (realChartSubstitute_lie f)

end Erdos3.VectorPolynomial

namespace Erdos3.NilpotentLieBCHGroup

open VectorPolynomial

variable {σ τ L : Type*} [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] {s : ℕ}
  (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)

noncomputable def realPolynomialChartSubstitution (f : σ → MvPolynomial τ ℝ) :
    PolynomialGroup σ hnil →* PolynomialGroup τ hnil :=
  NilpotentLieBCHGroup.map (realChartSubstituteLie f)

@[simp] theorem realPolynomialChartSubstitution_coord (f : σ → MvPolynomial τ ℝ)
    (p : PolynomialGroup σ hnil) :
    (realPolynomialChartSubstitution hnil f p).coord = realChartSubstitute f p.coord := rfl

theorem realPolynomialChartSubstitution_mul (f : σ → MvPolynomial τ ℝ)
    (p q : PolynomialGroup σ hnil) :
    realPolynomialChartSubstitution hnil f (p * q) =
      realPolynomialChartSubstitution hnil f p * realPolynomialChartSubstitution hnil f q :=
  map_mul _ _ _

theorem realPolynomialChartSubstitution_list_prod (f : σ → MvPolynomial τ ℝ)
    (p : List (PolynomialGroup σ hnil)) :
    realPolynomialChartSubstitution hnil f p.prod =
      (p.map (realPolynomialChartSubstitution hnil f)).prod :=
  by apply map_list_prod

theorem realPolynomialChartSubstitution_foldl (f : σ → MvPolynomial τ ℝ)
    (p : List (PolynomialGroup σ hnil)) (E : PolynomialGroup σ hnil) :
    realPolynomialChartSubstitution hnil f (p.foldl (· * ·) E) =
      (p.map (realPolynomialChartSubstitution hnil f)).foldl (· * ·)
        (realPolynomialChartSubstitution hnil f E) := by
  induction p generalizing E with
  | nil => simp only [List.foldl_nil, List.map_nil]
  | cons a p ih =>
    simp only [List.foldl_cons, List.map_cons]
    simpa only [map_mul] using ih (E * a)

theorem realPolynomialChartSubstitution_value (f : σ → MvPolynomial τ ℝ)
    (x : τ → ℝ) (p : PolynomialGroup σ hnil) :
    realPolynomialValueHom x (realPolynomialChartSubstitution hnil f p) =
      realPolynomialValueHom (fun i => MvPolynomial.eval x (f i)) p := by
  apply NilpotentLieBCHGroup.ext
  exact eval₂_realChartSubstitute f x p.coord

end Erdos3.NilpotentLieBCHGroup

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.ShiftedBoxSites
noncomputable section
namespace OAI

section

namespace Erdos3

open CircleFourier
open scoped BigOperators Classical

noncomputable def shiftedBoxSite {h : ℕ} {X V : Type*} [AddCommGroup V]
    (base : V) (coefficient : Fin h → ℤ) (shift : X → V) (x : Fin h → X) : V :=
  base + ∑ i, coefficient i • shift (x i)

theorem shiftedBoxSite_update {h : ℕ} {X V : Type*} [AddCommGroup V]
    (base : V) (coefficient : Fin h → ℤ) (shift : X → V) {i : Fin h}
    (hi : coefficient i = 0) (x : Fin h → X) (a : X) :
    shiftedBoxSite base coefficient shift (Function.update x i a) =
      shiftedBoxSite base coefficient shift x := by
  unfold shiftedBoxSite
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = i
  · subst j
    simp only [hi, zero_smul]
  · simp only [Function.update_of_ne hj]

theorem shifted_site_phase_cauchySchwarz {h : ℕ} {S X V : Type*}
    [Fintype S] [Fintype X] [Nonempty X] [AddCommGroup V] (hh : 0 < h)
    (base : S → V) (coefficient : S → Fin h → ℤ) (shift : X → V)
    (hzero : ∀ s, ∃ i, coefficient s i = 0) (P : (Fin h → X) → ℝ)
    (test : S → V → ℂ) (htest : ∀ s v, ‖test s v‖ ≤ 1) :
    ‖𝔼 x, character (P x : CircleFourier.Circle) *
      ∏ s, test s (shiftedBoxSite (base s) (coefficient s) shift x)‖ ^ (2 ^ h) ≤
      ‖𝔼 u, 𝔼 v, character
        ((additiveBoxDifference h (fun x (_ : Unit) => P x) u v () : ℝ) : CircleFourier.Circle)‖ := by
  let assignment : S → Fin h := fun s => (hzero s).choose
  apply assigned_phase_cauchySchwarz hh P assignment
    (fun s x => test s (shiftedBoxSite (base s) (coefficient s) shift x))
    (fun s x => htest s _)
  intro s x a
  exact congrArg (test s)
    (shiftedBoxSite_update (base s) (coefficient s) shift (hzero s).choose_spec x a)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.UniformHomFiberWeights
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem uniform_mean_surjective_hom_fiber {G H : Type*}
    [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
    (f : G →+ H) (hf : Function.Surjective f) (y : H) :
    (FiniteProbabilityWeights.uniform G).mean (fun x => if f x = y then (1 : ℝ) else 0) =
      (Fintype.card H : ℝ)⁻¹ := by
  have h := uniformPMF_map_hom_index f y
  have hr : f.range = ⊤ := by
    ext z
    simp only [AddMonoidHom.mem_range, AddSubgroup.mem_top, iff_true]
    exact hf z
  have hy : y ∈ f.range := hf y
  rw [ite_eq_left hy, hr] at h
  simp only [AddSubgroup.index_top, Nat.cast_one, one_div] at h
  rw [uniformPMF_map_fiber] at h
  calc
    _ = ((Finset.univ.filter (fun x => f x = y)).card : ℝ) / Fintype.card G := by
      rw [FiniteProbabilityWeights.uniform_mean, Fintype.expect_eq_sum_div_card]
      simp
    _ = _ := h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AffineTopCoefficient
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators Classical

theorem affineShiftPullback_translate {I : Type*} {n : ℕ}
    (base : I → ℝ) (direction : Fin n → I → ℝ) (P : MvPolynomial I ℝ) :
    affineShiftPullback (fun _ => 0) direction (polynomialTranslate base P) =
      affineShiftPullback base direction P := by
  have he : (affineShiftPullback (fun _ => 0) direction).comp (polynomialTranslate base) =
      affineShiftPullback base direction := by
    apply algHom_ext
    intro i
    simp [AlgHom.comp_apply, polynomialTranslate_X, affineShiftPullback,
      affineShiftCoordinate, add_comm]
  exact AlgHom.congr_fun he P

theorem affineShift_full_coefficient_base {I : Type*} {n : ℕ}
    (base : I → ℝ) (direction : Fin n → I → ℝ)
    (P : MvPolynomial I ℝ) (hP : P.totalDegree ≤ n) :
    (affineShiftPullback base direction P).coeff (fullShiftExponent n) =
      (affineShiftPullback (fun _ => 0) direction P).coeff (fullShiftExponent n) := by
  have hc (i : I) : affineShiftCoordinate (fun _ => 0) direction i ∈
      weightedSupportLE (1 : Fin n → ℕ) ((1 : I → ℕ) i) :=
    (mem_weightedSupportLE_one_iff _ 1).mpr (affineShiftCoordinate_degree _ _ _)
  have hp := (mem_weightedSupportLE_one_iff P n).mpr hP
  have ht := polynomialTranslate_sub_mem_weightedSupportLT base (1 : I → ℕ)
    (fun _ => by simp) hp
  have hl := weightedSupportLT_aeval (1 : I → ℕ) (1 : Fin n → ℕ)
    (affineShiftCoordinate (fun _ => 0) direction) hc ht
  have hz := full_coefficient_zero_of_lower_support hl
  change (affineShiftPullback (fun _ => 0) direction (polynomialTranslate base P - P)).coeff
    (fullShiftExponent n) = 0 at hz
  rw [map_sub, coeff_sub, affineShiftPullback_translate] at hz
  exact sub_eq_zero.mp hz

theorem sub_topComponent_mem_lowerSupport {I R : Type*} [CommRing R] {n : ℕ}
    (P : MvPolynomial I R) (hP : P.totalDegree ≤ n) :
    P - homogeneousComponent n P ∈ weightedSupportLT (1 : I → ℕ) n := by
  intro a ha
  change Finsupp.weight (1 : I → ℕ) a < n
  have hne : (P - homogeneousComponent n P).coeff a ≠ 0 := mem_support_iff.mp ha
  simp only [coeff_sub, coeff_homogeneousComponent] at hne
  by_cases hd : a.degree = n
  · simp only [hd, ite_true, sub_self, ne_eq, not_true_eq_false] at hne
  · have haP : P.coeff a ≠ 0 := by
      intro hz
      simp only [hz, hd, ite_false, sub_self, ne_eq, not_true_eq_false] at hne
    have hle : Finsupp.weight (1 : I → ℕ) a ≤ n :=
      (mem_weightedSupportLE_one_iff P n).mpr hP (mem_support_iff.mpr haP)
    have hn : Finsupp.weight (1 : I → ℕ) a ≠ n := by
      simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using hd
    omega

theorem affineShift_full_coefficient_top {I : Type*} {n : ℕ}
    (base : I → ℝ) (direction : Fin n → I → ℝ)
    (P : MvPolynomial I ℝ) (hP : P.totalDegree ≤ n) :
    (affineShiftPullback base direction P).coeff (fullShiftExponent n) =
      (affineShiftPullback base direction (homogeneousComponent n P)).coeff (fullShiftExponent n) := by
  have hc (i : I) : affineShiftCoordinate base direction i ∈
      weightedSupportLE (1 : Fin n → ℕ) ((1 : I → ℕ) i) :=
    (mem_weightedSupportLE_one_iff _ 1).mpr (affineShiftCoordinate_degree _ _ _)
  have hl := weightedSupportLT_aeval (1 : I → ℕ) (1 : Fin n → ℕ)
    (affineShiftCoordinate base direction) hc (sub_topComponent_mem_lowerSupport P hP)
  have hz := full_coefficient_zero_of_lower_support hl
  change (affineShiftPullback base direction (P - homogeneousComponent n P)).coeff
    (fullShiftExponent n) = 0 at hz
  rw [map_sub, coeff_sub] at hz
  exact sub_eq_zero.mp hz

noncomputable def polynomialTopSymbol {I : Type*} (n : ℕ) (P : MvPolynomial I ℝ)
    (direction : Fin n → I → ℝ) : ℝ :=
  (affineShiftPullback (fun _ => 0) direction (homogeneousComponent n P)).coeff (fullShiftExponent n)

theorem affineShift_difference_eq_topSymbol {I : Type*} {n : ℕ}
    (base : I → ℝ) (direction : Fin n → I → ℝ)
    (P : MvPolynomial I ℝ) (hP : P.totalDegree ≤ n) (u v : Fin n → ℝ) :
    additiveBoxDifference n
      (fun t (_ : Unit) => eval (fun i => base i + ∑ j, direction j i * t j) P) u v () =
      polynomialTopSymbol n P direction * ∏ i, (u i - v i) := by
  rw [affineShift_full_difference base direction P hP,
    affineShift_full_coefficient_base base direction P hP,
    affineShift_full_coefficient_top (fun _ => 0) direction P hP]
  rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.VectorAlgebraicMajorDecomposition
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial

variable {R B : Type*} [CommRing R]

theorem polynomialTranslate_comp_ring (h k : B → R) (P : MvPolynomial B R) :
    polynomialTranslate h (polynomialTranslate k P) = polynomialTranslate (h + k) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, polynomialTranslate_X, map_add, polynomialTranslate_C, Pi.add_apply]
    rw [add_assoc]

@[simp] theorem polynomialTranslate_zero_ring (P : MvPolynomial B R) :
    polynomialTranslate (0 : B → R) P = P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp [hp]

@[ext] structure PolynomialTranslationGroupOver (R B : Type*) [CommRing R] where
  base : B → R
  polynomial : MvPolynomial B R

namespace PolynomialTranslationGroupOver

noncomputable instance : Mul (PolynomialTranslationGroupOver R B) where
  mul a b := ⟨a.base + b.base, polynomialTranslate (-b.base) a.polynomial + b.polynomial⟩

noncomputable instance : One (PolynomialTranslationGroupOver R B) where
  one := ⟨0, 0⟩

noncomputable instance : Inv (PolynomialTranslationGroupOver R B) where
  inv a := ⟨-a.base, -polynomialTranslate a.base a.polynomial⟩

@[simp] theorem base_mul (a b : PolynomialTranslationGroupOver R B) :
    (a * b).base = a.base + b.base := rfl

@[simp] theorem polynomial_mul (a b : PolynomialTranslationGroupOver R B) :
    (a * b).polynomial = polynomialTranslate (-b.base) a.polynomial + b.polynomial := rfl

@[simp] theorem base_one : (1 : PolynomialTranslationGroupOver R B).base = 0 := rfl
@[simp] theorem polynomial_one : (1 : PolynomialTranslationGroupOver R B).polynomial = 0 := rfl
@[simp] theorem base_inv (a : PolynomialTranslationGroupOver R B) : (a⁻¹).base = -a.base := rfl
@[simp] theorem polynomial_inv (a : PolynomialTranslationGroupOver R B) :
    (a⁻¹).polynomial = -polynomialTranslate a.base a.polynomial := rfl

noncomputable instance : Group (PolynomialTranslationGroupOver R B) :=
  Group.ofLeftAxioms
    (by
      intro a b c
      apply PolynomialTranslationGroupOver.ext
      · exact add_assoc _ _ _
      · simp only [polynomial_mul, base_mul, map_add, polynomialTranslate_comp_ring,
          neg_add_rev, add_assoc])
    (by intro a; apply PolynomialTranslationGroupOver.ext <;> simp)
    (by
      intro a
      apply PolynomialTranslationGroupOver.ext
      · simp
      · simp [polynomialTranslate_comp_ring])

theorem algebraic_major_identity (D D₀ V : MvPolynomial B R) (A : B → R)
    (left middle right : PolynomialTranslationGroupOver R B)
    (hfactor : (⟨A, D - polynomialTranslate (-A) D₀⟩ : PolynomialTranslationGroupOver R B) =
      left * middle * right)
    (hpotential : middle.polynomial = V - polynomialTranslate (-middle.base) V) :
    A = left.base + middle.base + right.base ∧
      D = polynomialTranslate (-A) D₀ +
        polynomialTranslate (-A + left.base) left.polynomial -
        polynomialTranslate (-A + left.base) V + right.polynomial +
        polynomialTranslate (-right.base) V := by
  have hbase : A = left.base + middle.base + right.base := congrArg base hfactor
  have hpoly := congrArg polynomial hfactor
  change D - polynomialTranslate (-A) D₀ =
    polynomialTranslate (-right.base)
      (polynomialTranslate (-middle.base) left.polynomial + middle.polynomial) +
        right.polynomial at hpoly
  rw [hpotential, map_add, map_sub, polynomialTranslate_comp_ring,
    polynomialTranslate_comp_ring] at hpoly
  have hshift : -right.base + -middle.base = -A + left.base := by
    rw [hbase]
    abel
  rw [hshift] at hpoly
  refine ⟨hbase, ?_⟩
  calc
    D = (D - polynomialTranslate (-A) D₀) + polynomialTranslate (-A) D₀ := by abel
    _ = _ := by rw [hpoly]; abel

theorem algebraic_major_decomposition (D D₀ V : MvPolynomial B R) (A : B → R)
    (left middle right : PolynomialTranslationGroupOver R B)
    (hfactor : (⟨A, D - polynomialTranslate (-A) D₀⟩ : PolynomialTranslationGroupOver R B) =
      left * middle * right)
    (hpotential : middle.polynomial = V - polynomialTranslate (-middle.base) V) :
    D = polynomialTranslate (-A)
      (D₀ + polynomialTranslate left.base left.polynomial - polynomialTranslate left.base V) +
        (right.polynomial + polynomialTranslate (-right.base) V) := by
  rw [(algebraic_major_identity D D₀ V A left middle right hfactor hpotential).2]
  simp only [map_sub, map_add, polynomialTranslate_comp_ring]
  abel

end PolynomialTranslationGroupOver

theorem PolynomialTranslationGroup.algebraic_major_identity
    (D D₀ V : MvPolynomial B ℚ) (A : B → ℚ)
    (left middle right : PolynomialTranslationGroup B)
    (hfactor : (⟨A, D - polynomialTranslate (-A) D₀⟩ : PolynomialTranslationGroup B) =
      left * middle * right)
    (hpotential : middle ∈ PolynomialTranslationGroup.potentialSubgroup V) :
    A = left.base + middle.base + right.base ∧
      D = polynomialTranslate (-A) D₀ +
        polynomialTranslate (-A + left.base) left.polynomial -
        polynomialTranslate (-A + left.base) V + right.polynomial +
        polynomialTranslate (-right.base) V := by
  let convert : PolynomialTranslationGroup B → PolynomialTranslationGroupOver ℚ B :=
    fun g => ⟨g.base, g.polynomial⟩
  exact PolynomialTranslationGroupOver.algebraic_major_identity D D₀ V A
    (convert left) (convert middle) (convert right) (congrArg convert hfactor)
    ((PolynomialTranslationGroup.mem_potentialSubgroup V middle).mp hpotential)

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

variable {U B R T : Type*} [CommRing R] [CommRing T]

noncomputable def specializeMajorParameters (φ : R →+* T)
    (P : MvPolynomial (U ⊕ B) R) (u : U → T) : MvPolynomial B T :=
  eval₂Hom (C.comp φ) (Sum.elim (fun i => C (u i)) X) P

theorem specializeMajorParameters_eval (φ : R →+* T)
    (P : MvPolynomial (U ⊕ B) R) (u : U → T) (b : B → T) :
    eval b (specializeMajorParameters φ P u) = eval₂ φ (Sum.elim u b) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [specializeMajorParameters]
  | add p q hp hq => simpa only [specializeMajorParameters, map_add, eval₂_add] using congrArg₂ (· + ·) hp hq
  | mul_X p i hp =>
    simp only [specializeMajorParameters, coe_eval₂Hom] at hp
    cases i <;> simp [specializeMajorParameters, hp]

theorem polynomialTranslate_eval_ring (h : B → R) (P : MvPolynomial B R) (b : B → R) :
    eval b (polynomialTranslate h P) = eval (fun i => b i + h i) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, polynomialTranslate_X, map_add, eval_X, eval_C]

noncomputable def normalizedMajorLeft (E : MvPolynomial (U ⊕ B) ℝ)
    (e : B → MvPolynomial U ℝ) (H u : U → ℝ) : PolynomialTranslationGroupOver ℝ B :=
  ⟨fun j => eval (fun i => u i / H i) (e j),
    specializeMajorParameters (RingHom.id ℝ) E (fun i => u i / H i)⟩

noncomputable def rationalMajorRight (Q : MvPolynomial (U ⊕ B) ℚ)
    (a : B → MvPolynomial U ℚ) (u : U → ℝ) : PolynomialTranslationGroupOver ℝ B :=
  ⟨fun j => eval₂ (algebraMap ℚ ℝ) u (a j),
    specializeMajorParameters (algebraMap ℚ ℝ) Q u⟩

noncomputable def algebraicMajorSymbol (D : MvPolynomial (U ⊕ B) ℝ)
    (D₀ : MvPolynomial B ℝ) (A : B → MvPolynomial U ℝ) (u : U → ℝ) :
    PolynomialTranslationGroupOver ℝ B :=
  ⟨fun j => eval u (A j), specializeMajorParameters (RingHom.id ℝ) D u -
    polynomialTranslate (fun j => -eval u (A j)) D₀⟩

theorem algebraic_major_normalized_identity
    (D : MvPolynomial (U ⊕ B) ℝ) (D₀ : MvPolynomial B ℝ)
    (A : B → MvPolynomial U ℝ) (E : MvPolynomial (U ⊕ B) ℝ)
    (e : B → MvPolynomial U ℝ) (Q : MvPolynomial (U ⊕ B) ℚ)
    (a : B → MvPolynomial U ℚ) (V : MvPolynomial B ℚ) (H : U → ℝ)
    (middle : (U → ℝ) → PolynomialTranslationGroupOver ℝ B)
    (hfactor : ∀ u, algebraicMajorSymbol D D₀ A u =
      normalizedMajorLeft E e H u * middle u * rationalMajorRight Q a u)
    (hpotential : ∀ u, (middle u).polynomial = map (algebraMap ℚ ℝ) V -
      polynomialTranslate (-(middle u).base) (map (algebraMap ℚ ℝ) V))
    (u : U → ℝ) (b : B → ℝ) :
    eval (Sum.elim u b) D =
      eval (Sum.elim (fun i => u i / H i) (fun j => b j - eval u (A j)))
        (majorSlowPolynomial D₀ E (map (algebraMap ℚ ℝ) V) e) +
      eval₂ (algebraMap ℚ ℝ) (Sum.elim u b) (majorRationalPolynomial Q V a) := by
  have hpoly := (PolynomialTranslationGroupOver.algebraic_major_identity
    (specializeMajorParameters (RingHom.id ℝ) D u) D₀ (map (algebraMap ℚ ℝ) V)
    (fun j => eval u (A j)) (normalizedMajorLeft E e H u) (middle u) (rationalMajorRight Q a u)
    (hfactor u) (hpotential u)).2
  have h := congrArg (eval b) hpoly
  simp only [map_add, map_sub, polynomialTranslate_eval_ring,
    specializeMajorParameters_eval, eval₂_id, normalizedMajorLeft, rationalMajorRight,
    eval_map, Pi.add_apply, Pi.neg_apply] at h
  rw [majorSlowPolynomial_eval, majorRationalPolynomial_eval₂]
  simp only [eval_map]
  simpa only [sub_eq_add_neg, add_assoc] using h

theorem algebraic_major_normalized_slow_mass
    (D₀ : MvPolynomial B ℝ) (E : MvPolynomial (U ⊕ B) ℝ)
    (V : MvPolynomial B ℚ) (e : B → MvPolynomial U ℝ)
    {M : ℝ} (hM : 0 ≤ M) (he : ∀ j, realPolynomialMass (e j) ≤ M) {d : ℕ}
    (hE : E.totalDegree ≤ d) (hV : (map (algebraMap ℚ ℝ) V).totalDegree ≤ d) :
    realPolynomialMass (majorSlowPolynomial D₀ E (map (algebraMap ℚ ℝ) V) e) ≤
      realPolynomialMass D₀ +
        (realPolynomialMass E + realPolynomialMass (map (algebraMap ℚ ℝ) V)) * (1 + M) ^ d :=
  majorSlowPolynomial_mass_le D₀ E (map (algebraMap ℚ ℝ) V) e hM he hE hV

theorem algebraic_major_normalized_decomposition
    (D : MvPolynomial (U ⊕ B) ℝ) (D₀ : MvPolynomial B ℝ)
    (A : B → MvPolynomial U ℝ) (E : MvPolynomial (U ⊕ B) ℝ)
    (e : B → MvPolynomial U ℝ) (Q : MvPolynomial (U ⊕ B) ℚ)
    (a : B → MvPolynomial U ℚ) (V : MvPolynomial B ℚ) (H : U → ℝ)
    (middle : (U → ℝ) → PolynomialTranslationGroupOver ℝ B)
    (hfactor : ∀ u, algebraicMajorSymbol D D₀ A u =
      normalizedMajorLeft E e H u * middle u * rationalMajorRight Q a u)
    (hpotential : ∀ u, (middle u).polynomial = map (algebraMap ℚ ℝ) V -
      polynomialTranslate (-(middle u).base) (map (algebraMap ℚ ℝ) V))
    (q d : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (he : ∀ j, realPolynomialMass (e j) ≤ M)
    (hE : E.totalDegree ≤ d) (hV : V.totalDegree ≤ d)
    (hQgrid : (fun m => Q.coeff m) ∈ denominatorGrid q)
    (hVgrid : (fun m => V.coeff m) ∈ denominatorGrid q)
    (hagrid : ∀ j, (fun m => (a j).coeff m) ∈ denominatorGrid q) :
    ∃ S : MvPolynomial (U ⊕ B) ℝ, ∃ R : MvPolynomial (U ⊕ B) ℚ,
      (∀ (u : U → ℝ) (b : B → ℝ),
        eval (Sum.elim u b) D =
          eval (Sum.elim (fun i => u i / H i) (fun j => b j - eval u (A j))) S +
          eval₂ (algebraMap ℚ ℝ) (Sum.elim u b) R) ∧
      realPolynomialMass S ≤ realPolynomialMass D₀ +
        (realPolynomialMass E + realPolynomialMass (map (algebraMap ℚ ℝ) V)) *
          (1 + M) ^ d ∧
      (fun m => R.coeff m) ∈ denominatorGrid (q ^ (d + 1)) := by
  refine ⟨majorSlowPolynomial D₀ E (map (algebraMap ℚ ℝ) V) e,
    majorRationalPolynomial Q V a, ?_, ?_, ?_⟩
  · exact algebraic_major_normalized_identity D D₀ A E e Q a V H middle
      hfactor hpotential
  · apply algebraic_major_normalized_slow_mass D₀ E V e hM he hE
    apply le_trans (b := V.totalDegree) ?_ hV
    unfold totalDegree
    apply Finset.sup_le
    intro m hm
    exact le_totalDegree (support_map_subset (algebraMap ℚ ℝ) V hm)
  · exact majorRationalPolynomial_denominatorGrid Q V a q d hV hQgrid hVgrid hagrid

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

private theorem majorFunctionAdd {B R : Type*} [Add R] (f g : B → R) :
    f + g = fun i => f i + g i := rfl

private theorem majorFunctionSub {B R : Type*} [Sub R] (f g : B → R) :
    f - g = fun i => f i - g i := rfl

private theorem majorFunctionNeg {B R : Type*} [Neg R] (f : B → R) :
    -f = fun i => -f i := rfl

namespace PolynomialTranslationGroupOver

theorem algebraic_major_eval_on_subspace
    {B R : Type*} [CommRing R] (K : Submodule R (B → R))
    (D D₀ V : MvPolynomial B R) (A : B → R)
    (left middle right : PolynomialTranslationGroupOver R B)
    (hfactor : (⟨A, D - polynomialTranslate (-A) D₀⟩ : PolynomialTranslationGroupOver R B) =
      left * middle * right)
    (hpotential : ∀ z ∈ K, eval z middle.polynomial = eval z V - eval (z - middle.base) V)
    (hright : right.base ∈ K) (b : B → R) (hb : b ∈ K) :
    eval b D = eval (b - A) D₀ + eval (b - A + left.base) left.polynomial -
      eval (b - A + left.base) V + eval b right.polynomial + eval (b - right.base) V := by
  have hbase : A = left.base + middle.base + right.base := congrArg base hfactor
  have hpoly := congrArg (fun g : PolynomialTranslationGroupOver R B => eval b g.polynomial) hfactor
  change eval b (D - polynomialTranslate (-A) D₀) =
    eval b (polynomialTranslate (-right.base)
      (polynomialTranslate (-middle.base) left.polynomial + middle.polynomial) +
        right.polynomial) at hpoly
  simp only [map_sub, map_add, polynomialTranslate_eval_ring] at hpoly
  have hpot := hpotential (b - right.base) (K.sub_mem hb hright)
  have hx' : b - right.base - middle.base = b - A + left.base := by rw [hbase]; abel
  rw [hx'] at hpot
  have hpoly' : eval b D - eval (b - A) D₀ =
      eval (b - right.base - middle.base) left.polynomial +
        eval (b - right.base) middle.polynomial + eval b right.polynomial := by
    simpa only [majorFunctionSub, majorFunctionAdd, majorFunctionNeg,
      sub_eq_add_neg, Pi.add_apply, Pi.neg_apply] using hpoly
  rw [hx', hpot] at hpoly'
  linear_combination hpoly'

end PolynomialTranslationGroupOver

theorem algebraic_major_normalized_identity_on_subspace
    {U B : Type*} (K : Submodule ℝ (B → ℝ))
    (D : MvPolynomial (U ⊕ B) ℝ) (D₀ : MvPolynomial B ℝ)
    (A : B → MvPolynomial U ℝ) (E : MvPolynomial (U ⊕ B) ℝ)
    (e : B → MvPolynomial U ℝ) (Q : MvPolynomial (U ⊕ B) ℚ)
    (a : B → MvPolynomial U ℚ) (V : MvPolynomial B ℚ) (H : U → ℝ)
    (middle : (U → ℝ) → PolynomialTranslationGroupOver ℝ B)
    (hfactor : ∀ u, algebraicMajorSymbol D D₀ A u =
      normalizedMajorLeft E e H u * middle u * rationalMajorRight Q a u)
    (hpotential : ∀ u, ∀ z ∈ K,
      eval z (middle u).polynomial = eval₂ (algebraMap ℚ ℝ) z V -
        eval₂ (algebraMap ℚ ℝ) (z - (middle u).base) V)
    (hright : ∀ u, (fun j => eval₂ (algebraMap ℚ ℝ) u (a j)) ∈ K)
    (u : U → ℝ) (b : B → ℝ) (hb : b ∈ K) :
    eval (Sum.elim u b) D =
      eval (Sum.elim (fun i => u i / H i) (fun j => b j - eval u (A j)))
        (majorSlowPolynomial D₀ E (map (algebraMap ℚ ℝ) V) e) +
      eval₂ (algebraMap ℚ ℝ) (Sum.elim u b) (majorRationalPolynomial Q V a) := by
  have h := PolynomialTranslationGroupOver.algebraic_major_eval_on_subspace K
    (specializeMajorParameters (RingHom.id ℝ) D u) D₀ (map (algebraMap ℚ ℝ) V)
    (fun j => eval u (A j)) (normalizedMajorLeft E e H u) (middle u)
    (rationalMajorRight Q a u) (hfactor u)
    (by simpa only [eval_map] using hpotential u) (hright u) b hb
  rw [majorSlowPolynomial_eval, majorRationalPolynomial_eval₂]
  simp only [normalizedMajorLeft, rationalMajorRight, specializeMajorParameters_eval,
    eval₂_id, eval_map] at h ⊢
  simpa only [majorFunctionSub, majorFunctionAdd, Pi.sub_apply, Pi.add_apply, add_assoc] using h

theorem algebraic_major_normalized_decomposition_on_subspace
    {U B : Type*} (K : Submodule ℝ (B → ℝ))
    (D : MvPolynomial (U ⊕ B) ℝ) (D₀ : MvPolynomial B ℝ)
    (A : B → MvPolynomial U ℝ) (E : MvPolynomial (U ⊕ B) ℝ)
    (e : B → MvPolynomial U ℝ) (Q : MvPolynomial (U ⊕ B) ℚ)
    (a : B → MvPolynomial U ℚ) (V : MvPolynomial B ℚ) (H : U → ℝ)
    (middle : (U → ℝ) → PolynomialTranslationGroupOver ℝ B)
    (hfactor : ∀ u, algebraicMajorSymbol D D₀ A u =
      normalizedMajorLeft E e H u * middle u * rationalMajorRight Q a u)
    (hpotential : ∀ u, ∀ z ∈ K,
      eval z (middle u).polynomial = eval₂ (algebraMap ℚ ℝ) z V -
        eval₂ (algebraMap ℚ ℝ) (z - (middle u).base) V)
    (hright : ∀ u, (fun j => eval₂ (algebraMap ℚ ℝ) u (a j)) ∈ K)
    (q d : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (he : ∀ j, realPolynomialMass (e j) ≤ M)
    (hE : E.totalDegree ≤ d) (hV : V.totalDegree ≤ d)
    (hQgrid : (fun m => Q.coeff m) ∈ denominatorGrid q)
    (hVgrid : (fun m => V.coeff m) ∈ denominatorGrid q)
    (hagrid : ∀ j, (fun m => (a j).coeff m) ∈ denominatorGrid q) :
    ∃ S : MvPolynomial (U ⊕ B) ℝ, ∃ R : MvPolynomial (U ⊕ B) ℚ,
      (∀ (u : U → ℝ) (b : B → ℝ), b ∈ K →
        eval (Sum.elim u b) D =
          eval (Sum.elim (fun i => u i / H i) (fun j => b j - eval u (A j))) S +
          eval₂ (algebraMap ℚ ℝ) (Sum.elim u b) R) ∧
      realPolynomialMass S ≤ realPolynomialMass D₀ +
        (realPolynomialMass E + realPolynomialMass (map (algebraMap ℚ ℝ) V)) *
          (1 + M) ^ d ∧
      (fun m => R.coeff m) ∈ denominatorGrid (q ^ (d + 1)) := by
  refine ⟨majorSlowPolynomial D₀ E (map (algebraMap ℚ ℝ) V) e,
    majorRationalPolynomial Q V a, ?_, ?_, ?_⟩
  · exact algebraic_major_normalized_identity_on_subspace K D D₀ A E e Q a V H middle
      hfactor hpotential hright
  · apply algebraic_major_normalized_slow_mass D₀ E V e hM he hE
    apply le_trans (b := V.totalDegree) ?_ hV
    unfold totalDegree
    apply Finset.sup_le
    intro m hm
    exact le_totalDegree (support_map_subset (algebraMap ℚ ℝ) V hm)
  · exact majorRationalPolynomial_denominatorGrid Q V a q d hV hQgrid hVgrid hagrid

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

theorem specializeMajorParameters_translatedSlice {U B : Type*}
    (P0 : MvPolynomial B ℝ) (x : B → MvPolynomial U ℝ) (u : U → ℝ) :
    specializeMajorParameters (RingHom.id ℝ)
      (eval₂Hom C (fun j => X (Sum.inr j) - rename Sum.inl (x j)) P0) u =
        polynomialTranslate (fun j => -eval u (x j)) P0 := by
  apply MvPolynomial.funext
  intro b
  rw [specializeMajorParameters_eval, polynomialTranslate_eval_ring]
  change eval₂ (RingHom.id ℝ) (Sum.elim u b)
    (eval₂ C (fun j => X (Sum.inr j) - rename Sum.inl (x j)) P0) = _
  rw [← eval₂_assoc]
  simp only [eval₂_id]
  apply congrArg (fun f : B → ℝ => eval f P0)
  funext j
  rw [map_sub, eval_X, eval_rename]
  rfl

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

variable {U B R : Type*} [CommRing R]

theorem specializeMajorParameters_zero_weightedSupportLE (w : B → ℕ)
    {v : U → ℕ} {d : ℕ} {P : MvPolynomial (U ⊕ B) R}
    (hP : P ∈ weightedSupportLE (Sum.elim v w) d) :
    specializeMajorParameters (RingHom.id R) P (fun _ => 0) ∈
      weightedSupportLE w d := by
  change aeval (Sum.elim (fun _ : U => C (0 : R)) X) P ∈ weightedSupportLE w d
  apply weightedSupportLE_aeval _ _ _ _ hP
  intro i
  cases i with
  | inl i => exact weightedSupportLE_C w (v i) 0
  | inr i => exact weightedSupportLE_X w i

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open Module
open scoped BigOperators Classical

variable {X B J V : Type*} [Fintype J]
  [AddCommGroup V] [Module ℚ V] [Module ℝ V] [IsScalarTower ℚ ℝ V]

theorem exists_vector_algebraic_major_decomposition
    (basis : Basis J ℝ V) (p : VectorPolynomial (X ⊕ B) ℚ V)
    (K : J → Submodule ℝ (B → ℝ))
    (D₀ : J → MvPolynomial B ℝ) (A : B → MvPolynomial X ℝ)
    (E : J → MvPolynomial (X ⊕ B) ℝ) (e : J → B → MvPolynomial X ℝ)
    (Q : J → MvPolynomial (X ⊕ B) ℚ) (a : J → B → MvPolynomial X ℚ)
    (potential : J → MvPolynomial B ℚ) (H : X → ℝ)
    (middle : J → (X → ℝ) → PolynomialTranslationGroupOver ℝ B)
    (hfactor : ∀ j u,
      algebraicMajorSymbol (coordinate (basis.coord j).toAddMonoidHom p) (D₀ j) A u =
        normalizedMajorLeft (E j) (e j) H u * middle j u * rationalMajorRight (Q j) (a j) u)
    (hpotential : ∀ j u z, z ∈ K j →
      MvPolynomial.eval z (middle j u).polynomial =
        MvPolynomial.eval₂ (algebraMap ℚ ℝ) z (potential j) -
          MvPolynomial.eval₂ (algebraMap ℚ ℝ) (z - (middle j u).base) (potential j))
    (hright : ∀ j u, (fun b => MvPolynomial.eval₂ (algebraMap ℚ ℝ) u (a j b)) ∈ K j)
    (q d : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (he : ∀ j b, realPolynomialMass (e j b) ≤ M)
    (hE : ∀ j, (E j).totalDegree ≤ d) (hV : ∀ j, (potential j).totalDegree ≤ d)
    (hQgrid : ∀ j, (fun α => (Q j).coeff α) ∈ denominatorGrid q)
    (hVgrid : ∀ j, (fun α => (potential j).coeff α) ∈ denominatorGrid q)
    (hagrid : ∀ j b, (fun α => (a j b).coeff α) ∈ denominatorGrid q) :
    ∃ slow rat : VectorPolynomial (X ⊕ B) ℚ V,
      (∀ u z, (∀ j, z ∈ K j) →
        eval₂ (Sum.elim u z) p =
          eval₂ (Sum.elim u z) (realChartSubstitute (normalizedRealPolynomialChart H A) slow) +
            eval₂ (Sum.elim u z) rat) ∧
      (∀ α j, |basis.repr (coefficients slow α) j| ≤ realPolynomialMass (D₀ j) +
        (realPolynomialMass (E j) +
          realPolynomialMass (MvPolynomial.map (algebraMap ℚ ℝ) (potential j))) * (1 + M)^d) ∧
      (∀ α, (fun j => basis.repr (coefficients rat α) j) ∈ realDenominatorGrid (q^(d+1))) := by
  have hdecomp (j : J) := algebraic_major_normalized_decomposition_on_subspace
    (K j) (coordinate (basis.coord j).toAddMonoidHom p) (D₀ j) A (E j) (e j)
    (Q j) (a j) (potential j) H (middle j) (hfactor j) (hpotential j) (hright j)
    q d hM (he j) (hE j) (hV j) (hQgrid j) (hVgrid j) (hagrid j)
  choose S R hidentity hmass hgrid using hdecomp
  let slow : VectorPolynomial (X ⊕ B) ℚ V := ofCoordinates basis S
  let rat : VectorPolynomial (X ⊕ B) ℚ V :=
    ofCoordinates basis (fun j => MvPolynomial.map (algebraMap ℚ ℝ) (R j))
  have hslowcoeff (α : (X ⊕ B) →₀ ℕ) (j : J) :
      basis.repr (coefficients slow α) j = (S j).coeff α := by
    exact congrArg (fun polynomial : MvPolynomial (X ⊕ B) ℝ => polynomial.coeff α)
      (coordinate_ofCoordinates basis S j)
  have hratcoeff (α : (X ⊕ B) →₀ ℕ) (j : J) :
      basis.repr (coefficients rat α) j =
        (MvPolynomial.map (algebraMap ℚ ℝ) (R j)).coeff α := by
    exact congrArg (fun polynomial : MvPolynomial (X ⊕ B) ℝ => polynomial.coeff α)
      (coordinate_ofCoordinates basis (fun j => MvPolynomial.map (algebraMap ℚ ℝ) (R j)) j)
  refine ⟨slow, rat, ?_, ?_, ?_⟩
  · intro u z hz
    rw [eval₂_normalizedRealPolynomialChart]
    apply basis.repr.injective
    ext j
    change basis.coord j (eval₂ _ p) = basis.coord j (eval₂ _ slow + eval₂ _ rat)
    rw [map_add, coordinate_eval₂, coordinate_eval₂, coordinate_eval₂]
    change MvPolynomial.eval _ (coordinate (basis.coord j).toAddMonoidHom p) =
      MvPolynomial.eval _ (coordinate (basis.coord j).toAddMonoidHom (ofCoordinates basis S)) +
        MvPolynomial.eval _ (coordinate (basis.coord j).toAddMonoidHom
          (ofCoordinates basis (fun j => MvPolynomial.map (algebraMap ℚ ℝ) (R j))))
    rw [coordinate_ofCoordinates, coordinate_ofCoordinates, MvPolynomial.eval_map]
    exact hidentity j u z (hz j)
  · intro α j
    rw [hslowcoeff]
    exact (realPolynomialMass_coeff_le (S j) α).trans (hmass j)
  · intro α
    have hrealgrid (j : J) : realPolynomialCoefficientGrid (q^(d+1))
        (MvPolynomial.map (algebraMap ℚ ℝ) (R j)) :=
      (realPolynomialCoefficientGrid_ratCast_iff _ _).mpr (hgrid j)
    choose z hz using hrealgrid
    refine ⟨fun j => z j α, funext fun j => ?_⟩
    change (z j α : ℝ) = (q^(d+1) : ℕ) * basis.repr (coefficients rat α) j
    rw [hratcoeff]
    exact congrFun (hz j) α

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.UniformHomExpectation
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem uniform_mean_surjective_hom {G H : Type*}
    [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
    (f : G →+ H) (hf : Function.Surjective f) (g : H → ℝ) :
    (FiniteProbabilityWeights.uniform G).mean (fun x => g (f x)) =
      (FiniteProbabilityWeights.uniform H).mean g := by
  calc
    _ = ∑ y : H, (FiniteProbabilityWeights.uniform G).mean
        (fun x => if f x = y then (1 : ℝ) else 0) * g y := by
      unfold FiniteProbabilityWeights.mean
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      simp [mul_ite, ite_mul]
    _ = ∑ y : H, (Fintype.card H : ℝ)⁻¹ * g y := by
      simp_rw [uniform_mean_surjective_hom_fiber f hf]
    _ = _ := rfl

theorem expect_surjective_hom {G H : Type*}
    [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
    (f : G →+ H) (hf : Function.Surjective f) (g : H → ℝ) :
    (𝔼 x : G, g (f x)) = 𝔼 y : H, g y := by
  simpa only [FiniteProbabilityWeights.uniform_mean] using
    uniform_mean_surjective_hom f hf g

noncomputable def nestedTupleResidueReduction {I : Type*} (n : ℕ)
    {M N : ℕ} (hMN : M ∣ N) :
    (Fin n → I → ZMod N) →+ (Fin n → I → ZMod M) where
  toFun x a i := ZMod.castHom hMN (ZMod M) (x a i)
  map_zero' := by ext a i; simp
  map_add' := by
    intro x y
    ext a i
    exact map_add (ZMod.castHom hMN (ZMod M)) (x a i) (y a i)

theorem nestedTupleResidueReduction_surjective {I : Type*} (n : ℕ)
    {M N : ℕ} (hMN : M ∣ N) :
    Function.Surjective (nestedTupleResidueReduction (I := I) n hMN) := by
  intro y
  choose x hx using fun a i => ZMod.castHom_surjective hMN (y a i)
  exact ⟨x, funext fun a => funext (hx a)⟩

theorem expect_nestedTupleResidueReduction {I : Type*} [Fintype I]
    (n : ℕ) {M N : ℕ} [NeZero M] [NeZero N] (hMN : M ∣ N)
    (g : (Fin n → I → ZMod M) → ℝ) :
    (𝔼 x : Fin n → I → ZMod N,
      g (fun a i => ZMod.castHom hMN (ZMod M) (x a i))) =
        𝔼 y : Fin n → I → ZMod M, g y :=
  expect_surjective_hom (nestedTupleResidueReduction n hMN)
    (nestedTupleResidueReduction_surjective n hMN) g

theorem expect_mul_modulus_reduction {I : Type*} [Fintype I]
    (n M d : ℕ) [NeZero M] [NeZero d]
    (g : (Fin n → I → ZMod M) → ℝ) :
    (𝔼 x : Fin n → I → ZMod (M * d),
      g (fun a i => ZMod.castHom (dvd_mul_right M d) (ZMod M) (x a i))) =
        𝔼 y : Fin n → I → ZMod M, g y :=
  expect_nestedTupleResidueReduction n (dvd_mul_right M d) g

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.SquarefreeTotalDegree
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

theorem exponent_total_eq_zero_iff (a : ι →₀ ℕ) :
    (∑ i, a i) = 0 ↔ a = 0 := by
  classical
  constructor
  · intro h
    ext i
    have hi : a i ≤ ∑ j, a j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [h] at hi
    exact Nat.eq_zero_of_le_zero hi
  · rintro rfl
    simp only [Finsupp.zero_apply, Finset.sum_const_zero]

theorem squarefreeExponent_total_le (a : SquarefreeIndex ι) :
    (∑ i, a.val i) ≤ Fintype.card ι := by
  calc
    _ ≤ ∑ _i : ι, 1 := Finset.sum_le_sum fun i _ => a.property i
    _ = _ := by simp

theorem squarefreeDisjointAdd_total (a b : SquarefreeIndex ι)
    (hab : Disjoint a.val.support b.val.support) :
    (∑ i, (a.disjointAdd b hab).val i) = (∑ i, a.val i) + ∑ i, b.val i := by
  change (∑ i, (a.val + b.val) i) = _
  simp only [Finsupp.add_apply, Finset.sum_add_distrib]

end Erdos3

end

end OAI
end

