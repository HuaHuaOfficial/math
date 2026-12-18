import Conjectures.Erdos.ProgressionsPort.G0086
import Conjectures.Erdos.ProgressionsPort.G0087
import Conjectures.Erdos.ProgressionsPort.G0088

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Geometry.AllocatedSpatialProxyCap
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators Classical

variable {Ω R : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq R]
variable (p : FiniteProbabilityWeights Ω) (label : Ω → R)

noncomputable def supportedFiberReference (r : R) : Ω :=
  if h : 0 < p.mass (Finset.univ.filter (fun x => label x = r)) then
    (p.condition _ h).exists_weight_pos.choose
  else p.exists_weight_pos.choose

theorem supportedFiberReference_positive (r : R)
    (hr : 0 < p.mass (Finset.univ.filter (fun x => label x = r))) :
    label (p.supportedFiberReference label r) = r ∧ p.weight (p.supportedFiberReference label r) ≠ 0 := by
  unfold supportedFiberReference
  rw [dite_eq_left hr]
  have h := condition_weight_support p _ hr (p.condition _ hr).exists_weight_pos.choose
    (p.condition _ hr).exists_weight_pos.choose_spec.ne'
  exact ⟨(Finset.mem_filter.mp h.1).2, h.2⟩

theorem supportedFiberReference_weight (r : R) :
    p.weight (p.supportedFiberReference label r) ≠ 0 := by
  by_cases hr : 0 < p.mass (Finset.univ.filter (fun x => label x = r))
  · exact (p.supportedFiberReference_positive label r hr).2
  · simpa only [supportedFiberReference, dite_eq_right hr] using p.exists_weight_pos.choose_spec.ne'

theorem supportedFiberReference_label (x : Ω) (hx : p.weight x ≠ 0) :
    label (p.supportedFiberReference label (label x)) = label x := by
  have hp : 0 < p.weight x := lt_of_le_of_ne (p.nonneg x) (Ne.symm hx)
  have hm : 0 < p.mass (Finset.univ.filter (fun y => label y = label x)) :=
    hp.trans_le (p.weight_le_mass _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩))
  exact (p.supportedFiberReference_positive label (label x) hm).1

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3

open BooleanCubeKernel

noncomputable def narrowTrimmedSpatialWidths {G J X : Type*}
    (W τ ξ : ℝ) (N : X → ℕ) : Option (G ⊕ J) × X → ℝ :=
  fun z => match z.1 with
    | some (.inr _) => ξ * trimmedSpatialWidths W τ N z
    | _ => trimmedSpatialWidths W τ N z

theorem narrowTrimmedSpatialWidths_pos {G J X : Type*}
    {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : 0 < ξ)
    (N : X → ℕ) (hN : ∀ x, 0 < N x) (z : Option (G ⊕ J) × X) :
    0 < narrowTrimmedSpatialWidths W τ ξ N z := by
  rcases z with ⟨_ | (g | j), x⟩
  · exact trimmedSpatialWidths_pos hW hτ N hN _
  · exact trimmedSpatialWidths_pos hW hτ N hN _
  · exact mul_pos hξ (trimmedSpatialWidths_pos hW hτ N hN _)

theorem narrowTrimmedSpatialWidths_le {G J X : Type*}
    {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ1 : ξ ≤ 1)
    (N : X → ℕ) (hN : ∀ x, 0 < N x) (z : Option (G ⊕ J) × X) :
    narrowTrimmedSpatialWidths W τ ξ N z ≤ trimmedSpatialWidths W τ N z := by
  rcases z with ⟨_ | (g | j), x⟩
  · exact le_rfl
  · exact le_rfl
  · exact mul_le_of_le_one_left (trimmedSpatialWidths_pos hW hτ N hN _).le hξ1

theorem narrowTrimmedSpatialWidths_lower {G J X : Type*}
    {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ1 : ξ ≤ 1)
    (N : X → ℕ) (hN : ∀ x, 0 < N x) (z : Option (G ⊕ J) × X) :
    trimmedSpatialWidths W (ξ * τ) N z ≤ narrowTrimmedSpatialWidths W τ ξ N z := by
  have he : trimmedSpatialWidths W (ξ * τ) N z = ξ * trimmedSpatialWidths W τ N z := by
    unfold trimmedSpatialWidths
    ring
  rw [he]
  rcases z with ⟨_ | (g | j), x⟩
  · exact mul_le_of_le_one_left (trimmedSpatialWidths_pos hW hτ N hN _).le hξ1
  · exact mul_le_of_le_one_left (trimmedSpatialWidths_pos hW hτ N hN _).le hξ1
  · exact le_rfl

theorem narrowTrimmedSpatial_residue_scale {G J X : Type*}
    (W τ ξ : ℝ) (N q : X → ℕ) (x : X) :
    (fun k => residueProfileWidth q (narrowTrimmedSpatialWidths (G := G) (J := J) W τ ξ N) (k,x)) =
      splitPhysicalSpatialInputScale G J (trimmedSpatialRootScale τ N q x)
        (trimmedSpatialSlopeScale W τ N q x) (fun _ => ξ * trimmedSpatialSlopeScale W τ N q x) := by
  funext k
  rcases k with _ | (g | j) <;>
    simp only [residueProfileWidth, narrowTrimmedSpatialWidths, trimmedSpatialWidths,
      centeredSpatialWidths, splitPhysicalSpatialInputScale, trimmedSpatialRootScale,
      trimmedSpatialSlopeScale, one_mul] <;> ring

theorem narrowTrimmedSpatial_scale_lower {X : Type*}
    {W τ ξ ρ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ1 : ξ ≤ 1) (hρ : 0 ≤ ρ)
    (N q : X → ℕ) (x : X) (hN : 0 < N x) (hq : 0 < q x)
    (hsize : 8 * (1 + W) * (q x : ℝ) * ρ ≤ (ξ * τ) * (N x : ℝ)) :
    ρ ≤ trimmedSpatialRootScale τ N q x ∧
      ρ ≤ trimmedSpatialSlopeScale W τ N q x ∧
      ρ ≤ ξ * trimmedSpatialSlopeScale W τ N q x := by
  have h := trimmedSpatial_scale_lower hW hρ N q x hq hsize
  have hH : trimmedSpatialRootScale (ξ * τ) N q x = ξ * trimmedSpatialRootScale τ N q x := by
    unfold trimmedSpatialRootScale
    ring
  have hT : trimmedSpatialSlopeScale W (ξ * τ) N q x = ξ * trimmedSpatialSlopeScale W τ N q x := by
    unfold trimmedSpatialSlopeScale
    ring
  rw [hH, hT] at h
  have hp := trimmedSpatial_scales_pos hW hτ N q x hN hq
  exact ⟨h.1.trans (mul_le_of_le_one_left hp.1.le hξ1),
    h.2.trans (mul_le_of_le_one_left hp.2.le hξ1), h.2⟩

theorem narrowTrimmedSpatial_residue_width_lower {G J X : Type*}
    {W τ ξ ρ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ1 : ξ ≤ 1) (hρ : 0 ≤ ρ)
    (N q : X → ℕ) (hN : ∀ x, 0 < N x) (hq : ∀ x, 0 < q x)
    (hsize : ∀ x, 8 * (1 + W) * (q x : ℝ) * ρ ≤ (ξ * τ) * (N x : ℝ))
    (z : Option (G ⊕ J) × X) :
    ρ ≤ residueProfileWidth q (narrowTrimmedSpatialWidths W τ ξ N) z := by
  apply (trimmedSpatial_residue_width_lower hW hρ N q hq hsize z).trans
  exact div_le_div_of_nonneg_right (narrowTrimmedSpatialWidths_lower hW hτ hξ1 N hN z)
    (Nat.cast_nonneg _)

namespace BooleanCubeKernel

theorem centeredPhysicalCubeWindow_mono {K X α : Type*}
    [Fintype K] [Fintype X] [Fintype α]
    (root : K → ℤ) (D : Matrix α K ℤ) {V W : Option K × X → ℝ}
    (hVW : ∀ z, V z ≤ W z) :
    centeredPhysicalCubeWindow root D V ⊆ centeredPhysicalCubeWindow root D W := by
  classical
  exact Finset.image_subset_image (rectangularWeightIndices_zero_mono hVW)

theorem narrowTrimmedSpatial_window_subset {G J X α : Type*}
    [Fintype G] [Fintype J] [Fintype X] [Fintype α]
    (root : G ⊕ J → ℤ) (D : Matrix α (G ⊕ J) ℤ)
    {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ1 : ξ ≤ 1)
    (N q : X → ℕ) (hN : ∀ x, 0 < N x) :
    centeredPhysicalCubeWindow root D (residueProfileWidth q (narrowTrimmedSpatialWidths W τ ξ N)) ⊆
      centeredPhysicalCubeWindow root D (residueProfileWidth q (trimmedSpatialWidths W τ N)) := by
  apply centeredPhysicalCubeWindow_mono
  intro z
  exact div_le_div_of_nonneg_right (narrowTrimmedSpatialWidths_le hW hτ hξ1 N hN z)
    (Nat.cast_nonneg _)

end BooleanCubeKernel
end Erdos3

end

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators Classical

variable {G J X : Type*} [Fintype G] [Fintype J] [Fintype X] [DecidableEq X]
variable {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ1 : ξ ≤ 1)
variable (N : X → ℕ) (hN : ∀ x, 0 < N x)
variable (hτ1 : τ ≤ 1 / 2) (hsize : ∀ x, 4 ≤ τ * (N x : ℝ))

include hW hτ hξ1 hN hτ1 hsize in
theorem jointIntegerPhysicalSite_narrow_mem_box
    (root : G ⊕ J → ℤ) (hroot : (∑ k, |(root k : ℝ)|) ≤ W)
    (z : trimmedIntegerBox N (spatialTrimMargin τ N) ×
      rectangularWeightIndices 0 (narrowTrimmedSpatialWidths (G := G) (J := J) W τ ξ N) 1) :
    jointIntegerPhysicalSite root (z.1.val, z.2.val) ∈ integerBox N := by
  have hz : z.2.val ∈ rectangularWeightIndices 0 (trimmedSpatialWidths W τ N) 1 :=
    rectangularWeightIndices_zero_mono (narrowTrimmedSpatialWidths_le hW hτ hξ1 N hN) z.2.property
  exact jointIntegerPhysicalSite_mem_box root N (spatialTrimMargin τ N)
    (fun x => (spatialTrimMargin_proper hτ1 N hN hsize x).le)
    (trimmedSpatialWidths W τ N) (spatialTrimMargin_fits hW hτ.le root hroot N)
    (z.1, ⟨z.2.val, hz⟩)

include hW hτ hξ1 hN hτ1 hsize in
theorem integerBoxTestExtension_joint_narrow
    (root : G ⊕ J → ℤ) (hroot : (∑ k, |(root k : ℝ)|) ≤ W)
    (test : (X → ℝ) → ℂ)
    (z : trimmedIntegerBox N (spatialTrimMargin τ N) ×
      rectangularWeightIndices 0 (narrowTrimmedSpatialWidths (G := G) (J := J) W τ ξ N) 1) :
    integerBoxTestExtension N test (fun x => (jointIntegerPhysicalSite root (z.1.val, z.2.val) x : ℝ)) =
      test (fun x => (jointIntegerPhysicalSite root (z.1.val, z.2.val) x : ℝ)) := by
  exact integerBoxTestExtension_of_mem N test _
    (jointIntegerPhysicalSite_narrow_mem_box hW hτ hξ1 N hN hτ1 hsize root hroot z)

variable {dim : ℕ} (root : G ⊕ J → ℤ) (dirs : Matrix (Fin dim) (G ⊕ J) ℤ)
variable (hsite : ∀ s : Finset (Fin dim), (∑ k, |(integerAffineCube root dirs s k : ℝ)|) ≤ W)

include hW hτ hξ1 hN hτ1 hsize hsite in
theorem physicalCubeSiteTest_narrow_extension
    (test : Finset (Fin dim) → (X → ℝ) → ℂ)
    (z : trimmedIntegerBox N (spatialTrimMargin τ N) ×
      rectangularWeightIndices 0 (narrowTrimmedSpatialWidths (G := G) (J := J) W τ ξ N) 1) :
    physicalCubeSiteTest (fun s => integerBoxTestExtension N (test s))
        (physicalCubeRootDifferences root dirs z.1.val z.2.val) =
      physicalCubeSiteTest test (physicalCubeRootDifferences root dirs z.1.val z.2.val) := by
  unfold physicalCubeSiteTest
  apply Finset.prod_congr rfl
  intro s _
  rw [physicalCubeVertexValue_rootDifferences]
  exact integerBoxTestExtension_joint_narrow hW hτ hξ1 N hN hτ1 hsize
    (integerAffineCube root dirs s) (hsite s) (test s) z

include hW hτ hξ1 hN hτ1 hsize hsite in
theorem physicalCubeSiteTest_narrow_extension_mean
    (law : FiniteProbabilityWeights (trimmedIntegerBox N (spatialTrimMargin τ N) ×
      rectangularWeightIndices 0 (narrowTrimmedSpatialWidths (G := G) (J := J) W τ ξ N) 1))
    (test : Finset (Fin dim) → (X → ℝ) → ℂ) :
    law.complexMean (fun z => physicalCubeSiteTest (fun s => integerBoxTestExtension N (test s))
        (physicalCubeRootDifferences root dirs z.1.val z.2.val)) =
      law.complexMean (fun z => physicalCubeSiteTest test
        (physicalCubeRootDifferences root dirs z.1.val z.2.val)) := by
  apply congrArg law.complexMean
  funext z
  exact physicalCubeSiteTest_narrow_extension hW hτ hξ1 N hN hτ1 hsize root dirs hsite test z

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators Classical

variable {m dim : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (c : LayerSamplerVariables G I n B → ℤ)
variable (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable (y : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
variable (hx : ∀ g, (integerScalarCubeWeights (Fin dim) S.value S.positive).weight (x g) ≠ 0)
variable (hy : (principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).weight y ≠ 0)

include hx hy in
theorem allocatedPhysicalCube_supported_site_sum (s : Finset (Fin dim)) :
    (∑ k, |(integerAffineCube (allocatedPhysicalCubeRoot B U b S c x y)
      (allocatedPhysicalCubeDirections B U b S x y) s k : ℝ)|) ≤
      allocatedPhysicalRootBudget B U b S c := by
  have hscalar {L : ℕ} (hL : 0 < L) (v : IntegerScalarCubeBox (Fin dim) L)
      (hv : (integerScalarCubeWeights (Fin dim) L hL).weight v ≠ 0) :
      |(integerScalarCubeValue (fun i => (v i : ℤ)) s : ℝ)| ≤ L := by
    have hmem := (condition_weight_support (integerScalarCubeReference (Fin dim) L hL)
      (integerScalarCubeSet (Fin dim) L) (integerScalarCubeReference_mass_pos (Fin dim) L hL) v hv).1
    have hs := ((mem_integerScalarCubeSet L v).mp hmem) s
    have hbound : |integerScalarCubeValue (fun i => (v i : ℤ)) s| ≤ (L : ℤ) := by
      rw [abs_of_nonneg hs.1]
      exact hs.2.le
    exact_mod_cast hbound
  have hyp (j : PrincipalTupleIndex B (layerSamplerDegree I n)) :
      (integerScalarCubeWeights (Fin dim) (allocatedPrincipalSides B U b S j)
        (allocatedPrincipalSides_pos B U b S j)).weight (y j) ≠ 0 := by
    change (∏ j, (integerScalarCubeWeights (Fin dim) (allocatedPrincipalSides B U b S j)
      (allocatedPrincipalSides_pos B U b S j)).weight (y j)) ≠ 0 at hy
    exact Finset.prod_ne_zero_iff.mp hy j (Finset.mem_univ j)
  rw [allocatedPhysicalCube_vertex]
  have hvalue (k : LayerSamplerVariables G I n B) :
      |((Sum.elim (fun g => integerScalarCubeValue (fun i => (x g i : ℤ)) s)
        (fun j => integerScalarCubeValue (fun i => (y j i : ℤ)) s) k : ℤ) : ℝ)| ≤ S.value := by
    cases k with
    | inl g => exact hscalar S.positive (x g) (hx g)
    | inr j =>
      exact (hscalar (allocatedPrincipalSides_pos B U b S j) (y j) (hyp j)).trans
        (Nat.cast_le.mpr (allocatedPrincipalSides_le_scale B U b S j))
  calc
    _ ≤ ∑ k, (|(c k : ℝ)| + (S.value : ℝ)) := by
      apply Finset.sum_le_sum
      intro k _
      push_cast
      exact (abs_add_le _ _).trans (add_le_add le_rfl (hvalue k))
    _ = _ := by simp [allocatedPhysicalRootBudget, Finset.sum_add_distrib]

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {W τ ξ : ℝ} (hbudget : allocatedPhysicalRootBudget B U b S c ≤ W)
variable (hτ : 0 < τ) (hξ1 : ξ ≤ 1) (N : X → ℕ) (hN : ∀ a, 0 < N a)
variable (hτ1 : τ ≤ 1 / 2) (hsize : ∀ a, 4 ≤ τ * (N a : ℝ))

include hx hy hbudget hτ hξ1 hN hτ1 hsize in
theorem allocatedPhysicalCube_supported_testExtension
    (test : Finset (Fin dim) → (X → ℝ) → ℂ)
    (z : trimmedIntegerBox N (spatialTrimMargin τ N) ×
      rectangularWeightIndices 0 (narrowTrimmedSpatialWidths (G := G)
        (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) 1) :
    physicalCubeSiteTest (fun s => integerBoxTestExtension N (test s))
        (physicalCubeRootDifferences (allocatedPhysicalCubeRoot B U b S c x y)
          (allocatedPhysicalCubeDirections B U b S x y) z.1.val z.2.val) =
      physicalCubeSiteTest test (physicalCubeRootDifferences (allocatedPhysicalCubeRoot B U b S c x y)
        (allocatedPhysicalCubeDirections B U b S x y) z.1.val z.2.val) := by
  exact physicalCubeSiteTest_narrow_extension
    ((allocatedPhysicalRootBudget_nonneg B U b S c).trans hbudget) hτ hξ1 N hN hτ1 hsize
    (allocatedPhysicalCubeRoot B U b S c x y) (allocatedPhysicalCubeDirections B U b S x y)
    (fun s => (allocatedPhysicalCube_supported_site_sum B U b S c x y hx hy s).trans hbudget) test z

include hx hy hbudget hτ hξ1 hN hτ1 hsize in
theorem allocatedPhysicalCube_supported_testExtension_mean
    (law : FiniteProbabilityWeights (trimmedIntegerBox N (spatialTrimMargin τ N) ×
      rectangularWeightIndices 0 (narrowTrimmedSpatialWidths (G := G)
        (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) 1))
    (test : Finset (Fin dim) → (X → ℝ) → ℂ) :
    law.complexMean (fun z => physicalCubeSiteTest (fun s => integerBoxTestExtension N (test s))
        (physicalCubeRootDifferences (allocatedPhysicalCubeRoot B U b S c x y)
          (allocatedPhysicalCubeDirections B U b S x y) z.1.val z.2.val)) =
      law.complexMean (fun z => physicalCubeSiteTest test
        (physicalCubeRootDifferences (allocatedPhysicalCubeRoot B U b S c x y)
          (allocatedPhysicalCubeDirections B U b S x y) z.1.val z.2.val)) := by
  apply congrArg law.complexMean
  funext z
  exact allocatedPhysicalCube_supported_testExtension B U b S c x y hx hy hbudget hτ hξ1 N hN hτ1 hsize test z

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators Matrix

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (c : LayerSamplerVariables G I n B → ℤ) (x : G → IntegerScalarCubeBox α S.value)
variable (y y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U basis S))

local notation "vars" => LayerSamplerVariables G I n B
local notation "cols" => principalSpatialColumns (fun j => c (Sum.inr j)) id y
local notation "refcols" => principalSpatialColumns (fun j => c (Sum.inr j)) id y₀
local notation "ker" => (fun g => c (Sum.inl g) + (x g none : ℤ))
local notation "root" => allocatedPhysicalCubeRoot B U basis S c x y
local notation "dirs" => allocatedPhysicalCubeDirections B U basis S x y

theorem allocatedNarrowTrimmed_kernel_error (selection : α ↪ G) {M : ℕ}
    {X : Type*} (N q : X → ℕ) (d : X) (hN : ∀ a, 0 < N a) (hq : ∀ a, 0 < q a)
    {W τ κ C₀ ρ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hκ : 0 < κ) (hρ : 0 < ρ)
    (hx : GoodScalarKernelTuple selection κ M x)
    (hbudget : allocatedPhysicalRootBudget B U basis S c ≤ W)
    (hC₀ : 1 ≤ C₀) (hLC : (S.value : ℝ) ≤ C₀) (hWC : W ≤ C₀)
    (hξ : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hsize : 8 * (1 + W) * (q d : ℝ) * ρ ≤ (ξ * τ) * (N d : ℝ))
    (hmesh : anisotropicSpatialMeshThreshold selection (PrincipalTupleIndex B (layerSamplerDegree I n)) C₀ ≤ ρ) :
    let H := trimmedSpatialRootScale τ N q d
    let T := trimmedSpatialSlopeScale W τ N q d
    let hs := trimmedSpatial_scales_pos hW hτ N q d (hN d) (hq d)
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    let hV := narrowTrimmedSpatialWidths_pos hW hτ hξ N hN
    let hp := goodScalarKernelTuple_spatial_det_ne_zero selection x ker hκ hx
    ∀ v, |(∏ i, physicalSpatialOutputScale α H T S.value i) *
        (smoothMatrixImagePMF (physicalCubeCoefficient root dirs)
          (fun k => residueProfileWidth q V (k, d))
          (fun k => residueProfileWidth_pos q V hq hV (k, d)) v).toReal -
      maskedIntegerImageDensity (selectedSpatialPivot ker (scalarCubeDifferenceMatrix x) selection)
        (Matrix.fromCols (selectedSpatialFreeColumns ker (scalarCubeDifferenceMatrix x) selection) cols)
        (physicalSpatialOutputScale α H T S.value)
        (anisotropicSpatialKernelDensity selection ker (scalarCubeDifferenceMatrix x) hp H T S.value
          hs.1 hs.2 (Nat.cast_pos.mpr S.positive)) v| ≤
      anisotropicSpatialError selection (PrincipalTupleIndex B (layerSamplerDegree I n)) M κ C₀ ρ ξ := by
  intro H T hs V hV hp
  have hWT : W * T ≤ H := by
    change W * T ≤ trimmedSpatialRootScale τ N q d
    rw [trimmedSpatial_scale_ratio hW]
    exact mul_le_mul_of_nonneg_right (by linarith) hs.2.le
  have hscale := narrowTrimmedSpatial_scale_lower hW hτ hξ1 hρ.le N q d (hN d) (hq d) hsize
  have h := allocatedPhysicalCube_narrow_error B U basis S c x y selection hs.1 hs.2 hκ hρ
    hx hC₀ hLC hbudget hWT hWC hξ hξ1 hscale.1 hscale.2.2 hmesh
  simpa only [H, T, V, ← narrowTrimmedSpatial_residue_scale W τ ξ N q d] using h

theorem allocatedNarrowTrimmed_shifted_vector_site_error (selection : α ↪ G) {M : ℕ}
    {X : Type*} [Fintype X] (N q : X → ℕ) (hN : ∀ d, 0 < N d) (hq : ∀ d, 0 < q d)
    {W τ κ C₀ ρ ξ δ b r : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hκ : 0 < κ) (hρ : 0 < ρ)
    (hx : GoodScalarKernelTuple selection κ M x)
    (hbudget : allocatedPhysicalRootBudget B U basis S c ≤ W)
    (hC₀ : 1 ≤ C₀) (hLC : (S.value : ℝ) ≤ C₀) (hWC : W ≤ C₀)
    (hξ : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hsize : ∀ d, 8 * (1 + W) * (q d : ℝ) * ρ ≤ (ξ * τ) * (N d : ℝ))
    (hmesh : anisotropicSpatialMeshThreshold selection (PrincipalTupleIndex B (layerSamplerDegree I n)) C₀ ≤ ρ)
    (modulus : ℕ) [NeZero modulus]
    (hperiod : integerScalarLattice (Unit ⊕ α) (modulus : ℤ) ≤
      pivotFullImage (selectedSpatialPivot ker (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns ker (scalarCubeDifferenceMatrix x) selection))
    (residue : Option vars × X → ℤ) (hresidue : ∀ k d, |(residue (k,d) : ℝ)| ≤ q d)
    (hCR : ∀ d, integerResidueMatrix cols (q d * modulus) =
      integerResidueMatrix refcols (q d * modulus))
    (hδ : 0 ≤ δ)
    (hmove : ∀ d i, (∑ j, |((cols i j - refcols i j : ℤ) : ℝ)|) ≤
      δ * trimmedSpatialRootScale τ N q d)
    (hb : 0 < b) (hr : 0 < r) (v : X → (Unit ⊕ α) → ℤ)
    (hv : ∀ d i, |((spatialStar (v d) i : ℤ) : ℝ) / trimmedSpatialRootScale τ N q d| ≤ b) :
    let H := fun d => trimmedSpatialRootScale τ N q d
    let T := fun d => trimmedSpatialSlopeScale W τ N q d
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    let hV := narrowTrimmedSpatialWidths_pos hW hτ hξ N hN
    let Q := residueProfileWidth q V
    let hQ := residueProfileWidth_pos q V hq hV
    let hpivot := goodScalarKernelTuple_spatial_det_ne_zero selection x ker hκ hx
    let f := canonicalSpatialSiteDensity selection ker (scalarCubeDifferenceMatrix x) hpivot W S.value
      hW (Nat.cast_pos.mpr S.positive)
    let E := anisotropicSpatialError selection (PrincipalTupleIndex B (layerSamplerDegree I n)) M κ C₀ ρ ξ
    let G₀ := (modulus : ℝ) ^ Fintype.card (Unit ⊕ α)
    let shift := physicalResidueOffsetShift root (allocatedPhysicalCubeRoot B U basis S c x y₀)
      dirs (allocatedPhysicalCubeDirections B U basis S x y₀) residue q
    let E' := E + G₀ * (anisotropicSpatialDensityLip selection κ * (1 + W)) * δ
    ‖(((∏ d, ∏ i, physicalSpatialOutputScale α (H d) (T d) S.value i) *
        (((smoothProductPMF Q hQ).map (fun z d => physicalCubeCoefficient root dirs *ᵥ
          (fun k => z (k, d)))) (v - shift)).toReal : ℝ) : ℂ) -
      ∏ d, spatialSiteApprox (selectedSpatialPivot ker (scalarCubeDifferenceMatrix x) selection)
        (Matrix.fromCols (selectedSpatialFreeColumns ker (scalarCubeDifferenceMatrix x) selection)
          (liftResidueMatrix (integerResidueMatrix refcols modulus))) modulus f (H d) b r (v d)‖ ≤
      Fintype.card X * (E' + 4 * G₀ * (anisotropicSpatialDensityLip selection κ * (1 + W)) * r) *
        (1 + G₀ * anisotropicSpatialDensityCap selection κ + E') ^ Fintype.card X := by
  classical
  intro H T V hV Q hQ hpivot f E G₀ shift E'
  have hH (d) : 0 < H d := (trimmedSpatial_scales_pos hW hτ N q d (hN d) (hq d)).1
  have hT (d) : 0 < T d := (trimmedSpatial_scales_pos hW hτ N q d (hN d) (hq d)).2
  have hroot (g : G) : |(ker g : ℝ)| ≤ 1 + W := by
    have h : |(ker g : ℝ)| ≤ W :=
      (allocatedPhysicalCube_root_budget B U basis S c x y (.inl g)).trans hbudget
    linarith
  have hD (i : α) (g : G) : |(scalarCubeDifferenceMatrix x i g : ℝ)| ≤ S.value :=
    allocatedPhysicalCube_directions_bound B U basis S x y i (.inl g)
  have hminor : κ ≤ |(Matrix.of (fun i j => (scalarCubeDifferenceMatrix x i (selection j) : ℝ) /
      (S.value : ℝ))).det| := by
    change κ ≤ |(normalizedScalarCubePivot selection x).det|
    rw [normalizedScalarCubePivot_det]
    exact hx.1.le
  have hE : 0 ≤ E := anisotropicSpatialError_nonneg selection _ M hκ.le
    (zero_le_one.trans hC₀) hρ.le hξ.le
  have hpoint (d) := allocatedNarrowTrimmed_kernel_error B U basis S c x y selection N q d hN hq
    hW hτ hκ hρ hx hbudget hC₀ hLC hWC hξ hξ1 (hsize d) hmesh
  have hshift : shift = fun d => residueMatrixShift cols refcols (q d)
      (fun j => residue (some (Sum.inr j), d)) :=
    allocatedPhysicalResidue_shift_principal B U basis S c x y y₀ residue q
  rw [hshift, smoothProductPMF_matrix_image_scaled]
  exact canonicalVectorSpatialSiteApprox_shift_error selection ker (scalarCubeDifferenceMatrix x) hpivot
    (fun _ => cols) (fun _ => refcols) H T hH hT hW (Nat.cast_pos.mpr S.positive)
    (by exact_mod_cast S.positive) hκ (fun d => trimmedSpatial_scale_ratio hW N q d)
    hroot hD hminor modulus hperiod q hq (fun d j => residue (some (Sum.inr j), d))
    (fun d j => hresidue (some (Sum.inr j)) d) hCR hδ hmove _ hE hb hr hpoint v hv

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule
open scoped BigOperators Classical Matrix

theorem allocatedReferenceSpatialProxy_bound {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
    {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
    (y : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
    {M : ℕ} (hM : 0 < M) (selection : α ↪ G)
    (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
    (period : ℕ) [NeZero period]
    (hperiod : integerScalarLattice (Unit ⊕ α) (period : ℤ) ≤
      pivotFullImage (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ))
        (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection))
    {X : Type*} [Fintype X] (H : X → ℝ) (hH : ∀ t, 0 < H t)
    {W : ℝ} (hW : 0 ≤ W) (hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
    {mesh : ℝ} (hmesh : 0 < mesh) :
    let ker := fun g => (0 : ℤ) + (x g none : ℤ)
    let hp := goodScalarKernelTuple_spatial_det_ne_zero selection x ker
      (one_div_pos.mpr (Nat.cast_pos.mpr hM)) hx
    let f := canonicalSpatialSiteDensity selection ker (scalarCubeDifferenceMatrix x) hp W S.value
      hW (Nat.cast_pos.mpr S.positive)
    ∀ w ∈ spatialWindow H 4,
      ‖∏ t, spatialSiteApprox (selectedSpatialPivot ker (scalarCubeDifferenceMatrix x) selection)
        (Matrix.fromCols (selectedSpatialFreeColumns ker (scalarCubeDifferenceMatrix x) selection)
          (liftResidueMatrix (integerResidueMatrix (principalSpatialColumns (fun _ => (0 : ℤ)) id y) period)))
        period f (H t) 4 mesh (w t)‖ ≤
      ((period : ℝ) ^ Fintype.card (Unit ⊕ α) *
        anisotropicSpatialDensityCap selection (1 / (M : ℝ))) ^ Fintype.card X := by
  intro ker hp f w hw
  have hκ : 0 < 1 / (M : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hM)
  have hC := anisotropicSpatialDensityCap_nonneg selection hκ.le
  have hroot (g : G) : |(ker g : ℝ)| ≤ 1 + W := by
    have h := (allocatedPhysicalCube_root_budget B U b S (fun _ => 0) x y (.inl g)).trans hbudget
    change |(ker g : ℝ)| ≤ W at h
    linarith
  have hD (i : α) (g : G) : |(scalarCubeDifferenceMatrix x i g : ℝ)| ≤ S.value :=
    allocatedPhysicalCube_directions_bound B U b S x y i (.inl g)
  have hminor : 1 / (M : ℝ) ≤
      |(Matrix.of (fun i j => (scalarCubeDifferenceMatrix x i (selection j) : ℝ) / (S.value : ℝ))).det| := by
    change 1 / (M : ℝ) ≤ |(normalizedScalarCubePivot selection x).det|
    rw [normalizedScalarCubePivot_det]
    exact hx.1.le
  have hf := (canonicalSpatialSiteDensity_bounds selection ker (scalarCubeDifferenceMatrix x) hp
    hW (Nat.cast_pos.mpr S.positive) (by exact_mod_cast S.positive) hκ hroot hD hminor).1
  apply residueSpatialSite_norm_le _ _ period hperiod (fun _ => f) H (by norm_num) hmesh hC
    (fun _ => hf) (fun _ => integerResidueMatrix (principalSpatialColumns (fun _ => (0 : ℤ)) id y) period) w
  exact (mem_spatialWindow_scaled_iff H hH 4 w).mp hw

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.QuarticRootExchange
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem norm_unit_complex_inner_le_one {K : Type*} [Fintype K]
    (u v : K → ℂ) (hu : ∑ k, ‖u k‖ ^ 2 = 1) (hv : ∑ k, ‖v k‖ ^ 2 = 1) :
    ‖∑ k, star (u k) * v k‖ ≤ 1 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun k => ‖u k‖) (fun k => ‖v k‖)
  rw [hu, hv, one_mul] at hcs
  have hs : (∑ k, ‖u k‖ * ‖v k‖) ≤ 1 := by nlinarith
  exact (norm_sum_le _ _).trans (by simpa only [norm_mul, norm_star] using hs)

noncomputable def complexCrossContraction {K L : Type*} [Fintype K] [Fintype L]
    (a b : ℂ) (u : K → ℂ) (v : L → ℂ) (G : K → L → ℂ) : ℂ :=
  ∑ kl : K × L, (a * star (u kl.1)) * star (b * star (v kl.2)) * G kl.1 kl.2

theorem complexCrossContraction_rank_one {K L : Type*} [Fintype K] [Fintype L]
    (a b : ℂ) (u f : K → ℂ) (v g : L → ℂ) :
    complexCrossContraction a b u v (fun k l => f k * star (g l)) =
      (a * star b) * (∑ k, star (u k) * f k) * star (∑ l, star (v l) * g l) := by
  simp only [complexCrossContraction, Fintype.sum_prod_type, star_sum,
    star_mul, star_star, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem complexCrossContraction_unit {K L : Type*} [Fintype K] [Fintype L]
    (a b : ℂ) (u : K → ℂ) (v : L → ℂ)
    (hu : ∑ k, ‖u k‖ ^ 2 = 1) (hv : ∑ l, ‖v l‖ ^ 2 = 1) :
    complexCrossContraction a b u v (fun k l => u k * star (v l)) = a * star b := by
  rw [complexCrossContraction_rank_one]
  have hU : ∑ k, star (u k) * u k = (1 : ℂ) := by
    simpa only [one_mul] using (complex_unit_vector_resolution u hu 1).symm
  have hV : ∑ l, star (v l) * v l = (1 : ℂ) := by
    simpa only [one_mul] using (complex_unit_vector_resolution v hv 1).symm
  rw [hU, hV, star_one, mul_one, mul_one]

theorem complexCrossContraction_sum {K L I : Type*}
    [Fintype K] [Fintype L] [Fintype I]
    (a b : ℂ) (u : K → ℂ) (v : L → ℂ) (w : I → ℂ) (G : I → K → L → ℂ) :
    complexCrossContraction a b u v (fun k l => ∑ i, w i * G i k l) =
      ∑ i, w i * complexCrossContraction a b u v (G i) := by
  simp only [complexCrossContraction, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro kl _
  ring

theorem norm_complexCrossContraction_positive_mixture {K L I : Type*}
    [Fintype K] [Fintype L] [Fintype I]
    (a b : ℂ) (u : K → ℂ) (v : L → ℂ) (w : I → ℝ)
    (f : I → K → ℂ) (g : I → L → ℂ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hu : ∑ k, ‖u k‖ ^ 2 = 1) (hv : ∑ l, ‖v l‖ ^ 2 = 1)
    (hw : ∀ i, 0 ≤ w i) (htotal : ∑ i, w i = 1)
    (hf : ∀ i, ∑ k, ‖f i k‖ ^ 2 = 1) (hg : ∀ i, ∑ l, ‖g i l‖ ^ 2 = 1) :
    ‖complexCrossContraction a b u v
      (fun k l => ∑ i, (w i : ℂ) * (f i k * star (g i l)))‖ ≤ 1 := by
  rw [complexCrossContraction_sum]
  apply norm_positive_partition_sum_le_one w _ hw htotal
  intro i
  rw [complexCrossContraction_rank_one, norm_mul, norm_mul, norm_mul, norm_star, norm_star]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans
    (norm_unit_complex_inner_le_one v (g i) hv (hg i))
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans
    (norm_unit_complex_inner_le_one u (f i) hu (hf i))
  exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hb

theorem norm_sub_complexCrossContraction_le_sum {K L : Type*} [Fintype K] [Fintype L]
    (a b : ℂ) (u : K → ℂ) (v : L → ℂ) (G : K → L → ℂ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hu : ∑ k, ‖u k‖ ^ 2 = 1) (hv : ∑ l, ‖v l‖ ^ 2 = 1)
    (hucap : ∀ k, ‖u k‖ ≤ 1) (hvcap : ∀ l, ‖v l‖ ≤ 1) :
    ‖a * star b - complexCrossContraction a b u v G‖ ≤
      ∑ kl : K × L, ‖u kl.1 * star (v kl.2) - G kl.1 kl.2‖ := by
  have hid : a * star b - complexCrossContraction a b u v G =
      ∑ kl : K × L, ((a * star (u kl.1)) * star (b * star (v kl.2))) *
        (u kl.1 * star (v kl.2) - G kl.1 kl.2) := by
    rw [← complexCrossContraction_unit a b u v hu hv]
    simp only [complexCrossContraction, mul_sub, Finset.sum_sub_distrib]
  rw [hid]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro kl _
  rw [norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [norm_mul, norm_mul, norm_star, norm_star, norm_mul, norm_star]
  refine (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_).trans ?_
  · exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans (hucap kl.1)
  · exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans (hvcap kl.2)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem norm_complexCrossContraction_le_card {K L : Type*} [Fintype K] [Fintype L]
    (a b : ℂ) (u : K → ℂ) (v : L → ℂ) (G : K → L → ℂ) {B : ℝ}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hu : ∀ k, ‖u k‖ ≤ 1) (hv : ∀ l, ‖v l‖ ≤ 1) (hG : ∀ k l, ‖G k l‖ ≤ B) :
    ‖complexCrossContraction a b u v G‖ ≤ (Fintype.card (K × L) : ℝ) * B := by
  unfold complexCrossContraction
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : K × L, B := by
      apply Finset.sum_le_sum
      intro kl _
      rw [norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hG kl.1 kl.2)
      rw [norm_mul, norm_star, norm_mul, norm_star, norm_mul, norm_star]
      refine (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_).trans ?_
      · exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans (hu kl.1)
      · exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans (hv kl.2)
    _ = _ := by simp

theorem mean_complexCrossContraction_error_le_card {K L X : Type*}
    [Fintype K] [Fintype L] [Fintype X]
    (a b : X → ℂ) (u : K → X → ℂ) (v : L → X → ℂ) (G : K → L → X → ℂ) {ε : ℝ}
    (ha : ∀ x, ‖a x‖ ≤ 1) (hb : ∀ x, ‖b x‖ ≤ 1)
    (hu : ∀ x, ∑ k, ‖u k x‖ ^ 2 = 1) (hv : ∀ x, ∑ l, ‖v l x‖ ^ 2 = 1)
    (hucap : ∀ k x, ‖u k x‖ ≤ 1) (hvcap : ∀ l x, ‖v l x‖ ≤ 1)
    (herr : ∀ k l, (𝔼 x, ‖u k x * star (v l x) - G k l x‖) ≤ ε) :
    (𝔼 x, ‖a x * star (b x) - complexCrossContraction (a x) (b x)
      (fun k => u k x) (fun l => v l x) (fun k l => G k l x)‖) ≤
      (Fintype.card (K × L) : ℝ) * ε := by
  calc
    _ ≤ 𝔼 x, ∑ kl : K × L, ‖u kl.1 x * star (v kl.2 x) - G kl.1 kl.2 x‖ := by
      apply Finset.expect_le_expect
      intro x _
      exact norm_sub_complexCrossContraction_le_sum (a x) (b x)
        (fun k => u k x) (fun l => v l x) (fun k l => G k l x)
        (ha x) (hb x) (hu x) (hv x) (fun k => hucap k x) (fun l => hvcap l x)
    _ = ∑ kl : K × L, 𝔼 x, ‖u kl.1 x * star (v kl.2 x) - G kl.1 kl.2 x‖ :=
      Finset.expect_sum_comm _ _ _
    _ ≤ ∑ _ : K × L, ε := Finset.sum_le_sum (fun kl _ => herr kl.1 kl.2)
    _ = _ := by simp

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_native_cross_contraction :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ J K L M : Type*}
      [Fintype J] [Fintype K] [Fintype L] [Fintype M] {s : ℕ} {p : ℝ}
      {a : J → (σ → ℤ) → ℂ} {u : K → (σ → ℤ) → ℂ}
      {b : L → (σ → ℤ) → ℂ} {v : M → (σ → ℤ) → ℂ}
      (G : K → M → (σ → ℤ) → ℂ),
      0 ≤ p → NativeIntegerVectorEquivalence s p a u → NativeIntegerVectorEquivalence s p b v →
      (∀ k m, Nonempty (NativeIntegerExpansion (fun _ : σ => 1) s p (G k m))) →
      ∀ j l, Nonempty (NativeIntegerExpansion (fun _ : σ => 1) s ((p + C) ^ C)
        (fun x => complexCrossContraction (a j x) (b l x)
          (fun k => u k x) (fun m => v m x) (fun k m => G k m x))) := by
  obtain ⟨A, _, hmul⟩ := NativeIntegerExpansion.exists_mul_budget
  let X : Polynomial ℕ := Polynomial.X
  let T := X + (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((T + Polynomial.C A) ^ A + 2 * X)
  refine ⟨C, hC, ?_⟩
  intro σ J K L M _ _ _ _ s p a u b v G hp E F hG j l
  classical
  let t := p + (p + A) ^ A
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hpt : p ≤ t := le_add_of_nonneg_right (by positivity)
  have hAt : (p + A) ^ A ≤ t := by dsimp [t]; linarith
  have hterm (km : K × M) : Nonempty (NativeIntegerExpansion (fun _ : σ => 1) s
      ((t + A) ^ A) (fun x =>
        (a j x * star (u km.1 x)) * star (b l x * star (v km.2 x)) * G km.1 km.2 x)) := by
    obtain ⟨H⟩ := hmul hp (Classical.choice (E.expansion j km.1))
      (Classical.choice (F.expansion l km.2)).conjugate
    exact hmul ht (H.mono hAt) ((Classical.choice (hG km.1 km.2)).mono hpt)
  have hcard : (Fintype.card (K × M) : ℝ) ≤ Real.exp (2 * p) := by
    rw [Fintype.card_prod, Nat.cast_mul]
    calc
      _ ≤ Real.exp p * Real.exp p :=
        mul_le_mul E.right_dimension F.right_dimension (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add, two_mul]
  have hc : (∑ _ : K × M, ‖(1 : ℂ)‖) ≤ Real.exp (2 * p) := by simpa using hcard
  have H := NativeIntegerExpansion.weightedSum (fun km => Classical.choice (hterm km))
    (fun _ => 1) (by positivity : 0 ≤ 2 * p) hcard hc
  have hcost : (t + A) ^ A + 2 * p ≤ (p + C) ^ C := by
    simpa [X, T, t, Polynomial.eval₂_pow] using hbudget p hp
  exact ⟨by simpa only [one_mul, complexCrossContraction] using H.mono hcost⟩

end Erdos3

end

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped BigOperators

def quarticSampledInput (π : Fin 4 → Fin 2) (x : Fin 2 → ℤ) : QuarticReplicatedIndex → ℤ :=
  quarticInput (x (π 0)) ![x (π 1), x (π 2), x (π 3)]

theorem quarticSampledInput_map (π : Fin 4 → Fin 2) (g : ℤ → ℤ) (x : Fin 2 → ℤ) :
    quarticSampledInput π (fun k => g (x k)) = fun k => g (quarticSampledInput π x k) := by
  funext k
  rcases k with ⟨k, l⟩
  fin_cases k <;> fin_cases l <;> rfl

namespace NativeMultidegreeNilcharacter

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff

theorem division_dilation_integer_representative (d : ℕ) [NeZero d]
    {σ : Type*} [Fintype σ] {bound : σ → ℕ} {p : ℝ}
    (W : NativeMultidegreeNilcharacter bound p) (x : σ → ℤ) (j : Fin W.outputDim) :
    (W.rationalDilation ((d : ℚ)⁻¹)).eval j (fun i => x i - ((x i : ZMod d).val : ℤ)) =
      W.eval j (fun i => x i / (d : ℤ)) := by
  have hx : (fun i => x i - ((x i : ZMod d).val : ℤ)) =
      (fun i => (d : ℤ) * (x i / (d : ℤ))) := by
    funext i
    rw [ZMod.val_intCast, sub_eq_iff_eq_add]
    simpa only [add_comm] using (Int.emod_add_mul_ediv (x i) (d : ℤ)).symm
  rw [hx]
  apply W.rationalDilation_eval_rescaled
  rw [Int.cast_natCast]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne d))

theorem exists_quartic_rational_division_equivalence (d : ℕ) [NeZero d] :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p)
      (π : Fin 4 → Fin 2),
      NativeIntegerVectorEquivalence 3 ((p + C) ^ C)
        (fun j (x : Fin 2 → ℤ) => (W.rationalDilation ((d : ℚ)⁻¹)).eval j (quarticSampledInput π x))
        (fun j x => W.eval j (quarticSampledInput π (fun k => x k / (d : ℤ)))) := by
  obtain ⟨A, _, hshift⟩ := exists_quartic_integer_translation_equivalence
  obtain ⟨B, _, hresidue⟩ := exists_pairResidueIndicator_expansion d 3 (by decide)
  obtain ⟨D, _, hmul⟩ := NativeIntegerExpansion.exists_mul_budget
  let X : Polynomial ℕ := Polynomial.X
  let T := (X + Polynomial.C A) ^ A + Polynomial.C B + X + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((T + Polynomial.C D) ^ D + T + Polynomial.C (d ^ 2))
  refine ⟨C, hC, ?_⟩
  intro p W π
  classical
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  let V := W.rationalDilation ((d : ℚ)⁻¹)
  let t : ℝ := (p + A) ^ A + B + p + 2
  have ha : 0 ≤ (p + A) ^ A := by positivity
  have hb : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hat : (p + A) ^ A ≤ t := by dsimp [t]; linarith
  have hbt : (B : ℝ) ≤ t := by dsimp [t]; linarith
  have hbound : (t + D) ^ D + t + (d : ℝ) ^ 2 ≤ (p + C) ^ C := by
    simpa [X, T, t, Polynomial.eval₂_pow] using hbudget p hp
  have hpow : 0 ≤ (t + D) ^ D := by positivity
  have hpc : p ≤ (p + C) ^ C := by
    have hpt : p ≤ t := by dsimp [t]; linarith
    linarith [sq_nonneg (d : ℝ)]
  have hdim : (Fintype.card (Fin W.outputDim) : ℝ) ≤ Real.exp ((p + C) ^ C) := by
    simpa only [Fintype.card_fin] using W.output_bound.trans (Real.exp_le_exp.mpr hpc)
  refine ⟨hdim, hdim, ?_⟩
  intro i j
  let ρ : QuarticReplicatedIndex → Fin 2 := fun k =>
    if k.1 = 0 then π 0 else if k.2.val = 0 then π 1 else if k.2.val = 1 then π 2 else π 3
  let inp := quarticSampledInput π
  have hinput (x : Fin 2 → ℤ) : (fun k => x (ρ k)) = inp x := by
    funext k
    rcases k with ⟨k, l⟩
    fin_cases k <;> fin_cases l <;> rfl
  let F (r : Fin 2 → ZMod d) (x : Fin 2 → ℤ) :=
    V.eval i (inp x) * star (V.eval j (inp (fun k => x k - ((r k).val : ℤ))))
  have hF (r : Fin 2 → ZMod d) :
      Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 3 t (F r)) := by
    obtain ⟨E⟩ := ((hshift V 0 (fun k => -((r (ρ k)).val : ℤ))).coordinatePullback ρ).expansion i j
    have hr (x : Fin 2 → ℤ) :
        (fun k => x (ρ k)) + (fun k => -((r (ρ k)).val : ℤ)) =
          inp (fun k => x k - ((r k).val : ℤ)) := by
      calc
        _ = (fun k => x (ρ k) - ((r (ρ k)).val : ℤ)) := by
          funext k
          simp only [Pi.add_apply, sub_eq_add_neg]
        _ = _ := hinput (fun k => x k - ((r k).val : ℤ))
    have heq : (fun x : Fin 2 → ℤ => V.eval i ((fun k => x (ρ k)) + 0) *
        star (V.eval j ((fun k => x (ρ k)) + (fun k => -((r (ρ k)).val : ℤ))))) = F r := by
      funext x
      rw [add_zero, hr, hinput]
    exact ⟨heq ▸ E.mono hat⟩
  have hterm (r : Fin 2 → ZMod d) : Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 3
      ((t + D) ^ D) (fun x => pairResidueIndicator r x * F r x)) :=
    hmul ht ((Classical.choice (hresidue r)).mono hbt) (Classical.choice (hF r))
  have hcoeff : (∑ _ : Fin 2 → ZMod d, ‖(1 : ℂ)‖) ≤ Real.exp ((d : ℝ) ^ 2) := by
    simpa using card_pairResidue_le_exp d
  let S := NativeIntegerExpansion.weightedSum (fun r => Classical.choice (hterm r)) (fun _ => 1)
    (sq_nonneg (d : ℝ)) (card_pairResidue_le_exp d) hcoeff
  have hrep (x : Fin 2 → ℤ) :
      V.eval j (inp (fun k => x k - ((x k : ZMod d).val : ℤ))) =
        W.eval j (inp (fun k => x k / (d : ℤ))) := by
    have hm := quarticSampledInput_map π (fun z => z - ((z : ZMod d).val : ℤ)) x
    have hd := quarticSampledInput_map π (fun z => z / (d : ℤ)) x
    have h := division_dilation_integer_representative d W (quarticSampledInput π x) j
    exact (congrArg ((W.rationalDilation ((d : ℚ)⁻¹)).eval j) hm).trans
      (h.trans (congrArg (W.eval j) hd).symm)
  have heq : (fun x => ∑ r : Fin 2 → ZMod d, (1 : ℂ) * (pairResidueIndicator r x * F r x)) =
      (fun x => V.eval i (inp x) * star (W.eval j (inp (fun k => x k / (d : ℤ))))) := by
    funext x
    let r : Fin 2 → ZMod d := fun k => (x k : ZMod d)
    rw [Finset.sum_eq_single r]
    · simp only [pairResidueIndicator, r, ite_true, one_mul, F, hrep]
    · intro z _ hz
      have hne : (fun k => (x k : ZMod d)) ≠ z := fun h => hz h.symm
      simp only [pairResidueIndicator, hne, ite_false, zero_mul, mul_zero]
    · simp
  rw [heq] at S
  exact ⟨S.mono (by linarith)⟩

end NativeMultidegreeNilcharacter
end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def quarticSwapSample (π : Fin 4 → Fin 2) : Fin 4 → Fin 2 := ![π 1, π 0, π 2, π 3]

namespace NativeMultidegreeNilcharacter

variable {p : ℝ} (W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p)

noncomputable def divisionQuarticExchangeCorrection (d : ℕ)
    (G : (Fin 4 → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ)
    (π : Fin 4 → Fin 2) (a b : Fin W.outputDim) (x : Fin 2 → ℤ) : ℂ :=
  complexCrossContraction
    ((W.rationalDilation ((d : ℚ)⁻¹)).eval a (quarticSampledInput π x))
    ((W.rationalDilation ((d : ℚ)⁻¹)).eval b (quarticSampledInput (quarticSwapSample π) x))
    (fun i => W.eval i (quarticSampledInput π (fun k => x k / (d : ℤ))))
    (fun j => W.eval j (quarticSampledInput (quarticSwapSample π) (fun k => x k / (d : ℤ))))
    (fun i j => G π i j (fun k => x k / (d : ℤ)))

theorem divisionQuarticExchangeCorrection_pointwise_error (d : ℕ)
    (G : (Fin 4 → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ)
    (π : Fin 4 → Fin 2) (a b : Fin W.outputDim) (x : Fin 2 → ℤ) :
    ‖(W.rationalDilation ((d : ℚ)⁻¹)).eval a (quarticSampledInput π x) *
        star ((W.rationalDilation ((d : ℚ)⁻¹)).eval b (quarticSampledInput (quarticSwapSample π) x)) -
      W.divisionQuarticExchangeCorrection d G π a b x‖ ≤
      ∑ ij : Fin W.outputDim × Fin W.outputDim,
        ‖W.eval ij.1 (quarticSampledInput π (fun k => x k / (d : ℤ))) *
            star (W.eval ij.2 (quarticSampledInput (quarticSwapSample π) (fun k => x k / (d : ℤ)))) -
          G π ij.1 ij.2 (fun k => x k / (d : ℤ))‖ := by
  exact norm_sub_complexCrossContraction_le_sum _ _ _ _ _
    ((W.rationalDilation ((d : ℚ)⁻¹)).norm_eval _ _) ((W.rationalDilation ((d : ℚ)⁻¹)).norm_eval _ _)
    (W.unit_eval _) (W.unit_eval _) (fun i => W.norm_eval i _) (fun j => W.norm_eval j _)

theorem divisionQuarticExchangeCorrection_mean_error (d : ℕ) [NeZero d]
    {N : ℕ} [NeZero N] {ε : ℝ}
    (G : (Fin 4 → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ)
    (herr : ∀ π i j, (𝔼 x : Fin 2 → ZMod N,
      ‖W.eval i (quarticSampledInput π (fun k => ((x k).val : ℤ))) *
          star (W.eval j (quarticSampledInput (quarticSwapSample π) (fun k => ((x k).val : ℤ)))) -
        G π i j (fun k => ((x k).val : ℤ))‖) ≤ ε)
    (π : Fin 4 → Fin 2) (a b : Fin W.outputDim) :
    (𝔼 x : Fin 2 → ZMod N,
      ‖(W.rationalDilation ((d : ℚ)⁻¹)).eval a (quarticSampledInput π (fun k => ((x k).val : ℤ))) *
          star ((W.rationalDilation ((d : ℚ)⁻¹)).eval b
            (quarticSampledInput (quarticSwapSample π) (fun k => ((x k).val : ℤ)))) -
        W.divisionQuarticExchangeCorrection d G π a b (fun k => ((x k).val : ℤ))‖) ≤
      (d : ℝ) ^ 2 * (W.outputDim : ℝ) ^ 2 * ε := by
  have hmean := Finset.expect_le_expect (s := Finset.univ)
    (fun (x : Fin 2 → ZMod N) _ => W.divisionQuarticExchangeCorrection_pointwise_error d G π a b
      (fun k => ((x k).val : ℤ)))
  rw [Finset.expect_sum_comm] at hmean
  have he (ij : Fin W.outputDim × Fin W.outputDim) :
      (𝔼 x : Fin 2 → ZMod N,
        ‖W.eval ij.1 (quarticSampledInput π (fun k => ((x k).val : ℤ) / (d : ℤ))) *
            star (W.eval ij.2 (quarticSampledInput (quarticSwapSample π)
              (fun k => ((x k).val : ℤ) / (d : ℤ)))) -
          G π ij.1 ij.2 (fun k => ((x k).val : ℤ) / (d : ℤ))‖) ≤ (d : ℝ) ^ 2 * ε := by
    have h := expect_pair_cyclicDivision_le d (fun x : Fin 2 → ZMod N =>
      ‖W.eval ij.1 (quarticSampledInput π (fun k => ((x k).val : ℤ))) *
          star (W.eval ij.2 (quarticSampledInput (quarticSwapSample π) (fun k => ((x k).val : ℤ)))) -
        G π ij.1 ij.2 (fun k => ((x k).val : ℤ))‖) (fun _ => norm_nonneg _)
    simp only [cyclicDivision_val, Int.natCast_ediv] at h
    exact h.trans (mul_le_mul_of_nonneg_left (herr π ij.1 ij.2) (sq_nonneg _))
  apply hmean.trans
  calc
    _ ≤ ∑ _ : Fin W.outputDim × Fin W.outputDim, (d : ℝ) ^ 2 * ε :=
      Finset.sum_le_sum (fun ij _ => he ij)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul]
      ring

theorem divisionQuarticExchangeCorrection_norm (d : ℕ) [NeZero d]
    {N : ℕ} [NeZero N] {B : ℝ}
    (G : (Fin 4 → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ)
    (hG : ∀ π i j (x : Fin 2 → ZMod N), ‖G π i j (fun k => ((x k).val : ℤ))‖ ≤ B)
    (π : Fin 4 → Fin 2) (a b : Fin W.outputDim) (x : Fin 2 → ZMod N) :
    ‖W.divisionQuarticExchangeCorrection d G π a b (fun k => ((x k).val : ℤ))‖ ≤
      (W.outputDim : ℝ) ^ 2 * B := by
  unfold divisionQuarticExchangeCorrection complexCrossContraction
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Fin W.outputDim × Fin W.outputDim, B := by
      apply Finset.sum_le_sum
      intro ij _
      rw [norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) ?_).trans
      · have h := hG π ij.1 ij.2 (fun k => cyclicDivision d (x k))
        simpa only [cyclicDivision_val, Int.natCast_ediv] using h
      · rw [norm_mul, norm_star, norm_mul, norm_star, norm_mul, norm_star]
        refine (mul_le_of_le_one_left
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_).trans ?_
        · exact (mul_le_of_le_one_left (norm_nonneg _)
            ((W.rationalDilation ((d : ℚ)⁻¹)).norm_eval _ _)).trans (W.norm_eval _ _)
        · exact (mul_le_of_le_one_left (norm_nonneg _)
            ((W.rationalDilation ((d : ℚ)⁻¹)).norm_eval _ _)).trans (W.norm_eval _ _)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul, pow_two]

theorem exists_divisionQuarticExchangeCorrection_expansion (d : ℕ) [NeZero d] :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p), 0 ≤ q →
      ∀ G : (Fin 4 → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ,
      (∀ π i j, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 3 q (G π i j))) →
      ∀ π a b, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 3 ((p + q + C) ^ C)
        (W.divisionQuarticExchangeCorrection d G π a b)) := by
  obtain ⟨A, _, hcompare⟩ := exists_quartic_rational_division_equivalence d
  obtain ⟨B, _, hdivision⟩ := NativeIntegerExpansion.exists_division_expansion d 3 (by decide)
  obtain ⟨D, _, hcontract⟩ := exists_native_cross_contraction
  let X : Polynomial ℕ := Polynomial.X
  let T := (X + Polynomial.C A) ^ A + (X + Polynomial.C B) ^ B
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((T + Polynomial.C D) ^ D)
  refine ⟨C, hC, ?_⟩
  intro p q W hq G hG π a b
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  let t := (p + q + A) ^ A + (p + q + B) ^ B
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hAt : (p + A) ^ A ≤ t := by
    apply le_trans _ (le_add_of_nonneg_right (by positivity))
    exact pow_le_pow_left₀ (by positivity) (by linarith) A
  have hBt : (q + B) ^ B ≤ t := by
    apply le_trans _ (le_add_of_nonneg_left (by positivity))
    exact pow_le_pow_left₀ (by positivity) (by linarith) B
  have hF (i j : Fin W.outputDim) : Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 3 t
      (fun x => G π i j (fun k => x k / (d : ℤ)))) :=
    ⟨(Classical.choice (hdivision hq (Classical.choice (hG π i j)))).mono hBt⟩
  have H := hcontract (fun i j x => G π i j (fun k => x k / (d : ℤ))) ht
    ((hcompare W π).mono hAt) ((hcompare W (quarticSwapSample π)).mono hAt) hF a b
  have hcost : (t + D) ^ D ≤ (p + q + C) ^ C := by
    simpa [X, T, t, Polynomial.eval₂_pow] using hbudget (p + q) (add_nonneg hp hq)
  exact ⟨(Classical.choice H).mono hcost⟩

end NativeMultidegreeNilcharacter
end Erdos3

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open RationalFilteredNilmanifold
open scoped BigOperators

theorem exists_sampled_rational_division_equivalence (d s : ℕ) [NeZero d] (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ : Type*} [Fintype σ] (bound : σ → ℕ),
      (∑ k, bound k) = s + 1 → ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter bound p) (ρ : σ → Fin 2),
      NativeIntegerVectorEquivalence s ((p + C) ^ C)
        (fun j (x : Fin 2 → ℤ) => (W.rationalDilation ((d : ℚ)⁻¹)).eval j (fun k => x (ρ k)))
        (fun j x => W.eval j (fun k => x (ρ k) / (d : ℤ))) := by
  obtain ⟨A, _, hshift⟩ := exists_multidegree_integer_translation s
  obtain ⟨B, _, hresidue⟩ := exists_pairResidueIndicator_expansion d s hs
  obtain ⟨D, _, hmul⟩ := NativeIntegerExpansion.exists_mul_budget
  let X : Polynomial ℕ := Polynomial.X
  let T := (X + Polynomial.C A) ^ A + Polynomial.C B + X + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((T + Polynomial.C D) ^ D + T + Polynomial.C (d ^ 2))
  refine ⟨C, hC, ?_⟩
  intro σ _ bound hdegree p W ρ
  classical
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  let V := W.rationalDilation ((d : ℚ)⁻¹)
  let t : ℝ := (p + A) ^ A + B + p + 2
  have ha : 0 ≤ (p + A) ^ A := by positivity
  have hb : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hat : (p + A) ^ A ≤ t := by dsimp [t]; linarith
  have hbt : (B : ℝ) ≤ t := by dsimp [t]; linarith
  have hbound : (t + D) ^ D + t + (d : ℝ) ^ 2 ≤ (p + C) ^ C := by
    simpa [X, T, t, Polynomial.eval₂_pow] using hbudget p hp
  have hpow : 0 ≤ (t + D) ^ D := by positivity
  have hpc : p ≤ (p + C) ^ C := by
    have hpt : p ≤ t := by dsimp [t]; linarith
    linarith [sq_nonneg (d : ℝ)]
  have hdim : (Fintype.card (Fin W.outputDim) : ℝ) ≤ Real.exp ((p + C) ^ C) := by
    simpa only [Fintype.card_fin] using W.output_bound.trans (Real.exp_le_exp.mpr hpc)
  refine ⟨hdim, hdim, ?_⟩
  intro i j
  let inp (x : Fin 2 → ℤ) : σ → ℤ := fun k => x (ρ k)
  have hinput (x : Fin 2 → ℤ) : (fun k => x (ρ k)) = inp x := rfl
  let F (r : Fin 2 → ZMod d) (x : Fin 2 → ℤ) :=
    V.eval i (inp x) * star (V.eval j (inp (fun k => x k - ((r k).val : ℤ))))
  have hF (r : Fin 2 → ZMod d) :
      Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) s t (F r)) := by
    obtain ⟨E⟩ := ((hshift bound hdegree V 0 (fun k => -((r (ρ k)).val : ℤ))).coordinatePullback ρ).expansion i j
    have hr (x : Fin 2 → ℤ) :
        (fun k => x (ρ k)) + (fun k => -((r (ρ k)).val : ℤ)) =
          inp (fun k => x k - ((r k).val : ℤ)) := by
      calc
        _ = (fun k => x (ρ k) - ((r (ρ k)).val : ℤ)) := by
          funext k
          simp only [Pi.add_apply, sub_eq_add_neg]
        _ = _ := hinput (fun k => x k - ((r k).val : ℤ))
    have heq : (fun x : Fin 2 → ℤ => V.eval i ((fun k => x (ρ k)) + 0) *
        star (V.eval j ((fun k => x (ρ k)) + (fun k => -((r (ρ k)).val : ℤ))))) = F r := by
      funext x
      rw [add_zero, hr, hinput]
    exact ⟨heq ▸ E.mono hat⟩
  have hterm (r : Fin 2 → ZMod d) : Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) s
      ((t + D) ^ D) (fun x => pairResidueIndicator r x * F r x)) :=
    hmul ht ((Classical.choice (hresidue r)).mono hbt) (Classical.choice (hF r))
  have hcoeff : (∑ _ : Fin 2 → ZMod d, ‖(1 : ℂ)‖) ≤ Real.exp ((d : ℝ) ^ 2) := by
    simpa using card_pairResidue_le_exp d
  let S := NativeIntegerExpansion.weightedSum (fun r => Classical.choice (hterm r)) (fun _ => 1)
    (sq_nonneg (d : ℝ)) (card_pairResidue_le_exp d) hcoeff
  have hrep (x : Fin 2 → ℤ) :
      V.eval j (inp (fun k => x k - ((x k : ZMod d).val : ℤ))) =
        W.eval j (inp (fun k => x k / (d : ℤ))) := by
    exact division_dilation_integer_representative d W (inp x) j
  have heq : (fun x => ∑ r : Fin 2 → ZMod d, (1 : ℂ) * (pairResidueIndicator r x * F r x)) =
      (fun x => V.eval i (inp x) * star (W.eval j (inp (fun k => x k / (d : ℤ))))) := by
    funext x
    let r : Fin 2 → ZMod d := fun k => (x k : ZMod d)
    rw [Finset.sum_eq_single r]
    · simp only [pairResidueIndicator, r, ite_true, one_mul, F, hrep]
    · intro z _ hz
      have hne : (fun k => (x k : ZMod d)) ≠ z := fun h => hz h.symm
      simp only [pairResidueIndicator, hne, ite_false, zero_mul, mul_zero]
    · simp
  rw [heq] at S
  exact ⟨S.mono (by linarith)⟩

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

variable {p : ℝ} (W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p)

noncomputable def quarticTensorExchangeCorrection (n : ℕ)
    (G : (Fin 4 → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ)
    (π : Fin 4 → Fin 2) (a b : Fin (W.outputDim ^ n)) (x : Fin 2 → ℤ) : ℂ :=
  ∏ k : Fin n, G π ((tensorIndexEquiv W.outputDim n).symm a k)
    ((tensorIndexEquiv W.outputDim n).symm b k) x

theorem quarticTensorExchange_kernel (n : ℕ) (π : Fin 4 → Fin 2)
    (a b : Fin (W.outputDim ^ n)) (x : Fin 2 → ℤ) :
    (W.tensorPower n).eval a (quarticSampledInput π x) *
        star ((W.tensorPower n).eval b (quarticSampledInput (quarticSwapSample π) x)) =
      ∏ k : Fin n, W.eval ((tensorIndexEquiv W.outputDim n).symm a k) (quarticSampledInput π x) *
        star (W.eval ((tensorIndexEquiv W.outputDim n).symm b k)
          (quarticSampledInput (quarticSwapSample π) x)) := by
  simp only [tensorPower_eval, star_prod, Finset.prod_mul_distrib]

theorem quarticTensorExchangeCorrection_norm (n : ℕ) {N : ℕ} [NeZero N] {B : ℝ}
    (G : (Fin 4 → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ)
    (hG : ∀ π i j (x : Fin 2 → ZMod N), ‖G π i j (fun k => ((x k).val : ℤ))‖ ≤ B)
    (π : Fin 4 → Fin 2) (a b : Fin (W.outputDim ^ n)) (x : Fin 2 → ZMod N) :
    ‖W.quarticTensorExchangeCorrection n G π a b (fun k => ((x k).val : ℤ))‖ ≤ B ^ n := by
  rw [quarticTensorExchangeCorrection, norm_prod]
  calc
    _ ≤ ∏ _ : Fin n, B := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => hG _ _ _ x)
    _ = _ := by simp

theorem quarticTensorExchangeCorrection_mean_error (n : ℕ) {N : ℕ} [NeZero N] {B ε : ℝ}
    (G : (Fin 4 → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ) (hB : 1 ≤ B)
    (hG : ∀ π i j (x : Fin 2 → ZMod N), ‖G π i j (fun k => ((x k).val : ℤ))‖ ≤ B)
    (herr : ∀ π i j, (𝔼 x : Fin 2 → ZMod N,
      ‖W.eval i (quarticSampledInput π (fun k => ((x k).val : ℤ))) *
          star (W.eval j (quarticSampledInput (quarticSwapSample π) (fun k => ((x k).val : ℤ)))) -
        G π i j (fun k => ((x k).val : ℤ))‖) ≤ ε)
    (π : Fin 4 → Fin 2) (a b : Fin (W.outputDim ^ n)) :
    (𝔼 x : Fin 2 → ZMod N,
      ‖(W.tensorPower n).eval a (quarticSampledInput π (fun k => ((x k).val : ℤ))) *
          star ((W.tensorPower n).eval b
            (quarticSampledInput (quarticSwapSample π) (fun k => ((x k).val : ℤ)))) -
        W.quarticTensorExchangeCorrection n G π a b (fun k => ((x k).val : ℤ))‖) ≤ B ^ n * (n * ε) := by
  let i := (tensorIndexEquiv W.outputDim n).symm a
  let j := (tensorIndexEquiv W.outputDim n).symm b
  have h := mean_prod_error_le
    (fun k (x : Fin 2 → ZMod N) =>
      W.eval (i k) (quarticSampledInput π (fun l => ((x l).val : ℤ))) *
        star (W.eval (j k) (quarticSampledInput (quarticSwapSample π) (fun l => ((x l).val : ℤ)))))
    (fun k (x : Fin 2 → ZMod N) => G π (i k) (j k) (fun l => ((x l).val : ℤ))) hB
    (fun k x => (by
      rw [norm_mul, norm_star]
      exact ((mul_le_of_le_one_left (norm_nonneg _) (W.norm_eval _ _)).trans
        (W.norm_eval _ _)).trans hB))
    (fun _ x => hG _ _ _ x) (fun k => herr π (i k) (j k))
  simpa only [Fintype.card_fin, quarticTensorExchange_kernel, quarticTensorExchangeCorrection, i, j] using h

theorem exists_quarticTensorExchangeCorrection_expansion (n : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p), 0 ≤ q →
      ∀ G : (Fin 4 → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ,
      (∀ π i j, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 3 q (G π i j))) →
      ∀ π a b, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 3 ((q + C) ^ C)
        (W.quarticTensorExchangeCorrection n G π a b)) := by
  obtain ⟨C, hC, hprod⟩ := NativeIntegerExpansion.exists_fin_prod_budget n
  refine ⟨C, hC, ?_⟩
  intro p q W hq G hG π a b
  exact hprod _ hq (fun _ => hG _ _ _)

theorem dilationTensorQuarticExchangeCorrection_mean_error (d n : ℕ) [NeZero d]
    {N : ℕ} [NeZero N] {ε : ℝ}
    (G : (Fin 4 → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ)
    (hG : ∀ π i j (x : Fin 2 → ZMod N), ‖G π i j (fun k => ((x k).val : ℤ))‖ ≤ 1)
    (herr : ∀ π i j, (𝔼 x : Fin 2 → ZMod N,
      ‖W.eval i (quarticSampledInput π (fun k => ((x k).val : ℤ))) *
          star (W.eval j (quarticSampledInput (quarticSwapSample π) (fun k => ((x k).val : ℤ)))) -
        G π i j (fun k => ((x k).val : ℤ))‖) ≤ ε)
    (π : Fin 4 → Fin 2) (a b : Fin (W.outputDim ^ n)) :
    (𝔼 x : Fin 2 → ZMod N,
      ‖((W.rationalDilation ((d : ℚ)⁻¹)).tensorPower n).eval a
            (quarticSampledInput π (fun k => ((x k).val : ℤ))) *
          star (((W.rationalDilation ((d : ℚ)⁻¹)).tensorPower n).eval b
            (quarticSampledInput (quarticSwapSample π) (fun k => ((x k).val : ℤ)))) -
        (W.rationalDilation ((d : ℚ)⁻¹)).quarticTensorExchangeCorrection n
          (W.divisionQuarticExchangeCorrection d G) π a b (fun k => ((x k).val : ℤ))‖) ≤
      (W.outputDim : ℝ) ^ (2 * n) * (n * ((d : ℝ) ^ 2 * (W.outputDim : ℝ) ^ 2 * ε)) := by
  have hd : (1 : ℝ) ≤ W.outputDim := by exact_mod_cast W.output_pos
  have hB : 1 ≤ (W.outputDim : ℝ) ^ 2 := by nlinarith
  have hH (π : Fin 4 → Fin 2) (i j : Fin W.outputDim) (x : Fin 2 → ZMod N) :
      ‖W.divisionQuarticExchangeCorrection d G π i j (fun k => ((x k).val : ℤ))‖ ≤ (W.outputDim : ℝ) ^ 2 := by
    simpa only [mul_one] using W.divisionQuarticExchangeCorrection_norm d G hG π i j x
  have h := (W.rationalDilation ((d : ℚ)⁻¹)).quarticTensorExchangeCorrection_mean_error n
    (W.divisionQuarticExchangeCorrection d G) hB hH
    (W.divisionQuarticExchangeCorrection_mean_error d G herr) π a b
  simpa only [← pow_mul] using h

noncomputable def quarticRootExchangeCorrection
    (G : (Fin 4 → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ) :=
  (W.rationalDilation (((4 : ℕ) : ℚ)⁻¹)).quarticTensorExchangeCorrection 64 (W.divisionQuarticExchangeCorrection 4 G)

theorem quarticRootExchangeCorrection_norm {N : ℕ} [NeZero N]
    (G : (Fin 4 → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ)
    (hG : ∀ π i j (x : Fin 2 → ZMod N), ‖G π i j (fun k => ((x k).val : ℤ))‖ ≤ 1)
    (π : Fin 4 → Fin 2) (a b : Fin W.quarticRoot.outputDim) (x : Fin 2 → ZMod N) :
    ‖W.quarticRootExchangeCorrection G π a b (fun k => ((x k).val : ℤ))‖ ≤ (W.outputDim : ℝ) ^ 128 := by
  have hH (π : Fin 4 → Fin 2) (i j : Fin W.outputDim) (x : Fin 2 → ZMod N) :
      ‖W.divisionQuarticExchangeCorrection 4 G π i j (fun k => ((x k).val : ℤ))‖ ≤ (W.outputDim : ℝ) ^ 2 := by
    simpa only [mul_one] using W.divisionQuarticExchangeCorrection_norm 4 G hG π i j x
  simpa only [quarticRootExchangeCorrection, ← pow_mul] using
    (W.rationalDilation (((4 : ℕ) : ℚ)⁻¹)).quarticTensorExchangeCorrection_norm 64
      (W.divisionQuarticExchangeCorrection 4 G) hH π a b x

theorem quarticRootExchangeCorrection_mean_error {N : ℕ} [NeZero N] {ε : ℝ}
    (G : (Fin 4 → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ)
    (hG : ∀ π i j (x : Fin 2 → ZMod N), ‖G π i j (fun k => ((x k).val : ℤ))‖ ≤ 1)
    (herr : ∀ π i j, (𝔼 x : Fin 2 → ZMod N,
      ‖W.eval i (quarticSampledInput π (fun k => ((x k).val : ℤ))) *
          star (W.eval j (quarticSampledInput (quarticSwapSample π) (fun k => ((x k).val : ℤ)))) -
        G π i j (fun k => ((x k).val : ℤ))‖) ≤ ε)
    (π : Fin 4 → Fin 2) (a b : Fin W.quarticRoot.outputDim) :
    (𝔼 x : Fin 2 → ZMod N,
      ‖W.quarticRoot.eval a (quarticSampledInput π (fun k => ((x k).val : ℤ))) *
          star (W.quarticRoot.eval b
            (quarticSampledInput (quarticSwapSample π) (fun k => ((x k).val : ℤ)))) -
        W.quarticRootExchangeCorrection G π a b (fun k => ((x k).val : ℤ))‖) ≤
      1024 * (W.outputDim : ℝ) ^ 130 * ε := by
  have h := W.dilationTensorQuarticExchangeCorrection_mean_error 4 64 G hG herr π a b
  exact h.trans_eq (by
    norm_num only [Nat.cast_ofNat]
    change (W.outputDim : ℝ) ^ 128 * (64 * (16 * (W.outputDim : ℝ) ^ 2 * ε)) = _
    calc
      _ = (64 * 16 : ℝ) * ((W.outputDim : ℝ) ^ 128 * (W.outputDim : ℝ) ^ 2) * ε := by ring
      _ = _ := by rw [← pow_add]; norm_num)

theorem exists_quarticRootExchangeCorrection_expansion :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p), 0 ≤ q →
      ∀ G : (Fin 4 → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ,
      (∀ π i j, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 3 q (G π i j))) →
      ∀ π a b, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 3 ((p + q + C) ^ C)
        (W.quarticRootExchangeCorrection G π a b)) := by
  obtain ⟨A, _, hdivision⟩ := exists_divisionQuarticExchangeCorrection_expansion 4
  obtain ⟨B, _, htensor⟩ := exists_quarticTensorExchangeCorrection_expansion 64
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (((X + Polynomial.C A) ^ A + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro p q W hq G hG π a b
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  obtain ⟨E⟩ := htensor (W.rationalDilation (((4 : ℕ) : ℚ)⁻¹)) (by positivity : 0 ≤ (p + q + A) ^ A)
    (W.divisionQuarticExchangeCorrection 4 G) (hdivision W hq G hG) π a b
  have hcost : ((p + q + A) ^ A + B) ^ B ≤ (p + q + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget (p + q) (add_nonneg hp hq)
  exact ⟨E.mono hcost⟩

end Erdos3.NativeMultidegreeNilcharacter

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedReferenceJetWindow
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial
open scoped BigOperators

def translatePhysicalCube {X α : Type*} (base : X → ℤ)
    (v : X → (Unit ⊕ α) → ℤ) : X → (Unit ⊕ α) → ℤ :=
  fun x i => physicalCubeOffset base x i + v x i

theorem physicalCubeVertexValue_translate {X α : Type*} (base : X → ℤ)
    (v : X → (Unit ⊕ α) → ℤ) (s : Finset α) :
    physicalCubeVertexValue (translatePhysicalCube base v) s =
      fun x => base x + physicalCubeVertexValue v s x := by
  funext x
  simp only [physicalCubeVertexValue, translatePhysicalCube, physicalCubeOffset,
    zero_add, add_assoc]

theorem physicalResidueReconstruction_translate {K X α : Type*} [Fintype K]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (r : Option K × X → ℤ) (q : X → ℕ) (v : X → (Unit ⊕ α) → ℤ) :
    physicalResidueReconstruction root D base r q v =
      translatePhysicalCube base (physicalResidueReconstruction root D 0 r q v) := by
  funext x i
  cases i <;> simp [physicalResidueReconstruction, physicalCubeRootDifferences,
    translatePhysicalCube, physicalCubeOffset, add_assoc]

theorem physicalCubeCoveredSample_translate {X : Type*} {m q : ℕ}
    {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ)) (cover : ℕ)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j e, coefficients (p j) e ∈ U j) (base : X → ℤ)
    (v : X → (Unit ⊕ Fin q) → ℤ) :
    physicalCubeCoveredSample U cover
        (fun j => translate (fun x => (base x : ℝ)) (p j))
        (fun j => coefficients_translate_mem (U j) (fun x => (base x : ℝ)) (p j) (hm j)) v =
      physicalCubeCoveredSample U cover p hm (translatePhysicalCube base v) := by
  funext j
  dsimp only [physicalCubeCoveredSample]
  apply congrArg (QuotientAddGroup.mk' (subspaceArrayIntegerLattice (Finset (Fin q)) (U j)))
  apply congrArg (fun w : Finset (Fin q) → U j => (cover : ℝ)⁻¹ • w)
  funext s
  apply Subtype.ext
  rw [eval_restrictCoefficients, eval_restrictCoefficients, eval_translate]
  apply congrArg (fun x : X → ℝ => eval x (p j))
  funext x
  rw [physicalCubeVertexValue_translate]
  simp only [Int.cast_add, add_comm]

theorem physicalCubeEuclideanSample_translate {X : Type*} {m q : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (cover : ℕ)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j e, coefficients (p j) e ∈ U j) (base : X → ℤ)
    (v : X → (Unit ⊕ Fin q) → ℤ) :
    physicalCubeEuclideanSample U cover
        (fun j => translate (fun x => (base x : ℝ)) (p j))
        (fun j => coefficients_translate_mem (U j) (fun x => (base x : ℝ)) (p j) (hm j)) v =
      physicalCubeEuclideanSample U cover p hm (translatePhysicalCube base v) := by
  unfold physicalCubeEuclideanSample
  rw [physicalCubeCoveredSample_translate]

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial

theorem physicalCubeRowSample_translate {X : Type*} {m dim : ℕ}
    {J O : Fin m → Type*} [∀ j, Fintype (J j)] [∀ j, Fintype (O j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (d : ℕ)
    (rows : ∀ j, O j → Finset (Fin dim))
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j e, coefficients (p j) e ∈ U j) (base : X → ℤ)
    (v : X → (Unit ⊕ Fin dim) → ℤ) :
    physicalCubeRowSample U d rows
        (fun j => translate (fun x => (base x : ℝ)) (p j))
        (fun j => coefficients_translate_mem (U j) (fun x => (base x : ℝ)) (p j) (hm j)) v =
      physicalCubeRowSample U d rows p hm (translatePhysicalCube base v) := by
  unfold physicalCubeRowSample
  rw [physicalCubeCoveredSample_translate]

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial
open scoped BigOperators Classical

theorem physicalResidueReconstruction_injective {K X α : Type*} [Fintype K]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (r : Option K × X → ℤ) (q : X → ℕ) (hq : ∀ x, 0 < q x) :
    Function.Injective (physicalResidueReconstruction root D base r q) := by
  intro v w h
  funext x i
  have he := congrFun (congrFun h x) i
  have hn : (q x : ℤ) ≠ 0 := by exact_mod_cast (hq x).ne'
  exact mul_left_cancel₀ hn (add_left_cancel he)

theorem physicalResidueReconstruction_columnResidue {K X : Type*} [Fintype K] {q : ℕ}
    (root : K → ℤ) (D : Matrix (Fin q) K ℤ) (base : X → ℤ)
    (r : Option K × X → ℤ) (stride : X → ℕ) (v : X → (Unit ⊕ Fin q) → ℤ) :
    columnResiduePattern stride
        (standardPhysicalCubeFrame (physicalResidueReconstruction root D base r stride v)) =
      columnResiduePattern stride (standardPhysicalCubeFrame (physicalCubeRootDifferences root D base r)) := by
  funext z
  rcases z with ⟨k,x⟩
  cases k <;> simp [columnResiduePattern, standardPhysicalCubeFrame,
    physicalResidueReconstruction]

theorem physicalResidueReconstruction_jet_sum {K X : Type*} [Fintype K] [Fintype X] [DecidableEq X]
    {m q : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (cover : ℕ)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j e, VectorPolynomial.coefficients (p j) e ∈ U j)
    (root : K → ℤ) (D : Matrix (Fin q) K ℤ) (base : X → ℤ)
    (r : Option K × X → ℤ) (stride : X → ℕ) (hs : ∀ x, 0 < stride x)
    (g : EuclideanJetLayers U (fun j : Fin m => BoundedBooleanJet (Fin q) (j.val + 1)) → ℝ)
    (window : Finset (X → (Unit ⊕ Fin q) → ℤ)) :
    (∑ v ∈ window.image (physicalResidueReconstruction root D 0 r stride),
      g (physicalCubeEuclideanSample U cover
        (fun j => VectorPolynomial.translate (fun x => (base x : ℝ)) (p j))
        (fun j => VectorPolynomial.coefficients_translate_mem (U j)
          (fun x => (base x : ℝ)) (p j) (hm j)) v)) =
      ∑ v ∈ window, g (physicalCubeEuclideanSample U cover p hm
        (physicalResidueReconstruction root D base r stride v)) := by
  classical
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro v _
    apply congrArg g
    rw [physicalCubeEuclideanSample_translate, ← physicalResidueReconstruction_translate]
  · intro v _ w _ he
    exact physicalResidueReconstruction_injective root D 0 r stride hs he

theorem spatialWindow_four_coordinate_bound {X α : Type*} [Fintype X] [Fintype α]
    (H : X → ℝ) (hH : ∀ x, 0 ≤ H x) {v : X → (Unit ⊕ α) → ℤ}
    (hv : v ∈ spatialWindow H 4) (x : X) (i : Unit ⊕ α) :
    |(v x i : ℝ)| ≤ 8 * H x := by
  have h := (mem_spatialWindow_iff H 4 v).mp hv
  have hr : |(v x (.inl ()) : ℝ)| ≤ H x * 4 := h x (.inl ())
  cases i with
  | inl i => cases i; nlinarith [hH x]
  | inr i =>
    have hd : |(v x (.inl ()) : ℝ) + (v x (.inr i) : ℝ)| ≤ H x * 4 := by
      simpa only [spatialStar, Sum.elim_inr, Int.cast_add] using h x (.inr i)
    rcases abs_le.mp hr with ⟨hr₁,hr₂⟩
    rcases abs_le.mp hd with ⟨hd₁,hd₂⟩
    apply abs_le.mpr
    constructor <;> linarith

theorem physicalCube_zero_residue_bound {K X α : Type*} [Fintype K]
    (root : K → ℤ) (D : Matrix α K ℤ) (stride : X → ℕ)
    (r : Option K × X → ℤ) (hr : ∀ k x, |(r (k,x) : ℝ)| ≤ stride x)
    (H : X → ℝ)
    (hrows : ∀ x i, (∑ k, |(physicalCubeCoefficient root D i k : ℝ)|) ≤ H x)
    (x : X) (i : Unit ⊕ α) :
    |(physicalCubeRootDifferences root D 0 r x i : ℝ)| ≤ (stride x : ℝ) * H x := by
  have hz : physicalCubeOffset (0 : X → ℤ) x i = 0 := by cases i <;> rfl
  simp only [physicalCubeRootDifferences, hz, zero_add, Int.cast_sum, Int.cast_mul]
  calc
    _ ≤ ∑ k, |(physicalCubeCoefficient root D i k : ℝ) * (r (k,x) : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k, |(physicalCubeCoefficient root D i k : ℝ)| * |(r (k,x) : ℝ)| := by
      simp only [abs_mul]
    _ ≤ ∑ k, |(physicalCubeCoefficient root D i k : ℝ)| * (stride x : ℝ) := by
      exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hr k x) (abs_nonneg _))
    _ = (∑ k, |(physicalCubeCoefficient root D i k : ℝ)|) * (stride x : ℝ) :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ H x * (stride x : ℝ) := mul_le_mul_of_nonneg_right (hrows x i) (Nat.cast_nonneg _)
    _ = _ := mul_comm _ _

noncomputable def referenceJetEnvelopeWidths {X : Type*} {q : ℕ}
    (stride : X → ℕ) (H : X → ℝ) : Option (Fin q) × X → ℝ :=
  fun z => 20 * (stride z.2 : ℝ) * H z.2

theorem referenceJetEnvelopeWidths_pos {X : Type*} {q : ℕ}
    (stride : X → ℕ) (hs : ∀ x, 0 < stride x) (H : X → ℝ) (hH : ∀ x, 0 < H x)
    (z : Option (Fin q) × X) : 0 < referenceJetEnvelopeWidths stride H z := by
  exact mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr (hs z.2))) (hH z.2)

theorem referenceJetEnvelopeWidths_residue {X : Type*} {q : ℕ}
    (stride : X → ℕ) (hs : ∀ x, 0 < stride x) (H : X → ℝ) (z : Option (Fin q) × X) :
    residueProfileWidth stride (referenceJetEnvelopeWidths stride H) z = 20 * H z.2 := by
  have hn : (stride z.2 : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hs z.2)).ne'
  dsimp only [residueProfileWidth, referenceJetEnvelopeWidths]
  field_simp

theorem physicalResidueReconstruction_envelope {K X : Type*} [Fintype K] [Fintype X] {q : ℕ}
    (root : K → ℤ) (D : Matrix (Fin q) K ℤ) (stride : X → ℕ) (hs : ∀ x, 0 < stride x)
    (r : Option K × X → ℤ) (H : X → ℝ) (hH : ∀ x, 0 < H x)
    (hoffset : ∀ x i, |(physicalCubeRootDifferences root D 0 r x i : ℝ)| ≤ (stride x : ℝ) * H x)
    {v : X → (Unit ⊕ Fin q) → ℤ} (hv : v ∈ spatialWindow H 4)
    (z : Option (Fin q) × X) :
    |(standardPhysicalCubeFrame (physicalResidueReconstruction root D 0 r stride v) z : ℝ) /
      referenceJetEnvelopeWidths stride H z| ≤ 1 / 2 := by
  have hcoord (i : Unit ⊕ Fin q) :
      |(physicalResidueReconstruction root D 0 r stride v z.2 i : ℝ)| ≤
        9 * (stride z.2 : ℝ) * H z.2 := by
    simp only [physicalResidueReconstruction, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (stride z.2) : (0 : ℝ) ≤ stride z.2)]
    have h := mul_le_mul_of_nonneg_left
      (spatialWindow_four_coordinate_bound H (fun x => (hH x).le) hv z.2 i)
      (Nat.cast_nonneg (stride z.2) : (0 : ℝ) ≤ stride z.2)
    linarith [hoffset z.2 i]
  have hf : |(standardPhysicalCubeFrame (physicalResidueReconstruction root D 0 r stride v) z : ℝ)| ≤
      9 * (stride z.2 : ℝ) * H z.2 := by
    rcases z with ⟨k,x⟩
    cases k with
    | none => exact hcoord (.inl ())
    | some k => exact hcoord (.inr k)
  rw [abs_div, abs_of_pos (referenceJetEnvelopeWidths_pos stride hs H hH z),
    div_le_iff₀ (referenceJetEnvelopeWidths_pos stride hs H hH z)]
  dsimp only [referenceJetEnvelopeWidths]
  nlinarith [mul_pos (Nat.cast_pos.mpr (hs z.2) : (0 : ℝ) < stride z.2) (hH z.2)]

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

theorem referenceJetEnvelopeWidths_trimmed {X : Type*} {q : ℕ}
    (stride N : X → ℕ) (hs : ∀ x, 0 < stride x) (τ : ℝ) (z : Option (Fin q) × X) :
    referenceJetEnvelopeWidths stride (trimmedSpatialRootScale τ N stride) z =
      (5 / 2 : ℝ) * τ * (N z.2 : ℝ) := by
  have hn : (stride z.2 : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hs z.2)).ne'
  dsimp only [referenceJetEnvelopeWidths, trimmedSpatialRootScale]
  field_simp
  ring

end Erdos3.BooleanCubeKernel

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} (c : LayerSamplerVariables G I n B → ℤ)
variable (x : G → IntegerScalarCubeBox α S.value)

theorem allocatedPhysicalCube_coefficient_row_sum
    (y : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U basis S))
    (i : Unit ⊕ α) :
    (∑ k, |(physicalCubeCoefficient (allocatedPhysicalCubeRoot B U basis S c x y)
      (allocatedPhysicalCubeDirections B U basis S x y) i k : ℝ)|) ≤
      Fintype.card (Option (LayerSamplerVariables G I n B)) * allocatedPhysicalEntryBudget B U basis S c := by
  calc
    _ ≤ ∑ _k : Option (LayerSamplerVariables G I n B), allocatedPhysicalEntryBudget B U basis S c :=
      Finset.sum_le_sum (fun k _ => allocatedPhysicalCube_coefficient_entry_bound B U basis S c x y i k)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem allocatedNarrow_reference_jet_geometry
    (y : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U basis S))
    {X : Type*} (N stride : X → ℕ) (hN : ∀ t, 0 < N t) (hs : ∀ t, 0 < stride t)
    {W τ ξ ρ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ1 : ξ ≤ 1) (hρ : 0 < ρ)
    (hsize : ∀ t, 8 * (1 + W) * (stride t : ℝ) * ρ ≤ (ξ * τ) * (N t : ℝ))
    (hρ8 : 8 * (probabilityProfileLipschitz : ℝ) ≤ ρ)
    (hρshift : 2 * (Fintype.card (Option (LayerSamplerVariables G I n B)) *
      (2 * allocatedPhysicalEntryBudget B U basis S c)) ≤ ρ) (t : X) :
    let H := trimmedSpatialRootScale τ N stride
    0 < H t ∧
      (∀ i, (∑ k, |(physicalCubeCoefficient (allocatedPhysicalCubeRoot B U basis S c x y)
        (allocatedPhysicalCubeDirections B U basis S x y) i k : ℝ)|) ≤ H t) ∧
      τ * (N t : ℝ) ≤ 20 * (stride t : ℝ) * H t ∧
      8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * H t := by
  intro H
  have hH : ρ ≤ H t :=
    (narrowTrimmedSpatial_scale_lower hW hτ hξ1 hρ.le N stride t (hN t) (hs t) (hsize t)).1
  have hpos : 0 < H t := hρ.trans_le hH
  refine ⟨hpos, ?_, ?_, ?_⟩
  · intro i
    apply (allocatedPhysicalCube_coefficient_row_sum B U basis S c x y i).trans
    have he : 0 ≤ allocatedPhysicalEntryBudget B U basis S c :=
      zero_le_one.trans (allocatedPhysicalEntryBudget_one_le B U basis S c)
    have hc := mul_nonneg (Nat.cast_nonneg (Fintype.card (Option (LayerSamplerVariables G I n B))) :
      (0 : ℝ) ≤ Fintype.card (Option (LayerSamplerVariables G I n B))) he
    nlinarith
  · have he := referenceJetEnvelopeWidths_trimmed (q := 0) stride N hs τ (none,t)
    change 20 * (stride t : ℝ) * H t = (5 / 2 : ℝ) * τ * (N t : ℝ) at he
    rw [he]
    nlinarith [mul_nonneg hτ.le (Nat.cast_nonneg (N t) : (0 : ℝ) ≤ N t)]
  · exact hρ8.trans (hH.trans (by linarith))

theorem allocatedNarrow_reference_comparison_geometry
    (y : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U basis S))
    {X : Type*} (N stride : X → ℕ) (hN : ∀ t, 0 < N t) (hs : ∀ t, 0 < stride t)
    {W τ ξ ρ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ1 : ξ ≤ 1)
    (hsize : ∀ t, 8 * (1 + W) * (stride t : ℝ) * ρ ≤ (ξ * τ) * (N t : ℝ))
    (hρ8 : 8 * (probabilityProfileLipschitz : ℝ) ≤ ρ)
    (hρshift : 2 * (Fintype.card (Option (LayerSamplerVariables G I n B)) *
      (2 * allocatedPhysicalEntryBudget B U basis S c)) ≤ ρ) :
    let H := trimmedSpatialRootScale τ N stride
    (∀ t i, (∑ k, |(physicalCubeCoefficient (allocatedPhysicalCubeRoot B U basis S c x y)
      (allocatedPhysicalCubeDirections B U basis S x y) i k : ℝ)|) ≤ H t) ∧
    (∀ t, 8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * H t) ∧
    (∀ t, 1 ≤ H t) := by
  intro H
  have he := allocatedPhysicalEntryBudget_one_le B U basis S c
  have hc : (1 : ℝ) ≤ Fintype.card (Option (LayerSamplerVariables G I n B)) := by
    rw [Fintype.card_option, Nat.cast_add, Nat.cast_one]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hprod := mul_le_mul hc (show (1 : ℝ) ≤ allocatedPhysicalEntryBudget B U basis S c from he)
    zero_le_one (Nat.cast_nonneg _)
  have hρ : 1 ≤ ρ := by nlinarith only [hρshift, hprod]
  have hgeom (t : X) := allocatedNarrow_reference_jet_geometry B U basis S c x y N stride hN hs
    hW hτ hξ1 (zero_lt_one.trans_le hρ) hsize hρ8 hρshift t
  refine ⟨fun t => (hgeom t).2.1, fun t => (hgeom t).2.2.2, ?_⟩
  intro t
  exact hρ.trans (narrowTrimmedSpatial_scale_lower hW hτ hξ1
    (zero_le_one.trans hρ) N stride t (hN t) (hs t) (hsize t)).1

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedPlateauPointMixture
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (q : ℕ) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
variable (j : Fin m) (i : Fin (n j))
variable (hactive : S.value ^ (j.val + 1) < basisAxisScale (basis j) i)
variable (hq : 0 < q) (hsize : (Fintype.card α + 1) * q ≤ S.value)

local notation "conditioned" => FiniteProbabilityWeights.condition
  (principalTupleWeights B (layerSamplerDegree I n)
    (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S))
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)) hcell
local notation "constantLaw" => allocatedLayerIntegerPMFs B U basis hR hσ S j i
  (principalCoefficientChoice (G := G) (layerSamplerDegree I n) (Sigma.mk j (Sum.inr i)) none)
local notation "sources" => allocatedActiveResidueSources B U basis S j i hactive q hq r hsize
local notation "csource" => allocatedPrincipalNormalizedSource B U basis hR S j i hactive
local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))
local notation "torus" => blockTorusFactor (Fintype.card α) (j.val + 1)
  (Fintype.card (B (Sigma.mk j (Sum.inr i)))) (4 * gamma)

noncomputable def allocatedConstantPointApproximation (M : ℕ) [NeZero M]
    (rows : Finset (Finset α)) (z : rows → ℤ) (F : Finset (rows → Fin M)) : ℂ :=
  ∫ c, allocatedActiveResiduePointApproximation B U basis hR S q r j i hactive hq hsize M rows
    (fun t => booleanCoefficient (fun _ : Finset α => c) t) z F ∂(constantLaw).toMeasure

theorem allocatedConstantPointMixture_error_of_tail
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    {M : ℕ} [NeZero M] (hM : M = torus * basisAxisScale (basis j) i)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ j.val + 1)
    (x : G → IntegerScalarCubeBox α S.value) (z : rows → ℤ)
    (F : Finset (rows → Fin M)) {ε : ℝ} (hε : 0 ≤ ε)
    (htail : spectrumTail F (fun k => ‖∏ b : B ⟨j, Sum.inr i⟩,
      weightedModerateGridCoefficient csource ((sources) b) 0 M rows k‖) ≤ ε) :
    ‖(((basisAxisScale (basis j) i : ℝ) ^ rows.card *
        (((conditioned).toPMF.bind (fun y => integerMatrixImagePMF
          (boundedCoefficientJetMatrix (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y)
            (allocatedPhysicalCubeDirections B U basis S x y) (j.val + 1)
            (fun t : rows => (t : Finset α))) (allocatedLayerIntegerPMFs B U basis hR hσ S j i))) z).toReal : ℝ) : ℂ) -
      allocatedConstantPointApproximation B U basis hR hσ S q r j i hactive hq hsize M rows z F‖ ≤ ε := by
  unfold allocatedConstantPointApproximation
  rw [allocatedSupportedResidueJetPMF_constant_mixture B U basis hR hσ S q r hcell j i hgrid rows x]
  apply pmf_bind_point_approximation_error _ _ z _ (pow_nonneg (Nat.cast_nonneg _) _)
  intro c
  exact allocatedActiveResiduePointMass_error_of_tail B U basis hR hσ S q r hcell j i hactive hq hsize
    hM rows hrows (fun t => booleanCoefficient (fun _ : Finset α => c) t) z F hε htail

theorem allocatedConstantPointMixture_error
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    {M : ℕ} [NeZero M] (hM : M = torus * basisAxisScale (basis j) i)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) (P : ℝ)
    (hcP : scalarCubePrimitiveEnvelope Empty A 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ j.val + 1)
    (hB : positiveModerateSpectrumBlockCount j.val rows.card
      ((layerTailDegree m + 1) * rows.card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (x : G → IntegerScalarCubeBox α S.value) (z : rows → ℤ) :
    ‖(((basisAxisScale (basis j) i : ℝ) ^ rows.card *
        (((conditioned).toPMF.bind (fun y => integerMatrixImagePMF
          (boundedCoefficientJetMatrix (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y)
            (allocatedPhysicalCubeDirections B U basis S x y) (j.val + 1)
            (fun t : rows => (t : Finset α))) (allocatedLayerIntegerPMFs B U basis hR hσ S j i))) z).toReal : ℝ) : ℂ) -
      allocatedConstantPointApproximation B U basis hR hσ S q r j i hactive hq hsize M rows z
        (positiveModerateSpectrumCover rows M j.val P ((torus : ℝ) / (2 * gamma)) S.value
          (positiveModerateRetainedBias j.val rows.card ((layerTailDegree m + 1) * rows.card)
            P ((torus : ℝ) / (2 * gamma)) ((torus : ℝ) ^ rows.card) ε))‖ ≤ ε := by
  apply allocatedConstantPointMixture_error_of_tail B U basis hR hσ S q r hcell j i hactive hq hsize
    hgrid hM rows hrows x z _ hε.le
  have hMK : (M : ℝ) ≤ (torus : ℝ) * basisAxisScale (basis j) i := by
    simp only [hM, Nat.cast_mul, le_refl]
  exact allocatedSupportedResidueSpectrum_tail B U basis hR S j i hactive q hq r hsize
    hgrid A hA P hcP hsP (Nat.cast_nonneg torus) (Nat.pos_of_ne_zero (NeZero.ne M))
    hMK rows hrows hB hε hε1

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (q : ℕ) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
variable (j : Fin m) (i : Fin (n j))
variable (hactive : S.value ^ (j.val + 1) < basisAxisScale (basis j) i)
variable (hq : 0 < q) (hsize : (Fintype.card α + 1) * q ≤ S.value)

local notation "conditioned" => FiniteProbabilityWeights.condition
  (principalTupleWeights B (layerSamplerDegree I n)
    (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S))
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)) hcell
local notation "constantLaw" => allocatedLayerIntegerPMFs B U basis hR hσ S j i
  (principalCoefficientChoice (G := G) (layerSamplerDegree I n) (Sigma.mk j (Sum.inr i)) none)
local notation "sources" => allocatedActiveResidueSources B U basis S j i hactive q hq r hsize
local notation "csource" => allocatedPrincipalNormalizedSource B U basis hR S j i hactive
local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))
local notation "scale" => allocatedPrincipalGridScale (G := G) B U basis (R := R) j i
local notation "torus" => blockTorusFactor (Fintype.card α) (j.val + 1)
  (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 4
local notation "radius" => blockJetScaleBound (Fintype.card α) (j.val + 1)
  (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 4

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
noncomputable def allocatedResiduePlateauApproximation
    (M : ℕ) [NeZero M] (rows : Finset (Finset α)) (shift z : rows → ℤ)
    (F : Finset (rows → Fin M)) : ℂ :=
  weightedModeratePlateauApproximation (fun _ : B ⟨j, Sum.inr i⟩ => csource) sources
    (fun _ => 0) scale radius rows shift z F

theorem allocatedResiduePlateauApproximation_error_of_tail
    {M : ℕ} [NeZero M] (hM : M = torus * scale)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ j.val + 1)
    (shift z : rows → ℤ) (F : Finset (rows → Fin M)) {ε : ℝ} (hε : 0 ≤ ε)
    (htail : spectrumTail F (fun k => ‖∏ b : B ⟨j, Sum.inr i⟩,
      weightedModerateGridCoefficient csource ((sources) b) 0 M rows k‖) ≤ ε) :
    ‖(((scale : ℝ) ^ rows.card *
        (allocatedSupportedResidueJetPMF B U basis hR hσ S q r hcell j i rows shift z).toReal : ℝ) : ℂ) -
      allocatedResiduePlateauApproximation B U basis hR S q r j i hactive hq hsize
        M rows shift z F‖ ≤ ε := by
  exact weightedModeratePointMass_error_plateau (fun _ : B ⟨j, Sum.inr i⟩ => csource)
    sources (fun _ => 0) (by norm_num) (allocatedPrincipalGridScale_pos B U basis hR S j i hactive)
    (allocatedActiveResidueSources_natural_volume B U basis hR S q r j i hactive hq hsize)
    hM rows hrows shift z
    (allocatedSupportedResidueJetPMF B U basis hR hσ S q r hcell j i rows shift)
    (allocatedSupportedResidueJetPMF_source B U basis hR hσ S q r hcell j i hactive hq hsize rows shift)
    F hε (by simpa only [Int.cast_zero] using htail)

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
theorem allocatedResiduePlateauApproximation_norm_le
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    (hgamma : gamma ≤ S.value)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) (P : ℝ)
    (hcP : scalarCubePrimitiveEnvelope Empty A 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P)
    {M : ℕ} [NeZero M] (hM : M = torus * scale)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ j.val + 1)
    (hB : positiveModerateSpectrumBlockCount j.val rows.card
      ((layerTailDegree m + 2) * rows.card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    (shift z : rows → ℤ) (F : Finset (rows → Fin M)) :
    ‖allocatedResiduePlateauApproximation B U basis hR S q r j i hactive hq hsize M rows shift z F‖ ≤
      positiveModerateSpectrumCardBudget j.val rows.card ((layerTailDegree m + 2) * rows.card)
        P (torus : ℝ) ((2 * (torus : ℝ)) ^ rows.card) 1 + 1 := by
  have hMK : (M : ℝ) ≤ (torus : ℝ) * scale := by
    simp only [hM, Nat.cast_mul, le_refl]
  have hscale : ((scale : ℝ) / M) ^ rows.card ≤ 1 := by
    rw [hM, Nat.cast_mul]
    exact grid_scale_factor_le_one _ _ _ (blockTorusFactor_pos _ _ _ _)
      (allocatedPrincipalGridScale_pos B U basis hR S j i hactive)
  have hcap := allocatedNaturalGridSpectrum_absolute_cap B U basis hR S j i hactive q hq r hsize
    hgrid hgamma A hA P hcP hsP (Nat.cast_nonneg torus) (Nat.pos_of_ne_zero (NeZero.ne M)) hMK rows hrows hB
  exact weightedModeratePlateauApproximation_norm_le_cap
    (fun _ : B ⟨j, Sum.inr i⟩ => csource) sources (fun _ => 0) radius rows shift z F hscale
    (by simpa only [Int.cast_zero] using hcap)

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
noncomputable def allocatedConstantPlateauApproximation
    (M : ℕ) [NeZero M] (rows : Finset (Finset α)) (z : rows → ℤ)
    (F : Finset (rows → Fin M)) : ℂ :=
  ∫ c, allocatedResiduePlateauApproximation B U basis hR S q r j i hactive hq hsize M rows
    (fun t => booleanCoefficient (fun _ : Finset α => c) t) z F ∂(constantLaw).toMeasure

theorem allocatedConstantPlateauApproximation_error_of_tail
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    {M : ℕ} [NeZero M] (hM : M = torus * scale)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ j.val + 1)
    (x : G → IntegerScalarCubeBox α S.value) (z : rows → ℤ)
    (F : Finset (rows → Fin M)) {ε : ℝ} (hε : 0 ≤ ε)
    (htail : spectrumTail F (fun k => ‖∏ b : B ⟨j, Sum.inr i⟩,
      weightedModerateGridCoefficient csource ((sources) b) 0 M rows k‖) ≤ ε) :
    ‖(((scale : ℝ) ^ rows.card *
        (((conditioned).toPMF.bind (fun y => integerMatrixImagePMF
          (boundedCoefficientJetMatrix (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y)
            (allocatedPhysicalCubeDirections B U basis S x y) (j.val + 1)
            (fun t : rows => (t : Finset α))) (allocatedLayerIntegerPMFs B U basis hR hσ S j i))) z).toReal : ℝ) : ℂ) -
      allocatedConstantPlateauApproximation B U basis hR hσ S q r j i hactive hq hsize M rows z F‖ ≤ ε := by
  unfold allocatedConstantPlateauApproximation
  rw [allocatedSupportedResidueJetPMF_constant_mixture B U basis hR hσ S q r hcell j i hgrid rows x]
  apply pmf_bind_point_approximation_error _ _ z _ (pow_nonneg (Nat.cast_nonneg _) _)
  intro c
  exact allocatedResiduePlateauApproximation_error_of_tail B U basis hR hσ S q r hcell j i
    hactive hq hsize hM rows hrows (fun t => booleanCoefficient (fun _ : Finset α => c) t) z F hε htail

theorem allocatedConstantPlateauApproximation_error
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    (hgamma : gamma ≤ S.value)
    {M : ℕ} [NeZero M] (hM : M = torus * scale)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) (P : ℝ)
    (hcP : scalarCubePrimitiveEnvelope Empty A 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ j.val + 1)
    (hB : positiveModerateSpectrumBlockCount j.val rows.card
      ((layerTailDegree m + 2) * rows.card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (x : G → IntegerScalarCubeBox α S.value) (z : rows → ℤ) :
    ‖(((scale : ℝ) ^ rows.card *
        (((conditioned).toPMF.bind (fun y => integerMatrixImagePMF
          (boundedCoefficientJetMatrix (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y)
            (allocatedPhysicalCubeDirections B U basis S x y) (j.val + 1)
            (fun t : rows => (t : Finset α))) (allocatedLayerIntegerPMFs B U basis hR hσ S j i))) z).toReal : ℝ) : ℂ) -
      allocatedConstantPlateauApproximation B U basis hR hσ S q r j i hactive hq hsize M rows z
        (positiveModerateSpectrumCover rows M j.val P (torus : ℝ) S.value
          (positiveModerateRetainedBias j.val rows.card ((layerTailDegree m + 2) * rows.card)
            P (torus : ℝ) ((2 * (torus : ℝ)) ^ rows.card) ε))‖ ≤ ε := by
  apply allocatedConstantPlateauApproximation_error_of_tail B U basis hR hσ S q r hcell j i
    hactive hq hsize hgrid hM rows hrows x z _ hε.le
  have hMK : (M : ℝ) ≤ (torus : ℝ) * scale := by
    simp only [hM, Nat.cast_mul, le_refl]
  exact allocatedNaturalGridSpectrum_tail B U basis hR S j i hactive q hq r hsize
    hgrid hgamma A hA P hcP hsP (Nat.cast_nonneg torus) (Nat.pos_of_ne_zero (NeZero.ne M))
    hMK rows hrows hB hε hε1

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
theorem allocatedConstantPlateauApproximation_norm_le
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    (hgamma : gamma ≤ S.value)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) (P : ℝ)
    (hcP : scalarCubePrimitiveEnvelope Empty A 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P)
    {M : ℕ} [NeZero M] (hM : M = torus * scale)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ j.val + 1)
    (hB : positiveModerateSpectrumBlockCount j.val rows.card
      ((layerTailDegree m + 2) * rows.card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    (z : rows → ℤ) (F : Finset (rows → Fin M)) :
    ‖allocatedConstantPlateauApproximation B U basis hR hσ S q r j i hactive hq hsize M rows z F‖ ≤
      positiveModerateSpectrumCardBudget j.val rows.card ((layerTailDegree m + 2) * rows.card)
        P (torus : ℝ) ((2 * (torus : ℝ)) ^ rows.card) 1 + 1 := by
  unfold allocatedConstantPlateauApproximation
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
    (ae_of_all (constantLaw).toMeasure (fun c =>
      allocatedResiduePlateauApproximation_norm_le B U basis hR S q r j i hactive hq hsize
        hgrid hgamma A hA P hcP hsP hM rows hrows hB _ z F))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedPhysicalPointMixture
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (q : ℕ) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
variable (j : Fin m) (i : Fin (n j))

local notation "conditioned" => FiniteProbabilityWeights.condition
  (principalTupleWeights B (layerSamplerDegree I n)
    (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S))
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)) hcell

noncomputable def allocatedSupportedPhysicalGridPMF
    (rows : Finset (Finset α)) (x : G → IntegerScalarCubeBox α S.value) : PMF (rows → ℤ) :=
  (conditioned).toPMF.bind (fun y =>
    integerMatrixImagePMF (boundedCoefficientJetMatrix
      (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y)
      (allocatedPhysicalCubeDirections B U basis S x y) (j.val + 1)
      (fun t : rows => (t : Finset α))) (allocatedLayerIntegerPMFs B U basis hR hσ S j i))

variable (hactive : S.value ^ (j.val + 1) < basisAxisScale (basis j) i)
variable (hq : 0 < q) (hsize : (Fintype.card α + 1) * q ≤ S.value)

local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))
local notation "torus" => blockTorusFactor (Fintype.card α) (j.val + 1)
  (Fintype.card (B (Sigma.mk j (Sum.inr i)))) (4 * gamma)
local notation "constantLaw" => allocatedLayerIntegerPMFs B U basis hR hσ S j i
  (principalCoefficientChoice (G := G) (layerSamplerDegree I n) (Sigma.mk j (Sum.inr i)) none)

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
noncomputable def allocatedSupportedPhysicalPointApproximation
    (P ε : ℝ) (M : ℕ) [NeZero M] (rows : Finset (Finset α)) (z : rows → ℤ) : ℂ :=
  ∑' c : ℤ, (((constantLaw) c).toReal : ℂ) *
    allocatedSupportedPointApproximation B U basis hR S q r j i hactive hq hsize P ε M rows
      (fun t => booleanCoefficient (fun _ : Finset α => c) t) z

theorem allocatedSupportedPhysicalPointApproximation_error
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) (P : ℝ)
    (hcP : scalarCubePrimitiveEnvelope Empty A 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P)
    {ε : ℝ} {M : ℕ} [NeZero M] (hM : M = torus * basisAxisScale (basis j) i)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ j.val + 1)
    (hB : positiveModerateSpectrumBlockCount j.val rows.card
      ((layerTailDegree m + 1) * rows.card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    (hε : 0 < ε) (hε1 : ε ≤ 1) (x : G → IntegerScalarCubeBox α S.value) (z : rows → ℤ) :
    ‖(((basisAxisScale (basis j) i : ℝ) ^ rows.card *
        (allocatedSupportedPhysicalGridPMF B U basis hR hσ S q r hcell j i rows x z).toReal : ℝ) : ℂ) -
      allocatedSupportedPhysicalPointApproximation B U basis hR hσ S q r j i hactive hq hsize
        P ε M rows z‖ ≤ ε := by
  unfold allocatedSupportedPhysicalGridPMF allocatedSupportedPhysicalPointApproximation
  rw [allocatedSupportedResidueJetPMF_constant_mixture B U basis hR hσ S q r hcell j i hgrid rows x]
  apply pmf_bind_point_error (constantLaw)
    (fun c => allocatedSupportedResidueJetPMF B U basis hR hσ S q r hcell j i rows
      (fun t => booleanCoefficient (fun _ : Finset α => c) t))
    (fun c => allocatedSupportedPointApproximation B U basis hR S q r j i hactive hq hsize P ε M rows
      (fun t => booleanCoefficient (fun _ : Finset α => c) t) z)
    (pow_nonneg (Nat.cast_nonneg _) _) z
  intro c
  exact allocatedSupportedPointApproximation_error B U basis hR hσ S q r hcell j i hactive hq hsize
    hgrid A hA P hcP hsP hM rows hrows hB hε hε1 _ z

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeFrozenComparison
noncomputable section
namespace OAI

section

namespace Erdos3

open Module RationalFilteredNilmanifold NilpotentLieBCHGroup VectorPolynomial
open scoped TensorProduct NNReal

namespace NativePolynomialOrbitFactors

variable {L σ : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {D : RationalFilteredNilmanifold L s d}
  {g : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group}
  {eta : L →ₗ[ℚ] ℚ} {A : σ → ℝ} {p : ℝ}
  (R : NativePolynomialOrbitFactors D g eta A p)

theorem middle_model_orbit_normalized {e : ℕ}
    (E : RationalFilteredNilmanifold (D.filtration.gradedRefiltrationSubalgebra R.subalgebra) s e)
    (h : E.filtration.realification.PolynomialOrbit (fun _ : σ => 1))
    (hh : ∀ x : σ → ℤ,
      realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
        (hM := D.filtration.lowerCentralSeries_eq_bot)
        (D.filtration.gradedRefiltrationSubalgebra R.subalgebra).incl
        (E.filtration.realification.polynomialOrbitEval (fun _ => 1) x h) =
      D.filtration.adaptedPolynomialRealValueHom (fun _ => 1) (fun i => (x i : ℝ)) R.middle) :
    E.filtration.realification.polynomialOrbitEval (fun _ => 1) 0 h = 1 := by
  apply realificationMap_incl_injective (hnil := D.filtration.lowerCentralSeries_eq_bot)
    (D.filtration.gradedRefiltrationSubalgebra R.subalgebra)
  rw [map_one, hh]
  apply NilpotentLieBCHGroup.ext
  change eval₂ (fun i => ((0 : σ → ℤ) i : ℝ))
    (R.middle.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) = 0
  have he := eval₂_algebraMap (S := ℝ) (0 : σ → ℚ)
    (R.middle.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
  simpa only [Pi.zero_def, Pi.zero_apply, Int.cast_zero, map_zero, eval_zero_eq_coefficient,
    R.middle_zero] using he

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [TopologicalSpace (ℝ ⊗[ℚ] D.filtration.gradedRefiltrationSubalgebra R.subalgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.filtration.gradedRefiltrationSubalgebra R.subalgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.filtration.gradedRefiltrationSubalgebra R.subalgebra)]
  [T2Space (ℝ ⊗[ℚ] D.filtration.gradedRefiltrationSubalgebra R.subalgebra)]

structure FrozenMiddleRealization (a r : D.RealGroup) (b : ℝ) where
  model : RationalFilteredNilmanifold (D.filtration.gradedRefiltrationSubalgebra R.subalgebra)
    s (finrank ℚ (D.filtration.gradedRefiltrationSubalgebra R.subalgebra))
  filtration_eq : model.filtration = D.filtration.gradedRefiltration R.subalgebra
  geometry : model.GeometryComplexityLE b
  inclusion_height : ∀ i j, rationalLogHeight (D.basis.repr (model.basis i : L) j) ≤ b
  orbit : model.filtration.realification.PolynomialOrbit (fun _ : σ => 1)
  normalized : model.filtration.realification.polynomialOrbitEval (fun _ => 1) 0 orbit = 1
  middle_eval : ∀ x : σ → ℤ,
    realificationMap (hnil := model.filtration.lowerCentralSeries_eq_bot)
      (hM := D.filtration.lowerCentralSeries_eq_bot)
      (D.filtration.gradedRefiltrationSubalgebra R.subalgebra).incl
      (model.filtration.realification.polynomialOrbitEval (fun _ => 1) x orbit) =
    D.filtration.adaptedPolynomialRealValueHom (fun _ => 1) (fun i => (x i : ℝ)) R.middle
  spaceMap : model.Space → D.Space
  spaceMap_mk : ∀ x : model.RealGroup, spaceMap (QuotientGroup.mk x) =
    QuotientGroup.mk (a * realificationMap (hnil := model.filtration.lowerCentralSeries_eq_bot)
      (hM := D.filtration.lowerCentralSeries_eq_bot)
      (D.filtration.gradedRefiltrationSubalgebra R.subalgebra).incl x * r)
  lipBound : ℝ≥0
  lip_bound : (lipBound : ℝ) ≤ Real.exp b
  lipschitz : letI := model.metricSpace; letI := D.metricSpace; LipschitzWith lipBound spaceMap

namespace FrozenMiddleRealization

variable {R} {a r : D.RealGroup} {b : ℝ} (M : R.FrozenMiddleRealization a r b)

noncomputable def mono {c : ℝ} (hbc : b ≤ c) : R.FrozenMiddleRealization a r c :=
  { M with
    geometry := M.geometry.mono M.model hbc
    inclusion_height := fun i j => (M.inclusion_height i j).trans hbc
    lip_bound := M.lip_bound.trans (Real.exp_le_exp.mpr hbc) }

theorem spaceMap_eval (x : σ → ℤ) :
    M.spaceMap (QuotientGroup.mk
      (M.model.filtration.realification.polynomialOrbitEval (fun _ => 1) x M.orbit)) =
    QuotientGroup.mk (R.frozenMiddleValue a r x) := by
  rw [M.spaceMap_mk, M.middle_eval]
  rfl

theorem inclusion_mem_top (z : M.model.RealGroup)
    (hz : z ∈ M.model.filtration.realification.subgroup s) :
    realificationLieHom (D.filtration.gradedRefiltrationSubalgebra R.subalgebra).incl z.coord ∈
      D.filtration.realGradedRefiltrationLayer R.subalgebra s := by
  apply (D.filtration.mem_native_refiltration_layer R.subalgebra s z.coord).mp
  have h : z.coord ∈ M.model.filtration.realification.layer s := hz
  simpa only [M.filtration_eq] using h

theorem spaceMap_top_smul (z : M.model.RealGroup)
    (hz : z ∈ M.model.filtration.realification.subgroup s) (x : M.model.Space) :
    M.spaceMap (z • x) =
      realificationMap (hnil := M.model.filtration.lowerCentralSeries_eq_bot)
        (hM := D.filtration.lowerCentralSeries_eq_bot)
        (D.filtration.gradedRefiltrationSubalgebra R.subalgebra).incl z • M.spaceMap x := by
  let φ := realificationMap (hnil := M.model.filtration.lowerCentralSeries_eq_bot)
    (hM := D.filtration.lowerCentralSeries_eq_bot)
    (D.filtration.gradedRefiltrationSubalgebra R.subalgebra).incl
  have hcomm := D.filtration.realification.top_commutes (φ z)
    (D.filtration.realGradedRefiltrationLayer_le R.subalgebra s (M.inclusion_mem_top z hz)) a
  induction x using Quotient.inductionOn with
  | h x =>
    change M.spaceMap (QuotientGroup.mk (z * x)) = φ z • M.spaceMap (QuotientGroup.mk x)
    rw [M.spaceMap_mk, M.spaceMap_mk]
    change (QuotientGroup.mk (a * φ (z * x) * r) : D.Space) =
      QuotientGroup.mk (φ z * (a * φ x * r))
    congr 1
    calc
      a * φ (z * x) * r = (a * φ z) * φ x * r := by simp only [map_mul, mul_assoc]
      _ = (φ z * a) * φ x * r := by rw [← hcomm.eq]
      _ = φ z * (a * φ x * r) := by simp only [mul_assoc]

noncomputable def pullTest (T : D.Niltest (fun _ : σ => 1))
    (hcap : ∀ x, ‖T.observable x‖ ≤ 1) : M.model.Niltest (fun _ : σ => 1) where
  orbit := M.orbit
  observable := T.observable ∘ M.spaceMap
  normBound := 1
  lipBound := T.lipBound * M.lipBound
  norm_le x := hcap _
  lipschitz := by
    let := M.model.metricSpace
    let := D.metricSpace
    exact T.lipschitz.comp M.lipschitz

theorem pullTest_eval (T : D.Niltest (fun _ : σ => 1))
    (hcap : ∀ x, ‖T.observable x‖ ≤ 1) (x : σ → ℤ) :
    (M.pullTest T hcap).eval x = T.observable (QuotientGroup.mk (R.frozenMiddleValue a r x)) :=
  congrArg T.observable (M.spaceMap_eval x)

theorem pullTest_complexity (T : D.Niltest (fun _ : σ => 1))
    (hcap : ∀ x, ‖T.observable x‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) (hb : 0 ≤ b)
    (hT : T.ComplexityLE t) : (M.pullTest T hcap).ComplexityLE (t + b + 4) := by
  have hobs := T.observable_budget hT
  have hlip : (T.lipBound : ℝ) * M.lipBound ≤ Real.exp (t + b) := by
    rw [Real.exp_add]
    exact mul_le_mul (by linarith [T.normBound.coe_nonneg]) M.lip_bound
      M.lipBound.coe_nonneg (Real.exp_pos _).le
  refine ⟨M.geometry.mono M.model (by linarith), ?_⟩
  change Real.log (2 + 1 + ((T.lipBound * M.lipBound : ℝ≥0) : ℝ)) ≤ t + b + 4
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  calc
    _ ≤ 4 * Real.exp (t + b) := by
      simp only [NNReal.coe_mul]
      linarith [Real.one_le_exp (show 0 ≤ t + b by linarith)]
    _ ≤ Real.exp 4 * Real.exp (t + b) := mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (4 : ℝ)]) (Real.exp_nonneg _)
    _ = Real.exp (t + b + 4) := by rw [← Real.exp_add]; congr 1; ring

end FrozenMiddleRealization
end NativePolynomialOrbitFactors

theorem exists_native_frozen_middle_realization (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L σ : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d)
      {g : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group}
      {eta : L →ₗ[ℚ] ℚ} {A : σ → ℝ} {p : ℝ}
      (R : NativePolynomialOrbitFactors D g eta A p)
      [TopologicalSpace (ℝ ⊗[ℚ] D.filtration.gradedRefiltrationSubalgebra R.subalgebra)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.filtration.gradedRefiltrationSubalgebra R.subalgebra)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.filtration.gradedRefiltrationSubalgebra R.subalgebra)]
      [T2Space (ℝ ⊗[ℚ] D.filtration.gradedRefiltrationSubalgebra R.subalgebra)],
      0 ≤ p → D.GeometryComplexityLE p → ∀ m : ℕ, 0 < m → (m : ℝ) ≤ Real.exp p →
      ∀ a r : D.RealGroup, (∀ i, |(D.basis.baseChange ℝ).repr a.coord i| ≤ Real.exp p) →
        (D.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid m →
        Nonempty (R.FrozenMiddleRealization a r ((p + C) ^ C)) := by
  obtain ⟨B, _, hmodel⟩ := exists_native_middle_model
  obtain ⟨K, _, hcover⟩ := exists_uniform_frozen_map s 1
  let X : Polynomial ℕ := Polynomial.X
  let P := X + (X + Polynomial.C B) ^ B + 4
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (P + (P + Polynomial.C K) ^ K)
  refine ⟨C, hC, ?_⟩
  intro L σ _ _ _ _ _ _ d D g eta A p R _ _ _ _ hp hD m hm hmb a r ha hr
  obtain ⟨E, hEF, _hEL, hE, hinc, h, hh⟩ := hmodel D R hp hD
  let t := p + (p + B) ^ B + 4
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hpt : p ≤ t := by dsimp [t]; linarith [pow_nonneg (by positivity : 0 ≤ p + B) B]
  have hEt : (p + B) ^ B ≤ t := by dsimp [t]; linarith
  obtain ⟨Λ, _hΛ, _hchar, _hnormal, _hfinite, _hindex, n, hn, hin, hout, hQ, hfrozen⟩ :=
    hcover E D (D.filtration.gradedRefiltrationSubalgebra R.subalgebra).incl t ht
      (hE.mono E hEt) (hD.mono D hpt) (fun i j => (hinc j i).trans hEt)
      m hm (hmb.trans (Real.exp_le_exp.mpr hpt))
  let Q := E.withLattice Λ n hn hin hout
  have ha' : ∀ i, |(D.basis.baseChange ℝ).repr a.coord i| ≤ Real.exp ((t + 2) ^ 1) :=
    fun i => (ha i).trans (Real.exp_le_exp.mpr (by simp only [pow_one]; linarith))
  obtain ⟨hconj, K', hK', hLip⟩ := hfrozen a r ha' hr
  have hsum : t + (t + K) ^ K ≤ (p + C) ^ C := by
    simpa [P, X, t, Polynomial.eval₂_pow] using hbudget p hp
  have htC : t ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (by positivity)).trans hsum
  have hcost : (t + K) ^ K ≤ (p + C) ^ C := (le_add_of_nonneg_left ht).trans hsum
  exact ⟨{
    model := Q
    filtration_eq := hEF
    geometry := hQ.mono Q hcost
    inclusion_height := fun i j => (hinc i j).trans (hEt.trans htC)
    orbit := h
    normalized := R.middle_model_orbit_normalized E h hh
    middle_eval := hh
    spaceMap := frozenCosetMap Q.realLattice D.realLattice
      (realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
        (hM := D.filtration.lowerCentralSeries_eq_bot)
        (D.filtration.gradedRefiltrationSubalgebra R.subalgebra).incl) a r hconj
    spaceMap_mk := fun _ => rfl
    lipBound := K'
    lip_bound := hK'.trans (Real.exp_le_exp.mpr hcost)
    lipschitz := hLip }⟩

end Erdos3

end

section

namespace Erdos3

open Module RationalFilteredNilmanifold NilpotentLieBCHGroup
open scoped TensorProduct

theorem exists_fixed_model_frozen_comparison (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M : Type} {σ : Type*}
      [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
      {d e : ℕ} (D : RationalFilteredNilmanifold L (s + 1) d)
      (E : RationalFilteredNilmanifold M (s + 1) e) (φ : L →ₗ⁅ℚ⁆ M)
      (g : D.filtration.realification.PolynomialOrbit (fun _ : σ => 1))
      (T : Fin 2 → E.Niltest (fun _ : σ => 1)) {p : ℝ},
      0 ≤ p → D.GeometryComplexityLE p → (∀ j, (T j).ComplexityLE p) →
      (∀ j x, ‖(T j).observable x‖ ≤ 1) →
      (∀ i j, rationalLogHeight (E.basis.repr (φ (D.basis j)) i) ≤ p) →
      ∀ m : ℕ, 0 < m → (m : ℝ) ≤ Real.exp p →
      ∀ a r : Fin 2 → E.RealGroup,
        (∀ j i, |(E.basis.baseChange ℝ).repr (a j).coord i| ≤ Real.exp p) →
        (∀ j, (E.basis.baseChange ℝ).equivFun (r j).coord ∈ realDenominatorGrid m) →
        (∀ z ∈ D.filtration.realification.subgroup (s + 1), ∀ x : D.RealGroup,
          (T 0).observable (QuotientGroup.mk (a 0 * realificationMap
            (hnil := D.filtration.lowerCentralSeries_eq_bot)
            (hM := E.filtration.lowerCentralSeries_eq_bot) φ (z * x) * r 0)) *
          star ((T 1).observable (QuotientGroup.mk (a 1 * realificationMap
            (hnil := D.filtration.lowerCentralSeries_eq_bot)
            (hM := E.filtration.lowerCentralSeries_eq_bot) φ (z * x) * r 1))) =
          (T 0).observable (QuotientGroup.mk (a 0 * realificationMap
            (hnil := D.filtration.lowerCentralSeries_eq_bot)
            (hM := E.filtration.lowerCentralSeries_eq_bot) φ x * r 0)) *
          star ((T 1).observable (QuotientGroup.mk (a 1 * realificationMap
            (hnil := D.filtration.lowerCentralSeries_eq_bot)
            (hM := E.filtration.lowerCentralSeries_eq_bot) φ x * r 1)))) →
        Nonempty (NativeIntegerExpansion (fun _ : σ => 1) s ((p + C) ^ C)
          (fun x => (T 0).observable (QuotientGroup.mk (a 0 * realificationMap
            (hnil := D.filtration.lowerCentralSeries_eq_bot)
            (hM := E.filtration.lowerCentralSeries_eq_bot) φ
            (D.filtration.realification.polynomialOrbitEval (fun _ => 1) x g) * r 0)) *
          star ((T 1).observable (QuotientGroup.mk (a 1 * realificationMap
            (hnil := D.filtration.lowerCentralSeries_eq_bot)
            (hM := E.filtration.lowerCentralSeries_eq_bot) φ
            (D.filtration.realification.polynomialOrbitEval (fun _ => 1) x g) * r 1))))) := by
  obtain ⟨K, _, hcover⟩ := exists_uniform_frozen_map (s + 1) 1
  obtain ⟨J, _, hdesc⟩ := exists_topInvariant_integer_expansion s
  let X : Polynomial ℕ := Polynomial.X
  let P := X + (X + Polynomial.C K) ^ K + 9
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((P + Polynomial.C J) ^ J)
  refine ⟨C, hC, ?_⟩
  intro L M σ _ _ _ _ _ _ _ _ _ _ _ _ d e D E φ g T p hp hD hT hcap hφ m hm hmb a r ha hr hinv
  obtain ⟨Λ, _hΛ, _hchar, _hnormal, _hfinite, _hindex, n, hn, hin, hout, hF, hmaps⟩ :=
    hcover D E φ p hp hD (hT 0).1 hφ m hm hmb
  let F := D.withLattice Λ n hn hin hout
  let u := (p + K) ^ K
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hmaps' (j : Fin 2) := hmaps (a j) (r j)
    (fun i => (ha j i).trans (Real.exp_le_exp.mpr (by simp only [pow_one]; linarith))) (hr j)
  choose hconj lip hlip hLip using hmaps'
  let S (j : Fin 2) : F.Niltest (fun _ : σ => 1) :=
    F.frozenComplexNiltest E φ (a j) (r j) (hconj j)
      ((T j).withUnitBound (hcap j)) g (lip j) (hLip j)
  have hSc (j : Fin 2) : (S j).ComplexityLE (p + u + 5) := by
    simpa only [show p + 1 + u + 4 = p + u + 5 by ring] using
      F.frozenComplexNiltest_complexity E φ (a j) (r j) (hconj j)
        ((T j).withUnitBound (hcap j)) g (lip j) (hLip j)
        (by linarith : 0 ≤ p + 1) hu hF
        ((T j).withUnitBound_complexity (hcap j) (hT j)) (hlip j)
  have hSn (j : Fin 2) (x : F.Space) : ‖(S j).observable x‖ ≤ 1 := (S j).norm_le x
  let U := (S 0).unitComparison (S 1) (hSn 0) (hSn 1)
  have hUc : U.ComplexityLE (p + u + 9) := by
    simpa only [show p + u + 5 + 4 = p + u + 9 by ring] using
      (S 0).unitComparison_complexity (S 1) (hSn 0) (hSn 1) (hSc 0) (hSc 1)
  have hUi (z : F.RealGroup) (hz : z ∈ F.filtration.realification.subgroup (s + 1))
      (x : F.Space) : U.observable (z • x) = U.observable x := by
    induction x using Quotient.inductionOn with
    | h x => exact hinv z hz x
  obtain ⟨V⟩ := hdesc F U (by positivity : 0 ≤ p + u + 9) hUc hUi
  have hcost : (p + u + 9 + J) ^ J ≤ (p + C) ^ C := by
    simpa [X, P, u, Polynomial.eval₂_pow] using hbudget p hp
  have heval : U.eval = (fun x => (T 0).observable (QuotientGroup.mk (a 0 * realificationMap
      (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := E.filtration.lowerCentralSeries_eq_bot) φ
      (D.filtration.realification.polynomialOrbitEval (fun _ => 1) x g) * r 0)) *
    star ((T 1).observable (QuotientGroup.mk (a 1 * realificationMap
      (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := E.filtration.lowerCentralSeries_eq_bot) φ
      (D.filtration.realification.polynomialOrbitEval (fun _ => 1) x g) * r 1)))) := rfl
  exact ⟨heval ▸ V.mono hcost⟩

theorem RationalFilteredNilmanifold.frozen_refiltered_group_action
    {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d e : ℕ}
    (D : RationalFilteredNilmanifold L s d)
    (U : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (E : RationalFilteredNilmanifold (D.filtration.gradedRefiltrationSubalgebra U) s e)
    (hEF : E.filtration = D.filtration.gradedRefiltration U)
    (a r : D.RealGroup) (z : E.RealGroup)
    (hz : z ∈ E.filtration.realification.subgroup s) (x : E.RealGroup) :
    a * realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
      (hM := D.filtration.lowerCentralSeries_eq_bot)
      (D.filtration.gradedRefiltrationSubalgebra U).incl (z * x) * r =
    realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
      (hM := D.filtration.lowerCentralSeries_eq_bot)
      (D.filtration.gradedRefiltrationSubalgebra U).incl z *
      (a * realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
        (hM := D.filtration.lowerCentralSeries_eq_bot)
        (D.filtration.gradedRefiltrationSubalgebra U).incl x * r) := by
  let φ := realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
    (hM := D.filtration.lowerCentralSeries_eq_bot) (D.filtration.gradedRefiltrationSubalgebra U).incl
  have hz' : (φ z).coord ∈ D.filtration.realGradedRefiltrationLayer U s := by
    apply (D.filtration.mem_native_refiltration_layer U s z.coord).mp
    have h : z.coord ∈ E.filtration.realification.layer s := hz
    simpa only [hEF] using h
  have hcomm := D.filtration.realification.top_commutes (φ z)
    (D.filtration.realGradedRefiltrationLayer_le U s hz') a
  change a * φ (z * x) * r = φ z * (a * φ x * r)
  calc
    a * φ (z * x) * r = (a * φ z) * φ x * r := by simp only [map_mul, mul_assoc]
    _ = (φ z * a) * φ x * r := by rw [← hcomm.eq]
    _ = φ z * (a * φ x * r) := by simp only [mul_assoc]

theorem exists_native_frozen_comparison (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type} {σ : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L (s + 1) d)
      {g : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group}
      {eta : L →ₗ[ℚ] ℚ} {A : σ → ℝ} {p : ℝ}
      (R : NativePolynomialOrbitFactors D g eta A p)
      (T : Fin 2 → D.Niltest (fun _ : σ => 1)),
      0 ≤ p → (∀ j, (T j).ComplexityLE p) →
      (∀ j x, ‖(T j).observable x‖ ≤ 1) →
      (∀ z : D.RealGroup,
        z.coord ∈ D.filtration.realGradedRefiltrationLayer R.subalgebra (s + 1) →
        ∀ x y : D.Space,
          (T 0).observable (z • x) * star ((T 1).observable (z • y)) =
            (T 0).observable x * star ((T 1).observable y)) →
      ∀ m : ℕ, 0 < m → (m : ℝ) ≤ Real.exp p →
      ∀ a r : Fin 2 → D.RealGroup,
        (∀ j i, |(D.basis.baseChange ℝ).repr (a j).coord i| ≤ Real.exp p) →
        (∀ j, (D.basis.baseChange ℝ).equivFun (r j).coord ∈ realDenominatorGrid m) →
        Nonempty (NativeIntegerExpansion (fun _ : σ => 1) s ((p + C) ^ C)
          (fun x => (T 0).observable (QuotientGroup.mk (R.frozenMiddleValue (a 0) (r 0) x)) *
            star ((T 1).observable (QuotientGroup.mk (R.frozenMiddleValue (a 1) (r 1) x))))) := by
  obtain ⟨B, _, hmodel⟩ := exists_native_middle_model
  obtain ⟨K, _, hcompare⟩ := exists_fixed_model_frozen_comparison s
  let X : Polynomial ℕ := Polynomial.X
  let P := X + (X + Polynomial.C B) ^ B + 4
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((P + Polynomial.C K) ^ K)
  refine ⟨C, hC, ?_⟩
  intro L σ _ _ _ _ _ _ d D g eta A p R T hp hT hcap hpair m hm hmb a r ha hr
  obtain ⟨E, hEF, _hEL, hE, hinc, orbit, horbit⟩ := hmodel D R hp (hT 0).1
  let := moduleTopology ℝ (ℝ ⊗[ℚ] D.filtration.gradedRefiltrationSubalgebra R.subalgebra)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ]
      D.filtration.gradedRefiltrationSubalgebra R.subalgebra) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 E.basis
  let t := p + (p + B) ^ B + 4
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hpt : p ≤ t := by dsimp [t]; linarith [pow_nonneg (by positivity : 0 ≤ p + B) B]
  have hEt : (p + B) ^ B ≤ t := by dsimp [t]; linarith
  let φ := realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
    (hM := D.filtration.lowerCentralSeries_eq_bot)
    (D.filtration.gradedRefiltrationSubalgebra R.subalgebra).incl
  have hinv (z : E.RealGroup) (hz : z ∈ E.filtration.realification.subgroup (s + 1))
      (x : E.RealGroup) :
      (T 0).observable (QuotientGroup.mk (a 0 * φ (z * x) * r 0)) *
        star ((T 1).observable (QuotientGroup.mk (a 1 * φ (z * x) * r 1))) =
      (T 0).observable (QuotientGroup.mk (a 0 * φ x * r 0)) *
        star ((T 1).observable (QuotientGroup.mk (a 1 * φ x * r 1))) := by
    have htop : (φ z).coord ∈ D.filtration.realGradedRefiltrationLayer R.subalgebra (s + 1) := by
      apply (D.filtration.mem_native_refiltration_layer R.subalgebra (s + 1) z.coord).mp
      have h : z.coord ∈ E.filtration.realification.layer (s + 1) := hz
      simpa only [hEF] using h
    rw [D.frozen_refiltered_group_action R.subalgebra E hEF (a 0) (r 0) z hz x,
      D.frozen_refiltered_group_action R.subalgebra E hEF (a 1) (r 1) z hz x]
    exact hpair (φ z) htop (QuotientGroup.mk (a 0 * φ x * r 0))
      (QuotientGroup.mk (a 1 * φ x * r 1))
  obtain ⟨V⟩ := hcompare E D (D.filtration.gradedRefiltrationSubalgebra R.subalgebra).incl
    orbit T ht (hE.mono E hEt) (fun j => (hT j).mono hpt) hcap
    (fun i j => (hinc j i).trans hEt) m hm (hmb.trans (Real.exp_le_exp.mpr hpt))
    a r (fun j i => (ha j i).trans (Real.exp_le_exp.mpr hpt)) hr hinv
  have hcost : (t + K) ^ K ≤ (p + C) ^ C := by
    simpa [X, P, t, Polynomial.eval₂_pow] using hbudget p hp
  have heval : (fun x => (T 0).observable (QuotientGroup.mk
      (a 0 * φ (E.filtration.realification.polynomialOrbitEval (fun _ => 1) x orbit) * r 0)) *
      star ((T 1).observable (QuotientGroup.mk
        (a 1 * φ (E.filtration.realification.polynomialOrbitEval (fun _ => 1) x orbit) * r 1)))) =
    (fun x => (T 0).observable (QuotientGroup.mk (R.frozenMiddleValue (a 0) (r 0) x)) *
      star ((T 1).observable (QuotientGroup.mk (R.frozenMiddleValue (a 1) (r 1) x)))) := by
    funext x
    dsimp only [φ]
    simp only [horbit]
    rfl
  exact ⟨heval ▸ V.mono hcost⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.PhysicalSpatialResidueSupport
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem residueSiteIndicator_affine {m : ℕ} [NeZero m] (q : ℕ) (hq : 0 < q)
    (offset : ℤ) (a : ZMod m) (z : ℤ) :
    residueSiteIndicator (m := q * m)
        ((offset + (q : ℤ) * (a.val : ℤ) : ℤ) : ZMod (q * m))
        (offset + (q : ℤ) * z) = residueSiteIndicator a z := by
  have hqz : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have hval : ((a.val : ℤ) : ZMod m) = a := by simp
  have heq :
      ((offset + (q : ℤ) * z : ℤ) : ZMod (q * m)) =
        ((offset + (q : ℤ) * (a.val : ℤ) : ℤ) : ZMod (q * m)) ↔
      (z : ZMod m) = a := by
    calc
      _ ↔ ((q * m : ℕ) : ℤ) ∣
          (offset + (q : ℤ) * (a.val : ℤ)) - (offset + (q : ℤ) * z) :=
        ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _
      _ ↔ (m : ℤ) ∣ (a.val : ℤ) - z := by
        rw [Nat.cast_mul, show
          (offset + (q : ℤ) * (a.val : ℤ)) - (offset + (q : ℤ) * z) =
            (q : ℤ) * ((a.val : ℤ) - z) by ring, mul_dvd_mul_iff_left hqz]
      _ ↔ (z : ZMod m) = ((a.val : ℤ) : ZMod m) :=
        (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).symm
      _ ↔ (z : ZMod m) = a := by rw [hval]
  unfold residueSiteIndicator
  simp only [heq]

noncomputable def affineResidueIntervalSiteWeight (b r H : ℝ) (q : ℕ)
    (offset : ℤ) {m : ℕ} (a : ZMod m) (k : Fin (intervalSiteCount b r)) (u : ℤ) : ℝ :=
  residueSiteIndicator (m := q * m)
      ((offset + (q : ℤ) * (a.val : ℤ) : ℤ) : ZMod (q * m)) u *
    intervalSiteWeight b r k (((u : ℝ) - offset) / ((q : ℝ) * H))

theorem affineResidueIntervalSiteWeight_range (b H : ℝ) {r : ℝ} (hr : 0 < r)
    (q : ℕ) (offset : ℤ) {m : ℕ} (a : ZMod m)
    (k : Fin (intervalSiteCount b r)) (u : ℤ) :
    0 ≤ affineResidueIntervalSiteWeight b r H q offset a k u ∧
      affineResidueIntervalSiteWeight b r H q offset a k u ≤ 1 := by
  have ha := residueSiteIndicator_range
    (m := q * m) ((offset + (q : ℤ) * (a.val : ℤ) : ℤ) : ZMod (q * m)) u
  have hk := intervalSiteWeight_range b hr k (((u : ℝ) - offset) / ((q : ℝ) * H))
  exact ⟨mul_nonneg ha.1 hk.1,
    (mul_le_mul ha.2 hk.2 hk.1 zero_le_one).trans_eq (one_mul 1)⟩

theorem affineResidueIntervalSiteWeight_pullback (b r H : ℝ) (q : ℕ) (hq : 0 < q)
    (offset : ℤ) {m : ℕ} [NeZero m] (a : ZMod m)
    (k : Fin (intervalSiteCount b r)) (z : ℤ) :
    affineResidueIntervalSiteWeight b r H q offset a k (offset + (q : ℤ) * z) =
      residueIntervalSiteWeight b r H a k z := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold affineResidueIntervalSiteWeight residueIntervalSiteWeight
  rw [residueSiteIndicator_affine q hq]
  congr 2
  push_cast
  rw [add_sub_cancel_left, mul_div_mul_left _ _ hqR]

noncomputable def affineVectorResidueSiteWeight {X : Type*} [Fintype X]
    (b r : ℝ) (H : X → ℝ) (q : X → ℕ) (offset : X → ℤ)
    {m : ℕ} (a : X → ZMod m) (k : X → Fin (intervalSiteCount b r)) (u : X → ℤ) : ℂ :=
  ∏ x, (affineResidueIntervalSiteWeight b r (H x) (q x) (offset x) (a x) (k x) (u x) : ℂ)

theorem affineVectorResidueSiteWeight_bound {X : Type*} [Fintype X]
    (b : ℝ) {r : ℝ} (hr : 0 < r) (H : X → ℝ) (q : X → ℕ) (offset : X → ℤ)
    {m : ℕ} (a : X → ZMod m) (k : X → Fin (intervalSiteCount b r)) (u : X → ℤ) :
    ‖affineVectorResidueSiteWeight b r H q offset a k u‖ ≤ 1 := by
  rw [affineVectorResidueSiteWeight, norm_prod]
  apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro x _
  have h := affineResidueIntervalSiteWeight_range b (H x) hr (q x) (offset x) (a x) (k x) (u x)
  simpa only [Complex.norm_real, Real.norm_of_nonneg h.1] using h.2

theorem affineVectorResidueSiteWeight_pullback {X : Type*} [Fintype X]
    (b r : ℝ) (H : X → ℝ) (q : X → ℕ) (hq : ∀ x, 0 < q x) (offset : X → ℤ)
    {m : ℕ} [NeZero m] (a : X → ZMod m) (k : X → Fin (intervalSiteCount b r))
    (z : X → ℤ) :
    affineVectorResidueSiteWeight b r H q offset a k (fun x => offset x + (q x : ℤ) * z x) =
      vectorResidueSiteWeight b r H a k z := by
  unfold affineVectorResidueSiteWeight vectorResidueSiteWeight
  apply Finset.prod_congr rfl
  intro x _
  rw [affineResidueIntervalSiteWeight_pullback b r (H x) (q x) (hq x)]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

theorem affineVectorResidueSiteWeight_factorization {X : Type*} [Fintype X]
    (b r : ℝ) (H : X → ℝ) (q : X → ℕ) (offset : X → ℤ)
    {m : ℕ} (a : X → ZMod m) (k : X → Fin (intervalSiteCount b r)) (u : X → ℤ) :
    affineVectorResidueSiteWeight b r H q offset a k u =
      (∏ x, (residueSiteIndicator (m := q x * m)
        ((offset x + (q x : ℤ) * ((a x).val : ℤ) : ℤ) : ZMod (q x * m)) (u x) : ℂ)) *
      vectorIntervalSiteWeight b r k (fun x => ((u x : ℝ) - offset x) / ((q x : ℝ) * H x)) := by
  simp only [affineVectorResidueSiteWeight, affineResidueIntervalSiteWeight,
    vectorIntervalSiteWeight, Complex.ofReal_mul, Finset.prod_mul_distrib]

theorem vectorIntervalSiteWeight_affine_lipschitz {X : Type*} [Fintype X]
    (b : ℝ) {r : ℝ≥0} (hr : 0 < r) (k : X → Fin (intervalSiteCount b r))
    (slope shift : X → ℝ) {L : ℝ≥0} (hslope : ∀ x, |slope x| ≤ L) :
    LipschitzWith ((Fintype.card X * ((2 * intervalSiteCount b r + 1) / r)) * L)
      (fun y : X → ℝ => vectorIntervalSiteWeight b r k (fun x => slope x * y x + shift x)) := by
  have haffine : LipschitzWith L (fun y : X → ℝ => fun x => slope x * y x + shift x) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    apply (dist_pi_le_iff (mul_nonneg L.coe_nonneg dist_nonneg)).mpr
    intro x
    calc
      dist (slope x * y x + shift x) (slope x * z x + shift x) =
          |slope x| * dist (y x) (z x) := by
        simp only [Real.dist_eq]
        rw [show slope x * y x + shift x - (slope x * z x + shift x) =
          slope x * (y x - z x) by ring, abs_mul]
      _ ≤ (L : ℝ) * dist y z :=
        mul_le_mul (hslope x) (dist_le_pi_dist y z x) dist_nonneg L.coe_nonneg
  exact (vectorIntervalSiteWeight_lipschitz b hr k).comp haffine

theorem affineVectorInterval_normalized_lipschitz {X : Type*} [Fintype X]
    (b : ℝ) {r : ℝ≥0} (hr : 0 < r) (k : X → Fin (intervalSiteCount b r))
    (H N : X → ℝ) (q : X → ℕ) (offset : X → ℤ)
    {L : ℝ≥0} (hscale : ∀ x, |N x / ((q x : ℝ) * H x)| ≤ L) :
    LipschitzWith ((Fintype.card X * ((2 * intervalSiteCount b r + 1) / r)) * L)
      (fun y : X → ℝ => vectorIntervalSiteWeight b r k
        (fun x => (N x * y x - offset x) / ((q x : ℝ) * H x))) := by
  have h := vectorIntervalSiteWeight_affine_lipschitz b hr k
    (fun x => N x / ((q x : ℝ) * H x))
    (fun x => -(offset x : ℝ) / ((q x : ℝ) * H x)) hscale
  convert h using 1
  funext y
  congr 1
  funext x
  ring

end Erdos3

end

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators

theorem physicalCubeVertexValue_residueReconstruction {K X α : Type*} [Fintype K]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (residue : Option K × X → ℤ) (q : X → ℕ)
    (v : X → (Unit ⊕ α) → ℤ) (s : Finset α) (x : X) :
    physicalCubeVertexValue (physicalResidueReconstruction root D base residue q v) s x =
      physicalCubeVertexValue (physicalCubeRootDifferences root D base residue) s x +
        (q x : ℤ) * physicalCubeVertexValue v s x := by
  simp only [physicalCubeVertexValue, physicalResidueReconstruction,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

noncomputable def physicalResidueStarFactor {K X α : Type*} [Fintype K] [Fintype X]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (residue : Option K × X → ℤ) (q : X → ℕ) (b r : ℝ) (H : X → ℝ)
    {m : ℕ} (t : X → SpatialSiteLabel α m b r) (i : Unit ⊕ α) (u : X → ℤ) : ℂ :=
  affineVectorResidueSiteWeight b r H q
    (physicalCubeVertexValue (physicalCubeRootDifferences root D base residue) (spatialStarVertex i))
    (fun x => (t x).1 i) (fun x => (t x).2 i) u

noncomputable def physicalResidueSpatialSiteFactor {K X α : Type*}
    [Fintype K] [Fintype X] [Fintype α]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (residue : Option K × X → ℤ) (q : X → ℕ) (b r : ℝ) (H : X → ℝ)
    {m : ℕ} (t : X → SpatialSiteLabel α m b r) (s : Finset α) (u : X → ℤ) : ℂ :=
  starVertexSiteFactor (physicalResidueStarFactor root D base residue q b r H t) s u

theorem physicalResidueSpatialSiteFactor_bound {K X α : Type*}
    [Fintype K] [Fintype X] [Fintype α]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (residue : Option K × X → ℤ) (q : X → ℕ) (b : ℝ) {r : ℝ} (hr : 0 < r)
    (H : X → ℝ) {m : ℕ} (t : X → SpatialSiteLabel α m b r)
    (s : Finset α) (u : X → ℤ) :
    ‖physicalResidueSpatialSiteFactor root D base residue q b r H t s u‖ ≤ 1 := by
  apply starVertexSiteFactor_bound
  intro i y
  exact affineVectorResidueSiteWeight_bound b hr H q _ _ _ y

theorem physicalResidueStarFactor_pullback {K X α : Type*} [Fintype K] [Fintype X]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (residue : Option K × X → ℤ) (q : X → ℕ) (hq : ∀ x, 0 < q x)
    (b r : ℝ) (H : X → ℝ) {m : ℕ} [NeZero m]
    (t : X → SpatialSiteLabel α m b r) (i : Unit ⊕ α)
    (v : X → (Unit ⊕ α) → ℤ) :
    physicalResidueStarFactor root D base residue q b r H t i
        (physicalCubeVertexValue (physicalResidueReconstruction root D base residue q v)
          (spatialStarVertex i)) =
      vectorResidueSiteWeight b r H (fun x => (t x).1 i) (fun x => (t x).2 i)
        (fun x => spatialStar (v x) i) := by
  unfold physicalResidueStarFactor
  have hvertex :
      physicalCubeVertexValue (physicalResidueReconstruction root D base residue q v)
          (spatialStarVertex i) =
        fun x => physicalCubeVertexValue (physicalCubeRootDifferences root D base residue)
          (spatialStarVertex i) x + (q x : ℤ) * spatialStar (v x) i := by
    funext x
    rw [physicalCubeVertexValue_residueReconstruction, physicalCubeVertexValue_star v i]
  rw [hvertex]
  exact affineVectorResidueSiteWeight_pullback b r H q hq _ _ _ _

theorem physicalResidueSpatialSiteFactor_prod {K X α : Type*}
    [Fintype K] [Fintype X] [Fintype α]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (residue : Option K × X → ℤ) (q : X → ℕ) (hq : ∀ x, 0 < q x)
    (b r : ℝ) (H : X → ℝ) {m : ℕ} [NeZero m]
    (t : X → SpatialSiteLabel α m b r) (v : X → (Unit ⊕ α) → ℤ) :
    (∏ s, physicalResidueSpatialSiteFactor root D base residue q b r H t s
      (physicalCubeVertexValue (physicalResidueReconstruction root D base residue q v) s)) =
      ∏ i, vectorResidueSiteWeight b r H (fun x => (t x).1 i) (fun x => (t x).2 i)
        (fun x => spatialStar (v x) i) := by
  unfold physicalResidueSpatialSiteFactor
  rw [starVertexSiteFactor_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact physicalResidueStarFactor_pullback root D base residue q hq b r H t i v

theorem physicalResidue_spatialSiteExpansion {K X J : Type*} {dim : ℕ}
    [Fintype K] [Fintype X] [DecidableEq X] [Fintype J]
    (root : K → ℤ) (D : Matrix (Fin dim) K ℤ) (base : X → ℤ)
    (residue : Option K × X → ℤ) (q : X → ℕ) (hq : ∀ x, 0 < q x)
    (A : Matrix (Unit ⊕ Fin dim) (Unit ⊕ Fin dim) ℤ)
    (B : X → Matrix (Unit ⊕ Fin dim) J ℤ) (m : ℕ) [NeZero m]
    (f : X → ((Unit ⊕ Fin dim) → ℝ) → ℝ) (H : X → ℝ) (b r : ℝ)
    (v : X → (Unit ⊕ Fin dim) → ℤ)
    (test : Finset (Fin dim) → (X → ℝ) → ℂ) :
    (∏ x, spatialSiteApprox A (B x) m (f x) (H x) b r (v x)) *
        physicalCubeSiteTest test (physicalResidueReconstruction root D base residue q v) =
      ∑ t : X → SpatialSiteLabel (Fin dim) m b r,
        (∏ x, spatialSiteCoefficient A (B x) m (f x) b r (t x)) *
          ∏ s, test s (fun x =>
            (physicalCubeVertexValue (physicalResidueReconstruction root D base residue q v) s x : ℝ)) *
              physicalResidueSpatialSiteFactor root D base residue q b r H t s
                (physicalCubeVertexValue (physicalResidueReconstruction root D base residue q v) s) := by
  rw [vectorSpatialSiteExpansion, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  rw [mul_assoc, Finset.prod_mul_distrib,
    physicalResidueSpatialSiteFactor_prod root D base residue q hq]
  congr 1
  exact mul_comm _ _

theorem exists_physicalResidue_spatialSiteExpansion {K X J : Type*} {dim : ℕ}
    [Fintype K] [Fintype X] [DecidableEq X] [Fintype J]
    (root : K → ℤ) (D : Matrix (Fin dim) K ℤ) (base : X → ℤ)
    (residue : Option K × X → ℤ) (q : X → ℕ) (hq : ∀ x, 0 < q x)
    (A : Matrix (Unit ⊕ Fin dim) (Unit ⊕ Fin dim) ℤ)
    (B : X → Matrix (Unit ⊕ Fin dim) J ℤ) (m : ℕ) [NeZero m]
    (f : X → ((Unit ⊕ Fin dim) → ℝ) → ℝ) (H : X → ℝ) (b : ℝ) {r : ℝ} (hr : 0 < r)
    {G C : ℝ} (hindex : ∀ x, ((pivotFullImage A (B x)).toAddSubgroup.index : ℝ) ≤ G)
    (hf : ∀ x y, |f x y| ≤ C) :
    ∃ coefficient : (X → SpatialSiteLabel (Fin dim) m b r) → ℂ,
    ∃ twist : (X → SpatialSiteLabel (Fin dim) m b r) → Finset (Fin dim) → (X → ℤ) → ℂ,
      (∑ t, ‖coefficient t‖) ≤
        ((m : ℝ)^Fintype.card (Unit ⊕ Fin dim) *
          (intervalSiteCount b r : ℝ)^Fintype.card (Unit ⊕ Fin dim) * (G * C))^Fintype.card X ∧
      (∀ t s u, ‖twist t s u‖ ≤ 1) ∧
      ∀ (v : X → (Unit ⊕ Fin dim) → ℤ) (test : Finset (Fin dim) → (X → ℝ) → ℂ),
        (∏ x, spatialSiteApprox A (B x) m (f x) (H x) b r (v x)) *
            physicalCubeSiteTest test (physicalResidueReconstruction root D base residue q v) =
          ∑ t, coefficient t * ∏ s,
            test s (fun x =>
              (physicalCubeVertexValue (physicalResidueReconstruction root D base residue q v) s x : ℝ)) *
            twist t s (physicalCubeVertexValue (physicalResidueReconstruction root D base residue q v) s) := by
  refine ⟨fun t => ∏ x, spatialSiteCoefficient A (B x) m (f x) b r (t x),
    physicalResidueSpatialSiteFactor root D base residue q b r H, ?_, ?_, ?_⟩
  · exact vectorSpatialSiteCoefficient_sum_bound A B m f b r hindex hf
  · intro t s u
    exact physicalResidueSpatialSiteFactor_bound root D base residue q b hr H t s u
  · intro v test
    exact physicalResidue_spatialSiteExpansion root D base residue q hq A B m f H b r v test

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators NNReal

theorem exists_physicalResidue_coarseSiteExpansion {K X J : Type*} {dim : ℕ}
    [Fintype K] [Fintype X] [DecidableEq X] [Fintype J]
    (root : K → ℤ) (D : Matrix (Fin dim) K ℤ) (base : X → ℤ)
    (residue : Option K × X → ℤ) (q : X → ℕ) (hq : ∀ x, 0 < q x)
    (A : Matrix (Unit ⊕ Fin dim) (Unit ⊕ Fin dim) ℤ)
    (B : X → Matrix (Unit ⊕ Fin dim) J ℤ) (m : ℕ) [NeZero m]
    (hp : ∀ x, integerScalarLattice (Unit ⊕ Fin dim) (m : ℤ) ≤ pivotFullImage A (B x))
    (f : X → ((Unit ⊕ Fin dim) → ℝ) → ℝ) {Lip : ℝ≥0}
    (hf : ∀ x, LipschitzWith Lip (f x))
    (H : X → ℝ) {G C b coarse : ℝ} (hG : 0 ≤ G) (hC : 0 ≤ C)
    (hindex : ∀ x, ((pivotFullImage A (B x)).toAddSubgroup.index : ℝ) ≤ G)
    (hcap : ∀ x y, |f x y| ≤ C) (hb : 0 < b) (hcoarse : 0 < coarse) :
    ∃ coefficient : (X → SpatialSiteLabel (Fin dim) m b coarse) → ℂ,
    ∃ twist : (X → SpatialSiteLabel (Fin dim) m b coarse) → Finset (Fin dim) → (X → ℤ) → ℂ,
      (∑ t, ‖coefficient t‖) ≤
        ((m : ℝ)^Fintype.card (Unit ⊕ Fin dim) *
          (intervalSiteCount b coarse : ℝ)^Fintype.card (Unit ⊕ Fin dim) * (G * C))^Fintype.card X ∧
      (∀ t s u, ‖twist t s u‖ ≤ 1) ∧
      ∀ (fine : ℝ), 0 < fine → fine ≤ coarse →
      ∀ (v : X → (Unit ⊕ Fin dim) → ℤ),
        (∀ x i, |((spatialStar (v x) i : ℤ) : ℝ) / H x| ≤ b) →
      ∀ (test : Finset (Fin dim) → (X → ℝ) → ℂ), (∀ s u, ‖test s u‖ ≤ 1) →
        ‖(∏ x, spatialSiteApprox A (B x) m (f x) (H x) b fine (v x)) *
            physicalCubeSiteTest test (physicalResidueReconstruction root D base residue q v) -
          ∑ t, coefficient t * ∏ s,
            test s (fun x =>
              (physicalCubeVertexValue (physicalResidueReconstruction root D base residue q v) s x : ℝ)) *
            twist t s (physicalCubeVertexValue (physicalResidueReconstruction root D base residue q v) s)‖ ≤
          Fintype.card X * (8 * G * Lip * coarse) * (1 + G * C)^Fintype.card X := by
  obtain ⟨coefficient, twist, hcoeff, htwist, hexact⟩ :=
    exists_physicalResidue_spatialSiteExpansion root D base residue q hq A B m f H b hcoarse hindex hcap
  refine ⟨coefficient, twist, hcoeff, htwist, ?_⟩
  intro fine hfine hle v hv test htest
  rw [← hexact v test, ← sub_mul, norm_mul]
  have herror := vectorSpatialSiteApprox_remesh A B m hp f hf H hG hC hindex hcap hb
    hfine hcoarse v hv
  have htest' := physicalCubeSiteTest_norm_le test htest
    (physicalResidueReconstruction root D base residue q v)
  calc
    _ ≤ Fintype.card X * (4 * G * Lip * (fine + coarse)) * (1 + G * C)^Fintype.card X :=
      (mul_le_mul herror htest' (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
    _ ≤ Fintype.card X * (4 * G * Lip * (coarse + coarse)) * (1 + G * C)^Fintype.card X := by
      gcongr
    _ = _ := by ring

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators Classical

def physicalResidueQuotient {K X α : Type*} [Fintype K]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (r : Option K × X → ℤ) (q : X → ℕ) (u : X → (Unit ⊕ α) → ℤ) :
    X → (Unit ⊕ α) → ℤ :=
  fun x i => (u x i - physicalCubeRootDifferences root D base r x i) / (q x : ℤ)

theorem physicalResidueQuotient_reconstruction {K X α : Type*} [Fintype K]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (r : Option K × X → ℤ) (q : X → ℕ) (hq : ∀ x, 0 < q x)
    (v : X → (Unit ⊕ α) → ℤ) :
    physicalResidueQuotient root D base r q
      (physicalResidueReconstruction root D base r q v) = v := by
  funext x i
  have hn : (q x : ℤ) ≠ 0 := by exact_mod_cast (hq x).ne'
  simp only [physicalResidueQuotient, physicalResidueReconstruction,
    add_sub_cancel_left, Int.mul_ediv_cancel_left _ hn]

theorem physicalResidueReconstruction_quotient {K X α : Type*} [Fintype K]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (r : Option K × X → ℤ) (q : X → ℕ) (u : X → (Unit ⊕ α) → ℤ)
    (hu : ∀ x i, (u x i : ZMod (q x)) =
      (physicalCubeRootDifferences root D base r x i : ZMod (q x))) :
    physicalResidueReconstruction root D base r q
      (physicalResidueQuotient root D base r q u) = u := by
  funext x i
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub
    (physicalCubeRootDifferences root D base r x i) (u x i) (q x)).mp (hu x i).symm
  simp only [physicalResidueReconstruction, physicalResidueQuotient,
    Int.mul_ediv_cancel' hd, add_sub_cancel]

theorem physicalResidueReconstruction_mem_range_iff {K X α : Type*} [Fintype K]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (r : Option K × X → ℤ) (q : X → ℕ) (u : X → (Unit ⊕ α) → ℤ) :
    u ∈ Set.range (physicalResidueReconstruction root D base r q) ↔
      ∀ x i, (u x i : ZMod (q x)) =
        (physicalCubeRootDifferences root D base r x i : ZMod (q x)) := by
  constructor
  · rintro ⟨v, rfl⟩ x i
    simp [physicalResidueReconstruction]
  · intro hu
    exact ⟨physicalResidueQuotient root D base r q u,
      physicalResidueReconstruction_quotient root D base r q u hu⟩

theorem physicalResidueReconstruction_mem_range_star_iff {K X α : Type*} [Fintype K]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (r : Option K × X → ℤ) (q : X → ℕ) (u : X → (Unit ⊕ α) → ℤ) :
    u ∈ Set.range (physicalResidueReconstruction root D base r q) ↔
      ∀ x i, ((spatialStar (u x) i : ℤ) : ZMod (q x)) =
        ((spatialStar (physicalCubeRootDifferences root D base r x) i : ℤ) : ZMod (q x)) := by
  rw [physicalResidueReconstruction_mem_range_iff]
  constructor
  · intro hu x i
    cases i with
    | inl i => cases i; exact hu x (.inl ())
    | inr i => simpa only [spatialStar, Sum.elim_inr, Int.cast_add] using
        congrArg₂ (· + ·) (hu x (.inl ())) (hu x (.inr i))
  · intro hu x i
    have hr := hu x (.inl ())
    change (u x (.inl ()) : ZMod (q x)) =
      (physicalCubeRootDifferences root D base r x (.inl ()) : ZMod (q x)) at hr
    cases i with
    | inl i => cases i; exact hr
    | inr i =>
      have hi := hu x (.inr i)
      simp only [spatialStar, Sum.elim_inr, Int.cast_add, hr] at hi
      exact add_left_cancel hi

theorem physicalResidueReconstruction_mem_range_sites_iff {K X α : Type*} [Fintype K]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (r : Option K × X → ℤ) (q : X → ℕ) (u : X → (Unit ⊕ α) → ℤ) :
    u ∈ Set.range (physicalResidueReconstruction root D base r q) ↔
      ∀ (s : Finset α) x, (physicalCubeVertexValue u s x : ZMod (q x)) =
        (physicalCubeVertexValue (physicalCubeRootDifferences root D base r) s x : ZMod (q x)) := by
  constructor
  · rintro ⟨v, rfl⟩ s x
    simp [physicalCubeVertexValue_residueReconstruction]
  · intro hu
    apply (physicalResidueReconstruction_mem_range_star_iff root D base r q u).mpr
    intro x i
    simpa only [physicalCubeVertexValue_star] using hu (spatialStarVertex i) x

theorem physicalResidueReconstruction_mem_image_iff {K X α : Type*} [Fintype K]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (r : Option K × X → ℤ) (q : X → ℕ) (hq : ∀ x, 0 < q x)
    (window : Finset (X → (Unit ⊕ α) → ℤ)) (u : X → (Unit ⊕ α) → ℤ) :
    u ∈ window.image (physicalResidueReconstruction root D base r q) ↔
      (∀ x i, (u x i : ZMod (q x)) =
        (physicalCubeRootDifferences root D base r x i : ZMod (q x))) ∧
      physicalResidueQuotient root D base r q u ∈ window := by
  classical
  constructor
  · intro hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    refine ⟨(physicalResidueReconstruction_mem_range_iff root D base r q _).mp ⟨v, rfl⟩, ?_⟩
    simpa only [physicalResidueQuotient_reconstruction root D base r q hq] using hv
  · rintro ⟨hu, hw⟩
    exact Finset.mem_image.mpr ⟨physicalResidueQuotient root D base r q u, hw,
      physicalResidueReconstruction_quotient root D base r q u hu⟩

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators Classical

theorem affineResidueIntervalSiteWeight_nonzero_residue
    (b r H : ℝ) (q : ℕ) (offset : ℤ) {m : ℕ} (a : ZMod m)
    (k : Fin (intervalSiteCount b r)) (u : ℤ)
    (hu : affineResidueIntervalSiteWeight b r H q offset a k u ≠ 0) :
    (u : ZMod q) = (offset : ZMod q) := by
  have he : (u : ZMod (q * m)) =
      ((offset + (q : ℤ) * (a.val : ℤ) : ℤ) : ZMod (q * m)) := by
    by_contra h
    exact hu (by simp only [affineResidueIntervalSiteWeight, residueSiteIndicator, ite_eq_right h, zero_mul])
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub u
    (offset + (q : ℤ) * (a.val : ℤ)) (q * m)).mp he
  have hq : (q : ℤ) ∣ ((q * m : ℕ) : ℤ) := by
    rw [Nat.cast_mul]
    exact dvd_mul_right _ _
  have hs := (hq.trans hd).sub (dvd_mul_right (q : ℤ) (a.val : ℤ))
  have heq : (offset + (q : ℤ) * (a.val : ℤ) - u) - (q : ℤ) * (a.val : ℤ) =
      offset - u := by ring
  rw [heq] at hs
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub u offset q).mpr hs

theorem affineVectorResidueSiteWeight_nonzero_residue {X : Type*} [Fintype X]
    (b r : ℝ) (H : X → ℝ) (q : X → ℕ) (offset : X → ℤ)
    {m : ℕ} (a : X → ZMod m) (k : X → Fin (intervalSiteCount b r)) (u : X → ℤ)
    (hu : affineVectorResidueSiteWeight b r H q offset a k u ≠ 0) :
    ∀ x, (u x : ZMod (q x)) = (offset x : ZMod (q x)) := by
  intro x
  have hx := (Finset.prod_ne_zero_iff.mp hu) x (Finset.mem_univ x)
  apply affineResidueIntervalSiteWeight_nonzero_residue b r (H x) (q x)
    (offset x) (a x) (k x) (u x)
  intro hz
  exact hx (by simp only [hz, Complex.ofReal_zero])

theorem physicalResidueSpatialSiteFactor_prod_nonzero_mem_range
    {K X α : Type*} [Fintype K] [Fintype X] [Fintype α]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (residue : Option K × X → ℤ) (q : X → ℕ) (b r : ℝ) (H : X → ℝ)
    {m : ℕ} (t : X → SpatialSiteLabel α m b r) (u : X → (Unit ⊕ α) → ℤ)
    (hu : (∏ s, physicalResidueSpatialSiteFactor root D base residue q b r H t s
      (physicalCubeVertexValue u s)) ≠ 0) :
    u ∈ Set.range (physicalResidueReconstruction root D base residue q) := by
  simp only [physicalResidueSpatialSiteFactor, starVertexSiteFactor_prod] at hu
  apply (physicalResidueReconstruction_mem_range_star_iff root D base residue q u).mpr
  intro x i
  have hi := (Finset.prod_ne_zero_iff.mp hu) i (Finset.mem_univ i)
  have hx := affineVectorResidueSiteWeight_nonzero_residue b r H q
    (physicalCubeVertexValue (physicalCubeRootDifferences root D base residue) (spatialStarVertex i))
    (fun x => (t x).1 i) (fun x => (t x).2 i)
    (physicalCubeVertexValue u (spatialStarVertex i)) hi x
  simpa only [physicalCubeVertexValue_star] using hx

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedBudgetedPlateau
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (q : ℕ) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (j : Fin m) (i : Fin (n j))
variable (hactive : S.value ^ (j.val + 1) < basisAxisScale (basis j) i)
variable (hq : 0 < q) (hsize : (Fintype.card α + 1) * q ≤ S.value)

local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))
local notation "scale" => allocatedPrincipalGridScale (G := G) B U basis (R := R) j i
local notation "torus" => allocatedGridTorusFactor B α (Sigma.mk j i)

noncomputable def allocatedBudgetedPlateauApproximation (P ε : ℝ)
    (M : ℕ) [NeZero M] (rows : Finset (Finset α)) (z : rows → ℤ) : ℂ :=
  allocatedConstantPlateauApproximation B U basis hR hσ S q r j i hactive hq hsize M rows z
    (positiveModerateSpectrumCover rows M j.val P (torus : ℝ) S.value
      (positiveModerateRetainedBias j.val rows.card ((layerTailDegree m + 2) * rows.card)
        P (torus : ℝ) ((2 * (torus : ℝ)) ^ rows.card) ε))

theorem allocatedBudgetedPlateauApproximation_norm_le
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    (hgamma : gamma ≤ S.value)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition) (P : ℝ)
    (hcP : scalarCubePrimitiveEnvelope Empty L 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α L 1 0 q ≤ P)
    {M : ℕ} [NeZero M] (hM : M = torus * scale)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ j.val + 1)
    (hB : positiveModerateSpectrumBlockCount j.val rows.card
      ((layerTailDegree m + 2) * rows.card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    (ε : ℝ) (z : rows → ℤ) :
    ‖allocatedBudgetedPlateauApproximation B U basis hR hσ S q r j i hactive hq hsize
      P ε M rows z‖ ≤ allocatedGridPointCap B P ⟨j, i⟩ rows := by
  exact allocatedConstantPlateauApproximation_norm_le B U basis hR hσ S q r j i hactive hq hsize
    hgrid hgamma L hL P hcP hsP hM rows hrows hB z _

theorem allocatedBudgetedPlateauApproximation_error
    [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)]
    (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    (hgamma : gamma ≤ S.value)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition) (P : ℝ)
    (hcP : scalarCubePrimitiveEnvelope Empty L 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α L 1 0 q ≤ P)
    {M : ℕ} [NeZero M] (hM : M = torus * scale)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ j.val + 1)
    (hB : positiveModerateSpectrumBlockCount j.val rows.card
      ((layerTailDegree m + 2) * rows.card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (x : G → IntegerScalarCubeBox α S.value) (z : rows → ℤ) :
    ‖(((scale : ℝ) ^ rows.card *
        (allocatedSupportedPhysicalGridPMF B U basis hR hσ S q r hcell j i rows x z).toReal : ℝ) : ℂ) -
      allocatedBudgetedPlateauApproximation B U basis hR hσ S q r j i hactive hq hsize
        P ε M rows z‖ ≤ ε := by
  exact allocatedConstantPlateauApproximation_error B U basis hR hσ S q r hcell j i hactive hq hsize
    hgrid hgamma hM L hL P hcP hsP rows hrows hB hε hε1 x z

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.ContainedSupportedProgressionJetLaw
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

variable {D α : Type*} [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
variable (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)] (h : D → ℕ)
variable (L H step : PrincipalTupleIndex B h → ℕ) (c : PrincipalTupleIndex B h → ℤ)
variable (hL : ∀ j, 0 < L j) (hH : ∀ j, 0 < H j)
variable (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆ Finset.Ico (0 : ℤ) (L j : ℤ))
variable (q : ℕ) (r : PrincipalTupleIndex B h → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B h H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))

local notation "weights" => FiniteProbabilityWeights.condition (principalTupleWeights B h H hH)
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)) hcell
local notation "tupleMap" => containedProgressionTupleMap B h L H step c hL hsubset

noncomputable def containedSupportedProgressionLaw : FiniteProbabilityWeights (PrincipalIntegerTuples B h α L) :=
  (weights).fiberLaw tupleMap

omit L step c hL hsubset in
theorem principalSupportedResidue_cube_support (y : PrincipalIntegerTuples B h α H)
    (hy : (weights).weight y ≠ 0) (j : PrincipalTupleIndex B h) :
    IntegerScalarCube (H j) (fun i => (y j i : ℤ)) := by
  have hypos := lt_of_le_of_ne ((weights).nonneg y) hy.symm
  have hp := (FiniteProbabilityWeights.condition_weight_pos_iff _ _ _ y).mp hypos
  have hj := FiniteProbabilityWeights.pi_weight_pos_component
    (fun j => integerScalarCubeWeights α (H j) (hH j)) y hp.2 j
  exact (mem_integerScalarCubeSet (H j) (y j)).mp
    ((FiniteProbabilityWeights.condition_weight_pos_iff _ _ _ (y j)).mp hj).1

theorem containedSupportedProgressionLaw_axis_integer_law (hq : 0 < q) (a : D)
    (hsize : ∀ b v, (Fintype.card α + 1) * q ≤ H ⟨a,b,v⟩) :
    (containedSupportedProgressionLaw B h L H step c hL hH hsubset q r hcell).toPMF.map
      (fun y (b : B a) (v : Fin (h a)) i => (y ⟨a,b,v⟩ i : ℤ)) =
      dependentProductPMF (fun b => (dependentProductPMF (fun v =>
        (principalSupportedAxisSources B h H hH q hq r a hsize b v).source.toPMF)).map
          (fun y v i => (if i = none then c ⟨a,b,v⟩ else 0) + (step ⟨a,b,v⟩ : ℤ) * (y v i : ℤ))) := by
  have hp := congrArg (fun p => p.map (fun y (b : B a) (v : Fin (h a)) i =>
      (if i = none then c ⟨a,b,v⟩ else 0) + (step ⟨a,b,v⟩ : ℤ) * (y b v i : ℤ)))
    (principalSupportedResidue_axis_marginal B h H hH q hq r a hsize hcell)
  rw [PMF.map_comp] at hp
  have hm := dependentProductPMF_map
    (fun b => dependentProductPMF (fun v =>
      (principalSupportedAxisSources B h H hH q hq r a hsize b v).source.toPMF))
    (fun b y v i => (if i = none then c ⟨a,b,v⟩ else 0) + (step ⟨a,b,v⟩ : ℤ) * (y v i : ℤ))
  refine Eq.trans ?_ (hp.trans hm)
  rw [containedSupportedProgressionLaw, FiniteProbabilityWeights.toPMF_fiberLaw, PMF.map_comp]
  apply FiniteProbabilityWeights.toPMF_map_congr_on_support
  intro y hy
  funext b v i
  exact containedProgressionCubeMap_value α (L ⟨a,b,v⟩) (H ⟨a,b,v⟩) (step ⟨a,b,v⟩)
    (c ⟨a,b,v⟩) (hL _) (hsubset _) (y ⟨a,b,v⟩)
    (principalSupportedResidue_cube_support B h H hH q r hcell y hy _) i

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {D α : Type*} [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
variable (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)] (h : D → ℕ)
variable (L H step : PrincipalTupleIndex B h → ℕ) (c : PrincipalTupleIndex B h → ℤ)
variable (hL : ∀ j, 0 < L j) (hH : ∀ j, 0 < H j)
variable (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
  Finset.Ico (0 : ℤ) (L j : ℤ))
variable (q : ℕ) (hq : 0 < q) (r : PrincipalTupleIndex B h → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B h H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))

local notation "law" => containedSupportedProgressionLaw B h L H step c hL hH hsubset q r hcell

theorem containedSupportedProgressionLaw_jet_sum_law (a : D)
    (hsize : ∀ b v, (Fintype.card α + 1) * q ≤ H ⟨a,b,v⟩)
    (coeff : B a → NormalizedScalarCubeSource Empty)
    (rows : Finset (Finset α)) (offset : B a → ℤ) (shift : rows → ℤ) :
    let sources := principalSupportedAxisSources B h H hH q hq r a hsize
    let lower := fun (b : B a) (v : Fin (h a)) (i : Option α) => if i = none then c ⟨a,b,v⟩ else 0
    let strides := fun (b : B a) (v : Fin (h a)) (_ : Option α) => step ⟨a,b,v⟩
    (weightedModerateIntegerProductSource coeff sources).toPMF.map
      (weightedAffineModerateIntegerJetSum coeff sources lower strides rows offset shift) =
      (dependentProductPMF (fun b => (coeff b).source.toPMF.map (fun z => (z none : ℤ)))).bind
        (fun z => (law).toPMF.map (fun y => shift + ∑ b, fun t : rows =>
          (offset b + z b) * integerBooleanBlockJet (fun v i => (y ⟨a,b,v⟩ i : ℤ)) t)) := by
  intro sources lower strides
  refine (weightedAffineModerateProductSource_affine_law coeff sources lower strides rows offset shift).trans ?_
  have hp := congrArg (fun p : PMF (B a → Fin (h a) → Option α → ℤ) =>
    (dependentProductPMF (fun b => (coeff b).source.toPMF.map (fun z => (z none : ℤ)))).bind
      (fun z => p.map (fun y => shift + ∑ b, fun t : rows =>
        (offset b + z b) * integerBooleanBlockJet (y b) t)))
    (containedSupportedProgressionLaw_axis_integer_law B h L H step c hL hH hsubset q r hcell hq a hsize).symm
  simp only [PMF.map_comp, Function.comp_def] at hp
  convert hp using 1
  rfl

theorem containedSupportedProgressionLaw_unit_block_law (a : D)
    (hsize : ∀ b v, (Fintype.card α + 1) * q ≤ H ⟨a,b,v⟩)
    (rows : Finset (Finset α)) (shift : rows → ℤ) :
    let sources := principalSupportedAxisSources B h H hH q hq r a hsize
    (FiniteProbabilityWeights.pi (fun b => FiniteProbabilityWeights.pi (fun v => (sources b v).source))).toPMF.map
      (fun z => shift + ∑ b, fun t : rows => integerBooleanBlockJet
        (fun v k => (if k = none then c ⟨a,b,v⟩ else 0) + (step ⟨a,b,v⟩ : ℤ) * (z b v k : ℤ)) t) =
      (law).toPMF.map (fun y => shift + ∑ b, fun t : rows =>
        integerBooleanBlockJet (fun v k => (y ⟨a,b,v⟩ k : ℤ)) t) := by
  intro sources
  have houter :
      (FiniteProbabilityWeights.pi (fun b => FiniteProbabilityWeights.pi (fun v => (sources b v).source))).toPMF =
        dependentProductPMF (fun b => (FiniteProbabilityWeights.pi (fun v => (sources b v).source)).toPMF) :=
    FiniteProbabilityWeights.toPMF_pi _
  have hinner (b : B a) : (FiniteProbabilityWeights.pi (fun v => (sources b v).source)).toPMF =
      dependentProductPMF (fun v => (sources b v).source.toPMF) := FiniteProbabilityWeights.toPMF_pi _
  rw [houter]
  simp_rw [hinner]
  have hm := dependentProductPMF_map
    (fun b => dependentProductPMF (fun v => (sources b v).source.toPMF))
    (fun b z v k => (if k = none then c ⟨a,b,v⟩ else 0) + (step ⟨a,b,v⟩ : ℤ) * (z v k : ℤ))
  have hp := congrArg (fun p : PMF (B a → Fin (h a) → Option α → ℤ) =>
    p.map (fun z => shift + ∑ b, fun t : rows => integerBooleanBlockJet (z b) t))
    (containedSupportedProgressionLaw_axis_integer_law B h L H step c hL hH hsubset q r hcell hq a hsize)
  rw [← hm] at hp
  simp only [PMF.map_comp, Function.comp_def] at hp
  exact hp.symm

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.PhysicalNormalizedSpatialFactor
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators Classical NNReal

variable {K X α : Type*} [Fintype K] [Fintype X] [Fintype α]
variable (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
variable (residue : Option K × X → ℤ) (q : X → ℕ)
variable (b : ℝ) (r : ℝ≥0) (H N : X → ℝ) {m : ℕ}
variable (t : X → SpatialSiteLabel α m b r) (s : Finset α)

local notation "offset" => (fun i : Unit ⊕ α =>
  physicalCubeVertexValue (physicalCubeRootDifferences root D base residue) (spatialStarVertex i))

noncomputable def physicalResidueSpatialMask (u : X → ℤ) : ℂ :=
  starVertexSiteFactor (fun i u => ∏ x,
    (residueSiteIndicator (m := q x * m)
      ((offset i x + (q x : ℤ) * (((t x).1 i).val : ℤ) : ℤ) : ZMod (q x * m)) (u x) : ℂ)) s u

noncomputable def physicalResidueSpatialSmooth (y : X → ℝ) : ℂ :=
  starVertexSiteFactor (fun i y => vectorIntervalSiteWeight b r (fun x => (t x).2 i)
    (fun x => (N x * y x - offset i x) / ((q x : ℝ) * H x))) s y

theorem physicalResidueSpatialSiteFactor_normalized (hN : ∀ x, N x ≠ 0) (u : X → ℤ) :
    physicalResidueSpatialSiteFactor root D base residue q b r H t s u =
      physicalResidueSpatialMask root D base residue q b r t s u *
        physicalResidueSpatialSmooth root D base residue q b r H N t s (fun x => (u x : ℝ) / N x) := by
  unfold physicalResidueSpatialSiteFactor physicalResidueSpatialMask physicalResidueSpatialSmooth
  unfold starVertexSiteFactor
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : spatialStarVertex i = s
  · simp only [hi, ite_true, physicalResidueStarFactor]
    rw [affineVectorResidueSiteWeight_factorization]
    congr 1
    apply congrArg (vectorIntervalSiteWeight b r (fun x => (t x).2 i))
    funext x
    congr 1
    field_simp [hN x]
  · simp only [hi, ite_false, mul_one]

theorem physicalResidueSpatialSmooth_bounds (hr : 0 < r) {L : ℝ≥0}
    (hscale : ∀ x, |N x / ((q x : ℝ) * H x)| ≤ L) :
    (∀ y, ‖physicalResidueSpatialSmooth root D base residue q b r H N t s y‖ ≤ 1) ∧
      LipschitzWith (Fintype.card (Unit ⊕ α) *
        ((Fintype.card X * ((2 * intervalSiteCount b r + 1) / r)) * L))
        (physicalResidueSpatialSmooth root D base residue q b r H N t s) := by
  let f := fun (i : Unit ⊕ α) (y : X → ℝ) =>
    if spatialStarVertex i = s then vectorIntervalSiteWeight b r (fun x => (t x).2 i)
      (fun x => (N x * y x - offset i x) / ((q x : ℝ) * H x)) else 1
  have hn (i : Unit ⊕ α) (y : X → ℝ) : ‖f i y‖ ≤ (1 : ℝ≥0) := by
    dsimp only [f]
    split_ifs
    · exact vectorIntervalSiteWeight_bound b (show (0 : ℝ) < r from hr) _ _
    · simp
  have hl (i : Unit ⊕ α) :
      LipschitzWith ((Fintype.card X * ((2 * intervalSiteCount b r + 1) / r)) * L) (f i) := by
    by_cases hi : spatialStarVertex i = s
    · simpa only [f, hi, ite_true] using
        affineVectorInterval_normalized_lipschitz b hr (fun x => (t x).2 i) H N q (offset i) hscale
    · simpa only [f, hi, ite_false] using
        (LipschitzWith.const (α := X → ℝ) (1 : ℂ)).weaken (show 0 ≤ _ from zero_le)
  have hp := bounded_lipschitz_fintype_prod f (B := 1) (le_refl _) hl hn
  refine ⟨?_, ?_⟩
  · intro y
    simpa only [physicalResidueSpatialSmooth, starVertexSiteFactor, f, one_pow, NNReal.coe_one] using hp.1 y
  · apply LipschitzWith.of_dist_le_mul
    intro y z
    simpa only [physicalResidueSpatialSmooth, starVertexSiteFactor, f, one_pow, mul_one] using hp.2.dist_le_mul y z

theorem physicalResidueSpatialSmooth_pre_lipschitz (hr : 0 < r) {L : ℝ≥0}
    (hscale : ∀ x, |N x / ((q x : ℝ) * H x)| ≤ L)
    {P EX ES EL : ℝ} (hP : 0 ≤ P) (hb : 0 ≤ b)
    (hbox : b ≤ Real.exp P) (hrinv : 1 / (r : ℝ) ≤ Real.exp P)
    (hX : (Fintype.card X : ℝ) ≤ Real.exp EX)
    (hS : (Fintype.card (Unit ⊕ α) : ℝ) ≤ Real.exp ES) (hL : (L : ℝ) ≤ Real.exp EL) :
    LipschitzWith ⟨Real.exp (ES + EX + (3 * P + 6) + EL), Real.exp_nonneg _⟩
      (physicalResidueSpatialSmooth root D base residue q b r H N t s) := by
  apply (physicalResidueSpatialSmooth_bounds root D base residue q b r H N t s hr hscale).2.weaken
  apply NNReal.coe_le_coe.mp
  change (Fintype.card (Unit ⊕ α) : ℝ) *
      ((Fintype.card X : ℝ) * ((2 * (intervalSiteCount b r : ℝ) + 1) / (r : ℝ)) * L) ≤ _
  have hi := intervalSiteLipschitz_le_exp hb (show (0 : ℝ) < r from hr) hP hbox hrinv
  have hxi := mul_le_mul hX hi (by positivity) (Real.exp_pos EX).le
  have hxl := mul_le_mul hxi hL L.coe_nonneg (by positivity)
  apply (mul_le_mul hS hxl (by positivity) (Real.exp_pos ES).le).trans_eq
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem trimmedSpatialRootScale_normalized_ratio {X : Type*}
    (N q : X → ℕ) {τ : ℝ} (hτ : 0 < τ) (hN : ∀ x, 0 < N x) (hq : ∀ x, 0 < q x) (x : X) :
    (N x : ℝ) / ((q x : ℝ) * trimmedSpatialRootScale τ N q x) = 8 / τ := by
  have hn : (N x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hN x).ne'
  have hq' : (q x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hq x).ne'
  unfold trimmedSpatialRootScale
  field_simp [hn, hq', hτ.ne']

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedPlateauSiteApproximation
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (j : Fin m) (i : Fin (n j))
variable (hactive : S.value ^ (j.val + 1) < basisAxisScale (basis j) i)

local notation "scale" => allocatedPrincipalGridScale (G := G) B U basis (R := R) j i
local notation "torus" => blockTorusFactor (Fintype.card α) (j.val + 1)
  (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 4
local notation "radius" => blockJetScaleBound (Fintype.card α) (j.val + 1)
  (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 4
local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))
local notation "csource" => allocatedPrincipalNormalizedSource B U basis hR S j i hactive
local notation "constantLaw" => allocatedLayerIntegerPMFs B U basis hR hσ S j i
  (principalCoefficientChoice (G := G) (layerSamplerDegree I n) (Sigma.mk j (Sum.inr i)) none)

include hR hactive in
theorem allocatedNaturalGridSpectrum_character
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    (hgamma : gamma ≤ S.value) {M : ℕ} (hM : M = torus * scale)
    (rows : Finset (Finset α)) (P ζ : ℝ) (k : rows → Fin M)
    (hk : k ∈ positiveModerateSpectrumCover rows M j.val P (torus : ℝ) S.value ζ) :
    ∃ D : ℕ, 0 < D ∧
      (D : ℝ) ≤ positiveRetainedDenominatorBound j.val rows.card
        ((layerTailDegree m + 2) * rows.card) P (torus : ℝ) ((2 * (torus : ℝ)) ^ rows.card) ζ ∧
      ∃ (a : rows → ℤ) (ω : rows → ℝ),
        (∀ t, |ω t| ≤ positiveRetainedFrequencyBound j.val rows.card P (torus : ℝ) ζ) ∧
        ∀ t, ((k t).val : ℝ) / M = (a t : ℝ) / D + ω t / scale := by
  have hNM : scale ≤ M := by
    rw [hM]
    calc
      scale = 1 * scale := (one_mul _).symm
      _ ≤ torus * scale := Nat.mul_le_mul_right _ (blockTorusFactor_pos _ _ _ _)
  have hMN : (M : ℝ) ≤ (torus : ℝ) * scale := by
    simp only [hM, Nat.cast_mul, le_refl]
  have hcard := allocatedPrincipalGridScale_cardinality B U basis hR S j i hactive
    hgrid hgamma (Nat.cast_nonneg torus) hMN rows.card
  simpa only [Fintype.card_coe] using positiveModerateSpectrumCover_character
    (allocatedPrincipalGridScale_pos B U basis hR S j i hactive) hNM j.val
    ((layerTailDegree m + 2) * rows.card) (Nat.cast_nonneg S.value)
    (by positivity : (0 : ℝ) ≤ (2 * (torus : ℝ)) ^ rows.card)
    (by simpa only [Fintype.card_coe] using hcard) k hk

theorem allocatedConstantPlateauApproximation_expansion
    (q : ℕ) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
    (hq : 0 < q) (hsize : (Fintype.card α + 1) * q ≤ S.value)
    (M : ℕ) [NeZero M] (rows : Finset (Finset α)) (z : rows → ℤ)
    (F : Finset (rows → Fin M)) (D : (rows → Fin M) → ℕ) [∀ k, NeZero (D k)]
    (a : (rows → Fin M) → rows → ℤ) (ω : (rows → Fin M) → rows → ℝ)
    (hfreq : ∀ k ∈ F, ∀ t, ((k t).val : ℝ) / M = (a k t : ℝ) / D k + ω k t / scale) :
    allocatedConstantPlateauApproximation B U basis hR hσ S q r j i hactive hq hsize M rows z F =
      ((scale : ℂ) / M) ^ rows.card * ∑ k ∈ F,
        (∏ b : B ⟨j, Sum.inr i⟩,
          weightedModerateGridCoefficient csource
            (allocatedActiveResidueSources B U basis S j i hactive q hq r hsize b) 0 M rows k) *
          (star (rationalGridPhase (D k) (a k) (integerGridResidue (D k) z)) *
            plateauModeMixture constantLaw radius (D k) scale (a k) (ω k)
              (fun c t => booleanCoefficient (fun _ : Finset α => c) t)
              (fun t => (z t : ℝ) / scale)) := by
  unfold allocatedConstantPlateauApproximation allocatedResiduePlateauApproximation
  simpa only [Int.cast_zero] using weightedModeratePlateauMixture_expansion
    (K := scale) (M := M)
    (fun _ : B ⟨j, Sum.inr i⟩ => csource)
    (allocatedActiveResidueSources B U basis S j i hactive q hq r hsize) (fun _ => 0)
    constantLaw (allocatedPrincipalGridScale_pos B U basis hR S j i hactive)
    radius rows (fun c t => booleanCoefficient (fun _ : Finset α => c) t) z F D a ω hfreq

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (j : Fin m) (i : Fin (n j))
variable (hactive : S.value ^ (j.val + 1) < basisAxisScale (basis j) i)

local notation "scale" => allocatedPrincipalGridScale (G := G) B U basis (R := R) j i
local notation "torus" => allocatedGridTorusFactor B α (Sigma.mk j i)
local notation "radius" => blockJetScaleBound (Fintype.card α) (j.val + 1)
  (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 4
local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))
local notation "csource" => allocatedPrincipalNormalizedSource B U basis hR S j i hactive
local notation "constantLaw" => allocatedLayerIntegerPMFs B U basis hR hσ S j i
  (principalCoefficientChoice (G := G) (layerSamplerDegree I n) (Sigma.mk j (Sum.inr i)) none)

include hR hactive in
theorem allocatedNaturalGridSpectrum_modes
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    (hgamma : gamma ≤ S.value) {M : ℕ} (hM : M = torus * scale)
    (rows : Finset (Finset α)) (P ζ : ℝ) :
    ∃ (D : (rows → Fin M) → ℕ) (a : (rows → Fin M) → rows → ℤ)
      (ω : (rows → Fin M) → rows → ℝ),
      (∀ k, 0 < D k) ∧ ∀ k ∈ positiveModerateSpectrumCover rows M j.val P (torus : ℝ) S.value ζ,
        (D k : ℝ) ≤ positiveRetainedDenominatorBound j.val rows.card
          ((layerTailDegree m + 2) * rows.card) P (torus : ℝ) ((2 * (torus : ℝ)) ^ rows.card) ζ ∧
        (∀ t, |ω k t| ≤ positiveRetainedFrequencyBound j.val rows.card P (torus : ℝ) ζ) ∧
        ∀ t, ((k t).val : ℝ) / M = (a k t : ℝ) / D k + ω k t / scale := by
  have hNM : scale ≤ M := by
    rw [hM]
    exact Nat.le_mul_of_pos_left _ (blockTorusFactor_pos _ _ _ _)
  have hMN : (M : ℝ) ≤ (torus : ℝ) * scale := by simp only [hM, Nat.cast_mul, le_refl]
  have hcard := allocatedPrincipalGridScale_cardinality B U basis hR S j i hactive
    hgrid hgamma (Nat.cast_nonneg torus) hMN rows.card
  simpa only [Fintype.card_coe] using positiveModerateSpectrumCover_modes (J := rows)
    (allocatedPrincipalGridScale_pos B U basis hR S j i hactive) hNM j.val
    ((layerTailDegree m + 2) * rows.card) (U := P) (V := (torus : ℝ)) (ζ := ζ)
    (Nat.cast_nonneg S.value) (by positivity : (0 : ℝ) ≤ (2 * (torus : ℝ)) ^ rows.card)
    (by simpa only [Fintype.card_coe] using hcard)

variable (q : ℕ) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hq : 0 < q) (hsize : (Fintype.card α + 1) * q ≤ S.value)
local notation "sources" => allocatedActiveResidueSources B U basis S j i hactive q hq r hsize

noncomputable def allocatedPlateauModeModel (M : ℕ) [NeZero M] (rows : Finset (Finset α))
    (F : Finset (rows → Fin M)) (D : (rows → Fin M) → ℕ) [∀ k, NeZero (D k)]
    (a : (rows → Fin M) → rows → ℤ) (ω : (rows → Fin M) → rows → ℝ)
    (residue : ∀ k : F, rows → ZMod (D k)) (x : rows → ℝ) : ℂ :=
  weightedPlateauModeModel (fun _ : B ⟨j, Sum.inr i⟩ => csource) sources (fun _ => 0)
    constantLaw radius scale rows F D a ω
    (fun c t => booleanCoefficient (fun _ : Finset α => c) t) residue x

theorem allocatedPlateauModeModel_grid_value (M : ℕ) [NeZero M] (rows : Finset (Finset α))
    (F : Finset (rows → Fin M)) (D : (rows → Fin M) → ℕ) [∀ k, NeZero (D k)]
    (a : (rows → Fin M) → rows → ℤ) (ω : (rows → Fin M) → rows → ℝ)
    (hfreq : ∀ k ∈ F, ∀ t, ((k t).val : ℝ) / M = (a k t : ℝ) / D k + ω k t / scale)
    (z : rows → ℤ) :
    allocatedConstantPlateauApproximation B U basis hR hσ S q r j i hactive hq hsize M rows z F =
      allocatedPlateauModeModel B U basis hR hσ S j i hactive q r hq hsize M rows F D a ω
        (fun k => integerGridResidue (D k) z) (fun t => (z t : ℝ) / scale) := by
  unfold allocatedConstantPlateauApproximation allocatedResiduePlateauApproximation allocatedPlateauModeModel
  exact weightedPlateauModeModel_grid_value
    (fun _ : B ⟨j, Sum.inr i⟩ => csource) sources (fun _ => 0) constantLaw
    (allocatedPrincipalGridScale_pos B U basis hR S j i hactive) radius rows F D a ω hfreq
    (fun c t => booleanCoefficient (fun _ : Finset α => c) t) z

theorem allocatedPlateauModeModel_norm
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    (hgamma : gamma ≤ S.value) (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition) (P : ℝ)
    (hcP : scalarCubePrimitiveEnvelope Empty L 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α L 1 0 q ≤ P)
    {M : ℕ} [NeZero M] (hM : M = torus * scale) (rows : Finset (Finset α))
    (hrows : ∀ t ∈ rows, t.card ≤ j.val + 1)
    (hB : positiveModerateSpectrumBlockCount j.val rows.card
      ((layerTailDegree m + 2) * rows.card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    (F : Finset (rows → Fin M)) (D : (rows → Fin M) → ℕ) [∀ k, NeZero (D k)]
    (a : (rows → Fin M) → rows → ℤ) (ω : (rows → Fin M) → rows → ℝ)
    (residue : ∀ k : F, rows → ZMod (D k)) (x : rows → ℝ) :
    ‖allocatedPlateauModeModel B U basis hR hσ S j i hactive q r hq hsize M rows F D a ω residue x‖ ≤
      allocatedGridPointCap B P ⟨j, i⟩ rows := by
  have hscale : ((scale : ℝ) / M) ^ rows.card ≤ 1 := by
    rw [hM, Nat.cast_mul]
    exact grid_scale_factor_le_one _ _ _ (blockTorusFactor_pos _ _ _ _)
      (allocatedPrincipalGridScale_pos B U basis hR S j i hactive)
  have hMN : (M : ℝ) ≤ (torus : ℝ) * scale := by simp only [hM, Nat.cast_mul, le_refl]
  have hcap := allocatedNaturalGridSpectrum_absolute_cap B U basis hR S j i hactive q hq r hsize
    hgrid hgamma L hL P hcP hsP (Nat.cast_nonneg torus) (Nat.pos_of_ne_zero (NeZero.ne M))
    hMN rows hrows hB
  unfold allocatedPlateauModeModel
  apply weightedPlateauModeModel_norm _ _ _ _ _ _ _ _ _ _ _ hscale _ residue x
  simpa only [Int.cast_zero, allocatedGridPointCap] using hcap

theorem allocatedPlateauModeModel_lipschitz
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    (hgamma : gamma ≤ S.value) (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition) (P : ℝ)
    (hcP : scalarCubePrimitiveEnvelope Empty L 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α L 1 0 q ≤ P)
    {M : ℕ} [NeZero M] (hM : M = torus * scale) (rows : Finset (Finset α))
    (hrows : ∀ t ∈ rows, t.card ≤ j.val + 1)
    (hB : positiveModerateSpectrumBlockCount j.val rows.card
      ((layerTailDegree m + 2) * rows.card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    (F : Finset (rows → Fin M)) (D : (rows → Fin M) → ℕ) [∀ k, NeZero (D k)]
    (a : (rows → Fin M) → rows → ℤ) (ω : (rows → Fin M) → rows → ℝ)
    (W : ℝ≥0) (hW : ∀ k ∈ F, ∀ t, |ω k t| ≤ W) (residue : ∀ k : F, rows → ZMod (D k)) :
    LipschitzWith (Real.toNNReal (allocatedGridPointCap B P ⟨j, i⟩ rows) *
      (CircleFourier.characterLipConstant * (rows.card * W) + 4))
      (allocatedPlateauModeModel B U basis hR hσ S j i hactive q r hq hsize M rows F D a ω residue) := by
  have hscale : ((scale : ℝ) / M) ^ rows.card ≤ 1 := by
    rw [hM, Nat.cast_mul]
    exact grid_scale_factor_le_one _ _ _ (blockTorusFactor_pos _ _ _ _)
      (allocatedPrincipalGridScale_pos B U basis hR S j i hactive)
  have hMN : (M : ℝ) ≤ (torus : ℝ) * scale := by simp only [hM, Nat.cast_mul, le_refl]
  have hcap := allocatedNaturalGridSpectrum_absolute_cap B U basis hR S j i hactive q hq r hsize
    hgrid hgamma L hL P hcP hsP (Nat.cast_nonneg torus) (Nat.pos_of_ne_zero (NeZero.ne M))
    hMN rows hrows hB
  unfold allocatedPlateauModeModel
  apply weightedPlateauModeModel_lipschitz _ _ _ _ _ _ _ _ _ _ _ hscale _ W _ hW residue
  apply le_trans (b := allocatedGridPointCap B P ⟨j, i⟩ rows) _ (Real.le_coe_toNNReal _)
  simpa only [Int.cast_zero, allocatedGridPointCap] using hcap

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (q : ℕ) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (j : Fin m) (i : Fin (n j))
variable (hactive : S.value ^ (j.val + 1) < basisAxisScale (basis j) i)
variable (hq : 0 < q) (hsize : (Fintype.card α + 1) * q ≤ S.value)
variable {M : ℕ} [NeZero M] (rows : Finset (Finset α)) (P ε : ℝ)

local notation "scale" => allocatedPrincipalGridScale (G := G) B U basis (R := R) j i
local notation "torus" => allocatedGridTorusFactor B α (Sigma.mk j i)
local notation "radius" => blockJetScaleBound (Fintype.card α) (j.val + 1)
  (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 4
local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))
local notation "csource" => allocatedPrincipalNormalizedSource B U basis hR S j i hactive
local notation "sources" => allocatedActiveResidueSources B U basis S j i hactive q hq r hsize
local notation "constantLaw" => allocatedLayerIntegerPMFs B U basis hR hσ S j i
  (principalCoefficientChoice (G := G) (layerSamplerDegree I n) (Sigma.mk j (Sum.inr i)) none)
local notation "bias" => positiveModerateRetainedBias j.val rows.card ((layerTailDegree m + 2) * rows.card)
  P (torus : ℝ) ((2 * (torus : ℝ)) ^ rows.card) ε
local notation "spectrum" => positiveModerateSpectrumCover rows M j.val P (torus : ℝ) S.value bias
local notation "cap" => allocatedGridPointCap B P (Sigma.mk j i) rows
local notation "freq" => Real.toNNReal (positiveRetainedFrequencyBound j.val rows.card P (torus : ℝ) bias)
local notation "chartRatio" => allocatedPrincipalChartRatio (G := G) B U basis (R := R) j i

include hactive hq hsize in
theorem exists_allocated_physical_site_approximation
    [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)]
    (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    (hgamma : gamma ≤ S.value) (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hcP : scalarCubePrimitiveEnvelope Empty L 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α L 1 0 q ≤ P)
    (hM : M = torus * scale) (hrows : ∀ t ∈ rows, t.card ≤ j.val + 1)
    (hB : positiveModerateSpectrumBlockCount j.val rows.card ((layerTailDegree m + 2) * rows.card) ≤
      Fintype.card (B ⟨j, Sum.inr i⟩))
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    {H δ Q : ℝ} (hH : 0 < H) (hδ : 0 < δ) (hQ : 0 ≤ Q)
    (hHQ : H ≤ Real.exp Q) (hδQ : (δ / (cap + 1))⁻¹ ≤ Real.exp Q)
    (hLQ : ((CircleFourier.characterLipConstant * (rows.card * freq) + 4) *
      (2 : ℝ≥0) ^ Fintype.card α : ℝ≥0) ≤ Real.exp Q) :
    ∃ D : (rows → Fin M) → ℕ, (∀ k, 0 < D k) ∧
      (∀ k ∈ spectrum, (D k : ℝ) ≤ positiveRetainedDenominatorBound j.val rows.card
        ((layerTailDegree m + 2) * rows.card) P (torus : ℝ) ((2 * (torus : ℝ)) ^ rows.card) bias) ∧
      ∃ N : spectrum → ℕ, (∀ k, (N k : ℝ) ≤ Real.exp (4 * Q + 8)) ∧
        (Fintype.card (PlateauSiteIndex α spectrum N) : ℝ) ≤
          (Finset.card spectrum) * Real.exp (Fintype.card (Finset α) * (4 * Q + 8)) ∧
        ∃ (β : PlateauSiteIndex α spectrum N → ℂ)
          (f : (k : PlateauSiteIndex α spectrum N) → Finset α → ZMod (D k.1) → ℝ → ℂ),
          (∑ k, ‖β k‖) ≤ cap * Real.exp (Fintype.card (Finset α) * (4 * Q + 8) + Q) ∧
          (∀ k u v x, ‖f k u v x‖ ≤ 1) ∧
          (∀ k u v, LipschitzWith ⟨Real.exp (1 + 6 * Q + 12), Real.exp_nonneg _⟩ (f k u v)) ∧
          ∀ (x : G → IntegerScalarCubeBox α S.value) (y : Finset α → ℤ),
            (∀ u, |(y u : ℝ) / scale| ≤ H) →
            (‖(((scale : ℝ) ^ rows.card *
                (allocatedSupportedPhysicalGridPMF B U basis hR hσ S q r hcell j i rows x
                  (fun t => booleanCoefficient y t)).toReal : ℝ) : ℂ) -
              ∑ k, β k * ∏ u, f k u (y u : ZMod (D k.1)) ((y u : ℝ) / scale)‖ ≤ ε + δ) ∧
            ‖(basisAxisScale (basis j) i : ℂ) ^ rows.card *
                ((allocatedSupportedPhysicalGridPMF B U basis hR hσ S q r hcell j i rows x
                  (fun t => booleanCoefficient y t)).toReal : ℂ) -
              ∑ k, ((chartRatio : ℂ) ^ rows.card * β k) * ∏ u,
                f k u (y u : ZMod (D k.1)) (chartRatio * ((y u : ℝ) / basisAxisScale (basis j) i))‖ ≤
              chartRatio ^ rows.card * (ε + δ) := by
  obtain ⟨D, a, ω, hD, hmodes⟩ := allocatedNaturalGridSpectrum_modes
    B U basis hR S j i hactive hgrid hgamma hM rows P bias
  let : ∀ k, NeZero (D k) := fun k => ⟨(hD k).ne'⟩
  have hscale : ((scale : ℝ) / M) ^ rows.card ≤ 1 := by
    rw [hM, Nat.cast_mul]
    exact grid_scale_factor_le_one _ _ _ (blockTorusFactor_pos _ _ _ _)
      (allocatedPrincipalGridScale_pos B U basis hR S j i hactive)
  have hMN : (M : ℝ) ≤ (torus : ℝ) * scale := by simp only [hM, Nat.cast_mul, le_refl]
  have hcap := allocatedNaturalGridSpectrum_absolute_cap B U basis hR S j i hactive q hq r hsize
    hgrid hgamma L hL P hcP hsP (Nat.cast_nonneg torus) (Nat.pos_of_ne_zero (NeZero.ne M))
    hMN rows hrows hB
  have hcap' : (∑ k, ‖∏ b : B ⟨j, Sum.inr i⟩,
      weightedModerateGridCoefficient csource (sources b) ((0 : ℤ) : ℝ) M rows k‖) ≤ cap := by
    simpa only [Int.cast_zero, allocatedGridPointCap] using hcap
  obtain ⟨N, hN, hcard, β, f, hβ, hf, hLf, he⟩ := exists_weighted_plateau_site_approximation
    (fun _ : B ⟨j, Sum.inr i⟩ => csource) sources (fun _ => 0) constantLaw
    (allocatedPrincipalGridScale_pos B U basis hR S j i hactive) radius rows spectrum D a ω
    (fun k hk => (hmodes k hk).2.2)
    (fun c t => booleanCoefficient (fun _ : Finset α => c) t) hscale hcap' freq
    (fun k hk t => ((hmodes k hk).2.1 t).trans (Real.le_coe_toNNReal _))
    hH hδ hQ hHQ hδQ hLQ
  refine ⟨D, hD, (fun k hk => (hmodes k hk).1), N, hN, hcard, β, f, hβ, hf, hLf, ?_⟩
  intro x y hy
  have hpoint := allocatedBudgetedPlateauApproximation_error B U basis hR hσ S q r j i hactive hq hsize
    hcell hgrid hgamma L hL P hcP hsP hM rows hrows hB hε hε1 x
    (fun t => booleanCoefficient y t)
  have hsite : ‖allocatedBudgetedPlateauApproximation B U basis hR hσ S q r j i hactive hq hsize
      P ε M rows (fun t => booleanCoefficient y t) -
      ∑ k, β k * ∏ u, f k u (y u : ZMod (D k.1)) ((y u : ℝ) / scale)‖ ≤ δ := by
    simpa only [allocatedBudgetedPlateauApproximation, allocatedConstantPlateauApproximation,
      allocatedResiduePlateauApproximation] using he y hy
  have hn := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hpoint hsite)
  refine ⟨hn, ?_⟩
  have ht := grid_site_normalization_error
    (K := (basisAxisScale (basis j) i : ℝ)) (N := (scale : ℝ))
    (Nat.cast_pos.mpr (basisAxisScale_pos (basis j) i))
    (Nat.cast_pos.mpr (allocatedPrincipalGridScale_pos_of_radius B U basis hR j i)) rows.card
    ((allocatedSupportedPhysicalGridPMF B U basis hR hσ S q r hcell j i rows x
      (fun t => booleanCoefficient y t)).toReal : ℂ)
    β (fun k u z => f k u (y u : ZMod (D k.1)) z) (fun u => (y u : ℝ))
    (by simpa only [Complex.ofReal_mul, Complex.ofReal_pow] using hn)
  simpa only [Complex.ofReal_natCast, allocatedPrincipalChartRatio] using ht

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedPhysicalChartBounds
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)

noncomputable def allocatedPhysicalRootAllowance (c : LayerSamplerVariables G I n B → ℤ) : ℝ :=
  1 + ∑ k, |(c k : ℝ)| / layerSamplerBox B U b S k

theorem allocatedPhysicalRootAllowance_one_le (c : LayerSamplerVariables G I n B → ℤ) :
    1 ≤ allocatedPhysicalRootAllowance B U b S c := by
  apply le_add_of_nonneg_right
  exact Finset.sum_nonneg (fun k _ => div_nonneg (abs_nonneg _) (zero_le_one.trans (layerSamplerBox_one_le B U b S k)))

theorem allocatedPhysicalRootAllowance_zero :
    allocatedPhysicalRootAllowance B U b S (fun _ => 0) = 1 := by
  simp [allocatedPhysicalRootAllowance]

theorem allocatedPhysicalRootAllowance_le (c : LayerSamplerVariables G I n B → ℤ) :
    allocatedPhysicalRootAllowance B U b S c ≤ 1 + ∑ k, |(c k : ℝ)| := by
  unfold allocatedPhysicalRootAllowance
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro k _
  exact div_le_self (abs_nonneg _) (layerSamplerBox_one_le B U b S k)

theorem allocatedPhysicalRootAllowance_le_box (c : LayerSamplerVariables G I n B → ℤ)
    (hc : ∀ k, |(c k : ℝ)| ≤ layerSamplerBox B U b S k) :
    allocatedPhysicalRootAllowance B U b S c ≤
      1 + Fintype.card (LayerSamplerVariables G I n B) := by
  unfold allocatedPhysicalRootAllowance
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ _k : LayerSamplerVariables G I n B, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      exact (div_le_one (lt_of_lt_of_le zero_lt_one (layerSamplerBox_one_le B U b S k))).mpr (hc k)
    _ = _ := by simp

variable {α : Type*} (x : G → IntegerScalarCubeBox α S.value)
variable (y : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))

theorem allocatedPhysicalCube_tuple_coordinate_bound (a : Option α) (k : LayerSamplerVariables G I n B) :
    |((Sum.elim (fun g => (x g a : ℤ)) (fun j => (y j a : ℤ)) k : ℤ) : ℝ)| ≤ layerSamplerBox B U b S k := by
  cases k with
  | inl g =>
    have hx := Finset.mem_Ico.mp (x g a).property
    change |((x g a : ℤ) : ℝ)| ≤ (S.value : ℝ)
    exact_mod_cast abs_le.mpr ⟨hx.1, hx.2.le⟩
  | inr j =>
    have hy := Finset.mem_Ico.mp (y j a).property
    change |((y j a : ℤ) : ℝ)| ≤ (allocatedPrincipalSides B U b S j : ℝ)
    exact_mod_cast abs_le.mpr ⟨hy.1, hy.2.le⟩

theorem allocatedPhysicalCube_directions_normalized (i : α) (k : LayerSamplerVariables G I n B) :
    |(allocatedPhysicalCubeDirections B U b S x y i k : ℝ) / layerSamplerBox B U b S k| ≤ 1 := by
  have hT : 0 < layerSamplerBox B U b S k := lt_of_lt_of_le zero_lt_one (layerSamplerBox_one_le B U b S k)
  rw [abs_div, abs_of_pos hT, div_le_one hT]
  exact allocatedPhysicalCube_tuple_coordinate_bound B U b S x y (some i) k

theorem allocatedPhysicalCube_root_normalized (c : LayerSamplerVariables G I n B → ℤ)
    (k : LayerSamplerVariables G I n B) :
    |(allocatedPhysicalCubeRoot B U b S c x y k : ℝ) / layerSamplerBox B U b S k| ≤
      allocatedPhysicalRootAllowance B U b S c := by
  have hT : 0 < layerSamplerBox B U b S k := lt_of_lt_of_le zero_lt_one (layerSamplerBox_one_le B U b S k)
  have hsum : |(c k : ℝ)| / layerSamplerBox B U b S k ≤
      ∑ k, |(c k : ℝ)| / layerSamplerBox B U b S k :=
    Finset.single_le_sum (fun v _ => div_nonneg (abs_nonneg (c v : ℝ))
      (zero_le_one.trans (layerSamplerBox_one_le B U b S v))) (Finset.mem_univ k)
  have hx := allocatedPhysicalCube_tuple_coordinate_bound B U b S x y none k
  rw [abs_div, abs_of_pos hT]
  have hr : |(allocatedPhysicalCubeRoot B U b S c x y k : ℝ)| ≤
      |(c k : ℝ)| + layerSamplerBox B U b S k := by
    unfold allocatedPhysicalCubeRoot
    rw [Int.cast_add]
    exact (abs_add_le _ _).trans (add_le_add le_rfl hx)
  calc
    _ ≤ (|(c k : ℝ)| + layerSamplerBox B U b S k) / layerSamplerBox B U b S k :=
      div_le_div_of_nonneg_right hr hT.le
    _ = |(c k : ℝ)| / layerSamplerBox B U b S k + 1 := by rw [add_div, div_self hT.ne']
    _ ≤ allocatedPhysicalRootAllowance B U b S c := by
      dsimp [allocatedPhysicalRootAllowance]
      linarith

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.ContainedSupportedProgressionKernels
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Classical

variable {D α : Type*} [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
variable (B : D → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable (h : D → ℕ) (L : PrincipalTupleIndex B h → ℕ) (hL : ∀ t, 0 < L t)
variable (q : ℕ) (r : PrincipalTupleIndex B h → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B h L hL).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))

local notation "conditioned" => FiniteProbabilityWeights.condition
  (principalTupleWeights B h L hL)
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)) hcell

theorem principalSupportedResidue_selected_kernels {A : Type*} [Fintype A]
    (e : A → D) (he : Function.Injective e) {Y : A → Type*}
    [∀ a, Countable (Y a)] [∀ a, MeasurableSpace (Y a)] [∀ a, MeasurableSingletonClass (Y a)]
    (k : ∀ a, (∀ b : B (e a), ∀ v : Fin (h (e a)), IntegerScalarCubeBox α (L ⟨e a, b, v⟩)) →
      PMF (Y a)) :
    (conditioned).toPMF.bind (fun y => dependentProductPMF
      (fun a => k a (fun b v => y ⟨e a, b, v⟩))) =
      dependentProductPMF (fun a => (conditioned).toPMF.bind
        (fun y => k a (fun b v => y ⟨e a, b, v⟩))) := by
  exact pmf_bind_of_finite_independent_coordinates (conditioned).toPMF
    (fun y a b v => y ⟨e a, b, v⟩)
    (fun a => principalSupportedAxisTuplePMF B h L hL q r hcell (e a))
    (principalSupportedResidue_selected_axis_law B h L hL q r hcell e he) k

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {D α : Type*} [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
variable (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)] (h : D → ℕ)
variable (L H step : PrincipalTupleIndex B h → ℕ) (c : PrincipalTupleIndex B h → ℤ)
variable (hL : ∀ j, 0 < L j) (hH : ∀ j, 0 < H j)
variable (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
  Finset.Ico (0 : ℤ) (L j : ℤ))
variable (q : ℕ) (hq : 0 < q) (r : PrincipalTupleIndex B h → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B h H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))

local notation "law" => containedSupportedProgressionLaw B h L H step c hL hH hsubset q r hcell

theorem containedSupportedProgressionLaw_selected_kernels {A : Type*} [Fintype A]
    (e : A → D) (he : Function.Injective e) {Y : A → Type*}
    [∀ a, Countable (Y a)] [∀ a, MeasurableSpace (Y a)] [∀ a, MeasurableSingletonClass (Y a)]
    (k : ∀ a, (∀ b : B (e a), ∀ v : Fin (h (e a)), IntegerScalarCubeBox α (L ⟨e a,b,v⟩)) → PMF (Y a)) :
    (law).toPMF.bind (fun y => dependentProductPMF (fun a => k a (fun b v => y ⟨e a,b,v⟩))) =
      dependentProductPMF (fun a => (law).toPMF.bind (fun y => k a (fun b v => y ⟨e a,b,v⟩))) := by
  simp only [containedSupportedProgressionLaw, FiniteProbabilityWeights.toPMF_fiberLaw, PMF.bind_map]
  exact principalSupportedResidue_selected_kernels B h H hH q r hcell e he
    (fun a y => k a (fun b v => containedProgressionCubeMap α (L ⟨e a,b,v⟩) (H ⟨e a,b,v⟩)
      (step ⟨e a,b,v⟩) (c ⟨e a,b,v⟩) (hL _) (hsubset _) (y b v)))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SiteTwistCommonModulus
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal Classical

variable {A S : Type*} [Fintype A] [Fintype S]
variable {I : A → Type*} [∀ a, Fintype (I a)]

theorem finite_site_product_expansion (c : ∀ a, I a → ℂ)
    (f : ∀ a, I a → S → ℂ) :
    (∏ a, ∑ k, c a k * ∏ s, f a k s) =
      ∑ k : ∀ a, I a, (∏ a, c a (k a)) * ∏ s, ∏ a, f a (k a) s := by
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.prod_mul_distrib, Finset.prod_comm]

theorem finite_site_product_coefficient_norm (c : ∀ a, I a → ℂ) :
    (∑ k : ∀ a, I a, ‖∏ a, c a (k a)‖) = ∏ a, ∑ k, ‖c a k‖ := by
  simp only [norm_prod, Fintype.prod_sum]

theorem finite_site_product_coefficient_norm_le (c : ∀ a, I a → ℂ)
    (C : A → ℝ) (hc : ∀ a, (∑ k, ‖c a k‖) ≤ C a) :
    (∑ k : ∀ a, I a, ‖∏ a, c a (k a)‖) ≤ ∏ a, C a := by
  rw [finite_site_product_coefficient_norm]
  exact Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
    (fun a _ => hc a)

theorem finite_site_axis_product_lipschitz (f : A → ℝ → ℂ) (L : ℝ≥0)
    (hf : ∀ a, LipschitzWith L (f a)) (hn : ∀ a x, ‖f a x‖ ≤ 1) :
    (∀ x : A → ℝ, ‖∏ a, f a (x a)‖ ≤ 1) ∧
      LipschitzWith (Fintype.card A * L) (fun x : A → ℝ => ∏ a, f a (x a)) := by
  have hl (a : A) : LipschitzWith L (fun x : A → ℝ => f a (x a)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact ((hf a).dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y a) L.coe_nonneg)
  simpa only [NNReal.coe_one, one_pow, mul_one] using
    bounded_lipschitz_fintype_prod (fun a (x : A → ℝ) => f a (x a))
      (B := 1) le_rfl hl (fun a x => hn a (x a))

theorem finite_site_product_approximation (c : ∀ a, I a → ℂ)
    (f : ∀ a, I a → S → ℂ) (g : A → ℂ)
    (N : ℕ) (hcard : Fintype.card A ≤ N) {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hg : ∀ a, ‖g a‖ ≤ C)
    (he : ∀ a, ‖g a - ∑ k, c a k * ∏ s, f a k s‖ ≤ uniformProductAccuracy N C δ) :
    ‖(∏ a, g a) -
      ∑ k : ∀ a, I a, (∏ a, c a (k a)) * ∏ s, ∏ a, f a (k a) s‖ ≤ δ := by
  rw [← finite_site_product_expansion]
  have h := norm_prod_sub_prod_le_uniform_accuracy N hcard hC hδ
    (fun a => ∑ k, c a k * ∏ s, f a k s) g hg
    (fun a => by simpa only [norm_sub_rev] using he a)
  simpa only [norm_sub_rev] using h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical

universe u v

structure ScalarSiteExpansion (S : Type u) where
  Term : Type v
  [termFinite : Fintype Term]
  period : Term → ℕ
  coefficient : Term → ℂ
  factor : (i : Term) → S → ZMod (period i) → ℝ → ℂ

attribute [local instance] ScalarSiteExpansion.termFinite

namespace ScalarSiteExpansion

variable {S : Type u} [Fintype S]

structure Bounds (e : ScalarSiteExpansion.{u,v} S) (T D C : ℝ) (L : ℝ≥0) (H : ℝ) : Prop where
  card_le : (Fintype.card e.Term : ℝ) ≤ T
  period_pos : ∀ i, 0 < e.period i
  period_le : ∀ i, (e.period i : ℝ) ≤ D
  coefficient_le : (∑ i, ‖e.coefficient i‖) ≤ C
  factor_bound : ∀ i s r x, ‖e.factor i s r x‖ ≤ 1
  lipschitz : ∀ i s r, LipschitzWith L (e.factor i s r)
  support : ∀ i s r x, H ≤ |x| → e.factor i s r x = 0

noncomputable def eval (e : ScalarSiteExpansion.{u,v} S) (y : S → ℤ) (x : S → ℝ) : ℂ :=
  ∑ i, e.coefficient i * ∏ s, e.factor i s (y s : ZMod (e.period i)) (x s)

noncomputable def integerEval (e : ScalarSiteExpansion.{u,v} S) (N : ℕ) (y : S → ℤ) : ℂ :=
  e.eval y (fun s => (y s : ℝ) / N)

theorem eval_norm_le (e : ScalarSiteExpansion.{u,v} S) {T D C H : ℝ} {L : ℝ≥0}
    (h : e.Bounds T D C L H) (y : S → ℤ) (x : S → ℝ) : ‖e.eval y x‖ ≤ C := by
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun i _ => ?_)).trans h.coefficient_le
  rw [norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  rw [norm_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun s _ => h.factor_bound i s _ _)).trans_eq
    Finset.prod_const_one

end ScalarSiteExpansion
end Erdos3

end

section

namespace Erdos3.ScalarSiteExpansion

open scoped NNReal

universe u v

variable {S : Type u} {e : ScalarSiteExpansion.{u,v} S}

theorem Bounds.mono {T D C H T' D' C' H' : ℝ} {L L' : ℝ≥0}
    (h : e.Bounds T D C L H) (hT : T ≤ T') (hD : D ≤ D') (hC : C ≤ C')
    (hL : L ≤ L') (hH : H ≤ H') : e.Bounds T' D' C' L' H' :=
  ⟨h.card_le.trans hT, h.period_pos, fun i => (h.period_le i).trans hD,
    h.coefficient_le.trans hC, h.factor_bound, fun i s r => (h.lipschitz i s r).weaken hL,
    fun i s r x hx => h.support i s r x (hH.trans hx)⟩

end Erdos3.ScalarSiteExpansion

end

section

namespace Erdos3.ScalarSiteExpansion
open scoped BigOperators NNReal Classical
universe u v
variable {S : Type u} [Fintype S]
attribute [local instance] ScalarSiteExpansion.termFinite

noncomputable def rescale (e : ScalarSiteExpansion.{u,v} S) (c : ℂ) (r : ℝ) : ScalarSiteExpansion.{u,v} S where
  Term := e.Term
  period := e.period
  coefficient i := c * e.coefficient i
  factor i s k x := e.factor i s k (r * x)

theorem rescale_eval (e : ScalarSiteExpansion.{u,v} S) (c : ℂ) (r : ℝ) (y : S → ℤ) (x : S → ℝ) :
    (e.rescale c r).eval y x = c * e.eval y (fun s => r * x s) := by
  simp only [eval, rescale, Finset.mul_sum, mul_assoc]
  rfl

omit [Fintype S] in
theorem rescale_bounds [Fintype S] (e : ScalarSiteExpansion.{u,v} S) {T D C H : ℝ} {L : ℝ≥0}
    (h : e.Bounds T D C L H) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    (e.rescale c r).Bounds T D (‖c‖ * C) (L * ‖r‖₊) (H / r) := by
  refine ⟨h.card_le, h.period_pos, h.period_le, ?_, ?_, ?_, ?_⟩
  · change (∑ i, ‖c * e.coefficient i‖) ≤ ‖c‖ * C
    simp only [norm_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h.coefficient_le (norm_nonneg c)
  · intro i s k x
    exact h.factor_bound i s k (r * x)
  · intro i s k
    have hmul : LipschitzWith ‖r‖₊ (fun x : ℝ => r * x) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simp only [Real.dist_eq, ← mul_sub, abs_mul, coe_nnnorm, Real.norm_eq_abs, le_refl]
    exact (h.lipschitz i s k).comp hmul
  · intro i s k x hx
    apply h.support
    rw [abs_mul, abs_of_pos hr]
    exact (div_le_iff₀ hr).mp hx |>.trans_eq (mul_comm _ _)

theorem rescale_integerEval (e : ScalarSiteExpansion.{u,v} S) (c : ℂ) (M N : ℕ)
    (hN : 0 < N) (y : S → ℤ) :
    (e.rescale c ((N : ℝ) / M)).integerEval N y = c * e.integerEval M y := by
  rw [integerEval, rescale_eval, integerEval]
  congr 2
  funext s
  have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  simp only [div_eq_mul_inv]
  calc
    _ = ((N : ℝ) * (N : ℝ)⁻¹) * ((y s : ℝ) * (M : ℝ)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hN0, one_mul]

theorem rescale_integer_error (e : ScalarSiteExpansion.{u,v} S) (M N d : ℕ)
    (hM : 0 < M) (hN : 0 < N) (y : S → ℤ) (p ε : ℝ)
    (he : ‖(((M : ℝ) ^ d * p : ℝ) : ℂ) - e.integerEval M y‖ ≤ ε) :
    ‖(((N : ℝ) ^ d * p : ℝ) : ℂ) -
      (e.rescale (((N : ℝ) / M) ^ d : ℂ) ((N : ℝ) / M)).integerEval N y‖ ≤
        ((N : ℝ) / M) ^ d * ε := by
  rw [rescale_integerEval e _ M N hN]
  have hM0 : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  have hr : ((N : ℝ) / M) * M = N := div_mul_cancel₀ _ hM0
  have hv : ((N : ℝ) / M) ^ d * ((M : ℝ) ^ d * p) = (N : ℝ) ^ d * p := by
    rw [← mul_assoc, ← mul_pow, hr]
  have hvC : (((N : ℝ) ^ d * p : ℝ) : ℂ) =
      (((N : ℝ) / M) ^ d : ℂ) * (((M : ℝ) ^ d * p : ℝ) : ℂ) := by
    exact_mod_cast hv.symm
  rw [hvC, ← mul_sub, norm_mul]
  have hn : ‖(((N : ℝ) / M) ^ d : ℂ)‖ = ((N : ℝ) / M) ^ d := by
    rw [norm_pow]
    norm_cast
  rw [hn]
  exact mul_le_mul_of_nonneg_left he (by positivity)

end Erdos3.ScalarSiteExpansion

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical

attribute [local instance] ScalarSiteExpansion.termFinite

universe u v w

variable {A : Type u} {S : Type v} [Fintype A] [Fintype S]
variable (e : A → ScalarSiteExpansion.{v,w} S)

noncomputable def siteFamilyCoefficient (k : ∀ a, (e a).Term) : ℂ :=
  ∏ a, (e a).coefficient (k a)

noncomputable def siteFamilyFactor (k : ∀ a, (e a).Term) (s : S)
    (r : ∀ a, ZMod ((e a).period (k a))) (x : A → ℝ) : ℂ :=
  ∏ a, (e a).factor (k a) s (r a) (x a)

noncomputable def siteFamilyEval (y : S → A → ℤ) (x : S → A → ℝ) : ℂ :=
  ∑ k, siteFamilyCoefficient e k * ∏ s,
    siteFamilyFactor e k s (fun a => (y s a : ZMod ((e a).period (k a)))) (x s)

theorem siteFamilyEval_eq (y : S → A → ℤ) (x : S → A → ℝ) :
    siteFamilyEval e y x = ∏ a, (e a).eval (fun s => y s a) (fun s => x s a) := by
  symm
  exact finite_site_product_expansion (fun a => (e a).coefficient)
    (fun a k s => (e a).factor k s (y s a : ZMod ((e a).period k)) (x s a))

variable {T D C H : A → ℝ} {L : ℝ≥0}
variable (h : ∀ a, (e a).Bounds (T a) (D a) (C a) L (H a))

include h in
omit [Fintype S] in
theorem siteFamily_card_le : (Fintype.card (∀ a, (e a).Term) : ℝ) ≤ ∏ a, T a := by
  rw [Fintype.card_pi, Nat.cast_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun a _ => (h a).card_le)

include h in
omit [Fintype S] in
theorem siteFamily_coefficient_le : (∑ k, ‖siteFamilyCoefficient e k‖) ≤ ∏ a, C a :=
  finite_site_product_coefficient_norm_le (fun a => (e a).coefficient) C
    (fun a => (h a).coefficient_le)

include h in
omit [Fintype S] in
theorem siteFamilyFactor_bounds (k : ∀ a, (e a).Term) (s : S)
    (r : ∀ a, ZMod ((e a).period (k a))) :
    (∀ x, ‖siteFamilyFactor e k s r x‖ ≤ 1) ∧
      LipschitzWith (Fintype.card A * L) (siteFamilyFactor e k s r) := by
  exact finite_site_axis_product_lipschitz (fun a => (e a).factor (k a) s (r a)) L
    (fun a => (h a).lipschitz (k a) s (r a)) (fun a => (h a).factor_bound (k a) s (r a))

include h in
omit [Fintype S] in
theorem siteFamilyFactor_support (k : ∀ a, (e a).Term) (s : S)
    (r : ∀ a, ZMod ((e a).period (k a))) (x : A → ℝ)
    (hx : ∃ a, H a ≤ |x a|) : siteFamilyFactor e k s r x = 0 := by
  obtain ⟨a, ha⟩ := hx
  exact Finset.prod_eq_zero (Finset.mem_univ a) ((h a).support (k a) s (r a) (x a) ha)

theorem siteFamily_approximation (y : S → A → ℤ) (x : S → A → ℝ) (g : A → ℂ)
    (N : ℕ) (hcard : Fintype.card A ≤ N) {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ)
    (hg : ∀ a, ‖g a‖ ≤ B)
    (he : ∀ a, ‖g a - (e a).eval (fun s => y s a) (fun s => x s a)‖ ≤
      uniformProductAccuracy N B δ) :
    ‖(∏ a, g a) - siteFamilyEval e y x‖ ≤ δ := by
  exact finite_site_product_approximation (fun a => (e a).coefficient)
    (fun a k s => (e a).factor k s (y s a : ZMod ((e a).period k)) (x s a))
    g N hcard hB hδ hg he

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical NNReal

variable {A S : Type*} [Fintype A] (e : A → ScalarSiteExpansion S)

noncomputable def commonSitePeriod (k : ∀ a, (e a).Term) : ℕ := ∏ a, (e a).period (k a)

theorem commonSitePeriod_dvd (k : ∀ a, (e a).Term) (a : A) :
    (e a).period (k a) ∣ commonSitePeriod e k :=
  Finset.dvd_prod_of_mem _ (Finset.mem_univ a)

theorem commonSitePeriod_pos {T V C H : A → ℝ} {L : ℝ≥0}
    (he : ∀ a, (e a).Bounds (T a) (V a) (C a) L (H a)) (k : ∀ a, (e a).Term) :
    0 < commonSitePeriod e k :=
  Finset.prod_pos (fun a _ => (he a).period_pos (k a))

theorem commonSitePeriod_le_pow {T V C H : A → ℝ} {L : ℝ≥0}
    (he : ∀ a, (e a).Bounds (T a) (V a) (C a) L (H a))
    {D : ℝ} (hD : ∀ a, V a ≤ D) (k : ∀ a, (e a).Term) :
    (commonSitePeriod e k : ℝ) ≤ D ^ Fintype.card A := by
  rw [commonSitePeriod, Nat.cast_prod]
  calc
    _ ≤ ∏ _a : A, D := Finset.prod_le_prod₀ (fun a _ => Nat.cast_nonneg _)
      (fun a _ => ((he a).period_le (k a)).trans (hD a))
    _ = _ := by simp only [Finset.prod_const, Finset.card_univ]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical

attribute [local instance] ScalarSiteExpansion.termFinite

variable {A D S : Type*} [Fintype A] [Fintype D]

def scaledSiteCoordinates (selected : A → D) (scale : A → ℝ) (x : D → ℝ) : A → ℝ :=
  fun a => scale a * x (selected a)

theorem scaledSiteCoordinates_lipschitz (selected : A → D) (scale : A → ℝ)
    (Q : ℝ≥0) (hQ : ∀ a, |scale a| ≤ Q) :
    LipschitzWith Q (scaledSiteCoordinates selected scale) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  apply (dist_pi_le_iff (by positivity)).mpr
  intro a
  change |scale a * x (selected a) - scale a * y (selected a)| ≤ _
  rw [← mul_sub, abs_mul]
  exact (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y (selected a)) (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (hQ a) dist_nonneg)

variable (e : A → ScalarSiteExpansion S) (selected : A → D) (scale : A → ℝ)

noncomputable def scaledSiteFamilyFactor (k : ∀ a, (e a).Term) (s : S)
    (r : ∀ a, ZMod ((e a).period (k a))) (x : D → ℝ) : ℂ :=
  siteFamilyFactor e k s r (scaledSiteCoordinates selected scale x)

theorem scaledSiteFamilyFactor_bounds {T V C H : A → ℝ} {L : ℝ≥0}
    (h : ∀ a, (e a).Bounds (T a) (V a) (C a) L (H a))
    (Q : ℝ≥0) (hQ : ∀ a, |scale a| ≤ Q)
    (k : ∀ a, (e a).Term) (s : S) (r : ∀ a, ZMod ((e a).period (k a))) :
    (∀ x, ‖scaledSiteFamilyFactor e selected scale k s r x‖ ≤ 1) ∧
      LipschitzWith ((Fintype.card A * L) * Q) (scaledSiteFamilyFactor e selected scale k s r) := by
  have hf := siteFamilyFactor_bounds e h k s r
  exact ⟨fun x => hf.1 _, hf.2.comp (scaledSiteCoordinates_lipschitz selected scale Q hQ)⟩

omit [Fintype D] in
theorem scaledSiteFamilyFactor_support {T V C H : A → ℝ} {L : ℝ≥0}
    (h : ∀ a, (e a).Bounds (T a) (V a) (C a) L (H a))
    (hscale : ∀ a, 0 < scale a) (k : ∀ a, (e a).Term) (s : S)
    (r : ∀ a, ZMod ((e a).period (k a))) (x : D → ℝ)
    (hx : ∃ a, H a / scale a ≤ |x (selected a)|) :
    scaledSiteFamilyFactor e selected scale k s r x = 0 := by
  obtain ⟨a, ha⟩ := hx
  apply siteFamilyFactor_support e h k s r _
  refine ⟨a, ?_⟩
  change H a ≤ |scale a * x (selected a)|
  rw [abs_mul, abs_of_pos (hscale a)]
  exact (div_le_iff₀' (hscale a)).mp ha

omit [Fintype D] in
theorem scaledSiteFamilyFactor_eval [Fintype S]
    (y : S → A → ℤ) (x : S → D → ℝ) :
    (∑ k, siteFamilyCoefficient e k * ∏ s, scaledSiteFamilyFactor e selected scale k s
      (fun a => (y s a : ZMod ((e a).period (k a)))) (x s)) =
      siteFamilyEval e y (fun s => scaledSiteCoordinates selected scale (x s)) := rfl

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

attribute [local instance] ScalarSiteExpansion.termFinite

theorem ScalarSiteExpansion.eval_eq_zero_of_large {S : Type*} [Fintype S]
    (e : ScalarSiteExpansion S) {H : ℝ}
    (he : ∀ i s r x, H ≤ |x| → e.factor i s r x = 0)
    (y : S → ℤ) (x : S → ℝ) (s : S) (hs : H ≤ |x s|) : e.eval y x = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rw [Finset.prod_eq_zero (Finset.mem_univ s) (he i s _ _ hs), mul_zero]

variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def reconstructedSiteEval (rows : Finset (Finset α))
    (e : ScalarSiteExpansion (Finset α)) (N : ℕ) (z : rows → ℤ) : ℂ :=
  e.integerEval N (integerBooleanSitesFromRows rows z)

theorem reconstructedSiteEval_zero_off_window (rows : Finset (Finset α))
    (e : ScalarSiteExpansion (Finset α)) {N d : ℕ} (hN : 0 < N)
    (hrows : ∀ t ∈ rows, t.card ≤ d) {H K : ℝ} (hH : 0 ≤ H)
    (hK : (2 : ℝ) ^ d * H ≤ K)
    (he : ∀ i s r x, H ≤ |x| → e.factor i s r x = 0)
    (z : rows → ℤ) (hz : z ∉ naturalScaleIntegerWindow rows K N) :
    reconstructedSiteEval rows e N z = 0 := by
  by_contra hg
  apply hz
  apply mem_naturalScaleIntegerWindow_of_bound
  intro t
  let y := integerBooleanSitesFromRows rows z
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hy (s : Finset α) : |(y s : ℝ)| ≤ H * N := by
    have hs : |(y s : ℝ) / N| < H := lt_of_not_ge (fun h => hg
      (e.eval_eq_zero_of_large he y (fun s => (y s : ℝ) / N) s h))
    rw [abs_div, abs_of_pos hNr] at hs
    exact (div_le_iff₀ hNr).mp hs.le
  have hc := integer_boolean_coefficient_degree_bound y t.val
    (hrows t.val t.property) hH hNr.le hy
  rw [integerBooleanSitesFromRows_coefficient_mem] at hc
  exact hc.trans ((mul_assoc (2 ^ d) H (N : ℝ)).symm.le.trans
    (mul_le_mul_of_nonneg_right hK hNr.le))

end Erdos3

end

section

namespace Erdos3.ScalarSiteExpansion
open scoped BigOperators NNReal Classical
universe u v
variable {S : Type u} [Fintype S]

noncomputable def atCeilScale (e : ScalarSiteExpansion.{u,v} S) (K d : ℕ) (γ : ℝ) :
    ScalarSiteExpansion.{u,v} S :=
  e.rescale (((⌈γ * (K : ℝ)⌉₊ : ℝ) / K) ^ d : ℂ) ((⌈γ * (K : ℝ)⌉₊ : ℝ) / K)

theorem atCeilScale_bounds (e : ScalarSiteExpansion.{u,v} S) (K d : ℕ) {γ T D C H : ℝ} {L : ℝ≥0}
    (hK : 0 < K) (hγ : 0 < γ) (hC : 0 ≤ C) (hH : 0 ≤ H) (he : e.Bounds T D C L H) :
    (e.atCeilScale K d γ).Bounds T D ((γ + 1) ^ d * C)
      (L * Real.toNNReal (γ + 1)) (H * γ⁻¹) := by
  obtain ⟨hN, hlo, hhi, hinv⟩ := ceilGridScale_ratio_bounds K hK hγ
  let r : ℝ := (⌈γ * (K : ℝ)⌉₊ : ℝ) / K
  have hr : 0 < r := div_pos (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr hK)
  have hnorm : ‖(r ^ d : ℂ)‖ = r ^ d := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hLip : ‖r‖₊ ≤ Real.toNNReal (γ + 1) := by
    apply NNReal.coe_le_coe.mp
    simpa only [coe_nnnorm, Real.norm_eq_abs, abs_of_pos hr,
      Real.coe_toNNReal (γ + 1) (by positivity : 0 ≤ γ + 1)] using hhi
  have hsupport : H / r ≤ H * γ⁻¹ := by
    have hi : r⁻¹ ≤ γ⁻¹ := by simpa only [r, inv_div] using hinv
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hi hH
  have heq : e.atCeilScale K d γ = e.rescale (r ^ d : ℂ) r := by
    simp only [atCeilScale, r, Complex.ofReal_div, Complex.ofReal_natCast]
  rw [heq]
  apply (rescale_bounds e he (r ^ d : ℂ) hr).mono le_rfl le_rfl _ _ hsupport
  · rw [hnorm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hhi d) hC
  · exact mul_le_mul_of_nonneg_left hLip (show 0 ≤ L from zero_le)

theorem atCeilScale_integer_error (e : ScalarSiteExpansion.{u,v} S) (K d : ℕ) {γ : ℝ}
    (hK : 0 < K) (hγ : 0 < γ) (y : S → ℤ) (p : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (he : ‖(((K : ℝ) ^ d * p : ℝ) : ℂ) - e.integerEval K y‖ ≤ ε) :
    ‖(((⌈γ * (K : ℝ)⌉₊ : ℝ) ^ d * p : ℝ) : ℂ) -
      (e.atCeilScale K d γ).integerEval ⌈γ * (K : ℝ)⌉₊ y‖ ≤ (γ + 1) ^ d * ε := by
  obtain ⟨hN, _, hhi, _⟩ := ceilGridScale_ratio_bounds K hK hγ
  exact (rescale_integer_error e K ⌈γ * (K : ℝ)⌉₊ d hK hN y p ε he).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hhi d) hε)

end Erdos3.ScalarSiteExpansion

end

section

namespace Erdos3

open scoped BigOperators Classical NNReal

variable {X A V : Type*} [Fintype X] [Fintype A]
variable (spatialPeriod : ℕ) (q : X → ℕ) (e : A → ScalarSiteExpansion V)
variable (k : ∀ a, (e a).Term) (idealPeriod : ℕ)

noncomputable def siteTwistCommonModulus : ℕ :=
  residueRefinedPeriod spatialPeriod q * commonSitePeriod e k * idealPeriod

theorem siteTwistCommonModulus_pos (hs : 0 < spatialPeriod) (hq : ∀ x, 0 < q x)
    (hg : ∀ a, 0 < (e a).period (k a)) (hi : 0 < idealPeriod) :
    0 < siteTwistCommonModulus spatialPeriod q e k idealPeriod :=
  Nat.mul_pos (Nat.mul_pos (residueRefinedPeriod_pos hs q hq)
    (Finset.prod_pos (fun a _ => hg a))) hi

theorem siteTwistCommonModulus_spatial_dvd (x : X) :
    q x * spatialPeriod ∣ siteTwistCommonModulus spatialPeriod q e k idealPeriod :=
  ((stride_mul_dvd_residueRefinedPeriod spatialPeriod q x).trans
    (dvd_mul_right (residueRefinedPeriod spatialPeriod q) (commonSitePeriod e k))).trans
      (dvd_mul_right _ idealPeriod)

theorem siteTwistCommonModulus_grid_dvd (a : A) :
    (e a).period (k a) ∣ siteTwistCommonModulus spatialPeriod q e k idealPeriod :=
  ((commonSitePeriod_dvd e k a).trans
    (dvd_mul_left (commonSitePeriod e k) (residueRefinedPeriod spatialPeriod q))).trans
      (dvd_mul_right _ idealPeriod)

theorem siteTwistCommonModulus_ideal_dvd :
    idealPeriod ∣ siteTwistCommonModulus spatialPeriod q e k idealPeriod :=
  dvd_mul_left idealPeriod _

theorem siteTwistCommonModulus_exp_bound {ES EQ EG EI : ℝ}
    (hs : (spatialPeriod : ℝ) ≤ Real.exp ES)
    (hq : ∀ x, (q x : ℝ) ≤ Real.exp EQ)
    (hg : ∀ a, ((e a).period (k a) : ℝ) ≤ Real.exp EG)
    (hi : (idealPeriod : ℝ) ≤ Real.exp EI) :
    (siteTwistCommonModulus spatialPeriod q e k idealPeriod : ℝ) ≤
      Real.exp (ES + Fintype.card X * EQ + Fintype.card A * EG + EI) := by
  have hgrid : (commonSitePeriod e k : ℝ) ≤ Real.exp (Fintype.card A * EG) := by
    calc
      _ = ∏ a, ((e a).period (k a) : ℝ) := by rw [commonSitePeriod, Nat.cast_prod]
      _ ≤ ∏ _a : A, Real.exp EG := Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun a _ => hg a)
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Real.exp_nat_mul]
  have hspatial := residueRefinedPeriod_exp_bound spatialPeriod q hs hq
  have hprod := mul_le_mul (mul_le_mul hspatial hgrid (Nat.cast_nonneg _) (Real.exp_pos _).le)
    hi (Nat.cast_nonneg _) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  simpa only [siteTwistCommonModulus, Nat.cast_mul, Real.exp_add] using hprod

namespace BooleanCubeKernel

variable {K α : Type*} [Fintype K] [Fintype α]
variable (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
variable (residue : Option K × X → ℤ) (q : X → ℕ)
variable (b : ℝ) (r : ℝ≥0) {spatialPeriod M : ℕ}
variable (hM : ∀ x, q x * spatialPeriod ∣ M)
variable (t : X → SpatialSiteLabel α spatialPeriod b r) (s : Finset α)

noncomputable def physicalResidueSpatialMaskMod (u : X → ZMod M) : ℂ :=
  starVertexSiteFactor (fun i u => ∏ x,
    if ZMod.castHom (hM x) (ZMod (q x * spatialPeriod)) (u x) =
      ((physicalCubeVertexValue (physicalCubeRootDifferences root D base residue)
        (spatialStarVertex i) x + (q x : ℤ) * (((t x).1 i).val : ℤ) : ℤ) : ZMod (q x * spatialPeriod))
    then (1 : ℂ) else 0) s u

theorem physicalResidueSpatialMaskMod_eval (u : X → ℤ) :
    physicalResidueSpatialMaskMod root D base residue q b r hM t s (fun x => (u x : ZMod M)) =
      physicalResidueSpatialMask root D base residue q b r t s u := by
  simp only [physicalResidueSpatialMaskMod, physicalResidueSpatialMask, starVertexSiteFactor,
    residueSiteIndicator, map_intCast, apply_ite, Complex.ofReal_one, Complex.ofReal_zero]

theorem physicalResidueSpatialMaskMod_norm (u : X → ZMod M) :
    ‖physicalResidueSpatialMaskMod root D base residue q b r hM t s u‖ ≤ 1 := by
  apply starVertexSiteFactor_bound
  intro i v
  rw [norm_prod]
  apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro x _
  split_ifs <;> simp

end BooleanCubeKernel
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedSupportedSiteApproximation
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators Classical

theorem real_coordinate_support_add {J : Type*} (z center : J → ℤ) {H C K : ℝ}
    (hz : ∀ j, |(z j : ℝ) - center j| ≤ H * K)
    (hc : ∀ j, |(center j : ℝ)| ≤ C * K) :
    ∀ j, |(z j : ℝ)| ≤ (H + C) * K := by
  intro j
  calc
    _ = |((z j : ℝ) - center j) + center j| := by congr 1; ring
    _ ≤ |(z j : ℝ) - center j| + |(center j : ℝ)| := abs_add_le _ _
    _ ≤ H * K + C * K := add_le_add (hz j) (hc j)
    _ = _ := by ring

theorem pmf_bind_zero_of_support {X Y : Type*} (p : PMF X) (q : X → PMF Y) (z : Y)
    (hz : ∀ x ∈ p.support, q x z = 0) : p.bind q z = 0 := by
  rw [PMF.bind_apply]
  apply ENNReal.tsum_eq_zero.mpr
  intro x
  by_cases hx : p x = 0
  · rw [hx, zero_mul]
  · rw [hz x hx, mul_zero]

theorem pmf_integral_zero_of_support {X : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : PMF X) (f : X → ℂ) (hf : ∀ x ∈ p.support, f x = 0) :
    (∫ x, f x ∂p.toMeasure) = 0 := by
  calc
    _ = ∫ x in p.support, f x ∂p.toMeasure := by rw [p.restrict_toMeasure_support]
    _ = 0 := integral_eq_zero_of_ae
      ((ae_restrict_mem p.support_countable.measurableSet).mono (fun x hx => hf x hx))

theorem weightedModeratePlateauApproximation_zero_off_window
    {B I : Type*} [Fintype B] [Fintype I] [DecidableEq I] {n K M : ℕ} [NeZero M]
    (c : B → NormalizedScalarCubeSource Empty) (s : B → Fin n → NormalizedScalarCubeSource I)
    (offset : B → ℤ) (hK : 0 < K) (H C : ℝ)
    (rows : Finset (Finset I)) (shift z : rows → ℤ) (F : Finset (rows → Fin M))
    (hshift : ∀ t, |(shift t : ℝ)| ≤ C * K)
    (hz : ¬∀ t, |(z t : ℝ)| ≤ (H + 1 / 4 + C) * K) :
    weightedModeratePlateauApproximation c s offset K H rows shift z F = 0 := by
  have hχ : normalizedSupportPlateau H (fun t => ((z t : ℝ) - shift t) / K) = 0 := by
    by_contra hχ
    exact hz (real_coordinate_support_add z shift
      (normalizedSupportPlateau_grid_support hK shift z hχ) hshift)
  simp only [weightedModeratePlateauApproximation, hχ, Complex.ofReal_zero, zero_mul]

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]

noncomputable def allocatedNaturalConstantRadius (j : Fin m) (i : Fin (n j)) : ℝ :=
  2 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B j i) : ℝ) + 1)

noncomputable def allocatedNaturalSupportRadius (α : Type*) [Fintype α]
    (j : Fin m) (i : Fin (n j)) : ℝ :=
  blockJetScaleBound (Fintype.card α) (j.val + 1) (Fintype.card (B ⟨j, Sum.inr i⟩)) 4 +
    1 / 4 + allocatedNaturalConstantRadius (G := G) B j i

omit [Fintype G] [∀ j, Fintype (I j)] in
theorem allocatedNaturalSupportRadius_nonneg (α : Type*) [Fintype α]
    (j : Fin m) (i : Fin (n j)) : 0 ≤ allocatedNaturalSupportRadius (G := G) B α j i := by
  have h := blockJetScaleBound_nonneg (Fintype.card α) (j.val + 1)
    (Fintype.card (B ⟨j, Sum.inr i⟩)) (by norm_num : (0 : ℝ) ≤ 4)
  unfold allocatedNaturalSupportRadius allocatedNaturalConstantRadius
  positivity

variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ) (j : Fin m) (i : Fin (n j))
variable (hactive : S.value ^ (j.val + 1) < basisAxisScale (basis j) i)

local notation "scale" => allocatedPrincipalGridScale (G := G) B U basis (R := R) j i
local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))
local notation "constantLaw" => allocatedLayerIntegerPMFs B U basis hR hσ S j i
  (principalCoefficientChoice (G := G) (layerSamplerDegree I n) (Sigma.mk j (Sum.inr i)) none)
local notation "constantRadius" => allocatedNaturalConstantRadius (G := G) B j i

include hactive in
theorem allocatedNaturalConstantLaw_bound (c : ℤ) (hc : c ∈ (constantLaw).support) :
    |(c : ℝ)| ≤ constantRadius * scale := by
  change c ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S j i (constantCoefficientSlot _ _)).support at hc
  rw [allocatedLayerIntegerPMFs_constant B U basis hR hσ S j i] at hc
  have hk : (0 : ℝ) < basisAxisScale (basis j) i := Nat.cast_pos.mpr (basisAxisScale_pos (basis j) i)
  have hb := constantIntegerPMF_support (basisAxisScale (basis j) i) (R j / 4) hk
    (div_pos (hR j) (by norm_num)) hc
  have hdiv : |(c : ℝ) / basisAxisScale (basis j) i| ≤ R j / 4 := by linarith [hR j]
  rw [abs_div, abs_of_pos hk] at hdiv
  have he : R j / 4 = constantRadius * gamma := by
    unfold allocatedNaturalConstantRadius principalProfileSize
    field_simp
    ring
  calc
    |(c : ℝ)| ≤ (R j / 4) * basisAxisScale (basis j) i := (div_le_iff₀ hk).mp hdiv
    _ = constantRadius * (gamma * basisAxisScale (basis j) i) := by rw [he]; ring
    _ ≤ constantRadius * scale := mul_le_mul_of_nonneg_left
      (allocatedPrincipalGridScale_bounds B U basis hR S j i hactive).1
      (by unfold allocatedNaturalConstantRadius; positivity)

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] in
include hactive in
theorem allocatedNaturalConstantShift_bound (c : ℤ) (hc : c ∈ (constantLaw).support)
    (t : Finset α) :
    |((booleanCoefficient (fun _ : Finset α => c) t : ℤ) : ℝ)| ≤ constantRadius * scale := by
  rw [booleanCoefficient_const]
  split_ifs
  · exact allocatedNaturalConstantLaw_bound B U basis hR hσ S j i hactive c hc
  · simp only [Int.cast_zero, abs_zero]
    unfold allocatedNaturalConstantRadius
    positivity

variable (q : ℕ) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hq : 0 < q) (hsize : (Fintype.card α + 1) * q ≤ S.value)

local notation "sources" => allocatedActiveResidueSources B U basis S j i hactive q hq r hsize
local notation "csource" => allocatedPrincipalNormalizedSource B U basis hR S j i hactive
local notation "radius" => allocatedNaturalSupportRadius (G := G) B α j i
local notation "principalRadius" => blockJetScaleBound (Fintype.card α) (j.val + 1)
  (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 4

include hactive hq hsize in
theorem allocatedNaturalPhysicalPoint_zero_off_window
    [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)]
    (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ j.val + 1)
    (x : G → IntegerScalarCubeBox α S.value) (z : rows → ℤ)
    (hz : ¬∀ t, |(z t : ℝ)| ≤ radius * scale) :
    allocatedSupportedPhysicalGridPMF B U basis hR hσ S q r hcell j i rows x z = 0 := by
  unfold allocatedSupportedPhysicalGridPMF
  rw [allocatedSupportedResidueJetPMF_constant_mixture B U basis hR hσ S q r hcell j i hgrid rows x]
  apply pmf_bind_zero_of_support
  intro c hc
  apply weightedModeratePMF_zero_off_scaled_support (fun _ : B ⟨j, Sum.inr i⟩ => csource)
    sources (fun _ => 0) (by norm_num : (0 : ℝ) ≤ 4)
    (allocatedActiveResidueSources_natural_volume B U basis hR S q r j i hactive hq hsize)
    rows hrows (fun t => booleanCoefficient (fun _ : Finset α => c) t) z
    (allocatedSupportedResidueJetPMF B U basis hR hσ S q r hcell j i rows _)
    (allocatedSupportedResidueJetPMF_source B U basis hR hσ S q r hcell j i hactive hq hsize rows _)
  intro hrelative
  apply hz
  have hglobal := real_coordinate_support_add z (fun t => booleanCoefficient (fun _ : Finset α => c) t)
    hrelative (fun t => allocatedNaturalConstantShift_bound B U basis hR hσ S j i hactive c hc (t : Finset α))
  intro t
  apply (hglobal t).trans
  change (principalRadius + constantRadius) * (scale : ℝ) ≤
    (principalRadius + 1 / 4 + constantRadius) * (scale : ℝ)
  gcongr
  norm_num

theorem allocatedNaturalPlateau_zero_off_window
    (M : ℕ) [NeZero M] (rows : Finset (Finset α)) (z : rows → ℤ) (F : Finset (rows → Fin M))
    (hz : ¬∀ t, |(z t : ℝ)| ≤ radius * scale) :
    allocatedConstantPlateauApproximation B U basis hR hσ S q r j i hactive hq hsize M rows z F = 0 := by
  unfold allocatedConstantPlateauApproximation
  apply pmf_integral_zero_of_support
  intro c hc
  exact weightedModeratePlateauApproximation_zero_off_window
    (fun _ : B ⟨j, Sum.inr i⟩ => csource) sources (fun _ => 0)
    (allocatedPrincipalGridScale_pos B U basis hR S j i hactive) principalRadius constantRadius
    rows (fun t => booleanCoefficient (fun _ : Finset α => c) t) z F
    (fun t => allocatedNaturalConstantShift_bound B U basis hR hσ S j i hactive c hc (t : Finset α)) hz

theorem allocatedBudgetedPlateau_zero_off_window (P ε : ℝ)
    (M : ℕ) [NeZero M] (rows : Finset (Finset α)) (z : rows → ℤ)
    (hz : ¬∀ t, |(z t : ℝ)| ≤ radius * scale) :
    allocatedBudgetedPlateauApproximation B U basis hR hσ S q r j i hactive hq hsize P ε M rows z = 0 :=
  allocatedNaturalPlateau_zero_off_window B U basis hR hσ S j i hactive q r hq hsize M rows z _ hz

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def allocatedNaturalSiteRadius (j : Fin m) (i : Fin (n j))
    (rows : Finset (Finset α)) : ℝ :=
  rows.card * allocatedNaturalSupportRadius (G := G) B α j i

omit [Fintype G] [∀ j, Fintype (I j)] [DecidableEq α] in
theorem allocatedNaturalSiteRadius_nonneg (j : Fin m) (i : Fin (n j))
    (rows : Finset (Finset α)) : 0 ≤ allocatedNaturalSiteRadius (G := G) B j i rows :=
  mul_nonneg (Nat.cast_nonneg _) (allocatedNaturalSupportRadius_nonneg B α j i)

variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable (j : Fin m) (i : Fin (n j))
variable (hactive : S.value ^ (j.val + 1) < basisAxisScale (basis j) i)
variable (q : ℕ) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hq : 0 < q) (hsize : (Fintype.card α + 1) * q ≤ S.value)

local notation "scale" => allocatedPrincipalGridScale (G := G) B U basis (R := R) j i

include hactive hq hsize in
theorem allocatedNaturalPhysicalSites_bound
    [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)]
    (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ j.val + 1)
    (x : G → IntegerScalarCubeBox α S.value) (y : Finset α → ℤ)
    (hy : ∀ t ∉ rows, booleanCoefficient y t = 0)
    (hmass : allocatedSupportedPhysicalGridPMF B U basis hR hσ S q r hcell j i rows x
      (fun t => booleanCoefficient y t) ≠ 0) :
    ∀ s, |(y s : ℝ) / scale| ≤ allocatedNaturalSiteRadius (G := G) B j i rows := by
  have hcoeff : ∀ t : rows, |((booleanCoefficient y t : ℤ) : ℝ)| ≤
      allocatedNaturalSupportRadius (G := G) B α j i * scale := by
    by_contra hn
    exact hmass (allocatedNaturalPhysicalPoint_zero_off_window B U basis hR hσ S j i hactive q r hq hsize
      hcell hgrid rows hrows x (fun t => booleanCoefficient y t) hn)
  intro s
  exact integer_boolean_sites_bound y rows hy
    (allocatedNaturalSupportRadius_nonneg B α j i)
    (Nat.cast_pos.mpr (allocatedPrincipalGridScale_pos B U basis hR S j i hactive))
    (fun t ht => hcoeff ⟨t, ht⟩) s

include hactive hq hsize in
theorem allocatedNaturalPhysicalSites_zero_off_box
    [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)]
    (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ j.val + 1)
    (x : G → IntegerScalarCubeBox α S.value) (y : Finset α → ℤ)
    (hy : ∀ t ∉ rows, booleanCoefficient y t = 0)
    (hlarge : ∃ s, allocatedNaturalSiteRadius (G := G) B j i rows < |(y s : ℝ) / scale|) :
    allocatedSupportedPhysicalGridPMF B U basis hR hσ S q r hcell j i rows x
      (fun t => booleanCoefficient y t) = 0 := by
  by_contra hmass
  obtain ⟨s, hs⟩ := hlarge
  exact (not_lt_of_ge (allocatedNaturalPhysicalSites_bound B U basis hR hσ S j i hactive q r hq hsize
    hcell hgrid rows hrows x y hy hmass s)) hs

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (q : ℕ) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (j : Fin m) (i : Fin (n j))
variable (hactive : S.value ^ (j.val + 1) < basisAxisScale (basis j) i)
variable (hq : 0 < q) (hsize : (Fintype.card α + 1) * q ≤ S.value)
variable {M : ℕ} [NeZero M] (rows : Finset (Finset α)) (P ε : ℝ)

local notation "scale" => allocatedPrincipalGridScale (G := G) B U basis (R := R) j i
local notation "torus" => allocatedGridTorusFactor B α (Sigma.mk j i)
local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))
local notation "bias" => positiveModerateRetainedBias j.val rows.card ((layerTailDegree m + 2) * rows.card)
  P (torus : ℝ) ((2 * (torus : ℝ)) ^ rows.card) ε
local notation "spectrum" => positiveModerateSpectrumCover rows M j.val P (torus : ℝ) S.value bias
local notation "cap" => allocatedGridPointCap B P (Sigma.mk j i) rows
local notation "freq" => Real.toNNReal (positiveRetainedFrequencyBound j.val rows.card P (torus : ℝ) bias)
local notation "chartRatio" => allocatedPrincipalChartRatio (G := G) B U basis (R := R) j i
local notation "supportRadius" => allocatedNaturalSiteRadius (G := G) B j i rows

include hactive hq hsize in
theorem exists_allocated_supported_site_approximation
    [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)]
    (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    (hgamma : gamma ≤ S.value) (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hcP : scalarCubePrimitiveEnvelope Empty L 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α L 1 0 q ≤ P)
    (hM : M = torus * scale) (hrows : ∀ t ∈ rows, t.card ≤ j.val + 1)
    (hB : positiveModerateSpectrumBlockCount j.val rows.card ((layerTailDegree m + 2) * rows.card) ≤
      Fintype.card (B ⟨j, Sum.inr i⟩))
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    {δ Q : ℝ} (hδ : 0 < δ) (hQ : 0 ≤ Q)
    (hHQ : supportRadius + 1 / 4 ≤ Real.exp Q) (hδQ : (δ / (cap + 1))⁻¹ ≤ Real.exp Q)
    (hLQ : ((CircleFourier.characterLipConstant * (rows.card * freq) + 4) *
      (2 : ℝ≥0) ^ Fintype.card α : ℝ≥0) ≤ Real.exp Q) :
    ∃ D : (rows → Fin M) → ℕ, (∀ k, 0 < D k) ∧
      (∀ k ∈ spectrum, (D k : ℝ) ≤ positiveRetainedDenominatorBound j.val rows.card
        ((layerTailDegree m + 2) * rows.card) P (torus : ℝ) ((2 * (torus : ℝ)) ^ rows.card) bias) ∧
      ∃ N : spectrum → ℕ, (∀ k, (N k : ℝ) ≤ Real.exp (4 * Q + 8)) ∧
        (Fintype.card (PlateauSiteIndex α spectrum N) : ℝ) ≤
          (Finset.card spectrum) * Real.exp (Fintype.card (Finset α) * (4 * Q + 8)) ∧
        ∃ (β : PlateauSiteIndex α spectrum N → ℂ)
          (f : (k : PlateauSiteIndex α spectrum N) → Finset α → ZMod (D k.1) → ℝ → ℂ),
          (∑ k, ‖β k‖) ≤ cap * Real.exp (Fintype.card (Finset α) * (4 * Q + 8) + Q) ∧
          (∀ k u v z, ‖f k u v z‖ ≤ 1) ∧
          (∀ k u v, LipschitzWith (⟨Real.exp (1 + 6 * Q + 12), Real.exp_nonneg _⟩ + 4) (f k u v)) ∧
          (∀ k u v z, supportRadius + 1 / 4 ≤ |z| → f k u v z = 0) ∧
          ∀ (x : G → IntegerScalarCubeBox α S.value) (y : Finset α → ℤ),
            (∀ t ∉ rows, booleanCoefficient y t = 0) →
            (‖(((scale : ℝ) ^ rows.card *
                (allocatedSupportedPhysicalGridPMF B U basis hR hσ S q r hcell j i rows x
                  (fun t => booleanCoefficient y t)).toReal : ℝ) : ℂ) -
              ∑ k, β k * ∏ u, f k u (y u : ZMod (D k.1)) ((y u : ℝ) / scale)‖ ≤ ε + δ) ∧
            ‖(basisAxisScale (basis j) i : ℂ) ^ rows.card *
                ((allocatedSupportedPhysicalGridPMF B U basis hR hσ S q r hcell j i rows x
                  (fun t => booleanCoefficient y t)).toReal : ℂ) -
              ∑ k, ((chartRatio : ℂ) ^ rows.card * β k) * ∏ u,
                f k u (y u : ZMod (D k.1)) (chartRatio * ((y u : ℝ) / basisAxisScale (basis j) i))‖ ≤
              chartRatio ^ rows.card * (ε + δ) := by
  have hr : 0 ≤ supportRadius := allocatedNaturalSiteRadius_nonneg B j i rows
  obtain ⟨D, hD, hDb, N, hN, hcard, β, f, hβ, hf, hLf, he⟩ :=
    exists_allocated_physical_site_approximation B U basis hR hσ S q r j i hactive hq hsize rows P ε
      hcell hgrid hgamma L hL hcP hsP hM hrows hB hε hε1
      (H := supportRadius + 1 / 4) (by positivity) hδ hQ hHQ hδQ hLQ
  let g (k : PlateauSiteIndex α spectrum N) (u : Finset α) (v : ZMod (D k.1)) (z : ℝ) : ℂ :=
    scalarSupportPlateau supportRadius z * f k u v z
  refine ⟨D, hD, hDb, N, hN, hcard, β, g, hβ, ?_, ?_, ?_, ?_⟩
  · intro k u v z
    dsimp only [g]
    rw [norm_mul]
    exact (mul_le_mul (scalarSupportPlateau_norm _ _) (hf k u v z)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · intro k u v
    exact scalarSupportPlateau_mul_lipschitz supportRadius (f k u v) (hLf k u v) (hf k u v)
  · intro k u v z hz
    dsimp only [g]
    rw [scalarSupportPlateau_zero hz, zero_mul]
  · intro x y hy
    have hkeep :
        (((scale : ℝ) ^ rows.card *
          (allocatedSupportedPhysicalGridPMF B U basis hR hσ S q r hcell j i rows x
            (fun t => booleanCoefficient y t)).toReal : ℝ) : ℂ) ≠ 0 →
        ∀ u, scalarSupportPlateau supportRadius ((y u : ℝ) / scale) = 1 := by
      intro htarget u
      have hmass : allocatedSupportedPhysicalGridPMF B U basis hR hσ S q r hcell j i rows x
          (fun t => booleanCoefficient y t) ≠ 0 := by
        intro hz
        apply htarget
        simp only [hz, ENNReal.toReal_zero, mul_zero, Complex.ofReal_zero]
      exact scalarSupportPlateau_one hr
        (allocatedNaturalPhysicalSites_bound B U basis hR hσ S j i hactive q r hq hsize
          hcell hgrid rows hrows x y hy hmass u)
    have herr := finite_site_cutoff_error _ β
      (fun k u => f k u (y u : ZMod (D k.1)) ((y u : ℝ) / scale))
      (fun u => scalarSupportPlateau supportRadius ((y u : ℝ) / scale))
      (show 0 ≤ ε + δ by positivity) (fun u => scalarSupportPlateau_norm _ _) hkeep
      (fun hcut => (he x y (fun u => (scalarSupportPlateau_support _ _ (hcut u)).le)).1)
    refine ⟨herr, ?_⟩
    have ht := grid_site_normalization_error
      (K := (basisAxisScale (basis j) i : ℝ)) (N := (scale : ℝ))
      (Nat.cast_pos.mpr (basisAxisScale_pos (basis j) i))
      (Nat.cast_pos.mpr (allocatedPrincipalGridScale_pos_of_radius B U basis hR j i)) rows.card
      ((allocatedSupportedPhysicalGridPMF B U basis hR hσ S q r hcell j i rows x
        (fun t => booleanCoefficient y t)).toReal : ℂ)
      β (fun k u z => g k u (y u : ZMod (D k.1)) z) (fun u => (y u : ℝ))
      (by simpa only [g, Complex.ofReal_mul, Complex.ofReal_pow] using herr)
    simpa only [Complex.ofReal_natCast, allocatedPrincipalChartRatio] using ht

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ForecastInactiveFixedSupport
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical NNReal

universe uα

theorem exists_bounded_grid_site_expansion
    {α : Type uα} [Fintype α] [DecidableEq α]
    (rows : Finset (Finset α)) (p : PMF (rows → ℤ)) {K Kmax : ℕ}
    (hK : 0 < K) (hKmax : K ≤ Kmax) {H ε P : ℝ} (hH : 0 ≤ H)
    (hsupport : ∀ y : Finset α → ℤ, (∀ t ∉ rows, booleanCoefficient y t = 0) →
      p (fun t => booleanCoefficient y t) ≠ 0 → ∀ u, |(y u : ℝ) / K| ≤ H)
    (hε : 0 < ε) (hP : 0 ≤ P) (hHP : H + 1 / 4 ≤ Real.exp P)
    (hcap : (Kmax : ℝ) ^ rows.card ≤ Real.exp P)
    (hLip : ((rows.card * (2 * (Kmax : ℝ≥0) ^ 2) * (Kmax : ℝ≥0) ^ rows.card) *
      (2 : ℝ≥0) ^ Fintype.card α : ℝ≥0) ≤ Real.exp P)
    (hεP : ε⁻¹ ≤ Real.exp P) :
    ∃ e : ScalarSiteExpansion.{uα,uα} (Finset α),
      e.Bounds (Real.exp (Fintype.card (Finset α) * (4 * P + 8))) 1
        (Real.exp (Fintype.card (Finset α) * (4 * P + 8) + P))
        (⟨Real.exp (1 + 6 * P + 12), Real.exp_nonneg _⟩ + 4) (H + 1 / 4) ∧
      ∀ y : Finset α → ℤ, (∀ t ∉ rows, booleanCoefficient y t = 0) →
        ‖(((K : ℝ) ^ rows.card * (p (fun t => booleanCoefficient y t)).toReal : ℝ) : ℂ) -
          e.integerEval K y‖ ≤ ε := by
  let F (x : Finset α → Unit → ℝ) : ℂ :=
    integerRowMassInterpolation K p (selectedBooleanSiteRows () rows x)
  have hKreal : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hKnn : (1 : ℝ≥0) ≤ K := by exact_mod_cast hK
  have hmax : (K : ℝ≥0) ≤ Kmax := by exact_mod_cast hKmax
  have hF (x) : ‖F x‖ ≤ (Kmax : ℝ≥0) ^ rows.card := by
    dsimp only [F]
    rw [Complex.norm_real, Real.norm_of_nonneg (integerRowMassInterpolation_range hKreal.le p _).1]
    apply (integerRowMassInterpolation_range hKreal.le p _).2.trans
    simpa only [Fintype.card_coe, NNReal.coe_pow, NNReal.coe_natCast] using
      pow_le_pow_left₀ hKreal.le (show (K : ℝ) ≤ Kmax by exact_mod_cast hKmax) rows.card
  have hLF : LipschitzWith
      ((rows.card * (2 * (Kmax : ℝ≥0) ^ 2) * (Kmax : ℝ≥0) ^ rows.card) *
        (2 : ℝ≥0) ^ Fintype.card α) F := by
    have h := (integerRowMassInterpolation_lipschitz (K : ℝ≥0) hKnn p).comp
      (selectedBooleanSiteRows_lipschitz () rows)
    have hc : LipschitzWith
        ((rows.card * (2 * (K : ℝ≥0) ^ 2) * (K : ℝ≥0) ^ rows.card) *
          (2 : ℝ≥0) ^ Fintype.card α) F := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simpa only [F, Function.comp_def, Fintype.card_coe, dist_eq_norm,
        ← Complex.ofReal_sub, Complex.norm_real, NNReal.coe_natCast] using h.dist_le_mul x y
    apply hc.weaken
    gcongr
  obtain ⟨N, hN, c, f, hc, hf, hLf, he⟩ := exists_grouped_site_approximation F
    ((Kmax : ℝ≥0) ^ rows.card) _ hF hLF
    (show 0 < H + 1 / 4 by linarith only [hH]) hε hP hHP
    (by simpa only [NNReal.coe_pow, NNReal.coe_natCast] using hcap) hLip hεP
  let e : ScalarSiteExpansion.{uα,uα} (Finset α) :=
    { Term := Finset α × Unit → Fin N
      period := fun _ => 1
      coefficient := c
      factor := fun k u _ x => scalarSupportPlateau H x * f k u (fun _ => x) }
  refine ⟨e, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · change (Fintype.card (Finset α × Unit → Fin N) : ℝ) ≤ _
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_unit,
      mul_one, Nat.cast_pow]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hN _).trans_eq (Real.exp_nat_mul _ _).symm
  · exact fun _ => zero_lt_one
  · intro k
    norm_num only [e, Nat.cast_one]
  · simpa only [Fintype.card_unit, mul_one] using hc
  · intro k u r x
    change ‖scalarSupportPlateau H x * f k u (fun _ => x)‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_mul (scalarSupportPlateau_norm _ _) (hf k u _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · intro k u r
    apply scalarSupportPlateau_mul_lipschitz H (fun x => f k u (fun _ => x)) _ (fun x => hf k u _)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Fintype.card_unit, Nat.cast_one, dist_pi_const] using
      (hLf k u).dist_le_mul (fun _ => x) (fun _ => y)
  · intro k u r x hx
    change scalarSupportPlateau H x * f k u (fun _ => x) = 0
    rw [scalarSupportPlateau_zero hx, zero_mul]
  · intro y hy
    let target : ℂ := (((K : ℝ) ^ rows.card * (p (fun t => booleanCoefficient y t)).toReal : ℝ) : ℂ)
    have hkeep : target ≠ 0 → ∀ u, scalarSupportPlateau H ((y u : ℝ) / K) = 1 := by
      intro ht u
      have hp : p (fun t => booleanCoefficient y t) ≠ 0 := by
        intro hz
        apply ht
        simp only [target, hz, ENNReal.toReal_zero, mul_zero, Complex.ofReal_zero]
      exact scalarSupportPlateau_one hH (hsupport y hy hp u)
    apply finite_site_cutoff_error target c (fun k u => f k u (fun _ => (y u : ℝ) / K))
      (fun u => scalarSupportPlateau H ((y u : ℝ) / K)) hε.le
      (fun u => scalarSupportPlateau_norm _ _) hkeep
    intro hcut
    have herr := he (fun u _ => (y u : ℝ) / K)
      (fun u _ => (scalarSupportPlateau_support _ _ (hcut u)).le)
    have heq : F (fun u _ => (y u : ℝ) / K) = target := by
      dsimp only [F, target]
      rw [show selectedBooleanSiteRows () rows (fun u _ => (y u : ℝ) / K) =
        (fun t : rows => ((booleanCoefficient y t : ℤ) : ℝ) / K) by
          simpa only using selectedBooleanSiteRows_integer () rows (fun _ => K) (fun u _ => y u)]
      rw [integerRowMassInterpolation_grid hKreal, Fintype.card_coe]
    rwa [heq] at herr

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators Classical Matrix

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)

theorem allocatedLayerIntegerCoefficient_scaled_bound (j : Fin m) (hσ1 : σ j ≤ 1)
    (i : Fin (n j)) (e : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1))
    (z : ℤ) (hz : z ∈ (allocatedLayerIntegerPMFs B U b hR hσ S j i e).support) :
    |(z : ℝ) / basisAxisScale (b j) i| * monomialScale (layerSamplerBox B U b S) e.val ≤ R j := by
  have hT : ∀ k, 0 < layerSamplerBox B U b S k :=
    fun k => zero_lt_one.trans_le (layerSamplerBox_one_le B U b S k)
  exact (allocatedIntegerCoefficient_bound (layerIntegerPrincipalSlots B j i) (constantCoefficientSlot _ _)
    (j.val + 1) (basisAxisScale (b j) i) S.value (layerTailDegree m) (Nat.zero_lt_succ _) (basisAxisScale_pos (b j) i)
    S.positive (layerSamplerBox B U b S) hT (layerSamplerBox_le B U b S) Subtype.val
    (fun d => d.property.trans (layerDegree_le_tailDegree j))
    (R j) (σ j) (hR j) (hσ j) hσ1 (S.gap j i) (S.width j)
    (layerIntegerPrincipalSlots_not_constant B j i) rfl
    (layerSamplerSides_integer_principal B U b R S.value j i) e hz).trans (by linarith [hR j])

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S))
variable (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a) (allocatedPrincipalSides B U b S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "root" => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u v)
local notation "dirs" => allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u v)

theorem allocatedIntegerJet_scaled_support_bound (j : Fin m) (hσ1 : σ j ≤ 1)
    (i : Fin (n j)) (z : O j → ℤ)
    (hz : (integerMatrixImagePMF (boundedCoefficientJetMatrix root dirs (j.val + 1) (rows j))
      (allocatedLayerIntegerPMFs B U b hR hσ S j i) z).toReal ≠ 0) (r : O j) :
    |(z r : ℝ) / basisAxisScale (b j) i| ≤
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
        ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ (j.val + 1)) * R j := by
  have hT : ∀ k, 0 < layerSamplerBox B U b S k :=
    fun k => zero_lt_one.trans_le (layerSamplerBox_one_le B U b S k)
  have hroot (k) : |(root k : ℝ) / layerSamplerBox B U b S k| ≤ 1 := by
    simpa only [allocatedPhysicalRootAllowance_zero] using
      allocatedPhysicalCube_root_normalized B U b S x (principalAxisJoin grid u v) (fun _ => 0) k
  exact integerMatrixImagePMF_scaled_support_bound _ _
    (fun e : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) =>
      monomialScale (layerSamplerBox B U b S) e.val)
    (fun e => monomialScale_pos _ hT e.val) (by positivity)
    (boundedCoefficientJetMatrix_scaled_entry_bound root dirs _ hT hroot
      (allocatedPhysicalCube_directions_normalized B U b S x (principalAxisJoin grid u v)) _ (rows j))
    (fun e z hz => allocatedLayerIntegerCoefficient_scaled_bound B U b hR hσ S j hσ1 i e z hz) z hz r

theorem allocatedGridJetDensity_scaled_support_bound
    (z : ∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ))
    (hz : allocatedGridJetDensity B U b hR hσ S x u v rows
      (fun a => coefficientJetAxisEquiv O I n z a.val) ≠ 0)
    (j : Fin m) (hσ1 : σ j ≤ 1) (i : Fin (n j)) (hgrid : grid ⟨j, Sum.inr i⟩) (r : O j) :
    |((z j).2 i r : ℝ) / basisAxisScale (b j) i| ≤
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
        ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ (j.val + 1)) * R j := by
  apply allocatedIntegerJet_scaled_support_bound B U b hR hσ S x u v rows j hσ1 i ((z j).2 i) ?_ r
  intro hzero
  apply hz
  unfold allocatedGridJetDensity
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨⟨j, Sum.inr i⟩, hgrid⟩ : {a // grid a})) hzero

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (x : G → IntegerScalarCubeBox α S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "tuples" => principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)

noncomputable def allocatedWholeGridJetPMF
    (y : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S)) :
    ∀ a : {a // grid a}, PMF (CoefficientJetAxisRow O a.val)
  | ⟨⟨_, .inl _⟩, ha⟩ => False.elim ha
  | ⟨⟨j, .inr i⟩, _⟩ => integerMatrixImagePMF
      (boundedCoefficientJetMatrix (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
        (allocatedPhysicalCubeDirections B U b S x y) (j.val + 1) (rows j))
      (allocatedLayerIntegerPMFs B U b hR hσ S j i)

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)]
  [Fintype α] [∀ j, Fintype (O j)] in
theorem allocatedWholeGridJetPMF_toReal
    (y : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
    (a : {a // grid a}) (z : CoefficientJetAxisRow O a.val) :
    (allocatedWholeGridJetPMF B U b hR hσ S x rows y a z).toReal =
      allocatedGridJetFactor B U b hR hσ S x (principalAxisRestrict grid y)
        (principalAxisRestrict (fun a => ¬grid a) y) rows a z := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · simp only [allocatedWholeGridJetPMF, allocatedGridJetFactor, principalAxisJoin_restrict]
    rfl

variable (q : ℕ) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = r)))

instance allocatedGridJetRow_countable
    (a : {a // allocatedGridAxis (I := I) U b S.value a}) :
    Countable (CoefficientJetAxisRow O a.val) := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · exact inferInstanceAs (Countable (O j → ℤ))

instance allocatedGridJetRow_measurableSingleton
    (a : {a // allocatedGridAxis (I := I) U b S.value a}) :
    MeasurableSingletonClass (CoefficientJetAxisRow O a.val) := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · exact inferInstanceAs (MeasurableSingletonClass (O j → ℤ))

noncomputable def allocatedSupportedGridJetPMF
    (q : ℕ) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
    (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
    (a : {a // allocatedGridAxis (I := I) U b S.value a}) :
    PMF (CoefficientJetAxisRow O a.val) := by
  exact ((principalTupleWeights (α := α) B (layerSamplerDegree I n)
    (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).condition
      (Finset.univ.filter (fun y => principalResidueLabel q y = r)) hcell).toPMF.bind
        (fun y => allocatedWholeGridJetPMF B U b hR hσ S x rows y a)

noncomputable def allocatedSupportedGridJetDensity
    (q : ℕ) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
    (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
    (z : AllocatedFrozenJetRows B U b S O) : ℝ :=
  ∏ a, (allocatedSupportedGridJetPMF B U b hR hσ S x rows q r hcell a (z a)).toReal

theorem allocatedWholeGridJetPMF_joint_law :
    (FiniteProbabilityWeights.condition
      (principalTupleWeights (α := α) B (layerSamplerDegree I n)
        (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S))
      (Finset.univ.filter (fun y => principalResidueLabel q y = r)) hcell).toPMF.bind (fun y => dependentProductPMF
      (allocatedWholeGridJetPMF B U b hR hσ S x rows y)) =
      dependentProductPMF (allocatedSupportedGridJetPMF B U b hR hσ S x rows q r hcell) := by
  let k : ∀ a : {a // grid a},
      (∀ c : B a.val, ∀ v : Fin (layerSamplerDegree I n a.val),
        IntegerScalarCubeBox α (allocatedPrincipalSides B U b S ⟨a.val, c, v⟩)) →
      PMF (CoefficientJetAxisRow O a.val)
    | ⟨⟨_, .inl _⟩, ha⟩ => False.elim ha
    | ⟨⟨j, .inr i⟩, _⟩ => fun y =>
        (independentProductPMF (fun c : Option (B ⟨j, Sum.inr i⟩) =>
          allocatedLayerIntegerPMFs B U b hR hσ S j i
            (principalCoefficientChoice (G := G) (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ c))).map
          (fun c t => booleanCoefficient (fun _ : Finset α => c none) (rows j t) +
            ∑ b, c (some b) * integerBooleanBlockJet (fun v i => (y b v i : ℤ)) (rows j t))
  have hp (y : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
      (a : {a // grid a}) :
      allocatedWholeGridJetPMF B U b hR hσ S x rows y a = k a (fun c v => y ⟨a.val, c, v⟩) := by
    rcases a with ⟨⟨j, i | i⟩, ha⟩
    · exact False.elim ha
    · exact allocatedPhysicalGridJetPMF_principal B U b hR hσ S j i ha x y (rows j)
  have hfun y : allocatedWholeGridJetPMF B U b hR hσ S x rows y =
      (fun a => k a (fun c v => y ⟨a.val, c, v⟩)) := funext (hp y)
  unfold allocatedSupportedGridJetPMF
  simp_rw [hfun]
  exact principalSupportedResidue_selected_kernels B (layerSamplerDegree I n)
    (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S) q r hcell
    Subtype.val Subtype.val_injective k

theorem allocatedGridJetDensity_conditional_mean (z : AllocatedFrozenJetRows B U b S O) :
    (FiniteProbabilityWeights.condition
      (principalTupleWeights (α := α) B (layerSamplerDegree I n)
        (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S))
      (Finset.univ.filter (fun y => principalResidueLabel q y = r)) hcell).mean (fun y => allocatedGridJetDensity B U b hR hσ S x
      (principalAxisRestrict grid y) (principalAxisRestrict (fun a => ¬grid a) y) rows z) =
        allocatedSupportedGridJetDensity B U b hR hσ S x rows q r hcell z := by
  have h := FiniteProbabilityWeights.mean_prod_point_mass (FiniteProbabilityWeights.condition
      (principalTupleWeights (α := α) B (layerSamplerDegree I n)
        (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S))
      (Finset.univ.filter (fun y => principalResidueLabel q y = r)) hcell)
    (allocatedWholeGridJetPMF B U b hR hσ S x rows)
    (allocatedWholeGridJetPMF_joint_law B U b hR hσ S x rows q r hcell) (fun _ => 1) z
  simpa only [one_mul, allocatedWholeGridJetPMF_toReal, allocatedGridJetDensity,
    allocatedSupportedGridJetDensity, allocatedSupportedGridJetPMF] using h

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

universe uα

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (q : ℕ) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
variable (j : Fin m) (i : Fin (n j))

local notation "height" => basisAxisScale (b j) i
local notation "degree" => Fin.val j + 1
local notation "Slots" => BoundedCoefficientExponent (LayerSamplerVariables G I n B) degree
local notation "radius" => (Fintype.card Slots : ℝ) *
  ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ degree) * R j

theorem allocatedPhysicalGridPMF_base_independent
    (hgrid : allocatedGridAxis (I := I) U b S.value ⟨j, Sum.inr i⟩)
    (rows : Finset (Finset α)) (x x' : G → IntegerScalarCubeBox α S.value) :
    allocatedSupportedPhysicalGridPMF B U b hR hσ S q r hcell j i rows x =
      allocatedSupportedPhysicalGridPMF B U b hR hσ S q r hcell j i rows x' := by
  unfold allocatedSupportedPhysicalGridPMF
  rw [allocatedSupportedResidueJetPMF_constant_mixture B U b hR hσ S q r hcell j i hgrid rows x,
    allocatedSupportedResidueJetPMF_constant_mixture B U b hR hσ S q r hcell j i hgrid rows x']

theorem allocatedPhysicalGridPMF_scaled_support
    (hσ1 : σ j ≤ 1) (rows : Finset (Finset α)) (x : G → IntegerScalarCubeBox α S.value)
    (z : rows → ℤ)
    (hmass : allocatedSupportedPhysicalGridPMF B U b hR hσ S q r hcell j i rows x z ≠ 0)
    (t : rows) : |(z t : ℝ) / height| ≤ radius := by
  by_contra hbad
  apply hmass
  unfold allocatedSupportedPhysicalGridPMF
  apply pmf_bind_zero_of_support
  intro y _
  by_contra hmass'
  have hreal := (ENNReal.toReal_pos hmass' (PMF.apply_ne_top _ _)).ne'
  have hT : ∀ k, 0 < layerSamplerBox B U b S k :=
    fun k => zero_lt_one.trans_le (layerSamplerBox_one_le B U b S k)
  have hroot (k) : |(allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y k : ℝ) /
      layerSamplerBox B U b S k| ≤ 1 := by
    simpa only [allocatedPhysicalRootAllowance_zero] using
      allocatedPhysicalCube_root_normalized B U b S x y (fun _ => 0) k
  apply hbad
  exact integerMatrixImagePMF_scaled_support_bound _ _
    (fun e : Slots => monomialScale (layerSamplerBox B U b S) e.val)
    (fun e => monomialScale_pos _ hT e.val) (by positivity)
    (boundedCoefficientJetMatrix_scaled_entry_bound _ _ _ hT hroot
      (allocatedPhysicalCube_directions_normalized B U b S x y) _ (fun t : rows => (t : Finset α)))
    (fun e z hz => allocatedLayerIntegerCoefficient_scaled_bound B U b hR hσ S j hσ1 i e z hz)
    z hreal t

theorem exists_allocated_bounded_grid_site_expansion
    (hσ1 : σ j ≤ 1) (hgrid : allocatedGridAxis (I := I) U b S.value ⟨j, Sum.inr i⟩)
    (rows : Finset (Finset α)) {Kmax : ℕ} (hKmax : height ≤ Kmax)
    {ε P : ℝ} (hε : 0 < ε) (hP : 0 ≤ P)
    (hHP : rows.card * radius + 1 / 4 ≤ Real.exp P)
    (hcap : (Kmax : ℝ) ^ rows.card ≤ Real.exp P)
    (hLip : ((rows.card * (2 * (Kmax : ℝ≥0) ^ 2) * (Kmax : ℝ≥0) ^ rows.card) *
      (2 : ℝ≥0) ^ Fintype.card α : ℝ≥0) ≤ Real.exp P)
    (hεP : ε⁻¹ ≤ Real.exp P) :
    ∃ e : ScalarSiteExpansion.{uα,uα} (Finset α),
      e.Bounds (Real.exp (Fintype.card (Finset α) * (4 * P + 8))) 1
        (Real.exp (Fintype.card (Finset α) * (4 * P + 8) + P))
        (⟨Real.exp (1 + 6 * P + 12), Real.exp_nonneg _⟩ + 4) (rows.card * radius + 1 / 4) ∧
      ∀ (x : G → IntegerScalarCubeBox α S.value) (y : Finset α → ℤ),
        (∀ t ∉ rows, booleanCoefficient y t = 0) →
        ‖(((height : ℝ) ^ rows.card *
          (allocatedSupportedPhysicalGridPMF B U b hR hσ S q r hcell j i rows x
            (fun t => booleanCoefficient y t)).toReal : ℝ) : ℂ) - e.integerEval height y‖ ≤ ε := by
  let x₀ : G → IntegerScalarCubeBox α S.value := fun _ _ =>
    ⟨0, Finset.mem_Ico.mpr ⟨by omega, by exact_mod_cast S.positive⟩⟩
  let p := allocatedSupportedPhysicalGridPMF B U b hR hσ S q r hcell j i rows x₀
  have hrad : 0 ≤ radius := by
    have := (hR j).le
    positivity
  have hk : (0 : ℝ) < height := Nat.cast_pos.mpr (basisAxisScale_pos (b j) i)
  have hs : ∀ y : Finset α → ℤ, (∀ t ∉ rows, booleanCoefficient y t = 0) →
      p (fun t => booleanCoefficient y t) ≠ 0 → ∀ u, |(y u : ℝ) / height| ≤ rows.card * radius := by
    intro y hy hm u
    apply integer_boolean_sites_bound y rows hy hrad hk _ u
    intro t ht
    have hb := allocatedPhysicalGridPMF_scaled_support B U b hR hσ S q r hcell j i hσ1 rows x₀
      (fun t => booleanCoefficient y t) hm ⟨t, ht⟩
    rw [abs_div, abs_of_pos hk] at hb
    exact (div_le_iff₀ hk).mp hb
  obtain ⟨e, he, herr⟩ := exists_bounded_grid_site_expansion rows p
    (basisAxisScale_pos (b j) i) hKmax (mul_nonneg (Nat.cast_nonneg _) hrad)
    hs hε hP hHP hcap hLip hεP
  refine ⟨e, he, ?_⟩
  intro x y hy
  rw [allocatedPhysicalGridPMF_base_independent B U b hR hσ S q r hcell j i hgrid rows x x₀]
  exact herr y hy

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] [DecidableEq α] in
theorem allocatedGridSide_normalizable_or_bounded (hq : 0 < q)
    (hsize : (Fintype.card α + 1) * q ≤ S.value) :
    let γ := principalProfileSize (R j) (layerIntegerPrincipalSlots (G := G) B j i).card
    (2 * inactiveDenominator γ ≤ height ∧
      ∀ (a : B ⟨j, Sum.inr i⟩) (v : Fin degree),
        (Fintype.card α + 1) * q ≤ allocatedPrincipalSides B U b S ⟨⟨j, Sum.inr i⟩, a, v⟩) ∨
    height ≤ max (2 * inactiveDenominator γ) (integerAxisShortBound degree ((Fintype.card α + 1) * q) γ) := by
  dsimp only
  let γ := principalProfileSize (R j) (layerIntegerPrincipalSlots (G := G) B j i).card
  rcases integerAxisSideLength_long_or_bounded (K := height) (γ := γ)
    (Nat.zero_lt_succ _) (Nat.mul_pos (Nat.succ_pos _) hq) hsize with hs | hb
  · by_cases hl : 2 * inactiveDenominator γ ≤ height
    · refine Or.inl ⟨hl, ?_⟩
      intro a v
      change (Fintype.card α + 1) * q ≤ integerAxisSideLength degree height S.value
        (principalProfileSize (R j) (Fintype.card (B ⟨j, Sum.inr i⟩)))
      simpa only [γ, layerIntegerPrincipalSlots_card] using hs
    · exact Or.inr ((Nat.le_of_not_ge hl).trans (le_max_left _ _))
  · exact Or.inr (hb.trans (le_max_right _ _))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (x : G → IntegerScalarCubeBox α S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (q : ℕ) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = r)))

theorem allocatedSupportedGridJetPMF_scaled_support_bound
    (j : Fin m) (hσ1 : σ j ≤ 1) (i : Fin (n j))
    (hgrid : allocatedGridAxis (I := I) U b S.value ⟨j, Sum.inr i⟩)
    (z : O j → ℤ)
    (hz : (allocatedSupportedGridJetPMF B U b hR hσ S x rows q r hcell
      ⟨⟨j, Sum.inr i⟩, hgrid⟩ z).toReal ≠ 0) (t : O j) :
    |(z t : ℝ) / basisAxisScale (b j) i| ≤
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
        ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ (j.val + 1)) * R j := by
  by_contra hlarge
  apply hz
  have hzero : allocatedSupportedGridJetPMF B U b hR hσ S x rows q r hcell
      ⟨⟨j, Sum.inr i⟩, hgrid⟩ z = 0 := by
    unfold allocatedSupportedGridJetPMF
    apply pmf_bind_zero_of_support
    intro y _
    have hreal : (allocatedWholeGridJetPMF B U b hR hσ S x rows y
        ⟨⟨j, Sum.inr i⟩, hgrid⟩ z).toReal = 0 := by
      by_contra hn
      apply hlarge
      have h := allocatedIntegerJet_scaled_support_bound B U b hR hσ S x
        (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y)
        (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y)
        rows j hσ1 i z
      simp only [principalAxisJoin_restrict] at h
      exact h hn t
    exact ((ENNReal.toReal_eq_zero_iff _).mp hreal).resolve_right (PMF.apply_ne_top _ _)
  rw [hzero, ENNReal.toReal_zero]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

universe uα

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (q : ℕ) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
variable (j : Fin m) (i : Fin (n j))

local notation "height" => basisAxisScale (b j) i
local notation "degree" => Fin.val j + 1
local notation "Slots" => BoundedCoefficientExponent (LayerSamplerVariables G I n B) degree
local notation "radius" => (Fintype.card Slots : ℝ) *
  ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ degree) *
    (8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B j i) : ℝ) + 1))
local notation "scale" => allocatedPrincipalGridScale (G := G) B U b (R := R) j i
local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))

theorem allocatedPhysicalGridPMF_natural_support
    (hσ1 : σ j ≤ 1) (rows : Finset (Finset α)) (x : G → IntegerScalarCubeBox α S.value)
    (z : rows → ℤ)
    (hmass : allocatedSupportedPhysicalGridPMF B U b hR hσ S q r hcell j i rows x z ≠ 0)
    (t : rows) : |(z t : ℝ) / scale| ≤ radius := by
  have hk : (0 : ℝ) < height := Nat.cast_pos.mpr (basisAxisScale_pos (b j) i)
  have hn : (0 : ℝ) < scale := Nat.cast_pos.mpr (allocatedPrincipalGridScale_pos_of_radius B U b hR j i)
  have ho := allocatedPhysicalGridPMF_scaled_support B U b hR hσ S q r hcell j i hσ1 rows x z hmass t
  rw [abs_div, abs_of_pos hk] at ho
  rw [abs_div, abs_of_pos hn]
  apply (div_le_iff₀ hn).mpr
  calc
    _ ≤ ((Fintype.card Slots : ℝ) *
        ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ degree) * R j) * height :=
      (div_le_iff₀ hk).mp ho
    _ = radius * (gamma * height) := by
      unfold principalProfileSize
      have hp : (0 : ℝ) < (layerIntegerPrincipalSlots (G := G) B j i).card + 1 := by positivity
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)

theorem exists_allocated_natural_bounded_grid_site_expansion
    (hσ1 : σ j ≤ 1) (hgrid : allocatedGridAxis (I := I) U b S.value ⟨j, Sum.inr i⟩)
    (rows : Finset (Finset α)) {Kmax : ℕ} (hKmax : scale ≤ Kmax)
    {ε P : ℝ} (hε : 0 < ε) (hP : 0 ≤ P)
    (hHP : rows.card * radius + 1 / 4 ≤ Real.exp P)
    (hcap : (Kmax : ℝ) ^ rows.card ≤ Real.exp P)
    (hLip : ((rows.card * (2 * (Kmax : ℝ≥0) ^ 2) * (Kmax : ℝ≥0) ^ rows.card) *
      (2 : ℝ≥0) ^ Fintype.card α : ℝ≥0) ≤ Real.exp P)
    (hεP : ε⁻¹ ≤ Real.exp P) :
    ∃ e : ScalarSiteExpansion.{uα,uα} (Finset α),
      e.Bounds (Real.exp (Fintype.card (Finset α) * (4 * P + 8))) 1
        (Real.exp (Fintype.card (Finset α) * (4 * P + 8) + P))
        (⟨Real.exp (1 + 6 * P + 12), Real.exp_nonneg _⟩ + 4) (rows.card * radius + 1 / 4) ∧
      ∀ (x : G → IntegerScalarCubeBox α S.value) (y : Finset α → ℤ),
        (∀ t ∉ rows, booleanCoefficient y t = 0) →
        ‖(((scale : ℝ) ^ rows.card *
          (allocatedSupportedPhysicalGridPMF B U b hR hσ S q r hcell j i rows x
            (fun t => booleanCoefficient y t)).toReal : ℝ) : ℂ) - e.integerEval scale y‖ ≤ ε := by
  let x₀ : G → IntegerScalarCubeBox α S.value := fun _ _ =>
    ⟨0, Finset.mem_Ico.mpr ⟨by omega, by exact_mod_cast S.positive⟩⟩
  let p := allocatedSupportedPhysicalGridPMF B U b hR hσ S q r hcell j i rows x₀
  have hrad : 0 ≤ radius := by
    have := (hR j).le
    positivity
  have hk : (0 : ℝ) < scale := Nat.cast_pos.mpr (allocatedPrincipalGridScale_pos_of_radius B U b hR j i)
  have hs : ∀ y : Finset α → ℤ, (∀ t ∉ rows, booleanCoefficient y t = 0) →
      p (fun t => booleanCoefficient y t) ≠ 0 → ∀ u, |(y u : ℝ) / scale| ≤ rows.card * radius := by
    intro y hy hm u
    apply integer_boolean_sites_bound y rows hy hrad hk _ u
    intro t ht
    have hb := allocatedPhysicalGridPMF_natural_support B U b hR hσ S q r hcell j i hσ1 rows x₀
      (fun t => booleanCoefficient y t) hm ⟨t, ht⟩
    rw [abs_div, abs_of_pos hk] at hb
    exact (div_le_iff₀ hk).mp hb
  obtain ⟨e, he, herr⟩ := exists_bounded_grid_site_expansion rows p
    (allocatedPrincipalGridScale_pos_of_radius B U b hR j i) hKmax (mul_nonneg (Nat.cast_nonneg _) hrad)
    hs hε hP hHP hcap hLip hεP
  refine ⟨e, he, ?_⟩
  intro x y hy
  rw [allocatedPhysicalGridPMF_base_independent B U b hR hσ S q r hcell j i hgrid rows x x₀]
  exact herr y hy

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

universe uα

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (q : ℕ) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
variable (j : Fin m) (i : Fin (n j))

local notation "degree" => j.val + 1
local notation "Slots" => BoundedCoefficientExponent (LayerSamplerVariables G I n B) degree
local notation "radius" => (Fintype.card Slots : ℝ) *
  ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ degree) *
    (8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B j i) : ℝ) + 1))
local notation "scale" => allocatedPrincipalGridScale (G := G) B U b (R := R) j i
local notation "constantLaw" => allocatedLayerIntegerPMFs B U b hR hσ S j i
  (principalCoefficientChoice (G := G) (layerSamplerDegree I n) (Sigma.mk j (Sum.inr i)) none)

theorem forecastInactive_fixed_mem_physical_support
    (hgrid : allocatedGridAxis (I := I) U b S.value ⟨j, Sum.inr i⟩)
    (rows : Finset (Finset α)) (x : G → IntegerScalarCubeBox α S.value)
    (c : ℤ) (hc : constantLaw c ≠ 0) (z : rows → ℤ)
    (hz : allocatedSupportedResidueJetPMF B U b hR hσ S q r hcell j i rows
      (fun t => booleanCoefficient (fun _ : Finset α => c) t) z ≠ 0) :
    allocatedSupportedPhysicalGridPMF B U b hR hσ S q r hcell j i rows x z ≠ 0 := by
  unfold allocatedSupportedPhysicalGridPMF
  rw [allocatedSupportedResidueJetPMF_constant_mixture B U b hR hσ S q r hcell j i hgrid rows x]
  apply (PMF.mem_support_iff _ _).mp
  apply (PMF.mem_support_bind_iff _ _ z).mpr
  exact ⟨c, (PMF.mem_support_iff _ _).mpr hc, (PMF.mem_support_iff _ _).mpr hz⟩

theorem forecastInactive_fixed_natural_support
    (hσ1 : σ j ≤ 1) (hgrid : allocatedGridAxis (I := I) U b S.value ⟨j, Sum.inr i⟩)
    (rows : Finset (Finset α)) (c : ℤ) (hc : constantLaw c ≠ 0) (z : rows → ℤ)
    (hz : allocatedSupportedResidueJetPMF B U b hR hσ S q r hcell j i rows
      (fun t => booleanCoefficient (fun _ : Finset α => c) t) z ≠ 0)
    (t : rows) : |(z t : ℝ) / scale| ≤ radius := by
  let x₀ : G → IntegerScalarCubeBox α S.value := fun _ _ =>
    ⟨0, Finset.mem_Ico.mpr ⟨by omega, by exact_mod_cast S.positive⟩⟩
  exact allocatedPhysicalGridPMF_natural_support B U b hR hσ S q r hcell j i hσ1 rows x₀ z
    (forecastInactive_fixed_mem_physical_support B U b hR hσ S q r hcell j i
      hgrid rows x₀ c hc z hz) t

theorem exists_forecastInactive_fixed_bounded_site_expansion
    (hσ1 : σ j ≤ 1) (hgrid : allocatedGridAxis (I := I) U b S.value ⟨j, Sum.inr i⟩)
    (c : ℤ) (hc : constantLaw c ≠ 0)
    (rows : Finset (Finset α)) {Kmax : ℕ} (hKmax : scale ≤ Kmax)
    {ε P : ℝ} (hε : 0 < ε) (hP : 0 ≤ P)
    (hHP : rows.card * radius + 1 / 4 ≤ Real.exp P)
    (hcap : (Kmax : ℝ) ^ rows.card ≤ Real.exp P)
    (hLip : ((rows.card * (2 * (Kmax : ℝ≥0) ^ 2) * (Kmax : ℝ≥0) ^ rows.card) *
      (2 : ℝ≥0) ^ Fintype.card α : ℝ≥0) ≤ Real.exp P)
    (hεP : ε⁻¹ ≤ Real.exp P) :
    ∃ e : ScalarSiteExpansion.{uα,uα} (Finset α),
      e.Bounds (Real.exp (Fintype.card (Finset α) * (4 * P + 8))) 1
        (Real.exp (Fintype.card (Finset α) * (4 * P + 8) + P))
        (⟨Real.exp (1 + 6 * P + 12), Real.exp_nonneg _⟩ + 4) (rows.card * radius + 1 / 4) ∧
      ∀ y : Finset α → ℤ, (∀ t ∉ rows, booleanCoefficient y t = 0) →
        ‖(((scale : ℝ) ^ rows.card *
          (allocatedSupportedResidueJetPMF B U b hR hσ S q r hcell j i rows
            (fun t => booleanCoefficient (fun _ : Finset α => c) t)
            (fun t => booleanCoefficient y t)).toReal : ℝ) : ℂ) - e.integerEval scale y‖ ≤ ε := by
  let p := allocatedSupportedResidueJetPMF B U b hR hσ S q r hcell j i rows
    (fun t => booleanCoefficient (fun _ : Finset α => c) t)
  have hrad : 0 ≤ radius := by positivity
  have hk : (0 : ℝ) < scale :=
    Nat.cast_pos.mpr (allocatedPrincipalGridScale_pos_of_radius B U b hR j i)
  have hs : ∀ y : Finset α → ℤ, (∀ t ∉ rows, booleanCoefficient y t = 0) →
      p (fun t => booleanCoefficient y t) ≠ 0 → ∀ u, |(y u : ℝ) / scale| ≤ rows.card * radius := by
    intro y hy hm u
    apply integer_boolean_sites_bound y rows hy hrad hk _ u
    intro t ht
    have hb := forecastInactive_fixed_natural_support B U b hR hσ S q r hcell j i hσ1 hgrid
      rows c hc (fun t => booleanCoefficient y t) hm ⟨t, ht⟩
    rw [abs_div, abs_of_pos hk] at hb
    exact (div_le_iff₀ hk).mp hb
  exact exists_bounded_grid_site_expansion rows p
    (allocatedPrincipalGridScale_pos_of_radius B U b hR j i) hKmax (mul_nonneg (Nat.cast_nonneg _) hrad)
    hs hε hP hHP hcap hLip hεP

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.CubicPairPolynomial
noncomputable section
namespace OAI

section

namespace Erdos3.NativeSampleCorrelation

open RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

variable {p q : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p}
  {i j : Fin W.outputDim × Fin W.outputDim} {shift : ℤ}
  (V : NativeSampleCorrelation (fun _ : Fin 3 => 1) 2 q
    Finset.univ (fun z : Fin 3 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.cubicAntisymmetricPair i j (z 1).val (z 2).val (((z 0).val : ℤ) + shift)))

noncomputable def cubicPairPolynomial :
    ((pi V.cubicPairModels).filtration.realification.adaptedPolynomialFiltration
      (fun _ : Fin 3 => 1)).Group :=
  let o := NilpotentLieFiltration.piRealOrbit (fun k => (V.cubicPairModels k).filtration)
    (fun k => (V.cubicPairTests k).orbit)
  ⟨⟨o.log, o.property⟩⟩

def cubicPairProjection (k : Fin 2) : V.CubicPairAlgebra →ₗ⁅ℚ⁆ W.L := liePiEval (some k)

theorem cubicPairFrequency_apply (x : V.CubicPairAlgebra) :
    piFrequency V.cubicPairFrequencies x =
      2 * (W.vertical.frequency (V.cubicPairProjection 1 x) -
        W.vertical.frequency (V.cubicPairProjection 0 x)) := by
  have h (x₀ x₁ : W.L) :
      0 + ((-(2 • W.vertical.frequency)) x₀ + (2 • W.vertical.frequency) x₁) =
        2 * (W.vertical.frequency x₁ - W.vertical.frequency x₀) := by
    simp only [LinearMap.neg_apply, LinearMap.smul_apply, nsmul_eq_mul]
    ring
  rw [piFrequency_apply, Fintype.sum_option, Fin.sum_univ_two]
  exact h (x (some 0)) (x (some 1))

theorem cubicPairFrequency_real (x : ℝ ⊗[ℚ] V.CubicPairAlgebra) :
    realifyFunctional (piFrequency V.cubicPairFrequencies) x =
      2 * (realifyFunctional W.vertical.frequency (realificationLieHom (V.cubicPairProjection 1) x) -
        realifyFunctional W.vertical.frequency (realificationLieHom (V.cubicPairProjection 0) x)) := by
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    simp only [realifyFunctional_tmul, V.cubicPairFrequency_apply,
      realificationLieHom_tmul, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_sub]
    ring
  | add x y hx hy => simp only [map_add, hx, hy]; ring

variable
  [TopologicalSpace (ℝ ⊗[ℚ] V.CubicPairAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] V.CubicPairAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] V.CubicPairAlgebra)]
  [T2Space (ℝ ⊗[ℚ] V.CubicPairAlgebra)]

theorem cubicPairPolynomial_eq_test : V.cubicPairPolynomial =
    ⟨⟨V.cubicPairNiltest.orbit.log, V.cubicPairNiltest.orbit.property⟩⟩ := rfl

theorem cubicPairNiltest_symbol {ι : Type*}
    (b : Module.Basis ι ℚ V.CubicPairAlgebra) (w : ι → ℕ)
    (hF : ∀ k, (pi V.cubicPairModels).filtration.layer k =
      Submodule.span ℚ (b '' {a | k ≤ w a})) :
    V.cubicPairNiltest.symbol b w hF =
      (pi V.cubicPairModels).filtration.realPolynomialSymbolHom b w hF
        (fun _ : Fin 3 => 1) V.cubicPairPolynomial := rfl

end Erdos3.NativeSampleCorrelation

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ControlledRefilteredCyclicExpansion
noncomputable section
namespace OAI

section

universe u

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

attribute [local instance_reducible] optionLieSpace

theorem exists_lower_refilteredRecoveryFamily :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
      {L : ι → Type u} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
      {s : ℕ} {d : ι → ℕ}
      (D : ∀ i, RationalFilteredNilmanifold (L i) (s + 1) (d i)) (a : ι)
      (W : LieSubalgebra ℚ (pi D).filtration.AssociatedGraded) {e n : ℕ}
      (E : RationalFilteredNilmanifold ((pi D).filtration.gradedRefiltrationSubalgebra W) (s + 1) e)
      (Q : RationalFilteredNilmanifold
        (((pi D).filtration.gradedRefiltrationSubalgebra W) ⧸ E.filtration.layerIdeal (s + 1)) s n)
      {p b : ℝ} {q k : ℕ},
      0 ≤ b → (Fintype.card ι : ℝ) ≤ b → (∀ i, (D i).GeometryComplexityLE b) →
      Q.GeometryComplexityLE b → RefilteredRecoveryFamily D a W E Q p q k b →
      LowerRefilteredRecoveryFamily D a W E Q p q k ((b + C) ^ C) := by
  obtain ⟨C, hC, hsplit⟩ := exists_lowered_split_reconstruction_cover
  refine ⟨C, hC, ?_⟩
  intro ι _ _ L _ _ _ _ _ _ s d D a W e n E Q p b q k hb hι hD hQ hfamily
  let H := (pi D).filtration.gradedRefiltrationSubalgebra W
  let I := {i : ι // i ≠ a}
  let A := H ⧸ E.filtration.layerIdeal (s + 1)
  let M := ∀ j : Option I, optionLieSpace A (fun i : I => L i.val) j
  let F := optionFactors (Q.raiseStep (Nat.le_succ s)) (fun i : I => D i.val)
  let T := nativeRefilteredTarget D a W E Q
  let Z₀ := pi (fun i : I => D i.val)
  let := moduleTopology ℝ (ℝ ⊗[ℚ] A)
  let := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] A)
  let := realification_moduleTopology_t2 Q.basis
  let := moduleTopology ℝ (ℝ ⊗[ℚ] M)
  let := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] M)
  let := realification_moduleTopology_t2 T.basis
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i : I, L i.val))
  let := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] (∀ i : I, L i.val))
  let := realification_moduleTopology_t2 Z₀.basis
  obtain ⟨Λ, _, _, _, _, _, m, hm, hΛin, hΛout, hV, hrec⟩ := hfamily
  have hI : (Fintype.card I : ℝ) ≤ b :=
    (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans hι
  obtain ⟨Δ, N, hN, hin, hout, _, hindex, hQF, hQle, hQgeom, _, hZgeom, hnew⟩ :=
    hsplit Q (Nat.le_succ s) (fun i : I => D i.val) Λ m hm hΛin hΛout
      hb hI hQ (fun i => hD i.val) hV.2.1
  let G := fun i => (F i).withLattice (Δ i) (N i) (hN i) (hin i) (hout i)
  let Q' := Q.loweredCover (Nat.le_succ s) (Δ none) (N none) (hN none) (hin none) (hout none)
  let Z := pi (fun i : I => G (some i))
  have hZle : Z.lattice ≤ Z₀.lattice := by
    intro x hx
    have hmem := (mem_piBCHSubgroup (fun i : I => (G (some i)).filtration)
      (fun i : I => (G (some i)).lattice) x).mp hx
    apply (mem_piBCHSubgroup (fun i : I => (D i.val).filtration)
      (fun i : I => (D i.val).lattice) x).mpr
    intro i
    exact (hindex (some i)).1 (hmem i)
  refine ⟨Q', hQF, rfl, hQle, hQgeom, Z, rfl, rfl, hZle, hZgeom, ?_⟩
  intro J eta hfreq l r hl hr S ℓ hℓ hS hpositive hinvariant
  obtain ⟨u, K₀, hK₀, hu, hunit, _, heval⟩ :=
    hrec eta hfreq l r hl hr S ℓ hℓ hS hpositive hinvariant
  obtain ⟨v, K, hK, hv, hpos, hveval⟩ := hnew u K₀ hK₀ hu hunit
  refine ⟨v, K, hK, hv, hpos, ?_⟩
  intro x
  let φ := optionMaps (lieQuotientMap (E.filtration.layerIdeal (s + 1)))
    (fun i : I => refilteredComponentMap D W i.val)
  let y : (pi G).RealGroup := realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
    (hM := (pi G).filtration.lowerCentralSeries_eq_bot) (liePiMap φ) x
  have hfirst := lowered_productProjectionHom_realificationMap E.filtration G Q φ x
  have hsecond := congrArg Prod.snd (optionProductSpaceEquiv_realificationMap E.filtration G φ x)
  have hargs := congrArg₂ Prod.mk
    (congrArg (QuotientGroup.mk : Q'.RealGroup → Q'.Space) hfirst.symm) hsecond.symm
  exact (congrArg v hargs).trans ((hveval y).trans (heval x))

end Erdos3.RationalFilteredNilmanifold

end

section

universe u

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

theorem exists_controlled_refiltered_reconstruction (s k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
      {L : ι → Type u} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
      {κ : Type*} [Fintype κ] {d : ι → ℕ}
      (D : ∀ i, RationalFilteredNilmanifold (L i) (s + 1) (d i)) (a : ι)
      (w : ∀ i, Fin (d i) → ℕ)
      (hF : ∀ i j, (D i).filtration.layer j =
        Submodule.span ℚ ((D i).basis '' {b | j ≤ w i b}))
      (W : LieSubalgebra ℚ (pi D).filtration.AssociatedGraded)
      (v₀ : κ → (pi D).filtration.AssociatedGraded)
      (_hspan : Submodule.span ℚ (Set.range v₀) = W.toSubmodule) {p : ℝ},
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (∀ i, (D i).GeometryComplexityLE p) →
      (Fintype.card κ : ℝ) ≤ p →
      (∀ i b, rationalLogHeight (((pi D).filtration.associatedGradedBasis (pi D).basis
        (productBasisWeight w) (pi_layer_span D w hF)).repr (v₀ i) b) ≤ p) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
      ∃ E : RationalFilteredNilmanifold ((pi D).filtration.gradedRefiltrationSubalgebra W)
          (s + 1) (finrank ℚ ((pi D).filtration.gradedRefiltrationSubalgebra W)),
        E.filtration = (pi D).filtration.gradedRefiltration W ∧
        E.lattice = (pi D).lattice.comap
          (NilpotentLieBCHGroup.map
            (hnil := ((pi D).filtration.gradedRefiltration W).lowerCentralSeries_eq_bot)
            ((pi D).filtration.gradedRefiltrationSubalgebra W).incl) ∧
        E.GeometryComplexityLE ((p + C) ^ C) ∧
        ∃ n : ℕ, n ≤ finrank ℚ ((pi D).filtration.gradedRefiltrationSubalgebra W) ∧
          ∃ Q : RationalFilteredNilmanifold
              (((pi D).filtration.gradedRefiltrationSubalgebra W) ⧸ E.filtration.layerIdeal (s + 1)) s n,
            Q.filtration = E.filtration.quotientTop ∧
            Q.lattice = E.lattice.map
              (E.filtration.quotientStepHom (E.filtration.layerIdeal (s + 1)) le_rfl) ∧
            Q.GeometryComplexityLE ((p + C) ^ C) ∧
            (nativeRefilteredTarget D a W E Q).GeometryComplexityLE ((p + C) ^ C) ∧
            RefilteredRecoveryFamily D a W E Q p q k ((p + C) ^ C) := by
  obtain ⟨A, _, hmodels⟩ := exists_controlled_refiltered_target
  obtain ⟨B, _, hrec⟩ := exists_uniform_refilteredRecoveryFamily s k
  let X : Polynomial ℕ := Polynomial.X
  let R := X + (X + Polynomial.C A) ^ A
  let P := R + (R + Polynomial.C B) ^ B
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro ι _ _ L _ _ _ _ _ _ κ _ d D a w hF W v₀ hspan p hp hι hD hκ hv q hq hqp
  obtain ⟨E, hEF, hEL, hE, hcomp, n, hn, Q, hQF, hQL, hQ, hT, hmap⟩ :=
    hmodels D a w hF W v₀ hspan hp hι hD hκ hv
  let t := p + (p + A) ^ A
  have hpt : p ≤ t := le_add_of_nonneg_right (pow_nonneg (add_nonneg hp (Nat.cast_nonneg A)) _)
  have ht : 0 ≤ t := hp.trans hpt
  have hAt : (p + A) ^ A ≤ t := le_add_of_nonneg_left hp
  have hsum : t + (t + B) ^ B ≤ (p + C) ^ C := by
    simpa [P, R, X, t, Polynomial.eval₂_pow] using hbudget p hp
  have htC : t ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (pow_nonneg (add_nonneg ht (Nat.cast_nonneg B)) _)).trans hsum
  have hcost : (t + B) ^ B ≤ (p + C) ^ C := (le_add_of_nonneg_left ht).trans hsum
  have hfamily := hrec D a W E Q t hEF ht (hE.mono E hAt) ((hD a).mono _ hpt)
    (hT.mono _ hAt) (fun i j => (hcomp a i j).trans hAt) (fun i j => (hmap i j).trans hAt)
    q hq (hqp.trans (Real.exp_le_exp.mpr hpt))
  exact ⟨E, hEF, hEL, hE.mono E (hAt.trans htC), n, hn, Q, hQF, hQL,
    hQ.mono Q (hAt.trans htC), hT.mono _ (hAt.trans htC),
    RefilteredRecoveryFamily.mono D a W E Q hfamily hp hpt hcost⟩

end Erdos3.RationalFilteredNilmanifold

end

section

universe u

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

theorem exists_controlled_lower_refiltered_reconstruction (s k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
      {L : ι → Type u} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
      {κ : Type*} [Fintype κ] {d : ι → ℕ}
      (D : ∀ i, RationalFilteredNilmanifold (L i) (s + 1) (d i)) (a : ι)
      (w : ∀ i, Fin (d i) → ℕ)
      (hF : ∀ i j, (D i).filtration.layer j =
        Submodule.span ℚ ((D i).basis '' {b | j ≤ w i b}))
      (W : LieSubalgebra ℚ (pi D).filtration.AssociatedGraded)
      (v₀ : κ → (pi D).filtration.AssociatedGraded)
      (_hspan : Submodule.span ℚ (Set.range v₀) = W.toSubmodule) {p : ℝ},
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (∀ i, (D i).GeometryComplexityLE p) →
      (Fintype.card κ : ℝ) ≤ p →
      (∀ i b, rationalLogHeight (((pi D).filtration.associatedGradedBasis (pi D).basis
        (productBasisWeight w) (pi_layer_span D w hF)).repr (v₀ i) b) ≤ p) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
      ∃ E : RationalFilteredNilmanifold ((pi D).filtration.gradedRefiltrationSubalgebra W)
          (s + 1) (finrank ℚ ((pi D).filtration.gradedRefiltrationSubalgebra W)),
        E.filtration = (pi D).filtration.gradedRefiltration W ∧
        E.lattice = (pi D).lattice.comap
          (NilpotentLieBCHGroup.map
            (hnil := ((pi D).filtration.gradedRefiltration W).lowerCentralSeries_eq_bot)
            ((pi D).filtration.gradedRefiltrationSubalgebra W).incl) ∧
        E.GeometryComplexityLE ((p + C) ^ C) ∧
        ∃ n : ℕ, n ≤ finrank ℚ ((pi D).filtration.gradedRefiltrationSubalgebra W) ∧
          ∃ Q : RationalFilteredNilmanifold
              (((pi D).filtration.gradedRefiltrationSubalgebra W) ⧸ E.filtration.layerIdeal (s + 1)) s n,
            Q.filtration = E.filtration.quotientTop ∧
            Q.lattice = E.lattice.map
              (E.filtration.quotientStepHom (E.filtration.layerIdeal (s + 1)) le_rfl) ∧
            Q.GeometryComplexityLE ((p + C) ^ C) ∧
            (nativeRefilteredTarget D a W E Q).GeometryComplexityLE ((p + C) ^ C) ∧
            LowerRefilteredRecoveryFamily D a W E Q p q k ((p + C) ^ C) := by
  obtain ⟨A, _, hbase⟩ := exists_controlled_refiltered_reconstruction s k
  obtain ⟨B, _, hlower⟩ := exists_lower_refilteredRecoveryFamily
  let X : Polynomial ℕ := Polynomial.X
  let T := X + (X + Polynomial.C A) ^ A
  let P := T + (T + Polynomial.C B) ^ B
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro ι _ _ L _ _ _ _ _ _ κ _ d D a w hF W v₀ hspan p hp hι hD hκ hv q hq hqp
  obtain ⟨E, hEF, hEL, hE, n, hn, Q, hQF, hQL, hQ, htarget, hrec⟩ :=
    hbase D a w hF W v₀ hspan hp hι hD hκ hv q hq hqp
  let t := p + (p + A) ^ A
  have hpt : p ≤ t := le_add_of_nonneg_right (pow_nonneg (by positivity) _)
  have ht : 0 ≤ t := hp.trans hpt
  have hAt : (p + A) ^ A ≤ t := le_add_of_nonneg_left hp
  have hsum : t + (t + B) ^ B ≤ (p + C) ^ C := by
    simpa [P, T, X, t, Polynomial.eval₂_pow] using hbudget p hp
  have htC : t ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (pow_nonneg (by positivity) _)).trans hsum
  have hcost : (t + B) ^ B ≤ (p + C) ^ C := (le_add_of_nonneg_left ht).trans hsum
  have hrec' := RefilteredRecoveryFamily.mono D a W E Q hrec hp le_rfl hAt
  have hlow := hlower D a W E Q ht (hι.trans hpt) (fun i => (hD i).mono _ hpt)
    (hQ.mono Q hAt) hrec'
  exact ⟨E, hEF, hEL, hE.mono E (hAt.trans htC), n, hn, Q, hQF, hQL,
    hQ.mono Q (hAt.trans htC), htarget.mono _ (hAt.trans htC),
    LowerRefilteredRecoveryFamily.mono_cost D a W E Q hlow hcost⟩

end Erdos3.RationalFilteredNilmanifold

end

section

universe u

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct

theorem exists_controlled_refiltered_cyclic_expansion (s k : ℕ) :
    ∃ A C : ℕ, 2 ≤ A ∧ 2 ≤ C ∧ ∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
      {L : ι → Type u} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
      {κ : Type*} [Fintype κ] {d : ι → ℕ}
      (D : ∀ i, RationalFilteredNilmanifold (L i) (s + 1) (d i)) (a : ι)
      (w : ∀ i, Fin (d i) → ℕ)
      (hF : ∀ i j, (D i).filtration.layer j =
        Submodule.span ℚ ((D i).basis '' {b | j ≤ w i b}))
      (W : LieSubalgebra ℚ (pi D).filtration.AssociatedGraded)
      (v₀ : κ → (pi D).filtration.AssociatedGraded)
      (_hspan : Submodule.span ℚ (Set.range v₀) = W.toSubmodule) {p : ℝ},
      1 ≤ p → (Fintype.card ι : ℝ) ≤ p → (∀ i, (D i).GeometryComplexityLE p) →
      (Fintype.card κ : ℝ) ≤ p →
      (∀ i b, rationalLogHeight (((pi D).filtration.associatedGradedBasis (pi D).basis
        (productBasisWeight w) (pi_layer_span D w hF)).repr (v₀ i) b) ≤ p) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
      ∃ E : RationalFilteredNilmanifold ((pi D).filtration.gradedRefiltrationSubalgebra W)
          (s + 1) (finrank ℚ ((pi D).filtration.gradedRefiltrationSubalgebra W)),
        E.filtration = (pi D).filtration.gradedRefiltration W ∧
        E.lattice = (pi D).lattice.comap
          (NilpotentLieBCHGroup.map
            (hnil := ((pi D).filtration.gradedRefiltration W).lowerCentralSeries_eq_bot)
            ((pi D).filtration.gradedRefiltrationSubalgebra W).incl) ∧
        E.GeometryComplexityLE ((p + A) ^ A) ∧
        ∃ n : ℕ, n ≤ finrank ℚ ((pi D).filtration.gradedRefiltrationSubalgebra W) ∧
          ∃ Q : RationalFilteredNilmanifold
              (((pi D).filtration.gradedRefiltrationSubalgebra W) ⧸ E.filtration.layerIdeal (s + 1)) s n,
            Q.filtration = E.filtration.quotientTop ∧
            Q.lattice = E.lattice.map
              (E.filtration.quotientStepHom (E.filtration.layerIdeal (s + 1)) le_rfl) ∧
            Q.GeometryComplexityLE ((p + A) ^ A) ∧
            (nativeRefilteredTarget D a W E Q).GeometryComplexityLE ((p + A) ^ A) ∧
            LowerRefilteredCyclicExpansionSpec D a W E Q p q k ((p + A) ^ A) C := by
  obtain ⟨A, hA, hmodels⟩ := exists_controlled_lower_refiltered_reconstruction s k
  obtain ⟨C, hC, hexpand⟩ := exists_lower_refiltered_cyclic_expansion s k
  refine ⟨A, C, hA, hC, ?_⟩
  intro ι _ _ L _ _ _ _ _ _ κ _ d D a w hF W v₀ hspan p hp hι hD hκ hv q hq hqp
  obtain ⟨E, hEF, hEL, hE, n, hn, Q, hQF, hQL, hQ, htarget, hrec⟩ :=
    hmodels D a w hF W v₀ hspan (by linarith) hι hD hκ hv q hq hqp
  exact ⟨E, hEF, hEL, hE, n, hn, Q, hQF, hQL, hQ, htarget,
    hexpand D a W E Q hp (by positivity) hQF hrec⟩

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.JointFrameCoefficientCoverSample
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators

theorem substitute_translate_joint_frame {K X V : Type*} [Fintype K]
    [AddCommGroup V] [Module ℝ V] (p : VectorPolynomial X ℝ V)
    (a : X → ℤ) (z : Option K × X → ℤ) :
    substitute (affineParameterSubstitution (fun k v => (z (k,v) : ℝ)))
      (translate (fun v => (a v : ℝ)) p) =
    substitute (affineParameterSubstitution
      (fun k v => (jointIntegerFrame (a,z) k v : ℝ))) p := by
  change substitute _ (substitute (fun v => MvPolynomial.X v + MvPolynomial.C (a v : ℝ)) p) = _
  rw [substitute_comp]
  apply congrArg (fun f : X → MvPolynomial K ℝ => substitute f p)
  funext v
  simp only [map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
    affineParameterSubstitution, rowPolynomial, jointIntegerFrame, Int.cast_add, map_add,
    MvPolynomial.algebraMap_eq]
  ring

theorem affineSampleCoefficientArray_joint_frame {K X : Type*} [Fintype K]
    {m : ℕ} {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ))
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (a : X → ℤ) (z : Option K × X → ℤ) :
    affineSampleCoefficientArray U (fun j => translate (fun v => (a v : ℝ)) (p j))
      (fun j => coefficients_translate_mem (U j) (fun v => (a v : ℝ)) (p j) (hm j))
      (fun k v => (z (k,v) : ℝ)) =
    affineSampleCoefficientArray U p hm (fun k v => (jointIntegerFrame (a,z) k v : ℝ)) := by
  funext s
  apply Subtype.ext
  simp only [affineSampleCoefficientArray_val, substitute_translate_joint_frame]

theorem affineSampleCoefficientTorus_joint_frame {K X : Type*} [Fintype K]
    {m : ℕ} {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ))
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (a : X → ℤ) (z : Option K × X → ℤ) :
    affineSampleCoefficientTorus U (fun j => translate (fun v => (a v : ℝ)) (p j))
      (fun j => coefficients_translate_mem (U j) (fun v => (a v : ℝ)) (p j) (hm j))
      (fun k v => (z (k,v) : ℝ)) =
    affineSampleCoefficientTorus U p hm (fun k v => (jointIntegerFrame (a,z) k v : ℝ)) :=
  congrArg (QuotientAddGroup.mk' (coefficientIntegerLattice U))
    (affineSampleCoefficientArray_joint_frame U p hm a z)

variable {m : ℕ} {G X : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (R σ : Fin m → ℝ) (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (L₀ : ℕ)

theorem jointSelectedPhysicalDensity_function
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U) :
    jointSelectedPhysicalDensity B U b hb o R σ hR hσ L₀ p hm center =
      fun (a : X → ℤ) => translatedSelectedPhysicalDensity (X := X) B U b hb o R σ hR hσ L₀
        (coefficientConstantCenter U center)
        (fun j => translate (fun t => (a t : ℝ)) (p j))
        (fun j => coefficients_translate_mem (U j) (fun t => (a t : ℝ)) (p j) (hm j)) := rfl

theorem jointSelectedPhysicalDensity_eq_allocated
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U)
    (c : ∀ j, U j)
    (hc : coefficientConstantCenter U center =
      -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
        (constantCoefficientArray U (fun s => c s.1))))
    (a : X → ℤ) (z : Option (LayerSamplerVariables G I n B) × X → ℤ) :
    jointSelectedPhysicalDensity B U b hb o R σ hR hσ L₀ p hm center a z =
      allocatedAffineDensity B U b hb o hR hσ
        (selectedLayerSamplerScale B U b R σ hR hσ L₀) p hm c
        (fun k v => (jointIntegerFrame (a,z) k v : ℝ)) := by
  unfold jointSelectedPhysicalDensity translatedSelectedPhysicalDensity allocatedAffineDensity
  rw [centeredAffineCoefficientTorus_eq_subtractive, ← hc,
    affineSampleCoefficientTorus_joint_frame]
  rfl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel

theorem affineCoefficientCoverSample_joint_frame {K X : Type*} [Fintype K]
    {m : ℕ} {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ))
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (a : X → ℤ) (z : Option K × X → ℤ) (q : ℕ) :
    affineCoefficientCoverSample U (fun j => translate (fun v => (a v : ℝ)) (p j))
      (fun j => coefficients_translate_mem (U j) (fun v => (a v : ℝ)) (p j) (hm j))
      q (fun k v => (z (k,v) : ℝ)) =
    affineCoefficientCoverSample U p hm q
      (fun k v => (jointIntegerFrame (a,z) k v : ℝ)) := by
  unfold affineCoefficientCoverSample
  rw [affineSampleCoefficientArray_joint_frame]

end Erdos3.VectorPolynomial

end

end OAI
end

