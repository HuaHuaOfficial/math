import Conjectures.Erdos.ProgressionsPort.G0090
import Conjectures.Erdos.ProgressionsPort.G0091
import Conjectures.Erdos.ProgressionsPort.G0092

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Lattices.AnchoredIntegerIntervalsPower
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem exists_anchored_integer_intervals {K : Type*} [Fintype K] {N : ℕ} [NeZero N]
    (H : Finset (ZMod N)) (hH : H.Nonempty)
    (U : ZMod N → K → ℤ → ℂ) (Q R : K → ℤ → ℂ) {delta : ℝ} (hdelta : 0 < delta)
    (hU : ∀ h ∈ H, ∀ k n, ‖U h k n‖ ≤ 1)
    (hQ : ∀ k n, ‖Q k n‖ ≤ 1) (hR : ∀ k n, ‖R k n‖ ≤ 1)
    (hcorr : ∀ h ∈ H, ∀ k, delta ≤ ‖𝔼 x : ZMod N,
      U h k x.val * Q k x.val * R k ((x + h).val : ℤ)‖) :
    ∃ h0 ∈ H, ∃ (branches : K → Bool × Bool) (S : Finset (ZMod N)),
      S ⊆ H ∧ S.Nonempty ∧
      Real.exp (-Real.log 4 * Fintype.card K) * (delta ^ (2 * Fintype.card K) / 2) * H.card ≤
        (S.card : ℝ) ∧
      ∀ h ∈ S, ∀ k, ∃ a len : ℕ, 0 < len ∧ a + len ≤ N ∧
        2 * ((len : ℤ) - 1) < N ∧
        delta ^ (2 * Fintype.card K) / 40 ≤
          ‖𝔼 n ∈ Finset.Ico (a : ℤ) (a + len),
            partnerAnchorWeight (U h k) (U h0 k) (Q k) n *
              R k (n + cyclicBranchOffset h (branches k).1) *
              star (R k (n + cyclicBranchOffset h0 (branches k).2))‖ ∧
        delta ^ (2 * Fintype.card K) / 40 ≤ (len : ℝ) / N := by
  obtain ⟨h0, hh0, H', hsub, hH'n, hsize, hanchor⟩ := exists_fixed_partner_anchor H hH
    (fun h k x => U h k x.val) (fun k x => Q k x.val) (fun k x => R k x.val) hdelta
    (fun h hh k x => hU h hh k x.val) (fun k x => hQ k x.val) (fun k x => hR k x.val) hcorr
  let f : ZMod N → K → ℤ → ℂ := fun h k => partnerAnchorWeight (U h k) (U h0 k) (Q k)
  have hf : ∀ h ∈ H', ∀ k n, ‖f h k n‖ ≤ 1 := by
    intro h hh k n
    exact partnerAnchorWeight_norm_le_one (U h k) (U h0 k) (Q k)
      (hU h (hsub hh) k) (hU h0 hh0 k) (hQ k) n
  have hcorr' : ∀ h ∈ H', ∀ k, delta ^ (2 * Fintype.card K) / 2 ≤
      ‖𝔼 x : ZMod N, f h k x.val * R k ((x + h).val : ℤ) * star (R k ((x + h0).val : ℤ))‖ :=
    hanchor
  obtain ⟨branches, S, hSH', hSn, hcard, hinterval⟩ := exists_fixed_two_shift_branches
    H' hH'n h0 f R (by positivity) hf hR hcorr'
  refine ⟨h0, hh0, branches, S, fun h hh => hsub (hSH' hh), hSn, ?_, ?_⟩
  · calc
      _ = Real.exp (-Real.log 4 * Fintype.card K) *
          ((delta ^ (2 * Fintype.card K) / 2) * H.card) := mul_assoc _ _ _
      _ ≤ Real.exp (-Real.log 4 * Fintype.card K) * H'.card :=
        mul_le_mul_of_nonneg_left hsize (Real.exp_pos _).le
      _ ≤ _ := hcard
  · intro h hh k
    obtain ⟨a, len, hlen, hbound, hshort, hbias, hvol⟩ := hinterval h hh k
    refine ⟨a, len, hlen, hbound, hshort, ?_, ?_⟩
    · simpa only [div_div, show (2 : ℝ) * 20 = 40 by norm_num] using hbias
    · simpa only [div_div, show (2 : ℝ) * 20 = 40 by norm_num] using hvol

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_anchored_integer_intervals_power {K : Type*} [Fintype K] {N : ℕ} [NeZero N]
    (H : Finset (ZMod N)) (U : ZMod N → K → ℤ → ℂ) (Q R : K → ℤ → ℂ)
    {p delta : ℝ} (hp : 2 ≤ p) (hm : (Fintype.card K : ℝ) ≤ p)
    (hdelta : Real.exp (-p) ≤ delta) (hH : Real.exp (-p) * N ≤ (H.card : ℝ))
    (hU : ∀ h ∈ H, ∀ k n, ‖U h k n‖ ≤ 1)
    (hQ : ∀ k n, ‖Q k n‖ ≤ 1) (hR : ∀ k n, ‖R k n‖ ≤ 1)
    (hcorr : ∀ h ∈ H, ∀ k, delta ≤ ‖𝔼 x : ZMod N,
      U h k x.val * Q k x.val * R k ((x + h).val : ℤ)‖) :
    ∃ h0 ∈ H, ∃ (branches : K → Bool × Bool) (S : Finset (ZMod N)),
      S ⊆ H ∧ S.Nonempty ∧ Real.exp (-((p + 2) ^ 3)) * N ≤ (S.card : ℝ) ∧
      ∀ h ∈ S, ∀ k, ∃ a len : ℕ, 0 < len ∧ a + len ≤ N ∧
        2 * ((len : ℤ) - 1) < N ∧
        Real.exp (-((p + 2) ^ 3)) ≤
          ‖𝔼 n ∈ Finset.Ico (a : ℤ) (a + len),
            partnerAnchorWeight (U h k) (U h0 k) (Q k) n *
              R k (n + cyclicBranchOffset h (branches k).1) *
              star (R k (n + cyclicBranchOffset h0 (branches k).2))‖ ∧
        Real.exp (-((p + 2) ^ 3)) ≤ (len : ℝ) / N := by
  have hdelta0 : 0 < delta := (Real.exp_pos _).trans_le hdelta
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hHpos : (0 : ℝ) < H.card := (mul_pos (Real.exp_pos _) hN).trans_le hH
  have hHn : H.Nonempty := Finset.card_pos.mp (by exact_mod_cast hHpos)
  obtain ⟨h0, hh0, branches, S, hsub, hSn, hsize, hinterval⟩ :=
    exists_anchored_integer_intervals H hHn U Q R hdelta0 hU hQ hR hcorr
  have hB : 0 ≤ Real.exp (-Real.log 4 * Fintype.card K) * (delta ^ (2 * Fintype.card K) / 2) :=
    mul_nonneg (Real.exp_nonneg _) (by positivity)
  refine ⟨h0, hh0, branches, S, hsub, hSn, ?_, ?_⟩
  · calc
      _ ≤ (Real.exp (-Real.log 4 * Fintype.card K) *
          (delta ^ (2 * Fintype.card K) / 2) * Real.exp (-p)) * N :=
        mul_le_mul_of_nonneg_right (anchored_density_budget hp hm hdelta le_rfl) hN.le
      _ = (Real.exp (-Real.log 4 * Fintype.card K) *
          (delta ^ (2 * Fintype.card K) / 2)) * (Real.exp (-p) * N) := by ring
      _ ≤ (Real.exp (-Real.log 4 * Fintype.card K) *
          (delta ^ (2 * Fintype.card K) / 2)) * H.card := mul_le_mul_of_nonneg_left hH hB
      _ ≤ _ := hsize
  · intro h hh k
    obtain ⟨a, len, hlen, hbound, hshort, hbias, hvol⟩ := hinterval h hh k
    exact ⟨a, len, hlen, hbound, hshort, (anchored_interval_budget hp hm hdelta).trans hbias,
      (anchored_interval_budget hp hm hdelta).trans hvol⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedNarrowReferenceTest
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators Matrix

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (c : LayerSamplerVariables G I n B → ℤ) (x : G → IntegerScalarCubeBox α S.value)

local notation "vars" => LayerSamplerVariables G I n B
local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "sides" => allocatedPrincipalSides B U basis S

omit [DecidableEq α] in
theorem allocatedTrimmedSpatial_whole_reference_window
    (y y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α sides)
    {X : Type*} [Fintype X] (N q : X → ℕ)
    (hN : ∀ d, 0 < N d) (hq : ∀ d, 0 < q d)
    {W τ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ)
    (hbudget : allocatedPhysicalRootBudget B U basis S c ≤ W)
    (r : Option vars × X → ℤ) (hr : ∀ k d, |(r (k,d) : ℝ)| ≤ q d)
    (period modulus : ℕ) (hdiv : ∀ d, q d * period ∣ modulus)
    (hlabel : principalResidueLabel modulus y = principalResidueLabel modulus y₀)
    (hsmall : ∀ d, 2 * (Fintype.card (Option vars) *
      (2 * allocatedPhysicalEntryBudget B U basis S c)) ≤ trimmedSpatialRootScale τ N q d)
    (v : X → (Unit ⊕ α) → ℤ)
    (hv : v ∈ centeredPhysicalCubeWindow
      (allocatedPhysicalCubeRoot B U basis S c x y)
      (allocatedPhysicalCubeDirections B U basis S x y)
      (residueProfileWidth q (trimmedSpatialWidths (K := vars) W τ N))) :
    v + physicalResidueOffsetShift
      (allocatedPhysicalCubeRoot B U basis S c x y)
      (allocatedPhysicalCubeRoot B U basis S c x y₀)
      (allocatedPhysicalCubeDirections B U basis S x y)
      (allocatedPhysicalCubeDirections B U basis S x y₀) r q ∈
      spatialWindow (trimmedSpatialRootScale τ N q) 4 := by
  let H := trimmedSpatialRootScale τ N q
  let shift := physicalResidueOffsetShift
    (allocatedPhysicalCubeRoot B U basis S c x y)
    (allocatedPhysicalCubeRoot B U basis S c x y₀)
    (allocatedPhysicalCubeDirections B U basis S x y)
    (allocatedPhysicalCubeDirections B U basis S x y₀) r q
  have hH (d) : 0 < H d := (trimmedSpatial_scales_pos hW hτ N q d (hN d) (hq d)).1
  have hbound := (allocatedPhysicalResidue_whole_offset_shift B U basis S c x y y₀
    (0 : X → ℤ) r q hq period modulus hdiv hlabel hr).2.2
  have hs : shift ∈ spatialWindow H 1 := by
    have hcoord : ∀ d i, |(shift d i : ℝ)| ≤ H d * (1/2) := by
      intro d i
      have h := hbound d i
      have hh := hsmall d
      change |(shift d i : ℝ)| ≤ _ at h
      change 2 * _ ≤ H d at hh
      linarith
    have h := spatialWindow_of_coordinate_bound H (fun d => (hH d).le)
      (by norm_num : (0 : ℝ) ≤ 1/2) shift hcoord
    norm_num only at h
    exact h
  have hv' : v ∈ spatialWindow H 3 :=
    (mem_spatialWindow_scaled_iff H hH 3 v).mpr
      (allocatedTrimmedSpatial_window_bound B U basis S c x y
        N q hN hq hW hτ hbudget v hv)
  have h := spatialWindow_add H hv' hs
  norm_num only at h
  exact h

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
variable (y y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α
  (allocatedPrincipalSides B U basis S))

local notation "vars" => LayerSamplerVariables G I n B
local notation "cols" => principalSpatialColumns (fun j => c (Sum.inr j)) id y
local notation "refcols" => principalSpatialColumns (fun j => c (Sum.inr j)) id y₀
local notation "ker" => (fun g => c (Sum.inl g) + (x g none : ℤ))
local notation "root" => allocatedPhysicalCubeRoot B U basis S c x y
local notation "dirs" => allocatedPhysicalCubeDirections B U basis S x y
local notation "root₀" => allocatedPhysicalCubeRoot B U basis S c x y₀
local notation "dirs₀" => allocatedPhysicalCubeDirections B U basis S x y₀

theorem allocatedNarrowTrimmed_whole_reference_mass_test (selection : α ↪ G) {M : ℕ}
    {X : Type*} [Fintype X] (N q : X → ℕ) (hN : ∀ d, 0 < N d) (hq : ∀ d, 0 < q d)
    {W τ κ C₀ ρ ξ δ r : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hκ : 0 < κ) (hρ : 0 < ρ)
    (hx : GoodScalarKernelTuple selection κ M x)
    (hbudget : allocatedPhysicalRootBudget B U basis S c ≤ W)
    (hC₀ : 1 ≤ C₀) (hLC : (S.value : ℝ) ≤ C₀) (hWC : W ≤ C₀)
    (hξ : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hsize : ∀ d, 8 * (1 + W) * (q d : ℝ) * ρ ≤ (ξ * τ) * (N d : ℝ))
    (hmesh : anisotropicSpatialMeshThreshold selection (PrincipalTupleIndex B (layerSamplerDegree I n)) C₀ ≤ ρ)
    (hρ8 : 8 * (probabilityProfileLipschitz : ℝ) ≤ ρ)
    (modulus : ℕ) [NeZero modulus]
    (hperiod : integerScalarLattice (Unit ⊕ α) (modulus : ℤ) ≤
      pivotFullImage (selectedSpatialPivot ker (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns ker (scalarCubeDifferenceMatrix x) selection))
    (refined : ℕ) (hdiv : ∀ d, q d * modulus ∣ refined)
    (hlabel : principalResidueLabel refined y = principalResidueLabel refined y₀)
    (hδ : 0 ≤ δ)
    (hρshift : 2 * (Fintype.card (Option vars) *
      (2 * allocatedPhysicalEntryBudget B U basis S c)) ≤ ρ)
    (hρmove : Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) *
      (2 * allocatedPhysicalEntryBudget B U basis S c) ≤ δ * ρ)
    (hr : 0 < r) (base : X → ℤ)
    (cells : Finset (ColumnResiduePattern (Option vars) X q))
    (hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells (narrowTrimmedSpatialWidths W τ ξ N) z)
    (φ : (X → (Unit ⊕ α) → ℤ) → ℂ) {Cφ Z : ℝ}
    (hCφ : 0 ≤ Cφ) (hφ : ∀ v, ‖φ v‖ ≤ Cφ) (hZ : 0 < Z) :
    let H := fun d => trimmedSpatialRootScale τ N q d
    let T := fun d => trimmedSpatialSlopeScale W τ N q d
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    let hV := narrowTrimmedSpatialWidths_pos hW hτ hξ N hN
    let _Q := residueProfileWidth q V
    let hpivot := goodScalarKernelTuple_spatial_det_ne_zero selection x ker hκ hx
    let f := canonicalSpatialSiteDensity selection ker (scalarCubeDifferenceMatrix x) hpivot W S.value
      hW (Nat.cast_pos.mpr S.positive)
    let ψ := fun v : X → (Unit ⊕ α) → ℤ => ∏ d,
      spatialSiteApprox (selectedSpatialPivot ker (scalarCubeDifferenceMatrix x) selection)
        (Matrix.fromCols (selectedSpatialFreeColumns ker (scalarCubeDifferenceMatrix x) selection)
          (liftResidueMatrix (integerResidueMatrix refcols modulus))) modulus f (H d) 4 r (v d)
    let A := ∏ d, ∏ i, physicalSpatialOutputScale α (H d) (T d) S.value i
    let E₀ := anisotropicSpatialError selection (PrincipalTupleIndex B (layerSamplerDegree I n)) M κ C₀ ρ ξ
    let G₀ := (modulus : ℝ) ^ Fintype.card (Unit ⊕ α)
    let E₁ := E₀ + G₀ * (anisotropicSpatialDensityLip selection κ * (1 + W)) * δ
    let E := Fintype.card X * (E₁ + 4 * G₀ * (anisotropicSpatialDensityLip selection κ * (1 + W)) * r) *
      (1 + G₀ * anisotropicSpatialDensityCap selection κ + E₁) ^ Fintype.card X
    let window := spatialWindow H 4
    let F := fun a : cells => physicalResidueReconstruction root₀ dirs₀ base
      (boundedColumnResidueRepresentative q a.val) q
    ‖(∑' z, ((selectedResidueSmoothPMF q cells V hV hmass z).toReal : ℂ) *
        φ (physicalCubeRootDifferences root dirs base z)) / (Z : ℂ) -
      (∑ a : cells, (selectedResidueCellWeight q cells V a : ℂ) *
        ∑ v ∈ window, (ψ v / (A : ℂ)) * φ (F a v)) / (Z : ℂ)‖ ≤
      Cφ * (24 * (probabilityProfileLipschitz : ℝ) * Fintype.card (Option vars × X) / ρ) / Z +
        (∑ a : cells, selectedResidueCellWeight q cells V a *
          ((E / A) * ∑ v ∈ window, ‖φ (F a v)‖)) / Z := by
  classical
  intro H T V hV Q hpivot f ψ A E₀ G₀ E₁ E window F
  have hH (d) : 0 < H d := (trimmedSpatial_scales_pos hW hτ N q d (hN d) (hq d)).1
  have hT (d) : 0 < T d := (trimmedSpatial_scales_pos hW hτ N q d (hN d) (hq d)).2
  have hshiftSmall (d) : 2 * (Fintype.card (Option vars) *
      (2 * allocatedPhysicalEntryBudget B U basis S c)) ≤ H d :=
    hρshift.trans (narrowTrimmedSpatial_scale_lower hW hτ hξ1 hρ.le N q d (hN d) (hq d) (hsize d)).1
  have hmoveSmall (d) : Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) *
      (2 * allocatedPhysicalEntryBudget B U basis S c) ≤ δ * H d :=
    hρmove.trans (mul_le_mul_of_nonneg_left
      (narrowTrimmedSpatial_scale_lower hW hτ hξ1 hρ.le N q d (hN d) (hq d) (hsize d)).1 hδ)
  have hA : 0 < A := Finset.prod_pos (fun d _ => Finset.prod_pos (fun i _ =>
    physicalSpatialOutputScale_pos α (hH d) (hT d) (Nat.cast_pos.mpr S.positive) i))
  have hCR (d) : integerResidueMatrix cols (q d * modulus) =
      integerResidueMatrix refcols (q d * modulus) := by
    apply integerResidueMatrix_reduce _ _ (hdiv d)
    rw [principalSpatialColumns_residue, principalSpatialColumns_residue, hlabel]
  have hphysical (d) : integerResidueMatrix (physicalCubeCoefficient root dirs) (q d * modulus) =
      integerResidueMatrix (physicalCubeCoefficient root₀ dirs₀) (q d * modulus) :=
    integerResidueMatrix_reduce _ _ (hdiv d)
      (allocatedPhysicalCube_residue_of_whole_label B U basis S c x y y₀ refined hlabel)
  have hrep (a : cells) (k) (d) :
      |(boundedColumnResidueRepresentative q a.val (k,d) : ℝ)| ≤ q d := by
    have h := boundedColumnResidueRepresentative_bounds q hq a.val (k,d)
    rw [abs_of_nonneg (by exact_mod_cast h.1 :
      (0 : ℝ) ≤ boundedColumnResidueRepresentative q a.val (k,d))]
    exact_mod_cast h.2.le
  have hwindow (a : cells) (v) (hv : v ∈ centeredPhysicalCubeWindow root dirs Q) :
      v + physicalResidueOffsetShift root root₀ dirs dirs₀
        (boundedColumnResidueRepresentative q a.val) q ∈ window :=
    allocatedTrimmedSpatial_whole_reference_window B U basis S c x y y₀ N q hN hq hW hτ hbudget
      (boundedColumnResidueRepresentative q a.val) (hrep a) modulus refined hdiv hlabel hshiftSmall v
        (narrowTrimmedSpatial_window_subset root dirs hW hτ hξ1 N q hN hv)
  have he (a : cells) (v) (hv : v ∈ window) :
      ‖((A * (((smoothProductPMF Q (residueProfileWidth_pos q V hq hV)).map
        (centeredPhysicalCubeMap root dirs))
          (v - physicalResidueOffsetShift root root₀ dirs dirs₀
            (boundedColumnResidueRepresentative q a.val) q)).toReal : ℝ) : ℂ) - ψ v‖ ≤ E :=
    allocatedNarrowTrimmed_shifted_vector_site_error B U basis S c x y y₀ selection N q hN hq
      hW hτ hκ hρ hx hbudget hC₀ hLC hWC hξ hξ1 hsize hmesh
      modulus hperiod (boundedColumnResidueRepresentative q a.val) (hrep a) hCR hδ
      (fun d i => (allocatedPrincipalColumns_difference_sum_bound B U basis S c x y y₀ i).trans (hmoveSmall d))
      (by norm_num : (0 : ℝ) < 4) hr v ((mem_spatialWindow_scaled_iff H hH 4 v).mp hv)
  have hwidth (z : Option vars × X) : ρ ≤ residueProfileWidth q V z :=
    narrowTrimmedSpatial_residue_width_lower hW hτ hξ1 hρ.le N q hN hq hsize z
  have hrec := physicalSelectedResidue_width_recenter root dirs base q hq cells V hV hmass
    hρ8 hwidth φ hCφ hφ hZ
  have hsite := physicalCenteredResidueMixture_reference_error root root₀ dirs dirs₀ base q hq modulus hphysical
    cells V hV window hwindow ψ φ hA hZ he
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hrec hsite)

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
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))
variable (w w₀ : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U basis S.value a)
  (allocatedPrincipalSides B U basis S))

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "y" => principalAxisJoin grid u w
local notation "y₀" => principalAxisJoin grid u w₀

local notation "vars" => LayerSamplerVariables G I n B
local notation "cols" => principalSpatialColumns (fun j => c (Sum.inr j)) id y
local notation "refcols" => principalSpatialColumns (fun j => c (Sum.inr j)) id y₀
local notation "ker" => (fun g => c (Sum.inl g) + (x g none : ℤ))
local notation "root" => allocatedPhysicalCubeRoot B U basis S c x y
local notation "dirs" => allocatedPhysicalCubeDirections B U basis S x y
local notation "root₀" => allocatedPhysicalCubeRoot B U basis S c x y₀
local notation "dirs₀" => allocatedPhysicalCubeDirections B U basis S x y₀

theorem allocatedNarrowTrimmed_reference_mass_test (selection : α ↪ G) {M : ℕ}
    {X : Type*} [Fintype X] (N q : X → ℕ) (hN : ∀ d, 0 < N d) (hq : ∀ d, 0 < q d)
    {W τ κ C₀ ρ ξ δ r : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hκ : 0 < κ) (hρ : 0 < ρ)
    (hx : GoodScalarKernelTuple selection κ M x)
    (hbudget : allocatedPhysicalRootBudget B U basis S c ≤ W)
    (hC₀ : 1 ≤ C₀) (hLC : (S.value : ℝ) ≤ C₀) (hWC : W ≤ C₀)
    (hξ : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hsize : ∀ d, 8 * (1 + W) * (q d : ℝ) * ρ ≤ (ξ * τ) * (N d : ℝ))
    (hmesh : anisotropicSpatialMeshThreshold selection (PrincipalTupleIndex B (layerSamplerDegree I n)) C₀ ≤ ρ)
    (hρ8 : 8 * (probabilityProfileLipschitz : ℝ) ≤ ρ)
    (modulus : ℕ) [NeZero modulus]
    (hperiod : integerScalarLattice (Unit ⊕ α) (modulus : ℤ) ≤
      pivotFullImage (selectedSpatialPivot ker (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns ker (scalarCubeDifferenceMatrix x) selection))
    (refined : ℕ) (hdiv : ∀ d, q d * modulus ∣ refined)
    (hlabel : principalResidueLabel refined w = principalResidueLabel refined w₀)
    (hδ : 0 ≤ δ)
    (hρshift : 2 * (Fintype.card (Option vars) *
      (2 * allocatedPhysicalEntryBudget B U basis S c)) ≤ ρ)
    (hρmove : Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) *
      (2 * allocatedPhysicalEntryBudget B U basis S c) ≤ δ * ρ)
    (hr : 0 < r) (base : X → ℤ)
    (cells : Finset (ColumnResiduePattern (Option vars) X q))
    (hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells (narrowTrimmedSpatialWidths W τ ξ N) z)
    (φ : (X → (Unit ⊕ α) → ℤ) → ℂ) {Cφ Z : ℝ}
    (hCφ : 0 ≤ Cφ) (hφ : ∀ v, ‖φ v‖ ≤ Cφ) (hZ : 0 < Z) :
    let H := fun d => trimmedSpatialRootScale τ N q d
    let T := fun d => trimmedSpatialSlopeScale W τ N q d
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    let hV := narrowTrimmedSpatialWidths_pos hW hτ hξ N hN
    let _Q := residueProfileWidth q V
    let hpivot := goodScalarKernelTuple_spatial_det_ne_zero selection x ker hκ hx
    let f := canonicalSpatialSiteDensity selection ker (scalarCubeDifferenceMatrix x) hpivot W S.value
      hW (Nat.cast_pos.mpr S.positive)
    let ψ := fun v : X → (Unit ⊕ α) → ℤ => ∏ d,
      spatialSiteApprox (selectedSpatialPivot ker (scalarCubeDifferenceMatrix x) selection)
        (Matrix.fromCols (selectedSpatialFreeColumns ker (scalarCubeDifferenceMatrix x) selection)
          (liftResidueMatrix (integerResidueMatrix refcols modulus))) modulus f (H d) 4 r (v d)
    let A := ∏ d, ∏ i, physicalSpatialOutputScale α (H d) (T d) S.value i
    let E₀ := anisotropicSpatialError selection (PrincipalTupleIndex B (layerSamplerDegree I n)) M κ C₀ ρ ξ
    let G₀ := (modulus : ℝ) ^ Fintype.card (Unit ⊕ α)
    let E₁ := E₀ + G₀ * (anisotropicSpatialDensityLip selection κ * (1 + W)) * δ
    let E := Fintype.card X * (E₁ + 4 * G₀ * (anisotropicSpatialDensityLip selection κ * (1 + W)) * r) *
      (1 + G₀ * anisotropicSpatialDensityCap selection κ + E₁) ^ Fintype.card X
    let window := spatialWindow H 4
    let F := fun a : cells => physicalResidueReconstruction root₀ dirs₀ base
      (boundedColumnResidueRepresentative q a.val) q
    ‖(∑' z, ((selectedResidueSmoothPMF q cells V hV hmass z).toReal : ℂ) *
        φ (physicalCubeRootDifferences root dirs base z)) / (Z : ℂ) -
      (∑ a : cells, (selectedResidueCellWeight q cells V a : ℂ) *
        ∑ v ∈ window, (ψ v / (A : ℂ)) * φ (F a v)) / (Z : ℂ)‖ ≤
      Cφ * (24 * (probabilityProfileLipschitz : ℝ) * Fintype.card (Option vars × X) / ρ) / Z +
        (∑ a : cells, selectedResidueCellWeight q cells V a *
          ((E / A) * ∑ v ∈ window, ‖φ (F a v)‖)) / Z := by
  classical
  exact allocatedNarrowTrimmed_whole_reference_mass_test B U basis S c x y y₀
    selection N q hN hq hW hτ hκ hρ hx hbudget hC₀ hLC hWC hξ hξ1 hsize hmesh
    hρ8 modulus hperiod refined hdiv
    (by rw [principalResidueLabel_join, principalResidueLabel_join, hlabel])
    hδ hρshift hρmove hr base cells hmass φ hCφ hφ hZ

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedReferenceJetMass
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory VectorPolynomial
open scoped BigOperators Classical

theorem exists_physical_jet_density_mass (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {X : Type*} [Fintype X] [DecidableEq X]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] {F : Type*} [Fintype F]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card X : ℝ) ≤ P)
    (_hdim : (Fintype.card (Option (Fin q) × X) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := Fin q) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin q) U)] [BorelSpace (CoefficientTorus (K := Fin q) U)]
    (μ : Measure (CoefficientTorus (K := Fin q) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    {C : ℝ} (_hC : 0 ≤ C) (_hCP : C ≤ Real.exp P)
    (frequency : F → ∀ j, (Fin q →₀ ℕ) → J j → ℤ)
    (_hbound : ∀ a j e, e.degree ≤ j.val + 1 → ∀ t, |(frequency a j e t : ℝ)| ≤ C)
    (c : F → ℂ) {B : ℝ} (_hB : 0 ≤ B) (_hBP : B ≤ Real.exp P)
    (_hcoefficients : (∑ a, ‖c a‖) ≤ B)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j e, coefficients (p j) e ∈ U j)
    (cover : ℕ) (_hcover : 0 < cover) (_hcoverP : (cover : ℝ) ≤ Real.exp P)
    (stride : X → ℕ) (_hs : ∀ x, 0 < stride x)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ x, (stride x : ℝ) ≤ S)
    (H : X → ℝ) (_hsize : ∀ x, Real.exp ((P + A) ^ A) ≤ H x)
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) H R (U j) (p j))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (cells : Finset (ColumnResiduePattern (Option (Fin q)) X stride)) (_hcells : cells.Nonempty)
    (V : Option (Fin q) × X → ℝ) (_hV : ∀ z, 0 < V z) (_hwidth : ∀ z, ρ * H z.2 ≤ V z)
    (g : EuclideanJetLayers U (fun j : Fin m => BoundedBooleanJet (Fin q) (j.val + 1)) → ℝ)
    (_hg : Integrable g
      (Measure.pi (fun j => Measure.pi (fun _ : BoundedBooleanJet (Fin q) (j.val + 1) => ν j))))
    (_hgmass : (∫ y, g y ∂(Measure.pi (fun j =>
      Measure.pi (fun _ : BoundedBooleanJet (Fin q) (j.val + 1) => ν j)))) = 1)
    {η : ℝ} (_hη : 0 ≤ η)
    (_happrox : ∀ y, ‖(g (standardPhysicalJetMap U y) : ℂ) -
      coefficientTorusFourierSum U frequency c y‖ ≤ η),
    ∃ _hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells V z,
      |selectedResidueDensityMass stride cells V
        (fun z => g (physicalCubeEuclideanSample U cover p hm (standardPhysicalCubeOutput z))) - 1| ≤
          2 * η + ε := by
  obtain ⟨A, hA, hcomparison⟩ := exists_affine_coefficient_cover_haar_approximation m
  refine ⟨A, hA, ?_⟩
  intro X _ _ J _ F _ P hP hn hdim U _ _ _ μ _ _ ν _ _ C hC hCP frequency hbound c B
    hB hBP hcoefficients p hp hm cover hcover hcoverP stride hs R S ρ ε hS hSP hρ hε
    hρP hεP hstride H hsize hrank hR cells hcells V hV hwidth g hg hgmass η hη happrox
  obtain ⟨hg', hmass⟩ := standardPhysicalJetMap_density_mass U μ ν g hg hgmass
  obtain ⟨hZ, he⟩ := hcomparison hP hn hdim U μ hC hCP frequency hbound c hB hBP
    hcoefficients p hp hm cover hcover hcoverP stride hs hS hSP hρ hε hρP hεP hstride
    H hsize hrank hR cells hcells V hV hwidth
    (fun y => (g (standardPhysicalJetMap U y) : ℂ)) hg'.ofReal hη happrox
  refine ⟨hZ, ?_⟩
  rw [integral_complex_ofReal, hmass, Complex.ofReal_one] at he
  simp_rw [coefficientCoverSample_standardPhysicalJet U cover p hp hm] at he
  rw [← selectedResidueDensityMass_complex stride cells V hV hZ,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at he
  exact he

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory VectorPolynomial
open scoped BigOperators Classical

theorem exists_physical_jet_singleton_window_mass (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {X : Type*} [Fintype X] [DecidableEq X]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] {F : Type*} [Fintype F]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card X : ℝ) ≤ P)
    (_hdim : (Fintype.card (Option (Fin q) × X) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := Fin q) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin q) U)] [BorelSpace (CoefficientTorus (K := Fin q) U)]
    (μ : Measure (CoefficientTorus (K := Fin q) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    {C : ℝ} (_hC : 0 ≤ C) (_hCP : C ≤ Real.exp P)
    (frequency : F → ∀ j, (Fin q →₀ ℕ) → J j → ℤ)
    (_hbound : ∀ a j e, e.degree ≤ j.val + 1 → ∀ t, |(frequency a j e t : ℝ)| ≤ C)
    (c : F → ℂ) {B : ℝ} (_hB : 0 ≤ B) (_hBP : B ≤ Real.exp P)
    (_hcoefficients : (∑ a, ‖c a‖) ≤ B)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j e, coefficients (p j) e ∈ U j)
    (cover : ℕ) (_hcover : 0 < cover) (_hcoverP : (cover : ℝ) ≤ Real.exp P)
    (stride : X → ℕ) (_hs : ∀ x, 0 < stride x)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ x, (stride x : ℝ) ≤ S)
    (H : X → ℝ) (_hsize : ∀ x, Real.exp ((P + A) ^ A) ≤ H x)
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) H R (U j) (p j))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (residue : ColumnResiduePattern (Option (Fin q)) X stride)
    (V : Option (Fin q) × X → ℝ) (_hV : ∀ z, 0 < V z) (_hwidth : ∀ z, ρ * H z.2 ≤ V z)
    (_hscale : ∀ z, 8 * (probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth stride V z)
    (g : EuclideanJetLayers U (fun j : Fin m => BoundedBooleanJet (Fin q) (j.val + 1)) → ℝ)
    (_hg0 : ∀ y, 0 ≤ g y)
    (_hg : Integrable g
      (Measure.pi (fun j => Measure.pi (fun _ : BoundedBooleanJet (Fin q) (j.val + 1) => ν j))))
    (_hgmass : (∫ y, g y ∂(Measure.pi (fun j =>
      Measure.pi (fun _ : BoundedBooleanJet (Fin q) (j.val + 1) => ν j)))) = 1)
    {η : ℝ} (_hη : 0 ≤ η)
    (_happrox : ∀ y, ‖(g (standardPhysicalJetMap U y) : ℂ) -
      coefficientTorusFourierSum U frequency c y‖ ≤ η)
    (window : Finset (X → (Unit ⊕ Fin q) → ℤ))
    (_hresidue : ∀ v ∈ window, columnResiduePattern stride (standardPhysicalCubeFrame v) = residue)
    (_hinner : ∀ v ∈ window, ∀ i, |(standardPhysicalCubeFrame v i : ℝ) / V i| ≤ 1 / 2),
    ∃ _hZ : 0 < ∑' z, selectedResidueSmoothWeight stride {residue} V z,
      (∑ v ∈ window, g (physicalCubeEuclideanSample U cover p hm v)) ≤
        ((3 / 2 : ℝ) ^ Fintype.card (Option (Fin q) × X) *
          (∏ i, residueProfileWidth stride V i) /
          (smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin q) × X)) * (1 + 2 * η + ε) := by
  obtain ⟨A, hA, hmass⟩ := exists_physical_jet_density_mass m q
  refine ⟨A, hA, ?_⟩
  intro X _ _ J _ F _ P hP hn hdim U _ _ _ μ _ _ ν _ _ C hC hCP frequency hbound c B
    hB hBP hcoefficients p hp hm cover hcover hcoverP stride hs R S ρ ε hS hSP hρ hε
    hρP hεP hstride H hsize hrank hR residue V hV hwidth hscale g hg0 hg hgmass η hη happrox
    window hresidue hinner
  obtain ⟨hZ, hclose⟩ := hmass hP hn hdim U μ ν hC hCP frequency hbound c hB hBP
    hcoefficients p hp hm cover hcover hcoverP stride hs hS hSP hρ hε hρP hεP hstride
    H hsize hrank hR {residue} (Finset.singleton_nonempty _) V hV hwidth g hg hgmass hη happrox
  refine ⟨hZ, ?_⟩
  let D := fun z : Option (Fin q) × X → ℤ =>
    g (physicalCubeEuclideanSample U cover p hm (standardPhysicalCubeOutput z))
  let frames := window.image standardPhysicalCubeFrame
  have hresidue' : ∀ z ∈ frames, columnResiduePattern stride z = residue := by
    intro z hz
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
    exact hresidue v hv
  have hinner' : ∀ z ∈ frames, ∀ i, |(z i : ℝ) / V i| ≤ 1 / 2 := by
    intro z hz
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
    exact hinner v hv
  have hraw := selectedResidueDensityMass_singleton_window_bound stride hs residue V hV hscale
    hZ D (fun z => hg0 _) frames hresidue' hinner'
  have hsum : (∑ z ∈ frames, D z) = ∑ v ∈ window, g (physicalCubeEuclideanSample U cover p hm v) := by
    dsimp only [frames]
    rw [Finset.sum_image]
    · simp only [D, standardPhysicalCubeOutput_frame]
    · intro v _ w _ he
      exact standardPhysicalCubeFrame_injective he
  rw [hsum] at hraw
  have hQ : 0 ≤ ∏ i, residueProfileWidth stride V i :=
    Finset.prod_nonneg (fun i _ => (residueProfileWidth_pos stride V hs hV i).le)
  have hfactor : 0 ≤ (3 / 2 : ℝ) ^ Fintype.card (Option (Fin q) × X) *
      (∏ i, residueProfileWidth stride V i) /
      (smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin q) × X) :=
    div_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) hQ)
      (pow_pos smoothProbabilityProfile_pos_zero _).le
  have hupper : selectedResidueDensityMass stride {residue} V D ≤ 1 + 2 * η + ε := by
    have h := (abs_le.mp hclose).2
    change selectedResidueDensityMass stride {residue} V D - 1 ≤ 2 * η + ε at h
    linarith
  exact hraw.trans (mul_le_mul_of_nonneg_left hupper hfactor)

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators Classical

theorem physicalWindow_sum_le_sampled_mass {X : Type*} [Fintype X] {q : ℕ}
    (stride : X → ℕ) (hs : ∀ x, 0 < stride x)
    (residue : ColumnResiduePattern (Option (Fin q)) X stride)
    (V : Option (Fin q) × X → ℝ) (hV : ∀ z, 0 < V z)
    (hscale : ∀ z, 8 * (probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth stride V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight stride {residue} V z)
    (f : (X → (Unit ⊕ Fin q) → ℤ) → ℝ) (hf : ∀ v, 0 ≤ f v)
    (window : Finset (X → (Unit ⊕ Fin q) → ℤ))
    (hresidue : ∀ v ∈ window, columnResiduePattern stride (standardPhysicalCubeFrame v) = residue)
    (hinner : ∀ v ∈ window, ∀ i, |(standardPhysicalCubeFrame v i : ℝ) / V i| ≤ 1 / 2) :
    (∑ v ∈ window, f v) ≤
      ((3 / 2 : ℝ) ^ Fintype.card (Option (Fin q) × X) *
        (∏ i, residueProfileWidth stride V i) /
        (smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin q) × X)) *
          selectedResidueDensityMass stride {residue} V (fun z => f (standardPhysicalCubeOutput z)) := by
  let frames := window.image standardPhysicalCubeFrame
  have hr : ∀ z ∈ frames, columnResiduePattern stride z = residue := by
    intro z hz
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
    exact hresidue v hv
  have hi : ∀ z ∈ frames, ∀ i, |(z i : ℝ) / V i| ≤ 1 / 2 := by
    intro z hz
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
    exact hinner v hv
  have h := selectedResidueDensityMass_singleton_window_bound stride hs residue V hV hscale hZ
    (fun z => f (standardPhysicalCubeOutput z)) (fun z => hf _) frames hr hi
  have he : (∑ z ∈ frames, f (standardPhysicalCubeOutput z)) = ∑ v ∈ window, f v := by
    dsimp only [frames]
    rw [Finset.sum_image]
    · simp only [standardPhysicalCubeOutput_frame]
    · intro v _ w _ he
      exact standardPhysicalCubeFrame_injective he
  rwa [he] at h

theorem physicalReconstruction_sum_le_sampled_mass {X K : Type*} [Fintype X] [Fintype K] {q : ℕ}
    (stride : X → ℕ) (hs : ∀ x, 0 < stride x)
    (root : K → ℤ) (D : Matrix (Fin q) K ℤ)
    (residue : ColumnResiduePattern (Option K) X stride)
    (H : X → ℝ) (hH : ∀ x, 0 < H x)
    (hrows : ∀ x i, (∑ k, |(physicalCubeCoefficient root D i k : ℝ)|) ≤ H x)
    (hscale : ∀ x, 8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * H x)
    (f : (X → (Unit ⊕ Fin q) → ℤ) → ℝ) (hf : ∀ v, 0 ≤ f v) :
    let r := boundedColumnResidueRepresentative stride residue
    let target := columnResiduePattern stride
      (standardPhysicalCubeFrame (physicalCubeRootDifferences root D 0 r))
    let V := referenceJetEnvelopeWidths (q := q) stride H
    0 < ∑' z, selectedResidueSmoothWeight stride {target} V z →
    (∑ v ∈ spatialWindow H 4, f (physicalResidueReconstruction root D 0 r stride v)) ≤
      ((3 / 2 : ℝ) ^ Fintype.card (Option (Fin q) × X) *
        (∏ i, residueProfileWidth stride V i) /
        (smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin q) × X)) *
          selectedResidueDensityMass stride {target} V (fun z => f (standardPhysicalCubeOutput z)) := by
  intro r target V hZ
  let window := (spatialWindow H 4).image (physicalResidueReconstruction root D 0 r stride)
  have hr : ∀ k x, |(r (k,x) : ℝ)| ≤ stride x := by
    intro k x
    have h := boundedColumnResidueRepresentative_bounds stride hs residue (k,x)
    rw [abs_of_nonneg (by exact_mod_cast h.1 : (0 : ℝ) ≤ r (k,x))]
    exact_mod_cast h.2.le
  have hoffset := physicalCube_zero_residue_bound root D stride r hr H hrows
  have hres : ∀ v ∈ window, columnResiduePattern stride (standardPhysicalCubeFrame v) = target := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    exact physicalResidueReconstruction_columnResidue root D 0 r stride w
  have hin : ∀ v ∈ window, ∀ i, |(standardPhysicalCubeFrame v i : ℝ) / V i| ≤ 1 / 2 := by
    intro v hv i
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    exact physicalResidueReconstruction_envelope root D stride hs r H hH hoffset hw i
  have hsc : ∀ z, 8 * (probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth stride V z := by
    intro z
    change _ ≤ residueProfileWidth stride (referenceJetEnvelopeWidths stride H) z
    rw [referenceJetEnvelopeWidths_residue stride hs H]
    exact hscale z.2
  have h := physicalWindow_sum_le_sampled_mass stride hs target V
    (referenceJetEnvelopeWidths_pos stride hs H hH) hsc hZ f hf window hres hin
  have he : (∑ v ∈ window, f v) =
      ∑ v ∈ spatialWindow H 4, f (physicalResidueReconstruction root D 0 r stride v) := by
    dsimp only [window]
    exact Finset.sum_image (fun v _ w _ he => physicalResidueReconstruction_injective root D 0 r stride hs he)
  rwa [he] at h

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory VectorPolynomial
open scoped BigOperators Classical

theorem exists_reference_reconstruction_jet_mass (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {X K : Type*} [Fintype X] [DecidableEq X] [Fintype K]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] {F : Type*} [Fintype F]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card X : ℝ) ≤ P)
    (_hdim : (Fintype.card (Option (Fin q) × X) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := Fin q) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin q) U)] [BorelSpace (CoefficientTorus (K := Fin q) U)]
    (μ : Measure (CoefficientTorus (K := Fin q) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    {C : ℝ} (_hC : 0 ≤ C) (_hCP : C ≤ Real.exp P)
    (frequency : F → ∀ j, (Fin q →₀ ℕ) → J j → ℤ)
    (_hbound : ∀ a j e, e.degree ≤ j.val + 1 → ∀ t, |(frequency a j e t : ℝ)| ≤ C)
    (c : F → ℂ) {B : ℝ} (_hB : 0 ≤ B) (_hBP : B ≤ Real.exp P)
    (_hcoefficients : (∑ a, ‖c a‖) ≤ B)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j e, coefficients (p j) e ∈ U j)
    (cover : ℕ) (_hcover : 0 < cover) (_hcoverP : (cover : ℝ) ≤ Real.exp P)
    (stride : X → ℕ) (_hs : ∀ x, 0 < stride x)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ x, (stride x : ℝ) ≤ S)
    (N : X → ℝ) (_hsize : ∀ x, Real.exp ((P + A) ^ A) ≤ N x)
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) N R (U j) (p j))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (root : K → ℤ) (D : Matrix (Fin q) K ℤ) (base : X → ℤ)
    (residue : ColumnResiduePattern (Option K) X stride)
    (H : X → ℝ) (_hH : ∀ x, 0 < H x)
    (_hrows : ∀ x i, (∑ k, |(physicalCubeCoefficient root D i k : ℝ)|) ≤ H x)
    (_hwidth : ∀ x, ρ * N x ≤ 20 * (stride x : ℝ) * H x)
    (_hscale : ∀ x, 8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * H x)
    (g : EuclideanJetLayers U (fun j : Fin m => BoundedBooleanJet (Fin q) (j.val + 1)) → ℝ)
    (_hg0 : ∀ y, 0 ≤ g y)
    (_hg : Integrable g
      (Measure.pi (fun j => Measure.pi (fun _ : BoundedBooleanJet (Fin q) (j.val + 1) => ν j))))
    (_hgmass : (∫ y, g y ∂(Measure.pi (fun j =>
      Measure.pi (fun _ : BoundedBooleanJet (Fin q) (j.val + 1) => ν j)))) = 1)
    {η : ℝ} (_hη : 0 ≤ η)
    (_happrox : ∀ y, ‖(g (standardPhysicalJetMap U y) : ℂ) -
      coefficientTorusFourierSum U frequency c y‖ ≤ η),
    (∑ v ∈ spatialWindow H 4, g (physicalCubeEuclideanSample U cover p hm
        (physicalResidueReconstruction root D base
          (boundedColumnResidueRepresentative stride residue) stride v))) ≤
      ((3 / 2 : ℝ) ^ Fintype.card (Option (Fin q) × X) *
        (∏ i, residueProfileWidth stride (referenceJetEnvelopeWidths (q := q) stride H) i) /
        (smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin q) × X)) * (1 + 2 * η + ε) := by
  obtain ⟨A, hA, hmass⟩ := exists_physical_jet_singleton_window_mass m q
  refine ⟨A, hA, ?_⟩
  intro X K _ _ _ J _ F _ P hP hn hdim U _ _ _ μ _ _ ν _ _ C hC hCP frequency hbound c B
    hB hBP hcoefficients p hp hm cover hcover hcoverP stride hs R S ρ ε hS hSP hρ hε
    hρP hεP hstride N hsize hrank hR root D base residue H hH hrows hwidth hscale
    g hg0 hg hgmass η hη happrox
  let r := boundedColumnResidueRepresentative stride residue
  let reconstruct := physicalResidueReconstruction root D 0 r stride
  let window := (spatialWindow H 4).image reconstruct
  let targetResidue := columnResiduePattern stride
    (standardPhysicalCubeFrame (physicalCubeRootDifferences root D 0 r))
  let V := referenceJetEnvelopeWidths (q := q) stride H
  have hresidue : ∀ v ∈ window, columnResiduePattern stride (standardPhysicalCubeFrame v) = targetResidue := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    exact physicalResidueReconstruction_columnResidue root D 0 r stride w
  have hr : ∀ k x, |(r (k,x) : ℝ)| ≤ stride x := by
    intro k x
    have h := boundedColumnResidueRepresentative_bounds stride hs residue (k,x)
    rw [abs_of_nonneg (by exact_mod_cast h.1 : (0 : ℝ) ≤ r (k,x))]
    exact_mod_cast h.2.le
  have hoffset := physicalCube_zero_residue_bound root D stride r hr H hrows
  have hinner : ∀ v ∈ window, ∀ i, |(standardPhysicalCubeFrame v i : ℝ) / V i| ≤ 1 / 2 := by
    intro v hv i
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    exact physicalResidueReconstruction_envelope root D stride hs r H hH hoffset hw i
  have hV := referenceJetEnvelopeWidths_pos (q := q) stride hs H hH
  have hscale' : ∀ z, 8 * (probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth stride V z := by
    intro z
    change 8 * (probabilityProfileLipschitz : ℝ) ≤
      residueProfileWidth stride (referenceJetEnvelopeWidths stride H) z
    rw [referenceJetEnvelopeWidths_residue stride hs H]
    exact hscale z.2
  obtain ⟨_, hsum⟩ := hmass hP hn hdim U μ ν hC hCP frequency hbound c hB hBP hcoefficients
    (fun j => translate (fun x => (base x : ℝ)) (p j))
    (fun j => degreeLE_translate (1 : X → ℕ) (fun _ => by norm_num) _ (p j) (hp j))
    (fun j => coefficients_translate_mem (U j) (fun x => (base x : ℝ)) (p j) (hm j))
    cover hcover hcoverP stride hs hS hSP hρ hε hρP hεP hstride N hsize
    (fun j => (hasLayerSamplingRank_translate_iff _ _ N R (U j) (p j) (hp j)).mpr (hrank j))
    hR targetResidue V hV (fun z => hwidth z.2) hscale' g hg0 hg hgmass hη happrox
    window hresidue hinner
  have he := physicalResidueReconstruction_jet_sum U cover p hm root D base r stride hs g
    (spatialWindow H 4)
  exact he.ge.trans hsum

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators Classical

theorem referenceJetEnvelope_volume {X : Type*} [Fintype X] {q : ℕ}
    (stride : X → ℕ) (hs : ∀ x, 0 < stride x) (H : X → ℝ) :
    ((3 / 2 : ℝ) ^ Fintype.card (Option (Fin q) × X) *
      (∏ i, residueProfileWidth stride (referenceJetEnvelopeWidths (q := q) stride H) i) /
      (smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin q) × X)) =
    (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin q) × X) *
      (∏ x, ∏ _i : Unit ⊕ Fin q, H x) := by
  have hprod : (∏ i, residueProfileWidth stride (referenceJetEnvelopeWidths (q := q) stride H) i) =
      20 ^ Fintype.card (Option (Fin q) × X) * (∏ i : Option (Fin q) × X, H i.2) := by
    simp_rw [referenceJetEnvelopeWidths_residue stride hs H]
    rw [Finset.prod_mul_distrib]
    simp only [Finset.prod_const, Finset.card_univ]
  have hcoord : (∏ i : Option (Fin q) × X, H i.2) = ∏ x, ∏ _i : Unit ⊕ Fin q, H x := by
    rw [Fintype.prod_prod_type, Finset.prod_comm]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_option,
      Fintype.card_fin, Fintype.card_sum, Fintype.card_unique, Nat.add_comm]
  rw [hprod, hcoord, ← mul_assoc, ← mul_pow]
  norm_num only [show (3 / 2 : ℝ) * 20 = 30 by norm_num]
  rw [mul_div_right_comm, ← div_pow]

theorem referenceJetEnvelope_anisotropic_volume {X : Type*} [Fintype X] {q : ℕ}
    (stride : X → ℕ) (hs : ∀ x, 0 < stride x) (H T : X → ℝ)
    {W L : ℝ} (hL : L ≠ 0) (hscale : ∀ x, H x = (1 + W) * T x) :
    ((3 / 2 : ℝ) ^ Fintype.card (Option (Fin q) × X) *
      (∏ i, residueProfileWidth stride (referenceJetEnvelopeWidths (q := q) stride H) i) /
      (smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin q) × X)) =
    ((30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin q) × X) *
      (((1 + W) / L) ^ q) ^ Fintype.card X) *
      (∏ x, ∏ i, physicalSpatialOutputScale (Fin q) (H x) (T x) L i) := by
  rw [referenceJetEnvelope_volume stride hs H, physicalSpatial_uniform_volume H T hL hscale]
  simp only [Fintype.card_fin, mul_assoc]

theorem reference_density_spatial_error {K X Y : Type*} [Fintype K] [Fintype X] {q : ℕ}
    (stride : X → ℕ) (cells : Finset (ColumnResiduePattern (Option K) X stride))
    (V : Option K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells V z)
    (root : K → ℤ) (D : Matrix (Fin q) K ℤ) (base : X → ℤ)
    (H T : X → ℝ) {L : ℝ}
    (hA : 0 < ∏ x, ∏ i, physicalSpatialOutputScale (Fin q) (H x) (T x) L i)
    (point : (X → (Unit ⊕ Fin q) → ℤ) → Y) (g : Y → ℝ) (hg : ∀ y, 0 ≤ g y)
    (test : (X → (Unit ⊕ Fin q) → ℤ) → ℂ) (htest : ∀ v, ‖test v‖ ≤ 1)
    {E C : ℝ} (hE : 0 ≤ E)
    (hmass : ∀ a : cells, (∑ v ∈ spatialWindow H 4, g (point
      (physicalResidueReconstruction root D base (boundedColumnResidueRepresentative stride a.val) stride v))) ≤
        C * (∏ x, ∏ i, physicalSpatialOutputScale (Fin q) (H x) (T x) L i)) :
    (∑ a : cells, selectedResidueCellWeight stride cells V a *
      ((E / (∏ x, ∏ i, physicalSpatialOutputScale (Fin q) (H x) (T x) L i)) *
        ∑ v ∈ spatialWindow H 4,
          ‖test (physicalResidueReconstruction root D base
            (boundedColumnResidueRepresentative stride a.val) stride v)‖ *
          g (point (physicalResidueReconstruction root D base
            (boundedColumnResidueRepresentative stride a.val) stride v)))) ≤ E * C := by
  let A := ∏ x, ∏ i, physicalSpatialOutputScale (Fin q) (H x) (T x) L i
  have hbound (a : cells) : (E / A) * (∑ v ∈ spatialWindow H 4,
      ‖test (physicalResidueReconstruction root D base
        (boundedColumnResidueRepresentative stride a.val) stride v)‖ *
      g (point (physicalResidueReconstruction root D base
        (boundedColumnResidueRepresentative stride a.val) stride v))) ≤ E * C := by
    have hs : (∑ v ∈ spatialWindow H 4,
        ‖test (physicalResidueReconstruction root D base
          (boundedColumnResidueRepresentative stride a.val) stride v)‖ *
        g (point (physicalResidueReconstruction root D base
          (boundedColumnResidueRepresentative stride a.val) stride v))) ≤ C * A := by
      apply le_trans _ (hmass a)
      apply Finset.sum_le_sum
      intro v _
      exact (mul_le_mul_of_nonneg_right (htest _) (hg _)).trans_eq (one_mul _)
    have h := mul_le_mul_of_nonneg_left hs (div_nonneg hE hA.le)
    have hA0 : A ≠ 0 := hA.ne'
    have he : E / A * (C * A) = E * C := by field_simp [hA0]
    exact h.trans_eq he
  calc
    _ ≤ ∑ a : cells, selectedResidueCellWeight stride cells V a * (E * C) :=
      Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hbound a)
        (selectedResidueCellWeight_nonneg stride cells V a))
    _ = (∑ a : cells, selectedResidueCellWeight stride cells V a) * (E * C) :=
      (Finset.sum_mul _ _ _).symm
    _ = E * C := by rw [selectedResidueCellWeight_sum stride cells V hV hZ, one_mul]

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators Classical

noncomputable def coarseReferenceMassConstant (q : ℕ) (X : Type*) [Fintype X]
    (W L : ℝ) : ℝ :=
  4 * (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin q) × X) *
    (((1 + W) / L) ^ q) ^ Fintype.card X

theorem coarse_reference_density_spatial_error {K X Y : Type*} [Fintype K] [Fintype X] {q : ℕ}
    (stride : X → ℕ) (cells : Finset (ColumnResiduePattern (Option K) X stride))
    (V : Option K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells V z)
    (root : K → ℤ) (D : Matrix (Fin q) K ℤ) (base : X → ℤ)
    (H T : X → ℝ) {W L : ℝ} (hL : L ≠ 0) (hscale : ∀ x, H x = (1 + W) * T x)
    (hA : 0 < ∏ x, ∏ i, physicalSpatialOutputScale (Fin q) (H x) (T x) L i)
    (point : (X → (Unit ⊕ Fin q) → ℤ) → Y) (g : Y → ℝ) (hg : ∀ y, 0 ≤ g y)
    (test : (X → (Unit ⊕ Fin q) → ℤ) → ℂ) (htest : ∀ v, ‖test v‖ ≤ 1)
    {E : ℝ} (hE : 0 ≤ E)
    (hmass : ∀ a : cells, (∑ v ∈ spatialWindow H 4, g (point
      (physicalResidueReconstruction root D base (boundedColumnResidueRepresentative stride a.val) stride v))) ≤
        (4 * (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin q) × X)) *
          (∏ x, ∏ _i : Unit ⊕ Fin q, H x)) :
    (∑ a : cells, selectedResidueCellWeight stride cells V a *
      ((E / (∏ x, ∏ i, physicalSpatialOutputScale (Fin q) (H x) (T x) L i)) *
        ∑ v ∈ spatialWindow H 4,
          ‖test (physicalResidueReconstruction root D base
            (boundedColumnResidueRepresentative stride a.val) stride v)‖ *
          g (point (physicalResidueReconstruction root D base
            (boundedColumnResidueRepresentative stride a.val) stride v)))) ≤
      E * coarseReferenceMassConstant q X W L := by
  apply reference_density_spatial_error stride cells V hV hZ root D base H T hA point g hg test htest hE
  intro a
  have h := hmass a
  rw [physicalSpatial_uniform_volume H T hL hscale] at h
  simpa only [coarseReferenceMassConstant, Fintype.card_fin, mul_assoc] using h

theorem coarse_reference_mean_spatial_budget {K X Y Ω : Type*}
    [Fintype K] [Fintype X] [Fintype Ω] {q : ℕ}
    (weights : FiniteProbabilityWeights Ω)
    (stride : X → ℕ) (cells : Finset (ColumnResiduePattern (Option K) X stride))
    (V : Option K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells V z)
    (root : K → ℤ) (D : Matrix (Fin q) K ℤ) (base : X → ℤ)
    (H T : X → ℝ) {W L : ℝ} (hL : L ≠ 0) (hscale : ∀ x, H x = (1 + W) * T x)
    (hA : 0 < ∏ x, ∏ i, physicalSpatialOutputScale (Fin q) (H x) (T x) L i)
    (point : (X → (Unit ⊕ Fin q) → ℤ) → Y) (g : Ω → Y → ℝ)
    (hg : ∀ w y, 0 ≤ g w y)
    (test : (X → (Unit ⊕ Fin q) → ℤ) → ℂ) (htest : ∀ v, ‖test v‖ ≤ 1)
    {E offset Z : ℝ} (hE : 0 ≤ E) (hpos : 0 < Z)
    (hmass : ∀ w, weights.weight w ≠ 0 → ∀ a : cells,
      (∑ v ∈ spatialWindow H 4, g w (point (physicalResidueReconstruction root D base
        (boundedColumnResidueRepresentative stride a.val) stride v))) ≤
        (4 * (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin q) × X)) *
          (∏ x, ∏ _i : Unit ⊕ Fin q, H x)) :
    weights.mean (fun w => offset +
      (∑ a : cells, selectedResidueCellWeight stride cells V a *
        ((E / (∏ x, ∏ i, physicalSpatialOutputScale (Fin q) (H x) (T x) L i)) *
          ∑ v ∈ spatialWindow H 4,
            ‖test (physicalResidueReconstruction root D base
              (boundedColumnResidueRepresentative stride a.val) stride v)‖ *
            g w (point (physicalResidueReconstruction root D base
              (boundedColumnResidueRepresentative stride a.val) stride v)))) / Z) ≤
      offset + E * coarseReferenceMassConstant q X W L / Z := by
  rw [← weights.mean_const (offset + E * coarseReferenceMassConstant q X W L / Z)]
  apply weights.mean_mono_on_support
  intro w hw
  apply add_le_add le_rfl
  exact div_le_div_of_nonneg_right
    (coarse_reference_density_spatial_error stride cells V hV hZ root D base H T hL
      hscale hA point (g w) (hg w) test htest hE (hmass w hw)) hpos.le

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory VectorPolynomial
open scoped BigOperators Classical

theorem exists_coarse_reference_jet_mass (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {X K : Type*} [Fintype X] [DecidableEq X] [Fintype K]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] {F : Type*} [Fintype F]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card X : ℝ) ≤ P)
    (_hdim : (Fintype.card (Option (Fin q) × X) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [∀ j, IsZLattice ℝ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (frequency : F → ∀ j, (Fin q →₀ ℕ) → J j → ℤ)
    (_hbound : ∀ a j e, e.degree ≤ j.val + 1 → ∀ t,
      |(frequency a j e t : ℝ)| ≤ Real.exp P)
    (c : F → ℂ) (_hcoefficients : (∑ a, ‖c a‖) ≤ Real.exp P)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j e, coefficients (p j) e ∈ U j)
    (cover : ℕ) (_hcover : 0 < cover) (_hcoverP : (cover : ℝ) ≤ Real.exp P)
    (stride : X → ℕ) (_hs : ∀ x, 0 < stride x)
    {R τ : ℝ} (_hτ : 0 < τ) (_hτP : 1 / τ ≤ Real.exp P)
    (_hstride : ∀ x, (stride x : ℝ) ≤ Real.exp P)
    (N : X → ℝ) (_hsize : ∀ x, Real.exp ((P + A) ^ A) ≤ N x)
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) N R (U j) (p j))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (root : K → ℤ) (D : Matrix (Fin q) K ℤ) (base : X → ℤ)
    (residue : ColumnResiduePattern (Option K) X stride)
    (H : X → ℝ) (_hH : ∀ x, 0 < H x)
    (_hrows : ∀ x i, (∑ k, |(physicalCubeCoefficient root D i k : ℝ)|) ≤ H x)
    (_hwidth : ∀ x, τ * N x ≤ 20 * (stride x : ℝ) * H x)
    (_hscale : ∀ x, 8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * H x)
    (g : EuclideanJetLayers U (fun j : Fin m => BoundedBooleanJet (Fin q) (j.val + 1)) → ℝ)
    (_hg0 : ∀ y, 0 ≤ g y)
    (_hg : Integrable g
      (Measure.pi (fun j => Measure.pi (fun _ : BoundedBooleanJet (Fin q) (j.val + 1) => ν j))))
    (_hgmass : (∫ y, g y ∂(Measure.pi (fun j =>
      Measure.pi (fun _ : BoundedBooleanJet (Fin q) (j.val + 1) => ν j)))) = 1)
    (_happrox : ∀ y : CoefficientTorus (K := Fin q) U,
      ‖(g (standardPhysicalJetMap U y) : ℂ) - coefficientTorusFourierSum U frequency c y‖ ≤ 1),
    (∑ v ∈ spatialWindow H 4, g (physicalCubeEuclideanSample U cover p hm
        (physicalResidueReconstruction root D base
          (boundedColumnResidueRepresentative stride residue) stride v))) ≤
      (4 * (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin q) × X)) *
        (∏ x, ∏ _i : Unit ⊕ Fin q, H x) := by
  obtain ⟨A, hA, hmass⟩ := exists_reference_reconstruction_jet_mass m q
  refine ⟨A, hA, ?_⟩
  intro X K _ _ _ J _ F _ P hP hn hdim U _ ν _ _ frequency hbound c hcoefficients
    p hp hm cover hcover hcoverP stride hs R τ hτ hτP hstride N hsize hrank hR
    root D base residue H hH hrows hwidth hscale g hg0 hg hgmass happrox
  let _ := coefficientTorus_compact_of_lattice (K := Fin q) U
  let _ : MeasurableSpace (CoefficientTorus (K := Fin q) U) := borel _
  let _ : BorelSpace (CoefficientTorus (K := Fin q) U) := ⟨rfl⟩
  have he := (Real.exp_pos P).le
  have h := hmass hP hn hdim U (probabilityAddHaar _) ν he le_rfl frequency hbound c
    he le_rfl hcoefficients p hp hm cover hcover hcoverP stride hs he le_rfl hτ
    (show (0 : ℝ) < 1 by norm_num) hτP (by simpa using Real.one_le_exp hP)
    hstride N hsize hrank hR root D base residue H hH hrows hwidth hscale
    g hg0 hg hgmass (show (0 : ℝ) ≤ 1 by norm_num) happrox
  rw [referenceJetEnvelope_volume stride hs H] at h
  convert h using 1
  ring

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators Classical

theorem physicalReconstruction_normalized_mass_le {X K : Type*} [Fintype X] [Fintype K] {dim : ℕ}
    (stride : X → ℕ) (hs : ∀ x, 0 < stride x)
    (root : K → ℤ) (D : Matrix (Fin dim) K ℤ)
    (residue : ColumnResiduePattern (Option K) X stride) (base : X → ℤ)
    (H T : X → ℝ) (hH : ∀ x, 0 < H x) (hT : ∀ x, 0 < T x)
    {W L : ℝ} (hW : 0 ≤ W) (hL : 0 < L) (hscale : ∀ x, H x = (1 + W) * T x)
    (hrows : ∀ x i, (∑ k, |(physicalCubeCoefficient root D i k : ℝ)|) ≤ H x)
    (hscaleLarge : ∀ x, 8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * H x)
    (f : (X → (Unit ⊕ Fin dim) → ℤ) → ℝ) (hf : ∀ v, 0 ≤ f v) {M : ℝ} :
    let r := boundedColumnResidueRepresentative stride residue
    let target := columnResiduePattern stride (standardPhysicalCubeFrame (physicalCubeRootDifferences root D 0 r))
    let V := referenceJetEnvelopeWidths (q := dim) stride H
    (∃ _hZ : 0 < ∑' z, selectedResidueSmoothWeight stride {target} V z,
      selectedResidueDensityMass stride {target} V
        (fun z => f (translatePhysicalCube base (standardPhysicalCubeOutput z))) ≤ M) →
    (∑ v ∈ spatialWindow H 4, f (physicalResidueReconstruction root D base r stride v)) /
      (∏ x, ∏ i, physicalSpatialOutputScale (Fin dim) (H x) (T x) L i) ≤
        ((30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
          (((1 + W) / L) ^ dim) ^ Fintype.card X) * M := by
  intro r target V hmass
  obtain ⟨hZ, hbound⟩ := hmass
  let volume := ∏ x, ∏ i, physicalSpatialOutputScale (Fin dim) (H x) (T x) L i
  let factor := (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
    (((1 + W) / L) ^ dim) ^ Fintype.card X
  have hvolume : 0 < volume := Finset.prod_pos (fun x _ => Finset.prod_pos (fun i _ =>
    physicalSpatialOutputScale_pos (Fin dim) (hH x) (hT x) hL i))
  have hfactor : 0 ≤ factor := mul_nonneg
    (pow_nonneg (div_nonneg (by norm_num) smoothProbabilityProfile_pos_zero.le) _)
    (pow_nonneg (pow_nonneg (div_nonneg (by linarith only [hW]) hL.le) _) _)
  have hraw := physicalReconstruction_sum_le_sampled_mass stride hs root D residue H hH hrows hscaleLarge
    (fun v => f (translatePhysicalCube base v)) (fun v => hf _) hZ
  rw [referenceJetEnvelope_anisotropic_volume stride hs H T hL.ne' hscale] at hraw
  have hsum : (∑ v ∈ spatialWindow H 4, f (physicalResidueReconstruction root D base r stride v)) =
      ∑ v ∈ spatialWindow H 4, f (translatePhysicalCube base (physicalResidueReconstruction root D 0 r stride v)) := by
    apply Finset.sum_congr rfl
    intro v _
    exact congrArg f (physicalResidueReconstruction_translate root D base r stride v)
  apply (div_le_iff₀ hvolume).2
  rw [hsum]
  calc
    _ ≤ (factor * volume) * M := hraw.trans
      (mul_le_mul_of_nonneg_left hbound (mul_nonneg hfactor hvolume.le))
    _ = (factor * M) * volume := by ring

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory Polynomial
open scoped BigOperators Classical NNReal

theorem exists_allocated_reference_jet_mass (m q : ℕ) :
    ∃ A T : ℕ, 2 ≤ A ∧ 2 ≤ T ∧ ∀ {G : Type*} [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
    (c : LayerSamplerVariables G I n B → ℤ) (x : G → IntegerScalarCubeBox (Fin q) S.value)
    {P : ℝ} (_hP : 0 ≤ P) (_hG : (Fintype.card G : ℝ) ≤ P)
    (_hc : ∀ g, |(c (.inl g) : ℝ)| ≤ Real.exp P) (_hL : (S.value : ℝ) ≤ Real.exp P)
    {M : ℕ} (_hperiod : HasBoundedScalarPeriod (scalarCubeDifferenceMatrix x).mulVecLin.range M),
    ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ Real.exp ((P + A) ^ A) ∧
    ∀ (y : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin q) (allocatedPrincipalSides B U b S))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (SiteTorus (Finset (Fin q)) U)] [BorelSpace (SiteTorus (Finset (Fin q)) U)]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (C V : Fin m → ℝ≥0)
    (_hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm z‖ ≤ Cinv j * ‖z‖)
    (_hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)],
    let density := allocatedCoefficientDensity B U b hb o hR hσ S
    let cap := (allocatedAmbientFactorCap (G := G) B R σ S.value V : ℝ) ^
      Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m)
    let root := allocatedPhysicalCubeRoot B U b S c x y
    let dirs := allocatedPhysicalCubeDirections B U b S x y
    let F := euclideanCoefficientJetMap U root dirs
      (fun j => (Subtype.val : BoundedBooleanJet (Fin q) (j.val + 1) → Finset (Fin q)))
    let cover := quotientIntegerCover (coefficientIntegerLattice U) d
    let ξ := Measure.pi (fun j => Measure.pi (fun _ : BoundedBooleanJet (Fin q) (j.val + 1) => ν j))
    ∃ f : EuclideanJetLayers U (fun j => BoundedBooleanJet (Fin q) (j.val + 1)) → ℝ,
      Continuous f ∧ (∀ z, f z ∈ Set.Icc (0 : ℝ) cap) ∧ Integrable f ξ ∧
      (∫ z, f z ∂ξ) = 1 ∧
      (realDensityMeasure μ (fun z => density (cover z))).map F = realDensityMeasure ξ f ∧
      ∀ (_hm : (m : ℝ) ≤ P)
        (_hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
        (_hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (_hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
        (_hcount : ∀ j : Fin m,
          (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ P)
        (_hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (_hn : ∀ j, (n j : ℝ) ≤ P)
        (_hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
        (_hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
        (_hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (_hVP : ∀ j, (V j : ℝ) ≤ Real.exp P),
        (∀ {δ : ℝ} (_hδ : 0 < δ) (_hδP : δ⁻¹ ≤ Real.exp P),
        let Q := allocatedJetFourierBudget m q A P
        ∃ (Index : Type) (inst : Fintype Index), letI := inst
        ∃ (frequency : Index → ∀ j, (Fin q →₀ ℕ) → J j → ℤ) (coeff : Index → ℂ),
          (∀ a j e, e.degree ≤ j.val + 1 → ∀ t, |(frequency a j e t : ℝ)| ≤ Real.exp Q) ∧
          (∑ a, ‖coeff a‖) ≤ Real.exp Q ∧
          ∀ z : CoefficientTorus (K := Fin q) U,
            ‖(f (standardPhysicalJetMap U z) : ℂ) - coefficientTorusFourierSum U frequency coeff z‖ ≤ δ) ∧
        ∀ {X : Type*} [Fintype X] [DecidableEq X]
          {Pmass : ℝ} (_hQ : allocatedJetFourierBudget m q A P ≤ Pmass)
          (_hX : (Fintype.card X : ℝ) ≤ Pmass)
          (_hdim : (Fintype.card (Option (Fin q) × X) : ℝ) ≤ Pmass)
          (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
          (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
          (hm : ∀ j e, coefficients (p j) e ∈ U j)
          (N stride : X → ℕ) (_hs : ∀ t, 0 < stride t)
          {Rrank W τ ξ₀ ρ : ℝ} (_hW : 0 ≤ W) (_hτ : 0 < τ) (_hξ : ξ₀ ≤ 1) (_hρ : 0 < ρ)
          (_hτP : 1 / τ ≤ Real.exp Pmass) (_hstride : ∀ t, (stride t : ℝ) ≤ Real.exp Pmass)
          (_hsize : ∀ t, Real.exp ((Pmass + T) ^ T) ≤ (N t : ℝ))
          (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) Rrank (U j) (p j))
          (_hRank : Real.exp ((Pmass + T) ^ T) ≤ Rrank)
          (_hspatial : ∀ t, 8 * (1 + W) * (stride t : ℝ) * ρ ≤ (ξ₀ * τ) * (N t : ℝ))
          (_hρ8 : 8 * (probabilityProfileLipschitz : ℝ) ≤ ρ)
          (_hρshift : 2 * (Fintype.card (Option (LayerSamplerVariables G I n B)) *
            (2 * allocatedPhysicalEntryBudget B U b S c)) ≤ ρ)
          (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin q) (allocatedPrincipalSides B U b S))
          (base : X → ℤ)
          (residue : ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride),
          let H := trimmedSpatialRootScale τ N stride
          (∑ v ∈ spatialWindow H 4, f (physicalCubeEuclideanSample U d p hm
              (physicalResidueReconstruction (allocatedPhysicalCubeRoot B U b S c x y₀)
                (allocatedPhysicalCubeDirections B U b S x y₀) base
                (boundedColumnResidueRepresentative stride residue) stride v))) ≤
            (4 * (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin q) × X)) *
              (∏ t, ∏ _i : Unit ⊕ Fin q, H t) := by
  obtain ⟨A, hA, hdata⟩ := exists_allocated_jet_fourier_data m q
  obtain ⟨T, hT, hmass⟩ := exists_coarse_reference_jet_mass m q
  refine ⟨A, T, hA, hT, ?_⟩
  intro G _ I _ n B _ J _ U b R σ S c x P hP hG hc hL M hperiod
  obtain ⟨d, hd, hdb, hdata⟩ := hdata B U b S c x hP hG hc hL hperiod
  refine ⟨d, hd, hdb, ?_⟩
  intro y _ _ _ _ _ _ hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall μ _ _ ν _ _
    density cap root dirs F cover ξ
  obtain ⟨f, hfc, hfb, hfi, hfm, hflaw, hfourier⟩ :=
    hdata y hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall μ ν
  refine ⟨f, hfc, hfb, hfi, hfm, hflaw, ?_⟩
  intro hm₀ hK hRP hσP hcount hI hn hJ hAP hCP hVP
  refine ⟨fun hδ hδP => hfourier hm₀ hK hRP hσP hcount hI hn hJ hAP hCP hVP hδ hδP, ?_⟩
  intro X _ _ Pmass hQ hX hdim p hp hm N stride hs Rrank W τ ξ₀ ρ hW hτ hξ hρ
    hτP hstride hsize hrank hRank hspatial hρ8 hρshift y₀ base residue H
  obtain ⟨Index, inst, frequency, coeff, hfreq, hcoeff, herr⟩ :=
    hfourier hm₀ hK hRP hσP hcount hI hn hJ hAP hCP hVP
      (show (0 : ℝ) < 1 by norm_num) (by simpa using Real.one_le_exp hP)
  let _ := inst
  have hPmass := (allocatedJetFourierBudget_nonneg m q A hP).trans hQ
  have hN (t : X) : 0 < N t := by
    exact_mod_cast (Real.exp_pos _).trans_le (hsize t)
  have hgeometry := allocatedNarrow_reference_jet_geometry B U b S c x y₀ N stride hN hs
    hW hτ hξ hρ hspatial hρ8 hρshift
  have hcoverP : (d : ℝ) ≤ Real.exp Pmass :=
    hdb.trans (Real.exp_le_exp.mpr ((allocatedJetFourierBudget_dominates m q A hP).1.trans hQ))
  exact hmass hPmass hX hdim U ν frequency
    (fun a j e he t => (hfreq a j e he t).trans (Real.exp_le_exp.mpr hQ)) coeff
    (hcoeff.trans (Real.exp_le_exp.mpr hQ)) p hp hm d hd hcoverP stride hs hτ hτP
    hstride (fun t => (N t : ℝ)) hsize hrank hRank
    (allocatedPhysicalCubeRoot B U b S c x y₀) (allocatedPhysicalCubeDirections B U b S x y₀)
    base residue H (fun t => (hgeometry t).1) (fun t => (hgeometry t).2.1)
    (fun t => (hgeometry t).2.2.1) (fun t => (hgeometry t).2.2.2)
    f (fun z => (hfb z).1) hfi hfm herr

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CoefficientSquareSpatialBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open BooleanCubeKernel
open scoped BigOperators

def coefficientErrorVolumeLog {A : Type*} [Semiring A] (P : A) : A := P ^ 2 * (P + 61)

def coefficientErrorSpatialLog {A : Type*} [Semiring A] (P : A) : A :=
  P * (P ^ 3 + anisotropicSpatialCapLog P) + coefficientErrorVolumeLog P

theorem coefficientErrorSpatialLog_nonneg {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ coefficientErrorSpatialLog P := by
  have h := anisotropicSpatialCapLog_nonneg hP
  unfold coefficientErrorSpatialLog coefficientErrorVolumeLog
  positivity

theorem coefficientErrorPeriod_exp_sq {m M period : ℕ} {P : ℝ} (hP : 0 ≤ P)
    (hm : ((m + 1 : ℕ) : ℝ) ≤ P) (hM : (M : ℝ) ≤ Real.exp P)
    (hperiod : period ≤ M ^ (m + 1)) : (period : ℝ) ≤ Real.exp (P ^ 2) := by
  have hcast : (period : ℝ) ≤ (M : ℝ) ^ (m + 1) := by exact_mod_cast hperiod
  exact hcast.trans (by
    simpa only [pow_two] using pow_le_exp_mul_of_le_exp (Nat.cast_nonneg _) hM hP (m + 1) hm)

theorem referenceErrorVolumeFactor_exp_bound (q : ℕ) (X : Type*) [Fintype X]
    {P D W L : ℝ} (hP : 0 ≤ P) (hq : ((q + 1 : ℕ) : ℝ) ≤ P)
    (hX : (Fintype.card X : ℝ) ≤ P) (hL : 1 ≤ L) (hW : 0 ≤ W)
    (hD : D ≤ Real.exp P) (hWL : W ≤ D * L) :
    (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin q) × X) *
        (((1 + W) / L) ^ q) ^ Fintype.card X ≤ Real.exp (coefficientErrorVolumeLog P) := by
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hq' : (q : ℝ) + 1 ≤ P := by simpa only [Nat.cast_add, Nat.cast_one] using hq
  have hcount : (Fintype.card (Option (Fin q) × X) : ℝ) ≤ P ^ 2 := by
    simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    exact (mul_le_mul hq' hX (Nat.cast_nonneg _) hP).trans_eq (pow_two P).symm
  have hprofile0 := smoothProbabilityProfile_pos_zero
  have hprofile : 30 / smoothProbabilityProfile 0 ≤ Real.exp 60 := by
    have hi := smoothProbabilityProfile_inner_lower 0 (by norm_num)
    apply le_trans (show 30 / smoothProbabilityProfile 0 ≤ 60 from
      (div_le_iff₀ hprofile0).mpr (by linarith))
    linarith [Real.add_one_le_exp (60 : ℝ)]
  have hprofilePower := pow_le_exp_mul_of_le_exp (by positivity) hprofile
    (by norm_num : (0 : ℝ) ≤ 60) _ hcount
  have hratio0 : 0 ≤ (1 + W) / L := by positivity
  have hratio : (1 + W) / L ≤ Real.exp (P + 1) := by
    apply (show (1 + W) / L ≤ 1 + D from (div_le_iff₀ hL0).mpr (by nlinarith)).trans
    exact one_add_le_exp_succ hP hD
  have hqPower := pow_le_exp_mul_of_le_exp hratio0 hratio (by positivity : 0 ≤ P + 1)
    q (by linarith : (q : ℝ) ≤ P)
  have hXPower := pow_le_exp_mul_of_le_exp (pow_nonneg hratio0 q) hqPower
    (by positivity : 0 ≤ P * (P + 1)) _ hX
  calc
    _ ≤ Real.exp (P ^ 2 * 60) * Real.exp (P * (P * (P + 1))) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; unfold coefficientErrorVolumeLog; ring

theorem coarseReferenceMassConstant_exp_bound (q : ℕ) (X : Type*) [Fintype X]
    {P D W L : ℝ} (hP : 0 ≤ P) (hq : ((q + 1 : ℕ) : ℝ) ≤ P)
    (hX : (Fintype.card X : ℝ) ≤ P) (hL : 1 ≤ L) (hW : 0 ≤ W)
    (hD : D ≤ Real.exp P) (hWL : W ≤ D * L) :
    coarseReferenceMassConstant q X W L ≤ Real.exp (coefficientErrorVolumeLog P + 4) := by
  have h := referenceErrorVolumeFactor_exp_bound q X hP hq hX hL hW hD hWL
  have hprofile0 := smoothProbabilityProfile_pos_zero
  unfold coarseReferenceMassConstant
  rw [mul_assoc]
  calc
    _ ≤ Real.exp 4 * Real.exp (coefficientErrorVolumeLog P) := mul_le_mul
      (by linarith [Real.add_one_le_exp (4 : ℝ)]) h (by positivity) (by positivity)
    _ = _ := by rw [← Real.exp_add, add_comm]

theorem coefficientErrorSpatialFactor_exp_bound {G : Type*} [Fintype G] (q : ℕ)
    (X : Type*) [Fintype X] (selection : Fin q ↪ G) {M period : ℕ} {P D W L : ℝ}
    (hP : 0 ≤ P) (hM : 0 < M) (hMP : (M : ℝ) ≤ Real.exp P)
    (hperiod : (period : ℝ) ≤ Real.exp (P ^ 2))
    (hq : ((q + 1 : ℕ) : ℝ) ≤ P) (hG : (Fintype.card G : ℝ) ≤ P)
    (hX : (Fintype.card X : ℝ) ≤ P) (hL : 1 ≤ L) (hW : 0 ≤ W)
    (hD : D ≤ Real.exp P) (hWL : W ≤ D * L) :
    let Cψ := ((period : ℝ) ^ Fintype.card (Unit ⊕ Fin q) *
      anisotropicSpatialDensityCap selection (1 / (M : ℝ))) ^ Fintype.card X
    let Vsp := (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin q) × X) *
      (((1 + W) / L) ^ q) ^ Fintype.card X
    0 ≤ Cψ * Vsp ∧ Cψ * Vsp ≤ Real.exp (coefficientErrorSpatialLog P) := by
  intro Cψ Vsp
  have hj : (Fintype.card (Unit ⊕ Fin q) : ℝ) ≤ P := by
    simpa [Nat.add_comm] using hq
  have hc := anisotropicSpatialDensityCap_exp_bound selection hP hM hMP hj hG
  have hc0 := anisotropicSpatialDensityCap_nonneg selection (by positivity : 0 ≤ 1 / (M : ℝ))
  have hh : (period : ℝ) ^ Fintype.card (Unit ⊕ Fin q) ≤ Real.exp (P ^ 3) :=
    (pow_le_exp_mul_of_le_exp (Nat.cast_nonneg _) hperiod (sq_nonneg P) _ hj).trans_eq
      (congrArg Real.exp (by ring))
  have hb : (period : ℝ) ^ Fintype.card (Unit ⊕ Fin q) *
      anisotropicSpatialDensityCap selection (1 / (M : ℝ)) ≤
      Real.exp (P ^ 3 + anisotropicSpatialCapLog P) := by
    calc
      _ ≤ Real.exp (P ^ 3) * Real.exp (anisotropicSpatialCapLog P) := by gcongr
      _ = _ := (Real.exp_add _ _).symm
  have hcapLog := anisotropicSpatialCapLog_nonneg hP
  have hψ : Cψ ≤ Real.exp (P * (P ^ 3 + anisotropicSpatialCapLog P)) :=
    pow_le_exp_mul_of_le_exp (by positivity) hb (by positivity) _ hX
  have hvol : Vsp ≤ Real.exp (coefficientErrorVolumeLog P) :=
    referenceErrorVolumeFactor_exp_bound q X hP hq hX hL hW hD hWL
  have hprofile0 := smoothProbabilityProfile_pos_zero
  refine ⟨by dsimp [Cψ, Vsp]; positivity, ?_⟩
  calc
    _ ≤ Real.exp (P * (P ^ 3 + anisotropicSpatialCapLog P)) *
        Real.exp (coefficientErrorVolumeLog P) := by gcongr
    _ = _ := by rw [← Real.exp_add]; rfl

end Erdos3

end

section

namespace Erdos3
open BooleanCubeKernel
open scoped BigOperators

theorem spatialWindowFactor_le_referenceFactor (q : ℕ) (X : Type*) [Fintype X]
    {W L : ℝ} (hW : 0 ≤ W) (hL : 0 < L) :
    (9 : ℝ) ^ Fintype.card (X × (Unit ⊕ Fin q)) * (((1 + W) / L) ^ q) ^ Fintype.card X ≤
      (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin q) × X) *
        (((1 + W) / L) ^ q) ^ Fintype.card X := by
  have hb : (9 : ℝ) ≤ 30 / smoothProbabilityProfile 0 :=
    (le_div_iff₀ smoothProbabilityProfile_pos_zero).mpr (by
      nlinarith [(smoothProbabilityProfile_range 0).2])
  have hc : Fintype.card (X × (Unit ⊕ Fin q)) = Fintype.card (Option (Fin q) × X) := by
    simp [Nat.mul_comm, Nat.add_comm]
  rw [hc]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hb _) (by positivity)

theorem coefficientSquareSpatial_cost {G : Type*} [Fintype G] (q : ℕ)
    (X : Type*) [Fintype X] (selection : Fin q ↪ G) {M period : ℕ} {P D W L Q E : ℝ}
    (hP : 0 ≤ P) (hM : 0 < M) (hMP : (M : ℝ) ≤ Real.exp P)
    (hperiod : (period : ℝ) ≤ Real.exp (P ^ 2))
    (hq : ((q + 1 : ℕ) : ℝ) ≤ P) (hG : (Fintype.card G : ℝ) ≤ P)
    (hX : (Fintype.card X : ℝ) ≤ P) (hL : 1 ≤ L) (hW : 0 ≤ W)
    (hD : D ≤ Real.exp P) (hWL : W ≤ D * L) (hE0 : 0 ≤ E)
    (hE : E ≤ Real.exp (-(2 * Q + 2 * coefficientErrorSpatialLog P + 4))) :
    let Cψ := ((period : ℝ) ^ Fintype.card (Unit ⊕ Fin q) *
      anisotropicSpatialDensityCap selection (1 / (M : ℝ))) ^ Fintype.card X
    let Vsp := (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin q) × X) *
      (((1 + W) / L) ^ q) ^ Fintype.card X
    let Wsp := (9 : ℝ) ^ Fintype.card (X × (Unit ⊕ Fin q)) *
      (((1 + W) / L) ^ q) ^ Fintype.card X
    (Cψ * Wsp) * (Cψ * (Vsp * E)) ≤ (Real.exp (-Q) / 2) ^ 2 := by
  intro Cψ Vsp Wsp
  have hfactor := coefficientErrorSpatialFactor_exp_bound q X selection hP hM hMP hperiod
    hq hG hX hL hW hD hWL
  have hc : 0 ≤ Cψ := pow_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
    (anisotropicSpatialDensityCap_nonneg selection (by positivity))) _
  have hw : Wsp ≤ Vsp := spatialWindowFactor_le_referenceFactor q X hW (lt_of_lt_of_le zero_lt_one hL)
  have hm : Cψ * Wsp ≤ Real.exp (coefficientErrorSpatialLog P) :=
    (mul_le_mul_of_nonneg_left hw hc).trans hfactor.2
  have ht := sourceSquareAccuracy_cost (M := Cψ * Wsp) (C := 1) (V := Cψ * Vsp)
    (W := coefficientErrorSpatialLog P) (B := 0) (D := coefficientErrorSpatialLog P)
    zero_le_one hfactor.1 hE0 hm (by simp) hfactor.2
    (show E ≤ Real.exp (-(2 * Q + coefficientErrorSpatialLog P + 0 + coefficientErrorSpatialLog P + 4)) by
      convert hE using 1
      congr 1
      ring)
  simpa only [one_mul, mul_assoc] using ht

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PhysicalJetIntegralComparison
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory VectorPolynomial
open scoped BigOperators Classical

theorem exists_physical_jet_integral_comparison (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {X : Type*} [Fintype X] [DecidableEq X]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] {F : Type*} [Fintype F]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card X : ℝ) ≤ P)
    (_hdim : (Fintype.card (Option (Fin q) × X) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := Fin q) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin q) U)] [BorelSpace (CoefficientTorus (K := Fin q) U)]
    (μ : Measure (CoefficientTorus (K := Fin q) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    {C : ℝ} (_hC : 0 ≤ C) (_hCP : C ≤ Real.exp P)
    (frequency : F → ∀ j, (Fin q →₀ ℕ) → J j → ℤ)
    (_hbound : ∀ a j e, e.degree ≤ j.val + 1 → ∀ t, |(frequency a j e t : ℝ)| ≤ C)
    (c : F → ℂ) {B : ℝ} (_hB : 0 ≤ B) (_hBP : B ≤ Real.exp P)
    (_hcoefficients : (∑ a, ‖c a‖) ≤ B)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j e, coefficients (p j) e ∈ U j)
    (cover : ℕ) (_hcover : 0 < cover) (_hcoverP : (cover : ℝ) ≤ Real.exp P)
    (stride : X → ℕ) (_hs : ∀ x, 0 < stride x)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ x, (stride x : ℝ) ≤ S)
    (H : X → ℝ) (_hsize : ∀ x, Real.exp ((P + A) ^ A) ≤ H x)
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) H R (U j) (p j))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (cells : Finset (ColumnResiduePattern (Option (Fin q)) X stride)) (_hcells : cells.Nonempty)
    (V : Option (Fin q) × X → ℝ) (_hV : ∀ z, 0 < V z) (_hwidth : ∀ z, ρ * H z.2 ≤ V z)
    (g : EuclideanJetLayers U (fun j : Fin m => BoundedBooleanJet (Fin q) (j.val + 1)) → ℝ)
    (_hg : Integrable g
      (Measure.pi (fun j => Measure.pi (fun _ : BoundedBooleanJet (Fin q) (j.val + 1) => ν j))))
    {η : ℝ} (_hη : 0 ≤ η)
    (_happrox : ∀ y, ‖(g (standardPhysicalJetMap U y) : ℂ) -
      coefficientTorusFourierSum U frequency c y‖ ≤ η),
    ∃ _hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells V z,
      |selectedResidueDensityMass stride cells V
        (fun z => g (physicalCubeEuclideanSample U cover p hm (standardPhysicalCubeOutput z))) -
          (∫ y, g y ∂(Measure.pi (fun j =>
            Measure.pi (fun _ : BoundedBooleanJet (Fin q) (j.val + 1) => ν j))))| ≤ 2 * η + ε := by
  obtain ⟨A, hA, hcomparison⟩ := exists_affine_coefficient_cover_haar_approximation m
  refine ⟨A, hA, ?_⟩
  intro X _ _ J _ F _ P hP hn hdim U _ _ _ μ _ _ ν _ _ C hC hCP frequency hbound c B
    hB hBP hcoefficients p hp hm cover hcover hcoverP stride hs R S ρ ε hS hSP hρ hε
    hρP hεP hstride H hsize hrank hR cells hcells V hV hwidth g hg η hη happrox
  have hpull := standardPhysicalJetMap_measurePreserving U μ ν
  have hg' := hpull.integrable_comp_of_integrable hg
  have hmass : (∫ y, g (standardPhysicalJetMap U y) ∂μ) =
      ∫ y, g y ∂(Measure.pi (fun j =>
        Measure.pi (fun _ : BoundedBooleanJet (Fin q) (j.val + 1) => ν j))) := by
    have hgm : AEStronglyMeasurable g (Measure.map (standardPhysicalJetMap U) μ) := by
      rw [hpull.map_eq]
      exact hg.aestronglyMeasurable
    simpa only [hpull.map_eq] using (integral_map hpull.measurable.aemeasurable hgm).symm
  obtain ⟨hZ, he⟩ := hcomparison hP hn hdim U μ hC hCP frequency hbound c hB hBP
    hcoefficients p hp hm cover hcover hcoverP stride hs hS hSP hρ hε hρP hεP hstride
    H hsize hrank hR cells hcells V hV hwidth
    (fun y => (g (standardPhysicalJetMap U y) : ℂ)) hg'.ofReal hη happrox
  refine ⟨hZ, ?_⟩
  rw [integral_complex_ofReal, hmass] at he
  simp_rw [coefficientCoverSample_standardPhysicalJet U cover p hp hm] at he
  rw [← selectedResidueDensityMass_complex stride cells V hV hZ,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at he
  exact he

end Erdos3.BooleanCubeKernel

namespace Erdos3

open scoped BigOperators

theorem selectedResidueDensityMass_mono {K X : Type*} [Fintype K] [Fintype X]
    (stride : X → ℕ) (cells : Finset (ColumnResiduePattern K X stride))
    (V : K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells V z)
    {f g : (K × X → ℤ) → ℝ} (hfg : ∀ z, f z ≤ g z) :
    selectedResidueDensityMass stride cells V f ≤ selectedResidueDensityMass stride cells V g := by
  rw [← selectedResidueFiniteLaw_densityMass stride cells V hV hZ f,
    ← selectedResidueFiniteLaw_densityMass stride cells V hV hZ g]
  exact (selectedResidueFiniteLaw stride cells V hV hZ).mean_mono (fun z => hfg z.val)

theorem selectedResidueDensityMass_le_of_majorant {K X : Type*} [Fintype K] [Fintype X]
    (stride : X → ℕ) (cells : Finset (ColumnResiduePattern K X stride))
    (V : K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells V z)
    {f g : (K × X → ℤ) → ℝ} (hfg : ∀ z, f z ≤ g z)
    {M E t : ℝ} (hM : t ≤ M)
    (hmean : |selectedResidueDensityMass stride cells V g - t| ≤ E) :
    selectedResidueDensityMass stride cells V f ≤ M + E := by
  have hle := selectedResidueDensityMass_mono stride cells V hV hZ hfg
  have he := (abs_le.mp hmean).2
  linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedGridNaturalWindow
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators Classical

theorem count_finset_indicator_data {X : Type*} [Countable X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (W : Finset X) :
    Integrable (fun x => (W : Set X).indicator (fun _ => (1 : ℝ)) x) Measure.count ∧
      (∫ x, (W : Set X).indicator (fun _ => (1 : ℝ)) x ∂Measure.count) = (W.card : ℝ) := by
  have hz (x : X) (hx : x ∉ W) : (W : Set X).indicator (fun _ => (1 : ℝ)) x = 0 :=
    Set.indicator_of_notMem hx _
  refine ⟨count_integrable_of_zero_off_finset W _ hz, ?_⟩
  rw [count_integral_eq_sum_of_zero_off_finset W _ hz]
  calc
    _ = ∑ _x ∈ W, (1 : ℝ) := Finset.sum_congr rfl (fun x hx => Set.indicator_of_mem hx _)
    _ = (W.card : ℝ) := by simp

end Erdos3

namespace Erdos3.VectorPolynomial

open MeasureTheory Module
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (O : Fin m → Type*) [∀ j, Fintype (O j)]

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)

noncomputable def allocatedGridWindowFactor
    (choose : {a // grid a} → Prop) [DecidablePred choose]
    (windows : ∀ a : {a // grid a}, Finset (CoefficientJetAxisRow O a.val))
    (laws : ∀ a : {a // grid a}, PMF (CoefficientJetAxisRow O a.val))
    (a : {a // grid a}) (z : CoefficientJetAxisRow O a.val) : ℝ := by
  exact if choose a then (windows a : Set (CoefficientJetAxisRow O a.val)).indicator
    (fun _ => (1 : ℝ)) z else (laws a z).toReal

noncomputable def allocatedGridWindowWeight
    (choose : {a // grid a} → Prop) [DecidablePred choose]
    (windows : ∀ a : {a // grid a}, Finset (CoefficientJetAxisRow O a.val))
    (laws : ∀ a : {a // grid a}, PMF (CoefficientJetAxisRow O a.val))
    (z : AllocatedFrozenJetRows B U b S O) : ℝ :=
  ∏ a, allocatedGridWindowFactor B U b S O choose windows laws a (z a)

omit [∀ j, Fintype (O j)] in
theorem allocatedGridWindowFactor_nonneg
    (selected : {a // grid a} → Prop) [DecidablePred selected]
    (W : ∀ a : {a // grid a}, Finset (CoefficientJetAxisRow O a.val))
    (p : ∀ a : {a // grid a}, PMF (CoefficientJetAxisRow O a.val))
    (a : {a // grid a}) (z : CoefficientJetAxisRow O a.val) :
    0 ≤ allocatedGridWindowFactor B U b S O selected W p a z := by
  unfold allocatedGridWindowFactor
  split_ifs
  · exact Set.indicator_nonneg (fun _ _ => zero_le_one) z
  · exact ENNReal.toReal_nonneg

omit [∀ j, Fintype (O j)] in
theorem allocatedGridWindowWeight_nonneg
    (selected : {a // grid a} → Prop) [DecidablePred selected]
    (W : ∀ a : {a // grid a}, Finset (CoefficientJetAxisRow O a.val))
    (p : ∀ a : {a // grid a}, PMF (CoefficientJetAxisRow O a.val))
    (z : AllocatedFrozenJetRows B U b S O) :
    0 ≤ allocatedGridWindowWeight B U b S O selected W p z :=
  Finset.prod_nonneg (fun a _ => allocatedGridWindowFactor_nonneg B U b S O selected W p a (z a))

theorem allocatedGridWindowFactor_measurable
    (selected : {a // grid a} → Prop) [DecidablePred selected]
    (W : ∀ a : {a // grid a}, Finset (CoefficientJetAxisRow O a.val))
    (p : ∀ a : {a // grid a}, PMF (CoefficientJetAxisRow O a.val))
    (a : {a // grid a}) :
    Measurable (allocatedGridWindowFactor B U b S O selected W p a) := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · let : Countable (CoefficientJetAxisRow O (⟨j, Sum.inr i⟩ : LayerSamplerAxis I n)) :=
      inferInstanceAs (Countable (O j → ℤ))
    let : MeasurableSingletonClass (CoefficientJetAxisRow O (⟨j, Sum.inr i⟩ : LayerSamplerAxis I n)) :=
      inferInstanceAs (MeasurableSingletonClass (O j → ℤ))
    exact measurable_of_countable _

theorem allocatedGridWindowWeight_measurable
    (selected : {a // grid a} → Prop) [DecidablePred selected]
    (W : ∀ a : {a // grid a}, Finset (CoefficientJetAxisRow O a.val))
    (p : ∀ a : {a // grid a}, PMF (CoefficientJetAxisRow O a.val))
    :
    Measurable (allocatedGridWindowWeight B U b S O selected W p) :=
  Finset.measurable_prod _ (fun a _ => (allocatedGridWindowFactor_measurable B U b S O selected W p a).comp
    (measurable_pi_apply a))

theorem allocatedGridWindowFactor_mass_data
    (selected : {a // grid a} → Prop) [DecidablePred selected]
    (W : ∀ a : {a // grid a}, Finset (CoefficientJetAxisRow O a.val))
    (p : ∀ a : {a // grid a}, PMF (CoefficientJetAxisRow O a.val))
    (a : {a // grid a}) :
    Integrable (allocatedGridWindowFactor B U b S O selected W p a)
      (coefficientJetAxisReference O a.val) ∧
      (∫ z, allocatedGridWindowFactor B U b S O selected W p a z
        ∂coefficientJetAxisReference O a.val) = (if selected a then ((W a).card : ℝ) else 1) := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · let : Countable (CoefficientJetAxisRow O (⟨j, Sum.inr i⟩ : LayerSamplerAxis I n)) :=
      inferInstanceAs (Countable (O j → ℤ))
    let : MeasurableSingletonClass (CoefficientJetAxisRow O (⟨j, Sum.inr i⟩ : LayerSamplerAxis I n)) :=
      inferInstanceAs (MeasurableSingletonClass (O j → ℤ))
    change Integrable _ (Measure.count : Measure (CoefficientJetAxisRow O (⟨j, Sum.inr i⟩ : LayerSamplerAxis I n))) ∧
      (∫ z : CoefficientJetAxisRow O (⟨j, Sum.inr i⟩ : LayerSamplerAxis I n), _ ∂Measure.count) = _
    unfold allocatedGridWindowFactor
    by_cases hs : selected ⟨⟨j, Sum.inr i⟩, ha⟩
    · simpa only [hs, ite_true] using
        count_finset_indicator_data (W ⟨⟨j, Sum.inr i⟩, ha⟩)
    · simpa only [hs, ite_false] using
        (show Integrable (fun z => (p ⟨⟨j, Sum.inr i⟩, ha⟩ z).toReal) Measure.count ∧
          (∫ z, (p ⟨⟨j, Sum.inr i⟩, ha⟩ z).toReal ∂Measure.count) = 1 from
            ⟨pmf_real_integrable _, pmf_real_integral_count _⟩)

theorem allocatedGridWindowWeight_mass_data
    (selected : {a // grid a} → Prop) [DecidablePred selected]
    (W : ∀ a : {a // grid a}, Finset (CoefficientJetAxisRow O a.val))
    (p : ∀ a : {a // grid a}, PMF (CoefficientJetAxisRow O a.val))
    :
    Integrable (allocatedGridWindowWeight B U b S O selected W p) (allocatedFrozenJetReference B U b S O) ∧
      (∫ z, |allocatedGridWindowWeight B U b S O selected W p z| ∂allocatedFrozenJetReference B U b S O) =
        ∏ a, if selected a then ((W a).card : ℝ) else 1 := by
  have hp := allocatedGridWindowFactor_mass_data B U b S O selected W p
  refine ⟨Integrable.fintype_prod_dep (fun a => (hp a).1), ?_⟩
  simp_rw [abs_of_nonneg (allocatedGridWindowWeight_nonneg B U b S O selected W p _)]
  change (∫ z, (∏ a, allocatedGridWindowFactor B U b S O selected W p a (z a))
    ∂Measure.pi (fun a : {a // grid a} => coefficientJetAxisReference O a.val)) = _
  rw [integral_fintype_prod_eq_prod]
  exact Finset.prod_congr rfl (fun a _ => (hp a).2)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (O : Fin m → Type*) [∀ j, Fintype (O j)]

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)

noncomputable def allocatedSelectedGridMass
    (selected : {a // grid a} → Prop) [DecidablePred selected]
    (p : ∀ a : {a // grid a}, PMF (CoefficientJetAxisRow O a.val))
    (z : AllocatedFrozenJetRows B U b S O) : ℝ :=
  ∏ a, if selected a then (p a (z a)).toReal else 1

noncomputable def allocatedRemainingGridMass
    (selected : {a // grid a} → Prop) [DecidablePred selected]
    (p : ∀ a : {a // grid a}, PMF (CoefficientJetAxisRow O a.val))
    (z : AllocatedFrozenJetRows B U b S O) : ℝ :=
  ∏ a, if selected a then 1 else (p a (z a)).toReal

noncomputable def allocatedPartialGridApproximation
    (selected : {a // grid a} → Prop) [DecidablePred selected]
    (p : ∀ a : {a // grid a}, PMF (CoefficientJetAxisRow O a.val))
    (N : ℝ) (g : AllocatedFrozenJetRows B U b S O → ℂ)
    (z : AllocatedFrozenJetRows B U b S O) : ℂ :=
  (g z / (N : ℂ)) * (allocatedRemainingGridMass B U b S O selected p z : ℂ)

omit [∀ j, Fintype (O j)] in
theorem allocatedRemainingGridMass_nonneg
    (selected : {a // grid a} → Prop) [DecidablePred selected]
    (p : ∀ a : {a // grid a}, PMF (CoefficientJetAxisRow O a.val))
    (z : AllocatedFrozenJetRows B U b S O) :
    0 ≤ allocatedRemainingGridMass B U b S O selected p z := by
  apply Finset.prod_nonneg
  intro a _
  split_ifs
  · exact zero_le_one
  · exact ENNReal.toReal_nonneg

omit [∀ j, Fintype (O j)] in
theorem allocatedSelectedGridMass_mul_remaining
    (selected : {a // grid a} → Prop) [DecidablePred selected]
    (p : ∀ a : {a // grid a}, PMF (CoefficientJetAxisRow O a.val))
    (z : AllocatedFrozenJetRows B U b S O) :
    allocatedSelectedGridMass B U b S O selected p z * allocatedRemainingGridMass B U b S O selected p z =
      ∏ a, (p a (z a)).toReal := by
  unfold allocatedSelectedGridMass allocatedRemainingGridMass
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro a _
  by_cases h : selected a <;> simp only [h, ite_true, ite_false, mul_one, one_mul]

theorem allocatedRemainingGridMass_measurable
    (selected : {a // grid a} → Prop) [DecidablePred selected]
    (p : ∀ a : {a // grid a}, PMF (CoefficientJetAxisRow O a.val)) :
    Measurable (allocatedRemainingGridMass B U b S O selected p) := by
  apply Finset.measurable_prod
  intro a _
  exact (measurable_of_countable (fun z => if selected a then (1 : ℝ) else (p a z).toReal)).comp
    (measurable_pi_apply a)

theorem allocatedPartialGridApproximation_measurable
    (selected : {a // grid a} → Prop) [DecidablePred selected]
    (p : ∀ a : {a // grid a}, PMF (CoefficientJetAxisRow O a.val))
    (N : ℝ) (g : AllocatedFrozenJetRows B U b S O → ℂ) (hg : Measurable g) :
    Measurable (allocatedPartialGridApproximation B U b S O selected p N g) :=
  (hg.div_const (N : ℂ)).mul (allocatedRemainingGridMass_measurable B U b S O selected p).complex_ofReal

omit [∀ j, Fintype (O j)] in
theorem allocatedGridWindowWeight_inside
    (selected : {a // grid a} → Prop) [DecidablePred selected]
    (p : ∀ a : {a // grid a}, PMF (CoefficientJetAxisRow O a.val))
    (W : ∀ a : {a // grid a}, Finset (CoefficientJetAxisRow O a.val))
    (z : AllocatedFrozenJetRows B U b S O) (hz : ∀ a, selected a → z a ∈ W a) :
    allocatedGridWindowWeight B U b S O selected W p z = allocatedRemainingGridMass B U b S O selected p z := by
  apply Finset.prod_congr rfl
  intro a _
  unfold allocatedGridWindowFactor
  by_cases ha : selected a
  · simp only [ha, ite_true, Set.indicator_of_mem (hz a ha)]
  · simp only [ha, ite_false]

omit [∀ j, Fintype (O j)] in
theorem allocatedGridWindowWeight_outside
    (selected : {a // grid a} → Prop) [DecidablePred selected]
    (p : ∀ a : {a // grid a}, PMF (CoefficientJetAxisRow O a.val))
    (W : ∀ a : {a // grid a}, Finset (CoefficientJetAxisRow O a.val))
    (z : AllocatedFrozenJetRows B U b S O) (hz : ¬∀ a, selected a → z a ∈ W a) :
    allocatedGridWindowWeight B U b S O selected W p z = 0 := by
  push Not at hz
  obtain ⟨a, ha, hz⟩ := hz
  apply Finset.prod_eq_zero (Finset.mem_univ a)
  simp only [allocatedGridWindowFactor, ha, ite_true, Set.indicator_of_notMem hz]

omit [∀ j, Fintype (O j)] in
theorem allocatedPartialGridApproximation_error
    (selected : {a // grid a} → Prop) [DecidablePred selected]
    (p : ∀ a : {a // grid a}, PMF (CoefficientJetAxisRow O a.val))
    (W : ∀ a : {a // grid a}, Finset (CoefficientJetAxisRow O a.val))
    (g : AllocatedFrozenJetRows B U b S O → ℂ)
    {N ε : ℝ} (hN : 0 < N)
    (hzero : ∀ z, (¬∀ a, selected a → z a ∈ W a) →
      allocatedSelectedGridMass B U b S O selected p z = 0 ∧ g z = 0)
    (he : ∀ z, ‖(N : ℂ) * (allocatedSelectedGridMass B U b S O selected p z : ℂ) - g z‖ ≤ ε)
    (z : AllocatedFrozenJetRows B U b S O) :
    ‖((∏ a, (p a (z a)).toReal : ℝ) : ℂ) - allocatedPartialGridApproximation B U b S O selected p N g z‖ ≤
      (ε / N) * allocatedGridWindowWeight B U b S O selected W p z := by
  rw [← allocatedSelectedGridMass_mul_remaining B U b S O selected p z]
  have hid : ((allocatedSelectedGridMass B U b S O selected p z *
      allocatedRemainingGridMass B U b S O selected p z : ℝ) : ℂ) -
        allocatedPartialGridApproximation B U b S O selected p N g z =
      ((allocatedSelectedGridMass B U b S O selected p z : ℂ) - g z / (N : ℂ)) *
        (allocatedRemainingGridMass B U b S O selected p z : ℂ) := by
    unfold allocatedPartialGridApproximation
    push_cast
    ring
  rw [hid, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (allocatedRemainingGridMass_nonneg B U b S O selected p z)]
  by_cases hz : ∀ a, selected a → z a ∈ W a
  · rw [allocatedGridWindowWeight_inside B U b S O selected p W z hz]
    exact mul_le_mul_of_nonneg_right (normalized_complex_point_error _ _ hN (he z))
      (allocatedRemainingGridMass_nonneg B U b S O selected p z)
  · obtain ⟨h0, hg0⟩ := hzero z hz
    rw [h0, hg0, Complex.ofReal_zero, zero_div, sub_zero, norm_zero, zero_mul,
      allocatedGridWindowWeight_outside B U b S O selected p W z hz, mul_zero]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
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
variable (q : ℕ) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = r)))

local notation "gridAxes" => {a // allocatedGridAxis (I := I) U b S.value a}
variable (selected : {a // allocatedGridAxis (I := I) U b S.value a} → Prop)
variable [DecidablePred selected]
local notation "laws" => allocatedSupportedGridJetPMF B U b hR hσ S x rows q r hcell

noncomputable def allocatedSelectedGridExtension (g : ((a : {a : gridAxes // selected a}) → CoefficientJetAxisRow O (Subtype.val (Subtype.val a))) → ℂ) (N : ℝ) :
    AllocatedFrozenJetRows B U b S O → ℂ :=
  selectedProductExtension selected (fun a z => (laws a z).toReal) g N

theorem allocatedSelectedGridExtension_measurable (g : ((a : {a : gridAxes // selected a}) → CoefficientJetAxisRow O (Subtype.val (Subtype.val a))) → ℂ) (N : ℝ) :
    Measurable (allocatedSelectedGridExtension B U b hR hσ S x rows q r hcell selected g N) := by
  apply selectedProductExtension_measurable
  · exact fun a => measurable_of_countable _
  · exact measurable_of_countable _

omit [∀ j, Fintype (O j)] in
theorem allocatedSelectedGridExtension_error
    (W : ∀ a : gridAxes, Finset (CoefficientJetAxisRow O a.val))
    (g : ((a : {a : gridAxes // selected a}) → CoefficientJetAxisRow O (Subtype.val (Subtype.val a))) → ℂ) {N ε : ℝ} (hN : 0 < N)
    (hzero : ∀ z : ((a : {a : gridAxes // selected a}) → CoefficientJetAxisRow O (Subtype.val (Subtype.val a))), (∃ a, z a ∉ W a.val) →
      (∏ a, (laws a.val (z a)).toReal) = 0 ∧ g z = 0)
    (he : ∀ z : ((a : {a : gridAxes // selected a}) → CoefficientJetAxisRow O (Subtype.val (Subtype.val a))),
      ‖(N : ℂ) * ((∏ a, (laws a.val (z a)).toReal : ℝ) : ℂ) - g z‖ ≤ ε)
    (z : AllocatedFrozenJetRows B U b S O) :
    ‖(allocatedSupportedGridJetDensity B U b hR hσ S x rows q r hcell z : ℂ) -
      allocatedSelectedGridExtension B U b hR hσ S x rows q r hcell selected g N z‖ ≤
      (ε / N) * allocatedGridWindowWeight B U b S O selected W laws z := by
  exact selectedProductExtension_error selected (fun a z => (laws a z).toReal)
    (fun _ _ => ENNReal.toReal_nonneg) W g hN hzero he z

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)

noncomputable def allocatedFrozenNaturalScale : {a // grid a} → ℕ
  | ⟨⟨_, .inl _⟩, ha⟩ => False.elim ha
  | ⟨⟨j, .inr i⟩, _⟩ => allocatedPrincipalGridScale (G := G) B U b (R := R) j i

theorem allocatedFrozenNaturalScale_pos (hR : ∀ j, 0 < R j) (a : {a // grid a}) :
    0 < allocatedFrozenNaturalScale B U b S a := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · exact allocatedPrincipalGridScale_pos_of_radius B U b hR j i

variable (α : Type*) [Fintype α]

noncomputable def allocatedFrozenNaturalRadius : {a // grid a} → ℝ
  | ⟨⟨_, .inl _⟩, ha⟩ => False.elim ha
  | ⟨⟨j, .inr i⟩, _⟩ => allocatedNaturalSupportRadius (G := G) B α j i

theorem allocatedFrozenNaturalRadius_nonneg (a : {a // grid a}) :
    0 ≤ allocatedFrozenNaturalRadius B U b S α a := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · exact allocatedNaturalSupportRadius_nonneg (G := G) B α j i

variable (O : Fin m → Type*) [∀ j, Fintype (O j)]

noncomputable def allocatedFrozenNaturalWindow : ∀ a : {a // grid a}, Finset (CoefficientJetAxisRow O a.val)
  | ⟨⟨_, .inl _⟩, ha⟩ => False.elim ha
  | ⟨⟨j, .inr i⟩, _⟩ => naturalScaleIntegerWindow (O j)
      (allocatedNaturalSupportRadius (G := G) B α j i)
      (allocatedPrincipalGridScale (G := G) B U b (R := R) j i)

noncomputable def allocatedSelectedNaturalVolume
    (selected : {a // grid a} → Prop) [DecidablePred selected] : ℝ :=
  ∏ a, if selected a then (allocatedFrozenNaturalScale B U b S a : ℝ) ^ Fintype.card (O a.val.1) else 1

noncomputable def allocatedSelectedNaturalWindowVolume
    (selected : {a // grid a} → Prop) [DecidablePred selected] : ℝ :=
  ∏ a, if selected a then (2 * allocatedFrozenNaturalRadius B U b S α a + 3) ^ Fintype.card (O a.val.1) else 1

theorem allocatedFrozenNaturalWindow_card_le (hR : ∀ j, 0 < R j) (a : {a // grid a}) :
    ((allocatedFrozenNaturalWindow B U b S α O a).card : ℝ) ≤
      (2 * allocatedFrozenNaturalRadius B U b S α a + 3) ^ Fintype.card (O a.val.1) *
        (allocatedFrozenNaturalScale B U b S a : ℝ) ^ Fintype.card (O a.val.1) := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · exact naturalScaleIntegerWindow_card_le (O j)
      (allocatedNaturalSupportRadius_nonneg (G := G) B α j i)
      (allocatedPrincipalGridScale_pos_of_radius B U b hR j i)

omit [Fintype α] in
theorem allocatedSelectedNaturalVolume_pos (hR : ∀ j, 0 < R j)
    (selected : {a // grid a} → Prop) [DecidablePred selected] :
    0 < allocatedSelectedNaturalVolume B U b S O selected := by
  apply Finset.prod_pos
  intro a _
  split_ifs
  · exact pow_pos (Nat.cast_pos.mpr (allocatedFrozenNaturalScale_pos B U b S hR a)) _
  · exact zero_lt_one

theorem allocatedSelectedNaturalWindowVolume_nonneg
    (selected : {a // grid a} → Prop) [DecidablePred selected] :
    0 ≤ allocatedSelectedNaturalWindowVolume B U b S α O selected := by
  apply Finset.prod_nonneg
  intro a _
  split_ifs
  · exact pow_nonneg (by linarith [allocatedFrozenNaturalRadius_nonneg B U b S α a]) _
  · exact zero_le_one

theorem allocatedFrozenNaturalWindow_selected_card_le (hR : ∀ j, 0 < R j)
    (selected : {a // grid a} → Prop) [DecidablePred selected] :
    (∏ a, if selected a then ((allocatedFrozenNaturalWindow B U b S α O a).card : ℝ) else 1) ≤
      allocatedSelectedNaturalWindowVolume B U b S α O selected *
        allocatedSelectedNaturalVolume B U b S O selected := by
  unfold allocatedSelectedNaturalWindowVolume allocatedSelectedNaturalVolume
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro a _
    split_ifs <;> positivity
  · intro a _
    by_cases ha : selected a
    · simpa only [ha, ite_true] using allocatedFrozenNaturalWindow_card_le B U b S α O hR a
    · simp only [ha, ite_false, mul_one, le_refl]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedEarlyWindowVolume
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*}
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable (α : Type*) [Fintype α] (O : Fin m → Type*) [∀ j, Fintype (O j)]

noncomputable def allocatedGridWindowEarlyCap : ℝ :=
  1 + ∑ j : Fin m, ∑ i : Fin (n j),
    (2 * allocatedNaturalSupportRadius (G := G) B α j i + 3) ^ Fintype.card (O j)

noncomputable def allocatedGridWindowEarlyVolume : ℝ :=
  allocatedGridWindowEarlyCap (G := G) B α O ^ Fintype.card (LayerSamplerAxis I n)

omit [∀ j, Fintype (I j)] in
theorem allocatedGridWindowEarlyCap_one_le :
    1 ≤ allocatedGridWindowEarlyCap (G := G) B α O := by
  have hs : 0 ≤ ∑ j : Fin m, ∑ i : Fin (n j),
      (2 * allocatedNaturalSupportRadius (G := G) B α j i + 3) ^ Fintype.card (O j) := by
    apply Finset.sum_nonneg
    intro j _
    apply Finset.sum_nonneg
    intro i _
    exact pow_nonneg (by linarith [allocatedNaturalSupportRadius_nonneg (G := G) B α j i]) _
  unfold allocatedGridWindowEarlyCap
  linarith

theorem allocatedGridWindowEarlyVolume_nonneg :
    0 ≤ allocatedGridWindowEarlyVolume (G := G) B α O :=
  pow_nonneg (zero_le_one.trans (allocatedGridWindowEarlyCap_one_le (G := G) B α O)) _

variable [Fintype G]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)

theorem allocatedSelectedNaturalWindowVolume_le_early
    (selected : {a // grid a} → Prop) [DecidablePred selected] :
    allocatedSelectedNaturalWindowVolume B U b S α O selected ≤
      allocatedGridWindowEarlyVolume (G := G) B α O := by
  let F (j : Fin m) (i : Fin (n j)) : ℝ :=
    (2 * allocatedNaturalSupportRadius (G := G) B α j i + 3) ^ Fintype.card (O j)
  let C := allocatedGridWindowEarlyCap (G := G) B α O
  have hC : 1 ≤ C := allocatedGridWindowEarlyCap_one_le (G := G) B α O
  have hF (j : Fin m) (i : Fin (n j)) : 0 ≤ F j i :=
    pow_nonneg (by linarith [allocatedNaturalSupportRadius_nonneg (G := G) B α j i]) _
  have hFC (j : Fin m) (i : Fin (n j)) : F j i ≤ C := by
    have hi : F j i ≤ ∑ i' : Fin (n j), F j i' :=
      Finset.single_le_sum (fun i' _ => hF j i') (Finset.mem_univ i)
    have hj : (∑ i' : Fin (n j), F j i') ≤ ∑ j' : Fin m, ∑ i' : Fin (n j'), F j' i' :=
      Finset.single_le_sum (f := fun j' : Fin m => ∑ i' : Fin (n j'), F j' i')
        (fun j' _ => Finset.sum_nonneg (fun i' _ => hF j' i')) (Finset.mem_univ j)
    change F j i ≤ 1 + ∑ j' : Fin m, ∑ i' : Fin (n j'), F j' i'
    linarith
  have hfactor (a : {a // grid a}) :
      (if selected a then (2 * allocatedFrozenNaturalRadius B U b S α a + 3) ^ Fintype.card (O a.val.1) else 1) ≤ C := by
    by_cases ha : selected a
    · simp only [ha, ite_true]
      rcases a with ⟨⟨j, i | i⟩, hgrid⟩
      · exact False.elim hgrid
      · exact hFC j i
    · simpa only [ha, ite_false] using hC
  calc
    allocatedSelectedNaturalWindowVolume B U b S α O selected ≤ ∏ _a : {a // grid a}, C := by
      apply Finset.prod_le_prod₀
      · intro a _
        split_ifs
        · exact pow_nonneg (by linarith [allocatedFrozenNaturalRadius_nonneg B U b S α a]) _
        · exact zero_le_one
      · intro a _
        exact hfactor a
    _ = C ^ Fintype.card {a // grid a} := by simp only [Finset.prod_const, Finset.card_univ]
    _ ≤ C ^ Fintype.card (LayerSamplerAxis I n) :=
      pow_le_pow_right₀ hC (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)
    _ = allocatedGridWindowEarlyVolume (G := G) B α O := rfl

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AnisotropicTupleErrorChoice
noncomputable section
namespace OAI

section

namespace Erdos3

open BooleanCubeKernel
open scoped NNReal

theorem physicalSpatialInverseBound_eq_scalar (I : Type*) [Fintype I] (M : ℕ) :
    physicalSpatialInverseBound I (1 / (M : ℝ)) = scalarSpatialInverseAllowance I M := by
  simp [physicalSpatialInverseBound, scalarSpatialInverseAllowance, div_eq_mul_inv,
    Fintype.card_sum, Nat.add_comm]

noncomputable def anisotropicSpatialDiscretizationCost {I J : Type*} [Fintype I] [Fintype J]
    (N : Type*) [Fintype N] (s : I ↪ J) (M : ℕ) (C : ℝ) : ℝ :=
  smoothSpatialDiscretizationCost N s M 1 * C ^ Fintype.card (Unit ⊕ I)

theorem anisotropicSpatialDiscretizationCost_nonneg {I J : Type*} [Fintype I] [Fintype J]
    (N : Type*) [Fintype N] (s : I ↪ J) (M : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ anisotropicSpatialDiscretizationCost N s M C :=
  mul_nonneg (smoothSpatialDiscretizationCost_nonneg N s M 1) (pow_nonneg hC _)

theorem anisotropicSpatialError_decomposition {I J : Type*} [Fintype I] [Fintype J]
    (N : Type*) [Fintype N] (s : I ↪ J) (M : ℕ) (C ρ ξ : ℝ) :
    anisotropicSpatialError s N M (1 / (M : ℝ)) C ρ ξ =
      anisotropicSpatialDiscretizationCost N s M C / ρ +
        smoothSpatialDisplacementCost N s M * ξ := by
  unfold anisotropicSpatialError
  rw [physicalSpatialInverseBound_eq_scalar]
  unfold anisotropicSpatialDiscretizationCost smoothSpatialDiscretizationCost
    smoothSpatialDisplacementCost anisotropicSpatialDetAllowance scalarSpatialIndexAllowance
  simp only [Nat.cast_one, one_pow, mul_one]
  ring

theorem anisotropicSpatialDiscretizationCost_le_exp {I J : Type*} [Fintype I] [Fintype J]
    (N : Type*) [Fintype N] (s : I ↪ J) {M : ℕ} {C p l : ℝ}
    (hp : 0 ≤ p) (hM : (M : ℝ) ≤ Real.exp p) (hC : 0 ≤ C) (hCl : C ≤ Real.exp l) :
    anisotropicSpatialDiscretizationCost N s M C ≤
      Real.exp (spatialDiscretizationLog (Fintype.card (Unit ⊕ I))
        (Fintype.card (UnselectedColumn s ⊕ N)) p l) := by
  have hb := smoothSpatialDiscretizationCost_le_exp N s hp hM
    (show ((1 : ℕ) : ℝ) ≤ Real.exp 0 by simp)
  unfold anisotropicSpatialDiscretizationCost
  calc
    _ ≤ Real.exp (spatialDiscretizationLog (Fintype.card (Unit ⊕ I))
        (Fintype.card (UnselectedColumn s ⊕ N)) p 0) *
        (Real.exp l) ^ Fintype.card (Unit ⊕ I) :=
      mul_le_mul hb (pow_le_pow_left₀ hC hCl _) (pow_nonneg hC _) (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      unfold spatialDiscretizationLog
      ring

end Erdos3

end

section

namespace Erdos3

open BooleanCubeKernel
open scoped NNReal

theorem anisotropicSpatialTuple_error_choices {G N X : Type*}
    [Fintype G] [Fintype N] [Fintype X] (q : ℕ) (s : Fin q ↪ G)
    {M : ℕ} (hM : 0 < M) {Csp Vsp ε : ℝ}
    (hCsp : 0 ≤ Csp) (hVsp : 0 ≤ Vsp) (hε : 0 < ε) :
    let B := smoothSpatialDisplacementCost N s M
    let t := spatialTupleTolerance (Fintype.card X) Csp Vsp ε
    let ξ := twoTermErrorWidth B t
    0 < ξ ∧ ξ ≤ 1 ∧
    ∀ (period : ℕ) {C₀ W L Cg Centry : ℝ}, 0 ≤ C₀ → 0 ≤ W → 0 < L →
      0 ≤ Cg → 0 ≤ Centry →
      (period : ℝ) ^ Fintype.card (Unit ⊕ Fin q) *
        anisotropicSpatialDensityCap s (1 / (M : ℝ)) ≤ Csp →
      coarseReferenceMassConstant q X W L ≤ Vsp →
      let Γ := (period : ℝ) ^ Fintype.card (Unit ⊕ Fin q)
      let K := Γ * (anisotropicSpatialDensityLip s (1 / (M : ℝ)) * (1 + W))
      let A := anisotropicSpatialDiscretizationCost N s M C₀
      let T := anisotropicSpatialMeshThreshold s N C₀ + 8 * probabilityProfileLipschitz +
        2 * Fintype.card (Option (G ⊕ N)) * (2 * Centry)
      let Q := Cg * (24 * probabilityProfileLipschitz * Fintype.card (Option (G ⊕ N) × X))
      let D := Fintype.card N * (2 * Centry)
      let δ := twoTermErrorWidth K t
      let mesh := δ / 4
      let ρ := twoTermErrorResolution T A t + Q / ε + D / δ
      let E₁ := anisotropicSpatialError s N M (1 / (M : ℝ)) C₀ ρ ξ + K * δ
      0 < δ ∧ δ ≤ 1 ∧ 0 < mesh ∧ 0 < ρ ∧
        anisotropicSpatialMeshThreshold s N C₀ ≤ ρ ∧
        8 * probabilityProfileLipschitz ≤ ρ ∧
        2 * Fintype.card (Option (G ⊕ N)) * (2 * Centry) ≤ ρ ∧
        Fintype.card N * (2 * Centry) ≤ δ * ρ ∧
        Cg * (24 * probabilityProfileLipschitz * Fintype.card (Option (G ⊕ N) × X) / ρ) ≤ ε ∧
        Fintype.card X * (E₁ + 4 * K * mesh) *
          (1 + Γ * anisotropicSpatialDensityCap s (1 / (M : ℝ)) + E₁) ^ Fintype.card X *
            coarseReferenceMassConstant q X W L ≤ ε := by
  intro B t ξ
  have hc := spatialTupleErrorChoices (Fintype.card X) hCsp hVsp
    (smoothSpatialDisplacementCost_nonneg N s M) hε
  refine ⟨hc.1, hc.2.1, ?_⟩
  intro period C₀ W L Cg Centry hC₀ hW hL hCg hCentry hcap hmass
    Γ K A T Q D δ mesh ρ E₁
  have hκ : 0 ≤ 1 / (M : ℝ) := (one_div_pos.mpr (Nat.cast_pos.mpr hM)).le
  have hcap0 := anisotropicSpatialDensityCap_nonneg s hκ
  have hlip0 := anisotropicSpatialDensityLip_nonneg s hκ
  have hA : 0 ≤ A := anisotropicSpatialDiscretizationCost_nonneg N s M hC₀
  have hK : 0 ≤ K := by dsimp [K, Γ]; positivity
  have hmesh0 : 0 ≤ anisotropicSpatialMeshThreshold s N C₀ := by
    unfold anisotropicSpatialMeshThreshold anisotropicSpatialDetAllowance
    positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨hδ, hδ1, hmesh, hρ, hTρ, hmove, hquad, hsite⟩ :=
    hc.2.2 (A := A) (K := K) (T := T) (Q := Q) (D := D) hA hK hT hQ hD
  have hshift0 : 0 ≤ 2 * (Fintype.card (Option (G ⊕ N)) : ℝ) * (2 * Centry) := by positivity
  have hprofile0 : 0 ≤ (probabilityProfileLipschitz : ℝ) := NNReal.coe_nonneg _
  have hthreshold : anisotropicSpatialMeshThreshold s N C₀ ≤ T := by dsimp [T]; linarith
  have hprofile : 8 * (probabilityProfileLipschitz : ℝ) ≤ T := by dsimp [T]; linarith
  have hshift : 2 * Fintype.card (Option (G ⊕ N)) * (2 * Centry) ≤ T := by
    dsimp [T]
    linarith [show 0 ≤ (probabilityProfileLipschitz : ℝ) from NNReal.coe_nonneg _]
  have hquad' : Cg *
      (24 * probabilityProfileLipschitz * Fintype.card (Option (G ⊕ N) × X) / ρ) ≤ ε := by
    calc
      _ = Q / ρ := by dsimp only [Q]; ring
      _ ≤ ε := hquad
  refine ⟨hδ, hδ1, hmesh, hρ, hthreshold.trans hTρ, hprofile.trans hTρ,
    hshift.trans hTρ, hmove, hquad', ?_⟩
  have hmass0 : 0 ≤ coarseReferenceMassConstant q X W L := by
    have hprofile0 := smoothProbabilityProfile_pos_zero
    unfold coarseReferenceMassConstant
    positivity
  have hactualCap0 : 0 ≤ Γ * anisotropicSpatialDensityCap s (1 / (M : ℝ)) := by
    dsimp [Γ]
    positivity
  have hresult := hsite hactualCap0 hcap hmass0 hmass
  dsimp only at hresult
  simpa only [E₁, anisotropicSpatialError_decomposition] using hresult

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AnisotropicTupleChoiceBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open BooleanCubeKernel
open scoped NNReal

noncomputable def anisotropicTupleEarlyBudget {I G : Type*} [Fintype I] [Fintype G]
    (N : Type*) [Fintype N] (s : I ↪ G) (p E : ℝ) : ℝ :=
  p + (p ^ 3 + anisotropicSpatialCapLog p) + (coefficientErrorVolumeLog p + 4) +
    spatialDisplacementLog (Fintype.card (Unit ⊕ I)) (Fintype.card (UnselectedColumn s ⊕ N))
      (Fintype.card (UnselectedColumn s)) (Fintype.card N) p + E

theorem anisotropicTupleEarlyBudget_bounds {I G : Type*} [Fintype I] [Fintype G]
    (N : Type*) [Fintype N] (s : I ↪ G) {p E : ℝ} (hp : 0 ≤ p) (hE : 0 ≤ E) :
    let Q := anisotropicTupleEarlyBudget N s p E
    0 ≤ Q ∧ p ≤ Q ∧ p ^ 3 + anisotropicSpatialCapLog p ≤ Q ∧
      coefficientErrorVolumeLog p + 4 ≤ Q ∧
      spatialDisplacementLog (Fintype.card (Unit ⊕ I)) (Fintype.card (UnselectedColumn s ⊕ N))
        (Fintype.card (UnselectedColumn s)) (Fintype.card N) p ≤ Q ∧ E ≤ Q := by
  have hcap : 0 ≤ p ^ 3 + anisotropicSpatialCapLog p := by
    have := anisotropicSpatialCapLog_nonneg hp
    positivity
  have hvol : 0 ≤ coefficientErrorVolumeLog p + 4 := by
    unfold coefficientErrorVolumeLog
    positivity
  have hdis : 0 ≤ spatialDisplacementLog (Fintype.card (Unit ⊕ I))
      (Fintype.card (UnselectedColumn s ⊕ N)) (Fintype.card (UnselectedColumn s))
      (Fintype.card N) p := by
    unfold spatialDisplacementLog spatialProfileLog
    positivity
  dsimp only [anisotropicTupleEarlyBudget]
  constructor
  · positivity
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem anisotropicTupleEarlyWidth_inv_bound {G N X : Type*}
    [Fintype G] [Fintype N] [Fintype X] (q : ℕ) (s : Fin q ↪ G)
    {M : ℕ} {p E ε : ℝ} (hp : 0 ≤ p) (hE : 0 ≤ E)
    (hMp : (M : ℝ) ≤ Real.exp p) (hX : (Fintype.card X : ℝ) ≤ p)
    (hε : 0 < ε) (hεE : ε⁻¹ ≤ Real.exp E) :
    let t := spatialTupleTolerance (Fintype.card X)
      (Real.exp (p ^ 3 + anisotropicSpatialCapLog p)) (Real.exp (coefficientErrorVolumeLog p + 4)) ε
    let ξ := twoTermErrorWidth (smoothSpatialDisplacementCost N s M) t
    let Q := anisotropicTupleEarlyBudget N s p E
    ξ⁻¹ ≤ Real.exp (2 * (Q + spatialTupleToleranceLog Q) + 4) := by
  have h := anisotropicTupleEarlyBudget_bounds N s hp hE
  exact spatialTupleEarlyWidth_inv_bound (Fintype.card X) (Real.exp_nonneg _) (Real.exp_nonneg _)
    (smoothSpatialDisplacementCost_nonneg N s M) hε h.1 (hX.trans h.2.1)
    (Real.exp_le_exp.mpr h.2.2.1) (Real.exp_le_exp.mpr h.2.2.2.1)
    ((smoothSpatialDisplacementCost_le_exp N s hp hMp).trans (Real.exp_le_exp.mpr h.2.2.2.2.1))
    (hεE.trans (Real.exp_le_exp.mpr h.2.2.2.2.2))

theorem spatialPeriodDensityCap_le_exp {G : Type*} [Fintype G] (q : ℕ) (s : Fin q ↪ G)
    {m M period : ℕ} {p : ℝ} (hp : 0 ≤ p) (hM : 0 < M)
    (hm : ((m + 1 : ℕ) : ℝ) ≤ p) (hq : ((q + 1 : ℕ) : ℝ) ≤ p)
    (hG : (Fintype.card G : ℝ) ≤ p) (hMp : (M : ℝ) ≤ Real.exp p)
    (hperiod : period ≤ M ^ (m + 1)) :
    (period : ℝ) ^ Fintype.card (Unit ⊕ Fin q) *
      anisotropicSpatialDensityCap s (1 / (M : ℝ)) ≤
        Real.exp (p ^ 3 + anisotropicSpatialCapLog p) := by
  have hj : (Fintype.card (Unit ⊕ Fin q) : ℝ) ≤ p := by
    simpa only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Nat.add_comm 1] using hq
  have hper := coefficientErrorPeriod_exp_sq hp hm hMp hperiod
  have hΓ : (period : ℝ) ^ Fintype.card (Unit ⊕ Fin q) ≤ Real.exp (p ^ 3) := by
    have h := pow_le_exp_mul_of_le_exp (Nat.cast_nonneg period) hper (sq_nonneg p) _ hj
    exact h.trans_eq (congrArg Real.exp (by ring))
  have hcap := anisotropicSpatialDensityCap_exp_bound s hp hM hMp hj hG
  have hcap0 := anisotropicSpatialDensityCap_nonneg s (by positivity : 0 ≤ 1 / (M : ℝ))
  calc
    _ ≤ Real.exp (p ^ 3) * Real.exp (anisotropicSpatialCapLog p) := by gcongr
    _ = _ := (Real.exp_add _ _).symm

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.BoundedAnisotropicTupleChoices
noncomputable section
namespace OAI

section

namespace Erdos3

open BooleanCubeKernel
open scoped NNReal

theorem boundedAnisotropicSpatialTuple_error_choices {G N X : Type*}
    [Fintype G] [Fintype N] [Fintype X] (q : ℕ) (s : Fin q ↪ G)
    {m M : ℕ} (hM : 0 < M) {p E ε : ℝ} (hp : 0 ≤ p) (hE : 0 ≤ E)
    (hm : ((m + 1 : ℕ) : ℝ) ≤ p) (hq : ((q + 1 : ℕ) : ℝ) ≤ p)
    (hG : (Fintype.card G : ℝ) ≤ p) (hX : (Fintype.card X : ℝ) ≤ p)
    (hMp : (M : ℝ) ≤ Real.exp p) (hε : 0 < ε) (hεE : ε⁻¹ ≤ Real.exp E) :
    let Csp := Real.exp (p ^ 3 + anisotropicSpatialCapLog p)
    let Vsp := Real.exp (coefficientErrorVolumeLog p + 4)
    let B := smoothSpatialDisplacementCost N s M
    let t := spatialTupleTolerance (Fintype.card X) Csp Vsp ε
    let ξ := twoTermErrorWidth B t
    let Qearly := anisotropicTupleEarlyBudget N s p E
    0 < ξ ∧ ξ ≤ 1 ∧ ξ⁻¹ ≤ Real.exp (2 * (Qearly + spatialTupleToleranceLog Qearly) + 4) ∧
    ∀ {C₀ W L Cg Centry growth : ℝ}, 0 ≤ C₀ → 0 ≤ W → 1 ≤ L →
      0 ≤ Cg → 0 ≤ Centry → growth ≤ Real.exp p → W ≤ growth * L →
      let K := Real.exp (p ^ 3) * (anisotropicSpatialDensityLip s (1 / (M : ℝ)) * (1 + W))
      let A := anisotropicSpatialDiscretizationCost N s M C₀
      let T := anisotropicSpatialMeshThreshold s N C₀ + 8 * probabilityProfileLipschitz +
        2 * Fintype.card (Option (G ⊕ N)) * (2 * Centry)
      let Q := Cg * (24 * probabilityProfileLipschitz * Fintype.card (Option (G ⊕ N) × X))
      let D := Fintype.card N * (2 * Centry)
      let δ := twoTermErrorWidth K t
      let mesh := δ / 4
      let ρ := twoTermErrorResolution T A t + Q / ε + D / δ
      0 < δ ∧ δ ≤ 1 ∧ 0 < mesh ∧ 0 < ρ ∧
        anisotropicSpatialMeshThreshold s N C₀ ≤ ρ ∧
        8 * probabilityProfileLipschitz ≤ ρ ∧
        2 * Fintype.card (Option (G ⊕ N)) * (2 * Centry) ≤ ρ ∧
        Fintype.card N * (2 * Centry) ≤ δ * ρ ∧
        Cg * (24 * probabilityProfileLipschitz * Fintype.card (Option (G ⊕ N) × X) / ρ) ≤ ε ∧
        ∀ (period : ℕ), period ≤ M ^ (m + 1) →
          let Γ := (period : ℝ) ^ Fintype.card (Unit ⊕ Fin q)
          let Kp := Γ * (anisotropicSpatialDensityLip s (1 / (M : ℝ)) * (1 + W))
          let E₁ := anisotropicSpatialError s N M (1 / (M : ℝ)) C₀ ρ ξ + Kp * δ
          Fintype.card X * (E₁ + 4 * Kp * mesh) *
            (1 + Γ * anisotropicSpatialDensityCap s (1 / (M : ℝ)) + E₁) ^ Fintype.card X *
              coarseReferenceMassConstant q X W L ≤ ε := by
  intro Csp Vsp B t ξ Qearly
  have hB : 0 ≤ B := smoothSpatialDisplacementCost_nonneg N s M
  have hc := spatialTupleErrorChoices (Fintype.card X) (G := Csp) (V := Vsp)
    (Real.exp_nonneg _) (Real.exp_nonneg _) hB hε
  have hξ : 0 < ξ := hc.1
  refine ⟨hξ, hc.2.1,
    anisotropicTupleEarlyWidth_inv_bound (N := N) (X := X) q s hp hE hMp hX hε hεE, ?_⟩
  intro C₀ W L Cg Centry growth hC₀ hW hL hCg hCentry hgrowth hWL K A T Q D δ mesh ρ
  have hκ : 0 ≤ 1 / (M : ℝ) := (one_div_pos.mpr (Nat.cast_pos.mpr hM)).le
  have hlip0 := anisotropicSpatialDensityLip_nonneg s hκ
  have hA : 0 ≤ A := anisotropicSpatialDiscretizationCost_nonneg N s M hC₀
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hmesh0 : 0 ≤ anisotropicSpatialMeshThreshold s N C₀ := by
    unfold anisotropicSpatialMeshThreshold anisotropicSpatialDetAllowance
    positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨hδ, hδ1, hmesh, hρ, hTρ, hmove, hquad, hsite⟩ :=
    hc.2.2 (A := A) (K := K) (T := T) (Q := Q) (D := D) hA hK hT hQ hD
  have hshift0 : 0 ≤ 2 * (Fintype.card (Option (G ⊕ N)) : ℝ) * (2 * Centry) := by positivity
  have hprofile0 : 0 ≤ (probabilityProfileLipschitz : ℝ) := NNReal.coe_nonneg _
  have hthreshold : anisotropicSpatialMeshThreshold s N C₀ ≤ T := by dsimp [T]; linarith
  have hprofile : 8 * (probabilityProfileLipschitz : ℝ) ≤ T := by dsimp [T]; linarith
  have hshift : 2 * Fintype.card (Option (G ⊕ N)) * (2 * Centry) ≤ T := by dsimp [T]; linarith
  have hquad' : Cg *
      (24 * probabilityProfileLipschitz * Fintype.card (Option (G ⊕ N) × X) / ρ) ≤ ε := by
    calc
      _ = Q / ρ := by dsimp only [Q]; ring
      _ ≤ ε := hquad
  refine ⟨hδ, hδ1, hmesh, hρ, hthreshold.trans hTρ, hprofile.trans hTρ,
    hshift.trans hTρ, hmove, hquad', ?_⟩
  intro period hperiod Γ Kp E₁
  have hj : (Fintype.card (Unit ⊕ Fin q) : ℝ) ≤ p := by
    simpa only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Nat.add_comm 1] using hq
  have hper := coefficientErrorPeriod_exp_sq hp hm hMp hperiod
  have hΓ : Γ ≤ Real.exp (p ^ 3) := by
    have h := pow_le_exp_mul_of_le_exp (Nat.cast_nonneg period) hper (sq_nonneg p) _ hj
    exact h.trans_eq (congrArg Real.exp (by ring))
  have hKp : Kp ≤ K := mul_le_mul_of_nonneg_right hΓ (by positivity)
  have hKp0 : 0 ≤ Kp := by dsimp [Kp, Γ]; positivity
  have hcap := spatialPeriodDensityCap_le_exp q s hp hM hm hq hG hMp hperiod
  have hmass := coarseReferenceMassConstant_exp_bound q X hp hq hX hL hW hgrowth hWL
  have hmass0 : 0 ≤ coarseReferenceMassConstant q X W L := by
    have hprofile := smoothProbabilityProfile_pos_zero
    unfold coarseReferenceMassConstant
    positivity
  have hcap0 := anisotropicSpatialDensityCap_nonneg s hκ
  have hactualCap0 : 0 ≤ Γ * anisotropicSpatialDensityCap s (1 / (M : ℝ)) := by
    dsimp [Γ]
    positivity
  have he0 : 0 ≤ E₁ := by
    dsimp only [E₁]
    rw [anisotropicSpatialError_decomposition]
    change 0 ≤ A / ρ + B * ξ + Kp * δ
    positivity
  have he : E₁ ≤ A / ρ + B * ξ + K * δ := by
    dsimp only [E₁]
    rw [anisotropicSpatialError_decomposition]
    change A / ρ + B * ξ + Kp * δ ≤ A / ρ + B * ξ + K * δ
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hKp hδ.le)
  have hresult := hsite hactualCap0 hcap hmass0 hmass
  dsimp only at hresult
  apply le_trans _ hresult
  gcongr

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedActiveGridPlateau
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

variable {m : ℕ} {G : Type*}
variable {I : Fin m → Type*} {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α]
variable (rowFamily : (Σ j : Fin m, Fin (n j)) → Finset (Finset α))

noncomputable def allocatedGridAxisWindowVolume (a : Σ j : Fin m, Fin (n j)) : ℝ :=
  (2 * allocatedNaturalSupportRadius (G := G) B α a.1 a.2 + 3) ^ (rowFamily a).card

theorem allocatedGridAxisWindowVolume_nonneg (a : Σ j : Fin m, Fin (n j)) :
    0 ≤ allocatedGridAxisWindowVolume (G := G) B rowFamily a := by
  have h := allocatedNaturalSupportRadius_nonneg (G := G) B α a.1 a.2
  unfold allocatedGridAxisWindowVolume
  positivity

noncomputable def allocatedGridFamilyWindowVolume : ℝ :=
  (1 + ∑ a, allocatedGridAxisWindowVolume (G := G) B rowFamily a) ^
    Fintype.card (Σ j : Fin m, Fin (n j))

theorem allocatedGridFamilyWindowVolume_nonneg :
    0 ≤ allocatedGridFamilyWindowVolume (G := G) B rowFamily := by
  have hs : 0 ≤ ∑ a, allocatedGridAxisWindowVolume (G := G) B rowFamily a :=
    Finset.sum_nonneg (fun a _ => allocatedGridAxisWindowVolume_nonneg (G := G) B rowFamily a)
  unfold allocatedGridFamilyWindowVolume
  positivity

theorem allocatedSelectedWindowVolume_le {A : Type*} [Fintype A]
    (selected : A → Σ j : Fin m, Fin (n j)) (hselected : Function.Injective selected) :
    (∏ a, allocatedGridAxisWindowVolume (G := G) B rowFamily (selected a)) ≤
      allocatedGridFamilyWindowVolume (G := G) B rowFamily := by
  let C := 1 + ∑ a, allocatedGridAxisWindowVolume (G := G) B rowFamily a
  have hs : 0 ≤ ∑ a, allocatedGridAxisWindowVolume (G := G) B rowFamily a :=
    Finset.sum_nonneg (fun a _ => allocatedGridAxisWindowVolume_nonneg (G := G) B rowFamily a)
  have hC : 1 ≤ C := by dsimp only [C]; linarith
  have hbound (a : A) : allocatedGridAxisWindowVolume (G := G) B rowFamily (selected a) ≤ C := by
    have h := Finset.single_le_sum
      (fun a _ => allocatedGridAxisWindowVolume_nonneg (G := G) B rowFamily a) (Finset.mem_univ (selected a))
    dsimp only [C]
    linarith
  calc
    _ ≤ ∏ _a : A, C := Finset.prod_le_prod₀
      (fun a _ => allocatedGridAxisWindowVolume_nonneg (G := G) B rowFamily (selected a)) (fun a _ => hbound a)
    _ = C ^ Fintype.card A := by simp only [Finset.prod_const, Finset.card_univ]
    _ ≤ C ^ Fintype.card (Σ j : Fin m, Fin (n j)) :=
      pow_le_pow_right₀ hC (Fintype.card_le_of_injective selected hselected)
    _ = allocatedGridFamilyWindowVolume (G := G) B rowFamily := rfl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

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
variable (rowSets : Fin m → Finset (Finset α))

local notation "gridAxes" => {a // allocatedGridAxis (I := I) U b S.value a}

def allocatedGridIntegerAxis : gridAxes → Σ j : Fin m, Fin (n j)
  | ⟨⟨_, Sum.inl _⟩, ha⟩ => False.elim ha
  | ⟨⟨j, Sum.inr i⟩, _⟩ => ⟨j, i⟩

local notation "ig" => allocatedGridIntegerAxis B U b S

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
theorem allocatedGridIntegerAxis_grid (a : gridAxes) :
    allocatedGridAxis (I := I) U b S.value ⟨(ig a).1, Sum.inr (ig a).2⟩ := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · exact ha

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
theorem allocatedGridIntegerAxis_injective : Function.Injective ig := by
  have hinv (a : gridAxes) : (⟨(ig a).1, Sum.inr (ig a).2⟩ : LayerSamplerAxis I n) = a.val := by
    rcases a with ⟨⟨j, i | i⟩, ha⟩
    · exact False.elim ha
    · rfl
  intro a c h
  apply Subtype.ext
  rw [← hinv a, ← hinv c, h]

def allocatedActiveGrid (a : gridAxes) : Prop :=
  S.value ^ ((ig a).1.val + 1) < basisAxisScale (b (ig a).1) (ig a).2

local notation "activeAxes" => {a : gridAxes // allocatedActiveGrid B U b S a}
local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})

def allocatedGridIntegerValues (a : gridAxes) (z : CoefficientJetAxisRow (rowTypes) a.val) :
    rowSets (ig a).1 → ℤ := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · exact z

noncomputable def allocatedGridNaturalScale (a : gridAxes) : ℕ :=
  allocatedPrincipalGridScale (G := G) B U b (R := R) (ig a).1 (ig a).2

local notation "axisN" => allocatedGridNaturalScale B U b S

include hR in
omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
theorem allocatedGridNaturalScale_pos (a : gridAxes) : 0 < axisN a :=
  allocatedPrincipalGridScale_pos_of_radius B U b hR (ig a).1 (ig a).2

noncomputable def allocatedGridNaturalWindow (a : gridAxes) :
    Finset (CoefficientJetAxisRow (rowTypes) a.val) := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · exact naturalScaleIntegerWindow (rowSets j) (allocatedNaturalSupportRadius (G := G) B α j i)
      (allocatedPrincipalGridScale (G := G) B U b (R := R) j i)

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] [DecidableEq α] in
theorem allocatedGridNaturalWindow_outside (a : gridAxes)
    (z : CoefficientJetAxisRow (rowTypes) a.val)
    (hz : z ∉ allocatedGridNaturalWindow B U b S rowSets a) :
    ¬∀ t, |(allocatedGridIntegerValues B U b S rowSets a z t : ℝ)| ≤
      allocatedNaturalSupportRadius (G := G) B α (ig a).1 (ig a).2 * axisN a := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · exact fun h => hz (mem_naturalScaleIntegerWindow_of_bound _ _ _ h)

include hR in
omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] [DecidableEq α] in
theorem allocatedGridNaturalWindow_card_le (a : gridAxes) :
    ((allocatedGridNaturalWindow B U b S rowSets a).card : ℝ) ≤
      allocatedGridAxisWindowVolume (G := G) B (fun a => rowSets a.1) (ig a) *
        (axisN a : ℝ) ^ (rowSets (ig a).1).card := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · dsimp only [allocatedGridNaturalWindow, allocatedGridAxisWindowVolume,
      allocatedGridNaturalScale, allocatedGridIntegerAxis]
    convert naturalScaleIntegerWindow_card_le (rowSets j)
        (allocatedNaturalSupportRadius_nonneg (G := G) B α j i)
        (allocatedPrincipalGridScale_pos_of_radius (G := G) B U b hR j i) using 1
    · congr 2
    · simp only [Fintype.card_coe]

noncomputable def allocatedActiveNaturalVolume : ℝ :=
  ∏ a : activeAxes, (axisN a.val : ℝ) ^ (rowSets (ig a.val).1).card

include hR in
omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] [Fintype α] [DecidableEq α] in
theorem allocatedActiveNaturalVolume_pos : 0 < allocatedActiveNaturalVolume B U b S rowSets :=
  Finset.prod_pos (fun a _ => pow_pos (Nat.cast_pos.mpr (allocatedGridNaturalScale_pos B U b hR S a.val)) _)

include hR in
omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] [DecidableEq α] in
theorem allocatedActiveWindow_volume :
    (∏ a : gridAxes, if allocatedActiveGrid B U b S a then
      ((allocatedGridNaturalWindow B U b S rowSets a).card : ℝ) else 1) ≤
      allocatedGridFamilyWindowVolume (G := G) B (fun a => rowSets a.1) *
        allocatedActiveNaturalVolume B U b S rowSets := by
  have heq := Fintype.prod_of_injective (fun a : activeAxes => a.val) Subtype.val_injective
    (fun a : activeAxes => ((allocatedGridNaturalWindow B U b S rowSets a.val).card : ℝ))
    (fun a : gridAxes => if allocatedActiveGrid B U b S a then
      ((allocatedGridNaturalWindow B U b S rowSets a).card : ℝ) else 1)
    (by
      intro a ha
      exact ite_eq_right (fun h => ha ⟨⟨a, h⟩, rfl⟩))
    (by intro a; rw [ite_eq_left a.property])
  rw [← heq]
  calc
    _ ≤ ∏ a : activeAxes, allocatedGridAxisWindowVolume (G := G) B (fun a => rowSets a.1) (ig a.val) *
        (axisN a.val : ℝ) ^ (rowSets (ig a.val).1).card :=
      Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
        (fun a _ => allocatedGridNaturalWindow_card_le B U b hR S rowSets a.val)
    _ = (∏ a : activeAxes, allocatedGridAxisWindowVolume (G := G) B (fun a => rowSets a.1) (ig a.val)) *
        allocatedActiveNaturalVolume B U b S rowSets := Finset.prod_mul_distrib
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (allocatedSelectedWindowVolume_le (G := G) B (fun a => rowSets a.1) (fun a : activeAxes => ig a.val)
        ((allocatedGridIntegerAxis_injective B U b S).comp Subtype.val_injective))
      (allocatedActiveNaturalVolume_pos B U b hR S rowSets).le

variable (x : G → IntegerScalarCubeBox α S.value)
variable (q : ℕ) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = r)))

local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset α))
local notation "laws" => allocatedSupportedGridJetPMF B U b hR hσ S x (rows) q r hcell

theorem allocatedSupportedGridJetPMF_integer (a : gridAxes)
    (z : CoefficientJetAxisRow (rowTypes) a.val) :
    (laws a z).toReal =
      (allocatedSupportedPhysicalGridPMF B U b hR hσ S q r hcell (ig a).1 (ig a).2
        (rowSets (ig a).1) x (allocatedGridIntegerValues B U b S rowSets a z)).toReal := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · rfl

variable (hq : 0 < q) (hsize : (Fintype.card α + 1) * q ≤ S.value)
variable (P ε : ℝ)
variable (M : {a : {a // allocatedGridAxis (I := I) U b S.value a} // allocatedActiveGrid B U b S a} → ℕ)
variable [∀ a, NeZero (M a)]

noncomputable def allocatedActivePlateauAxis (a : activeAxes)
    (z : CoefficientJetAxisRow (rowTypes) a.val.val) : ℂ :=
  allocatedBudgetedPlateauApproximation B U b hR hσ S q r (ig a.val).1 (ig a.val).2 a.property
    hq hsize P ε (M a) (rowSets (ig a.val).1) (allocatedGridIntegerValues B U b S rowSets a.val z)

theorem allocatedActivePlateauAxis_zero
    (hrows : ∀ j t, t ∈ rowSets j → t.card ≤ j.val + 1)
    (a : activeAxes) (z : CoefficientJetAxisRow (rowTypes) a.val.val)
    (hz : z ∉ allocatedGridNaturalWindow B U b S rowSets a.val) :
    (laws a.val z).toReal = 0 ∧ allocatedActivePlateauAxis B U b hR hσ S rowSets q r hq hsize P ε M a z = 0 := by
  have hout := allocatedGridNaturalWindow_outside B U b S rowSets a.val z hz
  constructor
  · rw [allocatedSupportedGridJetPMF_integer B U b hR hσ S rowSets x q r hcell]
    rw [allocatedNaturalPhysicalPoint_zero_off_window B U b hR hσ S (ig a.val).1 (ig a.val).2
      a.property q r hq hsize hcell (allocatedGridIntegerAxis_grid B U b S a.val)
      (rowSets (ig a.val).1) (hrows _) x _ hout, ENNReal.toReal_zero]
  · exact allocatedBudgetedPlateau_zero_off_window B U b hR hσ S (ig a.val).1 (ig a.val).2
      a.property q r hq hsize P ε (M a) (rowSets (ig a.val).1) _ hout

theorem allocatedActivePlateauAxis_estimates
    (hgamma : ∀ a : activeAxes, principalProfileSize (R (ig a.val).1)
      (Finset.card (layerIntegerPrincipalSlots (G := G) B (ig a.val).1 (ig a.val).2)) ≤ S.value)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hcP : scalarCubePrimitiveEnvelope Empty L 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α L 1 0 q ≤ P)
    (hM : ∀ a, M a = allocatedGridTorusFactor B α (ig a.val) * axisN a.val)
    (hrows : ∀ j t, t ∈ rowSets j → t.card ≤ j.val + 1)
    (hB : ∀ a : activeAxes, positiveModerateSpectrumBlockCount (ig a.val).1.val
      (rowSets (ig a.val).1).card ((layerTailDegree m + 2) * (rowSets (ig a.val).1).card) ≤
        Fintype.card (B ⟨(ig a.val).1, Sum.inr (ig a.val).2⟩))
    (hε : 0 < ε) (hε1 : ε ≤ 1) (a : activeAxes)
    (z : CoefficientJetAxisRow (rowTypes) a.val.val) :
    ‖allocatedActivePlateauAxis B U b hR hσ S rowSets q r hq hsize P ε M a z‖ ≤
        allocatedGridPointCap B P (ig a.val) (rowSets (ig a.val).1) ∧
      ‖(((axisN a.val : ℝ) ^ (rowSets (ig a.val).1).card * (laws a.val z).toReal : ℝ) : ℂ) -
        allocatedActivePlateauAxis B U b hR hσ S rowSets q r hq hsize P ε M a z‖ ≤ ε := by
  constructor
  · exact allocatedBudgetedPlateauApproximation_norm_le B U b hR hσ S q r (ig a.val).1 (ig a.val).2
      a.property hq hsize (allocatedGridIntegerAxis_grid B U b S a.val) (hgamma a)
      L hL P hcP hsP (hM a) (rowSets (ig a.val).1) (hrows _) (hB a) ε _
  · rw [allocatedSupportedGridJetPMF_integer B U b hR hσ S rowSets x q r hcell]
    exact allocatedBudgetedPlateauApproximation_error B U b hR hσ S q r (ig a.val).1 (ig a.val).2
      a.property hq hsize hcell (allocatedGridIntegerAxis_grid B U b S a.val) (hgamma a)
      L hL P hcP hsP (hM a) (rowSets (ig a.val).1) (hrows _) (hB a) hε hε1 x _

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedSupportedSlicedResidueJet
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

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
variable (q : ℕ) (hq : 0 < q) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ t, 0 < H t)
variable (hsubset : ∀ t, integerProgressionSupport (c t) (step t : ℤ) (H t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n) H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
variable (j : Fin m) (i : Fin (n j))

local notation "conditioned" => containedSupportedProgressionLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) H step c (allocatedPrincipalSides_pos B U basis S) hH hsubset q r hcell

noncomputable def allocatedSupportedSlicedResidueJetPMF
    (rows : Finset (Finset α)) (shift : rows → ℤ) : PMF (rows → ℤ) :=
  (dependentProductPMF (fun b : B ⟨j, Sum.inr i⟩ =>
    allocatedLayerIntegerPMFs B U basis hR hσ S j i
      (principalCoefficientSlot (G := G) (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ b))).bind
    (fun coeff => (conditioned).toPMF.map (fun y =>
      shift + ∑ b, fun t : rows => coeff b *
        integerBooleanBlockJet (fun v k => (y ⟨⟨j, Sum.inr i⟩, b, v⟩ k : ℤ)) t))

theorem allocatedSupportedSlicedResidueJetPMF_source
    (hactive : S.value ^ (j.val + 1) < basisAxisScale (basis j) i)
    (hsize : ∀ b v, (Fintype.card α + 1) * q ≤ H ⟨⟨j,Sum.inr i⟩,b,v⟩)
    (rows : Finset (Finset α)) (shift : rows → ℤ) :
    let sources := principalSupportedAxisSources B (layerSamplerDegree I n) H hH q hq r
      ⟨j, Sum.inr i⟩ hsize
    let coeff := fun _ : B ⟨j,Sum.inr i⟩ => allocatedPrincipalNormalizedSource B U basis hR S j i hactive
    let lower := fun (b : B ⟨j,Sum.inr i⟩) (v : Fin (j.val + 1)) (a : Option α) =>
      if a = none then c ⟨⟨j,Sum.inr i⟩,b,v⟩ else 0
    let strides := fun (b : B ⟨j,Sum.inr i⟩) (v : Fin (j.val + 1)) (_ : Option α) =>
      step ⟨⟨j,Sum.inr i⟩,b,v⟩
    (weightedModerateIntegerProductSource coeff sources).toPMF.map
      (weightedAffineModerateIntegerJetSum coeff sources lower strides rows (fun _ => 0) shift) =
      allocatedSupportedSlicedResidueJetPMF B U basis hR hσ S q r H step c hH hsubset hcell j i rows shift := by
  intro sources coeff lower strides
  have hp := containedSupportedProgressionLaw_jet_sum_law B (layerSamplerDegree I n)
    (allocatedPrincipalSides B U basis S) H step c (allocatedPrincipalSides_pos B U basis S)
    hH hsubset q hq r hcell ⟨j,Sum.inr i⟩ hsize coeff rows (fun _ => 0) shift
  dsimp only at hp
  have hc := congrArg (fun p : B ⟨j,Sum.inr i⟩ → PMF ℤ => dependentProductPMF p)
    (funext (fun b => allocatedPrincipalNormalizedSource_law B U basis hR hσ S j i hactive b))
  rw [hc] at hp
  simp only [zero_add] at hp
  convert hp using 1 <;> rfl

theorem allocatedSupportedSlicedResidueJetPMF_constant_mixture
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    (rows : Finset (Finset α)) (x : G → IntegerScalarCubeBox α S.value) :
    (conditioned).toPMF.bind (fun y =>
      integerMatrixImagePMF (boundedCoefficientJetMatrix
        (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y)
        (allocatedPhysicalCubeDirections B U basis S x y) (j.val + 1)
        (fun t : rows => (t : Finset α))) (allocatedLayerIntegerPMFs B U basis hR hσ S j i)) =
      (allocatedLayerIntegerPMFs B U basis hR hσ S j i
        (principalCoefficientChoice (G := G) (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ none)).bind
        (fun z => allocatedSupportedSlicedResidueJetPMF B U basis hR hσ S q r H step c hH hsubset hcell j i rows
          (fun t => booleanCoefficient (fun _ : Finset α => z) t)) := by
  let p := (conditioned).toPMF
  let a := dependentProductPMF (fun b : B ⟨j, Sum.inr i⟩ =>
    allocatedLayerIntegerPMFs B U basis hR hσ S j i
      (principalCoefficientSlot (G := G) (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ b))
  let constLaw := allocatedLayerIntegerPMFs B U basis hR hσ S j i
    (principalCoefficientChoice (G := G) (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ none)
  let f (y : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U basis S))
      (z : ℤ) (coeff : B ⟨j, Sum.inr i⟩ → ℤ) : rows → ℤ :=
    (fun t : rows => booleanCoefficient (fun _ : Finset α => z) t) +
      ∑ b, fun t : rows => coeff b * integerBooleanBlockJet
        (fun v k => (y ⟨⟨j, Sum.inr i⟩, b, v⟩ k : ℤ)) t
  have hpoint y : integerMatrixImagePMF (boundedCoefficientJetMatrix
        (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y)
        (allocatedPhysicalCubeDirections B U basis S x y) (j.val + 1)
        (fun t : rows => (t : Finset α))) (allocatedLayerIntegerPMFs B U basis hR hσ S j i) =
      constLaw.bind (fun z => a.map (f y z)) := by
    rw [allocatedPhysicalGridJetPMF_principal B U basis hR hσ S j i hgrid,
      independentProductPMF_option, PMF.map_bind]
    simp only [PMF.map_comp]
    apply congrArg (fun k : ℤ → PMF (rows → ℤ) => constLaw.bind k)
    funext z
    apply congrArg (fun g : (B ⟨j, Sum.inr i⟩ → ℤ) → rows → ℤ => a.map g)
    funext coeff t
    simp only [Function.comp_apply, f, Pi.add_apply, Finset.sum_apply,
      Option.elim_none, Option.elim_some]
  simp_rw [hpoint]
  change p.bind (fun y => constLaw.bind (fun z => a.map (f y z))) =
    constLaw.bind (fun z => a.bind (fun coeff => p.map (fun y => f y z coeff)))
  refine (PMF.bind_comm p constLaw (fun y z => a.map (f y z))).trans ?_
  apply congrArg (fun k : ℤ → PMF (rows → ℤ) => constLaw.bind k)
  funext z
  exact PMF.bind_comm p a (fun y coeff => PMF.pure (f y z coeff))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedSupportedSlicedInactiveSource
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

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
variable (q : ℕ) (hq : 0 < q) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ t, 0 < H t)
variable (hsubset : ∀ t, integerProgressionSupport (c t) (step t : ℤ) (H t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n) H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
variable (j : Fin m) (i : Fin (n j))

local notation "conditioned" => containedSupportedProgressionLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) H step c (allocatedPrincipalSides_pos B U basis S) hH hsubset q r hcell

theorem allocatedSupportedSlicedInactiveResidueJetPMF_source
    (hsmall : basisAxisScale (basis j) i ≤ S.value ^ (j.val + 1))
    (hlarge : 2 * inactiveDenominator
      (principalProfileSize (R j) (layerIntegerPrincipalSlots (G := G) B j i).card) ≤ basisAxisScale (basis j) i)
    (hsize : ∀ b v, (Fintype.card α + 1) * q ≤ H ⟨⟨j,Sum.inr i⟩,b,v⟩)
    (rows : Finset (Finset α)) (shift : rows → ℤ) :
    let sources := principalSupportedAxisSources B (layerSamplerDegree I n) H hH q hq r ⟨j,Sum.inr i⟩ hsize
    let lower := fun (b : B ⟨j,Sum.inr i⟩) (v : Fin (j.val + 1)) (a : Option α) =>
      if a = none then c ⟨⟨j,Sum.inr i⟩,b,v⟩ else 0
    let strides := fun (b : B ⟨j,Sum.inr i⟩) (v : Fin (j.val + 1)) (_ : Option α) => step ⟨⟨j,Sum.inr i⟩,b,v⟩
    (weightedCubeIntegerSource sources).toPMF.map (affineWeightedCubeIntegerSum sources lower strides rows shift) =
      allocatedSupportedSlicedResidueJetPMF B U basis hR hσ S q r H step c hH hsubset hcell j i rows shift := by
  intro sources lower strides
  have hcoeff : (dependentProductPMF (fun a : B ⟨j, Sum.inr i⟩ =>
      allocatedLayerIntegerPMFs B U basis hR hσ S j i
        (principalCoefficientSlot (G := G) (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ a))) =
      PMF.pure (fun _ : B ⟨j, Sum.inr i⟩ => (1 : ℤ)) := by
    ext c
    rw [dependentProductPMF_apply]
    simp_rw [allocatedInactivePrincipalPMF B U basis S j i hR hσ hsmall, inactivePrincipal_large hlarge]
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
  unfold allocatedSupportedSlicedResidueJetPMF
  rw [hcoeff, PMF.pure_bind]
  simp only [one_mul]
  exact containedSupportedProgressionLaw_unit_block_law B (layerSamplerDegree I n)
    (allocatedPrincipalSides B U basis S) H step c (allocatedPrincipalSides_pos B U basis S)
    hH hsubset q hq r hcell ⟨j,Sum.inr i⟩ hsize rows shift

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedInactivePointCap
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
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
local notation "torus" => blockTorusFactor (Fintype.card α) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 2
local notation "radius" => blockJetScaleBound (Fintype.card α) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 1

variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
local notation "constantLaw" => allocatedLayerIntegerPMFs B U b hR hσ S j i
  (principalCoefficientChoice (G := G) (layerSamplerDegree I n) (Sigma.mk j (Sum.inr i)) none)

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
noncomputable def allocatedInactivePlateauApproximation
    (M : ℕ) [NeZero M] (rows : Finset (Finset α)) (z : rows → ℤ)
    (F : Finset (rows → Fin M)) : ℂ :=
  ∫ c, weightedCubePlateauApproximation source height radius rows
    (fun t => booleanCoefficient (fun _ : Finset α => c) t) z F ∂(constantLaw).toMeasure

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
theorem allocatedInactivePlateauApproximation_norm_le
    {M : ℕ} [NeZero M] (hM : M = torus * height)
    (rows : Finset (Finset α)) (z : rows → ℤ) (F : Finset (rows → Fin M)) {C : ℝ}
    (hcap : (∑ k, ‖∏ a, weightedCubeGridCoefficient (source a) M rows k‖) ≤ C) :
    ‖allocatedInactivePlateauApproximation B U b S j i q hq r hsize hR hσ M rows z F‖ ≤ C := by
  have hscale : ((height : ℝ) / M) ^ rows.card ≤ 1 := by
    rw [hM, Nat.cast_mul]
    exact grid_scale_factor_le_one _ _ _ (blockTorusFactor_pos _ _ _ _) (basisAxisScale_pos (b j) i)
  unfold allocatedInactivePlateauApproximation
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
    (ae_of_all (constantLaw).toMeasure (fun c =>
      weightedCubePlateauApproximation_norm_le source radius rows _ z F hscale hcap))

theorem exists_allocated_inactive_plateau_spectrum
    [Nonempty (B ⟨j, Sum.inr i⟩)]
    (hsmall : height ≤ S.value ^ degree) (hlarge : 2 * denom ≤ height)
    (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
    (hgrid : allocatedGridAxis (I := I) U b S.value ⟨j, Sum.inr i⟩)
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
      ∀ (x : G → IntegerScalarCubeBox α S.value) (z : rows → ℤ),
        ‖(((height : ℝ) ^ rows.card *
            (allocatedSupportedPhysicalGridPMF B U b hR hσ S q r hcell j i rows x z).toReal : ℝ) : ℂ) -
          allocatedInactivePlateauApproximation B U b S j i q hq r hsize hR hσ
            (torus * height) rows z F‖ ≤ ε := by
  let : NeZero height := ⟨(basisAxisScale_pos (b j) i).ne'⟩
  have hs (a : B ⟨j, Sum.inr i⟩) (v : Fin degree) : ScalarCubePrimitiveBudget (source a v) A P :=
    (allocatedLocalResidueSources_primitive B U b S j i q hq r hsize a v A).mono hP
  have hP1 : 1 ≤ P :=
    (hs (Classical.choice (inferInstance : Nonempty (B ⟨j, Sum.inr i⟩))) ⟨0, Nat.zero_lt_succ _⟩).one_le
  obtain ⟨hu, hl, hp⟩ := allocatedInactiveResidueSources_scale B U b S j i q hq r hsize hsmall hlarge
  have hu2 a : (∏ v, ((source a v).length : ℝ)) ≤ 2 * height :=
    (hu a).trans (by linarith only [show (0 : ℝ) ≤ height from Nat.cast_nonneg _])
  obtain ⟨F, hcard, hcap, hchar, herr⟩ := weightedCube_integer_density_approximation (K := height)
    source A hA hP1 (show (0 : ℝ) ≤ 2 by norm_num) (by positivity) (by positivity) hε hε1 hs
    hu2 hl degree hp rows hrows hB
  refine ⟨F, hcard, hcap, hchar, ?_⟩
  have hpoint (shift z : rows → ℤ) :
      ‖(((height : ℝ) ^ rows.card *
          (allocatedSupportedResidueJetPMF B U b hR hσ S q r hcell j i rows shift z).toReal : ℝ) : ℂ) -
        weightedCubePlateauApproximation source height radius rows shift z F‖ ≤ ε := by
    apply weightedCubePlateauApproximation_error source zero_le_one (basisAxisScale_pos (b j) i)
      (fun a => by simpa only [one_mul] using hu a) rows hrows shift z _
      (allocatedInactiveResidueJetPMF_source B U b S j i q hq r hsize hR hσ hsmall hlarge hcell rows shift)
      F hε.le
    intro hz
    have hbuffer := blockJetScaleBound_buffer_le_double (Fintype.card α) degree
      (Fintype.card (B ⟨j, Sum.inr i⟩)) Fintype.card_pos
    have h := herr shift z (fun t => (hz t).trans
      (mul_le_mul_of_nonneg_right hbuffer (Nat.cast_nonneg height)))
    rw [finiteImageMass_eq_toPMF,
      allocatedInactiveResidueJetPMF_source B U b S j i q hq r hsize hR hσ hsmall hlarge hcell rows shift] at h
    exact h
  intro x z
  unfold allocatedSupportedPhysicalGridPMF allocatedInactivePlateauApproximation
  rw [allocatedSupportedResidueJetPMF_constant_mixture B U b hR hσ S q r hcell j i hgrid rows x]
  apply pmf_bind_point_approximation_error (constantLaw) _ z _ (pow_nonneg (Nat.cast_nonneg height) _)
  intro c
  exact hpoint _ z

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
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (j : Fin m) (i : Fin (n j)) (q : ℕ) (hq : 0 < q)
variable (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)

local notation "height" => basisAxisScale (b j) i
local notation "degree" => Fin.val j + 1
local notation "denom" => inactiveDenominator
  (principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i)))
local notation "cost" => (denom : ℝ) * 2 ^ degree
local notation "torus" => blockTorusFactor (Fintype.card α) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 2
local notation "radius" => blockJetScaleBound (Fintype.card α) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 1
local notation "constantLaw" => allocatedLayerIntegerPMFs B U b hR hσ S j i
  (principalCoefficientChoice (G := G) (layerSamplerDegree I n) (Sigma.mk j (Sum.inr i)) none)

variable (rows : Finset (Finset α)) (P ε : ℝ)

local notation "bias" => uniformBlockRetainedBias (Fin.val j) (Finset.card rows) (degree * Finset.card rows) P
  ((torus : ℝ) * cost) (((torus : ℝ) * cost) ^ Finset.card rows) ε
local notation "sizeBound" => uniformSpectrumSizeConstant (Fin.val j) (Finset.card rows) (degree * Finset.card rows) P
  ((torus : ℝ) * cost) (((torus : ℝ) * cost) ^ Finset.card rows) /
  ε ^ max (majorArcSpectrumExponent (Fin.val j) (Finset.card rows)) (majorArcLengthExponent (Fin.val j) * (degree * Finset.card rows))
local notation "cap" => uniformSpectrumAbsoluteCap (Fin.val j) (Finset.card rows) (degree * Finset.card rows) P
  ((torus : ℝ) * cost) (((torus : ℝ) * cost) ^ Finset.card rows)
local notation "periodBound" => uniformCharacterDenominatorBound (Fin.val j) (Finset.card rows) (degree * Finset.card rows) P
  ((torus : ℝ) * cost) (((torus : ℝ) * cost) ^ Finset.card rows) bias
local notation "frequencyBound" => 2 * majorArcCoverConstant (Fin.val j) (Finset.card rows) P ((torus : ℝ) * cost) /
  bias ^ majorArcCoverExponent (Fin.val j) (Finset.card rows)
local notation "freq" => Real.toNNReal frequencyBound
local notation "supportRadius" => (Finset.card rows : ℝ) * (radius + R j / 4)

local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))
local notation "smallHeight" => (max (2 * denom)
  (integerAxisShortBound degree ((Fintype.card α + 1) * q) gamma) : ℕ)
local notation "Slots" => BoundedCoefficientExponent (LayerSamplerVariables G I n B) degree
local notation "shortRadius" => (Finset.card rows : ℝ) * ((Fintype.card Slots : ℝ) *
  ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ degree) * R j)
local notation "commonRadius" => max supportRadius shortRadius + 1 / 4

include hq in
theorem allocatedInactiveGrid_normalized_norm_le
    [Nonempty (B ⟨j, Sum.inr i⟩)]
    (hsize : (Fintype.card α + 1) * q ≤ S.value)
    (hsmall : height ≤ S.value ^ degree)
    (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
    (hgrid : allocatedGridAxis (I := I) U b S.value ⟨j, Sum.inr i⟩)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    (hP : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P)
    (hrows : ∀ t ∈ rows, t.card ≤ degree)
    (hB : uniformSpectrumBlockCount j.val rows.card (degree * rows.card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    (x : G → IntegerScalarCubeBox α S.value) (z : rows → ℤ) :
    ‖(((height : ℝ) ^ rows.card *
      (allocatedSupportedPhysicalGridPMF B U b hR hσ S q r hcell j i rows x z).toReal : ℝ) : ℂ)‖ ≤
      max (cap + 1) ((smallHeight : ℝ) ^ rows.card) := by
  let : NeZero height := ⟨(basisAxisScale_pos (b j) i).ne'⟩
  rcases allocatedGridSide_normalizable_or_bounded B U b S q j i hq hsize with hl | hs
  · obtain ⟨F, _, hcap, _, he⟩ := exists_allocated_inactive_plateau_spectrum B U b S j i q hq r hl.2
      hR hσ hsmall hl.1 hcell hgrid A hA P 1 hP zero_lt_one le_rfl rows hrows hB
    have hb := allocatedInactivePlateauApproximation_norm_le B U b S j i q hq r hl.2
      hR hσ (M := torus * height) rfl rows z F hcap
    have ht := norm_sub_le_norm_sub_add_norm_sub
      ((((height : ℝ) ^ rows.card *
        (allocatedSupportedPhysicalGridPMF B U b hR hσ S q r hcell j i rows x z).toReal : ℝ) : ℂ))
      (allocatedInactivePlateauApproximation B U b S j i q hq r hl.2 hR hσ (torus * height) rows z F) 0
    simp only [sub_zero] at ht
    exact ((ht.trans (add_le_add (he x z) hb)).trans_eq (add_comm 1 cap)).trans (le_max_left _ _)
  · have hp : (allocatedSupportedPhysicalGridPMF B U b hR hσ S q r hcell j i rows x z).toReal ≤ 1 := by
      exact (ENNReal.toReal_mono (by simp) (PMF.coe_le_one _ _)).trans_eq ENNReal.toReal_one
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) ENNReal.toReal_nonneg)]
    exact ((mul_le_of_le_one_right (pow_nonneg (Nat.cast_nonneg _) _) hp).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hs) _)).trans (le_max_right _ _)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedInactiveSupport
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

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
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)

local notation "height" => basisAxisScale (b j) i
local notation "degree" => Fin.val j + 1
local notation "denom" => inactiveDenominator
  (principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i)))
local notation "source" => allocatedLocalResidueSources B U b S j i q hq r hsize
local notation "radius" => blockJetScaleBound (Fintype.card α) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 1
local notation "constantLaw" => allocatedLayerIntegerPMFs B U b hR hσ S j i
  (principalCoefficientChoice (G := G) (layerSamplerDegree I n) (Sigma.mk j (Sum.inr i)) none)

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
theorem allocatedConstantLaw_height_bound (c : ℤ) (hc : c ∈ (constantLaw).support) :
    |(c : ℝ)| ≤ (R j / 4) * height := by
  change c ∈ (allocatedLayerIntegerPMFs B U b hR hσ S j i (constantCoefficientSlot _ _)).support at hc
  rw [allocatedLayerIntegerPMFs_constant B U b hR hσ S j i] at hc
  have hk : (0 : ℝ) < height := Nat.cast_pos.mpr (basisAxisScale_pos (b j) i)
  have hb := constantIntegerPMF_support height (R j / 4) hk (div_pos (hR j) (by norm_num)) hc
  have hdiv : |(c : ℝ) / height| ≤ R j / 4 := by linarith only [hb, hR j]
  rw [abs_div, abs_of_pos hk] at hdiv
  exact (div_le_iff₀ hk).mp hdiv

include hq hsize in
theorem allocatedInactivePhysicalPoint_zero_off_window
    (hsmall : height ≤ S.value ^ degree) (hlarge : 2 * denom ≤ height)
    (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
    (hgrid : allocatedGridAxis (I := I) U b S.value ⟨j, Sum.inr i⟩)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ degree)
    (x : G → IntegerScalarCubeBox α S.value) (z : rows → ℤ)
    (hz : ¬∀ t, |(z t : ℝ)| ≤ (radius + R j / 4) * height) :
    allocatedSupportedPhysicalGridPMF B U b hR hσ S q r hcell j i rows x z = 0 := by
  unfold allocatedSupportedPhysicalGridPMF
  rw [allocatedSupportedResidueJetPMF_constant_mixture B U b hR hσ S q r hcell j i hgrid rows x]
  apply pmf_bind_zero_of_support
  intro c hc
  apply weightedCubePMF_zero_off_scaled_support source zero_le_one
    (fun a => by simpa only [one_mul] using
      (allocatedInactiveResidueSources_scale B U b S j i q hq r hsize hsmall hlarge).1 a)
    rows hrows (fun t => booleanCoefficient (fun _ : Finset α => c) t) z _
    (allocatedInactiveResidueJetPMF_source B U b S j i q hq r hsize hR hσ hsmall hlarge hcell rows _)
  intro hrelative
  apply hz
  apply real_coordinate_support_add z _ hrelative
  intro t
  rw [booleanCoefficient_const]
  split_ifs
  · exact allocatedConstantLaw_height_bound B U b S j i hR hσ c hc
  · simp only [Int.cast_zero, abs_zero]
    exact mul_nonneg (div_nonneg (hR j).le (by norm_num)) (Nat.cast_nonneg _)

include hq hsize in
theorem allocatedInactivePhysicalSites_bound
    (hsmall : height ≤ S.value ^ degree) (hlarge : 2 * denom ≤ height)
    (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
    (hgrid : allocatedGridAxis (I := I) U b S.value ⟨j, Sum.inr i⟩)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ degree)
    (x : G → IntegerScalarCubeBox α S.value) (y : Finset α → ℤ)
    (hy : ∀ t ∉ rows, booleanCoefficient y t = 0)
    (hmass : allocatedSupportedPhysicalGridPMF B U b hR hσ S q r hcell j i rows x
      (fun t => booleanCoefficient y t) ≠ 0) :
    ∀ u, |(y u : ℝ) / height| ≤ rows.card * (radius + R j / 4) := by
  have hcoeff : ∀ t : rows, |((booleanCoefficient y t : ℤ) : ℝ)| ≤ (radius + R j / 4) * height := by
    by_contra hn
    exact hmass (allocatedInactivePhysicalPoint_zero_off_window B U b S j i q hq r hsize hR hσ
      hsmall hlarge hcell hgrid rows hrows x _ hn)
  intro u
  exact integer_boolean_sites_bound y rows hy
    (add_nonneg (blockJetScaleBound_nonneg _ _ _ zero_le_one) (div_nonneg (hR j).le (by norm_num)))
    (Nat.cast_pos.mpr (basisAxisScale_pos (b j) i)) (fun t ht => hcoeff ⟨t, ht⟩) u

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedInactiveNaturalShort
noncomputable section
namespace OAI

section

namespace Erdos3

theorem inactiveDenominator_normalized_bounds {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    1 ≤ γ * inactiveDenominator γ ∧ γ * inactiveDenominator γ ≤ 2 := by
  have hd : (0 : ℝ) < inactiveDenominator γ := Nat.cast_pos.mpr (inactiveDenominator_pos γ)
  have hlo := (div_le_iff₀ hd).mp (inactiveDenominator_bound hγ)
  have hu : (inactiveDenominator γ : ℝ) ≤ γ⁻¹ + 1 := by
    simp only [inactiveDenominator, Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith only [inv_nonneg.mpr hγ.le])
      (Nat.ceil_lt_add_one (inv_nonneg.mpr hγ.le)).le
  refine ⟨hlo, ?_⟩
  calc
    _ ≤ γ * (γ⁻¹ + 1) := mul_le_mul_of_nonneg_left hu hγ.le
    _ = 1 + γ := by rw [mul_add, mul_inv_cancel₀ hγ.ne', mul_one]
    _ ≤ 2 := by linarith only [hγ1]

theorem inactiveNaturalScale_bounds {h K : ℕ} {γ : ℝ}
    (hh : 0 < h) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hlarge : 2 * inactiveDenominator γ ≤ K) :
    (inactiveSideLength h K (inactiveDenominator γ) : ℝ) ^ h ≤ (⌈γ * K⌉₊ : ℝ) ∧
      (⌈γ * K⌉₊ : ℝ) ≤ (2 : ℝ) ^ (h + 1) *
        (inactiveSideLength h K (inactiveDenominator γ) : ℝ) ^ h := by
  let d := inactiveDenominator γ
  let T := inactiveSideLength h K d
  have hd := inactiveDenominator_normalized_bounds hγ hγ1
  have hlow : d * T ^ h ≤ K :=
    (Nat.mul_le_mul_left d (inactiveSideLength_power hh hlarge)).trans
      (by simpa only [Nat.mul_comm] using Nat.div_mul_le_self K d)
  have hlowr : (d : ℝ) * (T : ℝ) ^ h ≤ K := by exact_mod_cast hlow
  have hupr : (K : ℝ) ≤ (d : ℝ) * 2 ^ h * (T : ℝ) ^ h := by
    exact_mod_cast (inactiveSideLength_lower_power hh (inactiveDenominator_pos γ) hlarge).le
  have hT0 : 0 ≤ (T : ℝ) ^ h := pow_nonneg (Nat.cast_nonneg _) _
  constructor
  · calc
      _ ≤ (γ * d) * (T : ℝ) ^ h := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hd.1 hT0
      _ = γ * ((d : ℝ) * (T : ℝ) ^ h) := by ring
      _ ≤ γ * K := mul_le_mul_of_nonneg_left hlowr hγ.le
      _ ≤ _ := Nat.le_ceil _
  · have hup : ⌈γ * K⌉₊ ≤ 2 ^ (h + 1) * T ^ h := by
      apply Nat.ceil_le.mpr
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      calc
        _ ≤ γ * ((d : ℝ) * 2 ^ h * (T : ℝ) ^ h) := mul_le_mul_of_nonneg_left hupr hγ.le
        _ = (γ * d) * (2 ^ h * (T : ℝ) ^ h) := by ring
        _ ≤ 2 * (2 ^ h * (T : ℝ) ^ h) :=
          mul_le_mul_of_nonneg_right hd.2 (mul_nonneg (pow_nonneg (by norm_num) _) hT0)
        _ = _ := by rw [pow_succ]; ring
    exact_mod_cast hup

theorem inactiveNaturalScale_short_bound {h K T : ℕ} {γ : ℝ}
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hT : 0 < T)
    (hK : K ≤ max (2 * inactiveDenominator γ) (integerAxisShortBound h T γ)) :
    ⌈γ * K⌉₊ ≤ 4 * (2 * T) ^ h := by
  have hp : 0 < (2 * T) ^ h := pow_pos (Nat.mul_pos (by norm_num) hT) _
  have hc : K ≤ 2 * inactiveDenominator γ * (2 * T) ^ h := hK.trans
    (max_le (Nat.le_mul_of_pos_right _ hp) (by rfl))
  have hcr : (K : ℝ) ≤ 2 * (inactiveDenominator γ : ℝ) * (2 * (T : ℝ)) ^ h := by exact_mod_cast hc
  have hd := (inactiveDenominator_normalized_bounds hγ hγ1).2
  apply Nat.ceil_le.mpr
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ ≤ γ * (2 * (inactiveDenominator γ : ℝ) * (2 * (T : ℝ)) ^ h) :=
      mul_le_mul_of_nonneg_left hcr hγ.le
    _ = 2 * (γ * inactiveDenominator γ) * (2 * (T : ℝ)) ^ h := by ring
    _ ≤ 2 * 2 * (2 * (T : ℝ)) ^ h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd (by norm_num)) (pow_nonneg (by positivity) _)
    _ = _ := by ring

end Erdos3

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

local notation "scale" => allocatedPrincipalGridScale (G := G) B U b (R := R) j i
local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))

theorem allocatedInactiveResidueSources_natural_scale
    (hR : ∀ j, 0 < R j) (hgamma : gamma ≤ 1)
    (hsmall : height ≤ S.value ^ degree) (hlarge : 2 * denom ≤ height) :
    (∀ a, (∏ v, ((source a v).length : ℝ)) ≤ scale) ∧
    (∀ a, (scale : ℝ) ≤ (2 : ℝ) ^ (degree + 1) * ∏ v, ((source a v).length : ℝ)) ∧
    (∀ a v, (scale : ℝ) ≤ (2 : ℝ) ^ (degree + 1) * ((source a v).length : ℝ) ^ degree) := by
  let T := inactiveSideLength degree height denom
  have hlen (a : B ⟨j, Sum.inr i⟩) (v : Fin degree) : (source a v).length = T := by
    rw [allocatedLocalResidueSources_length]
    simp only [integerAxisSideLength, Nat.not_lt.mpr hsmall, ite_false, T]
  have hprod (a : B ⟨j, Sum.inr i⟩) : (∏ v, ((source a v).length : ℝ)) = (T : ℝ) ^ degree := by
    simp only [hlen, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hb := inactiveNaturalScale_bounds (Nat.zero_lt_succ j.val)
    (principalProfileSize_pos (hR j) _) hgamma hlarge
  refine ⟨?_, ?_, ?_⟩
  · intro a
    rw [hprod]
    exact hb.1
  · intro a
    rw [hprod]
    exact hb.2
  · intro a v
    rw [hlen]
    exact hb.2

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

local notation "scale" => allocatedPrincipalGridScale (G := G) B U b (R := R) j i
local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))
local notation "constantLaw" => allocatedLayerIntegerPMFs B U b hR hσ S j i
  (principalCoefficientChoice (G := G) (layerSamplerDegree I n) (Sigma.mk j (Sum.inr i)) none)

include hR in
omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] [DecidableEq α] in
theorem allocatedGridSide_natural_normalizable_or_bounded (hq : 0 < q)
    (hsize : (Fintype.card α + 1) * q ≤ S.value) (hgamma : gamma ≤ 1) :
    (2 * inactiveDenominator gamma ≤ height ∧
      ∀ (a : B ⟨j, Sum.inr i⟩) (v : Fin degree),
        (Fintype.card α + 1) * q ≤ allocatedPrincipalSides B U b S ⟨⟨j, Sum.inr i⟩, a, v⟩) ∨
      scale ≤ 4 * (2 * ((Fintype.card α + 1) * q)) ^ degree := by
  rcases allocatedGridSide_normalizable_or_bounded B U b S q j i hq hsize with hl | hs
  · exact Or.inl hl
  · exact Or.inr (inactiveNaturalScale_short_bound (principalProfileSize_pos (hR j) _) hgamma
      (Nat.mul_pos (Nat.succ_pos _) hq) hs)

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
theorem allocatedConstantLaw_natural_bound (c : ℤ) (hc : c ∈ (constantLaw).support) :
    |(c : ℝ)| / scale ≤ 2 * ((layerIntegerPrincipalSlots (G := G) B j i).card + 1 : ℝ) := by
  have hscale : (0 : ℝ) < scale := Nat.cast_pos.mpr (allocatedPrincipalGridScale_pos_of_radius B U b hR j i)
  apply (div_le_iff₀ hscale).mpr
  have hN : gamma * height ≤ (scale : ℝ) := Nat.le_ceil _
  calc
    _ ≤ (R j / 4) * height := allocatedConstantLaw_height_bound B U b S j i hR hσ c hc
    _ = (2 * ((layerIntegerPrincipalSlots (G := G) B j i).card + 1 : ℝ)) * (gamma * height) := by
      unfold principalProfileSize
      have hn : (0 : ℝ) < (layerIntegerPrincipalSlots (G := G) B j i).card + 1 := by positivity
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hN (by positivity)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.ForecastInactiveFixedSpectrum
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
local notation "cost" => (2 : ℝ) ^ (degree + 1)
local notation "scale" => allocatedPrincipalGridScale (G := G) B U b (R := R) j i
local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))
local notation "source" => allocatedLocalResidueSources B U b S j i q hq r hsize
local notation "torus" => blockTorusFactor (Fintype.card α) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 1

theorem exists_allocated_inactive_natural_spectrum
    [Nonempty (B ⟨j, Sum.inr i⟩)]
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (hgamma : gamma ≤ 1)
    (hsmall : height ≤ S.value ^ degree) (hlarge : 2 * denom ≤ height)
    (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) (P ε : ℝ)
    (hP : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ degree)
    (hB : uniformSpectrumBlockCount j.val rows.card (degree * rows.card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩)) :
    let : NeZero scale := ⟨(allocatedPrincipalGridScale_pos_of_radius B U b hR j i).ne'⟩
    let ζ := uniformBlockRetainedBias j.val rows.card (degree * rows.card) P
      ((torus : ℝ) * cost) (((torus : ℝ) * cost) ^ rows.card) ε
    ∃ F : Finset (rows → Fin (torus * scale)),
      (F.card : ℝ) ≤ uniformSpectrumSizeConstant j.val rows.card (degree * rows.card) P
        ((torus : ℝ) * cost) (((torus : ℝ) * cost) ^ rows.card) /
          ε ^ max (majorArcSpectrumExponent j.val rows.card) (majorArcLengthExponent j.val * (degree * rows.card)) ∧
      (∑ k, ‖∏ a, weightedCubeGridCoefficient (source a) (torus * scale) rows k‖) ≤
        uniformSpectrumAbsoluteCap j.val rows.card (degree * rows.card) P
          ((torus : ℝ) * cost) (((torus : ℝ) * cost) ^ rows.card) ∧
      (∀ k ∈ F, ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤
        uniformCharacterDenominatorBound j.val rows.card (degree * rows.card) P
          ((torus : ℝ) * cost) (((torus : ℝ) * cost) ^ rows.card) ζ ∧
        ∃ (a : rows → ℤ) (ξ : rows → ℝ),
          (∀ t, |ξ t| ≤ 2 * majorArcCoverConstant j.val rows.card P ((torus : ℝ) * cost) /
            ζ ^ majorArcCoverExponent j.val rows.card) ∧
          ∀ t, ((k t).val : ℝ) / (torus * scale) = (a t : ℝ) / d + ξ t / scale) ∧
      ∀ shift z : rows → ℤ,
        (∀ t, |(z t : ℝ) - shift t| ≤ blockJetScaleBound (Fintype.card α) degree
          (Fintype.card (B ⟨j, Sum.inr i⟩)) 1 * scale) →
        ‖(((scale : ℝ) ^ rows.card *
            (allocatedSupportedResidueJetPMF B U b hR hσ S q r hcell j i rows shift z).toReal : ℝ) : ℂ) -
          weightedCubeGridApproximation source scale (torus * scale) rows shift z F‖ ≤ ε := by
  let : NeZero scale := ⟨(allocatedPrincipalGridScale_pos_of_radius B U b hR j i).ne'⟩
  have hs (a : B ⟨j, Sum.inr i⟩) (v : Fin degree) : ScalarCubePrimitiveBudget (source a v) A P :=
    (allocatedLocalResidueSources_primitive B U b S j i q hq r hsize a v A).mono hP
  have hP1 : 1 ≤ P :=
    (hs (Classical.choice (inferInstance : Nonempty (B ⟨j, Sum.inr i⟩))) ⟨0, Nat.zero_lt_succ _⟩).one_le
  obtain ⟨hu, hl, hp⟩ := allocatedInactiveResidueSources_natural_scale B U b S j i q hq r hsize hR hgamma hsmall hlarge
  obtain ⟨F, hcard, hcap, hchar, herr⟩ := weightedCube_integer_density_approximation (K := scale)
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

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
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
local notation "cost" => (2 : ℝ) ^ (degree + 1)
local notation "scale" => allocatedPrincipalGridScale (G := G) B U b (R := R) j i
local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))
local notation "source" => allocatedLocalResidueSources B U b S j i q hq r hsize
local notation "torus" => blockTorusFactor (Fintype.card α) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 2
local notation "radius" => blockJetScaleBound (Fintype.card α) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 1

variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)

theorem exists_forecastInactive_fixed_spectrum
    [Nonempty (B ⟨j, Sum.inr i⟩)]
    (hgamma : gamma ≤ 1) (hsmall : height ≤ S.value ^ degree) (hlarge : 2 * denom ≤ height)
    (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) (P ε : ℝ)
    (hP : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ degree)
    (hB : uniformSpectrumBlockCount j.val rows.card (degree * rows.card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩)) :
    let : NeZero scale := ⟨(allocatedPrincipalGridScale_pos_of_radius B U b hR j i).ne'⟩
    let ζ := uniformBlockRetainedBias j.val rows.card (degree * rows.card) P
      ((torus : ℝ) * cost) (((torus : ℝ) * cost) ^ rows.card) ε
    ∃ F : Finset (rows → Fin (torus * scale)),
      (F.card : ℝ) ≤ uniformSpectrumSizeConstant j.val rows.card (degree * rows.card) P
        ((torus : ℝ) * cost) (((torus : ℝ) * cost) ^ rows.card) /
          ε ^ max (majorArcSpectrumExponent j.val rows.card) (majorArcLengthExponent j.val * (degree * rows.card)) ∧
      (∑ k, ‖∏ a, weightedCubeGridCoefficient (source a) (torus * scale) rows k‖) ≤
        uniformSpectrumAbsoluteCap j.val rows.card (degree * rows.card) P
          ((torus : ℝ) * cost) (((torus : ℝ) * cost) ^ rows.card) ∧
      (∀ k ∈ F, ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤
        uniformCharacterDenominatorBound j.val rows.card (degree * rows.card) P
          ((torus : ℝ) * cost) (((torus : ℝ) * cost) ^ rows.card) ζ ∧
        ∃ (a : rows → ℤ) (ξ : rows → ℝ),
          (∀ t, |ξ t| ≤ 2 * majorArcCoverConstant j.val rows.card P ((torus : ℝ) * cost) /
            ζ ^ majorArcCoverExponent j.val rows.card) ∧
          ∀ t, ((k t).val : ℝ) / (torus * scale) = (a t : ℝ) / d + ξ t / scale) ∧
      ∀ shift z : rows → ℤ,
        ‖(((scale : ℝ) ^ rows.card *
            (allocatedSupportedResidueJetPMF B U b hR hσ S q r hcell j i rows shift z).toReal : ℝ) : ℂ) -
          weightedCubePlateauApproximation source scale radius rows shift z F‖ ≤ ε := by
  let : NeZero scale := ⟨(allocatedPrincipalGridScale_pos_of_radius B U b hR j i).ne'⟩
  have hs (a : B ⟨j, Sum.inr i⟩) (v : Fin degree) : ScalarCubePrimitiveBudget (source a v) A P :=
    (allocatedLocalResidueSources_primitive B U b S j i q hq r hsize a v A).mono hP
  have hP1 : 1 ≤ P :=
    (hs (Classical.choice (inferInstance : Nonempty (B ⟨j, Sum.inr i⟩))) ⟨0, Nat.zero_lt_succ _⟩).one_le
  obtain ⟨hu, hl, hp⟩ := allocatedInactiveResidueSources_natural_scale B U b S j i q hq r hsize hR hgamma hsmall hlarge
  have hu2 a : (∏ v, ((source a v).length : ℝ)) ≤ 2 * scale :=
    (hu a).trans (by linarith only [show (0 : ℝ) ≤ scale from Nat.cast_nonneg _])
  obtain ⟨F, hcard, hcap, hchar, herr⟩ := weightedCube_integer_density_approximation (K := scale)
    source A hA hP1 (show (0 : ℝ) ≤ 2 by norm_num) (by positivity) (by positivity) hε hε1 hs
    hu2 hl degree hp rows hrows hB
  refine ⟨F, hcard, hcap, hchar, ?_⟩
  have hpoint (shift z : rows → ℤ) :
      ‖(((scale : ℝ) ^ rows.card *
          (allocatedSupportedResidueJetPMF B U b hR hσ S q r hcell j i rows shift z).toReal : ℝ) : ℂ) -
        weightedCubePlateauApproximation source scale radius rows shift z F‖ ≤ ε := by
    apply weightedCubePlateauApproximation_error source zero_le_one (allocatedPrincipalGridScale_pos_of_radius B U b hR j i)
      (fun a => by simpa only [one_mul] using hu a) rows hrows shift z _
      (allocatedInactiveResidueJetPMF_source B U b S j i q hq r hsize hR hσ hsmall hlarge hcell rows shift)
      F hε.le
    intro hz
    have hbuffer := blockJetScaleBound_buffer_le_double (Fintype.card α) degree
      (Fintype.card (B ⟨j, Sum.inr i⟩)) Fintype.card_pos
    have h := herr shift z (fun t => (hz t).trans
      (mul_le_mul_of_nonneg_right hbuffer (Nat.cast_nonneg scale)))
    rw [finiteImageMass_eq_toPMF,
      allocatedInactiveResidueJetPMF_source B U b S j i q hq r hsize hR hσ hsmall hlarge hcell rows shift] at h
    exact h
  exact hpoint

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedInactiveNaturalPlateau
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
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
local notation "cost" => (2 : ℝ) ^ (degree + 1)
local notation "scale" => allocatedPrincipalGridScale (G := G) B U b (R := R) j i
local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))
local notation "source" => allocatedLocalResidueSources B U b S j i q hq r hsize
local notation "torus" => blockTorusFactor (Fintype.card α) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 2
local notation "radius" => blockJetScaleBound (Fintype.card α) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 1

variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
local notation "constantLaw" => allocatedLayerIntegerPMFs B U b hR hσ S j i
  (principalCoefficientChoice (G := G) (layerSamplerDegree I n) (Sigma.mk j (Sum.inr i)) none)

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
noncomputable def allocatedInactiveNaturalPlateauApproximation
    (M : ℕ) [NeZero M] (rows : Finset (Finset α)) (z : rows → ℤ)
    (F : Finset (rows → Fin M)) : ℂ :=
  ∫ c, weightedCubePlateauApproximation source scale radius rows
    (fun t => booleanCoefficient (fun _ : Finset α => c) t) z F ∂(constantLaw).toMeasure

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
theorem allocatedInactiveNaturalPlateauApproximation_norm_le
    {M : ℕ} [NeZero M] (hM : M = torus * scale)
    (rows : Finset (Finset α)) (z : rows → ℤ) (F : Finset (rows → Fin M)) {C : ℝ}
    (hcap : (∑ k, ‖∏ a, weightedCubeGridCoefficient (source a) M rows k‖) ≤ C) :
    ‖allocatedInactiveNaturalPlateauApproximation B U b S j i q hq r hsize hR hσ M rows z F‖ ≤ C := by
  have hscale : ((scale : ℝ) / M) ^ rows.card ≤ 1 := by
    rw [hM, Nat.cast_mul]
    exact grid_scale_factor_le_one _ _ _ (blockTorusFactor_pos _ _ _ _) (allocatedPrincipalGridScale_pos_of_radius B U b hR j i)
  unfold allocatedInactiveNaturalPlateauApproximation
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
    (ae_of_all (constantLaw).toMeasure (fun c =>
      weightedCubePlateauApproximation_norm_le source radius rows _ z F hscale hcap))

theorem exists_allocated_inactive_natural_plateau_spectrum
    [Nonempty (B ⟨j, Sum.inr i⟩)]
    (hgamma : gamma ≤ 1) (hsmall : height ≤ S.value ^ degree) (hlarge : 2 * denom ≤ height)
    (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
    (hgrid : allocatedGridAxis (I := I) U b S.value ⟨j, Sum.inr i⟩)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) (P ε : ℝ)
    (hP : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ degree)
    (hB : uniformSpectrumBlockCount j.val rows.card (degree * rows.card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩)) :
    let : NeZero scale := ⟨(allocatedPrincipalGridScale_pos_of_radius B U b hR j i).ne'⟩
    let ζ := uniformBlockRetainedBias j.val rows.card (degree * rows.card) P
      ((torus : ℝ) * cost) (((torus : ℝ) * cost) ^ rows.card) ε
    ∃ F : Finset (rows → Fin (torus * scale)),
      (F.card : ℝ) ≤ uniformSpectrumSizeConstant j.val rows.card (degree * rows.card) P
        ((torus : ℝ) * cost) (((torus : ℝ) * cost) ^ rows.card) /
          ε ^ max (majorArcSpectrumExponent j.val rows.card) (majorArcLengthExponent j.val * (degree * rows.card)) ∧
      (∑ k, ‖∏ a, weightedCubeGridCoefficient (source a) (torus * scale) rows k‖) ≤
        uniformSpectrumAbsoluteCap j.val rows.card (degree * rows.card) P
          ((torus : ℝ) * cost) (((torus : ℝ) * cost) ^ rows.card) ∧
      (∀ k ∈ F, ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤
        uniformCharacterDenominatorBound j.val rows.card (degree * rows.card) P
          ((torus : ℝ) * cost) (((torus : ℝ) * cost) ^ rows.card) ζ ∧
        ∃ (a : rows → ℤ) (ξ : rows → ℝ),
          (∀ t, |ξ t| ≤ 2 * majorArcCoverConstant j.val rows.card P ((torus : ℝ) * cost) /
            ζ ^ majorArcCoverExponent j.val rows.card) ∧
          ∀ t, ((k t).val : ℝ) / (torus * scale) = (a t : ℝ) / d + ξ t / scale) ∧
      ∀ (x : G → IntegerScalarCubeBox α S.value) (z : rows → ℤ),
        ‖(((scale : ℝ) ^ rows.card *
            (allocatedSupportedPhysicalGridPMF B U b hR hσ S q r hcell j i rows x z).toReal : ℝ) : ℂ) -
          allocatedInactiveNaturalPlateauApproximation B U b S j i q hq r hsize hR hσ
            (torus * scale) rows z F‖ ≤ ε := by
  let : NeZero scale := ⟨(allocatedPrincipalGridScale_pos_of_radius B U b hR j i).ne'⟩
  have hs (a : B ⟨j, Sum.inr i⟩) (v : Fin degree) : ScalarCubePrimitiveBudget (source a v) A P :=
    (allocatedLocalResidueSources_primitive B U b S j i q hq r hsize a v A).mono hP
  have hP1 : 1 ≤ P :=
    (hs (Classical.choice (inferInstance : Nonempty (B ⟨j, Sum.inr i⟩))) ⟨0, Nat.zero_lt_succ _⟩).one_le
  obtain ⟨hu, hl, hp⟩ := allocatedInactiveResidueSources_natural_scale B U b S j i q hq r hsize hR hgamma hsmall hlarge
  have hu2 a : (∏ v, ((source a v).length : ℝ)) ≤ 2 * scale :=
    (hu a).trans (by linarith only [show (0 : ℝ) ≤ scale from Nat.cast_nonneg _])
  obtain ⟨F, hcard, hcap, hchar, herr⟩ := weightedCube_integer_density_approximation (K := scale)
    source A hA hP1 (show (0 : ℝ) ≤ 2 by norm_num) (by positivity) (by positivity) hε hε1 hs
    hu2 hl degree hp rows hrows hB
  refine ⟨F, hcard, hcap, hchar, ?_⟩
  have hpoint (shift z : rows → ℤ) :
      ‖(((scale : ℝ) ^ rows.card *
          (allocatedSupportedResidueJetPMF B U b hR hσ S q r hcell j i rows shift z).toReal : ℝ) : ℂ) -
        weightedCubePlateauApproximation source scale radius rows shift z F‖ ≤ ε := by
    apply weightedCubePlateauApproximation_error source zero_le_one (allocatedPrincipalGridScale_pos_of_radius B U b hR j i)
      (fun a => by simpa only [one_mul] using hu a) rows hrows shift z _
      (allocatedInactiveResidueJetPMF_source B U b S j i q hq r hsize hR hσ hsmall hlarge hcell rows shift)
      F hε.le
    intro hz
    have hbuffer := blockJetScaleBound_buffer_le_double (Fintype.card α) degree
      (Fintype.card (B ⟨j, Sum.inr i⟩)) Fintype.card_pos
    have h := herr shift z (fun t => (hz t).trans
      (mul_le_mul_of_nonneg_right hbuffer (Nat.cast_nonneg scale)))
    rw [finiteImageMass_eq_toPMF,
      allocatedInactiveResidueJetPMF_source B U b S j i q hq r hsize hR hσ hsmall hlarge hcell rows shift] at h
    exact h
  intro x z
  unfold allocatedSupportedPhysicalGridPMF allocatedInactiveNaturalPlateauApproximation
  rw [allocatedSupportedResidueJetPMF_constant_mixture B U b hR hσ S q r hcell j i hgrid rows x]
  apply pmf_bind_point_approximation_error (constantLaw) _ z _ (pow_nonneg (Nat.cast_nonneg scale) _)
  intro c
  exact hpoint _ z

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedInactiveNaturalSupport
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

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
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)

local notation "height" => basisAxisScale (b j) i
local notation "degree" => Fin.val j + 1
local notation "denom" => inactiveDenominator
  (principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i)))
local notation "source" => allocatedLocalResidueSources B U b S j i q hq r hsize
local notation "radius" => blockJetScaleBound (Fintype.card α) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 1
local notation "constantLaw" => allocatedLayerIntegerPMFs B U b hR hσ S j i
  (principalCoefficientChoice (G := G) (layerSamplerDegree I n) (Sigma.mk j (Sum.inr i)) none)

local notation "scale" => allocatedPrincipalGridScale (G := G) B U b (R := R) j i
local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))
local notation "constantRadius" => 2 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B j i) : ℝ) + 1)

include hq hsize in
theorem allocatedInactiveNaturalPoint_zero_off_window
    (hgamma : gamma ≤ 1) (hsmall : height ≤ S.value ^ degree) (hlarge : 2 * denom ≤ height)
    (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
    (hgrid : allocatedGridAxis (I := I) U b S.value ⟨j, Sum.inr i⟩)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ degree)
    (x : G → IntegerScalarCubeBox α S.value) (z : rows → ℤ)
    (hz : ¬∀ t, |(z t : ℝ)| ≤ (radius + constantRadius) * scale) :
    allocatedSupportedPhysicalGridPMF B U b hR hσ S q r hcell j i rows x z = 0 := by
  unfold allocatedSupportedPhysicalGridPMF
  rw [allocatedSupportedResidueJetPMF_constant_mixture B U b hR hσ S q r hcell j i hgrid rows x]
  apply pmf_bind_zero_of_support
  intro c hc
  apply weightedCubePMF_zero_off_scaled_support source zero_le_one
    (fun a => by simpa only [one_mul] using
      (allocatedInactiveResidueSources_natural_scale B U b S j i q hq r hsize hR hgamma hsmall hlarge).1 a)
    rows hrows (fun t => booleanCoefficient (fun _ : Finset α => c) t) z _
    (allocatedInactiveResidueJetPMF_source B U b S j i q hq r hsize hR hσ hsmall hlarge hcell rows _)
  intro hrelative
  apply hz
  apply real_coordinate_support_add z _ hrelative
  intro t
  rw [booleanCoefficient_const]
  split_ifs
  · exact (div_le_iff₀ (Nat.cast_pos.mpr (allocatedPrincipalGridScale_pos_of_radius B U b hR j i))).mp
      (allocatedConstantLaw_natural_bound B U b hR hσ S j i c hc)
  · simp only [Int.cast_zero, abs_zero]
    positivity

include hq hsize in
theorem allocatedInactiveNaturalSites_bound
    (hgamma : gamma ≤ 1) (hsmall : height ≤ S.value ^ degree) (hlarge : 2 * denom ≤ height)
    (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
    (hgrid : allocatedGridAxis (I := I) U b S.value ⟨j, Sum.inr i⟩)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ degree)
    (x : G → IntegerScalarCubeBox α S.value) (y : Finset α → ℤ)
    (hy : ∀ t ∉ rows, booleanCoefficient y t = 0)
    (hmass : allocatedSupportedPhysicalGridPMF B U b hR hσ S q r hcell j i rows x
      (fun t => booleanCoefficient y t) ≠ 0) :
    ∀ u, |(y u : ℝ) / scale| ≤ rows.card * (radius + constantRadius) := by
  have hcoeff : ∀ t : rows, |((booleanCoefficient y t : ℤ) : ℝ)| ≤ (radius + constantRadius) * scale := by
    by_contra hn
    exact hmass (allocatedInactiveNaturalPoint_zero_off_window B U b S j i q hq r hsize hR hσ
      hgamma hsmall hlarge hcell hgrid rows hrows x _ hn)
  intro u
  exact integer_boolean_sites_bound y rows hy
    (add_nonneg (blockJetScaleBound_nonneg _ _ _ zero_le_one) (by positivity))
    (Nat.cast_pos.mpr (allocatedPrincipalGridScale_pos_of_radius B U b hR j i)) (fun t ht => hcoeff ⟨t, ht⟩) u

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedInactiveNaturalCases
noncomputable section
namespace OAI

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
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (j : Fin m) (i : Fin (n j)) (q : ℕ) (hq : 0 < q)
variable (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hsize : ∀ (a : B ⟨j, Sum.inr i⟩) (v : Fin (j.val + 1)),
  (Fintype.card α + 1) * q ≤ allocatedPrincipalSides B U b S ⟨⟨j, Sum.inr i⟩, a, v⟩)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)

local notation "height" => basisAxisScale (b j) i
local notation "degree" => Fin.val j + 1
local notation "denom" => inactiveDenominator
  (principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i)))
local notation "cost" => (2 : ℝ) ^ (degree + 1)
local notation "scale" => allocatedPrincipalGridScale (G := G) B U b (R := R) j i
local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))
local notation "constantRadius" => 2 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B j i) : ℝ) + 1)
local notation "source" => allocatedLocalResidueSources B U b S j i q hq r hsize
local notation "torus" => blockTorusFactor (Fintype.card α) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 2
local notation "radius" => blockJetScaleBound (Fintype.card α) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 1
local notation "constantLaw" => allocatedLayerIntegerPMFs B U b hR hσ S j i
  (principalCoefficientChoice (G := G) (layerSamplerDegree I n) (Sigma.mk j (Sum.inr i)) none)

variable (rows : Finset (Finset α)) (P ε : ℝ)

local notation "bias" => uniformBlockRetainedBias (Fin.val j) (Finset.card rows) (degree * Finset.card rows) P
  ((torus : ℝ) * cost) (((torus : ℝ) * cost) ^ Finset.card rows) ε
local notation "sizeBound" => uniformSpectrumSizeConstant (Fin.val j) (Finset.card rows) (degree * Finset.card rows) P
  ((torus : ℝ) * cost) (((torus : ℝ) * cost) ^ Finset.card rows) /
  ε ^ max (majorArcSpectrumExponent (Fin.val j) (Finset.card rows)) (majorArcLengthExponent (Fin.val j) * (degree * Finset.card rows))
local notation "cap" => uniformSpectrumAbsoluteCap (Fin.val j) (Finset.card rows) (degree * Finset.card rows) P
  ((torus : ℝ) * cost) (((torus : ℝ) * cost) ^ Finset.card rows)
local notation "periodBound" => uniformCharacterDenominatorBound (Fin.val j) (Finset.card rows) (degree * Finset.card rows) P
  ((torus : ℝ) * cost) (((torus : ℝ) * cost) ^ Finset.card rows) bias
local notation "frequencyBound" => 2 * majorArcCoverConstant (Fin.val j) (Finset.card rows) P ((torus : ℝ) * cost) /
  bias ^ majorArcCoverExponent (Fin.val j) (Finset.card rows)
local notation "freq" => Real.toNNReal frequencyBound
local notation "supportRadius" => (Finset.card rows : ℝ) * (radius + constantRadius)

include hq hsize in
theorem exists_allocated_inactive_natural_site_expansion
    [Nonempty (B ⟨j, Sum.inr i⟩)]
    (hgamma : gamma ≤ 1) (hsmall : height ≤ S.value ^ degree) (hlarge : 2 * denom ≤ height)
    (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
    (hgrid : allocatedGridAxis (I := I) U b S.value ⟨j, Sum.inr i⟩)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    (hP : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hrows : ∀ t ∈ rows, t.card ≤ degree)
    (hB : uniformSpectrumBlockCount j.val rows.card (degree * rows.card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    {δ Q : ℝ} (hδ : 0 < δ) (hQ : 0 ≤ Q)
    (hHQ : supportRadius + 1 / 4 ≤ Real.exp Q) (hδQ : (δ / (cap + 1))⁻¹ ≤ Real.exp Q)
    (hLQ : ((CircleFourier.characterLipConstant * (rows.card * freq) + 4) *
      (2 : ℝ≥0) ^ Fintype.card α : ℝ≥0) ≤ Real.exp Q) :
    ∃ e : ScalarSiteExpansion.{uα,uα} (Finset α),
      e.Bounds
        (sizeBound * Real.exp (Fintype.card (Finset α) * (4 * Q + 8)))
        periodBound
        (cap * Real.exp (Fintype.card (Finset α) * (4 * Q + 8) + Q))
        (⟨Real.exp (1 + 6 * Q + 12), Real.exp_nonneg _⟩ + 4) (supportRadius + 1 / 4) ∧
      ∀ (x : G → IntegerScalarCubeBox α S.value) (y : Finset α → ℤ),
        (∀ t ∉ rows, booleanCoefficient y t = 0) →
        ‖(((scale : ℝ) ^ rows.card *
          (allocatedSupportedPhysicalGridPMF B U b hR hσ S q r hcell j i rows x
            (fun t => booleanCoefficient y t)).toReal : ℝ) : ℂ) - e.integerEval scale y‖ ≤ ε + δ := by
  let : NeZero scale := ⟨(allocatedPrincipalGridScale_pos_of_radius B U b hR j i).ne'⟩
  obtain ⟨F, hcard, hcap, hchar, hpoint⟩ := exists_allocated_inactive_natural_plateau_spectrum
    B U b S j i q hq r hsize hR hσ hgamma hsmall hlarge hcell hgrid A hA P ε hP hε hε1 rows hrows hB
  have hmodes : ∀ k : rows → Fin (torus * scale), ∃ (d : ℕ) (a : rows → ℤ) (ω : rows → ℝ),
      0 < d ∧ (k ∈ F → (d : ℝ) ≤ periodBound ∧ (∀ t, |ω t| ≤ frequencyBound) ∧
        ∀ t, ((k t).val : ℝ) / (torus * scale) = (a t : ℝ) / d + ω t / scale) := by
    intro k
    by_cases hk : k ∈ F
    · obtain ⟨d, hd, hdb, a, ω, hω, he⟩ := hchar k hk
      exact ⟨d, a, ω, hd, fun _ => ⟨hdb, hω, he⟩⟩
    · exact ⟨1, fun _ => 0, fun _ => 0, zero_lt_one, fun h => False.elim (hk h)⟩
  choose D a ω hD hmodes using hmodes
  let : ∀ k, NeZero (D k) := fun k => ⟨(hD k).ne'⟩
  have hscale : ((scale : ℝ) / (torus * scale)) ^ rows.card ≤ 1 :=
    grid_scale_factor_le_one _ _ _ (blockTorusFactor_pos _ _ _ _) (allocatedPrincipalGridScale_pos_of_radius B U b hR j i)
  have hsupport : 0 ≤ supportRadius := mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (blockJetScaleBound_nonneg _ _ _ zero_le_one) (by positivity))
  obtain ⟨N, _, hNcard, β, f, hβ, hf, hLf, he⟩ := exists_weightedCube_plateau_site_approximation source
    constantLaw (allocatedPrincipalGridScale_pos_of_radius B U b hR j i) radius rows F D a ω
    (fun k hk => by simpa only [Nat.cast_mul] using (hmodes k hk).2.2)
    (fun c t => booleanCoefficient (fun _ : Finset α => c) t)
    (by simpa only [Nat.cast_mul] using hscale) hcap freq
    (fun k hk t => ((hmodes k hk).2.1 t).trans (Real.le_coe_toNNReal _))
    (show 0 < supportRadius + 1 / 4 by linarith only [hsupport]) hδ hQ hHQ hδQ hLQ
  let e : ScalarSiteExpansion.{uα,uα} (Finset α) :=
    { Term := PlateauSiteIndex α F N
      period := fun k => D k.1
      coefficient := β
      factor := fun k u v z => scalarSupportPlateau supportRadius z * f k u v z }
  refine ⟨e, ⟨?_, ?_, ?_, hβ, ?_, ?_, ?_⟩, ?_⟩
  · exact hNcard.trans (mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _))
  · exact fun k => hD k.1
  · exact fun k => (hmodes k.1 k.1.property).1
  · intro k u v z
    change ‖scalarSupportPlateau supportRadius z * f k u v z‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_mul (scalarSupportPlateau_norm _ _) (hf k u v z)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · intro k u v
    exact scalarSupportPlateau_mul_lipschitz supportRadius (f k u v) (hLf k u v) (hf k u v)
  · intro k u v z hz
    change scalarSupportPlateau supportRadius z * f k u v z = 0
    rw [scalarSupportPlateau_zero hz, zero_mul]
  · intro x y hy
    let target : ℂ := (((scale : ℝ) ^ rows.card *
      (allocatedSupportedPhysicalGridPMF B U b hR hσ S q r hcell j i rows x
        (fun t => booleanCoefficient y t)).toReal : ℝ) : ℂ)
    have hkeep : target ≠ 0 → ∀ u, scalarSupportPlateau supportRadius ((y u : ℝ) / scale) = 1 := by
      intro htarget u
      have hmass : allocatedSupportedPhysicalGridPMF B U b hR hσ S q r hcell j i rows x
          (fun t => booleanCoefficient y t) ≠ 0 := by
        intro hz
        apply htarget
        simp only [target, hz, ENNReal.toReal_zero, mul_zero, Complex.ofReal_zero]
      exact scalarSupportPlateau_one hsupport
        (allocatedInactiveNaturalSites_bound B U b S j i q hq r hsize hR hσ
          hgamma hsmall hlarge hcell hgrid rows hrows x y hy hmass u)
    apply finite_site_cutoff_error target β
      (fun k u => f k u (y u : ZMod (D k.1)) ((y u : ℝ) / scale))
      (fun u => scalarSupportPlateau supportRadius ((y u : ℝ) / scale))
      (show 0 ≤ ε + δ by positivity) (fun u => scalarSupportPlateau_norm _ _) hkeep
    intro hcut
    have hsite := he y (fun u => (scalarSupportPlateau_support _ _ (hcut u)).le)
    have hp := hpoint x (fun t => booleanCoefficient y t)
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hp hsite)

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
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (j : Fin m) (i : Fin (n j)) (q : ℕ) (hq : 0 < q)
variable (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)

local notation "height" => basisAxisScale (b j) i
local notation "degree" => Fin.val j + 1
local notation "denom" => inactiveDenominator
  (principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i)))
local notation "cost" => (2 : ℝ) ^ (degree + 1)
local notation "scale" => allocatedPrincipalGridScale (G := G) B U b (R := R) j i
local notation "constantRadius" => 2 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B j i) : ℝ) + 1)
local notation "torus" => blockTorusFactor (Fintype.card α) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 2
local notation "radius" => blockJetScaleBound (Fintype.card α) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 1
local notation "constantLaw" => allocatedLayerIntegerPMFs B U b hR hσ S j i
  (principalCoefficientChoice (G := G) (layerSamplerDegree I n) (Sigma.mk j (Sum.inr i)) none)

variable (rows : Finset (Finset α)) (P ε : ℝ)

local notation "bias" => uniformBlockRetainedBias (Fin.val j) (Finset.card rows) (degree * Finset.card rows) P
  ((torus : ℝ) * cost) (((torus : ℝ) * cost) ^ Finset.card rows) ε
local notation "sizeBound" => uniformSpectrumSizeConstant (Fin.val j) (Finset.card rows) (degree * Finset.card rows) P
  ((torus : ℝ) * cost) (((torus : ℝ) * cost) ^ Finset.card rows) /
  ε ^ max (majorArcSpectrumExponent (Fin.val j) (Finset.card rows)) (majorArcLengthExponent (Fin.val j) * (degree * Finset.card rows))
local notation "cap" => uniformSpectrumAbsoluteCap (Fin.val j) (Finset.card rows) (degree * Finset.card rows) P
  ((torus : ℝ) * cost) (((torus : ℝ) * cost) ^ Finset.card rows)
local notation "periodBound" => uniformCharacterDenominatorBound (Fin.val j) (Finset.card rows) (degree * Finset.card rows) P
  ((torus : ℝ) * cost) (((torus : ℝ) * cost) ^ Finset.card rows) bias
local notation "frequencyBound" => 2 * majorArcCoverConstant (Fin.val j) (Finset.card rows) P ((torus : ℝ) * cost) /
  bias ^ majorArcCoverExponent (Fin.val j) (Finset.card rows)
local notation "freq" => Real.toNNReal frequencyBound
local notation "supportRadius" => (Finset.card rows : ℝ) * (radius + constantRadius)

local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))
local notation "smallHeight" => (4 * (2 * ((Fintype.card α + 1) * q)) ^ degree : ℕ)
local notation "Slots" => BoundedCoefficientExponent (LayerSamplerVariables G I n B) degree
local notation "shortRadius" => (Finset.card rows : ℝ) * ((Fintype.card Slots : ℝ) *
  ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ degree) *
    (8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B j i) : ℝ) + 1)))
local notation "commonRadius" => max supportRadius shortRadius + 1 / 4

include hq in
theorem allocatedInactiveNaturalGrid_normalized_norm_le
    [Nonempty (B ⟨j, Sum.inr i⟩)]
    (hsize : (Fintype.card α + 1) * q ≤ S.value) (hgamma : gamma ≤ 1)
    (hsmall : height ≤ S.value ^ degree)
    (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
    (hgrid : allocatedGridAxis (I := I) U b S.value ⟨j, Sum.inr i⟩)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    (hP : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P)
    (hrows : ∀ t ∈ rows, t.card ≤ degree)
    (hB : uniformSpectrumBlockCount j.val rows.card (degree * rows.card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    (x : G → IntegerScalarCubeBox α S.value) (z : rows → ℤ) :
    ‖(((scale : ℝ) ^ rows.card *
      (allocatedSupportedPhysicalGridPMF B U b hR hσ S q r hcell j i rows x z).toReal : ℝ) : ℂ)‖ ≤
      max (cap + 1) ((smallHeight : ℝ) ^ rows.card) := by
  let : NeZero scale := ⟨(allocatedPrincipalGridScale_pos_of_radius B U b hR j i).ne'⟩
  rcases allocatedGridSide_natural_normalizable_or_bounded B U b hR S q j i hq hsize hgamma with hl | hs
  · obtain ⟨F, _, hcap, _, he⟩ := exists_allocated_inactive_natural_plateau_spectrum B U b S j i q hq r hl.2
      hR hσ hgamma hsmall hl.1 hcell hgrid A hA P 1 hP zero_lt_one le_rfl rows hrows hB
    have hb := allocatedInactiveNaturalPlateauApproximation_norm_le B U b S j i q hq r hl.2
      hR hσ (M := torus * scale) rfl rows z F hcap
    have ht := norm_sub_le_norm_sub_add_norm_sub
      ((((scale : ℝ) ^ rows.card *
        (allocatedSupportedPhysicalGridPMF B U b hR hσ S q r hcell j i rows x z).toReal : ℝ) : ℂ))
      (allocatedInactiveNaturalPlateauApproximation B U b S j i q hq r hl.2 hR hσ (torus * scale) rows z F) 0
    simp only [sub_zero] at ht
    exact ((ht.trans (add_le_add (he x z) hb)).trans_eq (add_comm 1 cap)).trans (le_max_left _ _)
  · have hp : (allocatedSupportedPhysicalGridPMF B U b hR hσ S q r hcell j i rows x z).toReal ≤ 1 := by
      exact (ENNReal.toReal_mono (by simp) (PMF.coe_le_one _ _)).trans_eq ENNReal.toReal_one
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) ENNReal.toReal_nonneg)]
    exact ((mul_le_of_le_one_right (pow_nonneg (Nat.cast_nonneg _) _) hp).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hs) _)).trans (le_max_right _ _)

include hq in
theorem exists_allocated_inactive_natural_site_expansion_all_cases
    [Nonempty (B ⟨j, Sum.inr i⟩)]
    (hsize : (Fintype.card α + 1) * q ≤ S.value) (hgamma : gamma ≤ 1)
    (hsmall : height ≤ S.value ^ degree)
    (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
    (hgrid : allocatedGridAxis (I := I) U b S.value ⟨j, Sum.inr i⟩)
    (hσ1 : σ j ≤ 1) (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    (hP : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hrows : ∀ t ∈ rows, t.card ≤ degree)
    (hB : uniformSpectrumBlockCount j.val rows.card (degree * rows.card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    {δ Q : ℝ} (hδ : 0 < δ) (hQ : 0 ≤ Q)
    (hHQ : commonRadius ≤ Real.exp Q) (hδQ : (δ / (cap + 1))⁻¹ ≤ Real.exp Q)
    (hLQ : ((CircleFourier.characterLipConstant * (rows.card * freq) + 4) *
      (2 : ℝ≥0) ^ Fintype.card α : ℝ≥0) ≤ Real.exp Q)
    (hshortCap : (smallHeight : ℝ) ^ rows.card ≤ Real.exp Q)
    (hshortLip : ((rows.card * (2 * (smallHeight : ℝ≥0) ^ 2) * (smallHeight : ℝ≥0) ^ rows.card) *
      (2 : ℝ≥0) ^ Fintype.card α : ℝ≥0) ≤ Real.exp Q)
    (hshortError : δ⁻¹ ≤ Real.exp Q) :
    ∃ e : ScalarSiteExpansion.{uα,uα} (Finset α),
      e.Bounds
        (max (sizeBound * Real.exp (Fintype.card (Finset α) * (4 * Q + 8)))
          (Real.exp (Fintype.card (Finset α) * (4 * Q + 8))))
        (max periodBound 1)
        (max (cap * Real.exp (Fintype.card (Finset α) * (4 * Q + 8) + Q))
          (Real.exp (Fintype.card (Finset α) * (4 * Q + 8) + Q)))
        (⟨Real.exp (1 + 6 * Q + 12), Real.exp_nonneg _⟩ + 4) commonRadius ∧
      ∀ (x : G → IntegerScalarCubeBox α S.value) (y : Finset α → ℤ),
        (∀ t ∉ rows, booleanCoefficient y t = 0) →
        ‖(((scale : ℝ) ^ rows.card *
          (allocatedSupportedPhysicalGridPMF B U b hR hσ S q r hcell j i rows x
            (fun t => booleanCoefficient y t)).toReal : ℝ) : ℂ) - e.integerEval scale y‖ ≤ ε + δ := by
  rcases allocatedGridSide_natural_normalizable_or_bounded B U b hR S q j i hq hsize hgamma with hl | hs
  · obtain ⟨e, he, herr⟩ := exists_allocated_inactive_natural_site_expansion B U b S j i q hq r hl.2
      hR hσ rows P ε hgamma hsmall hl.1 hcell hgrid A hA hP hε hε1 hrows hB hδ hQ
      ((add_le_add (le_max_left supportRadius shortRadius) (le_refl (1 / 4 : ℝ))).trans hHQ) hδQ hLQ
    exact ⟨e, he.mono (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) le_rfl
      (add_le_add (le_max_left _ _) (le_refl (1 / 4 : ℝ))), herr⟩
  · obtain ⟨e, he, herr⟩ := exists_allocated_natural_bounded_grid_site_expansion B U b hR hσ S q r hcell j i
      hσ1 hgrid rows hs hδ hQ
      ((add_le_add (le_max_right supportRadius shortRadius) (le_refl (1 / 4 : ℝ))).trans hHQ)
      hshortCap hshortLip hshortError
    refine ⟨e, he.mono (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) le_rfl
      (add_le_add (le_max_right _ _) (le_refl (1 / 4 : ℝ))), ?_⟩
    intro x y hy
    exact (herr x y hy).trans (le_add_of_nonneg_left hε.le)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ForecastInactiveFixedPath
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical Matrix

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

local notation "conditioned" => FiniteProbabilityWeights.condition
  (principalTupleWeights B (layerSamplerDegree I n)
    (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S))
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)) hcell

theorem forecastInactiveFixedPath_law (j : Fin m) (i : Fin (n j))
    (hsmall : basisAxisScale (basis j) i ≤ S.value ^ (j.val + 1))
    (c : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
    (hc : ∀ d, c d ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S j i d).support)
    (x : G → IntegerScalarCubeBox α S.value) (rows : Finset (Finset α)) :
    (conditioned).toPMF.map (fun y =>
      boundedCoefficientJetMatrix (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y)
        (allocatedPhysicalCubeDirections B U basis S x y) (j.val + 1)
        (fun t : rows => (t : Finset α)) *ᵥ c) =
      allocatedSupportedResidueJetPMF B U basis hR hσ S q r hcell j i rows
        (fun t => booleanCoefficient (fun _ : Finset α => c (constantCoefficientSlot _ _)) t) := by
  have hdet := (allocatedLayerInteger_inactive_structure B U basis hR hσ S j i hsmall c hc).2
  let pc (b : B ⟨j, Sum.inr i⟩) :=
    c (principalCoefficientSlot (G := G) (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ b)
  have hprincipal (b : B ⟨j, Sum.inr i⟩) :
      allocatedLayerIntegerPMFs B U basis hR hσ S j i
        (principalCoefficientSlot (G := G) (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ b) =
        PMF.pure (pc b) := by
    rw [allocatedInactivePrincipalPMF B U basis S j i hR hσ hsmall]
    congr 1
    exact (hdet _ ((mem_principalCoefficientSlots _ _ _).mpr ⟨b, rfl⟩)).symm
  have hcoeff : (dependentProductPMF (fun b : B ⟨j, Sum.inr i⟩ =>
      allocatedLayerIntegerPMFs B U basis hR hσ S j i
        (principalCoefficientSlot (G := G) (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ b))) =
      PMF.pure pc := by
    ext a
    rw [dependentProductPMF_apply]
    simp_rw [hprincipal]
    by_cases ha : a = pc
    · subst a
      simp
    · obtain ⟨b, hb⟩ : ∃ b, a b ≠ pc b := by
        by_contra hn
        apply ha
        funext b
        exact not_not.mp (fun h => hn ⟨b, h⟩)
      rw [PMF.pure_apply_of_ne _ _ ha]
      exact Finset.prod_eq_zero (Finset.mem_univ b) (PMF.pure_apply_of_ne _ _ hb)
  have hmoderate : basisAxisScale (basis j) i ≤ S.value ^ (layerTailDegree m + 1) :=
    hsmall.trans (Nat.pow_le_pow_right S.positive
      ((layerDegree_le_tailDegree j).trans (Nat.le_succ _)))
  unfold allocatedSupportedResidueJetPMF
  rw [hcoeff, PMF.pure_bind]
  apply congrArg (fun f => (conditioned).toPMF.map f)
  funext y t
  simpa only [Pi.add_apply, Finset.sum_apply, pc] using
    allocatedPhysicalGridJet_blocks B U basis hR hσ S j i hmoderate c hc x y
      (fun t : rows => (t : Finset α)) t

theorem forecastInactiveFixedPath_joint_law
    {A : Type*} [Fintype A] (selected : A → Σ j : Fin m, Fin (n j))
    (hselected : Function.Injective selected)
    (hsmall : ∀ a, basisAxisScale (basis (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (c : ∀ a, BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      ((selected a).1.val + 1) → ℤ)
    (hc : ∀ a d, c a d ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S
      (selected a).1 (selected a).2 d).support)
    (x : G → IntegerScalarCubeBox α S.value) (rows : A → Finset (Finset α)) :
    (conditioned).toPMF.map (fun y a =>
      boundedCoefficientJetMatrix (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y)
        (allocatedPhysicalCubeDirections B U basis S x y) ((selected a).1.val + 1)
        (fun t : rows a => (t : Finset α)) *ᵥ c a) =
      dependentProductPMF (fun a =>
        allocatedSupportedResidueJetPMF B U basis hR hσ S q r hcell
          (selected a).1 (selected a).2 (rows a)
          (fun t => booleanCoefficient (fun _ : Finset α => c a (constantCoefficientSlot _ _)) t)) := by
  let e (a : A) : LayerSamplerAxis I n := ⟨(selected a).1, Sum.inr (selected a).2⟩
  have he : Function.Injective e := by
    have hi : Function.Injective (fun z : (Σ j : Fin m, Fin (n j)) =>
        (⟨z.1, Sum.inr z.2⟩ : LayerSamplerAxis I n)) := by
      rintro ⟨j, i⟩ ⟨k, l⟩ h
      have hj : j = k := congrArg Sigma.fst h
      subst k
      have hsum : (Sum.inr i : I j ⊕ Fin (n j)) = Sum.inr l :=
        eq_of_heq (Sigma.mk.inj_iff.mp h).2
      have hl : i = l := Sum.inr.inj hsum
      subst l
      rfl
    exact hi.comp hselected
  let out (a : A) (y : PrincipalIntegerTuples B (layerSamplerDegree I n) α
      (allocatedPrincipalSides B U basis S)) : rows a → ℤ :=
    boundedCoefficientJetMatrix (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y)
      (allocatedPhysicalCubeDirections B U basis S x y) ((selected a).1.val + 1)
      (fun t : rows a => (t : Finset α)) *ᵥ c a
  let k (a : A) (y : ∀ b : B (e a), ∀ v : Fin (layerSamplerDegree I n (e a)),
      IntegerScalarCubeBox α (allocatedPrincipalSides B U basis S ⟨e a, b, v⟩)) : PMF (rows a → ℤ) :=
    PMF.pure (fun t => booleanCoefficient (fun _ : Finset α => c a (constantCoefficientSlot _ _)) t +
      ∑ b, c a (principalCoefficientSlot (G := G) (layerSamplerDegree I n) (e a) b) *
        integerBooleanBlockJet (fun v i => (y b v i : ℤ)) t)
  have hpoint (a : A) (y : PrincipalIntegerTuples B (layerSamplerDegree I n) α
      (allocatedPrincipalSides B U basis S)) :
      k a (fun b v => y ⟨e a, b, v⟩) = PMF.pure (out a y) := by
    apply congrArg PMF.pure
    funext t
    have hmoderate := (hsmall a).trans (Nat.pow_le_pow_right S.positive
      ((layerDegree_le_tailDegree (selected a).1).trans (Nat.le_succ _)))
    exact (allocatedPhysicalGridJet_blocks B U basis hR hσ S (selected a).1 (selected a).2
      hmoderate (c a) (hc a) x y (fun t : rows a => (t : Finset α)) t).symm
  have hpure (z : ∀ a, rows a → ℤ) :
      dependentProductPMF (fun a => PMF.pure (z a)) = PMF.pure z := by
    ext z'
    rw [dependentProductPMF_apply]
    by_cases hz : z' = z
    · subst z'
      simp
    · obtain ⟨a, ha⟩ : ∃ a, z' a ≠ z a := by
        by_contra hn
        apply hz
        funext a
        exact not_not.mp (fun h => hn ⟨a, h⟩)
      rw [PMF.pure_apply_of_ne _ _ hz]
      exact Finset.prod_eq_zero (Finset.mem_univ a) (PMF.pure_apply_of_ne _ _ ha)
  have hj := principalSupportedResidue_selected_kernels B (layerSamplerDegree I n)
    (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)
    q r hcell e he k
  simp_rw [hpoint, hpure] at hj
  change (conditioned).toPMF.map (fun y a => out a y) =
    dependentProductPMF (fun a => (conditioned).toPMF.map (out a)) at hj
  refine hj.trans ?_
  apply congrArg dependentProductPMF
  funext a
  exact forecastInactiveFixedPath_law B U basis hR hσ S q r hcell
    (selected a).1 (selected a).2 (hsmall a) (c a) (hc a) x (rows a)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ForecastInactiveSlicedFixedPath
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical Matrix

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
variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (lower : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ)
variable (hH : ∀ t, 0 < H t)
variable (hsubset : ∀ t, integerProgressionSupport (lower t) (step t : ℤ) (H t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  H hH).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = r)))

local notation "conditioned" => containedSupportedProgressionLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) H step lower
  (allocatedPrincipalSides_pos B U basis S) hH hsubset q r hcell

theorem forecastInactiveSlicedFixedPath_law (j : Fin m) (i : Fin (n j))
    (hsmall : basisAxisScale (basis j) i ≤ S.value ^ (j.val + 1))
    (c : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
    (hc : ∀ d, c d ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S j i d).support)
    (x : G → IntegerScalarCubeBox α S.value) (rows : Finset (Finset α)) :
    (conditioned).toPMF.map (fun y =>
      boundedCoefficientJetMatrix (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y)
        (allocatedPhysicalCubeDirections B U basis S x y) (j.val + 1)
        (fun t : rows => (t : Finset α)) *ᵥ c) =
      allocatedSupportedSlicedResidueJetPMF B U basis hR hσ S q r H step lower hH hsubset hcell j i rows
        (fun t => booleanCoefficient (fun _ : Finset α => c (constantCoefficientSlot _ _)) t) := by
  have hdet := (allocatedLayerInteger_inactive_structure B U basis hR hσ S j i hsmall c hc).2
  let pc (b : B ⟨j, Sum.inr i⟩) :=
    c (principalCoefficientSlot (G := G) (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ b)
  have hprincipal (b : B ⟨j, Sum.inr i⟩) :
      allocatedLayerIntegerPMFs B U basis hR hσ S j i
        (principalCoefficientSlot (G := G) (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ b) =
        PMF.pure (pc b) := by
    rw [allocatedInactivePrincipalPMF B U basis S j i hR hσ hsmall]
    congr 1
    exact (hdet _ ((mem_principalCoefficientSlots _ _ _).mpr ⟨b, rfl⟩)).symm
  have hcoeff : (dependentProductPMF (fun b : B ⟨j, Sum.inr i⟩ =>
      allocatedLayerIntegerPMFs B U basis hR hσ S j i
        (principalCoefficientSlot (G := G) (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ b))) =
      PMF.pure pc := by
    ext a
    rw [dependentProductPMF_apply]
    simp_rw [hprincipal]
    by_cases ha : a = pc
    · subst a
      simp
    · obtain ⟨b, hb⟩ : ∃ b, a b ≠ pc b := by
        by_contra hn
        apply ha
        funext b
        exact not_not.mp (fun h => hn ⟨b, h⟩)
      rw [PMF.pure_apply_of_ne _ _ ha]
      exact Finset.prod_eq_zero (Finset.mem_univ b) (PMF.pure_apply_of_ne _ _ hb)
  have hmoderate : basisAxisScale (basis j) i ≤ S.value ^ (layerTailDegree m + 1) :=
    hsmall.trans (Nat.pow_le_pow_right S.positive
      ((layerDegree_le_tailDegree j).trans (Nat.le_succ _)))
  unfold allocatedSupportedSlicedResidueJetPMF
  rw [hcoeff, PMF.pure_bind]
  apply congrArg (fun f => (conditioned).toPMF.map f)
  funext y t
  simpa only [Pi.add_apply, Finset.sum_apply, pc] using
    allocatedPhysicalGridJet_blocks B U basis hR hσ S j i hmoderate c hc x y
      (fun t : rows => (t : Finset α)) t

theorem forecastInactiveSlicedFixedPath_joint_law
    {A : Type*} [Fintype A] (selected : A → Σ j : Fin m, Fin (n j))
    (hselected : Function.Injective selected)
    (hsmall : ∀ a, basisAxisScale (basis (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (c : ∀ a, BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      ((selected a).1.val + 1) → ℤ)
    (hc : ∀ a d, c a d ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S
      (selected a).1 (selected a).2 d).support)
    (x : G → IntegerScalarCubeBox α S.value) (rows : A → Finset (Finset α)) :
    (conditioned).toPMF.map (fun y a =>
      boundedCoefficientJetMatrix (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y)
        (allocatedPhysicalCubeDirections B U basis S x y) ((selected a).1.val + 1)
        (fun t : rows a => (t : Finset α)) *ᵥ c a) =
      dependentProductPMF (fun a =>
        allocatedSupportedSlicedResidueJetPMF B U basis hR hσ S q r H step lower hH hsubset hcell
          (selected a).1 (selected a).2 (rows a)
          (fun t => booleanCoefficient (fun _ : Finset α => c a (constantCoefficientSlot _ _)) t)) := by
  let e (a : A) : LayerSamplerAxis I n := ⟨(selected a).1, Sum.inr (selected a).2⟩
  have he : Function.Injective e := by
    have hi : Function.Injective (fun z : (Σ j : Fin m, Fin (n j)) =>
        (⟨z.1, Sum.inr z.2⟩ : LayerSamplerAxis I n)) := by
      rintro ⟨j, i⟩ ⟨k, l⟩ h
      have hj : j = k := congrArg Sigma.fst h
      subst k
      have hsum : (Sum.inr i : I j ⊕ Fin (n j)) = Sum.inr l :=
        eq_of_heq (Sigma.mk.inj_iff.mp h).2
      have hl : i = l := Sum.inr.inj hsum
      subst l
      rfl
    exact hi.comp hselected
  let out (a : A) (y : PrincipalIntegerTuples B (layerSamplerDegree I n) α
      (allocatedPrincipalSides B U basis S)) : rows a → ℤ :=
    boundedCoefficientJetMatrix (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y)
      (allocatedPhysicalCubeDirections B U basis S x y) ((selected a).1.val + 1)
      (fun t : rows a => (t : Finset α)) *ᵥ c a
  let k (a : A) (y : ∀ b : B (e a), ∀ v : Fin (layerSamplerDegree I n (e a)),
      IntegerScalarCubeBox α (allocatedPrincipalSides B U basis S ⟨e a, b, v⟩)) : PMF (rows a → ℤ) :=
    PMF.pure (fun t => booleanCoefficient (fun _ : Finset α => c a (constantCoefficientSlot _ _)) t +
      ∑ b, c a (principalCoefficientSlot (G := G) (layerSamplerDegree I n) (e a) b) *
        integerBooleanBlockJet (fun v i => (y b v i : ℤ)) t)
  have hpoint (a : A) (y : PrincipalIntegerTuples B (layerSamplerDegree I n) α
      (allocatedPrincipalSides B U basis S)) :
      k a (fun b v => y ⟨e a, b, v⟩) = PMF.pure (out a y) := by
    apply congrArg PMF.pure
    funext t
    have hmoderate := (hsmall a).trans (Nat.pow_le_pow_right S.positive
      ((layerDegree_le_tailDegree (selected a).1).trans (Nat.le_succ _)))
    exact (allocatedPhysicalGridJet_blocks B U basis hR hσ S (selected a).1 (selected a).2
      hmoderate (c a) (hc a) x y (fun t : rows a => (t : Finset α)) t).symm
  have hpure (z : ∀ a, rows a → ℤ) :
      dependentProductPMF (fun a => PMF.pure (z a)) = PMF.pure z := by
    ext z'
    rw [dependentProductPMF_apply]
    by_cases hz : z' = z
    · subst z'
      simp
    · obtain ⟨a, ha⟩ : ∃ a, z' a ≠ z a := by
        by_contra hn
        apply hz
        funext a
        exact not_not.mp (fun h => hn ⟨a, h⟩)
      rw [PMF.pure_apply_of_ne _ _ hz]
      exact Finset.prod_eq_zero (Finset.mem_univ a) (PMF.pure_apply_of_ne _ _ ha)
  have hj := containedSupportedProgressionLaw_selected_kernels B (layerSamplerDegree I n)
    (allocatedPrincipalSides B U basis S) H step lower
    (allocatedPrincipalSides_pos B U basis S) hH hsubset q r hcell e he k
  simp_rw [hpoint, hpure] at hj
  change (conditioned).toPMF.map (fun y a => out a y) =
    dependentProductPMF (fun a => (conditioned).toPMF.map (out a)) at hj
  refine hj.trans ?_
  apply congrArg dependentProductPMF
  funext a
  exact forecastInactiveSlicedFixedPath_law B U basis hR hσ S q r H step lower hH hsubset hcell
    (selected a).1 (selected a).2 (hsmall a) (c a) (hc a) x (rows a)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.ScalarSiteCeilScaleBudget
noncomputable section
namespace OAI

section

namespace Erdos3.ScalarSiteExpansion
open scoped NNReal Classical
universe u v
variable {S : Type u} [Fintype S]

theorem atCeilScale_exp_bounds (e : ScalarSiteExpansion.{u,v} S) (K d : ℕ)
    {γ D v g A O H : ℝ} (hK : 0 < K) (hγ : 0 < γ)
    (hD : 0 ≤ D) (hv : 0 ≤ v) (hH : 0 ≤ H) (hd : (d : ℝ) ≤ D)
    (hγv : γ ≤ Real.exp v) (hγg : γ⁻¹ ≤ Real.exp g) (hHA : H ≤ Real.exp A)
    (he : e.Bounds (Real.exp O) (Real.exp O) (Real.exp O) ⟨Real.exp O, Real.exp_nonneg _⟩ H) :
    let O' := O + (D + 1) * (v + 1)
    (e.atCeilScale K d γ).Bounds (Real.exp O') (Real.exp O') (Real.exp O')
      ⟨Real.exp O', Real.exp_nonneg _⟩ (Real.exp (A + g)) := by
  intro O'
  have hg1 : γ + 1 ≤ Real.exp (v + 1) := by
    simpa only [add_comm γ 1] using one_add_le_exp_succ hv hγv
  have hpower : (γ + 1) ^ d ≤ Real.exp (D * (v + 1)) :=
    pow_le_exp_mul_of_le_exp (by positivity) hg1 (by positivity) d hd
  have hO : Real.exp O ≤ Real.exp O' := Real.exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))
  apply (atCeilScale_bounds e K d hK hγ (Real.exp_nonneg _) hH he).mono hO hO _ _ _
  · have hb := mul_le_mul_of_nonneg_right hpower (Real.exp_nonneg O)
    rw [← Real.exp_add] at hb
    apply hb.trans (Real.exp_le_exp.mpr _)
    dsimp [O']
    nlinarith only [hv]
  · apply NNReal.coe_le_coe.mp
    change Real.exp O * (Real.toNNReal (γ + 1) : ℝ) ≤ Real.exp O'
    rw [Real.coe_toNNReal (γ + 1) (by positivity)]
    have hb := mul_le_mul_of_nonneg_left hg1 (Real.exp_nonneg O)
    rw [← Real.exp_add] at hb
    apply hb.trans (Real.exp_le_exp.mpr _)
    dsimp [O']
    nlinarith only [mul_nonneg hD (show 0 ≤ v + 1 by positivity)]
  · exact (mul_le_mul hHA hγg (inv_nonneg.mpr hγ.le) (Real.exp_nonneg _)).trans_eq
      (Real.exp_add _ _).symm

theorem ceilScaleAccuracy_bounds {γ ε D v E : ℝ} (d : ℕ)
    (hγ : 0 < γ) (hε : 0 < ε) (hε1 : ε ≤ 1) (_hD : 0 ≤ D) (hv : 0 ≤ v)
    (hd : (d : ℝ) ≤ D) (hγv : γ ≤ Real.exp v) (hεE : ε⁻¹ ≤ Real.exp E) :
    let ζ := ε / (2 * (γ + 1) ^ d)
    0 < ζ ∧ ζ ≤ 1 ∧ ζ⁻¹ ≤ Real.exp (E + D * (v + 1) + 1) ∧
      (γ + 1) ^ d * (2 * ζ) = ε := by
  intro ζ
  have hg1 : 1 ≤ (γ + 1) ^ d := one_le_pow₀ (by linarith only [hγ])
  have hgpos : 0 < (γ + 1) ^ d := by positivity
  have hζpos : 0 < ζ := div_pos hε (by positivity)
  have hζle : ζ ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * (γ + 1) ^ d)).mpr
    nlinarith only [hε1, hg1]
  have hγe : γ + 1 ≤ Real.exp (v + 1) := by
    simpa only [add_comm γ 1] using one_add_le_exp_succ hv hγv
  have hp := pow_le_exp_mul_of_le_exp (by positivity : 0 ≤ γ + 1) hγe (by positivity) d hd
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
  refine ⟨hζpos, hζle, ?_, ?_⟩
  · change (ε / (2 * (γ + 1) ^ d))⁻¹ ≤ _
    rw [inv_div, div_eq_mul_inv]
    have hb := mul_le_mul (mul_le_mul htwo hp (by positivity) (Real.exp_nonneg _))
      hεE (inv_nonneg.mpr hε.le) (by positivity)
    exact hb.trans_eq (by simp only [← Real.exp_add]; congr 1; ring)
  · dsimp [ζ]
    field_simp

end Erdos3.ScalarSiteExpansion

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PhysicalCubeWindowReindex
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators Classical

theorem physicalResidueWindow_sum_eq_box_sum {K X : Type*} [Fintype K]
    [Fintype X] [DecidableEq X] {dim : ℕ}
    (root : K → ℤ) (D : Matrix (Fin dim) K ℤ) (base : X → ℤ)
    (residue : Option K × X → ℤ) (q N : X → ℕ) (hq : ∀ x, 0 < q x)
    (window : Finset (X → (Unit ⊕ Fin dim) → ℤ))
    (φ : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ)
    (hbox : ∀ v ∈ window, φ (physicalResidueReconstruction root D base residue q v) ≠ 0 →
      ∀ s, physicalCubeVertexValue (physicalResidueReconstruction root D base residue q v) s ∈ integerBox N)
    (hwindow : ∀ v, v ∉ window → φ (physicalResidueReconstruction root D base residue q v) = 0)
    (hresidue : ∀ u, φ u ≠ 0 → u ∈ Set.range (physicalResidueReconstruction root D base residue q)) :
    (∑ v ∈ window, φ (physicalResidueReconstruction root D base residue q v)) =
      ∑ u ∈ physicalIntegerBoxCubes N dim, φ u := by
  have hi := physicalResidueReconstruction_injective root D base residue q hq
  calc
    _ = ∑ u ∈ window.image (physicalResidueReconstruction root D base residue q), φ u := by
      rw [Finset.sum_image]
      exact fun _ _ _ _ h => hi h
    _ = _ := by
      apply Finset.sum_congr_of_eq_on_inter
      · intro u hu hn
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
        by_contra hne
        exact hn ((mem_physicalIntegerBoxCubes N dim _).mpr (hbox v hv hne))
      · intro u _ hn
        by_contra hne
        obtain ⟨v, rfl⟩ := hresidue u hne
        have hv : v ∉ window := fun hv => hn (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
        exact hne (hwindow v hv)
      · intro _ _ _
        rfl

theorem physicalResidueWindow_sum_eq_count_mul_mean {K X : Type*} [Fintype K]
    [Fintype X] [DecidableEq X] {dim : ℕ}
    (root : K → ℤ) (D : Matrix (Fin dim) K ℤ) (base : X → ℤ)
    (residue : Option K × X → ℤ) (q N : X → ℕ) (hq : ∀ x, 0 < q x)
    (window : Finset (X → (Unit ⊕ Fin dim) → ℤ))
    (φ : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ)
    (hbox : ∀ v ∈ window, φ (physicalResidueReconstruction root D base residue q v) ≠ 0 →
      ∀ s, physicalCubeVertexValue (physicalResidueReconstruction root D base residue q v) s ∈ integerBox N)
    (hwindow : ∀ v, v ∉ window → φ (physicalResidueReconstruction root D base residue q v) = 0)
    (hresidue : ∀ u, φ u ≠ 0 → u ∈ Set.range (physicalResidueReconstruction root D base residue q)) :
    (∑ v ∈ window, φ (physicalResidueReconstruction root D base residue q v)) =
      (integerBoxCubeCount N dim : ℂ) *
        𝔼 p : SupportedCube dim (integerBox N : Set (X → ℤ)),
          φ ((physicalCubeParametersEquiv X dim).symm p.val) := by
  rw [physicalResidueWindow_sum_eq_box_sum root D base residue q N hq window φ hbox hwindow hresidue,
    physicalIntegerBoxCubes_sum_eq_count_mul_mean]

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedEarlyGenuineError
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel

theorem allocatedEarlySpatialFactor_exp_bound (dim : ℕ) (X : Type*) [Fintype X]
    {Pearly Psp : ℝ} (hPearly : 0 ≤ Pearly) (hPsp : 0 ≤ Psp)
    (hcount : Pearly ≤ Real.exp Psp) (hdim : ((dim + 1 : ℕ) : ℝ) ≤ Psp)
    (hX : (Fintype.card X : ℝ) ≤ Psp) :
    (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
      ((Pearly + 1) ^ dim) ^ Fintype.card X ≤ Real.exp (coefficientErrorVolumeLog Psp) := by
  simpa only [div_one, add_comm] using
    referenceErrorVolumeFactor_exp_bound dim X hPsp hdim hX
      (le_refl (1 : ℝ)) hPearly hcount (by simp : Pearly ≤ Pearly * 1)

def allocatedEarlyGenuineErrorLog (Psp s c a v E : ℝ) : ℝ :=
  s + c + a + coefficientErrorVolumeLog Psp + v + E + 1

theorem allocatedEarlyGenuineErrorLog_nonneg {Psp s c a v E : ℝ}
    (hPsp : 0 ≤ Psp) (hs : 0 ≤ s) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hv : 0 ≤ v) (hE : 0 ≤ E) :
    0 ≤ allocatedEarlyGenuineErrorLog Psp s c a v E := by
  unfold allocatedEarlyGenuineErrorLog coefficientErrorVolumeLog
  positivity

theorem allocatedEarlyGenuineError_exp_bound (dim : ℕ) (X : Type*) [Fintype X]
    {Pearly Psp Csp Cgrid Cmask Vmass Z s c a v E : ℝ}
    (hPearly : 0 ≤ Pearly) (hPsp : 0 ≤ Psp) (hcount : Pearly ≤ Real.exp Psp)
    (hdim : ((dim + 1 : ℕ) : ℝ) ≤ Psp) (hX : (Fintype.card X : ℝ) ≤ Psp)
    (hCgrid : 0 ≤ Cgrid) (hCmask : 0 ≤ Cmask) (hVmass : 0 ≤ Vmass)
    (hs : Csp ≤ Real.exp s) (hc : Cgrid ≤ Real.exp c)
    (ha : Cmask ≤ Real.exp a) (hv : Vmass ≤ Real.exp v)
    (hZ : 0 < Z) (hZi : Z⁻¹ ≤ 2) :
    let factor := (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
      ((Pearly + 1) ^ dim) ^ Fintype.card X
    ((Csp * Cgrid) * (Cmask * Real.exp (-allocatedEarlyGenuineErrorLog Psp s c a v E)) *
      (factor * Vmass)) / Z ≤ Real.exp (-E) := by
  intro factor
  have hfactor : factor ≤ Real.exp (coefficientErrorVolumeLog Psp) :=
    allocatedEarlySpatialFactor_exp_bound dim X hPearly hPsp hcount hdim hX
  have hfactor0 : 0 ≤ factor := by
    have hprofile := smoothProbabilityProfile_pos_zero
    dsimp [factor]
    positivity
  have hprod : (Csp * Cgrid) *
      (Cmask * Real.exp (-allocatedEarlyGenuineErrorLog Psp s c a v E)) *
      (factor * Vmass) ≤ Real.exp (-(E + 1)) := by
    calc
      _ ≤ (Real.exp s * Real.exp c) *
          (Real.exp a * Real.exp (-allocatedEarlyGenuineErrorLog Psp s c a v E)) *
          (Real.exp (coefficientErrorVolumeLog Psp) * Real.exp v) := by gcongr
      _ = _ := by
        simp only [← Real.exp_add]
        congr 1
        unfold allocatedEarlyGenuineErrorLog
        ring
  calc
    _ = ((Csp * Cgrid) * (Cmask * Real.exp (-allocatedEarlyGenuineErrorLog Psp s c a v E)) *
        (factor * Vmass)) * Z⁻¹ := div_eq_mul_inv _ _
    _ ≤ Real.exp (-(E + 1)) * 2 :=
      mul_le_mul hprod hZi (inv_nonneg.mpr hZ.le) (Real.exp_pos _).le
    _ ≤ Real.exp (-(E + 1)) * Real.exp 1 :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_pos _).le
    _ = Real.exp (-E) := by rw [← Real.exp_add]; congr 1; ring

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CenteredCoefficientDeckChartMeasurable
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule
attribute [local irreducible] coefficientDeckKernelEquiv canonicalCoefficientDeckSample coefficientSamplerAmbientPoint

variable {K : Type*} [Fintype K] {m : ℕ} {J I E : Fin m → Type*}
variable [∀ j, Fintype (J j)] [∀ j, Fintype (I j)] [∀ j, Fintype (E j)] {n : Fin m → ℕ}
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))

def coefficientDeckChartEvent (q : ℕ) [NeZero q]
    (event : CoefficientChartResidues K n E q → Prop) (y : CoefficientTorus (K := K) U) : Prop :=
  ∃ x : CoefficientSamplerArrays (K := K) I n, ∃ r : CoefficientDeckResidues (K := K) E q,
    (∀ a, |coefficientSamplerAmbientPoint U b o x a| < 1/2) ∧
    canonicalCoefficientDeckSample U bW b hb o q (NeZero.pos q) x r = y ∧
    event (coefficientSamplerChartResidues q x r)

omit [Fintype K] in
theorem coefficientDeckChartEvent_sample_iff (q : ℕ) [NeZero q]
    (event : CoefficientChartResidues K n E q → Prop)
    (x : CoefficientSamplerArrays (K := K) I n)
    (hx : ∀ a, |coefficientSamplerAmbientPoint U b o x a| < 1/2)
    (r : CoefficientDeckResidues (K := K) E q) :
    coefficientDeckChartEvent U bW b hb o q event
      (canonicalCoefficientDeckSample U bW b hb o q (NeZero.pos q) x r) ↔
      event (coefficientSamplerChartResidues q x r) := by
  constructor
  · rintro ⟨x', r', hx', he, hp⟩
    have h : (x', r') = (x, r) := canonicalCoefficientDeckSample_injOn_smallAmbient U bW b hb o q (NeZero.pos q)
      (x₁ := (x', r')) (x₂ := (x, r)) hx' hx (by exact he)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact hp
  · intro he
    exact ⟨x, r, hx, rfl, he⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule MeasureTheory
open scoped Classical

variable {K : Type*} [Fintype K] {m : ℕ} {J I E : Fin m → Type*}
variable [∀ j, Fintype (J j)] [∀ j, Fintype (I j)] [∀ j, Fintype (E j)] {n : Fin m → ℕ}
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))

omit [Fintype K] in

theorem coefficientSamplerAmbientPoint_measurable (a : CoefficientAmbientIndex K J) :
    Measurable (fun x : CoefficientSamplerArrays (K := K) I n =>
      coefficientSamplerAmbientPoint U b o x a) := by
  exact (PiLp.continuous_apply 2 (fun _ : J a.1.1 => ℝ) a.2).measurable.comp
    ((normalizedLatticePoint_continuous (euclideanSubspace (U a.1.1)) (b a.1.1)).measurable.comp
      ((orthonormalMixedChart (o a.1.1)).measurable.comp
        ((measurable_pi_apply a.1.2).comp
          ((mixedArrayRegroup _ _ _).measurable.comp (measurable_pi_apply a.1.1)))))

variable [CompactSpace (CoefficientTorus (K := K) U)]
variable [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]

theorem coefficientDeckChartEvent_measurableSet (q : ℕ) [NeZero q]
    (event : CoefficientChartResidues K n E q → Prop) :
    MeasurableSet {y | coefficientDeckChartEvent U bW b hb o q event y} := by
  let T := CoefficientSamplerArrays (K := K) I n × CoefficientDeckResidues (K := K) E q
  let chart : Set T := {z | (∀ a, |coefficientSamplerAmbientPoint U b o z.1 a| < 1/2) ∧
    event (coefficientSamplerChartResidues q z.1 z.2)}
  have hsmall : MeasurableSet {z : T | ∀ a,
      |coefficientSamplerAmbientPoint U b o z.1 a| < 1/2} := by
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro a
    exact measurableSet_lt ((coefficientSamplerAmbientPoint_measurable U b o a).comp measurable_fst).abs
      measurable_const
  have hread : Measurable (fun z : T => coefficientSamplerChartResidues q z.1 z.2) := by
    apply Measurable.of_eval
    intro j
    apply Measurable.of_eval
    intro e
    apply Measurable.of_eval
    intro i
    cases i with
    | inl i =>
      exact (measurable_of_countable (fun v : ℤ => (v : ZMod q))).comp
        ((measurable_pi_apply e).comp ((measurable_pi_apply i).comp
          (measurable_snd.comp ((measurable_pi_apply j).comp measurable_fst))))
    | inr i =>
      exact (measurable_pi_apply i).comp ((measurable_pi_apply e).comp
        ((measurable_pi_apply j).comp measurable_snd))
  have hchart : MeasurableSet chart := hsmall.inter
    (hread (Set.toFinite {r | event r}).measurableSet)
  have instS : StandardBorelSpace (CoefficientSamplerArrays (K := K) I n) := by infer_instance
  have instR : StandardBorelSpace (CoefficientDeckResidues (K := K) E q) := by infer_instance
  let : StandardBorelSpace T := @StandardBorelSpace.prod _ _ _ _ instS instR
  have himage := hchart.image_of_measurable_injOn
    (canonicalCoefficientDeckSample_measurable U bW b hb o q)
    ((canonicalCoefficientDeckSample_injOn_smallAmbient U bW b hb o q (NeZero.pos q)).mono
      (fun _ hz => hz.1))
  convert himage using 1
  ext y
  constructor
  · rintro ⟨x, r, hs, hy, he⟩
    exact ⟨(x,r), ⟨hs,he⟩, hy⟩
  · rintro ⟨⟨x,r⟩, ⟨hs,he⟩, hy⟩
    exact ⟨x,r,hs,hy,he⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule
open scoped Classical
variable {K : Type*} [Fintype K] {m : ℕ} {J I E : Fin m → Type*}
variable [∀ j, Fintype (J j)] [∀ j, Fintype (I j)] [∀ j, Fintype (E j)] {n : Fin m → ℕ}
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))

omit [Fintype K] in
theorem coefficientEventRead_chart_identity (q : ℕ) [NeZero q]
    (sample : CoefficientSamplerArrays (K := K) I n) (y : CoefficientTorus (K := K) U)
    (hbase : quotientIntegerCover (coefficientIntegerLattice U) q y =
      canonicalCoefficientSample U b hb o sample)
    (hsmall : ∀ a, |coefficientSamplerAmbientPoint U b o sample a| < 1/2)
    (read : CoefficientChartResidues K n E q)
    (hread : ∀ event : CoefficientChartResidues K n E q → Prop,
      coefficientDeckChartEvent U bW b hb o q event y ↔ event read) :
    canonicalCoefficientDeckSample U bW b hb o q (NeZero.pos q) sample
      (fun j a i => read j a (.inr i)) = y := by
  obtain ⟨r, hr, _⟩ := canonicalCoefficientDeckSample_existsUnique_residue
    U bW b hb o q (NeZero.pos q) sample y hbase
  have hevent := (hread (fun r => r = read)).mpr rfl
  rw [← hr, coefficientDeckChartEvent_sample_iff U bW b hb o q _ sample hsmall r] at hevent
  have he : r = (fun j a i => read j a (.inr i)) := by
    funext j a i
    exact congrFun (congrFun (congrFun hevent j) a) (.inr i)
  simpa only [he] using hr

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {O : Fin m → Type*}

theorem coefficientEventRead_jet_chart (root : K → ℤ) (D : Matrix α K ℤ)
    (rows : ∀ j, O j → Finset α) (q : ℕ) [NeZero q]
    (sample : CoefficientSamplerArrays (K := K) I n) (y : CoefficientTorus (K := K) U)
    (hbase : quotientIntegerCover (coefficientIntegerLattice U) q y =
      canonicalCoefficientSample U b hb o sample)
    (hsmall : ∀ a, |coefficientSamplerAmbientPoint U b o sample a| < 1/2)
    (read : CoefficientChartResidues K n E q)
    (hread : ∀ event : CoefficientChartResidues K n E q → Prop,
      coefficientDeckChartEvent U bW b hb o q event y ↔ event read) :
    euclideanCoefficientJetMap U root D rows y =
      coveredJetChart U b hb bW q (mixedCoveredJetCoordinates U o q
        (canonicalCoefficientJetArrays root D rows sample,
          coefficientDeckJetMap root D rows q (fun j a i => read j a (.inr i)))) := by
  rw [← coefficientEventRead_chart_identity U bW b hb o q sample y hbase hsmall read hread]
  exact canonicalCoefficientDeckSample_chart U o root D rows b hb bW q sample _

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule MeasureTheory BooleanCubeKernel
open scoped Classical

variable {K X : Type*} [Fintype K] {m : ℕ} {J : Fin m → Type*}
variable [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]

theorem affineCoefficientCoverSample_center_measurable {C : Type*} [MeasurableSpace C]
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j d, coefficients (poly j) d ∈ U j)
    (c : C → ∀ j, U j) (hc : Measurable c) (a : X → ℤ)
    (z : Option K × X → ℤ) (q : ℕ) :
    Measurable (fun center => affineCoefficientCoverSample U
      (fun j => translate (fun x => (a x : ℝ)) (subtractConstant (c center j).val (poly j)))
      (fun j => coefficients_translate_mem (U j) (fun x => (a x : ℝ)) _
        (coefficients_subtractConstant_mem (U j) (c center j) (poly j) (hm j)))
      q (fun k x => (z (k,x) : ℝ))) := by
  have hcarray : Measurable (fun center => constantCoefficientArray (K := K) U
      (fun s => c center s.1)) := by
    apply Measurable.of_eval
    intro s
    by_cases hs : s.2.val = 0
    · simpa only [constantCoefficientArray, LinearMap.coe_mk, AddHom.coe_mk, hs, ite_true, Function.comp_def] using
        (measurable_pi_apply s.1).comp hc
    · simpa only [constantCoefficientArray, LinearMap.coe_mk, AddHom.coe_mk, hs, ite_false] using
        (measurable_const : Measurable (fun _ : C => (0 : U s.1)))
  have hcentered : Measurable (fun center => centeredAffineCoefficientArray U poly hm (c center)
      (fun k x => (jointIntegerFrame (a,z) k x : ℝ))) :=
    measurable_const.sub hcarray
  have hq := (show Continuous (QuotientAddGroup.mk' (coefficientIntegerLattice (K := K) U)) from
    QuotientAddGroup.continuous_mk).measurable.comp (hcentered.const_smul (q : ℝ)⁻¹)
  convert hq using 1
  funext center
  apply congrArg (fun v : CoefficientArray (K := K) U =>
    QuotientAddGroup.mk' (coefficientIntegerLattice U) ((q : ℝ)⁻¹ • v))
  exact (affineSampleCoefficientArray_joint_frame U
    (fun j => subtractConstant (c center j).val (poly j))
    (fun j => coefficients_subtractConstant_mem (U j) (c center j) (poly j) (hm j)) a z).trans
      (affineSampleCoefficientArray_subtractConstant U poly hm (c center) _)

variable {I E : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (E j)] {n : Fin m → ℕ}
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable [CompactSpace (CoefficientTorus (K := K) U)]

theorem coefficientDeckChartEvent_center_measurableSet {C : Type*} [MeasurableSpace C]
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j d, coefficients (poly j) d ∈ U j)
    (c : C → ∀ j, U j) (hc : Measurable c) (a : X → ℤ)
    (z : Option K × X → ℤ) (q : ℕ) [NeZero q]
    (event : CoefficientChartResidues K n E q → Prop) :
    MeasurableSet {center | coefficientDeckChartEvent U bW b hb o q event
      (affineCoefficientCoverSample U
        (fun j => translate (fun x => (a x : ℝ)) (subtractConstant (c center j).val (poly j)))
        (fun j => coefficients_translate_mem (U j) (fun x => (a x : ℝ)) _
          (coefficients_subtractConstant_mem (U j) (c center j) (poly j) (hm j)))
        q (fun k x => (z (k,x) : ℝ)))} :=
  (coefficientDeckChartEvent_measurableSet U bW b hb o q event).preimage
    (affineCoefficientCoverSample_center_measurable U poly hm c hc a z q)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.UniformPhysicalVisitBounds
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_physical_record_inflation (Ke C Kf : ℕ) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ x : ℝ, 0 ≤ x →
      x + (x + 2) ^ C ≤ (x + 2) ^ A ∧
      x + (x + 2) ^ Kf + 8 ≤ (x + 2) ^ A ∧
      ∀ q : ℝ, 1 ≤ q → q ≤ (x + 2) ^ Ke → ∀ B : ℕ, B ≤ C →
        (q + B) ^ B ≤ (x + 2) ^ A := by
  let E : Polynomial ℕ := ((Polynomial.X + 2) ^ Ke + Polynomial.C C) ^ C
  let P : Polynomial ℕ := E + Polynomial.X + (Polynomial.X + 2) ^ C +
    Polynomial.X + (Polynomial.X + 2) ^ Kf + 8
  obtain ⟨A, hA, hbudget⟩ := exists_natPolynomial_fixed_power_budget P
  refine ⟨A, by omega, ?_⟩
  intro x hx
  have hsum : ((x + 2) ^ Ke + C) ^ C + x + (x + 2) ^ C + x + (x + 2) ^ Kf + 8 ≤
      (x + 2) ^ A := by simpa [P, E, Polynomial.eval₂_pow] using hbudget x hx
  have hE : 0 ≤ ((x + 2) ^ Ke + C) ^ C := by positivity
  have hC : 0 ≤ (x + 2) ^ C := by positivity
  have hF : 0 ≤ (x + 2) ^ Kf := by positivity
  refine ⟨by linarith, by linarith, ?_⟩
  intro q hq1 hq B hB
  have hq0 : 0 ≤ q := by linarith
  have hBC : (B : ℝ) ≤ C := by exact_mod_cast hB
  have hbase : q + B ≤ (x + 2) ^ Ke + C := add_le_add hq hBC
  have hlarge : 1 ≤ (x + 2) ^ Ke + C := by have := Nat.cast_nonneg (α := ℝ) C; linarith
  calc
    (q + B) ^ B ≤ ((x + 2) ^ Ke + C) ^ B := pow_le_pow_left₀ (by positivity) hbase B
    _ ≤ ((x + 2) ^ Ke + C) ^ C := pow_le_pow_right₀ hlarge hB
    _ ≤ (x + 2) ^ A := by linarith

theorem inherited_relative_width {W oldWidth newWidth p x D R δ : ℝ}
    (hp : p ≤ x) (hδ : 0 < δ) (hδbound : δ⁻¹ ≤ Real.exp D)
    (hbudget : x + D + 8 ≤ R) (hnew0 : 0 ≤ newWidth)
    (hold : 2 * Real.exp (-p) * W ≤ oldWidth)
    (hnew : δ * oldWidth / 8 ≤ newWidth) :
    2 * Real.exp (-R) * W ≤ newWidth := by
  have hexp : Real.exp p * Real.exp (-p) = 1 := by rw [← Real.exp_add]; simp
  have hold' : 2 * W ≤ Real.exp p * oldWidth := by
    calc
      2 * W = 2 * (Real.exp p * Real.exp (-p)) * W := by rw [hexp]; ring
      _ = Real.exp p * (2 * Real.exp (-p) * W) := by ring
      _ ≤ Real.exp p * oldWidth := mul_le_mul_of_nonneg_left hold (Real.exp_nonneg _)
  have hnew' : oldWidth ≤ 8 * newWidth / δ :=
    (le_div_iff₀ hδ).mpr (by linarith)
  have h8 : (8 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
  have hcoeff : 8 * Real.exp p * δ⁻¹ ≤ Real.exp R := by
    calc
      8 * Real.exp p * δ⁻¹ ≤ (Real.exp 8 * Real.exp x) * Real.exp D :=
        mul_le_mul (mul_le_mul h8 (Real.exp_le_exp.mpr hp) (Real.exp_nonneg _) (Real.exp_nonneg _))
          hδbound (inv_nonneg.mpr hδ.le) (by positivity)
      _ = Real.exp (x + D + 8) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp R := Real.exp_le_exp.mpr hbudget
  have htotal : 2 * W ≤ Real.exp R * newWidth := by
    calc
      2 * W ≤ Real.exp p * oldWidth := hold'
      _ ≤ Real.exp p * (8 * newWidth / δ) := mul_le_mul_of_nonneg_left hnew' (Real.exp_nonneg _)
      _ = (8 * Real.exp p * δ⁻¹) * newWidth := by ring
      _ ≤ Real.exp R * newWidth := mul_le_mul_of_nonneg_right hcoeff hnew0
  calc
    2 * Real.exp (-R) * W = Real.exp (-R) * (2 * W) := by ring
    _ ≤ Real.exp (-R) * (Real.exp R * newWidth) := mul_le_mul_of_nonneg_left htotal (Real.exp_nonneg _)
    _ = newWidth := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

end Erdos3

end

section

namespace Erdos3

universe u v

namespace PhysicalEpochComparison

variable {σ : Type u} [Fintype σ] [DecidableEq σ] {s bound m a J : ℕ} {gap : ℝ}
  {base : PhysicalEpochSource.{u, v} σ s bound}

def Controlled (c : PhysicalEpochComparison base m a J gap) : Prop :=
  (a : ℝ) ≤ Real.exp base.recordBudget ∧
  ∀ i, 2 * Real.exp (-base.recordBudget) * (base.sides i : ℝ) ≤ (c.sides i : ℝ)

end PhysicalEpochComparison

theorem PhysicalEpochFrame.child_comparison_controlled
    {σ : Type u} [Fintype σ] [DecidableEq σ] {s bound m a J C Kf : ℕ} {gap δ : ℝ}
    {base : PhysicalEpochSource.{u, v} σ (s + 1) bound}
    (frame : PhysicalEpochFrame base) (c : PhysicalEpochComparison base m a J gap)
    (next : PhysicalEpochComparison frame.child m (a * frame.period) J (gap / 4))
    (hc : c.Controlled) (hC : frame.freezePower ≤ C)
    (hperiodBudget : frame.child.incomingBudget + (frame.child.incomingBudget + 2) ^ C ≤ frame.child.recordBudget)
    (hwidthBudget : frame.child.incomingBudget + (frame.child.incomingBudget + 2) ^ Kf + 8 ≤ frame.child.recordBudget)
    (hδ : 0 < δ) (hδbound : δ⁻¹ ≤ Real.exp ((frame.work + 2) ^ Kf))
    (hside : ∀ i, δ * (c.sides i : ℝ) / 8 ≤ (next.sides i : ℝ)) :
    next.Controlled := by
  have hx := frame.child.incoming_nonneg
  have hw : 0 ≤ frame.work := by linarith [base.incoming_nonneg, frame.incoming_le_work]
  have hp : base.recordBudget ≤ frame.child.incomingBudget := by
    linarith [frame.record_le_work, frame.work_le_child]
  have hwx : frame.work + 2 ≤ frame.child.incomingBudget + 2 := by linarith [frame.work_le_child]
  have hpow : (frame.work + 2) ^ frame.freezePower ≤ (frame.child.incomingBudget + 2) ^ C :=
    (pow_le_pow_left₀ (by linarith) hwx _).trans
      (pow_le_pow_right₀ (by linarith) hC)
  have hperiod : (frame.period : ℝ) ≤ Real.exp ((frame.child.incomingBudget + 2) ^ C) :=
    frame.period_le.trans (Real.exp_le_exp.mpr hpow)
  have hδchild : δ⁻¹ ≤ Real.exp ((frame.child.incomingBudget + 2) ^ Kf) :=
    hδbound.trans (Real.exp_le_exp.mpr
      (pow_le_pow_left₀ (by linarith) hwx Kf))
  refine ⟨?_, ?_⟩
  · calc
      ((a * frame.period : ℕ) : ℝ) = (a : ℝ) * (frame.period : ℝ) := by norm_cast
      _ ≤ Real.exp frame.child.incomingBudget * Real.exp ((frame.child.incomingBudget + 2) ^ C) :=
        mul_le_mul (hc.1.trans (Real.exp_le_exp.mpr hp)) hperiod (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (frame.child.incomingBudget + (frame.child.incomingBudget + 2) ^ C) := (Real.exp_add _ _).symm
      _ ≤ Real.exp frame.child.recordBudget := Real.exp_le_exp.mpr hperiodBudget
  · intro i
    rw [frame.child_sides]
    exact inherited_relative_width hp hδ hδchild hwidthBudget (Nat.cast_nonneg _) (hc.2 i) (hside i)

theorem PhysicalEpochFrame.extend_records_of_comparison
    {σ : Type u} [Fintype σ] [DecidableEq σ] {s bound m a J : ℕ} {gap B : ℝ}
    {base : PhysicalEpochSource.{u, v} σ (s + 1) bound}
    (frame : PhysicalEpochFrame base) (c : PhysicalEpochComparison base m a J gap)
    (hc : c.Controlled) (hdiv : ∀ r ∈ frame.state.records, r.modulus ∣ m)
    (hB : B ≤ base.recordBudget)
    (hwide : ∀ i, 2 * ((m * a * J : ℕ) : ℝ) ≤ (c.sides i : ℝ))
    (hevent : ResiduePairDimensionDrop base.model base.weights base.adapted c.test
      (epochRecordIntersection frame.state.records) c.lower c.sides (m * a) c.anchor c.refined
      (fun _ => J) B) :
    ∃ state : PhysicalEpochRecords base,
      (∃ r, state.records = r :: frame.state.records) ∧
      (∀ r ∈ state.records, r.modulus ∣ m * J) ∧ state.dimension < frame.state.dimension := by
  obtain ⟨r, hhistory, hcontrolled, hmoduli, hdrop⟩ :=
    frame.state.history.extend_of_event base.model base.weights base.adapted base.fixedMap c.test
      (fun i => (base.sides i : ℝ)) base.recordBudget B frame.state.records
      frame.state.controlled c.lower c.sides m a J c.selected_pos c.auxiliary_pos c.pending_pos
      hdiv hB hc.1 c.anchor c.refined c.orbit c.compatible hwide
      (fun i => by simpa only [mul_assoc] using hc.2 i) hevent
  exact ⟨⟨r :: frame.state.records, hhistory, hcontrolled⟩, ⟨r, rfl⟩, hmoduli, hdrop⟩

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

noncomputable def physicalResidueMean {σ : Type*} [Fintype σ] [DecidableEq σ]
    (f : (σ → ℤ) → ℂ) (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (u : σ → ℤ) : ℂ :=
  𝔼 x : IntegerResidueBox lo (fun i => lo i + N i) (fun _ => (M : ℤ)) u,
    f (fun i => (x i).val)

namespace RationalFilteredNilmanifold.Niltest

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d}

theorem scalarAffinePullback_eval_stride (T : D.Niltest (fun _ : σ => 1))
    (M : ℕ) (u x : σ → ℤ) (hx : ∀ i, x i ≡ u i [ZMOD (M : ℤ)]) :
    (T.scalarAffinePullback (M : ℚ) (fun i => (u i : ℚ))).eval (commonStrideIndex u M x) = T.eval x := by
  have heq : (fun i => (M : ℤ) * commonStrideIndex u M x i + u i) = x := by
    funext i
    have h := congrFun (commonStridePoint_index_of_modEq u M x hx) i
    change u i + (M : ℤ) * commonStrideIndex u M x i = x i at h
    linarith
  simpa only [Int.cast_natCast, heq] using T.scalarAffinePullback_eval_integer (M : ℤ) u (commonStrideIndex u M x)

theorem scalarAffinePullback_pair_false [Fintype σ] [DecidableEq σ]
    (T : D.Niltest (fun _ : σ => 1)) (lo : σ → ℤ) (N : σ → ℕ) (M J : ℕ) (u v : σ → ℤ) :
    residuePairMean (T.scalarAffinePullback (M : ℚ) (fun i => (u i : ℚ))).eval lo N M u v (fun _ => J) false =
      physicalResidueMean T.eval lo N M u := by
  rw [residuePairMean_false]
  apply Finset.expect_congr rfl
  intro x _
  exact T.scalarAffinePullback_eval_stride M u (fun i => (x i).val)
    (fun i => (Finset.mem_filter.mp (x i).property).2)

theorem scalarAffinePullback_pair_true [Fintype σ] [DecidableEq σ]
    (T : D.Niltest (fun _ : σ => 1)) (lo : σ → ℤ) (N : σ → ℕ) (M J : ℕ) (u v : σ → ℤ)
    (hv : ∀ i, v i ≡ u i [ZMOD (M : ℤ)]) :
    residuePairMean (T.scalarAffinePullback (M : ℚ) (fun i => (u i : ℚ))).eval lo N M u v (fun _ => J) true =
      physicalResidueMean T.eval lo N (M * J) v := by
  rw [residuePairMean_true]
  apply Finset.expect_congr rfl
  intro x _
  apply T.scalarAffinePullback_eval_stride
  intro i
  have hd : (M : ℤ) ∣ ((M * J : ℕ) : ℤ) := by exact_mod_cast Nat.dvd_mul_right M J
  exact (Int.ModEq.of_dvd hd (Finset.mem_filter.mp (x i).property).2).trans (hv i)

end RationalFilteredNilmanifold.Niltest

universe u v

theorem exists_initial_physical_comparison
    {σ : Type u} [Fintype σ] [DecidableEq σ] {s bound m J : ℕ} {gap : ℝ}
    (base : PhysicalEpochSource.{u, v} σ s bound) (T : base.model.Niltest (fun _ : σ => 1))
    (horbit : T.orbit = base.fixedMap.orbit) (hpositive : T.UnitIntervalValued)
    (hcomplexity : T.ComplexityLE base.incomingBudget)
    (hm : 0 < m) (hJ : 0 < J) (anchor refined : σ → ℤ)
    (hanchor : ∀ i, base.lower i ≤ anchor i ∧ anchor i < base.lower i + base.sides i)
    (hrefined : ∀ i, base.lower i ≤ refined i ∧ refined i < base.lower i + base.sides i)
    (hcompat : ∀ i, refined i ≡ anchor i [ZMOD (m : ℤ)])
    (hgap : 0 < gap) (hgap1 : gap ≤ 1) (hinverse : gap⁻¹ ≤ Real.exp base.incomingBudget)
    (hrecord : 2 ≤ base.recordBudget)
    (hdiscrepancy : gap ≤ ‖physicalResidueMean T.eval base.lower base.sides m anchor -
      physicalResidueMean T.eval base.lower base.sides (m * J) refined‖) :
    ∃ c : PhysicalEpochComparison base m 1 J gap,
      c.Controlled ∧ c.anchor = anchor ∧ c.refined = refined ∧ c.lower = base.lower ∧ c.sides = base.sides := by
  let S := T.scalarAffinePullback (m : ℚ) (fun i => (anchor i : ℚ))
  have hSorbit : S.orbit = (base.fixedMap.scalarAffinePullback (m : ℚ) (fun i => (anchor i : ℚ))).orbit := by
    dsimp only [S, RationalFilteredNilmanifold.Niltest.scalarAffinePullback,
      RationalFilteredNilmanifold.Niltest.substitute]
    rw [horbit]
  have hpair : gap ≤ ‖residuePairMean S.eval base.lower base.sides m anchor refined (fun _ => J) false -
      residuePairMean S.eval base.lower base.sides m anchor refined (fun _ => J) true‖ := by
    rw [T.scalarAffinePullback_pair_false, T.scalarAffinePullback_pair_true _ _ _ _ _ _ hcompat]
    exact hdiscrepancy
  let c : PhysicalEpochComparison base m 1 J gap := {
    selected_pos := hm
    auxiliary_pos := by omega
    pending_pos := hJ
    lower := base.lower
    sides := base.sides
    sides_pos := base.sides_pos
    contained := fun _ => ⟨le_rfl, le_rfl⟩
    anchor := anchor
    refined := refined
    anchor_inside := hanchor
    refined_inside := hrefined
    compatible := by simpa only [Nat.mul_one] using hcompat
    test := S
    orbit := by simpa only [Nat.mul_one] using hSorbit
    positive := hpositive
    complexity := hcomplexity
    gap_pos := hgap
    gap_le_one := hgap1
    gap_inverse := hinverse
    discrepancy := by simpa only [Nat.mul_one] using hpair }
  refine ⟨c, ?_, rfl, rfl, rfl, rfl⟩
  have htwo : 2 ≤ Real.exp base.recordBudget := by linarith [Real.add_one_le_exp base.recordBudget]
  have hcoef : 2 * Real.exp (-base.recordBudget) ≤ 1 := by
    calc
      2 * Real.exp (-base.recordBudget) ≤ Real.exp base.recordBudget * Real.exp (-base.recordBudget) :=
        mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add]; simp
  exact ⟨by simp only [Nat.cast_one]; linarith,
    fun i => by simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg (α := ℝ) (base.sides i))⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exp_neg_le_of_positive_inverse_bound {t F : ℝ} (ht : 0 < t)
    (h : t⁻¹ ≤ Real.exp F) : Real.exp (-F) ≤ t := by
  have hprod : 1 ≤ t * Real.exp F := by
    calc
      1 = t * t⁻¹ := (mul_inv_cancel₀ ht.ne').symm
      _ ≤ t * Real.exp F := mul_le_mul_of_nonneg_left h ht.le
  calc
    Real.exp (-F) = 1 * Real.exp (-F) := (one_mul _).symm
    _ ≤ (t * Real.exp F) * Real.exp (-F) := mul_le_mul_of_nonneg_right hprod (Real.exp_nonneg _)
    _ = t := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

theorem physical_visit_numerics {σ : Type*} [Fintype σ]
    (N : σ → ℝ) {M Q U F B ε δ : ℝ}
    (hM : 1 ≤ M) (hMQ : M ≤ Q) (hU : 0 ≤ U) (hF : 0 ≤ F) (hB : B ≤ U)
    (hε : 0 < ε) (hδ : 0 < δ)
    (hεinv : ε⁻¹ ≤ Real.exp F) (hδinv : δ⁻¹ ≤ Real.exp F)
    (hlarge : ∀ i, 16 * ((Fintype.card σ : ℝ) + 1) * Q * Real.exp (U + 2 * F) ≤ N i) :
    (∀ i, 2 * M ≤ N i) ∧
    (∀ i, M * (Real.exp B + 1) ≤ N i) ∧
    (∀ i, 8 ≤ δ * N i) ∧
    (∑ i, Q / N i) ≤ δ * ε / 8 := by
  let k : ℝ := (Fintype.card σ : ℝ) + 1
  have hk : 1 ≤ k := by dsimp [k]; have := Nat.cast_nonneg (α := ℝ) (Fintype.card σ); linarith
  have hQ : 1 ≤ Q := hM.trans hMQ
  have hQ0 : 0 < Q := by linarith
  have hk0 : 0 < k := by linarith
  have hE : 1 ≤ Real.exp U := Real.one_le_exp hU
  have hexpand : Real.exp U ≤ Real.exp (U + 2 * F) := Real.exp_le_exp.mpr (by linarith)
  have hscale : 2 ≤ 16 * k := by linarith
  have hwidth : ∀ i, 2 * Q * Real.exp U ≤ N i := by
    intro i
    calc
      2 * Q * Real.exp U ≤ 16 * k * Q * Real.exp (U + 2 * F) := by gcongr
      _ ≤ N i := hlarge i
  have h16 : ∀ i, 16 * Real.exp (U + 2 * F) ≤ N i := by
    intro i
    calc
      16 * Real.exp (U + 2 * F) ≤ 16 * k * Q * Real.exp (U + 2 * F) := by
        have : 1 ≤ k * Q := one_le_mul_of_one_le_of_one_le hk hQ
        nlinarith [Real.exp_pos (U + 2 * F)]
      _ ≤ N i := hlarge i
  have hδlower := exp_neg_le_of_positive_inverse_bound hδ hδinv
  have hεlower := exp_neg_le_of_positive_inverse_bound hε hεinv
  have hpair : Real.exp (-(2 * F)) ≤ δ * ε := by
    calc
      Real.exp (-(2 * F)) = Real.exp (-F) * Real.exp (-F) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ δ * ε := mul_le_mul hδlower hεlower (Real.exp_nonneg _) hδ.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    calc
      2 * M ≤ 2 * Q * Real.exp U := by nlinarith
      _ ≤ N i := hwidth i
  · intro i
    have : Real.exp B + 1 ≤ 2 * Real.exp U := by linarith [Real.exp_le_exp.mpr hB]
    calc
      M * (Real.exp B + 1) ≤ Q * (2 * Real.exp U) :=
        mul_le_mul hMQ this (by positivity) (by linarith)
      _ = 2 * Q * Real.exp U := by ring
      _ ≤ N i := hwidth i
  · intro i
    have hside : 8 * Real.exp F ≤ N i := by
      calc
        8 * Real.exp F ≤ 16 * Real.exp (U + 2 * F) := by
          have := Real.exp_le_exp.mpr (show F ≤ U + 2 * F by linarith)
          nlinarith [Real.exp_pos F]
        _ ≤ N i := h16 i
    calc
      8 = Real.exp (-F) * (8 * Real.exp F) := by
        rw [show Real.exp (-F) * (8 * Real.exp F) = 8 * (Real.exp (-F) * Real.exp F) by ring,
          ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ δ * N i := mul_le_mul hδlower hside (by positivity) hδ.le
  · have hterm : ∀ i, Q / N i ≤ (δ * ε) / (16 * k) := by
      intro i
      have hbase : 16 * k * Q * Real.exp (2 * F) ≤ N i := by
        calc
          16 * k * Q * Real.exp (2 * F) ≤ 16 * k * Q * Real.exp (U + 2 * F) := by gcongr; linarith
          _ ≤ N i := hlarge i
      calc
        Q / N i ≤ Q / (16 * k * Q * Real.exp (2 * F)) :=
          div_le_div_of_nonneg_left hQ0.le (by positivity) hbase
        _ = Real.exp (-(2 * F)) / (16 * k) := by
          rw [Real.exp_neg]
          field_simp
        _ ≤ (δ * ε) / (16 * k) := div_le_div_of_nonneg_right hpair (by positivity)
    calc
      (∑ i, Q / N i) ≤ ∑ _i : σ, (δ * ε) / (16 * k) := Finset.sum_le_sum (fun i _ => hterm i)
      _ = (Fintype.card σ : ℝ) * ((δ * ε) / (16 * k)) := by simp
      _ = ((Fintype.card σ : ℝ) / (16 * k)) * (δ * ε) := by ring
      _ ≤ (1 / 8) * (δ * ε) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg hδ.le hε.le)
        apply (div_le_iff₀ (show 0 < 16 * k by positivity)).mpr
        dsimp only [k]
        have := Nat.cast_nonneg (α := ℝ) (Fintype.card σ)
        linarith
      _ = δ * ε / 8 := by ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

universe u v

theorem PhysicalEpochFrame.uniform_visit_bounds
    {σ : Type u} [Fintype σ] [DecidableEq σ] {s bound m a J : ℕ} {gap U F B ε δ : ℝ}
    {base : PhysicalEpochSource.{u, v} σ (s + 1) bound}
    (frame : PhysicalEpochFrame base) (c : PhysicalEpochComparison base m a J gap)
    (hc : c.Controlled) (hrecord : base.recordBudget ≤ U)
    (hperiod : (frame.period : ℝ) ≤ Real.exp U) (hF : 0 ≤ F) (hB : B ≤ U)
    (hε : 0 < ε) (hδ : 0 < δ) (hεinv : ε⁻¹ ≤ Real.exp F) (hδinv : δ⁻¹ ≤ Real.exp F)
    (hsource : ∀ i, ((m * J : ℕ) : ℝ) * Real.exp (5 * U + 2 * F + 16) ≤ (base.sides i : ℝ)) :
    (∀ i, 2 * ((m * a * J : ℕ) : ℝ) ≤ (c.sides i : ℝ)) ∧
    (∀ i, ((m * a * J : ℕ) : ℝ) * (Real.exp B + 1) ≤ (c.sides i : ℝ)) ∧
    (∀ i, 8 ≤ δ * (c.sides i : ℝ)) ∧
    (∑ i, ((Nat.lcm (m * a) (m * a * frame.period) * J : ℕ) : ℝ) / (c.sides i : ℝ)) ≤ δ * ε / 8 := by
  let k : ℝ := (Fintype.card σ : ℝ) + 1
  let T : ℝ := ((m * J : ℕ) : ℝ)
  let Q : ℝ := ((m * a * frame.period * J : ℕ) : ℝ)
  have hU : 0 ≤ U := base.incoming_nonneg.trans (base.incoming_le_record.trans hrecord)
  have hT : 0 ≤ T := Nat.cast_nonneg _
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have haux : (a : ℝ) ≤ Real.exp U := hc.1.trans (Real.exp_le_exp.mpr hrecord)
  have hQ : Q ≤ T * Real.exp (2 * U) := by
    calc
      Q = T * ((a : ℝ) * (frame.period : ℝ)) := by dsimp [Q, T]; push_cast; ring_nf
      _ ≤ T * (Real.exp U * Real.exp U) :=
        mul_le_mul_of_nonneg_left (mul_le_mul haux hperiod (Nat.cast_nonneg _) (Real.exp_nonneg _)) hT
      _ = T * Real.exp (2 * U) := by rw [← Real.exp_add]; congr 1; ring_nf
  have hkexp : k ≤ Real.exp U := by
    dsimp only [k]
    linarith [base.coordinates_le, base.incoming_le_record, Real.add_one_le_exp U]
  have h16 : (16 : ℝ) ≤ Real.exp 16 := by linarith [Real.add_one_le_exp (16 : ℝ)]
  have hcoeff : 16 * k ≤ Real.exp (U + 16) := by
    calc
      16 * k ≤ Real.exp 16 * Real.exp U := mul_le_mul h16 hkexp hk (Real.exp_nonneg _)
      _ = Real.exp (U + 16) := by rw [← Real.exp_add]; congr 1; ring_nf
  have hsmall : ∀ i, 16 * k * T * Real.exp (4 * U + 2 * F) ≤ (base.sides i : ℝ) := by
    intro i
    calc
      16 * k * T * Real.exp (4 * U + 2 * F) ≤ Real.exp (U + 16) * T * Real.exp (4 * U + 2 * F) := by gcongr
      _ = T * (Real.exp (U + 16) * Real.exp (4 * U + 2 * F)) := by ring_nf
      _ = T * Real.exp (5 * U + 2 * F + 16) := by rw [← Real.exp_add]; congr 1; ring_nf
      _ ≤ (base.sides i : ℝ) := hsource i
  have hlarge : ∀ i, 16 * k * Q * Real.exp (U + 2 * F) ≤ (c.sides i : ℝ) := by
    intro i
    have hexp : Real.exp (2 * U) * Real.exp (U + 2 * F) =
        Real.exp (-U) * Real.exp (4 * U + 2 * F) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring_nf
    calc
      16 * k * Q * Real.exp (U + 2 * F) ≤ 16 * k * (T * Real.exp (2 * U)) * Real.exp (U + 2 * F) := by gcongr
      _ = 16 * k * T * (Real.exp (2 * U) * Real.exp (U + 2 * F)) := by ring_nf
      _ = Real.exp (-U) * (16 * k * T * Real.exp (4 * U + 2 * F)) := by rw [hexp]; ring_nf
      _ ≤ Real.exp (-U) * (base.sides i : ℝ) := mul_le_mul_of_nonneg_left (hsmall i) (Real.exp_nonneg _)
      _ ≤ Real.exp (-base.recordBudget) * (base.sides i : ℝ) := by gcongr
      _ ≤ 2 * Real.exp (-base.recordBudget) * (base.sides i : ℝ) := by
        nlinarith [mul_nonneg (Real.exp_nonneg (-base.recordBudget)) (Nat.cast_nonneg (α := ℝ) (base.sides i))]
      _ ≤ (c.sides i : ℝ) := hc.2 i
  have hM : 1 ≤ ((m * a * J : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.mul_ne_zero c.selected_pos.ne' c.auxiliary_pos.ne') c.pending_pos.ne')
  have hMQ : ((m * a * J : ℕ) : ℝ) ≤ Q := by
    have hp : 1 ≤ frame.period := frame.period_pos
    have h := Nat.mul_le_mul_right J (Nat.mul_le_mul_left (m * a) hp)
    simpa only [Nat.mul_one, Q] using (Nat.cast_le (α := ℝ)).mpr h
  obtain ⟨hwide, hstep, hround, hcount⟩ := physical_visit_numerics (fun i => (c.sides i : ℝ))
    hM hMQ hU hF hB hε hδ hεinv hδinv hlarge
  refine ⟨hwide, hstep, hround, ?_⟩
  have hlcm : Nat.lcm (m * a) (m * a * frame.period) = m * a * frame.period :=
    Nat.lcm_eq_right_iff_dvd.mpr (Nat.dvd_mul_right (m * a) frame.period)
  simpa only [hlcm] using hcount

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.ScheduledPhysicalEpochStack
noncomputable section
namespace OAI

section

namespace Erdos3

def physicalEpochBudget (A C : ℕ) (b : ℝ) : ℕ → ℝ
  | 0 => b
  | k + 1 => ((physicalEpochBudget A C b k + 2) ^ C + 2) ^ A

theorem physicalEpochBudget_nonneg (A C : ℕ) {b : ℝ} (hb : 0 ≤ b) (k : ℕ) :
    0 ≤ physicalEpochBudget A C b k := by
  induction k with
  | zero => exact hb
  | succ k ih => simp only [physicalEpochBudget]; positivity

theorem physicalEpochBudget_work_le {A C : ℕ} (hA : 1 ≤ A) {b : ℝ} (hb : 0 ≤ b) (k : ℕ) :
    (physicalEpochBudget A C b k + 2) ^ C ≤ physicalEpochBudget A C b (k + 1) := by
  have hx := physicalEpochBudget_nonneg A C hb k
  have hp : 0 ≤ (physicalEpochBudget A C b k + 2) ^ C := by positivity
  change (physicalEpochBudget A C b k + 2) ^ C ≤ ((physicalEpochBudget A C b k + 2) ^ C + 2) ^ A
  calc
    (physicalEpochBudget A C b k + 2) ^ C ≤ (physicalEpochBudget A C b k + 2) ^ C + 2 := by linarith
    _ = ((physicalEpochBudget A C b k + 2) ^ C + 2) ^ 1 := (pow_one _).symm
    _ ≤ ((physicalEpochBudget A C b k + 2) ^ C + 2) ^ A := pow_le_pow_right₀ (by linarith) hA

theorem physicalEpochBudget_mono {A C : ℕ} (hA : 1 ≤ A) (hC : 1 ≤ C) {b : ℝ} (hb : 0 ≤ b) :
    Monotone (physicalEpochBudget A C b) := by
  apply monotone_nat_of_le_succ
  intro k
  have hx := physicalEpochBudget_nonneg A C hb k
  calc
    physicalEpochBudget A C b k ≤ physicalEpochBudget A C b k + 2 := by linarith
    _ = (physicalEpochBudget A C b k + 2) ^ 1 := (pow_one _).symm
    _ ≤ (physicalEpochBudget A C b k + 2) ^ C := pow_le_pow_right₀ (by linarith) hC
    _ ≤ physicalEpochBudget A C b (k + 1) := physicalEpochBudget_work_le hA hb k

theorem exists_physicalEpochBudget_power (A C s : ℕ) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ b : ℝ, 0 ≤ b → physicalEpochBudget A C b s ≤ (b + 2) ^ K := by
  induction s with
  | zero =>
    refine ⟨2, by omega, ?_⟩
    intro b hb
    simp only [physicalEpochBudget]
    nlinarith
  | succ s ih =>
    obtain ⟨K, _, hK⟩ := ih
    let P : Polynomial ℕ := (((Polynomial.X + 2) ^ K + 2) ^ C + 2) ^ A
    obtain ⟨L, hL, hP⟩ := exists_natPolynomial_fixed_power_budget P
    refine ⟨L, hL, ?_⟩
    intro b hb
    have hx := physicalEpochBudget_nonneg A C hb s
    calc
      physicalEpochBudget A C b (s + 1) ≤ (((b + 2) ^ K + 2) ^ C + 2) ^ A := by
        simp only [physicalEpochBudget]
        gcongr
        exact hK b hb
      _ ≤ (b + 2) ^ L := by simpa [P, Polynomial.eval₂_pow] using hP b hb

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct

universe u v

inductive PhysicalEpochStack {σ : Type u} [Fintype σ] [DecidableEq σ] {bound : ℕ} :
    {s : ℕ} → PhysicalEpochSource.{u, v} σ s bound → Type (max u (v + 1))
  | zero (base : PhysicalEpochSource.{u, v} σ 0 bound) : PhysicalEpochStack base
  | succ {s : ℕ} {base : PhysicalEpochSource.{u, v} σ (s + 1) bound}
      (frame : PhysicalEpochFrame base) (tail : PhysicalEpochStack frame.child) : PhysicalEpochStack base

namespace PhysicalEpochStack

variable {σ : Type u} [Fintype σ] [DecidableEq σ] {bound s : ℕ}
  {base : PhysicalEpochSource.{u, v} σ s bound}

noncomputable def dimensions : {s : ℕ} → {base : PhysicalEpochSource.{u, v} σ s bound} →
    PhysicalEpochStack base → List ℕ
  | _, _, .zero _ => []
  | _, _, .succ frame tail => frame.state.dimension :: dimensions tail

theorem dimensions_length (stack : PhysicalEpochStack base) : stack.dimensions.length = s := by
  induction stack with
  | zero => rfl
  | succ frame tail ih => simp only [dimensions, List.length_cons, ih]

theorem dimensions_bounded (stack : PhysicalEpochStack base) :
    ∀ q ∈ stack.dimensions, q ≤ bound := by
  induction stack with
  | zero => simp [dimensions]
  | succ frame tail ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact frame.state.dimension_le
    · exact ih q hq

inductive Event : {s : ℕ} → {base : PhysicalEpochSource.{u, v} σ s bound} →
    PhysicalEpochStack base → PhysicalEpochStack base → Prop
  | head {s : ℕ} {base : PhysicalEpochSource.{u, v} σ (s + 1) bound}
      {oldFrame newFrame : PhysicalEpochFrame base}
      (record : EpochSymbolRecord base.model base.weights base.adapted base.fixedMap)
      (records : newFrame.state.records = record :: oldFrame.state.records)
      (modulus : oldFrame.modulus ∣ newFrame.modulus)
      (anchor : ∀ i, newFrame.anchor i ≡ oldFrame.anchor i [ZMOD (oldFrame.modulus : ℤ)])
      (oldTail : PhysicalEpochStack oldFrame.child) (newTail : PhysicalEpochStack newFrame.child) :
      Event (.succ oldFrame oldTail) (.succ newFrame newTail)
  | tail {s : ℕ} {base : PhysicalEpochSource.{u, v} σ (s + 1) bound}
      (frame : PhysicalEpochFrame base)
      {oldTail newTail : PhysicalEpochStack frame.child} (event : Event oldTail newTail) :
      Event (.succ frame oldTail) (.succ frame newTail)

theorem Event.to_dimension_event {oldStack newStack : PhysicalEpochStack base}
    (event : Event oldStack newStack) :
    EpochStackEvent bound oldStack.dimensions newStack.dimensions := by
  induction event with
  | @head s base oldFrame newFrame record records modulus anchor oldTail newTail =>
    have hhistory := newFrame.state.history
    rw [records] at hhistory
    have hdrop : newFrame.state.dimension < oldFrame.state.dimension := by
      cases hhistory with
      | cons history drop =>
        change finrank ℚ (epochRecordIntersection newFrame.state.records) < _
        rw [records]
        change finrank ℚ ↥(record.fast ⊓ epochRecordIntersection oldFrame.state.records) < _
        rw [inf_comm record.fast]
        exact drop
    exact EpochStackEvent.head hdrop
      (newTail.dimensions_length.trans oldTail.dimensions_length.symm) newTail.dimensions_bounded
  | tail frame event ih => exact EpochStackEvent.tail ih

theorem Event.rank_lt {oldStack newStack : PhysicalEpochStack base}
    (event : Event oldStack newStack) :
    epochStackRank bound newStack.dimensions < epochStackRank bound oldStack.dimensions :=
  event.to_dimension_event.rank_lt

theorem event_chain_bound (n : ℕ) (states : ℕ → PhysicalEpochStack base)
    (events : ∀ i, i < n → Event (states i) (states (i + 1))) :
    n ≤ (bound + 1) ^ s - 1 := by
  have h := epochEventChain_bound bound n (fun i => (states i).dimensions)
    (states 0).dimensions_bounded (fun i hi => (events i hi).to_dimension_event)
  simpa only [dimensions_length] using h

end PhysicalEpochStack

end Erdos3

end

section

namespace Erdos3.PhysicalEpochStack

universe u v

variable {σ : Type u} [Fintype σ] [DecidableEq σ] {bound s : ℕ}
  {base : PhysicalEpochSource.{u, v} σ s bound}

def RootState (state : PhysicalEpochRecords base) : PhysicalEpochStack base → Prop
  | .zero _ => True
  | .succ frame _ => frame.state = state

def UniformAt (A M : ℕ) (anchor : σ → ℤ) (budget : ℝ) (power : ℕ) :
    {s : ℕ} → {base : PhysicalEpochSource.{u, v} σ s bound} → PhysicalEpochStack base → Prop
  | _, base, .zero _ => base.incomingBudget ≤ budget ∧ base.recordBudget ≤ budget
  | _, base, .succ frame tail =>
    base.incomingBudget ≤ budget ∧ base.recordBudget ≤ budget ∧
    frame.modulus = M ∧ frame.anchor = anchor ∧ frame.work ≤ budget ∧
    (frame.period : ℝ) ≤ Real.exp budget ∧ frame.freezePower ≤ power ∧ frame.eventPower ≤ power ∧
    frame.child.recordBudget = (frame.child.incomingBudget + 2) ^ A ∧
    UniformAt A M anchor budget power tail

theorem UniformAt.mono {A M : ℕ} {anchor : σ → ℤ} {budget budget' : ℝ} {power power' : ℕ}
    {stack : PhysicalEpochStack base} (h : UniformAt A M anchor budget power stack)
    (hbudget : budget ≤ budget') (hpower : power ≤ power') :
    UniformAt A M anchor budget' power' stack := by
  induction stack with
  | zero base => exact ⟨h.1.trans hbudget, h.2.trans hbudget⟩
  | succ frame tail ih =>
    obtain ⟨hincoming, hrecord, hmod, hanchor, hwork, hperiod, hfreeze, hevent, hinflate, htail⟩ := h
    exact ⟨hincoming.trans hbudget, hrecord.trans hbudget, hmod, hanchor, hwork.trans hbudget,
      hperiod.trans (Real.exp_le_exp.mpr hbudget), hfreeze.trans hpower, hevent.trans hpower,
      hinflate, ih htail⟩

end Erdos3.PhysicalEpochStack

end

section

namespace Erdos3.PhysicalEpochStack

universe u v

variable {σ : Type u} [Fintype σ] [DecidableEq σ] {bound s : ℕ}
  {base : PhysicalEpochSource.{u, v} σ s bound}

def AlignedAt (M : ℕ) (anchor : σ → ℤ) :
    {s : ℕ} → {base : PhysicalEpochSource.{u, v} σ s bound} → PhysicalEpochStack base → Prop
  | _, _, .zero _ => True
  | _, _, .succ frame tail =>
    frame.modulus ∣ M ∧
    (∀ i, anchor i ≡ frame.anchor i [ZMOD (frame.modulus : ℤ)]) ∧ AlignedAt M anchor tail

def BudgetedAt (A : ℕ) (budget : ℝ) (power : ℕ) :
    {s : ℕ} → {base : PhysicalEpochSource.{u, v} σ s bound} → PhysicalEpochStack base → Prop
  | _, base, .zero _ => base.recordBudget ≤ budget ∧ (base.incomingBudget + 2) ^ A ≤ base.recordBudget
  | _, base, .succ frame tail =>
    base.recordBudget ≤ budget ∧ (base.incomingBudget + 2) ^ A ≤ base.recordBudget ∧
    frame.work ≤ budget ∧ (frame.period : ℝ) ≤ Real.exp budget ∧
    frame.freezePower ≤ power ∧ frame.eventPower ≤ power ∧ BudgetedAt A budget power tail

theorem UniformAt.aligned {A M : ℕ} {anchor : σ → ℤ} {budget : ℝ} {power : ℕ}
    {stack : PhysicalEpochStack base} (h : UniformAt A M anchor budget power stack) :
    AlignedAt M anchor stack := by
  induction stack with
  | zero => trivial
  | succ frame tail ih =>
    obtain ⟨_, _, hmod, ha, _, _, _, _, _, ht⟩ := h
    exact ⟨hmod ▸ dvd_refl M, fun i => ha ▸ Int.ModEq.refl (frame.anchor i), ih ht⟩

theorem UniformAt.budgeted {A M : ℕ} {anchor : σ → ℤ} {budget : ℝ} {power : ℕ}
    {stack : PhysicalEpochStack base} (h : UniformAt A M anchor budget power stack)
    (hinflate : (base.incomingBudget + 2) ^ A ≤ base.recordBudget) : BudgetedAt A budget power stack := by
  induction stack with
  | zero => exact ⟨h.2, hinflate⟩
  | succ frame tail ih =>
    obtain ⟨_, hr, _, _, hw, hp, hf, he, hi, ht⟩ := h
    exact ⟨hr, hinflate, hw, hp, hf, he, ih ht (le_of_eq hi.symm)⟩

theorem AlignedAt.refine {M N : ℕ} {anchor refined : σ → ℤ}
    {stack : PhysicalEpochStack base} (h : AlignedAt M anchor stack)
    (hMN : M ∣ N) (hanchor : ∀ i, refined i ≡ anchor i [ZMOD (M : ℤ)]) :
    AlignedAt N refined stack := by
  induction stack with
  | zero => trivial
  | succ frame tail ih =>
    obtain ⟨hm, ha, ht⟩ := h
    refine ⟨hm.trans hMN, ?_, ih ht⟩
    intro i
    exact (Int.ModEq.of_dvd (by exact_mod_cast hm) (hanchor i)).trans (ha i)

theorem BudgetedAt.mono {A : ℕ} {budget budget' : ℝ} {power power' : ℕ}
    {stack : PhysicalEpochStack base} (h : BudgetedAt A budget power stack)
    (hb : budget ≤ budget') (hp : power ≤ power') : BudgetedAt A budget' power' stack := by
  induction stack with
  | zero => exact ⟨h.1.trans hb, h.2⟩
  | succ frame tail ih =>
    obtain ⟨hr, hi, hw, hperiod, hf, he, ht⟩ := h
    exact ⟨hr.trans hb, hi, hw.trans hb, hperiod.trans (Real.exp_le_exp.mpr hb),
      hf.trans hp, he.trans hp, ih ht⟩

end Erdos3.PhysicalEpochStack

end

section

namespace Erdos3.PhysicalEpochStack

universe u v

variable {σ : Type u} [Fintype σ] [DecidableEq σ] {bound s : ℕ}
  {base : PhysicalEpochSource.{u, v} σ s bound}

def RootCreatedAt (M : ℕ) (anchor : σ → ℤ) : PhysicalEpochStack base → Prop
  | .zero _ => True
  | .succ frame _ => frame.modulus = M ∧ frame.anchor = anchor

def ScheduledAt (A C : ℕ) (b : ℝ) (depth : ℕ) :
    {s : ℕ} → {base : PhysicalEpochSource.{u, v} σ s bound} → PhysicalEpochStack base → Prop
  | _, base, .zero _ =>
    base.recordBudget ≤ physicalEpochBudget A C b depth ∧
    (base.incomingBudget + 2) ^ A ≤ base.recordBudget
  | _, base, .succ frame tail =>
    base.recordBudget ≤ physicalEpochBudget A C b depth ∧
    (base.incomingBudget + 2) ^ A ≤ base.recordBudget ∧
    frame.work ≤ (physicalEpochBudget A C b depth + 2) ^ C ∧
    (frame.period : ℝ) ≤ Real.exp ((physicalEpochBudget A C b depth + 2) ^ C) ∧
    frame.freezePower ≤ C ∧ frame.eventPower ≤ C ∧ ScheduledAt A C b (depth + 1) tail

theorem ScheduledAt.record_le {A C depth : ℕ} {b : ℝ} {stack : PhysicalEpochStack base}
    (h : ScheduledAt A C b depth stack) : base.recordBudget ≤ physicalEpochBudget A C b depth := by
  cases stack <;> exact h.1

theorem ScheduledAt.inflation {A C depth : ℕ} {b : ℝ} {stack : PhysicalEpochStack base}
    (h : ScheduledAt A C b depth stack) : (base.incomingBudget + 2) ^ A ≤ base.recordBudget := by
  cases stack with
  | zero => exact h.2
  | succ => exact h.2.1

theorem ScheduledAt.budgeted {A C depth : ℕ} {b : ℝ} {stack : PhysicalEpochStack base}
    (h : ScheduledAt A C b depth stack) (hA : 1 ≤ A) (hC : 1 ≤ C) (hb : 0 ≤ b) :
    BudgetedAt A (physicalEpochBudget A C b (depth + s)) C stack := by
  induction stack generalizing depth with
  | zero => exact h
  | @succ s base frame tail ih =>
    obtain ⟨hr, hi, hw, hp, hf, he, ht⟩ := h
    have hmono := physicalEpochBudget_mono hA hC hb
    have hroot : physicalEpochBudget A C b depth ≤ physicalEpochBudget A C b (depth + (s + 1)) :=
      hmono (by omega)
    have hwork : (physicalEpochBudget A C b depth + 2) ^ C ≤
        physicalEpochBudget A C b (depth + (s + 1)) :=
      (physicalEpochBudget_work_le hA hb depth).trans (hmono (by omega))
    refine ⟨hr.trans hroot, hi, hw.trans hwork, hp.trans (Real.exp_le_exp.mpr hwork), hf, he, ?_⟩
    have hidx : depth + 1 + s = depth + (s + 1) := by omega
    simpa only [hidx] using ih ht

end Erdos3.PhysicalEpochStack

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.UniformControlledFrameVisit
noncomputable section
namespace OAI

section

namespace Erdos3

universe u v

theorem exists_uniform_controlled_frame_visit (C : ℕ) :
    ∃ A Kf : ℕ, 1 ≤ A ∧ 2 ≤ Kf ∧
    ∀ {σ : Type u} [Fintype σ] [DecidableEq σ] {s bound m a J : ℕ} {gap U : ℝ}
      {base : PhysicalEpochSource.{u, v} σ (s + 1) bound}
      (frame : PhysicalEpochFrame base) (c : PhysicalEpochComparison base m a J gap),
    c.Controlled → base.recordBudget ≤ U →
    (base.incomingBudget + 2) ^ A ≤ base.recordBudget →
    (frame.child.incomingBudget + 2) ^ A ≤ frame.child.recordBudget →
    frame.work ≤ U → (frame.period : ℝ) ≤ Real.exp U →
    frame.freezePower ≤ C → frame.eventPower ≤ C →
    frame.modulus ∣ m →
    (∀ i, c.anchor i ≡ frame.anchor i [ZMOD (frame.modulus : ℤ)]) →
    (m * a * (m * a * frame.period)).Coprime J →
    (∀ i, ((m * J : ℕ) : ℝ) * Real.exp (5 * U + 2 * (U + 2) ^ Kf + 16) ≤ (base.sides i : ℝ)) →
    (∃ state : PhysicalEpochRecords base,
      (∃ r, state.records = r :: frame.state.records) ∧
      (∀ r ∈ state.records, r.modulus ∣ m * J) ∧ state.dimension < frame.state.dimension) ∨
    ∃ next : PhysicalEpochComparison frame.child m (a * frame.period) J (gap / 4),
      next.Controlled ∧
      (∀ i, c.lower i ≤ next.lower i ∧ next.lower i + next.sides i ≤ c.lower i + c.sides i) ∧
      (∀ i, next.anchor i ≡ c.anchor i [ZMOD (m * a : ℕ)]) ∧
      (∀ i, next.refined i ≡ c.refined i [ZMOD (m * a * J : ℕ)]) := by
  obtain ⟨Ke, _, hprecision⟩ := exists_physical_frame_precision
  obtain ⟨Kf, hKf, hprecision⟩ := hprecision C
  obtain ⟨A, hA, hinflation⟩ := exists_physical_record_inflation Ke C Kf
  refine ⟨A, Kf, hA, hKf, ?_⟩
  intro σ _ _ s bound m a J gap U base frame c hc hrecord hbase hchild hwork hperiod hfreeze hevent hmod hanchor hcop hsource
  have hU : 0 ≤ U := base.incoming_nonneg.trans (base.incoming_le_record.trans hrecord)
  have hwork0 : 0 ≤ frame.work := by linarith [base.incoming_nonneg, frame.incoming_le_work]
  obtain ⟨rho, q, ε, δ, hpq, hfreq, hq, hrho, hrhop, hε, hεhalf, hδ, hδone,
    hεinv, hδinv, hprojection, hfreezing⟩ := hprecision frame c hfreeze
  have hq1 : 1 ≤ q := by linarith [base.incoming_nonneg]
  have hB : (q + frame.eventPower) ^ frame.eventPower ≤ base.recordBudget :=
    ((hinflation base.incomingBudget base.incoming_nonneg).2.2 q hq1 hq frame.eventPower hevent).trans hbase
  have hF : (frame.work + 2) ^ Kf ≤ (U + 2) ^ Kf :=
    pow_le_pow_left₀ (by linarith) (by linarith) Kf
  obtain ⟨hwide, hstep, hround, hcount⟩ := frame.uniform_visit_bounds c hc hrecord hperiod
    (show 0 ≤ (U + 2) ^ Kf by positivity) (hB.trans hrecord) hε hδ
    (hεinv.trans (Real.exp_le_exp.mpr hF)) (hδinv.trans (Real.exp_le_exp.mpr hF)) hsource
  rcases frame.visit c (hmod.trans (Nat.dvd_mul_right m a)) hanchor q rho ε δ
      hpq hfreq hrho hrhop hcop hstep hδ hδone hεhalf hprojection hfreezing hround hcount with he | hn
  · exact Or.inl (frame.extend_records_of_comparison c hc
      (fun r hr => (frame.record_moduli r hr).trans hmod) hB hwide he)
  · obtain ⟨next, hcontained, hside, hnextAnchor, hnextRefined⟩ := hn
    have hc' := frame.child_comparison_controlled c next hc hfreeze
      ((hinflation frame.child.incomingBudget frame.child.incoming_nonneg).1.trans hchild)
      ((hinflation frame.child.incomingBudget frame.child.incoming_nonneg).2.1.trans hchild)
      hδ hδinv (fun i => (hside i).1)
    exact Or.inr ⟨next, hc', hcontained, hnextAnchor, hnextRefined⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.SpatialFrameSlopeBudget
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators

variable {G J X : Type*} [Fintype G] [Fintype J] [Fintype X]

theorem narrowSpatial_frame_slope_bound
    {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : ξ ≤ 1)
    (N : X → ℕ) (hN : ∀ x, 0 < N x)
    (v : Option (G ⊕ J) × X → ℤ)
    (hv : v ∈ rectangularWeightIndices 0 (narrowTrimmedSpatialWidths W τ ξ N) 1)
    (k : G ⊕ J) (x : X) :
    |(v (some k, x) : ℝ)| ≤ τ * (N x : ℝ) / (8 * (1 + W)) := by
  have h := (rectangularWeightIndices_zero_bound _ hv (some k, x)).trans
    (narrowTrimmedSpatialWidths_le hW hτ hξ N hN (some k, x))
  simpa only [trimmedSpatialWidths, centeredSpatialWidths, one_mul, mul_div_assoc] using h

theorem narrowSpatial_frame_slope_sum
    {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : ξ ≤ 1)
    (N : X → ℕ) (hN : ∀ x, 0 < N x)
    (T : G ⊕ J → ℝ) (hT : ∀ k, 0 ≤ T k) (hsum : ∑ k, T k ≤ W)
    (v : Option (G ⊕ J) × X → ℤ)
    (hv : v ∈ rectangularWeightIndices 0 (narrowTrimmedSpatialWidths W τ ξ N) 1)
    (x : X) :
    (∑ k, |(v (some k, x) : ℝ)| * T k) ≤ τ * (N x : ℝ) / 8 := by
  have hden : 0 < 8 * (1 + W) := by positivity
  have hcoef : 0 ≤ τ * (N x : ℝ) / (8 * (1 + W)) := by positivity
  calc
    _ ≤ ∑ k, (τ * (N x : ℝ) / (8 * (1 + W))) * T k :=
      Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right
        (narrowSpatial_frame_slope_bound hW hτ hξ N hN v hv k x) (hT k))
    _ = (τ * (N x : ℝ) / (8 * (1 + W))) * ∑ k, T k :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (τ * (N x : ℝ) / (8 * (1 + W))) * (1 + W) :=
      mul_le_mul_of_nonneg_left (hsum.trans (by linarith)) hcoef
    _ = τ * (N x : ℝ) / 8 := by
      have hw : 1 + W ≠ 0 := by positivity
      field_simp

theorem narrowSpatial_frame_normalized_slope_sum
    {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : ξ ≤ 1)
    (N : X → ℕ) (hN : ∀ x, 0 < N x)
    (T : G ⊕ J → ℝ) (hT : ∀ k, 0 ≤ T k) (hsum : ∑ k, T k ≤ W)
    (v : Option (G ⊕ J) × X → ℤ)
    (hv : v ∈ rectangularWeightIndices 0 (narrowTrimmedSpatialWidths W τ ξ N) 1)
    (x : X) :
    (∑ k, |(v (some k, x) : ℝ) / (N x : ℝ)| * T k) ≤ τ / 8 := by
  have hn : (0 : ℝ) < N x := by exact_mod_cast hN x
  have h := narrowSpatial_frame_slope_sum hW hτ hξ N hN T hT hsum v hv x
  have hd : (∑ k, |(v (some k, x) : ℝ)| * T k) / (N x : ℝ) ≤ τ / 8 := by
    apply (div_le_iff₀ hn).mpr
    nlinarith
  calc
    _ = (∑ k, |(v (some k, x) : ℝ)| * T k) / (N x : ℝ) := by
      simp only [abs_div, abs_of_pos hn, div_mul_eq_mul_div, Finset.sum_div]
    _ ≤ τ / 8 := hd

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.NarrowSpatialSiteVariation
noncomputable section
namespace OAI

section

namespace Erdos3
open BooleanCubeKernel
open scoped BigOperators

theorem jointIntegerPhysicalSite_normalized_dist_of_slope_sum
    {K X : Type*} [Fintype K] [Fintype X]
    (N : X → ℕ) (T : K → ℝ) (a : X → ℤ) (frame : Option K × X → ℤ)
    (u v : K → ℤ) {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hslope : ∀ x, (∑ k, |(frame (some k, x) : ℝ) / N x| * T k) ≤ C)
    (hcell : ∀ k, |(u k : ℝ) - (v k : ℝ)| ≤ T k * δ) :
    dist (fun x => (jointIntegerPhysicalSite u (a, frame) x : ℝ) / N x)
      (fun x => (jointIntegerPhysicalSite v (a, frame) x : ℝ) / N x) ≤ C * δ := by
  apply (dist_pi_le_iff (mul_nonneg hC hδ)).mpr
  intro x
  rw [Real.dist_eq]
  have hraw : (jointIntegerPhysicalSite u (a, frame) x : ℝ) -
      (jointIntegerPhysicalSite v (a, frame) x : ℝ) =
      ∑ k, ((u k : ℝ) - (v k : ℝ)) * (frame (some k, x) : ℝ) := by
    calc
      _ = (∑ k, (u k : ℝ) * (frame (some k, x) : ℝ)) -
          ∑ k, (v k : ℝ) * (frame (some k, x) : ℝ) := by
        simp only [jointIntegerPhysicalSite, Pi.add_apply, integerPhysicalSite,
          Int.cast_add, Int.cast_sum, Int.cast_mul]
        ring
      _ = _ := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro k _
        ring
  have heq : (jointIntegerPhysicalSite u (a, frame) x : ℝ) / N x -
      (jointIntegerPhysicalSite v (a, frame) x : ℝ) / N x =
      ∑ k, ((u k : ℝ) - (v k : ℝ)) * ((frame (some k, x) : ℝ) / N x) := by
    rw [← sub_div, hraw, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [heq]
  calc
    _ ≤ ∑ k, |((u k : ℝ) - (v k : ℝ)) * ((frame (some k, x) : ℝ) / N x)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, (T k * δ) * |(frame (some k, x) : ℝ) / N x| := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hcell k) (abs_nonneg _)
    _ = (∑ k, |(frame (some k, x) : ℝ) / N x| * T k) * δ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hslope x) hδ

theorem narrowSpatial_jointPhysicalSite_normalized_dist
    {G J X : Type*} [Fintype G] [Fintype J] [Fintype X]
    {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : ξ ≤ 1)
    (N : X → ℕ) (hN : ∀ x, 0 < N x)
    (T : G ⊕ J → ℝ) (hT : ∀ k, 0 ≤ T k) (hsum : ∑ k, T k ≤ W)
    (a : X → ℤ) (frame : Option (G ⊕ J) × X → ℤ)
    (hframe : frame ∈ rectangularWeightIndices 0 (narrowTrimmedSpatialWidths W τ ξ N) 1)
    (u v : G ⊕ J → ℤ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hcell : ∀ k, |(u k : ℝ) - (v k : ℝ)| ≤ T k * δ) :
    dist (fun x => (jointIntegerPhysicalSite u (a, frame) x : ℝ) / N x)
      (fun x => (jointIntegerPhysicalSite v (a, frame) x : ℝ) / N x) ≤ τ * δ / 8 := by
  have h := jointIntegerPhysicalSite_normalized_dist_of_slope_sum N T a frame u v
    (by positivity : 0 ≤ τ / 8) hδ
    (narrowSpatial_frame_normalized_slope_sum hW hτ hξ N hN T hT hsum frame hframe) hcell
  simpa only [div_mul_eq_mul_div] using h

theorem narrowSpatial_jointPhysicalSite_normalized_dist_le_cell
    {G J X : Type*} [Fintype G] [Fintype J] [Fintype X]
    {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hξ : ξ ≤ 1)
    (N : X → ℕ) (hN : ∀ x, 0 < N x)
    (T : G ⊕ J → ℝ) (hT : ∀ k, 0 ≤ T k) (hsum : ∑ k, T k ≤ W)
    (a : X → ℤ) (frame : Option (G ⊕ J) × X → ℤ)
    (hframe : frame ∈ rectangularWeightIndices 0 (narrowTrimmedSpatialWidths W τ ξ N) 1)
    (u v : G ⊕ J → ℤ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hcell : ∀ k, |(u k : ℝ) - (v k : ℝ)| ≤ T k * δ) :
    dist (fun x => (jointIntegerPhysicalSite u (a, frame) x : ℝ) / N x)
      (fun x => (jointIntegerPhysicalSite v (a, frame) x : ℝ) / N x) ≤ δ := by
  apply (narrowSpatial_jointPhysicalSite_normalized_dist hW hτ hξ N hN T hT hsum
    a frame hframe u v hδ hcell).trans
  have h := mul_le_mul_of_nonneg_right hτ1 hδ
  nlinarith

end Erdos3

end

end OAI
end

