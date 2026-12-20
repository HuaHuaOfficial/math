import Conjectures.Erdos.ProgressionsPort.G0028
import Conjectures.Erdos.ProgressionsPort.G0029

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Nilpotent.BCHQuotientLocalIsometry
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped TensorProduct

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

local notation "E" => ℝ ⊗[ℚ] L
local notation "G" => NilpotentLieBCHGroup E s (realification_lowerCentralSeries_eq_bot hnil)

section Topology

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem exists_compact_realification_representatives (e : Basis ι ℚ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l)
    (hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ) :
    ∃ C : Set G, IsCompact C ∧
      ∀ g : G, ∃ c ∈ C, ∃ γ ∈ Γ.map NilpotentLieBCHGroup.realificationHom, g = c * γ := by
  let : FiniteDimensional ℝ E := (e.baseChange ℝ).finiteDimensional_of_finite
  let H : ℕ → Subgroup G := fun n => NilpotentLieBCHGroup.subgroup
    (show LieIdeal ℚ E from LieModule.lowerCentralSeries ℚ E E n).toLieSubalgebra
  have hzero : H 0 = ⊤ := by
    ext g
    change (g.coord ∈ LieModule.lowerCentralSeries ℚ E E 0) ↔ g ∈ (⊤ : Subgroup G)
    simp
  have hterminal : H s = ⊥ := by
    ext g
    change (g.coord ∈ LieModule.lowerCentralSeries ℚ E E s) ↔ g = 1
    rw [realification_lowerCentralSeries_eq_bot hnil, LieSubmodule.mem_bot]
    exact ⟨fun h => NilpotentLieBCHGroup.ext h, fun h => congrArg NilpotentLieBCHGroup.coord h⟩
  apply exists_compact_representatives_of_reductions (Γ.map NilpotentLieBCHGroup.realificationHom)
    H s hzero hterminal
  intro i _
  obtain ⟨K, hK, hreduce⟩ := exists_realification_layer_reduction e Γ l hl hinner i
  exact ⟨K, hK, fun g hg => hreduce g hg⟩

theorem compactSpace_realification_quotient (e : Basis ι ℚ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l)
    (hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ) :
    CompactSpace (G ⧸ Γ.map NilpotentLieBCHGroup.realificationHom) := by
  obtain ⟨C, hC, hrep⟩ := exists_compact_realification_representatives e Γ l hl hinner
  exact compactSpace_quotient_of_representatives _ hC hrep

end Topology

theorem exists_realification_cocompact_lattice (e : Basis ι ℚ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l)
    (hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (houter : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l) :
    ∃ τ : TopologicalSpace E,
      letI := τ
      IsTopologicalAddGroup E ∧ ContinuousSMul ℝ E ∧ T2Space E ∧
      IsTopologicalGroup G ∧ ConnectedSpace G ∧ SimplyConnectedSpace G ∧
      IsClosed (Γ.map NilpotentLieBCHGroup.realificationHom : Set G) ∧
      IsDiscrete (Γ.map NilpotentLieBCHGroup.realificationHom : Set G) ∧
      CompactSpace (G ⧸ Γ.map NilpotentLieBCHGroup.realificationHom) := by
  obtain ⟨τ, hA, hS, hT, hG, hC, hSC, hclosed, hdiscrete⟩ :=
    exists_realification_topology_of_grid e Γ l hl houter
  let : TopologicalSpace E := τ
  let : IsTopologicalAddGroup E := hA
  let : ContinuousSMul ℝ E := hS
  let : T2Space E := hT
  exact ⟨τ, hA, hS, hT, hG, hC, hSC, hclosed, hdiscrete,
    compactSpace_realification_quotient e Γ l hl hinner⟩

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct Manifold ContDiff

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

local notation "E" => ℝ ⊗[ℚ] L
local notation "G" => NilpotentLieBCHGroup E s (realification_lowerCentralSeries_eq_bot hnil)

section Topology

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem isCoveringMap_realification_quotient (e : Basis ι ℚ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l)
    (houter : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l) :
    IsCoveringMap (QuotientGroup.mk : G → G ⧸ Γ.map NilpotentLieBCHGroup.realificationHom) := by
  let : FiniteDimensional ℝ E := (e.baseChange ℝ).finiteDimensional_of_finite
  exact ((Γ.map NilpotentLieBCHGroup.realificationHom).isQuotientCoveringMap
    (NilpotentLieBCHGroup.realification_subgroup_closed_discrete e Γ l hl houter).2).isCoveringMap

end Topology

theorem exists_realification_lieGroup_lattice (e : Basis ι ℚ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l)
    (hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (houter : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l) :
    ∃ τ : TopologicalSpace E,
      letI := τ
      ∃ c : ChartedSpace (ι → ℝ) G,
        letI := c
        IsTopologicalAddGroup E ∧ ContinuousSMul ℝ E ∧ T2Space E ∧
        LieGroup 𝓘(ℝ, ι → ℝ) ω G ∧ IsTopologicalGroup G ∧
        ConnectedSpace G ∧ SimplyConnectedSpace G ∧ SecondCountableTopology G ∧
        Group.IsNilpotent G ∧ Group.nilpotencyClass G ≤ s ∧
        IsClosed (Γ.map NilpotentLieBCHGroup.realificationHom : Set G) ∧
        IsDiscrete (Γ.map NilpotentLieBCHGroup.realificationHom : Set G) ∧
        CompactSpace (G ⧸ Γ.map NilpotentLieBCHGroup.realificationHom) ∧
        IsCoveringMap (QuotientGroup.mk : G → G ⧸ Γ.map NilpotentLieBCHGroup.realificationHom) := by
  obtain ⟨τ, hA, hS, hT, hG, hC, hSC, hclosed, hdiscrete, hcompact⟩ :=
    exists_realification_cocompact_lattice e Γ l hl hinner houter
  let : TopologicalSpace E := τ
  let : IsTopologicalAddGroup E := hA
  let : ContinuousSMul ℝ E := hS
  let : T2Space E := hT
  refine ⟨τ, NilpotentLieBCHGroup.basisChartedSpace (e.baseChange ℝ),
    hA, hS, hT, NilpotentLieBCHGroup.lieGroup_basis (e.baseChange ℝ) ω,
    hG, hC, hSC, ?_, NilpotentLieBCHGroup.isNilpotentGroup,
    NilpotentLieBCHGroup.nilpotencyClass_le, hclosed, hdiscrete, hcompact, ?_⟩
  · exact (NilpotentLieBCHGroup.basisHomeomorph (e.baseChange ℝ)).secondCountableTopology
  · exact isCoveringMap_realification_quotient e Γ l hl houter

end Erdos3

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module _root_.Set

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

@[instance_reducible]
noncomputable def quotientMetricSpace (e : Basis ι ℝ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
    (hΓ : IsClosed (Γ : Set (NilpotentLieBCHGroup L s hnil))) :
    MetricSpace (NilpotentLieBCHGroup L s hnil ⧸ Γ) := by
  letI : FiniteDimensional ℝ L := e.finiteDimensional_of_finite
  letI := rightMetricSpace (hnil := hnil) e
  letI := rightMetricSpace_isIsometricSMul (hnil := hnil) e
  exact rightCosetMetricSpace Γ hΓ

theorem quotientMetricSpace_topology (e : Basis ι ℝ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
    (hΓ : IsClosed (Γ : Set (NilpotentLieBCHGroup L s hnil))) :
    (quotientMetricSpace e Γ hΓ).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (NilpotentLieBCHGroup L s hnil ⧸ Γ)) := rfl

theorem quotientMetricSpace_edist_mk (e : Basis ι ℝ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
    (hΓ : IsClosed (Γ : Set (NilpotentLieBCHGroup L s hnil)))
    (x y : NilpotentLieBCHGroup L s hnil) :
    letI := rightMetricSpace (hnil := hnil) e
    letI := quotientMetricSpace e Γ hΓ
    edist (QuotientGroup.mk x : _ ⧸ Γ) (QuotientGroup.mk y) = ⨅ γ : Γ, edist x (y * γ) := rfl

theorem quotientMetricSpace_lipschitz_mk (e : Basis ι ℝ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
    (hΓ : IsClosed (Γ : Set (NilpotentLieBCHGroup L s hnil))) :
    letI := rightMetricSpace (hnil := hnil) e
    letI := quotientMetricSpace e Γ hΓ
    LipschitzWith 1 (QuotientGroup.mk : NilpotentLieBCHGroup L s hnil → _ ⧸ Γ) := by
  let : FiniteDimensional ℝ L := e.finiteDimensional_of_finite
  let := rightMetricSpace (hnil := hnil) e
  let := rightMetricSpace_isIsometricSMul (hnil := hnil) e
  exact rightCosetMetricSpace_lipschitz_mk Γ hΓ

end Erdos3.NilpotentLieBCHGroup

namespace Erdos3

open Module
open scoped TensorProduct

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

local notation "G" => NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)

@[instance_reducible]
noncomputable def realificationQuotientMetricSpace (e : Basis ι ℚ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l)
    (houter : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l) :
    MetricSpace (G ⧸ Γ.map NilpotentLieBCHGroup.realificationHom) :=
  NilpotentLieBCHGroup.quotientMetricSpace (e.baseChange ℝ)
    (Γ.map NilpotentLieBCHGroup.realificationHom)
    (NilpotentLieBCHGroup.realification_subgroup_closed_discrete e Γ l hl houter).1

theorem realificationQuotientMetricSpace_topology (e : Basis ι ℚ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l)
    (houter : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l) :
    (realificationQuotientMetricSpace e Γ l hl houter).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (G ⧸ Γ.map NilpotentLieBCHGroup.realificationHom)) := rfl

theorem realificationQuotientMetricSpace_compact (e : Basis ι ℚ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l)
    (hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (houter : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l) :
    letI := realificationQuotientMetricSpace e Γ l hl houter
    CompactSpace (G ⧸ Γ.map NilpotentLieBCHGroup.realificationHom) :=
  compactSpace_realification_quotient e Γ l hl hinner

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct

variable {ι κ L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]

noncomputable def realificationLieHom (φ : L →ₗ⁅ℚ⁆ M) :
    (ℝ ⊗[ℚ] L) →ₗ⁅ℝ⁆ (ℝ ⊗[ℚ] M) where
  toLinearMap := φ.toLinearMap.baseChange ℝ
  map_lie' {x y} := (LieAlgebra.ExtendScalars.map (AlgHom.id ℚ ℝ) φ).map_lie x y

@[simp] theorem realificationLieHom_tmul (φ : L →ₗ⁅ℚ⁆ M) (a : ℝ) (x : L) :
    realificationLieHom φ (a ⊗ₜ[ℚ] x) = a ⊗ₜ[ℚ] φ x := rfl

theorem realificationLieHom_inclusion (φ : L →ₗ⁅ℚ⁆ M) (x : L) :
    realificationLieHom φ (rationalLieInclusion x) = rationalLieInclusion (φ x) := rfl

theorem realificationLieHom_basis (e : Basis ι ℚ L) (f : Basis κ ℚ M)
    (φ : L →ₗ⁅ℚ⁆ M) (k : κ) (i : ι) :
    (f.baseChange ℝ).repr (realificationLieHom φ ((e.baseChange ℝ) i)) k =
      (f.repr (φ (e i)) k : ℝ) := by
  simp only [Basis.baseChange_apply, realificationLieHom_tmul, Basis.baseChange_repr_tmul]
  simp [Algebra.smul_def]

namespace NilpotentLieBCHGroup

variable {s t : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}
  {hM : LieModule.lowerCentralSeries ℚ M M t = ⊥}

noncomputable def realificationMap (φ : L →ₗ⁅ℚ⁆ M) :
    NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil) →*
      NilpotentLieBCHGroup (ℝ ⊗[ℚ] M) t (realification_lowerCentralSeries_eq_bot hM) :=
  mapReal (realificationLieHom φ)

@[simp] theorem realificationMap_coord (φ : L →ₗ⁅ℚ⁆ M)
    (g : NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)) :
    (realificationMap (hnil := hnil) (hM := hM) φ g).coord = realificationLieHom φ g.coord := rfl

theorem realificationMap_realificationHom_ofSteps (φ : L →ₗ⁅ℚ⁆ M)
    (g : NilpotentLieBCHGroup L s hnil) :
    realificationMap (hnil := hnil) (hM := hM) φ (realificationHom g) =
      realificationHom (mapOfSteps (hM := hM) φ g) := by
  apply ext
  rfl

theorem realificationMap_realificationHom
    {hM : LieModule.lowerCentralSeries ℚ M M s = ⊥}
    (φ : L →ₗ⁅ℚ⁆ M) (g : NilpotentLieBCHGroup L s hnil) :
    realificationMap (hnil := hnil) (hM := hM) φ (realificationHom g) =
      realificationHom (map (hM := hM) φ g) := by
  apply ext
  rfl

theorem realificationMap_subgroup (φ : L →ₗ⁅ℚ⁆ M)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
    (Λ : Subgroup (NilpotentLieBCHGroup M t hM)) (hφ : Γ ≤ Λ.comap (mapOfSteps φ)) :
    Γ.map realificationHom ≤ (Λ.map realificationHom).comap
      (realificationMap (hnil := hnil) (hM := hM) φ) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
  change realificationMap (hnil := hnil) (hM := hM) φ (realificationHom y) ∈ Λ.map realificationHom
  rw [realificationMap_realificationHom_ofSteps (hM := hM)]
  exact Subgroup.mem_map.mpr ⟨mapOfSteps φ y, hφ hy, rfl⟩

end NilpotentLieBCHGroup
end Erdos3

end

section

namespace Erdos3

open scoped NNReal

def coordinateLipschitzBound (m n : ℕ) (B : ℝ≥0) : ℝ≥0 :=
  ((m : ℝ≥0) + n + 1) * (B + 1)

theorem coordinateLipschitzBound_pos (m n : ℕ) (B : ℝ≥0) :
    0 < coordinateLipschitzBound m n B := by
  unfold coordinateLipschitzBound
  positivity

theorem coordinateLipschitzBound_le_exp (m n : ℕ) (B : ℝ≥0) {p : ℝ}
    (hp : 0 ≤ p) (hm : (m : ℝ) ≤ p) (hn : (n : ℝ) ≤ p)
    (hB : (B : ℝ) ≤ Real.exp p) :
    (coordinateLipschitzBound m n B : ℝ) ≤ Real.exp ((p + 2) ^ 2) := by
  have hdim : (m : ℝ) + n + 1 ≤ Real.exp (2 * p) := by
    linarith [Real.add_one_le_exp (2 * p)]
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hheight : (B : ℝ) + 1 ≤ Real.exp (p + 1) := by
    calc
      _ ≤ Real.exp p * 2 := by linarith [Real.one_le_exp_iff.mpr hp]
      _ ≤ Real.exp p * Real.exp 1 := mul_le_mul_of_nonneg_left htwo (Real.exp_nonneg _)
      _ = Real.exp (p + 1) := (Real.exp_add _ _).symm
  change ((m : ℝ) + n + 1) * ((B : ℝ) + 1) ≤ _
  calc
    _ ≤ Real.exp (2 * p) * Real.exp (p + 1) :=
      mul_le_mul hdim hheight (by positivity) (Real.exp_nonneg _)
    _ = Real.exp (3 * p + 1) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp ((p + 2) ^ 2) := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg p])

namespace NilpotentLieBCHGroup

open Module

variable {ι κ L M : Type*} [Fintype ι] [Fintype κ]
  [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L] [IsScalarTower ℚ ℝ L]
  [LieRing M] [LieAlgebra ℚ M] [LieAlgebra ℝ M] [IsScalarTower ℚ ℝ M]
  [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul ℝ M] [T2Space M]
  {s t : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}
  {hM : LieModule.lowerCentralSeries ℚ M M t = ⊥}

variable (e : Basis ι ℝ L) (f : Basis κ ℝ M) (φ : L →ₗ⁅ℝ⁆ M)

theorem lipschitz_mapReal_of_entry_bound (B : ℝ≥0)
    (hφ : ∀ k i, |f.repr (φ (e i)) k| ≤ B) :
    letI := rightMetricSpace (hnil := hnil) e
    letI := rightMetricSpace (hnil := hM) f
    LipschitzWith (coordinateLipschitzBound (Fintype.card κ) (Fintype.card ι) B)
      (mapReal (hnil := hnil) (hM := hM) φ) := by
  apply lipschitz_mapReal_of_coordinate_bound e f φ (coordinateLipschitzBound_pos _ _ _)
  intro w
  exact basisCoordinateMap_L2_bound e f φ.toLinearMap B B.coe_nonneg hφ w

theorem lipschitz_mapReal_of_rational_height (A : κ → ι → ℚ) (H : ℕ)
    (hA : ∀ k i, f.repr (φ (e i)) k = (A k i : ℝ))
    (hH : ∀ k i, RationalHeightLE (A k i) H) :
    letI := rightMetricSpace (hnil := hnil) e
    letI := rightMetricSpace (hnil := hM) f
    LipschitzWith (coordinateLipschitzBound (Fintype.card κ) (Fintype.card ι) H)
      (mapReal (hnil := hnil) (hM := hM) φ) := by
  apply lipschitz_mapReal_of_entry_bound e f φ H
  intro k i
  rw [hA]
  exact (hH k i).abs_real_le

theorem exists_mapReal_lipschitz_exp_bound (B : ℝ≥0) {p : ℝ}
    (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hB : (B : ℝ) ≤ Real.exp p) (hφ : ∀ k i, |f.repr (φ (e i)) k| ≤ B) :
    letI := rightMetricSpace (hnil := hnil) e
    letI := rightMetricSpace (hnil := hM) f
    ∃ C : ℝ≥0, 0 < C ∧ (C : ℝ) ≤ Real.exp ((p + 2) ^ 2) ∧
      LipschitzWith C (mapReal (hnil := hnil) (hM := hM) φ) := by
  exact ⟨coordinateLipschitzBound (Fintype.card κ) (Fintype.card ι) B,
    coordinateLipschitzBound_pos _ _ _, coordinateLipschitzBound_le_exp _ _ B hp hκ hι hB,
    lipschitz_mapReal_of_entry_bound e f φ B hφ⟩

variable (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
  (Λ : Subgroup (NilpotentLieBCHGroup M t hM))
  (hΓ : IsClosed (Γ : Set (NilpotentLieBCHGroup L s hnil)))
  (hΛ : IsClosed (Λ : Set (NilpotentLieBCHGroup M t hM)))
  (hmap : Γ ≤ Λ.comap (mapReal φ))

theorem lipschitz_quotient_mapReal_of_entry_bound (B : ℝ≥0)
    (hφ : ∀ k i, |f.repr (φ (e i)) k| ≤ B) :
    letI := quotientMetricSpace e Γ hΓ
    letI := quotientMetricSpace f Λ hΛ
    LipschitzWith (coordinateLipschitzBound (Fintype.card κ) (Fintype.card ι) B)
      (cosetMap Γ Λ (mapReal φ) hmap) := by
  let : FiniteDimensional ℝ L := e.finiteDimensional_of_finite
  let : FiniteDimensional ℝ M := f.finiteDimensional_of_finite
  let := rightMetricSpace (hnil := hnil) e
  let := rightMetricSpace (hnil := hM) f
  let := rightMetricSpace_isIsometricSMul (hnil := hnil) e
  let := rightMetricSpace_isIsometricSMul (hnil := hM) f
  exact lipschitz_cosetMap Γ Λ hΓ hΛ (mapReal φ) hmap
    (lipschitz_mapReal_of_entry_bound e f φ B hφ)

theorem exists_quotient_mapReal_lipschitz_exp_bound (B : ℝ≥0) {p : ℝ}
    (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hB : (B : ℝ) ≤ Real.exp p) (hφ : ∀ k i, |f.repr (φ (e i)) k| ≤ B) :
    letI := quotientMetricSpace e Γ hΓ
    letI := quotientMetricSpace f Λ hΛ
    ∃ C : ℝ≥0, 0 < C ∧ (C : ℝ) ≤ Real.exp ((p + 2) ^ 2) ∧
      LipschitzWith C (cosetMap Γ Λ (mapReal φ) hmap) := by
  exact ⟨coordinateLipschitzBound (Fintype.card κ) (Fintype.card ι) B,
    coordinateLipschitzBound_pos _ _ _, coordinateLipschitzBound_le_exp _ _ B hp hκ hι hB,
    lipschitz_quotient_mapReal_of_entry_bound e f φ Γ Λ hΓ hΛ hmap B hφ⟩

end NilpotentLieBCHGroup

end Erdos3

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped NNReal

section Distance

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

noncomputable def basisRiemannianDist (e : Basis ι ℝ L) (x y : NilpotentLieBCHGroup L s hnil) : ℝ :=
  letI := rightMetricSpace (hnil := hnil) e
  dist x y

noncomputable def basisQuotientDist (e : Basis ι ℝ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
    (hΓ : IsClosed (Γ : Set (NilpotentLieBCHGroup L s hnil))) (x y : _ ⧸ Γ) : ℝ :=
  letI := quotientMetricSpace e Γ hΓ
  dist x y

end Distance

section Map

variable {ι κ L M : Type*} [Fintype ι] [Fintype κ]
  [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L] [IsScalarTower ℚ ℝ L]
  [LieRing M] [LieAlgebra ℚ M] [LieAlgebra ℝ M] [IsScalarTower ℚ ℝ M]
  [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul ℝ M] [T2Space M]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}
  {hM : LieModule.lowerCentralSeries ℚ M M s = ⊥}

theorem basisRiemannianDist_mapReal_le (e : Basis ι ℝ L) (f : Basis κ ℝ M)
    (φ : L →ₗ⁅ℝ⁆ M) (B : ℝ≥0) (hφ : ∀ k i, |f.repr (φ (e i)) k| ≤ B)
    (x y : NilpotentLieBCHGroup L s hnil) :
    basisRiemannianDist f (mapReal (hM := hM) φ x) (mapReal (hM := hM) φ y) ≤
      coordinateLipschitzBound (Fintype.card κ) (Fintype.card ι) B * basisRiemannianDist e x y := by
  let := rightMetricSpace (hnil := hnil) e
  let := rightMetricSpace (hnil := hM) f
  exact (lipschitz_mapReal_of_entry_bound e f φ B hφ).dist_le_mul x y

theorem basisQuotientDist_mapReal_le (e : Basis ι ℝ L) (f : Basis κ ℝ M)
    (φ : L →ₗ⁅ℝ⁆ M) (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
    (Λ : Subgroup (NilpotentLieBCHGroup M s hM))
    (hΓ : IsClosed (Γ : Set (NilpotentLieBCHGroup L s hnil)))
    (hΛ : IsClosed (Λ : Set (NilpotentLieBCHGroup M s hM)))
    (hmap : Γ ≤ Λ.comap (mapReal φ)) (B : ℝ≥0) (hφ : ∀ k i, |f.repr (φ (e i)) k| ≤ B)
    (x y : _ ⧸ Γ) :
    basisQuotientDist f Λ hΛ (cosetMap Γ Λ (mapReal φ) hmap x) (cosetMap Γ Λ (mapReal φ) hmap y) ≤
      coordinateLipschitzBound (Fintype.card κ) (Fintype.card ι) B * basisQuotientDist e Γ hΓ x y := by
  let := quotientMetricSpace e Γ hΓ
  let := quotientMetricSpace f Λ hΛ
  exact (lipschitz_quotient_mapReal_of_entry_bound e f φ Γ Λ hΓ hΛ hmap B hφ).dist_le_mul x y

end Map

section BasisChange

variable {ι κ L : Type*} [Fintype ι] [Fintype κ]
  [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L] [IsScalarTower ℚ ℝ L]
  [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

omit [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L] in
@[simp] theorem mapReal_id (x : NilpotentLieBCHGroup L s hnil) :
    mapReal (hM := hnil) (LieHom.id : L →ₗ⁅ℝ⁆ L) x = x := rfl

theorem basisRiemannianDist_change_le (e : Basis ι ℝ L) (f : Basis κ ℝ L)
    (B : ℝ≥0) (hB : ∀ k i, |f.repr (e i) k| ≤ B) (x y : NilpotentLieBCHGroup L s hnil) :
    basisRiemannianDist f x y ≤
      coordinateLipschitzBound (Fintype.card κ) (Fintype.card ι) B * basisRiemannianDist e x y := by
  simpa only [mapReal_id] using
    basisRiemannianDist_mapReal_le (hM := hnil) e f LieHom.id B hB x y

theorem basisRiemannianDist_compare (e : Basis ι ℝ L) (f : Basis κ ℝ L)
    (B D : ℝ≥0) (hB : ∀ k i, |f.repr (e i) k| ≤ B) (hD : ∀ i k, |e.repr (f k) i| ≤ D)
    (x y : NilpotentLieBCHGroup L s hnil) :
    basisRiemannianDist f x y ≤
        coordinateLipschitzBound (Fintype.card κ) (Fintype.card ι) B * basisRiemannianDist e x y ∧
      basisRiemannianDist e x y ≤
        coordinateLipschitzBound (Fintype.card ι) (Fintype.card κ) D * basisRiemannianDist f x y :=
  ⟨basisRiemannianDist_change_le e f B hB x y, basisRiemannianDist_change_le f e D hD x y⟩

theorem basisRiemannianDist_exp_change_le (e : Basis ι ℝ L) (f : Basis κ ℝ L)
    (B : ℝ≥0) {p : ℝ} (hp : 0 ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hBp : (B : ℝ) ≤ Real.exp p) (hB : ∀ k i, |f.repr (e i) k| ≤ B)
    (x y : NilpotentLieBCHGroup L s hnil) :
    basisRiemannianDist f x y ≤ Real.exp ((p + 2) ^ 2) * basisRiemannianDist e x y := by
  let := rightMetricSpace (hnil := hnil) e
  have hn : 0 ≤ basisRiemannianDist e x y := dist_nonneg
  exact (basisRiemannianDist_change_le e f B hB x y).trans
    (mul_le_mul_of_nonneg_right (coordinateLipschitzBound_le_exp _ _ B hp hκ hι hBp) hn)

theorem basisRiemannianDist_exp_compare (e : Basis ι ℝ L) (f : Basis κ ℝ L)
    (B : ℝ≥0) {p : ℝ} (hp : 0 ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hBp : (B : ℝ) ≤ Real.exp p)
    (hB : ∀ k i, |f.repr (e i) k| ≤ B) (hD : ∀ i k, |e.repr (f k) i| ≤ B)
    (x y : NilpotentLieBCHGroup L s hnil) :
    basisRiemannianDist f x y ≤ Real.exp ((p + 2) ^ 2) * basisRiemannianDist e x y ∧
      basisRiemannianDist e x y ≤ Real.exp ((p + 2) ^ 2) * basisRiemannianDist f x y :=
  ⟨basisRiemannianDist_exp_change_le e f B hp hι hκ hBp hB x y,
    basisRiemannianDist_exp_change_le f e B hp hκ hι hBp hD x y⟩

theorem basisQuotientDist_change_le (e : Basis ι ℝ L) (f : Basis κ ℝ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
    (hΓ : IsClosed (Γ : Set (NilpotentLieBCHGroup L s hnil)))
    (B : ℝ≥0) (hB : ∀ k i, |f.repr (e i) k| ≤ B) (x y : _ ⧸ Γ) :
    basisQuotientDist f Γ hΓ x y ≤
      coordinateLipschitzBound (Fintype.card κ) (Fintype.card ι) B * basisQuotientDist e Γ hΓ x y := by
  have hmap : Γ ≤ Γ.comap (mapReal (LieHom.id : L →ₗ⁅ℝ⁆ L)) := by
    intro g hg
    simpa only [Subgroup.mem_comap, mapReal_id] using hg
  have heq : cosetMap Γ Γ (mapReal (LieHom.id : L →ₗ⁅ℝ⁆ L)) hmap = id := by
    funext z
    induction z using Quotient.inductionOn with
    | h z => rfl
  simpa only [heq, id_eq] using
    basisQuotientDist_mapReal_le e f LieHom.id Γ Γ hΓ hΓ hmap B hB x y

theorem basisQuotientDist_compare (e : Basis ι ℝ L) (f : Basis κ ℝ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
    (hΓ : IsClosed (Γ : Set (NilpotentLieBCHGroup L s hnil)))
    (B D : ℝ≥0) (hB : ∀ k i, |f.repr (e i) k| ≤ B) (hD : ∀ i k, |e.repr (f k) i| ≤ D)
    (x y : _ ⧸ Γ) :
    basisQuotientDist f Γ hΓ x y ≤
        coordinateLipschitzBound (Fintype.card κ) (Fintype.card ι) B * basisQuotientDist e Γ hΓ x y ∧
      basisQuotientDist e Γ hΓ x y ≤
        coordinateLipschitzBound (Fintype.card ι) (Fintype.card κ) D * basisQuotientDist f Γ hΓ x y :=
  ⟨basisQuotientDist_change_le e f Γ hΓ B hB x y,
    basisQuotientDist_change_le f e Γ hΓ D hD x y⟩

theorem basisQuotientDist_exp_change_le (e : Basis ι ℝ L) (f : Basis κ ℝ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
    (hΓ : IsClosed (Γ : Set (NilpotentLieBCHGroup L s hnil)))
    (B : ℝ≥0) {p : ℝ} (hp : 0 ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hBp : (B : ℝ) ≤ Real.exp p) (hB : ∀ k i, |f.repr (e i) k| ≤ B) (x y : _ ⧸ Γ) :
    basisQuotientDist f Γ hΓ x y ≤ Real.exp ((p + 2) ^ 2) * basisQuotientDist e Γ hΓ x y := by
  let := quotientMetricSpace e Γ hΓ
  have hn : 0 ≤ basisQuotientDist e Γ hΓ x y := dist_nonneg
  exact (basisQuotientDist_change_le e f Γ hΓ B hB x y).trans
    (mul_le_mul_of_nonneg_right (coordinateLipschitzBound_le_exp _ _ B hp hκ hι hBp) hn)

theorem basisQuotientDist_exp_compare (e : Basis ι ℝ L) (f : Basis κ ℝ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
    (hΓ : IsClosed (Γ : Set (NilpotentLieBCHGroup L s hnil)))
    (B : ℝ≥0) {p : ℝ} (hp : 0 ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hBp : (B : ℝ) ≤ Real.exp p)
    (hB : ∀ k i, |f.repr (e i) k| ≤ B) (hD : ∀ i k, |e.repr (f k) i| ≤ B) (x y : _ ⧸ Γ) :
    basisQuotientDist f Γ hΓ x y ≤ Real.exp ((p + 2) ^ 2) * basisQuotientDist e Γ hΓ x y ∧
      basisQuotientDist e Γ hΓ x y ≤ Real.exp ((p + 2) ^ 2) * basisQuotientDist f Γ hΓ x y :=
  ⟨basisQuotientDist_exp_change_le e f Γ hΓ B hp hι hκ hBp hB x y,
    basisQuotientDist_exp_change_le f e Γ hΓ B hp hκ hι hBp hD x y⟩

end BasisChange

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped NNReal

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

variable (e : Basis ι ℝ L) (a : NilpotentLieBCHGroup L s hnil)

theorem lipschitz_conjugation_of_basis_bound (B : ℝ≥0)
    (hB : ∀ i k, |e.repr (a * (⟨e i⟩ : NilpotentLieBCHGroup L s hnil) * a⁻¹).coord k| ≤ B) :
    letI := rightMetricSpace (hnil := hnil) e
    LipschitzWith (coordinateLipschitzBound (Fintype.card ι) (Fintype.card ι) B)
      (MulAut.conj a) := by
  classical
  apply lipschitz_linear_hom e e (MulAut.conj a).toMonoidHom (conjugationLinearMap e a)
    (homCoordinates_conjugation_eq e a) (coordinateLipschitzBound_pos _ _ _)
  intro v
  apply coordinateLinearMap_L2_bound _ B B.coe_nonneg
  intro k i
  rw [conjugationLinearMap_basis]
  exact hB i k

theorem lipschitz_mul_left_of_basis_bound (B : ℝ≥0)
    (hB : ∀ i k, |e.repr (a * (⟨e i⟩ : NilpotentLieBCHGroup L s hnil) * a⁻¹).coord k| ≤ B) :
    letI := rightMetricSpace (hnil := hnil) e
    LipschitzWith (coordinateLipschitzBound (Fintype.card ι) (Fintype.card ι) B)
      (fun x => a * x) := by
  let := rightMetricSpace (hnil := hnil) e
  have h := (rightMetricSpace_isometry_mul_right e a).lipschitzWith.comp
    (lipschitz_conjugation_of_basis_bound e a B hB)
  simpa only [one_mul, Function.comp_def, MulAut.conj_apply, mul_assoc, inv_mul_cancel, mul_one] using h

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped TensorProduct NNReal

variable {ι κ L M : Type*} [Fintype ι] [Fintype κ]
  [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
  {s t : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}
  {hM : LieModule.lowerCentralSeries ℚ M M t = ⊥}

variable (e : Basis ι ℚ L) (f : Basis κ ℚ M) (φ : L →ₗ⁅ℚ⁆ M)

theorem lipschitz_realificationMap (H : ℕ)
    (hH : ∀ k i, RationalHeightLE (f.repr (φ (e i)) k) H) :
    letI := rightMetricSpace (hnil := realification_lowerCentralSeries_eq_bot hnil) (e.baseChange ℝ)
    letI := rightMetricSpace (hnil := realification_lowerCentralSeries_eq_bot hM) (f.baseChange ℝ)
    LipschitzWith (coordinateLipschitzBound (Fintype.card κ) (Fintype.card ι) H)
      (realificationMap (hnil := hnil) (hM := hM) φ) :=
  lipschitz_mapReal_of_rational_height (e.baseChange ℝ) (f.baseChange ℝ) (realificationLieHom φ)
    (fun k i => f.repr (φ (e i)) k) H (realificationLieHom_basis e f φ) hH

theorem exists_realificationMap_lipschitz_exp_bound (H : ℕ) {p : ℝ}
    (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hH : ∀ k i, RationalHeightLE (f.repr (φ (e i)) k) H) :
    letI := rightMetricSpace (hnil := realification_lowerCentralSeries_eq_bot hnil) (e.baseChange ℝ)
    letI := rightMetricSpace (hnil := realification_lowerCentralSeries_eq_bot hM) (f.baseChange ℝ)
    ∃ C : ℝ≥0, 0 < C ∧ (C : ℝ) ≤ Real.exp ((p + 2) ^ 2) ∧
      LipschitzWith C (realificationMap (hnil := hnil) (hM := hM) φ) :=
  ⟨coordinateLipschitzBound (Fintype.card κ) (Fintype.card ι) H,
    coordinateLipschitzBound_pos _ _ _, coordinateLipschitzBound_le_exp _ _ H hp hκ hι hHp,
    lipschitz_realificationMap e f φ H hH⟩

variable (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
  (Λ : Subgroup (NilpotentLieBCHGroup M t hM)) (hφ : Γ ≤ Λ.comap (mapOfSteps φ))

theorem lipschitz_realificationMap_quotient (l m : ℕ) (hl : 0 < l) (hm : 0 < m)
    (hΓ : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l)
    (hΛ : bchSubgroupCoordinates f Λ ⊆ denominatorGrid m)
    (H : ℕ) (hH : ∀ k i, RationalHeightLE (f.repr (φ (e i)) k) H) :
    letI := realificationQuotientMetricSpace e Γ l hl hΓ
    letI := realificationQuotientMetricSpace f Λ m hm hΛ
    LipschitzWith (coordinateLipschitzBound (Fintype.card κ) (Fintype.card ι) H)
      (cosetMap (Γ.map realificationHom) (Λ.map realificationHom)
        (realificationMap (hnil := hnil) (hM := hM) φ)
        (realificationMap_subgroup φ Γ Λ hφ)) := by
  apply lipschitz_quotient_mapReal_of_entry_bound (e.baseChange ℝ) (f.baseChange ℝ)
    (realificationLieHom φ) (Γ.map realificationHom) (Λ.map realificationHom)
    (realification_subgroup_closed_discrete e Γ l hl hΓ).1
    (realification_subgroup_closed_discrete f Λ m hm hΛ).1
    (realificationMap_subgroup φ Γ Λ hφ) H
  intro k i
  rw [realificationLieHom_basis]
  exact (hH k i).abs_real_le

theorem exists_realificationMap_quotient_lipschitz_exp_bound
    (l m : ℕ) (hl : 0 < l) (hm : 0 < m)
    (hΓ : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l)
    (hΛ : bchSubgroupCoordinates f Λ ⊆ denominatorGrid m)
    (H : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hH : ∀ k i, RationalHeightLE (f.repr (φ (e i)) k) H) :
    letI := realificationQuotientMetricSpace e Γ l hl hΓ
    letI := realificationQuotientMetricSpace f Λ m hm hΛ
    ∃ C : ℝ≥0, 0 < C ∧ (C : ℝ) ≤ Real.exp ((p + 2) ^ 2) ∧
      LipschitzWith C (cosetMap (Γ.map realificationHom) (Λ.map realificationHom)
        (realificationMap (hnil := hnil) (hM := hM) φ) (realificationMap_subgroup φ Γ Λ hφ)) :=
  ⟨coordinateLipschitzBound (Fintype.card κ) (Fintype.card ι) H,
    coordinateLipschitzBound_pos _ _ _, coordinateLipschitzBound_le_exp _ _ H hp hκ hι hHp,
    lipschitz_realificationMap_quotient e f φ Γ Λ hφ l m hl hm hΓ hΛ H hH⟩

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped NNReal

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s H : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem quotient_dist_eq_on_ball_of_lattice_grid
    (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
    (hΓ : IsClosed (Γ : Set (NilpotentLieBCHGroup L s hnil))) (l : ℕ) (hl : 0 < l)
    (hgrid : ∀ γ ∈ Γ, e.equivFun γ.coord ∈ realDenominatorGrid l) :
    letI := rightMetricSpace (hnil := hnil) e
    ∀ (C : ℝ≥0), 0 < C → ∀ z : NilpotentLieBCHGroup L s hnil,
      LipschitzWith C (fun x => z⁻¹ * x) →
      letI := quotientMetricSpace e Γ hΓ
      ∀ {x y : NilpotentLieBCHGroup L s hnil},
        dist x z ≤ bchLatticeSeparationRadius s (Fintype.card ι) H l / (4 * C) →
        dist y z ≤ bchLatticeSeparationRadius s (Fintype.card ι) H l / (4 * C) →
        dist (QuotientGroup.mk x : _ ⧸ Γ) (QuotientGroup.mk y) = dist x y := by
  let : FiniteDimensional ℝ L := e.finiteDimensional_of_finite
  let := rightMetricSpace (hnil := hnil) e
  let := rightMetricSpace_isIsometricSMul (hnil := hnil) e
  intro C hC z hleft
  have hC' : (0 : ℝ) < C := hC
  have hgap := fun γ hγ hne => latticeSeparationRadius_le_dist e c hstructure hc Γ l hl hgrid γ hγ hne
  apply quotient_dist_eq_of_separated_ball Γ hΓ z _
  apply separated_ball_of_lipschitz_left Γ hC hgap ?_ z hleft
  have heq : 4 * (bchLatticeSeparationRadius s (Fintype.card ι) H l / (4 * (C : ℝ))) * C =
      bchLatticeSeparationRadius s (Fintype.card ι) H l := by
    field_simp
  exact heq.le

end Erdos3.NilpotentLieBCHGroup

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialShearRealGroup
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial

variable {σ R S : Type*} [CommRing R] [CommRing S] {w : σ → ℕ}

theorem weightedSupportDrop_map (f : R →+* S) {P : MvPolynomial σ R} {n r : ℕ}
    (hP : P ∈ weightedSupportDrop w n r) : map f P ∈ weightedSupportDrop w n r := by
  intro a ha
  exact hP (MvPolynomial.support_map_subset f P ha)

noncomputable def polynomialShearMap (f : R →+* S) (D : PolynomialShearLieAlgebra w R) :
    PolynomialShearLieAlgebra w S :=
  ⟨MvPolynomial.mkDerivation S (fun i => map f (D.val (X i))), fun i => by
    rw [MvPolynomial.mkDerivation_X]
    exact weightedSupportDrop_map f (D.property i)⟩

theorem polynomialShearMap_X (f : R →+* S) (D : PolynomialShearLieAlgebra w R) (i : σ) :
    (polynomialShearMap f D).val (X i) = map f (D.val (X i)) :=
  MvPolynomial.mkDerivation_X _ _ _

theorem polynomialShearMap_apply_map (f : R →+* S) (D : PolynomialShearLieAlgebra w R)
    (P : MvPolynomial σ R) :
    (polynomialShearMap f D).val (map f P) = map f (D.val P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [map_C, MvPolynomial.derivation_C, map_zero]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP =>
    simp only [map_mul, map_X, Derivation.leibniz, smul_eq_mul, map_add,
      polynomialShearMap_X, hP]

theorem polynomialShearMap_add (f : R →+* S) (D E : PolynomialShearLieAlgebra w R) :
    polynomialShearMap f (D + E) = polynomialShearMap f D + polynomialShearMap f E := by
  apply Subtype.ext
  apply MvPolynomial.derivation_ext
  intro i
  rw [polynomialShearMap_X]
  change map f (D.val (X i) + E.val (X i)) =
    (polynomialShearMap f D).val (X i) + (polynomialShearMap f E).val (X i)
  rw [map_add, polynomialShearMap_X, polynomialShearMap_X]

theorem polynomialShearMap_smul (f : R →+* S) (c : R) (D : PolynomialShearLieAlgebra w R) :
    polynomialShearMap f (c • D) = f c • polynomialShearMap f D := by
  apply Subtype.ext
  apply MvPolynomial.derivation_ext
  intro i
  rw [polynomialShearMap_X]
  change map f (c • D.val (X i)) = f c • (polynomialShearMap f D).val (X i)
  rw [polynomialShearMap_X, ← MvPolynomial.C_mul', ← MvPolynomial.C_mul', map_mul, map_C]

theorem polynomialShearMap_lie (f : R →+* S) (D E : PolynomialShearLieAlgebra w R) :
    polynomialShearMap f ⁅D, E⁆ = ⁅polynomialShearMap f D, polynomialShearMap f E⁆ := by
  apply Subtype.ext
  apply MvPolynomial.derivation_ext
  intro i
  rw [polynomialShearMap_X]
  change map f (D.val (E.val (X i)) - E.val (D.val (X i))) =
    (polynomialShearMap f D).val ((polynomialShearMap f E).val (X i)) -
      (polynomialShearMap f E).val ((polynomialShearMap f D).val (X i))
  rw [map_sub, polynomialShearMap_X, polynomialShearMap_X,
    polynomialShearMap_apply_map, polynomialShearMap_apply_map]

theorem polynomialShearMap_monomial (f : R →+* S) (a : PolynomialShearIndex w) :
    polynomialShearMap f (polynomialShearMonomial w a) = polynomialShearMonomial w a := by
  classical
  apply Subtype.ext
  apply MvPolynomial.derivation_ext
  intro i
  rw [polynomialShearMap_X, polynomialShearMonomial_X, polynomialShearMonomial_X]
  split_ifs <;> simp

theorem polynomialShearMap_basis [Fintype σ] (f : R →+* S) (a : PolynomialShearIndex w) :
    polynomialShearMap f (polynomialShearBasis (R := R) w a) =
      polynomialShearBasis (R := S) w a := by
  rw [polynomialShearBasis_eq_monomial, polynomialShearBasis_eq_monomial,
    polynomialShearMap_monomial]

end Erdos3

end

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators

variable {R S T I : Type*} [CommRing R] [CommRing S] [CommRing T] {w : I → ℕ}

theorem polynomialShearMap_zero (f : R →+* S) :
    polynomialShearMap (w := w) f 0 = 0 := by
  apply Subtype.ext
  apply MvPolynomial.derivation_ext
  intro i
  simp only [polynomialShearMap_X]
  exact map_zero _

theorem polynomialShearMap_sum {κ : Type*} (f : R →+* S)
    (t : Finset κ) (D : κ → PolynomialShearLieAlgebra w R) :
    polynomialShearMap f (∑ k ∈ t, D k) = ∑ k ∈ t, polynomialShearMap f (D k) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, polynomialShearMap_zero]
  | @insert k t hk ih =>
    simp only [Finset.sum_insert hk, polynomialShearMap_add, ih]

theorem polynomialShearMap_comp (f : R →+* S) (g : S →+* T)
    (D : PolynomialShearLieAlgebra w R) :
    polynomialShearMap g (polynomialShearMap f D) = polynomialShearMap (g.comp f) D := by
  apply Subtype.ext
  apply MvPolynomial.derivation_ext
  intro i
  simp only [polynomialShearMap_X, MvPolynomial.map_map]

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct

variable {σ : Type*} (w : σ → ℕ)

noncomputable def polynomialShearRationalRealMap :
    PolynomialShearLieAlgebra w ℚ →ₗ[ℚ] PolynomialShearLieAlgebra w ℝ where
  toFun := polynomialShearMap (algebraMap ℚ ℝ)
  map_add' := polynomialShearMap_add _
  map_smul' c D := by
    rw [polynomialShearMap_smul]
    exact IsScalarTower.algebraMap_smul ℝ c _

noncomputable def polynomialShearRealificationMap :
    (ℝ ⊗[ℚ] PolynomialShearLieAlgebra w ℚ) →ₗ[ℝ] PolynomialShearLieAlgebra w ℝ :=
  TensorProduct.AlgebraTensorModule.lift
    (LinearMap.toSpanSingleton ℝ _ (polynomialShearRationalRealMap w))

theorem polynomialShearRealificationMap_tmul (r : ℝ) (D : PolynomialShearLieAlgebra w ℚ) :
    polynomialShearRealificationMap w (r ⊗ₜ[ℚ] D) =
      r • polynomialShearMap (algebraMap ℚ ℝ) D := rfl

noncomputable def polynomialShearRealificationHom :
    (ℝ ⊗[ℚ] PolynomialShearLieAlgebra w ℚ) →ₗ⁅ℝ⁆ PolynomialShearLieAlgebra w ℝ where
  toLinearMap := polynomialShearRealificationMap w
  map_lie' := by
    intro x y
    change polynomialShearRealificationMap w ⁅x, y⁆ =
      ⁅polynomialShearRealificationMap w x, polynomialShearRealificationMap w y⁆
    induction x using TensorProduct.inductionOn with
    | tmul r D =>
      induction y using TensorProduct.inductionOn with
      | tmul t E =>
        simp only [LieAlgebra.ExtendScalars.bracket_tmul, polynomialShearRealificationMap_tmul,
          polynomialShearMap_lie, smul_lie, lie_smul, smul_smul, mul_comm]
      | add y z hy hz => simp only [LieRing.lie_add, map_add, hy, hz]
    | add x z hx hz => simp only [LieRing.add_lie, map_add, hx, hz]

variable [Fintype σ]

theorem polynomialShearRealificationHom_basis (a : PolynomialShearIndex w) :
    polynomialShearRealificationHom w ((polynomialShearBasis (R := ℚ) w).baseChange ℝ a) =
      polynomialShearBasis (R := ℝ) w a := by
  change polynomialShearRealificationMap w ((polynomialShearBasis (R := ℚ) w).baseChange ℝ a) = _
  rw [Basis.baseChange_apply, polynomialShearRealificationMap_tmul, polynomialShearMap_basis, one_smul]

noncomputable def polynomialShearRealificationLinearEquiv :
    (ℝ ⊗[ℚ] PolynomialShearLieAlgebra w ℚ) ≃ₗ[ℝ] PolynomialShearLieAlgebra w ℝ :=
  ((polynomialShearBasis (R := ℚ) w).baseChange ℝ).repr.trans
    (polynomialShearBasis (R := ℝ) w).repr.symm

theorem polynomialShearRealificationMap_eq :
    (polynomialShearRealificationHom w).toLinearMap =
      (polynomialShearRealificationLinearEquiv w).toLinearMap := by
  apply ((polynomialShearBasis (R := ℚ) w).baseChange ℝ).ext
  intro a
  change polynomialShearRealificationHom w ((polynomialShearBasis (R := ℚ) w).baseChange ℝ a) = _
  rw [polynomialShearRealificationHom_basis]
  change polynomialShearBasis (R := ℝ) w a =
    (polynomialShearBasis (R := ℝ) w).repr.symm
      (((polynomialShearBasis (R := ℚ) w).baseChange ℝ).repr
        (((polynomialShearBasis (R := ℚ) w).baseChange ℝ) a))
  apply (polynomialShearBasis (R := ℝ) w).repr.injective
  rw [LinearEquiv.apply_symm_apply, Basis.repr_self, Basis.repr_self]

noncomputable def polynomialShearRealificationEquiv :
    (ℝ ⊗[ℚ] PolynomialShearLieAlgebra w ℚ) ≃ₗ⁅ℝ⁆ PolynomialShearLieAlgebra w ℝ :=
  LieEquiv.ofBijective (polynomialShearRealificationHom w) (by
    change Function.Bijective (polynomialShearRealificationHom w).toLinearMap
    rw [polynomialShearRealificationMap_eq]
    exact (polynomialShearRealificationLinearEquiv w).bijective)

theorem polynomialShearRealificationEquiv_tmul (r : ℝ) (D : PolynomialShearLieAlgebra w ℚ) :
    polynomialShearRealificationEquiv w (r ⊗ₜ[ℚ] D) =
      r • polynomialShearMap (algebraMap ℚ ℝ) D := rfl

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

variable {σ R S : Type*} [CommRing R] [CommRing S] {w : σ → ℕ}

theorem weightedSupportLE_map (f : R →+* S) {P : MvPolynomial σ R} {n : ℕ}
    (hP : P ∈ weightedSupportLE w n) : map f P ∈ weightedSupportLE w n := by
  intro a ha
  exact hP (MvPolynomial.support_map_subset f P ha)

theorem polynomialShearMap_pow_apply (f : R →+* S) (D : PolynomialShearLieAlgebra w R)
    (k : ℕ) (P : MvPolynomial σ R) :
    ((polynomialShearMap f D).val.toLinearMap ^ k) (map f P) =
      map f ((D.val.toLinearMap ^ k) P) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply]
    exact polynomialShearMap_apply_map f D _

variable [Algebra ℚ R] [Algebra ℚ S]

theorem polynomialShearExp_map (f : R →+* S) (D : PolynomialShearLieAlgebra w R)
    (P : MvPolynomial σ R) :
    map f (polynomialShearExp D P) = polynomialShearExp (polynomialShearMap f D) (map f P) := by
  have hp : P ∈ weightedSupportLE w (P.weightedTotalDegree w) :=
    (mem_weightedSupportLE_iff w _ P).mpr le_rfl
  rw [polynomialShearExp_eq_sum D hp,
    polynomialShearExp_eq_sum (polynomialShearMap f D) (weightedSupportLE_map f hp), map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [map_rat_smul, polynomialShearMap_pow_apply]

end Erdos3

end

section

namespace Erdos3

open MvPolynomial
open scoped TensorProduct

variable {σ : Type*} [Fintype σ] (w : σ → ℕ)

noncomputable def polynomialShearRealificationRatHom :
    (ℝ ⊗[ℚ] PolynomialShearLieAlgebra w ℚ) →ₗ⁅ℚ⁆ PolynomialShearLieAlgebra w ℝ where
  toLinearMap := (polynomialShearRealificationEquiv w).toLinearEquiv.toLinearMap.restrictScalars ℚ
  map_lie' := by
    intro D E
    exact (polynomialShearRealificationEquiv w).map_lie D E

noncomputable def polynomialShearRealGroupEquiv (s : ℕ) (hw : ∀ i, w i ≤ s) :
    (polynomialShearFiltration w s hw).realification.Group ≃*
      (polynomialShearRatFiltration (R := ℝ) w s hw).Group where
  toFun g := ⟨polynomialShearRealificationEquiv w g.coord⟩
  invFun g := ⟨(polynomialShearRealificationEquiv w).symm g.coord⟩
  left_inv g := NilpotentLieBCHGroup.ext ((polynomialShearRealificationEquiv w).symm_apply_apply g.coord)
  right_inv g := NilpotentLieBCHGroup.ext ((polynomialShearRealificationEquiv w).apply_symm_apply g.coord)
  map_mul' g h :=
    NilpotentLieBCHGroup.ext (map_lieBCH (polynomialShearRealificationRatHom w) s g.coord h.coord)

noncomputable def polynomialShearRealAutEquiv (s : ℕ) (hw : ∀ i, w i ≤ s) :
    (polynomialShearFiltration w s hw).realification.Group ≃* WeightedLoweringAut w ℝ :=
  (polynomialShearRealGroupEquiv w s hw).trans (polynomialShearBCHEquivOver w s hw)

theorem polynomialShearRealAutEquiv_apply (s : ℕ) (hw : ∀ i, w i ≤ s)
    (g : (polynomialShearFiltration w s hw).realification.Group) :
    polynomialShearRealAutEquiv w s hw g =
      polynomialShearExpAut (polynomialShearRealificationEquiv w g.coord) := rfl

theorem polynomialShearRealAutEquiv_rational (s : ℕ) (hw : ∀ i, w i ≤ s)
    (g : (polynomialShearFiltration w s hw).Group) (P : MvPolynomial σ ℚ) :
    (polynomialShearRealAutEquiv w s hw (NilpotentLieBCHGroup.realificationHom g)).val
        (MvPolynomial.map (algebraMap ℚ ℝ) P) =
      MvPolynomial.map (algebraMap ℚ ℝ) ((polynomialShearBCHEquiv w s hw g).val P) := by
  change polynomialShearExp (polynomialShearRealificationEquiv w ((1 : ℝ) ⊗ₜ[ℚ] g.coord))
      (MvPolynomial.map (algebraMap ℚ ℝ) P) =
    MvPolynomial.map (algebraMap ℚ ℝ) (polynomialShearExp g.coord P)
  rw [polynomialShearRealificationEquiv_tmul, one_smul]
  exact (polynomialShearExp_map (algebraMap ℚ ℝ) g.coord P).symm

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.WeightedTranslationShearExponential
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators

variable {σ : Type*} [Fintype σ]

theorem scalarDirectionalDerivative_direction_add (x z : σ → ℚ) (P : MvPolynomial σ ℚ) :
    scalarDirectionalDerivative (x + z) P =
      scalarDirectionalDerivative x P + scalarDirectionalDerivative z P := by
  simp only [scalarDirectionalDerivative_apply, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem scalarDirectionalDerivative_direction_smul (r : ℚ) (x : σ → ℚ)
    (P : MvPolynomial σ ℚ) :
    scalarDirectionalDerivative (r • x) P = r • scalarDirectionalDerivative x P := by
  simp only [scalarDirectionalDerivative_apply, Pi.smul_apply, smul_eq_mul, smul_smul, Finset.smul_sum]

theorem scalarDirectionalDerivative_direction_zero (P : MvPolynomial σ ℚ) :
    scalarDirectionalDerivative (0 : σ → ℚ) P = 0 := by
  simp [scalarDirectionalDerivative_apply]

theorem scalarDirectionalDerivative_commute (x z : σ → ℚ) (P : MvPolynomial σ ℚ) :
    scalarDirectionalDerivative x (scalarDirectionalDerivative z P) =
      scalarDirectionalDerivative z (scalarDirectionalDerivative x P) := by
  have h : ⁅scalarDirectionalDerivative x, scalarDirectionalDerivative z⁆ = 0 := by
    apply MvPolynomial.derivation_ext
    intro i
    simp only [Derivation.commutator_apply, scalarDirectionalDerivative_X,
      scalarDirectionalDerivative_C, sub_self, Derivation.zero_apply]
  have hh := congrArg (fun D : Derivation ℚ (MvPolynomial σ ℚ) (MvPolynomial σ ℚ) => D P) h
  exact sub_eq_zero.mp hh

@[ext] structure PolynomialTranslationLie (σ : Type*) where
  base : σ → ℚ
  polynomial : MvPolynomial σ ℚ

namespace PolynomialTranslationLie

noncomputable def toProd : PolynomialTranslationLie σ ≃ (σ → ℚ) × MvPolynomial σ ℚ where
  toFun x := (x.base, x.polynomial)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance : AddCommGroup (PolynomialTranslationLie σ) := toProd.addCommGroup
noncomputable instance : Module ℚ (PolynomialTranslationLie σ) :=
  { toProd with map_add' _ _ := rfl : PolynomialTranslationLie σ ≃+ (σ → ℚ) × MvPolynomial σ ℚ }.module ℚ

noncomputable def toProdl : PolynomialTranslationLie σ ≃ₗ[ℚ] (σ → ℚ) × MvPolynomial σ ℚ :=
  { toProd with map_add' _ _ := rfl, map_smul' _ _ := rfl }

omit [Fintype σ] in
@[simp] theorem base_zero : (0 : PolynomialTranslationLie σ).base = 0 := rfl
omit [Fintype σ] in
@[simp] theorem polynomial_zero : (0 : PolynomialTranslationLie σ).polynomial = 0 := rfl
omit [Fintype σ] in
@[simp] theorem base_add (x y : PolynomialTranslationLie σ) : (x+y).base = x.base+y.base := rfl
omit [Fintype σ] in
@[simp] theorem polynomial_add (x y : PolynomialTranslationLie σ) : (x+y).polynomial = x.polynomial+y.polynomial := rfl
omit [Fintype σ] in
@[simp] theorem base_smul (r : ℚ) (x : PolynomialTranslationLie σ) : (r • x).base = r • x.base := rfl
omit [Fintype σ] in
@[simp] theorem polynomial_smul (r : ℚ) (x : PolynomialTranslationLie σ) : (r • x).polynomial = r • x.polynomial := rfl

noncomputable instance : Bracket (PolynomialTranslationLie σ) (PolynomialTranslationLie σ) where
  bracket x y := ⟨0, scalarDirectionalDerivative x.base y.polynomial -
    scalarDirectionalDerivative y.base x.polynomial⟩

@[simp] theorem base_lie (x y : PolynomialTranslationLie σ) : ⁅x,y⁆.base = 0 := rfl
@[simp] theorem polynomial_lie (x y : PolynomialTranslationLie σ) : ⁅x,y⁆.polynomial =
    scalarDirectionalDerivative x.base y.polynomial - scalarDirectionalDerivative y.base x.polynomial := rfl

noncomputable instance : LieRing (PolynomialTranslationLie σ) where
  add_lie x y z := by
    ext <;> simp [scalarDirectionalDerivative_direction_add]; abel
  lie_add x y z := by
    ext <;> simp [scalarDirectionalDerivative_direction_add]; abel
  lie_self x := by ext <;> simp
  leibniz_lie x y z := by
    ext
    · simp
    · simp only [polynomial_lie, base_lie, polynomial_add, map_sub,
        scalarDirectionalDerivative_direction_zero, sub_zero, zero_sub]
      rw [scalarDirectionalDerivative_commute x.base y.base,
        scalarDirectionalDerivative_commute x.base z.base,
        scalarDirectionalDerivative_commute y.base z.base]
      abel_nf

noncomputable instance : LieAlgebra ℚ (PolynomialTranslationLie σ) where
  lie_smul r x y := by
    ext <;> simp [scalarDirectionalDerivative_direction_smul, smul_sub]

end PolynomialTranslationLie
end Erdos3

end

section

namespace Erdos3

open MvPolynomial

variable {σ : Type*} [Fintype σ]

theorem scalarDirectionalDerivative_weight_drop (w : σ → ℕ) (x : σ → ℚ) (k : ℕ)
    (hx : ∀ i, w i < k → x i = 0) {n r : ℕ} {P : MvPolynomial σ ℚ}
    (hP : P ∈ weightedSupportDrop w n r) :
    scalarDirectionalDerivative x P ∈ weightedSupportDrop w n (r + k) := by
  apply weightedDerivation_apply w (scalarDirectionalDerivative x) k _ hP
  intro i
  rw [scalarDirectionalDerivative_X]
  by_cases hi : k ≤ w i
  · exact (monomial_mem_restrictSupport ℚ).mpr (Or.inl (by simpa using hi))
  · rw [hx i (by omega), map_zero]
    exact Submodule.zero_mem _

namespace PolynomialTranslationLie

noncomputable def weightedLayer (w : σ → ℕ) (d k : ℕ) : Submodule ℚ (PolynomialTranslationLie σ) where
  carrier := {x | (∀ i, w i < k → x.base i = 0) ∧
    x.polynomial ∈ weightedSupportDrop w d k}
  zero_mem' := ⟨by simp, Submodule.zero_mem _⟩
  add_mem' := by
    intro x y hx hy
    exact ⟨fun i hi => by simp [hx.1 i hi, hy.1 i hi],
      Submodule.add_mem _ hx.2 hy.2⟩
  smul_mem' := by
    intro r x hx
    exact ⟨fun i hi => by simp [hx.1 i hi], Submodule.smul_mem _ r hx.2⟩

omit [Fintype σ] in
theorem mem_weightedLayer (w : σ → ℕ) (d k : ℕ) (x : PolynomialTranslationLie σ) :
    x ∈ weightedLayer w d k ↔ (∀ i, w i < k → x.base i = 0) ∧
      x.polynomial ∈ weightedSupportDrop w d k := Iff.rfl

omit [Fintype σ] in
theorem weightedLayer_antitone (w : σ → ℕ) (d : ℕ) : Antitone (weightedLayer w d) := by
  intro i j hij x hx
  exact ⟨fun a ha => hx.1 a (ha.trans_le hij), weightedSupportDrop_antitone hij hx.2⟩

theorem weightedLayer_lie_mem (w : σ → ℕ) (d : ℕ) {i j : ℕ}
    {x y : PolynomialTranslationLie σ} (hx : x ∈ weightedLayer w d i)
    (hy : y ∈ weightedLayer w d j) : ⁅x,y⁆ ∈ weightedLayer w d (i+j) := by
  refine ⟨by simp, ?_⟩
  change scalarDirectionalDerivative x.base y.polynomial -
    scalarDirectionalDerivative y.base x.polynomial ∈ _
  apply Submodule.sub_mem
  · simpa only [Nat.add_comm j i] using scalarDirectionalDerivative_weight_drop w x.base i hx.1 hy.2
  · exact scalarDirectionalDerivative_weight_drop w y.base j hy.1 hx.2

omit [Fintype σ] in
theorem weightedLayer_terminal (w : σ → ℕ) (d : ℕ) (hw : ∀ i, w i ≤ d) :
    weightedLayer w d (d+1) = ⊥ := by
  apply bot_unique
  intro x hx
  change x = 0
  apply PolynomialTranslationLie.ext
  · funext i
    exact hx.1 i (Nat.lt_succ_of_le (hw i))
  · exact weightedSupportDrop_eq_zero (Nat.lt_succ_self d) hx.2

noncomputable def weightedSubalgebra (w : σ → ℕ) (d : ℕ) : LieSubalgebra ℚ (PolynomialTranslationLie σ) :=
  { weightedLayer w d 1 with
    lie_mem' := fun hx hy => weightedLayer_antitone w d (by omega : 1 ≤ 1+1)
      (weightedLayer_lie_mem w d hx hy) }

@[simp] theorem mem_weightedSubalgebra (w : σ → ℕ) (d : ℕ) (x : PolynomialTranslationLie σ) :
    x ∈ weightedSubalgebra w d ↔ x ∈ weightedLayer w d 1 := Iff.rfl

noncomputable def weightedFiltration (w : σ → ℕ) (d : ℕ) (hw : ∀ i, w i ≤ d) :
    NilpotentLieFiltration (weightedSubalgebra w d) d where
  layer k := (weightedLayer w d k).comap (weightedSubalgebra w d).subtype
  antitone := fun i j hij x hx => weightedLayer_antitone w d hij hx
  one_eq_top := by
    apply top_unique
    intro x _
    exact x.property
  lie_mem := fun hx hy => weightedLayer_lie_mem w d hx hy
  terminal := by
    rw [weightedLayer_terminal w d hw]
    exact LinearMap.ker_eq_bot.mpr (weightedSubalgebra w d).subtype_injective

noncomputable def weightedCoordinates (w : σ → ℕ) (d : ℕ) :
    weightedSubalgebra w d →ₗ[ℚ] (σ → ℚ) × weightedSupportLE (R := ℚ) w d where
  toFun x := (x.val.base, ⟨x.val.polynomial, weightedSupportDrop_le x.property.2⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem weightedCoordinates_injective (w : σ → ℕ) (d : ℕ) :
    Function.Injective (weightedCoordinates w d) := by
  intro x y h
  apply Subtype.ext
  apply PolynomialTranslationLie.ext
  · exact congrArg Prod.fst h
  · exact congrArg (fun z => (z.2 : MvPolynomial σ ℚ)) h

theorem weightedSubalgebra_finite (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) :
    Module.Finite ℚ (weightedSubalgebra w d) := by
  let := weightedSupportLE_moduleFinite (R := ℚ) w hw d
  exact Module.Finite.of_injective (weightedCoordinates w d) (weightedCoordinates_injective w d)

theorem weightedSubalgebra_finrank_le (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) :
    Module.finrank ℚ (weightedSubalgebra w d) ≤
      Fintype.card σ + (Fintype.card σ + 1)^d := by
  let := weightedSupportLE_moduleFinite (R := ℚ) w hw d
  have h := LinearMap.finrank_le_finrank_of_injective (weightedCoordinates_injective w d)
  calc
    Module.finrank ℚ (weightedSubalgebra w d) ≤
      Module.finrank ℚ ((σ → ℚ) × weightedSupportLE (R := ℚ) w d) := h
    _ = Fintype.card σ + Module.finrank ℚ (weightedSupportLE (R := ℚ) w d) := by
      rw [Module.finrank_prod, Module.finrank_pi_fintype]
      simp
    _ ≤ _ := Nat.add_le_add_left (weightedSupportLE_finrank_le w hw d) _

theorem weightedSubalgebra_nilpotent (w : σ → ℕ) (d : ℕ) (hw : ∀ i, w i ≤ d) :
    LieRing.IsNilpotent (weightedSubalgebra w d) :=
  LieModule.IsNilpotent.mk (weightedSubalgebra w d) (weightedFiltration w d hw).lowerCentralSeries_eq_bot

end PolynomialTranslationLie
end Erdos3

end

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial

variable {σ : Type*} [Fintype σ]

def shearWeight (w : σ → ℕ) (d : ℕ) : σ ⊕ Unit → ℕ := Sum.elim w (fun _ => d)

noncomputable def shearDerivation (x : PolynomialTranslationLie σ) :
    Derivation ℚ (MvPolynomial (σ ⊕ Unit) ℚ) (MvPolynomial (σ ⊕ Unit) ℚ) :=
  mkDerivation ℚ (Sum.elim (fun i => C (x.base i)) (fun _ => rename Sum.inl x.polynomial))

omit [Fintype σ] in
@[simp] theorem shearDerivation_X_inl (x : PolynomialTranslationLie σ) (i : σ) :
    shearDerivation x (X (Sum.inl i)) = C (x.base i) := mkDerivation_X _ _ _

omit [Fintype σ] in
@[simp] theorem shearDerivation_X_inr (x : PolynomialTranslationLie σ) (u : Unit) :
    shearDerivation x (X (Sum.inr u)) = rename Sum.inl x.polynomial := mkDerivation_X _ _ _

theorem shearDerivation_rename (x : PolynomialTranslationLie σ) (P : MvPolynomial σ ℚ) :
    shearDerivation x (rename Sum.inl P) =
      rename Sum.inl (scalarDirectionalDerivative x.base P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.derivation_C]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP =>
      simp only [map_mul, rename_X, Derivation.leibniz, smul_eq_mul,
        shearDerivation_X_inl, scalarDirectionalDerivative_X, map_add, rename_C, hP]

noncomputable def shearDerivationHom : PolynomialTranslationLie σ →ₗ⁅ℚ⁆
    Derivation ℚ (MvPolynomial (σ ⊕ Unit) ℚ) (MvPolynomial (σ ⊕ Unit) ℚ) where
  toFun := shearDerivation
  map_add' x y := by
    apply MvPolynomial.derivation_ext
    intro i
    cases i <;> simp [Pi.add_apply]
  map_smul' r x := by
    apply MvPolynomial.derivation_ext
    intro i
    cases i <;> simp [Derivation.smul_apply, Pi.smul_apply, Algebra.smul_def]
  map_lie' := by
    intro x y
    apply MvPolynomial.derivation_ext
    intro i
    cases i <;> simp [Derivation.commutator_apply, MvPolynomial.derivation_C,
      shearDerivation_rename]

theorem shearDerivationHom_injective : Function.Injective (shearDerivationHom (σ := σ)) := by
  intro x y h
  apply PolynomialTranslationLie.ext
  · funext i
    have hh := congrArg (fun D : Derivation ℚ (MvPolynomial (σ ⊕ Unit) ℚ)
      (MvPolynomial (σ ⊕ Unit) ℚ) => D (X (Sum.inl i))) h
    simpa [shearDerivationHom] using hh
  · apply MvPolynomial.rename_injective Sum.inl Sum.inl_injective
    have hh := congrArg (fun D : Derivation ℚ (MvPolynomial (σ ⊕ Unit) ℚ)
      (MvPolynomial (σ ⊕ Unit) ℚ) => D (X (Sum.inr ()))) h
    simpa [shearDerivationHom] using hh

omit [Fintype σ] in

theorem shearDerivation_mem_drop (w : σ → ℕ) (d k : ℕ)
    {x : PolynomialTranslationLie σ} (hx : x ∈ weightedLayer w d k) :
    shearDerivation x ∈ polynomialDerivationDrop (shearWeight w d) k := by
  intro i
  cases i with
  | inl i =>
      rw [shearDerivation_X_inl]
      by_cases hi : k ≤ w i
      · exact (monomial_mem_restrictSupport ℚ).mpr (Or.inl (by simpa [shearWeight] using hi))
      · rw [hx.1 i (by omega), map_zero]
        exact Submodule.zero_mem _
  | inr u =>
      rw [shearDerivation_X_inr]
      exact weightedSupportDrop_rename Sum.inl (fun _ => rfl) hx.2

noncomputable def weightedShearEmbedding (w : σ → ℕ) (d : ℕ) :
    weightedSubalgebra w d →ₗ⁅ℚ⁆ PolynomialShearLieAlgebra (shearWeight w d) ℚ where
  toFun x := ⟨shearDerivationHom x.val, shearDerivation_mem_drop w d 1 x.property⟩
  map_add' x y := Subtype.ext (shearDerivationHom.map_add x.val y.val)
  map_smul' r x := Subtype.ext (shearDerivationHom.map_smul r x.val)
  map_lie' := by
    intro x y
    exact Subtype.ext (shearDerivationHom.map_lie x.val y.val)

theorem weightedShearEmbedding_injective (w : σ → ℕ) (d : ℕ) :
    Function.Injective (weightedShearEmbedding w d) := by
  intro x y h
  apply Subtype.ext
  exact shearDerivationHom_injective (congrArg Subtype.val h)

theorem weightedShearEmbedding_filtered (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, w i ≤ d) (k : ℕ) {x : weightedSubalgebra w d}
    (hx : x ∈ (weightedFiltration w d hw).layer k) :
    weightedShearEmbedding w d x ∈ polynomialShearLayer (R := ℚ) (shearWeight w d) k :=
  shearDerivation_mem_drop w d k hx

theorem weightedShearEmbedding_apply_drop (w : σ → ℕ) (d k : ℕ)
    {x : weightedSubalgebra w d} (hx : x.val ∈ weightedLayer w d k)
    {n r : ℕ} {P : MvPolynomial (σ ⊕ Unit) ℚ}
    (hP : P ∈ weightedSupportDrop (shearWeight w d) n r) :
    (weightedShearEmbedding w d x).val P ∈ weightedSupportDrop (shearWeight w d) n (r+k) :=
  weightedDerivation_apply _ _ k (shearDerivation_mem_drop w d k hx) hP

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial
open scoped TensorProduct

variable {σ : Type*} [Fintype σ]

omit [Fintype σ] in
theorem shearWeight_le (w : σ → ℕ) (d : ℕ) (hw : ∀ i, w i ≤ d) :
    ∀ i, shearWeight w d i ≤ d := by
  intro i
  cases i with
  | inl i => exact hw i
  | inr _ => exact le_rfl

noncomputable def weightedShearGroupHom (w : σ → ℕ) (d : ℕ) (hw : ∀ i, w i ≤ d) :
    (weightedFiltration w d hw).Group →* WeightedLoweringAut (shearWeight w d) ℚ :=
  (polynomialShearBCHEquiv _ d (shearWeight_le w d hw)).toMonoidHom.comp
    (NilpotentLieBCHGroup.map (weightedShearEmbedding w d))

@[simp] theorem weightedShearGroupHom_apply (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, w i ≤ d) (g : (weightedFiltration w d hw).Group) :
    weightedShearGroupHom w d hw g = polynomialShearExpAut (weightedShearEmbedding w d g.coord) := rfl

theorem weightedShearGroupHom_injective (w : σ → ℕ) (d : ℕ) (hw : ∀ i, w i ≤ d) :
    Function.Injective (weightedShearGroupHom w d hw) := by
  intro g h heq
  apply NilpotentLieBCHGroup.ext
  apply weightedShearEmbedding_injective w d
  have hh := (polynomialShearBCHEquiv _ d (shearWeight_le w d hw)).injective heq
  exact congrArg NilpotentLieBCHGroup.coord hh

noncomputable def weightedShearRealGroupHom (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, w i ≤ d) :
    (weightedFiltration w d hw).realification.Group →*
      WeightedLoweringAut (shearWeight w d) ℝ :=
  (polynomialShearRealAutEquiv _ d (shearWeight_le w d hw)).toMonoidHom.comp
    (NilpotentLieBCHGroup.mapReal (realificationLieHom (weightedShearEmbedding w d)))

@[simp] theorem weightedShearRealGroupHom_apply (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, w i ≤ d) (g : (weightedFiltration w d hw).realification.Group) :
    weightedShearRealGroupHom w d hw g = polynomialShearExpAut
      (polynomialShearRealificationEquiv (shearWeight w d)
        (realificationLieHom (weightedShearEmbedding w d) g.coord)) := rfl

theorem weightedShearRealEmbedding_injective (w : σ → ℕ) (d : ℕ) :
    Function.Injective (realificationLieHom (weightedShearEmbedding w d)) := by
  let : Module.Free ℚ ℝ := Module.Free.of_divisionRing ℚ ℝ
  exact Module.Flat.lTensor_preserves_injective_linearMap (M := ℝ)
    (weightedShearEmbedding w d).toLinearMap (weightedShearEmbedding_injective w d)

theorem weightedShearRealGroupHom_injective (w : σ → ℕ) (d : ℕ) (hw : ∀ i, w i ≤ d) :
    Function.Injective (weightedShearRealGroupHom w d hw) := by
  intro g h heq
  apply NilpotentLieBCHGroup.ext
  apply weightedShearRealEmbedding_injective w d
  have hh := (polynomialShearRealAutEquiv _ d (shearWeight_le w d hw)).injective heq
  exact congrArg NilpotentLieBCHGroup.coord hh

theorem weightedShearRealGroupHom_rational (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, w i ≤ d) (g : (weightedFiltration w d hw).Group)
    (P : MvPolynomial (σ ⊕ Unit) ℚ) :
    (weightedShearRealGroupHom w d hw (NilpotentLieBCHGroup.realificationHom g)).val
      (MvPolynomial.map (algebraMap ℚ ℝ) P) =
    MvPolynomial.map (algebraMap ℚ ℝ) ((weightedShearGroupHom w d hw g).val P) := by
  exact polynomialShearRealAutEquiv_rational (shearWeight w d) d
    (shearWeight_le w d hw) (NilpotentLieBCHGroup.map (weightedShearEmbedding w d) g) P

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial
open scoped TensorProduct

variable {σ : Type*} [Fintype σ]

noncomputable def realShearEmbedding (w : σ → ℕ) (d : ℕ) :
    (ℝ ⊗[ℚ] weightedSubalgebra w d) →ₗ⁅ℝ⁆ PolynomialShearLieAlgebra (shearWeight w d) ℝ :=
  (polynomialShearRealificationEquiv (shearWeight w d)).toLieHom.comp
    (realificationLieHom (weightedShearEmbedding w d))

@[simp] theorem realShearEmbedding_tmul (w : σ → ℕ) (d : ℕ)
    (r : ℝ) (x : weightedSubalgebra w d) :
    realShearEmbedding w d (r ⊗ₜ[ℚ] x) =
      r • polynomialShearMap (algebraMap ℚ ℝ) (weightedShearEmbedding w d x) := rfl

theorem realShearEmbedding_shape (w : σ → ℕ) (d : ℕ)
    (x : ℝ ⊗[ℚ] weightedSubalgebra w d) :
    ∃ b : σ → ℝ, ∃ P : MvPolynomial σ ℝ,
      (∀ i, (realShearEmbedding w d x).val (X (Sum.inl i)) = C (b i)) ∧
      (realShearEmbedding w d x).val (X (Sum.inr ())) = rename Sum.inl P := by
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
      refine ⟨fun i => r * (x.val.base i : ℝ),
        r • MvPolynomial.map (algebraMap ℚ ℝ) x.val.polynomial, ?_, ?_⟩
      · intro i
        rw [realShearEmbedding_tmul]
        change r • (polynomialShearMap (algebraMap ℚ ℝ)
          (weightedShearEmbedding w d x)).val (X (Sum.inl i)) = _
        rw [polynomialShearMap_X]
        change r • MvPolynomial.map (algebraMap ℚ ℝ)
          (x.val.shearDerivation (X (Sum.inl i))) = _
        rw [shearDerivation_X_inl, map_C]
        simp [Algebra.smul_def]
      · rw [realShearEmbedding_tmul]
        change r • (polynomialShearMap (algebraMap ℚ ℝ)
          (weightedShearEmbedding w d x)).val (X (Sum.inr ())) = _
        rw [polynomialShearMap_X]
        change r • MvPolynomial.map (algebraMap ℚ ℝ)
          (x.val.shearDerivation (X (Sum.inr ()))) = _
        rw [shearDerivation_X_inr]
        simp [MvPolynomial.map_rename]
  | add x y hx hy =>
      obtain ⟨bx, Px, hbx, hPx⟩ := hx
      obtain ⟨by', Py, hby, hPy⟩ := hy
      refine ⟨bx + by', Px + Py, ?_, ?_⟩
      · intro i
        rw [map_add]
        change (realShearEmbedding w d x).val (X (Sum.inl i)) +
          (realShearEmbedding w d y).val (X (Sum.inl i)) = _
        rw [hbx, hby]
        simp
      · rw [map_add]
        change (realShearEmbedding w d x).val (X (Sum.inr ())) +
          (realShearEmbedding w d y).val (X (Sum.inr ())) = _
        rw [hPx, hPy, map_add]

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial
open scoped BigOperators

variable {σ : Type*} [Fintype σ]

theorem shearDerivation_pow_X_inr (x : PolynomialTranslationLie σ) (n : ℕ) :
    (x.shearDerivation.toLinearMap ^ (n+1)) (X (Sum.inr ())) =
      rename Sum.inl ((scalarDirectionalDerivative x.base).toLinearMap ^ n $ x.polynomial) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih]
      change shearDerivation x (rename Sum.inl _) = _
      rw [shearDerivation_rename, pow_succ', Module.End.mul_apply]
      rfl

omit [Fintype σ] in
theorem shearDerivation_pow_X_inl (x : PolynomialTranslationLie σ) (n : ℕ) (i : σ) :
    (x.shearDerivation.toLinearMap ^ (n+2)) (X (Sum.inl i)) = 0 := by
  induction n with
  | zero =>
      rw [show 0+2=1+1 by omega, pow_succ', Module.End.mul_apply]
      simp [MvPolynomial.derivation_C]
  | succ n ih =>
      rw [show n+1+2=(n+2)+1 by omega, pow_succ', Module.End.mul_apply, ih, map_zero]

theorem weightedShearExp_X_inr (w : σ → ℕ) (d : ℕ)
    (x : weightedSubalgebra w d) (N : ℕ) (hN : d ≤ N) :
    (polynomialShearExpAut (weightedShearEmbedding w d x)).val (X (Sum.inr ())) =
      X (Sum.inr ()) + rename Sum.inl
        (∑ k ∈ Finset.range N, ((k+1).factorial : ℚ)⁻¹ •
          ((scalarDirectionalDerivative x.val.base).toLinearMap ^ k) x.val.polynomial) := by
  rw [polynomialShearExpAut_apply,
    polynomialShearExp_eq_sum _ (weightedSupportLE_mono hN
      (weightedSupportLE_X (shearWeight w d) (Sum.inr ()))), Finset.sum_range_succ']
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
    Module.End.one_apply, one_smul, map_sum, map_smul]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  congr 1
  exact shearDerivation_pow_X_inr x.val k

theorem weightedShearExp_X_inl (w : σ → ℕ) (d : ℕ)
    (x : weightedSubalgebra w d) (i : σ) :
    (polynomialShearExpAut (weightedShearEmbedding w d x)).val (X (Sum.inl i)) =
      X (Sum.inl i) + C (x.val.base i) := by
  rw [polynomialShearExpAut_apply,
    polynomialShearExp_eq_sum _ (weightedSupportLE_mono (Nat.le_add_right (w i) 2)
      (weightedSupportLE_X (shearWeight w d) (Sum.inl i))),
    Finset.sum_range_succ', Finset.sum_range_succ']
  have hz : ∑ k ∈ Finset.range (w i + 1),
      ((k+1+1).factorial : ℚ)⁻¹ •
      ((weightedShearEmbedding w d x).val.toLinearMap ^ (k+1+1)) (X (Sum.inl i)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    change ((k+1+1).factorial : ℚ)⁻¹ •
      (x.val.shearDerivation.toLinearMap ^ (k+2)) (X (Sum.inl i)) = 0
    rw [shearDerivation_pow_X_inl, smul_zero]
  rw [hz]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero,
    pow_one, Module.End.one_apply, one_smul, zero_add]
  change x.val.shearDerivation (X (Sum.inl i)) + X (Sum.inl i) = _
  rw [shearDerivation_X_inl, add_comm]

end Erdos3.PolynomialTranslationLie

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.BCHSmoothChartPartition
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieBCHGroup

open Module _root_.Set
open scoped NNReal

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s H : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem ball_subset_quotient_coordinate_image
    (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
    (hΓ : IsClosed (Γ : Set (NilpotentLieBCHGroup L s hnil))) :
    letI := rightMetricSpace (hnil := hnil) e
    ∀ C : ℝ≥0, 0 < C → ∀ z : NilpotentLieBCHGroup L s hnil,
      LipschitzWith C (fun x => z⁻¹ * x) → ∀ r : ℝ, 0 < r → r ≤ 1 →
        letI := quotientMetricSpace e Γ hΓ
        let M := C * (bchLogMetricConstant s (Fintype.card ι) H 1) ^ 2
        let q := fun u => (QuotientGroup.mk (z * (basisHomeomorph e).symm u) : _ ⧸ Γ)
        ∀ v : ι → ℝ, (∀ i, |v i| ≤ 3 * r / 4) →
          Metric.ball (q v) (r / (4 * (M : ℝ))) ⊆ q '' {u | ∀ i, |u i| < r} := by
  let : FiniteDimensional ℝ L := e.finiteDimensional_of_finite
  let := rightMetricSpace (hnil := hnil) e
  let := rightMetricSpace_isIsometricSMul (hnil := hnil) e
  intro C hC z hleft r hr hr1
  let := quotientMetricSpace e Γ hΓ
  dsimp only
  intro v hv x hx
  let C₀ := bchLogMetricConstant s (Fintype.card ι) H 1
  let M : ℝ≥0 := C * C₀ ^ 2
  have hC' : (0 : ℝ) < C := hC
  have hC₀ : (1 : ℝ) ≤ C₀ := one_le_bchLogMetricConstant _ _ _ _
  have hM : (0 : ℝ) < M := by
    change 0 < (C : ℝ) * (C₀ : ℝ) ^ 2
    positivity
  obtain ⟨g, hg, hquot⟩ := rightCosetMetricSpace_exists_lift Γ hΓ
    (z * (basisHomeomorph e).symm v) (r / (4 * (M : ℝ))) x hx
  let a := (basisHomeomorph (hnil := hnil) e).symm v
  let b := z⁻¹ * g
  have hab : dist a b ≤ (C : ℝ) * dist g (z * a) := by
    have ht := hleft.dist_le_mul (z * a) g
    simpa only [inv_mul_cancel_left, dist_comm] using ht
  have hsmall : (C₀ : ℝ) ^ 2 * dist a b < r / 4 := by
    calc
      _ ≤ (C₀ : ℝ) ^ 2 * ((C : ℝ) * dist g (z * a)) :=
        mul_le_mul_of_nonneg_left hab (sq_nonneg _)
      _ = (M : ℝ) * dist g (z * a) := by simp only [M, NNReal.coe_mul, NNReal.coe_pow]; ring
      _ < r / 4 := by
        have ht := (lt_div_iff₀ (by positivity : 0 < 4 * (M : ℝ))).mp hg
        apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
        nlinarith
  have hnear : (C₀ : ℝ) * dist a b < 1 := by
    have hsq : (C₀ : ℝ) ≤ (C₀ : ℝ) ^ 2 := by nlinarith
    have ht := (mul_le_mul_of_nonneg_right hsq (dist_nonneg (x := a) (y := b))).trans_lt hsmall
    linarith
  have ha (i) : |e.repr a.coord i| ≤ 1 := by
    change |basisHomeomorph (hnil := hnil) e ((basisHomeomorph e).symm v) i| ≤ 1
    rw [Homeomorph.apply_symm_apply]
    linarith [hv i]
  have hcoords := dist_coordinates_le_of_near_unit_box e c hstructure hc a b ha hnear
  have hav : basisHomeomorph e a = v := Homeomorph.apply_symm_apply _ v
  rw [hav] at hcoords
  have hu : ∀ i, |basisHomeomorph e b i| < r := by
    intro i
    have hi := dist_le_pi_dist (basisHomeomorph e a) (basisHomeomorph e b) i
    rw [hav, Real.dist_eq] at hi
    have hb := abs_sub_abs_le_abs_sub (basisHomeomorph e b i) (v i)
    rw [abs_sub_comm] at hb
    have ht := (hi.trans hcoords).trans_lt hsmall
    linarith [hv i]
  refine ⟨basisHomeomorph e b, hu, ?_⟩
  change (QuotientGroup.mk (z * (basisHomeomorph e).symm (basisHomeomorph e b)) : _ ⧸ Γ) = x
  rw [Homeomorph.symm_apply_apply]
  simpa only [b, mul_inv_cancel_left] using hquot

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped NNReal

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s H : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem lipschitz_quotient_chartCutoff
    (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
    (hΓ : IsClosed (Γ : Set (NilpotentLieBCHGroup L s hnil))) :
    letI := rightMetricSpace (hnil := hnil) e
    ∀ C : ℝ≥0, 0 < C → ∀ z : NilpotentLieBCHGroup L s hnil,
      LipschitzWith C (fun x => z⁻¹ * x) → ∀ r : ℝ≥0, 0 < r → r ≤ 1 →
        letI := quotientMetricSpace e Γ hΓ
        ∀ φ : OpenPartialHomeomorph (ι → ℝ) (_ ⧸ Γ),
          (∀ v, φ v = QuotientGroup.mk (z * (basisHomeomorph e).symm v)) →
          φ.source = {v | ∀ i, |v i| < (r : ℝ)} →
          ∀ (ψ : (ι → ℝ) → ℝ) (A K : ℝ≥0),
            (∀ v, 0 ≤ ψ v ∧ ψ v ≤ 1) →
            (∀ v, (∃ i, 3 * (r : ℝ) / 4 ≤ |v i|) → ψ v = 0) →
            LipschitzWith A ψ → LipschitzOnWith K φ.symm φ.target →
            LipschitzWith (A * K + 1 / (r / (4 * (C * bchLogMetricConstant s (Fintype.card ι) H 1 ^ 2))))
              (chartCutoff φ ψ) := by
  let := rightMetricSpace (hnil := hnil) e
  intro C hC z hleft r hr hr1
  let := quotientMetricSpace e Γ hΓ
  intro φ hφ hsource ψ A K hψ hzero hLip hInv
  let M := C * bchLogMetricConstant s (Fintype.card ι) H 1 ^ 2
  let δ : ℝ≥0 := r / (4 * M)
  have hδ : 0 < δ := by
    exact div_pos hr (mul_pos (by norm_num) (mul_pos hC (pow_pos (bchLogMetricConstant_pos _ _ _ _) _)))
  apply lipschitz_chartCutoff φ ψ A K δ hδ hψ hLip hInv
  intro x hx hn y hy
  have hv (i) : |φ.symm x i| ≤ 3 * (r : ℝ) / 4 := by
    by_contra! hi
    exact hn (hzero _ ⟨i, hi.le⟩)
  have hball := ball_subset_quotient_coordinate_image e c hstructure hc Γ hΓ C hC z hleft
    r hr hr1 (φ.symm x) hv
  have heqx : (QuotientGroup.mk (z * (basisHomeomorph e).symm (φ.symm x)) : _ ⧸ Γ) = x :=
    (hφ _).symm.trans (φ.right_inv hx)
  dsimp only at hball
  rw [heqx] at hball
  by_contra! hd
  have hyball : y ∈ Metric.ball x ((r : ℝ) / (4 * (M : ℝ))) := by
    simpa only [Metric.mem_ball, dist_comm, δ, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat] using hd
  obtain ⟨u, hu, heq⟩ := hball hyball
  apply hy
  have hus : u ∈ φ.source := by rwa [hsource]
  have hym : φ u = y := (hφ u).trans heq
  exact hym ▸ φ.map_source hus

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped NNReal Manifold ContDiff

variable {ι κ L : Type*} [Fintype ι] [Fintype κ]
  [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L] [IsScalarTower ℚ ℝ L]
  [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
  {s H : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem exists_smooth_quotient_chart_partition
    (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
    (hΓ : IsClosed (Γ : Set (NilpotentLieBCHGroup L s hnil))) :
    letI := rightMetricSpace (hnil := hnil) e
    ∀ C : ℝ≥0, 0 < C → ∀ centers : κ → NilpotentLieBCHGroup L s hnil,
      (∀ j, LipschitzWith C (fun x => (centers j)⁻¹ * x)) →
      ∀ r : ℝ≥0, 0 < r → r ≤ 1 →
        letI := quotientMetricSpace e Γ hΓ
        letI := basisChartedSpace (hnil := hnil) e
        ∀ (φ : κ → OpenPartialHomeomorph (ι → ℝ) (_ ⧸ Γ)) (K : ℝ≥0),
          (∀ j v, φ j v = QuotientGroup.mk (centers j * (basisHomeomorph e).symm v)) →
          (∀ j, (φ j).source = {v | ∀ i, |v i| < (r : ℝ)}) →
          (∀ j, LipschitzOnWith K (φ j).symm (φ j).target) →
          (∀ x, ∃ j v, (∀ i, |v i| ≤ (r : ℝ) / 2) ∧ φ j v = x) →
          ∀ (ψ : (ι → ℝ) → ℝ) (A : ℝ≥0), ContDiff ℝ ∞ ψ →
            (∀ v, 0 ≤ ψ v ∧ ψ v ≤ 1) →
            (∀ v, (∀ i, |v i| ≤ (r : ℝ) / 2) → ψ v = 1) →
            (∀ v, (∃ i, 3 * (r : ℝ) / 4 ≤ |v i|) → ψ v = 0) → LipschitzWith A ψ →
            let Q := (Fintype.card κ + 1) *
              (A * K + 1 / (r / (4 * (C * bchLogMetricConstant s (Fintype.card ι) H 1 ^ 2))))
            ∃ f : κ → (_ ⧸ Γ) → ℝ,
              (∀ j x, 0 ≤ f j x ∧ f j x ≤ 1) ∧ (∀ x, ∑ j, f j x = 1) ∧
              (∀ j, HasCompactSupport (f j) ∧ tsupport (f j) ⊆ (φ j).target) ∧
              (∀ j, ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ℝ) ∞
                (fun g : NilpotentLieBCHGroup L s hnil => f j (QuotientGroup.mk g))) ∧
              (∀ j, LipschitzWith Q (f j)) ∧
              (∀ j, tsupport (f j) ⊆ φ j '' Metric.closedBall 0 (3 * (r : ℝ) / 4)) := by
  let := rightMetricSpace (hnil := hnil) e
  intro C hC centers hleft r hr hr1
  let := quotientMetricSpace e Γ hΓ
  let := basisChartedSpace (hnil := hnil) e
  intro φ K hφ hsource hInv hcover ψ A hsmooth hrange hone hzero hLip
  dsimp only
  let g := fun j => chartCutoff (φ j) ψ
  have hgpos (j) (x) : 0 ≤ g j x := (chartCutoff_range (φ j) ψ hrange x).1
  have hgrange (j) (x) : 0 ≤ g j x ∧ g j x ≤ 1 := chartCutoff_range (φ j) ψ hrange x
  have hgcover (x) : ∃ j, g j x = 1 := by
    obtain ⟨j, v, hv, rfl⟩ := hcover x
    exact ⟨j, boxChartCutoff_eq_one (φ j) ψ hr (hsource j) hone v hv⟩
  have hgsupport (j) : HasCompactSupport (g j) ∧ tsupport (g j) ⊆ (φ j).target :=
    boxChartCutoff_support (φ j) ψ hr (hsource j) hzero
  have hgsmooth (j) : ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ℝ) ∞
      (fun x : NilpotentLieBCHGroup L s hnil => g j (QuotientGroup.mk x)) :=
    contMDiff_quotient_chartCutoff e Γ (centers j) (φ j) (hφ j) ψ hsmooth (hgsupport j).2
  have hgLip (j) := lipschitz_quotient_chartCutoff e c hstructure hc Γ hΓ C hC
    (centers j) (hleft j) r hr hr1 (φ j) (hφ j) (hsource j) ψ A K hrange hzero hLip (hInv j)
  refine ⟨normalizedCutoffs g, normalizedCutoffs_range g hgpos hgcover,
    sum_normalizedCutoffs g hgpos hgcover, ?_, ?_, ?_, ?_⟩
  · intro j
    have hs := tsupport_normalizedCutoffs_subset g j
    exact ⟨(hgsupport j).1.of_isClosed_subset isClosed_closure hs, hs.trans (hgsupport j).2⟩
  · exact fun j => contMDiff_normalizedCutoffs_comp g QuotientGroup.mk hgsmooth hgpos hgcover j
  · exact fun j => lipschitz_normalizedCutoffs g _ hgLip hgrange hgcover j
  · intro j
    exact (tsupport_normalizedCutoffs_subset g j).trans
      (tsupport_chartCutoff_subset (φ j) ψ (isCompact_closedBall _ _)
        (closedBox_subset_chart_source (φ j) hr (hsource j))
        (support_subset_box_of_cutoff ψ hr hzero))

end Erdos3.NilpotentLieBCHGroup

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.WeightedTranslationBasisHeight
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial
variable {σ : Type*} [Fintype σ]

noncomputable def constantDirection : PolynomialTranslationLie σ := ⟨0, 1⟩

noncomputable def topProjection (w : σ → ℕ) (d : ℕ) :
    PolynomialTranslationLie σ →ₗ[ℚ] PolynomialTranslationLie σ where
  toFun x := ⟨fun i => if w i = d then x.base i else 0, C (x.polynomial.coeff 0)⟩
  map_add' x y := by
    ext i
    · by_cases hi : w i = d <;> simp [hi]
    · simp
  map_smul' r x := by
    ext i
    · by_cases hi : w i = d <;> simp [hi]
    · simp

omit [Fintype σ] in
@[simp] theorem topProjection_base (w : σ → ℕ) (d : ℕ)
    (x : PolynomialTranslationLie σ) (i : σ) :
    (topProjection w d x).base i = if w i = d then x.base i else 0 := rfl

omit [Fintype σ] in
@[simp] theorem topProjection_polynomial (w : σ → ℕ) (d : ℕ)
    (x : PolynomialTranslationLie σ) :
    (topProjection w d x).polynomial = C (x.polynomial.coeff 0) := rfl

omit [Fintype σ] in
theorem topProjection_mem_top (w : σ → ℕ) (d : ℕ) (x : PolynomialTranslationLie σ) :
    topProjection w d x ∈ weightedLayer w d d := by
  refine ⟨fun i hi => ?_, ?_⟩
  · simp [Nat.ne_of_lt hi]
  · exact (monomial_mem_restrictSupport ℚ).mpr (Or.inl (by simp))

omit [Fintype σ] in
theorem topProjection_pure (w : σ → ℕ) (d : ℕ) (P : MvPolynomial σ ℚ) :
    topProjection w d ⟨0, P⟩ = P.coeff 0 • (constantDirection : PolynomialTranslationLie σ) := by
  apply PolynomialTranslationLie.ext
  · funext i
    simp [constantDirection]
  · simp [constantDirection, MvPolynomial.C_eq_smul_one]

theorem pure_constant_zero_of_top_frequency (w : σ → ℕ) (d : ℕ)
    (U : LieSubalgebra ℚ (PolynomialTranslationLie σ))
    (hgraded : ∀ x ∈ U, topProjection w d x ∈ U)
    (frequency : PolynomialTranslationLie σ →ₗ[ℚ] ℚ)
    (hfrequency : frequency constantDirection ≠ 0)
    (hkill : ∀ x ∈ U, x ∈ weightedLayer w d d → frequency x = 0)
    (P : MvPolynomial σ ℚ) (hP : (⟨0, P⟩ : PolynomialTranslationLie σ) ∈ U) :
    P.coeff 0 = 0 := by
  have h := hkill _ (hgraded _ hP) (topProjection_mem_top w d ⟨0, P⟩)
  rw [topProjection_pure, map_smul, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_right hfrequency

theorem raw_lie_mem (U : LieSubalgebra ℚ (PolynomialTranslationLie σ))
    (x z : σ → ℚ) (P Q : MvPolynomial σ ℚ)
    (hx : (⟨x,P⟩ : PolynomialTranslationLie σ) ∈ U)
    (hz : (⟨z,Q⟩ : PolynomialTranslationLie σ) ∈ U) :
    (⟨0, scalarDirectionalDerivative x Q - scalarDirectionalDerivative z P⟩ :
      PolynomialTranslationLie σ) ∈ U :=
  U.lie_mem (x := ⟨x,P⟩) (y := ⟨z,Q⟩) hx hz

noncomputable def relationSpace (U : LieSubalgebra ℚ (PolynomialTranslationLie σ)) :
    Submodule ℚ ((σ → ℚ) × MvPolynomial σ ℚ) :=
  U.toSubmodule.comap toProdl.symm.toLinearMap

theorem mem_relationSpace (U : LieSubalgebra ℚ (PolynomialTranslationLie σ))
    (x : σ → ℚ) (P : MvPolynomial σ ℚ) :
    (x,P) ∈ relationSpace U ↔ (⟨x,P⟩ : PolynomialTranslationLie σ) ∈ U := Iff.rfl

noncomputable def potentialRelationOfTopFrequency (w : σ → ℕ) (d : ℕ)
    (U : LieSubalgebra ℚ (PolynomialTranslationLie σ))
    (hgraded : ∀ x ∈ U, topProjection w d x ∈ U)
    (frequency : PolynomialTranslationLie σ →ₗ[ℚ] ℚ)
    (hfrequency : frequency constantDirection ≠ 0)
    (hkill : ∀ x ∈ U, x ∈ weightedLayer w d d → frequency x = 0) :
    Erdos3.PolynomialPotentialRelation σ where
  space := relationSpace U
  bracket_mem := by
    intro x P z Q hx hz
    exact (mem_relationSpace U _ _).mpr (raw_lie_mem U x z P Q
      ((mem_relationSpace U _ _).mp hx) ((mem_relationSpace U _ _).mp hz))
  pure_constant_zero := fun P hP => pure_constant_zero_of_top_frequency w d U hgraded
    frequency hfrequency hkill P ((mem_relationSpace U _ _).mp hP)

@[simp] theorem mem_potentialRelationOfTopFrequency (w : σ → ℕ) (d : ℕ)
    (U : LieSubalgebra ℚ (PolynomialTranslationLie σ))
    (hgraded : ∀ x ∈ U, topProjection w d x ∈ U)
    (frequency : PolynomialTranslationLie σ →ₗ[ℚ] ℚ)
    (hfrequency : frequency constantDirection ≠ 0)
    (hkill : ∀ x ∈ U, x ∈ weightedLayer w d d → frequency x = 0)
    (x : σ → ℚ) (P : MvPolynomial σ ℚ) :
    (x,P) ∈ (potentialRelationOfTopFrequency w d U hgraded frequency hfrequency hkill).space ↔
      (⟨x,P⟩ : PolynomialTranslationLie σ) ∈ U := Iff.rfl

theorem exists_weighted_potential_of_top_frequency [DecidableEq σ]
    (w : σ → ℕ) {d : ℕ} (hd : 0 < d) (hw : ∀ i, w i ≤ d)
    (U : LieSubalgebra ℚ (PolynomialTranslationLie σ))
    (hgraded : ∀ x ∈ U, topProjection w d x ∈ U)
    (frequency : PolynomialTranslationLie σ →ₗ[ℚ] ℚ)
    (hfrequency : frequency constantDirection ≠ 0)
    (hkill : ∀ x ∈ U, x ∈ weightedLayer w d d → frequency x = 0)
    (P : σ → MvPolynomial σ ℚ)
    (hlift : ∀ i, (⟨Pi.single i 1, P i⟩ : PolynomialTranslationLie σ) ∈ U)
    (hhom : ∀ i, (P i).IsWeightedHomogeneous w (d - w i)) :
    ∃ V : MvPolynomial σ ℚ, V.IsWeightedHomogeneous w d ∧
      ∀ x ∈ U, scalarDirectionalDerivative x.base V = x.polynomial := by
  let A := potentialRelationOfTopFrequency w d U hgraded frequency hfrequency hkill
  have hA : ∀ i, (Pi.single i 1, P i) ∈ A.space := hlift
  obtain ⟨V,hV,h⟩ := A.exists_weighted_potential P hA w hd hw hhom
  exact ⟨V,hV,fun x hx => h x.base x.polynomial hx⟩

theorem exponential_closure_potential_of_top_frequency [DecidableEq σ]
    (w : σ → ℕ) {d : ℕ} (hd : 0 < d) (hw : ∀ i, w i ≤ d)
    (U : LieSubalgebra ℚ (PolynomialTranslationLie σ))
    (hgraded : ∀ x ∈ U, topProjection w d x ∈ U)
    (frequency : PolynomialTranslationLie σ →ₗ[ℚ] ℚ)
    (hfrequency : frequency constantDirection ≠ 0)
    (hkill : ∀ x ∈ U, x ∈ weightedLayer w d d → frequency x = 0)
    (P : σ → MvPolynomial σ ℚ)
    (hlift : ∀ i, (⟨Pi.single i 1, P i⟩ : PolynomialTranslationLie σ) ∈ U)
    (hhom : ∀ i, (P i).IsWeightedHomogeneous w (d - w i)) :
    ∃ V : MvPolynomial σ ℚ, V.IsWeightedHomogeneous w d ∧
      ∀ g ∈ Subgroup.closure
        ((fun x : U => PolynomialTranslationGroup.exponentialElement
          x.val.base x.val.polynomial) '' Set.univ),
        g.polynomial = V - polynomialTranslate (-g.base) V := by
  obtain ⟨V,hV,h⟩ := exists_weighted_potential_of_top_frequency w hd hw U hgraded
    frequency hfrequency hkill P hlift hhom
  refine ⟨V,hV,fun g hg => PolynomialTranslationGroup.potential_identity_of_mem_closure V ?_ hg⟩
  rintro a ⟨x,_,rfl⟩
  exact ⟨x.val.base, by rw [h x.val x.property]⟩

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial Module

variable {σ : Type*} [Fintype σ]

noncomputable def weightedCoordinatesEquiv (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) :
    weightedSubalgebra w d ≃ₗ[ℚ] (σ → ℚ) × weightedSupportLT (R := ℚ) w d where
  toFun x := (x.val.base, ⟨x.val.polynomial,
    by simpa only [← weightedSupportDrop_one] using x.property.2⟩)
  invFun x := ⟨⟨x.1, x.2.val⟩, ⟨fun i hi => by have := hw i; omega,
    by simpa only [weightedSupportDrop_one] using x.2.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev WeightedBasisIndex (w : σ → ℕ) (d : ℕ) :=
  σ ⊕ {a : σ →₀ ℕ | Finsupp.weight w a < d}

noncomputable def weightedBasis (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) :
    Basis (WeightedBasisIndex w d) ℚ (weightedSubalgebra w d) :=
  ((Pi.basisFun ℚ σ).prod
    (MvPolynomial.basisRestrictSupport ℚ {a : σ →₀ ℕ | Finsupp.weight w a < d})).map
    (weightedCoordinatesEquiv w d hw).symm

noncomputable def weightedBasisGrade (w : σ → ℕ) (d : ℕ) : WeightedBasisIndex w d → ℕ :=
  Sum.elim w (fun a => d - Finsupp.weight w a.val)

@[simp] theorem weightedBasis_repr_inl (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
    (x : weightedSubalgebra w d) (i : σ) :
    (weightedBasis w d hw).repr x (Sum.inl i) = x.val.base i := by
  change (Pi.basisFun ℚ σ).repr x.val.base i = _
  simp only [Pi.basisFun_repr]

@[simp] theorem weightedBasis_repr_inr (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
    (x : weightedSubalgebra w d) (a : {a : σ →₀ ℕ | Finsupp.weight w a < d}) :
    (weightedBasis w d hw).repr x (Sum.inr a) = x.val.polynomial.coeff a.val := by
  rfl

omit [Fintype σ] in
@[simp] theorem weightedBasisGrade_inl (w : σ → ℕ) (d : ℕ) (i : σ) :
    weightedBasisGrade w d (Sum.inl i) = w i := rfl

omit [Fintype σ] in
@[simp] theorem weightedBasisGrade_inr (w : σ → ℕ) (d : ℕ)
    (a : {a : σ →₀ ℕ | Finsupp.weight w a < d}) :
    weightedBasisGrade w d (Sum.inr a) = d - Finsupp.weight w a.val := rfl

@[simp] theorem weightedBasis_projection_base (w : σ → ℕ) (d j : ℕ)
    (hw : ∀ i, 0 < w i) (x : weightedSubalgebra w d) (i : σ) :
    (basisGradeProjection (weightedBasis w d hw) (weightedBasisGrade w d) j x).val.base i =
      if w i = j then x.val.base i else 0 := by
  simpa only [weightedBasis_repr_inl, weightedBasisGrade_inl] using
    basisGradeProjection_repr (weightedBasis w d hw) (weightedBasisGrade w d) j x (Sum.inl i)

@[simp] theorem weightedBasis_projection_coeff (w : σ → ℕ) (d j : ℕ)
    (hw : ∀ i, 0 < w i) (x : weightedSubalgebra w d)
    (a : {a : σ →₀ ℕ | Finsupp.weight w a < d}) :
    (basisGradeProjection (weightedBasis w d hw) (weightedBasisGrade w d) j x).val.polynomial.coeff a.val =
      if d - Finsupp.weight w a.val = j then x.val.polynomial.coeff a.val else 0 := by
  simpa only [weightedBasis_repr_inr, weightedBasisGrade_inr] using
    basisGradeProjection_repr (weightedBasis w d hw) (weightedBasisGrade w d) j x (Sum.inr a)

theorem weightedBasis_top_projection_polynomial (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (hd : 0 < d) (x : weightedSubalgebra w d) :
    (basisGradeProjection (weightedBasis w d hw) (weightedBasisGrade w d) d x).val.polynomial =
      C (x.val.polynomial.coeff 0) := by
  classical
  let : Finsupp.NonTorsionWeight ℕ w := Finsupp.nonTorsionWeight_of ℕ w (fun i => (hw i).ne')
  apply MvPolynomial.ext
  intro a
  by_cases ha : Finsupp.weight w a < d
  · rw [weightedBasis_projection_coeff w d d hw x ⟨a, ha⟩]
    have he : d - Finsupp.weight w a = d ↔ a = 0 := by
      rw [← Finsupp.weight_eq_zero_iff_eq_zero w]
      omega
    simp only [he]
    by_cases ha0 : a = 0
    · subst a
      simp
    · simp [ha0, Ne.symm ha0]
  · have ha0 : a ≠ 0 := by
      intro h
      subst a
      simp only [map_zero] at ha
      omega
    rw [coeff_C, ite_eq_right (Ne.symm ha0)]
    by_contra hne
    have hh := (basisGradeProjection (weightedBasis w d hw) (weightedBasisGrade w d) d x).property.2
      (MvPolynomial.mem_support_iff.mpr hne)
    change Finsupp.weight w a + 1 ≤ d at hh
    omega

theorem weightedBasis_top_projection_val (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (hd : 0 < d) (x : weightedSubalgebra w d) :
    (basisGradeProjection (weightedBasis w d hw) (weightedBasisGrade w d) d x).val =
      ⟨fun i => if w i = d then x.val.base i else 0, C (x.val.polynomial.coeff 0)⟩ := by
  apply PolynomialTranslationLie.ext
  · funext i
    exact weightedBasis_projection_base w d d hw x i
  · exact weightedBasis_top_projection_polynomial w d hw hd x

theorem weightedFiltration_layer_eq_span (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d) (j : ℕ) :
    (weightedFiltration w d hwd).layer j =
      Submodule.span ℚ (weightedBasis w d hw '' {i | j ≤ weightedBasisGrade w d i}) := by
  ext x
  rw [basis_mem_span_image_iff]
  constructor
  · intro hx a ha
    change (∀ i, w i < j → x.val.base i = 0) ∧
      x.val.polynomial ∈ weightedSupportDrop w d j at hx
    cases a with
    | inl i =>
        rw [weightedBasis_repr_inl]
        exact hx.1 i (by change ¬ j ≤ w i at ha; omega)
    | inr a =>
        rw [weightedBasis_repr_inr]
        by_contra hne
        have hh := hx.2 (MvPolynomial.mem_support_iff.mpr hne)
        change Finsupp.weight w a.val + j ≤ d at hh
        change ¬ j ≤ d - Finsupp.weight w a.val at ha
        omega
  · intro hx
    change (∀ i, w i < j → x.val.base i = 0) ∧
      x.val.polynomial ∈ weightedSupportDrop w d j
    constructor
    · intro i hi
      exact (weightedBasis_repr_inl w d hw x i) ▸ hx (Sum.inl i) (by
        change ¬ j ≤ w i
        omega)
    · intro a ha
      have hb := x.property.2 ha
      change Finsupp.weight w a + 1 ≤ d at hb
      change Finsupp.weight w a + j ≤ d
      by_contra hnot
      have haLT : Finsupp.weight w a < d := by omega
      have hh := hx (Sum.inr ⟨a, haLT⟩) (by
        change ¬ j ≤ d - Finsupp.weight w a
        omega)
      rw [weightedBasis_repr_inr] at hh
      exact (MvPolynomial.mem_support_iff.mp ha) hh

theorem weightedBasis_top_projection_eq (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (hd : 0 < d) (x : weightedSubalgebra w d) :
    (basisGradeProjection (weightedBasis w d hw) (weightedBasisGrade w d) d x).val =
      topProjection w d x.val :=
  weightedBasis_top_projection_val w d hw hd x

theorem topProjection_mem_map_of_basisGraded (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (hd : 0 < d)
    (U : Submodule ℚ (weightedSubalgebra w d))
    (hU : BasisGradedSubmodule (weightedBasis w d hw) (weightedBasisGrade w d) U)
    {x : PolynomialTranslationLie σ}
    (hx : x ∈ U.map (weightedSubalgebra w d).subtype) :
    topProjection w d x ∈ U.map (weightedSubalgebra w d).subtype := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨_, hU d y hy, weightedBasis_top_projection_eq w d hw hd y⟩

theorem topProjection_mem_of_basisGraded (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (hd : 0 < d)
    (U : Submodule ℚ (PolynomialTranslationLie σ))
    (hU : U ≤ (weightedSubalgebra w d).toSubmodule)
    (hgraded : BasisGradedSubmodule (weightedBasis w d hw) (weightedBasisGrade w d)
      (U.comap (weightedSubalgebra w d).subtype))
    {x : PolynomialTranslationLie σ} (hx : x ∈ U) : topProjection w d x ∈ U := by
  let y : weightedSubalgebra w d := ⟨x, hU hx⟩
  have hy := hgraded d y hx
  change (basisGradeProjection (weightedBasis w d hw) (weightedBasisGrade w d) d y).val ∈ U at hy
  rw [weightedBasis_top_projection_eq w d hw hd] at hy
  exact hy

theorem weightedBasis_projection_isWeightedHomogeneous (w : σ → ℕ) (d j : ℕ)
    (hw : ∀ i, 0 < w i) (x : weightedSubalgebra w d) :
    (basisGradeProjection (weightedBasis w d hw) (weightedBasisGrade w d) j x).val.polynomial.IsWeightedHomogeneous w (d - j) := by
  classical
  intro a ha
  have hbound := (basisGradeProjection (weightedBasis w d hw) (weightedBasisGrade w d) j x).property.2
    (MvPolynomial.mem_support_iff.mpr ha)
  change Finsupp.weight w a + 1 ≤ d at hbound
  have haLT : Finsupp.weight w a < d := by omega
  rw [weightedBasis_projection_coeff w d j hw x ⟨a, haLT⟩] at ha
  have hgrade : d - Finsupp.weight w a = j := by
    by_contra hne
    simp only [hne, ↓reduceIte, ne_self_iff_false] at ha
  omega

theorem exists_homogeneous_coordinate_lifts [DecidableEq σ] (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (U : Submodule ℚ (weightedSubalgebra w d))
    (hgraded : BasisGradedSubmodule (weightedBasis w d hw) (weightedBasisGrade w d) U)
    (hsurj : Function.Surjective (fun x : U => x.val.val.base)) :
    ∃ P : σ → MvPolynomial σ ℚ,
      (∀ i, (⟨Pi.single i 1, P i⟩ : PolynomialTranslationLie σ) ∈
        U.map (weightedSubalgebra w d).subtype) ∧
      ∀ i, (P i).IsWeightedHomogeneous w (d - w i) := by
  classical
  have h : ∀ i : σ, ∃ P : MvPolynomial σ ℚ,
      (⟨Pi.single i 1, P⟩ : PolynomialTranslationLie σ) ∈
        U.map (weightedSubalgebra w d).subtype ∧
      P.IsWeightedHomogeneous w (d - w i) := by
    intro i
    obtain ⟨x, hx⟩ := hsurj (Pi.single i 1)
    change x.val.val.base = Pi.single i 1 at hx
    let y := basisGradeProjection (weightedBasis w d hw) (weightedBasisGrade w d) (w i) x.val
    have hy : y ∈ U := hgraded (w i) x.val x.property
    have hbase : y.val.base = Pi.single i 1 := by
      funext k
      rw [weightedBasis_projection_base, hx]
      by_cases hk : k = i
      · subst k
        simp
      · simp [hk]
    refine ⟨y.val.polynomial, ⟨y, hy, ?_⟩,
      weightedBasis_projection_isWeightedHomogeneous w d (w i) hw x.val⟩
    exact PolynomialTranslationLie.ext hbase rfl
  choose P hP hhom using h
  exact ⟨P, hP, hhom⟩

theorem exists_ambient_homogeneous_coordinate_lifts [DecidableEq σ] (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (U : Submodule ℚ (PolynomialTranslationLie σ))
    (hU : U ≤ (weightedSubalgebra w d).toSubmodule)
    (hgraded : BasisGradedSubmodule (weightedBasis w d hw) (weightedBasisGrade w d)
      (U.comap (weightedSubalgebra w d).subtype))
    (hsurj : Function.Surjective (fun x : U => x.val.base)) :
    ∃ P : σ → MvPolynomial σ ℚ,
      (∀ i, (⟨Pi.single i 1, P i⟩ : PolynomialTranslationLie σ) ∈ U) ∧
      ∀ i, (P i).IsWeightedHomogeneous w (d - w i) := by
  let U' := U.comap (weightedSubalgebra w d).subtype
  have hs : Function.Surjective (fun x : U' => x.val.val.base) := by
    intro b
    obtain ⟨x, hx⟩ := hsurj b
    exact ⟨⟨⟨x.val, hU x.property⟩, x.property⟩, hx⟩
  obtain ⟨P, hP, hhom⟩ := exists_homogeneous_coordinate_lifts w d hw U' hgraded hs
  refine ⟨P, fun i => ?_, hhom⟩
  obtain ⟨x, hx, he⟩ := hP i
  exact he ▸ hx

omit [Fintype σ] in
theorem weightedBasisGrade_pos (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
    (i : WeightedBasisIndex w d) : 0 < weightedBasisGrade w d i := by
  cases i with
  | inl i => exact hw i
  | inr a => exact Nat.sub_pos_of_lt a.property

omit [Fintype σ] in
theorem weightedBasisGrade_le (w : σ → ℕ) (d : ℕ) (hw : ∀ i, w i ≤ d)
    (i : WeightedBasisIndex w d) : weightedBasisGrade w d i ≤ d := by
  cases i with
  | inl i => exact hw i
  | inr a => exact Nat.sub_le _ _

theorem weightedBasisIndex_finite (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) :
    Finite (WeightedBasisIndex w d) := by
  let : Finite {a : σ →₀ ℕ | Finsupp.weight w a < d} :=
    (Finsupp.finite_of_nat_weight_lt w (fun i => (hw i).ne') d).to_subtype
  infer_instance

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial

variable {σ : Type*} [Fintype σ]
    (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
    (x : weightedSubalgebra w d) {H : ℕ}

theorem weightedBasis_base_height
    (hall : ∀ i : WeightedBasisIndex w d,
      RationalHeightLE ((weightedBasis w d hw).repr x i) H) :
    ∀ i, RationalHeightLE (x.val.base i) H := by
  intro i
  simpa only [weightedBasis_repr_inl] using hall (Sum.inl i)

theorem weightedBasis_polynomial_height (hH : 1 ≤ H)
    (hall : ∀ i : WeightedBasisIndex w d,
      RationalHeightLE ((weightedBasis w d hw).repr x i) H) :
    RationalPolynomialHeightLE x.val.polynomial H := by
  intro α
  by_cases hα : Finsupp.weight w α < d
  · exact hall (Sum.inr ⟨α, hα⟩)
  · have hzero : x.val.polynomial.coeff α = 0 := by
      by_contra hne
      have h := x.property.2 (MvPolynomial.mem_support_iff.mpr hne)
      change Finsupp.weight w α + 1 ≤ d at h
      omega
    rw [hzero]
    exact rationalHeightLE_zero hH

theorem weightedBasis_height_iff (hH : 1 ≤ H) :
    (∀ i : WeightedBasisIndex w d,
      RationalHeightLE ((weightedBasis w d hw).repr x i) H) ↔
    (∀ i, RationalHeightLE (x.val.base i) H) ∧
      RationalPolynomialHeightLE x.val.polynomial H := by
  constructor
  · intro hall
    exact ⟨weightedBasis_base_height w d hw x hall,
      weightedBasis_polynomial_height w d hw x hH hall⟩
  · rintro ⟨hbase, hpoly⟩ (i | α)
    · simpa only [weightedBasis_repr_inl] using hbase i
    · exact hpoly α.val

end Erdos3.PolynomialTranslationLie

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.RealifiedTripleCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

def tripleNeutral : (L × L × L) →ₗ[ℚ] L where
  toFun x := x.2.1 + x.2.2 - x.1
  map_add' x y := by dsimp; abel
  map_smul' r x := by simp [smul_add, smul_sub]

def tripleLeft : (L × L × L) →ₗ[ℚ] L where
  toFun x := x.1 - x.2.2
  map_add' x y := by dsimp; abel
  map_smul' r x := by simp [smul_sub]

def tripleRight : (L × L × L) →ₗ[ℚ] L where
  toFun x := x.1 - x.2.1
  map_add' x y := by dsimp; abel
  map_smul' r x := by simp [smul_sub]

def tripleAssemble (a b c : L) : L × L × L := (a + b + c, a + b, a + c)

@[simp] theorem tripleNeutral_assemble (a b c : L) : tripleNeutral (tripleAssemble a b c) = a := by
  change a + b + (a + c) - (a + b + c) = a
  abel

@[simp] theorem tripleLeft_assemble (a b c : L) : tripleLeft (tripleAssemble a b c) = b := by
  change a + b + c - (a + c) = b
  abel

@[simp] theorem tripleRight_assemble (a b c : L) : tripleRight (tripleAssemble a b c) = c := by
  change a + b + c - (a + b) = c
  abel

theorem tripleAssemble_decompose (x : L × L × L) :
    tripleAssemble (tripleNeutral x) (tripleLeft x) (tripleRight x) = x := by
  apply Prod.ext
  · change (x.2.1 + x.2.2 - x.1) + (x.1 - x.2.2) + (x.1 - x.2.1) = x.1
    abel
  · apply Prod.ext
    · change (x.2.1 + x.2.2 - x.1) + (x.1 - x.2.2) = x.2.1
      abel
    · change (x.2.1 + x.2.2 - x.1) + (x.1 - x.2.1) = x.2.2
      abel

omit [LieAlgebra ℚ L] in
theorem tripleAssemble_lie (a b c a' b' c' : L)
    (hbb : ⁅b, b'⁆ = 0) (hbc : ⁅b, c'⁆ = 0)
    (hcb : ⁅c, b'⁆ = 0) (hcc : ⁅c, c'⁆ = 0) :
    ⁅tripleAssemble a b c, tripleAssemble a' b' c'⁆ =
      tripleAssemble ⁅a, a'⁆ (⁅a, b'⁆ + ⁅b, a'⁆) (⁅a, c'⁆ + ⁅c, a'⁆) := by
  apply Prod.ext
  · change ⁅a + b + c, a' + b' + c'⁆ = _
    simp only [LieRing.add_lie, LieRing.lie_add, hbb, hbc, hcb, hcc, add_zero]
    change _ = ⁅a, a'⁆ + (⁅a, b'⁆ + ⁅b, a'⁆) + (⁅a, c'⁆ + ⁅c, a'⁆)
    abel
  · apply Prod.ext
    · change ⁅a + b, a' + b'⁆ = ⁅a, a'⁆ + (⁅a, b'⁆ + ⁅b, a'⁆)
      simp only [LieRing.add_lie, LieRing.lie_add, hbb, add_zero]
      abel
    · change ⁅a + c, a' + c'⁆ = ⁅a, a'⁆ + (⁅a, c'⁆ + ⁅c, a'⁆)
      simp only [LieRing.add_lie, LieRing.lie_add, hcc, add_zero]
      abel

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

noncomputable def realTripleEquiv :
    (ℝ ⊗[ℚ] (L × L × L)) ≃ₗ[ℝ] ((ℝ ⊗[ℚ] L) × (ℝ ⊗[ℚ] L) × (ℝ ⊗[ℚ] L)) :=
  (TensorProduct.prodRight ℚ ℝ ℝ L (L × L)).trans
    ((LinearEquiv.refl ℝ (ℝ ⊗[ℚ] L)).prodCongr (TensorProduct.prodRight ℚ ℝ ℝ L L))

@[simp] theorem realTripleEquiv_tmul (r : ℝ) (x : L × L × L) :
    realTripleEquiv (r ⊗ₜ[ℚ] x) = (r ⊗ₜ[ℚ] x.1, r ⊗ₜ[ℚ] x.2.1, r ⊗ₜ[ℚ] x.2.2) := rfl

theorem realTripleEquiv_neutral (x : ℝ ⊗[ℚ] (L × L × L)) :
    tripleNeutral (realTripleEquiv x) =
      (tripleNeutral : (L × L × L) →ₗ[ℚ] L).baseChange ℝ x := by
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    simp only [realTripleEquiv_tmul, LinearMap.baseChange_tmul]
    change r ⊗ₜ[ℚ] x.2.1 + r ⊗ₜ[ℚ] x.2.2 - r ⊗ₜ[ℚ] x.1 =
      r ⊗ₜ[ℚ] (x.2.1 + x.2.2 - x.1)
    rw [TensorProduct.tmul_sub, TensorProduct.tmul_add]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem realTripleEquiv_left (x : ℝ ⊗[ℚ] (L × L × L)) :
    tripleLeft (realTripleEquiv x) =
      (tripleLeft : (L × L × L) →ₗ[ℚ] L).baseChange ℝ x := by
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    simp only [realTripleEquiv_tmul, LinearMap.baseChange_tmul]
    change r ⊗ₜ[ℚ] x.1 - r ⊗ₜ[ℚ] x.2.2 = r ⊗ₜ[ℚ] (x.1 - x.2.2)
    rw [TensorProduct.tmul_sub]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem realTripleEquiv_right (x : ℝ ⊗[ℚ] (L × L × L)) :
    tripleRight (realTripleEquiv x) =
      (tripleRight : (L × L × L) →ₗ[ℚ] L).baseChange ℝ x := by
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    simp only [realTripleEquiv_tmul, LinearMap.baseChange_tmul]
    change r ⊗ₜ[ℚ] x.1 - r ⊗ₜ[ℚ] x.2.1 = r ⊗ₜ[ℚ] (x.1 - x.2.1)
    rw [TensorProduct.tmul_sub]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem realTripleEquiv_first (x : ℝ ⊗[ℚ] (L × L × L)) :
    (realTripleEquiv x).1 = realificationLieHom (LieHom.fst ℚ L (L × L)) x := by
  induction x using TensorProduct.inductionOn with
  | tmul r x => rfl
  | add x y hx hy => simp only [map_add, Prod.fst_add, hx, hy]

theorem realTripleEquiv_second (x : ℝ ⊗[ℚ] (L × L × L)) :
    (realTripleEquiv x).2.1 = realificationLieHom
      ((LieHom.fst ℚ L L).comp (LieHom.snd ℚ L (L × L))) x := by
  induction x using TensorProduct.inductionOn with
  | tmul r x => rfl
  | add x y hx hy => simp only [map_add, Prod.fst_add, Prod.snd_add, hx, hy]

theorem realTripleEquiv_third (x : ℝ ⊗[ℚ] (L × L × L)) :
    (realTripleEquiv x).2.2 = realificationLieHom
      ((LieHom.snd ℚ L L).comp (LieHom.snd ℚ L (L × L))) x := by
  induction x using TensorProduct.inductionOn with
  | tmul r x => rfl
  | add x y hx hy => simp only [map_add, Prod.snd_add, hx, hy]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.BCHSmoothPartitionBudget
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieBCHGroup

open Module Manifold MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

variable (e : Basis ι ℝ L) (v : ι → ℝ)

theorem norm_mfderiv_coordinateLine (t : ℝ) :
    letI := basisChartedSpace (hnil := hnil) e
    letI := rightRiemannianBundle (hnil := hnil) e
    ‖mfderiv 𝓘(ℝ) 𝓘(ℝ, ι → ℝ) (coordinateLine (hnil := hnil) e v) t 1‖ = coordinateL2Norm v := by
  let := basisChartedSpace (hnil := hnil) e
  let := rightRiemannianBundle (hnil := hnil) e
  have hv := (congrArg (fun w : ι → ℝ => rightVelocity e (coordinateLine (hnil := hnil) e v t) w)
    (mfderiv_coordinateLine (hnil := hnil) e v t)).trans (rightVelocity_coordinateLine e v t)
  exact (norm_tangent_eq_coordinateL2Norm e (coordinateLine (hnil := hnil) e v t) _).trans
    (congrArg coordinateL2Norm hv)

theorem enorm_mfderiv_coordinateLine (t : ℝ) :
    letI := basisChartedSpace (hnil := hnil) e
    letI := rightRiemannianBundle (hnil := hnil) e
    ‖mfderiv 𝓘(ℝ) 𝓘(ℝ, ι → ℝ) (coordinateLine (hnil := hnil) e v) t 1‖ₑ =
      ENNReal.ofReal (coordinateL2Norm v) := by
  let := basisChartedSpace (hnil := hnil) e
  let := rightRiemannianBundle (hnil := hnil) e
  rw [← ofReal_norm]
  exact congrArg ENNReal.ofReal (norm_mfderiv_coordinateLine e v t)

theorem pathELength_coordinateLine :
    letI := basisChartedSpace (hnil := hnil) e
    letI := rightRiemannianBundle (hnil := hnil) e
    pathELength 𝓘(ℝ, ι → ℝ) (coordinateLine (hnil := hnil) e v) 0 1 =
      ENNReal.ofReal (coordinateL2Norm v) := by
  let := basisChartedSpace (hnil := hnil) e
  let := rightRiemannianBundle (hnil := hnil) e
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  have hf : (fun t : ℝ => ‖mfderiv 𝓘(ℝ) 𝓘(ℝ, ι → ℝ) (coordinateLine (hnil := hnil) e v) t 1‖ₑ) =
      fun _ => ENNReal.ofReal (coordinateL2Norm v) :=
    funext (enorm_mfderiv_coordinateLine e v)
  rw [hf]
  simp

theorem dist_one_le_coordinateL2Norm (g : NilpotentLieBCHGroup L s hnil) :
    letI := rightMetricSpace (hnil := hnil) e
    dist 1 g ≤ coordinateL2Norm (basisHomeomorph e g) := by
  let := basisChartedSpace (hnil := hnil) e
  let := rightRiemannianBundle (hnil := hnil) e
  let := rightMetricSpace (hnil := hnil) e
  have hedist : edist 1 g ≤ ENNReal.ofReal (coordinateL2Norm (basisHomeomorph e g)) := by
    apply (riemannianEDist_le_pathELength
      (contMDiff_coordinateLine e (basisHomeomorph e g) 1).contMDiffOn
      (coordinateLine_zero e _) (by simp only [coordinateLine_one, Homeomorph.symm_apply_apply])
      zero_le_one).trans_eq
    exact pathELength_coordinateLine e _
  rw [dist_edist]
  exact (ENNReal.toReal_mono (by simp) hedist).trans_eq
    (ENNReal.toReal_ofReal (coordinateL2Norm_nonneg _))

theorem dist_le_coordinateL2Norm_mul_inv (x y : NilpotentLieBCHGroup L s hnil) :
    letI := rightMetricSpace (hnil := hnil) e
    dist x y ≤ coordinateL2Norm (basisHomeomorph e (x * y⁻¹)) := by
  let := rightMetricSpace (hnil := hnil) e
  let := rightMetricSpace_isIsometricSMul (hnil := hnil) e
  rw [← dist_mul_right x y y⁻¹, mul_inv_cancel, dist_comm]
  exact dist_one_le_coordinateL2Norm e (x * y⁻¹)

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3

open scoped NNReal

noncomputable def bchBoxMetricConstant (s d H : ℕ) (B : ℝ≥0) : ℝ≥0 :=
  ⟨(d + 1) * bchBoxCoordinateBound s d H B,
    mul_nonneg (by positivity) (bchBoxCoordinateBound_nonneg s d H B.coe_nonneg)⟩

namespace NilpotentLieBCHGroup

open Module

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

variable (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ) {H : ℕ}
  (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
  (hc : ∀ i j k, RationalHeightLE (c i j k) H)

include hstructure hc

theorem dist_le_bchBoxMetricConstant (B : ℝ≥0) (hB : 1 ≤ B) {δ : ℝ} (hδ : 0 ≤ δ)
    (x y : NilpotentLieBCHGroup L s hnil)
    (hx : ∀ i, |e.repr x.coord i| ≤ B) (hy : ∀ i, |e.repr y.coord i| ≤ B)
    (hxy : ∀ i, |e.repr x.coord i - e.repr y.coord i| ≤ δ) :
    letI := rightMetricSpace (hnil := hnil) e
    dist x y ≤ bchBoxMetricConstant s (Fintype.card ι) H B * δ := by
  let := rightMetricSpace (hnil := hnil) e
  have hBr : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hcoord (i : ι) : |basisHomeomorph e (x * y⁻¹) i| ≤
      bchBoxCoordinateBound s (Fintype.card ι) H B * δ :=
    lieBCH_sub_coordinates_bound e c hstructure hc hnil x.coord y.coord hBr hδ hx hy hxy i
  calc
    _ ≤ coordinateL2Norm (basisHomeomorph e (x * y⁻¹)) := dist_le_coordinateL2Norm_mul_inv e x y
    _ ≤ (Fintype.card ι + 1) * (bchBoxCoordinateBound s (Fintype.card ι) H B * δ) :=
      coordinateL2Norm_le_card_bound _
        (mul_nonneg (bchBoxCoordinateBound_nonneg s _ H B.coe_nonneg) hδ) hcoord
    _ = _ := by change _ = ((Fintype.card ι + 1) * bchBoxCoordinateBound s (Fintype.card ι) H B) * δ; ring

theorem lipschitzOn_basisHomeomorph_symm_box (B : ℝ≥0) (hB : 1 ≤ B) :
    letI := rightMetricSpace (hnil := hnil) e
    LipschitzOnWith (bchBoxMetricConstant s (Fintype.card ι) H B)
      (basisHomeomorph (hnil := hnil) e).symm {v | ∀ i, |v i| ≤ B} := by
  let := rightMetricSpace (hnil := hnil) e
  apply LipschitzOnWith.of_dist_le_mul
  intro v hv w hw
  apply dist_le_bchBoxMetricConstant e c hstructure hc B hB dist_nonneg
  · intro i
    change |basisHomeomorph (hnil := hnil) e ((basisHomeomorph (hnil := hnil) e).symm v) i| ≤ _
    simpa only [Homeomorph.apply_symm_apply] using hv i
  · intro i
    change |basisHomeomorph (hnil := hnil) e ((basisHomeomorph (hnil := hnil) e).symm w) i| ≤ _
    simpa only [Homeomorph.apply_symm_apply] using hw i
  · intro i
    change |basisHomeomorph (hnil := hnil) e ((basisHomeomorph (hnil := hnil) e).symm v) i -
      basisHomeomorph (hnil := hnil) e ((basisHomeomorph (hnil := hnil) e).symm w) i| ≤ _
    simpa only [Homeomorph.apply_symm_apply, Real.dist_eq] using dist_le_pi_dist v w i

end NilpotentLieBCHGroup
end Erdos3

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped NNReal

variable {ι κ L M : Type*} [Fintype ι] [Fintype κ]
  [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L] [IsScalarTower ℚ ℝ L]
  [LieRing M] [LieAlgebra ℚ M] [LieAlgebra ℝ M] [IsScalarTower ℚ ℝ M]
  [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul ℝ M] [T2Space M]
  {s t H : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}
  {hM : LieModule.lowerCentralSeries ℚ M M t = ⊥}

theorem dist_linear_lift_le (e : Basis ι ℝ L) (f : Basis κ ℝ M) (σ : M →ₗ[ℝ] L)
    (B : ℝ≥0) (hσB : ∀ i j, |e.repr (σ (f j)) i| ≤ B)
    (c : κ → κ → κ → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = f.repr ⁅f i, f j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H) :
    letI := rightMetricSpace (hnil := hnil) e
    letI := rightMetricSpace (hnil := hM) f
    let C := bchLogMetricConstant t (Fintype.card κ) H 1
    let K := coordinateLipschitzBound (Fintype.card ι) (Fintype.card κ) B *
      ((Fintype.card κ : ℝ≥0) + 1) * C
    ∀ g : NilpotentLieBCHGroup M t hM, dist 1 g < (C⁻¹ : ℝ≥0) →
      dist 1 (⟨σ g.coord⟩ : NilpotentLieBCHGroup L s hnil) ≤ K * dist 1 g := by
  let := rightMetricSpace (hnil := hnil) e
  let := rightMetricSpace (hnil := hM) f
  let C := bchLogMetricConstant t (Fintype.card κ) H 1
  let A := coordinateLipschitzBound (Fintype.card ι) (Fintype.card κ) B
  change ∀ g : NilpotentLieBCHGroup M t hM, dist 1 g < (C⁻¹ : ℝ≥0) →
    dist 1 (⟨σ g.coord⟩ : NilpotentLieBCHGroup L s hnil) ≤
      (A * ((Fintype.card κ : ℝ≥0) + 1) * C : ℝ≥0) * dist 1 g
  intro g hg
  have hC : (0 : ℝ) < C := bchLogMetricConstant_pos t (Fintype.card κ) H 1
  have hnear : (C : ℝ) * dist 1 g < (1 : ℝ≥0) := by
    rw [NNReal.coe_inv] at hg
    change (C : ℝ) * dist 1 g < 1
    have hh := mul_lt_mul_of_pos_left hg hC
    simpa only [mul_inv_cancel₀ hC.ne'] using hh
  have hnorm := norm_coordinates_le_of_near_one f c hstructure hc 1 le_rfl g hnear
  let h : NilpotentLieBCHGroup L s hnil := ⟨σ g.coord⟩
  have hcoord : basisHomeomorph e h = basisCoordinateMap f e σ (basisHomeomorph f g) := by
    change e.equivFun (σ g.coord) = e.equivFun (σ (f.equivFun.symm (f.equivFun g.coord)))
    rw [LinearEquiv.symm_apply_apply]
  calc
    dist 1 h ≤ coordinateL2Norm (basisHomeomorph e h) := dist_one_le_coordinateL2Norm e h
    _ ≤ (A : ℝ) * coordinateL2Norm (basisHomeomorph f g) := by
      rw [hcoord]
      exact basisCoordinateMap_L2_bound f e σ B B.coe_nonneg hσB _
    _ ≤ A * (((Fintype.card κ : ℝ) + 1) * ‖basisHomeomorph f g‖) := by
      apply mul_le_mul_of_nonneg_left _ A.coe_nonneg
      exact coordinateL2Norm_le_card_bound _ (norm_nonneg _) (fun j => by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm (basisHomeomorph f g) j)
    _ ≤ A * (((Fintype.card κ : ℝ) + 1) * ((C : ℝ) * dist 1 g)) := by
      gcongr
    _ = _ := by simp only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]; ring

theorem exists_local_metric_lifts_of_section (e : Basis ι ℝ L) (f : Basis κ ℝ M)
    (φ : L →ₗ⁅ℝ⁆ M) (σ : M →ₗ[ℝ] L) (hσ : Function.RightInverse σ φ)
    (B : ℝ≥0) (hσB : ∀ i j, |e.repr (σ (f j)) i| ≤ B)
    (c : κ → κ → κ → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = f.repr ⁅f i, f j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H) :
    letI := rightMetricSpace (hnil := hnil) e
    letI := rightMetricSpace (hnil := hM) f
    let C := bchLogMetricConstant t (Fintype.card κ) H 1
    let K := coordinateLipschitzBound (Fintype.card ι) (Fintype.card κ) B *
      ((Fintype.card κ : ℝ≥0) + 1) * C
    ∀ g : NilpotentLieBCHGroup M t hM, dist 1 g < (C⁻¹ : ℝ≥0) →
      ∃ h : NilpotentLieBCHGroup L s hnil,
        mapReal φ h = g ∧ dist 1 h ≤ K * dist 1 g := by
  let := rightMetricSpace (hnil := hnil) e
  let := rightMetricSpace (hnil := hM) f
  dsimp only
  intro g hg
  exact ⟨⟨σ g.coord⟩, ext (hσ g.coord), dist_linear_lift_le e f σ B hσB c hstructure hc g hg⟩

theorem exists_local_metric_lifts_on_image (e : Basis ι ℝ L) (f : Basis κ ℝ M)
    (φ : L →ₗ⁅ℝ⁆ M) (σ : M →ₗ[ℝ] L)
    (hσ : (φ.toLinearMap.comp σ).comp φ.toLinearMap = φ.toLinearMap)
    (B : ℝ≥0) (hσB : ∀ i j, |e.repr (σ (f j)) i| ≤ B)
    (c : κ → κ → κ → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = f.repr ⁅f i, f j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H) :
    letI := rightMetricSpace (hnil := hnil) e
    letI := rightMetricSpace (hnil := hM) f
    let C := bchLogMetricConstant t (Fintype.card κ) H 1
    let K := coordinateLipschitzBound (Fintype.card ι) (Fintype.card κ) B *
      ((Fintype.card κ : ℝ≥0) + 1) * C
    ∀ g ∈ (mapReal (hnil := hnil) (hM := hM) φ).range, dist 1 g < (C⁻¹ : ℝ≥0) →
      ∃ h : NilpotentLieBCHGroup L s hnil,
        mapReal φ h = g ∧ dist 1 h ≤ K * dist 1 g := by
  let := rightMetricSpace (hnil := hnil) e
  let := rightMetricSpace (hnil := hM) f
  dsimp only
  intro g hgrange hg
  obtain ⟨x, hx⟩ := hgrange
  have hcoord : φ x.coord = g.coord := congrArg NilpotentLieBCHGroup.coord hx
  have hs := DFunLike.congr_fun hσ x.coord
  change φ (σ (φ x.coord)) = φ x.coord at hs
  rw [hcoord] at hs
  exact ⟨⟨σ g.coord⟩, ext hs, dist_linear_lift_le e f σ B hσB c hstructure hc g hg⟩

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3

open Module

theorem coordinateL2Norm_smul {ι : Type*} [Fintype ι] (r : ℝ) (v : ι → ℝ) :
    coordinateL2Norm (r • v) = |r| * coordinateL2Norm v := by
  unfold coordinateL2Norm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]

namespace NilpotentLieBCHGroup

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

def realBCHLine (v : L) (r : ℝ) : NilpotentLieBCHGroup L s hnil := ⟨r • v⟩

theorem realBCHLine_zero (v : L) : realBCHLine (hnil := hnil) v 0 = 1 := by
  apply ext
  exact zero_smul ℝ v

theorem realBCHLine_one (v : L) : realBCHLine (hnil := hnil) v 1 = ⟨v⟩ := by
  apply ext
  exact one_smul ℝ v

theorem realBCHLine_add (v : L) (r t : ℝ) :
    realBCHLine (hnil := hnil) v (r + t) = realBCHLine v r * realBCHLine v t := by
  apply ext
  change (r + t) • v = lieBCH s (r • v) (t • v)
  rw [lieBCH_eq_add_of_lie_eq_zero hnil (by simp [smul_lie, lie_smul]), add_smul]

theorem realBCHLine_commute (v : L) (hv : ∀ w : L, ⁅v, w⁆ = 0)
    (r : ℝ) (g : NilpotentLieBCHGroup L s hnil) : Commute (realBCHLine v r) g := by
  apply commute_of_lie_eq_zero
  change ⁅r • v, g.coord⁆ = 0
  rw [smul_lie, hv, smul_zero]

variable [IsScalarTower ℚ ℝ L] {ι : Type*} [Fintype ι] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]

theorem realBCHLine_dist_one_le (e : Basis ι ℝ L) (v : L) (r : ℝ) :
    letI := rightMetricSpace (hnil := hnil) e
    dist (realBCHLine (hnil := hnil) v r) 1 ≤ |r| * coordinateL2Norm (e.equivFun v) := by
  let := rightMetricSpace (hnil := hnil) e
  rw [dist_comm]
  apply (dist_one_le_coordinateL2Norm e (realBCHLine v r)).trans_eq
  change coordinateL2Norm (e.equivFun (r • v)) = _
  rw [map_smul, coordinateL2Norm_smul]

end NilpotentLieBCHGroup
end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem exists_bchBoxMetricConstant_exp_bound (s r : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ (d H : ℕ) (B : ℝ≥0) (p : ℝ),
      0 ≤ p → (d : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (B : ℝ) ≤ Real.exp ((p + 2) ^ r) →
      (bchBoxMetricConstant s d H B : ℝ) ≤ Real.exp ((p + D) ^ D) := by
  obtain ⟨C, hC, hheight⟩ := exists_bchCoordinateHeight_exp_budget s
  let D := C + 2 * s + r + 10
  refine ⟨D, by dsimp [D]; omega, ?_⟩
  intro d H B p hp hd hH hB
  let t : ℝ := p + D
  have hD3 : (3 : ℝ) ≤ D := by exact_mod_cast (show 3 ≤ D by dsimp [D]; omega)
  have ht : 3 ≤ t := by dsimp [t]; linarith
  have hp2 : p + 2 ≤ t := by dsimp [t]; linarith
  have hd1 : (d : ℝ) + 1 ≤ t := by dsimp [t]; linarith
  have hs1 : (s : ℝ) + 1 ≤ t := by
    have h : (s : ℝ) + 1 ≤ D := by exact_mod_cast (show s + 1 ≤ D by dsimp [D]; omega)
    dsimp [t]
    linarith
  have hbase : 2 * (d : ℝ) + 1 ≤ t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
  have hpoly : ((d : ℝ) + 1) * (((s : ℝ) + 1) * (2 * d + 1) ^ s) * (2 * d) * s ≤
      t ^ (2 * s + 5) := by
    calc
      _ ≤ t * (t * (t ^ 2) ^ s) * t ^ 2 * t := by
        gcongr <;> linarith
      _ = _ := by rw [← pow_mul, pow_add]; ring
  have hpolyexp : ((d : ℝ) + 1) * (((s : ℝ) + 1) * (2 * d + 1) ^ s) * (2 * d) * s ≤
      Real.exp (t ^ (D - 1)) := by
    apply hpoly.trans
    apply (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ t)
      (by dsimp [D]; omega : 2 * s + 5 ≤ D - 1)).trans
    linarith [Real.add_one_le_exp (t ^ (D - 1))]
  have hcoef : (bchCoordinateHeight s d H : ℝ) ≤ Real.exp (t ^ (D - 1)) := by
    apply (hheight d H p hp hd hH).trans
    apply Real.exp_le_exp.mpr
    have hCD : (C : ℝ) ≤ D := by exact_mod_cast (show C ≤ D by dsimp [D]; omega)
    apply (pow_le_pow_left₀ (by positivity) (show p + C ≤ t by dsimp [t]; linarith) C).trans
    exact pow_le_pow_right₀ (by linarith) (by dsimp [D]; omega)
  have hlength : ((s * (2 * d + 1) : ℕ) : ℝ) ≤ t ^ 3 := by
    push_cast
    calc
      _ ≤ t * t ^ 2 := mul_le_mul (by linarith) hbase (by positivity) (by linarith)
      _ = _ := by ring
  have hinput : (B : ℝ) ^ (s * (2 * d + 1)) ≤ Real.exp (t ^ (D - 1)) := by
    calc
      _ ≤ (Real.exp ((p + 2) ^ r)) ^ (s * (2 * d + 1)) :=
        pow_le_pow_left₀ B.coe_nonneg hB _
      _ = Real.exp (((s * (2 * d + 1) : ℕ) : ℝ) * (p + 2) ^ r) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (t ^ 3 * t ^ r) := Real.exp_le_exp.mpr
        (mul_le_mul hlength (pow_le_pow_left₀ (by linarith) hp2 r) (by positivity) (by positivity))
      _ = Real.exp (t ^ (r + 3)) := by rw [← pow_add, Nat.add_comm 3 r]
      _ ≤ Real.exp (t ^ (D - 1)) := Real.exp_le_exp.mpr
        (pow_le_pow_right₀ (by linarith) (by dsimp [D]; omega))
  change ((d : ℝ) + 1) * bchBoxCoordinateBound s d H B ≤ _
  unfold bchBoxCoordinateBound
  push_cast
  calc
    _ = (((d : ℝ) + 1) * (((s : ℝ) + 1) * (2 * d + 1) ^ s) * (2 * d) * s) *
        bchCoordinateHeight s d H * (B : ℝ) ^ (s * (2 * d + 1)) := by ring
    _ ≤ Real.exp (t ^ (D - 1)) * Real.exp (t ^ (D - 1)) * Real.exp (t ^ (D - 1)) :=
      mul_le_mul (mul_le_mul hpolyexp hcoef (by positivity) (by positivity)) hinput
        (by positivity) (by positivity)
    _ = Real.exp (3 * t ^ (D - 1)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (t ^ D) := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ t * t ^ (D - 1) := mul_le_mul_of_nonneg_right ht (by positivity)
        _ = _ := by rw [← pow_succ', Nat.sub_add_cancel (by dsimp [D]; omega : 1 ≤ D)]
    _ = _ := rfl

namespace NilpotentLieBCHGroup

open Module

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s H : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem lipschitzOn_quotient_basisHomeomorph_symm_box
    (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
    (hΓ : IsClosed (Γ : Set (NilpotentLieBCHGroup L s hnil))) (B : ℝ≥0) (hB : 1 ≤ B) :
    letI := quotientMetricSpace e Γ hΓ
    LipschitzOnWith (bchBoxMetricConstant s (Fintype.card ι) H B)
      (fun v : ι → ℝ => (QuotientGroup.mk ((basisHomeomorph e).symm v) : _ ⧸ Γ))
      {v | ∀ i, |v i| ≤ B} := by
  let := rightMetricSpace (hnil := hnil) e
  let := quotientMetricSpace e Γ hΓ
  simpa only [one_mul, Function.comp_def] using
    (quotientMetricSpace_lipschitz_mk e Γ hΓ).comp_lipschitzOnWith
      (lipschitzOn_basisHomeomorph_symm_box e c hstructure hc B hB)

end NilpotentLieBCHGroup

end Erdos3

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped NNReal

theorem exists_coordinateBox_metric_cover {ι L : Type*} [Fintype ι]
    [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L] [IsScalarTower ℚ ℝ L]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
    {s H : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}
    (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H) (B : ℝ≥0) (hB : 1 ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    let K := bchBoxMetricConstant s (Fintype.card ι) H B
    let N := boxCoverMeshCount B K ε
    ∃ centers : (ι → Fin (N + 1)) → coordinateBox (hnil := hnil) e B,
      letI := rightMetricSpace (hnil := hnil) e
      ∀ x : coordinateBox (hnil := hnil) e B, ∃ j, dist x (centers j) ≤ ε := by
  let K := bchBoxMetricConstant s (Fintype.card ι) H B
  let N := boxCoverMeshCount B K ε
  have hN : 0 < N := boxCoverMeshCount_pos _ _ _
  let centers : (ι → Fin (N + 1)) → coordinateBox (hnil := hnil) e B := fun k =>
    ⟨(basisHomeomorph (hnil := hnil) e).symm (uniformBoxGrid B N k), by
      intro i
      change |basisHomeomorph (hnil := hnil) e
        ((basisHomeomorph (hnil := hnil) e).symm (uniformBoxGrid B N k)) i| ≤ B
      rw [Homeomorph.apply_symm_apply]
      exact uniformBoxGrid_mem B.coe_nonneg hN k i⟩
  refine ⟨centers, ?_⟩
  let := rightMetricSpace (hnil := hnil) e
  intro x
  obtain ⟨j, hj⟩ := exists_uniformBoxGrid_approx (lt_of_lt_of_le zero_lt_one hB) hN
    (basisHomeomorph (hnil := hnil) e x.val) x.property
  refine ⟨j, ?_⟩
  have h := (lipschitzOn_basisHomeomorph_symm_box (hnil := hnil) e c hstructure hc B hB).dist_le_mul
    (basisHomeomorph (hnil := hnil) e x.val) x.property
    (uniformBoxGrid B N j) (uniformBoxGrid_mem B.coe_nonneg hN j)
  have hdist := h.trans ((mul_le_mul_of_nonneg_left hj K.coe_nonneg).trans (boxCoverMeshCount_error K hε))
  simpa only [centers, Subtype.dist_eq, Homeomorph.symm_apply_apply] using hdist

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3

noncomputable def bchInjectivityRadius (s d H l : ℕ) : ℝ :=
  1 / (4 * ((l : ℝ) + 1) * (bchBoxCoordinateBound s d H 1 + 1))

theorem bchInjectivityRadius_pos (s d H l : ℕ) : 0 < bchInjectivityRadius s d H l := by
  have := bchBoxCoordinateBound_nonneg s d H (B := 1) (by norm_num)
  unfold bchInjectivityRadius
  positivity

theorem bchInjectivityRadius_le_one (s d H l : ℕ) : bchInjectivityRadius s d H l ≤ 1 := by
  have hA := bchBoxCoordinateBound_nonneg s d H (B := 1) (by norm_num)
  unfold bchInjectivityRadius
  apply (div_le_one (by positivity)).mpr
  nlinarith [Nat.cast_nonneg (α := ℝ) l]

theorem bchInjectivityRadius_separation (s d H l : ℕ) (hl : 0 < l) :
    bchBoxCoordinateBound s d H 1 * (2 * bchInjectivityRadius s d H l) < 1 / (l : ℝ) := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hl1 : (0 : ℝ) < l + 1 := by positivity
  have hA := bchBoxCoordinateBound_nonneg s d H (B := 1) (by norm_num)
  have hA1 : 0 < bchBoxCoordinateBound s d H 1 + 1 := by linarith
  have hr := bchInjectivityRadius_pos s d H l
  calc
    _ ≤ (bchBoxCoordinateBound s d H 1 + 1) * (2 * bchInjectivityRadius s d H l) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 1 / (2 * ((l : ℝ) + 1)) := by
      unfold bchInjectivityRadius
      field_simp
      ring
    _ < 1 / (l : ℝ) := one_div_lt_one_div_of_lt hl' (by linarith)

namespace NilpotentLieBCHGroup

open Module

theorem quotient_coordinate_injOn
    {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
    [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
    [ContinuousSMul ℝ L] [T2Space L]
    {s H : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}
    (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l)
    (hgrid : ∀ g ∈ Γ, e.equivFun g.coord ∈ realDenominatorGrid l)
    (z : NilpotentLieBCHGroup L s hnil) :
    Set.InjOn (fun v : ι → ℝ => (QuotientGroup.mk (z * (basisHomeomorph e).symm v) : _ ⧸ Γ))
      {v | ∀ i, |v i| ≤ bchInjectivityRadius s (Fintype.card ι) H l} :=
  quotient_coordinate_injOn_of_radius e c hstructure hc Γ l hl hgrid
    (bchInjectivityRadius_pos _ _ _ _).le (bchInjectivityRadius_le_one _ _ _ _)
    (bchInjectivityRadius_separation _ _ _ _ hl) z

end NilpotentLieBCHGroup

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem exists_bch_partition_input_exp_bound (s a C₀ : ℕ) (hC₀ : 2 ≤ C₀) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (d H : ℕ) (p : ℝ),
      0 ≤ p → (d : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      let B : ℝ≥0 := ⟨Real.exp ((p + C₀) ^ C₀), Real.exp_nonneg _⟩
      (B : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
      (bchBoxMetricConstant s d H B : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
      Real.exp ((p + 2) ^ a) ≤ Real.exp ((p + C) ^ C) := by
  obtain ⟨C₁, hC₁, hchart⟩ := exists_bchBoxMetricConstant_exp_bound s C₀
  let C := C₀ + C₁ + a + 4
  have hC : 2 ≤ C := by dsimp [C]; omega
  refine ⟨C, hC, ?_⟩
  intro d H p hp hd hH
  dsimp only
  have hBp := shifted_power_self_mono (C := C₀) (D := C) hp
    (by omega) (by dsimp [C]; omega)
  refine ⟨Real.exp_le_exp.mpr hBp, ?_, ?_⟩
  · have hKr := hchart d H ⟨Real.exp ((p + C₀) ^ C₀), Real.exp_nonneg _⟩ (p + C₀)
      (by positivity) (hd.trans (by linarith [Nat.cast_nonneg (α := ℝ) C₀]))
      (hH.trans (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) C₀])))
      (Real.exp_le_exp.mpr (pow_le_pow_left₀ (by positivity) (by linarith) C₀))
    apply hKr.trans
    apply Real.exp_le_exp.mpr
    have hbase : p + C₀ + C₁ ≤ p + C := by
      have h : (C₀ : ℝ) + C₁ ≤ C := by
        exact_mod_cast (show C₀ + C₁ ≤ C by dsimp [C]; omega)
      linarith
    apply (pow_le_pow_left₀ (by positivity) hbase C₁).trans
    have hC' : (2 : ℝ) ≤ C := by exact_mod_cast hC
    exact pow_le_pow_right₀ (by linarith) (by dsimp [C]; omega)
  · apply Real.exp_le_exp.mpr
    have hC' : (2 : ℝ) ≤ C := by exact_mod_cast hC
    apply (pow_le_pow_left₀ (by linarith) (show p + 2 ≤ p + C by linarith) a).trans
    exact pow_le_pow_right₀ (by linarith) (by dsimp [C]; omega)

end Erdos3

end

section

namespace Erdos3

theorem inverse_radius_product_exp_bound {A l q : ℝ} (hA : 0 ≤ A)
    (hq : 0 ≤ q) (hAq : A ≤ Real.exp q) (hlq : l ≤ Real.exp q) :
    4 * (l + 1) * (A + 1) ≤ Real.exp (2 * q + 16) := by
  have h1 := Real.one_le_exp hq
  have h16 : (16 : ℝ) ≤ Real.exp 16 := by linarith [Real.add_one_le_exp (16 : ℝ)]
  calc
    _ ≤ 4 * (2 * Real.exp q) * (2 * Real.exp q) := by gcongr <;> linarith
    _ = 16 * Real.exp (2 * q) := by rw [show 2 * q = q + q by ring, Real.exp_add]; ring
    _ ≤ Real.exp 16 * Real.exp (2 * q) := mul_le_mul_of_nonneg_right h16 (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem enlarged_power_dominates_twice_add_sixteen {p : ℝ} (hp : 0 ≤ p)
    (C : ℕ) (hC : 2 ≤ C) :
    2 * (p + C) ^ C + 16 ≤ (p + (C + 5 : ℕ)) ^ (C + 5) := by
  let t : ℝ := p + (C + 5 : ℕ)
  have ht : 7 ≤ t := by
    have hC' : (2 : ℝ) ≤ C := by exact_mod_cast hC
    dsimp [t]
    push_cast
    linarith
  have hpow : 1 ≤ t ^ C := one_le_pow₀ (by linarith)
  have hq : (p + C) ^ C ≤ t ^ C := by
    apply pow_le_pow_left₀ (by positivity)
    dsimp [t]
    push_cast
    linarith
  calc
    _ ≤ 18 * t ^ C := by linarith
    _ ≤ t ^ 2 * t ^ C := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = t ^ (C + 2) := by rw [← pow_add, Nat.add_comm]
    _ ≤ t ^ (C + 5) := pow_le_pow_right₀ (by linarith) (by omega)

theorem exists_bchInjectivityRadius_inv_exp_bound (s : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ (d H l : ℕ) (p : ℝ),
      0 ≤ p → (d : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      1 / bchInjectivityRadius s d H l ≤ Real.exp ((p + D) ^ D) := by
  obtain ⟨C, hC, hbound⟩ := exists_bchBoxMetricConstant_exp_bound s 0
  refine ⟨C + 5, by omega, ?_⟩
  intro d H l p hp hd hH hl
  let A := bchBoxCoordinateBound s d H 1
  have hA : 0 ≤ A := bchBoxCoordinateBound_nonneg _ _ _ (by norm_num)
  have hAq : A ≤ Real.exp ((p + C) ^ C) := by
    apply le_trans (show A ≤ (bchBoxMetricConstant s d H 1 : ℝ) from ?_)
      (hbound d H 1 p hp hd hH ?_)
    · change A ≤ ((d : ℝ) + 1) * A
      nlinarith [Nat.cast_nonneg (α := ℝ) d]
    · simpa only [NNReal.coe_one, pow_zero] using Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)
  have hC' : (2 : ℝ) ≤ C := by exact_mod_cast hC
  have hpq : p ≤ (p + C) ^ C := by
    apply (show p ≤ p + C by linarith).trans
    simpa only [pow_one] using
      pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ p + C) (by omega : 1 ≤ C)
  have hlq := hl.trans (Real.exp_le_exp.mpr hpq)
  have hproduct := inverse_radius_product_exp_bound hA
    (by positivity : 0 ≤ (p + C) ^ C) hAq hlq
  calc
    1 / bchInjectivityRadius s d H l = 4 * ((l : ℝ) + 1) * (A + 1) := by
      simp only [bchInjectivityRadius, A, one_div_one_div]
    _ ≤ Real.exp (2 * (p + C) ^ C + 16) := hproduct
    _ ≤ _ := Real.exp_le_exp.mpr (enlarged_power_dominates_twice_add_sixteen hp C hC)

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem bchBoxCoordinateBound_le_bchBoxMetricConstant (s d H : ℕ) (B : ℝ≥0) :
    bchBoxCoordinateBound s d H B ≤ (bchBoxMetricConstant s d H B : ℝ) := by
  change bchBoxCoordinateBound s d H B ≤ ((d : ℝ) + 1) * bchBoxCoordinateBound s d H B
  have := bchBoxCoordinateBound_nonneg s d H B.coe_nonneg
  nlinarith [Nat.cast_nonneg (α := ℝ) d]

theorem exists_bchInverseBoxConstant_exp_bound (s a : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ (d H : ℕ) (B : ℝ≥0) (p : ℝ),
      0 ≤ p → (d : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (B : ℝ) ≤ Real.exp ((p + 2) ^ a) →
      (bchInverseBoxConstant s d H B : ℝ) ≤ Real.exp ((p + D) ^ D) := by
  obtain ⟨C₁, hC₁, hbox⟩ := exists_bchBoxMetricConstant_exp_bound s a
  obtain ⟨C₂, hC₂, hone⟩ := exists_bchBoxMetricConstant_exp_bound s 0
  let C := C₁ + C₂ + a + 4
  have hC : 2 ≤ C := by dsimp [C]; omega
  refine ⟨C + 5, by omega, ?_⟩
  intro d H B p hp hd hH hB
  let q := (p + C) ^ C
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hC' : (2 : ℝ) ≤ C := by exact_mod_cast hC
  have hBq : (B : ℝ) ≤ Real.exp q := by
    apply hB.trans
    apply Real.exp_le_exp.mpr
    apply (pow_le_pow_left₀ (by linarith) (show p + 2 ≤ p + C by linarith) a).trans
    exact pow_le_pow_right₀ (by linarith) (by dsimp [C]; omega)
  have hAq : bchBoxCoordinateBound s d H B ≤ Real.exp q :=
    (bchBoxCoordinateBound_le_bchBoxMetricConstant s d H B).trans
      ((hbox d H B p hp hd hH hB).trans (Real.exp_le_exp.mpr
        (shifted_power_self_mono (C := C₁) (D := C) hp (by omega) (by dsimp [C]; omega))))
  have hA1q : bchBoxCoordinateBound s d H 1 ≤ Real.exp q := by
    apply (bchBoxCoordinateBound_le_bchBoxMetricConstant s d H 1).trans
    have hunit : ((1 : ℝ≥0) : ℝ) ≤ Real.exp ((p + 2) ^ 0) := by
      simpa only [NNReal.coe_one, pow_zero] using
        Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)
    apply (hone d H 1 p hp hd hH hunit).trans
    exact Real.exp_le_exp.mpr
      (shifted_power_self_mono (C := C₂) (D := C) hp (by omega) (by dsimp [C]; omega))
  have hnum : bchBoxCoordinateBound s d H B + 2 * (B : ℝ) ≤ 3 * Real.exp q := by linarith
  have hden : bchBoxCoordinateBound s d H 1 + 1 ≤ 2 * Real.exp q := by
    linarith [Real.one_le_exp hq]
  have h6 : (6 : ℝ) ≤ Real.exp 16 := by linarith [Real.add_one_le_exp (16 : ℝ)]
  change (bchBoxCoordinateBound s d H B + 2 * (B : ℝ)) *
    (bchBoxCoordinateBound s d H 1 + 1) ≤ _
  calc
    _ ≤ (3 * Real.exp q) * (2 * Real.exp q) :=
      mul_le_mul hnum hden (by have := bchBoxCoordinateBound_nonneg s d H (B := 1) (by norm_num); linarith)
        (by positivity)
    _ = 6 * Real.exp (2 * q) := by rw [show 2 * q = q + q by ring, Real.exp_add]; ring
    _ ≤ Real.exp 16 * Real.exp (2 * q) := mul_le_mul_of_nonneg_right h6 (Real.exp_nonneg _)
    _ = Real.exp (2 * q + 16) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (enlarged_power_dominates_twice_add_sixteen hp C hC)

namespace NilpotentLieBCHGroup

open Module

theorem exists_uniform_inverse_chart_lipschitz_exp_bound (s a : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {ι L : Type*} [Fintype ι]
      [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L] [IsScalarTower ℚ ℝ L]
      [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
      (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ) (H : ℕ) (p : ℝ)
      (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) (B : ℝ≥0),
      (∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k) →
      (∀ i j k, RationalHeightLE (c i j k) H) →
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      1 ≤ B → (B : ℝ) ≤ Real.exp ((p + 2) ^ a) →
      letI := rightMetricSpace (hnil := hnil) e
      ∃ K : ℝ≥0, (K : ℝ) ≤ Real.exp ((p + D) ^ D) ∧
        LipschitzOnWith K (basisHomeomorph (hnil := hnil) e)
          {g | ∀ i, |e.repr g.coord i| ≤ B} := by
  obtain ⟨D, hD, hbudget⟩ := exists_bchInverseBoxConstant_exp_bound s a
  refine ⟨D, hD, ?_⟩
  intro ι L _ _ _ _ _ _ _ _ _ e c H p hnil B hstructure hc hp hd hH hB hBp
  let := rightMetricSpace (hnil := hnil) e
  exact ⟨bchInverseBoxConstant s (Fintype.card ι) H B,
    hbudget _ _ _ _ hp hd hH hBp, lipschitzOn_basisHomeomorph_box e c hstructure hc B hB⟩

end NilpotentLieBCHGroup
end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem bchLogMetricConstant_le_inverseBoxConstant (s d H : ℕ) :
    bchLogMetricConstant s d H 1 ≤ bchInverseBoxConstant s d H 1 := by
  change bchBoxCoordinateBound s d H 1 + 1 ≤
    (bchBoxCoordinateBound s d H 1 + 2 * (1 : ℝ)) * (bchBoxCoordinateBound s d H 1 + 1)
  have := bchBoxCoordinateBound_nonneg s d H (B := 1) (by norm_num)
  nlinarith

theorem smooth_partition_cost_le_exp (n d : ℕ) (A K C B r : ℝ≥0) {q : ℝ}
    (hq : 0 ≤ q) (hn : (n : ℝ) ≤ Real.exp q) (hd : (d : ℝ) ≤ Real.exp q)
    (hA : (A : ℝ) ≤ Real.exp q) (hK : (K : ℝ) ≤ Real.exp q)
    (hC : (C : ℝ) ≤ Real.exp q) (hB : (B : ℝ) ≤ Real.exp q)
    (hr : 1 / (r : ℝ) ≤ Real.exp q) :
    (((n + 1) * ((d * A / r) * K + 1 / (r / (4 * (C * B ^ 2))))) : ℝ≥0) ≤
      Real.exp (5 * q + 16) := by
  have h1 : (d : ℝ) * A / r * K ≤ Real.exp q ^ 4 := by
    calc
      _ = (d : ℝ) * A * (1 / r) * K := by ring
      _ ≤ Real.exp q * Real.exp q * Real.exp q * Real.exp q := by gcongr
      _ = _ := by ring
  have h2 : 1 / ((r : ℝ) / (4 * ((C : ℝ) * (B : ℝ) ^ 2))) ≤ 4 * Real.exp q ^ 4 := by
    calc
      _ = 4 * ((C : ℝ) * ((B : ℝ) * B) * (1 / r)) := by rw [one_div_div]; ring
      _ ≤ 4 * (Real.exp q * (Real.exp q * Real.exp q) * Real.exp q) := by gcongr
      _ = _ := by ring
  have hn1 : (n : ℝ) + 1 ≤ 2 * Real.exp q := by linarith [Real.one_le_exp hq]
  change ((n : ℝ) + 1) * ((d : ℝ) * A / r * K + 1 / ((r : ℝ) / (4 * ((C : ℝ) * (B : ℝ) ^ 2)))) ≤ _
  calc
    _ ≤ (2 * Real.exp q) * (Real.exp q ^ 4 + 4 * Real.exp q ^ 4) := by gcongr
    _ = 10 * Real.exp q ^ 5 := by ring
    _ = 10 * Real.exp (5 * q) := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ Real.exp 16 * Real.exp (5 * q) := by
      apply mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
      linarith [Real.add_one_le_exp (16 : ℝ)]
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem smooth_partition_power_budget (T n d : ℕ) (hT : 2 ≤ T)
    (A K C B r : ℝ≥0) {p : ℝ} (hp : 0 ≤ p)
    (hn : (n : ℝ) ≤ Real.exp ((p + T) ^ T)) (hd : (d : ℝ) ≤ Real.exp ((p + T) ^ T))
    (hA : (A : ℝ) ≤ Real.exp ((p + T) ^ T)) (hK : (K : ℝ) ≤ Real.exp ((p + T) ^ T))
    (hC : (C : ℝ) ≤ Real.exp ((p + T) ^ T)) (hB : (B : ℝ) ≤ Real.exp ((p + T) ^ T))
    (hr : 1 / (r : ℝ) ≤ Real.exp ((p + T) ^ T)) :
    (((n + 1) * ((d * A / r) * K + 1 / (r / (4 * (C * B ^ 2))))) : ℝ≥0) ≤
      Real.exp ((p + (T + 21 : ℕ)) ^ (T + 21)) := by
  apply (smooth_partition_cost_le_exp n d A K C B r (by positivity) hn hd hA hK hC hB hr).trans
  apply Real.exp_le_exp.mpr
  let t : ℝ := p + (T + 21 : ℕ)
  have ht : 21 ≤ t := by dsimp [t]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) T]
  have hpow : 1 ≤ t ^ T := one_le_pow₀ (by linarith)
  have hq : (p + T) ^ T ≤ t ^ T :=
    pow_le_pow_left₀ (by positivity) (by dsimp [t]; push_cast; linarith) T
  calc
    _ ≤ 21 * t ^ T := by linarith
    _ ≤ t * t ^ T := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = t ^ (T + 1) := (pow_succ' t T).symm
    _ ≤ t ^ (T + 21) := pow_le_pow_right₀ (by linarith) (by omega)
    _ = _ := rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.WeightedLinearPolynomialRestriction
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators

variable {σ τ : Type*} [Fintype σ] [Fintype τ]

noncomputable def linearCoordinatePolynomial
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (i : σ) : MvPolynomial τ ℚ := by
  classical
  exact ∑ j, A (Pi.single j 1) i • X j

noncomputable def polynomialLinearRestriction
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) :
    MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial τ ℚ :=
  aeval (linearCoordinatePolynomial A)

omit [Fintype σ] in
theorem linearMap_apply_sum_coordinates [DecidableEq τ]
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (x : τ → ℚ) (i : σ) :
    ∑ j, A (Pi.single j 1) i * x j = A x i := by
  classical
  have hx : (∑ j, x j • Pi.single j (1 : ℚ)) = x := by
    ext j
    simp [Pi.single_apply]
  conv_rhs => rw [← hx]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

omit [Fintype σ] in
@[simp] theorem polynomialLinearRestriction_X
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (i : σ) :
    polynomialLinearRestriction A (X i) = linearCoordinatePolynomial A i := by
  simp [polynomialLinearRestriction]

omit [Fintype σ] in
@[simp] theorem polynomialLinearRestriction_C
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (r : ℚ) :
    polynomialLinearRestriction A (C r) = C r := by
  simp [polynomialLinearRestriction]

omit [Fintype σ] in
@[simp] theorem eval_linearCoordinatePolynomial
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (x : τ → ℚ) (i : σ) :
    eval x (linearCoordinatePolynomial A i) = A x i := by
  classical
  simp only [linearCoordinatePolynomial, map_sum, ← C_mul', map_mul, eval_C, eval_X]
  exact linearMap_apply_sum_coordinates A x i

omit [Fintype σ] in
@[simp] theorem scalarDirectionalDerivative_linearCoordinatePolynomial
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (z : τ → ℚ) (i : σ) :
    scalarDirectionalDerivative z (linearCoordinatePolynomial A i) = C (A z i) := by
  classical
  rw [linearCoordinatePolynomial, map_sum]
  simp only [Derivation.map_smul, scalarDirectionalDerivative_X]
  simp only [← C_mul', ← map_mul]
  rw [← map_sum, linearMap_apply_sum_coordinates]

omit [Fintype σ] in
theorem eval_polynomialLinearRestriction
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (x : τ → ℚ) (P : MvPolynomial σ ℚ) :
    eval x (polynomialLinearRestriction A P) = eval (A x) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem scalarDirectionalDerivative_linearRestriction
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (z : τ → ℚ) (P : MvPolynomial σ ℚ) :
    scalarDirectionalDerivative z (polynomialLinearRestriction A P) =
      polynomialLinearRestriction A (scalarDirectionalDerivative (A z) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

omit [Fintype σ] in
@[simp] theorem coeff_zero_polynomialLinearRestriction
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (P : MvPolynomial σ ℚ) :
    (polynomialLinearRestriction A P).coeff 0 = P.coeff 0 := by
  have h := eval_polynomialLinearRestriction A 0 P
  simpa only [map_zero, eval_zero, constantCoeff_eq] using h

omit [Fintype σ] in
theorem polynomialTranslate_linearCoordinatePolynomial
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (z : τ → ℚ) (i : σ) :
    polynomialTranslate z (linearCoordinatePolynomial A i) =
      linearCoordinatePolynomial A i + C (A z i) := by
  classical
  rw [linearCoordinatePolynomial, map_sum]
  simp only [map_smul, polynomialTranslate_X, smul_add, Finset.sum_add_distrib]
  congr 1
  simp only [← C_mul', ← map_mul]
  rw [← map_sum, linearMap_apply_sum_coordinates]

omit [Fintype σ] in
theorem polynomialLinearRestriction_translate
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (z : τ → ℚ) (P : MvPolynomial σ ℚ) :
    polynomialLinearRestriction A (polynomialTranslate (A z) P) =
      polynomialTranslate z (polynomialLinearRestriction A P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, polynomialTranslate_linearCoordinatePolynomial]

end Erdos3

end

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators

variable {σ τ : Type*} [Fintype τ]

theorem polynomialTranslationPath_linearCoordinatePolynomial
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (z : τ → ℚ) (i : σ) :
    polynomialTranslationPath z (linearCoordinatePolynomial A i) =
      Polynomial.C (linearCoordinatePolynomial A i) -
        Polynomial.C (C (A z i)) * Polynomial.X := by
  classical
  have hsum : (∑ j, A (Pi.single j 1) i • C (z j)) = (C (A z i) : MvPolynomial τ ℚ) := by
    simp only [← C_mul', ← map_mul, ← map_sum, linearMap_apply_sum_coordinates]
  rw [linearCoordinatePolynomial, map_sum]
  simp only [map_smul, polynomialTranslationPath_X, smul_sub,
    Finset.sum_sub_distrib, ← smul_mul_assoc, Polynomial.smul_C]
  rw [← map_sum, ← Finset.sum_mul, ← map_sum, hsum]

theorem polynomialLinearRestriction_translationPath
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (z : τ → ℚ) (P : MvPolynomial σ ℚ) :
    (polynomialTranslationPath (A z) P).map (polynomialLinearRestriction A).toRingHom =
      polynomialTranslationPath z (polynomialLinearRestriction A P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    rw [map_add, Polynomial.map_add, hp, hq, map_add, map_add]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.map_mul, hp]
    simp [polynomialTranslationPath_linearCoordinatePolynomial]

theorem polynomialLinearRestriction_exponentialPath
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (z : τ → ℚ) (P : MvPolynomial σ ℚ) :
    (polynomialExponentialPath (A z) P).map (polynomialLinearRestriction A).toRingHom =
      polynomialExponentialPath z (polynomialLinearRestriction A P) := by
  symm
  apply polynomialExponentialPath_unique
  · rw [Polynomial.derivative_map, polynomialExponentialPath_derivative,
      polynomialLinearRestriction_translationPath]
  · simp

theorem polynomialLinearRestriction_exponentialCoordinate
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (z : τ → ℚ) (P : MvPolynomial σ ℚ) :
    polynomialLinearRestriction A (polynomialExponentialCoordinate (A z) P) =
      polynomialExponentialCoordinate z (polynomialLinearRestriction A P) := by
  unfold polynomialExponentialCoordinate
  rw [← polynomialLinearRestriction_exponentialPath]
  simp

end Erdos3

end

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators

variable {σ τ : Type*} [Fintype τ]

theorem linearCoordinatePolynomial_eq_sum [DecidableEq τ]
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (i : σ) :
    linearCoordinatePolynomial A i = ∑ j, A (Pi.single j 1) i • (X j : MvPolynomial τ ℚ) := by
  unfold linearCoordinatePolynomial
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (fun c : ℚ => c • (X j : MvPolynomial τ ℚ))
  apply congrArg (fun x : τ → ℚ => A x i)
  funext k
  by_cases hk : k = j
  · subst k
    simp
  · simp [hk]

theorem linearCoordinatePolynomial_isWeightedHomogeneous [DecidableEq τ]
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (v : τ → ℕ) (w : σ → ℕ)
    (hA : ∀ j i, v j ≠ w i → A (Pi.single j 1) i = 0) (i : σ) :
    (linearCoordinatePolynomial A i).IsWeightedHomogeneous v (w i) := by
  rw [linearCoordinatePolynomial_eq_sum]
  apply (weightedHomogeneousSubmodule ℚ v (w i)).sum_mem
  intro j _
  by_cases hj : v j = w i
  · exact hj ▸ (weightedHomogeneousSubmodule ℚ v (v j)).smul_mem
      (A (Pi.single j 1) i) (isWeightedHomogeneous_X (R := ℚ) v j)
  · rw [hA j i hj, zero_smul]
    exact isWeightedHomogeneous_zero ℚ v (w i)

theorem polynomialLinearRestriction_monomial_homogeneous [DecidableEq τ]
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (v : τ → ℕ) (w : σ → ℕ)
    (hA : ∀ j i, v j ≠ w i → A (Pi.single j 1) i = 0)
    (a : σ →₀ ℕ) (c : ℚ) :
    (polynomialLinearRestriction A (monomial a c)).IsWeightedHomogeneous v (Finsupp.weight w a) := by
  rw [monomial_eq]
  simp only [map_mul, polynomialLinearRestriction_C, Finsupp.prod, map_prod,
    map_pow, polynomialLinearRestriction_X]
  have hprod := IsWeightedHomogeneous.prod a.support
    (fun i => linearCoordinatePolynomial A i ^ a i) (fun i => a i * w i)
    (fun i _ => by simpa only [nsmul_eq_mul, Nat.cast_id] using
      (linearCoordinatePolynomial_isWeightedHomogeneous A v w hA i).pow (a i))
  simpa only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Nat.cast_id] using hprod.C_mul c

theorem polynomialLinearRestriction_isWeightedHomogeneous [DecidableEq τ]
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (v : τ → ℕ) (w : σ → ℕ)
    (hA : ∀ j i, v j ≠ w i → A (Pi.single j 1) i = 0)
    {P : MvPolynomial σ ℚ} {n : ℕ} (hP : P.IsWeightedHomogeneous w n) :
    (polynomialLinearRestriction A P).IsWeightedHomogeneous v n := by
  rw [← P.support_sum_monomial_coeff, map_sum]
  apply (weightedHomogeneousSubmodule ℚ v n).sum_mem
  intro a ha
  have h := polynomialLinearRestriction_monomial_homogeneous A v w hA a (P.coeff a)
  change (polynomialLinearRestriction A (monomial a (P.coeff a))).IsWeightedHomogeneous v n
  simpa only [hP (MvPolynomial.mem_support_iff.mp ha)] using h

theorem polynomialLinearRestriction_weightedHomogeneousComponent [DecidableEq τ]
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (v : τ → ℕ) (w : σ → ℕ)
    (hA : ∀ j i, v j ≠ w i → A (Pi.single j 1) i = 0)
    (n : ℕ) (P : MvPolynomial σ ℚ) :
    polynomialLinearRestriction A (weightedHomogeneousComponent w n P) =
      weightedHomogeneousComponent v n (polynomialLinearRestriction A P) := by
  conv_lhs => rw [← P.support_sum_monomial_coeff]
  conv_rhs => rw [← P.support_sum_monomial_coeff]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial w a (P.coeff a) rfl),
    weightedHomogeneousComponent_of_mem (polynomialLinearRestriction_monomial_homogeneous
      A v w hA a (P.coeff a))]
  split_ifs <;> simp

theorem polynomialLinearRestriction_mem_weightedSupportDrop [DecidableEq τ]
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (v : τ → ℕ) (w : σ → ℕ)
    (hA : ∀ j i, v j ≠ w i → A (Pi.single j 1) i = 0)
    {P : MvPolynomial σ ℚ} {n r : ℕ} (hP : P ∈ weightedSupportDrop w n r) :
    polynomialLinearRestriction A P ∈ weightedSupportDrop v n r := by
  rw [← P.support_sum_monomial_coeff, map_sum]
  apply (weightedSupportDrop v n r).sum_mem
  intro a ha b hb
  have he := polynomialLinearRestriction_monomial_homogeneous A v w hA a (P.coeff a)
    (MvPolynomial.mem_support_iff.mp hb)
  change Finsupp.weight v b + r ≤ n
  rw [he]
  exact hP ha

theorem polynomialLinearRestriction_mem_weightedSupportLT [DecidableEq τ]
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (v : τ → ℕ) (w : σ → ℕ)
    (hA : ∀ j i, v j ≠ w i → A (Pi.single j 1) i = 0)
    {P : MvPolynomial σ ℚ} {n : ℕ} (hP : P ∈ weightedSupportLT w n) :
    polynomialLinearRestriction A P ∈ weightedSupportLT v n := by
  rw [← weightedSupportDrop_one] at hP ⊢
  exact polynomialLinearRestriction_mem_weightedSupportDrop A v w hA hP

namespace PolynomialTranslationLie

variable [Fintype σ]

theorem weightedBasis_projection_polynomial_eq_component (w : σ → ℕ) (d j : ℕ)
    (hw : ∀ i, 0 < w i) (hj : j ≤ d) (x : weightedSubalgebra w d) :
    (basisGradeProjection (weightedBasis w d hw) (weightedBasisGrade w d) j x).val.polynomial =
      weightedHomogeneousComponent w (d - j) x.val.polynomial := by
  apply MvPolynomial.ext
  intro a
  by_cases ha : Finsupp.weight w a < d
  · rw [weightedBasis_projection_coeff w d j hw x ⟨a, ha⟩,
      coeff_weightedHomogeneousComponent]
    have he : d - Finsupp.weight w a = j ↔ Finsupp.weight w a = d - j := by omega
    simp only [he]
  · have hzero : x.val.polynomial.coeff a = 0 := by
      by_contra hne
      have hb := x.property.2 (MvPolynomial.mem_support_iff.mpr hne)
      change Finsupp.weight w a + 1 ≤ d at hb
      omega
    rw [coeff_weightedHomogeneousComponent, hzero, ite_self]
    by_contra hne
    have hb := (basisGradeProjection (weightedBasis w d hw) (weightedBasisGrade w d) j x).property.2
      (MvPolynomial.mem_support_iff.mpr hne)
    change Finsupp.weight w a + 1 ≤ d at hb
    omega

theorem weightedBasis_projection_eq_zero_of_lt (w : σ → ℕ) (d j : ℕ)
    (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d) (hj : d < j)
    (x : weightedSubalgebra w d) :
    basisGradeProjection (weightedBasis w d hw) (weightedBasisGrade w d) j x = 0 := by
  apply (weightedBasis w d hw).repr.injective
  ext i
  rw [basisGradeProjection_repr, map_zero, Finsupp.zero_apply]
  exact ite_eq_right (Nat.ne_of_lt ((weightedBasisGrade_le w d hwd i).trans_lt hj))

end PolynomialTranslationLie
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RealifiedTripleLayers
noncomputable section
namespace OAI

section

namespace Erdos3.MultidegreeLieFiltration

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

noncomputable def weightedSubalgebra (c : σ → ℕ) : LieSubalgebra ℚ L :=
  (F.weightedLayer c 1).toLieSubalgebra

noncomputable def weightedFiltration (c : σ → ℕ) :
    NilpotentLieFiltration (F.weightedSubalgebra c) (multidegreeWeight c bound) where
  layer n := (F.weightedLayer c (max 1 n)).toSubmodule.comap (F.weightedSubalgebra c).incl.toLinearMap
  antitone := by
    intro i j hij x hx
    exact F.weightedLayer_antitone c (max_le_max_left 1 hij) hx
  one_eq_top := by
    apply top_unique
    intro x _
    exact x.property
  lie_mem := by
    intro i j x y hx hy
    change ⁅(x : L), (y : L)⁆ ∈ F.weightedLayer c (max 1 (i + j))
    exact F.weightedLayer_antitone c (by omega : max 1 (i + j) ≤ max 1 i + max 1 j)
      (F.weightedLayer_lie_mem c hx hy)
  terminal := by
    apply bot_unique
    intro x hx
    change (x : L) ∈ F.weightedLayer c (max 1 (multidegreeWeight c bound + 1)) at hx
    rw [max_eq_right (by omega : 1 ≤ multidegreeWeight c bound + 1), F.weightedLayer_terminal c] at hx
    change x = 0
    exact Subtype.ext ((LieSubmodule.mem_bot (x : L)).mp hx)

theorem mem_weightedFiltration_layer (c : σ → ℕ) (n : ℕ) (hn : 1 ≤ n)
    (x : F.weightedSubalgebra c) :
    x ∈ (F.weightedFiltration c).layer n ↔ (x : L) ∈ F.weightedLayer c n := by
  change (x : L) ∈ F.weightedLayer c (max 1 n) ↔ _
  rw [max_eq_right hn]

theorem weightedFiltration_layer_map (c : σ → ℕ) (n : ℕ) (hn : 1 ≤ n) :
    ((F.weightedFiltration c).layer n).map (F.weightedSubalgebra c).incl.toLinearMap =
      (F.weightedLayer c n).toSubmodule := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (F.mem_weightedFiltration_layer c n hn y).mp hy
  · intro hx
    let y : F.weightedSubalgebra c := ⟨x, F.weightedLayer_antitone c hn hx⟩
    exact ⟨y, (F.mem_weightedFiltration_layer c n hn y).mpr hx, rfl⟩

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3

open scoped BigOperators

theorem multidegreeWeight_le_sum {σ : Type*} [Fintype σ]
    (c a : σ → ℕ) (hc : ∀ i, c i ≤ 1) : multidegreeWeight c a ≤ ∑ i, a i := by
  apply Finset.sum_le_sum
  intro i _
  simpa only [one_mul] using Nat.mul_le_mul_right (a i) (hc i)

namespace MultidegreeLieFiltration

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

theorem weightedLayer_le_ordinary (c : σ → ℕ) (hc : ∀ i, c i ≤ 1) (n : ℕ) :
    (F.weightedLayer c n).toSubmodule ≤ F.ordinary.layer n := by
  change (⨆ a : {a : σ → ℕ // n ≤ multidegreeWeight c a}, F.layerIdeal a.val).toSubmodule ≤ _
  rw [LieSubmodule.iSup_toSubmodule]
  apply iSup_le
  intro a
  exact (F.layer_le_ordinary a.val).trans
    (F.ordinary.antitone (a.property.trans (multidegreeWeight_le_sum c a.val hc)))

theorem coordinateIdeal_abelian [DecidableEq σ] (i : σ) (hi : bound i ≤ 1)
    {x y : L} (hx : x ∈ F.layerIdeal (Pi.single i 1))
    (hy : y ∈ F.layerIdeal (Pi.single i 1)) : ⁅x, y⁆ = 0 := by
  have hnot : ¬(Pi.single i 1 + Pi.single i 1 : σ → ℕ) ≤ bound := by
    intro h
    have hh := h i
    simp only [Pi.add_apply, Pi.single_eq_same] at hh
    omega
  have h := F.lie_mem hx hy
  simpa only [F.terminal _ hnot, Submodule.mem_bot] using h

end MultidegreeLieFiltration

end Erdos3

end

section

namespace Erdos3.MultidegreeLieFiltration

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

def coordinateActiveLayer (i : σ) (n : ℕ) : Submodule ℚ L :=
  F.layer (Pi.single i 1) ⊓ F.ordinary.layer n

theorem coordinateActiveLayer_antitone (i : σ) : Antitone (F.coordinateActiveLayer i) :=
  fun _ _ h _ hx => ⟨hx.1, F.ordinary.antitone h hx.2⟩

theorem weighted_lie_active (i : σ) (c : σ → ℕ) (hc : ∀ j, c j ≤ 1)
    {m n : ℕ} {x y : L} (hx : x ∈ F.weightedLayer c m) (hy : y ∈ F.coordinateActiveLayer i n) :
    ⁅x, y⁆ ∈ F.coordinateActiveLayer i (m + n) :=
  ⟨(F.layerIdeal (Pi.single i 1)).lie_mem hy.1,
    F.ordinary.lie_mem (F.weightedLayer_le_ordinary c hc m hx) hy.2⟩

theorem active_lie_weighted (i : σ) (c : σ → ℕ) (hc : ∀ j, c j ≤ 1)
    {m n : ℕ} {x y : L} (hx : x ∈ F.coordinateActiveLayer i m) (hy : y ∈ F.weightedLayer c n) :
    ⁅x, y⁆ ∈ F.coordinateActiveLayer i (m + n) :=
  ⟨lie_mem_left (R := ℚ) (L := L) (F.layerIdeal (Pi.single i 1)) x y hx.1,
    F.ordinary.lie_mem hx.2 (F.weightedLayer_le_ordinary c hc n hy)⟩

noncomputable def additiveTripleLayer (i : σ) (c : σ → ℕ) (n : ℕ) :
    Submodule ℚ (L × L × L) :=
  ((F.weightedLayer c n).toSubmodule.comap tripleNeutral) ⊓
    ((F.coordinateActiveLayer i n).comap tripleLeft ⊓
      (F.coordinateActiveLayer i n).comap tripleRight)

theorem mem_additiveTripleLayer (i : σ) (c : σ → ℕ) (n : ℕ) (x : L × L × L) :
    x ∈ F.additiveTripleLayer i c n ↔
      tripleNeutral x ∈ F.weightedLayer c n ∧
      tripleLeft x ∈ F.coordinateActiveLayer i n ∧
      tripleRight x ∈ F.coordinateActiveLayer i n := Iff.rfl

theorem additiveTripleLayer_antitone (i : σ) (c : σ → ℕ) : Antitone (F.additiveTripleLayer i c) := by
  intro m n h x hx
  exact ⟨F.weightedLayer_antitone c h hx.1,
    F.coordinateActiveLayer_antitone i h hx.2.1, F.coordinateActiveLayer_antitone i h hx.2.2⟩

theorem additiveTripleLayer_lie_mem (i : σ) (hi : bound i ≤ 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1) {m n : ℕ} {x y : L × L × L}
    (hx : x ∈ F.additiveTripleLayer i c m) (hy : y ∈ F.additiveTripleLayer i c n) :
    ⁅x, y⁆ ∈ F.additiveTripleLayer i c (m + n) := by
  have heq : ⁅x, y⁆ = tripleAssemble ⁅tripleNeutral x, tripleNeutral y⁆
      (⁅tripleNeutral x, tripleLeft y⁆ + ⁅tripleLeft x, tripleNeutral y⁆)
      (⁅tripleNeutral x, tripleRight y⁆ + ⁅tripleRight x, tripleNeutral y⁆) := by
    calc
      ⁅x, y⁆ = ⁅tripleAssemble (tripleNeutral x) (tripleLeft x) (tripleRight x),
          tripleAssemble (tripleNeutral y) (tripleLeft y) (tripleRight y)⁆ := by
        rw [tripleAssemble_decompose, tripleAssemble_decompose]
      _ = _ := tripleAssemble_lie _ _ _ _ _ _
        (F.coordinateIdeal_abelian i hi hx.2.1.1 hy.2.1.1)
        (F.coordinateIdeal_abelian i hi hx.2.1.1 hy.2.2.1)
        (F.coordinateIdeal_abelian i hi hx.2.2.1 hy.2.1.1)
        (F.coordinateIdeal_abelian i hi hx.2.2.1 hy.2.2.1)
  rw [heq, F.mem_additiveTripleLayer, tripleNeutral_assemble, tripleLeft_assemble, tripleRight_assemble]
  exact ⟨F.weightedLayer_lie_mem c hx.1 hy.1,
    (F.coordinateActiveLayer i (m + n)).add_mem
      (F.weighted_lie_active i c hc hx.1 hy.2.1) (F.active_lie_weighted i c hc hx.2.1 hy.1),
    (F.coordinateActiveLayer i (m + n)).add_mem
      (F.weighted_lie_active i c hc hx.1 hy.2.2) (F.active_lie_weighted i c hc hx.2.2 hy.1)⟩

theorem additiveTripleLayer_coordinates (i : σ) (c : σ → ℕ) (hc : ∀ j, c j ≤ 1)
    {n : ℕ} {x : L × L × L} (hx : x ∈ F.additiveTripleLayer i c n) :
    x.1 ∈ F.ordinary.layer n ∧ x.2.1 ∈ F.ordinary.layer n ∧ x.2.2 ∈ F.ordinary.layer n := by
  have ha := F.weightedLayer_le_ordinary c hc n hx.1
  have hb := hx.2.1.2
  have hc' := hx.2.2.2
  have heq := tripleAssemble_decompose x
  rw [← heq]
  exact ⟨(F.ordinary.layer n).add_mem ((F.ordinary.layer n).add_mem ha hb) hc',
    (F.ordinary.layer n).add_mem ha hb, (F.ordinary.layer n).add_mem ha hc'⟩

theorem additiveTripleLayer_terminal (i : σ) (c : σ → ℕ) (hc : ∀ j, c j ≤ 1) :
    F.additiveTripleLayer i c (s + 1) = ⊥ := by
  apply bot_unique
  intro x hx
  obtain ⟨h₁, h₂, h₃⟩ := F.additiveTripleLayer_coordinates i c hc hx
  simp only [F.ordinary.terminal, Submodule.mem_bot] at h₁ h₂ h₃
  exact Prod.ext h₁ (Prod.ext h₂ h₃)

theorem additiveTripleLayer_top_relation (i : σ) (c : σ → ℕ)
    (htop : F.weightedLayer c s = ⊥) {x : L × L × L}
    (hx : x ∈ F.additiveTripleLayer i c s) : x.1 = x.2.1 + x.2.2 := by
  have h : tripleNeutral x ∈ F.weightedLayer c s := hx.1
  rw [htop, LieSubmodule.mem_bot] at h
  change x.2.1 + x.2.2 - x.1 = 0 at h
  exact (sub_eq_zero.mp h).symm

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

noncomputable def additiveTripleSubalgebra (i : σ) (hi : bound i ≤ 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1) : LieSubalgebra ℚ (L × L × L) :=
  { F.additiveTripleLayer i c 1 with
    lie_mem' := fun hx hy => F.additiveTripleLayer_antitone i c (by decide : 1 ≤ 1 + 1)
      (F.additiveTripleLayer_lie_mem i hi c hc hx hy) }

noncomputable def additiveTripleFiltration (i : σ) (hi : bound i ≤ 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1) :
    NilpotentLieFiltration (F.additiveTripleSubalgebra i hi c hc) s where
  layer n := (F.additiveTripleLayer i c n).comap (F.additiveTripleSubalgebra i hi c hc).incl.toLinearMap
  antitone := fun _ _ h _ hx => F.additiveTripleLayer_antitone i c h hx
  one_eq_top := by
    apply top_unique
    intro x _
    exact x.property
  lie_mem := fun hx hy => F.additiveTripleLayer_lie_mem i hi c hc hx hy
  terminal := by
    apply bot_unique
    intro x hx
    change x = 0
    apply Subtype.ext
    have h : (x : L × L × L) ∈ F.additiveTripleLayer i c (s + 1) := hx
    rw [F.additiveTripleLayer_terminal i c hc, Submodule.mem_bot] at h
    exact h

noncomputable def additiveTripleFirst (i : σ) (hi : bound i ≤ 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1) :
    F.additiveTripleSubalgebra i hi c hc →ₗ⁅ℚ⁆ L :=
  (LieHom.fst ℚ L (L × L)).comp (F.additiveTripleSubalgebra i hi c hc).incl

noncomputable def additiveTripleSecond (i : σ) (hi : bound i ≤ 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1) :
    F.additiveTripleSubalgebra i hi c hc →ₗ⁅ℚ⁆ L :=
  (LieHom.fst ℚ L L).comp
    ((LieHom.snd ℚ L (L × L)).comp (F.additiveTripleSubalgebra i hi c hc).incl)

noncomputable def additiveTripleThird (i : σ) (hi : bound i ≤ 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1) :
    F.additiveTripleSubalgebra i hi c hc →ₗ⁅ℚ⁆ L :=
  (LieHom.snd ℚ L L).comp
    ((LieHom.snd ℚ L (L × L)).comp (F.additiveTripleSubalgebra i hi c hc).incl)

theorem additiveTripleProjections_mem (i : σ) (hi : bound i ≤ 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1) {n : ℕ}
    {x : F.additiveTripleSubalgebra i hi c hc}
    (hx : x ∈ (F.additiveTripleFiltration i hi c hc).layer n) :
    F.additiveTripleFirst i hi c hc x ∈ F.ordinary.layer n ∧
    F.additiveTripleSecond i hi c hc x ∈ F.ordinary.layer n ∧
    F.additiveTripleThird i hi c hc x ∈ F.ordinary.layer n :=
  F.additiveTripleLayer_coordinates i c hc hx

theorem additiveTripleTop_relation (i : σ) (hi : bound i ≤ 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1) (htop : F.weightedLayer c s = ⊥)
    {x : F.additiveTripleSubalgebra i hi c hc}
    (hx : x ∈ (F.additiveTripleFiltration i hi c hc).layer s) :
    F.additiveTripleFirst i hi c hc x =
      F.additiveTripleSecond i hi c hc x + F.additiveTripleThird i hi c hc x :=
  F.additiveTripleLayer_top_relation i c htop hx

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

def tripleToPi : (L × L × L) →ₗ⁅ℚ⁆ (Fin 3 → L) :=
  liePiMap ![LieHom.fst ℚ L (L × L),
    (LieHom.fst ℚ L L).comp (LieHom.snd ℚ L (L × L)),
    (LieHom.snd ℚ L L).comp (LieHom.snd ℚ L (L × L))]

@[simp] theorem tripleToPi_zero (x : L × L × L) : tripleToPi x 0 = x.1 := rfl

@[simp] theorem tripleToPi_one (x : L × L × L) : tripleToPi x 1 = x.2.1 := rfl

@[simp] theorem tripleToPi_two (x : L × L × L) : tripleToPi x 2 = x.2.2 := rfl

theorem tripleToPi_injective : Function.Injective (tripleToPi (L := L)) := by
  intro x y h
  exact Prod.ext (congrFun h 0) (Prod.ext (congrFun h 1) (congrFun h 2))

namespace MultidegreeLieFiltration

variable {σ : Type*} [Fintype σ] [DecidableEq σ]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

noncomputable def additiveTripleToPi (i : σ) (hi : bound i ≤ 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1) :
    F.additiveTripleSubalgebra i hi c hc →ₗ⁅ℚ⁆ (Fin 3 → L) :=
  tripleToPi.comp (F.additiveTripleSubalgebra i hi c hc).incl

theorem additiveTripleToPi_injective (i : σ) (hi : bound i ≤ 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1) :
    Function.Injective (F.additiveTripleToPi i hi c hc) :=
  fun _ _ h => Subtype.ext (tripleToPi_injective h)

theorem additiveTripleToPi_mem (i : σ) (hi : bound i ≤ 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1) {n : ℕ}
    {x : F.additiveTripleSubalgebra i hi c hc}
    (hx : x ∈ (F.additiveTripleFiltration i hi c hc).layer n) :
    F.additiveTripleToPi i hi c hc x ∈
      (NilpotentLieFiltration.pi (fun _ : Fin 3 => F.ordinary)).layer n := by
  obtain ⟨h₀, h₁, h₂⟩ := F.additiveTripleProjections_mem i hi c hc hx
  apply (NilpotentLieFiltration.mem_pi_layer _ _ _).mpr
  intro j
  fin_cases j
  · exact h₀
  · exact h₁
  · exact h₂

end MultidegreeLieFiltration
end Erdos3

end

section

namespace Erdos3.MultidegreeLieFiltration

open scoped TensorProduct

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

theorem weightedLayer_realification (c : σ → ℕ) (n : ℕ) :
    (F.realification.weightedLayer c n).toSubmodule =
      ((F.weightedLayer c n).toSubmodule.baseChange ℝ).restrictScalars ℚ := by
  simp only [weightedLayer, LieSubmodule.iSup_toSubmodule,
    real_baseChange_iSup, real_restrictScalars_iSup]
  rfl

noncomputable def realifiedWeightedEquiv (c : σ → ℕ) :
    (ℝ ⊗[ℚ] F.weightedSubalgebra c) ≃ₗ[ℚ] F.realification.weightedSubalgebra c :=
  ((realificationSubmoduleEquiv (F.weightedSubalgebra c).toSubmodule).restrictScalars ℚ).trans
    (LinearEquiv.ofEq _ _ (F.weightedLayer_realification c 1).symm)

theorem realifiedWeightedEquiv_coe (c : σ → ℕ) (x : ℝ ⊗[ℚ] F.weightedSubalgebra c) :
    (F.realifiedWeightedEquiv c x : ℝ ⊗[ℚ] L) =
      realificationLieHom (F.weightedSubalgebra c).incl x := rfl

theorem realifiedWeightedEquiv_mem_layer (c : σ → ℕ) (n : ℕ)
    (x : ℝ ⊗[ℚ] F.weightedSubalgebra c) :
    x ∈ (F.weightedFiltration c).realification.layer n ↔
      F.realifiedWeightedEquiv c x ∈ (F.realification.weightedFiltration c).layer n := by
  change x ∈ ((F.weightedLayer c (max 1 n)).toSubmodule.comap
    (F.weightedSubalgebra c).incl.toLinearMap).baseChange ℝ ↔ _
  rw [realification_comap]
  change (F.weightedSubalgebra c).incl.toLinearMap.baseChange ℝ x ∈
    (F.weightedLayer c (max 1 n)).toSubmodule.baseChange ℝ ↔
      (F.realifiedWeightedEquiv c x : ℝ ⊗[ℚ] L) ∈ F.realification.weightedLayer c (max 1 n)
  rw [F.realifiedWeightedEquiv_coe]
  have h := F.weightedLayer_realification c (max 1 n)
  change _ = _ at h
  change _ ↔ _ ∈ (F.realification.weightedLayer c (max 1 n)).toSubmodule
  rw [h]
  rfl

theorem realifiedWeightedEquiv_symm_mem_layer (c : σ → ℕ) (n : ℕ)
    (x : F.realification.weightedSubalgebra c) :
    (F.realifiedWeightedEquiv c).symm x ∈ (F.weightedFiltration c).realification.layer n ↔
      x ∈ (F.realification.weightedFiltration c).layer n := by
  rw [F.realifiedWeightedEquiv_mem_layer, LinearEquiv.apply_symm_apply]

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open scoped TensorProduct

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

theorem coordinateActiveLayer_realification (i : σ) (n : ℕ) :
    F.realification.coordinateActiveLayer i n =
      ((F.coordinateActiveLayer i n).baseChange ℝ).restrictScalars ℚ := by
  rw [coordinateActiveLayer, coordinateActiveLayer, realification_inf]
  rfl

theorem realTripleEquiv_mem_layer (i : σ) (c : σ → ℕ) (n : ℕ)
    (x : ℝ ⊗[ℚ] (L × L × L)) :
    realTripleEquiv x ∈ F.realification.additiveTripleLayer i c n ↔
      x ∈ (F.additiveTripleLayer i c n).baseChange ℝ := by
  have hw (y : ℝ ⊗[ℚ] L) : y ∈ F.realification.weightedLayer c n ↔
      y ∈ (F.weightedLayer c n).toSubmodule.baseChange ℝ := by
    change y ∈ (F.realification.weightedLayer c n).toSubmodule ↔ _
    rw [F.weightedLayer_realification]
    rfl
  have ha (y : ℝ ⊗[ℚ] L) : y ∈ F.realification.coordinateActiveLayer i n ↔
      y ∈ (F.coordinateActiveLayer i n).baseChange ℝ := by
    rw [F.coordinateActiveLayer_realification]
    rfl
  rw [F.realification.mem_additiveTripleLayer, hw, ha, ha,
    realTripleEquiv_neutral, realTripleEquiv_left, realTripleEquiv_right]
  simp only [additiveTripleLayer, realification_inf, realification_comap,
    Submodule.mem_inf, Submodule.mem_comap]

noncomputable def realifiedTripleLayerEquiv (i : σ) (c : σ → ℕ) (n : ℕ) :
    ((F.additiveTripleLayer i c n).baseChange ℝ) ≃ₗ[ℚ]
      F.realification.additiveTripleLayer i c n where
  toFun x := ⟨realTripleEquiv x.val, (F.realTripleEquiv_mem_layer i c n x.val).mpr x.property⟩
  invFun x := ⟨realTripleEquiv.symm x.val, (F.realTripleEquiv_mem_layer i c n _).mp (by
    simpa only [LinearEquiv.apply_symm_apply] using x.property)⟩
  left_inv x := Subtype.ext (realTripleEquiv.symm_apply_apply x.val)
  right_inv x := Subtype.ext (realTripleEquiv.apply_symm_apply x.val)
  map_add' x y := Subtype.ext (realTripleEquiv.map_add x.val y.val)
  map_smul' r x := Subtype.ext ((realTripleEquiv.restrictScalars ℚ).map_smul r x.val)

noncomputable def realifiedAdditiveTripleEquiv (i : σ) (hi : bound i ≤ 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1) :
    (ℝ ⊗[ℚ] F.additiveTripleSubalgebra i hi c hc) ≃ₗ[ℚ]
      F.realification.additiveTripleSubalgebra i hi c hc :=
  ((realificationSubmoduleEquiv (F.additiveTripleLayer i c 1)).restrictScalars ℚ).trans
    (F.realifiedTripleLayerEquiv i c 1)

theorem realifiedAdditiveTripleEquiv_coe (i : σ) (hi : bound i ≤ 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1)
    (x : ℝ ⊗[ℚ] F.additiveTripleSubalgebra i hi c hc) :
    (F.realifiedAdditiveTripleEquiv i hi c hc x :
      (ℝ ⊗[ℚ] L) × (ℝ ⊗[ℚ] L) × (ℝ ⊗[ℚ] L)) =
        realTripleEquiv (realificationLieHom (F.additiveTripleSubalgebra i hi c hc).incl x) := rfl

theorem realifiedAdditiveTripleEquiv_mem_layer (i : σ) (hi : bound i ≤ 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1) (n : ℕ)
    (x : ℝ ⊗[ℚ] F.additiveTripleSubalgebra i hi c hc) :
    x ∈ (F.additiveTripleFiltration i hi c hc).realification.layer n ↔
      F.realifiedAdditiveTripleEquiv i hi c hc x ∈
        (F.realification.additiveTripleFiltration i hi c hc).layer n := by
  change x ∈ ((F.additiveTripleLayer i c n).comap
    (F.additiveTripleSubalgebra i hi c hc).incl.toLinearMap).baseChange ℝ ↔ _
  rw [realification_comap]
  change realificationLieHom (F.additiveTripleSubalgebra i hi c hc).incl x ∈
    (F.additiveTripleLayer i c n).baseChange ℝ ↔
      (F.realifiedAdditiveTripleEquiv i hi c hc x :
        (ℝ ⊗[ℚ] L) × (ℝ ⊗[ℚ] L) × (ℝ ⊗[ℚ] L)) ∈
          F.realification.additiveTripleLayer i c n
  rw [F.realifiedAdditiveTripleEquiv_coe, F.realTripleEquiv_mem_layer]

theorem realifiedAdditiveTripleEquiv_symm_mem_layer (i : σ) (hi : bound i ≤ 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1) (n : ℕ)
    (x : F.realification.additiveTripleSubalgebra i hi c hc) :
    (F.realifiedAdditiveTripleEquiv i hi c hc).symm x ∈
        (F.additiveTripleFiltration i hi c hc).realification.layer n ↔
      x ∈ (F.realification.additiveTripleFiltration i hi c hc).layer n := by
  rw [F.realifiedAdditiveTripleEquiv_mem_layer, LinearEquiv.apply_symm_apply]

end Erdos3.MultidegreeLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.LatticeMetricGapBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

theorem exists_bchLatticeSeparationRadius_inv_exp_bound (s : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ (d H l : ℕ) (p : ℝ),
      0 ≤ p → (d : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      1 / bchLatticeSeparationRadius s d H l ≤ Real.exp ((p + D) ^ D) := by
  obtain ⟨C, hC, hmetric⟩ := exists_bchBoxMetricConstant_exp_bound s 0
  refine ⟨C + 5, by omega, ?_⟩
  intro d H l p hp hd hH hl
  have hunit : ((1 : ℝ≥0) : ℝ) ≤ Real.exp ((p + 2) ^ 0) := by
    simpa only [NNReal.coe_one, pow_zero] using Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)
  have hA := bchBoxCoordinateBound_nonneg s d H (B := 1) (by norm_num)
  have hAq := (bchBoxCoordinateBound_le_bchBoxMetricConstant s d H 1).trans
    (hmetric d H 1 p hp hd hH hunit)
  have hC' : (2 : ℝ) ≤ C := by exact_mod_cast hC
  have hpq : p ≤ (p + C) ^ C := by
    apply (show p ≤ p + C by linarith).trans
    simpa only [pow_one] using
      pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ p + C) (by omega : 1 ≤ C)
  have hprod := inverse_radius_product_exp_bound hA (by positivity : 0 ≤ (p + C) ^ C)
    hAq (hl.trans (Real.exp_le_exp.mpr hpq))
  calc
    1 / bchLatticeSeparationRadius s d H l =
        ((l : ℝ) + 1) * (bchBoxCoordinateBound s d H 1 + 1) := by
      simp only [bchLatticeSeparationRadius, bchLogMetricConstant, NNReal.toReal]
      field_simp
      norm_num
    _ ≤ 4 * ((l : ℝ) + 1) * (bchBoxCoordinateBound s d H 1 + 1) := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ l + 1 by positivity) (by linarith : 0 ≤ bchBoxCoordinateBound s d H 1 + 1)]
    _ ≤ Real.exp (2 * (p + C) ^ C + 16) := hprod
    _ ≤ _ := Real.exp_le_exp.mpr (enlarged_power_dominates_twice_add_sixteen hp C hC)

theorem quotient_radius_inverse_le_exp {δ K p : ℝ} (hδ : 0 < δ) (hK : 0 < K)
    (hp : 0 ≤ p) (hδp : 1 / δ ≤ Real.exp p) (hKp : K ≤ Real.exp p) :
    1 / (δ / (4 * K)) ≤ Real.exp (2 * p + 16) := by
  have hprod := inverse_radius_product_exp_bound (show 0 ≤ 1 / δ by positivity) hp hδp hKp
  calc
    1 / (δ / (4 * K)) = 4 * K * (1 / δ) := by field_simp
    _ ≤ 4 * (K + 1) * (1 / δ + 1) := by
      nlinarith [mul_nonneg hK.le (show 0 ≤ 1 / δ by positivity)]
    _ ≤ _ := hprod

theorem quotient_radius_inverse_power_budget (A B : ℕ) (hA : 2 ≤ A) (hB : 2 ≤ B)
    {δ K p : ℝ} (hδ : 0 < δ) (hK : 0 < K) (hp : 0 ≤ p)
    (hδp : 1 / δ ≤ Real.exp ((p + A) ^ A)) (hKp : K ≤ Real.exp ((p + B) ^ B)) :
    1 / (δ / (4 * K)) ≤ Real.exp ((p + (A + B + 5 : ℕ)) ^ (A + B + 5)) := by
  have hqδ := hδp.trans (Real.exp_le_exp.mpr
    (shifted_power_self_mono (C := A) (D := A + B) hp (by omega) (by omega)))
  have hqK := hKp.trans (Real.exp_le_exp.mpr
    (shifted_power_self_mono (C := B) (D := A + B) hp (by omega) (by omega)))
  exact (quotient_radius_inverse_le_exp hδ hK (by positivity) hqδ hqK).trans
    (Real.exp_le_exp.mpr (enlarged_power_dominates_twice_add_sixteen hp (A + B) (by omega)))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.WeightedLinearBaseProjection
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {σ τ : Type*} [Fintype τ] [DecidableEq τ]

theorem linearMap_coordinateGradeProjection
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (v : τ → ℕ) (w : σ → ℕ)
    (hweight : ∀ j i, v j ≠ w i → A (Pi.single j 1) i = 0)
    (n : ℕ) (z : τ → ℚ) :
    A (fun j => if v j = n then z j else 0) =
      fun i => if w i = n then A z i else 0 := by
  classical
  funext i
  rw [← linearMap_apply_sum_coordinates A _ i]
  by_cases hi : w i = n
  · rw [ite_eq_left hi, ← linearMap_apply_sum_coordinates A z i]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : v j = n
    · rw [ite_eq_left hj]
    · rw [ite_eq_right hj, mul_zero, hweight j i (by omega), zero_mul]
  · rw [ite_eq_right hi]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : v j = n
    · rw [ite_eq_left hj, hweight j i (by omega), zero_mul]
    · rw [ite_eq_right hj, mul_zero]

theorem linearMap_preserves_weighted_base_layer
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (v : τ → ℕ) (w : σ → ℕ)
    (hweight : ∀ j i, v j ≠ w i → A (Pi.single j 1) i = 0)
    (n : ℕ) (z : τ → ℚ) (hz : ∀ j, v j < n → z j = 0) :
    ∀ i, w i < n → A z i = 0 := by
  classical
  intro i hi
  rw [← linearMap_apply_sum_coordinates A z i]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : v j = w i
  · rw [hz j (by omega), mul_zero]
  · rw [hweight j i hj, zero_mul]

theorem linearMap_coordinateGradeProjection_eq_self_iff
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (v : τ → ℕ) (w : σ → ℕ)
    (hweight : ∀ j i, v j ≠ w i → A (Pi.single j 1) i = 0)
    (hA : Function.Injective A) (n : ℕ) (z : τ → ℚ) :
    (fun i => if w i = n then A z i else 0) = A z ↔
      (fun j => if v j = n then z j else 0) = z := by
  rw [← linearMap_coordinateGradeProjection A v w hweight n z]
  exact hA.eq_iff

theorem linearMap_reflects_weighted_base_layer
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (v : τ → ℕ) (w : σ → ℕ)
    (hweight : ∀ j i, v j ≠ w i → A (Pi.single j 1) i = 0)
    (hA : Function.Injective A) (n : ℕ) (z : τ → ℚ)
    (hz : ∀ i, w i < n → A z i = 0) :
    ∀ j, v j < n → z j = 0 := by
  classical
  intro j hj
  have hout : (fun i => if w i = v j then A z i else 0) = 0 := by
    funext i
    by_cases hi : w i = v j
    · rw [ite_eq_left hi, hz i (by omega)]
      rfl
    · rw [ite_eq_right hi]
      rfl
  have hin : (fun k => if v k = v j then z k else 0) = 0 := by
    apply hA
    rw [linearMap_coordinateGradeProjection A v w hweight, hout, map_zero]
  have hh := congrFun hin j
  simpa only [ite_true, Pi.zero_apply] using hh

theorem linearMap_weighted_base_layer_iff
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (v : τ → ℕ) (w : σ → ℕ)
    (hweight : ∀ j i, v j ≠ w i → A (Pi.single j 1) i = 0)
    (hA : Function.Injective A) (n : ℕ) (z : τ → ℚ) :
    (∀ i, w i < n → A z i = 0) ↔ (∀ j, v j < n → z j = 0) :=
  ⟨linearMap_reflects_weighted_base_layer A v w hweight hA n z,
    linearMap_preserves_weighted_base_layer A v w hweight n z⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.WeightedPolynomialRestriction
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

variable {σ τ R V : Type*} [DecidableEq σ] [CommRing R] [AddCommGroup V] [Module R V]

theorem substitute_update_add (f : σ → MvPolynomial τ R) (i : σ)
    (u v : MvPolynomial τ R) (p : VectorPolynomial σ R V)
    (hp : ∀ a, 1 < a i → coefficients p a = 0) :
    substitute (Function.update f i (u + v)) p =
      substitute (Function.update f i u) p + substitute (Function.update f i v) p -
      substitute (Function.update f i 0) p := by
  apply coefficients.injective
  ext b
  simp only [map_sub, map_add, Finsupp.sub_apply, Finsupp.add_apply, coefficients_substitute]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a i ≤ 1
  · rw [aeval_monomial_update_add (R := R) f i u v a ha,
      MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, sub_smul, add_smul]
  · simp only [hp a (Nat.lt_of_not_ge ha), smul_zero, add_zero, sub_zero]

theorem coefficients_substitute_update_sub_mem (P : Submodule R V)
    (f : σ → MvPolynomial τ R) (i : σ) (u v : MvPolynomial τ R)
    (p : VectorPolynomial σ R V) (hp : ∀ a, 0 < a i → coefficients p a ∈ P)
    (b : τ →₀ ℕ) :
    coefficients (substitute (Function.update f i u) p - substitute (Function.update f i v) p) b ∈ P := by
  classical
  simp only [map_sub, Finsupp.sub_apply, coefficients_substitute]
  rw [← Finset.sum_sub_distrib]
  apply P.sum_mem
  intro a _
  by_cases ha : a i = 0
  · rw [aeval_monomial_update_eq_of_zero (R := R) f i u v a ha, sub_self]
    exact P.zero_mem
  · exact P.sub_mem (P.smul_mem _ (hp a (Nat.pos_of_ne_zero ha)))
      (P.smul_mem _ (hp a (Nat.pos_of_ne_zero ha)))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial
open scoped BigOperators

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

def Adapted (p : VectorPolynomial σ ℚ L) : Prop :=
  ∀ a, coefficients p a ∈ F.layer (fun i => a i)

noncomputable def adaptedSubmodule : Submodule ℚ (VectorPolynomial σ ℚ L) where
  carrier := {p | F.Adapted p}
  zero_mem' := by intro a; simp only [map_zero, Finsupp.zero_apply, Submodule.zero_mem]
  add_mem' hp hq := by
    intro a
    simpa only [map_add, Finsupp.add_apply] using (F.layer _).add_mem (hp a) (hq a)
  smul_mem' c p hp := by
    intro a
    simpa only [map_smul, Finsupp.smul_apply] using (F.layer _).smul_mem c (hp a)

theorem monomial_mem_adaptedSubmodule (a : σ →₀ ℕ) {x : L} (hx : x ∈ F.layer (fun i => a i)) :
    monomial (R := ℚ) a x ∈ F.adaptedSubmodule := by
  classical
  intro b
  by_cases h : a = b
  · subst b
    simpa only [coefficients_monomial, Finsupp.single_eq_same] using hx
  · simp [h]

theorem lie_mem_adaptedSubmodule {p q : VectorPolynomial σ ℚ L}
    (hp : p ∈ F.adaptedSubmodule) (hq : q ∈ F.adaptedSubmodule) :
    ⁅p, q⁆ ∈ F.adaptedSubmodule := by
  classical
  rw [← sum_monomial_coefficients p, ← sum_monomial_coefficients q]
  simp only [Finsupp.sum]
  rw [sum_lie_sum (coefficients p).support (coefficients q).support
    (fun a => monomial (R := ℚ) a (coefficients p a))
    (fun b => monomial (R := ℚ) b (coefficients q b))]
  apply Submodule.sum_mem
  intro a _
  apply Submodule.sum_mem
  intro b _
  rw [lie_monomial]
  apply F.monomial_mem_adaptedSubmodule
  exact F.lie_mem (hp a) (hq b)

noncomputable def adaptedLieSubalgebra : LieSubalgebra ℚ (VectorPolynomial σ ℚ L) :=
  { F.adaptedSubmodule with lie_mem' := F.lie_mem_adaptedSubmodule }

theorem adapted_ordinary {p : VectorPolynomial σ ℚ L} (hp : F.Adapted p) :
    F.ordinary.Adapted (fun _ => 1) p := by
  apply (F.ordinary.adapted_iff_coefficients _ _).mpr
  intro a
  have h := F.layer_le_ordinary (fun i => a i) (hp a)
  simpa only [Finsupp.weight_eq_sum, smul_eq_mul, mul_one] using h

noncomputable def polynomialSubgroup : Subgroup
    (NilpotentLieBCHGroup (VectorPolynomial σ ℚ L) s
      (VectorPolynomial.lowerCentralSeries_eq_bot F.ordinary.lowerCentralSeries_eq_bot)) :=
  NilpotentLieBCHGroup.subgroup F.adaptedLieSubalgebra

abbrev PolynomialOrbit := ↥F.polynomialSubgroup

def PolynomialOrbit.log (p : F.PolynomialOrbit) : VectorPolynomial σ ℚ L := p.val.coord

theorem PolynomialOrbit.adapted (p : F.PolynomialOrbit) : F.Adapted (p.log F) := p.property

noncomputable def polynomialOrbitEval (x : σ → ℤ) : F.PolynomialOrbit →* F.Group :=
  (NilpotentLieBCHGroup.map (evalLie (fun i => (x i : ℚ)))).comp F.polynomialSubgroup.subtype

@[simp] theorem polynomialOrbitEval_coord (p : F.PolynomialOrbit) (x : σ → ℤ) :
    (F.polynomialOrbitEval x p).coord = eval (fun i => (x i : ℚ)) (p.log F) := rfl

noncomputable def toOrdinaryOrbit : F.PolynomialOrbit →* F.ordinary.PolynomialOrbit (fun _ : σ => 1) where
  toFun p := ⟨p.val, (F.ordinary.mem_adaptedSubmodule _ _).mpr (F.adapted_ordinary p.property)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem toOrdinaryOrbit_eval (p : F.PolynomialOrbit) (x : σ → ℤ) :
    F.ordinary.polynomialOrbitEval (fun _ => 1) x (F.toOrdinaryOrbit p) = F.polynomialOrbitEval x p := rfl

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3

open scoped BigOperators

theorem multidegreeWeight_finsupp {σ : Type*} [Fintype σ] (c : σ → ℕ) (a : σ →₀ ℕ) :
    multidegreeWeight c (fun i => a i) = Finsupp.weight c a := by
  simp only [multidegreeWeight, Finsupp.weight_eq_sum, smul_eq_mul, mul_comm]

namespace MultidegreeLieFiltration

open VectorPolynomial

variable {σ τ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

def WeightedAdapted (c : σ → ℕ) (v : τ → ℕ) (p : VectorPolynomial τ ℚ L) : Prop :=
  ∀ a, coefficients p a ∈ F.weightedLayer c (Finsupp.weight v a)

noncomputable def weightedAdaptedSubmodule (c : σ → ℕ) (v : τ → ℕ) :
    Submodule ℚ (VectorPolynomial τ ℚ L) where
  carrier := {p | F.WeightedAdapted c v p}
  zero_mem' := by intro a; simp only [map_zero, Finsupp.zero_apply, LieSubmodule.zero_mem]
  add_mem' hp hq := by
    intro a
    rw [map_add, Finsupp.add_apply]
    exact (F.weightedLayer c _).add_mem (hp a) (hq a)
  smul_mem' r p hp := by
    intro a
    rw [map_smul, Finsupp.smul_apply]
    exact (F.weightedLayer c _).smul_mem r (hp a)

theorem weightedAdapted_monomial (c : σ → ℕ) (v : τ → ℕ) (a : τ →₀ ℕ) {x : L}
    (hx : x ∈ F.weightedLayer c (Finsupp.weight v a)) :
    F.WeightedAdapted c v (monomial a x) := by
  classical
  intro b
  by_cases h : a = b
  · subst b
    simpa only [coefficients_monomial, Finsupp.single_eq_same] using hx
  · simp [h]

theorem weightedAdapted_lie (c : σ → ℕ) (v : τ → ℕ) {p q : VectorPolynomial τ ℚ L}
    (hp : F.WeightedAdapted c v p) (hq : F.WeightedAdapted c v q) :
    F.WeightedAdapted c v ⁅p, q⁆ := by
  classical
  change ⁅p, q⁆ ∈ F.weightedAdaptedSubmodule c v
  rw [← sum_monomial_coefficients p, ← sum_monomial_coefficients q]
  simp only [Finsupp.sum]
  rw [sum_lie_sum (coefficients p).support (coefficients q).support
    (fun a => monomial (R := ℚ) a (coefficients p a))
    (fun b => monomial (R := ℚ) b (coefficients q b))]
  apply Submodule.sum_mem
  intro a _
  apply Submodule.sum_mem
  intro b _
  rw [lie_monomial]
  apply F.weightedAdapted_monomial
  rw [map_add]
  exact F.weightedLayer_lie_mem c (hp a) (hq b)

noncomputable def weightedAdaptedLieSubalgebra (c : σ → ℕ) (v : τ → ℕ) :
    LieSubalgebra ℚ (VectorPolynomial τ ℚ L) :=
  { F.weightedAdaptedSubmodule c v with lie_mem' := F.weightedAdapted_lie c v }

theorem weightedAdapted_bch (c : σ → ℕ) (v : τ → ℕ) (t : ℕ)
    {p q : VectorPolynomial τ ℚ L} (hp : F.WeightedAdapted c v p) (hq : F.WeightedAdapted c v q) :
    F.WeightedAdapted c v (lieBCH t p q) :=
  lieBCH_mem (F.weightedAdaptedLieSubalgebra c v) t hp hq

theorem weightedAdapted_constant (c : σ → ℕ) (v : τ → ℕ) (x : L) :
    F.WeightedAdapted c v (monomial 0 x) := by
  apply F.weightedAdapted_monomial
  simp only [map_zero, F.weightedLayer_zero, LieSubmodule.mem_top]

theorem weightedAdapted_substitute (c : σ → ℕ) (v : τ → ℕ) (f : σ → MvPolynomial τ ℚ)
    (hf : ∀ i, f i ∈ weightedSupportLE v (c i)) {p : VectorPolynomial σ ℚ L}
    (hp : F.Adapted p) : F.WeightedAdapted c v (VectorPolynomial.substitute f p) := by
  intro a
  rw [coefficients_substitute]
  apply Submodule.sum_mem
  intro b _
  by_cases hc : (MvPolynomial.aeval (R := ℚ) f (MvPolynomial.monomial b 1)).coeff a = 0
  · rw [hc, zero_smul]
    exact LieSubmodule.zero_mem _
  · apply Submodule.smul_mem
    have hb : coefficients p b ∈ F.weightedLayer c (Finsupp.weight c b) :=
      F.layer_le_weightedLayer c (fun i => b i) _ (by rw [multidegreeWeight_finsupp]) (hp b)
    exact F.weightedLayer_antitone c
      (aeval_monomial_weightedSupport f c v hf b (MvPolynomial.mem_support_iff.mpr hc)) hb

end MultidegreeLieFiltration

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {σ : Type*} [DecidableEq σ]

def omittedCoordinateWeight (i j : σ) : ℕ := if j = i then 0 else 1

theorem omittedCoordinateWeight_le_one (i j : σ) : omittedCoordinateWeight i j ≤ 1 := by
  unfold omittedCoordinateWeight
  split_ifs <;> omega

theorem omittedCoordinateWeight_total [Fintype σ] (i : σ) (bound : σ → ℕ) :
    multidegreeWeight (omittedCoordinateWeight i) bound + bound i = ∑ j, bound j := by
  have h (j : σ) : omittedCoordinateWeight i j * bound j + (if j = i then bound i else 0) = bound j := by
    by_cases hj : j = i <;> simp [omittedCoordinateWeight, hj]
  have hs := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun j _ => h j)
  simpa [Finset.sum_add_distrib, multidegreeWeight] using hs

noncomputable def splitCoordinatePolynomial (i : σ) (u : MvPolynomial (Option σ) ℚ) :
    σ → MvPolynomial (Option σ) ℚ :=
  Function.update (fun j => MvPolynomial.X (some j)) i u

theorem splitCoordinatePolynomial_support (i : σ) (u : MvPolynomial (Option σ) ℚ)
    (hu : u ∈ weightedSupportLE (fun _ : Option σ => 1) 1) (j : σ) :
    splitCoordinatePolynomial i u j ∈ weightedSupportLE (fun _ : Option σ => 1) 1 := by
  by_cases hj : j = i
  · subst j
    simpa only [splitCoordinatePolynomial, Function.update_self] using hu
  · rw [splitCoordinatePolynomial, Function.update_of_ne hj]
    simpa only [MvPolynomial.X, Finsupp.weight_single, smul_eq_mul, mul_one] using
      weightedSupportLE_monomial (fun _ : Option σ => 1) (Finsupp.single (some j) 1) (1 : ℚ)

theorem splitCoordinatePolynomial_zero_support (i j : σ) :
    splitCoordinatePolynomial i 0 j ∈
      weightedSupportLE (fun _ : Option σ => 1) (omittedCoordinateWeight i j) := by
  by_cases hj : j = i
  · subst j
    simp only [splitCoordinatePolynomial, Function.update_self, omittedCoordinateWeight, ite_true]
    exact Submodule.zero_mem _
  · simp only [splitCoordinatePolynomial, Function.update_of_ne hj, omittedCoordinateWeight, ite_eq_right hj]
    simpa only [MvPolynomial.X, Finsupp.weight_single, smul_eq_mul, mul_one] using
      weightedSupportLE_monomial (fun _ : Option σ => 1) (Finsupp.single (some j) 1) (1 : ℚ)

theorem splitCoordinatePolynomial_eval (i j : σ) (u : MvPolynomial (Option σ) ℚ)
    (x : Option σ → ℚ) :
    MvPolynomial.aeval (R := ℚ) x (splitCoordinatePolynomial i u j) =
      Function.update (fun k => x (some k)) i (MvPolynomial.aeval (R := ℚ) x u) j := by
  by_cases hj : j = i <;> simp [splitCoordinatePolynomial, hj, Function.update_of_ne]

end Erdos3

end

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial

variable {σ τ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

theorem weightedAdapted_coefficients_mem (c : σ → ℕ) (v : τ → ℕ) (hv : ∀ i, 0 < v i)
    {p : VectorPolynomial τ ℚ L} (hp : F.WeightedAdapted c v p) (hzero : coefficients p 0 = 0)
    (a : τ →₀ ℕ) : coefficients p a ∈ F.weightedSubalgebra c := by
  classical
  by_cases ha : a = 0
  · rw [ha, hzero]
    exact (F.weightedSubalgebra c).zero_mem
  · have hi : ∃ i, a i ≠ 0 := by
      by_contra h
      push Not at h
      apply ha
      ext i
      exact h i
    obtain ⟨i, hi⟩ := hi
    have hpos : 1 ≤ Finsupp.weight v a := (hv i).trans_le (Finsupp.le_weight_of_ne_zero' v hi)
    exact F.weightedLayer_antitone c hpos (hp a)

noncomputable def restrictWeightedPolynomial (c : σ → ℕ) (v : τ → ℕ) (hv : ∀ i, 0 < v i)
    (p : VectorPolynomial τ ℚ L) (hp : F.WeightedAdapted c v p) (hzero : coefficients p 0 = 0) :
    VectorPolynomial τ ℚ (F.weightedSubalgebra c) :=
  restrictCoefficients (F.weightedSubalgebra c).toSubmodule p
    (F.weightedAdapted_coefficients_mem c v hv hp hzero)

theorem restrictWeightedPolynomial_adapted (c : σ → ℕ) (v : τ → ℕ) (hv : ∀ i, 0 < v i)
    (p : VectorPolynomial τ ℚ L) (hp : F.WeightedAdapted c v p) (hzero : coefficients p 0 = 0) :
    (F.weightedFiltration c).Adapted v (F.restrictWeightedPolynomial c v hv p hp hzero) := by
  apply ((F.weightedFiltration c).adapted_iff_coefficients v _).mpr
  intro a
  change (coefficients (restrictCoefficients (F.weightedSubalgebra c).toSubmodule p
      (F.weightedAdapted_coefficients_mem c v hv hp hzero)) a : L) ∈
    F.weightedLayer c (max 1 (Finsupp.weight v a))
  rw [coefficients_restrictCoefficients]
  by_cases hn : 1 ≤ Finsupp.weight v a
  · rw [max_eq_right hn]
    exact hp a
  · have hz : Finsupp.weight v a = 0 := by omega
    rw [hz]
    exact F.weightedAdapted_coefficients_mem c v hv hp hzero a

theorem restrictWeightedPolynomial_eval (c : σ → ℕ) (v : τ → ℕ) (hv : ∀ i, 0 < v i)
    (p : VectorPolynomial τ ℚ L) (hp : F.WeightedAdapted c v p) (hzero : coefficients p 0 = 0)
    (x : τ → ℚ) :
    (eval (V := F.weightedSubalgebra c) x
      (F.restrictWeightedPolynomial c v hv p hp hzero) : L) = eval x p :=
  eval_restrictCoefficients (F.weightedSubalgebra c).toSubmodule p
    (F.weightedAdapted_coefficients_mem c v hv hp hzero) x

noncomputable def restrictWeightedOrbit (c : σ → ℕ) (v : τ → ℕ) (hv : ∀ i, 0 < v i)
    (p : VectorPolynomial τ ℚ L) (hp : F.WeightedAdapted c v p) (hzero : coefficients p 0 = 0) :
    (F.weightedFiltration c).PolynomialOrbit v :=
  NilpotentLieFiltration.polynomialOrbitOfLog (F.restrictWeightedPolynomial c v hv p hp hzero)
    (F.restrictWeightedPolynomial_adapted c v hv p hp hzero)

theorem restrictWeightedOrbit_eval (c : σ → ℕ) (v : τ → ℕ) (hv : ∀ i, 0 < v i)
    (p : VectorPolynomial τ ℚ L) (hp : F.WeightedAdapted c v p) (hzero : coefficients p 0 = 0)
    (x : τ → ℤ) :
    (((F.weightedFiltration c).polynomialOrbitEval v x
      (F.restrictWeightedOrbit c v hv p hp hzero)).coord : L) =
      eval (fun i => (x i : ℚ)) p :=
  F.restrictWeightedPolynomial_eval c v hv p hp hzero (fun i => (x i : ℚ))

end Erdos3.MultidegreeLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.QuotientCoordinateRadius
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def quotientCoordinateRadius (δ K : ℝ) (d : ℕ) : ℝ :=
  δ / (δ + 4 * K ^ 2 * (d + 1))

theorem quotientCoordinateRadius_pos {δ K : ℝ} (hδ : 0 < δ) (d : ℕ) :
    0 < quotientCoordinateRadius δ K d := by
  unfold quotientCoordinateRadius
  positivity

theorem quotientCoordinateRadius_le_one {δ K : ℝ} (hδ : 0 < δ) (d : ℕ) :
    quotientCoordinateRadius δ K d ≤ 1 := by
  unfold quotientCoordinateRadius
  apply (div_le_one (by positivity)).mpr
  nlinarith [sq_nonneg K, Nat.cast_nonneg (α := ℝ) d,
    mul_nonneg (sq_nonneg K) (show (0 : ℝ) ≤ d + 1 by positivity)]

theorem quotientCoordinateRadius_small {δ K : ℝ} (hδ : 0 < δ) (d : ℕ) :
    4 * K ^ 2 * (d + 1) * quotientCoordinateRadius δ K d ≤ δ := by
  unfold quotientCoordinateRadius
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [sq_nonneg δ]

theorem quotientCoordinateRadius_inverse {δ K : ℝ} (hδ : 0 < δ) (d : ℕ) :
    1 / quotientCoordinateRadius δ K d = 1 + 4 * K ^ 2 * (d + 1) * (1 / δ) := by
  unfold quotientCoordinateRadius
  field_simp

theorem quotientCoordinateRadius_inverse_power_budget (A B : ℕ) (hA : 2 ≤ A) (hB : 2 ≤ B)
    {δ K p : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K) (hp : 0 ≤ p) (d : ℕ) (hd : (d : ℝ) ≤ p)
    (hδp : 1 / δ ≤ Real.exp ((p + A) ^ A)) (hKp : K ≤ Real.exp ((p + B) ^ B)) :
    1 / quotientCoordinateRadius δ K d ≤ Real.exp ((p + (A + B + 3 : ℕ)) ^ (A + B + 3)) := by
  let C := A + B
  let q := (p + C) ^ C
  have hC : 2 ≤ C := by dsimp [C]; omega
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hqδ : 1 / δ ≤ Real.exp q := hδp.trans (Real.exp_le_exp.mpr
    (shifted_power_self_mono (C := A) (D := C) hp (by omega) (by dsimp [C]; omega)))
  have hqK : K ≤ Real.exp q := hKp.trans (Real.exp_le_exp.mpr
    (shifted_power_self_mono (C := B) (D := C) hp (by omega) (by dsimp [C]; omega)))
  have hpq : p + 1 ≤ q := by
    simpa only [Nat.cast_one, pow_one] using
      shifted_power_self_mono (C := 1) (D := C) hp le_rfl (by omega)
  have hdim : (d : ℝ) + 1 ≤ Real.exp q := by linarith [Real.add_one_le_exp q]
  have hproduct : K ^ 2 * ((d : ℝ) + 1) * (1 / δ) ≤ Real.exp (4 * q) := by
    calc
      _ ≤ (Real.exp q) ^ 2 * Real.exp q * Real.exp q := by gcongr
      _ = (Real.exp q) ^ 4 := by ring
      _ = _ := (Real.exp_nat_mul q 4).symm
  have hfive : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hbasic : 1 / quotientCoordinateRadius δ K d ≤ Real.exp (4 * q + 4) := by
    rw [quotientCoordinateRadius_inverse hδ]
    calc
      _ ≤ 5 * Real.exp (4 * q) := by nlinarith [Real.one_le_exp (show 0 ≤ 4 * q by positivity)]
      _ ≤ Real.exp 4 * Real.exp (4 * q) := mul_le_mul_of_nonneg_right hfive (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  apply hbasic.trans
  apply Real.exp_le_exp.mpr
  let t : ℝ := p + (C + 3 : ℕ)
  have ht : 5 ≤ t := by
    have hC' : (2 : ℝ) ≤ C := by exact_mod_cast hC
    dsimp [t]
    push_cast
    linarith
  have hpow : 1 ≤ t ^ C := one_le_pow₀ (by linarith)
  have hqt : q ≤ t ^ C := by
    apply pow_le_pow_left₀ (by positivity)
    dsimp [t]
    push_cast
    linarith
  calc
    4 * q + 4 ≤ 8 * t ^ C := by linarith
    _ ≤ t ^ 2 * t ^ C := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = t ^ (C + 2) := by rw [← pow_add, Nat.add_comm]
    _ ≤ t ^ (C + 3) := pow_le_pow_right₀ (by linarith) (by omega)

theorem product_two_power_bounds (A : ℕ) (hA : 2 ≤ A) {x y p : ℝ}
    (hy : 0 ≤ y) (hp : 0 ≤ p)
    (hx : x ≤ Real.exp ((p + A) ^ A)) (hyb : y ≤ Real.exp ((p + A) ^ A)) :
    x * y ≤ Real.exp ((p + (A + 5 : ℕ)) ^ (A + 5)) := by
  calc
    x * y ≤ Real.exp ((p + A) ^ A) * Real.exp ((p + A) ^ A) :=
      mul_le_mul hx hyb hy (Real.exp_nonneg _)
    _ = Real.exp (2 * (p + A) ^ A) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (2 * (p + A) ^ A + 16) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ _ := Real.exp_le_exp.mpr (enlarged_power_dominates_twice_add_sixteen hp A hA)

theorem quotient_chart_parameter_budget (A B E F : ℕ)
    (hA : 2 ≤ A) (hB : 2 ≤ B) (hE : 2 ≤ E) (hF : 2 ≤ F)
    {δ C U V p : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hU : 0 ≤ U)
    (hp : 0 ≤ p) (d : ℕ) (hd : (d : ℝ) ≤ p)
    (hδp : 1 / δ ≤ Real.exp ((p + A) ^ A)) (hCp : C ≤ Real.exp ((p + B) ^ B))
    (hUp : U ≤ Real.exp ((p + E) ^ E)) (hVp : V ≤ Real.exp ((p + F) ^ F)) :
    let D := A + B + E + F + 10
    1 / quotientCoordinateRadius δ C d ≤ Real.exp ((p + D) ^ D) ∧
      C * U ≤ Real.exp ((p + D) ^ D) ∧ V * C ≤ Real.exp ((p + D) ^ D) := by
  let T := A + B + E + F + 5
  have hT : 2 ≤ T := by dsimp [T]; omega
  have hshift {N : ℕ} (hN : 1 ≤ N) (hNT : N ≤ T) :
      Real.exp ((p + N) ^ N) ≤ Real.exp ((p + T) ^ T) :=
    Real.exp_le_exp.mpr (shifted_power_self_mono hp hN hNT)
  have hCq := hCp.trans (hshift (by omega) (by dsimp [T]; omega))
  have hUq := hUp.trans (hshift (by omega) (by dsimp [T]; omega))
  have hVq := hVp.trans (hshift (by omega) (by dsimp [T]; omega))
  have hCU := product_two_power_bounds T hT hU hp hCq hUq
  have hVC := product_two_power_bounds T hT hC hp hVq hCq
  have hr := quotientCoordinateRadius_inverse_power_budget A B hA hB hδ hC hp d hd hδp hCp
  have hr' : 1 / quotientCoordinateRadius δ C d ≤ Real.exp ((p + (T + 5 : ℕ)) ^ (T + 5)) :=
    hr.trans (Real.exp_le_exp.mpr (shifted_power_self_mono (C := A + B + 3) (D := T + 5)
      hp (by omega) (by dsimp [T]; omega)))
  have heq : T + 5 = A + B + E + F + 10 := rfl
  simpa only [heq] using And.intro hr' (And.intro hCU hVC)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.WeightedPolynomialPotentialExtension
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial
variable {σ τ : Type*} [Fintype σ] [Fintype τ]

noncomputable def coordinateWeightProjection (w : σ → ℕ) (n : ℕ) :
    (σ → ℚ) →ₗ[ℚ] (σ → ℚ) where
  toFun x i := if w i = n then x i else 0
  map_add' x y := by funext i; by_cases hi : w i = n <;> simp [hi]
  map_smul' r x := by funext i; by_cases hi : w i = n <;> simp [hi]

noncomputable def weightedLinearLeftInverse
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (v : τ → ℕ) (w : σ → ℕ) :
    (σ → ℚ) →ₗ[ℚ] (τ → ℚ) where
  toFun x j := A.leftInverse (coordinateWeightProjection w (v j) x) j
  map_add' x y := by funext j; simp only [map_add, Pi.add_apply]
  map_smul' r x := by funext j; simp only [map_smul, Pi.smul_apply, RingHom.id_apply]

omit [Fintype σ] in
theorem weightedLinearLeftInverse_apply [DecidableEq τ]
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (v : τ → ℕ) (w : σ → ℕ)
    (hweight : ∀ j i, v j ≠ w i → A (Pi.single j 1) i = 0)
    (hA : Function.Injective A) (x : τ → ℚ) :
    weightedLinearLeftInverse A v w (A x) = x := by
  funext j
  change A.leftInverse (fun i => if w i = v j then A x i else 0) j = x j
  rw [← linearMap_coordinateGradeProjection A v w hweight,
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hA)]
  simp

omit [Fintype σ] [Fintype τ] in
theorem weightedLinearLeftInverse_weighted [DecidableEq σ]
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (v : τ → ℕ) (w : σ → ℕ)
    (i : σ) (j : τ) (hij : w i ≠ v j) :
    weightedLinearLeftInverse A v w (Pi.single i 1) j = 0 := by
  change A.leftInverse (fun k => if w k = v j then (Pi.single i (1 : ℚ) : σ → ℚ) k else 0) j = 0
  have hzero : (fun k => if w k = v j then (Pi.single i (1 : ℚ) : σ → ℚ) k else 0) = 0 := by
    funext k
    by_cases hk : k = i
    · subst k
      simp [hij]
    · simp [Pi.single_eq_of_ne hk]
  rw [hzero, map_zero]
  rfl

theorem polynomialLinearRestriction_leftInverse
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (B : (σ → ℚ) →ₗ[ℚ] (τ → ℚ))
    (hBA : ∀ x, B (A x) = x) (V : MvPolynomial τ ℚ) :
    polynomialLinearRestriction A (polynomialLinearRestriction B V) = V := by
  apply MvPolynomial.funext
  intro x
  rw [eval_polynomialLinearRestriction, eval_polynomialLinearRestriction, hBA]

theorem exists_weighted_polynomial_extension [DecidableEq σ] [DecidableEq τ]
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (v : τ → ℕ) (w : σ → ℕ)
    (hweight : ∀ j i, v j ≠ w i → A (Pi.single j 1) i = 0)
    (hA : Function.Injective A) {d : ℕ} (V : MvPolynomial τ ℚ)
    (hV : V.IsWeightedHomogeneous v d) :
    ∃ W : MvPolynomial σ ℚ, W.IsWeightedHomogeneous w d ∧ polynomialLinearRestriction A W = V := by
  let B := weightedLinearLeftInverse A v w
  refine ⟨polynomialLinearRestriction B V, ?_, ?_⟩
  · exact polynomialLinearRestriction_isWeightedHomogeneous B w v
      (weightedLinearLeftInverse_weighted A v w) hV
  · exact polynomialLinearRestriction_leftInverse A B
      (weightedLinearLeftInverse_apply A v w hweight hA) V

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RealifiedTripleProjections
noncomputable section
namespace OAI

section

namespace Erdos3.MultidegreeLieFiltration

open scoped TensorProduct

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

noncomputable def additiveTripleProjection (i : σ) (hi : bound i ≤ 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1) (j : Fin 3) :
    F.additiveTripleSubalgebra i hi c hc →ₗ⁅ℚ⁆ L :=
  (liePiEval j).comp (F.additiveTripleToPi i hi c hc)

@[simp] theorem additiveTripleProjection_zero (i : σ) (hi : bound i ≤ 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1) :
    F.additiveTripleProjection i hi c hc 0 = F.additiveTripleFirst i hi c hc := rfl

@[simp] theorem additiveTripleProjection_one (i : σ) (hi : bound i ≤ 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1) :
    F.additiveTripleProjection i hi c hc 1 = F.additiveTripleSecond i hi c hc := rfl

@[simp] theorem additiveTripleProjection_two (i : σ) (hi : bound i ≤ 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1) :
    F.additiveTripleProjection i hi c hc 2 = F.additiveTripleThird i hi c hc := rfl

noncomputable def realAdditiveTripleProjection (i : σ) (hi : bound i ≤ 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1) (j : Fin 3) :
    (F.additiveTripleFiltration i hi c hc).realification.Group →* F.realification.Group :=
  NilpotentLieBCHGroup.realificationMap
    (hnil := (F.additiveTripleFiltration i hi c hc).lowerCentralSeries_eq_bot)
    (hM := F.ordinary.lowerCentralSeries_eq_bot) (F.additiveTripleProjection i hi c hc j)

theorem realifiedAdditiveTripleEquiv_projection (i : σ) (hi : bound i ≤ 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1) (j : Fin 3)
    (x : ℝ ⊗[ℚ] F.additiveTripleSubalgebra i hi c hc) :
    tripleToPi (F.realifiedAdditiveTripleEquiv i hi c hc x).val j =
      realificationLieHom (F.additiveTripleProjection i hi c hc j) x := by
  rw [F.realifiedAdditiveTripleEquiv_coe]
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    rw [realificationLieHom_tmul, realTripleEquiv_tmul, realificationLieHom_tmul]
    fin_cases j <;> rfl
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

theorem realAdditiveTripleProjection_coord (i : σ) (hi : bound i ≤ 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1) (j : Fin 3)
    (g : (F.additiveTripleFiltration i hi c hc).realification.Group) :
    (F.realAdditiveTripleProjection i hi c hc j g).coord =
      tripleToPi (F.realifiedAdditiveTripleEquiv i hi c hc g.coord).val j :=
  (F.realifiedAdditiveTripleEquiv_projection i hi c hc j g.coord).symm

theorem realAdditiveTripleProjection_jointly_injective (i : σ) (hi : bound i ≤ 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1)
    {g h : (F.additiveTripleFiltration i hi c hc).realification.Group}
    (heq : ∀ j, F.realAdditiveTripleProjection i hi c hc j g =
      F.realAdditiveTripleProjection i hi c hc j h) : g = h := by
  apply NilpotentLieBCHGroup.ext
  apply (F.realifiedAdditiveTripleEquiv i hi c hc).injective
  apply Subtype.ext
  apply tripleToPi_injective
  funext j
  simpa only [F.realAdditiveTripleProjection_coord] using
    congrArg NilpotentLieBCHGroup.coord (heq j)

end Erdos3.MultidegreeLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.QuotientInducedMark
noncomputable section
namespace OAI

section

namespace Erdos3

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]

noncomputable def lieQuotientDescend (I : LieIdeal ℚ L) (f : L →ₗ⁅ℚ⁆ M)
    (hI : ∀ x ∈ I, f x = 0) : (L ⧸ I) →ₗ⁅ℚ⁆ M :=
  { toLinearMap := I.toSubmodule.liftQ f.toLinearMap hI
    map_lie' {x y} := by
      obtain ⟨a, rfl⟩ := lieQuotientMap_surjective I x
      obtain ⟨b, rfl⟩ := lieQuotientMap_surjective I y
      exact f.map_lie a b }

@[simp] theorem lieQuotientDescend_mk (I : LieIdeal ℚ L) (f : L →ₗ⁅ℚ⁆ M)
    (hI : ∀ x ∈ I, f x = 0) (x : L) :
    lieQuotientDescend I f hI (lieQuotientMap I x) = f x := rfl

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s t : ℕ}
  (F : NilpotentLieFiltration L s)

def quotientLie (I : LieIdeal ℚ L) (hI : F.layer (t + 1) ≤ I.toSubmodule) :
    NilpotentLieFiltration (L ⧸ I) t where
  layer j := (F.layer j).map (lieQuotientMap I).toLinearMap
  antitone := fun _ _ hij => Submodule.map_mono (F.antitone hij)
  one_eq_top := by
    rw [F.one_eq_top, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (lieQuotientMap_surjective I)
  lie_mem := by
    rintro i j x y ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨⁅a, b⁆, F.lie_mem ha hb, (lieQuotientMap I).map_lie a b⟩
  terminal := by
    apply bot_unique
    rintro x ⟨a, ha, rfl⟩
    exact (lieQuotientMap_eq_zero I a).mpr (hI ha)

theorem quotientLie_mem (I : LieIdeal ℚ L) (hI : F.layer (t + 1) ≤ I.toSubmodule)
    {j : ℕ} {x : L} (hx : x ∈ F.layer j) :
    lieQuotientMap I x ∈ (F.quotientLie I hI).layer j := ⟨x, hx, rfl⟩

theorem adapted_quotientLie {σ : Type*} (I : LieIdeal ℚ L)
    (hI : F.layer (t + 1) ≤ I.toSubmodule) (w : σ → ℕ)
    {p : VectorPolynomial σ ℚ L} (hp : F.Adapted w p) :
    (F.quotientLie I hI).Adapted w (VectorPolynomial.map (lieQuotientMap I).toLinearMap p) :=
  F.adapted_map (F.quotientLie I hI) (lieQuotientMap I).toLinearMap
    (fun _ _ hx => F.quotientLie_mem I hI hx) w hp

def quotientTop (F : NilpotentLieFiltration L (s + 1)) :
    NilpotentLieFiltration (L ⧸ F.layerIdeal (s + 1)) s :=
  F.quotientLie (F.layerIdeal (s + 1)) le_rfl

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open NilpotentLieBCHGroup VectorPolynomial

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s t : ℕ}
  (F : NilpotentLieFiltration L s) (I : LieIdeal ℚ L)
  (hI : F.layer (t + 1) ≤ I.toSubmodule)

noncomputable def quotientStepHom : F.Group →* (F.quotientLie I hI).Group :=
  mapOfSteps (lieQuotientMap I)

@[simp] theorem quotientStepHom_coord (g : F.Group) :
    (F.quotientStepHom I hI g).coord = lieQuotientMap I g.coord := rfl

theorem quotientStepHom_surjective : Function.Surjective (F.quotientStepHom I hI) :=
  mapOfSteps_surjective _ (lieQuotientMap_surjective I)

theorem quotientStepHom_ker : (F.quotientStepHom I hI).ker =
    NilpotentLieBCHGroup.subgroup (hnil := F.lowerCentralSeries_eq_bot) I.toLieSubalgebra := by
  ext g
  change quotientStepHom F I hI g = 1 ↔ g.coord ∈ I
  constructor
  · intro h
    exact (lieQuotientMap_eq_zero I g.coord).mp (congrArg coord h)
  · intro h
    exact NilpotentLieBCHGroup.ext ((lieQuotientMap_eq_zero I g.coord).mpr h)

theorem quotientStepHom_eq_changeStep : F.quotientStepHom I hI =
    (changeStep (lie_quotient_lowerCentralSeries_eq_bot F.lowerCentralSeries_eq_bot I)
      (F.quotientLie I hI).lowerCentralSeries_eq_bot).toMonoidHom.comp
        (quotientHom (hnil := F.lowerCentralSeries_eq_bot) I) := by
  ext g
  rfl

noncomputable def quotientStepEquiv : F.Group ⧸ (F.quotientStepHom I hI).ker ≃*
    (F.quotientLie I hI).Group :=
  QuotientGroup.quotientKerEquivOfSurjective _ (F.quotientStepHom_surjective I hI)

noncomputable def quotientPolynomialOrbit {σ : Type*} {w : σ → ℕ} (p : F.PolynomialOrbit w) :
    (F.quotientLie I hI).PolynomialOrbit w :=
  polynomialOrbitOfLog (VectorPolynomial.map (lieQuotientMap I).toLinearMap p.log)
    (F.adapted_quotientLie I hI w p.adapted)

@[simp] theorem quotientPolynomialOrbit_log {σ : Type*} {w : σ → ℕ} (p : F.PolynomialOrbit w) :
    (F.quotientPolynomialOrbit I hI p).log =
      VectorPolynomial.map (lieQuotientMap I).toLinearMap p.log := rfl

theorem quotientPolynomialOrbit_eval {σ : Type*} {w : σ → ℕ} (p : F.PolynomialOrbit w) (x : σ → ℤ) :
    (F.quotientLie I hI).polynomialOrbitEval w x (F.quotientPolynomialOrbit I hI p) =
      F.quotientStepHom I hI (F.polynomialOrbitEval w x p) := by
  apply NilpotentLieBCHGroup.ext
  simp only [polynomialOrbitEval_coord, quotientPolynomialOrbit_log, quotientStepHom_coord, eval_map]
  rfl

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial
open scoped BigOperators

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

noncomputable def quotientMultidegree (I : LieIdeal ℚ L) :
    MultidegreeLieFiltration σ (L ⧸ I) s bound where
  ordinary := F.ordinary.quotientLie I (by rw [F.ordinary.terminal]; exact bot_le)
  layer a := (F.layer a).map (lieQuotientMap I).toLinearMap
  antitone := fun _ _ hab => Submodule.map_mono (F.antitone hab)
  zero_eq_top := by
    rw [F.zero_eq_top, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (lieQuotientMap_surjective I)
  lie_mem := by
    rintro a b x y ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    exact ⟨⁅p, q⁆, F.lie_mem hp hq, (lieQuotientMap I).map_lie p q⟩
  terminal := by
    intro a ha
    rw [F.terminal a ha, Submodule.map_bot]
  degree_eq := by
    intro n
    change (F.ordinary.layer n).map (lieQuotientMap I).toLinearMap = _
    rw [F.degree_eq]
    simp only [Submodule.map_iSup]

theorem quotientMultidegree_mem (I : LieIdeal ℚ L) {a : σ → ℕ} {x : L}
    (hx : x ∈ F.layer a) :
    lieQuotientMap I x ∈ (F.quotientMultidegree I).layer a := ⟨x, hx, rfl⟩

theorem quotientMultidegree_layer_eq_bot (I : LieIdeal ℚ L) (a : σ → ℕ)
    (ha : F.layer a ≤ I.toSubmodule) : (F.quotientMultidegree I).layer a = ⊥ := by
  apply bot_unique
  rintro x ⟨y, hy, rfl⟩
  exact (lieQuotientMap_eq_zero I y).mpr (ha hy)

theorem quotientMultidegree_adapted (I : LieIdeal ℚ L)
    {p : VectorPolynomial σ ℚ L} (hp : F.Adapted p) :
    (F.quotientMultidegree I).Adapted (VectorPolynomial.map (lieQuotientMap I).toLinearMap p) := by
  intro a
  rw [coefficients_map]
  exact F.quotientMultidegree_mem I (hp a)

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open NilpotentLieBCHGroup VectorPolynomial
open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s t : ℕ}
  (F : NilpotentLieFiltration L s) (I : LieIdeal ℚ L)
  (hI : F.layer (t + 1) ≤ I.toSubmodule)

noncomputable def realQuotientStepHom :
    F.realification.Group →* (F.quotientLie I hI).realification.Group :=
  realificationMap (hnil := F.lowerCentralSeries_eq_bot)
    (hM := (F.quotientLie I hI).lowerCentralSeries_eq_bot) (lieQuotientMap I)

theorem realQuotientStepHom_surjective : Function.Surjective (F.realQuotientStepHom I hI) := by
  intro g
  obtain ⟨x, hx⟩ := LinearMap.lTensor_surjective ℝ (lieQuotientMap_surjective I) g.coord
  exact ⟨⟨x⟩, NilpotentLieBCHGroup.ext hx⟩

theorem mem_realQuotientStepHom_ker (g : F.realification.Group) :
    g ∈ (F.realQuotientStepHom I hI).ker ↔ g.coord ∈ I.toSubmodule.baseChange ℝ := by
  constructor
  · intro hg
    apply (realification_mkQ_eq_zero_iff I.toSubmodule g.coord).mp
    exact congrArg (fun z : (F.quotientLie I hI).realification.Group => z.coord)
      (MonoidHom.mem_ker.mp hg)
  · intro hg
    apply MonoidHom.mem_ker.mpr
    apply NilpotentLieBCHGroup.ext
    exact (realification_mkQ_eq_zero_iff I.toSubmodule g.coord).mpr hg

theorem realQuotientStepHom_lattice (Γ : Subgroup F.Group) :
    (Γ.map (F.quotientStepHom I hI)).map realificationHom =
      (Γ.map realificationHom).map (F.realQuotientStepHom I hI) := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1

theorem realQuotientStep_mem_layer {j : ℕ} {x : ℝ ⊗[ℚ] L}
    (hx : x ∈ F.realification.layer j) :
    realificationLieHom (lieQuotientMap I) x ∈ (F.quotientLie I hI).realification.layer j := by
  have hmap : (F.layer j).baseChange ℝ ≤
      (((F.layer j).map (lieQuotientMap I).toLinearMap).baseChange ℝ).comap
        (realificationLieHom (lieQuotientMap I)).toLinearMap := by
    rw [Submodule.baseChange_eq_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    change (1 : ℝ) ⊗ₜ[ℚ] (lieQuotientMap I a) ∈
      ((F.layer j).map (lieQuotientMap I).toLinearMap).baseChange ℝ
    exact Submodule.tmul_mem_baseChange_of_mem 1 ⟨a, ha, rfl⟩
  exact hmap hx

noncomputable def realQuotientPolynomialOrbit {σ : Type*} {w : σ → ℕ}
    (q : F.realification.PolynomialOrbit w) : (F.quotientLie I hI).realification.PolynomialOrbit w :=
  polynomialOrbitOfLog (VectorPolynomial.map
    (realLieHomToRat (realificationLieHom (lieQuotientMap I))).toLinearMap q.log)
    (F.realification.adapted_map (F.quotientLie I hI).realification _
      (fun _ _ hx => F.realQuotientStep_mem_layer I hI hx) w q.adapted)

theorem realQuotientPolynomialOrbit_eval {σ : Type*} {w : σ → ℕ}
    (q : F.realification.PolynomialOrbit w) (x : σ → ℤ) :
    (F.quotientLie I hI).realification.polynomialOrbitEval w x
      (F.realQuotientPolynomialOrbit I hI q) =
        F.realQuotientStepHom I hI (F.realification.polynomialOrbitEval w x q) := by
  apply NilpotentLieBCHGroup.ext
  change eval (fun i => (x i : ℚ)) (VectorPolynomial.map
    (realLieHomToRat (realificationLieHom (lieQuotientMap I))).toLinearMap q.log) = _
  rw [eval_map]
  rfl

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

open scoped TensorProduct

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
  [LieRing M] [LieAlgebra ℚ M]
  (I : LieIdeal ℚ L) (π : L →ₗ⁅ℚ⁆ M) (hker : ∀ x ∈ I, π x = 0)

noncomputable def quotientInducedMark : (L ⧸ I) →ₗ⁅ℚ⁆ M :=
  lieQuotientDescend I π hker

@[simp] theorem quotientInducedMark_mk (x : L) :
    quotientInducedMark I π hker (lieQuotientMap I x) = π x := rfl

@[simp] theorem quotientInducedMark_comp :
    (quotientInducedMark I π hker).comp (lieQuotientMap I) = π := by
  ext x
  rfl

@[simp] theorem quotientInducedMark_real_mk (x : ℝ ⊗[ℚ] L) :
    realificationLieHom (quotientInducedMark I π hker)
      (realificationLieHom (lieQuotientMap I) x) = realificationLieHom π x := by
  induction x using TensorProduct.inductionOn with
  | tmul a x => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

@[simp] theorem quotientInducedMark_real_comp :
    (realificationLieHom (quotientInducedMark I π hker)).comp
      (realificationLieHom (lieQuotientMap I)) = realificationLieHom π := by
  ext x
  exact quotientInducedMark_real_mk I π hker x

namespace NilpotentLieFiltration

variable {s t u : ℕ} (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M u)

theorem quotientInducedMark_mem_layer
    (I : LieIdeal ℚ L) (hkill : F.layer (t + 1) ≤ I.toSubmodule)
    (π : L →ₗ⁅ℚ⁆ M) (hker : ∀ x ∈ I, π x = 0)
    (hπ : ∀ j, ∀ x ∈ F.layer j, π x ∈ G.layer j)
    (j : ℕ) (y : L ⧸ I) (hy : y ∈ (F.quotientLie I hkill).layer j) :
    quotientInducedMark I π hker y ∈ G.layer j := by
  obtain ⟨x, hx, rfl⟩ := hy
  exact hπ j x hx

theorem quotientInducedMark_realQuotientStepHom
    (I : LieIdeal ℚ L) (hkill : F.layer (t + 1) ≤ I.toSubmodule)
    (π : L →ₗ⁅ℚ⁆ M) (hker : ∀ x ∈ I, π x = 0)
    (g : F.realification.Group) :
    NilpotentLieBCHGroup.realificationMap
      (hnil := (F.quotientLie I hkill).lowerCentralSeries_eq_bot)
      (hM := G.lowerCentralSeries_eq_bot) (quotientInducedMark I π hker)
      (F.realQuotientStepHom I hkill g) =
        NilpotentLieBCHGroup.realificationMap
          (hnil := F.lowerCentralSeries_eq_bot) (hM := G.lowerCentralSeries_eq_bot) π g := by
  apply NilpotentLieBCHGroup.ext
  exact quotientInducedMark_real_mk I π hker g.coord

end NilpotentLieFiltration
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.BCHUniformQuotientCharts
noncomputable section
namespace OAI

section

namespace Erdos3

def bchProductCoefficientBase (s : ℕ) : ℕ :=
  2 * s + 4 + finiteSeriesDenominator s +
    (s + 1) * ((s + 1) * finiteSeriesNumeratorBound s) + finiteSeriesNumeratorBound s

def bchProductCoefficientHeight (s n : ℕ) : ℕ :=
  bchProductCoefficientBase s ^ ((s + 2) * (n + 2))

theorem bchProductCoefficientBase_pos (s : ℕ) : 0 < bchProductCoefficientBase s := by
  unfold bchProductCoefficientBase
  omega

theorem bchProductDenominator_le_height (s n : ℕ) :
    bchProductDenominator s n ≤ bchProductCoefficientHeight s n := by
  let B := bchProductCoefficientBase s
  have hB : 1 ≤ B := bchProductCoefficientBase_pos s
  have hD : finiteSeriesDenominator s ≤ B := by dsimp [B, bchProductCoefficientBase]; omega
  unfold bchProductDenominator bchProductCoefficientHeight
  change finiteSeriesDenominator s * (finiteSeriesDenominator s ^ n) ^ s ≤ B ^ ((s + 2) * (n + 2))
  calc
    _ ≤ B * (B ^ n) ^ s := Nat.mul_le_mul hD (Nat.pow_le_pow_left (Nat.pow_le_pow_left hD _) _)
    _ = B ^ (1 + n * s) := by rw [← pow_mul, ← pow_succ']; congr 1; omega
    _ ≤ _ := Nat.pow_le_pow_right hB (by nlinarith)

theorem bchProductNumeratorBound_le_height (s n : ℕ) :
    bchProductNumeratorBound s n ≤ bchProductCoefficientHeight s n := by
  let B := bchProductCoefficientBase s
  let A := (s + 1) * ((s + 1) * finiteSeriesNumeratorBound s)
  have hB : 1 ≤ B := bchProductCoefficientBase_pos s
  have hD : finiteSeriesDenominator s ≤ B := by dsimp [B, bchProductCoefficientBase]; omega
  have hA : A ≤ B := by dsimp [A, B, bchProductCoefficientBase]; omega
  have hs : s + 1 ≤ B := by dsimp [B, bchProductCoefficientBase]; omega
  have hU : finiteSeriesNumeratorBound s ≤ B := by dsimp [B, bchProductCoefficientBase]; omega
  have hsum : finiteSeriesDenominator s ^ n + (s + 1) * (A ^ n + finiteSeriesDenominator s ^ n) ≤
      B ^ (n + 1) := by
    calc
      _ ≤ B ^ n + (s + 1) * (B ^ n + B ^ n) :=
        Nat.add_le_add (Nat.pow_le_pow_left hD _)
          (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.pow_le_pow_left hA _) (Nat.pow_le_pow_left hD _)))
      _ = (2 * s + 3) * B ^ n := by ring
      _ ≤ B * B ^ n := Nat.mul_le_mul_right _ (by dsimp [B, bchProductCoefficientBase]; omega)
      _ = _ := (pow_succ' B n).symm
  unfold bchProductNumeratorBound bchProductCoefficientHeight
  change (s + 1) * finiteSeriesNumeratorBound s *
    (finiteSeriesDenominator s ^ n + (s + 1) * (A ^ n + finiteSeriesDenominator s ^ n)) ^ s ≤
      B ^ ((s + 2) * (n + 2))
  calc
    _ ≤ (B * B) * (B ^ (n + 1)) ^ s :=
      Nat.mul_le_mul (Nat.mul_le_mul hs hU) (Nat.pow_le_pow_left hsum _)
    _ = B ^ (2 + (n + 1) * s) := by rw [← pow_two, ← pow_mul, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right hB (by nlinarith)

variable {X : Type*}

theorem bchProductWordCoefficient_height (s : ℕ) (xs : List X) (w : FreeMonoid X)
    (hw : w.length ≤ s) :
    RationalHeightLE (freeWordCoefficients (bchProductPolynomial s xs) w)
      (bchProductCoefficientHeight s xs.length) := by
  exact ((bchProductPolynomial_coefficient_bound s xs).rationalHeight
    (bchProductDenominator_pos s xs.length) w hw).mono
      (max_le (bchProductDenominator_le_height s xs.length) (bchProductNumeratorBound_le_height s xs.length))

theorem bchProductBracketCoefficient_height (s : ℕ) (xs : List X) {w : FreeSemigroup X}
    (hw : w ∈ bchProductBracketSupport s xs) :
    RationalHeightLE (bchProductBracketCoefficient s xs w)
      (bchProductCoefficientHeight s xs.length * (s + 1)) := by
  have hlen := bchProductBracketSupport_length s xs hw
  have hword := bchProductWordCoefficient_height s xs w.toFreeMonoid
    (by simpa only [freeSemigroup_toFreeMonoid_length] using hlen)
  have hinv : RationalHeightLE ((w.length : ℚ)⁻¹) (s + 1) := by
    have hpos : 0 < w.length := by change 0 < w.tail.length + 1; omega
    have h := rationalHeightLE_fraction (1 : ℤ) (w.length : ℤ)
      (by exact_mod_cast hpos.ne') (H := s + 1) (by simp)
      (by simpa only [Int.natAbs_natCast] using hlen.trans (Nat.le_succ s))
    simpa only [Int.cast_one, Int.cast_natCast, one_div] using h
  rw [bchProductBracketCoefficient, bchProductWordCoefficients_eq, ite_eq_left hlen, div_eq_mul_inv]
  exact hword.mul hinv

variable {ι : Type*} [Fintype ι]

theorem bchProductCoordinatePolynomial_height (c : ι → ι → ι → ℚ) {H : ℕ}
    (hc : ∀ i j k, RationalHeightLE (c i j k) H) (s : ℕ) (xs : List X) (k : ι) :
    RationalPolynomialHeightLE (bchProductCoordinatePolynomial c s xs k)
      (((bchProductBracketSupport s xs).card + 1) *
        (bchProductCoefficientHeight s xs.length * (s + 1) *
          lieCoordinateHeight (Fintype.card ι) H s) ^ (bchProductBracketSupport s xs).card) := by
  apply RationalPolynomialHeightLE.sum_finset
  intro w hw
  exact RationalPolynomialHeightLE.C_mul (bchProductBracketCoefficient_height s xs hw)
    ((dynkinCoordinatePolynomial_height c hc w k).mono
      (lieCoordinateHeight_mono_length _ _ (bchProductBracketSupport_length s xs hw)))

end Erdos3

end

section

namespace Erdos3

theorem bchProductCoefficientHeight_le_exp (s n C : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hn : (n : ℝ) ≤ p) (hB : bchProductCoefficientBase s ≤ C) (hs : s + 2 ≤ C) :
    (bchProductCoefficientHeight s n : ℝ) ≤ Real.exp ((p + C) ^ 3) := by
  let t : ℝ := p + C
  have hbase : (bchProductCoefficientBase s : ℝ) ≤ t := by
    have h := (Nat.cast_le (α := ℝ)).mpr hB
    dsimp [t]
    linarith
  have hs' : (s : ℝ) + 2 ≤ t := by
    have h : (s : ℝ) + 2 ≤ C := by exact_mod_cast hs
    dsimp [t]
    linarith
  have hn' : (n : ℝ) + 2 ≤ t := by
    have hC : (2 : ℝ) ≤ C := by exact_mod_cast (show 2 ≤ C by omega)
    dsimp [t]
    linarith
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have he : (bchProductCoefficientBase s : ℝ) ≤ Real.exp (bchProductCoefficientBase s) := by
    have h := Real.add_one_le_exp (bchProductCoefficientBase s)
    linarith
  unfold bchProductCoefficientHeight
  rw [Nat.cast_pow]
  calc
    _ ≤ (Real.exp (bchProductCoefficientBase s)) ^ ((s + 2) * (n + 2)) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) he _
    _ = Real.exp ((((s + 2) * (n + 2) : ℕ) : ℝ) * bchProductCoefficientBase s) :=
      (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (t * t * t) := by
      apply Real.exp_le_exp.mpr
      push_cast
      exact mul_le_mul (mul_le_mul hs' hn' (by positivity) ht) hbase (by positivity) (by positivity)
    _ = _ := by congr 1; dsimp [t]; ring

theorem exists_bchProductCoordinatePolynomial_exp_budget (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {X ι : Type*} [Fintype X] [Fintype ι]
      (c : ι → ι → ι → ℚ) (H : ℕ) (p : ℝ) (xs : List X),
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (Fintype.card X : ℝ) ≤ p →
      (xs.length : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (c i j k) H) →
      ∀ k m, (((bchProductCoordinatePolynomial c s xs k).coeff m).num.natAbs : ℝ) ≤
          Real.exp ((p + C) ^ C) ∧
        (((bchProductCoordinatePolynomial c s xs k).coeff m).den : ℝ) ≤ Real.exp ((p + C) ^ C) := by
  let C := bchProductCoefficientBase s + 5 * s + 10
  have hC : 2 ≤ C := by dsimp [C]; omega
  refine ⟨C, hC, ?_⟩
  intro X ι _ _ c H p xs hp hd hX hn hH hc k m
  let t : ℝ := p + C
  have ht : 2 ≤ t := by
    have h : (2 : ℝ) ≤ C := by exact_mod_cast hC
    dsimp [t]
    linarith
  have hshift : p + 2 ≤ t := by
    have h : (2 : ℝ) ≤ C := by exact_mod_cast hC
    dsimp [t]
    linarith
  have hs : (s : ℝ) + 1 ≤ t := by
    have h : (s : ℝ) + 1 ≤ C := by exact_mod_cast (show s + 1 ≤ C by dsimp [C]; omega)
    dsimp [t]
    linarith
  have hword : (bchProductCoefficientHeight s xs.length : ℝ) ≤ Real.exp (t ^ (3 * s + 3)) := by
    apply (bchProductCoefficientHeight_le_exp s xs.length C hp hn
      (by dsimp [C]; omega) (by dsimp [C]; omega)).trans
    exact Real.exp_le_exp.mpr (pow_le_pow_right₀ (by linarith) (by omega))
  have hsbound : ((s + 1 : ℕ) : ℝ) ≤ Real.exp (t ^ (3 * s + 3)) := by
    have h1 : t ≤ t ^ (3 * s + 3) := by
      simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ t)
        (show 1 ≤ 3 * s + 3 by omega)
    have h2 := Real.add_one_le_exp (t ^ (3 * s + 3))
    push_cast
    linarith
  have hlie : (lieCoordinateHeight (Fintype.card ι) H s : ℝ) ≤ Real.exp (t ^ (3 * s + 3)) := by
    apply (lieCoordinateHeight_le_exp (Fintype.card ι) H s hp hd hH).trans
    apply Real.exp_le_exp.mpr
    exact (pow_le_pow_left₀ (by linarith) hshift _).trans
      (pow_le_pow_right₀ (by linarith) (by omega))
  have hproduct : ((bchProductCoefficientHeight s xs.length * (s + 1) *
        lieCoordinateHeight (Fintype.card ι) H s : ℕ) : ℝ) ≤ Real.exp (t ^ (3 * s + 5)) := by
    rw [Nat.cast_mul, Nat.cast_mul]
    calc
      _ ≤ Real.exp (t ^ (3 * s + 3)) * Real.exp (t ^ (3 * s + 3)) * Real.exp (t ^ (3 * s + 3)) :=
        mul_le_mul (mul_le_mul hword hsbound (by positivity) (by positivity)) hlie
          (by positivity) (by positivity)
      _ = Real.exp (3 * t ^ (3 * s + 3)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        rw [show 3 * s + 5 = (3 * s + 3) + 2 by omega, pow_add t (3 * s + 3) 2]
        have hsq : 3 ≤ t ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ t ^ (3 * s + 3))]
  have hcard : ((bchProductBracketSupport s xs).card : ℝ) ≤ t ^ (s + 1) := by
    have h := (Nat.cast_le (α := ℝ)).mpr (bchProductBracketSupport_card_le s xs)
    push_cast at h
    apply h.trans
    calc
      ((s : ℝ) + 1) * ((Fintype.card X : ℝ) + 1) ^ s ≤ t * t ^ s :=
        mul_le_mul hs (pow_le_pow_left₀ (by positivity) (by linarith) _)
          (by positivity) (by positivity)
      _ = _ := (pow_succ' t s).symm
  have hsum := rational_sum_cost_le_exp (bchProductBracketSupport s xs).card
    (bchProductCoefficientHeight s xs.length * (s + 1) * lieCoordinateHeight (Fintype.card ι) H s)
    (p := t - 2) (by linarith) (3 * s + 5) (s + 1)
    (by simpa only [sub_add_cancel] using hproduct) (by simpa only [sub_add_cancel] using hcard)
  have hfinal : (((bchProductBracketSupport s xs).card + 1) *
      (bchProductCoefficientHeight s xs.length * (s + 1) * lieCoordinateHeight (Fintype.card ι) H s) ^
        (bchProductBracketSupport s xs).card : ℕ) ≤ Real.exp (t ^ C) := by
    apply hsum.trans
    apply Real.exp_le_exp.mpr
    rw [sub_add_cancel]
    exact pow_le_pow_right₀ (by linarith) (by dsimp [C]; omega)
  have hheight := bchProductCoordinatePolynomial_height c hc s xs k m
  exact ⟨(Nat.cast_le.mpr hheight.1).trans hfinal, (Nat.cast_le.mpr hheight.2).trans hfinal⟩

theorem exists_bch_product_coordinate_polynomials_exp_height (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {X ι R L : Type*} [Fintype X] [Fintype ι]
      [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L]
      [IsScalarTower ℚ R L] (e : Module.Basis ι R L) (c : ι → ι → ι → ℚ)
      (H : ℕ) (p : ℝ) (xs : List X),
      (∀ i j k, algebraMap ℚ R (c i j k) = e.repr ⁅e i, e j⁆ k) →
      LieModule.lowerCentralSeries ℚ L L s = ⊥ →
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (Fintype.card X : ℝ) ≤ p →
      (xs.length : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (c i j k) H) →
      ∃ P : ι → MvPolynomial (X × ι) ℚ,
        (∀ (f : X → L) k,
          MvPolynomial.aeval (fun xi : X × ι => e.repr (f xi.1) xi.2) (P k) =
            e.repr (lieBCHList s f xs) k) ∧
        (∀ k, (P k).totalDegree ≤ s) ∧
        (∀ k, (P k).support.card ≤ (s + 1) * (Fintype.card X * Fintype.card ι + 1) ^ s) ∧
        ∀ k m, (((P k).coeff m).num.natAbs : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
          (((P k).coeff m).den : ℝ) ≤ Real.exp ((p + C) ^ C) := by
  obtain ⟨C, hC, hbudget⟩ := exists_bchProductCoordinatePolynomial_exp_budget s
  refine ⟨C, hC, ?_⟩
  intro X ι R L _ _ _ _ _ _ _ _ e c H p xs hstructure hnil hp hd hX hn hH hc
  refine ⟨bchProductCoordinatePolynomial c s xs, ?_,
    bchProductCoordinatePolynomial_totalDegree c s xs,
    bchProductCoordinatePolynomial_support_card c s xs, hbudget c H p xs hp hd hX hn hH hc⟩
  intro f k
  exact bchProductCoordinatePolynomial_eval_over e c hstructure s hnil f xs k

end Erdos3

end

section

namespace Erdos3

open Module MvPolynomial

theorem exists_bch_product_box_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {X ι L : Type*} [Fintype X] [Fintype ι]
      [LieRing L] [LieAlgebra ℝ L] [LieAlgebra ℚ L] [IsScalarTower ℚ ℝ L]
      (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ) (H : ℕ) (p : ℝ)
      (xs : List X) (f : X → L) (B : ℝ),
      (∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k) →
      LieModule.lowerCentralSeries ℚ L L s = ⊥ →
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (Fintype.card X : ℝ) ≤ p →
      (xs.length : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (c i j k) H) →
      1 ≤ B → (∀ x i, |e.repr (f x) i| ≤ B) →
      ∀ i, |e.repr (lieBCHList s f xs) i| ≤
        ((s + 1) * (Fintype.card X * Fintype.card ι + 1) ^ s : ℕ) *
          Real.exp ((p + C) ^ C) * B ^ s := by
  obtain ⟨C, hC, hpoly⟩ := exists_bch_product_coordinate_polynomials_exp_height s
  refine ⟨C, hC, ?_⟩
  intro X ι L _ _ _ _ _ _ e c H p xs f B hstructure hnil hp hd hX hn hH hc hB hf i
  obtain ⟨P, heval, hdegree, hcard, hheight⟩ :=
    hpoly e c H p xs hstructure hnil hp hd hX hn hH hc
  rw [← heval f i]
  have hbound := abs_aeval_le_box_bound (P i)
    (fun xi : X × ι => e.repr (f xi.1) xi.2)
    (Real.exp_nonneg _) hB
    (fun m => (rational_abs_real_le_numerator _).trans (hheight i m).1)
    (fun xi => hf xi.1 xi.2) (hdegree i)
  apply hbound.trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcard i)) (Real.exp_nonneg _))
    (pow_nonneg (by linarith) _)

end Erdos3

end

section

namespace Erdos3

open Module

theorem bch_box_expression_le_exp (s a C n d : ℕ) (hC : 2 ≤ C) {p : ℝ}
    (hp : 0 ≤ p) (hn : n ≤ s) (hd : (d : ℝ) ≤ p) :
    (((s + 1) * (n * d + 1) ^ s : ℕ) : ℝ) *
      Real.exp ((p + s + C) ^ C) * (Real.exp ((p + 2) ^ a)) ^ s ≤
        Real.exp ((p + (C + 3 * s + a + 10)) ^ (C + 3 * s + a + 10)) := by
  let D := C + 3 * s + a + 10
  let t := p + D
  have hD : 3 ≤ D := by dsimp [D]; omega
  have hD' : (3 : ℝ) ≤ D := by exact_mod_cast hD
  have ht : 3 ≤ t := by dsimp [t]; linarith
  have hs : (s : ℝ) + 1 ≤ t := by
    have h : s + 1 ≤ D := by dsimp [D]; omega
    have h' := (Nat.cast_le (α := ℝ)).mpr h
    dsimp [t]
    push_cast at h'
    linarith
  have hp2 : p + 2 ≤ t := by dsimp [t]; linarith
  have hn' : (n : ℝ) ≤ t := (Nat.cast_le.mpr hn).trans (by linarith)
  have hd' : (d : ℝ) ≤ t := hd.trans (by linarith)
  have hbase : ((n * d + 1 : ℕ) : ℝ) ≤ t ^ 3 := by
    have hnd := mul_le_mul hn' hd' (Nat.cast_nonneg d) (by linarith : 0 ≤ t)
    push_cast
    nlinarith [sq_nonneg (t - 1)]
  have hcount : (((s + 1) * (n * d + 1) ^ s : ℕ) : ℝ) ≤ t ^ (3 * s + 1) := by
    push_cast at hbase
    push_cast
    calc
      _ ≤ t * (t ^ 3) ^ s :=
        mul_le_mul hs (pow_le_pow_left₀ (by positivity) hbase s) (by positivity) (by linarith)
      _ = t ^ (3 * s + 1) := by rw [← pow_mul, pow_succ']
  have hcount' : (((s + 1) * (n * d + 1) ^ s : ℕ) : ℝ) ≤ Real.exp (t ^ (D - 1)) := by
    have he : 3 * s + 1 ≤ D - 1 := by dsimp [D]; omega
    apply hcount.trans
    apply (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ t) he).trans
    linarith [Real.add_one_le_exp (t ^ (D - 1))]
  have hshift : p + s + C ≤ t := by
    have h : s + C ≤ D := by dsimp [D]; omega
    have h' := (Nat.cast_le (α := ℝ)).mpr h
    dsimp [t]
    push_cast at h'
    linarith
  have hcoef : Real.exp ((p + s + C) ^ C) ≤ Real.exp (t ^ (D - 1)) := by
    apply Real.exp_le_exp.mpr
    apply (pow_le_pow_left₀ (by positivity) hshift C).trans
    exact pow_le_pow_right₀ (by linarith) (by dsimp [D]; omega)
  have hinput : (Real.exp ((p + 2) ^ a)) ^ s ≤ Real.exp (t ^ (D - 1)) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ t * t ^ a :=
        mul_le_mul (by linarith : (s : ℝ) ≤ t)
          (pow_le_pow_left₀ (by linarith) hp2 a) (by positivity) (by linarith)
      _ = t ^ (a + 1) := (pow_succ' _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by dsimp [D]; omega)
  calc
    _ ≤ Real.exp (t ^ (D - 1)) * Real.exp (t ^ (D - 1)) * Real.exp (t ^ (D - 1)) :=
      mul_le_mul (mul_le_mul hcount' hcoef (by positivity) (by positivity)) hinput
        (by positivity) (by positivity)
    _ = Real.exp (3 * t ^ (D - 1)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (t ^ D) := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ t * t ^ (D - 1) := mul_le_mul_of_nonneg_right ht (by positivity)
        _ = t ^ D := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ D)]
    _ = _ := by simp [t, D]

theorem exists_bch_group_product_exp_bound (s a : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {ι L : Type*} [Fintype ι]
      [LieRing L] [LieAlgebra ℝ L] [LieAlgebra ℚ L] [IsScalarTower ℚ ℝ L]
      (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ) (H : ℕ) (p : ℝ)
      (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (rs : List (NilpotentLieBCHGroup L s hnil)),
      (∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k) →
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → rs.length ≤ s →
      (H : ℝ) ≤ Real.exp p → (∀ i j k, RationalHeightLE (c i j k) H) →
      (∀ r ∈ rs, ∀ i, |e.repr r.coord i| ≤ Real.exp ((p + 2) ^ a)) →
      ∀ i, |e.repr rs.prod.coord i| ≤ Real.exp ((p + D) ^ D) := by
  obtain ⟨C, hC, hbox⟩ := exists_bch_product_box_bound s
  refine ⟨C + 3 * s + a + 10, by omega, ?_⟩
  intro ι L _ _ _ _ _ e c H p hnil rs hstructure hp hd hn hH hc hrs i
  let f : Fin rs.length → L := fun j => (rs.get j).coord
  let xs := List.finRange rs.length
  have hlen : (xs.length : ℝ) ≤ p + s := by
    have hn' : (rs.length : ℝ) ≤ s := by exact_mod_cast hn
    simpa only [xs, List.length_finRange] using hn'.trans (by linarith)
  have hlabels : (Fintype.card (Fin rs.length) : ℝ) ≤ p + s := by
    simpa only [Fintype.card_fin, xs, List.length_finRange] using hlen
  have hbound := hbox e c H (p + s) xs f (Real.exp ((p + 2) ^ a)) hstructure hnil
    (by positivity) (hd.trans (by linarith [Nat.cast_nonneg (α := ℝ) s])) hlabels hlen
    (hH.trans (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) s]))) hc
    (Real.one_le_exp (by positivity))
    (fun j k => hrs (rs.get j) (List.get_mem _ _) k) i
  have hmap : (xs.map (fun j => (⟨f j⟩ : NilpotentLieBCHGroup L s hnil))) = rs := by
    change (List.finRange rs.length).map rs.get = rs
    exact List.map_get_finRange rs
  have hcoord := lieBCHList_group_prod s hnil f xs
  rw [hmap] at hcoord
  rw [← hcoord, Fintype.card_fin] at hbound
  exact hbound.trans (by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      bch_box_expression_le_exp s a C rs.length (Fintype.card ι) hC hp hn hd)

end Erdos3

end

section

namespace Erdos3

open Module

theorem bch_bounded_product_box_expression_le_exp (s a C n k d : ℕ)
    (hC : 2 ≤ C) (hn : n ≤ k) {p : ℝ} (hp : 0 ≤ p) (hd : (d : ℝ) ≤ p) :
    (((s + 1) * (n * d + 1) ^ s : ℕ) : ℝ) * Real.exp ((p + k + C) ^ C) *
      (Real.exp ((p + 2) ^ a)) ^ s ≤
      Real.exp ((p + (C + 3 * (s + k) + a + 10)) ^ (C + 3 * (s + k) + a + 10)) := by
  have hcount : (s + 1) * (n * d + 1) ^ s ≤ (s + k + 1) * (n * d + 1) ^ (s + k) :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
  have hcoef : Real.exp ((p + k + C) ^ C) ≤ Real.exp ((p + (s + k) + C) ^ C) := by
    apply Real.exp_le_exp.mpr
    apply pow_le_pow_left₀ (by positivity)
    linarith [Nat.cast_nonneg (α := ℝ) s]
  have hinput : (Real.exp ((p + 2) ^ a)) ^ s ≤ (Real.exp ((p + 2) ^ a)) ^ (s + k) :=
    pow_le_pow_right₀ (Real.one_le_exp (by positivity)) (by omega)
  apply le_trans (mul_le_mul (mul_le_mul (Nat.cast_le.mpr hcount) hcoef
    (by positivity) (by positivity)) hinput (by positivity) (by positivity))
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
    bch_box_expression_le_exp (s + k) a C n d hC hp (by omega) hd

theorem exists_bch_fixed_product_exp_bound (s a k : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {ι L : Type*} [Fintype ι]
      [LieRing L] [LieAlgebra ℝ L] [LieAlgebra ℚ L] [IsScalarTower ℚ ℝ L]
      (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ) (H : ℕ) (p : ℝ)
      (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (rs : List (NilpotentLieBCHGroup L s hnil)),
      (∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k) →
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → rs.length ≤ k →
      (H : ℝ) ≤ Real.exp p → (∀ i j k, RationalHeightLE (c i j k) H) →
      (∀ r ∈ rs, ∀ i, |e.repr r.coord i| ≤ Real.exp ((p + 2) ^ a)) →
      ∀ i, |e.repr rs.prod.coord i| ≤ Real.exp ((p + D) ^ D) := by
  obtain ⟨C, hC, hbox⟩ := exists_bch_product_box_bound s
  refine ⟨C + 3 * (s + k) + a + 10, by omega, ?_⟩
  intro ι L _ _ _ _ _ e c H p hnil rs hstructure hp hd hn hH hc hrs i
  let f : Fin rs.length → L := fun j => (rs.get j).coord
  let xs := List.finRange rs.length
  have hlen : (xs.length : ℝ) ≤ p + k := by
    have hn' : (rs.length : ℝ) ≤ k := by exact_mod_cast hn
    simpa only [xs, List.length_finRange] using hn'.trans (by linarith)
  have hlabels : (Fintype.card (Fin rs.length) : ℝ) ≤ p + k := by
    simpa only [Fintype.card_fin, xs, List.length_finRange] using hlen
  have hbound := hbox e c H (p + k) xs f (Real.exp ((p + 2) ^ a)) hstructure hnil
    (by positivity) (hd.trans (by linarith [Nat.cast_nonneg (α := ℝ) k])) hlabels hlen
    (hH.trans (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k]))) hc
    (Real.one_le_exp (by positivity)) (fun j z => hrs (rs.get j) (List.get_mem _ _) z) i
  have hmap : xs.map (fun j => (⟨f j⟩ : NilpotentLieBCHGroup L s hnil)) = rs := by
    change (List.finRange rs.length).map rs.get = rs
    exact List.map_get_finRange rs
  have hcoord := lieBCHList_group_prod s hnil f xs
  rw [hmap] at hcoord
  rw [← hcoord, Fintype.card_fin] at hbound
  exact hbound.trans (by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      bch_bounded_product_box_expression_le_exp s a C rs.length k (Fintype.card ι) hC hn hp hd)

end Erdos3

end

section

namespace Erdos3

open Module

theorem bch_triple_box_expression_le_exp (s a C d : ℕ) (hC : 2 ≤ C) {p : ℝ}
    (hp : 0 ≤ p) (hd : (d : ℝ) ≤ p) :
    (((s + 1) * (3 * d + 1) ^ s : ℕ) : ℝ) * Real.exp ((p + 3 + C) ^ C) *
      (Real.exp ((p + 2) ^ a)) ^ s ≤
      Real.exp ((p + (C + 3 * (s + 3) + a + 10)) ^ (C + 3 * (s + 3) + a + 10)) := by
  have hcount : (s + 1) * (3 * d + 1) ^ s ≤ (s + 3 + 1) * (3 * d + 1) ^ (s + 3) :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
  have hcoef : Real.exp ((p + 3 + C) ^ C) ≤ Real.exp ((p + (s + 3) + C) ^ C) := by
    apply Real.exp_le_exp.mpr
    apply pow_le_pow_left₀ (by positivity)
    linarith [Nat.cast_nonneg (α := ℝ) s]
  have hinput : (Real.exp ((p + 2) ^ a)) ^ s ≤ (Real.exp ((p + 2) ^ a)) ^ (s + 3) :=
    pow_le_pow_right₀ (Real.one_le_exp (by positivity)) (by omega)
  apply le_trans (mul_le_mul (mul_le_mul (Nat.cast_le.mpr hcount) hcoef
    (by positivity) (by positivity)) hinput (by positivity) (by positivity))
  simpa only [Nat.cast_add, Nat.cast_ofNat] using
    bch_box_expression_le_exp (s + 3) a C 3 d hC hp (by omega) hd

theorem exists_bch_triple_product_exp_bound (s a : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {ι L : Type*} [Fintype ι]
      [LieRing L] [LieAlgebra ℝ L] [LieAlgebra ℚ L] [IsScalarTower ℚ ℝ L]
      (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ) (H : ℕ) (p : ℝ)
      (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (u v w : NilpotentLieBCHGroup L s hnil),
      (∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k) →
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (c i j k) H) →
      (∀ i, |e.repr u.coord i| ≤ Real.exp ((p + 2) ^ a)) →
      (∀ i, |e.repr v.coord i| ≤ Real.exp ((p + 2) ^ a)) →
      (∀ i, |e.repr w.coord i| ≤ Real.exp ((p + 2) ^ a)) →
      ∀ i, |e.repr (u * v * w).coord i| ≤ Real.exp ((p + D) ^ D) := by
  obtain ⟨C, hC, hbox⟩ := exists_bch_product_box_bound s
  refine ⟨C + 3 * (s + 3) + a + 10, by omega, ?_⟩
  intro ι L _ _ _ _ _ e c H p hnil u v w hstructure hp hd hH hc hu hv hw i
  let f : Fin 3 → L := ![u.coord, v.coord, w.coord]
  let xs : List (Fin 3) := [0, 1, 2]
  have hcoords (j : Fin 3) (k : ι) : |e.repr (f j) k| ≤ Real.exp ((p + 2) ^ a) := by
    fin_cases j
    · exact hu k
    · exact hv k
    · exact hw k
  have hbound := hbox e c H (p + 3) xs f (Real.exp ((p + 2) ^ a)) hstructure hnil
    (by linarith) (hd.trans (by linarith))
    (by norm_num only [Fintype.card_fin, Nat.cast_ofNat]; linarith)
    (by simp only [xs, List.length_cons, List.length_nil]; norm_num; linarith)
    (hH.trans (Real.exp_le_exp.mpr (by linarith))) hc
    (Real.one_le_exp (by positivity)) hcoords i
  have heq : lieBCHList s f xs = (u * v * w).coord := by
    simpa [xs, f, mul_assoc] using
      (lieBCHList_group_prod s hnil f xs).symm
  rw [heq, Fintype.card_fin] at hbound
  exact hbound.trans (by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      bch_triple_box_expression_le_exp s a C (Fintype.card ι) hC hp hd)

end Erdos3

end

section

namespace Erdos3

open Module
open scoped NNReal

theorem coordinateLipschitzBound_power_budget (d D : ℕ) (hD : 2 ≤ D) (B : ℝ≥0)
    {p : ℝ} (hp : 0 ≤ p) (hd : (d : ℝ) ≤ p) (hB : (B : ℝ) ≤ Real.exp ((p + D) ^ D)) :
    (coordinateLipschitzBound d d B : ℝ) ≤
      Real.exp ((p + ((D + 2) * 2 : ℕ)) ^ ((D + 2) * 2)) := by
  have hD' : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hq : 0 ≤ (p + D) ^ D := by positivity
  have hpq : p ≤ (p + D) ^ D := by
    calc
      p ≤ p + D := by linarith
      _ ≤ (p + D) ^ D := by
        simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ p + D)
          (by omega : 1 ≤ D)
  apply (coordinateLipschitzBound_le_exp d d B hq (hd.trans hpq) (hd.trans hpq) hB).trans
  apply Real.exp_le_exp.mpr
  have hshift := shifted_power_budget_le (p := p + D - 2) (by linarith) D 2
  rw [show p + D - 2 + 2 = p + D by ring] at hshift
  apply hshift.trans
  apply pow_le_pow_left₀ (by positivity)
  have hDE : D ≤ (D + 2) * 2 := by omega
  exact add_le_add le_rfl (Nat.cast_le.mpr hDE)

theorem exists_bch_conjugation_basis_exp_bound (s r : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {ι L : Type*} [Fintype ι]
      [LieRing L] [LieAlgebra ℝ L] [LieAlgebra ℚ L] [IsScalarTower ℚ ℝ L]
      (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ) (H : ℕ) (p : ℝ)
      (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (a : NilpotentLieBCHGroup L s hnil),
      (∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k) →
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (c i j k) H) →
      (∀ i, |e.repr a.coord i| ≤ Real.exp ((p + 2) ^ r)) →
      ∀ i k, |e.repr (a * (⟨e i⟩ : NilpotentLieBCHGroup L s hnil) * a⁻¹).coord k| ≤
        Real.exp ((p + D) ^ D) := by
  classical
  obtain ⟨D, hD, hprod⟩ := exists_bch_triple_product_exp_bound s r
  refine ⟨D, hD, ?_⟩
  intro ι L _ _ _ _ _ e c H p hnil a hstructure hp hd hH hc ha i k
  apply hprod e c H p hnil a ⟨e i⟩ a⁻¹ hstructure hp hd hH hc ha
  · intro j
    change |e.repr (e i) j| ≤ _
    rw [Basis.repr_self_apply]
    split_ifs
    · simpa only [abs_one] using Real.one_le_exp (by positivity : 0 ≤ (p + 2) ^ r)
    · simpa only [abs_zero] using Real.exp_nonneg ((p + 2) ^ r)
  · intro j
    change |e.repr (-a.coord) j| ≤ _
    simpa only [map_neg, Finsupp.neg_apply, abs_neg] using ha j

namespace NilpotentLieBCHGroup

theorem exists_uniform_left_lipschitz_exp_bound (s r : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {ι L : Type*} [Fintype ι]
      [LieRing L] [LieAlgebra ℝ L] [LieAlgebra ℚ L] [IsScalarTower ℚ ℝ L]
      [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
      (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ) (H : ℕ) (p : ℝ)
      (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥),
      (∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k) →
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (c i j k) H) →
      letI := rightMetricSpace (hnil := hnil) e
      ∃ C : ℝ≥0, 0 < C ∧ (C : ℝ) ≤ Real.exp ((p + D) ^ D) ∧
        ∀ a : NilpotentLieBCHGroup L s hnil,
          (∀ i, |e.repr a.coord i| ≤ Real.exp ((p + 2) ^ r)) →
          LipschitzWith C (fun x => a * x) := by
  obtain ⟨D, hD, hbound⟩ := exists_bch_conjugation_basis_exp_bound s r
  refine ⟨(D + 2) * 2, by omega, ?_⟩
  intro ι L _ _ _ _ _ _ _ _ _ e c H p hnil hstructure hp hd hH hc
  let := rightMetricSpace (hnil := hnil) e
  let B : ℝ≥0 := ⟨Real.exp ((p + D) ^ D), Real.exp_nonneg _⟩
  refine ⟨coordinateLipschitzBound (Fintype.card ι) (Fintype.card ι) B,
    coordinateLipschitzBound_pos _ _ _,
    coordinateLipschitzBound_power_budget _ D hD B hp hd le_rfl, ?_⟩
  intro a ha
  exact lipschitz_mul_left_of_basis_bound e a B (hbound e c H p hnil a hstructure hp hd hH hc ha)

end NilpotentLieBCHGroup

end Erdos3

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped NNReal

section Quotient

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

variable (e : Basis ι ℝ L) (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
  (hΓ : IsClosed (Γ : Set (NilpotentLieBCHGroup L s hnil)))

theorem quotientMetricSpace_lipschitz_left (a : NilpotentLieBCHGroup L s hnil) {C : ℝ≥0}
    (hLip : letI := rightMetricSpace (hnil := hnil) e; LipschitzWith C (fun x => a * x)) :
    letI := quotientMetricSpace e Γ hΓ
    LipschitzWith C (fun x : _ ⧸ Γ => a • x) := by
  let : FiniteDimensional ℝ L := e.finiteDimensional_of_finite
  let := rightMetricSpace (hnil := hnil) e
  let := rightMetricSpace_isIsometricSMul (hnil := hnil) e
  exact lipschitz_quotient_left_smul Γ hΓ a hLip

theorem quotientMetricSpace_lipschitz_orbit (x : NilpotentLieBCHGroup L s hnil ⧸ Γ) :
    letI := rightMetricSpace (hnil := hnil) e
    letI := quotientMetricSpace e Γ hΓ
    LipschitzWith 1 (fun a : NilpotentLieBCHGroup L s hnil => a • x) := by
  let : FiniteDimensional ℝ L := e.finiteDimensional_of_finite
  let := rightMetricSpace (hnil := hnil) e
  let := rightMetricSpace_isIsometricSMul (hnil := hnil) e
  exact lipschitz_quotient_orbit Γ hΓ x

theorem quotientMetricSpace_dist_action_le (a b : NilpotentLieBCHGroup L s hnil) {C : ℝ≥0}
    (hLip : letI := rightMetricSpace (hnil := hnil) e; LipschitzWith C (fun x => a * x))
    (x y : NilpotentLieBCHGroup L s hnil ⧸ Γ) :
    letI := rightMetricSpace (hnil := hnil) e
    letI := quotientMetricSpace e Γ hΓ
    dist (a • x) (b • y) ≤ C * dist x y + dist a b := by
  let := rightMetricSpace (hnil := hnil) e
  let := quotientMetricSpace e Γ hΓ
  apply (dist_triangle (a • x) (a • y) (b • y)).trans
  apply add_le_add ((quotientMetricSpace_lipschitz_left e Γ hΓ a hLip).dist_le_mul x y)
  simpa only [NNReal.coe_one, one_mul] using (quotientMetricSpace_lipschitz_orbit e Γ hΓ y).dist_le_mul a b

end Quotient

theorem exists_uniform_quotient_left_lipschitz_exp_bound (s r : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {ι L : Type*} [Fintype ι]
      [LieRing L] [LieAlgebra ℝ L] [LieAlgebra ℚ L] [IsScalarTower ℚ ℝ L]
      [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
      (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ) (H : ℕ) (p : ℝ)
      (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥),
      (∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k) →
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (c i j k) H) →
      ∃ C : ℝ≥0, 0 < C ∧ (C : ℝ) ≤ Real.exp ((p + D) ^ D) ∧
        ∀ (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
          (hΓ : IsClosed (Γ : Set (NilpotentLieBCHGroup L s hnil)))
          (a : NilpotentLieBCHGroup L s hnil),
          (∀ i, |e.repr a.coord i| ≤ Real.exp ((p + 2) ^ r)) →
          letI := quotientMetricSpace e Γ hΓ
          LipschitzWith C (fun x : _ ⧸ Γ => a • x) := by
  obtain ⟨D, hD, hbound⟩ := exists_uniform_left_lipschitz_exp_bound s r
  refine ⟨D, hD, ?_⟩
  intro ι L _ _ _ _ _ _ _ _ _ e c H p hnil hstructure hp hd hH hc
  obtain ⟨C, hC, hCp, hLip⟩ := hbound e c H p hnil hstructure hp hd hH hc
  refine ⟨C, hC, hCp, ?_⟩
  intro Γ hΓ a ha
  exact quotientMetricSpace_lipschitz_left e Γ hΓ a (hLip a ha)

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped NNReal

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s H : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem quotient_coordinate_chart_metric_bounds
    (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
    (hΓ : IsClosed (Γ : Set (NilpotentLieBCHGroup L s hnil))) (l : ℕ) (hl : 0 < l)
    (hgrid : ∀ γ ∈ Γ, e.equivFun γ.coord ∈ realDenominatorGrid l) :
    letI := rightMetricSpace (hnil := hnil) e
    ∀ C : ℝ≥0, 0 < C → ∀ z : NilpotentLieBCHGroup L s hnil,
      LipschitzWith C (fun x => z * x) → LipschitzWith C (fun x => z⁻¹ * x) →
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        4 * (C : ℝ) ^ 2 * (Fintype.card ι + 1) * r ≤ bchLatticeSeparationRadius s (Fintype.card ι) H l →
        letI := quotientMetricSpace e Γ hΓ
        ∀ v w : ι → ℝ, (∀ i, |v i| ≤ r) → (∀ i, |w i| ≤ r) →
          let q := fun u => (QuotientGroup.mk (z * (basisHomeomorph e).symm u) : _ ⧸ Γ)
          dist (q v) (q w) ≤ (C : ℝ) * (bchBoxMetricConstant s (Fintype.card ι) H 1 : ℝ) * dist v w ∧
          dist v w ≤ (bchInverseBoxConstant s (Fintype.card ι) H 1 : ℝ) * C * dist (q v) (q w) := by
  let := rightMetricSpace (hnil := hnil) e
  intro C hC z hleft hleftInv r hr hr1 hsmall
  let := quotientMetricSpace e Γ hΓ
  intro v w hv hw
  have hC' : (0 : ℝ) < C := hC
  have hR : (C : ℝ) * (Fintype.card ι + 1) * r ≤
      bchLatticeSeparationRadius s (Fintype.card ι) H l / (4 * C) := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * C)).mpr
    calc
      ((C : ℝ) * (Fintype.card ι + 1) * r) * (4 * C) =
          4 * (C : ℝ) ^ 2 * (Fintype.card ι + 1) * r := by ring
      _ ≤ _ := hsmall
  have hball (u : ι → ℝ) (hu : ∀ i, |u i| ≤ r) :
      dist (z * (basisHomeomorph e).symm u) z ≤
        bchLatticeSeparationRadius s (Fintype.card ι) H l / (4 * C) := by
    have hlog : dist ((basisHomeomorph (hnil := hnil) e).symm u) 1 ≤ (Fintype.card ι + 1) * r := by
      calc
        _ = dist 1 ((basisHomeomorph (hnil := hnil) e).symm u) := dist_comm _ _
        _ ≤ coordinateL2Norm (basisHomeomorph e ((basisHomeomorph (hnil := hnil) e).symm u)) :=
          dist_one_le_coordinateL2Norm e _
        _ = coordinateL2Norm u := by rw [Homeomorph.apply_symm_apply]
        _ ≤ _ := coordinateL2Norm_le_card_bound u hr hu
    have htrans := hleft.dist_le_mul ((basisHomeomorph (hnil := hnil) e).symm u) 1
    rw [mul_one] at htrans
    calc
      _ ≤ (C : ℝ) * dist ((basisHomeomorph (hnil := hnil) e).symm u) 1 := htrans
      _ ≤ (C : ℝ) * ((Fintype.card ι + 1) * r) := mul_le_mul_of_nonneg_left hlog C.coe_nonneg
      _ = (C : ℝ) * (Fintype.card ι + 1) * r := by ring
      _ ≤ _ := hR
  have hq := quotient_dist_eq_on_ball_of_lattice_grid e c hstructure hc Γ hΓ l hl hgrid C hC z
    hleftInv (hball v hv) (hball w hw)
  have hv1 (i) : |v i| ≤ (1 : ℝ) := (hv i).trans hr1
  have hw1 (i) : |w i| ≤ (1 : ℝ) := (hw i).trans hr1
  have hforward := (lipschitzOn_basisHomeomorph_symm_box (hnil := hnil) e c hstructure hc 1 le_rfl).dist_le_mul v hv1 w hw1
  have hinverse := dist_coordinates_le_bchInverseBoxConstant e c hstructure hc 1 le_rfl
    ((basisHomeomorph (hnil := hnil) e).symm v) ((basisHomeomorph (hnil := hnil) e).symm w)
    (fun i => by
      change |basisHomeomorph (hnil := hnil) e ((basisHomeomorph (hnil := hnil) e).symm v) i| ≤ _
      simpa only [Homeomorph.apply_symm_apply, NNReal.coe_one] using hv1 i)
    (fun i => by
      change |basisHomeomorph (hnil := hnil) e ((basisHomeomorph (hnil := hnil) e).symm w) i| ≤ _
      simpa only [Homeomorph.apply_symm_apply, NNReal.coe_one] using hw1 i)
  rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply] at hinverse
  dsimp only
  rw [hq]
  constructor
  · apply (hleft.dist_le_mul _ _).trans
    exact (mul_le_mul_of_nonneg_left hforward C.coe_nonneg).trans_eq (by ring)
  · have hback : dist ((basisHomeomorph (hnil := hnil) e).symm v) ((basisHomeomorph (hnil := hnil) e).symm w) ≤
        (C : ℝ) * dist (z * (basisHomeomorph e).symm v) (z * (basisHomeomorph e).symm w) := by
      have hb := hleftInv.dist_le_mul
        (z * (basisHomeomorph e).symm v) (z * (basisHomeomorph e).symm w)
      rw [inv_mul_cancel_left, inv_mul_cancel_left] at hb
      exact hb
    exact hinverse.trans ((mul_le_mul_of_nonneg_left hback (bchInverseBoxConstant _ _ _ _).coe_nonneg).trans_eq (by ring))

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped NNReal

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

variable (e : Basis ι ℝ L) (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
  (hΓ : IsClosed (Γ : Set (NilpotentLieBCHGroup L s hnil)))

omit [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L] in
theorem centralBCHFlow_period (v : L) (hv : ∀ w : L, ⁅v, w⁆ = 0)
    (hperiod : (⟨v⟩ : NilpotentLieBCHGroup L s hnil) ∈ Γ) (x : NilpotentLieBCHGroup L s hnil ⧸ Γ) :
    realBCHLine (hnil := hnil) v 1 • x = x := by
  apply central_smul_eq_self_of_mem Γ
  · simpa only [realBCHLine_one] using hperiod
  · exact realBCHLine_commute v hv 1

theorem centralBCHFlow_isometry (v : L) (hv : ∀ w : L, ⁅v, w⁆ = 0) (r : ℝ) :
    letI := quotientMetricSpace e Γ hΓ
    Isometry (fun x : NilpotentLieBCHGroup L s hnil ⧸ Γ => realBCHLine (hnil := hnil) v r • x) := by
  let : FiniteDimensional ℝ L := e.finiteDimensional_of_finite
  let := rightMetricSpace (hnil := hnil) e
  let := rightMetricSpace_isIsometricSMul (hnil := hnil) e
  exact isometry_quotient_central_smul Γ hΓ (realBCHLine (hnil := hnil) v r) (realBCHLine_commute v hv r)

theorem centralBCHFlow_displacement (v : L) (r : ℝ) (x : NilpotentLieBCHGroup L s hnil ⧸ Γ) :
    letI := quotientMetricSpace e Γ hΓ
    dist (realBCHLine (hnil := hnil) v r • x) x ≤ coordinateL2Norm (e.equivFun v) * |r| := by
  let := rightMetricSpace (hnil := hnil) e
  let := quotientMetricSpace e Γ hΓ
  have h := (quotientMetricSpace_lipschitz_orbit e Γ hΓ x).dist_le_mul (realBCHLine (hnil := hnil) v r) 1
  have hbound := realBCHLine_dist_one_le (hnil := hnil) e v r
  simp only [one_smul, NNReal.coe_one, one_mul] at h
  exact h.trans (hbound.trans_eq (mul_comm _ _))

noncomputable def centralBCHCircleAction (v : L) (hv : ∀ w : L, ⁅v, w⁆ = 0)
    (hperiod : (⟨v⟩ : NilpotentLieBCHGroup L s hnil) ∈ Γ) :
    letI := quotientMetricSpace e Γ hΓ
    CircleFourier.IsometricCircleAction (NilpotentLieBCHGroup L s hnil ⧸ Γ) := by
  let := quotientMetricSpace e Γ hΓ
  exact CircleFourier.isometricCircleActionOfFlow (fun r x => realBCHLine (hnil := hnil) v r • x)
    (fun x => by rw [realBCHLine_zero, one_smul])
    (fun r t x => by rw [realBCHLine_add, mul_smul])
    (centralBCHFlow_period Γ v hv hperiod)
    (centralBCHFlow_isometry e Γ hΓ v hv)
    ⟨coordinateL2Norm (e.equivFun v), coordinateL2Norm_nonneg _⟩
    (centralBCHFlow_displacement e Γ hΓ v)

theorem centralBCHCircleAction_act_coe (v : L) (hv : ∀ w : L, ⁅v, w⁆ = 0)
    (hperiod : (⟨v⟩ : NilpotentLieBCHGroup L s hnil) ∈ Γ)
    (r : ℝ) (x : NilpotentLieBCHGroup L s hnil ⧸ Γ) :
    letI := quotientMetricSpace e Γ hΓ
    (centralBCHCircleAction e Γ hΓ v hv hperiod).act (r : CircleFourier.Circle) x =
      realBCHLine (hnil := hnil) v r • x := by
  let := quotientMetricSpace e Γ hΓ
  dsimp only [centralBCHCircleAction, CircleFourier.isometricCircleActionOfFlow]
  exact CircleFourier.periodicFlowAct_coe _ _ r x

theorem centralBCHCircleAction_displacement (v : L) (hv : ∀ w : L, ⁅v, w⁆ = 0)
    (hperiod : (⟨v⟩ : NilpotentLieBCHGroup L s hnil) ∈ Γ)
    (t : CircleFourier.Circle) (x : NilpotentLieBCHGroup L s hnil ⧸ Γ) :
    letI := quotientMetricSpace e Γ hΓ
    dist ((centralBCHCircleAction e Γ hΓ v hv hperiod).act t x) x ≤
      coordinateL2Norm (e.equivFun v) * ‖t‖ := by
  let := quotientMetricSpace e Γ hΓ
  dsimp only [centralBCHCircleAction, CircleFourier.isometricCircleActionOfFlow]
  exact CircleFourier.periodicFlowAct_displacement _ _
    ⟨coordinateL2Norm (e.equivFun v), coordinateL2Norm_nonneg _⟩
    (centralBCHFlow_displacement e Γ hΓ v) t x

theorem centralBCHCircleAction_commutes (v w : L)
    (hv : ∀ z : L, ⁅v, z⁆ = 0) (hw : ∀ z : L, ⁅w, z⁆ = 0)
    (hvΓ : (⟨v⟩ : NilpotentLieBCHGroup L s hnil) ∈ Γ)
    (hwΓ : (⟨w⟩ : NilpotentLieBCHGroup L s hnil) ∈ Γ) :
    letI := quotientMetricSpace e Γ hΓ
    (centralBCHCircleAction e Γ hΓ v hv hvΓ).Commutes (centralBCHCircleAction e Γ hΓ w hw hwΓ) := by
  let := quotientMetricSpace e Γ hΓ
  intro t u x
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective u
  simp only [centralBCHCircleAction_act_coe]
  rw [← mul_smul, ← mul_smul, (realBCHLine_commute v hv r (realBCHLine (hnil := hnil) w q)).eq]

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped NNReal

theorem exists_uniform_quotient_isometric_radius_exp_bound (s a : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {ι L : Type*} [Fintype ι]
      [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L] [IsScalarTower ℚ ℝ L]
      [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
      (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ) (H : ℕ) (p : ℝ)
      (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
      (hΓ : IsClosed (Γ : Set (NilpotentLieBCHGroup L s hnil))) (l : ℕ),
      0 < l → (∀ γ ∈ Γ, e.equivFun γ.coord ∈ realDenominatorGrid l) →
      (∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k) →
      (∀ i j k, RationalHeightLE (c i j k) H) →
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      letI := rightMetricSpace (hnil := hnil) e
      letI := quotientMetricSpace e Γ hΓ
      ∃ R : ℝ, 0 < R ∧ 1 / R ≤ Real.exp ((p + D) ^ D) ∧
        ∀ z : NilpotentLieBCHGroup L s hnil,
          (∀ i, |e.repr z.coord i| ≤ Real.exp ((p + 2) ^ a)) →
          ∀ x y : NilpotentLieBCHGroup L s hnil, dist x z ≤ R → dist y z ≤ R →
            dist (QuotientGroup.mk x : _ ⧸ Γ) (QuotientGroup.mk y) = dist x y := by
  obtain ⟨A, hA, hgap⟩ := exists_bchLatticeSeparationRadius_inv_exp_bound s
  obtain ⟨B, hB, hleft⟩ := exists_uniform_left_lipschitz_exp_bound s a
  refine ⟨A + B + 5, by omega, ?_⟩
  intro ι L _ _ _ _ _ _ _ _ _ e c H p hnil Γ hΓ l hl hgrid hstructure hc hp hd hH hlp
  let := rightMetricSpace (hnil := hnil) e
  let := quotientMetricSpace e Γ hΓ
  obtain ⟨C, hC, hCp, hleft⟩ := hleft e c H p hnil hstructure hp hd hH hc
  let δ := bchLatticeSeparationRadius s (Fintype.card ι) H l
  have hδ : 0 < δ := bchLatticeSeparationRadius_pos _ _ _ _
  have hC' : (0 : ℝ) < C := hC
  refine ⟨δ / (4 * C), by positivity,
    quotient_radius_inverse_power_budget A B hA hB hδ hC' hp (hgap _ _ _ _ hp hd hH hlp) hCp, ?_⟩
  intro z hz x y hx hy
  have hzinv : ∀ i, |e.repr z⁻¹.coord i| ≤ Real.exp ((p + 2) ^ a) := by
    intro i
    simpa only [coord_inv, map_neg, Finsupp.neg_apply, abs_neg] using hz i
  exact quotient_dist_eq_on_ball_of_lattice_grid e c hstructure hc Γ hΓ l hl hgrid C hC z
    (hleft z⁻¹ hzinv) hx hy

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped NNReal

theorem exists_uniform_quotient_chart_metric_exp_bound (s a : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {ι L : Type*} [Fintype ι]
      [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L] [IsScalarTower ℚ ℝ L]
      [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
      (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ) (H : ℕ) (p : ℝ)
      (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
      (hΓ : IsClosed (Γ : Set (NilpotentLieBCHGroup L s hnil))) (l : ℕ),
      0 < l → (∀ γ ∈ Γ, e.equivFun γ.coord ∈ realDenominatorGrid l) →
      (∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k) →
      (∀ i j k, RationalHeightLE (c i j k) H) →
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      letI := quotientMetricSpace e Γ hΓ
      ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ 1 / r ≤ Real.exp ((p + D) ^ D) ∧
        ∃ K : ℝ≥0, (K : ℝ) ≤ Real.exp ((p + D) ^ D) ∧
          ∀ z : NilpotentLieBCHGroup L s hnil,
            (∀ i, |e.repr z.coord i| ≤ Real.exp ((p + 2) ^ a)) →
            ∀ v w : ι → ℝ, (∀ i, |v i| ≤ r) → (∀ i, |w i| ≤ r) →
              let q := fun u => (QuotientGroup.mk (z * (basisHomeomorph e).symm u) : _ ⧸ Γ)
              dist (q v) (q w) ≤ K * dist v w ∧ dist v w ≤ K * dist (q v) (q w) := by
  obtain ⟨A, hA, hgap⟩ := exists_bchLatticeSeparationRadius_inv_exp_bound s
  obtain ⟨B, hB, hleft⟩ := exists_uniform_left_lipschitz_exp_bound s a
  obtain ⟨E, hE, hforward⟩ := exists_bchBoxMetricConstant_exp_bound s 0
  obtain ⟨F, hF, hinverse⟩ := exists_bchInverseBoxConstant_exp_bound s 0
  refine ⟨A + B + E + F + 10, by omega, ?_⟩
  intro ι L _ _ _ _ _ _ _ _ _ e c H p hnil Γ hΓ l hl hgrid hstructure hc hp hd hH hlp
  let := rightMetricSpace (hnil := hnil) e
  let := quotientMetricSpace e Γ hΓ
  obtain ⟨C, hC, hCp, hleft⟩ := hleft e c H p hnil hstructure hp hd hH hc
  let δ := bchLatticeSeparationRadius s (Fintype.card ι) H l
  have hδ : 0 < δ := bchLatticeSeparationRadius_pos _ _ _ _
  let r := quotientCoordinateRadius δ (C : ℝ) (Fintype.card ι)
  let U := bchBoxMetricConstant s (Fintype.card ι) H 1
  let V := bchInverseBoxConstant s (Fintype.card ι) H 1
  have hunit : ((1 : ℝ≥0) : ℝ) ≤ Real.exp ((p + 2) ^ 0) := by
    simpa only [NNReal.coe_one, pow_zero] using Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)
  obtain ⟨hrp, hCU, hVC⟩ := quotient_chart_parameter_budget A B E F hA hB hE hF
    hδ C.coe_nonneg U.coe_nonneg hp (Fintype.card ι) hd
    (hgap _ _ _ _ hp hd hH hlp) hCp
    (hforward _ _ 1 _ hp hd hH hunit) (hinverse _ _ 1 _ hp hd hH hunit)
  let K : ℝ≥0 := max (C * U) (V * C)
  have hK : (K : ℝ) ≤ Real.exp ((p + (A + B + E + F + 10 : ℕ)) ^ (A + B + E + F + 10)) := by
    simpa only [K, NNReal.coe_max, NNReal.coe_mul] using max_le hCU hVC
  have hKU : (C : ℝ) * U ≤ (K : ℝ) := by exact_mod_cast (le_max_left (C * U) (V * C))
  have hKV : (V : ℝ) * C ≤ (K : ℝ) := by exact_mod_cast (le_max_right (C * U) (V * C))
  refine ⟨r, quotientCoordinateRadius_pos hδ _, quotientCoordinateRadius_le_one hδ _, hrp, K, hK, ?_⟩
  intro z hz v w hv hw
  have hzinv (i) : |e.repr z⁻¹.coord i| ≤ Real.exp ((p + 2) ^ a) := by
    simpa only [coord_inv, map_neg, Finsupp.neg_apply, abs_neg] using hz i
  obtain ⟨hvw, hwv⟩ := quotient_coordinate_chart_metric_bounds e c hstructure hc Γ hΓ l hl hgrid
    C hC z (hleft z hz) (hleft z⁻¹ hzinv) r (quotientCoordinateRadius_pos hδ _).le
    (quotientCoordinateRadius_le_one hδ _) (quotientCoordinateRadius_small hδ _) v w hv hw
  exact ⟨hvw.trans (mul_le_mul_of_nonneg_right hKU dist_nonneg),
    hwv.trans (mul_le_mul_of_nonneg_right hKV dist_nonneg)⟩

end Erdos3.NilpotentLieBCHGroup

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RealifiedReconstruction
noncomputable section
namespace OAI

section

namespace Erdos3

variable {σ τ : Type*}

noncomputable def weightedLinearInverseMask
    (B : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)) (v : τ → ℕ) (w : σ → ℕ) :
    (σ → ℚ) →ₗ[ℚ] (τ → ℚ) where
  toFun x j := B (coordinateWeightProjection w (v j) x) j
  map_add' x y := by funext j; simp only [map_add, Pi.add_apply]
  map_smul' r x := by funext j; simp only [map_smul, Pi.smul_apply, RingHom.id_apply]

theorem weightedLinearInverseMask_apply [Fintype τ] [DecidableEq τ]
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (B : (σ → ℚ) →ₗ[ℚ] (τ → ℚ))
    (v : τ → ℕ) (w : σ → ℕ)
    (hweight : ∀ j i, v j ≠ w i → A (Pi.single j 1) i = 0)
    (hBA : ∀ x, B (A x) = x) (x : τ → ℚ) :
    weightedLinearInverseMask B v w (A x) = x := by
  funext j
  change B (fun i => if w i = v j then A x i else 0) j = x j
  rw [← linearMap_coordinateGradeProjection A v w hweight, hBA]
  simp

theorem weightedLinearInverseMask_entry [DecidableEq σ]
    (B : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)) (v : τ → ℕ) (w : σ → ℕ)
    (i : σ) (j : τ) :
    weightedLinearInverseMask B v w (Pi.single i 1) j =
      if w i = v j then B (Pi.single i 1) j else 0 := by
  have hproj : coordinateWeightProjection w (v j) (Pi.single i 1) =
      if w i = v j then Pi.single i 1 else 0 := by
    funext k
    by_cases hk : k = i
    · subst k
      by_cases hij : w i = v j <;> simp [coordinateWeightProjection, hij]
    · by_cases hij : w i = v j <;>
        simp [coordinateWeightProjection, hij, Pi.single_eq_of_ne hk]
  change B (coordinateWeightProjection w (v j) (Pi.single i 1)) j = _
  rw [hproj]
  split_ifs <;> simp

theorem weightedLinearInverseMask_weighted [DecidableEq σ]
    (B : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)) (v : τ → ℕ) (w : σ → ℕ)
    (i : σ) (j : τ) (hij : w i ≠ v j) :
    weightedLinearInverseMask B v w (Pi.single i 1) j = 0 := by
  rw [weightedLinearInverseMask_entry, ite_eq_right hij]

theorem weightedLinearInverseMask_height [DecidableEq σ]
    (B : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)) (v : τ → ℕ) (w : σ → ℕ)
    {H : ℕ} (hB : ∀ j i, RationalHeightLE (B (Pi.single i 1) j) H)
    (i : σ) (j : τ) :
    RationalHeightLE (weightedLinearInverseMask B v w (Pi.single i 1) j) H := by
  rw [weightedLinearInverseMask_entry]
  split_ifs
  · exact hB j i
  · exact rationalHeightLE_zero ((B (Pi.single i 1) j).den_pos.trans_le (hB j i).2)

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct

variable {ι κ L M : Type*} [Fintype ι] [Fintype κ]
  [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]

theorem exists_bounded_linear_section (e : Basis ι ℚ L) (f : Basis κ ℚ M)
    (φ : L →ₗ[ℚ] M) (hφ : Function.Surjective φ) {H : ℕ} (hH : 1 ≤ H)
    (hentries : ∀ i j, RationalHeightLE (f.repr (φ (e j)) i) H) :
    ∃ σ : M →ₗ[ℚ] L, Function.RightInverse σ φ ∧
      ∀ i j, RationalHeightLE (e.repr (σ (f j)) i) (rationalSolveHeight (Fintype.card κ) H) := by
  classical
  obtain ⟨S, hS, hSH⟩ := exists_bounded_rational_section (LinearMap.toMatrix e f φ)
    (basisMatrix_surjective e f φ hφ) hH (by
      intro i j
      rw [LinearMap.toMatrix_apply]
      exact hentries i j)
  refine ⟨Matrix.toLin f e S, basisMatrix_section e f φ S hS, ?_⟩
  intro i j
  have heq := LinearMap.toMatrix_apply f e (Matrix.toLin f e S) i j
  rw [LinearMap.toMatrix_toLin] at heq
  rw [← heq]
  exact hSH i j

omit [Fintype ι] [Fintype κ] in

theorem linearMap_baseChange_basis (e : Basis ι ℚ L) (f : Basis κ ℚ M)
    (φ : L →ₗ[ℚ] M) (i : κ) (j : ι) :
    (f.baseChange ℝ).repr (φ.baseChange ℝ ((e.baseChange ℝ) j)) i =
      (f.repr (φ (e j)) i : ℝ) := by
  simp only [Basis.baseChange_apply, LinearMap.baseChange_tmul, Basis.baseChange_repr_tmul]
  simp [Algebra.smul_def]

theorem linearMap_baseChange_rightInverse (φ : L →ₗ[ℚ] M) (σ : M →ₗ[ℚ] L)
    (hσ : Function.RightInverse σ φ) :
    Function.RightInverse (σ.baseChange ℝ) (φ.baseChange ℝ) := by
  have heq : φ.comp σ = LinearMap.id := LinearMap.ext hσ
  have heqR := congrArg (fun T : M →ₗ[ℚ] M => T.baseChange ℝ) heq
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_id] at heqR
  intro x
  exact DFunLike.congr_fun heqR x

theorem exists_bounded_realified_linear_section (e : Basis ι ℚ L) (f : Basis κ ℚ M)
    (φ : L →ₗ[ℚ] M) (hφ : Function.Surjective φ) {H : ℕ} (hH : 1 ≤ H)
    (hentries : ∀ i j, RationalHeightLE (f.repr (φ (e j)) i) H) :
    ∃ σ : (ℝ ⊗[ℚ] M) →ₗ[ℝ] (ℝ ⊗[ℚ] L),
      Function.RightInverse σ (φ.baseChange ℝ) ∧
      ∀ i j, |(e.baseChange ℝ).repr (σ ((f.baseChange ℝ) j)) i| ≤
        (rationalSolveHeight (Fintype.card κ) H : ℝ) := by
  obtain ⟨σ, hσ, hσH⟩ := exists_bounded_linear_section e f φ hφ hH hentries
  refine ⟨σ.baseChange ℝ, linearMap_baseChange_rightInverse φ σ hσ, ?_⟩
  intro i j
  rw [linearMap_baseChange_basis]
  exact (hσH i j).abs_real_le

end Erdos3

end

section

namespace Erdos3

open Module
open scoped Matrix TensorProduct

theorem exists_bounded_rational_image_section {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℚ) {H : ℕ} (hH : 1 ≤ H)
    (hA : ∀ i j, RationalHeightLE (A i j) H) :
    ∃ S : Matrix κ ι ℚ, A * S * A = A ∧
      ∀ i j, RationalHeightLE (S i j) (rationalKernelHeight (Fintype.card ι) H) := by
  classical
  obtain ⟨r, hr, rows, _, hsurj, hker⟩ := exists_independent_defining_rows A
  let R := A.submatrix rows id
  let T := (1 : Matrix ι ι ℚ).submatrix rows id
  have hTA : T * A = R := by
    ext i j
    simp [T, R, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
  obtain ⟨U, hU, hUH⟩ := exists_bounded_rational_section R hsurj hH (fun i j => hA (rows i) j)
  let S := U * T
  have hpoint (x : κ → ℚ) : A *ᵥ (S *ᵥ (A *ᵥ x)) = A *ᵥ x := by
    have hzero : R *ᵥ (S *ᵥ (A *ᵥ x) - x) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      have hm : R * S * A = R := by
        dsimp [S]
        rw [← Matrix.mul_assoc, hU, Matrix.one_mul, hTA]
      rw [hm, sub_self]
    have hmem : S *ᵥ (A *ᵥ x) - x ∈ LinearMap.ker A.mulVecLin := by
      rw [← hker]
      exact hzero
    change A *ᵥ (S *ᵥ (A *ᵥ x) - x) = 0 at hmem
    rw [Matrix.mulVec_sub, sub_eq_zero] at hmem
    exact hmem
  refine ⟨S, Matrix.ext_iff_mulVec.mpr (fun x => by
    simpa only [Matrix.mulVec_mulVec, Matrix.mul_assoc] using hpoint x), ?_⟩
  have hT : ∀ i j, RationalHeightLE (T i j) 1 := by
    intro i j
    by_cases hij : rows i = j
    · simpa [T, Matrix.one_apply, hij] using rationalHeightLE_one (by decide : 1 ≤ 1)
    · simpa [T, Matrix.one_apply, hij] using rationalHeightLE_zero (by decide : 1 ≤ 1)
  intro i j
  have hs := rationalHeightLE_matrix_mul U T hUH hT i j
  apply hs.mono
  simp only [Fintype.card_fin, mul_one]
  apply le_trans _ (rationalKernelHeight_mono hH hr)
  unfold rationalKernelHeight
  apply Nat.mul_le_mul (by omega)
  apply pow_le_pow_left₀ (Nat.zero_le _)
  exact le_mul_of_one_le_right (Nat.zero_le _) hH

variable {ι κ L M : Type*} [Fintype ι] [Fintype κ]
  [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]

theorem exists_bounded_linear_image_section (e : Basis ι ℚ L) (f : Basis κ ℚ M)
    (φ : L →ₗ[ℚ] M) {H : ℕ} (hH : 1 ≤ H)
    (hentries : ∀ i j, RationalHeightLE (f.repr (φ (e j)) i) H) :
    ∃ σ : M →ₗ[ℚ] L, (φ.comp σ).comp φ = φ ∧
      ∀ i j, RationalHeightLE (e.repr (σ (f j)) i) (rationalKernelHeight (Fintype.card κ) H) := by
  classical
  obtain ⟨S, hS, hSH⟩ := exists_bounded_rational_image_section (LinearMap.toMatrix e f φ) hH
    (by intro i j; rw [LinearMap.toMatrix_apply]; exact hentries i j)
  refine ⟨Matrix.toLin f e S, ?_, ?_⟩
  · apply (LinearMap.toMatrix e f).injective
    rw [LinearMap.toMatrix_comp e f f, LinearMap.toMatrix_comp f e f, LinearMap.toMatrix_toLin]
    exact hS
  · intro i j
    have heq := LinearMap.toMatrix_apply f e (Matrix.toLin f e S) i j
    rw [LinearMap.toMatrix_toLin] at heq
    rw [← heq]
    exact hSH i j

theorem linearMap_baseChange_image_section (φ : L →ₗ[ℚ] M) (σ : M →ₗ[ℚ] L)
    (hσ : (φ.comp σ).comp φ = φ) :
    ((φ.baseChange ℝ).comp (σ.baseChange ℝ)).comp (φ.baseChange ℝ) = φ.baseChange ℝ := by
  simpa only [LinearMap.baseChange_comp] using
    congrArg (fun T : L →ₗ[ℚ] M => T.baseChange ℝ) hσ

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {ι κ L M : Type*} [Fintype ι] [Fintype κ]
  [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s t : ℕ}

theorem exists_bounded_filtered_section
    (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (c : Basis κ ℚ M) (τ : κ → ℕ)
    (hG : ∀ j, G.layer j = Submodule.span ℚ (c '' {k | j ≤ τ k}))
    (φ : L →ₗ[ℚ] M)
    (hsurj : ∀ j, ∀ y ∈ G.layer j, ∃ x ∈ F.layer j, φ x = y)
    {H : ℕ} (hH : 1 ≤ H)
    (hentries : ∀ k i, RationalHeightLE (c.repr (φ (b i)) k) H) :
    ∃ S : M →ₗ[ℚ] L,
      Function.RightInverse S φ ∧
      (∀ j, ∀ y ∈ G.layer j, S y ∈ F.layer j) ∧
      ∀ i k, RationalHeightLE (b.repr (S (c k)) i)
        (rationalKernelHeight (Fintype.card κ) H) := by
  classical
  have lifts (k : κ) : ∃ x : L,
      x ∈ F.layer (τ k) ∧ φ x = c k ∧
        ∀ i, RationalHeightLE (b.repr x i) (rationalKernelHeight (Fintype.card κ) H) := by
    let P := basisCoordinateProjection b {i | τ k ≤ ω i}
    have hmasked : ∀ a i, RationalHeightLE (c.repr ((φ.comp P) (b i)) a) H := by
      intro a i
      change RationalHeightLE (c.repr (φ (basisCoordinateProjection b {i | τ k ≤ ω i} (b i))) a) H
      rw [basisCoordinateProjection_basis]
      split_ifs
      · exact hentries a i
      · simpa only [map_zero, Finsupp.zero_apply] using rationalHeightLE_zero hH
    obtain ⟨T, hT, hTH⟩ := exists_bounded_linear_image_section b c (φ.comp P) hH hmasked
    have hck : c k ∈ G.layer (τ k) := by
      rw [hG]
      exact Submodule.subset_span ⟨k, (show τ k ≤ τ k from le_rfl), rfl⟩
    obtain ⟨y, hy, hφy⟩ := hsurj (τ k) (c k) hck
    have hPy : P y = y := by
      apply basisCoordinateProjection_eq_self
      rwa [← hF]
    have himage : (φ.comp P) y = c k := by
      change φ (P y) = c k
      rw [hPy, hφy]
    have hright : (φ.comp P) (T (c k)) = c k := by
      have ht := congrArg (fun A : L →ₗ[ℚ] M => A y) hT
      change (φ.comp P) (T ((φ.comp P) y)) = (φ.comp P) y at ht
      simpa only [himage] using ht
    refine ⟨P (T (c k)), ?_, hright, ?_⟩
    · rw [hF]
      exact basisCoordinateProjection_mem_span b _ _
    · intro i
      change RationalHeightLE
        (b.repr (basisCoordinateProjection b {i | τ k ≤ ω i} (T (c k))) i) _
      rw [basisCoordinateProjection_repr]
      split_ifs
      · exact hTH i k
      · exact rationalHeightLE_zero (rationalKernelHeight_pos _ hH)
  choose v hmem hright hheight using lifts
  let S := c.constr ℚ v
  have hS (k : κ) : S (c k) = v k := c.constr_basis ℚ v k
  refine ⟨S, ?_, ?_, ?_⟩
  · have hcomp : φ.comp S = LinearMap.id := by
      apply c.ext
      intro k
      change φ (S (c k)) = c k
      rw [hS, hright]
    intro y
    exact congrArg (fun A : M →ₗ[ℚ] M => A y) hcomp
  · intro j y hy
    have hle : G.layer j ≤ (F.layer j).comap S := by
      rw [hG]
      apply Submodule.span_le.mpr
      rintro _ ⟨k, hk, rfl⟩
      change S (c k) ∈ F.layer j
      rw [hS]
      exact F.antitone hk (hmem k)
    exact hle hy
  · intro i k
    rw [hS]
    exact hheight k i

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

open scoped Matrix

variable {σ τ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

theorem exists_controlled_coordinate_leftInverse
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (hA : Function.Injective A)
    {H : ℕ} (hH : 1 ≤ H)
    (hentries : ∀ j i, RationalHeightLE (A (Pi.single j 1) i) H) :
    ∃ B : (σ → ℚ) →ₗ[ℚ] (τ → ℚ), (∀ x, B (A x) = x) ∧
      ∀ i j, RationalHeightLE (B (Pi.single i 1) j)
        (rationalKernelHeight (Fintype.card σ) H) := by
  let D := LinearMap.toMatrix' A
  obtain ⟨S, hS, hSH⟩ := exists_bounded_rational_image_section D hH
    (fun i j => hentries j i)
  refine ⟨S.mulVecLin, ?_, ?_⟩
  · intro x
    apply hA
    have hx : D *ᵥ (S *ᵥ (D *ᵥ x)) = D *ᵥ x := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hS]
    simpa only [D, LinearMap.toMatrix'_mulVec, Matrix.mulVecLin_apply] using hx
  · intro i j
    simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply] using hSH j i

theorem exists_controlled_weighted_leftInverse
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (v : τ → ℕ) (w : σ → ℕ)
    (hweight : ∀ j i, v j ≠ w i → A (Pi.single j 1) i = 0)
    (hA : Function.Injective A) {H : ℕ} (hH : 1 ≤ H)
    (hentries : ∀ j i, RationalHeightLE (A (Pi.single j 1) i) H) :
    ∃ B : (σ → ℚ) →ₗ[ℚ] (τ → ℚ),
      (∀ x, B (A x) = x) ∧
      (∀ i j, w i ≠ v j → B (Pi.single i 1) j = 0) ∧
      (∀ i j, RationalHeightLE (B (Pi.single i 1) j)
        (rationalKernelHeight (Fintype.card σ) H)) := by
  obtain ⟨B, hBA, hBH⟩ := exists_controlled_coordinate_leftInverse A hA hH hentries
  refine ⟨weightedLinearInverseMask B v w, ?_, ?_, ?_⟩
  · exact weightedLinearInverseMask_apply A B v w hweight hBA
  · exact weightedLinearInverseMask_weighted B v w
  · exact weightedLinearInverseMask_height B v w (fun j i => hBH i j)

end Erdos3

end

section

namespace Erdos3

open Module
open scoped NNReal TensorProduct

noncomputable def rationalReconstructionLipschitzBound (s d n H : ℕ) (ℓ B : ℝ≥0) : ℝ≥0 :=
  let C := bchLogMetricConstant s n H 1
  let K := coordinateLipschitzBound d n (rationalSolveHeight n H) * (n + 1) * C
  max (ℓ * (2 * K)) (2 * B / (C⁻¹ / 2))

variable {ι κ L M E : Type*} [Fintype ι] [Fintype κ]
  [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s t : ℕ} {hL : LieModule.lowerCentralSeries ℚ L L s = ⊥}
  {hM : LieModule.lowerCentralSeries ℚ M M t = ⊥}

open NilpotentLieBCHGroup

theorem realificationMap_lattice_cover (φ : L →ₗ⁅ℚ⁆ M)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hL))
    (Λ : Subgroup (NilpotentLieBCHGroup M t hM))
    (hcover : Λ ≤ Γ.map (mapOfSteps φ)) :
    Λ.map realificationHom ≤ (Γ.map realificationHom).map (realificationMap (hnil := hL) (hM := hM) φ) := by
  rintro g ⟨y, hy, rfl⟩
  obtain ⟨x, hx, hxy⟩ := hcover hy
  refine ⟨realificationHom x, ⟨x, hx, rfl⟩, ?_⟩
  rw [realificationMap_realificationHom_ofSteps, hxy]

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)] [NormedAddCommGroup E]

theorem exists_lipschitz_realification_reconstruction
    (e : Basis ι ℚ L) (f : Basis κ ℚ M) (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : Function.Surjective φ)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hL))
    (Λ : Subgroup (NilpotentLieBCHGroup M t hM))
    (hcover : Λ ≤ Γ.map (mapOfSteps φ))
    (l m H : ℕ) (hl : 0 < l) (hm : 0 < m) (hH : 1 ≤ H)
    (hΓ : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l)
    (hΛ : bchSubgroupCoordinates f Λ ⊆ denominatorGrid m)
    (hentries : ∀ i j, RationalHeightLE (f.repr (φ (e j)) i) H)
    (hstructure : ∀ i j k, RationalHeightLE (lieStructureConstants f i j k) H)
    (u : (NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hL) ⧸
      Γ.map realificationHom) → E)
    (hker : ∀ k ∈ (realificationMap (hnil := hL) (hM := hM) φ).ker, ∀ x,
      u (QuotientGroup.mk (k * x)) = u (QuotientGroup.mk x))
    (ℓ B : ℝ≥0)
    (hu : letI := realificationQuotientMetricSpace e Γ l hl hΓ; LipschitzWith ℓ u)
    (hub : ∀ x, ‖u x‖ ≤ B) :
    letI := realificationQuotientMetricSpace f Λ m hm hΛ
    ∃ v : (NilpotentLieBCHGroup (ℝ ⊗[ℚ] M) t (realification_lowerCentralSeries_eq_bot hM) ⧸
      Λ.map realificationHom) → E,
      (∀ x, v (QuotientGroup.mk (realificationMap (hnil := hL) (hM := hM) φ x)) = u (QuotientGroup.mk x)) ∧
      LipschitzWith (rationalReconstructionLipschitzBound t (Fintype.card ι) (Fintype.card κ) H ℓ B) v ∧
      ∀ y, ‖v y‖ ≤ B := by
  let : FiniteDimensional ℝ (ℝ ⊗[ℚ] L) := (e.baseChange ℝ).finiteDimensional_of_finite
  let : FiniteDimensional ℝ (ℝ ⊗[ℚ] M) := (f.baseChange ℝ).finiteDimensional_of_finite
  let := rightMetricSpace (hnil := realification_lowerCentralSeries_eq_bot hL) (e.baseChange ℝ)
  let := rightMetricSpace (hnil := realification_lowerCentralSeries_eq_bot hM) (f.baseChange ℝ)
  let := rightMetricSpace_isIsometricSMul (hnil := realification_lowerCentralSeries_eq_bot hL) (e.baseChange ℝ)
  let := rightMetricSpace_isIsometricSMul (hnil := realification_lowerCentralSeries_eq_bot hM) (f.baseChange ℝ)
  obtain ⟨σ, hσ, hσB⟩ := exists_bounded_realified_linear_section e f φ.toLinearMap hφ hH hentries
  have hsurj : Function.Surjective (realificationMap (hnil := hL) (hM := hM) φ) := by
    intro g
    exact ⟨⟨σ g.coord⟩, ext (hσ g.coord)⟩
  let C := bchLogMetricConstant t (Fintype.card κ) H 1
  let K := coordinateLipschitzBound (Fintype.card ι) (Fintype.card κ)
    (rationalSolveHeight (Fintype.card κ) H) * ((Fintype.card κ : ℝ≥0) + 1) * C
  have hC : 0 < C := bchLogMetricConstant_pos t (Fintype.card κ) H 1
  have hlift := exists_local_metric_lifts_of_section
    (hnil := realification_lowerCentralSeries_eq_bot hL) (hM := realification_lowerCentralSeries_eq_bot hM)
    (e.baseChange ℝ) (f.baseChange ℝ) (realificationLieHom φ) σ hσ
    (rationalSolveHeight (Fintype.card κ) H) hσB (lieStructureConstants f)
    (fun i j k => (realLieBasis_structure f i j k).symm) hstructure
  exact exists_lipschitz_observable_reconstruction (realificationMap (hnil := hL) (hM := hM) φ) hsurj
    (Γ.map realificationHom) (Λ.map realificationHom)
    (realification_subgroup_closed_discrete e Γ l hl hΓ).1
    (realification_subgroup_closed_discrete f Λ m hm hΛ).1
    (realificationMap_lattice_cover φ Γ Λ hcover) u hker ℓ K B C⁻¹ (inv_pos.mpr hC) hu hub hlift

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.ConjugationCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

open Module MvPolynomial

def conjugationInput {ι : Type*} (a b : ι → ℚ) : Fin 3 × ι → ℚ :=
  fun ji => ![a ji.2, b ji.2, -a ji.2] ji.1

theorem conjugationInput_mem_denominatorGrid {ι : Type*} (a b : ι → ℚ) (q : ℕ)
    (ha : a ∈ denominatorGrid q) (hb : b ∈ denominatorGrid q) :
    conjugationInput a b ∈ denominatorGrid q := by
  obtain ⟨za, hza⟩ := ha
  obtain ⟨zb, hzb⟩ := hb
  refine ⟨fun ji => ![za ji.2, zb ji.2, -za ji.2] ji.1, ?_⟩
  rintro ⟨j, i⟩
  have hai : (q : ℚ) * a i = (za i : ℚ) := hza i
  have hbi : (q : ℚ) * b i = (zb i : ℚ) := hzb i
  fin_cases j <;> simp [conjugationInput, Pi.smul_apply, smul_eq_mul, hai, hbi]

theorem scaledIntegerGrid_mem_denominatorGrid {ι : Type*} (m q : ℕ) {b : ι → ℚ}
    (hb : b ∈ scaledIntegerGrid m) : b ∈ denominatorGrid q := by
  obtain ⟨z, rfl⟩ := hb
  refine ⟨fun i => (q : ℤ) * m * z i, ?_⟩
  intro i
  simp [Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem conjugationInput_sub_mem_scaledGrid {ι : Type*} (a b : ι → ℚ) (m : ℕ)
    (hb : b ∈ scaledIntegerGrid m) :
    conjugationInput a b - conjugationInput a 0 ∈ scaledIntegerGrid m := by
  obtain ⟨z, hz⟩ := hb
  refine ⟨fun ji => ![0, z ji.2, 0] ji.1, ?_⟩
  funext ⟨j, i⟩
  have hi := congrFun hz i
  change b i = (m : ℚ) * (z i : ℚ) at hi
  fin_cases j <;> simp [conjugationInput, Pi.smul_apply, smul_eq_mul, hi]

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]

noncomputable def conjugationCoordinatePolynomial (e : Basis ι ℚ L) (s : ℕ) (i : ι) :
    MvPolynomial (Fin 3 × ι) ℚ :=
  bchProductCoordinatePolynomial (lieStructureConstants e) s [0, 1, 2] i

theorem conjugationCoordinatePolynomial_degree (e : Basis ι ℚ L) (s : ℕ) (i : ι) :
    (conjugationCoordinatePolynomial e s i).totalDegree ≤ s :=
  bchProductCoordinatePolynomial_totalDegree _ _ _ _

theorem conjugationCoordinatePolynomial_eval (e : Basis ι ℚ L) {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (z g : NilpotentLieBCHGroup L s hnil) (i : ι) :
    eval (conjugationInput (e.equivFun z.coord) (e.equivFun g.coord))
      (conjugationCoordinatePolynomial e s i) = e.repr (z * g * z⁻¹).coord i := by
  let f : Fin 3 → NilpotentLieBCHGroup L s hnil := ![z, g, z⁻¹]
  have he := bchProductCoordinatePolynomial_eval e s hnil (fun j => (f j).coord) [0, 1, 2] i
  have hp := lieBCHList_group_prod s hnil (fun j => (f j).coord) [0, 1, 2]
  rw [← hp] at he
  have hmap : ([0, 1, 2].map (fun j => (⟨(f j).coord⟩ : NilpotentLieBCHGroup L s hnil))) =
      [z, g, z⁻¹] := by simp [f]; rfl
  rw [hmap] at he
  simp only [List.prod_cons, List.prod_nil, mul_one] at he
  have hi : (fun ji : Fin 3 × ι => e.repr (f ji.1).coord ji.2) =
      conjugationInput (e.equivFun z.coord) (e.equivFun g.coord) := by
    funext ⟨j, k⟩
    fin_cases j <;> simp [f, conjugationInput]
  change eval (fun ji : Fin 3 × ι => e.repr (f ji.1).coord ji.2)
    (conjugationCoordinatePolynomial e s i) = _ at he
  rw [hi] at he
  simpa only [mul_assoc] using he

theorem conjugationCoordinatePolynomial_zero (e : Basis ι ℚ L) {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (z : NilpotentLieBCHGroup L s hnil) (i : ι) :
    eval (conjugationInput (e.equivFun z.coord) 0) (conjugationCoordinatePolynomial e s i) = 0 := by
  simpa using conjugationCoordinatePolynomial_eval e hnil z 1 i

theorem conjugation_preserves_inner_grid (e : Basis ι ℚ L) {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) (q l : ℕ) (hq : 0 < q)
    (z g : NilpotentLieBCHGroup L s hnil)
    (hz : e.equivFun z.coord ∈ denominatorGrid q)
    (hg : e.equivFun g.coord ∈ scaledIntegerGrid
      (l * polynomialFamilyDenominator (conjugationCoordinatePolynomial e s) * q ^ s)) :
    e.equivFun (z * g * z⁻¹).coord ∈ scaledIntegerGrid l := by
  have hb := scaledIntegerGrid_mem_denominatorGrid _ q hg
  have hzero : (0 : ι → ℚ) ∈ denominatorGrid q := ⟨0, by simp⟩
  have h := rational_polynomial_family_eval_sub_mem_grid
    (conjugationCoordinatePolynomial e s) q s l hq (conjugationCoordinatePolynomial_degree e s)
    (conjugationInput (e.equivFun z.coord) (e.equivFun g.coord))
    (conjugationInput (e.equivFun z.coord) 0)
    (conjugationInput_mem_denominatorGrid _ _ q hz hb)
    (conjugationInput_mem_denominatorGrid _ _ q hz hzero)
    (conjugationInput_sub_mem_scaledGrid _ _ _ hg)
  simpa only [conjugationCoordinatePolynomial_eval, conjugationCoordinatePolynomial_zero,
    sub_zero, ← Basis.equivFun_apply] using h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.ReconstructionBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

theorem exists_rationalReconstructionLipschitzBound_exp (s : ℕ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ (d n H : ℕ) (ℓ B : ℝ≥0) (p : ℝ),
      0 ≤ p → (d : ℝ) ≤ p → (n : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (ℓ : ℝ) ≤ Real.exp p → (B : ℝ) ≤ Real.exp p →
      (rationalReconstructionLipschitzBound s d n H ℓ B : ℝ) ≤ Real.exp ((p + N) ^ N) := by
  obtain ⟨D, hD, hbox⟩ := exists_bchBoxMetricConstant_exp_bound s 0
  let N := D + 20
  refine ⟨N, by dsimp [N]; omega, ?_⟩
  intro d n H ℓ B p hp hd hn hH hℓ hB
  let t := p + N
  let q := t ^ (N - 1)
  have ht : 5 ≤ t := by
    have : (20 : ℝ) ≤ N := by exact_mod_cast (show 20 ≤ N by dsimp [N]; omega)
    dsimp [t]
    linarith
  have hq1 : 1 ≤ q := one_le_pow₀ (by linarith : (1 : ℝ) ≤ t)
  have hpq : p ≤ q := by
    apply (show p ≤ t from le_add_of_nonneg_right (Nat.cast_nonneg N)).trans
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ t)
      (show 1 ≤ N - 1 by dsimp [N]; omega)
  have hpe : Real.exp p ≤ Real.exp q := Real.exp_le_exp.mpr hpq
  have htwo : (2 : ℝ) ≤ Real.exp q := by
    linarith [Real.add_one_le_exp q]
  let C := bchLogMetricConstant s n H 1
  have hC : (C : ℝ) ≤ Real.exp q := by
    have hbc := (bchBoxCoordinateBound_le_bchBoxMetricConstant s n H 1).trans
      (hbox n H 1 p hp hn hH (by simp only [NNReal.coe_one, pow_zero]; exact Real.one_le_exp (by norm_num)))
    change bchBoxCoordinateBound s n H 1 ≤ Real.exp ((p + D) ^ D) at hbc
    have hqt : (p + D) ^ D + 1 ≤ q := by
      calc
        (p + D) ^ D + 1 ≤ t ^ D + t ^ D := by
          gcongr
          · dsimp [t, N]; push_cast; linarith
          · exact one_le_pow₀ (by linarith : (1 : ℝ) ≤ t)
        _ ≤ t * t ^ D := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ t) D]
        _ = t ^ (D + 1) := (pow_succ' t D).symm
        _ ≤ q := pow_le_pow_right₀ (by linarith) (by dsimp [N]; omega)
    change bchBoxCoordinateBound s n H 1 + 1 ≤ Real.exp q
    calc
      _ ≤ Real.exp ((p + D) ^ D) + Real.exp ((p + D) ^ D) := by
        linarith [Real.one_le_exp (by positivity : 0 ≤ (p + D) ^ D)]
      _ ≤ Real.exp ((p + D) ^ D) * Real.exp 1 := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        nlinarith [Real.exp_pos ((p + D) ^ D)]
      _ = Real.exp ((p + D) ^ D + 1) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr hqt
  let A := coordinateLipschitzBound d n (rationalSolveHeight n H)
  have hA : (A : ℝ) ≤ Real.exp q := by
    have hpp : p ≤ (p + 2) ^ 5 := le_power_budget hp (by decide)
    have hA' := coordinateLipschitzBound_le_exp d n (rationalSolveHeight n H)
      (by positivity : 0 ≤ (p + 2) ^ 5) (hd.trans hpp) (hn.trans hpp)
      (by exact_mod_cast rationalSolveHeight_le_budget n H hp hn hH)
    apply hA'.trans
    apply Real.exp_le_exp.mpr
    apply (shifted_power_budget_le hp 5 2).trans
    change (p + 2) ^ 14 ≤ q
    calc
      _ ≤ t ^ 14 := pow_le_pow_left₀ (by linarith) (by dsimp [t, N]; push_cast; linarith) 14
      _ ≤ q := pow_le_pow_right₀ (by linarith) (by dsimp [N]; omega)
  have hdim : (n : ℝ) + 1 ≤ Real.exp q :=
    (show (n : ℝ) + 1 ≤ p + 1 by linarith).trans ((Real.add_one_le_exp p).trans hpe)
  have hfirst : (ℓ : ℝ) * (2 * ((A : ℝ) * ((n : ℝ) + 1) * C)) ≤ Real.exp (5 * q) := by
    calc
      _ ≤ Real.exp q * (Real.exp q * (Real.exp q * Real.exp q * Real.exp q)) := by
        gcongr
        · exact hℓ.trans hpe
      _ = Real.exp (5 * q) := by simp only [← Real.exp_add]; congr 1; ring
  have hsecond : 2 * (B : ℝ) / ((C : ℝ)⁻¹ / 2) ≤ Real.exp (5 * q) := by
    calc
      _ = 2 * 2 * (B : ℝ) * C := by simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]; ring
      _ ≤ Real.exp q * Real.exp q * Real.exp q * Real.exp q := by gcongr; exact hB.trans hpe
      _ = Real.exp (4 * q) := by simp only [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (5 * q) := Real.exp_le_exp.mpr (by linarith)
  have hmax : (rationalReconstructionLipschitzBound s d n H ℓ B : ℝ) ≤ Real.exp (5 * q) := by
    change max ((ℓ : ℝ) * (2 * ((A : ℝ) * ((n : ℝ) + 1) * C)))
      (2 * (B : ℝ) / ((C : ℝ)⁻¹ / 2)) ≤ _
    exact max_le hfirst hsecond
  apply hmax.trans
  apply Real.exp_le_exp.mpr
  calc
    5 * q ≤ t * q := mul_le_mul_of_nonneg_right ht (by dsimp [q]; positivity)
    _ = (p + N) ^ N := by dsimp [q, t]; rw [← pow_succ', Nat.sub_add_cancel (by dsimp [N]; omega)]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.ConjugationDenominatorBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

theorem exists_conjugation_denominator_exp_bound (s : ℕ) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (e : Basis ι ℚ L) (H : ℕ) (p : ℝ),
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) →
      (polynomialFamilyDenominator (conjugationCoordinatePolynomial e s) : ℝ) ≤
        Real.exp ((p + K) ^ K) := by
  obtain ⟨C, hC, hcoeff⟩ := exists_bchProductCoordinatePolynomial_exp_budget s
  let K := C + 3 * s + 10
  refine ⟨K, by dsimp [K]; omega, ?_⟩
  intro ι L _ _ _ e H p hp hd hH hc
  let t := p + K
  have hK : (s : ℝ) + 3 ≤ K := by exact_mod_cast (show s + 3 ≤ K by dsimp [K]; omega)
  have ht : 3 ≤ t := by dsimp [t]; linarith
  have hpt : p + 3 ≤ t := by dsimp [t]; linarith
  have hs : (s : ℝ) + 1 ≤ t := by dsimp [t]; linarith
  have hshift : p + 3 + C ≤ t := by
    have h : C + 3 ≤ K := by dsimp [K]; omega
    have h' : (C : ℝ) + 3 ≤ K := by exact_mod_cast h
    dsimp [t]
    linarith
  have hcoeff' : ∀ i m, (((conjugationCoordinatePolynomial e s i).coeff m).den : ℝ) ≤
      Real.exp (t ^ C) := by
    intro i m
    have h := (hcoeff (lieStructureConstants e) H (p + 3) ([0, 1, 2] : List (Fin 3))
      (by positivity) (by linarith) (by simp; linarith) (by simp; linarith)
      (hH.trans (Real.exp_le_exp.mpr (by linarith))) hc i m).2
    exact h.trans (Real.exp_le_exp.mpr (pow_le_pow_left₀ (by positivity) hshift C))
  have hcard : ∀ i, ((conjugationCoordinatePolynomial e s i).support.card : ℝ) ≤ t ^ (2 * s + 1) := by
    intro i
    have h := (Nat.cast_le (α := ℝ)).mpr
      (bchProductCoordinatePolynomial_support_card (lieStructureConstants e) s ([0, 1, 2] : List (Fin 3)) i)
    simp only [Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h
    have hb : 3 * (Fintype.card ι : ℝ) + 1 ≤ t ^ 2 := by nlinarith [sq_nonneg p]
    apply h.trans
    calc
      _ ≤ t * (t ^ 2) ^ s := mul_le_mul hs (pow_le_pow_left₀ (by positivity) hb s) (by positivity) (by linarith)
      _ = t ^ (2 * s + 1) := by rw [← pow_mul, pow_succ']
  have hD := polynomialFamilyDenominator_exp_bound (conjugationCoordinatePolynomial e s)
    (p := t - 2) (by linarith) C 1 (2 * s + 1)
    (by simpa only [sub_add_cancel] using hcoeff')
    (by simpa only [sub_add_cancel] using hcard)
    (by rw [sub_add_cancel, pow_one]; linarith)
  rw [sub_add_cancel] at hD
  apply hD.trans
  exact Real.exp_le_exp.mpr (pow_le_pow_right₀ (by linarith) (by dsimp [K]; omega))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ConjugatedLatticeGrids
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

theorem denominatorGrid_neg {ι : Type*} (q : ℕ) {x : ι → ℚ}
    (hx : x ∈ denominatorGrid q) : -x ∈ denominatorGrid q := by
  obtain ⟨z, hz⟩ := hx
  refine ⟨-z, ?_⟩
  intro i
  have hi : (q : ℚ) * x i = (z i : ℚ) := hz i
  simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Int.cast_neg, mul_neg, hi]

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]

theorem conjugated_subgroup_inner_grid (e : Basis ι ℚ L) {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l q : ℕ) (hq : 0 < q)
    (hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (z : NilpotentLieBCHGroup L s hnil) (hz : e.equivFun z.coord ∈ denominatorGrid q) :
    scaledIntegerGrid (l * polynomialFamilyDenominator (conjugationCoordinatePolynomial e s) * q ^ s) ⊆
      bchSubgroupCoordinates e (Γ.map (MulAut.conj z).toMonoidHom) := by
  intro x hx
  let g : NilpotentLieBCHGroup L s hnil := ⟨e.equivFun.symm x⟩
  have hg : e.equivFun g.coord ∈ scaledIntegerGrid
      (l * polynomialFamilyDenominator (conjugationCoordinatePolynomial e s) * q ^ s) := by
    simpa only [g, LinearEquiv.apply_symm_apply] using hx
  have hzinv : e.equivFun (z⁻¹).coord ∈ denominatorGrid q := by
    simpa only [NilpotentLieBCHGroup.coord_inv, map_neg] using denominatorGrid_neg q hz
  have hconj := conjugation_preserves_inner_grid e hnil q l hq z⁻¹ g hzinv hg
  have hmem : z⁻¹ * g * z ∈ Γ := by
    apply (bchSubgroupCoordinates_repr e Γ _).mp
    apply hinner
    simpa only [inv_inv] using hconj
  change g ∈ Γ.map (MulAut.conj z).toMonoidHom
  refine Subgroup.mem_map.mpr ⟨z⁻¹ * g * z, hmem, ?_⟩
  change z * (z⁻¹ * g * z) * z⁻¹ = g
  group

theorem exists_uniform_conjugated_inner_grid (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (e : Basis ι ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l q H : ℕ) (p : ℝ),
      0 < l → 0 < q → scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ →
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) →
      (l : ℝ) ≤ Real.exp p → (q : ℝ) ≤ Real.exp p →
      ∃ M : ℕ, 0 < M ∧ (M : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∀ z : NilpotentLieBCHGroup L s hnil, e.equivFun z.coord ∈ denominatorGrid q →
          scaledIntegerGrid M ⊆ bchSubgroupCoordinates e (Γ.map (MulAut.conj z).toMonoidHom) := by
  obtain ⟨K, hK, hden⟩ := exists_conjugation_denominator_exp_bound s
  refine ⟨K + s + 5, by omega, ?_⟩
  intro ι L _ _ _ e hnil Γ l q H p hl hq hinner hp hd hH hc hlb hqb
  refine ⟨l * polynomialFamilyDenominator (conjugationCoordinatePolynomial e s) * q ^ s,
    Nat.mul_pos (Nat.mul_pos hl (polynomialFamilyDenominator_pos _)) (pow_pos hq _), ?_, ?_⟩
  · simpa only [Nat.cast_add, Nat.cast_ofNat] using
      conjugation_grid_allowance_le_exp K s l _ q hp hlb (hden e H p hp hd hH hc) hqb
  · intro z hz
    exact conjugated_subgroup_inner_grid e hnil Γ l q hq hinner z hz

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RealificationFixedSubmodule
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

theorem realificationLieHom_eq_self (φ : L →ₗ⁅ℚ⁆ L) (hφ : ∀ x, φ x = x)
    (x : ℝ ⊗[ℚ] L) : realificationLieHom φ x = x := by
  induction x using TensorProduct.inductionOn with
  | tmul r x => rw [realificationLieHom_tmul, hφ]
  | add x y hx hy => rw [map_add, hx, hy]

theorem realificationLieHom_comp_apply (φ ψ θ : L →ₗ⁅ℚ⁆ L)
    (h : ∀ x, θ x = φ (ψ x)) (x : ℝ ⊗[ℚ] L) :
    realificationLieHom θ x = realificationLieHom φ (realificationLieHom ψ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r x => simp only [realificationLieHom_tmul, h]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem realificationLieHom_eq_self_on (φ : L →ₗ⁅ℚ⁆ L) (U : Submodule ℚ L)
    (hφ : ∀ x ∈ U, φ x = x) (x : ℝ ⊗[ℚ] L) (hx : x ∈ U.baseChange ℝ) :
    realificationLieHom φ x = x := by
  obtain ⟨y, rfl⟩ := hx
  induction y using TensorProduct.inductionOn with
  | tmul r y =>
    simp only [LinearMap.baseChange_tmul, realificationLieHom_tmul]
    change r ⊗ₜ[ℚ] φ y.val = r ⊗ₜ[ℚ] y.val
    rw [hφ y.val y.property]
  | add y z hy hz => simp only [map_add, hy, hz]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.MultidegreeOrbitTransport
noncomputable section
namespace OAI

section

namespace Erdos3.MultidegreeLieFiltration

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)
  {G : MultidegreeLieFiltration σ L s bound}

noncomputable def orbitEquivOfEq (h : F = G) : F.PolynomialOrbit ≃* G.PolynomialOrbit := by
  subst G
  exact MulEquiv.refl _

theorem orbitEquivOfEq_eval (h : F = G) (p : F.PolynomialOrbit) (x : σ → ℤ) :
    G.polynomialOrbitEval x (F.orbitEquivOfEq h p) = F.polynomialOrbitEval x p := by
  subst G
  rfl

end Erdos3.MultidegreeLieFiltration

end

end OAI
end

