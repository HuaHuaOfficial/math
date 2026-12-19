import Conjectures.Erdos.ProgressionsPort.G0068
import Conjectures.Erdos.ProgressionsPort.G0069

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Polynomial.NativeDegreeRankFamily
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct BigOperators

structure NativeDegreeRankFamily (s r : ℕ) (A : Type*) (p : ℝ) where
  L : Type
  [lie : LieRing L]
  [algebra : LieAlgebra ℚ L]
  dim : ℕ
  [topology : TopologicalSpace (ℝ ⊗[ℚ] L)]
  [topologicalAdd : IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [continuousSMul : ContinuousSMul ℝ (ℝ ⊗[ℚ] L)]
  [hausdorff : T2Space (ℝ ⊗[ℚ] L)]
  model : RationalFilteredNilmanifold L s dim
  rank : model.DegreeRankStructure r
  complexity : rank.ComplexityLE p
  orbit : A → model.filtration.realification.PolynomialOrbit (fun _ : Unit => 1)
  normalized : ∀ a, model.filtration.realification.polynomialOrbitEval (fun _ => 1) 0 (orbit a) = 1
  outputDim : ℕ
  output_pos : 0 < outputDim
  output_bound : (outputDim : ℝ) ≤ Real.exp p
  vertical : model.UnitVerticalObservable (rank.realSubgroup s r) (Fin outputDim) p

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff

namespace NativeDegreeRankFamily

variable {s r : ℕ} {A : Type*} {p q : ℝ} (W : NativeDegreeRankFamily s r A p)

noncomputable def eval (i : Fin W.outputDim) (a : A) (n : ℤ) : ℂ :=
  W.vertical.observable i (QuotientGroup.mk
    (W.model.filtration.realification.polynomialOrbitEval (fun _ => 1) (fun _ => n) (W.orbit a)))

noncomputable def evalCyclic (N : ℕ) [NeZero N] (i : Fin W.outputDim) (a : A) (n : ZMod N) : ℂ :=
  W.eval i a (n.val : ℤ)

theorem unit_eval (a : A) (n : ℤ) : ∑ i, ‖W.eval i a n‖ ^ 2 = 1 := W.vertical.unit _

theorem norm_eval (i : Fin W.outputDim) (a : A) (n : ℤ) : ‖W.eval i a n‖ ≤ 1 := W.vertical.norm i _

theorem orbit_rank_normalized (a : A) :
    W.rank.filtration.realification.associatedDegree.polynomialOrbitEval (fun _ : Unit => 1) 0
      (W.rank.orbitEquiv (fun _ : Unit => 1) (W.orbit a)) = 1 := by
  rw [W.rank.orbitEquiv_eval]
  exact W.normalized a

noncomputable def mono (hpq : p ≤ q) : NativeDegreeRankFamily s r A q :=
  { W with
    complexity := W.complexity.mono W.rank hpq
    output_bound := W.output_bound.trans (Real.exp_le_exp.mpr hpq)
    vertical := W.vertical.mono hpq }

theorem mono_eval (hpq : p ≤ q) (i : Fin W.outputDim) (a : A) (n : ℤ) :
    (W.mono hpq).eval i a n = W.eval i a n := rfl

end NativeDegreeRankFamily

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeOptionFixedSourceQuotientMarkStrong
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module
open scoped TensorProduct NNReal

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}

structure AdaptedModelData (D : RationalFilteredNilmanifold L s d) where
  basis : Basis (Fin (finrank ℚ L)) ℚ L
  weight : Fin (finrank ℚ L) → ℕ
  layers : ∀ j, D.filtration.layer j = Submodule.span ℚ (basis '' {i | j ≤ weight i})
  grid : ℕ
  grid_pos : 0 < grid
  inner : scaledIntegerGrid grid ⊆ bchSubgroupCoordinates basis D.lattice
  outer : bchSubgroupCoordinates basis D.lattice ⊆ denominatorGrid grid

namespace AdaptedModelData

variable {D : RationalFilteredNilmanifold L s d}

noncomputable def model (F : D.AdaptedModelData) : RationalFilteredNilmanifold L s (finrank ℚ L) :=
  D.filtration.ofAdaptedBasis F.basis F.weight F.layers D.lattice F.grid F.grid_pos F.inner F.outer

theorem model_layers (F : D.AdaptedModelData) (j : ℕ) :
    F.model.filtration.layer j = Submodule.span ℚ (F.model.basis '' {i | j ≤ F.weight i}) := F.layers j

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem original_dist_le (F : D.AdaptedModelData) (H : ℕ)
    (hH : ∀ i j, RationalHeightLE (D.basis.repr (F.basis i) j) H) (x y : D.Space) :
    @dist D.Space D.metricSpace.toDist x y ≤
      coordinateLipschitzBound d (finrank ℚ L) H * @dist F.model.Space F.model.metricSpace.toDist x y := by
  have hreal (j i) : |(D.basis.baseChange ℝ).repr ((F.basis.baseChange ℝ) i) j| ≤ (H : ℝ≥0) := by
    rw [Basis.baseChange_apply, Basis.baseChange_repr_tmul]
    simpa only [Rat.smul_def, mul_one, NNReal.coe_natCast] using (hH i j).abs_real_le
  have h := NilpotentLieBCHGroup.basisQuotientDist_change_le
    (F.basis.baseChange ℝ) (D.basis.baseChange ℝ) D.realLattice
    D.realLattice_closed_discrete.1 H hreal x y
  simp only [Fintype.card_fin] at h
  convert h using 1 <;> rfl

end AdaptedModelData

theorem exists_adapted_model_data (D : RationalFilteredNilmanifold L s d)
    {p : ℝ} (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p) :
    ∃ F : D.AdaptedModelData, F.model.GeometryComplexityLE ((p + 3) ^ 11) ∧
      ∀ i j, rationalLogHeight (D.basis.repr (F.basis i) j) ≤ p + 1 := by
  obtain ⟨b, w, N, _, _, hlayers, hb, _, hc, hN, hNp, hin, hout⟩ :=
    D.exists_controlled_adapted_basis hp hD
  let F : D.AdaptedModelData := ⟨b, w, hlayers, N, hN, hin, hout⟩
  have hp1 : 1 ≤ p + 3 := by linarith
  have hpow : p ≤ (p + 3) ^ 11 := by
    calc
      p ≤ p + 3 := by linarith
      _ = (p + 3) ^ 1 := (pow_one _).symm
      _ ≤ (p + 3) ^ 11 := pow_le_pow_right₀ hp1 (by decide)
  have hdim : (finrank ℚ L : ℝ) ≤ (p + 3) ^ 11 := by
    simpa only [finrank_eq_card_basis D.basis, Fintype.card_fin] using hD.1.trans hpow
  refine ⟨F, ?_, hb⟩
  exact D.filtration.ofAdaptedBasis_geometry b w hlayers D.lattice N hN hin hout
    (by positivity) hdim
    (hNp.trans (Real.exp_le_exp.mpr (pow_le_pow_right₀ hp1 (by decide : 9 ≤ 11)))) hc

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module

theorem exists_prescribed_adapted_model {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s d n : ℕ} (D : RationalFilteredNilmanifold L s d)
    (b : Basis (Fin n) ℚ L) (ω : Fin n → ℕ)
    (hF : ∀ k, D.filtration.layer k = Submodule.span ℚ (b '' {i | k ≤ ω i}))
    {p : ℝ} (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p)
    (hb : ∀ i j, rationalLogHeight (D.basis.repr (b i) j) ≤ p + 1) :
    ∃ (M : ℕ) (hM : 0 < M)
      (hin : scaledIntegerGrid M ⊆ bchSubgroupCoordinates b D.lattice)
      (hout : bchSubgroupCoordinates b D.lattice ⊆ denominatorGrid M),
      (D.filtration.ofAdaptedBasis b ω hF D.lattice M hM hin hout).GeometryComplexityLE
        ((p + 4) ^ 11) := by
  obtain ⟨hdim, _hinverse, hstructure⟩ := D.basis_geometry_of_forward_height b hp hD hb
  let H := ⌈Real.exp (p + 1)⌉₊
  have hH : 1 ≤ H := one_le_ceil_exp (p + 1)
  have hHp : (H : ℝ) ≤ Real.exp (p + 2) := by
    simpa only [show p + 1 + 1 = p + 2 by ring] using
      ceil_exp_le_exp_add_one (by linarith : 0 ≤ p + 1)
  have hentries : ∀ i j, RationalHeightLE (D.basis.repr (b i) j) H :=
    fun i j => rationalHeightLE_ceil_exp (hb i j)
  have hd : (Fintype.card (Fin d) : ℝ) ≤ p + 2 := by
    simpa only [Fintype.card_fin] using hD.1.trans (show p ≤ p + 2 by linarith)
  obtain ⟨M, hM, hMp, hin, hout⟩ := exists_basis_change_grid_exp_bound D.basis b D.lattice
    hH D.grid_pos hentries D.inner_grid D.outer_grid (by linarith : 0 ≤ p + 2) hd
    (hdim.trans (by linarith)) hHp (hD.2.1.trans (Real.exp_le_exp.mpr (by linarith)))
  have hbase : 1 ≤ p + 4 := by linarith
  have hpbig : p ≤ (p + 4) ^ 11 := by
    apply (show p ≤ p + 4 by linarith).trans
    simpa only [pow_one] using pow_le_pow_right₀ hbase (by decide : 1 ≤ 11)
  have hgrid : (M : ℝ) ≤ Real.exp ((p + 4) ^ 11) := by
    have hsmall : (M : ℝ) ≤ Real.exp ((p + 4) ^ 9) := by
      simpa only [show p + 2 + 2 = p + 4 by ring] using hMp
    exact hsmall.trans (Real.exp_le_exp.mpr (pow_le_pow_right₀ hbase (by decide : 9 ≤ 11)))
  refine ⟨M, hM, hin, hout, ?_⟩
  exact D.filtration.ofAdaptedBasis_geometry b ω hF D.lattice M hM hin hout
    (by positivity) (by simpa only [Fintype.card_fin] using hdim.trans hpbig) hgrid hstructure

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s t d e : ℕ}

structure AdaptedMapGeometryData (D : RationalFilteredNilmanifold L s d)
    (E : RationalFilteredNilmanifold M t e) (φ : L →ₗ⁅ℚ⁆ M) (p q : ℝ) where
  source : D.AdaptedModelData
  target : E.AdaptedModelData
  budget_nonneg : 0 ≤ q
  forward_budget : p + 1 ≤ q
  source_dimension : (finrank ℚ L : ℝ) ≤ p
  target_dimension : (finrank ℚ M : ℝ) ≤ p
  source_geometry : source.model.GeometryComplexityLE q
  target_geometry : target.model.GeometryComplexityLE q
  source_forward : ∀ i j, rationalLogHeight (D.basis.repr (source.basis i) j) ≤ p + 1
  target_forward : ∀ i j, rationalLogHeight (E.basis.repr (target.basis i) j) ≤ p + 1
  source_inverse : ∀ i j, rationalLogHeight (source.basis.repr (D.basis i) j) ≤ q
  target_inverse : ∀ i j, rationalLogHeight (target.basis.repr (E.basis i) j) ≤ q
  source_structure : ∀ i j k,
    rationalLogHeight (source.basis.repr ⁅source.basis i, source.basis j⁆ k) ≤ q
  target_structure : ∀ i j k,
    rationalLogHeight (target.basis.repr ⁅target.basis i, target.basis j⁆ k) ≤ q
  entries_height : ℕ
  entries_height_pos : 0 < entries_height
  entries_bound : (entries_height : ℝ) ≤ Real.exp q
  entries : ∀ i j,
    RationalHeightLE (target.basis.repr (φ (source.basis j)) i) entries_height
  entries_logHeight : ∀ i j,
    rationalLogHeight (target.basis.repr (φ (source.basis j)) i) ≤ q

theorem exists_native_adapted_map_geometry :
    ∃ C : ℕ, 2 ≤ C ∧
      ∀ {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
        {s t d e : ℕ} (D : RationalFilteredNilmanifold L s d)
        (E : RationalFilteredNilmanifold M t e) (φ : L →ₗ⁅ℚ⁆ M) {p : ℝ},
        0 ≤ p → D.GeometryComplexityLE p → E.GeometryComplexityLE p →
        (∀ i j, rationalLogHeight (E.basis.repr (φ (D.basis i)) j) ≤ p) →
        Nonempty (D.AdaptedMapGeometryData E φ p ((p + 2) ^ C)) := by
  obtain ⟨C, hC, hbudget⟩ := exists_adaptedMapGeometryBudget_fixed_power
  refine ⟨C, hC, ?_⟩
  intro L M _ _ _ _ s t d e D E φ p hp hD hE hφ
  obtain ⟨source, hsource, hsourceForward⟩ := D.exists_adapted_model_data hp hD
  obtain ⟨target, htarget, htargetForward⟩ := E.exists_adapted_model_data hp hE
  obtain ⟨hsourceDim, hsourceInverse, _⟩ :=
    D.basis_geometry_of_forward_height source.basis hp hD hsourceForward
  obtain ⟨htargetDim, htargetInverse, _⟩ :=
    E.basis_geometry_of_forward_height target.basis hp hE htargetForward
  have hp1 : 0 ≤ p + 1 := by linarith
  have hmap := D.markedMap_basisChange_logHeight E source.basis target.basis φ.toLinearMap
    hp1 (hD.mono D (by linarith)) (hE.mono E (by linarith))
    hsourceForward htargetForward (fun i j => (hφ i j).trans (by linarith))
  let r := adaptedMapGeometryBudget p
  have hr : 0 ≤ r := adaptedMapGeometryBudget_nonneg hp
  have hgeomr : (p + 3) ^ 11 ≤ r := adaptedMapGeometryBudget_geometry hp
  have hinverser : (p + 4) ^ 5 ≤ r := by
    have hpow : (p + 4) ^ 5 ≤ (p + 4) ^ 11 :=
      pow_le_pow_right₀ (by linarith) (by decide)
    exact hpow.trans (adaptedMapGeometryBudget_inverse hp)
  have hmapr : adaptedMarkedMapHeightBudget (p + 1) ≤ r :=
    adaptedMapGeometryBudget_markedMap hp
  have hforwardr : p + 1 ≤ r := by
    exact (show p + 1 ≤ p + 2 by linarith).trans (adaptedMapGeometryBudget_parameter hp)
  have hrq : r ≤ (p + 2) ^ C := (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)).trans
    (hbudget p hp)
  have hsourceq := hsource.mono source.model (hgeomr.trans hrq)
  have htargetq := htarget.mono target.model (hgeomr.trans hrq)
  let H := ⌈Real.exp r⌉₊
  refine ⟨{
    source := source
    target := target
    budget_nonneg := hr.trans hrq
    forward_budget := hforwardr.trans hrq
    source_dimension := ?_
    target_dimension := ?_
    source_geometry := hsourceq
    target_geometry := htargetq
    source_forward := hsourceForward
    target_forward := htargetForward
    source_inverse := fun i j => (hsourceInverse i j).trans (hinverser.trans hrq)
    target_inverse := fun i j => (htargetInverse i j).trans (hinverser.trans hrq)
    source_structure := hsourceq.2.2.1
    target_structure := htargetq.2.2.1
    entries_height := H
    entries_height_pos := lt_of_lt_of_le Nat.zero_lt_one (one_le_ceil_exp r)
    entries_bound := (ceil_exp_le_exp_add_one hr).trans (Real.exp_le_exp.mpr (hbudget p hp))
    entries := fun i j => rationalHeightLE_ceil_exp ((hmap j i).trans hmapr)
    entries_logHeight := fun i j => (hmap j i).trans (hmapr.trans hrq)
  }⟩
  · simpa only [Fintype.card_fin] using hsourceDim
  · simpa only [Fintype.card_fin] using htargetDim

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold
open Module

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s t d f : ℕ}

structure FixedSourceAdaptedMarkGeometryData
    (D : RationalFilteredNilmanifold L s d)
    (Fmark : RationalFilteredNilmanifold M t f)
    (source : D.AdaptedModelData) (φ : L →ₗ⁅ℚ⁆ M) (p q : ℝ) where
  target : Fmark.AdaptedModelData
  target_geometry : target.model.GeometryComplexityLE q
  target_dimension : (finrank ℚ M : ℝ) ≤ p
  target_forward : ∀ i j,
    rationalLogHeight (Fmark.basis.repr (target.basis i) j) ≤ p + 1
  target_inverse : ∀ i j,
    rationalLogHeight (target.basis.repr (Fmark.basis i) j) ≤ q
  target_structure : ∀ i j k,
    rationalLogHeight (target.basis.repr ⁅target.basis i, target.basis j⁆ k) ≤ q
  entries_height : ℕ
  entries_height_pos : 0 < entries_height
  entries_bound : (entries_height : ℝ) ≤ Real.exp q
  entries : ∀ i j,
    RationalHeightLE (target.basis.repr (φ (source.basis j)) i) entries_height
  entries_logHeight : ∀ i j,
    rationalLogHeight (target.basis.repr (φ (source.basis j)) i) ≤ q

theorem exists_native_fixedSource_adapted_mark_geometry :
    ∃ C : ℕ, 2 ≤ C ∧
      ∀ {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
        {s t d f : ℕ} (D : RationalFilteredNilmanifold L s d)
        (Fmark : RationalFilteredNilmanifold M t f)
        (source : D.AdaptedModelData) (φ : L →ₗ⁅ℚ⁆ M) {p : ℝ},
        0 ≤ p → D.GeometryComplexityLE p → Fmark.GeometryComplexityLE p →
        (∀ i j, rationalLogHeight (D.basis.repr (source.basis i) j) ≤ p + 1) →
        (∀ i j, rationalLogHeight (Fmark.basis.repr (φ (D.basis i)) j) ≤ p) →
        Nonempty (D.FixedSourceAdaptedMarkGeometryData Fmark source φ p ((p + 2) ^ C)) := by
  obtain ⟨C, hC, hbudget⟩ := exists_adaptedMapGeometryBudget_fixed_power
  refine ⟨C, hC, ?_⟩
  intro L M _ _ _ _ s t d f D Fmark source φ p hp hD hF hsource hφ
  obtain ⟨target, htarget, htargetForward⟩ := Fmark.exists_adapted_model_data hp hF
  obtain ⟨htargetDim, htargetInverse, _⟩ :=
    Fmark.basis_geometry_of_forward_height target.basis hp hF htargetForward
  have hp1 : 0 ≤ p + 1 := by linarith
  have hmap := D.markedMap_basisChange_logHeight Fmark source.basis target.basis φ.toLinearMap
    hp1 (hD.mono D (by linarith)) (hF.mono Fmark (by linarith))
    hsource htargetForward (fun i j => (hφ i j).trans (by linarith))
  let r := adaptedMapGeometryBudget p
  have hr : 0 ≤ r := adaptedMapGeometryBudget_nonneg hp
  have hgeomr : (p + 3) ^ 11 ≤ r := adaptedMapGeometryBudget_geometry hp
  have hinverser : (p + 4) ^ 5 ≤ r :=
    (pow_le_pow_right₀ (by linarith : 1 ≤ p + 4) (by decide : (5 : ℕ) ≤ 11)).trans
      (adaptedMapGeometryBudget_inverse hp)
  have hmapr : adaptedMarkedMapHeightBudget (p + 1) ≤ r :=
    adaptedMapGeometryBudget_markedMap hp
  have hrq : r ≤ (p + 2) ^ C :=
    (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)).trans (hbudget p hp)
  have htargetq := htarget.mono target.model (hgeomr.trans hrq)
  let H := ⌈Real.exp r⌉₊
  exact ⟨{
    target := target
    target_geometry := htargetq
    target_dimension := by simpa only [Fintype.card_fin] using htargetDim
    target_forward := htargetForward
    target_inverse := fun i j => (htargetInverse i j).trans (hinverser.trans hrq)
    target_structure := htargetq.2.2.1
    entries_height := H
    entries_height_pos := lt_of_lt_of_le Nat.zero_lt_one (one_le_ceil_exp r)
    entries_bound := (ceil_exp_le_exp_add_one hr).trans (Real.exp_le_exp.mpr (hbudget p hp))
    entries := fun i j => rationalHeightLE_ceil_exp ((hmap j i).trans hmapr)
    entries_logHeight := fun i j => (hmap j i).trans (hmapr.trans hrq)
  }⟩

end Erdos3.RationalFilteredNilmanifold

end

section

universe u v

namespace Erdos3.RationalFilteredNilmanifold

open Module
open scoped TensorProduct NNReal

variable {ι : Type v} [Fintype ι] {L₀ : Type u} {L : ι → Type u}
    [LieRing L₀] [∀ i, LieRing (L i)] [LieAlgebra ℚ L₀] [∀ i, LieAlgebra ℚ (L i)]
    {s d₀ : ℕ} {d : ι → ℕ}
    (D₀ : RationalFilteredNilmanifold L₀ s d₀)
    (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))
    {P : Type*} (observable : P → D₀.Space → ℂ)

theorem optionOriginalObservable_unit_interval
    (hunit : ∀ a y, (observable a y).im = 0 ∧
      0 ≤ (observable a y).re ∧ (observable a y).re ≤ 1) :
    ∀ a y, (optionOriginalObservable D₀ D observable a y).im = 0 ∧
      0 ≤ (optionOriginalObservable D₀ D observable a y).re ∧
      (optionOriginalObservable D₀ D observable a y).re ≤ 1 := by
  intro a y
  exact hunit a (optionOriginalSpaceProjection D₀ D y)

theorem optionOriginalObservable_member_net (sites : Set P) {n : ℕ}
    (centers : Fin n → {a : P // a ∈ sites}) (η : ℝ)
    (hnet : ∀ a ∈ sites, ∃ i, ∀ y,
      ‖observable a y - observable (centers i).val y‖ ≤ η) :
    ∀ a ∈ sites, ∃ i, ∀ y,
      ‖optionOriginalObservable D₀ D observable a y -
        optionOriginalObservable D₀ D observable (centers i).val y‖ ≤ η := by
  intro a ha
  obtain ⟨i, hi⟩ := hnet a ha
  exact ⟨i, fun y => hi (optionOriginalSpaceProjection D₀ D y)⟩

theorem optionOriginalObservable_member_nets (sites : Set P) (entropy : ℝ → ℝ)
    (hnets : ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ n : ℕ,
      (n : ℝ) ≤ entropy η ∧ ∃ centers : Fin n → {a : P // a ∈ sites},
        ∀ a ∈ sites, ∃ i, ∀ y,
          ‖observable a y - observable (centers i).val y‖ ≤ η) :
    ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ n : ℕ,
      (n : ℝ) ≤ entropy η ∧ ∃ centers : Fin n → {a : P // a ∈ sites},
        ∀ a ∈ sites, ∃ i, ∀ y,
          ‖optionOriginalObservable D₀ D observable a y -
            optionOriginalObservable D₀ D observable (centers i).val y‖ ≤ η := by
  intro η hη hη1
  obtain ⟨n, hn, centers, hnet⟩ := hnets η hη hη1
  exact ⟨n, hn, centers,
    optionOriginalObservable_member_net D₀ D observable sites centers η hnet⟩

theorem optionOriginalObservable_adapted_unit_interval
    (adapted : (optionProduct D₀ D).AdaptedModelData)
    (hunit : ∀ a y, (observable a y).im = 0 ∧
      0 ≤ (observable a y).re ∧ (observable a y).re ≤ 1) :
    ∀ a (y : adapted.model.Space),
      (optionOriginalObservable D₀ D observable a y).im = 0 ∧
      0 ≤ (optionOriginalObservable D₀ D observable a y).re ∧
      (optionOriginalObservable D₀ D observable a y).re ≤ 1 :=
  optionOriginalObservable_unit_interval D₀ D observable hunit

theorem optionOriginalObservable_adapted_member_nets
    (adapted : (optionProduct D₀ D).AdaptedModelData)
    (sites : Set P) (entropy : ℝ → ℝ)
    (hnets : ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ n : ℕ,
      (n : ℝ) ≤ entropy η ∧ ∃ centers : Fin n → {a : P // a ∈ sites},
        ∀ a ∈ sites, ∃ i, ∀ y,
          ‖observable a y - observable (centers i).val y‖ ≤ η) :
    ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ n : ℕ,
      (n : ℝ) ≤ entropy η ∧ ∃ centers : Fin n → {a : P // a ∈ sites},
        ∀ a ∈ sites, ∃ i, ∀ y : adapted.model.Space,
          ‖optionOriginalObservable D₀ D observable a y -
            optionOriginalObservable D₀ D observable (centers i).val y‖ ≤ η :=
  optionOriginalObservable_member_nets D₀ D observable sites entropy hnets

noncomputable def optionOriginalAdaptedLipschitzBound (ℓ : ℝ≥0) (H : ℕ) : ℝ≥0 :=
  ℓ * coordinateLipschitzBound d₀
      (Fintype.card (Σ i : Option ι, Fin (optionDimension d₀ d i))) 1 *
    coordinateLipschitzBound
      (Fintype.card (Σ i : Option ι, Fin (optionDimension d₀ d i)))
      (finrank ℚ (∀ i : Option ι, optionLieSpace L₀ L i)) H

include D₀ D in

theorem optionOriginalAdaptedLipschitzBound_le_exp (ℓ : ℝ≥0) (H : ℕ)
    {p : ℝ} (hp : 0 ≤ p) (hℓ : (ℓ : ℝ) ≤ Real.exp p)
    (hd₀ : (d₀ : ℝ) ≤ p)
    (htotal : (Fintype.card (Σ i : Option ι, Fin (optionDimension d₀ d i)) : ℝ) ≤ p)
    (hH : (H : ℝ) ≤ Real.exp p) :
    (optionOriginalAdaptedLipschitzBound (L₀ := L₀) (L := L)
      (d₀ := d₀) (d := d) ℓ H : ℝ) ≤ Real.exp (p + 2 * (p + 2) ^ 2) := by
  have hfin : (finrank ℚ (∀ i : Option ι, optionLieSpace L₀ L i) : ℝ) ≤ p := by
    simpa only [finrank_eq_card_basis (optionProduct D₀ D).basis, Fintype.card_fin] using htotal
  have hproj := coordinateLipschitzBound_le_exp d₀
    (Fintype.card (Σ i : Option ι, Fin (optionDimension d₀ d i))) 1 hp hd₀ htotal
    (by simpa only [NNReal.coe_one] using Real.one_le_exp_iff.mpr hp)
  have hbase := coordinateLipschitzBound_le_exp
    (Fintype.card (Σ i : Option ι, Fin (optionDimension d₀ d i)))
    (finrank ℚ (∀ i : Option ι, optionLieSpace L₀ L i)) H hp htotal hfin hH
  calc
    _ ≤ Real.exp p * Real.exp ((p + 2) ^ 2) * Real.exp ((p + 2) ^ 2) := by
      exact mul_le_mul (mul_le_mul hℓ hproj (NNReal.coe_nonneg _) (Real.exp_pos _).le)
        hbase (NNReal.coe_nonneg _) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

section Metric

variable [TopologicalSpace (ℝ ⊗[ℚ] L₀)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L₀)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L₀)] [T2Space (ℝ ⊗[ℚ] L₀)]
    [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
    [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
    [TopologicalSpace (ℝ ⊗[ℚ] (∀ i : Option ι, optionLieSpace L₀ L i))]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i : Option ι, optionLieSpace L₀ L i))]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i : Option ι, optionLieSpace L₀ L i))]
    [T2Space (ℝ ⊗[ℚ] (∀ i : Option ι, optionLieSpace L₀ L i))]

theorem optionOriginalObservable_lipschitz (ℓ : ℝ≥0)
    (hLip : ∀ a, letI := D₀.metricSpace; LipschitzWith ℓ (observable a)) :
    ∀ a, letI := (optionProduct D₀ D).metricSpace
      LipschitzWith (ℓ * coordinateLipschitzBound d₀
        (Fintype.card (Σ i : Option ι, Fin (optionDimension d₀ d i))) 1)
        (optionOriginalObservable D₀ D observable a) := by
  intro a
  let := D₀.metricSpace
  let := (optionProduct D₀ D).metricSpace
  exact (hLip a).comp (optionOriginalSpaceProjection_lipschitz D₀ D)

theorem optionOriginalObservable_adapted_lipschitz
    (adapted : (optionProduct D₀ D).AdaptedModelData) (ℓ : ℝ≥0) (H : ℕ)
    (hH : ∀ i j, RationalHeightLE ((optionProduct D₀ D).basis.repr (adapted.basis i) j) H)
    (hLip : ∀ a, letI := D₀.metricSpace; LipschitzWith ℓ (observable a)) :
    ∀ a, letI := adapted.model.metricSpace
      LipschitzWith (optionOriginalAdaptedLipschitzBound (L₀ := L₀) (L := L)
        (d₀ := d₀) (d := d) ℓ H)
        (fun y : adapted.model.Space => optionOriginalObservable D₀ D observable a y) := by
  intro a
  let := adapted.model.metricSpace
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have horiginal := optionOriginalObservable_lipschitz D₀ D observable ℓ hLip a
  have hd : dist (optionOriginalObservable D₀ D observable a x)
      (optionOriginalObservable D₀ D observable a y) ≤
      ↑(ℓ * coordinateLipschitzBound d₀
        (Fintype.card (Σ i : Option ι, Fin (optionDimension d₀ d i))) 1) *
        @dist (optionProduct D₀ D).Space (optionProduct D₀ D).metricSpace.toDist x y := by
    let := (optionProduct D₀ D).metricSpace
    exact horiginal.dist_le_mul x y
  have hchange := adapted.original_dist_le H hH x y
  calc
    dist (optionOriginalObservable D₀ D observable a x)
        (optionOriginalObservable D₀ D observable a y) ≤
        ↑(ℓ * coordinateLipschitzBound d₀
          (Fintype.card (Σ i : Option ι, Fin (optionDimension d₀ d i))) 1) *
          @dist (optionProduct D₀ D).Space (optionProduct D₀ D).metricSpace.toDist x y := hd
    _ ≤ ↑(ℓ * coordinateLipschitzBound d₀
          (Fintype.card (Σ i : Option ι, Fin (optionDimension d₀ d i))) 1) *
        (coordinateLipschitzBound
          (Fintype.card (Σ i : Option ι, Fin (optionDimension d₀ d i)))
          (finrank ℚ (∀ i : Option ι, optionLieSpace L₀ L i)) H * dist x y) :=
      mul_le_mul_of_nonneg_left hchange (NNReal.coe_nonneg _)
    _ = _ := by simp only [optionOriginalAdaptedLipschitzBound, NNReal.coe_mul]; ring

theorem optionOriginalObservable_adapted_lipschitz_of_logHeight
    (adapted : (optionProduct D₀ D).AdaptedModelData) (ℓ : ℝ≥0) (height : ℝ)
    (hheight : ∀ i j,
      rationalLogHeight ((optionProduct D₀ D).basis.repr (adapted.basis i) j) ≤ height)
    (hLip : ∀ a, letI := D₀.metricSpace; LipschitzWith ℓ (observable a)) :
    ∀ a, letI := adapted.model.metricSpace
      LipschitzWith (optionOriginalAdaptedLipschitzBound (L₀ := L₀) (L := L)
        (d₀ := d₀) (d := d) ℓ ⌈Real.exp height⌉₊)
        (fun y : adapted.model.Space => optionOriginalObservable D₀ D observable a y) :=
  optionOriginalObservable_adapted_lipschitz D₀ D observable adapted ℓ
    ⌈Real.exp height⌉₊ (fun i j => rationalHeightLE_ceil_exp (hheight i j)) hLip

end Metric

end Erdos3.RationalFilteredNilmanifold

end

section

universe u v

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieFiltration

noncomputable def nativeOptionFixedSourceMarkExponent : ℕ :=
  Classical.choose exists_native_fixedSource_adapted_mark_geometry.{u, v}

theorem nativeOptionFixedSourceMarkExponent_ge_two :
    2 ≤ nativeOptionFixedSourceMarkExponent.{u, v} :=
  (Classical.choose_spec exists_native_fixedSource_adapted_mark_geometry.{u, v}).1

noncomputable def nativeOptionFixedSourceQuotientMarkInput (p : ℝ) : ℝ :=
  (p + 3) ^ 2 + quotientInducedMarkHeightBudget p

theorem nativeOptionFixedSourceQuotientMarkInput_bounds {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ nativeOptionFixedSourceQuotientMarkInput p ∧
    (p + 3) ^ 2 ≤ nativeOptionFixedSourceQuotientMarkInput p ∧
    quotientInducedMarkHeightBudget p ≤ nativeOptionFixedSourceQuotientMarkInput p := by
  have hinduced : 0 ≤ quotientInducedMarkHeightBudget p := by
    unfold quotientInducedMarkHeightBudget
    positivity
  have hjoint : 0 ≤ (p + 3) ^ 2 := sq_nonneg _
  dsimp [nativeOptionFixedSourceQuotientMarkInput]
  constructor
  · exact add_nonneg hjoint hinduced
  constructor <;> linarith

variable {Pivot : Type v} [Fintype Pivot]
    {L M : Type u} {Partner : Pivot → Type u}
    [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    [∀ a, LieRing (Partner a)] [∀ a, LieAlgebra ℚ (Partner a)]
    {s d f dQ : ℕ} {dp : Pivot → ℕ}
    (D : RationalFilteredNilmanifold L s d)
    (Mmark : RationalFilteredNilmanifold M s f)
    (ideal : LieIdeal ℚ L)
    (hkill : D.filtration.layer (s + 1) ≤ ideal.toSubmodule)
    (Q : RationalFilteredNilmanifold (L ⧸ ideal) s dQ)
    (hQ : Q.filtration = D.filtration.quotientLie ideal hkill)
    (atoms : ∀ a, RationalFilteredNilmanifold (Partner a) s (dp a))
    (φ : L →ₗ⁅ℚ⁆ M) (hker : ∀ x ∈ ideal, φ x = 0)
    (hφ : ∀ k, ∀ x ∈ D.filtration.layer k, φ x ∈ Mmark.filtration.layer k)
    (source : (optionProduct Q atoms).AdaptedModelData)

include hQ hφ in

theorem nativeOptionFixedSourceQuotientMark_mem_layer
    (k : ℕ) (x : ∀ i : Option Pivot, optionLieSpace (L ⧸ ideal) Partner i)
    (hx : x ∈ source.model.filtration.layer k) :
    optionMarkedLieMap (L := Partner) (quotientInducedMark ideal φ hker) x ∈
      (NilpotentLieFiltration.pi
        (optionFiltrations Mmark.filtration (fun a => (atoms a).filtration))).layer k := by
  have hinduced : ∀ k, ∀ y ∈ Q.filtration.layer k,
      quotientInducedMark ideal φ hker y ∈ Mmark.filtration.layer k := by
    intro k y hy
    rw [hQ] at hy
    exact D.filtration.quotientInducedMark_mem_layer Mmark.filtration
      ideal hkill φ hker hφ k y hy
  have hfiltration : (fun i => (optionFactors Q atoms i).filtration) =
      optionFiltrations Q.filtration (fun a => (atoms a).filtration) := by
    funext i
    cases i <;> rfl
  change x ∈ (NilpotentLieFiltration.pi (fun i => (optionFactors Q atoms i).filtration)).layer k at hx
  rw [hfiltration] at hx
  exact optionMarkedLieMap_mem_layer Q.filtration Mmark.filtration
    (fun a => (atoms a).filtration) (quotientInducedMark ideal φ hker) hinduced k x hx

include hQ hφ in

theorem exists_nativeOptionFixedSourceQuotientMarkGeometry
    {p : ℝ} (hp : 0 ≤ p)
    (hD : D.GeometryComplexityLE p) (hMmark : Mmark.GeometryComplexityLE p)
    (hQgeometry : Q.GeometryComplexityLE p)
    (hAtoms : ∀ a, (atoms a).GeometryComplexityLE p)
    (hPivot : (Fintype.card Pivot : ℝ) ≤ p)
    (hprojection : ∀ i j, rationalLogHeight
      (Q.basis.repr (lieQuotientMap ideal (D.basis j)) i) ≤ p)
    (hmark : ∀ i j, rationalLogHeight (Mmark.basis.repr (φ (D.basis j)) i) ≤ p)
    (hsource : ∀ i j, rationalLogHeight
      ((optionProduct Q atoms).basis.repr (source.basis i) j) ≤ (p + 3) ^ 2 + 1) :
    ∃ markGeometry : (optionProduct Q atoms).FixedSourceAdaptedMarkGeometryData
        (optionProduct Mmark atoms) source
        (optionMarkedLieMap (L := Partner) (quotientInducedMark ideal φ hker))
        (nativeOptionFixedSourceQuotientMarkInput p)
        ((nativeOptionFixedSourceQuotientMarkInput p + 2) ^ nativeOptionFixedSourceMarkExponent.{max u v, max u v}),
      markGeometry.target.model.filtration =
        NilpotentLieFiltration.pi
          (optionFiltrations Mmark.filtration (fun a => (atoms a).filtration)) ∧
      ∀ k, ∀ x ∈ source.model.filtration.layer k,
        optionMarkedLieMap (L := Partner) (quotientInducedMark ideal φ hker) x ∈
          markGeometry.target.model.filtration.layer k := by
  have hinput := nativeOptionFixedSourceQuotientMarkInput_bounds hp
  have hinduced := D.quotientInducedMark_native_logHeight Mmark ideal Q φ hker
    hp hD hQgeometry hprojection hmark
  have hinduced0 : 0 ≤ quotientInducedMarkHeightBudget p := by
    unfold quotientInducedMarkHeightBudget
    positivity
  have hoption := optionMarkedLieMap_native_logHeight Q Mmark atoms
    (quotientInducedMark ideal φ hker) hinduced0 hinduced
  have hsourceGeo := optionProduct_geometry Q atoms hp hPivot hQgeometry hAtoms
  have htargetGeo := optionProduct_geometry Mmark atoms hp hPivot hMmark hAtoms
  obtain ⟨markGeometry⟩ :=
    (Classical.choose_spec exists_native_fixedSource_adapted_mark_geometry.{max u v, max u v}).2
      (optionProduct Q atoms) (optionProduct Mmark atoms) source
      (optionMarkedLieMap (L := Partner) (quotientInducedMark ideal φ hker))
      hinput.1
      (hsourceGeo.mono (optionProduct Q atoms) hinput.2.1)
      (htargetGeo.mono (optionProduct Mmark atoms) hinput.2.1)
      (fun i j => (hsource i j).trans (by linarith only [hinput.2.1]))
      (fun i j => (hoption j i).trans hinput.2.2)
  have hMark : markGeometry.target.model.filtration =
      NilpotentLieFiltration.pi
        (optionFiltrations Mmark.filtration (fun a => (atoms a).filtration)) := by
    change NilpotentLieFiltration.pi (fun i => (optionFactors Mmark atoms i).filtration) = _
    congr 1
    funext i
    cases i <;> rfl
  refine ⟨markGeometry, hMark, ?_⟩
  intro k x hx
  rw [hMark]
  exact D.nativeOptionFixedSourceQuotientMark_mem_layer Mmark ideal hkill Q hQ
    atoms φ hker hφ source k x hx

theorem optionAdaptedModel_layers
    (target : (optionProduct Mmark atoms).AdaptedModelData) (k : ℕ) :
    (NilpotentLieFiltration.pi
      (optionFiltrations Mmark.filtration (fun a => (atoms a).filtration))).layer k =
      Submodule.span ℚ (target.basis '' {i | k ≤ target.weight i}) := by
  have hfiltration : (fun i => (optionFactors Mmark atoms i).filtration) =
      optionFiltrations Mmark.filtration (fun a => (atoms a).filtration) := by
    funext i
    cases i <;> rfl
  have hlayers := target.layers k
  change (NilpotentLieFiltration.pi (fun i => (optionFactors Mmark atoms i).filtration)).layer k =
    Submodule.span ℚ (target.basis '' {i | k ≤ target.weight i}) at hlayers
  rw [hfiltration] at hlayers
  exact hlayers

end Erdos3.RationalFilteredNilmanifold

end

section

universe u v

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieFiltration

variable {Pivot : Type v} [Fintype Pivot]
    {L M : Type u} {Partner : Pivot → Type u}
    [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    [∀ a, LieRing (Partner a)] [∀ a, LieAlgebra ℚ (Partner a)]
    {s d f dQ : ℕ} {dp : Pivot → ℕ}
    (D : RationalFilteredNilmanifold L s d)
    (Mmark : RationalFilteredNilmanifold M s f)
    (ideal : LieIdeal ℚ L)
    (hkill : D.filtration.layer (s + 1) ≤ ideal.toSubmodule)
    (Q : RationalFilteredNilmanifold (L ⧸ ideal) s dQ)
    (hQ : Q.filtration = D.filtration.quotientLie ideal hkill)
    (atoms : ∀ a, RationalFilteredNilmanifold (Partner a) s (dp a))
    (φ : L →ₗ⁅ℚ⁆ M) (hker : ∀ x ∈ ideal, φ x = 0)
    (source : (optionProduct Q atoms).AdaptedModelData)
    (hsurj : ∀ k, ∀ y ∈ Mmark.filtration.layer k,
      ∃ x ∈ D.filtration.layer k, φ x = y)

include hQ hsurj in

theorem nativeOptionFixedSourceQuotientMark_layer_surjective
    (k : ℕ) (y : ∀ i : Option Pivot, optionLieSpace M Partner i)
    (hy : y ∈ (NilpotentLieFiltration.pi
      (optionFiltrations Mmark.filtration (fun a => (atoms a).filtration))).layer k) :
    ∃ x ∈ source.model.filtration.layer k,
      optionMarkedLieMap (L := Partner) (quotientInducedMark ideal φ hker) x = y := by
  have hcoord := (mem_pi_layer
    (optionFiltrations Mmark.filtration (fun a => (atoms a).filtration)) k y).mp hy
  obtain ⟨x₀, hx₀, hxy₀⟩ := hsurj k (y none) (hcoord none)
  let x : ∀ i : Option Pivot, optionLieSpace (L ⧸ ideal) Partner i
    | none => lieQuotientMap ideal x₀
    | some a => y (some a)
  refine ⟨x, ?_, ?_⟩
  · change x ∈ (NilpotentLieFiltration.pi
      (fun i => (optionFactors Q atoms i).filtration)).layer k
    apply (mem_pi_layer (fun i => (optionFactors Q atoms i).filtration) k x).mpr
    intro i
    cases i with
    | none =>
      change lieQuotientMap ideal x₀ ∈ Q.filtration.layer k
      rw [hQ]
      exact ⟨x₀, hx₀, rfl⟩
    | some a => exact hcoord (some a)
  · funext i
    cases i with
    | none => exact hxy₀
    | some a => rfl

include hQ hsurj in

theorem nativeOptionFixedSourceQuotientMark_adaptedTarget_layer_surjective
    (target : (optionProduct Mmark atoms).AdaptedModelData)
    (k : ℕ) (y : ∀ i : Option Pivot, optionLieSpace M Partner i)
    (hy : y ∈ target.model.filtration.layer k) :
    ∃ x ∈ source.model.filtration.layer k,
      optionMarkedLieMap (L := Partner) (quotientInducedMark ideal φ hker) x = y := by
  have htarget : target.model.filtration = NilpotentLieFiltration.pi
      (optionFiltrations Mmark.filtration (fun a => (atoms a).filtration)) := by
    change NilpotentLieFiltration.pi (fun i => (optionFactors Mmark atoms i).filtration) = _
    congr 1
    funext i
    cases i <;> rfl
  rw [htarget] at hy
  exact D.nativeOptionFixedSourceQuotientMark_layer_surjective Mmark ideal hkill Q hQ
    atoms φ hker source hsurj k y hy

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.LocalNiltestFixedNativePartners
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open scoped TensorProduct

variable {L σ τ : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ} {v : τ → ℕ}

noncomputable def withOrbit (T : D.Niltest w)
    (g : D.filtration.realification.PolynomialOrbit v) : D.Niltest v where
  orbit := g
  observable := T.observable
  normBound := T.normBound
  lipBound := T.lipBound
  norm_le := T.norm_le
  lipschitz := T.lipschitz

theorem withOrbit_complexity (T : D.Niltest w)
    (g : D.filtration.realification.PolynomialOrbit v) (p : ℝ) :
    (T.withOrbit g).ComplexityLE p ↔ T.ComplexityLE p := Iff.rfl

theorem withOrbit_eval (T : D.Niltest w)
    (g : D.filtration.realification.PolynomialOrbit v) (x : τ → ℤ) :
    (T.withOrbit g).eval x = T.observable
      (QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval v x g)) := rfl

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {L σ : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (w : σ → ℕ)

noncomputable def constantGroupOrbit (g : F.Group) : F.PolynomialOrbit w :=
  polynomialOrbitOfLog (monomial (R := ℚ) 0 g.coord)
    ((F.mem_adaptedSubmodule w _).mp
      (F.monomial_mem_adaptedSubmodule w 0 (by
        simp only [map_zero]
        exact F.antitone (Nat.zero_le 1) (by simp [F.one_eq_top]))))

@[simp] theorem polynomialOrbitEval_constantGroupOrbit (g : F.Group) (x : σ → ℤ) :
    F.polynomialOrbitEval w x (F.constantGroupOrbit w g) = g := by
  apply NilpotentLieBCHGroup.ext
  simp [polynomialOrbitEval_coord, constantGroupOrbit, eval_monomial]

end Erdos3.NilpotentLieFiltration

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open scoped TensorProduct

variable {L σ τ : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ} {v : τ → ℕ}

noncomputable def withLeftTranslatedOrbit (T : D.Niltest w) (g : D.RealGroup)
    (orbit : D.filtration.realification.PolynomialOrbit v) : D.Niltest v :=
  T.withOrbit (D.filtration.realification.constantGroupOrbit v g * orbit)

@[simp] theorem withLeftTranslatedOrbit_observable (T : D.Niltest w) (g : D.RealGroup)
    (orbit : D.filtration.realification.PolynomialOrbit v) :
    (T.withLeftTranslatedOrbit g orbit).observable = T.observable := rfl

@[simp] theorem withLeftTranslatedOrbit_complexity (T : D.Niltest w) (g : D.RealGroup)
    (orbit : D.filtration.realification.PolynomialOrbit v) (p : ℝ) :
    (T.withLeftTranslatedOrbit g orbit).ComplexityLE p ↔ T.ComplexityLE p := Iff.rfl

@[simp] theorem withLeftTranslatedOrbit_eval (T : D.Niltest w) (g : D.RealGroup)
    (orbit : D.filtration.realification.PolynomialOrbit v) (x : τ → ℤ) :
    (T.withLeftTranslatedOrbit g orbit).eval x = T.observable
      (g • QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval v x orbit)) := by
  rw [withLeftTranslatedOrbit, withOrbit_eval, map_mul,
    NilpotentLieFiltration.polynomialOrbitEval_constantGroupOrbit]
  rfl

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open scoped TensorProduct

variable {L X Y Ω T : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L 0 d} {w : Y → ℕ}

theorem exists_step_zero_ambient_realization (reference : D.Niltest w)
    (localTests : Ω → D.Niltest w)
    (hcommon : ∀ a, (localTests a).observable = reference.observable)
    {p : ℝ} (hcomplexity : reference.ComplexityLE p)
    (hunit : reference.UnitIntervalValued) :
    ∃ ambient : D.Niltest (fun _ : X => 1),
      ambient.observable = reference.observable ∧ ambient.UnitIntervalValued ∧
      ambient.ComplexityLE p ∧
      ∀ a x y, ambient.eval x = (localTests a).eval y := by
  refine ⟨reference.withOrbit 1, rfl, hunit, hcomplexity, ?_⟩
  intro a x y
  rw [eval_step_zero, eval_step_zero, hcommon]
  rfl

theorem exists_step_zero_ambient_realization_preserving_scores
    [Fintype Ω] [Fintype T]
    (reference : D.Niltest w) (localTests : Ω → D.Niltest w)
    (hcommon : ∀ a, (localTests a).observable = reference.observable)
    {p : ℝ} (hcomplexity : reference.ComplexityLE p)
    (hunit : reference.UnitIntervalValued)
    (outer : FiniteProbabilityWeights Ω) (productive retained : Finset Ω)
    (localLaw : Ω → FiniteProbabilityWeights T)
    (localPoint : Ω → T → Y → ℤ) (physical : Ω → T → X → ℤ)
    (score : Ω → T → ℝ) (massThreshold correlationThreshold : ℝ)
    (hretained : retained ⊆ productive) (hmass : massThreshold ≤ outer.mass retained)
    (hscore : ∀ a ∈ retained, correlationThreshold ≤
      (localLaw a).mean (fun t => score a t * ((localTests a).eval (localPoint a t)).re)) :
    ∃ ambient : D.Niltest (fun _ : X => 1),
      ambient.observable = reference.observable ∧ ambient.UnitIntervalValued ∧
      ambient.ComplexityLE p ∧ retained ⊆ productive ∧
      massThreshold ≤ outer.mass retained ∧
      ∀ a ∈ retained, correlationThreshold ≤
        (localLaw a).mean (fun t => score a t * (ambient.eval (physical a t)).re) := by
  obtain ⟨ambient, hobservable, hunit', hcomplexity', heval⟩ :=
    exists_step_zero_ambient_realization (X := X)
      reference localTests hcommon hcomplexity hunit
  refine ⟨ambient, hobservable, hunit', hcomplexity', hretained, hmass, ?_⟩
  intro a ha
  have hvalues : (fun t => score a t * (ambient.eval (physical a t)).re) =
      (fun t => score a t * ((localTests a).eval (localPoint a t)).re) := by
    funext t
    rw [heval a (physical a t) (localPoint a t)]
  rw [hvalues]
  exact hscore a ha

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3

open scoped BigOperators TensorProduct Classical

variable {L Y Ω T X K : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {w : Y → ℕ}

noncomputable def localNiltestPartnerWeight
    (tests : Ω → K → D.Niltest w) (point : Ω → T → Y → ℤ) (p : ℝ) :
    Ω → K → T → ℂ :=
  fun a k t => (Real.exp (-p) : ℂ) * (tests a k).eval (point a t)

theorem localNiltestPartnerWeight_norm_le
    (tests : Ω → K → D.Niltest w) (point : Ω → T → Y → ℤ) (p : ℝ)
    (hcomplexity : ∀ a k, (tests a k).ComplexityLE p) (a : Ω) (k : K) (t : T) :
    ‖localNiltestPartnerWeight tests point p a k t‖ ≤ 1 := by
  rw [localNiltestPartnerWeight, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _)]
  calc
    _ ≤ Real.exp (-p) * Real.exp p := mul_le_mul_of_nonneg_left
      ((tests a k).eval_budget (hcomplexity a k) _) (Real.exp_nonneg _)
    _ = 1 := by rw [← Real.exp_add]; simp

theorem localNiltestPartnerWeight_mean_norm [Fintype T]
    (tests : Ω → K → D.Niltest w) (point : Ω → T → Y → ℤ) (p : ℝ)
    (a : Ω) (k : K) (S : Finset T) (v : T → ℂ) :
    ‖𝔼 t ∈ S, v t * localNiltestPartnerWeight tests point p a k t‖ =
      Real.exp (-p) * ‖𝔼 t ∈ S, v t * (tests a k).eval (point a t)‖ := by
  have heq : (fun t => v t * localNiltestPartnerWeight tests point p a k t) =
      (fun t => (Real.exp (-p) : ℂ) * (v t * (tests a k).eval (point a t))) := by
    funext t
    dsimp only [localNiltestPartnerWeight]
    ring
  rw [heq, ← Finset.mul_expect, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _)]

theorem exists_local_niltest_fixed_native_partners
    {I σ Θ : Type*} [Fintype Ω] [Fintype T] [Nonempty T]
    [Fintype K] [Fintype I] [Nonempty I]
    (outer : FiniteProbabilityWeights Ω) (productive : Finset Ω)
    (physical : Ω → T → X) (slices : Ω → K → Finset T)
    (tests : Ω → K → D.Niltest w) (point : Ω → T → Y → ℤ)
    (p : ℝ) (hcomplexity : ∀ a k, (tests a k).ComplexityLE p)
    (hS : ∀ a k, (slices a k).Nonempty) {cap : ℝ}
    (hsize : ∀ a k, (Fintype.card T : ℝ) / (slices a k).card ≤ cap)
    (v e : X → ℂ) (Q : I → X → ℂ) (c : I → ℂ)
    (hmodel : v = (∑ i, c i • Q i) + e)
    {M kappa : ℝ} (hM : 0 < M) (hkappa : 0 < kappa)
    (hc : (∑ i, ‖c i‖) ≤ M) (hmass : kappa ≤ outer.mass productive)
    (herror : (Fintype.card K : ℝ) *
      sampledSliceSeminorm outer physical slices
        (localNiltestPartnerWeight tests point p) e ≤ kappa * Real.exp (-2 * p) / 8)
    (nativeWeight : σ → ℕ) (degree : ℕ) (budget : ℝ)
    (sample : X → σ → ℤ) (twist : Θ → X → ℂ)
    (hQ : ∀ i, Q i ∈ twistedNativeSampleFunctions nativeWeight degree budget sample twist)
    (hscore : ∀ a ∈ productive, ∀ k, Real.exp (-p) ≤
      ‖𝔼 t ∈ slices a k, v (physical a t) * (tests a k).eval (point a t)‖) :
    ∃ (fixedTwist : K → Θ) (nativeValue : K → X → ℂ)
      (_native : ∀ k, NativeSampleModel nativeWeight degree budget sample (nativeValue k))
      (retained : Finset Ω),
      retained ⊆ productive ∧ 0 < outer.mass retained ∧
      (3 * kappa / 4) / (Fintype.card I : ℝ) ^ Fintype.card K ≤ outer.mass retained ∧
      ∀ a ∈ retained, ∀ k, Real.exp (-p) / (2 * M) ≤
        ‖𝔼 t ∈ slices a k,
          (star (twist (fixedTwist k) (physical a t)) * nativeValue k (physical a t)) *
            (tests a k).eval (point a t)‖ := by
  have herr : (∑ _k : K, sampledSliceSeminorm outer physical slices
      (localNiltestPartnerWeight tests point p) e) ≤ kappa * Real.exp (-2 * p) / 8 := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using herror
  have hscale : Real.exp (-p) * Real.exp (-p) = Real.exp (-2 * p) := by
    rw [← Real.exp_add]
    congr 1
    ring
  obtain ⟨fixedTwist, nativeValue, native, retained, hsub, hpos, hretained, hlocal⟩ :=
    exists_fixed_sampled_slice_native_partners outer productive physical slices
      (localNiltestPartnerWeight tests point p) (fun _ k => k) hS hsize
      (localNiltestPartnerWeight_norm_le tests point p hcomplexity)
      (fun _ : K => v) (fun _ : K => e) (fun _ : K => Q) (fun _ : K => c)
      (fun _ => hmodel) (Real.exp_pos _) hM (fun _ => hc) hmass herr hkappa
      nativeWeight degree budget sample twist (fun _ => hQ) (by
        intro a ha k
        rw [localNiltestPartnerWeight_mean_norm, ← hscale]
        exact mul_le_mul_of_nonneg_left (hscore a ha k) (Real.exp_nonneg _))
  refine ⟨fixedTwist, nativeValue, native, retained, hsub, hpos, ?_, ?_⟩
  · simpa only [Finset.prod_const, Finset.card_univ] using hretained
  · intro a ha k
    have h := hlocal a ha k
    rw [localNiltestPartnerWeight_mean_norm, ← hscale] at h
    have heq : Real.exp (-p) * Real.exp (-p) / (2 * M) =
        Real.exp (-p) * (Real.exp (-p) / (2 * M)) := by ring
    rw [heq] at h
    exact le_of_mul_le_mul_left h (Real.exp_pos (-p))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.LatticeNormalizedRefiltering
noncomputable section
namespace OAI

section

namespace Erdos3

open Module NilpotentLieFiltration VectorPolynomial
open scoped TensorProduct

theorem exists_lattice_normalized_refiltered_factorization (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ J L : Type*} [Fintype σ] [Fintype J]
      [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) (w : Fin d → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
      (eta : J → L →ₗ[ℚ] ℚ) (p : ℝ), 0 ≤ p → D.GeometryComplexityLE p →
      (Fintype.card σ : ℝ) ≤ p → (Fintype.card J : ℝ) ≤ p →
      ∀ A : σ → ℝ, (∀ i, Real.exp ((p + C) ^ C) ≤ A i) →
      ∀ g : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group,
      (∀ j, D.filtration.ControlledSymbolFactorization D.basis w hF (eta j) A
        (D.filtration.realPolynomialSymbolHom D.basis w hF (fun _ => 1) g) p) →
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
  obtain ⟨c, _, hnormalize⟩ := exists_native_polynomial_normalization s
  obtain ⟨k, _, hcommon⟩ := exists_common_refiltered_factorization s
  obtain ⟨l, _, hleft⟩ := exists_native_slow_left_constant_bound s
  let N : Polynomial ℕ := (Polynomial.X + Polynomial.C c) ^ c
  let F : Polynomial ℕ := (Polynomial.X + 2) ^ k
  let H : Polynomial ℕ := ((Polynomial.X + 2) ^ 2 + 2) ^ 63 + 1
  let Q : Polynomial ℕ := Polynomial.X + N + F
  let P : Polynomial ℕ := F + H + (Q + Polynomial.C l) ^ l
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro σ J L _ _ _ _ d _ _ _ D w hF eta p hp hD hσ hJ A hA g hfactor
  let q := p + (p + c) ^ c + (p + 2) ^ k
  have hn0 : 0 ≤ (p + c) ^ c := by positivity
  have hf0 : 0 ≤ (p + 2) ^ k := by positivity
  have hh0 : 0 ≤ ((p + 2) ^ 2 + 2) ^ 63 + 1 := by positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := by dsimp [q]; linarith
  have hnq : (p + c) ^ c ≤ q := by dsimp [q]; linarith
  have hfq : (p + 2) ^ k ≤ q := by dsimp [q]; linarith
  have hb : (p + 2) ^ k + (((p + 2) ^ 2 + 2) ^ 63 + 1) + (q + l) ^ l ≤ (p + C) ^ C := by
    simpa [P, Q, N, F, H, q, Polynomial.eval₂_pow] using hbudget p hp
  have hl0 : 0 ≤ (q + l) ^ l := by positivity
  have hfC : (p + 2) ^ k ≤ (p + C) ^ C := by linarith
  have hhC : ((p + 2) ^ 2 + 2) ^ 63 + 1 ≤ (p + C) ^ C := by linarith
  have hlC : (q + l) ^ l ≤ (p + C) ^ C := by linarith
  have hApos : ∀ i, 0 < A i := fun i => (Real.exp_pos _).trans_le (hA i)
  obtain ⟨a, κ, g₀, ha, hκ, hnormalizeEq, hg₀zero, hsymbol⟩ :=
    hnormalize D w hF (fun _ : σ => 1) p hp hD g
  have hfactor₀ : ∀ j, D.filtration.ControlledSymbolFactorization D.basis w hF (eta j) A
      (D.filtration.realPolynomialSymbolHom D.basis w hF (fun _ => 1) g₀) p := by
    intro j
    rw [hsymbol]
    exact hfactor j
  obtain ⟨W, v, m, e₀, b, R, hv, hW, hheight, hfreq, hm, hmp, hebr,
      hmid, he, hR, _, hR0, hb0, hvalues⟩ :=
    hcommon D.filtration D.basis w hF eta p hp
      (by simpa only [Fintype.card_fin] using hD.1) hσ hJ (fun i j k => hD.2.2.1 i j k)
      A (fun i => (Real.exp_le_exp.mpr hfC).trans (hA i)) g₀ hfactor₀
  let E := D.filtration.realification.adaptedConstantGroupHom (fun _ : σ => 1) a * e₀
  have hE : D.filtration.PolynomialSlowBound D.basis (fun _ : σ => 1) A
      (Real.exp ((p + C) ^ C)) E := by
    have hsmall := hleft D w hF q hq (RationalFilteredNilmanifold.GeometryComplexityLE.mono D hD hpq)
      (hσ.trans hpq) A hApos a (fun i => (ha i).trans (Real.exp_le_exp.mpr hnq)) e₀
      (D.filtration.polynomialSlowBound_mono D.basis (fun _ => 1) A hApos (Real.exp_le_exp.mpr hfq) e₀ he)
    exact D.filtration.polynomialSlowBound_mono D.basis (fun _ => 1) A hApos
      (Real.exp_le_exp.mpr hlC) E hsmall
  have hprod : E * b * R * D.filtration.realification.adaptedConstantGroupHom (fun _ => 1) κ = g := by
    calc
      _ = D.filtration.realification.adaptedConstantGroupHom (fun _ => 1) a *
          (e₀ * b * R) * D.filtration.realification.adaptedConstantGroupHom (fun _ => 1) κ := by
        simp only [E, mul_assoc]
      _ = g := by rw [hebr]; exact hnormalizeEq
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
  refine ⟨W, (fun i => v (e i)), m, κ, E, b, R, hv', hW,
    (fun i j => (hheight (e i) j).trans hhC), hfreq, hm,
    hmp.trans (Real.exp_le_exp.mpr hfC), hκ, hprod, hE, hR,
    hb0.trans hg₀zero, hR0, ?_, hvalues hg₀zero⟩
  exact (D.filtration.real_symbol_values_iff_refiltration_coefficients D.basis w hF
    (fun _ => 1) W b.coord).mp hmid

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeResidualMultiplier
noncomputable section
namespace OAI

section

namespace Erdos3.NativeIntegerVectorEquivalence

open scoped BigOperators

variable {σ J K : Type*} [Fintype J] [Fintype K] {s : ℕ} {p : ℝ}
  {chi : J → (σ → ℤ) → ℂ} {eta : K → (σ → ℤ) → ℂ}
  (E : NativeIntegerVectorEquivalence s p chi eta)

abbrev ExpansionIndex := Σ j : J, Σ k : K, Fin (E.selectedExpansion j k).count

theorem expansionIndex_card_bound {a b : ℝ}
    (hJ : (Fintype.card J : ℝ) ≤ Real.exp a)
    (hK : (Fintype.card K : ℝ) ≤ Real.exp b) :
    (Fintype.card E.ExpansionIndex : ℝ) ≤ Real.exp (a + b + p) := by
  classical
  simp only [ExpansionIndex, Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum]
  calc
    (∑ j : J, ∑ k : K, ((E.selectedExpansion j k).count : ℝ)) ≤
        ∑ _j : J, ∑ _k : K, Real.exp p :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
        (E.selectedExpansion j k).count_bound
    _ = (Fintype.card J : ℝ) * ((Fintype.card K : ℝ) * Real.exp p) := by simp
    _ ≤ Real.exp a * (Real.exp b * Real.exp p) :=
      mul_le_mul hJ (mul_le_mul_of_nonneg_right hK (Real.exp_nonneg _))
        (by positivity) (Real.exp_nonneg _)
    _ = Real.exp (a + b + p) := by rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add]

end Erdos3.NativeIntegerVectorEquivalence

end

section

namespace Erdos3

def correlationInput {A : Type*} (h n : A) : Fin 2 → A := Fin.cases h (fun _ => n)

def mixedCorrelationDegree (s : ℕ) : Fin 2 → ℕ := correlationInput 1 s

noncomputable def nativeCorrelationResidual {s r N : ℕ} [NeZero N] {p : ℝ}
    (f : ZMod N → ℂ) (mixed : NativeMultidegreeNilcharacter (mixedCorrelationDegree s) p)
    (family : NativeDegreeRankFamily s r (ZMod N) p) (h : ZMod N)
    (ij : Fin mixed.outputDim × Fin family.outputDim) (x : ZMod N) : ℂ :=
  multiplicativeDerivative f h x * star (mixed.evalCyclic N ij.1 (correlationInput h x)) *
    star (family.evalCyclic N ij.2 h x)

structure NativeCorrelationStructure (s r N : ℕ) [NeZero N] (p : ℝ) (f : ZMod N → ℂ) where
  shifts : Finset (ZMod N)
  nonempty : shifts.Nonempty
  density : Real.exp (-p) * Fintype.card (ZMod N) ≤ (shifts.card : ℝ)
  mixed : NativeMultidegreeNilcharacter (mixedCorrelationDegree s) p
  family : NativeDegreeRankFamily s r (ZMod N) p
  correlation : ∀ h ∈ shifts, Nonempty (NativeVectorCorrelation (s - 1) N p
    (nativeCorrelationResidual f mixed family h))

namespace NativeCorrelationStructure

variable {s r N : ℕ} [NeZero N] {p q : ℝ} {f : ZMod N → ℂ}
  (W : NativeCorrelationStructure s r N p f)

noncomputable def mono (hpq : p ≤ q) : NativeCorrelationStructure s r N q f where
  shifts := W.shifts
  nonempty := W.nonempty
  density := (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hpq))
    (Nat.cast_nonneg _)).trans W.density
  mixed := W.mixed.mono hpq
  family := W.family.mono hpq
  correlation h hh := by
    obtain ⟨V⟩ := W.correlation h hh
    exact ⟨V.mono hpq⟩

end NativeCorrelationStructure

end Erdos3

end

section

namespace Erdos3.NativeCorrelationStructure

open scoped BigOperators TensorProduct

attribute [local instance] NativeVectorCorrelation.lie NativeVectorCorrelation.algebra
  NativeVectorCorrelation.topology NativeVectorCorrelation.topologicalAdd
  NativeVectorCorrelation.continuousSMul NativeVectorCorrelation.hausdorff

variable {s r N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
  (W : NativeCorrelationStructure s r N p f)

noncomputable def selectedWitness (h : W.shifts) :
    NativeVectorCorrelation (s - 1) N p (nativeCorrelationResidual f W.mixed W.family h) :=
  Classical.choice (W.correlation h h.property)

noncomputable def selectedProduct (h : W.shifts) (x : ZMod N) : ℂ :=
  W.mixed.evalCyclic N (W.selectedWitness h).coordinate.1 (correlationInput h.val x) *
    W.family.evalCyclic N (W.selectedWitness h).coordinate.2 h.val x *
    (W.selectedWitness h).test.evalCyclic N (fun _ => x)

theorem selectedProduct_norm (h : W.shifts) (x : ZMod N) :
    ‖W.selectedProduct h x‖ ≤ Real.exp p := by
  have hm := W.mixed.norm_eval (W.selectedWitness h).coordinate.1
    (fun i => (((correlationInput h.val x) i).val : ℤ))
  have hfam := W.family.norm_eval (W.selectedWitness h).coordinate.2 h.val (x.val : ℤ)
  have htest := (W.selectedWitness h).test.eval_budget (W.selectedWitness h).complexity
    (fun _ : Unit => (x.val : ℤ))
  change ‖W.mixed.evalCyclic N (W.selectedWitness h).coordinate.1 (correlationInput h.val x)‖ ≤ 1 at hm
  change ‖W.family.evalCyclic N (W.selectedWitness h).coordinate.2 h.val x‖ ≤ 1 at hfam
  change ‖(W.selectedWitness h).test.evalCyclic N (fun _ => x)‖ ≤ Real.exp p at htest
  unfold selectedProduct
  rw [norm_mul, norm_mul]
  have hpair := mul_le_mul hm hfam (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  have hall := mul_le_mul hpair htest (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 * 1)
  simpa only [one_mul] using hall

theorem selectedProduct_correlation (h : W.shifts) :
    Real.exp (-p) ≤ ‖𝔼 x, multiplicativeDerivative f h.val x * star (W.selectedProduct h x)‖ := by
  simpa only [selectedProduct, nativeCorrelationResidual, star_mul, mul_assoc, mul_left_comm, mul_comm]
    using (W.selectedWitness h).correlation

end Erdos3.NativeCorrelationStructure

end

section

namespace Erdos3

noncomputable def nativeMixedResidual {s N : ℕ} [NeZero N] {p : ℝ}
    (f : ZMod N → ℂ) (mixed : NativeMultidegreeNilcharacter (mixedCorrelationDegree s) p)
    (h : ZMod N) (i : Fin mixed.outputDim) (x : ZMod N) : ℂ :=
  multiplicativeDerivative f h x * star (mixed.evalCyclic N i (correlationInput h x))

structure NativeMixedCorrelation (s N : ℕ) [NeZero N] (p : ℝ) (f : ZMod N → ℂ) where
  shifts : Finset (ZMod N)
  nonempty : shifts.Nonempty
  density : Real.exp (-p) * Fintype.card (ZMod N) ≤ (shifts.card : ℝ)
  mixed : NativeMultidegreeNilcharacter (mixedCorrelationDegree s) p
  correlation : ∀ h ∈ shifts, Nonempty (NativeVectorCorrelation (s - 1) N p
    (nativeMixedResidual f mixed h))

namespace NativeMixedCorrelation

variable {s N : ℕ} [NeZero N] {p q : ℝ} {f : ZMod N → ℂ}
  (W : NativeMixedCorrelation s N p f)

noncomputable def mono (hpq : p ≤ q) : NativeMixedCorrelation s N q f where
  shifts := W.shifts
  nonempty := W.nonempty
  density := (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hpq))
    (Nat.cast_nonneg _)).trans W.density
  mixed := W.mixed.mono hpq
  correlation h hh := by
    obtain ⟨V⟩ := W.correlation h hh
    exact ⟨V.mono hpq⟩

end NativeMixedCorrelation

end Erdos3

end

section

namespace Erdos3.NativeCorrelationStructure

open scoped BigOperators

variable {s r N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
  (W : NativeCorrelationStructure s r N p f)

noncomputable def boundedSelectedProduct (h : W.shifts) (x : ZMod N) : ℂ :=
  (Real.exp (-p) : ℂ) * W.selectedProduct h x

theorem boundedSelectedProduct_norm (h : W.shifts) (x : ZMod N) :
    ‖W.boundedSelectedProduct h x‖ ≤ 1 := by
  rw [boundedSelectedProduct, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos (-p))]
  calc
    _ ≤ Real.exp (-p) * Real.exp p :=
      mul_le_mul_of_nonneg_left (W.selectedProduct_norm h x) (Real.exp_nonneg _)
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

theorem boundedSelectedProduct_mean (h : W.shifts) :
    (𝔼 x, multiplicativeDerivative f h.val x * star (W.boundedSelectedProduct h x)) =
      (Real.exp (-p) : ℂ) * (𝔼 x, multiplicativeDerivative f h.val x * star (W.selectedProduct h x)) := by
  rw [Finset.mul_expect]
  apply Finset.expect_congr rfl
  intro x _
  simp only [boundedSelectedProduct, star_mul, Complex.star_def, Complex.conj_ofReal]
  ring

theorem boundedSelectedProduct_correlation (h : W.shifts) :
    Real.exp (-(2 * p)) ≤
      ‖𝔼 x, multiplicativeDerivative f h.val x * star (W.boundedSelectedProduct h x)‖ := by
  rw [W.boundedSelectedProduct_mean, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos (-p))]
  calc
    _ = Real.exp (-p) * Real.exp (-p) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (W.selectedProduct_correlation h) (Real.exp_nonneg _)

noncomputable def boundedCorrelator (h x : ZMod N) : ℂ :=
  if hh : h ∈ W.shifts then W.boundedSelectedProduct ⟨h, hh⟩ x else 0

theorem boundedCorrelator_of_mem (h : ZMod N) (hh : h ∈ W.shifts) (x : ZMod N) :
    W.boundedCorrelator h x = W.boundedSelectedProduct ⟨h, hh⟩ x := by
  simp only [boundedCorrelator, dite_eq_left hh]

theorem boundedCorrelator_of_not_mem (h : ZMod N) (hh : h ∉ W.shifts) (x : ZMod N) :
    W.boundedCorrelator h x = 0 := by
  simp only [boundedCorrelator, dite_eq_right hh]

theorem boundedCorrelator_norm (h x : ZMod N) : ‖W.boundedCorrelator h x‖ ≤ 1 := by
  by_cases hh : h ∈ W.shifts
  · rw [W.boundedCorrelator_of_mem h hh]
    exact W.boundedSelectedProduct_norm ⟨h, hh⟩ x
  · rw [W.boundedCorrelator_of_not_mem h hh, norm_zero]
    norm_num

theorem boundedCorrelator_correlation (h : ZMod N) (hh : h ∈ W.shifts) :
    Real.exp (-(2 * p)) ≤ ‖𝔼 x, multiplicativeDerivative f h x * star (W.boundedCorrelator h x)‖ := by
  simpa only [W.boundedCorrelator_of_mem h hh] using W.boundedSelectedProduct_correlation ⟨h, hh⟩

end Erdos3.NativeCorrelationStructure

end

section

namespace Erdos3.NativeCorrelationStructure

attribute [local instance] NativeVectorCorrelation.lie NativeVectorCorrelation.algebra
  NativeVectorCorrelation.topology NativeVectorCorrelation.topologicalAdd
  NativeVectorCorrelation.continuousSMul NativeVectorCorrelation.hausdorff

variable {s r N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
  (W : NativeCorrelationStructure s r N p f)

noncomputable def normalizedLower (b : ℝ) (h x : ZMod N) : ℂ :=
  if hh : h ∈ W.shifts then
    ((W.selectedWitness ⟨h, hh⟩).test.expNormalize b).evalCyclic N (fun _ => x)
  else 0

theorem normalizedLower_of_mem (b : ℝ) (h : ZMod N) (hh : h ∈ W.shifts) (x : ZMod N) :
    W.normalizedLower b h x =
      ((W.selectedWitness ⟨h, hh⟩).test.expNormalize b).evalCyclic N (fun _ => x) := by
  simp only [normalizedLower, dite_eq_left hh]

theorem normalizedLower_norm {b : ℝ} (hpb : p ≤ b) (h x : ZMod N) :
    ‖W.normalizedLower b h x‖ ≤ 1 := by
  by_cases hh : h ∈ W.shifts
  · rw [W.normalizedLower_of_mem b h hh]
    exact (((W.selectedWitness ⟨h, hh⟩).test.expNormalize b).norm_evalCyclic_le N _).trans
      ((W.selectedWitness ⟨h, hh⟩).test.expNormalize_norm
        ((W.selectedWitness ⟨h, hh⟩).complexity.mono hpb))
  · simp only [normalizedLower, dite_eq_right hh, norm_zero, zero_le_one]

end Erdos3.NativeCorrelationStructure

end

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

namespace RationalFilteredNilmanifold.Niltest

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {N : ℕ} [NeZero N]

noncomputable def normalizedRow (T : D.Niltest (fun _ : Fin 2 => 1)) (p : ℝ)
    (row : ZMod N → ZMod N → ℂ) (h n : ZMod N) : ℂ :=
  row h n * star ((T.expNormalize p).eval (correlationInput (h.val : ℤ) (n.val : ℤ)))

omit [NeZero N] in
theorem normalizedRow_norm (T : D.Niltest (fun _ : Fin 2 => 1)) {p : ℝ}
    (hT : T.ComplexityLE p) (row : ZMod N → ZMod N → ℂ)
    (hrow : ∀ h n, ‖row h n‖ ≤ 1) (h n : ZMod N) :
    ‖T.normalizedRow p row h n‖ ≤ 1 := by
  unfold normalizedRow
  rw [norm_mul, norm_star]
  apply (mul_le_of_le_one_left (norm_nonneg _) (hrow h n)).trans
  apply ((T.expNormalize p).norm_eval_le _).trans
  exact_mod_cast T.expNormalize_norm hT

end RationalFilteredNilmanifold.Niltest

namespace NativeIntegerVectorEquivalence

attribute [local instance] NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem exists_fixed_normalized_row {J K : Type*} [Fintype J] [Fintype K]
    {s N : ℕ} [NeZero N] {p a : ℝ}
    {chi : J → (Fin 2 → ℤ) → ℂ} {eta : K → (Fin 2 → ℤ) → ℂ}
    (E : NativeIntegerVectorEquivalence s p chi eta)
    (hunit : ∀ x, ∑ k, ‖eta k x‖ ^ 2 = 1)
    (out : J) (H : Finset (ZMod N)) (hH : H.Nonempty)
    (hsize : Real.exp (-a) * N ≤ (H.card : ℝ))
    (row : ZMod N → ZMod N → ℂ)
    (hcorr : ∀ h ∈ H, Real.exp (-a) ≤ ‖𝔼 n : ZMod N, row h n *
      star (chi out (correlationInput (h.val : ℤ) (n.val : ℤ)))‖) :
    ∃ (k : K) (l : Fin (E.selectedExpansion out k).count) (S : Finset (ZMod N)),
      S ⊆ H ∧ S.Nonempty ∧ Real.exp (-(a + 2 * p)) * N ≤ (S.card : ℝ) ∧
      ∀ h ∈ S, Real.exp (-(a + 3 * p)) ≤
        ‖𝔼 n : ZMod N, ((E.selectedExpansion out k).test l).normalizedRow p row h n *
          star (eta k (correlationInput (h.val : ℤ) (n.val : ℤ)))‖ := by
  classical
  let I := Σ k : K, Fin (E.selectedExpansion out k).count
  let rel := fun (h : ZMod N) (_ : Unit) (c : I) =>
    Real.exp (-(a + 2 * p)) ≤ ‖𝔼 n : ZMod N, row h n *
      star (eta c.1 (correlationInput (h.val : ℤ) (n.val : ℤ))) *
      star (((E.selectedExpansion out c.1).test c.2).eval (correlationInput (h.val : ℤ) (n.val : ℤ)))‖
  have hchoice : ∀ h ∈ H, ∀ z : Unit, ∃ c : I, rel h z c := by
    intro h hh _
    obtain ⟨k, l, hkl⟩ := E.transfer_sample_correlation Finset.univ
      (fun n : ZMod N => correlationInput (h.val : ℤ) (n.val : ℤ)) out (row h)
      (fun n _ => hunit _) (hcorr h hh)
    exact ⟨⟨k, l⟩, hkl⟩
  have hcount : (Fintype.card I : ℝ) ≤ Real.exp (2 * p) := by
    simp only [I, Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum]
    calc
      _ ≤ ∑ _k : K, Real.exp p :=
        Finset.sum_le_sum (fun k _ => (E.selectedExpansion out k).count_bound)
      _ = (Fintype.card K : ℝ) * Real.exp p := by simp
      _ ≤ Real.exp p * Real.exp p := mul_le_mul_of_nonneg_right E.right_dimension (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  obtain ⟨c, S, hSH, hS, hSsize, hfixed⟩ := exists_large_fixed_choices H hH rel hchoice hcount
  have hSsize' : Real.exp (-(2 * p)) * (H.card : ℝ) ≤ (S.card : ℝ) := by
    simpa only [Fintype.card_unit, Nat.cast_one, mul_one] using hSsize
  refine ⟨(c ()).1, (c ()).2, S, hSH, hS, ?_, ?_⟩
  · calc
      _ = Real.exp (-(2 * p)) * (Real.exp (-a) * N) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (-(2 * p)) * (H.card : ℝ) := mul_le_mul_of_nonneg_left hsize (Real.exp_nonneg _)
      _ ≤ _ := hSsize'
  · intro h hh
    let T := (E.selectedExpansion out (c ()).1).test (c ()).2
    have hraw := hfixed h hh ()
    have heq : (𝔼 n : ZMod N, T.normalizedRow p row h n *
        star (eta (c ()).1 (correlationInput (h.val : ℤ) (n.val : ℤ)))) =
        (Real.exp (-p) : ℂ) * (𝔼 n : ZMod N, row h n *
          star (eta (c ()).1 (correlationInput (h.val : ℤ) (n.val : ℤ))) *
          star (T.eval (correlationInput (h.val : ℤ) (n.val : ℤ)))) := by
      rw [Finset.mul_expect]
      apply Finset.expect_congr rfl
      intro n _
      simp only [Niltest.normalizedRow, Niltest.expNormalize_eval,
        star_mul, Complex.star_def, Complex.conj_ofReal]
      ring
    change Real.exp (-(a + 3 * p)) ≤ ‖𝔼 n : ZMod N, T.normalizedRow p row h n *
      star (eta (c ()).1 (correlationInput (h.val : ℤ) (n.val : ℤ)))‖
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc
      _ = Real.exp (-p) * Real.exp (-(a + 2 * p)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hraw (Real.exp_nonneg _)

end NativeIntegerVectorEquivalence
end Erdos3

end

section

namespace Erdos3

namespace NativeMultidegreeNilcharacter

def HasMixedCorrelation {s N : ℕ} [NeZero N] {p : ℝ}
    (M : NativeMultidegreeNilcharacter (mixedCorrelationDegree s) p) (f : ZMod N → ℂ) : Prop :=
  ∃ R : NativeMixedCorrelation s N p f, R.mixed = M

theorem HasMixedCorrelation.mono {s N : ℕ} [NeZero N] {p q : ℝ}
    {M : NativeMultidegreeNilcharacter (mixedCorrelationDegree s) p} {f : ZMod N → ℂ}
    (h : M.HasMixedCorrelation f) (hpq : p ≤ q) : (M.mono hpq).HasMixedCorrelation f := by
  obtain ⟨R, hR⟩ := h
  exact ⟨R.mono hpq, congrArg (fun V => V.mono hpq) hR⟩

end NativeMultidegreeNilcharacter

theorem NativeMixedCorrelation.hasMixedCorrelation {s N : ℕ} [NeZero N] {p : ℝ}
    {f : ZMod N → ℂ} (R : NativeMixedCorrelation s N p f) : R.mixed.HasMixedCorrelation f :=
  ⟨R, rfl⟩

end Erdos3

end

section

namespace Erdos3.NativeMixedCorrelation

open RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeVectorCorrelation.lie NativeVectorCorrelation.algebra
  NativeVectorCorrelation.topology NativeVectorCorrelation.topologicalAdd
  NativeVectorCorrelation.continuousSMul NativeVectorCorrelation.hausdorff

variable {s N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
  (M : NativeMixedCorrelation s N p f)

noncomputable def residualWitness (h : {h // h ∈ M.shifts}) :
    NativeVectorCorrelation (s - 1) N p (nativeMixedResidual f M.mixed h.val) :=
  Classical.choice (M.correlation h.val h.property)

noncomputable def normalizedResidualRow (h n : ZMod N) : ℂ :=
  if hh : h ∈ M.shifts then
    multiplicativeDerivative f h n *
      star (((M.residualWitness ⟨h, hh⟩).test.expNormalize p).evalCyclic N (fun _ => n))
  else 0

theorem normalizedResidualRow_norm (hf : ∀ n, ‖f n‖ ≤ 1) (h n : ZMod N) :
    ‖M.normalizedResidualRow h n‖ ≤ 1 := by
  classical
  by_cases hh : h ∈ M.shifts
  · rw [normalizedResidualRow, dite_eq_left hh, norm_mul, norm_star]
    apply (mul_le_of_le_one_left (norm_nonneg _)
      (multiplicativeDerivative_norm_le_one f hf h n)).trans
    apply (((M.residualWitness ⟨h, hh⟩).test.expNormalize p).norm_eval_le _).trans
    exact_mod_cast (M.residualWitness ⟨h, hh⟩).test.expNormalize_norm
      (M.residualWitness ⟨h, hh⟩).complexity
  · simp only [normalizedResidualRow, dite_eq_right hh, norm_zero, zero_le_one]

theorem normalizedResidualRow_correlation (h : ZMod N) (hh : h ∈ M.shifts) :
    Real.exp (-(2 * p)) ≤ ‖𝔼 n : ZMod N, M.normalizedResidualRow h n *
      star (M.mixed.evalCyclic N (M.residualWitness ⟨h, hh⟩).coordinate (correlationInput h n))‖ := by
  classical
  let V := M.residualWitness ⟨h, hh⟩
  have heval (n : ZMod N) : (V.test.expNormalize p).evalCyclic N (fun _ => n) =
      (Real.exp (-p) : ℂ) * V.test.evalCyclic N (fun _ => n) := rfl
  have hmean : (𝔼 n : ZMod N, M.normalizedResidualRow h n *
      star (M.mixed.evalCyclic N V.coordinate (correlationInput h n))) =
      (Real.exp (-p) : ℂ) * (𝔼 n : ZMod N,
        nativeMixedResidual f M.mixed h V.coordinate n * star (V.test.evalCyclic N (fun _ => n))) := by
    rw [Finset.mul_expect]
    apply Finset.expect_congr rfl
    intro n _
    rw [normalizedResidualRow, dite_eq_left hh]
    change (multiplicativeDerivative f h n * star ((V.test.expNormalize p).evalCyclic N (fun _ => n))) *
      star (M.mixed.evalCyclic N V.coordinate (correlationInput h n)) = _
    rw [heval, star_mul]
    simp only [nativeMixedResidual, Complex.star_def, Complex.conj_ofReal]
    ring
  change Real.exp (-(2 * p)) ≤ ‖𝔼 n : ZMod N, M.normalizedResidualRow h n *
    star (M.mixed.evalCyclic N V.coordinate (correlationInput h n))‖
  rw [hmean, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    _ = Real.exp (-p) * Real.exp (-p) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left V.correlation (Real.exp_nonneg _)

theorem exists_fixed_normalized_residual_coordinate :
    ∃ out : Fin M.mixed.outputDim, ∃ H : Finset (ZMod N), H ⊆ M.shifts ∧ H.Nonempty ∧
      Real.exp (-(2 * p)) * N ≤ (H.card : ℝ) ∧
      ∀ h ∈ H, Real.exp (-(2 * p)) ≤ ‖𝔼 n : ZMod N, M.normalizedResidualRow h n *
        star (M.mixed.evalCyclic N out (correlationInput h n))‖ := by
  classical
  let rel := fun (h : ZMod N) (_ : Unit) (out : Fin M.mixed.outputDim) =>
    Real.exp (-(2 * p)) ≤ ‖𝔼 n : ZMod N, M.normalizedResidualRow h n *
      star (M.mixed.evalCyclic N out (correlationInput h n))‖
  have hc : ∀ h ∈ M.shifts, ∀ z : Unit, ∃ out, rel h z out := by
    intro h hh _
    exact ⟨(M.residualWitness ⟨h, hh⟩).coordinate, M.normalizedResidualRow_correlation h hh⟩
  have hcount : (Fintype.card (Fin M.mixed.outputDim) : ℝ) ≤ Real.exp p := by
    simpa only [Fintype.card_fin] using M.mixed.output_bound
  obtain ⟨out, H, hsub, hH, hsize, hcorr⟩ :=
    exists_large_fixed_choices M.shifts M.nonempty rel hc hcount
  have hsize' : Real.exp (-p) * (M.shifts.card : ℝ) ≤ (H.card : ℝ) := by
    simpa only [Fintype.card_unit, Nat.cast_one, mul_one] using hsize
  have hdensity : Real.exp (-p) * N ≤ (M.shifts.card : ℝ) := by
    simpa only [ZMod.card] using M.density
  refine ⟨out (), H, hsub, hH, ?_, fun h hh => hcorr h hh ()⟩
  calc
    _ = Real.exp (-p) * (Real.exp (-p) * N) := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ Real.exp (-p) * (M.shifts.card : ℝ) :=
      mul_le_mul_of_nonneg_left hdensity (Real.exp_nonneg _)
    _ ≤ _ := hsize'

end Erdos3.NativeMixedCorrelation

end

section

namespace Erdos3.NativeMixedCorrelation

open scoped TensorProduct

attribute [local instance] NativeVectorCorrelation.lie NativeVectorCorrelation.algebra
  NativeVectorCorrelation.topology NativeVectorCorrelation.topologicalAdd
  NativeVectorCorrelation.continuousSMul NativeVectorCorrelation.hausdorff

variable {s N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
  (M : NativeMixedCorrelation s N p f)

noncomputable def residualMultiplier (h : ZMod N) (x : Unit → ℤ) : ℂ :=
  if hh : h ∈ M.shifts then ((M.residualWitness ⟨h, hh⟩).test.expNormalize p).eval x else 0

theorem residualMultiplier_norm (h : ZMod N) (x : Unit → ℤ) :
    ‖M.residualMultiplier h x‖ ≤ 1 := by
  classical
  by_cases hh : h ∈ M.shifts
  · rw [residualMultiplier, dite_eq_left hh]
    apply (((M.residualWitness ⟨h, hh⟩).test.expNormalize p).norm_eval_le x).trans
    exact_mod_cast (M.residualWitness ⟨h, hh⟩).test.expNormalize_norm
      (M.residualWitness ⟨h, hh⟩).complexity
  · simp only [residualMultiplier, dite_eq_right hh, norm_zero, zero_le_one]

theorem normalizedResidualRow_factor (h n : ZMod N) :
    M.normalizedResidualRow h n =
      multiplicativeDerivative f h n * star (M.residualMultiplier h (fun _ => (n.val : ℤ))) := by
  classical
  by_cases hh : h ∈ M.shifts
  · simp only [normalizedResidualRow, residualMultiplier, dite_eq_left hh]
    rfl
  · simp only [normalizedResidualRow, residualMultiplier, dite_eq_right hh, star_zero, mul_zero]

theorem residualMultiplier_expansion (h : ZMod N) :
    Nonempty (NativeIntegerExpansion (fun _ : Unit => 1) (s - 1) p (M.residualMultiplier h)) := by
  classical
  by_cases hh : h ∈ M.shifts
  · let V := M.residualWitness ⟨h, hh⟩
    refine ⟨NativeIntegerExpansion.ofTest (V.test.expNormalize p)
      (V.test.expNormalize_complexity V.complexity) ?_⟩
    intro x
    simp only [residualMultiplier, dite_eq_left hh]
    rfl
  · obtain ⟨h₀, hh₀⟩ := M.nonempty
    let V := M.residualWitness ⟨h₀, hh₀⟩
    refine ⟨NativeIntegerExpansion.ofTest (V.test.scaleComplex 0)
      (V.test.scaleComplex_complexity (by simp) V.complexity) ?_⟩
    intro x
    simp only [residualMultiplier, dite_eq_right hh,
      RationalFilteredNilmanifold.Niltest.scaleComplex_eval, zero_mul]

end Erdos3.NativeMixedCorrelation

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.KernelProjectionPresentPivotIdeal
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators TensorProduct Classical

def KernelProjectionPresentPivot {J : Type*} {r : ℕ}
    (code : Fin r → Option J) := {i : Fin r // ∃ j, code i = some j}

noncomputable instance {J : Type*} {r : ℕ} (code : Fin r → Option J) :
    Fintype (KernelProjectionPresentPivot code) := inferInstanceAs (Fintype {i // ∃ j, code i = some j})

noncomputable def kernelProjectionSelectedPivot {J : Type*} {r : ℕ}
    (code : Fin r → Option J) (i : KernelProjectionPresentPivot code) : J :=
  Classical.choose i.property

theorem kernelProjectionSelectedPivot_spec {J : Type*} {r : ℕ}
    (code : Fin r → Option J) (i : KernelProjectionPresentPivot code) :
    code i.val = some (kernelProjectionSelectedPivot code i) := Classical.choose_spec i.property

theorem kernelProjectionPresentPivot_card_le {J : Type*} {r : ℕ}
    (code : Fin r → Option J) : Fintype.card (KernelProjectionPresentPivot code) ≤ r := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective
    (fun i : KernelProjectionPresentPivot code => i.val) Subtype.val_injective

variable {L Y Ω T X J I σ Θ : Type*} [LieRing L] [LieAlgebra ℚ L] {s d r : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {w : Y → ℕ}

noncomputable def kernelProjectionLocalPivotTests
    (code : Fin r → Option J) (U : J → D.Niltest w) (tests : Ω → D.Niltest w) :
    Ω → KernelProjectionPresentPivot code → D.Niltest w :=
  fun a i => (U (kernelProjectionSelectedPivot code i)).withOrbit (tests a).orbit

theorem exists_kernel_projection_fixed_native_partners
    [Fintype Ω] [Fintype T] [Nonempty T] [Fintype I] [Nonempty I]
    (code : Fin r → Option J) (U : J → D.Niltest w) (tests : Ω → D.Niltest w)
    (p : ℝ) (hU : ∀ j, (U j).ComplexityLE p)
    (outer : FiniteProbabilityWeights Ω) (productive : Finset Ω)
    (physical : Ω → T → X) (slices : Ω → Fin r → Finset T)
    (point : Ω → T → Y → ℤ)
    (hS : ∀ a i, (slices a i).Nonempty) {cap : ℝ}
    (hsize : ∀ a i, (Fintype.card T : ℝ) / (slices a i).card ≤ cap)
    (v e : X → ℂ) (Q : I → X → ℂ) (c : I → ℂ)
    (hmodel : v = (∑ i, c i • Q i) + e)
    {M kappa : ℝ} (hM : 0 < M) (hkappa : 0 < kappa)
    (hc : (∑ i, ‖c i‖) ≤ M) (hmass : kappa ≤ outer.mass productive)
    (herror : (r : ℝ) * sampledSliceSeminorm outer physical
      (fun a (i : KernelProjectionPresentPivot code) => slices a i.val)
      (localNiltestPartnerWeight (kernelProjectionLocalPivotTests code U tests) point p) e ≤
        kappa * Real.exp (-2 * p) / 8)
    (nativeWeight : σ → ℕ) (degree : ℕ) (budget : ℝ)
    (sample : X → σ → ℤ) (twist : Θ → X → ℂ)
    (hQ : ∀ i, Q i ∈ twistedNativeSampleFunctions nativeWeight degree budget sample twist)
    (hscore : ∀ a ∈ productive, ∀ i j, code i = some j → Real.exp (-p) ≤
      ‖𝔼 t ∈ slices a i, v (physical a t) *
        ((U j).withOrbit (tests a).orbit).eval (point a t)‖) :
    ∃ (fixedTwist : KernelProjectionPresentPivot code → Θ)
      (nativeValue : KernelProjectionPresentPivot code → X → ℂ)
      (_native : ∀ i, NativeSampleModel nativeWeight degree budget sample (nativeValue i))
      (retained : Finset Ω),
      retained ⊆ productive ∧ 0 < outer.mass retained ∧
      (3 * kappa / 4) / (Fintype.card I : ℝ) ^ r ≤ outer.mass retained ∧
      ∀ a ∈ retained, ∀ i : KernelProjectionPresentPivot code,
        Real.exp (-p) / (2 * M) ≤
        ‖𝔼 t ∈ slices a i.val,
          (star (twist (fixedTwist i) (physical a t)) * nativeValue i (physical a t)) *
            ((U (kernelProjectionSelectedPivot code i)).withOrbit (tests a).orbit).eval
              (point a t)‖ := by
  let K := KernelProjectionPresentPivot code
  have hcard : (Fintype.card K : ℝ) ≤ r := by
    exact_mod_cast kernelProjectionPresentPivot_card_le code
  have herr : (Fintype.card K : ℝ) * sampledSliceSeminorm outer physical
      (fun a (i : K) => slices a i.val)
      (localNiltestPartnerWeight (kernelProjectionLocalPivotTests code U tests) point p) e ≤
      kappa * Real.exp (-2 * p) / 8 :=
    (mul_le_mul_of_nonneg_right hcard (apply_nonneg _ _)).trans herror
  obtain ⟨fixedTwist, nativeValue, native, retained, hsub, hpos, hretained, hlocal⟩ :=
    exists_local_niltest_fixed_native_partners outer productive physical
      (fun a (i : K) => slices a i.val) (kernelProjectionLocalPivotTests code U tests)
      point p (fun _ i => hU (kernelProjectionSelectedPivot code i))
      (fun a i => hS a i.val) (fun a i => hsize a i.val)
      v e Q c hmodel hM hkappa hc hmass herr nativeWeight degree budget sample twist hQ
      (fun a ha i => hscore a ha i.val (kernelProjectionSelectedPivot code i)
        (kernelProjectionSelectedPivot_spec code i))
  refine ⟨fixedTwist, nativeValue, native, retained, hsub, hpos, ?_, hlocal⟩
  apply le_trans _ hretained
  apply div_le_div_of_nonneg_left (by positivity)
    (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _)
  exact pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos : (1 : ℝ) ≤ Fintype.card I)
    (kernelProjectionPresentPivot_card_le code)

end Erdos3

end

section

namespace Erdos3
open scoped TensorProduct Classical

open RationalFilteredNilmanifold

theorem exists_external_kernel_pivot_masks
    {L σ τ X Ω J I Freq : Type*} [LieRing L] [LieAlgebra ℚ L]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    [Fintype Ω] [Fintype J] [Fintype I] [Nonempty I]
    {s d r : ℕ} (D : RationalFilteredNilmanifold L s d)
    {w : σ → ℕ} {v : τ → ℕ}
    (code : Fin r → Option Freq) (U : Freq → X → D.Niltest w)
    (representative : I → X) {p B ε δ : ℝ}
    (hcomplex : ∀ f x, (U f x).ComplexityLE p)
    (hnet : ∀ f x, ∃ i, ∀ y, ‖(U f x).observable y -
      (U f (representative i)).observable y‖ ≤ ε)
    (outer : FiniteProbabilityWeights Ω) (H : Finset Ω) (hH : 0 < outer.mass H)
    (localLaw : Ω → FiniteProbabilityWeights J)
    (localOrbit : Ω → D.filtration.realification.PolynomialOrbit v)
    (physical : Ω → J → X) (point : Ω → J → τ → ℤ) (weight : X → ℂ)
    (hB : 0 ≤ B) (hδ : 0 < δ) (herror : B * ε ≤ δ / 2)
    (hweight : ∀ x, ‖weight x‖ ≤ B)
    (hscore : ∀ a ∈ H, ∀ i f, code i = some f → δ ≤
      ‖(localLaw a).complexMean (fun j => weight (physical a j) *
        ((U f (physical a j)).withOrbit (localOrbit a)).eval (point a j))‖) :
    ∃ (chosen : KernelProjectionPresentPivot code → I)
      (masked : KernelProjectionPresentPivot code → X → ℂ) (H' : Finset Ω),
      (∀ k x, masked k x = if externalNetIndex
        (fun x => (U (kernelProjectionSelectedPivot code k) x).observable)
        (fun i => (U (kernelProjectionSelectedPivot code k) (representative i)).observable)
        (hnet (kernelProjectionSelectedPivot code k)) x = chosen k then weight x else 0) ∧
      (∀ k x, ‖masked k x‖ ≤ B) ∧ H' ⊆ H ∧ 0 < outer.mass H' ∧
      outer.mass H / (Fintype.card I : ℝ) ^ r ≤ outer.mass H' ∧
      (∀ a k, ((U (kernelProjectionSelectedPivot code k) (representative (chosen k))).withOrbit
        (localOrbit a)).ComplexityLE p) ∧
      ∀ a ∈ H', ∀ k, δ / (2 * Fintype.card I) ≤
        ‖(localLaw a).complexMean (fun j => masked k (physical a j) *
          ((U (kernelProjectionSelectedPivot code k) (representative (chosen k))).withOrbit
            (localOrbit a)).eval (point a j))‖ := by
  let K := KernelProjectionPresentPivot code
  let functions := fun (k : K) x => (U (kernelProjectionSelectedPivot code k) x).observable
  let centers := fun (k : K) i => (U (kernelProjectionSelectedPivot code k) (representative i)).observable
  have hselected (a : Ω) (ha : a ∈ H) (k : K) : δ ≤
      ‖(localLaw a).complexMean (fun j => weight (physical a j) * functions k (physical a j)
        (QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval v (point a j) (localOrbit a))))‖ :=
    hscore a ha k.val (kernelProjectionSelectedPivot code k) (kernelProjectionSelectedPivot_spec code k)
  obtain ⟨chosen, masked, H', hmask, hcap, hsub, hpos, hmass, hs⟩ :=
    exists_simultaneous_external_pivot_masks functions centers
      (fun k => hnet (kernelProjectionSelectedPivot code k)) outer H hH
      (fun a _ => localLaw a) physical
      (fun a _ j => QuotientGroup.mk
        (D.filtration.realification.polynomialOrbitEval v (point a j) (localOrbit a)))
      weight hB hδ herror hweight hselected
  refine ⟨chosen, masked, H', hmask, hcap, hsub, hpos, ?_, ?_, hs⟩
  · apply le_trans _ hmass
    apply div_le_div_of_nonneg_left (outer.mass_nonneg H)
      (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _)
    exact pow_le_pow_right₀
      (by exact_mod_cast Fintype.card_pos : (1 : ℝ) ≤ Fintype.card I)
      (kernelProjectionPresentPivot_card_le code)
  · intro a k
    exact hcomplex _ _

end Erdos3

end

section

namespace Erdos3

open Module Submodule
open scoped Classical

variable {V J : Type*} [AddCommGroup V] [Module ℚ V]

theorem finiteFrequencyKernel_presentPivots
    (P : Submodule ℚ V) (eta : J → V →ₗ[ℚ] ℚ)
    {r : ℕ} (code : Fin r → Option J) :
    finiteFrequencyKernel P (fun k => eta (kernelProjectionSelectedPivot code k))
      (Finset.univ : Finset (KernelProjectionPresentPivot code)).toList =
      frequencyCodeKernel P eta code := by
  ext x
  rw [mem_finiteFrequencyKernel, mem_frequencyCodeKernel]
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro h i j hij
    let k : KernelProjectionPresentPivot code := ⟨i, ⟨j, hij⟩⟩
    have hselected : kernelProjectionSelectedPivot code k = j := by
      exact Option.some.inj ((kernelProjectionSelectedPivot_spec code k).symm.trans hij)
    simpa only [hselected] using h k (Finset.mem_toList.mpr (Finset.mem_univ k))
  · intro h k _
    exact h k.val (kernelProjectionSelectedPivot code k)
      (kernelProjectionSelectedPivot_spec code k)

namespace NilpotentLieFiltration

variable {L Y : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing Y] [LieAlgebra ℚ Y] {s r : ℕ}
    (F : NilpotentLieFiltration L s) (φ : L →ₗ⁅ℚ⁆ Y)
    (eta : J → L →ₗ[ℚ] ℚ) (code : Fin r → Option J)

theorem pivotAnnihilatorIdeal_presentPivots_toSubmodule :
    (F.pivotAnnihilatorIdeal φ (fun k => eta (kernelProjectionSelectedPivot code k))
      (Finset.univ : Finset (KernelProjectionPresentPivot code)).toList).toSubmodule =
      frequencyCodeKernel (F.layer s ⊓ LinearMap.ker φ.toLinearMap) eta code := by
  exact finiteFrequencyKernel_presentPivots
    (F.layer s ⊓ LinearMap.ker φ.toLinearMap) eta code

theorem pivotAnnihilatorIdeal_presentPivots
    (hK : frequencyCodeKernel (F.layer s ⊓ LinearMap.ker φ.toLinearMap) eta code ≤
      F.layer s) :
    F.pivotAnnihilatorIdeal φ (fun k => eta (kernelProjectionSelectedPivot code k))
      (Finset.univ : Finset (KernelProjectionPresentPivot code)).toList =
      F.topSubspaceIdeal
        (frequencyCodeKernel (F.layer s ⊓ LinearMap.ker φ.toLinearMap) eta code) hK := by
  ext x
  change x ∈ (F.pivotAnnihilatorIdeal φ
    (fun k => eta (kernelProjectionSelectedPivot code k))
    (Finset.univ : Finset (KernelProjectionPresentPivot code)).toList).toSubmodule ↔
    x ∈ frequencyCodeKernel (F.layer s ⊓ LinearMap.ker φ.toLinearMap) eta code
  rw [F.pivotAnnihilatorIdeal_presentPivots_toSubmodule φ eta code]

end NilpotentLieFiltration

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.NativePolynomialOrbitConstruction
noncomputable section
namespace OAI

section

namespace Erdos3

open Module RationalFilteredNilmanifold VectorPolynomial
open scoped TensorProduct

structure NativePolynomialOrbitFactors {σ L : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s d : ℕ} (D : RationalFilteredNilmanifold L s d)
    (g : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group)
    (eta : L →ₗ[ℚ] ℚ) (A : σ → ℝ) (p : ℝ) where
  basis : Basis (Fin (finrank ℚ L)) ℚ L
  weight : Fin (finrank ℚ L) → ℕ
  adapted : ∀ k, D.filtration.layer k = Submodule.span ℚ (basis '' {i | k ≤ weight i})
  basis_height : ∀ i j, rationalLogHeight (D.basis.repr (basis i) j) ≤ p
  subalgebra : LieSubalgebra ℚ D.filtration.AssociatedGraded
  generator : Fin (finrank ℚ L) → D.filtration.AssociatedGraded
  spanning : Submodule.span ℚ (Set.range generator) = subalgebra.toSubmodule
  graded : BasisGradedSubmodule (D.filtration.associatedGradedBasis basis weight adapted)
    weight subalgebra.toSubmodule
  generator_height : ∀ i j, rationalLogHeight
    ((D.filtration.associatedGradedBasis basis weight adapted).repr (generator i) j) ≤ p
  kills_top : ∀ z ∈ D.filtration.realGradedRefiltrationLayer subalgebra s,
    realifyFunctional eta z = 0
  denominator : ℕ
  denominator_pos : 0 < denominator
  denominator_bound : (denominator : ℝ) ≤ Real.exp p
  latticeConstant : D.RealGroup
  latticeConstant_mem : latticeConstant ∈ D.realLattice
  slow : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group
  middle : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group
  rational : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group
  product : slow * middle * rational *
    D.filtration.realification.adaptedConstantGroupHom (fun _ : σ => 1) latticeConstant = g
  slow_bound : ∀ α i, |(basis.baseChange ℝ).repr
    (coefficients (slow.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α) i| ≤
      Real.exp p / monomialScale A α
  rational_grid : (fun z : (σ →₀ ℕ) × Fin (finrank ℚ L) => (basis.baseChange ℝ).repr
    (coefficients (rational.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) z.1) z.2) ∈
      realDenominatorGrid denominator
  middle_zero : coefficients (middle.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0
  rational_zero : coefficients (rational.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0
  middle_coefficients : ∀ α, coefficients
    (middle.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α ∈
      D.filtration.realGradedRefiltrationLayer subalgebra (Finsupp.weight (fun _ => 1) α)

namespace NativePolynomialOrbitFactors

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {D : RationalFilteredNilmanifold L s d}
  {g : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group}
  {eta : L →ₗ[ℚ] ℚ} {A : σ → ℝ} {p q : ℝ}
  (R : NativePolynomialOrbitFactors D g eta A p)

noncomputable def mono (hpq : p ≤ q) (hA : ∀ i, 0 < A i) :
    NativePolynomialOrbitFactors D g eta A q :=
  { R with
    basis_height := fun i j => (R.basis_height i j).trans hpq
    generator_height := fun i j => (R.generator_height i j).trans hpq
    denominator_bound := R.denominator_bound.trans (Real.exp_le_exp.mpr hpq)
    slow_bound := fun α i => (R.slow_bound α i).trans
      (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hpq) (monomialScale_pos A hA α).le) }

theorem middle_values (t : σ → ℝ) :
    eval₂ t (R.middle.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) ∈
      realificationLieSubalgebra (D.filtration.gradedRefiltrationSubalgebra R.subalgebra) := by
  apply (eval₂_mem_iff_coefficients
    (realificationLieSubalgebra (D.filtration.gradedRefiltrationSubalgebra R.subalgebra)).toSubmodule
    (R.middle.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))).mpr
  exact D.filtration.normalized_refiltration_coefficients_mem_first
    (fun _ : σ => 1) R.subalgebra (fun _ => Nat.zero_lt_one) R.middle.coord
    R.middle_coefficients R.middle_zero

theorem middle_top_frequency (α : σ →₀ ℕ) (hα : Finsupp.weight (fun _ => 1) α = s) :
    realifyFunctional eta (coefficients (R.middle.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α) = 0 := by
  apply R.kills_top
  simpa only [hα] using R.middle_coefficients α

theorem middle_bracket_frequency (α β : σ →₀ ℕ)
    (hαβ : Finsupp.weight (fun _ => 1) α + Finsupp.weight (fun _ => 1) β = s) :
    realifyFunctional eta
      ⁅coefficients (R.middle.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α,
        coefficients (R.middle.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) β⁆ = 0 := by
  apply R.kills_top
  simpa only [hαβ] using D.filtration.realGradedRefiltrationLayer_lie_mem R.subalgebra
    (R.middle_coefficients α) (R.middle_coefficients β)

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem eval_niltest (T : D.Niltest (fun _ : σ => 1))
    (hT : g = ⟨⟨T.orbit.log, T.orbit.property⟩⟩) (x : σ → ℤ) :
    T.eval x = T.observable (QuotientGroup.mk
      (D.filtration.adaptedPolynomialRealValueHom (fun _ : σ => 1) (fun i => (x i : ℝ)) R.slow *
        D.filtration.adaptedPolynomialRealValueHom (fun _ : σ => 1) (fun i => (x i : ℝ)) R.middle *
        D.filtration.adaptedPolynomialRealValueHom (fun _ : σ => 1) (fun i => (x i : ℝ)) R.rational)) :=
  Niltest.eval_of_lattice_factorization D (fun _ : σ => 1) T R.slow R.middle R.rational
    R.latticeConstant R.latticeConstant_mem (R.product.trans hT) x

end NativePolynomialOrbitFactors

end Erdos3

end

section

namespace Erdos3

open Module RationalFilteredNilmanifold VectorPolynomial
open scoped TensorProduct

theorem exists_native_polynomial_orbit_factors (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] (D : RationalFilteredNilmanifold L s d)
      (b : Basis (Fin (finrank ℚ L)) ℚ L) (w : Fin (finrank ℚ L) → ℕ)
      (hF : ∀ k, D.filtration.layer k = Submodule.span ℚ (b '' {i | k ≤ w i}))
      {p : ℝ}, 0 ≤ p → D.GeometryComplexityLE p → (Fintype.card σ : ℝ) ≤ p →
      (∀ i j, rationalLogHeight (D.basis.repr (b i) j) ≤ p) →
      ∀ (g : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group)
        (eta : L →ₗ[ℚ] ℚ) (A : σ → ℝ),
      (∀ i, Real.exp ((p + C) ^ C) ≤ A i) →
      D.filtration.ControlledSymbolFactorization b w hF eta A
        (D.filtration.realPolynomialSymbolHom b w hF (fun _ => 1) g) p →
      Nonempty (NativePolynomialOrbitFactors D g eta A ((p + C) ^ C)) := by
  obtain ⟨a, _, hnormalize⟩ := exists_lattice_normalized_refiltered_factorization s
  let X : Polynomial ℕ := Polynomial.X
  let R := (X + 4) ^ 11 + X + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (R + (R + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ _ d _ _ _ D b w hF p hp hD hσ hb g eta A hA hfactor
  let r := (p + 4) ^ 11 + p + 2
  have hgeom : 0 ≤ (p + 4) ^ 11 := by positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hpr : p ≤ r := by dsimp [r]; linarith
  have h2r : 2 ≤ r := by dsimp [r]; linarith
  have hgr : (p + 4) ^ 11 ≤ r := by dsimp [r]; linarith
  have hcost : r + (r + a) ^ a ≤ (p + C) ^ C := by
    simpa [X, R, r, Polynomial.eval₂_pow] using hbudget p hp
  have hpow : 0 ≤ (r + a) ^ a := by positivity
  have hpC : p ≤ (p + C) ^ C := by linarith
  have hfinal : (r + a) ^ a ≤ (p + C) ^ C := by linarith
  have hApos (i : σ) : 0 < A i := (Real.exp_pos _).trans_le (hA i)
  obtain ⟨m₀, hm₀, hin, hout, hE⟩ := D.exists_prescribed_adapted_model
    b w hF hp hD (fun i j => (hb i j).trans (by linarith))
  let E := D.filtration.ofAdaptedBasis b w hF D.lattice m₀ hm₀ hin hout
  have hfactor' : ∀ _j : Unit,
      E.filtration.ControlledSymbolFactorization E.basis w hF eta A
        (E.filtration.realPolynomialSymbolHom E.basis w hF (fun _ => 1) g) r := by
    intro _
    exact NilpotentLieFiltration.ControlledSymbolFactorization.mono
      D.filtration b w hF hfactor hpr hApos
  obtain ⟨U, v, m, κ, slow, middle, rat, hv, hU, hheight, hfreq, hm, hmp, hκ,
      hproduct, hslow, hrat, hmid0, hrat0, hcoeff, _hvalues⟩ :=
    hnormalize E w hF (fun _ : Unit => eta) r hr (hE.mono E hgr)
      (hσ.trans hpr) (by norm_num; linarith) A
      (fun i => (Real.exp_le_exp.mpr hfinal).trans (hA i)) g hfactor'
  exact ⟨{
    basis := b
    weight := w
    adapted := hF
    basis_height := fun i j => (hb i j).trans hpC
    subalgebra := U
    generator := v
    spanning := hv
    graded := hU
    generator_height := fun i j => (hheight i j).trans hfinal
    kills_top := hfreq ()
    denominator := m
    denominator_pos := hm
    denominator_bound := hmp.trans (Real.exp_le_exp.mpr hfinal)
    latticeConstant := κ
    latticeConstant_mem := hκ
    slow := slow
    middle := middle
    rational := rat
    product := hproduct
    slow_bound := fun α i => (hslow α i).trans
      (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hfinal) (monomialScale_pos A hApos α).le)
    rational_grid := hrat
    middle_zero := hmid0
    rational_zero := hrat0
    middle_coefficients := hcoeff }⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeSelectedCorrelators
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem additiveQuadrupleCorrelation_support (g : G → G → ℂ) (H : Finset G)
    (hg : ∀ h, h ∉ H → ∀ x, g h x = 0) {a h k : G}
    (hpos : 0 < additiveQuadrupleCorrelation g a h k) :
    h ∈ H ∧ h - a ∈ H ∧ k ∈ H ∧ k - a ∈ H := by
  have hmem : h ∈ H := by
    by_contra hn
    simp [additiveQuadrupleCorrelation, hg h hn] at hpos
  have hsub : h - a ∈ H := by
    by_contra hn
    simp [additiveQuadrupleCorrelation, hg (h - a) hn] at hpos
  have hkmem : k ∈ H := by
    by_contra hn
    simp [additiveQuadrupleCorrelation, hg k hn] at hpos
  have hksub : k - a ∈ H := by
    by_contra hn
    simp [additiveQuadrupleCorrelation, hg (k - a) hn] at hpos
  exact ⟨hmem, hsub, hkmem, hksub⟩

theorem exists_many_correlated_additive_quadruples
    (f : G → ℂ) (g : G → G → ℂ) (H : Finset G)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ h x, ‖g h x‖ ≤ 1)
    (hzero : ∀ h, h ∉ H → ∀ x, g h x = 0)
    {alpha delta : ℝ} (halpha : 0 < alpha) (hdelta : 0 < delta)
    (hdense : alpha * Fintype.card G ≤ (H.card : ℝ))
    (hcorr : ∀ h ∈ H, delta ≤ ‖𝔼 x, multiplicativeDerivative f h x * star (g h x)‖) :
    ∃ Q : Finset (G × G × G), Q.Nonempty ∧
      (alpha * delta) ^ 4 / 2 * (Fintype.card G : ℝ) ^ 3 ≤ (Q.card : ℝ) ∧
      ∀ t ∈ Q, t.2.1 ∈ H ∧ t.2.1 - t.1 ∈ H ∧
        t.2.2 ∈ H ∧ t.2.2 - t.1 ∈ H ∧
        (alpha * delta) ^ 4 / 2 ≤ additiveQuadrupleCorrelation g t.1 t.2.1 t.2.2 := by
  classical
  have hcardG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hindicator : (𝔼 h : G, if h ∈ H then delta else 0) =
      (H.card : ℝ) * delta / Fintype.card G := by
    rw [Fintype.expect_eq_sum_div_card]
    simp
  have hmean : alpha * delta ≤
      𝔼 h, ‖𝔼 x, multiplicativeDerivative f h x * star (g h x)‖ := by
    calc
      _ ≤ (H.card : ℝ) * delta / Fintype.card G := by
        apply (le_div_iff₀ hcardG).mpr
        nlinarith [mul_le_mul_of_nonneg_right hdense hdelta.le]
      _ = _ := hindicator.symm
      _ ≤ _ := by
        apply Finset.expect_le_expect
        intro h _
        split_ifs with hh
        · exact hcorr h hh
        · exact norm_nonneg _
  have hsplit : (𝔼 t : G × G × G, additiveQuadrupleCorrelation g t.1 t.2.1 t.2.2) =
      𝔼 a, 𝔼 h, 𝔼 k, additiveQuadrupleCorrelation g a h k := by
    simp only [← Finset.univ_product_univ, Finset.expect_product]
  have hquad : (alpha * delta) ^ 4 ≤
      𝔼 t : G × G × G, additiveQuadrupleCorrelation g t.1 t.2.1 t.2.2 := by
    rw [hsplit]
    exact (pow_le_pow_left₀ (mul_pos halpha hdelta).le hmean 4).trans
      (derivative_correlations_force_additive_quadruples f g hf)
  obtain ⟨Q, hQcard, hQ⟩ := exists_dense_level_set
    (fun t : G × G × G => additiveQuadrupleCorrelation g t.1 t.2.1 t.2.2)
    (by positivity : 0 ≤ (alpha * delta) ^ 4)
    (fun t => additiveQuadrupleCorrelation_le_one g hg t.1 t.2.1 t.2.2) hquad
  have hcards : (Fintype.card (G × G × G) : ℝ) = (Fintype.card G : ℝ) ^ 3 := by
    simp only [Fintype.card_prod, Nat.cast_mul]
    ring
  rw [hcards] at hQcard
  have hQnonempty : Q.Nonempty := by
    apply Finset.card_pos.mp
    have : (0 : ℝ) < (Q.card : ℝ) := lt_of_lt_of_le (by positivity) hQcard
    exact_mod_cast this
  refine ⟨Q, hQnonempty, hQcard, fun t ht => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := additiveQuadrupleCorrelation_support g H hzero
    (lt_of_lt_of_le (by positivity) (hQ t ht))
  exact ⟨h₁, h₂, h₃, h₄, hQ t ht⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem additiveQuadrupleCorrelation_real_scale {G : Type*} [AddCommGroup G] [Fintype G]
    (g : G → G → ℂ) (c : ℝ) (hc : 0 ≤ c) (a h k : G) :
    additiveQuadrupleCorrelation (fun h x => (c : ℂ) * g h x) a h k =
      c ^ 4 * additiveQuadrupleCorrelation g a h k := by
  unfold additiveQuadrupleCorrelation
  have hmean : (𝔼 x, star ((c : ℂ) * g h x) * ((c : ℂ) * g (h - a) (x + a)) *
      ((c : ℂ) * g k x) * star ((c : ℂ) * g (k - a) (x + a))) =
      (c : ℂ) ^ 4 * (𝔼 x, star (g h x) * g (h - a) (x + a) * g k x * star (g (k - a) (x + a))) := by
    rw [Finset.mul_expect]
    apply Finset.expect_congr rfl
    intro x _
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  rw [hmean, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]

theorem derivative_quadruple_exp_threshold (p : ℝ) :
    (Real.exp (-p) * Real.exp (-(2 * p))) ^ 4 / 2 = Real.exp (-(12 * p)) / 2 := by
  rw [← Real.exp_add, ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem cross_correlations_force_additive_quadruples
    (f₀ f₁ : G → ℂ) (g : G → G → ℂ)
    (hf₀ : ∀ x, ‖f₀ x‖ ≤ 1) (hf₁ : ∀ x, ‖f₁ x‖ ≤ 1) :
    (𝔼 h, ‖𝔼 x, (f₀ x * star (f₁ (x + h))) * star (g h x)‖) ^ 4 ≤
      𝔼 a, 𝔼 h, 𝔼 k, additiveQuadrupleCorrelation g a h k := by
  let C (a : G) := 𝔼 h, ‖𝔼 x, multiplicativeDerivative f₀ a x *
    (star (g h x) * g (h - a) (x + a))‖
  have hfirst : (𝔼 h, ‖𝔼 x, (f₀ x * star (f₁ (x + h))) * star (g h x)‖) ^ 2 ≤
      𝔼 a, C a := by
    have hcs := shifted_test_cauchy_schwarz f₀ (fun x => star (f₁ x))
      (fun h x => star (g h x)) (M := 1) (by simpa only [norm_star] using hf₁)
    have hreindex : (𝔼 h, 𝔼 k, ‖𝔼 x, f₀ x * star (f₀ (x + h - k)) *
        star (g h x) * g k (x + h - k)‖) = 𝔼 a, C a := by
      calc
        _ = 𝔼 h, 𝔼 a, ‖𝔼 x, multiplicativeDerivative f₀ a x *
            (star (g h x) * g (h - a) (x + a))‖ := by
          apply Finset.expect_congr rfl
          intro h _
          apply Fintype.expect_equiv (Equiv.subLeft h)
          intro k
          simp only [Equiv.subLeft_apply, sub_sub_cancel, multiplicativeDerivative,
            ← add_sub_assoc, mul_assoc]
        _ = _ := Finset.expect_comm _ _ _
    rw [← hreindex]
    simpa only [one_pow, one_mul, star_star, mul_assoc] using hcs
  have hsecond (a : G) : C a ^ 2 ≤
      𝔼 h, 𝔼 k, additiveQuadrupleCorrelation g a h k := by
    have hcs := finite_absolute_cauchy_schwarz (multiplicativeDerivative f₀ a)
      (fun h x => star (g h x) * g (h - a) (x + a))
      (multiplicativeDerivative_norm_le_one f₀ hf₀ a)
    simpa only [one_pow, one_mul, C, additiveQuadrupleCorrelation, star_mul,
      star_star, mul_assoc, mul_comm, mul_left_comm] using hcs
  calc
    _ = ((𝔼 h, ‖𝔼 x, (f₀ x * star (f₁ (x + h))) * star (g h x)‖) ^ 2) ^ 2 := by ring
    _ ≤ (𝔼 a, C a) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hfirst 2
    _ ≤ 𝔼 a, C a ^ 2 := expect_square_le C
    _ ≤ _ := Finset.expect_le_expect (fun a _ => hsecond a)

theorem exists_many_cross_correlated_quadruples
    (f₀ f₁ : G → ℂ) (g : G → G → ℂ) (H : Finset G)
    (hf₀ : ∀ x, ‖f₀ x‖ ≤ 1) (hf₁ : ∀ x, ‖f₁ x‖ ≤ 1) (hg : ∀ h x, ‖g h x‖ ≤ 1)
    (hzero : ∀ h, h ∉ H → ∀ x, g h x = 0)
    {alpha delta : ℝ} (halpha : 0 < alpha) (hdelta : 0 < delta)
    (hdense : alpha * Fintype.card G ≤ (H.card : ℝ))
    (hcorr : ∀ h ∈ H, delta ≤ ‖𝔼 x, (f₀ x * star (f₁ (x + h))) * star (g h x)‖) :
    ∃ Q : Finset (G × G × G), Q.Nonempty ∧
      (alpha * delta) ^ 4 / 2 * (Fintype.card G : ℝ) ^ 3 ≤ (Q.card : ℝ) ∧
      ∀ t ∈ Q, t.2.1 ∈ H ∧ t.2.1 - t.1 ∈ H ∧
        t.2.2 ∈ H ∧ t.2.2 - t.1 ∈ H ∧
        (alpha * delta) ^ 4 / 2 ≤ additiveQuadrupleCorrelation g t.1 t.2.1 t.2.2 := by
  classical
  have hcardG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hindicator : (𝔼 h : G, if h ∈ H then delta else 0) =
      (H.card : ℝ) * delta / Fintype.card G := by
    rw [Fintype.expect_eq_sum_div_card]
    simp
  have hmean : alpha * delta ≤
      𝔼 h, ‖𝔼 x, (f₀ x * star (f₁ (x + h))) * star (g h x)‖ := by
    calc
      _ ≤ (H.card : ℝ) * delta / Fintype.card G := by
        apply (le_div_iff₀ hcardG).mpr
        nlinarith [mul_le_mul_of_nonneg_right hdense hdelta.le]
      _ = _ := hindicator.symm
      _ ≤ _ := by
        apply Finset.expect_le_expect
        intro h _
        split_ifs with hh
        · exact hcorr h hh
        · exact norm_nonneg _
  have hsplit : (𝔼 t : G × G × G, additiveQuadrupleCorrelation g t.1 t.2.1 t.2.2) =
      𝔼 a, 𝔼 h, 𝔼 k, additiveQuadrupleCorrelation g a h k := by
    simp only [← Finset.univ_product_univ, Finset.expect_product]
  have hquad : (alpha * delta) ^ 4 ≤
      𝔼 t : G × G × G, additiveQuadrupleCorrelation g t.1 t.2.1 t.2.2 := by
    rw [hsplit]
    exact (pow_le_pow_left₀ (mul_pos halpha hdelta).le hmean 4).trans
      (cross_correlations_force_additive_quadruples f₀ f₁ g hf₀ hf₁)
  obtain ⟨Q, hQcard, hQ⟩ := exists_dense_level_set
    (fun t : G × G × G => additiveQuadrupleCorrelation g t.1 t.2.1 t.2.2)
    (by positivity : 0 ≤ (alpha * delta) ^ 4)
    (fun t => additiveQuadrupleCorrelation_le_one g hg t.1 t.2.1 t.2.2) hquad
  have hcards : (Fintype.card (G × G × G) : ℝ) = (Fintype.card G : ℝ) ^ 3 := by
    simp only [Fintype.card_prod, Nat.cast_mul]
    ring
  rw [hcards] at hQcard
  have hQnonempty : Q.Nonempty := by
    apply Finset.card_pos.mp
    have : (0 : ℝ) < (Q.card : ℝ) := lt_of_lt_of_le (by positivity) hQcard
    exact_mod_cast this
  refine ⟨Q, hQnonempty, hQcard, fun t ht => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := additiveQuadrupleCorrelation_support g H hzero
    (lt_of_lt_of_le (by positivity) (hQ t ht))
  exact ⟨h₁, h₂, h₃, h₄, hQ t ht⟩

end Erdos3

end

section

namespace Erdos3.NativeCrossWitnesses

open scoped BigOperators

attribute [local instance] NativeVectorCorrelation.lie NativeVectorCorrelation.algebra
  NativeVectorCorrelation.topology NativeVectorCorrelation.topologicalAdd
  NativeVectorCorrelation.continuousSMul NativeVectorCorrelation.hausdorff

variable {s N : ℕ} [NeZero N] {p : ℝ} {f₀ f₁ : ZMod N → ℂ}
  {m : ZMod N → ZMod N → ℂ} {H : Finset (ZMod N)}
  (U : NativeCrossWitnesses s N p f₀ f₁ m H)

theorem exists_quadruples (hf₀ : ∀ x, ‖f₀ x‖ ≤ 1) (hf₁ : ∀ x, ‖f₁ x‖ ≤ 1)
    (hm : ∀ h x, ‖m h x‖ ≤ 1)
    (hdense : Real.exp (-p) * Fintype.card (ZMod N) ≤ (H.card : ℝ)) :
    ∃ Q : Finset (ZMod N × ZMod N × ZMod N), Q.Nonempty ∧
      Real.exp (-(12 * p)) / 2 * (Fintype.card (ZMod N) : ℝ) ^ 3 ≤ (Q.card : ℝ) ∧
      ∀ t ∈ Q, t.2.1 ∈ H ∧ t.2.1 - t.1 ∈ H ∧ t.2.2 ∈ H ∧ t.2.2 - t.1 ∈ H ∧
        Real.exp (-(8 * p)) / 2 ≤ additiveQuadrupleCorrelation U.extension t.1 t.2.1 t.2.2 := by
  let g (h x : ZMod N) := (Real.exp (-p) : ℂ) * U.extension h x
  have hg (h x : ZMod N) : ‖g h x‖ ≤ 1 := by
    dsimp only [g]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (-p) * Real.exp p :=
        mul_le_mul_of_nonneg_left (U.extension_norm hm h x) (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hzero (h : ZMod N) (hh : h ∉ H) (x : ZMod N) : g h x = 0 := by
    simp only [g, U.extension_of_not_mem h hh, mul_zero]
  have hmean (h : ZMod N) :
      (𝔼 x, (f₀ x * star (f₁ (x + h))) * star (g h x)) =
        (Real.exp (-p) : ℂ) * (𝔼 x, (f₀ x * star (f₁ (x + h))) * star (U.extension h x)) := by
    rw [Finset.mul_expect]
    apply Finset.expect_congr rfl
    intro x _
    simp only [g, star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  have hcorr (h : ZMod N) (hh : h ∈ H) :
      Real.exp (-(2 * p)) ≤ ‖𝔼 x, (f₀ x * star (f₁ (x + h))) * star (g h x)‖ := by
    rw [hmean, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hu : Real.exp (-p) ≤
        ‖𝔼 x, (f₀ x * star (f₁ (x + h))) * star (U.extension h x)‖ := by
      simpa only [U.extension_of_mem h hh] using U.product_correlation ⟨h, hh⟩
    calc
      _ = Real.exp (-p) * Real.exp (-p) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hu (Real.exp_nonneg _)
  obtain ⟨Q, hQ, hsize, hquad⟩ := exists_many_cross_correlated_quadruples f₀ f₁ g H
    hf₀ hf₁ hg hzero (Real.exp_pos (-p)) (Real.exp_pos (-(2 * p))) hdense hcorr
  have hscale (a h k : ZMod N) : additiveQuadrupleCorrelation g a h k =
      Real.exp (-(4 * p)) * additiveQuadrupleCorrelation U.extension a h k := by
    rw [show g = (fun h x => (Real.exp (-p) : ℂ) * U.extension h x) from rfl,
      additiveQuadrupleCorrelation_real_scale U.extension (Real.exp (-p)) (Real.exp_nonneg _) a h k]
    congr 1
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  refine ⟨Q, hQ, ?_, ?_⟩
  · simpa only [derivative_quadruple_exp_threshold] using hsize
  · intro t ht
    obtain ⟨h₁, h₂, h₃, h₄, hc⟩ := hquad t ht
    refine ⟨h₁, h₂, h₃, h₄, ?_⟩
    rw [derivative_quadruple_exp_threshold, hscale] at hc
    have heq : Real.exp (-(4 * p)) * (Real.exp (-(8 * p)) / 2) = Real.exp (-(12 * p)) / 2 := by
      rw [← mul_div_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [← heq] at hc
    exact le_of_mul_le_mul_left hc (Real.exp_pos _)

theorem exists_quadruples_budget (hH : H.Nonempty)
    (hf₀ : ∀ x, ‖f₀ x‖ ≤ 1) (hf₁ : ∀ x, ‖f₁ x‖ ≤ 1) (hm : ∀ h x, ‖m h x‖ ≤ 1)
    (hdense : Real.exp (-p) * Fintype.card (ZMod N) ≤ (H.card : ℝ)) :
    ∃ Q : Finset (ZMod N × ZMod N × ZMod N), Q.Nonempty ∧
      Real.exp (-(13 * p + 2)) * (Fintype.card (ZMod N) : ℝ) ^ 3 ≤ (Q.card : ℝ) ∧
      ∀ t ∈ Q, t.2.1 ∈ H ∧ t.2.1 - t.1 ∈ H ∧ t.2.2 ∈ H ∧ t.2.2 - t.1 ∈ H ∧
        Real.exp (-(13 * p + 2)) ≤ additiveQuadrupleCorrelation U.extension t.1 t.2.1 t.2.2 := by
  obtain ⟨h, hh⟩ := hH
  have hp : 0 ≤ p := (Nat.cast_nonneg (U ⟨h, hh⟩).dim).trans (U ⟨h, hh⟩).complexity.1.1
  have h12 : Real.exp (-(13 * p + 2)) ≤ Real.exp (-(12 * p)) / 2 :=
    (Real.exp_le_exp.mpr (by linarith only [hp])).trans (exp_sub_one_le_half_exp (-(12 * p)))
  have h8 : Real.exp (-(13 * p + 2)) ≤ Real.exp (-(8 * p)) / 2 :=
    (Real.exp_le_exp.mpr (by linarith only [hp])).trans (exp_sub_one_le_half_exp (-(8 * p)))
  obtain ⟨Q, hQ, hsize, hcorr⟩ := U.exists_quadruples hf₀ hf₁ hm hdense
  refine ⟨Q, hQ, (mul_le_mul_of_nonneg_right h12 (by positivity)).trans hsize, ?_⟩
  intro t ht
  obtain ⟨h₁, h₂, h₃, h₄, hc⟩ := hcorr t ht
  exact ⟨h₁, h₂, h₃, h₄, h8.trans hc⟩

end Erdos3.NativeCrossWitnesses

end

section

namespace Erdos3.NativeCrossWitnesses

variable {s N : ℕ} [NeZero N] {p : ℝ} {f₀ f₁ : ZMod N → ℂ}
  {m : ZMod N → ZMod N → ℂ} {H S : Finset (ZMod N)}
  (U : NativeCrossWitnesses s N p f₀ f₁ m H)

noncomputable def restrict (hSH : S ⊆ H) : NativeCrossWitnesses s N p f₀ f₁ m S :=
  fun h => U ⟨h.val, hSH h.property⟩

theorem restrict_extension_of_mem (hSH : S ⊆ H) (h : ZMod N) (hh : h ∈ S) (x : ZMod N) :
    (U.restrict hSH).extension h x = U.extension h x := by
  rw [extension_of_mem _ h hh, U.extension_of_mem h (hSH hh)]
  rfl

theorem restrict_quadruple (hSH : S ⊆ H) (a h k : ZMod N)
    (h₁ : h ∈ S) (h₂ : h - a ∈ S) (h₃ : k ∈ S) (h₄ : k - a ∈ S) :
    additiveQuadrupleCorrelation (U.restrict hSH).extension a h k =
      additiveQuadrupleCorrelation U.extension a h k := by
  simp only [additiveQuadrupleCorrelation, U.restrict_extension_of_mem hSH h h₁,
    U.restrict_extension_of_mem hSH (h - a) h₂,
    U.restrict_extension_of_mem hSH k h₃, U.restrict_extension_of_mem hSH (k - a) h₄]

theorem exists_short_quadruples (hH : H.Nonempty)
    (hf₀ : ∀ x, ‖f₀ x‖ ≤ 1) (hf₁ : ∀ x, ‖f₁ x‖ ≤ 1) (hm : ∀ h x, ‖m h x‖ ≤ 1)
    (hdense : Real.exp (-p) * Fintype.card (ZMod N) ≤ (H.card : ℝ)) :
    ∃ S : Finset (ZMod N), S ⊆ H ∧ S.Nonempty ∧ CyclicShortShiftSet S ∧
      Real.exp (-(p + 1)) * Fintype.card (ZMod N) ≤ (S.card : ℝ) ∧
      ∃ Q : Finset (ZMod N × ZMod N × ZMod N), Q.Nonempty ∧
        Real.exp (-(13 * (p + 1) + 2)) * (Fintype.card (ZMod N) : ℝ) ^ 3 ≤ (Q.card : ℝ) ∧
        ∀ t ∈ Q, t.2.1 ∈ S ∧ t.2.1 - t.1 ∈ S ∧ t.2.2 ∈ S ∧ t.2.2 - t.1 ∈ S ∧
          -(t.2.1.val : ℤ) + (t.2.1 - t.1).val + t.2.2.val - (t.2.2 - t.1).val = 0 ∧
          Real.exp (-(13 * (p + 1) + 2)) ≤
            additiveQuadrupleCorrelation U.extension t.1 t.2.1 t.2.2 := by
  obtain ⟨S, hSH, hS, hsize, hshort⟩ := exists_cyclicShortShiftSet H hH
  have hhalf : Real.exp (-(p + 1)) ≤ Real.exp (-p) / 2 := by
    rw [show -(p + 1) = -p - 1 by ring]
    exact exp_sub_one_le_half_exp (-p)
  have hdenseS : Real.exp (-(p + 1)) * Fintype.card (ZMod N) ≤ (S.card : ℝ) := by
    calc
      _ ≤ (Real.exp (-p) / 2) * Fintype.card (ZMod N) :=
        mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg _)
      _ = (Real.exp (-p) * Fintype.card (ZMod N)) / 2 := by ring
      _ ≤ (H.card : ℝ) / 2 := div_le_div_of_nonneg_right hdense (by norm_num)
      _ ≤ _ := hsize
  let V := (U.restrict hSH).mono (show p ≤ p + 1 by linarith)
  obtain ⟨Q, hQ, hQsize, hQcorr⟩ := V.exists_quadruples_budget hS hf₀ hf₁ hm hdenseS
  refine ⟨S, hSH, hS, hshort, hdenseS, Q, hQ, hQsize, ?_⟩
  intro t ht
  obtain ⟨h₁, h₂, h₃, h₄, hc⟩ := hQcorr t ht
  refine ⟨h₁, h₂, h₃, h₄, hshort.quadruple_relation t.1 t.2.1 t.2.2 h₁ h₂ h₃ h₄, ?_⟩
  change Real.exp (-(13 * (p + 1) + 2)) ≤
    additiveQuadrupleCorrelation (U.restrict hSH).extension t.1 t.2.1 t.2.2 at hc
  rwa [U.restrict_quadruple hSH t.1 t.2.1 t.2.2 h₁ h₂ h₃ h₄] at hc

end Erdos3.NativeCrossWitnesses

end

section

namespace Erdos3.NativeCorrelationStructure

open scoped BigOperators

variable {s r N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
  (W : NativeCorrelationStructure s r N p f)

theorem exists_bounded_correlator_quadruples (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∃ Q : Finset (ZMod N × ZMod N × ZMod N), Q.Nonempty ∧
      Real.exp (-(12 * p)) / 2 * (Fintype.card (ZMod N) : ℝ) ^ 3 ≤ (Q.card : ℝ) ∧
      ∀ t ∈ Q, t.2.1 ∈ W.shifts ∧ t.2.1 - t.1 ∈ W.shifts ∧
        t.2.2 ∈ W.shifts ∧ t.2.2 - t.1 ∈ W.shifts ∧
        Real.exp (-(12 * p)) / 2 ≤ additiveQuadrupleCorrelation W.boundedCorrelator t.1 t.2.1 t.2.2 := by
  obtain ⟨Q, hQ, hdense, hcorr⟩ := exists_many_correlated_additive_quadruples
    f W.boundedCorrelator W.shifts hf W.boundedCorrelator_norm W.boundedCorrelator_of_not_mem
    (Real.exp_pos (-p)) (Real.exp_pos (-(2 * p))) W.density W.boundedCorrelator_correlation
  refine ⟨Q, hQ, ?_, ?_⟩
  · simpa only [derivative_quadruple_exp_threshold] using hdense
  · intro t ht
    simpa only [derivative_quadruple_exp_threshold] using hcorr t ht

end Erdos3.NativeCorrelationStructure

end

section

namespace Erdos3.NativeCorrelationStructure

open scoped BigOperators

variable {s r N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
  (W : NativeCorrelationStructure s r N p f)

noncomputable def selectedCorrelator (h x : ZMod N) : ℂ :=
  if hh : h ∈ W.shifts then W.selectedProduct ⟨h, hh⟩ x else 0

theorem selectedCorrelator_of_mem (h : ZMod N) (hh : h ∈ W.shifts) (x : ZMod N) :
    W.selectedCorrelator h x = W.selectedProduct ⟨h, hh⟩ x := by
  simp only [selectedCorrelator, dite_eq_left hh]

theorem selectedCorrelator_of_not_mem (h : ZMod N) (hh : h ∉ W.shifts) (x : ZMod N) :
    W.selectedCorrelator h x = 0 := by
  simp only [selectedCorrelator, dite_eq_right hh]

theorem boundedCorrelator_eq_scale :
    W.boundedCorrelator = fun h x => (Real.exp (-p) : ℂ) * W.selectedCorrelator h x := by
  funext h x
  by_cases hh : h ∈ W.shifts
  · rw [W.boundedCorrelator_of_mem h hh, W.selectedCorrelator_of_mem h hh]
    rfl
  · rw [W.boundedCorrelator_of_not_mem h hh, W.selectedCorrelator_of_not_mem h hh, mul_zero]

theorem boundedCorrelator_quadruple_scale (a h k : ZMod N) :
    additiveQuadrupleCorrelation W.boundedCorrelator a h k =
      Real.exp (-(4 * p)) * additiveQuadrupleCorrelation W.selectedCorrelator a h k := by
  rw [W.boundedCorrelator_eq_scale,
    additiveQuadrupleCorrelation_real_scale W.selectedCorrelator (Real.exp (-p)) (Real.exp_nonneg _) a h k]
  congr 1
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem exists_selected_correlator_quadruples (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∃ Q : Finset (ZMod N × ZMod N × ZMod N), Q.Nonempty ∧
      Real.exp (-(12 * p)) / 2 * (Fintype.card (ZMod N) : ℝ) ^ 3 ≤ (Q.card : ℝ) ∧
      ∀ t ∈ Q, t.2.1 ∈ W.shifts ∧ t.2.1 - t.1 ∈ W.shifts ∧
        t.2.2 ∈ W.shifts ∧ t.2.2 - t.1 ∈ W.shifts ∧
        Real.exp (-(8 * p)) / 2 ≤ additiveQuadrupleCorrelation W.selectedCorrelator t.1 t.2.1 t.2.2 := by
  obtain ⟨Q, hQ, hdense, hcorr⟩ := W.exists_bounded_correlator_quadruples hf
  refine ⟨Q, hQ, hdense, ?_⟩
  intro t ht
  obtain ⟨h₁, h₂, h₃, h₄, hc⟩ := hcorr t ht
  refine ⟨h₁, h₂, h₃, h₄, ?_⟩
  rw [W.boundedCorrelator_quadruple_scale] at hc
  have heq : Real.exp (-(4 * p)) * (Real.exp (-(8 * p)) / 2) = Real.exp (-(12 * p)) / 2 := by
    rw [← mul_div_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [← heq] at hc
  exact le_of_mul_le_mul_left hc (Real.exp_pos (-(4 * p)))

end Erdos3.NativeCorrelationStructure

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ExternalPhysicalMemberPivotMasks
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct NNReal

variable {L σ I : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L s d)

noncomputable def externalNetNiltest (f : D.Space → ℂ) (K : ℝ≥0)
    (hcap : ∀ x, ‖f x‖ ≤ 1) (hLip : letI := D.metricSpace; LipschitzWith K f)
    {w : σ → ℕ} (orbit : D.filtration.realification.PolynomialOrbit w) : D.Niltest w where
  orbit := orbit
  observable := f
  normBound := 1
  lipBound := K
  norm_le := hcap
  lipschitz := hLip

theorem externalNetNiltest_complexity
    (f : D.Space → ℂ) (K : ℝ≥0)
    (hcap : ∀ x, ‖f x‖ ≤ 1) (hLip : letI := D.metricSpace; LipschitzWith K f)
    {w : σ → ℕ} (orbit : D.filtration.realification.PolynomialOrbit w)
    {p : ℝ} (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p)
    (hK : (K : ℝ) ≤ Real.exp p) :
    (D.externalNetNiltest f K hcap hLip orbit).ComplexityLE (p + 3) := by
  refine ⟨hD.mono D (by linarith), ?_⟩
  change Real.log (2 + (1 : ℝ) + (K : ℝ)) ≤ p + 3
  apply (Real.log_le_iff_le_exp (by positivity)).2
  have he : 1 ≤ Real.exp p := Real.one_le_exp_iff.mpr hp
  have hthree : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  calc
    2 + 1 + (K : ℝ) ≤ 4 * Real.exp p := by linarith
    _ ≤ Real.exp 3 * Real.exp p := mul_le_mul_of_nonneg_right hthree (Real.exp_nonneg p)
    _ = Real.exp (p + 3) := by rw [← Real.exp_add, add_comm]

theorem exists_external_net_ordinary_test_family
    (centers : I → D.Space → ℂ) (K : ℝ≥0)
    (hcap : ∀ i x, ‖centers i x‖ ≤ 1)
    (hLip : letI := D.metricSpace; ∀ i, LipschitzWith K (centers i))
    (hpositive : ∀ i x, (centers i x).im = 0 ∧ 0 ≤ (centers i x).re ∧ (centers i x).re ≤ 1)
    {p : ℝ} (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p) (hK : (K : ℝ) ≤ Real.exp p)
    {w : σ → ℕ} :
    ∃ tests : I → D.filtration.realification.PolynomialOrbit w → D.Niltest w,
      ∀ i orbit, (tests i orbit).observable = centers i ∧
        (tests i orbit).orbit = orbit ∧ (tests i orbit).UnitIntervalValued ∧
        (tests i orbit).ComplexityLE (p + 3) ∧
        ∀ x, (tests i orbit).eval x = centers i (QuotientGroup.mk
          (D.filtration.realification.polynomialOrbitEval w x orbit)) := by
  refine ⟨fun i orbit => D.externalNetNiltest (centers i) K (hcap i) (hLip i) orbit, ?_⟩
  intro i orbit
  exact ⟨rfl, rfl, hpositive i,
    D.externalNetNiltest_complexity (centers i) K (hcap i) (hLip i) orbit hp hD hK,
    fun _ => rfl⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup CircleFourier
open scoped TensorProduct BigOperators NNReal

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L s d)
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem exists_uniform_controlled_vertical_operators {p : ℝ} (hp : 0 ≤ p)
    (hD : D.GeometryComplexityLE p) (δ : ℝ) (hδ : 0 < δ) (hδp : δ⁻¹ ≤ Real.exp p) :
    letI := D.metricSpace
    ∃ (J : Type) (inst : Fintype J), letI := inst
    ∃ (η : J → L →ₗ[ℚ] ℚ) (V : J → (D.Space → ℂ) → D.Space → ℂ),
      (Fintype.card J : ℝ) ≤ Real.exp (verticalDecompositionBudget p) ∧
      (∀ j i, rationalLogHeight (η j (D.basis i)) ≤ verticalDecompositionBudget p) ∧
      (∀ j (f g : D.Space → ℂ) (K H : ℝ≥0), LipschitzWith K f → LipschitzWith H g →
        ∀ ε : ℝ, (∀ x, ‖f x - g x‖ ≤ ε) → ∀ x, ‖V j f x - V j g x‖ ≤ ε) ∧
      ∀ (f : D.Space → ℂ) (K B : ℝ≥0), LipschitzWith K f → (∀ x, ‖f x‖ ≤ B) →
        (K : ℝ) ≤ Real.exp p →
        (∀ j, LipschitzWith K (V j f) ∧ (∀ x, ‖V j f x‖ ≤ B)) ∧
        (∀ j (z : D.RealGroup), z ∈ D.filtration.realification.subgroup s → ∀ x,
          V j f (z • x) = character ((realifyFunctional (η j) z.coord : ℝ) : CircleFourier.Circle) * V j f x) ∧
        (∀ (z : D.RealGroup) (c : ℂ), (∀ x, f (z • x) = c * f x) →
          ∀ j x, V j f (z • x) = c * V j f x) ∧
        ∀ x, ‖(∑ j, V j f x) - f x‖ ≤ δ := by
  classical
  let := D.metricSpace
  obtain ⟨b, w, N, hlayers, _, hbinv, hN, hNp, _, _, A, hcomm, horbit, hact⟩ :=
    D.exists_controlled_central_actions hp hD
  let S : Set (Fin (finrank ℚ L)) := {j | s ≤ w j}
  let q := centralActionBudget p
  have hq : 0 ≤ q := centralActionBudget_nonneg hp
  have hpq : p ≤ q := le_centralActionBudget hp
  have hd : (Fintype.card S : ℝ) ≤ p := by
    apply (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans
    simpa only [Fintype.card_fin, finrank_eq_card_basis D.basis] using hD.1
  let O : ℝ≥0 := ⟨Real.exp q, (Real.exp_pos q).le⟩
  obtain ⟨J, inst, ν, V, hcard, hν, hcontract, hdecomp⟩ :=
    exists_uniform_controlled_commuting_circle_operators A hcomm O horbit δ q hδ hq
      (hd.trans hpq) le_rfl (hδp.trans (Real.exp_le_exp.mpr hpq))
  let η : J → L →ₗ[ℚ] ℚ := fun j => basisFrequency b S N (ν j)
  let R : ℝ := (2 * q + 2) ^ 4 + q + (p + 3) ^ 5
  have hpow : 0 ≤ (p + 3) ^ 5 := by positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hqR : q ≤ R := by dsimp [R]; nlinarith [sq_nonneg ((2 * q + 2) ^ 2)]
  have hfreq : (2 * q + 2) ^ 4 ≤ R := by dsimp [R]; linarith
  have hbas : (p + 3) ^ 5 ≤ R := by dsimp [R]; nlinarith [sq_nonneg ((2 * q + 2) ^ 2)]
  have hNq : (p + 3) ^ 9 ≤ q := by dsimp [q, centralActionBudget]; linarith
  have hterm : 2 * q * (2 * q + 2) ^ 4 ≤ verticalDecompositionBudget p := by
    change _ ≤ _ + (R + 2) ^ 4
    exact le_add_of_nonneg_right (by positivity)
  have hheight : (R + 2) ^ 4 ≤ verticalDecompositionBudget p := by
    change _ ≤ 2 * q * (2 * q + 2) ^ 4 + _
    have h : 0 ≤ 2 * q * (2 * q + 2) ^ 4 := by positivity
    linarith
  have hcentral (i : S) (z : L) : ⁅b i, z⁆ = 0 := by
    apply D.filtration.top_layer_central
    rw [hlayers s]
    exact Submodule.subset_span ⟨i, i.property, rfl⟩
  have hucentral (i : S) (z : ℝ ⊗[ℚ] L) : ⁅(N : ℝ) • b.baseChange ℝ i, z⁆ = 0 :=
    scaled_real_basis_central b i (hcentral i) N z
  refine ⟨J, inst, η, V, hcard.trans (Real.exp_le_exp.mpr hterm), ?_, hcontract, ?_⟩
  · intro j i
    exact (basisFrequency_logHeight_le D.basis b S N hN (ν j) hR (hd.trans (hpq.trans hqR))
      (hNp.trans (Real.exp_le_exp.mpr (hNq.trans hqR)))
      (fun a => (hν j a).trans (Real.exp_le_exp.mpr hfreq))
      (fun a c => (hbinv a c).trans hbas) i).trans hheight
  · intro f K B hf hb hK
    obtain ⟨hv, hchar, hpres, herr⟩ :=
      hdecomp f K B hf hb (hK.trans (Real.exp_le_exp.mpr hpq))
    refine ⟨hv, ?_, ?_, herr⟩
    · intro j z hz x
      apply central_span_character (fun i : S => (N : ℝ) • b.baseChange ℝ i) hucentral
        (realifyFunctional (η j)) (V j f) ?_ ?_ x
      · intro i r y
        have h := hchar j i (r : CircleFourier.Circle) y
        rw [hact] at h
        change _ = character ((r * realifyFunctional (basisFrequency b S N (ν j))
          ((N : ℝ) • b.baseChange ℝ i) : ℝ) : CircleFourier.Circle) * _
        rw [realify_basisFrequency_direction b S N hN (ν j) i]
        simpa only [← AddCircle.coe_zsmul, zsmul_eq_mul, mul_comm] using h
      · exact D.filtration.realLayer_le_span_scaled_basis b s S (hlayers s) N hN hz
    · intro z c hc
      apply hpres (fun x => z • x) c ?_ hc
      intro i t x
      obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
      rw [hact, hact, ← mul_smul, ← mul_smul]
      rw [(realBCHLine_commute _ (hucentral i) r z).eq]

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct NNReal

variable {L σ I X : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L s d)

theorem exists_external_physical_member_net [Nonempty X] {w : σ → ℕ}
    (T : X → D.Niltest w) (centers : I → D.Space → ℂ) {ε p : ℝ}
    (hnet : ∀ x, ∃ i, ∀ y, ‖(T x).observable y - centers i y‖ ≤ ε)
    (hunit : ∀ x, (T x).UnitIntervalValued)
    (hcomplexity : ∀ x, (T x).ComplexityLE p) :
    ∃ rep : I → X,
      (∀ i, (T (rep i)).UnitIntervalValued ∧ (T (rep i)).ComplexityLE p) ∧
      ∀ x, ∃ i, ∀ y, ‖(T x).observable y - (T (rep i)).observable y‖ ≤ 2 * ε := by
  obtain ⟨rep, hrep⟩ := exists_uniform_family_member_net
    (fun x => (T x).observable) centers hnet
  exact ⟨rep, fun i => ⟨hunit (rep i), hcomplexity (rep i)⟩, hrep⟩

theorem exists_external_physical_member_net_of_half [Nonempty X] {w : σ → ℕ}
    (T : X → D.Niltest w) (centers : I → D.Space → ℂ) {ε p : ℝ}
    (hnet : ∀ x, ∃ i, ∀ y, ‖(T x).observable y - centers i y‖ ≤ ε / 2)
    (hunit : ∀ x, (T x).UnitIntervalValued)
    (hcomplexity : ∀ x, (T x).ComplexityLE p) :
    ∃ rep : I → X,
      (∀ i, (T (rep i)).UnitIntervalValued ∧ (T (rep i)).ComplexityLE p) ∧
      ∀ x, ∃ i, ∀ y, ‖(T x).observable y - (T (rep i)).observable y‖ ≤ ε := by
  have h := D.exists_external_physical_member_net T centers hnet hunit hcomplexity
  have he : 2 * (ε / 2) = ε := by ring
  simpa only [he] using h

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open CircleFourier
open scoped TensorProduct BigOperators

variable {σ X L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L s d) {w : σ → ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

private theorem contractiveFamily_integer_error {J : Type*} [Fintype J]
    (T : X → D.Niltest w) (U : J → X → D.Niltest w)
    (hU : ∀ j a, (U j a).orbit = (T a).orbit) (δ : ℝ)
    (herr : ∀ a x, ‖(T a).observable x - ∑ j, (U j a).observable x‖ ≤ δ) :
    ∀ a (x : σ → ℤ), ‖(T a).eval x - ∑ j, (U j a).eval x‖ ≤ δ := by
  intro a x
  simpa only [Niltest.eval, hU] using
    herr a (QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval w x (T a).orbit))

private theorem contractiveFamily_real_error {J : Type*} [Fintype J]
    (T : X → D.Niltest w) (U : J → X → D.Niltest w)
    (hU : ∀ j a, (U j a).orbit = (T a).orbit) (δ : ℝ)
    (herr : ∀ a x, ‖(T a).observable x - ∑ j, (U j a).observable x‖ ≤ δ) :
    ∀ a (x : σ → ℝ), ‖(T a).evalReal x - ∑ j, (U j a).evalReal x‖ ≤ δ := by
  intro a x
  simpa only [Niltest.evalReal, hU] using
    herr a (QuotientGroup.mk (D.filtration.realification.polynomialOrbitRealEval w x (T a).orbit))

theorem exists_externalFamily_contractive_vertical_expansion {p : ℝ} (hp : 0 ≤ p)
    (hD : D.GeometryComplexityLE p) (T : X → D.Niltest w)
    (hT : ∀ a, (T a).ComplexityLE p) (δ : ℝ) (hδ : 0 < δ)
    (hδp : δ⁻¹ ≤ Real.exp p) :
    ∃ (J : Type) (inst : Fintype J), letI := inst
    ∃ (eta : J → L →ₗ[ℚ] ℚ) (U : J → X → D.Niltest w),
      (Fintype.card J : ℝ) ≤ Real.exp (verticalDecompositionBudget p) ∧
      (∀ j i, rationalLogHeight (eta j (D.basis i)) ≤ verticalDecompositionBudget p) ∧
      (∀ j a, (U j a).ComplexityLE p ∧ (U j a).orbit = (T a).orbit ∧
        (U j a).normBound = (T a).normBound ∧ (U j a).lipBound = (T a).lipBound) ∧
      (∀ j a (z : D.RealGroup), z ∈ D.filtration.realification.subgroup s → ∀ x,
        (U j a).observable (z • x) =
          character ((realifyFunctional (eta j) z.coord : ℝ) : CircleFourier.Circle) *
            (U j a).observable x) ∧
      (∀ j a, (∃ x, (U j a).observable x ≠ 0) → ∀ z : D.RealGroup,
        z ∈ D.filtration.realification.subgroup s → z ∈ D.realLattice →
          ∃ n : ℤ, realifyFunctional (eta j) z.coord = n) ∧
      (∀ a (z : D.RealGroup) (c : ℂ),
        (∀ x, (T a).observable (z • x) = c * (T a).observable x) →
          ∀ j x, (U j a).observable (z • x) = c * (U j a).observable x) ∧
      (∀ j a b (ε : ℝ), (∀ x, ‖(T a).observable x - (T b).observable x‖ ≤ ε) →
        ∀ x, ‖(U j a).observable x - (U j b).observable x‖ ≤ ε) ∧
      (∀ a x, ‖(T a).observable x - ∑ j, (U j a).observable x‖ ≤ δ) ∧
      (∀ a (x : σ → ℤ), ‖(T a).eval x - ∑ j, (U j a).eval x‖ ≤ δ) ∧
      ∀ a (x : σ → ℝ), ‖(T a).evalReal x - ∑ j, (U j a).evalReal x‖ ≤ δ := by
  classical
  let := D.metricSpace
  obtain ⟨J, inst, eta, V, hcard, hheight, hcontract, hdecomp⟩ :=
    D.exists_uniform_controlled_vertical_operators hp hD δ hδ hδp
  have hK (a : X) : ((T a).lipBound : ℝ) ≤ Real.exp p := by
    have h := Niltest.observable_budget (hT a)
    have hB := (T a).normBound.coe_nonneg
    linarith
  have hprops := fun a =>
    hdecomp (T a).observable (T a).lipBound (T a).normBound
      (T a).lipschitz (T a).norm_le (hK a)
  let v : X → J → D.Space → ℂ := fun a j => V j (T a).observable
  have hv := fun a => (hprops a).1
  have hchar := fun a => (hprops a).2.1
  have hpres := fun a => (hprops a).2.2.1
  have herr := fun a => (hprops a).2.2.2
  let U : J → X → D.Niltest w := fun j a =>
    { orbit := (T a).orbit
      observable := v a j
      normBound := (T a).normBound
      lipBound := (T a).lipBound
      norm_le := (hv a j).2
      lipschitz := (hv a j).1 }
  have herror : ∀ a x, ‖(T a).observable x - ∑ j, (U j a).observable x‖ ≤ δ := by
    intro a x
    simpa only [norm_sub_rev] using herr a x
  refine ⟨J, inst, eta, U, hcard, hheight, fun _ a => ⟨hT a, rfl, rfl, rfl⟩,
    fun j a => hchar a j, ?_, hpres, ?_, herror,
    contractiveFamily_integer_error D T U (fun _ _ => rfl) δ herror,
    contractiveFamily_real_error D T U (fun _ _ => rfl) δ herror⟩
  · intro j a hne z hz hGamma
    exact vertical_frequency_integral_on_lattice D.filtration D.realLattice (eta j) (v a j)
      (hchar a j) hne z hz hGamma
  · intro j a b ε hab x
    exact hcontract j (T a).observable (T b).observable (T a).lipBound (T b).lipBound
      (T a).lipschitz (T b).lipschitz ε hab x

theorem externalFamily_vertical_member_net
    {J I : Type*} (T : X → D.Niltest w) (U : J → X → D.Niltest w)
    (center : I → X) (ε : ℝ)
    (hcontract : ∀ j a b (r : ℝ),
      (∀ x, ‖(T a).observable x - (T b).observable x‖ ≤ r) →
        ∀ x, ‖(U j a).observable x - (U j b).observable x‖ ≤ r)
    (hnet : ∀ a, ∃ i, ∀ x, ‖(T a).observable x - (T (center i)).observable x‖ ≤ ε) :
    ∀ j a, ∃ i, ∀ x, ‖(U j a).observable x - (U j (center i)).observable x‖ ≤ ε := by
  intro j a
  obtain ⟨i, hi⟩ := hnet a
  exact ⟨i, hcontract j a (center i) ε hi⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct Classical

theorem exists_external_physical_member_pivot_masks
    {L σ X I : Type*} [LieRing L] [LieAlgebra ℚ L]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    [Fintype I] [Nonempty X] {s d : ℕ}
    (D : RationalFilteredNilmanifold L s d) {w : σ → ℕ}
    (T : X → D.Niltest w) (centers : I → D.Space → ℂ) {ε p : ℝ}
    (hnet : ∀ x, ∃ i, ∀ y, ‖(T x).observable y - centers i y‖ ≤ ε / 2)
    (hunit : ∀ x, (T x).UnitIntervalValued)
    (hcomplex : ∀ x, (T x).ComplexityLE p) :
    ∃ rep : I → X,
      (∀ i, (T (rep i)).UnitIntervalValued ∧ (T (rep i)).ComplexityLE p) ∧
      (∀ x, ∃ i, ∀ y, ‖(T x).observable y - (T (rep i)).observable y‖ ≤ ε) ∧
      ∀ {τ Ω J Freq : Type*} [Fintype Ω] [Fintype J] {v : τ → ℕ}
        (U : Freq → X → D.Niltest w),
      (∀ f a b (e : ℝ),
        (∀ y, ‖(T a).observable y - (T b).observable y‖ ≤ e) →
          ∀ y, ‖(U f a).observable y - (U f b).observable y‖ ≤ e) →
      ∀ {q : ℝ}, (∀ f x, (U f x).ComplexityLE q) →
      ∀ (r : ℕ) (code : Fin r → Option Freq)
        (outer : FiniteProbabilityWeights Ω) (H : Finset Ω), 0 < outer.mass H →
      ∀ (localLaw : Ω → FiniteProbabilityWeights J)
        (localOrbit : Ω → D.filtration.realification.PolynomialOrbit v)
        (physical : Ω → J → X) (point : Ω → J → τ → ℤ) (weight : X → ℂ)
        {B δ : ℝ}, 0 ≤ B → 0 < δ → B * ε ≤ δ / 2 →
      (∀ x, ‖weight x‖ ≤ B) →
      (∀ a ∈ H, ∀ i f, code i = some f → δ ≤
        ‖(localLaw a).complexMean (fun j => weight (physical a j) *
          ((U f (physical a j)).withOrbit (localOrbit a)).eval (point a j))‖) →
      ∃ hcomponentNet : ∀ f x, ∃ i, ∀ y,
          ‖(U f x).observable y - (U f (rep i)).observable y‖ ≤ ε,
        (∀ f i, (U f (rep i)).ComplexityLE q) ∧
        ∃ (chosen : KernelProjectionPresentPivot code → I)
          (masked : KernelProjectionPresentPivot code → X → ℂ) (H' : Finset Ω),
          (∀ k x, masked k x = if externalNetIndex
            (fun x => (U (kernelProjectionSelectedPivot code k) x).observable)
            (fun i => (U (kernelProjectionSelectedPivot code k) (rep i)).observable)
            (hcomponentNet (kernelProjectionSelectedPivot code k)) x = chosen k
            then weight x else 0) ∧
          (∀ k x, ‖masked k x‖ ≤ B) ∧ H' ⊆ H ∧ 0 < outer.mass H' ∧
          outer.mass H / (Fintype.card I : ℝ) ^ r ≤ outer.mass H' ∧
          (∀ a k, ((U (kernelProjectionSelectedPivot code k) (rep (chosen k))).withOrbit
            (localOrbit a)).ComplexityLE q) ∧
          ∀ a ∈ H', ∀ k, δ / (2 * Fintype.card I) ≤
            ‖(localLaw a).complexMean (fun j => masked k (physical a j) *
              ((U (kernelProjectionSelectedPivot code k) (rep (chosen k))).withOrbit
                (localOrbit a)).eval (point a j))‖ := by
  obtain ⟨rep, hrep, hmemberNet⟩ :=
    D.exists_external_physical_member_net_of_half T centers hnet hunit hcomplex
  refine ⟨rep, hrep, hmemberNet, ?_⟩
  intro τ Ω J Freq _ _ v U hcontract q hU r code outer H hH
    localLaw localOrbit physical point weight B δ hB hδ herror hweight hscore
  let : Nonempty I := by
    obtain ⟨i, _⟩ := hnet (Classical.choice (inferInstance : Nonempty X))
    exact ⟨i⟩
  have hcomponentNet := D.externalFamily_vertical_member_net T U rep ε hcontract hmemberNet
  refine ⟨hcomponentNet, fun f i => hU f (rep i), ?_⟩
  exact exists_external_kernel_pivot_masks D code U rep hU hcomponentNet
    outer H hH localLaw localOrbit physical point weight hB hδ herror hweight hscore

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeOrbitOuterControl
noncomputable section
namespace OAI

section

namespace Erdos3

open Module RationalFilteredNilmanifold

theorem exists_native_orbit_coefficient_control :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
      {D : RationalFilteredNilmanifold L s d}
      {g : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group}
      {eta : L →ₗ[ℚ] ℚ} {A : σ → ℝ} {p : ℝ}
      (R : NativePolynomialOrbitFactors D g eta A p),
      0 ≤ p → D.GeometryComplexityLE p → (∀ i, 0 < A i) →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        D.filtration.PolynomialRationalGrid D.basis (fun _ : σ => 1) m R.rational ∧
        D.filtration.PolynomialSlowBound D.basis (fun _ : σ => 1) A
          (Real.exp ((p + C) ^ C)) R.slow := by
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + 2) ^ 3 + X + (X + 3) ^ 2)
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ s d D g eta A p R hp hD hA
  have hdim : (Fintype.card (Fin (finrank ℚ L)) : ℝ) ≤ p := by
    rw [Fintype.card_fin, finrank_eq_card_basis D.basis, Fintype.card_fin]
    exact hD.1
  have hdimD : (Fintype.card (Fin d) : ℝ) ≤ p := by simpa only [Fintype.card_fin] using hD.1
  let m := matrixDenominator (fun i j => D.basis.repr (R.basis j) i) * R.denominator
  have hmb : (m : ℝ) ≤ Real.exp ((p + 2) ^ 3 + p) :=
    NilpotentLieFiltration.original_coordinate_denominator_bound R.basis D.basis hp hdim hdimD
      R.basis_height R.denominator R.denominator_bound
  have hcost : (p + 2) ^ 3 + p + (p + 3) ^ 2 ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  have hden : (p + 2) ^ 3 + p ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans hcost
  have hslow : (p + 3) ^ 2 ≤ (p + C) ^ C :=
    (le_add_of_nonneg_left (by positivity)).trans hcost
  have hs := D.filtration.polynomialSlowBound_change_basis_exp R.basis D.basis
    (fun _ : σ => 1) A hA hp hdim R.basis_height R.slow R.slow_bound
  exact ⟨m, Nat.mul_pos (matrixDenominator_pos _) R.denominator_pos,
    hmb.trans (Real.exp_le_exp.mpr hden),
    D.filtration.polynomialRationalGrid_change_basis R.basis D.basis
      (fun _ : σ => 1) R.denominator R.rational R.rational_grid,
    D.filtration.polynomialSlowBound_mono D.basis (fun _ : σ => 1) A hA
      (Real.exp_le_exp.mpr hslow) R.slow hs⟩

end Erdos3

end

section

namespace Erdos3

open RationalFilteredNilmanifold

namespace NativePolynomialOrbitFactors

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {D : RationalFilteredNilmanifold L s d}
  {g : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group}
  {eta : L →ₗ[ℚ] ℚ} {A : σ → ℝ} {p : ℝ}
  (R : NativePolynomialOrbitFactors D g eta A p)

noncomputable def slowValue (x : σ → ℤ) : D.RealGroup :=
  D.filtration.adaptedPolynomialRealValueHom (fun _ : σ => 1) (fun i => (x i : ℝ)) R.slow

noncomputable def rationalValue (x : σ → ℤ) : D.RealGroup :=
  D.filtration.adaptedPolynomialRealValueHom (fun _ : σ => 1) (fun i => (x i : ℝ)) R.rational

def HasOuterValueControl (b : ℝ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp b ∧
    (∀ x : σ → ℤ, (D.basis.baseChange ℝ).equivFun (R.rationalValue x).coord ∈
      realDenominatorGrid m) ∧
    ∀ x : σ → ℤ, (∀ i, |(x i : ℝ)| ≤ A i) → ∀ i,
      |(D.basis.baseChange ℝ).repr (R.slowValue x).coord i| ≤ Real.exp b

theorem hasOuterValueControl_mono {a b : ℝ} (h : R.HasOuterValueControl a) (hab : a ≤ b) :
    R.HasOuterValueControl b := by
  obtain ⟨m, hm, hmb, hrat, hslow⟩ := h
  exact ⟨m, hm, hmb.trans (Real.exp_le_exp.mpr hab), hrat,
    fun x hx i => (hslow x hx i).trans (Real.exp_le_exp.mpr hab)⟩

end NativePolynomialOrbitFactors

theorem exists_native_orbit_outer_control (s k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      {D : RationalFilteredNilmanifold L s d}
      {g : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group}
      {eta : L →ₗ[ℚ] ℚ} {A : σ → ℝ} {p : ℝ}
      (R : NativePolynomialOrbitFactors D g eta A p),
      0 ≤ p → D.GeometryComplexityLE p → (∀ i, 0 < A i) → Fintype.card σ ≤ k →
      R.HasOuterValueControl ((p + C) ^ C) := by
  obtain ⟨a, _, hcoeff⟩ := exists_native_orbit_coefficient_control
  let K := (s + 1) * (k + 1) ^ s
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + Polynomial.C a) ^ a + Polynomial.C K)
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ _ d D g eta A p R hp hD hA hk
  obtain ⟨m, hm, hmb, hrat, hslow⟩ := hcoeff R hp hD hA
  have htotal : (p + a) ^ a + (K : ℝ) ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  have hcost : (p + a) ^ a ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (Nat.cast_nonneg K)).trans htotal
  refine ⟨m, hm, hmb.trans (Real.exp_le_exp.mpr hcost), ?_, ?_⟩
  · intro x
    exact D.filtration.polynomialRationalGrid_value D.basis (fun _ : σ => 1) m R.rational hrat x
  · intro x hx i
    have hs := D.filtration.polynomialSlowBound_value D.basis (fun _ : σ => 1)
      (fun _ => Nat.zero_lt_one) A hA (Real.exp_nonneg _) R.slow hslow
      (fun j => (x j : ℝ)) hx i
    have hcard : (Fintype.card σ : ℝ) ≤ k := by exact_mod_cast hk
    have hK : ((s : ℝ) + 1) * ((Fintype.card σ : ℝ) + 1) ^ s ≤ K := by
      dsimp [K]
      push_cast
      gcongr
    have hKexp : (K : ℝ) ≤ Real.exp K := by linarith [Real.add_one_le_exp (K : ℝ)]
    apply hs.trans
    calc
      _ ≤ (K : ℝ) * Real.exp ((p + a) ^ a) :=
        mul_le_mul_of_nonneg_right hK (Real.exp_nonneg _)
      _ ≤ Real.exp K * Real.exp ((p + a) ^ a) :=
        mul_le_mul_of_nonneg_right hKexp (Real.exp_nonneg _)
      _ = Real.exp ((K : ℝ) + (p + a) ^ a) := (Real.exp_add _ _).symm
      _ ≤ Real.exp ((p + C) ^ C) := Real.exp_le_exp.mpr (by linarith)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.NativeCorrelationQuadrupleBudget
noncomputable section
namespace OAI

section

namespace Erdos3.NativeCorrelationStructure

open scoped BigOperators

theorem exists_selected_correlator_quadruples_budget {s r N : ℕ} [NeZero N]
    {p : ℝ} {f : ZMod N → ℂ} (W : NativeCorrelationStructure s r N p f)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∃ Q : Finset (ZMod N × ZMod N × ZMod N), Q.Nonempty ∧
      Real.exp (-((p + 3) ^ 3)) * (Fintype.card (ZMod N) : ℝ) ^ 3 ≤ (Q.card : ℝ) ∧
      ∀ t ∈ Q, t.2.1 ∈ W.shifts ∧ t.2.1 - t.1 ∈ W.shifts ∧
        t.2.2 ∈ W.shifts ∧ t.2.2 - t.1 ∈ W.shifts ∧
        Real.exp (-((p + 3) ^ 3)) ≤ additiveQuadrupleCorrelation W.selectedCorrelator t.1 t.2.1 t.2.2 := by
  have hp : 0 ≤ p := (Nat.cast_nonneg W.mixed.dim).trans W.mixed.complexity.1.1
  have hcost : 12 * p + 1 ≤ (p + 3) ^ 3 := by
    nlinarith only [hp, pow_nonneg hp 3, sq_nonneg p]
  have hcost' : 8 * p + 1 ≤ (p + 3) ^ 3 := by linarith only [hcost, hp]
  have hdensity : Real.exp (-((p + 3) ^ 3)) ≤ Real.exp (-(12 * p)) / 2 :=
    (Real.exp_le_exp.mpr (by linarith only [hcost])).trans (exp_sub_one_le_half_exp (-(12 * p)))
  have hcorrelation : Real.exp (-((p + 3) ^ 3)) ≤ Real.exp (-(8 * p)) / 2 :=
    (Real.exp_le_exp.mpr (by linarith only [hcost'])).trans (exp_sub_one_le_half_exp (-(8 * p)))
  obtain ⟨Q, hQ, hdense, hcorr⟩ := W.exists_selected_correlator_quadruples hf
  refine ⟨Q, hQ, (mul_le_mul_of_nonneg_right hdensity (by positivity)).trans hdense, ?_⟩
  intro t ht
  obtain ⟨h₁, h₂, h₃, h₄, hc⟩ := hcorr t ht
  exact ⟨h₁, h₂, h₃, h₄, hcorrelation.trans hc⟩

end Erdos3.NativeCorrelationStructure

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.ExternalFamilyPrecenterProjectionData
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open Module CircleFourier
open scoped TensorProduct BigOperators

variable {L σ G : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}

noncomputable def kernelProjection (T : D.Niltest w)
    (K : Submodule ℚ L) (hK : K ≤ D.filtration.layer s) : D.Niltest w := by
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  let b := Module.finBasis ℚ K
  exact T.averageCircles
    (fun i => D.centralRationalCircle (b i).val (hK (b i).property))
    (List.finRange (finrank ℚ K))

theorem kernelProjection_orbit (T : D.Niltest w)
    (K : Submodule ℚ L) (hK : K ≤ D.filtration.layer s) :
    (T.kernelProjection K hK).orbit = T.orbit := rfl

theorem kernelProjection_congr (T : D.Niltest w) {K K' : Submodule ℚ L}
    (hK : K ≤ D.filtration.layer s) (hK' : K' ≤ D.filtration.layer s) (h : K = K') :
    T.kernelProjection K hK = T.kernelProjection K' hK' := by
  subst K'
  rfl

theorem kernelProjection_complexity (T : D.Niltest w)
    (K : Submodule ℚ L) (hK : K ≤ D.filtration.layer s) {p : ℝ} (hT : T.ComplexityLE p) :
    (T.kernelProjection K hK).ComplexityLE p := hT

theorem kernelProjection_unitInterval (T : D.Niltest w)
    (K : Submodule ℚ L) (hK : K ≤ D.filtration.layer s) (hT : T.UnitIntervalValued) :
    (T.kernelProjection K hK).UnitIntervalValued := by
  unfold kernelProjection
  exact T.averageCircles_unit_interval _ _ hT

theorem kernelProjection_observable_congr (T U : D.Niltest w)
    (K : Submodule ℚ L) (hK : K ≤ D.filtration.layer s) (hTU : T.observable = U.observable) :
    (T.kernelProjection K hK).observable = (U.kernelProjection K hK).observable := by
  unfold kernelProjection averageCircles
  dsimp only
  rw [hTU]

theorem kernelProjection_invariant (T : D.Niltest w)
    (K : Submodule ℚ L) (hK : K ≤ D.filtration.layer s)
    (z : D.RealGroup) (hz : z.coord ∈ K.baseChange ℝ) (x : D.Space) :
    (T.kernelProjection K hK).observable (z • x) = (T.kernelProjection K hK).observable x := by
  let := D.metricSpace
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  let b := Module.finBasis ℚ K
  apply D.invariant_of_kernel_circles K hK b _ _ z hz x
  intro i t y
  apply T.averageCircles_invariant
  · dsimp only
    intro j _ k _
    exact D.centralRationalCircle_commutes (b j).val (b k).val (hK (b j).property) (hK (b k).property)
  · simp

theorem kernelProjection_tested_error [Fintype G] (T : D.Niltest w)
    (P : Submodule ℚ L) (hP : P ≤ D.filtration.layer s)
    {J : Type*} [Fintype J] (eta : J → L →ₗ[ℚ] ℚ) (U : J → D.Niltest w)
    (hvertical : ∀ j (z : D.RealGroup), z ∈ D.filtration.realification.subgroup s → ∀ x,
      (U j).observable (z • x) =
        character ((realifyFunctional (eta j) z.coord : ℝ) : CircleFourier.Circle) * (U j).observable x)
    (law : FiniteProbabilityWeights G) (path : G → D.Space) (weight : G → ℂ)
    {B rho tau : ℝ} (hB : 0 ≤ B) (htau : 0 ≤ tau) (hweight : ∀ x, ‖weight x‖ ≤ B)
    (happrox : ∀ x, ‖T.observable x - ∑ j, (U j).observable x‖ ≤ rho)
    (js : List J)
    (hsignificant : ∀ j, tau < ‖law.complexMean (fun x => weight x * (U j).observable (path x))‖ → j ∈ js) :
    ‖law.complexMean (fun x => weight x * T.observable (path x)) -
      law.complexMean (fun x => weight x *
        (T.kernelProjection (finiteFrequencyKernel P eta js)
          ((finiteFrequencyKernel_le P eta js).trans hP)).observable (path x))‖ ≤
      2 * B * rho + Fintype.card J * tau := by
  let := D.metricSpace
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  let K := finiteFrequencyKernel P eta js
  have hK : K ≤ D.filtration.layer s := (finiteFrequencyKernel_le P eta js).trans hP
  let b := Module.finBasis ℚ K
  let A := fun i => D.centralRationalCircle (b i).val (hK (b i).property)
  have hfreq (j : J) (i : Fin (finrank ℚ K)) : ∃ n : ℤ,
      (∀ t x, (U j).observable ((A i).act t x) = character (n • t) * (U j).observable x) ∧
      (eta j (b i).val = 0 → n = 0) :=
    D.exists_centralRationalCircle_frequency (b i).val (hK (b i).property)
      (eta j) (U j).observable (hvertical j)
  choose n heigen hzero using hfreq
  apply iteratedCircleAverage_tested_weighted_error law A (List.finRange (finrank ℚ K))
    T.observable (fun j => (U j).observable) n path weight T.lipBound (fun j => (U j).lipBound)
    T.lipschitz (fun j => (U j).lipschitz) hB htau hweight happrox
    (fun j i _ => heigen j i)
  intro j hj
  apply le_of_not_gt
  intro hlarge
  apply hj
  intro i _
  apply hzero j i
  exact ((mem_finiteFrequencyKernel P eta js (b i).val).mp (b i).property).2 j
    (hsignificant j hlarge)

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup CircleFourier
open scoped TensorProduct BigOperators

variable {L σ X G : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}

theorem exists_external_family_centralRationalCircle_frequency
    (v : L) (hv : v ∈ D.filtration.layer s)
    (eta : L →ₗ[ℚ] ℚ) (f : X → D.Space → ℂ)
    (hf : ∀ a (z : D.RealGroup), z ∈ D.filtration.realification.subgroup s → ∀ x,
      f a (z • x) =
        character ((realifyFunctional eta z.coord : ℝ) : CircleFourier.Circle) * f a x) :
    let := D.metricSpace
    ∃ n : ℤ,
      (∀ a t x, f a ((D.centralRationalCircle v hv).act t x) =
        character (n • t) * f a x) ∧
      (eta v = 0 → n = 0) := by
  classical
  let := D.metricSpace
  by_cases hz : ∀ a x, f a x = 0
  · exact ⟨0, fun a t x => by simp [hz], fun _ => rfl⟩
  push Not at hz
  obtain ⟨a, x, hax⟩ := hz
  obtain ⟨n, hn⟩ := vertical_frequency_integral_on_lattice D.filtration D.realLattice
    eta (f a) (hf a) ⟨x, hax⟩ (⟨D.periodicRealDirection v⟩ : D.RealGroup)
    (D.periodicRealDirection_mem_top v hv) (D.periodicRealDirection_mem_lattice v)
  refine ⟨n, ?_, ?_⟩
  · intro a t x
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
    rw [D.centralRationalCircle_act_coe]
    have hr : realBCHLine (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
        (D.periodicRealDirection v) r ∈ D.filtration.realification.subgroup s := by
      change r • D.periodicRealDirection v ∈ D.filtration.realLayer s
      exact (D.filtration.realLayer s).smul_mem r (D.periodicRealDirection_mem_top v hv)
    rw [hf a _ hr]
    apply congrArg (fun z : CircleFourier.Circle => character z * f a x)
    change ((realifyFunctional eta (r • D.periodicRealDirection v) : ℝ) : CircleFourier.Circle) =
      n • (r : CircleFourier.Circle)
    rw [map_smul, hn, ← AddCircle.coe_zsmul]
    congr 1
    simp only [smul_eq_mul, zsmul_eq_mul, mul_comm]
  · intro heta
    have hzero : realifyFunctional eta (D.periodicRealDirection v) = 0 := by
      simp [periodicRealDirection, realifyFunctional_tmul, heta]
    have hn0 : (n : ℝ) = 0 := hn.symm.trans hzero
    exact_mod_cast hn0

namespace Niltest

theorem external_family_kernelProjection_tested_error [Fintype G]
    (T : X → D.Niltest w) (P : Submodule ℚ L) (hP : P ≤ D.filtration.layer s)
    {J : Type*} [Fintype J] (eta : J → L →ₗ[ℚ] ℚ) (U : J → X → D.Niltest w)
    (hvertical : ∀ j a (z : D.RealGroup), z ∈ D.filtration.realification.subgroup s → ∀ x,
      (U j a).observable (z • x) =
        character ((realifyFunctional (eta j) z.coord : ℝ) : CircleFourier.Circle) *
          (U j a).observable x)
    (law : FiniteProbabilityWeights G) (physical : G → X)
    (path : G → D.Space) (weight : G → ℂ)
    {B rho tau : ℝ} (hB : 0 ≤ B) (htau : 0 ≤ tau)
    (hweight : ∀ x, ‖weight x‖ ≤ B)
    (happrox : ∀ a x, ‖(T a).observable x - ∑ j, (U j a).observable x‖ ≤ rho)
    (js : List J)
    (hsignificant : ∀ j,
      tau < ‖law.complexMean (fun x => weight x * (U j (physical x)).observable (path x))‖ →
        j ∈ js) :
    ‖law.complexMean (fun x => weight x * (T (physical x)).observable (path x)) -
      law.complexMean (fun x => weight x *
        ((T (physical x)).kernelProjection (finiteFrequencyKernel P eta js)
          ((finiteFrequencyKernel_le P eta js).trans hP)).observable (path x))‖ ≤
      2 * B * rho + Fintype.card J * tau := by
  let := D.metricSpace
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  let K := finiteFrequencyKernel P eta js
  have hK : K ≤ D.filtration.layer s := (finiteFrequencyKernel_le P eta js).trans hP
  let b := Module.finBasis ℚ K
  let A := fun i => D.centralRationalCircle (b i).val (hK (b i).property)
  have hfreq (j : J) (i : Fin (finrank ℚ K)) : ∃ n : ℤ,
      (∀ a t x, (U j a).observable ((A i).act t x) =
        character (n • t) * (U j a).observable x) ∧
      (eta j (b i).val = 0 → n = 0) :=
    exists_external_family_centralRationalCircle_frequency (b i).val (hK (b i).property)
      (eta j) (fun a => (U j a).observable) (hvertical j)
  choose n heigen hzero using hfreq
  apply iteratedCircleAverage_family_tested_weighted_error law A
    (List.finRange (finrank ℚ K)) (fun a => (T a).observable)
    (fun j a => (U j a).observable) n physical path weight
    (fun a => (T a).lipBound) (fun j a => (U j a).lipBound)
    (fun a => (T a).lipschitz) (fun j a => (U j a).lipschitz)
    hB htau hweight happrox (fun j i _ t a x => heigen j i a t x)
  intro j hj
  apply le_of_not_gt
  intro hlarge
  apply hj
  intro i _
  apply hzero j i
  exact ((mem_finiteFrequencyKernel P eta js (b i).val).mp (b i).property).2 j
    (hsignificant j hlarge)

end Niltest

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open Module CircleFourier
open scoped TensorProduct

variable {L σ τ : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ} {v : τ → ℕ}

theorem kernelProjection_observable_sub_norm_le (T : D.Niltest w) (U : D.Niltest v)
    (K : Submodule ℚ L) (hK : K ≤ D.filtration.layer s) {ε : ℝ}
    (hTU : ∀ x, ‖T.observable x - U.observable x‖ ≤ ε) :
    ∀ x, ‖(T.kernelProjection K hK).observable x - (U.kernelProjection K hK).observable x‖ ≤ ε := by
  let := D.metricSpace
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  let b := Module.finBasis ℚ K
  exact iteratedCircleAverage_sub_norm_le
    (fun i => D.centralRationalCircle (b i).val (hK (b i).property))
    (List.finRange (finrank ℚ K)) T.lipschitz U.lipschitz hTU

theorem kernelProjection_normBound (T : D.Niltest w)
    (K : Submodule ℚ L) (hK : K ≤ D.filtration.layer s) :
    (T.kernelProjection K hK).normBound = T.normBound := rfl

theorem kernelProjection_lipBound (T : D.Niltest w)
    (K : Submodule ℚ L) (hK : K ≤ D.filtration.layer s) :
    (T.kernelProjection K hK).lipBound = T.lipBound := rfl

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup CircleFourier MeasureTheory
open scoped TensorProduct

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    (D : RationalFilteredNilmanifold L s d)
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem exists_iteratedCentralCircle_translation (K : Submodule ℚ L)
    (hK : K ≤ D.filtration.layer s) (v : ι → K) (is : List ι)
    (t : CircleAverageTuple is) :
    let := D.metricSpace
    ∃ g : D.RealGroup, g.coord ∈ K.baseChange ℝ ∧
      (∀ y : ℝ ⊗[ℚ] L, ⁅g.coord, y⁆ = 0) ∧
      ∀ x, iteratedCircleAction
        (fun i => D.centralRationalCircle (v i) (hK (v i).property)) is t x = g • x := by
  let := D.metricSpace
  induction is with
  | nil =>
    refine ⟨1, (K.baseChange ℝ).zero_mem, fun y => zero_lie y, ?_⟩
    intro x
    exact (one_smul D.RealGroup x).symm
  | cons i is ih =>
    obtain ⟨g, hg, hcentral, hact⟩ := ih t.2
    obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective t.1
    let z : D.RealGroup := realBCHLine (D.periodicRealDirection (v i)) r
    have hz : z.coord ∈ K.baseChange ℝ := by
      apply (K.baseChange ℝ).smul_mem r
      change (1 : ℝ) ⊗ₜ[ℚ] ((D.rationalDirectionPeriod (v i) : ℚ) • (v i : L)) ∈ _
      exact Submodule.tmul_mem_baseChange_of_mem 1 (K.smul_mem _ (v i).property)
    have hzc : ∀ y : ℝ ⊗[ℚ] L, ⁅z.coord, y⁆ = 0 := by
      intro y
      change ⁅r • D.periodicRealDirection (v i), y⁆ = 0
      rw [smul_lie, D.periodicRealDirection_central (v i) (hK (v i).property), smul_zero]
    have hcoord : (g * z).coord = g.coord + z.coord :=
      lieBCH_eq_add_of_lie_eq_zero D.filtration.realification.lowerCentralSeries_eq_bot
        (hcentral z.coord)
    refine ⟨g * z, ?_, ?_, ?_⟩
    · rw [hcoord]
      exact (K.baseChange ℝ).add_mem hg hz
    · intro y
      rw [hcoord, add_lie, hcentral, hzc, add_zero]
    · intro x
      change iteratedCircleAction _ is t.2
        ((D.centralRationalCircle (v i) (hK (v i).property)).act t.1 x) = _
      rw [hact, ← hr, D.centralRationalCircle_act_coe, mul_smul]

abbrev KernelProjectionParameters (K : Submodule ℚ L) :=
  CircleAverageTuple (List.finRange (finrank ℚ K))

noncomputable def kernelProjectionCircleFamily (K : Submodule ℚ L)
    (hK : K ≤ D.filtration.layer s) :
    let := D.metricSpace
    Fin (finrank ℚ K) → IsometricCircleAction D.Space := by
  let := D.metricSpace
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  exact fun i => D.centralRationalCircle (Module.finBasis ℚ K i)
    (hK (Module.finBasis ℚ K i).property)

theorem exists_kernelProjectionTranslation (K : Submodule ℚ L)
    (hK : K ≤ D.filtration.layer s) (t : KernelProjectionParameters K) :
    let := D.metricSpace
    ∃ g : D.RealGroup, g.coord ∈ K.baseChange ℝ ∧
      (∀ y : ℝ ⊗[ℚ] L, ⁅g.coord, y⁆ = 0) ∧
      ∀ x, iteratedCircleAction (D.kernelProjectionCircleFamily K hK)
        (List.finRange (finrank ℚ K)) t x = g • x := by
  let := D.metricSpace
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  exact D.exists_iteratedCentralCircle_translation K hK (Module.finBasis ℚ K)
    (List.finRange (finrank ℚ K)) t

noncomputable def kernelProjectionTranslation (K : Submodule ℚ L)
    (hK : K ≤ D.filtration.layer s) (t : KernelProjectionParameters K) : D.RealGroup :=
  (D.exists_kernelProjectionTranslation K hK t).choose

theorem kernelProjectionTranslation_mem (K : Submodule ℚ L)
    (hK : K ≤ D.filtration.layer s) (t : KernelProjectionParameters K) :
    (D.kernelProjectionTranslation K hK t).coord ∈ K.baseChange ℝ :=
  (D.exists_kernelProjectionTranslation K hK t).choose_spec.1

theorem kernelProjectionTranslation_central (K : Submodule ℚ L)
    (hK : K ≤ D.filtration.layer s) (t : KernelProjectionParameters K)
    (y : ℝ ⊗[ℚ] L) : ⁅(D.kernelProjectionTranslation K hK t).coord, y⁆ = 0 :=
  (D.exists_kernelProjectionTranslation K hK t).choose_spec.2.1 y

theorem kernelProjectionTranslation_act (K : Submodule ℚ L)
    (hK : K ≤ D.filtration.layer s) (t : KernelProjectionParameters K) (x : D.Space) :
    let := D.metricSpace
    iteratedCircleAction (D.kernelProjectionCircleFamily K hK)
      (List.finRange (finrank ℚ K)) t x = D.kernelProjectionTranslation K hK t • x :=
  (D.exists_kernelProjectionTranslation K hK t).choose_spec.2.2 x

theorem continuous_kernelProjectionTranslation_act (K : Submodule ℚ L)
    (hK : K ≤ D.filtration.layer s) (x : D.Space) :
    let := D.metricSpace
    Continuous (fun t => D.kernelProjectionTranslation K hK t • x) := by
  let := D.metricSpace
  have he : (fun t => D.kernelProjectionTranslation K hK t • x) =
      (fun t => iteratedCircleAction (D.kernelProjectionCircleFamily K hK)
        (List.finRange (finrank ℚ K)) t x) :=
    funext (fun t => (D.kernelProjectionTranslation_act K hK t x).symm)
  rw [he]
  exact continuous_iteratedCircleAction_parameter _ _ _

namespace Niltest

variable {D} {σ : Type*} {w : σ → ℕ}

theorem continuous_kernelProjectionTranslation_observable (T : D.Niltest w)
    (K : Submodule ℚ L) (hK : K ≤ D.filtration.layer s) (x : D.Space) :
    Continuous (fun t => T.observable (D.kernelProjectionTranslation K hK t • x)) := by
  let := D.metricSpace
  exact T.lipschitz.continuous.comp (D.continuous_kernelProjectionTranslation_act K hK x)

theorem integrable_kernelProjectionTranslation_observable (T : D.Niltest w)
    (K : Submodule ℚ L) (hK : K ≤ D.filtration.layer s) (x : D.Space) :
    Integrable (fun t => T.observable (D.kernelProjectionTranslation K hK t • x))
      (circleAverageTupleMeasure (List.finRange (finrank ℚ K))) :=
  (T.continuous_kernelProjectionTranslation_observable K hK x).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem kernelProjection_observable_eq_integral (T : D.Niltest w)
    (K : Submodule ℚ L) (hK : K ≤ D.filtration.layer s) (x : D.Space) :
    (T.kernelProjection K hK).observable x =
      ∫ t, T.observable (D.kernelProjectionTranslation K hK t • x)
        ∂circleAverageTupleMeasure (List.finRange (finrank ℚ K)) := by
  let := D.metricSpace
  change iteratedCircleAverage (D.kernelProjectionCircleFamily K hK)
    (List.finRange (finrank ℚ K)) T.observable x = _
  rw [iteratedCircleAverage_eq_integral _ _ T.lipschitz.continuous]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun t => congrArg T.observable
    (D.kernelProjectionTranslation_act K hK t x))

end Niltest
end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open Module CircleFourier
open scoped TensorProduct BigOperators Classical

theorem exists_common_positive_kernel_projection
    {L σ Ω G J : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    [Fintype Ω] [Fintype G] [Fintype J]
    {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}
    (T : D.Niltest w) (hT : T.UnitIntervalValued) {p : ℝ} (hTc : T.ComplexityLE p)
    (P : Submodule ℚ L) (hP : P ≤ D.filtration.layer s)
    (eta : J → L →ₗ[ℚ] ℚ) (U : J → D.Niltest w)
    (hvertical : ∀ j (z : D.RealGroup), z ∈ D.filtration.realification.subgroup s → ∀ x,
      (U j).observable (z • x) =
        character ((realifyFunctional (eta j) z.coord : ℝ) : CircleFourier.Circle) * (U j).observable x)
    (outer : FiniteProbabilityWeights Ω) (productive : Finset Ω)
    (localLaw : Ω → FiniteProbabilityWeights G) (path : Ω → G → D.Space) (weight : Ω → G → ℂ)
    {B rho tau delta : ℝ} (hB : 0 ≤ B) (htau : 0 ≤ tau)
    (hweight : ∀ a x, ‖weight a x‖ ≤ B)
    (happrox : ∀ x, ‖T.observable x - ∑ j, (U j).observable x‖ ≤ rho)
    (hscore : ∀ a ∈ productive,
      delta ≤ ((localLaw a).complexMean (fun x => weight a x * T.observable (path a x))).re)
    (hsmall : 2 * B * rho + Fintype.card J * tau ≤ delta / 2) :
    ∃ (code : Fin (finrank ℚ P) → Option J) (S : D.Niltest w) (retained : Finset Ω),
      S.UnitIntervalValued ∧ S.ComplexityLE p ∧ S.orbit = T.orbit ∧
      (∀ z : D.RealGroup, z.coord ∈ (frequencyCodeKernel P eta code).baseChange ℝ →
        ∀ x, S.observable (z • x) = S.observable x) ∧
      retained ⊆ productive ∧
      outer.mass productive / (Fintype.card J + 1) ^ finrank ℚ P ≤ outer.mass retained ∧
      ∀ a ∈ retained,
        (∀ i j, code i = some j →
          tau < ‖(localLaw a).complexMean (fun x => weight a x * (U j).observable (path a x))‖) ∧
        delta / 2 ≤ ((localLaw a).complexMean (fun x => weight a x * S.observable (path a x))).re := by
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  let js : Ω → List J := fun a => (Finset.univ.filter (fun j =>
    tau < ‖(localLaw a).complexMean (fun x => weight a x * (U j).observable (path a x))‖)).toList
  obtain ⟨code, retained, hretained, hmass, hcode⟩ :=
    exists_common_frequency_kernel outer productive P eta js
  let K := frequencyCodeKernel P eta code
  have hK : K ≤ D.filtration.layer s :=
    (finiteFrequencyKernel_le P _ _).trans hP
  let S := T.kernelProjection K hK
  refine ⟨code, S, retained, T.kernelProjection_unitInterval K hK hT,
    T.kernelProjection_complexity K hK hTc, T.kernelProjection_orbit K hK,
    ?_, hretained, hmass, ?_⟩
  · intro z hz x
    exact T.kernelProjection_invariant K hK z hz x
  · intro a ha
    obtain ⟨hpivots, hk⟩ := hcode a ha
    have hsignificant (j : J)
        (hj : tau < ‖(localLaw a).complexMean (fun x => weight a x * (U j).observable (path a x))‖) :
        j ∈ js a := by simpa only [js, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] using hj
    have herr := T.kernelProjection_tested_error P hP eta U hvertical (localLaw a)
      (path a) (weight a) hB htau (hweight a) happrox (js a) hsignificant
    rw [T.kernelProjection_congr _ hK hk] at herr
    refine ⟨?_, ?_⟩
    · intro i j hij
      simpa only [js, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] using hpivots i j hij
    · have hr := Complex.re_le_norm
        ((localLaw a).complexMean (fun x => weight a x * T.observable (path a x)) -
          (localLaw a).complexMean (fun x => weight a x * S.observable (path a x)))
      rw [Complex.sub_re] at hr
      have hs := hscore a (hretained ha)
      change ‖(localLaw a).complexMean (fun x => weight a x * T.observable (path a x)) -
        (localLaw a).complexMean (fun x => weight a x * S.observable (path a x))‖ ≤ _ at herr
      linarith

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open Module CircleFourier
open scoped TensorProduct BigOperators Classical

theorem exists_external_family_common_positive_kernel_projection
    {L σ X Ω G J : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    [Fintype Ω] [Fintype G] [Fintype J]
    {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}
    (T : X → D.Niltest w) (hT : ∀ x, (T x).UnitIntervalValued)
    {p : ℝ} (hTc : ∀ x, (T x).ComplexityLE p)
    (P : Submodule ℚ L) (hP : P ≤ D.filtration.layer s)
    (eta : J → L →ₗ[ℚ] ℚ) (U : J → X → D.Niltest w)
    (hvertical : ∀ j a (z : D.RealGroup), z ∈ D.filtration.realification.subgroup s → ∀ x,
      (U j a).observable (z • x) =
        character ((realifyFunctional (eta j) z.coord : ℝ) : CircleFourier.Circle) *
          (U j a).observable x)
    (outer : FiniteProbabilityWeights Ω) (productive : Finset Ω)
    (localLaw : Ω → FiniteProbabilityWeights G) (physical : Ω → G → X)
    (path : Ω → G → D.Space) (weight : Ω → G → ℂ)
    {B rho tau delta : ℝ} (hB : 0 ≤ B) (htau : 0 ≤ tau)
    (hweight : ∀ a x, ‖weight a x‖ ≤ B)
    (happrox : ∀ a x, ‖(T a).observable x - ∑ j, (U j a).observable x‖ ≤ rho)
    (hscore : ∀ a ∈ productive,
      delta ≤ ((localLaw a).complexMean (fun x =>
        weight a x * (T (physical a x)).observable (path a x))).re)
    (hsmall : 2 * B * rho + Fintype.card J * tau ≤ delta / 2) :
    ∃ (code : Fin (finrank ℚ P) → Option J) (S : X → D.Niltest w)
      (retained : Finset Ω),
      (∀ x, S x = (T x).kernelProjection (frequencyCodeKernel P eta code)
        ((finiteFrequencyKernel_le P _ _).trans hP)) ∧
      (∀ x, (S x).UnitIntervalValued ∧ (S x).ComplexityLE p ∧ (S x).orbit = (T x).orbit) ∧
      (∀ a (z : D.RealGroup), z.coord ∈ (frequencyCodeKernel P eta code).baseChange ℝ →
        ∀ x, (S a).observable (z • x) = (S a).observable x) ∧
      retained ⊆ productive ∧
      outer.mass productive / (Fintype.card J + 1) ^ finrank ℚ P ≤ outer.mass retained ∧
      ∀ a ∈ retained,
        (∀ i j, code i = some j →
          tau < ‖(localLaw a).complexMean (fun x =>
            weight a x * (U j (physical a x)).observable (path a x))‖) ∧
        delta / 2 ≤ ((localLaw a).complexMean (fun x =>
          weight a x * (S (physical a x)).observable (path a x))).re := by
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  let js : Ω → List J := fun a => (Finset.univ.filter (fun j =>
    tau < ‖(localLaw a).complexMean (fun x =>
      weight a x * (U j (physical a x)).observable (path a x))‖)).toList
  obtain ⟨code, retained, hretained, hmass, hcode⟩ :=
    exists_common_frequency_kernel outer productive P eta js
  let K := frequencyCodeKernel P eta code
  have hK : K ≤ D.filtration.layer s := (finiteFrequencyKernel_le P _ _).trans hP
  let S := fun x => (T x).kernelProjection K hK
  refine ⟨code, S, retained, fun _ => rfl, ?_, ?_, hretained, hmass, ?_⟩
  · intro x
    exact ⟨(T x).kernelProjection_unitInterval K hK (hT x),
      (T x).kernelProjection_complexity K hK (hTc x), (T x).kernelProjection_orbit K hK⟩
  · intro a z hz x
    exact (T a).kernelProjection_invariant K hK z hz x
  · intro a ha
    obtain ⟨hpivots, hk⟩ := hcode a ha
    have hsignificant (j : J)
        (hj : tau < ‖(localLaw a).complexMean (fun x =>
          weight a x * (U j (physical a x)).observable (path a x))‖) : j ∈ js a := by
      simpa only [js, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] using hj
    have herr := external_family_kernelProjection_tested_error T P hP eta U hvertical
      (localLaw a) (physical a) (path a) (weight a) hB htau (hweight a) happrox
      (js a) hsignificant
    have hproj (x : X) : (T x).kernelProjection (finiteFrequencyKernel P eta (js a))
        ((finiteFrequencyKernel_le P eta (js a)).trans hP) = S x :=
      (T x).kernelProjection_congr _ hK hk
    simp_rw [hproj] at herr
    refine ⟨?_, ?_⟩
    · intro i j hij
      simpa only [js, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
        using hpivots i j hij
    · have hr := Complex.re_le_norm
        ((localLaw a).complexMean (fun x => weight a x * (T (physical a x)).observable (path a x)) -
          (localLaw a).complexMean (fun x => weight a x * (S (physical a x)).observable (path a x)))
      rw [Complex.sub_re] at hr
      have hs := hscore a (hretained ha)
      linarith

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3

open Module CircleFourier
open scoped TensorProduct BigOperators Classical

theorem exists_external_family_contractive_quantitative_kernel_projection_budget :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L σ X Ω G : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [Fintype Ω] [Fintype G]
      {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}
      (T : X → D.Niltest w) (p : ℝ), 0 ≤ p → D.GeometryComplexityLE p →
      (∀ x, (T x).UnitIntervalValued) → (∀ x, (T x).ComplexityLE p) →
      ∀ (P : Submodule ℚ L) (hP : P ≤ D.filtration.layer s),
      ∀ (outer : FiniteProbabilityWeights Ω) (productive : Finset Ω)
        (localLaw : Ω → FiniteProbabilityWeights G) (physical : Ω → G → X)
        (path : Ω → G → D.Space) (weight : Ω → G → ℂ),
      (∀ a x, ‖weight a x‖ ≤ Real.exp p) →
      (∀ a ∈ productive, Real.exp (-p) ≤ ((localLaw a).complexMean
        (fun x => weight a x * (T (physical a x)).observable (path a x))).re) →
      ∃ (J : Type) (inst : Fintype J), letI := inst
      ∃ (eta : J → L →ₗ[ℚ] ℚ) (U : J → X → D.Niltest w)
        (code : Fin (finrank ℚ P) → Option J) (S : X → D.Niltest w) (retained : Finset Ω),
        (Fintype.card J : ℝ) ≤ Real.exp ((p + 2) ^ C) ∧
        (∀ j i, rationalLogHeight (eta j (D.basis i)) ≤ (p + 2) ^ C) ∧
        (∀ j x, (U j x).ComplexityLE ((p + 2) ^ C) ∧
          (U j x).orbit = (T x).orbit ∧ (U j x).normBound = (T x).normBound ∧
          (U j x).lipBound = (T x).lipBound) ∧
        (∀ j a (z : D.RealGroup), z ∈ D.filtration.realification.subgroup s → ∀ x,
          (U j a).observable (z • x) =
            character ((realifyFunctional (eta j) z.coord : ℝ) : CircleFourier.Circle) *
              (U j a).observable x) ∧
        (∀ j a b (ε : ℝ),
          (∀ x, ‖(T a).observable x - (T b).observable x‖ ≤ ε) →
          ∀ x, ‖(U j a).observable x - (U j b).observable x‖ ≤ ε) ∧
        (∀ x, (S x).UnitIntervalValued ∧ (S x).ComplexityLE ((p + 2) ^ C) ∧
          (S x).orbit = (T x).orbit) ∧
        (∀ x, S x = (T x).kernelProjection (frequencyCodeKernel P eta code)
          ((finiteFrequencyKernel_le P _ _).trans hP)) ∧
        (∀ a (z : D.RealGroup), z.coord ∈ (frequencyCodeKernel P eta code).baseChange ℝ →
          ∀ x, (S a).observable (z • x) = (S a).observable x) ∧
        retained ⊆ productive ∧
        outer.mass productive * Real.exp (-((p + 2) ^ C)) ≤ outer.mass retained ∧
        ∀ a ∈ retained,
          (∀ i j, code i = some j → Real.exp (-((p + 2) ^ C)) <
            ‖(localLaw a).complexMean (fun x =>
              weight a x * (U j (physical a x)).observable (path a x))‖) ∧
          Real.exp (-((p + 2) ^ C)) ≤ ((localLaw a).complexMean
            (fun x => weight a x * (S (physical a x)).observable (path a x))).re := by
  let R : Polynomial ℕ := Polynomial.X
  let Q := 2 * R + 8
  let A := (Q + 3) ^ 9 + 2 * Q + 2
  let V := 2 * A * (2 * A + 2) ^ 4 + ((2 * A + 2) ^ 4 + A + (Q + 3) ^ 5 + 2) ^ 4
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_fixed_power_budget
    (Q + 2 * V + R + 10 + R * (V + 1))
  refine ⟨C, hC, ?_⟩
  intro L σ X Ω G _ _ s d _ _ _ _ _ _ D w T p hp hD hT hTc P hP
    outer productive localLaw physical path weight hweight hscore
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  let q := 2 * p + 8
  let v := verticalDecompositionBudget q
  have hq : 0 ≤ q := by dsimp [q]; linarith
  have hpq : p ≤ q := by dsimp [q]; linarith
  have hv : 0 ≤ v := verticalDecompositionBudget_nonneg hq
  have hprod : 0 ≤ p * (v + 1) := by positivity
  have hb : q + 2 * v + p + 10 + p * (v + 1) ≤ (p + 2) ^ C := by
    simpa [R, Q, A, V, q, v, verticalDecompositionBudget, centralActionBudget,
      Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + 2) ^ C := by linarith
  have hvC : v ≤ (p + 2) ^ C := by linarith
  have htC : p + v + 8 ≤ (p + 2) ^ C := by linarith
  have hnC : p * (v + 1) ≤ (p + 2) ^ C := by linarith
  have hsC : p + 1 ≤ (p + 2) ^ C := by linarith
  obtain ⟨J, inst, eta, U, hJ, hheight, hU, hvert, hint, hchar, hcontract, happrox, hintError, hrealError⟩ :=
    D.exists_externalFamily_contractive_vertical_expansion hq (hD.mono D hpq) T
      (fun x => (hTc x).mono hpq) (Real.exp (-q)) (Real.exp_pos (-q))
      (by rw [Real.exp_neg, inv_inv])
  let _ := inst
  have hsmall := frequency_projection_error_bound hp hJ
  obtain ⟨code, S, retained, hidentity, hS, hSinv, hretained, hmass, hlocal⟩ :=
    RationalFilteredNilmanifold.Niltest.exists_external_family_common_positive_kernel_projection
      T hT hTc P hP eta U hvert outer productive localLaw physical path weight
      (Real.exp_nonneg p) (Real.exp_nonneg (-(p + v + 8))) hweight happrox hscore hsmall
  have hdim : (finrank ℚ P : ℝ) ≤ p := by
    have h := Submodule.finrank_le P
    rw [finrank_eq_card_basis D.basis, Fintype.card_fin] at h
    exact (Nat.cast_le.mpr h).trans hD.1
  refine ⟨J, inst, eta, U, code, S, retained,
    hJ.trans (Real.exp_le_exp.mpr hvC), fun j i => (hheight j i).trans hvC,
    fun j x => ⟨(hU j x).1.mono hqC, (hU j x).2⟩, hvert, hcontract,
    fun x => ⟨(hS x).1, (hS x).2.1.mono (hpq.trans hqC), (hS x).2.2⟩,
    hidentity, hSinv, hretained, ?_, ?_⟩
  · exact (mass_div_frequency_count (outer.mass_nonneg productive) hp hv hdim hJ hnC).trans hmass
  · intro a ha
    obtain ⟨hpivot, hpositive⟩ := hlocal a ha
    refine ⟨fun i j hij => (Real.exp_le_exp.mpr (neg_le_neg htC)).trans_lt (hpivot i j hij), ?_⟩
    exact ((Real.exp_le_exp.mpr (by linarith : -((p + 2) ^ C) ≤ -p - 1)).trans
      (exp_sub_one_le_half_exp (-p))).trans hpositive

end Erdos3

end

section

namespace Erdos3
open Module CircleFourier
open scoped TensorProduct BigOperators Classical

theorem exists_external_family_precenter_kernel_projection_budget :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L σ X : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}
      (T : X → D.Niltest w) (p : ℝ), 0 ≤ p → D.GeometryComplexityLE p →
      (∀ x, (T x).UnitIntervalValued) → (∀ x, (T x).ComplexityLE p) →
      ∃ (J : Type) (inst : Fintype J), letI := inst
      ∃ (eta : J → L →ₗ[ℚ] ℚ) (U : J → X → D.Niltest w),
        (Fintype.card J : ℝ) ≤ Real.exp ((p + 2) ^ C) ∧
        (∀ j i, rationalLogHeight (eta j (D.basis i)) ≤ (p + 2) ^ C) ∧
        (∀ j x, (U j x).ComplexityLE ((p + 2) ^ C) ∧
          (U j x).orbit = (T x).orbit ∧ (U j x).normBound = (T x).normBound ∧
          (U j x).lipBound = (T x).lipBound) ∧
        (∀ j a (z : D.RealGroup), z ∈ D.filtration.realification.subgroup s → ∀ x,
          (U j a).observable (z • x) =
            character ((realifyFunctional (eta j) z.coord : ℝ) : CircleFourier.Circle) *
              (U j a).observable x) ∧
        (∀ j a b (ε : ℝ),
          (∀ x, ‖(T a).observable x - (T b).observable x‖ ≤ ε) →
          ∀ x, ‖(U j a).observable x - (U j b).observable x‖ ≤ ε) ∧
      ∀ {Ω G : Type*} [Fintype Ω] [Fintype G],
      ∀ (P : Submodule ℚ L) (hP : P ≤ D.filtration.layer s),
      ∀ (outer : FiniteProbabilityWeights Ω) (productive : Finset Ω)
        (localLaw : Ω → FiniteProbabilityWeights G) (physical : Ω → G → X)
        (path : Ω → G → D.Space) (weight : Ω → G → ℂ),
      (∀ a x, ‖weight a x‖ ≤ Real.exp p) →
      (∀ a ∈ productive, Real.exp (-p) ≤ ((localLaw a).complexMean
        (fun x => weight a x * (T (physical a x)).observable (path a x))).re) →
      ∃ (code : Fin (finrank ℚ P) → Option J) (S : X → D.Niltest w)
        (retained : Finset Ω),
        (∀ x, (S x).UnitIntervalValued ∧ (S x).ComplexityLE ((p + 2) ^ C) ∧
          (S x).orbit = (T x).orbit) ∧
        (∀ x, S x = (T x).kernelProjection (frequencyCodeKernel P eta code)
          ((finiteFrequencyKernel_le P _ _).trans hP)) ∧
        (∀ a (z : D.RealGroup), z.coord ∈ (frequencyCodeKernel P eta code).baseChange ℝ →
          ∀ x, (S a).observable (z • x) = (S a).observable x) ∧
        retained ⊆ productive ∧
        outer.mass productive * Real.exp (-((p + 2) ^ C)) ≤ outer.mass retained ∧
        ∀ a ∈ retained,
          (∀ i j, code i = some j → Real.exp (-((p + 2) ^ C)) <
            ‖(localLaw a).complexMean (fun x =>
              weight a x * (U j (physical a x)).observable (path a x))‖) ∧
          Real.exp (-((p + 2) ^ C)) ≤ ((localLaw a).complexMean
            (fun x => weight a x * (S (physical a x)).observable (path a x))).re := by
  let R : Polynomial ℕ := Polynomial.X
  let Q := 2 * R + 8
  let A := (Q + 3) ^ 9 + 2 * Q + 2
  let V := 2 * A * (2 * A + 2) ^ 4 + ((2 * A + 2) ^ 4 + A + (Q + 3) ^ 5 + 2) ^ 4
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_fixed_power_budget
    (Q + 2 * V + R + 10 + R * (V + 1))
  refine ⟨C, hC, ?_⟩
  intro L σ X _ _ s d _ _ _ _ D w T p hp hD hT hTc
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  let q := 2 * p + 8
  let v := verticalDecompositionBudget q
  have hq : 0 ≤ q := by dsimp [q]; linarith
  have hpq : p ≤ q := by dsimp [q]; linarith
  have hv : 0 ≤ v := verticalDecompositionBudget_nonneg hq
  have hprod : 0 ≤ p * (v + 1) := by positivity
  have hb : q + 2 * v + p + 10 + p * (v + 1) ≤ (p + 2) ^ C := by
    simpa [R, Q, A, V, q, v, verticalDecompositionBudget, centralActionBudget,
      Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + 2) ^ C := by linarith
  have hvC : v ≤ (p + 2) ^ C := by linarith
  have htC : p + v + 8 ≤ (p + 2) ^ C := by linarith
  have hnC : p * (v + 1) ≤ (p + 2) ^ C := by linarith
  have hsC : p + 1 ≤ (p + 2) ^ C := by linarith
  obtain ⟨J, inst, eta, U, hJ, hheight, hU, hvert, hint, hchar, hcontract, happrox, hintError, hrealError⟩ :=
    D.exists_externalFamily_contractive_vertical_expansion hq (hD.mono D hpq) T
      (fun x => (hTc x).mono hpq) (Real.exp (-q)) (Real.exp_pos (-q))
      (by rw [Real.exp_neg, inv_inv])
  let _ := inst
  refine ⟨J, inst, eta, U,
    hJ.trans (Real.exp_le_exp.mpr hvC), fun j i => (hheight j i).trans hvC,
    fun j x => ⟨(hU j x).1.mono hqC, (hU j x).2⟩, hvert, hcontract, ?_⟩
  intro Ω G _ _ P hP outer productive localLaw physical path weight hweight hscore
  have hsmall := frequency_projection_error_bound hp hJ
  obtain ⟨code, S, retained, hidentity, hS, hSinv, hretained, hmass, hlocal⟩ :=
    RationalFilteredNilmanifold.Niltest.exists_external_family_common_positive_kernel_projection
      T hT hTc P hP eta U hvert outer productive localLaw physical path weight
      (Real.exp_nonneg p) (Real.exp_nonneg (-(p + v + 8))) hweight happrox hscore hsmall
  have hdim : (finrank ℚ P : ℝ) ≤ p := by
    have h := Submodule.finrank_le P
    rw [finrank_eq_card_basis D.basis, Fintype.card_fin] at h
    exact (Nat.cast_le.mpr h).trans hD.1
  refine ⟨code, S, retained,
    fun x => ⟨(hS x).1, (hS x).2.1.mono (hpq.trans hqC), (hS x).2.2⟩,
    hidentity, hSinv, hretained, ?_, ?_⟩
  · exact (mass_div_frequency_count (outer.mass_nonneg productive) hp hv hdim hJ hnC).trans hmass
  · intro a ha
    obtain ⟨hpivot, hpositive⟩ := hlocal a ha
    refine ⟨fun i j hij => (Real.exp_le_exp.mpr (neg_le_neg htC)).trans_lt (hpivot i j hij), ?_⟩
    exact ((Real.exp_le_exp.mpr (by linarith : -((p + 2) ^ C) ≤ -p - 1)).trans
      (exp_sub_one_le_half_exp (-p))).trans hpositive

end Erdos3

end

section

namespace Erdos3
open Module CircleFourier
open scoped TensorProduct BigOperators Classical

structure ExternalFamilyPrecenterProjectionData
    {L σ X : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}
    (T : X → D.Niltest w) (p q : ℝ) where
  Freq : Type
  instFintype : Fintype Freq
  eta : Freq → L →ₗ[ℚ] ℚ
  U : Freq → X → D.Niltest w
  card_bound : (@Fintype.card Freq instFintype : ℝ) ≤ Real.exp q
  eta_height : ∀ j i, rationalLogHeight (eta j (D.basis i)) ≤ q
  U_bounds : ∀ j x, (U j x).ComplexityLE q ∧
    (U j x).orbit = (T x).orbit ∧ (U j x).normBound = (T x).normBound ∧
    (U j x).lipBound = (T x).lipBound
  vertical : ∀ j a (z : D.RealGroup), z ∈ D.filtration.realification.subgroup s → ∀ x,
    (U j a).observable (z • x) =
      character ((realifyFunctional (eta j) z.coord : ℝ) : CircleFourier.Circle) *
        (U j a).observable x
  contractive : ∀ j a b (ε : ℝ),
    (∀ x, ‖(T a).observable x - (T b).observable x‖ ≤ ε) →
    ∀ x, ‖(U j a).observable x - (U j b).observable x‖ ≤ ε
  select : ∀ {Ω G : Type} [Fintype Ω] [Fintype G],
    ∀ (P : Submodule ℚ L) (hP : P ≤ D.filtration.layer s),
    ∀ (outer : FiniteProbabilityWeights Ω) (productive : Finset Ω)
      (localLaw : Ω → FiniteProbabilityWeights G) (physical : Ω → G → X)
      (path : Ω → G → D.Space) (weight : Ω → G → ℂ),
    (∀ a x, ‖weight a x‖ ≤ Real.exp p) →
    (∀ a ∈ productive, Real.exp (-p) ≤ ((localLaw a).complexMean
      (fun x => weight a x * (T (physical a x)).observable (path a x))).re) →
    ∃ (code : Fin (finrank ℚ P) → Option Freq) (S : X → D.Niltest w)
      (retained : Finset Ω),
      (∀ x, (S x).UnitIntervalValued ∧ (S x).ComplexityLE q ∧
        (S x).orbit = (T x).orbit) ∧
      (∀ x, S x = (T x).kernelProjection (frequencyCodeKernel P eta code)
        ((finiteFrequencyKernel_le P _ _).trans hP)) ∧
      (∀ a (z : D.RealGroup), z.coord ∈ (frequencyCodeKernel P eta code).baseChange ℝ →
        ∀ x, (S a).observable (z • x) = (S a).observable x) ∧
      retained ⊆ productive ∧
      outer.mass productive * Real.exp (-q) ≤ outer.mass retained ∧
      ∀ a ∈ retained,
        (∀ i j, code i = some j → Real.exp (-q) <
          ‖(localLaw a).complexMean (fun x =>
            weight a x * (U j (physical a x)).observable (path a x))‖) ∧
        Real.exp (-q) ≤ ((localLaw a).complexMean
          (fun x => weight a x * (S (physical a x)).observable (path a x))).re

attribute [instance] ExternalFamilyPrecenterProjectionData.instFintype

theorem exists_externalFamilyPrecenterProjectionData :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L σ X : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}
      (T : X → D.Niltest w) (p : ℝ), 0 ≤ p → D.GeometryComplexityLE p →
      (∀ x, (T x).UnitIntervalValued) → (∀ x, (T x).ComplexityLE p) →
      Nonempty (ExternalFamilyPrecenterProjectionData T p ((p + 2) ^ C)) := by
  obtain ⟨C, hC, hproduce⟩ := exists_external_family_precenter_kernel_projection_budget
  refine ⟨C, hC, ?_⟩
  intro L σ X _ _ s d _ _ _ _ D w T p hp hD hT hTc
  obtain ⟨J, inst, eta, U, hJ, hheight, hU, hvert, hcontract, hselect⟩ :=
    hproduce T p hp hD hT hTc
  exact ⟨{
    Freq := J
    instFintype := inst
    eta := eta
    U := U
    card_bound := hJ
    eta_height := hheight
    U_bounds := hU
    vertical := hvert
    contractive := hcontract
    select := hselect }⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeOrbitFreezing
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem complex_expect_error_le {X : Type*} (A : Finset X) (f g : X → ℂ)
    {η : ℝ} (hη : 0 ≤ η) (herr : ∀ x ∈ A, ‖f x - g x‖ ≤ η) :
    ‖(𝔼 x ∈ A, f x) - (𝔼 x ∈ A, g x)‖ ≤ η := by
  rw [← Finset.expect_sub_distrib]
  by_cases hA : A.Nonempty
  · exact (RCLike.norm_expect_le (K := ℂ)).trans
      ((Finset.expect_le_expect herr).trans_eq (Finset.expect_const hA η))
  · have he := Finset.not_nonempty_iff_eq_empty.mp hA
    simpa only [he, Finset.expect_empty, norm_zero] using hη

theorem complex_discrepancy_after_freezing {X Y : Type*} (A : Finset X) (B : Finset Y)
    (f f₀ : X → ℂ) (g g₀ : Y → ℂ) {η₀ η₁ : ℝ} (hη₀ : 0 ≤ η₀) (hη₁ : 0 ≤ η₁)
    (hf : ∀ x ∈ A, ‖f x - f₀ x‖ ≤ η₀) (hg : ∀ y ∈ B, ‖g y - g₀ y‖ ≤ η₁) :
    ‖(𝔼 x ∈ A, f x) - (𝔼 y ∈ B, g y)‖ - η₀ - η₁ ≤
      ‖(𝔼 x ∈ A, f₀ x) - (𝔼 y ∈ B, g₀ y)‖ := by
  have hf' := complex_expect_error_le A f f₀ hη₀ hf
  have hg' := complex_expect_error_le B g g₀ hη₁ hg
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (𝔼 x ∈ A, f x) (𝔼 x ∈ A, f₀ x) (𝔼 y ∈ B, g y)
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (𝔼 x ∈ A, f₀ x) (𝔼 y ∈ B, g₀ y) (𝔼 y ∈ B, g y)
  rw [norm_sub_rev (𝔼 y ∈ B, g₀ y) (𝔼 y ∈ B, g y)] at h₂
  linarith

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct

theorem polynomialRationalGrid_uniform_cosets {σ L : Type*} [Fintype σ]
    [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    (D : RationalFilteredNilmanifold L s d) (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (q : ℕ) (hq : 0 < q)
    (g : (D.filtration.realification.adaptedPolynomialFiltration w).Group)
    (hg : D.filtration.PolynomialRationalGrid D.basis w q g) (x y : σ → ℤ)
    (hxy : ∀ j, (uniformPolynomialBCHPeriod (σ := σ) D.basis s s D.grid q : ℤ) ∣ x j - y j) :
    let f := fun z : σ → ℤ => D.filtration.adaptedPolynomialRealValueHom w (fun j => (z j : ℝ)) g
    ((QuotientGroup.mk (f x) : D.Space) = QuotientGroup.mk (f y)) ∧
    ((QuotientGroup.mk (f x)⁻¹ : D.Space) = QuotientGroup.mk (f y)⁻¹) := by
  obtain ⟨P, hdegree, hden, hval⟩ :=
    D.filtration.polynomialRationalGrid_exists_coordinates D.basis w hw q hq g hg
  dsimp only
  rw [← hval (fun j => (x j : ℝ)), ← hval (fun j => (y j : ℝ))]
  exact realPolynomialBCHMap_uniform_cosets D.basis D.filtration.lowerCentralSeries_eq_bot
    D.lattice s D.grid q P hdegree hden D.inner_grid x y hxy

theorem exists_native_rational_period (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d) (w : σ → ℕ),
      (∀ i, 0 < w i) → ∀ (p : ℝ), 0 ≤ p → D.GeometryComplexityLE p →
      (Fintype.card σ : ℝ) ≤ p → ∀ (q : ℕ), 0 < q → (q : ℝ) ≤ Real.exp p →
      ∃ M : ℕ, 0 < M ∧ (M : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∀ g : (D.filtration.realification.adaptedPolynomialFiltration w).Group,
          D.filtration.PolynomialRationalGrid D.basis w q g →
          let f := fun z : σ → ℤ => D.filtration.adaptedPolynomialRealValueHom w (fun j => (z j : ℝ)) g
          ∀ x y : σ → ℤ, (∀ j, (M : ℤ) ∣ x j - y j) →
            ((QuotientGroup.mk (f x) : D.Space) = QuotientGroup.mk (f y)) ∧
            ((QuotientGroup.mk (f x)⁻¹ : D.Space) = QuotientGroup.mk (f y)⁻¹) := by
  obtain ⟨a, _, hperiod⟩ := exists_uniformPolynomialBCHPeriod_exp_bound s s
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((Polynomial.X + 1 + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ _ d D w hw p hp hD hσ q hq hqp
  let M := uniformPolynomialBCHPeriod (σ := σ) D.basis s s D.grid q
  have hpp : p ≤ p + 1 := le_add_of_nonneg_right zero_le_one
  have hb := hperiod (σ := σ) D.basis D.grid ⌈Real.exp p⌉₊ q (p + 1)
    (by linarith) (by simpa only [Fintype.card_fin] using hD.1.trans hpp) (hσ.trans hpp)
    (ceil_exp_le_exp_add_one hp) (hD.2.1.trans (Real.exp_le_exp.mpr hpp))
    (hqp.trans (Real.exp_le_exp.mpr hpp))
    (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k))
  have hMb : (M : ℝ) ≤ Real.exp ((p + C) ^ C) := by
    apply hb.trans (Real.exp_le_exp.mpr _)
    simpa [Polynomial.eval₂_pow] using hbudget p hp
  exact ⟨M, uniformPolynomialBCHPeriod_pos D.basis s s D.grid q D.grid_pos hq, hMb,
    fun g hg x y hxy => D.polynomialRationalGrid_uniform_cosets w hw q hq g hg x y hxy⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open NilpotentLieBCHGroup
open scoped TensorProduct

theorem exists_slow_factor_freezing (s r : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d) (w : σ → ℕ),
      (∀ i, 0 < w i) → ∀ (p : ℝ), 0 ≤ p → (Fintype.card σ : ℝ) ≤ p →
      ∀ S : D.Niltest w, S.ComplexityLE p →
      ∀ (E b R : (D.filtration.realification.adaptedPolynomialFiltration w).Group)
        (κ : D.RealGroup), κ ∈ D.realLattice →
        E * b * R * D.filtration.realification.adaptedConstantGroupHom w κ =
          ⟨⟨S.orbit.log, S.orbit.property⟩⟩ →
        ∀ (T : σ → ℝ), (∀ i, 0 < T i) →
          D.filtration.PolynomialSlowBound D.basis w T (Real.exp ((p + 2) ^ r)) E →
          ∀ (x : σ → ℤ) (z : σ → ℝ) (r₀ : D.RealGroup) (δ : ℝ), 0 ≤ δ →
            (∀ i, |(x i : ℝ)| ≤ T i) → (∀ i, |z i| ≤ T i) →
            (∀ i, |(x i : ℝ) - z i| ≤ T i * δ) →
            (QuotientGroup.mk (D.filtration.adaptedPolynomialRealValueHom w
              (fun i => (x i : ℝ)) R) : D.Space) = QuotientGroup.mk r₀ →
            ‖S.eval x - S.observable (QuotientGroup.mk
              (D.filtration.adaptedPolynomialRealValueHom w z E *
                D.filtration.adaptedPolynomialRealValueHom w (fun i => (x i : ℝ)) b * r₀))‖ ≤
              Real.exp ((p + C) ^ C) * δ := by
  obtain ⟨a, _, hmove⟩ := exists_polynomialSlowBound_dist_exp s r
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (Polynomial.X + (Polynomial.X + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ _ _ _ _ _ d D w hw p hp hσ S hS E b R κ hκ hprod T hT hE x z r₀ δ hδ hx hz hxz hR
  have hdist := hmove D w hw p hp hS.1 hσ T hT E hE
    (fun i => (x i : ℝ)) z δ hδ hx hz hxz
  have hfreeze := S.eval_freeze_of_lattice_factorization E b R κ hκ hprod x
    (D.filtration.adaptedPolynomialRealValueHom w z E) r₀ hS hR hdist
  apply hfreeze.trans
  rw [← mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr _) hδ
  simpa [Polynomial.eval₂_pow] using hbudget p hp

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open NilpotentLieBCHGroup
open scoped TensorProduct

theorem exists_anchored_factor_freezing (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d) (w : σ → ℕ),
      (∀ i, 0 < w i) → ∀ p : ℝ, 0 ≤ p → D.GeometryComplexityLE p →
      (Fintype.card σ : ℝ) ≤ p → ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
      ∃ P : ℕ, 0 < P ∧ (P : ℝ) ≤ Real.exp ((p + 2) ^ C) ∧
      ∀ S : D.Niltest w, S.ComplexityLE p →
      ∀ (E b R : (D.filtration.realification.adaptedPolynomialFiltration w).Group)
        (κ : D.RealGroup), κ ∈ D.realLattice →
        E * b * R * D.filtration.realification.adaptedConstantGroupHom w κ =
          ⟨⟨S.orbit.log, S.orbit.property⟩⟩ →
        D.filtration.PolynomialRationalGrid D.basis w q R →
        ∀ A : σ → ℝ, (∀ i, 0 < A i) →
          D.filtration.PolynomialSlowBound D.basis w A (Real.exp ((p + 2) ^ a)) E →
          ∀ z : σ → ℤ, (∀ i, |(z i : ℝ)| ≤ A i) →
            let l₀ := D.filtration.adaptedPolynomialRealValueHom w (fun i => (z i : ℝ)) E
            let r₀ := D.filtration.adaptedPolynomialRealValueHom w (fun i => (z i : ℝ)) R
            (∀ i, |(D.basis.baseChange ℝ).repr l₀.coord i| ≤ Real.exp ((p + 2) ^ C)) ∧
            (D.basis.baseChange ℝ).equivFun r₀.coord ∈ realDenominatorGrid q ∧
            ∀ (x : σ → ℤ) (δ : ℝ), 0 ≤ δ →
              (∀ i, |(x i : ℝ)| ≤ A i) → (∀ i, (P : ℤ) ∣ x i - z i) →
              (∀ i, |(x i : ℝ) - (z i : ℝ)| ≤ A i * δ) →
              ‖S.eval x - S.observable (QuotientGroup.mk
                (l₀ * D.filtration.adaptedPolynomialRealValueHom w (fun i => (x i : ℝ)) b * r₀))‖ ≤
                Real.exp ((p + 2) ^ C) * δ := by
  obtain ⟨u, _, hperiod⟩ := exists_native_rational_period s
  obtain ⟨v, _, hfreeze⟩ := exists_slow_factor_freezing s a
  let X : Polynomial ℕ := Polynomial.X
  let B := Polynomial.C s * (X + 1) + (X + 2) ^ a +
    (X + Polynomial.C u) ^ u + (X + Polynomial.C v) ^ v
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_fixed_power_budget B
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ _ _ _ _ _ d D w hw p hp hD hσ q hq hqp
  have hsum : (s : ℝ) * (p + 1) + (p + 2) ^ a + (p + u) ^ u + (p + v) ^ v ≤
      (p + 2) ^ C := by
    simpa [B, X, Polynomial.eval₂_pow] using hbudget p hp
  have hcoord : (s : ℝ) * (p + 1) + (p + 2) ^ a ≤ (p + 2) ^ C := by
    nlinarith [pow_nonneg (by positivity : 0 ≤ p + (u : ℝ)) u,
      pow_nonneg (by positivity : 0 ≤ p + (v : ℝ)) v]
  have hu : (p + u) ^ u ≤ (p + 2) ^ C := by
    nlinarith [pow_nonneg (by positivity : 0 ≤ p + 2) a,
      pow_nonneg (by positivity : 0 ≤ p + (v : ℝ)) v, Nat.cast_nonneg (α := ℝ) s]
  have hv : (p + v) ^ v ≤ (p + 2) ^ C := by
    nlinarith [pow_nonneg (by positivity : 0 ≤ p + 2) a,
      pow_nonneg (by positivity : 0 ≤ p + (u : ℝ)) u, Nat.cast_nonneg (α := ℝ) s]
  obtain ⟨P, hP, hPb, hcoset⟩ := hperiod D w hw p hp hD hσ q hq hqp
  refine ⟨P, hP, hPb.trans (Real.exp_le_exp.mpr hu), ?_⟩
  intro S hS E b R κ hκ hprod hgrid A hA hE z hz l₀ r₀
  refine ⟨?_, D.filtration.polynomialRationalGrid_value D.basis w q R hgrid z, ?_⟩
  · intro i
    have hzbound := D.filtration.polynomialSlowBound_value D.basis w hw A hA
      (Real.exp_nonneg _) E hE (fun j => (z j : ℝ)) hz i
    have hn1 : (Fintype.card σ : ℝ) + 1 ≤ Real.exp p := by
      linarith [Real.add_one_le_exp p]
    apply hzbound.trans
    calc
      _ ≤ Real.exp s * (Real.exp p) ^ s * Real.exp ((p + 2) ^ a) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (Real.add_one_le_exp (s : ℝ))
            (pow_le_pow_left₀ (by positivity) hn1 _) (by positivity) (Real.exp_nonneg _))
          (Real.exp_nonneg _)
      _ = Real.exp ((s : ℝ) * (p + 1) + (p + 2) ^ a) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := Real.exp_le_exp.mpr hcoord
  · intro x δ hδ hx hcongr hdist
    have hb := hfreeze D w hw p hp hσ S hS E b R κ hκ hprod A hA hE
      x (fun i => (z i : ℝ)) r₀ δ hδ hx hz hdist (hcoset R hgrid x z hcongr).1
    exact hb.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hv) hδ)

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open NilpotentLieBCHGroup
open scoped TensorProduct BigOperators

theorem exists_auxiliary_frozen_discrepancy (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [Fintype σ] [DecidableEq σ]
      [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d) (w : σ → ℕ),
      (∀ i, 0 < w i) → ∀ p : ℝ, 0 ≤ p → D.GeometryComplexityLE p →
      (Fintype.card σ : ℝ) ≤ p → ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
      ∃ (P : ℕ) (hP : 0 < P), (P : ℝ) ≤ Real.exp ((p + 2) ^ C) ∧
      ∀ S : D.Niltest w, S.ComplexityLE p → S.UnitIntervalValued →
      ∀ (E b R : (D.filtration.realification.adaptedPolynomialFiltration w).Group)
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
              ∃ l₀ r₀ : D.RealGroup,
                (∀ i, |(D.basis.baseChange ℝ).repr l₀.coord i| ≤ Real.exp ((p + 2) ^ C)) ∧
                (D.basis.baseChange ℝ).equivFun r₀.coord ∈ realDenominatorGrid q ∧
                let T : (σ → ℤ) → ℂ := fun x => S.observable (QuotientGroup.mk
                  (l₀ * D.filtration.adaptedPolynomialRealValueHom w (fun i => (x i : ℝ)) b * r₀))
                ‖(𝔼 x, F x) - (𝔼 x, G x)‖ - 8 * ε - 2 * (Real.exp ((p + 2) ^ C) * δ) ≤
                  ‖(𝔼 x ∈ partitionCell c₀ k, residueBoxStrideValue T u M x) -
                    (𝔼 x ∈ partitionCell c₁ k, residueBoxStrideValue T u M x)‖ := by
  obtain ⟨C, hC, hanchor⟩ := exists_anchored_factor_freezing s a
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ _ _ _ _ _ _ d D w hw p hp hD hσ q hq hqp
  obtain ⟨P, hP, hPb, hfreeze⟩ := hanchor D w hw p hp hD hσ q hq hqp
  refine ⟨P, hP, hPb, ?_⟩
  intro S hS hunit E b R κ hκ hprod hgrid A hA hE M hM lo N H hH hHN u v J hJ hv hcop
    δ ε hδ hε hsize hphysical hsmall Q c₀ c₁ F G
  have hG : ∀ x, ‖G x‖ ≤ 1 := fun x => hunit.norm_le_one _
  obtain ⟨k, hk₀, hk₁, hgap⟩ := exists_auxiliary_residue_piece lo N H hH hHN
    (fun _ => M) (fun _ => M * P) J (fun _ => hM) (fun _ => Nat.mul_pos hM hP) hJ
    u v hv hcop hε hsmall F G hG
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hk₀
  have hzb := residueBox_stride_bound lo N M hM u (fun _ => (M : ℤ)) u
    (fun _ _ hx => hx) A hphysical z
  let z₀ := commonStrideIndex u M (fun i => (z i).val)
  let l₀ := D.filtration.adaptedPolynomialRealValueHom w (fun i => (z₀ i : ℝ)) E
  let r₀ := D.filtration.adaptedPolynomialRealValueHom w (fun i => (z₀ i : ℝ)) R
  obtain ⟨hl₀, hr₀, hpoint⟩ := hfreeze S hS E b R κ hκ hprod hgrid A hA hE z₀ hzb
  refine ⟨k, hk₀, hk₁, l₀, r₀, hl₀, hr₀, ?_⟩
  intro T
  have hstep : ∀ i j, (Q i).step j = 1 := comparableBoxPartitions_step N H hH hHN
  have hwidth : ∀ i, ((Q i).length (k i).1 : ℝ) ≤ (M : ℝ) * A i * δ := by
    intro i
    have hlen : ((Q i).length (k i).1 : ℝ) < 2 * (H i : ℝ) := by
      exact_mod_cast (comparableBoxPartitions_length N H hH hHN i (k i).1).2
    exact hlen.le.trans (hsize i)
  have hnear₀ : ∀ x ∈ partitionCell c₀ k,
      ‖F x - residueBoxStrideValue T u M x‖ ≤ Real.exp ((p + 2) ^ C) * δ := by
    intro x hx
    have hgeom := auxiliaryPiece_stride_geometry lo N Q hstep M P hM hP
      u (fun _ => (M : ℤ)) u (fun _ _ he => he) k x z hx hz A δ hwidth
    have hxb := residueBox_stride_bound lo N M hM u (fun _ => (M : ℤ)) u
      (fun _ _ he => he) A hphysical x
    exact hpoint (commonStrideIndex u M (fun i => (x i).val)) δ hδ hxb hgeom.1 hgeom.2
  have hnear₁ : ∀ x ∈ partitionCell c₁ k,
      ‖G x - residueBoxStrideValue T u M x‖ ≤ Real.exp ((p + 2) ^ C) * δ := by
    intro x hx
    have hgeom := auxiliaryPiece_stride_geometry lo N Q hstep M P hM hP
      u (fun i => (M * J i : ℕ)) v
      (fun i => refinedResidue_implies_base M (J i) (u i) (v i) (hv i)) k x z hx hz A δ hwidth
    have hxb := residueBox_stride_bound lo N M hM u (fun i => (M * J i : ℕ)) v
      (fun i => refinedResidue_implies_base M (J i) (u i) (v i) (hv i)) A hphysical x
    exact hpoint (commonStrideIndex u M (fun i => (x i).val)) δ hδ hxb hgeom.1 hgeom.2
  have hη : 0 ≤ Real.exp ((p + 2) ^ C) * δ := mul_nonneg (Real.exp_nonneg _) hδ
  have herr := complex_discrepancy_after_freezing (partitionCell c₀ k) (partitionCell c₁ k)
    F (residueBoxStrideValue T u M) G (residueBoxStrideValue T u M) hη hη hnear₀ hnear₁
  linarith

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3

open VectorPolynomial
open scoped TensorProduct

namespace NilpotentLieFiltration

theorem polynomialOrbitCoordinates_realValue {σ L : Type*}
    [LieRing L] [LieAlgebra ℚ L] {s : ℕ} (F : NilpotentLieFiltration L s)
    (w : σ → ℕ) (g : F.realification.PolynomialOrbit w) (x : σ → ℤ) :
    F.adaptedPolynomialRealValueHom w (fun i => (x i : ℝ))
        (F.realification.polynomialOrbitCoordinates w g) =
      F.realification.polynomialOrbitEval w x g := by
  apply NilpotentLieBCHGroup.ext
  change eval₂ (fun i => (x i : ℝ)) g.log = eval (fun i => (x i : ℚ)) g.log
  simpa only [map_intCast] using
    (eval₂_algebraMap (S := ℝ) (fun i => (x i : ℚ)) g.log)

end NilpotentLieFiltration

namespace RationalFilteredNilmanifold

theorem exists_native_orbit_rational_period (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d) (w : σ → ℕ),
      (∀ i, 0 < w i) → ∀ (p : ℝ), 0 ≤ p → D.GeometryComplexityLE p →
      (Fintype.card σ : ℝ) ≤ p → ∀ (q : ℕ), 0 < q → (q : ℝ) ≤ Real.exp p →
      ∃ M : ℕ, 0 < M ∧ (M : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∀ g : D.filtration.realification.PolynomialOrbit w,
          CoefficientGrid (D.basis.baseChange ℝ) q g.log →
          ∀ x y : σ → ℤ, (∀ j, (M : ℤ) ∣ x j - y j) →
            ((QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval w x g) : D.Space) =
              QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval w y g)) ∧
            ((QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval w x g)⁻¹ : D.Space) =
              QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval w y g)⁻¹) := by
  obtain ⟨C, hC, hperiod⟩ := exists_native_rational_period s
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ _ d D w hw p hp hD hσ q hq hqp
  obtain ⟨M, hM, hMp, hsolve⟩ := hperiod D w hw p hp hD hσ q hq hqp
  refine ⟨M, hM, hMp, ?_⟩
  intro g hg x y hxy
  have hgrid := (D.filtration.polynomialRationalGrid_iff_formal D.basis w q
    (D.filtration.realification.polynomialOrbitCoordinates w g)).mpr hg
  have h := hsolve (D.filtration.realification.polynomialOrbitCoordinates w g) hgrid x y hxy
  simpa only [D.filtration.polynomialOrbitCoordinates_realValue] using h

end RationalFilteredNilmanifold
end Erdos3

end

section

namespace Erdos3

open RationalFilteredNilmanifold NilpotentLieBCHGroup
open scoped TensorProduct

theorem exists_native_orbit_local_control (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] {d : ℕ}
      {D : RationalFilteredNilmanifold L s d}
      {g : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group}
      {eta : L →ₗ[ℚ] ℚ} {A : σ → ℝ} {p : ℝ}
      (R : NativePolynomialOrbitFactors D g eta A p),
      0 ≤ p → D.GeometryComplexityLE p → (Fintype.card σ : ℝ) ≤ p → (∀ i, 0 < A i) →
      ∃ P : ℕ, 0 < P ∧ (P : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        (∀ x y : σ → ℤ, (∀ i, (P : ℤ) ∣ x i - y i) →
          ((QuotientGroup.mk (R.rationalValue x) : D.Space) = QuotientGroup.mk (R.rationalValue y)) ∧
          ((QuotientGroup.mk (R.rationalValue x)⁻¹ : D.Space) = QuotientGroup.mk (R.rationalValue y)⁻¹)) ∧
        (letI := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
          (D.basis.baseChange ℝ)
         ∀ (x y : σ → ℤ) (δ : ℝ), 0 ≤ δ →
           (∀ i, |(x i : ℝ)| ≤ A i) → (∀ i, |(y i : ℝ)| ≤ A i) →
           (∀ i, |(x i : ℝ) - (y i : ℝ)| ≤ A i * δ) →
           dist (R.slowValue x) (R.slowValue y) ≤ Real.exp ((p + C) ^ C) * δ) := by
  obtain ⟨a, _, hcoeff⟩ := exists_native_orbit_coefficient_control
  obtain ⟨b, _, hperiod⟩ := exists_native_rational_period s
  obtain ⟨c, _, hmetric⟩ := exists_polynomialSlowBound_dist_exp s 1
  let X : Polynomial ℕ := Polynomial.X
  let Q := X + (X + Polynomial.C a) ^ a + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((Q + Polynomial.C b) ^ b + (Q + Polynomial.C c) ^ c)
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ _ _ _ _ _ d D g eta A p R hp hD hσ hA
  obtain ⟨m, hm, hmb, hgrid, hslow⟩ := hcoeff R hp hD hA
  let q := p + (p + a) ^ a + 2
  have hpow : 0 ≤ (p + a) ^ a := by positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := by dsimp [q]; linarith
  have haq : (p + a) ^ a ≤ q := by dsimp [q]; linarith
  have hsum : (q + b) ^ b + (q + c) ^ c ≤ (p + C) ^ C := by
    simpa [Q, X, q, Polynomial.eval₂_pow] using hbudget p hp
  have hbC : (q + b) ^ b ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (by positivity)).trans hsum
  have hcC : (q + c) ^ c ≤ (p + C) ^ C :=
    (le_add_of_nonneg_left (by positivity)).trans hsum
  obtain ⟨P, hP, hPb, hcosets⟩ := hperiod D (fun _ : σ => 1) (fun _ => Nat.zero_lt_one)
    q hq (hD.mono D hpq) (hσ.trans hpq) m hm (hmb.trans (Real.exp_le_exp.mpr haq))
  refine ⟨P, hP, hPb.trans (Real.exp_le_exp.mpr hbC), hcosets R.rational hgrid, ?_⟩
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  intro x y δ hδ hx hy hxy
  have hs := D.filtration.polynomialSlowBound_mono D.basis (fun _ : σ => 1) A hA
    (Real.exp_le_exp.mpr (by simp only [pow_one]; linarith : (p + a) ^ a ≤ (q + 2) ^ 1))
    R.slow hslow
  have hd := hmetric D (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) q hq (hD.mono D hpq)
    (hσ.trans hpq) A hA R.slow hs (fun i => (x i : ℝ)) (fun i => (y i : ℝ)) δ hδ hx hy hxy
  exact hd.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hcC) hδ)

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold

open VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct NNReal

theorem exists_orbit_factor_freezing (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d) (w : σ → ℕ),
      (∀ i, 0 < w i) → ∀ (p : ℝ), 0 ≤ p → D.GeometryComplexityLE p →
      (Fintype.card σ : ℝ) ≤ p →
      ∀ (Φ : D.Space → ℂ) (K : ℝ≥0), (∀ x, ‖Φ x‖ ≤ 1) →
      (letI := D.metricSpace; LipschitzWith K Φ) → (K : ℝ) ≤ Real.exp p →
      ∀ ε b γ g : D.filtration.realification.PolynomialOrbit w,
        ε * b * γ = g → ∀ T : σ → ℝ, (∀ i, 0 < T i) →
        CoefficientBound (D.basis.baseChange ℝ) T (Real.exp ((p + 2) ^ a)) ε.log →
        ∀ (x y : σ → ℤ) (δ : ℝ), 0 ≤ δ →
        (∀ i, |(x i : ℝ)| ≤ T i) → (∀ i, |(y i : ℝ)| ≤ T i) →
        (∀ i, |(x i : ℝ) - y i| ≤ T i * δ) →
        (QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval w x γ) : D.Space) =
          QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval w y γ) →
        ‖Φ (QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval w x g)) -
          Φ (QuotientGroup.mk
            (D.filtration.realification.polynomialOrbitEval w y ε *
             D.filtration.realification.polynomialOrbitEval w x b *
             D.filtration.realification.polynomialOrbitEval w y γ))‖ ≤
          Real.exp ((p + C) ^ C) * δ := by
  obtain ⟨c, _, hmove⟩ := exists_polynomialSlowBound_dist_exp s a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (Polynomial.X + (Polynomial.X + Polynomial.C c) ^ c)
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ _ _ _ _ _ d D w hw p hp hD hσ Φ K hΦ hLip hK ε b γ g hprod T hT hε x y δ hδ hx hy hxy hγ
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  let S : D.Niltest w := {
    orbit := g
    observable := Φ
    normBound := 1
    lipBound := K
    norm_le := hΦ
    lipschitz := hLip }
  have hslow := (D.filtration.polynomialSlowBound_iff_formal D.basis w T _
    (D.filtration.realification.polynomialOrbitCoordinates w ε)).mpr hε
  have hdist := hmove D w hw p hp hD hσ T hT
    (D.filtration.realification.polynomialOrbitCoordinates w ε) hslow
    (fun i => (x i : ℝ)) (fun i => (y i : ℝ)) δ hδ hx hy hxy
  simp only [D.filtration.polynomialOrbitCoordinates_realValue] at hdist
  have hfreeze := S.observable_freeze_factors
    (D.filtration.realification.polynomialOrbitEval w x ε)
    (D.filtration.realification.polynomialOrbitEval w y ε)
    (D.filtration.realification.polynomialOrbitEval w x b)
    (D.filtration.realification.polynomialOrbitEval w x γ)
    (D.filtration.realification.polynomialOrbitEval w y γ) hγ
  have hg : D.filtration.realification.polynomialOrbitEval w x g =
      D.filtration.realification.polynomialOrbitEval w x ε *
      D.filtration.realification.polynomialOrbitEval w x b *
      D.filtration.realification.polynomialOrbitEval w x γ := by
    rw [← hprod, map_mul, map_mul]
  rw [hg]
  apply hfreeze.trans
  have hcost : p + (p + c) ^ c ≤ (p + C) ^ C := by
    simpa [Polynomial.eval₂_pow] using hbudget p hp
  calc
    _ ≤ Real.exp p * (Real.exp ((p + c) ^ c) * δ) :=
      mul_le_mul hK hdist dist_nonneg (Real.exp_pos p).le
    _ = Real.exp (p + (p + c) ^ c) * δ := by rw [← mul_assoc, ← Real.exp_add]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hcost) hδ

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.NativeQuadrupleCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

def additiveQuadrupleShift {G : Type*} [AddGroup G] (a h k : G) (i : Bool × Bool) : G :=
  (if i.1 then k else h) - (if i.2 then a else 0)

namespace NativeCorrelationStructure

open scoped BigOperators

variable {s r N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
  (W : NativeCorrelationStructure s r N p f)

theorem selectedCoordinate_card_bound :
    (Fintype.card (Fin W.mixed.outputDim × Fin W.family.outputDim) : ℝ) ≤ Real.exp (2 * p) := by
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  calc
    _ ≤ Real.exp p * Real.exp p := mul_le_mul W.mixed.output_bound W.family.output_bound
      (Nat.cast_nonneg _) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem exists_fixed_coordinate_quadruples (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∃ (coordinate : Bool × Bool → Fin W.mixed.outputDim × Fin W.family.outputDim)
      (Q : Finset (ZMod N × ZMod N × ZMod N)), Q.Nonempty ∧
      Real.exp (-((p + 3) ^ 3 + 8 * p)) * (Fintype.card (ZMod N) : ℝ) ^ 3 ≤ (Q.card : ℝ) ∧
      (∀ t ∈ Q, ∀ i : Bool × Bool,
        ∃ hi : additiveQuadrupleShift t.1 t.2.1 t.2.2 i ∈ W.shifts,
          (W.selectedWitness ⟨additiveQuadrupleShift t.1 t.2.1 t.2.2 i, hi⟩).coordinate = coordinate i) ∧
      ∀ t ∈ Q, Real.exp (-((p + 3) ^ 3)) ≤
        additiveQuadrupleCorrelation W.selectedCorrelator t.1 t.2.1 t.2.2 := by
  classical
  obtain ⟨Q, hQ, hdense, hcorr⟩ := W.exists_selected_correlator_quadruples_budget hf
  have hmem (t) (ht : t ∈ Q) (i : Bool × Bool) :
      additiveQuadrupleShift t.1 t.2.1 t.2.2 i ∈ W.shifts := by
    obtain ⟨h₁, h₂, h₃, h₄, _⟩ := hcorr t ht
    rcases i with ⟨b, c⟩
    cases b <;> cases c
    · simpa only [additiveQuadrupleShift, Bool.false_eq_true, ite_false, sub_zero] using h₁
    · simpa only [additiveQuadrupleShift, Bool.false_eq_true, ite_false, ite_true] using h₂
    · simpa only [additiveQuadrupleShift, Bool.false_eq_true, ite_false, ite_true, sub_zero] using h₃
    · simpa only [additiveQuadrupleShift, ite_true] using h₄
  let rel (t : ZMod N × ZMod N × ZMod N) (i : Bool × Bool)
      (j : Fin W.mixed.outputDim × Fin W.family.outputDim) : Prop :=
    ∃ hi : additiveQuadrupleShift t.1 t.2.1 t.2.2 i ∈ W.shifts,
      (W.selectedWitness ⟨additiveQuadrupleShift t.1 t.2.1 t.2.2 i, hi⟩).coordinate = j
  have hchoice : ∀ t ∈ Q, ∀ i, ∃ j, rel t i j := by
    intro t ht i
    exact ⟨_, hmem t ht i, rfl⟩
  obtain ⟨coordinate, S, hsub, hS, hsize, hfixed⟩ := exists_large_fixed_choices Q hQ rel hchoice
    W.selectedCoordinate_card_bound
  have hsize' : Real.exp (-(8 * p)) * (Q.card : ℝ) ≤ (S.card : ℝ) := by
    have hcard : (Fintype.card (Bool × Bool) : ℝ) = 4 := by norm_num
    rw [hcard, show -(2 * p) * 4 = -(8 * p) by ring] at hsize
    exact hsize
  refine ⟨coordinate, S, hS, ?_, hfixed, fun t ht => (hcorr t (hsub ht)).2.2.2.2⟩
  calc
    _ = Real.exp (-(8 * p)) * (Real.exp (-((p + 3) ^ 3)) * (Fintype.card (ZMod N) : ℝ) ^ 3) := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ Real.exp (-(8 * p)) * (Q.card : ℝ) :=
      mul_le_mul_of_nonneg_left hdense (Real.exp_nonneg _)
    _ ≤ _ := hsize'

end NativeCorrelationStructure

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativePositiveCorrelation
noncomputable section
namespace OAI

section

namespace Erdos3.NativeVectorCorrelation

open scoped TensorProduct BigOperators

attribute [local instance] NativeVectorCorrelation.lie NativeVectorCorrelation.algebra
  NativeVectorCorrelation.topology NativeVectorCorrelation.topologicalAdd
  NativeVectorCorrelation.continuousSMul NativeVectorCorrelation.hausdorff

theorem exists_absorb_positive {I : Type*} {degree N : ℕ} [NeZero N] {p : ℝ}
    (f : I → ZMod N → ℂ) (A : ZMod N → ℝ) (hp : 2 ≤ p)
    (hA : PositiveCyclicNiltest.{0} degree N p A)
    (W : NativeVectorCorrelation degree N p (fun i x => (A x : ℂ) * f i x)) :
    Nonempty (NativeVectorCorrelation degree N (productNiltestBudget (raisedNiltestBudget p)) f) := by
  rcases hA with @⟨L, lie, alg, s, dim, top, add, smul, t2, D, hs, T, hT, hTc, heval⟩
  let U := T.raiseStep hs
  have hpq : p ≤ raisedNiltestBudget p := le_raisedNiltestBudget p
  have hU : U.ComplexityLE (raisedNiltestBudget p) :=
    T.raiseStep_complexity hs (by linarith) hTc
  have hval (x : ZMod N) : (A x : ℂ) = star (U.evalCyclic N (fun _ => x)) := by
    rw [RationalFilteredNilmanifold.Niltest.raiseStep_evalCyclic]
    apply Complex.ext
    · simp only [Complex.ofReal_re, Complex.star_def, Complex.conj_re, heval]
    · simp only [Complex.ofReal_im, Complex.star_def, Complex.conj_im,
        (T.unit_interval_evalCyclic hT N (fun _ => x)).1, neg_zero]
  let W' : NativeVectorCorrelation degree N (raisedNiltestBudget p)
      (fun iu : I × Unit => fun x => f iu.1 x * star (U.evalCyclic N (fun _ => x))) := {
    L := W.L
    dim := W.dim
    model := W.model
    test := W.test
    complexity := W.complexity.mono hpq
    coordinate := (W.coordinate, ())
    correlation := by
      have h := (Real.exp_le_exp.mpr (neg_le_neg hpq)).trans W.correlation
      simpa only [hval, mul_comm] using h }
  exact exists_absorb (D.raiseStep hs) (fun _ : Unit => U) f (hp.trans hpq) (fun _ => hU) W'

end Erdos3.NativeVectorCorrelation

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.StrongRefiltrationRealPolynomialLift
noncomputable section
namespace OAI

section

namespace Erdos3

open VectorPolynomial

variable {σ L M : Type*} [LieRing L] [LieAlgebra ℚ L]
  [LieRing M] [LieAlgebra ℚ M]

theorem exists_unique_quotient_fiber_polynomial_lift
    (I : LieIdeal ℚ L) (J : LieIdeal ℚ M)
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ x ∈ I, φ x ∈ J)
    (hinj : ∀ x ∈ I, φ x = 0 → x = 0)
    (honto : ∀ y ∈ J, ∃ x ∈ I, φ x = y)
    (pbar : VectorPolynomial σ ℚ (L ⧸ I)) (q : VectorPolynomial σ ℚ M)
    (hcompat : map (lieQuotientProjection I J φ hφ).toLinearMap pbar =
      map (lieQuotientMap J).toLinearMap q) :
    ∃! p : VectorPolynomial σ ℚ L,
      map (lieQuotientMap I).toLinearMap p = pbar ∧ map φ.toLinearMap p = q := by
  let H := lieQuotientFiberProduct I J φ hφ
  let e := lieQuotientFiberEquiv I J φ hφ hinj honto
  have hc (a : σ →₀ ℕ) : coefficients (pair pbar q) a ∈ H.toSubmodule := by
    change lieQuotientProjection I J φ hφ (coefficients (pair pbar q) a).1 =
      lieQuotientMap J (coefficients (pair pbar q) a).2
    simpa only [coefficients_pair, coefficients_map, LieHom.coe_toLinearMap] using
      congrArg (fun P => coefficients P a) hcompat
  let r := restrictCoefficients H.toSubmodule (pair pbar q) hc
  let p := map e.symm.toLinearEquiv.toLinearMap r
  have he (a : σ →₀ ℕ) : (e (coefficients p a)).val =
      (coefficients pbar a, coefficients q a) := by
    change (e (coefficients (map e.symm.toLinearEquiv.toLinearMap r) a)).val = _
    rw [coefficients_map]
    change (e (e.symm (coefficients r a))).val = _
    rw [e.apply_symm_apply]
    exact (coefficients_restrictCoefficients H.toSubmodule (pair pbar q) hc a).trans
      (coefficients_pair pbar q a)
  have hpbar : map (lieQuotientMap I).toLinearMap p = pbar := by
    apply coefficients.injective
    ext a
    rw [coefficients_map]
    exact congrArg Prod.fst (he a)
  have hpq : map φ.toLinearMap p = q := by
    apply coefficients.injective
    ext a
    rw [coefficients_map]
    exact congrArg Prod.snd (he a)
  refine ⟨p, ⟨hpbar, hpq⟩, ?_⟩
  intro p' hp'
  apply coefficients.injective
  ext a
  apply e.injective
  apply Subtype.ext
  apply Prod.ext
  · change lieQuotientMap I (coefficients p' a) = lieQuotientMap I (coefficients p a)
    have h := congrArg (fun P => coefficients P a) (hp'.1.trans hpbar.symm)
    simpa only [coefficients_map, LieHom.coe_toLinearMap] using h
  · change φ (coefficients p' a) = φ (coefficients p a)
    have h := congrArg (fun P => coefficients P a) (hp'.2.trans hpq.symm)
    simpa only [coefficients_map, LieHom.coe_toLinearMap] using h

namespace NilpotentLieFiltration

variable {s : ℕ} (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M s)
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)

theorem exists_unique_adapted_quotient_fiber_polynomial_lift
    (hinj : ∀ x ∈ F.layer s, φ x = 0 → x = 0)
    (honto : ∀ y ∈ G.layer s, ∃ x ∈ F.layer s, φ x = y)
    (w : σ → ℕ) (pbar : VectorPolynomial σ ℚ (L ⧸ F.layerIdeal s))
    (q : VectorPolynomial σ ℚ M)
    (hcompat : map (lieQuotientProjection (F.layerIdeal s) (G.layerIdeal s) φ (hφ s)).toLinearMap
      pbar = map (lieQuotientMap (G.layerIdeal s)).toLinearMap q)
    (hpbar : ∀ a, coefficients pbar a ∈
      (F.layer (Finsupp.weight w a)).map (lieQuotientMap (F.layerIdeal s)).toLinearMap)
    (hq : G.Adapted w q) :
    ∃! p : VectorPolynomial σ ℚ L,
      F.Adapted w p ∧ map (lieQuotientMap (F.layerIdeal s)).toLinearMap p = pbar ∧
        map φ.toLinearMap p = q := by
  obtain ⟨p, ⟨heq, hproj⟩, huniq⟩ := exists_unique_quotient_fiber_polynomial_lift
    (F.layerIdeal s) (G.layerIdeal s) φ (hφ s) hinj honto pbar q hcompat
  have hadapt : F.Adapted w p := by
    apply (F.adapted_iff_coefficients w p).mpr
    intro a
    apply (F.mem_layer_iff_quotient_and_projection G φ hφ hinj (Finsupp.weight w a) _).mpr
    have heqa := congrArg (fun P => coefficients P a) heq
    have hproja := congrArg (fun P => coefficients P a) hproj
    simp only [coefficients_map, LieHom.coe_toLinearMap] at heqa hproja
    rw [heqa, hproja]
    exact ⟨hpbar a, (G.adapted_iff_coefficients w q).mp hq a⟩
  exact ⟨p, ⟨hadapt, heq, hproj⟩, fun p' hp' => huniq p' hp'.2⟩

theorem exists_unique_quotient_fiber_polynomialOrbit_lift
    {r : ℕ} (F : NilpotentLieFiltration L (r + 1)) (G : NilpotentLieFiltration M (r + 1))
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)
    (hinj : ∀ x ∈ F.layer (r + 1), φ x = 0 → x = 0)
    (honto : ∀ y ∈ G.layer (r + 1), ∃ x ∈ F.layer (r + 1), φ x = y)
    (w : σ → ℕ) (pbar : F.quotientTop.PolynomialOrbit w) (q : G.PolynomialOrbit w)
    (hcompat : map (lieQuotientProjection (F.layerIdeal (r + 1)) (G.layerIdeal (r + 1))
      φ (hφ (r + 1))).toLinearMap pbar.log =
        map (lieQuotientMap (G.layerIdeal (r + 1))).toLinearMap q.log) :
    ∃! p : F.PolynomialOrbit w,
      map (lieQuotientMap (F.layerIdeal (r + 1))).toLinearMap p.log = pbar.log ∧
        map φ.toLinearMap p.log = q.log := by
  have hpbar : ∀ a, coefficients pbar.log a ∈
      (F.layer (Finsupp.weight w a)).map
        (lieQuotientMap (F.layerIdeal (r + 1))).toLinearMap :=
    (F.quotientTop.adapted_iff_coefficients w pbar.log).mp pbar.adapted
  obtain ⟨p, ⟨hp, heq, hproj⟩, huniq⟩ :=
    F.exists_unique_adapted_quotient_fiber_polynomial_lift G φ hφ hinj honto
      w pbar.log q.log hcompat hpbar q.adapted
  refine ⟨polynomialOrbitOfLog p hp, ⟨heq, hproj⟩, ?_⟩
  intro p' hp'
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  exact huniq p'.log ⟨p'.adapted, hp'⟩

end NilpotentLieFiltration

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial
open scoped TensorProduct

variable {σ L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s : ℕ}
    (F : NilpotentLieFiltration L (s + 1)) (G : NilpotentLieFiltration M (s + 1))
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)

theorem exists_unique_real_quotient_fiber_polynomialOrbit_lift
    (hinj : ∀ x ∈ F.layer (s + 1), φ x = 0 → x = 0)
    (hsurj : ∀ j, ∀ y ∈ G.layer j, ∃ x ∈ F.layer j, φ x = y)
    (w : σ → ℕ) (pbar : F.quotientTop.realification.PolynomialOrbit w)
    (q : G.realification.PolynomialOrbit w)
    (hcompat : map
      (realLieHomToRat (realificationLieHom
        (lieQuotientProjection (F.layerIdeal (s + 1)) (G.layerIdeal (s + 1)) φ
          (hφ (s + 1))))).toLinearMap pbar.log =
      map (realLieHomToRat (realificationLieHom
        (lieQuotientMap (G.layerIdeal (s + 1))))).toLinearMap q.log) :
    ∃! p : F.realification.PolynomialOrbit w,
      map (realLieHomToRat (realificationLieHom
        (lieQuotientMap (F.layerIdeal (s + 1))))).toLinearMap p.log = pbar.log ∧
      map (realLieHomToRat (realificationLieHom φ)).toLinearMap p.log = q.log := by
  let e := F.realificationTopQuotientEquiv
  let φR := realLieHomToRat (realificationLieHom φ)
  let hφR := F.realificationLieHom_mem_layer G φ hφ
  let pbar' : F.realification.quotientTop.PolynomialOrbit w :=
    polynomialOrbitOfLog (map e.symm.toLinearEquiv.toLinearMap pbar.log)
      (F.quotientTop.realification.adapted_map F.realification.quotientTop
        e.symm.toLinearEquiv.toLinearMap
        (fun j x hx => (F.realificationTopQuotientEquiv_mem_layer_iff j (e.symm x)).mp
          (by simpa only [e, LieEquiv.apply_symm_apply] using hx)) w pbar.adapted)
  have hcompat' : map
      (lieQuotientProjection (F.realification.layerIdeal (s + 1))
        (G.realification.layerIdeal (s + 1)) φR (hφR (s + 1))).toLinearMap pbar'.log =
      map (lieQuotientMap (G.realification.layerIdeal (s + 1))).toLinearMap q.log := by
    apply coefficients.injective
    ext a
    rw [coefficients_map, coefficients_map]
    apply G.realificationTopQuotientEquiv.injective
    change G.realificationTopQuotientEquiv
      (lieQuotientProjection (F.realification.layerIdeal (s + 1))
        (G.realification.layerIdeal (s + 1))
        (realLieHomToRat (realificationLieHom φ))
        (F.realificationLieHom_mem_layer G φ hφ (s + 1)) (coefficients pbar'.log a)) =
      G.realificationTopQuotientEquiv
        (lieQuotientMap (G.realification.layerIdeal (s + 1)) (coefficients q.log a))
    rw [F.realificationTopQuotientEquiv_projection G φ hφ,
      G.realificationTopQuotientEquiv_mk]
    have he : e (coefficients pbar'.log a) = coefficients pbar.log a := by
      change e (coefficients (map e.symm.toLinearEquiv.toLinearMap pbar.log) a) = _
      rw [coefficients_map]
      exact e.apply_symm_apply _
    change realificationLieHom
      (lieQuotientProjection (F.layerIdeal (s + 1)) (G.layerIdeal (s + 1)) φ (hφ (s + 1)))
      (e (coefficients pbar'.log a)) = _
    rw [he]
    have ha := congrArg (fun P => coefficients P a) hcompat
    simp only [coefficients_map] at ha
    exact ha
  obtain ⟨p, ⟨hpbar, hpq⟩, huniq⟩ :=
    F.realification.exists_unique_quotient_fiber_polynomialOrbit_lift G.realification φR hφR
      (F.realificationLieHom_top_kernel_eq_zero G φ hφ hinj)
      (F.realificationLieHom_layer_surjective G φ hφ hsurj (s + 1)) w pbar' q hcompat'
  have hreal : map (realLieHomToRat (realificationLieHom
      (lieQuotientMap (F.layerIdeal (s + 1))))).toLinearMap p.log = pbar.log := by
    apply coefficients.injective
    ext a
    rw [coefficients_map]
    have ha := congrArg (fun P => e (coefficients P a)) hpbar
    simp only [coefficients_map] at ha
    change realificationLieHom (lieQuotientMap (F.layerIdeal (s + 1)))
      (coefficients p.log a) = _
    refine ha.trans ?_
    change e (coefficients (map e.symm.toLinearEquiv.toLinearMap pbar.log) a) = _
    rw [coefficients_map]
    exact e.apply_symm_apply _
  refine ⟨p, ⟨hreal, hpq⟩, ?_⟩
  intro p' hp'
  apply huniq p'
  refine ⟨?_, hp'.2⟩
  apply coefficients.injective
  ext a
  rw [coefficients_map]
  apply e.injective
  have ha := congrArg (fun P => coefficients P a) hp'.1
  rw [coefficients_map] at ha
  change realificationLieHom (lieQuotientMap (F.layerIdeal (s + 1)))
    (coefficients p'.log a) = e (coefficients pbar'.log a)
  refine ha.trans ?_
  change coefficients pbar.log a =
    e (coefficients (map e.symm.toLinearEquiv.toLinearMap pbar.log) a)
  rw [coefficients_map]
  exact (e.apply_symm_apply _).symm

theorem real_polynomialOrbit_formal_map_eval {t : ℕ}
    (G : NilpotentLieFiltration M t) (φ : L →ₗ⁅ℚ⁆ M)
    (w : σ → ℕ) (p : F.realification.PolynomialOrbit w)
    (q : G.realification.PolynomialOrbit w)
    (hmap : map (realLieHomToRat (realificationLieHom φ)).toLinearMap p.log = q.log)
    (x : σ → ℝ) :
    NilpotentLieBCHGroup.realificationMap
      (hnil := F.lowerCentralSeries_eq_bot) (hM := G.lowerCentralSeries_eq_bot) φ
      (F.realification.polynomialOrbitRealEval w x p) =
        G.realification.polynomialOrbitRealEval w x q := by
  apply NilpotentLieBCHGroup.ext
  change realificationLieHom φ (eval₂ x p.log) = eval₂ x q.log
  rw [← hmap]
  exact (eval₂_map (realificationLieHom φ).toLinearMap x p.log).symm

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial

variable {σ ι κ L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s : ℕ}
    (F : NilpotentLieFiltration L (s + 1)) (G : NilpotentLieFiltration M (s + 1))
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)
    (U : LieSubalgebra ℚ F.AssociatedGraded)
    (e : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
    (b : Basis κ ℚ M) (ν : κ → ℕ)
    (hG : ∀ j, G.layer j = Submodule.span ℚ (b '' {i | j ≤ ν i}))
    (hU : BasisGradedSubmodule (F.associatedGradedBasis e ω hF) ω U.toSubmodule)
    (hsurj : ∀ j, ∀ y ∈ G.layer j, ∃ x ∈ F.layer j, φ x = y)
    (htop : ∀ a ∈ U,
      basisGradeProjection (F.associatedGradedBasis e ω hF) ω (s + 1) a = a →
      F.associatedGradedMap G φ hφ a = 0 → a = 0)

include e ω hF b ν hG hU hsurj htop in

theorem exists_unique_refiltered_quotient_polynomialOrbit_lift
    (w : σ → ℕ) (pbar : (F.gradedRefiltration U).quotientTop.PolynomialOrbit w)
    (q : (G.gradedRefiltration (U.map (F.associatedGradedMap G φ hφ))).PolynomialOrbit w)
    (hcompat : map
      (lieQuotientProjection ((F.gradedRefiltration U).layerIdeal (s + 1))
        ((G.gradedRefiltration (U.map (F.associatedGradedMap G φ hφ))).layerIdeal (s + 1))
        (F.gradedRefiltrationMap G φ hφ U)
        (F.gradedRefiltrationMap_mem_layer G φ hφ U (s + 1))).toLinearMap pbar.log =
      map (lieQuotientMap
        ((G.gradedRefiltration (U.map (F.associatedGradedMap G φ hφ))).layerIdeal
          (s + 1))).toLinearMap q.log) :
    ∃! p : (F.gradedRefiltration U).PolynomialOrbit w,
      map (lieQuotientMap ((F.gradedRefiltration U).layerIdeal (s + 1))).toLinearMap
        p.log = pbar.log ∧
      map (F.gradedRefiltrationMap G φ hφ U).toLinearMap p.log = q.log := by
  exact (F.gradedRefiltration U).exists_unique_quotient_fiber_polynomialOrbit_lift
    (G.gradedRefiltration (U.map (F.associatedGradedMap G φ hφ)))
    (F.gradedRefiltrationMap G φ hφ U)
    (F.gradedRefiltrationMap_mem_layer G φ hφ U)
    (fun x hx hz => Subtype.ext
      (F.gradedRefiltrationLayer_top_kernel_eq_zero G e ω hF φ hφ U htop x hx
        (congrArg Subtype.val hz)))
    (F.gradedRefiltrationMap_layer_surjective G e ω hF b ν hG φ hφ U hU hsurj (s + 1))
    w pbar q hcompat

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial

variable {σ ι κ L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s : ℕ}
    (F : NilpotentLieFiltration L (s + 1)) (G : NilpotentLieFiltration M (s + 1))
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)
    (U : LieSubalgebra ℚ F.AssociatedGraded)
    (e : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
    (b : Basis κ ℚ M) (ν : κ → ℕ)
    (hG : ∀ j, G.layer j = Submodule.span ℚ (b '' {i | j ≤ ν i}))
    (hU : BasisGradedSubmodule (F.associatedGradedBasis e ω hF) ω U.toSubmodule)
    (hsurj : ∀ j, ∀ y ∈ G.layer j, ∃ x ∈ F.layer j, φ x = y)
    (htop : ∀ a ∈ U,
      basisGradeProjection (F.associatedGradedBasis e ω hF) ω (s + 1) a = a →
      F.associatedGradedMap G φ hφ a = 0 → a = 0)

include e ω hF b ν hG hU hsurj htop in

theorem exists_unique_real_refiltered_quotient_polynomialOrbit_lift
    (w : σ → ℕ)
    (pbar : (F.gradedRefiltration U).quotientTop.realification.PolynomialOrbit w)
    (q : (G.gradedRefiltration
      (U.map (F.associatedGradedMap G φ hφ))).realification.PolynomialOrbit w)
    (hcompat : map (realLieHomToRat (realificationLieHom
      (lieQuotientProjection ((F.gradedRefiltration U).layerIdeal (s + 1))
        ((G.gradedRefiltration (U.map (F.associatedGradedMap G φ hφ))).layerIdeal (s + 1))
        (F.gradedRefiltrationMap G φ hφ U)
        (F.gradedRefiltrationMap_mem_layer G φ hφ U (s + 1))))).toLinearMap pbar.log =
      map (realLieHomToRat (realificationLieHom (lieQuotientMap
        ((G.gradedRefiltration (U.map (F.associatedGradedMap G φ hφ))).layerIdeal
          (s + 1))))).toLinearMap q.log) :
    ∃! p : (F.gradedRefiltration U).realification.PolynomialOrbit w,
      map (realLieHomToRat (realificationLieHom
        (lieQuotientMap ((F.gradedRefiltration U).layerIdeal (s + 1))))).toLinearMap
        p.log = pbar.log ∧
      map (realLieHomToRat (realificationLieHom
        (F.gradedRefiltrationMap G φ hφ U))).toLinearMap p.log = q.log := by
  exact (F.gradedRefiltration U).exists_unique_real_quotient_fiber_polynomialOrbit_lift
    (G.gradedRefiltration (U.map (F.associatedGradedMap G φ hφ)))
    (F.gradedRefiltrationMap G φ hφ U)
    (F.gradedRefiltrationMap_mem_layer G φ hφ U)
    (fun x hx hz => Subtype.ext
      (F.gradedRefiltrationLayer_top_kernel_eq_zero G e ω hF φ hφ U htop x hx
        (congrArg Subtype.val hz)))
    (F.gradedRefiltrationMap_layer_surjective G e ω hF b ν hG φ hφ U hU hsurj)
    w pbar q hcompat

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.MarkedKernelProjectionScoreRestoration
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

variable {Ω Λ : Type*} [Fintype Ω] [MeasurableSpace Λ]

private theorem integral_threshold_indicator_lower
    (μ : Measure Λ) [IsProbabilityMeasure μ] {f : Λ → ℝ} {B δ : ℝ}
    (hB : 0 < B) (hδ : 0 < δ) (hf : Measurable f) (hi : Integrable f μ)
    (hcap : ∀ l, f l ≤ B) (havg : δ ≤ ∫ l, f l ∂μ) :
    δ / (2 * B) ≤ ∫ l, {l | δ / 2 ≤ f l}.indicator (fun _ => (1 : ℝ)) l ∂μ := by
  let E : Set Λ := {l | δ / 2 ≤ f l}
  have hE : MeasurableSet E := measurableSet_le measurable_const hf
  have hg : Integrable (E.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const 1).indicator hE
  have hpoint : ∀ l, f l ≤ δ / 2 + B * E.indicator (fun _ => (1 : ℝ)) l := by
    intro l
    by_cases hl : l ∈ E
    · simp only [Set.indicator_of_mem hl]
      linarith [hcap l]
    · have hl' : f l < δ / 2 := lt_of_not_ge hl
      simp only [Set.indicator_of_notMem hl, mul_zero, add_zero]
      exact hl'.le
  have hbound := integral_mono hi ((integrable_const (δ / 2)).add (hg.const_mul B))
    hpoint
  change (∫ l, f l ∂μ) ≤ ∫ l, δ / 2 + B * E.indicator (fun _ => (1 : ℝ)) l ∂μ at hbound
  rw [integral_add (integrable_const (δ / 2)) (hg.const_mul B),
    integral_const_mul] at hbound
  simp only [integral_const, probReal_univ, one_smul] at hbound
  apply (div_le_iff₀ (by positivity : 0 < 2 * B)).2
  dsimp only [E] at hbound
  nlinarith

theorem exists_common_translation_retained_scores
    (outer : FiniteProbabilityWeights Ω) (H : Finset Ω) (hH : 0 < outer.mass H)
    (μ : Measure Λ) [IsProbabilityMeasure μ]
    (f : Ω → Λ → ℝ) {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ)
    (hf : ∀ a ∈ H, Measurable (f a))
    (hi : ∀ a ∈ H, Integrable (f a) μ)
    (hcap : ∀ a ∈ H, ∀ l, f a l ≤ B)
    (havg : ∀ a ∈ H, δ ≤ ∫ l, f a l ∂μ) :
    ∃ l, ∃ H' : Finset Ω, H' ⊆ H ∧ 0 < outer.mass H' ∧
      δ / (2 * B) * outer.mass H ≤ outer.mass H' ∧
      ∀ a ∈ H', δ / 2 ≤ f a l := by
  classical
  let E (a : Ω) : Set Λ := {l | δ / 2 ≤ f a l}
  let g (a : Ω) : Λ → ℝ := (E a).indicator (fun _ => 1)
  have hg : ∀ a ∈ H, Integrable (g a) μ := by
    intro a ha
    exact (integrable_const 1).indicator (measurableSet_le measurable_const (hf a ha))
  let m (l : Λ) : ℝ := ∑ a ∈ H, outer.weight a * g a l
  have hm : Integrable m μ :=
    integrable_finsetSum H (fun a ha => (hg a ha).const_mul (outer.weight a))
  have hmean : δ / (2 * B) * outer.mass H ≤ ∫ l, m l ∂μ := by
    dsimp only [m]
    rw [integral_finsetSum H (fun a ha => (hg a ha).const_mul (outer.weight a))]
    simp only [integral_const_mul, FiniteProbabilityWeights.mass, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a ha
    rw [mul_comm (δ / (2 * B))]
    exact mul_le_mul_of_nonneg_left
      (integral_threshold_indicator_lower μ hB hδ (hf a ha) (hi a ha)
        (hcap a ha) (havg a ha)) (outer.nonneg a)
  obtain ⟨l, hl⟩ := probabilityIntegralThresholdPoint μ hm hmean
  let H' := H.filter (fun a => δ / 2 ≤ f a l)
  have hmass : outer.mass H' = m l := by
    simp only [FiniteProbabilityWeights.mass, H', Finset.sum_filter, m, g, E,
      Set.indicator, Set.mem_ofPred_eq]
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> simp
  refine ⟨l, H', Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · rw [hmass]
    exact (mul_pos (div_pos hδ (by positivity)) hH).trans_le hl
  · rwa [hmass]
  · intro a ha
    exact (Finset.mem_filter.mp ha).2

end Erdos3

end

section

namespace Erdos3.FiniteProbabilityWeights

open MeasureTheory

variable {G Λ : Type*} [Fintype G] (p : FiniteProbabilityWeights G)

noncomputable def finiteScore (weight : G → ℂ) (observable : G → Λ → ℂ) (l : Λ) : ℝ :=
  (p.complexMean (fun x => weight x * observable x l)).re

variable [MeasurableSpace Λ]

theorem finiteScore_measurable (weight : G → ℂ) (observable : G → Λ → ℂ)
    (hobservable : ∀ x, Measurable (observable x)) :
    Measurable (p.finiteScore weight observable) :=
  (p.complexMean_measurable (fun l x => weight x * observable x l)
    (fun x => (hobservable x).const_mul (weight x))).re

theorem finiteScore_integrable (μ : Measure Λ) (weight : G → ℂ) (observable : G → Λ → ℂ)
    (hobservable : ∀ x, Integrable (observable x) μ) :
    Integrable (p.finiteScore weight observable) μ :=
  (p.complexMean_integrable μ (fun l x => weight x * observable x l)
    (fun x => (hobservable x).const_mul (weight x))).re

omit [MeasurableSpace Λ] in

theorem finiteScore_abs_le (weight : G → ℂ) (observable : G → Λ → ℂ)
    {B : ℝ} (hB : 0 ≤ B) (hweight : ∀ x, ‖weight x‖ ≤ B)
    (hobservable : ∀ x l, ‖observable x l‖ ≤ 1) (l : Λ) :
    |p.finiteScore weight observable l| ≤ B := by
  apply (RCLike.abs_re_le_norm (p.complexMean (fun x => weight x * observable x l))).trans
  apply (p.norm_complexMean_le_mean_norm _).trans
  apply (p.mean_mono (fun x => ?_)).trans_eq (p.mean_const B)
  rw [norm_mul]
  simpa only [mul_one] using mul_le_mul (hweight x) (hobservable x l) (norm_nonneg _) hB

omit [MeasurableSpace Λ] in
theorem finiteScore_le (weight : G → ℂ) (observable : G → Λ → ℂ)
    {B : ℝ} (hB : 0 ≤ B) (hweight : ∀ x, ‖weight x‖ ≤ B)
    (hobservable : ∀ x l, ‖observable x l‖ ≤ 1) (l : Λ) :
    p.finiteScore weight observable l ≤ B :=
  (le_abs_self _).trans (p.finiteScore_abs_le weight observable hB hweight hobservable l)

theorem integral_finiteScore (μ : Measure Λ) (weight : G → ℂ) (observable : G → Λ → ℂ)
    (hobservable : ∀ x, Integrable (observable x) μ) :
    (∫ l, p.finiteScore weight observable l ∂μ) =
      (p.complexMean (fun x => weight x * ∫ l, observable x l ∂μ)).re := by
  change (∫ l, RCLike.re (p.complexMean (fun x => weight x * observable x l)) ∂μ) = _
  rw [integral_re (p.complexMean_integrable μ _
    (fun x => (hobservable x).const_mul (weight x)))]
  rw [p.integral_complexMean μ _ (fun x => (hobservable x).const_mul (weight x))]
  simp only [integral_const_mul]
  rfl

theorem finiteScore_probability_data (μ : Measure Λ) [IsProbabilityMeasure μ]
    (weight : G → ℂ) (observable : G → Λ → ℂ)
    {B : ℝ} (hB : 0 ≤ B) (hweight : ∀ x, ‖weight x‖ ≤ B)
    (hmeas : ∀ x, Measurable (observable x))
    (hobservable : ∀ x l, ‖observable x l‖ ≤ 1) :
    Measurable (p.finiteScore weight observable) ∧
      Integrable (p.finiteScore weight observable) μ ∧
      (∀ l, p.finiteScore weight observable l ≤ B) ∧
      (∫ l, p.finiteScore weight observable l ∂μ) =
        (p.complexMean (fun x => weight x * ∫ l, observable x l ∂μ)).re := by
  have hi (x : G) : Integrable (observable x) μ :=
    Integrable.of_bound (hmeas x).aestronglyMeasurable 1
      (Filter.Eventually.of_forall (hobservable x))
  exact ⟨p.finiteScore_measurable weight observable hmeas,
    p.finiteScore_integrable μ weight observable hi,
    p.finiteScore_le weight observable hB hweight hobservable,
    p.integral_finiteScore μ weight observable hi⟩

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open MeasureTheory Module CircleFourier
open scoped TensorProduct

variable {L σ τ Ω G : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [Fintype Ω] [Fintype G]
  {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ} {v : τ → ℕ}

theorem exists_kernelProjection_common_translation
    (T : D.Niltest w) (hT : T.UnitIntervalValued)
    (K : Submodule ℚ L) (hK : K ≤ D.filtration.layer s)
    (outer : FiniteProbabilityWeights Ω) (H : Finset Ω) (hH : 0 < outer.mass H)
    (localLaw : Ω → FiniteProbabilityWeights G)
    (path : Ω → G → D.Space) (weight : Ω → G → ℂ)
    {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ)
    (hweight : ∀ a ∈ H, ∀ x, ‖weight a x‖ ≤ B)
    (hscore : ∀ a ∈ H, δ ≤ ((localLaw a).complexMean
      (fun x => weight a x * (T.kernelProjection K hK).observable (path a x))).re) :
    ∃ z : D.RealGroup, z.coord ∈ K.baseChange ℝ ∧
      (∀ y : ℝ ⊗[ℚ] L, ⁅z.coord, y⁆ = 0) ∧
      ∃ H' : Finset Ω, H' ⊆ H ∧ 0 < outer.mass H' ∧
        δ / (2 * B) * outer.mass H ≤ outer.mass H' ∧
        ∀ a ∈ H', δ / 2 ≤ ((localLaw a).complexMean
          (fun x => weight a x * T.observable (z • path a x))).re := by
  let μ := circleAverageTupleMeasure (List.finRange (finrank ℚ K))
  let obs (a : Ω) (x : G) (t : KernelProjectionParameters K) :=
    T.observable (D.kernelProjectionTranslation K hK t • path a x)
  let score (a : Ω) := (localLaw a).finiteScore (weight a) (obs a)
  have hmeas (a : Ω) (x : G) : Measurable (obs a x) :=
    (T.continuous_kernelProjectionTranslation_observable K hK (path a x)).measurable
  have hi (a : Ω) (x : G) : Integrable (obs a x) μ :=
    T.integrable_kernelProjectionTranslation_observable K hK (path a x)
  have hscoreMeas (a : Ω) : Measurable (score a) :=
    (localLaw a).finiteScore_measurable (weight a) (obs a) (hmeas a)
  have hscoreInt (a : Ω) : Integrable (score a) μ :=
    (localLaw a).finiteScore_integrable μ (weight a) (obs a) (hi a)
  have hcap (a : Ω) (ha : a ∈ H) (t : KernelProjectionParameters K) : score a t ≤ B :=
    (localLaw a).finiteScore_le (weight a) (obs a) hB.le (hweight a ha)
      (fun x t => hT.norm_le_one _) t
  have havg (a : Ω) (ha : a ∈ H) : δ ≤ ∫ t, score a t ∂μ := by
    rw [(localLaw a).integral_finiteScore μ (weight a) (obs a) (hi a)]
    simpa only [obs, μ, ← T.kernelProjection_observable_eq_integral K hK] using hscore a ha
  obtain ⟨t, H', hsub, hpos, hmass, hs⟩ :=
    exists_common_translation_retained_scores outer H hH μ score hB hδ
      (fun a _ => hscoreMeas a) (fun a _ => hscoreInt a) hcap havg
  exact ⟨D.kernelProjectionTranslation K hK t,
    D.kernelProjectionTranslation_mem K hK t,
    D.kernelProjectionTranslation_central K hK t,
    H', hsub, hpos, hmass, hs⟩

theorem exists_kernelProjection_restored_orbit
    (T : D.Niltest w) (hT : T.UnitIntervalValued) {p : ℝ} (hTc : T.ComplexityLE p)
    (K : Submodule ℚ L) (hK : K ≤ D.filtration.layer s)
    (orbit : D.filtration.realification.PolynomialOrbit v)
    (outer : FiniteProbabilityWeights Ω) (H : Finset Ω) (hH : 0 < outer.mass H)
    (localLaw : Ω → FiniteProbabilityWeights G)
    (point : Ω → G → τ → ℤ) (weight : Ω → G → ℂ)
    {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ)
    (hweight : ∀ a ∈ H, ∀ x, ‖weight a x‖ ≤ B)
    (hscore : ∀ a ∈ H, δ ≤ ((localLaw a).complexMean
      (fun x => weight a x * ((T.kernelProjection K hK).withOrbit orbit).eval (point a x))).re) :
    ∃ z : D.RealGroup, z.coord ∈ K.baseChange ℝ ∧
      ∃ H' : Finset Ω, H' ⊆ H ∧ 0 < outer.mass H' ∧
        δ / (2 * B) * outer.mass H ≤ outer.mass H' ∧
        (T.withLeftTranslatedOrbit z orbit).observable = T.observable ∧
        (T.withLeftTranslatedOrbit z orbit).normBound = T.normBound ∧
        (T.withLeftTranslatedOrbit z orbit).lipBound = T.lipBound ∧
        (T.withLeftTranslatedOrbit z orbit).UnitIntervalValued ∧
        (T.withLeftTranslatedOrbit z orbit).ComplexityLE p ∧
        ∀ a ∈ H', δ / 2 ≤ ((localLaw a).complexMean
          (fun x => weight a x * (T.withLeftTranslatedOrbit z orbit).eval (point a x))).re := by
  obtain ⟨z, hz, _, H', hsub, hpos, hmass, hs⟩ :=
    T.exists_kernelProjection_common_translation hT K hK outer H hH localLaw
      (fun a x => QuotientGroup.mk
        (D.filtration.realification.polynomialOrbitEval v (point a x) orbit))
      weight hB hδ hweight hscore
  refine ⟨z, hz, H', hsub, hpos, hmass, rfl, rfl, rfl, hT, hTc, ?_⟩
  intro a ha
  simpa only [withLeftTranslatedOrbit_eval] using hs a ha

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open MeasureTheory Module CircleFourier
open scoped TensorProduct

variable {L σ τ Ω J X : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    [Fintype Ω] [Fintype J]
    {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ} {v : τ → ℕ}

theorem exists_external_kernelProjection_common_translation
    (T : X → D.Niltest w) (hT : ∀ x, (T x).UnitIntervalValued)
    (K : Submodule ℚ L) (hK : K ≤ D.filtration.layer s)
    (outer : FiniteProbabilityWeights Ω) (H : Finset Ω) (hH : 0 < outer.mass H)
    (localLaw : Ω → FiniteProbabilityWeights J)
    (physical : Ω → J → X) (path : Ω → J → D.Space) (weight : Ω → J → ℂ)
    {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ)
    (hweight : ∀ a ∈ H, ∀ j, ‖weight a j‖ ≤ B)
    (hscore : ∀ a ∈ H, δ ≤ ((localLaw a).complexMean
      (fun j => weight a j * ((T (physical a j)).kernelProjection K hK).observable
        (path a j))).re) :
    ∃ z : D.RealGroup, z.coord ∈ K.baseChange ℝ ∧
      (∀ y : ℝ ⊗[ℚ] L, ⁅z.coord, y⁆ = 0) ∧
      ∃ H' : Finset Ω, H' ⊆ H ∧ 0 < outer.mass H' ∧
        δ / (2 * B) * outer.mass H ≤ outer.mass H' ∧
        ∀ a ∈ H', δ / 2 ≤ ((localLaw a).complexMean
          (fun j => weight a j * (T (physical a j)).observable (z • path a j))).re := by
  let μ := circleAverageTupleMeasure (List.finRange (finrank ℚ K))
  let obs (a : Ω) (j : J) (t : KernelProjectionParameters K) :=
    (T (physical a j)).observable (D.kernelProjectionTranslation K hK t • path a j)
  let score (a : Ω) := (localLaw a).finiteScore (weight a) (obs a)
  have hmeas (a : Ω) (j : J) : Measurable (obs a j) :=
    ((T (physical a j)).continuous_kernelProjectionTranslation_observable
      K hK (path a j)).measurable
  have hi (a : Ω) (j : J) : Integrable (obs a j) μ :=
    (T (physical a j)).integrable_kernelProjectionTranslation_observable K hK (path a j)
  have hscoreMeas (a : Ω) : Measurable (score a) :=
    (localLaw a).finiteScore_measurable (weight a) (obs a) (hmeas a)
  have hscoreInt (a : Ω) : Integrable (score a) μ :=
    (localLaw a).finiteScore_integrable μ (weight a) (obs a) (hi a)
  have hcap (a : Ω) (ha : a ∈ H) (t : KernelProjectionParameters K) : score a t ≤ B :=
    (localLaw a).finiteScore_le (weight a) (obs a) hB.le (hweight a ha)
      (fun j _ => (hT (physical a j)).norm_le_one _) t
  have havg (a : Ω) (ha : a ∈ H) : δ ≤ ∫ t, score a t ∂μ := by
    rw [(localLaw a).integral_finiteScore μ (weight a) (obs a) (hi a)]
    simpa only [obs, μ, ← kernelProjection_observable_eq_integral] using hscore a ha
  obtain ⟨t, H', hsub, hpos, hmass, hs⟩ :=
    exists_common_translation_retained_scores outer H hH μ score hB hδ
      (fun a _ => hscoreMeas a) (fun a _ => hscoreInt a) hcap havg
  exact ⟨D.kernelProjectionTranslation K hK t,
    D.kernelProjectionTranslation_mem K hK t,
    D.kernelProjectionTranslation_central K hK t,
    H', hsub, hpos, hmass, hs⟩

theorem exists_external_kernelProjection_restored_orbit
    (T : X → D.Niltest w) (hT : ∀ x, (T x).UnitIntervalValued)
    (K : Submodule ℚ L) (hK : K ≤ D.filtration.layer s)
    (orbit : D.filtration.realification.PolynomialOrbit v)
    (outer : FiniteProbabilityWeights Ω) (H : Finset Ω) (hH : 0 < outer.mass H)
    (localLaw : Ω → FiniteProbabilityWeights J)
    (physical : Ω → J → X) (point : Ω → J → τ → ℤ) (weight : Ω → J → ℂ)
    {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ)
    (hweight : ∀ a ∈ H, ∀ j, ‖weight a j‖ ≤ B)
    (hscore : ∀ a ∈ H, δ ≤ ((localLaw a).complexMean
      (fun j => weight a j * (((T (physical a j)).kernelProjection K hK).withOrbit orbit).eval
        (point a j))).re) :
    ∃ z : D.RealGroup, z.coord ∈ K.baseChange ℝ ∧
      (∀ x, ((T x).withLeftTranslatedOrbit z orbit).observable = (T x).observable ∧
        ((T x).withLeftTranslatedOrbit z orbit).UnitIntervalValued ∧
        ∀ p, ((T x).withLeftTranslatedOrbit z orbit).ComplexityLE p ↔ (T x).ComplexityLE p) ∧
      ∃ H' : Finset Ω, H' ⊆ H ∧ 0 < outer.mass H' ∧
        δ / (2 * B) * outer.mass H ≤ outer.mass H' ∧
        ∀ a ∈ H', δ / 2 ≤ ((localLaw a).complexMean (fun j => weight a j *
          ((T (physical a j)).withLeftTranslatedOrbit z orbit).eval (point a j))).re := by
  obtain ⟨z, hz, _, H', hsub, hpos, hmass, hs⟩ :=
    exists_external_kernelProjection_common_translation T hT K hK outer H hH localLaw
      physical (fun a j => QuotientGroup.mk
        (D.filtration.realification.polynomialOrbitEval v (point a j) orbit))
      weight hB hδ hweight hscore
  refine ⟨z, hz, fun x => ⟨rfl, hT x, fun _ => Iff.rfl⟩,
    H', hsub, hpos, hmass, ?_⟩
  intro a ha
  simpa only [withLeftTranslatedOrbit_eval] using hs a ha

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3.NilpotentLieFiltration
open VectorPolynomial
open scoped TensorProduct

variable {L σ : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s)

@[simp] theorem polynomialOrbitRealEval_constantGroupOrbit
    (w : σ → ℕ) (g : F.realification.Group) (x : σ → ℝ) :
    F.realification.polynomialOrbitRealEval w x
      (F.realification.constantGroupOrbit w g) = g := by
  apply NilpotentLieBCHGroup.ext
  simp only [polynomialOrbitRealEval_coord, constantGroupOrbit, polynomialOrbitOfLog_log,
    eval₂_monomial, Finsupp.prod_zero_index, one_smul]

end Erdos3.NilpotentLieFiltration

namespace Erdos3.RationalFilteredNilmanifold.Niltest
open scoped TensorProduct

variable {L M σ τ Ω X : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d t : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    [Fintype Ω] [Fintype X]
    {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ} {v : τ → ℕ}

theorem exists_kernelProjection_marked_restored_orbit
    (T : D.Niltest w) (hT : T.UnitIntervalValued) {p : ℝ} (hTc : T.ComplexityLE p)
    (G : NilpotentLieFiltration M t) (φ : L →ₗ⁅ℚ⁆ M)
    (K : Submodule ℚ L) (hK : K ≤ D.filtration.layer s)
    (hker : K ≤ LinearMap.ker φ.toLinearMap)
    (orbit : D.filtration.realification.PolynomialOrbit v)
    (outer : FiniteProbabilityWeights Ω) (H : Finset Ω) (hH : 0 < outer.mass H)
    (localLaw : Ω → FiniteProbabilityWeights X)
    (point : Ω → X → τ → ℤ) (weight : Ω → X → ℂ)
    {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ)
    (hweight : ∀ a ∈ H, ∀ x, ‖weight a x‖ ≤ B)
    (hscore : ∀ a ∈ H, δ ≤ ((localLaw a).complexMean
      (fun x => weight a x * ((T.kernelProjection K hK).withOrbit orbit).eval (point a x))).re) :
    ∃ z : D.RealGroup, z.coord ∈ K.baseChange ℝ ∧
      NilpotentLieBCHGroup.realificationMap
        (hnil := D.filtration.lowerCentralSeries_eq_bot) (hM := G.lowerCentralSeries_eq_bot)
        φ z = 1 ∧
      (∀ x : τ → ℝ, NilpotentLieBCHGroup.realificationMap
        (hnil := D.filtration.lowerCentralSeries_eq_bot) (hM := G.lowerCentralSeries_eq_bot) φ
          (D.filtration.realification.polynomialOrbitRealEval v x
            (T.withLeftTranslatedOrbit z orbit).orbit) =
        NilpotentLieBCHGroup.realificationMap
          (hnil := D.filtration.lowerCentralSeries_eq_bot) (hM := G.lowerCentralSeries_eq_bot) φ
            (D.filtration.realification.polynomialOrbitRealEval v x orbit)) ∧
      ∃ H' : Finset Ω, H' ⊆ H ∧ 0 < outer.mass H' ∧
        δ / (2 * B) * outer.mass H ≤ outer.mass H' ∧
        (T.withLeftTranslatedOrbit z orbit).UnitIntervalValued ∧
        (T.withLeftTranslatedOrbit z orbit).ComplexityLE p ∧
        ∀ a ∈ H', δ / 2 ≤ ((localLaw a).complexMean
          (fun x => weight a x * (T.withLeftTranslatedOrbit z orbit).eval (point a x))).re := by
  obtain ⟨z, hz, H', hsub, hpos, hmass, _, _, _, hunit, hcomplex, hs⟩ :=
    T.exists_kernelProjection_restored_orbit hT hTc K hK orbit outer H hH
      localLaw point weight hB hδ hweight hscore
  have hmark : NilpotentLieBCHGroup.realificationMap
      (hnil := D.filtration.lowerCentralSeries_eq_bot) (hM := G.lowerCentralSeries_eq_bot)
      φ z = 1 :=
    (NilpotentLieBCHGroup.coord_mem_realificationKernel_iff φ z).mp
      (Submodule.baseChange_mono ℝ hker hz)
  refine ⟨z, hz, hmark, ?_, H', hsub, hpos, hmass, hunit, hcomplex, hs⟩
  intro x
  change NilpotentLieBCHGroup.realificationMap
    (hnil := D.filtration.lowerCentralSeries_eq_bot) (hM := G.lowerCentralSeries_eq_bot) φ
    (D.filtration.realification.polynomialOrbitRealEval v x
    (D.filtration.realification.constantGroupOrbit v z * orbit)) = _
  rw [map_mul, NilpotentLieFiltration.polynomialOrbitRealEval_constantGroupOrbit,
    map_mul, hmark, one_mul]

end Erdos3.RationalFilteredNilmanifold.Niltest

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativePartitionFreezing
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open VectorPolynomial
open scoped TensorProduct BigOperators NNReal

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d N : ℕ} [NeZero N]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

noncomputable def frozenCyclicOrbitValue (D : RationalFilteredNilmanifold L s d)
    (Φ : D.Space → ℂ) (ε b γ : D.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (y x : ZMod N) : ℂ :=
  Φ (QuotientGroup.mk
    (D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) (fun _ => (y.val : ℤ)) ε *
     D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) (fun _ => (x.val : ℤ)) b *
     D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) (fun _ => (y.val : ℤ)) γ))

theorem exists_partition_orbit_freezing (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {I L : Type*} [Fintype I] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d N M : ℕ} [NeZero N] (D : RationalFilteredNilmanifold L s d)
      {p ρ : ℝ}, 1 ≤ p → D.GeometryComplexityLE p → 0 < ρ →
      ∀ (A : I → ZMod N → ℝ), (∀ j x, 0 ≤ A j x) → (∀ x, ∑ j, A j x = 1) →
      (∀ j x y, x ∉ cyclicWrapExceptional 0 ρ → y ∉ cyclicWrapExceptional 0 ρ →
        0 < A j x → 0 < A j y →
        |(x.val : ℝ) - y.val| ≤ N * ρ ∧ (M : ℤ) ∣ (x.val : ℤ) - y.val) →
      ∀ (Φ : D.Space → ℂ) (K : ℝ≥0), (∀ x, ‖Φ x‖ ≤ 1) →
      (letI := D.metricSpace; LipschitzWith K Φ) → (K : ℝ) ≤ Real.exp p →
      ∀ ε b γ g : D.filtration.realification.PolynomialOrbit (fun _ : Unit => 1),
      ε * b * γ = g →
      CoefficientBound (D.basis.baseChange ℝ) (fun _ : Unit => (N : ℝ))
        (Real.exp ((p + 2) ^ a)) ε.log →
      (∀ x y : Unit → ℤ, (∀ j, (M : ℤ) ∣ x j - y j) →
        (QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) x γ) : D.Space) =
          QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) y γ)) →
      ∃ y : I → ZMod N,
        (∀ j x, ‖D.frozenCyclicOrbitValue Φ ε b γ (y j) x‖ ≤ 1) ∧
        (𝔼 x, ‖Φ (QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval
            (fun _ : Unit => 1) (fun _ => (x.val : ℤ)) g)) -
          ∑ j, (A j x : ℂ) * D.frozenCyclicOrbitValue Φ ε b γ (y j) x‖) ≤
            Real.exp ((p + C) ^ C) * ρ + 12 * ρ + 6 / N := by
  obtain ⟨C, hC, hfreeze⟩ := exists_orbit_factor_freezing s a
  refine ⟨C, hC, ?_⟩
  intro I L _ _ _ _ _ _ _ d N M _ D p ρ hp hD hρ A hA hsum hcells Φ K hΦ hLip hK ε b γ g hprod hε hperiod
  classical
  let E := cyclicWrapExceptional (0 : ZMod N) ρ
  have hchoose (j : I) : ∃ y : ZMod N, ∀ x, x ∉ E → 0 < A j x → y ∉ E ∧ 0 < A j y := by
    by_cases h : ∃ y, y ∉ E ∧ 0 < A j y
    · obtain ⟨y, hy⟩ := h
      exact ⟨y, fun _ _ _ => hy⟩
    · exact ⟨0, fun x hx hAx => False.elim (h ⟨x, hx, hAx⟩)⟩
  choose y hy using hchoose
  refine ⟨y, fun _ _ => hΦ _, ?_⟩
  have hpoint (j : I) (x : ZMod N) (hx : x ∉ E) (hAx : 0 < A j x) :
      ‖Φ (QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval
          (fun _ : Unit => 1) (fun _ => (x.val : ℤ)) g)) -
        D.frozenCyclicOrbitValue Φ ε b γ (y j) x‖ ≤ Real.exp ((p + C) ^ C) * ρ := by
    obtain ⟨hyE, hAy⟩ := hy j x hx hAx
    obtain ⟨hnear, hres⟩ := hcells j x (y j) hx hyE hAx hAy
    apply hfreeze D (fun _ : Unit => 1) (fun _ => Nat.zero_lt_one) p (by linarith) hD
      (by simpa only [Fintype.card_unit, Nat.cast_one] using hp)
      Φ K hΦ hLip hK ε b γ g hprod (fun _ : Unit => (N : ℝ))
      (fun _ => Nat.cast_pos.mpr (NeZero.pos N)) hε
      (fun _ => (x.val : ℤ)) (fun _ => ((y j).val : ℤ)) ρ hρ.le
      (fun _ => ?_) (fun _ => ?_) (fun _ => ?_) (hperiod _ _ (fun _ => hres))
    · simpa only [Int.cast_natCast, abs_of_nonneg (show (0 : ℝ) ≤ x.val from Nat.cast_nonneg _)] using
        (Nat.cast_le.mpr x.val_lt.le : (x.val : ℝ) ≤ N)
    · simpa only [Int.cast_natCast, abs_of_nonneg (show (0 : ℝ) ≤ (y j).val from Nat.cast_nonneg _)] using
        (Nat.cast_le.mpr (y j).val_lt.le : ((y j).val : ℝ) ≤ N)
    · simpa only [Int.cast_natCast] using hnear
  have hm := complex_partition_approximation_mean_error E A
    (fun j x => D.frozenCyclicOrbitValue Φ ε b γ (y j) x)
    (fun x : ZMod N => Φ (QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval
      (fun _ : Unit => 1) (fun _ => (x.val : ℤ)) g)))
    (mul_nonneg (Real.exp_pos _).le hρ.le) hA hsum (fun _ _ => hΦ _) (fun _ => hΦ _) hpoint
  apply hm.trans
  have hE := cyclicWrapExceptional_density_le (0 : ZMod N) hρ.le
  rw [ZMod.card]
  calc
    _ = Real.exp ((p + C) ^ C) * ρ + 2 * ((E.card : ℝ) / N) := by ring
    _ ≤ Real.exp ((p + C) ^ C) * ρ + 2 * (6 * ρ + 3 / N) :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hE (by norm_num : (0 : ℝ) ≤ 2))
    _ = _ := by ring

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeFixedFactoredQuadruples
noncomputable section
namespace OAI

section

namespace Erdos3.NativeCorrelationStructure

open scoped BigOperators TensorProduct

attribute [local instance] NativeVectorCorrelation.lie NativeVectorCorrelation.algebra
  NativeVectorCorrelation.topology NativeVectorCorrelation.topologicalAdd
  NativeVectorCorrelation.continuousSMul NativeVectorCorrelation.hausdorff

variable {s r N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
  (W : NativeCorrelationStructure s r N p f)

noncomputable def selectedMixed (h : W.shifts) (x : ZMod N) : ℂ :=
  W.mixed.evalCyclic N (W.selectedWitness h).coordinate.1 (correlationInput h.val x)

noncomputable def selectedRank (h : W.shifts) (x : ZMod N) : ℂ :=
  W.family.evalCyclic N (W.selectedWitness h).coordinate.2 h.val x

noncomputable def selectedLower (h : W.shifts) (x : ZMod N) : ℂ :=
  (W.selectedWitness h).test.evalCyclic N (fun _ => x)

theorem selectedProduct_eq (h : W.shifts) (x : ZMod N) :
    W.selectedProduct h x = W.selectedMixed h x * W.selectedRank h x * W.selectedLower h x := rfl

theorem selectedProduct_fourPoint_factorization (h₁ h₂ h₃ h₄ : W.shifts) (a x : ZMod N) :
    fourPointProduct (W.selectedProduct h₁) (W.selectedProduct h₂)
      (W.selectedProduct h₃) (W.selectedProduct h₄) a x =
      fourPointProduct (W.selectedMixed h₁) (W.selectedMixed h₂)
        (W.selectedMixed h₃) (W.selectedMixed h₄) a x *
      fourPointProduct (W.selectedRank h₁) (W.selectedRank h₂)
        (W.selectedRank h₃) (W.selectedRank h₄) a x *
      fourPointProduct (W.selectedLower h₁) (W.selectedLower h₂)
        (W.selectedLower h₃) (W.selectedLower h₄) a x := by
  simp only [fourPointProduct, W.selectedProduct_eq, star_mul]
  ring

set_option maxHeartbeats 450000 in
theorem selectedCorrelator_quadruple_factored (a h k : ZMod N)
    (h₁ : h ∈ W.shifts) (h₂ : h - a ∈ W.shifts)
    (h₃ : k ∈ W.shifts) (h₄ : k - a ∈ W.shifts) :
    additiveQuadrupleCorrelation W.selectedCorrelator a h k =
      ‖𝔼 x,
        fourPointProduct (W.selectedMixed ⟨h, h₁⟩) (W.selectedMixed ⟨h - a, h₂⟩)
          (W.selectedMixed ⟨k, h₃⟩) (W.selectedMixed ⟨k - a, h₄⟩) a x *
        fourPointProduct (W.selectedRank ⟨h, h₁⟩) (W.selectedRank ⟨h - a, h₂⟩)
          (W.selectedRank ⟨k, h₃⟩) (W.selectedRank ⟨k - a, h₄⟩) a x *
        fourPointProduct (W.selectedLower ⟨h, h₁⟩) (W.selectedLower ⟨h - a, h₂⟩)
          (W.selectedLower ⟨k, h₃⟩) (W.selectedLower ⟨k - a, h₄⟩) a x‖ := by
  unfold additiveQuadrupleCorrelation
  apply congrArg (fun z : ℂ => ‖z‖)
  apply Finset.expect_congr rfl
  intro x _
  rw [W.selectedCorrelator_of_mem h h₁, W.selectedCorrelator_of_mem (h - a) h₂,
    W.selectedCorrelator_of_mem k h₃, W.selectedCorrelator_of_mem (k - a) h₄]
  exact W.selectedProduct_fourPoint_factorization ⟨h, h₁⟩ ⟨h - a, h₂⟩ ⟨k, h₃⟩ ⟨k - a, h₄⟩ a x

theorem exists_factored_correlation_quadruples (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∃ Q : Finset (ZMod N × ZMod N × ZMod N), Q.Nonempty ∧
      Real.exp (-((p + 3) ^ 3)) * (Fintype.card (ZMod N) : ℝ) ^ 3 ≤ (Q.card : ℝ) ∧
      ∀ t ∈ Q, ∃ (h₁ : t.2.1 ∈ W.shifts) (h₂ : t.2.1 - t.1 ∈ W.shifts)
        (h₃ : t.2.2 ∈ W.shifts) (h₄ : t.2.2 - t.1 ∈ W.shifts),
        Real.exp (-((p + 3) ^ 3)) ≤
          ‖𝔼 x,
            fourPointProduct (W.selectedMixed ⟨t.2.1, h₁⟩) (W.selectedMixed ⟨t.2.1 - t.1, h₂⟩)
              (W.selectedMixed ⟨t.2.2, h₃⟩) (W.selectedMixed ⟨t.2.2 - t.1, h₄⟩) t.1 x *
            fourPointProduct (W.selectedRank ⟨t.2.1, h₁⟩) (W.selectedRank ⟨t.2.1 - t.1, h₂⟩)
              (W.selectedRank ⟨t.2.2, h₃⟩) (W.selectedRank ⟨t.2.2 - t.1, h₄⟩) t.1 x *
            fourPointProduct (W.selectedLower ⟨t.2.1, h₁⟩) (W.selectedLower ⟨t.2.1 - t.1, h₂⟩)
              (W.selectedLower ⟨t.2.2, h₃⟩) (W.selectedLower ⟨t.2.2 - t.1, h₄⟩) t.1 x‖ := by
  obtain ⟨Q, hQ, hdense, hcorr⟩ := W.exists_selected_correlator_quadruples_budget hf
  refine ⟨Q, hQ, hdense, ?_⟩
  intro t ht
  obtain ⟨h₁, h₂, h₃, h₄, hc⟩ := hcorr t ht
  refine ⟨h₁, h₂, h₃, h₄, ?_⟩
  rwa [W.selectedCorrelator_quadruple_factored t.1 t.2.1 t.2.2 h₁ h₂ h₃ h₄] at hc

end Erdos3.NativeCorrelationStructure

end

section

namespace Erdos3.NativeCorrelationStructure

open scoped BigOperators

variable {s r N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
  (W : NativeCorrelationStructure s r N p f)

theorem exists_fixed_factored_correlation_quadruples (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∃ (coordinate : Bool × Bool → Fin W.mixed.outputDim × Fin W.family.outputDim)
      (Q : Finset (ZMod N × ZMod N × ZMod N)), Q.Nonempty ∧
      Real.exp (-((p + 3) ^ 3 + 8 * p)) * (Fintype.card (ZMod N) : ℝ) ^ 3 ≤ (Q.card : ℝ) ∧
      (∀ t ∈ Q, ∀ i : Bool × Bool,
        ∃ hi : additiveQuadrupleShift t.1 t.2.1 t.2.2 i ∈ W.shifts,
          (W.selectedWitness ⟨additiveQuadrupleShift t.1 t.2.1 t.2.2 i, hi⟩).coordinate = coordinate i) ∧
      ∀ t ∈ Q, ∃ (h₁ : t.2.1 ∈ W.shifts) (h₂ : t.2.1 - t.1 ∈ W.shifts)
        (h₃ : t.2.2 ∈ W.shifts) (h₄ : t.2.2 - t.1 ∈ W.shifts),
        Real.exp (-((p + 3) ^ 3)) ≤
          ‖𝔼 x,
            fourPointProduct (W.selectedMixed ⟨t.2.1, h₁⟩) (W.selectedMixed ⟨t.2.1 - t.1, h₂⟩)
              (W.selectedMixed ⟨t.2.2, h₃⟩) (W.selectedMixed ⟨t.2.2 - t.1, h₄⟩) t.1 x *
            fourPointProduct (W.selectedRank ⟨t.2.1, h₁⟩) (W.selectedRank ⟨t.2.1 - t.1, h₂⟩)
              (W.selectedRank ⟨t.2.2, h₃⟩) (W.selectedRank ⟨t.2.2 - t.1, h₄⟩) t.1 x *
            fourPointProduct (W.selectedLower ⟨t.2.1, h₁⟩) (W.selectedLower ⟨t.2.1 - t.1, h₂⟩)
              (W.selectedLower ⟨t.2.2, h₃⟩) (W.selectedLower ⟨t.2.2 - t.1, h₄⟩) t.1 x‖ := by
  obtain ⟨coordinate, Q, hQ, hdense, hfixed, hcorr⟩ := W.exists_fixed_coordinate_quadruples hf
  refine ⟨coordinate, Q, hQ, hdense, hfixed, ?_⟩
  intro t ht
  obtain ⟨h₁, _⟩ := hfixed t ht (false, false)
  obtain ⟨h₂, _⟩ := hfixed t ht (false, true)
  obtain ⟨h₃, _⟩ := hfixed t ht (true, false)
  obtain ⟨h₄, _⟩ := hfixed t ht (true, true)
  have hh₁ : t.2.1 ∈ W.shifts := by simpa [additiveQuadrupleShift] using h₁
  have hh₂ : t.2.1 - t.1 ∈ W.shifts := by simpa [additiveQuadrupleShift] using h₂
  have hh₃ : t.2.2 ∈ W.shifts := by simpa [additiveQuadrupleShift] using h₃
  have hh₄ : t.2.2 - t.1 ∈ W.shifts := by simpa [additiveQuadrupleShift] using h₄
  refine ⟨hh₁, hh₂, hh₃, hh₄, ?_⟩
  have hc := hcorr t ht
  rwa [W.selectedCorrelator_quadruple_factored t.1 t.2.1 t.2.2 hh₁ hh₂ hh₃ hh₄] at hc

end Erdos3.NativeCorrelationStructure

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeMarkedDiagramOrbitLift
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct

variable {L σ : Type*} [LieRing L] [LieAlgebra ℚ L] {s d n : ℕ}
  (D : RationalFilteredNilmanifold L (s + 1) d)
  (Q : RationalFilteredNilmanifold (L ⧸ D.filtration.layerIdeal (s + 1)) s n)
  (hQ : Q.filtration = D.filtration.quotientTop) {w : σ → ℕ}

noncomputable def topQuotientOrbit (g : D.filtration.realification.PolynomialOrbit w) :
    Q.filtration.realification.PolynomialOrbit w :=
  let q := D.filtration.realQuotientPolynomialOrbit
    (D.filtration.layerIdeal (s + 1)) (t := s) le_rfl g
  NilpotentLieFiltration.polynomialOrbitOfLog q.log (by rw [hQ]; exact q.adapted)

theorem topQuotientOrbit_eval (g : D.filtration.realification.PolynomialOrbit w) (x : σ → ℤ) :
    Q.filtration.realification.polynomialOrbitEval w x (D.topQuotientOrbit Q hQ g) =
      realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := Q.filtration.lowerCentralSeries_eq_bot)
        (lieQuotientMap (D.filtration.layerIdeal (s + 1)))
        (D.filtration.realification.polynomialOrbitEval w x g) := by
  exact D.filtration.realQuotientPolynomialOrbit_eval
    (D.filtration.layerIdeal (s + 1)) (t := s) le_rfl g x

theorem topQuotientOrbit_cyclicOrbitPoint
    (g : D.filtration.realification.PolynomialOrbit w) (N : ℕ) [NeZero N] (x : σ → ZMod N) :
    Q.cyclicOrbitPoint (D.topQuotientOrbit Q hQ g) N x =
      (QuotientGroup.mk (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := Q.filtration.lowerCentralSeries_eq_bot)
        (lieQuotientMap (D.filtration.layerIdeal (s + 1)))
        (D.filtration.realification.polynomialOrbitEval w (fun i => ((x i).val : ℤ)) g)) : Q.Space) := by
  exact congrArg (QuotientGroup.mk : Q.RealGroup → Q.Space)
    (D.topQuotientOrbit_eval Q hQ g (fun i => ((x i).val : ℤ)))

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup NilpotentLieFiltration VectorPolynomial
open scoped TensorProduct

variable {L σ : Type*} [LieRing L] [LieAlgebra ℚ L] {s d n : ℕ}
    (D : RationalFilteredNilmanifold L (s + 1) d)
    (Q : RationalFilteredNilmanifold (L ⧸ D.filtration.layerIdeal (s + 1)) s n)
    (hQ : Q.filtration = D.filtration.quotientTop) {w : σ → ℕ}

theorem topQuotientOrbit_surjective :
    Function.Surjective (D.topQuotientOrbit Q hQ (w := w)) := by
  intro q
  let φ := realLieHomToRat
    (realificationLieHom (lieQuotientMap (D.filtration.layerIdeal (s + 1))))
  have hf : ∀ j, ∀ x ∈ D.filtration.realification.layer j,
      φ x ∈ Q.filtration.realification.layer j := by
    intro j x hx
    rw [hQ]
    exact D.filtration.realQuotientStep_mem_layer
      (D.filtration.layerIdeal (s + 1)) (t := s) le_rfl hx
  have hsurj : ∀ j, ∀ y ∈ Q.filtration.realification.layer j,
      ∃ x ∈ D.filtration.realification.layer j, φ x = y := by
    intro j y hy
    rw [hQ] at hy
    change y ∈ ((D.filtration.layer j).map
      (lieQuotientMap (D.filtration.layerIdeal (s + 1))).toLinearMap).baseChange ℝ at hy
    rw [realification_map] at hy
    exact hy
  obtain ⟨p, hp⟩ := D.filtration.realification.filteredPolynomialMap_surjective
    Q.filtration.realification φ hf w hsurj
    ⟨q.log, (Q.filtration.realification.mem_adaptedSubmodule w q.log).mpr q.adapted⟩
  let g : D.filtration.realification.PolynomialOrbit w :=
    polynomialOrbitOfLog p.val
      ((D.filtration.realification.mem_adaptedSubmodule w p.val).mp p.property)
  refine ⟨g, ?_⟩
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  change VectorPolynomial.map φ.toLinearMap p.val = q.log
  exact congrArg Subtype.val hp

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial
open scoped TensorProduct

variable {σ L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s : ℕ}
    (F : NilpotentLieFiltration L (s + 1)) (G : NilpotentLieFiltration M (s + 1))
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)

theorem exists_real_quotient_fiber_polynomialOrbit_lift
    (hsurj : ∀ j, ∀ y ∈ G.layer j, ∃ x ∈ F.layer j, φ x = y)
    (w : σ → ℕ) (pbar : F.quotientTop.realification.PolynomialOrbit w)
    (q : G.realification.PolynomialOrbit w)
    (hcompat : map
      (realLieHomToRat (realificationLieHom
        (lieQuotientProjection (F.layerIdeal (s + 1)) (G.layerIdeal (s + 1)) φ
          (hφ (s + 1))))).toLinearMap pbar.log =
      map (realLieHomToRat (realificationLieHom
        (lieQuotientMap (G.layerIdeal (s + 1))))).toLinearMap q.log) :
    ∃ p : F.realification.PolynomialOrbit w,
      map (realLieHomToRat (realificationLieHom
        (lieQuotientMap (F.layerIdeal (s + 1))))).toLinearMap p.log = pbar.log ∧
      map (realLieHomToRat (realificationLieHom φ)).toLinearMap p.log = q.log := by
  let e := F.realificationTopQuotientEquiv
  let φR := realLieHomToRat (realificationLieHom φ)
  let hφR := F.realificationLieHom_mem_layer G φ hφ
  let pbar' : F.realification.quotientTop.PolynomialOrbit w :=
    polynomialOrbitOfLog (map e.symm.toLinearEquiv.toLinearMap pbar.log)
      (F.quotientTop.realification.adapted_map F.realification.quotientTop
        e.symm.toLinearEquiv.toLinearMap
        (fun j x hx => (F.realificationTopQuotientEquiv_mem_layer_iff j (e.symm x)).mp
          (by simpa only [e, LieEquiv.apply_symm_apply] using hx)) w pbar.adapted)
  have hcompat' : map
      (lieQuotientProjection (F.realification.layerIdeal (s + 1))
        (G.realification.layerIdeal (s + 1)) φR (hφR (s + 1))).toLinearMap pbar'.log =
      map (lieQuotientMap (G.realification.layerIdeal (s + 1))).toLinearMap q.log := by
    apply coefficients.injective
    ext a
    rw [coefficients_map, coefficients_map]
    apply G.realificationTopQuotientEquiv.injective
    change G.realificationTopQuotientEquiv
      (lieQuotientProjection (F.realification.layerIdeal (s + 1))
        (G.realification.layerIdeal (s + 1))
        (realLieHomToRat (realificationLieHom φ))
        (F.realificationLieHom_mem_layer G φ hφ (s + 1)) (coefficients pbar'.log a)) =
      G.realificationTopQuotientEquiv
        (lieQuotientMap (G.realification.layerIdeal (s + 1)) (coefficients q.log a))
    rw [F.realificationTopQuotientEquiv_projection G φ hφ,
      G.realificationTopQuotientEquiv_mk]
    have he : e (coefficients pbar'.log a) = coefficients pbar.log a := by
      change e (coefficients (map e.symm.toLinearEquiv.toLinearMap pbar.log) a) = _
      rw [coefficients_map]
      exact e.apply_symm_apply _
    change realificationLieHom
      (lieQuotientProjection (F.layerIdeal (s + 1)) (G.layerIdeal (s + 1)) φ (hφ (s + 1)))
      (e (coefficients pbar'.log a)) = _
    rw [he]
    have ha := congrArg (fun P => coefficients P a) hcompat
    simp only [coefficients_map] at ha
    exact ha
  obtain ⟨p, hpbar, hpq⟩ :=
    F.realification.exists_quotient_fiber_polynomialOrbit_lift G.realification φR hφR
      (F.realificationLieHom_layer_surjective G φ hφ hsurj (s + 1)) w pbar' q hcompat'
  have hreal : map (realLieHomToRat (realificationLieHom
      (lieQuotientMap (F.layerIdeal (s + 1))))).toLinearMap p.log = pbar.log := by
    apply coefficients.injective
    ext a
    rw [coefficients_map]
    have ha := congrArg (fun P => e (coefficients P a)) hpbar
    simp only [coefficients_map] at ha
    change realificationLieHom (lieQuotientMap (F.layerIdeal (s + 1)))
      (coefficients p.log a) = _
    refine ha.trans ?_
    change e (coefficients (map e.symm.toLinearEquiv.toLinearMap pbar.log) a) = _
    rw [coefficients_map]
    exact e.apply_symm_apply _
  exact ⟨p, hreal, hpq⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.RationalFilteredNilmanifold

open VectorPolynomial NilpotentLieFiltration
open scoped TensorProduct

variable {L M σ : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d n : ℕ}
    (D : RationalFilteredNilmanifold L (s + 1) d)
    (G : NilpotentLieFiltration M (s + 1))
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ G.layer j)
    (Q : RationalFilteredNilmanifold
      (L ⧸ D.filtration.layerIdeal (s + 1)) s n)
    (hQ : Q.filtration = D.filtration.quotientTop) {w : σ → ℕ}

theorem exists_prescribed_marked_topQuotientOrbit_lift
    (hsurj : ∀ j, ∀ y ∈ G.layer j, ∃ x ∈ D.filtration.layer j, φ x = y)
    (q : Q.filtration.realification.PolynomialOrbit w)
    (marked : G.realification.PolynomialOrbit w)
    (hcompat : map
      (realLieHomToRat (realificationLieHom
        (lieQuotientProjection (D.filtration.layerIdeal (s + 1))
          (G.layerIdeal (s + 1)) φ (hφ (s + 1))))).toLinearMap q.log =
      map (realLieHomToRat (realificationLieHom
        (lieQuotientMap (G.layerIdeal (s + 1))))).toLinearMap marked.log) :
    ∃ g : D.filtration.realification.PolynomialOrbit w,
      D.topQuotientOrbit Q hQ g = q ∧
      map (realLieHomToRat (realificationLieHom φ)).toLinearMap g.log = marked.log ∧
      (∀ z : σ → ℝ, NilpotentLieBCHGroup.realificationMap
        (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := Q.filtration.lowerCentralSeries_eq_bot)
        (lieQuotientMap (D.filtration.layerIdeal (s + 1)))
        (D.filtration.realification.polynomialOrbitRealEval w z g) =
          Q.filtration.realification.polynomialOrbitRealEval w z q) ∧
      ∀ z : σ → ℝ, NilpotentLieBCHGroup.realificationMap
        (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := G.lowerCentralSeries_eq_bot) φ
        (D.filtration.realification.polynomialOrbitRealEval w z g) =
          G.realification.polynomialOrbitRealEval w z marked := by
  let q' : D.filtration.quotientTop.realification.PolynomialOrbit w :=
    polynomialOrbitOfLog q.log (by rw [← hQ]; exact q.adapted)
  obtain ⟨g, hquot, hmark⟩ :=
    D.filtration.exists_real_quotient_fiber_polynomialOrbit_lift G φ hφ hsurj w
      q' marked hcompat
  have hq : D.topQuotientOrbit Q hQ g = q := by
    apply Subtype.ext
    apply NilpotentLieBCHGroup.ext
    exact hquot
  refine ⟨g, hq, hmark, ?_, ?_⟩
  · intro z
    apply NilpotentLieBCHGroup.ext
    change realificationLieHom (lieQuotientMap (D.filtration.layerIdeal (s + 1)))
      (eval₂ z g.log) = eval₂ z q.log
    change map (realLieHomToRat (realificationLieHom
      (lieQuotientMap (D.filtration.layerIdeal (s + 1))))).toLinearMap g.log =
      q.log at hquot
    rw [← hquot]
    exact (eval₂_map
      (realificationLieHom (lieQuotientMap (D.filtration.layerIdeal (s + 1)))).toLinearMap
      z g.log).symm
  · intro z
    apply NilpotentLieBCHGroup.ext
    change realificationLieHom φ (eval₂ z g.log) = eval₂ z marked.log
    rw [← hmark]
    exact (eval₂_map (realificationLieHom φ).toLinearMap z g.log).symm

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open VectorPolynomial NilpotentLieFiltration
open scoped TensorProduct

variable {L M σ : Type*} [LieRing L] [LieAlgebra ℚ L]
  [LieRing M] [LieAlgebra ℚ M] {s d e n m : ℕ}
  (D : RationalFilteredNilmanifold L (s + 1) d)
  (E : RationalFilteredNilmanifold M (s + 1) e)
  (φ : L →ₗ⁅ℚ⁆ M)
  (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ E.filtration.layer j)

noncomputable def topQuotientMarkedMap :
    (L ⧸ D.filtration.layerIdeal (s + 1)) →ₗ⁅ℚ⁆
      (M ⧸ E.filtration.layerIdeal (s + 1)) :=
  lieQuotientProjection (D.filtration.layerIdeal (s + 1))
    (E.filtration.layerIdeal (s + 1)) φ (hφ (s + 1))

theorem topQuotientMarkedMap_real_mk (x : ℝ ⊗[ℚ] L) :
    realificationLieHom (D.topQuotientMarkedMap E φ hφ)
      (realificationLieHom (lieQuotientMap (D.filtration.layerIdeal (s + 1))) x) =
    realificationLieHom (lieQuotientMap (E.filtration.layerIdeal (s + 1)))
      (realificationLieHom φ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

variable (Q : RationalFilteredNilmanifold (L ⧸ D.filtration.layerIdeal (s + 1)) s n)
  (hQ : Q.filtration = D.filtration.quotientTop)
  (QF : RationalFilteredNilmanifold (M ⧸ E.filtration.layerIdeal (s + 1)) s m)
  (hQF : QF.filtration = E.filtration.quotientTop) {w : σ → ℕ}

include hQ hQF in
theorem topQuotientMarkedMap_mem_layer (j : ℕ)
    (x : L ⧸ D.filtration.layerIdeal (s + 1)) (hx : x ∈ Q.filtration.layer j) :
    D.topQuotientMarkedMap E φ hφ x ∈ QF.filtration.layer j := by
  rw [hQ] at hx
  rw [hQF]
  obtain ⟨z, hz, rfl⟩ := hx
  exact ⟨φ z, hφ j z hz, rfl⟩

noncomputable def topQuotientMarkedOrbit (q : Q.filtration.realification.PolynomialOrbit w) :
    QF.filtration.realification.PolynomialOrbit w :=
  polynomialOrbitOfLog
    (map (realLieHomToRat (realificationLieHom (D.topQuotientMarkedMap E φ hφ))).toLinearMap q.log)
    (Q.filtration.realification.adapted_map QF.filtration.realification _
      (Q.filtration.realificationLieHom_mem_layer QF.filtration
        (D.topQuotientMarkedMap E φ hφ)
        (D.topQuotientMarkedMap_mem_layer E φ hφ Q hQ QF hQF)) w q.adapted)

@[simp] theorem topQuotientMarkedOrbit_log (q : Q.filtration.realification.PolynomialOrbit w) :
    (D.topQuotientMarkedOrbit E φ hφ Q hQ QF hQF q).log =
      map (realLieHomToRat (realificationLieHom
        (lieQuotientProjection (D.filtration.layerIdeal (s + 1))
          (E.filtration.layerIdeal (s + 1)) φ (hφ (s + 1))))).toLinearMap q.log := rfl

theorem topQuotientMarkedOrbit_eq_iff (q : Q.filtration.realification.PolynomialOrbit w)
    (marked : E.filtration.realification.PolynomialOrbit w) :
    D.topQuotientMarkedOrbit E φ hφ Q hQ QF hQF q = E.topQuotientOrbit QF hQF marked ↔
      map (realLieHomToRat (realificationLieHom
        (lieQuotientProjection (D.filtration.layerIdeal (s + 1))
          (E.filtration.layerIdeal (s + 1)) φ (hφ (s + 1))))).toLinearMap q.log =
      map (realLieHomToRat (realificationLieHom
        (lieQuotientMap (E.filtration.layerIdeal (s + 1))))).toLinearMap marked.log := by
  constructor
  · intro h
    exact congrArg (fun p => p.log) h
  · intro h
    exact Subtype.ext (NilpotentLieBCHGroup.ext h)

theorem topQuotientMarkedOrbit_topQuotientOrbit
    (g : D.filtration.realification.PolynomialOrbit w)
    (marked : E.filtration.realification.PolynomialOrbit w)
    (hmark : map (realLieHomToRat (realificationLieHom φ)).toLinearMap g.log = marked.log) :
    D.topQuotientMarkedOrbit E φ hφ Q hQ QF hQF (D.topQuotientOrbit Q hQ g) =
      E.topQuotientOrbit QF hQF marked := by
  apply (D.topQuotientMarkedOrbit_eq_iff E φ hφ Q hQ QF hQF _ marked).mpr
  change map (realLieHomToRat (realificationLieHom (D.topQuotientMarkedMap E φ hφ))).toLinearMap
    (map (realLieHomToRat (realificationLieHom
      (lieQuotientMap (D.filtration.layerIdeal (s + 1))))).toLinearMap g.log) = _
  rw [← hmark]
  apply coefficients.injective
  ext a
  simp only [coefficients_map]
  exact D.topQuotientMarkedMap_real_mk E φ hφ (coefficients g.log a)

theorem exists_marked_topQuotientOrbit_lift_of_quotient_eq
    (hsurj : ∀ j, ∀ y ∈ E.filtration.layer j, ∃ x ∈ D.filtration.layer j, φ x = y)
    (q : Q.filtration.realification.PolynomialOrbit w)
    (marked : E.filtration.realification.PolynomialOrbit w)
    (heq : D.topQuotientMarkedOrbit E φ hφ Q hQ QF hQF q = E.topQuotientOrbit QF hQF marked) :
    ∃ g : D.filtration.realification.PolynomialOrbit w,
      D.topQuotientOrbit Q hQ g = q ∧
      map (realLieHomToRat (realificationLieHom φ)).toLinearMap g.log = marked.log ∧
      (∀ z : σ → ℝ, NilpotentLieBCHGroup.realificationMap
        (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := Q.filtration.lowerCentralSeries_eq_bot)
        (lieQuotientMap (D.filtration.layerIdeal (s + 1)))
        (D.filtration.realification.polynomialOrbitRealEval w z g) =
          Q.filtration.realification.polynomialOrbitRealEval w z q) ∧
      ∀ z : σ → ℝ, NilpotentLieBCHGroup.realificationMap
        (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := E.filtration.lowerCentralSeries_eq_bot) φ
        (D.filtration.realification.polynomialOrbitRealEval w z g) =
          E.filtration.realification.polynomialOrbitRealEval w z marked :=
  D.exists_prescribed_marked_topQuotientOrbit_lift E.filtration φ hφ Q hQ hsurj q marked
    ((D.topQuotientMarkedOrbit_eq_iff E φ hφ Q hQ QF hQF q marked).mp heq)

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieFiltration VectorPolynomial

variable {L M ι κ σ : Type*} [LieRing L] [LieAlgebra ℚ L]
  [LieRing M] [LieAlgebra ℚ M] {s d f nE nF : ℕ}
  (D : RationalFilteredNilmanifold L (s + 1) d)
  (Fmark : RationalFilteredNilmanifold M (s + 1) f)
  (φ : L →ₗ⁅ℚ⁆ M)
  (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
  (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
  (E : RationalFilteredNilmanifold (D.filtration.gradedRefiltrationSubalgebra W) (s + 1) nE)
  (hE : E.filtration = D.filtration.gradedRefiltration W)
  (EF : RationalFilteredNilmanifold
    (Fmark.filtration.gradedRefiltrationSubalgebra
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))) (s + 1) nF)
  (hEF : EF.filtration = Fmark.filtration.gradedRefiltration
    (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)))

include hE hEF

theorem refilteredMarkedMap_mem_layer (j : ℕ)
    (x : D.filtration.gradedRefiltrationSubalgebra W) (hx : x ∈ E.filtration.layer j) :
    D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W x ∈ EF.filtration.layer j := by
  rw [hE] at hx
  rw [hEF]
  exact D.filtration.gradedRefiltrationMap_mem_layer Fmark.filtration φ hφ W j x hx

theorem refilteredMarkedMap_layer_surjective
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hD : ∀ j, D.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (c : Basis κ ℚ M) (ν : κ → ℕ)
    (hF : ∀ j, Fmark.filtration.layer j = Submodule.span ℚ (c '' {i | j ≤ ν i}))
    (hW : BasisGradedSubmodule (D.filtration.associatedGradedBasis b ω hD) ω W.toSubmodule)
    (hsurj : ∀ j, ∀ y ∈ Fmark.filtration.layer j, ∃ x ∈ D.filtration.layer j, φ x = y)
    (j : ℕ) (y : Fmark.filtration.gradedRefiltrationSubalgebra
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)))
    (hy : y ∈ EF.filtration.layer j) :
    ∃ x ∈ E.filtration.layer j,
      D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W x = y := by
  rw [hEF] at hy
  obtain ⟨x, hx, heq⟩ := D.filtration.gradedRefiltrationMap_layer_surjective
    Fmark.filtration b ω hD c ν hF φ hφ W hW hsurj j y hy
  exact ⟨x, by rwa [hE], heq⟩

theorem exists_refiltered_prescribed_marked_topQuotientOrbit_lift
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hD : ∀ j, D.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (c : Basis κ ℚ M) (ν : κ → ℕ)
    (hF : ∀ j, Fmark.filtration.layer j = Submodule.span ℚ (c '' {i | j ≤ ν i}))
    (hW : BasisGradedSubmodule (D.filtration.associatedGradedBasis b ω hD) ω W.toSubmodule)
    (hsurj : ∀ j, ∀ y ∈ Fmark.filtration.layer j, ∃ x ∈ D.filtration.layer j, φ x = y)
    {nQ : ℕ} (Q : RationalFilteredNilmanifold
      ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ E.filtration.layerIdeal (s + 1)) s nQ)
    (hQ : Q.filtration = E.filtration.quotientTop) {w : σ → ℕ}
    (q : Q.filtration.realification.PolynomialOrbit w)
    (marked : EF.filtration.realification.PolynomialOrbit w)
    (hcompat : map
      (realLieHomToRat (realificationLieHom
        (lieQuotientProjection (E.filtration.layerIdeal (s + 1))
          (EF.filtration.layerIdeal (s + 1))
          (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W)
          (D.refilteredMarkedMap_mem_layer Fmark φ hφ W E hE EF hEF (s + 1))))).toLinearMap
        q.log =
      map (realLieHomToRat (realificationLieHom
        (lieQuotientMap (EF.filtration.layerIdeal (s + 1))))).toLinearMap marked.log) :
    ∃ g : E.filtration.realification.PolynomialOrbit w,
      E.topQuotientOrbit Q hQ g = q ∧
      map (realLieHomToRat (realificationLieHom
        (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W))).toLinearMap g.log =
          marked.log ∧
      (∀ z : σ → ℝ, NilpotentLieBCHGroup.realificationMap
        (hnil := E.filtration.lowerCentralSeries_eq_bot)
        (hM := Q.filtration.lowerCentralSeries_eq_bot)
        (lieQuotientMap (E.filtration.layerIdeal (s + 1)))
        (E.filtration.realification.polynomialOrbitRealEval w z g) =
          Q.filtration.realification.polynomialOrbitRealEval w z q) ∧
      ∀ z : σ → ℝ, NilpotentLieBCHGroup.realificationMap
        (hnil := E.filtration.lowerCentralSeries_eq_bot)
        (hM := EF.filtration.lowerCentralSeries_eq_bot)
        (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W)
        (E.filtration.realification.polynomialOrbitRealEval w z g) =
          EF.filtration.realification.polynomialOrbitRealEval w z marked := by
  exact E.exists_prescribed_marked_topQuotientOrbit_lift EF.filtration
    (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W)
    (D.refilteredMarkedMap_mem_layer Fmark φ hφ W E hE EF hEF) Q hQ
    (D.refilteredMarkedMap_layer_surjective Fmark φ hφ W E hE EF hEF
      b ω hD c ν hF hW hsurj) q marked hcompat

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d e n m : ℕ}
    (D : RationalFilteredNilmanifold L (s + 1) d)
    (E : RationalFilteredNilmanifold M (s + 1) e)
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ E.filtration.layer j)
    (Q : RationalFilteredNilmanifold (L ⧸ D.filtration.layerIdeal (s + 1)) s n)
    (QF : RationalFilteredNilmanifold (M ⧸ E.filtration.layerIdeal (s + 1)) s m)

theorem topQuotientMarkedMap_basis_logHeight {p : ℝ} (hp : 0 ≤ p)
    (hD : D.GeometryComplexityLE p) (hE : E.GeometryComplexityLE p)
    (hQ : Q.GeometryComplexityLE p)
    (hproj : ∀ i j, rationalLogHeight (Q.basis.repr
      (lieQuotientMap (D.filtration.layerIdeal (s + 1)) (D.basis j)) i) ≤ p)
    (hmark : ∀ i j, rationalLogHeight (E.basis.repr (φ (D.basis i)) j) ≤ p)
    (hprojF : ∀ i j, rationalLogHeight (QF.basis.repr
      (lieQuotientMap (E.filtration.layerIdeal (s + 1)) (E.basis j)) i) ≤ p)
    (i : Fin n) (j : Fin m) :
    rationalLogHeight (QF.basis.repr (D.topQuotientMarkedMap E φ hφ (Q.basis i)) j) ≤
      quotientInducedMapHeightBudget p := by
  exact lieQuotientProjection_basis_logHeight
    (D.filtration.layerIdeal (s + 1)) (E.filtration.layerIdeal (s + 1))
    D.basis E.basis Q.basis QF.basis φ (hφ (s + 1)) hp
    (by simpa only [Fintype.card_fin] using hD.1)
    (by simpa only [Fintype.card_fin] using hE.1)
    (by simpa only [Fintype.card_fin] using hQ.1)
    (fun i j => hproj j i) hmark (fun i j => hprojF j i) i j

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
  [LieRing M] [LieAlgebra ℚ M] {s d e n m : ℕ}
  (D : RationalFilteredNilmanifold L (s + 1) d)
  (E : RationalFilteredNilmanifold M (s + 1) e)
  (φ : L →ₗ⁅ℚ⁆ M)
  (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ E.filtration.layer j)
  (Q : RationalFilteredNilmanifold (L ⧸ D.filtration.layerIdeal (s + 1)) s n)
  (hQ : Q.filtration = D.filtration.quotientTop)
  (QF : RationalFilteredNilmanifold (M ⧸ E.filtration.layerIdeal (s + 1)) s m)
  (hQF : QF.filtration = E.filtration.quotientTop)

include hQ hQF in

theorem topQuotientMarkedMap_layer_surjective
    (hsurj : ∀ j, ∀ y ∈ E.filtration.layer j, ∃ x ∈ D.filtration.layer j, φ x = y)
    (j : ℕ) (y : M ⧸ E.filtration.layerIdeal (s + 1)) (hy : y ∈ QF.filtration.layer j) :
    ∃ x ∈ Q.filtration.layer j, D.topQuotientMarkedMap E φ hφ x = y := by
  rw [hQF] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨x, hx, hφx⟩ := hsurj j z hz
  refine ⟨lieQuotientMap (D.filtration.layerIdeal (s + 1)) x, ?_, ?_⟩
  · rw [hQ]
    exact ⟨x, hx, rfl⟩
  · exact congrArg (lieQuotientMap (E.filtration.layerIdeal (s + 1))) hφx

include hQ hQF in

theorem topQuotientMarkedMap_real_layer_surjective
    (hsurj : ∀ j, ∀ y ∈ E.filtration.layer j, ∃ x ∈ D.filtration.layer j, φ x = y)
    (j : ℕ) (y : ℝ ⊗[ℚ] (M ⧸ E.filtration.layerIdeal (s + 1)))
    (hy : y ∈ QF.filtration.realification.layer j) :
    ∃ x ∈ Q.filtration.realification.layer j,
      realificationLieHom (D.topQuotientMarkedMap E φ hφ) x = y := by
  exact Q.filtration.realificationLieHom_layer_surjective QF.filtration
    (D.topQuotientMarkedMap E φ hφ)
    (D.topQuotientMarkedMap_mem_layer E φ hφ Q hQ QF hQF)
    (D.topQuotientMarkedMap_layer_surjective E φ hφ Q hQ QF hQF hsurj) j y hy

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open VectorPolynomial NilpotentLieFiltration NilpotentLieBCHGroup
open scoped TensorProduct NNReal

variable {L M σ : Type*} [LieRing L] [LieAlgebra ℚ L]
  [LieRing M] [LieAlgebra ℚ M] {s d e n m : ℕ}
  (D : RationalFilteredNilmanifold L (s + 1) d)
  (E : RationalFilteredNilmanifold M (s + 1) e)
  (φ : L →ₗ⁅ℚ⁆ M)
  (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ E.filtration.layer j)
  (Q : RationalFilteredNilmanifold (L ⧸ D.filtration.layerIdeal (s + 1)) s n)
  (hQ : Q.filtration = D.filtration.quotientTop)
  (QF : RationalFilteredNilmanifold (M ⧸ E.filtration.layerIdeal (s + 1)) s m)
  (hQF : QF.filtration = E.filtration.quotientTop) {w : σ → ℕ}

noncomputable def markedTopQuotientDiagram (x : D.RealGroup) : Q.Space × E.Space :=
  (QuotientGroup.mk (realificationMap
    (hnil := D.filtration.lowerCentralSeries_eq_bot)
    (hM := Q.filtration.lowerCentralSeries_eq_bot)
    (lieQuotientMap (D.filtration.layerIdeal (s + 1))) x),
   QuotientGroup.mk (realificationMap
    (hnil := D.filtration.lowerCentralSeries_eq_bot)
    (hM := E.filtration.lowerCentralSeries_eq_bot) φ x))

theorem exists_marked_topQuotientOrbit_lift_diagram
    (hsurj : ∀ j, ∀ y ∈ E.filtration.layer j, ∃ x ∈ D.filtration.layer j, φ x = y)
    (q : Q.filtration.realification.PolynomialOrbit w)
    (marked : E.filtration.realification.PolynomialOrbit w)
    (heq : D.topQuotientMarkedOrbit E φ hφ Q hQ QF hQF q = E.topQuotientOrbit QF hQF marked) :
    ∃ g : D.filtration.realification.PolynomialOrbit w,
      D.topQuotientOrbit Q hQ g = q ∧
      map (realLieHomToRat (realificationLieHom φ)).toLinearMap g.log = marked.log ∧
      ∀ z : σ → ℝ,
        D.markedTopQuotientDiagram E φ Q
          (D.filtration.realification.polynomialOrbitRealEval w z g) =
        ((QuotientGroup.mk (Q.filtration.realification.polynomialOrbitRealEval w z q) : Q.Space),
         (QuotientGroup.mk (E.filtration.realification.polynomialOrbitRealEval w z marked) : E.Space)) := by
  obtain ⟨g, hg, hm, hqeval, hmeval⟩ :=
    D.exists_marked_topQuotientOrbit_lift_of_quotient_eq E φ hφ Q hQ QF hQF hsurj q marked heq
  refine ⟨g, hg, hm, ?_⟩
  intro z
  simp only [markedTopQuotientDiagram, hqeval z, hmeval z]

theorem exists_marked_topQuotientOrbit_lift_externalFamily
    [PseudoMetricSpace Q.Space] [PseudoMetricSpace E.Space]
    {A : Type*} (K : ℝ≥0) (observable : A → D.RealGroup → ℂ)
    (hrecovery : ∀ a source, positiveImageSlice (D.markedTopQuotientDiagram E φ Q) K
      (observable a) (D.markedTopQuotientDiagram E φ Q source).2
        (D.markedTopQuotientDiagram E φ Q source).1 = observable a source)
    (hsurj : ∀ j, ∀ y ∈ E.filtration.layer j, ∃ x ∈ D.filtration.layer j, φ x = y)
    (q : Q.filtration.realification.PolynomialOrbit w)
    (marked : E.filtration.realification.PolynomialOrbit w)
    (heq : D.topQuotientMarkedOrbit E φ hφ Q hQ QF hQF q = E.topQuotientOrbit QF hQF marked) :
    ∃ g : D.filtration.realification.PolynomialOrbit w,
      D.topQuotientOrbit Q hQ g = q ∧
      map (realLieHomToRat (realificationLieHom φ)).toLinearMap g.log = marked.log ∧
      ∀ a (z : σ → ℝ),
        positiveImageSlice (D.markedTopQuotientDiagram E φ Q) K (observable a)
          (QuotientGroup.mk (E.filtration.realification.polynomialOrbitRealEval w z marked))
          (QuotientGroup.mk (Q.filtration.realification.polynomialOrbitRealEval w z q)) =
        observable a (D.filtration.realification.polynomialOrbitRealEval w z g) := by
  obtain ⟨g, hg, hm, hdiagram⟩ :=
    D.exists_marked_topQuotientOrbit_lift_diagram E φ hφ Q hQ QF hQF hsurj q marked heq
  refine ⟨g, hg, hm, ?_⟩
  intro a z
  have h := hrecovery a (D.filtration.realification.polynomialOrbitRealEval w z g)
  rw [hdiagram z] at h
  exact h

theorem topQuotientMarkedOrbit_realEval
    (q : Q.filtration.realification.PolynomialOrbit w) (x : σ → ℝ) :
    QF.filtration.realification.polynomialOrbitRealEval w x
      (D.topQuotientMarkedOrbit E φ hφ Q hQ QF hQF q) =
    realificationMap (hnil := Q.filtration.lowerCentralSeries_eq_bot)
      (hM := QF.filtration.lowerCentralSeries_eq_bot) (D.topQuotientMarkedMap E φ hφ)
      (Q.filtration.realification.polynomialOrbitRealEval w x q) := by
  apply NilpotentLieBCHGroup.ext
  change eval₂ x (map (realLieHomToRat
    (realificationLieHom (D.topQuotientMarkedMap E φ hφ))).toLinearMap q.log) = _
  exact eval₂_map (realificationLieHom (D.topQuotientMarkedMap E φ hφ)).toLinearMap x q.log

theorem topQuotientMarkedOrbit_left_mul_of_map_eq_one
    (q : Q.filtration.realification.PolynomialOrbit w) (z : Q.RealGroup)
    (hz : realificationMap (hnil := Q.filtration.lowerCentralSeries_eq_bot)
      (hM := QF.filtration.lowerCentralSeries_eq_bot) (D.topQuotientMarkedMap E φ hφ) z = 1) :
    D.topQuotientMarkedOrbit E φ hφ Q hQ QF hQF
        (Q.filtration.realification.constantGroupOrbit w z * q) =
      D.topQuotientMarkedOrbit E φ hφ Q hQ QF hQF q := by
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  apply sub_eq_zero.mp
  apply eq_zero_of_eval₂_zero (K := ℝ)
  intro x
  rw [map_sub]
  apply sub_eq_zero.mpr
  have he : QF.filtration.realification.polynomialOrbitRealEval w x
      (D.topQuotientMarkedOrbit E φ hφ Q hQ QF hQF
        (Q.filtration.realification.constantGroupOrbit w z * q)) =
      QF.filtration.realification.polynomialOrbitRealEval w x
        (D.topQuotientMarkedOrbit E φ hφ Q hQ QF hQF q) := by
    rw [D.topQuotientMarkedOrbit_realEval E φ hφ Q hQ QF hQF,
      D.topQuotientMarkedOrbit_realEval E φ hφ Q hQ QF hQF,
      map_mul, polynomialOrbitRealEval_constantGroupOrbit, map_mul, hz, one_mul]
  exact congrArg NilpotentLieBCHGroup.coord he

theorem exists_marked_topQuotientOrbit_left_translated_lift_diagram
    (hsurj : ∀ j, ∀ y ∈ E.filtration.layer j, ∃ x ∈ D.filtration.layer j, φ x = y)
    (q : Q.filtration.realification.PolynomialOrbit w)
    (marked : E.filtration.realification.PolynomialOrbit w)
    (heq : D.topQuotientMarkedOrbit E φ hφ Q hQ QF hQF q = E.topQuotientOrbit QF hQF marked)
    (z : Q.RealGroup)
    (hz : realificationMap (hnil := Q.filtration.lowerCentralSeries_eq_bot)
      (hM := QF.filtration.lowerCentralSeries_eq_bot) (D.topQuotientMarkedMap E φ hφ) z = 1) :
    ∃ g : D.filtration.realification.PolynomialOrbit w,
      D.topQuotientOrbit Q hQ g = Q.filtration.realification.constantGroupOrbit w z * q ∧
      map (realLieHomToRat (realificationLieHom φ)).toLinearMap g.log = marked.log ∧
      ∀ x : σ → ℝ,
        D.markedTopQuotientDiagram E φ Q
          (D.filtration.realification.polynomialOrbitRealEval w x g) =
        ((QuotientGroup.mk (z * Q.filtration.realification.polynomialOrbitRealEval w x q) : Q.Space),
         (QuotientGroup.mk (E.filtration.realification.polynomialOrbitRealEval w x marked) : E.Space)) := by
  have heq' := (D.topQuotientMarkedOrbit_left_mul_of_map_eq_one E φ hφ Q hQ QF hQF q z hz).trans heq
  obtain ⟨g, hg, hm, hdiag⟩ := D.exists_marked_topQuotientOrbit_lift_diagram
    E φ hφ Q hQ QF hQF hsurj (Q.filtration.realification.constantGroupOrbit w z * q) marked heq'
  refine ⟨g, hg, hm, ?_⟩
  intro x
  simpa only [map_mul, polynomialOrbitRealEval_constantGroupOrbit] using hdiag x

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RealComparisonCoefficientProjections
noncomputable section
namespace OAI

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)

theorem realComparisonCoefficient_first (p : F.realification.adaptedLieSubalgebra)
    (hp : coefficients p.val 0 = 0) (a : σ →₀ ℕ) :
    realificationLieHom (F.comparisonFirst π) (F.realComparisonCoefficient π p a) =
      coefficients p.val a := by
  by_cases ha : a = 0
  · subst a
    rw [F.realComparisonCoefficient_zero_index, map_zero, hp]
  · rw [realComparisonCoefficient, dite_eq_right ha, F.realComparisonGraphLift_first]

theorem realComparisonCoefficient_second (p : F.realification.adaptedLieSubalgebra)
    (hp : coefficients p.val 0 = 0) (a : σ →₀ ℕ) :
    F.realSquarefreeInclusion π
        (realificationLieHom (F.comparisonSecond π) (F.realComparisonCoefficient π p a)) =
      (factorialBlockMonomial π (fun i => a i)).baseChange ℝ (coefficients p.val a) := by
  by_cases ha : a = 0
  · subst a
    rw [F.realComparisonCoefficient_zero_index, map_zero, map_zero, hp, map_zero]
  · rw [realComparisonCoefficient, dite_eq_right ha, F.realComparisonGraphLift_second]

end Erdos3.MultidegreeLieFiltration

end

end OAI
end

