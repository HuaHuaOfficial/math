import Conjectures.Erdos.ProgressionsPort.G0098
import Conjectures.Erdos.ProgressionsPort.G0099
import Conjectures.Erdos.ProgressionsPort.G0100

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.AllocatedContinuousProxyAveraging
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff NNReal

theorem exists_active_fixed_profile_comparison
    {D G Z α : Type*} [Fintype D] [Fintype G] [Fintype Z] [Fintype α] [DecidableEq α]
    {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)] [∀ d, Nonempty (O d)]
    (h : D → ℕ) (hh : ∀ d, 0 < h d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    {degree : ℕ} (hdegree : ∀ d, h d ≤ degree) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧
      (δ : ℝ) = booleanRegularizationRadius (B := B) (O := O) (α := α) h
        (unitProfilePrincipalSize (B := B)) (fun d => 2 * unitProfilePrincipalSize (B := B) d)
        A T (ε / 2) ∧
      let t := booleanMassPerturbationScale (B := B) (O := O) (α := α)
        (Z ⊕ (Σ d, SamplerCoefficientSlot G B h d)) h
        (unitProfilePrincipalSize (B := B)) (fun d => 2 * unitProfilePrincipalSize (B := B) d)
        A T degree 1 (ε / 2)
      0 < t ∧ t ≤ 1 ∧
      ∀ (P : D → Prop) [DecidablePred P],
      ∀ (extra : G → Option α → Z) (sets : ∀ d : {d // ¬P d}, O d.val → Finset α),
      (∀ d, Function.Injective (sets d)) → (∀ d o, (sets d o).card ≤ h d.val) →
      ∀ block : ∀ d : {d // ¬P d}, O d.val → B d.val,
      (∀ d, Function.Injective (block d)) →
      ∀ z : PartitionedProfileNoiseIndex G Z α B h P → ℝ,
      (∀ j, |z j| ≤ 1) → ∀ s : ℝ, |s| ≤ t →
      ∀ R : D → ℝ, ∀ f : ((Σ d : {d // ¬P d}, O d.val) → ℝ) → ℝ,
      Measurable f → (∀ v, ‖f v‖ ≤ 1) →
      |(∫ v, activeAveragedProfileIdeal (G := G) (B := B) Z h P sets δ v *
          f (fun o => R o.1.val * v o)) -
        ∫ p, f (partitionedAllocatedProfileJet h P extra sets R s
          (profileNoiseWithActive h P z p.1) p.2)
          ∂(unitCoefficientSource (ActiveProfileCoefficientIndex G B h P)).prod
            (jointBooleanSource (fun d : {d // ¬P d} => h d.val))| ≤ ε := by
  classical
  obtain ⟨δ, hδ, hδ1, hδeq, ht, ht1, _⟩ := exists_uniform_regularized_profile_comparison
    (Ω := Unit) (G := G) (Z := Z) (B := B) (O := O) (α := α)
    h hh ψ hψ hrange hzero hone A T hLip hTransition hdegree hε
  refine ⟨δ, hδ, hδ1, hδeq, ht, ht1, ?_⟩
  intro P instP extra sets hsets hcard block hblock z hz s hs R f hf hfb
  obtain ⟨δ', _, _, hδ'eq, _, _, hcomp⟩ := exists_uniform_regularized_profile_comparison
    (Ω := ActiveProfileCoefficientIndex G B h P → ℝ)
    (G := G) (Z := Z) (B := B) (O := O) (α := α)
    h hh ψ hψ hrange hzero hone A T hLip hTransition hdegree hε
  have hsame : δ' = δ := NNReal.coe_injective (hδ'eq.trans hδeq.symm)
  subst δ'
  let ζ := fun r : ActiveProfileCoefficientIndex G B h P → ℝ => profileNoiseWithActive h P z r
  have hζ (j : PartitionedProfileNoiseIndex G Z α B h P) : Measurable (fun r => ζ r j) :=
    profileNoiseWithActive_measurable h P (fun _ => z) id
      (fun _ => measurable_const) (fun i => measurable_pi_apply i) j
  have hζbox : ∀ᵐ r ∂unitCoefficientSource (ActiveProfileCoefficientIndex G B h P),
      ∀ j, |ζ r j| ≤ 1 := by
    filter_upwards [unitCoefficientSource_abs_le (ActiveProfileCoefficientIndex G B h P)] with r hr
    exact profileNoiseWithActive_abs_le h P z r hz hr
  have he := hcomp P extra sets hsets hcard block hblock ζ hζ s hs
    (unitCoefficientSource (ActiveProfileCoefficientIndex G B h P)) inferInstance hζbox R
    (fun p => f p.2) (hf.comp measurable_snd) (fun p => hfb p.2)
  simp only [ζ, partitionedRegularizedIdeal_withActive_eq] at he
  let Φ := fun v : (Σ d : {d // ¬P d}, O d.val) → ℝ => f (fun o => R o.1.val * v o)
  have hΦ : Measurable Φ := hf.comp (Measurable.of_eval (fun o =>
    measurable_const.mul (measurable_pi_apply o)))
  have hm := activeProfileIdeal_measurable (G := G) (B := B) Z h P sets δ
  have hprob := fun r : ActiveProfileCoefficientIndex G B h P → ℝ =>
    partitionedRegularizedIdeal_probability h P sets δ hδ
    (profileNoiseWithActive (Z := Z) (α := α) h P (fun _ => 0) r)
  have hD := densityMixture_joint_integrable
    (unitCoefficientSource (ActiveProfileCoefficientIndex G B h P)) volume
    (activeProfileIdeal Z h P sets δ) hm (Filter.Eventually.of_forall hprob)
  have hi : Integrable
      (fun p : (ActiveProfileCoefficientIndex G B h P → ℝ) × ((Σ d : {d // ¬P d}, O d.val) → ℝ) =>
        activeProfileIdeal Z h P sets δ p.1 p.2 * Φ p.2)
      ((unitCoefficientSource (ActiveProfileCoefficientIndex G B h P)).prod volume) :=
    hD.mul_bdd (hΦ.comp measurable_snd).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun p => hfb (fun o => R o.1.val * p.2 o)))
  have havg :
      (∫ p : (ActiveProfileCoefficientIndex G B h P → ℝ) × ((Σ d : {d // ¬P d}, O d.val) → ℝ),
        activeProfileIdeal Z h P sets δ p.1 p.2 * Φ p.2
        ∂(unitCoefficientSource (ActiveProfileCoefficientIndex G B h P)).prod volume) =
      ∫ v, activeAveragedProfileIdeal (G := G) (B := B) Z h P sets δ v * Φ v := by
    rw [integral_prod _ hi]
    exact (densityMixture_test_integral
      (unitCoefficientSource (ActiveProfileCoefficientIndex G B h P)) volume
      (activeProfileIdeal Z h P sets δ) hD Φ hΦ
      (fun v => hfb (fun o => R o.1.val * v o))).symm
  change |(∫ p : (ActiveProfileCoefficientIndex G B h P → ℝ) × ((Σ d : {d // ¬P d}, O d.val) → ℝ),
      activeProfileIdeal Z h P sets δ p.1 p.2 * Φ p.2
      ∂(unitCoefficientSource (ActiveProfileCoefficientIndex G B h P)).prod volume) -
    ∫ p, f (partitionedAllocatedProfileJet h P extra sets R s
      (profileNoiseWithActive h P z p.1) p.2)
      ∂(unitCoefficientSource (ActiveProfileCoefficientIndex G B h P)).prod
        (jointBooleanSource (fun d : {d // ¬P d} => h d.val))| ≤ ε at he
  rw [havg] at he
  exact he

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0)

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "activeInput" => PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n) (α := α) (fun a => ¬grid a)
local notation "activeCoefficient" => ActiveProfileCoefficientIndex G B (layerSamplerDegree I n) grid
local notation "realOutput" => (Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a)))

include hR hσ in
theorem allocatedContinuousLongJetProxy_test_integral (hσ1 : ∀ j, σ j ≤ 1)
    (f : (realOutput → ℝ) → ℝ) (hf : Measurable f) :
    (∫ v, allocatedContinuousLongJetProxy B U basis S x u rows s hA v * f v) =
      ∫ p : (activeCoefficient → ℝ) × (activeInput → ℝ),
        f (allocatedNormalizedLongJetMap B U basis S x u rows p.2 p.1)
        ∂(unitCoefficientSource activeCoefficient).prod
          (jointBooleanSource (fun a : {a // ¬grid a} => layerSamplerDegree I n a.val)) := by
  have hm := allocatedNormalizedLongJetMap_measurable B U basis S x u rows
  have hd : Measurable (allocatedContinuousLongJetProxy B U basis S x u rows s hA) :=
    (allocatedNormalizedLongJetDensity_measurable B U basis hR hσ S x u rows s hA hσ1).stronglyMeasurable.integral_prod_left'.measurable
  have hp := allocatedContinuousLongJetProxy_probability B U basis hR hσ S x u rows s hA hσ1
  have ht := mappedTest_eq_density
    ((jointBooleanSource (fun a : {a // ¬grid a} => layerSamplerDegree I n a.val)).prod
      (unitCoefficientSource activeCoefficient)) volume
    (fun p => allocatedNormalizedLongJetMap B U basis S x u rows p.1 p.2) hm
    (allocatedContinuousLongJetProxy B U basis S x u rows s hA) hd hp.1
    (allocatedContinuousLongJetProxy_image_law B U basis hR hσ S x u rows s hA hσ1) f hf
  change (∫ p, f (allocatedNormalizedLongJetMap B U basis S x u rows p.1 p.2)
    ∂(jointBooleanSource (fun a : {a // ¬grid a} => layerSamplerDegree I n a.val)).prod
      (unitCoefficientSource activeCoefficient)) = _ at ht
  exact ht.symm.trans (integral_prod_swap
    (fun p : (activeInput → ℝ) × (activeCoefficient → ℝ) =>
      f (allocatedNormalizedLongJetMap B U basis S x u rows p.1 p.2))).symm

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "sides" => allocatedPrincipalSides B U basis S

noncomputable def allocatedFrozenComparisonNoise :
    PartitionedProfileNoiseIndex G (G × Option α) α B (layerSamplerDegree I n) grid → ℝ :=
  Sum.elim
    (Sum.elim (fun ga => ((x ga.1 ga.2 : ℤ) : ℝ) / (S.value : ℝ))
      (principalTupleNormalized (principalAxisLength grid sides) u))
    (fun _ => 0)

omit [DecidableEq α] in
theorem allocatedFrozenComparisonNoise_abs_le
    (j : PartitionedProfileNoiseIndex G (G × Option α) α B (layerSamplerDegree I n) grid) :
    |allocatedFrozenComparisonNoise B U basis S x u j| ≤ 1 := by
  rcases j with (ga | a) | a
  · exact (norm_le_pi_norm (fun i => ((x ga.1 i : ℤ) : ℝ) / (S.value : ℝ)) ga.2).trans
      (integerScalarCubeBox_normalized_norm_le S.positive (x ga.1))
  · have hbound := principalTuple_normalized_norm_le
      (fun a : {a // grid a} => B a.val) (fun a => layerSamplerDegree I n a.val)
      (L := principalAxisLength grid sides)
      (fun j => allocatedPrincipalSides_pos B U basis S ⟨j.1.val, j.2⟩) u
    exact (norm_le_pi_norm (principalTupleNormalized (principalAxisLength grid sides) u) a).trans hbound
  · simp only [allocatedFrozenComparisonNoise, Sum.elim_inr, abs_zero, zero_le_one]

theorem allocatedNormalizedLongJetMap_partitioned
    {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
    (rows : ∀ j, O j → Finset α) {t : ℝ} (hσ : σ = fun _ => t)
    (y : PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n) (α := α) (fun a => ¬grid a) → ℝ)
    (r : ActiveProfileCoefficientIndex G B (layerSamplerDegree I n) grid → ℝ) :
    allocatedNormalizedLongJetMap B U basis S x u rows y r =
      partitionedAllocatedProfileJet (layerSamplerDegree I n) grid (fun g a => (g, a))
        (fun a => rows a.val.1) (fun a => R a.1) t
        (profileNoiseWithActive (layerSamplerDegree I n) grid
          (allocatedFrozenComparisonNoise B U basis S x u) r) y := by
  subst σ
  funext o
  rw [allocatedPartitionedProfileJet_eq]
  change booleanCoefficient (fun s => MvPolynomial.eval _
      (allocatedAxisProfilePolynomial B R (fun _ => t) o.1.val (fun e => r ⟨o.1, e⟩))) _ = _
  simp only [profileNoiseWithActive_active]
  rfl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped ContDiff NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)] [∀ j, Nonempty (O j)]

local notation "hLayer" => layerSamplerDegree I n

theorem exists_allocated_continuous_proxy_comparison
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧
      (δ : ℝ) = booleanRegularizationRadius (B := B) (O := (fun a : LayerSamplerAxis I n => O a.1)) (α := α) hLayer
        (unitProfilePrincipalSize (B := B)) (fun d => 2 * unitProfilePrincipalSize (B := B) d)
        A T (ε / 2) ∧
      let t := booleanMassPerturbationScale (B := B) (O := (fun a : LayerSamplerAxis I n => O a.1)) (α := α)
        ((G × Option α) ⊕ (Σ d, SamplerCoefficientSlot G B hLayer d)) hLayer
        (unitProfilePrincipalSize (B := B)) (fun d => 2 * unitProfilePrincipalSize (B := B) d)
        A T m 1 (ε / 2)
      0 < t ∧ t ≤ 1 ∧
      ∀ {J : Fin m → Type*} [∀ j, Fintype (J j)]
        (U : ∀ j, Submodule ℝ (J j → ℝ))
        (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
        {R : Fin m → ℝ} (_hR : ∀ j, 0 < R j) {σ : ℝ} (_hσ : 0 < σ) (_hσt : σ ≤ t)
        (S : LayerSamplerScale (G := G) B U basis R (fun _ => σ))
        (x : G → IntegerScalarCubeBox α S.value)
        (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
          (allocatedPrincipalSides B U basis S))
        (rows : ∀ j, O j → Finset α)
        (_hrows : ∀ j, Function.Injective (rows j))
        (_hcard : ∀ j o, (rows j o).card ≤ j.val+1)
        (_block : ∀ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a}, O a.val.1 ↪ B a.val)
        (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
        (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0)
        (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a}, O a.val.1) → ℝ) → ℝ),
        Measurable f → (∀ v, ‖f v‖ ≤ 1) →
        |(∫ v, activeAveragedProfileIdeal (G := G) (B := B) (G × Option α) hLayer
            (allocatedGridAxis (I := I) U basis S.value) (fun a => rows a.val.1) δ v *
            f (fun o => R o.1.val.1 * v o)) -
          ∫ v, allocatedContinuousLongJetProxy B U basis S x u rows s hA v * f v| ≤ ε := by
  obtain ⟨δ, hδ, hδ1, hδeq, ht, ht1, hcompare⟩ := exists_active_fixed_profile_comparison
    (G := G) (Z := G × Option α) (B := B) (O := (fun a : LayerSamplerAxis I n => O a.1)) (α := α)
    hLayer (fun _ => Nat.succ_pos _) ψ hψ hrange hzero hone A T hLip hTransition
    (degree := m) (fun a => Nat.succ_le_of_lt a.1.isLt) hε
  refine ⟨δ, hδ, hδ1, hδeq, ht, ht1, ?_⟩
  intro J _ U basis R hR σ hσ hσt S x u rows hrows hcard block s hA f hf hfb
  let P := allocatedGridAxis (I := I) U basis S.value
  have hσ1 : ∀ _j : Fin m, σ ≤ 1 := fun _ => hσt.trans ht1
  have hσabs := (abs_of_pos hσ).le.trans hσt
  have he := hcompare P (fun g a => (g, a)) (fun a => rows a.val.1)
    (fun a => hrows a.val.1) (fun a => hcard a.val.1)
    (fun a => (block a : O a.val.1 → B a.val)) (fun a => (block a).injective)
    (allocatedFrozenComparisonNoise B U basis S x u)
    (allocatedFrozenComparisonNoise_abs_le B U basis S x u) σ hσabs (fun a => R a.1) f hf hfb
  have hmap := allocatedNormalizedLongJetMap_partitioned B U basis S x u rows (t := σ) rfl
  dsimp only [P] at he
  simp_rw [← hmap] at he
  rw [← allocatedContinuousLongJetProxy_test_integral B U basis hR (fun _ => hσ)
    S x u rows s hA hσ1 f hf] at he
  exact he

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped ContDiff NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)] [∀ j, Nonempty (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (hrows : ∀ j, Function.Injective (rows j)) (hcard : ∀ j o, (rows j o).card ≤ j.val + 1)

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "activeInput" => PrincipalAxisParameter (B := B) (h := degree) (α := α) (fun a => ¬grid a)
local notation "activeCoefficient" => ActiveProfileCoefficientIndex G B degree grid
local notation "realOutput" => (Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a)))
local notation "sets" => (fun a : {a // ¬grid a} => rows (Sigma.fst (Subtype.val a)))

include hR hσ hrows hcard in
theorem exists_allocated_tail_test_comparison
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧
      (δ : ℝ) = booleanRegularizationRadius (B := B) (O := fun a => O a.1) (α := α) degree
        (unitProfilePrincipalSize (B := B)) (fun a => 2 * unitProfilePrincipalSize (B := B) a)
        A T (ε / 2) ∧
      let t := booleanMassPerturbationScale (B := B) (O := fun a => O a.1) (α := α)
        ((G × Option α) ⊕ (Σ a, SamplerCoefficientSlot G B degree a)) degree
        (unitProfilePrincipalSize (B := B)) (fun a => 2 * unitProfilePrincipalSize (B := B) a)
        A T m 1 (ε / 2)
      0 < t ∧ t ≤ 1 ∧ ((∀ j, σ j ≤ t) →
      ∀ block : ∀ a : {a // ¬grid a}, O a.val.1 → B a.val,
      (∀ a, Function.Injective (block a)) →
      ∀ (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
        (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0),
      ∀ f : (realOutput → ℝ) → ℝ, Measurable f → (∀ v, ‖f v‖ ≤ 1) →
      |(∫ v, activeAveragedProfileIdeal (G := G) (B := B) (G × Option α) degree grid sets δ v *
          f (fun o => R o.1.val.1 * v o)) -
        ∫ v, allocatedContinuousLongJetProxy B U basis S x u rows s hA v * f v| ≤ ε) := by
  have hh (a : LayerSamplerAxis I n) : 0 < degree a := Nat.zero_lt_succ _
  have hdeg (a : LayerSamplerAxis I n) : degree a ≤ m := Nat.succ_le_of_lt a.1.isLt
  obtain ⟨δ, hδ, hδ1, hδeq, ht, ht1, hcomp⟩ := exists_active_tail_profile_comparison
    (W := Unit) (G := G) (Z := G × Option α) (B := B) (O := fun a => O a.1) (α := α)
    degree hh ψ hψ hrange hzero hone A T hLip hTransition hdeg hε
  refine ⟨δ, hδ, hδ1, hδeq, ht, ht1, ?_⟩
  intro hsmall block hblock s hA f hf hfb
  let t := booleanMassPerturbationScale (B := B) (O := fun a => O a.1) (α := α)
    ((G × Option α) ⊕ (Σ a, SamplerCoefficientSlot G B degree a)) degree
    (unitProfilePrincipalSize (B := B)) (fun a => 2 * unitProfilePrincipalSize (B := B) a)
    A T m 1 (ε / 2)
  let τ : LayerSamplerAxis I n → ℝ := fun a => σ a.1 / t
  have hτ (a : LayerSamplerAxis I n) : |τ a| ≤ 1 := by
    dsimp only [τ]
    rw [abs_div, abs_of_pos (hσ a.1), abs_of_pos ht]
    exact (div_le_one ht).mpr (hsmall a.1)
  let z := fun _ : Unit => allocatedProfileFrozenNoise B U basis S x u
  have hbox : ∀ᵐ a ∂Measure.dirac (), ∀ j, |z a j| ≤ 1 :=
    Filter.Eventually.of_forall (fun _ => allocatedProfileFrozenNoise_abs_le B U basis S x u)
  have herr := hcomp grid (fun g a => (g, a)) sets (fun a => hrows a.val.1)
    (fun a => hcard a.val.1) block hblock τ hτ z (fun _ => measurable_const)
    t (by rw [abs_of_pos ht]) (Measure.dirac ()) inferInstance hbox (fun a => R a.1)
    (fun p => f p.2) (hf.comp measurable_snd) (fun p => hfb p.2)
  have heq (p : (Unit × (activeCoefficient → ℝ)) × (activeInput → ℝ)) :
      (activeTailProfileSample degree grid (fun g a => (g, a)) sets (fun a => R a.1) t τ z p).2 =
        allocatedNormalizedLongJetMap B U basis S x u rows p.2 p.1.2 :=
    allocatedTailProfileJet_eq B U basis S x u rows ht.ne' p.1.2 p.2
  simp only [heq] at herr
  have hD := activeAveragedProfileIdeal_measurable (G := G) (B := B) (G × Option α) degree grid sets δ
  have hscale : Measurable (fun v : realOutput → ℝ => fun o => R o.1.val.1 * v o) :=
    Measurable.of_eval (fun o => measurable_const.mul (measurable_pi_apply o))
  have hfirst := integral_dirac_first volume ()
    (fun p : Unit × (realOutput → ℝ) =>
      activeAveragedProfileIdeal (G := G) (B := B) (G × Option α) degree grid sets δ p.2 *
        f (fun o => R o.1.val.1 * p.2 o))
    ((hD.comp measurable_snd).mul (hf.comp (hscale.comp measurable_snd)))
  have hmap : Measurable (fun p : (Unit × (activeCoefficient → ℝ)) × (activeInput → ℝ) =>
      allocatedNormalizedLongJetMap B U basis S x u rows p.2 p.1.2) :=
    (allocatedNormalizedLongJetMap_measurable B U basis S x u rows).comp
      (f := fun p : (Unit × (activeCoefficient → ℝ)) × (activeInput → ℝ) => (p.2, p.1.2))
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hsecond := integral_dirac_first_nested (unitCoefficientSource activeCoefficient)
    (jointBooleanSource (fun a : {a // ¬grid a} => degree a.val)) ()
    (fun p : (Unit × (activeCoefficient → ℝ)) × (activeInput → ℝ) =>
      f (allocatedNormalizedLongJetMap B U basis S x u rows p.2 p.1.2)) (hf.comp hmap)
  rw [hfirst, hsecond] at herr
  have hσ1 : ∀ j, σ j ≤ 1 := fun j => (hsmall j).trans ht1
  rw [← allocatedContinuousLongJetProxy_test_integral B U basis hR hσ S x u rows s hA hσ1 f hf] at herr
  exact herr

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped ContDiff NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)] [∀ j, Nonempty (O j)]

local notation "hLayer" => layerSamplerDegree I n

theorem exists_allocated_continuous_proxy_averaging
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧
      (δ : ℝ) = booleanRegularizationRadius (B := B) (O := (fun a : LayerSamplerAxis I n => O a.1)) (α := α) hLayer
        (unitProfilePrincipalSize (B := B)) (fun d => 2 * unitProfilePrincipalSize (B := B) d)
        A T (ε / 2) ∧
      let t := booleanMassPerturbationScale (B := B) (O := (fun a : LayerSamplerAxis I n => O a.1)) (α := α)
        ((G × Option α) ⊕ (Σ d, SamplerCoefficientSlot G B hLayer d)) hLayer
        (unitProfilePrincipalSize (B := B)) (fun d => 2 * unitProfilePrincipalSize (B := B) d)
        A T m 1 (ε / 2)
      0 < t ∧ t ≤ 1 ∧
      ∀ {J : Fin m → Type*} [∀ j, Fintype (J j)]
        (U : ∀ j, Submodule ℝ (J j → ℝ))
        (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
        {R : Fin m → ℝ} (_hR : ∀ j, 0 < R j) {σ : ℝ} (_hσ : 0 < σ) (_hσt : σ ≤ t)
        (S : LayerSamplerScale (G := G) B U basis R (fun _ => σ))
        (x : G → IntegerScalarCubeBox α S.value)
        (rows : ∀ j, O j → Finset α)
        (_hrows : ∀ j, Function.Injective (rows j))
        (_hcard : ∀ j o, (rows j o).card ≤ j.val+1)
        (_block : ∀ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a}, O a.val.1 ↪ B a.val)
        (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
        (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0)
        {Ω : Type*} [Fintype Ω] (weights : FiniteProbabilityWeights Ω)
        (u : Ω → PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
          (allocatedPrincipalSides B U basis S))
        (f : Ω → ((Σ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a}, O a.val.1) → ℝ) → ℝ),
        (∀ a, Measurable (f a)) → (∀ a v, ‖f a v‖ ≤ 1) →
        |weights.mean (fun a => ∫ v,
            activeAveragedProfileIdeal (G := G) (B := B) (G × Option α) hLayer
              (allocatedGridAxis (I := I) U basis S.value) (fun a => rows a.val.1) δ v *
              f a (fun o => R o.1.val.1 * v o)) -
          weights.mean (fun a => ∫ v,
            allocatedContinuousLongJetProxy B U basis S x (u a) rows s hA v * f a v)| ≤ ε := by
  obtain ⟨δ, hδ, hδ1, hδeq, ht, ht1, hpoint⟩ :=
    exists_allocated_continuous_proxy_comparison (G := G) (α := α) (O := O)
      B ψ hψ hrange hzero hone A T hLip hTransition hε
  refine ⟨δ, hδ, hδ1, hδeq, ht, ht1, ?_⟩
  intro J _ U basis R hR σ hσ hσt S x rows hrows hcard block s hA Ω _ weights u f hf hfb
  rw [← weights.mean_sub]
  exact (weights.abs_mean_le_mean_abs _).trans
    ((weights.mean_mono (fun a =>
      hpoint U basis hR hσ hσt S x (u a) rows hrows hcard block s hA (f a) (hf a) (hfb a))).trans_eq
      (weights.mean_const ε))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedProxyL1Averaging
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped ContDiff NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)] [∀ j, Nonempty (O j)]

local notation "hLayer" => layerSamplerDegree I n

theorem exists_allocated_proxy_l1_comparison
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧
      (δ : ℝ) = booleanRegularizationRadius (B := B)
        (O := fun a : LayerSamplerAxis I n => O a.1) (α := α) hLayer
        (unitProfilePrincipalSize (B := B)) (fun d => 2 * unitProfilePrincipalSize (B := B) d)
        A T (ε / 2) ∧
      let t := booleanMassPerturbationScale (B := B)
        (O := fun a : LayerSamplerAxis I n => O a.1) (α := α)
        ((G × Option α) ⊕ (Σ d, SamplerCoefficientSlot G B hLayer d)) hLayer
        (unitProfilePrincipalSize (B := B)) (fun d => 2 * unitProfilePrincipalSize (B := B) d)
        A T m 1 (ε / 2)
      0 < t ∧ t ≤ 1 ∧
      ∀ {J : Fin m → Type*} [∀ j, Fintype (J j)]
        (U : ∀ j, Submodule ℝ (J j → ℝ))
        (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
        {R : Fin m → ℝ} (hR : ∀ j, 0 < R j)
        {σ : Fin m → ℝ} (_hσ : ∀ j, 0 < σ j) (_hσt : ∀ j, σ j ≤ t)
        (S : LayerSamplerScale (G := G) B U basis R σ)
        (x : G → IntegerScalarCubeBox α S.value)
        (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
          (allocatedPrincipalSides B U basis S))
        (rows : ∀ j, O j → Finset α)
        (_hrows : ∀ j, Function.Injective (rows j))
        (_hcard : ∀ j o, (rows j o).card ≤ j.val + 1)
        (_block : ∀ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a}, O a.val.1 ↪ B a.val)
        (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
        (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0),
      let ideal := physicalActiveProfileIdeal (G := G) (B := B) (G × Option α) hLayer
        (allocatedGridAxis (I := I) U basis S.value) (fun a => rows a.val.1)
        (fun a => R a.1) (fun a => hR a.1) δ
      let proxy := allocatedContinuousLongJetProxy B U basis S x u rows s hA
      (∫ v, |ideal v - proxy v|) ≤ ε ∧
      ∀ f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a}, O a.val.1) → ℝ) → ℂ,
        Measurable f → (∀ v, ‖f v‖ ≤ 1) →
        ‖(∫ v, (ideal v : ℂ) * f v) - ∫ v, (proxy v : ℂ) * f v‖ ≤ ε := by
  obtain ⟨δ, hδ, hδ1, hδeq, ht, ht1, _⟩ := exists_active_fixed_profile_comparison
    (G := G) (Z := G × Option α) (B := B)
    (O := fun a : LayerSamplerAxis I n => O a.1) (α := α)
    hLayer (fun _ => Nat.succ_pos _) ψ hψ hrange hzero hone A T hLip hTransition
    (degree := m) (fun a => Nat.succ_le_of_lt a.1.isLt) hε
  refine ⟨δ, hδ, hδ1, hδeq, ht, ht1, ?_⟩
  intro J _ U basis R hR σ hσ hσt S x u rows hrows hcard block s hA
  obtain ⟨δ', _, _, hδ'eq, _, _, hcomp⟩ := exists_allocated_tail_test_comparison
    B U basis hR hσ S x u rows hrows hcard
    ψ hψ hrange hzero hone A T hLip hTransition hε
  have hsame : δ' = δ := NNReal.coe_injective (hδ'eq.trans hδeq.symm)
  subst δ'
  have hσ1 : ∀ j, σ j ≤ 1 := fun j => (hσt j).trans ht1
  have hpi := physicalActiveProfileIdeal_probability (G := G) (B := B) (G × Option α)
    hLayer (allocatedGridAxis (I := I) U basis S.value) (fun a => rows a.val.1)
    (fun a => R a.1) (fun a => hR a.1) δ hδ
  have hpm := physicalActiveProfileIdeal_measurable (G := G) (B := B) (G × Option α)
    hLayer (allocatedGridAxis (I := I) U basis S.value) (fun a => rows a.val.1)
    (fun a => R a.1) (fun a => hR a.1) δ
  have hqi := allocatedContinuousLongJetProxy_probability B U basis hR hσ S x u rows s hA hσ1
  have hqm : Measurable (allocatedContinuousLongJetProxy B U basis S x u rows s hA) :=
    (allocatedNormalizedLongJetDensity_measurable
    B U basis hR hσ S x u rows s hA hσ1).stronglyMeasurable.integral_prod_left'.measurable
  dsimp only
  have hL1 := density_l1_le_of_bounded_tests volume _ _ hpm hqm hpi.2.1 hqi.2.1
    (ε := ε) (fun f hf hb => by
      rw [physicalActiveProfileIdeal_test_integral]
      exact hcomp hσt (fun a => (block a : O a.val.1 → B a.val))
        (fun a => (block a).injective) s hA f hf hb)
  refine ⟨hL1, ?_⟩
  intro f hf hb
  exact (density_bounded_complex_test_error volume _ _ hpi.2.1 hqi.2.1 f hf hb).trans
    (by simpa only [one_mul] using hL1)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped ContDiff NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)] [∀ j, Nonempty (O j)]

local notation "hLayer" => layerSamplerDegree I n

theorem exists_allocated_proxy_l1_averaging
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧
      (δ : ℝ) = booleanRegularizationRadius (B := B)
        (O := fun a : LayerSamplerAxis I n => O a.1) (α := α) hLayer
        (unitProfilePrincipalSize (B := B)) (fun d => 2 * unitProfilePrincipalSize (B := B) d)
        A T (ε / 2) ∧
      let t := booleanMassPerturbationScale (B := B)
        (O := fun a : LayerSamplerAxis I n => O a.1) (α := α)
        ((G × Option α) ⊕ (Σ d, SamplerCoefficientSlot G B hLayer d)) hLayer
        (unitProfilePrincipalSize (B := B)) (fun d => 2 * unitProfilePrincipalSize (B := B) d)
        A T m 1 (ε / 2)
      0 < t ∧ t ≤ 1 ∧
      ∀ {J : Fin m → Type*} [∀ j, Fintype (J j)]
        (U : ∀ j, Submodule ℝ (J j → ℝ))
        (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
        {R : Fin m → ℝ} (hR : ∀ j, 0 < R j)
        {σ : Fin m → ℝ} (_hσ : ∀ j, 0 < σ j) (_hσt : ∀ j, σ j ≤ t)
        (S : LayerSamplerScale (G := G) B U basis R σ)
        (x : G → IntegerScalarCubeBox α S.value)
        (rows : ∀ j, O j → Finset α)
        (_hrows : ∀ j, Function.Injective (rows j))
        (_hcard : ∀ j o, (rows j o).card ≤ j.val + 1)
        (_block : ∀ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a}, O a.val.1 ↪ B a.val)
        (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
        (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0)
        {Ω : Type*} [Fintype Ω] (weights : FiniteProbabilityWeights Ω)
        (u : Ω → PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
          (allocatedPrincipalSides B U basis S)),
      let ideal := physicalActiveProfileIdeal (G := G) (B := B) (G × Option α) hLayer
        (allocatedGridAxis (I := I) U basis S.value) (fun a => rows a.val.1)
        (fun a => R a.1) (fun a => hR a.1) δ
      let proxy := fun a => allocatedContinuousLongJetProxy B U basis S x (u a) rows s hA
      weights.mean (fun a => ∫ v, |ideal v - proxy a v|) ≤ ε ∧
      ∀ f : Ω → ((Σ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a}, O a.val.1) → ℝ) → ℂ,
        (∀ a, Measurable (f a)) → (∀ a v, ‖f a v‖ ≤ 1) →
        ‖weights.complexMean (fun a => ∫ v, (ideal v : ℂ) * f a v) -
          weights.complexMean (fun a => ∫ v, (proxy a v : ℂ) * f a v)‖ ≤ ε := by
  obtain ⟨δ, hδ, hδ1, hδeq, ht, ht1, hpoint⟩ := exists_allocated_proxy_l1_comparison
    (G := G) (α := α) (O := O) B ψ hψ hrange hzero hone A T hLip hTransition hε
  refine ⟨δ, hδ, hδ1, hδeq, ht, ht1, ?_⟩
  intro J _ U basis R hR σ hσ hσt S x rows hrows hcard block s hA Ω _ weights u
  dsimp only
  have hp := fun a => hpoint U basis hR hσ hσt S x (u a) rows hrows hcard block s hA
  refine ⟨(weights.mean_mono (fun a => (hp a).1)).trans_eq (weights.mean_const ε), ?_⟩
  intro f hf hb
  exact (weights.norm_complexMean_sub_le _ _ (fun _ => ε)
    (fun a _ => (hp a).2 (f a) (hf a) (hb a))).trans_eq (weights.mean_const ε)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedLongGridIntegral
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "output" => (Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a)))
local notation "integerOutput" => {q : output // allocatedLongIntegerCoordinate B U basis S q}
local notation "select" => allocatedLongIntegerSelect B U basis S (O := O)
local notation "realOutput" => UnselectedColumn select
local notation "scalar" => fun q : output => CoefficientJetScalar (Subtype.val (Sigma.fst q))

noncomputable def allocatedLongScalarEquiv :
    AllocatedLongJetRows B U basis S O ≃ᵐ (∀ q : output, scalar q) :=
  (MeasurableEquiv.piCongrRight (fun a : {a // ¬grid a} =>
    coefficientJetScalarEquiv O a.val)).trans
    (MeasurableEquiv.piCurry (fun (a : {a // ¬grid a}) (_ : O a.val.1) =>
      CoefficientJetScalar a.val)).symm

noncomputable def allocatedLongRealScalarEquiv (q : realOutput) : ℝ ≃ᵐ scalar q.val := by
  rcases q with ⟨⟨⟨⟨j, i | i⟩, ha⟩, o⟩, hq⟩
  · exact MeasurableEquiv.refl _
  · exact False.elim (hq ⟨allocatedLongIntegerIndex B U basis S j i ha o, rfl⟩)

noncomputable def allocatedLongIntegerScalarEquiv (q : integerOutput) : ℤ ≃ᵐ scalar (select q) := by
  rcases q with ⟨⟨⟨⟨j, i | i⟩, ha⟩, o⟩, hq⟩
  · exact False.elim hq
  · exact MeasurableEquiv.refl _

noncomputable def allocatedLongGridEquiv :
    ((realOutput → ℝ) × (integerOutput → ℤ)) ≃ᵐ AllocatedLongJetRows B U basis S O :=
  ((MeasurableEquiv.piCongrRight (allocatedLongRealScalarEquiv B U basis S)).prodCongr
    (MeasurableEquiv.piCongrRight (allocatedLongIntegerScalarEquiv B U basis S))).trans
    ((selectedDependentEquiv select scalar).trans
      (allocatedLongScalarEquiv B U basis S).symm)

theorem allocatedLongGridEquiv_apply (v : realOutput → ℝ) (k : integerOutput → ℤ) :
    allocatedLongGridEquiv B U basis S (v, k) = allocatedLongRowsFromGrid B U basis S v k := by
  apply (allocatedLongScalarEquiv B U basis S).injective
  simp only [allocatedLongGridEquiv, MeasurableEquiv.trans_apply,
    MeasurableEquiv.apply_symm_apply]
  symm
  apply selectedDependentEquiv_eq_of_coordinates
  · intro q
    rcases q with ⟨⟨⟨⟨j, i | i⟩, ha⟩, o⟩, hq⟩
    · rfl
    · exact False.elim (hq ⟨allocatedLongIntegerIndex B U basis S j i ha o, rfl⟩)
  · intro q
    rcases q with ⟨⟨⟨⟨j, i | i⟩, ha⟩, o⟩, hq⟩
    · exact False.elim hq
    · rfl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "output" => (Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a)))

variable [∀ j, DecidableEq (O j)]
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (x : G → IntegerScalarCubeBox α S.value) (rows : ∀ j, O j → Finset α)
variable (modulus : ℕ)
variable (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))

local notation "integerOutput" => {q : output // allocatedLongIntegerCoordinate B U basis S q}
local notation "realOutput" => UnselectedColumn (allocatedLongIntegerSelect B U basis S (O := O))

noncomputable def allocatedLongGridMask (v : realOutput → ℝ) (k : integerOutput → ℤ) : ℝ :=
  ∏ a, allocatedLongJetMask B U basis S x rows modulus residue a
    (allocatedLongRowsFromGrid B U basis S v k a)

noncomputable def allocatedLongGridDensityTest (f : (output → ℝ) → ℝ)
    (v : realOutput → ℝ) (qs : Finset (integerOutput → ℤ)) (φ : (integerOutput → ℤ) → ℂ) : ℂ :=
  (∑ k ∈ qs, ((allocatedLongGridMask B U basis S x rows modulus residue v k *
    f (allocatedLongJetRealCoordinates B U basis S (allocatedLongRowsFromGrid B U basis S v k)) : ℝ) : ℂ) * φ k) /
    ((∏ a : {a // ¬grid a}, allocatedLongJetOutputScale B U basis S (O := O) a : ℝ) : ℂ)

omit [∀ j, DecidableEq (O j)] [Fintype α] in
theorem allocatedLongGridDensityTest_eq (f : (output → ℝ) → ℝ)
    (v : realOutput → ℝ) (qs : Finset (integerOutput → ℤ)) (φ : (integerOutput → ℤ) → ℂ) :
    allocatedLongGridDensityTest B U basis S x rows modulus residue f v qs φ =
      gridDensityTest (selectedOutputSlice (allocatedLongIntegerSelect B U basis S (O := O)) f v)
        (fun _ => 0) (allocatedLongLatticeScale B U basis S) qs
        (allocatedLongGridMask B U basis S x rows modulus residue v) φ := by
  unfold allocatedLongGridDensityTest gridDensityTest selectedOutputSlice
  rw [allocatedLongLatticeScale_product]
  simp only [allocatedLongRowsFromGrid_realCoordinates]

theorem allocatedLongGridDensityTest_proxy
    (u : PrincipalAxisTuples (α := α) grid (allocatedPrincipalSides B U basis S))
    (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
    (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0)
    (v : realOutput → ℝ) (qs : Finset (integerOutput → ℤ)) (φ : (integerOutput → ℤ) → ℂ) :
    allocatedLongGridDensityTest B U basis S x rows modulus residue
        (allocatedContinuousLongJetProxy B U basis S x u rows s hA) v qs φ =
      (∑ k ∈ qs, (allocatedLongJetProxy B U basis S x u rows s hA modulus residue
        (allocatedLongRowsFromGrid B U basis S v k) : ℂ) * φ k) /
        ((∏ a : {a // ¬grid a}, allocatedLongJetOutputScale B U basis S (O := O) a : ℝ) : ℂ) := by
  unfold allocatedLongGridDensityTest allocatedLongGridMask
  simp only [allocatedLongJetProxy_continuous]

omit [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)] [Fintype α] in
theorem allocatedLongGridMask_bound {C : ℝ} (hC : 1 ≤ C)
    (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U basis S x rows j modulus (residue j) z ∧
      allocatedIntegerKernelMask B U basis S x rows j modulus (residue j) z ≤ C)
    (v : realOutput → ℝ) (k : integerOutput → ℤ) :
    |allocatedLongGridMask B U basis S x rows modulus residue v k| ≤
      C ^ Fintype.card (LayerSamplerAxis I n) := by
  have hr (a : {a // ¬grid a}) :
      0 ≤ allocatedLongJetMask B U basis S x rows modulus residue a
        (allocatedLongRowsFromGrid B U basis S v k a) ∧
      allocatedLongJetMask B U basis S x rows modulus residue a
        (allocatedLongRowsFromGrid B U basis S v k a) ≤ C := by
    rcases a with ⟨⟨j, i | i⟩, ha⟩
    · exact ⟨zero_le_one, hC⟩
    · exact hm j _
  have hnonneg : 0 ≤ allocatedLongGridMask B U basis S x rows modulus residue v k :=
    Finset.prod_nonneg (fun a _ => (hr a).1)
  rw [abs_of_nonneg hnonneg]
  calc
    _ ≤ ∏ _a : {a // ¬grid a}, C :=
      Finset.prod_le_prod₀ (fun a _ => (hr a).1) (fun a _ => (hr a).2)
    _ = C ^ Fintype.card {a // ¬grid a} := by simp
    _ ≤ _ := pow_le_pow_right₀ hC (Fintype.card_subtype_le _)

omit [∀ j, DecidableEq (O j)] [Fintype α] in
theorem allocatedLongGridDensityTest_comparison
    (f g : (output → ℝ) → ℝ) {Kf Kg : ℝ≥0} (Ro : ℝ≥0)
    (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g)
    (hfs : ∀ v, (Ro : ℝ) < ‖v‖ → f v = 0)
    (hgs : ∀ v, (Ro : ℝ) < ‖v‖ → g v = 0)
    (hfg : Integrable (fun v => f v - g v)) {ε : ℝ}
    (he : (∫ v, |f v - g v|) ≤ ε)
    {mesh C : ℝ} (hmesh0 : 0 ≤ mesh) (hmesh1 : mesh ≤ 1)
    (hmesh : 1 / (S.value : ℝ) ^ (layerTailDegree m + 1) ≤ mesh)
    (hC : 1 ≤ C)
    (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U basis S x rows j modulus (residue j) z ∧
      allocatedIntegerKernelMask B U basis S x rows j modulus (residue j) z ≤ C)
    (qs : (realOutput → ℝ) → Finset (integerOutput → ℤ))
    (φ : (realOutput → ℝ) → (integerOutput → ℤ) → ℂ)
    (hφ : ∀ v k, k ∈ qs v → ‖φ v k‖ ≤ 1) :
    ‖∫ v, allocatedLongGridDensityTest B U basis S x rows modulus residue f v (qs v) (φ v) -
      allocatedLongGridDensityTest B U basis S x rows modulus residue g v (qs v) (φ v)‖ ≤
      C ^ Fintype.card (LayerSamplerAxis I n) *
        (ε + (2 * (Ro : ℝ)) ^ Fintype.card realOutput *
          ((2 * (Ro : ℝ) + 2) ^ Fintype.card integerOutput * ((Kf : ℝ) + Kg) * mesh)) := by
  simp_rw [allocatedLongGridDensityTest_eq]
  exact fixed_mixed_output_grid_error (allocatedLongIntegerSelect B U basis S (O := O))
    f g Ro hf hg hfs hgs hfg he (fun _ _ => 0) (fun _ => allocatedLongLatticeScale B U basis S)
    (fun _ => allocatedLongLatticeScale_pos B U basis S) hmesh0 hmesh1
    (fun _ q => (allocatedLongLatticeScale_mesh B U basis S q).trans hmesh) qs
    (allocatedLongGridMask B U basis S x rows modulus residue) φ
    (pow_nonneg (zero_le_one.trans hC) _)
    (fun v k _ => allocatedLongGridMask_bound B U basis S x rows modulus residue hC hm v k) hφ

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical BigOperators

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "output" => (Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a)))
local notation "integerOutput" => {q : output // allocatedLongIntegerCoordinate B U basis S q}
local notation "select" => allocatedLongIntegerSelect B U basis S (O := O)
local notation "realOutput" => UnselectedColumn select
local notation "scalar" => fun q : output => CoefficientJetScalar (Subtype.val (Sigma.fst q))
local notation "law" => fun q : output => coefficientJetScalarReference (Subtype.val (Sigma.fst q))

theorem allocatedLongScalarEquiv_measurePreserving :
    MeasurePreserving (allocatedLongScalarEquiv B U basis S (O := O))
      (allocatedLongJetReference B U basis S O) (Measure.pi law) := by
  have hrows := measurePreserving_pi
    (fun a : {a // ¬grid a} => coefficientJetAxisReference O a.val)
    (fun a : {a // ¬grid a} => Measure.pi (fun _ : O a.val.1 => coefficientJetScalarReference a.val))
    (fun a => coefficientJetScalarEquiv_measurePreserving O a.val)
  have hflat : MeasurePreserving
      (MeasurableEquiv.piCurry (fun (a : {a // ¬grid a}) (_ : O a.val.1) =>
        CoefficientJetScalar a.val)).symm
      (Measure.pi (fun a : {a // ¬grid a} =>
        Measure.pi (fun _ : O a.val.1 => coefficientJetScalarReference a.val)))
      (Measure.pi law) :=
    ⟨(MeasurableEquiv.piCurry (fun (a : {a // ¬grid a}) (_ : O a.val.1) =>
      CoefficientJetScalar a.val)).symm.measurable, sigmaFiniteProductMeasure_flatten law⟩
  exact hflat.comp hrows

omit [∀ j, Fintype (O j)] in
theorem allocatedLongRealScalarEquiv_measurePreserving (q : realOutput) :
    MeasurePreserving (allocatedLongRealScalarEquiv B U basis S q) volume (law q.val) := by
  rcases q with ⟨⟨⟨⟨j, i | i⟩, ha⟩, o⟩, hq⟩
  · exact MeasurePreserving.id volume
  · exact False.elim (hq ⟨allocatedLongIntegerIndex B U basis S j i ha o, rfl⟩)

omit [∀ j, Fintype (O j)] in
theorem allocatedLongIntegerScalarEquiv_measurePreserving (q : integerOutput) :
    MeasurePreserving (allocatedLongIntegerScalarEquiv B U basis S q) Measure.count
      (law (select q)) := by
  rcases q with ⟨⟨⟨⟨j, i | i⟩, ha⟩, o⟩, hq⟩
  · exact False.elim hq
  · exact MeasurePreserving.id Measure.count

theorem allocatedLongGridEquiv_measurePreserving :
    MeasurePreserving (allocatedLongGridEquiv B U basis S (O := O))
      ((volume : Measure (realOutput → ℝ)).prod (Measure.count : Measure (integerOutput → ℤ)))
      (allocatedLongJetReference B U basis S O) := by
  have hr := measurePreserving_pi (fun _ : realOutput => (volume : Measure ℝ))
    (fun q => law q.val) (allocatedLongRealScalarEquiv_measurePreserving B U basis S)
  have hi := measurePreserving_pi (fun _ : integerOutput => (Measure.count : Measure ℤ))
    (fun q => law (select q)) (allocatedLongIntegerScalarEquiv_measurePreserving B U basis S)
  have hcoords : MeasurePreserving
      ((MeasurableEquiv.piCongrRight (allocatedLongRealScalarEquiv B U basis S)).prodCongr
        (MeasurableEquiv.piCongrRight (allocatedLongIntegerScalarEquiv B U basis S)))
      ((volume : Measure (realOutput → ℝ)).prod (Measure.count : Measure (integerOutput → ℤ)))
      ((Measure.pi (fun q : realOutput => law q.val)).prod
        (Measure.pi (fun q : integerOutput => law (select q)))) := by
    have h := hr.prod hi
    rw [pi_count_measure] at h
    exact h
  unfold allocatedLongGridEquiv
  rw [MeasurableEquiv.coe_trans, MeasurableEquiv.coe_trans]
  exact (((allocatedLongScalarEquiv_measurePreserving B U basis S (O := O)).symm
    (allocatedLongScalarEquiv B U basis S)).comp
      (selectedDependentEquiv_measurePreserving select scalar law)).comp hcoords

theorem allocatedLongGridEquiv_coe :
    (allocatedLongGridEquiv B U basis S (O := O) :
      ((realOutput → ℝ) × (integerOutput → ℤ)) → AllocatedLongJetRows B U basis S O) =
      fun p => allocatedLongRowsFromGrid B U basis S p.1 p.2 := by
  funext p
  rcases p with ⟨v, k⟩
  exact allocatedLongGridEquiv_apply B U basis S v k

theorem allocatedLongRowsFromGrid_measurePreserving :
    MeasurePreserving
      (fun p : (realOutput → ℝ) × (integerOutput → ℤ) =>
        allocatedLongRowsFromGrid B U basis S p.1 p.2)
      ((volume : Measure (realOutput → ℝ)).prod (Measure.count : Measure (integerOutput → ℤ)))
      (allocatedLongJetReference B U basis S O) := by
  rw [← allocatedLongGridEquiv_coe]
  exact allocatedLongGridEquiv_measurePreserving B U basis S

theorem allocatedLongRowsFromGrid_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : AllocatedLongJetRows B U basis S O → E) :
    (∫ p : (realOutput → ℝ) × (integerOutput → ℤ),
      f (allocatedLongRowsFromGrid B U basis S p.1 p.2) ∂volume.prod Measure.count) =
      ∫ z, f z ∂allocatedLongJetReference B U basis S O := by
  have h := (allocatedLongGridEquiv_measurePreserving B U basis S (O := O)).integral_comp
    (allocatedLongGridEquiv B U basis S).measurableEmbedding f
  simpa only [allocatedLongGridEquiv_coe] using h

theorem allocatedLongRowsFromGrid_integrable_iff
    {E : Type*} [NormedAddCommGroup E] (f : AllocatedLongJetRows B U basis S O → E) :
    Integrable (fun p : (realOutput → ℝ) × (integerOutput → ℤ) =>
      f (allocatedLongRowsFromGrid B U basis S p.1 p.2)) (volume.prod Measure.count) ↔
      Integrable f (allocatedLongJetReference B U basis S O) := by
  have h := (allocatedLongGridEquiv_measurePreserving B U basis S (O := O)).integrable_comp_emb
    (allocatedLongGridEquiv B U basis S).measurableEmbedding (g := f)
  simpa only [allocatedLongGridEquiv_coe, Function.comp_def] using h

theorem allocatedLongRowsFromGrid_integral_finset
    (f : AllocatedLongJetRows B U basis S O → ℂ)
    (hf : Integrable f (allocatedLongJetReference B U basis S O))
    (qs : (realOutput → ℝ) → Finset (integerOutput → ℤ))
    (hs : ∀ v k, k ∉ qs v → f (allocatedLongRowsFromGrid B U basis S v k) = 0) :
    (∫ z, f z ∂allocatedLongJetReference B U basis S O) =
      ∫ v, ∑ k ∈ qs v, f (allocatedLongRowsFromGrid B U basis S v k) := by
  rw [← allocatedLongRowsFromGrid_integral B U basis S f]
  rw [integral_prod _ ((allocatedLongRowsFromGrid_integrable_iff B U basis S f).mpr hf)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro v
  dsimp only
  have hi : Integrable (fun k => f (allocatedLongRowsFromGrid B U basis S v k))
      Measure.count := by
    apply integrable_count_iff.mpr
    exact (hasSum_sum_of_ne_finset_zero (fun k hk => by rw [hs v k hk, norm_zero])).summable
  rw [integral_countable hi]
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  exact (hasSum_sum_of_ne_finset_zero (hs v)).tsum_eq

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped ContDiff NNReal Classical BigOperators

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)] [∀ j, Nonempty (O j)]

local notation "hLayer" => layerSamplerDegree I n

theorem exists_allocated_long_grid_comparison
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧
      (δ : ℝ) = booleanRegularizationRadius (B := B)
        (O := fun a : LayerSamplerAxis I n => O a.1) (α := α) hLayer
        (unitProfilePrincipalSize (B := B)) (fun d => 2 * unitProfilePrincipalSize (B := B) d)
        A T (ε / 2) ∧
      let t := booleanMassPerturbationScale (B := B)
        (O := fun a : LayerSamplerAxis I n => O a.1) (α := α)
        ((G × Option α) ⊕ (Σ d, SamplerCoefficientSlot G B hLayer d)) hLayer
        (unitProfilePrincipalSize (B := B)) (fun d => 2 * unitProfilePrincipalSize (B := B) d)
        A T m 1 (ε / 2)
      0 < t ∧ t ≤ 1 ∧
      ∀ {J : Fin m → Type*} [∀ j, Fintype (J j)]
        (U : ∀ j, Submodule ℝ (J j → ℝ))
        (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
        {R : Fin m → ℝ} (hR : ∀ j, 0 < R j)
        {σ : Fin m → ℝ} (_hσ : ∀ j, 0 < σ j) (_hσt : ∀ j, σ j ≤ t)
        (S : LayerSamplerScale (G := G) B U basis R σ)
        (x : G → IntegerScalarCubeBox α S.value)
        (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
          (allocatedPrincipalSides B U basis S))
        (rows : ∀ j, O j → Finset α)
        (_hrows : ∀ j, Function.Injective (rows j))
        (_hcard : ∀ j o, (rows j o).card ≤ j.val + 1)
        (_block : ∀ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a}, O a.val.1 ↪ B a.val)
        (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
        (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0)
        {M : ℕ} (_hM : 0 < M)
        (_hi : ∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val + 1) (rows j) (s j) (hA j) (1 / (M : ℝ)))
        {P : ℝ} (_hP : 0 ≤ P) (_hMP : (M : ℝ) ≤ Real.exp P)
        (_hRP : ∀ j, R j ≤ Real.exp P) (_hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
        (_hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
        (_hcount : ∀ j : Fin m, (Fintype.card
          (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp P)
        (modulus : ℕ)
        (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
        {mesh C : ℝ} (_hmesh0 : 0 ≤ mesh) (_hmesh1 : mesh ≤ 1)
        (_hmesh : 1 / (S.value : ℝ) ^ (layerTailDegree m + 1) ≤ mesh) (_hC : 1 ≤ C)
        (_hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U basis S x rows j modulus (residue j) z ∧
          allocatedIntegerKernelMask B U basis S x rows j modulus (residue j) z ≤ C),
      let ideal := physicalActiveProfileIdeal (G := G) (B := B) (G × Option α) hLayer
        (allocatedGridAxis (I := I) U basis S.value) (fun a => rows a.val.1)
        (fun a => R a.1) (fun a => hR a.1) δ
      let proxy := allocatedContinuousLongJetProxy B U basis S x u rows s hA
      let Q := {q : (Σ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a}, O a.val.1) //
        allocatedLongIntegerCoordinate B U basis S q}
      let select := allocatedLongIntegerSelect B U basis S (O := O)
      let bound : ℝ≥0 := ⟨Real.exp (allocatedDensityLog (G := G) B α O P), (Real.exp_pos _).le⟩
      let Kp : ℝ≥0 := (Fintype.card (LayerSamplerAxis I n) : ℝ≥0) * bound *
        bound ^ Fintype.card (LayerSamplerAxis I n)
      let Ki : ℝ≥0 := ‖(∏ q : (Σ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a}, O a.val.1),
        R q.1.val.1)⁻¹‖₊ *
        (affineProductProfileLip (Σ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a}, O a.val.1) δ *
          (NNReal.mk (Real.exp P) (Real.exp_pos P).le))
      let Ro := Real.toNNReal (max (Real.exp (allocatedJetSupportLog (G := G) B α O P))
        (Real.exp P * (partitionedIdealRadius α m + 1)))
      ∀ (qs : (UnselectedColumn select → ℝ) → Finset (Q → ℤ))
        (φ : (UnselectedColumn select → ℝ) → (Q → ℤ) → ℂ),
      (∀ v k, k ∈ qs v → ‖φ v k‖ ≤ 1) →
      ‖∫ v, allocatedLongGridDensityTest B U basis S x rows modulus residue proxy v (qs v) (φ v) -
        allocatedLongGridDensityTest B U basis S x rows modulus residue ideal v (qs v) (φ v)‖ ≤
        C ^ Fintype.card (LayerSamplerAxis I n) *
          (ε + (2 * (Ro : ℝ)) ^ Fintype.card (UnselectedColumn select) *
            ((2 * (Ro : ℝ) + 2) ^ Fintype.card Q * ((Kp : ℝ) + Ki) * mesh)) := by
  obtain ⟨δ, hδ, hδ1, hδeq, ht, ht1, hcompare⟩ := exists_allocated_proxy_l1_comparison
    (G := G) (α := α) (O := O) B ψ hψ hrange hzero hone A T hLip hTransition hε
  refine ⟨δ, hδ, hδ1, hδeq, ht, ht1, ?_⟩
  intro J _ U basis R hR σ hσ hσt S x u rows hrows hcard block s hA
    M hM hi P hP hMP hRP hRi hσi hcount modulus residue mesh C hmesh0 hmesh1 hmesh hC hm
  dsimp only
  intro qs φ hφ
  have hσ1 : ∀ j, σ j ≤ 1 := fun j => (hσt j).trans ht1
  have hL1 := (hcompare U basis hR hσ hσt S x u rows hrows hcard block s hA).1
  have hp := allocatedContinuousLongJetProxy_output_bounds B U basis hR hσ S x rows s hA
    hM hi hP hMP hRP hRi hσi hcount u hσ1
  have hip := physicalActiveProfileIdeal_probability (G := G) (B := B) (G × Option α)
    hLayer (allocatedGridAxis (I := I) U basis S.value) (fun a => rows a.val.1)
    (fun a => R a.1) (fun a => hR a.1) δ hδ
  have hpp := allocatedContinuousLongJetProxy_probability B U basis hR hσ S x u rows s hA hσ1
  have hil := physicalActiveProfileIdeal_lipschitz (G := G) (B := B) (G × Option α)
    hLayer (allocatedGridAxis (I := I) U basis S.value) (fun a => rows a.val.1)
    (fun a => R a.1) (fun a => hR a.1) δ hδ ⟨Real.exp P, (Real.exp_pos P).le⟩ (fun a => hRi a.1)
  let Ro := Real.toNNReal (max (Real.exp (allocatedJetSupportLog (G := G) B α O P))
    (Real.exp P * (partitionedIdealRadius α m + 1)))
  have hRoP : Real.exp (allocatedJetSupportLog (G := G) B α O P) ≤ (Ro : ℝ) :=
    (le_max_left _ _).trans (Real.le_coe_toNNReal _)
  have hRoI : Real.exp P * (partitionedIdealRadius α m + 1) ≤ (Ro : ℝ) :=
    (le_max_right _ _).trans (Real.le_coe_toNNReal _)
  apply allocatedLongGridDensityTest_comparison B U basis S x rows modulus residue
    _ _ Ro hp.2 hil
    (fun v hv => allocatedContinuousLongJetProxy_zero_off_ball B U basis hR hσ S x rows s hA
      hM hi hP hMP hRP hRi hσi hcount u hσ1 v (hRoP.trans_lt hv))
    (fun v hv => physicalActiveProfileIdeal_zero_outside (G := G) (B := B) (G × Option α)
      hLayer (allocatedGridAxis (I := I) U basis S.value) (fun a => rows a.val.1)
      (fun a => R a.1) (fun a => hR a.1)
      (fun a => Nat.succ_le_of_lt a.1.isLt) δ hδ hδ1
      ⟨Real.exp P, (Real.exp_pos P).le⟩ (fun a => hRP a.1) v (hRoI.trans_lt hv))
    (hpp.2.1.sub hip.2.1) _ hmesh0 hmesh1 hmesh hC hm qs φ hφ
  simpa only [abs_sub_comm] using hL1

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical BigOperators

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]
variable {α : Type*} [DecidableEq α]
variable (x : G → IntegerScalarCubeBox α S.value) (rows : ∀ j, O j → Finset α)
variable (modulus : ℕ)
variable (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "output" => (Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a)))
local notation "integerOutput" => {q : output // allocatedLongIntegerCoordinate B U basis S q}
local notation "realOutput" => UnselectedColumn (allocatedLongIntegerSelect B U basis S (O := O))

theorem allocatedLongRowsFromGrid_zero_off_indices
    (f : (output → ℝ) → ℝ) {Ro : ℝ} (hs : ∀ z, Ro < ‖z‖ → f z = 0)
    (v : realOutput → ℝ) (k : integerOutput → ℤ)
    (hk : k ∉ rectangularWeightIndices (fun _ => 0) (allocatedLongLatticeScale B U basis S) Ro) :
    f (allocatedLongJetRealCoordinates B U basis S (allocatedLongRowsFromGrid B U basis S v k)) = 0 := by
  rw [allocatedLongRowsFromGrid_realCoordinates]
  change rectangularWeight
    (selectedOutputSlice (allocatedLongIntegerSelect B U basis S (O := O)) f v)
    (fun _ => 0) (allocatedLongLatticeScale B U basis S) k = 0
  exact rectangularWeight_zero_off_indices _ _ _ (allocatedLongLatticeScale_pos B U basis S)
    (selectedOutputSlice_support_right (allocatedLongIntegerSelect B U basis S (O := O)) hs v) k hk

theorem allocatedLongGridDensityTest_integral
    (f : (output → ℝ) → ℝ) (φ : AllocatedLongJetRows B U basis S O → ℂ)
    (qs : (realOutput → ℝ) → Finset (integerOutput → ℤ))
    (hs : ∀ v k, k ∉ qs v →
      f (allocatedLongJetRealCoordinates B U basis S (allocatedLongRowsFromGrid B U basis S v k)) = 0)
    (hi : Integrable (fun z : AllocatedLongJetRows B U basis S O =>
      (((∏ a, allocatedLongJetMask B U basis S x rows modulus residue a (z a)) *
        f (allocatedLongJetRealCoordinates B U basis S z) : ℝ) : ℂ) * φ z /
        ((∏ a : {a // ¬grid a}, allocatedLongJetOutputScale B U basis S (O := O) a : ℝ) : ℂ))
      (allocatedLongJetReference B U basis S O)) :
    (∫ z : AllocatedLongJetRows B U basis S O,
      (((∏ a, allocatedLongJetMask B U basis S x rows modulus residue a (z a)) *
        f (allocatedLongJetRealCoordinates B U basis S z) : ℝ) : ℂ) * φ z /
        ((∏ a : {a // ¬grid a}, allocatedLongJetOutputScale B U basis S (O := O) a : ℝ) : ℂ)
      ∂allocatedLongJetReference B U basis S O) =
      ∫ v, allocatedLongGridDensityTest B U basis S x rows modulus residue f v (qs v)
        (fun k => φ (allocatedLongRowsFromGrid B U basis S v k)) := by
  rw [allocatedLongRowsFromGrid_integral_finset B U basis S _ hi qs (by
    intro v k hk
    rw [hs v k hk]
    simp)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro v
  simp only [allocatedLongGridDensityTest, allocatedLongGridMask, Finset.sum_div]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedActualProfileControl
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical BigOperators

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "output" => (Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a)))
local notation "reference" => allocatedLongJetReference B U basis S O

theorem allocatedLongJetRealCoordinates_measurable :
    Measurable (allocatedLongJetRealCoordinates B U basis S (O := O)) := by
  apply Measurable.of_eval
  intro q
  rcases q with ⟨⟨⟨j, i | i⟩, ha⟩, o⟩
  · exact (measurable_pi_apply o).comp
      (show Measurable (fun z : AllocatedLongJetRows B U basis S O =>
        z ⟨⟨j, .inl i⟩, ha⟩) from measurable_pi_apply _)
  · exact (measurable_of_countable
      (fun z : O j → ℤ => (z o : ℝ) / (basisAxisScale (basis j) i : ℝ))).comp
      (show Measurable (fun z : AllocatedLongJetRows B U basis S O =>
        z ⟨⟨j, .inr i⟩, ha⟩) from measurable_pi_apply _)

theorem allocatedLongJetBox_of_realCoordinates {T : ℝ} (hT : 0 ≤ T)
    (z : AllocatedLongJetRows B U basis S O)
    (hz : ‖allocatedLongJetRealCoordinates B U basis S z‖ ≤ T) :
    z ∈ allocatedLongJetBox B U basis S O T := by
  apply Set.mem_univ_pi.mpr
  intro a
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · change ‖(fun o : O j => z ⟨⟨j, .inl i⟩, ha⟩ o) - 0‖ ≤ T
    rw [sub_zero]
    apply (pi_norm_le_iff_of_nonneg hT).mpr
    intro o
    exact (norm_le_pi_norm (allocatedLongJetRealCoordinates B U basis S z)
      ⟨⟨⟨j, .inl i⟩, ha⟩, o⟩).trans hz
  · change z ⟨⟨j, .inr i⟩, ha⟩ ∈ rectangularWeightIndices (fun _ => 0)
      (fun _ : O j => (basisAxisScale (basis j) i : ℝ)) T
    apply Fintype.mem_piFinset.mpr
    intro o
    have ho : |(z ⟨⟨j, .inr i⟩, ha⟩ o : ℝ) / (basisAxisScale (basis j) i : ℝ)| ≤ T :=
      (norm_le_pi_norm (allocatedLongJetRealCoordinates B U basis S z)
        ⟨⟨⟨j, .inr i⟩, ha⟩, o⟩).trans hz
    have hh : (0 : ℝ) < basisAxisScale (basis j) i :=
      Nat.cast_pos.mpr (basisAxisScale_pos (basis j) i)
    obtain ⟨hlo, hhi⟩ := abs_le.mp ho
    have hlo' := (le_div_iff₀ hh).mp hlo
    have hhi' := (div_le_iff₀ hh).mp hhi
    apply Finset.mem_Icc.mpr
    exact ⟨Int.ceil_le.mpr (by nlinarith), Int.le_floor.mpr (by nlinarith)⟩

theorem allocatedLongProfile_zero_off_box
    (f : (output → ℝ) → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hs : ∀ v, T < ‖v‖ → f v = 0)
    (z : AllocatedLongJetRows B U basis S O)
    (hz : z ∉ allocatedLongJetBox B U basis S O T) :
    f (allocatedLongJetRealCoordinates B U basis S z) = 0 :=
  hs _ (lt_of_not_ge (fun h => hz (allocatedLongJetBox_of_realCoordinates B U basis S hT z h)))

variable {α : Type*} [DecidableEq α]
variable (x : G → IntegerScalarCubeBox α S.value) (rows : ∀ j, O j → Finset α)
variable (modulus : ℕ)
variable (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))

theorem allocatedLongJetMask_measurable (a : {a // ¬grid a}) :
    Measurable (allocatedLongJetMask B U basis S x rows modulus residue a) := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact measurable_const
  · change Measurable (allocatedIntegerKernelMask B U basis S x rows j modulus (residue j))
    exact measurable_of_countable _

omit [∀ j, Fintype (O j)] in
theorem allocatedLongJetMask_product_bound {C : ℝ} (hC : 1 ≤ C)
    (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U basis S x rows j modulus (residue j) z ∧
      allocatedIntegerKernelMask B U basis S x rows j modulus (residue j) z ≤ C)
    (z : AllocatedLongJetRows B U basis S O) :
    |∏ a, allocatedLongJetMask B U basis S x rows modulus residue a (z a)| ≤
      C ^ Fintype.card (LayerSamplerAxis I n) := by
  have hr (a : {a // ¬grid a}) :
      0 ≤ allocatedLongJetMask B U basis S x rows modulus residue a (z a) ∧
      allocatedLongJetMask B U basis S x rows modulus residue a (z a) ≤ C := by
    rcases a with ⟨⟨j, i | i⟩, ha⟩
    · exact ⟨zero_le_one, hC⟩
    · exact hm j _
  rw [abs_of_nonneg (Finset.prod_nonneg (fun a _ => (hr a).1))]
  calc
    _ ≤ ∏ _a : {a // ¬grid a}, C :=
      Finset.prod_le_prod₀ (fun a _ => (hr a).1) (fun a _ => (hr a).2)
    _ = C ^ Fintype.card {a // ¬grid a} := by simp
    _ ≤ _ := pow_le_pow_right₀ hC (Fintype.card_subtype_le _)

theorem allocatedLongMaskedProfile_integrable
    (f : (output → ℝ) → ℝ) (hf : Measurable f)
    {T C Cf : ℝ} (hT : 0 ≤ T) (hs : ∀ v, T < ‖v‖ → f v = 0)
    (hC : 1 ≤ C) (hCf : 0 ≤ Cf) (hb : ∀ v, |f v| ≤ Cf)
    (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U basis S x rows j modulus (residue j) z ∧
      allocatedIntegerKernelMask B U basis S x rows j modulus (residue j) z ≤ C) :
    Integrable (fun z : AllocatedLongJetRows B U basis S O =>
      (∏ a, allocatedLongJetMask B U basis S x rows modulus residue a (z a)) *
        f (allocatedLongJetRealCoordinates B U basis S z)) reference := by
  let box := allocatedLongJetBox B U basis S O T
  have hbox : MeasurableSet box := allocatedLongJetBox_measurable B U basis S O T
  have hmajor : Integrable (box.indicator
      (fun _ : AllocatedLongJetRows B U basis S O => C ^ Fintype.card (LayerSamplerAxis I n) * Cf))
      reference :=
    (integrableOn_const (allocatedLongJetBox_measure_lt_top B U basis S O T).ne).integrable_indicator hbox
  have hmask : Measurable (fun z : AllocatedLongJetRows B U basis S O =>
      ∏ a, allocatedLongJetMask B U basis S x rows modulus residue a (z a)) :=
    Finset.measurable_prod _ (fun a _ =>
      (allocatedLongJetMask_measurable B U basis S x rows modulus residue a).comp (measurable_pi_apply a))
  apply hmajor.mono' (hmask.mul (hf.comp (allocatedLongJetRealCoordinates_measurable B U basis S))).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro z
  dsimp only [Pi.mul_apply, Function.comp_apply]
  by_cases hz : z ∈ box
  · rw [Set.indicator_of_mem hz, Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right
        (allocatedLongJetMask_product_bound B U basis S x rows modulus residue hC hm z) hCf)
  · rw [Set.indicator_of_notMem hz, allocatedLongProfile_zero_off_box B U basis S f hT hs z hz]
    simp

theorem allocatedLongMaskedProfile_test_integrable
    (f : (output → ℝ) → ℝ) (hf : Measurable f)
    {T C Cf : ℝ} (hT : 0 ≤ T) (hs : ∀ v, T < ‖v‖ → f v = 0)
    (hC : 1 ≤ C) (hCf : 0 ≤ Cf) (hb : ∀ v, |f v| ≤ Cf)
    (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U basis S x rows j modulus (residue j) z ∧
      allocatedIntegerKernelMask B U basis S x rows j modulus (residue j) z ≤ C)
    (φ : AllocatedLongJetRows B U basis S O → ℂ) (hφ : Measurable φ)
    (hφb : ∀ z, ‖φ z‖ ≤ 1) :
    Integrable (fun z : AllocatedLongJetRows B U basis S O =>
      (((∏ a, allocatedLongJetMask B U basis S x rows modulus residue a (z a)) *
        f (allocatedLongJetRealCoordinates B U basis S z) : ℝ) : ℂ) * φ z /
        ((∏ a : {a // ¬grid a}, allocatedLongJetOutputScale B U basis S (O := O) a : ℝ) : ℂ))
      reference := by
  exact ((allocatedLongMaskedProfile_integrable B U basis S x rows modulus residue
    f hf hT hs hC hCf hb hm).ofReal.mul_bdd hφ.aestronglyMeasurable
      (Filter.Eventually.of_forall hφb)).div_const _

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]
variable {α : Type*} [DecidableEq α]
variable (x : G → IntegerScalarCubeBox α S.value) (rows : ∀ j, O j → Finset α)
variable (modulus : ℕ)
variable (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "output" => (Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a)))
local notation "integerOutput" => {q : output // allocatedLongIntegerCoordinate B U basis S q}
local notation "realOutput" => UnselectedColumn (allocatedLongIntegerSelect B U basis S (O := O))
local notation "reference" => allocatedLongJetReference B U basis S O
local notation "scale" => ((∏ a : {a // ¬grid a}, allocatedLongJetOutputScale B U basis S (O := O) a : ℝ) : ℂ)

theorem allocatedLongGridDensityTest_sub (f g : (output → ℝ) → ℝ)
    (v : realOutput → ℝ) (qs : Finset (integerOutput → ℤ)) (φ : (integerOutput → ℤ) → ℂ) :
    allocatedLongGridDensityTest B U basis S x rows modulus residue (fun z => f z - g z) v qs φ =
      allocatedLongGridDensityTest B U basis S x rows modulus residue f v qs φ -
      allocatedLongGridDensityTest B U basis S x rows modulus residue g v qs φ := by
  simp only [allocatedLongGridDensityTest, mul_sub, Complex.ofReal_sub, sub_mul,
    Finset.sum_sub_distrib, sub_div]

theorem allocatedLongReference_test_comparison
    (f g : (output → ℝ) → ℝ) {Kf Kg : ℝ≥0} (Ro : ℝ≥0)
    (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g)
    (hfs : ∀ v, (Ro : ℝ) < ‖v‖ → f v = 0)
    (hgs : ∀ v, (Ro : ℝ) < ‖v‖ → g v = 0)
    {Cf Cg : ℝ} (hCf : 0 ≤ Cf) (hCg : 0 ≤ Cg)
    (hfb : ∀ v, |f v| ≤ Cf) (hgb : ∀ v, |g v| ≤ Cg)
    (hfg : Integrable (fun v => f v - g v)) {ε : ℝ}
    (he : (∫ v, |f v - g v|) ≤ ε)
    {mesh C : ℝ} (hmesh0 : 0 ≤ mesh) (hmesh1 : mesh ≤ 1)
    (hmesh : 1 / (S.value : ℝ) ^ (layerTailDegree m + 1) ≤ mesh)
    (hC : 1 ≤ C)
    (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U basis S x rows j modulus (residue j) z ∧
      allocatedIntegerKernelMask B U basis S x rows j modulus (residue j) z ≤ C)
    (φ : AllocatedLongJetRows B U basis S O → ℂ) (hφ : Measurable φ)
    (hφb : ∀ z, ‖φ z‖ ≤ 1) :
    ‖(∫ z : AllocatedLongJetRows B U basis S O,
        (((∏ a, allocatedLongJetMask B U basis S x rows modulus residue a (z a)) *
          f (allocatedLongJetRealCoordinates B U basis S z) : ℝ) : ℂ) * φ z / scale ∂reference) -
      (∫ z : AllocatedLongJetRows B U basis S O,
        (((∏ a, allocatedLongJetMask B U basis S x rows modulus residue a (z a)) *
          g (allocatedLongJetRealCoordinates B U basis S z) : ℝ) : ℂ) * φ z / scale ∂reference)‖ ≤
      C ^ Fintype.card (LayerSamplerAxis I n) *
        (ε + (2 * (Ro : ℝ)) ^ Fintype.card realOutput *
          ((2 * (Ro : ℝ) + 2) ^ Fintype.card integerOutput * ((Kf : ℝ) + Kg) * mesh)) := by
  have hfi := allocatedLongMaskedProfile_test_integrable B U basis S x rows modulus residue
    f hf.continuous.measurable Ro.coe_nonneg hfs hC hCf hfb hm φ hφ hφb
  have hgi := allocatedLongMaskedProfile_test_integrable B U basis S x rows modulus residue
    g hg.continuous.measurable Ro.coe_nonneg hgs hC hCg hgb hm φ hφ hφb
  have hdi := allocatedLongMaskedProfile_test_integrable B U basis S x rows modulus residue
    (fun v => f v - g v) (hf.continuous.measurable.sub hg.continuous.measurable)
    Ro.coe_nonneg (fun v hv => by rw [hfs v hv, hgs v hv, sub_self])
    hC (add_nonneg hCf hCg)
    (fun v => (abs_sub (f v) (g v)).trans (add_le_add (hfb v) (hgb v))) hm φ hφ hφb
  let qs : Finset (integerOutput → ℤ) := rectangularWeightIndices (fun _ => 0) (allocatedLongLatticeScale B U basis S) (Ro : ℝ)
  have heq := allocatedLongGridDensityTest_integral B U basis S x rows modulus residue
    (fun v => f v - g v) φ (fun _ => qs)
    (fun v k hk => by
      rw [allocatedLongRowsFromGrid_zero_off_indices B U basis S f hfs v k hk,
        allocatedLongRowsFromGrid_zero_off_indices B U basis S g hgs v k hk, sub_self]) hdi
  rw [← integral_sub hfi hgi]
  simp_rw [← sub_div, ← sub_mul, ← Complex.ofReal_sub, ← mul_sub]
  rw [heq]
  simp_rw [allocatedLongGridDensityTest_sub]
  exact allocatedLongGridDensityTest_comparison B U basis S x rows modulus residue
    f g Ro hf hg hfs hgs hfg he hmesh0 hmesh1 hmesh hC hm (fun _ => qs)
    (fun v k => φ (allocatedLongRowsFromGrid B U basis S v k)) (fun v k _ => hφb _)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "output" => (Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a)))
local notation "integerOutput" => {q : output // allocatedLongIntegerCoordinate B U b S q}
local notation "realOutput" => UnselectedColumn (allocatedLongIntegerSelect B U b S (O := O))
local notation "reference" => allocatedLongJetReference B U b S O
local notation "scale" => (∏ a : {a // ¬grid a}, allocatedLongJetOutputScale B U b S (O := O) a)

noncomputable def allocatedUnmaskedLongProfileDensity (f : (output → ℝ) → ℝ)
    (z : AllocatedLongJetRows B U b S O) : ℝ :=
  f (allocatedLongJetRealCoordinates B U b S z) / scale

theorem allocatedUnmaskedLongProfileDensity_measurable
    (f : (output → ℝ) → ℝ) (hf : Measurable f) :
    Measurable (allocatedUnmaskedLongProfileDensity B U b S f) :=
  (hf.comp (allocatedLongJetRealCoordinates_measurable B U b S)).div_const _

theorem allocatedUnmaskedLongProfileDensity_integrable
    (f : (output → ℝ) → ℝ) (hf : Measurable f)
    {T : ℝ} (hT : 0 ≤ T) (hs : ∀ v, T < ‖v‖ → f v = 0)
    {Cf : ℝ} (hb : ∀ v, |f v| ≤ Cf) :
    Integrable (allocatedUnmaskedLongProfileDensity B U b S f) reference := by
  have hi : Integrable (fun z : AllocatedLongJetRows B U b S O =>
      f (allocatedLongJetRealCoordinates B U b S z)) reference := by
    let box := allocatedLongJetBox B U b S O T
    have hbox : MeasurableSet box := allocatedLongJetBox_measurable B U b S O T
    have hmajor : Integrable (box.indicator (fun _ : AllocatedLongJetRows B U b S O => Cf)) reference :=
      (integrableOn_const (allocatedLongJetBox_measure_lt_top B U b S O T).ne).integrable_indicator hbox
    apply hmajor.mono' (hf.comp (allocatedLongJetRealCoordinates_measurable B U b S)).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro z
    dsimp only [Function.comp_apply]
    by_cases hz : z ∈ box
    · rw [Set.indicator_of_mem hz, Real.norm_eq_abs]
      exact hb _
    · rw [Set.indicator_of_notMem hz, allocatedLongProfile_zero_off_box B U b S f hT hs z hz]
      exact norm_zero.le
  exact hi.div_const _

theorem allocatedUnmaskedLongProfile_l1
    (f g : (output → ℝ) → ℝ) {Kf Kg : ℝ≥0} (Ro : ℝ≥0)
    (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g)
    (hfs : ∀ v, (Ro : ℝ) < ‖v‖ → f v = 0)
    (hgs : ∀ v, (Ro : ℝ) < ‖v‖ → g v = 0)
    {Cf Cg : ℝ} (hfb : ∀ v, |f v| ≤ Cf) (hgb : ∀ v, |g v| ≤ Cg)
    (hfg : Integrable (fun v => f v - g v)) {ε : ℝ}
    (he : (∫ v, |f v - g v|) ≤ ε)
    {mesh : ℝ} (hmesh0 : 0 ≤ mesh) (hmesh1 : mesh ≤ 1)
    (hmesh : 1 / (S.value : ℝ) ^ (layerTailDegree m + 1) ≤ mesh) :
    (∫ z, allocatedUnmaskedLongProfileDensity B U b S (fun v => |f v - g v|) z ∂reference) ≤
      ε + (2 * (Ro : ℝ)) ^ Fintype.card realOutput *
        ((2 * (Ro : ℝ) + 2) ^ Fintype.card integerOutput * ((Kf : ℝ) + Kg) * mesh) := by
  let F := fun v => |f v - g v|
  have hF : LipschitzWith (Kf + Kg) F := densityDifference_lipschitz hf hg
  have hFs : ∀ v, (Ro : ℝ) < ‖v‖ → F v = 0 := by
    intro v hv
    simp only [F, hfs v hv, hgs v hv, sub_self, abs_zero]
  have hFi := allocatedUnmaskedLongProfileDensity_integrable B U b S F hF.continuous.measurable
    Ro.coe_nonneg hFs (fun v => by
      simpa only [F, abs_abs] using (abs_sub (f v) (g v)).trans (add_le_add (hfb v) (hgb v)))
  let qs : Finset (integerOutput → ℤ) := rectangularWeightIndices (fun _ => 0) (allocatedLongLatticeScale B U b S) (Ro : ℝ)
  have ht := fixed_mixed_output_grid_error (allocatedLongIntegerSelect B U b S (O := O))
    F (fun _ => 0) Ro hF (LipschitzWith.const 0) hFs (fun _ _ => rfl)
    (by simpa only [F, sub_zero] using hfg.abs)
    (by simpa only [F, sub_zero, abs_abs] using he)
    (fun _ _ => 0) (fun _ => allocatedLongLatticeScale B U b S)
    (fun _ => allocatedLongLatticeScale_pos B U b S) hmesh0 hmesh1
    (fun _ q => (allocatedLongLatticeScale_mesh B U b S q).trans hmesh)
    (fun _ => qs) (fun _ _ => 1) (fun _ _ => 1)
    (show (0 : ℝ) ≤ 1 by norm_num) (fun _ _ _ => by norm_num) (fun _ _ _ => by norm_num)
  have heq := allocatedLongRowsFromGrid_integral_finset B U b S
    (fun z => (allocatedUnmaskedLongProfileDensity B U b S F z : ℂ)) hFi.ofReal
    (fun _ => qs) (by
      intro v k hk
      simp only [allocatedUnmaskedLongProfileDensity,
        allocatedLongRowsFromGrid_zero_off_indices B U b S F hFs v k hk, zero_div, Complex.ofReal_zero])
  have hgrid : (∫ z, (allocatedUnmaskedLongProfileDensity B U b S F z : ℂ) ∂reference) =
      ∫ v, gridDensityTest (selectedOutputSlice (allocatedLongIntegerSelect B U b S (O := O)) F v)
        (fun _ => 0) (allocatedLongLatticeScale B U b S) qs (fun _ => 1) (fun _ => 1) -
      gridDensityTest (selectedOutputSlice (allocatedLongIntegerSelect B U b S (O := O)) (fun _ => 0) v)
        (fun _ => 0) (allocatedLongLatticeScale B U b S) qs (fun _ => 1) (fun _ => 1) := by
    rw [heq]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro v
    simp only [allocatedUnmaskedLongProfileDensity, Complex.ofReal_div, gridDensityTest,
      selectedOutputSlice, allocatedLongRowsFromGrid_realCoordinates, allocatedLongLatticeScale_product,
      one_mul, mul_one, Complex.ofReal_zero, Finset.sum_const_zero, zero_div, sub_zero, Finset.sum_div]
  rw [← hgrid, integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs] at ht
  have hreal := (le_abs_self _).trans ht

  simpa only [NNReal.coe_add, NNReal.coe_zero, add_zero, one_mul] using hreal

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped ContDiff NNReal Classical BigOperators

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)] [∀ j, Nonempty (O j)]

local notation "hLayer" => layerSamplerDegree I n

theorem exists_allocated_long_reference_comparison
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧
      (δ : ℝ) = booleanRegularizationRadius (B := B)
        (O := fun a : LayerSamplerAxis I n => O a.1) (α := α) hLayer
        (unitProfilePrincipalSize (B := B)) (fun d => 2 * unitProfilePrincipalSize (B := B) d)
        A T (ε / 2) ∧
      let t := booleanMassPerturbationScale (B := B)
        (O := fun a : LayerSamplerAxis I n => O a.1) (α := α)
        ((G × Option α) ⊕ (Σ d, SamplerCoefficientSlot G B hLayer d)) hLayer
        (unitProfilePrincipalSize (B := B)) (fun d => 2 * unitProfilePrincipalSize (B := B) d)
        A T m 1 (ε / 2)
      0 < t ∧ t ≤ 1 ∧
      ∀ {J : Fin m → Type*} [∀ j, Fintype (J j)]
        (U : ∀ j, Submodule ℝ (J j → ℝ))
        (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
        {R : Fin m → ℝ} (hR : ∀ j, 0 < R j)
        {σ : Fin m → ℝ} (_hσ : ∀ j, 0 < σ j) (_hσt : ∀ j, σ j ≤ t)
        (S : LayerSamplerScale (G := G) B U basis R σ)
        (x : G → IntegerScalarCubeBox α S.value)
        (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
          (allocatedPrincipalSides B U basis S))
        (rows : ∀ j, O j → Finset α)
        (_hrows : ∀ j, Function.Injective (rows j))
        (_hcard : ∀ j o, (rows j o).card ≤ j.val + 1)
        (_block : ∀ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a}, O a.val.1 ↪ B a.val)
        (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
        (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0)
        {M : ℕ} (_hM : 0 < M)
        (_hi : ∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val + 1) (rows j) (s j) (hA j) (1 / (M : ℝ)))
        {P : ℝ} (_hP : 0 ≤ P) (_hMP : (M : ℝ) ≤ Real.exp P)
        (_hRP : ∀ j, R j ≤ Real.exp P) (_hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
        (_hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
        (_hcount : ∀ j : Fin m, (Fintype.card
          (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp P)
        (modulus : ℕ)
        (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
        {mesh C : ℝ} (_hmesh0 : 0 ≤ mesh) (_hmesh1 : mesh ≤ 1)
        (_hmesh : 1 / (S.value : ℝ) ^ (layerTailDegree m + 1) ≤ mesh) (_hC : 1 ≤ C)
        (_hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U basis S x rows j modulus (residue j) z ∧
          allocatedIntegerKernelMask B U basis S x rows j modulus (residue j) z ≤ C),
      let ideal := physicalActiveProfileIdeal (G := G) (B := B) (G × Option α) hLayer
        (allocatedGridAxis (I := I) U basis S.value) (fun a => rows a.val.1)
        (fun a => R a.1) (fun a => hR a.1) δ
      let Q := {q : (Σ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a}, O a.val.1) //
        allocatedLongIntegerCoordinate B U basis S q}
      let select := allocatedLongIntegerSelect B U basis S (O := O)
      let bound : ℝ≥0 := ⟨Real.exp (allocatedDensityLog (G := G) B α O P), (Real.exp_pos _).le⟩
      let Kp : ℝ≥0 := (Fintype.card (LayerSamplerAxis I n) : ℝ≥0) * bound *
        bound ^ Fintype.card (LayerSamplerAxis I n)
      let Ki : ℝ≥0 := ‖(∏ q : (Σ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a}, O a.val.1),
        R q.1.val.1)⁻¹‖₊ *
        (affineProductProfileLip (Σ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a}, O a.val.1) δ *
          (NNReal.mk (Real.exp P) (Real.exp_pos P).le))
      let Ro := Real.toNNReal (max (Real.exp (allocatedJetSupportLog (G := G) B α O P))
        (Real.exp P * (partitionedIdealRadius α m + 1)))
      ∀ (φ : AllocatedLongJetRows B U basis S O → ℂ), Measurable φ →
      (∀ z, ‖φ z‖ ≤ 1) →
      ‖(∫ z : AllocatedLongJetRows B U basis S O,
          (allocatedLongJetProxy B U basis S x u rows s hA modulus residue z : ℂ) * φ z /
            ((∏ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a},
              allocatedLongJetOutputScale B U basis S (O := O) a : ℝ) : ℂ)
          ∂allocatedLongJetReference B U basis S O) -
        (∫ z : AllocatedLongJetRows B U basis S O,
          (((∏ a, allocatedLongJetMask B U basis S x rows modulus residue a (z a)) *
            ideal (allocatedLongJetRealCoordinates B U basis S z) : ℝ) : ℂ) * φ z /
            ((∏ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a},
              allocatedLongJetOutputScale B U basis S (O := O) a : ℝ) : ℂ)
          ∂allocatedLongJetReference B U basis S O)‖ ≤
        C ^ Fintype.card (LayerSamplerAxis I n) *
          (ε + (2 * (Ro : ℝ)) ^ Fintype.card (UnselectedColumn select) *
            ((2 * (Ro : ℝ) + 2) ^ Fintype.card Q * ((Kp : ℝ) + Ki) * mesh)) := by
  obtain ⟨δ, hδ, hδ1, hδeq, ht, ht1, hcompare⟩ := exists_allocated_proxy_l1_comparison
    (G := G) (α := α) (O := O) B ψ hψ hrange hzero hone A T hLip hTransition hε
  refine ⟨δ, hδ, hδ1, hδeq, ht, ht1, ?_⟩
  intro J _ U basis R hR σ hσ hσt S x u rows hrows hcard block s hA
    M hM hi P hP hMP hRP hRi hσi hcount modulus residue mesh C hmesh0 hmesh1 hmesh hC hm
  dsimp only
  intro φ hφ hφb
  have hσ1 : ∀ j, σ j ≤ 1 := fun j => (hσt j).trans ht1
  have hL1 := (hcompare U basis hR hσ hσt S x u rows hrows hcard block s hA).1
  have hp := allocatedContinuousLongJetProxy_output_bounds B U basis hR hσ S x rows s hA
    hM hi hP hMP hRP hRi hσi hcount u hσ1
  have hip := physicalActiveProfileIdeal_probability (G := G) (B := B) (G × Option α)
    hLayer (allocatedGridAxis (I := I) U basis S.value) (fun a => rows a.val.1)
    (fun a => R a.1) (fun a => hR a.1) δ hδ
  have hpp := allocatedContinuousLongJetProxy_probability B U basis hR hσ S x u rows s hA hσ1
  have hil := physicalActiveProfileIdeal_lipschitz (G := G) (B := B) (G × Option α)
    hLayer (allocatedGridAxis (I := I) U basis S.value) (fun a => rows a.val.1)
    (fun a => R a.1) (fun a => hR a.1) δ hδ ⟨Real.exp P, (Real.exp_pos P).le⟩ (fun a => hRi a.1)
  let Ro := Real.toNNReal (max (Real.exp (allocatedJetSupportLog (G := G) B α O P))
    (Real.exp P * (partitionedIdealRadius α m + 1)))
  have hRoP : Real.exp (allocatedJetSupportLog (G := G) B α O P) ≤ (Ro : ℝ) :=
    (le_max_left _ _).trans (Real.le_coe_toNNReal _)
  have hRoI : Real.exp P * (partitionedIdealRadius α m + 1) ≤ (Ro : ℝ) :=
    (le_max_right _ _).trans (Real.le_coe_toNNReal _)
  have hib := physicalActiveProfileIdeal_bound (G := G) (B := B) (G × Option α)
    hLayer (allocatedGridAxis (I := I) U basis S.value) (fun a => rows a.val.1)
    (fun a => R a.1) (fun a => hR a.1) δ hδ
  simp_rw [allocatedLongJetProxy_continuous]
  apply allocatedLongReference_test_comparison B U basis S x rows modulus residue
    (Cf := (Real.exp (allocatedDensityLog (G := G) B α O P)) ^ Fintype.card (LayerSamplerAxis I n))
    _ _ Ro hp.2 hil
    (fun v hv => allocatedContinuousLongJetProxy_zero_off_ball B U basis hR hσ S x rows s hA
      hM hi hP hMP hRP hRi hσi hcount u hσ1 v (hRoP.trans_lt hv))
    (fun v hv => physicalActiveProfileIdeal_zero_outside (G := G) (B := B) (G × Option α)
      hLayer (allocatedGridAxis (I := I) U basis S.value) (fun a => rows a.val.1)
      (fun a => R a.1) (fun a => hR a.1)
      (fun a => Nat.succ_le_of_lt a.1.isLt) δ hδ hδ1
      ⟨Real.exp P, (Real.exp_pos P).le⟩ (fun a => hRP a.1) v (hRoI.trans_lt hv))
    (by positivity)
    (mul_nonneg (inv_nonneg.mpr (Finset.prod_nonneg (fun q _ => (hR q.1.val.1).le)))
      (NNReal.coe_nonneg _))
    (fun v => by rw [abs_of_nonneg (hp.1 v).1]; exact (hp.1 v).2) hib
    (hpp.2.1.sub hip.2.1) _ hmesh0 hmesh1 hmesh hC hm φ hφ hφb
  simpa only [abs_sub_comm] using hL1

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped ContDiff NNReal Classical BigOperators

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)] [∀ j, Nonempty (O j)]

local notation "hLayer" => layerSamplerDegree I n

theorem exists_allocated_actual_profile_control
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧
      (δ : ℝ) = booleanRegularizationRadius (B := B)
        (O := fun a : LayerSamplerAxis I n => O a.1) (α := α) hLayer
        (unitProfilePrincipalSize (B := B)) (fun d => 2 * unitProfilePrincipalSize (B := B) d)
        A T (ε / 2) ∧
      let t := booleanMassPerturbationScale (B := B)
        (O := fun a : LayerSamplerAxis I n => O a.1) (α := α)
        ((G × Option α) ⊕ (Σ d, SamplerCoefficientSlot G B hLayer d)) hLayer
        (unitProfilePrincipalSize (B := B)) (fun d => 2 * unitProfilePrincipalSize (B := B) d)
        A T m 1 (ε / 2)
      0 < t ∧ t ≤ 1 ∧
      ∀ {J : Fin m → Type*} [∀ j, Fintype (J j)]
        (U : ∀ j, Submodule ℝ (J j → ℝ))
        (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
        {R : Fin m → ℝ} (hR : ∀ j, 0 < R j)
        {σ : Fin m → ℝ} (_hσ : ∀ j, 0 < σ j) (_hσt : ∀ j, σ j ≤ t)
        (S : LayerSamplerScale (G := G) B U basis R σ)
        (x : G → IntegerScalarCubeBox α S.value)
        (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
          (allocatedPrincipalSides B U basis S))
        (rows : ∀ j, O j → Finset α)
        (_hrows : ∀ j, Function.Injective (rows j))
        (_hcard : ∀ j o, (rows j o).card ≤ j.val + 1)
        (_block : ∀ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a}, O a.val.1 ↪ B a.val)
        (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
        (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0)
        {M : ℕ} (_hM : 0 < M)
        (_hi : ∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val + 1) (rows j) (s j) (hA j) (1 / (M : ℝ)))
        {P : ℝ} (_hP : 0 ≤ P) (_hMP : (M : ℝ) ≤ Real.exp P)
        (_hRP : ∀ j, R j ≤ Real.exp P) (_hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
        (_hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
        (_hcount : ∀ j : Fin m, (Fintype.card
          (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp P)
        {mesh : ℝ} (_hmesh0 : 0 ≤ mesh) (_hmesh1 : mesh ≤ 1)
        (_hmesh : 1 / (S.value : ℝ) ^ (layerTailDegree m + 1) ≤ mesh),
      let ideal := physicalActiveProfileIdeal (G := G) (B := B) (G × Option α) hLayer
        (allocatedGridAxis (I := I) U basis S.value) (fun a => rows a.val.1)
        (fun a => R a.1) (fun a => hR a.1) δ
      let Q := {q : (Σ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a}, O a.val.1) //
        allocatedLongIntegerCoordinate B U basis S q}
      let select := allocatedLongIntegerSelect B U basis S (O := O)
      let bound : ℝ≥0 := ⟨Real.exp (allocatedDensityLog (G := G) B α O P), (Real.exp_pos _).le⟩
      let Kp : ℝ≥0 := (Fintype.card (LayerSamplerAxis I n) : ℝ≥0) * bound *
        bound ^ Fintype.card (LayerSamplerAxis I n)
      let Ki : ℝ≥0 := ‖(∏ q : (Σ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a}, O a.val.1),
        R q.1.val.1)⁻¹‖₊ *
        (affineProductProfileLip (Σ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a}, O a.val.1) δ *
          (NNReal.mk (Real.exp P) (Real.exp_pos P).le))
      let Ro := Real.toNNReal (max (Real.exp (allocatedJetSupportLog (G := G) B α O P))
        (Real.exp P * (partitionedIdealRadius α m + 1)))
      let proxy := allocatedContinuousLongJetProxy B U basis S x u rows s hA
      let Cp : ℝ≥0 := bound ^ Fintype.card (LayerSamplerAxis I n)
      let Ci : ℝ≥0 := ‖(∏ q : (Σ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a}, O a.val.1),
        R q.1.val.1)⁻¹‖₊ * δ⁻¹ ^ Fintype.card (Σ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a}, O a.val.1)
      LipschitzWith Kp proxy ∧ LipschitzWith Ki ideal ∧
        (∀ z, |proxy z| ≤ Cp) ∧ (∀ z, |ideal z| ≤ Ci) ∧
        Integrable (allocatedUnmaskedLongProfileDensity B U basis S (fun z => |proxy z - ideal z|))
          (allocatedLongJetReference B U basis S O) ∧
        (∫ z, allocatedUnmaskedLongProfileDensity B U basis S (fun v => |proxy v - ideal v|) z
          ∂allocatedLongJetReference B U basis S O) ≤
          ε + (2 * (Ro : ℝ)) ^ Fintype.card (UnselectedColumn select) *
            ((2 * (Ro : ℝ) + 2) ^ Fintype.card Q * ((Kp : ℝ) + Ki) * mesh) := by
  obtain ⟨δ, hδ, hδ1, hδeq, ht, ht1, hcompare⟩ := exists_allocated_proxy_l1_comparison
    (G := G) (α := α) (O := O) B ψ hψ hrange hzero hone A T hLip hTransition hε
  refine ⟨δ, hδ, hδ1, hδeq, ht, ht1, ?_⟩
  intro J _ U basis R hR σ hσ hσt S x u rows hrows hcard block s hA
    M hM hi P hP hMP hRP hRi hσi hcount mesh hmesh0 hmesh1 hmesh
  dsimp only
  have hσ1 : ∀ j, σ j ≤ 1 := fun j => (hσt j).trans ht1
  have hL1 := (hcompare U basis hR hσ hσt S x u rows hrows hcard block s hA).1
  have hp := allocatedContinuousLongJetProxy_output_bounds B U basis hR hσ S x rows s hA
    hM hi hP hMP hRP hRi hσi hcount u hσ1
  have hip := physicalActiveProfileIdeal_probability (G := G) (B := B) (G × Option α)
    hLayer (allocatedGridAxis (I := I) U basis S.value) (fun a => rows a.val.1)
    (fun a => R a.1) (fun a => hR a.1) δ hδ
  have hpp := allocatedContinuousLongJetProxy_probability B U basis hR hσ S x u rows s hA hσ1
  have hil := physicalActiveProfileIdeal_lipschitz (G := G) (B := B) (G × Option α)
    hLayer (allocatedGridAxis (I := I) U basis S.value) (fun a => rows a.val.1)
    (fun a => R a.1) (fun a => hR a.1) δ hδ ⟨Real.exp P, (Real.exp_pos P).le⟩ (fun a => hRi a.1)
  let Ro := Real.toNNReal (max (Real.exp (allocatedJetSupportLog (G := G) B α O P))
    (Real.exp P * (partitionedIdealRadius α m + 1)))
  have hRoP : Real.exp (allocatedJetSupportLog (G := G) B α O P) ≤ (Ro : ℝ) :=
    (le_max_left _ _).trans (Real.le_coe_toNNReal _)
  have hRoI : Real.exp P * (partitionedIdealRadius α m + 1) ≤ (Ro : ℝ) :=
    (le_max_right _ _).trans (Real.le_coe_toNNReal _)
  have hib := physicalActiveProfileIdeal_bound (G := G) (B := B) (G × Option α)
    hLayer (allocatedGridAxis (I := I) U basis S.value) (fun a => rows a.val.1)
    (fun a => R a.1) (fun a => hR a.1) δ hδ
  have hps : ∀ v, (Ro : ℝ) < ‖v‖ →
      allocatedContinuousLongJetProxy B U basis S x u rows s hA v = 0 := fun v hv =>
    allocatedContinuousLongJetProxy_zero_off_ball B U basis hR hσ S x rows s hA
      hM hi hP hMP hRP hRi hσi hcount u hσ1 v (hRoP.trans_lt hv)
  have his : ∀ v, (Ro : ℝ) < ‖v‖ →
      physicalActiveProfileIdeal (G := G) (B := B) (G × Option α) hLayer
        (allocatedGridAxis (I := I) U basis S.value) (fun a => rows a.val.1)
        (fun a => R a.1) (fun a => hR a.1) δ v = 0 := fun v hv =>
    physicalActiveProfileIdeal_zero_outside (G := G) (B := B) (G × Option α)
      hLayer (allocatedGridAxis (I := I) U basis S.value) (fun a => rows a.val.1)
      (fun a => R a.1) (fun a => hR a.1) (fun a => Nat.succ_le_of_lt a.1.isLt) δ hδ hδ1
      ⟨Real.exp P, (Real.exp_pos P).le⟩ (fun a => hRP a.1) v (hRoI.trans_lt hv)
  have hpb : ∀ v, |allocatedContinuousLongJetProxy B U basis S x u rows s hA v| ≤
      (Real.exp (allocatedDensityLog (G := G) B α O P)) ^ Fintype.card (LayerSamplerAxis I n) := by
    intro v
    rw [abs_of_nonneg (hp.1 v).1]
    exact (hp.1 v).2
  have hdiffi := allocatedUnmaskedLongProfileDensity_integrable B U basis S
    (fun z => |allocatedContinuousLongJetProxy B U basis S x u rows s hA z -
      physicalActiveProfileIdeal (G := G) (B := B) (G × Option α) hLayer
        (allocatedGridAxis (I := I) U basis S.value) (fun a => rows a.val.1)
        (fun a => R a.1) (fun a => hR a.1) δ z|)
    (hp.2.continuous.measurable.sub hil.continuous.measurable).abs Ro.coe_nonneg
    (fun z hz => by rw [hps z hz, his z hz, sub_self, abs_zero])
    (fun z => by rw [abs_abs]; exact (abs_sub _ _).trans (add_le_add (hpb z) (hib z)))
  refine ⟨hp.2, hil, ?_, ?_, hdiffi, ?_⟩
  · intro z
    change |allocatedContinuousLongJetProxy B U basis S x u rows s hA z| ≤
      (Real.exp (allocatedDensityLog (G := G) B α O P)) ^ Fintype.card (LayerSamplerAxis I n)
    exact hpb z
  · intro z
    have hnonneg : 0 ≤ (∏ q : (Σ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a}, O a.val.1),
        R q.1.val.1)⁻¹ := inv_nonneg.mpr (Finset.prod_nonneg (fun q _ => (hR q.1.val.1).le))
    simp only [NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact hib z
  · apply allocatedUnmaskedLongProfile_l1 B U basis S _ _ Ro hp.2 hil hps his
      hpb hib (hpp.2.1.sub hip.2.1) _ hmesh0 hmesh1 hmesh
    simpa only [abs_sub_comm] using hL1

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedPhysicalLongBoxVolume
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical ENNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (O : Fin m → Type*) [∀ j, Fintype (O j)]

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "reference" => allocatedLongJetReference B U b S O
local notation "output" => (Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a)))

noncomputable def allocatedPhysicalLongJetRowBox (T : ℝ) :
    ∀ a : {a // ¬grid a}, Set (CoefficientJetAxisRow O a.val)
  | ⟨⟨j, .inl _⟩, _⟩ => (Metric.closedBall (0 : O j → ℝ) (T * R j) : Set (O j → ℝ))
  | ⟨⟨j, .inr i⟩, _⟩ =>
      (rectangularWeightIndices (fun _ => 0)
        (fun _ : O j => R j * (basisAxisScale (b j) i : ℝ)) T : Set (O j → ℤ))

noncomputable def allocatedPhysicalLongJetBox (T : ℝ) : Set (AllocatedLongJetRows B U b S O) :=
  Set.univ.pi (allocatedPhysicalLongJetRowBox B U b S O T)

theorem allocatedPhysicalLongJetRowBox_measurable (T : ℝ) (a : {a // ¬grid a}) :
    MeasurableSet (allocatedPhysicalLongJetRowBox B U b S O T a) := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · change MeasurableSet (Metric.closedBall (0 : O j → ℝ) (T * R j))
    exact measurableSet_closedBall
  · change MeasurableSet (↑(rectangularWeightIndices (fun _ => 0)
      (fun _ : O j => R j * (basisAxisScale (b j) i : ℝ)) T) : Set (O j → ℤ))
    exact Finset.measurableSet _

theorem allocatedPhysicalLongJetBox_measurable (T : ℝ) :
    MeasurableSet (allocatedPhysicalLongJetBox B U b S O T) :=
  MeasurableSet.univ_pi (allocatedPhysicalLongJetRowBox_measurable B U b S O T)

theorem allocatedPhysicalLongJetRowBox_measure_lt_top (T : ℝ) (a : {a // ¬grid a}) :
    coefficientJetAxisReference O a.val (allocatedPhysicalLongJetRowBox B U b S O T a) < ∞ := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · change MeasureTheory.volume (Metric.closedBall (0 : O j → ℝ) (T * R j)) < ∞
    exact (isCompact_closedBall (0 : O j → ℝ) (T * R j)).measure_lt_top
  · change Measure.count (↑(rectangularWeightIndices (fun _ => 0)
      (fun _ : O j => R j * (basisAxisScale (b j) i : ℝ)) T) : Set (O j → ℤ)) < ∞
    rw [Measure.count_apply_finset]
    simp

theorem allocatedPhysicalLongJetBox_measure_lt_top (T : ℝ) :
    reference (allocatedPhysicalLongJetBox B U b S O T) < ∞ := by
  unfold allocatedLongJetReference allocatedPhysicalLongJetBox
  rw [Measure.pi_pi]
  exact ENNReal.prod_lt_top (fun a _ => allocatedPhysicalLongJetRowBox_measure_lt_top B U b S O T a)

theorem allocatedPhysicalLongJetBox_of_normalizedCoordinates
    (hR : ∀ j, 0 < R j) {T : ℝ} (hT : 0 ≤ T)
    (z : AllocatedLongJetRows B U b S O)
    (hz : ‖fun q : output => allocatedLongJetRealCoordinates B U b S z q / R q.1.val.1‖ ≤ T) :
    z ∈ allocatedPhysicalLongJetBox B U b S O T := by
  apply Set.mem_univ_pi.mpr
  intro a
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · change ‖(fun o : O j => z ⟨⟨j, .inl i⟩, ha⟩ o) - 0‖ ≤ T * R j
    rw [sub_zero]
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hT (hR j).le)).mpr
    intro o
    have ho : |z ⟨⟨j, .inl i⟩, ha⟩ o / R j| ≤ T :=
      (norm_le_pi_norm (fun q : output => allocatedLongJetRealCoordinates B U b S z q / R q.1.val.1)
        ⟨⟨⟨j, .inl i⟩, ha⟩, o⟩).trans hz
    rw [abs_div, abs_of_pos (hR j)] at ho
    exact (div_le_iff₀ (hR j)).mp ho
  · change z ⟨⟨j, .inr i⟩, ha⟩ ∈ rectangularWeightIndices (fun _ => 0)
      (fun _ : O j => R j * (basisAxisScale (b j) i : ℝ)) T
    apply Fintype.mem_piFinset.mpr
    intro o
    have ho : |((z ⟨⟨j, .inr i⟩, ha⟩ o : ℝ) / (basisAxisScale (b j) i : ℝ)) / R j| ≤ T :=
      (norm_le_pi_norm (fun q : output => allocatedLongJetRealCoordinates B U b S z q / R q.1.val.1)
        ⟨⟨⟨j, .inr i⟩, ha⟩, o⟩).trans hz
    rw [div_div] at ho
    have hh : (0 : ℝ) < basisAxisScale (b j) i := Nat.cast_pos.mpr (basisAxisScale_pos (b j) i)
    obtain ⟨hlo, hhi⟩ := abs_le.mp ho
    have hlo' := (le_div_iff₀ (mul_pos hh (hR j))).mp hlo
    have hhi' := (div_le_iff₀ (mul_pos hh (hR j))).mp hhi
    apply Finset.mem_Icc.mpr
    exact ⟨Int.ceil_le.mpr (by nlinarith), Int.le_floor.mpr (by nlinarith)⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical ENNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (O : Fin m → Type*) [∀ j, Fintype (O j)]

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "reference" => allocatedLongJetReference B U b S O
local notation "output" => (Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a)))

theorem allocatedActiveIntegerPhysicalScale_one_le
    (hR : ∀ j, 0 < R j) (hσ1 : ∀ j, σ j ≤ 1)
    (j : Fin m) (i : Fin (n j)) (ha : ¬grid ⟨j, .inr i⟩) :
    1 ≤ R j * (basisAxisScale (b j) i : ℝ) := by
  have h := allocatedEnormous_constant_width B U b hR S j i (hσ1 j) (Nat.lt_of_not_ge ha)
  have hp : (1 : ℝ) ≤ probabilityProfileLipschitz := probabilityProfileLipschitz_one_le
  nlinarith

theorem allocatedPhysicalLongJetRowBox_measure_bound
    (hR : ∀ j, 0 < R j) (hσ1 : ∀ j, σ j ≤ 1)
    {T : ℝ} (hT : 0 ≤ T) (a : {a // ¬grid a}) :
    (coefficientJetAxisReference O a.val).real (allocatedPhysicalLongJetRowBox B U b S O T a) ≤
      (2 * T + 1) ^ Fintype.card (O a.val.1) * (R a.val.1) ^ Fintype.card (O a.val.1) *
        allocatedLongJetOutputScale B U b S (O := O) a := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · have hRj : 0 < R j := hR j
    change MeasureTheory.volume.real (Metric.closedBall (0 : O j → ℝ) (T * R j)) ≤
      (2 * T + 1) ^ Fintype.card (O j) * (R j) ^ Fintype.card (O j) * 1
    rw [mul_one, measureReal_def, Real.volume_pi_closedBall 0 (mul_nonneg hT (hR j).le),
      ENNReal.toReal_ofReal (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [hR j]) _
  · change (Measure.count : Measure (O j → ℤ)).real
      (↑(rectangularWeightIndices (fun _ => 0)
        (fun _ : O j => R j * (basisAxisScale (b j) i : ℝ)) T) : Set (O j → ℤ)) ≤
      (2 * T + 1) ^ Fintype.card (O j) * (R j) ^ Fintype.card (O j) *
        (basisAxisScale (b j) i : ℝ) ^ Fintype.card (O j)
    rw [measureReal_def, Measure.count_apply_finset, ENNReal.toReal_natCast]
    have hscale := allocatedActiveIntegerPhysicalScale_one_le B U b S hR hσ1 j i ha
    simpa only [Finset.prod_const, Finset.card_univ, mul_pow, mul_assoc] using
      rectangularWeightIndices_card_le (fun _ : O j => 0)
        (fun _ => R j * (basisAxisScale (b j) i : ℝ)) (fun _ => hscale) hT

theorem allocatedPhysicalLongJetBox_measure_bound
    (hR : ∀ j, 0 < R j) (hσ1 : ∀ j, σ j ≤ 1) {T : ℝ} (hT : 0 ≤ T) :
    (reference).real (allocatedPhysicalLongJetBox B U b S O T) ≤
      (2 * T + 1) ^ Fintype.card (Σ a : LayerSamplerAxis I n, O a.1) *
        (∏ q : output, R q.1.val.1) *
        ∏ a, allocatedLongJetOutputScale B U b S (O := O) a := by
  have hc : Fintype.card output ≤ Fintype.card (Σ a : LayerSamplerAxis I n, O a.1) := by
    apply Fintype.card_le_of_injective
      (fun q : output => (⟨q.1.val, q.2⟩ : Σ a : LayerSamplerAxis I n, O a.1))
    rintro ⟨⟨a, ha⟩, x⟩ ⟨⟨b, hb⟩, y⟩ h
    cases h
    rfl
  have hs : (∑ a : {a // ¬grid a}, Fintype.card (O a.val.1)) ≤
      Fintype.card (Σ a : LayerSamplerAxis I n, O a.1) := by
    simpa only [Fintype.card_sigma] using hc
  have hprod : (∏ a : {a // ¬grid a}, (R a.val.1) ^ Fintype.card (O a.val.1)) =
      ∏ q : output, R q.1.val.1 := by
    rw [Fintype.prod_sigma]
    simp only [Finset.prod_const, Finset.card_univ]
  calc
    _ = ∏ a : {a // ¬grid a},
        (coefficientJetAxisReference O a.val).real (allocatedPhysicalLongJetRowBox B U b S O T a) := by
      simp only [measureReal_def, allocatedLongJetReference, allocatedPhysicalLongJetBox,
        Measure.pi_pi, ENNReal.toReal_prod]
    _ ≤ ∏ a : {a // ¬grid a}, ((2 * T + 1) ^ Fintype.card (O a.val.1) *
        (R a.val.1) ^ Fintype.card (O a.val.1) * allocatedLongJetOutputScale B U b S (O := O) a) :=
      Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg)
        (fun a _ => allocatedPhysicalLongJetRowBox_measure_bound B U b S O hR hσ1 hT a)
    _ = (2 * T + 1) ^ (∑ a : {a // ¬grid a}, Fintype.card (O a.val.1)) *
        (∏ q : output, R q.1.val.1) * ∏ a, allocatedLongJetOutputScale B U b S (O := O) a := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hprod]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hs)
        (Finset.prod_nonneg (fun q _ => (hR q.1.val.1).le)))
      (Finset.prod_nonneg (fun a _ => (allocatedLongJetOutputScale_pos B U b S a).le))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CoefficientDeckMaskedIntegral
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule MeasureTheory
open scoped Classical

variable {K : Type*} [Fintype K] {m : ℕ} {J I B : Fin m → Type*}
variable [∀ j, Fintype (J j)] [∀ j, Fintype (I j)] [∀ j, Fintype (B j)] {n : Fin m → ℕ}
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (bW : ∀ j, Basis (B j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable [CompactSpace (CoefficientTorus (K := K) U)]
variable [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
variable (μ : Measure (CoefficientTorus (K := K) U))

theorem CoefficientDeckDensityLaw.masked_integral
    (source : Measure (CoefficientSamplerArrays (K := K) I n))
    (density : CoefficientTorus (K := K) U → ℝ) (d : ℕ) [NeZero d]
    (hlaw : CoefficientDeckDensityLaw U bW b hb o μ source density d)
    (hdensity : Measurable density)
    (A : CoefficientTorus (K := K) U → ℝ) (hA : Measurable A)
    (hA0 : ∀ y, 0 ≤ A y)
    (hAD : ∀ y, A y ≤ density (quotientIntegerCover (coefficientIntegerLattice (K := K) U) d y))
    (f : CoefficientSamplerArrays (K := K) I n × CoefficientDeckResidues (K := K) B d → ℝ)
    (hmask : ∀ᵐ p ∂source.prod (PMF.uniformOnFinite
      (CoefficientDeckResidues (K := K) B d)).toMeasure,
      A (canonicalCoefficientDeckSample U bW b hb o d (NeZero.pos d) p.1 p.2) =
        f p * density (quotientIntegerCover (coefficientIntegerLattice (K := K) U) d
          (canonicalCoefficientDeckSample U bW b hb o d (NeZero.pos d) p.1 p.2))) :
    (∫ y, A y ∂μ) = ∫ p, f p ∂source.prod
      (PMF.uniformOnFinite (CoefficientDeckResidues (K := K) B d)).toMeasure := by
  exact maskedDensity_integral_of_sample_law
    (source.prod (PMF.uniformOnFinite (CoefficientDeckResidues (K := K) B d)).toMeasure) μ
    (fun p => canonicalCoefficientDeckSample U bW b hb o d (NeZero.pos d) p.1 p.2)
    (canonicalCoefficientDeckSample_measurable U bW b hb o d)
    (fun y => density (quotientIntegerCover (coefficientIntegerLattice (K := K) U) d y)) A
    (hdensity.comp (quotientIntegerCover_continuous _ d).measurable) hA hA0 hAD hlaw f hmask

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedFiniteProxyRegularity
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0)
variable {M : ℕ} (hM : 0 < M)
variable (hi : ∀ j : Fin m,
  fixedKernelInverseBound S.positive x (j.val + 1) (rows j) (s j) (hA j) (1 / (M : ℝ)))
variable {P : ℝ} (hP : 0 ≤ P) (hMP : (M : ℝ) ≤ Real.exp P)
variable (hRP : ∀ j, R j ≤ Real.exp P) (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
variable (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
variable (hcount : ∀ j : Fin m, (Fintype.card
  (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp P)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "bound" => NNReal.mk (Real.exp (allocatedDensityLog (G := G) B α O P))
  (le_of_lt (Real.exp_pos _))
local notation "cap" => bound ^ Fintype.card (LayerSamplerAxis I n)
local notation "lip" => (Fintype.card (LayerSamplerAxis I n) : ℝ≥0) * bound * cap

local notation "input" => PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n)
  (α := α) (fun a => ¬grid a)
local notation "output" => (Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a)))
local notation "radius" => Real.exp (allocatedJetSupportLog (G := G) B α O P)

include hR hσ hM hi hP hMP hRP hRi hσi hcount in
theorem allocatedFiniteLongJetDensity_regularity (hσ1 : ∀ j, σ j ≤ 1)
    {Ω : Type*} [Fintype Ω] (weights : FiniteProbabilityWeights Ω) (F : Ω → (input → ℝ))
    (hF : ∀ v, weights.weight v ≠ 0 → ‖F v‖ ≤ 1) :
    let density := fun z : output → ℝ => weights.mean
      (fun v => allocatedNormalizedLongJetDensity B U basis S x u rows s hA (F v) z)
    (∀ z, |density z| ≤ cap) ∧ LipschitzWith lip density ∧
      (∀ z, radius < ‖z‖ → density z = 0) ∧ Integrable density := by
  intro density
  have hb (v) := allocatedNormalizedLongJetDensity_output_bounds B U basis hR hσ S x
    rows s hA hM hi hP hMP hRP hRi hσi hcount u hσ1 (F v)
  refine ⟨?_, weights.mean_lipschitz _ (fun v _ => (hb v).2), ?_, ?_⟩
  · intro z
    apply weights.abs_mean_le_on_support
    intro v _
    rw [abs_of_nonneg ((hb v).1 z).1]
    exact ((hb v).1 z).2
  · intro z hz
    apply Finset.sum_eq_zero
    intro v _
    by_cases hv : weights.weight v = 0
    · simp only [hv, zero_mul]
    · have he := allocatedNormalizedLongJetDensity_zero_off_ball B U basis hR hσ S x
        rows s hA hM hi hP hMP hRP hRi hσi hcount u hσ1 (F v) (hF v hv) z hz
      exact mul_eq_zero_of_right _ he
  · apply integrable_finsetSum
    intro v _
    exact ((allocatedNormalizedLongJetDensity_probability B U basis hR hσ S x u
      rows s hA hσ1 (F v)).2.1).const_mul (weights.weight v)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.PartitionedSlicedDensityComparison
noncomputable section
namespace OAI

section

namespace Erdos3
open MeasureTheory
open scoped NNReal

theorem conditionalRegularizedDensity_translate_test {W X I : Type*}
    [MeasurableSpace W] [MeasurableSpace X] [Fintype I]
    (μ : Measure W) (ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (U : W × X → I → ℝ) (hU : Measurable U) (b : W → I → ℝ) (hb : Measurable b)
    (ρ : ℝ≥0) (hρ : 0 < ρ) (φ : W × (I → ℝ) → ℝ) (hφ : Measurable φ)
    (hbound : ∀ p, ‖φ p‖ ≤ 1) :
    (∫ p, regularizedImageDensity ν (fun x => b p.1 + U (p.1, x)) ρ p.2 * φ p ∂μ.prod volume) =
      ∫ p, regularizedImageDensity ν (fun x => U (p.1, x)) ρ p.2 * φ (p.1, b p.1 + p.2)
        ∂μ.prod volume := by
  have hshift : Measurable (fun p : W × X => b p.1 + U p) := (hb.comp measurable_fst).add hU
  have hD := conditionalRegularizedDensity_measurable ν U hU ρ
  have hDshift := conditionalRegularizedDensity_measurable ν _ hshift ρ
  have hprob (w) := regularizedImageDensity_probability ν (fun x => U (w, x))
    (hU.comp (measurable_const.prodMk measurable_id)) ρ hρ
  have hprobshift (w) := regularizedImageDensity_probability ν (fun x => b w + U (w, x))
    (hshift.comp (measurable_const.prodMk measurable_id)) ρ hρ
  have hi := (densityMixture_joint_integrable μ volume _ hDshift
    (Filter.Eventually.of_forall hprobshift)).mul_bdd hφ.aestronglyMeasurable
    (Filter.Eventually.of_forall hbound)
  have htest : Measurable (fun p : W × (I → ℝ) => φ (p.1, b p.1 + p.2)) :=
    hφ.comp (measurable_fst.prodMk ((hb.comp measurable_fst).add measurable_snd))
  have hj := (densityMixture_joint_integrable μ volume _ hD
    (Filter.Eventually.of_forall hprob)).mul_bdd htest.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun p => hbound (p.1, b p.1 + p.2)))
  dsimp only [Function.uncurry] at hi hj
  rw [integral_prod _ hi, integral_prod _ hj]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun w => regularizedImageDensity_translate_test ν _
    (hU.comp (measurable_const.prodMk measurable_id)) ρ hρ (b w) (fun y => φ (w, y))
    (hφ.comp (measurable_const.prodMk measurable_id)))

end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators ContDiff NNReal Classical

theorem exists_partitioned_sliced_density_comparison_with_scales
    {Ω D G Z α : Type*} [MeasurableSpace Ω]
    [Fintype D] [Fintype G] [Fintype Z] [Fintype α] [DecidableEq α]
    {B : D → Type*} [∀ d, Fintype (B d)]
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (P : D → Prop) [DecidablePred P]
    (extra : G → Option α → Z)
    {O : {d // ¬P d} → Type*} [∀ d, Fintype (O d)] [∀ d, Nonempty (O d)]
    (sets : ∀ d, O d → Finset α) (hsets : ∀ d, Function.Injective (sets d))
    (hcard : ∀ d o, (sets d o).card ≤ h d.val)
    (block : ∀ d, O d → B d.val) (hblock : ∀ d, Function.Injective (block d))
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    {degree : ℕ} (hdegree : ∀ d, h d ≤ degree)
    {δ E : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) (hE : 0 < E) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ ρ ≤ 1 ∧
    (ρ : ℝ) = partitionedAffineSourceRadius (B := B) (O := O) (α := α) h P A T δ E ∧
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
    t = partitionedAffineSourceTolerance (G := G) (Z := Z) (B := B) (O := O) (α := α)
      h P A T degree δ E ∧
    ∀ (z : Ω → PartitionedProfileNoiseIndex G Z α B h P → ℝ),
    (∀ j, Measurable (fun a => z a j)) →
    ∀ (center width : Ω → PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ),
    (∀ i, Measurable (fun a => center a i)) → (∀ i, Measurable (fun a => width a i)) →
    ∀ μ : Measure Ω, IsProbabilityMeasure μ →
    (∀ᵐ a ∂μ, (∀ j, |z a j| ≤ 1) ∧ (∀ i, δ ≤ |width a i|) ∧
      (∀ i, |center a i| + |width a i| ≤ 1)) →
    ∀ (R : D → ℝ) (f : Ω × ((Σ d, O d) → ℝ) → ℝ),
    Measurable f → (∀ p, ‖f p‖ ≤ 1) →
    let slice := fun a x i => center a i + width a i * x i
    let ideal := fun a => partitionedSlicedRegularizedIdeal h P sets ρ (center a) (width a) (z a)
    let post := fun (y : (Σ d, O d) → ℝ) o => R o.1.val * y o
    |(∫ p, ideal p.1 p.2 * f (p.1, post p.2) ∂μ.prod volume) -
      ∫ p, f (p.1, partitionedAllocatedProfileJet h P extra sets R t (z p.1) (slice p.1 p.2))
        ∂μ.prod (jointBooleanSource (B := fun d : {d // ¬P d} => B d.val) (α := α) (fun d => h d.val))| ≤ E := by
  classical
  obtain ⟨ρ, hρ, hρone, hρeq, t, ht, htone, hteq, hs⟩ := exists_partitioned_sliced_profile_comparison_with_scales
    (Ω := Ω) h hh P extra sets hsets hcard block hblock ψ hψ hrange hzero hone A T hLip hTransition
    hdegree hδ hδone hE
  refine ⟨ρ, hρ, hρone, hρeq, t, ht, htone, hteq, ?_⟩
  intro z hz center width hb hw μ hμ hgood R f hf hbound slice ideal post
  let : IsProbabilityMeasure μ := hμ
  let source := jointBooleanSource (B := fun d : {d // ¬P d} => B d.val) (α := α) (fun d => h d.val)
  let U := fun p : Ω ×
    (PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ) =>
      jointBooleanSampler (fun d : {d // ¬P d} => h d.val)
        (partitionedProfilePrincipal h P (unitProfilePrincipalSize (B := B)) (z p.1)) sets (slice p.1 p.2)
  have hc (d : {d // ¬P d}) (b : B d.val) : Measurable (fun a =>
      partitionedProfilePrincipal h P (unitProfilePrincipalSize (B := B)) (z a) d b) := by
    dsimp [partitionedProfilePrincipal]
    exact measurable_const.add (measurable_const.mul (hz _))
  have hU : Measurable U := jointBooleanSampler_measurable_comp
    (Ω := Ω × (PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ))
    (fun d : {d // ¬P d} => h d.val) sets _ (fun d b => (hc d b).comp measurable_fst)
    (fun p => slice p.1 p.2) (fun i => ((hb i).comp measurable_fst).add
      (((hw i).comp measurable_fst).mul ((measurable_pi_apply i).comp measurable_snd)))
  let b := fun a => booleanConstantJet sets (partitionedProfileConstant h P (fun _ => 1 / 4) (z a))
  have hbm : Measurable b := by
    apply booleanConstantJet_measurable_comp
    intro d
    exact measurable_const.mul (hz _)
  let φ := fun p : Ω × ((Σ d, O d) → ℝ) => f (p.1, post p.2)
  have hφ : Measurable φ := hf.comp (measurable_fst.prodMk (Measurable.of_eval
    (fun o => measurable_const.mul ((measurable_pi_apply o).comp measurable_snd))))
  have heq := conditionalRegularizedDensity_translate_test μ source U hU b hbm ρ hρ φ hφ
    (fun p => hbound (p.1, post p.2))
  have he := hs z hz center width hb hw μ hμ hgood R f hf hbound
  dsimp only at he
  change (∫ p, ideal p.1 p.2 * f (p.1, post p.2) ∂μ.prod volume) =
    (∫ p, regularizedImageDensity source (fun x => U (p.1, x)) ρ p.2 *
      f (p.1, fun o => R o.1.val * (b p.1 o + p.2 o)) ∂μ.prod volume) at heq
  rw [heq]
  exact he

theorem exists_partitioned_sliced_density_comparison
    {Ω D G Z α : Type*} [MeasurableSpace Ω]
    [Fintype D] [Fintype G] [Fintype Z] [Fintype α] [DecidableEq α]
    {B : D → Type*} [∀ d, Fintype (B d)]
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (P : D → Prop) [DecidablePred P]
    (extra : G → Option α → Z)
    {O : {d // ¬P d} → Type*} [∀ d, Fintype (O d)] [∀ d, Nonempty (O d)]
    (sets : ∀ d, O d → Finset α) (hsets : ∀ d, Function.Injective (sets d))
    (hcard : ∀ d o, (sets d o).card ≤ h d.val)
    (block : ∀ d, O d → B d.val) (hblock : ∀ d, Function.Injective (block d))
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    {degree : ℕ} (hdegree : ∀ d, h d ≤ degree)
    {δ E : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) (hE : 0 < E) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ ρ ≤ 1 ∧ ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
    ∀ (z : Ω → PartitionedProfileNoiseIndex G Z α B h P → ℝ),
    (∀ j, Measurable (fun a => z a j)) →
    ∀ (center width : Ω → PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ),
    (∀ i, Measurable (fun a => center a i)) → (∀ i, Measurable (fun a => width a i)) →
    ∀ μ : Measure Ω, IsProbabilityMeasure μ →
    (∀ᵐ a ∂μ, (∀ j, |z a j| ≤ 1) ∧ (∀ i, δ ≤ |width a i|) ∧
      (∀ i, |center a i| + |width a i| ≤ 1)) →
    ∀ (R : D → ℝ) (f : Ω × ((Σ d, O d) → ℝ) → ℝ),
    Measurable f → (∀ p, ‖f p‖ ≤ 1) →
    let slice := fun a x i => center a i + width a i * x i
    let ideal := fun a => partitionedSlicedRegularizedIdeal h P sets ρ (center a) (width a) (z a)
    let post := fun (y : (Σ d, O d) → ℝ) o => R o.1.val * y o
    |(∫ p, ideal p.1 p.2 * f (p.1, post p.2) ∂μ.prod volume) -
      ∫ p, f (p.1, partitionedAllocatedProfileJet h P extra sets R t (z p.1) (slice p.1 p.2))
        ∂μ.prod (jointBooleanSource (B := fun d : {d // ¬P d} => B d.val) (α := α) (fun d => h d.val))| ≤ E := by
  obtain ⟨ρ, hρ, hρone, _, t, ht, htone, _, hs⟩ :=
    exists_partitioned_sliced_density_comparison_with_scales (Ω := Ω)
      h hh P extra sets hsets hcard block hblock ψ hψ hrange hzero hone A T hLip hTransition
      hdegree hδ hδone hE
  exact ⟨ρ, hρ, hρone, t, ht, htone, hs⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ActiveTailSlicedProfileComparison
noncomputable section
namespace OAI

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators ContDiff NNReal Classical

theorem exists_active_tail_sliced_profile_comparison_with_scales
    {W D G Z α : Type*} [MeasurableSpace W]
    [Fintype D] [Fintype G] [Fintype Z] [Fintype α] [DecidableEq α]
    {B : D → Type*} [∀ d, Fintype (B d)]
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (P : D → Prop) [DecidablePred P]
    (extra : G → Option α → Z)
    {O : {d // ¬P d} → Type*} [∀ d, Fintype (O d)] [∀ d, Nonempty (O d)]
    (sets : ∀ d, O d → Finset α) (hsets : ∀ d, Function.Injective (sets d))
    (hcard : ∀ d o, (sets d o).card ≤ h d.val)
    (block : ∀ d, O d → B d.val) (hblock : ∀ d, Function.Injective (block d))
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    {degree : ℕ} (hdegree : ∀ d, h d ≤ degree)
    {δ E : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) (hE : 0 < E) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ ρ ≤ 1 ∧
    (ρ : ℝ) = partitionedAffineSourceRadius (B := B) (O := O) (α := α) h P A T δ E ∧
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
    t = partitionedAffineSourceTolerance (G := G) (Z := Z) (B := B) (O := O) (α := α)
      h P A T degree δ E ∧
    ∀ τ : D → ℝ, (∀ d, |τ d| ≤ 1) →
    ∀ z : W → PartitionedProfileNoiseIndex G Z α B h P → ℝ,
    (∀ j, Measurable (fun a => z a j)) →
    ∀ (center width : PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ),
    (∀ i, δ ≤ |width i|) → (∀ i, |center i| + |width i| ≤ 1) →
    ∀ μ : Measure W, IsProbabilityMeasure μ → (∀ᵐ a ∂μ, ∀ j, |z a j| ≤ 1) →
    ∀ (R : D → ℝ) (f : W × ((Σ d, O d) → ℝ) → ℝ),
    Measurable f → (∀ p, ‖f p‖ ≤ 1) →
    |(∫ p, activeAveragedSlicedProfileIdeal (G := G) (B := B) Z h P sets ρ center width p.2 *
        f (p.1, fun o => R o.1.val * p.2 o) ∂μ.prod volume) -
      ∫ p, f (p.1.1, partitionedAllocatedProfileJet h P extra sets R t
          (profileNoiseWithActive h P (z p.1.1) (activeTailRescale h P τ p.1.2))
          (fun i => center i + width i * p.2 i))
        ∂(μ.prod (unitCoefficientSource (ActiveProfileCoefficientIndex G B h P))).prod
          (jointBooleanSource (B := fun d : {d // ¬P d} => B d.val) (α := α) (fun d => h d.val))| ≤ E := by
  classical
  obtain ⟨ρ, hρ, hρone, hρeq, t, ht, htone, hteq, hs⟩ := exists_partitioned_sliced_density_comparison_with_scales
    (Ω := W × (ActiveProfileCoefficientIndex G B h P → ℝ))
    h hh P extra sets hsets hcard block hblock ψ hψ hrange hzero hone A T hLip hTransition
    hdegree hδ hδone hE
  refine ⟨ρ, hρ, hρone, hρeq, t, ht, htone, hteq, ?_⟩
  intro τ hτ z hz center width hwidth hcenter μ hμ hbox R f hf hbound
  let : IsProbabilityMeasure μ := hμ
  let ζ := fun p : W × (ActiveProfileCoefficientIndex G B h P → ℝ) =>
    profileNoiseWithActive h P (z p.1) (activeTailRescale h P τ p.2)
  have hζ (j : PartitionedProfileNoiseIndex G Z α B h P) : Measurable (fun p => ζ p j) :=
    profileNoiseWithActive_measurable h P
      (fun p : W × (ActiveProfileCoefficientIndex G B h P → ℝ) => z p.1)
      (fun p => activeTailRescale h P τ p.2)
      (fun i => (hz i).comp measurable_fst)
      (activeTailRescale_measurable_comp h P τ Prod.snd
        (fun i => (measurable_pi_apply i).comp measurable_snd)) j
  have hgood : ∀ᵐ p ∂μ.prod (unitCoefficientSource (ActiveProfileCoefficientIndex G B h P)),
      (∀ j, |ζ p j| ≤ 1) ∧ (∀ i, δ ≤ |width i|) ∧ (∀ i, |center i| + |width i| ≤ 1) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hbox,
      Measure.quasiMeasurePreserving_snd.ae
        (unitCoefficientSource_abs_le (ActiveProfileCoefficientIndex G B h P))] with p hp hr
    exact ⟨profileNoiseWithActive_abs_le h P (z p.1) (activeTailRescale h P τ p.2) hp
      (activeTailRescale_abs_le h P τ hτ p.2 hr), hwidth, hcenter⟩
  let f' := fun p : (W × (ActiveProfileCoefficientIndex G B h P → ℝ)) ×
      ((Σ d, O d) → ℝ) => f (p.1.1, p.2)
  have hf' : Measurable f' := hf.comp (measurable_fst.fst.prodMk measurable_snd)
  have he := hs ζ hζ (fun _ => center) (fun _ => width)
    (fun _ => measurable_const) (fun _ => measurable_const)
    (μ.prod (unitCoefficientSource (ActiveProfileCoefficientIndex G B h P))) inferInstance hgood
    R f' hf' (fun p => hbound (p.1.1, p.2))
  dsimp only at he
  simp only [ζ, partitionedSlicedRegularizedIdeal_activeTailRescale] at he
  let Φ := fun p : W × ((Σ d, O d) → ℝ) => f (p.1, fun o => R o.1.val * p.2 o)
  have hΦ : Measurable Φ := hf.comp (measurable_fst.prodMk (Measurable.of_eval
    (fun o => measurable_const.mul ((measurable_pi_apply o).comp measurable_snd))))
  have havg := retained_coefficient_density_average μ
    (unitCoefficientSource (ActiveProfileCoefficientIndex G B h P)) volume
    (activeSlicedProfileIdeal Z h P sets ρ center width)
    (activeSlicedProfileIdeal_measurable Z h P sets ρ center width)
    (fun r => partitionedSlicedRegularizedIdeal_probability h P sets ρ hρ center width
      (profileNoiseWithActive (Z := Z) h P (fun _ => 0) r)) Φ hΦ
    (fun p => hbound (p.1, fun o => R o.1.val * p.2 o))
  change |(∫ p : (W × (ActiveProfileCoefficientIndex G B h P → ℝ)) × ((Σ d, O d) → ℝ),
      activeSlicedProfileIdeal Z h P sets ρ center width p.1.2 p.2 * Φ (p.1.1, p.2)
      ∂(μ.prod (unitCoefficientSource (ActiveProfileCoefficientIndex G B h P))).prod volume) - _| ≤ E at he
  rw [havg] at he
  exact he

theorem exists_active_tail_sliced_profile_comparison
    {W D G Z α : Type*} [MeasurableSpace W]
    [Fintype D] [Fintype G] [Fintype Z] [Fintype α] [DecidableEq α]
    {B : D → Type*} [∀ d, Fintype (B d)]
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (P : D → Prop) [DecidablePred P]
    (extra : G → Option α → Z)
    {O : {d // ¬P d} → Type*} [∀ d, Fintype (O d)] [∀ d, Nonempty (O d)]
    (sets : ∀ d, O d → Finset α) (hsets : ∀ d, Function.Injective (sets d))
    (hcard : ∀ d o, (sets d o).card ≤ h d.val)
    (block : ∀ d, O d → B d.val) (hblock : ∀ d, Function.Injective (block d))
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    {degree : ℕ} (hdegree : ∀ d, h d ≤ degree)
    {δ E : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) (hE : 0 < E) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ ρ ≤ 1 ∧ ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
    ∀ τ : D → ℝ, (∀ d, |τ d| ≤ 1) →
    ∀ z : W → PartitionedProfileNoiseIndex G Z α B h P → ℝ,
    (∀ j, Measurable (fun a => z a j)) →
    ∀ (center width : PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ),
    (∀ i, δ ≤ |width i|) → (∀ i, |center i| + |width i| ≤ 1) →
    ∀ μ : Measure W, IsProbabilityMeasure μ → (∀ᵐ a ∂μ, ∀ j, |z a j| ≤ 1) →
    ∀ (R : D → ℝ) (f : W × ((Σ d, O d) → ℝ) → ℝ),
    Measurable f → (∀ p, ‖f p‖ ≤ 1) →
    |(∫ p, activeAveragedSlicedProfileIdeal (G := G) (B := B) Z h P sets ρ center width p.2 *
        f (p.1, fun o => R o.1.val * p.2 o) ∂μ.prod volume) -
      ∫ p, f (p.1.1, partitionedAllocatedProfileJet h P extra sets R t
          (profileNoiseWithActive h P (z p.1.1) (activeTailRescale h P τ p.1.2))
          (fun i => center i + width i * p.2 i))
        ∂(μ.prod (unitCoefficientSource (ActiveProfileCoefficientIndex G B h P))).prod
          (jointBooleanSource (B := fun d : {d // ¬P d} => B d.val) (α := α) (fun d => h d.val))| ≤ E := by
  obtain ⟨ρ, hρ, hρone, _, t, ht, htone, _, hs⟩ :=
    exists_active_tail_sliced_profile_comparison_with_scales (W := W)
      h hh P extra sets hsets hcard block hblock ψ hψ hrange hzero hone A T hLip hTransition
      hdegree hδ hδone hE
  exact ⟨ρ, hρ, hρone, t, ht, htone, hs⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedAffineRadiusLog
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0)

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "activeInput" => PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n) (α := α) (fun a => ¬grid a)
local notation "activeCoefficient" => ActiveProfileCoefficientIndex G B (layerSamplerDegree I n) grid
local notation "realOutput" => (Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a)))

variable (center width : PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n) (α := α)
  (fun a => ¬allocatedGridAxis (I := I) U basis S.value a) → ℝ)

noncomputable def allocatedAffineLongJetDensity (y : activeInput → ℝ) : (realOutput → ℝ) → ℝ := by
  exact allocatedNormalizedLongJetDensity B U basis S x u rows s hA (fun i => center i + width i * y i)

noncomputable def allocatedAffineLongJetProxy : (realOutput → ℝ) → ℝ :=
  densityMixture (jointBooleanSource (fun a : {a // ¬grid a} => layerSamplerDegree I n a.val))
    (allocatedAffineLongJetDensity B U basis S x u rows s hA center width)

include hR hσ in
theorem allocatedAffineLongJetDensity_measurable (hσ1 : ∀ j, σ j ≤ 1) :
    Measurable (Function.uncurry (allocatedAffineLongJetDensity B U basis S x u rows s hA center width)) := by
  have hin : Measurable (fun p : (activeInput → ℝ) × (realOutput → ℝ) =>
      ((fun i => center i + width i * p.1 i), p.2)) := by
    apply Measurable.prodMk
    · apply Measurable.of_eval
      intro i
      exact measurable_const.add (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst))
    · exact measurable_snd
  exact (allocatedNormalizedLongJetDensity_measurable B U basis hR hσ S x u rows s hA hσ1).comp
    (f := fun p : (activeInput → ℝ) × (realOutput → ℝ) => ((fun i => center i + width i * p.1 i), p.2)) hin

include hR hσ in
theorem allocatedAffineLongJetDensity_probability (hσ1 : ∀ j, σ j ≤ 1) (y : activeInput → ℝ) :
    (∀ v, 0 ≤ allocatedAffineLongJetDensity B U basis S x u rows s hA center width y v) ∧
    Integrable (allocatedAffineLongJetDensity B U basis S x u rows s hA center width y) ∧
    (∫ v, allocatedAffineLongJetDensity B U basis S x u rows s hA center width y v) = 1 :=
  allocatedNormalizedLongJetDensity_probability B U basis hR hσ S x u rows s hA hσ1 _

omit [∀ j, DecidableEq (O j)] in
theorem allocatedAffineLongJetMap_measurable :
    Measurable (fun p : (activeInput → ℝ) × (activeCoefficient → ℝ) =>
      allocatedNormalizedLongJetMap B U basis S x u rows (fun i => center i + width i * p.1 i) p.2) := by
  have hin : Measurable (fun p : (activeInput → ℝ) × (activeCoefficient → ℝ) =>
      ((fun i => center i + width i * p.1 i), p.2)) := by
    apply Measurable.prodMk
    · apply Measurable.of_eval
      intro i
      exact measurable_const.add (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst))
    · exact measurable_snd
  exact (allocatedNormalizedLongJetMap_measurable B U basis S x u rows).comp
    (f := fun p : (activeInput → ℝ) × (activeCoefficient → ℝ) => ((fun i => center i + width i * p.1 i), p.2)) hin

include hR hσ in
theorem allocatedAffineLongJetProxy_image_law (hσ1 : ∀ j, σ j ≤ 1) :
    ((jointBooleanSource (fun a : {a // ¬grid a} => layerSamplerDegree I n a.val)).prod
      (unitCoefficientSource activeCoefficient)).map
      (fun p => allocatedNormalizedLongJetMap B U basis S x u rows
        (fun i => center i + width i * p.1 i) p.2) =
      realDensityMeasure volume (allocatedAffineLongJetProxy B U basis S x u rows s hA center width) := by
  exact densityMixture_image_law _ _ volume _
    (allocatedAffineLongJetMap_measurable B U basis S x u rows center width) _
    (allocatedAffineLongJetDensity_measurable B U basis hR hσ S x u rows s hA center width hσ1)
    (allocatedAffineLongJetDensity_probability B U basis hR hσ S x u rows s hA center width hσ1)
    (by
      intro y
      change (unitCoefficientSource activeCoefficient).map
        (allocatedNormalizedLongJetMap B U basis S x u rows
          (fun i => center i + width i * y i)) =
        realDensityMeasure volume (allocatedNormalizedLongJetDensity B U basis S x u rows s hA
          (fun i => center i + width i * y i))
      exact allocatedNormalizedLongJetDensity_unit_law B U basis hR hσ S x u rows s hA hσ1 _)

include hR hσ in
theorem allocatedAffineLongJetProxy_probability (hσ1 : ∀ j, σ j ≤ 1) :
    (∀ v, 0 ≤ allocatedAffineLongJetProxy B U basis S x u rows s hA center width v) ∧
    Integrable (allocatedAffineLongJetProxy B U basis S x u rows s hA center width) ∧
    (∫ v, allocatedAffineLongJetProxy B U basis S x u rows s hA center width v) = 1 :=
  densityMixture_probability_density _ _ _
    (allocatedAffineLongJetDensity_measurable B U basis hR hσ S x u rows s hA center width hσ1)
    (Filter.Eventually.of_forall
      (allocatedAffineLongJetDensity_probability B U basis hR hσ S x u rows s hA center width hσ1))

include hR hσ in
theorem allocatedAffineLongJetProxy_test_integral (hσ1 : ∀ j, σ j ≤ 1)
    (f : (realOutput → ℝ) → ℝ) (hf : Measurable f) :
    (∫ v, allocatedAffineLongJetProxy B U basis S x u rows s hA center width v * f v) =
      ∫ p : (activeCoefficient → ℝ) × (activeInput → ℝ),
        f (allocatedNormalizedLongJetMap B U basis S x u rows (fun i => center i + width i * p.2 i) p.1)
        ∂(unitCoefficientSource activeCoefficient).prod
          (jointBooleanSource (fun a : {a // ¬grid a} => layerSamplerDegree I n a.val)) := by
  have hm := allocatedAffineLongJetMap_measurable B U basis S x u rows center width
  have hd : Measurable (allocatedAffineLongJetProxy B U basis S x u rows s hA center width) :=
    (allocatedAffineLongJetDensity_measurable B U basis hR hσ S x u rows s hA center width hσ1).stronglyMeasurable.integral_prod_left'.measurable
  have hp := allocatedAffineLongJetProxy_probability B U basis hR hσ S x u rows s hA center width hσ1
  have ht := mappedTest_eq_density
    ((jointBooleanSource (fun a : {a // ¬grid a} => layerSamplerDegree I n a.val)).prod
      (unitCoefficientSource activeCoefficient)) volume
    (fun p => allocatedNormalizedLongJetMap B U basis S x u rows (fun i => center i + width i * p.1 i) p.2) hm
    (allocatedAffineLongJetProxy B U basis S x u rows s hA center width) hd hp.1
    (allocatedAffineLongJetProxy_image_law B U basis hR hσ S x u rows s hA center width hσ1) f hf
  change (∫ p, f (allocatedNormalizedLongJetMap B U basis S x u rows (fun i => center i + width i * p.1 i) p.2)
    ∂(jointBooleanSource (fun a : {a // ¬grid a} => layerSamplerDegree I n a.val)).prod
      (unitCoefficientSource activeCoefficient)) = _ at ht
  exact ht.symm.trans (integral_prod_swap
    (fun p : (activeInput → ℝ) × (activeCoefficient → ℝ) =>
      f (allocatedNormalizedLongJetMap B U basis S x u rows (fun i => center i + width i * p.1 i) p.2))).symm

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped ContDiff NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)] [∀ j, Nonempty (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (hrows : ∀ j, Function.Injective (rows j)) (hcard : ∀ j o, (rows j o).card ≤ j.val + 1)

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "activeInput" => PrincipalAxisParameter (B := B) (h := degree) (α := α) (fun a => ¬grid a)
local notation "activeCoefficient" => ActiveProfileCoefficientIndex G B degree grid
local notation "realOutput" => (Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a)))
local notation "sets" => (fun a : {a // ¬grid a} => rows (Sigma.fst (Subtype.val a)))

include hσ hrows hcard in
omit [∀ j, DecidableEq (O j)] in
theorem exists_allocated_affine_tail_test_comparison
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (block : ∀ a : {a // ¬grid a}, O a.val.1 → B a.val)
    (hblock : ∀ a, Function.Injective (block a))
    {δ ε : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) (hε : 0 < ε) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ ρ ≤ 1 ∧ ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      ((∀ j, σ j ≤ t) →
      ∀ (x : G → IntegerScalarCubeBox α S.value)
        (u : PrincipalAxisTuples (α := α) grid (allocatedPrincipalSides B U basis S))
        (center width : activeInput → ℝ),
      (∀ i, δ ≤ |width i|) → (∀ i, |center i| + |width i| ≤ 1) →
      ∀ f : (realOutput → ℝ) → ℝ, Measurable f → (∀ v, ‖f v‖ ≤ 1) →
      |(∫ v, activeAveragedSlicedProfileIdeal (G := G) (B := B) (G × Option α)
          degree grid sets ρ center width v * f (fun o => R o.1.val.1 * v o)) -
        ∫ p, f (allocatedNormalizedLongJetMap B U basis S x u rows
          (fun i => center i + width i * p.2 i) p.1)
          ∂(unitCoefficientSource activeCoefficient).prod
            (jointBooleanSource (B := fun a : {a // ¬grid a} => B a.val) (α := α) (fun a => degree a.val))| ≤ ε) := by
  have hh (a : LayerSamplerAxis I n) : 0 < degree a := Nat.zero_lt_succ _
  have hdeg (a : LayerSamplerAxis I n) : degree a ≤ m := Nat.succ_le_of_lt a.1.isLt
  obtain ⟨ρ, hρ, hρone, t, ht, htone, hcomp⟩ := exists_active_tail_sliced_profile_comparison
    (W := Unit) (G := G) (Z := G × Option α) degree hh grid (fun g a => (g, a)) sets (fun a => hrows a.val.1)
    (fun a => hcard a.val.1) block hblock ψ hψ hrange hzero hone A T hLip hTransition hdeg hδ hδone hε
  refine ⟨ρ, hρ, hρone, t, ht, htone, ?_⟩
  intro hsmall x u center width hwidth hcenter f hf hfb
  let τ : LayerSamplerAxis I n → ℝ := fun a => σ a.1 / t
  have hτ (a : LayerSamplerAxis I n) : |τ a| ≤ 1 := by
    dsimp only [τ]
    rw [abs_div, abs_of_pos (hσ a.1), abs_of_pos ht]
    exact (div_le_one ht).mpr (hsmall a.1)
  let z := fun _ : Unit => allocatedProfileFrozenNoise B U basis S x u
  have hbox : ∀ᵐ a ∂Measure.dirac (), ∀ j, |z a j| ≤ 1 :=
    Filter.Eventually.of_forall (fun _ => allocatedProfileFrozenNoise_abs_le B U basis S x u)
  have herr := hcomp τ hτ z (fun _ => measurable_const) center width hwidth hcenter
    (Measure.dirac ()) inferInstance hbox (fun a => R a.1)
    (fun p => f p.2) (hf.comp measurable_snd) (fun p => hfb p.2)
  have heq (p : (Unit × (activeCoefficient → ℝ)) × (activeInput → ℝ)) :
      partitionedAllocatedProfileJet degree grid (fun g a => (g, a)) sets (fun a => R a.1) t
        (profileNoiseWithActive degree grid (z p.1.1) (activeTailRescale degree grid τ p.1.2))
        (fun i => center i + width i * p.2 i) =
      allocatedNormalizedLongJetMap B U basis S x u rows
        (fun i => center i + width i * p.2 i) p.1.2 :=
    allocatedTailProfileJet_eq B U basis S x u rows ht.ne' p.1.2 _
  simp only [heq] at herr
  have hD : Measurable (activeAveragedSlicedProfileIdeal (G := G) (B := B) (G × Option α)
      degree grid sets ρ center width) :=
    (activeAveragedSlicedProfileIdeal_spec (G × Option α) degree grid sets ρ hρ center width).2.1.continuous.measurable
  have hscale : Measurable (fun v : realOutput → ℝ => fun o => R o.1.val.1 * v o) :=
    Measurable.of_eval (fun o => measurable_const.mul (measurable_pi_apply o))
  have hfirst := integral_dirac_first volume ()
    (fun p : Unit × (realOutput → ℝ) =>
      activeAveragedSlicedProfileIdeal (G := G) (B := B) (G × Option α) degree grid sets ρ center width p.2 *
        f (fun o => R o.1.val.1 * p.2 o))
    ((hD.comp measurable_snd).mul (hf.comp (hscale.comp measurable_snd)))
  have hin : Measurable (fun p : (Unit × (activeCoefficient → ℝ)) × (activeInput → ℝ) =>
      ((fun i => center i + width i * p.2 i), p.1.2)) := by
    apply Measurable.prodMk
    · apply Measurable.of_eval
      intro i
      exact measurable_const.add (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd))
    · exact measurable_snd.comp measurable_fst
  have hmap : Measurable (fun p : (Unit × (activeCoefficient → ℝ)) × (activeInput → ℝ) =>
      allocatedNormalizedLongJetMap B U basis S x u rows
        (fun i => center i + width i * p.2 i) p.1.2) :=
    (allocatedNormalizedLongJetMap_measurable B U basis S x u rows).comp
      (f := fun p : (Unit × (activeCoefficient → ℝ)) × (activeInput → ℝ) =>
        ((fun i => center i + width i * p.2 i), p.1.2)) hin
  have hsecond := integral_dirac_first_nested (unitCoefficientSource activeCoefficient)
    (jointBooleanSource (B := fun a : {a // ¬grid a} => B a.val) (α := α) (fun a => degree a.val)) ()
    (fun p : (Unit × (activeCoefficient → ℝ)) × (activeInput → ℝ) =>
      f (allocatedNormalizedLongJetMap B U basis S x u rows
        (fun i => center i + width i * p.2 i) p.1.2)) (hf.comp hmap)
  rw [hfirst, hsecond] at herr
  exact herr

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped ContDiff NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)] [∀ j, Nonempty (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (hrows : ∀ j, Function.Injective (rows j)) (hcard : ∀ j o, (rows j o).card ≤ j.val + 1)

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "activeInput" => PrincipalAxisParameter (B := B) (h := degree) (α := α) (fun a => ¬grid a)
local notation "activeCoefficient" => ActiveProfileCoefficientIndex G B degree grid
local notation "realOutput" => (Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a)))
local notation "sets" => (fun a : {a // ¬grid a} => rows (Sigma.fst (Subtype.val a)))

include hR hσ hrows hcard in
theorem exists_allocated_affine_proxy_comparison
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (block : ∀ a : {a // ¬grid a}, O a.val.1 → B a.val)
    (hblock : ∀ a, Function.Injective (block a))
    {δ ε : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) (hε : 0 < ε) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ ρ ≤ 1 ∧ ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      ((∀ j, σ j ≤ t) →
      ∀ (x : G → IntegerScalarCubeBox α S.value)
        (u : PrincipalAxisTuples (α := α) grid (allocatedPrincipalSides B U basis S))
        (center width : activeInput → ℝ),
      (∀ i, δ ≤ |width i|) → (∀ i, |center i| + |width i| ≤ 1) →
      ∀ (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
        (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0),
      ∀ f : (realOutput → ℝ) → ℝ, Measurable f → (∀ v, ‖f v‖ ≤ 1) →
      |(∫ v, activeAveragedSlicedProfileIdeal (G := G) (B := B) (G × Option α)
          degree grid sets ρ center width v * f (fun o => R o.1.val.1 * v o)) -
        ∫ v, allocatedAffineLongJetProxy B U basis S x u rows s hA center width v * f v| ≤ ε) := by
  obtain ⟨ρ, hρ, hρone, t, ht, htone, hs⟩ := exists_allocated_affine_tail_test_comparison
    B U basis hσ S rows hrows hcard ψ hψ hrange hzero hone A T hLip hTransition
    block hblock hδ hδone hε
  refine ⟨ρ, hρ, hρone, t, ht, htone, ?_⟩
  intro hsmall x u center width hwidth hcenter s hA f hf hfb
  have he := hs hsmall x u center width hwidth hcenter f hf hfb
  rw [← allocatedAffineLongJetProxy_test_integral B U basis hR hσ S x u rows s hA
    center width (fun j => (hsmall j).trans htone) f hf] at he
  exact he

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory
open scoped ContDiff NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, Nonempty (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (hrows : ∀ j, Function.Injective (rows j)) (hcard : ∀ j o, (rows j o).card ≤ j.val + 1)

noncomputable def allocatedAffineSourceTolerance (A T : ℝ≥0) (δ ε : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun P : LayerSamplerAxis I n → Prop =>
    partitionedAffineSourceTolerance (G := G) (Z := G × Option α) (B := B)
      (O := fun a : {a // ¬P a} => O a.val.1) (α := α) (layerSamplerDegree I n) P A T m δ ε)

include hrows hcard in
theorem exists_early_allocated_affine_tail_test_comparison_with_scales
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (block : ∀ a : LayerSamplerAxis I n, O a.1 → B a)
    (hblock : ∀ a, Function.Injective (block a))
    {δ ε : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) (hε : 0 < ε) :
    ∃ ρmin : ℝ≥0, 0 < ρmin ∧ ∃ ρ : (LayerSamplerAxis I n → Prop) → ℝ≥0,
      (∀ P, ρmin ≤ ρ P ∧ ρ P ≤ 1) ∧
      (∀ P, (ρ P : ℝ) = partitionedAffineSourceRadius (B := B)
        (O := fun a : {a // ¬P a} => O a.val.1) (α := α) (layerSamplerDegree I n) P A T δ ε) ∧
      ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      t = allocatedAffineSourceTolerance (G := G) (O := O) (α := α) B A T δ ε ∧
      ∀ {J : Fin m → Type*} [∀ j, Fintype (J j)]
        (U : ∀ j, Submodule ℝ (J j → ℝ))
        (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
        {R σ : Fin m → ℝ} (_hσ : ∀ j, 0 < σ j)
        (S : LayerSamplerScale (G := G) B U basis R σ),
      (∀ j, σ j ≤ t) →
      ∀ (x : G → IntegerScalarCubeBox α S.value)
        (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value) (allocatedPrincipalSides B U basis S))
        (center width : (PrincipalAxisParameter (B := B) (h := (layerSamplerDegree I n)) (α := α) (fun a => ¬(allocatedGridAxis (I := I) U basis S.value) a)) → ℝ),
      (∀ i, δ ≤ |width i|) → (∀ i, |center i| + |width i| ≤ 1) →
      ∀ f : ((Σ a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a}, O (Sigma.fst (Subtype.val a))) → ℝ) → ℝ, Measurable f → (∀ v, ‖f v‖ ≤ 1) →
      |(∫ v, activeAveragedSlicedProfileIdeal (G := G) (B := B) (G × Option α)
          (layerSamplerDegree I n) (allocatedGridAxis (I := I) U basis S.value) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => rows (Sigma.fst (Subtype.val a))) (ρ (allocatedGridAxis (I := I) U basis S.value)) center width v * f (fun o => R o.1.val.1 * v o)) -
        ∫ p, f (allocatedNormalizedLongJetMap B U basis S x u rows
          (fun i => center i + width i * p.2 i) p.1)
          ∂(unitCoefficientSource (ActiveProfileCoefficientIndex G B (layerSamplerDegree I n) (allocatedGridAxis (I := I) U basis S.value))).prod
            (jointBooleanSource (B := fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (α := α) (fun a => (layerSamplerDegree I n) a.val))| ≤ ε := by
  have hh (a : LayerSamplerAxis I n) : 0 < (layerSamplerDegree I n) a := Nat.zero_lt_succ _
  have hdeg (a : LayerSamplerAxis I n) : (layerSamplerDegree I n) a ≤ m := Nat.succ_le_of_lt a.1.isLt
  have hall (P : LayerSamplerAxis I n → Prop) := exists_active_tail_sliced_profile_comparison_with_scales
    (W := Unit) (G := G) (Z := G × Option α) (layerSamplerDegree I n) hh P (fun g a => (g, a))
    (fun a : {a // ¬P a} => rows a.val.1) (fun a => hrows a.val.1)
    (fun a => hcard a.val.1) (fun a => block a.val) (fun a => hblock a.val)
    ψ hψ hrange hzero hone A T hLip hTransition hdeg hδ hδone hε
  choose ρ hρ hρone hρeq tp htp htpone htpeq hcomp using hall
  let t := Finset.univ.inf' Finset.univ_nonempty tp
  have ht : 0 < t := (Finset.lt_inf'_iff _).mpr (fun P _ => htp P)
  have htP (P) : t ≤ tp P := Finset.inf'_le _ (Finset.mem_univ P)
  let ρmin := Finset.univ.inf' Finset.univ_nonempty ρ
  have hρmin : 0 < ρmin := (Finset.lt_inf'_iff _).mpr (fun P _ => hρ P)
  refine ⟨ρmin, hρmin, ρ, (fun P => ⟨Finset.inf'_le _ (Finset.mem_univ P), hρone P⟩),
    hρeq, t, ht, (htP (fun _ => False)).trans (htpone _), ?_, ?_⟩
  · change Finset.univ.inf' Finset.univ_nonempty tp = _
    simp only [htpeq]
    rfl
  intro J _ U basis R σ hσ S hsmall x u center width hwidth hcenter f hf hfb
  let τ : LayerSamplerAxis I n → ℝ := fun a => σ a.1 / tp (allocatedGridAxis (I := I) U basis S.value)
  have hτ (a : LayerSamplerAxis I n) : |τ a| ≤ 1 := by
    dsimp only [τ]
    rw [abs_div, abs_of_pos (hσ a.1), abs_of_pos (htp (allocatedGridAxis (I := I) U basis S.value))]
    exact (div_le_one (htp (allocatedGridAxis (I := I) U basis S.value))).mpr ((hsmall a.1).trans (htP (allocatedGridAxis (I := I) U basis S.value)))
  let z := fun _ : Unit => allocatedProfileFrozenNoise B U basis S x u
  have hbox : ∀ᵐ a ∂Measure.dirac (), ∀ j, |z a j| ≤ 1 :=
    Filter.Eventually.of_forall (fun _ => allocatedProfileFrozenNoise_abs_le B U basis S x u)
  have herr := hcomp (allocatedGridAxis (I := I) U basis S.value) τ hτ z (fun _ => measurable_const) center width hwidth hcenter
    (Measure.dirac ()) inferInstance hbox (fun a => R a.1)
    (fun p => f p.2) (hf.comp measurable_snd) (fun p => hfb p.2)
  have heq (p : (Unit × ((ActiveProfileCoefficientIndex G B (layerSamplerDegree I n) (allocatedGridAxis (I := I) U basis S.value)) → ℝ)) × ((PrincipalAxisParameter (B := B) (h := (layerSamplerDegree I n)) (α := α) (fun a => ¬(allocatedGridAxis (I := I) U basis S.value) a)) → ℝ)) :
      partitionedAllocatedProfileJet (layerSamplerDegree I n) (allocatedGridAxis (I := I) U basis S.value) (fun g a => (g, a)) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => rows (Sigma.fst (Subtype.val a))) (fun a => R a.1) (tp (allocatedGridAxis (I := I) U basis S.value))
        (profileNoiseWithActive (layerSamplerDegree I n) (allocatedGridAxis (I := I) U basis S.value) (z p.1.1) (activeTailRescale (layerSamplerDegree I n) (allocatedGridAxis (I := I) U basis S.value) τ p.1.2))
        (fun i => center i + width i * p.2 i) =
      allocatedNormalizedLongJetMap B U basis S x u rows
        (fun i => center i + width i * p.2 i) p.1.2 :=
    allocatedTailProfileJet_eq B U basis S x u rows (htp (allocatedGridAxis (I := I) U basis S.value)).ne' p.1.2 _
  simp only [heq] at herr
  have hD : Measurable (activeAveragedSlicedProfileIdeal (G := G) (B := B) (G × Option α)
      (layerSamplerDegree I n) (allocatedGridAxis (I := I) U basis S.value) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => rows (Sigma.fst (Subtype.val a))) (ρ (allocatedGridAxis (I := I) U basis S.value)) center width) :=
    (activeAveragedSlicedProfileIdeal_spec (G × Option α) (layerSamplerDegree I n) (allocatedGridAxis (I := I) U basis S.value) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => rows (Sigma.fst (Subtype.val a))) (ρ (allocatedGridAxis (I := I) U basis S.value)) (hρ (allocatedGridAxis (I := I) U basis S.value)) center width).2.1.continuous.measurable
  have hscale : Measurable (fun v : (Σ a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a}, O (Sigma.fst (Subtype.val a))) → ℝ => fun o => R o.1.val.1 * v o) :=
    Measurable.of_eval (fun o => measurable_const.mul (measurable_pi_apply o))
  have hfirst := integral_dirac_first volume ()
    (fun p : Unit × ((Σ a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a}, O (Sigma.fst (Subtype.val a))) → ℝ) =>
      activeAveragedSlicedProfileIdeal (G := G) (B := B) (G × Option α) (layerSamplerDegree I n) (allocatedGridAxis (I := I) U basis S.value) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => rows (Sigma.fst (Subtype.val a))) (ρ (allocatedGridAxis (I := I) U basis S.value)) center width p.2 *
        f (fun o => R o.1.val.1 * p.2 o))
    ((hD.comp measurable_snd).mul (hf.comp (hscale.comp measurable_snd)))
  have hin : Measurable (fun p : (Unit × ((ActiveProfileCoefficientIndex G B (layerSamplerDegree I n) (allocatedGridAxis (I := I) U basis S.value)) → ℝ)) × ((PrincipalAxisParameter (B := B) (h := (layerSamplerDegree I n)) (α := α) (fun a => ¬(allocatedGridAxis (I := I) U basis S.value) a)) → ℝ) =>
      ((fun i => center i + width i * p.2 i), p.1.2)) := by
    apply Measurable.prodMk
    · apply Measurable.of_eval
      intro i
      exact measurable_const.add (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd))
    · exact measurable_snd.comp measurable_fst
  have hmap : Measurable (fun p : (Unit × ((ActiveProfileCoefficientIndex G B (layerSamplerDegree I n) (allocatedGridAxis (I := I) U basis S.value)) → ℝ)) × ((PrincipalAxisParameter (B := B) (h := (layerSamplerDegree I n)) (α := α) (fun a => ¬(allocatedGridAxis (I := I) U basis S.value) a)) → ℝ) =>
      allocatedNormalizedLongJetMap B U basis S x u rows
        (fun i => center i + width i * p.2 i) p.1.2) :=
    (allocatedNormalizedLongJetMap_measurable B U basis S x u rows).comp
      (f := fun p : (Unit × ((ActiveProfileCoefficientIndex G B (layerSamplerDegree I n) (allocatedGridAxis (I := I) U basis S.value)) → ℝ)) × ((PrincipalAxisParameter (B := B) (h := (layerSamplerDegree I n)) (α := α) (fun a => ¬(allocatedGridAxis (I := I) U basis S.value) a)) → ℝ) =>
        ((fun i => center i + width i * p.2 i), p.1.2)) hin
  have hsecond := integral_dirac_first_nested (unitCoefficientSource (ActiveProfileCoefficientIndex G B (layerSamplerDegree I n) (allocatedGridAxis (I := I) U basis S.value)))
    (jointBooleanSource (B := fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (α := α) (fun a => (layerSamplerDegree I n) a.val)) ()
    (fun p : (Unit × ((ActiveProfileCoefficientIndex G B (layerSamplerDegree I n) (allocatedGridAxis (I := I) U basis S.value)) → ℝ)) × ((PrincipalAxisParameter (B := B) (h := (layerSamplerDegree I n)) (α := α) (fun a => ¬(allocatedGridAxis (I := I) U basis S.value) a)) → ℝ) =>
      f (allocatedNormalizedLongJetMap B U basis S x u rows
        (fun i => center i + width i * p.2 i) p.1.2)) (hf.comp hmap)
  rw [hfirst, hsecond] at herr
  exact herr

include hrows hcard in
theorem exists_early_allocated_affine_tail_test_comparison
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (block : ∀ a : LayerSamplerAxis I n, O a.1 → B a)
    (hblock : ∀ a, Function.Injective (block a))
    {δ ε : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) (hε : 0 < ε) :
    ∃ ρmin : ℝ≥0, 0 < ρmin ∧ ∃ ρ : (LayerSamplerAxis I n → Prop) → ℝ≥0,
      (∀ P, ρmin ≤ ρ P ∧ ρ P ≤ 1) ∧ ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      ∀ {J : Fin m → Type*} [∀ j, Fintype (J j)]
        (U : ∀ j, Submodule ℝ (J j → ℝ))
        (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
        {R σ : Fin m → ℝ} (_hσ : ∀ j, 0 < σ j)
        (S : LayerSamplerScale (G := G) B U basis R σ),
      (∀ j, σ j ≤ t) →
      ∀ (x : G → IntegerScalarCubeBox α S.value)
        (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value) (allocatedPrincipalSides B U basis S))
        (center width : (PrincipalAxisParameter (B := B) (h := (layerSamplerDegree I n)) (α := α) (fun a => ¬(allocatedGridAxis (I := I) U basis S.value) a)) → ℝ),
      (∀ i, δ ≤ |width i|) → (∀ i, |center i| + |width i| ≤ 1) →
      ∀ f : ((Σ a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a}, O (Sigma.fst (Subtype.val a))) → ℝ) → ℝ, Measurable f → (∀ v, ‖f v‖ ≤ 1) →
      |(∫ v, activeAveragedSlicedProfileIdeal (G := G) (B := B) (G × Option α)
          (layerSamplerDegree I n) (allocatedGridAxis (I := I) U basis S.value) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => rows (Sigma.fst (Subtype.val a))) (ρ (allocatedGridAxis (I := I) U basis S.value)) center width v * f (fun o => R o.1.val.1 * v o)) -
        ∫ p, f (allocatedNormalizedLongJetMap B U basis S x u rows
          (fun i => center i + width i * p.2 i) p.1)
          ∂(unitCoefficientSource (ActiveProfileCoefficientIndex G B (layerSamplerDegree I n) (allocatedGridAxis (I := I) U basis S.value))).prod
            (jointBooleanSource (B := fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (α := α) (fun a => (layerSamplerDegree I n) a.val))| ≤ ε := by
  obtain ⟨ρmin, hρmin, ρ, hρ, _, t, ht, htone, _, hs⟩ :=
    exists_early_allocated_affine_tail_test_comparison_with_scales (G := G) B rows hrows hcard
      ψ hψ hrange hzero hone A T hLip hTransition block hblock hδ hδone hε
  exact ⟨ρmin, hρmin, ρ, hρ, t, ht, htone, hs⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped ContDiff NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)] [∀ j, Nonempty (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (hrows : ∀ j, Function.Injective (rows j)) (hcard : ∀ j o, (rows j o).card ≤ j.val + 1)

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "activeInput" => PrincipalAxisParameter (B := B) (h := degree) (α := α) (fun a => ¬grid a)
local notation "activeCoefficient" => ActiveProfileCoefficientIndex G B degree grid
local notation "realOutput" => (Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a)))
local notation "sets" => (fun a : {a // ¬grid a} => rows (Sigma.fst (Subtype.val a)))

include hR hσ hrows hcard in
theorem exists_allocated_affine_proxy_l1
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (block : ∀ a : {a // ¬grid a}, O a.val.1 → B a.val)
    (hblock : ∀ a, Function.Injective (block a))
    {δ ε : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) (hε : 0 < ε) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ ρ ≤ 1 ∧ ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      ((∀ j, σ j ≤ t) →
      ∀ (x : G → IntegerScalarCubeBox α S.value)
        (u : PrincipalAxisTuples (α := α) grid (allocatedPrincipalSides B U basis S))
        (center width : activeInput → ℝ),
      (∀ i, δ ≤ |width i|) → (∀ i, |center i| + |width i| ≤ 1) →
      ∀ (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
        (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0),
      (∫ v, |diagonalImageDensity (fun o : realOutput => R o.1.val.1)
          (activeAveragedSlicedProfileIdeal (G := G) (B := B) (G × Option α)
            degree grid sets ρ center width) v -
        allocatedAffineLongJetProxy B U basis S x u rows s hA center width v|) ≤ ε) := by
  obtain ⟨ρ, hρ, hρone, t, ht, htone, hs⟩ := exists_allocated_affine_proxy_comparison
    B U basis hR hσ S rows hrows hcard ψ hψ hrange hzero hone A T hLip hTransition
    block hblock hδ hδone hε
  refine ⟨ρ, hρ, hρone, t, ht, htone, ?_⟩
  intro hsmall x u center width hwidth hcenter s hA
  have hσ1 : ∀ j, σ j ≤ 1 := fun j => (hsmall j).trans htone
  have hi := activeAveragedSlicedProfileIdeal_spec (G := G) (B := B)
    (G × Option α) degree grid sets ρ hρ center width
  have hp := allocatedAffineLongJetProxy_probability B U basis hR hσ S x u rows s hA
    center width hσ1
  have hm : Measurable (allocatedAffineLongJetProxy B U basis S x u rows s hA center width) :=
    (allocatedAffineLongJetDensity_measurable B U basis hR hσ S x u rows s hA
      center width hσ1).stronglyMeasurable.integral_prod_left'.measurable
  exact diagonalImageDensity_l1_le_of_tests (fun o : realOutput => R o.1.val.1)
    (fun o => (hR o.1.val.1).ne') _ _ hi.2.1.continuous.measurable hm hi.2.2.1 hp.2.1
    (hs hsmall x u center width hwidth hcenter s hA)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped NNReal BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
  {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
  {α : Type*} [Fintype α] [DecidableEq α]
  {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, Nonempty (O j)]

noncomputable def allocatedAffinePartitionLog (A T : ℝ≥0) (E F : ℝ)
    (P : LayerSamplerAxis I n → Prop) : ℝ :=
  let Clog := unitProfileCoefficientLog (B := B) A T
  let Elog := E + Fintype.card {a // ¬P a} + 4
  let Qlog := jointAffineSourceInputLog (B := fun a : {a // ¬P a} => B a.val)
    (O := fun a : {a // ¬P a} => O a.val.1) (α := α)
    (fun a => layerSamplerDegree I n a.val) Clog Elog F
  Real.log 16 + 6 * Qlog +
    booleanToleranceC2Log (B := fun a : {a // ¬P a} => B a.val) (α := α)
      (PartitionedProfileNoiseIndex G (G × Option α) α B (layerSamplerDegree I n) P)
      (fun a => layerSamplerDegree I n a.val) m Clog + 1

noncomputable def allocatedAffineToleranceLog (A T : ℝ≥0) (E F : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (allocatedAffinePartitionLog (G := G) (O := O) (α := α) B A T E F)

 theorem allocatedAffineSourceTolerance_log_bound (A T : ℝ≥0) {δ ε E F : ℝ}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hε : 0 < ε) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hεE : ε⁻¹ ≤ Real.exp E) (hδF : δ⁻¹ ≤ Real.exp F) :
    Real.log (allocatedAffineSourceTolerance (G := G) (O := O) (α := α) B A T δ ε)⁻¹ ≤
      allocatedAffineToleranceLog (G := G) (O := O) (α := α) B A T E F := by
  let t := fun P : LayerSamplerAxis I n → Prop =>
    partitionedAffineSourceTolerance (G := G) (Z := G × Option α) (B := B)
      (O := fun a : {a // ¬P a} => O a.val.1) (α := α) (layerSamplerDegree I n) P A T m δ ε
  obtain ⟨P, hP, heq⟩ := Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset (LayerSamplerAxis I n → Prop)))
    Finset.univ_nonempty t
  change Real.log (Finset.univ.inf' Finset.univ_nonempty t)⁻¹ ≤ _
  rw [heq]
  have hb := (partitionedAffineSource_scales_log_bounds (G := G) (Z := G × Option α)
    (B := B) (O := fun a : {a // ¬P a} => O a.val.1) (α := α) (layerSamplerDegree I n) P
    (fun _ => Nat.zero_lt_succ _) A T m hδ hδone hε hE hF hεE hδF).2
  exact hb.trans (Finset.le_sup' (allocatedAffinePartitionLog (G := G) (O := O) (α := α) B A T E F) hP)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped NNReal BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
  {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
  {α : Type*} [Fintype α] [DecidableEq α]
  {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, Nonempty (O j)]

noncomputable def allocatedAffinePartitionRadiusLog (A T : ℝ≥0) (E F : ℝ)
    (P : LayerSamplerAxis I n → Prop) : ℝ :=
  2 * jointAffineSourceInputLog (B := fun a : {a // ¬P a} => B a.val)
    (O := fun a : {a // ¬P a} => O a.val.1) (α := α)
    (fun a => layerSamplerDegree I n a.val) (unitProfileCoefficientLog (B := B) A T)
    (E + Fintype.card {a // ¬P a} + 4) F + 2

noncomputable def allocatedAffineRadiusLog (A T : ℝ≥0) (E F : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (allocatedAffinePartitionRadiusLog (O := O) (α := α) B A T E F)

 theorem allocatedAffineSourceRadius_inverse_bound (A T : ℝ≥0) {δ ε E F : ℝ}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hε : 0 < ε) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hεE : ε⁻¹ ≤ Real.exp E) (hδF : δ⁻¹ ≤ Real.exp F)
    (P : LayerSamplerAxis I n → Prop) :
    (partitionedAffineSourceRadius (B := B) (O := fun a : {a // ¬P a} => O a.val.1)
      (α := α) (layerSamplerDegree I n) P A T δ ε)⁻¹ ≤
        Real.exp (allocatedAffineRadiusLog (O := O) (α := α) B A T E F) := by
  have h := (partitionedAffineSource_scales_log_bounds (G := Unit) (Z := Unit)
    (B := B) (O := fun a : {a // ¬P a} => O a.val.1) (α := α) (layerSamplerDegree I n) P
    (fun _ => Nat.zero_lt_succ _) A T m hδ hδone hε hE hF hεE hδF).1
  apply h.trans
  apply Real.exp_le_exp.mpr
  exact Finset.le_sup' (allocatedAffinePartitionRadiusLog (O := O) (α := α) B A T E F)
    (Finset.mem_univ P)

 theorem allocatedAffineSourceRadius_uniform_floor (A T : ℝ≥0) {δ ε E F : ℝ}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hε : 0 < ε) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hεE : ε⁻¹ ≤ Real.exp E) (hδF : δ⁻¹ ≤ Real.exp F)
    (ρ : (LayerSamplerAxis I n → Prop) → ℝ≥0)
    (hρ : ∀ P, 0 < ρ P)
    (hρeq : ∀ P, (ρ P : ℝ) = partitionedAffineSourceRadius (B := B)
      (O := fun a : {a // ¬P a} => O a.val.1) (α := α) (layerSamplerDegree I n) P A T δ ε) :
    ∀ P, Real.exp (-allocatedAffineRadiusLog (O := O) (α := α) B A T E F) ≤ ρ P := by
  intro P
  have hi := allocatedAffineSourceRadius_inverse_bound (O := O) (α := α)
    B A T hδ hδone hε hE hF hεE hδF P
  rw [← hρeq P] at hi
  rw [Real.exp_neg]
  exact (inv_le_comm₀ (Real.exp_pos _) (show 0 < (ρ P : ℝ) from hρ P)).mpr hi

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ResidueCellNormLengths
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {ι σ : Type*} [Fintype ι] [LinearOrder ι] [Fintype σ] [DecidableEq σ]
  (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ)
  (hne : Nonempty (IntegerResidueBox lo (fun j => lo j + N j) (fun _ => (M : ℤ)) a))
  (moduli : ι → ℕ) [∀ i, NeZero (moduli i)]
  (f : (σ → ℤ) → ℝ) (hf : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ f z ∧ f z ≤ 1)

include hf

theorem residuePrimeDensity_scaled_section_low_degree {scale cap η P : ℝ}
    (hscale : 0 < scale) (hcap : 0 ≤ cap) (hinv : scale⁻¹ ≤ cap)
    {r q k : ℕ} (hq : 2 ≤ q) (heven : Even q) (A : Finset ι)
    (hAr : A.card ≤ r) (hk : k ≤ r - A.card) (z : ∀ i, σ → ZMod (moduli i))
    (hη : 0 ≤ η) (hrP : (r : ℝ) ≤ P) (hlog : Real.log (2 + cap) ≤ P)
    (hPq : P ≤ (q : ℝ)) (hqP : (q : ℝ) ≤ P + 2)
    (hsmall : η ≤ (1 / 2) * (((2 : ℝ) ^ (r + 1) * (2 + (Fintype.card ι : ℝ)) ^ r * (2 + cap)) ^ q)⁻¹)
    (hclose : ProductMarginalsClose (primeCoordinateReference (σ := σ) moduli)
      (residuePrimeCoordinateDensity lo N M a hne moduli (fun _ => 1)) η (r * (q + 1)))
    (hbound : ProductBoundedMarginals (primeCoordinateReference (σ := σ) moduli)
      (normalizedResiduePrimeDensity lo N M a hne moduli f scale) 1 r) :
    Real.sqrt (productANOVAEnergy (primeCoordinateReference (σ := σ) moduli) (Finset.univ.powersetCard k)
      (fun y => scale⁻¹ * productSectionAverage (primeCoordinateReference (σ := σ) moduli) A A z
        (residuePrimeCoordinateDensity lo N M a hne moduli f) y)) ≤ (16 * (P + 2)) ^ (2 * k) := by
  let := hne
  have hphys : ∀ z : IntegerResidueBox lo (fun j => lo j + N j) (fun _ => (M : ℤ)) a,
      0 ≤ f (fun j => (z j).val) ∧ f (fun j => (z j).val) ≤ 1 := by
    intro z
    apply hf
    apply (mem_translatedIntegerBox lo N _).mpr
    intro j
    exact Finset.mem_Ico.mp ((Finset.mem_filter.mp (z j).property).1)
  exact observedProductDensity_scaled_section_low_degree (primeCoordinateReference (σ := σ) moduli)
    (FiniteProbabilityWeights.uniform (IntegerResidueBox lo (fun j => lo j + N j) (fun _ => (M : ℤ)) a))
    (fun z => primeCoordinateObservation moduli (fun j => (z j).val)) (fun z => f (fun j => (z j).val))
    hphys hscale hcap hinv hq heven A A le_rfl hAr hk z
    (Finset.prod_pos (fun i _ => primeCoordinateReference_weight_pos moduli i (z i))).ne'
    hη hrP hlog hPq hqP hsmall hclose hbound

theorem residuePrimeDensity_scaled_section_norm {scale cap η : ℝ}
    (hscale : 0 < scale) (hinv : scale⁻¹ ≤ cap) (A : Finset ι) (z : ∀ i, σ → ZMod (moduli i))
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (D : Finset (Finset ι)) {b : ℕ}
    (hcard : ∀ S ∈ D, S.card ≤ b)
    (hclose : ProductMarginalsClose (primeCoordinateReference (σ := σ) moduli)
      (residuePrimeCoordinateDensity lo N M a hne moduli (fun _ => 1)) η (2 * b + A.card))
    (herr : 2 * η * (D.card : ℝ) ^ 2 * (4 : ℝ) ^ b * (1 + η) ^ 2 ≤ 1) :
    Real.sqrt (productANOVAEnergy (primeCoordinateReference (σ := σ) moduli) D
      (fun y => scale⁻¹ * productSectionAverage (primeCoordinateReference (σ := σ) moduli) A A z
        (residuePrimeCoordinateDensity lo N M a hne moduli f) y)) ≤ 3 * cap := by
  let := hne
  have hphys : ∀ z : IntegerResidueBox lo (fun j => lo j + N j) (fun _ => (M : ℤ)) a,
      0 ≤ f (fun j => (z j).val) ∧ f (fun j => (z j).val) ≤ 1 := by
    intro z
    apply hf
    apply (mem_translatedIntegerBox lo N _).mpr
    intro j
    exact Finset.mem_Ico.mp ((Finset.mem_filter.mp (z j).property).1)
  exact observedProductDensity_scaled_section_norm (primeCoordinateReference (σ := σ) moduli)
    (FiniteProbabilityWeights.uniform (IntegerResidueBox lo (fun j => lo j + N j) (fun _ => (M : ℤ)) a))
    (fun z => primeCoordinateObservation moduli (fun j => (z j).val)) (fun z => f (fun j => (z j).val))
    hphys hscale hinv A A le_rfl z
    (Finset.prod_pos (fun i _ => primeCoordinateReference_weight_pos moduli i (z i))).ne'
    hη0 hη1 D hcard hclose herr

theorem residuePrimeDensity_section_norm_le_three (A : Finset ι) (z : ∀ i, σ → ZMod (moduli i))
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (D : Finset (Finset ι)) {b : ℕ}
    (hcard : ∀ S ∈ D, S.card ≤ b)
    (hclose : ProductMarginalsClose (primeCoordinateReference (σ := σ) moduli)
      (residuePrimeCoordinateDensity lo N M a hne moduli (fun _ => 1)) η (2 * b + A.card))
    (herr : 2 * η * (D.card : ℝ) ^ 2 * (4 : ℝ) ^ b * (1 + η) ^ 2 ≤ 1) :
    Real.sqrt (productANOVAEnergy (primeCoordinateReference (σ := σ) moduli) D
      (productSectionAverage (primeCoordinateReference (σ := σ) moduli) A A z
        (residuePrimeCoordinateDensity lo N M a hne moduli f))) ≤ 3 := by
  let := hne
  have hphys : ∀ z : IntegerResidueBox lo (fun j => lo j + N j) (fun _ => (M : ℤ)) a,
      0 ≤ f (fun j => (z j).val) ∧ f (fun j => (z j).val) ≤ 1 := by
    intro z
    apply hf
    apply (mem_translatedIntegerBox lo N _).mpr
    intro j
    exact Finset.mem_Ico.mp ((Finset.mem_filter.mp (z j).property).1)
  exact observedProductDensity_section_norm_le_three (primeCoordinateReference (σ := σ) moduli)
    (FiniteProbabilityWeights.uniform (IntegerResidueBox lo (fun j => lo j + N j) (fun _ => (M : ℤ)) a))
    (fun z => primeCoordinateObservation moduli (fun j => (z j).val)) (fun z => f (fun j => (z j).val))
    hphys A A le_rfl z
    (Finset.prod_pos (fun i _ => primeCoordinateReference_weight_pos moduli i (z i))).ne'
    hη0 hη1 D hcard hclose herr

end Erdos3

end

section

namespace Erdos3

theorem productSectionAverage_empty_fixed {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))
    (z : ∀ i, X i) (f : (∀ i, X i) → ℝ) : productSectionAverage μ ∅ ∅ z f = f := by
  funext x
  have hm (u v : ∀ i, X i) : productCoordinateMix (∅ : Finset ι) u v = v := by
    funext i
    simp [productCoordinateMix]
  simp only [productSectionAverage, hm]
  exact (FiniteProbabilityWeights.pi μ).mean_const _

theorem residuePrimeDensity_norm_le_three {ι σ : Type*}
    [Fintype ι] [LinearOrder ι] [Fintype σ] [DecidableEq σ]
    (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ)
    (hne : Nonempty (IntegerResidueBox lo (fun j => lo j + N j) (fun _ => (M : ℤ)) a))
    (q : ι → ℕ) [∀ i, NeZero (q i)] (f : (σ → ℤ) → ℝ)
    (hf : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ f z ∧ f z ≤ 1)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (D : Finset (Finset ι)) {b : ℕ}
    (hcard : ∀ S ∈ D, S.card ≤ b)
    (hclose : ProductMarginalsClose (primeCoordinateReference (σ := σ) q)
      (residuePrimeCoordinateDensity lo N M a hne q (fun _ => 1)) η (2 * b))
    (herr : 2 * η * (D.card : ℝ) ^ 2 * (4 : ℝ) ^ b * (1 + η) ^ 2 ≤ 1) :
    Real.sqrt (productANOVAEnergy (primeCoordinateReference (σ := σ) q) D
      (residuePrimeCoordinateDensity lo N M a hne q f)) ≤ 3 := by
  have h := residuePrimeDensity_section_norm_le_three lo N M a hne q f hf ∅ (fun _ _ => 0)
    hη0 hη1 D hcard (by simpa only [Finset.card_empty, add_zero] using hclose) herr
  rw [productSectionAverage_empty_fixed] at h
  exact h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem residuePrimeCoordinateMassRatio_nonneg {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ)
    (q : ι → ℕ) [∀ i, NeZero (q i)] (I : Finset ι) (x : ∀ i, σ → ZMod (q i)) :
    0 ≤ residuePrimeCoordinateMassRatio lo N M a q I x := by
  rw [residuePrimeCoordinateMassRatio_eq_count]
  positivity

theorem residuePrimeCoordinateMassRatio_outside {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ)
    (q : ι → ℕ) [∀ i, NeZero (q i)] (hpair : Pairwise (fun i j => (q i).Coprime (q j)))
    (K : Finset ι) (base : ∀ i, σ → ZMod (q i))
    (u : ResiduePrimeCoordinateCell lo N M a q K base)
    (S : Finset {i // i ∉ K}) (x : ∀ i, σ → ZMod (q i)) (hx : ∀ i ∈ K, x i = base i) :
    residuePrimeCoordinateMassRatio lo N M a q (K ∪ S.image Subtype.val) x =
      residuePrimeCoordinateMassRatio lo N M a q K base *
        residuePrimeCoordinateMassRatio lo N (M.lcm (∏ i ∈ K, q i)) (fun j => (u.val j).val)
          (fun i : {i // i ∉ K} => q i.val) S (fun i => x i.val) := by
  classical
  have hdis : Disjoint K (S.image Subtype.val) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hj
    exact j.property (heq ▸ hi)
  have hprod : (∏ i ∈ K ∪ S.image Subtype.val, q i) =
      (∏ i ∈ K, q i) * (∏ i ∈ S, q i.val) := by
    rw [Finset.prod_union hdis, Finset.prod_image]
    intro i _ j _ hij
    exact Subtype.ext hij
  have hc := Fintype.card_congr (residuePrimeCoordinateOutsideEquiv lo N M a q hpair K base u S x hx)
  have hb := Fintype.card_congr (residuePrimeCoordinateCell_lcmEquiv lo N M a q hpair K base u)
  let : Nonempty (ResiduePrimeCoordinateCell lo N M a q K base) := ⟨u⟩
  let : Nonempty (IntegerResidueBox lo (fun j => lo j + N j) (fun _ => (M : ℤ)) a) := ⟨u.val⟩
  have hK : (Fintype.card (ResiduePrimeCoordinateCell lo N M a q K base) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := ResiduePrimeCoordinateCell lo N M a q K base)
  have hB : (Fintype.card (IntegerResidueBox lo (fun j => lo j + N j) (fun _ => (M : ℤ)) a) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := IntegerResidueBox lo (fun j => lo j + N j) (fun _ => (M : ℤ)) a)
  rw [residuePrimeCoordinateMassRatio_eq_count, residuePrimeCoordinateMassRatio_eq_count,
    residuePrimeCoordinateMassRatio_eq_count, hprod, Nat.cast_mul, mul_pow, hc, ← hb]
  field_simp

theorem residuePrimeCoordinateDensity_conditional_outside {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ)
    (hne : Nonempty (IntegerResidueBox lo (fun j => lo j + N j) (fun _ => (M : ℤ)) a))
    (q : ι → ℕ) [∀ i, NeZero (q i)] (hpair : Pairwise (fun i j => (q i).Coprime (q j)))
    (K : Finset ι) (base : ∀ i, σ → ZMod (q i))
    (u : ResiduePrimeCoordinateCell lo N M a q K base)
    (f : (σ → ℤ) → ℝ) (S : Finset {i // i ∉ K})
    (x : ∀ i, σ → ZMod (q i)) (hx : ∀ i ∈ K, x i = base i) :
    productConditionalMean (primeCoordinateReference (σ := σ) q) (K ∪ S.image Subtype.val)
      (residuePrimeCoordinateDensity lo N M a hne q f) x =
      residuePrimeCoordinateMassRatio lo N M a q K base *
        productConditionalMean (primeCoordinateReference (σ := σ) (fun i : {i // i ∉ K} => q i.val)) S
          (residuePrimeCoordinateDensity lo N (M.lcm (∏ i ∈ K, q i)) (fun j => (u.val j).val)
            (residuePrimeCoordinateCell_lcm_nonempty lo N M a q hpair K base u)
            (fun i : {i // i ∉ K} => q i.val) f) (fun i => x i.val) := by
  have hm := Fintype.expect_equiv (residuePrimeCoordinateOutsideEquiv lo N M a q hpair K base u S x hx)
    (fun z => f (fun j => (z.val j).val)) (fun z => f (fun j => (z.val j).val)) (fun _ => rfl)
  rw [residuePrimeCoordinateDensity_conditional, residuePrimeCoordinateDensity_conditional,
    residuePrimeCoordinateMassRatio_outside lo N M a q hpair K base u S x hx, hm, mul_assoc]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem retained_residue_marginals_of_lengths {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ) (q : ι → ℕ)
    [∀ i, NeZero (q i)] (hM : 0 < M) (hpair : Pairwise (fun i k => (q i).Coprime (q k)))
    (K : Finset ι) (base : ∀ i, σ → ZMod (q i)) (hcop : ∀ i ∉ K, M.Coprime (q i))
    (u : ResiduePrimeCoordinateCell lo N M a q K base)
    (R : ℕ) (B C D η : ℝ) (hB : 0 ≤ B) (hη : η ≤ 1) (herror : Real.exp (-D) ≤ η)
    (hmoduli : ∀ i ∉ K, (q i : ℝ) ≤ Real.exp B)
    (hdim : (Fintype.card σ : ℝ) ≤ Real.exp C)
    (hlength : ∀ k, Real.exp (B * R + D + C + 1) ≤
      (residueIndexLength (lo k) (lo k + N k) (M.lcm (∏ i ∈ K, q i)) ((u.val k).val) : ℝ)) :
    ProductMarginalsClose (primeCoordinateReference (σ := σ) (fun i : {i // i ∉ K} => q i.val))
      (residuePrimeCoordinateDensity lo N (M.lcm (∏ i ∈ K, q i)) (fun k => (u.val k).val)
        (residuePrimeCoordinateCell_lcm_nonempty lo N M a q hpair K base u)
        (fun i : {i // i ∉ K} => q i.val) (fun _ => 1)) η R ∧
    ∀ S : Finset {i // i ∉ K}, S.card ≤ R →
      2 * (∑ k, ((∏ i ∈ S, q i.val : ℕ) : ℝ) /
        residueIndexLength (lo k) (lo k + N k) (M.lcm (∏ i ∈ K, q i)) ((u.val k).val)) ≤ η := by
  have hQ : 0 < M.lcm (∏ i ∈ K, q i) :=
    Nat.pos_of_ne_zero (Nat.lcm_ne_zero hM.ne'
      (Finset.prod_pos (fun i _ => Nat.pos_of_ne_zero (NeZero.ne (q i)))).ne')
  have hQcop : ∀ i : {i // i ∉ K}, (M.lcm (∏ k ∈ K, q k)).Coprime (q i.val) :=
    fun i => selectedCombined_coprime_outside q hpair M K hcop i.val i.property
  have hpair' : Pairwise (fun i k : {i // i ∉ K} => (q i.val).Coprime (q k.val)) :=
    fun i k hik => hpair (fun heq => hik (Subtype.ext heq))
  have hne := residuePrimeCoordinateCell_lcm_nonempty lo N M a q hpair K base u
  have hmods := fun i : {i // i ∉ K} => hmoduli i.val i.property
  refine ⟨?_, ?_⟩
  · exact residuePrimeDensity_close_of_lengths (ι := {i // i ∉ K}) (σ := σ)
      lo N (M.lcm (∏ i ∈ K, q i)) (fun k => (u.val k).val) hne
      (fun i : {i // i ∉ K} => q i.val) hQ hQcop hpair'
      R B C D η hB hη herror hmods hdim hlength
  · intro S hS
    exact (primeCoordinate_error_le_exp (fun i : {i // i ∉ K} => q i.val)
      (fun k => residueIndexLength (lo k) (lo k + N k) (M.lcm (∏ i ∈ K, q i)) ((u.val k).val))
      R B C D hB hmods hdim hlength S hS).trans herror

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

noncomputable def residueCellOutsideDensity {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ) (q : ι → ℕ)
    [∀ i, NeZero (q i)] (K : Finset ι) (base : ∀ i, σ → ZMod (q i))
    (u : ResiduePrimeCoordinateCell lo N M a q K base) (f : (σ → ℤ) → ℝ) :
    (∀ i : {i // i ∉ K}, σ → ZMod (q i.val)) → ℝ :=
  observedProductDensity (primeCoordinateReference (σ := σ) (fun i : {i // i ∉ K} => q i.val))
    (@FiniteProbabilityWeights.uniform (ResiduePrimeCoordinateCell lo N M a q K base) _ ⟨u⟩)
    (fun z => primeCoordinateObservation (fun i : {i // i ∉ K} => q i.val) (fun k => (z.val k).val))
    (fun z => f (fun k => (z.val k).val))

theorem residueCellOutsideDensity_lcm {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ) (q : ι → ℕ)
    [∀ i, NeZero (q i)] (hpair : Pairwise (fun i k => (q i).Coprime (q k)))
    (K : Finset ι) (base : ∀ i, σ → ZMod (q i))
    (u : ResiduePrimeCoordinateCell lo N M a q K base) (f : (σ → ℤ) → ℝ) :
    residueCellOutsideDensity lo N M a q K base u f =
      residuePrimeCoordinateDensity lo N (M.lcm (∏ i ∈ K, q i)) (fun k => (u.val k).val)
        (residuePrimeCoordinateCell_lcm_nonempty lo N M a q hpair K base u)
        (fun i : {i // i ∉ K} => q i.val) f := by
  let : Nonempty (ResiduePrimeCoordinateCell lo N M a q K base) := ⟨u⟩
  let := residuePrimeCoordinateCell_lcm_nonempty lo N M a q hpair K base u
  exact uniform_observedProductDensity_source_equiv
    (primeCoordinateReference (σ := σ) (fun i : {i // i ∉ K} => q i.val))
    (residuePrimeCoordinateCell_lcmEquiv lo N M a q hpair K base u)
    (fun z => primeCoordinateObservation (fun i : {i // i ∉ K} => q i.val) (fun k => (z k).val))
    (fun z => f (fun k => (z k).val))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem PrimeRefinementUpperBound.reference_density_upper {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    {h g : (σ → ℤ) → ℂ} {lo a : σ → ℤ} {N : σ → ℕ} {M : ℕ} {q : ι → ℕ}
    [∀ i, NeZero (q i)] {r : ℕ} {level ε δ : ℝ} {K : Finset ι}
    {base : ∀ i, σ → ZMod (q i)}
    (hupper : PrimeRefinementUpperBound h g lo N M a q r level ε δ K base)
    (hM : 0 < M) (hpair : Pairwise (fun i j => (q i).Coprime (q j)))
    (hcop : ∀ i ∉ K, M.Coprime (q i))
    (u : ResiduePrimeCoordinateCell lo N M a q K base)
    (C : ℝ) (hC : 0 ≤ C) (hh : ∀ z ∈ translatedIntegerBox lo N, |(h z).re| ≤ C)
    (S : Finset {i // i ∉ K}) (hS : S.card ≤ r)
    (x : ∀ i : {i // i ∉ K}, σ → ZMod (q i.val))
    (hsmall : (∑ j, ((∏ i ∈ S, q i.val : ℕ) : ℝ) /
      residueIndexLength (lo j) (lo j + N j) (M.lcm (∏ i ∈ K, q i)) ((u.val j).val)) < 1 / 2) :
    productConditionalMean (primeCoordinateReference (σ := σ) (fun i : {i // i ∉ K} => q i.val)) S
      (residuePrimeCoordinateDensity lo N (M.lcm (∏ i ∈ K, q i)) (fun j => (u.val j).val)
        (residuePrimeCoordinateCell_lcm_nonempty lo N M a q hpair K base u)
        (fun i : {i // i ∉ K} => q i.val) (fun z => (h z).re)) x ≤
      level * (residuePrimeCoordinateMean g lo N M a q K base).re + ε + level * δ +
        (2 * ∑ j, ((∏ i ∈ S, q i.val : ℕ) : ℝ) /
          residueIndexLength (lo j) (lo j + N j) (M.lcm (∏ i ∈ K, q i)) ((u.val j).val)) * C := by
  have hQ : 0 < M.lcm (∏ i ∈ K, q i) :=
    Nat.pos_of_ne_zero (Nat.lcm_ne_zero hM.ne'
      (Finset.prod_pos (fun i _ => Nat.pos_of_ne_zero (NeZero.ne (q i)))).ne')
  have hQcop : ∀ i : {i // i ∉ K}, (M.lcm (∏ k ∈ K, q k)).Coprime (q i.val) :=
    fun i => selectedCombined_coprime_outside q hpair M K hcop i.val i.property
  have hpair' : Pairwise (fun i j : {i // i ∉ K} => (q i.val).Coprime (q j.val)) :=
    fun i j hij => hpair (fun heq => hij (Subtype.ext heq))
  have hbase := residuePrimeCoordinateCell_lcm_nonempty lo N M a q hpair K base u
  have hne := residuePrimeCoordinateCell_nonempty_of_small lo N (M.lcm (∏ i ∈ K, q i))
    (fun j => (u.val j).val) hbase (fun i : {i // i ∉ K} => q i.val) hQ hQcop hpair' S x hsmall
  have hu := hupper.outside hpair u S hS x hne
  have he := residuePrimeCoordinateDensity_conditional_error lo N (M.lcm (∏ i ∈ K, q i))
    (fun j => (u.val j).val) hbase (fun i : {i // i ∉ K} => q i.val) hQ hQcop hpair'
    (fun z => (h z).re) C hC hh S x hsmall.le
  rw [← residuePrimeCoordinateMean_re] at he
  have he' := (abs_le.mp he).2
  linarith

theorem PrimeRefinementUpperBound.reference_conditioned_upper {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    {h g : (σ → ℤ) → ℂ} {lo a : σ → ℤ} {N : σ → ℕ} {M : ℕ} {q : ι → ℕ}
    [∀ i, NeZero (q i)] {r : ℕ} {level ε δ : ℝ} {K : Finset ι}
    {base : ∀ i, σ → ZMod (q i)}
    (hupper : PrimeRefinementUpperBound h g lo N M a q r level ε δ K base)
    (hM : 0 < M) (hpair : Pairwise (fun i j => (q i).Coprime (q j)))
    (hcop : ∀ i ∉ K, M.Coprime (q i))
    (u : ResiduePrimeCoordinateCell lo N M a q K base)
    (C : ℝ) (hC : 0 ≤ C) (hh : ∀ z ∈ translatedIntegerBox lo N, |(h z).re| ≤ C)
    (S : Finset {i // i ∉ K}) (hS : S.card ≤ r)
    (x : ∀ i, σ → ZMod (q i)) (hx : ∀ i ∈ K, x i = base i)
    (hsmall : (∑ j, ((∏ i ∈ S, q i.val : ℕ) : ℝ) /
      residueIndexLength (lo j) (lo j + N j) (M.lcm (∏ i ∈ K, q i)) ((u.val j).val)) < 1 / 2) :
    productConditionalMean (primeCoordinateReference (σ := σ) q) (K ∪ S.image Subtype.val)
      (residuePrimeCoordinateDensity lo N M a ⟨u.val⟩ q (fun z => (h z).re)) x ≤
      residuePrimeCoordinateMassRatio lo N M a q K base *
        (level * (residuePrimeCoordinateMean g lo N M a q K base).re + ε + level * δ +
          (2 * ∑ j, ((∏ i ∈ S, q i.val : ℕ) : ℝ) /
            residueIndexLength (lo j) (lo j + N j) (M.lcm (∏ i ∈ K, q i)) ((u.val j).val)) * C) := by
  rw [residuePrimeCoordinateDensity_conditional_outside lo N M a ⟨u.val⟩ q hpair K base u
    (fun z => (h z).re) S x hx]
  exact mul_le_mul_of_nonneg_left
    (hupper.reference_density_upper hM hpair hcop u C hC hh S hS (fun i => x i.val) hsmall)
    (residuePrimeCoordinateMassRatio_nonneg lo N M a q K base)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem residueCellOutsideDensity_norm_of_lengths {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ) (q : ι → ℕ) [∀ i, NeZero (q i)]
    (hM : 0 < M) (hpair : Pairwise (fun i k => (q i).Coprime (q k)))
    (K : Finset ι) (base : ∀ i, σ → ZMod (q i)) (hcop : ∀ i ∉ K, M.Coprime (q i))
    (u : ResiduePrimeCoordinateCell lo N M a q K base) (f : (σ → ℤ) → ℝ)
    (hf : ∀ z : ResiduePrimeCoordinateCell lo N M a q K base,
      0 ≤ f (fun k => (z.val k).val) ∧ f (fun k => (z.val k).val) ≤ 1)
    (B : ℕ) (P modLog dimLog : ℝ) (hP : 0 ≤ P) (hmodLog : 0 ≤ modLog)
    (hcount : (Fintype.card ι : ℝ) ≤ Real.exp P)
    (hmoduli : ∀ i ∉ K, (q i : ℝ) ≤ Real.exp modLog)
    (hdim : (Fintype.card σ : ℝ) ≤ Real.exp dimLog)
    (hlength : ∀ k, Real.exp (modLog * (2 * B : ℕ) + affineComparisonAccuracyLog B P 0 0 + dimLog + 1) ≤
      (residueIndexLength (lo k) (lo k + N k) (M.lcm (∏ i ∈ K, q i)) ((u.val k).val) : ℝ)) :
    Real.sqrt (productANOVAEnergy (primeCoordinateReference (σ := σ) (fun i : {i // i ∉ K} => q i.val))
      (lowDegreeCoordinateSets {i // i ∉ K} B) (residueCellOutsideDensity lo N M a q K base u f)) ≤ 3 := by
  let η := affineComparisonAccuracy B P 0 0
  let μ := primeCoordinateReference (σ := σ) (fun i : {i // i ∉ K} => q i.val)
  let p := @FiniteProbabilityWeights.uniform (ResiduePrimeCoordinateCell lo N M a q K base) _ ⟨u⟩
  let F := fun z : ResiduePrimeCoordinateCell lo N M a q K base =>
    primeCoordinateObservation (fun i : {i // i ∉ K} => q i.val) (fun k => (z.val k).val)
  have he := affineComparisonAccuracy_bounds (level := 1) (L := 0) (T := 0) B hP (by norm_num) (by norm_num) (by norm_num)
  have hcount' : (Fintype.card {i // i ∉ K} : ℝ) ≤ Real.exp P :=
    (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans hcount
  have hgram : 2 * η * ((lowDegreeCoordinateSets {i // i ∉ K} B).card : ℝ) ^ 2 *
      (4 : ℝ) ^ B * (1 + η) ^ 2 ≤ 1 := by
    simpa only [neg_zero, Real.exp_zero] using
      affineComparisonAccuracy_gram (ι := {i // i ∉ K}) (L := 0) (T := 0) B hP (by norm_num) (by norm_num) hcount'
  have hbase0 := retained_residue_marginals_of_lengths (ι := ι) (σ := σ)
    lo N M a q hM hpair K base hcop u (2 * B) modLog dimLog (affineComparisonAccuracyLog B P 0 0) η
  have herror : Real.exp (-affineComparisonAccuracyLog B P 0 0) ≤ η := by
    unfold η affineComparisonAccuracy
    exact le_rfl
  have hbase := (hbase0 hmodLog he.2.1.le herror hmoduli hdim hlength).1
  have hclose : ProductMarginalsClose μ (residueCellOutsideDensity lo N M a q K base u (fun _ => 1)) η (2 * B) := by
    rw [residueCellOutsideDensity_lcm lo N M a q hpair K base u]
    exact hbase
  change ProductMarginalsClose μ (observedProductDensity μ p F (fun _ => 1)) η (2 * B) at hclose
  have hz : (FiniteProbabilityWeights.pi μ).weight (fun _ _ => 0) ≠ 0 :=
    (Finset.prod_pos (fun i _ => primeCoordinateReference_weight_pos (fun i : {i // i ∉ K} => q i.val) i (fun _ => 0))).ne'
  have hn := observedProductDensity_section_norm_le_three μ p F (fun z => f (fun k => (z.val k).val)) hf
    ∅ ∅ (Finset.Subset.refl ∅) (fun _ _ => 0) hz he.1.le he.2.1.le
    (lowDegreeCoordinateSets {i // i ∉ K} B) (fun S hS => (mem_lowDegreeCoordinateSets _ _ S).mp hS)
    (by simpa only [Finset.card_empty, add_zero] using hclose) hgram
  rw [productSectionAverage_empty_fixed] at hn
  exact hn

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.StableRetainedAtom
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem residuePrimeCoordinateMean_re_nonneg {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (g : (σ → ℤ) → ℂ) (lo : σ → ℤ) (N : σ → ℕ)
    (M : ℕ) (a : σ → ℤ) (q : ι → ℕ) (K : Finset ι) (base : ∀ i, σ → ZMod (q i))
    (hg : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ (g z).re) :
    0 ≤ (residuePrimeCoordinateMean g lo N M a q K base).re := by
  rw [residuePrimeCoordinateMean_re, Fintype.expect_eq_sum_div_card]
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Finset.sum_nonneg
  intro z _
  apply hg
  apply (mem_translatedIntegerBox lo N _).mpr
  intro j
  exact Finset.mem_Ico.mp ((Finset.mem_filter.mp (z.val j).property).1)

theorem ResiduePrimeCoordinateStable.self_upper {ι σ : Type*} [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] {g : (σ → ℤ) → ℂ} {lo a : σ → ℤ} {N : σ → ℕ}
    {M : ℕ} {q : ι → ℕ} {r : ℕ} {δ : ℝ} {K : Finset ι} {base : ∀ i, σ → ZMod (q i)}
    (hstable : ResiduePrimeCoordinateStable g lo N M a q r δ K base) :
    PrimeRefinementUpperBound g g lo N M a q r 1 0 δ K base := by
  intro J hKJ hJ y hy hne
  exact hstable.refinement_upper_bound zero_le_one J hKJ hJ y hy hne (by simp)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem stable_site_reference_mean_bounds {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    {h g : (σ → ℤ) → ℂ} {lo a : σ → ℤ} {N : σ → ℕ} {M : ℕ} {q : ι → ℕ}
    [∀ i, NeZero (q i)] {r : ℕ} {level ε δ η τ : ℝ} {K : Finset ι}
    {base : ∀ i, σ → ZMod (q i)}
    (hstable : ResiduePrimeCoordinateStable g lo N M a q r δ K base)
    (hupper : PrimeRefinementUpperBound h g lo N M a q r level ε δ K base)
    (hM : 0 < M) (hpair : Pairwise (fun i j => (q i).Coprime (q j)))
    (hcop : ∀ i ∉ K, M.Coprime (q i)) (u : ResiduePrimeCoordinateCell lo N M a q K base)
    (hg : ∀ z ∈ translatedIntegerBox lo N, |(g z).re| ≤ 1)
    (hh : ∀ z ∈ translatedIntegerBox lo N, |(h z).re| ≤ 1)
    (hlevel : 0 ≤ level) (hτ : 0 ≤ τ) (hδ : δ ≤ τ / 8) (hε : ε ≤ level * τ / 8)
    (hη : η < 1) (hητ : η ≤ τ / 8) (hηlevel : η ≤ level * τ / 8)
    (herror : ∀ S : Finset {i // i ∉ K}, S.card ≤ r →
      2 * (∑ j, ((∏ i ∈ S, q i.val : ℕ) : ℝ) /
        residueIndexLength (lo j) (lo j + N j) (M.lcm (∏ i ∈ K, q i)) ((u.val j).val)) ≤ η) :
    let v := (residuePrimeCoordinateMean g lo N M a q K base).re
    let density := fun f => residuePrimeCoordinateDensity lo N (M.lcm (∏ i ∈ K, q i))
      (fun j => (u.val j).val) (residuePrimeCoordinateCell_lcm_nonempty lo N M a q hpair K base u)
      (fun i : {i // i ∉ K} => q i.val) f
    let μ := primeCoordinateReference (σ := σ) (fun i : {i // i ∉ K} => q i.val)
    ∀ (S : Finset {i // i ∉ K}), S.card ≤ r → ∀ x,
      productConditionalMean μ S (density (fun z => (h z).re)) x ≤
        level * productConditionalMean μ S (density (fun z => (g z).re)) x + level * τ ∧
      v - τ ≤ productConditionalMean μ S (density (fun z => (g z).re)) x := by
  dsimp only
  intro S hS x
  have he := herror S hS
  have hs : (∑ j, ((∏ i ∈ S, q i.val : ℕ) : ℝ) /
      residueIndexLength (lo j) (lo j + N j) (M.lcm (∏ i ∈ K, q i)) ((u.val j).val)) < 1 / 2 := by
    linarith
  have hgclose := hstable.reference_density_close hM hpair hcop u 1 zero_le_one hg S hS x hs
  have hhupper := hupper.reference_density_upper hM hpair hcop u 1 zero_le_one hh S hS x hs
  simp only [mul_one] at hgclose hhupper
  apply reference_mean_comparison_of_budget hlevel hτ hδ hε hητ hηlevel
  · exact hgclose.trans (add_le_add le_rfl he)
  · exact hhupper.trans (add_le_add le_rfl he)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem stable_site_retained_atom {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    {h g : (σ → ℤ) → ℂ} {lo a : σ → ℤ} {N : σ → ℕ} {M : ℕ} {q : ι → ℕ}
    [∀ i, NeZero (q i)] {r : ℕ} {level inc δ η τ ε ξ : ℝ} {K : Finset ι}
    {base : ∀ i, σ → ZMod (q i)}
    (hstable : ResiduePrimeCoordinateStable g lo N M a q r δ K base)
    (hupper : PrimeRefinementUpperBound h g lo N M a q r level inc δ K base)
    (hM : 0 < M) (hpair : Pairwise (fun i j => (q i).Coprime (q j)))
    (hcop : ∀ i ∉ K, M.Coprime (q i)) (u : ResiduePrimeCoordinateCell lo N M a q K base)
    (hg : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ (g z).re ∧ (g z).re ≤ 1)
    (hh : ∀ z ∈ translatedIntegerBox lo N, |(h z).re| ≤ 1)
    (hlevel : 0 ≤ level) (hτ : 0 ≤ τ) (hδ : δ ≤ τ / 8) (hinc : inc ≤ level * τ / 8)
    (hη : η < 1) (hητ : η ≤ τ / 8) (hηlevel : η ≤ level * τ / 8)
    (hε : 0 ≤ ε) (hsmall : ξ * (2 + ε) ≤ ε)
    (herror : ∀ S : Finset {i // i ∉ K}, S.card ≤ r →
      2 * (∑ j, ((∏ i ∈ S, q i.val : ℕ) : ℝ) /
        residueIndexLength (lo j) (lo j + N j) (M.lcm (∏ i ∈ K, q i)) ((u.val j).val)) ≤ η) :
    let v := (residuePrimeCoordinateMean g lo N M a q K base).re
    let density := fun f => residuePrimeCoordinateDensity lo N (M.lcm (∏ i ∈ K, q i))
      (fun j => (u.val j).val) (residuePrimeCoordinateCell_lcm_nonempty lo N M a q hpair K base u)
      (fun i : {i // i ∉ K} => q i.val) f
    let μ := primeCoordinateReference (σ := σ) (fun i : {i // i ∉ K} => q i.val)
    ∀ (S : Finset {i // i ∉ K}), S.card ≤ r → ∀ x PH PG mass m EH EG UH UG,
      0 ≤ mass → 0 ≤ m →
      |PH - (mass * m) * productConditionalMean μ S (density (fun z => (h z).re)) x| ≤
        EH + mass * m * (4 * level * (v + τ)) * UH →
      |PG - (mass * m) * productConditionalMean μ S (density (fun z => (g z).re)) x| ≤
        EG + mass * m * (2 * (v + τ)) * UG →
      4 * UH ≤ ξ → 2 * UG ≤ ξ →
      PH - (1 + ε) * level * PG ≤
        (mass * m) * level * (1 + 2 * ε) * τ + EH + (1 + ε) * level * EG := by
  dsimp only
  intro S hS x PH PG mass m EH EG UH UG hmass hm hPH hPG hUH hUG
  have hga : ∀ z ∈ translatedIntegerBox lo N, |(g z).re| ≤ 1 := by
    intro z hz
    rw [abs_of_nonneg (hg z hz).1]
    exact (hg z hz).2
  have hmeans := stable_site_reference_mean_bounds hstable hupper hM hpair hcop u hga hh
    hlevel hτ hδ hinc hη hητ hηlevel herror S hS x
  have hv := residuePrimeCoordinateMean_re_nonneg g lo N M a q K base (fun z hz => (hg z hz).1)
  exact retained_atom_from_normalized_errors hmass hm hlevel hv hτ hε hPH hPG hUH hUG
    hmeans.1 hmeans.2 hsmall

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.StableSiteDensityBounds
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem PrimeRefinementUpperBound.normalized_reference_bounded {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    {h g : (σ → ℤ) → ℂ} {lo a : σ → ℤ} {N : σ → ℕ} {M : ℕ} {q : ι → ℕ}
    [∀ i, NeZero (q i)] {r : ℕ} {level ε δ η scale : ℝ} {K : Finset ι}
    {base : ∀ i, σ → ZMod (q i)}
    (hupper : PrimeRefinementUpperBound h g lo N M a q r level ε δ K base)
    (hM : 0 < M) (hpair : Pairwise (fun i j => (q i).Coprime (q j)))
    (hcop : ∀ i ∉ K, M.Coprime (q i)) (u : ResiduePrimeCoordinateCell lo N M a q K base)
    (hh : ∀ z ∈ translatedIntegerBox lo N, |(h z).re| ≤ 1)
    (hscale : 0 < scale) (hη : η < 1)
    (hcap : level * (residuePrimeCoordinateMean g lo N M a q K base).re + ε + level * δ + η ≤ scale)
    (herror : ∀ S : Finset {i // i ∉ K}, S.card ≤ r →
      2 * (∑ j, ((∏ i ∈ S, q i.val : ℕ) : ℝ) /
        residueIndexLength (lo j) (lo j + N j) (M.lcm (∏ i ∈ K, q i)) ((u.val j).val)) ≤ η) :
    ProductBoundedMarginals (primeCoordinateReference (σ := σ) (fun i : {i // i ∉ K} => q i.val))
      (normalizedResiduePrimeDensity lo N (M.lcm (∏ i ∈ K, q i)) (fun j => (u.val j).val)
        (residuePrimeCoordinateCell_lcm_nonempty lo N M a q hpair K base u)
        (fun i : {i // i ∉ K} => q i.val) (fun z => (h z).re) scale) 1 r := by
  apply scaled_bounded_marginals _ _ hscale r
  intro S hS x _
  have he := herror S hS
  have hs : (∑ j, ((∏ i ∈ S, q i.val : ℕ) : ℝ) /
      residueIndexLength (lo j) (lo j + N j) (M.lcm (∏ i ∈ K, q i)) ((u.val j).val)) < 1 / 2 := by
    linarith
  have hu := hupper.reference_density_upper hM hpair hcop u 1 zero_le_one hh S hS x hs
  linarith

theorem stable_site_normalized_marginals {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    {h g : (σ → ℤ) → ℂ} {lo a : σ → ℤ} {N : σ → ℕ} {M : ℕ} {q : ι → ℕ}
    [∀ i, NeZero (q i)] {r : ℕ} {level ε δ η τ : ℝ} {K : Finset ι}
    {base : ∀ i, σ → ZMod (q i)}
    (hstable : ResiduePrimeCoordinateStable g lo N M a q r δ K base)
    (hupper : PrimeRefinementUpperBound h g lo N M a q r level ε δ K base)
    (hM : 0 < M) (hpair : Pairwise (fun i j => (q i).Coprime (q j)))
    (hcop : ∀ i ∉ K, M.Coprime (q i)) (u : ResiduePrimeCoordinateCell lo N M a q K base)
    (hg : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ (g z).re ∧ (g z).re ≤ 1)
    (hh : ∀ z ∈ translatedIntegerBox lo N, |(h z).re| ≤ 1)
    (hlevel : 0 < level) (hτ : 0 < τ) (hδ : δ ≤ τ) (hε : ε ≤ level * τ)
    (hη : η < 1) (hητ : η ≤ τ) (hηlevel : η ≤ level * τ)
    (herror : ∀ S : Finset {i // i ∉ K}, S.card ≤ r →
      2 * (∑ j, ((∏ i ∈ S, q i.val : ℕ) : ℝ) /
        residueIndexLength (lo j) (lo j + N j) (M.lcm (∏ i ∈ K, q i)) ((u.val j).val)) ≤ η) :
    let v := (residuePrimeCoordinateMean g lo N M a q K base).re
    let density := fun f scale => normalizedResiduePrimeDensity lo N (M.lcm (∏ i ∈ K, q i))
      (fun j => (u.val j).val) (residuePrimeCoordinateCell_lcm_nonempty lo N M a q hpair K base u)
      (fun i : {i // i ∉ K} => q i.val) f scale
    let μ := primeCoordinateReference (σ := σ) (fun i : {i // i ∉ K} => q i.val)
    ProductBoundedMarginals μ (density (fun z => (g z).re) (2 * (v + τ))) 1 r ∧
    ProductBoundedMarginals μ (density (fun z => (h z).re) (4 * level * (v + τ))) 1 r := by
  dsimp only
  have hv := residuePrimeCoordinateMean_re_nonneg g lo N M a q K base (fun z hz => (hg z hz).1)
  have hga : ∀ z ∈ translatedIntegerBox lo N, |(g z).re| ≤ 1 := by
    intro z hz
    rw [abs_of_nonneg (hg z hz).1]
    exact (hg z hz).2
  constructor
  · apply hstable.self_upper.normalized_reference_bounded hM hpair hcop u hga (by positivity) hη _ herror
    simp only [one_mul, add_zero]
    linarith
  · apply hupper.normalized_reference_bounded hM hpair hcop u hh (by positivity) hη _ herror
    nlinarith [mul_nonneg hlevel.le hv, mul_le_mul_of_nonneg_left hδ hlevel.le]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.StableSiteLowDegree
noncomputable section
namespace OAI

section

namespace Erdos3

theorem approxMomentEnvelope_pow_le_exp (N r q : ℕ) (M P : ℝ)
    (hP : 0 ≤ P) (hM0 : 0 ≤ M) (hN : (N : ℝ) ≤ Real.exp P) (hM : M ≤ Real.exp P)
    (hr : (r : ℝ) ≤ P) (hq : (q : ℝ) ≤ P + 2) :
    approxMomentEnvelope N r M ^ q ≤ Real.exp ((P + 3) ^ 3) := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hthree : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hone : 1 ≤ Real.exp P := Real.one_le_exp_iff.mpr hP
  have hadd (x : ℝ) (hx : x ≤ Real.exp P) : 2 + x ≤ Real.exp (P + 2) := by
    calc
      _ ≤ 3 * Real.exp P := by linarith
      _ ≤ Real.exp 2 * Real.exp P := mul_le_mul_of_nonneg_right hthree (Real.exp_pos P).le
      _ = _ := by rw [mul_comm, ← Real.exp_add]
  have henv : approxMomentEnvelope N r M ≤ Real.exp ((P + 3) ^ 2) := by
    calc
      _ ≤ Real.exp 1 ^ (r + 1) * Real.exp (P + 2) ^ r * Real.exp (P + 2) := by
        unfold approxMomentEnvelope
        gcongr
        · exact hadd N hN
        · exact hadd M hM
      _ = Real.exp (((r : ℝ) + 1) * (P + 3)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1
        push_cast
        ring
      _ ≤ Real.exp ((P + 3) ^ 2) := by
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_right (show (r : ℝ) + 1 ≤ P + 3 by linarith)
          (show 0 ≤ P + 3 by linarith)]
  calc
    _ ≤ Real.exp ((P + 3) ^ 2) ^ q :=
      pow_le_pow_left₀ ((zero_le_one.trans (approxMomentEnvelope_one_le N r hM0))) henv q
    _ = Real.exp ((q : ℝ) * (P + 3) ^ 2) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp ((P + 3) ^ 3) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right (show (q : ℝ) ≤ P + 3 by linarith) (sq_nonneg (P + 3))]

theorem approxMoment_small_of_exponential (N r q : ℕ) (M P : ℝ)
    (hP : 0 ≤ P) (hM0 : 0 ≤ M) (hN : (N : ℝ) ≤ Real.exp P) (hM : M ≤ Real.exp P)
    (hr : (r : ℝ) ≤ P) (hq : (q : ℝ) ≤ P + 2) {η : ℝ}
    (hη : η ≤ (1 / 2) * Real.exp (-((P + 3) ^ 3))) :
    η ≤ (1 / 2) * (((2 : ℝ) ^ (r + 1) * (2 + (N : ℝ)) ^ r * (2 + M)) ^ q)⁻¹ := by
  have hpos : 0 < approxMomentEnvelope N r M ^ q :=
    pow_pos (zero_lt_one.trans_le (approxMomentEnvelope_one_le N r hM0)) q
  have hbound := approxMomentEnvelope_pow_le_exp N r q M P hP hM0 hN hM hr hq
  have hinv : Real.exp (-((P + 3) ^ 3)) ≤ (approxMomentEnvelope N r M ^ q)⁻¹ := by
    simpa only [one_div, Real.exp_neg] using one_div_le_one_div_of_le hpos hbound
  exact hη.trans (mul_le_mul_of_nonneg_left hinv (by norm_num))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

set_option maxHeartbeats 350000 in
theorem stable_site_low_degree_of_lengths {ι σ : Type*}
    [Fintype ι] [LinearOrder ι] [Fintype σ] [DecidableEq σ]
    {h g : (σ → ℤ) → ℂ} {lo a : σ → ℤ} {N : σ → ℕ} {M : ℕ} {q : ι → ℕ}
    [∀ i, NeZero (q i)] {r moment : ℕ} {level ε δ η τ L T P : ℝ} {K : Finset ι}
    {base : ∀ i, σ → ZMod (q i)}
    (hstable : ResiduePrimeCoordinateStable g lo N M a q r δ K base)
    (hupper : PrimeRefinementUpperBound h g lo N M a q r level ε δ K base)
    (hM : 0 < M) (hpair : Pairwise (fun i j => (q i).Coprime (q j)))
    (hcop : ∀ i ∉ K, M.Coprime (q i)) (u : ResiduePrimeCoordinateCell lo N M a q K base)
    (hg : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ (g z).re ∧ (g z).re ≤ 1)
    (hh : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ (h z).re ∧ (h z).re ≤ 1)
    (hlevel : 0 < level) (hτ : 0 < τ) (hδ : δ ≤ τ) (hε : ε ≤ level * τ)
    (hη : η < 1) (hητ : η ≤ τ) (hηlevel : η ≤ level * τ)
    (hL : 0 ≤ L) (hT : 0 ≤ T) (hlower : Real.exp (-L) ≤ level) (hτinv : τ⁻¹ ≤ Real.exp T)
    (hlog : L + T + 2 ≤ P) (hrP : (r : ℝ) ≤ P)
    (hmoment : 2 ≤ moment) (heven : Even moment)
    (hPq : P ≤ (moment : ℝ)) (hqP : (moment : ℝ) ≤ P + 2)
    (hcount : (Fintype.card ι : ℝ) ≤ Real.exp P)
    (hηsmall : η ≤ (1 / 2) * Real.exp (-((P + 3) ^ 3)))
    (B C D : ℝ) (hB : 0 ≤ B) (herror : Real.exp (-D) ≤ η)
    (hmoduli : ∀ i ∉ K, (q i : ℝ) ≤ Real.exp B) (hdim : (Fintype.card σ : ℝ) ≤ Real.exp C)
    (hlength : ∀ j, Real.exp (B * (r * (moment + 1) : ℕ) + D + C + 1) ≤
      (residueIndexLength (lo j) (lo j + N j) (M.lcm (∏ i ∈ K, q i)) ((u.val j).val) : ℝ)) :
    let v := (residuePrimeCoordinateMean g lo N M a q K base).re
    let density := fun f scale => normalizedResiduePrimeDensity lo N (M.lcm (∏ i ∈ K, q i))
      (fun j => (u.val j).val) (residuePrimeCoordinateCell_lcm_nonempty lo N M a q hpair K base u)
      (fun i : {i // i ∉ K} => q i.val) f scale
    let μ := primeCoordinateReference (σ := σ) (fun i : {i // i ∉ K} => q i.val)
    ∀ k : ℕ, k ≤ r →
      Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard k)
        (density (fun z => (g z).re) (2 * (v + τ)))) ≤ (16 * (P + 2)) ^ (2 * k) ∧
      Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard k)
        (density (fun z => (h z).re) (4 * level * (v + τ)))) ≤ (16 * (P + 2)) ^ (2 * k) := by
  dsimp only
  have hQ : 0 < M.lcm (∏ i ∈ K, q i) :=
    Nat.pos_of_ne_zero (Nat.lcm_ne_zero hM.ne'
      (Finset.prod_pos (fun i _ => Nat.pos_of_ne_zero (NeZero.ne (q i)))).ne')
  have hQcop : ∀ i : {i // i ∉ K}, (M.lcm (∏ j ∈ K, q j)).Coprime (q i.val) :=
    fun i => selectedCombined_coprime_outside q hpair M K hcop i.val i.property
  have hpair' : Pairwise (fun i j : {i // i ∉ K} => (q i.val).Coprime (q j.val)) :=
    fun i j hij => hpair (fun heq => hij (Subtype.ext heq))
  have hne := residuePrimeCoordinateCell_lcm_nonempty lo N M a q hpair K base u
  have hmods := fun i : {i // i ∉ K} => hmoduli i.val i.property
  have hbase := residuePrimeDensity_close_of_lengths lo N (M.lcm (∏ i ∈ K, q i))
    (fun j => (u.val j).val) hne (fun i : {i // i ∉ K} => q i.val) hQ hQcop hpair'
    (r * (moment + 1)) B C D η hB hη.le herror hmods hdim hlength
  have hrank : r ≤ r * (moment + 1) := by
    calc
      r = r * 1 := (Nat.mul_one r).symm
      _ ≤ r * (moment + 1) := Nat.mul_le_mul_left r (by omega)
  have herr (S : Finset {i // i ∉ K}) (hS : S.card ≤ r) :=
    (primeCoordinate_error_le_exp (fun i : {i // i ∉ K} => q i.val)
      (fun j => residueIndexLength (lo j) (lo j + N j) (M.lcm (∏ i ∈ K, q i)) ((u.val j).val))
      (r * (moment + 1)) B C D hB hmods hdim hlength S (hS.trans hrank)).trans herror
  have hha : ∀ z ∈ translatedIntegerBox lo N, |(h z).re| ≤ 1 := by
    intro z hz
    rw [abs_of_nonneg (hh z hz).1]
    exact (hh z hz).2
  obtain ⟨hgb, hhb⟩ := stable_site_normalized_marginals hstable hupper hM hpair hcop u hg hha
    hlevel hτ hδ hε hη hητ hηlevel herr
  have hv := residuePrimeCoordinateMean_re_nonneg g lo N M a q K base (fun z hz => (hg z hz).1)
  obtain ⟨hgs, hhs, hgcap, hhcap, hlogcap⟩ := site_normalization_caps hv hτ hlevel hL hT hlower hτinv
  have hP : 0 ≤ P := (Nat.cast_nonneg r).trans hrP
  have hcapP : Real.exp (L + T) ≤ Real.exp P := Real.exp_le_exp.mpr (by linarith)
  have houtside : (Fintype.card {i // i ∉ K} : ℝ) ≤ Real.exp P :=
    (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans hcount
  have hbudget := approxMoment_small_of_exponential (Fintype.card {i // i ∉ K}) r moment
    (Real.exp (L + T)) P hP (Real.exp_pos _).le houtside hcapP hrP hqP hηsmall
  have hη0 : 0 ≤ η := (Real.exp_pos (-D)).le.trans herror
  -- Use the same equality decision for subtype marginals and ordered estimates.
  let : LinearOrder {i // i ∉ K} :=
    { (inferInstance : LinearOrder {i // i ∉ K}) with
      toDecidableEq := inferInstance
      compare := fun a b => compareOfLessAndEq a b
      compare_eq_compareOfLessAndEq := fun _ _ => rfl }
  intro k hk
  constructor
  · exact normalizedResiduePrimeDensity_low_degree lo N (M.lcm (∏ i ∈ K, q i))
      (fun j => (u.val j).val) hne (fun i : {i // i ∉ K} => q i.val) (fun z => (g z).re) hg
      _ hgs (Real.exp_pos _).le hgcap hk hmoment heven hη0 hrP (hlogcap.trans hlog)
      hPq hqP hbudget hbase hgb
  · exact normalizedResiduePrimeDensity_low_degree lo N (M.lcm (∏ i ∈ K, q i))
      (fun j => (u.val j).val) hne (fun i : {i // i ∉ K} => q i.val) (fun z => (h z).re) hh
      _ hhs (Real.exp_pos _).le hhcap hk hmoment heven hη0 hrP (hlogcap.trans hlog)
      hPq hqP hbudget hbase hhb

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.CylinderShellCountBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem uniform_section_norm_product_le_exp {τ L T : ℝ} (hτ : 0 < τ)
    (hτinv : τ⁻¹ ≤ Real.exp T) :
    (3 * τ⁻¹) * (3 * Real.exp (L + T)) ≤ Real.exp (L + 2 * T + 4) := by
  have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hM : 3 * τ⁻¹ ≤ Real.exp (T + 2) := by
    rw [Real.exp_add]
    exact (mul_le_mul h3 hτinv (inv_nonneg.mpr hτ.le) (Real.exp_pos _).le).trans_eq (mul_comm _ _)
  have hN : 3 * Real.exp (L + T) ≤ Real.exp (L + T + 2) := by
    rw [Real.exp_add (L + T) 2]
    exact (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le).trans_eq (mul_comm _ _)
  calc
    _ ≤ Real.exp (T + 2) * Real.exp (L + T + 2) := mul_le_mul hM hN (by positivity) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Erdos3

end

section

namespace Erdos3

theorem retained_shell_prefactor_le_exp {m level v τ ε L T : ℝ} {i j : ℕ}
    (_hm0 : 0 ≤ m) (hm2 : m ≤ 2) (hl0 : 0 ≤ level) (hl2 : level ≤ 2)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hε : 0 ≤ ε)
    (hτinv : τ⁻¹ ≤ Real.exp T) (hij : i ≤ j) :
    m * level * (v + τ) * (6 + 2 * ε) * (2 : ℝ) ^ i *
      (3 * τ⁻¹) * (3 * Real.exp (L + T)) ≤ Real.exp (ε + L + 2 * T + j + 10) := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h16 : (16 : ℝ) ≤ Real.exp 4 := by
    calc
      16 = (2 : ℝ) ^ 4 := by norm_num
      _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) htwo 4
      _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
  have hbase : m * level * (v + τ) * (6 + 2 * ε) ≤ 16 * (3 + ε) := by
    calc
      _ ≤ 2 * 2 * (1 + 1) * (6 + 2 * ε) := by gcongr
      _ = _ := by ring
  have hconstant : m * level * (v + τ) * (6 + 2 * ε) ≤ Real.exp (ε + 6) := by
    apply hbase.trans
    calc
      _ ≤ Real.exp 4 * Real.exp (ε + 2) :=
        mul_le_mul h16 (by linarith [Real.add_one_le_exp (ε + 2)]) (by linarith) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hp : (2 : ℝ) ^ i ≤ Real.exp j := by
    calc
      _ ≤ (Real.exp 1) ^ i := pow_le_pow_left₀ (by norm_num) htwo i
      _ = Real.exp i := by rw [← Real.exp_nat_mul]; simp
      _ ≤ _ := Real.exp_le_exp.mpr (by exact_mod_cast hij)
  have hn := uniform_section_norm_product_le_exp (L := L) hτ hτinv
  calc
    _ = (m * level * (v + τ) * (6 + 2 * ε)) * (2 : ℝ) ^ i *
        ((3 * τ⁻¹) * (3 * Real.exp (L + T))) := by ring
    _ ≤ Real.exp (ε + 6) * Real.exp j * Real.exp (L + 2 * T + 4) :=
      mul_le_mul (mul_le_mul hconstant hp (by positivity) (Real.exp_pos _).le) hn
        (by positivity) (by positivity)
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

theorem list_map_sum_le_exp {α : Type*} (xs : List α) (f : α → ℝ) {U V : ℝ}
    (hlen : (xs.length : ℝ) ≤ Real.exp U) (hf : ∀ x ∈ xs, f x ≤ Real.exp V) :
    (xs.map f).sum ≤ Real.exp (U + V) := by
  have hs := list_weighted_error_sum xs f (fun _ => 1) (fun _ => 0) (Real.exp V)
    (fun x hx => by simpa using hf x hx)
  have hs' : (xs.map f).sum ≤ (xs.length : ℝ) * Real.exp V := by
    simpa [mul_comm] using hs
  exact (hs'.trans (mul_le_mul_of_nonneg_right hlen (Real.exp_pos _).le)).trans_eq (Real.exp_add U V).symm

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem CylinderRemovalChain.shell_prefactor_le_exp {Ω ι : Type*}
    [Fintype Ω] [Fintype ι] [DecidableEq ι]
    {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, DecidableEq (X i)]
    {μ : ∀ i, FiniteProbabilityWeights (X i)} {base : ∀ i, X i}
    {p : FiniteProbabilityWeights Ω} {F : Ω → ∀ i, X i}
    {K τ η P S V level v ε L T : ℝ} {j r : ℕ} {w rem : Ω → ℝ} {cs : List (ProductCylinder X)}
    (hchain : CylinderRemovalChain μ base p F K τ j r w rem cs)
    (hμ : ∀ i x, 0 < (μ i).weight x) (hw : ∀ z, 0 ≤ w z ∧ w z ≤ 1)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hη : η ≤ 1)
    (hclose : ProductMarginalsClose μ (observedProductDensity μ p F (fun _ => 1)) η j)
    (hP : 0 ≤ P) (hS : 0 ≤ S) (hV : 0 ≤ V)
    (hcount : (Fintype.card ι : ℝ) ≤ Real.exp P)
    (hX : ∀ i, (Fintype.card (X i) : ℝ) ≤ Real.exp S)
    (hY : ∀ i, (Fintype.card (Y i) : ℝ) ≤ Real.exp V)
    (hl0 : 0 ≤ level) (hl2 : level ≤ 2) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hε : 0 ≤ ε)
    (hτinv : τ⁻¹ ≤ Real.exp T) :
    ((cs.zip (removedCylinderWeights F w cs)).map (fun cf =>
      (Fintype.card (∀ i : cf.1.1, Y i.val) : ℝ) *
        (cf.1.mass μ base (observedProductDensity μ p F cf.2) * level * (v + τ) * (6 + 2 * ε) *
          (2 : ℝ) ^ cf.1.1.card * (3 * τ⁻¹) * (3 * Real.exp (L + T))))).sum ≤
      Real.exp ((j : ℝ) * (P + S + V + 2) + ε + L + 2 * T + 10) := by
  have hlen := hchain.length_le_exp hτ.le (fun z => (hw z).1) hP hS hcount hX
  have hlen' : ((cs.zip (removedCylinderWeights F w cs)).length : ℝ) ≤
      Real.exp ((j : ℝ) * (P + S + 1)) := by
    simpa only [List.length_zip, removedCylinderWeights_length, min_self] using hlen
  have hmass := hchain.removed_mass_le_two hμ hw hη hclose
  have hs := list_map_sum_le_exp (cs.zip (removedCylinderWeights F w cs))
    (fun cf => (Fintype.card (∀ i : cf.1.1, Y i.val) : ℝ) *
      (cf.1.mass μ base (observedProductDensity μ p F cf.2) * level * (v + τ) * (6 + 2 * ε) *
        (2 : ℝ) ^ cf.1.1.card * (3 * τ⁻¹) * (3 * Real.exp (L + T))))
    (V := (j : ℝ) * V + (ε + L + 2 * T + j + 10)) hlen' (by
      intro cf hcf
      obtain ⟨hsize, hpositive⟩ := hchain.removed_size_mass cf hcf
      have hm0 := (hτ.trans hpositive).le
      have hc := partial_assignment_card_le_exp hV hY cf.1.1 hsize
      have hp := retained_shell_prefactor_le_exp (L := L) hm0 (hmass cf hcf) hl0 hl2 hv0 hv1 hτ hτ1 hε hτinv hsize
      exact (mul_le_mul hc hp (by positivity) (Real.exp_pos _).le).trans_eq (Real.exp_add _ _).symm)
  exact hs.trans_eq (by congr 1; ring)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.StableSiteSectionLengths
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

set_option maxHeartbeats 350000 in
theorem stable_site_uniform_sections {ι σ : Type*}
    [Fintype ι] [LinearOrder ι] [Fintype σ] [DecidableEq σ]
    {h g : (σ → ℤ) → ℂ} {lo a : σ → ℤ} {N : σ → ℕ} {M : ℕ} {q : ι → ℕ}
    [∀ i, NeZero (q i)] {j r b moment : ℕ} {level inc δ η τ L T P : ℝ} {K : Finset ι}
    {base : ∀ i, σ → ZMod (q i)}
    (hstable : ResiduePrimeCoordinateStable g lo N M a q (j + r) δ K base)
    (hupper : PrimeRefinementUpperBound h g lo N M a q (j + r) level inc δ K base)
    (hM : 0 < M) (hpair : Pairwise (fun i k => (q i).Coprime (q k)))
    (hcop : ∀ i ∉ K, M.Coprime (q i)) (u : ResiduePrimeCoordinateCell lo N M a q K base)
    (hg : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ (g z).re ∧ (g z).re ≤ 1)
    (hh : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ (h z).re ∧ (h z).re ≤ 1)
    (hlevel : 0 < level) (hτ : 0 < τ) (hδ : δ ≤ τ / 8) (hinc : inc ≤ level * τ / 8)
    (hη0 : 0 ≤ η) (hη : η < 1) (hητ : η ≤ τ / 8) (hηlevel : η ≤ level * τ / 8)
    (hL : 0 ≤ L) (hT : 0 ≤ T) (hlower : Real.exp (-L) ≤ level) (hτinv : τ⁻¹ ≤ Real.exp T)
    (hlog : L + T + 2 ≤ P) (hrP : ((j + r : ℕ) : ℝ) ≤ P)
    (hmoment : 2 ≤ moment) (heven : Even moment) (hPq : P ≤ (moment : ℝ)) (hqP : (moment : ℝ) ≤ P + 2)
    (hcount : (Fintype.card ι : ℝ) ≤ Real.exp P)
    (hηsmall : η ≤ (1 / 2) * Real.exp (-((P + 3) ^ 3)))
    (herror : ∀ S : Finset {i // i ∉ K}, S.card ≤ j + r →
      2 * (∑ k, ((∏ i ∈ S, q i.val : ℕ) : ℝ) /
        residueIndexLength (lo k) (lo k + N k) (M.lcm (∏ i ∈ K, q i)) ((u.val k).val)) ≤ η)
    (hclose : ProductMarginalsClose (primeCoordinateReference (σ := σ) (fun i : {i // i ∉ K} => q i.val))
      (residuePrimeCoordinateDensity lo N (M.lcm (∏ i ∈ K, q i)) (fun k => (u.val k).val)
        (residuePrimeCoordinateCell_lcm_nonempty lo N M a q hpair K base u)
        (fun i : {i // i ∉ K} => q i.val) (fun _ => 1)) η
      (max ((j + r) * (moment + 1)) (2 * b + j)))
    (hgram : 2 * η * ((lowDegreeCoordinateSets {i // i ∉ K} b).card : ℝ) ^ 2 *
      (4 : ℝ) ^ b * (1 + η) ^ 2 ≤ 1) :
    let v := (residuePrimeCoordinateMean g lo N M a q K base).re
    let density := fun f => residuePrimeCoordinateDensity lo N (M.lcm (∏ i ∈ K, q i))
      (fun k => (u.val k).val) (residuePrimeCoordinateCell_lcm_nonempty lo N M a q hpair K base u)
      (fun i : {i // i ∉ K} => q i.val) f
    let ν := primeCoordinateReference (σ := σ) (fun i : {i // i ∉ K} => q i.val)
    ∀ S : Finset {i // i ∉ K}, S.card ≤ j → ∀ x,
      productConditionalMean ν S (density (fun z => (h z).re)) x ≤
        level * productConditionalMean ν S (density (fun z => (g z).re)) x + level * τ ∧
      v - τ ≤ productConditionalMean ν S (density (fun z => (g z).re)) x ∧
      (∀ k, k ≤ r → Real.sqrt (productANOVAEnergy ν (Finset.univ.powersetCard k)
        (fun y => (4 * level * (v + τ))⁻¹ * productSectionAverage ν S S x (density (fun z => (h z).re)) y)) ≤
          (16 * (P + 2)) ^ (2 * k)) ∧
      (∀ k, k ≤ r → Real.sqrt (productANOVAEnergy ν (Finset.univ.powersetCard k)
        (fun y => (2 * (v + τ))⁻¹ * productSectionAverage ν S S x (density (fun z => (g z).re)) y)) ≤
          (16 * (P + 2)) ^ (2 * k)) ∧
      Real.sqrt (productANOVAEnergy ν (lowDegreeCoordinateSets {i // i ∉ K} b)
        (fun y => (4 * level * (v + τ))⁻¹ * productSectionAverage ν S S x (density (fun z => (h z).re)) y)) ≤
          3 * Real.exp (L + T) ∧
      Real.sqrt (productANOVAEnergy ν (lowDegreeCoordinateSets {i // i ∉ K} b)
        (fun y => (2 * (v + τ))⁻¹ * productSectionAverage ν S S x (density (fun z => (g z).re)) y)) ≤
          3 * Real.exp (L + T) := by
  dsimp only
  have hga : ∀ z ∈ translatedIntegerBox lo N, |(g z).re| ≤ 1 := by
    intro z hz
    rw [abs_of_nonneg (hg z hz).1]
    exact (hg z hz).2
  have hha : ∀ z ∈ translatedIntegerBox lo N, |(h z).re| ≤ 1 := by
    intro z hz
    rw [abs_of_nonneg (hh z hz).1]
    exact (hh z hz).2
  have hmeans := stable_site_reference_mean_bounds hstable hupper hM hpair hcop u hga hha
    hlevel.le hτ.le hδ hinc hη hητ hηlevel herror
  obtain ⟨hgb, hhb⟩ := stable_site_normalized_marginals hstable hupper hM hpair hcop u hg hha
    hlevel hτ (by linarith) (by nlinarith) hη (by linarith) (by nlinarith) herror
  have hv := residuePrimeCoordinateMean_re_nonneg g lo N M a q K base (fun z hz => (hg z hz).1)
  obtain ⟨hgs, hhs, hgcap, hhcap, hlogcap⟩ := site_normalization_caps hv hτ hlevel hL hT hlower hτinv
  have hP : 0 ≤ P := (Nat.cast_nonneg (j + r)).trans hrP
  have hcapP : Real.exp (L + T) ≤ Real.exp P := Real.exp_le_exp.mpr (by linarith)
  have houtside : (Fintype.card {i // i ∉ K} : ℝ) ≤ Real.exp P :=
    (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans hcount
  have hbudget := approxMoment_small_of_exponential (Fintype.card {i // i ∉ K}) (j + r) moment
    (Real.exp (L + T)) P hP (Real.exp_pos _).le houtside hcapP hrP hqP hηsmall
  have hclow := ProductMarginalsClose.mono _ hclose (le_max_left _ _)
  have hne := residuePrimeCoordinateCell_lcm_nonempty lo N M a q hpair K base u
  -- Use the same equality decision for subtype marginals and ordered estimates.
  let : LinearOrder {i // i ∉ K} :=
    { (inferInstance : LinearOrder {i // i ∉ K}) with
      toDecidableEq := inferInstance
      compare := fun a b => compareOfLessAndEq a b
      compare_eq_compareOfLessAndEq := fun _ _ => rfl }
  intro S hS x
  have hSj : S.card ≤ j + r := by omega
  have hm := hmeans S hSj x
  refine ⟨hm.1, hm.2, ?_, ?_, ?_, ?_⟩
  · intro k hk
    exact residuePrimeDensity_scaled_section_low_degree lo N (M.lcm (∏ i ∈ K, q i))
      (fun k => (u.val k).val) hne (fun i : {i // i ∉ K} => q i.val) (fun z => (h z).re) hh
      hhs (Real.exp_pos _).le hhcap hmoment heven S hSj (by omega) x hη0 hrP (hlogcap.trans hlog)
      hPq hqP hbudget hclow hhb
  · intro k hk
    exact residuePrimeDensity_scaled_section_low_degree lo N (M.lcm (∏ i ∈ K, q i))
      (fun k => (u.val k).val) hne (fun i : {i // i ∉ K} => q i.val) (fun z => (g z).re) hg
      hgs (Real.exp_pos _).le hgcap hmoment heven S hSj (by omega) x hη0 hrP (hlogcap.trans hlog)
      hPq hqP hbudget hclow hgb
  · exact residuePrimeDensity_scaled_section_norm lo N (M.lcm (∏ i ∈ K, q i))
      (fun k => (u.val k).val) hne (fun i : {i // i ∉ K} => q i.val) (fun z => (h z).re) hh
      hhs hhcap S x hη0 hη.le _ (fun A hA => (mem_lowDegreeCoordinateSets _ b A).mp hA)
      (ProductMarginalsClose.mono _ hclose (by omega)) hgram
  · exact residuePrimeDensity_scaled_section_norm lo N (M.lcm (∏ i ∈ K, q i))
      (fun k => (u.val k).val) hne (fun i : {i // i ∉ K} => q i.val) (fun z => (g z).re) hg
      hgs hgcap S x hη0 hη.le _ (fun A hA => (mem_lowDegreeCoordinateSets _ b A).mp hA)
      (ProductMarginalsClose.mono _ hclose (by omega)) hgram

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem stable_site_uniform_sections_of_lengths {ι σ : Type*}
    [Fintype ι] [LinearOrder ι] [Fintype σ] [DecidableEq σ]
    {h g : (σ → ℤ) → ℂ} {lo a : σ → ℤ} {N : σ → ℕ} {M : ℕ} {q : ι → ℕ}
    [∀ i, NeZero (q i)] {j r b moment : ℕ} {level inc δ η τ L T P : ℝ} {K : Finset ι}
    {base : ∀ i, σ → ZMod (q i)}
    (hstable : ResiduePrimeCoordinateStable g lo N M a q (j + r) δ K base)
    (hupper : PrimeRefinementUpperBound h g lo N M a q (j + r) level inc δ K base)
    (hM : 0 < M) (hpair : Pairwise (fun i k => (q i).Coprime (q k)))
    (hcop : ∀ i ∉ K, M.Coprime (q i)) (u : ResiduePrimeCoordinateCell lo N M a q K base)
    (hg : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ (g z).re ∧ (g z).re ≤ 1)
    (hh : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ (h z).re ∧ (h z).re ≤ 1)
    (hlevel : 0 < level) (hτ : 0 < τ) (hδ : δ ≤ τ / 8) (hinc : inc ≤ level * τ / 8)
    (hη0 : 0 ≤ η) (hη : η < 1) (hητ : η ≤ τ / 8) (hηlevel : η ≤ level * τ / 8)
    (hL : 0 ≤ L) (hT : 0 ≤ T) (hlower : Real.exp (-L) ≤ level) (hτinv : τ⁻¹ ≤ Real.exp T)
    (hlog : L + T + 2 ≤ P) (hrP : ((j + r : ℕ) : ℝ) ≤ P)
    (hmoment : 2 ≤ moment) (heven : Even moment) (hPq : P ≤ (moment : ℝ)) (hqP : (moment : ℝ) ≤ P + 2)
    (hcount : (Fintype.card ι : ℝ) ≤ Real.exp P)
    (hηsmall : η ≤ (1 / 2) * Real.exp (-((P + 3) ^ 3)))
    (modLog dimLog errorLog : ℝ) (hmodLog : 0 ≤ modLog) (herror : Real.exp (-errorLog) ≤ η)
    (hmoduli : ∀ i ∉ K, (q i : ℝ) ≤ Real.exp modLog) (hdim : (Fintype.card σ : ℝ) ≤ Real.exp dimLog)
    (hlength : ∀ k, Real.exp (modLog * (max ((j + r) * (moment + 1)) (2 * b + j) : ℕ) +
      errorLog + dimLog + 1) ≤
      (residueIndexLength (lo k) (lo k + N k) (M.lcm (∏ i ∈ K, q i)) ((u.val k).val) : ℝ))
    (hgram : 2 * η * ((lowDegreeCoordinateSets {i // i ∉ K} b).card : ℝ) ^ 2 *
      (4 : ℝ) ^ b * (1 + η) ^ 2 ≤ 1) :
    let v := (residuePrimeCoordinateMean g lo N M a q K base).re
    let density := fun f => residuePrimeCoordinateDensity lo N (M.lcm (∏ i ∈ K, q i))
      (fun k => (u.val k).val) (residuePrimeCoordinateCell_lcm_nonempty lo N M a q hpair K base u)
      (fun i : {i // i ∉ K} => q i.val) f
    let ν := primeCoordinateReference (σ := σ) (fun i : {i // i ∉ K} => q i.val)
    ∀ S : Finset {i // i ∉ K}, S.card ≤ j → ∀ x,
      productConditionalMean ν S (density (fun z => (h z).re)) x ≤
        level * productConditionalMean ν S (density (fun z => (g z).re)) x + level * τ ∧
      v - τ ≤ productConditionalMean ν S (density (fun z => (g z).re)) x ∧
      (∀ k, k ≤ r → Real.sqrt (productANOVAEnergy ν (Finset.univ.powersetCard k)
        (fun y => (4 * level * (v + τ))⁻¹ * productSectionAverage ν S S x (density (fun z => (h z).re)) y)) ≤
          (16 * (P + 2)) ^ (2 * k)) ∧
      (∀ k, k ≤ r → Real.sqrt (productANOVAEnergy ν (Finset.univ.powersetCard k)
        (fun y => (2 * (v + τ))⁻¹ * productSectionAverage ν S S x (density (fun z => (g z).re)) y)) ≤
          (16 * (P + 2)) ^ (2 * k)) ∧
      Real.sqrt (productANOVAEnergy ν (lowDegreeCoordinateSets {i // i ∉ K} b)
        (fun y => (4 * level * (v + τ))⁻¹ * productSectionAverage ν S S x (density (fun z => (h z).re)) y)) ≤
          3 * Real.exp (L + T) ∧
      Real.sqrt (productANOVAEnergy ν (lowDegreeCoordinateSets {i // i ∉ K} b)
        (fun y => (2 * (v + τ))⁻¹ * productSectionAverage ν S S x (density (fun z => (g z).re)) y)) ≤
          3 * Real.exp (L + T) := by
  have hQ : 0 < M.lcm (∏ i ∈ K, q i) :=
    Nat.pos_of_ne_zero (Nat.lcm_ne_zero hM.ne'
      (Finset.prod_pos (fun i _ => Nat.pos_of_ne_zero (NeZero.ne (q i)))).ne')
  have hQcop : ∀ i : {i // i ∉ K}, (M.lcm (∏ k ∈ K, q k)).Coprime (q i.val) :=
    fun i => selectedCombined_coprime_outside q hpair M K hcop i.val i.property
  have hpair' : Pairwise (fun i k : {i // i ∉ K} => (q i.val).Coprime (q k.val)) :=
    fun i k hik => hpair (fun heq => hik (Subtype.ext heq))
  have hne := residuePrimeCoordinateCell_lcm_nonempty lo N M a q hpair K base u
  have hmods := fun i : {i // i ∉ K} => hmoduli i.val i.property
  have hbase := residuePrimeDensity_close_of_lengths lo N (M.lcm (∏ i ∈ K, q i))
    (fun k => (u.val k).val) hne (fun i : {i // i ∉ K} => q i.val) hQ hQcop hpair'
    (max ((j + r) * (moment + 1)) (2 * b + j)) modLog dimLog errorLog η
    hmodLog hη.le herror hmods hdim hlength
  have hrank : j + r ≤ max ((j + r) * (moment + 1)) (2 * b + j) := by
    have hmul : j + r ≤ (j + r) * (moment + 1) := by
      calc
        j + r = (j + r) * 1 := (Nat.mul_one _).symm
        _ ≤ (j + r) * (moment + 1) := Nat.mul_le_mul_left _ (by omega)
    exact hmul.trans (le_max_left _ _)
  have herr (S : Finset {i // i ∉ K}) (hS : S.card ≤ j + r) :=
    (primeCoordinate_error_le_exp (fun i : {i // i ∉ K} => q i.val)
      (fun k => residueIndexLength (lo k) (lo k + N k) (M.lcm (∏ i ∈ K, q i)) ((u.val k).val))
      (max ((j + r) * (moment + 1)) (2 * b + j)) modLog dimLog errorLog hmodLog hmods hdim hlength
      S (hS.trans hrank)).trans herror
  exact stable_site_uniform_sections hstable hupper hM hpair hcop u hg hh hlevel hτ hδ hinc
    hη0 hη hητ hηlevel hL hT hlower hτinv hlog hrP hmoment heven hPq hqP hcount hηsmall
    herr hbase hgram

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CoordinateLeafCount
noncomputable section
namespace OAI

section

namespace Erdos3.CoordinateDecisionTree

universe u v

variable {ι : Type u} [DecidableEq ι] {Value : ι → Type v}

theorem trace_eq_of_agree (tree : CoordinateDecisionTree ι Value) (I : Finset ι)
    (base input other : ∀ i, Value i)
    (hagree : ∀ i ∈ (trace tree I base input).1, other i = input i) :
    trace tree I base other = trace tree I base input := by
  induction tree generalizing I base with
  | leaf => rfl
  | split i children ih =>
    have hi : i ∈ (trace (children (input i)) (insert i I) (Function.update base i (input i)) input).1 :=
      trace_contains _ _ _ _ (Finset.mem_insert_self _ _)
    have he : other i = input i := hagree i hi
    simp only [trace, he]
    exact ih (input i) (insert i I) (Function.update base i (input i)) hagree

theorem trace_outside (tree : CoordinateDecisionTree ι Value) (I : Finset ι)
    (base input : ∀ i, Value i) (j : ι) (hj : j ∉ (trace tree I base input).1) :
    (trace tree I base input).2 j = base j := by
  induction tree generalizing I base with
  | leaf => rfl
  | split i children ih =>
    have hji : j ≠ i := by
      intro he
      subst j
      exact hj (trace_contains (children (input i)) (insert i I)
        (Function.update base i (input i)) input (Finset.mem_insert_self _ _))
    exact (ih (input i) (insert i I) (Function.update base i (input i)) hj).trans
      (Function.update_of_ne hji _ _)

def traceCylinder (tree : CoordinateDecisionTree ι Value) (I : Finset ι)
    (base input : ∀ i, Value i) : ProductCylinder Value :=
  ProductCylinder.ofAssignment (trace tree I base input).1 (trace tree I base input).2

theorem traceCylinder_assignment (tree : CoordinateDecisionTree ι Value) (I : Finset ι)
    (base input : ∀ i, Value i) :
    (traceCylinder tree I base input).assignment base = (trace tree I base input).2 := by
  funext i
  by_cases hi : i ∈ (trace tree I base input).1
  · exact ProductCylinder.assignment_mem _ base i hi
  · change (if h : i ∈ (trace tree I base input).1 then _ else base i) = _
    rw [dite_eq_right hi]
    exact (trace_outside tree I base input i hi).symm

theorem traceCylinder_contains (tree : CoordinateDecisionTree ι Value) (I : Finset ι)
    (base input : ∀ i, Value i) (hinput : ∀ i ∈ I, input i = base i) :
    (traceCylinder tree I base input).Contains input := by
  intro i
  exact (trace_agrees tree I base input (fun j hj => (hinput j hj).symm) i i.property).symm

theorem traceCylinder_contains_iff (tree : CoordinateDecisionTree ι Value) (I : Finset ι)
    (base input other : ∀ i, Value i) (hinput : ∀ i ∈ I, input i = base i) :
    (traceCylinder tree I base input).Contains other ↔
      (∀ i ∈ I, other i = base i) ∧ traceCylinder tree I base other = traceCylinder tree I base input := by
  have htrace := trace_agrees tree I base input (fun i hi => (hinput i hi).symm)
  constructor
  · intro h
    have hagree : ∀ i ∈ (trace tree I base input).1, other i = input i := by
      intro i hi
      exact (h ⟨i, hi⟩).trans (htrace i hi)
    have heq := trace_eq_of_agree tree I base input other hagree
    refine ⟨fun i hi => (hagree i (trace_contains tree I base input hi)).trans (hinput i hi), ?_⟩
    unfold traceCylinder
    rw [heq]
  · rintro ⟨hother, heq⟩
    rw [← heq]
    exact traceCylinder_contains tree I base other hother

end Erdos3.CoordinateDecisionTree

end

section

namespace Erdos3.CoordinateDecisionTree

open scoped BigOperators Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Value : ι → Type*}
  [∀ i, Fintype (Value i)]

noncomputable def leafCylinders (tree : CoordinateDecisionTree ι Value) (I : Finset ι)
    (base : ∀ i, Value i) : Finset (ProductCylinder Value) :=
  (Finset.univ.filter (fun input : ∀ i, Value i => ∀ i ∈ I, input i = base i)).image
    (traceCylinder tree I base)

theorem mem_leafCylinders (tree : CoordinateDecisionTree ι Value) (I : Finset ι)
    (base : ∀ i, Value i) (c : ProductCylinder Value) :
    c ∈ leafCylinders tree I base ↔
      ∃ input, (∀ i ∈ I, input i = base i) ∧ traceCylinder tree I base input = c := by
  simp only [leafCylinders, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

theorem leafCylinders_contains_iff (tree : CoordinateDecisionTree ι Value) (I : Finset ι)
    (base input : ∀ i, Value i) (c : ProductCylinder Value) (hc : c ∈ leafCylinders tree I base) :
    c.Contains input ↔ (∀ i ∈ I, input i = base i) ∧ traceCylinder tree I base input = c := by
  obtain ⟨source, hs, rfl⟩ := (mem_leafCylinders tree I base c).mp hc
  exact traceCylinder_contains_iff tree I base source input hs

theorem leafCylinders_unique (tree : CoordinateDecisionTree ι Value) (I : Finset ι)
    (base input : ∀ i, Value i) (c d : ProductCylinder Value)
    (hc : c ∈ leafCylinders tree I base) (hd : d ∈ leafCylinders tree I base)
    (hci : c.Contains input) (hdi : d.Contains input) : c = d :=
  ((leafCylinders_contains_iff tree I base input c hc).mp hci).2.symm.trans
    ((leafCylinders_contains_iff tree I base input d hd).mp hdi).2

theorem leafCylinders_indicator_sum (tree : CoordinateDecisionTree ι Value) (I : Finset ι)
    (base input : ∀ i, Value i) :
    (∑ c ∈ leafCylinders tree I base, productFiberIndicator c.1 (c.assignment base) input) =
      productFiberIndicator I base input := by
  have he (c : ProductCylinder Value) (hc : c ∈ leafCylinders tree I base) :
      productFiberIndicator c.1 (c.assignment base) input =
        if (∀ i ∈ I, input i = base i) ∧ traceCylinder tree I base input = c then 1 else 0 := by
    simp only [productFiberIndicator, ← ProductCylinder.contains_iff,
      leafCylinders_contains_iff tree I base input c hc]
  calc
    _ = ∑ c ∈ leafCylinders tree I base,
        if (∀ i ∈ I, input i = base i) ∧ traceCylinder tree I base input = c then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl he
    _ = _ := by
      by_cases hi : ∀ i ∈ I, input i = base i
      · have hc : traceCylinder tree I base input ∈ leafCylinders tree I base :=
          (mem_leafCylinders tree I base _).mpr ⟨input, hi, rfl⟩
        have hvalue : productFiberIndicator I base input = 1 := by
          unfold productFiberIndicator
          exact ite_eq_left hi
        rw [hvalue, Finset.sum_eq_single (traceCylinder tree I base input)]
        · exact ite_eq_left ⟨hi, rfl⟩
        · intro c _ hne
          exact ite_eq_right (fun h => hne h.2.symm)
        · exact fun hn => False.elim (hn hc)
      · have hvalue : productFiberIndicator I base input = 0 := by
          unfold productFiberIndicator
          exact ite_eq_right hi
        rw [hvalue]
        apply Finset.sum_eq_zero
        intro c _
        exact ite_eq_right (fun h => hi h.1)

theorem leafCylinders_partition (tree : CoordinateDecisionTree ι Value) (I : Finset ι)
    (base : ∀ i, Value i) (f : (∀ i, Value i) → ℝ) (input : ∀ i, Value i) :
    (∑ c ∈ leafCylinders tree I base, productFiberIndicator c.1 (c.assignment base) input * f input) =
      productFiberIndicator I base input * f input := by
  rw [← Finset.sum_mul, leafCylinders_indicator_sum]

theorem leafCylinders_partition_empty (tree : CoordinateDecisionTree ι Value)
    (base : ∀ i, Value i) (f : (∀ i, Value i) → ℝ) (input : ∀ i, Value i) :
    (∑ c ∈ leafCylinders tree ∅ base, productFiberIndicator c.1 (c.assignment base) input * f input) = f input := by
  simpa [productFiberIndicator] using leafCylinders_partition tree ∅ base f input

theorem leafCylinders_mass_sum (tree : CoordinateDecisionTree ι Value) (I : Finset ι)
    (base : ∀ i, Value i) (w : (∀ i, Value i) → ℝ) :
    (∑ c ∈ leafCylinders tree I base, productFiberMass w c.1 (c.assignment base)) =
      productFiberMass w I base := by
  unfold productFiberMass
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, leafCylinders_indicator_sum]

end Erdos3.CoordinateDecisionTree

end

section

namespace Erdos3.CoordinateDecisionTree

open scoped BigOperators Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Y : ι → Type*}
  [∀ i, Fintype (Y i)]
  {Good : Finset ι → (∀ i, Y i) → Prop}
  {tree : CoordinateDecisionTree ι Y} {I : Finset ι} {base : ∀ i, Y i} {d : ℕ}

theorem Valid.leaf_good (h : Valid Good I base tree d)
    (c : ProductCylinder Y) (hc : c ∈ leafCylinders tree I base) :
    Good c.1 (c.assignment base) := by
  obtain ⟨input, _, rfl⟩ := (mem_leafCylinders tree I base c).mp hc
  rw [traceCylinder_assignment]
  exact h.trace_good input

theorem Valid.leaf_card_le (h : Valid Good I base tree d)
    (c : ProductCylinder Y) (hc : c ∈ leafCylinders tree I base) : c.1.card ≤ I.card + d := by
  obtain ⟨input, _, rfl⟩ := (mem_leafCylinders tree I base c).mp hc
  exact h.trace_card_le input

theorem Valid.leafCylinders_subset_bounded (h : Valid Good I base tree d)
    {A : ℕ} (hA : I.card + d ≤ A) :
    leafCylinders tree I base ⊆ ProductCylinder.bounded (X := Y) A := by
  intro c hc
  exact (ProductCylinder.mem_bounded A c).mpr ((h.leaf_card_le c hc).trans hA)

theorem Valid.leafCylinders_card_le_exp (h : Valid Good I base tree d)
    {A : ℕ} (hA : I.card + d ≤ A) {P W : ℝ} (hP : 0 ≤ P) (hW : 0 ≤ W)
    (hcount : (Fintype.card ι : ℝ) ≤ Real.exp P)
    (hY : ∀ i, (Fintype.card (Y i) : ℝ) ≤ Real.exp W) :
    ((leafCylinders tree I base).card : ℝ) ≤ Real.exp ((A : ℝ) * (P + W + 1)) :=
  (Nat.cast_le.mpr (Finset.card_le_card (h.leafCylinders_subset_bounded hA))).trans
    (ProductCylinder.bounded_card_le_exp hP hW hcount hY A)

noncomputable def leafSourceAssignments (X : ι → Type*) [∀ i, Fintype (X i)]
    (tree : CoordinateDecisionTree ι Y) (I : Finset ι) (base : ∀ i, Y i) :
    Finset (Σ c : ProductCylinder Y, ∀ i : c.1, X i.val) :=
  (leafCylinders tree I base).sigma (fun _c => Finset.univ)

theorem mem_leafSourceAssignments (X : ι → Type*) [∀ i, Fintype (X i)]
    (tree : CoordinateDecisionTree ι Y) (I : Finset ι) (base : ∀ i, Y i)
    (z : Σ c : ProductCylinder Y, ∀ i : c.1, X i.val) :
    z ∈ leafSourceAssignments X tree I base ↔ z.1 ∈ leafCylinders tree I base := by
  simp only [leafSourceAssignments, Finset.mem_sigma, Finset.mem_univ, and_true]

theorem Valid.leafSourceAssignments_card_le_exp (h : Valid Good I base tree d)
    (X : ι → Type*) [∀ i, Fintype (X i)] {A : ℕ} (hA : I.card + d ≤ A)
    {P V W : ℝ} (hP : 0 ≤ P) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hcount : (Fintype.card ι : ℝ) ≤ Real.exp P)
    (hX : ∀ i, (Fintype.card (X i) : ℝ) ≤ Real.exp V)
    (hY : ∀ i, (Fintype.card (Y i) : ℝ) ≤ Real.exp W) :
    ((leafSourceAssignments X tree I base).card : ℝ) ≤
      Real.exp ((A : ℝ) * (P + V + W + 1)) := by
  have hleaves := h.leafCylinders_card_le_exp hA hP hW hcount hY
  have hcard : ((leafSourceAssignments X tree I base).card : ℝ) =
      ∑ c ∈ leafCylinders tree I base, (Fintype.card (∀ i : c.1, X i.val) : ℝ) := by
    simp only [leafSourceAssignments, Finset.card_sigma, Finset.card_univ, Nat.cast_sum]
  rw [hcard]
  calc
    _ ≤ ∑ _c ∈ leafCylinders tree I base, Real.exp ((A : ℝ) * V) := by
      apply Finset.sum_le_sum
      intro c hc
      exact partial_assignment_card_le_exp hV hX c.1 ((h.leaf_card_le c hc).trans hA)
    _ = ((leafCylinders tree I base).card : ℝ) * Real.exp ((A : ℝ) * V) := by simp
    _ ≤ Real.exp ((A : ℝ) * (P + W + 1)) * Real.exp ((A : ℝ) * V) :=
      mul_le_mul_of_nonneg_right hleaves (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Erdos3.CoordinateDecisionTree

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ResidueBaselineBounds
noncomputable section
namespace OAI

section

namespace Erdos3

theorem residuePrimeCoordinateMean_re_le_one {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (g : (σ → ℤ) → ℂ) (lo : σ → ℤ) (N : σ → ℕ)
    (M : ℕ) (a : σ → ℤ) (q : ι → ℕ) (K : Finset ι) (base : ∀ i, σ → ZMod (q i))
    (hg : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ (g z).re ∧ (g z).re ≤ 1) :
    (residuePrimeCoordinateMean g lo N M a q K base).re ≤ 1 := by
  have ha : ∀ z ∈ translatedIntegerBox lo N, |(g z).re| ≤ 1 := by
    intro z hz
    rw [abs_of_nonneg (hg z hz).1]
    exact (hg z hz).2
  have h := residuePrimeCoordinateRealMean_bound (fun z => (g z).re) lo N M a q K base 1 zero_le_one ha
  rw [← residuePrimeCoordinateMean_re] at h
  exact (le_abs_self _).trans h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.StableResidueKernelTotal
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

set_option maxHeartbeats 350000 in
theorem stable_residue_kernel_total {Ω ι σ : Type*}
    [Fintype Ω]
    [Fintype ι] [LinearOrder ι] [Fintype σ] [DecidableEq σ]
    {h g : (σ → ℤ) → ℂ} {lo a : σ → ℤ} {N : σ → ℕ} {M : ℕ} {q : ι → ℕ}
    [∀ i, NeZero (q i)] {j r b moment : ℕ} {level inc δ η τ L T P : ℝ} {K : Finset ι}
    {base : ∀ i, σ → ZMod (q i)}
    {X : {i // i ∉ K} → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (μ : ∀ i, FiniteProbabilityWeights (X i)) (p : FiniteProbabilityWeights Ω)
    (F : Ω → ∀ i, X i) (sourceBase : ∀ i, X i)
    (siteBase : ∀ i : {i // i ∉ K}, σ → ZMod (q i.val))
    {regK κ ε ξ shell Q : ℝ} {w rem : Ω → ℝ} {cs : List (ProductCylinder X)}
    (hchain : CylinderRemovalChain μ sourceBase p F regK τ j r w rem cs)
    (hμ : ∀ i x, 0 < (μ i).weight x) (hregK : 1 ≤ regK)
    (hw : ∀ z, 0 ≤ w z ∧ w z ≤ 1) (hrem : ∀ z, 0 ≤ rem z ∧ rem z ≤ 1) (hmass : p.mean rem ≤ τ)
    (hstable : ResiduePrimeCoordinateStable g lo N M a q (j + r) δ K base)
    (hupper : PrimeRefinementUpperBound h g lo N M a q (j + r) level inc δ K base)
    (hM : 0 < M) (hpair : Pairwise (fun i k => (q i).Coprime (q k)))
    (hcop : ∀ i ∉ K, M.Coprime (q i)) (u : ResiduePrimeCoordinateCell lo N M a q K base)
    (hg : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ (g z).re ∧ (g z).re ≤ 1)
    (hh : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ (h z).re ∧ (h z).re ≤ 1)
    (hlevel : 0 < level) (hτ : 0 < τ) (hδ : δ ≤ τ / 8) (hinc : inc ≤ level * τ / 8)
    (hη0 : 0 ≤ η) (hη : η < 1) (hητ : η ≤ τ / 8) (hηlevel : η ≤ level * τ / 8)
    (hL : 0 ≤ L) (hT : 0 ≤ T) (hlower : Real.exp (-L) ≤ level) (hτinv : τ⁻¹ ≤ Real.exp T)
    (hlog : L + T + 2 ≤ P) (hrP : ((j + r : ℕ) : ℝ) ≤ P)
    (hmoment : 2 ≤ moment) (heven : Even moment) (hPq : P ≤ (moment : ℝ)) (hqP : (moment : ℝ) ≤ P + 2)
    (hcount : (Fintype.card ι : ℝ) ≤ Real.exp P)
    (hηsmall : η ≤ (1 / 2) * Real.exp (-((P + 3) ^ 3)))
    (herror : ∀ S : Finset {i // i ∉ K}, S.card ≤ j + r →
      2 * (∑ k, ((∏ i ∈ S, q i.val : ℕ) : ℝ) /
        residueIndexLength (lo k) (lo k + N k) (M.lcm (∏ i ∈ K, q i)) ((u.val k).val)) ≤ η)
    (hclose : ProductMarginalsClose (primeCoordinateReference (σ := σ) (fun i : {i // i ∉ K} => q i.val))
      (residuePrimeCoordinateDensity lo N (M.lcm (∏ i ∈ K, q i)) (fun k => (u.val k).val)
        (residuePrimeCoordinateCell_lcm_nonempty lo N M a q hpair K base u)
        (fun i : {i // i ∉ K} => q i.val) (fun _ => 1)) η
      (max ((j + r) * (moment + 1)) (2 * b + j)))
    (hgram : 2 * η * ((lowDegreeCoordinateSets {i // i ∉ K} b).card : ℝ) ^ 2 *
      (4 : ℝ) ^ b * (1 + η) ^ 2 ≤ 1)
    (hsourceclose : ProductMarginalsClose μ (observedProductDensity μ p F (fun _ => 1)) η
      (max ((j + r) * (moment + 1)) (2 * b + j)))
    (hresGram : 2 * η * ((lowDegreeCoordinateSets {i // i ∉ K} b).card : ℝ) ^ 2 *
      (4 : ℝ) ^ b * (1 + η) ^ 2 ≤ τ)
    (kernel : ∀ i : {i // i ∉ K}, X i → FiniteProbabilityWeights (σ → ZMod (q i.val)))
    (C : {i // i ∉ K} → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hbound : ∀ i : {i // i ∉ K}, ∀ f : (σ → ZMod (q i.val)) → ℝ,
      (primeCoordinateReference (σ := σ) (fun i : {i // i ∉ K} => q i.val) i).mean f = 0 →
      (μ i).mean (fun x => (kernel i x).mean f ^ 2) ≤ C i *
        (primeCoordinateReference (σ := σ) (fun i : {i // i ∉ K} => q i.val) i).mean (fun y => f y ^ 2))
    (hK : ∀ i : {i // i ∉ K}, ∀ f : (σ → ZMod (q i.val)) → ℝ, (μ i).mean (fun x => (kernel i x).mean f) =
      (primeCoordinateReference (σ := σ) (fun i : {i // i ∉ K} => q i.val) i).mean f)
    (hε : 0 ≤ ε) (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hslack : ξ * (2 + ε) ≤ ε)
    (hκ0 : 0 ≤ κ) (hκhalf : κ ≤ 1 / 2) (hcap : ∀ i, C i ≤ κ ^ 2)
    (hlow : κ * (8 * (1 + regK) * (P + 2)) ^ 2 * (16 * (P + 2)) ^ 2 ≤ ξ / 16)
    (hrtail : CyclicCrootSisask.spectralIterations ξ (L + 2 * T + 4) ≤ r) (hrb : j + r ≤ b)
    (hshell : 0 < shell) (hb : j + CyclicCrootSisask.spectralIterations shell Q ≤ b)
    (hbudget : ((cs.zip (removedCylinderWeights F w cs)).map (fun cf =>
      (Fintype.card (∀ i : cf.1.1, σ → ZMod (q i.val.val)) : ℝ) *
        (cf.1.mass μ sourceBase (observedProductDensity μ p F cf.2) * level *
          ((residuePrimeCoordinateMean g lo N M a q K base).re + τ) * (6 + 2 * ε) *
          (2 : ℝ) ^ cf.1.1.card * (3 * τ⁻¹) * (3 * Real.exp (L + T))))).sum ≤ Real.exp Q) :
    let density := fun f => residuePrimeCoordinateDensity lo N (M.lcm (∏ i ∈ K, q i))
      (fun k => (u.val k).val) (residuePrimeCoordinateCell_lcm_nonempty lo N M a q hpair K base u)
      (fun i : {i // i ∉ K} => q i.val) f
    let ν := primeCoordinateReference (σ := σ) (fun i : {i // i ∉ K} => q i.val)
    let c := fun i => FiniteProbabilityCoupling.ofKernel (μ i) (ν i) (kernel i) (hK i)
    productTruncatedPairing c (lowDegreeCoordinateSets {i // i ∉ K} b) (observedProductDensity μ p F w)
      (fun z => density (fun x => (h x).re) z - (1 + ε) * level * density (fun x => (g x).re) z) ≤
      level * (1 + 2 * ε) * τ + shell / 16 + Real.sqrt (3 * τ) * (3 + (1 + ε) * level * 3) := by
  -- Use the same equality decision for subtype marginals and ordered estimates.
  let : LinearOrder {i // i ∉ K} :=
    { (inferInstance : LinearOrder {i // i ∉ K}) with
      toDecidableEq := inferInstance
      compare := fun a b => compareOfLessAndEq a b
      compare_eq_compareOfLessAndEq := fun _ _ => rfl }
  dsimp only
  let ν := primeCoordinateReference (σ := σ) (fun i : {i // i ∉ K} => q i.val)
  have hsite := stable_site_uniform_sections hstable hupper hM hpair hcop u hg hh hlevel hτ hδ hinc
    hη0 hη hητ hηlevel hL hT hlower hτinv hlog hrP hmoment heven hPq hqP hcount hηsmall herror hclose hgram
  have hv := residuePrimeCoordinateMean_re_nonneg g lo N M a q K base (fun z hz => (hg z hz).1)
  have hP : 0 ≤ P := (Nat.cast_nonneg (j + r)).trans hrP
  have hrP' : (r : ℝ) ≤ P := by
    have h : (r : ℝ) ≤ ((j + r : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left r j
    exact h.trans hrP
  have hlog' : Real.log (2 + τ⁻¹) ≤ P :=
    (log_two_add_le_of_le_exp (inv_nonneg.mpr hτ.le) hT hτinv).trans (by linarith)
  have houtside : (Fintype.card {i // i ∉ K} : ℝ) ≤ Real.exp P :=
    (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans hcount
  have hsampleSmall := approxMoment_small_of_exponential (Fintype.card {i // i ∉ K}) r moment τ⁻¹ P
    hP (inv_nonneg.mpr hτ.le) houtside (hτinv.trans (Real.exp_le_exp.mpr (by linarith))) hrP' hqP hηsmall
  have horder : j + r * (moment + 1) ≤ (j + r) * (moment + 1) := by nlinarith
  have hsample := hchain.uniform_section_bounds hμ hregK hτ hη0 hη.le hmoment heven hrP' hlog' hPq hqP
    hsampleSmall (ProductMarginalsClose.mono μ hsourceclose
      (max_le (horder.trans (le_max_left _ _)) (le_max_right _ _))) hgram hw
  have hne := residuePrimeCoordinateCell_lcm_nonempty lo N M a q hpair K base u
  have hHnorm := residuePrimeDensity_norm_le_three lo N (M.lcm (∏ i ∈ K, q i))
    (fun k => (u.val k).val) hne (fun i : {i // i ∉ K} => q i.val) (fun z => (h z).re) hh
    hη0 hη.le (lowDegreeCoordinateSets {i // i ∉ K} b)
    (fun S hS => (mem_lowDegreeCoordinateSets _ b S).mp hS)
    (ProductMarginalsClose.mono ν hclose (by omega)) hgram
  have hGnorm := residuePrimeDensity_norm_le_three lo N (M.lcm (∏ i ∈ K, q i))
    (fun k => (u.val k).val) hne (fun i : {i // i ∉ K} => q i.val) (fun z => (g z).re) hg
    hη0 hη.le (lowDegreeCoordinateSets {i // i ∉ K} b)
    (fun S hS => (mem_lowDegreeCoordinateSets _ b S).mp hS)
    (ProductMarginalsClose.mono ν hclose (by omega)) hgram
  apply CylinderRemovalChain.kernel_total_pairing_le μ ν kernel C hC hbound hK hchain hμ siteBase
    (fun z => (hw z).2) hrem hmass (by positivity) (by positivity) hv hτ hlevel hε hξ hξ1 hslack
    hκ0 hκhalf hcap hlow (uniform_section_norm_product_le_exp hτ hτinv) hrtail hrb hη0
    (ProductMarginalsClose.mono μ hsourceclose (by omega)) hresGram
    _ _ hHnorm hGnorm hshell hb hbudget
  intro cf hcf
  obtain ⟨hwl, hwn⟩ := hsample cf hcf
  refine ⟨fun k _ hk => hwl k hk, hwn, ?_⟩
  intro z
  obtain ⟨hHm, hGm, hhl, hgl, hhn, hgn⟩ := hsite cf.1.1 (hchain.removed_size_mass cf hcf).1
    (productSubtypePoint cf.1.1 z siteBase)
  exact ⟨hHm, hGm, fun k _ hk => hhl k hk, fun k _ hk => hgl k hk, hhn, hgn⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.RetainedPhysicalCRT
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

variable {J I : Type*} [Fintype J] [Fintype I] {q : ℕ} [NeZero q]

noncomputable def affineSampleKernel (z : Option J × I → ZMod q) : FiniteProbabilityWeights (I → ZMod q) :=
  residueAffineKernel (q := q) (affineSampleAlphabetEquiv z)

theorem affineSampleKernel_mean (z : Option J × I → ZMod q) (f : (I → ZMod q) → ℝ) :
    (affineSampleKernel z).mean f =
      𝔼 t : J → ZMod q, f (fun i => z (none, i) + ∑ j, t j * z (some j, i)) := by
  rw [affineSampleKernel, residueAffineKernel_mean]
  unfold residueColumnRealAverage
  apply Finset.expect_congr rfl
  intro t _
  change f ((fun i => z (none, i)) + ∑ j, t j • (fun i => z (some j, i))) = _
  congr 1
  funext i
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem affineSampleKernel_preserves_mean (f : (I → ZMod q) → ℝ) :
    (FiniteProbabilityWeights.uniform (Option J × I → ZMod q)).mean
      (fun z => (affineSampleKernel z).mean f) = (FiniteProbabilityWeights.uniform (I → ZMod q)).mean f := by
  unfold affineSampleKernel
  rw [affineSampleAlphabet_mean
    (fun z : (J → I → ZMod q) × (I → ZMod q) => (residueAffineKernel (q := q) z).mean f)]
  exact residueAffineKernel_preserves_mean f

noncomputable def affineSampleCoupling :
    FiniteProbabilityCoupling (FiniteProbabilityWeights.uniform (Option J × I → ZMod q))
      (FiniteProbabilityWeights.uniform (I → ZMod q)) :=
  FiniteProbabilityCoupling.ofKernel _ _ affineSampleKernel affineSampleKernel_preserves_mean

theorem affineSampleKernel_centered_sq {p a : ℕ} (hp : p.Prime) (hq : q = p ^ a)
    (f : (I → ZMod q) → ℝ) (hf : (FiniteProbabilityWeights.uniform (I → ZMod q)).mean f = 0) :
    (FiniteProbabilityWeights.uniform (Option J × I → ZMod q)).mean
      (fun z => (affineSampleKernel z).mean f ^ 2) ≤
      (p : ℝ)⁻¹ ^ Fintype.card J * (FiniteProbabilityWeights.uniform (I → ZMod q)).mean (fun x => f x ^ 2) := by
  unfold affineSampleKernel
  rw [affineSampleAlphabet_mean
    (fun z : (J → I → ZMod q) × (I → ZMod q) => (residueAffineKernel (q := q) z).mean f ^ 2)]
  have hcard : Fintype.card (I → ZMod q) = p ^ (a * Fintype.card I) := by simp [hq, pow_mul]
  exact residueAffineKernel_centered_sq hp hcard f hf

omit [Fintype I] in
theorem affinePrimeCoordinateObservation_site {ι : Type*} (qs : ι → ℕ) [∀ i, NeZero (qs i)]
    (t : J → ℤ) (z : Option J × I → ℤ) (i : ι) :
    primeCoordinateObservation qs (BooleanCubeKernel.integerPhysicalSite t z) i =
      (affinePrimeCoordinateObservation qs z i).2 +
        residueColumnMap (q := qs i) (affinePrimeCoordinateObservation qs z i).1 (fun j => (t j : ZMod (qs i))) := by
  funext k
  simp only [primeCoordinateObservation, BooleanCubeKernel.integerPhysicalSite, Int.cast_add,
    Int.cast_sum, Int.cast_mul, affinePrimeCoordinateObservation_apply, Pi.add_apply,
    residueColumnMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {J I : Type*} [Fintype J] [Fintype I] {q : ℕ} [NeZero q]

theorem affineSampleFixedParameter_mean (t : J → ZMod q) (f : (I → ZMod q) → ℝ) :
    (FiniteProbabilityWeights.uniform (Option J × I → ZMod q)).mean
      (fun z => f ((affineSampleAlphabetEquiv z).2 +
        residueColumnMap (q := q) (affineSampleAlphabetEquiv z).1 t)) =
      (FiniteProbabilityWeights.uniform (I → ZMod q)).mean f := by
  rw [affineSampleAlphabet_mean
    (fun z : (J → I → ZMod q) × (I → ZMod q) => f (z.2 + residueColumnMap (q := q) z.1 t))]
  rw [residueAffineSource, FiniteProbabilityWeights.mean_prod]
  have hs (V : J → I → ZMod q) :
      (FiniteProbabilityWeights.uniform (I → ZMod q)).mean
        (fun x => f (x + residueColumnMap (q := q) V t)) =
      (FiniteProbabilityWeights.uniform (I → ZMod q)).mean f :=
    FiniteProbabilityWeights.uniform_mean_equiv (Equiv.addRight (residueColumnMap (q := q) V t)) f
  simp only [hs, FiniteProbabilityWeights.mean_const]

noncomputable def affineSampleParameterKernel (π : FiniteProbabilityWeights (J → ZMod q))
    (z : Option J × I → ZMod q) : FiniteProbabilityWeights (I → ZMod q) :=
  π.fiberLaw (fun t => (affineSampleAlphabetEquiv z).2 +
    residueColumnMap (q := q) (affineSampleAlphabetEquiv z).1 t)

theorem affineSampleParameterKernel_mean (π : FiniteProbabilityWeights (J → ZMod q))
    (z : Option J × I → ZMod q) (f : (I → ZMod q) → ℝ) :
    (affineSampleParameterKernel π z).mean f =
      π.mean (fun t => f ((affineSampleAlphabetEquiv z).2 +
        residueColumnMap (q := q) (affineSampleAlphabetEquiv z).1 t)) :=
  π.fiberLaw_mean _ f

theorem affineSampleParameterKernel_preserves_mean (π : FiniteProbabilityWeights (J → ZMod q))
    (f : (I → ZMod q) → ℝ) :
    (FiniteProbabilityWeights.uniform (Option J × I → ZMod q)).mean
      (fun z => (affineSampleParameterKernel π z).mean f) =
      (FiniteProbabilityWeights.uniform (I → ZMod q)).mean f := by
  simp only [affineSampleParameterKernel_mean]
  rw [FiniteProbabilityWeights.mean_comm]
  simp only [affineSampleFixedParameter_mean, FiniteProbabilityWeights.mean_const]

noncomputable def affineSampleParameterCoupling (π : FiniteProbabilityWeights (J → ZMod q)) :
    FiniteProbabilityCoupling (FiniteProbabilityWeights.uniform (Option J × I → ZMod q))
      (FiniteProbabilityWeights.uniform (I → ZMod q)) :=
  FiniteProbabilityCoupling.ofKernel _ _ (affineSampleParameterKernel π)
    (affineSampleParameterKernel_preserves_mean π)

theorem affineSampleParameterKernel_uniform (z : Option J × I → ZMod q) :
    affineSampleParameterKernel (FiniteProbabilityWeights.uniform (J → ZMod q)) z = affineSampleKernel z := rfl

end Erdos3

end

section

namespace Erdos3

open scoped Classical

theorem inverse_prime_power_le_square {p ell : ℕ} {κ : ℝ}
    (hp : p.Prime) (hell : 2 ≤ ell) (_hκ : 0 ≤ κ) (hlarge : (p : ℝ)⁻¹ ≤ κ) :
    (p : ℝ)⁻¹ ^ ell ≤ κ ^ 2 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hi1 : (p : ℝ)⁻¹ ≤ 1 := by
    simpa only [one_div, inv_one] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hp1
  exact (pow_le_pow_of_le_one (inv_nonneg.mpr (Nat.cast_nonneg p)) hi1 hell).trans
    (pow_le_pow_left₀ (inv_nonneg.mpr (Nat.cast_nonneg p)) hlarge 2)

theorem affineSampleKernel_centered_sq_of_inverse_le {J I : Type*} [Fintype J] [Fintype I]
    {q p a : ℕ} [NeZero q] {κ : ℝ} (hp : p.Prime) (hq : q = p ^ a)
    (hJ : 2 ≤ Fintype.card J) (hκ : 0 ≤ κ) (hlarge : (p : ℝ)⁻¹ ≤ κ)
    (f : (I → ZMod q) → ℝ) (hf : (FiniteProbabilityWeights.uniform (I → ZMod q)).mean f = 0) :
    (FiniteProbabilityWeights.uniform (Option J × I → ZMod q)).mean
      (fun z => (affineSampleKernel z).mean f ^ 2) ≤
      κ ^ 2 * (FiniteProbabilityWeights.uniform (I → ZMod q)).mean (fun y => f y ^ 2) := by
  exact (affineSampleKernel_centered_sq hp hq f hf).trans
    (mul_le_mul_of_nonneg_right (inverse_prime_power_le_square hp hJ hκ hlarge)
      ((FiniteProbabilityWeights.uniform (I → ZMod q)).mean_nonneg (fun _ => sq_nonneg _)))

theorem residue_function_alphabet_card_le_exp {I : Type*} [Fintype I] {q : ℕ} [NeZero q]
    {B : ℝ} (hq : (q : ℝ) ≤ Real.exp B) :
    (Fintype.card (I → ZMod q) : ℝ) ≤ Real.exp ((Fintype.card I : ℝ) * B) := by
  simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg q) hq _).trans_eq (Real.exp_nat_mul _ _).symm

end Erdos3

end

section

namespace Erdos3

open scoped Classical

noncomputable def affineSampleProductCoupling {ι J σ : Type*} [Fintype J] [Fintype σ]
    (q : ι → ℕ) [∀ i, NeZero (q i)] :
    ∀ i, FiniteProbabilityCoupling
      (primeCoordinateReference (σ := Option J × σ) q i)
      (primeCoordinateReference (σ := σ) q i) :=
  fun i => affineSampleCoupling (J := J) (I := σ) (q := q i)

noncomputable def affineResidueTruncatedPairing {ι J σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype J] [Fintype σ] (q : ι → ℕ) [∀ i, NeZero (q i)]
    (D : Finset (Finset ι)) (w : (∀ i, Option J × σ → ZMod (q i)) → ℝ)
    (f : (∀ i, σ → ZMod (q i)) → ℝ) : ℝ :=
  productTruncatedPairing (affineSampleProductCoupling (J := J) (σ := σ) q) D w f

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {J : Type*} [Fintype J] {q : ℕ} [NeZero q]

noncomputable def affinePeriodParameterLaw (D : ℕ) (a : J → ℤ) :
    FiniteProbabilityWeights (J → ZMod q) :=
  (FiniteProbabilityWeights.uniform (J → ZMod q)).fiberLaw
    (fun s j => (a j : ZMod q) + (D : ZMod q) * s j)

theorem affinePeriodParameterLaw_mean (D : ℕ) (a : J → ℤ)
    (f : (J → ZMod q) → ℝ) :
    (affinePeriodParameterLaw D a).mean f =
      (FiniteProbabilityWeights.uniform (J → ZMod q)).mean
        (fun s => f (fun j => (a j : ZMod q) + (D : ZMod q) * s j)) :=
  FiniteProbabilityWeights.fiberLaw_mean _ _ _

theorem affinePeriodParameterLaw_uniform (D : ℕ) (a : J → ℤ) (hD : D.Coprime q) :
    affinePeriodParameterLaw (q := q) D a =
      FiniteProbabilityWeights.uniform (J → ZMod q) := by
  let e : (J → ZMod q) ≃ (J → ZMod q) :=
    Equiv.piCongrRight (fun j => (ZMod.unitOfCoprime D hD).mulLeft.trans
      (Equiv.addLeft (a j : ZMod q)))
  have hm (f : (J → ZMod q) → ℝ) :
      (affinePeriodParameterLaw D a).mean f =
        (FiniteProbabilityWeights.uniform (J → ZMod q)).mean f := by
    rw [affinePeriodParameterLaw_mean]
    exact FiniteProbabilityWeights.uniform_mean_equiv e f
  apply FiniteProbabilityWeights.eq_of_weight_eq
  intro x
  have h := hm (fun y => if y = x then (1 : ℝ) else 0)
  simpa only [FiniteProbabilityWeights.mean, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h

omit [Fintype J] [NeZero q] in
theorem affinePeriodParameterLaw_integer (D : ℕ) (a s : J → ℤ) :
    (fun j => ((a j + (D : ℤ) * s j : ℤ) : ZMod q)) =
      (fun j => (a j : ZMod q) + (D : ZMod q) * (s j : ZMod q)) := by
  funext j
  push_cast
  rfl

end Erdos3

end

section

namespace Erdos3

open scoped Classical

theorem affineSampleParameterKernel_centered_bound {ι J I : Type*}
    [DecidableEq ι] [Fintype J] [Fintype I]
    (p q a : ι → ℕ) [∀ i, NeZero (q i)]
    (hp : ∀ i, (p i).Prime) (hq : ∀ i, q i = p i ^ a i) (A : Finset ι)
    (π : ∀ i, FiniteProbabilityWeights (J → ZMod (q i)))
    (hπ : ∀ i ∉ A, π i = FiniteProbabilityWeights.uniform (J → ZMod (q i)))
    (i : ι) (f : (I → ZMod (q i)) → ℝ)
    (hf : (FiniteProbabilityWeights.uniform (I → ZMod (q i))).mean f = 0) :
    (FiniteProbabilityWeights.uniform (Option J × I → ZMod (q i))).mean
      (fun z => (affineSampleParameterKernel (π i) z).mean f ^ 2) ≤
      (if i ∈ A then 1 else (p i : ℝ)⁻¹ ^ Fintype.card J) *
        (FiniteProbabilityWeights.uniform (I → ZMod (q i))).mean (fun x => f x ^ 2) := by
  by_cases hi : i ∈ A
  · rw [ite_eq_left hi, one_mul]
    exact finiteKernel_contraction_sq _ _ _ (affineSampleParameterKernel_preserves_mean (π i)) f
  · rw [ite_eq_right hi, hπ i hi]
    simp only [affineSampleParameterKernel_uniform]
    exact affineSampleKernel_centered_sq (hp i) (hq i) f hf

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem affine_leaf_source_assignments_card_le_exp {ι J σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype J] [Fintype σ]
    (q : ι → ℕ) [∀ i, NeZero (q i)]
    {Good : Finset ι → (∀ i, σ → ZMod (q i)) → Prop}
    {tree : CoordinateDecisionTree ι (fun i => σ → ZMod (q i))}
    {I : Finset ι} {base : ∀ i, σ → ZMod (q i)} {d A : ℕ}
    (h : CoordinateDecisionTree.Valid Good I base tree d) (hA : I.card + d ≤ A)
    {P modLog : ℝ} (hP : 0 ≤ P) (hmodLog : 0 ≤ modLog)
    (hcount : (Fintype.card ι : ℝ) ≤ Real.exp P)
    (hmoduli : ∀ i, (q i : ℝ) ≤ Real.exp modLog) :
    ((CoordinateDecisionTree.leafSourceAssignments (fun i => Option J × σ → ZMod (q i)) tree I base).card : ℝ) ≤
      Real.exp ((A : ℝ) * (P + (Fintype.card (Option J × σ) : ℝ) * modLog +
        (Fintype.card σ : ℝ) * modLog + 1)) := by
  exact h.leafSourceAssignments_card_le_exp (fun i => Option J × σ → ZMod (q i)) hA hP
    (by positivity) (by positivity) hcount
    (fun i => by simpa only [Fintype.card_fun, ZMod.card] using
      residue_function_alphabet_card_le_exp (I := Option J × σ) (q := q i) (hmoduli i))
    (fun i => residue_function_alphabet_card_le_exp (I := σ) (q := q i) (hmoduli i))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {ι J σ : Type*} [Fintype J] [Fintype σ]
  (q : ι → ℕ) [∀ i, NeZero (q i)]

noncomputable def affineParameterProductCoupling
    (π : ∀ i, FiniteProbabilityWeights (J → ZMod (q i))) :
    ∀ i, FiniteProbabilityCoupling
      (primeCoordinateReference (σ := Option J × σ) q i)
      (primeCoordinateReference (σ := σ) q i) :=
  fun i => affineSampleParameterCoupling (π i)

theorem affineSampleParameterCoupling_uniform {q : ℕ} [NeZero q] :
    affineSampleParameterCoupling (I := σ) (FiniteProbabilityWeights.uniform (J → ZMod q)) =
      affineSampleCoupling := rfl

theorem affineSampleParameterKernel_sq (i : ι)
    (π : FiniteProbabilityWeights (J → ZMod (q i))) (f : (σ → ZMod (q i)) → ℝ) :
    (primeCoordinateReference (σ := Option J × σ) q i).mean
      (fun z => (affineSampleParameterKernel π z).mean f ^ 2) ≤
      (primeCoordinateReference (σ := σ) q i).mean (fun y => f y ^ 2) := by
  calc
    _ ≤ (primeCoordinateReference (σ := Option J × σ) q i).mean
        (fun z => (affineSampleParameterKernel π z).mean (fun y => f y ^ 2)) :=
      FiniteProbabilityWeights.mean_mono _ (fun z => (affineSampleParameterKernel π z).mean_square_le f)
    _ = _ := affineSampleParameterKernel_preserves_mean π (fun y => f y ^ 2)

variable [Fintype ι] [DecidableEq ι]

theorem affineParameterProductCoupling_pairing
    (π : ∀ i, FiniteProbabilityWeights (J → ZMod (q i)))
    (w : (∀ i, Option J × σ → ZMod (q i)) → ℝ)
    (f : (∀ i, σ → ZMod (q i)) → ℝ) :
    productCouplingPairing (affineParameterProductCoupling (σ := σ) q π) w f =
      (FiniteProbabilityWeights.pi (primeCoordinateReference (σ := Option J × σ) q)).mean
        (fun z => w z * (FiniteProbabilityWeights.pi π).mean
          (fun t => f (fun i => (affineSampleAlphabetEquiv (z i)).2 +
            residueColumnMap (q := q i) (affineSampleAlphabetEquiv (z i)).1 (t i)))) := by
  change (FiniteProbabilityWeights.pi (fun i =>
    (primeCoordinateReference (σ := Option J × σ) q i).joint (affineSampleParameterKernel (π i)))).mean
      (fun z => w (fun i => (z i).1) * f (fun i => (z i).2)) = _
  rw [productJoint_mean (primeCoordinateReference (σ := Option J × σ) q)
    (fun i => affineSampleParameterKernel (π i)) (fun x y => w x * f y)]
  simp only [FiniteProbabilityWeights.mean_const_mul]
  congr 1
  funext z
  congr 1
  exact (productMean_coordinate_transport π
    (fun i => affineSampleParameterKernel (π i) (z i))
    (fun i t => (affineSampleAlphabetEquiv (z i)).2 +
      residueColumnMap (q := q i) (affineSampleAlphabetEquiv (z i)).1 t)
    (fun i g => (affineSampleParameterKernel_mean (π i) (z i) g).symm) f).symm

omit [Fintype ι] [DecidableEq ι] in
theorem affineParameterProductCoupling_outside
    (π : ∀ i, FiniteProbabilityWeights (J → ZMod (q i))) (K : Finset ι)
    (hπ : ∀ i ∉ K, π i = FiniteProbabilityWeights.uniform (J → ZMod (q i))) :
    (fun i : {i // i ∉ K} => affineParameterProductCoupling (σ := σ) q π i.val) =
      affineSampleProductCoupling (J := J) (σ := σ) (fun i : {i // i ∉ K} => q i.val) := by
  funext i
  change affineSampleParameterCoupling (π i.val) = affineSampleCoupling
  rw [hπ i.val i.property]
  rfl

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
  (q : ι → ℕ) [∀ i, NeZero (q i)] [NeZero (∏ i, q i)]
  (hpair : Pairwise (fun i k => (q i).Coprime (q k)))

noncomputable def affineParameterCRTequiv :
    (J → ZMod (∏ i, q i)) ≃ (∀ i, J → ZMod (q i)) :=
  (Equiv.piCongrRight (fun _ : J => (ZMod.prodEquivPi q hpair).toEquiv)).trans
    (Equiv.piComm (fun (_ : J) i => ZMod (q i)))

omit [DecidableEq ι] [Fintype J] [∀ i, NeZero (q i)] [NeZero (∏ i, q i)] in
theorem affineParameterCRTequiv_apply (s : J → ZMod (∏ i, q i)) (i : ι) (j : J) :
    affineParameterCRTequiv q hpair s i j =
      (ZMod.castHom (Finset.dvd_prod_of_mem q (Finset.mem_univ i)) (ZMod (q i))) (s j) :=
  ZMod.prodEquivPi_apply q hpair (s j) i

theorem affineParameterCRT_mean (f : (∀ i, J → ZMod (q i)) → ℝ) :
    (FiniteProbabilityWeights.uniform (J → ZMod (∏ i, q i))).mean
      (fun s => f (affineParameterCRTequiv q hpair s)) =
      (FiniteProbabilityWeights.pi (fun i => FiniteProbabilityWeights.uniform (J → ZMod (q i)))).mean f := by
  rw [FiniteProbabilityWeights.uniform_mean_equiv (affineParameterCRTequiv q hpair) f]
  have hweight : FiniteProbabilityWeights.uniform (∀ i, J → ZMod (q i)) =
      FiniteProbabilityWeights.pi (fun i => FiniteProbabilityWeights.uniform (J → ZMod (q i))) := by
    apply FiniteProbabilityWeights.eq_of_weight_eq
    intro x
    change (Fintype.card (∀ i, J → ZMod (q i)) : ℝ)⁻¹ =
      ∏ i, (Fintype.card (J → ZMod (q i)) : ℝ)⁻¹
    rw [Fintype.card_pi, Nat.cast_prod, Finset.prod_inv_distrib]
  rw [hweight]

theorem affinePeriodParameterLaw_CRT (D : ℕ) (a : J → ℤ)
    (f : (∀ i, J → ZMod (q i)) → ℝ) :
    (FiniteProbabilityWeights.uniform (J → ZMod (∏ i, q i))).mean
      (fun s => f (fun i j => (a j : ZMod (q i)) +
        (D : ZMod (q i)) * affineParameterCRTequiv q hpair s i j)) =
      (FiniteProbabilityWeights.pi (fun i => affinePeriodParameterLaw (q := q i) D a)).mean f := by
  rw [affineParameterCRT_mean q hpair
    (fun s => f (fun i j => (a j : ZMod (q i)) + (D : ZMod (q i)) * s i j))]
  exact productMean_coordinate_transport
    (fun i => FiniteProbabilityWeights.uniform (J → ZMod (q i)))
    (fun i => affinePeriodParameterLaw (q := q i) D a)
    (fun i s j => (a j : ZMod (q i)) + (D : ZMod (q i)) * s j)
    (fun i g => (affinePeriodParameterLaw_mean D a g).symm) f

omit [DecidableEq ι] [Fintype J] [∀ i, NeZero (q i)] in
theorem affineParameterCRTequiv_integer (s : J → ZMod (∏ i, q i)) (i : ι) (j : J) :
    affineParameterCRTequiv q hpair s i j = ((s j).val : ZMod (q i)) := by
  rw [affineParameterCRTequiv_apply]
  have h := map_natCast (ZMod.castHom (Finset.dvd_prod_of_mem q (Finset.mem_univ i)) (ZMod (q i))) (s j).val
  simpa only [ZMod.natCast_zmod_val] using h

include hpair in
theorem affinePeriodParameterLaw_CRT_integer (D : ℕ) (a : J → ℤ)
    (f : (∀ i, J → ZMod (q i)) → ℝ) :
    (FiniteProbabilityWeights.uniform (J → ZMod (∏ i, q i))).mean
      (fun s => f (fun i j => ((a j + (D : ℤ) * (s j).val : ℤ) : ZMod (q i)))) =
      (FiniteProbabilityWeights.pi (fun i => affinePeriodParameterLaw (q := q i) D a)).mean f := by
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, affineParameterCRTequiv_integer]
    using affinePeriodParameterLaw_CRT q hpair D a f

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {ι J σ : Type*} [Fintype J] [Fintype σ]
  (q : ι → ℕ) [∀ i, NeZero (q i)]

noncomputable def affinePeriodProductCoupling (D : ℕ) (a : J → ℤ) :
    ∀ i, FiniteProbabilityCoupling
      (primeCoordinateReference (σ := Option J × σ) q i)
      (primeCoordinateReference (σ := σ) q i) :=
  affineParameterProductCoupling q (fun i => affinePeriodParameterLaw (q := q i) D a)

theorem affinePeriodProductCoupling_outside (D : ℕ) (a : J → ℤ) (K : Finset ι)
    (hD : ∀ i ∉ K, D.Coprime (q i)) :
    (fun i : {i // i ∉ K} => affinePeriodProductCoupling (σ := σ) q D a i.val) =
      affineSampleProductCoupling (J := J) (σ := σ) (fun i : {i // i ∉ K} => q i.val) :=
  affineParameterProductCoupling_outside q _ K
    (fun i hi => affinePeriodParameterLaw_uniform D a (hD i hi))

variable [Fintype ι] [DecidableEq ι]

theorem affinePeriodProductCoupling_pairing (D : ℕ) (a : J → ℤ)
    (w : (∀ i, Option J × σ → ZMod (q i)) → ℝ)
    (f : (∀ i, σ → ZMod (q i)) → ℝ) :
    productCouplingPairing (affinePeriodProductCoupling (σ := σ) q D a) w f =
      (FiniteProbabilityWeights.pi (primeCoordinateReference (σ := Option J × σ) q)).mean
        (fun z => w z * (FiniteProbabilityWeights.pi
          (fun i => FiniteProbabilityWeights.uniform (J → ZMod (q i)))).mean
          (fun s => f (fun i => (affineSampleAlphabetEquiv (z i)).2 +
            residueColumnMap (q := q i) (affineSampleAlphabetEquiv (z i)).1
              (fun j => (a j : ZMod (q i)) + (D : ZMod (q i)) * s i j)))) := by
  rw [affinePeriodProductCoupling, affineParameterProductCoupling_pairing]
  congr 1
  funext z
  congr 1
  exact (productMean_coordinate_transport
    (fun i => FiniteProbabilityWeights.uniform (J → ZMod (q i)))
    (fun i => affinePeriodParameterLaw (q := q i) D a)
    (fun i s j => (a j : ZMod (q i)) + (D : ZMod (q i)) * s j)
    (fun i g => (affinePeriodParameterLaw_mean D a g).symm) _).symm

omit [Fintype ι] in
theorem affinePeriodParameterKernel_centered_sq
    (D : ℕ) (a : J → ℤ) (K : Finset ι) (prime power : ι → ℕ)
    (hprime : ∀ i, (prime i).Prime) (hpower : ∀ i, q i = prime i ^ power i)
    (hD : ∀ i ∉ K, D.Coprime (q i))
    {κ : ℝ} (hκ : 0 ≤ κ) (hJ : 2 ≤ Fintype.card J)
    (hlarge : ∀ i ∉ K, (prime i : ℝ)⁻¹ ≤ κ)
    (i : ι) (f : (σ → ZMod (q i)) → ℝ)
    (hf : (primeCoordinateReference (σ := σ) q i).mean f = 0) :
    (primeCoordinateReference (σ := Option J × σ) q i).mean
      (fun z => (affineSampleParameterKernel (affinePeriodParameterLaw D a) z).mean f ^ 2) ≤
      (if i ∈ K then 1 else κ ^ 2) *
        (primeCoordinateReference (σ := σ) q i).mean (fun y => f y ^ 2) := by
  by_cases hi : i ∈ K
  · rw [ite_eq_left hi, one_mul]
    exact affineSampleParameterKernel_sq q i _ f
  · rw [ite_eq_right hi, affinePeriodParameterLaw_uniform D a (hD i hi)]
    exact affineSampleKernel_centered_sq_of_inverse_le (hprime i) (hpower i) hJ hκ (hlarge i hi) f hf

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {ι J I : Type*} [Fintype J] [Fintype I]
  (q : ι → ℕ) [∀ i, NeZero (q i)]

noncomputable def affinePeriodResidueSample (D : ℕ) (a : J → ℤ)
    (z : ∀ i, Option J × I → ZMod (q i)) (s : ∀ i, J → ZMod (q i)) :
    ∀ i, I → ZMod (q i) :=
  fun i => (affineSampleAlphabetEquiv (z i)).2 +
    residueColumnMap (q := q i) (affineSampleAlphabetEquiv (z i)).1
      (fun j => (a j : ZMod (q i)) + (D : ZMod (q i)) * s i j)

omit [Fintype I] [∀ i, NeZero (q i)] in
theorem affinePeriodResidueSample_integer (D : ℕ) (a t : J → ℤ)
    (z : Option J × I → ℤ) :
    primeCoordinateObservation q (smoothAffineSample (fun j => a j + (D : ℤ) * t j) z) =
      affinePeriodResidueSample q D a (primeCoordinateObservation q z) (primeCoordinateObservation q t) := by
  funext i k
  simp [primeCoordinateObservation, smoothAffineSample, affinePeriodResidueSample,
    affineSampleAlphabetEquiv, residueColumnMap]
  rfl

omit [Fintype I] [∀ i, NeZero (q i)] in
theorem affinePeriodResidueSample_depends (D : ℕ) (a : J → ℤ)
    (z : ∀ i, Option J × I → ZMod (q i)) (S : Finset ι)
    (f : (∀ i, I → ZMod (q i)) → ℝ) (hf : ProductDependsOn S f) :
    ProductDependsOn S (fun s => f (affinePeriodResidueSample q D a z s)) := by
  intro s t hst
  apply hf
  intro i hi
  dsimp only [affinePeriodResidueSample]
  rw [hst i hi]

variable [Fintype ι] [DecidableEq ι]

theorem affinePeriodProductCoupling_observed {Ω : Type*} [Fintype Ω]
    (p : FiniteProbabilityWeights Ω) (F : Ω → ∀ i, Option J × I → ZMod (q i))
    (D : ℕ) (a : J → ℤ) (w : Ω → ℝ) (f : (∀ i, I → ZMod (q i)) → ℝ) :
    productCouplingPairing (affinePeriodProductCoupling (σ := I) q D a)
      (observedProductDensity (primeCoordinateReference (σ := Option J × I) q) p F w) f =
      p.mean (fun z => w z * (FiniteProbabilityWeights.pi
        (primeCoordinateReference (σ := J) q)).mean
          (fun s => f (affinePeriodResidueSample q D a (F z) s))) := by
  rw [affinePeriodProductCoupling_pairing]
  exact observedProductDensity_test (primeCoordinateReference (σ := Option J × I) q) p F
    (primeCoordinateReference_weight_pos q) w _

theorem affinePeriodTruncatedPairing_observed {Ω : Type*} [Fintype Ω]
    (p : FiniteProbabilityWeights Ω) (F : Ω → ∀ i, Option J × I → ZMod (q i))
    (D : ℕ) (a : J → ℤ) (supports : Finset (Finset ι))
    (w : Ω → ℝ) (f : (∀ i, I → ZMod (q i)) → ℝ) :
    productTruncatedPairing (affinePeriodProductCoupling (σ := I) q D a) supports
      (observedProductDensity (primeCoordinateReference (σ := Option J × I) q) p F w) f =
      p.mean (fun z => w z * (FiniteProbabilityWeights.pi
        (primeCoordinateReference (σ := J) q)).mean
          (fun s => productANOVATruncation (primeCoordinateReference (σ := I) q) supports f
            (affinePeriodResidueSample q D a (F z) s))) := by
  rw [← productCouplingPairing_truncation_right]
  exact affinePeriodProductCoupling_observed q p F D a w _

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {ι J σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [Fintype σ]
  (q : ι → ℕ) [∀ i, NeZero (q i)] [NeZero (∏ i, q i)]
  (hpair : Pairwise (fun i k => (q i).Coprime (q k)))

include hpair in
theorem affinePeriodProductCoupling_pairing_CRT (D : ℕ) (a : J → ℤ)
    (w : (∀ i, Option J × σ → ZMod (q i)) → ℝ)
    (f : (∀ i, σ → ZMod (q i)) → ℝ) :
    productCouplingPairing (affinePeriodProductCoupling (σ := σ) q D a) w f =
      (FiniteProbabilityWeights.pi (primeCoordinateReference (σ := Option J × σ) q)).mean
        (fun z => w z * (FiniteProbabilityWeights.uniform (J → ZMod (∏ i, q i))).mean
          (fun s => f (fun i => (affineSampleAlphabetEquiv (z i)).2 +
            residueColumnMap (q := q i) (affineSampleAlphabetEquiv (z i)).1
              (fun j => ((a j + (D : ℤ) * (s j).val : ℤ) : ZMod (q i)))))) := by
  rw [affinePeriodProductCoupling, affineParameterProductCoupling_pairing]
  congr 1
  funext z
  congr 1
  exact (affinePeriodParameterLaw_CRT_integer q hpair D a _).symm

omit [Fintype σ] in
include hpair in
theorem affinePeriodParameterLaw_physical_site (D : ℕ) (a : J → ℤ)
    (z : Option J × σ → ℤ) (f : (∀ i, σ → ZMod (q i)) → ℝ) :
    (FiniteProbabilityWeights.pi (fun i => affinePeriodParameterLaw (q := q i) D a)).mean
      (fun t => f (fun i => (affinePrimeCoordinateObservation q z i).2 +
        residueColumnMap (q := q i) (affinePrimeCoordinateObservation q z i).1 (t i))) =
      (FiniteProbabilityWeights.uniform (J → ZMod (∏ i, q i))).mean
        (fun s => f (primeCoordinateObservation q
          (BooleanCubeKernel.integerPhysicalSite (fun j => a j + (D : ℤ) * (s j).val) z))) := by
  rw [← affinePeriodParameterLaw_CRT_integer q hpair D a]
  congr 1
  funext s
  apply congrArg f
  funext i
  exact (affinePrimeCoordinateObservation_site q (fun j => a j + (D : ℤ) * (s j).val) z i).symm

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {ι J I Ω Θ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype J] [Fintype I] [Fintype Ω] [Fintype Θ]
  (q : ι → ℕ) [∀ i, NeZero (q i)]

theorem affinePeriodTruncatedPairing_comparison
    (p : FiniteProbabilityWeights Ω) (r : FiniteProbabilityWeights Θ)
    (F : Ω → ∀ i, Option J × I → ZMod (q i)) (G : Θ → ∀ i, J → ZMod (q i))
    (D : ℕ) (a : J → ℤ) (supports : Finset (Finset ι))
    (w : Ω → ℝ) (hw : ∀ z, 0 ≤ w z ∧ w z ≤ 1)
    (f : (∀ i, I → ZMod (q i)) → ℝ) {b : ℕ} {eta C : ℝ} (heta : 0 ≤ eta)
    (hcard : ∀ S ∈ supports, S.card ≤ b)
    (hclose : ProductMarginalsClose (primeCoordinateReference (σ := J) q)
      (observedProductDensity (primeCoordinateReference (σ := J) q) r G (fun _ => 1)) eta b)
    (hcap : ∀ S ∈ supports, ∀ x, |productANOVA (primeCoordinateReference (σ := I) q) S f x| ≤ C) :
    |p.mean (fun z => w z * r.mean (fun t =>
        productANOVATruncation (primeCoordinateReference (σ := I) q) supports f
          (affinePeriodResidueSample q D a (F z) (G t)))) -
      productTruncatedPairing (affinePeriodProductCoupling (σ := I) q D a) supports
        (observedProductDensity (primeCoordinateReference (σ := Option J × I) q) p F w) f| ≤
      eta * supports.card * C := by
  rw [affinePeriodTruncatedPairing_observed, ← p.mean_sub]
  apply p.abs_mean_le_on_support
  intro z _
  have he := observedProductDensity_family_test_error (primeCoordinateReference (σ := J) q)
    r G (primeCoordinateReference_weight_pos q) supports
    (fun S s => productANOVA (primeCoordinateReference (σ := I) q) S f
      (affinePeriodResidueSample q D a (F z) s)) heta hcard
    (fun S _ => affinePeriodResidueSample_depends q D a (F z) S _
      (productANOVA_depends (primeCoordinateReference (σ := I) q) S f))
    hclose (fun S hS x => hcap S hS (affinePeriodResidueSample q D a (F z) x))
  change |r.mean (fun t => productANOVATruncation (primeCoordinateReference (σ := I) q) supports f
      (affinePeriodResidueSample q D a (F z) (G t))) -
    (FiniteProbabilityWeights.pi (primeCoordinateReference (σ := J) q)).mean
      (fun s => productANOVATruncation (primeCoordinateReference (σ := I) q) supports f
        (affinePeriodResidueSample q D a (F z) s))| ≤ _ at he
  rw [← mul_sub, abs_mul, abs_of_nonneg (hw z).1]
  exact (mul_le_mul (hw z).2 he (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem affinePeriodTruncation_sample_comparison
    (p : FiniteProbabilityWeights Ω) (r : FiniteProbabilityWeights Θ)
    (source : Ω → Option J × I → ℤ) (index : Θ → J → ℤ)
    (D : ℕ) (a : J → ℤ) (supports : Finset (Finset ι))
    (w : Ω → ℝ) (hw : ∀ z, 0 ≤ w z ∧ w z ≤ 1)
    (f : (∀ i, I → ZMod (q i)) → ℝ) {b : ℕ} {eta C : ℝ} (heta : 0 ≤ eta)
    (hcard : ∀ S ∈ supports, S.card ≤ b)
    (hclose : ProductMarginalsClose (primeCoordinateReference (σ := J) q)
      (observedProductDensity (primeCoordinateReference (σ := J) q) r
        (fun t => primeCoordinateObservation q (index t)) (fun _ => 1)) eta b)
    (hcap : ∀ S ∈ supports, ∀ x, |productANOVA (primeCoordinateReference (σ := I) q) S f x| ≤ C) :
    |p.mean (fun z => w z * r.mean (fun t =>
        productANOVATruncation (primeCoordinateReference (σ := I) q) supports f
          (primeCoordinateObservation q
            (smoothAffineSample (fun j => a j + (D : ℤ) * index t j) (source z))))) -
      productTruncatedPairing (affinePeriodProductCoupling (σ := I) q D a) supports
        (observedProductDensity (primeCoordinateReference (σ := Option J × I) q) p
          (fun z => primeCoordinateObservation q (source z)) w) f| ≤
      eta * supports.card * C := by
  simp only [affinePeriodResidueSample_integer]
  exact affinePeriodTruncatedPairing_comparison q p r
    (fun z => primeCoordinateObservation q (source z))
    (fun t => primeCoordinateObservation q (index t)) D a supports w hw f heta hcard hclose hcap

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem residuePrimeCoordinateDensity_component_cap {ι I : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
    (lo : I → ℤ) (N : I → ℕ) (M : ℕ) (a : I → ℤ)
    (hne : Nonempty (IntegerResidueBox lo (fun i => lo i + N i) (fun _ => (M : ℤ)) a))
    (q : ι → ℕ) [∀ i, NeZero (q i)] (b : ℕ) (f : (I → ℤ) → ℝ)
    (hf : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ f z ∧ f z ≤ 1)
    {eta : ℝ} (heta : 0 ≤ eta)
    (hclose : ProductMarginalsClose (primeCoordinateReference (σ := I) q)
      (residuePrimeCoordinateDensity lo N M a hne q (fun _ => 1)) eta b)
    (S : Finset ι) (hS : S.card ≤ b) (x : ∀ i, I → ZMod (q i)) :
    |productANOVA (primeCoordinateReference (σ := I) q) S
      (residuePrimeCoordinateDensity lo N M a hne q f) x| ≤ (2 : ℝ) ^ b * (1 + eta) := by
  let := hne
  have hw (z : IntegerResidueBox lo (fun i => lo i + N i) (fun _ => (M : ℤ)) a) :
      0 ≤ f (fun i => (z i).val) ∧ f (fun i => (z i).val) ≤ 1 := by
    apply hf
    apply (mem_translatedIntegerBox lo N _).mpr
    intro i
    exact Finset.mem_Ico.mp (Finset.mem_filter.mp (z i).property).1
  have h := observedProductDensity_component_cap (primeCoordinateReference (σ := I) q)
    (FiniteProbabilityWeights.uniform
      (IntegerResidueBox lo (fun i => lo i + N i) (fun _ => (M : ℤ)) a))
    (fun z => primeCoordinateObservation q (fun i => (z i).val))
    (primeCoordinateReference_weight_pos q) (fun z => f (fun i => (z i).val))
    zero_le_one heta hw hclose S hS x
  simpa only [mul_one, residuePrimeCoordinateDensity] using h

variable {ι J I : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
  [Fintype I]
  (q : ι → ℕ) [∀ i, NeZero (q i)]
  (sourceLo : Option J × I → ℤ) (sourceN : Option J × I → ℕ)
  (sourceHne : Nonempty (IntegerResidueBox sourceLo (fun i => sourceLo i + sourceN i)
    (fun _ => 1) (fun _ => 0)))
  (paramLo : J → ℤ) (paramN : J → ℕ)
  (paramHne : Nonempty (IntegerResidueBox paramLo (fun j => paramLo j + paramN j)
    (fun _ => 1) (fun _ => 0)))
  (siteLo : I → ℤ) (siteN : I → ℕ)
  (siteHne : Nonempty (IntegerResidueBox siteLo (fun i => siteLo i + siteN i)
    (fun _ => 1) (fun _ => 0)))
  (D : ℕ) (a : J → ℤ) (b : ℕ) (w : (Option J × I → ℤ) → ℝ) (f : (I → ℤ) → ℝ)

noncomputable def residueAffineTruncationError : ℝ :=
  |(𝔼 z : IntegerResidueBox sourceLo (fun i => sourceLo i + sourceN i) (fun _ => 1) (fun _ => 0),
      w (fun i => (z i).val) *
        (𝔼 t : IntegerResidueBox paramLo (fun j => paramLo j + paramN j) (fun _ => 1) (fun _ => 0),
          residuePhysicalTruncation siteLo siteN 1 (fun _ => 0) siteHne q b f
            (smoothAffineSample (fun j => a j + (D : ℤ) * (t j).val) (fun i => (z i).val)))) -
    productTruncatedPairing (affinePeriodProductCoupling (σ := I) q D a) (lowDegreeCoordinateSets ι b)
      (residuePrimeCoordinateDensity sourceLo sourceN 1 (fun _ => 0) sourceHne q w)
      (residuePrimeCoordinateDensity siteLo siteN 1 (fun _ => 0) siteHne q f)|

theorem residueAffineTruncation_comparison
    (hw : ∀ z ∈ translatedIntegerBox sourceLo sourceN, 0 ≤ w z ∧ w z ≤ 1)
    (hf : ∀ z ∈ translatedIntegerBox siteLo siteN, 0 ≤ f z ∧ f z ≤ 1)
    {etaParam etaSite : ℝ} (hparam : 0 ≤ etaParam) (hsite : 0 ≤ etaSite)
    (hcloseParam : ProductMarginalsClose (primeCoordinateReference (σ := J) q)
      (residuePrimeCoordinateDensity paramLo paramN 1 (fun _ => 0) paramHne q (fun _ => 1)) etaParam b)
    (hcloseSite : ProductMarginalsClose (primeCoordinateReference (σ := I) q)
      (residuePrimeCoordinateDensity siteLo siteN 1 (fun _ => 0) siteHne q (fun _ => 1)) etaSite b) :
    residueAffineTruncationError q sourceLo sourceN sourceHne paramLo paramN
      siteLo siteN siteHne D a b w f ≤ etaParam * residueTruncationCap ι b etaSite := by
  let := sourceHne
  let := paramHne
  have hw' (z : IntegerResidueBox sourceLo (fun i => sourceLo i + sourceN i) (fun _ => 1) (fun _ => 0)) :
      0 ≤ w (fun i => (z i).val) ∧ w (fun i => (z i).val) ≤ 1 := by
    apply hw
    apply (mem_translatedIntegerBox sourceLo sourceN _).mpr
    intro i
    exact Finset.mem_Ico.mp (Finset.mem_filter.mp (z i).property).1
  have h := affinePeriodTruncation_sample_comparison q
    (FiniteProbabilityWeights.uniform
      (IntegerResidueBox sourceLo (fun i => sourceLo i + sourceN i) (fun _ => 1) (fun _ => 0)))
    (FiniteProbabilityWeights.uniform
      (IntegerResidueBox paramLo (fun j => paramLo j + paramN j) (fun _ => 1) (fun _ => 0)))
    (fun z i => (z i).val) (fun t j => (t j).val) D a (lowDegreeCoordinateSets ι b)
    (fun z => w (fun i => (z i).val)) hw'
    (residuePrimeCoordinateDensity siteLo siteN 1 (fun _ => 0) siteHne q f)
    hparam (fun S hS => (mem_lowDegreeCoordinateSets ι b S).mp hS) hcloseParam
    (fun S hS x => residuePrimeCoordinateDensity_component_cap siteLo siteN 1 (fun _ => 0)
      siteHne q b f hf hsite hcloseSite S ((mem_lowDegreeCoordinateSets ι b S).mp hS) x)
  convert h using 1 <;>
    simp only [residueAffineTruncationError, residuePhysicalTruncation, residuePrimeCoordinateDensity,
      FiniteProbabilityWeights.uniform_mean, residueTruncationCap, mul_assoc]
  congr 1

include paramHne in
theorem residueAffineTruncation_comparison_of_lengths
    (hw : ∀ z ∈ translatedIntegerBox sourceLo sourceN, 0 ≤ w z ∧ w z ≤ 1)
    (hf : ∀ z ∈ translatedIntegerBox siteLo siteN, 0 ≤ f z ∧ f z ≤ 1)
    (hpair : Pairwise (fun i l => (q i).Coprime (q l)))
    (modLog dimLog accLog etaParam etaSite : ℝ)
    (hmodLog : 0 ≤ modLog) (hparam : etaParam ≤ 1) (hsite : 0 ≤ etaSite)
    (haccuracy : Real.exp (-accLog) ≤ etaParam)
    (hmoduli : ∀ i, (q i : ℝ) ≤ Real.exp modLog)
    (hdim : (Fintype.card J : ℝ) ≤ Real.exp dimLog)
    (hlength : ∀ j, Real.exp (modLog * b + accLog + dimLog + 1) ≤
      (residueIndexLength (paramLo j) (paramLo j + paramN j) 1 0 : ℝ))
    (hcloseSite : ProductMarginalsClose (primeCoordinateReference (σ := I) q)
      (residuePrimeCoordinateDensity siteLo siteN 1 (fun _ => 0) siteHne q (fun _ => 1)) etaSite b) :
    residueAffineTruncationError q sourceLo sourceN sourceHne paramLo paramN
      siteLo siteN siteHne D a b w f ≤ etaParam * residueTruncationCap ι b etaSite := by
  have hc := residuePrimeDensity_close_of_lengths paramLo paramN 1 (fun _ => 0) paramHne q
    (by decide) (fun i => Nat.coprime_one_left (q i)) hpair b modLog dimLog accLog etaParam
    hmodLog hparam haccuracy hmoduli hdim hlength
  exact residueAffineTruncation_comparison q sourceLo sourceN sourceHne paramLo paramN paramHne
    siteLo siteN siteHne D a b w f hw hf ((Real.exp_pos _).le.trans haccuracy) hsite hc hcloseSite

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I]

theorem physicalBoxTruncation_of_classify_some (lo : I → ℤ) (N : I → ℕ)
    (P : ∀ i, FiniteProgressionPartition (N i)) (hpos : ∀ i c, 0 < (P i).length c)
    (q : ι → ℕ) [∀ i, NeZero (q i)] (b : ℕ) (f : (I → ℤ) → ℝ)
    (x : I → ℤ) (c : ∀ i, (P i).Label) (hx : physicalBoxClassify lo N P x = some c) :
    physicalBoxTruncation lo N P hpos q b f x =
      residuePhysicalTruncation (fun i => intervalCellLower (lo i) (P i) (c i))
        (fun i => (P i).length (c i)) 1 (fun _ => 0) (physicalBoxCell_nonempty lo N P hpos c) q b f x := by
  by_cases h : x ∈ translatedIntegerBox lo N
  · simp only [physicalBoxClassify, dite_eq_left h, Option.some.injEq] at hx
    simp only [physicalBoxTruncation, dite_eq_left h]
    rw [hx]
  · simp only [physicalBoxClassify, dite_eq_right h] at hx
    cases hx

theorem physicalBoxTruncation_of_classify_none (lo : I → ℤ) (N : I → ℕ)
    (P : ∀ i, FiniteProgressionPartition (N i)) (hpos : ∀ i c, 0 < (P i).length c)
    (q : ι → ℕ) [∀ i, NeZero (q i)] (b : ℕ) (f : (I → ℤ) → ℝ)
    (x : I → ℤ) (hx : physicalBoxClassify lo N P x = none) :
    physicalBoxTruncation lo N P hpos q b f x = 0 := by
  by_cases h : x ∈ translatedIntegerBox lo N
  · simp only [physicalBoxClassify, dite_eq_left h] at hx
    cases hx
  · simp only [physicalBoxTruncation, dite_eq_right h]

theorem retained_physical_truncation_crt {J : Type*} [Fintype J]
    (lo : I → ℤ) (N : I → ℕ) (P : ∀ i, FiniteProgressionPartition (N i))
    (hstep : ∀ i c, (P i).step c = 1) (hpos : ∀ i c, 0 < (P i).length c)
    (c : ∀ i, (P i).Label) (q : ι → ℕ) [∀ i, NeZero (q i)]
    (sourceLo : Option J × I → ℤ) (sourceN : Option J × I → ℕ)
    (sourceHne : Nonempty (IntegerResidueBox sourceLo (fun i => sourceLo i + sourceN i)
      (fun _ => 1) (fun _ => 0)))
    (paramLo : J → ℤ) (paramN : J → ℕ)
    (paramHne : Nonempty (IntegerResidueBox paramLo (fun j => paramLo j + paramN j)
      (fun _ => 1) (fun _ => 0)))
    (D : ℕ) (a : J → ℤ) (b : ℕ) (w : (Option J × I → ℤ) → ℝ) (f : (I → ℤ) → ℝ)
    (hw : ∀ z ∈ translatedIntegerBox sourceLo sourceN, 0 ≤ w z ∧ w z ≤ 1)
    (hf : ∀ x ∈ translatedIntegerBox lo N, 0 ≤ f x ∧ f x ≤ 1)
    (hretained : ∀ z ∈ translatedIntegerBox sourceLo sourceN,
      ∀ t ∈ translatedIntegerBox paramLo paramN,
        physicalBoxClassify lo N P (smoothAffineSample (fun j => a j + (D : ℤ) * t j) z) = some c)
    {etaParam etaSite : ℝ} (hparam : 0 ≤ etaParam) (hsite : 0 ≤ etaSite)
    (hcloseParam : ProductMarginalsClose (primeCoordinateReference (σ := J) q)
      (residuePrimeCoordinateDensity paramLo paramN 1 (fun _ => 0) paramHne q (fun _ => 1)) etaParam b)
    (hcloseSite : ProductMarginalsClose (primeCoordinateReference (σ := I) q)
      (residuePrimeCoordinateDensity (fun i => intervalCellLower (lo i) (P i) (c i))
        (fun i => (P i).length (c i)) 1 (fun _ => 0) (physicalBoxCell_nonempty lo N P hpos c)
        q (fun _ => 1)) etaSite b) :
    |(𝔼 z : IntegerResidueBox sourceLo (fun i => sourceLo i + sourceN i) (fun _ => 1) (fun _ => 0),
        w (fun i => (z i).val) *
          (𝔼 t : IntegerResidueBox paramLo (fun j => paramLo j + paramN j) (fun _ => 1) (fun _ => 0),
            physicalBoxTruncation lo N P hpos q b f
              (smoothAffineSample (fun j => a j + (D : ℤ) * (t j).val) (fun i => (z i).val)))) -
      productTruncatedPairing (affinePeriodProductCoupling (σ := I) q D a) (lowDegreeCoordinateSets ι b)
        (residuePrimeCoordinateDensity sourceLo sourceN 1 (fun _ => 0) sourceHne q w)
        (residuePrimeCoordinateDensity (fun i => intervalCellLower (lo i) (P i) (c i))
          (fun i => (P i).length (c i)) 1 (fun _ => 0) (physicalBoxCell_nonempty lo N P hpos c) q f)| ≤
      etaParam * residueTruncationCap ι b etaSite := by
  have he (z : IntegerResidueBox sourceLo (fun i => sourceLo i + sourceN i) (fun _ => 1) (fun _ => 0))
      (t : IntegerResidueBox paramLo (fun j => paramLo j + paramN j) (fun _ => 1) (fun _ => 0)) :
      physicalBoxTruncation lo N P hpos q b f
          (smoothAffineSample (fun j => a j + (D : ℤ) * (t j).val) (fun i => (z i).val)) =
        residuePhysicalTruncation (fun i => intervalCellLower (lo i) (P i) (c i))
          (fun i => (P i).length (c i)) 1 (fun _ => 0) (physicalBoxCell_nonempty lo N P hpos c) q b f
          (smoothAffineSample (fun j => a j + (D : ℤ) * (t j).val) (fun i => (z i).val)) := by
    apply physicalBoxTruncation_of_classify_some
    apply hretained
    · exact (mem_translatedIntegerBox _ _ _).mpr
        (fun i => Finset.mem_Ico.mp (Finset.mem_filter.mp (z i).property).1)
    · exact (mem_translatedIntegerBox _ _ _).mpr
        (fun j => Finset.mem_Ico.mp (Finset.mem_filter.mp (t j).property).1)
  simp_rw [he]
  exact residueAffineTruncation_comparison q sourceLo sourceN sourceHne paramLo paramN paramHne
    (fun i => intervalCellLower (lo i) (P i) (c i)) (fun i => (P i).length (c i))
    (physicalBoxCell_nonempty lo N P hpos c) D a b w f hw
    (fun x hx => hf x (physicalBoxCell_subset lo N P hstep hpos c hx))
    hparam hsite hcloseParam hcloseSite

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.StableCountedKernel
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem stable_residue_counted_kernel_total {Ω ι σ : Type*}
    [Fintype Ω]
    [Fintype ι] [LinearOrder ι] [Fintype σ] [DecidableEq σ]
    {h g : (σ → ℤ) → ℂ} {lo a : σ → ℤ} {N : σ → ℕ} {M : ℕ} {q : ι → ℕ}
    [∀ i, NeZero (q i)] {j r b moment : ℕ} {level inc δ η τ L T P : ℝ} {K : Finset ι}
    {base : ∀ i, σ → ZMod (q i)}
    {X : {i // i ∉ K} → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (μ : ∀ i, FiniteProbabilityWeights (X i)) (p : FiniteProbabilityWeights Ω)
    (F : Ω → ∀ i, X i) (sourceBase : ∀ i, X i)
    (siteBase : ∀ i : {i // i ∉ K}, σ → ZMod (q i.val))
    {regK κ ε ξ shell sourceLog siteLog : ℝ} {w rem : Ω → ℝ} {cs : List (ProductCylinder X)}
    (hchain : CylinderRemovalChain μ sourceBase p F regK τ j r w rem cs)
    (hμ : ∀ i x, 0 < (μ i).weight x) (hregK : 1 ≤ regK)
    (hw : ∀ z, 0 ≤ w z ∧ w z ≤ 1) (hrem : ∀ z, 0 ≤ rem z ∧ rem z ≤ 1) (hmass : p.mean rem ≤ τ)
    (hstable : ResiduePrimeCoordinateStable g lo N M a q (j + r) δ K base)
    (hupper : PrimeRefinementUpperBound h g lo N M a q (j + r) level inc δ K base)
    (hM : 0 < M) (hpair : Pairwise (fun i k => (q i).Coprime (q k)))
    (hcop : ∀ i ∉ K, M.Coprime (q i)) (u : ResiduePrimeCoordinateCell lo N M a q K base)
    (hg : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ (g z).re ∧ (g z).re ≤ 1)
    (hh : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ (h z).re ∧ (h z).re ≤ 1)
    (hlevel : 0 < level) (hτ : 0 < τ) (hδ : δ ≤ τ / 8) (hinc : inc ≤ level * τ / 8)
    (hη0 : 0 ≤ η) (hη : η < 1) (hητ : η ≤ τ / 8) (hηlevel : η ≤ level * τ / 8)
    (hL : 0 ≤ L) (hT : 0 ≤ T) (hlower : Real.exp (-L) ≤ level) (hτinv : τ⁻¹ ≤ Real.exp T)
    (hlog : L + T + 2 ≤ P) (hrP : ((j + r : ℕ) : ℝ) ≤ P)
    (hmoment : 2 ≤ moment) (heven : Even moment) (hPq : P ≤ (moment : ℝ)) (hqP : (moment : ℝ) ≤ P + 2)
    (hcount : (Fintype.card ι : ℝ) ≤ Real.exp P)
    (hηsmall : η ≤ (1 / 2) * Real.exp (-((P + 3) ^ 3)))
    (herror : ∀ S : Finset {i // i ∉ K}, S.card ≤ j + r →
      2 * (∑ k, ((∏ i ∈ S, q i.val : ℕ) : ℝ) /
        residueIndexLength (lo k) (lo k + N k) (M.lcm (∏ i ∈ K, q i)) ((u.val k).val)) ≤ η)
    (hclose : ProductMarginalsClose (primeCoordinateReference (σ := σ) (fun i : {i // i ∉ K} => q i.val))
      (residuePrimeCoordinateDensity lo N (M.lcm (∏ i ∈ K, q i)) (fun k => (u.val k).val)
        (residuePrimeCoordinateCell_lcm_nonempty lo N M a q hpair K base u)
        (fun i : {i // i ∉ K} => q i.val) (fun _ => 1)) η
      (max ((j + r) * (moment + 1)) (2 * b + j)))
    (hgram : 2 * η * ((lowDegreeCoordinateSets {i // i ∉ K} b).card : ℝ) ^ 2 *
      (4 : ℝ) ^ b * (1 + η) ^ 2 ≤ 1)
    (hsourceclose : ProductMarginalsClose μ (observedProductDensity μ p F (fun _ => 1)) η
      (max ((j + r) * (moment + 1)) (2 * b + j)))
    (hresGram : 2 * η * ((lowDegreeCoordinateSets {i // i ∉ K} b).card : ℝ) ^ 2 *
      (4 : ℝ) ^ b * (1 + η) ^ 2 ≤ τ)
    (kernel : ∀ i : {i // i ∉ K}, X i → FiniteProbabilityWeights (σ → ZMod (q i.val)))
    (C : {i // i ∉ K} → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hbound : ∀ i : {i // i ∉ K}, ∀ f : (σ → ZMod (q i.val)) → ℝ,
      (primeCoordinateReference (σ := σ) (fun i : {i // i ∉ K} => q i.val) i).mean f = 0 →
      (μ i).mean (fun x => (kernel i x).mean f ^ 2) ≤ C i *
        (primeCoordinateReference (σ := σ) (fun i : {i // i ∉ K} => q i.val) i).mean (fun y => f y ^ 2))
    (hK : ∀ i : {i // i ∉ K}, ∀ f : (σ → ZMod (q i.val)) → ℝ, (μ i).mean (fun x => (kernel i x).mean f) =
      (primeCoordinateReference (σ := σ) (fun i : {i // i ∉ K} => q i.val) i).mean f)
    (hε : 0 ≤ ε) (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hslack : ξ * (2 + ε) ≤ ε)
    (hκ0 : 0 ≤ κ) (hκhalf : κ ≤ 1 / 2) (hcap : ∀ i, C i ≤ κ ^ 2)
    (hlow : κ * (8 * (1 + regK) * (P + 2)) ^ 2 * (16 * (P + 2)) ^ 2 ≤ ξ / 16)
    (hrtail : CyclicCrootSisask.spectralIterations ξ (L + 2 * T + 4) ≤ r) (hrb : j + r ≤ b)
    (hshell : 0 < shell) (hb : j + CyclicCrootSisask.spectralIterations shell ((j : ℝ) * (P + sourceLog + siteLog + 2) + ε + L + 2 * T + 10) ≤ b)
    (hlevel2 : level ≤ 2) (hτ1 : τ ≤ 1)
    (hsourceLog : 0 ≤ sourceLog) (hsiteLog : 0 ≤ siteLog)
    (hsourceAlphabet : ∀ i, (Fintype.card (X i) : ℝ) ≤ Real.exp sourceLog)
    (hsiteAlphabet : ∀ i : {i // i ∉ K}, (Fintype.card (σ → ZMod (q i.val)) : ℝ) ≤ Real.exp siteLog) :
    let density := fun f => residuePrimeCoordinateDensity lo N (M.lcm (∏ i ∈ K, q i))
      (fun k => (u.val k).val) (residuePrimeCoordinateCell_lcm_nonempty lo N M a q hpair K base u)
      (fun i : {i // i ∉ K} => q i.val) f
    let ν := primeCoordinateReference (σ := σ) (fun i : {i // i ∉ K} => q i.val)
    let c := fun i => FiniteProbabilityCoupling.ofKernel (μ i) (ν i) (kernel i) (hK i)
    productTruncatedPairing c (lowDegreeCoordinateSets {i // i ∉ K} b) (observedProductDensity μ p F w)
      (fun z => density (fun x => (h x).re) z - (1 + ε) * level * density (fun x => (g x).re) z) ≤
      level * (1 + 2 * ε) * τ + shell / 16 + Real.sqrt (3 * τ) * (3 + (1 + ε) * level * 3) := by
  have hP : 0 ≤ P := (Nat.cast_nonneg (j + r)).trans hrP
  have houtside : (Fintype.card {i // i ∉ K} : ℝ) ≤ Real.exp P :=
    (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans hcount
  have hv0 := residuePrimeCoordinateMean_re_nonneg g lo N M a q K base (fun z hz => (hg z hz).1)
  have hv1 := residuePrimeCoordinateMean_re_le_one g lo N M a q K base hg
  have hbudget := hchain.shell_prefactor_le_exp (Y := fun i : {i // i ∉ K} => σ → ZMod (q i.val)) (L := L)
    hμ hw hτ hτ1 hη.le (ProductMarginalsClose.mono μ hsourceclose (by omega))
    hP hsourceLog hsiteLog houtside hsourceAlphabet hsiteAlphabet hlevel.le hlevel2 hv0 hv1 hε hτinv
  exact stable_residue_kernel_total μ p F sourceBase siteBase hchain hμ hregK hw hrem hmass
    hstable hupper hM hpair hcop u hg hh hlevel hτ hδ hinc hη0 hη hητ hηlevel hL hT hlower hτinv
    hlog hrP hmoment heven hPq hqP hcount hηsmall herror hclose hgram hsourceclose hresGram
    kernel C hC hbound hK hε hξ hξ1 hslack hκ0 hκhalf hcap hlow hrtail hrb hshell hb hbudget

end Erdos3

end

end OAI
end

