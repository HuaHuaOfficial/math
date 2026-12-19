import Conjectures.Erdos.ProgressionsPort.G0060
import Conjectures.Erdos.ProgressionsPort.G0061

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Fourier.CoefficientEvaluationTorus
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

noncomputable def constantCoefficientTorusMap {K : Type*} {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) :
    CoefficientTorus (K := Empty) U →+ CoefficientTorus (K := K) U :=
  QuotientAddGroup.map (coefficientIntegerLattice U) (coefficientIntegerLattice U)
    (constantCoefficientArray U).toAddMonoidHom
    (constantCoefficientArray_preserves_lattice U)

noncomputable def coefficientEvaluationTorus {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ)) (t : K → ℤ) :
    CoefficientTorus (K := K) U →+ CoefficientTorus (K := Empty) U :=
  QuotientAddGroup.map (coefficientIntegerLattice U) (coefficientIntegerLattice U)
    (coefficientEvaluationArray U t).toAddMonoidHom
    (coefficientEvaluationArray_preserves_lattice U t)

theorem constantCoefficientTorusMap_mk {K : Type*} {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (x : CoefficientArray (K := Empty) U) :
    constantCoefficientTorusMap (K := K) U (QuotientAddGroup.mk' (coefficientIntegerLattice U) x) =
      QuotientAddGroup.mk' (coefficientIntegerLattice U) (constantCoefficientArray U x) := rfl

theorem coefficientEvaluationTorus_mk {K : Type*} [Fintype K] {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (t : K → ℤ) (x : CoefficientArray (K := K) U) :
    coefficientEvaluationTorus U t (QuotientAddGroup.mk' (coefficientIntegerLattice U) x) =
      QuotientAddGroup.mk' (coefficientIntegerLattice U) (coefficientEvaluationArray U t x) := rfl

theorem coefficientEvaluationTorus_constant {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ)) (t : K → ℤ)
    (y : CoefficientTorus (K := Empty) U) :
    coefficientEvaluationTorus U t (constantCoefficientTorusMap U y) = y := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (coefficientIntegerLattice U) y
  rw [constantCoefficientTorusMap_mk, coefficientEvaluationTorus_mk,
    coefficientEvaluationArray_constant]

theorem constantCoefficientTorusMap_continuous {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ)) :
    Continuous (constantCoefficientTorusMap (K := K) U) := by
  apply (QuotientAddGroup.isQuotientMap_mk (coefficientIntegerLattice U)).continuous_iff.mpr
  exact QuotientAddGroup.continuous_mk.comp (constantCoefficientArray U).continuous_of_finiteDimensional

theorem coefficientEvaluationTorus_continuous {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ)) (t : K → ℤ) :
    Continuous (coefficientEvaluationTorus U t) := by
  apply (QuotientAddGroup.isQuotientMap_mk (coefficientIntegerLattice U)).continuous_iff.mpr
  exact QuotientAddGroup.continuous_mk.comp (coefficientEvaluationArray U t).continuous_of_finiteDimensional

theorem constantCoefficientTorusMap_nonconstant {K : Type*} {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (y : CoefficientTorus (K := Empty) U)
    (s : CoefficientSlot K m) (hs : s.2.val ≠ 0) :
    coefficientCoordinateTorus U (constantCoefficientTorusMap U y) s = 0 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (coefficientIntegerLattice U) y
  rw [constantCoefficientTorusMap_mk, coefficientCoordinateTorus_mk]
  have hzero : (fun _ : Unit => constantCoefficientArray (K := K) U x s) = 0 := by
    funext u
    simp [constantCoefficientArray, hs]
  rw [hzero, map_zero]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.SelectedSamplerNormalization
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (R σ : Fin m → ℝ) (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (L₀ : ℕ)

noncomputable def selectedCoefficientDensity : CoefficientTorus (K := LayerSamplerVariables G I n B) U → ℝ :=
  allocatedCoefficientDensity B U b hb o hR hσ (selectedLayerSamplerScale B U b R σ hR hσ L₀)

noncomputable def selectedPhysicalDensity {X : Type*}
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (z : Option (LayerSamplerVariables G I n B) × X → ℤ) : ℝ :=
  selectedCoefficientDensity B U b hb o R σ hR hσ L₀
    (affineSampleCoefficientTorus U p hm (fun k j => (z (k,j) : ℝ)))

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

theorem selectedCoefficientDensity_nonneg (y : CoefficientTorus (K := LayerSamplerVariables G I n B) U) :
    0 ≤ selectedCoefficientDensity B U b hb o R σ hR hσ L₀ y := by
  let S := selectedLayerSamplerScale (G := G) B U b R σ hR hσ L₀
  exact canonicalCoefficientDensity_nonneg U b hb o (allocatedLayerCenters B U b S)
    (allocatedLayerWidths B U b S) (allocatedLayerIntegerPMFs B U b hR hσ S)
    (allocatedLayerWidths_pos B U b hR hσ S) y

theorem selectedPhysicalDensity_nonneg {X : Type*}
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (z : Option (LayerSamplerVariables G I n B) × X → ℤ) :
    0 ≤ selectedPhysicalDensity B U b hb o R σ hR hσ L₀ p hm z :=
  selectedCoefficientDensity_nonneg B U b hb o R σ hR hσ L₀ _

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory
open scoped BigOperators NNReal

theorem exists_selected_sampler_normalization (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {X G : Type*} [Fintype X] [DecidableEq X] [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (R σ : Fin m → ℝ) (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (_hσ1 : ∀ j, σ j ≤ 1)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cinv j * ‖x‖)
    (_hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ)+1) * R j ≤ 1/4)
    (L₀ : ℕ) {P δ : ℝ} (_hP : 0 ≤ P) (_hδ : 0 < δ) (_hδsmall : δ ≤ 1/6)
    (_hδP : δ⁻¹ ≤ Real.exp P) (_hX : (Fintype.card X : ℝ) ≤ P)
    (_hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (_hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (_hn : ∀ j, (n j : ℝ) ≤ P)
    (_hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (_hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P) (_hL₀P : (L₀ : ℝ) ≤ Real.exp P)
    (_hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (_hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    (_hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (_hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val+1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : X → ℕ) (_hs : ∀ k, 0 < stride k)
    {Rrank S ρ : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (_hρ : 0 < ρ) (_hρP : 1/ρ ≤ Real.exp P)
    (H : X → ℝ) (_hsize : ∀ k, Real.exp ((P+A)^A) ≤ H k)
    (_hrank : ∀ j, HasLayerSamplingRank (j.val+1) H Rrank (U j) (p j))
    (_hRrank : Real.exp ((P+A)^A) ≤ Rrank)
    (T : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)) (_hT : T.Nonempty)
    (W : Option (LayerSamplerVariables G I n B) × X → ℝ) (hW : ∀ z, 0 < W z)
    (_hwidth : ∀ z, ρ * H z.2 ≤ W z),
    let D := selectedPhysicalDensity (G := G) B U b hb o R σ hR hσ L₀ p hm
    let Z := selectedResidueDensityMass stride T W D
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride T W z,
      0 < Z ∧ |Z-1| ≤ 3*δ ∧ 1/2 ≤ Z ∧ Z ≤ 3/2 ∧
      ∃ q : PMF (Option (LayerSamplerVariables G I n B) × X → ℤ),
        ∀ z, (q z).toReal = (selectedResidueSmoothPMF stride T W hW hZ z).toReal * D z / Z := by
  obtain ⟨A, hA, hmass⟩ := exists_polynomial_coefficient_density_mass m (selectedFourierExponent m)
  refine ⟨A, hA, ?_⟩
  intro X G _ _ _ I _ n B _ J _ U b hb o _ _ _ _ μ _ _ ν _ _
    R σ hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall L₀ P δ hP hδ hδsmall hδP
    hX hK hI hn hJ hAP hL₀P hCP hVP hRP hσP p hp hm stride hs Rrank S ρ
    hS hSP hstride hρ hρP H hsize hrank hRrank T hT W hW hwidth
  let scale := selectedLayerSamplerScale (G := G) B U b R σ hR hσ L₀
  let D := selectedPhysicalDensity (G := G) B U b hb o R σ hR hσ L₀ p hm
  let Z := selectedResidueDensityMass stride T W D
  have hspec := allocatedCoefficientDensity_spec B U b hb o hR hσ scale
    hσ1 Cinv hCinv hchart hsmall μ ν
  obtain ⟨F, inst, frequency, c, _, hfreq, hcoeff, happrox⟩ :=
    exists_selected_coefficient_uniform_fourier (G := G) B U b hb o C V hC hV R σ hR hσ hσ1
      Cinv hCinv hchart hsmall L₀ hP hK hRP hσP hI hn hJ hAP hL₀P hCP hVP hδ hδP
  let _ := inst
  obtain ⟨hZ, hclose⟩ := hmass hP hX hK U μ frequency hfreq c hcoeff p hp hm stride hs
    hS hSP hρ hδ hρP (by simpa only [one_div] using hδP) hstride H hsize hrank hRrank
    T hT W hW hwidth (selectedCoefficientDensity (G := G) B U b hb o R σ hR hσ L₀)
    hspec.2.2.1 hspec.2.2.2.1 hδ.le happrox
  change |Z-1| ≤ 2*δ+δ at hclose
  have hclose' : |Z-1| ≤ 3*δ := by linarith
  have hlower : 1/2 ≤ Z := by have h := (abs_le.mp hclose').1; linarith
  have hupper : Z ≤ 3/2 := by have h := (abs_le.mp hclose').2; linarith
  have hpos : 0 < Z := by linarith
  have hD0 : ∀ z, 0 ≤ D z := selectedPhysicalDensity_nonneg (G := G) B U b hb o R σ hR hσ L₀ p hm
  refine ⟨hZ, hpos, hclose', hlower, hupper, selectedResidueDensityPMF stride T W hW hZ D hD0 hpos, ?_⟩
  exact selectedResidueDensityPMF_toReal stride T W hW hZ D hD0 hpos

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.OneSiteCoefficientFactorization
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

noncomputable def coefficientResidualArray {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ)) (t : K → ℤ) :
    CoefficientArray (K := K) U →ₗ[ℝ] CoefficientArray (K := K) U :=
  LinearMap.id - (constantCoefficientArray U).comp (coefficientEvaluationArray U t)

theorem coefficientResidualArray_preserves_lattice {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ)) (t : K → ℤ)
    (x : CoefficientArray (K := K) U) (hx : x ∈ coefficientIntegerLattice U) :
    coefficientResidualArray U t x ∈ coefficientIntegerLattice U :=
  (coefficientIntegerLattice U).sub_mem hx (constantCoefficientArray_preserves_lattice U _
    (coefficientEvaluationArray_preserves_lattice U t x hx))

theorem coefficientResidualArray_evaluation {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ)) (t : K → ℤ)
    (x : CoefficientArray (K := K) U) :
    coefficientEvaluationArray U t (coefficientResidualArray U t x) = 0 := by
  simp only [coefficientResidualArray, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.comp_apply, map_sub, coefficientEvaluationArray_constant, sub_self]

theorem coefficientResidualArray_factor_iff {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ)) (t : K → ℤ)
    (L : CoefficientArray (K := K) U →ₗ[ℝ] ℝ) :
    L.comp (coefficientResidualArray U t) = 0 ↔
      ∃ M : CoefficientArray (K := Empty) U →ₗ[ℝ] ℝ, L = M.comp (coefficientEvaluationArray U t) := by
  constructor
  · intro h
    refine ⟨L.comp (constantCoefficientArray U), ?_⟩
    apply LinearMap.ext
    intro x
    have hx := DFunLike.congr_fun h x
    simpa only [LinearMap.comp_apply, coefficientResidualArray, LinearMap.sub_apply,
      LinearMap.id_apply, map_sub, LinearMap.zero_apply, sub_eq_zero] using hx
  · rintro ⟨M, rfl⟩
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, coefficientResidualArray_evaluation, map_zero,
      LinearMap.zero_apply]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

theorem coefficientArray_factor_to_bounded_site {K S : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (t : K → ℤ) (s₀ : S) (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (M : CoefficientArray (K := Empty) U →ₗ[ℝ] ℝ)
    (hM : coefficientArrayFunctional U frequency = M.comp (coefficientEvaluationArray U t))
    (j : Fin m) :
    ∃ Mj : (S → U j) →ₗ[ℝ] ℝ,
      ∀ p : VectorPolynomial K ℝ (U j), DegreeLE (1 : K → ℕ) (j.val + 1) p →
        coefficientFunctional (fun d a => (frequency j d a : ℝ)) (map (U j).subtype p) =
          Mj (siteEvaluation (fun _ : S => fun k => (t k : ℝ)) p) := by
  let A : (S → U j) →ₗ[ℝ] (BoundedCoefficientExponent Empty (j.val + 1) → U j) :=
    LinearMap.pi (fun _ => LinearMap.proj s₀)
  let Mj := M.comp ((coefficientLayerInsertion U j).comp A)
  refine ⟨Mj, ?_⟩
  intro p hp
  let v : BoundedCoefficientExponent K (j.val + 1) → U j := fun d => coefficients p d.val
  have hv : boundedArrayPolynomial (j.val + 1) v = p := boundedArrayPolynomial_reconstruct p hp
  have he := DFunLike.congr_fun hM (coefficientLayerInsertion U j v)
  rw [LinearMap.comp_apply, coefficientArrayFunctional_layerInsertion,
    coefficientEvaluationArray_layerInsertion] at he
  rw [← hv, coefficientFunctional_boundedArrayPolynomial, siteEvaluation_boundedArrayPolynomial]
  exact he

theorem coefficientArray_factor_of_bounded_site {K S : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (t : K → ℤ) (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (hf : ∀ j, ∃ Mj : (S → U j) →ₗ[ℝ] ℝ,
      ∀ p : VectorPolynomial K ℝ (U j), DegreeLE (1 : K → ℕ) (j.val + 1) p →
        coefficientFunctional (fun d a => (frequency j d a : ℝ)) (map (U j).subtype p) =
          Mj (siteEvaluation (fun _ : S => fun k => (t k : ℝ)) p)) :
    ∃ M : CoefficientArray (K := Empty) U →ₗ[ℝ] ℝ,
      coefficientArrayFunctional U frequency = M.comp (coefficientEvaluationArray U t) := by
  choose Mj hMj using hf
  let A (j : Fin m) : CoefficientArray (K := Empty) U →ₗ[ℝ] (S → U j) :=
    LinearMap.pi (fun _ => LinearMap.proj (⟨j, zeroCoefficientExponent Empty (j.val + 1)⟩ :
      CoefficientSlot Empty m))
  let M : CoefficientArray (K := Empty) U →ₗ[ℝ] ℝ := ∑ j, (Mj j).comp (A j)
  refine ⟨M, ?_⟩
  apply LinearMap.ext
  intro x
  have hj (j : Fin m) :
      subspaceArrayFunctional (U j) (fun d a => (frequency j d.val a : ℝ)) (fun d => x ⟨j, d⟩) =
        Mj j (A j (coefficientEvaluationArray U t x)) := by
    let v : BoundedCoefficientExponent K (j.val + 1) → U j := fun d => x ⟨j, d⟩
    have he := hMj j (boundedArrayPolynomial (j.val + 1) v)
      (boundedArrayPolynomial_degreeLE (j.val + 1) v)
    rw [coefficientFunctional_boundedArrayPolynomial, siteEvaluation_boundedArrayPolynomial] at he
    exact he
  calc
    _ = ∑ j : Fin m, subspaceArrayFunctional (U j)
        (fun d a => (frequency j d.val a : ℝ)) (fun d => x ⟨j, d⟩) := by
      change (∑ s : CoefficientSlot K m, ∑ a, (frequency s.1 s.2.val a : ℝ) * (x s).val a) = _
      rw [Fintype.sum_sigma]
      rfl
    _ = ∑ j, Mj j (A j (coefficientEvaluationArray U t x)) := Finset.sum_congr rfl (fun j _ => hj j)
    _ = _ := by simp only [M, LinearMap.comp_apply, LinearMap.sum_apply]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedFiberCap
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

noncomputable def coefficientFiberMap {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ)) (t : K → ℤ)
    (y : CoefficientTorus (K := Empty) U) (x : CoefficientTorus (K := K) U) :
    CoefficientTorus (K := K) U :=
  constantCoefficientTorusMap U y +
    (x - constantCoefficientTorusMap U (coefficientEvaluationTorus U t x))

theorem coefficientFiberMap_evaluation {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ)) (t : K → ℤ)
    (y : CoefficientTorus (K := Empty) U) (x : CoefficientTorus (K := K) U) :
    coefficientEvaluationTorus U t (coefficientFiberMap U t y x) = y := by
  simp only [coefficientFiberMap, map_add, map_sub, coefficientEvaluationTorus_constant,
    sub_self, add_zero]

theorem coefficientFiberMap_retraction {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ)) (t : K → ℤ)
    (x : CoefficientTorus (K := K) U) :
    coefficientFiberMap U t (coefficientEvaluationTorus U t x) x = x := by
  dsimp only [coefficientFiberMap]
  abel

theorem coefficientFiberMap_nonconstant {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ)) (t : K → ℤ)
    (y : CoefficientTorus (K := Empty) U) (x : CoefficientTorus (K := K) U)
    (s : CoefficientSlot K m) (hs : s.2.val ≠ 0) :
    coefficientCoordinateTorus U (coefficientFiberMap U t y x) s =
      coefficientCoordinateTorus U x s := by
  simp only [coefficientFiberMap, map_add, map_sub, Pi.add_apply, Pi.sub_apply,
    constantCoefficientTorusMap_nonconstant U _ s hs, sub_zero, zero_add]

theorem coefficientFiberMap_continuous {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ)) (t : K → ℤ)
    (y : CoefficientTorus (K := Empty) U) : Continuous (coefficientFiberMap U t y) :=
  continuous_const.add (continuous_id.sub ((constantCoefficientTorusMap_continuous U).comp
    (coefficientEvaluationTorus_continuous U t)))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory

variable {K : Type*} [Fintype K] {m : ℕ}
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))

noncomputable def coefficientConstantCenter :
    CoefficientTorus (K := K) U →+ CoefficientTorus (K := K) U :=
  (constantCoefficientTorusMap U).comp (coefficientEvaluationTorus U 0)

theorem coefficientConstantCenter_continuous :
    Continuous (coefficientConstantCenter (K := K) U) :=
  (constantCoefficientTorusMap_continuous U).comp (coefficientEvaluationTorus_continuous U 0)

omit [∀ j, Fintype (J j)] in
theorem coefficientConstantCenter_add_constant
    (x : CoefficientTorus (K := K) U) (y : CoefficientTorus (K := Empty) U) :
    coefficientConstantCenter U (x + constantCoefficientTorusMap U y) =
      coefficientConstantCenter U x + constantCoefficientTorusMap U y := by
  simp only [coefficientConstantCenter, AddMonoidHom.comp_apply, map_add,
    coefficientEvaluationTorus_constant]

omit [∀ j, Fintype (J j)] in
theorem coefficientConstantCenter_idempotent (x : CoefficientTorus (K := K) U) :
    coefficientConstantCenter U (coefficientConstantCenter U x) = coefficientConstantCenter U x := by
  simp only [coefficientConstantCenter, AddMonoidHom.comp_apply, coefficientEvaluationTorus_constant]

omit [∀ j, Fintype (J j)] in
theorem coefficientConstantCenter_nonconstant (x : CoefficientTorus (K := K) U)
    (s : CoefficientSlot K m) (hs : s.2.val ≠ 0) :
    coefficientCoordinateTorus U (coefficientConstantCenter U x) s = 0 :=
  constantCoefficientTorusMap_nonconstant U _ s hs

omit [∀ j, Fintype (J j)] in
theorem coefficientConstantCenter_integral_add_constant
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant]
    (D : CoefficientTorus (K := K) U → ℝ) (y : CoefficientTorus (K := Empty) U) :
    (∫ c, D (coefficientConstantCenter U c + constantCoefficientTorusMap U y) ∂μ) =
      ∫ c, D (coefficientConstantCenter U c) ∂μ := by
  simpa only [add_comm (constantCoefficientTorusMap U y), coefficientConstantCenter_add_constant] using
    integral_add_left_eq_self (μ := μ) (fun c => D (coefficientConstantCenter U c))
      (constantCoefficientTorusMap U y)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory

noncomputable def coefficientFiberAverage {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ))
    [MeasurableSpace (CoefficientTorus (K := K) U)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure (CoefficientTorus (K := K) U)) (t : K → ℤ)
    (F : CoefficientTorus (K := K) U → E) (y : CoefficientTorus (K := Empty) U) : E :=
  ∫ x, F (coefficientFiberMap U t y x) ∂μ

theorem coefficientFiberAverage_bound {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ))
    [MeasurableSpace (CoefficientTorus (K := K) U)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure (CoefficientTorus (K := K) U)) [IsProbabilityMeasure μ] (t : K → ℤ)
    (F : CoefficientTorus (K := K) U → E) {B : ℝ} (hB : ∀ x, ‖F x‖ ≤ B)
    (y : CoefficientTorus (K := Empty) U) : ‖coefficientFiberAverage U μ t F y‖ ≤ B := by
  have h := norm_integral_le_of_norm_le (integrable_const B (μ := μ))
    (ae_of_all μ (fun x => hB (coefficientFiberMap U t y x)))
  simpa only [coefficientFiberAverage, integral_const, probReal_univ, one_smul] using h

theorem coefficientFiberAverage_approx {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ))
    [MeasurableSpace (CoefficientTorus (K := K) U)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure (CoefficientTorus (K := K) U)) [IsProbabilityMeasure μ] (t : K → ℤ)
    (F G : CoefficientTorus (K := K) U → E) {ε : ℝ} (hε : ∀ x, ‖F x - G x‖ ≤ ε)
    (y : CoefficientTorus (K := Empty) U)
    (hF : Integrable (fun x => F (coefficientFiberMap U t y x)) μ)
    (hG : Integrable (fun x => G (coefficientFiberMap U t y x)) μ) :
    ‖coefficientFiberAverage U μ t F y - coefficientFiberAverage U μ t G y‖ ≤ ε := by
  simp only [coefficientFiberAverage]
  rw [← integral_sub hF hG]
  exact coefficientFiberAverage_bound U μ t (fun x => F x - G x) hε y

theorem coefficientFiberAverage_nonneg {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ))
    [MeasurableSpace (CoefficientTorus (K := K) U)]
    (μ : Measure (CoefficientTorus (K := K) U)) (t : K → ℤ)
    (F : CoefficientTorus (K := K) U → ℝ) (hF : ∀ x, 0 ≤ F x)
    (y : CoefficientTorus (K := Empty) U) : 0 ≤ coefficientFiberAverage U μ t F y :=
  integral_nonneg (fun x => hF (coefficientFiberMap U t y x))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

noncomputable def nonconstantCoefficientFactor {K : Type*} {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (f : ∀ s : CoefficientSlot K m, SubspaceArrayTorus Unit (U s.1) → ℝ)
    (s : CoefficientSlot K m) (x : SubspaceArrayTorus Unit (U s.1)) : ℝ :=
  if s.2.val = 0 then 1 else f s x

theorem constantCoefficientCap_product {K : Type*} [Fintype K] {m : ℕ} (C : Fin m → ℝ) :
    (∏ s : CoefficientSlot K m, if s.2.val = 0 then C s.1 else 1) = ∏ j, C j := by
  rw [Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro j _
  rw [Finset.prod_eq_single (zeroCoefficientExponent K (j.val + 1))]
  · simp [zeroCoefficientExponent]
  · intro d _ hd
    have hd0 : d.val ≠ 0 := fun he => hd (Subtype.ext he)
    simp [hd0]
  · simp

theorem coefficientProductDensity_fiber_bound {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ))
    (f : ∀ s : CoefficientSlot K m, SubspaceArrayTorus Unit (U s.1) → ℝ)
    (hf0 : ∀ s x, 0 ≤ f s x) (C : Fin m → ℝ)
    (hC : ∀ (s : CoefficientSlot K m), s.2.val = 0 → ∀ x, f s x ≤ C s.1)
    (t : K → ℤ) (y : CoefficientTorus (K := Empty) U) (x : CoefficientTorus (K := K) U) :
    coefficientProductDensity U f (coefficientFiberMap U t y x) ≤
      (∏ j, C j) * coefficientProductDensity U (nonconstantCoefficientFactor U f) x := by
  calc
    _ ≤ ∏ s : CoefficientSlot K m,
        (if s.2.val = 0 then C s.1 else 1) *
          nonconstantCoefficientFactor U f s (coefficientCoordinateTorus U x s) := by
      apply Finset.prod_le_prod₀ (fun s _ => hf0 s _)
      intro s _
      by_cases hs : s.2.val = 0
      · simpa only [nonconstantCoefficientFactor, ite_eq_left hs, mul_one] using hC s hs
          (coefficientCoordinateTorus U (coefficientFiberMap U t y x) s)
      · simp only [nonconstantCoefficientFactor, ite_eq_right hs, one_mul,
          coefficientFiberMap_nonconstant U t y x s hs, le_refl]
    _ = _ := by rw [Finset.prod_mul_distrib, constantCoefficientCap_product]; rfl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory

variable {K : Type*} [Fintype K] {m : ℕ}
variable {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ))

theorem coefficientFiberMap_translate (t : K → ℤ) (y : CoefficientTorus (K := Empty) U)
    (c x : CoefficientTorus (K := K) U) :
    c + coefficientFiberMap U t y x =
      coefficientFiberMap U t (y + coefficientEvaluationTorus U t c) (c+x) := by
  simp only [coefficientFiberMap, map_add]
  abel

theorem coefficientFiberAverage_translate
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : K → ℤ) (F : CoefficientTorus (K := K) U → E)
    (c : CoefficientTorus (K := K) U) (y : CoefficientTorus (K := Empty) U) :
    coefficientFiberAverage U μ t (fun x => F (c+x)) y =
      coefficientFiberAverage U μ t F (y + coefficientEvaluationTorus U t c) := by
  unfold coefficientFiberAverage
  simp_rw [coefficientFiberMap_translate]
  exact integral_add_left_eq_self (μ := μ)
    (fun x => F (coefficientFiberMap U t (y + coefficientEvaluationTorus U t c) x)) c

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory

variable {K : Type*} [Fintype K] {m : ℕ}
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]

theorem coefficientMixedFiber_joint_measurable
    (D : CoefficientTorus (K := K) U → ℝ) (hD : Measurable D)
    (t : K → ℤ) (y : CoefficientTorus (K := Empty) U) :
    Measurable (fun p : CoefficientTorus (K := K) U × CoefficientTorus (K := K) U =>
      D (coefficientConstantCenter U p.1 + coefficientFiberMap U t y p.2)) :=
  hD.comp (((coefficientConstantCenter_continuous U).measurable.comp measurable_fst).add
    ((coefficientFiberMap_continuous U t y).measurable.comp measurable_snd))

theorem coefficientMixedFiber_joint_integrable
    (μ : Measure (CoefficientTorus (K := K) U)) [IsFiniteMeasure μ]
    (D : CoefficientTorus (K := K) U → ℝ) (hD : Measurable D)
    {M : ℝ} (hbound : ∀ x, ‖D x‖ ≤ M) (t : K → ℤ) (y : CoefficientTorus (K := Empty) U) :
    Integrable (fun p : CoefficientTorus (K := K) U × CoefficientTorus (K := K) U =>
      D (coefficientConstantCenter U p.1 + coefficientFiberMap U t y p.2)) (μ.prod μ) :=
  Integrable.of_bound (coefficientMixedFiber_joint_measurable U D hD t y).aestronglyMeasurable
    M (ae_of_all _ (fun _ => hbound _))

theorem coefficientMixedFiber_integrable
    (μ : Measure (CoefficientTorus (K := K) U)) [IsFiniteMeasure μ]
    (D : CoefficientTorus (K := K) U → ℝ) (hD : Measurable D)
    {M : ℝ} (hbound : ∀ x, ‖D x‖ ≤ M) (t : K → ℤ) (y : CoefficientTorus (K := Empty) U) :
    Integrable (fun c => coefficientFiberAverage U μ t
      (fun x => D (coefficientConstantCenter U c+x)) y) μ :=
  (coefficientMixedFiber_joint_integrable U μ D hD hbound t y).integral_prod_left

theorem coefficientMixedFiber_average
    (μ : Measure (CoefficientTorus (K := K) U)) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (D : CoefficientTorus (K := K) U → ℝ) (hD : Measurable D)
    {M : ℝ} (hbound : ∀ x, ‖D x‖ ≤ M) (t : K → ℤ) (y : CoefficientTorus (K := Empty) U) :
    (∫ c, coefficientFiberAverage U μ t (fun x => D (coefficientConstantCenter U c+x)) y ∂μ) =
      ∫ x, D x ∂μ := by
  have hi := coefficientMixedFiber_joint_integrable U μ D hD hbound t y
  have hi' : Integrable (fun p : CoefficientTorus (K := K) U × CoefficientTorus (K := K) U =>
      D (coefficientConstantCenter U p.1+p.2)) (μ.prod μ) :=
    Integrable.of_bound (hD.comp (((coefficientConstantCenter_continuous U).measurable.comp
      measurable_fst).add measurable_snd)).aestronglyMeasurable M (ae_of_all _ (fun _ => hbound _))
  have hshift (x : CoefficientTorus (K := K) U) :
      (∫ c, D (coefficientConstantCenter U c + coefficientFiberMap U t y x) ∂μ) =
        ∫ c, D (coefficientConstantCenter U c+x) ∂μ := by
    calc
      _ = ∫ c, D ((coefficientConstantCenter U c + constantCoefficientTorusMap U
          (y-coefficientEvaluationTorus U t x))+x) ∂μ := by
        apply integral_congr_ae
        exact ae_of_all μ (fun c => by
          apply congrArg D
          simp only [coefficientFiberMap, map_sub]
          abel)
      _ = _ := coefficientConstantCenter_integral_add_constant U μ (fun z => D (z+x)) _
  change (∫ c, ∫ x, D (coefficientConstantCenter U c + coefficientFiberMap U t y x) ∂μ ∂μ) = _
  calc
    _ = ∫ x, ∫ c, D (coefficientConstantCenter U c + coefficientFiberMap U t y x) ∂μ ∂μ :=
      integral_integral_swap hi
    _ = ∫ x, ∫ c, D (coefficientConstantCenter U c+x) ∂μ ∂μ :=
      integral_congr_ae (ae_of_all μ hshift)
    _ = ∫ c, ∫ x, D (coefficientConstantCenter U c+x) ∂μ ∂μ :=
      (integral_integral_swap hi').symm
    _ = _ := by simp only [integral_add_left_eq_self, integral_const, probReal_univ, one_smul]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical

theorem nonconstantCoefficientDensity_probability {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := K) U)]
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    [∀ j, MeasurableSpace (SubspaceArrayTorus Unit (U j))]
    [∀ j, BorelSpace (SubspaceArrayTorus Unit (U j))]
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ s : CoefficientSlot K m, Measure (SubspaceArrayTorus Unit (U s.1)))
    [∀ s, (ν s).IsAddLeftInvariant] [∀ s, IsProbabilityMeasure (ν s)]
    (f : ∀ s : CoefficientSlot K m, SubspaceArrayTorus Unit (U s.1) → ℝ)
    (hfi : ∀ s, Integrable (f s) (ν s)) (hf0 : ∀ s x, 0 ≤ f s x)
    (hmass : ∀ s, (∫ x, f s x ∂ν s) = 1) :
    Integrable (coefficientProductDensity U (nonconstantCoefficientFactor U f)) μ ∧
      (∀ x, 0 ≤ coefficientProductDensity U (nonconstantCoefficientFactor U f) x) ∧
      (∫ x, coefficientProductDensity U (nonconstantCoefficientFactor U f) x ∂μ) = 1 := by
  apply coefficientProductDensity_probability U μ ν
  · intro s
    change Integrable (fun x => if s.2.val = 0 then 1 else f s x) (ν s)
    by_cases hs : s.2.val = 0
    · simpa only [ite_eq_left hs] using
        (integrable_const (1 : ℝ) (μ := ν s))
    · simpa only [ite_eq_right hs] using hfi s
  · intro s x
    by_cases hs : s.2.val = 0
    · simp only [nonconstantCoefficientFactor, ite_eq_left hs, zero_le_one]
    · simpa only [nonconstantCoefficientFactor, ite_eq_right hs] using hf0 s x
  · intro s
    by_cases hs : s.2.val = 0
    · simp only [nonconstantCoefficientFactor, ite_eq_left hs, integral_const,
        probReal_univ, one_smul]
    · simpa only [nonconstantCoefficientFactor, ite_eq_right hs] using hmass s

theorem coefficientProductDensity_fiberAverage_cap {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := K) U)]
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    [∀ j, MeasurableSpace (SubspaceArrayTorus Unit (U j))]
    [∀ j, BorelSpace (SubspaceArrayTorus Unit (U j))]
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ s : CoefficientSlot K m, Measure (SubspaceArrayTorus Unit (U s.1)))
    [∀ s, (ν s).IsAddLeftInvariant] [∀ s, IsProbabilityMeasure (ν s)]
    (f : ∀ s : CoefficientSlot K m, SubspaceArrayTorus Unit (U s.1) → ℝ)
    (hf : ∀ s, Measurable (f s)) (hfi : ∀ s, Integrable (f s) (ν s))
    (hf0 : ∀ s x, 0 ≤ f s x) (hmass : ∀ s, (∫ x, f s x ∂ν s) = 1)
    (C : Fin m → ℝ)
    (hC : ∀ (s : CoefficientSlot K m), s.2.val = 0 → ∀ x, f s x ≤ C s.1)
    (t : K → ℤ) (y : CoefficientTorus (K := Empty) U) :
    Integrable (fun x => coefficientProductDensity U f (coefficientFiberMap U t y x)) μ ∧
      coefficientFiberAverage U μ t (coefficientProductDensity U f) y ∈ Set.Icc (0 : ℝ) (∏ j, C j) := by
  have hR := nonconstantCoefficientDensity_probability U μ ν f hfi hf0 hmass
  have hD : Measurable (coefficientProductDensity U f) :=
    Finset.measurable_prod _ (fun s _ => (hf s).comp
      ((measurable_pi_apply s).comp (coefficientCoordinateTorus_continuous U).measurable))
  have hb := coefficientProductDensity_fiber_bound U f hf0 C hC t y
  have hi : Integrable (fun x => coefficientProductDensity U f (coefficientFiberMap U t y x)) μ :=
    (hR.1.const_mul (∏ j, C j)).mono'
      (hD.comp (coefficientFiberMap_continuous U t y).measurable).aestronglyMeasurable
      (ae_of_all μ (fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (coefficientProductDensity_nonneg U f hf0 _)]
        exact hb x))
  refine ⟨hi, coefficientFiberAverage_nonneg U μ t _ (coefficientProductDensity_nonneg U f hf0) y, ?_⟩
  calc
    _ ≤ ∫ x, (∏ j, C j) * coefficientProductDensity U (nonconstantCoefficientFactor U f) x ∂μ :=
      integral_mono hi (hR.1.const_mul _) hb
    _ = ∏ j, C j := by rw [integral_const_mul, hR.2.2, mul_one]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule
open scoped BigOperators

variable {K : Type*} [Fintype K] {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (c w : ∀ j : Fin m, I j → BoundedCoefficientExponent K (j.val + 1) → ℝ)
variable (p : ∀ j : Fin m, Fin (n j) → BoundedCoefficientExponent K (j.val + 1) → PMF ℤ)

noncomputable def canonicalCoefficientFactor (s : CoefficientSlot K m)
    (y : SubspaceArrayTorus Unit (U s.1)) : ℝ :=
  canonicalMixedDensity (euclideanSubspace (U s.1)) (b s.1) (hb s.1) (o s.1)
    (fun i => c s.1 i s.2) (fun i => w s.1 i s.2) (fun i => p s.1 i s.2)
    ((euclideanSubspaceTorusEquiv (U s.1)).symm y)

theorem canonicalCoefficientDensity_product :
    canonicalCoefficientDensity U b hb o c w p =
      coefficientProductDensity U (canonicalCoefficientFactor U b hb o c w p) := by
  funext x
  unfold canonicalCoefficientDensity canonicalArrayDensity coefficientProductDensity
  rw [Fintype.prod_sigma]
  rfl

variable [∀ j, MeasurableSpace (SubspaceArrayTorus Unit (U j))]
variable [∀ j, BorelSpace (SubspaceArrayTorus Unit (U j))]

omit [Fintype K] in
theorem canonicalCoefficientFactor_measurable (s : CoefficientSlot K m) :
    Measurable (canonicalCoefficientFactor U b hb o c w p s) :=
  (canonicalMixedDensity_measurable _ (b s.1) (hb s.1) (o s.1) _ _ _).comp
    (euclideanSubspaceTorusMeasurableEquiv (U s.1)).symm.measurable

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable [CompactSpace (CoefficientTorus (K := K) U)]
variable [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
variable (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

include ν in
theorem canonicalCoefficientDensity_fiber_cap (hw : ∀ j i d, 0 < w j i d)
    (hs : ∀ j d x, mixedCoefficientDensity (fun i => c j i d) (fun i => w j i d)
      (fun i => p j i d) x ≠ 0 → normalizedLatticePoint (euclideanSubspace (U j)) (b j)
        (orthonormalMixedChart (o j) x) ∈ standardLatticeSmallBox (J j))
    (C : Fin m → ℝ)
    (hC : ∀ (s : CoefficientSlot K m), s.2.val = 0 → ∀ y,
      canonicalCoefficientFactor U b hb o c w p s y ≤ C s.1)
    (t : K → ℤ) (y : CoefficientTorus (K := Empty) U) :
    Integrable (fun x => canonicalCoefficientDensity U b hb o c w p (coefficientFiberMap U t y x)) μ ∧
      coefficientFiberAverage U μ t (canonicalCoefficientDensity U b hb o c w p) y ∈
        Set.Icc (0 : ℝ) (∏ j, C j) := by
  let ξ := fun s : CoefficientSlot K m => euclideanSubspaceTorusMeasure (U s.1) (ν s.1)
  let : ∀ s, IsProbabilityMeasure (ξ s) :=
    fun s => euclideanSubspaceTorusMeasure_probability (U s.1) (ν s.1)
  let : ∀ s, (ξ s).IsAddLeftInvariant :=
    fun s => euclideanSubspaceTorusMeasure_invariant (U s.1) (ν s.1)
  have hmass (s : CoefficientSlot K m) := canonicalMixedDensity_mass _ (b s.1) (hb s.1) (o s.1)
    (ν s.1) (fun i => c s.1 i s.2) (fun i => w s.1 i s.2) (fun i => hw s.1 i s.2)
    (fun i => p s.1 i s.2) (hs s.1 s.2)
  have hfactor (s : CoefficientSlot K m) := euclideanSubspaceTorusMeasure_mass (U s.1) (ν s.1)
    _ (hmass s).1 (hmass s).2
  rw [canonicalCoefficientDensity_product]
  exact coefficientProductDensity_fiberAverage_cap U μ ξ (canonicalCoefficientFactor U b hb o c w p)
    (canonicalCoefficientFactor_measurable U b hb o c w p) (fun s => (hfactor s).1)
    (fun s x => canonicalMixedDensity_nonneg _ (b s.1) (hb s.1) (o s.1) _ _
      (fun i => hw s.1 i s.2) _ _) (fun s => (hfactor s).2) C hC t y

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

variable {K : Type*} [Fintype K] {m : ℕ} {J : Fin m → Type*}
variable [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))

omit [∀ j, Fintype (J j)] in
theorem exists_subtractive_constant_center (x : CoefficientTorus (K := K) U) :
    ∃ c : ∀ j, U j, coefficientConstantCenter U x =
      -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
        (constantCoefficientArray (K := K) U (fun s => c s.1))) := by
  obtain ⟨v, hv⟩ := QuotientAddGroup.mk'_surjective (coefficientIntegerLattice U)
    (-(coefficientEvaluationTorus U 0 x))
  let c := fun j => v ⟨j, zeroCoefficientExponent Empty (j.val + 1)⟩
  have hc : (fun s : CoefficientSlot Empty m => c s.1) = v := by
    funext s
    rcases s with ⟨j,d⟩
    rw [emptyCoefficientExponent_eq (j.val + 1) d]
  refine ⟨c, ?_⟩
  rw [← constantCoefficientTorusMap_mk, hc, hv, map_neg, neg_neg]
  rfl

omit [∀ j, Fintype (J j)] in
theorem centeredAffineCoefficientTorus_eq_subtractive {V : Type*}
    (p : ∀ j, VectorPolynomial V ℝ (J j → ℝ)) (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (c : ∀ j, U j) (frame : Option K → V → ℝ) :
    centeredAffineCoefficientTorus U p hm c frame =
      -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
        (constantCoefficientArray U (fun s => c s.1))) +
      affineSampleCoefficientTorus U p hm frame := by
  rw [centeredAffineCoefficientTorus, centeredAffineCoefficientArray, map_sub]
  exact sub_eq_neg_add _ _

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory
open scoped BigOperators

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable (V : Fin m → ℝ) (hV : ∀ j, 0 ≤ V j)
variable (hv : ∀ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)

include hV hv in
theorem allocatedCoefficientFactor_constant_cap
    (s : CoefficientSlot (LayerSamplerVariables G I n B) m) (hs : s.2.val = 0)
    (y : SubspaceArrayTorus Unit (U s.1)) :
    canonicalCoefficientFactor U b hb o (allocatedLayerCenters B U b S) (allocatedLayerWidths B U b S)
        (allocatedLayerIntegerPMFs B U b hR hσ S) s y ≤
      earlyConstantDensityCap (Fintype.card (I s.1)) (n s.1) (R s.1) (V s.1) := by
  rcases s with ⟨j, d⟩
  have hd : d = constantCoefficientSlot _ _ := Subtype.ext hs
  subst d
  simpa only [canonicalCoefficientFactor, allocatedLayerCenters_constant,
    allocatedLayerWidths_constant, allocatedLayerIntegerPMFs_constant] using
    canonicalMixedDensity_constant_cap (euclideanSubspace (U j)) (b j) (hb j) (o j)
      (hR j) (hV j) (hv j) ((euclideanSubspaceTorusEquiv (U j)).symm y)

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
variable [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
variable (hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (hCinv : ∀ j, 0 ≤ Cinv j)
variable (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cinv j * ‖x‖)
variable (hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)

include hV hv ν hσ1 Cinv hCinv hchart hsmall

theorem allocatedCoefficientDensity_fiber_cap (t : LayerSamplerVariables G I n B → ℤ)
    (y : CoefficientTorus (K := Empty) U) :
    Integrable (fun x => allocatedCoefficientDensity B U b hb o hR hσ S (coefficientFiberMap U t y x)) μ ∧
      coefficientFiberAverage U μ t (allocatedCoefficientDensity B U b hb o hR hσ S) y ∈
        Set.Icc (0 : ℝ) (∏ j, earlyConstantDensityCap (Fintype.card (I j)) (n j) (R j) (V j)) := by
  let : ∀ j, BorelSpace (SubspaceArrayTorus Unit (U j)) := fun _ => QuotientAddGroup.borelSpace
  exact canonicalCoefficientDensity_fiber_cap U b hb o _ _ _ μ ν
    (allocatedLayerWidths_pos B U b hR hσ S)
    (allocatedLayerColumns_chart B U b hR hσ S o hσ1 Cinv hCinv hchart hsmall)
    (fun j => earlyConstantDensityCap (Fintype.card (I j)) (n j) (R j) (V j))
    (allocatedCoefficientFactor_constant_cap B U b hb o hR hσ S V hV hv) t y

theorem selectedCoefficientDensity_fiber_cap (L₀ : ℕ) (t : LayerSamplerVariables G I n B → ℤ)
    (y : CoefficientTorus (K := Empty) U) :
    Integrable (fun x => selectedCoefficientDensity (G := G) B U b hb o R σ hR hσ L₀
        (coefficientFiberMap U t y x)) μ ∧
      coefficientFiberAverage U μ t (selectedCoefficientDensity (G := G) B U b hb o R σ hR hσ L₀) y ∈
        Set.Icc (0 : ℝ) (∏ j, earlyConstantDensityCap (Fintype.card (I j)) (n j) (R j) (V j)) :=
  allocatedCoefficientDensity_fiber_cap B U b hb o hR hσ
    (selectedLayerSamplerScale (G := G) B U b R σ hR hσ L₀) V hV hv μ ν hσ1 Cinv hCinv hchart hsmall t y

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.CoefficientResidualCharacter
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

noncomputable def coefficientResidualFunctional {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (t : K → ℤ)
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ) : CoefficientArray (K := K) U →ₗ[ℝ] ℝ :=
  (coefficientArrayFunctional U frequency).comp (coefficientResidualArray U t)

theorem coefficientResidualFunctional_integral {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (t : K → ℤ)
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (x : CoefficientArray (K := K) U) (hx : x ∈ coefficientIntegerLattice U) :
    ∃ n : ℤ, coefficientResidualFunctional U t frequency x = n :=
  coefficientArrayFunctional_integral U frequency _
    (coefficientResidualArray_preserves_lattice U t x hx)

theorem coefficientTorusCharacter_fiber {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (t : K → ℤ)
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (y : CoefficientTorus (K := Empty) U) (x : CoefficientTorus (K := K) U) :
    coefficientTorusCharacter U frequency (coefficientFiberMap U t y x) =
      coefficientTorusCharacter U frequency (constantCoefficientTorusMap U y) *
        quotientLinearCharacter (coefficientIntegerLattice U) (coefficientResidualFunctional U t frequency)
          (coefficientResidualFunctional_integral U t frequency) x := by
  unfold coefficientFiberMap
  change quotientLinearCharacter _ _ _ (_ + _) = _
  rw [quotientLinearCharacter_add]
  congr 1
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective (coefficientIntegerLattice U) x
  rw [coefficientEvaluationTorus_mk, constantCoefficientTorusMap_mk, ← map_sub]
  rfl

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CoefficientFiberOrthogonality
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical

theorem coefficientTorusCharacter_fiber_integrable {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (t : K → ℤ)
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (μ : Measure (CoefficientTorus (K := K) U)) [IsFiniteMeasure μ]
    (y : CoefficientTorus (K := Empty) U) :
    Integrable (fun x => coefficientTorusCharacter U frequency (coefficientFiberMap U t y x)) μ := by
  have hc : Continuous (coefficientTorusCharacter U frequency) :=
    quotientLinearCharacter_continuous _ _ _
      (coefficientArrayFunctional U frequency).continuous_of_finiteDimensional
  apply Integrable.of_bound (hc.comp (coefficientFiberMap_continuous U t y)).aestronglyMeasurable 1
  exact ae_of_all μ (fun x => (quotientLinearCharacter_norm _ _ _ _).le)

theorem coefficientTorusCharacter_fiberAverage {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (t : K → ℤ)
    [MeasurableSpace (CoefficientTorus (K := K) U)] [MeasurableAdd₂ (CoefficientTorus (K := K) U)]
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (y : CoefficientTorus (K := Empty) U) :
    coefficientFiberAverage U μ t (coefficientTorusCharacter U frequency) y =
      if coefficientResidualFunctional U t frequency = 0 then
        coefficientTorusCharacter U frequency (constantCoefficientTorusMap U y) else 0 := by
  unfold coefficientFiberAverage
  simp_rw [coefficientTorusCharacter_fiber]
  rw [integral_const_mul, quotientLinearCharacter_integral]
  split_ifs <;> simp

theorem coefficientTorusCharacter_fiberAverage_evaluation {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (t : K → ℤ)
    [MeasurableSpace (CoefficientTorus (K := K) U)] [MeasurableAdd₂ (CoefficientTorus (K := K) U)]
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (x : CoefficientTorus (K := K) U) :
    coefficientFiberAverage U μ t (coefficientTorusCharacter U frequency) (coefficientEvaluationTorus U t x) =
      if coefficientResidualFunctional U t frequency = 0 then coefficientTorusCharacter U frequency x else 0 := by
  rw [coefficientTorusCharacter_fiberAverage]
  by_cases h : coefficientResidualFunctional U t frequency = 0
  · rw [ite_eq_left h, ite_eq_left h]
    have he := coefficientTorusCharacter_fiber U t frequency (coefficientEvaluationTorus U t x) x
    simpa only [coefficientFiberMap_retraction, h, quotientLinearCharacter_zero, mul_one] using he.symm
  · simp only [ite_eq_right h]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.OneSiteResidualFactor
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial

theorem coefficientResidualFunctional_eq_zero_iff_oneSite {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (t : K → ℤ) (difference : Fin 0 → K → ℤ)
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ) :
    coefficientResidualFunctional U t frequency = 0 ↔
      affineCubeModeFactors U t difference frequency := by
  change (coefficientArrayFunctional U frequency).comp (coefficientResidualArray U t) = 0 ↔ _
  rw [coefficientResidualArray_factor_iff]
  have hsite : (fun s : Finset (Fin 0) => affineSite (fun k => (t k : ℝ))
      (fun i k => (difference i k : ℝ)) s) =
      (fun (_s : Finset (Fin 0)) (k : Option K) => k.elim (1 : ℝ) (fun k => (t k : ℝ))) := by
    funext s k
    have hs : s = ∅ := Subsingleton.elim _ _
    subst s
    cases k <;> simp [affineSite]
  constructor
  · rintro ⟨M, hM⟩ j
    obtain ⟨Mj, hMj⟩ := coefficientArray_factor_to_bounded_site U t (∅ : Finset (Fin 0)) frequency M hM j
    refine ⟨Mj, ?_⟩
    let L := (coefficientFunctional (fun d a => (frequency j d a : ℝ))).comp (map (U j).subtype)
    have hb : ∀ p : VectorPolynomial K ℝ (U j), DegreeLE (1 : K → ℕ) (j.val + 1) p →
        L p = Mj (VectorPolynomial.siteEvaluation (fun _ : Finset (Fin 0) => fun k => (t k : ℝ)) p) := hMj
    have hh := (homogeneous_site_factorization_iff (j.val + 1)
      (fun _ : Finset (Fin 0) => fun k => (t k : ℝ)) L Mj).mpr hb
    change ∀ p, Homogeneous (j.val + 1) p → affineModeLift L p = _ at hh
    simpa only [L, affineModeLift_comp_map, LinearMap.comp_apply, hsite] using hh
  · intro hf
    apply coefficientArray_factor_of_bounded_site (S := Finset (Fin 0)) U t frequency
    intro j
    obtain ⟨Mj, hMj⟩ := affineCubeModeFactors_bounded U t difference frequency hf j
    refine ⟨Mj, ?_⟩
    have he : (fun (s : Finset (Fin 0)) k => ((affineSite t difference s (some k) : ℤ) : ℝ)) =
        (fun (_s : Finset (Fin 0)) k => (t k : ℝ)) := by
      funext s k
      have hs : s = ∅ := Subsingleton.elim _ _
      subst s
      simp [affineSite]
    simpa only [he] using hMj

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.OneSiteFourierAverage
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory VectorPolynomial
open scoped BigOperators Classical

theorem coefficientTorusFourierSum_fiber_integrable {K F : Type*} [Fintype K] [Fintype F] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ)) (t : K → ℤ)
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ) (c : F → ℂ)
    (μ : Measure (CoefficientTorus (K := K) U)) [IsFiniteMeasure μ]
    (y : CoefficientTorus (K := Empty) U) :
    Integrable (fun x => coefficientTorusFourierSum U frequency c (coefficientFiberMap U t y x)) μ := by
  apply integrable_finsetSum
  intro a _
  exact (coefficientTorusCharacter_fiber_integrable U t (frequency a) μ y).const_mul (c a)

theorem coefficientTorusFourierSum_fiberAverage {K F : Type*} [Fintype K] [Fintype F] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (t : K → ℤ) (difference : Fin 0 → K → ℤ)
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ) (c : F → ℂ)
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (x : CoefficientTorus (K := K) U) :
    coefficientFiberAverage U μ t (coefficientTorusFourierSum U frequency c) (coefficientEvaluationTorus U t x) =
      ∑ a, if affineCubeModeFactors U t difference (frequency a) then
        c a * coefficientTorusCharacter U (frequency a) x else 0 := by
  change (∫ z, ∑ a, c a * coefficientTorusCharacter U (frequency a)
    (coefficientFiberMap U t (coefficientEvaluationTorus U t x) z) ∂μ) = _
  rw [integral_finsetSum _ (fun a _ =>
    (coefficientTorusCharacter_fiber_integrable U t (frequency a) μ _).const_mul (c a))]
  simp only [integral_const_mul]
  change (∑ a, c a * coefficientFiberAverage U μ t (coefficientTorusCharacter U (frequency a))
    (coefficientEvaluationTorus U t x)) = _
  simp only [coefficientTorusCharacter_fiberAverage_evaluation,
    coefficientResidualFunctional_eq_zero_iff_oneSite U t difference, mul_ite, mul_zero]

theorem affineCubeFourierProjection_eq_fiberAverage {I K F : Type*} [Fintype K] [Fintype F] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (t : K → ℤ) (difference : Fin 0 → K → ℤ)
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ) (c : F → ℂ)
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j) (b : Option K → I → ℝ) :
    affineCubeFourierProjection U t difference frequency p c b =
      coefficientFiberAverage U μ t (coefficientTorusFourierSum U frequency c)
        (coefficientEvaluationTorus U t (affineSampleCoefficientTorus U p hm b)) := by
  rw [coefficientTorusFourierSum_fiberAverage U t difference]
  simp only [coefficientTorusCharacter_sample U _ p hp hm b, affineCubeFourierProjection]

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.CoefficientFourierTranslation
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators

variable {K F : Type*} [Fintype K] [Fintype F] {m : ℕ}
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))

theorem coefficientTorusCharacter_add (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (y x : CoefficientTorus (K := K) U) :
    coefficientTorusCharacter U frequency (y+x) =
      coefficientTorusCharacter U frequency y * coefficientTorusCharacter U frequency x :=
  quotientLinearCharacter_add _ _ _ _ _

theorem coefficientTorusFourierSum_add
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ) (c : F → ℂ)
    (y x : CoefficientTorus (K := K) U) :
    coefficientTorusFourierSum U frequency c (y+x) =
      coefficientTorusFourierSum U frequency
        (fun a => c a * coefficientTorusCharacter U (frequency a) y) x := by
  simp only [coefficientTorusFourierSum, coefficientTorusCharacter_add, mul_assoc]

theorem coefficientFourier_translate_norm
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ) (c : F → ℂ)
    (y : CoefficientTorus (K := K) U) :
    (∑ a, ‖c a * coefficientTorusCharacter U (frequency a) y‖) = ∑ a, ‖c a‖ := by
  simp only [norm_mul, coefficientTorusCharacter_norm, mul_one]

theorem coefficientFourier_translate_approx (D : CoefficientTorus (K := K) U → ℝ)
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ) (c : F → ℂ) {δ : ℝ}
    (happrox : ∀ x, ‖(D x : ℂ) - coefficientTorusFourierSum U frequency c x‖ ≤ δ)
    (y x : CoefficientTorus (K := K) U) :
    ‖(D (y+x) : ℂ) - coefficientTorusFourierSum U frequency
      (fun a => c a * coefficientTorusCharacter U (frequency a) y) x‖ ≤ δ := by
  rw [← coefficientTorusFourierSum_add]
  exact happrox (y+x)

theorem bounded_coefficient_translate_fiber_integrable
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (μ : Measure (CoefficientTorus (K := K) U)) [IsFiniteMeasure μ]
    (D : CoefficientTorus (K := K) U → ℝ) (hD : Measurable D)
    {M : ℝ} (hbound : ∀ x, ‖D x‖ ≤ M)
    (y : CoefficientTorus (K := K) U) (t : K → ℤ)
    (z : CoefficientTorus (K := Empty) U) :
    Integrable (fun x => D (y + coefficientFiberMap U t z x)) μ := by
  apply Integrable.of_bound
    (hD.comp (measurable_const.add (coefficientFiberMap_continuous U t z).measurable)).aestronglyMeasurable M
  exact ae_of_all μ (fun x => hbound _)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.OneSiteWeightIdentity
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial

theorem layeredSiteWeight_oneSite {I K : Type*} [Fintype K]
    (root : K → ℤ) (difference : Fin 0 → K → ℤ) (φ : (I → ℝ) → ℂ)
    (b : Option K → I → ℝ) :
    layeredSiteWeight 0 (fun s => affineSite root difference s) (fun _ => φ) b =
      φ (integerSiteValue (affineSite root difference ∅) b) := by
  simp only [layeredSiteWeight, map_zero, AddCircle.coe_zero,
    CircleFourier.character_zero, one_mul]
  exact Fintype.prod_subsingleton
    (fun s : Finset (Fin 0) => φ (integerSiteValue (affineSite root difference s) b))
    (∅ : Finset (Fin 0))

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.ProductOneSiteProjectionCap
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory VectorPolynomial

theorem affineCubeFourierProjection_approx {I K F : Type*} [Fintype K] [Fintype F] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (t : K → ℤ) (difference : Fin 0 → K → ℤ)
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ) (c : F → ℂ)
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (D : CoefficientTorus (K := K) U → ℝ) {η : ℝ}
    (happrox : ∀ x, ‖coefficientTorusFourierSum U frequency c x - (D x : ℂ)‖ ≤ η)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j) (b : Option K → I → ℝ)
    (hD : Integrable (fun x => D (coefficientFiberMap U t
      (coefficientEvaluationTorus U t (affineSampleCoefficientTorus U p hm b)) x)) μ) :
    ‖affineCubeFourierProjection U t difference frequency p c b -
      ((coefficientFiberAverage U μ t D
        (coefficientEvaluationTorus U t (affineSampleCoefficientTorus U p hm b)) : ℝ) : ℂ)‖ ≤ η := by
  rw [affineCubeFourierProjection_eq_fiberAverage U t difference frequency c μ p hp hm b]
  have he := coefficientFiberAverage_approx U μ t (coefficientTorusFourierSum U frequency c)
    (fun x => (D x : ℂ)) happrox _
    (coefficientTorusFourierSum_fiber_integrable U t frequency c μ _) hD.ofReal
  simpa only [coefficientFiberAverage, integral_complex_ofReal] using he

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory VectorPolynomial

theorem oneSiteDensity_projection_error {X I K F : Type*} [Fintype X] [Fintype K] [Fintype F] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (t : K → ℤ) (difference : Fin 0 → K → ℤ)
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ) (c : F → ℂ)
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (D : CoefficientTorus (K := K) U → ℝ) {η ε B : ℝ} (hη : 0 ≤ η)
    (happrox : ∀ x, ‖coefficientTorusFourierSum U frequency c x - (D x : ℂ)‖ ≤ η)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (prob : FiniteProbabilityWeights X) (b : X → Option K → I → ℝ) (w : X → ℂ)
    (hD : ∀ x, prob.weight x ≠ 0 → Integrable (fun z => D (coefficientFiberMap U t
      (coefficientEvaluationTorus U t (affineSampleCoefficientTorus U p hm (b x))) z)) μ)
    (hw : prob.mean (fun x => ‖w x‖) ≤ B)
    (hprojection : ‖prob.complexMean (fun x => w x * affineCubeFourierSum frequency p c (b x)) -
      prob.complexMean (fun x => w x * affineCubeFourierProjection U t difference frequency p c (b x))‖ ≤ ε) :
    ‖prob.complexMean (fun x => w x * (D (affineSampleCoefficientTorus U p hm (b x)) : ℂ)) -
      prob.complexMean (fun x => w x * ((coefficientFiberAverage U μ t D
        (coefficientEvaluationTorus U t (affineSampleCoefficientTorus U p hm (b x))) : ℝ) : ℂ))‖ ≤
      2 * B * η + ε := by
  apply prob.weighted_projection_comparison w _
    (fun x => affineCubeFourierSum frequency p c (b x))
    (fun x => affineCubeFourierProjection U t difference frequency p c (b x)) _ hη hw
  · intro x _
    rw [norm_sub_rev]
    simpa only [affineCubeFourierSum, coefficientTorusFourierSum,
      coefficientTorusCharacter_sample U _ p hp hm] using happrox (affineSampleCoefficientTorus U p hm (b x))
  · intro x hx
    exact affineCubeFourierProjection_approx U t difference frequency c μ D happrox p hp hm (b x) (hD x hx)
  · exact hprojection

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory VectorPolynomial
open scoped BigOperators

theorem affineCubeFourierProjection_product_cap {I K F : Type*} [Fintype K] [Fintype F] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := K) U)]
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    [∀ j, MeasurableSpace (SubspaceArrayTorus Unit (U j))]
    [∀ j, BorelSpace (SubspaceArrayTorus Unit (U j))]
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ s : CoefficientSlot K m, Measure (SubspaceArrayTorus Unit (U s.1)))
    [∀ s, (ν s).IsAddLeftInvariant] [∀ s, IsProbabilityMeasure (ν s)]
    (f : ∀ s : CoefficientSlot K m, SubspaceArrayTorus Unit (U s.1) → ℝ)
    (hf : ∀ s, Measurable (f s)) (hfi : ∀ s, Integrable (f s) (ν s))
    (hf0 : ∀ s x, 0 ≤ f s x) (hmass : ∀ s, (∫ x, f s x ∂ν s) = 1)
    (C : Fin m → ℝ)
    (hC : ∀ (s : CoefficientSlot K m), s.2.val = 0 → ∀ x, f s x ≤ C s.1)
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ) (c : F → ℂ) {η : ℝ}
    (happrox : ∀ x, ‖coefficientTorusFourierSum U frequency c x -
      (coefficientProductDensity U f x : ℂ)‖ ≤ η)
    (t : K → ℤ) (difference : Fin 0 → K → ℤ)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j) (b : Option K → I → ℝ) :
    ‖affineCubeFourierProjection U t difference frequency p c b‖ ≤ (∏ j, C j) + η := by
  let y := coefficientEvaluationTorus U t (affineSampleCoefficientTorus U p hm b)
  let D := coefficientProductDensity U f
  let A := affineCubeFourierProjection U t difference frequency p c b
  let d := coefficientFiberAverage U μ t D y
  have hd := coefficientProductDensity_fiberAverage_cap U μ ν f hf hfi hf0 hmass C hC t y
  have he : ‖A - (d : ℂ)‖ ≤ η :=
    affineCubeFourierProjection_approx U t difference frequency c μ D happrox p hp hm b hd.1
  have hdn : ‖(d : ℂ)‖ ≤ ∏ j, C j := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd.2.1]
    exact hd.2.2
  change ‖A‖ ≤ _
  calc
    ‖A‖ = ‖(A - (d : ℂ)) + (d : ℂ)‖ := by rw [sub_add_cancel]
    _ ≤ ‖A - (d : ℂ)‖ + ‖(d : ℂ)‖ := norm_add_le _ _
    _ ≤ η + ∏ j, C j := add_le_add he hdn
    _ = _ := add_comm _ _

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AffineOneSiteNormalizedLaw
noncomputable section
namespace OAI

section

namespace Erdos3

theorem selectedResidueDensityPMF_test_le {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x)
    (D g φ : (K × I → ℤ) → ℝ) (hD0 : ∀ x, 0 ≤ D x)
    (hD : 0 < selectedResidueDensityMass modulus G V D)
    {C ε a : ℝ} (ha : 0 < a) (hlower : a ≤ selectedResidueDensityMass modulus G V D)
    (hg : ∀ x, g x ≤ C) (hφ : ∀ x, 0 ≤ φ x)
    (he : |(∑' x, (selectedResidueSmoothPMF modulus G V hV hZ x).toReal * (D x * φ x)) -
      ∑' x, (selectedResidueSmoothPMF modulus G V hV hZ x).toReal * (g x * φ x)| ≤ ε) :
    (∑' x, (selectedResidueDensityPMF modulus G V hV hZ D hD0 hD x).toReal * φ x) ≤
      (C * (∑' x, (selectedResidueSmoothPMF modulus G V hV hZ x).toReal * φ x) + ε) / a := by
  let prob := selectedResidueFiniteLaw modulus G V hV hZ
  have hmean (f : (K × I → ℤ) → ℝ) : prob.mean (fun x => f x.val) =
      ∑' x, (selectedResidueSmoothPMF modulus G V hV hZ x).toReal * f x :=
    selectedResidueFiniteLaw_mean modulus G V hV hZ f
  have hm : prob.mean (fun x => D x.val) = selectedResidueDensityMass modulus G V D :=
    selectedResidueFiniteLaw_densityMass modulus G V hV hZ D
  have hb := prob.mean_mul_le_of_capped_comparison (ε := ε) (fun x => D x.val) (fun x => g x.val)
    (fun x => φ x.val) (fun x => hφ x.val) (fun x => hg x.val)
    (by
      rw [hmean (fun x => D x * φ x), hmean (fun x => g x * φ x)]
      exact he)
  have hn := prob.reweightPositive_test_le (fun x => D x.val) (fun x => hD0 x.val)
    (hm.symm ▸ hD) (fun x => φ x.val) (fun x => hφ x.val) ha (hm.symm ▸ hlower) hb
  rw [FiniteProbabilityWeights.reweightPositive_mean, hm,
    hmean (fun x => D x * φ x), hmean φ] at hn
  rw [selectedResidueDensityPMF_mean]
  exact hn

theorem selectedResidueDensityPMF_test_le_of_complex {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x)
    (D g φ : (K × I → ℤ) → ℝ) (hD0 : ∀ x, 0 ≤ D x)
    (hD : 0 < selectedResidueDensityMass modulus G V D)
    {C ε a : ℝ} (ha : 0 < a) (hlower : a ≤ selectedResidueDensityMass modulus G V D)
    (hg : ∀ x, g x ≤ C) (hφ : ∀ x, 0 ≤ φ x)
    (he : ‖(∑' x, ((selectedResidueSmoothPMF modulus G V hV hZ x).toReal : ℂ) * ((φ x : ℂ) * (D x : ℂ))) -
      ∑' x, ((selectedResidueSmoothPMF modulus G V hV hZ x).toReal : ℂ) * ((φ x : ℂ) * (g x : ℂ))‖ ≤ ε) :
    (∑' x, (selectedResidueDensityPMF modulus G V hV hZ D hD0 hD x).toReal * φ x) ≤
      (C * (∑' x, (selectedResidueSmoothPMF modulus G V hV hZ x).toReal * φ x) + ε) / a := by
  apply selectedResidueDensityPMF_test_le modulus G V hV hZ D g φ hD0 hD ha hlower hg hφ
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_tsum, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at he
  simpa only [mul_comm, mul_left_comm, mul_assoc] using he

end Erdos3

end

section

namespace Erdos3

theorem selectedResidueSmoothPMF_test_le_of_complex {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x)
    (D g φ : (K × I → ℤ) → ℝ) {C ε : ℝ}
    (hg : ∀ x, g x ≤ C) (hφ : ∀ x, 0 ≤ φ x)
    (he : ‖(∑' x, ((selectedResidueSmoothPMF modulus G V hV hZ x).toReal : ℂ) *
        ((φ x : ℂ) * (D x : ℂ))) -
      ∑' x, ((selectedResidueSmoothPMF modulus G V hV hZ x).toReal : ℂ) *
        ((φ x : ℂ) * (g x : ℂ))‖ ≤ ε) :
    (∑' x, (selectedResidueSmoothPMF modulus G V hV hZ x).toReal * (φ x * D x)) ≤
      C * (∑' x, (selectedResidueSmoothPMF modulus G V hV hZ x).toReal * φ x) + ε := by
  let prob := selectedResidueFiniteLaw modulus G V hV hZ
  have hmean (f : (K × I → ℤ) → ℝ) : prob.mean (fun x => f x.val) =
      ∑' x, (selectedResidueSmoothPMF modulus G V hV hZ x).toReal * f x :=
    selectedResidueFiniteLaw_mean modulus G V hV hZ f
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_tsum, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at he
  have h := prob.mean_mul_le_of_capped_comparison (ε := ε) (fun x => D x.val)
    (fun x => g x.val) (fun x => φ x.val) (fun x => hφ x.val) (fun x => hg x.val) (by
      rw [hmean (fun x => D x * φ x), hmean (fun x => g x * φ x)]
      simpa only [mul_comm, mul_left_comm, mul_assoc] using he)
  rw [hmean (fun x => D x * φ x), hmean φ] at h
  simpa only [mul_comm, mul_left_comm, mul_assoc] using h

end Erdos3

end

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial

noncomputable def physicalAffineSite {I K : Type*} [Fintype K]
    (root : K → ℤ) (z : Option K × I → ℤ) : I → ℝ :=
  integerSiteValue (fun k => match k with | none => 1 | some k => root k)
    (fun k j => (z (k,j) : ℝ))

theorem integerSiteValue_oneSite {I K : Type*} [Fintype K]
    (root : K → ℤ) (difference : Fin 0 → K → ℤ) (z : Option K × I → ℤ) :
    integerSiteValue (affineSite root difference ∅) (fun k j => (z (k,j) : ℝ)) =
      physicalAffineSite root z := by
  have hs : affineSite root difference ∅ = (fun k => match k with | none => 1 | some k => root k) := by
    funext k
    cases k <;> simp [affineSite]
  rw [hs]
  rfl

theorem layeredSiteWeight_physical {I K : Type*} [Fintype K]
    (root : K → ℤ) (difference : Fin 0 → K → ℤ) (φ : (I → ℝ) → ℂ)
    (z : Option K × I → ℤ) :
    layeredSiteWeight 0 (fun s => affineSite root difference s) (fun _ => φ)
      (fun k j => (z (k,j) : ℝ)) = φ (physicalAffineSite root z) := by
  rw [layeredSiteWeight_oneSite, integerSiteValue_oneSite]

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory VectorPolynomial

theorem selectedResidue_oneSite_density_error {I K F : Type*} [Fintype I] [Fintype K] [Fintype F]
    {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (t : K → ℤ) (difference : Fin 0 → K → ℤ)
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ) (c : F → ℂ)
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (D : CoefficientTorus (K := K) U → ℝ) {η ε : ℝ} (hη : 0 ≤ η)
    (happrox : ∀ x, ‖coefficientTorusFourierSum U frequency c x - (D x : ℂ)‖ ≤ η)
    (hD : ∀ y, Integrable (fun x => D (coefficientFiberMap U t y x)) μ)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : I → ℕ) (G : Finset (ColumnResiduePattern (Option K) I stride))
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight stride G V x)
    (w : (Option K × I → ℤ) → ℂ) (hw : ∀ x, ‖w x‖ ≤ 1)
    (hprojection : ‖(∑' x, ((selectedResidueSmoothPMF stride G V hV hZ x).toReal : ℂ) *
      (w x * affineCubeFourierSum frequency p c (fun k j => (x (k, j) : ℝ)))) -
      ∑' x, ((selectedResidueSmoothPMF stride G V hV hZ x).toReal : ℂ) *
        (w x * affineCubeFourierProjection U t difference frequency p c (fun k j => (x (k, j) : ℝ)))‖ ≤ ε) :
    ‖(∑' x, ((selectedResidueSmoothPMF stride G V hV hZ x).toReal : ℂ) *
      (w x * (D (affineSampleCoefficientTorus U p hm (fun k j => (x (k, j) : ℝ))) : ℂ))) -
      ∑' x, ((selectedResidueSmoothPMF stride G V hV hZ x).toReal : ℂ) *
        (w x * ((coefficientFiberAverage U μ t D (coefficientEvaluationTorus U t
          (affineSampleCoefficientTorus U p hm (fun k j => (x (k, j) : ℝ)))) : ℝ) : ℂ))‖ ≤ 2 * η + ε := by
  let prob := selectedResidueFiniteLaw stride G V hV hZ
  have hmean (f : (Option K × I → ℤ) → ℂ) : prob.complexMean (fun x => f x.val) =
      ∑' x, ((selectedResidueSmoothPMF stride G V hV hZ x).toReal : ℂ) * f x :=
    selectedResidueFiniteLaw_complexMean stride G V hV hZ f
  have hw' : prob.mean (fun x => ‖w x.val‖) ≤ 1 :=
    (prob.mean_mono (fun x => hw x.val)).trans_eq (prob.mean_const 1)
  have he := oneSiteDensity_projection_error (ε := ε) U t difference frequency c μ D hη happrox p hp hm
    prob (fun x k j => (x.val (k, j) : ℝ)) (fun x => w x.val) (fun _ _ => hD _) hw'
    (by
      rw [hmean (fun x => w x * affineCubeFourierSum frequency p c (fun k j => (x (k, j) : ℝ))),
        hmean (fun x => w x * affineCubeFourierProjection U t difference frequency p c (fun k j => (x (k, j) : ℝ)))]
      exact hprojection)
  rw [hmean (fun x => w x * (D (affineSampleCoefficientTorus U p hm (fun k j => (x (k, j) : ℝ))) : ℂ)),
    hmean (fun x => w x * ((coefficientFiberAverage U μ t D (coefficientEvaluationTorus U t
      (affineSampleCoefficientTorus U p hm (fun k j => (x (k, j) : ℝ)))) : ℝ) : ℂ))] at he
  simpa only [mul_one] using he

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory VectorPolynomial
open scoped BigOperators

theorem exists_affine_oneSite_density_comparison (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {F : Type*} [Fintype F]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card I : ℝ) ≤ P)
    (_hd : (Fintype.card (Option K × I) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (root : K → ℤ) (difference : Fin 0 → K → ℤ)
    {L C : ℝ} (_hL : 0 ≤ L) (_hC : 0 ≤ C) (_hLP : L ≤ Real.exp P) (_hCP : C ≤ Real.exp P)
    (_hsite : ∀ (s : Finset (Fin 0)) k, |((affineSite root difference s (some k) : ℤ) : ℝ)| ≤ L)
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ)
    (_hbound : ∀ a j d, d.degree ≤ j.val + 1 → ∀ t, |(frequency a j d t : ℝ)| ≤ C)
    (c : F → ℂ) {B : ℝ} (_hB : 0 ≤ B) (_hBP : B ≤ Real.exp P)
    (_hcoefficients : (∑ a, ‖c a‖) ≤ B)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ)
    (_hsize : ∀ k, Real.exp ((P + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (Q : MvPolynomial (Option K × I) ℝ) (_hQ : Q.totalDegree ≤ 0)
    (test : Finset (Fin 0) → (I → ℝ) → ℂ) (_htest : ∀ t v, ‖test t v‖ ≤ 1)
    (G : Finset (ColumnResiduePattern (Option K) I stride)) (_hG : G.Nonempty)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z)
    (_hwidth : ∀ z, ρ * H z.2 ≤ V z)
    (D : CoefficientTorus (K := K) U → ℝ)
    (_hD : ∀ y, Integrable (fun x => D (coefficientFiberMap U root y x)) μ)
    {η : ℝ} (_hη : 0 ≤ η)
    (_happrox : ∀ x, ‖coefficientTorusFourierSum U frequency c x - (D x : ℂ)‖ ≤ η),
    ∃ hZ : 0 < ∑' x, selectedResidueSmoothWeight stride G V x,
    ‖(∑' z : Option K × I → ℤ, ((selectedResidueSmoothPMF stride G V hV hZ z).toReal : ℂ) *
        (layeredSiteWeight Q (fun s => affineSite root difference s) test (fun k j => (z (k, j) : ℝ)) *
          (D (affineSampleCoefficientTorus U p _hm (fun k j => (z (k, j) : ℝ))) : ℂ))) -
      (∑' z : Option K × I → ℤ, ((selectedResidueSmoothPMF stride G V hV hZ z).toReal : ℂ) *
        (layeredSiteWeight Q (fun s => affineSite root difference s) test (fun k j => (z (k, j) : ℝ)) *
          ((coefficientFiberAverage U μ root D (coefficientEvaluationTorus U root
            (affineSampleCoefficientTorus U p _hm (fun k j => (z (k, j) : ℝ)))) : ℝ) : ℂ)))‖ ≤ 2 * η + ε := by
  obtain ⟨A, hA, hprojection⟩ := exists_affine_cube_fourier_projection m 0
  refine ⟨A, hA, ?_⟩
  intro I K _ _ _ J _ F _ P hP hn hd U _ _ μ _ _ root difference
    L C hL hC hLP hCP hsite frequency hbound c B hB hBP hcoefficients p hp hm
    stride hs R S ρ ε hS hSP hρ hε hρP hεP hstride H hsize hrank hR Q hQ test htest
    G hG V hV hwidth D hD η hη happrox
  obtain ⟨hZ, he⟩ := hprojection hP hn hd U root difference linearIndependent_empty_type
    hL hC hLP hCP hsite frequency hbound c hB hBP hcoefficients p hp hm stride hs
    hS hSP hρ hε hρP hεP hstride H hsize hrank hR Q hQ test htest G hG V hV hwidth
  refine ⟨hZ, ?_⟩
  exact selectedResidue_oneSite_density_error U root difference frequency c μ D hη happrox hD p hp hm
    stride G V hV hZ
    (fun z => layeredSiteWeight Q (fun s => affineSite root difference s) test (fun k j => (z (k, j) : ℝ)))
    (fun z => layeredSiteWeight_norm_le Q _ test htest _) he

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory VectorPolynomial
open scoped BigOperators

theorem exists_affine_oneSite_test_domination (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {F : Type*} [Fintype F]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card I : ℝ) ≤ P)
    (_hd : (Fintype.card (Option K × I) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (root : K → ℤ) (difference : Fin 0 → K → ℤ)
    {L C : ℝ} (_hL : 0 ≤ L) (_hC : 0 ≤ C) (_hLP : L ≤ Real.exp P) (_hCP : C ≤ Real.exp P)
    (_hsite : ∀ (s : Finset (Fin 0)) k, |((affineSite root difference s (some k) : ℤ) : ℝ)| ≤ L)
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ)
    (_hbound : ∀ a j d, d.degree ≤ j.val + 1 → ∀ t, |(frequency a j d t : ℝ)| ≤ C)
    (c : F → ℂ) {B : ℝ} (_hB : 0 ≤ B) (_hBP : B ≤ Real.exp P)
    (_hcoefficients : (∑ a, ‖c a‖) ≤ B)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ)
    (_hsize : ∀ k, Real.exp ((P + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (G : Finset (ColumnResiduePattern (Option K) I stride)) (_hG : G.Nonempty)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z)
    (_hwidth : ∀ z, ρ * H z.2 ≤ V z)
    (D : CoefficientTorus (K := K) U → ℝ)
    (_hD : ∀ y, Integrable (fun x => D (coefficientFiberMap U root y x)) μ)
    {η : ℝ} (_hη : 0 ≤ η)
    (_happrox : ∀ x, ‖coefficientTorusFourierSum U frequency c x - (D x : ℂ)‖ ≤ η)
    (_hD0 : ∀ x, 0 ≤ D x) {M a : ℝ} (_ha : 0 < a)
    (_hlower : a ≤ selectedResidueDensityMass stride G V
      (fun z => D (affineSampleCoefficientTorus U p _hm (fun k j => (z (k, j) : ℝ)))))
    (_hcap : ∀ y, coefficientFiberAverage U μ root D y ≤ M)
    (φ : (I → ℝ) → ℝ) (_hφ : ∀ v, φ v ∈ Set.Icc (0 : ℝ) 1),
    ∃ hZ : 0 < ∑' x, selectedResidueSmoothWeight stride G V x,
    ∃ hDpos : 0 < selectedResidueDensityMass stride G V
      (fun z => D (affineSampleCoefficientTorus U p _hm (fun k j => (z (k, j) : ℝ)))),
    (∑' z, (selectedResidueDensityPMF stride G V hV hZ
      (fun z => D (affineSampleCoefficientTorus U p _hm (fun k j => (z (k, j) : ℝ))))
      (fun _ => _hD0 _) hDpos z).toReal *
        φ (integerSiteValue (affineSite root difference ∅) (fun k j => (z (k, j) : ℝ)))) ≤
      (M * (∑' z, (selectedResidueSmoothPMF stride G V hV hZ z).toReal *
        φ (integerSiteValue (affineSite root difference ∅) (fun k j => (z (k, j) : ℝ)))) +
        (2 * η + ε)) / a := by
  obtain ⟨A, hA, hcomparison⟩ := exists_affine_oneSite_density_comparison m
  refine ⟨A, hA, ?_⟩
  intro I K _ _ _ J _ F _ P hP hn hd U _ _ μ _ _ root difference
    L C hL hC hLP hCP hsite frequency hbound c B hB hBP hcoefficients p hp hm
    stride hs R S ρ ε hS hSP hρ hε hρP hεP hstride H hsize hrank hR
    G hG V hV hwidth D hD η hη happrox hD0 M a ha hlower hcap φ hφ
  have hφn (v : I → ℝ) : ‖(φ v : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hφ v).1]
    exact (hφ v).2
  obtain ⟨hZ, he⟩ := hcomparison hP hn hd U μ root difference hL hC hLP hCP hsite frequency hbound
    c hB hBP hcoefficients p hp hm stride hs hS hSP hρ hε hρP hεP hstride H hsize hrank hR
    0 (by simp) (fun _ v => (φ v : ℂ)) (fun _ v => hφn v) G hG V hV hwidth D hD hη happrox
  have hDpos : 0 < selectedResidueDensityMass stride G V
      (fun z => D (affineSampleCoefficientTorus U p hm (fun k j => (z (k, j) : ℝ)))) := ha.trans_le hlower
  refine ⟨hZ, hDpos, ?_⟩
  simp only [layeredSiteWeight_oneSite] at he
  exact selectedResidueDensityPMF_test_le_of_complex (C := M) (ε := 2 * η + ε) (a := a) stride G V hV hZ
    (fun z => D (affineSampleCoefficientTorus U p hm (fun k j => (z (k, j) : ℝ))))
    (fun z => coefficientFiberAverage U μ root D (coefficientEvaluationTorus U root
      (affineSampleCoefficientTorus U p hm (fun k j => (z (k, j) : ℝ)))))
    (fun z => φ (integerSiteValue (affineSite root difference ∅) (fun k j => (z (k, j) : ℝ))))
    (fun _ => hD0 _) hDpos ha hlower
    (fun _ => hcap _) (fun _ => (hφ _).1) he

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory VectorPolynomial
open scoped BigOperators

theorem exists_affine_translated_oneSite_density_comparison (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {F : Type*} [Fintype F]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card I : ℝ) ≤ P)
    (_hd : (Fintype.card (Option K × I) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (root : K → ℤ)
    {L C : ℝ} (_hL : 0 ≤ L) (_hC : 0 ≤ C) (_hLP : L ≤ Real.exp P) (_hCP : C ≤ Real.exp P)
    (_hsite : ∀ k, |(root k : ℝ)| ≤ L)
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ)
    (_hbound : ∀ a j d, d.degree ≤ j.val + 1 → ∀ t, |(frequency a j d t : ℝ)| ≤ C)
    (c : F → ℂ) {B : ℝ} (_hB : 0 ≤ B) (_hBP : B ≤ Real.exp P)
    (_hcoefficients : (∑ a, ‖c a‖) ≤ B)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ)
    (_hsize : ∀ k, Real.exp ((P + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (G : Finset (ColumnResiduePattern (Option K) I stride)) (_hG : G.Nonempty)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z)
    (_hwidth : ∀ z, ρ * H z.2 ≤ V z)
    (D : CoefficientTorus (K := K) U → ℝ) (_hD : Measurable D)
    {M : ℝ} (_hDbound : ∀ x, ‖D x‖ ≤ M)
    {η : ℝ} (_hη : 0 ≤ η)
    (_happrox : ∀ x, ‖(D x : ℂ) - coefficientTorusFourierSum U frequency c x‖ ≤ η)
    (center : CoefficientTorus (K := K) U)
    (φphysical : (I → ℝ) → ℂ) (_hφ : ∀ v, ‖φphysical v‖ ≤ 1),
    ∃ hZ : 0 < ∑' x, selectedResidueSmoothWeight stride G V x,
    ‖(∑' z : Option K × I → ℤ, ((selectedResidueSmoothPMF stride G V hV hZ z).toReal : ℂ) *
        (φphysical (physicalAffineSite root z) *
          (D (center + affineSampleCoefficientTorus U p _hm (fun k j => (z (k, j) : ℝ))) : ℂ))) -
      (∑' z : Option K × I → ℤ, ((selectedResidueSmoothPMF stride G V hV hZ z).toReal : ℂ) *
        (φphysical (physicalAffineSite root z) *
          (((coefficientFiberAverage U μ root (fun x => D (center + x))
            (coefficientEvaluationTorus U root
              (affineSampleCoefficientTorus U p _hm (fun k j => (z (k, j) : ℝ))))) : ℝ) : ℂ)))‖ ≤
      2 * η + ε := by
  obtain ⟨A, hA, hcomparison⟩ := exists_affine_oneSite_density_comparison m
  refine ⟨A, hA, ?_⟩
  intro I K _ _ _ J _ F _ P hP hn hd U _ _ μ _ _ root
    L C hL hC hLP hCP hsite frequency hbound c B hB hBP hcoefficients p hp hm
    stride hs R S ρ ε hS hSP hρ hε hρP hεP hstride H hsize hrank hR
    G hG V hV hwidth D hD M hDbound η hη happrox center φphysical hφ
  let difference : Fin 0 → K → ℤ := fun i => Fin.elim0 i
  have hsite' (s : Finset (Fin 0)) (k : K) :
      |((affineSite root difference s (some k) : ℤ) : ℝ)| ≤ L := by
    have hs : s = ∅ := Subsingleton.elim _ _
    simpa [hs, affineSite] using hsite k
  have hcoefficients' :
      (∑ a, ‖c a * coefficientTorusCharacter U (frequency a) center‖) ≤ B := by
    rw [coefficientFourier_translate_norm]
    exact hcoefficients
  have happrox' (x) :
      ‖coefficientTorusFourierSum U frequency
        (fun a => c a * coefficientTorusCharacter U (frequency a) center) x -
        (D (center + x) : ℂ)‖ ≤ η := by
    rw [norm_sub_rev]
    exact coefficientFourier_translate_approx U D frequency c happrox center x
  have hintegrable (y) :
      Integrable (fun x => D (center + coefficientFiberMap U root y x)) μ :=
    bounded_coefficient_translate_fiber_integrable U μ D hD hDbound center root y
  obtain ⟨hZ, he⟩ := hcomparison hP hn hd U μ root difference hL hC hLP hCP hsite'
    frequency hbound (fun a => c a * coefficientTorusCharacter U (frequency a) center)
    hB hBP hcoefficients' p hp hm stride hs hS hSP hρ hε hρP hεP hstride
    H hsize hrank hR 0 (by simp) (fun _ => φphysical) (fun _ => hφ)
    G hG V hV hwidth (fun x => D (center + x)) hintegrable hη happrox'
  refine ⟨hZ, ?_⟩
  simpa only [layeredSiteWeight_physical] using he

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory VectorPolynomial
open scoped BigOperators

theorem exists_affine_oneSite_normalized_domination (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {F : Type*} [Fintype F]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card I : ℝ) ≤ P)
    (_hd : (Fintype.card (Option K × I) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (root : K → ℤ) (difference : Fin 0 → K → ℤ)
    {L C : ℝ} (_hL : 0 ≤ L) (_hC : 0 ≤ C) (_hLP : L ≤ Real.exp P) (_hCP : C ≤ Real.exp P)
    (_hsite : ∀ (s : Finset (Fin 0)) k, |((affineSite root difference s (some k) : ℤ) : ℝ)| ≤ L)
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ)
    (_hbound : ∀ a j d, d.degree ≤ j.val + 1 → ∀ t, |(frequency a j d t : ℝ)| ≤ C)
    (c : F → ℂ) {B : ℝ} (_hB : 0 ≤ B) (_hBP : B ≤ Real.exp P)
    (_hcoefficients : (∑ a, ‖c a‖) ≤ B)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ)
    (_hsize : ∀ k, Real.exp ((P + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (G : Finset (ColumnResiduePattern (Option K) I stride)) (_hG : G.Nonempty)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z)
    (_hwidth : ∀ z, ρ * H z.2 ≤ V z)
    (D : CoefficientTorus (K := K) U → ℝ)
    (_hDglobal : Integrable D μ) (_hDmass : (∫ x, D x ∂μ) = 1)
    (_hD : ∀ y, Integrable (fun x => D (coefficientFiberMap U root y x)) μ)
    {η : ℝ} (_hη : 0 ≤ η)
    (_happrox : ∀ x, ‖coefficientTorusFourierSum U frequency c x - (D x : ℂ)‖ ≤ η)
    (_hsmall : 2 * η + ε ≤ 1 / 2)
    (_hD0 : ∀ x, 0 ≤ D x) {M : ℝ}
    (_hcap : ∀ y, coefficientFiberAverage U μ root D y ≤ M)
    (φ : (I → ℝ) → ℝ) (_hφ : ∀ v, φ v ∈ Set.Icc (0 : ℝ) 1),
    ∃ hZ : 0 < ∑' x, selectedResidueSmoothWeight stride G V x,
    ∃ hDpos : 0 < selectedResidueDensityMass stride G V
      (fun z => D (affineSampleCoefficientTorus U p _hm (fun k j => (z (k, j) : ℝ)))),
    |selectedResidueDensityMass stride G V
      (fun z => D (affineSampleCoefficientTorus U p _hm (fun k j => (z (k, j) : ℝ)))) - 1| ≤ 2 * η + ε ∧
    1 / 2 ≤ selectedResidueDensityMass stride G V
      (fun z => D (affineSampleCoefficientTorus U p _hm (fun k j => (z (k, j) : ℝ)))) ∧
    (∑' z, (selectedResidueDensityPMF stride G V hV hZ
      (fun z => D (affineSampleCoefficientTorus U p _hm (fun k j => (z (k, j) : ℝ))))
      (fun _ => _hD0 _) hDpos z).toReal *
        φ (integerSiteValue (affineSite root difference ∅) (fun k j => (z (k, j) : ℝ)))) ≤
      (M * (∑' z, (selectedResidueSmoothPMF stride G V hV hZ z).toReal *
        φ (integerSiteValue (affineSite root difference ∅) (fun k j => (z (k, j) : ℝ)))) +
        (2 * η + ε)) / (1 / 2 : ℝ) := by
  obtain ⟨A₀, hA₀, hmass⟩ := exists_affine_coefficient_density_mass m
  obtain ⟨A₁, _hA₁, hdom⟩ := exists_affine_oneSite_test_domination m
  let A := max A₀ A₁
  have hA : 2 ≤ A := hA₀.trans (le_max_left _ _)
  refine ⟨A, hA, ?_⟩
  intro I K _ _ _ J _ F _ P hP hn hd U _ _ μ _ _ root difference
    L C hL hC hLP hCP hsite frequency hbound c B hB hBP hcoefficients p hp hm
    stride hs R S ρ ε hS hSP hρ hε hρP hεP hstride H hsize hrank hR
    G hG V hV hwidth D hDglobal hDmass hD η hη happrox hsmall hD0 M hcap φ hφ
  have hthreshold (a : ℕ) (ha : a ≤ A) : Real.exp ((P + a) ^ a) ≤ Real.exp ((P + A) ^ A) := by
    apply Real.exp_le_exp.mpr
    have haa : (a : ℝ) ≤ A := by exact_mod_cast ha
    have hbase : P + (a : ℝ) ≤ P + A := by linarith
    have hAreal : (2 : ℝ) ≤ A := by exact_mod_cast hA
    exact (pow_le_pow_left₀ (by positivity) hbase a).trans
      (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ P + A) ha)
  have h₀ := hthreshold A₀ (le_max_left _ _)
  have h₁ := hthreshold A₁ (le_max_right _ _)
  obtain ⟨_hZ₀, he⟩ := hmass hP hn hd U μ hC hCP frequency hbound c hB hBP hcoefficients p hp hm
    stride hs hS hSP hρ hε hρP hεP hstride H (fun k => h₀.trans (hsize k)) hrank (h₀.trans hR)
    G hG V hV hwidth D hDglobal hDmass hη (fun x => by rw [norm_sub_rev]; exact happrox x)
  have hlower : 1 / 2 ≤ selectedResidueDensityMass stride G V
      (fun z => D (affineSampleCoefficientTorus U p hm (fun k j => (z (k, j) : ℝ)))) := by
    have hh := (abs_le.mp he).1
    linarith
  obtain ⟨hZ, hDpos, hb⟩ := hdom hP hn hd U μ root difference hL hC hLP hCP hsite frequency hbound
    c hB hBP hcoefficients p hp hm stride hs hS hSP hρ hε hρP hεP hstride
    H (fun k => h₁.trans (hsize k)) hrank (h₁.trans hR) G hG V hV hwidth D hD hη happrox
    hD0 (by norm_num : (0 : ℝ) < 1 / 2) hlower hcap φ hφ
  exact ⟨hZ, hDpos, he, hlower, hb⟩

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PhysicalBaseInjection
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators

theorem physicalAffineSite_baseArrayJoin_apply {K I : Type*} [Fintype K]
    (root : K → ℤ) (tail : K × I → ℤ) (base : I → ℤ) (i : I) :
    physicalAffineSite root (baseArrayJoin tail base) i =
      (base i : ℝ) + ∑ k, (root k : ℝ) * (tail (k,i) : ℝ) := by
  simp only [physicalAffineSite, integerSiteValue, Fintype.sum_option, Finset.sum_apply,
    baseArrayJoin, zsmul_eq_mul, Pi.mul_apply, Pi.intCast_apply, Int.cast_one, one_mul]

theorem physicalAffineSite_base_injective {K I : Type*} [Fintype K]
    (root : K → ℤ) (tail : K × I → ℤ) :
    Function.Injective (fun base => physicalAffineSite root (baseArrayJoin tail base)) := by
  intro b c he
  funext i
  have h := congrFun he i
  simp only [physicalAffineSite_baseArrayJoin_apply] at h
  exact_mod_cast add_right_cancel h

theorem residueLatticeArray_baseArrayJoin {K I : Type*}
    (residue : Option K × I → ℤ) (modulus : I → ℕ) (tail : K × I → ℤ) (base : I → ℤ) :
    residueLatticeArray residue modulus (baseArrayJoin tail base) =
      baseArrayJoin (fun k => residue (some k.1,k.2) + (modulus k.2 : ℤ)*tail k)
        (fun i => residue (none,i) + (modulus i : ℤ)*base i) := by
  funext z
  rcases z with ⟨k,i⟩
  cases k <;> rfl

theorem physicalAffineSite_residue_base_injective {K I : Type*} [Fintype K]
    (root : K → ℤ) (residue : Option K × I → ℤ)
    (modulus : I → ℕ) (hmodulus : ∀ i, 0 < modulus i) (tail : K × I → ℤ) :
    Function.Injective (fun base =>
      physicalAffineSite root (residueLatticeArray residue modulus (baseArrayJoin tail base))) := by
  intro b c he
  funext i
  have h := congrFun he i
  simp only [residueLatticeArray_baseArrayJoin, physicalAffineSite_baseArrayJoin_apply] at h
  have hb : residue (none,i) + (modulus i : ℤ)*b i =
      residue (none,i) + (modulus i : ℤ)*c i := by exact_mod_cast add_right_cancel h
  exact mul_left_cancel₀ (by exact_mod_cast (hmodulus i).ne' : (modulus i : ℤ) ≠ 0)
    (add_left_cancel hb)

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.IntegerBoxObservedMean
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators

def integerPhysicalSite {K I : Type*} [Fintype K] (root : K → ℤ)
    (z : Option K × I → ℤ) : I → ℤ :=
  fun i => z (none,i) + ∑ k, root k * z (some k,i)

theorem integerPhysicalSite_cast_apply {K I : Type*} [Fintype K]
    (root : K → ℤ) (z : Option K × I → ℤ) (i : I) :
    (integerPhysicalSite root z i : ℝ) = physicalAffineSite root z i := by
  have h := physicalAffineSite_baseArrayJoin_apply root
    (fun k => z (some k.1,k.2)) (fun i => z (none,i)) i
  rw [baseArrayJoin_eta] at h
  simpa only [integerPhysicalSite, Int.cast_add, Int.cast_sum, Int.cast_mul] using h.symm

def integerBoxCenter {I : Type*} (N : I → ℕ) : I → ℤ := fun i => (N i / 2 : ℕ)

def centeredIntegerPhysicalSite {K I : Type*} [Fintype K] (root : K → ℤ) (N : I → ℕ)
    (z : Option K × I → ℤ) : I → ℤ := integerBoxCenter N + integerPhysicalSite root z

theorem centeredIntegerPhysicalSite_cast {K I : Type*} [Fintype K]
    (root : K → ℤ) (N : I → ℕ) (z : Option K × I → ℤ) :
    (fun i => (centeredIntegerPhysicalSite root N z i : ℝ)) =
      (fun i => (integerBoxCenter N i : ℝ)) + physicalAffineSite root z := by
  funext i
  simp only [centeredIntegerPhysicalSite, Pi.add_apply, Int.cast_add, integerPhysicalSite_cast_apply]

noncomputable def physicalSiteWidth {K I : Type*} [Fintype K]
    (root : K → ℤ) (W : Option K × I → ℝ) (i : I) : ℝ :=
  W (none,i) + ∑ k, |(root k : ℝ)| * W (some k,i)

theorem integerPhysicalSite_abs_bound {K I : Type*} [Fintype K]
    (root : K → ℤ) (W : Option K × I → ℝ) (z : Option K × I → ℤ)
    (hz : ∀ a, |(z a : ℝ)| ≤ W a) (i : I) :
    |(integerPhysicalSite root z i : ℝ)| ≤ physicalSiteWidth root W i := by
  simp only [integerPhysicalSite, Int.cast_add, Int.cast_sum, Int.cast_mul, physicalSiteWidth]
  calc
    _ ≤ |(z (none,i) : ℝ)| + |∑ k, (root k : ℝ) * (z (some k,i) : ℝ)| := abs_add_le _ _
    _ ≤ |(z (none,i) : ℝ)| + ∑ k, |(root k : ℝ) * (z (some k,i) : ℝ)| :=
      add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _
    _ ≤ _ := add_le_add (hz _) (Finset.sum_le_sum (fun k _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hz _) (abs_nonneg _)))

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3

def integerBaseTranslation {K I : Type*} (b : I → ℤ) : Option K × I → ℤ :=
  baseArrayJoin 0 b

namespace BooleanCubeKernel

open scoped BigOperators

theorem integerPhysicalSite_add {K I : Type*} [Fintype K]
    (root : K → ℤ) (z w : Option K × I → ℤ) :
    integerPhysicalSite root (z + w) = integerPhysicalSite root z + integerPhysicalSite root w := by
  funext i
  simp only [integerPhysicalSite, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

theorem integerPhysicalSite_baseTranslation {K I : Type*} [Fintype K]
    (root : K → ℤ) (b : I → ℤ) :
    integerPhysicalSite root (integerBaseTranslation b) = b := by
  funext i
  simp [integerPhysicalSite, integerBaseTranslation, baseArrayJoin]

theorem integerPhysicalSite_baseTranslation_add {K I : Type*} [Fintype K]
    (root : K → ℤ) (b : I → ℤ) (z : Option K × I → ℤ) :
    integerPhysicalSite root (integerBaseTranslation b + z) = b + integerPhysicalSite root z := by
  rw [integerPhysicalSite_add, integerPhysicalSite_baseTranslation]

theorem physicalAffineSite_baseTranslation_add {K I : Type*} [Fintype K]
    (root : K → ℤ) (b : I → ℤ) (z : Option K × I → ℤ) :
    physicalAffineSite root (integerBaseTranslation b + z) =
      (fun i => (b i : ℝ)) + physicalAffineSite root z := by
  funext i
  simp only [← integerPhysicalSite_cast_apply, integerPhysicalSite_baseTranslation_add,
    Pi.add_apply, Int.cast_add]

end BooleanCubeKernel
end Erdos3

end

section

namespace Erdos3

variable {I : Type*} [Fintype I] [DecidableEq I]
variable (N : I → ℕ) (hN : (integerBox N).Nonempty)

noncomputable def integerBoxObservation : (I → ℝ) → integerBox N :=
  finiteObservation (integerBox N) hN (fun x i => (x i : ℝ))

theorem integerBoxObservation_cast (x : integerBox N) :
    integerBoxObservation N hN (fun i => (x.val i : ℝ)) = x := by
  apply finiteObservation_apply
  intro a b h
  funext i
  have hi := congrFun h i
  change (a i : ℝ) = (b i : ℝ) at hi
  exact_mod_cast hi

theorem integerBoxObservation_reference :
    (FiniteProbabilityWeights.uniformFinset (integerBox N) hN).fiberLaw
      (fun x => integerBoxObservation N hN (fun i => (x.val i : ℝ))) =
        FiniteProbabilityWeights.uniformFinset (integerBox N) hN := by
  have he : (fun x : integerBox N => integerBoxObservation N hN (fun i => (x.val i : ℝ))) = id :=
    funext (integerBoxObservation_cast N hN)
  rw [he, FiniteProbabilityWeights.fiberLaw_id]

namespace BooleanCubeKernel

theorem integerBoxObservation_physical {K : Type*} [Fintype K]
    (root : K → ℤ) (z : Option K × I → ℤ)
    (hz : integerPhysicalSite root z ∈ integerBox N) :
    (integerBoxObservation N hN (physicalAffineSite root z)).val = integerPhysicalSite root z := by
  have he := congrArg Subtype.val (integerBoxObservation_cast N hN ⟨integerPhysicalSite root z,hz⟩)
  simpa only [integerPhysicalSite_cast_apply] using he

end BooleanCubeKernel
end Erdos3

end

section

namespace Erdos3.ResidueBoxSlice

open BooleanCubeKernel
open scoped BigOperators Classical

variable {K : Type*} {P : K → ℕ} {q r : ℕ}

def composeSlice (S : ResidueBoxSlice P q) (T : ResidueBoxSlice S.length r) :
    ResidueBoxSlice P (q * r) where
  start k := S.start k + q * T.start k
  length := T.length
  inside k j hj := by
    have h := S.inside k _ (T.inside k j hj)
    convert h using 1; ring

theorem composeSlice_point (S : ResidueBoxSlice P q) (T : ResidueBoxSlice S.length r)
    (u : ∀ k, Fin (T.length k)) : (S.composeSlice T).point u = S.point (T.point u) := by
  funext k
  apply Fin.ext
  change S.start k + q * T.start k + (q * r) * (u k).val =
    S.start k + q * (T.start k + r * (u k).val)
  ring

def parameterCell (Q : ∀ k, FiniteProgressionPartition (P k))
    (hstep : ∀ k c, (Q k).step c = r) (c : ∀ k, (Q k).Label) : ResidueBoxSlice P r where
  start k := (Q k).start (c k)
  length k := (Q k).length (c k)
  inside k j hj := by simpa only [hstep] using (Q k).point_lt (c k) hj

theorem parameterCell_point [Fintype K] [DecidableEq K]
    (Q : ∀ k, FiniteProgressionPartition (P k))
    (hstep : ∀ k c, (Q k).step c = r) (c : ∀ k, (Q k).Label)
    (u : ∀ k, Fin ((Q k).length (c k))) :
    (parameterCell Q hstep c).point u = BoxProgressionPartition.point Q c u := by
  funext k
  apply Fin.ext
  simp only [point, parameterCell, BoxProgressionPartition.point_val, hstep]

theorem stride_mul_length_le_twice (S : ResidueBoxSlice P q) (k : K)
    (hlen : 2 ≤ S.length k) : q * S.length k ≤ 2 * P k := by
  have hlast := S.inside k (S.length k - 1) (by omega)
  have hlen' : S.length k ≤ 2 * (S.length k - 1) := by omega
  have hmul := Nat.mul_le_mul_left q hlen'
  nlinarith

theorem composeSlice_length_lower (S : ResidueBoxSlice P q)
    (T : ResidueBoxSlice S.length r) {cost loss : ℝ}
    (hS : ∀ k, Real.exp (-cost) * (P k : ℝ) ≤ S.length k)
    (hT : ∀ k, (S.length k : ℝ) * Real.exp (-loss) ≤ T.length k) (k : K) :
    Real.exp (-(cost + loss)) * (P k : ℝ) ≤ (S.composeSlice T).length k := by
  calc
    _ = (Real.exp (-cost) * (P k : ℝ)) * Real.exp (-loss) := by
      rw [mul_right_comm, ← Real.exp_add]
      congr 2
      ring
    _ ≤ (S.length k : ℝ) * Real.exp (-loss) :=
      mul_le_mul_of_nonneg_right (hS k) (Real.exp_nonneg _)
    _ ≤ _ := hT k

theorem length_large_of_cost (S : ResidueBoxSlice P q) {cost target : ℝ}
    (hS : ∀ k, Real.exp (-cost) * (P k : ℝ) ≤ S.length k)
    (hP : ∀ k, Real.exp (cost + target) ≤ (P k : ℝ)) (k : K) :
    Real.exp target ≤ (S.length k : ℝ) := by
  calc
    _ = Real.exp (-cost) * Real.exp (cost + target) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (-cost) * (P k : ℝ) :=
      mul_le_mul_of_nonneg_left (hP k) (Real.exp_nonneg _)
    _ ≤ _ := hS k

theorem stride_le_twice_exp_cost (S : ResidueBoxSlice P q) {cost : ℝ}
    (k : K) (hlen : 2 ≤ S.length k)
    (hS : Real.exp (-cost) * (P k : ℝ) ≤ S.length k) :
    (q : ℝ) ≤ 2 * Real.exp cost := by
  have hP : (0 : ℝ) < P k := by
    have h := S.inside k 0 (by omega)
    exact_mod_cast (show 0 < P k by omega)
  have hspan : (q : ℝ) * S.length k ≤ 2 * (P k : ℝ) := by
    exact_mod_cast S.stride_mul_length_le_twice k hlen
  have hmul := (mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg q)).trans hspan
  have hq : (q : ℝ) * Real.exp (-cost) ≤ 2 := by nlinarith
  have h := mul_le_mul_of_nonneg_right hq (Real.exp_nonneg cost)
  simpa only [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] using h

variable [Fintype K] {X : Type*}

def pullbackIntegerFrame (S : ResidueBoxSlice P q) (frame : Option K × X → ℤ) :
    Option K × X → ℤ := fun i => match i.1 with
  | none => integerPhysicalSite (fun k => (S.start k : ℤ)) frame i.2
  | some k => (q : ℤ) * frame (some k, i.2)

theorem integerPhysicalSite_pullback (S : ResidueBoxSlice P q)
    (frame : Option K × X → ℤ) (u : K → ℤ) :
    integerPhysicalSite u (S.pullbackIntegerFrame frame) =
      integerPhysicalSite (fun k => (S.start k : ℤ) + (q : ℤ) * u k) frame := by
  funext x
  simp only [integerPhysicalSite, pullbackIntegerFrame, add_mul, Finset.sum_add_distrib]
  rw [add_assoc]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem pullback_normalized_slope_bound (S : ResidueBoxSlice P q)
    (hlen : ∀ k, 2 ≤ S.length k) (frame : Option K × X → ℤ)
    (N : X → ℕ) (C : K → ℝ)
    (hslope : ∀ k x, |(frame (some k, x) : ℝ) / N x| * P k ≤ C k)
    (k : K) (x : X) :
    |(S.pullbackIntegerFrame frame (some k, x) : ℝ) / N x| * S.length k ≤ 2 * C k := by
  have hspan : (q : ℝ) * S.length k ≤ 2 * (P k : ℝ) := by
    exact_mod_cast S.stride_mul_length_le_twice k (hlen k)
  calc
    _ = |(frame (some k, x) : ℝ) / N x| * ((q : ℝ) * S.length k) := by
      simp only [pullbackIntegerFrame, Int.cast_mul, Int.cast_natCast, mul_div_assoc,
        abs_mul, abs_of_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ _)]
      ring
    _ ≤ |(frame (some k, x) : ℝ) / N x| * (2 * (P k : ℝ)) :=
      mul_le_mul_of_nonneg_left hspan (abs_nonneg _)
    _ = 2 * (|(frame (some k, x) : ℝ) / N x| * P k) := by ring
    _ ≤ 2 * C k := mul_le_mul_of_nonneg_left (hslope k x) (by norm_num)

end Erdos3.ResidueBoxSlice

end

section

namespace Erdos3

open scoped BigOperators

theorem integerBoxObservation_mean {I : Type*} [Fintype I] [DecidableEq I]
    (N : I → ℕ) (hN : (integerBox N).Nonempty) (f : integerBox N → ℝ) :
    (𝔼 x ∈ integerBox N, f (integerBoxObservation N hN (fun i => (x i : ℝ)))) =
      (FiniteProbabilityWeights.uniformFinset (integerBox N) hN).mean f := by
  have h := (FiniteProbabilityWeights.uniformFinset (integerBox N) hN).fiberLaw_mean
    (fun x => integerBoxObservation N hN (fun i => (x.val i : ℝ))) f
  rw [integerBoxObservation_reference, FiniteProbabilityWeights.uniformFinset_mean
    (integerBox N) hN (fun x => f (integerBoxObservation N hN (fun i => (x i : ℝ))))] at h
  exact h.symm

theorem integerBoxObservation_complexMean {I : Type*} [Fintype I] [DecidableEq I]
    (N : I → ℕ) (hN : (integerBox N).Nonempty) (f : integerBox N → ℂ) :
    (𝔼 x ∈ integerBox N, f (integerBoxObservation N hN (fun i => (x i : ℝ)))) =
      (FiniteProbabilityWeights.uniformFinset (integerBox N) hN).complexMean f := by
  have h := (FiniteProbabilityWeights.uniformFinset (integerBox N) hN).fiberLaw_complexMean
    (fun x => integerBoxObservation N hN (fun i => (x.val i : ℝ))) f
  rw [integerBoxObservation_reference, FiniteProbabilityWeights.uniformFinset_complexMean
    (integerBox N) hN (fun x => f (integerBoxObservation N hN (fun i => (x i : ℝ))))] at h
  exact h.symm

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ResiduePhysicalCap
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators

theorem residueSmoothPMF_physical_cap {K I : Type*} [Fintype K] [Fintype I]
    (root : K → ℤ) (residue : Option K × I → ℤ)
    (modulus : I → ℕ) (hmodulus : ∀ i, 0 < modulus i)
    (W : Option K × I → ℝ) (hW : ∀ z, 0 < W z)
    (hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue modulus) (residueProfileWidth modulus W))
    (hbase : ∀ i, 8*(probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth modulus W (none,i))
    (y : I → ℝ) :
    ((residueSmoothPMF residue modulus hmodulus W hW hZ).map (physicalAffineSite root) y).toReal ≤
      ∏ i, 2*(modulus i : ℝ)/W (none,i) := by
  rw [residueSmoothPMF, PMF.map_comp, residueSmoothIndexPMF]
  have h := shiftedSmoothProductPMF_base_cap (residueProfileCenter residue modulus)
    (residueProfileWidth modulus W) (residueProfileWidth_pos modulus W hmodulus hW) hZ
    (physicalAffineSite root ∘ residueLatticeArray residue modulus)
    (physicalAffineSite_residue_base_injective root residue modulus hmodulus) hbase y
  simpa only [residueProfileWidth, div_div_eq_mul_div] using h

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CenteredReferenceCap
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators Classical

theorem image_mean_eq_sum {X Y : Type*} [Fintype X] [DecidableEq Y]
    (p : FiniteProbabilityWeights X) (F : X → Y) (T : Finset Y)
    (hF : ∀ x, F x ∈ T) (g : Y → ℝ) :
    p.mean (fun x => g (F x)) =
      ∑ y ∈ T, p.mean (fun x => if F x = y then 1 else 0) * g y := by
  simp only [mean, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp only [mul_assoc, ← Finset.mul_sum]
  congr 1
  simp [hF x, eq_comm]

theorem image_mean_le_uniform {X Y : Type*} [Fintype X] [DecidableEq Y]
    (p : FiniteProbabilityWeights X) (F : X → Y) (T : Finset Y)
    (hF : ∀ x, F x ∈ T) {B : ℝ}
    (hB : ∀ y, p.mean (fun x => if F x = y then 1 else 0) ≤ B)
    (g : Y → ℝ) (hg : ∀ y ∈ T, 0 ≤ g y) :
    p.mean (fun x => g (F x)) ≤ B * (T.card : ℝ) * (𝔼 y ∈ T, g y) := by
  rw [image_mean_eq_sum p F T hF g]
  calc
    _ ≤ ∑ y ∈ T, B * g y := Finset.sum_le_sum
      (fun y hy => mul_le_mul_of_nonneg_right (hB y) (hg y hy))
    _ = B * ∑ y ∈ T, g y := (Finset.mul_sum _ _ _).symm
    _ = _ := by rw [mul_assoc, Finset.card_mul_expect]

end Erdos3.FiniteProbabilityWeights

namespace Erdos3

theorem pmf_map_injective_toReal_cap {X Y : Type*} (p : PMF X) (f : X → Y)
    (hf : Function.Injective f) {C : ℝ} (hC : 0 ≤ C)
    (hp : ∀ x, (p x).toReal ≤ C) (y : Y) : (p.map f y).toReal ≤ C := by
  by_cases hy : y ∈ Set.range f
  · obtain ⟨x, rfl⟩ := hy
    rw [pmf_map_injective_at p f hf]
    exact hp x
  · rw [pmf_map_zero_off_range p f y hy, ENNReal.toReal_zero]
    exact hC

end Erdos3

end

section

namespace Erdos3.BooleanCubeKernel

theorem pmf_centeredPhysicalSite_cap {K I : Type*} [Fintype K]
    (p : PMF (Option K × I → ℤ)) (root : K → ℤ) (N : I → ℕ)
    {C : ℝ} (hC : 0 ≤ C) (hp : ∀ y, ((p.map (physicalAffineSite root)) y).toReal ≤ C)
    (y : I → ℤ) : ((p.map (centeredIntegerPhysicalSite root N)) y).toReal ≤ C := by
  let cast : (I → ℤ) → (I → ℝ) := fun x i => (x i : ℝ)
  let shift : (I → ℝ) → (I → ℝ) := fun x => (fun i => (integerBoxCenter N i : ℝ)) + x
  have hcast : Function.Injective cast := by
    intro x y he
    funext i
    have hi : (x i : ℝ) = (y i : ℝ) := congrFun he i
    exact_mod_cast hi
  have hshift : Function.Injective shift := by
    intro x y he
    exact add_left_cancel he
  have hlaw : (p.map (centeredIntegerPhysicalSite root N)).map cast =
      (p.map (physicalAffineSite root)).map shift := by
    rw [PMF.map_comp, PMF.map_comp]
    congr 1
    funext z
    exact centeredIntegerPhysicalSite_cast root N z
  calc
    _ = (((p.map (centeredIntegerPhysicalSite root N)).map cast) (cast y)).toReal :=
      congrArg ENNReal.toReal (pmf_map_injective_at _ cast hcast y).symm
    _ = (((p.map (physicalAffineSite root)).map shift) (cast y)).toReal := by rw [hlaw]
    _ ≤ C := pmf_map_injective_toReal_cap _ shift hshift hC hp (cast y)

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SelectedPhysicalReferenceCap
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators Classical

variable {K I : Type*} [Fintype K] [Fintype I]
variable (root : K → ℤ) (modulus : I → ℕ) (hmodulus : ∀ i, 0 < modulus i)
variable (T : Finset (ColumnResiduePattern (Option K) I modulus)) (hT : T.Nonempty)
variable (W : Option K × I → ℝ) (hW : ∀ z, 0 < W z)
variable (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z)
variable (hc : ∀ r : T, 0 < shiftedSmoothProductMass
  (residueProfileCenter (columnResidueRepresentative modulus r.val) modulus) (residueProfileWidth modulus W))
variable (hbase : ∀ i, 8*(probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth modulus W (none,i))

include hmodulus hT hc hbase in
theorem selectedResidueSmoothPMF_physical_cap (y : I → ℝ) :
    ((selectedResidueSmoothPMF modulus T W hW hZ).map (physicalAffineSite root) y).toReal ≤
      ∏ i, 2*(modulus i : ℝ)/W (none,i) := by
  obtain ⟨_, h⟩ := selectedResidueSmoothPMF_bound_of_cells (ε := ∏ i, 2*(modulus i : ℝ)/W (none,i))
    modulus hmodulus T hT W hW hc
    (fun z => if physicalAffineSite root z = y then (1 : ℂ) else 0)
    (by
      intro r
      exact (pmf_point_indicator_norm _ (physicalAffineSite root) y).trans_le
        (residueSmoothPMF_physical_cap root (columnResidueRepresentative modulus r.val)
          modulus hmodulus W hW (hc r) hbase y))
  exact (pmf_point_indicator_norm _ (physicalAffineSite root) y).symm.trans_le h

include hmodulus hT hc hbase in
theorem selectedResidueSmoothPMF_physical_finite_event (E : Finset (I → ℝ)) :
    (∑ y ∈ E, ((selectedResidueSmoothPMF modulus T W hW hZ).map (physicalAffineSite root) y).toReal) ≤
      (E.card : ℝ) * ∏ i, 2*(modulus i : ℝ)/W (none,i) := by
  calc
    _ ≤ ∑ _y ∈ E, ∏ i, 2*(modulus i : ℝ)/W (none,i) :=
      Finset.sum_le_sum (fun y _ => selectedResidueSmoothPMF_physical_cap
        root modulus hmodulus T hT W hW hZ hc hbase y)
    _ = _ := by simp

end Erdos3.BooleanCubeKernel

namespace Erdos3

open scoped BigOperators

theorem spatialBaseCap_volume_bound {I : Type*} [Fintype I]
    (modulus : I → ℕ) (W H : I → ℝ) (hW : ∀ i, 0 < W i) (hH : ∀ i, 0 ≤ H i)
    {S ρ : ℝ} (hρ : 0 < ρ) (hS : 0 ≤ S) (hmodulus : ∀ i, (modulus i : ℝ) ≤ S)
    (hwidth : ∀ i, ρ*H i ≤ W i) :
    (∏ i, H i) * (∏ i, 2*(modulus i : ℝ)/W i) ≤ (2*S/ρ)^Fintype.card I := by
  have hi (i : I) : H i * (2*(modulus i : ℝ)/W i) ≤ 2*S/ρ := by
    have hr : H i / W i ≤ 1/ρ :=
      (div_le_div_iff₀ (hW i) hρ).mpr (by simpa only [one_mul, mul_one, mul_comm] using hwidth i)
    calc
      _ = 2*(modulus i : ℝ)*(H i/W i) := by ring
      _ ≤ 2*S*(1/ρ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hmodulus i) (by norm_num)) hr
          (div_nonneg (hH i) (hW i).le) (mul_nonneg (by norm_num) hS)
      _ = _ := by ring
  rw [← Finset.prod_mul_distrib]
  calc
    _ ≤ ∏ _i : I, 2*S/ρ := Finset.prod_le_prod₀
      (fun i _ => mul_nonneg (hH i)
        (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (hW i).le)) (fun i _ => hi i)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.EarlyFiberCapBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

def earlyFiberCapLog (P : ℝ) : ℝ := 3 * P ^ 3 + 17 * P ^ 2

theorem earlyFiberCapLog_nonneg {P : ℝ} (hP : 0 ≤ P) : 0 ≤ earlyFiberCapLog P := by
  unfold earlyFiberCapLog
  positivity

theorem earlyConstantDensityCap_exp_bound (a n : ℕ) {R V P : ℝ}
    (hP : 0 ≤ P) (hR : 0 < R)
    (ha : (a : ℝ) ≤ P) (hn : (n : ℝ) ≤ P)
    (hA : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (hRP : R⁻¹ ≤ Real.exp P) (hVP : V ≤ Real.exp P) :
    earlyConstantDensityCap a n R V ≤ Real.exp (3 * P ^ 2 + 17 * P) := by
  have h4 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have h8 : (8 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
  have hw : (R / 4)⁻¹ ≤ Real.exp (P + 4) := by
    calc
      _ = 4 * R⁻¹ := by rw [inv_div, div_eq_mul_inv]
      _ ≤ Real.exp 4 * Real.exp P := by gcongr
      _ = _ := by rw [← Real.exp_add, add_comm]
  have hz : 8 * (probabilityProfileLipschitz : ℝ) / (R / 4) ≤ Real.exp (2 * P + 12) := by
    rw [div_eq_mul_inv]
    calc
      _ ≤ Real.exp 8 * Real.exp P * Real.exp (P+4) := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hwp := pow_le_exp_mul_of_le_exp (by positivity) hw (by positivity) a ha
  have hzp := pow_le_exp_mul_of_le_exp (by positivity) hz (by positivity) n hn
  unfold earlyConstantDensityCap
  calc
    _ ≤ Real.exp P * Real.exp (P * (P+4)) * Real.exp (P * (2*P+12)) := by gcongr
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

theorem earlyFiberCap_exp_bound {m : ℕ} (a n : Fin m → ℕ) (R V : Fin m → ℝ) {P : ℝ}
    (hP : 0 ≤ P) (hm : (m : ℝ) ≤ P) (hR : ∀ j, 0 < R j) (hV : ∀ j, 0 ≤ V j)
    (ha : ∀ j, (a j : ℝ) ≤ P) (hn : ∀ j, (n j : ℝ) ≤ P)
    (hA : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hVP : ∀ j, V j ≤ Real.exp P) :
    (∏ j, earlyConstantDensityCap (a j) (n j) (R j) (V j)) ≤ Real.exp (earlyFiberCapLog P) := by
  calc
    _ ≤ ∏ _j : Fin m, Real.exp (3*P^2+17*P) :=
      Finset.prod_le_prod₀ (fun j _ => earlyConstantDensityCap_nonneg _ _ (hR j) (hV j))
        (fun j _ => earlyConstantDensityCap_exp_bound _ _ hP (hR j)
          (ha j) (hn j) hA (hRP j) (hVP j))
    _ = (Real.exp (3*P^2+17*P))^m := by simp
    _ ≤ Real.exp (P*(3*P^2+17*P)) :=
      pow_le_exp_mul_of_le_exp (Real.exp_nonneg _) le_rfl (by positivity) m hm
    _ = _ := by congr 1; unfold earlyFiberCapLog; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.UnconditionedSpatialWidthBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem rectangularWeightIndices_zero_bound {I : Type*} [Fintype I]
    (W : I → ℝ) {z : I → ℤ} (hz : z ∈ rectangularWeightIndices 0 W 1) (i : I) :
    |(z i : ℝ)| ≤ W i := by
  classical
  have hi := Fintype.mem_piFinset.mp hz i
  change z i ∈ sampledWeightIndices 0 (W i) 1 at hi
  simp only [sampledWeightIndices, mul_one, zero_sub, zero_add, Finset.mem_Icc] at hi
  exact abs_le.mpr ⟨Int.ceil_le.mp hi.1, Int.le_floor.mp hi.2⟩

theorem integer_center_quarter_mem (N : ℕ) (hN : 4 ≤ N) (x : ℤ) (hx : 4*|x| ≤ (N : ℤ)) :
    0 ≤ (N / 2 : ℕ) + x ∧ (N / 2 : ℕ) + x < (N : ℤ) := by
  have hleft : -(N : ℤ) ≤ 4*x := by linarith [neg_abs_le x]
  have hright : 4*x ≤ (N : ℤ) := by linarith [le_abs_self x]
  omega

namespace BooleanCubeKernel

theorem centeredIntegerPhysicalSite_mem_box {K I : Type*} [Fintype K] [Fintype I] [DecidableEq I]
    (root : K → ℤ) (N : I → ℕ) (hN : ∀ i, 4 ≤ N i) (W : Option K × I → ℝ)
    (hwidth : ∀ i, 4 * physicalSiteWidth root W i ≤ (N i : ℝ))
    {z : Option K × I → ℤ} (hz : z ∈ rectangularWeightIndices 0 W 1) :
    centeredIntegerPhysicalSite root N z ∈ integerBox N := by
  apply (mem_integerBox N _).mpr
  intro i
  have hb := integerPhysicalSite_abs_bound root W z (rectangularWeightIndices_zero_bound W hz) i
  have hr : 4 * |(integerPhysicalSite root z i : ℝ)| ≤ (N i : ℝ) := by linarith [hwidth i]
  have hi : 4 * |integerPhysicalSite root z i| ≤ (N i : ℤ) := by exact_mod_cast hr
  exact integer_center_quarter_mem (N i) (hN i) (integerPhysicalSite root z i) hi

end BooleanCubeKernel
end Erdos3

end

section

namespace Erdos3

theorem mem_rectangularWeightIndices_zero_iff {I : Type*} [Fintype I]
    (W : I → ℝ) (z : I → ℤ) :
    z ∈ rectangularWeightIndices 0 W 1 ↔ ∀ i, |(z i : ℝ)| ≤ W i := by
  classical
  constructor
  · exact fun hz => rectangularWeightIndices_zero_bound W hz
  · intro hz
    apply Fintype.mem_piFinset.mpr
    intro i
    change z i ∈ sampledWeightIndices 0 (W i) 1
    simp only [sampledWeightIndices, mul_one, zero_sub, zero_add, Finset.mem_Icc]
    exact ⟨Int.ceil_le.mpr (abs_le.mp (hz i)).1, Int.le_floor.mpr (abs_le.mp (hz i)).2⟩

theorem rectangularWeightIndices_zero_mono {I : Type*} [Fintype I]
    {V W : I → ℝ} (hVW : ∀ i, V i ≤ W i) :
    rectangularWeightIndices 0 V 1 ⊆ rectangularWeightIndices 0 W 1 := by
  intro z hz
  apply (mem_rectangularWeightIndices_zero_iff W z).mpr
  exact fun i => (rectangularWeightIndices_zero_bound V hz i).trans (hVW i)

end Erdos3

end

section

namespace Erdos3.BooleanCubeKernel

theorem selectedResidueDensityPMF_centered_mem_box {K X : Type*}
    [Fintype K] [Fintype X] [DecidableEq X]
    (root : K → ℤ) (N : X → ℕ) (hN : ∀ i, 4 ≤ N i)
    (modulus : X → ℕ) (T : Finset (ColumnResiduePattern (Option K) X modulus))
    (W : Option K × X → ℝ) (hW : ∀ z, 0 < W z)
    (hfit : ∀ i, 4*physicalSiteWidth root W i ≤ (N i : ℝ))
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z)
    (D : (Option K × X → ℤ) → ℝ) (hD0 : ∀ z, 0 ≤ D z)
    (hD : 0 < selectedResidueDensityMass modulus T W D)
    (z : Option K × X → ℤ)
    (hz : 0 < (selectedResidueDensityPMF modulus T W hW hZ D hD0 hD z).toReal) :
    centeredIntegerPhysicalSite root N z ∈ integerBox N := by
  apply centeredIntegerPhysicalSite_mem_box root N hN W hfit
  by_contra h
  exact (ne_of_gt hz) (selectedResidueDensityPMF_zero_off modulus T W hW hZ D hD0 hD z h)

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators

theorem selectedResidue_trimmed_reference_compare {K I : Type*}
    [Fintype K] [Fintype I] [DecidableEq I]
    (root : K → ℤ) (N R : I → ℕ) (hR : ∀ i, 2 * R i < N i)
    (modulus : I → ℕ) (T : Finset (ColumnResiduePattern (Option K) I modulus))
    (W : Option K × I → ℝ) (hW : ∀ z, 0 < W z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z)
    (hwidth : ∀ i, physicalSiteWidth root W i ≤ (R i : ℝ))
    (f : (I → ℤ) → ℂ) (hf : ∀ x ∈ integerBox N, ‖f x‖ ≤ 1) :
    ‖(𝔼 a ∈ trimmedIntegerBox N R,
        ∑' z, ((selectedResidueSmoothPMF modulus T W hW hZ z).toReal : ℂ) *
          f (a + integerPhysicalSite root z)) - 𝔼 x ∈ integerBox N, f x‖ ≤
      2 * ∑ i, 2 * (R i : ℝ) / N i := by
  let p := selectedResidueFiniteLaw modulus T W hW hZ
  have hnoise (z : rectangularWeightIndices 0 W 1) (i : I) :
      |integerPhysicalSite root z.val i| ≤ (R i : ℤ) := by
    have h := (integerPhysicalSite_abs_bound root W z.val
      (rectangularWeightIndices_zero_bound W z.property) i).trans (hwidth i)
    exact_mod_cast h
  have h := p.translated_subset_mixture_compare (trimmedIntegerBox N R) (integerBox N)
    (trimmedIntegerBox_nonempty N R hR) (fun z a => a + integerPhysicalSite root z.val)
    (fun _ _ _ _ _ he => add_right_cancel he)
    (fun z _ ha => trimmedIntegerBox_add_mem N R (fun i => (hR i).le) ha _ (hnoise z)) f hf
  have hdef := trimmedIntegerBox_card_deficit N R
    (fun i => lt_of_le_of_lt (Nat.zero_le _) (hR i)) (fun i => (hR i).le)
  have hbound := h.trans (mul_le_mul_of_nonneg_left hdef (by norm_num : (0 : ℝ) ≤ 2))
  dsimp only [p] at hbound
  have he (a : I → ℤ) := selectedResidueFiniteLaw_complexMean modulus T W hW hZ
    (fun z => f (a + integerPhysicalSite root z))
  simpa only [he] using hbound

theorem selectedResidue_trimmed_comparison_transfer {K I : Type*}
    [Fintype K] [Fintype I] [DecidableEq I]
    (root : K → ℤ) (N R : I → ℕ) (hR : ∀ i, 2 * R i < N i)
    (modulus : I → ℕ) (T : Finset (ColumnResiduePattern (Option K) I modulus))
    (W : Option K × I → ℝ) (hW : ∀ z, 0 < W z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z)
    (hwidth : ∀ i, physicalSiteWidth root W i ≤ (R i : ℝ))
    (f : (I → ℤ) → ℂ) (hf : ∀ x ∈ integerBox N, ‖f x‖ ≤ 1)
    (L : (I → ℤ) → ℂ) {ε : ℝ}
    (hL : ∀ a ∈ trimmedIntegerBox N R,
      ‖L a - ∑' z, ((selectedResidueSmoothPMF modulus T W hW hZ z).toReal : ℂ) *
        f (a + integerPhysicalSite root z)‖ ≤ ε) :
    ‖(𝔼 a ∈ trimmedIntegerBox N R, L a) - 𝔼 x ∈ integerBox N, f x‖ ≤
      ε + 2 * ∑ i, 2 * (R i : ℝ) / N i := by
  have hlocal : ‖(𝔼 a ∈ trimmedIntegerBox N R, L a) -
      (𝔼 a ∈ trimmedIntegerBox N R,
        ∑' z, ((selectedResidueSmoothPMF modulus T W hW hZ z).toReal : ℂ) *
          f (a + integerPhysicalSite root z))‖ ≤ ε := by
    rw [← Finset.expect_sub_distrib]
    exact (RCLike.norm_expect_le (K := ℂ)).trans
      (Finset.expect_le (trimmedIntegerBox_nonempty N R hR) hL)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add hlocal (selectedResidue_trimmed_reference_compare
      root N R hR modulus T W hW hZ hwidth f hf))

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3

open scoped BigOperators

theorem shiftedSmoothProductMass_pos_of_scales {I : Type*} [Fintype I]
    (a S : I → ℝ) (hS : ∀ i, 8*(probabilityProfileLipschitz : ℝ) ≤ S i) :
    0 < shiftedSmoothProductMass a S := by
  rw [shiftedSmoothProductMass_eq_prod a S (fun i => smoothSamplingScale_pos (hS i))]
  exact Finset.prod_pos (fun i _ => shiftedSmoothSampleSum_pos (a i) (hS i))

namespace BooleanCubeKernel

theorem exists_selectedResidue_physical_cap {K I : Type*} [Fintype K] [Fintype I]
    (root : K → ℤ) (modulus : I → ℕ) (hmodulus : ∀ i, 0 < modulus i)
    (T : Finset (ColumnResiduePattern (Option K) I modulus)) (hT : T.Nonempty)
    (W : Option K × I → ℝ) (hW : ∀ z, 0 < W z)
    (hscale : ∀ z, 8*(probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth modulus W z) :
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z,
      ∀ y, ((selectedResidueSmoothPMF modulus T W hW hZ).map (physicalAffineSite root) y).toReal ≤
        ∏ i, 2*(modulus i : ℝ)/W (none,i) := by
  have hc (r : T) : 0 < shiftedSmoothProductMass
      (residueProfileCenter (columnResidueRepresentative modulus r.val) modulus) (residueProfileWidth modulus W) :=
    shiftedSmoothProductMass_pos_of_scales _ _ hscale
  have hZ := selectedResidueSmoothWeight_mass_pos modulus T hT W hW (fun r => by
    rw [← residueSmoothWeight_mass _ modulus hmodulus W hW]
    exact hc r)
  exact ⟨hZ, selectedResidueSmoothPMF_physical_cap root modulus hmodulus T hT W hW hZ hc
    (fun i => hscale (none,i))⟩

end BooleanCubeKernel

theorem spatialBaseCap_exp_bound {I : Type*} [Fintype I]
    (modulus : I → ℕ) (W H : I → ℝ) (hW : ∀ i, 0 < W i) (hH : ∀ i, 0 ≤ H i)
    {P ρ : ℝ} (hP : 0 ≤ P) (hρ : 0 < ρ) (hρP : ρ⁻¹ ≤ Real.exp P)
    (hI : (Fintype.card I : ℝ) ≤ P) (hmodulus : ∀ i, (modulus i : ℝ) ≤ Real.exp P)
    (hwidth : ∀ i, ρ*H i ≤ W i) :
    (∏ i, H i) * (∏ i, 2*(modulus i : ℝ)/W i) ≤ Real.exp (2*P^2+2*P) := by
  have h2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hc : 2*Real.exp P/ρ ≤ Real.exp (2*P+2) := by
    rw [div_eq_mul_inv]
    calc
      _ ≤ Real.exp 2 * Real.exp P * Real.exp P := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hp := pow_le_exp_mul_of_le_exp (by positivity) hc (by positivity) (Fintype.card I) hI
  exact (spatialBaseCap_volume_bound modulus W H hW hH hρ (Real.exp_nonneg P) hmodulus hwidth).trans
    (hp.trans_eq (by congr 1; ring))

end Erdos3

end

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators Classical

theorem exists_selected_reference_box_domination {K I : Type*} [Fintype K] [Fintype I] [DecidableEq I]
    (root : K → ℤ) (modulus : I → ℕ) (hmodulus : ∀ i, 0 < modulus i)
    (T : Finset (ColumnResiduePattern (Option K) I modulus)) (hT : T.Nonempty)
    (W : Option K × I → ℝ) (hW : ∀ z, 0 < W z)
    (hscale : ∀ z, 8*(probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth modulus W z)
    (N : I → ℕ) (hN : ∀ i, 4 ≤ N i)
    (hfit : ∀ i, 4*physicalSiteWidth root W i ≤ (N i : ℝ))
    {S ρ : ℝ} (hS : 0 ≤ S) (hρ : 0 < ρ) (hmodulusS : ∀ i, (modulus i : ℝ) ≤ S)
    (hbase : ∀ i, ρ*(N i : ℝ) ≤ W (none,i)) :
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z,
      ∀ φ : (I → ℝ) → ℝ, (∀ x ∈ integerBox N, 0 ≤ φ (fun i => (x i : ℝ))) →
        (∑' z, (selectedResidueSmoothPMF modulus T W hW hZ z).toReal *
          φ ((fun i => (integerBoxCenter N i : ℝ)) + physicalAffineSite root z)) ≤
        (2*S/ρ)^Fintype.card I * (𝔼 x ∈ integerBox N, φ (fun i => (x i : ℝ))) := by
  obtain ⟨hZ, hp⟩ := exists_selectedResidue_physical_cap root modulus hmodulus T hT W hW hscale
  refine ⟨hZ, ?_⟩
  intro φ hφ
  let p := selectedResidueFiniteLaw modulus T W hW hZ
  let F : rectangularWeightIndices 0 W 1 → (I → ℤ) :=
    fun z => centeredIntegerPhysicalSite root N z.val
  let B := ∏ i, 2*(modulus i : ℝ)/W (none,i)
  have hB : 0 ≤ B := Finset.prod_nonneg (fun i _ =>
    div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (hW _).le)
  have hF (z : rectangularWeightIndices 0 W 1) : F z ∈ integerBox N :=
    centeredIntegerPhysicalSite_mem_box root N hN W hfit z.property
  have hpoint (y : I → ℤ) : p.mean (fun z => if F z = y then 1 else 0) ≤ B := by
    exact (selectedResidueFiniteLaw_mean modulus T W hW hZ
      (fun z => if centeredIntegerPhysicalSite root N z = y then 1 else 0)).trans_le
      ((pmf_map_toReal_indicator (selectedResidueSmoothPMF modulus T W hW hZ)
        (centeredIntegerPhysicalSite root N) y).symm.trans_le
        (pmf_centeredPhysicalSite_cap _ root N hB hp y))
  have hf := p.image_mean_le_uniform F (integerBox N) hF hpoint
    (fun x => φ (fun i => (x i : ℝ))) hφ
  dsimp only [p, F] at hf
  rw [selectedResidueFiniteLaw_mean modulus T W hW hZ
    (fun z => φ (fun i => (centeredIntegerPhysicalSite root N z i : ℝ)))] at hf
  simp only [centeredIntegerPhysicalSite_cast] at hf
  have hcap : B*((integerBox N).card : ℝ) ≤ (2*S/ρ)^Fintype.card I := by
    calc
      _ = (∏ i, (N i : ℝ))*B := by rw [card_integerBox, Nat.cast_prod]; ring
      _ ≤ _ := spatialBaseCap_volume_bound modulus (fun i => W (none,i)) (fun i => (N i : ℝ))
        (fun i => hW _) (fun i => Nat.cast_nonneg _) hρ hS hmodulusS hbase
  exact hf.trans (mul_le_mul_of_nonneg_right hcap (Finset.expect_nonneg hφ))

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def centeredSpatialWidths {K I : Type*} (B σ : ℝ) (N : I → ℕ) : Option K × I → ℝ :=
  fun z => match z.1 with
    | none => (N z.2 : ℝ)/8
    | some _ => σ*(N z.2 : ℝ)/(8*(1+B))

theorem centeredSpatialWidths_pos {K I : Type*} {B σ : ℝ} (hB : 0 ≤ B) (hσ : 0 < σ)
    (N : I → ℕ) (hN : ∀ i, 0 < N i) (z : Option K × I) :
    0 < centeredSpatialWidths B σ N z := by
  have hn : (0 : ℝ) < N z.2 := by exact_mod_cast hN z.2
  rcases z with ⟨k,i⟩
  cases k <;> dsimp only [centeredSpatialWidths] <;> positivity

theorem centeredSpatialWidths_scale {K I : Type*} {B σ : ℝ} (hB : 0 ≤ B) (hσ1 : σ ≤ 1)
    (modulus : I → ℕ) (hmodulus : ∀ i, 0 < modulus i) (N : I → ℕ)
    (hsize : ∀ i, 64*(probabilityProfileLipschitz : ℝ)*(modulus i : ℝ)*(1+B) ≤ σ*(N i : ℝ))
    (z : Option K × I) :
    8*(probabilityProfileLipschitz : ℝ) ≤
      residueProfileWidth modulus (centeredSpatialWidths B σ N) z := by
  rcases z with ⟨k,i⟩
  have hm : (0 : ℝ) < modulus i := by exact_mod_cast hmodulus i
  change 8*(probabilityProfileLipschitz : ℝ) ≤ centeredSpatialWidths B σ N (k,i)/(modulus i : ℝ)
  apply (le_div_iff₀ hm).mpr
  cases k with
  | none =>
    change _ ≤ (N i : ℝ)/8
    apply (le_div_iff₀ (by norm_num : (0 : ℝ)<8)).mpr
    have hl : 64*(probabilityProfileLipschitz : ℝ)*(modulus i : ℝ) ≤
        64*(probabilityProfileLipschitz : ℝ)*(modulus i : ℝ)*(1+B) := by
      apply le_mul_of_one_le_right (by positivity)
      linarith
    have hn := mul_le_mul_of_nonneg_right hσ1 (Nat.cast_nonneg (α := ℝ) (N i))
    nlinarith [hsize i]
  | some k =>
    change _ ≤ σ*(N i : ℝ)/(8*(1+B))
    apply (le_div_iff₀ (by positivity : (0 : ℝ)<8*(1+B))).mpr
    nlinarith [hsize i]

namespace BooleanCubeKernel

theorem centeredSpatialWidths_fit {K I : Type*} [Fintype K] {B σ : ℝ}
    (hB : 0 ≤ B) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1) (root : K → ℤ)
    (hroot : (∑ k, |(root k : ℝ)|) ≤ B) (N : I → ℕ) (i : I) :
    4 * physicalSiteWidth root (centeredSpatialWidths B σ N) i ≤ (N i : ℝ) := by
  have hn := Nat.cast_nonneg (α := ℝ) (N i)
  have hb : 1+B ≠ 0 := ne_of_gt (by linarith)
  have hv : 0 ≤ σ*(N i : ℝ)/(8*(1+B)) := by positivity
  have ht : B*(σ*(N i : ℝ)/(8*(1+B))) ≤ (N i : ℝ)/8 := by
    calc
      _ ≤ (1+B)*(σ*(N i : ℝ)/(8*(1+B))) :=
        mul_le_mul_of_nonneg_right (by linarith) hv
      _ = σ*(N i : ℝ)/8 := by field_simp
      _ ≤ (N i : ℝ)/8 := by
        exact div_le_div_of_nonneg_right (by nlinarith) (by norm_num)
  simp only [physicalSiteWidth, centeredSpatialWidths, ← Finset.sum_mul]
  have hs := mul_le_mul_of_nonneg_right hroot hv
  nlinarith

theorem exists_centered_reference_box_domination {K I : Type*}
    [Fintype K] [Fintype I] [DecidableEq I] {B σ S : ℝ}
    (hB : 0 ≤ B) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hS : 0 ≤ S)
    (root : K → ℤ) (hroot : (∑ k, |(root k : ℝ)|) ≤ B)
    (modulus : I → ℕ) (hmodulus : ∀ i, 0 < modulus i)
    (hmodulusS : ∀ i, (modulus i : ℝ) ≤ S)
    (T : Finset (ColumnResiduePattern (Option K) I modulus)) (hT : T.Nonempty)
    (N : I → ℕ) (hN : ∀ i, 4 ≤ N i)
    (hsize : ∀ i, 64*(probabilityProfileLipschitz : ℝ)*(modulus i : ℝ)*(1+B) ≤ σ*(N i : ℝ)) :
    let W := centeredSpatialWidths (K := K) B σ N
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z,
      ∀ φ : (I → ℝ) → ℝ, (∀ x ∈ integerBox N, 0 ≤ φ (fun i => (x i : ℝ))) →
        (∑' z, (selectedResidueSmoothPMF modulus T W
          (centeredSpatialWidths_pos hB hσ N (fun i => by have := hN i; omega)) hZ z).toReal *
          φ ((fun i => (integerBoxCenter N i : ℝ)) + physicalAffineSite root z)) ≤
        (16*S)^Fintype.card I * (𝔼 x ∈ integerBox N, φ (fun i => (x i : ℝ))) := by
  have hW := centeredSpatialWidths_pos (K := K) hB hσ N (fun i => by have := hN i; omega)
  obtain ⟨hZ, he⟩ := exists_selected_reference_box_domination root modulus hmodulus T hT
    (centeredSpatialWidths B σ N) hW (centeredSpatialWidths_scale hB hσ1 modulus hmodulus N hsize)
    N hN (centeredSpatialWidths_fit hB hσ.le hσ1 root hroot N) hS (ρ := 1/8) (by norm_num)
    hmodulusS (fun i => by dsimp only [centeredSpatialWidths]; linarith)
  refine ⟨hZ, ?_⟩
  intro φ hφ
  simpa only [show 2*S/(1/8 : ℝ) = 16*S by ring] using he φ hφ

end BooleanCubeKernel
end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def spatialSamplingBudget (P : ℝ) : ℝ := 4*P+128

theorem le_spatialSamplingBudget {P : ℝ} (hP : 0 ≤ P) : P ≤ spatialSamplingBudget P := by
  unfold spatialSamplingBudget
  linarith

noncomputable def spatialWidthFraction (P τ : ℝ) : ℝ := τ/(8*(1+Real.exp (2*P)))

theorem spatialWidthFraction_pos (P : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    0 < spatialWidthFraction P τ := by
  unfold spatialWidthFraction
  positivity

theorem spatialWidthFraction_inv_le {P τ : ℝ} (hP : 0 ≤ P) (hτ : 0 < τ)
    (hτP : τ⁻¹ ≤ Real.exp P) : 1/spatialWidthFraction P τ ≤ Real.exp (spatialSamplingBudget P) := by
  have h1 : 1 ≤ Real.exp (2*P) := Real.one_le_exp_iff.mpr (by positivity)
  have h16 : (16 : ℝ) ≤ Real.exp 128 := by linarith [Real.add_one_le_exp (128 : ℝ)]
  calc
    _ = (8*(1+Real.exp (2*P)))*τ⁻¹ := by unfold spatialWidthFraction; field_simp
    _ ≤ (16*Real.exp (2*P))*Real.exp P :=
      mul_le_mul (by nlinarith) hτP (inv_nonneg.mpr hτ.le) (by positivity)
    _ = 16*Real.exp (3*P) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ Real.exp 128 * Real.exp (3*P) := mul_le_mul_of_nonneg_right h16 (by positivity)
    _ = Real.exp (128+3*P) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by unfold spatialSamplingBudget; linarith)

theorem spatialWidthFraction_mul_le_width {K X : Type*} (P : ℝ) {τ : ℝ}
    (hτ1 : τ ≤ 1) (N : X → ℕ) (z : Option K × X) :
    spatialWidthFraction P τ * (N z.2 : ℝ) ≤
      centeredSpatialWidths (Real.exp (2*P)) τ N z := by
  have hfrac : spatialWidthFraction P τ ≤ 1/8 := by
    unfold spatialWidthFraction
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 8*(1+Real.exp (2*P)))).mpr
    nlinarith [Real.exp_pos (2*P)]
  rcases z with ⟨k,i⟩
  cases k with
  | none =>
    change spatialWidthFraction P τ * (N i : ℝ) ≤ (N i : ℝ)/8
    exact (mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg _)).trans_eq (by ring)
  | some k =>
    dsimp only [spatialWidthFraction, centeredSpatialWidths]
    apply le_of_eq
    ring

theorem root_sum_le_spatial_budget {K : Type*} [Fintype K] {P : ℝ}
    (hK : (Fintype.card K : ℝ) ≤ P) (root : K → ℤ)
    (hroot : ∀ k, |(root k : ℝ)| ≤ Real.exp P) :
    (∑ k, |(root k : ℝ)|) ≤ Real.exp (2*P) := by
  have hPe : P ≤ Real.exp P := by linarith [Real.add_one_le_exp P]
  calc
    _ ≤ ∑ _k : K, Real.exp P := Finset.sum_le_sum (fun k _ => hroot k)
    _ = (Fintype.card K : ℝ)*Real.exp P := by simp
    _ ≤ P*Real.exp P := mul_le_mul_of_nonneg_right hK (by positivity)
    _ ≤ Real.exp P * Real.exp P := mul_le_mul_of_nonneg_right hPe (by positivity)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem spatial_scale_of_exp_size {P τ H q : ℝ} (hP : 0 ≤ P) (hτ : 0 < τ)
    (hτP : τ⁻¹ ≤ Real.exp P) (hq0 : 0 ≤ q) (hq : q ≤ Real.exp P)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (hH : Real.exp (5*P+128) ≤ H) :
    64*(probabilityProfileLipschitz : ℝ)*q*(1+Real.exp (2*P)) ≤ τ*H := by
  have h1 : 1+Real.exp (2*P) ≤ 2*Real.exp (2*P) := by
    have := Real.one_le_exp_iff.mpr (show 0 ≤ 2*P by positivity)
    linarith
  have h128 : (128 : ℝ) ≤ Real.exp 128 := by linarith [Real.add_one_le_exp (128 : ℝ)]
  have hexp : Real.exp P*Real.exp P*Real.exp (2*P)*Real.exp P = Real.exp (5*P) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [mul_comm τ H]
  apply (div_le_iff₀ hτ).mp
  calc
    _ = 64*(probabilityProfileLipschitz : ℝ)*q*(1+Real.exp (2*P))*τ⁻¹ := div_eq_mul_inv _ _
    _ ≤ 64*Real.exp P*Real.exp P*(2*Real.exp (2*P))*Real.exp P := by
      gcongr
    _ = 128*Real.exp (5*P) := by rw [show
        64*Real.exp P*Real.exp P*(2*Real.exp (2*P))*Real.exp P =
          128*(Real.exp P*Real.exp P*Real.exp (2*P)*Real.exp P) by ring, hexp]
    _ ≤ Real.exp 128*Real.exp (5*P) := mul_le_mul_of_nonneg_right h128 (by positivity)
    _ = Real.exp (5*P+128) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ H := hH

theorem spatial_threshold_dominates {P : ℝ} (hP : 0 ≤ P) {a A : ℕ}
    (hA : 256 ≤ A) (ha : 2*a ≤ A) :
    Real.exp ((spatialSamplingBudget P+a)^a) ≤ Real.exp ((P+A)^A) := by
  have hAr : (256 : ℝ) ≤ A := by exact_mod_cast hA
  have har : (2 : ℝ)*(a : ℝ) ≤ A := by exact_mod_cast ha
  have hbase : spatialSamplingBudget P+a ≤ (P+A)^2 := by
    unfold spatialSamplingBudget
    nlinarith [sq_nonneg (P+(A : ℝ)-2)]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ ((P+(A : ℝ))^2)^a := pow_le_pow_left₀ (by unfold spatialSamplingBudget; positivity) hbase a
    _ = (P+(A : ℝ))^(2*a) := (pow_mul _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by linarith) ha

theorem spatial_threshold_large {P : ℝ} (hP : 0 ≤ P) {A : ℕ} (hA : 256 ≤ A) :
    Real.exp (5*P+128) ≤ Real.exp ((P+A)^A) := by
  have hAr : (256 : ℝ) ≤ A := by exact_mod_cast hA
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ (P+(A : ℝ))^2 := by nlinarith [sq_nonneg (P+(A : ℝ)-3)]
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)

theorem four_le_of_spatial_threshold {P : ℝ} (hP : 0 ≤ P) {A : ℕ}
    (hA : 256 ≤ A) (N : ℕ) (hN : Real.exp ((P+A)^A) ≤ (N : ℝ)) : 4 ≤ N := by
  have he := (spatial_threshold_large hP hA).trans hN
  have hn : (4 : ℝ) ≤ N := by linarith [Real.add_one_le_exp (5*P+128)]
  exact_mod_cast hn

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def trimmedSpatialWidths {K I : Type*} (B τ : ℝ) (N : I → ℕ) : Option K × I → ℝ :=
  fun z => τ * centeredSpatialWidths B 1 N z

theorem trimmedSpatialWidths_pos {K I : Type*} {B τ : ℝ} (hB : 0 ≤ B) (hτ : 0 < τ)
    (N : I → ℕ) (hN : ∀ i, 0 < N i) (z : Option K × I) :
    0 < trimmedSpatialWidths B τ N z :=
  mul_pos hτ (centeredSpatialWidths_pos hB (by norm_num) N hN z)

theorem spatialWidthFraction_le_trimmed_width {K I : Type*} (P : ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (N : I → ℕ) (z : Option K × I) :
    spatialWidthFraction P τ * (N z.2 : ℝ) ≤ trimmedSpatialWidths (Real.exp (2*P)) τ N z := by
  have h := mul_le_mul_of_nonneg_left
    (spatialWidthFraction_mul_le_width (K := K) P (by norm_num : (1 : ℝ) ≤ 1) N z) hτ
  have he : spatialWidthFraction P τ = τ * spatialWidthFraction P 1 := by
    unfold spatialWidthFraction
    ring
  rw [he, mul_assoc]
  exact h

namespace BooleanCubeKernel

theorem trimmedSpatialWidths_fit {K I : Type*} [Fintype K] {B τ : ℝ}
    (hB : 0 ≤ B) (hτ : 0 ≤ τ) (root : K → ℤ)
    (hroot : (∑ k, |(root k : ℝ)|) ≤ B) (N : I → ℕ) (i : I) :
    physicalSiteWidth root (trimmedSpatialWidths B τ N) i ≤ τ * (N i : ℝ) / 4 := by
  have h := mul_le_mul_of_nonneg_left
    (centeredSpatialWidths_fit hB (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 1)
      root hroot N i) hτ
  have he : physicalSiteWidth root (trimmedSpatialWidths B τ N) i =
      τ * physicalSiteWidth root (centeredSpatialWidths B 1 N) i := by
    simp only [physicalSiteWidth, trimmedSpatialWidths, mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [he]
  nlinarith

end BooleanCubeKernel

noncomputable def spatialTrimMargin {I : Type*} (τ : ℝ) (N : I → ℕ) : I → ℕ :=
  fun i => ⌈τ * (N i : ℝ) / 4⌉₊

theorem spatialTrimMargin_fits {K I : Type*} [Fintype K] {B τ : ℝ}
    (hB : 0 ≤ B) (hτ : 0 ≤ τ) (root : K → ℤ)
    (hroot : (∑ k, |(root k : ℝ)|) ≤ B) (N : I → ℕ) (i : I) :
    BooleanCubeKernel.physicalSiteWidth root (trimmedSpatialWidths B τ N) i ≤
      (spatialTrimMargin τ N i : ℝ) :=
  (BooleanCubeKernel.trimmedSpatialWidths_fit hB hτ root hroot N i).trans (Nat.le_ceil _)

theorem spatialTrimMargin_bound {I : Type*} {τ : ℝ} (N : I → ℕ)
    (hsize : ∀ i, 4 ≤ τ * (N i : ℝ)) (i : I) :
    (spatialTrimMargin τ N i : ℝ) ≤ τ * (N i : ℝ) / 2 := by
  have h := Nat.ceil_lt_add_one (show 0 ≤ τ * (N i : ℝ) / 4 by linarith [hsize i])
  dsimp only [spatialTrimMargin]
  linarith [hsize i]

theorem spatialTrimMargin_proper {I : Type*} {τ : ℝ} (hτ : τ ≤ 1/2)
    (N : I → ℕ) (hN : ∀ i, 0 < N i) (hsize : ∀ i, 4 ≤ τ * (N i : ℝ)) (i : I) :
    2 * spatialTrimMargin τ N i < N i := by
  have hn : (0 : ℝ) < N i := by exact_mod_cast hN i
  have h := spatialTrimMargin_bound N hsize i
  have hi : (2 : ℝ) * (spatialTrimMargin τ N i : ℝ) < N i := by nlinarith
  exact_mod_cast hi

theorem spatialTrimMargin_error_bound {I : Type*} [Fintype I] {τ : ℝ}
    (N : I → ℕ) (hN : ∀ i, 0 < N i) (hsize : ∀ i, 4 ≤ τ * (N i : ℝ)) :
    2 * (∑ i, 2 * (spatialTrimMargin τ N i : ℝ) / N i) ≤ 2 * (Fintype.card I : ℝ) * τ := by
  have hi (i : I) : 2 * (spatialTrimMargin τ N i : ℝ) / N i ≤ τ := by
    apply (div_le_iff₀ (show (0 : ℝ) < N i by exact_mod_cast hN i)).mpr
    linarith [spatialTrimMargin_bound N hsize i]
  calc
    _ ≤ 2 * ∑ _i : I, τ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hi i)) (by norm_num)
    _ = _ := by simp [mul_assoc]

theorem spatialTrimMargin_size_of_exp_size {P τ H : ℝ} (hP : 0 ≤ P) (hτ : 0 < τ)
    (hτP : τ⁻¹ ≤ Real.exp P) (hH : Real.exp (5*P+128) ≤ H) : 4 ≤ τ*H := by
  have h4 : (4 : ℝ) ≤ Real.exp 128 := by linarith [Real.add_one_le_exp (128 : ℝ)]
  have h : 4/τ ≤ H := calc
    _ = 4*τ⁻¹ := div_eq_mul_inv _ _
    _ ≤ 4*Real.exp P := mul_le_mul_of_nonneg_left hτP (by norm_num)
    _ ≤ Real.exp 128 * Real.exp P := mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = Real.exp (128+P) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (5*P+128) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ H := hH
  simpa only [mul_comm H τ] using (div_le_iff₀ hτ).mp h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem trimmedSpatial_normalized_parameter_slope
    {K I : Type*} [Fintype K] [Fintype I]
    (P : K → ℕ) (N : I → ℕ) (hN : ∀ i, 0 < N i)
    {B τ : ℝ} (hB : 0 ≤ B) (_hτ : 0 ≤ τ)
    (z : rectangularWeightIndices 0 (trimmedSpatialWidths (K := K) B τ N) 1)
    (k : K) (i : I) :
    |(z.val (some k, i) : ℝ) / (N i : ℝ)| * (P k : ℝ) ≤
      τ * (P k : ℝ) / (8 * (1 + B)) := by
  have hn : (0 : ℝ) < N i := by exact_mod_cast hN i
  have hb : 0 < 8 * (1 + B) := by positivity
  have hz := rectangularWeightIndices_zero_bound
    (trimmedSpatialWidths (K := K) B τ N) z.property (some k, i)
  change |(z.val (some k, i) : ℝ)| ≤ τ * (1 * (N i : ℝ) / (8 * (1 + B))) at hz
  rw [one_mul] at hz
  calc
    _ = (|(z.val (some k, i) : ℝ)| / (N i : ℝ)) * (P k : ℝ) := by
      rw [abs_div, abs_of_nonneg hn.le]
    _ ≤ (τ * ((N i : ℝ) / (8 * (1 + B))) / (N i : ℝ)) * (P k : ℝ) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hz hn.le) (Nat.cast_nonneg _)
    _ = _ := by field_simp

theorem trimmedSpatial_normalized_parameter_slope_sum
    {K I : Type*} [Fintype K] [Fintype I]
    (P : K → ℕ) (N : I → ℕ) (hN : ∀ i, 0 < N i)
    {B τ : ℝ} (hB : 0 ≤ B) (hτ : 0 ≤ τ)
    (hP : (∑ k, (P k : ℝ)) ≤ B)
    (z : rectangularWeightIndices 0 (trimmedSpatialWidths (K := K) B τ N) 1)
    (i : I) :
    (∑ k, |(z.val (some k, i) : ℝ) / (N i : ℝ)| * (P k : ℝ)) ≤ τ / 8 := by
  have hb : 0 < 8 * (1 + B) := by positivity
  calc
    _ ≤ ∑ k, τ * (P k : ℝ) / (8 * (1 + B)) :=
      Finset.sum_le_sum (fun k _ => trimmedSpatial_normalized_parameter_slope P N hN hB hτ z k i)
    _ = τ * (∑ k, (P k : ℝ)) / (8 * (1 + B)) := by
      rw [← Finset.sum_div, Finset.mul_sum]
    _ ≤ τ * B / (8 * (1 + B)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hP hτ) hb.le
    _ ≤ τ / 8 := by
      apply (div_le_iff₀ hb).mpr
      nlinarith

end Erdos3

end

section

namespace Erdos3

theorem trimmedSpatialWidths_scale {K I : Type*} {B τ : ℝ} (hB : 0 ≤ B)
    (modulus : I → ℕ) (hmodulus : ∀ i, 0 < modulus i) (N : I → ℕ)
    (hsize : ∀ i, 64*(probabilityProfileLipschitz : ℝ)*(modulus i : ℝ)*(1+B) ≤ τ*(N i : ℝ))
    (z : Option K × I) :
    8*(probabilityProfileLipschitz : ℝ) ≤
      residueProfileWidth modulus (trimmedSpatialWidths B τ N) z := by
  rcases z with ⟨k,i⟩
  have hm : (0 : ℝ) < modulus i := by exact_mod_cast hmodulus i
  change 8*(probabilityProfileLipschitz : ℝ) ≤ trimmedSpatialWidths B τ N (k,i)/(modulus i : ℝ)
  apply (le_div_iff₀ hm).mpr
  cases k with
  | none =>
    change _ ≤ τ*((N i : ℝ)/8)
    have hl : 64*(probabilityProfileLipschitz : ℝ)*(modulus i : ℝ) ≤
        64*(probabilityProfileLipschitz : ℝ)*(modulus i : ℝ)*(1+B) := by
      apply le_mul_of_one_le_right (by positivity)
      linarith
    nlinarith [hsize i]
  | some k =>
    change _ ≤ τ*(1*(N i : ℝ)/(8*(1+B)))
    rw [one_mul, ← mul_div_assoc]
    apply (le_div_iff₀ (by positivity : (0 : ℝ)<8*(1+B))).mpr
    nlinarith [hsize i]

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators

noncomputable def unconditionedSpatialTrimFraction (d : ℕ) (σ : ℝ) : ℝ :=
  σ / (32 * (d + 1))

noncomputable def unconditionedSpatialWidthCutoff (B τ L : ℝ) : ℝ :=
  max (4 / τ) (8 * (1 + B) * max (8 * (probabilityProfileLipschitz : ℝ)) L / τ)

theorem unconditionedSpatialTrimFraction_bounds (d : ℕ) {σ : ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    0 < unconditionedSpatialTrimFraction d σ ∧
      unconditionedSpatialTrimFraction d σ ≤ 1/2 ∧
      2 * (d : ℝ) * unconditionedSpatialTrimFraction d σ ≤ σ / 8 := by
  have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  have hden : 0 < 32 * ((d : ℝ) + 1) := by positivity
  unfold unconditionedSpatialTrimFraction
  refine ⟨div_pos hσ hden, ?_, ?_⟩
  · apply (div_le_iff₀ hden).mpr
    nlinarith
  · rw [← mul_div_assoc]
    apply (div_le_iff₀ hden).mpr
    nlinarith

theorem unconditionedSpatialWidthCutoff_bounds {K X : Type*} [Fintype X]
    {B τ L σ : ℝ} (hB : 0 ≤ B) (hτ : 0 < τ) (hτhalf : τ ≤ 1/2)
    (hbudget : 2 * (Fintype.card X : ℝ) * τ ≤ σ / 8)
    (N : X → ℕ) (hN : ∀ i, unconditionedSpatialWidthCutoff B τ L ≤ (N i : ℝ)) :
    (∀ i, 0 < N i) ∧
    (∀ i, 4 ≤ τ * (N i : ℝ)) ∧
    (∀ z : Option K × X, 0 < trimmedSpatialWidths B τ N z) ∧
    (∀ z : Option K × X, 8 * (probabilityProfileLipschitz : ℝ) ≤
      residueProfileWidth (fun _ : X => 1) (trimmedSpatialWidths B τ N) z) ∧
    (∀ z : Option K × X, L ≤ trimmedSpatialWidths B τ N z) ∧
    (∀ i, 2 * spatialTrimMargin τ N i < N i) ∧
    2 * (∑ i, 2 * (spatialTrimMargin τ N i : ℝ) / N i) ≤ σ / 8 := by
  have hsize (i : X) : 4 ≤ τ * (N i : ℝ) := by
    have hh := (le_max_left _ _).trans (hN i)
    have hh' := (div_le_iff₀ hτ).mp hh
    linarith
  have hpos (i : X) : 0 < N i := by
    have hh : 0 < (N i : ℝ) := by nlinarith [hsize i]
    exact_mod_cast hh
  let M : ℝ := max (8 * (probabilityProfileLipschitz : ℝ)) L
  have hM : 0 ≤ M := (by positivity : (0 : ℝ) ≤ 8 * (probabilityProfileLipschitz : ℝ)).trans
    (le_max_left _ _)
  have hwide (i : X) : 8 * (1 + B) * M ≤ τ * (N i : ℝ) := by
    have hh := (le_max_right _ _).trans (hN i)
    have hh' := (div_le_iff₀ hτ).mp hh
    linarith
  have hwidth (z : Option K × X) : M ≤ trimmedSpatialWidths B τ N z := by
    rcases z with ⟨k, i⟩
    cases k with
    | none =>
      change M ≤ τ * ((N i : ℝ) / 8)
      have hh : 8 * M ≤ 8 * (1 + B) * M := by nlinarith
      nlinarith [hwide i]
    | some k =>
      change M ≤ τ * (1 * (N i : ℝ) / (8 * (1 + B)))
      rw [one_mul, ← mul_div_assoc]
      apply (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (1 + B))).mpr
      nlinarith [hwide i]
  refine ⟨hpos, hsize, trimmedSpatialWidths_pos hB hτ N hpos, ?_, ?_,
    spatialTrimMargin_proper hτhalf N hpos hsize,
    (spatialTrimMargin_error_bound N hpos hsize).trans hbudget⟩
  · intro z
    change 8 * (probabilityProfileLipschitz : ℝ) ≤ trimmedSpatialWidths B τ N z / (1 : ℕ)
    simpa only [Nat.cast_one, div_one] using (le_max_left _ _).trans (hwidth z)
  · intro z
    exact (le_max_right _ _).trans (hwidth z)

theorem unconditionedSpatialWidthBudget {K X : Type*} [Fintype X]
    {B L σ : ℝ} (hB : 0 ≤ B) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (N : X → ℕ)
    (hN : ∀ i, unconditionedSpatialWidthCutoff B
      (unconditionedSpatialTrimFraction (Fintype.card X) σ) L ≤ (N i : ℝ)) :
    let τ := unconditionedSpatialTrimFraction (Fintype.card X) σ
    (∀ i, 0 < N i) ∧
    (∀ i, 4 ≤ τ * (N i : ℝ)) ∧
    (∀ z : Option K × X, 0 < trimmedSpatialWidths B τ N z) ∧
    (∀ z : Option K × X, 8 * (probabilityProfileLipschitz : ℝ) ≤
      residueProfileWidth (fun _ : X => 1) (trimmedSpatialWidths B τ N) z) ∧
    (∀ z : Option K × X, L ≤ trimmedSpatialWidths B τ N z) ∧
    (∀ i, 2 * spatialTrimMargin τ N i < N i) ∧
    2 * (∑ i, 2 * (spatialTrimMargin τ N i : ℝ) / N i) ≤ σ / 8 := by
  obtain ⟨hτ, hτhalf, hbudget⟩ := unconditionedSpatialTrimFraction_bounds (Fintype.card X) hσ hσ1
  exact unconditionedSpatialWidthCutoff_bounds hB hτ hτhalf hbudget N hN

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialOneSiteComparison
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory VectorPolynomial
open scoped BigOperators

theorem exists_polynomial_oneSite_comparison (m e : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] {F : Type*} [Fintype F]
    {P : ℝ} (_hP : 0 ≤ P) (_hI : (Fintype.card I : ℝ) ≤ P) (_hK : (Fintype.card K : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (root : K → ℤ) (_hroot : ∀ k, |(root k : ℝ)| ≤ Real.exp P)
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ)
    (_hfreq : ∀ a j d, d.degree ≤ j.val+1 → ∀ t, |(frequency a j d t : ℝ)| ≤ Real.exp ((P+e)^e))
    (c : F → ℂ) (_hcoeff : (∑ a, ‖c a‖) ≤ Real.exp ((P+e)^e))
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val+1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P)
    (_hρ : 0 < ρ) (_hε : 0 < ε) (_hρP : 1/ρ ≤ Real.exp P) (_hεP : 1/ε ≤ Real.exp P)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ) (_hsize : ∀ k, Real.exp ((P+A)^A) ≤ H k)
    (_hrank : ∀ j, HasLayerSamplingRank (j.val+1) H R (U j) (p j))
    (_hR : Real.exp ((P+A)^A) ≤ R)
    (T : Finset (ColumnResiduePattern (Option K) I stride)) (_hT : T.Nonempty)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z) (_hwidth : ∀ z, ρ * H z.2 ≤ V z)
    (D : CoefficientTorus (K := K) U → ℝ)
    (_hD : ∀ y, Integrable (fun x => D (coefficientFiberMap U root y x)) μ)
    {η : ℝ} (_hη : 0 ≤ η)
    (_happrox : ∀ x, ‖(D x : ℂ) - coefficientTorusFourierSum U frequency c x‖ ≤ η)
    (φ : (I → ℝ) → ℂ) (_hφ : ∀ v, ‖φ v‖ ≤ 1),
    let sample := fun z : Option K × I → ℤ =>
      affineSampleCoefficientTorus U p _hm (fun k j => (z (k,j) : ℝ))
    let fiber := fun z => coefficientFiberAverage U μ root D (coefficientEvaluationTorus U root (sample z))
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride T V z,
      ‖(∑' z, ((selectedResidueSmoothPMF stride T V hV hZ z).toReal : ℂ) *
          (φ (physicalAffineSite root z) * (D (sample z) : ℂ))) -
        (∑' z, ((selectedResidueSmoothPMF stride T V hV hZ z).toReal : ℂ) *
          (φ (physicalAffineSite root z) * (fiber z : ℂ)))‖ ≤ 2*η+ε := by
  obtain ⟨A₀, _, hcomparison⟩ := exists_affine_oneSite_density_comparison m
  obtain ⟨A, hA, hthreshold⟩ := exists_polynomial_density_threshold e A₀
  refine ⟨A, hA, ?_⟩
  intro I K _ _ _ J _ F _ P hP hI hK U _ _ μ _ _ root hroot frequency hfreq c hcoeff
    p hp hm stride hs R S ρ ε hS hSP hρ hε hρP hεP hstride H hsize hrank hR
    T hT V hV hwidth D hD η hη happrox φ hφ
  let difference : Fin 0 → K → ℤ := fun i => Fin.elim0 i
  have hsite (s : Finset (Fin 0)) (k : K) :
      |((affineSite root difference s (some k) : ℤ) : ℝ)| ≤ Real.exp P := by
    have hs : s = ∅ := Subsingleton.elim _ _
    simpa only [hs, affineSite, Finset.sum_empty, add_zero] using hroot k
  have hdom := polynomialDensityBudget_dominates e hP
  have hexp := Real.exp_le_exp.mpr hdom.1
  have hFourier := Real.exp_le_exp.mpr hdom.2.1
  have hlarge := Real.exp_le_exp.mpr (hthreshold P hP)
  obtain ⟨hZ, he⟩ := hcomparison (polynomialDensityBudget_nonneg e hP) (hI.trans hdom.1)
    (coefficientSampleDomain_card_le_budget e hP hI hK) U μ root difference
    (Real.exp_nonneg _) (Real.exp_nonneg _) hexp hFourier hsite frequency hfreq c
    (Real.exp_nonneg _) hFourier hcoeff p hp hm stride hs hS (hSP.trans hexp)
    hρ hε (hρP.trans hexp) (hεP.trans hexp) hstride H (fun k => hlarge.trans (hsize k))
    hrank (hlarge.trans hR) 0 (by simp) (fun _ => φ) (fun _ => hφ) T hT V hV hwidth
    D hD hη (fun x => by rw [norm_sub_rev]; exact happrox x)
  exact ⟨hZ, by simpa only [layeredSiteWeight_physical] using he⟩

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AnchoredReferenceDomination
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem expect_subset_le_card_ratio {X : Type*} [DecidableEq X]
    (A B : Finset X) (hA : A.Nonempty) (hAB : A ⊆ B)
    (f : X → ℝ) (hf : ∀ x ∈ B, 0 ≤ f x) :
    (𝔼 x ∈ A, f x) ≤ ((B.card : ℝ) / A.card) * (𝔼 x ∈ B, f x) := by
  have hB0 : (B.card : ℝ) ≠ 0 := by exact_mod_cast (hA.mono hAB).card_ne_zero
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card]
  calc
    _ ≤ (∑ x ∈ B, f x) / (A.card : ℝ) := div_le_div_of_nonneg_right
      (Finset.sum_le_sum_of_subset_of_nonneg hAB (fun x hx _ => hf x hx)) (Nat.cast_nonneg _)
    _ = _ := by field_simp

theorem expect_injective_le_card_ratio {X Y : Type*} [DecidableEq Y]
    (A : Finset X) (B : Finset Y) (hA : A.Nonempty) (g : X → Y)
    (hg : Set.InjOn g A) (hB : ∀ x ∈ A, g x ∈ B)
    (f : Y → ℝ) (hf : ∀ y ∈ B, 0 ≤ f y) :
    (𝔼 x ∈ A, f (g x)) ≤ ((B.card : ℝ) / A.card) * (𝔼 y ∈ B, f y) := by
  have h := expect_subset_le_card_ratio (A.image g) B (hA.image g)
    (Finset.image_subset_iff.mpr hB) f hf
  simpa only [Finset.expect_image hg, Finset.card_image_of_injOn hg] using h

namespace FiniteProbabilityWeights

theorem mean_finset_expect {X Z : Type*} [Fintype Z] (p : FiniteProbabilityWeights Z)
    (A : Finset X) (f : Z → X → ℝ) :
    p.mean (fun z => 𝔼 x ∈ A, f z x) = 𝔼 x ∈ A, p.mean (fun z => f z x) := by
  unfold mean
  simp_rw [Finset.mul_expect]
  exact (Finset.expect_sum_comm _ _ _).symm

theorem translated_subset_mixture_le {X Y Z : Type*} [Fintype Z] [DecidableEq Y]
    (p : FiniteProbabilityWeights Z) (A : Finset X) (B : Finset Y) (hA : A.Nonempty)
    (g : Z → X → Y) (hg : ∀ z, Set.InjOn (g z) A)
    (hB : ∀ z x, x ∈ A → g z x ∈ B)
    (f : Y → ℝ) (hf : ∀ y ∈ B, 0 ≤ f y) :
    (𝔼 x ∈ A, p.mean (fun z => f (g z x))) ≤
      ((B.card : ℝ) / A.card) * (𝔼 y ∈ B, f y) := by
  rw [← p.mean_finset_expect]
  exact (p.mean_mono (fun z => expect_injective_le_card_ratio A B hA
    (g z) (hg z) (hB z) f hf)).trans_eq (p.mean_const _)

end FiniteProbabilityWeights
end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {α : Type*} [DecidableEq α]

theorem abs_expect_parent_sub_subset_le_Icc
    (S T : Finset α) (hT : T.Nonempty) (hTS : T ⊆ S)
    (f : α → ℝ) {a b : ℝ} (hf : ∀ x ∈ S, f x ∈ Set.Icc a b) :
    |(𝔼 x ∈ S, f x) - (𝔼 x ∈ T, f x)| ≤
      (b - a) * ((S.card - T.card : ℕ) : ℝ) / (S.card : ℝ) := by
  have hS : S.Nonempty := hT.mono hTS
  have hS0 : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_ne_zero
  have hSpos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hmeanlo : a ≤ 𝔼 x ∈ T, f x :=
    Finset.le_expect hT (fun x hx => (hf x (hTS hx)).1)
  have hmeanhi : (𝔼 x ∈ T, f x) ≤ b :=
    Finset.expect_le hT (fun x hx => (hf x (hTS hx)).2)
  have hsum : (∑ x ∈ S \ T, f x) + ∑ x ∈ T, f x = ∑ x ∈ S, f x :=
    Finset.sum_sdiff hTS
  have hc : ((S \ T).card : ℝ) + (T.card : ℝ) = S.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hTS
  have heq : (𝔼 x ∈ S, f x) - 𝔼 x ∈ T, f x =
      (∑ x ∈ S \ T, (f x - (𝔼 y ∈ T, f y))) / (S.card : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [sub_div, mul_div_assoc, Finset.expect_eq_sum_div_card S]
    have hTeq := Finset.card_mul_expect T f
    field_simp
    linear_combination -hsum - hTeq + (𝔼 y ∈ T, f y) * hc
  have hbound : |∑ x ∈ S \ T, (f x - (𝔼 y ∈ T, f y))| ≤
      (b - a) * ((S \ T).card : ℝ) := by
    calc
      _ ≤ ∑ x ∈ S \ T, |f x - (𝔼 y ∈ T, f y)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ S \ T, (b - a) := by
        apply Finset.sum_le_sum
        intro x hx
        have hfx := hf x (Finset.mem_sdiff.mp hx).1
        exact abs_le.mpr ⟨by linarith [hfx.1], by linarith [hfx.2]⟩
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
  rw [heq, abs_div, abs_of_pos hSpos]
  exact (div_le_div_of_nonneg_right hbound hSpos.le).trans_eq (by rw [Finset.card_sdiff_of_subset hTS])

theorem abs_expect_parent_sub_subset_le_unit
    (S T : Finset α) (hT : T.Nonempty) (hTS : T ⊆ S)
    (f : α → ℝ) (hf : ∀ x ∈ S, f x ∈ Set.Icc (0 : ℝ) 1) :
    |(𝔼 x ∈ S, f x) - (𝔼 x ∈ T, f x)| ≤
      ((S.card - T.card : ℕ) : ℝ) / (S.card : ℝ) := by
  simpa only [sub_zero, one_mul] using abs_expect_parent_sub_subset_le_Icc S T hT hTS f hf

theorem abs_expect_parent_sub_subset_le_abs
    (S T : Finset α) (hT : T.Nonempty) (hTS : T ⊆ S)
    (f : α → ℝ) (hf : ∀ x ∈ S, |f x| ≤ 1) :
    |(𝔼 x ∈ S, f x) - (𝔼 x ∈ T, f x)| ≤
      2 * ((S.card - T.card : ℕ) : ℝ) / (S.card : ℝ) := by
  have h := abs_expect_parent_sub_subset_le_Icc S T hT hTS f
    (a := -1) (b := 1) (fun x hx => abs_le.mp (hf x hx))
  norm_num only [sub_neg_eq_add, one_add_one_eq_two] at h
  exact h

end Erdos3

end

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators Classical

theorem mass_above_double_cap_le {X : Type*} [Fintype X]
    (p q : FiniteProbabilityWeights X) (C : ℝ) :
    q.mass (Finset.univ.filter (fun x => 2*C*p.weight x < q.weight x)) ≤
      2 * p.excessMass q C := by
  let S := Finset.univ.filter (fun x => 2*C*p.weight x < q.weight x)
  calc
    q.mass S ≤ ∑ x ∈ S, 2 * max (q.weight x - C*p.weight x) 0 := by
      apply Finset.sum_le_sum
      intro x hx
      have h := (Finset.mem_filter.mp hx).2
      have he := le_max_left (q.weight x - C*p.weight x) 0
      nlinarith
    _ = 2 * ∑ x ∈ S, max (q.weight x - C*p.weight x) 0 := by rw [Finset.mul_sum]
    _ ≤ 2 * p.excessMass q C := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun _ _ _ => le_max_right _ _)

theorem mass_above_double_cap_le_of_excess {X : Type*} [Fintype X]
    (p q : FiniteProbabilityWeights X) {C ε : ℝ} (h : p.excessMass q C ≤ ε) :
    q.mass (Finset.univ.filter (fun x => 2*C*p.weight x < q.weight x)) ≤ 2*ε :=
  (mass_above_double_cap_le p q C).trans (mul_le_mul_of_nonneg_left h (by norm_num))

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators Classical

theorem siteLaw_excess_le {Ω T X : Type*}
    [Fintype Ω] [Fintype T] [Nonempty T] [Fintype X]
    (p : FiniteProbabilityWeights Ω) (F : Ω → T → X) (r : FiniteProbabilityWeights X)
    {C ε : ℝ}
    (hdom : ∀ t (f : X → ℝ), (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) →
      p.mean (fun z => f (F z t)) ≤ C * r.mean f + ε) :
    r.excessMass (p.siteLaw F) C ≤ ε := by
  apply excessMass_le_of_mass_le
  intro S
  rw [← mean_indicator, ← mean_indicator, siteLaw_mean]
  rw [p.mean_finset_expect]
  apply Finset.expect_le Finset.univ_nonempty
  intro t _
  apply hdom t (fun x => if x ∈ S then 1 else 0)
  intro x
  split_ifs <;> constructor <;> norm_num

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators Classical

variable {I K : Type*} [Fintype I] [Fintype K]
variable (root : K → ℤ) (stride : I → ℕ)
variable (T : Finset (ColumnResiduePattern (Option K) I stride))
variable (W : Option K × I → ℝ) (hW : ∀ z, 0 < W z)
variable (hZ : 0 < ∑' z, selectedResidueSmoothWeight stride T W z)
variable (D : (Option K × I → ℤ) → ℝ) (hD0 : ∀ z, 0 ≤ D z)
variable (hD : 0 < selectedResidueDensityMass stride T W D) {C ε : ℝ}
variable (hdom : ∀ φ : (I → ℝ) → ℝ, (∀ v, φ v ∈ Set.Icc (0 : ℝ) 1) →
  (∑' z, (selectedResidueDensityPMF stride T W hW hZ D hD0 hD z).toReal * φ (physicalAffineSite root z)) ≤
    C*(∑' z, (selectedResidueSmoothPMF stride T W hW hZ z).toReal * φ (physicalAffineSite root z)) + ε)

include hdom in
theorem selectedResidue_physical_event_le (E : Set (I → ℝ)) :
    (∑' z, (selectedResidueDensityPMF stride T W hW hZ D hD0 hD z).toReal *
      (if physicalAffineSite root z ∈ E then 1 else 0)) ≤
    C*(∑' z, (selectedResidueSmoothPMF stride T W hW hZ z).toReal *
      (if physicalAffineSite root z ∈ E then 1 else 0)) + ε := by
  apply hdom (fun v => if v ∈ E then 1 else 0)
  intro v
  split_ifs <;> constructor <;> norm_num

include hdom in
theorem selectedResidue_physical_excess_le {Y : Type*} [Fintype Y] (F : (I → ℝ) → Y) :
    ((selectedResidueFiniteLaw stride T W hW hZ).fiberLaw
      (fun z => F (physicalAffineSite root z.val))).excessMass
      ((selectedResidueTiltedFiniteLaw stride T W hW hZ D hD0 hD).fiberLaw
        (fun z => F (physicalAffineSite root z.val))) C ≤ ε := by
  apply selectedResidue_fiber_excess_le stride T W hW hZ D hD0 hD
    (fun z => F (physicalAffineSite root z))
  intro S
  apply hdom (fun v => if F v ∈ S then 1 else 0)
  intro v
  split_ifs <;> constructor <;> norm_num

include hdom in
theorem selectedResidue_physical_tail_le {Y : Type*} [Fintype Y] (F : (I → ℝ) → Y) :
    let p := (selectedResidueFiniteLaw stride T W hW hZ).fiberLaw
      (fun z => F (physicalAffineSite root z.val))
    let q := (selectedResidueTiltedFiniteLaw stride T W hW hZ D hD0 hD).fiberLaw
      (fun z => F (physicalAffineSite root z.val))
    q.mass (Finset.univ.filter (fun y => 2*C*p.weight y < q.weight y)) ≤ 2*ε :=
  FiniteProbabilityWeights.mass_above_double_cap_le_of_excess _ _
    (selectedResidue_physical_excess_le root stride T W hW hZ D hD0 hD hdom F)

end Erdos3.BooleanCubeKernel

namespace Erdos3

open scoped BigOperators

theorem normalizedEarlyFiberCap_exp_bound {m : ℕ} (a n : Fin m → ℕ) (R V : Fin m → ℝ) {P : ℝ}
    (hP : 0 ≤ P) (hm : (m : ℝ) ≤ P) (hR : ∀ j, 0 < R j) (hV : ∀ j, 0 ≤ V j)
    (ha : ∀ j, (a j : ℝ) ≤ P) (hn : ∀ j, (n j : ℝ) ≤ P)
    (hA : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hVP : ∀ j, V j ≤ Real.exp P) :
    2*(∏ j, earlyConstantDensityCap (a j) (n j) (R j) (V j)) ≤
      Real.exp (earlyFiberCapLog P + 2) := by
  have h2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  calc
    _ ≤ 2 * Real.exp (earlyFiberCapLog P) := mul_le_mul_of_nonneg_left
      (earlyFiberCap_exp_bound a n R V hP hm hR hV ha hn hA hRP hVP) (by norm_num)
    _ ≤ Real.exp 2 * Real.exp (earlyFiberCapLog P) :=
      mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add, add_comm]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem trimmedIntegerBox_card_ratio_le_two {I : Type*} [Fintype I] [DecidableEq I]
    (N R : I → ℕ) (hR : ∀ i, 2 * R i < N i)
    (hloss : (∑ i, 2 * (R i : ℝ) / N i) ≤ 1/2) :
    ((integerBox N).card : ℝ) / (trimmedIntegerBox N R).card ≤ 2 := by
  have hA : (0 : ℝ) < (trimmedIntegerBox N R).card := by
    exact_mod_cast (trimmedIntegerBox_nonempty N R hR).card_pos
  have hN (i : I) : 0 < N i := lt_of_le_of_lt (Nat.zero_le _) (hR i)
  have hBnat : 0 < (integerBox N).card := by
    rw [card_integerBox]
    exact Finset.prod_pos (fun i _ => hN i)
  have hB : (0 : ℝ) < (integerBox N).card := by exact_mod_cast hBnat
  have h := (trimmedIntegerBox_card_deficit N R hN (fun i => (hR i).le)).trans hloss
  have hh : (1/2 : ℝ) ≤ ((trimmedIntegerBox N R).card : ℝ) / (integerBox N).card := by linarith
  have hm := (le_div_iff₀ hB).mp hh
  apply (div_le_iff₀ hA).mpr
  linarith

namespace BooleanCubeKernel

theorem selectedResidue_trimmed_reference_le {K I : Type*}
    [Fintype K] [Fintype I] [DecidableEq I]
    (root : K → ℤ) (N R : I → ℕ) (hR : ∀ i, 2 * R i < N i)
    (hloss : (∑ i, 2 * (R i : ℝ) / N i) ≤ 1/2)
    (modulus : I → ℕ) (T : Finset (ColumnResiduePattern (Option K) I modulus))
    (W : Option K × I → ℝ) (hW : ∀ z, 0 < W z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z)
    (hwidth : ∀ i, physicalSiteWidth root W i ≤ (R i : ℝ))
    (f : (I → ℤ) → ℝ) (hf : ∀ x ∈ integerBox N, 0 ≤ f x) :
    (𝔼 a ∈ trimmedIntegerBox N R,
      ∑' z, (selectedResidueSmoothPMF modulus T W hW hZ z).toReal *
        f (a + integerPhysicalSite root z)) ≤ 2 * (𝔼 x ∈ integerBox N, f x) := by
  let p := selectedResidueFiniteLaw modulus T W hW hZ
  have hnoise (z : rectangularWeightIndices 0 W 1) (i : I) :
      |integerPhysicalSite root z.val i| ≤ (R i : ℤ) := by
    have h := (integerPhysicalSite_abs_bound root W z.val
      (rectangularWeightIndices_zero_bound W z.property) i).trans (hwidth i)
    exact_mod_cast h
  have h := p.translated_subset_mixture_le (trimmedIntegerBox N R) (integerBox N)
    (trimmedIntegerBox_nonempty N R hR) (fun z a => a + integerPhysicalSite root z.val)
    (fun _ _ _ _ _ he => add_right_cancel he)
    (fun z _ ha => trimmedIntegerBox_add_mem N R (fun i => (hR i).le) ha _ (hnoise z)) f hf
  have hb := h.trans (mul_le_mul_of_nonneg_right (trimmedIntegerBox_card_ratio_le_two N R hR hloss)
    (Finset.expect_nonneg hf))
  dsimp only [p] at hb
  have he (a : I → ℤ) := selectedResidueFiniteLaw_mean modulus T W hW hZ
    (fun z => f (a + integerPhysicalSite root z))
  simpa only [he] using hb

theorem selectedResidue_trimmed_domination_transfer {K I : Type*}
    [Fintype K] [Fintype I] [DecidableEq I]
    (root : K → ℤ) (N R : I → ℕ) (hR : ∀ i, 2 * R i < N i)
    (hloss : (∑ i, 2 * (R i : ℝ) / N i) ≤ 1/2)
    (modulus : I → ℕ) (T : Finset (ColumnResiduePattern (Option K) I modulus))
    (W : Option K × I → ℝ) (hW : ∀ z, 0 < W z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z)
    (hwidth : ∀ i, physicalSiteWidth root W i ≤ (R i : ℝ))
    (f : (I → ℤ) → ℝ) (hf : ∀ x ∈ integerBox N, 0 ≤ f x)
    (L : (I → ℤ) → ℝ) {M ε : ℝ} (hM : 0 ≤ M)
    (hL : ∀ a ∈ trimmedIntegerBox N R,
      L a ≤ M * (∑' z, (selectedResidueSmoothPMF modulus T W hW hZ z).toReal *
        f (a + integerPhysicalSite root z)) + ε) :
    (𝔼 a ∈ trimmedIntegerBox N R, L a) ≤ 2*M*(𝔼 x ∈ integerBox N, f x) + ε := by
  have h := Finset.expect_le_expect hL
  rw [Finset.expect_add_distrib, Finset.expect_const (trimmedIntegerBox_nonempty N R hR),
    ← Finset.mul_expect] at h
  have hb := selectedResidue_trimmed_reference_le root N R hR hloss modulus T W hW hZ hwidth f hf
  exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left hb hM])

end BooleanCubeKernel
end Erdos3

end

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators

theorem selectedResidue_anchored_trimmed_reference_le {K I : Type*}
    [Fintype K] [Fintype I] [DecidableEq I]
    (root : K → ℤ) (anchor : Option K × I → ℤ)
    (N R : I → ℕ) (hR : ∀ i, 2 * R i < N i)
    (hloss : (∑ i, 2 * (R i : ℝ) / N i) ≤ 1/2)
    (modulus : I → ℕ) (T : Finset (ColumnResiduePattern (Option K) I modulus))
    (W : Option K × I → ℝ) (hW : ∀ z, 0 < W z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z)
    (hnoise : ∀ u ∈ rectangularWeightIndices 0 W 1, ∀ i,
      |integerPhysicalSite root (anchor + u) i| ≤ (R i : ℤ))
    (f : (I → ℤ) → ℝ) (hf : ∀ x ∈ integerBox N, 0 ≤ f x) :
    (𝔼 b ∈ trimmedIntegerBox N R,
      ∑' u, (selectedResidueSmoothPMF modulus T W hW hZ u).toReal *
        f (b + integerPhysicalSite root (anchor + u))) ≤
      2 * (𝔼 x ∈ integerBox N, f x) := by
  let p := selectedResidueFiniteLaw modulus T W hW hZ
  have h := p.translated_subset_mixture_le (trimmedIntegerBox N R) (integerBox N)
    (trimmedIntegerBox_nonempty N R hR)
    (fun u b => b + integerPhysicalSite root (anchor + u.val))
    (fun _ _ _ _ _ he => add_right_cancel he)
    (fun u _ hb => trimmedIntegerBox_add_mem N R (fun i => (hR i).le) hb _
      (hnoise u.val u.property)) f hf
  have hb := h.trans (mul_le_mul_of_nonneg_right
    (trimmedIntegerBox_card_ratio_le_two N R hR hloss) (Finset.expect_nonneg hf))
  dsimp only [p] at hb
  have he (b : I → ℤ) := selectedResidueFiniteLaw_mean modulus T W hW hZ
    (fun u => f (b + integerPhysicalSite root (anchor + u)))
  simpa only [he] using hb

theorem selectedResidue_anchored_trimmed_domination_transfer {K I : Type*}
    [Fintype K] [Fintype I] [DecidableEq I]
    (root : K → ℤ) (anchor : Option K × I → ℤ)
    (N R : I → ℕ) (hR : ∀ i, 2 * R i < N i)
    (hloss : (∑ i, 2 * (R i : ℝ) / N i) ≤ 1/2)
    (modulus : I → ℕ) (T : Finset (ColumnResiduePattern (Option K) I modulus))
    (W : Option K × I → ℝ) (hW : ∀ z, 0 < W z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z)
    (hnoise : ∀ u ∈ rectangularWeightIndices 0 W 1, ∀ i,
      |integerPhysicalSite root (anchor + u) i| ≤ (R i : ℤ))
    (φ : (I → ℝ) → ℝ) (hφ : ∀ v, 0 ≤ φ v)
    (L : (I → ℤ) → ℝ) {M ε : ℝ} (hM : 0 ≤ M)
    (hL : ∀ b ∈ trimmedIntegerBox N R,
      L b ≤ M * (∑' u, (selectedResidueSmoothPMF modulus T W hW hZ u).toReal *
        φ (physicalAffineSite root ((integerBaseTranslation b + anchor) + u))) + ε) :
    (𝔼 b ∈ trimmedIntegerBox N R, L b) ≤
      2*M*(𝔼 x ∈ integerBox N, φ (fun i => (x i : ℝ))) + ε := by
  let f := fun x : I → ℤ => φ (fun i => (x i : ℝ))
  have he (b : I → ℤ) (u : Option K × I → ℤ) :
      φ (physicalAffineSite root ((integerBaseTranslation b + anchor) + u)) =
        f (b + integerPhysicalSite root (anchor + u)) := by
    congr 1
    funext i
    rw [add_assoc]
    simp only [← integerPhysicalSite_cast_apply, integerPhysicalSite_baseTranslation_add,
      Pi.add_apply]
  have h := Finset.expect_le_expect hL
  simp_rw [he] at h
  rw [Finset.expect_add_distrib, Finset.expect_const (trimmedIntegerBox_nonempty N R hR),
    ← Finset.mul_expect] at h
  have hb := selectedResidue_anchored_trimmed_reference_le root anchor N R hR hloss
    modulus T W hW hZ hnoise f (fun x _ => hφ _)
  exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left hb hM])

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ExplicitSpatialSampler
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory
open scoped NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (R σ : Fin m → ℝ) (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (L₀ : ℕ)

theorem selectedCoefficientDensity_measurable
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)] :
    Measurable (selectedCoefficientDensity (G := G) B U b hb o R σ hR hσ L₀) := by
  exact canonicalCoefficientDensity_measurable U b hb o _ _ _

variable (C V : Fin m → ℝ≥0)
variable (hC : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
variable (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
  mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)

include hC hV in
theorem selectedCoefficientDensity_bounded (hσ1 : ∀ j, σ j ≤ 1)
    (Cinv : Fin m → ℝ) (hCinv : ∀ j, 0 ≤ Cinv j)
    (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cinv j * ‖x‖)
    (hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ)+1) * R j ≤ 1/4) :
    ∃ M : ℝ, ∀ x, 0 ≤ selectedCoefficientDensity (G := G) B U b hb o R σ hR hσ L₀ x ∧
      selectedCoefficientDensity (G := G) B U b hb o R σ hR hσ L₀ x ≤ M := by
  let S := selectedLayerSamplerScale (G := G) B U b R σ hR hσ L₀
  refine ⟨(allocatedAmbientFactorCap (G := G) B R σ S.value V : ℝ)^
    Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m), ?_⟩
  intro x
  have h := (allocatedCoefficientAmbientDensity_bounds B U b o S C V hC hV hR hσ).1
    (coefficientAmbientTorus U x)
  rw [allocatedCoefficientAmbientDensity_eq B U b hb o S hR hσ hσ1 Cinv hCinv hchart hsmall] at h
  exact h

include hC hV in
theorem selectedCoefficientDensity_fiber_integrable (hσ1 : ∀ j, σ j ≤ 1)
    (Cinv : Fin m → ℝ) (hCinv : ∀ j, 0 ≤ Cinv j)
    (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cinv j * ‖x‖)
    (hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ)+1) * R j ≤ 1/4)
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U)) [IsFiniteMeasure μ]
    (t : LayerSamplerVariables G I n B → ℤ) (y : CoefficientTorus (K := Empty) U) :
    Integrable (fun x => selectedCoefficientDensity B U b hb o R σ hR hσ L₀
      (coefficientFiberMap U t y x)) μ := by
  obtain ⟨M, hM⟩ := selectedCoefficientDensity_bounded (G := G) B U b hb o R σ hR hσ L₀
    C V hC hV hσ1 Cinv hCinv hchart hsmall
  have hm := selectedCoefficientDensity_measurable (G := G) B U b hb o R σ hR hσ L₀
  apply Integrable.of_bound (hm.comp (coefficientFiberMap_continuous U t y).measurable).aestronglyMeasurable M
  exact ae_of_all μ (fun x => by
    dsimp only [Function.comp_def]
    rw [Real.norm_eq_abs, abs_of_nonneg (hM _).1]
    exact (hM _).2)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.BooleanCubeKernel

open Module Submodule MeasureTheory VectorPolynomial
open scoped BigOperators NNReal

theorem exists_selected_sampler_oneSite_comparison (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {X G : Type*} [Fintype X] [DecidableEq X] [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (R σ : Fin m → ℝ) (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (_hσ1 : ∀ j, σ j ≤ 1)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cinv j * ‖x‖)
    (_hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ)+1) * R j ≤ 1/4)
    (L₀ : ℕ) {P δ : ℝ} (_hP : 0 ≤ P) (_hδ : 0 < δ) (_hδP : δ⁻¹ ≤ Real.exp P)
    (_hX : (Fintype.card X : ℝ) ≤ P) (_hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (_hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (_hn : ∀ j, (n j : ℝ) ≤ P)
    (_hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (_hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P) (_hL₀P : (L₀ : ℝ) ≤ Real.exp P)
    (_hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (_hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    (_hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (_hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (root : LayerSamplerVariables G I n B → ℤ) (_hroot : ∀ k, |(root k : ℝ)| ≤ Real.exp P)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val+1) (p j)) (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : X → ℕ) (_hs : ∀ k, 0 < stride k)
    {Rrank S ρ : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (_hρ : 0 < ρ) (_hρP : 1/ρ ≤ Real.exp P)
    (H : X → ℝ) (_hsize : ∀ k, Real.exp ((P+A)^A) ≤ H k)
    (_hrank : ∀ j, HasLayerSamplingRank (j.val+1) H Rrank (U j) (p j))
    (_hRrank : Real.exp ((P+A)^A) ≤ Rrank)
    (T : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)) (_hT : T.Nonempty)
    (W : Option (LayerSamplerVariables G I n B) × X → ℝ) (hW : ∀ z, 0 < W z)
    (_hwidth : ∀ z, ρ * H z.2 ≤ W z)
    (φ : (X → ℝ) → ℂ) (_hφ : ∀ v, ‖φ v‖ ≤ 1),
    let D := VectorPolynomial.selectedCoefficientDensity (G := G) B U b hb o R σ hR hσ L₀
    let sample := fun z : Option (LayerSamplerVariables G I n B) × X → ℤ =>
      affineSampleCoefficientTorus U p hm (fun k j => (z (k,j) : ℝ))
    let fiber := fun z => coefficientFiberAverage U μ root D (coefficientEvaluationTorus U root (sample z))
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride T W z,
      ‖(∑' z, ((selectedResidueSmoothPMF stride T W hW hZ z).toReal : ℂ) *
          (φ (physicalAffineSite root z) * (D (sample z) : ℂ))) -
        (∑' z, ((selectedResidueSmoothPMF stride T W hW hZ z).toReal : ℂ) *
          (φ (physicalAffineSite root z) * (fiber z : ℂ)))‖ ≤ 3*δ := by
  obtain ⟨A, hA, hcomparison⟩ := exists_polynomial_oneSite_comparison m (selectedFourierExponent m)
  refine ⟨A, hA, ?_⟩
  intro X G _ _ _ I _ n B _ J _ U b hb o _ _ μ _ _
    R σ hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall L₀ P δ hP hδ hδP
    hX hK hI hn hJ hAP hL₀P hCP hVP hRP hσP root hroot p hp hm stride hs Rrank S ρ
    hS hSP hstride hρ hρP H hsize hrank hRrank T hT W hW hwidth φ hφ
  obtain ⟨F, inst, frequency, c, _, hfreq, hcoeff, happrox⟩ :=
    exists_selected_coefficient_uniform_fourier (G := G) B U b hb o C V hC hV R σ hR hσ hσ1
      Cinv hCinv hchart hsmall L₀ hP hK hRP hσP hI hn hJ hAP hL₀P hCP hVP hδ hδP
  let _ := inst
  have hfiber := selectedCoefficientDensity_fiber_integrable (G := G) B U b hb o R σ hR hσ L₀
    C V hC hV hσ1 Cinv hCinv hchart hsmall μ root
  obtain ⟨hZ, he⟩ := hcomparison hP hX hK U μ root hroot frequency hfreq c hcoeff p hp hm stride hs
    hS hSP hρ hδ hρP (by simpa only [one_div] using hδP) hstride H hsize hrank hRrank
    T hT W hW hwidth (VectorPolynomial.selectedCoefficientDensity (G := G) B U b hb o R σ hR hσ L₀)
    hfiber hδ.le happrox φ hφ
  exact ⟨hZ, he.trans_eq (by ring)⟩

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory
open scoped NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (R σ : Fin m → ℝ) (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (L₀ : ℕ)

noncomputable def translatedSelectedPhysicalDensity {X : Type*}
    (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (z : Option (LayerSamplerVariables G I n B) × X → ℤ) : ℝ :=
  selectedCoefficientDensity B U b hb o R σ hR hσ L₀
    (center + affineSampleCoefficientTorus U p hm (fun k j => (z (k,j) : ℝ)))

theorem translatedSelectedPhysicalDensity_nonneg {X : Type*}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (z : Option (LayerSamplerVariables G I n B) × X → ℤ) :
    0 ≤ translatedSelectedPhysicalDensity B U b hb o R σ hR hσ L₀ center p hm z :=
  selectedCoefficientDensity_nonneg B U b hb o R σ hR hσ L₀ _

theorem translatedSelectedPhysicalDensity_measurable_center {X : Type*}
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (z : Option (LayerSamplerVariables G I n B) × X → ℤ) :
    Measurable (fun center => translatedSelectedPhysicalDensity B U b hb o R σ hR hσ L₀ center p hm z) :=
  (selectedCoefficientDensity_measurable B U b hb o R σ hR hσ L₀).comp
    (measurable_id.add measurable_const)

variable (C V : Fin m → ℝ≥0)
variable (hC : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
variable (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
  mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)

include hC hV in
theorem selectedCoefficientDensity_translate_fiber_integrable (hσ1 : ∀ j, σ j ≤ 1)
    (Cinv : Fin m → ℝ) (hCinv : ∀ j, 0 ≤ Cinv j)
    (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cinv j * ‖x‖)
    (hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ)+1) * R j ≤ 1/4)
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U)) [IsFiniteMeasure μ]
    (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U)
    (t : LayerSamplerVariables G I n B → ℤ) (y : CoefficientTorus (K := Empty) U) :
    Integrable (fun x => selectedCoefficientDensity B U b hb o R σ hR hσ L₀
      (center + coefficientFiberMap U t y x)) μ := by
  obtain ⟨M, hM⟩ := selectedCoefficientDensity_bounded (G := G) B U b hb o R σ hR hσ L₀
    C V hC hV hσ1 Cinv hCinv hchart hsmall
  apply bounded_coefficient_translate_fiber_integrable U μ _
    (selectedCoefficientDensity_measurable B U b hb o R σ hR hσ L₀) (M := M)
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (hM x).1]
  exact (hM x).2

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.BooleanCubeKernel

open Module Submodule MeasureTheory VectorPolynomial
open scoped BigOperators NNReal

theorem exists_selected_sampler_oneSite_domination (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {X G : Type*} [Fintype X] [DecidableEq X] [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (R σ : Fin m → ℝ) (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (_hσ1 : ∀ j, σ j ≤ 1)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cinv j * ‖x‖)
    (_hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ)+1) * R j ≤ 1/4)
    (L₀ : ℕ) {P δ : ℝ} (_hP : 0 ≤ P) (_hδ : 0 < δ) (_hδsmall : δ ≤ 1/6)
    (_hδP : δ⁻¹ ≤ Real.exp P) (_hX : (Fintype.card X : ℝ) ≤ P)
    (_hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (_hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (_hn : ∀ j, (n j : ℝ) ≤ P)
    (_hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (_hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P) (_hL₀P : (L₀ : ℝ) ≤ Real.exp P)
    (_hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (_hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    (_hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (_hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (root : LayerSamplerVariables G I n B → ℤ) (_hroot : ∀ k, |(root k : ℝ)| ≤ Real.exp P)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val+1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : X → ℕ) (_hs : ∀ k, 0 < stride k)
    {Rrank S ρ : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (_hρ : 0 < ρ) (_hρP : 1/ρ ≤ Real.exp P)
    (H : X → ℝ) (_hsize : ∀ k, Real.exp ((P+A)^A) ≤ H k)
    (_hrank : ∀ j, HasLayerSamplingRank (j.val+1) H Rrank (U j) (p j))
    (_hRrank : Real.exp ((P+A)^A) ≤ Rrank)
    (T : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)) (_hT : T.Nonempty)
    (W : Option (LayerSamplerVariables G I n B) × X → ℝ) (hW : ∀ z, 0 < W z)
    (_hwidth : ∀ z, ρ * H z.2 ≤ W z),
    let D := selectedPhysicalDensity (G := G) B U b hb o R σ hR hσ L₀ p hm
    let Z := selectedResidueDensityMass stride T W D
    let M := ∏ j, earlyConstantDensityCap (Fintype.card (I j)) (n j) (R j) (V j)
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride T W z,
    ∃ hDpos : 0 < Z,
      |Z-1| ≤ 3*δ ∧ 1/2 ≤ Z ∧ Z ≤ 3/2 ∧
      (∀ φ : (X → ℝ) → ℝ, (∀ v, φ v ∈ Set.Icc (0 : ℝ) 1) →
        (∑' z, (selectedResidueDensityPMF stride T W hW hZ D
          (selectedPhysicalDensity_nonneg (G := G) B U b hb o R σ hR hσ L₀ p hm) hDpos z).toReal *
            φ (physicalAffineSite root z)) ≤
          2*M*(∑' z, (selectedResidueSmoothPMF stride T W hW hZ z).toReal *
            φ (physicalAffineSite root z)) + 6*δ) ∧
      ∀ {Y : Type*} [Fintype Y] (F : (X → ℝ) → Y),
        let base := (selectedResidueFiniteLaw stride T W hW hZ).fiberLaw
          (fun z => F (physicalAffineSite root z.val))
        let tilted := (selectedResidueTiltedFiniteLaw stride T W hW hZ D
          (selectedPhysicalDensity_nonneg (G := G) B U b hb o R σ hR hσ L₀ p hm) hDpos).fiberLaw
            (fun z => F (physicalAffineSite root z.val))
        base.excessMass tilted (2*M) ≤ 6*δ ∧
          tilted.mass (Finset.univ.filter (fun y => 2*(2*M)*base.weight y < tilted.weight y)) ≤ 12*δ := by
  obtain ⟨A₀, hA₀, hnorm⟩ := exists_selected_sampler_normalization m
  obtain ⟨A₁, _, hcomparison⟩ := exists_selected_sampler_oneSite_comparison m
  let A := max A₀ A₁
  have hA : 2 ≤ A := hA₀.trans (le_max_left _ _)
  refine ⟨A, hA, ?_⟩
  intro X G _ _ _ I _ n B _ J _ U b hb o _ _ _ _ μ _ _ ν _ _
    R σ hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall L₀ P δ hP hδ hδsmall hδP
    hX hK hI hn hJ hAP hL₀P hCP hVP hRP hσP root hroot p hp hm stride hs Rrank S ρ
    hS hSP hstride hρ hρP H hsize hrank hRrank T hT W hW hwidth
  have hthreshold (a : ℕ) (ha : a ≤ A) : Real.exp ((P+a)^a) ≤ Real.exp ((P+A)^A) := by
    apply Real.exp_le_exp.mpr
    have haa : (a : ℝ) ≤ A := by exact_mod_cast ha
    have hAr : (2 : ℝ) ≤ A := by exact_mod_cast hA
    exact (pow_le_pow_left₀ (by positivity) (by linarith : P+(a:ℝ) ≤ P+A) a).trans
      (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ P+A) ha)
  have h₀ := hthreshold A₀ (le_max_left _ _)
  have h₁ := hthreshold A₁ (le_max_right _ _)
  obtain ⟨hZ, hDpos, hclose, hlower, hupper, _⟩ :=
    hnorm B U b hb o μ ν R σ hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall L₀
      hP hδ hδsmall hδP hX hK hI hn hJ hAP hL₀P hCP hVP hRP hσP p hp hm stride hs
      hS hSP hstride hρ hρP H (fun k => h₀.trans (hsize k)) hrank (h₀.trans hRrank) T hT W hW hwidth
  let D := selectedPhysicalDensity (G := G) B U b hb o R σ hR hσ L₀ p hm
  let M := ∏ j, earlyConstantDensityCap (Fintype.card (I j)) (n j) (R j) (V j)
  have htest (φ : (X → ℝ) → ℝ) (hφ : ∀ v, φ v ∈ Set.Icc (0 : ℝ) 1) :
      (∑' z, (selectedResidueDensityPMF stride T W hW hZ D
        (selectedPhysicalDensity_nonneg (G := G) B U b hb o R σ hR hσ L₀ p hm) hDpos z).toReal *
          φ (physicalAffineSite root z)) ≤
        2*M*(∑' z, (selectedResidueSmoothPMF stride T W hW hZ z).toReal *
          φ (physicalAffineSite root z)) + 6*δ := by
    have hφn (v : X → ℝ) : ‖(φ v : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hφ v).1]
      exact (hφ v).2
    obtain ⟨_, he⟩ := hcomparison B U b hb o μ R σ hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall L₀
      hP hδ hδP hX hK hI hn hJ hAP hL₀P hCP hVP hRP hσP root hroot p hp hm stride hs
      hS hSP hstride hρ hρP H (fun k => h₁.trans (hsize k)) hrank (h₁.trans hRrank)
      T hT W hW hwidth (fun v => (φ v : ℂ)) hφn
    have hcap := selectedCoefficientDensity_fiber_cap (G := G) B U b hb o hR hσ
      (fun j => (V j : ℝ)) (fun j => (V j).coe_nonneg) (fun j => (hV j).2)
      μ ν hσ1 Cinv hCinv hchart hsmall L₀ root
    have hdom := selectedResidueDensityPMF_test_le_of_complex (ε := 3*δ) (a := 1/2) stride T W hW hZ
      (selectedPhysicalDensity (G := G) B U b hb o R σ hR hσ L₀ p hm)
      (fun z => coefficientFiberAverage U μ root
        (VectorPolynomial.selectedCoefficientDensity (G := G) B U b hb o R σ hR hσ L₀)
        (coefficientEvaluationTorus U root (affineSampleCoefficientTorus U p hm (fun k j => (z (k,j) : ℝ)))))
      (fun z => φ (physicalAffineSite root z))
      (selectedPhysicalDensity_nonneg (G := G) B U b hb o R σ hR hσ L₀ p hm) hDpos
      (by norm_num) hlower (fun z => (hcap _).2.2) (fun z => (hφ _).1) he
    exact hdom.trans_eq (by ring)
  refine ⟨hZ, hDpos, hclose, hlower, hupper, htest, ?_⟩
  intro Y _ F
  have he := selectedResidue_physical_excess_le root stride T W hW hZ D
    (selectedPhysicalDensity_nonneg (G := G) B U b hb o R σ hR hσ L₀ p hm) hDpos htest F
  have ht := selectedResidue_physical_tail_le root stride T W hW hZ D
    (selectedPhysicalDensity_nonneg (G := G) B U b hb o R σ hR hσ L₀ p hm) hDpos htest F
  exact ⟨he, ht.trans_eq (by ring)⟩

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open Module Submodule MeasureTheory VectorPolynomial
open scoped BigOperators NNReal

theorem eval_translated_centered_physical {K X V : Type*} [Fintype K]
    [AddCommGroup V] [Module ℝ V] (root : K → ℤ) (N : X → ℕ)
    (p : VectorPolynomial X ℝ V) (z : Option K × X → ℤ) :
    eval (physicalAffineSite root z) (translate (fun i => (integerBoxCenter N i : ℝ)) p) =
      eval (fun i => (centeredIntegerPhysicalSite root N z i : ℝ)) p := by
  rw [centeredIntegerPhysicalSite_cast, eval_translate]
  exact congrArg (fun x : X → ℝ => eval x p) (funext (fun i => add_comm _ _))

theorem exists_translated_sampler_box_domination (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {X G : Type*} [Fintype X] [DecidableEq X] [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (R σ : Fin m → ℝ) (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (_hσ1 : ∀ j, σ j ≤ 1)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cinv j * ‖x‖)
    (_hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ)+1) * R j ≤ 1/4)
    (L₀ : ℕ) {P δ : ℝ} (_hP : 0 ≤ P) (_hδ : 0 < δ) (_hδsmall : δ ≤ 1/6)
    (_hδP : δ⁻¹ ≤ Real.exp P) (_hX : (Fintype.card X : ℝ) ≤ P)
    (_hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (_hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (_hn : ∀ j, (n j : ℝ) ≤ P)
    (_hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (_hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P) (_hL₀P : (L₀ : ℝ) ≤ Real.exp P)
    (_hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (_hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    (_hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (_hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (root : LayerSamplerVariables G I n B → ℤ) (_hroot : ∀ k, |(root k : ℝ)| ≤ Real.exp P)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val+1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : X → ℕ) (_hs : ∀ k, 0 < stride k)
    {Rrank S ρ : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (_hρ : 0 < ρ) (_hρP : 1/ρ ≤ Real.exp P)
    (H : X → ℝ) (_hsize : ∀ k, Real.exp ((P+A)^A) ≤ H k)
    (_hrank : ∀ j, HasLayerSamplingRank (j.val+1) H Rrank (U j) (p j))
    (_hRrank : Real.exp ((P+A)^A) ≤ Rrank)
    (T : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)) (_hT : T.Nonempty)
    (W : Option (LayerSamplerVariables G I n B) × X → ℝ) (hW : ∀ z, 0 < W z)
    (_hwidth : ∀ z, ρ * H z.2 ≤ W z)
    (N : X → ℕ) (_hN : ∀ i, 4 ≤ N i)
    (_hfit : ∀ i, 4*physicalSiteWidth root W i ≤ (N i : ℝ))
    {ρbox : ℝ} (_hρbox : 0 < ρbox) (_hbase : ∀ i, ρbox*(N i : ℝ) ≤ W (none,i))
    (_hscale : ∀ z, 8*(probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth stride W z),
    let a : X → ℝ := fun i => (integerBoxCenter N i : ℝ)
    let p' := fun j => translate a (p j)
    let hm' := fun j => coefficients_translate_mem (U j) a (p j) (hm j)
    let D := selectedPhysicalDensity (G := G) B U b hb o R σ hR hσ L₀ p' hm'
    let Z := selectedResidueDensityMass stride T W D
    let M := ∏ j, earlyConstantDensityCap (Fintype.card (I j)) (n j) (R j) (V j)
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride T W z,
    ∃ hDpos : 0 < Z,
      |Z-1| ≤ 3*δ ∧ 1/2 ≤ Z ∧ Z ≤ 3/2 ∧
      ∀ φ : (X → ℝ) → ℝ, (∀ v, φ v ∈ Set.Icc (0 : ℝ) 1) →
        (∑' z, (selectedResidueDensityPMF stride T W hW hZ D
          (selectedPhysicalDensity_nonneg (G := G) B U b hb o R σ hR hσ L₀ p' hm') hDpos z).toReal *
            φ (a + physicalAffineSite root z)) ≤
          2*M*(2*S/ρbox)^Fintype.card X * (𝔼 x ∈ integerBox N, φ (fun i => (x i : ℝ))) + 6*δ := by
  obtain ⟨A, hA, hdom⟩ := exists_selected_sampler_oneSite_domination.{_, _, _, _, _, 0} m
  refine ⟨A, hA, ?_⟩
  intro X G _ _ _ I _ n B _ J _ U b hb o _ _ _ _ μ _ _ ν _ _
    R σ hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall L₀ P δ hP hδ hδsmall hδP
    hX hK hI hn hJ hAP hL₀P hCP hVP hRP hσP root hroot p hp hm stride hs Rrank S ρ
    hS hSP hstride hρ hρP H hsize hrank hRrank T hT W hW hwidth N hN hfit ρbox hρbox hbase hscale
  let a : X → ℝ := fun i => (integerBoxCenter N i : ℝ)
  let p' := fun j => translate a (p j)
  let hm' := fun j => coefficients_translate_mem (U j) a (p j) (hm j)
  have hp' (j) : DegreeLE (1 : X → ℕ) (j.val+1) (p' j) :=
    degreeLE_translate (1 : X → ℕ) (fun _ => by norm_num) a (p j) (hp j)
  have hrank' (j) : HasLayerSamplingRank (j.val+1) H Rrank (U j) (p' j) :=
    (hasLayerSamplingRank_translate_iff a (j.val+1) H Rrank (U j) (p j) (hp j)).mpr (hrank j)
  obtain ⟨hZ, hDpos, hclose, hlower, hupper, htest, _⟩ :=
    hdom B U b hb o μ ν R σ hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall L₀
      hP hδ hδsmall hδP hX hK hI hn hJ hAP hL₀P hCP hVP hRP hσP root hroot p' hp' hm' stride hs
      hS hSP hstride hρ hρP H hsize hrank' hRrank T hT W hW hwidth
  obtain ⟨_, href⟩ := exists_selected_reference_box_domination root stride hs T hT W hW hscale
    N hN hfit hS hρbox hstride hbase
  have hM : 0 ≤ ∏ j, earlyConstantDensityCap (Fintype.card (I j)) (n j) (R j) (V j) :=
    Finset.prod_nonneg (fun j _ => earlyConstantDensityCap_nonneg _ _ (hR j) (V j).coe_nonneg)
  refine ⟨hZ, hDpos, hclose, hlower, hupper, ?_⟩
  intro φ hφ
  have hb := href φ (fun x _ => (hφ _).1)
  have ht := htest (fun v => φ (a + v)) (fun v => hφ _)
  have hc := add_le_add
    (mul_le_mul_of_nonneg_left hb (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hM)) (le_refl (6*δ))
  exact ht.trans (by simpa only [mul_assoc] using hc)

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open Module Submodule MeasureTheory VectorPolynomial
open scoped BigOperators NNReal

theorem exists_explicit_spatial_sampler (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {X G : Type*} [Fintype X] [DecidableEq X] [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (R σ : Fin m → ℝ) (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (_hσ1 : ∀ j, σ j ≤ 1)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cinv j * ‖x‖)
    (_hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ)+1) * R j ≤ 1/4)
    (L₀ : ℕ) {P δ : ℝ} (_hP : 0 ≤ P) (_hδ : 0 < δ) (_hδsmall : δ ≤ 1/6)
    (_hδP : δ⁻¹ ≤ Real.exp P) (_hX : (Fintype.card X : ℝ) ≤ P)
    (_hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (_hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (_hn : ∀ j, (n j : ℝ) ≤ P)
    (_hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (_hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P) (_hL₀P : (L₀ : ℝ) ≤ Real.exp P)
    (_hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (_hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    (_hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (_hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (root : LayerSamplerVariables G I n B → ℤ) (_hroot : ∀ k, |(root k : ℝ)| ≤ Real.exp P)
    (τ : ℝ) (_hτ : 0 < τ) (_hτ1 : τ ≤ 1) (_hτP : τ⁻¹ ≤ Real.exp P)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val+1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : X → ℕ) (_hs : ∀ k, 0 < stride k)
    {Rrank S : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (N : X → ℕ) (_hsize : ∀ k, Real.exp ((P+A)^A) ≤ (N k : ℝ))
    (_hrank : ∀ j, HasLayerSamplingRank (j.val+1) (fun i => (N i : ℝ)) Rrank (U j) (p j))
    (_hRrank : Real.exp ((P+A)^A) ≤ Rrank)
    (T : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)) (_hT : T.Nonempty),
    let W := centeredSpatialWidths (K := LayerSamplerVariables G I n B) (Real.exp (2*P)) τ N
    let a : X → ℝ := fun i => (integerBoxCenter N i : ℝ)
    let p' := fun j => translate a (p j)
    let hm' := fun j => coefficients_translate_mem (U j) a (p j) (hm j)
    let D := selectedPhysicalDensity (G := G) B U b hb o R σ hR hσ L₀ p' hm'
    let Z := selectedResidueDensityMass stride T W D
    let M := ∏ j, earlyConstantDensityCap (Fintype.card (I j)) (n j) (R j) (V j)
    ∃ hW : ∀ z, 0 < W z,
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride T W z,
    ∃ hDpos : 0 < Z,
      |Z-1| ≤ 3*δ ∧ 1/2 ≤ Z ∧ Z ≤ 3/2 ∧
      ∀ φ : (X → ℝ) → ℝ, (∀ v, φ v ∈ Set.Icc (0 : ℝ) 1) →
        (∑' z, (selectedResidueDensityPMF stride T W hW hZ D
          (selectedPhysicalDensity_nonneg (G := G) B U b hb o R σ hR hσ L₀ p' hm') hDpos z).toReal *
            φ (a + physicalAffineSite root z)) ≤
          2*M*(16*S)^Fintype.card X * (𝔼 x ∈ integerBox N, φ (fun i => (x i : ℝ))) + 6*δ := by
  obtain ⟨A₀, _, hdom⟩ := exists_translated_sampler_box_domination m
  let A := 2*A₀+256
  have hA : 256 ≤ A := by dsimp [A]; omega
  refine ⟨A, by omega, ?_⟩
  intro X G _ _ _ I _ n B _ J _ U b hb o _ _ _ _ μ _ _ ν _ _
    R σ hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall L₀ P δ hP hδ hδsmall hδP
    hX hK hI hn hJ hAP hL₀P hCP hVP hRP hσP root hroot τ hτ hτ1 hτP p hp hm
    stride hs Rrank S hS hSP hstride N hsize hrank hRrank T hT
  have hPQ := le_spatialSamplingBudget hP
  have he := Real.exp_le_exp.mpr hPQ
  have hthreshold := spatial_threshold_dominates hP hA (show 2*A₀ ≤ A by dsimp [A]; omega)
  have hN (i) : 4 ≤ N i := four_le_of_spatial_threshold hP hA (N i) (hsize i)
  let W := centeredSpatialWidths (K := LayerSamplerVariables G I n B) (Real.exp (2*P)) τ N
  have hW : ∀ z, 0 < W z := centeredSpatialWidths_pos (Real.exp_pos _).le hτ N
    (fun i => by have := hN i; omega)
  have hrootSum := root_sum_le_spatial_budget hK root hroot
  have hfit := centeredSpatialWidths_fit (Real.exp_pos (2*P)).le hτ.le hτ1 root hrootSum N
  have hscale := centeredSpatialWidths_scale (K := LayerSamplerVariables G I n B)
    (Real.exp_pos (2*P)).le hτ1 stride hs N (fun i =>
      spatial_scale_of_exp_size hP hτ hτP (Nat.cast_nonneg _) ((hstride i).trans hSP) hAP
        ((spatial_threshold_large hP hA).trans (hsize i)))
  obtain ⟨hZ, hDpos, hclose, hlower, hupper, htest⟩ :=
    hdom B U b hb o μ ν R σ hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall L₀
      (hP.trans hPQ) hδ hδsmall (hδP.trans he) (hX.trans hPQ) (hK.trans hPQ)
      (fun j => (hI j).trans hPQ) (fun j => (hn j).trans hPQ) (fun j => (hJ j).trans hPQ)
      (hAP.trans he) (hL₀P.trans he) (fun j => (hCP j).trans he) (fun j => (hVP j).trans he)
      (fun j => (hRP j).trans he) (fun j => (hσP j).trans he)
      root (fun k => (hroot k).trans he) p hp hm stride hs hS (hSP.trans he) hstride
      (spatialWidthFraction_pos P hτ) (spatialWidthFraction_inv_le hP hτ hτP)
      (fun i => (N i : ℝ)) (fun i => hthreshold.trans (hsize i)) hrank (hthreshold.trans hRrank)
      T hT W hW (spatialWidthFraction_mul_le_width P hτ1 N)
      N hN hfit (ρbox := 1/8) (by norm_num)
      (fun i => by dsimp only [W, centeredSpatialWidths]; linarith) hscale
  refine ⟨hW, hZ, hDpos, hclose, hlower, hupper, ?_⟩
  intro φ hφ
  simpa only [show 2*S/(1/8 : ℝ) = 16*S by ring] using htest φ hφ

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.TranslatedSelectedDensityCap
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def selectedDensityLog (m : ℕ) (P : ℝ) : ℝ :=
  (P + VectorPolynomial.selectedFourierExponent m)^VectorPolynomial.selectedFourierExponent m + 1

theorem selectedDensityLog_nonneg (m : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ selectedDensityLog m P := by
  unfold selectedDensityLog
  positivity

namespace VectorPolynomial

open Module Submodule
open scoped BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (C V : Fin m → ℝ≥0)
variable (hC : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
variable (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
  mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
variable (R σ : Fin m → ℝ) (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (hCinv : ∀ j, 0 ≤ Cinv j)
variable (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cinv j * ‖x‖)
variable (hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1/4)
variable (L₀ : ℕ) {P : ℝ} (hP : 0 ≤ P)
variable (hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
variable (hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
variable (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (hn : ∀ j, (n j : ℝ) ≤ P)
variable (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
variable (hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
variable (hL₀P : (L₀ : ℝ) ≤ Real.exp P)
variable (hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)

include hC hV hσ1 hCinv hchart hsmall hP hK hRP hσP hI hn hJ hAP hL₀P hCP hVP in
theorem selectedCoefficientDensity_le_exp
    (x : CoefficientTorus (K := LayerSamplerVariables G I n B) U) :
    selectedCoefficientDensity B U b hb o R σ hR hσ L₀ x ≤ Real.exp (selectedDensityLog m P) := by
  obtain ⟨F, inst, frequency, c, _, _, hc, herr⟩ :=
    exists_selected_coefficient_uniform_fourier B U b hb o C V hC hV R σ hR hσ hσ1
      Cinv hCinv hchart hsmall L₀ hP hK hRP hσP hI hn hJ hAP hL₀P hCP hVP
      (δ := 1) (by norm_num) (by simpa using Real.one_le_exp_iff.mpr hP)
  let _ := inst
  let E := (P + selectedFourierExponent m)^selectedFourierExponent m
  have hcap : selectedCoefficientDensity B U b hb o R σ hR hσ L₀ x ≤ 1 + Real.exp E :=
    coefficientDensity_cap_of_fourier U _ frequency c hc herr x
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have h1 : 1 ≤ Real.exp E := Real.one_le_exp_iff.mpr hE
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc
    _ ≤ 1 + Real.exp E := hcap
    _ ≤ Real.exp E * 2 := by linarith
    _ ≤ Real.exp E * Real.exp 1 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = Real.exp (selectedDensityLog m P) := (Real.exp_add E 1).symm

include hC hV hσ1 hCinv hchart hsmall hP hK hRP hσP hI hn hJ hAP hL₀P hCP hVP in
theorem selectedPhysicalDensity_le_exp {X : Type*}
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (z : Option (LayerSamplerVariables G I n B) × X → ℤ) :
    selectedPhysicalDensity B U b hb o R σ hR hσ L₀ p hm z ≤ Real.exp (selectedDensityLog m P) :=
  selectedCoefficientDensity_le_exp B U b hb o C V hC hV R σ hR hσ hσ1 Cinv hCinv
    hchart hsmall L₀ hP hK hRP hσP hI hn hJ hAP hL₀P hCP hVP _

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (C V : Fin m → ℝ≥0)
variable (hC : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
variable (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
  mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
variable (R σ : Fin m → ℝ) (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (hCinv : ∀ j, 0 ≤ Cinv j)
variable (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cinv j * ‖x‖)
variable (hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1/4)
variable (L₀ : ℕ) {P : ℝ} (hP : 0 ≤ P)
variable (hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
variable (hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
variable (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (hn : ∀ j, (n j : ℝ) ≤ P)
variable (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
variable (hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
variable (hL₀P : (L₀ : ℝ) ≤ Real.exp P)
variable (hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)

include hC hV hσ1 hCinv hchart hsmall hP hK hRP hσP hI hn hJ hAP hL₀P hCP hVP in
theorem translatedSelectedPhysicalDensity_le_exp {X : Type*}
    (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (z : Option (LayerSamplerVariables G I n B) × X → ℤ) :
    translatedSelectedPhysicalDensity B U b hb o R σ hR hσ L₀ center p hm z ≤
      Real.exp (selectedDensityLog m P) :=
  selectedCoefficientDensity_le_exp B U b hb o C V hC hV R σ hR hσ hσ1 Cinv hCinv
    hchart hsmall L₀ hP hK hRP hσP hI hn hJ hAP hL₀P hCP hVP _

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CoefficientDeckImageCongruence
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators Classical

theorem uniformPMF_pi_map {T : Type*} [Fintype T] [DecidableEq T] {X Y : T → Type*}
    [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)] [∀ t, Fintype (Y t)]
    (f : ∀ t, X t → Y t) (y : ∀ t, Y t) :
    ((PMF.uniformOnFinite (∀ t, X t)).map (fun x t => f t (x t)) y).toReal =
      ∏ t, ((PMF.uniformOnFinite (X t)).map (f t) (y t)).toReal := by
  simp_rw [pmf_map_toReal_indicator, tsum_fintype]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  have hi : (if (fun t => f t (x t)) = y then (1 : ℝ) else 0) =
      ∏ t, if f t (x t) = y t then (1 : ℝ) else 0 := by
    by_cases h : (fun t => f t (x t)) = y
    · have he t := congrFun h t
      simp only [he, ite_true, Finset.prod_const_one]
    · have hn : ¬ ∀ t, f t (x t) = y t := fun he => h (funext he)
      obtain ⟨t, ht⟩ := not_forall.mp hn
      rw [ite_eq_right h]
      exact (Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht)).symm
  rw [hi]
  simp only [PMF.uniformOnFinite_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Fintype.card_pi, Nat.cast_prod, ENNReal.toReal_prod, Finset.prod_inv_distrib,
    Finset.prod_mul_distrib]

theorem uniformPMF_map_coordinates {X X' Y Y' : Type*}
    [Fintype X] [Nonempty X] [Fintype X'] [Nonempty X']
    (a : X ≃ X') (b : Y ≃ Y') (f : X → Y) (y : Y) :
    (PMF.uniformOnFinite X).map f y =
      (PMF.uniformOnFinite X').map (fun x => b (f (a.symm x))) (b y) := by
  have h : ((PMF.uniformOnFinite X).map f).map b =
      (PMF.uniformOnFinite X').map (fun x => b (f (a.symm x))) := by
    rw [← uniformPMF_map_equiv a.symm, PMF.map_comp, PMF.map_comp]
    rfl
  rw [← h]
  exact (pmf_map_injective_at _ b b.injective y).symm

theorem uniformPMF_transposed_images {T : Type*} [Fintype T] [DecidableEq T]
    {A B C V : T → Type*} [∀ t, Fintype (A t)] [∀ t, DecidableEq (A t)]
    [∀ t, Fintype (B t)] [∀ t, DecidableEq (B t)]
    [∀ t, Fintype (C t)] [∀ t, DecidableEq (C t)]
    [∀ t, Fintype (V t)] [∀ t, Nonempty (V t)]
    (f : ∀ t, (A t → V t) → (C t → V t)) (y : ∀ t, C t → B t → V t) :
    ((PMF.uniformOnFinite (∀ t, A t → B t → V t)).map
      (fun x t c b => f t (fun a => x t a b) c) y).toReal =
      ∏ t, ∏ b, ((PMF.uniformOnFinite (A t → V t)).map (f t) (fun c => y t c b)).toReal := by
  let a : (∀ t, A t → B t → V t) ≃ (∀ t, B t → A t → V t) :=
    Equiv.piCongrRight fun t => Equiv.piComm (fun _ : A t => fun _ : B t => V t)
  let b : (∀ t, C t → B t → V t) ≃ (∀ t, B t → C t → V t) :=
    Equiv.piCongrRight fun t => Equiv.piComm (fun _ : C t => fun _ : B t => V t)
  rw [uniformPMF_map_coordinates a b]
  change ((PMF.uniformOnFinite (∀ t, B t → A t → V t)).map
    (fun x t b => f t (x t b)) (fun t b c => y t c b)).toReal = _
  refine (uniformPMF_pi_map (fun t (x : B t → A t → V t) b => f t (x b))
    (fun t b c => y t c b)).trans ?_
  apply Finset.prod_congr rfl
  intro t _
  exact uniformPMF_pi_map (fun _ : B t => f t) (fun b c => y t c b)

theorem uniformPMF_product_image {X R S : Type*}
    [MeasurableSpace X] [MeasurableSpace R] [MeasurableSpace S]
    [Fintype R] [Nonempty R] [MeasurableSingletonClass R]
    (ρ : Measure X) [SFinite ρ] (f : R → S) :
    (ρ.prod (PMF.uniformOnFinite R).toMeasure).map (fun p => (p.1, f p.2)) =
      ρ.prod ((PMF.uniformOnFinite R).map f).toMeasure := by
  have hf : Measurable f := measurable_of_finite _
  have h := Measure.map_prod_map ρ (PMF.uniformOnFinite R).toMeasure measurable_id hf
  rw [Measure.map_id, PMF.toMeasure_map f _ hf] at h
  exact h.symm

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Matrix

theorem boundedCoefficientJetMatrix_mulVec {α K O : Type*}
    [DecidableEq α] [Fintype K] (root : K → ℤ) (D : Matrix α K ℤ)
    (h : ℕ) (rows : O → Finset α) (x : BoundedIntegerExponent K h → ℤ) :
    boundedCoefficientJetMatrix root D h rows *ᵥ
        (fun e => x (boundedCoefficientIntegerExponentEquiv K h e)) =
      boundedDegreeIntegerJetMatrix root D h rows *ᵥ x := by
  ext o
  exact Fintype.sum_equiv (boundedCoefficientIntegerExponentEquiv K h) _ _ (fun _ => rfl)

theorem boundedCoefficientJetMatrix_range {α K O : Type*}
    [DecidableEq α] [Fintype K] (root : K → ℤ) (D : Matrix α K ℤ)
    (h : ℕ) (rows : O → Finset α) :
    (boundedCoefficientJetMatrix root D h rows).mulVecLin.range =
      (boundedDegreeIntegerJetMatrix root D h rows).mulVecLin.range := by
  ext y
  constructor
  · rintro ⟨x, hx⟩
    let e := boundedCoefficientIntegerExponentEquiv K h
    refine ⟨fun d => x (e.symm d), ?_⟩
    have he := boundedCoefficientJetMatrix_mulVec root D h rows (fun d => x (e.symm d))
    have hi : (fun d => x (e.symm (boundedCoefficientIntegerExponentEquiv K h d))) = x :=
      funext (fun d => congrArg x (e.symm_apply_apply d))
    rw [hi] at he
    exact he.symm.trans hx
  · rintro ⟨x, hx⟩
    exact ⟨_, (boundedCoefficientJetMatrix_mulVec root D h rows x).trans hx⟩

theorem boundedCoefficientJetMatrix_multiplier {α K O : Type*}
    [DecidableEq α] [Fintype K] (root : K → ℤ) (D : Matrix α K ℤ)
    (h : ℕ) (rows : O → Finset α) (v : O → ℤ) :
    coefficientImageMultiplier (boundedCoefficientJetMatrix root D h rows) v =
      coefficientImageMultiplier (boundedDegreeIntegerJetMatrix root D h rows) v := by
  classical
  exact congrArg (fun L : Submodule ℤ (O → ℤ) =>
    if v ∈ L then (L.toAddSubgroup.index : ℝ) else 0)
    (boundedCoefficientJetMatrix_range root D h rows)

theorem boundedCoefficientJetMatrix_mask {α K O : Type*}
    [DecidableEq α] [Fintype K] (root : K → ℤ) (D : Matrix α K ℤ)
    (h : ℕ) (rows : O → Finset α) (P : O → ℝ) (f : (O → ℝ) → ℝ) (v : O → ℤ) :
    coefficientImageMask (boundedCoefficientJetMatrix root D h rows) P f v =
      coefficientImageMask (boundedDegreeIntegerJetMatrix root D h rows) P f v := by
  simp only [coefficientImageMask_eq_multiplier, boundedCoefficientJetMatrix_multiplier]

theorem boundedCoefficientJetMatrix_index_le {α K O : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] [Fintype O]
    (root : K → ℤ) (D : Matrix α K ℤ) (a : ℕ) [NeZero a]
    (hperiod : integerScalarLattice α (a : ℤ) ≤ D.mulVecLin.range)
    (h : ℕ) (rows : O → Finset α) (hinj : Function.Injective rows)
    (hdegree : ∀ o, (rows o).card ≤ h) :
    (boundedCoefficientJetMatrix root D h rows).mulVecLin.range.toAddSubgroup.index ≤
      (a ^ h) ^ Fintype.card O := by
  rw [boundedCoefficientJetMatrix_range]
  exact boundedDegreeIntegerJetMatrix_index_le root D a hperiod h rows hinj hdegree

theorem boundedCoefficientJetMatrix_residue_iff {α K O : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] [Fintype O]
    (root : K → ℤ) (D : Matrix α K ℤ) (a : ℕ)
    (hperiod : integerScalarLattice α (a : ℤ) ≤ D.mulVecLin.range)
    (s h : ℕ) (hh : h ≤ s) (rows : O → Finset α) (hinj : Function.Injective rows)
    (hdegree : ∀ o, (rows o).card ≤ h) (v : O → ℤ) :
    v ∈ (boundedCoefficientJetMatrix root D h rows).mulVecLin.range ↔
      ∃ x : VectorPolynomial.BoundedCoefficientExponent K h → ZMod (a ^ s),
        integerResidueMatrix (boundedCoefficientJetMatrix root D h rows) (a ^ s) *ᵥ x =
          integerResidueMap O (a ^ s) v := by
  have hp : integerScalarLattice O ((a ^ s : ℕ) : ℤ) ≤
      (boundedCoefficientJetMatrix root D h rows).mulVecLin.range := by
    rw [boundedCoefficientJetMatrix_range, Nat.cast_pow]
    exact boundedDegreeIntegerJetMatrix_common_period root D (a : ℤ) hperiod s h hh rows hinj hdegree
  exact integerMatrixImage_residue_iff _ (a ^ s) hp v

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory
open scoped Classical

attribute [local irreducible] coefficientDeckKernelEquiv

variable {K : Type*} [Fintype K] {m : ℕ} {J I B : Fin m → Type*}
variable [∀ j, Fintype (J j)] [∀ j, Fintype (I j)] [∀ j, Fintype (B j)] {n : Fin m → ℕ}
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (bW : ∀ j, Basis (B j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))

noncomputable def canonicalCoefficientDeckSample (d : ℕ) (hd : 0 < d)
    (x : CoefficientSamplerArrays (K := K) I n) (r : CoefficientDeckResidues (K := K) B d) :
    CoefficientTorus (K := K) U :=
  canonicalCoefficientCoverLift U b hb o d x + (coefficientDeckKernelEquiv U bW d hd r).val

omit [Fintype K] in
theorem canonicalCoefficientDeckSample_coordinate (d : ℕ) (hd : 0 < d)
    (x : CoefficientSamplerArrays (K := K) I n) (r : CoefficientDeckResidues (K := K) B d)
    (j : Fin m) (e : BoundedCoefficientExponent K (j.val + 1)) :
    euclideanCoefficientEquiv U (canonicalCoefficientDeckSample U bW b hb o d hd x r) j e =
      normalizedCoverLift (euclideanSubspace (U j)) (b j) (hb j) d
        (orthonormalMixedChart (o j) (mixedArrayRegroup _ _ _ (x j) e)) +
      (coverKernelBasisEquiv
        (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup
        (bW j) d hd (r j e)).val := by
  simp only [canonicalCoefficientDeckSample, map_add, Pi.add_apply,
    coefficientDeckKernelEquiv_coordinate, canonicalCoefficientCoverLift, AddEquiv.apply_symm_apply]

omit [Fintype K] in
theorem canonicalCoefficientDeckSample_projection (d : ℕ) (hd : 0 < d)
    (x : CoefficientSamplerArrays (K := K) I n) (r : CoefficientDeckResidues (K := K) B d) :
    quotientIntegerCover (coefficientIntegerLattice (K := K) U) d
        (canonicalCoefficientDeckSample U bW b hb o d hd x r) = canonicalCoefficientSample U b hb o x := by
  rw [canonicalCoefficientDeckSample, map_add, canonicalCoefficientCoverLift_projection U b hb o d hd,
    (coefficientDeckKernelEquiv U bW d hd r).property, add_zero]

variable [CompactSpace (CoefficientTorus (K := K) U)]
variable [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]

theorem canonicalCoefficientDeckSample_measurable (d : ℕ) [NeZero d] :
    Measurable (fun p : CoefficientSamplerArrays (K := K) I n × CoefficientDeckResidues (K := K) B d =>
      canonicalCoefficientDeckSample U bW b hb o d (Nat.pos_of_ne_zero (NeZero.ne d)) p.1 p.2) := by
  exact ((canonicalCoefficientCoverLift_measurable U b hb o d).comp measurable_fst).add
    ((measurable_subtype_coe.comp (measurable_of_finite
      (coefficientDeckKernelEquiv U bW d (Nat.pos_of_ne_zero (NeZero.ne d))))).comp measurable_snd)

theorem canonicalCoefficientDeckSample_relabel (d : ℕ) [NeZero d]
    [Fintype (quotientIntegerCover (coefficientIntegerLattice (K := K) U) d).ker]
    (ρ : Measure (CoefficientSamplerArrays (K := K) I n)) [SFinite ρ] :
    (ρ.prod (PMF.uniformOnFinite (CoefficientDeckResidues (K := K) B d)).toMeasure).map
        (fun x : CoefficientSamplerArrays (K := K) I n × CoefficientDeckResidues (K := K) B d =>
          canonicalCoefficientDeckSample (K := K) U bW b hb o d
            (Nat.pos_of_ne_zero (NeZero.ne d)) x.1 x.2) =
      finiteKernelLiftLaw (G := CoefficientTorus (K := K) U) (H := CoefficientTorus (K := K) U)
        (quotientIntegerCover (coefficientIntegerLattice (K := K) U) d) ρ
        (canonicalCoefficientCoverLift (K := K) U b hb o d) := by
  let e : CoefficientDeckResidues (K := K) B d ≃
      (quotientIntegerCover (coefficientIntegerLattice (K := K) U) d).ker :=
    (coefficientDeckKernelEquiv (K := K) (J := J) (B := B) U bW d
      (Nat.pos_of_ne_zero (NeZero.ne d))).toEquiv
  have he : Measurable e := measurable_of_finite _
  have hm : (PMF.uniformOnFinite (CoefficientDeckResidues (K := K) B d)).toMeasure.map e =
      (PMF.uniformOnFinite
        (quotientIntegerCover (coefficientIntegerLattice (K := K) U) d).ker).toMeasure := by
    rw [PMF.toMeasure_map e _ he, uniformPMF_map_equiv e]
  have hp := Measure.map_prod_map ρ
    (PMF.uniformOnFinite (CoefficientDeckResidues (K := K) B d)).toMeasure measurable_id he
  rw [Measure.map_id, hm] at hp
  have hg : Measurable (fun p : CoefficientSamplerArrays (K := K) I n ×
      (quotientIntegerCover (coefficientIntegerLattice (K := K) U) d).ker =>
        canonicalCoefficientCoverLift U b hb o d p.1 + p.2.val) :=
    ((canonicalCoefficientCoverLift_measurable U b hb o d).comp measurable_fst).add
      (measurable_subtype_coe.comp measurable_snd)
  rw [finiteKernelLiftLaw, hp, Measure.map_map hg (measurable_id.prodMap he)]
  rfl

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

include ν in
theorem canonicalCoefficientDeckSample_law
    (c w : ∀ j : Fin m, I j → BoundedCoefficientExponent K (j.val + 1) → ℝ)
    (p : ∀ j : Fin m, Fin (n j) → BoundedCoefficientExponent K (j.val + 1) → PMF ℤ)
    (hw : ∀ j i e, 0 < w j i e)
    (hs : ∀ j e x, mixedCoefficientDensity (fun i => c j i e) (fun i => w j i e)
      (fun i => p j i e) x ≠ 0 → normalizedLatticePoint (euclideanSubspace (U j)) (b j)
        (orthonormalMixedChart (o j) x) ∈ standardLatticeSmallBox (J j))
    (d : ℕ) [NeZero d] :
    ((Measure.pi (fun j => mixedScalarArrayLaw (c j) (w j) (p j))).prod
      (PMF.uniformOnFinite (CoefficientDeckResidues (K := K) B d)).toMeasure).map
        (fun x : CoefficientSamplerArrays (K := K) I n × CoefficientDeckResidues (K := K) B d =>
          canonicalCoefficientDeckSample (K := K) U bW b hb o d
          (Nat.pos_of_ne_zero (NeZero.ne d)) x.1 x.2) =
      realDensityMeasure μ (fun y => canonicalCoefficientDensity U b hb o c w p
        (quotientIntegerCover (coefficientIntegerLattice (K := K) U) d y)) := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  let _ := coefficientCoverKernelFintype (K := K) U d hd
  let : ∀ j, IsProbabilityMeasure (mixedScalarArrayLaw (c j) (w j) (p j)) :=
    fun j => mixedScalarArrayLaw_probability _ _ (hw j) _
  let : IsProbabilityMeasure (Measure.pi (fun j => mixedScalarArrayLaw (c j) (w j) (p j))) :=
    Measure.pi.instIsProbabilityMeasure _
  exact (canonicalCoefficientDeckSample_relabel (K := K) U bW b hb o d
    (Measure.pi (fun j => mixedScalarArrayLaw (c j) (w j) (p j)))).trans
      (canonicalCoefficientCoverLaw (K := K) U b hb o μ ν c w p hw hs d hd)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators Matrix

variable {α K : Type*} [Fintype α] [DecidableEq α] [Fintype K]
variable {m : ℕ} {O J B : Fin m → Type*}
variable [∀ j, Fintype (J j)] [∀ j, Fintype (B j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (bW : ∀ j, Basis (B j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (root : K → ℤ) (D : Matrix α K ℤ) (rows : ∀ j, O j → Finset α)

noncomputable def coefficientDeckJetMap (d : ℕ) :
    CoefficientDeckResidues (K := K) B d →+ (∀ j, O j → B j → ZMod d) where
  toFun r j t := ∑ e, boundedCoefficientJetMatrix root D (j.val + 1) (rows j) t e • r j e
  map_zero' := by
    funext j t i
    simp
  map_add' r s := by
    funext j t
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]

omit [Fintype α] [∀ j, Fintype (J j)] [∀ j, Fintype (B j)] in
theorem coefficientDeckJetMap_coordinate (d : ℕ) (r : CoefficientDeckResidues (K := K) B d)
    (j : Fin m) (i : B j) :
    (fun t => coefficientDeckJetMap root D rows d r j t i) =
      integerResidueMatrix (boundedCoefficientJetMatrix root D (j.val + 1) (rows j)) d *ᵥ
        (fun e => r j e i) := by
  funext t
  change (∑ e, boundedCoefficientJetMatrix root D (j.val + 1) (rows j) t e • r j e) i =
    ∑ e, ((boundedCoefficientJetMatrix root D (j.val + 1) (rows j) t e : ℤ) : ZMod d) * r j e i
  simp only [Finset.sum_apply, zsmul_eq_mul, Pi.mul_apply, Pi.intCast_apply]

theorem coefficientDeckKernel_jets (d : ℕ) (hd : 0 < d)
    (r : CoefficientDeckResidues (K := K) B d) (j : Fin m) (t : O j) :
    euclideanCoefficientJetMap U root D rows (coefficientDeckKernelEquiv U bW d hd r).val j t =
      (coverKernelBasisEquiv
        (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup
        (bW j) d hd (coefficientDeckJetMap root D rows d r j t)).val := by
  rw [euclideanCoefficientJetMap_apply]
  simp_rw [coefficientDeckKernelEquiv_coordinate]
  let f := ((quotientIntegerCover
    (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup d).ker.subtype).comp
      (coverKernelBasisEquiv
        (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup
        (bW j) d hd).toAddMonoidHom
  change (∑ e, boundedCoefficientJetMatrix root D (j.val + 1) (rows j) t e • f (r j e)) =
    f (∑ e, boundedCoefficientJetMatrix root D (j.val + 1) (rows j) t e • r j e)
  simp only [map_sum, map_zsmul]

variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))

theorem canonicalCoefficientDeckSample_jets (d : ℕ) (hd : 0 < d)
    (x : CoefficientSamplerArrays (K := K) I n) (r : CoefficientDeckResidues (K := K) B d)
    (j : Fin m) (t : O j) :
    euclideanCoefficientJetMap U root D rows (canonicalCoefficientDeckSample U bW b hb o d hd x r) j t =
      euclideanCoefficientJetMap U root D rows (canonicalCoefficientCoverLift U b hb o d x) j t +
      (coverKernelBasisEquiv
        (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup
        (bW j) d hd (coefficientDeckJetMap root D rows d r j t)).val := by
  simp only [canonicalCoefficientDeckSample, map_add, Pi.add_apply,
    coefficientDeckKernel_jets]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical Matrix

variable {α K : Type*} [Fintype α] [DecidableEq α] [Fintype K]
variable {m : ℕ} {O B : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, Fintype (B j)]
variable (root : K → ℤ) (D : Matrix α K ℤ) (rows : ∀ j, O j → Finset α)

omit [Fintype α] in
theorem coefficientDeckJetMap_joint_mask (d : ℕ) [NeZero d]
    (hperiod : ∀ j, integerScalarLattice (O j) (d : ℤ) ≤
      (boundedCoefficientJetMatrix root D (j.val + 1) (rows j)).mulVecLin.range)
    (v : ∀ j, O j → B j → ℤ) :
    ((PMF.uniformOnFinite (CoefficientDeckResidues (K := K) B d)).map
      (coefficientDeckJetMap root D rows d) (fun j t i => (v j t i : ZMod d))).toReal =
        ∏ j, ∏ i, coefficientImageMultiplier
          (boundedCoefficientJetMatrix root D (j.val + 1) (rows j)) (fun t => v j t i) /
            (d : ℝ) ^ Fintype.card (O j) := by
  have he : (coefficientDeckJetMap (B := B) root D rows d :
      CoefficientDeckResidues (K := K) B d → (∀ j, O j → B j → ZMod d)) =
      (fun x j t i => (integerResidueMatrix
        (boundedCoefficientJetMatrix root D (j.val + 1) (rows j)) d *ᵥ
          (fun e => x j e i)) t) := by
    funext x j t i
    exact congrFun (coefficientDeckJetMap_coordinate root D rows d x j i) t
  rw [he]
  refine (uniformPMF_transposed_images
    (A := fun j : Fin m => BoundedCoefficientExponent K (j.val + 1))
    (B := B) (C := O) (V := fun _ => ZMod d)
    (fun j x => integerResidueMatrix
      (boundedCoefficientJetMatrix root D (j.val + 1) (rows j)) d *ᵥ x)
    (fun j t i => (v j t i : ZMod d))).trans ?_
  apply Finset.prod_congr rfl
  intro j _
  apply Finset.prod_congr rfl
  intro i _
  exact uniformResidueMatrix_image_mask (I := O j)
    (J := BoundedCoefficientExponent K (j.val + 1))
    (boundedCoefficientJetMatrix root D (j.val + 1) (rows j)) d (hperiod j) (fun t => v j t i)

theorem coefficientDeckJetMap_commonPeriod_mask (a : ℕ) [NeZero a]
    (hperiod : integerScalarLattice α (a : ℤ) ≤ D.mulVecLin.range)
    (s : ℕ) (hs : m ≤ s) (hinj : ∀ j, Function.Injective (rows j))
    (hdegree : ∀ j t, (rows j t).card ≤ j.val + 1) (v : ∀ j, O j → B j → ℤ) :
    ((PMF.uniformOnFinite (CoefficientDeckResidues (K := K) B (a ^ s))).map
      (coefficientDeckJetMap root D rows (a ^ s))
        (fun j t i => (v j t i : ZMod (a ^ s)))).toReal =
      ∏ j, ∏ i, coefficientImageMultiplier
        (boundedDegreeIntegerJetMatrix root D (j.val + 1) (rows j)) (fun t => v j t i) /
          ((a ^ s : ℕ) : ℝ) ^ Fintype.card (O j) := by
  have hp (j : Fin m) : integerScalarLattice (O j) ((a ^ s : ℕ) : ℤ) ≤
      (boundedCoefficientJetMatrix root D (j.val + 1) (rows j)).mulVecLin.range := by
    rw [boundedCoefficientJetMatrix_range, Nat.cast_pow]
    exact boundedDegreeIntegerJetMatrix_common_period root D (a : ℤ) hperiod s (j.val + 1)
      ((Nat.succ_le_of_lt j.isLt).trans hs) (rows j) (hinj j) (hdegree j)
  simpa only [boundedCoefficientJetMatrix_multiplier] using
    coefficientDeckJetMap_joint_mask root D rows (a ^ s) hp v

omit [Fintype α] [∀ j, Fintype (O j)] in
theorem coefficientDeckJetMap_independent_source {X : Type*} [MeasurableSpace X]
    (ρ : Measure X) [SFinite ρ] (d : ℕ) [NeZero d] :
    (ρ.prod (PMF.uniformOnFinite (CoefficientDeckResidues (K := K) B d)).toMeasure).map
        (fun p => (p.1, coefficientDeckJetMap root D rows d p.2)) =
      ρ.prod ((PMF.uniformOnFinite (CoefficientDeckResidues (K := K) B d)).map
        (coefficientDeckJetMap root D rows d)).toMeasure :=
  uniformPMF_product_image ρ (coefficientDeckJetMap root D rows d)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical Matrix

variable {α K : Type*} [DecidableEq α] [Fintype K]
variable {m : ℕ} {O B : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, Fintype (B j)]
variable (root : K → ℤ) (D : Matrix α K ℤ) (rows : ∀ j, O j → Finset α)

omit [∀ j, Fintype (O j)] [∀ j, Fintype (B j)] in
theorem coefficientDeckJetMap_mem_range_iff (d : ℕ)
    (v : ∀ j, O j → B j → ZMod d) :
    v ∈ (coefficientDeckJetMap root D rows d).range ↔
      ∀ j (i : B j), (fun t => v j t i) ∈
        (integerResidueMatrix (boundedCoefficientJetMatrix root D (j.val + 1) (rows j)) d).mulVecLin.toAddMonoidHom.range := by
  constructor
  · rintro ⟨a, rfl⟩ j i
    exact ⟨(fun e => a j e i), (coefficientDeckJetMap_coordinate root D rows d a j i).symm⟩
  · intro h
    change ∀ j (i : B j), ∃ a, integerResidueMatrix
      (boundedCoefficientJetMatrix root D (j.val + 1) (rows j)) d *ᵥ a = (fun t => v j t i) at h
    choose a ha using h
    refine ⟨(fun j e i => a j i e), ?_⟩
    funext j t i
    exact (congrFun (coefficientDeckJetMap_coordinate root D rows d (fun j e i => a j i e) j i) t).trans
      (congrFun (ha j i) t)

omit [∀ j, Fintype (O j)] [∀ j, Fintype (B j)] in
theorem coefficientDeckJetMap_range_eq_of_integer_range_eq
    (root' : K → ℤ) (D' : Matrix α K ℤ)
    (h : ∀ j, (boundedCoefficientJetMatrix root D (j.val + 1) (rows j)).mulVecLin.range =
      (boundedCoefficientJetMatrix root' D' (j.val + 1) (rows j)).mulVecLin.range)
    (d : ℕ) :
    (coefficientDeckJetMap (B := B) root D rows d).range =
      (coefficientDeckJetMap (B := B) root' D' rows d).range := by
  ext v
  simp only [coefficientDeckJetMap_mem_range_iff]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro i
  rw [integerResidueMatrix_range_eq_of_integer_range_eq _ _ (h j) d]

theorem coefficientDeckJetMap_law_eq_of_integer_range_eq
    (root' : K → ℤ) (D' : Matrix α K ℤ)
    (h : ∀ j, (boundedCoefficientJetMatrix root D (j.val + 1) (rows j)).mulVecLin.range =
      (boundedCoefficientJetMatrix root' D' (j.val + 1) (rows j)).mulVecLin.range)
    (d : ℕ) [NeZero d] :
    (PMF.uniformOnFinite (CoefficientDeckResidues (K := K) B d)).map
      (coefficientDeckJetMap root D rows d) =
      (PMF.uniformOnFinite (CoefficientDeckResidues (K := K) B d)).map
        (coefficientDeckJetMap root' D' rows d) :=
  uniformPMF_map_hom_eq_of_range_eq _ _
    (coefficientDeckJetMap_range_eq_of_integer_range_eq root D rows root' D' h d)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ResidueLinearPointCap
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

def integerArrayLinearForm {D : Type*} [Fintype D] (c z : D → ℤ) : ℤ := ∑ d, c d * z d

theorem integerArrayLinearForm_affine_join {D : Type*} [Fintype D] [DecidableEq D]
    (c a q : D → ℤ) (j : D) (tail : {d : D // d ≠ j} → ℤ) (x : ℤ) :
    integerArrayLinearForm c (fun d => a d + q d * coordinateJoin j tail x d) =
      c j * (a j + q j * x) + ∑ d : {d : D // d ≠ j}, c d.val * (a d.val + q d.val * tail d) := by
  rw [integerArrayLinearForm, Fintype.sum_eq_add_sum_subtype_ne _ j]
  simp only [coordinateJoin_pivot, coordinateJoin_other]

theorem integerArrayLinearForm_pivot_injective {D : Type*} [Fintype D] [DecidableEq D]
    (c a q : D → ℤ) (j : D) (hc : c j ≠ 0) (hq : q j ≠ 0)
    (tail : {d : D // d ≠ j} → ℤ) :
    Function.Injective (fun x => integerArrayLinearForm c
      (fun d => a d + q d * coordinateJoin j tail x d)) := by
  intro x y h
  simp only [integerArrayLinearForm_affine_join] at h
  exact mul_left_cancel₀ hq (add_left_cancel (mul_left_cancel₀ hc (add_right_cancel h)))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem residueSmoothPMF_linear_cap {K I : Type*} [Fintype K] [Fintype I]
    (c residue : K × I → ℤ) (modulus : I → ℕ) (hmodulus : ∀ i, 0 < modulus i)
    (W : K × I → ℝ) (hW : ∀ z, 0 < W z)
    (hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue modulus) (residueProfileWidth modulus W))
    (j : K × I) (hc : c j ≠ 0)
    (hscale : 8*(probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth modulus W j) (y : ℤ) :
    ((residueSmoothPMF residue modulus hmodulus W hW hZ).map (integerArrayLinearForm c) y).toReal ≤
      2*(modulus j.2 : ℝ)/W j := by
  rw [residueSmoothPMF, PMF.map_comp, residueSmoothIndexPMF]
  have hq : (modulus j.2 : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hmodulus j.2))
  have h := shiftedSmoothProductPMF_coordinate_cap (residueProfileCenter residue modulus)
    (residueProfileWidth modulus W) (residueProfileWidth_pos modulus W hmodulus hW) hZ j
    (integerArrayLinearForm c ∘ residueLatticeArray residue modulus)
    (integerArrayLinearForm_pivot_injective c residue (fun d => (modulus d.2 : ℤ)) j hc hq)
    hscale y
  simpa only [residueProfileWidth, div_div_eq_mul_div] using h

theorem selectedResidueSmoothPMF_linear_cap {K I : Type*} [Fintype K] [Fintype I]
    (c : K × I → ℤ) (modulus : I → ℕ) (hmodulus : ∀ i, 0 < modulus i)
    (T : Finset (ColumnResiduePattern K I modulus)) (hT : T.Nonempty)
    (W : K × I → ℝ) (hW : ∀ z, 0 < W z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z)
    (hscale : ∀ z, 8*(probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth modulus W z)
    (j : K × I) (hc : c j ≠ 0) (y : ℤ) :
    ((selectedResidueSmoothPMF modulus T W hW hZ).map (integerArrayLinearForm c) y).toReal ≤
      2*(modulus j.2 : ℝ)/W j := by
  have hcell (r : T) : 0 < shiftedSmoothProductMass
      (residueProfileCenter (columnResidueRepresentative modulus r.val) modulus)
      (residueProfileWidth modulus W) := shiftedSmoothProductMass_pos_of_scales _ _ hscale
  obtain ⟨_, h⟩ := selectedResidueSmoothPMF_bound_of_cells (ε := 2*(modulus j.2 : ℝ)/W j)
    modulus hmodulus T hT W hW hcell
    (fun z => if integerArrayLinearForm c z = y then (1 : ℂ) else 0)
    (by
      intro r
      exact (pmf_point_indicator_norm _ (integerArrayLinearForm c) y).trans_le
        (residueSmoothPMF_linear_cap c (columnResidueRepresentative modulus r.val)
          modulus hmodulus W hW (hcell r) j hc (hscale j) y))
  exact (pmf_point_indicator_norm _ (integerArrayLinearForm c) y).symm.trans_le h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AnchoredMixtureBoxTail
noncomputable section
namespace OAI

section

namespace Erdos3

theorem pmf_translate_apply {A : Type*} [AddCommGroup A]
    (p : PMF A) (anchor x : A) :
    p.map (fun y => anchor + y) x = p (x - anchor) := by
  have h := pmf_map_injective_at p (fun y => anchor + y)
    (fun _ _ h => add_left_cancel h) (x - anchor)
  have he : anchor + (x - anchor) = x := by abel
  simpa only [he] using h

noncomputable def translatedSelectedResidueDensityPMF {K I : Type*}
    [Fintype K] [Fintype I]
    (anchor : K × I → ℤ)
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x)
    (D : (K × I → ℤ) → ℝ) (hD0 : ∀ x, 0 ≤ D x)
    (hD : 0 < selectedResidueDensityMass modulus G V (fun x => D (anchor + x))) :
    PMF (K × I → ℤ) :=
  (selectedResidueDensityPMF modulus G V hV hZ (fun x => D (anchor + x))
    (fun _ => hD0 _) hD).map (fun x => anchor + x)

theorem translatedSelectedResidueDensityPMF_toReal {K I : Type*}
    [Fintype K] [Fintype I]
    (anchor : K × I → ℤ)
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x)
    (D : (K × I → ℤ) → ℝ) (hD0 : ∀ x, 0 ≤ D x)
    (hD : 0 < selectedResidueDensityMass modulus G V (fun x => D (anchor + x)))
    (x : K × I → ℤ) :
    (translatedSelectedResidueDensityPMF anchor modulus G V hV hZ D hD0 hD x).toReal =
      (selectedResidueSmoothPMF modulus G V hV hZ (x - anchor)).toReal * D x /
        selectedResidueDensityMass modulus G V (fun y => D (anchor + y)) := by
  have he : anchor + (x - anchor) = x := by abel
  simp only [translatedSelectedResidueDensityPMF, pmf_translate_apply,
    selectedResidueDensityPMF_toReal, he]

theorem translatedSelectedResidueDensityPMF_support {K I : Type*}
    [Fintype K] [Fintype I]
    (anchor : K × I → ℤ)
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x)
    (D : (K × I → ℤ) → ℝ) (hD0 : ∀ x, 0 ≤ D x)
    (hD : 0 < selectedResidueDensityMass modulus G V (fun x => D (anchor + x)))
    (x : K × I → ℤ)
    (hx : 0 < (translatedSelectedResidueDensityPMF anchor modulus G V hV hZ D hD0 hD x).toReal) :
    x - anchor ∈ rectangularWeightIndices 0 V 1 ∧
      columnResiduePattern modulus (x - anchor) ∈ G ∧ 0 < D x := by
  rw [translatedSelectedResidueDensityPMF_toReal] at hx
  have hmul := (lt_div_iff₀ hD).mp hx
  simp only [zero_mul] at hmul
  rcases mul_pos_iff.mp hmul with hpos | hneg
  · obtain ⟨href, hdensity⟩ := hpos
    refine ⟨?_, ?_, hdensity⟩
    · by_contra hn
      rw [selectedResidueSmoothPMF_toReal,
        selectedResidueSmoothWeight_zero_off modulus G V hV _ hn, zero_div] at href
      exact (lt_irrefl 0) href
    · by_contra hn
      simp only [selectedResidueSmoothPMF_toReal, selectedResidueSmoothWeight,
        hn, ite_false, zero_div] at href
      exact (lt_irrefl 0) href
  · exact False.elim ((not_lt_of_ge ENNReal.toReal_nonneg) hneg.1)

end Erdos3

end

section

namespace Erdos3

theorem translatedSelectedResidueDensityPMF_complex_mean {K I : Type*}
    [Fintype K] [Fintype I] (anchor : K × I → ℤ)
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x)
    (D : (K × I → ℤ) → ℝ) (hD0 : ∀ x, 0 ≤ D x)
    (hD : 0 < selectedResidueDensityMass modulus G V (fun x => D (anchor + x)))
    (φ : (K × I → ℤ) → ℂ) :
    (∑' y, ((translatedSelectedResidueDensityPMF anchor modulus G V hV hZ D hD0 hD y).toReal : ℂ) * φ y) =
      ∑' x, ((selectedResidueDensityPMF modulus G V hV hZ (fun z => D (anchor + z))
        (fun _ => hD0 _) hD x).toReal : ℂ) * φ (anchor + x) :=
  pmf_map_injective_expectation _ _ (fun _ _ h => add_left_cancel h) φ

end Erdos3

end

section

namespace Erdos3

theorem pmf_map_injective_real_expectation {X Y : Type*} (p : PMF X) (f : X → Y)
    (hf : Function.Injective f) (φ : Y → ℝ) :
    (∑' y, (p.map f y).toReal * φ y) = ∑' x, (p x).toReal * φ (f x) := by
  have hs : Function.support (fun y => (p.map f y).toReal * φ y) ⊆ Set.range f := by
    intro y hy
    by_contra hn
    have hz := pmf_map_zero_off_range p f y hn
    exact hy (by simp only [hz, ENNReal.toReal_zero, zero_mul])
  have he := hf.tsum_eq hs
  simpa only [pmf_map_injective_at p f hf] using he.symm

theorem translatedSelectedResidueDensityPMF_mean {K I : Type*}
    [Fintype K] [Fintype I] (anchor : K × I → ℤ)
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x)
    (D : (K × I → ℤ) → ℝ) (hD0 : ∀ x, 0 ≤ D x)
    (hD : 0 < selectedResidueDensityMass modulus G V (fun x => D (anchor + x)))
    (φ : (K × I → ℤ) → ℝ) :
    (∑' y, (translatedSelectedResidueDensityPMF anchor modulus G V hV hZ D hD0 hD y).toReal * φ y) =
      ∑' x, (selectedResidueDensityPMF modulus G V hV hZ (fun z => D (anchor + z))
        (fun _ => hD0 _) hD x).toReal * φ (anchor + x) :=
  pmf_map_injective_real_expectation _ _ (fun _ _ h => add_left_cancel h) φ

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {B K I : Type*} [Fintype K] [Fintype I]
variable (A : Finset B) (hA : A.Nonempty) (anchor : B → K × I → ℤ)
variable (modulus : I → ℕ) (T : Finset (ColumnResiduePattern K I modulus))
variable (W : K × I → ℝ) (hW : ∀ z, 0 < W z)
variable (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z)
variable (D : (K × I → ℤ) → ℝ) (hD0 : ∀ z, 0 ≤ D z)
variable (hD : ∀ a, 0 < selectedResidueDensityMass modulus T W (fun u => D (anchor a + u)))

noncomputable def selectedAnchoredMixture :
    FiniteProbabilityWeights (A × rectangularWeightIndices 0 W 1) :=
  (FiniteProbabilityWeights.uniformFinset A hA).joint (fun a =>
    selectedResidueTiltedFiniteLaw modulus T W hW hZ (fun u => D (anchor a.val + u))
      (fun _ => hD0 _) (hD a.val))

theorem selectedAnchoredMixture_mean (f : B → (K × I → ℤ) → ℝ) :
    (selectedAnchoredMixture A hA anchor modulus T W hW hZ D hD0 hD).mean
      (fun z => f z.1.val (anchor z.1.val + z.2.val)) =
    𝔼 a ∈ A, ∑' z, (translatedSelectedResidueDensityPMF (anchor a) modulus T W hW hZ
      D hD0 (hD a) z).toReal * f a z := by
  rw [selectedAnchoredMixture, FiniteProbabilityWeights.joint_mean]
  have he (a : B) := selectedResidueTiltedFiniteLaw_mean modulus T W hW hZ
    (fun u => D (anchor a + u)) (fun _ => hD0 _) (hD a) (fun u => f a (anchor a + u))
  change (FiniteProbabilityWeights.uniformFinset A hA).mean
    (fun a => (selectedResidueTiltedFiniteLaw modulus T W hW hZ
      (fun u => D (anchor a.val + u)) (fun _ => hD0 _) (hD a.val)).mean
        (fun u => f a.val (anchor a.val + u.val))) = _
  simp_rw [he]
  rw [FiniteProbabilityWeights.uniformFinset_mean A hA (fun a =>
    ∑' z, (selectedResidueDensityPMF modulus T W hW hZ
      (fun u => D (anchor a + u)) (fun _ => hD0 _) (hD a) z).toReal * f a (anchor a + z))]
  apply Finset.expect_congr rfl
  intro a _
  exact (translatedSelectedResidueDensityPMF_mean (anchor a) modulus T W hW hZ
    D hD0 (hD a) (f a)).symm

theorem selectedAnchoredMixture_weight (z : A × rectangularWeightIndices 0 W 1) :
    (selectedAnchoredMixture A hA anchor modulus T W hW hZ D hD0 hD).weight z =
      (A.card : ℝ)⁻¹ * (translatedSelectedResidueDensityPMF (anchor z.1.val)
        modulus T W hW hZ D hD0 (hD z.1.val) (anchor z.1.val + z.2.val)).toReal := by
  rw [translatedSelectedResidueDensityPMF_toReal]
  have he : anchor z.1.val + z.2.val - anchor z.1.val = z.2.val := by abel
  rw [he]
  change (FiniteProbabilityWeights.uniformFinset A hA).weight z.1 *
    (selectedResidueTiltedFiniteLaw modulus T W hW hZ
      (fun u => D (anchor z.1.val + u)) (fun _ => hD0 _) (hD z.1.val)).weight z.2 = _
  rw [selectedResidueTiltedFiniteLaw, FiniteProbabilityWeights.reweightPositive_weight,
    selectedResidueFiniteLaw_densityMass modulus T W hW hZ (fun u => D (anchor z.1.val + u))]
  simp only [
    FiniteProbabilityWeights.uniformFinset, FiniteProbabilityWeights.uniform,
    Fintype.card_coe,
    selectedResidueFiniteLaw, finiteSupportProbability, selectedResidueSmoothPMF_toReal]

theorem selectedAnchoredMixture_pos_iff (z : A × rectangularWeightIndices 0 W 1) :
    0 < (selectedAnchoredMixture A hA anchor modulus T W hW hZ D hD0 hD).weight z ↔
      0 < (translatedSelectedResidueDensityPMF (anchor z.1.val)
        modulus T W hW hZ D hD0 (hD z.1.val) (anchor z.1.val + z.2.val)).toReal := by
  rw [selectedAnchoredMixture_weight]
  have hc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  exact mul_pos_iff_of_pos_left (inv_pos.mpr hc)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem selectedResidueTiltedFiniteLaw_complexMean {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (T : Finset (ColumnResiduePattern K I modulus))
    (W : K × I → ℝ) (hW : ∀ z, 0 < W z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z)
    (D : (K × I → ℤ) → ℝ) (hD0 : ∀ z, 0 ≤ D z)
    (hD : 0 < selectedResidueDensityMass modulus T W D) (f : (K × I → ℤ) → ℂ) :
    (selectedResidueTiltedFiniteLaw modulus T W hW hZ D hD0 hD).complexMean (fun z => f z.val) =
      ∑' z, ((selectedResidueDensityPMF modulus T W hW hZ D hD0 hD z).toReal : ℂ) * f z := by
  rw [selectedResidueTiltedFiniteLaw, FiniteProbabilityWeights.reweightPositive_complexMean,
    selectedResidueDensityPMF_complexMean,
    selectedResidueFiniteLaw_densityMass modulus T W hW hZ D,
    selectedResidueFiniteLaw_complexMean modulus T W hW hZ (fun z => (D z : ℂ) * f z)]

theorem selectedAnchoredMixture_complexMean {B K I : Type*} [Fintype K] [Fintype I]
    (A : Finset B) (hA : A.Nonempty) (anchor : B → K × I → ℤ)
    (modulus : I → ℕ) (T : Finset (ColumnResiduePattern K I modulus))
    (W : K × I → ℝ) (hW : ∀ z, 0 < W z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z)
    (D : (K × I → ℤ) → ℝ) (hD0 : ∀ z, 0 ≤ D z)
    (hD : ∀ a, 0 < selectedResidueDensityMass modulus T W (fun u => D (anchor a + u)))
    (f : B → (K × I → ℤ) → ℂ) :
    (selectedAnchoredMixture A hA anchor modulus T W hW hZ D hD0 hD).complexMean
      (fun z => f z.1.val (anchor z.1.val + z.2.val)) =
      𝔼 a ∈ A, ∑' z, ((translatedSelectedResidueDensityPMF (anchor a) modulus T W hW hZ
        D hD0 (hD a) z).toReal : ℂ) * f a z := by
  rw [selectedAnchoredMixture, FiniteProbabilityWeights.joint_complexMean]
  have he (a : B) := selectedResidueTiltedFiniteLaw_complexMean modulus T W hW hZ
    (fun u => D (anchor a + u)) (fun _ => hD0 _) (hD a) (fun u => f a (anchor a + u))
  change (FiniteProbabilityWeights.uniformFinset A hA).complexMean
    (fun a => (selectedResidueTiltedFiniteLaw modulus T W hW hZ
      (fun u => D (anchor a.val + u)) (fun _ => hD0 _) (hD a.val)).complexMean
        (fun u => f a.val (anchor a.val + u.val))) = _
  simp_rw [he]
  rw [FiniteProbabilityWeights.uniformFinset_complexMean A hA (fun a =>
    ∑' z, ((selectedResidueDensityPMF modulus T W hW hZ
      (fun u => D (anchor a + u)) (fun _ => hD0 _) (hD a) z).toReal : ℂ) * f a (anchor a + z))]
  apply Finset.expect_congr rfl
  intro a _
  exact (translatedSelectedResidueDensityPMF_complex_mean (anchor a) modulus T W hW hZ
    D hD0 (hD a) (f a)).symm

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

theorem translatedSelectedResidueDensityPMF_integrable_test {C K I : Type*}
    [MeasurableSpace C] [Fintype K] [Fintype I]
    (μ : Measure C) [IsFiniteMeasure μ] (anchor : K × I → ℤ)
    (modulus : I → ℕ) (T : Finset (ColumnResiduePattern K I modulus))
    (W : K × I → ℝ) (hW : ∀ z, 0 < W z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z)
    (D : C → (K × I → ℤ) → ℝ) (hDm : ∀ z, Measurable (fun c => D c z))
    (hD0 : ∀ c z, 0 ≤ D c z)
    (hD : ∀ c, 0 < selectedResidueDensityMass modulus T W (fun u => D c (anchor + u)))
    (f : (K × I → ℤ) → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1) :
    Integrable (fun c => ∑' z, ((translatedSelectedResidueDensityPMF anchor modulus T W hW hZ
      (D c) (hD0 c) (hD c) z).toReal : ℂ) * f z) μ := by
  simp_rw [translatedSelectedResidueDensityPMF_complex_mean,
    selectedResidueDensityPMF_normalizedDensityTest]
  apply (selectedResidueFiniteLaw modulus T W hW hZ).normalizedDensityTest_integrable μ
    (fun c u => D c (anchor + u.val)) (fun u => hDm _) (fun c u => hD0 c _)
  · intro c
    rw [selectedResidueFiniteLaw_densityMass modulus T W hW hZ (fun u => D c (anchor + u))]
    exact hD c
  · exact fun u => hf _

theorem integral_selectedAnchoredMixture_complexMean {B C K I : Type*}
    [MeasurableSpace C] [Fintype K] [Fintype I]
    (μ : Measure C) [IsFiniteMeasure μ] (A : Finset B) (hA : A.Nonempty)
    (anchor : B → K × I → ℤ) (modulus : I → ℕ)
    (T : Finset (ColumnResiduePattern K I modulus)) (W : K × I → ℝ) (hW : ∀ z, 0 < W z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z)
    (D : C → (K × I → ℤ) → ℝ) (hDm : ∀ z, Measurable (fun c => D c z))
    (hD0 : ∀ c z, 0 ≤ D c z)
    (hD : ∀ a c, 0 < selectedResidueDensityMass modulus T W (fun u => D c (anchor a + u)))
    (f : B → (K × I → ℤ) → ℂ) (hf : ∀ a z, ‖f a z‖ ≤ 1) :
    (∫ c, (selectedAnchoredMixture A hA anchor modulus T W hW hZ (D c) (hD0 c)
      (fun a => hD a c)).complexMean (fun z => f z.1.val (anchor z.1.val + z.2.val)) ∂μ) =
      𝔼 a ∈ A, ∫ c, ∑' z, ((translatedSelectedResidueDensityPMF (anchor a) modulus T W hW hZ
        (D c) (hD0 c) (hD a c) z).toReal : ℂ) * f a z ∂μ := by
  let g := fun c a => ∑' z, ((translatedSelectedResidueDensityPMF (anchor a) modulus T W hW hZ
    (D c) (hD0 c) (hD a c) z).toReal : ℂ) * f a z
  have he (c : C) :
      (selectedAnchoredMixture A hA anchor modulus T W hW hZ (D c) (hD0 c)
        (fun a => hD a c)).complexMean (fun z => f z.1.val (anchor z.1.val + z.2.val)) =
      (FiniteProbabilityWeights.uniformFinset A hA).complexMean (fun a => g c a.val) := by
    rw [selectedAnchoredMixture_complexMean, FiniteProbabilityWeights.uniformFinset_complexMean A hA (g c)]
  simp_rw [he]
  rw [FiniteProbabilityWeights.integral_complexMean]
  · exact FiniteProbabilityWeights.uniformFinset_complexMean A hA (fun a => ∫ c, g c a ∂μ)
  · intro a
    exact translatedSelectedResidueDensityPMF_integrable_test μ (anchor a.val) modulus T W hW hZ
      D hDm hD0 (hD a.val) (f a.val) (hf a.val)

end Erdos3

end

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators Classical

variable {B K I : Type*} [Fintype K] [Fintype I]
variable (A : Finset B) (hA : A.Nonempty) (anchor : B → Option K × I → ℤ)
variable (modulus : I → ℕ) (T : Finset (ColumnResiduePattern (Option K) I modulus))
variable (W : Option K × I → ℝ) (hW : ∀ z, 0 < W z)
variable (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z)
variable (D : (Option K × I → ℤ) → ℝ) (hD0 : ∀ z, 0 ≤ D z)
variable (hD : ∀ a, 0 < selectedResidueDensityMass modulus T W (fun u => D (anchor a + u)))
variable (root : K → ℤ) (Q : Finset (I → ℤ)) (hQ : Q.Nonempty) {C ε : ℝ}
variable (hdom : ∀ φ : (I → ℝ) → ℝ, (∀ v, φ v ∈ Set.Icc (0 : ℝ) 1) →
  (𝔼 a ∈ A, ∑' z, (translatedSelectedResidueDensityPMF (anchor a)
    modulus T W hW hZ D hD0 (hD a) z).toReal * φ (physicalAffineSite root z)) ≤
    C * (𝔼 x ∈ Q, φ (fun i => (x i : ℝ))) + ε)

include hdom in
theorem selectedAnchoredMixture_physical_excess_le {Y : Type*} [Fintype Y] (F : (I → ℝ) → Y) :
    ((FiniteProbabilityWeights.uniformFinset Q hQ).fiberLaw
      (fun x => F (fun i => (x.val i : ℝ)))).excessMass
      ((selectedAnchoredMixture A hA anchor modulus T W hW hZ D hD0 hD).fiberLaw
        (fun z => F (physicalAffineSite root (anchor z.1.val + z.2.val)))) C ≤ ε := by
  apply FiniteProbabilityWeights.excessMass_le_of_mass_le
  intro S
  rw [FiniteProbabilityWeights.fiberLaw_mass_indicator, FiniteProbabilityWeights.fiberLaw_mass_indicator,
    selectedAnchoredMixture_mean A hA anchor modulus T W hW hZ D hD0 hD
      (fun _ z => if F (physicalAffineSite root z) ∈ S then 1 else 0),
    FiniteProbabilityWeights.uniformFinset_mean Q hQ
      (fun x => if F (fun i => (x i : ℝ)) ∈ S then 1 else 0)]
  apply hdom (fun v => if F v ∈ S then 1 else 0)
  intro v
  split_ifs <;> constructor <;> norm_num

include hdom in
theorem selectedAnchoredMixture_physical_tail_le {Y : Type*} [Fintype Y] (F : (I → ℝ) → Y) :
    let p := (FiniteProbabilityWeights.uniformFinset Q hQ).fiberLaw
      (fun x => F (fun i => (x.val i : ℝ)))
    let q := (selectedAnchoredMixture A hA anchor modulus T W hW hZ D hD0 hD).fiberLaw
      (fun z => F (physicalAffineSite root (anchor z.1.val + z.2.val)))
    q.mass (Finset.univ.filter (fun y => 2*C*p.weight y < q.weight y)) ≤ 2*ε :=
  FiniteProbabilityWeights.mass_above_double_cap_le_of_excess _ _
    (selectedAnchoredMixture_physical_excess_le A hA anchor modulus T W hW hZ D hD0 hD
      root Q hQ hdom F)

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators Classical

theorem selectedAnchoredMixture_integer_box_excess_tail {B K I : Type*}
    [Fintype K] [Fintype I] [DecidableEq I]
    (A : Finset B) (hA : A.Nonempty) (anchor : B → Option K × I → ℤ)
    (modulus : I → ℕ) (T : Finset (ColumnResiduePattern (Option K) I modulus))
    (W : Option K × I → ℝ) (hW : ∀ z, 0 < W z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z)
    (D : (Option K × I → ℤ) → ℝ) (hD0 : ∀ z, 0 ≤ D z)
    (hD : ∀ a, 0 < selectedResidueDensityMass modulus T W (fun u => D (anchor a + u)))
    (root : K → ℤ) (N : I → ℕ) (hN : (integerBox N).Nonempty) {C ε : ℝ}
    (hdom : ∀ φ : (I → ℝ) → ℝ, (∀ v, φ v ∈ Set.Icc (0 : ℝ) 1) →
      (𝔼 a ∈ A, ∑' z, (translatedSelectedResidueDensityPMF (anchor a)
        modulus T W hW hZ D hD0 (hD a) z).toReal * φ (physicalAffineSite root z)) ≤
        C * (𝔼 x ∈ integerBox N, φ (fun i => (x i : ℝ))) + ε) :
    let q := (selectedAnchoredMixture A hA anchor modulus T W hW hZ D hD0 hD).fiberLaw
      (fun z => integerBoxObservation N hN (physicalAffineSite root (anchor z.1.val + z.2.val)))
    (FiniteProbabilityWeights.uniformFinset (integerBox N) hN).excessMass q C ≤ ε ∧
      q.mass (Finset.univ.filter (fun x => 2*C/(integerBox N).card < q.weight x)) ≤ 2*ε := by
  have he := selectedAnchoredMixture_physical_excess_le A hA anchor modulus T W hW hZ
    D hD0 hD root (integerBox N) hN hdom (integerBoxObservation N hN)
  rw [integerBoxObservation_reference] at he
  refine ⟨he, ?_⟩
  have ht := FiniteProbabilityWeights.mass_above_double_cap_le_of_excess _ _ he
  simpa only [FiniteProbabilityWeights.uniformFinset_weight, div_eq_mul_inv] using ht

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.SelectedCollisionBudget
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def selectedCollisionLog (m : ℕ) (P : ℝ) : ℝ :=
  selectedDensityLog m P + 2*P*(P+5) + spatialSamplingBudget P + 2*P + 4

theorem exists_selectedCollisionLog_bound (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ P : ℝ, 0 ≤ P → selectedCollisionLog m P ≤ (P+A)^A := by
  let a := VectorPolynomial.selectedFourierExponent m
  let q : Polynomial ℕ := (Polynomial.X + Polynomial.C a)^a + 1 +
    2*Polynomial.X*(Polynomial.X+5) + (4*Polynomial.X+128) + 2*Polynomial.X + 4
  obtain ⟨A, hA, hbound⟩ := exists_natPolynomial_eval_budget q
  refine ⟨A, hA, ?_⟩
  intro P hP
  simpa [q, a, selectedCollisionLog, selectedDensityLog, spatialSamplingBudget,
    Polynomial.eval₂_pow] using hbound P hP

theorem collision_error_of_exp_size (m : ℕ) {P C q ρ δ N : ℝ}
    (hC0 : 0 ≤ C) (hq0 : 0 ≤ q) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hC : C ≤ Real.exp (P*(P+5))) (hq : q ≤ Real.exp P)
    (hρP : 1/ρ ≤ Real.exp (spatialSamplingBudget P)) (hδP : δ⁻¹ ≤ Real.exp P)
    (hN : Real.exp (selectedCollisionLog m P) ≤ N) :
    2*Real.exp (selectedDensityLog m P)*(C^2*(2*q/(ρ*N))) ≤ δ := by
  have hN0 : 0 < N := (Real.exp_pos _).trans_le hN
  have h4 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hmain : (4*Real.exp (selectedDensityLog m P)*C^2*q*(1/ρ))/δ ≤ N := by
    calc
      _ = 4*Real.exp (selectedDensityLog m P)*C^2*q*(1/ρ)*δ⁻¹ := div_eq_mul_inv _ _
      _ ≤ Real.exp 4*Real.exp (selectedDensityLog m P)*
          (Real.exp (P*(P+5)))^2*Real.exp P*
          Real.exp (spatialSamplingBudget P)*Real.exp P := by gcongr
      _ = Real.exp (selectedCollisionLog m P) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
          ← Real.exp_add, ← Real.exp_add]
        congr 1
        unfold selectedCollisionLog
        norm_num
        ring
      _ ≤ N := hN
  have hnum := (div_le_iff₀ hδ).mp hmain
  calc
    _ = (4*Real.exp (selectedDensityLog m P)*C^2*q*(1/ρ))/N := by ring
    _ ≤ δ := (div_le_iff₀ hN0).mpr (by simpa only [mul_comm N δ] using hnum)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.CoefficientDeckDensityLawCongruence
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped ENNReal

theorem pmf_realDensity_uniform {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (p : PMF X) :
    p.toMeasure = realDensityMeasure (PMF.uniformOnFinite X).toMeasure
      (fun x => (Fintype.card X : ℝ) * (p x).toReal) := by
  apply Measure.ext_of_singleton
  intro x
  rw [realDensityMeasure, withDensity_apply _ (measurableSet_singleton x), lintegral_singleton]
  rw [p.toMeasure_apply_singleton x (measurableSet_singleton x),
    (PMF.uniformOnFinite X).toMeasure_apply_singleton x (measurableSet_singleton x)]
  simp only [PMF.uniformOnFinite_apply,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_toReal (p.apply_ne_top x)]
  have hc : (Fintype.card X : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mul_right_comm, ENNReal.mul_inv_cancel hc (by simp), one_mul]

theorem realDensityMeasure_prod_right {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν] (f : Y → ℝ) (hf : Measurable f) :
    μ.prod (realDensityMeasure ν f) = realDensityMeasure (μ.prod ν) (fun p => f p.2) := by
  unfold realDensityMeasure
  exact prod_withDensity_right hf.ennreal_ofReal

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical

variable {α K : Type*} [DecidableEq α] [Fintype K]
variable {m : ℕ} {O B : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, Fintype (B j)]
variable (root : K → ℤ) (A : Matrix α K ℤ) (rows : ∀ j, O j → Finset α)

noncomputable def coefficientDeckJetDensity (d : ℕ) [NeZero d]
    (r : ∀ j, O j → B j → ZMod d) : ℝ :=
  (Fintype.card (∀ j, O j → B j → ZMod d) : ℝ) *
    (((PMF.uniformOnFinite (CoefficientDeckResidues (K := K) B d)).map
      (coefficientDeckJetMap root A rows d)) r).toReal

theorem coefficientDeckJetDensity_nonneg (d : ℕ) [NeZero d]
    (r : ∀ j, O j → B j → ZMod d) : 0 ≤ coefficientDeckJetDensity root A rows d r :=
  mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg

theorem coefficientDeckJetDensity_le_card (d : ℕ) [NeZero d]
    (r : ∀ j, O j → B j → ZMod d) :
    coefficientDeckJetDensity root A rows d r ≤ Fintype.card (∀ j, O j → B j → ZMod d) := by
  let p := (PMF.uniformOnFinite (CoefficientDeckResidues (K := K) B d)).map
    (coefficientDeckJetMap root A rows d)
  have hp : (p r).toReal ≤ 1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one r)
  exact (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)).trans_eq (mul_one _)

theorem coefficientDeckJetDensity_law (d : ℕ) [NeZero d] :
    ((PMF.uniformOnFinite (CoefficientDeckResidues (K := K) B d)).map
      (coefficientDeckJetMap root A rows d)).toMeasure =
    realDensityMeasure (PMF.uniformOnFinite (∀ j, O j → B j → ZMod d)).toMeasure
      (coefficientDeckJetDensity root A rows d) :=
  pmf_realDensity_uniform _

theorem coefficientDeckJetDensity_probability (d : ℕ) [NeZero d] :
    IsProbabilityMeasure (realDensityMeasure
      (PMF.uniformOnFinite (∀ j, O j → B j → ZMod d)).toMeasure
      (coefficientDeckJetDensity root A rows d)) := by
  rw [← coefficientDeckJetDensity_law]
  infer_instance

theorem coefficientDeckJetDensity_mask (d : ℕ) [NeZero d]
    (hperiod : ∀ j, integerScalarLattice (O j) (d : ℤ) ≤
      (boundedCoefficientJetMatrix root A (j.val + 1) (rows j)).mulVecLin.range)
    (v : ∀ j, O j → B j → ℤ) :
    coefficientDeckJetDensity root A rows d (fun j t i => (v j t i : ZMod d)) =
      ∏ j, ∏ i, coefficientImageMultiplier
        (boundedCoefficientJetMatrix root A (j.val + 1) (rows j)) (fun t => v j t i) := by
  have hc : (Fintype.card (∀ j, O j → B j → ZMod d) : ℝ) =
      ∏ j, ∏ _i : B j, (d : ℝ) ^ Fintype.card (O j) := by
    simp only [Fintype.card_pi, ZMod.card, Nat.cast_prod, Nat.cast_pow,
      Finset.prod_const, Finset.card_univ]
    apply Finset.prod_congr rfl
    intro j _
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have hz : (∏ j, ∏ _i : B j, (d : ℝ) ^ Fintype.card (O j)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact pow_ne_zero _ (by exact_mod_cast NeZero.ne d)
  rw [coefficientDeckJetDensity, coefficientDeckJetMap_joint_mask root A rows d hperiod v, hc]
  simp_rw [Finset.prod_div_distrib]
  field_simp

theorem coefficientDeckJetDensity_commonPeriod [Fintype α] (a : ℕ) [NeZero a]
    (hperiod : integerScalarLattice α (a : ℤ) ≤ A.mulVecLin.range)
    (s : ℕ) (hs : m ≤ s) (hinj : ∀ j, Function.Injective (rows j))
    (hdegree : ∀ j t, (rows j t).card ≤ j.val + 1) (v : ∀ j, O j → B j → ℤ) :
    coefficientDeckJetDensity root A rows (a ^ s) (fun j t i => (v j t i : ZMod (a ^ s))) =
      ∏ j, ∏ i, coefficientImageMultiplier
        (boundedDegreeIntegerJetMatrix root A (j.val + 1) (rows j)) (fun t => v j t i) := by
  have hp (j : Fin m) : integerScalarLattice (O j) ((a ^ s : ℕ) : ℤ) ≤
      (boundedCoefficientJetMatrix root A (j.val + 1) (rows j)).mulVecLin.range := by
    rw [boundedCoefficientJetMatrix_range, Nat.cast_pow]
    exact boundedDegreeIntegerJetMatrix_common_period root A (a : ℤ) hperiod s (j.val + 1)
      ((Nat.succ_le_of_lt j.isLt).trans hs) (rows j) (hinj j) (hdegree j)
  simpa only [boundedCoefficientJetMatrix_multiplier] using
    coefficientDeckJetDensity_mask root A rows (a ^ s) hp v

theorem coefficientDeckJetDensity_retained_law {X : Type*} [MeasurableSpace X]
    (ρ : Measure X) [SFinite ρ] (d : ℕ) [NeZero d] :
    (ρ.prod (PMF.uniformOnFinite (CoefficientDeckResidues (K := K) B d)).toMeasure).map
      (fun p => (p.1, coefficientDeckJetMap root A rows d p.2)) =
    realDensityMeasure (ρ.prod (PMF.uniformOnFinite (∀ j, O j → B j → ZMod d)).toMeasure)
      (fun p => coefficientDeckJetDensity root A rows d p.2) := by
  rw [coefficientDeckJetMap_independent_source, coefficientDeckJetDensity_law,
    realDensityMeasure_prod_right _ _ _ (measurable_of_finite _)]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped Classical

variable {α K : Type*} [DecidableEq α] [Fintype K]
variable {m : ℕ} {O B : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, Fintype (B j)]

theorem coefficientDeckJetDensity_eq_of_law
    (root root₀ : K → ℤ) (A A₀ : Matrix α K ℤ) (rows : ∀ j, O j → Finset α)
    (d : ℕ) [NeZero d]
    (he : (PMF.uniformOnFinite (CoefficientDeckResidues (K := K) B d)).map
      (coefficientDeckJetMap root A rows d) =
      (PMF.uniformOnFinite (CoefficientDeckResidues (K := K) B d)).map
        (coefficientDeckJetMap root₀ A₀ rows d)) (z : ∀ j, O j → B j → ZMod d) :
    coefficientDeckJetDensity root A rows d z = coefficientDeckJetDensity root₀ A₀ rows d z := by
  exact congrArg (fun p : PMF (∀ j, O j → B j → ZMod d) =>
    (Fintype.card (∀ j, O j → B j → ZMod d) : ℝ) * (p z).toReal) he

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.QuantitativeNoninjectivity
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

noncomputable def noninjectivityIndicator {J Y : Type*} (f : J → Y) : ℝ :=
  if Function.Injective f then 0 else 1

theorem noninjectivityIndicator_nonneg {J Y : Type*} (f : J → Y) :
    0 ≤ noninjectivityIndicator f := by
  unfold noninjectivityIndicator
  split_ifs <;> norm_num

theorem noninjectivityIndicator_postcompose {J Y Z : Type*} (f : J → Y) (g : Y → Z)
    (hg : Function.Injective g) :
    noninjectivityIndicator (fun j => g (f j)) = noninjectivityIndicator f := by
  have hi : Function.Injective (fun j => g (f j)) ↔ Function.Injective f :=
    ⟨fun h _ _ he => h (congrArg g he), fun h => hg.comp h⟩
  simp only [noninjectivityIndicator, hi]

theorem noninjectivityIndicator_le_pairs {J Y : Type*} [Fintype J] [DecidableEq J]
    [DecidableEq Y] (f : J → Y) :
    noninjectivityIndicator f ≤ ∑ j, ∑ k, if j = k then 0 else if f j = f k then (1 : ℝ) else 0 := by
  have hn (j k : J) : 0 ≤ (if j = k then 0 else if f j = f k then (1 : ℝ) else 0) := by
    split_ifs <;> norm_num
  by_cases hf : Function.Injective f
  · simp only [noninjectivityIndicator, ite_eq_left hf]
    exact Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun k _ => hn j k))
  · have hpair : ∃ j k, j ≠ k ∧ f j = f k := by
      by_contra h
      apply hf
      intro j k he
      by_contra hne
      exact h ⟨j,k,hne,he⟩
    obtain ⟨j,k,hjk,he⟩ := hpair
    simp only [noninjectivityIndicator, ite_eq_right hf]
    calc
      (1 : ℝ) = (if j = k then 0 else if f j = f k then 1 else 0) := by simp [hjk,he]
      _ ≤ ∑ l, if j = l then 0 else if f j = f l then (1 : ℝ) else 0 :=
        Finset.single_le_sum (fun l _ => hn j l) (Finset.mem_univ k)
      _ ≤ _ := Finset.single_le_sum
        (fun l _ => Finset.sum_nonneg (fun k _ => hn l k)) (Finset.mem_univ j)

namespace FiniteProbabilityWeights

theorem mean_fintype_sum {Ω J : Type*} [Fintype Ω] [Fintype J]
    (p : FiniteProbabilityWeights Ω) (f : J → Ω → ℝ) :
    p.mean (fun x => ∑ j, f j x) = ∑ j, p.mean (f j) := by
  simp only [mean, Finset.mul_sum]
  exact Finset.sum_comm

theorem noninjectivity_le {Ω J Y : Type*} [Fintype Ω] [Fintype J] [DecidableEq J]
    [DecidableEq Y] (p : FiniteProbabilityWeights Ω) (F : Ω → J → Y)
    {C : ℝ} (hC : 0 ≤ C)
    (hp : ∀ j k, j ≠ k → p.mean (fun x => if F x j = F x k then 1 else 0) ≤ C) :
    p.mean (fun x => noninjectivityIndicator (F x)) ≤ (Fintype.card J : ℝ)^2*C := by
  have hm := p.mean_mono (fun x => noninjectivityIndicator_le_pairs (F x))
  simp_rw [mean_fintype_sum] at hm
  refine hm.trans ?_
  calc
    _ ≤ ∑ _j : J, ∑ _k : J, C := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro k _
      by_cases he : j = k
      · simpa only [ite_eq_left he, mean_const] using hC
      · simpa only [ite_eq_right he] using hp j k he
    _ = _ := by simp [pow_two, mul_assoc]

theorem reweightPositive_noninjectivity_le {Ω J Y : Type*} [Fintype Ω] [Fintype J]
    [DecidableEq J] [DecidableEq Y] (p : FiniteProbabilityWeights Ω) (F : Ω → J → Y)
    (D : Ω → ℝ) (hD0 : ∀ x, 0 ≤ D x) (hD : 0 < p.mean D)
    {M C : ℝ} (hM : 0 ≤ M) (hcap : ∀ x, D x ≤ M) (hlower : 1/2 ≤ p.mean D)
    (hC : 0 ≤ C)
    (hp : ∀ j k, j ≠ k → p.mean (fun x => if F x j = F x k then 1 else 0) ≤ C) :
    (p.reweightPositive D hD0 hD).mean (fun x => noninjectivityIndicator (F x)) ≤
      2*M*((Fintype.card J : ℝ)^2*C) := by
  have hb : p.mean (fun x => D x * noninjectivityIndicator (F x)) ≤
      M * p.mean (fun x => noninjectivityIndicator (F x)) := by
    rw [← mean_const_mul]
    exact p.mean_mono (fun x => mul_le_mul_of_nonneg_right (hcap x) (noninjectivityIndicator_nonneg _))
  have ht := p.reweightPositive_test_le D hD0 hD (fun x => noninjectivityIndicator (F x))
    (fun x => noninjectivityIndicator_nonneg _) (a := 1/2) (ε := 0) (by norm_num) hlower
    (by simpa only [add_zero] using hb)
  have hpair := p.noninjectivity_le F hC hp
  have hmul := mul_le_mul_of_nonneg_left hpair (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hM)
  exact (ht.trans_eq (by ring)).trans hmul

end FiniteProbabilityWeights
end Erdos3

end

section

namespace Erdos3.BooleanCubeKernel

def jointIntegerPhysicalSite {K I : Type*} [Fintype K] (root : K → ℤ)
    (z : (I → ℤ) × (Option K × I → ℤ)) : I → ℤ :=
  z.1 + integerPhysicalSite root z.2

theorem jointIntegerPhysicalSite_cast {K I : Type*} [Fintype K]
    (root : K → ℤ) (z : (I → ℤ) × (Option K × I → ℤ)) :
    (fun i => (jointIntegerPhysicalSite root z i : ℝ)) =
      (fun i => (z.1 i : ℝ)) + physicalAffineSite root z.2 := by
  funext i
  simp only [jointIntegerPhysicalSite, Pi.add_apply, Int.cast_add,
    integerPhysicalSite_cast_apply]

theorem jointIntegerPhysicalSite_mem_box {K I : Type*}
    [Fintype K] [Fintype I] [DecidableEq I]
    (root : K → ℤ) (N R : I → ℕ) (hR : ∀ i, 2 * R i ≤ N i)
    (W : Option K × I → ℝ) (hwidth : ∀ i, physicalSiteWidth root W i ≤ (R i : ℝ))
    (z : trimmedIntegerBox N R × rectangularWeightIndices 0 W 1) :
    jointIntegerPhysicalSite root (z.1.val, z.2.val) ∈ integerBox N := by
  apply trimmedIntegerBox_add_mem N R hR z.1.property
  intro i
  have h := (integerPhysicalSite_abs_bound root W z.2.val
    (rectangularWeightIndices_zero_bound W z.2.property) i).trans (hwidth i)
  exact_mod_cast h

theorem noninjectivityIndicator_joint {K I S : Type*} [Fintype K]
    (site : S → K → ℤ) (z : (I → ℤ) × (Option K × I → ℤ)) :
    noninjectivityIndicator (fun s => jointIntegerPhysicalSite (site s) z) =
      noninjectivityIndicator (fun s => integerPhysicalSite (site s) z.2) :=
  noninjectivityIndicator_postcompose _ (fun x => z.1 + x)
    (fun _ _ h => add_left_cancel h)

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators Classical

def rowDifferenceCoefficients {K I : Type*} [DecidableEq I]
    (r s : K → ℤ) (i : I) (z : Option K × I) : ℤ :=
  if z.2 = i then z.1.elim 0 (fun k => r k - s k) else 0

theorem rowDifferenceCoefficients_linear {K I : Type*} [Fintype K] [Fintype I] [DecidableEq I]
    (r s : K → ℤ) (i : I) (z : Option K × I → ℤ) :
    integerArrayLinearForm (rowDifferenceCoefficients r s i) z =
      integerPhysicalSite r z i - integerPhysicalSite s z i := by
  have he : integerArrayLinearForm (rowDifferenceCoefficients r s i) z =
      ∑ k, (r k - s k) * z (some k,i) := by
    simp [integerArrayLinearForm, rowDifferenceCoefficients, Fintype.sum_prod_type,
      Fintype.sum_option, ite_mul]
  rw [he]
  simp only [integerPhysicalSite, sub_mul, Finset.sum_sub_distrib]
  ring

theorem selectedResidue_site_collision_le {K I : Type*} [Fintype K] [Fintype I] [DecidableEq I]
    (r s : K → ℤ) (k : K) (hk : r k ≠ s k) (i : I)
    (modulus : I → ℕ) (hmodulus : ∀ i, 0 < modulus i)
    (T : Finset (ColumnResiduePattern (Option K) I modulus)) (hT : T.Nonempty)
    (W : Option K × I → ℝ) (hW : ∀ z, 0 < W z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z)
    (hscale : ∀ z, 8*(probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth modulus W z) :
    (selectedResidueFiniteLaw modulus T W hW hZ).mean
      (fun z => if integerPhysicalSite r z.val = integerPhysicalSite s z.val then 1 else 0) ≤
        2*(modulus i : ℝ)/W (some k,i) := by
  let c := rowDifferenceCoefficients r s i
  have hc : c (some k,i) ≠ 0 := by
    simpa [c, rowDifferenceCoefficients] using sub_ne_zero.mpr hk
  have hp := selectedResidueSmoothPMF_linear_cap c modulus hmodulus T hT W hW hZ hscale (some k,i) hc 0
  have he : (selectedResidueFiniteLaw modulus T W hW hZ).mean
      (fun z => if integerArrayLinearForm c z.val = 0 then 1 else 0) ≤
        2*(modulus i : ℝ)/W (some k,i) :=
    (selectedResidueFiniteLaw_mean modulus T W hW hZ
      (fun z => if integerArrayLinearForm c z = 0 then 1 else 0)).trans_le
      ((pmf_map_toReal_indicator _ (integerArrayLinearForm c) 0).symm.trans_le hp)
  refine le_trans ((selectedResidueFiniteLaw modulus T W hW hZ).mean_mono ?_) he
  intro z
  by_cases h : integerPhysicalSite r z.val = integerPhysicalSite s z.val
  · have hz : integerArrayLinearForm c z.val = 0 := by
      rw [rowDifferenceCoefficients_linear, congrFun h i, sub_self]
    simp only [ite_eq_left h, ite_eq_left hz, le_refl]
  · simp only [ite_eq_right h]
    split_ifs <;> norm_num

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem integerArrayLinearForm_add {D : Type*} [Fintype D] (c a z : D → ℤ) :
    integerArrayLinearForm c (a + z) =
      integerArrayLinearForm c a + integerArrayLinearForm c z := by
  simp only [integerArrayLinearForm, Pi.add_apply, mul_add, Finset.sum_add_distrib]

namespace BooleanCubeKernel

theorem anchored_selectedResidue_site_collision_le {K I : Type*}
    [Fintype K] [Fintype I] [DecidableEq I]
    (anchor : Option K × I → ℤ) (r s : K → ℤ) (k : K) (hk : r k ≠ s k) (i : I)
    (modulus : I → ℕ) (hmodulus : ∀ i, 0 < modulus i)
    (T : Finset (ColumnResiduePattern (Option K) I modulus)) (hT : T.Nonempty)
    (W : Option K × I → ℝ) (hW : ∀ z, 0 < W z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z)
    (hscale : ∀ z, 8*(probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth modulus W z) :
    (selectedResidueFiniteLaw modulus T W hW hZ).mean
      (fun z => if integerPhysicalSite r (anchor + z.val) =
        integerPhysicalSite s (anchor + z.val) then 1 else 0) ≤
          2*(modulus i : ℝ)/W (some k,i) := by
  let c := rowDifferenceCoefficients r s i
  have hc : c (some k,i) ≠ 0 := by
    simpa [c, rowDifferenceCoefficients] using sub_ne_zero.mpr hk
  let target := -integerArrayLinearForm c anchor
  have hp := selectedResidueSmoothPMF_linear_cap c modulus hmodulus T hT W hW hZ
    hscale (some k,i) hc target
  have he : (selectedResidueFiniteLaw modulus T W hW hZ).mean
      (fun z => if integerArrayLinearForm c z.val = target then 1 else 0) ≤
        2*(modulus i : ℝ)/W (some k,i) :=
    (selectedResidueFiniteLaw_mean modulus T W hW hZ
      (fun z => if integerArrayLinearForm c z = target then 1 else 0)).trans_le
      ((pmf_map_toReal_indicator _ (integerArrayLinearForm c) target).symm.trans_le hp)
  refine le_trans ((selectedResidueFiniteLaw modulus T W hW hZ).mean_mono ?_) he
  intro z
  by_cases h : integerPhysicalSite r (anchor + z.val) = integerPhysicalSite s (anchor + z.val)
  · have hz : integerArrayLinearForm c z.val = target := by
      have hs : integerArrayLinearForm c (anchor + z.val) = 0 := by
        rw [rowDifferenceCoefficients_linear, congrFun h i, sub_self]
      rw [integerArrayLinearForm_add] at hs
      dsimp only [target]
      omega
    simp only [ite_eq_left h, ite_eq_left hz, le_refl]
  · simp only [ite_eq_right h]
    split_ifs <;> norm_num

end BooleanCubeKernel
end Erdos3

end

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators Classical

theorem noninjectivityIndicator_centered {K I S : Type*} [Fintype K]
    (site : S → K → ℤ) (N : I → ℕ) (z : Option K × I → ℤ) :
    noninjectivityIndicator (fun s => centeredIntegerPhysicalSite (site s) N z) =
      noninjectivityIndicator (fun s => integerPhysicalSite (site s) z) := by
  exact noninjectivityIndicator_postcompose _ (fun x => integerBoxCenter N + x)
    (by intro x y h; exact add_left_cancel h)

theorem selectedResidue_distinct_collision_le {K I : Type*} [Fintype K] [Fintype I] [DecidableEq I]
    (r s : K → ℤ) (hrs : r ≠ s) (i : I)
    (modulus : I → ℕ) (hmodulus : ∀ i, 0 < modulus i)
    (T : Finset (ColumnResiduePattern (Option K) I modulus)) (hT : T.Nonempty)
    (W : Option K × I → ℝ) (hW : ∀ z, 0 < W z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z)
    (hscale : ∀ z, 8*(probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth modulus W z)
    {L : ℝ} (hL : 0 < L) (hwidth : ∀ k, L ≤ W (some k,i)) :
    (selectedResidueFiniteLaw modulus T W hW hZ).mean
      (fun z => if integerPhysicalSite r z.val = integerPhysicalSite s z.val then 1 else 0) ≤
        2*(modulus i : ℝ)/L := by
  have hdiff : ∃ k, r k ≠ s k := by
    by_contra h
    apply hrs
    funext k
    by_contra hk
    exact h ⟨k,hk⟩
  obtain ⟨k,hk⟩ := hdiff
  exact (selectedResidue_site_collision_le r s k hk i modulus hmodulus T hT W hW hZ hscale).trans
    (div_le_div_of_nonneg_left (by positivity) hL (hwidth k))

theorem selectedResidue_noninjectivity_le {K I S : Type*}
    [Fintype K] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (site : S → K → ℤ) (hsite : Function.Injective site) (i : I)
    (modulus : I → ℕ) (hmodulus : ∀ i, 0 < modulus i)
    (T : Finset (ColumnResiduePattern (Option K) I modulus)) (hT : T.Nonempty)
    (W : Option K × I → ℝ) (hW : ∀ z, 0 < W z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z)
    (hscale : ∀ z, 8*(probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth modulus W z)
    {L : ℝ} (hL : 0 < L) (hwidth : ∀ k, L ≤ W (some k,i)) :
    (selectedResidueFiniteLaw modulus T W hW hZ).mean
      (fun z => noninjectivityIndicator (fun s => integerPhysicalSite (site s) z.val)) ≤
        (Fintype.card S : ℝ)^2*(2*(modulus i : ℝ)/L) := by
  apply FiniteProbabilityWeights.noninjectivity_le _ _ (by positivity)
  intro s t hst
  exact selectedResidue_distinct_collision_le (site s) (site t) (fun h => hst (hsite h)) i
    modulus hmodulus T hT W hW hZ hscale hL hwidth

theorem selectedResidue_tilted_noninjectivity_le {K I S : Type*}
    [Fintype K] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (site : S → K → ℤ) (hsite : Function.Injective site) (i : I)
    (modulus : I → ℕ) (hmodulus : ∀ i, 0 < modulus i)
    (T : Finset (ColumnResiduePattern (Option K) I modulus)) (hT : T.Nonempty)
    (W : Option K × I → ℝ) (hW : ∀ z, 0 < W z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z)
    (hscale : ∀ z, 8*(probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth modulus W z)
    {L : ℝ} (hL : 0 < L) (hwidth : ∀ k, L ≤ W (some k,i))
    (D : (Option K × I → ℤ) → ℝ) (hD0 : ∀ z, 0 ≤ D z)
    (hD : 0 < selectedResidueDensityMass modulus T W D)
    (hlower : 1/2 ≤ selectedResidueDensityMass modulus T W D)
    {M : ℝ} (hM : 0 ≤ M) (hcap : ∀ z, D z ≤ M) :
    (∑' z, (selectedResidueDensityPMF modulus T W hW hZ D hD0 hD z).toReal *
      noninjectivityIndicator (fun s => integerPhysicalSite (site s) z)) ≤
        2*M*((Fintype.card S : ℝ)^2*(2*(modulus i : ℝ)/L)) := by
  rw [← selectedResidueTiltedFiniteLaw_mean modulus T W hW hZ D hD0 hD
    (fun z => noninjectivityIndicator (fun s => integerPhysicalSite (site s) z))]
  rw [selectedResidueTiltedFiniteLaw]
  apply FiniteProbabilityWeights.reweightPositive_noninjectivity_le
    (selectedResidueFiniteLaw modulus T W hW hZ)
    (fun z s => integerPhysicalSite (site s) z.val)
    (fun z => D z.val) (fun z => hD0 z.val)
    (by rw [selectedResidueFiniteLaw_densityMass]; exact hD) hM (fun z => hcap z.val)
  · rwa [selectedResidueFiniteLaw_densityMass]
  · positivity
  · intro s t hst
    exact selectedResidue_distinct_collision_le (site s) (site t) (fun h => hst (hsite h)) i
      modulus hmodulus T hT W hW hZ hscale hL hwidth

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators Classical

theorem anchored_selectedResidue_distinct_collision_le {K I : Type*} [Fintype K] [Fintype I] [DecidableEq I]
    (anchor : Option K × I → ℤ) (r s : K → ℤ) (hrs : r ≠ s) (i : I)
    (modulus : I → ℕ) (hmodulus : ∀ i, 0 < modulus i)
    (T : Finset (ColumnResiduePattern (Option K) I modulus)) (hT : T.Nonempty)
    (W : Option K × I → ℝ) (hW : ∀ z, 0 < W z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z)
    (hscale : ∀ z, 8*(probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth modulus W z)
    {L : ℝ} (hL : 0 < L) (hwidth : ∀ k, L ≤ W (some k,i)) :
    (selectedResidueFiniteLaw modulus T W hW hZ).mean
      (fun z => if integerPhysicalSite r (anchor + z.val) = integerPhysicalSite s (anchor + z.val) then 1 else 0) ≤
        2*(modulus i : ℝ)/L := by
  have hdiff : ∃ k, r k ≠ s k := by
    by_contra h
    apply hrs
    funext k
    by_contra hk
    exact h ⟨k,hk⟩
  obtain ⟨k,hk⟩ := hdiff
  exact (anchored_selectedResidue_site_collision_le anchor r s k hk i modulus hmodulus T hT W hW hZ hscale).trans
    (div_le_div_of_nonneg_left (by positivity) hL (hwidth k))

theorem anchored_selectedResidue_noninjectivity_le {K I S : Type*}
    [Fintype K] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (anchor : Option K × I → ℤ) (site : S → K → ℤ) (hsite : Function.Injective site) (i : I)
    (modulus : I → ℕ) (hmodulus : ∀ i, 0 < modulus i)
    (T : Finset (ColumnResiduePattern (Option K) I modulus)) (hT : T.Nonempty)
    (W : Option K × I → ℝ) (hW : ∀ z, 0 < W z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z)
    (hscale : ∀ z, 8*(probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth modulus W z)
    {L : ℝ} (hL : 0 < L) (hwidth : ∀ k, L ≤ W (some k,i)) :
    (selectedResidueFiniteLaw modulus T W hW hZ).mean
      (fun z => noninjectivityIndicator (fun s => integerPhysicalSite (site s) (anchor + z.val))) ≤
        (Fintype.card S : ℝ)^2*(2*(modulus i : ℝ)/L) := by
  apply FiniteProbabilityWeights.noninjectivity_le _ _ (by positivity)
  intro s t hst
  exact anchored_selectedResidue_distinct_collision_le anchor (site s) (site t) (fun h => hst (hsite h)) i
    modulus hmodulus T hT W hW hZ hscale hL hwidth

theorem anchored_selectedResidue_tilted_noninjectivity_le {K I S : Type*}
    [Fintype K] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (anchor : Option K × I → ℤ) (site : S → K → ℤ) (hsite : Function.Injective site) (i : I)
    (modulus : I → ℕ) (hmodulus : ∀ i, 0 < modulus i)
    (T : Finset (ColumnResiduePattern (Option K) I modulus)) (hT : T.Nonempty)
    (W : Option K × I → ℝ) (hW : ∀ z, 0 < W z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z)
    (hscale : ∀ z, 8*(probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth modulus W z)
    {L : ℝ} (hL : 0 < L) (hwidth : ∀ k, L ≤ W (some k,i))
    (D : (Option K × I → ℤ) → ℝ) (hD0 : ∀ z, 0 ≤ D z)
    (hD : 0 < selectedResidueDensityMass modulus T W (fun z => D (anchor + z)))
    (hlower : 1/2 ≤ selectedResidueDensityMass modulus T W (fun z => D (anchor + z)))
    {M : ℝ} (hM : 0 ≤ M) (hcap : ∀ z, D z ≤ M) :
    (∑' z, (translatedSelectedResidueDensityPMF anchor modulus T W hW hZ D hD0 hD z).toReal *
      noninjectivityIndicator (fun s => integerPhysicalSite (site s) z)) ≤
        2*M*((Fintype.card S : ℝ)^2*(2*(modulus i : ℝ)/L)) := by
  rw [translatedSelectedResidueDensityPMF_mean]
  rw [← selectedResidueTiltedFiniteLaw_mean modulus T W hW hZ
    (fun z => D (anchor + z)) (fun _ => hD0 _) hD
    (fun z => noninjectivityIndicator (fun s => integerPhysicalSite (site s) (anchor + z)))]
  rw [selectedResidueTiltedFiniteLaw]
  apply FiniteProbabilityWeights.reweightPositive_noninjectivity_le
    (selectedResidueFiniteLaw modulus T W hW hZ)
    (fun z s => integerPhysicalSite (site s) (anchor + z.val))
    (fun z => D (anchor + z.val)) (fun z => hD0 (anchor + z.val))
    (by rw [selectedResidueFiniteLaw_densityMass modulus T W hW hZ (fun z => D (anchor + z))]; exact hD)
    hM (fun z => hcap (anchor + z.val))
  · rwa [selectedResidueFiniteLaw_densityMass modulus T W hW hZ (fun z => D (anchor + z))]
  · positivity
  · intro s t hst
    exact anchored_selectedResidue_distinct_collision_le anchor (site s) (site t) (fun h => hst (hsite h)) i
      modulus hmodulus T hT W hW hZ hscale hL hwidth

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators Classical

theorem anchored_selectedResidue_tilted_collision_small {K X S : Type*}
    [Fintype K] [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S]
    (m : ℕ) (anchor : Option K × X → ℤ) (site : S → K → ℤ) (hsite : Function.Injective site) (i : X)
    {P δ : ℝ} (hP : 0 ≤ P) (hδ : 0 < δ) (hδP : δ⁻¹ ≤ Real.exp P)
    (hK : (Fintype.card K : ℝ) ≤ P) (hbound : ∀ s k, |(site s k : ℝ)| ≤ Real.exp P)
    (modulus : X → ℕ) (hmodulus : ∀ i, 0 < modulus i) (hmodP : (modulus i : ℝ) ≤ Real.exp P)
    (T : Finset (ColumnResiduePattern (Option K) X modulus)) (hT : T.Nonempty)
    (W : Option K × X → ℝ) (hW : ∀ z, 0 < W z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z)
    (hscale : ∀ z, 8*(probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth modulus W z)
    {ρ N : ℝ} (hρ : 0 < ρ) (hρP : 1/ρ ≤ Real.exp (spatialSamplingBudget P))
    (hN : Real.exp (selectedCollisionLog m P) ≤ N) (hwidth : ∀ k, ρ*N ≤ W (some k,i))
    (D : (Option K × X → ℤ) → ℝ) (hD0 : ∀ z, 0 ≤ D z)
    (hD : 0 < selectedResidueDensityMass modulus T W (fun z => D (anchor + z)))
    (hlower : 1/2 ≤ selectedResidueDensityMass modulus T W (fun z => D (anchor + z)))
    (hcap : ∀ z, D z ≤ Real.exp (selectedDensityLog m P)) :
    (∑' z, (translatedSelectedResidueDensityPMF anchor modulus T W hW hZ D hD0 hD z).toReal *
      noninjectivityIndicator (fun s => integerPhysicalSite (site s) z)) ≤ δ := by
  have hN0 : 0 < N := (Real.exp_pos _).trans_le hN
  have hcollision := anchored_selectedResidue_tilted_noninjectivity_le anchor site hsite i
    modulus hmodulus T hT W hW hZ hscale (mul_pos hρ hN0) hwidth D hD0 hD hlower
    (Real.exp_pos _).le hcap
  exact hcollision.trans (collision_error_of_exp_size m (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hρ hδ (integerSites_card_le_exp site hsite hP hK hbound)
    hmodP hρP hδP hN)

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators Classical

theorem selectedResidue_tilted_collision_small {K X S : Type*}
    [Fintype K] [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S]
    (m : ℕ) (site : S → K → ℤ) (hsite : Function.Injective site) (i : X)
    {P δ : ℝ} (hP : 0 ≤ P) (hδ : 0 < δ) (hδP : δ⁻¹ ≤ Real.exp P)
    (hK : (Fintype.card K : ℝ) ≤ P) (hbound : ∀ s k, |(site s k : ℝ)| ≤ Real.exp P)
    (modulus : X → ℕ) (hmodulus : ∀ i, 0 < modulus i) (hmodP : (modulus i : ℝ) ≤ Real.exp P)
    (T : Finset (ColumnResiduePattern (Option K) X modulus)) (hT : T.Nonempty)
    (W : Option K × X → ℝ) (hW : ∀ z, 0 < W z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z)
    (hscale : ∀ z, 8*(probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth modulus W z)
    {ρ N : ℝ} (hρ : 0 < ρ) (hρP : 1/ρ ≤ Real.exp (spatialSamplingBudget P))
    (hN : Real.exp (selectedCollisionLog m P) ≤ N) (hwidth : ∀ k, ρ*N ≤ W (some k,i))
    (D : (Option K × X → ℤ) → ℝ) (hD0 : ∀ z, 0 ≤ D z)
    (hD : 0 < selectedResidueDensityMass modulus T W D)
    (hlower : 1/2 ≤ selectedResidueDensityMass modulus T W D)
    (hcap : ∀ z, D z ≤ Real.exp (selectedDensityLog m P)) :
    (∑' z, (selectedResidueDensityPMF modulus T W hW hZ D hD0 hD z).toReal *
      noninjectivityIndicator (fun s => integerPhysicalSite (site s) z)) ≤ δ := by
  have hN0 : 0 < N := (Real.exp_pos _).trans_le hN
  have hcollision := selectedResidue_tilted_noninjectivity_le site hsite i
    modulus hmodulus T hT W hW hZ hscale (mul_pos hρ hN0) hwidth D hD0 hD hlower
    (Real.exp_pos _).le hcap
  exact hcollision.trans (collision_error_of_exp_size m (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hρ hδ (integerSites_card_le_exp site hsite hP hK hbound)
    hmodP hρP hδP hN)

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.FiniteRelativeDensity
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators Classical

variable {Ω : Type*} [Fintype Ω]

noncomputable def relativeDensity (p q : FiniteProbabilityWeights Ω) (x : Ω) : ℝ :=
  q.weight x / p.weight x

theorem relativeDensity_nonneg (p q : FiniteProbabilityWeights Ω) (x : Ω) :
    0 ≤ p.relativeDensity q x := div_nonneg (q.nonneg x) (p.nonneg x)

theorem mean_relativeDensity (p q : FiniteProbabilityWeights Ω) (hp : ∀ x, 0 < p.weight x)
    (f : Ω → ℝ) : p.mean (fun x => p.relativeDensity q x * f x) = q.mean f := by
  unfold mean relativeDensity
  apply Finset.sum_congr rfl
  intro x _
  field_simp [(hp x).ne']

theorem relativeDensity_tail_mass (p q : FiniteProbabilityWeights Ω) (hp : ∀ x, 0 < p.weight x)
    (C : ℝ) :
    p.mean (fun x => if x ∈ Finset.univ.filter (fun y => p.relativeDensity q y ≤ C)
      then 0 else p.relativeDensity q x) =
      q.mass (Finset.univ.filter (fun x => C*p.weight x < q.weight x)) := by
  simp only [mean, mass, Finset.sum_filter, Finset.mem_filter, Finset.mem_univ, true_and]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : C*p.weight x < q.weight x
  · have hd : ¬p.relativeDensity q x ≤ C := by
      simpa only [relativeDensity, div_le_iff₀ (hp x), not_le] using hx
    simp only [hd, ite_false, hx, ite_true]
    change p.weight x * (q.weight x / p.weight x) = q.weight x
    field_simp [(hp x).ne']
  · have hd : p.relativeDensity q x ≤ C := (div_le_iff₀ (hp x)).mpr (le_of_not_gt hx)
    simp only [hd, ite_true, mul_zero, hx, ite_false]

end Erdos3.FiniteProbabilityWeights

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.NormalizedCoveredChart
noncomputable section
namespace OAI

section

namespace Erdos3

open Module Submodule MeasureTheory
open scoped Classical

variable {D R : Type*} [Fintype D] [Fintype R] {n : ℕ}
variable (W : Submodule ℝ (EuclideanSpace ℝ D)) (b : Basis (Fin n) ℝ Wᗮ)
variable (hb : span ℤ (Set.range b) = projectedIntegerLattice W)
variable (bW : Basis R ℤ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup)
variable (d : ℕ) [NeZero d]

noncomputable def normalizedCoveredChart (p : (W × (Fin n → ℤ)) × (R → ZMod d)) :
    W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup :=
  normalizedCoverLift W b hb d p.1 +
    (coverKernelBasisEquiv (latticeSection (standardEuclideanLattice D) W).toAddSubgroup
      bW d (Nat.pos_of_ne_zero (NeZero.ne d)) p.2).val

theorem normalizedCoveredChart_continuous :
    Continuous (normalizedCoveredChart W b hb bW d) := by
  have hk : Continuous (fun r : R → ZMod d =>
      (coverKernelBasisEquiv (latticeSection (standardEuclideanLattice D) W).toAddSubgroup
        bW d (Nat.pos_of_ne_zero (NeZero.ne d)) r).val) := continuous_of_discreteTopology
  exact ((normalizedCoverLift_continuous W b hb d).comp continuous_fst).add
    (hk.comp continuous_snd)

theorem normalizedCoveredChart_injOn
    {Ω : Set (EuclideanSpace ℝ D)} (hΩ : Ω ⊆ standardLatticeSmallBox D) :
    Set.InjOn (normalizedCoveredChart W b hb bW d)
      ((normalizedLatticePoint W b ⁻¹' Ω) ×ˢ Set.univ) :=
  kernelLiftChart_relabel_injOn _ _ _
    (coverKernelBasisEquiv _ bW d (Nat.pos_of_ne_zero (NeZero.ne d))).toEquiv
    (normalizedCoverLift_projection W b hb d (Nat.pos_of_ne_zero (NeZero.ne d)))
    (normalizedLatticeQuotient_injOn W b hb hΩ)

theorem normalizedCoveredChart_image (Ω : Set (EuclideanSpace ℝ D)) :
    normalizedCoveredChart W b hb bW d ''
      ((normalizedLatticePoint W b ⁻¹' Ω) ×ˢ Set.univ) =
    quotientIntegerCover (latticeSection (standardEuclideanLattice D) W).toAddSubgroup d ⁻¹'
      normalizedChartRegion W b hb Ω :=
  kernelLiftChart_relabel_image _ _ _
    (coverKernelBasisEquiv _ bW d (Nat.pos_of_ne_zero (NeZero.ne d))).toEquiv
    (normalizedCoverLift_projection W b hb d (Nat.pos_of_ne_zero (NeZero.ne d))) _

theorem normalizedCoveredChart_embedding
    {Ω : Set (EuclideanSpace ℝ D)} (hΩm : MeasurableSet Ω)
    (hΩ : Ω ⊆ standardLatticeSmallBox D) :
    MeasurableEmbedding (fun p : (normalizedLatticePoint W b ⁻¹' Ω) ×ˢ
      (Set.univ : Set (R → ZMod d)) => normalizedCoveredChart W b hb bW d p.val) := by
  let Λ := latticeSection (standardEuclideanLattice D) W
  let : DiscreteTopology Λ.toAddSubgroup := latticeSection_discrete (standardEuclideanLattice D) W
  let : IsClosed (Λ.toAddSubgroup : Set W) := AddSubgroup.isClosed_of_discreteTopology
  let : BorelSpace (W ⧸ Λ.toAddSubgroup) := QuotientAddGroup.borelSpace
  exact ContinuousOn.measurableEmbedding
    ((hΩm.preimage (normalizedLatticePoint_continuous W b).measurable).prod MeasurableSet.univ)
    (normalizedCoveredChart_continuous W b hb bW d).continuousOn
    (normalizedCoveredChart_injOn W b hb bW d hΩ)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.NormalizedCoveredDensity
noncomputable section
namespace OAI

section

namespace Erdos3

open Module Submodule MeasureTheory
open scoped Classical

variable {D R : Type*} [Fintype D] [Fintype R] {n : ℕ}
variable (W : Submodule ℝ (EuclideanSpace ℝ D))

noncomputable def normalizedCoveredReference (d : ℕ) [NeZero d] :
    Measure ((W × (Fin n → ℤ)) × (R → ZMod d)) :=
  ((ENNReal.ofReal (ZLattice.covolume (latticeSection (standardEuclideanLattice D) W)))⁻¹ •
    (volume.prod (Measure.count : Measure (Fin n → ℤ)))).prod
      (PMF.uniformOnFinite (R → ZMod d)).toMeasure

variable (b : Basis (Fin n) ℝ Wᗮ)
variable (hb : span ℤ (Set.range b) = projectedIntegerLattice W)
variable (bW : Basis R ℤ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup)
variable (d : ℕ) [NeZero d]

theorem normalizedCoveredReference_restrict (Ω : Set (EuclideanSpace ℝ D)) :
    (normalizedCoveredReference (R := R) (n := n) W d).restrict
      ((normalizedLatticePoint W b ⁻¹' Ω) ×ˢ Set.univ) =
    (normalizedChartReference W b Ω).prod (PMF.uniformOnFinite (R → ZMod d)).toMeasure := by
  rw [normalizedCoveredReference, ← Measure.restrict_prod_eq_prod_univ, Measure.restrict_smul]
  rfl

variable [IsZLattice ℝ (latticeSection (standardEuclideanLattice D) W)]
variable (μ : Measure (W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup))
variable [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

theorem normalizedCoveredChart_reference_map
    {Ω : Set (EuclideanSpace ℝ D)} (hΩm : MeasurableSet Ω)
    (hΩ : Ω ⊆ standardLatticeSmallBox D) :
    ((normalizedCoveredReference (R := R) (n := n) W d).restrict
      ((normalizedLatticePoint W b ⁻¹' Ω) ×ˢ Set.univ)).map
        (normalizedCoveredChart W b hb bW d) =
    μ.restrict (normalizedCoveredChart W b hb bW d ''
      ((normalizedLatticePoint W b ⁻¹' Ω) ×ˢ Set.univ)) := by
  rw [normalizedCoveredReference_restrict W b d Ω, normalizedCoveredChart_image]
  exact normalizedCoverResidues_reference W b hb μ bW d hΩm hΩ

theorem normalizedCoveredChart_density_law
    {Ω : Set (EuclideanSpace ℝ D)} (hΩm : MeasurableSet Ω)
    (hΩ : Ω ⊆ standardLatticeSmallBox D)
    (f : (W × (Fin n → ℤ)) × (R → ZMod d) → ℝ)
    (hf : ∀ x ∉ (normalizedLatticePoint W b ⁻¹' Ω) ×ˢ Set.univ, f x = 0) :
    (realDensityMeasure (normalizedCoveredReference W d) f).map
      (normalizedCoveredChart W b hb bW d) =
    realDensityMeasure μ (restrictedChartDensity (normalizedCoveredChart W b hb bW d)
      ((normalizedLatticePoint W b ⁻¹' Ω) ×ˢ Set.univ) 1 f) := by
  let Λ := latticeSection (standardEuclideanLattice D) W
  let : DiscreteTopology Λ.toAddSubgroup := latticeSection_discrete (standardEuclideanLattice D) W
  let : IsClosed (Λ.toAddSubgroup : Set W) := AddSubgroup.isClosed_of_discreteTopology
  let : BorelSpace (W ⧸ Λ.toAddSubgroup) := QuotientAddGroup.borelSpace
  apply restrictedChartDensity_law _ (normalizedCoveredChart_continuous W b hb bW d).measurable
    ((hΩm.preimage (normalizedLatticePoint_continuous W b).measurable).prod MeasurableSet.univ)
    (normalizedCoveredChart_embedding W b hb bW d hΩm hΩ) _ μ (by norm_num) _ f hf
  simpa only [ENNReal.ofReal_one, one_smul] using
    normalizedCoveredChart_reference_map W b hb bW d μ hΩm hΩ

end Erdos3

end

end OAI
end

