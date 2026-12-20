import Conjectures.Erdos.ProgressionsPort.G0074
import Conjectures.Erdos.ProgressionsPort.G0075

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Polynomial.HomogeneousRealSymbolPolynomial
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration
open Module VectorPolynomial
open scoped TensorProduct
attribute [local irreducible] realChartSubstitute realGradedSymbolPolynomial
  realSymbolHomogeneousPullback realSymbolOfGradedPolynomial realSymbolOfPolynomial

variable {σ τ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (w : σ → ℕ) (v : τ → ℕ) (β : σ → MvPolynomial τ ℝ)

theorem realSymbolOfPolynomial_homogeneousChart
    (hβ : ∀ i, (β i).IsWeightedHomogeneous v (w i))
    (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) :
    F.realSymbolOfPolynomial b ω hF v (realChartSubstitute β p) =
      F.realSymbolHomogeneousPullback b ω hF w v β
        (F.realSymbolOfPolynomial b ω hF w p) := by
  classical
  apply ((F.polynomialSymbolBasis b ω hF v).baseChange ℝ).repr.injective
  ext z
  rw [F.realSymbolOfPolynomial_coordinate, realSymbolHomogeneousPullback,
    F.realSymbolOfGradedPolynomial_coordinate]
  rw [coefficients_realChartSubstitute, coefficients_realChartSubstitute]
  simp only [map_sum, Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
  apply Finset.sum_congr_of_eq_on_inter
  · intro γ hγ hγ'
    have hz : coefficients (F.realGradedSymbolPolynomial b ω hF w
        (F.realSymbolOfPolynomial b ω hF w p)) γ = 0 := Finsupp.notMem_support_iff.mp hγ'
    by_cases h : Finsupp.weight w γ = ω z.val.2
    · have he := F.realGradedSymbolPolynomial_coordinate b ω hF w
        (F.realSymbolOfPolynomial b ω hF w p) ⟨(γ, z.val.2), h⟩
      rw [hz, map_zero, Finsupp.zero_apply, F.realSymbolOfPolynomial_coordinate] at he
      rw [← he, mul_zero]
    · rw [(isWeightedHomogeneous_aeval_monomial w v β hβ γ (1 : ℝ)).coeff_eq_zero _
        (fun he => h (he.symm.trans z.property)), zero_mul]
  · intro γ hγ hγ'
    have hz : coefficients p γ = 0 := Finsupp.notMem_support_iff.mp hγ'
    by_cases h : Finsupp.weight w γ = ω z.val.2
    · rw [F.realGradedSymbolPolynomial_coordinate b ω hF w _ ⟨(γ, z.val.2), h⟩,
        F.realSymbolOfPolynomial_coordinate, hz, map_zero, Finsupp.zero_apply, mul_zero]
    · rw [F.realGradedSymbolPolynomial_coordinate_of_ne b ω hF w _ γ z.val.2 h, mul_zero]
  · intro γ hγ hγ'
    have hz := z.property
    by_cases h : Finsupp.weight w γ = ω z.val.2
    · rw [F.realGradedSymbolPolynomial_coordinate b ω hF w _ ⟨(γ, z.val.2), h⟩,
        F.realSymbolOfPolynomial_coordinate]
    · have ha : Finsupp.weight v z.val.1 ≠ Finsupp.weight w γ :=
        fun he => h (he.symm.trans hz)
      rw [(isWeightedHomogeneous_aeval_monomial w v β hβ γ (1 : ℝ)).coeff_eq_zero _ ha]
      simp only [zero_mul]

theorem realPolynomialSymbolHom_homogeneousChart
    (hβ : ∀ i, (β i).IsWeightedHomogeneous v (w i))
    (g : (F.realification.adaptedPolynomialFiltration w).Group)
    (h : (F.realification.adaptedPolynomialFiltration v).Group)
    (hlog : (h.coord : VectorPolynomial τ ℚ (ℝ ⊗[ℚ] L)) =
      realChartSubstitute β (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))) :
    F.realPolynomialSymbolHom b ω hF v h =
      F.realSymbolHomogeneousPullbackHom b ω hF w v β hβ
        (F.realPolynomialSymbolHom b ω hF w g) := by
  apply NilpotentLieBCHGroup.ext
  change F.realSymbolOfPolynomial b ω hF v (h.coord : VectorPolynomial τ ℚ (ℝ ⊗[ℚ] L)) =
    F.realSymbolHomogeneousPullback b ω hF w v β
      (F.realSymbolOfPolynomial b ω hF w (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)))
  rw [hlog]
  exact F.realSymbolOfPolynomial_homogeneousChart b ω hF w v β hβ _

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.GlobalChartNativeFactorization
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators

variable {σ τ R : Type*} [CommRing R]

theorem weightedTop_aeval_monomial (w : σ → ℕ) (v : τ → ℕ)
    (β : σ → MvPolynomial τ R)
    (hβ : ∀ i, β i ∈ weightedSupportLE v (w i)) (γ : σ →₀ ℕ) (r : R) :
    weightedHomogeneousComponent v (Finsupp.weight w γ) (aeval β (monomial γ r)) =
      aeval (fun i => weightedHomogeneousComponent v (w i) (β i)) (monomial γ r) := by
  apply weightedHomogeneousComponent_eq_of_sub_lower
  · apply weightedComparison_monomial w v (aeval β)
      (aeval (fun i => weightedHomogeneousComponent v (w i) (β i)))
    · intro i
      simpa only [aeval_X] using hβ i
    · intro i
      simpa only [aeval_X] using weightedTopPart_preserves_degree v v (w i) (hβ i)
    · intro i
      simpa only [aeval_X] using weightedTopPart_remainder_lt v (hβ i)
  · exact isWeightedHomogeneous_aeval_monomial w v _
      (fun i => weightedHomogeneousComponent_isWeightedHomogeneous _ _) γ r

theorem coeff_aeval_monomial_eq_top (w : σ → ℕ) (v : τ → ℕ)
    (β : σ → MvPolynomial τ R)
    (hβ : ∀ i, β i ∈ weightedSupportLE v (w i)) (γ : σ →₀ ℕ) (r : R)
    (α : τ →₀ ℕ) (hweight : Finsupp.weight v α = Finsupp.weight w γ) :
    (aeval β (monomial γ r)).coeff α =
      (aeval (fun i => weightedHomogeneousComponent v (w i) (β i))
        (monomial γ r)).coeff α := by
  have h := congrArg (fun polynomial : MvPolynomial τ R => polynomial.coeff α)
    (weightedTop_aeval_monomial w v β hβ γ r)
  simpa only [coeff_weightedHomogeneousComponent, ite_eq_left hweight] using h

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration
open Module VectorPolynomial
open scoped TensorProduct

variable {σ τ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem adapted_realChartSubstitute_homogeneous
    (w : σ → ℕ) (v : τ → ℕ) (β : σ → MvPolynomial τ ℝ)
    (hβ : ∀ i, (β i).IsWeightedHomogeneous v (w i))
    {p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)} (hp : F.realification.Adapted w p) :
    F.realification.Adapted v (realChartSubstitute β p) := by
  classical
  apply (F.realification.adapted_iff_coefficients v _).mpr
  intro α
  rw [coefficients_realChartSubstitute]
  apply Submodule.sum_mem
  intro γ _
  by_cases hweight : Finsupp.weight v α = Finsupp.weight w γ
  · have hc := (F.realification.adapted_iff_coefficients w p).mp hp γ
    change _ ∈ (F.realLayer (Finsupp.weight v α)).toSubmodule
    rw [hweight]
    exact (F.realLayer _).toSubmodule.smul_mem _ hc
  · rw [(isWeightedHomogeneous_aeval_monomial w v β hβ γ (1 : ℝ)).coeff_eq_zero _ hweight,
      zero_smul]
    exact Submodule.zero_mem _

attribute [local irreducible] realChartSubstitute

noncomputable def homogeneousAdaptedRealChartLie
    (w : σ → ℕ) (v : τ → ℕ) (β : σ → MvPolynomial τ ℝ)
    (hβ : ∀ i, (β i).IsWeightedHomogeneous v (w i)) :
    F.realification.adaptedLieSubalgebra w →ₗ⁅ℚ⁆ F.realification.adaptedLieSubalgebra v where
  toLinearMap := ((realChartSubstitute β).comp
    (F.realification.adaptedLieSubalgebra w).incl.toLinearMap).codRestrict
      (F.realification.adaptedSubmodule v) (fun p =>
        (F.realification.mem_adaptedSubmodule v _).mpr
          (F.adapted_realChartSubstitute_homogeneous w v β hβ
            ((F.realification.mem_adaptedSubmodule w _).mp p.property)))
  map_lie' := by
    intro p q
    apply Subtype.ext
    exact realChartSubstitute_lie β (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
      (q : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))

@[simp] theorem homogeneousAdaptedRealChartLie_coe
    (w : σ → ℕ) (v : τ → ℕ) (β : σ → MvPolynomial τ ℝ)
    (hβ : ∀ i, (β i).IsWeightedHomogeneous v (w i))
    (p : F.realification.adaptedLieSubalgebra w) :
    (F.homogeneousAdaptedRealChartLie w v β hβ p : VectorPolynomial τ ℚ (ℝ ⊗[ℚ] L)) =
      realChartSubstitute β (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) := rfl

noncomputable def homogeneousAdaptedRealChartHom
    (w : σ → ℕ) (v : τ → ℕ) (β : σ → MvPolynomial τ ℝ)
    (hβ : ∀ i, (β i).IsWeightedHomogeneous v (w i)) :
    (F.realification.adaptedPolynomialFiltration w).Group →*
      (F.realification.adaptedPolynomialFiltration v).Group :=
  NilpotentLieBCHGroup.map (F.homogeneousAdaptedRealChartLie w v β hβ)

@[simp] theorem homogeneousAdaptedRealChartHom_coord
    (w : σ → ℕ) (v : τ → ℕ) (β : σ → MvPolynomial τ ℝ)
    (hβ : ∀ i, (β i).IsWeightedHomogeneous v (w i))
    (g : (F.realification.adaptedPolynomialFiltration w).Group) :
    ((F.homogeneousAdaptedRealChartHom w v β hβ g).coord :
        VectorPolynomial τ ℚ (ℝ ⊗[ℚ] L)) =
      realChartSubstitute β (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) := rfl

theorem realPolynomialSymbolHom_homogeneousAdaptedRealChart
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (w : σ → ℕ) (v : τ → ℕ) (β : σ → MvPolynomial τ ℝ)
    (hβ : ∀ i, (β i).IsWeightedHomogeneous v (w i))
    (g : (F.realification.adaptedPolynomialFiltration w).Group) :
    F.realPolynomialSymbolHom b ω hF v (F.homogeneousAdaptedRealChartHom w v β hβ g) =
      F.realSymbolHomogeneousPullbackHom b ω hF w v β hβ
        (F.realPolynomialSymbolHom b ω hF w g) :=
  F.realPolynomialSymbolHom_homogeneousChart b ω hF w v β hβ g _
    (F.homogeneousAdaptedRealChartHom_coord w v β hβ g)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration
open Module VectorPolynomial MvPolynomial
open scoped TensorProduct

variable {σ τ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s)

theorem adapted_realChartSubstitute_weightedSupport
    (w : σ → ℕ) (v : τ → ℕ) (β : σ → MvPolynomial τ ℝ)
    (hβ : ∀ i, β i ∈ weightedSupportLE v (w i))
    {p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)} (hp : F.realification.Adapted w p) :
    F.realification.Adapted v (realChartSubstitute β p) := by
  classical
  apply (F.realification.adapted_iff_coefficients v _).mpr
  intro α
  rw [coefficients_realChartSubstitute]
  apply Submodule.sum_mem
  intro γ _
  by_cases hc : (aeval β (monomial γ (1 : ℝ))).coeff α = 0
  · rw [hc, zero_smul]
    exact Submodule.zero_mem _
  · change _ ∈ (F.realLayer (Finsupp.weight v α)).toSubmodule
    apply (F.realLayer _).toSubmodule.smul_mem
    exact F.realLayer_antitone
      (aeval_monomial_weightedSupport β w v hβ γ (mem_support_iff.mpr hc))
      ((F.realification.adapted_iff_coefficients w p).mp hp γ)

attribute [local irreducible] realChartSubstitute

noncomputable def weightedAdaptedRealChartLie
    (w : σ → ℕ) (v : τ → ℕ) (β : σ → MvPolynomial τ ℝ)
    (hβ : ∀ i, β i ∈ weightedSupportLE v (w i)) :
    F.realification.adaptedLieSubalgebra w →ₗ⁅ℚ⁆ F.realification.adaptedLieSubalgebra v where
  toLinearMap := ((realChartSubstitute β).comp
    (F.realification.adaptedLieSubalgebra w).incl.toLinearMap).codRestrict
      (F.realification.adaptedSubmodule v) (fun p =>
        (F.realification.mem_adaptedSubmodule v _).mpr
          (F.adapted_realChartSubstitute_weightedSupport w v β hβ
            ((F.realification.mem_adaptedSubmodule w _).mp p.property)))
  map_lie' := by
    intro p q
    apply Subtype.ext
    exact realChartSubstitute_lie β (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
      (q : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))

@[simp] theorem weightedAdaptedRealChartLie_coe
    (w : σ → ℕ) (v : τ → ℕ) (β : σ → MvPolynomial τ ℝ)
    (hβ : ∀ i, β i ∈ weightedSupportLE v (w i))
    (p : F.realification.adaptedLieSubalgebra w) :
    (F.weightedAdaptedRealChartLie w v β hβ p : VectorPolynomial τ ℚ (ℝ ⊗[ℚ] L)) =
      realChartSubstitute β (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) := rfl

noncomputable def weightedAdaptedRealChartHom
    (w : σ → ℕ) (v : τ → ℕ) (β : σ → MvPolynomial τ ℝ)
    (hβ : ∀ i, β i ∈ weightedSupportLE v (w i)) :
    (F.realification.adaptedPolynomialFiltration w).Group →*
      (F.realification.adaptedPolynomialFiltration v).Group :=
  NilpotentLieBCHGroup.map (F.weightedAdaptedRealChartLie w v β hβ)

@[simp] theorem weightedAdaptedRealChartHom_coord
    (w : σ → ℕ) (v : τ → ℕ) (β : σ → MvPolynomial τ ℝ)
    (hβ : ∀ i, β i ∈ weightedSupportLE v (w i))
    (g : (F.realification.adaptedPolynomialFiltration w).Group) :
    ((F.weightedAdaptedRealChartHom w v β hβ g).coord :
        VectorPolynomial τ ℚ (ℝ ⊗[ℚ] L)) =
      realChartSubstitute β (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) := rfl

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration
open Module VectorPolynomial MvPolynomial
open scoped TensorProduct BigOperators

variable {σ τ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s)

attribute [local irreducible] realChartSubstitute realSymbolOfPolynomial

theorem realSymbolOfPolynomial_chart_eq_top
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (w : σ → ℕ) (v : τ → ℕ) (β : σ → MvPolynomial τ ℝ)
    (hβ : ∀ i, β i ∈ weightedSupportLE v (w i))
    (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) (hp : F.realification.Adapted w p) :
    F.realSymbolOfPolynomial b ω hF v (realChartSubstitute β p) =
      F.realSymbolOfPolynomial b ω hF v
        (realChartSubstitute (fun i => weightedHomogeneousComponent v (w i) (β i)) p) := by
  classical
  apply ((F.polynomialSymbolBasis b ω hF v).baseChange ℝ).repr.injective
  ext z
  rw [F.realSymbolOfPolynomial_coordinate, F.realSymbolOfPolynomial_coordinate,
    coefficients_realChartSubstitute, coefficients_realChartSubstitute]
  simp only [map_sum, Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro γ _
  rcases lt_trichotomy (Finsupp.weight w γ) (ω z.val.2) with hlt | heq | hgt
  · have hzero : (aeval β (monomial γ (1 : ℝ))).coeff z.val.1 = 0 := by
      by_contra hc
      have hle := aeval_monomial_weightedSupport β w v hβ γ (mem_support_iff.mpr hc)
      have hz := z.property
      omega
    have htop : (aeval (fun i => weightedHomogeneousComponent v (w i) (β i))
        (monomial γ (1 : ℝ))).IsWeightedHomogeneous v (Finsupp.weight w γ) :=
      isWeightedHomogeneous_aeval_monomial w v _
        (fun _i => weightedHomogeneousComponent_isWeightedHomogeneous _ _) γ 1
    rw [hzero, htop.coeff_eq_zero _ (by have hz := z.property; omega)]
  · rw [coeff_aeval_monomial_eq_top w v β hβ γ 1 z.val.1
      (z.property.trans heq.symm)]
  · have hzero := (F.real_mem_layer_iff_basis_coordinates b ω hF _ _).mp
      ((F.realification.adapted_iff_coefficients w p).mp hp γ) z.val.2 (by omega)
    rw [hzero, mul_zero, mul_zero]

theorem realSymbolOfPolynomial_inhomogeneousChart
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (w : σ → ℕ) (v : τ → ℕ) (β : σ → MvPolynomial τ ℝ)
    (hβ : ∀ i, β i ∈ weightedSupportLE v (w i))
    (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) (hp : F.realification.Adapted w p) :
    F.realSymbolOfPolynomial b ω hF v (realChartSubstitute β p) =
      F.realSymbolHomogeneousPullback b ω hF w v
        (fun i => weightedHomogeneousComponent v (w i) (β i))
        (F.realSymbolOfPolynomial b ω hF w p) := by
  rw [F.realSymbolOfPolynomial_chart_eq_top b ω hF w v β hβ p hp]
  exact F.realSymbolOfPolynomial_homogeneousChart b ω hF w v _
    (fun _i => weightedHomogeneousComponent_isWeightedHomogeneous _ _) p

theorem realPolynomialSymbolHom_weightedAdaptedRealChart
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (w : σ → ℕ) (v : τ → ℕ) (β : σ → MvPolynomial τ ℝ)
    (hβ : ∀ i, β i ∈ weightedSupportLE v (w i))
    (g : (F.realification.adaptedPolynomialFiltration w).Group) :
    F.realPolynomialSymbolHom b ω hF v (F.weightedAdaptedRealChartHom w v β hβ g) =
      F.realSymbolHomogeneousPullbackHom b ω hF w v
        (fun i => weightedHomogeneousComponent v (w i) (β i))
        (fun _i => weightedHomogeneousComponent_isWeightedHomogeneous _ _)
        (F.realPolynomialSymbolHom b ω hF w g) := by
  apply NilpotentLieBCHGroup.ext
  change F.realSymbolOfPolynomial b ω hF v
      ((F.weightedAdaptedRealChartHom w v β hβ g).coord :
        VectorPolynomial τ ℚ (ℝ ⊗[ℚ] L)) = _
  rw [F.weightedAdaptedRealChartHom_coord]
  exact F.realSymbolOfPolynomial_inhomogeneousChart b ω hF w v β hβ _
    ((F.realification.mem_adaptedSubmodule w _).mp g.coord.property)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

theorem weightedRealChart_comp_support
    {σ τ υ : Type*} (w : σ → ℕ) (v : τ → ℕ) (u : υ → ℕ)
    (β : σ → MvPolynomial τ ℝ) (γ : τ → MvPolynomial υ ℝ)
    (hβ : ∀ i, β i ∈ weightedSupportLE v (w i))
    (hγ : ∀ i, γ i ∈ weightedSupportLE u (v i)) :
    ∀ i, MvPolynomial.aeval γ (β i) ∈ weightedSupportLE u (w i) :=
  fun i => weightedSupportLE_aeval v u γ hγ (hβ i)

namespace NilpotentLieFiltration
open VectorPolynomial
open scoped TensorProduct

variable {σ τ υ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s)

attribute [local irreducible] realChartSubstitute weightedAdaptedRealChartLie weightedAdaptedRealChartHom

theorem weightedAdaptedRealChartLie_comp
    (w : σ → ℕ) (v : τ → ℕ) (u : υ → ℕ)
    (β : σ → MvPolynomial τ ℝ) (γ : τ → MvPolynomial υ ℝ)
    (hβ : ∀ i, β i ∈ weightedSupportLE v (w i))
    (hγ : ∀ i, γ i ∈ weightedSupportLE u (v i))
    (hcomp : ∀ i, MvPolynomial.aeval γ (β i) ∈ weightedSupportLE u (w i))
    (p : F.realification.adaptedLieSubalgebra w) :
    F.weightedAdaptedRealChartLie w u (fun i => MvPolynomial.aeval γ (β i)) hcomp p =
      F.weightedAdaptedRealChartLie v u γ hγ (F.weightedAdaptedRealChartLie w v β hβ p) := by
  apply Subtype.ext
  simp only [weightedAdaptedRealChartLie_coe]
  exact (realChartSubstitute_comp β γ _).symm

theorem weightedAdaptedRealChartHom_comp
    (w : σ → ℕ) (v : τ → ℕ) (u : υ → ℕ)
    (β : σ → MvPolynomial τ ℝ) (γ : τ → MvPolynomial υ ℝ)
    (hβ : ∀ i, β i ∈ weightedSupportLE v (w i))
    (hγ : ∀ i, γ i ∈ weightedSupportLE u (v i))
    (hcomp : ∀ i, MvPolynomial.aeval γ (β i) ∈ weightedSupportLE u (w i))
    (g : (F.realification.adaptedPolynomialFiltration w).Group) :
    F.weightedAdaptedRealChartHom w u (fun i => MvPolynomial.aeval γ (β i)) hcomp g =
      F.weightedAdaptedRealChartHom v u γ hγ (F.weightedAdaptedRealChartHom w v β hβ g) := by
  apply NilpotentLieBCHGroup.ext
  apply Subtype.ext
  simp only [weightedAdaptedRealChartHom_coord]
  exact (realChartSubstitute_comp β γ _).symm

theorem weightedAdaptedRealChartHom_comp_eq
    (w : σ → ℕ) (v : τ → ℕ) (u : υ → ℕ)
    (β : σ → MvPolynomial τ ℝ) (γ : τ → MvPolynomial υ ℝ)
    (hβ : ∀ i, β i ∈ weightedSupportLE v (w i))
    (hγ : ∀ i, γ i ∈ weightedSupportLE u (v i)) :
    F.weightedAdaptedRealChartHom w u (fun i => MvPolynomial.aeval γ (β i))
      (weightedRealChart_comp_support w v u β γ hβ hγ) =
      (F.weightedAdaptedRealChartHom v u γ hγ).comp
        (F.weightedAdaptedRealChartHom w v β hβ) := by
  apply MonoidHom.ext
  intro g
  exact F.weightedAdaptedRealChartHom_comp w v u β γ hβ hγ _ g

end NilpotentLieFiltration
end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration
open Module VectorPolynomial MvPolynomial

variable {σ τ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem realSymbolHomogeneousPullback_mem_pointwise
    (w : σ → ℕ) (v : τ → ℕ) (β : σ → MvPolynomial τ ℝ)
    (hβ : ∀ i, (β i).IsWeightedHomogeneous v (w i))
    (U : LieSubalgebra ℚ F.AssociatedGraded) (P : F.RealPolynomialSymbolGroup w)
    (hP : P.coord ∈ realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF w U)) :
    (F.realSymbolHomogeneousPullbackHom b ω hF w v β hβ P).coord ∈
      realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF v U) := by
  apply (F.mem_real_symbolPointwiseSubalgebra_iff_values b ω hF v U _).mpr
  intro t
  rw [F.realSymbolHomogeneousPullbackHom_coord,
    F.realGradedSymbolPolynomial_homogeneousPullback b ω hF w v β hβ,
    eval₂_realChartSubstitute]
  exact (F.mem_real_symbolPointwiseSubalgebra_iff_values b ω hF w U P.coord).mp hP _

theorem realSymbolFactorization_weightedChart
    (w : σ → ℕ) (v : τ → ℕ) (β : σ → MvPolynomial τ ℝ)
    (hβ : ∀ i, β i ∈ weightedSupportLE v (w i))
    (U : LieSubalgebra ℚ F.AssociatedGraded)
    (g : (F.realification.adaptedPolynomialFiltration w).Group)
    (E P R : F.RealPolynomialSymbolGroup w)
    (hfactor : E * P * R = F.realPolynomialSymbolHom b ω hF w g)
    (hP : P.coord ∈ realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF w U)) :
    let pull := F.realSymbolHomogeneousPullbackHom b ω hF w v
      (fun i => weightedHomogeneousComponent v (w i) (β i))
      (fun _i => weightedHomogeneousComponent_isWeightedHomogeneous _ _)
    pull E * pull P * pull R = F.realPolynomialSymbolHom b ω hF v
      (F.weightedAdaptedRealChartHom w v β hβ g) ∧
    (pull P).coord ∈ realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF v U) := by
  dsimp only
  constructor
  · rw [F.realPolynomialSymbolHom_weightedAdaptedRealChart b ω hF w v β hβ g,
      ← map_mul, ← map_mul, hfactor]
  · exact F.realSymbolHomogeneousPullback_mem_pointwise b ω hF w v _ _ U P hP

theorem realSymbolFactorization_integerChart
    (w : σ → ℕ) (v : τ → ℕ) (β : σ → MvPolynomial τ ℤ)
    (hβ : ∀ i, MvPolynomial.map (Int.castRingHom ℝ) (β i) ∈ weightedSupportLE v (w i))
    (U : LieSubalgebra ℚ F.AssociatedGraded)
    (g : (F.realification.adaptedPolynomialFiltration w).Group)
    (E P R : F.RealPolynomialSymbolGroup w)
    (hfactor : E * P * R = F.realPolynomialSymbolHom b ω hF w g)
    (hP : P.coord ∈ realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF w U))
    (q : ℕ) (hR : F.SymbolRationalGrid b ω hF w q R) :
    let pull := F.realSymbolHomogeneousPullbackHom b ω hF w v
      (fun i => weightedHomogeneousComponent v (w i) (MvPolynomial.map (Int.castRingHom ℝ) (β i)))
      (fun _i => weightedHomogeneousComponent_isWeightedHomogeneous _ _)
    pull E * pull P * pull R = F.realPolynomialSymbolHom b ω hF v
      (F.weightedAdaptedRealChartHom w v (fun i => MvPolynomial.map (Int.castRingHom ℝ) (β i)) hβ g) ∧
    (pull P).coord ∈ realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF v U) ∧
    F.SymbolRationalGrid b ω hF v q (pull R) := by
  obtain ⟨hprod, hmid⟩ := F.realSymbolFactorization_weightedChart b ω hF w v
    (fun i => MvPolynomial.map (Int.castRingHom ℝ) (β i)) hβ U g E P R hfactor hP
  exact ⟨hprod, hmid, F.symbolRationalGrid_integerTopPullback b ω hF w v β q R hR⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial MvPolynomial
open scoped TensorProduct

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom realPolynomialSymbolLift

variable {σ τ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem adaptedPolynomialRealValueHom_weightedChart
    (w : σ → ℕ) (v : τ → ℕ) (β : σ → MvPolynomial τ ℝ)
    (hβ : ∀ i, β i ∈ weightedSupportLE v (w i))
    (g : (F.realification.adaptedPolynomialFiltration w).Group) (t : τ → ℝ) :
    F.adaptedPolynomialRealValueHom v t (F.weightedAdaptedRealChartHom w v β hβ g) =
      F.adaptedPolynomialRealValueHom w (fun i => MvPolynomial.eval t (β i)) g := by
  apply NilpotentLieBCHGroup.ext
  rw [F.adaptedPolynomialRealValueHom_coord, F.weightedAdaptedRealChartHom_coord,
    eval₂_realChartSubstitute, F.adaptedPolynomialRealValueHom_coord]

theorem adaptedPolynomialRealValueHom_weightedChart_eq_of_fixed
    (w : σ → ℕ) (β : σ → MvPolynomial σ ℝ)
    (hβ : ∀ i, β i ∈ weightedSupportLE w (w i))
    (g : (F.realification.adaptedPolynomialFiltration w).Group) (t : σ → ℝ)
    (ht : ∀ i, MvPolynomial.eval t (β i) = t i) :
    F.adaptedPolynomialRealValueHom w t (F.weightedAdaptedRealChartHom w w β hβ g) =
      F.adaptedPolynomialRealValueHom w t g := by
  rw [F.adaptedPolynomialRealValueHom_weightedChart, funext ht]

variable (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem realSymbolHomogeneousPullback_mem_of_range
    (w : σ → ℕ) (v : τ → ℕ) (β : σ → MvPolynomial τ ℝ)
    (hβ : ∀ i, (β i).IsWeightedHomogeneous v (w i))
    (W : LieSubalgebra ℚ F.AssociatedGraded)
    (K : Set (σ → ℝ)) (P : F.RealPolynomialSymbolGroup w)
    (hP : ∀ t ∈ K, eval₂ t (F.realGradedSymbolPolynomial b ω hF w P.coord) ∈
      W.toSubmodule.baseChange ℝ)
    (hK : ∀ t : τ → ℝ, (fun i => MvPolynomial.eval t (β i)) ∈ K) :
    (F.realSymbolHomogeneousPullbackHom b ω hF w v β hβ P).coord ∈
      realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF v W) := by
  apply (F.mem_real_symbolPointwiseSubalgebra_iff_values b ω hF v W _).mpr
  intro t
  rw [F.realSymbolHomogeneousPullbackHom_coord,
    F.realGradedSymbolPolynomial_homogeneousPullback b ω hF w v β hβ,
    eval₂_realChartSubstitute]
  exact hP _ (hK t)

theorem exists_global_native_factors_of_symbol [Fintype ι]
    (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (W : LieSubalgebra ℚ F.AssociatedGraded)
    (g : (F.realification.adaptedPolynomialFiltration w).Group)
    (E R : F.RealPolynomialSymbolGroup w)
    (hfast : (E⁻¹ * F.realPolynomialSymbolHom b ω hF w g * R⁻¹).coord ∈
      realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF w W)) :
    ∃ (a : ℝ ⊗[ℚ] L) (v : L)
      (e middle r : (F.realification.adaptedPolynomialFiltration w).Group)
      (q : (F.gradedRefiltration W).realification.PolynomialOrbit w),
      (∀ i, 0 ≤ (b.baseChange ℝ).repr a i ∧ (b.baseChange ℝ).repr a i < 1) ∧
      (∀ i, ∃ z : ℤ, b.repr v i = z) ∧
      e = F.realPolynomialSymbolLift b ω hF w E *
        F.realification.adaptedConstantGroupHom w ⟨a⟩ ∧
      r = F.realification.adaptedConstantGroupHom w ⟨(1 : ℝ) ⊗ₜ[ℚ] v⟩ *
        F.realPolynomialSymbolLift b ω hF w R ∧
      e * middle * r = g ∧
      F.realPolynomialSymbolHom b ω hF w e = E ∧
      F.realPolynomialSymbolHom b ω hF w r = R ∧
      coefficients (middle.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 ∈
        F.realification.layer 2 ∧
      VectorPolynomial.map
        (realLieHomToRat (realificationLieHom (F.gradedRefiltrationSubalgebra W).incl)).toLinearMap
        q.log = (middle.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) ∧
      ∀ t : σ → ℝ, NilpotentLieBCHGroup.realificationMap
        (hnil := (F.gradedRefiltration W).lowerCentralSeries_eq_bot)
        (hM := F.lowerCentralSeries_eq_bot) (F.gradedRefiltrationSubalgebra W).incl
        ((F.gradedRefiltration W).realification.polynomialOrbitRealEval w t q) =
          F.adaptedPolynomialRealValueHom w t middle := by
  let e₀ := F.realPolynomialSymbolLift b ω hF w E
  let r₀ := F.realPolynomialSymbolLift b ω hF w R
  let p₀ := e₀⁻¹ * g * r₀⁻¹
  have hsym : F.realPolynomialSymbolHom b ω hF w p₀ =
      E⁻¹ * F.realPolynomialSymbolHom b ω hF w g * R⁻¹ := by
    simp only [p₀, map_mul, map_inv, e₀, r₀, F.realPolynomialSymbolHom_lift]
  obtain ⟨a, v, e, middle, r, ha, hv, he, hr, hprod, hesym, hp, hrsym, hconstant⟩ :=
    F.exists_fractional_integral_polynomial_normalization b ω hF w e₀ p₀ r₀
  have hprod' : e * middle * r = g := hprod.trans (by dsimp only [p₀]; group)
  have hfirst : coefficients (middle.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 ∈
      F.realGradedRefiltrationLayer W 1 :=
    Submodule.baseChange_mono ℝ (F.layer_succ_le_gradedRefiltrationLayer W 1) hconstant
  have hpfast : (F.realPolynomialSymbolHom b ω hF w middle).coord ∈
      realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF w W) := by
    rw [hp, hsym]
    exact hfast
  rw [F.realPolynomialSymbolHom_coord] at hpfast
  obtain ⟨q, hq, hvalues⟩ := F.exists_native_pointwise_refiltered_orbit_of_constant W
    b ω hF w hw middle.coord hfirst
    ((F.mem_real_symbolPointwiseSubalgebra_iff_values b ω hF w W _).mp hpfast)
  refine ⟨a, v, e, middle, r, q, ha, hv, he, hr, hprod', ?_, ?_, hconstant, hq, hvalues⟩
  · exact hesym.trans (F.realPolynomialSymbolHom_lift b ω hF w E)
  · exact hrsym.trans (F.realPolynomialSymbolHom_lift b ω hF w R)

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialPatchMarkedChartRestoration
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial
open scoped TensorProduct

variable {σ τ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s)

noncomputable def polynomialOrbitRealChart
    (w : σ → ℕ) (v : τ → ℕ) (β : σ → MvPolynomial τ ℝ)
    (hβ : ∀ i, β i ∈ weightedSupportLE v (w i))
    (g : F.realification.PolynomialOrbit w) : F.realification.PolynomialOrbit v :=
  polynomialOrbitOfLog (realChartSubstitute β g.log)
    (F.adapted_realChartSubstitute_weightedSupport w v β hβ g.adapted)

attribute [local irreducible] realChartSubstitute

@[simp] theorem polynomialOrbitRealChart_log
    (w : σ → ℕ) (v : τ → ℕ) (β : σ → MvPolynomial τ ℝ)
    (hβ : ∀ i, β i ∈ weightedSupportLE v (w i))
    (g : F.realification.PolynomialOrbit w) :
    (F.polynomialOrbitRealChart w v β hβ g).log = realChartSubstitute β g.log := by
  unfold polynomialOrbitRealChart
  exact polynomialOrbitOfLog_log _ _

attribute [local irreducible] polynomialOrbitRealChart

theorem polynomialOrbitRealChart_realEval
    (w : σ → ℕ) (v : τ → ℕ) (β : σ → MvPolynomial τ ℝ)
    (hβ : ∀ i, β i ∈ weightedSupportLE v (w i))
    (g : F.realification.PolynomialOrbit w) (x : τ → ℝ) :
    F.realification.polynomialOrbitRealEval v x (F.polynomialOrbitRealChart w v β hβ g) =
      F.realification.polynomialOrbitRealEval w (fun i => MvPolynomial.eval x (β i)) g := by
  apply NilpotentLieBCHGroup.ext
  simp only [polynomialOrbitRealEval_coord, polynomialOrbitRealChart_log]
  exact eval₂_realChartSubstitute β x g.log

end Erdos3.NilpotentLieFiltration

namespace Erdos3.PolynomialPatch

variable {σ τ ξ : Type*} {s d : ℕ} (A : PolynomialPatch σ s d)

noncomputable def ofWeightedChartShearOrbit (w : ξ → ℕ)
    (β : ξ → MvPolynomial τ ℝ)
    (hβ : ∀ i, β i ∈ weightedSupportLE (fun _ : τ => 1) (w i))
    (g : (polynomialShearFiltration A.weight s A.weight_le).realification.PolynomialOrbit w) :
    PolynomialPatch τ s d :=
  A.ofShearOrbit ((polynomialShearFiltration A.weight s A.weight_le).polynomialOrbitRealChart
    w (fun _ : τ => 1) β hβ g)

@[simp] theorem ofWeightedChartShearOrbit_weight (w : ξ → ℕ)
    (β : ξ → MvPolynomial τ ℝ)
    (hβ : ∀ i, β i ∈ weightedSupportLE (fun _ : τ => 1) (w i))
    (g : (polynomialShearFiltration A.weight s A.weight_le).realification.PolynomialOrbit w) :
    (A.ofWeightedChartShearOrbit w β hβ g).weight = A.weight := rfl

@[simp] theorem ofWeightedChartShearOrbit_kernel (w : ξ → ℕ)
    (β : ξ → MvPolynomial τ ℝ)
    (hβ : ∀ i, β i ∈ weightedSupportLE (fun _ : τ => 1) (w i))
    (g : (polynomialShearFiltration A.weight s A.weight_le).realification.PolynomialOrbit w) :
    (A.ofWeightedChartShearOrbit w β hβ g).kernel = A.kernel := rfl

theorem ofWeightedChartShearOrbit_value (w : ξ → ℕ)
    (β : ξ → MvPolynomial τ ℝ)
    (hβ : ∀ i, β i ∈ weightedSupportLE (fun _ : τ => 1) (w i))
    (g : (polynomialShearFiltration A.weight s A.weight_le).realification.PolynomialOrbit w)
    (x : τ → ℝ) :
    (A.ofWeightedChartShearOrbit w β hβ g).value x =
      A.shearObservable (QuotientGroup.mk
        ((polynomialShearFiltration A.weight s A.weight_le).realification.polynomialOrbitRealEval
          w (fun i => MvPolynomial.eval x (β i)) g)) := by
  rw [ofWeightedChartShearOrbit, ofShearOrbit_value_real,
    NilpotentLieFiltration.polynomialOrbitRealChart_realEval]

theorem ofWeightedChartShearOrbit_shearGroupLift (w : ξ → ℕ)
    (β : ξ → MvPolynomial τ ℝ)
    (hβ : ∀ i, β i ∈ weightedSupportLE (fun _ : τ => 1) (w i))
    (g : (polynomialShearFiltration A.weight s A.weight_le).realification.PolynomialOrbit w)
    (x : τ → ℝ) :
    (A.ofWeightedChartShearOrbit w β hβ g).form.shearGroupLift s A.weight_le x =
      (polynomialShearFiltration A.weight s A.weight_le).realification.polynomialOrbitRealEval
        w (fun i => MvPolynomial.eval x (β i)) g := by
  change (A.ofShearOrbit ((polynomialShearFiltration A.weight s A.weight_le).polynomialOrbitRealChart
    w (fun _ : τ => 1) β hβ g)).form.shearGroupLift s A.weight_le x = _
  rw [ofShearOrbit_shearGroupLift_real,
    NilpotentLieFiltration.polynomialOrbitRealChart_realEval]

end Erdos3.PolynomialPatch

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial
open scoped TensorProduct

variable {σ τ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s)

attribute [local irreducible] realChartSubstitute polynomialOrbitRealChart
  weightedAdaptedRealChartHom polynomialOrbitCoordinates

theorem polynomialOrbitRealChart_polynomialCoordinates
    (w : σ → ℕ) (v : τ → ℕ) (β : σ → MvPolynomial τ ℝ)
    (hβ : ∀ i, β i ∈ weightedSupportLE v (w i))
    (g : F.realification.PolynomialOrbit w) :
    F.realification.polynomialOrbitCoordinates v
      (F.polynomialOrbitRealChart w v β hβ g) =
    F.weightedAdaptedRealChartHom w v β hβ
      (F.realification.polynomialOrbitCoordinates w g) := by
  apply NilpotentLieBCHGroup.ext
  apply Subtype.ext
  rw [F.realification.polynomialOrbitCoordinates_log, F.polynomialOrbitRealChart_log,
    F.weightedAdaptedRealChartHom_coord, F.realification.polynomialOrbitCoordinates_log]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.PolynomialPatch

open Module VectorPolynomial
open scoped TensorProduct

variable {σ τ ξ κ M : Type*} [LieRing M] [LieAlgebra ℚ M]
    {s d t : ℕ} (A : PolynomialPatch σ s d)
    (G : NilpotentLieFiltration M t)
    (φ : PolynomialShearLieAlgebra A.weight ℚ →ₗ⁅ℚ⁆ M)

local notation "F" => polynomialShearFiltration A.weight s A.weight_le

theorem exists_marked_chart_restoration
    (hφ : ∀ j, ∀ y ∈ (F).layer j, φ y ∈ G.layer j)
    (c : Basis κ ℚ M) (v : κ → ℕ)
    (hG : ∀ j, G.layer j = Submodule.span ℚ (c '' {k | j ≤ v k}))
    (hsurj : ∀ j, ∀ y ∈ G.layer j, ∃ z ∈ (F).layer j, φ z = y)
    (w : ξ → ℕ) (β : ξ → MvPolynomial τ ℝ)
    (hβ : ∀ i, β i ∈ weightedSupportLE (fun _ : τ => 1) (w i))
    (g : (F).realification.PolynomialOrbit w)
    (q : G.realification.PolynomialOrbit w) :
    ∃ restored : (F).realification.PolynomialOrbit w,
      map ((realificationLieHom φ).toLinearMap.restrictScalars ℚ) restored.log = q.log ∧
      (∀ x : τ → ℝ, NilpotentLieBCHGroup.realificationMap
        (hnil := (F).lowerCentralSeries_eq_bot) (hM := G.lowerCentralSeries_eq_bot) φ
          ((A.ofWeightedChartShearOrbit w β hβ restored).form.shearGroupLift s A.weight_le x) =
            G.realification.polynomialOrbitRealEval w
              (fun i => MvPolynomial.eval x (β i)) q) ∧
      ∀ x : τ → ℝ, NilpotentLieBCHGroup.realificationMap
        (hnil := (F).lowerCentralSeries_eq_bot) (hM := G.lowerCentralSeries_eq_bot) φ
          ((F).realification.polynomialOrbitRealEval w
            (fun i => MvPolynomial.eval x (β i)) g) =
              G.realification.polynomialOrbitRealEval w
                (fun i => MvPolynomial.eval x (β i)) q →
        (A.ofWeightedChartShearOrbit w β hβ restored).value x =
          (A.ofWeightedChartShearOrbit w β hβ g).value x := by
  obtain ⟨restored, hmap, hmark, hkeep⟩ :=
    (F).exists_formal_marked_orbit_restoration G φ hφ c v hG hsurj w g q
  refine ⟨restored, hmap, ?_, ?_⟩
  · intro x
    rw [ofWeightedChartShearOrbit_shearGroupLift]
    exact hmark _
  · intro x hx
    rw [ofWeightedChartShearOrbit_value, ofWeightedChartShearOrbit_value]
    rw [hkeep _ hx]

end Erdos3.PolynomialPatch

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.PolynomialPatchWeightedChartNiltest
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialPatch

open scoped NNReal TensorProduct

variable {σ : Type*} {s d : ℕ} (A : PolynomialPatch σ s d)
  [Fintype (PolynomialShearIndex A.weight)]
  [TopologicalSpace (ℝ ⊗[ℚ] PolynomialShearLieAlgebra A.weight ℚ)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialShearLieAlgebra A.weight ℚ)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialShearLieAlgebra A.weight ℚ)]
  [T2Space (ℝ ⊗[ℚ] PolynomialShearLieAlgebra A.weight ℚ)]

noncomputable def shearNiltest (M : ℝ≥0)
    (hA : ∀ i, realPolynomialMass (A.form.center i) ≤ M) :
    (polynomialShearNilmanifold A.weight s A.weight_le).Niltest (fun _ : σ => 1) where
  orbit := A.shearOrbit
  observable z := (A.shearObservable z : ℂ)
  normBound := 1
  lipBound := A.shearObservableLipBound M
  norm_le z := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, NNReal.coe_one] using A.abs_shearObservable_le_one z
  lipschitz := by
    let : MetricSpace ((polynomialShearFiltration A.weight s A.weight_le).realification.Group ⧸
      polynomialShearRealLattice s A.weight_le) :=
      (polynomialShearNilmanifold A.weight s A.weight_le).metricSpace
    change LipschitzWith (A.shearObservableLipBound M)
      (fun z : (polynomialShearFiltration A.weight s A.weight_le).realification.Group ⧸
        polynomialShearRealLattice s A.weight_le => (A.shearObservable z : ℂ))
    simpa only [one_mul, Function.comp_def] using
      Complex.isometry_ofReal.lipschitzWith.comp (A.shearObservable_lipschitz M hA)

theorem shearNiltest_unitInterval (M : ℝ≥0)
    (hA : ∀ i, realPolynomialMass (A.form.center i) ≤ M) :
    (A.shearNiltest M hA).UnitIntervalValued := by
  intro z
  exact ⟨rfl, A.shearObservable_mem_Icc z⟩

theorem shearNiltest_eval (M : ℝ≥0)
    (hA : ∀ i, realPolynomialMass (A.form.center i) ≤ M) (t : σ → ℤ) :
    (A.shearNiltest M hA).eval t = (A.value (fun i => (t i : ℝ)) : ℂ) := by
  exact congrArg (fun r : ℝ => (r : ℂ)) (A.value_integer_eq_shearOrbit_observable t).symm

theorem shearNiltest_complexity (M : ℝ≥0)
    (hA : ∀ i, realPolynomialMass (A.form.center i) ≤ M) {p : ℝ}
    (hgeometry : (polynomialShearNilmanifold A.weight s A.weight_le).GeometryComplexityLE p)
    (hbound : Real.log (3 + (A.shearObservableLipBound M : ℝ)) ≤ p) :
    (A.shearNiltest M hA).ComplexityLE p := by
  exact ⟨hgeometry, by simpa only [shearNiltest, NNReal.coe_one, show (2 : ℝ) + 1 = 3 by norm_num] using hbound⟩

end Erdos3.PolynomialPatch

end

section

namespace Erdos3.PolynomialSlots

variable {X Y : Type*} {d s : ℕ} {w : Fin d → ℕ}

theorem shearObservable_eval_lift (B : PolynomialSlots X d w) (A : PolynomialSlots Y d w)
    (hw : Monotone w) (hpos : ∀ i, 1 ≤ w i) (hs : ∀ i, w i ≤ s)
    (Φ : PatchKernel d) (t : Y → ℝ) :
    let P : PolynomialPatch X s d := ⟨w, hpos, hs, hw, B, Φ⟩
    P.shearObservable (QuotientGroup.mk (A.shearGroupLift s hs t)) =
      (B.shearTransformedSlots hw (A.loweringAt t)).patchValue Φ := by
  intro P
  change polynomialShearOrbitSum w s hs P.shearKernel (A.shearGroupLift s hs t) = _
  rw [P.shearOrbitSum_eq_patchValue]
  simp only [P, shearGroupLift, MulEquiv.apply_symm_apply, inv_inv]

theorem shearObservable_eval_orbit [Fintype (PolynomialShearIndex w)]
    (B : PolynomialSlots X d w) (A : PolynomialSlots Y d w)
    (hw : Monotone w) (hpos : ∀ i, 1 ≤ w i) (hs : ∀ i, w i ≤ s)
    (Φ : PatchKernel d) (t : Y → ℝ) :
    let P : PolynomialPatch X s d := ⟨w, hpos, hs, hw, B, Φ⟩
    P.shearObservable (QuotientGroup.mk
      ((polynomialShearFiltration w s hs).realification.polynomialOrbitRealEval
        (fun _ : Y => 1) t (A.shearPolynomialOrbit s hs))) =
      (B.shearTransformedSlots hw (A.loweringAt t)).patchValue Φ := by
  rw [A.shearPolynomialOrbit_realEval]
  exact shearObservable_eval_lift B A hw hpos hs Φ t

end Erdos3.PolynomialSlots

end

section

namespace Erdos3

open scoped NNReal TensorProduct

theorem exists_normalized_patch_niltest_budget (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ : Type*} [Fintype σ] {d : ℕ} (A : PolynomialPatch σ s d)
      [Fintype (PolynomialShearIndex A.weight)]
      [TopologicalSpace (ℝ ⊗[ℚ] PolynomialShearLieAlgebra A.weight ℚ)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialShearLieAlgebra A.weight ℚ)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialShearLieAlgebra A.weight ℚ)]
      [T2Space (ℝ ⊗[ℚ] PolynomialShearLieAlgebra A.weight ℚ)] (p : ℝ),
      0 ≤ p → (Fintype.card σ : ℝ) ≤ p → (d : ℝ) ≤ p →
      (∀ i α, |(A.form.center i).coeff α| ≤ 1 / 2) →
      (A.kernel.lip : ℝ) ≤ Real.exp p →
      ∃ T : (polynomialShearNilmanifold A.weight s A.weight_le).Niltest (fun _ : σ => 1),
        T.UnitIntervalValued ∧ T.ComplexityLE ((p + 2) ^ C) ∧
        ∀ x : σ → ℤ, T.eval x = (A.value (fun i => (x i : ℝ)) : ℂ) := by
  obtain ⟨a, ha, hlog⟩ := exists_bchLogMetricConstant_exp_bound s
  obtain ⟨C, hC, hbudget⟩ := exists_shear_parameter_budget s a
  refine ⟨C, hC, ?_⟩
  intro σ _ d A _ _ _ _ _ p hp hn hd hA hLip
  let D := Fintype.card (PolynomialShearIndex A.weight)
  let M : ℝ≥0 := ((s + 1) * (Fintype.card σ + d + 1) ^ s : ℕ)
  have hD : D ≤ d * (d + 1) ^ s := by
    simpa only [Fintype.card_fin] using
      polynomialShearIndex_card_le A.weight s
        (fun i => lt_of_lt_of_le Nat.zero_lt_one (A.weight_pos i)) A.weight_le
  obtain ⟨t, ht, hpt, hgeom, hMt, htotal⟩ := hbudget (Fintype.card σ) d D p hp hn hd hD
  have hmass (i) : realPolynomialMass (A.form.center i) ≤ M :=
    A.form.center_mass_le_of_normalized A.weight_pos s A.weight_le hA i
  have hDt : (D : ℝ) ≤ t := by
    have hle : D ≤ D + s.factorial + 2 * s + 1 := by omega
    exact (Nat.cast_le.mpr hle).trans hgeom
  have hHt : ((2 * s + 1 : ℕ) : ℝ) ≤ t := by
    have hle : 2 * s + 1 ≤ D + s.factorial + 2 * s + 1 := by omega
    exact (Nat.cast_le.mpr hle).trans hgeom
  have hHexp : ((2 * s + 1 : ℕ) : ℝ) ≤ Real.exp t :=
    hHt.trans (by linarith [Real.add_one_le_exp t])
  have hClog := hlog D (2 * s + 1) t ht hDt hHexp
  have hv : 0 ≤ (t + a) ^ a + 1 := by positivity
  have hObs := shearObservable_log_bound A M hp hv hLip hClog
  have hK := shearKernelLogBudget_nonneg s d M.coe_nonneg hp
  have hT := shearActionLogBudget_nonneg s d M.coe_nonneg
  change t + shearKernelLogBudget s d M p + shearActionLogBudget s d M +
    (t + a) ^ a + 4 ≤ (p + 2) ^ C at htotal
  have htP : t ≤ (p + 2) ^ C := by linarith [pow_nonneg (by positivity : 0 ≤ t + a) a]
  have hgeometry : (polynomialShearNilmanifold A.weight s A.weight_le).GeometryComplexityLE
      ((p + 2) ^ C) :=
    RationalFilteredNilmanifold.GeometryComplexityLE.mono
      (polynomialShearNilmanifold A.weight s A.weight_le)
      (polynomialShearNilmanifold_complexity_budget A.weight s
        (fun i => lt_of_lt_of_le Nat.zero_lt_one (A.weight_pos i)) A.weight_le)
      (hgeom.trans htP)
  refine ⟨A.shearNiltest M hmass, A.shearNiltest_unitInterval M hmass,
    A.shearNiltest_complexity M hmass hgeometry ?_, A.shearNiltest_eval M hmass⟩
  linarith

end Erdos3

end

section

namespace Erdos3

open scoped NNReal TensorProduct

namespace PolynomialPatch

variable {X Y : Type*} {s d : ℕ} (P : PolynomialPatch X s d)
  [Fintype (PolynomialShearIndex P.weight)]
  [TopologicalSpace (ℝ ⊗[ℚ] PolynomialShearLieAlgebra P.weight ℚ)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialShearLieAlgebra P.weight ℚ)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialShearLieAlgebra P.weight ℚ)]
  [T2Space (ℝ ⊗[ℚ] PolynomialShearLieAlgebra P.weight ℚ)]

noncomputable def fixedObservableNiltest (M : ℝ≥0)
    (hP : ∀ i, realPolynomialMass (P.form.center i) ≤ M)
    (A : PolynomialSlots Y d P.weight) :
    (polynomialShearNilmanifold P.weight s P.weight_le).Niltest (fun _ : Y => 1) where
  orbit := A.shearPolynomialOrbit s P.weight_le
  observable := (P.shearNiltest M hP).observable
  normBound := 1
  lipBound := P.shearObservableLipBound M
  norm_le := (P.shearNiltest M hP).norm_le
  lipschitz := (P.shearNiltest M hP).lipschitz

theorem fixedObservableNiltest_unitInterval (M : ℝ≥0)
    (hP : ∀ i, realPolynomialMass (P.form.center i) ≤ M)
    (A : PolynomialSlots Y d P.weight) :
    (P.fixedObservableNiltest M hP A).UnitIntervalValued :=
  P.shearNiltest_unitInterval M hP

theorem fixedObservableNiltest_eval (M : ℝ≥0)
    (hP : ∀ i, realPolynomialMass (P.form.center i) ≤ M)
    (A : PolynomialSlots Y d P.weight) (t : Y → ℤ) :
    (P.fixedObservableNiltest M hP A).eval t =
      ((P.form.shearTransformedSlots P.weight_mono
        (A.loweringAt (fun i => (t i : ℝ)))).patchValue P.kernel : ℂ) := by
  change (P.shearObservable (QuotientGroup.mk
    ((polynomialShearFiltration P.weight s P.weight_le).realification.polynomialOrbitEval
      (fun _ : Y => 1) t (A.shearPolynomialOrbit s P.weight_le))) : ℂ) = _
  rw [← NilpotentLieFiltration.polynomialOrbitRealEval_integer]
  exact congrArg (fun r : ℝ => (r : ℂ))
    (PolynomialSlots.shearObservable_eval_orbit P.form A P.weight_mono P.weight_pos P.weight_le P.kernel _)

theorem fixedObservableNiltest_complexity (M : ℝ≥0)
    (hP : ∀ i, realPolynomialMass (P.form.center i) ≤ M)
    (A : PolynomialSlots Y d P.weight) {p : ℝ}
    (h : (P.shearNiltest M hP).ComplexityLE p) :
    (P.fixedObservableNiltest M hP A).ComplexityLE p := h

theorem exists_fixed_observable_family {Ω : Type*} (M : ℝ≥0)
    (hP : ∀ i, realPolynomialMass (P.form.center i) ≤ M)
    (A : Ω → PolynomialSlots Y d P.weight) {p : ℝ}
    (hp : (P.shearNiltest M hP).ComplexityLE p) :
    ∃ (F : (polynomialShearNilmanifold P.weight s P.weight_le).Space → ℂ)
      (tests : Ω → (polynomialShearNilmanifold P.weight s P.weight_le).Niltest (fun _ : Y => 1)),
      (∀ a, (tests a).observable = F ∧ (tests a).UnitIntervalValued ∧ (tests a).ComplexityLE p) ∧
      ∀ a t, ((tests a).eval t).re =
        (P.form.shearTransformedSlots P.weight_mono
          ((A a).loweringAt (fun i => (t i : ℝ)))).patchValue P.kernel := by
  refine ⟨(P.shearNiltest M hP).observable, fun a => P.fixedObservableNiltest M hP (A a), ?_, ?_⟩
  · intro a
    exact ⟨rfl, P.fixedObservableNiltest_unitInterval M hP (A a),
      P.fixedObservableNiltest_complexity M hP (A a) hp⟩
  · intro a t
    exact congrArg Complex.re (P.fixedObservableNiltest_eval M hP (A a) t)

end PolynomialPatch

theorem exists_mass_bounded_patch_niltest_budget (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {X : Type*} {d : ℕ} (P : PolynomialPatch X s d)
      [Fintype (PolynomialShearIndex P.weight)]
      [TopologicalSpace (ℝ ⊗[ℚ] PolynomialShearLieAlgebra P.weight ℚ)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialShearLieAlgebra P.weight ℚ)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialShearLieAlgebra P.weight ℚ)]
      [T2Space (ℝ ⊗[ℚ] PolynomialShearLieAlgebra P.weight ℚ)]
      (M : ℝ≥0) (hP : ∀ i, realPolynomialMass (P.form.center i) ≤ M) (p : ℝ),
      0 ≤ p → (d : ℝ) ≤ p → (M : ℝ) ≤ p → (P.kernel.lip : ℝ) ≤ Real.exp p →
      (P.shearNiltest M hP).ComplexityLE ((p + 2) ^ C) := by
  obtain ⟨a, ha, hlog⟩ := exists_bchLogMetricConstant_exp_bound s
  obtain ⟨C, hC, hbudget⟩ := exists_mass_bounded_shear_parameter_budget s a
  refine ⟨C, hC, ?_⟩
  intro X d P _ _ _ _ _ M hP p hp hd hMp hLip
  let D := Fintype.card (PolynomialShearIndex P.weight)
  have hD : D ≤ d * (d + 1) ^ s := by
    simpa only [Fintype.card_fin] using polynomialShearIndex_card_le P.weight s
      (fun i => lt_of_lt_of_le Nat.zero_lt_one (P.weight_pos i)) P.weight_le
  obtain ⟨t, ht, hgeom, htotal⟩ := hbudget d D M p hp M.coe_nonneg hMp hd hD
  have hDt : (D : ℝ) ≤ t := by
    have hle : D ≤ D + s.factorial + 2 * s + 1 := by omega
    exact (Nat.cast_le.mpr hle).trans hgeom
  have hHt : ((2 * s + 1 : ℕ) : ℝ) ≤ t := by
    have hle : 2 * s + 1 ≤ D + s.factorial + 2 * s + 1 := by omega
    exact (Nat.cast_le.mpr hle).trans hgeom
  have hHexp : ((2 * s + 1 : ℕ) : ℝ) ≤ Real.exp t :=
    hHt.trans (by linarith [Real.add_one_le_exp t])
  have hClog := hlog D (2 * s + 1) t ht hDt hHexp
  have hv : 0 ≤ (t + a) ^ a + 1 := by positivity
  have hObs := shearObservable_log_bound P M hp hv hLip hClog
  have hK := shearKernelLogBudget_nonneg s d M.coe_nonneg hp
  have hT := shearActionLogBudget_nonneg s d M.coe_nonneg
  have htP : t ≤ (p + 2) ^ C := by
    linarith [pow_nonneg (by positivity : 0 ≤ t + a) a]
  apply P.shearNiltest_complexity M hP
  · exact RationalFilteredNilmanifold.GeometryComplexityLE.mono
      (polynomialShearNilmanifold P.weight s P.weight_le)
      (polynomialShearNilmanifold_complexity_budget P.weight s
        (fun i => lt_of_lt_of_le Nat.zero_lt_one (P.weight_pos i)) P.weight_le)
      (hgeom.trans htP)
  · linarith

end Erdos3

end

section

namespace Erdos3

open scoped NNReal TensorProduct

theorem exists_fixed_local_patch_ordinary_niltest_family (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {X Y Ω : Type*} {d : ℕ} {w : Fin d → ℕ}
      [Fintype (PolynomialShearIndex w)]
      [TopologicalSpace (ℝ ⊗[ℚ] PolynomialShearLieAlgebra w ℚ)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialShearLieAlgebra w ℚ)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialShearLieAlgebra w ℚ)]
      [T2Space (ℝ ⊗[ℚ] PolynomialShearLieAlgebra w ℚ)]
      (Ψ : PatchKernel d) (B : PolynomialSlots X d w)
      (localForm : Ω → PolynomialSlots Y d w)
      (hw : Monotone w) (_hpos : ∀ i, 1 ≤ w i) (hs : ∀ i, w i ≤ s)
      (p : ℝ),
      0 ≤ p → (d : ℝ) ≤ p →
      (∀ i, realPolynomialMass (B.center i) ≤ p) →
      (Ψ.lip : ℝ) ≤ Real.exp p →
      ∃ (F : (polynomialShearNilmanifold w s hs).Space → ℂ)
        (tests : Ω → (polynomialShearNilmanifold w s hs).Niltest (fun _ : Y => 1)),
        (∀ a, (tests a).observable = F ∧ (tests a).UnitIntervalValued ∧
          (tests a).ComplexityLE ((p + 2) ^ C)) ∧
        ∀ a t, (tests a).eval t =
          ((B.shearTransformedSlots hw
            ((localForm a).loweringAt (fun i => (t i : ℝ)))).patchValue Ψ : ℂ) := by
  obtain ⟨C, hC, hbudget⟩ := exists_mass_bounded_patch_niltest_budget s
  refine ⟨C, hC, ?_⟩
  intro X Y Ω d w _ _ _ _ _ Ψ B localForm hw hpos hs p hp hd hB hΨ
  let P : PolynomialPatch X s d := ⟨w, hpos, hs, hw, B, Ψ⟩
  let M : ℝ≥0 := ⟨p, hp⟩
  have hPm (i) : realPolynomialMass (P.form.center i) ≤ M := hB i
  have hcomplex := hbudget P M hPm p hp hd le_rfl hΨ
  refine ⟨(P.shearNiltest M hPm).observable,
    fun a => P.fixedObservableNiltest M hPm (localForm a), ?_, ?_⟩
  · intro a
    exact ⟨rfl, P.fixedObservableNiltest_unitInterval M hPm (localForm a),
      P.fixedObservableNiltest_complexity M hPm (localForm a) hcomplex⟩
  · intro a t
    exact P.fixedObservableNiltest_eval M hPm (localForm a) t

theorem exists_fixed_local_patch_ordinary_niltest_family_preserving_scores (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {X Y Ω T : Type*} [Fintype Ω] [Fintype T]
      {d : ℕ} {w : Fin d → ℕ}
      [Fintype (PolynomialShearIndex w)]
      [TopologicalSpace (ℝ ⊗[ℚ] PolynomialShearLieAlgebra w ℚ)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialShearLieAlgebra w ℚ)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialShearLieAlgebra w ℚ)]
      [T2Space (ℝ ⊗[ℚ] PolynomialShearLieAlgebra w ℚ)]
      (Ψ : PatchKernel d) (B : PolynomialSlots X d w)
      (localForm : Ω → PolynomialSlots Y d w)
      (hw : Monotone w) (_hpos : ∀ i, 1 ≤ w i) (hs : ∀ i, w i ≤ s)
      (p : ℝ),
      0 ≤ p → (d : ℝ) ≤ p →
      (∀ i, realPolynomialMass (B.center i) ≤ p) →
      (Ψ.lip : ℝ) ≤ Real.exp p →
      ∀ (outer : FiniteProbabilityWeights Ω) (productive retained : Finset Ω)
        (localLaw : Ω → FiniteProbabilityWeights T) (point : Ω → T → Y → ℤ)
        (score : Ω → T → ℝ) (massThreshold correlationThreshold : ℝ),
      retained ⊆ productive → massThreshold ≤ outer.mass retained →
      (∀ a ∈ retained, correlationThreshold ≤ (localLaw a).mean (fun t =>
        score a t * (B.shearTransformedSlots hw
          ((localForm a).loweringAt (fun i => (point a t i : ℝ)))).patchValue Ψ)) →
      ∃ (F : (polynomialShearNilmanifold w s hs).Space → ℂ)
        (tests : Ω → (polynomialShearNilmanifold w s hs).Niltest (fun _ : Y => 1)),
        (∀ a, (tests a).observable = F ∧ (tests a).UnitIntervalValued ∧
          (tests a).ComplexityLE ((p + 2) ^ C)) ∧
        retained ⊆ productive ∧ massThreshold ≤ outer.mass retained ∧
        (∀ a t, (tests a).eval t =
          ((B.shearTransformedSlots hw
            ((localForm a).loweringAt (fun i => (t i : ℝ)))).patchValue Ψ : ℂ)) ∧
        ∀ a ∈ retained, correlationThreshold ≤ (localLaw a).mean (fun t =>
          score a t * ((tests a).eval (point a t)).re) := by
  obtain ⟨C, hC, hfamily⟩ := exists_fixed_local_patch_ordinary_niltest_family s
  refine ⟨C, hC, ?_⟩
  intro X Y Ω T _ _ d w _ _ _ _ _ Ψ B localForm hw hpos hs p hp hd hB hΨ
    outer productive retained localLaw point score massThreshold correlationThreshold
    hretained hmass hscore
  obtain ⟨F, tests, htests, heval⟩ :=
    hfamily Ψ B localForm hw hpos hs p hp hd hB hΨ
  refine ⟨F, tests, htests, hretained, hmass, heval, ?_⟩
  intro a ha
  simpa only [heval, Complex.ofReal_re] using hscore a ha

end Erdos3

end

section

namespace Erdos3.PolynomialPatch

open scoped NNReal TensorProduct

variable {σ τ ξ : Type*} {s d : ℕ} (A : PolynomialPatch σ s d)
    [Fintype (PolynomialShearIndex A.weight)]
    [TopologicalSpace (ℝ ⊗[ℚ] PolynomialShearLieAlgebra A.weight ℚ)]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialShearLieAlgebra A.weight ℚ)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialShearLieAlgebra A.weight ℚ)]
    [T2Space (ℝ ⊗[ℚ] PolynomialShearLieAlgebra A.weight ℚ)]

theorem exists_ordinary_niltest_of_weighted_chart
    (M : ℝ≥0) (hA : ∀ i, realPolynomialMass (A.form.center i) ≤ M)
    {p : ℝ} (hcomplex : (A.shearNiltest M hA).ComplexityLE p)
    (w : ξ → ℕ) (β : ξ → MvPolynomial τ ℝ)
    (hβ : ∀ i, β i ∈ weightedSupportLE (fun _ : τ => 1) (w i))
    (g : (polynomialShearFiltration A.weight s A.weight_le).realification.PolynomialOrbit w) :
    ∃ T : (polynomialShearNilmanifold A.weight s A.weight_le).Niltest (fun _ : τ => 1),
      T.observable = (A.shearNiltest M hA).observable ∧
      T.normBound = (A.shearNiltest M hA).normBound ∧
      T.lipBound = (A.shearNiltest M hA).lipBound ∧
      T.UnitIntervalValued ∧ T.ComplexityLE p ∧
      ∀ x : τ → ℤ, T.eval x =
        ((A.ofWeightedChartShearOrbit w β hβ g).value (fun i => (x i : ℝ)) : ℂ) := by
  let orbit := (polynomialShearFiltration A.weight s A.weight_le).polynomialOrbitRealChart
    w (fun _ : τ => 1) β hβ g
  let T := (A.shearNiltest M hA).withOrbit orbit
  refine ⟨T, rfl, rfl, rfl, A.shearNiltest_unitInterval M hA, hcomplex, ?_⟩
  intro x
  have heval := A.ofShearOrbit_value_integer orbit x
  exact ((A.shearNiltest M hA).withOrbit_eval orbit x).trans
    (congrArg (fun r : ℝ => (r : ℂ)) heval.symm)

end Erdos3.PolynomialPatch

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NormalizedFixedPatchFunction
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal Classical

private theorem exp_neg_le_div {P a b D : ℝ} (hD : 0 < D)
    (hDb : D ≤ Real.exp b) (hP : a + b ≤ P) :
    Real.exp (-P) ≤ Real.exp (-a) / D := by
  apply (le_div_iff₀ hD).mpr
  calc
    _ ≤ Real.exp (-P) * Real.exp b := mul_le_mul_of_nonneg_left hDb (Real.exp_nonneg _)
    _ = Real.exp (-P + b) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem exists_fixed_weight_patch_function_budget (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {X Ω T : Type*} [Fintype Ω] [Nonempty Ω] [Fintype T]
      {d : ℕ} {w : Fin d → ℕ},
      ∀ (A : Ω → PolynomialSlots X d w) (Φ : Ω → PatchKernel d)
        (hw : Monotone w) (_hpos : ∀ i, 1 ≤ w i) (_hs : ∀ i, w i ≤ s) (p : ℝ),
      0 ≤ p → (d : ℝ) ≤ p →
      (∀ a i, realPolynomialMass ((A a).center i) ≤ p) →
      (∀ a, ((Φ a).lip : ℝ) ≤ Real.exp p) →
      ∀ (outer : FiniteProbabilityWeights Ω) (productive : Finset Ω)
        (localLaw : Ω → FiniteProbabilityWeights T) (point : Ω → T → X → ℝ)
        (score : Ω → T → ℝ), (∀ a t, |score a t| ≤ 1) →
      (∀ a ∈ productive, Real.exp (-p) ≤
        (localLaw a).mean (fun t => score a t * ((A a).slots (point a t)).patchValue (Φ a))) →
      ∃ (Ψ : PatchKernel d) (B : PolynomialSlots X d w)
        (localForm : Ω → PolynomialSlots X d w) (retained : Finset Ω),
        (Ψ.lip : ℝ) ≤ Real.exp ((p + 2) ^ C) ∧
        (∀ i, realPolynomialMass (B.center i) ≤ p + 1 / 4) ∧
        retained ⊆ productive ∧
        outer.mass productive * Real.exp (-((p + 2) ^ C)) ≤ outer.mass retained ∧
        ∀ a ∈ retained, Real.exp (-((p + 2) ^ C)) ≤ (localLaw a).mean (fun t => score a t *
          (B.shearTransformedSlots hw ((localForm a).loweringAt (point a t))).patchValue Ψ) := by
  obtain ⟨a, ha, htop⟩ := exists_patch_top_net_budget s
  let X : Polynomial ℕ := Polynomial.X
  let R : Polynomial ℕ := (X + 1) * (2 * X + 11)
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_fixed_power_budget
    (3 * R + (4 * R + 2) ^ a + X + 5)
  refine ⟨C, hC, ?_⟩
  intro X₀ Ω T _ _ _ d w A Φ hw hpos hs p hp hd hA hΦ outer productive localLaw point score hscore hpositive
  let r := (p + 1) * (2 * p + 11)
  let q := 4 * r
  have hr : 11 ≤ r := by dsimp only [r]; nlinarith
  have hpR : p + 1 ≤ r := by dsimp only [r]; nlinarith
  have hq : 0 ≤ q := by dsimp only [q]; linarith
  have hpq : p ≤ q := by dsimp only [q]; linarith
  have hbudget' : 3 * r + (q + 2) ^ a + p + 5 ≤ (p + 2) ^ C := by
    simpa [X, R, r, q, Polynomial.eval₂_pow] using hbudget p hp
  have hpow : 0 ≤ (q + 2) ^ a := by positivity
  have hmassBudget : r + (q + 2) ^ a ≤ (p + 2) ^ C := by linarith
  have hscoreBudget : p + (r + 3) ≤ (p + 2) ^ C := by linarith
  have hLipBudget : 2 * r + 2 ≤ (p + 2) ^ C := by linarith
  obtain ⟨N, hN, _, hNerror, hNcount, hNlip⟩ :=
    exists_patch_kernel_mesh d hp (Real.exp_nonneg p) hd (le_refl (Real.exp p))
  let K : ℝ≥0 := (2 * ((N + 1) ^ d : ℕ) + 1) / patchKernelGridRadius N
  have hKq : (K : ℝ) ≤ Real.exp q := hNlip.trans (Real.exp_le_exp.mpr (by dsimp only [q]; linarith))
  have hMq : p + 1 / 4 ≤ Real.exp q := by
    have h := (Real.add_one_le_exp p).trans (Real.exp_le_exp.mpr hpq)
    linarith
  obtain ⟨J, hJ, _, hJcount, hJsmall, hJerror⟩ :=
    htop d (p + 1 / 4) K q hq (by linarith) K.coe_nonneg (hd.trans hpq) hMq hKq
  have htwocount : 2 * ((N + 1 : ℕ) : ℝ) ^ d ≤ Real.exp (r + 1) := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      _ ≤ Real.exp 1 * Real.exp r := mul_le_mul h2 (by exact_mod_cast hNcount) (by positivity) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hlocalScore : Real.exp (-q) ≤ Real.exp (-p) / (2 * ((N + 1 : ℕ) : ℝ) ^ d) :=
    exp_neg_le_div (by positivity) htwocount (by dsimp only [q]; linarith)
  have hhomogeneous : (K : ℝ) * patchTopNetError d s J (p + 1 / 4) ≤
      Real.exp (-p) / (4 * ((N + 1 : ℕ) : ℝ) ^ d) := by
    apply hJerror.trans
    have h := div_le_div_of_nonneg_right hlocalScore (by norm_num : (0 : ℝ) ≤ 2)
    convert h using 1; ring
  obtain ⟨i, B, localForm, retained, hB, hretained, hmass, hlocal⟩ :=
    fixed_weight_patch_function A Φ hw hpos hs hp (Real.exp_nonneg p) (Real.exp_pos (-p)) hA hΦ
      hN hNerror hJ hJsmall hhomogeneous outer productive localLaw point score hscore hpositive
  refine ⟨gridPatchKernel d N hN i, B, localForm, retained,
    hNlip.trans (Real.exp_le_exp.mpr hLipBudget), hB, hretained, ?_, ?_⟩
  · let D : ℝ := ((N + 1 : ℕ) : ℝ) ^ d * ((J + 1 : ℕ) : ℝ) ^ (d * (d + 1) ^ s)
    have hD : 0 < D := by dsimp only [D]; positivity
    have hDupper : D ≤ Real.exp ((p + 2) ^ C) := by
      calc
        D ≤ Real.exp r * Real.exp ((q + 2) ^ a) := by
          exact mul_le_mul (by exact_mod_cast hNcount) (by exact_mod_cast hJcount)
            (by positivity) (Real.exp_nonneg _)
        _ = Real.exp (r + (q + 2) ^ a) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.mpr hmassBudget
    have hi : Real.exp (-((p + 2) ^ C)) ≤ 1 / D := by
      simpa only [neg_zero, Real.exp_zero] using
        exp_neg_le_div (P := (p + 2) ^ C) (a := 0) hD hDupper (by linarith)
    exact (mul_le_mul_of_nonneg_left hi (outer.mass_nonneg productive)).trans
      (by simpa only [mul_one_div, D] using hmass)
  · intro x hx
    have hfourcount : 4 * ((N + 1 : ℕ) : ℝ) ^ d ≤ Real.exp (r + 3) := by
      have h4 : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
      calc
        _ ≤ Real.exp 3 * Real.exp r := mul_le_mul h4 (by exact_mod_cast hNcount) (by positivity) (Real.exp_nonneg _)
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    exact (exp_neg_le_div (by positivity) hfourcount hscoreBudget).trans (hlocal x hx)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical

theorem exists_unrestricted_fixed_weight_patch_function (s : ℕ) :
    ∃ E : ℕ, 2 ≤ E ∧ ∀ {X Ω T : Type*} [Fintype X] [Fintype Ω] [Nonempty Ω] [Fintype T]
      {d : ℕ} {w : Fin d → ℕ},
      ∀ (A : Ω → PolynomialSlots X d w) (Φ : Ω → PatchKernel d)
        (hw : Monotone w) (_hpos : ∀ i, 1 ≤ w i) (_hs : ∀ i, w i ≤ s) (p : ℝ),
      0 ≤ p → (d : ℝ) ≤ p → (Fintype.card X : ℝ) ≤ p →
      (∀ a, ((Φ a).lip : ℝ) ≤ Real.exp p) →
      ∀ (outer : FiniteProbabilityWeights Ω) (productive : Finset Ω)
        (localLaw : Ω → FiniteProbabilityWeights T) (point : Ω → T → X → ℤ)
        (score : Ω → T → ℝ), (∀ a t, |score a t| ≤ 1) →
      (∀ a ∈ productive, Real.exp (-p) ≤ (localLaw a).mean (fun t =>
        score a t * ((A a).slots (fun i => (point a t i : ℝ))).patchValue (Φ a))) →
      ∃ (Ψ : PatchKernel d) (B : PolynomialSlots X d w)
        (localForm : Ω → PolynomialSlots X d w) (retained : Finset Ω),
        (Ψ.lip : ℝ) ≤ Real.exp ((p + 2) ^ E) ∧
        (∀ i, realPolynomialMass (B.center i) ≤ (p + 2) ^ E) ∧
        retained ⊆ productive ∧
        outer.mass productive * Real.exp (-((p + 2) ^ E)) ≤ outer.mass retained ∧
        ∀ a ∈ retained, Real.exp (-((p + 2) ^ E)) ≤ (localLaw a).mean (fun t => score a t *
          (B.shearTransformedSlots hw ((localForm a).loweringAt (fun i => (point a t i : ℝ)))).patchValue Ψ) := by
  obtain ⟨C, hC, hfixed⟩ := exists_fixed_weight_patch_function_budget s
  let Z : Polynomial ℕ := Polynomial.X
  let Q := Z + Polynomial.C (s + 1) * (2 * Z + 1) ^ s + 2
  obtain ⟨E, hE, hbudget⟩ := exists_natPolynomial_fixed_power_budget ((Q + 2) ^ C + Q + 1)
  refine ⟨E, hE, ?_⟩
  intro X Ω T _ _ _ _ d w A Φ hw hpos hs p hp hd hX hΦ outer productive localLaw point score hscore hpositive
  let q : ℝ := p + ((s : ℝ) + 1) * (2 * p + 1) ^ s + 2
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hpq : p ≤ q := by
    have : 0 ≤ ((s : ℝ) + 1) * (2 * p + 1) ^ s := by positivity
    dsimp only [q]
    linarith
  have hbudget' : (q + 2) ^ C + q + 1 ≤ (p + 2) ^ E := by
    simpa [Z, Q, q, Polynomial.eval₂_pow, Nat.cast_add, Nat.cast_one] using hbudget p hp
  have hpower : (q + 2) ^ C ≤ (p + 2) ^ E := by linarith
  have hmassBudget : q + 1 / 4 ≤ (p + 2) ^ E := by
    have : 0 ≤ (q + 2) ^ C := by positivity
    linarith
  choose norm hnorm hperm using fun a => (A a).exists_coefficient_normalized
  have hnormMass (a) (i) : realPolynomialMass ((norm a).center i) ≤ q := by
    have h := (norm a).center_mass_le_of_normalized hpos s hs (hnorm a) i
    have hbound : (((s + 1) * (Fintype.card X + d + 1) ^ s : ℕ) : ℝ) ≤
        ((s : ℝ) + 1) * (2 * p + 1) ^ s := by
      push_cast
      gcongr
      linarith
    have ht := h.trans hbound
    dsimp only [q]
    linarith
  have hvalues (a : Ω) (t : X → ℤ) :
      ((norm a).slots (fun i => (t i : ℝ))).patchValue (Φ a) =
        ((A a).slots (fun i => (t i : ℝ))).patchValue (Φ a) := by
    obtain ⟨e, he⟩ := hperm a t
    unfold TriangularSlots.patchValue
    simp_rw [he]
    exact e.tsum_eq (fun b => (Φ a).value
      (((A a).slots (fun i => (t i : ℝ))).residual b))
  have hnormScore (a) (ha : a ∈ productive) : Real.exp (-q) ≤
      (localLaw a).mean (fun t => score a t *
        ((norm a).slots (fun i => (point a t i : ℝ))).patchValue (Φ a)) := by
    simp_rw [hvalues]
    exact (Real.exp_le_exp.mpr (neg_le_neg hpq)).trans (hpositive a ha)
  obtain ⟨Ψ, B, localForm, retained, hLip, hMass, hretained, hprob, hlocal⟩ :=
    hfixed norm Φ hw hpos hs q hq (hd.trans hpq) hnormMass
      (fun a => (hΦ a).trans (Real.exp_le_exp.mpr hpq)) outer productive localLaw
      (fun a t i => (point a t i : ℝ)) score hscore hnormScore
  refine ⟨Ψ, B, localForm, retained, hLip.trans (Real.exp_le_exp.mpr hpower),
    fun i => (hMass i).trans hmassBudget, hretained, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hpower))
      (outer.mass_nonneg productive)).trans hprob
  · intro a ha
    exact (Real.exp_le_exp.mpr (neg_le_neg hpower)).trans (hlocal a ha)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.VaryingRankFixedPatchFunction
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

namespace PolynomialPatch

def castRank {X : Type*} {s d e : ℕ} (P : PolynomialPatch X s d) (h : d = e) :
    PolynomialPatch X s e := h ▸ P

theorem castRank_value {X : Type*} {s d e : ℕ} (P : PolynomialPatch X s d)
    (h : d = e) (t : X → ℝ) : (P.castRank h).value t = P.value t := by
  subst e
  rfl

theorem castRank_kernel_lip {X : Type*} {s d e : ℕ} (P : PolynomialPatch X s d)
    (h : d = e) : (P.castRank h).kernel.lip = P.kernel.lip := by
  subst e
  rfl

def formAtWeight {X : Type*} {s d : ℕ} (P : PolynomialPatch X s d)
    (w : Fin d → ℕ) (h : P.weight = w) : PolynomialSlots X d w := h ▸ P.form

theorem formAtWeight_value {X : Type*} {s d : ℕ} (P : PolynomialPatch X s d)
    (w : Fin d → ℕ) (h : P.weight = w) (t : X → ℝ) :
    ((P.formAtWeight w h).slots t).patchValue P.kernel = P.value t := by
  subst w
  rfl

def rankWeightCode {X : Type*} {s d : ℕ} (P : PolynomialPatch X s d)
    (D : ℕ) (hd : d ≤ D) : Fin (D + 1) × (Fin D → Fin (s + 1)) :=
  (⟨d, Nat.lt_succ_of_le hd⟩, fun i =>
    if hi : i.val < d then ⟨P.weight ⟨i.val, hi⟩, Nat.lt_succ_of_le (P.weight_le _)⟩ else 0)

theorem rankWeightCode_eq {X : Type*} {s d e D : ℕ}
    (P : PolynomialPatch X s d) (Q : PolynomialPatch X s e)
    (hd : d ≤ D) (he : e ≤ D)
    (hc : P.rankWeightCode D hd = Q.rankWeightCode D he) :
    ∃ h : d = e, (P.castRank h).weight = Q.weight := by
  have hde : d = e := congrArg (fun c => c.1.val) hc
  subst e
  refine ⟨rfl, ?_⟩
  funext i
  have h := congrArg (fun c => (c.2 ⟨i.val, i.isLt.trans_le hd⟩).val) hc
  simpa only [rankWeightCode, dite_eq_left i.isLt, castRank] using h

end PolynomialPatch

theorem exists_patch_rank_weight_class {X H : Type*} [Fintype H]
    (outer : FiniteProbabilityWeights H) (productive : Finset H)
    {s D : ℕ} (d : H → ℕ) (P : ∀ h, PolynomialPatch X s (d h))
    (hd : ∀ h, d h ≤ D) (hproductive : 0 < outer.mass productive) :
    ∃ (h₀ : H) (retained : Finset H), h₀ ∈ retained ∧ retained ⊆ productive ∧
      outer.mass productive / ((D + 1 : ℕ) * (s + 1) ^ D : ℕ) ≤ outer.mass retained ∧
      ∀ h ∈ retained, ∃ heq : d h = d h₀, ((P h).castRank heq).weight = (P h₀).weight := by
  let code := fun h => (P h).rankWeightCode D (hd h)
  obtain ⟨c, hc⟩ := outer.exists_code_fiber_mass productive code
  let retained := productive.filter (fun h => code h = c)
  have hmass : outer.mass productive / ((D + 1 : ℕ) * (s + 1) ^ D : ℕ) ≤
      outer.mass retained := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hc
    convert hc using 1
    congr 1
    ext h
    simp only [retained, Finset.mem_filter]
  have hretained : 0 < outer.mass retained :=
    (div_pos hproductive (by positivity)).trans_le hmass
  have hnonempty : retained.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro hempty
    simp only [hempty, FiniteProbabilityWeights.mass, Finset.sum_empty, lt_self_iff_false] at hretained
  obtain ⟨h₀, hh₀⟩ := hnonempty
  refine ⟨h₀, retained, hh₀, Finset.filter_subset _ _, hmass, ?_⟩
  intro h hh
  apply PolynomialPatch.rankWeightCode_eq (P h) (P h₀) (hd h) (hd h₀)
  exact (Finset.mem_filter.mp hh).2.trans (Finset.mem_filter.mp hh₀).2.symm

theorem exists_common_rank_weight_patch_family {X H : Type*} [Fintype H]
    (outer : FiniteProbabilityWeights H) (productive : Finset H)
    {s D : ℕ} (d : H → ℕ) (P : ∀ h, PolynomialPatch X s (d h))
    (hd : ∀ h, d h ≤ D) (hproductive : 0 < outer.mass productive)
    (L : ℝ) (hL : ∀ h, ((P h).kernel.lip : ℝ) ≤ L) :
    ∃ (d₀ : ℕ) (w : Fin d₀ → ℕ) (A : H → PolynomialSlots X d₀ w)
      (Φ : H → PatchKernel d₀) (retained : Finset H),
      d₀ ≤ D ∧ Monotone w ∧ (∀ i, 1 ≤ w i) ∧ (∀ i, w i ≤ s) ∧
      retained ⊆ productive ∧
      outer.mass productive / ((D + 1 : ℕ) * (s + 1) ^ D : ℕ) ≤ outer.mass retained ∧
      (∀ h, ((Φ h).lip : ℝ) ≤ L) ∧
      (∀ h ∈ retained, (Φ h).lip = (P h).kernel.lip) ∧
      ∀ h ∈ retained, ∀ t : X → ℝ, ((A h).slots t).patchValue (Φ h) = (P h).value t := by
  obtain ⟨h₀, retained, hh₀, hsub, hmass, hshape⟩ :=
    exists_patch_rank_weight_class outer productive d P hd hproductive
  let chooseIndex := fun h => if h ∈ retained then h else h₀
  have hmem (h) : chooseIndex h ∈ retained := by
    dsimp only [chooseIndex]
    split_ifs with hh
    · exact hh
    · exact hh₀
  choose rankEq weightEq using fun h => hshape (chooseIndex h) (hmem h)
  let patch := fun h => (P (chooseIndex h)).castRank (rankEq h)
  let A := fun h => (patch h).formAtWeight (P h₀).weight (weightEq h)
  let Φ := fun h => (patch h).kernel
  have hchoose (h) (hh : h ∈ retained) : chooseIndex h = h := by
    exact ite_eq_left hh
  refine ⟨d h₀, (P h₀).weight, A, Φ, retained, hd h₀, (P h₀).weight_mono,
    (P h₀).weight_pos, (P h₀).weight_le, hsub, hmass, ?_, ?_, ?_⟩
  · intro h
    simpa only [Φ, patch, PolynomialPatch.castRank_kernel_lip] using hL (chooseIndex h)
  · intro h hh
    change ((P (chooseIndex h)).castRank (rankEq h)).kernel.lip = _
    rw [PolynomialPatch.castRank_kernel_lip]
    exact congrArg (fun a => (P a).kernel.lip) (hchoose h hh)
  · intro h hh t
    change (((patch h).formAtWeight _ (weightEq h)).slots t).patchValue (patch h).kernel = _
    rw [PolynomialPatch.formAtWeight_value]
    change ((P (chooseIndex h)).castRank (rankEq h)).value t = _
    rw [PolynomialPatch.castRank_value]
    exact congrArg (fun a => (P a).value t) (hchoose h hh)

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators NNReal Classical

theorem exists_varying_rank_fixed_patch_function (s : ℕ) :
    ∃ E : ℕ, 2 ≤ E ∧ ∀ {X H T : Type*}
      [Fintype X] [Fintype H] [Nonempty H] [Fintype T]
      (outer : FiniteProbabilityWeights H) (productive : Finset H)
      (d : H → ℕ) (patch : ∀ h, PolynomialPatch X s (d h)) (D : ℕ) (p : ℝ),
      (∀ h, d h ≤ D) → 0 < outer.mass productive →
      0 ≤ p → (D : ℝ) ≤ p → (Fintype.card X : ℝ) ≤ p →
      (∀ h, ((patch h).kernel.lip : ℝ) ≤ Real.exp p) →
      ∀ (localLaw : H → FiniteProbabilityWeights T) (point : H → T → X → ℤ)
        (score : H → T → ℝ), (∀ h t, |score h t| ≤ 1) →
      (∀ h ∈ productive, Real.exp (-p) ≤ (localLaw h).mean
        (fun t => score h t * (patch h).value (fun i => (point h t i : ℝ)))) →
      ∃ (d₀ : ℕ) (w : Fin d₀ → ℕ) (hw : Monotone w) (Ψ : PatchKernel d₀)
        (B : PolynomialSlots X d₀ w) (localForm : H → PolynomialSlots X d₀ w)
        (retained : Finset H),
        d₀ ≤ D ∧ (∀ i, 1 ≤ w i) ∧ (∀ i, w i ≤ s) ∧
        (Ψ.lip : ℝ) ≤ Real.exp ((p + 2) ^ E) ∧
        (∀ i, realPolynomialMass (B.center i) ≤ (p + 2) ^ E) ∧
        retained ⊆ productive ∧
        (outer.mass productive / ((D + 1) * (s + 1) ^ D : ℕ)) *
          Real.exp (-((p + 2) ^ E)) ≤ outer.mass retained ∧
        ∀ h ∈ retained, Real.exp (-((p + 2) ^ E)) ≤ (localLaw h).mean
          (fun t => score h t *
            (B.shearTransformedSlots hw
              ((localForm h).loweringAt (fun i => (point h t i : ℝ)))).patchValue Ψ) := by
  obtain ⟨E, hE, hfixed⟩ := exists_unrestricted_fixed_weight_patch_function s
  refine ⟨E, hE, ?_⟩
  intro X H T _ _ _ _ outer productive d patch D p hd hproductive hp hD hX hLip
    localLaw point score hscore hpositive
  obtain ⟨d₀, w, A, Φ, middle, hd₀, hw, hpos, hws, hsub, hmass, hΦ, _, heval⟩ :=
    exists_common_rank_weight_patch_family outer productive d patch hd hproductive (Real.exp p) hLip
  have hmiddle (h) (hh : h ∈ middle) : Real.exp (-p) ≤ (localLaw h).mean (fun t =>
      score h t * ((A h).slots (fun i => (point h t i : ℝ))).patchValue (Φ h)) := by
    simp_rw [heval h hh]
    exact hpositive h (hsub hh)
  have hdreal : (d₀ : ℝ) ≤ p := (Nat.cast_le.mpr hd₀).trans hD
  obtain ⟨Ψ, B, localForm, retained, hΨ, hB, hretained, hmass', hlocal⟩ :=
    hfixed A Φ hw hpos hws p hp hdreal hX hΦ outer middle localLaw point score hscore hmiddle
  refine ⟨d₀, w, hw, Ψ, B, localForm, retained, hd₀, hpos, hws,
    hΨ, hB, hretained.trans hsub, ?_, hlocal⟩
  exact (mul_le_mul_of_nonneg_right hmass (Real.exp_nonneg _)).trans hmass'

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialPatchRankPadding
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialPatch

open scoped BigOperators NNReal

noncomputable def unitRank (σ : Type*) (s d : ℕ) (hs : 1 ≤ s) :
    PolynomialPatch σ s d where
  weight := fun _ => 1
  weight_pos := fun _ => le_rfl
  weight_le := fun _ => hs
  weight_mono := fun _ _ _ => le_rfl
  form := { center := fun _ => 0, degree := fun _ => Submodule.zero_mem _ }
  kernel := localTentKernel d 8 le_rfl

@[simp] theorem unitRank_value {σ : Type*} {s d : ℕ} (hs : 1 ≤ s) (t : σ → ℝ) :
    (unitRank σ s d hs).value t = 1 := by
  change ((unitRank σ s d hs).form.slots t).patchValue (localTentKernel d 8 le_rfl) = 1
  have hres : ((unitRank σ s d hs).form.slots t).residual 0 = 0 := by
    ext i
    simp [unitRank, PolynomialSlots.slots, TriangularSlots.residual]
  rw [TriangularSlots.patchValue_eq_at_residual (b := 0)]
  · rw [hres]
    norm_num [localTentKernel]
  · intro i
    rw [hres]
    norm_num

@[simp] theorem unitRank_lip {σ : Type*} {s d : ℕ} (hs : 1 ≤ s) :
    (unitRank σ s d hs).kernel.lip = 4 := by
  norm_num [unitRank, localTentKernel]

noncomputable def padRank {σ : Type*} {s d D : ℕ}
    (P : PolynomialPatch σ s d) (hs : 1 ≤ s) (hd : d ≤ D) :
    PolynomialPatch σ s D :=
  (P.product (unitRank σ s (D-d) hs)).castRank (Nat.add_sub_of_le hd)

@[simp] theorem padRank_value {σ : Type*} {s d D : ℕ}
    (P : PolynomialPatch σ s d) (hs : 1 ≤ s) (hd : d ≤ D) (t : σ → ℝ) :
    (P.padRank hs hd).value t = P.value t := by
  simp only [padRank, castRank_value, product_value, unitRank_value, mul_one]

@[simp] theorem padRank_lip {σ : Type*} {s d D : ℕ}
    (P : PolynomialPatch σ s d) (hs : 1 ≤ s) (hd : d ≤ D) :
    (P.padRank hs hd).kernel.lip = P.kernel.lip + 4 := by
  simp only [padRank, castRank_kernel_lip, product_lip, unitRank_lip]

theorem padRank_score {σ Ω : Type*} [Fintype Ω] {s d D : ℕ}
    (P : PolynomialPatch σ s d) (hs : 1 ≤ s) (hd : d ≤ D)
    (t : Ω → σ → ℝ) (f : Ω → ℝ) (a : ℝ) :
    (𝔼 x, (f x - a) * (P.padRank hs hd).value (t x)) =
      𝔼 x, (f x - a) * P.value (t x) := by
  simp only [padRank_value]

noncomputable def padRankFamily {σ H : Type*} {s D : ℕ}
    (d : H → ℕ) (P : ∀ h, PolynomialPatch σ s (d h))
    (hs : 1 ≤ s) (hd : ∀ h, d h ≤ D) : H → PolynomialPatch σ s D :=
  fun h => (P h).padRank hs (hd h)

@[simp] theorem padRankFamily_value {σ H : Type*} {s D : ℕ}
    (d : H → ℕ) (P : ∀ h, PolynomialPatch σ s (d h))
    (hs : 1 ≤ s) (hd : ∀ h, d h ≤ D) (h : H) (t : σ → ℝ) :
    (padRankFamily d P hs hd h).value t = (P h).value t :=
  padRank_value _ _ _ _

theorem padRankFamily_lip_bound {σ H : Type*} {s D : ℕ}
    (d : H → ℕ) (P : ∀ h, PolynomialPatch σ s (d h))
    (hs : 1 ≤ s) (hd : ∀ h, d h ≤ D) {L : ℝ≥0}
    (hL : ∀ h, (P h).kernel.lip ≤ L) (h : H) :
    (padRankFamily d P hs hd h).kernel.lip ≤ L + 4 := by
  exact (padRank_lip (P h) hs (hd h)).le.trans (add_le_add (hL h) le_rfl)

end Erdos3.PolynomialPatch

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AveragedModeledPatchTransfer
noncomputable section
namespace OAI

section

namespace Erdos3.PatchKernel

open scoped NNReal

variable {d : ℕ}

noncomputable def weightBounded (Φ : PatchKernel d) (f : (Fin d → ℝ) → ℝ)
    (L C : ℝ≥0) (hC : 1 ≤ C) (hf : LipschitzWith L f)
    (hbound : ∀ x, f x ∈ Set.Icc (0 : ℝ) C) : PatchKernel d :=
  Φ.weight (fun x => f x / C) (L / C)
    (by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [Real.dist_eq, ← sub_div, abs_div, abs_of_nonneg C.coe_nonneg]
      have h := div_le_div_of_nonneg_right (hf.dist_le_mul x y) C.coe_nonneg
      simpa only [Real.dist_eq, NNReal.coe_div, mul_div_right_comm] using h)
    (fun x => ⟨div_nonneg (hbound x).1 C.coe_nonneg,
      (div_le_one (show (0 : ℝ) < C by exact lt_of_lt_of_le zero_lt_one hC)).mpr (hbound x).2⟩)

@[simp] theorem weightBounded_lip (Φ : PatchKernel d) (f : (Fin d → ℝ) → ℝ)
    (L C : ℝ≥0) (hC : 1 ≤ C) (hf : LipschitzWith L f)
    (hbound : ∀ x, f x ∈ Set.Icc (0 : ℝ) C) :
    (Φ.weightBounded f L C hC hf hbound).lip = Φ.lip + L / C := rfl

theorem weightBounded_value (Φ : PatchKernel d) (f : (Fin d → ℝ) → ℝ)
    (L C : ℝ≥0) (hC : 1 ≤ C) (hf : LipschitzWith L f)
    (hbound : ∀ x, f x ∈ Set.Icc (0 : ℝ) C) (x : Fin d → ℝ) :
    (Φ.weightBounded f L C hC hf hbound).value x = Φ.value x * f x / C := by
  change Φ.value x * (f x / C) = _
  ring

theorem weightBounded_tsum {ι : Type*} (Φ : PatchKernel d) (f : (Fin d → ℝ) → ℝ)
    (L C : ℝ≥0) (hC : 1 ≤ C) (hf : LipschitzWith L f)
    (hbound : ∀ x, f x ∈ Set.Icc (0 : ℝ) C) (x : ι → Fin d → ℝ) (a : ι → ℝ) :
    (∑' i, (Φ.weightBounded f L C hC hf hbound).value (x i) * a i) =
      (∑' i, Φ.value (x i) * f (x i) * a i) / C := by
  rw [← tsum_div_const]
  apply tsum_congr
  intro i
  rw [weightBounded_value]
  ring

end Erdos3.PatchKernel

end

section

namespace Erdos3

theorem recoveredIntegerLift_eq_add_sum {d m : ℕ} (M : Fin m → Fin d → ℤ)
    (c : Fin m → ℤ) (k : Fin d → ℤ) :
    recoveredIntegerLift M c k = c + ∑ j, k j • (fun i => M i j) := by
  ext i
  simp [recoveredIntegerLift, Finset.sum_apply, mul_comm]

theorem recoveredIntegerLift_projection {A : Type*} [AddCommGroup A] {d m : ℕ}
    (M : Fin m → Fin d → ℤ) (π : (Fin m → ℤ) →+ A)
    (hπ : ∀ j, π (fun i => M i j) = 0) (c : Fin m → ℤ) (k : Fin d → ℤ) :
    π (recoveredIntegerLift M c k) = π c := by
  rw [recoveredIntegerLift_eq_add_sum, map_add, map_sum]
  simp only [map_zsmul, hπ, zsmul_zero, Finset.sum_const_zero, add_zero]

theorem recoveredIntegerLift_residue {d m : ℕ} (M : Fin m → Fin d → ℤ) (q : ℕ)
    (hM : ∀ i j, (q : ℤ) ∣ M i j) (c : Fin m → ℤ) (k : Fin d → ℤ) :
    (fun i => (recoveredIntegerLift M c k i : ZMod q)) = fun i => (c i : ZMod q) := by
  funext i
  have hzero (j) : (M i j : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hM i j)
  simp only [recoveredIntegerLift, Int.cast_add, Int.cast_sum, Int.cast_mul, hzero,
    zero_mul, Finset.sum_const_zero, add_zero]

theorem recoveredIntegerLift_discrete_data {A X : Type*} [AddCommGroup A] {d m : ℕ}
    (M : Fin m → Fin d → ℤ) (q : ℕ) (hM : ∀ i j, (q : ℤ) ∣ M i j)
    (π : (Fin m → ℤ) →+ A) (hπ : ∀ j, π (fun i => M i j) = 0)
    (F : (Fin m → ZMod q) → A → X) (c : Fin m → ℤ) (k : Fin d → ℤ) :
    F (fun i => (recoveredIntegerLift M c k i : ZMod q)) (π (recoveredIntegerLift M c k)) =
      F (fun i => (c i : ZMod q)) (π c) := by
  rw [recoveredIntegerLift_residue M q hM, recoveredIntegerLift_projection M π hπ]

end Erdos3

end

section

namespace Erdos3.PolynomialPatch

open scoped NNReal

variable {σ : Type*} {s d E m : ℕ} {p : Fin m → ℕ}

noncomputable abbrev withRecoveredWeight (A : PolynomialPatch σ s d) (Ψ : PatchKernel m)
    (M : Fin m → Fin d → ℤ) (a : Fin d → ℝ) (c : Fin m → ℤ) (K : ℝ≥0)
    (hM : ∀ i, (∑ j, |(M i j : ℝ)|) ≤ K) : PolynomialPatch σ s d :=
  { A with kernel := recoveredCellKernel A.kernel Ψ M a c K hM }

noncomputable def recoveredPatch (A : PolynomialPatch σ s d)
    (B : WeightedParameterPatch (σ ⊕ Fin m) (Sum.elim (fun _ => 1) p) s E)
    (Ψ : PatchKernel m) (M : Fin m → Fin d → ℤ) (a : Fin d → ℝ) (c : Fin m → ℤ) (K : ℝ≥0)
    (hM : ∀ i, (∑ j, |(M i j : ℝ)|) ≤ K)
    (hweight : ∀ i j, M i j ≠ 0 → A.weight j ≤ p i) : PolynomialPatch σ s (d + E) :=
  (A.withRecoveredWeight Ψ M a c K hM).insertAffineLifts B
    (fun i => (c i : ℝ)) (fun i j => (M i j : ℝ))
    (fun i j h => hweight i j (by exact_mod_cast h))

@[simp] theorem recoveredPatch_lip (A : PolynomialPatch σ s d)
    (B : WeightedParameterPatch (σ ⊕ Fin m) (Sum.elim (fun _ => 1) p) s E)
    (Ψ : PatchKernel m) (M : Fin m → Fin d → ℤ) (a : Fin d → ℝ) (c : Fin m → ℤ) (K : ℝ≥0)
    (hM : ∀ i, (∑ j, |(M i j : ℝ)|) ≤ K)
    (hweight : ∀ i j, M i j ≠ 0 → A.weight j ≤ p i) :
    (A.recoveredPatch B Ψ M a c K hM hweight).kernel.lip = A.kernel.lip + Ψ.lip * K + B.kernel.lip := rfl

theorem insertAffineLifts_value (A : PolynomialPatch σ s d)
    (B : WeightedParameterPatch (σ ⊕ Fin m) (Sum.elim (fun _ => 1) p) s E)
    (c : Fin m → ℝ) (M : Fin m → Fin d → ℝ)
    (hweight : ∀ i j, M i j ≠ 0 → A.weight j ≤ p i) (t : σ → ℝ) :
    (A.insertAffineLifts B c M hweight).value t = ∑' k : Fin d → ℤ,
      A.kernel.value ((A.form.slots t).residual k) *
        B.value (Sum.elim t (fun i => c i + ∑ j, M i j * (k j : ℝ))) := by
  unfold insertAffineLifts
  rw [insertLifts_value]
  apply tsum_congr
  intro k
  rw [WeightedParameterPatch.reparam_value]
  simp only [affineLiftSubstitution_eval]

theorem recoveredPatch_value_at_lift (A : PolynomialPatch σ s d)
    (B : WeightedParameterPatch (σ ⊕ Fin m) (Sum.elim (fun _ => 1) p) s E)
    (Ψ : PatchKernel m) (M : Fin m → Fin d → ℤ) (a : Fin d → ℝ) (c : Fin m → ℤ) (K : ℝ≥0)
    (hM : ∀ i, (∑ j, |(M i j : ℝ)|) ≤ K)
    (hweight : ∀ i j, M i j ≠ 0 → A.weight j ≤ p i)
    (t : σ → ℝ) (x : Fin d → ℝ) (hslots : A.form.slots t = constantSlots (x - a))
    (k : Fin d → ℤ) (hk : ∀ j, |(k j : ℝ) - (x - a) j| ≤ 1 / 3) :
    (A.recoveredPatch B Ψ M a c K hM hweight).value t =
      A.kernel.value (fun j => (k j : ℝ) - (x - a) j) *
        Ψ.value (fun i => realIntegerMatrix M x i - (recoveredIntegerLift M c k i : ℝ)) *
        B.value (Sum.elim t (fun i => (recoveredIntegerLift M c k i : ℝ))) := by
  have hres : (A.form.slots t).residual k = fun j => (k j : ℝ) - (x - a) j := by
    rw [hslots]
    rfl
  unfold recoveredPatch
  rw [insertAffineLifts_value_at_lift _ _ _ _ _ t k (by simpa only [withRecoveredWeight, hres] using hk)]
  change (recoveredCellKernel A.kernel Ψ M a c K hM).value ((A.form.slots t).residual k) * _ = _
  rw [hres, recoveredCellKernel_value, recoveredSmallLift_at_integer]
  simp only [recoveredIntegerLift, Int.cast_add, Int.cast_sum, Int.cast_mul]

theorem recoveredPatch_value (A : PolynomialPatch σ s d)
    (B : WeightedParameterPatch (σ ⊕ Fin m) (Sum.elim (fun _ => 1) p) s E)
    (Ψ : PatchKernel m) (M : Fin m → Fin d → ℤ) (a : Fin d → ℝ) (c : Fin m → ℤ) (K : ℝ≥0)
    (hM : ∀ i, (∑ j, |(M i j : ℝ)|) ≤ K)
    (hweight : ∀ i j, M i j ≠ 0 → A.weight j ≤ p i)
    (t : σ → ℝ) (x : Fin d → ℝ) (hslots : A.form.slots t = constantSlots (x - a)) :
    let k := A.kernel.integerLift (x - a)
    (A.recoveredPatch B Ψ M a c K hM hweight).value t =
      A.kernel.periodicValue (x - a) *
        Ψ.value (fun i => realIntegerMatrix M x i - (recoveredIntegerLift M c k i : ℝ)) *
        B.value (Sum.elim t (fun i => (recoveredIntegerLift M c k i : ℝ))) := by
  intro k
  by_cases hactive : A.kernel.periodicValue (x - a) = 0
  · rw [hactive, zero_mul, zero_mul]
    unfold recoveredPatch
    rw [insertAffineLifts_value]
    calc
      _ = ∑' _b : Fin d → ℤ, (0 : ℝ) := by
        apply tsum_congr
        intro b
        have hb : A.kernel.value (fun j => (b j : ℝ) - (x - a) j) = 0 :=
          le_antisymm (by simpa only [hactive] using A.kernel.kernel_le_periodicValue (x - a) b)
            (A.kernel.nonneg _)
        change (A.kernel.value ((A.form.slots t).residual b) * _) * _ = 0
        rw [hslots]
        change (A.kernel.value (fun j => (b j : ℝ) - (x - a) j) * _) * _ = 0
        rw [hb, zero_mul, zero_mul]
      _ = 0 := tsum_zero
  · have hk : ∀ j, |(k j : ℝ) - (x - a) j| ≤ 1 / 3 := fun j =>
      (A.kernel.support _ (A.kernel.integerLift_contributes _ hactive) j).trans (by norm_num)
    rw [A.recoveredPatch_value_at_lift B Ψ M a c K hM hweight t x hslots k hk,
      A.kernel.periodicValue_eq_integerLift]

end Erdos3.PolynomialPatch

end

section

namespace Erdos3

open MvPolynomial
open scoped NNReal BigOperators

namespace PolynomialPatch

theorem recoveredPatch_value_eq_family {σ : Type*} {s d E m : ℕ} {p : Fin m → ℕ}
    (A : PolynomialPatch σ s d)
    (B : WeightedParameterPatch (σ ⊕ Fin m) (Sum.elim (fun _ => 1) p) s E)
    (Ψ : (Fin m → ℤ) → PatchKernel m) (M : Fin m → Fin d → ℤ)
    (a : Fin d → ℝ) (c : Fin m → ℤ) (K : ℝ≥0)
    (hM : ∀ i, (∑ j, |(M i j : ℝ)|) ≤ K)
    (hweight : ∀ i j, M i j ≠ 0 → A.weight j ≤ p i)
    (hinvariant : ∀ k, (Ψ (recoveredIntegerLift M c k)).value = (Ψ c).value)
    (t : σ → ℝ) (x : Fin d → ℝ) (hslots : A.form.slots t = constantSlots (x - a))
    (β : Fin m → ℤ) (hβ : ∀ i, |realIntegerMatrix M x i - (β i : ℝ)| ≤ 1 / 2)
    (hmatch : A.kernel.periodicValue (x - a) ≠ 0 →
      (Ψ β).value (fun i => realIntegerMatrix M x i - (β i : ℝ)) ≠ 0 →
      recoveredIntegerLift M c (A.kernel.integerLift (x - a)) = β) :
    (A.recoveredPatch B (Ψ c) M a c K hM hweight).value t =
      A.kernel.periodicValue (x - a) * (Ψ β).value (fun i => realIntegerMatrix M x i - (β i : ℝ)) *
        B.value (Sum.elim t (fun i => (β i : ℝ))) := by
  rw [A.recoveredPatch_value B (Ψ c) M a c K hM hweight t x hslots]
  by_cases h : A.kernel.periodicValue (x - a) = 0
  · simp only [h, zero_mul]
  · simp only [mul_assoc]
    apply congrArg (fun z => A.kernel.periodicValue (x - a) * z)
    rw [← hinvariant (A.kernel.integerLift (x - a))]
    exact PatchKernel.buffered_family_lift_value_eq Ψ (realIntegerMatrix M x) β _ hβ
      (hmatch h) (fun β => B.value (Sum.elim t (fun i => (β i : ℝ))))

end PolynomialPatch

theorem exists_fiberwise_recovered_patch {σ Ω : Type*} [Fintype Ω] {s d E m : ℕ}
    (w : Fin d → ℕ) (hw : ∀ j, 1 ≤ w j) (hws : ∀ j, w j ≤ s) (hmono : Monotone w)
    (P : Fin d → MvPolynomial σ ℝ) (hP : ∀ j, P j ∈ weightedSupportLE (fun _ : σ => 1) (w j))
    (p : Fin m → ℕ) (B : WeightedParameterPatch (σ ⊕ Fin m) (Sum.elim (fun _ => 1) p) s E)
    (Ψ : (Fin m → ℤ) → PatchKernel m)
    (M : Fin m → Fin d → ℤ) (K : ℝ≥0)
    (hM : ∀ i, (∑ j, |(M i j : ℝ)|) ≤ K) (hweight : ∀ i j, M i j ≠ 0 → w j ≤ p i)
    (hinvariant : ∀ c k, (Ψ (recoveredIntegerLift M c k)).value = (Ψ c).value)
    (q : ℕ) (hq : 8 ≤ q) (hmesh : 16 * (K : ℝ) ≤ q)
    (t : Ω → σ → ℝ) (score : Ω → ℝ) {S : ℝ}
    (hscore : S ≤ 𝔼 u, score u * ∑' β : Fin m → ℤ,
      (Ψ β).value (fun i => realIntegerMatrix M (fun j => aeval (t u) (P j)) i - (β i : ℝ)) *
        B.value (Sum.elim (t u) (fun i => (β i : ℝ)))) :
    ∃ (c : Fin m → ℤ) (Q : PolynomialPatch σ s (d + E)),
      Q.kernel.lip = (q : ℝ≥0) * (2 * (q : ℝ≥0) ^ d + 1) + (Ψ c).lip * K + B.kernel.lip ∧
      S / (q : ℝ) ^ d ≤ 𝔼 u, score u * Q.value (t u) := by
  classical
  let x : Ω → Fin d → ℝ := fun u j => aeval (t u) (P j)
  let β : Ω → Fin m → ℤ := fun u => nearestIntegerLift (realIntegerMatrix M (x u))
  let H : Ω → ℝ := fun u => (Ψ (β u)).value (fun i => realIntegerMatrix M (x u) i - (β u i : ℝ)) *
    B.value (Sum.elim (t u) (fun i => (β u i : ℝ)))
  have hS : S ≤ 𝔼 u, score u * H u := by
    simpa only [PatchKernel.buffered_family_sum_eq_nearest] using hscore
  let cell : (Fin d → Fin q) → Ω → ℝ :=
    fun a u => (torusGridKernel d q hq a).periodicValue (x u - torusGridCenter q a)
  let : NeZero q := ⟨by omega⟩
  obtain ⟨a, ha⟩ := exists_weighted_partition_score (fun u => score u * H u) cell
    (fun u => sum_torusGridKernel_periodicValue d q hq (x u)) hS
  have hcellscore : S / (q : ℝ) ^ d ≤ 𝔼 u, (score u * H u) * cell a u := by
    simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using ha
  let active : Set Ω := {u | cell a u ≠ 0 ∧
    (Ψ (β u)).value (fun i => realIntegerMatrix M (x u) i - (β u i : ℝ)) ≠ 0}
  obtain ⟨c, hc⟩ := exists_torusCell_affine_recovery hq active M a x β hM hmesh
    (fun u hu => hu.1) (fun u hu => (Ψ (β u)).support _ hu.2)
  let A := polynomialTorusCell w hw hws hmono P hP q hq a
  have hweightA : ∀ i j, M i j ≠ 0 → A.weight j ≤ p i := hweight
  let Q := A.recoveredPatch B (Ψ c) M (torusGridCenter q a) c K hM hweightA
  refine ⟨c, Q, ?_, ?_⟩
  · change A.kernel.lip + (Ψ c).lip * K + B.kernel.lip = _
    exact congrArg (fun L => L + (Ψ c).lip * K + B.kernel.lip)
      (polynomialTorusCell_lip w hw hws hmono P hP q hq a)
  · have hvalue (u : Ω) : Q.value (t u) = cell a u * H u := by
      have hslots : A.form.slots (t u) = constantSlots (x u - torusGridCenter q a) := by
        apply TriangularSlots.ext
        intro z j
        have hshift : ∀ i, P i - C (torusGridCenter q a i) ∈
            weightedSupportLE (fun _ : σ => 1) (w i) :=
          fun i => (weightedSupportLE _ _).sub_mem (hP i) (weightedSupportLE_C _ _ _)
        change ((PolynomialSlots.ofCoordinates (w := w)
          (fun i => P i - C (torusGridCenter q a i)) hshift).slots (t u)).center z j = _
        rw [PolynomialSlots.ofCoordinates_center]
        simp [constantSlots, x]
      have hmatch : A.kernel.periodicValue (x u - torusGridCenter q a) ≠ 0 →
          (Ψ (β u)).value (fun i => realIntegerMatrix M (x u) i - (β u i : ℝ)) ≠ 0 →
          recoveredIntegerLift M c (A.kernel.integerLift (x u - torusGridCenter q a)) = β u := by
        intro h₁ h₂
        exact (hc u ⟨h₁, h₂⟩).symm
      change (A.recoveredPatch B (Ψ c) M (torusGridCenter q a) c K hM hweightA).value (t u) =
        A.kernel.periodicValue (x u - torusGridCenter q a) *
          ((Ψ (β u)).value (fun i => realIntegerMatrix M (x u) i - (β u i : ℝ)) *
            B.value (Sum.elim (t u) (fun i => (β u i : ℝ))))
      simpa only [mul_assoc] using A.recoveredPatch_value_eq_family B Ψ M (torusGridCenter q a)
        c K hM hweightA (hinvariant c) (t u) (x u) hslots (β u) (nearestIntegerLift_close _) hmatch
    apply hcellscore.trans_eq
    apply Finset.expect_congr rfl
    intro u _
    rw [hvalue]
    ring

end Erdos3

end

section

namespace Erdos3

open MvPolynomial
open scoped NNReal BigOperators

namespace PolynomialPatch

theorem recoveredPatch_value_eq_buffered {σ : Type*} {s d E m : ℕ} {p : Fin m → ℕ}
    (A : PolynomialPatch σ s d)
    (B : WeightedParameterPatch (σ ⊕ Fin m) (Sum.elim (fun _ => 1) p) s E)
    (Ψ : PatchKernel m) (M : Fin m → Fin d → ℤ) (a : Fin d → ℝ) (c : Fin m → ℤ) (K : ℝ≥0)
    (hM : ∀ i, (∑ j, |(M i j : ℝ)|) ≤ K)
    (hweight : ∀ i j, M i j ≠ 0 → A.weight j ≤ p i)
    (t : σ → ℝ) (x : Fin d → ℝ) (hslots : A.form.slots t = constantSlots (x - a))
    (β : Fin m → ℤ) (hβ : ∀ i, |realIntegerMatrix M x i - (β i : ℝ)| ≤ 1 / 2)
    (hmatch : A.kernel.periodicValue (x - a) ≠ 0 →
      Ψ.value (fun i => realIntegerMatrix M x i - (β i : ℝ)) ≠ 0 →
      recoveredIntegerLift M c (A.kernel.integerLift (x - a)) = β) :
    (A.recoveredPatch B Ψ M a c K hM hweight).value t =
      A.kernel.periodicValue (x - a) * Ψ.value (fun i => realIntegerMatrix M x i - (β i : ℝ)) *
        B.value (Sum.elim t (fun i => (β i : ℝ))) := by
  exact A.recoveredPatch_value_eq_family B (fun _ => Ψ) M a c K hM hweight
    (fun _ => rfl) t x hslots β hβ hmatch

end PolynomialPatch

theorem exists_buffered_recovered_patch {σ Ω : Type*} [Fintype Ω] {s d E m : ℕ}
    (w : Fin d → ℕ) (hw : ∀ j, 1 ≤ w j) (hws : ∀ j, w j ≤ s) (hmono : Monotone w)
    (P : Fin d → MvPolynomial σ ℝ) (hP : ∀ j, P j ∈ weightedSupportLE (fun _ : σ => 1) (w j))
    (p : Fin m → ℕ) (B : WeightedParameterPatch (σ ⊕ Fin m) (Sum.elim (fun _ => 1) p) s E)
    (Ψ : PatchKernel m) (M : Fin m → Fin d → ℤ) (K : ℝ≥0)
    (hM : ∀ i, (∑ j, |(M i j : ℝ)|) ≤ K) (hweight : ∀ i j, M i j ≠ 0 → w j ≤ p i)
    (q : ℕ) (hq : 8 ≤ q) (hmesh : 16 * (K : ℝ) ≤ q)
    (t : Ω → σ → ℝ) (score : Ω → ℝ) {S : ℝ}
    (hscore : S ≤ 𝔼 u, score u * ∑' β : Fin m → ℤ,
      Ψ.value (fun i => realIntegerMatrix M (fun j => aeval (t u) (P j)) i - (β i : ℝ)) *
        B.value (Sum.elim (t u) (fun i => (β i : ℝ)))) :
    ∃ Q : PolynomialPatch σ s (d + E),
      Q.kernel.lip = (q : ℝ≥0) * (2 * (q : ℝ≥0) ^ d + 1) + Ψ.lip * K + B.kernel.lip ∧
      S / (q : ℝ) ^ d ≤ 𝔼 u, score u * Q.value (t u) := by
  obtain ⟨c, Q, hQlip, hQscore⟩ := exists_fiberwise_recovered_patch w hw hws hmono P hP p B
    (fun _ => Ψ) M K hM hweight (fun _ _ => rfl) q hq hmesh t score hscore
  exact ⟨Q, hQlip, hQscore⟩

end Erdos3

end

section

namespace Erdos3

open MvPolynomial
open scoped NNReal BigOperators

theorem exists_fiberwise_weighted_patch {σ Ω : Type*} [Fintype Ω] {s d E m : ℕ}
    (w : Fin d → ℕ) (hw : ∀ j, 1 ≤ w j) (hws : ∀ j, w j ≤ s) (hmono : Monotone w)
    (P : Fin d → MvPolynomial σ ℝ) (hP : ∀ j, P j ∈ weightedSupportLE (fun _ : σ => 1) (w j))
    (p : Fin m → ℕ) (B : WeightedParameterPatch (σ ⊕ Fin m) (Sum.elim (fun _ => 1) p) s E)
    (χ : PatchKernel m) (F : (Fin m → ℤ) → (Fin m → ℝ) → ℝ) (L C : ℝ≥0) (hC : 1 ≤ C)
    (hF : ∀ β, LipschitzWith L (F β)) (hFbound : ∀ β y, F β y ∈ Set.Icc (0 : ℝ) C)
    (M : Fin m → Fin d → ℤ) (K : ℝ≥0)
    (hM : ∀ i, (∑ j, |(M i j : ℝ)|) ≤ K) (hweight : ∀ i j, M i j ≠ 0 → w j ≤ p i)
    (hinvariant : ∀ c k, F (recoveredIntegerLift M c k) = F c)
    (q : ℕ) (hq : 8 ≤ q) (hmesh : 16 * (K : ℝ) ≤ q)
    (t : Ω → σ → ℝ) (score : Ω → ℝ) {S : ℝ}
    (hscore : S ≤ 𝔼 u, score u * ∑' β : Fin m → ℤ,
      χ.value (fun i => realIntegerMatrix M (fun j => aeval (t u) (P j)) i - (β i : ℝ)) *
        F β (fun i => realIntegerMatrix M (fun j => aeval (t u) (P j)) i - (β i : ℝ)) *
        B.value (Sum.elim (t u) (fun i => (β i : ℝ)))) :
    ∃ Q : PolynomialPatch σ s (d + E),
      Q.kernel.lip ≤ (q : ℝ≥0) * (2 * (q : ℝ≥0) ^ d + 1) +
        (χ.lip + L / C) * K + B.kernel.lip ∧
      S / ((C : ℝ) * (q : ℝ) ^ d) ≤ 𝔼 u, score u * Q.value (t u) := by
  let Ψ : (Fin m → ℤ) → PatchKernel m := fun β => χ.weightBounded (F β) L C hC (hF β) (hFbound β)
  have hΨ : ∀ c k, (Ψ (recoveredIntegerLift M c k)).value = (Ψ c).value := by
    intro c k
    funext y
    simp only [Ψ, PatchKernel.weightBounded_value, hinvariant]
  have hnormalized : S / (C : ℝ) ≤ 𝔼 u, score u * ∑' β : Fin m → ℤ,
      (Ψ β).value (fun i => realIntegerMatrix M (fun j => aeval (t u) (P j)) i - (β i : ℝ)) *
        B.value (Sum.elim (t u) (fun i => (β i : ℝ))) := by
    apply (div_le_div_of_nonneg_right hscore C.coe_nonneg).trans_eq
    rw [Finset.expect_div]
    apply Finset.expect_congr rfl
    intro u _
    simp only [Ψ, PatchKernel.weightBounded_value, div_mul_eq_mul_div]
    rw [tsum_div_const]
    ring
  obtain ⟨c, Q, hQlip, hQscore⟩ := exists_fiberwise_recovered_patch w hw hws hmono P hP p B Ψ
    M K hM hweight hΨ q hq hmesh t score hnormalized
  exact ⟨Q, hQlip.le, by simpa only [div_div] using hQscore⟩

theorem exists_discrete_weighted_recovered_patch {σ Ω A : Type*} [Fintype Ω] [AddCommGroup A]
    {s d E m : ℕ}
    (w : Fin d → ℕ) (hw : ∀ j, 1 ≤ w j) (hws : ∀ j, w j ≤ s) (hmono : Monotone w)
    (P : Fin d → MvPolynomial σ ℝ) (hP : ∀ j, P j ∈ weightedSupportLE (fun _ : σ => 1) (w j))
    (p : Fin m → ℕ) (B : WeightedParameterPatch (σ ⊕ Fin m) (Sum.elim (fun _ => 1) p) s E)
    (χ : PatchKernel m) (N : ℕ) (π : (Fin m → ℤ) →+ A)
    (F : (Fin m → ZMod N) → A → (Fin m → ℝ) → ℝ) (L C : ℝ≥0) (hC : 1 ≤ C)
    (hF : ∀ r z, LipschitzWith L (F r z)) (hFbound : ∀ r z y, F r z y ∈ Set.Icc (0 : ℝ) C)
    (M : Fin m → Fin d → ℤ) (K : ℝ≥0)
    (hM : ∀ i, (∑ j, |(M i j : ℝ)|) ≤ K) (hweight : ∀ i j, M i j ≠ 0 → w j ≤ p i)
    (hdiv : ∀ i j, (N : ℤ) ∣ M i j) (hπ : ∀ j, π (fun i => M i j) = 0)
    (q : ℕ) (hq : 8 ≤ q) (hmesh : 16 * (K : ℝ) ≤ q)
    (t : Ω → σ → ℝ) (score : Ω → ℝ) {S : ℝ}
    (hscore : S ≤ 𝔼 u, score u * ∑' β : Fin m → ℤ,
      χ.value (fun i => realIntegerMatrix M (fun j => aeval (t u) (P j)) i - (β i : ℝ)) *
        F (fun i => (β i : ZMod N)) (π β)
          (fun i => realIntegerMatrix M (fun j => aeval (t u) (P j)) i - (β i : ℝ)) *
        B.value (Sum.elim (t u) (fun i => (β i : ℝ)))) :
    ∃ Q : PolynomialPatch σ s (d + E),
      Q.kernel.lip ≤ (q : ℝ≥0) * (2 * (q : ℝ≥0) ^ d + 1) +
        (χ.lip + L / C) * K + B.kernel.lip ∧
      S / ((C : ℝ) * (q : ℝ) ^ d) ≤ 𝔼 u, score u * Q.value (t u) := by
  exact exists_fiberwise_weighted_patch w hw hws hmono P hP p B χ
    (fun β => F (fun i => (β i : ZMod N)) (π β)) L C hC
    (fun β => hF _ _) (fun β => hFbound _ _) M K hM hweight
    (recoveredIntegerLift_discrete_data M N hdiv π hπ F) q hq hmesh t score hscore

end Erdos3

end

section

namespace Erdos3

open MvPolynomial
open scoped NNReal BigOperators

theorem exists_weighted_recovered_patch {σ Ω : Type*} [Fintype Ω] {s d E m : ℕ}
    (w : Fin d → ℕ) (hw : ∀ j, 1 ≤ w j) (hws : ∀ j, w j ≤ s) (hmono : Monotone w)
    (P : Fin d → MvPolynomial σ ℝ) (hP : ∀ j, P j ∈ weightedSupportLE (fun _ : σ => 1) (w j))
    (p : Fin m → ℕ) (B : WeightedParameterPatch (σ ⊕ Fin m) (Sum.elim (fun _ => 1) p) s E)
    (χ : PatchKernel m) (F : (Fin m → ℝ) → ℝ) (L C : ℝ≥0) (hC : 1 ≤ C)
    (hF : LipschitzWith L F) (hFbound : ∀ y, F y ∈ Set.Icc (0 : ℝ) C)
    (M : Fin m → Fin d → ℤ) (K : ℝ≥0)
    (hM : ∀ i, (∑ j, |(M i j : ℝ)|) ≤ K) (hweight : ∀ i j, M i j ≠ 0 → w j ≤ p i)
    (q : ℕ) (hq : 8 ≤ q) (hmesh : 16 * (K : ℝ) ≤ q)
    (t : Ω → σ → ℝ) (score : Ω → ℝ) {S : ℝ}
    (hscore : S ≤ 𝔼 u, score u * ∑' β : Fin m → ℤ,
      χ.value (fun i => realIntegerMatrix M (fun j => aeval (t u) (P j)) i - (β i : ℝ)) *
        F (fun i => realIntegerMatrix M (fun j => aeval (t u) (P j)) i - (β i : ℝ)) *
        B.value (Sum.elim (t u) (fun i => (β i : ℝ)))) :
    ∃ Q : PolynomialPatch σ s (d + E),
      Q.kernel.lip = (q : ℝ≥0) * (2 * (q : ℝ≥0) ^ d + 1) +
        (χ.lip + L / C) * K + B.kernel.lip ∧
      S / ((C : ℝ) * (q : ℝ) ^ d) ≤ 𝔼 u, score u * Q.value (t u) := by
  let Ψ := χ.weightBounded F L C hC hF hFbound
  have hnormalized : S / (C : ℝ) ≤ 𝔼 u, score u * ∑' β : Fin m → ℤ,
      Ψ.value (fun i => realIntegerMatrix M (fun j => aeval (t u) (P j)) i - (β i : ℝ)) *
        B.value (Sum.elim (t u) (fun i => (β i : ℝ))) := by
    apply (div_le_div_of_nonneg_right hscore C.coe_nonneg).trans_eq
    rw [Finset.expect_div]
    apply Finset.expect_congr rfl
    intro u _
    rw [χ.weightBounded_tsum F L C hC hF hFbound]
    ring
  obtain ⟨Q, hQlip, hQscore⟩ := exists_buffered_recovered_patch w hw hws hmono P hP p B Ψ M K
    hM hweight q hq hmesh t score hnormalized
  refine ⟨Q, ?_, ?_⟩
  · simpa only [Ψ, PatchKernel.weightBounded_lip] using hQlip
  · simpa only [div_div] using hQscore

end Erdos3

end

section

namespace Erdos3

open MvPolynomial
open scoped NNReal BigOperators

theorem exists_discounted_recovered_patch {σ Ω : Type*} [Fintype Ω] {s d E m : ℕ}
    (w : Fin d → ℕ) (hw : ∀ j, 1 ≤ w j) (hws : ∀ j, w j ≤ s) (hmono : Monotone w)
    (P : Fin d → MvPolynomial σ ℝ) (hP : ∀ j, P j ∈ weightedSupportLE (fun _ : σ => 1) (w j))
    (p : Fin m → ℕ) (B : WeightedParameterPatch (σ ⊕ Fin m) (Sum.elim (fun _ => 1) p) s E)
    (χ : PatchKernel m) (F : (Fin m → ℤ) → (Fin m → ℝ) → ℝ) (L C : ℝ≥0) (hC : 1 ≤ C)
    (hF : ∀ β, LipschitzWith L (F β)) (hFbound : ∀ β y, F β y ∈ Set.Icc (0 : ℝ) C)
    (M : Fin m → Fin d → ℤ) (K : ℝ≥0)
    (hM : ∀ i, (∑ j, |(M i j : ℝ)|) ≤ K) (hweight : ∀ i j, M i j ≠ 0 → w j ≤ p i)
    (hinvariant : ∀ c k, F (recoveredIntegerLift M c k) = F c)
    (q : ℕ) (hq : 8 ≤ q) (hmesh : 16 * (K : ℝ) ≤ q)
    (t : Ω → σ → ℝ) (f : Ω → ℝ) (G : Ω → (Fin m → ℤ) → ℝ) {lam δ ε S : ℝ}
    (hf : ∀ u, 0 ≤ f u) (hlam : 0 ≤ lam) (hδ : 0 ≤ δ)
    (hdiscount : (1 + δ) * (1 - ε) ≤ 1 - δ)
    (hlower : ∀ u β, (1 - δ) *
      F β (fun i => realIntegerMatrix M (fun j => aeval (t u) (P j)) i - (β i : ℝ)) ≤ G u β)
    (hupper : ∀ u β, G u β ≤ (1 + δ) *
      F β (fun i => realIntegerMatrix M (fun j => aeval (t u) (P j)) i - (β i : ℝ)))
    (hscore : S ≤ 𝔼 u, (f u - lam) * ∑' β : Fin m → ℤ,
      χ.value (fun i => realIntegerMatrix M (fun j => aeval (t u) (P j)) i - (β i : ℝ)) *
        G u β * B.value (Sum.elim (t u) (fun i => (β i : ℝ)))) :
    ∃ Q : PolynomialPatch σ s (d + E),
      Q.kernel.lip ≤ (q : ℝ≥0) * (2 * (q : ℝ≥0) ^ d + 1) +
        (χ.lip + L / C) * K + B.kernel.lip ∧
      S / ((1 + δ) * (C : ℝ) * (q : ℝ) ^ d) ≤
        𝔼 u, (f u - (1 - ε) * lam) * Q.value (t u) := by
  have hs := buffered_score_discount χ
    (fun u => realIntegerMatrix M (fun j => aeval (t u) (P j)))
    (fun u β => B.value (Sum.elim (t u) (fun i => (β i : ℝ)))) G
    (fun u β => F β (fun i => realIntegerMatrix M (fun j => aeval (t u) (P j)) i - (β i : ℝ)))
    f hδ hf hlam (fun u β => (B.value_mem_Icc _).1) (fun u β => (hFbound _ _).1)
    hlower hupper hdiscount hscore
  obtain ⟨Q, hQlip, hQscore⟩ := exists_fiberwise_weighted_patch w hw hws hmono P hP p B χ F
    L C hC hF hFbound M K hM hweight hinvariant q hq hmesh t
    (fun u => f u - (1 - ε) * lam) hs
  refine ⟨Q, hQlip, ?_⟩
  simpa only [div_div, mul_assoc] using hQscore

end Erdos3

end

section

namespace Erdos3

open MvPolynomial
open scoped NNReal BigOperators

theorem exists_modeled_discounted_patch {σ Ω U I : Type*} [Fintype Ω] [Fintype U] [Fintype I] {s d E m : ℕ}
    (w : Fin d → ℕ) (hw : ∀ j, 1 ≤ w j) (hws : ∀ j, w j ≤ s) (hmono : Monotone w)
    (P : Fin d → MvPolynomial σ ℝ) (hP : ∀ j, P j ∈ weightedSupportLE (fun _ : σ => 1) (w j))
    (p : Fin m → ℕ) (B : WeightedParameterPatch (σ ⊕ Fin m) (Sum.elim (fun _ => 1) p) s E)
    (χ : PatchKernel m) (F : (Fin m → ℤ) → (Fin m → ℝ) → ℝ) (L C : ℝ≥0) (hC : 1 ≤ C)
    (hF : ∀ β, LipschitzWith L (F β)) (hFbound : ∀ β y, F β y ∈ Set.Icc (0 : ℝ) C)
    (M : Fin m → Fin d → ℤ) (K : ℝ≥0)
    (hM : ∀ i, (∑ j, |(M i j : ℝ)|) ≤ K) (hweight : ∀ i j, M i j ≠ 0 → w j ≤ p i)
    (hinvariant : ∀ c k, F (recoveredIntegerLift M c k) = F c)
    (q : ℕ) (hq : 8 ≤ q) (hmesh : 16 * (K : ℝ) ≤ q)
    (t : Ω → σ → ℝ) (f : Ω → ℝ) (G : Ω → (Fin m → ℤ) → ℝ) {lam δ ε S : ℝ}
    (hf : ∀ u, 0 ≤ f u) (hlam : 0 ≤ lam) (hδ : 0 ≤ δ)
    (hdiscount : (1 + δ) * (1 - ε) ≤ 1 - δ)
    (hlower : ∀ u β, (1 - δ) *
      F β (fun i => realIntegerMatrix M (fun j => aeval (t u) (P j)) i - (β i : ℝ)) ≤ G u β)
    (hupper : ∀ u β, G u β ≤ (1 + δ) *
      F β (fun i => realIntegerMatrix M (fun j => aeval (t u) (P j)) i - (β i : ℝ)))
    (ψ : U → Ω) (e : Ω → ℂ) (J : I → Ω → ℂ) (c : I → ℂ)
    (hmodel : (fun u => (bufferedScalarScore χ
      (fun u => realIntegerMatrix M (fun j => aeval (t u) (P j)))
      (fun u b => B.value (Sum.elim (t u) (fun i => (b i : ℝ)))) f lam u : ℂ)) =
        (∑ i, c i • J i) + e)
    {M₀ η α β : ℝ} (hη : 0 ≤ η) (hc : (∑ i, ‖c i‖) ≤ M₀)
    (hatom : ∀ i, ‖(𝔼 u, (G u (nearestIntegerLift
      (realIntegerMatrix M (fun j => aeval (t u) (P j)))) : ℂ) * J i u) -
        (𝔼 a, J i (ψ a))‖ ≤ η)
    (heA : ‖𝔼 u, (G u (nearestIntegerLift
      (realIntegerMatrix M (fun j => aeval (t u) (P j)))) : ℂ) * e u‖ ≤ α)
    (heB : ‖𝔼 a, e (ψ a)‖ ≤ β)
    (hscore : S ≤ 𝔼 a, bufferedScalarScore χ
      (fun u => realIntegerMatrix M (fun j => aeval (t u) (P j)))
      (fun u b => B.value (Sum.elim (t u) (fun i => (b i : ℝ)))) f lam (ψ a)) :
    ∃ Q : PolynomialPatch σ s (d + E),
      Q.kernel.lip ≤ (q : ℝ≥0) * (2 * (q : ℝ≥0) ^ d + 1) +
        (χ.lip + L / C) * K + B.kernel.lip ∧
      (S - (M₀ * η + α + β)) / ((1 + δ) * (C : ℝ) * (q : ℝ) ^ d) ≤
        𝔼 u, (f u - (1 - ε) * lam) * Q.value (t u) := by
  have hs := buffered_model_score_transfer χ
    (fun u => realIntegerMatrix M (fun j => aeval (t u) (P j)))
    (fun u b => B.value (Sum.elim (t u) (fun i => (b i : ℝ)))) G f lam ψ e J c
    hmodel hη hc hatom heA heB hscore
  exact exists_discounted_recovered_patch w hw hws hmono P hP p B χ F L C hC hF hFbound
    M K hM hweight hinvariant q hq hmesh t f G hf hlam hδ hdiscount hlower hupper hs

end Erdos3

end

section

namespace Erdos3.PolynomialPatch

open scoped NNReal BigOperators

variable {σ : Type*} {s d₀ d D j detector E m : ℕ} {p : Fin m → ℕ}

noncomputable def recursiveRecoveredPatch (A : PolynomialPatch σ s detector)
    (B : WeightedParameterPatch (σ ⊕ Fin m) (Sum.elim (fun _ => 1) p) s E)
    (Ψ : PatchKernel m) (M : Fin m → Fin detector → ℤ)
    (a : Fin detector → ℝ) (c : Fin m → ℤ) (K : ℝ≥0)
    (hM : ∀ i, (∑ k, |(M i k : ℝ)|) ≤ K)
    (hweight : ∀ i k, M i k ≠ 0 → A.weight k ≤ p i)
    (hs : 1 ≤ s) (hD : D ≤ d) (hE : E ≤ d₀ + s * (d-D))
    (hdetector : detector ≤ j * D) (hj : j ≤ s) :
    PolynomialPatch σ s (d₀ + s * d) :=
  (A.recoveredPatch B Ψ M a c K hM hweight).padRank hs
    (recursive_patch_step_rank_bound hD hE hdetector hj)

@[simp] theorem recursiveRecoveredPatch_value (A : PolynomialPatch σ s detector)
    (B : WeightedParameterPatch (σ ⊕ Fin m) (Sum.elim (fun _ => 1) p) s E)
    (Ψ : PatchKernel m) (M : Fin m → Fin detector → ℤ)
    (a : Fin detector → ℝ) (c : Fin m → ℤ) (K : ℝ≥0)
    (hM : ∀ i, (∑ k, |(M i k : ℝ)|) ≤ K)
    (hweight : ∀ i k, M i k ≠ 0 → A.weight k ≤ p i)
    (hs : 1 ≤ s) (hD : D ≤ d) (hE : E ≤ d₀ + s * (d-D))
    (hdetector : detector ≤ j * D) (hj : j ≤ s) (t : σ → ℝ) :
    (A.recursiveRecoveredPatch B Ψ M a c K hM hweight hs hD hE hdetector hj).value t =
      (A.recoveredPatch B Ψ M a c K hM hweight).value t :=
  padRank_value _ _ _ _

@[simp] theorem recursiveRecoveredPatch_lip (A : PolynomialPatch σ s detector)
    (B : WeightedParameterPatch (σ ⊕ Fin m) (Sum.elim (fun _ => 1) p) s E)
    (Ψ : PatchKernel m) (M : Fin m → Fin detector → ℤ)
    (a : Fin detector → ℝ) (c : Fin m → ℤ) (K : ℝ≥0)
    (hM : ∀ i, (∑ k, |(M i k : ℝ)|) ≤ K)
    (hweight : ∀ i k, M i k ≠ 0 → A.weight k ≤ p i)
    (hs : 1 ≤ s) (hD : D ≤ d) (hE : E ≤ d₀ + s * (d-D))
    (hdetector : detector ≤ j * D) (hj : j ≤ s) :
    (A.recursiveRecoveredPatch B Ψ M a c K hM hweight hs hD hE hdetector hj).kernel.lip =
      A.kernel.lip + Ψ.lip * K + B.kernel.lip + 4 := by
  rw [recursiveRecoveredPatch, padRank_lip, recoveredPatch_lip]

end Erdos3.PolynomialPatch

namespace Erdos3
open MvPolynomial
open scoped NNReal BigOperators

theorem exists_recursive_discounted_recovered_patch
    {σ Ω : Type*} [Fintype Ω] {s d₀ d D j detector E m : ℕ}
    (hs : 1 ≤ s) (hD : D ≤ d) (hE : E ≤ d₀ + s * (d-D))
    (hdetector : detector ≤ j * D) (hj : j ≤ s)
    (w : Fin detector → ℕ) (hw : ∀ k, 1 ≤ w k)
    (hws : ∀ k, w k ≤ s) (hmono : Monotone w)
    (P : Fin detector → MvPolynomial σ ℝ)
    (hP : ∀ k, P k ∈ weightedSupportLE (fun _ : σ => 1) (w k))
    (p : Fin m → ℕ) (B : WeightedParameterPatch (σ ⊕ Fin m) (Sum.elim (fun _ => 1) p) s E)
    (χ : PatchKernel m) (F : (Fin m → ℤ) → (Fin m → ℝ) → ℝ)
    (L C : ℝ≥0) (hC : 1 ≤ C)
    (hF : ∀ β, LipschitzWith L (F β)) (hFbound : ∀ β y, F β y ∈ Set.Icc (0 : ℝ) C)
    (M : Fin m → Fin detector → ℤ) (K : ℝ≥0)
    (hM : ∀ i, (∑ k, |(M i k : ℝ)|) ≤ K)
    (hweight : ∀ i k, M i k ≠ 0 → w k ≤ p i)
    (hinvariant : ∀ c k, F (recoveredIntegerLift M c k) = F c)
    (q : ℕ) (hq : 8 ≤ q) (hmesh : 16 * (K : ℝ) ≤ q)
    (t : Ω → σ → ℝ) (f : Ω → ℝ) (G : Ω → (Fin m → ℤ) → ℝ) {lam δ ε S : ℝ}
    (hf : ∀ u, 0 ≤ f u) (hlam : 0 ≤ lam) (hδ : 0 ≤ δ)
    (hdiscount : (1 + δ) * (1 - ε) ≤ 1 - δ)
    (hlower : ∀ u β, (1 - δ) * F β
      (fun i => realIntegerMatrix M (fun k => aeval (t u) (P k)) i - (β i : ℝ)) ≤ G u β)
    (hupper : ∀ u β, G u β ≤ (1 + δ) * F β
      (fun i => realIntegerMatrix M (fun k => aeval (t u) (P k)) i - (β i : ℝ)))
    (hscore : S ≤ 𝔼 u, (f u - lam) * ∑' β : Fin m → ℤ,
      χ.value (fun i => realIntegerMatrix M (fun k => aeval (t u) (P k)) i - (β i : ℝ)) *
        G u β * B.value (Sum.elim (t u) (fun i => (β i : ℝ)))) :
    ∃ Q : PolynomialPatch σ s (d₀ + s * d),
      Q.kernel.lip ≤ (q : ℝ≥0) * (2 * (q : ℝ≥0) ^ detector + 1) +
        (χ.lip + L / C) * K + B.kernel.lip + 4 ∧
      S / ((1 + δ) * (C : ℝ) * (q : ℝ) ^ detector) ≤
        𝔼 u, (f u - (1 - ε) * lam) * Q.value (t u) := by
  obtain ⟨Q, hQlip, hQscore⟩ := exists_discounted_recovered_patch w hw hws hmono P hP
    p B χ F L C hC hF hFbound M K hM hweight hinvariant q hq hmesh t f G hf hlam hδ
    hdiscount hlower hupper hscore
  let hRank := recursive_patch_step_rank_bound hD hE hdetector hj
  refine ⟨Q.padRank hs hRank, ?_, ?_⟩
  · rw [PolynomialPatch.padRank_lip]
    exact add_le_add hQlip le_rfl
  · simpa only [PolynomialPatch.padRank_value] using hQscore

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators

theorem finite_model_test_difference_weighted
    {V I : Type*} [AddCommGroup V] [Module ℂ V] [Fintype I]
    (A B : V →ₗ[ℂ] ℂ) (v e : V) (J : I → V) (c : I → ℂ)
    (hmodel : v = (∑ i, c i • J i) + e) :
    ‖A v - B v‖ ≤ (∑ i, ‖c i‖ * ‖A (J i) - B (J i)‖) + ‖A e‖ + ‖B e‖ := by
  have hid : A v - B v = (∑ i, c i * (A (J i) - B (J i))) + (A e - B e) := by
    rw [hmodel, map_add, map_add, map_sum, map_sum]
    simp only [map_smul, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    abel
  rw [hid]
  have hsum : ‖∑ i, c i * (A (J i) - B (J i))‖ ≤
      ∑ i, ‖c i‖ * ‖A (J i) - B (J i)‖ := by
    simpa only [norm_mul] using norm_sum_le Finset.univ (fun i => c i * (A (J i) - B (J i)))
  exact (norm_add_le _ _).trans ((add_le_add hsum (norm_sub_le _ _)).trans_eq (by ring))

theorem exists_productive_averaged_model_transfer
    {H V I : Type*} [Fintype H] [AddCommGroup V] [Module ℂ V] [Fintype I]
    (law : FiniteProbabilityWeights H) (productive : Finset H)
    (A B : H → V →ₗ[ℂ] ℂ) (v e : V) (J : I → V) (c : I → ℂ)
    (hmodel : v = (∑ i, c i • J i) + e) {τ ρ : ℝ}
    (hτ : 0 < τ) (hρ : 0 < ρ) (hmass : τ ≤ law.mass productive)
    (hmean : law.mean (fun h =>
      (∑ i, ‖c i‖ * ‖A h (J i) - B h (J i)‖) + ‖A h e‖ + ‖B h e‖) ≤ τ * ρ / 8)
    (hscore : ∀ h ∈ productive, ρ ≤ (B h v).re) :
    ∃ h ∈ productive, ρ / 2 ≤ (A h v).re := by
  let err := fun h => (∑ i, ‖c i‖ * ‖A h (J i) - B h (J i)‖) + ‖A h e‖ + ‖B h e‖
  have herr : ∀ h, 0 ≤ err h := by intro h; dsimp only [err]; positivity
  obtain ⟨h, hp, _, he⟩ := exists_productive_good_path law productive ∅ err
    hτ (show 0 < ρ / 2 by positivity) herr hmass
    (by simp only [FiniteProbabilityWeights.mass, Finset.sum_empty]; positivity)
    (by dsimp only [err]; convert hmean using 1; ring)
  refine ⟨h, hp, ?_⟩
  have hd := (finite_model_test_difference_weighted (A h) (B h) v e J c hmodel).trans he
  have hre := (neg_le_abs ((A h v - B h v).re)).trans ((Complex.abs_re_le_norm _).trans hd)
  simp only [Complex.sub_re] at hre
  linarith [hscore h hp]

theorem exists_averaged_buffered_score
    {H Ω U I : Type*} [Fintype H] [Fintype Ω] [Fintype U] [Fintype I] {m : ℕ}
    (law : FiniteProbabilityWeights H) (productive : Finset H)
    (χ : PatchKernel m) (x : Ω → Fin m → ℝ)
    (T : Ω → (Fin m → ℤ) → ℝ) (G : H → Ω → (Fin m → ℤ) → ℝ)
    (f : Ω → ℝ) (lam : ℝ) (ψ : H → U → Ω)
    (e : Ω → ℂ) (J : I → Ω → ℂ) (c : I → ℂ)
    (hmodel : (fun u => (bufferedScalarScore χ x T f lam u : ℂ)) =
      (∑ i, c i • J i) + e) {τ ρ : ℝ}
    (hτ : 0 < τ) (hρ : 0 < ρ) (hmass : τ ≤ law.mass productive)
    (hmean : law.mean (fun h =>
      (∑ i, ‖c i‖ * ‖(𝔼 u, (G h u (nearestIntegerLift (x u)) : ℂ) * J i u) -
        (𝔼 a, J i (ψ h a))‖) +
      ‖𝔼 u, (G h u (nearestIntegerLift (x u)) : ℂ) * e u‖ +
      ‖𝔼 a, e (ψ h a)‖) ≤ τ * ρ / 8)
    (hscore : ∀ h ∈ productive, ρ ≤ 𝔼 a, bufferedScalarScore χ x T f lam (ψ h a)) :
    ∃ h ∈ productive, ρ / 2 ≤ 𝔼 u, (f u - lam) * ∑' b,
      χ.value (fun i => x u i - (b i : ℝ)) * G h u b * T u b := by
  let A := fun h => finiteWeightedTest id (fun u => (G h u (nearestIntegerLift (x u)) : ℂ))
  let B := fun h => finiteWeightedTest (ψ h) (fun _ => (1 : ℂ))
  have hmean' : law.mean (fun h => (∑ i, ‖c i‖ * ‖A h (J i) - B h (J i)‖) +
      ‖A h e‖ + ‖B h e‖) ≤ τ * ρ / 8 := by
    simpa only [A, B, finiteWeightedTest, LinearMap.coe_mk, AddHom.coe_mk, id_eq, one_mul] using hmean
  have hscore' : ∀ h ∈ productive, ρ ≤ (B h (fun u => (bufferedScalarScore χ x T f lam u : ℂ))).re := by
    intro h hh
    simpa only [B, ← Complex.ofReal_one, finiteWeightedTest_real, one_mul] using hscore h hh
  obtain ⟨h, hh, hs⟩ := exists_productive_averaged_model_transfer law productive A B
    _ e J c hmodel hτ hρ hmass hmean' hscore'
  refine ⟨h, hh, ?_⟩
  simpa only [A, finiteWeightedTest_real, id_eq, bufferedScalarScore_weighted] using hs

open MvPolynomial
open scoped NNReal

theorem exists_averaged_modeled_discounted_patch
    {H σ Ω U I : Type*} [Fintype H] [Fintype Ω] [Fintype U] [Fintype I]
    {s d E m : ℕ} (law : FiniteProbabilityWeights H) (productive : Finset H)
    (w : Fin d → ℕ) (hw : ∀ j, 1 ≤ w j) (hws : ∀ j, w j ≤ s) (hmono : Monotone w)
    (P : Fin d → MvPolynomial σ ℝ) (hP : ∀ j, P j ∈ weightedSupportLE (fun _ : σ => 1) (w j))
    (p : Fin m → ℕ) (B : WeightedParameterPatch (σ ⊕ Fin m) (Sum.elim (fun _ => 1) p) s E)
    (χ : PatchKernel m) (F : H → (Fin m → ℤ) → (Fin m → ℝ) → ℝ)
    (L C : ℝ≥0) (hC : 1 ≤ C)
    (hF : ∀ h ∈ productive, ∀ β, LipschitzWith L (F h β))
    (hFbound : ∀ h ∈ productive, ∀ β y, F h β y ∈ Set.Icc (0 : ℝ) C)
    (M : Fin m → Fin d → ℤ) (K : ℝ≥0)
    (hM : ∀ i, (∑ j, |(M i j : ℝ)|) ≤ K) (hweight : ∀ i j, M i j ≠ 0 → w j ≤ p i)
    (hinvariant : ∀ h ∈ productive, ∀ c k, F h (recoveredIntegerLift M c k) = F h c)
    (q : ℕ) (hq : 8 ≤ q) (hmesh : 16 * (K : ℝ) ≤ q)
    (t : Ω → σ → ℝ) (f : Ω → ℝ) (G : H → Ω → (Fin m → ℤ) → ℝ) {lam δ ε : ℝ}
    (hf : ∀ u, 0 ≤ f u) (hlam : 0 ≤ lam) (hδ : 0 ≤ δ)
    (hdiscount : (1 + δ) * (1 - ε) ≤ 1 - δ)
    (hlower : ∀ h ∈ productive, ∀ u β, (1 - δ) *
      F h β (fun i => realIntegerMatrix M (fun j => aeval (t u) (P j)) i - (β i : ℝ)) ≤ G h u β)
    (hupper : ∀ h ∈ productive, ∀ u β, G h u β ≤ (1 + δ) *
      F h β (fun i => realIntegerMatrix M (fun j => aeval (t u) (P j)) i - (β i : ℝ)))
    (ψ : H → U → Ω) (e : Ω → ℂ) (J : I → Ω → ℂ) (c : I → ℂ)
    (hmodel : (fun u => (bufferedScalarScore χ
      (fun u => realIntegerMatrix M (fun j => aeval (t u) (P j)))
      (fun u b => B.value (Sum.elim (t u) (fun i => (b i : ℝ)))) f lam u : ℂ)) =
        (∑ i, c i • J i) + e)
    {τ ρ : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ) (hmass : τ ≤ law.mass productive)
    (hmean : law.mean (fun h =>
      (∑ i, ‖c i‖ * ‖(𝔼 u, (G h u (nearestIntegerLift
        (realIntegerMatrix M (fun j => aeval (t u) (P j)))) : ℂ) * J i u) -
        (𝔼 a, J i (ψ h a))‖) +
      ‖𝔼 u, (G h u (nearestIntegerLift
        (realIntegerMatrix M (fun j => aeval (t u) (P j)))) : ℂ) * e u‖ +
      ‖𝔼 a, e (ψ h a)‖) ≤ τ * ρ / 8)
    (hscore : ∀ h ∈ productive, ρ ≤ 𝔼 a, bufferedScalarScore χ
      (fun u => realIntegerMatrix M (fun j => aeval (t u) (P j)))
      (fun u b => B.value (Sum.elim (t u) (fun i => (b i : ℝ)))) f lam (ψ h a)) :
    ∃ Q : PolynomialPatch σ s (d + E),
      Q.kernel.lip ≤ (q : ℝ≥0) * (2 * (q : ℝ≥0) ^ d + 1) +
        (χ.lip + L / C) * K + B.kernel.lip ∧
      (ρ / 2) / ((1 + δ) * (C : ℝ) * (q : ℝ) ^ d) ≤
        𝔼 u, (f u - (1 - ε) * lam) * Q.value (t u) := by
  obtain ⟨h, hh, hs⟩ := exists_averaged_buffered_score law productive χ
    (fun u => realIntegerMatrix M (fun j => aeval (t u) (P j)))
    (fun u b => B.value (Sum.elim (t u) (fun i => (b i : ℝ)))) G
    f lam ψ e J c hmodel hτ hρ hmass hmean hscore
  exact exists_discounted_recovered_patch w hw hws hmono P hP p B χ (F h) L C hC
    (hF h hh) (hFbound h hh) M K hM hweight (hinvariant h hh) q hq hmesh
    t f (G h) hf hlam hδ hdiscount (hlower h hh) (hupper h hh) hs

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.MeasureGoodAtomTransfer
noncomputable section
namespace OAI

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators

theorem exists_measure_productive_good_path
    {H : Type*} [MeasurableSpace H] (μ : Measure H) [IsProbabilityMeasure μ]
    (productive : Set H) (hprod : MeasurableSet productive) (err : H → ℝ)
    (Q : H → Prop) (hQ : ∀ᵐ h ∂μ, Q h)
    {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    (herr : ∀ᵐ h ∂μ, 0 ≤ err h) (hi : Integrable err μ)
    (hmass : τ ≤ μ.real productive)
    (hmean : (∫ h, err h ∂μ) ≤ τ * r / 2) :
    ∃ h ∈ productive, Q h ∧ err h ≤ r := by
  classical
  by_contra! hn
  have hpoint : ∀ᵐ h ∂μ, productive.indicator (fun _ => r) h ≤ err h := by
    filter_upwards [hQ, herr] with h hq he
    by_cases hp : h ∈ productive
    · simpa only [Set.indicator_of_mem hp] using (hn h hp hq).le
    · simpa only [Set.indicator_of_notMem hp] using he
  have hh := integral_mono_ae ((integrable_const r).indicator hprod) hi hpoint
  rw [integral_indicator_const r hprod, smul_eq_mul] at hh
  have hm := mul_le_mul_of_nonneg_right hmass hr.le
  nlinarith [mul_pos hτ hr]

theorem exists_measure_productive_averaged_model_transfer
    {H V I : Type*} [MeasurableSpace H]
    [AddCommGroup V] [Module ℂ V] [Fintype I]
    (μ : Measure H) [IsProbabilityMeasure μ]
    (productive : Set H) (hprod : MeasurableSet productive)
    (A B : H → V →ₗ[ℂ] ℂ) (v e : V) (J : I → V) (c : I → ℂ)
    (hmodel : v = (∑ i, c i • J i) + e)
    (Q : H → Prop) (hQ : ∀ᵐ h ∂μ, Q h)
    {τ ρ : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ)
    (hmass : τ ≤ μ.real productive)
    (hi : Integrable (fun h =>
      (∑ i, ‖c i‖ * ‖A h (J i) - B h (J i)‖) + ‖A h e‖ + ‖B h e‖) μ)
    (hmean : (∫ h,
      (∑ i, ‖c i‖ * ‖A h (J i) - B h (J i)‖) + ‖A h e‖ + ‖B h e‖ ∂μ) ≤ τ * ρ / 4)
    (hscore : ∀ h ∈ productive, Q h → ρ ≤ (B h v).re) :
    ∃ h ∈ productive, Q h ∧ ρ / 2 ≤ (A h v).re := by
  let err := fun h =>
    (∑ i, ‖c i‖ * ‖A h (J i) - B h (J i)‖) + ‖A h e‖ + ‖B h e‖
  have herr : ∀ᵐ h ∂μ, 0 ≤ err h := Filter.Eventually.of_forall (by
    intro h
    dsimp only [err]
    positivity)
  obtain ⟨h, hp, hq, he⟩ := exists_measure_productive_good_path μ productive hprod
    err Q hQ hτ (show 0 < ρ / 2 by positivity) herr hi hmass
    (by convert hmean using 1; ring)
  refine ⟨h, hp, hq, ?_⟩
  have hd := (finite_model_test_difference_weighted (A h) (B h) v e J c hmodel).trans he
  have hre := (neg_le_abs ((A h v - B h v).re)).trans ((Complex.abs_re_le_norm _).trans hd)
  simp only [Complex.sub_re] at hre
  linarith [hscore h hp hq]

theorem integral_weighted_model_error_le
    {H I : Type*} [MeasurableSpace H] [Fintype I]
    (μ : Measure H) (f : I → H → ℂ) (a b : H → ℂ) (c : I → ℂ)
    (hf : ∀ i, Integrable (f i) μ) (ha : Integrable a μ) (hb : Integrable b μ)
    {M η α β : ℝ} (hη : 0 ≤ η) (hc : (∑ i, ‖c i‖) ≤ M)
    (hatom : ∀ i, (∫ h, ‖f i h‖ ∂μ) ≤ η)
    (hea : (∫ h, ‖a h‖ ∂μ) ≤ α) (heb : (∫ h, ‖b h‖ ∂μ) ≤ β) :
    Integrable (fun h => (∑ i, ‖c i‖ * ‖f i h‖) + ‖a h‖ + ‖b h‖) μ ∧
    (∫ h, (∑ i, ‖c i‖ * ‖f i h‖) + ‖a h‖ + ‖b h‖ ∂μ) ≤ M * η + α + β := by
  have hterm (i : I) : Integrable (fun h => ‖c i‖ * ‖f i h‖) μ :=
    (hf i).norm.const_mul _
  have hsum : Integrable (fun h => ∑ i, ‖c i‖ * ‖f i h‖) μ :=
    integrable_finsetSum _ (fun i _ => hterm i)
  refine ⟨(hsum.add ha.norm).add hb.norm, ?_⟩
  rw [integral_add (f := fun h => (∑ i, ‖c i‖ * ‖f i h‖) + ‖a h‖)
    (g := fun h => ‖b h‖) (hsum.add ha.norm) hb.norm,
    integral_add (f := fun h => ∑ i, ‖c i‖ * ‖f i h‖)
    (g := fun h => ‖a h‖) hsum ha.norm,
    integral_finsetSum _ (fun i _ => hterm i)]
  have hs : (∑ i, ∫ h, ‖c i‖ * ‖f i h‖ ∂μ) ≤ M * η := by
    calc
      _ = ∑ i, ‖c i‖ * (∫ h, ‖f i h‖ ∂μ) := by simp only [integral_const_mul]
      _ ≤ ∑ i, ‖c i‖ * η := Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (hatom i) (norm_nonneg _))
      _ = (∑ i, ‖c i‖) * η := (Finset.sum_mul _ _ _).symm
      _ ≤ M * η := mul_le_mul_of_nonneg_right hc hη
  linarith

end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators

theorem exists_measure_productive_path_off_exception
    {H : Type*} [MeasurableSpace H] (μ : Measure H) [IsProbabilityMeasure μ]
    (productive bad : Set H) (hprod : MeasurableSet productive) (hbad : MeasurableSet bad)
    (err : H → ℝ) (Q : H → Prop) (hQ : ∀ᵐ h ∂μ, Q h)
    {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    (herr : ∀ᵐ h ∂μ, 0 ≤ err h) (hi : Integrable err μ)
    (hmass : τ ≤ μ.real productive) (hbadmass : μ.real bad ≤ τ / 4)
    (hmean : (∫ h, err h ∂μ) ≤ τ * r / 4) :
    ∃ h ∈ productive, h ∉ bad ∧ Q h ∧ err h ≤ r := by
  classical
  by_contra! hn
  have hpoint : ∀ᵐ h ∂μ, productive.indicator (fun _ => r) h ≤
      bad.indicator (fun _ => r) h + err h := by
    filter_upwards [hQ, herr] with h hq he
    by_cases hp : h ∈ productive
    · by_cases hb : h ∈ bad
      · simp only [Set.indicator_of_mem hp, Set.indicator_of_mem hb]
        linarith
      · simp only [Set.indicator_of_mem hp, Set.indicator_of_notMem hb, zero_add]
        exact (hn h hp hb hq).le
    · simp only [Set.indicator_of_notMem hp]
      exact add_nonneg (Set.indicator_nonneg (fun _ _ => hr.le) _) he
  have hbi : Integrable (bad.indicator (fun _ : H => r)) μ :=
    (integrable_const r).indicator hbad
  have hh := integral_mono_ae ((integrable_const r).indicator hprod) (hbi.add hi) hpoint
  simp only [Pi.add_apply] at hh
  rw [integral_add hbi hi, integral_indicator_const r hprod,
    integral_indicator_const r hbad, smul_eq_mul, smul_eq_mul] at hh
  have hm := mul_le_mul_of_nonneg_right hmass hr.le
  have hb := mul_le_mul_of_nonneg_right hbadmass hr.le
  nlinarith [mul_pos hτ hr]

theorem exists_measure_model_transfer_off_exception
    {H V I : Type*} [MeasurableSpace H] [AddCommGroup V] [Module ℂ V] [Fintype I]
    (μ : Measure H) [IsProbabilityMeasure μ]
    (productive bad : Set H) (hprod : MeasurableSet productive) (hbad : MeasurableSet bad)
    (A B : H → V →ₗ[ℂ] ℂ) (v e : V) (J : I → V) (c : I → ℂ)
    (hmodel : v = (∑ i, c i • J i) + e)
    (err : H → ℝ) (Q : H → Prop) (hQ : ∀ᵐ h ∂μ, Q h)
    {τ ρ : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ)
    (herr : ∀ᵐ h ∂μ, 0 ≤ err h) (hi : Integrable err μ)
    (hmass : τ ≤ μ.real productive) (hbadmass : μ.real bad ≤ τ / 4)
    (hmean : (∫ h, err h ∂μ) ≤ τ * ρ / 8)
    (herror : ∀ h ∈ productive, h ∉ bad → Q h →
      (∑ i, ‖c i‖ * ‖A h (J i) - B h (J i)‖) + ‖A h e‖ + ‖B h e‖ ≤ err h)
    (hscore : ∀ h ∈ productive, h ∉ bad → Q h → ρ ≤ (B h v).re) :
    ∃ h ∈ productive, h ∉ bad ∧ Q h ∧ ρ / 2 ≤ (A h v).re := by
  obtain ⟨h, hp, hb, hq, he⟩ := exists_measure_productive_path_off_exception
    μ productive bad hprod hbad err Q hQ hτ (show 0 < ρ / 2 by positivity)
    herr hi hmass hbadmass (by convert hmean using 1; ring)
  refine ⟨h, hp, hb, hq, ?_⟩
  have hd := (finite_model_test_difference_weighted (A h) (B h) v e J c hmodel).trans
    ((herror h hp hb hq).trans he)
  have hre := (neg_le_abs ((A h v - B h v).re)).trans ((Complex.abs_re_le_norm _).trans hd)
  simp only [Complex.sub_re] at hre
  linarith [hscore h hp hb hq]

end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators

theorem exists_measure_averaged_buffered_score
    {H Ω U I : Type*} [MeasurableSpace H] [Fintype Ω] [Fintype U] [Fintype I] {m : ℕ}
    (law : Measure H) [IsProbabilityMeasure law]
    (productive : Set H) (hprod : MeasurableSet productive)
    (Qgood : H → Prop) (hQgood : ∀ᵐ h ∂law, Qgood h)
    (χ : PatchKernel m) (x : Ω → Fin m → ℝ)
    (T : Ω → (Fin m → ℤ) → ℝ) (G : H → Ω → (Fin m → ℤ) → ℝ)
    (f : Ω → ℝ) (lam : ℝ) (ψ : H → U → Ω)
    (e : Ω → ℂ) (J : I → Ω → ℂ) (c : I → ℂ)
    (hmodel : (fun u => (bufferedScalarScore χ x T f lam u : ℂ)) =
      (∑ i, c i • J i) + e) {τ ρ : ℝ}
    (hτ : 0 < τ) (hρ : 0 < ρ) (hmass : τ ≤ law.real productive)
    (hi : Integrable (fun h =>
      (∑ i, ‖c i‖ * ‖(𝔼 u, (G h u (nearestIntegerLift (x u)) : ℂ) * J i u) -
        (𝔼 a, J i (ψ h a))‖) +
      ‖𝔼 u, (G h u (nearestIntegerLift (x u)) : ℂ) * e u‖ +
      ‖𝔼 a, e (ψ h a)‖) law)
    (hmean : (∫ h,
      (∑ i, ‖c i‖ * ‖(𝔼 u, (G h u (nearestIntegerLift (x u)) : ℂ) * J i u) -
        (𝔼 a, J i (ψ h a))‖) +
      ‖𝔼 u, (G h u (nearestIntegerLift (x u)) : ℂ) * e u‖ +
      ‖𝔼 a, e (ψ h a)‖ ∂law) ≤ τ * ρ / 4)
    (hscore : ∀ h ∈ productive, Qgood h → ρ ≤ 𝔼 a, bufferedScalarScore χ x T f lam (ψ h a)) :
    ∃ h ∈ productive, Qgood h ∧ ρ / 2 ≤ 𝔼 u, (f u - lam) * ∑' b,
      χ.value (fun i => x u i - (b i : ℝ)) * G h u b * T u b := by
  let A := fun h => finiteWeightedTest id (fun u => (G h u (nearestIntegerLift (x u)) : ℂ))
  let B := fun h => finiteWeightedTest (ψ h) (fun _ => (1 : ℂ))
  have hmean' : (∫ h, (∑ i, ‖c i‖ * ‖A h (J i) - B h (J i)‖) +
      ‖A h e‖ + ‖B h e‖ ∂law) ≤ τ * ρ / 4 := by
    simpa only [A, B, finiteWeightedTest, LinearMap.coe_mk, AddHom.coe_mk, id_eq, one_mul] using hmean
  have hscore' : ∀ h ∈ productive, Qgood h → ρ ≤ (B h (fun u => (bufferedScalarScore χ x T f lam u : ℂ))).re := by
    intro h hh hq
    simpa only [B, ← Complex.ofReal_one, finiteWeightedTest_real, one_mul] using hscore h hh hq
  have hi' : Integrable (fun h => (∑ i, ‖c i‖ * ‖A h (J i) - B h (J i)‖) +
      ‖A h e‖ + ‖B h e‖) law := by
    simpa only [A, B, finiteWeightedTest, LinearMap.coe_mk, AddHom.coe_mk, id_eq, one_mul] using hi
  obtain ⟨h, hh, hq, hs⟩ := exists_measure_productive_averaged_model_transfer law productive hprod A B
    _ e J c hmodel Qgood hQgood hτ hρ hmass hi' hmean' hscore'
  refine ⟨h, hh, hq, ?_⟩
  simpa only [A, finiteWeightedTest_real, id_eq, bufferedScalarScore_weighted] using hs

open MvPolynomial
open scoped NNReal

theorem exists_measure_averaged_modeled_discounted_patch
    {H σ Ω U I : Type*} [MeasurableSpace H] [Fintype Ω] [Fintype U] [Fintype I]
    {s d E m : ℕ} (law : Measure H) [IsProbabilityMeasure law]
    (productive : Set H) (hprod : MeasurableSet productive)
    (Qgood : H → Prop) (hQgood : ∀ᵐ h ∂law, Qgood h)
    (w : Fin d → ℕ) (hw : ∀ j, 1 ≤ w j) (hws : ∀ j, w j ≤ s) (hmono : Monotone w)
    (P : Fin d → MvPolynomial σ ℝ) (hP : ∀ j, P j ∈ weightedSupportLE (fun _ : σ => 1) (w j))
    (p : Fin m → ℕ) (B : WeightedParameterPatch (σ ⊕ Fin m) (Sum.elim (fun _ => 1) p) s E)
    (χ : PatchKernel m) (F : H → (Fin m → ℤ) → (Fin m → ℝ) → ℝ)
    (L C : ℝ≥0) (hC : 1 ≤ C)
    (hF : ∀ h ∈ productive, Qgood h → ∀ β, LipschitzWith L (F h β))
    (hFbound : ∀ h ∈ productive, Qgood h → ∀ β y, F h β y ∈ Set.Icc (0 : ℝ) C)
    (M : Fin m → Fin d → ℤ) (K : ℝ≥0)
    (hM : ∀ i, (∑ j, |(M i j : ℝ)|) ≤ K) (hweight : ∀ i j, M i j ≠ 0 → w j ≤ p i)
    (hinvariant : ∀ h ∈ productive, Qgood h → ∀ c k, F h (recoveredIntegerLift M c k) = F h c)
    (q : ℕ) (hq : 8 ≤ q) (hmesh : 16 * (K : ℝ) ≤ q)
    (t : Ω → σ → ℝ) (f : Ω → ℝ) (G : H → Ω → (Fin m → ℤ) → ℝ) {lam δ ε : ℝ}
    (hf : ∀ u, 0 ≤ f u) (hlam : 0 ≤ lam) (hδ : 0 ≤ δ)
    (hdiscount : (1 + δ) * (1 - ε) ≤ 1 - δ)
    (hlower : ∀ h ∈ productive, Qgood h → ∀ u β, (1 - δ) *
      F h β (fun i => realIntegerMatrix M (fun j => aeval (t u) (P j)) i - (β i : ℝ)) ≤ G h u β)
    (hupper : ∀ h ∈ productive, Qgood h → ∀ u β, G h u β ≤ (1 + δ) *
      F h β (fun i => realIntegerMatrix M (fun j => aeval (t u) (P j)) i - (β i : ℝ)))
    (ψ : H → U → Ω) (e : Ω → ℂ) (J : I → Ω → ℂ) (c : I → ℂ)
    (hmodel : (fun u => (bufferedScalarScore χ
      (fun u => realIntegerMatrix M (fun j => aeval (t u) (P j)))
      (fun u b => B.value (Sum.elim (t u) (fun i => (b i : ℝ)))) f lam u : ℂ)) =
        (∑ i, c i • J i) + e)
    {τ ρ : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ) (hmass : τ ≤ law.real productive)
    (hi : Integrable (fun h =>
      (∑ i, ‖c i‖ * ‖(𝔼 u, (G h u (nearestIntegerLift
        (realIntegerMatrix M (fun j => aeval (t u) (P j)))) : ℂ) * J i u) -
        (𝔼 a, J i (ψ h a))‖) +
      ‖𝔼 u, (G h u (nearestIntegerLift
        (realIntegerMatrix M (fun j => aeval (t u) (P j)))) : ℂ) * e u‖ +
      ‖𝔼 a, e (ψ h a)‖) law)
    (hmean : (∫ h,
      (∑ i, ‖c i‖ * ‖(𝔼 u, (G h u (nearestIntegerLift
        (realIntegerMatrix M (fun j => aeval (t u) (P j)))) : ℂ) * J i u) -
        (𝔼 a, J i (ψ h a))‖) +
      ‖𝔼 u, (G h u (nearestIntegerLift
        (realIntegerMatrix M (fun j => aeval (t u) (P j)))) : ℂ) * e u‖ +
      ‖𝔼 a, e (ψ h a)‖ ∂law) ≤ τ * ρ / 4)
    (hscore : ∀ h ∈ productive, Qgood h → ρ ≤ 𝔼 a, bufferedScalarScore χ
      (fun u => realIntegerMatrix M (fun j => aeval (t u) (P j)))
      (fun u b => B.value (Sum.elim (t u) (fun i => (b i : ℝ)))) f lam (ψ h a)) :
    ∃ Q : PolynomialPatch σ s (d + E),
      Q.kernel.lip ≤ (q : ℝ≥0) * (2 * (q : ℝ≥0) ^ d + 1) +
        (χ.lip + L / C) * K + B.kernel.lip ∧
      (ρ / 2) / ((1 + δ) * (C : ℝ) * (q : ℝ) ^ d) ≤
        𝔼 u, (f u - (1 - ε) * lam) * Q.value (t u) := by
  obtain ⟨h, hh, hqgood, hs⟩ := exists_measure_averaged_buffered_score law productive hprod Qgood hQgood χ
    (fun u => realIntegerMatrix M (fun j => aeval (t u) (P j)))
    (fun u b => B.value (Sum.elim (t u) (fun i => (b i : ℝ)))) G
    f lam ψ e J c hmodel hτ hρ hmass hi hmean hscore
  exact exists_discounted_recovered_patch w hw hws hmono P hP p B χ (F h) L C hC
    (hF h hh hqgood) (hFbound h hh hqgood) M K hM hweight (hinvariant h hh hqgood) q hq hmesh
    t f (G h) hf hlam hδ hdiscount (hlower h hh hqgood) (hupper h hh hqgood) hs

end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators

theorem exists_measure_model_transfer_of_good_atom_bounds
    {H V I : Type*} [MeasurableSpace H] [AddCommGroup V] [Module ℂ V] [Fintype I]
    (μ : Measure H) [IsProbabilityMeasure μ]
    (productive bad : Set H) (hprod : MeasurableSet productive) (hbad : MeasurableSet bad)
    (A B : H → V →ₗ[ℂ] ℂ) (v e : V) (J : I → V) (c : I → ℂ)
    (hmodel : v = (∑ i, c i • J i) + e)
    (Q : H → Prop) (hQ : ∀ᵐ h ∂μ, Q h)
    {τ ρ M η α β : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ)
    (hη : 0 ≤ η) (hβ : 0 ≤ β) (hc : (∑ i, ‖c i‖) ≤ M)
    (hmass : τ ≤ μ.real productive) (hbadmass : μ.real bad ≤ τ / 4)
    (hatomMeas : ∀ i, AEStronglyMeasurable (fun h => A h (J i) - B h (J i)) μ)
    (hatom : ∀ i, ∀ᵐ h ∂μ, h ∉ bad → ‖A h (J i) - B h (J i)‖ ≤ η)
    (ha : Integrable (fun h => A h e) μ)
    (hlocal : (∫ h, ‖A h e‖ ∂μ) ≤ α)
    (hb : AEStronglyMeasurable (fun h => B h e) μ)
    (hforecast : ∀ᵐ h ∂μ, h ∉ bad → ‖B h e‖ ≤ β)
    (hbudget : M * η + α + β ≤ τ * ρ / 8)
    (hscore : ∀ h ∈ productive, h ∉ bad → Q h → ρ ≤ (B h v).re) :
    ∃ h ∈ productive, h ∉ bad ∧ Q h ∧ ρ / 2 ≤ (A h v).re := by
  classical
  let f : I → H → ℂ := fun i => badᶜ.indicator (fun h => A h (J i) - B h (J i))
  let b : H → ℂ := badᶜ.indicator (fun h => B h e)
  have hf (i : I) : Integrable (f i) μ ∧ (∫ h, ‖f i h‖ ∂μ) ≤ η :=
    integral_norm_off_exception_le μ _ bad hbad hη (hatomMeas i) (hatom i)
  have hb' : Integrable b μ ∧ (∫ h, ‖b h‖ ∂μ) ≤ β :=
    integral_norm_off_exception_le μ _ bad hbad hβ hb hforecast
  obtain ⟨hi, hmean⟩ := integral_weighted_model_error_le μ f (fun h => A h e) b c
    (fun i => (hf i).1) ha hb'.1 hη hc (fun i => (hf i).2) hlocal hb'.2
  apply exists_measure_model_transfer_off_exception μ productive bad hprod hbad A B v e J c
    hmodel (fun h => (∑ i, ‖c i‖ * ‖f i h‖) + ‖A h e‖ + ‖b h‖) Q hQ
    hτ hρ (Filter.Eventually.of_forall (fun h => by positivity)) hi hmass hbadmass
    (hmean.trans hbudget) _ hscore
  intro h _ hg _
  have hc' : h ∈ badᶜ := hg
  simp only [f, b, Set.indicator_of_mem hc', le_refl]

theorem exists_measure_model_transfer_of_uniform_good_comparison
    {H V I : Type*} [MeasurableSpace H] [AddCommGroup V] [Module ℂ V] [Fintype I]
    (μ : Measure H) [IsProbabilityMeasure μ]
    (productive bad : Set H) (hprod : MeasurableSet productive) (hbad : MeasurableSet bad)
    (A B : H → V →ₗ[ℂ] ℂ) (v e : V) (J : I → V) (c : I → ℂ)
    (hmodel : v = (∑ i, c i • J i) + e)
    (Q : H → Prop) (hQ : ∀ᵐ h ∂μ, Q h)
    {τ ρ M η : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ)
    (hη : 0 ≤ η) (hc : (∑ i, ‖c i‖) ≤ M)
    (hmass : τ ≤ μ.real productive) (hbadmass : μ.real bad ≤ τ / 4)
    (hatom : ∀ h ∈ productive, h ∉ bad → Q h →
      ∀ i, ‖A h (J i) - B h (J i)‖ ≤ η)
    (hb : Integrable (fun h => B h e) μ)
    (hlocal : (∫ h, ‖B h e‖ ∂μ) ≤ τ * ρ / 32)
    (hforecast : ∀ h ∈ productive, h ∉ bad → Q h → ‖A h e‖ ≤ ρ / 8)
    (hbudget : M * η ≤ ρ / 8)
    (hscore : ∀ h ∈ productive, h ∉ bad → Q h → ρ ≤ (B h v).re) :
    ∃ h ∈ productive, h ∉ bad ∧ Q h ∧ ρ / 2 ≤ (A h v).re := by
  obtain ⟨h, hp, hb, hq, he⟩ := exists_measure_productive_path_off_exception
    μ productive bad hprod hbad (fun h => ‖B h e‖) Q hQ hτ
    (show 0 < ρ / 8 by positivity)
    (Filter.Eventually.of_forall (fun h => norm_nonneg _)) hb.norm hmass hbadmass
    (by convert hlocal using 1; ring)
  refine ⟨h, hp, hb, hq, ?_⟩
  have hatomSum : (∑ i, ‖c i‖ * ‖A h (J i) - B h (J i)‖) ≤ ρ / 8 := by
    calc
      _ ≤ ∑ i, ‖c i‖ * η := Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (hatom h hp hb hq i) (norm_nonneg _))
      _ = (∑ i, ‖c i‖) * η := (Finset.sum_mul _ _ _).symm
      _ ≤ M * η := mul_le_mul_of_nonneg_right hc hη
      _ ≤ ρ / 8 := hbudget
  have hd := finite_model_test_difference_weighted (A h) (B h) v e J c hmodel
  have hre := (neg_le_abs ((A h v - B h v).re)).trans (Complex.abs_re_le_norm _)
  simp only [Complex.sub_re] at hre
  linarith [hforecast h hp hb hq, hscore h hp hb hq]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.RestrictedWeightedLawModeledTransfer
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def finiteProbabilityTest {Ω U : Type*} [Fintype U]
    (law : FiniteProbabilityWeights U) (ψ : U → Ω) : (Ω → ℂ) →ₗ[ℂ] ℂ where
  toFun v := law.complexMean (fun u => v (ψ u))
  map_add' v z := by
    simp only [FiniteProbabilityWeights.complexMean, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
  map_smul' c v := by
    change (∑ u, (law.weight u : ℂ) * (c * v (ψ u))) =
      c * ∑ u, (law.weight u : ℂ) * v (ψ u)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    ring

theorem finiteProbabilityTest_real {Ω U : Type*} [Fintype U]
    (law : FiniteProbabilityWeights U) (ψ : U → Ω) (v : Ω → ℝ) :
    (finiteProbabilityTest law ψ (fun x => (v x : ℂ))).re =
      law.mean (fun u => v (ψ u)) := by
  change (law.complexMean (fun u => (v (ψ u) : ℂ))).re = _
  rw [law.complexMean_ofReal, Complex.ofReal_re]

theorem exists_weightedLaw_averaged_buffered_score
    {H Ω U I : Type*} [Fintype H] [Fintype Ω] [Fintype U] [Fintype I] {m : ℕ}
    (law : FiniteProbabilityWeights H) (productive : Finset H)
    (χ : PatchKernel m) (x : Ω → Fin m → ℝ)
    (T : Ω → (Fin m → ℤ) → ℝ) (G : H → Ω → (Fin m → ℤ) → ℝ)
    (f : Ω → ℝ) (lam : ℝ) (localLaw : H → FiniteProbabilityWeights U)
    (ψ : H → U → Ω) (e : Ω → ℂ) (J : I → Ω → ℂ) (c : I → ℂ)
    (hmodel : (fun u => (bufferedScalarScore χ x T f lam u : ℂ)) =
      (∑ i, c i • J i) + e) {τ ρ : ℝ}
    (hτ : 0 < τ) (hρ : 0 < ρ) (hmass : τ ≤ law.mass productive)
    (hmean : law.mean (fun h =>
      (∑ i, ‖c i‖ * ‖(𝔼 u, (G h u (nearestIntegerLift (x u)) : ℂ) * J i u) -
        (localLaw h).complexMean (fun a => J i (ψ h a))‖) +
      ‖𝔼 u, (G h u (nearestIntegerLift (x u)) : ℂ) * e u‖ +
      ‖(localLaw h).complexMean (fun a => e (ψ h a))‖) ≤ τ * ρ / 8)
    (hscore : ∀ h ∈ productive, ρ ≤ (localLaw h).mean
      (fun a => bufferedScalarScore χ x T f lam (ψ h a))) :
    ∃ h ∈ productive, ρ / 2 ≤ 𝔼 u, (f u - lam) * ∑' b,
      χ.value (fun i => x u i - (b i : ℝ)) * G h u b * T u b := by
  let A := fun h => finiteWeightedTest id
    (fun u => (G h u (nearestIntegerLift (x u)) : ℂ))
  let B := fun h => finiteProbabilityTest (localLaw h) (ψ h)
  have hmean' : law.mean (fun h =>
      (∑ i, ‖c i‖ * ‖A h (J i) - B h (J i)‖) + ‖A h e‖ + ‖B h e‖) ≤
      τ * ρ / 8 := hmean
  have hscore' : ∀ h ∈ productive,
      ρ ≤ (B h (fun u => (bufferedScalarScore χ x T f lam u : ℂ))).re := by
    intro h hh
    exact (hscore h hh).trans_eq (finiteProbabilityTest_real (localLaw h) (ψ h) _).symm
  obtain ⟨h, hh, hs⟩ := exists_productive_averaged_model_transfer law productive A B
    _ e J c hmodel hτ hρ hmass hmean' hscore'
  refine ⟨h, hh, ?_⟩
  simpa only [A, finiteWeightedTest_real, id_eq, bufferedScalarScore_weighted] using hs

open MvPolynomial
open scoped NNReal

theorem exists_weightedLaw_averaged_modeled_discounted_patch
    {H σ Ω U I : Type*} [Fintype H] [Fintype Ω] [Fintype U] [Fintype I]
    {s d E m : ℕ} (law : FiniteProbabilityWeights H) (productive : Finset H)
    (w : Fin d → ℕ) (hw : ∀ j, 1 ≤ w j) (hws : ∀ j, w j ≤ s) (hmono : Monotone w)
    (P : Fin d → MvPolynomial σ ℝ) (hP : ∀ j, P j ∈ weightedSupportLE (fun _ : σ => 1) (w j))
    (p : Fin m → ℕ) (B : WeightedParameterPatch (σ ⊕ Fin m) (Sum.elim (fun _ => 1) p) s E)
    (χ : PatchKernel m) (F : H → (Fin m → ℤ) → (Fin m → ℝ) → ℝ)
    (L C : ℝ≥0) (hC : 1 ≤ C)
    (hF : ∀ h ∈ productive, ∀ β, LipschitzWith L (F h β))
    (hFbound : ∀ h ∈ productive, ∀ β y, F h β y ∈ Set.Icc (0 : ℝ) C)
    (M : Fin m → Fin d → ℤ) (K : ℝ≥0)
    (hM : ∀ i, (∑ j, |(M i j : ℝ)|) ≤ K) (hweight : ∀ i j, M i j ≠ 0 → w j ≤ p i)
    (hinvariant : ∀ h ∈ productive, ∀ c k, F h (recoveredIntegerLift M c k) = F h c)
    (q : ℕ) (hq : 8 ≤ q) (hmesh : 16 * (K : ℝ) ≤ q)
    (t : Ω → σ → ℝ) (f : Ω → ℝ) (G : H → Ω → (Fin m → ℤ) → ℝ) {lam δ ε : ℝ}
    (hf : ∀ u, 0 ≤ f u) (hlam : 0 ≤ lam) (hδ : 0 ≤ δ)
    (hdiscount : (1 + δ) * (1 - ε) ≤ 1 - δ)
    (hlower : ∀ h ∈ productive, ∀ u β, (1 - δ) *
      F h β (fun i => realIntegerMatrix M (fun j => aeval (t u) (P j)) i - (β i : ℝ)) ≤ G h u β)
    (hupper : ∀ h ∈ productive, ∀ u β, G h u β ≤ (1 + δ) *
      F h β (fun i => realIntegerMatrix M (fun j => aeval (t u) (P j)) i - (β i : ℝ)))
    (localLaw : H → FiniteProbabilityWeights U) (ψ : H → U → Ω) (e : Ω → ℂ) (J : I → Ω → ℂ) (c : I → ℂ)
    (hmodel : (fun u => (bufferedScalarScore χ
      (fun u => realIntegerMatrix M (fun j => aeval (t u) (P j)))
      (fun u b => B.value (Sum.elim (t u) (fun i => (b i : ℝ)))) f lam u : ℂ)) =
        (∑ i, c i • J i) + e)
    {τ ρ : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ) (hmass : τ ≤ law.mass productive)
    (hmean : law.mean (fun h =>
      (∑ i, ‖c i‖ * ‖(𝔼 u, (G h u (nearestIntegerLift
        (realIntegerMatrix M (fun j => aeval (t u) (P j)))) : ℂ) * J i u) -
        (localLaw h).complexMean (fun a => J i (ψ h a))‖) +
      ‖𝔼 u, (G h u (nearestIntegerLift
        (realIntegerMatrix M (fun j => aeval (t u) (P j)))) : ℂ) * e u‖ +
      ‖(localLaw h).complexMean (fun a => e (ψ h a))‖) ≤ τ * ρ / 8)
    (hscore : ∀ h ∈ productive, ρ ≤ (localLaw h).mean (fun a => bufferedScalarScore χ
      (fun u => realIntegerMatrix M (fun j => aeval (t u) (P j)))
      (fun u b => B.value (Sum.elim (t u) (fun i => (b i : ℝ)))) f lam (ψ h a))) :
    ∃ Q : PolynomialPatch σ s (d + E),
      Q.kernel.lip ≤ (q : ℝ≥0) * (2 * (q : ℝ≥0) ^ d + 1) +
        (χ.lip + L / C) * K + B.kernel.lip ∧
      (ρ / 2) / ((1 + δ) * (C : ℝ) * (q : ℝ) ^ d) ≤
        𝔼 u, (f u - (1 - ε) * lam) * Q.value (t u) := by
  obtain ⟨h, hh, hs⟩ := exists_weightedLaw_averaged_buffered_score law productive χ
    (fun u => realIntegerMatrix M (fun j => aeval (t u) (P j)))
    (fun u b => B.value (Sum.elim (t u) (fun i => (b i : ℝ)))) G
    f lam localLaw ψ e J c hmodel hτ hρ hmass hmean hscore
  exact exists_discounted_recovered_patch w hw hws hmono P hP p B χ (F h) L C hC
    (hF h hh) (hFbound h hh) M K hM hweight (hinvariant h hh) q hq hmesh
    t f (G h) hf hlam hδ hdiscount (hlower h hh) (hupper h hh) hs

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

theorem exists_restricted_weightedLaw_buffered_score
    {H Ω U I : Type*} [Fintype H] [Fintype Ω] [Fintype U] [Fintype I] {m : ℕ}
    (law : FiniteProbabilityWeights H) (productive : Finset H)
    (χ : PatchKernel m) (x : Ω → Fin m → ℝ)
    (T : Ω → (Fin m → ℤ) → ℝ) (G : H → Ω → (Fin m → ℤ) → ℝ)
    (f : Ω → ℝ) (lam : ℝ) (localLaw : H → FiniteProbabilityWeights U)
    (ψ : H → U → Ω) (e : Ω → ℂ) (J : I → Ω → ℂ) (c : I → ℂ)
    (hmodel : (fun u => (bufferedScalarScore χ x T f lam u : ℂ)) =
      (∑ i, c i • J i) + e) {τ ρ : ℝ}
    (hτ : 0 < τ) (hρ : 0 < ρ) (hmass : τ ≤ law.mass productive)
    (hmean : law.mean (fun h => if h ∈ productive then
      (∑ i, ‖c i‖ * ‖(𝔼 u, (G h u (nearestIntegerLift (x u)) : ℂ) * J i u) -
        (localLaw h).complexMean (fun a => J i (ψ h a))‖) +
      ‖𝔼 u, (G h u (nearestIntegerLift (x u)) : ℂ) * e u‖ +
      ‖(localLaw h).complexMean (fun a => e (ψ h a))‖ else 0) ≤ τ * ρ / 8)
    (hscore : ∀ h ∈ productive, ρ ≤ (localLaw h).mean
      (fun a => bufferedScalarScore χ x T f lam (ψ h a))) :
    ∃ h ∈ productive, ρ / 2 ≤ 𝔼 u, (f u - lam) * ∑' b,
      χ.value (fun i => x u i - (b i : ℝ)) * G h u b * T u b := by
  classical
  let A := fun h => if h ∈ productive then finiteWeightedTest id
    (fun u => (G h u (nearestIntegerLift (x u)) : ℂ)) else 0
  let B := fun h => if h ∈ productive then finiteProbabilityTest (localLaw h) (ψ h) else 0
  have hmean' : law.mean (fun h =>
      (∑ i, ‖c i‖ * ‖A h (J i) - B h (J i)‖) + ‖A h e‖ + ‖B h e‖) ≤
      τ * ρ / 8 := by
    convert hmean using 1
    apply congrArg law.mean
    funext h
    by_cases hh : h ∈ productive
    · simp only [A, B, ite_eq_left hh]
      rfl
    · simp [A, B, hh]
  have hscore' : ∀ h ∈ productive,
      ρ ≤ (B h (fun u => (bufferedScalarScore χ x T f lam u : ℂ))).re := by
    intro h hh
    simpa only [B, ite_eq_left hh] using
      (hscore h hh).trans_eq (finiteProbabilityTest_real (localLaw h) (ψ h) _).symm
  obtain ⟨h, hh, hs⟩ := exists_productive_averaged_model_transfer law productive A B
    _ e J c hmodel hτ hρ hmass hmean' hscore'
  refine ⟨h, hh, ?_⟩
  simpa only [A, ite_eq_left hh, finiteWeightedTest_real, id_eq, bufferedScalarScore_weighted] using hs

open MvPolynomial
open scoped NNReal

theorem exists_restricted_weightedLaw_modeled_discounted_patch
    {H σ Ω U I : Type*} [Fintype H] [Fintype Ω] [Fintype U] [Fintype I]
    {s d E m : ℕ} (law : FiniteProbabilityWeights H) (productive : Finset H)
    (w : Fin d → ℕ) (hw : ∀ j, 1 ≤ w j) (hws : ∀ j, w j ≤ s) (hmono : Monotone w)
    (P : Fin d → MvPolynomial σ ℝ) (hP : ∀ j, P j ∈ weightedSupportLE (fun _ : σ => 1) (w j))
    (p : Fin m → ℕ) (B : WeightedParameterPatch (σ ⊕ Fin m) (Sum.elim (fun _ => 1) p) s E)
    (χ : PatchKernel m) (F : H → (Fin m → ℤ) → (Fin m → ℝ) → ℝ)
    (L C : ℝ≥0) (hC : 1 ≤ C)
    (hF : ∀ h ∈ productive, ∀ β, LipschitzWith L (F h β))
    (hFbound : ∀ h ∈ productive, ∀ β y, F h β y ∈ Set.Icc (0 : ℝ) C)
    (M : Fin m → Fin d → ℤ) (K : ℝ≥0)
    (hM : ∀ i, (∑ j, |(M i j : ℝ)|) ≤ K) (hweight : ∀ i j, M i j ≠ 0 → w j ≤ p i)
    (hinvariant : ∀ h ∈ productive, ∀ c k, F h (recoveredIntegerLift M c k) = F h c)
    (q : ℕ) (hq : 8 ≤ q) (hmesh : 16 * (K : ℝ) ≤ q)
    (t : Ω → σ → ℝ) (f : Ω → ℝ) (G : H → Ω → (Fin m → ℤ) → ℝ) {lam δ ε : ℝ}
    (hf : ∀ u, 0 ≤ f u) (hlam : 0 ≤ lam) (hδ : 0 ≤ δ)
    (hdiscount : (1 + δ) * (1 - ε) ≤ 1 - δ)
    (hlower : ∀ h ∈ productive, ∀ u β, (1 - δ) *
      F h β (fun i => realIntegerMatrix M (fun j => aeval (t u) (P j)) i - (β i : ℝ)) ≤ G h u β)
    (hupper : ∀ h ∈ productive, ∀ u β, G h u β ≤ (1 + δ) *
      F h β (fun i => realIntegerMatrix M (fun j => aeval (t u) (P j)) i - (β i : ℝ)))
    (localLaw : H → FiniteProbabilityWeights U) (ψ : H → U → Ω) (e : Ω → ℂ) (J : I → Ω → ℂ) (c : I → ℂ)
    (hmodel : (fun u => (bufferedScalarScore χ
      (fun u => realIntegerMatrix M (fun j => aeval (t u) (P j)))
      (fun u b => B.value (Sum.elim (t u) (fun i => (b i : ℝ)))) f lam u : ℂ)) =
        (∑ i, c i • J i) + e)
    {τ ρ : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ) (hmass : τ ≤ law.mass productive)
    (hmean : law.mean (fun h => if h ∈ productive then
      (∑ i, ‖c i‖ * ‖(𝔼 u, (G h u (nearestIntegerLift
        (realIntegerMatrix M (fun j => aeval (t u) (P j)))) : ℂ) * J i u) -
        (localLaw h).complexMean (fun a => J i (ψ h a))‖) +
      ‖𝔼 u, (G h u (nearestIntegerLift
        (realIntegerMatrix M (fun j => aeval (t u) (P j)))) : ℂ) * e u‖ +
      ‖(localLaw h).complexMean (fun a => e (ψ h a))‖ else 0) ≤ τ * ρ / 8)
    (hscore : ∀ h ∈ productive, ρ ≤ (localLaw h).mean (fun a => bufferedScalarScore χ
      (fun u => realIntegerMatrix M (fun j => aeval (t u) (P j)))
      (fun u b => B.value (Sum.elim (t u) (fun i => (b i : ℝ)))) f lam (ψ h a))) :
    ∃ Q : PolynomialPatch σ s (d + E),
      Q.kernel.lip ≤ (q : ℝ≥0) * (2 * (q : ℝ≥0) ^ d + 1) +
        (χ.lip + L / C) * K + B.kernel.lip ∧
      (ρ / 2) / ((1 + δ) * (C : ℝ) * (q : ℝ) ^ d) ≤
        𝔼 u, (f u - (1 - ε) * lam) * Q.value (t u) := by
  obtain ⟨h, hh, hs⟩ := exists_restricted_weightedLaw_buffered_score law productive χ
    (fun u => realIntegerMatrix M (fun j => aeval (t u) (P j)))
    (fun u b => B.value (Sum.elim (t u) (fun i => (b i : ℝ)))) G
    f lam localLaw ψ e J c hmodel hτ hρ hmass hmean hscore
  exact exists_discounted_recovered_patch w hw hws hmono P hP p B χ (F h) L C hC
    (hF h hh) (hFbound h hh) M K hM hweight (hinvariant h hh) q hq hmesh
    t f (G h) hf hlam hδ hdiscount (hlower h hh) (hupper h hh) hs

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ModelTransferPrecision
noncomputable section
namespace OAI

section

namespace Erdos3

private theorem two_pow_le_exp_nat (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h n
  simpa only [← Real.exp_nat_mul, mul_one] using hp

theorem model_transfer_residual_precision {ρ τ R T u : ℝ}
    (hT : 0 ≤ T) (hρ : Real.exp (-R) ≤ ρ) (hτ : Real.exp (-T) ≤ τ)
    (hu : R + T + 6 ≤ u) :
    Real.exp (-u) ≤ τ * ρ / 32 ∧ Real.exp (-u) ≤ ρ / 8 := by
  have h32 : (32 : ℝ) ≤ Real.exp 6 := by
    have h := two_pow_le_exp_nat 6
    norm_num at h
    linarith
  have hprod : Real.exp (-T - R) ≤ τ * ρ := by
    rw [show -T - R = -T + (-R) by ring, Real.exp_add]
    exact mul_le_mul hτ hρ (Real.exp_nonneg _) ((Real.exp_pos _).le.trans hτ)
  have ha : Real.exp (-u) * 32 ≤ τ * ρ := by
    calc
      _ ≤ Real.exp (-u) * Real.exp 6 := mul_le_mul_of_nonneg_left h32 (Real.exp_nonneg _)
      _ = Real.exp (-u + 6) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-T - R) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ τ * ρ := hprod
  have hb : Real.exp (-u) * 8 ≤ ρ := by
    calc
      _ ≤ Real.exp (-u) * Real.exp 6 := mul_le_mul_of_nonneg_left (by linarith : (8 : ℝ) ≤ Real.exp 6) (Real.exp_nonneg _)
      _ = Real.exp (-u + 6) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-R) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ ρ := hρ
  exact ⟨(le_div_iff₀ (by norm_num)).mpr ha, (le_div_iff₀ (by norm_num)).mpr hb⟩

theorem model_transfer_atom_precision {ρ M R Q E : ℝ}
    (hρ : Real.exp (-R) ≤ ρ) (hM : M ≤ Real.exp Q) (hE : Q + R + 8 ≤ E) :
    M * (2 * Real.exp (-E)) ≤ ρ / 8 := by
  have h16 : (16 : ℝ) ≤ Real.exp 8 := by
    have h := two_pow_le_exp_nat 8
    norm_num at h
    linarith
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr
  calc
    _ ≤ Real.exp Q * (2 * Real.exp (-E)) * 8 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM (by positivity)) (by norm_num)
    _ = Real.exp (Q - E) * 16 := by rw [Real.exp_sub, Real.exp_neg]; ring
    _ ≤ Real.exp (Q - E) * Real.exp 8 := mul_le_mul_of_nonneg_left h16 (Real.exp_nonneg _)
    _ = Real.exp (Q - E + 8) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-R) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ ρ := hρ

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.RestrictedModelErrorBudget
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

theorem restricted_model_error_mean_le
    {H Ω I : Type*} [Fintype H] [Fintype I]
    (law : FiniteProbabilityWeights H) (productive : Finset H)
    (A B : H → (Ω → ℂ) →ₗ[ℂ] ℂ) (J : I → Ω → ℂ) (c : I → ℂ) (e : Ω → ℂ)
    {M η ε : ℝ} (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hc : (∑ i, ‖c i‖) ≤ M)
    (hatom : ∀ h ∈ productive, ∀ i, ‖A h (J i) - B h (J i)‖ ≤ η)
    (hambient : ∀ h ∈ productive, ‖A h e‖ ≤ ε)
    (hlocal : law.mean (fun h => if h ∈ productive then ‖B h e‖ else 0) ≤ ε) :
    law.mean (fun h => if h ∈ productive then
      (∑ i, ‖c i‖ * ‖A h (J i) - B h (J i)‖) + ‖A h e‖ + ‖B h e‖ else 0) ≤
        M * η + 2 * ε := by
  have hM : 0 ≤ M := (Finset.sum_nonneg (fun i _ => norm_nonneg (c i))).trans hc
  have hb := law.mean_mono (fun h => show
      (if h ∈ productive then
        (∑ i, ‖c i‖ * ‖A h (J i) - B h (J i)‖) + ‖A h e‖ + ‖B h e‖ else 0) ≤
      M * η + ε + (if h ∈ productive then ‖B h e‖ else 0) from by
    by_cases hh : h ∈ productive
    · simp only [ite_eq_left hh]
      have ha : (∑ i, ‖c i‖ * ‖A h (J i) - B h (J i)‖) ≤ M * η := by
        calc
          _ ≤ ∑ i, ‖c i‖ * η := Finset.sum_le_sum
            (fun i _ => mul_le_mul_of_nonneg_left (hatom h hh i) (norm_nonneg _))
          _ = (∑ i, ‖c i‖) * η := (Finset.sum_mul _ _ _).symm
          _ ≤ M * η := mul_le_mul_of_nonneg_right hc hη
      linarith [hambient h hh]
    · simp only [ite_eq_right hh, add_zero]
      exact add_nonneg (mul_nonneg hM hη) hε)
  rw [law.mean_add, law.mean_const] at hb
  linarith

theorem restricted_model_exponential_error_budget {ρ τ R T Q E u : ℝ}
    (hT : 0 ≤ T) (hρ : Real.exp (-R) ≤ ρ) (hτ : Real.exp (-T) ≤ τ)
    (hu : R + T + 6 ≤ u) (hE : Q + (T + R) + 8 ≤ E) :
    Real.exp Q * Real.exp (-E) + 2 * Real.exp (-u) ≤ τ * ρ / 8 := by
  have hprod : Real.exp (-(T + R)) ≤ τ * ρ := by
    rw [neg_add, Real.exp_add]
    exact mul_le_mul hτ hρ (Real.exp_nonneg _) ((Real.exp_nonneg _).trans hτ)
  have ha := model_transfer_atom_precision hprod (le_refl (Real.exp Q)) hE
  have he := (model_transfer_residual_precision hT hρ hτ hu).1
  nlinarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.FiniteLawForecastModelTransfer
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

theorem exists_finiteLaw_forecast_model_transfer
    {H Ω U I : Type*} [Fintype H] [Fintype Ω] [Fintype U] [Fintype I]
    (law : FiniteProbabilityWeights H) (productive : Finset H)
    (localLaw : H → FiniteProbabilityWeights U) (ψ : H → U → Ω)
    (forecast : H → Ω → ℝ) (v : Ω → ℝ)
    (models : I → Ω → ℂ) (coeff : I → ℂ) (err : Ω → ℂ)
    (hmodel : (fun u => (v u : ℂ)) = (∑ i, coeff i • models i) + err)
    {τ ρ R T Q E u : ℝ} (hT : 0 ≤ T)
    (hρ : Real.exp (-R) ≤ ρ) (hτ : Real.exp (-T) ≤ τ)
    (hu : R + T + 6 ≤ u) (hE : Q + (T + R) + 8 ≤ E)
    (hc : (∑ i, ‖coeff i‖) ≤ Real.exp Q)
    (hmass : τ ≤ law.mass productive)
    (hatom : ∀ h ∈ productive, ∀ i,
      ‖(𝔼 x, (forecast h x : ℂ) * models i x) -
        (localLaw h).complexMean (fun a => models i (ψ h a))‖ ≤ Real.exp (-E))
    (hambient : ∀ h ∈ productive,
      ‖𝔼 x, (forecast h x : ℂ) * err x‖ ≤ Real.exp (-u))
    (hlocal : law.mean (fun h => if h ∈ productive then
      ‖(localLaw h).complexMean (fun a => err (ψ h a))‖ else 0) ≤ Real.exp (-u))
    (hscore : ∀ h ∈ productive, ρ ≤ (localLaw h).mean (fun a => v (ψ h a))) :
    ∃ h ∈ productive, ρ / 2 ≤ 𝔼 x, forecast h x * v x := by
  let A₀ := fun h => finiteWeightedTest id (fun x => (forecast h x : ℂ))
  let B₀ := fun h => finiteProbabilityTest (localLaw h) (ψ h)
  have hb := restricted_model_error_mean_le law productive A₀ B₀ models coeff err
    (Real.exp_nonneg (-E)) (Real.exp_nonneg (-u)) hc hatom hambient hlocal
  have hbudget := restricted_model_exponential_error_budget hT hρ hτ hu hE
  let A := fun h => if h ∈ productive then A₀ h else 0
  let B := fun h => if h ∈ productive then B₀ h else 0
  have he : law.mean (fun h =>
      (∑ i, ‖coeff i‖ * ‖A h (models i) - B h (models i)‖) +
      ‖A h err‖ + ‖B h err‖) ≤ τ * ρ / 8 := by
    apply le_trans _ (hb.trans hbudget)
    apply law.mean_mono
    intro h
    by_cases hh : h ∈ productive
    · simp only [A, B, ite_eq_left hh, le_refl]
    · simp [A, B, hh]
  have hs : ∀ h ∈ productive, ρ ≤ (B h (fun x => (v x : ℂ))).re := by
    intro h hh
    simpa only [B, B₀, ite_eq_left hh, finiteProbabilityTest_real] using hscore h hh
  obtain ⟨h, hh, htransfer⟩ := exists_productive_averaged_model_transfer law productive
    A B (fun x => (v x : ℂ)) err models coeff hmodel
    ((Real.exp_pos _).trans_le hτ) ((Real.exp_pos _).trans_le hρ) hmass he hs
  exact ⟨h, hh, by simpa only [A, A₀, ite_eq_left hh, finiteWeightedTest_real, id_eq] using htransfer⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ScalarSymbolFamilyCoefficientGrid
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial

variable {σ ι J L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ k, F.layer k = Submodule.span ℚ (b '' {i | k ≤ ω i}))
  (w : σ → ℕ)

theorem scalarSymbolPolynomial_family_rational_coefficients [Fintype ι] [Fintype J]
    (θ : J → F.AssociatedGraded →ₗ[ℚ] ℚ) (m : ℕ)
    (g : F.RealPolynomialSymbolGroup w) (hg : F.SymbolRationalGrid b ω hF w m g)
    (j : J) :
    realPolynomialCoefficientGrid
      (matrixDenominator (fun j i => θ j (F.associatedGradedBasis b ω hF i)) * m)
      (F.scalarSymbolPolynomial b ω hF w (θ j) g) := by
  classical
  let ℓ : F.AssociatedGraded →ₗ[ℚ] (J → ℚ) := LinearMap.pi θ
  have h : ∀ α : σ →₀ ℕ, ∃ z : J → ℤ,
      (fun j => (z j : ℝ)) =
        ((matrixDenominator (fun j i => θ j (F.associatedGradedBasis b ω hF i)) * m : ℕ) : ℝ) •
          realifyCoordinateMap ℓ
            (coefficients (F.realGradedSymbolPolynomial b ω hF w g.coord) α) := by
    intro α
    exact realifyCoordinateMap_grid (F.associatedGradedBasis b ω hF) ℓ m _
      (F.realGradedSymbolPolynomial_rational_coordinates b ω hF w m g hg α)
  choose z hz using h
  refine ⟨fun α => z α j, funext fun α => ?_⟩
  change (z α j : ℝ) =
    ((matrixDenominator (fun j i => θ j (F.associatedGradedBasis b ω hF i)) * m : ℕ) : ℝ) *
      (F.scalarSymbolPolynomial b ω hF w (θ j) g).coeff α
  rw [F.coeff_scalarSymbolPolynomial]
  have hθ : (LinearMap.proj j).comp ℓ = θ j := by ext; rfl
  have hα := congrFun (hz α) j
  change (z α j : ℝ) = _ * realifyFunctional ((LinearMap.proj j).comp ℓ) _ at hα
  rwa [hθ] at hα

theorem scalarSymbolPolynomial_family_exists_coefficient_grid [Fintype ι] [Fintype J]
    (θ : J → F.AssociatedGraded →ₗ[ℚ] ℚ) {H : ℕ}
    (hθ : ∀ j i, RationalHeightLE (θ j (F.associatedGradedBasis b ω hF i)) H)
    (m : ℕ) (hm : 0 < m) (g : F.RealPolynomialSymbolGroup w)
    (hg : F.SymbolRationalGrid b ω hF w m g) :
    ∃ q : ℕ, 0 < q ∧ q ≤ H ^ (Fintype.card J * Fintype.card ι) * m ∧
      ∀ j, realPolynomialCoefficientGrid q (F.scalarSymbolPolynomial b ω hF w (θ j) g) := by
  refine ⟨_, Nat.mul_pos (matrixDenominator_pos _) hm,
    Nat.mul_le_mul_right m (matrixDenominator_le _ hθ), ?_⟩
  exact F.scalarSymbolPolynomial_family_rational_coefficients b ω hF w θ m g hg

theorem scalarSymbolPolynomial_family_slow_coefficients_of_height [Fintype ι]
    (θ : J → F.AssociatedGraded →ₗ[ℚ] ℚ) (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    {M : ℝ} (hM : 0 ≤ M) {H : ℕ}
    (hθ : ∀ j i, RationalHeightLE (θ j (F.associatedGradedBasis b ω hF i)) H)
    (g : F.RealPolynomialSymbolGroup w) (hg : F.SymbolSlowBound b ω hF w T M g)
    (j : J) (α : σ →₀ ℕ) :
    |(F.scalarSymbolPolynomial b ω hF w (θ j) g).coeff α| ≤
      (Fintype.card ι : ℝ) * H * M / monomialScale T α :=
  F.scalarSymbolPolynomial_slow_coefficients_of_height b ω hF w (θ j) T hT hM
    (hθ j) g hg α

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.HomogeneousScalarSymbolPolynomial
noncomputable section
namespace OAI

section

namespace Erdos3

open Module VectorPolynomial
open scoped TensorProduct

theorem realifyFunctional_eq_finsupp_sum_basis {V ι : Type*} [AddCommGroup V] [Module ℚ V]
    (b : Basis ι ℚ V) (θ : V →ₗ[ℚ] ℚ) (x : ℝ ⊗[ℚ] V) :
    realifyFunctional θ x =
      ((b.baseChange ℝ).repr x).sum (fun i a => a * (θ (b i) : ℝ)) := by
  classical
  calc
    realifyFunctional θ x = realifyFunctional θ
        (((b.baseChange ℝ).repr x).sum (fun i a => a • (b.baseChange ℝ) i)) :=
      congrArg (realifyFunctional θ) ((b.baseChange ℝ).linearCombination_repr x).symm
    _ = _ := by
      simp only [Finsupp.sum, map_sum, map_smul, Basis.baseChange_apply,
        realifyFunctional_tmul, one_mul, smul_eq_mul]

namespace NilpotentLieFiltration

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})) (v : σ → ℕ)
    (θ : F.AssociatedGraded →ₗ[ℚ] ℚ) (r : ℕ)
    (hθ : ∀ i, ω i ≠ r → θ (F.associatedGradedBasis b ω hF i) = 0)

include hθ

theorem coeff_scalarSymbolPolynomial_of_weight_ne
    (g : F.RealPolynomialSymbolGroup v) (α : σ →₀ ℕ) (hα : Finsupp.weight v α ≠ r) :
    (F.scalarSymbolPolynomial b ω hF v θ g).coeff α = 0 := by
  classical
  rw [F.coeff_scalarSymbolPolynomial,
    realifyFunctional_eq_finsupp_sum_basis (F.associatedGradedBasis b ω hF)]
  unfold Finsupp.sum
  apply Finset.sum_eq_zero
  intro i _
  dsimp only
  by_cases hi : ω i = r
  · rw [F.realGradedSymbolPolynomial_coordinate_of_ne b ω hF v g.coord α i
      (by simpa only [hi] using hα), zero_mul]
  · rw [hθ i hi, Rat.cast_zero, mul_zero]

theorem scalarSymbolPolynomial_isWeightedHomogeneous
    (g : F.RealPolynomialSymbolGroup v) :
    (F.scalarSymbolPolynomial b ω hF v θ g).IsWeightedHomogeneous v r := by
  intro α hα
  by_contra hne
  exact hα (F.coeff_scalarSymbolPolynomial_of_weight_ne b ω hF v θ r hθ g α hne)

theorem scalarSymbolPolynomial_coeff_zero_of_pos (hr : 0 < r)
    (g : F.RealPolynomialSymbolGroup v) :
    (F.scalarSymbolPolynomial b ω hF v θ g).coeff 0 = 0 :=
  F.coeff_scalarSymbolPolynomial_of_weight_ne b ω hF v θ r hθ g 0 (by
    simpa only [map_zero] using (Nat.ne_of_gt hr).symm)

theorem scalarSymbolPolynomial_constantCoeff_eq_zero_of_pos (hr : 0 < r)
    (g : F.RealPolynomialSymbolGroup v) :
    MvPolynomial.constantCoeff (F.scalarSymbolPolynomial b ω hF v θ g) = 0 := by
  rw [MvPolynomial.constantCoeff_eq]
  exact F.scalarSymbolPolynomial_coeff_zero_of_pos b ω hF v θ r hθ hr g

end NilpotentLieFiltration
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RestrictedSymbolAlgebraicMajorStep
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped BigOperators

theorem BasisGradedSubmodule.coordinate_dilation_mem
    {R B : Type*} [Field R] [Fintype B]
    (w : B → ℕ) (K : Submodule R (B → R))
    (hK : BasisGradedSubmodule (Pi.basisFun R B) w K)
    (r : R) (x : B → R) (hx : x ∈ K) :
    (fun i => r ^ w i * x i) ∈ K := by
  classical
  have hprojection (j : ℕ) (i : B) :
      basisGradeProjection (Pi.basisFun R B) w j x i =
        if w i = j then x i else 0 := by
    simpa only [Pi.basisFun_repr] using
      basisGradeProjection_repr (Pi.basisFun R B) w j x i
  have hdilation : (fun i => r ^ w i * x i) =
      ∑ j ∈ Finset.univ.image w, r ^ j • basisGradeProjection (Pi.basisFun R B) w j x := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hprojection,
      mul_ite, mul_zero]
    simp
  rw [hdilation]
  exact K.sum_mem (fun j _ => K.smul_mem (r ^ j) (hK j x hx))

def gradedBaseIntersection {U B κ : Type*}
    (K₀ : Set (U ⊕ B → ℝ)) (K : κ → Submodule ℝ (B → ℝ)) :
    Set (U ⊕ B → ℝ) :=
  {t | t ∈ K₀ ∧ ∀ j, (fun b => t (Sum.inr b)) ∈ K j}

theorem gradedBaseIntersection_subset {U B κ : Type*}
    (K₀ : Set (U ⊕ B → ℝ)) (K : κ → Submodule ℝ (B → ℝ)) :
    gradedBaseIntersection K₀ K ⊆ K₀ := fun _ ht => ht.1

theorem gradedBaseIntersection_rat_dilation {U B κ : Type*} [Fintype B]
    (w : B → ℕ) (K₀ : Set (U ⊕ B → ℝ))
    (K : κ → Submodule ℝ (B → ℝ))
    (hK : ∀ j, BasisGradedSubmodule (Pi.basisFun ℝ B) w (K j))
    (hK₀ : ∀ t ∈ K₀, ∀ r : ℚ,
      (fun i => (r : ℝ) ^ Sum.elim (fun _ : U => 1) w i * t i) ∈ K₀)
    (t : U ⊕ B → ℝ) (ht : t ∈ gradedBaseIntersection K₀ K) (r : ℚ) :
    (fun i => (r : ℝ) ^ Sum.elim (fun _ : U => 1) w i * t i) ∈
      gradedBaseIntersection K₀ K := by
  refine ⟨hK₀ t ht.1 r, ?_⟩
  intro j
  exact (hK j).coordinate_dilation_mem w (K j) (r : ℝ)
    (fun b => t (Sum.inr b)) (ht.2 j)

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct Classical

variable {X B J ι L : Type*} [Fintype B] [Fintype J]
  [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})) (w : B → ℕ)

theorem exists_restricted_symbol_algebraic_major_grade_step
    (U : Submodule ℚ F.AssociatedGraded)
    (hU : BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω U)
    (lift : (F.AssociatedGraded ⧸ U) →ₗ[ℚ] F.AssociatedGraded)
    (hsection : ∀ y, U.mkQ (lift y) = y)
    (basis : Basis J ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ U)))
    (k : ℕ) (Z left right : F.RealPolynomialSymbolGroup (Sum.elim (fun _ : X => 1) w))
    (K₀ : Set (X ⊕ B → ℝ)) (K : J → Submodule ℝ (B → ℝ))
    (hK : ∀ j, BasisGradedSubmodule (Pi.basisFun ℝ B) w (K j))
    (hK₀ : ∀ t ∈ K₀, ∀ r : ℚ,
      (fun i => (r : ℝ) ^ Sum.elim (fun _ : X => 1) w i * t i) ∈ K₀)
    (hlower : ∀ t ∈ K₀, ∀ j < k,
      F.realSymbolGradeEvaluation b ω hF (Sum.elim (fun _ : X => 1) w) j t
        (left⁻¹ * Z * right⁻¹).coord ∈ U.baseChange ℝ)
    (D₀ : J → MvPolynomial B ℝ) (A : B → MvPolynomial X ℝ)
    (E : J → MvPolynomial (X ⊕ B) ℝ) (e : J → B → MvPolynomial X ℝ)
    (Q : J → MvPolynomial (X ⊕ B) ℚ) (a : J → B → MvPolynomial X ℚ)
    (potential : J → MvPolynomial B ℚ) (H : X → ℝ)
    (middle : J → (X → ℝ) → PolynomialTranslationGroupOver ℝ B)
    (hfactor : ∀ j u,
      algebraicMajorSymbol (coordinate (basis.coord j).toAddMonoidHom
        (F.realSymbolGradeQuotientPolynomial b ω hF (Sum.elim (fun _ : X => 1) w) U k
          (left⁻¹ * Z * right⁻¹).coord)) (D₀ j) A u =
        normalizedMajorLeft (E j) (e j) H u * middle j u * rationalMajorRight (Q j) (a j) u)
    (hpotential : ∀ j u z, z ∈ K j →
      MvPolynomial.eval z (middle j u).polynomial =
        MvPolynomial.eval₂ (algebraMap ℚ ℝ) z (potential j) -
          MvPolynomial.eval₂ (algebraMap ℚ ℝ) (z - (middle j u).base) (potential j))
    (hright : ∀ j u, (fun x => MvPolynomial.eval₂ (algebraMap ℚ ℝ) u (a j x)) ∈ K j)
    (q d : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (he : ∀ j x, realPolynomialMass (e j x) ≤ M)
    (hE : ∀ j, (E j).totalDegree ≤ d) (hV : ∀ j, (potential j).totalDegree ≤ d)
    (hQgrid : ∀ j, (fun α => (Q j).coeff α) ∈ denominatorGrid q)
    (hVgrid : ∀ j, (fun α => (potential j).coeff α) ∈ denominatorGrid q)
    (hagrid : ∀ j x, (fun α => (a j x).coeff α) ∈ denominatorGrid q) :
    ∃ slow rat : VectorPolynomial (X ⊕ B) ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ U)),
      (∀ α j, |basis.repr (coefficients slow α) j| ≤ realPolynomialMass (D₀ j) +
        (realPolynomialMass (E j) +
          realPolynomialMass (MvPolynomial.map (algebraMap ℚ ℝ) (potential j))) * (1 + M)^d) ∧
      (∀ α, (fun j => basis.repr (coefficients rat α) j) ∈ realDenominatorGrid (q^(d+1))) ∧
      ∃ Astep Dstep : F.RealPolynomialSymbolGroup (Sum.elim (fun _ : X => 1) w),
        Astep.coord = F.homogeneousQuotientSymbolLift b ω hF (Sum.elim (fun _ : X => 1) w)
          k (lift.baseChange ℝ) (weightedHomogeneousPart (Sum.elim (fun _ : X => 1) w) k
            (realChartSubstitute (normalizedRealPolynomialChart H A) slow)) ∧
        Dstep.coord = F.homogeneousQuotientSymbolLift b ω hF (Sum.elim (fun _ : X => 1) w)
          k (lift.baseChange ℝ) (weightedHomogeneousPart (Sum.elim (fun _ : X => 1) w) k rat) ∧
        Astep.coord ∈ (F.polynomialSymbolFiltration (Sum.elim (fun _ : X => 1) w)).realification.layer k ∧
        Dstep.coord ∈ (F.polynomialSymbolFiltration (Sum.elim (fun _ : X => 1) w)).realification.layer k ∧
        (left * Astep) * ((left * Astep)⁻¹ * Z * (Dstep * right)⁻¹) * (Dstep * right) = Z ∧
        (∀ t, ∀ j < k,
          F.realSymbolGradeEvaluation b ω hF (Sum.elim (fun _ : X => 1) w) j t
            ((left * Astep)⁻¹ * Z * (Dstep * right)⁻¹).coord =
          F.realSymbolGradeEvaluation b ω hF (Sum.elim (fun _ : X => 1) w) j t
            (left⁻¹ * Z * right⁻¹).coord) ∧
        ∀ t ∈ gradedBaseIntersection K₀ K, ∀ j ≤ k,
          F.realSymbolGradeEvaluation b ω hF (Sum.elim (fun _ : X => 1) w) j t
            ((left * Astep)⁻¹ * Z * (Dstep * right)⁻¹).coord ∈ U.baseChange ℝ := by
  obtain ⟨slow, rat, hidentity, hslow, hrat⟩ := exists_vector_algebraic_major_decomposition basis
    (F.realSymbolGradeQuotientPolynomial b ω hF (Sum.elim (fun _ : X => 1) w) U k
      (left⁻¹ * Z * right⁻¹).coord)
    K D₀ A E e Q a potential H middle hfactor hpotential hright q d M hM he hE hV
    hQgrid hVgrid hagrid
  have hquot : ∀ t ∈ gradedBaseIntersection K₀ K,
      U.mkQ.baseChange ℝ
        (F.realSymbolGradeEvaluation b ω hF (Sum.elim (fun _ : X => 1) w) k t
          (left⁻¹ * Z * right⁻¹).coord) =
        eval₂ t (realChartSubstitute (normalizedRealPolynomialChart H A) slow) + eval₂ t rat := by
    intro t ht
    have h := hidentity (fun i => t (Sum.inl i)) (fun i => t (Sum.inr i)) ht.2
    have hsplit : Sum.elim (fun i => t (Sum.inl i)) (fun i => t (Sum.inr i)) = t := by
      funext i
      cases i <;> rfl
    rw [hsplit, F.realSymbolGradeQuotientPolynomial_eval] at h
    with_reducible exact h
  have hstep := F.restricted_symbol_major_grade_step b ω hF (Sum.elim (fun _ : X => 1) w)
    U hU lift hsection k Z left right K₀ (gradedBaseIntersection K₀ K)
    (gradedBaseIntersection_subset K₀ K)
    (gradedBaseIntersection_rat_dilation w K₀ K hK hK₀)
    (realChartSubstitute (normalizedRealPolynomialChart H A) slow) rat hlower hquot
  with_reducible exact ⟨slow, rat, hslow, hrat, hstep⟩

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RestrictedMajorCorrectionOnSet
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration
open Module VectorPolynomial
open scoped TensorProduct

attribute [local irreducible] realSymbolGradeEvaluation homogeneousQuotientSymbolLift

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})) (w : σ → ℕ)
  (U : Submodule ℚ F.AssociatedGraded)
  (S : (F.AssociatedGraded ⧸ U) →ₗ[ℚ] F.AssociatedGraded)

theorem restrictedMajorCorrection_mem_layer (k : ℕ)
    (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ U))) :
    (F.restrictedMajorCorrection b ω hF w U S k p).coord ∈
      (F.polynomialSymbolFiltration w).realification.layer k := by
  change F.homogeneousQuotientSymbolLift b ω hF w k (S.baseChange ℝ)
    (weightedHomogeneousPart w k p) ∈ _
  rw [← F.homogeneousQuotientSymbolLift_pure b ω hF w k (S.baseChange ℝ)]
  exact (F.polynomialSymbolFiltration w).realGradeProjection_mem_layer
    (F.polynomialSymbolBasis b ω hF w) (fun z => ω z.val.2)
    (F.polynomialSymbolFiltration_layer b ω hF w) k _

theorem realSymbolGradeEvaluation_restrictedMajorCorrection (k : ℕ)
    (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ U))) (t : σ → ℝ) :
    F.realSymbolGradeEvaluation b ω hF w k t
      (F.restrictedMajorCorrection b ω hF w U S k p).coord =
    basisGradeProjection ((F.associatedGradedBasis b ω hF).baseChange ℝ) ω k
      (S.baseChange ℝ (eval₂ t (weightedHomogeneousPart w k p))) := by
  change F.realSymbolGradeEvaluation b ω hF w k t
    (F.homogeneousQuotientSymbolLift b ω hF w k (S.baseChange ℝ)
      (weightedHomogeneousPart w k p)) = _
  exact F.realSymbolGradeEvaluation_quotientLift b ω hF w k (S.baseChange ℝ)
    _ (weightedHomogeneousPart_homogeneous w k p) t

theorem restrictedMajorCorrection_residual_grades_congr_on
    (k : ℕ) (Z E R : F.RealPolynomialSymbolGroup w)
    (K : Set (σ → ℝ))
    (hK : ∀ t ∈ K, ∀ r : ℚ, (fun i => (r : ℝ) ^ w i * t i) ∈ K)
    (pS pR qS qR : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ U)))
    (hS : ∀ t ∈ K, eval₂ t pS = eval₂ t qS)
    (hR : ∀ t ∈ K, eval₂ t pR = eval₂ t qR) :
    ∀ t ∈ K, ∀ j ≤ k,
      F.realSymbolGradeEvaluation b ω hF w j t
        ((E * F.restrictedMajorCorrection b ω hF w U S k pS)⁻¹ * Z *
          (F.restrictedMajorCorrection b ω hF w U S k pR * R)⁻¹).coord =
      F.realSymbolGradeEvaluation b ω hF w j t
        ((E * F.restrictedMajorCorrection b ω hF w U S k qS)⁻¹ * Z *
          (F.restrictedMajorCorrection b ω hF w U S k qR * R)⁻¹).coord := by
  intro t ht j hj
  have hmiddle (a d : F.RealPolynomialSymbolGroup w) :
      (E * a)⁻¹ * Z * (d * R)⁻¹ = a⁻¹ * (E⁻¹ * Z * R⁻¹) * d⁻¹ := by group
  rw [hmiddle, hmiddle]
  rcases lt_or_eq_of_le hj with hj | heq
  · rw [F.realSymbolGradeEvaluation_correction_below b ω hF w k t _ _ _
      (F.restrictedMajorCorrection_mem_layer b ω hF w U S k pS)
      (F.restrictedMajorCorrection_mem_layer b ω hF w U S k pR) j hj,
      F.realSymbolGradeEvaluation_correction_below b ω hF w k t _ _ _
      (F.restrictedMajorCorrection_mem_layer b ω hF w U S k qS)
      (F.restrictedMajorCorrection_mem_layer b ω hF w U S k qR) j hj]
  · subst j
    rw [F.realSymbolGradeEvaluation_current_correction b ω hF w k t _ _ _
      (F.restrictedMajorCorrection_mem_layer b ω hF w U S k pS)
      (F.restrictedMajorCorrection_mem_layer b ω hF w U S k pR),
      F.realSymbolGradeEvaluation_current_correction b ω hF w k t _ _ _
      (F.restrictedMajorCorrection_mem_layer b ω hF w U S k qS)
      (F.restrictedMajorCorrection_mem_layer b ω hF w U S k qR)]
    simp only [F.realSymbolGradeEvaluation_restrictedMajorCorrection b ω hF w U S]
    rw [eval₂_weightedHomogeneousPart_eq_on w pS qS K hK hS k t ht,
      eval₂_weightedHomogeneousPart_eq_on w pR qR K hK hR k t ht]

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.RationalHomogeneousSymbolPullbackGrid
noncomputable section
namespace OAI

section

namespace Erdos3
open Module MvPolynomial
open scoped TensorProduct

namespace VectorPolynomial

variable {σ τ ι V : Type*} [LieRing V] [LieAlgebra ℚ V] [LieAlgebra ℝ V]
  [IsScalarTower ℚ ℝ V]

theorem CoefficientGrid.realChartSubstitute_rational
    (b : Basis ι ℝ V) (q D d : ℕ) (P : VectorPolynomial σ ℚ V)
    (hdegree : DegreeLE (fun _ => 1) d P) (hP : CoefficientGrid b q P)
    (A : σ → MvPolynomial τ ℝ)
    (hA : ∀ i, realPolynomialCoefficientGrid D (A i)) :
    CoefficientGrid b (q * D ^ d) (realChartSubstitute A P) := by
  rw [coefficientGrid_iff_coordinate]
  intro i
  rw [coordinate_realChartSubstitute_for_grid]
  exact realPolynomialCoefficientGrid_substitute
    (coordinate (b.coord i).toAddMonoidHom P) A q D d
    ((degreeLE_one_iff_basis_totalDegree b d P).mp hdegree i)
    ((coefficientGrid_iff_coordinate b q P).mp hP i) hA

end VectorPolynomial

namespace NilpotentLieFiltration
open VectorPolynomial

variable {σ τ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (w : σ → ℕ) (v : τ → ℕ)

theorem realGradedSymbolPolynomial_degreeLE_one
    (hw : ∀ i, 0 < w i) (R : F.RealPolynomialSymbolGroup w) :
    DegreeLE (fun _ => 1) s (F.realGradedSymbolPolynomial b ω hF w R.coord) := by
  intro α hα
  apply ((F.associatedGradedBasis b ω hF).baseChange ℝ).repr.injective
  ext i
  rw [map_zero, Finsupp.zero_apply]
  apply F.realGradedSymbolPolynomial_coordinate_of_ne b ω hF w R.coord α i
  have hi := F.adaptedBasis_weight_le_step b ω hF i
  have hweight := exponentSum_le_positive_weight w hw α
  have hone : Finsupp.weight (fun _ : σ => 1) α = α.sum (fun _ n => n) := by
    simp [Finsupp.weight_apply]
  rw [hone] at hα
  omega

theorem symbolRationalGrid_homogeneousPullback_rational_of_coefficientGrid
    (hw : ∀ i, 0 < w i)
    (A : σ → MvPolynomial τ ℝ)
    (hA : ∀ i, (A i).IsWeightedHomogeneous v (w i))
    (q D : ℕ) (hAD : ∀ i, realPolynomialCoefficientGrid D (A i))
    (R : F.RealPolynomialSymbolGroup w)
    (hR : CoefficientGrid ((F.associatedGradedBasis b ω hF).baseChange ℝ) q
      (F.realGradedSymbolPolynomial b ω hF w R.coord)) :
    F.SymbolRationalGrid b ω hF v (q * D ^ s)
      (F.realSymbolHomogeneousPullbackHom b ω hF w v A hA R) := by
  apply F.symbolRationalGrid_of_gradedPolynomial b ω hF v (q * D ^ s)
  change CoefficientGrid _ (q * D ^ s)
    (F.realGradedSymbolPolynomial b ω hF v
      (F.realSymbolHomogeneousPullback b ω hF w v A R.coord))
  rw [F.realGradedSymbolPolynomial_homogeneousPullback b ω hF w v A hA]
  with_reducible exact (CoefficientGrid.realChartSubstitute_rational
    (V := ℝ ⊗[ℚ] F.AssociatedGraded)
    ((F.associatedGradedBasis b ω hF).baseChange ℝ) q D s
    (F.realGradedSymbolPolynomial b ω hF w R.coord)
    (F.realGradedSymbolPolynomial_degreeLE_one b ω hF w hw R) hR A hAD)

theorem symbolRationalGrid_homogeneousPullback_rational
    (hw : ∀ i, 0 < w i)
    (A : σ → MvPolynomial τ ℝ)
    (hA : ∀ i, (A i).IsWeightedHomogeneous v (w i))
    (q D : ℕ) (hAD : ∀ i, realPolynomialCoefficientGrid D (A i))
    (R : F.RealPolynomialSymbolGroup w)
    (hR : F.SymbolRationalGrid b ω hF w q R) :
    F.SymbolRationalGrid b ω hF v (q * D ^ s)
      (F.realSymbolHomogeneousPullbackHom b ω hF w v A hA R) := by
  apply F.symbolRationalGrid_homogeneousPullback_rational_of_coefficientGrid
    b ω hF w v hw A hA q D hAD R
  obtain ⟨z, hz⟩ := F.realGradedSymbolPolynomial_rational_coefficients b ω hF w q R hR
  exact fun α => ⟨fun i => z (α, i), funext fun i => congrFun hz (α, i)⟩

theorem symbolRationalGrid_rationalTopPullback
    (hw : ∀ i, 0 < w i) (A : σ → MvPolynomial τ ℝ)
    (q D : ℕ) (hAD : ∀ i, realPolynomialCoefficientGrid D (A i))
    (R : F.RealPolynomialSymbolGroup w)
    (hR : F.SymbolRationalGrid b ω hF w q R) :
    F.SymbolRationalGrid b ω hF v (q * D ^ s)
      (F.realSymbolHomogeneousPullbackHom b ω hF w v
        (fun i => weightedHomogeneousComponent v (w i) (A i))
        (fun _ => weightedHomogeneousComponent_isWeightedHomogeneous _ _) R) := by
  apply F.symbolRationalGrid_homogeneousPullback_rational b ω hF w v hw _ _ q D ?_ R hR
  intro i
  exact realPolynomialCoefficientGrid_weightedHomogeneousComponent v (w i) D _ (hAD i)

end NilpotentLieFiltration
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.GlobalMarkedOuterNormalization
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial MvPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

structure GlobalMarkedNativeFactors
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (w : σ → ℕ) (W : LieSubalgebra ℚ F.AssociatedGraded)
    (g : (F.realification.adaptedPolynomialFiltration w).Group)
    (E R : F.RealPolynomialSymbolGroup w) where
  left : (F.realification.adaptedPolynomialFiltration w).Group
  middle : (F.realification.adaptedPolynomialFiltration w).Group
  right : (F.realification.adaptedPolynomialFiltration w).Group
  markedMiddle : (F.gradedRefiltration W).realification.PolynomialOrbit w
  product : left * middle * right = g
  left_symbol : F.realPolynomialSymbolHom b ω hF w left = E
  right_symbol : F.realPolynomialSymbolHom b ω hF w right = R
  constant_second : coefficients (middle.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 ∈
    F.realification.layer 2
  middle_log : VectorPolynomial.map
    (realLieHomToRat (realificationLieHom (F.gradedRefiltrationSubalgebra W).incl)).toLinearMap
    markedMiddle.log = (middle.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))

variable (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (w : σ → ℕ) (W : LieSubalgebra ℚ F.AssociatedGraded)
  (g : (F.realification.adaptedPolynomialFiltration w).Group)
  (E R : F.RealPolynomialSymbolGroup w)

theorem nonempty_globalMarkedNativeFactors [Fintype ι] (hw : ∀ i, 0 < w i)
    (hfast : (E⁻¹ * F.realPolynomialSymbolHom b ω hF w g * R⁻¹).coord ∈
      realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF w W)) :
    Nonempty (GlobalMarkedNativeFactors F b ω hF w W g E R) := by
  obtain ⟨a, v, e, middle, r, q, _, _, _, _, hprod, he, hr, hc, hq, _⟩ :=
    F.exists_global_native_factors_of_symbol b ω hF w hw W g E R hfast
  exact ⟨⟨e, middle, r, q, hprod, he, hr, hc, hq⟩⟩

namespace GlobalMarkedNativeFactors
variable {F b ω hF w W g E R}
  (A : GlobalMarkedNativeFactors F b ω hF w W g E R)

theorem middle_values (t : σ → ℝ) :
    NilpotentLieBCHGroup.realificationMap
      (hnil := (F.gradedRefiltration W).lowerCentralSeries_eq_bot)
      (hM := F.lowerCentralSeries_eq_bot) (F.gradedRefiltrationSubalgebra W).incl
      ((F.gradedRefiltration W).realification.polynomialOrbitRealEval w t A.markedMiddle) =
        F.adaptedPolynomialRealValueHom w t A.middle :=
  F.native_refiltered_orbit_real_value W w A.markedMiddle _ A.middle_log t

theorem middle_coefficients_mem_first (α : σ →₀ ℕ) :
    coefficients (A.middle.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α ∈
      F.realGradedRefiltrationLayer W 1 := by
  rw [← A.middle_log, coefficients_map]
  change realificationLieHom (F.gradedRefiltrationSubalgebra W).incl
    (coefficients A.markedMiddle.log α) ∈ _
  apply (F.mem_native_refiltration_layer W 1 _).mp
  rw [(F.gradedRefiltration W).realification.one_eq_top]
  trivial

theorem chart_coefficients_mem_first {τ : Type*} (β : σ → MvPolynomial τ ℝ)
    (α : τ →₀ ℕ) :
    coefficients (realChartSubstitute β
      (A.middle.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))) α ∈
      F.realGradedRefiltrationLayer W 1 := by
  rw [coefficients_realChartSubstitute]
  apply Submodule.sum_mem
  intro γ _
  exact Submodule.smul_mem _ _ (A.middle_coefficients_mem_first γ)

theorem product_values (t : σ → ℝ) :
    F.adaptedPolynomialRealValueHom w t A.left *
        NilpotentLieBCHGroup.realificationMap
          (hnil := (F.gradedRefiltration W).lowerCentralSeries_eq_bot)
          (hM := F.lowerCentralSeries_eq_bot) (F.gradedRefiltrationSubalgebra W).incl
          ((F.gradedRefiltration W).realification.polynomialOrbitRealEval w t A.markedMiddle) *
        F.adaptedPolynomialRealValueHom w t A.right =
      F.adaptedPolynomialRealValueHom w t g := by
  rw [A.middle_values]
  simpa only [map_mul] using congrArg (F.adaptedPolynomialRealValueHom w t) A.product

end GlobalMarkedNativeFactors
end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (w : σ → ℕ) (W : LieSubalgebra ℚ F.AssociatedGraded)

theorem exists_globalMarkedNativeFactors_of_outer_lifts [Fintype ι]
    (hw : ∀ i, 0 < w i)
    (g e₀ r₀ : (F.realification.adaptedPolynomialFiltration w).Group)
    (E R : F.RealPolynomialSymbolGroup w)
    (he : F.realPolynomialSymbolHom b ω hF w e₀ = E)
    (hr : F.realPolynomialSymbolHom b ω hF w r₀ = R)
    (hfast : (E⁻¹ * F.realPolynomialSymbolHom b ω hF w g * R⁻¹).coord ∈
      realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF w W)) :
    ∃ (a : ℝ ⊗[ℚ] L) (v : L) (A : GlobalMarkedNativeFactors F b ω hF w W g E R),
      (∀ i, 0 ≤ (b.baseChange ℝ).repr a i ∧ (b.baseChange ℝ).repr a i < 1) ∧
      (∀ i, ∃ z : ℤ, b.repr v i = z) ∧
      A.left = e₀ * F.realification.adaptedConstantGroupHom w ⟨a⟩ ∧
      A.right = F.realification.adaptedConstantGroupHom w ⟨(1 : ℝ) ⊗ₜ[ℚ] v⟩ * r₀ := by
  obtain ⟨a, v, e, middle, r, ha, hv, he', hr', hprod, hesym, hp, hrsym, hc⟩ :=
    F.exists_fractional_integral_polynomial_normalization b ω hF w
      e₀ (e₀⁻¹ * g * r₀⁻¹) r₀
  have hprod' : e * middle * r = g := hprod.trans (by group)
  have hpfast : (F.realPolynomialSymbolHom b ω hF w middle).coord ∈
      realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF w W) := by
    rw [hp, map_mul, map_mul, map_inv, map_inv, he, hr]
    exact hfast
  rw [F.realPolynomialSymbolHom_coord] at hpfast
  have hfirst := Submodule.baseChange_mono ℝ
    (F.layer_succ_le_gradedRefiltrationLayer W 1) hc
  obtain ⟨q, hq, _⟩ := F.exists_native_pointwise_refiltered_orbit_of_constant W
    b ω hF w hw middle.coord hfirst
    ((F.mem_real_symbolPointwiseSubalgebra_iff_values b ω hF w W _).mp hpfast)
  exact ⟨a, v, ⟨e, middle, r, q, hprod', hesym.trans he, hrsym.trans hr, hc, hq⟩,
    ha, hv, he', hr'⟩

theorem exists_controlled_globalMarkedNativeFactors (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι L : Type*} [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ (H l : ℕ) (p : ℝ), 1 ≤ H → 0 < l → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (b.repr ⁅b i, b j⁆ k) H) →
      ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ n ∧
      ∀ (T : σ → ℝ), (∀ i, 0 < T i) →
      ∀ (W : LieSubalgebra ℚ F.AssociatedGraded)
        (g e₀ r₀ : (F.realification.adaptedPolynomialFiltration w).Group)
        (E R : F.RealPolynomialSymbolGroup w),
      F.realPolynomialSymbolHom b ω hF w e₀ = E →
      F.realPolynomialSymbolHom b ω hF w r₀ = R →
      (E⁻¹ * F.realPolynomialSymbolHom b ω hF w g * R⁻¹).coord ∈
        realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF w W) →
      F.PolynomialSlowBound b w T (Real.exp ((p + 2) ^ a)) e₀ →
      F.PolynomialRationalGrid b w l r₀ →
      ∃ A : GlobalMarkedNativeFactors F b ω hF w W g E R,
        F.PolynomialSlowBound b w T (Real.exp ((p + C) ^ C)) A.left ∧
        F.PolynomialRationalGrid b w n A.right := by
  obtain ⟨C, hC, hnorm⟩ := exists_controlled_marked_target_normalization s a
  refine ⟨C, hC, ?_⟩
  intro σ ι L _ _ _ _ F b ω hF w hw H l p hH hl hp hι hσ hHp hlp hbracket
  obtain ⟨n, hn, hnp, hln, hnormalize⟩ :=
    hnorm F b ω hF w hw H l p hH hl hp hι hσ hHp hlp hbracket
  refine ⟨n, hn, hnp, hln, ?_⟩
  intro T hT W g e₀ r₀ E R he hr hfast heBound hrGrid
  obtain ⟨u, v, e, middle, r, _, _, _, _, hprod, hesym, hp, hrsym, hc, heb, hrg⟩ :=
    hnormalize T hT e₀ (e₀⁻¹ * g * r₀⁻¹) r₀ heBound hrGrid
  have hprod' : e * middle * r = g := hprod.trans (by group)
  have hpfast : (F.realPolynomialSymbolHom b ω hF w middle).coord ∈
      realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF w W) := by
    rw [hp, map_mul, map_mul, map_inv, map_inv, he, hr]
    exact hfast
  rw [F.realPolynomialSymbolHom_coord] at hpfast
  have hfirst := Submodule.baseChange_mono ℝ
    (F.layer_succ_le_gradedRefiltrationLayer W 1) hc
  obtain ⟨q, hq, _⟩ := F.exists_native_pointwise_refiltered_orbit_of_constant W
    b ω hF w hw middle.coord hfirst
    ((F.mem_real_symbolPointwiseSubalgebra_iff_values b ω hF w W _).mp hpfast)
  exact ⟨⟨e, middle, r, q, hprod', hesym.trans he, hrsym.trans hr, hc, hq⟩, heb, hrg⟩

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.GlobalMarkedChartwiseNormalization
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial MvPolynomial
open scoped TensorProduct

attribute [local irreducible] weightedAdaptedRealChartHom realChartSubstitute

variable {σ τ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem weightedAdaptedRealChartHom_constant
    (w : σ → ℕ) (v : τ → ℕ) (γ : σ → MvPolynomial τ ℝ)
    (hγ : ∀ i, γ i ∈ weightedSupportLE v (w i)) (a : F.realification.Group) :
    F.weightedAdaptedRealChartHom w v γ hγ (F.realification.adaptedConstantGroupHom w a) =
      F.realification.adaptedConstantGroupHom v a := by
  apply NilpotentLieBCHGroup.ext
  apply Subtype.ext
  rw [F.weightedAdaptedRealChartHom_coord, F.realification.adaptedConstantGroupHom_log,
    F.realification.adaptedConstantGroupHom_log]
  apply sub_eq_zero.mp
  apply eq_zero_of_eval₂_zero (K := ℝ)
  intro t
  simp only [map_sub, eval₂_realChartSubstitute, VectorPolynomial.eval₂_monomial,
    Finsupp.prod_zero_index, one_smul, sub_self]

theorem exists_chartwise_controlled_globalMarkedNativeFactors (s a : ℕ) :
    ∃ Ce Cr : ℕ, 2 ≤ Ce ∧ 2 ≤ Cr ∧
    ∀ {σ ι L : Type*} [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ (H l : ℕ) (p : ℝ), 1 ≤ H → 0 < l → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (b.repr ⁅b i, b j⁆ k) H) →
      ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ Real.exp ((p + Cr) ^ Cr) ∧ l ∣ n ∧
      ∀ (W : LieSubalgebra ℚ F.AssociatedGraded)
        (g e₀ r₀ : (F.realification.adaptedPolynomialFiltration w).Group)
        (E R : F.RealPolynomialSymbolGroup w),
      F.realPolynomialSymbolHom b ω hF w e₀ = E →
      F.realPolynomialSymbolHom b ω hF w r₀ = R →
      (E⁻¹ * F.realPolynomialSymbolHom b ω hF w g * R⁻¹).coord ∈
        realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF w W) →
      F.PolynomialRationalGrid b w l r₀ →
      ∃ A : GlobalMarkedNativeFactors F b ω hF w W g E R,
        F.PolynomialRationalGrid b w n A.right ∧
        ∀ {τ : Type*} [Fintype τ] (v : τ → ℕ), (∀ i, 0 < v i) →
          (Fintype.card τ : ℝ) ≤ p →
          ∀ (γ : σ → MvPolynomial τ ℝ)
            (hγ : ∀ i, γ i ∈ weightedSupportLE v (w i))
            (T : τ → ℝ), (∀ i, 0 < T i) →
          F.PolynomialSlowBound b v T (Real.exp ((p + 2) ^ a))
            (F.weightedAdaptedRealChartHom w v γ hγ e₀) →
          F.PolynomialSlowBound b v T (Real.exp ((p + Ce) ^ Ce))
            (F.weightedAdaptedRealChartHom w v γ hγ A.left) := by
  obtain ⟨Ce, hCe, hslow⟩ := exists_polynomial_slow_product_bound s a 2
  obtain ⟨Cr, hCr, hrat⟩ := exists_polynomial_rational_product_bound s 2
  refine ⟨Ce, Cr, hCe, hCr, ?_⟩
  intro σ ι L _ _ _ _ F b ω hF w hw H l p hH hl hp hι hσ hHp hlp hbracket
  obtain ⟨n, hn, hnp, hln, hproduct⟩ :=
    hrat F b ω hF w hw H p hH hp hι hσ hHp hbracket l hl hlp
  refine ⟨n, hn, hnp, hln, ?_⟩
  intro W g e₀ r₀ E R he hr hfast hrGrid
  obtain ⟨u, z, A, hu, hz, hleft, hright⟩ :=
    F.exists_globalMarkedNativeFactors_of_outer_lifts b ω hF w W hw g e₀ r₀ E R he hr hfast
  have hzGrid : (fun i => (b.baseChange ℝ).repr ((1 : ℝ) ⊗ₜ[ℚ] z) i) ∈
      realDenominatorGrid 1 := by
    classical
    choose k hk using hz
    refine ⟨k, ?_⟩
    funext i
    change (k i : ℝ) = (1 : ℕ) * (b.baseChange ℝ).repr ((1 : ℝ) ⊗ₜ[ℚ] z) i
    rw [Basis.baseChange_repr_tmul (S := ℝ), hk]
    simp only [Rat.smul_def, Rat.cast_intCast, mul_one, Nat.cast_one, one_mul]
  have hzPolynomial := F.polynomialRationalGrid_constant b w 1
    (⟨(1 : ℝ) ⊗ₜ[ℚ] z⟩ : F.realification.Group) hzGrid
  have hzPolynomial' := F.polynomialRationalGrid_of_dvd b w
    (by decide : 0 < 1) (one_dvd l) _ hzPolynomial
  have hrFinal := hproduct
    [F.realification.adaptedConstantGroupHom w ⟨(1 : ℝ) ⊗ₜ[ℚ] z⟩, r₀] (by simp)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact hzPolynomial'
      · exact hrGrid)
  refine ⟨A, ?_, ?_⟩
  · simpa only [List.prod_cons, List.prod_nil, mul_one, ← hright] using hrFinal
  · intro τ _ v hv hτ γ hγ T hT heSlow
    have huBound : ∀ i, |(b.baseChange ℝ).repr u i| ≤ Real.exp ((p + 2) ^ a) := by
      intro i
      rw [abs_of_nonneg (hu i).1]
      exact (hu i).2.le.trans (Real.one_le_exp (by positivity))
    have huSlow := F.polynomialSlowBound_constant b v T hT (Real.exp_nonneg _)
      (⟨u⟩ : F.realification.Group) huBound
    have heFinal := hslow F b ω hF v hv H p hH hp hι hτ hHp hbracket T hT
      [F.weightedAdaptedRealChartHom w v γ hγ e₀,
        F.realification.adaptedConstantGroupHom v ⟨u⟩] (by simp)
      (by
        intro t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact heSlow
        · exact huSlow)
    rw [hleft, map_mul, F.weightedAdaptedRealChartHom_constant]
    simpa only [List.prod_cons, List.prod_nil, mul_one] using heFinal

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.HomogeneousComponentTopSubstitution
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial

variable {σ τ R : Type*} [CommRing R]

theorem weightedTop_aeval (w : σ → ℕ) (v : τ → ℕ)
    (β : σ → MvPolynomial τ R)
    (hβ : ∀ i, β i ∈ weightedSupportLE v (w i))
    (p : MvPolynomial σ R) (n : ℕ) (hp : p ∈ weightedSupportLE w n) :
    weightedHomogeneousComponent v n (aeval β p) =
      aeval (fun i => weightedHomogeneousComponent v (w i) (β i))
        (weightedHomogeneousComponent w n p) := by
  classical
  let top : σ → MvPolynomial τ R :=
    fun i => weightedHomogeneousComponent v (w i) (β i)
  have hdiff : aeval β p - aeval top p ∈ weightedSupportLT v n := by
    apply weightedComparison_difference w v (aeval β) (aeval top) _ _ _ hp
    · intro i
      simpa only [aeval_X] using hβ i
    · intro i
      simpa only [aeval_X, top] using weightedTopPart_preserves_degree v v (w i) (hβ i)
    · intro i
      simpa only [aeval_X, top] using weightedTopPart_remainder_lt v (hβ i)
  have hzero : weightedHomogeneousComponent v n (aeval β p - aeval top p) = 0 := by
    ext α
    rw [coeff_weightedHomogeneousComponent, AddMonoidAlgebra.coeff_zero]
    split_ifs with hα
    · by_contra hc
      have hlt := hdiff (mem_support_iff.mpr hc)
      change Finsupp.weight v α < n at hlt
      omega
    · rfl
  rw [map_sub, sub_eq_zero] at hzero
  exact hzero.trans (aeval_weightedHomogeneousComponent w v top
    (fun i => weightedHomogeneousComponent_isWeightedHomogeneous _ _) n p).symm

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ForecastAmbientPrecision
noncomputable section
namespace OAI

section

namespace Erdos3

theorem forecast_ambient_exp_error {δ M Q A E : ℝ}
    (hδ : δ ≤ Real.exp (-(E + 4))) (hM : M ≤ Real.exp Q)
    (hA : Q + E + 4 ≤ A) :
    2 * δ + M * Real.exp (-A) ≤ Real.exp (-E) := by
  have hterm : M * Real.exp (-A) ≤ Real.exp (-(E + 4)) := by
    calc
      _ ≤ Real.exp Q * Real.exp (-A) :=
        mul_le_mul_of_nonneg_right hM (Real.exp_nonneg _)
      _ = Real.exp (Q - A) := by rw [sub_eq_add_neg, Real.exp_add]
      _ ≤ Real.exp (-(E + 4)) := Real.exp_le_exp.mpr (by linarith)
  have h3 : (3 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  calc
    _ ≤ 3 * Real.exp (-(E + 4)) := by linarith
    _ ≤ Real.exp 4 * Real.exp (-(E + 4)) :=
      mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _)
    _ = Real.exp (-E) := by rw [← Real.exp_add]; congr 1; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.MarkedPolynomialSectionSlow
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration
open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

variable {σ ι κ L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s t : ℕ}
    (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
    (b : Basis ι ℚ L) (c : Basis κ ℚ M) (w : σ → ℕ)

theorem polynomialSlowBound_filteredRealPolynomialSection [Fintype κ]
    (S : M →ₗ[ℚ] L) (hS : ∀ j, ∀ y ∈ G.layer j, S y ∈ F.layer j)
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) {A B : ℝ} (hA : 0 ≤ A)
    (hB : ∀ i j, |(b.baseChange ℝ).repr (S.baseChange ℝ ((c.baseChange ℝ) j)) i| ≤ B)
    (g : (G.realification.adaptedPolynomialFiltration w).Group)
    (hg : G.PolynomialSlowBound c w T A g) :
    F.PolynomialSlowBound b w T ((Fintype.card κ : ℝ) * B * A)
      (F.filteredRealPolynomialSection G w S hS g) := by
  intro α i
  change |(b.baseChange ℝ).repr (coefficients (map ((S.baseChange ℝ).restrictScalars ℚ)
    (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] M))) α) i| ≤ _
  rw [coefficients_map]
  exact (linearMap_abs_repr_le (c.baseChange ℝ) (b.baseChange ℝ) (S.baseChange ℝ)
    (div_nonneg hA (monomialScale_pos T hT α).le) hB _ (hg α) i).trans
    (le_of_eq (by ring))

theorem polynomialSlowBound_filteredRealPolynomialSection_rat [Fintype κ]
    (S : M →ₗ[ℚ] L) (hS : ∀ j, ∀ y ∈ G.layer j, S y ∈ F.layer j)
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) {A B : ℝ} (hA : 0 ≤ A)
    (hB : ∀ i j, |(b.repr (S (c j)) i : ℝ)| ≤ B)
    (g : (G.realification.adaptedPolynomialFiltration w).Group)
    (hg : G.PolynomialSlowBound c w T A g) :
    F.PolynomialSlowBound b w T ((Fintype.card κ : ℝ) * B * A)
      (F.filteredRealPolynomialSection G w S hS g) :=
  F.polynomialSlowBound_filteredRealPolynomialSection G b c w S hS T hT hA
    (by simpa only [scalarExtension_basis_coordinates] using hB) g hg

private theorem section_exponential_budget (a : ℕ) {p n : ℝ} (hp : 0 ≤ p)
    (hnp : n ≤ p) :
    n * Real.exp ((p + 2) ^ a) * Real.exp ((p + 2) ^ a) ≤
      Real.exp ((p + 2) ^ (a + 2)) := by
  have hp1 : 1 ≤ p + 2 := by linarith
  have hq1 : 1 ≤ (p + 2) ^ a := one_le_pow₀ hp1
  have hnexp : n ≤ Real.exp p := hnp.trans (by linarith [Real.add_one_le_exp p])
  have hsmall : p + 2 * (p + 2) ^ a ≤ (p + 2) * (p + 2) ^ a := by
    nlinarith [mul_nonneg hp (sub_nonneg.mpr hq1)]
  have hlarge : (p + 2) * (p + 2) ^ a ≤ (p + 2) ^ (a + 2) := by
    rw [pow_add, pow_two]
    nlinarith [mul_nonneg (show 0 ≤ (p + 2) ^ a by positivity)
      (show 0 ≤ (p + 2) * (p + 2) - (p + 2) by nlinarith)]
  calc
    _ ≤ Real.exp p * Real.exp ((p + 2) ^ a) * Real.exp ((p + 2) ^ a) := by
      gcongr
    _ = Real.exp (p + 2 * (p + 2) ^ a) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (hsmall.trans hlarge)

theorem polynomialSlowBound_filteredRealPolynomialSection_exp [Fintype κ]
    (S : M →ₗ[ℚ] L) (hS : ∀ j, ∀ y ∈ G.layer j, S y ∈ F.layer j)
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) (a : ℕ) (p : ℝ) (hp : 0 ≤ p)
    (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hB : ∀ i j, |(b.baseChange ℝ).repr (S.baseChange ℝ ((c.baseChange ℝ) j)) i| ≤
      Real.exp ((p + 2) ^ a))
    (g : (G.realification.adaptedPolynomialFiltration w).Group)
    (hg : G.PolynomialSlowBound c w T (Real.exp ((p + 2) ^ a)) g) :
    F.PolynomialSlowBound b w T (Real.exp ((p + 2) ^ (a + 2)))
      (F.filteredRealPolynomialSection G w S hS g) := by
  exact F.polynomialSlowBound_mono b w T hT
    (section_exponential_budget a hp hκ) _
    (F.polynomialSlowBound_filteredRealPolynomialSection G b c w S hS T hT
      (Real.exp_nonneg _) hB g hg)

theorem exists_marked_polynomial_kernel_slow_bound (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι κ L M : Type*} [Fintype σ] [Fintype ι] [Fintype κ]
      [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M] {t : ℕ}
      (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
      (b : Basis ι ℚ L) (c : Basis κ ℚ M) (ω : ι → ℕ)
      (_hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ (H : ℕ) (p : ℝ), 1 ≤ H → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card κ : ℝ) ≤ p →
      (Fintype.card σ : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j z, RationalHeightLE (b.repr ⁅b i, b j⁆ z) H) →
      ∀ (S : M →ₗ[ℚ] L) (hS : ∀ j, ∀ y ∈ G.layer j, S y ∈ F.layer j),
      (∀ i j, |(b.baseChange ℝ).repr (S.baseChange ℝ ((c.baseChange ℝ) j)) i| ≤
        Real.exp ((p + 2) ^ a)) →
      ∀ T : σ → ℝ, (∀ i, 0 < T i) →
      ∀ (E : (F.realification.adaptedPolynomialFiltration w).Group)
        (EF : (G.realification.adaptedPolynomialFiltration w).Group),
      F.PolynomialSlowBound b w T (Real.exp ((p + 2) ^ a)) E →
      G.PolynomialSlowBound c w T (Real.exp ((p + 2) ^ a)) EF →
      F.PolynomialSlowBound b w T (Real.exp ((p + C) ^ C))
        (E * (F.filteredRealPolynomialSection G w S hS EF)⁻¹) ∧
      F.PolynomialSlowBound b w T (Real.exp ((p + C) ^ C))
        ((F.filteredRealPolynomialSection G w S hS EF)⁻¹ * E) := by
  obtain ⟨C, hC, hprod⟩ := exists_polynomial_slow_product_bound s (a + 2) 2
  refine ⟨C, hC, ?_⟩
  intro σ ι κ L M _ _ _ _ _ _ _ t F G b c ω hF w hw H p hH hp hι hκ hσ hHp hb
    S hS hB T hT E EF hE hEF
  let V := F.filteredRealPolynomialSection G w S hS EF
  have hV : F.PolynomialSlowBound b w T (Real.exp ((p + 2) ^ (a + 2))) V :=
    F.polynomialSlowBound_filteredRealPolynomialSection_exp G b c w S hS T hT a p hp hκ hB EF hEF
  have hVi := (F.polynomialSlowBound_inv_iff b w T _ V).mpr hV
  have hE' : F.PolynomialSlowBound b w T (Real.exp ((p + 2) ^ (a + 2))) E :=
    F.polynomialSlowBound_mono b w T hT (Real.exp_le_exp.mpr
      (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ p + 2) (by omega : a ≤ a + 2))) E hE
  have hleft := hprod F b ω hF w hw H p hH hp hι hσ hHp hb T hT [E, V⁻¹]
    (by simp) (by
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hE'
      · have heq := List.mem_singleton.mp hr
        simpa only [heq] using hVi)
  have hright := hprod F b ω hF w hw H p hH hp hι hσ hHp hb T hT [V⁻¹, E]
    (by simp) (by
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hVi
      · have heq := List.mem_singleton.mp hr
        simpa only [heq] using hE')
  exact ⟨by simpa only [List.prod_cons, List.prod_nil, mul_one] using hleft,
    by simpa only [List.prod_cons, List.prod_nil, mul_one] using hright⟩

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.RecoveredLatticeMatrixInvariance
noncomputable section
namespace OAI

section

namespace Erdos3

open Module Submodule

variable {D I E : Type*} [Fintype D] [Fintype I] [Fintype E] {n : ℕ}
variable (W : Submodule ℝ (EuclideanSpace ℝ D))
variable (bW : Basis E ℤ (latticeSection (standardEuclideanLattice D) W))
variable (b : Basis (Fin n) ℝ Wᗮ)
variable (hb : span ℤ (Set.range b) = projectedIntegerLattice W)

noncomputable def recoveredIntegerTransverse : (D → ℤ) →ₗ[ℤ] (Fin n → ℤ) where
  toFun β i := standardLatticeCoordinates W bW b hb β (Sum.inl i)
  map_add' β γ := by ext i; simp only [map_add, Pi.add_apply]
  map_smul' q β := by ext i; simp only [map_smul, Pi.smul_apply, RingHom.id_apply]

noncomputable def recoveredIntegerDeck : (D → ℤ) →ₗ[ℤ] (E → ℤ) where
  toFun β i := standardLatticeCoordinates W bW b hb β (Sum.inr i)
  map_add' β γ := by ext i; simp only [map_add, Pi.add_apply]
  map_smul' q β := by ext i; simp only [map_smul, Pi.smul_apply, RingHom.id_apply]

theorem recoveredIntegerTransverse_projection (β : D → ℤ) :
    Wᗮ.orthogonalProjectionOnto (standardEuclideanPoint D β).val =
      -b.equivFun.symm (fun i => (recoveredIntegerTransverse W bW b hb β i : ℝ)) :=
  standardLatticeCoordinates_projection W bW b hb β

theorem recoveredIntegerTransverse_normalized (β : D → ℤ) (i : Fin n) :
    (normalizedOrthogonalChart W b (standardEuclideanPoint D β).val).2 i =
      -(recoveredIntegerTransverse W bW b hb β i : ℝ) / basisAxisScale b i := by
  rw [normalizedOrthogonalChart_apply, recoveredIntegerTransverse_projection W bW b hb β,
    map_neg, LinearEquiv.apply_symm_apply]
  rfl

theorem recoveredIntegerDeck_reconstruction (β : D → ℤ) :
    (standardEuclideanPoint D β).val +
        (standardLatticeIntegerLift W b hb (recoveredIntegerTransverse W bW b hb β)).val =
      (bW.equivFun.symm (recoveredIntegerDeck W bW b hb β)).val.val :=
  standardLatticeCoordinates_reconstruction W bW b hb β

theorem recoveredIntegerTransverse_of_mem (ℓ : D → ℤ)
    (hℓ : (standardEuclideanPoint D ℓ).val ∈ W) :
    recoveredIntegerTransverse W bW b hb ℓ = 0 := by
  have hp := recoveredIntegerTransverse_projection W bW b hb ℓ
  rw [W.orthogonalProjectionOnto_orthogonal_apply_eq_zero hℓ] at hp
  have hz : (fun i => (recoveredIntegerTransverse W bW b hb ℓ i : ℝ)) = 0 := by
    apply b.equivFun.symm.injective
    simpa only [map_zero] using neg_eq_zero.mp hp.symm
  funext i
  have hi := congrFun hz i
  simp only [Pi.zero_apply] at hi ⊢
  exact_mod_cast hi

theorem recoveredIntegerDeck_of_mem (ℓ : D → ℤ)
    (hℓ : (standardEuclideanPoint D ℓ).val ∈ W) :
    recoveredIntegerDeck W bW b hb ℓ =
      bW.equivFun ⟨⟨(standardEuclideanPoint D ℓ).val, hℓ⟩,
        (standardEuclideanPoint D ℓ).property⟩ := by
  have hr := recoveredIntegerDeck_reconstruction W bW b hb ℓ
  rw [recoveredIntegerTransverse_of_mem W bW b hb ℓ hℓ, map_zero,
    Submodule.coe_zero, add_zero] at hr
  apply bW.equivFun.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  apply Subtype.ext
  apply Subtype.ext
  exact hr.symm

theorem recoveredIntegerTransverse_add_retained (β ℓ : D → ℤ) (q : ℤ)
    (hℓ : (standardEuclideanPoint D ℓ).val ∈ W) :
    recoveredIntegerTransverse W bW b hb (β + q • ℓ) =
      recoveredIntegerTransverse W bW b hb β := by
  rw [map_add, map_zsmul, recoveredIntegerTransverse_of_mem W bW b hb ℓ hℓ,
    smul_zero, add_zero]

theorem recoveredIntegerDeck_add_retained (β ℓ : D → ℤ) (q : ℤ)
    (hℓ : (standardEuclideanPoint D ℓ).val ∈ W) :
    recoveredIntegerDeck W bW b hb (β + q • ℓ) =
      recoveredIntegerDeck W bW b hb β +
        q • bW.equivFun ⟨⟨(standardEuclideanPoint D ℓ).val, hℓ⟩,
          (standardEuclideanPoint D ℓ).property⟩ := by
  rw [map_add, map_zsmul, recoveredIntegerDeck_of_mem W bW b hb ℓ hℓ]

variable (o : OrthonormalBasis I ℝ W)

noncomputable def recoveredMixedCoordinates (y : EuclideanSpace ℝ D) (β : D → ℤ) :
    (I → ℝ) × (Fin n → ℤ) :=
  ((mixedRealCoordinates W b o y).1, recoveredIntegerTransverse W bW b hb β)

theorem recoveredMixedCoordinates_add (y y' : EuclideanSpace ℝ D) (β β' : D → ℤ) :
    recoveredMixedCoordinates W bW b hb o (y + y') (β + β') =
      recoveredMixedCoordinates W bW b hb o y β +
        recoveredMixedCoordinates W bW b hb o y' β' := by
  simp only [recoveredMixedCoordinates, map_add, Prod.fst_add, Prod.mk_add_mk]

theorem recoveredMixedCoordinates_zsmul (q : ℤ) (y : EuclideanSpace ℝ D) (β : D → ℤ) :
    recoveredMixedCoordinates W bW b hb o (q • y) (q • β) =
      q • recoveredMixedCoordinates W bW b hb o y β := by
  simp only [recoveredMixedCoordinates, map_zsmul, Prod.smul_fst, Prod.smul_mk]

theorem recoveredMixedCoordinates_add_retained (y : EuclideanSpace ℝ D)
    (β ℓ : D → ℤ) (q : ℤ) (hℓ : (standardEuclideanPoint D ℓ).val ∈ W) :
    recoveredMixedCoordinates W bW b hb o y (β + q • ℓ) =
      recoveredMixedCoordinates W bW b hb o y β := by
  unfold recoveredMixedCoordinates
  rw [recoveredIntegerTransverse_add_retained W bW b hb β ℓ q hℓ]

theorem recoveredMixedCoordinates_real (y : EuclideanSpace ℝ D) (β : D → ℤ)
    (hy : y + (standardEuclideanPoint D β).val ∈ W) :
    mixedRealCoordinates W b o y =
      ((recoveredMixedCoordinates W bW b hb o y β).1,
        fun i => ((recoveredMixedCoordinates W bW b hb o y β).2 i : ℝ) /
          basisAxisScale b i) := by
  refine Prod.ext (by rfl) ?_
  have hp := W.orthogonalProjectionOnto_orthogonal_apply_eq_zero hy
  rw [map_add, recoveredIntegerTransverse_projection W bW b hb β] at hp
  have hp' := eq_of_sub_eq_zero (show Wᗮ.orthogonalProjectionOnto y -
      b.equivFun.symm (fun i => (recoveredIntegerTransverse W bW b hb β i : ℝ)) = 0 by
    simpa only [sub_eq_add_neg] using hp)
  funext i
  change (normalizedOrthogonalChart W b y).2 i = _
  rw [normalizedOrthogonalChart_apply, hp', LinearEquiv.apply_symm_apply]
  rfl

theorem recoveredMixedCoordinates_point (y : EuclideanSpace ℝ D) (β : D → ℤ)
    (hy : y + (standardEuclideanPoint D β).val ∈ W) :
    normalizedLatticePoint W b
      (orthonormalMixedChart o (recoveredMixedCoordinates W bW b hb o y β)) = y := by
  rw [← mixedRealPoint_integer]
  rw [← recoveredMixedCoordinates_real W bW b hb o y β hy]
  exact mixedRealPoint_coordinates W b o y

theorem recoveredMixedCoordinates_deck (y : EuclideanSpace ℝ D) (β : D → ℤ)
    (hy : y + (standardEuclideanPoint D β).val ∈ W) :
    normalizedLatticeRepresentative W b hb
        (orthonormalMixedChart o (recoveredMixedCoordinates W bW b hb o y β)) +
        (bW.equivFun.symm (recoveredIntegerDeck W bW b hb β)).val =
      ⟨y + (standardEuclideanPoint D β).val, hy⟩ := by
  apply Subtype.ext
  rw [normalizedDeckPoint_identity,
    recoveredMixedCoordinates_point W bW b hb o y β hy]
  congr 3
  apply (standardLatticeCoordinates W bW b hb).injective
  rw [latticeDeckInteger_coordinates]
  funext i
  cases i <;> rfl

end Erdos3

end

section

namespace Erdos3

open Module Submodule

theorem recoveredIntegerLift_linear_residue {T : Type*} {d a : ℕ}
    (f : (Fin d → ℤ) →ₗ[ℤ] (T → ℤ))
    (M : Fin d → Fin a → ℤ) (N : ℕ) [NeZero N]
    (hM : ∀ i j, (N : ℤ) ∣ M i j) (β : Fin d → ℤ) (k : Fin a → ℤ) :
    integerResidueMap T N (f (recoveredIntegerLift M β k)) =
      integerResidueMap T N (f β) := by
  obtain ⟨A, _, hA⟩ := exists_bounded_integerMap_residue_matrix f N
  rw [hA, hA]
  congr 1
  exact recoveredIntegerLift_residue M N hM β k

variable {m d a : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]

def layerIntegerRestriction (e : Fin d ≃ Sigma J) (j : Fin m) :
    (Fin d → ℤ) →ₗ[ℤ] (J j → ℤ) where
  toFun β i := β (e.symm ⟨j, i⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def recoveredLayeredIntegerLift (e : Fin d ≃ Sigma J)
    (M : Fin d → Fin a → ℤ) (β : Sigma J → ℤ) (k : Fin a → ℤ) : Sigma J → ℤ :=
  fun i => recoveredIntegerLift M (fun i => β (e i)) k (e.symm i)

variable {E : Fin m → Type*} [∀ j, Fintype (E j)] {n : Fin m → ℕ}
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))

theorem recoveredIntegerTransverse_layer_matrix
    (e : Fin d ≃ Sigma J) (M : Fin d → Fin a → ℤ)
    (hcol : ∀ j t, (standardEuclideanPoint (J j)
      (fun i => M (e.symm ⟨j, i⟩) t)).val ∈ euclideanSubspace (U j))
    (β : Sigma J → ℤ) (k : Fin a → ℤ) (j : Fin m) :
    recoveredIntegerTransverse (euclideanSubspace (U j)) (bW j) (b j) (hb j)
        (fun i => recoveredLayeredIntegerLift e M β k ⟨j, i⟩) =
      recoveredIntegerTransverse (euclideanSubspace (U j)) (bW j) (b j) (hb j)
        (fun i => β ⟨j, i⟩) := by
  let π : (Fin d → ℤ) →+ (Fin (n j) → ℤ) :=
    (recoveredIntegerTransverse (euclideanSubspace (U j)) (bW j) (b j) (hb j)).toAddMonoidHom.comp
      (layerIntegerRestriction e j).toAddMonoidHom
  have hπ (t : Fin a) : π (fun i => M i t) = 0 :=
    recoveredIntegerTransverse_of_mem (euclideanSubspace (U j)) (bW j) (b j) (hb j)
      (fun i => M (e.symm ⟨j, i⟩) t) (hcol j t)
  have h := recoveredIntegerLift_projection M π hπ (fun i => β (e i)) k
  simpa only [π, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
    layerIntegerRestriction, LinearMap.coe_mk, AddHom.coe_mk, Equiv.apply_symm_apply,
    recoveredLayeredIntegerLift] using h

theorem standardLatticeCoordinates_layer_matrix_residue
    (e : Fin d ≃ Sigma J) (M : Fin d → Fin a → ℤ) (N : ℕ) [NeZero N]
    (hdiv : ∀ i t, (N : ℤ) ∣ M i t)
    (β : Sigma J → ℤ) (k : Fin a → ℤ) (j : Fin m) :
    integerResidueMap (Fin (n j) ⊕ E j) N
        (standardLatticeCoordinates (euclideanSubspace (U j)) (bW j) (b j) (hb j)
          (fun i => recoveredLayeredIntegerLift e M β k ⟨j, i⟩)) =
      integerResidueMap (Fin (n j) ⊕ E j) N
        (standardLatticeCoordinates (euclideanSubspace (U j)) (bW j) (b j) (hb j)
          (fun i => β ⟨j, i⟩)) := by
  let f := (standardLatticeCoordinates (euclideanSubspace (U j))
    (bW j) (b j) (hb j)).toLinearMap.comp (layerIntegerRestriction e j)
  have h := recoveredIntegerLift_linear_residue f M N hdiv (fun i => β (e i)) k
  simpa only [f, LinearMap.comp_apply, LinearEquiv.coe_coe,
    layerIntegerRestriction, LinearMap.coe_mk, AddHom.coe_mk, Equiv.apply_symm_apply,
    recoveredLayeredIntegerLift] using h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.ActualMarkedSlowKernelCells
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped NNReal

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem exists_bounded_subgroup_net
    (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ) {H : ℕ}
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (K : Subgroup (NilpotentLieBCHGroup L s hnil))
    (B : ℝ≥0) (hB : 1 ≤ B) {N : ℕ} (hN : 0 < N) :
    let := rightMetricSpace (hnil := hnil) e
    ∃ center : (ι → Fin (N + 1)) → NilpotentLieBCHGroup L s hnil,
      (∀ j, center j ∈ K) ∧
      (∀ j i, |e.repr (center j).coord i| ≤ B) ∧
      ∀ g : NilpotentLieBCHGroup L s hnil, g ∈ K →
        (∀ i, |e.repr g.coord i| ≤ B) →
        ∃ j, dist g (center j) ≤
          bchBoxMetricConstant s (Fintype.card ι) H B * (4 * B / N) := by
  classical
  let := rightMetricSpace (hnil := hnil) e
  let Ω := {g : NilpotentLieBCHGroup L s hnil //
    g ∈ K ∧ ∀ i, |e.repr g.coord i| ≤ B}
  have hBr : (1 : ℝ) ≤ B := hB
  let : Nonempty Ω := ⟨⟨1, K.one_mem, by simp⟩⟩
  obtain ⟨code, rep, hrep⟩ := exists_uniform_parameter_net
    (fun g : Ω => e.equivFun g.val.coord) (by positivity : (0 : ℝ) < B)
    (fun g i => g.property.2 i) hN
  refine ⟨fun j => (rep j).val, fun j => (rep j).property.1,
    fun j i => (rep j).property.2 i, ?_⟩
  intro g hg hgb
  let x : Ω := ⟨g, hg, hgb⟩
  refine ⟨code x, ?_⟩
  apply dist_le_bchBoxMetricConstant e c hstructure hc B hB (by positivity)
    g (rep (code x)).val hgb (rep (code x)).property.2
  intro i
  exact (show |e.repr g.coord i - e.repr (rep (code x)).val.coord i| ≤
      dist (e.equivFun x.val.coord) (e.equivFun (rep (code x)).val.coord) from
    by simpa only [Real.dist_eq, Basis.equivFun_apply, x] using
      dist_le_pi_dist (e.equivFun x.val.coord)
        (e.equivFun (rep (code x)).val.coord) i).trans (hrep x)

theorem exists_bounded_kernel_net {G : Type*} [Group G]
    (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ) {H : ℕ}
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (π : NilpotentLieBCHGroup L s hnil →* G)
    (B : ℝ≥0) (hB : 1 ≤ B) {N : ℕ} (hN : 0 < N) :
    let := rightMetricSpace (hnil := hnil) e
    ∃ center : (ι → Fin (N + 1)) → NilpotentLieBCHGroup L s hnil,
      (∀ j, π (center j) = 1) ∧
      (∀ j i, |e.repr (center j).coord i| ≤ B) ∧
      ∀ g : NilpotentLieBCHGroup L s hnil, π g = 1 →
        (∀ i, |e.repr g.coord i| ≤ B) →
        ∃ j, dist g (center j) ≤
          bchBoxMetricConstant s (Fintype.card ι) H B * (4 * B / N) := by
  exact exists_bounded_subgroup_net e c hstructure hc π.ker B hB hN

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped NNReal

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem exists_bounded_kernel_net_with_budget {G : Type*} [Group G]
    (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ) {H : ℕ}
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (π : NilpotentLieBCHGroup L s hnil →* G)
    (B : ℝ≥0) (hB : 1 ≤ B) {ε p : ℝ} (hε : 0 < ε) (hp : 0 ≤ p)
    (hd : (Fintype.card ι : ℝ) ≤ p) (hBp : (B : ℝ) ≤ Real.exp p)
    (hK : (bchBoxMetricConstant s (Fintype.card ι) H B : ℝ) ≤ Real.exp p)
    (hεinv : 1 / ε ≤ Real.exp p) :
    letI := rightMetricSpace (hnil := hnil) e
    ∃ N : ℕ, 0 < N ∧
      (Fintype.card (ι → Fin (N + 1)) : ℝ) ≤
        Real.exp ((p + 1) * (3 * (p + 1) + 4)) ∧
      ∃ center : (ι → Fin (N + 1)) → NilpotentLieBCHGroup L s hnil,
        (∀ j, π (center j) = 1) ∧
        (∀ j i, |e.repr (center j).coord i| ≤ B) ∧
        ∀ g : NilpotentLieBCHGroup L s hnil, π g = 1 →
          (∀ i, |e.repr g.coord i| ≤ B) →
          ∃ j, dist g (center j) ≤ ε := by
  classical
  let := rightMetricSpace (hnil := hnil) e
  let K := bchBoxMetricConstant s (Fintype.card ι) H B
  let N := boxCoverMeshCount (2 * B) K ε
  have hN : 0 < N := boxCoverMeshCount_pos _ _ _
  have hexp : Real.exp p ≤ Real.exp (p + 1) := Real.exp_le_exp.mpr (by linarith)
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hBp' : 2 * (B : ℝ) ≤ Real.exp (p + 1) := by
    rw [Real.exp_add]
    exact (mul_le_mul_of_nonneg_left hBp (by norm_num)).trans
      (by nlinarith [Real.exp_pos p])
  have hcard := boxCoverCount_dimension_bound (Fintype.card ι) K
    (by positivity : 0 ≤ 2 * (B : ℝ)) hε (by linarith : 0 ≤ p + 1)
    (by linarith : (Fintype.card ι : ℝ) ≤ p + 1) hBp' (hK.trans hexp)
    (hεinv.trans hexp)
  obtain ⟨center, hmark, hbound, hnet⟩ :=
    exists_bounded_kernel_net e c hstructure hc π B hB hN
  refine ⟨N, hN, ?_, center, hmark, hbound, ?_⟩
  · simpa only [Fintype.card_fun, Fintype.card_fin] using hcard
  · intro g hg hgb
    obtain ⟨j, hj⟩ := hnet g hg hgb
    refine ⟨j, hj.trans ?_⟩
    have hm := boxCoverMeshCount_error (B := 2 * (B : ℝ)) K hε
    dsimp only [N, K] at *
    simpa only [show (2 : ℝ) * (2 * B) = 4 * B by ring] using hm

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3
open scoped NNReal

theorem exists_slow_kernel_net_geometry_budget (s r : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (d n H : ℕ) (p A : ℝ),
      0 ≤ p → (d : ℝ) ≤ p → (n : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      0 ≤ A → A ≤ Real.exp ((p + 2) ^ r) →
      ∃ B : ℝ≥0, 1 ≤ B ∧
        ((s : ℝ) + 1) * ((n : ℝ) + 1) ^ s * A ≤ B ∧
        (B : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        (bchBoxMetricConstant s d H B : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        (bchBoxMetricConstant s d H B : ℝ) *
          (((s : ℝ) + 1) * ((n : ℝ) + 1) ^ s * A * n * s) ≤
            Real.exp ((p + C) ^ C) := by
  let X : Polynomial ℕ := Polynomial.X
  let P := Polynomial.C s * (X + 1) + (X + 2) ^ r
  obtain ⟨a, _, hP⟩ := exists_natPolynomial_eval_budget P
  obtain ⟨b, _, hbox⟩ := exists_bchBoxMetricConstant_exp_bound s a
  let Q := (X + Polynomial.C a + Polynomial.C b) ^ b + P + X + Polynomial.C s
  obtain ⟨C, hC, hQ⟩ := exists_natPolynomial_eval_budget Q
  refine ⟨C, hC, ?_⟩
  intro d n H p A hp hd hn hH hA hAp
  let q : ℝ := s * (p + 1) + (p + 2) ^ r
  have hq : 0 ≤ q := by dsimp [q]; positivity
  let B : ℝ≥0 := ⟨Real.exp q, (Real.exp_pos _).le⟩
  have hB : 1 ≤ B := Real.one_le_exp hq
  have hn1 : (n : ℝ) + 1 ≤ Real.exp p := by linarith [Real.add_one_le_exp p]
  have hAM : ((s : ℝ) + 1) * ((n : ℝ) + 1) ^ s * A ≤ Real.exp q := by
    calc
      _ ≤ Real.exp s * (Real.exp p) ^ s * Real.exp ((p + 2) ^ r) :=
        mul_le_mul (mul_le_mul (Real.add_one_le_exp (s : ℝ))
          (pow_le_pow_left₀ (by positivity) hn1 _) (by positivity) (Real.exp_pos _).le)
          hAp hA (by positivity)
      _ = _ := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1
        dsimp [q]
        ring
  have hpA : p ≤ p + a := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hBa : (B : ℝ) ≤ Real.exp (((p + a) + 2) ^ a) := by
    apply Real.exp_le_exp.mpr
    have h' : q ≤ (p + a) ^ a := by simpa [P, X, q, Polynomial.eval₂_pow] using hP p hp
    exact h'.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have hBC : (bchBoxMetricConstant s d H B : ℝ) ≤ Real.exp ((p + a + b) ^ b) :=
    hbox d H B (p + a) (hp.trans hpA) (hd.trans hpA)
      (hH.trans (Real.exp_le_exp.mpr hpA)) hBa
  have hfinal : (p + a + b) ^ b + q + p + s ≤ (p + C) ^ C := by
    simpa [Q, P, X, q, Polynomial.eval₂_pow] using hQ p hp
  have hbase : 0 ≤ (p + a + b) ^ b := by positivity
  have hnexp : (n : ℝ) ≤ Real.exp p := by linarith [Real.add_one_le_exp p]
  have hsexp : (s : ℝ) ≤ Real.exp s := by linarith [Real.add_one_le_exp (s : ℝ)]
  refine ⟨B, hB, hAM, Real.exp_le_exp.mpr (by linarith),
    hBC.trans (Real.exp_le_exp.mpr (by linarith)), ?_⟩
  calc
    _ ≤ Real.exp ((p + a + b) ^ b) * (Real.exp q * Real.exp p * Real.exp s) := by
      apply mul_le_mul hBC
        (mul_le_mul (mul_le_mul hAM hnexp (Nat.cast_nonneg _) (Real.exp_pos _).le)
          hsexp (Nat.cast_nonneg _) (by positivity))
        (by positivity) (Real.exp_pos _).le
    _ = Real.exp (((p + a + b) ^ b) + q + p + s) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr hfinal

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

variable {σ ι L G : Type*} [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] [_root_.Group G] {s : ℕ}

theorem exists_slow_kernel_freezing_net
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (w : σ → ℕ)
    (hw : ∀ i, 0 < w i) (π : F.realification.Group →* G)
    (H : ℕ) (hc : ∀ i j k, RationalHeightLE (lieStructureConstants b i j k) H)
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) {A : ℝ} (hA : 0 ≤ A)
    (B : ℝ≥0) (hB : 1 ≤ B)
    (hAB : ((s : ℝ) + 1) * ((Fintype.card σ : ℝ) + 1) ^ s * A ≤ B)
    {N : ℕ} (hN : 0 < N) :
    letI := rightMetricSpace (hnil := F.realification.lowerCentralSeries_eq_bot) (b.baseChange ℝ)
    ∃ center : (ι → Fin (N + 1)) → F.realification.Group,
      (∀ j, π (center j) = 1) ∧
      (∀ j i, |(b.baseChange ℝ).repr (center j).coord i| ≤ B) ∧
      ∀ g : (F.realification.adaptedPolynomialFiltration w).Group,
        F.PolynomialSlowBound b w T A g →
        (∀ z, π (F.adaptedPolynomialRealValueHom w z g) = 1) →
        ∀ z : σ → ℝ, (∀ i, |z i| ≤ T i) →
          ∃ j, ∀ (v : σ → ℝ) (δ : ℝ), 0 ≤ δ →
            (∀ i, |v i| ≤ T i) → (∀ i, |v i - z i| ≤ T i * δ) →
            dist (F.adaptedPolynomialRealValueHom w v g) (center j) ≤
              bchBoxMetricConstant s (Fintype.card ι) H B *
                ((((s : ℝ) + 1) * ((Fintype.card σ : ℝ) + 1) ^ s * A *
                  Fintype.card σ * s) * δ + 4 * B / N) := by
  let := rightMetricSpace (hnil := F.realification.lowerCentralSeries_eq_bot) (b.baseChange ℝ)
  obtain ⟨center, hmark, hbound, hnet⟩ := exists_bounded_kernel_net
    (b.baseChange ℝ) (lieStructureConstants b)
    (fun i j k => (realLieBasis_structure b i j k).symm) hc π B hB hN
  refine ⟨center, hmark, hbound, ?_⟩
  intro g hg hker z hz
  obtain ⟨j, hj⟩ := hnet (F.adaptedPolynomialRealValueHom w z g) (hker z)
    (fun i => (F.polynomialSlowBound_value b w hw T hT hA g hg z hz i).trans hAB)
  refine ⟨j, ?_⟩
  intro v δ hδ hv hvz
  have hmove := F.polynomialSlowBound_dist_le b w hw H hc T hT hA hδ B hB hAB
    g hg v z hv hz hvz
  calc
    _ ≤ dist (F.adaptedPolynomialRealValueHom w v g)
          (F.adaptedPolynomialRealValueHom w z g) +
        dist (F.adaptedPolynomialRealValueHom w z g) (center j) := dist_triangle _ _ _
    _ ≤ _ := by nlinarith [hmove, hj]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

variable {σ ι L G : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]
  [LieRing L] [LieAlgebra ℚ L]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] [_root_.Group G] {s : ℕ}

theorem exists_slow_kernel_cells
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (w : σ → ℕ)
    (hw : ∀ i, 0 < w i) (π : F.realification.Group →* G)
    (H : ℕ) (hc : ∀ i j k, RationalHeightLE (lieStructureConstants b i j k) H)
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) {A : ℝ} (hA : 0 ≤ A)
    (B : ℝ≥0) (hB : 1 ≤ B)
    (hAB : ((s : ℝ) + 1) * ((Fintype.card σ : ℝ) + 1) ^ s * A ≤ B)
    {ε p : ℝ} (hε : 0 < ε) (hp : 0 ≤ p)
    (hd : (Fintype.card ι : ℝ) ≤ p) (hn : (Fintype.card σ : ℝ) ≤ p)
    (hBp : (B : ℝ) ≤ Real.exp p)
    (hK : (bchBoxMetricConstant s (Fintype.card ι) H B : ℝ) ≤ Real.exp p)
    (hmove : (bchBoxMetricConstant s (Fintype.card ι) H B : ℝ) *
      (((s : ℝ) + 1) * ((Fintype.card σ : ℝ) + 1) ^ s * A * Fintype.card σ * s) ≤
        Real.exp p)
    (hεinv : 1 / ε ≤ Real.exp p) :
    letI := rightMetricSpace (hnil := F.realification.lowerCentralSeries_eq_bot) (b.baseChange ℝ)
    ∃ N M : ℕ, 0 < N ∧ 0 < M ∧
      (Fintype.card (ι → Fin (N + 1)) : ℝ) ≤ Real.exp ((p + 2) * (3 * (p + 2) + 4)) ∧
      (Fintype.card (σ → Fin (M + 1)) : ℝ) ≤ Real.exp ((p + 1) * (3 * (p + 1) + 4)) ∧
      ∃ center : (ι → Fin (N + 1)) → F.realification.Group,
        (∀ j, π (center j) = 1) ∧
        (∀ j i, |(b.baseChange ℝ).repr (center j).coord i| ≤ B) ∧
        ∀ g : (F.realification.adaptedPolynomialFiltration w).Group,
          F.PolynomialSlowBound b w T A g →
          (∀ z, π (F.adaptedPolynomialRealValueHom w z g) = 1) →
          ∃ label : (σ → Fin (M + 1)) → (ι → Fin (N + 1)),
            ∀ j (v : σ → ℝ), (∀ i, |v i| ≤ T i) →
              (∀ i, |v i - normalizedRealBoxGrid T M j i| ≤ T i * (2 / M)) →
              dist (F.adaptedPolynomialRealValueHom w v g) (center (label j)) ≤ ε := by
  classical
  let := rightMetricSpace (hnil := F.realification.lowerCentralSeries_eq_bot) (b.baseChange ℝ)
  have hhalf : 0 < ε / 2 := by positivity
  have hexp : Real.exp p ≤ Real.exp (p + 1) := Real.exp_le_exp.mpr (by linarith)
  have hinv : 1 / (ε / 2) ≤ Real.exp (p + 1) := by
    have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      _ = 2 * (1 / ε) := by ring
      _ ≤ 2 * Real.exp p := mul_le_mul_of_nonneg_left hεinv (by norm_num)
      _ ≤ Real.exp 1 * Real.exp p := mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add, add_comm]
  obtain ⟨N, hN, hNcard, center, hmark, hbound, hnet⟩ :=
    exists_bounded_kernel_net_with_budget (b.baseChange ℝ) (lieStructureConstants b)
      (fun i j k => (realLieBasis_structure b i j k).symm) hc π B hB hhalf
      (by linarith : 0 ≤ p + 1) (by linarith : (Fintype.card ι : ℝ) ≤ p + 1)
      (hBp.trans hexp) (hK.trans hexp) hinv
  let K : ℝ≥0 := ⟨(bchBoxMetricConstant s (Fintype.card ι) H B : ℝ) *
    (((s : ℝ) + 1) * ((Fintype.card σ : ℝ) + 1) ^ s * A * Fintype.card σ * s),
      by positivity⟩
  let M := boxCoverMeshCount 1 K (ε / 2)
  have hM : 0 < M := boxCoverMeshCount_pos _ _ _
  have hMcard := boxCoverCount_dimension_bound (Fintype.card σ) K
    (by norm_num : (0 : ℝ) ≤ 1) hhalf (by linarith : 0 ≤ p + 1)
    (by linarith : (Fintype.card σ : ℝ) ≤ p + 1)
    (Real.one_le_exp (by linarith)) (hmove.trans hexp) hinv
  refine ⟨N, M, hN, hM, ?_, ?_, center, hmark, hbound, ?_⟩
  · simpa only [add_assoc, one_add_one_eq_two] using hNcard
  · simpa only [Fintype.card_fun, Fintype.card_fin] using hMcard
  · intro g hg hker
    have hz (j : σ → Fin (M + 1)) (i : σ) :
        |normalizedRealBoxGrid T M j i| ≤ T i := normalizedRealBoxGrid_bound T hT hM j i
    choose label hlabel using fun j : σ → Fin (M + 1) =>
      hnet (F.adaptedPolynomialRealValueHom w (normalizedRealBoxGrid T M j) g)
        (hker _) (fun i =>
          (F.polynomialSlowBound_value b w hw T hT hA g hg _ (hz j) i).trans hAB)
    refine ⟨label, ?_⟩
    intro j v hv hvz
    have hm := F.polynomialSlowBound_dist_le b w hw H hc T hT hA
      (by positivity : (0 : ℝ) ≤ 2 / M) B hB hAB g hg v
      (normalizedRealBoxGrid T M j) hv (hz j) hvz
    have herr : dist (F.adaptedPolynomialRealValueHom w v g)
        (F.adaptedPolynomialRealValueHom w (normalizedRealBoxGrid T M j) g) ≤ ε / 2 := by
      apply hm.trans
      have he := boxCoverMeshCount_error (B := (1 : ℝ)) K hhalf
      change (K : ℝ) * (2 / (M : ℝ)) ≤ ε / 2
      simpa only [mul_one] using he
    calc
      _ ≤ dist (F.adaptedPolynomialRealValueHom w v g)
          (F.adaptedPolynomialRealValueHom w (normalizedRealBoxGrid T M j) g) +
        dist (F.adaptedPolynomialRealValueHom w (normalizedRealBoxGrid T M j) g)
          (center (label j)) := dist_triangle _ _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add herr (hlabel j)
      _ = ε := by ring

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration
open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

theorem exists_uniform_slow_kernel_cells (s r : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ ι L G : Type*}
      [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]
      [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] [_root_.Group G]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (w : σ → ℕ),
      (∀ i, 0 < w i) → ∀ (π : F.realification.Group →* G) (H : ℕ) (p : ℝ),
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (lieStructureConstants b i j k) H) →
      ∀ T : σ → ℝ, (∀ i, 0 < T i) →
      letI := rightMetricSpace (hnil := F.realification.lowerCentralSeries_eq_bot) (b.baseChange ℝ)
      ∃ N M : ℕ, 0 < N ∧ 0 < M ∧
        (Fintype.card (ι → Fin (N + 1)) : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        (Fintype.card (σ → Fin (M + 1)) : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ center : (ι → Fin (N + 1)) → F.realification.Group,
          (∀ j, π (center j) = 1) ∧
          (∀ j i, |(b.baseChange ℝ).repr (center j).coord i| ≤ Real.exp ((p + C) ^ C)) ∧
          ∀ g : (F.realification.adaptedPolynomialFiltration w).Group,
            F.PolynomialSlowBound b w T (Real.exp ((p + 2) ^ r)) g →
            (∀ z, π (F.adaptedPolynomialRealValueHom w z g) = 1) →
            ∃ label : (σ → Fin (M + 1)) → (ι → Fin (N + 1)),
              ∀ j (v : σ → ℝ), (∀ i, |v i| ≤ T i) →
                (∀ i, |v i - normalizedRealBoxGrid T M j i| ≤ T i * (2 / M)) →
                dist (F.adaptedPolynomialRealValueHom w v g) (center (label j)) ≤
                  Real.exp (-((p + 2) ^ r)) := by
  obtain ⟨a, ha, hgeometry⟩ := exists_slow_kernel_net_geometry_budget s r
  let X : Polynomial ℕ := Polynomial.X
  let Q := X + (X + Polynomial.C a) ^ a + (X + 2) ^ r
  let P := Q + (Q + 2) * (3 * (Q + 2) + 4)
  obtain ⟨C, hC, hP⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro σ ι L G _ _ _ _ _ _ _ _ _ _ _ F b w hw π H p hp hd hn hH hc T hT
  let := rightMetricSpace (hnil := F.realification.lowerCentralSeries_eq_bot) (b.baseChange ℝ)
  obtain ⟨B, hB, hAB, hBcap, hK, hmove⟩ := hgeometry
    (Fintype.card ι) (Fintype.card σ) H p (Real.exp ((p + 2) ^ r))
    hp hd hn hH (Real.exp_nonneg _) le_rfl
  let q : ℝ := p + (p + a) ^ a + (p + 2) ^ r
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have ha0 : 0 ≤ (p + a) ^ a := by positivity
  have hr0 : 0 ≤ (p + 2) ^ r := by positivity
  have hpq : p ≤ q := by dsimp [q]; linarith
  have haq : (p + a) ^ a ≤ q := by dsimp [q]; linarith
  have hrq : (p + 2) ^ r ≤ q := by dsimp [q]; linarith
  have hinv : 1 / Real.exp (-((p + 2) ^ r)) ≤ Real.exp q := by
    rw [Real.exp_neg]
    simpa only [one_div, inv_inv] using Real.exp_le_exp.mpr hrq
  obtain ⟨N, M, hN, hM, hNcard, hMcard, center, hmark, hbound, hfreeze⟩ :=
    F.exists_slow_kernel_cells b w hw π H hc T hT (Real.exp_nonneg _) B hB hAB
      (Real.exp_pos _) hq (hd.trans hpq) (hn.trans hpq)
      (hBcap.trans (Real.exp_le_exp.mpr haq))
      (hK.trans (Real.exp_le_exp.mpr haq))
      (hmove.trans (Real.exp_le_exp.mpr haq)) hinv
  have hbudget : q + (q + 2) * (3 * (q + 2) + 4) ≤ (p + C) ^ C := by
    simpa [P, Q, X, q, Polynomial.eval₂_pow] using hP p hp
  have hcard : (q + 2) * (3 * (q + 2) + 4) ≤ (p + C) ^ C := by linarith
  have hqcap : q ≤ (p + C) ^ C := by
    have : 0 ≤ (q + 2) * (3 * (q + 2) + 4) := by positivity
    linarith
  refine ⟨N, M, hN, hM, hNcard.trans (Real.exp_le_exp.mpr hcard),
    hMcard.trans (Real.exp_le_exp.mpr ?_), center, hmark, ?_, hfreeze⟩
  · exact (show (q + 1) * (3 * (q + 1) + 4) ≤ (q + 2) * (3 * (q + 2) + 4) by
      nlinarith).trans hcard
  · intro j i
    exact (hbound j i).trans (hBcap.trans (Real.exp_le_exp.mpr (haq.trans hqcap)))

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration
open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct NNReal

theorem exists_actual_marked_slow_kernel_cells (s a u : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ ι κ L M : Type*}
      [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι] [Fintype κ]
      [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] {t : ℕ}
      (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
      (b : Basis ι ℚ L) (c : Basis κ ℚ M) (ω : ι → ℕ),
      (∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})) →
      ∀ (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)
        (S : M →ₗ[ℚ] L) (hS : ∀ j, ∀ y ∈ G.layer j, S y ∈ F.layer j),
      Function.RightInverse S φ →
      ∀ (H : ℕ) (p : ℝ), 1 ≤ H → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card κ : ℝ) ≤ p →
      (Fintype.card σ : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (lieStructureConstants b i j k) H) →
      (∀ i j, |(b.repr (S (c j)) i : ℝ)| ≤ Real.exp ((p + 2) ^ a)) →
      ∀ T : σ → ℝ, (∀ i, 0 < T i) →
      letI := rightMetricSpace (hnil := F.realification.lowerCentralSeries_eq_bot) (b.baseChange ℝ)
      ∃ N Q : ℕ, 0 < N ∧ 0 < Q ∧
        (Fintype.card (ι → Fin (N + 1)) : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        (Fintype.card (σ → Fin (Q + 1)) : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ center : (ι → Fin (N + 1)) → F.realification.Group,
          (∀ j, realificationMap (hnil := F.lowerCentralSeries_eq_bot)
            (hM := G.lowerCentralSeries_eq_bot) φ (center j) = 1) ∧
          (∀ j i, |(b.baseChange ℝ).repr (center j).coord i| ≤ Real.exp ((p + C) ^ C)) ∧
          ∀ (E : (F.realification.adaptedPolynomialFiltration w).Group)
            (EF : (G.realification.adaptedPolynomialFiltration w).Group),
            F.PolynomialSlowBound b w T (Real.exp ((p + 2) ^ a)) E →
            G.PolynomialSlowBound c w T (Real.exp ((p + 2) ^ a)) EF →
            F.realPolynomialGroupMap G φ hφ w E = EF →
            ∃ label : (σ → Fin (Q + 1)) → (ι → Fin (N + 1)),
              ∀ j (v : σ → ℝ), (∀ i, |v i| ≤ T i) →
                (∀ i, |v i - normalizedRealBoxGrid T Q j i| ≤ T i * (2 / Q)) →
                dist (F.adaptedPolynomialRealValueHom w v
                  (E * (F.filteredRealPolynomialSection G w S hS EF)⁻¹))
                  (center (label j)) ≤ Real.exp (-((p + 2) ^ u)) := by
  obtain ⟨A, hA, hslow⟩ := exists_marked_polynomial_kernel_slow_bound s a
  obtain ⟨B, hB, hnet⟩ := exists_uniform_slow_kernel_cells s (A + u)
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((Polynomial.X + Polynomial.C A + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro σ ι κ L M _ _ _ _ _ _ _ _ _ _ _ _ _ t F G b c ω hF w hw φ hφ S hS
    hsection H p hH hp hι hκ hσ hHp hc hSbound T hT
  let := rightMetricSpace (hnil := F.realification.lowerCentralSeries_eq_bot) (b.baseChange ℝ)
  let π := realificationMap (hnil := F.lowerCentralSeries_eq_bot)
    (hM := G.lowerCentralSeries_eq_bot) φ
  have hpA : p ≤ p + A := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hpA0 : 0 ≤ p + A := hp.trans hpA
  obtain ⟨N, Q, hN, hQ, hNcard, hQcard, center, hmark, hcap, hfreeze⟩ :=
    hnet F b w hw π H (p + A) hpA0 (hι.trans hpA) (hσ.trans hpA)
      (hHp.trans (Real.exp_le_exp.mpr hpA)) hc T hT
  have hcost : (p + A + B) ^ B ≤ (p + C) ^ C := by
    simpa [Polynomial.eval₂_pow] using hbudget p hp
  refine ⟨N, Q, hN, hQ, hNcard.trans (Real.exp_le_exp.mpr hcost),
    hQcard.trans (Real.exp_le_exp.mpr hcost), center, hmark,
    fun j i => (hcap j i).trans (Real.exp_le_exp.mpr hcost), ?_⟩
  intro E EF hE hEF hproj
  have hKE := (hslow F G b c ω hF w hw H p hH hp hι hκ hσ hHp hc S hS
    (by simpa only [scalarExtension_basis_coordinates] using hSbound) T hT E EF hE hEF).1
  have hbound : (p + A) ^ A ≤ (p + A + 2) ^ (A + u) :=
    (pow_le_pow_left₀ hpA0 (by linarith : p + A ≤ p + A + 2) A).trans
      (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ p + A + 2) (by omega))
  have hKEslow := F.polynomialSlowBound_mono b w T hT
    (Real.exp_le_exp.mpr hbound) _ hKE
  have hmap : F.realPolynomialGroupMap G φ hφ w
      (E * (F.filteredRealPolynomialSection G w S hS EF)⁻¹) = 1 := by
    rw [map_mul, map_inv, hproj,
      F.realPolynomialGroupMap_filteredSection G w φ hφ S hS hsection EF, mul_inv_cancel]
  have hker (v : σ → ℝ) : π (F.adaptedPolynomialRealValueHom w v
      (E * (F.filteredRealPolynomialSection G w S hS EF)⁻¹)) = 1 := by
    rw [← F.realPolynomialGroupMap_value G φ hφ w, hmap, map_one]
  obtain ⟨label, hlabel⟩ := hfreeze _ hKEslow hker
  refine ⟨label, ?_⟩
  intro j v hv hvj
  apply (hlabel j v hv hvj).trans
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  exact (pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ p + 2)
    (by linarith : p + 2 ≤ p + A + 2) u).trans
      (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ p + A + 2) (by omega))

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RelativePatchRecoveredEndpoint
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal

theorem relativePatchSliceConclusion_of_recovered_patch
    {X : Type*} [Fintype X] [DecidableEq X] {s d rankBound : ℕ}
    (N : X → ℕ) (f : (X → ℤ) → ℝ) (target cost gain : ℝ)
    (A : PolynomialPatch X s d) (lip : ℝ≥0)
    (hrank : d ≤ rankBound) (hcost : 0 ≤ cost)
    (hlip : A.kernel.lip ≤ lip)
    (hbudget : (d : ℝ) + Real.log (1 + (lip : ℝ)) ≤ cost)
    (hgain : Real.exp (-cost) ≤ gain)
    (hscore : gain ≤
      (𝔼 x : ↥(integerBox N), (f x.val - target) * A.value (fun i => (x.val i : ℝ)))) :
    RelativePatchSliceConclusion s N f target rankBound cost := by
  have hcomplexity : relativePatchComplexity A ≤ cost := by
    apply le_trans _ hbudget
    unfold relativePatchComplexity
    apply add_le_add le_rfl
    apply Real.log_le_log (by positivity)
    exact add_le_add le_rfl (show (A.kernel.lip : ℝ) ≤ lip from hlip)
  exact (relativePatchSliceConclusion_of_subtypeScore N f target cost A hcost
    hcomplexity (hgain.trans hscore)).mono hrank le_rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RelativePatchWeightDescent
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_monotone_lowest_weight_prefix {d : ℕ} (w : Fin d → ℕ)
    (hmono : Monotone w) (hd : 0 < d) :
    ∃ D : ℕ, 0 < D ∧ D ≤ d ∧
      (∀ i : Fin d, i.val < D → w i = w ⟨0, hd⟩) ∧
      (∀ i : Fin d, D ≤ i.val → w ⟨0, hd⟩ < w i) := by
  classical
  let above := fun D : ℕ => D ≤ d ∧ ∀ i : Fin d, D ≤ i.val → w ⟨0, hd⟩ < w i
  have hex : ∃ D, above D := ⟨d, le_rfl, fun i hi => False.elim (by omega)⟩
  let D := Nat.find hex
  have hD : above D := Nat.find_spec hex
  have hpos : 0 < D := by
    by_contra hn
    have hzero : D = 0 := by omega
    have hh := hD.2 ⟨0, hd⟩ (by omega)
    exact (lt_irrefl _) hh
  refine ⟨D, hpos, hD.1, ?_, hD.2⟩
  intro i hi
  apply le_antisymm
  · by_contra hn
    have hstrict : w ⟨0, hd⟩ < w i := by omega
    have hcut : above i.val := ⟨i.isLt.le, fun k hk =>
      hstrict.trans_le (hmono (show i ≤ k from hk))⟩
    have hminimal : D ≤ i.val := Nat.find_min' hex hcut
    omega
  · exact hmono (show (⟨0, hd⟩ : Fin d) ≤ i from Nat.zero_le _)

namespace PolynomialPatch

theorem castRank_weight_apply {X : Type*} {s d e : ℕ}
    (A : PolynomialPatch X s d) (h : d = e) (i : Fin e) :
    (A.castRank h).weight i = A.weight (i.cast h.symm) := by
  subst e
  rfl

theorem exists_lowestLayer_prefix {X : Type*} {s d : ℕ}
    (A : PolynomialPatch X s d) (hd : 0 < d) :
    ∃ (D j : ℕ) (hD : D ≤ d), 0 < D ∧ 1 ≤ j ∧ j ≤ s ∧
      (∀ i : Fin D,
        (A.castRank (Nat.add_sub_of_le hD).symm).weight (i.castAdd (d - D)) = j) ∧
      (∀ i : Fin (d - D),
        j < (A.castRank (Nat.add_sub_of_le hD).symm).weight (i.natAdd D)) ∧
      Nonempty ((A.castRank (Nat.add_sub_of_le hD).symm).LowestLayerModel (D := D) (E := d - D) j) := by
  obtain ⟨D, hDpos, hD, hfirst, hrest⟩ :=
    exists_monotone_lowest_weight_prefix A.weight A.weight_mono hd
  have hprefix (i : Fin D) :
      (A.castRank (Nat.add_sub_of_le hD).symm).weight (i.castAdd (d - D)) = A.weight ⟨0, hd⟩ := by
    rw [castRank_weight_apply]
    exact hfirst _ i.isLt
  refine ⟨D, A.weight ⟨0, hd⟩, hD, hDpos, A.weight_pos _, A.weight_le _, hprefix, ?_, ?_⟩
  · intro i
    rw [castRank_weight_apply]
    exact hrest _ (Nat.le_add_right D i.val)
  · exact nonempty_lowestLayerModel _ (Nat.zero_lt_of_lt (A.weight_pos _)) hprefix

end PolynomialPatch
end Erdos3

end

section

namespace Erdos3
open scoped Classical

theorem relativePatchDistinctWeights_tail {X Y : Type*} {s D E j : ℕ}
    (A : PolynomialPatch X s (D + E)) (B : PolynomialPatch Y s E)
    (hD : 0 < D)
    (hfirst : ∀ i : Fin D, A.weight (i.castAdd E) = j)
    (hrest : ∀ i : Fin E, j < A.weight (i.natAdd D))
    (hB : ∀ i, B.weight i = A.weight (i.natAdd D)) :
    relativePatchDistinctWeights B + 1 = relativePatchDistinctWeights A := by
  have hnot : j ∉ Finset.univ.image B.weight := by
    rintro hj
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hj
    have h := hrest i
    rw [← hB i, hi] at h
    exact (lt_irrefl j) h
  have himage : Finset.univ.image A.weight = insert j (Finset.univ.image B.weight) := by
    ext k
    constructor
    · intro hk
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
      cases i using Fin.addCases with
      | left i => exact Finset.mem_insert.mpr (Or.inl (hfirst i))
      | right i =>
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr
          ⟨i, Finset.mem_univ _, hB i⟩))
    · intro hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact Finset.mem_image.mpr ⟨(⟨0,hD⟩ : Fin D).castAdd E, Finset.mem_univ _, hfirst _⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
        exact Finset.mem_image.mpr ⟨i.natAdd D, Finset.mem_univ _, (hB i).symm⟩
  unfold relativePatchDistinctWeights
  rw [himage, Finset.card_insert_of_notMem hnot]

@[simp] theorem relativePatchDistinctWeights_castRank {X : Type*} {s d e : ℕ}
    (A : PolynomialPatch X s d) (h : d = e) :
    relativePatchDistinctWeights (A.castRank h) = relativePatchDistinctWeights A := by
  subst e
  rfl

@[simp] theorem relativePatchDistinctWeights_coordinateFiber {X : Type*}
    [Fintype X] [DecidableEq X] {s d : ℕ} (A : PolynomialPatch X s d)
    (keep : X → Prop) (fixed : {i // ¬keep i} → ℤ) :
    relativePatchDistinctWeights (A.coordinateFiber keep fixed) = relativePatchDistinctWeights A := rfl

@[simp] theorem relativePatchComplexity_coordinateFiber {X : Type*}
    [Fintype X] [DecidableEq X] {s d : ℕ} (A : PolynomialPatch X s d)
    (keep : X → Prop) (fixed : {i // ¬keep i} → ℤ) :
    relativePatchComplexity (A.coordinateFiber keep fixed) = relativePatchComplexity A := rfl

theorem relativePatchDistinctWeights_tail_le {X Y : Type*} {s D E j stage : ℕ}
    (A : PolynomialPatch X s (D + E)) (B : PolynomialPatch Y s E)
    (hD : 0 < D)
    (hfirst : ∀ i : Fin D, A.weight (i.castAdd E) = j)
    (hrest : ∀ i : Fin E, j < A.weight (i.natAdd D))
    (hB : ∀ i, B.weight i = A.weight (i.natAdd D))
    (hstage : relativePatchDistinctWeights A ≤ stage + 1) :
    relativePatchDistinctWeights B ≤ stage := by
  have h := relativePatchDistinctWeights_tail A B hD hfirst hrest hB
  omega

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.ActualPathCurrentGradeReset
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_actual_path_reset_budget (a cr cs ct : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      let z := (p + cr) ^ cr + (p + 2) ^ a + p + 2
      (p + cr) ^ cr ≤ (p + C) ^ C ∧
        (z + cs) ^ cs ≤ (p + C) ^ C ∧
        (z + ct) ^ ct ≤ (p + C) ^ C := by
  let P : Polynomial ℕ := (Polynomial.X + Polynomial.C cr) ^ cr
  let Z : Polynomial ℕ := P + (Polynomial.X + 2) ^ a + Polynomial.X + 2
  let S : Polynomial ℕ := (Z + Polynomial.C cs) ^ cs
  let T : Polynomial ℕ := (Z + Polynomial.C ct) ^ ct
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (P + S + T)
  refine ⟨C, hC, ?_⟩
  intro p hp
  have hbound := hbudget p hp
  have hP := natPolynomial_eval_nonneg P hp
  have hS := natPolynomial_eval_nonneg S hp
  have hT := natPolynomial_eval_nonneg T hp
  rw [Polynomial.eval₂_add, Polynomial.eval₂_add] at hbound
  have hparts : P.eval₂ (Nat.castRingHom ℝ) p ≤ (p + C) ^ C ∧
      S.eval₂ (Nat.castRingHom ℝ) p ≤ (p + C) ^ C ∧
      T.eval₂ (Nat.castRingHom ℝ) p ≤ (p + C) ^ C :=
    ⟨by linarith, by linarith, by linarith⟩
  simpa only [P, Z, S, T, Polynomial.eval₂_add, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_ofNat,
    Nat.coe_castRingHom, Nat.cast_ofNat] using hparts

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration
open Module VectorPolynomial
open scoped TensorProduct

variable {σ τ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem symbolPointwiseSubalgebra_basisGraded [Fintype τ] [Fintype ι]
    (v : τ → ℕ) (hv : ∀ i, 0 < v i) (U : LieSubalgebra ℚ F.AssociatedGraded) :
    BasisGradedSubmodule (F.polynomialSymbolBasis b ω hF v)
      (fun z => ω z.val.2) (F.symbolPointwiseSubalgebra b ω hF v U).toSubmodule := by
  let : Fintype (SymbolBasisIndex v ω) :=
    symbolBasisIndexFintype v ω s hv (F.adaptedBasis_weight_le_step b ω hF)
  have h := (F.symbolPointwiseSubalgebra_blockInvariant b ω hF v U).graded
    (F.polynomialSymbolBasis b ω hF v) (fun z => z.val.1)
    (F.symbolPointwiseSubalgebra b ω hF v U).toSubmodule (Finsupp.weight v)
  have he : (fun z : SymbolBasisIndex v ω => Finsupp.weight v z.val.1) =
      (fun z => ω z.val.2) := funext (fun z => z.property)
  rw [he] at h
  exact h

theorem exists_restricted_path_common_quotient_splitting
    (w : σ → ℕ) (v : τ → ℕ) (β : σ → MvPolynomial τ ℝ)
    (hβ : ∀ i, (β i).IsWeightedHomogeneous v (w i))
    (U : LieSubalgebra ℚ F.AssociatedGraded) (K : Set (σ → ℝ))
    (hK : ∀ u : τ → ℝ, (fun i => MvPolynomial.eval u (β i)) ∈ K)
    (E Z R : F.RealPolynomialSymbolGroup w) (k : ℕ)
    (hx : ∀ t ∈ K, ∀ j < k,
      F.realSymbolGradeEvaluation b ω hF w j t (E⁻¹ * Z * R⁻¹).coord ∈
        realificationLieSubalgebra U)
    (El Pl Rl : F.RealPolynomialSymbolGroup v)
    (hlocal : El * Pl * Rl = F.realSymbolHomogeneousPullbackHom b ω hF w v β hβ Z) :
    let pull := F.realSymbolHomogeneousPullbackHom b ω hF w v β hβ
    ∃ P₀ : F.RealPolynomialSymbolGroup v,
      F.realSymbolGradeQuotientHom v k P₀ ∈
        (NilpotentLieBCHGroup.realificationSubgroup
          (hnil := F.polynomialSymbol_lowerCentralSeries_eq_bot v)
          (F.symbolPointwiseSubalgebra b ω hF v U)).map (F.realSymbolGradeQuotientHom v k) ∧
      pull E * P₀ * pull R = El * Pl * Rl := by
  let pull := F.realSymbolHomogeneousPullbackHom b ω hF w v β hβ
  refine ⟨(pull E)⁻¹ * pull Z * (pull R)⁻¹,
    F.homogeneousPullback_residual_quotient_mem b ω hF w v β hβ U K hK E Z R k hx, ?_⟩
  rw [hlocal]
  change pull E * ((pull E)⁻¹ * pull Z * (pull R)⁻¹) * pull R = pull Z
  group

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration
open Module VectorPolynomial

theorem exists_symbol_reset_from_restricted_path (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {τ ι κ L : Type*} [Fintype τ] [Fintype ι] [Fintype κ]
      [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (v : τ → ℕ), (∀ i, 0 < v i) →
      ∀ (H l : ℕ) (p : ℝ), 1 ≤ H → 0 < l → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card τ : ℝ) ≤ p → (Fintype.card κ : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      (∀ i j z, RationalHeightLE (b.repr ⁅b i, b j⁆ z) H) →
      ∀ T : τ → ℝ, (∀ i, Real.exp ((p + C) ^ C) ≤ T i) →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
        ∀ (U : LieSubalgebra ℚ F.AssociatedGraded) (vg : κ → F.PolynomialSymbol v),
        Submodule.span ℚ (Set.range vg) = (F.symbolPointwiseSubalgebra b ω hF v U).toSubmodule →
        (∀ i z, RationalHeightLE ((F.polynomialSymbolBasis b ω hF v).repr (vg i) z) H) →
        ∀ {σ : Type*} (w : σ → ℕ) (β : σ → MvPolynomial τ ℝ),
        ∀ hβ : ∀ i, (β i).IsWeightedHomogeneous v (w i),
        ∀ K : Set (σ → ℝ), (∀ u : τ → ℝ, (fun i => MvPolynomial.eval u (β i)) ∈ K) →
        ∀ (E Z R : F.RealPolynomialSymbolGroup w) (k : ℕ), k ≤ s + 1 →
        (∀ t ∈ K, ∀ j < k, F.realSymbolGradeEvaluation b ω hF w j t
          (E⁻¹ * Z * R⁻¹).coord ∈ realificationLieSubalgebra U) →
        let pull := F.realSymbolHomogeneousPullbackHom b ω hF w v β hβ
        ∀ (El Pl Rl : F.RealPolynomialSymbolGroup v),
        El * Pl * Rl = pull Z →
        Pl.coord ∈ realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF v U) →
        F.SymbolSlowBound b ω hF v T (Real.exp ((p + 2) ^ a)) El →
        F.SymbolSlowBound b ω hF v T (Real.exp ((p + 2) ^ a)) (pull E) →
        F.SymbolRationalGrid b ω hF v l Rl → F.SymbolRationalGrid b ω hF v l (pull R) →
        let A := F.truncateRealSymbol b ω hF v k ((pull E)⁻¹ * El)
        let D := F.truncateRealSymbol b ω hF v k (Rl * (pull R)⁻¹)
        (El * A⁻¹) * (A * Pl * D) * (D⁻¹ * Rl) = El * Pl * Rl ∧
          (A * Pl * D).coord ∈ realificationLieSubalgebra
            (F.symbolPointwiseSubalgebra b ω hF v U) ∧
          F.realSymbolGradeQuotientHom v k (El * A⁻¹) = F.realSymbolGradeQuotientHom v k (pull E) ∧
          F.realSymbolGradeQuotientHom v k (D⁻¹ * Rl) = F.realSymbolGradeQuotientHom v k (pull R) ∧
          F.SymbolSlowBound b ω hF v T (Real.exp ((p + C) ^ C)) (El * A⁻¹) ∧
          F.SymbolRationalGrid b ω hF v m (D⁻¹ * Rl) := by
  obtain ⟨C, hC, hreset⟩ := exists_symbol_reset_from_common_quotient s a
  refine ⟨C, hC, ?_⟩
  intro τ ι κ L _ _ _ _ _ F b ω hF v hv H l p hH hl hp hι hτ hκ hHp hlp hb T hT
  obtain ⟨m, hm, hmp, hlm, hresetm⟩ :=
    hreset F b ω hF v hv H l p hH hl hp hι hτ hκ hHp hlp hb T hT
  refine ⟨m, hm, hmp, hlm, ?_⟩
  intro U vg hspan hvg σ w β hβ K hK E Z R k hk hx
  dsimp only
  intro El Pl Rl hlocal hPl hEl hE hRl hR
  obtain ⟨P₀, hP₀, hidentity⟩ := F.exists_restricted_path_common_quotient_splitting
    b ω hF w v β hβ U K hK E Z R k hx El Pl Rl hlocal
  exact hresetm (F.symbolPointwiseSubalgebra b ω hF v U) vg hspan
    (F.symbolPointwiseSubalgebra_basisGraded b ω hF v hv U) hvg k hk El Pl Rl
    (F.realSymbolHomogeneousPullbackHom b ω hF w v β hβ E) P₀
    (F.realSymbolHomogeneousPullbackHom b ω hF w v β hβ R)
    hPl hP₀ (congrArg (F.realSymbolGradeQuotientHom v k) hidentity) hEl hE hRl hR

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration
open Module VectorPolynomial MvPolynomial

variable {σ τ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem exists_actual_path_common_quotient_splitting
    (w : σ → ℕ) (v : τ → ℕ) (β : σ → MvPolynomial τ ℝ)
    (hβ : ∀ i, β i ∈ weightedSupportLE v (w i))
    (U : LieSubalgebra ℚ F.AssociatedGraded) (K : Set (σ → ℝ))
    (hK : ∀ u : τ → ℝ,
      (fun i => MvPolynomial.eval u (weightedHomogeneousComponent v (w i) (β i))) ∈ K)
    (g : (F.realification.adaptedPolynomialFiltration w).Group)
    (E R : F.RealPolynomialSymbolGroup w) (k : ℕ)
    (hx : ∀ t ∈ K, ∀ j < k,
      F.realSymbolGradeEvaluation b ω hF w j t
        (E⁻¹ * F.realPolynomialSymbolHom b ω hF w g * R⁻¹).coord ∈ realificationLieSubalgebra U)
    (El Pl Rl : F.RealPolynomialSymbolGroup v)
    (hlocal : El * Pl * Rl = F.realPolynomialSymbolHom b ω hF v
      (F.weightedAdaptedRealChartHom w v β hβ g)) :
    let pull := F.realSymbolHomogeneousPullbackHom b ω hF w v
      (fun i => weightedHomogeneousComponent v (w i) (β i))
      (fun _i => weightedHomogeneousComponent_isWeightedHomogeneous _ _)
    ∃ P₀ : F.RealPolynomialSymbolGroup v,
      F.realSymbolGradeQuotientHom v k P₀ ∈
        (NilpotentLieBCHGroup.realificationSubgroup
          (hnil := F.polynomialSymbol_lowerCentralSeries_eq_bot v)
          (F.symbolPointwiseSubalgebra b ω hF v U)).map (F.realSymbolGradeQuotientHom v k) ∧
      pull E * P₀ * pull R = El * Pl * Rl := by
  have hactual := F.realPolynomialSymbolHom_weightedAdaptedRealChart b ω hF w v β hβ g
  exact F.exists_restricted_path_common_quotient_splitting b ω hF w v
    (fun i => weightedHomogeneousComponent v (w i) (β i))
    (fun _i => weightedHomogeneousComponent_isWeightedHomogeneous _ _)
    U K hK E (F.realPolynomialSymbolHom b ω hF w g) R k hx El Pl Rl (hlocal.trans hactual)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial MvPolynomial

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom

theorem exists_actual_path_current_grade_reset (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {τ ι κ L : Type*} [Fintype τ] [Fintype ι] [Fintype κ]
      [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (v : τ → ℕ), (∀ i, 0 < v i) →
      ∀ (H l : ℕ) (p : ℝ), 1 ≤ H → 0 < l → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card τ : ℝ) ≤ p → (Fintype.card κ : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      (∀ i j z, RationalHeightLE (b.repr ⁅b i, b j⁆ z) H) →
      ∀ T : τ → ℝ, (∀ i, Real.exp ((p + C) ^ C) ≤ T i) →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
        ∀ (U : LieSubalgebra ℚ F.AssociatedGraded) (vg : κ → F.PolynomialSymbol v),
        Submodule.span ℚ (Set.range vg) = (F.symbolPointwiseSubalgebra b ω hF v U).toSubmodule →
        (∀ i z, RationalHeightLE ((F.polynomialSymbolBasis b ω hF v).repr (vg i) z) H) →
        ∀ {σ : Type*} (w : σ → ℕ) (β : σ → MvPolynomial τ ℝ),
        ∀ hβ : ∀ i, β i ∈ weightedSupportLE v (w i),
        ∀ K : Set (σ → ℝ),
        (∀ u : τ → ℝ,
          (fun i => MvPolynomial.eval u (weightedHomogeneousComponent v (w i) (β i))) ∈ K) →
        ∀ (g : (F.realification.adaptedPolynomialFiltration w).Group)
          (E R : F.RealPolynomialSymbolGroup w) (k : ℕ), k ≤ s + 1 →
        (∀ t ∈ K, ∀ j < k, F.realSymbolGradeEvaluation b ω hF w j t
          (E⁻¹ * F.realPolynomialSymbolHom b ω hF w g * R⁻¹).coord ∈ realificationLieSubalgebra U) →
        let pull := F.realSymbolHomogeneousPullbackHom b ω hF w v
          (fun i => weightedHomogeneousComponent v (w i) (β i))
          (fun _i => weightedHomogeneousComponent_isWeightedHomogeneous _ _)
        ∀ (El Pl Rl : F.RealPolynomialSymbolGroup v),
        El * Pl * Rl = F.realPolynomialSymbolHom b ω hF v
          (F.weightedAdaptedRealChartHom w v β hβ g) →
        Pl.coord ∈ realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF v U) →
        F.SymbolSlowBound b ω hF v T (Real.exp ((p + 2) ^ a)) El →
        F.SymbolSlowBound b ω hF v T (Real.exp ((p + 2) ^ a)) (pull E) →
        F.SymbolRationalGrid b ω hF v l Rl → F.SymbolRationalGrid b ω hF v l (pull R) →
        ∃ E' P' R' : F.RealPolynomialSymbolGroup v,
          E' * P' * R' = F.realPolynomialSymbolHom b ω hF v
            (F.weightedAdaptedRealChartHom w v β hβ g) ∧
          P'.coord ∈ realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF v U) ∧
          F.realSymbolGradeQuotientHom v k (pull E) = F.realSymbolGradeQuotientHom v k E' ∧
          F.realSymbolGradeQuotientHom v k R' = F.realSymbolGradeQuotientHom v k (pull R) ∧
          F.SymbolSlowBound b ω hF v T (Real.exp ((p + C) ^ C)) E' ∧
          F.SymbolRationalGrid b ω hF v m R' ∧
          F.SymbolSlowBound b ω hF v T (Real.exp ((p + C) ^ C)) ((pull E)⁻¹ * E') ∧
          F.SymbolRationalGrid b ω hF v m (R' * (pull R)⁻¹) := by
  obtain ⟨cr, _, hreset⟩ := exists_symbol_reset_from_common_quotient s a
  obtain ⟨cs, _, hslowprod⟩ := exists_symbol_slow_product_bound s 1 2
  obtain ⟨ct, _, hratprod⟩ := exists_symbol_rational_product_bound s 2
  obtain ⟨C, hC, hbudget⟩ := exists_actual_path_reset_budget a cr cs ct
  refine ⟨C, hC, ?_⟩
  intro τ ι κ L _ _ _ _ _ F b ω hF v hv H l p hH hl hp hι hτ hκ hHp hlp hb T hT
  let z : ℝ := (p + cr) ^ cr + (p + 2) ^ a + p + 2
  have hr0 : 0 ≤ (p + cr) ^ cr := by positivity
  have ha0 : 0 ≤ (p + 2) ^ a := by positivity
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hpz : p ≤ z := by dsimp [z]; linarith
  have hrz : (p + cr) ^ cr ≤ z := by dsimp [z]; linarith
  have haz : (p + 2) ^ a ≤ z := by dsimp [z]; linarith
  have hbud := hbudget p hp
  have hTpos : ∀ i, 0 < T i := fun i => (Real.exp_pos _).trans_le (hT i)
  obtain ⟨m₁, hm₁, hm₁bound, hlm₁, hresetm⟩ :=
    hreset F b ω hF v hv H l p hH hl hp hι hτ hκ hHp hlp hb T
      (fun i => (Real.exp_le_exp.mpr hbud.1).trans (hT i))
  obtain ⟨m₂, hm₂, hm₂bound, hm₁m₂, hproducts⟩ := hratprod F b ω hF v hv H z hH hz
    (hι.trans hpz) (hτ.trans hpz) (hHp.trans (Real.exp_le_exp.mpr hpz)) hb m₁ hm₁
    (hm₁bound.trans (Real.exp_le_exp.mpr hrz))
  refine ⟨m₂, hm₂, hm₂bound.trans (Real.exp_le_exp.mpr hbud.2.2), hlm₁.trans hm₁m₂, ?_⟩
  intro U vg hspan hvg σ w β hβ K hK g E R k hk hx
  dsimp only
  let pull := F.realSymbolHomogeneousPullbackHom b ω hF w v
    (fun i => weightedHomogeneousComponent v (w i) (β i))
    (fun _i => weightedHomogeneousComponent_isWeightedHomogeneous _ _)
  intro El Pl Rl hlocal hPl hEl hE hRl hR
  obtain ⟨P₀, hP₀, hidentity⟩ := F.exists_actual_path_common_quotient_splitting
    b ω hF w v β hβ U K hK g E R k hx El Pl Rl hlocal
  obtain ⟨hprod, hmid, hEq, hRq, hslow, hgrid⟩ := hresetm
    (F.symbolPointwiseSubalgebra b ω hF v U) vg hspan
    (F.symbolPointwiseSubalgebra_basisGraded b ω hF v hv U) hvg k hk El Pl Rl
    (pull E) P₀ (pull R) hPl hP₀
    (congrArg (F.realSymbolGradeQuotientHom v k) hidentity) hEl hE hRl hR
  let A := F.truncateRealSymbol b ω hF v k ((pull E)⁻¹ * El)
  let D := F.truncateRealSymbol b ω hF v k (Rl * (pull R)⁻¹)
  have hslowdiff : F.SymbolSlowBound b ω hF v T
      (Real.exp ((p + C) ^ C)) ((pull E)⁻¹ * (El * A⁻¹)) := by
    have hinput : ∀ x ∈ [(pull E)⁻¹, El * A⁻¹],
        F.SymbolSlowBound b ω hF v T (Real.exp ((z + 2) ^ 1)) x := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · apply (F.symbolSlowBound_inv_iff b ω hF v T _ _).mpr
        exact F.symbolSlowBound_mono b ω hF v T hTpos
          (Real.exp_le_exp.mpr (by simpa only [pow_one] using haz.trans (by linarith : z ≤ z + 2)))
          _ hE
      · exact F.symbolSlowBound_mono b ω hF v T hTpos
          (Real.exp_le_exp.mpr (by simpa only [pow_one] using hrz.trans (by linarith : z ≤ z + 2)))
          _ hslow
    have h := hslowprod F b ω hF v hv H z hH hz (hι.trans hpz) (hτ.trans hpz)
      (hHp.trans (Real.exp_le_exp.mpr hpz)) hb T hTpos [(pull E)⁻¹, El * A⁻¹] (by simp) hinput
    simp only [List.prod_cons, List.prod_nil, mul_one] at h
    exact F.symbolSlowBound_mono b ω hF v T hTpos (Real.exp_le_exp.mpr hbud.2.1) _ h
  have hgriddiff : F.SymbolRationalGrid b ω hF v m₂ ((D⁻¹ * Rl) * (pull R)⁻¹) := by
    have hinput : ∀ x ∈ [D⁻¹ * Rl, (pull R)⁻¹], F.SymbolRationalGrid b ω hF v m₁ x := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hgrid
      · exact F.symbolRationalGrid_inv b ω hF v m₁
          (F.symbolRationalGrid_mono b ω hF v hl hlm₁ _ hR)
    simpa only [List.prod_cons, List.prod_nil, mul_one] using
      hproducts [D⁻¹ * Rl, (pull R)⁻¹] (by simp) hinput
  exact ⟨El * A⁻¹, A * Pl * D, D⁻¹ * Rl, hprod.trans hlocal, hmid, hEq.symm, hRq,
    F.symbolSlowBound_mono b ω hF v T hTpos (Real.exp_le_exp.mpr hbud.1) _ hslow,
    F.symbolRationalGrid_mono b ω hF v hm₁ hm₁m₂ _ hgrid, hslowdiff, hgriddiff⟩

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.FixedPatchShearFiberCandidateScore
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical NNReal TensorProduct

namespace PolynomialPatch

variable {X Y : Type*} {s d : ℕ} (P : PolynomialPatch X s d)
  [Fintype (PolynomialShearIndex P.weight)]

theorem shearObservable_local_realEval (A : PolynomialSlots Y d P.weight) (u : Y → ℝ) :
    P.shearObservable (QuotientGroup.mk
      ((polynomialShearFiltration P.weight s P.weight_le).realification.polynomialOrbitRealEval
        (fun _ : Y => 1) u (A.shearPolynomialOrbit s P.weight_le))) =
      (P.form.shearTransformedSlots P.weight_mono (A.loweringAt u)).patchValue P.kernel := by
  exact PolynomialSlots.shearObservable_eval_orbit P.form A P.weight_mono
    P.weight_pos P.weight_le P.kernel u

theorem shearObservable_local_integerEval (A : PolynomialSlots Y d P.weight) (u : Y → ℤ) :
    P.shearObservable (QuotientGroup.mk
      ((polynomialShearNilmanifold P.weight s P.weight_le).filtration.realification.polynomialOrbitEval
        (fun _ : Y => 1) u (A.shearPolynomialOrbit s P.weight_le))) =
      (P.form.shearTransformedSlots P.weight_mono
        (A.loweringAt (fun i => (u i : ℝ)))).patchValue P.kernel := by
  change P.shearObservable (QuotientGroup.mk
    ((polynomialShearFiltration P.weight s P.weight_le).realification.polynomialOrbitEval
      (fun _ : Y => 1) u (A.shearPolynomialOrbit s P.weight_le))) = _
  rw [← NilpotentLieFiltration.polynomialOrbitRealEval_integer]
  exact P.shearObservable_local_realEval A _

theorem fullSliceLaw_shearObservable_score [Fintype Y] [DecidableEq Y]
    (A : PolynomialSlots Y d P.weight) {N : Y → ℕ} {q : ℕ}
    (S : ResidueBoxSlice N q) (hq : 0 < q) (hlen : ∀ i, 0 < S.length i)
    (f : (Y → ℤ) → ℝ) (lam : ℝ) :
    (S.fullSliceLaw hlen).mean (fun u => (f u.val - lam) *
      (P.form.shearTransformedSlots P.weight_mono
        (A.loweringAt (fun i => (u.val i : ℝ)))).patchValue P.kernel) =
      (𝔼 u ∈ S.integerPoints, ((f u - lam : ℝ) : ℂ) *
        (P.shearObservable (QuotientGroup.mk
          ((polynomialShearNilmanifold P.weight s P.weight_le).filtration.realification.polynomialOrbitEval
            (fun _ : Y => 1) u (A.shearPolynomialOrbit s P.weight_le))) : ℂ)).re := by
  rw [S.fullSliceLaw_mean hlen, S.expect_integerPoints hq, Complex.re_expect]
  apply Finset.expect_congr rfl
  intro u _
  rw [P.shearObservable_local_integerEval]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rfl

end PolynomialPatch

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

namespace ResidueBoxSlice

variable {I : Type*} [Fintype I] [DecidableEq I]
  {keep : I → Prop} [DecidablePred keep] {N : I → ℕ} {q : ℕ}

theorem fiberSliceLaw_mean_eq_fullSliceLaw
    (S : ResidueBoxSlice (fun i : {i // keep i} => N i.val) q)
    (hlen : ∀ i, 0 < S.length i) (fixed : {i // ¬keep i} → ℤ)
    (hfixed : ∀ i, 0 ≤ fixed i ∧ fixed i < (N i.val : ℤ))
    (test : (I → ℤ) → ℝ) :
    (S.fiberSliceLaw hlen fixed hfixed).mean (fun u => test u.val) =
      (S.fullSliceLaw hlen).mean (fun u => test (finiteSplitPoint keep u.val fixed)) := by
  rw [S.fiberSliceLaw_mean hlen fixed hfixed, S.fullSliceLaw_mean hlen]
  rfl

end ResidueBoxSlice

namespace PolynomialSlots

variable {I : Type*} [Fintype I] [DecidableEq I] {d : ℕ} {w : Fin d → ℕ}

noncomputable def coordinateFiberForm (A : PolynomialSlots I d w)
    (keep : I → Prop) (fixed : {i // ¬keep i} → ℤ) : PolynomialSlots {i // keep i} d w :=
  A.reparam (coordinateFiberParameters keep fixed) (coordinateFiberParameters_degree keep fixed)

omit [Fintype I] [DecidableEq I] in
theorem coordinateFiberForm_loweringAt_integer (A : PolynomialSlots I d w)
    (keep : I → Prop) [DecidablePred keep] (fixed : {i // ¬keep i} → ℤ)
    (u : {i // keep i} → ℤ) :
    (A.coordinateFiberForm keep fixed).loweringAt (fun i => (u i : ℝ)) =
      A.loweringAt (fun i => ((finiteSplitPoint keep u fixed i : ℤ) : ℝ)) := by
  rw [coordinateFiberForm, reparam_loweringAt]
  congr 1
  funext i
  by_cases hi : keep i <;> simp [coordinateFiberParameters, finiteSplitPoint, hi]

end PolynomialSlots

namespace PolynomialPatch

variable {X I : Type*} [Fintype I] [DecidableEq I] {s d : ℕ}
    (P : PolynomialPatch X s d)

theorem fiberSliceLaw_shear_score_eq_fullSliceLaw
    (A : PolynomialSlots I d P.weight) (keep : I → Prop) [DecidablePred keep]
    {N : I → ℕ} {q : ℕ}
    (S : ResidueBoxSlice (fun i : {i // keep i} => N i.val) q)
    (hlen : ∀ i, 0 < S.length i) (fixed : {i // ¬keep i} → ℤ)
    (hfixed : ∀ i, 0 ≤ fixed i ∧ fixed i < (N i.val : ℤ))
    (f : (I → ℤ) → ℝ) (lam : ℝ) :
    (S.fiberSliceLaw hlen fixed hfixed).mean (fun u => (f u.val - lam) *
      (P.form.shearTransformedSlots P.weight_mono
        (A.loweringAt (fun i => (u.val i : ℝ)))).patchValue P.kernel) =
      (S.fullSliceLaw hlen).mean (fun u => (f (finiteSplitPoint keep u.val fixed) - lam) *
        (P.form.shearTransformedSlots P.weight_mono
          ((A.coordinateFiberForm keep fixed).loweringAt
            (fun i => (u.val i : ℝ)))).patchValue P.kernel) := by
  rw [S.fiberSliceLaw_mean hlen fixed hfixed, S.fullSliceLaw_mean hlen]
  simp only [PolynomialSlots.coordinateFiberForm_loweringAt_integer]
  rfl

theorem fiberSliceLaw_shearObservable_score
    [Fintype (PolynomialShearIndex P.weight)]
    (A : PolynomialSlots I d P.weight) (keep : I → Prop) [DecidablePred keep]
    {N : I → ℕ} {q : ℕ}
    (S : ResidueBoxSlice (fun i : {i // keep i} => N i.val) q)
    (hq : 0 < q) (hlen : ∀ i, 0 < S.length i) (fixed : {i // ¬keep i} → ℤ)
    (hfixed : ∀ i, 0 ≤ fixed i ∧ fixed i < (N i.val : ℤ))
    (f : (I → ℤ) → ℝ) (lam : ℝ) :
    (S.fiberSliceLaw hlen fixed hfixed).mean (fun u => (f u.val - lam) *
      (P.form.shearTransformedSlots P.weight_mono
        (A.loweringAt (fun i => (u.val i : ℝ)))).patchValue P.kernel) =
      (𝔼 u ∈ S.integerPoints, ((f (finiteSplitPoint keep u fixed) - lam : ℝ) : ℂ) *
        (P.shearObservable (QuotientGroup.mk
          ((polynomialShearNilmanifold P.weight s P.weight_le).filtration.realification.polynomialOrbitEval
            (fun _ : {i // keep i} => 1) u
              ((A.coordinateFiberForm keep fixed).shearPolynomialOrbit s P.weight_le))) : ℂ)).re := by
  rw [P.fiberSliceLaw_shear_score_eq_fullSliceLaw A keep S hlen fixed hfixed f lam]
  exact P.fullSliceLaw_shearObservable_score (A.coordinateFiberForm keep fixed) S hq hlen
    (fun u => f (finiteSplitPoint keep u fixed)) lam

end PolynomialPatch

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.RealPolynomialGroupMapChart
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial MvPolynomial

variable {σ τ L M : Type*} [LieRing L] [LieAlgebra ℚ L]
  [LieRing M] [LieAlgebra ℚ M] {s t : ℕ}
  (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
  (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)

attribute [local irreducible] realChartSubstitute weightedAdaptedRealChartHom

theorem realPolynomialGroupMap_weightedAdaptedRealChartHom
    (w : σ → ℕ) (v : τ → ℕ) (β : σ → MvPolynomial τ ℝ)
    (hβ : ∀ i, β i ∈ weightedSupportLE v (w i))
    (g : (F.realification.adaptedPolynomialFiltration w).Group) :
    F.realPolynomialGroupMap G φ hφ v (F.weightedAdaptedRealChartHom w v β hβ g) =
      G.weightedAdaptedRealChartHom w v β hβ (F.realPolynomialGroupMap G φ hφ w g) := by
  apply NilpotentLieBCHGroup.ext
  apply Subtype.ext
  simp only [realPolynomialGroupMap_log, weightedAdaptedRealChartHom_coord]
  exact (realChartSubstitute_map β (realificationLieHom φ).toLinearMap _).symm

theorem realPolynomialGroupMap_weightedAdaptedRealChartHom_comp
    (w : σ → ℕ) (v : τ → ℕ) (β : σ → MvPolynomial τ ℝ)
    (hβ : ∀ i, β i ∈ weightedSupportLE v (w i)) :
    (F.realPolynomialGroupMap G φ hφ v).comp (F.weightedAdaptedRealChartHom w v β hβ) =
      (G.weightedAdaptedRealChartHom w v β hβ).comp (F.realPolynomialGroupMap G φ hφ w) := by
  apply MonoidHom.ext
  intro g
  exact F.realPolynomialGroupMap_weightedAdaptedRealChartHom G φ hφ w v β hβ g

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.RelativeFrozenPatchChildBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem relativePatchComplexity_tail_le {X Y : Type*} {s D E : ℕ}
    (A : PolynomialPatch X s (D+E)) (B : PolynomialPatch Y s E)
    (hLip : B.kernel.lip = A.kernel.lip) :
    relativePatchComplexity B ≤ relativePatchComplexity A := by
  simp only [relativePatchComplexity, hLip, Nat.cast_add]
  linarith [Nat.cast_nonneg (α := ℝ) D]

theorem relativeFrozenPatch_child_score_budget {p pchild gain : ℝ}
    (hgain : Real.exp (-p) ≤ gain) (hchild : p+2 ≤ pchild) :
    Real.exp (-pchild) ≤ 7*gain/16 := by
  have hg : 0 < gain := (Real.exp_pos _).trans_le hgain
  have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hprod : Real.exp (-(p+2)) * Real.exp 2 = Real.exp (-p) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have he := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-(p+2))).le
  apply (Real.exp_le_exp.mpr (neg_le_neg hchild)).trans
  nlinarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.DeterminingMatrixDilation
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {d m : ℕ}

def dilatedIntegerMatrix (q : ℕ) (M : Fin m → Fin d → ℤ) : Fin m → Fin d → ℤ :=
  fun i j => (q : ℤ) * M i j

theorem dilatedIntegerMatrix_entry_dvd (q : ℕ) (M : Fin m → Fin d → ℤ)
    (i : Fin m) (j : Fin d) : (q : ℤ) ∣ dilatedIntegerMatrix q M i j :=
  dvd_mul_right _ _

theorem dilatedIntegerMatrix_nonzero_original (q : ℕ) (M : Fin m → Fin d → ℤ)
    {i : Fin m} {j : Fin d} (h : dilatedIntegerMatrix q M i j ≠ 0) : M i j ≠ 0 := by
  intro hz
  exact h (by simp [dilatedIntegerMatrix, hz])

theorem dilatedIntegerMatrix_nonzero_iff (q : ℕ) (M : Fin m → Fin d → ℤ)
    (hq : 0 < q) (i : Fin m) (j : Fin d) :
    dilatedIntegerMatrix q M i j ≠ 0 ↔ M i j ≠ 0 := by
  have hqz : (q : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
  simp only [dilatedIntegerMatrix, ne_eq, mul_eq_zero, hqz, false_or]

theorem dilatedIntegerMatrix_support_relation (q : ℕ) (M : Fin m → Fin d → ℤ)
    (R : Fin m → Fin d → Prop) (hR : ∀ i j, M i j ≠ 0 → R i j) :
    ∀ i j, dilatedIntegerMatrix q M i j ≠ 0 → R i j := by
  intro i j hij
  exact hR i j (dilatedIntegerMatrix_nonzero_original q M hij)

theorem dilatedIntegerMatrix_weights (q : ℕ) (M : Fin m → Fin d → ℤ)
    (v : Fin m → ℕ) (w : Fin d → ℕ)
    (hM : ∀ i j, M i j ≠ 0 → w j ≤ v i) :
    ∀ i j, dilatedIntegerMatrix q M i j ≠ 0 → w j ≤ v i :=
  dilatedIntegerMatrix_support_relation q M (fun i j => w j ≤ v i) hM

theorem realIntegerMatrix_dilated_div (q : ℕ) (M : Fin m → Fin d → ℤ)
    (hq : 0 < q) (x : Fin d → ℝ) :
    realIntegerMatrix (dilatedIntegerMatrix q M) (fun j => x j / (q : ℝ)) =
      realIntegerMatrix M x := by
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
  funext i
  apply Finset.sum_congr rfl
  intro j hj
  simp only [dilatedIntegerMatrix, Int.cast_mul, Int.cast_natCast]
  field_simp

theorem dilatedIntegerMatrix_row_abs_sum (q : ℕ) (M : Fin m → Fin d → ℤ)
    (i : Fin m) :
    (∑ j, |(dilatedIntegerMatrix q M i j : ℝ)|) =
      (q : ℝ) * ∑ j, |(M i j : ℝ)| := by
  simp only [dilatedIntegerMatrix, Int.cast_mul, Int.cast_natCast, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q), Finset.mul_sum]

theorem dilatedIntegerMatrix_row_abs_sum_le (q : ℕ) (M : Fin m → Fin d → ℤ)
    (i : Fin m) {K : ℝ} (hK : (∑ j, |(M i j : ℝ)|) ≤ K) :
    (∑ j, |(dilatedIntegerMatrix q M i j : ℝ)|) ≤ (q : ℝ) * K := by
  rw [dilatedIntegerMatrix_row_abs_sum]
  exact mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg q)

theorem dilatedIntegerMatrix_row_abs_sum_le_uniform (q : ℕ) (M : Fin m → Fin d → ℤ)
    (K : ℝ) (hM : ∀ i, (∑ j, |(M i j : ℝ)|) ≤ K) :
    ∀ i, (∑ j, |(dilatedIntegerMatrix q M i j : ℝ)|) ≤ (q : ℝ) * K :=
  fun i => dilatedIntegerMatrix_row_abs_sum_le q M i (hM i)

theorem dilatedIntegerMatrix_projection_columns {A : Type*} [AddCommGroup A]
    (q : ℕ) (M : Fin m → Fin d → ℤ) (π : (Fin m → ℤ) →+ A)
    (hπ : ∀ j, π (fun i => M i j) = 0) :
    ∀ j, π (fun i => dilatedIntegerMatrix q M i j) = 0 := by
  intro j
  change π ((q : ℤ) • (fun i => M i j)) = 0
  rw [map_zsmul, hπ, zsmul_zero]

theorem recoveredIntegerLift_dilated_residue (q : ℕ) (M : Fin m → Fin d → ℤ)
    (c : Fin m → ℤ) (k : Fin d → ℤ) :
    (fun i => (recoveredIntegerLift (dilatedIntegerMatrix q M) c k i : ZMod q)) =
      fun i => (c i : ZMod q) :=
  recoveredIntegerLift_residue _ q (dilatedIntegerMatrix_entry_dvd q M) c k

theorem recoveredIntegerLift_dilated_projection {A : Type*} [AddCommGroup A]
    (q : ℕ) (M : Fin m → Fin d → ℤ) (π : (Fin m → ℤ) →+ A)
    (hπ : ∀ j, π (fun i => M i j) = 0) (c : Fin m → ℤ) (k : Fin d → ℤ) :
    π (recoveredIntegerLift (dilatedIntegerMatrix q M) c k) = π c :=
  recoveredIntegerLift_projection _ π (dilatedIntegerMatrix_projection_columns q M π hπ) c k

theorem recoveredIntegerLift_dilated_discrete_data {A X : Type*} [AddCommGroup A]
    (q : ℕ) (M : Fin m → Fin d → ℤ) (π : (Fin m → ℤ) →+ A)
    (hπ : ∀ j, π (fun i => M i j) = 0)
    (F : (Fin m → ZMod q) → A → X) (c : Fin m → ℤ) (k : Fin d → ℤ) :
    F (fun i => (recoveredIntegerLift (dilatedIntegerMatrix q M) c k i : ZMod q))
      (π (recoveredIntegerLift (dilatedIntegerMatrix q M) c k)) =
      F (fun i => (c i : ZMod q)) (π c) :=
  recoveredIntegerLift_discrete_data _ q (dilatedIntegerMatrix_entry_dvd q M) π
    (dilatedIntegerMatrix_projection_columns q M π hπ) F c k

theorem recoveredSmallLift_dilated_div (q : ℕ) (M : Fin m → Fin d → ℤ)
    (hq : 0 < q) (a e : Fin d → ℝ) (c : Fin m → ℤ) :
    recoveredSmallLift (dilatedIntegerMatrix q M)
      (fun j => a j / (q : ℝ)) c (fun j => e j / (q : ℝ)) =
      recoveredSmallLift M a c e := by
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
  funext i
  apply congrArg (fun x : ℝ => x - c i)
  apply Finset.sum_congr rfl
  intro j hj
  simp only [dilatedIntegerMatrix, Int.cast_mul, Int.cast_natCast]
  field_simp

end Erdos3

end

end OAI
end

