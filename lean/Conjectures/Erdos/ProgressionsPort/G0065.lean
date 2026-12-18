import Conjectures.Erdos.ProgressionsPort.G0060
import Conjectures.Erdos.ProgressionsPort.G0061
import Conjectures.Erdos.ProgressionsPort.G0063

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.ReindexedFastCoefficientSection
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped TensorProduct

variable {σ ι L : Type*} [Fintype ι]
  [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i})) (w : σ → ℕ)

theorem realFirstCoefficientHorizontal_grid (l : ℕ) (x : F.RealFirstCoefficientModule w)
    (hx : F.FirstCoefficientGrid e ω hF w l x) :
    ((F.layerOneBasis e ω hF).baseChange ℝ).equivFun
      (F.realFirstCoefficientHorizontal w x) ∈ realDenominatorGrid l := by
  obtain ⟨v, hv⟩ := hx
  refine ⟨fun i => v (F.horizontalCoefficientIndex e ω hF w i), ?_⟩
  funext i
  change (v (F.horizontalCoefficientIndex e ω hF w i) : ℝ) =
    (l : ℝ) * ((F.layerOneBasis e ω hF).baseChange ℝ).repr
      (F.realFirstCoefficientHorizontal w x) i
  rw [F.realFirstCoefficientHorizontal_coordinates]
  exact congrFun hv _

theorem realFirstCoefficientHorizontal_bound (T : σ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (x : F.RealFirstCoefficientModule w) (hx : F.FirstCoefficientSlowBound e ω hF w T M x) :
    ‖((F.layerOneBasis e ω hF).baseChange ℝ).equivFun
      (F.realFirstCoefficientHorizontal w x)‖ ≤ M := by
  apply (pi_norm_le_iff_of_nonneg hM).mpr
  intro i
  rw [Real.norm_eq_abs, Basis.equivFun_apply, F.realFirstCoefficientHorizontal_coordinates]
  simpa only [horizontalCoefficientIndex, monomialScale_zero, div_one] using
    hx (F.horizontalCoefficientIndex e ω hF w i)

omit [Fintype ι] in
theorem realHorizontalSection_constant_coordinate
    (x : ℝ ⊗[ℚ] (L ⧸ F.layer 2)) (z : FirstCoefficientIndex w ω) (hz : z.val.1 = 0) :
    (F.realFirstCoefficientBasis e ω hF w).repr (F.realFirstCoefficientHorizontalSection w x) z =
      ((F.layerOneBasis e ω hF).baseChange ℝ).repr x (layerOneIndexOfConstant ω w z hz) := by
  have h := F.realFirstCoefficientHorizontal_coordinates e ω hF w
    (F.realFirstCoefficientHorizontalSection w x) (layerOneIndexOfConstant ω w z hz)
  rw [F.realFirstCoefficientHorizontal_section, F.horizontalCoefficientIndex_of_constant] at h
  exact h.symm

omit [Fintype ι] in
theorem realHorizontalSection_nonconstant_coordinate
    (x : ℝ ⊗[ℚ] (L ⧸ F.layer 2)) (z : FirstCoefficientIndex w ω) (hz : z.val.1 ≠ 0) :
    (F.realFirstCoefficientBasis e ω hF w).repr (F.realFirstCoefficientHorizontalSection w x) z = 0 := by
  classical
  have h := F.realFirstCoefficientHorizontal_projector_repr e ω hF w
    (F.realFirstCoefficientHorizontalSection w x) z
  simpa only [F.realFirstCoefficientHorizontal_section, hz, ite_false] using h

theorem realHorizontalSection_slow_bound (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    (x : ℝ ⊗[ℚ] (L ⧸ F.layer 2)) {M : ℝ} (hM : 0 ≤ M)
    (hx : ‖((F.layerOneBasis e ω hF).baseChange ℝ).equivFun x‖ ≤ M) :
    F.FirstCoefficientSlowBound e ω hF w T M (F.realFirstCoefficientHorizontalSection w x) := by
  classical
  intro z
  by_cases hz : z.val.1 = 0
  · rw [F.realHorizontalSection_constant_coordinate e ω hF w x z hz,
      hz, monomialScale_zero, div_one]
    exact (norm_le_pi_norm (((F.layerOneBasis e ω hF).baseChange ℝ).equivFun x)
      (layerOneIndexOfConstant ω w z hz)).trans hx
  · rw [F.realHorizontalSection_nonconstant_coordinate e ω hF w x z hz, abs_zero]
    exact div_nonneg hM (monomialScale_pos T hT _).le

theorem realHorizontalSection_grid (l : ℕ) (x : ℝ ⊗[ℚ] (L ⧸ F.layer 2))
    (hx : ((F.layerOneBasis e ω hF).baseChange ℝ).equivFun x ∈ realDenominatorGrid l) :
    F.FirstCoefficientGrid e ω hF w l (F.realFirstCoefficientHorizontalSection w x) := by
  classical
  obtain ⟨v, hv⟩ := hx
  refine ⟨fun z => if hz : z.val.1 = 0 then v (layerOneIndexOfConstant ω w z hz) else 0, ?_⟩
  funext z
  change ((if hz : z.val.1 = 0 then v (layerOneIndexOfConstant ω w z hz) else 0 : ℤ) : ℝ) =
    (l : ℝ) * (F.realFirstCoefficientBasis e ω hF w).repr
      (F.realFirstCoefficientHorizontalSection w x) z
  by_cases hz : z.val.1 = 0
  · rw [dite_eq_left hz, F.realHorizontalSection_constant_coordinate e ω hF w x z hz]
    exact congrFun hv _
  · rw [dite_eq_right hz, F.realHorizontalSection_nonconstant_coordinate e ω hF w x z hz]
    simp only [Int.cast_zero, mul_zero]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped TensorProduct

section Bounds

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))

theorem FirstCoefficientSlowBound.mono (w : σ → ℕ) (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    {M N : ℝ} (hMN : M ≤ N) (x : F.RealFirstCoefficientModule w)
    (hx : F.FirstCoefficientSlowBound e ω hF w T M x) :
    F.FirstCoefficientSlowBound e ω hF w T N x := by
  intro z
  exact (hx z).trans (div_le_div_of_nonneg_right hMN (monomialScale_pos T hT z.val.1).le)

end Bounds

variable {σ ι ν L : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ν] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (w : σ → ℕ) (hw : ∀ i, 0 < w i)
  (U : Submodule ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))

local notation "E" => F.RealFirstCoefficientModule w
local notation "J" => F.realFirstCoefficientFastSubmodule w hw U

noncomputable def realFastCoefficientRepresentative (b : Basis ν ℝ (E ⧸ J))
    (sectionMap : (ν → ℝ) →ₗ[ℝ] E) : (E ⧸ J) →ₗ[ℝ] E :=
  sectionMap.comp b.equivFun.toLinearMap

theorem realFastCoefficientRepresentative_mk (b : Basis ν ℝ (E ⧸ J))
    (sectionMap : (ν → ℝ) →ₗ[ℝ] E)
    (hsection : ∀ y, (J).mkQ (sectionMap y) = b.equivFun.symm y) (x : E ⧸ J) :
    (J).mkQ (F.realFastCoefficientRepresentative w hw U b sectionMap x) = x := by
  change (J).mkQ (sectionMap (b.equivFun x)) = x
  rw [hsection, LinearEquiv.symm_apply_apply]

theorem realFastCoefficientRepresentative_horizontal (b : Basis ν ℝ (E ⧸ J))
    (sectionMap : (ν → ℝ) →ₗ[ℝ] E)
    (hsection : ∀ y, (J).mkQ (sectionMap y) = b.equivFun.symm y) (x : E ⧸ J) :
    F.realFirstCoefficientHorizontal w (F.realFastCoefficientRepresentative w hw U b sectionMap x) =
      F.realFastCoefficientHorizontal w hw U x := by
  have h := congrArg (F.realFastCoefficientHorizontal w hw U)
    (F.realFastCoefficientRepresentative_mk w hw U b sectionMap hsection x)
  exact h

theorem realFastCoefficientRepresentative_bound
    (e : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
    (b : Basis ν ℝ (E ⧸ J)) (sectionMap : (ν → ℝ) →ₗ[ℝ] E)
    (rows : ν → FirstCoefficientIndex w ω) (T : σ → ℝ) {C M : ℝ}
    (hbound : ∀ y, (∀ i, |y i| ≤ M / monomialScale T (rows i).val.1) →
      F.FirstCoefficientSlowBound e ω hF w T (C * M) (sectionMap y))
    (x : E ⧸ J) (hx : ∀ i, |b.equivFun x i| ≤ M / monomialScale T (rows i).val.1) :
    F.FirstCoefficientSlowBound e ω hF w T (C * M)
      (F.realFastCoefficientRepresentative w hw U b sectionMap x) := hbound (b.equivFun x) hx

theorem realFastCoefficientRepresentative_grid
    (e : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
    (b : Basis ν ℝ (E ⧸ J)) (sectionMap : (ν → ℝ) →ₗ[ℝ] E) (l m : ℕ)
    (hgrid : ∀ y, y ∈ realDenominatorGrid l → F.FirstCoefficientGrid e ω hF w m (sectionMap y))
    (x : E ⧸ J) (hx : b.equivFun x ∈ realDenominatorGrid l) :
    F.FirstCoefficientGrid e ω hF w m
      (F.realFastCoefficientRepresentative w hw U b sectionMap x) := hgrid (b.equivFun x) hx

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {σ ι ν L : Type*} [Fintype ι] [Fintype ν] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (w : σ → ℕ) (hw : ∀ i, 0 < w i)
  (U : Submodule ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))

local notation "E" => F.RealFirstCoefficientModule w
local notation "J" => F.realFirstCoefficientFastSubmodule w hw U
local notation "Hq" => F.realFastCoefficientHorizontal w hw U
local notation "cH" => Basis.equivFun (Basis.baseChange ℝ (F.layerOneBasis e ω hF))

theorem realFastCoefficientHorizontal_section_norm_bound
    (b : Basis ν ℝ (E ⧸ J)) (sectionMap : (ν → ℝ) →ₗ[ℝ] E)
    (hsection : ∀ y, (J).mkQ (sectionMap y) = b.equivFun.symm y)
    (rows : ν → FirstCoefficientIndex w ω) (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ M, 0 ≤ M → ∀ y : ν → ℝ,
      (∀ i, |y i| ≤ M / monomialScale T (rows i).val.1) →
        F.FirstCoefficientSlowBound e ω hF w T (C * M) (sectionMap y))
    (x : E ⧸ J) :
    ‖cH (Hq x)‖ ≤ C * ‖basisWeightedCoordinates b (fun i => monomialScale T (rows i).val.1) x‖ := by
  let N := basisWeightedCoordinates b (fun i => monomialScale T (rows i).val.1)
  let x' := F.realFastCoefficientRepresentative w hw U b sectionMap x
  have hcoords : ∀ i, |b.equivFun x i| ≤ ‖N x‖ / monomialScale T (rows i).val.1 :=
    (basisWeightedCoordinates_norm_le_iff b _ (fun i => monomialScale_pos T hT _)
      (norm_nonneg _) x).mp le_rfl
  have hx' : F.FirstCoefficientSlowBound e ω hF w T (C * ‖N x‖) x' :=
    F.realFastCoefficientRepresentative_bound w hw U e ω hF b sectionMap rows T
      (hbound ‖N x‖ (norm_nonneg _)) x hcoords
  have hhorizontal := F.realFastCoefficientRepresentative_horizontal w hw U b sectionMap hsection x
  calc
    ‖cH (Hq x)‖ = ‖cH (F.realFirstCoefficientHorizontal w x')‖ :=
      (congrArg (fun y => ‖cH y‖) hhorizontal).symm
    _ ≤ C * ‖N x‖ := F.realFirstCoefficientHorizontal_bound e ω hF w T
      (mul_nonneg hC (norm_nonneg _)) x' hx'

theorem realFastCoefficientHorizontal_section_grid
    (b : Basis ν ℝ (E ⧸ J)) (sectionMap : (ν → ℝ) →ₗ[ℝ] E)
    (hsection : ∀ y, (J).mkQ (sectionMap y) = b.equivFun.symm y)
    (l m : ℕ)
    (hgrid : ∀ y : ν → ℝ, y ∈ realDenominatorGrid l →
      F.FirstCoefficientGrid e ω hF w m (sectionMap y))
    (x : E ⧸ J) (hx : b.equivFun x ∈ realDenominatorGrid l) :
    cH (Hq x) ∈ realDenominatorGrid m := by
  have hx' := F.realFastCoefficientRepresentative_grid w hw U e ω hF b sectionMap l m hgrid x hx
  have hhorizontal := F.realFastCoefficientRepresentative_horizontal w hw U b sectionMap hsection x
  have hg := F.realFirstCoefficientHorizontal_grid e ω hF w m _ hx'
  exact (congrArg (fun y => cH y ∈ realDenominatorGrid m) hhorizontal).mp hg

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

open Module

noncomputable def reindexCoordinateSection {ν E : Type*} [AddCommGroup E] [Module ℝ E]
    (R : (ν → ℝ) →ₗ[ℝ] E) (e : Equiv.Perm ν) : (ν → ℝ) →ₗ[ℝ] E where
  toFun y := R (fun i => y (e.symm i))
  map_add' _ _ := R.map_add _ _
  map_smul' r _ := R.map_smul r _

theorem reindexCoordinateSection_right_inverse {ν E Q : Type*} [Fintype ν]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup Q] [Module ℝ Q]
    (P : E →ₗ[ℝ] Q) (b : Basis ν ℝ Q) (R : (ν → ℝ) →ₗ[ℝ] E)
    (hR : ∀ y, P (R y) = b.equivFun.symm y) (e : Equiv.Perm ν) (y : ν → ℝ) :
    P (reindexCoordinateSection R e y) = (b.reindex e.symm).equivFun.symm y := by
  apply (b.reindex e.symm).equivFun.injective
  rw [LinearEquiv.apply_symm_apply, basis_reindex_equivFun]
  change (fun i => b.equivFun (P (R (fun j => y (e.symm j)))) (e i)) = y
  rw [hR, LinearEquiv.apply_symm_apply]
  funext i
  exact congrArg y (e.symm_apply_apply i)

namespace NilpotentLieFiltration

theorem exists_reindexed_fast_coefficient_section
    {σ ι ν L : Type*} [Fintype ν] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
    (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (U : Submodule ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))
    (b : Basis ν ℝ (F.RealFirstCoefficientModule w ⧸ F.realFirstCoefficientFastSubmodule w hw U))
    (rows : ν → FirstCoefficientIndex w ω) (R : (ν → ℝ) →ₗ[ℝ] F.RealFirstCoefficientModule w)
    (hR : ∀ y, (F.realFirstCoefficientFastSubmodule w hw U).mkQ (R y) = b.equivFun.symm y)
    (δ : ℕ) (C : ℝ)
    (hproj : ∀ l x, F.FirstCoefficientGrid e ω hF w l x →
      b.equivFun ((F.realFirstCoefficientFastSubmodule w hw U).mkQ x) ∈ realDenominatorGrid (δ * l))
    (hgrid : ∀ l y, y ∈ realDenominatorGrid l → F.FirstCoefficientGrid e ω hF w (δ * l) (R y))
    (hweighted : ∀ (T : σ → ℝ), (∀ i, 0 < T i) → ∀ M : ℝ, 0 ≤ M →
      (∀ x, F.FirstCoefficientSlowBound e ω hF w T M x → ∀ i,
        |b.equivFun ((F.realFirstCoefficientFastSubmodule w hw U).mkQ x) i| ≤
          C * M / monomialScale T (rows i).val.1) ∧
      (∀ y, (∀ i, |y i| ≤ M / monomialScale T (rows i).val.1) →
        F.FirstCoefficientSlowBound e ω hF w T (C * M) (R y)))
    (perm : Equiv.Perm ν) :
    ∃ R' : (ν → ℝ) →ₗ[ℝ] F.RealFirstCoefficientModule w,
      (∀ y, (F.realFirstCoefficientFastSubmodule w hw U).mkQ (R' y) =
        (b.reindex perm.symm).equivFun.symm y) ∧
      (∀ l x, F.FirstCoefficientGrid e ω hF w l x →
        (b.reindex perm.symm).equivFun ((F.realFirstCoefficientFastSubmodule w hw U).mkQ x) ∈
          realDenominatorGrid (δ * l)) ∧
      (∀ l y, y ∈ realDenominatorGrid l → F.FirstCoefficientGrid e ω hF w (δ * l) (R' y)) ∧
      ∀ (T : σ → ℝ), (∀ i, 0 < T i) → ∀ M : ℝ, 0 ≤ M →
        (∀ x, F.FirstCoefficientSlowBound e ω hF w T M x → ∀ i,
          |(b.reindex perm.symm).equivFun ((F.realFirstCoefficientFastSubmodule w hw U).mkQ x) i| ≤
            C * M / monomialScale T (rows (perm i)).val.1) ∧
        (∀ y, (∀ i, |y i| ≤ M / monomialScale T (rows (perm i)).val.1) →
          F.FirstCoefficientSlowBound e ω hF w T (C * M) (R' y)) := by
  refine ⟨reindexCoordinateSection R perm,
    reindexCoordinateSection_right_inverse _ b R hR perm, ?_, ?_, ?_⟩
  · intro l x hx
    exact basis_reindex_grid b perm (δ * l) _ (hproj l x hx)
  · intro l y hy
    exact hgrid l _ (realDenominatorGrid_comp l y hy perm.symm)
  · intro T hT M hM
    obtain ⟨hproj', hlift'⟩ := hweighted T hT M hM
    constructor
    · intro x hx i
      simpa only [basis_reindex_equivFun] using hproj' x hx (perm i)
    · intro y hy
      apply hlift' (fun i => y (perm.symm i))
      intro i
      simpa only [Equiv.apply_symm_apply] using hy (perm.symm i)

end NilpotentLieFiltration
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.ControlledPositivePolynomialDownsets
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def positivePolynomialInputBudget (t : ℕ) (p : ℝ) : ℝ :=
  p + 1 + squarefreeInputBudget t p

noncomputable def positivePolynomialDenominatorBudget (t : ℕ) (p : ℝ) : ℝ :=
  positivePolynomialInputBudget t p + (positivePolynomialInputBudget t p + 2) ^ 4

noncomputable def positivePolynomialModelBudget (t : ℕ) (p : ℝ) : ℝ :=
  positivePolynomialDenominatorBudget t p +
    (positivePolynomialDenominatorBudget t p + (bchIntegralDenominatorBound t + 5 : ℕ)) ^
      (bchIntegralDenominatorBound t + 5)

theorem positivePolynomialInputBudget_nonneg (t : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ positivePolynomialInputBudget t p :=
  add_nonneg (by linarith) (squarefreeInputBudget_nonneg t hp)

theorem squarefreeInputBudget_le_positive (t : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    squarefreeInputBudget t p ≤ positivePolynomialInputBudget t p :=
  le_add_of_nonneg_left (by linarith)

theorem positivePolynomialInputBudget_le_denominator (t : ℕ) (p : ℝ) :
    positivePolynomialInputBudget t p ≤ positivePolynomialDenominatorBudget t p :=
  le_add_of_nonneg_right (by positivity)

theorem positivePolynomialDenominatorBudget_le_model (t : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    positivePolynomialDenominatorBudget t p ≤ positivePolynomialModelBudget t p := by
  have h := (positivePolynomialInputBudget_nonneg t hp).trans
    (positivePolynomialInputBudget_le_denominator t p)
  exact le_add_of_nonneg_right (pow_nonneg (add_nonneg h (Nat.cast_nonneg _)) _)

theorem exists_positivePolynomialModel_budget (t : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      positivePolynomialModelBudget t p ≤ (p + C) ^ C := by
  let Q : Polynomial ℕ := Polynomial.X + 1 +
    (Polynomial.C (2 ^ t) * Polynomial.X + (Polynomial.X + 3) ^ 8)
  let R : Polynomial ℕ := Q + (Q + 2) ^ 4
  let K := bchIntegralDenominatorBound t + 5
  obtain ⟨C, hC, h⟩ := exists_natPolynomial_eval_budget (R + (R + Polynomial.C K) ^ K)
  refine ⟨C, hC, ?_⟩
  intro p hp
  simpa only [positivePolynomialModelBudget, positivePolynomialDenominatorBudget,
    positivePolynomialInputBudget, squarefreeInputBudget, R, Q, K,
    Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_one,
    Polynomial.eval₂_ofNat, map_pow, map_ofNat, Nat.coe_castRingHom] using h p hp

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open Module MultidegreeLieFiltration
open scoped BigOperators

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound)

abbrev PositivePolynomialBasisIndex := Σ a : BoxedDegreeIndex bound,
  Fin (finrank ℚ (M.filtration.positiveCoefficientLayer a))

noncomputable def positivePolynomialBasis (p : ℝ) :
    Basis M.PositivePolynomialBasisIndex ℚ M.filtration.positivePolynomialAlgebra :=
  M.filtration.positivePolynomialBasis (M.positiveCoefficientBasis p)

theorem positivePolynomialBasisIndex_card_le (p : ℝ) :
    Fintype.card M.PositivePolynomialBasisIndex ≤ 2 ^ (∑ i, bound i) * d := by
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  rw [← finrank_eq_card_basis (M.positivePolynomialBasis p)]
  simpa only [finrank_eq_card_basis D.basis, Fintype.card_fin] using
    M.filtration.positivePolynomial_finrank_le_total

omit [DecidableEq σ] in
theorem positiveCoefficientBasis_card_le (a : BoxedDegreeIndex bound) :
    finrank ℚ (M.filtration.positiveCoefficientLayer a) ≤ d := by
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  simpa only [finrank_eq_card_basis D.basis, Fintype.card_fin] using
    (M.filtration.positiveCoefficientLayer a).finrank_le

omit [DecidableEq σ] in
theorem positivePolynomialBasis_structure_height {p : ℝ} (hM : M.ComplexityLE p)
    (i j k : M.PositivePolynomialBasisIndex) :
    RationalHeightLE (lieStructureConstants (M.positivePolynomialBasis p) i j k)
      (squarefreeStructureHeight d ⌈Real.exp p⌉₊) := by
  have h := M.filtration.positivePolynomialBasis_structure_height
    (M.positiveCoefficientBasis p) D.basis (one_le_ceil_exp p)
    (M.positiveCoefficientBasis_height hM)
    (fun i j k => rationalHeightLE_ceil_exp (hM.1.2.2.1 i j k))
    (fun a => by simpa only [Fintype.card_fin] using M.positiveCoefficientBasis_card_le a) i j k
  simpa only [positivePolynomialBasis, Fintype.card_fin] using h

omit [DecidableEq σ] in
theorem positivePolynomialBasis_evaluation_height {p : ℝ} (hM : M.ComplexityLE p)
    (i : M.PositivePolynomialBasisIndex) (k : Fin d) :
    RationalHeightLE (D.basis.repr
      (M.filtration.positivePolynomialEvaluation (M.positivePolynomialBasis p i)) k) ⌈Real.exp p⌉₊ := by
  change RationalHeightLE (D.basis.repr
    (M.filtration.positivePolynomialEvaluation
      (M.filtration.positivePolynomialBasis (M.positiveCoefficientBasis p) i)) k) _
  rw [M.filtration.positivePolynomialBasis_evaluation]
  exact M.positiveCoefficientBasis_height hM i.1 i.2 k

noncomputable def positivePolynomialFinBasis (p : ℝ) :
    Basis (Fin (Fintype.card M.PositivePolynomialBasisIndex)) ℚ M.filtration.positivePolynomialAlgebra :=
  (M.positivePolynomialBasis p).reindex (Fintype.equivFin M.PositivePolynomialBasisIndex)

theorem positivePolynomialFinBasis_structure_height {p : ℝ} (hM : M.ComplexityLE p) (i j k) :
    RationalHeightLE (lieStructureConstants (M.positivePolynomialFinBasis p) i j k)
      (squarefreeStructureHeight d ⌈Real.exp p⌉₊) := by
  rw [positivePolynomialFinBasis, lieStructureConstants_reindex]
  exact M.positivePolynomialBasis_structure_height hM _ _ _

theorem positivePolynomialFinBasis_evaluation_height {p : ℝ} (hM : M.ComplexityLE p) (i k) :
    RationalHeightLE (D.basis.repr
      (M.filtration.positivePolynomialEvaluation (M.positivePolynomialFinBasis p i)) k) ⌈Real.exp p⌉₊ := by
  rw [positivePolynomialFinBasis, Basis.reindex_apply]
  exact M.positivePolynomialBasis_evaluation_height hM _ _

theorem positivePolynomialFinBasis_multidegree_height (p : ℝ) (a : σ → ℕ) (j k) :
    RationalHeightLE ((M.positivePolynomialFinBasis p).repr
      (M.filtration.positivePolynomialMultidegreeBasis (M.positiveCoefficientBasis p) a j).val k) 1 := by
  rw [positivePolynomialFinBasis, Basis.repr_reindex_apply]
  exact M.filtration.positivePolynomialMultidegreeBasis_height (M.positiveCoefficientBasis p) a j _

theorem positivePolynomialFinBasis_degree_height (p : ℝ) (n : ℕ) (j k) :
    RationalHeightLE ((M.positivePolynomialFinBasis p).repr
      (M.filtration.positivePolynomialDegreeBasis (M.positiveCoefficientBasis p) n j).val k) 1 := by
  rw [positivePolynomialFinBasis, Basis.repr_reindex_apply]
  exact M.filtration.positivePolynomialDegreeBasis_height (M.positiveCoefficientBasis p) n j _

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open Module MultidegreeLieFiltration VectorPolynomial

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound) (J : Set (σ →₀ ℕ)) [DecidablePred (· ∈ J)]
  (hJ : IsLowerSet J)

abbrev PositivePolynomialDownsetIndex :=
  {j : M.PositivePolynomialBasisIndex // j ∉ {k | boxedDegreeMonomial k.1 ∉ J}}

noncomputable def positivePolynomialDownsetBasis (p : ℝ) :
    Basis (M.PositivePolynomialDownsetIndex J) ℚ
      (M.filtration.positivePolynomialAlgebra ⧸
        restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra J hJ) :=
  M.filtration.positivePolynomialDownsetBasis (M.positiveCoefficientBasis p) J hJ

noncomputable def positivePolynomialDownsetFinBasis (p : ℝ) :
    Basis (Fin (Fintype.card (M.PositivePolynomialDownsetIndex J))) ℚ
      (M.filtration.positivePolynomialAlgebra ⧸
        restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra J hJ) :=
  (M.positivePolynomialDownsetBasis J hJ p).reindex (Fintype.equivFin _)

theorem positivePolynomialDownsetIndex_card_le :
    Fintype.card (M.PositivePolynomialDownsetIndex J) ≤
      Fintype.card M.PositivePolynomialBasisIndex := Fintype.card_subtype_le _

omit [DecidableEq σ] [DecidablePred (· ∈ J)] in
theorem positivePolynomialDownsetBasis_structure (p : ℝ) (i j k) :
    lieStructureConstants (M.positivePolynomialDownsetBasis J hJ p) i j k =
      lieStructureConstants (M.positivePolynomialBasis p) i.val j.val k.val := by
  exact supportedQuotientBasis_lieStructure _ _ _
    (M.filtration.positivePolynomialDownsetIdeal_eq_span (M.positiveCoefficientBasis p) J hJ) i j k

theorem positivePolynomialDownsetFinBasis_multidegree_height (p : ℝ) (a : σ → ℕ) (j k) :
    RationalHeightLE ((M.positivePolynomialDownsetFinBasis J hJ p).repr
      (M.filtration.positivePolynomialDownsetMultidegreeBasis (M.positiveCoefficientBasis p) J hJ a j).val k) 1 := by
  rw [positivePolynomialDownsetFinBasis, Basis.repr_reindex_apply]
  exact M.filtration.positivePolynomialDownsetMultidegreeBasis_height
    (M.positiveCoefficientBasis p) J hJ a j _

theorem positivePolynomialDownsetFinBasis_degree_height (p : ℝ) (n : ℕ) (j k) :
    RationalHeightLE ((M.positivePolynomialDownsetFinBasis J hJ p).repr
      (M.filtration.positivePolynomialDownsetDegreeBasis (M.positiveCoefficientBasis p) J hJ n j).val k) 1 := by
  rw [positivePolynomialDownsetFinBasis, Basis.repr_reindex_apply]
  exact M.filtration.positivePolynomialDownsetDegreeBasis_height
    (M.positiveCoefficientBasis p) J hJ n j _

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open Module NilpotentLieBCHGroup
open scoped BigOperators

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound)

def PositivePolynomialGridStable (p : ℝ) (B : ℕ) : Prop :=
  ∀ x ∈ coordinateGridModule (M.positivePolynomialBasis p) B,
    ∀ y ∈ coordinateGridModule (M.positivePolynomialBasis p) B,
      lieBCH (∑ i, bound i) x y ∈ coordinateGridModule (M.positivePolynomialBasis p) B

noncomputable def positivePolynomialLattice (p : ℝ) (B : ℕ)
    (hstable : M.PositivePolynomialGridStable p B) :
    Subgroup M.filtration.positivePolynomialMultidegree.ordinary.Group :=
  coordinateGridBCHSubgroup (M.positivePolynomialBasis p) B
    M.filtration.positivePolynomialMultidegree.ordinary.lowerCentralSeries_eq_bot hstable

theorem positivePolynomialLattice_coordinates (p : ℝ) (B : ℕ)
    (hstable : M.PositivePolynomialGridStable p B) :
    bchSubgroupCoordinates (M.positivePolynomialBasis p) (M.positivePolynomialLattice p B hstable) =
      scaledIntegerGrid B := coordinateGridBCHSubgroup_coordinates _ _ _ hstable

noncomputable def positivePolynomialEvaluationDenominator (p : ℝ) : ℕ :=
  D.grid * matrixDenominator (LinearMap.toMatrix (M.positivePolynomialBasis p) D.basis
    M.filtration.positivePolynomialEvaluation.toLinearMap)

theorem positivePolynomialEvaluationDenominator_pos (p : ℝ) :
    0 < M.positivePolynomialEvaluationDenominator p :=
  Nat.mul_pos D.grid_pos (matrixDenominator_pos _)

theorem positivePolynomialLattice_maps (p : ℝ) (B : ℕ)
    (hstable : M.PositivePolynomialGridStable p B)
    (hdiv : M.positivePolynomialEvaluationDenominator p ∣ B) :
    M.positivePolynomialLattice p B hstable ≤
      D.lattice.comap (mapOfSteps M.filtration.positivePolynomialEvaluation) := by
  classical
  intro g hg
  apply (bchSubgroupCoordinates_repr (M.positivePolynomialBasis p)
    (D.lattice.comap (mapOfSteps M.filtration.positivePolynomialEvaluation)) g).mp
  rw [bchSubgroupCoordinates_comap_of_steps (M.positivePolynomialBasis p) D.basis]
  apply D.inner_grid
  apply matrix_mulVec_fine_grid
  apply scaledIntegerGrid_subset_of_dvd hdiv
  rw [← M.positivePolynomialLattice_coordinates p B hstable]
  exact (bchSubgroupCoordinates_repr (M.positivePolynomialBasis p)
    (M.positivePolynomialLattice p B hstable) g).mpr hg

theorem exists_positivePolynomial_stable_grid {p : ℝ} (hM : M.ComplexityLE p) :
    ∃ B : ℕ, 0 < B ∧ M.positivePolynomialEvaluationDenominator p ∣ B ∧
      B ≤ bchIntegralDenominatorBound (∑ i, bound i) *
        squarefreeStructureHeight d ⌈Real.exp p⌉₊ ^ (Fintype.card M.PositivePolynomialBasisIndex ^ 3) *
        M.positivePolynomialEvaluationDenominator p ∧ M.PositivePolynomialGridStable p B :=
  exists_bch_stable_integral_grid (M.positivePolynomialBasis p)
    M.filtration.positivePolynomialMultidegree.ordinary.lowerCentralSeries_eq_bot
    (M.positivePolynomialEvaluationDenominator p) (M.positivePolynomialEvaluationDenominator_pos p)
    (M.positivePolynomialBasis_structure_height hM)

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open scoped BigOperators

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound)

noncomputable def positivePolynomialModel (p : ℝ) (B : ℕ) (hB : 0 < B)
    (hstable : M.PositivePolynomialGridStable p B) :
    RationalFilteredNilmanifold M.filtration.positivePolynomialAlgebra
      (∑ i, bound i) (Fintype.card M.PositivePolynomialBasisIndex) where
  filtration := M.filtration.positivePolynomialMultidegree.ordinary
  basis := M.positivePolynomialFinBasis p
  layerBasis i := M.filtration.positivePolynomialDegreeBasis (M.positiveCoefficientBasis p) (i.val + 1)
  lattice := M.positivePolynomialLattice p B hstable
  grid := B
  grid_pos := hB
  inner_grid := by
    apply bchSubgroup_inner_grid_reindex
    rw [M.positivePolynomialLattice_coordinates]
  outer_grid := by
    apply bchSubgroup_outer_grid_reindex
    rw [M.positivePolynomialLattice_coordinates]
    exact fun _ hx => scaledIntegerGrid_mem_denominatorGrid B B hx

noncomputable def positivePolynomialModelMultidegree (p : ℝ) (B : ℕ) (hB : 0 < B)
    (hstable : M.PositivePolynomialGridStable p B) :
    (M.positivePolynomialModel p B hB hstable).MultidegreeStructure bound where
  filtration := M.filtration.positivePolynomialMultidegree
  ordinary := rfl
  basis a := M.filtration.positivePolynomialMultidegreeBasis (M.positiveCoefficientBasis p)
    (fun i => (a i).val)

theorem positivePolynomialModel_complexity {p q : ℝ} (hM : M.ComplexityLE p)
    (B : ℕ) (hB : 0 < B) (hstable : M.PositivePolynomialGridStable p B)
    (hq : 0 ≤ q) (hd : (Fintype.card M.PositivePolynomialBasisIndex : ℝ) ≤ q)
    (hBq : (B : ℝ) ≤ Real.exp q)
    (hHq : (squarefreeStructureHeight d ⌈Real.exp p⌉₊ : ℝ) ≤ Real.exp q) :
    (M.positivePolynomialModelMultidegree p B hB hstable).ComplexityLE q := by
  have hone : ((1 : ℕ) : ℝ) ≤ Real.exp q := by
    rw [Nat.cast_one]
    exact Real.one_le_exp hq
  refine ⟨⟨hd, hBq, ?_, ?_⟩, ?_⟩
  · intro i j k
    exact rationalLogHeight_le_of_height (M.positivePolynomialFinBasis_structure_height hM i j k) hHq
  · intro i j k
    exact rationalLogHeight_le_of_height (M.positivePolynomialFinBasis_degree_height p (i.val + 1) j k) hone
  · intro a j k
    exact rationalLogHeight_le_of_height
      (M.positivePolynomialFinBasis_multidegree_height p (fun i => (a i).val) j k) hone

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open scoped BigOperators
open NilpotentLieBCHGroup

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound)

theorem positivePolynomialEvaluationDenominator_le_exp {p : ℝ} (hM : M.ComplexityLE p) :
    (M.positivePolynomialEvaluationDenominator p : ℝ) ≤
      Real.exp (positivePolynomialDenominatorBudget (∑ i, bound i) p) := by
  classical
  have hp : 0 ≤ p := (Nat.cast_nonneg d).trans hM.1.1
  let t := ∑ i, bound i
  have hSQ := squarefreeInputBudget_le_positive t hp
  have hpQ : p ≤ positivePolynomialInputBudget t p :=
    (le_squarefreeInputBudget t hp).trans hSQ
  have hp1Q : p + 1 ≤ positivePolynomialInputBudget t p :=
    le_add_of_nonneg_right (squarefreeInputBudget_nonneg t hp)
  have hQ := positivePolynomialInputBudget_nonneg t hp
  have hNQ : (Fintype.card M.PositivePolynomialBasisIndex : ℝ) ≤
      positivePolynomialInputBudget t p := by
    apply le_trans _ hSQ
    calc
      _ ≤ (2 : ℝ) ^ t * d := by exact_mod_cast M.positivePolynomialBasisIndex_card_le p
      _ ≤ (2 : ℝ) ^ t * p := mul_le_mul_of_nonneg_left hM.1.1 (by positivity)
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  have hA : ∀ i j, RationalHeightLE
      (LinearMap.toMatrix (M.positivePolynomialBasis p) D.basis
        M.filtration.positivePolynomialEvaluation.toLinearMap i j) ⌈Real.exp p⌉₊ := by
    intro i j
    rw [LinearMap.toMatrix_apply]
    exact M.positivePolynomialBasis_evaluation_height hM j i
  have hden := matrixDenominator_allowance_le_exp _ D.grid ⌈Real.exp p⌉₊ hA hQ
    (by simpa only [Fintype.card_fin] using hM.1.1.trans hpQ) hNQ
    ((ceil_exp_le_exp_add_one hp).trans (Real.exp_le_exp.mpr hp1Q))
    (hM.1.2.1.trans (Real.exp_le_exp.mpr hpQ))
  exact hden.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left hQ))

theorem exists_controlled_positivePolynomial_model {p : ℝ} (hM : M.ComplexityLE p) :
    ∃ (B : ℕ) (hB : 0 < B) (hstable : M.PositivePolynomialGridStable p B),
      (M.positivePolynomialModelMultidegree p B hB hstable).ComplexityLE
        (positivePolynomialModelBudget (∑ i, bound i) p) ∧
      M.positivePolynomialLattice p B hstable ≤
        D.lattice.comap (mapOfSteps M.filtration.positivePolynomialEvaluation) := by
  have hp : 0 ≤ p := (Nat.cast_nonneg d).trans hM.1.1
  let t := ∑ i, bound i
  have hSR := (squarefreeInputBudget_le_positive t hp).trans
    (positivePolynomialInputBudget_le_denominator t p)
  have hR := (positivePolynomialInputBudget_nonneg t hp).trans
    (positivePolynomialInputBudget_le_denominator t p)
  have hRT := positivePolynomialDenominatorBudget_le_model t hp
  have hNR : (Fintype.card M.PositivePolynomialBasisIndex : ℝ) ≤
      positivePolynomialDenominatorBudget t p := by
    apply le_trans _ hSR
    calc
      _ ≤ (2 : ℝ) ^ t * d := by exact_mod_cast M.positivePolynomialBasisIndex_card_le p
      _ ≤ (2 : ℝ) ^ t * p := mul_le_mul_of_nonneg_left hM.1.1 (by positivity)
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  have hHR : (squarefreeStructureHeight d ⌈Real.exp p⌉₊ : ℝ) ≤
      Real.exp (positivePolynomialDenominatorBudget t p) :=
    (squarefreeStructureHeight_ceil_exp d hp hM.1.1).trans
      (Real.exp_le_exp.mpr ((le_add_of_nonneg_left (mul_nonneg (by positivity) hp)).trans hSR))
  obtain ⟨B, hB, hdiv, hraw, hstable⟩ := M.exists_positivePolynomial_stable_grid hM
  refine ⟨B, hB, hstable, ?_, M.positivePolynomialLattice_maps p B hstable hdiv⟩
  apply M.positivePolynomialModel_complexity hM B hB hstable (hR.trans hRT) (hNR.trans hRT)
  · apply (Nat.cast_le.mpr hraw).trans
    exact (integral_grid_allowance_le_exp (bchIntegralDenominatorBound t)
      (Fintype.card M.PositivePolynomialBasisIndex) _ _ hR hNR hHR
      (M.positivePolynomialEvaluationDenominator_le_exp hM)).trans
        (Real.exp_le_exp.mpr (le_add_of_nonneg_left hR))
  · exact hHR.trans (Real.exp_le_exp.mpr hRT)

theorem exists_positivePolynomial_model_uniform (t : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [Fintype σ] [DecidableEq σ]
      [LieRing L] [LieAlgebra ℚ L] {s d : ℕ} {D : RationalFilteredNilmanifold L s d}
      {bound : σ → ℕ} (M : D.MultidegreeStructure bound) {p : ℝ},
      (∑ i, bound i) = t → M.ComplexityLE p →
      ∃ (B : ℕ) (hB : 0 < B) (hstable : M.PositivePolynomialGridStable p B),
        (M.positivePolynomialModelMultidegree p B hB hstable).ComplexityLE ((p + C) ^ C) ∧
        M.positivePolynomialLattice p B hstable ≤
          D.lattice.comap (mapOfSteps M.filtration.positivePolynomialEvaluation) := by
  obtain ⟨C, hC, hbudget⟩ := exists_positivePolynomialModel_budget t
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ _ _ s d D bound M p ht hM
  obtain ⟨B, hB, hstable, hmodel, hmap⟩ := M.exists_controlled_positivePolynomial_model hM
  refine ⟨B, hB, hstable, hmodel.mono _ ?_, hmap⟩
  rw [ht]
  exact hbudget p ((Nat.cast_nonneg d).trans hM.1.1)

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open Module MultidegreeLieFiltration VectorPolynomial
open scoped BigOperators

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound) (J : Set (σ →₀ ℕ)) [DecidablePred (· ∈ J)]
  (hJ : IsLowerSet J)

noncomputable def positivePolynomialDownsetLattice (p : ℝ) (B : ℕ)
    (hstable : M.PositivePolynomialGridStable p B) :
    Subgroup (M.filtration.positivePolynomialDownsetQuotient J hJ).ordinary.Group :=
  (M.positivePolynomialLattice p B hstable).map
    (M.filtration.positivePolynomialMultidegree.ordinary.quotientStepHom
      (restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra J hJ)
      (by rw [M.filtration.positivePolynomialMultidegree.ordinary.terminal]; exact bot_le))

theorem positivePolynomialDownsetLattice_coordinates (p : ℝ) (B : ℕ)
    (hstable : M.PositivePolynomialGridStable p B) :
    bchSubgroupCoordinates (M.positivePolynomialDownsetBasis J hJ p)
      (M.positivePolynomialDownsetLattice J hJ p B hstable) = scaledIntegerGrid B := by
  exact M.filtration.positivePolynomialMultidegree.ordinary.quotientStep_exact_grid_supported
    (M.positivePolynomialBasis p)
    (restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra J hJ) _
    {j | boxedDegreeMonomial j.1 ∉ J}
    (M.filtration.positivePolynomialDownsetIdeal_eq_span (M.positiveCoefficientBasis p) J hJ)
    (M.positivePolynomialLattice p B hstable) B (M.positivePolynomialLattice_coordinates p B hstable)

noncomputable def positivePolynomialDownsetModel (p : ℝ) (B : ℕ) (hB : 0 < B)
    (hstable : M.PositivePolynomialGridStable p B) :
    RationalFilteredNilmanifold
      (M.filtration.positivePolynomialAlgebra ⧸
        restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra J hJ)
      (∑ i, bound i) (Fintype.card (M.PositivePolynomialDownsetIndex J)) where
  filtration := (M.filtration.positivePolynomialDownsetQuotient J hJ).ordinary
  basis := M.positivePolynomialDownsetFinBasis J hJ p
  layerBasis i := M.filtration.positivePolynomialDownsetDegreeBasis
    (M.positiveCoefficientBasis p) J hJ (i.val + 1)
  lattice := M.positivePolynomialDownsetLattice J hJ p B hstable
  grid := B
  grid_pos := hB
  inner_grid := by
    apply bchSubgroup_inner_grid_reindex
    rw [M.positivePolynomialDownsetLattice_coordinates]
  outer_grid := by
    apply bchSubgroup_outer_grid_reindex
    rw [M.positivePolynomialDownsetLattice_coordinates]
    exact fun _ hx => scaledIntegerGrid_mem_denominatorGrid B B hx

noncomputable def positivePolynomialDownsetModelMultidegree (p : ℝ) (B : ℕ) (hB : 0 < B)
    (hstable : M.PositivePolynomialGridStable p B) :
    (M.positivePolynomialDownsetModel J hJ p B hB hstable).MultidegreeStructure bound where
  filtration := M.filtration.positivePolynomialDownsetQuotient J hJ
  ordinary := rfl
  basis a := M.filtration.positivePolynomialDownsetMultidegreeBasis
    (M.positiveCoefficientBasis p) J hJ (fun i => (a i).val)

theorem positivePolynomialDownsetModel_complexity (p q : ℝ) (B : ℕ) (hB : 0 < B)
    (hstable : M.PositivePolynomialGridStable p B)
    (hE : (M.positivePolynomialModel p B hB hstable).GeometryComplexityLE q) :
    (M.positivePolynomialDownsetModelMultidegree J hJ p B hB hstable).ComplexityLE q := by
  have hq : 0 ≤ q := (Nat.cast_nonneg _).trans hE.1
  have hone : ((1 : ℕ) : ℝ) ≤ Real.exp q := by simpa only [Nat.cast_one] using Real.one_le_exp hq
  have hc (i j k : M.PositivePolynomialBasisIndex) :
      rationalLogHeight (lieStructureConstants (M.positivePolynomialBasis p) i j k) ≤ q := by
    have h := hE.2.2.1 ((Fintype.equivFin _) i) ((Fintype.equivFin _) j) ((Fintype.equivFin _) k)
    simpa only [positivePolynomialModel, positivePolynomialFinBasis, lieStructureConstants_reindex,
      Equiv.symm_apply_apply] using h
  refine ⟨⟨(Nat.cast_le.mpr (M.positivePolynomialDownsetIndex_card_le J)).trans hE.1,
    hE.2.1, ?_, ?_⟩, ?_⟩
  · intro i j k
    change rationalLogHeight (lieStructureConstants (M.positivePolynomialDownsetFinBasis J hJ p) i j k) ≤ q
    rw [positivePolynomialDownsetFinBasis, lieStructureConstants_reindex,
      M.positivePolynomialDownsetBasis_structure]
    exact hc _ _ _
  · intro i j k
    exact rationalLogHeight_le_of_height
      (M.positivePolynomialDownsetFinBasis_degree_height J hJ p (i.val + 1) j k) hone
  · intro a j k
    exact rationalLogHeight_le_of_height
      (M.positivePolynomialDownsetFinBasis_multidegree_height J hJ p (fun i => (a i).val) j k) hone

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open NilpotentLieBCHGroup
open scoped TensorProduct NNReal

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound)

theorem positivePolynomialEvaluation_metric_bound {p q : ℝ} (hM : M.ComplexityLE p)
    (hpq : p ≤ q) (hdim : (Fintype.card M.PositivePolynomialBasisIndex : ℝ) ≤ q) :
    (coordinateLipschitzBound d (Fintype.card M.PositivePolynomialBasisIndex) ⌈Real.exp p⌉₊ : ℝ) ≤
      Real.exp ((q + 3) ^ 2) := by
  have hp : 0 ≤ p := (Nat.cast_nonneg d).trans hM.1.1
  have hq : 0 ≤ q := hp.trans hpq
  have hH : (⌈Real.exp p⌉₊ : ℝ) ≤ Real.exp (q + 1) :=
    (ceil_exp_le_exp_add_one hp).trans (Real.exp_le_exp.mpr (by linarith))
  have h := coordinateLipschitzBound_le_exp d (Fintype.card M.PositivePolynomialBasisIndex)
    ⌈Real.exp p⌉₊ (p := q + 1) (by linarith) (by linarith [hM.1.1]) (by linarith) hH
  have heq : q + 1 + 2 = q + 3 := by ring
  simpa only [heq] using h

noncomputable def positivePolynomialEvaluationCosetMap (p : ℝ) (B : ℕ) (hB : 0 < B)
    (hstable : M.PositivePolynomialGridStable p B)
    (hmap : M.positivePolynomialLattice p B hstable ≤
      D.lattice.comap (mapOfSteps M.filtration.positivePolynomialEvaluation)) :
    (M.positivePolynomialModel p B hB hstable).Space → D.Space :=
  cosetMap _ _
    (realificationMap (hnil := M.filtration.positivePolynomialMultidegree.ordinary.lowerCentralSeries_eq_bot)
      (hM := D.filtration.lowerCentralSeries_eq_bot) M.filtration.positivePolynomialEvaluation)
    (realificationMap_subgroup M.filtration.positivePolynomialEvaluation _ _ hmap)

theorem positivePolynomialEvaluationCosetMap_mk (p : ℝ) (B : ℕ) (hB : 0 < B)
    (hstable : M.PositivePolynomialGridStable p B)
    (hmap : M.positivePolynomialLattice p B hstable ≤
      D.lattice.comap (mapOfSteps M.filtration.positivePolynomialEvaluation)) (g) :
    M.positivePolynomialEvaluationCosetMap p B hB hstable hmap (QuotientGroup.mk g) =
      QuotientGroup.mk (realificationMap
        (hnil := M.filtration.positivePolynomialMultidegree.ordinary.lowerCentralSeries_eq_bot)
        (hM := D.filtration.lowerCentralSeries_eq_bot) M.filtration.positivePolynomialEvaluation g) := rfl

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [TopologicalSpace (ℝ ⊗[ℚ] M.filtration.positivePolynomialAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] M.filtration.positivePolynomialAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] M.filtration.positivePolynomialAlgebra)]
  [T2Space (ℝ ⊗[ℚ] M.filtration.positivePolynomialAlgebra)]

theorem positivePolynomialEvaluationCosetMap_lipschitz {p : ℝ} (hM : M.ComplexityLE p)
    (B : ℕ) (hB : 0 < B) (hstable : M.PositivePolynomialGridStable p B)
    (hmap : M.positivePolynomialLattice p B hstable ≤
      D.lattice.comap (mapOfSteps M.filtration.positivePolynomialEvaluation)) :
    letI := (M.positivePolynomialModel p B hB hstable).metricSpace
    letI := D.metricSpace
    LipschitzWith (coordinateLipschitzBound d (Fintype.card M.PositivePolynomialBasisIndex) ⌈Real.exp p⌉₊)
      (M.positivePolynomialEvaluationCosetMap p B hB hstable hmap) := by
  let := (M.positivePolynomialModel p B hB hstable).metricSpace
  let := D.metricSpace
  have h := lipschitz_realificationMap_quotient
    (M.positivePolynomialModel p B hB hstable).basis D.basis
    M.filtration.positivePolynomialEvaluation
    (M.positivePolynomialLattice p B hstable) D.lattice hmap B D.grid hB D.grid_pos
    (M.positivePolynomialModel p B hB hstable).outer_grid D.outer_grid ⌈Real.exp p⌉₊
    (fun k i => M.positivePolynomialFinBasis_evaluation_height hM i k)
  simp only [Fintype.card_fin] at h
  convert h using 1
  rfl

theorem exists_positivePolynomial_observable_pullback {p q : ℝ} (hM : M.ComplexityLE p)
    (hpq : p ≤ q) (hdim : (Fintype.card M.PositivePolynomialBasisIndex : ℝ) ≤ q)
    (B : ℕ) (hB : 0 < B) (hstable : M.PositivePolynomialGridStable p B)
    (hmap : M.positivePolynomialLattice p B hstable ≤
      D.lattice.comap (mapOfSteps M.filtration.positivePolynomialEvaluation))
    (u : D.Space → ℂ) (ℓ : ℝ≥0) (hℓ : (ℓ : ℝ) ≤ Real.exp q)
    (hu : letI := D.metricSpace; LipschitzWith ℓ u) :
    ∃ K : ℝ≥0, (K : ℝ) ≤ Real.exp (q + (q + 3) ^ 2) ∧
      (letI := (M.positivePolynomialModel p B hB hstable).metricSpace
       LipschitzWith K (u ∘ M.positivePolynomialEvaluationCosetMap p B hB hstable hmap)) := by
  let := D.metricSpace
  let := (M.positivePolynomialModel p B hB hstable).metricSpace
  let C := coordinateLipschitzBound d (Fintype.card M.PositivePolynomialBasisIndex) ⌈Real.exp p⌉₊
  refine ⟨ℓ * C, ?_, hu.comp (M.positivePolynomialEvaluationCosetMap_lipschitz hM B hB hstable hmap)⟩
  calc
    (ℓ * C : ℝ≥0) ≤ Real.exp q * Real.exp ((q + 3) ^ 2) :=
      mul_le_mul hℓ (M.positivePolynomialEvaluation_metric_bound hM hpq hdim)
        C.coe_nonneg (Real.exp_nonneg _)
    _ = _ := (Real.exp_add _ _).symm

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open NilpotentLieBCHGroup
open scoped BigOperators

theorem exists_positivePolynomial_downset_models_uniform (t : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [Fintype σ] [DecidableEq σ]
      [LieRing L] [LieAlgebra ℚ L] {s d : ℕ} {D : RationalFilteredNilmanifold L s d}
      {bound : σ → ℕ} (M : D.MultidegreeStructure bound) {p : ℝ},
      (∑ i, bound i) = t → M.ComplexityLE p →
      ∀ (J K : Set (σ →₀ ℕ)) [DecidablePred (· ∈ J)] [DecidablePred (· ∈ K)]
        (hJ : IsLowerSet J) (hK : IsLowerSet K),
      (∀ a, a ≠ 0 → a ∉ J ∪ K → M.filtration.layer (fun i => a i) = ⊥) →
      ∃ (B : ℕ) (hB : 0 < B) (hstable : M.PositivePolynomialGridStable p B),
        (M.positivePolynomialModelMultidegree p B hB hstable).ComplexityLE ((p + C) ^ C) ∧
        (M.positivePolynomialDownsetModelMultidegree J hJ p B hB hstable).ComplexityLE ((p + C) ^ C) ∧
        (M.positivePolynomialDownsetModelMultidegree K hK p B hB hstable).ComplexityLE ((p + C) ^ C) ∧
        M.positivePolynomialLattice p B hstable ≤
          D.lattice.comap (mapOfSteps M.filtration.positivePolynomialEvaluation) ∧
        Function.Injective (fun x =>
          (M.filtration.positivePolynomialDownsetCosetMap J hJ (M.positivePolynomialLattice p B hstable) x,
            M.filtration.positivePolynomialDownsetCosetMap K hK (M.positivePolynomialLattice p B hstable) x)) := by
  obtain ⟨C, hC, hmodels⟩ := exists_positivePolynomial_model_uniform t
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ _ _ s d D bound M p ht hM J K _ _ hJ hK hcover
  obtain ⟨B, hB, hstable, hmodel, heval⟩ := hmodels M ht hM
  refine ⟨B, hB, hstable, hmodel,
    M.positivePolynomialDownsetModel_complexity J hJ p _ B hB hstable hmodel.1,
    M.positivePolynomialDownsetModel_complexity K hK p _ B hB hstable hmodel.1, heval, ?_⟩
  exact M.filtration.positivePolynomial_downset_coset_pair_injective
    (M.positiveCoefficientBasis p) J K hJ hK hcover (M.positivePolynomialLattice p B hstable) B
    (M.positivePolynomialLattice_coordinates p B hstable)

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.ControlledLayerOneCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped TensorProduct

variable {σ ι L : Type*} [Fintype ι]
  [LieRing L] [LieAlgebra ℚ L] {s a d : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (w : σ → ℕ) (hw : ∀ i, 0 < w i)
  (U : Submodule ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))
  (b : Basis (Fin d) ℝ (F.RealFirstCoefficientModule w ⧸
    F.realFirstCoefficientFastSubmodule w hw U))
  (ha : a ≤ d) (η : (Fin a → ℝ) ≃ₗ[ℝ] (ℝ ⊗[ℚ] (L ⧸ F.layer 2)))
  (hη : ∀ x, η (fun i => b.equivFun x (Fin.castLE ha i)) = F.realFastCoefficientHorizontal w hw U x)

include hη

omit [Fintype ι] in
theorem layerOne_equiv_symm_coordinates (x : ℝ ⊗[ℚ] (L ⧸ F.layer 2)) :
    η.symm x = fun i => b.equivFun ((F.realFirstCoefficientFastSubmodule w hw U).mkQ
      (F.realFirstCoefficientHorizontalSection w x)) (Fin.castLE ha i) := by
  apply η.injective
  rw [LinearEquiv.apply_symm_apply, hη]
  exact (F.realFirstCoefficientHorizontal_section w x).symm

omit [Fintype ι] in
theorem layerOne_equiv_representative
    (R : (Fin d → ℝ) →ₗ[ℝ] F.RealFirstCoefficientModule w)
    (hR : ∀ y, (F.realFirstCoefficientFastSubmodule w hw U).mkQ (R y) = b.equivFun.symm y)
    (x : Fin a → ℝ) :
    η x = F.realFirstCoefficientHorizontal w (R (extendInitialCoordinates x)) := by
  have h := hη (b.equivFun.symm (extendInitialCoordinates x))
  simp only [LinearEquiv.apply_symm_apply, extendInitialCoordinates_castLE] at h
  rw [← hR] at h
  exact h

theorem layerOne_equiv_grid (l m : ℕ)
    (R : (Fin d → ℝ) →ₗ[ℝ] F.RealFirstCoefficientModule w)
    (hR : ∀ y, (F.realFirstCoefficientFastSubmodule w hw U).mkQ (R y) = b.equivFun.symm y)
    (hgrid : ∀ y, y ∈ realDenominatorGrid l → F.FirstCoefficientGrid e ω hF w m (R y))
    (x : Fin a → ℝ) (hx : x ∈ realDenominatorGrid l) :
    ((F.layerOneBasis e ω hF).baseChange ℝ).equivFun (η x) ∈ realDenominatorGrid m := by
  rw [F.layerOne_equiv_representative w hw U b ha η hη R hR x]
  exact F.realFirstCoefficientHorizontal_grid e ω hF w m _
    (hgrid _ (extendInitialCoordinates_grid l x hx))

theorem layerOne_equiv_symm_grid (l m : ℕ)
    (hgrid : ∀ x, F.FirstCoefficientGrid e ω hF w l x →
      b.equivFun ((F.realFirstCoefficientFastSubmodule w hw U).mkQ x) ∈ realDenominatorGrid m)
    (x : ℝ ⊗[ℚ] (L ⧸ F.layer 2))
    (hx : ((F.layerOneBasis e ω hF).baseChange ℝ).equivFun x ∈ realDenominatorGrid l) :
    η.symm x ∈ realDenominatorGrid m := by
  rw [F.layerOne_equiv_symm_coordinates w hw U b ha η hη x]
  exact realDenominatorGrid_comp m _
    (hgrid _ (F.realHorizontalSection_grid e ω hF w l x hx)) (Fin.castLE ha)

theorem layerOne_equiv_norm (C : ℝ) (hC : 0 ≤ C)
    (R : (Fin d → ℝ) →ₗ[ℝ] F.RealFirstCoefficientModule w)
    (hR : ∀ y, (F.realFirstCoefficientFastSubmodule w hw U).mkQ (R y) = b.equivFun.symm y)
    (hbound : ∀ (y : Fin d → ℝ) (M : ℝ), 0 ≤ M → (∀ j, |y j| ≤ M) →
      F.FirstCoefficientSlowBound e ω hF w (fun _ => 1) (C * M) (R y))
    (x : Fin a → ℝ) :
    ‖((F.layerOneBasis e ω hF).baseChange ℝ).equivFun (η x)‖ ≤ C * ‖x‖ := by
  rw [F.layerOne_equiv_representative w hw U b ha η hη R hR x]
  apply F.realFirstCoefficientHorizontal_bound e ω hF w (fun _ => 1)
    (mul_nonneg hC (norm_nonneg _))
  apply hbound _ ‖x‖ (norm_nonneg x)
  intro j
  exact (norm_le_pi_norm (extendInitialCoordinates x : Fin d → ℝ) j).trans
    (norm_extendInitialCoordinates_le x)

theorem layerOne_equiv_symm_norm (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ (x : F.RealFirstCoefficientModule w) (M : ℝ), 0 ≤ M →
      F.FirstCoefficientSlowBound e ω hF w (fun _ => 1) M x → ∀ j,
        |b.equivFun ((F.realFirstCoefficientFastSubmodule w hw U).mkQ x) j| ≤ C * M)
    (x : ℝ ⊗[ℚ] (L ⧸ F.layer 2)) :
    ‖η.symm x‖ ≤ C * ‖((F.layerOneBasis e ω hF).baseChange ℝ).equivFun x‖ := by
  rw [F.layerOne_equiv_symm_coordinates w hw U b ha η hη x]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg _))).mpr
  intro i
  exact hbound _ _ (norm_nonneg _) (F.realHorizontalSection_slow_bound e ω hF w
    (fun _ => 1) (by intro i; norm_num) x (norm_nonneg _) le_rfl) (Fin.castLE ha i)

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PositivePolynomialVectorOrbit
noncomputable section
namespace OAI

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

noncomputable def positivePolynomialMonomial (a : σ →₀ ℕ) (ha : a ≠ 0) :
    F.layer (fun i => a i) →ₗ[ℚ] F.positivePolynomialAlgebra where
  toFun x := ⟨monomial a x.val, F.monomial_mem_adaptedSubmodule a x.property, by
    classical
    simp [ha]⟩
  map_add' x y := by
    apply Subtype.ext
    change monomial a (x.val + y.val) = monomial a x.val + monomial a y.val
    simp [monomial, TensorProduct.tmul_add]
  map_smul' c x := by
    apply Subtype.ext
    change monomial a (c • x.val) = c • monomial a x.val
    simp [monomial]

theorem positivePolynomialMonomial_coe (a : σ →₀ ℕ) (ha : a ≠ 0)
    (x : F.layer (fun i => a i)) : (F.positivePolynomialMonomial a ha x).val = monomial a x.val := rfl

theorem positivePolynomialMonomial_mem_layer (a : σ →₀ ℕ) (ha : a ≠ 0)
    (x : F.layer (fun i => a i)) :
    F.positivePolynomialMonomial a ha x ∈ F.positivePolynomialMultidegreeLayer (fun i => a i) := by
  change monomial a x.val ∈ coefficientSupport {b : σ →₀ ℕ | (fun i => a i) ≤ fun i => b i}
  apply monomial_mem_coefficientSupport
  exact fun i => le_rfl

theorem positivePolynomialMonomial_evaluation (a : σ →₀ ℕ) (ha : a ≠ 0)
    (x : F.layer (fun i => a i)) : F.positivePolynomialEvaluation (F.positivePolynomialMonomial a ha x) = x.val := by
  change eval (fun _ : σ => (1 : ℚ)) (monomial a x.val) = _
  simp [eval_monomial, Finsupp.prod]

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial
open scoped TensorProduct

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

theorem realPositivePolynomialMap_monomial (a : σ →₀ ℕ) (ha : a ≠ 0)
    (x : ℝ ⊗[ℚ] F.layer (fun i => a i)) :
    F.realPositivePolynomialMap ((F.positivePolynomialMonomial a ha).baseChange ℝ x) =
      monomial a ((F.layer (fun i => a i)).subtype.baseChange ℝ x) := by
  classical
  induction x using TensorProduct.inductionOn with
  | tmul r y =>
    apply coefficients.injective
    ext b
    rw [LinearMap.baseChange_tmul, F.realPositivePolynomialMap_coefficient_tmul]
    change r ⊗ₜ[ℚ] coefficients (monomial a y.val) b =
      coefficients (monomial a (r ⊗ₜ[ℚ] y.val)) b
    by_cases hab : a = b
    · subst b
      simp
    · simp [hab]
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    simp [monomial, TensorProduct.tmul_add]

theorem realPositivePolynomialMonomial_mem_layer (a : σ →₀ ℕ) (ha : a ≠ 0)
    (x : ℝ ⊗[ℚ] F.layer (fun i => a i)) :
    (F.positivePolynomialMonomial a ha).baseChange ℝ x ∈
      (F.positivePolynomialMultidegreeLayer (fun i => a i)).baseChange ℝ := by
  induction x using TensorProduct.inductionOn with
  | tmul r y =>
    rw [LinearMap.baseChange_tmul]
    exact Submodule.tmul_mem_baseChange_of_mem r (F.positivePolynomialMonomial_mem_layer a ha y)
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

theorem exists_realPositivePolynomial_component
    (p : F.realification.positivePolynomialAlgebra) (a : σ →₀ ℕ) :
    ∃ x : ℝ ⊗[ℚ] F.positivePolynomialAlgebra,
      F.realPositivePolynomialTensor x = F.realification.positivePolynomialComponent a p ∧
      x ∈ (F.positivePolynomialMultidegreeLayer (fun i => a i)).baseChange ℝ := by
  classical
  by_cases ha : a = 0
  · subst a
    refine ⟨0, ?_, Submodule.zero_mem _⟩
    rw [map_zero]
    exact ((F.realification.positivePolynomialComponent_eq_zero 0 p).mpr p.property.2).symm
  · let Q := F.layer (fun i => a i)
    let c : Q.baseChange ℝ := ⟨coefficients p.val a, p.property.1 a⟩
    let y : ℝ ⊗[ℚ] Q := (realificationSubmoduleEquiv Q).symm c
    have hy : Q.subtype.baseChange ℝ y = c.val :=
      congrArg Subtype.val ((realificationSubmoduleEquiv Q).apply_symm_apply c)
    refine ⟨(F.positivePolynomialMonomial a ha).baseChange ℝ y, ?_,
      F.realPositivePolynomialMonomial_mem_layer a ha y⟩
    apply Subtype.ext
    change F.realPositivePolynomialMap ((F.positivePolynomialMonomial a ha).baseChange ℝ y) =
      monomial a (coefficients p.val a)
    rw [F.realPositivePolynomialMap_monomial, hy]

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial
open scoped TensorProduct BigOperators

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

theorem realPositivePolynomialTensor_mem_layer (a : σ → ℕ)
    {x : ℝ ⊗[ℚ] F.positivePolynomialAlgebra}
    (hx : x ∈ (F.positivePolynomialMultidegreeLayer a).baseChange ℝ) :
    F.realPositivePolynomialTensor x ∈ F.realification.positivePolynomialMultidegreeLayer a := by
  let U := F.positivePolynomialMultidegreeLayer a
  have hbase (z : ℝ ⊗[ℚ] U) :
      F.realPositivePolynomialTensor (U.subtype.baseChange ℝ z) ∈
        F.realification.positivePolynomialMultidegreeLayer a := by
    induction z using TensorProduct.inductionOn with
    | tmul r p =>
      intro b hb
      change coefficients (F.realPositivePolynomialMap
        (U.subtype.baseChange ℝ (r ⊗ₜ[ℚ] p))) b = 0
      rw [LinearMap.baseChange_tmul, F.realPositivePolynomialMap_coefficient_tmul]
      have hz : coefficients p.val.val b = 0 := p.property b hb
      change r ⊗ₜ[ℚ] coefficients p.val.val b = 0
      rw [hz, TensorProduct.tmul_zero]
    | add z w hz hw =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ hz hw
  let z := (realificationSubmoduleEquiv U).symm ⟨x, hx⟩
  have hz : U.subtype.baseChange ℝ z = x :=
    congrArg Subtype.val ((realificationSubmoduleEquiv U).apply_symm_apply ⟨x, hx⟩)
  exact hz ▸ hbase z

theorem exists_realPositivePolynomial_preimage_layer (a : σ → ℕ)
    (p : F.realification.positivePolynomialAlgebra)
    (hp : p ∈ F.realification.positivePolynomialMultidegreeLayer a) :
    ∃ x : ℝ ⊗[ℚ] F.positivePolynomialAlgebra,
      x ∈ (F.positivePolynomialMultidegreeLayer a).baseChange ℝ ∧
      F.realPositivePolynomialTensor x = p := by
  classical
  choose y hy hylayer using F.exists_realPositivePolynomial_component p
  refine ⟨∑ b ∈ (coefficients p.val).support, y b, ?_, ?_⟩
  · apply Submodule.sum_mem
    intro b hb
    have hab : a ≤ fun i => b i := by
      by_contra h
      have hz : coefficients p.val b = 0 := hp b h
      exact (Finsupp.mem_support_iff.mp hb) hz
    exact Submodule.baseChange_mono ℝ (F.positivePolynomialMultidegreeLayer_antitone hab) (hylayer b)
  · rw [map_sum]
    simp_rw [hy]
    exact F.realification.sum_positivePolynomialComponent p

theorem realPositivePolynomialTensor_surjective : Function.Surjective F.realPositivePolynomialTensor := by
  intro p
  obtain ⟨x, _, hx⟩ := F.exists_realPositivePolynomial_preimage_layer 0 p (by
    rw [F.realification.positivePolynomialMultidegreeLayer_zero]
    trivial)
  exact ⟨x, hx⟩

noncomputable def realPositivePolynomialEquiv :
    (ℝ ⊗[ℚ] F.positivePolynomialAlgebra) ≃ₗ⁅ℚ⁆ F.realification.positivePolynomialAlgebra :=
  LieEquiv.ofBijective F.realPositivePolynomialTensor
    ⟨F.realPositivePolynomialTensor_injective, F.realPositivePolynomialTensor_surjective⟩

theorem realPositivePolynomialEquiv_apply (x : ℝ ⊗[ℚ] F.positivePolynomialAlgebra) :
    F.realPositivePolynomialEquiv x = F.realPositivePolynomialTensor x := rfl

theorem realPositivePolynomialEquiv_mem_layer (a : σ → ℕ)
    (x : ℝ ⊗[ℚ] F.positivePolynomialAlgebra) :
    F.realPositivePolynomialEquiv x ∈ F.realification.positivePolynomialMultidegreeLayer a ↔
      x ∈ (F.positivePolynomialMultidegreeLayer a).baseChange ℝ := by
  constructor
  · intro hx
    obtain ⟨y, hy, heq⟩ := F.exists_realPositivePolynomial_preimage_layer a _ hx
    have hxy : y = x := F.realPositivePolynomialTensor_injective heq
    exact hxy ▸ hy
  · exact F.realPositivePolynomialTensor_mem_layer a

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

noncomputable def realPositivePolynomialOrbitTransport
    (g : F.realification.positivePolynomialMultidegree.PolynomialOrbit) :
    F.positivePolynomialMultidegree.realification.PolynomialOrbit :=
  F.positivePolynomialMultidegree.realification.polynomialOrbitOfLog
    (VectorPolynomial.map F.realPositivePolynomialEquiv.symm.toLinearMap
      (PolynomialOrbit.log F.realification.positivePolynomialMultidegree g)) (by
        intro a
        rw [coefficients_map]
        change F.realPositivePolynomialEquiv.symm _ ∈
          (F.positivePolynomialMultidegreeLayer (fun i => a i)).baseChange ℝ
        apply (F.realPositivePolynomialEquiv_mem_layer (fun i => a i) _).mp
        rw [F.realPositivePolynomialEquiv.apply_symm_apply]
        exact PolynomialOrbit.adapted F.realification.positivePolynomialMultidegree g a)

theorem realPositivePolynomialOrbitTransport_eval
    (g : F.realification.positivePolynomialMultidegree.PolynomialOrbit) (x : σ → ℤ) :
    NilpotentLieBCHGroup.mapOfSteps F.realPositivePolynomialEquiv.toLieHom
        (F.positivePolynomialMultidegree.realification.polynomialOrbitEval x
          (F.realPositivePolynomialOrbitTransport g)) =
      F.realification.positivePolynomialMultidegree.polynomialOrbitEval x g := by
  apply NilpotentLieBCHGroup.ext
  change F.realPositivePolynomialEquiv
      (eval (fun i => (x i : ℚ)) (VectorPolynomial.map F.realPositivePolynomialEquiv.symm.toLinearMap
        (PolynomialOrbit.log F.realification.positivePolynomialMultidegree g))) = _
  rw [eval_map]
  exact F.realPositivePolynomialEquiv.apply_symm_apply _

theorem realPositivePolynomialOrbitTransport_zero
    (g : F.realification.positivePolynomialMultidegree.PolynomialOrbit)
    (hg : F.realification.positivePolynomialMultidegree.polynomialOrbitEval 0 g = 1) :
    F.positivePolynomialMultidegree.realification.polynomialOrbitEval 0
      (F.realPositivePolynomialOrbitTransport g) = 1 := by
  apply NilpotentLieBCHGroup.mapOfSteps_injective F.realPositivePolynomialEquiv.toLieHom
    F.realPositivePolynomialEquiv.injective
  rw [map_one, F.realPositivePolynomialOrbitTransport_eval, hg]

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

theorem exists_realPositivePolynomial_orbit (g : F.realification.PolynomialOrbit)
    (hg : F.realification.polynomialOrbitEval 0 g = 1) :
    ∃ h : F.positivePolynomialMultidegree.realification.PolynomialOrbit,
      F.positivePolynomialMultidegree.realification.polynomialOrbitEval 0 h = 1 ∧
      ∀ x, NilpotentLieBCHGroup.realificationMap
          (hnil := F.positivePolynomialMultidegree.ordinary.lowerCentralSeries_eq_bot)
          (hM := F.ordinary.lowerCentralSeries_eq_bot) F.positivePolynomialEvaluation
          (F.positivePolynomialMultidegree.realification.polynomialOrbitEval x h) =
        F.realification.polynomialOrbitEval x g := by
  obtain ⟨q, hqzero, hq⟩ := F.realification.exists_positivePolynomial_orbit g hg
  refine ⟨F.realPositivePolynomialOrbitTransport q,
    F.realPositivePolynomialOrbitTransport_zero q hqzero, ?_⟩
  intro x
  apply NilpotentLieBCHGroup.ext
  have htransport := congrArg NilpotentLieBCHGroup.coord
    (F.realPositivePolynomialOrbitTransport_eval q x)
  have hprojection := congrArg NilpotentLieBCHGroup.coord (hq x)
  calc
    _ = F.realification.positivePolynomialEvaluation (F.realPositivePolynomialEquiv
        (F.positivePolynomialMultidegree.realification.polynomialOrbitEval x
          (F.realPositivePolynomialOrbitTransport q)).coord) :=
      (F.realPositivePolynomialEvaluation_commute _).symm
    _ = F.realification.positivePolynomialEvaluation
        (F.realification.positivePolynomialMultidegree.polynomialOrbitEval x q).coord :=
      congrArg F.realification.positivePolynomialEvaluation htransport
    _ = _ := hprojection

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open Module MultidegreeLieFiltration VectorPolynomial

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound) (J : Set (σ →₀ ℕ)) [DecidablePred (· ∈ J)]
  (hJ : IsLowerSet J)

theorem positivePolynomialDownset_projection_height (p : ℝ) (i j) :
    RationalHeightLE ((M.positivePolynomialDownsetFinBasis J hJ p).repr
      (lieQuotientMap (restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra J hJ)
        (M.positivePolynomialFinBasis p j)) i) 1 := by
  rw [positivePolynomialDownsetFinBasis, Basis.repr_reindex_apply,
    positivePolynomialFinBasis, Basis.reindex_apply]
  change RationalHeightLE ((M.filtration.positivePolynomialDownsetBasis
    (M.positiveCoefficientBasis p) J hJ).repr
      (lieQuotientMap _ (M.filtration.positivePolynomialBasis (M.positiveCoefficientBasis p) _)) _) 1
  rw [M.filtration.positivePolynomialDownsetBasis_repr]
  exact basis_repr_height_one _ _ _

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open Module MultidegreeLieFiltration VectorPolynomial NilpotentLieBCHGroup

variable {α σ L : Type*} [Fintype α] [DecidableEq α] [Fintype σ] [DecidableEq σ]
  [LieRing L] [LieAlgebra ℚ L] {s d : ℕ} {D : RationalFilteredNilmanifold L s d}
  {bound : σ → ℕ} (M : D.MultidegreeStructure bound)
  (J : α → Set (σ →₀ ℕ)) [∀ a, DecidablePred (· ∈ J a)] (hJ : ∀ a, IsLowerSet (J a))

noncomputable def positivePolynomialQuotientProductModel (p : ℝ) (B : ℕ) (hB : 0 < B)
    (hstable : M.PositivePolynomialGridStable p B) :=
  RationalFilteredNilmanifold.pi (fun a => M.positivePolynomialDownsetModel (J a) (hJ a) p B hB hstable)

omit [DecidableEq α] in
theorem positivePolynomialQuotientProductModel_geometry (p q : ℝ) (B : ℕ) (hB : 0 < B)
    (hstable : M.PositivePolynomialGridStable p B)
    (hα : (Fintype.card α : ℝ) ≤ q)
    (hE : (M.positivePolynomialModel p B hB hstable).GeometryComplexityLE q) :
    (M.positivePolynomialQuotientProductModel J hJ p B hB hstable).GeometryComplexityLE ((q + 2) ^ 2) :=
  pi_geometry _ ((Nat.cast_nonneg _).trans hE.1) hα
    (fun a => (M.positivePolynomialDownsetModel_complexity (J a) (hJ a) p q B hB hstable hE).1)

omit [DecidableEq α] in
theorem positivePolynomialQuotientProductModel_map_height (p : ℝ) (B : ℕ) (hB : 0 < B)
    (hstable : M.PositivePolynomialGridStable p B) (i j) :
    RationalHeightLE ((M.positivePolynomialQuotientProductModel J hJ p B hB hstable).basis.repr
      (M.filtration.positivePolynomialQuotientProductMap J hJ (M.positivePolynomialFinBasis p j)) i) 1 := by
  change RationalHeightLE ((pi (fun a => M.positivePolynomialDownsetModel (J a) (hJ a) p B hB hstable)).basis.repr _ i) 1
  rw [productFinBasis_repr]
  exact M.positivePolynomialDownset_projection_height _ _ p _ j

theorem positivePolynomialQuotientProductModel_lattice_cover (p : ℝ) (B : ℕ) (hB : 0 < B)
    (hstable : M.PositivePolynomialGridStable p B)
    (hcover : ∀ c, c ≠ 0 → (∀ a, c ∉ J a) → M.filtration.layer (fun i => c i) = ⊥) :
    (M.positivePolynomialQuotientProductModel J hJ p B hB hstable).realLattice ⊓
      (M.filtration.positivePolynomialQuotientProductRealMap J hJ).range ≤
        (M.positivePolynomialModel p B hB hstable).realLattice.map
          (M.filtration.positivePolynomialQuotientProductRealMap J hJ) := by
  exact M.filtration.positivePolynomialQuotientProduct_lattice_cover J hJ
    (M.positiveCoefficientBasis p) hcover (M.positivePolynomialLattice p B hstable) B
    (M.positivePolynomialLattice_coordinates p B hstable)

omit [DecidableEq σ] [∀ a, DecidablePred (· ∈ J a)] in
theorem positivePolynomialQuotientProductModel_map_injective (p : ℝ)
    (hcover : ∀ c, c ≠ 0 → (∀ a, c ∉ J a) → M.filtration.layer (fun i => c i) = ⊥) :
    Function.Injective (M.filtration.positivePolynomialQuotientProductRealMap J hJ) :=
  M.filtration.positivePolynomialQuotientProductRealMap_injective J hJ (M.positiveCoefficientBasis p) hcover

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)
  (J : Set (σ →₀ ℕ)) (hJ : IsLowerSet J)

noncomputable def positivePolynomialDownsetOrbit
    (g : F.positivePolynomialMultidegree.realification.PolynomialOrbit) :
    (F.positivePolynomialDownsetQuotient J hJ).realification.PolynomialOrbit :=
  F.positivePolynomialMultidegree.realQuotientMultidegreeOrbit
    (restrictedOutsideDownsetIdeal F.positivePolynomialAlgebra J hJ) g

theorem positivePolynomialDownsetOrbit_eval
    (g : F.positivePolynomialMultidegree.realification.PolynomialOrbit) (x : σ → ℤ) :
    (F.positivePolynomialDownsetQuotient J hJ).realification.polynomialOrbitEval x
      (F.positivePolynomialDownsetOrbit J hJ g) =
        F.positivePolynomialMultidegree.realQuotientMultidegreeMap
          (restrictedOutsideDownsetIdeal F.positivePolynomialAlgebra J hJ)
          (F.positivePolynomialMultidegree.realification.polynomialOrbitEval x g) :=
  F.positivePolynomialMultidegree.realQuotientMultidegreeOrbit_eval _ g x

theorem positivePolynomialDownsetOrbit_zero
    (g : F.positivePolynomialMultidegree.realification.PolynomialOrbit)
    (hg : F.positivePolynomialMultidegree.realification.polynomialOrbitEval 0 g = 1) :
    (F.positivePolynomialDownsetQuotient J hJ).realification.polynomialOrbitEval 0
      (F.positivePolynomialDownsetOrbit J hJ g) = 1 :=
  F.positivePolynomialMultidegree.realQuotientMultidegreeOrbit_zero _ g hg

end Erdos3.MultidegreeLieFiltration

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open VectorPolynomial

variable {α σ L : Type*} [Fintype α] [DecidableEq α] [Fintype σ] [DecidableEq σ]
  [LieRing L] [LieAlgebra ℚ L] {s d : ℕ} {D : RationalFilteredNilmanifold L s d}
  {bound : σ → ℕ} (M : D.MultidegreeStructure bound)
  (J : α → Set (σ →₀ ℕ)) [∀ a, DecidablePred (· ∈ J a)] (hJ : ∀ a, IsLowerSet (J a))

theorem positivePolynomialProductProjection_mk (p : ℝ) (B : ℕ) (hB : 0 < B)
    (hstable : M.PositivePolynomialGridStable p B)
    (g : M.filtration.positivePolynomialMultidegree.realification.Group) (a : α) :
    productProjection (fun a => M.positivePolynomialDownsetModel (J a) (hJ a) p B hB hstable) a
      (QuotientGroup.mk (M.filtration.positivePolynomialQuotientProductRealMap J hJ g)) =
        QuotientGroup.mk (M.filtration.positivePolynomialMultidegree.realQuotientMultidegreeMap
          (restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J a) (hJ a)) g) := by
  change QuotientGroup.mk (realBCHPiEquiv
    (fun a => (M.filtration.positivePolynomialDownsetQuotient (J a) (hJ a)).ordinary)
      (M.filtration.positivePolynomialQuotientProductRealMap J hJ g) a) = _
  rw [M.filtration.positivePolynomialQuotientProductRealMap_component]
  rfl

theorem positivePolynomialProductProjection_orbit (p : ℝ) (B : ℕ) (hB : 0 < B)
    (hstable : M.PositivePolynomialGridStable p B)
    (g : M.filtration.positivePolynomialMultidegree.realification.PolynomialOrbit)
    (x : σ → ℤ) (a : α) :
    productProjection (fun a => M.positivePolynomialDownsetModel (J a) (hJ a) p B hB hstable) a
      (QuotientGroup.mk (M.filtration.positivePolynomialQuotientProductRealMap J hJ
        (M.filtration.positivePolynomialMultidegree.realification.polynomialOrbitEval x g))) =
      QuotientGroup.mk ((M.filtration.positivePolynomialDownsetQuotient (J a) (hJ a)).realification.polynomialOrbitEval x
        (M.filtration.positivePolynomialDownsetOrbit (J a) (hJ a) g)) := by
  rw [M.positivePolynomialProductProjection_mk,
    M.filtration.positivePolynomialDownsetOrbit_eval]

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open NilpotentLieBCHGroup VectorPolynomial
open scoped BigOperators TensorProduct NNReal

theorem exists_positivePolynomial_product_reconstruction (t : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {α σ L : Type*} [Fintype α] [DecidableEq α]
      [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
      {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
      (M : D.MultidegreeStructure bound) (J : α → Set (σ →₀ ℕ))
      [∀ a, DecidablePred (· ∈ J a)] (hJ : ∀ a, IsLowerSet (J a))
      [TopologicalSpace (ℝ ⊗[ℚ] M.filtration.positivePolynomialAlgebra)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] M.filtration.positivePolynomialAlgebra)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M.filtration.positivePolynomialAlgebra)]
      [T2Space (ℝ ⊗[ℚ] M.filtration.positivePolynomialAlgebra)]
      [TopologicalSpace (ℝ ⊗[ℚ] (∀ a, M.filtration.positivePolynomialAlgebra ⧸
        restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J a) (hJ a)))]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ a, M.filtration.positivePolynomialAlgebra ⧸
        restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J a) (hJ a)))]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ a, M.filtration.positivePolynomialAlgebra ⧸
        restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J a) (hJ a)))]
      [T2Space (ℝ ⊗[ℚ] (∀ a, M.filtration.positivePolynomialAlgebra ⧸
        restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J a) (hJ a)))]
      (p q : ℝ) (B : ℕ) (hB : 0 < B) (hstable : M.PositivePolynomialGridStable p B),
      (∑ i, bound i) = t → (Fintype.card α : ℝ) ≤ q →
      (M.positivePolynomialModel p B hB hstable).GeometryComplexityLE q →
      (∀ c, c ≠ 0 → (∀ a, c ∉ J a) → M.filtration.layer (fun i => c i) = ⊥) →
      ∀ (u : (M.positivePolynomialModel p B hB hstable).Space → ℂ) (ℓ : ℝ≥0),
        (ℓ : ℝ) ≤ Real.exp q →
        (letI := (M.positivePolynomialModel p B hB hstable).metricSpace; LipschitzWith ℓ u) →
        (∀ x, ‖u x‖ ≤ 1) →
        ∃ (v : (M.positivePolynomialQuotientProductModel J hJ p B hB hstable).Space → ℂ) (K : ℝ≥0),
          (K : ℝ) ≤ Real.exp ((q + C) ^ C) ∧
          (letI := (M.positivePolynomialQuotientProductModel J hJ p B hB hstable).metricSpace;
            LipschitzWith K v) ∧ (∀ y, ‖v y‖ ≤ 2) ∧
          ∀ x, v (QuotientGroup.mk (M.filtration.positivePolynomialQuotientProductRealMap J hJ x)) =
            u (QuotientGroup.mk x) := by
  obtain ⟨a, _, hrec⟩ := exists_native_complex_reconstruction t
  let P : Polynomial ℕ := (Polynomial.X + (Polynomial.X + 2) ^ 2 + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro α σ L _ _ _ _ _ _ s d D bound M J _ hJ _ _ _ _ _ _ _ _ p q B hB hstable ht hα hX hcover u ℓ hℓ hu hub
  subst t
  let X := M.positivePolynomialModel p B hB hstable
  let Y := M.positivePolynomialQuotientProductModel J hJ p B hB hstable
  let r := q + (q + 2) ^ 2
  have hq : 0 ≤ q := (Nat.cast_nonneg _).trans hX.1
  have hqr : q ≤ r := le_add_of_nonneg_right (sq_nonneg _)
  have hrr : (q + 2) ^ 2 ≤ r := le_add_of_nonneg_left hq
  have hr : 0 ≤ r := hq.trans hqr
  have hY := M.positivePolynomialQuotientProductModel_geometry J hJ p q B hB hstable hα hX
  have hmap : ∀ i j, rationalLogHeight
      (Y.basis.repr (M.filtration.positivePolynomialQuotientProductMap J hJ (X.basis j)) i) ≤ r := by
    intro i j
    exact rationalLogHeight_le_of_height
      (M.positivePolynomialQuotientProductModel_map_height J hJ p B hB hstable i j)
      (by simpa only [Nat.cast_one] using Real.one_le_exp hr)
  have hker : ∀ k ∈ (M.filtration.positivePolynomialQuotientProductRealMap J hJ).ker, ∀ x,
      u (QuotientGroup.mk (k * x)) = u (QuotientGroup.mk x) := by
    intro k hk x
    have hk1 : k = 1 := M.positivePolynomialQuotientProductModel_map_injective J hJ p hcover
      ((MonoidHom.mem_ker.mp hk).trans (map_one _).symm)
    rw [hk1, one_mul]
  obtain ⟨v, K, hK, hv, hb, heval⟩ := hrec X Y
    (M.filtration.positivePolynomialQuotientProductMap J hJ) hr
    (hX.mono X hqr) (hY.mono Y hrr) hmap
    (M.positivePolynomialQuotientProductModel_lattice_cover J hJ p B hB hstable hcover)
    u ℓ (hℓ.trans (Real.exp_le_exp.mpr hqr)) hu hub hker
  have hcost : (r + a) ^ a ≤ (q + C) ^ C := by
    simpa [P, r, Polynomial.eval₂_pow] using hbudget q hq
  exact ⟨v, K, hK.trans (Real.exp_le_exp.mpr hcost), hv, hb, heval⟩

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open NilpotentLieBCHGroup
open scoped BigOperators

variable {α σ L : Type*} [Fintype α] [DecidableEq α] [Fintype σ] [DecidableEq σ]
  [LieRing L] [LieAlgebra ℚ L] {s d : ℕ} {D : RationalFilteredNilmanifold L s d}
  {bound : σ → ℕ} (M : D.MultidegreeStructure bound)
  (J : α → Set (σ →₀ ℕ)) [∀ i, DecidablePred (· ∈ J i)] (hJ : ∀ i, IsLowerSet (J i))

theorem positivePolynomial_factor_error_of_lift (p : ℝ) (B : ℕ) (hB : 0 < B)
    (hstable : M.PositivePolynomialGridStable p B)
    (g : M.filtration.realification.PolynomialOrbit)
    (h : M.filtration.positivePolynomialMultidegree.realification.PolynomialOrbit)
    (hproj : ∀ x, realificationMap
      (hnil := M.filtration.positivePolynomialMultidegree.ordinary.lowerCentralSeries_eq_bot)
      (hM := D.filtration.lowerCentralSeries_eq_bot) M.filtration.positivePolynomialEvaluation
      (M.filtration.positivePolynomialMultidegree.realification.polynomialOrbitEval x h) =
        M.filtration.realification.polynomialOrbitEval x g)
    (n : α → ℕ)
    (ψ : ∀ i, Fin (n i) → (M.positivePolynomialDownsetModel (J i) (hJ i) p B hB hstable).Space → ℝ)
    (c : (∀ i, Fin (n i)) → ℂ) (u : D.Space → ℂ) (epsilon : ℝ)
    (happrox : ∀ y, ‖u (QuotientGroup.mk (realificationMap
        (hnil := M.filtration.positivePolynomialMultidegree.ordinary.lowerCentralSeries_eq_bot)
        (hM := D.filtration.lowerCentralSeries_eq_bot) M.filtration.positivePolynomialEvaluation y)) -
      ∑ j, (∏ i, (ψ i (j i) (productProjection
        (fun i => M.positivePolynomialDownsetModel (J i) (hJ i) p B hB hstable) i
        (QuotientGroup.mk (M.filtration.positivePolynomialQuotientProductRealMap J hJ y))) : ℂ)) * c j‖ ≤ epsilon) :
    ∀ x, ‖u (QuotientGroup.mk (M.filtration.realification.polynomialOrbitEval x g)) -
      ∑ j, (∏ i, (ψ i (j i) (QuotientGroup.mk
        ((M.filtration.positivePolynomialDownsetQuotient (J i) (hJ i)).realification.polynomialOrbitEval x
          (M.filtration.positivePolynomialDownsetOrbit (J i) (hJ i) h))) : ℂ)) * c j‖ ≤ epsilon := by
  intro x
  have hx := happrox (M.filtration.positivePolynomialMultidegree.realification.polynomialOrbitEval x h)
  rw [hproj x] at hx
  simpa only [M.positivePolynomialProductProjection_orbit] using hx

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open NilpotentLieBCHGroup
open scoped BigOperators

variable {I α σ L : Type*} [Fintype I] [Fintype α] [DecidableEq α] [Fintype σ] [DecidableEq σ]
  [LieRing L] [LieAlgebra ℚ L] {s d : ℕ} {D : RationalFilteredNilmanifold L s d}
  {bound : σ → ℕ} (M : D.MultidegreeStructure bound)
  (J : α → Set (σ →₀ ℕ)) [∀ i, DecidablePred (· ∈ J i)] (hJ : ∀ i, IsLowerSet (J i))

theorem positivePolynomial_vector_error_of_lift (p : ℝ) (B : ℕ) (hB : 0 < B)
    (hstable : M.PositivePolynomialGridStable p B)
    (g : M.filtration.realification.PolynomialOrbit)
    (h : M.filtration.positivePolynomialMultidegree.realification.PolynomialOrbit)
    (hproj : ∀ x, realificationMap
      (hnil := M.filtration.positivePolynomialMultidegree.ordinary.lowerCentralSeries_eq_bot)
      (hM := D.filtration.lowerCentralSeries_eq_bot) M.filtration.positivePolynomialEvaluation
      (M.filtration.positivePolynomialMultidegree.realification.polynomialOrbitEval x h) =
        M.filtration.realification.polynomialOrbitEval x g)
    (n : α → ℕ)
    (ψ : ∀ i, Fin (n i) → (M.positivePolynomialDownsetModel (J i) (hJ i) p B hB hstable).Space → ℝ)
    (c : (∀ i, Fin (n i)) → EuclideanSpace ℂ I) (u : I → D.Space → ℂ) (epsilon : ℝ)
    (happrox : ∀ y, ‖(WithLp.toLp 2 (fun k => u k (QuotientGroup.mk (realificationMap
        (hnil := M.filtration.positivePolynomialMultidegree.ordinary.lowerCentralSeries_eq_bot)
        (hM := D.filtration.lowerCentralSeries_eq_bot) M.filtration.positivePolynomialEvaluation y))) : EuclideanSpace ℂ I) -
      ∑ j, (∏ i, (ψ i (j i) (productProjection
        (fun i => M.positivePolynomialDownsetModel (J i) (hJ i) p B hB hstable) i
        (QuotientGroup.mk (M.filtration.positivePolynomialQuotientProductRealMap J hJ y))) : ℂ)) • c j‖ ≤ epsilon) :
    ∀ x, ‖(WithLp.toLp 2 (fun k => u k (QuotientGroup.mk (M.filtration.realification.polynomialOrbitEval x g))) : EuclideanSpace ℂ I) -
      ∑ j, (∏ i, (ψ i (j i) (QuotientGroup.mk
        ((M.filtration.positivePolynomialDownsetQuotient (J i) (hJ i)).realification.polynomialOrbitEval x
          (M.filtration.positivePolynomialDownsetOrbit (J i) (hJ i) h))) : ℂ)) • c j‖ ≤ epsilon := by
  intro x
  have hx := happrox (M.filtration.positivePolynomialMultidegree.realification.polynomialOrbitEval x h)
  rw [hproj x] at hx
  simpa only [M.positivePolynomialProductProjection_orbit] using hx

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.LayerOneProjectionMatrixBounds
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped TensorProduct Matrix

theorem rational_horizontal_basis_transport
    {V ι κ ν : Type*} [AddCommGroup V] [Module ℚ V]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (b : Basis ι ℚ V) (η : (κ → ℝ) ≃ₗ[ℝ] (ℝ ⊗[ℚ] V))
    (A : Matrix ι κ ℚ)
    (hA : ∀ x, (b.baseChange ℝ).equivFun (η x) = A.map (Rat.castHom ℝ) *ᵥ x)
    (K : Submodule ℝ (κ → ℝ)) (Q : Matrix κ ν ℚ)
    (hK : K = Submodule.span ℝ (Set.range (Q.map (Rat.castHom ℝ)).col))
    (hQ : LinearIndependent ℝ (Q.map (Rat.castHom ℝ)).col)
    {H J : ℕ} (hAH : ∀ i j, RationalHeightLE (A i j) H)
    (hQJ : ∀ i j, RationalHeightLE (Q i j) J) :
    ∃ v : ν → V,
      (∀ j, (1 : ℝ) ⊗ₜ[ℚ] v j = η ((Q.map (Rat.castHom ℝ)).col j)) ∧
      K.map η.toLinearMap = (Submodule.span ℚ (Set.range v)).baseChange ℝ ∧
      LinearIndependent ℚ v ∧
      ∀ i j, RationalHeightLE (b.repr (v j) i) ((Fintype.card κ + 1) * (H * J) ^ Fintype.card κ) := by
  let v : ν → V := fun j => b.equivFun.symm ((A * Q).col j)
  have hvc (i : ι) (j : ν) : b.repr (v j) i = (A * Q) i j :=
    congrFun (b.equivFun.apply_symm_apply ((A * Q).col j)) i
  have hv (j : ν) : (1 : ℝ) ⊗ₜ[ℚ] v j = η ((Q.map (Rat.castHom ℝ)).col j) := by
    apply (b.baseChange ℝ).equivFun.injective
    rw [hA]
    funext i
    rw [Basis.equivFun_apply, Basis.baseChange_repr_tmul, hvc]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Algebra.smul_def]
  refine ⟨v, hv, ?_, ?_, ?_⟩
  · rw [hK, Submodule.map_span, Submodule.baseChange_span]
    congr 1
    ext x
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨v j, ⟨j, rfl⟩, hv j⟩
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨_, ⟨j, rfl⟩, (hv j).symm⟩
  · have hreal : LinearIndependent ℝ (fun j => (1 : ℝ) ⊗ₜ[ℚ] v j) := by
      simpa only [hv, Function.comp_def, LinearEquiv.coe_coe] using
        hQ.map' η.toLinearMap (LinearMap.ker_eq_bot.mpr η.injective)
    apply LinearIndependent.of_comp (TensorProduct.mk ℚ ℝ V 1)
    exact LinearIndependent.restrict_scalars' ℚ hreal
  · intro i j
    rw [hvc]
    exact rationalHeightLE_matrix_mul A Q hAH hQJ i j

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped TensorProduct Matrix

variable {σ ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s a d : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (w : σ → ℕ) (hw : ∀ i, 0 < w i)
  (U : Submodule ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))
  (b : Basis (Fin d) ℝ (F.RealFirstCoefficientModule w ⧸
    F.realFirstCoefficientFastSubmodule w hw U))
  (ha : a ≤ d) (η : (Fin a → ℝ) ≃ₗ[ℝ] (ℝ ⊗[ℚ] (L ⧸ F.layer 2)))
  (hη : ∀ x, η (fun i => b.equivFun x (Fin.castLE ha i)) = F.realFastCoefficientHorizontal w hw U x)
  (R : (Fin d → ℝ) →ₗ[ℝ] F.RealFirstCoefficientModule w)
  (hR : ∀ y, (F.realFirstCoefficientFastSubmodule w hw U).mkQ (R y) = b.equivFun.symm y)
  (l m : ℕ) (hm : 0 < m) (C : ℝ) (hC : 0 ≤ C)
  (hgrid : ∀ y, y ∈ realDenominatorGrid l → F.FirstCoefficientGrid e ω hF w m (R y))
  (hbound : ∀ (y : Fin d → ℝ) (M : ℝ), 0 ≤ M → (∀ j, |y j| ≤ M) →
    F.FirstCoefficientSlowBound e ω hF w (fun _ => 1) (C * M) (R y))

include hη hR hm hC hgrid hbound

theorem layerOne_equiv_rational_matrix :
    ∃ A : Matrix (LayerOneBasisIndex ω) (Fin a) ℚ,
      (∀ i j, RationalHeightLE (A i j) (max m (Nat.ceil ((m : ℝ) * C)))) ∧
      ∀ x, ((F.layerOneBasis e ω hF).baseChange ℝ).equivFun (η x) =
        A.map (Rat.castHom ℝ) *ᵥ x := by
  exact exists_bounded_rational_map_matrix
    (((F.layerOneBasis e ω hF).baseChange ℝ).equivFun.toLinearMap.comp η.toLinearMap)
    m hm (fun j => F.layerOne_equiv_grid e ω hF w hw U b ha η hη l m R hR hgrid
      (Pi.single j 1) (realDenominatorGrid_single l j)) C
    (F.layerOne_equiv_norm e ω hF w hw U b ha η hη C hC R hR hbound)

theorem layerOne_rational_kernel_basis {ν : Type*}
    (K : Submodule ℝ (Fin a → ℝ)) (Q : Matrix (Fin a) ν ℚ)
    (hK : K = Submodule.span ℝ (Set.range (Q.map (Rat.castHom ℝ)).col))
    (hQ : LinearIndependent ℝ (Q.map (Rat.castHom ℝ)).col)
    {J : ℕ} (hQJ : ∀ i j, RationalHeightLE (Q i j) J) :
    ∃ v : ν → L ⧸ F.layer 2,
      (∀ j, (1 : ℝ) ⊗ₜ[ℚ] v j = η ((Q.map (Rat.castHom ℝ)).col j)) ∧
      K.map η.toLinearMap = (Submodule.span ℚ (Set.range v)).baseChange ℝ ∧
      LinearIndependent ℚ v ∧
      ∀ i j, RationalHeightLE ((F.layerOneBasis e ω hF).repr (v j) i)
        ((a + 1) * (max m (Nat.ceil ((m : ℝ) * C)) * J) ^ a) := by
  obtain ⟨A, hA, heq⟩ := F.layerOne_equiv_rational_matrix e ω hF w hw U b ha η hη
    R hR l m hm C hC hgrid hbound
  simpa only [Fintype.card_fin] using rational_horizontal_basis_transport
    (F.layerOneBasis e ω hF) η A heq K Q hK hQ hA hQJ

theorem derivative_system_layerOne_rational_basis [Fintype σ] [DecidableEq σ]
    (T : σ → ℝ) (Y : (σ → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (A : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) (scale : Fin d → ℝ) (B : ℝ)
    (D : CoordinateDerivativeSystem ha T Y A scale B)
    (p : ℝ) (hp : 0 ≤ p) (hap : (a : ℝ) ≤ p) (hmp : (m : ℝ) ≤ Real.exp p)
    (hCp : C ≤ Real.exp p) (hJp : (D.heightBound : ℝ) ≤ Real.exp p) :
    ∃ v : Fin D.k → L ⧸ F.layer 2,
      (∀ j, (1 : ℝ) ⊗ₜ[ℚ] v j = η ((D.basisMatrix.map (Rat.castHom ℝ)).col j)) ∧
      D.K.map η.toLinearMap = (Submodule.span ℚ (Set.range v)).baseChange ℝ ∧
      LinearIndependent ℚ v ∧
      ∀ i j, (((F.layerOneBasis e ω hF).repr (v j) i).num.natAbs : ℝ) ≤ Real.exp ((p + 2) ^ 3) ∧
        (((F.layerOneBasis e ω hF).repr (v j) i).den : ℝ) ≤ Real.exp ((p + 2) ^ 3) := by
  obtain ⟨v, hv, hspan, hli, hheight⟩ := F.layerOne_rational_kernel_basis e ω hF w hw U
    b ha η hη R hR l m hm C hC hgrid hbound D.K D.basisMatrix D.span_eq D.independent_real D.basis_height
  refine ⟨v, hv, hspan, hli, fun i j => ?_⟩
  have hbudget := layerOne_basis_transport_height_le_exp a m D.heightBound C p hp hap hmp hC hCp hJp
  exact ⟨(Nat.cast_le.mpr (hheight i j).1).trans hbudget,
    (Nat.cast_le.mpr (hheight i j).2).trans hbudget⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped TensorProduct NNReal Matrix

variable {σ ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s a d : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (w : σ → ℕ) (hw : ∀ i, 0 < w i)
  (U : Submodule ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))
  (b : Basis (Fin d) ℝ (F.RealFirstCoefficientModule w ⧸
    F.realFirstCoefficientFastSubmodule w hw U))
  (ha : a ≤ d) (η : (Fin a → ℝ) ≃ₗ[ℝ] (ℝ ⊗[ℚ] (L ⧸ F.layer 2)))
  (hη : ∀ x, η (fun i => b.equivFun x (Fin.castLE ha i)) = F.realFastCoefficientHorizontal w hw U x)
  (A : Matrix (LayerOneBasisIndex ω) (Fin a) ℚ)
  (hA : ∀ x, ((F.layerOneBasis e ω hF).baseChange ℝ).equivFun (η x) =
    A.map (Rat.castHom ℝ) *ᵥ x)

include hη hA

theorem layerOne_projection_matrix (x : F.RealFirstCoefficientModule w ⧸
    F.realFirstCoefficientFastSubmodule w hw U) :
    ((F.layerOneBasis e ω hF).baseChange ℝ).equivFun (F.realFastCoefficientHorizontal w hw U x) =
      A.map (Rat.castHom ℝ) *ᵥ (fun i => b.equivFun x (Fin.castLE ha i)) := by
  rw [← hη, hA]

theorem layerOne_projection_grid (l : ℕ) (x : F.RealFirstCoefficientModule w ⧸
    F.realFirstCoefficientFastSubmodule w hw U) (hx : b.equivFun x ∈ realDenominatorGrid l) :
    ((F.layerOneBasis e ω hF).baseChange ℝ).equivFun (F.realFastCoefficientHorizontal w hw U x) ∈
      realDenominatorGrid (matrixDenominator A * l) := by
  rw [F.layerOne_projection_matrix e ω hF w hw U b ha η hη A hA x]
  exact real_matrix_denominator_grid A l _ (realDenominatorGrid_comp l _ hx (Fin.castLE ha))

theorem layerOne_projection_scaled_norm {J : ℕ} (hAJ : ∀ i j, RationalHeightLE (A i j) J)
    (scale : Fin d → ℝ) (hscale : ∀ i : Fin a, scale (Fin.castLE ha i) = 1)
    (x : F.RealFirstCoefficientModule w ⧸ F.realFirstCoefficientFastSubmodule w hw U) :
    ‖((F.layerOneBasis e ω hF).baseChange ℝ).equivFun (F.realFastCoefficientHorizontal w hw U x)‖ ≤
      ((a : ℝ) + 1) * (J + 1) *
        ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => scale j * b.equivFun x j)‖ := by
  rw [F.layerOne_projection_matrix e ω hF w hw U b ha η hη A hA x]
  have hinit : ‖(fun i : Fin a => b.equivFun x (Fin.castLE ha i))‖ ≤
      ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => scale j * b.equivFun x j)‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    have h := PiLp.norm_apply_le
      ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => scale j * b.equivFun x j)) (Fin.castLE ha i)
    change ‖scale (Fin.castLE ha i) * b.equivFun x (Fin.castLE ha i)‖ ≤ _ at h
    rw [hscale, one_mul] at h
    exact h
  have hmat := norm_matrix_mulVec_le (A.map (Rat.castHom ℝ)) (J : ℝ≥0)
    (fun i j => (hAJ i j).abs_real_le) (fun i => b.equivFun x (Fin.castLE ha i))
  simp only [Fintype.card_fin] at hmat
  exact hmat.trans (mul_le_mul_of_nonneg_left hinit (by positivity))

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.PositivePolynomialFactorNiltests
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open scoped TensorProduct NNReal

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound) (J : Set (σ →₀ ℕ)) [DecidablePred (· ∈ J)]
  (hJ : IsLowerSet J)
  [TopologicalSpace (ℝ ⊗[ℚ] (M.filtration.positivePolynomialAlgebra ⧸
    VectorPolynomial.restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra J hJ))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] (M.filtration.positivePolynomialAlgebra ⧸
    VectorPolynomial.restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra J hJ))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (M.filtration.positivePolynomialAlgebra ⧸
    VectorPolynomial.restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra J hJ))]
  [T2Space (ℝ ⊗[ℚ] (M.filtration.positivePolynomialAlgebra ⧸
    VectorPolynomial.restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra J hJ))]
  (p : ℝ) (B : ℕ) (hB : 0 < B) (hstable : M.PositivePolynomialGridStable p B)
  (g : M.filtration.positivePolynomialMultidegree.realification.PolynomialOrbit)
  (ψ : (M.positivePolynomialDownsetModel J hJ p B hB hstable).Space → ℝ)
  (hψ : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) (K : ℝ≥0)
  (hLip : letI := (M.positivePolynomialDownsetModel J hJ p B hB hstable).metricSpace;
    LipschitzWith K ψ)

noncomputable def positivePolynomialFactorNiltest :
    (M.positivePolynomialDownsetModel J hJ p B hB hstable).Niltest (fun _ : σ => 1) :=
  (M.positivePolynomialDownsetModel J hJ p B hB hstable).sectionNiltest
    ((M.positivePolynomialDownsetModelMultidegree J hJ p B hB hstable).orbitToOrdinary
      (M.filtration.positivePolynomialDownsetOrbit J hJ g))
    (fun z (_ : Unit) => ψ z) (fun z _ => hψ z) K (fun _ => hLip) (some ())

theorem positivePolynomialFactorNiltest_normBound :
    (M.positivePolynomialFactorNiltest J hJ p B hB hstable g ψ hψ K hLip).normBound = 1 := rfl

theorem positivePolynomialFactorNiltest_unit_interval :
    (M.positivePolynomialFactorNiltest J hJ p B hB hstable g ψ hψ K hLip).UnitIntervalValued :=
  (M.positivePolynomialDownsetModel J hJ p B hB hstable).sectionNiltest_unit_interval _ _ _ _ _ _

theorem positivePolynomialFactorNiltest_eval (x : σ → ℤ) :
    (M.positivePolynomialFactorNiltest J hJ p B hB hstable g ψ hψ K hLip).eval x =
      (ψ (QuotientGroup.mk ((M.filtration.positivePolynomialDownsetQuotient J hJ).realification.polynomialOrbitEval x
        (M.filtration.positivePolynomialDownsetOrbit J hJ g))) : ℂ) := by
  exact congrArg (fun z : (M.positivePolynomialDownsetModel J hJ p B hB hstable).RealGroup =>
    (ψ (QuotientGroup.mk z) : ℂ))
    ((M.positivePolynomialDownsetModelMultidegree J hJ p B hB hstable).orbitToOrdinary_eval
      (M.filtration.positivePolynomialDownsetOrbit J hJ g) x)

theorem positivePolynomialFactorNiltest_complexity {q : ℝ}
    (hE : (M.positivePolynomialDownsetModel J hJ p B hB hstable).GeometryComplexityLE q)
    (hK : (K : ℝ) ≤ Real.exp q) :
    (M.positivePolynomialFactorNiltest J hJ p B hB hstable g ψ hψ K hLip).ComplexityLE (q + 2) := by
  have hq : 0 ≤ q := (Nat.cast_nonneg _).trans hE.1
  have h2 : (4 : ℝ) ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog : Real.log (3 + (K : ℝ)) ≤ q + 2 := by
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    rw [Real.exp_add]
    nlinarith [Real.one_le_exp hq,
      mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg q)]
  exact (M.positivePolynomialDownsetModel J hJ p B hB hstable).sectionNiltest_complexityLE
    _ _ _ _ _ _ (hE.mono _ (by linarith)) hlog

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.NativeCoordinateDerivativeSystem
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped TensorProduct

variable {σ ι L : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι]
  [LieRing L] [LieAlgebra ℚ L] {s a d : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol (fun _ : σ => 1)))

local notation "Uf" => F.reducedSquareFastRelativeSubmodule (fun _ : σ => 1) U
local notation "J" => F.realFirstCoefficientFastSubmodule (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) Uf
local notation "E" => F.RealFirstCoefficientModule (fun _ : σ => 1)
local notation "Q" => (E ⧸ J)
local notation "Hq" => F.realFastCoefficientHorizontal (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) Uf
local notation "cH" => Basis.equivFun (Basis.baseChange ℝ (F.layerOneBasis e ω hF))
local notation "ρ" => F.realFastCoefficientAction (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) U

def NativeCoordinateDerivativeSpec : Prop :=
  ∀ (b : Basis (Fin d) ℝ Q) (rows : Fin d → FirstCoefficientIndex (fun _ : σ => 1) ω)
    (ha : a ≤ d) (η : (Fin a → ℝ) ≃ₗ[ℝ] (ℝ ⊗[ℚ] (L ⧸ F.layer 2)))
    (_hη : ∀ x, η (fun i => b.equivFun x (Fin.castLE ha i)) = Hq x)
    (sectionMap : (Fin d → ℝ) →ₗ[ℝ] E)
    (_hsection : ∀ y, (J).mkQ (sectionMap y) = b.equivFun.symm y)
    (Cscale : ℝ) (_hC : 0 ≤ Cscale)
    (_hweighted : ∀ (T : σ → ℝ), (∀ i, 0 < T i) → ∀ M : ℝ, 0 ≤ M →
      (∀ x, F.FirstCoefficientSlowBound e ω hF (fun _ : σ => 1) T M x → ∀ i,
        |b.equivFun ((J).mkQ x) i| ≤ Cscale * M / monomialScale T (rows i).val.1) ∧
      (∀ y, (∀ i, |y i| ≤ M / monomialScale T (rows i).val.1) →
        F.FirstCoefficientSlowBound e ω hF (fun _ : σ => 1) T (Cscale * M) (sectionMap y)))
    (m : ℕ) (_hm : 0 < m)
    (_hgrid : ∀ y, y ∈ realDenominatorGrid 1 → F.FirstCoefficientGrid e ω hF (fun _ : σ => 1) m (sectionMap y))
    (T : σ → ℝ) (_hT : ∀ i, 0 < T i)
    (g : F.realFastDiagonalSubgroup (fun _ : σ => 1) U)
    (bound : ℝ) (_hbound : 0 ≤ bound)
    (D : CoordinateDerivativeSystem ha T (b.equivFun.toLinearMap.comp (F.realFastCoefficientDirectionMap U g.val))
      (b.equivFun.symm.trans ((ρ g).trans b.equivFun))
      (fun i => monomialScale T (rows i).val.1) bound)
    (p : ℝ) (_hp : 0 ≤ p) (_hap : (a : ℝ) ≤ p) (_hmp : (m : ℝ) ≤ Real.exp p)
    (_hCp : Cscale ≤ Real.exp p) (_hDp : (D.heightBound : ℝ) ≤ Real.exp p),
    D.k ≤ a ∧ ∃ (K : Submodule ℚ (L ⧸ F.layer 2)) (bK : Basis (Fin D.k) ℚ K),
      ∃ H : ℕ, 1 ≤ H ∧ (H : ℝ) ≤ Real.exp ((p + 2) ^ 3) ∧
        (∀ i j, RationalHeightLE ((F.layerOneBasis e ω hF).repr (bK j : L ⧸ F.layer 2) i) H) ∧
        ∃ l : ℕ, 0 < l ∧ (l : ℝ) ≤ bound ^ 2 ∧
          ∃ S R : (K.baseChange ℝ) →ₗ[ℝ] Q,
            S = (ρ g).toLinearMap.comp R ∧ (Hq).comp S = (K.baseChange ℝ).subtype ∧
            (Hq).comp R = (K.baseChange ℝ).subtype ∧
            (∀ x, ‖basisWeightedCoordinates b (fun i => monomialScale T (rows i).val.1) (S x)‖ ≤
              (bound * Cscale) * ‖cH x.val‖) ∧
            (∀ j, b.equivFun (R (realSubmoduleBasis K bK j)) ∈ realDenominatorGrid l) ∧
            ∃ (small rational : σ → Q) (k : σ → K.baseChange ℝ),
              (∀ i, F.realFastCoefficientDirectionMap U g.val (Pi.single i 1) =
                small i + ρ g (rational i) + S (k i)) ∧
              (∀ i, b.equivFun (rational i) ∈ realDenominatorGrid l) ∧
              (∀ i, ‖basisWeightedCoordinates b (fun j => monomialScale T (rows j).val.1) (small i)‖ ≤
                bound / T i) ∧
              (∀ i, ‖cH (Hq (small i))‖ ≤ (Cscale * bound) / T i)

theorem exists_native_coordinate_derivative_system :
    F.NativeCoordinateDerivativeSpec (σ := σ) (a := a) (d := d) e ω hF U := by
  intro b rows ha η hη sectionMap hsection Cscale hC hweighted m hm hgrid
    T hT g bound hbound D p hp hap hmp hCp hDp
  have hone (α : σ →₀ ℕ) : monomialScale (fun _ : σ => (1 : ℝ)) α = 1 := by
    simp [monomialScale]
  have hsectionOne (y : Fin d → ℝ) (M : ℝ) (hM : 0 ≤ M) (hy : ∀ j, |y j| ≤ M) :
      F.FirstCoefficientSlowBound e ω hF (fun _ : σ => 1) (fun _ => 1) (Cscale * M) (sectionMap y) := by
    apply (hweighted (fun _ => 1) (fun _ => by norm_num) M hM).2 y
    intro j
    simpa only [hone, div_one] using hy j
  have hprojOne (x : E) (M : ℝ) (hM : 0 ≤ M)
      (hx : F.FirstCoefficientSlowBound e ω hF (fun _ : σ => 1) (fun _ => 1) M x) (j : Fin d) :
      |b.equivFun ((J).mkQ x) j| ≤ Cscale * M := by
    simpa only [hone, div_one] using
      (hweighted (fun _ => 1) (fun _ => by norm_num) M hM).1 x hx j
  have hraw := F.layerOne_rational_kernel_basis e ω hF (fun _ => 1) (fun _ => Nat.zero_lt_one)
    Uf b ha η hη sectionMap hsection 1 m hm Cscale hC hgrid hsectionOne
    D.K D.basisMatrix D.span_eq D.independent_real D.basis_height
  obtain ⟨v, hv, hspan, hli, hheight⟩ := hraw
  let K := Submodule.span ℚ (Set.range v)
  let bK : Basis (Fin D.k) ℚ K := Basis.span hli
  have hbK (j : Fin D.k) : (bK j : L ⧸ F.layer 2) = v j :=
    Basis.coe_span_apply hli j
  have hbasis (j : Fin D.k) : (1 : ℝ) ⊗ₜ[ℚ] (bK j : L ⧸ F.layer 2) =
      η ((D.basisMatrix.map (Rat.castHom ℝ)).col j) := by
    exact (congrArg (fun z : L ⧸ F.layer 2 => (1 : ℝ) ⊗ₜ[ℚ] z) (hbK j)).trans (hv j)
  have htransport := transport_coordinate_derivatives_to_rational_span ha b η Hq hη T
    (F.realFastCoefficientDirectionMap U g.val) (ρ g)
    (fun i => monomialScale T (rows i).val.1) bound D K bK hspan hbasis
  obtain ⟨S, R, hSR, hS, hR, hSnorm, hRgrid, small, rational, k, hsystem, hrgrid, hsmall⟩ := htransport
  let H₀ := (a + 1) * (max m (Nat.ceil ((m : ℝ) * Cscale)) * D.heightBound) ^ a
  have hH₀ : (H₀ : ℝ) ≤ Real.exp ((p + 2) ^ 3) :=
    layerOne_basis_transport_height_le_exp a m D.heightBound Cscale p hp hap hmp hC hCp hDp
  have hH : ((max 1 H₀ : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ 3) := by
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le (Real.one_le_exp (by positivity)) hH₀
  let l := D.liftDenominator * D.derivativeDenominator
  have hl : 0 < l := Nat.mul_pos D.liftDenominator_pos D.derivativeDenominator_pos
  have hlb : (l : ℝ) ≤ bound ^ 2 := by
    rw [Nat.cast_mul, pow_two]
    exact mul_le_mul D.liftDenominator_le D.derivativeDenominator_le (Nat.cast_nonneg _) hbound
  have hk : D.k ≤ a := by
    simpa using D.independent_real.fintype_card_le_finrank
  refine ⟨hk, K, bK, max 1 H₀, le_max_left _ _, hH, ?_, l, hl, hlb,
    S, R, hSR, hS, hR, ?_, ?_, small, rational, k, ?_, ?_, hsmall, ?_⟩
  · intro i j
    exact (congrArg (fun z : L ⧸ F.layer 2 =>
      RationalHeightLE ((F.layerOneBasis e ω hF).repr z i) (max 1 H₀)) (hbK j)).mpr
        ((hheight i j).mono (le_max_right 1 H₀))
  · intro x
    have hx := F.layerOne_equiv_symm_norm e ω hF (fun _ => 1) (fun _ => Nat.zero_lt_one)
      Uf b ha η hη Cscale hC hprojOne x.val
    calc
      _ ≤ bound * ‖η.symm x.val‖ := hSnorm x
      _ ≤ bound * (Cscale * ‖cH x.val‖) := mul_le_mul_of_nonneg_left hx hbound
      _ = (bound * Cscale) * ‖cH x.val‖ := (mul_assoc _ _ _).symm
  · intro j
    exact realDenominatorGrid_subset_of_dvd D.liftDenominator_pos
      (dvd_mul_right D.liftDenominator D.derivativeDenominator) (hRgrid j)
  · intro i
    exact hsystem i
  · intro i
    exact realDenominatorGrid_subset_of_dvd D.derivativeDenominator_pos
      (dvd_mul_left D.derivativeDenominator D.liftDenominator) (hrgrid i)
  · intro i
    have hx := F.realFastCoefficientHorizontal_section_norm_bound e ω hF (fun _ => 1)
      (fun _ => Nat.zero_lt_one) Uf b sectionMap hsection rows T hT Cscale hC
      (fun M hM => (hweighted T hT M hM).2) (small i)
    calc
      _ ≤ Cscale * ‖basisWeightedCoordinates b (fun j => monomialScale T (rows j).val.1) (small i)‖ := hx
      _ ≤ Cscale * (bound / T i) := mul_le_mul_of_nonneg_left (hsmall i) hC
      _ = (Cscale * bound) / T i := (mul_div_assoc _ _ _).symm

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.LinearMapIntegralCover
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module

theorem exists_native_integral_model_cover (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) {p : ℝ},
      0 ≤ p → D.GeometryComplexityLE p →
      ∃ (B : ℕ) (Λ : Subgroup D.filtration.Group) (hB : 0 < B)
        (hin : scaledIntegerGrid B ⊆ bchSubgroupCoordinates D.basis Λ)
        (hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid B),
        (B : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ Λ ≤ D.lattice ∧
        bchSubgroupCoordinates D.basis Λ = scaledIntegerGrid B ∧
        (D.withLattice Λ B hB hin hout).GeometryComplexityLE ((p + C) ^ C) := by
  obtain ⟨c, _, hcover⟩ := exists_integral_grid_subgroup_exp s
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (X + (X + 1 + Polynomial.C c) ^ c)
  refine ⟨C, hC, ?_⟩
  intro L _ _ d D p hp hD
  have hp1 : p ≤ p + 1 := by linarith
  have hbud : p + (p + 1 + c) ^ c ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  have hcC : (p + 1 + c) ^ c ≤ (p + C) ^ C := by linarith
  have hpC : p ≤ (p + C) ^ C := by
    have hn : 0 ≤ (p + 1 + c) ^ c := by positivity
    linarith
  obtain ⟨B, Λ, hB, _, hBb, hΛ, hcoords⟩ :=
    hcover D.basis D.filtration.lowerCentralSeries_eq_bot D.lattice D.grid ⌈Real.exp p⌉₊
      (p + 1) D.grid_pos
      (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k)) D.inner_grid
      (by linarith) (by simpa only [Fintype.card_fin] using hD.1.trans hp1)
      (ceil_exp_le_exp_add_one hp) (hD.2.1.trans (Real.exp_le_exp.mpr hp1))
  have hin : scaledIntegerGrid B ⊆ bchSubgroupCoordinates D.basis Λ := hcoords.symm.le
  have hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid B := by
    rw [hcoords]
    exact fun _ hx => scaledIntegerGrid_mem_denominatorGrid B B hx
  have hBC : (B : ℝ) ≤ Real.exp ((p + C) ^ C) := hBb.trans (Real.exp_le_exp.mpr hcC)
  exact ⟨B, Λ, hB, hin, hout, hBC, hΛ, hcoords,
    D.withLattice_geometry Λ B hB hin hout hD hpC hBC⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3

open Module NilpotentLieBCHGroup
open scoped Matrix TensorProduct

theorem linearMap_mem_scaledGrid {L M ι κ : Type*}
    [AddCommGroup L] [Module ℚ L] [AddCommGroup M] [Module ℚ M]
    [Fintype ι] [Fintype κ] [DecidableEq ι] (e : Basis ι ℚ L) (f : Basis κ ℚ M)
    (φ : L →ₗ[ℚ] M) {a b : ℕ}
    (hab : b * matrixDenominator (LinearMap.toMatrix e f φ) ∣ a)
    {x : L} (hx : e.equivFun x ∈ scaledIntegerGrid a) :
    f.equivFun (φ x) ∈ scaledIntegerGrid b := by
  classical
  have h := matrix_mulVec_fine_grid (LinearMap.toMatrix e f φ) b
    (scaledIntegerGrid_subset_of_dvd hab hx)
  change LinearMap.toMatrix e f φ *ᵥ e.equivFun x ∈ scaledIntegerGrid b at h
  have hmap : LinearMap.toMatrix e f φ *ᵥ e.equivFun x = f.equivFun (φ x) := by
    simpa only [Basis.equivFun_apply] using LinearMap.toMatrix_mulVec_repr e f φ x
  rwa [hmap] at h

namespace RationalFilteredNilmanifold

theorem linearMap_real_lattice {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s t d e : ℕ}
    (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M t e)
    (φ : L →ₗ[ℚ] M)
    (hφ : ∀ z : D.filtration.Group, z ∈ D.lattice →
      (⟨φ z.coord⟩ : E.filtration.Group) ∈ E.lattice)
    (z : D.RealGroup) (hz : z ∈ D.realLattice) :
    (⟨φ.baseChange ℝ z.coord⟩ : E.RealGroup) ∈ E.realLattice := by
  obtain ⟨x, hx, rfl⟩ := hz
  refine ⟨⟨φ x.coord⟩, hφ x hx, ?_⟩
  apply NilpotentLieBCHGroup.ext
  change (1 : ℝ) ⊗ₜ[ℚ] φ x.coord = φ.baseChange ℝ ((1 : ℝ) ⊗ₜ[ℚ] x.coord)
  exact (LinearMap.baseChange_tmul _ _ _).symm

theorem exists_native_linear_target_cover (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
      [LieRing M] [LieAlgebra ℚ M] {t d e k : ℕ}
      (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M t e)
      (φ : L →ₗ[ℚ] M) (ψ : L →ₗ[ℚ] (Fin k → ℚ)) {p : ℝ},
      0 ≤ p → D.GeometryComplexityLE p → E.GeometryComplexityLE p → (k : ℝ) ≤ p →
      (∀ i j, rationalLogHeight (E.basis.repr (φ (D.basis j)) i) ≤ p) →
      (∀ i j, rationalLogHeight (ψ (D.basis j) i) ≤ p) →
      ∃ (B : ℕ) (Λ : Subgroup D.filtration.Group) (hB : 0 < B)
        (hin : scaledIntegerGrid B ⊆ bchSubgroupCoordinates D.basis Λ)
        (hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid B),
        (B : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ Λ ≤ D.lattice ∧
        bchSubgroupCoordinates D.basis Λ = scaledIntegerGrid B ∧
        (D.withLattice Λ B hB hin hout).GeometryComplexityLE ((p + C) ^ C) ∧
        (∀ z : D.filtration.Group, z ∈ Λ → (⟨φ z.coord⟩ : E.filtration.Group) ∈ E.lattice) ∧
        ∀ z : D.filtration.Group, z ∈ Λ → IntegralVector (ψ z.coord) := by
  obtain ⟨a, _, hcover⟩ := exists_integral_grid_subgroup_exp s
  let X : Polynomial ℕ := Polynomial.X
  let P₀ := 2 * X + 2 * (X + 2) ^ 3 + 1
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (P₀ + (P₀ + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro L M _ _ _ _ t d e k D E φ ψ p hp hD hE hk hφ hψ
  classical
  let A := LinearMap.toMatrix D.basis E.basis φ
  let Z := LinearMap.toMatrix D.basis (Pi.basisFun ℚ (Fin k)) ψ
  let l := D.grid * ((E.grid * matrixDenominator A) * matrixDenominator Z)
  let P := 2 * p + 2 * (p + 2) ^ 3 + 1
  have hp1 : p + 1 ≤ P := by dsimp [P]; nlinarith [pow_nonneg (by linarith : 0 ≤ p + 2) 3]
  have hpP : p ≤ P := (by linarith : p ≤ p + 1).trans hp1
  have hP : 0 ≤ P := hp.trans hpP
  have hA : (matrixDenominator A : ℝ) ≤ Real.exp ((p + 2) ^ 3) := by
    apply matrixDenominator_le_exp_power A hp 1
      (by simpa only [Fintype.card_fin] using hE.1)
      (by simpa only [Fintype.card_fin] using hD.1)
    intro i j
    have h := ((rationalLogHeight_le_iff _ p).mp (hφ i j)).2
    dsimp only [A]
    rw [LinearMap.toMatrix_apply]
    exact h.trans (Real.exp_le_exp.mpr (by simp only [pow_one]; linarith))
  have hZ : (matrixDenominator Z : ℝ) ≤ Real.exp ((p + 2) ^ 3) := by
    apply matrixDenominator_le_exp_power Z hp 1
      (by simpa only [Fintype.card_fin] using hk)
      (by simpa only [Fintype.card_fin] using hD.1)
    intro i j
    have h := ((rationalLogHeight_le_iff _ p).mp (hψ i j)).2
    dsimp only [Z]
    rw [LinearMap.toMatrix_apply]
    simp only [Pi.basisFun_repr]
    exact h.trans (Real.exp_le_exp.mpr (by simp only [pow_one]; linarith))
  have hl : 0 < l := Nat.mul_pos D.grid_pos
    (Nat.mul_pos (Nat.mul_pos E.grid_pos (matrixDenominator_pos A)) (matrixDenominator_pos Z))
  have hDl : D.grid ∣ l := dvd_mul_right _ _
  have hAl : E.grid * matrixDenominator A ∣ l :=
    dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hZl : matrixDenominator Z ∣ l :=
    dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hlP : (l : ℝ) ≤ Real.exp P := by
    have h := mul_le_mul hD.2.1
      (mul_le_mul (mul_le_mul hE.2.1 hA (Nat.cast_nonneg _) (Real.exp_nonneg _)) hZ
        (Nat.cast_nonneg _) (by positivity)) (by positivity) (Real.exp_nonneg _)
    change (D.grid : ℝ) * ((E.grid : ℝ) * matrixDenominator A * matrixDenominator Z) ≤ _ at h
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add] at h
    have h' : (l : ℝ) ≤ Real.exp (p + (p + (p + 2) ^ 3 + (p + 2) ^ 3)) := by
      simpa only [l, Nat.cast_mul] using h
    apply h'.trans
    apply Real.exp_le_exp.mpr
    dsimp only [P]
    ring_nf
    linarith
  have hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates D.basis D.lattice :=
    fun _ hx => D.inner_grid (scaledIntegerGrid_subset_of_dvd hDl hx)
  obtain ⟨B, Λ, hB, hlB, hBP, hΛ, hcoords⟩ :=
    hcover D.basis D.filtration.lowerCentralSeries_eq_bot D.lattice l ⌈Real.exp p⌉₊ P hl
      (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k)) hinner hP
      (by simpa only [Fintype.card_fin] using hD.1.trans hpP)
      ((ceil_exp_le_exp_add_one hp).trans (Real.exp_le_exp.mpr hp1)) hlP
  have hin : scaledIntegerGrid B ⊆ bchSubgroupCoordinates D.basis Λ := hcoords.symm.le
  have hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid B := by
    rw [hcoords]
    exact fun _ hx => scaledIntegerGrid_mem_denominatorGrid B B hx
  have htotal : P + (P + a) ^ a ≤ (p + C) ^ C := by
    simpa [P₀, X, P, Polynomial.eval₂_pow] using hbudget p hp
  have haC : (P + a) ^ a ≤ (p + C) ^ C := (le_add_of_nonneg_left hP).trans htotal
  have hpC : p ≤ (p + C) ^ C := hpP.trans
    ((le_add_of_nonneg_right (by positivity : 0 ≤ (P + a) ^ a)).trans htotal)
  have hBC : (B : ℝ) ≤ Real.exp ((p + C) ^ C) := hBP.trans (Real.exp_le_exp.mpr haC)
  refine ⟨B, Λ, hB, hin, hout, hBC, hΛ, hcoords,
    D.withLattice_geometry Λ B hB hin hout hD hpC hBC, ?_, ?_⟩
  · intro z hz
    apply (bchSubgroupCoordinates_repr E.basis E.lattice ⟨φ z.coord⟩).mp
    apply E.inner_grid
    apply linearMap_mem_scaledGrid D.basis E.basis φ (hAl.trans hlB)
    rw [← hcoords]
    exact (bchSubgroupCoordinates_repr D.basis Λ z).mpr hz
  · intro z hz
    have hgrid : D.basis.equivFun z.coord ∈ scaledIntegerGrid B := by
      rw [← hcoords]
      exact (bchSubgroupCoordinates_repr D.basis Λ z).mpr hz
    have h := linearMap_mem_scaledGrid D.basis (Pi.basisFun ℚ (Fin k)) ψ (b := 1)
      (by simpa only [one_mul] using hZl.trans hlB) hgrid
    obtain ⟨v, hv⟩ := h
    exact ⟨v, fun i => by simpa only [Nat.cast_one, one_smul, Basis.equivFun_apply,
      Pi.basisFun_repr] using congrFun hv i⟩

end RationalFilteredNilmanifold
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FormalHorizontalReabsorption
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

variable {μ σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis μ ℚ L) (w : μ → ℕ)
  (hF : ∀ d, F.layer d = Submodule.span ℚ (b '' {i | d ≤ w i}))

include hF in
theorem formal_horizontal_logDerivative (hs : 1 ≤ s) (i : σ)
    (P : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot) :
    VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w 1).restrictScalars ℚ) (formalLogDerivative i P) =
      VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w 1).restrictScalars ℚ)
        ((MvPolynomial.pderiv i).toLinearMap.rTensor (ℝ ⊗[ℚ] L) P.coord) := by
  have hP : ∀ α, coefficients P.coord α ∈ F.realification.layer 1 := by
    intro α
    rw [F.realification.one_eq_top]
    trivial
  have hD := pderiv_mem_submodule (F.realification.layer 1) P.coord hP i
  have hrem := F.realification.polynomialFiltration.dualLogDerivative_sub_tangent_mem_layer hs
    (i := 1) (j := 1) (formalPolynomialJetHom i P)
    (by rw [formalPolynomialJet_base]; exact hP)
    (by rw [formalPolynomialJet_tangent]; exact hD)
  rw [formalPolynomialJet_tangent] at hrem
  exact F.polynomial_grade_eq_of_sub_mem_next b w hF 1 _ _ hrem

include hF in
theorem formal_derivative_horizontal_balance (hs : 2 ≤ s)
    (V : Submodule ℝ (ℝ ⊗[ℚ] L)) (hV : BasisGradedSubmodule (b.baseChange ℝ) w V)
    (P : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot)
    (small rational extra : σ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hsystem : PolynomialDerivativeSystemMod (V.restrictScalars ℚ) P small rational extra)
    (hsmall : ∀ i α, coefficients (small i) α ∈ V ⊔ (F.realLayer 2).toSubmodule)
    (hrational : ∀ i α, coefficients (rational i) α ∈ V ⊔ (F.realLayer 2).toSubmodule) :
    ∀ i α, coefficients
      (VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w 1).restrictScalars ℚ)
          ((MvPolynomial.pderiv i).toLinearMap.rTensor (ℝ ⊗[ℚ] L) P.coord) -
        VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w 1).restrictScalars ℚ) (extra i)) α ∈ V := by
  intro i α
  have hP : ∀ β, coefficients P.coord β ∈ F.realification.layer 1 := by
    intro β
    rw [F.realification.one_eq_top]
    trivial
  have hY := congrArg (fun Q : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L) => coefficients Q α)
    (F.formal_horizontal_logDerivative b w hF (by omega) i P)
  have hAd := congrArg (fun Q : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L) => coefficients Q α)
    (F.polynomial_grade_adjoint_eq b w hF hs 1 P hP (rational i))
  simp only [coefficients_map, LinearMap.restrictScalars_apply] at hY hAd
  have herr := hV 1 _ (hsystem i α)
  simp only [map_sub, map_add, Finsupp.sub_apply, Finsupp.add_apply] at herr
  rw [hY, hAd] at herr
  have hS := F.realGradeProjection_mem_of_mem_sup_next b w hF V hV 1 _ (hsmall i α)
  have hR := F.realGradeProjection_mem_of_mem_sup_next b w hF V hV 1 _ (hrational i α)
  have h := V.add_mem herr (V.add_mem hS hR)
  simp only [map_sub, Finsupp.sub_apply, coefficients_map, LinearMap.restrictScalars_apply]
  convert h using 1
  abel

include hF in
theorem formal_extra_horizontal_equation (hs : 2 ≤ s)
    (V : Submodule ℝ (ℝ ⊗[ℚ] L)) (hV : BasisGradedSubmodule (b.baseChange ℝ) w V) (j : ℕ)
    (P : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot)
    (small rational extra : σ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hsystem : PolynomialDerivativeSystemMod (V.restrictScalars ℚ) P small rational extra)
    (hsmall : ∀ i α, coefficients (small i) α ∈ V ⊔ (F.realLayer 2).toSubmodule)
    (hrational : ∀ i α, coefficients (rational i) α ∈ V ⊔ (F.realLayer 2).toSubmodule)
    (hextra : ∀ i α, coefficients (extra i - VectorPolynomial.map
      ((basisGradeProjection (b.baseChange ℝ) w 1).restrictScalars ℚ) (extra i)) α ∈
        V ⊔ (F.realLayer (j + 1)).toSubmodule) :
    ∀ i α, coefficients (extra i - VectorPolynomial.map
      ((basisGradeProjection (b.baseChange ℝ) w 1).restrictScalars ℚ)
      ((MvPolynomial.pderiv i).toLinearMap.rTensor (ℝ ⊗[ℚ] L) P.coord)) α ∈
        V ⊔ (F.realLayer (j + 1)).toSubmodule := by
  intro i α
  have hbalance := F.formal_derivative_horizontal_balance b w hF hs V hV P small rational extra
    hsystem hsmall hrational i α
  have h := (V ⊔ (F.realLayer (j + 1)).toSubmodule).sub_mem (hextra i α) (Submodule.mem_sup_left hbalance)
  simp only [map_sub, Finsupp.sub_apply] at h ⊢
  convert h using 1
  abel

include hF in
theorem formal_lift_nonhorizontal_remainder
    (V : Submodule ℝ (ℝ ⊗[ℚ] L)) (hV : BasisGradedSubmodule (b.baseChange ℝ) w V)
    {j : ℕ} (hj : 1 ≤ j) (X : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) (k : ℝ ⊗[ℚ] L)
    (hk : basisGradeProjection (b.baseChange ℝ) w 1 k = k)
    (hX : ∀ α, coefficients (X - monomial 0 k) α ∈ V ⊔ (F.realLayer (j + 1)).toSubmodule) :
    ∀ α, coefficients (X - VectorPolynomial.map
      ((basisGradeProjection (b.baseChange ℝ) w 1).restrictScalars ℚ) X) α ∈
        V ⊔ (F.realLayer (j + 1)).toSubmodule := by
  have hproj (x : ℝ ⊗[ℚ] L) (hx : x ∈ V ⊔ (F.realLayer (j + 1)).toSubmodule) :
      basisGradeProjection (b.baseChange ℝ) w 1 x ∈ V ⊔ (F.realLayer (j + 1)).toSubmodule := by
    obtain ⟨v, hv, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, F.realGradeProjection_eq_zero_of_mem_next_layer b w hF 1 z
      (F.realification.antitone (by omega) hz), add_zero]
    exact Submodule.mem_sup_left (hV 1 v hv)
  intro α
  have hkα : basisGradeProjection (b.baseChange ℝ) w 1 (coefficients (monomial 0 k : VectorPolynomial σ ℚ _) α) =
      coefficients (monomial 0 k : VectorPolynomial σ ℚ _) α := by
    rw [coefficients_monomial]
    by_cases hα : α = 0
    · subst α
      simpa only [Finsupp.single_eq_same] using hk
    · rw [Finsupp.single_eq_of_ne hα, map_zero]
  have h := (V ⊔ (F.realLayer (j + 1)).toSubmodule).sub_mem (hX α) (hproj _ (hX α))
  simp only [map_sub, Finsupp.sub_apply, hkα] at h
  simp only [map_sub, Finsupp.sub_apply, coefficients_map, LinearMap.restrictScalars_apply]
  convert h using 1
  abel

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

section General

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem formal_logDerivative_sub_pderiv_mem_two (hs : 1 ≤ s) (i : σ)
    (A : PolynomialGroup σ F.lowerCentralSeries_eq_bot) :
    ∀ α, coefficients (formalLogDerivative i A - (MvPolynomial.pderiv i).toLinearMap.rTensor L A.coord) α ∈ F.layer 2 := by
  have hA : ∀ α, coefficients A.coord α ∈ F.layer 1 := by intro α; rw [F.one_eq_top]; trivial
  have hD := pderiv_mem_submodule (F.layer 1) A.coord hA i
  have h := F.polynomialFiltration.dualLogDerivative_sub_tangent_mem_layer hs
    (i := 1) (j := 1) (formalPolynomialJetHom i A)
    (by rw [formalPolynomialJet_base]; exact hA) (by rw [formalPolynomialJet_tangent]; exact hD)
  rw [formalPolynomialJet_tangent] at h
  exact h

theorem formal_reabsorption_preserves_layer_two (hs : 2 ≤ s) (V : Submodule ℚ L) (i : σ)
    (A B : PolynomialGroup σ F.lowerCentralSeries_eq_bot)
    (small rational left right : VectorPolynomial σ ℚ L)
    (hsmall : ∀ α, coefficients small α ∈ V ⊔ F.layer 2)
    (hrational : ∀ α, coefficients rational α ∈ V ⊔ F.layer 2)
    (hleft : ∀ α, coefficients (left - (MvPolynomial.pderiv i).toLinearMap.rTensor L A.coord) α ∈ V ⊔ F.layer 2)
    (hright : ∀ α, coefficients (right - (MvPolynomial.pderiv i).toLinearMap.rTensor L B.coord) α ∈ V ⊔ F.layer 2) :
    (∀ α, coefficients (dualAdjoint A⁻¹ (small - formalLogDerivative i A) + left) α ∈ V ⊔ F.layer 2) ∧
      ∀ α, coefficients (dualAdjoint B rational - formalLogDerivative i B + right) α ∈ V ⊔ F.layer 2 := by
  let W := coefficientSubmodule (σ := σ) (V ⊔ F.layer 2)
  have hA : ∀ α, coefficients A⁻¹.coord α ∈ F.layer 1 := by intro α; rw [F.one_eq_top]; trivial
  have hB : ∀ α, coefficients B.coord α ∈ F.layer 1 := by intro α; rw [F.one_eq_top]; trivial
  have ha := F.polynomialFiltration.adjoint_correction_sub_mem_layer hs 1 A⁻¹ hA (small - formalLogDerivative i A)
  have hb := F.polynomialFiltration.adjoint_correction_sub_mem_layer hs 1 B hB rational
  have hYa := F.formal_logDerivative_sub_pderiv_mem_two (by omega) i A
  have hYb := F.formal_logDerivative_sub_pderiv_mem_two (by omega) i B
  have haW : dualAdjoint A⁻¹ (small - formalLogDerivative i A) - (small - formalLogDerivative i A) ∈ W :=
    fun α => Submodule.mem_sup_right (ha α)
  have hbW : dualAdjoint B rational - rational ∈ W := fun α => Submodule.mem_sup_right (hb α)
  have hYaW : formalLogDerivative i A - (MvPolynomial.pderiv i).toLinearMap.rTensor L A.coord ∈ W :=
    fun α => Submodule.mem_sup_right (hYa α)
  have hYbW : formalLogDerivative i B - (MvPolynomial.pderiv i).toLinearMap.rTensor L B.coord ∈ W :=
    fun α => Submodule.mem_sup_right (hYb α)
  constructor
  · have h : dualAdjoint A⁻¹ (small - formalLogDerivative i A) + left ∈ W := by
      convert W.add_mem (W.sub_mem (W.add_mem hsmall haW) hYaW) hleft using 1
      abel
    exact h
  · have h : dualAdjoint B rational - formalLogDerivative i B + right ∈ W := by
      convert W.add_mem (W.sub_mem (W.add_mem hrational hbW) hYbW) hright using 1
      abel
    exact h

end General

variable {μ σ K L : Type*} [AddCommGroup K] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis μ ℚ L) (w : μ → ℕ)
  (hF : ∀ d, F.layer d = Submodule.span ℚ (b '' {i | d ≤ w i}))

include hF in
theorem formal_degree_two_reabsorption (hs : 2 ≤ s)
    (U : LieSubalgebra ℚ (ℝ ⊗[ℚ] L)) (V : Submodule ℝ (ℝ ⊗[ℚ] L))
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V) (hV : BasisGradedSubmodule (b.baseChange ℝ) w V)
    (I : K →+ ℝ ⊗[ℚ] L) (hI : ∀ x, basisGradeProjection (b.baseChange ℝ) w 1 (I x) = I x)
    (P A B : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot)
    (hAU : ∀ α, coefficients A.coord α ∈ U)
    (hAhom : ∀ α, Finsupp.weight (fun _ : σ => (1 : ℕ)) α ≠ 1 → coefficients A.coord α = 0)
    (hBhom : ∀ α, Finsupp.weight (fun _ : σ => (1 : ℕ)) α ≠ 1 → coefficients B.coord α = 0)
    (S R : K →+ VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (small rational : σ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) (k a c : σ → K)
    (ha : ∀ i, I (a i) = coefficients A.coord (Finsupp.single i 1))
    (hc : ∀ i, I (c i) = coefficients B.coord (Finsupp.single i 1))
    (hSR : PolynomialLiftSystemMod (V.restrictScalars ℚ) P S R)
    (hsystem : PolynomialDerivativeSystemMod (V.restrictScalars ℚ) P small rational (fun i => S (k i)))
    (hsmall : ∀ i α, coefficients (small i) α ∈ V ⊔ (F.realLayer 2).toSubmodule)
    (hrational : ∀ i α, coefficients (rational i) α ∈ V ⊔ (F.realLayer 2).toSubmodule)
    (hS : ∀ x α, coefficients (dualAdjoint A⁻¹ (S x) - monomial 0 (I x)) α ∈ V ⊔ (F.realLayer 3).toSubmodule)
    (hR : ∀ x α, coefficients (dualAdjoint B (R x) - monomial 0 (I x)) α ∈ V ⊔ (F.realLayer 3).toSubmodule) :
    let P' := A⁻¹ * P * B⁻¹
    let S' := (dualAdjointAddEquiv A⁻¹).toAddMonoidHom.comp S
    let R' := (dualAdjointAddEquiv B).toAddMonoidHom.comp R
    let small' := fun i => dualAdjoint A⁻¹ (small i - formalLogDerivative i A) + S' (a i)
    let rational' := fun i => dualAdjoint B (rational i) - formalLogDerivative i B + R' (c i)
    let extra' := fun i => S' (k i - a i - c i)
    PolynomialLiftSystemMod (V.restrictScalars ℚ) P' S' R' ∧
      PolynomialDerivativeSystemMod (V.restrictScalars ℚ) P' small' rational' extra' ∧
      (∀ i α, coefficients (small' i) α ∈ V ⊔ (F.realLayer 2).toSubmodule ∧
        coefficients (rational' i) α ∈ V ⊔ (F.realLayer 2).toSubmodule) ∧
      ∀ i α, coefficients (extra' i - VectorPolynomial.map
        ((basisGradeProjection (b.baseChange ℝ) w 1).restrictScalars ℚ)
        ((MvPolynomial.pderiv i).toLinearMap.rTensor (ℝ ⊗[ℚ] L) P'.coord)) α ∈ V ⊔ (F.realLayer 3).toSubmodule := by
  intro P' S' R' small' rational' extra'
  have hsystem' := formal_remove_and_absorb U (V.restrictScalars ℚ) hUV P A B hAU S R
    small rational k a c hSR hsystem
  have hWiff (d : ℕ) (x : ℝ ⊗[ℚ] L) :
      x ∈ V.restrictScalars ℚ ⊔ F.realification.layer d ↔ x ∈ V ⊔ (F.realLayer d).toSubmodule := by
    change x ∈ V.restrictScalars ℚ ⊔ (F.realLayer d).toSubmodule.restrictScalars ℚ ↔ _
    rw [← Submodule.restrictScalars_sup]
    rfl
  have h32 : V.restrictScalars ℚ ⊔ F.realification.layer 3 ≤ V.restrictScalars ℚ ⊔ F.realification.layer 2 :=
    sup_le_sup_left (F.realification.antitone (by decide : 2 ≤ 3)) _
  have hlow (i : σ) := F.realification.formal_reabsorption_preserves_layer_two hs (V.restrictScalars ℚ) i A B
    (small i) (rational i) (S' (a i)) (R' (c i))
    (fun α => (hWiff 2 _).mpr (hsmall i α)) (fun α => (hWiff 2 _).mpr (hrational i α))
    (fun α => by
      rw [homogeneous_one_pderiv A.coord hAhom i, ← ha i]
      exact h32 ((hWiff 3 _).mpr (hS (a i) α)))
    (fun α => by
      rw [homogeneous_one_pderiv B.coord hBhom i, ← hc i]
      exact h32 ((hWiff 3 _).mpr (hR (c i) α)))
  have hsmall' : ∀ i α, coefficients (small' i) α ∈ V ⊔ (F.realLayer 2).toSubmodule :=
    fun i α => (hWiff 2 _).mp ((hlow i).1 α)
  have hrational' : ∀ i α, coefficients (rational' i) α ∈ V ⊔ (F.realLayer 2).toSubmodule :=
    fun i α => (hWiff 2 _).mp ((hlow i).2 α)
  refine ⟨hsystem'.1, hsystem'.2, (fun i α => ⟨hsmall' i α, hrational' i α⟩), ?_⟩
  apply F.formal_extra_horizontal_equation b w hF hs V hV 2 P' small' rational' extra'
    hsystem'.2 hsmall' hrational'
  intro i
  exact F.formal_lift_nonhorizontal_remainder b w hF V hV (by decide : 1 ≤ 2)
    (extra' i) (I (k i - a i - c i)) (hI _) (hS _)

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedLongMixedCoefficientBound
noncomputable section
namespace OAI

section

namespace Erdos3

-- Reuse the preceding proof of continuousPolynomialDensity_coefficient_bound.

namespace VectorPolynomial

open Module Submodule

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ) (hσ1 : ∀ j, σ j ≤ 1)

include hσ1 in
theorem allocatedLayerCoefficient_scaled_bounds (j : Fin m)
    (a : (I j → BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℝ) ×
      (Fin (n j) → BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ))
    (ha : mixedArraySupported (allocatedLayerCenters B U b S j) (allocatedLayerWidths B U b S j)
      (allocatedLayerIntegerPMFs B U b hR hσ S j) a) (d) :
    (∀ i, |a.1 i d| * monomialScale (layerSamplerBox B U b S) d.val ≤ R j) ∧
      (∀ i, |(a.2 i d : ℝ) / basisAxisScale (b j) i| *
        monomialScale (layerSamplerBox B U b S) d.val ≤ R j) := by
  have hT : ∀ v, 0 < layerSamplerBox B U b S v :=
    fun v => lt_of_lt_of_le zero_lt_one (layerSamplerBox_one_le B U b S v)
  have hs := (allocatedArraySupported_iff_rows Subtype.val (layerSamplerBox B U b S)
    (layerContinuousPrincipalSlots B j) (constantCoefficientSlot _ _) (R j) (σ j)
    (allocatedLayerIntegerPMFs B U b hR hσ S j) a).mp ha
  constructor
  · intro i
    exact (continuousPolynomialDensity_coefficient_bound Subtype.val _ hT _ _
      (layerContinuousPrincipalSlots_not_constant B j i) (hR j) (hσ j) (hσ1 j) (hs.1 i) d).trans
        (by linarith [hR j])
  · intro i
    exact (allocatedIntegerCoefficient_bound (layerIntegerPrincipalSlots B j i) (constantCoefficientSlot _ _)
      (j.val + 1) (basisAxisScale (b j) i) S.value (layerTailDegree m) (Nat.zero_lt_succ _) (basisAxisScale_pos (b j) i)
      S.positive (layerSamplerBox B U b S) hT (layerSamplerBox_le B U b S) Subtype.val
      (fun d => d.property.trans (layerDegree_le_tailDegree j))
      (R j) (σ j) (hR j) (hσ j) (hσ1 j) (S.gap j i) (S.width j)
      (layerIntegerPrincipalSlots_not_constant B j i) rfl
      (layerSamplerSides_integer_principal B U b R S.value j i) d (hs.2 i d)).trans (by linarith [hR j])

variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
variable (hsmall : ∀ j, C j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)

include hσ1 C hC hchart hsmall

theorem allocatedLayerLiftCoefficient_bound (j : Fin m) (a)
    (ha : mixedArraySupported (allocatedLayerCenters B U b S j) (allocatedLayerWidths B U b S j)
      (allocatedLayerIntegerPMFs B U b hR hσ S j) a) (d) (i : J j) :
    |mixedLiftCoefficient (euclideanSubspace (U j)) (b j) (o j) a d i| ≤
      (1 / 4 : ℝ) / monomialScale (layerSamplerBox B U b S) d.val := by
  have hT : ∀ v, 0 < layerSamplerBox B U b S v :=
    fun v => lt_of_lt_of_le zero_lt_one (layerSamplerBox_one_le B U b S v)
  have ha' := allocatedLayerCoefficient_scaled_bounds B U b hR hσ S hσ1 j a ha d
  have hs := monomialScale_pos (layerSamplerBox B U b S) hT d.val
  have hbnd := mixedRealPoint_scaled_coordinate_bound (euclideanSubspace (U j)) (b j) (o j)
    (hC j) (hR j).le hs (hchart j) (fun k => a.1 k d)
    (fun k => (a.2 k d : ℝ) / basisAxisScale (b j) k) ha'.1 ha'.2 i
  exact hbnd.trans (div_le_div_of_nonneg_right (by simpa only [mul_assoc] using hsmall j) hs.le)

theorem allocatedLayerLiftPolynomial_coefficient_bound (j : Fin m) (a)
    (ha : mixedArraySupported (allocatedLayerCenters B U b S j) (allocatedLayerWidths B U b S j)
      (allocatedLayerIntegerPMFs B U b hR hσ S j) a) (α : LayerSamplerVariables G I n B →₀ ℕ) (i : J j) :
    |(mixedLiftPolynomial (euclideanSubspace (U j)) (b j) (o j) Subtype.val a i).coeff α| ≤
      (1 / 4 : ℝ) / monomialScale (layerSamplerBox B U b S) α := by
  exact mixedLiftPolynomial_coefficient_bound _ (b j) (o j) Subtype.val Subtype.val_injective a
    (layerSamplerBox B U b S) (fun v => lt_of_lt_of_le zero_lt_one (layerSamplerBox_one_le B U b S v))
    (by norm_num) (allocatedLayerLiftCoefficient_bound B U b hR hσ S hσ1 o C hC hchart hsmall j a ha) α i

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ) (hσ1 : ∀ j, σ j ≤ 1)

include hσ1

theorem allocatedLayerLiftCoefficient_radius_bound
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (j : Fin m) {C : ℝ} (hC : 0 ≤ C)
    (hchart : ∀ v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C * ‖v‖)
    (a) (ha : mixedArraySupported (allocatedLayerCenters B U b S j)
      (allocatedLayerWidths B U b S j) (allocatedLayerIntegerPMFs B U b hR hσ S j) a)
    (d : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) (i : J j) :
    |mixedLiftCoefficient (euclideanSubspace (U j)) (b j) (o j) a d i| ≤
      (C * (((Fintype.card (I j) : ℝ) + 1) * R j)) /
        monomialScale (layerSamplerBox B U b S) d.val := by
  have hT : ∀ v, 0 < layerSamplerBox B U b S v :=
    fun v => lt_of_lt_of_le zero_lt_one (layerSamplerBox_one_le B U b S v)
  have h := allocatedLayerCoefficient_scaled_bounds B U b hR hσ S hσ1 j a ha d
  exact mixedRealPoint_scaled_coordinate_bound _ (b j) (o j) hC (hR j).le
    (monomialScale_pos _ hT d.val) hchart _ _ h.1 h.2 i

theorem allocatedLayerLiftPolynomial_radius_bound
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (j : Fin m) {C : ℝ} (hC : 0 ≤ C)
    (hchart : ∀ v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C * ‖v‖)
    (a) (ha : mixedArraySupported (allocatedLayerCenters B U b S j)
      (allocatedLayerWidths B U b S j) (allocatedLayerIntegerPMFs B U b hR hσ S j) a)
    (α : LayerSamplerVariables G I n B →₀ ℕ) (i : J j) :
    |(mixedLiftPolynomial (euclideanSubspace (U j)) (b j) (o j) Subtype.val a i).coeff α| ≤
      (C * (((Fintype.card (I j) : ℝ) + 1) * R j)) /
        monomialScale (layerSamplerBox B U b S) α := by
  exact mixedLiftPolynomial_coefficient_bound _ (b j) (o j) Subtype.val Subtype.val_injective a
    (layerSamplerBox B U b S)
    (fun v => lt_of_lt_of_le zero_lt_one (layerSamplerBox_one_le B U b S v))
    (mul_nonneg hC (mul_nonneg (by positivity) (hR j).le))
    (allocatedLayerLiftCoefficient_radius_bound B U b hR hσ S hσ1 o j hC hchart a ha) α i

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AffineCoveredJetDensity
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory VectorPolynomial
open scoped BigOperators Classical

theorem exists_affine_covered_density (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {K : Type*} [Fintype K]
    (root : K → ℤ) (difference : Fin q → K → ℤ) {P : ℝ}, 0 ≤ P →
    (Fintype.card K : ℝ) ≤ P →
    (∀ (s : Finset (Fin q)) k, |((affineSite root difference s (some k) : ℤ) : ℝ)| ≤ Real.exp P) →
    ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ Real.exp ((P + A) ^ A) ∧
      ∀ {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
      [CompactSpace (CoefficientTorus (K := K) U)]
      [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
      [MeasurableSpace (SiteTorus (Finset (Fin q)) U)] [BorelSpace (SiteTorus (Finset (Fin q)) U)]
      (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
      (D : CoefficientTorus (K := K) U → ℝ), Continuous D →
      ∀ {B : ℝ}, (∀ x, D x ∈ Set.Icc (0 : ℝ) B) → (∫ x, D x ∂μ) = 1 →
      let E := coefficientSiteTorusMap U (fun s k => affineSite root difference s (some k))
      let π := Set.rangeFactorization E
      let C := quotientIntegerCover (coefficientIntegerLattice U) d
      ∃ g : Set.range E → ℝ, Continuous g ∧ (∀ y, g y ∈ Set.Icc (0 : ℝ) B) ∧
        Integrable g (μ.map π) ∧ (∫ y, g y ∂μ.map π) = 1 ∧
        (realDensityMeasure μ (fun x => D (C x))).map π = realDensityMeasure (μ.map π) g ∧
        ∀ {I F : Type*} [Fintype F]
          (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ) (c : F → ℂ) {η : ℝ},
          (∀ x, ‖coefficientTorusFourierSum U frequency c x - (D x : ℂ)‖ ≤ η) →
          ∀ (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ)),
          (∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j)) →
          ∀ (hm : ∀ j e, coefficients (p j) e ∈ U j) (b : Option K → I → ℝ),
            ‖affineCubeFourierProjection U root difference frequency p c b -
              (g (π (affineCoefficientCoverSample U p hm d b)) : ℂ)‖ ≤ η := by
  obtain ⟨A, hA, hbudget⟩ := exists_geometric_positive_cover_budget m q
  refine ⟨A, hA, ?_⟩
  intro K _ root difference P hP hK hsite
  let site := fun s k => affineSite root difference s (some k)
  obtain ⟨d, T, hd, hT, hbound⟩ := exists_common_integer_site_residual
    (fun j : Fin m => boundedSiteMatrix (j.val + 1) site) (fun _ => exponentialSiteHeight m P)
    (fun _ => exponentialSiteHeight_pos m P)
    (fun j => boundedSiteMatrix_height_of_exp m (Nat.succ_le_of_lt j.isLt) site hsite)
  have hperiod := hbound (geometricSiteBudget_nonneg m q hP)
    (fun j => boundedCoefficientExponent_card_le_geometricSiteBudget m q
      (Nat.succ_le_of_lt j.isLt) hP hK)
    (cubeSites_card_le_geometricSiteBudget m q hP)
    (fun _ => (exponentialSiteHeight_le m hP).trans
      (Real.exp_le_exp.mpr (degree_mul_le_geometricSiteBudget m q hP)))
  refine ⟨d, hd, ?_, ?_⟩
  · exact hperiod.trans (Real.exp_le_exp.mpr (by simpa only [Fintype.card_fin] using hbudget P hP))
  intro J _ U _ _ _ _ _ μ _ _ D hD B hcap hmass E π C
  let R := coefficientSiteResidual U site (fun _ => d) T
  let hR := coefficientSiteResidual_preserves_lattice U site (fun _ => d) T
  obtain ⟨g, hgc, hgb, hgi, hgmass, hg, hlaw⟩ :=
    exists_covered_coefficient_density U site d hd T (fun j x => hT j x) μ D hD hcap hmass
  refine ⟨g, hgc, hgb, hgi, hgmass, hlaw, ?_⟩
  intro I F _ frequency c η happrox p hp hm b
  have hfactor (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ) :
      (coefficientArrayFunctional U frequency).comp R = 0 ↔
        affineCubeModeFactors U root difference frequency := by
    change (coefficientArrayFunctional U frequency).comp
      (coefficientSiteResidual U site (fun _ => d) T) = 0 ↔ _
    rw [coefficientSiteResidual_zero_iff U site (fun _ => d) T (fun _ => hd) (fun j x => hT j x),
      affineCubeModeFactors_iff_bounded]
  have hb (x) : ‖D x‖ ≤ B := by rw [Real.norm_of_nonneg (hcap x).1]; exact (hcap x).2
  have he := coefficientTorusFourierProjection_approx_residualAverage U R hR root difference hfactor
    frequency c μ D happrox (affineSampleCoefficientTorus U p hm b)
    (coefficientResidual_section_integrable U R hR μ D hD hb _)
  have hvalue := hg (affineCoefficientCoverSample U p hm d b)
  rw [affineCoefficientCoverSample_projection U p hm d hd b] at hvalue
  rw [hvalue]
  simpa only [coefficientTorusCharacter_sample U _ p hp hm b, affineCubeFourierProjection] using he

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory VectorPolynomial
open scoped Classical

theorem exists_affine_covered_euclidean_density (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {K : Type*} [Fintype K]
    (root : K → ℤ) (difference : Fin q → K → ℤ) {P : ℝ}, 0 ≤ P →
    (Fintype.card K : ℝ) ≤ P →
    (∀ (s : Finset (Fin q)) k, |((affineSite root difference s (some k) : ℤ) : ℝ)| ≤ Real.exp P) →
    ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ Real.exp ((P + A) ^ A) ∧
      ∀ (a : ℤ), a ≠ 0 →
      integerScalarLattice (Fin q) a ≤ (Matrix.of difference).mulVecLin.range →
      ∀ {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
      [CompactSpace (CoefficientTorus (K := K) U)]
      [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
      [MeasurableSpace (SiteTorus (Finset (Fin q)) U)] [BorelSpace (SiteTorus (Finset (Fin q)) U)]
      (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
      (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
        (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
      [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
      (D : CoefficientTorus (K := K) U → ℝ), Continuous D →
      ∀ {B : ℝ}, (∀ x, D x ∈ Set.Icc (0 : ℝ) B) → (∫ x, D x ∂μ) = 1 →
      let F := euclideanCoefficientJetMap U root (Matrix.of difference)
        (fun j => (Subtype.val : BoundedBooleanJet (Fin q) (j.val + 1) → Finset (Fin q)))
      let C := quotientIntegerCover (coefficientIntegerLattice U) d
      let ξ := Measure.pi (fun j => Measure.pi (fun _ : BoundedBooleanJet (Fin q) (j.val + 1) => ν j))
      ∃ f : EuclideanJetLayers U (fun j => BoundedBooleanJet (Fin q) (j.val + 1)) → ℝ,
        Continuous f ∧ (∀ z, f z ∈ Set.Icc (0 : ℝ) B) ∧ Integrable f ξ ∧
        (∫ z, f z ∂ξ) = 1 ∧
        (realDensityMeasure μ (fun x => D (C x))).map F = realDensityMeasure ξ f ∧
        ∀ {I G : Type*} [Fintype G]
          (frequency : G → ∀ j, (K →₀ ℕ) → J j → ℤ) (c : G → ℂ) {η : ℝ},
          (∀ x, ‖coefficientTorusFourierSum U frequency c x - (D x : ℂ)‖ ≤ η) →
          ∀ (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ)),
          (∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j)) →
          ∀ (hm : ∀ j e, coefficients (p j) e ∈ U j) (b : Option K → I → ℝ),
            ‖affineCubeFourierProjection U root difference frequency p c b -
              (f (F (affineCoefficientCoverSample U p hm d b)) : ℂ)‖ ≤ η := by
  obtain ⟨A, hA, hcover⟩ := exists_affine_covered_density m q
  refine ⟨A, hA, ?_⟩
  intro K _ root difference P hP hK hsite
  obtain ⟨d, hd, hdb, hcover⟩ := hcover root difference hP hK hsite
  refine ⟨d, hd, hdb, ?_⟩
  intro a ha hperiod J _ U _ _ _ _ _ μ _ _ ν _ _ D hD B hcap hmass F C ξ
  obtain ⟨g, hgc, hgb, _, hgmass, hglaw, hgapprox⟩ := hcover U μ D hD hcap hmass
  obtain ⟨hfc, hfb, hfi, hfmass, hvalue, hflaw⟩ := siteImage_density_euclideanJet U root
    (Matrix.of difference) a ha hperiod μ ν (realDensityMeasure μ (fun x => D (C x)))
    g hgc hgb hgmass hglaw
  refine ⟨_, hfc, hfb, hfi, hfmass, hflaw, ?_⟩
  intro I G _ frequency c η happrox p hp hm b
  have he := hvalue (Set.rangeFactorization
    (coefficientSiteTorusMap U (integerAffineCube root (Matrix.of difference)))
    (affineCoefficientCoverSample U p hm d b))
  change (g ((euclideanSiteImageHomeomorph U root (Matrix.of difference) a ha hperiod).symm
    (F (affineCoefficientCoverSample U p hm d b)))) = _ at he
  rw [he]
  exact hgapprox frequency c happrox p hp hm b

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory VectorPolynomial
open scoped Classical

theorem exists_affine_covered_jet_density (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {K : Type*} [Fintype K]
    (root : K → ℤ) (difference : Fin q → K → ℤ) {P : ℝ}, 0 ≤ P →
    (Fintype.card K : ℝ) ≤ P →
    (∀ (s : Finset (Fin q)) k, |((affineSite root difference s (some k) : ℤ) : ℝ)| ≤ Real.exp P) →
    ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ Real.exp ((P + A) ^ A) ∧
      ∀ (a : ℤ), a ≠ 0 →
      integerScalarLattice (Fin q) a ≤ (Matrix.of difference).mulVecLin.range →
      ∀ {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
      [CompactSpace (CoefficientTorus (K := K) U)]
      [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
      [MeasurableSpace (SiteTorus (Finset (Fin q)) U)] [BorelSpace (SiteTorus (Finset (Fin q)) U)]
      [∀ j, MeasurableSpace (SubspaceArrayTorus (BoundedBooleanJet (Fin q) (j.val + 1)) (U j))]
      [∀ j, BorelSpace (SubspaceArrayTorus (BoundedBooleanJet (Fin q) (j.val + 1)) (U j))]
      (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
      (ν : ∀ j, Measure (SubspaceArrayTorus (BoundedBooleanJet (Fin q) (j.val + 1)) (U j)))
      [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
      (D : CoefficientTorus (K := K) U → ℝ), Continuous D →
      ∀ {B : ℝ}, (∀ x, D x ∈ Set.Icc (0 : ℝ) B) → (∫ x, D x ∂μ) = 1 →
      let F := coefficientBooleanJetTorusMap U root (Matrix.of difference)
        (fun j => (Subtype.val : BoundedBooleanJet (Fin q) (j.val + 1) → Finset (Fin q)))
      let C := quotientIntegerCover (coefficientIntegerLattice U) d
      ∃ f : LowBooleanJetTorus (Fin q) U → ℝ, Continuous f ∧
        (∀ z, f z ∈ Set.Icc (0 : ℝ) B) ∧ Integrable f (Measure.pi ν) ∧
        (∫ z, f z ∂Measure.pi ν) = 1 ∧
        (realDensityMeasure μ (fun x => D (C x))).map F = realDensityMeasure (Measure.pi ν) f ∧
        ∀ {I G : Type*} [Fintype G]
          (frequency : G → ∀ j, (K →₀ ℕ) → J j → ℤ) (c : G → ℂ) {η : ℝ},
          (∀ x, ‖coefficientTorusFourierSum U frequency c x - (D x : ℂ)‖ ≤ η) →
          ∀ (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ)),
          (∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j)) →
          ∀ (hm : ∀ j e, coefficients (p j) e ∈ U j) (b : Option K → I → ℝ),
            ‖affineCubeFourierProjection U root difference frequency p c b -
              (f (F (affineCoefficientCoverSample U p hm d b)) : ℂ)‖ ≤ η := by
  obtain ⟨A, hA, hcover⟩ := exists_affine_covered_density m q
  refine ⟨A, hA, ?_⟩
  intro K _ root difference P hP hK hsite
  obtain ⟨d, hd, hdb, hcover⟩ := hcover root difference hP hK hsite
  refine ⟨d, hd, hdb, ?_⟩
  intro a ha hperiod J _ U _ _ _ _ _ _ _ μ _ _ ν _ _ D hD B hcap hmass F C
  obtain ⟨g, hgc, hgb, _, hgmass, hglaw, hgapprox⟩ := hcover U μ D hD hcap hmass
  obtain ⟨f, hfc, hfb, hfi, hfmass, hvalue, hflaw⟩ := siteImage_density_lowJet U root
    (Matrix.of difference) a ha hperiod μ ν (realDensityMeasure μ (fun x => D (C x)))
    g hgc hgb hgmass hglaw
  refine ⟨f, hfc, hfb, hfi, hfmass, hflaw, ?_⟩
  intro I G _ frequency c η happrox p hp hm b
  have he := hvalue (Set.rangeFactorization
    (coefficientSiteTorusMap U (integerAffineCube root (Matrix.of difference)))
    (affineCoefficientCoverSample U p hm d b))
  change f (F (affineCoefficientCoverSample U p hm d b)) = _ at he
  rw [he]
  exact hgapprox frequency c happrox p hp hm b

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedJetChartSupport
noncomputable section
namespace OAI

section

namespace Erdos3

open Module Submodule
open scoped BigOperators Matrix

theorem boundedCoefficientJetMatrix_scaled_entry_bound {α K O : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] [Fintype O] [DecidableEq O]
    (root : K → ℤ) (A : Matrix α K ℤ) (T : K → ℝ) (hT : ∀ k, 0 < T k)
    (hroot : ∀ k, |(root k : ℝ) / T k| ≤ 1)
    (hA : ∀ i k, |(A i k : ℝ) / T k| ≤ 1)
    (h : ℕ) (rows : O → Finset α) (o : O) (e : VectorPolynomial.BoundedCoefficientExponent K h) :
    |(boundedCoefficientJetMatrix root A h rows o e : ℝ)| / monomialScale T e.val ≤
      (2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ h := by
  let e' := boundedCoefficientIntegerExponentEquiv K h e
  have he := congrFun (congrFun (normalizedBoundedIntegerJetMatrix_eq root A h rows T
    (H := 1) one_ne_zero) o) e'
  rw [normalizedIntegerColumns_entry_div] at he
  have hb := boundedDegreeRealJetMatrix_entry_bound _ _ hroot hA h rows o e'
  rw [← he] at hb
  change |(boundedDegreeIntegerJetMatrix root A h rows o e' : ℝ)| / monomialScale T e'.val ≤ _
  simpa only [div_one, mul_one_div, abs_div, abs_of_pos (monomialScale_pos T hT e'.val)] using hb

namespace VectorPolynomial

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)

theorem allocatedLayerSupported_jet_quarter {α : Type*} [Fintype α] [DecidableEq α]
    {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
    (root : LayerSamplerVariables G I n B → ℤ)
    (A : Matrix α (LayerSamplerVariables G I n B) ℤ) (rows : ∀ j, O j → Finset α)
    (hroot : ∀ k, |(root k : ℝ) / layerSamplerBox B U b S k| ≤ 1)
    (hA : ∀ i k, |(A i k : ℝ) / layerSamplerBox B U b S k| ≤ 1)
    (hσ1 : ∀ j, σ j ≤ 1) (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hsmall : ∀ j, (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
      ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ (j.val + 1)) *
      (C j * (((Fintype.card (I j) : ℝ) + 1) * R j)) ≤ 1 / 4)
    (j : Fin m) (a)
    (ha : mixedArraySupported (allocatedLayerCenters B U b S j) (allocatedLayerWidths B U b S j)
      (allocatedLayerIntegerPMFs B U b hR hσ S j) a) (t : O j) (i : J j) :
    |normalizedLatticePoint (euclideanSubspace (U j)) (b j)
      (orthonormalMixedChart (o j) (mixedArrayRegroup _ _ _
        (mixedArrayIntegerImage (boundedCoefficientJetMatrix root A (j.val + 1) (rows j)) a) t)) i| ≤ 1 / 4 := by
  classical
  let T := layerSamplerBox B U b S
  let Q := C j * (((Fintype.card (I j) : ℝ) + 1) * R j)
  let M := (2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ (j.val + 1)
  have hT (k) : 0 < T k := lt_of_lt_of_le zero_lt_one (layerSamplerBox_one_le B U b S k)
  have hQ : 0 ≤ Q := mul_nonneg (hC j) (mul_nonneg (by positivity) (hR j).le)
  have hc (e : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) :
      |mixedLiftCoefficient (euclideanSubspace (U j)) (b j) (o j) a e i| ≤ Q / monomialScale T e.val := by
    have h := allocatedLayerCoefficient_scaled_bounds B U b hR hσ S hσ1 j a ha e
    exact mixedRealPoint_scaled_coordinate_bound _ (b j) (o j) (hC j) (hR j).le
      (monomialScale_pos T hT e.val) (hchart j) _ _ h.1 h.2 i
  have hterm (e : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) :
      |(boundedCoefficientJetMatrix root A (j.val + 1) (rows j) t e : ℝ) *
        mixedLiftCoefficient (euclideanSubspace (U j)) (b j) (o j) a e i| ≤ M * Q := by
    rw [abs_mul]
    calc
      _ ≤ |(boundedCoefficientJetMatrix root A (j.val + 1) (rows j) t e : ℝ)| *
          (Q / monomialScale T e.val) := mul_le_mul_of_nonneg_left (hc e) (abs_nonneg _)
      _ = (|(boundedCoefficientJetMatrix root A (j.val + 1) (rows j) t e : ℝ)| /
          monomialScale T e.val) * Q := by ring
      _ ≤ M * Q := mul_le_mul_of_nonneg_right
        (boundedCoefficientJetMatrix_scaled_entry_bound root A T hT hroot hA _ (rows j) t e) hQ
  have he := congrArg (fun v : EuclideanSpace ℝ (J j) => v i)
    (mixedArrayIntegerImage_point (euclideanSubspace (U j)) (b j) (o j)
      (boundedCoefficientJetMatrix root A (j.val + 1) (rows j)) a t)
  change _ = (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : J j => ℝ) i) _ at he
  rw [map_sum] at he
  simp only [map_zsmul, zsmul_eq_mul] at he
  rw [he]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _e : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1), M * Q :=
      Finset.sum_le_sum (fun e _ => hterm e)
    _ = (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) * M * Q := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
    _ ≤ 1 / 4 := hsmall j

end VectorPolynomial
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.FixedKernelEuclideanDensity
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial

theorem exists_fixed_kernel_site_residual (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {K₀ : Type*} [Fintype K₀]
    (root₀ : K₀ → ℤ) (difference₀ : Fin q → K₀ → ℤ)
    (a : ℤ) (_ha : a ≠ 0)
    (_hperiod : integerScalarLattice (Fin q) a ≤ (Matrix.of difference₀).mulVecLin.range)
    {P : ℝ} (_hP : 0 ≤ P) (_hK : (Fintype.card K₀ : ℝ) ≤ P)
    (_hsite : ∀ (s : Finset (Fin q)) k,
      |((affineSite root₀ difference₀ s (some k) : ℤ) : ℝ)| ≤ Real.exp P),
    ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ Real.exp ((P + A) ^ A) ∧
    ∀ {K : Type*} [Fintype K] (root : K → ℤ) (difference : Fin q → K → ℤ)
    (e : K₀ → K) (_hroot : ∀ k, root (e k) = root₀ k)
    (_hdifference : ∀ i k, difference i (e k) = difference₀ i k),
    ∃ T : ∀ j : Fin m, Matrix (BoundedCoefficientExponent K (j.val + 1)) (Finset (Fin q)) ℤ,
    ∀ (j : Fin m) {W : Type*} [AddCommGroup W] [Module ℝ W]
      (x : BoundedCoefficientExponent K (j.val + 1) → W),
      let E := boundedSiteMatrix (j.val + 1) (fun s k => affineSite root difference s (some k))
      matrixModuleAction (fun s i => (E s i : ℝ))
        (matrixModuleAction (fun i s => (T j i s : ℝ))
          (matrixModuleAction (fun s i => (E s i : ℝ)) x)) =
        (d : ℝ) • matrixModuleAction (fun s i => (E s i : ℝ)) x := by
  classical
  obtain ⟨A, hA, hbudget⟩ := exists_geometric_positive_cover_budget m q
  refine ⟨A, hA, ?_⟩
  intro K₀ _ root₀ difference₀ a ha hperiod P hP hK hsite
  let site₀ := fun s k => affineSite root₀ difference₀ s (some k)
  let E₀ := fun j : Fin m => boundedSiteMatrix (j.val + 1) site₀
  obtain ⟨d, T₀, hd, hT₀, hbound⟩ := exists_common_integer_site_residual E₀
    (fun _ => exponentialSiteHeight m P) (fun _ => exponentialSiteHeight_pos m P)
    (fun j => boundedSiteMatrix_height_of_exp m (Nat.succ_le_of_lt j.isLt) site₀ hsite)
  have hdb := hbound (geometricSiteBudget_nonneg m q hP)
    (fun j => boundedCoefficientExponent_card_le_geometricSiteBudget m q
      (Nat.succ_le_of_lt j.isLt) hP hK)
    (cubeSites_card_le_geometricSiteBudget m q hP)
    (fun _ => (exponentialSiteHeight_le m hP).trans
      (Real.exp_le_exp.mpr (degree_mul_le_geometricSiteBudget m q hP)))
  refine ⟨d, hd, hdb.trans (Real.exp_le_exp.mpr (by
    simpa only [Fintype.card_fin] using hbudget P hP)), ?_⟩
  intro K _ root difference e hroot hdifference
  let site := fun s k => affineSite root difference s (some k)
  have hs : (fun s k => site s (e k)) = site₀ := by
    funext s k
    simp only [site, site₀, affineSite, hroot, hdifference]
  refine ⟨fun j => extendIntegerSiteSection (boundedExponentMap e (j.val + 1)) (T₀ j), ?_⟩
  intro j W _ _ x
  have hc : (boundedSiteMatrix (j.val + 1) site).submatrix id (boundedExponentMap e (j.val + 1)) = E₀ j := by
    rw [boundedSiteMatrix_mapDomain, hs]
  obtain ⟨R, hR⟩ := boundedSiteMatrix_fixed_kernel_factor root₀ (Matrix.of difference₀)
    a ha hperiod (j.val + 1) root (Matrix.of difference)
  exact integerSiteResidual_extend_columns (E₀ j) (boundedSiteMatrix (j.val + 1) site)
    (boundedExponentMap e (j.val + 1)) hc R hR (T₀ j) d (hT₀ j) x

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.VectorPolynomial

open Polynomial

theorem exists_bounded_residual_cover_budget (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ P : ℝ, 0 ≤ P →
      geometricSiteBudget m q P + ((m : ℝ) + 2) * (geometricSiteBudget m q P + 2) ^ 36 ≤
        (P + A) ^ A := by
  let G : Polynomial ℕ := C (m + 1) * (X + 1) ^ (m + 1) + C (2 ^ q)
  obtain ⟨A, hA, h⟩ := exists_natPolynomial_eval_budget (G + C (m + 2) * (G + 2) ^ 36)
  refine ⟨A, hA, ?_⟩
  intro P hP
  simpa [G, geometricSiteBudget, Polynomial.eval₂_pow, Nat.cast_add] using h P hP

end Erdos3.VectorPolynomial

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial
open scoped BigOperators Classical

theorem exists_fixed_kernel_bounded_section (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {K₀ : Type*} [Fintype K₀]
    (root₀ : K₀ → ℤ) (difference₀ : Fin q → K₀ → ℤ)
    (a : ℤ) (_ha : a ≠ 0)
    (_hperiod : integerScalarLattice (Fin q) a ≤ (Matrix.of difference₀).mulVecLin.range)
    {P : ℝ} (_hP : 0 ≤ P) (_hK : (Fintype.card K₀ : ℝ) ≤ P)
    (_hsite : ∀ (s : Finset (Fin q)) k,
      |((affineSite root₀ difference₀ s (some k) : ℤ) : ℝ)| ≤ Real.exp P),
    ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ Real.exp ((P + A) ^ A) ∧
    ∀ {K : Type*} [Fintype K] (root : K → ℤ) (difference : Fin q → K → ℤ)
    (e : K₀ → K) (_hroot : ∀ k, root (e k) = root₀ k)
    (_hdifference : ∀ i k, difference i (e k) = difference₀ i k),
    ∃ T : ∀ j : Fin m, Matrix (BoundedCoefficientExponent K (j.val + 1)) (Finset (Fin q)) ℤ,
      (∀ j s, (∑ i, |(T j i s : ℝ)|) ≤ Real.exp ((P + A) ^ A)) ∧
      ∀ (j : Fin m) {W : Type*} [AddCommGroup W] [Module ℝ W]
        (x : BoundedCoefficientExponent K (j.val + 1) → W),
        let E := boundedSiteMatrix (j.val + 1) (fun s k => affineSite root difference s (some k))
        matrixModuleAction (fun s i => (E s i : ℝ))
          (matrixModuleAction (fun i s => (T j i s : ℝ))
            (matrixModuleAction (fun s i => (E s i : ℝ)) x)) =
          (d : ℝ) • matrixModuleAction (fun s i => (E s i : ℝ)) x := by
  obtain ⟨A, hA, hbudget⟩ := exists_bounded_residual_cover_budget m q
  refine ⟨A, hA, ?_⟩
  intro K₀ _ root₀ difference₀ a ha hperiod P hP hK hsite
  let site₀ := fun s k => affineSite root₀ difference₀ s (some k)
  let E₀ := fun j : Fin m => boundedSiteMatrix (j.val + 1) site₀
  obtain ⟨d, T₀, hd, hT₀, hbound⟩ := exists_bounded_common_site_residual E₀
    (fun _ => exponentialSiteHeight m P) (fun _ => exponentialSiteHeight_pos m P)
    (fun j => boundedSiteMatrix_height_of_exp m (Nat.succ_le_of_lt j.isLt) site₀ hsite)
  let G := geometricSiteBudget m q P
  have hG : 0 ≤ G := geometricSiteBudget_nonneg m q hP
  have hcard (j : Fin m) : (Fintype.card (BoundedCoefficientExponent K₀ (j.val + 1)) : ℝ) ≤ G :=
    boundedCoefficientExponent_card_le_geometricSiteBudget m q (Nat.succ_le_of_lt j.isLt) hP hK
  obtain ⟨hdb, hTb⟩ := hbound hG hcard (cubeSites_card_le_geometricSiteBudget m q hP)
    (fun _ => (exponentialSiteHeight_le m hP).trans
      (Real.exp_le_exp.mpr (degree_mul_le_geometricSiteBudget m q hP)))
  have hcost : G + ((m : ℝ) + 2) * (G + 2) ^ 36 ≤ (P + A) ^ A := hbudget P hP
  have hpow : 0 ≤ (G + 2) ^ 36 := pow_nonneg (by linarith) _
  refine ⟨d, hd, hdb.trans (Real.exp_le_exp.mpr ?_), ?_⟩
  · simp only [Fintype.card_fin]
    nlinarith
  · intro K _ root difference e hroot hdifference
    let site := fun s k => affineSite root difference s (some k)
    have hs : (fun s k => site s (e k)) = site₀ := by
      funext s k
      simp only [site, site₀, affineSite, hroot, hdifference]
    refine ⟨fun j => extendIntegerSiteSection (boundedExponentMap e (j.val + 1)) (T₀ j), ?_, ?_⟩
    · intro j s
      apply (extendIntegerSiteSection_column_sum_bound _ (T₀ j) (hTb j) s).trans
      simp only [Fintype.card_fin]
      calc
        _ ≤ G * Real.exp (((m : ℝ) + 2) * (G + 2) ^ 36) :=
          mul_le_mul_of_nonneg_right (hcard j) (Real.exp_pos _).le
        _ ≤ Real.exp G * Real.exp (((m : ℝ) + 2) * (G + 2) ^ 36) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp G]) (Real.exp_pos _).le
        _ = Real.exp (G + ((m : ℝ) + 2) * (G + 2) ^ 36) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.mpr hcost
    · intro j W _ _ x
      have hc : (boundedSiteMatrix (j.val + 1) site).submatrix id (boundedExponentMap e (j.val + 1)) = E₀ j := by
        rw [boundedSiteMatrix_mapDomain, hs]
      obtain ⟨R, hR⟩ := boundedSiteMatrix_fixed_kernel_factor root₀ (Matrix.of difference₀)
        a ha hperiod (j.val + 1) root (Matrix.of difference)
      exact integerSiteResidual_extend_columns (E₀ j) (boundedSiteMatrix (j.val + 1) site)
        (boundedExponentMap e (j.val + 1)) hc R hR (T₀ j) d (hT₀ j) x

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel
open VectorPolynomial
open scoped BigOperators Classical

theorem exists_fixed_kernel_bounded_section_multiple (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {K₀ : Type*} [Fintype K₀]
    (root₀ : K₀ → ℤ) (difference₀ : Fin q → K₀ → ℤ)
    (a : ℤ) (_ha : a ≠ 0)
    (_hperiod : integerScalarLattice (Fin q) a ≤ (Matrix.of difference₀).mulVecLin.range)
    {P : ℝ} (_hP : 0 ≤ P) (_hK : (Fintype.card K₀ : ℝ) ≤ P)
    (_hsite : ∀ (s : Finset (Fin q)) k,
      |((affineSite root₀ difference₀ s (some k) : ℤ) : ℝ)| ≤ Real.exp P),
    ∀ (period : ℕ), 0 < period → (period : ℝ) ≤ Real.exp P →
    ∃ d : ℕ, period ∣ d ∧ 0 < d ∧ (d : ℝ) ≤ Real.exp ((P + A) ^ A) ∧
    ∀ {K : Type*} [Fintype K] (root : K → ℤ) (difference : Fin q → K → ℤ)
    (e : K₀ → K) (_hroot : ∀ k, root (e k) = root₀ k)
    (_hdifference : ∀ i k, difference i (e k) = difference₀ i k),
    ∃ T : ∀ j : Fin m, Matrix (BoundedCoefficientExponent K (j.val + 1)) (Finset (Fin q)) ℤ,
      (∀ j s, (∑ i, |(T j i s : ℝ)|) ≤ Real.exp ((P + A) ^ A)) ∧
      ∀ (j : Fin m) {W : Type*} [AddCommGroup W] [Module ℝ W]
        (x : BoundedCoefficientExponent K (j.val + 1) → W),
        let E := boundedSiteMatrix (j.val + 1) (fun s k => affineSite root difference s (some k))
        matrixModuleAction (fun s i => (E s i : ℝ))
          (matrixModuleAction (fun i s => (T j i s : ℝ))
            (matrixModuleAction (fun s i => (E s i : ℝ)) x)) =
          (d : ℝ) • matrixModuleAction (fun s i => (E s i : ℝ)) x := by
  obtain ⟨A₀, _, hsection⟩ := exists_fixed_kernel_bounded_section m q
  obtain ⟨A, hA, hpoly⟩ := exists_natPolynomial_eval_budget
    (Polynomial.X + (Polynomial.X + Polynomial.C A₀) ^ A₀)
  have hbudget (P : ℝ) (hP : 0 ≤ P) : P + (P + A₀) ^ A₀ ≤ (P + A) ^ A := by
    simpa [Polynomial.eval₂_pow] using hpoly P hP
  refine ⟨A, hA, ?_⟩
  intro K₀ _ root₀ difference₀ a ha hperiod P hP hK hsite period hp hpP
  obtain ⟨d, hd, hdb, hsection⟩ := hsection root₀ difference₀ a ha hperiod hP hK hsite
  have hbound {x : ℝ} (hx : x ≤ Real.exp ((P + A₀) ^ A₀)) :
      period * x ≤ Real.exp ((P + A) ^ A) := by
    calc
      _ ≤ (period : ℝ) * Real.exp ((P + A₀) ^ A₀) :=
        mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)
      _ ≤ Real.exp P * Real.exp ((P + A₀) ^ A₀) :=
        mul_le_mul_of_nonneg_right hpP (Real.exp_nonneg _)
      _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (hbudget P hP)
  refine ⟨period * d, dvd_mul_right period d, Nat.mul_pos hp hd, ?_, ?_⟩
  · simpa only [Nat.cast_mul] using hbound hdb
  · intro K _ root difference e hroot hdifference
    obtain ⟨T, hTb, hT⟩ := hsection root difference e hroot hdifference
    refine ⟨fun j i s => (period : ℤ) * T j i s, ?_, ?_⟩
    · intro j s
      simp only [Int.cast_mul, Int.cast_natCast, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg period : (0 : ℝ) ≤ period), ← Finset.mul_sum]
      exact hbound (hTb j s)
    · intro j W _ _ x
      dsimp only
      rw [matrixModuleAction_int_smul, map_smul, hT j x, smul_smul, Nat.cast_mul]

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory VectorPolynomial
open scoped BigOperators Classical

theorem exists_fixed_kernel_covered_density (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {K₀ : Type*} [Fintype K₀]
    (root₀ : K₀ → ℤ) (difference₀ : Fin q → K₀ → ℤ)
    (a : ℤ) (_ha : a ≠ 0)
    (_hperiod : integerScalarLattice (Fin q) a ≤ (Matrix.of difference₀).mulVecLin.range)
    {P : ℝ} (_hP : 0 ≤ P) (_hK : (Fintype.card K₀ : ℝ) ≤ P)
    (_hsite : ∀ (s : Finset (Fin q)) k, |((affineSite root₀ difference₀ s (some k) : ℤ) : ℝ)| ≤ Real.exp P),
    ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ Real.exp ((P + A) ^ A) ∧
      ∀ {K : Type*} [Fintype K] (root : K → ℤ) (difference : Fin q → K → ℤ)
      (e : K₀ → K) (_hroot : ∀ k, root (e k) = root₀ k)
      (_hdifference : ∀ i k, difference i (e k) = difference₀ i k)
      {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
      [CompactSpace (CoefficientTorus (K := K) U)]
      [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
      [MeasurableSpace (SiteTorus (Finset (Fin q)) U)] [BorelSpace (SiteTorus (Finset (Fin q)) U)]
      (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
      (D : CoefficientTorus (K := K) U → ℝ), Continuous D →
      ∀ {B : ℝ}, (∀ x, D x ∈ Set.Icc (0 : ℝ) B) → (∫ x, D x ∂μ) = 1 →
      let E := coefficientSiteTorusMap U (fun s k => affineSite root difference s (some k))
      let π := Set.rangeFactorization E
      let C := quotientIntegerCover (coefficientIntegerLattice U) d
      ∃ g : Set.range E → ℝ, Continuous g ∧ (∀ y, g y ∈ Set.Icc (0 : ℝ) B) ∧
        Integrable g (μ.map π) ∧ (∫ y, g y ∂μ.map π) = 1 ∧
        (realDensityMeasure μ (fun x => D (C x))).map π = realDensityMeasure (μ.map π) g ∧
        ∀ {I F : Type*} [Fintype F]
          (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ) (c : F → ℂ) {η : ℝ},
          (∀ x, ‖coefficientTorusFourierSum U frequency c x - (D x : ℂ)‖ ≤ η) →
          ∀ (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ)),
          (∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j)) →
          ∀ (hm : ∀ j e, coefficients (p j) e ∈ U j) (b : Option K → I → ℝ),
            ‖affineCubeFourierProjection U root difference frequency p c b -
              (g (π (affineCoefficientCoverSample U p hm d b)) : ℂ)‖ ≤ η := by
  obtain ⟨A, hA, hresidual⟩ := exists_fixed_kernel_site_residual m q
  refine ⟨A, hA, ?_⟩
  intro K₀ _ root₀ difference₀ a ha hperiod P hP hK hsite
  obtain ⟨d, hd, hdb, hextend⟩ := hresidual root₀ difference₀ a ha hperiod hP hK hsite
  refine ⟨d, hd, hdb, ?_⟩
  intro K _ root difference e hroot hdifference
  obtain ⟨T, hT⟩ := hextend root difference e hroot hdifference
  let site := fun s k => affineSite root difference s (some k)
  intro J _ U _ _ _ _ _ μ _ _ D hD B hcap hmass E π C
  let R := coefficientSiteResidual U site (fun _ => d) T
  let hR := coefficientSiteResidual_preserves_lattice U site (fun _ => d) T
  obtain ⟨g, hgc, hgb, hgi, hgmass, hg, hlaw⟩ :=
    exists_covered_coefficient_density U site d hd T (fun j x => hT j x) μ D hD hcap hmass
  refine ⟨g, hgc, hgb, hgi, hgmass, hlaw, ?_⟩
  intro I F _ frequency c η happrox p hp hm b
  have hfactor (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ) :
      (coefficientArrayFunctional U frequency).comp R = 0 ↔
        affineCubeModeFactors U root difference frequency := by
    change (coefficientArrayFunctional U frequency).comp
      (coefficientSiteResidual U site (fun _ => d) T) = 0 ↔ _
    rw [coefficientSiteResidual_zero_iff U site (fun _ => d) T (fun _ => hd) (fun j x => hT j x),
      affineCubeModeFactors_iff_bounded]
  have hb (x) : ‖D x‖ ≤ B := by rw [Real.norm_of_nonneg (hcap x).1]; exact (hcap x).2
  have he := coefficientTorusFourierProjection_approx_residualAverage U R hR root difference hfactor
    frequency c μ D happrox (affineSampleCoefficientTorus U p hm b)
    (coefficientResidual_section_integrable U R hR μ D hD hb _)
  have hvalue := hg (affineCoefficientCoverSample U p hm d b)
  rw [affineCoefficientCoverSample_projection U p hm d hd b] at hvalue
  rw [hvalue]
  simpa only [coefficientTorusCharacter_sample U _ p hp hm b, affineCubeFourierProjection] using he

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory VectorPolynomial
open scoped Classical

theorem exists_fixed_kernel_euclidean_density (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {K₀ : Type*} [Fintype K₀]
    (root₀ : K₀ → ℤ) (difference₀ : Fin q → K₀ → ℤ)
    (a : ℤ) (_ha : a ≠ 0)
    (_hperiod : integerScalarLattice (Fin q) a ≤ (Matrix.of difference₀).mulVecLin.range)
    {P : ℝ} (_hP : 0 ≤ P) (_hK : (Fintype.card K₀ : ℝ) ≤ P)
    (_hsite : ∀ (s : Finset (Fin q)) k, |((affineSite root₀ difference₀ s (some k) : ℤ) : ℝ)| ≤ Real.exp P),
    ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ Real.exp ((P + A) ^ A) ∧
      ∀ {K : Type*} [Fintype K] (root : K → ℤ) (difference : Fin q → K → ℤ)
      (e : K₀ → K) (_hroot : ∀ k, root (e k) = root₀ k)
      (_hdifference : ∀ i k, difference i (e k) = difference₀ i k)
      {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
      [CompactSpace (CoefficientTorus (K := K) U)]
      [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
      [MeasurableSpace (SiteTorus (Finset (Fin q)) U)] [BorelSpace (SiteTorus (Finset (Fin q)) U)]
      (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
      (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
        (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
      [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
      (D : CoefficientTorus (K := K) U → ℝ), Continuous D →
      ∀ {B : ℝ}, (∀ x, D x ∈ Set.Icc (0 : ℝ) B) → (∫ x, D x ∂μ) = 1 →
      let F := euclideanCoefficientJetMap U root (Matrix.of difference)
        (fun j => (Subtype.val : BoundedBooleanJet (Fin q) (j.val + 1) → Finset (Fin q)))
      let C := quotientIntegerCover (coefficientIntegerLattice U) d
      let ξ := Measure.pi (fun j => Measure.pi (fun _ : BoundedBooleanJet (Fin q) (j.val + 1) => ν j))
      ∃ f : EuclideanJetLayers U (fun j => BoundedBooleanJet (Fin q) (j.val + 1)) → ℝ,
        Continuous f ∧ (∀ z, f z ∈ Set.Icc (0 : ℝ) B) ∧ Integrable f ξ ∧
        (∫ z, f z ∂ξ) = 1 ∧
        (realDensityMeasure μ (fun x => D (C x))).map F = realDensityMeasure ξ f ∧
        ∀ {I G : Type*} [Fintype G]
          (frequency : G → ∀ j, (K →₀ ℕ) → J j → ℤ) (c : G → ℂ) {η : ℝ},
          (∀ x, ‖coefficientTorusFourierSum U frequency c x - (D x : ℂ)‖ ≤ η) →
          ∀ (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ)),
          (∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j)) →
          ∀ (hm : ∀ j e, coefficients (p j) e ∈ U j) (b : Option K → I → ℝ),
            ‖affineCubeFourierProjection U root difference frequency p c b -
              (f (F (affineCoefficientCoverSample U p hm d b)) : ℂ)‖ ≤ η := by
  obtain ⟨A, hA, hcover⟩ := exists_fixed_kernel_covered_density m q
  refine ⟨A, hA, ?_⟩
  intro K₀ _ root₀ difference₀ a ha hperiod P hP hK hsite
  obtain ⟨d, hd, hdb, hcover⟩ := hcover root₀ difference₀ a ha hperiod hP hK hsite
  refine ⟨d, hd, hdb, ?_⟩
  intro K _ root difference e hroot hdifference J _ U _ _ _ _ _ μ _ _ ν _ _ D hD B hcap hmass F C ξ
  have hfull := hperiod.trans (integerPeriod_range_le_of_columns
    (Matrix.of difference₀) (Matrix.of difference) e hdifference)
  obtain ⟨g, hgc, hgb, _, hgmass, hglaw, hgapprox⟩ :=
    hcover root difference e hroot hdifference U μ D hD hcap hmass
  obtain ⟨hfc, hfb, hfi, hfmass, hvalue, hflaw⟩ := siteImage_density_euclideanJet U root
    (Matrix.of difference) a ha hfull μ ν (realDensityMeasure μ (fun x => D (C x)))
    g hgc hgb hgmass hglaw
  refine ⟨_, hfc, hfb, hfi, hfmass, hflaw, ?_⟩
  intro I G _ frequency c η happrox p hp hm b
  have he := hvalue (Set.rangeFactorization
    (coefficientSiteTorusMap U (integerAffineCube root (Matrix.of difference)))
    (affineCoefficientCoverSample U p hm d b))
  change (g ((euclideanSiteImageHomeomorph U root (Matrix.of difference) a ha hfull).symm
    (F (affineCoefficientCoverSample U p hm d b)))) = _ at he
  rw [he]
  exact hgapprox frequency c happrox p hp hm b

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.CommonSectionEuclideanDensity
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory VectorPolynomial
open scoped BigOperators Classical

theorem exists_fixed_kernel_density_site_fourier (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {K₀ : Type*} [Fintype K₀]
    (root₀ : K₀ → ℤ) (difference₀ : Fin q → K₀ → ℤ)
    (a : ℤ) (_ha : a ≠ 0)
    (_hperiod : integerScalarLattice (Fin q) a ≤ (Matrix.of difference₀).mulVecLin.range)
    {P : ℝ} (_hP : 0 ≤ P) (_hK : (Fintype.card K₀ : ℝ) ≤ P)
    (_hsite : ∀ (s : Finset (Fin q)) k, |((affineSite root₀ difference₀ s (some k) : ℤ) : ℝ)| ≤ Real.exp P),
    ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ Real.exp ((P + A) ^ A) ∧
      ∀ {K : Type*} [Fintype K] (root : K → ℤ) (difference : Fin q → K → ℤ)
      (e : K₀ → K) (_hroot : ∀ k, root (e k) = root₀ k)
      (_hdifference : ∀ i k, difference i (e k) = difference₀ i k)
      {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
      [CompactSpace (CoefficientTorus (K := K) U)]
      [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
      [MeasurableSpace (SiteTorus (Finset (Fin q)) U)] [BorelSpace (SiteTorus (Finset (Fin q)) U)]
      (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
      (D : CoefficientTorus (K := K) U → ℝ), Continuous D →
      ∀ {B : ℝ}, (∀ x, D x ∈ Set.Icc (0 : ℝ) B) → (∫ x, D x ∂μ) = 1 →
      let E := coefficientSiteTorusMap U (fun s k => affineSite root difference s (some k))
      let π := Set.rangeFactorization E
      let C := quotientIntegerCover (coefficientIntegerLattice U) d
      ∃ g : Set.range E → ℝ, Continuous g ∧ (∀ y, g y ∈ Set.Icc (0 : ℝ) B) ∧
        Integrable g (μ.map π) ∧ (∫ y, g y ∂μ.map π) = 1 ∧
        (realDensityMeasure μ (fun x => D (C x))).map π = realDensityMeasure (μ.map π) g ∧
        ∀ {F : Type*} [Fintype F]
          (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ) {L : ℝ}, 0 ≤ L →
          (∀ a j e, e.degree ≤ j.val + 1 → ∀ t, |(frequency a j e t : ℝ)| ≤ L) →
          ∃ b : F → ∀ j, Matrix (Finset (Fin q)) (J j) ℤ,
            (∀ a j s t, |(b a j s t : ℝ)| ≤ Real.exp ((P + A) ^ A) * L) ∧
            ∀ {I : Type*} (c : F → ℂ) {η : ℝ},
              (∀ x, ‖coefficientTorusFourierSum U frequency c x - (D x : ℂ)‖ ≤ η) →
              ∀ (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ)),
              (∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j)) →
              ∀ (hm : ∀ j e, coefficients (p j) e ∈ U j) (z : Option K → I → ℝ),
                ‖retainedSiteFourierSum U root difference frequency b c
                    (affineCoveredSiteSample U root difference d p hm z) -
                  (g (π (affineCoefficientCoverSample U p hm d z)) : ℂ)‖ ≤ η := by
  obtain ⟨A, hA, hresidual⟩ := exists_fixed_kernel_bounded_section m q
  refine ⟨A, hA, ?_⟩
  intro K₀ _ root₀ difference₀ a ha hperiod P hP hK hsite
  obtain ⟨d, hd, hdb, hextend⟩ := hresidual root₀ difference₀ a ha hperiod hP hK hsite
  refine ⟨d, hd, hdb, ?_⟩
  intro K _ root difference e hroot hdifference
  obtain ⟨T, hTb, hT⟩ := hextend root difference e hroot hdifference
  let site := fun s k => affineSite root difference s (some k)
  intro J _ U _ _ _ _ _ μ _ _ D hD B hcap hmass E π C
  let R := coefficientSiteResidual U site (fun _ => d) T
  let hR := coefficientSiteResidual_preserves_lattice U site (fun _ => d) T
  obtain ⟨g, hgc, hgb, hgi, hgmass, hg, hlaw⟩ :=
    exists_covered_coefficient_density U site d hd T (fun j x => hT j x) μ D hD hcap hmass
  refine ⟨g, hgc, hgb, hgi, hgmass, hlaw, ?_⟩
  intro F _ frequency L hL hfrequency
  refine ⟨fun a => sectionSiteFrequency T (frequency a), ?_, ?_⟩
  · intro a j s t
    exact sectionSiteFrequency_bound T (frequency a) hL hTb (hfrequency a) j s t
  intro I c η happrox p hp hm b
  rw [← section_retained_fourier_sum U root difference d hd T (fun j x => hT j x)
    frequency c p hp hm b]
  have hfactor (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ) :
      (coefficientArrayFunctional U frequency).comp R = 0 ↔
        affineCubeModeFactors U root difference frequency := by
    change (coefficientArrayFunctional U frequency).comp
      (coefficientSiteResidual U site (fun _ => d) T) = 0 ↔ _
    rw [coefficientSiteResidual_zero_iff U site (fun _ => d) T (fun _ => hd) (fun j x => hT j x),
      affineCubeModeFactors_iff_bounded]
  have hb (x) : ‖D x‖ ≤ B := by rw [Real.norm_of_nonneg (hcap x).1]; exact (hcap x).2
  have he := coefficientTorusFourierProjection_approx_residualAverage U R hR root difference hfactor
    frequency c μ D happrox (affineSampleCoefficientTorus U p hm b)
    (coefficientResidual_section_integrable U R hR μ D hD hb _)
  have hvalue := hg (affineCoefficientCoverSample U p hm d b)
  rw [affineCoefficientCoverSample_projection U p hm d hd b] at hvalue
  rw [hvalue]
  simpa only [coefficientTorusCharacter_sample U _ p hp hm b, affineCubeFourierProjection] using he

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory VectorPolynomial
open scoped Classical

theorem exists_fixed_kernel_euclidean_density_fourier (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {K₀ : Type*} [Fintype K₀]
    (root₀ : K₀ → ℤ) (difference₀ : Fin q → K₀ → ℤ)
    (a : ℤ) (_ha : a ≠ 0)
    (_hperiod : integerScalarLattice (Fin q) a ≤ (Matrix.of difference₀).mulVecLin.range)
    {P : ℝ} (_hP : 0 ≤ P) (_hK : (Fintype.card K₀ : ℝ) ≤ P)
    (_hsite : ∀ (s : Finset (Fin q)) k, |((affineSite root₀ difference₀ s (some k) : ℤ) : ℝ)| ≤ Real.exp P),
    ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ Real.exp ((P + A) ^ A) ∧
      ∀ {K : Type*} [Fintype K] (root : K → ℤ) (difference : Fin q → K → ℤ)
      (e : K₀ → K) (_hroot : ∀ k, root (e k) = root₀ k)
      (_hdifference : ∀ i k, difference i (e k) = difference₀ i k)
      {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
      [CompactSpace (CoefficientTorus (K := K) U)]
      [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
      [MeasurableSpace (SiteTorus (Finset (Fin q)) U)] [BorelSpace (SiteTorus (Finset (Fin q)) U)]
      (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
      (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
        (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
      [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
      (D : CoefficientTorus (K := K) U → ℝ), Continuous D →
      ∀ {B : ℝ}, (∀ x, D x ∈ Set.Icc (0 : ℝ) B) → (∫ x, D x ∂μ) = 1 →
      let F := euclideanCoefficientJetMap U root (Matrix.of difference)
        (fun j => (Subtype.val : BoundedBooleanJet (Fin q) (j.val + 1) → Finset (Fin q)))
      let C := quotientIntegerCover (coefficientIntegerLattice U) d
      let ξ := Measure.pi (fun j => Measure.pi (fun _ : BoundedBooleanJet (Fin q) (j.val + 1) => ν j))
      ∃ f : EuclideanJetLayers U (fun j => BoundedBooleanJet (Fin q) (j.val + 1)) → ℝ,
        Continuous f ∧ (∀ z, f z ∈ Set.Icc (0 : ℝ) B) ∧ Integrable f ξ ∧
        (∫ z, f z ∂ξ) = 1 ∧
        (realDensityMeasure μ (fun x => D (C x))).map F = realDensityMeasure ξ f ∧
        ∀ {G : Type*} [Fintype G]
          (frequency : G → ∀ j, (K →₀ ℕ) → J j → ℤ) {L : ℝ}, 0 ≤ L →
          (∀ a j e, e.degree ≤ j.val + 1 → ∀ t, |(frequency a j e t : ℝ)| ≤ L) →
          ∃ b : G → ∀ j, Matrix (Finset (Fin q)) (J j) ℤ,
            (∀ a j s t, |(b a j s t : ℝ)| ≤ Real.exp ((P + A) ^ A) * L) ∧
            ∀ {I : Type*} (c : G → ℂ) {η : ℝ},
              (∀ x, ‖coefficientTorusFourierSum U frequency c x - (D x : ℂ)‖ ≤ η) →
              ∀ (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ)),
              (∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j)) →
              ∀ (hm : ∀ j e, coefficients (p j) e ∈ U j) (z : Option K → I → ℝ),
                ‖retainedSiteFourierSum U root difference frequency b c
                    (affineCoveredSiteSample U root difference d p hm z) -
                  (f (F (affineCoefficientCoverSample U p hm d z)) : ℂ)‖ ≤ η := by
  obtain ⟨A, hA, hcover⟩ := exists_fixed_kernel_density_site_fourier m q
  refine ⟨A, hA, ?_⟩
  intro K₀ _ root₀ difference₀ a ha hperiod P hP hK hsite
  obtain ⟨d, hd, hdb, hcover⟩ := hcover root₀ difference₀ a ha hperiod hP hK hsite
  refine ⟨d, hd, hdb, ?_⟩
  intro K _ root difference e hroot hdifference J _ U _ _ _ _ _ μ _ _ ν _ _ D hD B hcap hmass F C ξ
  have hfull := hperiod.trans (integerPeriod_range_le_of_columns
    (Matrix.of difference₀) (Matrix.of difference) e hdifference)
  obtain ⟨g, hgc, hgb, _, hgmass, hglaw, hgapprox⟩ :=
    hcover root difference e hroot hdifference U μ D hD hcap hmass
  obtain ⟨hfc, hfb, hfi, hfmass, hvalue, hflaw⟩ := siteImage_density_euclideanJet U root
    (Matrix.of difference) a ha hfull μ ν (realDensityMeasure μ (fun x => D (C x)))
    g hgc hgb hgmass hglaw
  refine ⟨_, hfc, hfb, hfi, hfmass, hflaw, ?_⟩
  intro G _ frequency L hL hfrequency
  obtain ⟨rows, hrows, happrox⟩ := hgapprox frequency hL hfrequency
  refine ⟨rows, hrows, ?_⟩
  intro I c η hDapprox p hp hm b
  have he := hvalue (Set.rangeFactorization
    (coefficientSiteTorusMap U (integerAffineCube root (Matrix.of difference)))
    (affineCoefficientCoverSample U p hm d b))
  change (g ((euclideanSiteImageHomeomorph U root (Matrix.of difference) a ha hfull).symm
    (F (affineCoefficientCoverSample U p hm d b)))) = _ at he
  rw [he]
  exact happrox c hDapprox p hp hm b

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.AffinePolynomialLiftData
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

variable {K V : Type*} [Fintype K] {m : ℕ} {J : Fin m → Type*}

def AffinePolynomialLiftProperties (p : ∀ j, VectorPolynomial V ℝ (J j → ℝ))
    (center : ∀ j, J j → ℝ) (frame : Option K → V → ℝ) (T : K → ℝ)
    (Y : ∀ j, J j → MvPolynomial K ℝ) (β : ∀ j, J j → MvPolynomial K ℤ) : Prop :=
  (∀ j i, (Y j i).totalDegree ≤ j.val + 1) ∧
  (∀ j i, (β j i).totalDegree ≤ j.val + 1) ∧
  (∀ j i α, |(Y j i).coeff α| ≤ (1 / 4 : ℝ) / monomialScale T α) ∧
  (∀ j (x : K → ℝ), (∀ v, |x v| ≤ T v) → ∀ i, |MvPolynomial.eval x (Y j i)| < 1 / 2) ∧
  (∀ j i (x : K → ℝ),
    eval (fun v => frame none v + ∑ k, frame (some k) v * x k) (p j) i - center j i =
      MvPolynomial.eval x (Y j i) + MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom ℝ) (β j i)))

def HasAffinePolynomialLifts (p : ∀ j, VectorPolynomial V ℝ (J j → ℝ))
    (center : ∀ j, J j → ℝ) (frame : Option K → V → ℝ) (T : K → ℝ) : Prop :=
  ∃ Y β, AffinePolynomialLiftProperties p center frame T Y β

theorem AffinePolynomialLiftProperties.integer_evaluation
    {p : ∀ j, VectorPolynomial V ℝ (J j → ℝ)} {center : ∀ j, J j → ℝ}
    {frame : Option K → V → ℤ} {T : K → ℝ}
    {Y : ∀ j, J j → MvPolynomial K ℝ} {β : ∀ j, J j → MvPolynomial K ℤ}
    (h : AffinePolynomialLiftProperties p center (fun k v => (frame k v : ℝ)) T Y β)
    (j : Fin m) (i : J j) (x : K → ℤ) :
    eval (fun v => (integerAffineMap (fun v k => frame (some k) v) (frame none) x v : ℝ)) (p j) i -
        center j i = MvPolynomial.eval (fun k => (x k : ℝ)) (Y j i) + (MvPolynomial.eval x (β j i) : ℝ) := by
  have he := h.2.2.2.2 j i (fun k => (x k : ℝ))
  have hcast : MvPolynomial.eval (fun k => (x k : ℝ))
      (MvPolynomial.map (Int.castRingHom ℝ) (β j i)) = (MvPolynomial.eval x (β j i) : ℝ) :=
    (MvPolynomial.map_eval (Int.castRingHom ℝ) x (β j i)).symm
  rw [hcast] at he
  simpa only [integerAffineMap, Int.cast_add, Int.cast_sum, Int.cast_mul] using he

theorem HasAffinePolynomialLifts.sitewise
    {p : ∀ j, VectorPolynomial V ℝ (J j → ℝ)} {center : ∀ j, J j → ℝ}
    {frame : Option K → V → ℤ} {T : K → ℝ}
    (h : HasAffinePolynomialLifts p center (fun k v => (frame k v : ℝ)) T)
    (y : ∀ j, (V → ℤ) → J j → ℝ) (z : ∀ j, (V → ℤ) → J j → ℤ)
    (E : Set (V → ℤ))
    (hframe : ∀ x : K → ℤ, (∀ k, |(x k : ℝ)| ≤ T k) →
      integerAffineMap (fun v k => frame (some k) v) (frame none) x ∈ E)
    (hy : ∀ j u, u ∈ E → ∀ i, |y j u i| < 1 / 2)
    (hsite : ∀ j u, u ∈ E → ∀ i,
      eval (fun v => (u v : ℝ)) (p j) i - center j i = y j u i + (z j u i : ℝ)) :
    ∃ Y β, AffinePolynomialLiftProperties p center (fun k v => (frame k v : ℝ)) T Y β ∧
      ∀ x : K → ℤ, (∀ k, |(x k : ℝ)| ≤ T k) → ∀ j,
        (fun i => MvPolynomial.eval (fun k => (x k : ℝ)) (Y j i)) =
          y j (integerAffineMap (fun v k => frame (some k) v) (frame none) x) ∧
        (fun i => MvPolynomial.eval x (β j i)) =
          z j (integerAffineMap (fun v k => frame (some k) v) (frame none) x) := by
  obtain ⟨Y, β, hYβ⟩ := h
  refine ⟨Y, β, hYβ, ?_⟩
  intro x hx j
  let u := integerAffineMap (fun v k => frame (some k) v) (frame none) x
  have hu : u ∈ E := hframe x hx
  have he (i : J j) := hYβ.integer_evaluation j i x
  have heq := small_coordinate_lift_unique
    (fun i => eval (fun v => (u v : ℝ)) (p j) i - center j i)
    (fun i => MvPolynomial.eval (fun k => (x k : ℝ)) (Y j i)) (y j u)
    (hYβ.2.2.2.1 j _ hx) (hy j u hu)
    (fun i => ⟨MvPolynomial.eval x (β j i), by linarith [he i]⟩)
    (fun i => ⟨z j u i, by linarith [hsite j u hu i]⟩)
  refine ⟨heq, ?_⟩
  funext i
  apply Int.cast_injective (α := ℝ)
  have hi := congrFun heq i
  linarith [he i, hsite j u hu i]

theorem HasAffinePolynomialLifts.sitewise_residue
    {p : ∀ j, VectorPolynomial V ℝ (J j → ℝ)} {center : ∀ j, J j → ℝ}
    {frame : Option K → V → ℤ} {T : K → ℝ}
    (h : HasAffinePolynomialLifts p center (fun k v => (frame k v : ℝ)) T)
    (y : ∀ j, (V → ℤ) → J j → ℝ) (z : ∀ j, (V → ℤ) → J j → ℤ)
    (E : Set (V → ℤ))
    (hframe : ∀ x : K → ℤ, (∀ k, |(x k : ℝ)| ≤ T k) →
      integerAffineMap (fun v k => frame (some k) v) (frame none) x ∈ E)
    (hy : ∀ j u, u ∈ E → ∀ i, |y j u i| < 1 / 2)
    (hsite : ∀ j u, u ∈ E → ∀ i,
      eval (fun v => (u v : ℝ)) (p j) i - center j i = y j u i + (z j u i : ℝ))
    (q : ℕ) (x x' : K → ℤ) (hx : ∀ k, |(x k : ℝ)| ≤ T k) (hx' : ∀ k, |(x' k : ℝ)| ≤ T k)
    (hmod : integerResidueMap K q x = integerResidueMap K q x') (j : Fin m) (i : J j) :
    (z j (integerAffineMap (fun v k => frame (some k) v) (frame none) x) i : ZMod q) =
      (z j (integerAffineMap (fun v k => frame (some k) v) (frame none) x') i : ZMod q) := by
  obtain ⟨Y, β, _, hvalues⟩ := h.sitewise y z E hframe hy hsite
  rw [← congrFun (hvalues x hx j).2 i, ← congrFun (hvalues x' hx' j).2 i]
  exact integerPolynomial_eval_congr (β j i) q hmod

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.AllocatedPolynomialQuarter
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
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ) (hσ1 : ∀ j, σ j ≤ 1)
variable (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
variable (hsmall : ∀ j, C j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)

include hσ1 C hC hchart hsmall

theorem allocatedCoefficientDensity_polynomial_decomposition
    (c : CoefficientArray (K := LayerSamplerVariables G I n B) U)
    (hc : allocatedCoefficientDensity B U b hb o hR hσ S
      (QuotientAddGroup.mk' (coefficientIntegerLattice U) c) ≠ 0) :
    ∃ Y : ∀ j, J j → MvPolynomial (LayerSamplerVariables G I n B) ℝ,
    ∃ β : ∀ j, J j → MvPolynomial (LayerSamplerVariables G I n B) ℤ,
      (∀ j i, coefficientRowPolynomial U c j i = Y j i + MvPolynomial.map (Int.castRingHom ℝ) (β j i)) ∧
      (∀ j i, (Y j i).totalDegree ≤ j.val + 1) ∧
      (∀ j i, (β j i).totalDegree ≤ j.val + 1) ∧
      (∀ j i α, |(Y j i).coeff α| ≤ (1 / 4 : ℝ) / monomialScale (layerSamplerBox B U b S) α) ∧
      (∀ j (x : LayerSamplerVariables G I n B → ℝ),
        (∀ v, |x v| ≤ layerSamplerBox B U b S v) → ∀ i, |MvPolynomial.eval x (Y j i)| < 1 / 2) := by
  obtain ⟨a, ha, _⟩ := allocatedCoefficientDensity_recover B U b hb o hR hσ S hσ1 C hC hchart hsmall hc
  obtain ⟨β, hβ⟩ := canonicalCoefficientSample_polynomial_remainder U b hb o a c ha.1.1
  refine ⟨fun j i => mixedLiftPolynomial (euclideanSubspace (U j)) (b j) (o j) Subtype.val (a j) i,
    β, fun j i => (hβ j i).1, ?_, fun j i => (hβ j i).2, ?_, ?_⟩
  · intro j i
    exact mixedLiftPolynomial_degree _ (b j) (o j) Subtype.val (a j) (fun d => d.property) i
  · intro j i α
    exact allocatedLayerLiftPolynomial_coefficient_bound B U b hR hσ S hσ1 o C hC hchart hsmall
      j (a j) (ha.1.2 j).2 α i
  · intro j x hx i
    rw [mixedLiftPolynomial_eval]
    exact ha.2 j x hx i

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ) (hσ1 : ∀ j, σ j ≤ 1)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
variable (hsmall : ∀ j, C j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)

include hσ1 C hC hchart hsmall in
theorem allocatedLayerSupported_polynomial_quarter (j : Fin m) (a)
    (ha : mixedArraySupported (allocatedLayerCenters B U b S j) (allocatedLayerWidths B U b S j)
      (allocatedLayerIntegerPMFs B U b hR hσ S j) a)
    (x : LayerSamplerVariables G I n B → ℝ) (hx : ∀ v, |x v| ≤ layerSamplerBox B U b S v)
    (i : J j) :
    |mixedPolynomialPoint (euclideanSubspace (U j)) (b j) (o j) Subtype.val a.1 a.2 x i| < 1/4 := by
  have hT : ∀ v, 0 < layerSamplerBox B U b S v :=
    fun v => lt_of_lt_of_le zero_lt_one (layerSamplerBox_one_le B U b S v)
  have hs := (allocatedArraySupported_iff_rows Subtype.val (layerSamplerBox B U b S)
    (layerContinuousPrincipalSlots B j) (constantCoefficientSlot _ _) (R j) (σ j)
    (allocatedLayerIntegerPMFs B U b hR hσ S j) a).mp ha
  have hu (k : I j) :
      |MvPolynomial.eval x (monomialArrayPolynomial Subtype.val (a.1 k))| ≤ 3 * R j / 4 :=
    continuousPolynomialDensity_box Subtype.val _ hT _ _
      (layerContinuousPrincipalSlots_not_constant B j k) (hR j) (hσ j) (hσ1 j) (hs.1 k) x hx
  have hz (k : Fin (n j)) :
      |MvPolynomial.eval x (monomialArrayPolynomial Subtype.val
        (fun d => (a.2 k d : ℝ) / basisAxisScale (b j) k))| ≤ 3 * R j / 4 :=
    allocatedIntegerPolynomial_box (layerIntegerPrincipalSlots B j k) (constantCoefficientSlot _ _)
      (j.val + 1) (basisAxisScale (b j) k) S.value (layerTailDegree m) (Nat.zero_lt_succ _)
      (basisAxisScale_pos (b j) k) S.positive (layerSamplerBox B U b S) hT
      (layerSamplerBox_le B U b S) Subtype.val
      (fun d => d.property.trans (layerDegree_le_tailDegree j))
      (R j) (σ j) (hR j) (hσ j) (S.gap j k) (S.width j)
      (layerIntegerPrincipalSlots_not_constant B j k) rfl (hσ1 j)
      (layerSamplerSides_integer_principal B U b R S.value j k) (a.2 k) (hs.2 k) x hx
  have hn := mixedRealPoint_norm_le (euclideanSubspace (U j)) (b j) (o j) (hC j)
    (div_nonneg (mul_nonneg (by norm_num) (hR j).le) (by norm_num)) (hchart j) _ _ hu hz
  change ‖mixedPolynomialPoint (euclideanSubspace (U j)) (b j) (o j) Subtype.val a.1 a.2 x‖ ≤
    C j * (((Fintype.card (I j) : ℝ) + 1) * (3 * R j / 4)) at hn
  have hm : C j * (((Fintype.card (I j) : ℝ) + 1) * (3 * R j / 4)) ≤ 3/16 := by
    nlinarith only [hsmall j]
  have hi : |mixedPolynomialPoint (euclideanSubspace (U j)) (b j) (o j) Subtype.val a.1 a.2 x i| ≤
      ‖mixedPolynomialPoint (euclideanSubspace (U j)) (b j) (o j) Subtype.val a.1 a.2 x‖ := by
    simpa only [Real.norm_eq_abs] using
      PiLp.norm_apply_le (mixedPolynomialPoint (euclideanSubspace (U j)) (b j) (o j) Subtype.val a.1 a.2 x) i
  exact (hi.trans (hn.trans hm)).trans_lt (by norm_num)

variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))

include hσ1 C hC hchart hsmall in
theorem allocatedCoefficientDensity_quarter_decomposition
    (c : CoefficientArray (K := LayerSamplerVariables G I n B) U)
    (hc : allocatedCoefficientDensity B U b hb o hR hσ S
      (QuotientAddGroup.mk' (coefficientIntegerLattice U) c) ≠ 0) :
    ∃ Y : ∀ j, J j → MvPolynomial (LayerSamplerVariables G I n B) ℝ,
    ∃ β : ∀ j, J j → MvPolynomial (LayerSamplerVariables G I n B) ℤ,
      (∀ j i, coefficientRowPolynomial U c j i = Y j i + MvPolynomial.map (Int.castRingHom ℝ) (β j i)) ∧
      (∀ j i, (Y j i).totalDegree ≤ j.val + 1) ∧
      (∀ j i, (β j i).totalDegree ≤ j.val + 1) ∧
      (∀ j i α, |(Y j i).coeff α| ≤ (1 / 4 : ℝ) / monomialScale (layerSamplerBox B U b S) α) ∧
      (∀ j (x : LayerSamplerVariables G I n B → ℝ),
        (∀ v, |x v| ≤ layerSamplerBox B U b S v) → ∀ i, |MvPolynomial.eval x (Y j i)| < 1 / 4) := by
  obtain ⟨a, ha, _⟩ := allocatedCoefficientDensity_recover B U b hb o hR hσ S hσ1 C hC hchart hsmall hc
  obtain ⟨β, hβ⟩ := canonicalCoefficientSample_polynomial_remainder U b hb o a c ha.1.1
  refine ⟨fun j i => mixedLiftPolynomial (euclideanSubspace (U j)) (b j) (o j) Subtype.val (a j) i,
    β, fun j i => (hβ j i).1, ?_, fun j i => (hβ j i).2, ?_, ?_⟩
  · intro j i
    exact mixedLiftPolynomial_degree _ (b j) (o j) Subtype.val (a j) (fun d => d.property) i
  · intro j i α
    exact allocatedLayerLiftPolynomial_coefficient_bound B U b hR hσ S hσ1 o C hC hchart hsmall
      j (a j) (ha.1.2 j).2 α i
  · intro j x hx i
    rw [mixedLiftPolynomial_eval]
    exact allocatedLayerSupported_polynomial_quarter B U b hR hσ S hσ1 o C hC hchart hsmall
      j (a j) (ha.1.2 j).2 x hx i

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeTwoSitePartition
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct

theorem exists_native_two_site_partition (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      {L : ι → Type} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
      {d : ι → ℕ} (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))
      (g : ∀ i, (D i).filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
      (q N : ℕ) [NeZero q] [NeZero N] {p ρ : ℝ},
      1 ≤ s → 0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (∀ i, (D i).GeometryComplexityLE p) →
      (q : ℝ) ≤ Real.exp p → 0 < ρ → 1 / ρ ≤ Real.exp ((p + 2) ^ a) →
      ∃ n m : ℕ, 0 < n ∧ 0 < m ∧
        (Fintype.card ((Fin n × ZMod q) × Fin m) : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ A : ((Fin n × ZMod q) × Fin m) → ZMod N → ℝ,
          (∀ j, PositiveCyclicNiltest.{0} s N ((p + C) ^ C) (A j)) ∧
          (∀ x, ∑ j, A j x = 1) ∧
          (∀ j x, 0 < A j x → (x.val : ZMod q) = j.1.2) ∧
          (∀ j x y, 0 < A j x → 0 < A j y →
            dist (ZMod.toAddCircle x) (ZMod.toAddCircle y) ≤ ρ) ∧
          (∀ h : ZMod N, ((cyclicWrapExceptional h ρ).card : ℝ) / N ≤ 6 * ρ + 3 / N) ∧
          (letI : ∀ i, MetricSpace (D i).Space := fun i => (D i).metricSpace
           (∀ j x y, 0 < A j x → 0 < A j y → ∀ i (t : ℤ), |t| ≤ 1 →
             dist ((D i).integerOrbitPoint (g i) ((x.val : ℤ) + t * N))
               ((D i).integerOrbitPoint (g i) ((y.val : ℤ) + t * N)) ≤ ρ) ∧
           ∀ (h : ZMod N) (b : Fin 2) j k x y,
             x ∉ cyclicWrapExceptional h ρ → y ∉ cyclicWrapExceptional h ρ →
             0 < A j x * A k (x + h) → 0 < A j y * A k (y + h) → ∀ i,
               dist ((D i).integerOrbitPoint (g i) ((x.val : ℤ) + h.val - (b.val : ℤ) * N))
                 ((D i).integerOrbitPoint (g i) ((y.val : ℤ) + h.val - (b.val : ℤ) * N)) ≤ ρ) := by
  obtain ⟨B, _, hpartition⟩ := exists_fixed_shifted_residue_partition s a
  obtain ⟨R, _, hrefine⟩ := exists_interval_refined_partition a
  let X : Polynomial ℕ := Polynomial.X
  let T := X + (X + Polynomial.C B) ^ B
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((T + Polynomial.C R) ^ R)
  refine ⟨C, hC, ?_⟩
  intro ι _ _ L _ _ _ _ _ _ d D g q N _ _ p ρ hs hp hι hD hq hρ hρinv
  obtain ⟨n, hn, hnb, U, hU, hUsum, hres, hobs⟩ :=
    hpartition D g q N hs hp hι hD hq hρ hρinv
  let t := p + (p + B) ^ B
  have hpt : p ≤ t := le_add_of_nonneg_right (pow_nonneg (by positivity) _)
  have ht : 0 ≤ t := hp.trans hpt
  have hBt : (p + B) ^ B ≤ t := le_add_of_nonneg_left hp
  have hinv : 1 / ρ ≤ Real.exp ((t + 2) ^ a) :=
    hρinv.trans (Real.exp_le_exp.mpr (pow_le_pow_left₀ (by positivity) (by linarith) a))
  obtain ⟨m, hm, hcount, A, hA, hsum, hsupport, hcircle, hexception, _⟩ :=
    hrefine U hs ht
      (by simpa only [Fintype.card_prod, Fintype.card_fin, ZMod.card, Nat.cast_mul] using
        hnb.trans (Real.exp_le_exp.mpr hBt))
      (fun j => (hU j).mono le_rfl hBt) hUsum hρ hinv
  have hcost : (t + R) ^ R ≤ (p + C) ^ C := by
    simpa [X, T, t, Polynomial.eval₂_pow] using hbudget p hp
  refine ⟨n, m, hn, hm, hcount.trans (Real.exp_le_exp.mpr hcost), A,
    fun j => (hA j).mono le_rfl hcost, hsum,
    fun j x hx => hres j.1 x (hsupport j x hx), hcircle, hexception, ?_⟩
  let : ∀ i, MetricSpace (D i).Space := fun i => (D i).metricSpace
  have hdiam j x y (hx : 0 < A j x) (hy : 0 < A j y) (i : ι) (k : ℤ) (hk : |k| ≤ 1) :
      dist ((D i).integerOrbitPoint (g i) ((x.val : ℤ) + k * N))
        ((D i).integerOrbitPoint (g i) ((y.val : ℤ) + k * N)) ≤ ρ :=
    hobs j.1 x y (hsupport j x hx) (hsupport j y hy) i k hk
  refine ⟨hdiam, ?_⟩
  intro h b j k x y hx hy hxy hyy i
  exact positive_cell_ordinary_shift_recovery A A ((D i).integerOrbitPoint (g i)) hρ
    (fun j x => ((hA j).unit_interval x).1) hcircle
    (fun j x y hx hy t ht => hdiam j x y hx hy i t ht) h b j k x y hx hy hxy hyy

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AnchoredObservationPartition
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct

theorem exists_anchored_observation_partition (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      {L : ι → Type} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
      {d : ι → ℕ} (E : ∀ i, Bool → RationalFilteredNilmanifold (L i) s (d i))
      (g : ∀ i b, (E i b).filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
      (c : ι → ℤ) (q N : ℕ) [NeZero q] [NeZero N] {p ρ : ℝ},
      1 ≤ s → 0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (∀ i b, (E i b).GeometryComplexityLE p) →
      (q : ℝ) ≤ Real.exp p → 0 < ρ → 1 / ρ ≤ Real.exp ((p + 2) ^ a) →
      ∃ n m : ℕ, 0 < n ∧ 0 < m ∧
        (Fintype.card ((Fin n × ZMod q) × Fin m) : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ A : ((Fin n × ZMod q) × Fin m) → ZMod N → ℝ,
          (∀ j, PositiveCyclicNiltest.{0} s N ((p + C) ^ C) (A j)) ∧
          (∀ x, ∑ j, A j x = 1) ∧
          (∀ j x, 0 < A j x → (x.val : ZMod q) = j.1.2) ∧
          (∀ j x y, 0 < A j x → 0 < A j y →
            dist (ZMod.toAddCircle x) (ZMod.toAddCircle y) ≤ ρ) ∧
          (∀ h : ZMod N, ((cyclicWrapExceptional h ρ).card : ℝ) / N ≤ 6 * ρ + 3 / N) ∧
          (letI : ∀ i b, MetricSpace (E i b).Space := fun i b => (E i b).metricSpace
           (∀ j x y, 0 < A j x → 0 < A j y → ∀ i,
             dist ((E i false).integerOrbitPoint (g i false) ((x.val : ℤ) + c i))
               ((E i false).integerOrbitPoint (g i false) ((y.val : ℤ) + c i)) ≤ ρ) ∧
           ∀ (h : ZMod N) (b : Fin 2) j k x y,
             x ∉ cyclicWrapExceptional h ρ → y ∉ cyclicWrapExceptional h ρ →
             0 < A j x * A k (x + h) → 0 < A j y * A k (y + h) → ∀ i,
               dist ((E i true).integerOrbitPoint (g i true) ((x.val : ℤ) + h.val - (b.val : ℤ) * N))
                 ((E i true).integerOrbitPoint (g i true) ((y.val : ℤ) + h.val - (b.val : ℤ) * N)) ≤ ρ) := by
  obtain ⟨B, _, hpartition⟩ := exists_native_two_site_partition s a
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((2 * X + 2 + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro ι _ _ L _ _ _ _ _ _ d E g c q N _ _ p ρ hs hp hι hE hq hρ hρinv
  let D := fun k : ι × Bool => E k.1 k.2
  let G : ∀ k : ι × Bool, (D k).filtration.realification.PolynomialOrbit (fun _ : Unit => 1) :=
    fun | (i, false) => (g i false).translate (fun _ => Nat.zero_lt_one) (fun _ => c i)
        | (i, true) => g i true
  let r := 2 * p + 2
  have hpr : p ≤ r := by dsimp [r]; linarith
  have hr : 0 ≤ r := hp.trans hpr
  have hcard : (Fintype.card (ι × Bool) : ℝ) ≤ r := by
    simp only [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
    dsimp [r]
    linarith
  have hinv : 1 / ρ ≤ Real.exp ((r + 2) ^ a) :=
    hρinv.trans (Real.exp_le_exp.mpr (pow_le_pow_left₀ (by positivity) (by linarith) a))
  obtain ⟨n, m, hn, hm, hcount, A, hA, hsum, hres, hcircle, hexception, hobs, hmove⟩ :=
    hpartition D G q N hs hr hcard (fun k => (hE k.1 k.2).mono (E k.1 k.2) hpr)
      (hq.trans (Real.exp_le_exp.mpr hpr)) hρ hinv
  have hcost : (r + B) ^ B ≤ (p + C) ^ C := by
    simpa [X, r, Polynomial.eval₂_pow] using hbudget p hp
  refine ⟨n, m, hn, hm, hcount.trans (Real.exp_le_exp.mpr hcost), A,
    fun j => (hA j).mono le_rfl hcost, hsum, hres, hcircle, hexception, ?_⟩
  let : ∀ i b, MetricSpace (E i b).Space := fun i b => (E i b).metricSpace
  constructor
  · intro j x y hx hy i
    have h := hobs j x y hx hy (i, false) 0 (by norm_num)
    simpa only [D, G, zero_mul, add_zero, integerOrbitPoint_translate] using h
  · intro h b j k x y hx hy hxy hyy i
    exact hmove h b j k x y hx hy hxy hyy (i, true)

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedJetRootAllowance
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem realAffineCube_abs_le_root_allowance {α K : Type*} [Fintype α]
    (root : K → ℝ) (difference : α → K → ℝ) {H : ℝ}
    (hroot : ∀ k, |root k| ≤ H) (hd : ∀ r k, |difference r k| ≤ 1)
    (t : Finset α) (k : K) :
    |realAffineCube root difference t k| ≤ H + Fintype.card α := by
  unfold realAffineCube
  calc
    _ ≤ |root k| + |∑ r ∈ t, difference r k| := abs_add_le _ _
    _ ≤ H + ∑ r ∈ t, |difference r k| :=
      add_le_add (hroot k) (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ H + ∑ _r ∈ t, (1 : ℝ) :=
      add_le_add le_rfl (Finset.sum_le_sum (fun r _ => hd r k))
    _ = H + t.card := by simp
    _ ≤ H + Fintype.card α := by
      have hc : (t.card : ℝ) ≤ Fintype.card α := by exact_mod_cast Finset.card_le_univ t
      exact add_le_add le_rfl hc

theorem boundedDegreeRealJetMatrix_entry_root_allowance {α K O : Type*}
    [Fintype α] [DecidableEq α] (root : K → ℝ) (difference : α → K → ℝ)
    {H : ℝ} (hH : 1 ≤ H) (hroot : ∀ k, |root k| ≤ H)
    (hd : ∀ r k, |difference r k| ≤ 1)
    (h : ℕ) (rows : O → Finset α) (o : O) (e : BoundedIntegerExponent K h) :
    |boundedDegreeRealJetMatrix root difference h rows o e| ≤
      (2 : ℝ) ^ Fintype.card α * (H + Fintype.card α) ^ h := by
  have hbase : 1 ≤ H + Fintype.card α := hH.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hb := booleanCoefficient_abs_le
    (fun t => MvPolynomial.eval (realAffineCube root difference t)
      (MvPolynomial.monomial e.val (1 : ℝ))) (rows o)
    (fun t _ => real_monomial_eval_abs_le e.val _ hbase
      (realAffineCube_abs_le_root_allowance root difference hroot hd t) e.property)
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (zero_le_one.trans hbase) _)
  exact pow_le_pow_right₀ (by norm_num) (Finset.card_le_univ _)

theorem boundedCoefficientJetMatrix_scaled_root_allowance {α K O : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] [Fintype O] [DecidableEq O]
    (root : K → ℤ) (A : Matrix α K ℤ) (T : K → ℝ) (hT : ∀ k, 0 < T k)
    {H : ℝ} (hH : 1 ≤ H) (hroot : ∀ k, |(root k : ℝ) / T k| ≤ H)
    (hA : ∀ i k, |(A i k : ℝ) / T k| ≤ 1)
    (h : ℕ) (rows : O → Finset α) (o : O) (e : VectorPolynomial.BoundedCoefficientExponent K h) :
    |(boundedCoefficientJetMatrix root A h rows o e : ℝ)| / monomialScale T e.val ≤
      (2 : ℝ) ^ Fintype.card α * (H + Fintype.card α) ^ h := by
  let e' := boundedCoefficientIntegerExponentEquiv K h e
  have he := congrFun (congrFun (normalizedBoundedIntegerJetMatrix_eq root A h rows T
    (H := 1) one_ne_zero) o) e'
  rw [normalizedIntegerColumns_entry_div] at he
  have hb := boundedDegreeRealJetMatrix_entry_root_allowance _ _ hH hroot hA h rows o e'
  rw [← he] at hb
  change |(boundedDegreeIntegerJetMatrix root A h rows o e' : ℝ)| / monomialScale T e'.val ≤ _
  simpa only [div_one, mul_one_div, abs_div, abs_of_pos (monomialScale_pos T hT e'.val)] using hb

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators Matrix

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)

include hR in
theorem allocatedJetRadius_implies_chartRadius {α : Type*} [Fintype α]
    {H : ℝ} (hH : 1 ≤ H) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hjet : ∀ j, (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
      ((2 : ℝ) ^ Fintype.card α * (H + Fintype.card α) ^ (j.val + 1)) *
      (C j * (((Fintype.card (I j) : ℝ) + 1) * R j)) ≤ 1 / 4) :
    ∀ j, C j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4 := by
  intro j
  have hn : 1 ≤ (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ⟨constantCoefficientSlot _ _⟩)
  have hp : 1 ≤ (2 : ℝ) ^ Fintype.card α := one_le_pow₀ (by norm_num)
  have hq : 1 ≤ (H + Fintype.card α) ^ (j.val + 1) :=
    one_le_pow₀ (hH.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  have hfactor := one_le_mul_of_one_le_of_one_le hn (one_le_mul_of_one_le_of_one_le hp hq)
  have hQ : 0 ≤ C j * (((Fintype.card (I j) : ℝ) + 1) * R j) :=
    mul_nonneg (hC j) (mul_nonneg (by positivity) (hR j).le)
  calc
    _ = 1 * (C j * (((Fintype.card (I j) : ℝ) + 1) * R j)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hfactor hQ
    _ ≤ 1 / 4 := hjet j

theorem allocatedLayerSupported_matrix_quarter
    (hσ1 : ∀ j, σ j ≤ 1) (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (j : Fin m) {O : Type*}
    (A : Matrix O (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) ℤ)
    (M : ℝ)
    (hA : ∀ t e, |(A t e : ℝ)| / monomialScale (layerSamplerBox B U b S) e.val ≤ M)
    (hsmall : (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
      M * (C j * (((Fintype.card (I j) : ℝ) + 1) * R j)) ≤ 1 / 4)
    (a) (ha : mixedArraySupported (allocatedLayerCenters B U b S j) (allocatedLayerWidths B U b S j)
      (allocatedLayerIntegerPMFs B U b hR hσ S j) a) (t : O) (i : J j) :
    |normalizedLatticePoint (euclideanSubspace (U j)) (b j)
      (orthonormalMixedChart (o j) (mixedArrayRegroup _ _ _ (mixedArrayIntegerImage A a) t)) i| ≤ 1 / 4 := by
  classical
  let T := layerSamplerBox B U b S
  let Q := C j * (((Fintype.card (I j) : ℝ) + 1) * R j)
  have hT (k) : 0 < T k := lt_of_lt_of_le zero_lt_one (layerSamplerBox_one_le B U b S k)
  have hQ : 0 ≤ Q := mul_nonneg (hC j) (mul_nonneg (by positivity) (hR j).le)
  have hc (e : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) :
      |mixedLiftCoefficient (euclideanSubspace (U j)) (b j) (o j) a e i| ≤ Q / monomialScale T e.val := by
    have h := allocatedLayerCoefficient_scaled_bounds B U b hR hσ S hσ1 j a ha e
    exact mixedRealPoint_scaled_coordinate_bound _ (b j) (o j) (hC j) (hR j).le
      (monomialScale_pos T hT e.val) (hchart j) _ _ h.1 h.2 i
  have hterm (e : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) :
      |(A t e : ℝ) * mixedLiftCoefficient (euclideanSubspace (U j)) (b j) (o j) a e i| ≤ M * Q := by
    rw [abs_mul]
    calc
      _ ≤ |(A t e : ℝ)| * (Q / monomialScale T e.val) :=
        mul_le_mul_of_nonneg_left (hc e) (abs_nonneg _)
      _ = (|(A t e : ℝ)| / monomialScale T e.val) * Q := by ring
      _ ≤ M * Q := mul_le_mul_of_nonneg_right (hA t e) hQ
  have he := congrArg (fun v : EuclideanSpace ℝ (J j) => v i)
    (mixedArrayIntegerImage_point (euclideanSubspace (U j)) (b j) (o j) A a t)
  change _ = (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : J j => ℝ) i) _ at he
  rw [map_sum] at he
  simp only [map_zsmul, zsmul_eq_mul] at he
  rw [he]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _e : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1), M * Q :=
      Finset.sum_le_sum (fun e _ => hterm e)
    _ = (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) * M * Q := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
    _ ≤ 1 / 4 := hsmall

theorem allocatedLayerSupported_jet_root_allowance {α : Type*} [Fintype α] [DecidableEq α]
    {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
    (root : LayerSamplerVariables G I n B → ℤ)
    (A : Matrix α (LayerSamplerVariables G I n B) ℤ) (rows : ∀ j, O j → Finset α)
    {H : ℝ} (hH : 1 ≤ H) (hroot : ∀ k, |(root k : ℝ) / layerSamplerBox B U b S k| ≤ H)
    (hA : ∀ i k, |(A i k : ℝ) / layerSamplerBox B U b S k| ≤ 1)
    (hσ1 : ∀ j, σ j ≤ 1) (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hsmall : ∀ j, (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
      ((2 : ℝ) ^ Fintype.card α * (H + Fintype.card α) ^ (j.val + 1)) *
      (C j * (((Fintype.card (I j) : ℝ) + 1) * R j)) ≤ 1 / 4)
    (j : Fin m) (a) (ha : mixedArraySupported (allocatedLayerCenters B U b S j)
      (allocatedLayerWidths B U b S j) (allocatedLayerIntegerPMFs B U b hR hσ S j) a)
    (t : O j) (i : J j) :
    |normalizedLatticePoint (euclideanSubspace (U j)) (b j)
      (orthonormalMixedChart (o j) (mixedArrayRegroup _ _ _
        (mixedArrayIntegerImage (boundedCoefficientJetMatrix root A (j.val + 1) (rows j)) a) t)) i| ≤ 1 / 4 := by
  exact allocatedLayerSupported_matrix_quarter B U b hR hσ S hσ1 o C hC hchart j
    (boundedCoefficientJetMatrix root A (j.val + 1) (rows j)) _
    (boundedCoefficientJetMatrix_scaled_root_allowance root A (layerSamplerBox B U b S)
      (fun k => lt_of_lt_of_le zero_lt_one (layerSamplerBox_one_le B U b S k)) hH hroot hA _ (rows j))
    (hsmall j) a ha t i

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SublatticeOrbitMetric
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct

theorem largerLattice_cyclicOrbitPoint_dist_le
    {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L s d) (Γ : Subgroup D.filtration.Group)
    (m : ℕ) (hm : 0 < m)
    (hin : scaledIntegerGrid m ⊆ bchSubgroupCoordinates D.basis Γ)
    (hout : bchSubgroupCoordinates D.basis Γ ⊆ denominatorGrid m)
    (hΓ : D.lattice ≤ Γ) {w : σ → ℕ}
    (g : D.filtration.realification.PolynomialOrbit w) (N : ℕ) [NeZero N]
    (x y : σ → ZMod N) :
    let E := D.withLattice Γ m hm hin hout
    letI := D.metricSpace
    letI := E.metricSpace
    dist (E.cyclicOrbitPoint g N x) (E.cyclicOrbitPoint g N y) ≤
      dist (D.cyclicOrbitPoint g N x) (D.cyclicOrbitPoint g N y) := by
  let E := D.withLattice Γ m hm hin hout
  let := D.metricSpace
  let := E.metricSpace
  have h := (sublatticeProjection_lipschitz E D hΓ rfl).dist_le_mul
    (D.cyclicOrbitPoint g N x) (D.cyclicOrbitPoint g N y)
  change dist (E.cyclicOrbitPoint g N x) (E.cyclicOrbitPoint g N y) ≤
    (1 : ℝ) * dist (D.cyclicOrbitPoint g N x) (D.cyclicOrbitPoint g N y) at h
  simpa only [one_mul] using h

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.PhysicalChartRadiusBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable (α : Type*) [Fintype α]

noncomputable def allocatedPhysicalChartRadius (C : Fin m → ℝ) (H : ℝ) (j : Fin m) : ℝ :=
  1 / (4 * (((Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1) *
    ((2 : ℝ) ^ Fintype.card α * (H + Fintype.card α) ^ (j.val + 1)) *
    ((C j + 1) * ((Fintype.card (I j) : ℝ) + 1))))

theorem allocatedPhysicalChartRadius_pos (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    {H : ℝ} (hH : 1 ≤ H) (j : Fin m) :
    0 < allocatedPhysicalChartRadius (G := G) B α C H j := by
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  have hC0 := hC j
  unfold allocatedPhysicalChartRadius
  positivity

theorem allocatedPhysicalChartRadius_bound (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    {H : ℝ} (hH : 1 ≤ H) {R : Fin m → ℝ} (hR : ∀ j, 0 ≤ R j)
    (hsmall : ∀ j, R j ≤ allocatedPhysicalChartRadius (G := G) B α C H j)
    {H' : ℝ} (hH' : 1 ≤ H') (hHH : H' ≤ H) (j : Fin m) :
    (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
      ((2 : ℝ) ^ Fintype.card α * (H' + Fintype.card α) ^ (j.val + 1)) *
      (C j * (((Fintype.card (I j) : ℝ) + 1) * R j)) ≤ 1 / 4 := by
  let N := (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ)
  let M := (2 : ℝ) ^ Fintype.card α * (H + Fintype.card α) ^ (j.val + 1)
  let D := (N + 1) * M * ((C j + 1) * ((Fintype.card (I j) : ℝ) + 1))
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  have hH'0 : 0 ≤ H' := zero_le_one.trans hH'
  have hC0 := hC j
  have hD : 0 < D := by dsimp [D, N, M]; positivity
  have hcoef : N * ((2 : ℝ) ^ Fintype.card α * (H' + Fintype.card α) ^ (j.val + 1)) *
      (C j * ((Fintype.card (I j) : ℝ) + 1)) ≤ D := by
    dsimp [D, N, M]
    gcongr <;> linarith
  calc
    _ = (N * ((2 : ℝ) ^ Fintype.card α * (H' + Fintype.card α) ^ (j.val + 1)) *
        (C j * ((Fintype.card (I j) : ℝ) + 1))) * R j := by ring
    _ ≤ D * R j := mul_le_mul_of_nonneg_right hcoef (hR j)
    _ ≤ D * (1 / (4 * D)) := mul_le_mul_of_nonneg_left (hsmall j) hD.le
    _ = 1 / 4 := by field_simp [hD.ne']

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable (α : Type*) [Fintype α]

theorem allocatedPhysicalChartRadius_inv_le_exp (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    {H P : ℝ} (hH : 1 ≤ H) (hP : 0 ≤ P) (hHP : H ≤ Real.exp P)
    (hCP : ∀ j, C j ≤ Real.exp P)
    (hNP : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ Real.exp P)
    (hIP : ∀ j, (Fintype.card (I j) : ℝ) ≤ Real.exp P) (j : Fin m) :
    (allocatedPhysicalChartRadius (G := G) B α C H j)⁻¹ ≤
      Real.exp (3 * (P + 1) + Fintype.card α + 2 +
        (j.val + 1 : ℕ) * (P + Fintype.card α + 1)) := by
  have h1 : 1 ≤ Real.exp P := Real.one_le_exp_iff.mpr hP
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hadd {a : ℝ} (ha : a ≤ Real.exp P) : a + 1 ≤ Real.exp (P + 1) := by
    calc
      _ ≤ Real.exp P + Real.exp P := add_le_add ha h1
      _ = 2 * Real.exp P := by ring
      _ ≤ Real.exp 1 * Real.exp P := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    calc
      _ = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hq : H + Fintype.card α ≤ Real.exp (P + Fintype.card α + 1) := by
    have hq1 : (Fintype.card α : ℝ) + 1 ≤ Real.exp (Fintype.card α + 1) := by
      linarith [Real.add_one_le_exp ((Fintype.card α : ℝ) + 1)]
    calc
      _ ≤ Real.exp P + (Fintype.card α : ℝ) * Real.exp P :=
        add_le_add hHP (by simpa using mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (Fintype.card α)))
      _ = ((Fintype.card α : ℝ) + 1) * Real.exp P := by ring
      _ ≤ Real.exp (Fintype.card α + 1) * Real.exp P :=
        mul_le_mul_of_nonneg_right hq1 (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hN := hadd (hNP j)
  have hCj := hadd (hCP j)
  have hI := hadd (hIP j)
  have hC0 := hC j
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  simp only [allocatedPhysicalChartRadius, one_div, inv_inv]
  calc
    _ ≤ Real.exp 2 * (Real.exp (P + 1) *
        ((Real.exp 1) ^ Fintype.card α * (Real.exp (P + Fintype.card α + 1)) ^ (j.val + 1)) *
        (Real.exp (P + 1) * Real.exp (P + 1))) := by gcongr
    _ = _ := by
      simp only [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CoefficientPairCover
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open MeasureTheory

variable {K : Type*} [finiteK : Fintype K] {m : ℕ} {J : Fin m → Type*}
  [finiteCoordinates : ∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))

theorem coefficientAmbientTorus_continuous : Continuous (coefficientAmbientTorus (K := K) U) := by
  apply continuous_pi
  intro a
  exact (continuous_apply a.2).comp ((subspaceAmbientTorus_continuous (U a.1.1)).comp
    ((continuous_apply a.1).comp (coefficientCoordinateTorus_continuous U)))

omit finiteK finiteCoordinates in
theorem coefficientAmbientTorus_cover [Fintype K] [∀ j, Fintype (J j)]
    (a : ℕ) (z : CoefficientTorus (K := K) U) :
    coefficientAmbientTorus U (quotientIntegerCover (coefficientIntegerLattice U) a z) =
      a • coefficientAmbientTorus U z := by
  funext t
  change subspaceAmbientTorus (U t.1.1) (coefficientCoordinateTorus U (a • z) t.1) t.2 =
    a • subspaceAmbientTorus (U t.1.1) (coefficientCoordinateTorus U z t.1) t.2
  simp only [map_nsmul, Pi.smul_apply]

theorem coefficientAmbient_pair_integral_common_cover
    [CompactSpace (CoefficientTorus (K := K) U)]
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (a : ℕ) (ha : 0 < a) (b c : ℕ)
    (f g : (CoefficientAmbientIndex K J → UnitAddCircle) → ℂ)
    (hf : Continuous f) (hg : Continuous g) :
    (∫ z, f ((a * b) • coefficientAmbientTorus U z) * star (g ((a * c) • coefficientAmbientTorus U z)) ∂μ) =
      ∫ z, f (b • coefficientAmbientTorus U z) * star (g (c • coefficientAmbientTorus U z)) ∂μ := by
  have hcont := coefficientAmbientTorus_continuous (K := K) U
  have hF : Continuous (fun z : CoefficientTorus (K := K) U =>
      f (b • coefficientAmbientTorus U z) * star (g (c • coefficientAmbientTorus U z))) :=
    (hf.comp (hcont.nsmul b)).mul (hg.comp (hcont.nsmul c)).star
  have he := coefficientCover_integral U μ a ha _ hF.measurable.aestronglyMeasurable
  simpa only [coefficientAmbientTorus_cover, smul_smul, mul_comm] using he

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory
open scoped BigOperators Classical

theorem exists_finite_pair_common_cover {A : Type*} [Fintype A]
    (period : A → ℕ) (hp : ∀ a, 0 < period a) :
    ∃ D : ℕ, 0 < D ∧ ∀ a b, period a * period b ∣ D := by
  let Q := ∏ a, period a
  have hQ : 0 < Q := Finset.prod_pos (fun a _ => hp a)
  refine ⟨Q * Q, Nat.mul_pos hQ hQ, ?_⟩
  intro a b
  exact Nat.mul_dvd_mul (Finset.dvd_prod_of_mem period (Finset.mem_univ a))
    (Finset.dvd_prod_of_mem period (Finset.mem_univ b))

theorem exists_finite_pair_common_cover_with_base {A : Type*} [Fintype A]
    (d : ℕ) (hd : 0 < d) (period : A → ℕ) (hp : ∀ a, 0 < period a) :
    ∃ D : ℕ, 0 < D ∧ d ∣ D ∧ ∀ a b, period a * period b ∣ D := by
  obtain ⟨D, hD, hdiv⟩ := exists_finite_pair_common_cover period hp
  exact ⟨d * D, Nat.mul_pos hd hD, dvd_mul_right d D,
    fun a b => (hdiv a b).trans (dvd_mul_left D d)⟩

theorem div_factor_of_mul_dvd {a b D : ℕ} (ha : 0 < a) (hab : a * b ∣ D) :
    D / a = (D / (a * b)) * b := by
  have hd : a ∣ D := (dvd_mul_right a b).trans hab
  apply Nat.eq_of_mul_eq_mul_right ha
  calc
    (D / a) * a = D := Nat.div_mul_cancel hd
    _ = (D / (a * b)) * (a * b) := (Nat.div_mul_cancel hab).symm
    _ = _ := by ac_rfl

theorem coefficientAmbient_pair_integral_divisors
    {K : Type*} [Fintype K] {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := K) U)]
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (D a b : ℕ) (hD : 0 < D) (ha : 0 < a) (hb : 0 < b) (hab : a * b ∣ D)
    (f g : (CoefficientAmbientIndex K J → UnitAddCircle) → ℂ)
    (hf : Continuous f) (hg : Continuous g) :
    (∫ z, f ((D / a) • coefficientAmbientTorus U z) * star (g ((D / b) • coefficientAmbientTorus U z)) ∂μ) =
      ∫ z, f (b • coefficientAmbientTorus U z) * star (g (a • coefficientAmbientTorus U z)) ∂μ := by
  have hratio : 0 < D / (a * b) := Nat.div_pos (Nat.le_of_dvd hD hab) (Nat.mul_pos ha hb)
  have hba : b * a ∣ D := by simpa only [mul_comm] using hab
  rw [div_factor_of_mul_dvd ha hab, div_factor_of_mul_dvd hb hba]
  simpa only [mul_comm a b] using
    coefficientAmbient_pair_integral_common_cover U μ (D / (a * b)) hratio b a f g hf hg

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedChartDensityRadius
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

theorem allocatedPhysicalChartRadius_density_small {m : ℕ} {G : Type*} [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    (α : Type*) [Fintype α] (C R : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j) (hR : ∀ j, 0 ≤ R j)
    (hsmall : ∀ j, R j ≤ allocatedPhysicalChartRadius (G := G) B α C 1 j) (j : Fin m) :
    C j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4 := by
  let N := (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ)
  let F := (2 : ℝ) ^ Fintype.card α * (1 + Fintype.card α) ^ (j.val + 1)
  let D := (N + 1) * F * ((C j + 1) * ((Fintype.card (I j) : ℝ) + 1))
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hCj := hC j
  have hF₁ : (1 : ℝ) ≤ 2 ^ Fintype.card α := one_le_pow₀ (by norm_num)
  have hF₂ : (1 : ℝ) ≤ (1 + Fintype.card α) ^ (j.val + 1) :=
    one_le_pow₀ (by linarith [show (0 : ℝ) ≤ Fintype.card α from Nat.cast_nonneg _])
  have hF : 1 ≤ F := by
    simpa only [one_mul] using mul_le_mul hF₁ hF₂ (by norm_num) (by positivity)
  have hD : 0 < D := by dsimp only [D]; positivity
  have hcoef : C j * ((Fintype.card (I j) : ℝ) + 1) ≤ D := by
    have hNF : 1 ≤ (N + 1) * F := by nlinarith
    have h := mul_le_mul_of_nonneg_right hNF
      (by positivity : 0 ≤ (C j + 1) * ((Fintype.card (I j) : ℝ) + 1))
    dsimp only [D]
    nlinarith [hC j, show (0 : ℝ) ≤ Fintype.card (I j) from Nat.cast_nonneg _]
  calc
    _ ≤ D * R j := mul_le_mul_of_nonneg_right hcoef (hR j)
    _ ≤ D * (1 / (4 * D)) := mul_le_mul_of_nonneg_left (hsmall j) hD.le
    _ = 1 / 4 := by field_simp [hD.ne']

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CoefficientCoverSampleTower
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

theorem affineCoefficientCoverSample_product_projection
    {X K : Type*} [Fintype K] {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j e, coefficients (p j) e ∈ U j)
    (a d : ℕ) (ha : 0 < a) (b : Option K → X → ℝ) :
    quotientIntegerCover (coefficientIntegerLattice U) a
      (affineCoefficientCoverSample U p hm (a * d) b) =
      affineCoefficientCoverSample U p hm d b := by
  have ha0 : (a : ℝ) ≠ 0 := (Nat.cast_pos.mpr ha).ne'
  simp only [affineCoefficientCoverSample, quotientIntegerCover_mk, smul_smul, Nat.cast_mul,
    mul_inv_rev]
  congr 1
  congr 1
  calc
    (a : ℝ) * ((d : ℝ)⁻¹ * (a : ℝ)⁻¹) = (d : ℝ)⁻¹ * ((a : ℝ) * (a : ℝ)⁻¹) := by ring
    _ = (d : ℝ)⁻¹ := by rw [mul_inv_cancel₀ ha0, mul_one]

theorem affineCoefficientCoverSample_divisor_projection
    {X K : Type*} [Fintype K] {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j e, coefficients (p j) e ∈ U j)
    (D d : ℕ) (hD : 0 < D) (hdiv : d ∣ D) (b : Option K → X → ℝ) :
    quotientIntegerCover (coefficientIntegerLattice U) (D / d)
      (affineCoefficientCoverSample U p hm D b) =
      affineCoefficientCoverSample U p hm d b := by
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hdiv hD
  have ha : 0 < D / d := Nat.div_pos (Nat.le_of_dvd hD hdiv) hd
  have h := affineCoefficientCoverSample_product_projection U p hm (D / d) d ha b
  simpa only [Nat.div_mul_cancel hdiv] using h

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AffineAmbientPrimitiveBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open scoped NNReal

def affineAmbientMassLog {A : Type*} [Semiring A] (P : A) : A :=
  4 * P ^ 3 + 9 * P ^ 2 + 5 * P

theorem affineAmbientMassLog_nonneg {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ affineAmbientMassLog P := by unfold affineAmbientMassLog; positivity

theorem affineAmbientMass_le_exp {P Q inv mask : ℝ} {sites axes labels : ℕ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hQP : Q ≤ P)
    (hsites : (sites : ℝ) ≤ P) (haxes : (axes : ℝ) ≤ P)
    (hlabels : (labels : ℝ) ≤ Real.exp P)
    (hinv0 : 0 ≤ inv) (hinv : inv ≤ Real.exp P)
    (hmask0 : 0 ≤ mask) (hmask : mask ≤ Real.exp P) :
    (Real.toNNReal ((2 : ℝ) ^ sites * inv * ((labels : ℝ) ^ sites * mask *
      Real.exp ((sites * axes : ℕ) * (4 * Q + 8) + Q))) : ℝ) ≤
        Real.exp (affineAmbientMassLog P) := by
  rw [Real.toNNReal_of_nonneg (by positivity)]
  have htwo : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hpow : (2 : ℝ) ^ sites ≤ Real.exp (2 * P) := by
    apply (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) htwo sites).trans
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by linarith)
  have hl : (labels : ℝ) ^ sites ≤ Real.exp (P ^ 2) := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hlabels sites).trans
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hexp : Real.exp ((sites * axes : ℕ) * (4 * Q + 8) + Q) ≤
      Real.exp (P ^ 2 * (4 * P + 8) + P) := by
    apply Real.exp_le_exp.mpr
    push_cast
    have hsa : (sites : ℝ) * axes ≤ P ^ 2 := by
      simpa only [pow_two] using mul_le_mul hsites haxes (Nat.cast_nonneg _) hP
    have hh := mul_le_mul hsa (show 4 * Q + 8 ≤ 4 * P + 8 by linarith)
      (by linarith : 0 ≤ 4 * Q + 8) (sq_nonneg P)
    linarith
  calc
    _ ≤ Real.exp (2 * P) * Real.exp P *
        (Real.exp (P ^ 2) * Real.exp P * Real.exp (P ^ 2 * (4 * P + 8) + P)) :=
      mul_le_mul (mul_le_mul hpow hinv hinv0 (Real.exp_nonneg _))
        (mul_le_mul (mul_le_mul hl hmask hmask0 (Real.exp_nonneg _)) hexp
          (Real.exp_nonneg _) (by positivity)) (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      unfold affineAmbientMassLog
      ring

theorem affineAmbientLift_le_exp {P : ℝ} (hP : 0 ≤ P)
    {N mass Lgrid d sites Lsite Lrows : ℝ≥0}
    (hN : (N : ℝ) ≤ Real.exp P) (hmass : (mass : ℝ) ≤ Real.exp (affineAmbientMassLog P))
    (hg : (Lgrid : ℝ) ≤ Real.exp P) (hd : (d : ℝ) ≤ Real.exp P)
    (hs : (sites : ℝ) ≤ Real.exp P) (hl : (Lsite : ℝ) ≤ Real.exp P)
    (hr : (Lrows : ℝ) ≤ Real.exp P) :
    ((N * mass : ℝ≥0) : ℝ) ≤ Real.exp (affineAmbientMassLog P + P) ∧
      ((N * (mass * (Lgrid * d) + mass * (sites * (Lsite * Lrows))) : ℝ≥0) : ℝ) ≤
        Real.exp (2 * affineAmbientMassLog P + 7 * P + 1) := by
  have hM := affineAmbientMassLog_nonneg hP
  constructor
  · simp only [NNReal.coe_mul]
    exact (mul_le_mul hN hmass mass.coe_nonneg (Real.exp_nonneg _)).trans_eq (by
      rw [← Real.exp_add, add_comm])
  · simp only [NNReal.coe_mul, NNReal.coe_add]
    rw [mul_add]
    have hfirst : (N : ℝ) * (mass * (Lgrid * d)) ≤ Real.exp (affineAmbientMassLog P + 3 * P) := by
      calc
        _ ≤ Real.exp P * (Real.exp (affineAmbientMassLog P) * (Real.exp P * Real.exp P)) := by gcongr
        _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hsecond : (N : ℝ) * (mass * (sites * (Lsite * Lrows))) ≤
        Real.exp (affineAmbientMassLog P + 4 * P) := by
      calc
        _ ≤ Real.exp P * (Real.exp (affineAmbientMassLog P) *
          (Real.exp P * (Real.exp P * Real.exp P))) := by gcongr
        _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    exact (add_le_exp_add_one (by positivity) (by positivity) hfirst hsecond).trans_eq
      (congrArg Real.exp (by ring))

theorem affineAmbientSiteLip_le_exp {P : ℝ} (hP : 0 ≤ P)
    {axes cutoff r coord L : ℝ≥0} {d period : ℕ}
    (ha : (axes : ℝ) ≤ Real.exp P) (hc : (cutoff : ℝ) ≤ Real.exp P)
    (hr : ((2 * r)⁻¹ : ℝ≥0) ≤ Real.exp P) (hcoord : (coord : ℝ) ≤ Real.exp P)
    (hL : (L : ℝ) ≤ Real.exp P) (hd : (d : ℝ) ≤ Real.exp P)
    (hperiod : (period : ℝ) ≤ Real.exp P) :
    (((axes * cutoff / (2 * r)) * coord * d +
      max (L * coord * period) (4 * period) * (d / period : ℕ) : ℝ≥0) : ℝ) ≤
        Real.exp (9 * P + 5) := by
  have hfour : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hfirst : (((axes * cutoff / (2 * r)) * coord * d : ℝ≥0) : ℝ) ≤ Real.exp (5 * P) := by
    simp only [div_eq_mul_inv, NNReal.coe_mul, NNReal.coe_natCast]
    calc
      _ ≤ ((Real.exp P * Real.exp P * Real.exp P) * Real.exp P) * Real.exp P := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hmax : ((max (L * coord * period) (4 * period) : ℝ≥0) : ℝ) ≤ Real.exp (3 * P + 4) := by
    simp only [NNReal.coe_max, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat]
    apply max_le
    · calc
        _ ≤ Real.exp P * Real.exp P * Real.exp P := by gcongr
        _ = Real.exp (3 * P) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    · calc
        _ ≤ Real.exp 4 * Real.exp P := by gcongr
        _ = Real.exp (4 + P) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hsecond : ((max (L * coord * period) (4 * period) * (d / period : ℕ) : ℝ≥0) : ℝ) ≤
      Real.exp (4 * P + 4) := by
    simp only [NNReal.coe_mul, NNReal.coe_natCast]
    calc
      _ ≤ Real.exp (3 * P + 4) * Real.exp P := mul_le_mul hmax
        ((Nat.cast_le.mpr (Nat.div_le_self d period)).trans hd) (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  rw [NNReal.coe_add]
  exact (add_le_exp_add_one (by positivity) (by positivity) hfirst hsecond).trans_eq
    (congrArg Real.exp (by ring))

theorem affineAmbientGridLip_le_exp {P : ℝ} (_hP : 0 ≤ P)
    {axes outputs height coord : ℝ≥0}
    (ha : (axes : ℝ) ≤ Real.exp P) (ho : (outputs : ℝ) ≤ Real.exp P)
    (hh : (height : ℝ) ≤ Real.exp P) (hc : (coord : ℝ) ≤ Real.exp P) :
    ((axes * (outputs * (2 * height ^ 2)) * coord : ℝ≥0) : ℝ) ≤ Real.exp (5 * P + 2) := by
  have htwo : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat]
  calc
    _ ≤ Real.exp P * (Real.exp P * (Real.exp 2 * Real.exp P ^ 2)) * Real.exp P := by gcongr
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped NNReal

noncomputable def affineAmbientPrimitiveBudget {A : Type*} [Semiring A] (base Q : A) : A :=
  let P₂ := 9 * (9 * (base + Q) + 13) + 5
  2 * affineAmbientMassLog P₂ + 7 * P₂ + 1

theorem affineAmbientPrimitive_bounds {base Q inv mask : ℝ}
    {sites axes labels gridaxes outputs d period : ℕ}
    {N K coords cutoff r radius Lrows height : ℝ≥0}
    (hb : 0 ≤ base) (hQ : 0 ≤ Q)
    (hsites : (sites : ℝ) ≤ base) (haxes : (axes : ℝ) ≤ base)
    (hlabels : (labels : ℝ) ≤ Real.exp base)
    (hinv0 : 0 ≤ inv) (hinv : inv ≤ Real.exp base)
    (hmask0 : 0 ≤ mask) (hmask : mask ≤ Real.exp base)
    (hN : (N : ℝ) ≤ Real.exp base) (hK : (K : ℝ) ≤ Real.exp base)
    (hcoords : (coords : ℝ) ≤ Real.exp base) (hc : (cutoff : ℝ) ≤ Real.exp base)
    (hr : 1 ≤ r) (hradius : 1 ≤ radius)
    (hd : (d : ℝ) ≤ Real.exp base) (hperiod : (period : ℝ) ≤ Real.exp base)
    (hrows : (Lrows : ℝ) ≤ Real.exp base)
    (hgaxes : (gridaxes : ℝ) ≤ base) (houtputs : (outputs : ℝ) ≤ base)
    (hheight : (height : ℝ) ≤ Real.exp base) :
    let mass := Real.toNNReal ((2 : ℝ) ^ sites * inv * ((labels : ℝ) ^ sites * mask *
      Real.exp ((sites * axes : ℕ) * (4 * Q + 8) + Q)))
    let L : ℝ≥0 := ⟨Real.exp (axes + 6 * Q + 12), Real.exp_nonneg _⟩ + axes * cutoff / (2 * radius)
    let coord := K * coords
    let Lsite := (axes * cutoff / (2 * r)) * coord * d +
      max (L * coord * period) (4 * period) * (d / period : ℕ)
    let Lgrid := (gridaxes * (outputs * (2 * height ^ 2))) * coords
    let T := affineAmbientPrimitiveBudget base Q
    ((N * mass : ℝ≥0) : ℝ) ≤ Real.exp T ∧
      ((N * (mass * (Lgrid * d) + mass * (sites * (Lsite * Lrows))) : ℝ≥0) : ℝ) ≤ Real.exp T := by
  intro mass L coord Lsite Lgrid T
  let P := base + Q
  let P₁ := 9 * P + 13
  let P₂ := 9 * P₁ + 5
  have hP : 0 ≤ P := add_nonneg hb hQ
  have hbP : base ≤ P := le_add_of_nonneg_right hQ
  have hQP : Q ≤ P := le_add_of_nonneg_left hb
  have hP₁ : 0 ≤ P₁ := by dsimp [P₁]; positivity
  have hP₂ : 0 ≤ P₂ := by dsimp [P₂]; positivity
  have hPP₁ : P ≤ P₁ := by dsimp [P₁]; linarith
  have hP₁P₂ : P₁ ≤ P₂ := by dsimp [P₂]; linarith
  have hbP₂ := hbP.trans (hPP₁.trans hP₁P₂)
  have hexp : Real.exp base ≤ Real.exp P₂ := Real.exp_le_exp.mpr hbP₂
  have hbaseE : base ≤ Real.exp base := by linarith [Real.add_one_le_exp base]
  have hL : (L : ℝ) ≤ Real.exp P₁ := by
    have hden : (1 : ℝ) ≤ 2 * (radius : ℝ) := by exact_mod_cast (by linarith : (1 : ℝ≥0) ≤ 2 * radius)
    have hcut : ((axes * cutoff / (2 * radius) : ℝ≥0) : ℝ) ≤ Real.exp (2 * P) := by
      simp only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat]
      apply (div_le_self (by positivity) hden).trans
      calc
        _ ≤ Real.exp P * Real.exp P := mul_le_mul
          ((haxes.trans hbaseE).trans (Real.exp_le_exp.mpr hbP))
          (hc.trans (Real.exp_le_exp.mpr hbP)) cutoff.coe_nonneg (Real.exp_nonneg _)
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    have hraw : Real.exp (axes + 6 * Q + 12) ≤ Real.exp (7 * P + 12) :=
      Real.exp_le_exp.mpr (by linarith)
    change Real.exp (axes + 6 * Q + 12) + _ ≤ _
    exact (add_le_exp_add_one (by positivity) (by positivity) hraw hcut).trans_eq
      (congrArg Real.exp (by dsimp [P₁]; ring))
  have hcoord : (coord : ℝ) ≤ Real.exp P₁ := by
    change (K : ℝ) * coords ≤ _
    calc
      _ ≤ Real.exp base * Real.exp base := mul_le_mul hK hcoords coords.coe_nonneg (Real.exp_nonneg _)
      _ = Real.exp (2 * base) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by dsimp [P₁, P]; linarith)
  have hrInv : (((2 * r)⁻¹ : ℝ≥0) : ℝ) ≤ Real.exp P₁ := by
    have hden : (1 : ℝ≥0) ≤ 2 * r := by linarith
    have hh : (2 * r)⁻¹ ≤ (1 : ℝ≥0) := inv_le_one_of_one_le₀ hden
    exact (NNReal.coe_le_coe.mpr hh).trans (Real.one_le_exp hP₁)
  have hbase₁ : Real.exp base ≤ Real.exp P₁ := Real.exp_le_exp.mpr (hbP.trans hPP₁)
  have hsite : (Lsite : ℝ) ≤ Real.exp P₂ :=
    affineAmbientSiteLip_le_exp hP₁ ((haxes.trans hbaseE).trans hbase₁)
      (hc.trans hbase₁) hrInv hcoord hL (hd.trans hbase₁) (hperiod.trans hbase₁)
  have hgrid : (Lgrid : ℝ) ≤ Real.exp P₂ := by
    apply (affineAmbientGridLip_le_exp (axes := (gridaxes : ℝ≥0)) (outputs := (outputs : ℝ≥0)) hb (hgaxes.trans hbaseE) (houtputs.trans hbaseE) hheight hcoords).trans
    exact Real.exp_le_exp.mpr (by dsimp [P₂, P₁, P]; linarith)
  have hm : (mass : ℝ) ≤ Real.exp (affineAmbientMassLog P₂) :=
    affineAmbientMass_le_exp hP₂ hQ (hQP.trans (hPP₁.trans hP₁P₂))
      (hsites.trans hbP₂) (haxes.trans hbP₂) (hlabels.trans hexp)
      hinv0 (hinv.trans hexp) hmask0 (hmask.trans hexp)
  have hbound := affineAmbientLift_le_exp (d := (d : ℝ≥0)) (sites := (sites : ℝ≥0)) hP₂ (hN.trans hexp) hm hgrid (hd.trans hexp)
    ((hsites.trans hbaseE).trans hexp) hsite (hrows.trans hexp)
  refine ⟨hbound.1.trans (Real.exp_le_exp.mpr ?_), hbound.2⟩
  change affineAmbientMassLog P₂ + P₂ ≤ 2 * affineAmbientMassLog P₂ + 7 * P₂ + 1
  linarith [affineAmbientMassLog_nonneg hP₂]

theorem exists_affineAmbientPrimitiveSamplingThreshold_bound (K : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ base Q : ℝ, 0 ≤ base → 0 ≤ Q →
      (ambientL1SamplingBudget (affineAmbientPrimitiveBudget base Q) + K) ^ K ≤
        (base + Q + A) ^ A := by
  let poly : Polynomial ℕ :=
    (ambientL1SamplingBudget (affineAmbientPrimitiveBudget Polynomial.X 0) + Polynomial.C K) ^ K
  obtain ⟨A, hA, hb⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨A, hA, ?_⟩
  intro base Q hbase hQ
  simpa [poly, ambientL1SamplingBudget, ambientL1FourierInput, affineAmbientPrimitiveBudget,
    affineAmbientMassLog, Polynomial.eval₂_pow] using hb (base + Q) (add_nonneg hbase hQ)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedCoefficientIntegerMarginal
noncomputable section
namespace OAI

section

namespace Erdos3
open MeasureTheory

theorem mixedScalarArrayLaw_integer_marginal {I Z Q : Type*}
    [Fintype I] [Fintype Z] [Fintype Q]
    (c w : I → Q → ℝ) (hw : ∀ i q, 0 < w i q) (p : Z → Q → PMF ℤ) :
    MeasurePreserving Prod.snd (mixedScalarArrayLaw c w p)
      (Measure.pi (fun z => Measure.pi (fun q => (p z q).toMeasure))) := by
  let : ∀ i q, IsProbabilityMeasure (affineCoefficientMeasure (c i q) (w i q)) :=
    fun i q => affineCoefficientMeasure_probability _ (hw i q)
  exact measurePreserving_snd

theorem pmf_bind_pair_toMeasure {X Y : Type*} [Countable X] [Countable Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (p : PMF X) (q : PMF Y) :
    (p.bind (fun x => q.map (fun y => (x, y)))).toMeasure = p.toMeasure.prod q.toMeasure := by
  apply Measure.ext_of_singleton
  rintro ⟨x, y⟩
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), pmf_bind_pair_apply,
    ← Set.singleton_prod_singleton, Measure.prod_prod]
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

namespace VectorPolynomial
open Module Submodule
open scoped BigOperators Classical

abbrev CoefficientIntegerScalarIndex (K : Type*) {m : ℕ} (n : Fin m → ℕ) :=
  Σ j : Fin m, BoundedCoefficientExponent K (j.val + 1) × Fin (n j)

def coefficientIntegerScalars {K : Type*} {m : ℕ} {I : Fin m → Type*} {n : Fin m → ℕ}
    (a : CoefficientSamplerArrays (K := K) I n) (q : CoefficientIntegerScalarIndex K n) : ℤ :=
  (a q.1).2 q.2.2 q.2.1

theorem coefficientIntegerScalars_measurable {K : Type*} {m : ℕ}
    {I : Fin m → Type*} {n : Fin m → ℕ} :
    Measurable (coefficientIntegerScalars (K := K) (I := I) (n := n)) := by
  apply Measurable.of_eval
  intro q
  exact (measurable_pi_apply q.2.1).comp
    ((measurable_pi_apply q.2.2).comp (measurable_snd.comp (measurable_pi_apply q.1)))

theorem coefficientIntegerScalars_measurePreserving {K : Type*} [Fintype K] {m : ℕ}
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (c w : ∀ j : Fin m, I j → BoundedCoefficientExponent K (j.val + 1) → ℝ)
    (hw : ∀ j i q, 0 < w j i q)
    (p : ∀ j : Fin m, Fin (n j) → BoundedCoefficientExponent K (j.val + 1) → PMF ℤ) :
    MeasurePreserving coefficientIntegerScalars
      (Measure.pi (fun j => mixedScalarArrayLaw (c j) (w j) (p j)))
      (Measure.pi (fun q : CoefficientIntegerScalarIndex K n => (p q.1 q.2.2 q.2.1).toMeasure)) := by
  let μ := fun q : CoefficientIntegerScalarIndex K n => (p q.1 q.2.2 q.2.1).toMeasure
  have hrow (j : Fin m) : MeasurePreserving
      (fun a : (I j → BoundedCoefficientExponent K (j.val + 1) → ℝ) ×
        (Fin (n j) → BoundedCoefficientExponent K (j.val + 1) → ℤ) =>
          fun q : BoundedCoefficientExponent K (j.val + 1) × Fin (n j) => a.2 q.2 q.1)
      (mixedScalarArrayLaw (c j) (w j) (p j))
      (Measure.pi (fun q => μ ⟨j, q⟩)) := by
    exact ((finiteArray_uncurry_measurePreserving (fun q i => (p j i q).toMeasure)).comp
      (finiteArrayTranspose_measurePreserving (fun i q => (p j i q).toMeasure))).comp
        (mixedScalarArrayLaw_integer_marginal (c j) (w j) (hw j) (p j))
  have houter := measurePreserving_pi
    (fun j => mixedScalarArrayLaw (c j) (w j) (p j))
    (fun j => Measure.pi (fun q => μ ⟨j, q⟩)) hrow
  have hflat : MeasurePreserving
      (fun (x : ∀ j : Fin m, BoundedCoefficientExponent K (j.val + 1) × Fin (n j) → ℤ)
        (q : CoefficientIntegerScalarIndex K n) => x q.1 q.2)
      (Measure.pi (fun j => Measure.pi (fun q => μ ⟨j, q⟩))) (Measure.pi μ) :=
    ⟨Measurable.of_eval (fun q => (measurable_pi_apply q.2).comp (measurable_pi_apply q.1)),
      sigmaProductMeasure_flatten μ⟩
  exact hflat.comp houter

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)

noncomputable def allocatedCoefficientIntegerPMF :
    PMF (CoefficientIntegerScalarIndex (LayerSamplerVariables G I n B) n → ℤ) :=
  independentProductPMF (fun q => allocatedLayerIntegerPMFs B U b hR hσ S q.1 q.2.2 q.2.1)

theorem allocatedCoefficientSource_integer_measurePreserving :
    MeasurePreserving coefficientIntegerScalars
      (allocatedCoefficientSource B U b hR hσ S)
      (allocatedCoefficientIntegerPMF B U b hR hσ S).toMeasure := by
  simpa only [allocatedCoefficientSource, allocatedCoefficientIntegerPMF,
    independentProductPMF, Measure.toPMF_toMeasure] using
    coefficientIntegerScalars_measurePreserving
      (allocatedLayerCenters B U b S) (allocatedLayerWidths B U b S)
      (allocatedLayerWidths_pos B U b hR hσ S) (allocatedLayerIntegerPMFs B U b hR hσ S)

theorem allocatedCoefficientSource_integer_map :
    (allocatedCoefficientSource B U b hR hσ S).map coefficientIntegerScalars =
      (allocatedCoefficientIntegerPMF B U b hR hσ S).toMeasure :=
  (allocatedCoefficientSource_integer_measurePreserving B U b hR hσ S).map_eq

theorem allocatedCoefficientSource_integer_prod_measurePreserving
    {Deck : Type*} [Countable Deck] [MeasurableSpace Deck] [MeasurableSingletonClass Deck]
    (q : PMF Deck) :
    MeasurePreserving (Prod.map coefficientIntegerScalars id)
      ((allocatedCoefficientSource B U b hR hσ S).prod q.toMeasure)
      ((allocatedCoefficientIntegerPMF B U b hR hσ S).bind
        (fun a => q.map (fun deck => (a, deck)))).toMeasure := by
  let : IsProbabilityMeasure (allocatedCoefficientSource B U b hR hσ S) :=
    allocatedCoefficientSource_probability B U b hR hσ S
  rw [pmf_bind_pair_toMeasure]
  exact (allocatedCoefficientSource_integer_measurePreserving B U b hR hσ S).prod
    (MeasurePreserving.id q.toMeasure)

theorem allocatedCoefficientSource_integer_prod_integral
    {Deck : Type*} [Countable Deck] [MeasurableSpace Deck] [MeasurableSingletonClass Deck]
    (q : PMF Deck)
    (f : (CoefficientIntegerScalarIndex (LayerSamplerVariables G I n B) n → ℤ) → Deck → ℂ) :
    (∫ a, f (coefficientIntegerScalars a.1) a.2
      ∂(allocatedCoefficientSource B U b hR hσ S).prod q.toMeasure) =
    ∫ a, f a.1 a.2 ∂((allocatedCoefficientIntegerPMF B U b hR hσ S).bind
      (fun a => q.map (fun deck => (a, deck)))).toMeasure := by
  have hp := allocatedCoefficientSource_integer_prod_measurePreserving B U b hR hσ S q
  rw [← hp.map_eq]
  exact (integral_map_of_stronglyMeasurable hp.measurable
    (measurable_of_countable (fun a => f a.1 a.2)).stronglyMeasurable).symm

theorem allocatedCoefficientSource_integer_prod_complexMean
    {Deck : Type*} [Countable Deck] [MeasurableSpace Deck] [MeasurableSingletonClass Deck]
    (q : PMF Deck)
    (f : (CoefficientIntegerScalarIndex (LayerSamplerVariables G I n B) n → ℤ) → Deck → ℂ)
    {C : ℝ} (hf : ∀ a deck, ‖f a deck‖ ≤ C) :
    (∫ a, f (coefficientIntegerScalars a.1) a.2
      ∂(allocatedCoefficientSource B U b hR hσ S).prod q.toMeasure) =
      ∑' a : (CoefficientIntegerScalarIndex (LayerSamplerVariables G I n B) n → ℤ) × Deck,
        (((allocatedCoefficientIntegerPMF B U b hR hσ S a.1).toReal * (q a.2).toReal : ℝ) : ℂ) *
          f a.1 a.2 := by
  rw [allocatedCoefficientSource_integer_prod_integral]
  let p := (allocatedCoefficientIntegerPMF B U b hR hσ S).bind
    (fun a => q.map (fun deck => (a, deck)))
  have hi : Integrable (fun a => f a.1 a.2) p.toMeasure :=
    pmf_integrable_of_norm_le p (fun a => f a.1 a.2) (fun a => hf a.1 a.2)
  simpa only [p, pmf_bind_pair_apply, ENNReal.toReal_mul, Complex.real_smul] using
    PMF.integral_eq_tsum p (fun a => f a.1 a.2) hi

theorem allocatedCoefficientSource_integer_prod_eventProbability
    {Deck : Type*} [Countable Deck] [MeasurableSpace Deck] [MeasurableSingletonClass Deck]
    (q : PMF Deck)
    (E : (CoefficientIntegerScalarIndex (LayerSamplerVariables G I n B) n → ℤ) → Deck → Prop) :
    (((allocatedCoefficientSource B U b hR hσ S).prod q.toMeasure)
      {a | E (coefficientIntegerScalars a.1) a.2}).toReal =
      (((allocatedCoefficientIntegerPMF B U b hR hσ S).bind
        (fun a => q.map (fun deck => decide (E a deck)))) true).toReal := by
  let p := (allocatedCoefficientIntegerPMF B U b hR hσ S).bind
    (fun a => q.map (fun deck => (a, deck)))
  let obs := fun a : (CoefficientIntegerScalarIndex (LayerSamplerVariables G I n B) n → ℤ) × Deck =>
    decide (E a.1 a.2)
  have hp := allocatedCoefficientSource_integer_prod_measurePreserving B U b hR hσ S q
  have hset :
      ((allocatedCoefficientSource B U b hR hσ S).prod q.toMeasure)
        {a | E (coefficientIntegerScalars a.1) a.2} = p.toMeasure {a | E a.1 a.2} := by
    rw [← hp.map_eq, Measure.map_apply hp.measurable (Set.to_countable _).measurableSet]
    rfl
  have hobs : (p.map obs) true = p.toMeasure {a | E a.1 a.2} := by
    rw [← PMF.toMeasure_apply_singleton _ true (measurableSet_singleton _),
      ← PMF.toMeasure_map _ _ (measurable_of_countable _),
      Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    congr 1
    ext a
    simp [obs]
  rw [hset, ← hobs]
  congr 1
  simp only [p, PMF.map_bind, PMF.map_comp, obs, Function.comp_def]

theorem allocatedCoefficientSource_integer_prod_indicator
    {Deck : Type*} [Countable Deck] [MeasurableSpace Deck] [MeasurableSingletonClass Deck]
    (q : PMF Deck)
    (E : (CoefficientIntegerScalarIndex (LayerSamplerVariables G I n B) n → ℤ) → Deck → Prop) :
    (∫ a, (if E (coefficientIntegerScalars a.1) a.2 then (1 : ℝ) else 0)
      ∂(allocatedCoefficientSource B U b hR hσ S).prod q.toMeasure) =
      (((allocatedCoefficientIntegerPMF B U b hR hσ S).bind
        (fun a => q.map (fun deck => decide (E a deck)))) true).toReal := by
  have hp := allocatedCoefficientSource_integer_prod_measurePreserving B U b hR hσ S q
  have hs : MeasurableSet
      {a : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n × Deck |
        E (coefficientIntegerScalars a.1) a.2} :=
    (Set.to_countable {a : (CoefficientIntegerScalarIndex (LayerSamplerVariables G I n B) n → ℤ) × Deck |
      E a.1 a.2}).measurableSet.preimage hp.measurable
  calc
    _ = (((allocatedCoefficientSource B U b hR hσ S).prod q.toMeasure)
        {a | E (coefficientIntegerScalars a.1) a.2}).toReal := by
      simpa only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply, Measure.real] using
        integral_indicator_one (μ := (allocatedCoefficientSource B U b hR hσ S).prod q.toMeasure) hs
    _ = _ := allocatedCoefficientSource_integer_prod_eventProbability B U b hR hσ S q E

end VectorPolynomial
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.CertifiedChartBasisBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module

private theorem certifiedChartMatrix_budget {ι κ : Type*}
    [Fintype ι] [Fintype κ] (matrix : Matrix ι κ ℚ)
    {p : ℝ} (hp : 0 ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hheight : ∀ i j, rationalLogHeight (matrix i j) ≤ ((p + 2) ^ 2 + 2) ^ 63) :
    (∀ i j, |(matrix i j : ℝ)| ≤ Real.exp (((p + 2) ^ 2 + 2) ^ 63)) ∧
    0 < matrixDenominator matrix ∧
    (matrixDenominator matrix : ℝ) ≤ Real.exp ((p + 2) ^ 254) ∧
    ∀ i j, ∃ z : ℤ, (z : ℝ) = (matrixDenominator matrix : ℝ) * (matrix i j : ℝ) := by
  have hcost : ((p + 2) ^ 2 + 2) ^ 63 ≤ (p + 2) ^ 252 := by
    simpa using shifted_power_budget_le hp 2 63
  refine ⟨fun i j => (rational_abs_real_le_numerator (matrix i j)).trans
    ((rationalLogHeight_le_iff _ _).mp (hheight i j)).1,
    matrixDenominator_pos matrix, ?_, ?_⟩
  · apply matrixDenominator_le_exp_power matrix hp 252 hι hκ
    intro i j
    exact ((rationalLogHeight_le_iff _ _).mp (hheight i j)).2.trans
      (Real.exp_le_exp.mpr hcost)
  · intro i j
    obtain ⟨z, hz⟩ := matrixDenominator_mul_entry_real_integral matrix i j
    exact ⟨z, hz.symm⟩

theorem RationalTaggedConstraintCertificate.exists_certified_chart_basis_budget
    {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)] {X : Type*}
    {K : Set ((X ⊕ (Σ j, J j)) → ℝ)} {p : ℝ} {Cblocks : ℕ}
    (hcert : RationalTaggedConstraintCertificate J Set.univ K p Cblocks)
    (hp : 0 ≤ p) (hdim : (Fintype.card (Σ j, J j) : ℝ) ≤ p)
    (hblocks : (Cblocks : ℝ) ≤ p) :
    ∃ (n : Fin m → ℕ) (Ktag : Submodule ℝ ((Σ j, J j) → ℝ))
      (b : Basis (Σ j, Fin (n j)) ℝ Ktag)
      (matrix : (Σ j, Fin (n j)) → (Σ j, J j) → ℚ) (d : ℕ),
      (∀ j, n j ≤ Fintype.card (J j)) ∧
      Fintype.card (Σ j, Fin (n j)) ≤ Fintype.card (Σ j, J j) ∧
      (∀ a x, (b a : (Σ j, J j) → ℝ) x = (matrix a x : ℝ)) ∧
      (∀ a x, x.1 ≠ a.1 → matrix a x = 0) ∧
      (∀ a x, rationalLogHeight (matrix a x) ≤ ((p + 2) ^ 2 + 2) ^ 63) ∧
      (∀ a x, RationalHeightLE (matrix a x) ⌈Real.exp (((p + 2) ^ 2 + 2) ^ 63)⌉₊) ∧
      (∀ a x, |(b a : (Σ j, J j) → ℝ) x| ≤ Real.exp (((p + 2) ^ 2 + 2) ^ 63)) ∧
      d = matrixDenominator matrix ∧ 0 < d ∧
      (d : ℝ) ≤ Real.exp ((p + 2) ^ 254) ∧
      (∀ a x, ∃ z : ℤ, (z : ℝ) = (d : ℝ) * (b a : (Σ j, J j) → ℝ) x) ∧
      K = {point | (fun x => point (Sum.inr x)) ∈ Ktag} ∧
      ∀ (U : ∀ j, Submodule ℝ (J j → ℝ)),
        (∀ point, (∀ j, (fun i => point (Sum.inr ⟨j, i⟩)) ∈ U j) → point ∈ K) →
        ∀ v : (Σ j, J j) → ℝ, (∀ j, (fun i => v ⟨j, i⟩) ∈ U j) → v ∈ Ktag := by
  classical
  have hdimTag (j : Fin m) : (Fintype.card (J j) : ℝ) ≤ p := by
    have hcard : Fintype.card (J j) ≤ Fintype.card (Σ j, J j) :=
      Fintype.card_le_of_injective (fun i => (⟨j, i⟩ : Σ j, J j)) sigma_mk_injective
    exact (Nat.cast_le.mpr hcard).trans hdim
  obtain ⟨n, Ktag, b, matrix, hn, hentry, hofftag, hheight, hK, hret⟩ :=
    hcert.exists_bounded_chart_tag_basis hp hdimTag hblocks
  have hcard : Fintype.card (Σ j, Fin (n j)) ≤ Fintype.card (Σ j, J j) := by
    simp only [Fintype.card_sigma, Fintype.card_fin]
    exact Finset.sum_le_sum (fun j _ => hn j)
  obtain ⟨habs, hdpos, hdbound, hgrid⟩ := certifiedChartMatrix_budget matrix hp
    ((Nat.cast_le.mpr hcard).trans hdim) hdim hheight
  refine ⟨n, Ktag, b, matrix, matrixDenominator matrix, hn, hcard, hentry,
    hofftag, hheight, fun a x => rationalHeightLE_ceil_exp (hheight a x),
    ?_, rfl, hdpos, hdbound, ?_, hK, hret⟩
  · intro a x
    rw [hentry]
    exact habs a x
  · intro a x
    rw [hentry]
    exact hgrid a x

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.PreparedBadProductSpatialBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

theorem exists_preparedBadProductSpatialBudget (m A : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ B : ℝ, 0 ≤ B →
      let P := (B + A) ^ A
      let Ps := (B + C) ^ C
      let Q := allocatedFourierLogBudget m P
      P ≤ Ps ∧ 2 * P + 7 * B + 24 ≤ Ps ∧
        allocatedMaskedFourierBudget m P ≤ Ps ∧
        (4 * Q + 2) ^ 4 ≤ Ps ∧ 4 * Q * (4 * Q + 2) ^ 4 + Q ≤ Ps := by
  obtain ⟨a, _, ha⟩ := exists_allocatedMaskedFourierBudget_bound m 2
  let p : Polynomial ℕ := (Polynomial.X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget
    (2 * p + 7 * Polynomial.X + 24 + (p + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro B hB P Ps Q
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hF : 0 ≤ (P + a) ^ a := by positivity
  have htotal : 2 * P + 7 * B + 24 + (P + a) ^ a ≤ Ps := by
    simpa [p, P, Ps, Polynomial.eval₂_pow] using hbound B hB
  have hmask : allocatedMaskedFourierBudget m P ≤ Ps :=
    (ha P hP).1.trans (by linarith)
  have hcomponents := allocatedMaskedFourierBudget_bounds m hP
  exact ⟨by linarith, by linarith, hmask,
    hcomponents.2.2.1.trans hmask, hcomponents.2.2.2.trans hmask⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.WeightedCoefficientDensityApproximation
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical

theorem selectedResidueSmoothPMF_weighted_coefficient_density
    {I K L F : Type*} [Fintype I] [Fintype K] [Fintype L] [Fintype F]
    {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [MeasurableSpace (CoefficientTorus (K := K) U)]
    [BorelSpace (CoefficientTorus (K := K) U)]
    (μ : Measure (CoefficientTorus (K := K) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ) (c : F → ℂ)
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern L I modulus))
    (V : L × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x)
    (sample : (L × I → ℤ) → CoefficientTorus (K := K) U)
    (w : (L × I → ℤ) → ℂ)
    (hw : ∀ x ∈ rectangularWeightIndices 0 V 1, ‖w x‖ ≤ 1)
    (D : CoefficientTorus (K := K) U → ℝ) (hD : Integrable D μ)
    (hDmass : (∫ x, D x ∂μ) = 1)
    {η ε : ℝ} (hη : 0 ≤ η)
    (happrox : ∀ x, ‖(D x : ℂ) - coefficientTorusFourierSum U frequency c x‖ ≤ η)
    (hfourier : ‖(∑' z, ((selectedResidueSmoothPMF modulus G V hV hZ z).toReal : ℂ) *
        (w z * coefficientTorusFourierSum U frequency c (sample z))) -
      (∑' z, ((selectedResidueSmoothPMF modulus G V hV hZ z).toReal : ℂ) * w z) *
        (∑ a, if affineCoefficientModeTrivial U (frequency a) then c a else 0)‖ ≤ ε) :
    ‖(∑' z, ((selectedResidueSmoothPMF modulus G V hV hZ z).toReal : ℂ) *
        (w z * (D (sample z) : ℂ))) -
      ∑' z, ((selectedResidueSmoothPMF modulus G V hV hZ z).toReal : ℂ) * w z‖ ≤
        2 * η + ε := by
  classical
  have hmass := probability_integral_approximation μ
    (coefficientTorusFourierSum U frequency c) (fun x => (D x : ℂ))
    (coefficientTorusFourierSum_integrable U frequency c μ) hD.ofReal
    (fun x => by simpa only [norm_sub_rev] using happrox x)
  rw [coefficientTorusFourierSum_integral, integral_complex_ofReal, hDmass,
    Complex.ofReal_one] at hmass
  have h := selectedResidueSmoothPMF_projection_approximation modulus G V hV hZ
    w (fun z => (D (sample z) : ℂ))
    (fun z => coefficientTorusFourierSum U frequency c (sample z))
    (fun _ => ∑ a, if affineCoefficientModeTrivial U (frequency a) then c a else 0)
    (fun _ => 1) hη hw (fun z _ => happrox (sample z)) (fun _ _ => hmass)
    (by simpa only [← mul_assoc, tsum_mul_right] using hfourier)
  simpa only [mul_one] using h

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AffineCoefficientAmplitudeDensityTest
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

theorem exists_affine_coefficient_amplitude_density_test (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] {F : Type*} [Fintype F]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card I : ℝ) ≤ P)
    (_hd : (Fintype.card (Option K × I) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    {C : ℝ} (_hC : 0 ≤ C) (_hCP : C ≤ Real.exp P)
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
    (H : I → ℝ) (_hsize : ∀ k, Real.exp ((P + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (G : Finset (ColumnResiduePattern (Option K) I stride)) (_hG : G.Nonempty)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z) (_hwidth : ∀ z, ρ * H z.2 ≤ V z)
    (amplitude : (Option K × I → ℝ) → ℂ) (_hamp : ∀ x, ‖amplitude x‖ ≤ 1)
    {Lip : ℝ≥0} (_hLip : LipschitzWith Lip amplitude) (_hLipP : (Lip : ℝ) ≤ Real.exp P)
    (D : CoefficientTorus (K := K) U → ℝ) (_hD : Integrable D μ)
    (_hDmass : (∫ x, D x ∂μ) = 1)
    {η : ℝ} (_hη : 0 ≤ η)
    (_happrox : ∀ x, ‖(D x : ℂ) - coefficientTorusFourierSum U frequency c x‖ ≤ η),
    ∃ hZ : 0 < ∑' x, selectedResidueSmoothWeight stride G V x,
    ‖(∑' z : Option K × I → ℤ, ((selectedResidueSmoothPMF stride G V hV hZ z).toReal : ℂ) *
        (amplitude (fun t => (z t : ℝ) / V t) *
          (D (affineSampleCoefficientTorus U p _hm (fun k j => (z (k, j) : ℝ))) : ℂ))) -
      ∑' z : Option K × I → ℤ, ((selectedResidueSmoothPMF stride G V hV hZ z).toReal : ℂ) *
        amplitude (fun t => (z t : ℝ) / V t)‖ ≤ 2 * η + ε := by
  obtain ⟨A, hA, hnormalization⟩ := exists_affine_coefficient_amplitude_fourier_normalization m
  refine ⟨A, hA, ?_⟩
  intro I K _ _ _ J _ F _ P hP hn hd U _ _ μ _ _ C hC hCP frequency hbound c B hB hBP hcoefficients
    p hp hm stride hs R S ρ ε hS hSP hρ hε hρP hεP hstride H hsize hrank hR G hG V hV hwidth
    amplitude hamp Lip hLip hLipP D hD hDmass η hη happrox
  obtain ⟨hZ, hfourier⟩ := hnormalization hP hn hd U hC hCP frequency hbound c hB hBP hcoefficients
    p hp hm stride hs hS hSP hρ hε hρP hεP hstride H hsize hrank hR G hG V hV hwidth
    amplitude hamp hLip hLipP
  refine ⟨hZ, ?_⟩
  apply selectedResidueSmoothPMF_weighted_coefficient_density U μ frequency c stride G V hV hZ
    (fun z => affineSampleCoefficientTorus U p hm (fun k j => (z (k, j) : ℝ)))
    (fun z => amplitude (fun t => (z t : ℝ) / V t)) (fun z _ => hamp _) D hD hDmass hη happrox
  simpa only [coefficientTorusFourierSum, coefficientTorusCharacter_sample U _ p hp hm] using hfourier

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.LayerSamplerIntegerBox
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)

noncomputable def layerSamplerIntegerBox : Finset (LayerSamplerVariables G I n B → ℤ) :=
  integerBox (layerSamplerSides B U b R S.value)

theorem layerSamplerIntegerBox_nonempty : (layerSamplerIntegerBox B U b S).Nonempty := by
  refine ⟨0, (mem_integerBox _ _).mpr ?_⟩
  intro v
  change 0 ≤ (0 : ℤ) ∧ (0 : ℤ) < layerSamplerSides B U b R S.value v
  exact ⟨le_rfl, by exact_mod_cast layerSamplerSides_pos B U b R S.positive v⟩

theorem layerSamplerIntegerBox_abs_bound {x : LayerSamplerVariables G I n B → ℤ}
    (hx : x ∈ layerSamplerIntegerBox B U b S) (v : LayerSamplerVariables G I n B) :
    |(x v : ℝ)| ≤ layerSamplerBox B U b S v := by
  have h := (mem_integerBox _ _).mp hx v
  have h0 : (0 : ℝ) ≤ x v := by exact_mod_cast h.1
  rw [abs_of_nonneg h0]
  change (x v : ℝ) ≤ (layerSamplerSides B U b R S.value v : ℝ)
  exact_mod_cast h.2.le

theorem layerSamplerIntegerBox_root_bound {M : ℝ} (hM : (S.value : ℝ) ≤ M)
    {x : LayerSamplerVariables G I n B → ℤ} (hx : x ∈ layerSamplerIntegerBox B U b S)
    (v : LayerSamplerVariables G I n B) : |(x v : ℝ)| ≤ M :=
  (layerSamplerIntegerBox_abs_bound B U b S hx v).trans ((layerSamplerBox_le B U b S v).trans hM)

theorem layerSamplerSides_free (g : G) :
    layerSamplerSides B U b R S.value (.inl g) = S.value := rfl

theorem layerSamplerSides_attains_scale [Nonempty G] :
    ∃ v : LayerSamplerVariables G I n B, layerSamplerSides B U b R S.value v = S.value :=
  ⟨.inl (Classical.choice inferInstance), rfl⟩

end Erdos3.VectorPolynomial

end

end OAI
end

