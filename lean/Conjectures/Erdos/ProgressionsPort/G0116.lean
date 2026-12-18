import Conjectures.Erdos.ProgressionsPort.G0111
import Conjectures.Erdos.ProgressionsPort.G0112

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.AntisymmetricPairVerticalModel
noncomputable section
namespace OAI

section

namespace Erdos3

open RationalFilteredNilmanifold

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

theorem exists_antisymmetric_pair_outer_control :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q r : ℝ}
      {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p}
      {N : ℕ} [NeZero N] {i j : Fin W.outputDim}
      {V : NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 q
        Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => W.antisymmetricKernel i j ((z 0).val : ℤ) ((z 1).val : ℤ))}
      (R : NativePolynomialOrbitFactors (pi V.antisymmetricPairModels)
        V.antisymmetricPairPolynomial (piFrequency V.antisymmetricPairFrequencies)
        (fun _ : Fin 2 => (N : ℝ)) r), 0 ≤ r →
      R.HasOuterValueControl ((p + q + r + C) ^ C) := by
  obtain ⟨a, _, hcontrol⟩ := exists_native_orbit_outer_control 2 2
  let X : Polynomial ℕ := Polynomial.X
  let B := X + (X + (X + 2) ^ 2 + 3) + 4
  let T := (B + 2) ^ 2 + B + (B + (B ^ 2 + B + 3) ^ 2) + B ^ 2 + 4 + X + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((T + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro p q r W N _ i j V R hr
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hq : 0 ≤ q := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  let u := p + q + r
  let b := u + raisedNiltestBudget u + 4
  let t := productNiltestBudget b + u + 2
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hpqu : p + q ≤ u := le_add_of_nonneg_right hr
  have hb : 0 ≤ b := by dsimp [b, raisedNiltestBudget]; positivity
  have hprod : 0 ≤ productNiltestBudget b := by
    unfold productNiltestBudget productObservableLipBudget
    positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hrt : r ≤ t := by dsimp [t, u]; linarith
  have hBt : antisymmetricPairBudget p q ≤ b := by
    dsimp [antisymmetricPairBudget, b, raisedNiltestBudget]
    gcongr
  have hB0 : 0 ≤ antisymmetricPairBudget p q :=
    (by norm_num : (0 : ℝ) ≤ 4).trans V.antisymmetricPairBudget_four_le
  have hprodmono : productNiltestBudget (antisymmetricPairBudget p q) ≤ productNiltestBudget b := by
    unfold productNiltestBudget productObservableLipBudget
    gcongr
  have htest : productNiltestBudget (antisymmetricPairBudget p q) ≤ t :=
    hprodmono.trans (by dsimp [t]; linarith)
  let D := pi V.antisymmetricPairModels
  have hD : D.GeometryComplexityLE t := by
    apply (pi_geometry V.antisymmetricPairModels hB0
      (by simpa using (show (3 : ℝ) ≤ antisymmetricPairBudget p q from
        (by norm_num : (3 : ℝ) ≤ 4).trans V.antisymmetricPairBudget_four_le))
      (fun k => (V.antisymmetricPairTests_complexity k).1)).mono D
    exact (productNiltestBudget_geometry hB0).trans htest
  have hcost : (t + a) ^ a ≤ (p + q + r + C) ^ C := by
    simpa [X, B, T, t, b, u, raisedNiltestBudget, productNiltestBudget,
      productObservableLipBudget, Polynomial.eval₂_pow] using hbudget u hu
  have hN : ∀ _k : Fin 2, (0 : ℝ) < N := fun _ => Nat.cast_pos.mpr (NeZero.pos N)
  have hout : R.HasOuterValueControl ((t + a) ^ a) :=
    hcontrol (R.mono hrt hN) ht hD hN (by simp)
  exact R.hasOuterValueControl_mono hout hcost

end Erdos3

end

section

namespace Erdos3

open RationalFilteredNilmanifold VectorPolynomial
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

variable {p q r : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p} {i j : Fin W.outputDim}
  {V : NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 q
    Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.antisymmetricKernel i j ((z 0).val : ℤ) ((z 1).val : ℤ))}

theorem NativeSampleCorrelation.antisymmetricPairPolynomialMap_coefficient
    (V : NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 q
      Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
      (fun z => W.antisymmetricKernel i j ((z 0).val : ℤ) ((z 1).val : ℤ)))
    (k : Fin 2) (g : ((pi V.antisymmetricPairModels).filtration.realification.adaptedPolynomialFiltration
      (fun _ : Fin 2 => 1)).Group) (α : (Fin 2) →₀ ℕ) :
    coefficients ((V.antisymmetricPairPolynomialMap k g).coord :
      VectorPolynomial (Fin 2) ℚ (ℝ ⊗[ℚ] W.L)) α =
    realificationLieHom (V.antisymmetricPairProjection k)
      (coefficients (g.coord : VectorPolynomial (Fin 2) ℚ (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)) α) := by
  rw [V.antisymmetricPairPolynomialMap_log, coefficients_map]
  rfl

namespace NativePolynomialOrbitFactors

variable (R : NativePolynomialOrbitFactors (pi V.antisymmetricPairModels)
  V.antisymmetricPairPolynomial (piFrequency V.antisymmetricPairFrequencies)
  (fun _ : Fin 2 => (N : ℝ)) r)

theorem pair_projected_product (k : Fin 2) (out : Fin W.outputDim) :
    V.antisymmetricPairPolynomialMap k R.slow * V.antisymmetricPairPolynomialMap k R.middle *
      V.antisymmetricPairPolynomialMap k R.rational *
        W.model.filtration.realification.adaptedConstantGroupHom (fun _ : Fin 2 => 1)
          (productProjectionHom V.antisymmetricPairModels (some k) R.latticeConstant) =
      W.pairComponentPolynomial out k k.rev := by
  have h := congrArg (V.antisymmetricPairPolynomialMap k) R.product
  simpa only [map_mul, V.antisymmetricPairPolynomialMap_constant,
    V.antisymmetricPairPolynomialMap_eq k out] using h

theorem pair_eval_component (k : Fin 2) (out : Fin W.outputDim) (n : Fin 2 → ℤ) :
    W.eval out (correlationInput (n k) (n k.rev)) =
      (W.pairComponent out k k.rev).observable (QuotientGroup.mk
        (W.model.filtration.adaptedPolynomialRealValueHom (fun _ : Fin 2 => 1) (fun a => (n a : ℝ))
            (V.antisymmetricPairPolynomialMap k R.slow) *
          W.model.filtration.adaptedPolynomialRealValueHom (fun _ : Fin 2 => 1) (fun a => (n a : ℝ))
            (V.antisymmetricPairPolynomialMap k R.middle) *
          W.model.filtration.adaptedPolynomialRealValueHom (fun _ : Fin 2 => 1) (fun a => (n a : ℝ))
            (V.antisymmetricPairPolynomialMap k R.rational))) := by
  have h := Niltest.eval_of_lattice_factorization W.model (fun _ : Fin 2 => 1)
    (W.pairComponent out k k.rev) (V.antisymmetricPairPolynomialMap k R.slow)
    (V.antisymmetricPairPolynomialMap k R.middle) (V.antisymmetricPairPolynomialMap k R.rational)
    (productProjectionHom V.antisymmetricPairModels (some k) R.latticeConstant)
    (V.antisymmetricPairProjection_lattice k R.latticeConstant R.latticeConstant_mem)
    (R.pair_projected_product k out) n
  simpa only [W.pairComponent_eval] using h

theorem pair_projected_middle_zero (k : Fin 2) :
    coefficients ((V.antisymmetricPairPolynomialMap k R.middle).coord :
      VectorPolynomial (Fin 2) ℚ (ℝ ⊗[ℚ] W.L)) 0 = 0 := by
  rw [V.antisymmetricPairPolynomialMap_coefficient, R.middle_zero, map_zero]

theorem pair_projected_rational_zero (k : Fin 2) :
    coefficients ((V.antisymmetricPairPolynomialMap k R.rational).coord :
      VectorPolynomial (Fin 2) ℚ (ℝ ⊗[ℚ] W.L)) 0 = 0 := by
  rw [V.antisymmetricPairPolynomialMap_coefficient, R.rational_zero, map_zero]

theorem pair_projected_top_agreement (α : (Fin 2) →₀ ℕ)
    (hα : Finsupp.weight (fun _ => 1) α = ∑ k, mixedCorrelationDegree 1 k) :
    realifyFunctional W.vertical.frequency
      (coefficients ((V.antisymmetricPairPolynomialMap 0 R.middle).coord :
        VectorPolynomial (Fin 2) ℚ (ℝ ⊗[ℚ] W.L)) α) =
    realifyFunctional W.vertical.frequency
      (coefficients ((V.antisymmetricPairPolynomialMap 1 R.middle).coord :
        VectorPolynomial (Fin 2) ℚ (ℝ ⊗[ℚ] W.L)) α) := by
  simpa only [V.antisymmetricPairPolynomialMap_coefficient] using R.pair_middle_top_agreement α hα

theorem pair_projected_bracket_agreement (α β : (Fin 2) →₀ ℕ)
    (hαβ : Finsupp.weight (fun _ => 1) α + Finsupp.weight (fun _ => 1) β =
      ∑ k, mixedCorrelationDegree 1 k) :
    realifyFunctional W.vertical.frequency
      ⁅coefficients ((V.antisymmetricPairPolynomialMap 0 R.middle).coord :
          VectorPolynomial (Fin 2) ℚ (ℝ ⊗[ℚ] W.L)) α,
        coefficients ((V.antisymmetricPairPolynomialMap 0 R.middle).coord :
          VectorPolynomial (Fin 2) ℚ (ℝ ⊗[ℚ] W.L)) β⁆ =
    realifyFunctional W.vertical.frequency
      ⁅coefficients ((V.antisymmetricPairPolynomialMap 1 R.middle).coord :
          VectorPolynomial (Fin 2) ℚ (ℝ ⊗[ℚ] W.L)) α,
        coefficients ((V.antisymmetricPairPolynomialMap 1 R.middle).coord :
          VectorPolynomial (Fin 2) ℚ (ℝ ⊗[ℚ] W.L)) β⁆ := by
  simpa only [V.antisymmetricPairPolynomialMap_coefficient] using R.pair_middle_bracket_agreement α β hαβ

theorem pair_first_layer_bracket_agreement (x y : ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)
    (hx : x ∈ (pi V.antisymmetricPairModels).filtration.realGradedRefiltrationLayer R.subalgebra 1)
    (hy : y ∈ (pi V.antisymmetricPairModels).filtration.realGradedRefiltrationLayer R.subalgebra 1) :
    realifyFunctional W.vertical.frequency
      ⁅realificationLieHom (V.antisymmetricPairProjection 0) x,
        realificationLieHom (V.antisymmetricPairProjection 0) y⁆ =
    realifyFunctional W.vertical.frequency
      ⁅realificationLieHom (V.antisymmetricPairProjection 1) x,
        realificationLieHom (V.antisymmetricPairProjection 1) y⁆ := by
  have hb := (pi V.antisymmetricPairModels).filtration.realGradedRefiltrationLayer_lie_mem R.subalgebra hx hy
  have hdegree : (1 + 1 : ℕ) = ∑ k, mixedCorrelationDegree 1 k := by decide
  have h := R.pair_top_agreement ⁅x, y⁆ (by simpa only [hdegree] using hb)
  simpa only [LieHom.map_lie] using h

end NativePolynomialOrbitFactors

end Erdos3

end

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

variable {p q r : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p} {i j : Fin W.outputDim}
  {V : NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 q
    Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.antisymmetricKernel i j ((z 0).val : ℤ) ((z 1).val : ℤ))}

theorem NativeSampleCorrelation.antisymmetricPairPolynomialMap_value
    (V : NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 q
      Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
      (fun z => W.antisymmetricKernel i j ((z 0).val : ℤ) ((z 1).val : ℤ)))
    (k : Fin 2)
    (g : ((pi V.antisymmetricPairModels).filtration.realification.adaptedPolynomialFiltration
      (fun _ : Fin 2 => 1)).Group) (x : Fin 2 → ℝ) :
    W.model.filtration.adaptedPolynomialRealValueHom (fun _ : Fin 2 => 1) x
        (V.antisymmetricPairPolynomialMap k g) =
      productProjectionHom V.antisymmetricPairModels (some k)
        ((pi V.antisymmetricPairModels).filtration.adaptedPolynomialRealValueHom
          (fun _ : Fin 2 => 1) x g) :=
  (pi V.antisymmetricPairModels).filtration.realPolynomialGroupMap_value W.model.filtration
    (V.antisymmetricPairProjection k) (V.antisymmetricPairProjection_layers k)
    (fun _ : Fin 2 => 1) g x

namespace NativePolynomialOrbitFactors

variable (R : NativePolynomialOrbitFactors (pi V.antisymmetricPairModels)
  V.antisymmetricPairPolynomial (piFrequency V.antisymmetricPairFrequencies)
  (fun _ : Fin 2 => (N : ℝ)) r)

theorem pairFrozenVector_diagonal (k : Fin 2) (out : Fin W.outputDim) (x : Fin 2 → ℤ) :
    W.eval out (correlationInput (x k) (x k.rev)) =
      R.pairFrozenVector k (R.slowValue x) (R.rationalValue x) out x := by
  rw [R.pair_eval_component k out x]
  simp only [pairFrozenVector, frozenMiddleValue, slowValue, rationalValue,
    productProjection_mk, map_mul, V.antisymmetricPairPolynomialMap_value]
  rfl

end NativePolynomialOrbitFactors

end Erdos3

end

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped TensorProduct

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

namespace NativePolynomialOrbitFactors

variable {p q r : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p} {i j : Fin W.outputDim}
  {V : NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 q
    Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.antisymmetricKernel i j ((z 0).val : ℤ) ((z 1).val : ℤ))}
  (R : NativePolynomialOrbitFactors (pi V.antisymmetricPairModels)
    V.antisymmetricPairPolynomial (piFrequency V.antisymmetricPairFrequencies)
    (fun _ : Fin 2 => (N : ℝ)) r)

theorem hasPairFrozenEquivalence_mono {u a b : ℝ}
    (h : R.HasPairFrozenEquivalence u a) (hab : a ≤ b) : R.HasPairFrozenEquivalence u b := by
  intro m hm hmb left right hleft hright
  exact (h m hm hmb left right hleft hright).mono hab

def HasPairFrozenReduction (b : ℝ) : Prop :=
  ∃ u : ℝ, 0 ≤ u ∧ u ≤ b ∧ R.HasOuterValueControl u ∧ R.HasPairFrozenEquivalence u b

theorem hasPairFrozenReduction_mono {a b : ℝ}
    (h : R.HasPairFrozenReduction a) (hab : a ≤ b) : R.HasPairFrozenReduction b := by
  obtain ⟨u, hu, hua, houter, hequiv⟩ := h
  exact ⟨u, hu, hua.trans hab, houter, R.hasPairFrozenEquivalence_mono hequiv hab⟩

theorem pairFrozenEquivalence_at {b : ℝ} (h : R.HasPairFrozenReduction b)
    (x : Fin 2 → ℤ) (hx : ∀ k, |(x k : ℝ)| ≤ (N : ℝ)) :
    NativeIntegerVectorEquivalence 1 b
      (R.pairFrozenVector 0 (R.slowValue x) (R.rationalValue x))
      (R.pairFrozenVector 1 (R.slowValue x) (R.rationalValue x)) := by
  obtain ⟨u, _hu, _hub, ⟨m, hm, hmb, hrat, hslow⟩, hequiv⟩ := h
  exact hequiv m hm hmb (R.slowValue x) (R.rationalValue x) (hslow x hx) (hrat x)

end NativePolynomialOrbitFactors

theorem exists_antisymmetric_pair_frozen_reduction :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q r : ℝ}
      {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p}
      {N : ℕ} [NeZero N] {i j : Fin W.outputDim}
      {V : NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 q
        Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => W.antisymmetricKernel i j ((z 0).val : ℤ) ((z 1).val : ℤ))}
      (R : NativePolynomialOrbitFactors (pi V.antisymmetricPairModels)
        V.antisymmetricPairPolynomial (piFrequency V.antisymmetricPairFrequencies)
        (fun _ : Fin 2 => (N : ℝ)) r), 0 ≤ r →
      R.HasPairFrozenReduction ((p + q + r + C) ^ C) := by
  obtain ⟨A, _, houter⟩ := exists_antisymmetric_pair_outer_control
  obtain ⟨B, _, hfrozen⟩ := exists_antisymmetric_pair_frozen_equivalence
  let X : Polynomial ℕ := Polynomial.X
  let U := (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (U + (X + U + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro p q r W N _ i j V R hr
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hq : 0 ≤ q := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  let v := p + q + r
  let u := (v + A) ^ A
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hsum : u + (v + u + B) ^ B ≤ (p + q + r + C) ^ C := by
    simpa [X, U, u, v, Polynomial.eval₂_pow] using hbudget v hv
  have huC : u ≤ (p + q + r + C) ^ C :=
    (le_add_of_nonneg_right (by positivity)).trans hsum
  have hBC : (v + u + B) ^ B ≤ (p + q + r + C) ^ C :=
    (le_add_of_nonneg_left hu).trans hsum
  let : TopologicalSpace (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra) := moduleTopology ℝ _
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 (pi V.antisymmetricPairModels).basis
  exact ⟨u, hu, huC, houter R hr,
    R.hasPairFrozenEquivalence_mono (hfrozen R hr hu) hBC⟩

end Erdos3

end

section

namespace Erdos3.NativePolynomialOrbitFactors

open RationalFilteredNilmanifold NilpotentLieBCHGroup
open scoped TensorProduct

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

variable {p q r : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p} {i j : Fin W.outputDim}
  {V : NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 q
    Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.antisymmetricKernel i j ((z 0).val : ℤ) ((z 1).val : ℤ))}
  (R : NativePolynomialOrbitFactors (pi V.antisymmetricPairModels)
    V.antisymmetricPairPolynomial (piFrequency V.antisymmetricPairFrequencies)
    (fun _ : Fin 2 => (N : ℝ)) r)

def HasPairLocalApproximation (b : ℝ) : Prop :=
  ∃ P : ℕ, 0 < P ∧ (P : ℝ) ≤ Real.exp b ∧
    ∀ y : Fin 2 → ℤ, (∀ i, |(y i : ℝ)| ≤ (N : ℝ)) →
      ∀ (k : Fin 2) (out : Fin W.outputDim) (x : Fin 2 → ℤ) (δ : ℝ), 0 ≤ δ →
        (∀ i, |(x i : ℝ)| ≤ (N : ℝ)) → (∀ i, (P : ℤ) ∣ x i - y i) →
        (∀ i, |(x i : ℝ) - (y i : ℝ)| ≤ (N : ℝ) * δ) →
        ‖W.eval out (correlationInput (x k) (x k.rev)) -
          R.pairFrozenVector k (R.slowValue y) (R.rationalValue y) out x‖ ≤ Real.exp b * δ

theorem hasPairLocalApproximation_mono {a b : ℝ}
    (h : R.HasPairLocalApproximation a) (hab : a ≤ b) : R.HasPairLocalApproximation b := by
  obtain ⟨P, hP, hPb, hlocal⟩ := h
  refine ⟨P, hP, hPb.trans (Real.exp_le_exp.mpr hab), ?_⟩
  intro y hy k out x δ hδ hx hres hnear
  exact (hlocal y hy k out x δ hδ hx hres hnear).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hab) hδ)

variable [TopologicalSpace (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
  [T2Space (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]

theorem pairFrozenVector_error (k : Fin 2) (out : Fin W.outputDim) (x y : Fin 2 → ℤ)
    (hcoset : (QuotientGroup.mk (R.rationalValue x) : (pi V.antisymmetricPairModels).Space) =
      QuotientGroup.mk (R.rationalValue y)) :
    letI := rightMetricSpace
      (hnil := (pi V.antisymmetricPairModels).filtration.realification.lowerCentralSeries_eq_bot)
      ((pi V.antisymmetricPairModels).basis.baseChange ℝ)
    ‖W.eval out (correlationInput (x k) (x k.rev)) -
        R.pairFrozenVector k (R.slowValue y) (R.rationalValue y) out x‖ ≤
      Real.exp (productNiltestBudget (antisymmetricPairBudget p q)) *
        dist (R.slowValue x) (R.slowValue y) := by
  let D := pi V.antisymmetricPairModels
  let T := V.pairCoordinateNiltest k out
  let b := D.filtration.adaptedPolynomialRealValueHom
    (fun _ : Fin 2 => 1) (fun i => (x i : ℝ)) R.middle
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  have hright := D.observable_frozen_right_eq T.observable (R.slowValue x) b
    (R.rationalValue x) (R.rationalValue y) hcoset
  have hchange := D.frozen_observable_change_left T.observable T.lipschitz
    (R.slowValue x) (R.slowValue y) b (R.rationalValue y)
  rw [← hright] at hchange
  have hlip : (T.lipBound : ℝ) ≤ Real.exp (productNiltestBudget (antisymmetricPairBudget p q)) := by
    have h := T.observable_budget (V.pairCoordinateNiltest_complexity k out)
    linarith [T.normBound.coe_nonneg]
  have hraw : ‖R.pairFrozenVector k (R.slowValue x) (R.rationalValue x) out x -
      R.pairFrozenVector k (R.slowValue y) (R.rationalValue y) out x‖ ≤
      Real.exp (productNiltestBudget (antisymmetricPairBudget p q)) *
        dist (R.slowValue x) (R.slowValue y) := by
    simpa only [T, V.pairCoordinateNiltest_observable, pairFrozenVector, frozenMiddleValue, b] using
      hchange.trans (mul_le_mul_of_nonneg_right hlip dist_nonneg)
  simpa only [← R.pairFrozenVector_diagonal k out x] using hraw

end Erdos3.NativePolynomialOrbitFactors

end

section

namespace Erdos3

open RationalFilteredNilmanifold NilpotentLieBCHGroup
open scoped TensorProduct

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

theorem exists_antisymmetric_pair_local_approximation :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q r : ℝ}
      {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p}
      {N : ℕ} [NeZero N] {i j : Fin W.outputDim}
      {V : NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 q
        Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => W.antisymmetricKernel i j ((z 0).val : ℤ) ((z 1).val : ℤ))}
      (R : NativePolynomialOrbitFactors (pi V.antisymmetricPairModels)
        V.antisymmetricPairPolynomial (piFrequency V.antisymmetricPairFrequencies)
        (fun _ : Fin 2 => (N : ℝ)) r), 0 ≤ r →
      R.HasPairLocalApproximation ((p + q + r + C) ^ C) := by
  obtain ⟨a, _, hcontrol⟩ := exists_native_orbit_local_control 2
  let X : Polynomial ℕ := Polynomial.X
  let B := X + (X + (X + 2) ^ 2 + 3) + 4
  let T := (B + 2) ^ 2 + B + (B + (B ^ 2 + B + 3) ^ 2) + B ^ 2 + 4 + X + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (T + (T + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro p q r W N _ i j V R hr
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hq : 0 ≤ q := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  let u := p + q + r
  let b := u + raisedNiltestBudget u + 4
  let t := productNiltestBudget b + u + 2
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hpqu : p + q ≤ u := le_add_of_nonneg_right hr
  have hb : 0 ≤ b := by dsimp [b, raisedNiltestBudget]; positivity
  have hprod : 0 ≤ productNiltestBudget b := by
    unfold productNiltestBudget productObservableLipBudget
    positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hrt : r ≤ t := by dsimp [t, u]; linarith
  have htwo : (Fintype.card (Fin 2) : ℝ) ≤ t := by norm_num; dsimp [t]; linarith
  have hBt : antisymmetricPairBudget p q ≤ b := by
    dsimp [antisymmetricPairBudget, b, raisedNiltestBudget]
    gcongr
  have hB0 : 0 ≤ antisymmetricPairBudget p q :=
    (by norm_num : (0 : ℝ) ≤ 4).trans V.antisymmetricPairBudget_four_le
  have hprodmono : productNiltestBudget (antisymmetricPairBudget p q) ≤ productNiltestBudget b := by
    unfold productNiltestBudget productObservableLipBudget
    gcongr
  have htest : productNiltestBudget (antisymmetricPairBudget p q) ≤ t :=
    hprodmono.trans (by dsimp [t]; linarith)
  have hcost : t + (t + a) ^ a ≤ (p + q + r + C) ^ C := by
    simpa [X, B, T, t, b, u, raisedNiltestBudget, productNiltestBudget,
      productObservableLipBudget, Polynomial.eval₂_pow] using hbudget u hu
  have hlocal : (t + a) ^ a ≤ (p + q + r + C) ^ C :=
    (le_add_of_nonneg_left ht).trans hcost
  let : TopologicalSpace (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra) := moduleTopology ℝ _
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 (pi V.antisymmetricPairModels).basis
  let D := pi V.antisymmetricPairModels
  have hD : D.GeometryComplexityLE t :=
    (V.pairCoordinateNiltest_complexity 0 i).1.mono D htest
  have hN : ∀ _k : Fin 2, (0 : ℝ) < N := fun _ => Nat.cast_pos.mpr (NeZero.pos N)
  obtain ⟨P, hP, hPb, hcosets, hmotion⟩ := hcontrol (R.mono hrt hN) ht hD htwo hN
  refine ⟨P, hP, hPb.trans (Real.exp_le_exp.mpr hlocal), ?_⟩
  intro y hy k out x δ hδ hx hres hnear
  let : MetricSpace (pi V.antisymmetricPairModels).RealGroup :=
    rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
      (D.basis.baseChange ℝ)
  have herror := R.pairFrozenVector_error k out x y (hcosets x y hres).1
  have hdist := hmotion x y δ hδ hx hy hnear
  apply herror.trans
  calc
    _ ≤ Real.exp t * (Real.exp ((t + a) ^ a) * δ) :=
      mul_le_mul (Real.exp_le_exp.mpr htest) hdist
        (@dist_nonneg D.RealGroup
          (rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
            (D.basis.baseChange ℝ)).toPseudoMetricSpace (R.slowValue x) (R.slowValue y))
        (Real.exp_nonneg t)
    _ = Real.exp (t + (t + a) ^ a) * δ := by rw [← mul_assoc, ← Real.exp_add]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hcost) hδ

end Erdos3

end

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

namespace NativePolynomialOrbitFactors

variable {p q r : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p} {i j : Fin W.outputDim}
  {V : NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 q
    Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.antisymmetricKernel i j ((z 0).val : ℤ) ((z 1).val : ℤ))}
  (R : NativePolynomialOrbitFactors (pi V.antisymmetricPairModels)
    V.antisymmetricPairPolynomial (piFrequency V.antisymmetricPairFrequencies)
    (fun _ : Fin 2 => (N : ℝ)) r)

noncomputable def pairAnchoredVector (y : Fin 2 → ℤ) (k : Fin 2) :
    Fin W.outputDim → (Fin 2 → ℤ) → ℂ :=
  R.pairFrozenVector k (R.slowValue y) (R.rationalValue y)

theorem pairAnchoredVector_norm (y : Fin 2 → ℤ) (k : Fin 2)
    (out : Fin W.outputDim) (x : Fin 2 → ℤ) : ‖R.pairAnchoredVector y k out x‖ ≤ 1 :=
  W.vertical.norm out _

theorem select_pair_local_partition {b c : ℝ}
    (hlocal : R.HasPairLocalApproximation b) (hred : R.HasPairFrozenReduction c) :
    ∃ P : ℕ, 0 < P ∧ (P : ℝ) ≤ Real.exp b ∧
      ∀ {I : Type*} [Fintype I] (B : Finset (ZMod N))
        (A : I → (Fin 2 → ZMod N) → ℝ) {ρ : ℝ}, 0 ≤ ρ →
        (∀ j x, 0 ≤ A j x) → (∀ x, ∑ j, A j x = 1) →
        (∀ j x y, (∀ i, x i ∉ B) → (∀ i, y i ∉ B) → 0 < A j x → 0 < A j y →
          (∀ i, (P : ℤ) ∣ ((x i).val : ℤ) - (y i).val) ∧
          (∀ i, |((x i).val : ℝ) - (y i).val| ≤ (N : ℝ) * ρ)) →
        ∃ y : I → (Fin 2 → ZMod N),
          (∀ j, NativeIntegerVectorEquivalence 1 c
            (R.pairAnchoredVector (fun i => ((y j i).val : ℤ)) 0)
            (R.pairAnchoredVector (fun i => ((y j i).val : ℤ)) 1)) ∧
          ∀ (k : Fin 2) (out : Fin W.outputDim),
            (𝔼 x : Fin 2 → ZMod N,
              ‖W.eval out (correlationInput ((x k).val : ℤ) ((x k.rev).val : ℤ)) -
                ∑ j, (A j x : ℂ) * R.pairAnchoredVector
                  (fun i => ((y j i).val : ℤ)) k out (fun i => ((x i).val : ℤ))‖) ≤
              Real.exp b * ρ + 4 * B.card / N := by
  classical
  obtain ⟨P, hP, hPb, hmodel⟩ := hlocal
  refine ⟨P, hP, hPb, ?_⟩
  intro I _ B A ρ hρ hA hsum hcells
  let v := fun (x : Fin 2 → ZMod N) (i : Fin 2) => ((x i).val : ℤ)
  have hv (x : Fin 2 → ZMod N) (i : Fin 2) : |(v x i : ℝ)| ≤ (N : ℝ) := by
    simp only [v, Int.cast_natCast]
    rw [abs_of_nonneg (Nat.cast_nonneg ((x i).val))]
    exact Nat.cast_le.mpr (x i).val_lt.le
  have hchoose (j : I) : ∃ y : Fin 2 → ZMod N,
      ∀ x, (∀ i, x i ∉ B) → 0 < A j x → (∀ i, y i ∉ B) ∧ 0 < A j y := by
    by_cases h : ∃ y, (∀ i, y i ∉ B) ∧ 0 < A j y
    · obtain ⟨y, hy⟩ := h
      exact ⟨y, fun _ _ _ => hy⟩
    · exact ⟨0, fun x hx hAx => False.elim (h ⟨x, hx, hAx⟩)⟩
  choose y hy using hchoose
  refine ⟨y, fun j => R.pairFrozenEquivalence_at hred (v (y j)) (hv (y j)), ?_⟩
  intro k out
  let F := fun x : Fin 2 → ZMod N => W.eval out (correlationInput (v x k) (v x k.rev))
  let G := fun j (x : Fin 2 → ZMod N) => R.pairAnchoredVector (v (y j)) k out (v x)
  let E := coordinateExceptional (ι := Fin 2) B
  have hpoint (j : I) (x : Fin 2 → ZMod N) (hx : x ∉ E) (hAx : 0 < A j x) :
      ‖F x - G j x‖ ≤ Real.exp b * ρ := by
    have hx' := (not_mem_coordinateExceptional B x).mp hx
    obtain ⟨hy', hAy⟩ := hy j x hx' hAx
    obtain ⟨hres, hnear⟩ := hcells j x (y j) hx' hy' hAx hAy
    exact hmodel (v (y j)) (hv (y j)) k out (v x) ρ hρ (hv x) hres
      (by simpa only [v, Int.cast_natCast] using hnear)
  have hcap (x : Fin 2 → ZMod N) : ‖F x - ∑ j, (A j x : ℂ) * G j x‖ ≤ 2 := by
    apply norm_sub_positive_sum_le (fun j => A j x) (fun j => G j x) (F x) 2
      (fun j => hA j x) (hsum x)
    intro j _
    exact (norm_sub_le _ _).trans (by
      have hF : ‖F x‖ ≤ 1 := W.norm_eval out _
      have hG : ‖G j x‖ ≤ 1 := R.pairAnchoredVector_norm _ _ _ _
      linarith)
  have hgood (x : Fin 2 → ZMod N) (hx : x ∉ E) :
      ‖F x - ∑ j, (A j x : ℂ) * G j x‖ ≤ Real.exp b * ρ :=
    norm_sub_positive_sum_le (fun j => A j x) (fun j => G j x) (F x) (Real.exp b * ρ)
      (fun j => hA j x) (hsum x) (fun j => hpoint j x hx)
  have herr := expect_abs_le_of_exceptional_set E
    (fun x => ‖F x - ∑ j, (A j x : ℂ) * G j x‖) (mul_nonneg (Real.exp_nonneg b) hρ)
    (fun x => by simpa only [abs_of_nonneg (norm_nonneg _)] using hcap x)
    (fun x hx => by simpa only [abs_of_nonneg (norm_nonneg _)] using hgood x hx)
  have hdensity : (E.card : ℝ) / Fintype.card (Fin 2 → ZMod N) ≤ 2 * (B.card : ℝ) / N := by
    simpa only [Fintype.card_fin, ZMod.card, Nat.cast_ofNat] using
      coordinateExceptional_density_le (ι := Fin 2) B
  have herr' : (𝔼 x : Fin 2 → ZMod N, ‖F x - ∑ j, (A j x : ℂ) * G j x‖) ≤
      Real.exp b * ρ + 2 * ((E.card : ℝ) / Fintype.card (Fin 2 → ZMod N)) := by
    simpa only [abs_of_nonneg (norm_nonneg _), mul_div_assoc] using herr
  apply herr'.trans
  calc
    _ ≤ Real.exp b * ρ + 2 * (2 * (B.card : ℝ) / N) := by gcongr
    _ = _ := by ring

end NativePolynomialOrbitFactors

theorem exists_antisymmetric_pair_local_partition (a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q r b c t : ℝ}
      {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p}
      {N : ℕ} [NeZero N] {i j : Fin W.outputDim}
      {V : NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 q
        Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => W.antisymmetricKernel i j ((z 0).val : ℤ) ((z 1).val : ℤ))}
      (R : NativePolynomialOrbitFactors (pi V.antisymmetricPairModels)
        V.antisymmetricPairPolynomial (piFrequency V.antisymmetricPairFrequencies)
        (fun _ : Fin 2 => (N : ℝ)) r),
      R.HasPairLocalApproximation b → R.HasPairFrozenReduction c →
      0 ≤ t → b ≤ t → c ≤ t → ∀ {ρ : ℝ}, 0 < ρ → 1 / ρ ≤ Real.exp ((t + 2) ^ a) →
      ∃ P : ℕ, ∃ hP : 0 < P,
        letI : NeZero P := ⟨hP.ne'⟩
        (P : ℝ) ≤ Real.exp ((t + C) ^ C) ∧
        ∃ n : ℕ, 0 < n ∧
          (Fintype.card (Fin 2 → Fin n × ZMod P) : ℝ) ≤ Real.exp ((t + C) ^ C) ∧
          ∃ A : (Fin n × ZMod P) → ZMod N → ℝ,
            (∀ j, PositiveCyclicNiltest.{0} 1 N ((t + C) ^ C) (A j)) ∧
            (∀ x, ∑ j, A j x = 1) ∧
            ∃ y : (Fin 2 → Fin n × ZMod P) → (Fin 2 → ZMod N),
              (∀ j, NativeIntegerVectorEquivalence 1 ((t + C) ^ C)
                (R.pairAnchoredVector (fun i => ((y j i).val : ℤ)) 0)
                (R.pairAnchoredVector (fun i => ((y j i).val : ℤ)) 1)) ∧
              ∀ (k : Fin 2) (out : Fin W.outputDim),
                (𝔼 x : Fin 2 → ZMod N,
                  ‖W.eval out (correlationInput ((x k).val : ℤ) ((x k.rev).val : ℤ)) -
                    ∑ j, ((∏ i, A (j i) (x i) : ℝ) : ℂ) * R.pairAnchoredVector
                      (fun i => ((y j i).val : ℤ)) k out (fun i => ((x i).val : ℤ))‖) ≤
                  Real.exp (t + 40) * (ρ + 1 / N) := by
  obtain ⟨B, _, hpartition⟩ := exists_interval_residue_partition a
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (X + 40 + 2 * (X + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro p q r b c t W N _ i j V R hlocal hred ht hbt hct ρ hρ hprec
  obtain ⟨P, hP, hPb, hselect⟩ := R.select_pair_local_partition hlocal hred
  let : NeZero P := ⟨hP.ne'⟩
  have hPt : (P : ℝ) ≤ Real.exp t := hPb.trans (Real.exp_le_exp.mpr hbt)
  obtain ⟨n, hn, hcard, A, hA, hsum, hdiam⟩ := hpartition N P ht hPt hρ hprec
  have htotal : t + 40 + 2 * (t + B) ^ B ≤ (t + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget t ht
  have hpow : 0 ≤ (t + B) ^ B := by positivity
  have htC : t ≤ (t + C) ^ C := by linarith
  have hcost : (t + B) ^ B ≤ (t + C) ^ C := by linarith
  have htwo : 2 * (t + B) ^ B ≤ (t + C) ^ C := by linarith
  let w := productPartitionWeight (fun _ : Fin 2 => A)
  let E := cyclicWrapExceptional (0 : ZMod N) ρ
  have hnonneg : ∀ i j x, 0 ≤ (fun _ : Fin 2 => A) i j x :=
    fun _ j x => ((hA j).unit_interval x).1
  have hw : ∀ j x, 0 ≤ w j x := productPartitionWeight_nonneg _ hnonneg
  have hwSum : ∀ x, ∑ j, w j x = 1 := sum_productPartitionWeight _ (fun _ => hsum)
  have hcells : ∀ j x y, (∀ i, x i ∉ E) → (∀ i, y i ∉ E) → 0 < w j x → 0 < w j y →
      (∀ i, (P : ℤ) ∣ ((x i).val : ℤ) - (y i).val) ∧
      (∀ i, |((x i).val : ℝ) - (y i).val| ≤ (N : ℝ) * ρ) := by
    intro j x y hx hy hwx hwy
    have hposx := productPartitionWeight_pos_coordinate _ hnonneg j x hwx
    have hposy := productPartitionWeight_pos_coordinate _ hnonneg j y hwy
    exact ⟨fun i => (hdiam (j i) (x i) (y i) (hx i) (hy i) (hposx i) (hposy i)).2,
      fun i => (hdiam (j i) (x i) (y i) (hx i) (hy i) (hposx i) (hposy i)).1⟩
  obtain ⟨y, hequiv, herr⟩ := hselect E w hρ.le hw hwSum hcells
  refine ⟨P, hP, hPt.trans (Real.exp_le_exp.mpr htC), n, hn, ?_, A,
    fun j => (hA j).mono le_rfl hcost, hsum, y,
    fun j => (hequiv j).mono (hct.trans htC), ?_⟩
  · simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    calc
      _ ≤ (Real.exp ((t + B) ^ B)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2
      _ = Real.exp (2 * (t + B) ^ B) := (Real.exp_nat_mul _ 2).symm
      _ ≤ _ := Real.exp_le_exp.mpr htwo
  · intro k out
    have hE := cyclicWrapExceptional_density_le (0 : ZMod N) hρ.le
    have hN : 0 ≤ (1 : ℝ) / N := one_div_nonneg.mpr (Nat.cast_nonneg N)
    have h40 : (40 : ℝ) ≤ Real.exp 40 := by linarith [Real.add_one_le_exp (40 : ℝ)]
    apply (herr k out).trans
    calc
      _ = Real.exp b * ρ + 4 * ((E.card : ℝ) / N) := by ring
      _ ≤ Real.exp t * ρ + 4 * (6 * ρ + 3 / N) := by gcongr
      _ ≤ Real.exp t * ρ + 4 * Real.exp t * (6 * ρ + 3 / N) := by
        gcongr
        nlinarith [Real.one_le_exp ht]
      _ = Real.exp t * (25 * ρ + 12 * (1 / N)) := by ring
      _ ≤ Real.exp t * (40 * (ρ + 1 / N)) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg t)
      _ = 40 * Real.exp t * (ρ + 1 / N) := by ring
      _ ≤ Real.exp 40 * Real.exp t * (ρ + 1 / N) := by gcongr
      _ = Real.exp (t + 40) * (ρ + 1 / N) := by rw [← Real.exp_add, add_comm 40 t]

end Erdos3

end

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

namespace NativePolynomialOrbitFactors

variable {p q r : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p} {i j : Fin W.outputDim}
  {V : NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 q
    Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.antisymmetricKernel i j ((z 0).val : ℤ) ((z 1).val : ℤ))}
  (R : NativePolynomialOrbitFactors (pi V.antisymmetricPairModels)
    V.antisymmetricPairPolynomial (piFrequency V.antisymmetricPairFrequencies)
    (fun _ : Fin 2 => (N : ℝ)) r)
  [TopologicalSpace (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
  [T2Space (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]

theorem pairCoordinate_common_vertical (k : Fin 2) (out : Fin W.outputDim)
    (z : (pi V.antisymmetricPairModels).RealGroup)
    (hz : z.coord ∈ (pi V.antisymmetricPairModels).filtration.realGradedRefiltrationLayer
      R.subalgebra (∑ l, mixedCorrelationDegree 1 l))
    (x : (pi V.antisymmetricPairModels).Space) :
    (V.pairCoordinateNiltest k out).observable (z • x) =
      CircleFourier.character
        ((realifyFunctional W.vertical.frequency
          (realificationLieHom (V.antisymmetricPairProjection 0) z.coord) : ℝ) : CircleFourier.Circle) *
        (V.pairCoordinateNiltest k out).observable x := by
  have htop := (pi V.antisymmetricPairModels).filtration.realGradedRefiltrationLayer_le
    R.subalgebra _ hz
  have heq := R.pair_top_agreement z.coord hz
  rw [V.pairCoordinateNiltest_observable, productProjection_smul]
  have hv := W.pairComponent_vertical out k k.rev
    (productProjectionHom V.antisymmetricPairModels (some k) z)
    (productProjectionHom_mem_layer V.antisymmetricPairModels (some k) _ z htop)
    (productProjection V.antisymmetricPairModels (some k) x)
  change W.vertical.observable out _ = _ at hv
  refine hv.trans ?_
  change CircleFourier.character
      ((realifyFunctional W.vertical.frequency
        (realificationLieHom (V.antisymmetricPairProjection k) z.coord) : ℝ) : CircleFourier.Circle) *
      W.vertical.observable out _ = _
  have hphase : realifyFunctional W.vertical.frequency
      (realificationLieHom (V.antisymmetricPairProjection k) z.coord) =
    realifyFunctional W.vertical.frequency
      (realificationLieHom (V.antisymmetricPairProjection 0) z.coord) := by
    fin_cases k
    · rfl
    · exact heq.symm
  rw [hphase]
  exact congrArg (fun w : ℂ => CircleFourier.character
    ((realifyFunctional W.vertical.frequency
      (realificationLieHom (V.antisymmetricPairProjection 0) z.coord) : ℝ) : CircleFourier.Circle) * w)
      (V.pairCoordinateNiltest_observable k out x).symm

theorem pairCoordinate_comparison_invariant (k l : Fin 2) (i j : Fin W.outputDim)
    (z : (pi V.antisymmetricPairModels).RealGroup)
    (hz : z.coord ∈ (pi V.antisymmetricPairModels).filtration.realGradedRefiltrationLayer
      R.subalgebra (∑ l, mixedCorrelationDegree 1 l))
    (x y : (pi V.antisymmetricPairModels).Space) :
    (V.pairCoordinateNiltest k i).observable (z • x) *
      star ((V.pairCoordinateNiltest l j).observable (z • y)) =
    (V.pairCoordinateNiltest k i).observable x * star ((V.pairCoordinateNiltest l j).observable y) := by
  let c := CircleFourier.character
    ((realifyFunctional W.vertical.frequency
      (realificationLieHom (V.antisymmetricPairProjection 0) z.coord) : ℝ) : CircleFourier.Circle)
  have hc : c * star c = 1 := by
    dsimp only [c]
    rw [← CircleFourier.character_neg, ← CircleFourier.character_add,
      add_neg_cancel, CircleFourier.character_zero]
  rw [R.pairCoordinate_common_vertical k i z hz x,
    R.pairCoordinate_common_vertical l j z hz y, star_mul]
  change (c * _) * (_ * star c) = _
  calc
    _ = (c * star c) * ((V.pairCoordinateNiltest k i).observable x *
      star ((V.pairCoordinateNiltest l j).observable y)) := by ring
    _ = _ := by rw [hc, one_mul]

end NativePolynomialOrbitFactors

theorem exists_antisymmetric_anchor_equivalence :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q r u : ℝ}
      {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p}
      {N : ℕ} [NeZero N] {i j : Fin W.outputDim}
      {V : NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 q
        Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => W.antisymmetricKernel i j ((z 0).val : ℤ) ((z 1).val : ℤ))}
      (R : NativePolynomialOrbitFactors (pi V.antisymmetricPairModels)
        V.antisymmetricPairPolynomial (piFrequency V.antisymmetricPairFrequencies)
        (fun _ : Fin 2 => (N : ℝ)) r),
      0 ≤ r → 0 ≤ u → R.HasOuterValueControl u →
      ∀ y z : Fin 2 → ℤ, (∀ k, |(y k : ℝ)| ≤ (N : ℝ)) →
        (∀ k, |(z k : ℝ)| ≤ (N : ℝ)) → ∀ k l : Fin 2,
        NativeIntegerVectorEquivalence 1 ((p + q + r + u + C) ^ C)
          (R.pairAnchoredVector y k) (R.pairAnchoredVector z l) := by
  obtain ⟨A, _, hcomparison⟩ := exists_native_frozen_comparison 1
  let X : Polynomial ℕ := Polynomial.X
  let B := X + (X + (X + 2) ^ 2 + 3) + 4
  let T := (B + 2) ^ 2 + B + (B + (B ^ 2 + B + 3) ^ 2) + B ^ 2 + 4 + X + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (T + (T + Polynomial.C A) ^ A)
  refine ⟨C, hC, ?_⟩
  intro p q r u W N _ i j V R hr hu houter y z hy hz k l
  let := moduleTopology ℝ (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 (pi V.antisymmetricPairModels).basis
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hq : 0 ≤ q := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  let v := p + q + r + u
  let b := v + raisedNiltestBudget v + 4
  let t := productNiltestBudget b + v + 2
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hpqv : p + q ≤ v := by dsimp [v]; linarith
  have hb : 0 ≤ b := by dsimp [b, raisedNiltestBudget]; positivity
  have hprod : 0 ≤ productNiltestBudget b := by
    unfold productNiltestBudget productObservableLipBudget
    positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hrt : r ≤ t := by dsimp [t, v]; linarith
  have hut : u ≤ t := by dsimp [t, v]; linarith
  have hpt : p ≤ t := by dsimp [t, v]; linarith
  have hBt : antisymmetricPairBudget p q ≤ b := by
    dsimp [antisymmetricPairBudget, b, raisedNiltestBudget]
    gcongr
  have hB0 : 0 ≤ antisymmetricPairBudget p q :=
    (by norm_num : (0 : ℝ) ≤ 4).trans V.antisymmetricPairBudget_four_le
  have hprodmono : productNiltestBudget (antisymmetricPairBudget p q) ≤ productNiltestBudget b := by
    unfold productNiltestBudget productObservableLipBudget
    gcongr
  have htest : productNiltestBudget (antisymmetricPairBudget p q) ≤ t :=
    hprodmono.trans (by dsimp [t]; linarith)
  have hsum : t + (t + A) ^ A ≤ (p + q + r + u + C) ^ C := by
    simpa [X, B, T, t, b, v, raisedNiltestBudget, productNiltestBudget,
      productObservableLipBudget, Polynomial.eval₂_pow] using hbudget v hv
  have htC : t ≤ (p + q + r + u + C) ^ C := (le_add_of_nonneg_right (by positivity)).trans hsum
  have hcost : (t + A) ^ A ≤ (p + q + r + u + C) ^ C := (le_add_of_nonneg_left ht).trans hsum
  have hdim : (Fintype.card (Fin W.outputDim) : ℝ) ≤ Real.exp ((p + q + r + u + C) ^ C) := by
    simpa only [Fintype.card_fin] using W.output_bound.trans (Real.exp_le_exp.mpr (hpt.trans htC))
  refine ⟨hdim, hdim, ?_⟩
  intro out₀ out₁
  obtain ⟨m, hm, hmb, hrat, hslow⟩ := houter
  have hN : ∀ _k : Fin 2, (0 : ℝ) < N := fun _ => Nat.cast_pos.mpr (NeZero.pos N)
  have hcap (k : Fin 2) (out : Fin W.outputDim) (x : (pi V.antisymmetricPairModels).Space) :
      ‖(V.pairCoordinateNiltest k out).observable x‖ ≤ 1 := by
    rw [V.pairCoordinateNiltest_observable]
    exact W.vertical.norm out _
  obtain ⟨E⟩ := hcomparison (pi V.antisymmetricPairModels) (R.mono hrt hN)
    ![V.pairCoordinateNiltest k out₀, V.pairCoordinateNiltest l out₁] ht
    (by intro a; fin_cases a
        · exact (V.pairCoordinateNiltest_complexity k out₀).mono htest
        · exact (V.pairCoordinateNiltest_complexity l out₁).mono htest)
    (by intro a x; fin_cases a
        · exact hcap k out₀ x
        · exact hcap l out₁ x)
    (fun a ha x y => R.pairCoordinate_comparison_invariant k l out₀ out₁ a ha x y)
    m hm (hmb.trans (Real.exp_le_exp.mpr hut))
    ![R.slowValue y, R.slowValue z] ![R.rationalValue y, R.rationalValue z]
    (by intro a e; fin_cases a
        · exact (hslow y hy e).trans (Real.exp_le_exp.mpr hut)
        · exact (hslow z hz e).trans (Real.exp_le_exp.mpr hut))
    (by intro a; fin_cases a
        · exact hrat y
        · exact hrat z)
  simpa only [V.pairCoordinateNiltest_observable, NativePolynomialOrbitFactors.pairAnchoredVector,
    NativePolynomialOrbitFactors.pairFrozenVector] using
    (show Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 ((p + q + r + u + C) ^ C)
      (fun x => (V.pairCoordinateNiltest k out₀).observable
          (QuotientGroup.mk (R.frozenMiddleValue (R.slowValue y) (R.rationalValue y) x)) *
        star ((V.pairCoordinateNiltest l out₁).observable
          (QuotientGroup.mk (R.frozenMiddleValue (R.slowValue z) (R.rationalValue z) x))))) from
      ⟨E.mono hcost⟩)

end Erdos3

end

section

namespace Erdos3

open RationalFilteredNilmanifold NilpotentLieBCHGroup
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

namespace NativePolynomialOrbitFactors.FrozenMiddleRealization

variable {p q r b : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p} {i j : Fin W.outputDim}
  {V : NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 q
    Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.antisymmetricKernel i j ((z 0).val : ℤ) ((z 1).val : ℤ))}
  {R : NativePolynomialOrbitFactors (pi V.antisymmetricPairModels)
    V.antisymmetricPairPolynomial (piFrequency V.antisymmetricPairFrequencies)
    (fun _ : Fin 2 => (N : ℝ)) r}
  [TopologicalSpace (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
  [T2Space (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
  [TopologicalSpace (ℝ ⊗[ℚ]
    (pi V.antisymmetricPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ]
    (pi V.antisymmetricPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ]
    (pi V.antisymmetricPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra)]
  [T2Space (ℝ ⊗[ℚ]
    (pi V.antisymmetricPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra)]
  {a c : (pi V.antisymmetricPairModels).RealGroup}
  (M : R.FrozenMiddleRealization a c b)

noncomputable def pairMiddleTest (k : Fin 2) (out : Fin W.outputDim) :
    M.model.Niltest (fun _ : Fin 2 => 1) :=
  M.pullTest (V.pairCoordinateNiltest k out) (fun x => by
    rw [V.pairCoordinateNiltest_observable]
    exact W.vertical.norm out _)

theorem pairMiddleTest_eval (k : Fin 2) (out : Fin W.outputDim) (x : Fin 2 → ℤ) :
    (M.pairMiddleTest k out).eval x = R.pairFrozenVector k a c out x := by
  rw [pairMiddleTest, M.pullTest_eval, V.pairCoordinateNiltest_observable]
  rfl

theorem pairMiddleTest_unit (k : Fin 2) (x : M.model.Space) :
    ∑ out, ‖(M.pairMiddleTest k out).observable x‖ ^ 2 = 1 := by
  change ∑ out, ‖(V.pairCoordinateNiltest k out).observable (M.spaceMap x)‖ ^ 2 = 1
  simp only [V.pairCoordinateNiltest_observable]
  exact W.vertical.unit _

theorem pairMiddleTest_complexity (hb : 0 ≤ b) (k : Fin 2) (out : Fin W.outputDim) :
    (M.pairMiddleTest k out).ComplexityLE
      (productNiltestBudget (antisymmetricPairBudget p q) + b + 4) := by
  apply M.pullTest_complexity _ _ _ hb (V.pairCoordinateNiltest_complexity k out)
  have hB : 0 ≤ antisymmetricPairBudget p q :=
    (by norm_num : (0 : ℝ) ≤ 4).trans V.antisymmetricPairBudget_four_le
  unfold productNiltestBudget productObservableLipBudget
  positivity

theorem pairMiddleTest_common_vertical (k : Fin 2) (out : Fin W.outputDim)
    (z : M.model.RealGroup)
    (hz : z ∈ M.model.filtration.realification.subgroup (∑ l, mixedCorrelationDegree 1 l))
    (x : M.model.Space) :
    (M.pairMiddleTest k out).observable (z • x) =
      CircleFourier.character
        ((realifyFunctional W.vertical.frequency
          (realificationLieHom (V.antisymmetricPairProjection 0)
            (realificationLieHom
              ((pi V.antisymmetricPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra).incl
              z.coord)) : ℝ) : CircleFourier.Circle) *
      (M.pairMiddleTest k out).observable x := by
  let D := pi V.antisymmetricPairModels
  let φ := realificationMap (hnil := M.model.filtration.lowerCentralSeries_eq_bot)
    (hM := D.filtration.lowerCentralSeries_eq_bot)
    (D.filtration.gradedRefiltrationSubalgebra R.subalgebra).incl
  have htop : φ z ∈ D.filtration.realification.subgroup (∑ l, mixedCorrelationDegree 1 l) :=
    D.filtration.realGradedRefiltrationLayer_le R.subalgebra _ (M.inclusion_mem_top z hz)
  have heq := R.pair_top_agreement (φ z).coord (M.inclusion_mem_top z hz)
  change (V.pairCoordinateNiltest k out).observable (M.spaceMap (z • x)) = _
  rw [M.spaceMap_top_smul z hz, V.pairCoordinateNiltest_observable,
    productProjection_smul]
  have hv := W.pairComponent_vertical out k k.rev
    (productProjectionHom V.antisymmetricPairModels (some k) (φ z))
    (productProjectionHom_mem_layer V.antisymmetricPairModels (some k) _ (φ z) htop)
    (productProjection V.antisymmetricPairModels (some k) (M.spaceMap x))
  change W.vertical.observable out _ = _ at hv
  refine hv.trans ?_
  change CircleFourier.character
      ((realifyFunctional W.vertical.frequency
        (realificationLieHom (V.antisymmetricPairProjection k) (φ z).coord) : ℝ) :
        CircleFourier.Circle) * W.vertical.observable out _ = _
  have hphase : realifyFunctional W.vertical.frequency
      (realificationLieHom (V.antisymmetricPairProjection k) (φ z).coord) =
    realifyFunctional W.vertical.frequency
      (realificationLieHom (V.antisymmetricPairProjection 0) (φ z).coord) := by
    fin_cases k
    · rfl
    · exact heq.symm
  rw [hphase]
  congr 1
  exact (V.pairCoordinateNiltest_observable k out (M.spaceMap x)).symm

end NativePolynomialOrbitFactors.FrozenMiddleRealization

theorem exists_antisymmetric_pair_middle_model :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q r u : ℝ}
      {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p}
      {N : ℕ} [NeZero N] {i j : Fin W.outputDim}
      {V : NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 q
        Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => W.antisymmetricKernel i j ((z 0).val : ℤ) ((z 1).val : ℤ))}
      (R : NativePolynomialOrbitFactors (pi V.antisymmetricPairModels)
        V.antisymmetricPairPolynomial (piFrequency V.antisymmetricPairFrequencies)
        (fun _ : Fin 2 => (N : ℝ)) r)
      [TopologicalSpace (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
      [T2Space (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
      [TopologicalSpace (ℝ ⊗[ℚ]
        (pi V.antisymmetricPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ]
        (pi V.antisymmetricPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ]
        (pi V.antisymmetricPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra)]
      [T2Space (ℝ ⊗[ℚ]
        (pi V.antisymmetricPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra)],
      0 ≤ r → 0 ≤ u → R.HasOuterValueControl u → ∀ y : Fin 2 → ℤ,
      (∀ k, |(y k : ℝ)| ≤ (N : ℝ)) →
      ∃ M : R.FrozenMiddleRealization (R.slowValue y) (R.rationalValue y)
          ((p + q + r + u + C) ^ C),
        (∀ k out, (M.pairMiddleTest k out).ComplexityLE ((p + q + r + u + C) ^ C)) ∧
        (∀ k out x, (M.pairMiddleTest k out).eval x = R.pairAnchoredVector y k out x) := by
  obtain ⟨a, _, hmodel⟩ := exists_native_frozen_middle_realization 2
  let X : Polynomial ℕ := Polynomial.X
  let B := X + (X + (X + 2) ^ 2 + 3) + 4
  let T := (B + 2) ^ 2 + B + (B + (B ^ 2 + B + 3) ^ 2) + B ^ 2 + 4 + X + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (T + (T + Polynomial.C a) ^ a + 4)
  refine ⟨C, hC, ?_⟩
  intro p q r u W N _ i j V R _ _ _ _ _ _ _ _ hr hu houter y hy
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hq : 0 ≤ q := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  let v := p + q + r + u
  let b := v + raisedNiltestBudget v + 4
  let t := productNiltestBudget b + v + 2
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hpqv : p + q ≤ v := by dsimp [v]; linarith
  have hb : 0 ≤ b := by dsimp [b, raisedNiltestBudget]; positivity
  have hprod : 0 ≤ productNiltestBudget b := by
    unfold productNiltestBudget productObservableLipBudget
    positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hrt : r ≤ t := by dsimp [t, v]; linarith
  have hut : u ≤ t := by dsimp [t, v]; linarith
  have hBt : antisymmetricPairBudget p q ≤ b := by
    dsimp [antisymmetricPairBudget, b, raisedNiltestBudget]
    gcongr
  have hB0 : 0 ≤ antisymmetricPairBudget p q :=
    (by norm_num : (0 : ℝ) ≤ 4).trans V.antisymmetricPairBudget_four_le
  have hprodmono : productNiltestBudget (antisymmetricPairBudget p q) ≤ productNiltestBudget b := by
    unfold productNiltestBudget productObservableLipBudget
    gcongr
  have htest : productNiltestBudget (antisymmetricPairBudget p q) ≤ t :=
    hprodmono.trans (by dsimp [t]; linarith)
  have hsum : t + (t + a) ^ a + 4 ≤ (p + q + r + u + C) ^ C := by
    simpa [X, B, T, t, b, v, raisedNiltestBudget, productNiltestBudget,
      productObservableLipBudget, Polynomial.eval₂_pow] using hbudget v hv
  have hcost : (t + a) ^ a ≤ (p + q + r + u + C) ^ C := by linarith
  have hN : ∀ _k : Fin 2, (0 : ℝ) < N := fun _ => Nat.cast_pos.mpr (NeZero.pos N)
  obtain ⟨m, hm, hmb, hrat, hslow⟩ := houter
  obtain ⟨M⟩ := @hmodel V.AntisymmetricPairAlgebra (Fin 2) _ _ _ _ _ _ _
    (pi V.antisymmetricPairModels) _ _ _ t (R.mono hrt hN)
    (inferInstanceAs (TopologicalSpace (ℝ ⊗[ℚ]
      (pi V.antisymmetricPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra)))
    (inferInstanceAs (IsTopologicalAddGroup (ℝ ⊗[ℚ]
      (pi V.antisymmetricPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra)))
    (inferInstanceAs (ContinuousSMul ℝ (ℝ ⊗[ℚ]
      (pi V.antisymmetricPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra)))
    (inferInstanceAs (T2Space (ℝ ⊗[ℚ]
      (pi V.antisymmetricPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra))) ht
    (V.antisymmetricPairNiltest_complexity.mono htest).1
    m hm (hmb.trans (Real.exp_le_exp.mpr hut)) (R.slowValue y) (R.rationalValue y)
    (fun k => (hslow y hy k).trans (Real.exp_le_exp.mpr hut)) (hrat y)
  rcases M with ⟨D', hD'F, hD', hinc, orbit, hzero, heval, f, hf, K, hK, hLip⟩
  let M' : R.FrozenMiddleRealization (R.slowValue y) (R.rationalValue y) ((t + a) ^ a) :=
    ⟨D', hD'F, hD', hinc, orbit, hzero, heval, f, hf, K, hK, hLip⟩
  refine ⟨M'.mono hcost, ?_, ?_⟩
  · intro k out
    exact (M'.pairMiddleTest_complexity (by positivity) k out).mono
      ((by linarith : productNiltestBudget (antisymmetricPairBudget p q) + (t + a) ^ a + 4 ≤
        t + (t + a) ^ a + 4).trans hsum)
  · intro k out x
    exact (M'.mono hcost).pairMiddleTest_eval k out x

end Erdos3

end

section

namespace Erdos3

open RationalFilteredNilmanifold NilpotentLieBCHGroup
open scoped TensorProduct BigOperators NNReal

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

def pairMiddleVerticalBudget (p q b : ℝ) : ℝ :=
  productNiltestBudget (antisymmetricPairBudget p q) + b + 4 + (p + b + 2) ^ 4

namespace NativePolynomialOrbitFactors

variable {p q r b : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p} {i j : Fin W.outputDim}
  {V : NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 q
    Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.antisymmetricKernel i j ((z 0).val : ℤ) ((z 1).val : ℤ))}
  (R : NativePolynomialOrbitFactors (pi V.antisymmetricPairModels)
    V.antisymmetricPairPolynomial (piFrequency V.antisymmetricPairFrequencies)
    (fun _ : Fin 2 => (N : ℝ)) r)

noncomputable def pairMiddleFrequency :
    (pi V.antisymmetricPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra →ₗ[ℚ] ℚ :=
  (W.vertical.frequency.comp (V.antisymmetricPairProjection 0).toLinearMap).comp
    ((pi V.antisymmetricPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra).incl.toLinearMap

theorem pairMiddleFrequency_real
    (x : ℝ ⊗[ℚ] (pi V.antisymmetricPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra) :
    realifyFunctional R.pairMiddleFrequency x = realifyFunctional W.vertical.frequency
      (realificationLieHom (V.antisymmetricPairProjection 0)
        (realificationLieHom
          ((pi V.antisymmetricPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra).incl x)) := by
  rw [pairMiddleFrequency, realifyFunctional_comp, realifyFunctional_comp]
  rfl

variable {R}
  [TopologicalSpace (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
  [T2Space (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
  [TopologicalSpace (ℝ ⊗[ℚ]
    (pi V.antisymmetricPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ]
    (pi V.antisymmetricPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ]
    (pi V.antisymmetricPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra)]
  [T2Space (ℝ ⊗[ℚ]
    (pi V.antisymmetricPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra)]
  {a c : (pi V.antisymmetricPairModels).RealGroup}
  (M : R.FrozenMiddleRealization a c b)

theorem FrozenMiddleRealization.pairMiddleFrequency_height (hb : 0 ≤ b)
    (l : Fin (Module.finrank ℚ
      ((pi V.antisymmetricPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra))) :
    rationalLogHeight (R.pairMiddleFrequency (M.model.basis l)) ≤ (p + b + 2) ^ 4 := by
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  change rationalLogHeight (W.vertical.frequency
    (V.antisymmetricPairProjection 0 (M.model.basis l : V.AntisymmetricPairAlgebra))) ≤ _
  apply rational_functional_value_logHeight W.model.basis W.vertical.frequency
    (add_nonneg hp hb)
    (by simpa only [Fintype.card_fin] using W.complexity.1.1.trans (le_add_of_nonneg_right hb))
    (fun k => (W.vertical.height k).trans (le_add_of_nonneg_right hb))
  intro k
  rw [V.antisymmetricPairProjection_repr]
  exact (M.inclusion_height l _).trans (le_add_of_nonneg_left hp)

theorem FrozenMiddleRealization.pairMiddleFrequency_integral (z : M.model.RealGroup)
    (hz : z ∈ M.model.filtration.realification.subgroup (∑ l, mixedCorrelationDegree 1 l))
    (hlat : z ∈ M.model.realLattice) :
    ∃ n : ℤ, realifyFunctional R.pairMiddleFrequency z.coord = n := by
  let x : M.model.Space := QuotientGroup.mk 1
  obtain ⟨out, hout⟩ := exists_large_unit_coordinate
    (fun out => (M.pairMiddleTest 0 out).observable x) (M.pairMiddleTest_unit 0 x)
  have hnonzero : (M.pairMiddleTest 0 out).observable x ≠ 0 := by
    apply norm_ne_zero_iff.mp
    exact ne_of_gt ((by positivity : (0 : ℝ) < 1 / (Fintype.card (Fin W.outputDim) + 1 : ℝ)).trans_le hout)
  apply vertical_frequency_integral_on_lattice M.model.filtration M.model.realLattice
    R.pairMiddleFrequency (M.pairMiddleTest 0 out).observable ?_ ⟨x, hnonzero⟩ z hz hlat
  intro a ha y
  rw [R.pairMiddleFrequency_real]
  exact M.pairMiddleTest_common_vertical 0 out a ha y

noncomputable def FrozenMiddleRealization.pairMiddleVertical (hb : 0 ≤ b) (k : Fin 2) :
    M.model.UnitVerticalObservable
      (M.model.filtration.realification.subgroup (∑ l, mixedCorrelationDegree 1 l))
      (Fin W.outputDim) (pairMiddleVerticalBudget p q b) where
  observable out := (M.pairMiddleTest k out).observable
  unit := M.pairMiddleTest_unit k
  norm out x := (M.pairMiddleTest k out).norm_le x
  lipBound := productExpBound (productNiltestBudget (antisymmetricPairBudget p q) + b + 4)
  lip_bound := by
    apply Real.exp_le_exp.mpr
    exact le_add_of_nonneg_right (by positivity)
  lipschitz := by
    let := M.model.metricSpace
    intro out
    apply (M.pairMiddleTest k out).lipschitz.weaken
    change ((M.pairMiddleTest k out).lipBound : ℝ) ≤
      Real.exp (productNiltestBudget (antisymmetricPairBudget p q) + b + 4)
    have h := (M.pairMiddleTest k out).observable_budget
      (M.pairMiddleTest_complexity hb k out)
    linarith [(M.pairMiddleTest k out).normBound.coe_nonneg]
  frequency := R.pairMiddleFrequency
  height l := by
    have hB : 0 ≤ antisymmetricPairBudget p q :=
      (by norm_num : (0 : ℝ) ≤ 4).trans V.antisymmetricPairBudget_four_le
    have hT : 0 ≤ productNiltestBudget (antisymmetricPairBudget p q) + b + 4 := by
      unfold productNiltestBudget productObservableLipBudget
      positivity
    exact (M.pairMiddleFrequency_height hb l).trans (le_add_of_nonneg_left hT)
  vertical out z hz x := by
    rw [R.pairMiddleFrequency_real]
    exact M.pairMiddleTest_common_vertical k out z hz x
  integral := M.pairMiddleFrequency_integral

theorem FrozenMiddleRealization.pairMiddleVertical_eval (hb : 0 ≤ b)
    (k : Fin 2) (out : Fin W.outputDim) (x : Fin 2 → ℤ) :
    (M.pairMiddleVertical hb k).observable out (QuotientGroup.mk
      (M.model.filtration.realification.polynomialOrbitEval (fun _ => 1) x M.orbit)) =
      R.pairFrozenVector k a c out x := M.pairMiddleTest_eval k out x

end NativePolynomialOrbitFactors
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.NativeCorrelatedAffineExistence
noncomputable section
namespace OAI

section

namespace Erdos3.NativeRankRelation.CommonData

open Module VectorPolynomial RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P Q : ℝ} {f : ZMod N → ℂ}
  {W : NativeCorrelationStructure s (r + 1) N b f} {out : Fin W.family.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W.family out H p q} (D : R.CommonData P)
  (B₀ : D.CoefficientBases Q)
  (E : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s
    (finrank ℚ D.CoefficientFreeLieAlgebra))
  (T : E.DegreeRankStructure (r + 1)) (hbQ : b ≤ Q) (hT : T.ComplexityLE Q)
  (F : FreeCoordinateFrame E.basis Q)
  [TopologicalSpace (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [T2Space (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  (V : E.UnitVerticalObservable (T.realSubgroup s (r + 1)) (Fin W.family.outputDim) Q)
  (g : ZMod N → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
  (hg : ∀ h, E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (g h) = 1)

variable {out' : Fin W.family.outputDim} {H' : Finset (ZMod N)} {p' q' P' : ℝ}
  {R' : NativeRankRelation (W.replacementFamily E T hbQ hT V g hg) out' H' p' q'}
  (D' : R'.CommonData P')

def CorrelatedAffineComparison (hs : 2 ≤ s) : Prop :=
    let Λ := (P' + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s
    let C := sharedFreeCorrelationBudget s hs P'
    let Qc := C + sharedFreeComparisonBasisBudget Q P' + 2
    let Lv := sharedFreePetalLiftBudget s Q P'
    let S := D.comparisonCoefficientSpace E T hbQ hT V g hg D'
    ∃ J ⊆ H', J.Nonempty ∧ Real.exp (-(Λ + C)) * H'.card ≤ (J.card : ℝ) ∧
      ∃ (r₀ : ℕ) (R₀ : Fin r₀ → ℕ) (η : (Fin r₀ → ℤ) →+ ZMod N) (h₀ : ZMod N)
        (Γ : E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
        (α : Fin s → ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)
        (β : Fin r₀ → Fin s → ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra),
        (r₀ : ℝ) ≤ Λ ∧ Set.InjOn η {x | ∀ j, |x j| ≤ (R₀ j : ℤ)} ∧ E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 Γ = 1 ∧
        (∀ d : Fin s, coefficients Γ.log (Finsupp.single () (d.val + 1)) ∈
          ((fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
            (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩)).map (LinearMap.proj 0)).baseChange ℝ) ∧
        (∀ d, α d ∈ (D.dependentFreeSpan d).baseChange ℝ ∧
          ‖(E.basis.baseChange ℝ).equivFun (α d)‖ ≤ Real.exp Lv) ∧
        (∀ j d, β j d ∈ (D.dependentFreeSpan d).baseChange ℝ ∧
          ‖(E.basis.baseChange ℝ).equivFun (β j d)‖ ≤ Real.exp Lv) ∧
        ∃ (x : {h // h ∈ J} → Fin r₀ → ℤ)
          (A K U : {h // h ∈ J} → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1)),
          (∀ h : {h // h ∈ J},
            (∀ j, |x h j| ≤ (R₀ j : ℤ)) ∧ h.val = h₀ + η (x h) ∧
            (A h).log = Γ.log + positiveUnivariate (fun d => α d + ∑ j, (x h j : ℝ) • β j d) ∧
            E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (A h) = 1 ∧
            E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (K h) = 1 ∧
            E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (U h) = 1 ∧
            ∀ d : Fin s,
              coefficients (K h).log (Finsupp.single () (d.val + 1)) ∈
                (T.filtration.layer (d.val + 1) 2).baseChange ℝ ∧
              coefficients (U h).log (Finsupp.single () (d.val + 1)) ∈
                (fourPetalSpace (D.dependentFreeSpan d)
                  (fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
                    (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩))).baseChange ℝ) ∧
          ∃ Δ : Subgroup E.filtration.Group, Δ ≤ E.lattice ∧
            (Δ.subgroupOf E.lattice).Characteristic ∧ (Δ.subgroupOf E.lattice).Normal ∧
            (Δ.subgroupOf E.lattice).FiniteIndex ∧ (Δ.relIndex E.lattice : ℝ) ≤ Real.exp C ∧
            ∃ (l : ℕ) (hl : 0 < l)
              (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates E.basis Δ)
              (hout : bchSubgroupCoordinates E.basis Δ ⊆ denominatorGrid l),
              (T.withLattice Δ l hl hin hout).ComplexityLE C ∧
              ∃ V₁ : (E.withLattice Δ l hl hin hout).UnitVerticalObservable
                  ((T.withLattice Δ l hl hin hout).realSubgroup s (r + 1)) (Fin W.family.outputDim) C,
                V₁.frequency = V.frequency ∧
                (∀ h : {h // h ∈ J}, Nonempty (NativeVectorCorrelation (s - 1) N C
                  (W.replacedRankResidual h.val (fun i z => V₁.observable i (QuotientGroup.mk
                    (E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
                      (fun _ => (z.val : ℤ)) (A h * K h * U h))))))) ∧
                ∃ M : RationalFilteredNilmanifold (SubspaceFreeLift.Algebra S (r + 1)) s
                    (finrank ℚ (SubspaceFreeLift.Algebra S (r + 1))),
                  ∃ Tm : M.DegreeRankStructure (r + 1),
                    Tm.filtration = SubspaceFreeLift.filtration S T.filtration.rank_le_degree ∧
                    Tm.ComplexityLE ((Qc + nativePairModelConstant s) ^ nativePairModelConstant s) ∧
                    M.HasLowerRankOrbitFamily Tm (fun _ : Unit => 1)
                      (fun h (i : Fin W.family.outputDim × Fin W.family.outputDim) z =>
                        V₁.observable i.1 (QuotientGroup.mk
                          (E.filtration.realification.polynomialOrbitEval
                            (fun _ : Unit => 1) z (A h * K h * U h))) *
                        star (V₁.observable i.2 (QuotientGroup.mk
                          (E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) z (A h)))))
                      (nativeLowerPairModelBudget s Qc)

include F

theorem CoefficientBases.has_correlated_affine_comparison
    (hTfil : T.filtration = D.coefficientFreeFiltration)
    (hfreq : V.frequency = B₀.freeFrequency D)
    (hs : 2 ≤ s) (hp' : 0 ≤ p') (hP' : 0 ≤ P') (hQP' : Q ≤ P') (hpp' : p' ≤ P')
    (hf : ∀ x, ‖f x‖ ≤ 1)
    (Hsource : Finset (ZMod N)) (hsource : Hsource.Nonempty)
    (hsourceDense : Real.exp (-Q) * Fintype.card (ZMod N) ≤ (Hsource.card : ℝ))
    (hHsource : H' ⊆ Hsource)
    (hcorr : ∀ h ∈ Hsource, Nonempty (NativeVectorCorrelation (s - 1) N Q
      (W.replacedRankResidual h (fun i x => V.observable i (QuotientGroup.mk
        (E.filtration.realification.polynomialOrbitEval
          (fun _ : Unit => 1) (fun _ => (x.val : ℤ)) (g h)))))))
    (ξ : E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (v : ZMod N → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (hsplit : ∀ h, g h = ξ * v h)
    (hξ : ∀ d : Fin s, coefficients ξ.log (Finsupp.single () (d.val + 1)) ∈
      (D.commonFreeSpan d).baseChange ℝ)
    (hv : ∀ h (d : Fin s), coefficients (v h).log (Finsupp.single () (d.val + 1)) ∈
      (D.dependentFreeSpan d).baseChange ℝ)
    (hN : Real.exp (sharedFreeCorrelationBudget s hs P') ≤ (N : ℝ)) :
    D.CorrelatedAffineComparison E T hbQ hT V g hg D' hs := by
  exact B₀.exists_correlated_lower_factorization D E T hbQ hT F V g hg D'
    hTfil hfreq hs hp' hP' hQP' hpp' hf Hsource hsource hsourceDense hHsource hcorr
    ξ v hsplit hξ hv hN

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3

open Module RationalFilteredNilmanifold VectorPolynomial
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

noncomputable def nativeSharedFreeRelationConstant (s : ℕ) (hs : 2 ≤ s) : ℕ :=
  (exists_native_shared_free_rank_relation s hs).choose

theorem exists_native_correlated_comparison_budget (s : ℕ) (hs : 2 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      let Z := (p + nativeSharedFreeRelationConstant s hs) ^ nativeSharedFreeRelationConstant s hs
      Z ≤ (p + C) ^ C ∧ ∀ A : ℝ, 0 ≤ A → A ≤ Z →
        sharedFreeCorrelationBudget s hs Z ≤ (p + C) ^ C ∧
        Z + (Z + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s +
          sharedFreeCorrelationBudget s hs Z ≤ (p + C) ^ C ∧
        ((sharedFreeCorrelationBudget s hs Z + sharedFreeComparisonBasisBudget A Z + 2) +
          nativePairModelConstant s) ^ nativePairModelConstant s ≤ (p + C) ^ C ∧
        nativeLowerPairModelBudget s
          (sharedFreeCorrelationBudget s hs Z + sharedFreeComparisonBasisBudget A Z + 2) ≤
          (p + C) ^ C := by
  let a := nativeSharedFreeRelationConstant s hs
  obtain ⟨b, _, hbound⟩ := exists_sharedFreeCorrelationBudget_bound s hs
  let Z₀ : Polynomial ℕ := (Polynomial.X + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (Z₀ + (Z₀ + Polynomial.C b) ^ b)
  refine ⟨C, hC, ?_⟩
  intro p hp Z
  have hZ : 0 ≤ Z := pow_nonneg (add_nonneg hp (Nat.cast_nonneg _)) _
  have hsum : Z + (Z + b) ^ b ≤ (p + C) ^ C := by
    change (p + a) ^ a + ((p + a) ^ a + b) ^ b ≤ (p + C) ^ C
    simpa [Z₀, Polynomial.eval₂_pow] using hbudget p hp
  have hZC : Z ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (pow_nonneg (add_nonneg hZ (Nat.cast_nonneg b)) b)).trans hsum
  have hbC : (Z + b) ^ b ≤ (p + C) ^ C := (le_add_of_nonneg_left hZ).trans hsum
  refine ⟨hZC, ?_⟩
  intro A hA hAZ
  obtain ⟨hmain, hpair, hlower⟩ := hbound A Z hA hAZ hZ
  have hΛ : 0 ≤ (Z + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s :=
    pow_nonneg (add_nonneg hZ (Nat.cast_nonneg _)) _
  have hcorrCost : sharedFreeCorrelationBudget s hs Z ≤ (p + C) ^ C :=
    (le_add_of_nonneg_left hΛ).trans (hmain.trans hbC)
  have htotal : Z + (Z + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s +
      sharedFreeCorrelationBudget s hs Z ≤ (p + C) ^ C := by
    linarith only [hmain, hsum]
  exact ⟨hcorrCost, htotal, hpair.trans hbC, hlower.trans hbC⟩

def NativeCorrelationStructure.HasCorrelatedAffineComparison
    {s r N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
    (W : NativeCorrelationStructure s (r + 1) N p f) (hs : 2 ≤ s) (C : ℕ) : Prop :=
  let Z := (p + nativeSharedFreeRelationConstant s hs) ^ nativeSharedFreeRelationConstant s hs
  ∃ (A : ℝ) (hpA : p ≤ A), A ≤ Z ∧
  ∃ (out : Fin W.family.outputDim) (H : Finset (ZMod N)) (q P : ℝ),
    H ⊆ W.shifts ∧ H.Nonempty ∧ CyclicShortShiftSet H ∧ p ≤ q ∧ q ≤ P ∧ P ≤ A ∧
    ∃ (R : NativeRankRelation W.family out H q q) (D : R.CommonData P)
      (B : D.CoefficientBases A)
      (E : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s
        (finrank ℚ D.CoefficientFreeLieAlgebra))
      (T : E.DegreeRankStructure (r + 1)) (hT : T.ComplexityLE A),
      T.filtration = D.coefficientFreeFiltration ∧ IsCentralLieBasis E.basis ∧
      Nonempty (FreeCoordinateFrame E.basis A) ∧
      (letI := moduleTopology ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)
       letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra) :=
         IsModuleTopology.isTopologicalAddGroup ℝ _
       letI := realification_moduleTopology_t2 E.basis
       ∃ V : E.UnitVerticalObservable (T.realSubgroup s (r + 1)) (Fin W.family.outputDim) A,
         V.frequency = B.freeFrequency D ∧
         ∃ (ξ : E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
           (hξ : E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 ξ = 1),
           (∀ d : Fin s, coefficients ξ.log (Finsupp.single () (d.val + 1)) ∈
             (D.commonFreeSpan d).baseChange ℝ) ∧
           ∃ (v : ZMod N → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
             (hv : ∀ h, E.filtration.realification.polynomialOrbitEval
               (fun _ : Unit => 1) 0 (v h) = 1),
             (∀ h (d : Fin s), coefficients (v h).log (Finsupp.single () (d.val + 1)) ∈
               (D.dependentFreeSpan d).baseChange ℝ) ∧
             (let U := W.replacementFamily E T hpA hT V (fun h => ξ * v h)
                (fun h => by rw [map_mul, hξ, hv h, one_mul])
              ∃ (out' : Fin U.outputDim) (H' : Finset (ZMod N)) (q' : ℝ),
                H' ⊆ W.shifts ∧ H'.Nonempty ∧ CyclicShortShiftSet H' ∧
                Real.exp (-Z) * Fintype.card (ZMod N) ≤ (H'.card : ℝ) ∧
                A ≤ q' ∧ q' ≤ Z ∧
                ∃ (R' : NativeRankRelation U out' H' q' q') (D' : R'.CommonData Z),
                  D.CorrelatedAffineComparison E T hpA hT V (fun h => ξ * v h)
                    (fun h => by rw [map_mul, hξ, hv h, one_mul]) D' hs ∧
                  Z + (Z + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s +
                    sharedFreeCorrelationBudget s hs Z ≤ (p + C) ^ C ∧
                  ((sharedFreeCorrelationBudget s hs Z + sharedFreeComparisonBasisBudget A Z + 2) +
                    nativePairModelConstant s) ^ nativePairModelConstant s ≤ (p + C) ^ C ∧
                  nativeLowerPairModelBudget s
                    (sharedFreeCorrelationBudget s hs Z + sharedFreeComparisonBasisBudget A Z + 2) ≤
                    (p + C) ^ C))

theorem exists_native_correlated_affine_comparison (s : ℕ) (hs : 2 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {r N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
      (W : NativeCorrelationStructure s (r + 1) N p f), (∀ x, ‖f x‖ ≤ 1) →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) → W.HasCorrelatedAffineComparison hs C := by
  obtain ⟨C, hC, hbudget⟩ := exists_native_correlated_comparison_budget s hs
  refine ⟨C, hC, ?_⟩
  intro r N _ p f W hf hN
  unfold NativeCorrelationStructure.HasCorrelatedAffineComparison
  intro Z
  have hp : 0 ≤ p := (Nat.cast_nonneg _).trans W.family.complexity.1.1
  obtain ⟨hZC, hcost⟩ := hbudget p hp
  have hZ : 0 ≤ Z := pow_nonneg (add_nonneg hp (Nat.cast_nonneg _)) _
  obtain ⟨A, hpA, hAZ, out, H, q, P, hHW, hH, hshort, hpq, hqP, hPA,
      R, D, B, E, T, hT, hTfil, hcentral, hframe, hdata⟩ :=
    (exists_native_shared_free_rank_relation s hs).choose_spec.2 W hf
      ((Real.exp_le_exp.mpr hZC).trans hN)
  let := moduleTopology ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 E.basis
  obtain ⟨V, hfreq, ξ, hξ, hcommon, Hsource, _, hsourceW, hsource, _, hsourceDense,
      v, hv, hdep, hcorr, hnext⟩ := hdata
  obtain ⟨out', H', q', hsub, hH', hshort', hdense, hAq', hq'Z, R', ⟨D'⟩⟩ := hnext
  obtain ⟨F⟩ := hframe
  have hA : 0 ≤ A := hp.trans hpA
  obtain ⟨hcorrCost, htotal, hpair, hlower⟩ := hcost A hA hAZ
  have hmodel := B.has_correlated_affine_comparison D E T hpA hT F V (fun h => ξ * v h)
    (fun h => by rw [map_mul, hξ, hv h, one_mul]) D'
    hTfil hfreq hs (hA.trans hAq') hZ hAZ hq'Z hf
    Hsource hsource hsourceDense hsub hcorr ξ v (fun _ => rfl) hcommon hdep
    ((Real.exp_le_exp.mpr hcorrCost).trans hN)
  refine ⟨A, hpA, hAZ, out, H, q, P, hHW, hH, hshort, hpq, hqP, hPA,
    R, D, B, E, T, hT, hTfil, hcentral, ⟨F⟩, V, hfreq, ξ, hξ, hcommon,
    v, hv, hdep, out', H', q', (fun h hh => hsourceW (hsub hh)), hH', hshort',
    hdense, hAq', hq'Z, R', D', hmodel, htotal, hpair, hlower⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.MixedPairPolynomial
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

variable {n : ℕ} {p q : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p}
  {i j : Fin W.outputDim}
  (V : NativeSampleCorrelation (fun _ : Fin (n + 2) => 1) (n + 1) q
    Finset.univ (fun z : Fin (n + 2) → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.mixedAntisymmetric i j (fun k => ((z k).val : ℤ))))

noncomputable def mixedPairPolynomial :
    ((pi V.mixedPairModels).filtration.realification.adaptedPolynomialFiltration
      (fun _ : Fin (n + 2) => 1)).Group :=
  let o := NilpotentLieFiltration.piRealOrbit (fun k => (V.mixedPairModels k).filtration)
    (fun k => (V.mixedPairTests k).orbit)
  ⟨⟨o.log, o.property⟩⟩

def mixedPairProjection (k : Fin 2) : V.MixedPairAlgebra →ₗ⁅ℚ⁆ W.L := liePiEval (some k)

theorem mixedPairFrequency_apply (x : V.MixedPairAlgebra) :
    piFrequency V.mixedPairFrequencies x =
      W.vertical.frequency (V.mixedPairProjection 0 x) -
        W.vertical.frequency (V.mixedPairProjection 1 x) := by
  have h (x₀ x₁ : W.L) :
      0 + (W.vertical.frequency x₀ + (-W.vertical.frequency) x₁) =
        W.vertical.frequency x₀ - W.vertical.frequency x₁ := by
    simp only [LinearMap.neg_apply]
    ring
  rw [piFrequency_apply, Fintype.sum_option, Fin.sum_univ_two]
  exact h (x (some 0)) (x (some 1))

theorem mixedPairFrequency_real (x : ℝ ⊗[ℚ] V.MixedPairAlgebra) :
    realifyFunctional (piFrequency V.mixedPairFrequencies) x =
      realifyFunctional W.vertical.frequency (realificationLieHom (V.mixedPairProjection 0) x) -
        realifyFunctional W.vertical.frequency (realificationLieHom (V.mixedPairProjection 1) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    simp only [realifyFunctional_tmul, V.mixedPairFrequency_apply,
      realificationLieHom_tmul, Rat.cast_sub, mul_sub]
  | add x y hx hy => simp only [map_add, hx, hy]; ring

variable
  [TopologicalSpace (ℝ ⊗[ℚ] V.MixedPairAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] V.MixedPairAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] V.MixedPairAlgebra)]
  [T2Space (ℝ ⊗[ℚ] V.MixedPairAlgebra)]

theorem mixedPairPolynomial_eq_test : V.mixedPairPolynomial =
    ⟨⟨V.mixedPairNiltest.orbit.log, V.mixedPairNiltest.orbit.property⟩⟩ := rfl

theorem mixedPairNiltest_symbol {ι : Type*}
    (b : Module.Basis ι ℚ V.MixedPairAlgebra) (w : ι → ℕ)
    (hF : ∀ k, (pi V.mixedPairModels).filtration.layer k =
      Submodule.span ℚ (b '' {a | k ≤ w a})) :
    V.mixedPairNiltest.symbol b w hF =
      (pi V.mixedPairModels).filtration.realPolynomialSymbolHom b w hF
        (fun _ : Fin (n + 2) => 1) V.mixedPairPolynomial := rfl

end Erdos3.NativeSampleCorrelation

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.MixedPairStepDrop
noncomputable section
namespace OAI

section

namespace Erdos3

open Module RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

structure NativeMixedPairFactorization {n : ℕ} {p q : ℝ} {N : ℕ} [NeZero N]
    {W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p}
    {i j : Fin W.outputDim}
    (V : NativeSampleCorrelation (fun _ : Fin (n + 2) => 1) (n + 1) q
      Finset.univ (fun z : Fin (n + 2) → ZMod N => fun k => ((z k).val : ℤ))
      (fun z => W.mixedAntisymmetric i j (fun k => ((z k).val : ℤ)))) (r : ℝ) where
  [topology : TopologicalSpace (ℝ ⊗[ℚ] V.MixedPairAlgebra)]
  [topologicalAdd : IsTopologicalAddGroup (ℝ ⊗[ℚ] V.MixedPairAlgebra)]
  [continuousSMul : ContinuousSMul ℝ (ℝ ⊗[ℚ] V.MixedPairAlgebra)]
  [hausdorff : T2Space (ℝ ⊗[ℚ] V.MixedPairAlgebra)]
  basis : Basis (Fin (finrank ℚ V.MixedPairAlgebra)) ℚ V.MixedPairAlgebra
  weight : Fin (finrank ℚ V.MixedPairAlgebra) → ℕ
  adapted : ∀ k, (pi V.mixedPairModels).filtration.layer k =
    Submodule.span ℚ (basis '' {l | k ≤ weight l})
  height : ∀ a b, rationalLogHeight ((pi V.mixedPairModels).basis.repr (basis a) b) ≤ r
  factorization : (pi V.mixedPairModels).filtration.ControlledSymbolFactorization
    basis weight adapted (piFrequency V.mixedPairFrequencies) (fun _ : Fin (n + 2) => (N : ℝ))
    (V.mixedPairNiltest.symbol basis weight adapted) r

noncomputable def NativeMixedPairFactorization.mono {n : ℕ} {p q r r' : ℝ} {N : ℕ} [NeZero N]
    {W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p}
    {i j : Fin W.outputDim}
    {V : NativeSampleCorrelation (fun _ : Fin (n + 2) => 1) (n + 1) q
      Finset.univ (fun z : Fin (n + 2) → ZMod N => fun k => ((z k).val : ℤ))
      (fun z => W.mixedAntisymmetric i j (fun k => ((z k).val : ℤ)))}
    (F : NativeMixedPairFactorization V r) (hrr' : r ≤ r') : NativeMixedPairFactorization V r' := by
  letI := F.topology
  letI := F.topologicalAdd
  letI := F.continuousSMul
  letI := F.hausdorff
  exact { F with
    height := fun a b => (F.height a b).trans hrr'
    factorization := NilpotentLieFiltration.ControlledSymbolFactorization.mono
      (pi V.mixedPairModels).filtration F.basis F.weight F.adapted F.factorization hrr'
      (fun _ => by exact_mod_cast NeZero.pos N) }

theorem exists_mixed_pair_step_drop (n : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q : ℝ}
      {W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p}
      {N : ℕ} [NeZero N] {i j : Fin W.outputDim}
      (V : NativeSampleCorrelation (fun _ : Fin (n + 2) => 1) (n + 1) q
        Finset.univ (fun z : Fin (n + 2) → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => W.mixedAntisymmetric i j (fun k => ((z k).val : ℤ)))),
      Real.exp ((p + q + C) ^ C) ≤ (N : ℝ) →
      Nonempty (NativeMixedPairFactorization V ((p + q + C) ^ C)) := by
  obtain ⟨a, _, hstep⟩ := exists_intrinsic_step_drop (∑ _ : MixedReplicatedIndex (n + 1), 1) (by rw [mixedReplicated_totalDegree]; omega)
  let X : Polynomial ℕ := Polynomial.X
  let Q := 4 * (X + 1) + (X + (X + 2) ^ 2 + 3) + 6
  let R := (Q + 2) ^ 2 + Q + (Q + (Q ^ 2 + Q + 3) ^ 2) + Q ^ 2 + 4 + X + Polynomial.C (n + 2)
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (R + 1 + (R + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro p q W N _ i j V hN
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hq : 0 ≤ q := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  let r := productNiltestBudget (mixedPairBudget p q) + (p + q) + ((n + 2 : ℕ) : ℝ)
  have hprod : 0 ≤ productNiltestBudget (mixedPairBudget p q) := by
    have hbase := V.mixedPairBudget_six_le
    unfold productNiltestBudget productObservableLipBudget
    positivity
  have hdim : (0 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hqr : q ≤ r := by dsimp only [r]; linarith only [hp, hprod, hdim]
  have hdimr : ((n + 2 : ℕ) : ℝ) ≤ r := by dsimp only [r]; linarith only [hp, hq, hprod]
  have hTr : productNiltestBudget (mixedPairBudget p q) ≤ r := by dsimp only [r]; linarith only [hp, hq, hdim]
  have hr : 0 ≤ r := hq.trans hqr
  have hcost : r + 1 + (r + a) ^ a ≤ (p + q + C) ^ C := by
    simpa [X, Q, R, r, mixedPairBudget, raisedNiltestBudget,
      productNiltestBudget, productObservableLipBudget, Polynomial.eval₂_pow]
      using hbudget (p + q) (add_nonneg hp hq)
  have hpow : 0 ≤ (r + a) ^ a := by positivity
  have hheight : r + 1 ≤ (p + q + C) ^ C := by linarith only [hcost, hpow]
  have hfactor : (r + a) ^ a ≤ (p + q + C) ^ C := by linarith only [hcost, hr]
  obtain ⟨τ, htA, htM, htT⟩ := exists_real_module_topology (productFinBasis V.mixedPairModels)
  let : TopologicalSpace (ℝ ⊗[ℚ] V.MixedPairAlgebra) := τ
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] V.MixedPairAlgebra) := htA
  let : ContinuousSMul ℝ (ℝ ⊗[ℚ] V.MixedPairAlgebra) := htM
  let : T2Space (ℝ ⊗[ℚ] V.MixedPairAlgebra) := htT
  let D := pi V.mixedPairModels
  let T := V.mixedPairNiltest
  obtain ⟨e, ω, hF, he, hconstruct⟩ := hstep D hr T (V.mixedPairNiltest_complexity.mono hTr)
  have hbias : Real.exp (-r) ≤ ‖𝔼 x ∈ translatedIntegerBox 0 (fun _ : Fin (n + 2) => N), T.eval x‖ := by
    have hzero : translatedIntegerBox 0 (fun _ : Fin (n + 2) => N) = integerBox (fun _ : Fin (n + 2) => N) := by
      ext x
      simp only [mem_translatedIntegerBox, mem_integerBox, Pi.zero_apply, zero_add]
    rw [hzero]
    exact (Real.exp_le_exp.mpr (neg_le_neg hqr)).trans V.mixedPairNiltest_bias
  have hf := hconstruct (piFrequency V.mixedPairFrequencies) V.mixedPairNiltest_vertical
    0 (fun _ : Fin (n + 2) => N) (fun _ => NeZero.pos N) (by simpa only [Fintype.card_fin] using hdimr)
    (fun _ => (Real.exp_le_exp.mpr hfactor).trans hN) hbias
  exact ⟨{
    topology := τ
    topologicalAdd := htA
    continuousSMul := htM
    hausdorff := htT
    basis := e
    weight := ω
    adapted := hF
    height := fun a b => (he a b).trans hheight
    factorization := NilpotentLieFiltration.ControlledSymbolFactorization.mono
      D.filtration e ω hF hf hfactor (fun _ => by exact_mod_cast NeZero.pos N) }⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CorrelatingVerticalPair
noncomputable section
namespace OAI

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped BigOperators

theorem exists_weighted_common_factor :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ : Type} {I J K : Type*}
      [Fintype σ] [Fintype I] [Fintype K] {s N : ℕ} [NeZero N] {p : ℝ},
      2 ≤ p → (Fintype.card σ : ℝ) ≤ p → (Fintype.card I : ℝ) ≤ Real.exp p →
      ∀ (w : I → σ → ZMod N → ℝ) (v : I → J → (σ → ℤ) → ℂ)
        (u : K → (σ → ℤ) → ℂ),
        (∀ i a, PositiveCyclicNiltest.{0} s N p (w i a)) →
        (∀ x : σ → ZMod N, ∑ i, ∏ a, w i a (x a) = 1) →
        (∀ i j (x : σ → ZMod N), ‖v i j (fun a => ((x a).val : ℤ))‖ ≤ 1) →
        (∀ k (x : σ → ZMod N), ‖u k (fun a => ((x a).val : ℤ))‖ ≤ 1) →
        (∀ x : σ → ZMod N, ∑ k, ‖u k (fun a => ((x a).val : ℤ))‖ ^ 2 = 1) →
        (∀ i j k, Nonempty (NativeIntegerExpansion (fun _ : σ => 1) s p
          (fun x => v i j x * star (u k x)))) →
        ∃ F : J → K → (σ → ℤ) → ℂ,
          (∀ j k, Nonempty (NativeIntegerExpansion (fun _ : σ => 1) s ((p + C) ^ C) (F j k))) ∧
          (∀ j k (x : σ → ZMod N), F j k (fun a => ((x a).val : ℤ)) =
            (∑ i, ((∏ a, w i a (x a) : ℝ) : ℂ) * v i j (fun a => ((x a).val : ℤ))) *
              star (u k (fun a => ((x a).val : ℤ)))) ∧
          (∀ j k (x : σ → ZMod N), ‖F j k (fun a => ((x a).val : ℤ))‖ ≤ 1) ∧
          (∀ j (x : σ → ZMod N),
            ∑ k, F j k (fun a => ((x a).val : ℤ)) * u k (fun a => ((x a).val : ℤ)) =
            ∑ i, ((∏ a, w i a (x a) : ℝ) : ℂ) * v i j (fun a => ((x a).val : ℤ))) := by
  obtain ⟨A, _, hmul⟩ := NativeIntegerExpansion.exists_mul_budget
  obtain ⟨B, _, hproduct⟩ := exists_productNiltestBudget_bound
  let X : Polynomial ℕ := Polynomial.X
  let Y := X + (X + 2) ^ 2 + 3
  let R := (Y + Polynomial.C B) ^ B + X + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((R + Polynomial.C A) ^ A + X)
  refine ⟨C, hC, ?_⟩
  intro σ I J K _ _ _ s N _ p hp hσ hI w v u hw htotal hv hu hunit hexp
  classical
  have hp0 : 0 ≤ p := by linarith
  have hy : 0 ≤ raisedNiltestBudget p := hp0.trans (le_raisedNiltestBudget p)
  let r := (raisedNiltestBudget p + B) ^ B + p + 2
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hpr : p ≤ r := by dsimp [r]; linarith [pow_nonneg (by positivity : 0 ≤ raisedNiltestBudget p + B) B]
  have hwr : productNiltestBudget (raisedNiltestBudget p) ≤ r :=
    (hproduct _ hy).trans (by dsimp [r]; linarith)
  have hcost : (r + A) ^ A + p ≤ (p + C) ^ C := by
    simpa [X, Y, R, r, raisedNiltestBudget, Polynomial.eval₂_pow] using hbudget p hp0
  have hweights (i : I) := exists_positive_coordinate_product hp0 hσ (hw i)
  choose g hgExpansion hg using hweights
  have hproducts (i : I) (j : J) (k : K) :
      Nonempty (NativeIntegerExpansion (fun _ : σ => 1) s ((r + A) ^ A)
        (fun x => g i x * (v i j x * star (u k x)))) :=
    hmul hr ((Classical.choice (hgExpansion i)).mono hwr)
      ((Classical.choice (hexp i j k)).mono hpr)
  let E (i : I) (j : J) (k : K) := Classical.choice (hproducts i j k)
  let F (j : J) (k : K) (x : σ → ℤ) := ∑ i, g i x * (v i j x * star (u k x))
  have hF (j : J) (k : K) :
      Nonempty (NativeIntegerExpansion (fun _ : σ => 1) s ((p + C) ^ C) (F j k)) := by
    have hc : (∑ _ : I, ‖(1 : ℂ)‖) ≤ Real.exp p := by simpa using hI
    have H := (NativeIntegerExpansion.weightedSum (fun i => E i j k)
      (fun _ => (1 : ℂ)) hp0 hI hc).mono hcost
    exact ⟨by simpa only [one_mul] using H⟩
  have heq (j : J) (k : K) (x : σ → ZMod N) : F j k (fun a => ((x a).val : ℤ)) =
      (∑ i, ((∏ a, w i a (x a) : ℝ) : ℂ) * v i j (fun a => ((x a).val : ℤ))) *
        star (u k (fun a => ((x a).val : ℤ))) := by
    simp only [F, hg, Complex.ofReal_prod, Finset.sum_mul, mul_assoc]
  refine ⟨F, hF, heq, ?_, ?_⟩
  · intro j k x
    rw [heq, norm_mul, norm_star]
    have hsum : ‖∑ i, ((∏ a, w i a (x a) : ℝ) : ℂ) *
        v i j (fun a => ((x a).val : ℤ))‖ ≤ 1 :=
      norm_positive_partition_sum_le_one (fun i => ∏ a, w i a (x a))
        (fun i => v i j (fun a => ((x a).val : ℤ)))
        (fun i => Finset.prod_nonneg (fun a _ => ((hw i a).unit_interval (x a)).1))
        (htotal x) (fun i => hv i j x)
    exact (mul_le_of_le_one_left (norm_nonneg _) hsum).trans (hu k x)
  · intro j x
    simp_rw [heq]
    exact (complex_unit_vector_resolution (fun k => u k (fun a => ((x a).val : ℤ)))
      (hunit x) _).symm

end Erdos3

end

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

section Data

variable {p q r : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p} {i j : Fin W.outputDim}
  {V : NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 q
    Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.antisymmetricKernel i j ((z 0).val : ℤ) ((z 1).val : ℤ))}

structure NativePairPartition
    (R : NativePolynomialOrbitFactors (pi V.antisymmetricPairModels)
      V.antisymmetricPairPolynomial (piFrequency V.antisymmetricPairFrequencies)
      (fun _ : Fin 2 => (N : ℝ)) r) (b ε : ℝ) where
  I : Type
  [finite : Fintype I]
  card_bound : (Fintype.card (Fin 2 → I) : ℝ) ≤ Real.exp b
  weight : I → ZMod N → ℝ
  positive : ∀ j, PositiveCyclicNiltest.{0} 1 N b (weight j)
  total : ∀ x, ∑ j, weight j x = 1
  anchor : (Fin 2 → I) → (Fin 2 → ZMod N)
  equivalence : ∀ j, NativeIntegerVectorEquivalence 1 b
    (R.pairAnchoredVector (fun k => ((anchor j k).val : ℤ)) 0)
    (R.pairAnchoredVector (fun k => ((anchor j k).val : ℤ)) 1)
  approximation : ∀ (k : Fin 2) (out : Fin W.outputDim),
    (𝔼 x : Fin 2 → ZMod N,
      ‖W.eval out (correlationInput ((x k).val : ℤ) ((x k.rev).val : ℤ)) -
        ∑ j, ((∏ l, weight (j l) (x l) : ℝ) : ℂ) * R.pairAnchoredVector
          (fun l => ((anchor j l).val : ℤ)) k out (fun l => ((x l).val : ℤ))‖) ≤ ε

attribute [local instance] NativePairPartition.finite

noncomputable def NativePairPartition.mono
    {R : NativePolynomialOrbitFactors (pi V.antisymmetricPairModels)
      V.antisymmetricPairPolynomial (piFrequency V.antisymmetricPairFrequencies)
      (fun _ : Fin 2 => (N : ℝ)) r} {a b ε δ : ℝ}
    (P : NativePairPartition R a ε) (hab : a ≤ b) (hεδ : ε ≤ δ) : NativePairPartition R b δ :=
  { P with
    card_bound := P.card_bound.trans (Real.exp_le_exp.mpr hab)
    positive := fun j => (P.positive j).mono le_rfl hab
    equivalence := fun j => (P.equivalence j).mono hab
    approximation := fun k out => (P.approximation k out).trans hεδ }

end Data

theorem exists_antisymmetric_pair_precise_partition :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q r b c t e : ℝ}
      {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p}
      {N : ℕ} [NeZero N] {i j : Fin W.outputDim}
      {V : NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 q
        Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => W.antisymmetricKernel i j ((z 0).val : ℤ) ((z 1).val : ℤ))}
      (R : NativePolynomialOrbitFactors (pi V.antisymmetricPairModels)
        V.antisymmetricPairPolynomial (piFrequency V.antisymmetricPairFrequencies)
        (fun _ : Fin 2 => (N : ℝ)) r),
      R.HasPairLocalApproximation b → R.HasPairFrozenReduction c →
      0 ≤ t → 0 ≤ e → b ≤ t → c ≤ t → Real.exp ((t + e + C) ^ C) ≤ (N : ℝ) →
      Nonempty (NativePairPartition R ((t + e + C) ^ C) (Real.exp (-e))) := by
  obtain ⟨A, _, hpartition⟩ := exists_antisymmetric_pair_local_partition 2
  let X : Polynomial ℕ := Polynomial.X
  let T := X + 100
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((T + Polynomial.C A) ^ A + 2 * T)
  refine ⟨C, hC, ?_⟩
  intro p q r b c t e W N _ i j V R hlocal hred ht he hbt hct hN
  let u := t + e + 100
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hsum : (u + A) ^ A + 2 * u ≤ (t + e + C) ^ C := by
    simpa [T, X, u, Polynomial.eval₂_pow] using hbudget (t + e) (add_nonneg ht he)
  have hcost : (u + A) ^ A ≤ (t + e + C) ^ C := by linarith
  have hscale : 2 * u ≤ (t + e + C) ^ C := by
    have : 0 ≤ (u + A) ^ A := by positivity
    linarith
  let ρ := Real.exp (-(2 * u))
  have hρ : 0 < ρ := Real.exp_pos _
  have hprec : 1 / ρ ≤ Real.exp ((u + 2) ^ 2) := by
    dsimp [ρ]
    rw [one_div, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg u]
  obtain ⟨P, hP, hPb, n, hn, hcard, weight, hpositive, htotal, anchor, hequiv, herr⟩ :=
    hpartition R hlocal hred hu (hbt.trans (by dsimp [u]; linarith))
      (hct.trans (by dsimp [u]; linarith)) hρ hprec
  let : NeZero P := ⟨hP.ne'⟩
  have hrecip : 1 / (N : ℝ) ≤ ρ := by
    have hh := one_div_le_one_div_of_le (Real.exp_pos (2 * u))
      ((Real.exp_le_exp.mpr hscale).trans hN)
    simpa only [ρ, one_div, Real.exp_neg] using hh
  have herror : Real.exp (u + 40) * (ρ + 1 / N) ≤ Real.exp (-e) := by
    calc
      _ ≤ Real.exp (u + 40) * (2 * ρ) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
      _ = 2 * Real.exp (40 - u) := by
        dsimp [ρ]
        rw [← mul_assoc, mul_comm (Real.exp (u + 40)) 2, mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ 2 * (Real.exp (-e) / 2) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply (Real.exp_le_exp.mpr (show 40 - u ≤ -e - 1 by dsimp [u]; linarith)).trans
        exact exp_sub_one_le_half_exp (-e)
      _ = _ := by ring
  exact ⟨{
    I := Fin n × ZMod P
    card_bound := hcard.trans (Real.exp_le_exp.mpr hcost)
    weight := weight
    positive := fun j => (hpositive j).mono le_rfl hcost
    total := htotal
    anchor := anchor
    equivalence := fun j => (hequiv j).mono hcost
    approximation := fun k out => (herr k out).trans herror }⟩

end Erdos3

end

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff
  NativePairPartition.finite

section Data

variable {p q r : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p} {i j : Fin W.outputDim}
  {V : NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 q
    Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.antisymmetricKernel i j ((z 0).val : ℤ) ((z 1).val : ℤ))}
  {R : NativePolynomialOrbitFactors (pi V.antisymmetricPairModels)
    V.antisymmetricPairPolynomial (piFrequency V.antisymmetricPairFrequencies)
    (fun _ : Fin 2 => (N : ℝ)) r}

theorem NativePairPartition.exists_correlating_anchor {b ε η : ℝ}
    (P : NativePairPartition R b ε) (out : Fin W.outputDim) (f : ZMod N → ℂ)
    (H : Finset (ZMod N)) (hf : ∀ n, ‖f n‖ ≤ 1) (hη : 0 < η)
    (hmass : η ≤ 𝔼 h : ZMod N, if h ∈ H then
      ‖𝔼 n : ZMod N, multiplicativeDerivative f h n *
        star (W.eval out (correlationInput (h.val : ℤ) (n.val : ℤ)))‖ else 0)
    (hε : ε ≤ η / 2) :
    ∃ j : Fin 2 → P.I, ∃ S : Finset (ZMod N), S ⊆ H ∧ S.Nonempty ∧
      η / (4 * Real.exp b) * N ≤ (S.card : ℝ) ∧
      ∀ h ∈ S, η / (4 * Real.exp b) ≤
        ‖𝔼 n : ZMod N, multiplicativeDerivative f h n *
          star ((P.weight (j 1) n : ℂ) * R.pairAnchoredVector
            (fun k => ((P.anchor j k).val : ℤ)) 0 out ![(h.val : ℤ), (n.val : ℤ)])‖ := by
  classical
  let C := fun (j : Fin 2 → P.I) (h n : ZMod N) => R.pairAnchoredVector
    (fun k => ((P.anchor j k).val : ℤ)) 0 out ![(h.val : ℤ), (n.val : ℤ)]
  let v := fun (j : Fin 2 → P.I) (h n : ZMod N) =>
    (P.weight (j 0) h : ℂ) * ((P.weight (j 1) n : ℂ) * C j h n)
  have hw (i : P.I) (n : ZMod N) : ‖(P.weight i n : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ((P.positive i).unit_interval n).1]
    exact ((P.positive i).unit_interval n).2
  have hv (j : Fin 2 → P.I) (h n : ZMod N) : ‖v j h n‖ ≤ 1 := by
    dsimp [v]
    rw [norm_mul, norm_mul]
    exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (hw _ _)).trans ((mul_le_of_le_one_left (norm_nonneg _) (hw _ _)).trans
        (R.pairAnchoredVector_norm _ _ _ _))
  have heval (h n : ZMod N) :
      (fun k => ((![h, n] k).val : ℤ)) = ![(h.val : ℤ), (n.val : ℤ)] := by
    funext k
    fin_cases k <;> rfl
  have herr : (𝔼 h : ZMod N, 𝔼 n : ZMod N,
      ‖W.eval out (correlationInput (h.val : ℤ) (n.val : ℤ)) - ∑ j, v j h n‖) ≤ η / 2 := by
    have h := (P.approximation 0 out).trans hε
    rw [expect_fin_two] at h
    have hrev : (0 : Fin 2).rev = 1 := by decide
    simpa only [Fin.prod_univ_two, heval, Complex.ofReal_mul, v, C, mul_assoc,
      hrev, Matrix.cons_val_zero, Matrix.cons_val_one] using h
  obtain ⟨j, S, hSH, hS, hsize, hcorr⟩ := exists_dense_row_partition_correlation H
    (multiplicativeDerivative f)
    (fun h n => W.eval out (correlationInput (h.val : ℤ) (n.val : ℤ))) v hη
    (Real.exp_pos b) P.card_bound (multiplicativeDerivative_norm_le_one f hf) hv hmass herr
  refine ⟨j, S, hSH, hS, by simpa only [ZMod.card] using hsize, ?_⟩
  intro h hh
  have hrow : (𝔼 n : ZMod N, multiplicativeDerivative f h n * star (v j h n)) =
      (P.weight (j 0) h : ℂ) *
        (𝔼 n : ZMod N, multiplicativeDerivative f h n * star ((P.weight (j 1) n : ℂ) * C j h n)) := by
    rw [Finset.mul_expect]
    apply Finset.expect_congr rfl
    intro n _
    simp only [v, star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  apply (hcorr h hh).trans
  rw [hrow, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hw _ _)

namespace NativePolynomialOrbitFactors

def HasCorrelatingAnchor (R : NativePolynomialOrbitFactors (pi V.antisymmetricPairModels)
    V.antisymmetricPairPolynomial (piFrequency V.antisymmetricPairFrequencies)
    (fun _ : Fin 2 => (N : ℝ)) r) (f : ZMod N → ℂ) (H : Finset (ZMod N))
    (out : Fin W.outputDim) (b : ℝ) : Prop :=
  ∃ y : Fin 2 → ZMod N, ∃ S : Finset (ZMod N), S ⊆ H ∧ S.Nonempty ∧
    Real.exp (-b) * N ≤ (S.card : ℝ) ∧ ∃ w : ZMod N → ℝ,
      PositiveCyclicNiltest.{0} 1 N b w ∧
      NativeIntegerVectorEquivalence 1 b
        (R.pairAnchoredVector (fun k => ((y k).val : ℤ)) 0)
        (R.pairAnchoredVector (fun k => ((y k).val : ℤ)) 1) ∧
      ∀ h ∈ S, Real.exp (-b) ≤
        ‖𝔼 n : ZMod N, multiplicativeDerivative f h n *
          star ((w n : ℂ) * R.pairAnchoredVector (fun k => ((y k).val : ℤ))
            0 out ![(h.val : ℤ), (n.val : ℤ)])‖

theorem hasCorrelatingAnchor_mono {f : ZMod N → ℂ} {H : Finset (ZMod N)}
    {out : Fin W.outputDim} {a b : ℝ} (h : R.HasCorrelatingAnchor f H out a) (hab : a ≤ b) :
    R.HasCorrelatingAnchor f H out b := by
  obtain ⟨y, S, hSH, hS, hsize, w, hw, hequiv, hcorr⟩ := h
  have he : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (neg_le_neg hab)
  exact ⟨y, S, hSH, hS, (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg N)).trans hsize,
    w, hw.mono le_rfl hab, hequiv.mono hab, fun h hh => he.trans (hcorr h hh)⟩

end NativePolynomialOrbitFactors

end Data

theorem exists_antisymmetric_pair_correlating_anchor :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q r b c t : ℝ}
      {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p}
      {N : ℕ} [NeZero N] {i j : Fin W.outputDim}
      {V : NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 q
        Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => W.antisymmetricKernel i j ((z 0).val : ℤ) ((z 1).val : ℤ))}
      (R : NativePolynomialOrbitFactors (pi V.antisymmetricPairModels)
        V.antisymmetricPairPolynomial (piFrequency V.antisymmetricPairFrequencies)
        (fun _ : Fin 2 => (N : ℝ)) r),
      R.HasPairLocalApproximation b → R.HasPairFrozenReduction c →
      0 ≤ t → p ≤ t → b ≤ t → c ≤ t → Real.exp ((t + C) ^ C) ≤ (N : ℝ) →
      ∀ (f : ZMod N → ℂ) (H : Finset (ZMod N)) (out : Fin W.outputDim),
        (∀ n, ‖f n‖ ≤ 1) → Real.exp (-p) * N ≤ (H.card : ℝ) →
        (∀ h ∈ H, Real.exp (-p) ≤
          ‖𝔼 n : ZMod N, multiplicativeDerivative f h n *
            star (W.eval out (correlationInput (h.val : ℤ) (n.val : ℤ)))‖) →
        R.HasCorrelatingAnchor f H out ((t + C) ^ C) := by
  obtain ⟨A, _, hpartition⟩ := exists_antisymmetric_pair_precise_partition
  let X : Polynomial ℕ := Polynomial.X
  let B := (3 * X + 1 + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (B + 2 * X + 4)
  refine ⟨C, hC, ?_⟩
  intro p q r b c t W N _ i j V R hlocal hred ht hpt hbt hct hN f H out hf hsize hcorr
  classical
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  let d := (3 * t + 1 + A) ^ A
  have htotal : d + 2 * t + 4 ≤ (t + C) ^ C := by
    simpa [B, X, d, Polynomial.eval₂_pow] using hbudget t ht
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hdC : d ≤ (t + C) ^ C := by linarith
  have heq : t + (2 * t + 1) + (A : ℝ) = 3 * t + 1 + A := by ring
  obtain ⟨P⟩ := hpartition R hlocal hred ht (by linarith : 0 ≤ 2 * t + 1) hbt hct
    (by simpa only [heq] using (Real.exp_le_exp.mpr hdC).trans hN)
  have hP : NativePairPartition R d (Real.exp (-(2 * t + 1))) := by
    simpa only [heq] using P
  let η := Real.exp (-(2 * p))
  have hmass : η ≤ 𝔼 h : ZMod N, if h ∈ H then
      ‖𝔼 n : ZMod N, multiplicativeDerivative f h n *
        star (W.eval out (correlationInput (h.val : ℤ) (n.val : ℤ)))‖ else 0 := by
    have hind : (𝔼 h : ZMod N, if h ∈ H then Real.exp (-p) else 0) =
        (H.card : ℝ) * Real.exp (-p) / N := by
      rw [Fintype.expect_eq_sum_div_card]
      simp only [ZMod.card]
      simp
    calc
      η = Real.exp (-p) * Real.exp (-p) := by dsimp [η]; rw [← Real.exp_add]; congr 1; ring
      _ ≤ (H.card : ℝ) * Real.exp (-p) / N := by
        apply (le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos N))).mpr
        nlinarith [mul_le_mul_of_nonneg_right hsize (Real.exp_nonneg (-p))]
      _ = _ := hind.symm
      _ ≤ _ := by
        apply Finset.expect_le_expect
        intro h _
        split_ifs with hh
        · exact hcorr h hh
        · exact le_rfl
  have herror : Real.exp (-(2 * t + 1)) ≤ η / 2 := by
    apply (Real.exp_le_exp.mpr (show -(2 * t + 1) ≤ -(2 * p) - 1 by linarith)).trans
    exact exp_sub_one_le_half_exp _
  obtain ⟨j, S, hSH, hS, hSsize, hScorr⟩ :=
    hP.exists_correlating_anchor out f H hf (Real.exp_pos _) hmass herror
  have hlower : Real.exp (-((t + C) ^ C)) ≤ η / (4 * Real.exp d) := by
    have hfour : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    apply (le_div_iff₀ (by positivity : 0 < 4 * Real.exp d)).mpr
    calc
      _ ≤ Real.exp (-((t + C) ^ C)) * (Real.exp 4 * Real.exp d) := by gcongr
      _ = Real.exp (-((t + C) ^ C) + (4 + d)) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ η := Real.exp_le_exp.mpr (by linarith)
  exact ⟨hP.anchor j, S, hSH, hS,
    (mul_le_mul_of_nonneg_right hlower (Nat.cast_nonneg N)).trans hSsize,
    hP.weight (j 1), (hP.positive (j 1)).mono le_rfl hdC, (hP.equivalence j).mono hdC,
    fun h hh => hlower.trans (hScorr h hh)⟩

end Erdos3

end

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff
  NativePairPartition.finite

theorem exists_common_anchor_approximation :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q r u b ε : ℝ}
      {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p}
      {N : ℕ} [NeZero N] {i j : Fin W.outputDim}
      {V : NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 q
        Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => W.antisymmetricKernel i j ((z 0).val : ℤ) ((z 1).val : ℤ))}
      (R : NativePolynomialOrbitFactors (pi V.antisymmetricPairModels)
        V.antisymmetricPairPolynomial (piFrequency V.antisymmetricPairFrequencies)
        (fun _ : Fin 2 => (N : ℝ)) r),
      0 ≤ r → 0 ≤ u → 0 ≤ b → R.HasOuterValueControl u →
      (P : NativePairPartition R b ε) →
      ∀ (y : Fin 2 → ℤ), (∀ k, |(y k : ℝ)| ≤ (N : ℝ)) → ∀ l : Fin 2,
      ∃ F : Fin 2 → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ,
        (∀ k out a, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1
          ((p + q + r + u + b + C) ^ C) (F k out a))) ∧
        (∀ k out a (x : Fin 2 → ZMod N),
          ‖F k out a (fun z => ((x z).val : ℤ))‖ ≤ 1) ∧
        (∀ k out (x : Fin 2 → ZMod N),
          ∑ a, F k out a (fun z => ((x z).val : ℤ)) *
            R.pairAnchoredVector y l a (fun z => ((x z).val : ℤ)) =
          ∑ cell, ((∏ z, P.weight (cell z) (x z) : ℝ) : ℂ) *
            R.pairAnchoredVector (fun z => ((P.anchor cell z).val : ℤ)) k out
              (fun z => ((x z).val : ℤ))) ∧
        (∀ k out,
          (𝔼 x : Fin 2 → ZMod N,
            ‖W.eval out (correlationInput ((x k).val : ℤ) ((x k.rev).val : ℤ)) -
              ∑ a, F k out a (fun z => ((x z).val : ℤ)) *
                R.pairAnchoredVector y l a (fun z => ((x z).val : ℤ))‖) ≤ ε) := by
  obtain ⟨A, _, hanchor⟩ := exists_antisymmetric_anchor_equivalence
  obtain ⟨B, _, hcommon⟩ := exists_weighted_common_factor
  let X : Polynomial ℕ := Polynomial.X
  let T := X + (X + Polynomial.C A) ^ A + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((T + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro p q r u b ε W N _ i j V R hr hu hb houter P y hy l
  classical
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hq : 0 ≤ q := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  let v := p + q + r + u + b
  let t := v + (v + A) ^ A + 2
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have ht : 2 ≤ t := by
    have ha : 0 ≤ (v + A) ^ A := by positivity
    dsimp [t]
    linarith
  have hbt : b ≤ t := by
    have ha : 0 ≤ (v + A) ^ A := by positivity
    dsimp [t, v]
    linarith
  have hat : (p + q + r + u + A) ^ A ≤ t := by
    calc
      _ ≤ (v + A) ^ A := by
        apply pow_le_pow_left₀ (by positivity)
        dsimp [v]
        linarith
      _ ≤ t := by dsimp [t]; linarith
  have hcost : (t + B) ^ B ≤ (p + q + r + u + b + C) ^ C := by
    simpa [X, T, t, v, Polynomial.eval₂_pow] using hbudget v hv
  let coords (cell : Fin 2 → P.I) (k : Fin 2 × Fin W.outputDim) :=
    R.pairAnchoredVector (fun z => ((P.anchor cell z).val : ℤ)) k.1 k.2
  have hbox (x : Fin 2 → ZMod N) (z : Fin 2) : |(((x z).val : ℤ) : ℝ)| ≤ (N : ℝ) := by
    simp only [Int.cast_natCast]
    rw [abs_of_nonneg (Nat.cast_nonneg ((x z).val))]
    exact Nat.cast_le.mpr (x z).val_lt.le
  have hcross (cell : Fin 2 → P.I) (k : Fin 2 × Fin W.outputDim) (a : Fin W.outputDim) :
      Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 t
        (fun x => coords cell k x * star (R.pairAnchoredVector y l a x))) :=
    ((hanchor R hr hu houter (fun z => ((P.anchor cell z).val : ℤ)) y
      (hbox (P.anchor cell)) hy k.1 l).mono hat).expansion k.2 a
  obtain ⟨F, hF, _, hnorm, hrepr⟩ := hcommon ht
    (by simpa using ht : (Fintype.card (Fin 2) : ℝ) ≤ t)
    (P.card_bound.trans (Real.exp_le_exp.mpr hbt))
    (fun cell z => P.weight (cell z)) coords (R.pairAnchoredVector y l)
    (fun cell z => (P.positive (cell z)).mono le_rfl hbt)
    (sum_productPartitionWeight (fun (_ : Fin 2) a x => P.weight a x) (fun _ => P.total))
    (fun cell k x => R.pairAnchoredVector_norm _ _ _ _)
    (fun a x => R.pairAnchoredVector_norm _ _ _ _)
    (fun x => R.pairFrozenVector_unit l (R.slowValue y) (R.rationalValue y) _)
    hcross
  refine ⟨fun k out => F (k, out), ?_, ?_, ?_, ?_⟩
  · intro k out a
    exact ⟨(Classical.choice (hF (k, out) a)).mono hcost⟩
  · intro k out a x
    exact hnorm (k, out) a x
  · intro k out x
    exact hrepr (k, out) x
  · intro k out
    simpa only [hrepr] using P.approximation k out

end Erdos3

end

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

namespace NativePolynomialOrbitFactors

variable {p q r : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p} {i j : Fin W.outputDim}
  {V : NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 q
    Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.antisymmetricKernel i j ((z 0).val : ℤ) ((z 1).val : ℤ))}
  (R : NativePolynomialOrbitFactors (pi V.antisymmetricPairModels)
    V.antisymmetricPairPolynomial (piFrequency V.antisymmetricPairFrequencies)
    (fun _ : Fin 2 => (N : ℝ)) r)

variable
  [TopologicalSpace (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
  [T2Space (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
  [TopologicalSpace (ℝ ⊗[ℚ]
    (pi V.antisymmetricPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ]
    (pi V.antisymmetricPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ]
    (pi V.antisymmetricPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra)]
  [T2Space (ℝ ⊗[ℚ]
    (pi V.antisymmetricPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra)]

def HasVerticalCorrelatingAnchor (f : ZMod N → ℂ) (H : Finset (ZMod N))
    (out : Fin W.outputDim) (b : ℝ) : Prop :=
  ∃ y : Fin 2 → ZMod N, ∃ S : Finset (ZMod N), S ⊆ H ∧ S.Nonempty ∧
    Real.exp (-b) * N ≤ (S.card : ℝ) ∧ ∃ w : ZMod N → ℝ,
      PositiveCyclicNiltest.{0} 1 N b w ∧
      ∃ M : R.FrozenMiddleRealization
          (R.slowValue (fun k => ((y k).val : ℤ)))
          (R.rationalValue (fun k => ((y k).val : ℤ))) b,
        ∃ U : Fin 2 → M.model.UnitVerticalObservable
            (M.model.filtration.realification.subgroup (∑ k, mixedCorrelationDegree 1 k))
            (Fin W.outputDim) b,
          (∀ k, (U k).frequency = R.pairMiddleFrequency) ∧
          (∀ k l x, (U k).observable l (QuotientGroup.mk
            (M.model.filtration.realification.polynomialOrbitEval (fun _ => 1) x M.orbit)) =
              R.pairAnchoredVector (fun k => ((y k).val : ℤ)) k l x) ∧
          NativeIntegerVectorEquivalence 1 b
            (R.pairAnchoredVector (fun k => ((y k).val : ℤ)) 0)
            (R.pairAnchoredVector (fun k => ((y k).val : ℤ)) 1) ∧
          ∀ h ∈ S, Real.exp (-b) ≤
            ‖𝔼 n : ZMod N, multiplicativeDerivative f h n *
              star ((w n : ℂ) * (U 0).observable out (QuotientGroup.mk
                (M.model.filtration.realification.polynomialOrbitEval (fun _ => 1)
                  ![(h.val : ℤ), (n.val : ℤ)] M.orbit)))‖

end NativePolynomialOrbitFactors

theorem exists_correlating_vertical_pair :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q r b : ℝ}
      {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p}
      {N : ℕ} [NeZero N] {i j : Fin W.outputDim}
      {V : NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 q
        Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => W.antisymmetricKernel i j ((z 0).val : ℤ) ((z 1).val : ℤ))}
      (R : NativePolynomialOrbitFactors (pi V.antisymmetricPairModels)
        V.antisymmetricPairPolynomial (piFrequency V.antisymmetricPairFrequencies)
        (fun _ : Fin 2 => (N : ℝ)) r)
      [TopologicalSpace (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
      [T2Space (ℝ ⊗[ℚ] V.AntisymmetricPairAlgebra)]
      [TopologicalSpace (ℝ ⊗[ℚ]
        (pi V.antisymmetricPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ]
        (pi V.antisymmetricPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ]
        (pi V.antisymmetricPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra)]
      [T2Space (ℝ ⊗[ℚ]
        (pi V.antisymmetricPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra)],
      0 ≤ r → 0 ≤ b → R.HasPairFrozenReduction b →
      ∀ (f : ZMod N → ℂ) (H : Finset (ZMod N)) (out : Fin W.outputDim),
        R.HasCorrelatingAnchor f H out b →
        R.HasVerticalCorrelatingAnchor f H out ((p + q + r + b + C) ^ C) := by
  obtain ⟨A, _, hmodel⟩ := exists_antisymmetric_pair_middle_model
  let X : Polynomial ℕ := Polynomial.X
  let B := X + (X + (X + 2) ^ 2 + 3) + 4
  let D := (X + Polynomial.C A) ^ A
  let P := (B + 2) ^ 2 + B + (B + (B ^ 2 + B + 3) ^ 2) + B ^ 2 + 4
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (X + D + (P + D + 4 + (X + D + 2) ^ 4))
  refine ⟨C, hC, ?_⟩
  intro p q r b W N _ i j V R _ _ _ _ _ _ _ _ hr hb hred f H out hanchor
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hq : 0 ≤ q := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  let v := p + q + r + b
  let B₀ := v + raisedNiltestBudget v + 4
  let d := (v + A) ^ A
  let z := productNiltestBudget B₀ + d + 4 + (v + d + 2) ^ 4
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hB : 0 ≤ B₀ := by dsimp [B₀, raisedNiltestBudget]; positivity
  have hz : 0 ≤ z := by
    dsimp [z]
    unfold productNiltestBudget productObservableLipBudget
    positivity
  have hsum : v + d + z ≤ (p + q + r + b + C) ^ C := by
    simpa [X, B, D, P, v, B₀, d, z, raisedNiltestBudget,
      productNiltestBudget, productObservableLipBudget, Polynomial.eval₂_pow] using hbudget v hv
  have hbC : b ≤ (p + q + r + b + C) ^ C := by dsimp [v] at hsum; linarith
  have hdC : d ≤ (p + q + r + b + C) ^ C := by linarith
  have hzC : z ≤ (p + q + r + b + C) ^ C := by linarith
  obtain ⟨u, hu, hub, houter, _hfreeze⟩ := hred
  obtain ⟨y, S, hSH, hS, hdensity, w, hw, hequiv, hcorr⟩ := hanchor
  have hy : ∀ k : Fin 2, |(((y k).val : ℤ) : ℝ)| ≤ (N : ℝ) := by
    intro k
    change |((y k).val : ℝ)| ≤ (N : ℝ)
    rw [abs_of_nonneg (Nat.cast_nonneg ((y k).val))]
    exact Nat.cast_le.mpr (y k).val_lt.le
  obtain ⟨M, _hMc, _hMe⟩ := hmodel R hr hu houter (fun k => ((y k).val : ℤ)) hy
  let c := (p + q + r + u + A) ^ A
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hcd : c ≤ d := by
    apply pow_le_pow_left₀ (by positivity)
    dsimp [v]
    linarith
  have hpqv : p + q ≤ v := by dsimp [v]; linarith
  have hpv : p ≤ v := by dsimp [v]; linarith
  have hpair : antisymmetricPairBudget p q ≤ B₀ := by
    dsimp [antisymmetricPairBudget, B₀, raisedNiltestBudget]
    gcongr
  have hpair0 : 0 ≤ antisymmetricPairBudget p q :=
    (by norm_num : (0 : ℝ) ≤ 4).trans V.antisymmetricPairBudget_four_le
  have hprod : productNiltestBudget (antisymmetricPairBudget p q) ≤ productNiltestBudget B₀ := by
    unfold productNiltestBudget productObservableLipBudget
    gcongr
  have hvcost : pairMiddleVerticalBudget p q c ≤ z := by
    dsimp [pairMiddleVerticalBudget, z]
    gcongr
  let M' := M.mono (hcd.trans hdC)
  let U : Fin 2 → M'.model.UnitVerticalObservable
      (M'.model.filtration.realification.subgroup (∑ k, mixedCorrelationDegree 1 k))
      (Fin W.outputDim) ((p + q + r + b + C) ^ C) :=
    fun k => (M.pairMiddleVertical hc k).mono (hvcost.trans hzC)
  have heval (k l x) : (U k).observable l (QuotientGroup.mk
      (M'.model.filtration.realification.polynomialOrbitEval (fun _ => 1) x M'.orbit)) =
      R.pairAnchoredVector (fun k => ((y k).val : ℤ)) k l x :=
    M.pairMiddleVertical_eval hc k l x
  have hexp : Real.exp (-((p + q + r + b + C) ^ C)) ≤ Real.exp (-b) :=
    Real.exp_le_exp.mpr (neg_le_neg hbC)
  refine ⟨y, S, hSH, hS, (mul_le_mul_of_nonneg_right hexp (Nat.cast_nonneg N)).trans hdensity,
    w, hw.mono le_rfl hbC, M', U, fun _ => rfl, heval, hequiv.mono hbC, ?_⟩
  intro h hh
  apply hexp.trans
  simpa only [heval] using hcorr h hh

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AntisymmetricPairProjectionBounds
noncomputable section
namespace OAI

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

theorem exists_antisymmetric_pair_projection_control :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q r : ℝ}
      {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p}
      {N : ℕ} [NeZero N] {i j : Fin W.outputDim}
      {V : NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 q
        Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => W.antisymmetricKernel i j ((z 0).val : ℤ) ((z 1).val : ℤ))}
      (R : NativePolynomialOrbitFactors (pi V.antisymmetricPairModels)
        V.antisymmetricPairPolynomial (piFrequency V.antisymmetricPairFrequencies)
        (fun _ : Fin 2 => (N : ℝ)) r), 0 ≤ r →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + q + r + C) ^ C) ∧
        ∀ k : Fin 2,
          W.model.filtration.PolynomialRationalGrid W.model.basis (fun _ : Fin 2 => 1) m
            (V.antisymmetricPairPolynomialMap k R.rational) ∧
          W.model.filtration.PolynomialSlowBound W.model.basis (fun _ : Fin 2 => 1)
            (fun _ => (N : ℝ)) (Real.exp ((p + q + r + C) ^ C))
              (V.antisymmetricPairPolynomialMap k R.slow) := by
  obtain ⟨a, _, hcontrol⟩ := exists_native_orbit_coefficient_control
  let X : Polynomial ℕ := Polynomial.X
  let B := X + (X + (X + 2) ^ 2 + 3) + 4
  let T := (B + 2) ^ 2 + B + (B + (B ^ 2 + B + 3) ^ 2) + B ^ 2 + 4 + X + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((T + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro p q r W N _ i j V R hr
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hq : 0 ≤ q := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  let u := p + q + r
  let b := u + raisedNiltestBudget u + 4
  let t := productNiltestBudget b + u + 2
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hpqu : p + q ≤ u := le_add_of_nonneg_right hr
  have hb : 0 ≤ b := by dsimp [b, raisedNiltestBudget]; positivity
  have hprod : 0 ≤ productNiltestBudget b := by
    unfold productNiltestBudget productObservableLipBudget
    positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hrt : r ≤ t := by dsimp [t, u]; linarith
  have hBt : antisymmetricPairBudget p q ≤ b := by
    dsimp [antisymmetricPairBudget, b, raisedNiltestBudget]
    gcongr
  have hB0 : 0 ≤ antisymmetricPairBudget p q :=
    (by norm_num : (0 : ℝ) ≤ 4).trans V.antisymmetricPairBudget_four_le
  have hprodmono : productNiltestBudget (antisymmetricPairBudget p q) ≤ productNiltestBudget b := by
    unfold productNiltestBudget productObservableLipBudget
    gcongr
  have htest : productNiltestBudget (antisymmetricPairBudget p q) ≤ t :=
    hprodmono.trans (by dsimp [t]; linarith)
  let D := pi V.antisymmetricPairModels
  have hD : D.GeometryComplexityLE t := by
    apply (pi_geometry V.antisymmetricPairModels hB0
      (by simpa using (show (3 : ℝ) ≤ antisymmetricPairBudget p q from
        (by norm_num : (3 : ℝ) ≤ 4).trans V.antisymmetricPairBudget_four_le))
      (fun k => (V.antisymmetricPairTests_complexity k).1)).mono D
    exact (productNiltestBudget_geometry hB0).trans htest
  have hcost : (t + a) ^ a ≤ (p + q + r + C) ^ C := by
    simpa [X, B, T, t, b, u, raisedNiltestBudget, productNiltestBudget,
      productObservableLipBudget, Polynomial.eval₂_pow] using hbudget u hu
  have hN : ∀ _k : Fin 2, (0 : ℝ) < N := fun _ => Nat.cast_pos.mpr (NeZero.pos N)
  obtain ⟨m, hm, hmb, hrat, hslow⟩ := hcontrol (R.mono hrt hN) ht hD hN
  refine ⟨m, hm, hmb.trans (Real.exp_le_exp.mpr hcost), ?_⟩
  intro k
  have hs := NilpotentLieFiltration.realPolynomialGroupMap_slow D.basis W.model.basis
    (V.antisymmetricPairProjection k) (V.antisymmetricPairCoordinateIndex k)
    (V.antisymmetricPairProjection_repr k) D.filtration W.model.filtration
    (V.antisymmetricPairProjection_layers k) (fun _ : Fin 2 => 1)
    (fun _ => (N : ℝ)) (Real.exp ((t + a) ^ a)) R.slow hslow
  exact ⟨NilpotentLieFiltration.realPolynomialGroupMap_rational D.basis W.model.basis
      (V.antisymmetricPairProjection k) (V.antisymmetricPairCoordinateIndex k)
      (V.antisymmetricPairProjection_repr k) D.filtration W.model.filtration
      (V.antisymmetricPairProjection_layers k) (fun _ : Fin 2 => 1) m R.rational hrat,
    W.model.filtration.polynomialSlowBound_mono W.model.basis (fun _ : Fin 2 => 1)
      (fun _ => (N : ℝ)) hN (Real.exp_le_exp.mpr hcost) _ hs⟩

namespace NativePolynomialOrbitFactors

variable {p q r : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p} {i j : Fin W.outputDim}
  {V : NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 q
    Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.antisymmetricKernel i j ((z 0).val : ℤ) ((z 1).val : ℤ))}
  (R : NativePolynomialOrbitFactors (pi V.antisymmetricPairModels)
    V.antisymmetricPairPolynomial (piFrequency V.antisymmetricPairFrequencies)
    (fun _ : Fin 2 => (N : ℝ)) r)

def HasPairProjectionControl (b : ℝ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp b ∧ ∀ k : Fin 2,
    W.model.filtration.PolynomialRationalGrid W.model.basis (fun _ : Fin 2 => 1) m
      (V.antisymmetricPairPolynomialMap k R.rational) ∧
    W.model.filtration.PolynomialSlowBound W.model.basis (fun _ : Fin 2 => 1)
      (fun _ => (N : ℝ)) (Real.exp b) (V.antisymmetricPairPolynomialMap k R.slow)

theorem hasPairProjectionControl_mono {a b : ℝ} (h : R.HasPairProjectionControl a) (hab : a ≤ b) :
    R.HasPairProjectionControl b := by
  obtain ⟨m, hm, hmb, hproj⟩ := h
  refine ⟨m, hm, hmb.trans (Real.exp_le_exp.mpr hab), ?_⟩
  intro k
  exact ⟨(hproj k).1, W.model.filtration.polynomialSlowBound_mono W.model.basis
    (fun _ : Fin 2 => 1) (fun _ => (N : ℝ)) (fun _ => by exact_mod_cast NeZero.pos N)
    (Real.exp_le_exp.mpr hab) _ (hproj k).2⟩

end NativePolynomialOrbitFactors

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.MixedPairComparison
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct

theorem HasLowerRankOrbitFamily.reindex {L I σ τ τ' : Type*}
    [LieRing L] [LieAlgebra ℚ L] [Fintype I] {s r d : ℕ}
    {D : RationalFilteredNilmanifold L s d} {R : D.DegreeRankStructure (r + 1)}
    {w : σ → ℕ} {f : τ → I → (σ → ℤ) → ℂ} {p : ℝ}
    (h : D.HasLowerRankOrbitFamily R w f p) (j : τ' → τ) :
    D.HasLowerRankOrbitFamily R w (fun t => f (j t)) p := by
  obtain ⟨n, hn, Q, U, hUc, hK⟩ := h
  refine ⟨n, hn, Q, U, hUc, ?_⟩
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (L ⧸ R.filtration.layerIdeal s (r + 1)))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ R.filtration.layerIdeal s (r + 1))) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 Q.basis
  obtain ⟨K, hKn, hKc, hKu, a, ha0, ha⟩ := hK
  exact ⟨K, hKn, hKc, hKu, (fun t => a (j t)),
    (fun t => ha0 (j t)), fun t i x => ha (j t) i x⟩

end Erdos3.RationalFilteredNilmanifold

namespace Erdos3.NativeRankRelation.CommonData

open Module VectorPolynomial RationalFilteredNilmanifold
open scoped BigOperators TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P Q : ℝ} {f : ZMod N → ℂ}
  {W : NativeCorrelationStructure s (r + 1) N b f} {out : Fin W.family.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W.family out H p q} (D : R.CommonData P)
  (E : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s
    (finrank ℚ D.CoefficientFreeLieAlgebra))
  (T : E.DegreeRankStructure (r + 1)) (hbQ : b ≤ Q) (hT : T.ComplexityLE Q)
  [TopologicalSpace (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [T2Space (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  (V : E.UnitVerticalObservable (T.realSubgroup s (r + 1)) (Fin W.family.outputDim) Q)
  (g : ZMod N → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
  (hg : ∀ h, E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (g h) = 1)
  {out' : Fin W.family.outputDim} {H' : Finset (ZMod N)} {p' q' P' : ℝ}
  {R' : NativeRankRelation (W.replacementFamily E T hbQ hT V g hg) out' H' p' q'}
  (D' : R'.CommonData P')

def CorrelatedLocalMarkedFamily (hs : 2 ≤ s) : Prop :=
    let Λ := (P' + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s
    let C := sharedFreeCorrelationBudget s hs P'
    let B := P' + Λ + C
    let Qc := C + sharedFreeComparisonBasisBudget Q P' + 2
    let S := D.comparisonCoefficientSpace E T hbQ hT V g hg D'
    ∃ J ⊆ H', J.Nonempty ∧ Real.exp (-((B + 4) ^ 7)) * N ≤ (J.card : ℝ) ∧
      ∃ t : ℕ, (t : ℝ) ≤ Λ ∧ ∃ (h₀ : ZMod N) (u c : Fin t → ℝ)
        (x : ∀ j : Fin s, (D.coefficientFreeSpan j).baseChange ℝ)
        (y : ∀ j : Fin s, Fin t → (D.dependentFreeSpan j).baseChange ℝ),
        (∀ i, u i ∈ Set.Ico (0 : ℝ) 1) ∧
        (∀ i, ∃ k : ℤ, (N : ℝ) * u i = (k : ℝ)) ∧
        (∀ i, |c i| ≤ properCyclicCoordinateBound t (Real.exp (-B)) + 1 / 16) ∧
        ∃ A K U : {h // h ∈ J} → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1),
          (∀ h : {h // h ∈ J},
            (∀ i, |affineCyclicTorusLocalLift u c h₀ h.val i| ≤ 1 / 16) ∧
            (A h).log = positiveUnivariate (fun j => (x j).val +
              ∑ i, affineCyclicTorusLocalLift u c h₀ h.val i • (y j i).val) ∧
            E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (A h) = 1 ∧
            E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (K h) = 1 ∧
            E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (U h) = 1 ∧
            (∀ j : Fin s,
              coefficients (K h).log (Finsupp.single () (j.val + 1)) ∈
                (T.filtration.layer (j.val + 1) 2).baseChange ℝ ∧
              coefficients (U h).log (Finsupp.single () (j.val + 1)) ∈
                (fourPetalSpace (D.dependentFreeSpan j)
                  (fourRefinedRelation (D.coefficientFreeSpan j) (D.dependentFreeSpan j)
                    (D'.coefficientFourSpace ⟨j.val + 1, by omega⟩))).baseChange ℝ) ∧
            ∀ n : ℤ,
              (markedShiftEval D.coefficientFreeFiltration D.coefficientFreeGenerator
                D.coefficientWeight D.coefficientIsDependent t
                  (fun i => (-affineCyclicTorusCarry u c h₀ h.val i : ℤ))).baseChange ℝ
                    (D.localAffineMarkedLift t x y u c h₀ h.val n) =
                      (E.filtration.realification.polynomialOrbitEval
                        (fun _ : Unit => 1) (fun _ => n) (A h)).coord) ∧
          ∃ Δ : Subgroup E.filtration.Group, Δ ≤ E.lattice ∧
            (Δ.subgroupOf E.lattice).Characteristic ∧ (Δ.subgroupOf E.lattice).Normal ∧
            (Δ.subgroupOf E.lattice).FiniteIndex ∧ (Δ.relIndex E.lattice : ℝ) ≤ Real.exp C ∧
            ∃ (l : ℕ) (hl : 0 < l)
              (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates E.basis Δ)
              (hout : bchSubgroupCoordinates E.basis Δ ⊆ denominatorGrid l),
              (T.withLattice Δ l hl hin hout).ComplexityLE C ∧
              ∃ V₁ : (E.withLattice Δ l hl hin hout).UnitVerticalObservable
                  ((T.withLattice Δ l hl hin hout).realSubgroup s (r + 1)) (Fin W.family.outputDim) C,
                V₁.frequency = V.frequency ∧
                (∀ h : {h // h ∈ J}, Nonempty (NativeVectorCorrelation (s - 1) N C
                  (W.replacedRankResidual h.val (fun i z => V₁.observable i (QuotientGroup.mk
                    (E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
                      (fun _ => (z.val : ℤ)) (A h * K h * U h))))))) ∧
                ∃ M : RationalFilteredNilmanifold (SubspaceFreeLift.Algebra S (r + 1)) s
                    (finrank ℚ (SubspaceFreeLift.Algebra S (r + 1))),
                  ∃ Tm : M.DegreeRankStructure (r + 1),
                    Tm.filtration = SubspaceFreeLift.filtration S T.filtration.rank_le_degree ∧
                    Tm.ComplexityLE ((Qc + nativePairModelConstant s) ^ nativePairModelConstant s) ∧
                    M.HasLowerRankOrbitFamily Tm (fun _ : Unit => 1)
                      (fun h (i : Fin W.family.outputDim × Fin W.family.outputDim) z =>
                        V₁.observable i.1 (QuotientGroup.mk
                          (E.filtration.realification.polynomialOrbitEval
                            (fun _ : Unit => 1) z (A h * K h * U h))) *
                        star (V₁.observable i.2 (QuotientGroup.mk
                          (E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) z (A h)))))
                      (nativeLowerPairModelBudget s Qc)

theorem CorrelatedAffineComparison.localMarkedFamily
    (hs : 2 ≤ s) (hP' : 0 ≤ P')
    (hdense : Real.exp (-P') * N ≤ (H'.card : ℝ))
    (h : D.CorrelatedAffineComparison E T hbQ hT V g hg D' hs) :
    D.CorrelatedLocalMarkedFamily E T hbQ hT V g hg D' hs := by
  classical
  let Λ := (P' + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s
  let C := sharedFreeCorrelationBudget s hs P'
  let B := P' + Λ + C
  obtain ⟨J, hJH, hJ, hJcard, t, radius, η, h₀, Γ, α, β,
    ht, hinj, hΓ0, hΓ, hα, hβ, v, A, K, U, hdata,
    Δ, hΔ, hchar, hnormal, hfinite, hindex, l, hl, hin, hout,
    hRank, V₁, hfreq, hcorr, M, Tm, hTm, hTmc, hfamily⟩ := h
  have hΛ : 0 ≤ Λ := pow_nonneg (add_nonneg hP' (Nat.cast_nonneg _)) _
  have hC : 0 ≤ C :=
    (show 0 ≤ sharedFreeCorrelationInput s P' by
      linarith only [(sharedFreeCorrelationInput_bounds s hP' le_rfl hP').1]).trans
        (sharedFreeCorrelationInput_le_budget s hs hP')
  have hB : 0 ≤ B := add_nonneg (add_nonneg hP' hΛ) hC
  have htB : (t : ℝ) ≤ B := ht.trans (by dsimp only [B]; linarith only [hP', hC])
  have hJB : Real.exp (-B) * N ≤ (J.card : ℝ) := by
    calc
      _ = Real.exp (-(Λ + C)) * (Real.exp (-P') * N) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        dsimp only [B]
        ring
      _ ≤ Real.exp (-(Λ + C)) * H'.card :=
        mul_le_mul_of_nonneg_left hdense (Real.exp_pos _).le
      _ ≤ _ := hJcard
  let v' (h : ZMod N) := if hh : h ∈ J then v ⟨h, hh⟩ else 0
  let A' (h : ZMod N) := if hh : h ∈ J then (A ⟨h, hh⟩).log else 0
  have hv' (h : ZMod N) (hh : h ∈ J) : ∀ i, |v' h i| ≤ (radius i : ℤ) := by
    simpa only [v', dite_eq_left hh] using (hdata ⟨h, hh⟩).1
  have hrep' (h : ZMod N) (hh : h ∈ J) : h = h₀ + η (v' h) := by
    simpa only [v', dite_eq_left hh] using (hdata ⟨h, hh⟩).2.1
  have hA' (h : ZMod N) (hh : h ∈ J) :
      A' h = Γ.log + positiveUnivariate (fun j => α j + ∑ i, (v' h i : ℝ) • β i j) := by
    simpa only [A', v', dite_eq_left hh] using (hdata ⟨h, hh⟩).2.2.1
  have hΓzero : coefficients Γ.log 0 = 0 := by
    have he := congrArg NilpotentLieBCHGroup.coord hΓ0
    simpa only [E.filtration.realification.polynomialOrbitEval_coord, Pi.zero_apply,
      Int.cast_zero, eval_zero_eq_coefficient, NilpotentLieBCHGroup.coord_one] using he
  have hΓmem (j : Fin s) : coefficients Γ.log (Finsupp.single () (j.val + 1)) ∈
      (D.coefficientFreeSpan j).baseChange ℝ :=
    Submodule.baseChange_mono ℝ
      (refined_firstProjection_le_common _ _ (D.dependentFreeSpan_le_coefficientFreeSpan j) _) (hΓ j)
  obtain ⟨J₁, hJ₁J, hJ₁, hcard, u, c, x, y, hu, hperiod, hc, hlocal⟩ :=
    D.exists_common_local_marked_family hB htB η radius hinj h₀ J hJ hJB v' hv' hrep'
      A' Γ.log Γ.degreeLE hΓzero hΓmem α β (fun j => (hα j).1) (fun i j => (hβ i j).1) hA'
  let lift (h : {h // h ∈ J₁}) : {h // h ∈ J} := ⟨h.val, hJ₁J h.property⟩
  refine ⟨J₁, (fun h hh => hJH (hJ₁J hh)), hJ₁, hcard, t, ht,
    h₀, u, c, x, y, hu, hperiod, hc, (fun h => A (lift h)), (fun h => K (lift h)),
    (fun h => U (lift h)), ?_, Δ, hΔ, hchar, hnormal, hfinite, hindex,
    l, hl, hin, hout, hRank, V₁, hfreq, (fun h => hcorr (lift h)), M, Tm, hTm, hTmc, ?_⟩
  · intro h
    obtain ⟨hsmall, hpoly, heval⟩ := hlocal h.val h.property
    have hAA : A' h.val = (A (lift h)).log := by simp only [A', dite_eq_left (hJ₁J h.property), lift]
    rw [hAA] at hpoly heval
    obtain ⟨_, _, _, hA0, hK0, hU0, hKU⟩ := hdata (lift h)
    refine ⟨hsmall, hpoly, hA0, hK0, hU0, hKU, ?_⟩
    intro n
    exact heval n
  · exact hfamily.reindex lift

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3

noncomputable def localCoveredInducedBudget (s : ℕ) (hs : 2 ≤ s) (q p : ℝ) : ℝ :=
  let Z := q + (p + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s +
    sharedFreeCorrelationBudget s hs p + 2
  let C := (NativeRankRelation.CommonData.exists_covered_induced_correlation_family s (by omega)).choose
  (Z + C) ^ C

end Erdos3

namespace Erdos3.NativeRankRelation.CommonData

open Module VectorPolynomial RationalFilteredNilmanifold
open scoped BigOperators TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P Q : ℝ} {f : ZMod N → ℂ}
  {W : NativeCorrelationStructure s (r + 1) N b f} {out : Fin W.family.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W.family out H p q} (D : R.CommonData P)
  (E : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s
    (finrank ℚ D.CoefficientFreeLieAlgebra))
  (T : E.DegreeRankStructure (r + 1)) (hbQ : b ≤ Q) (hT : T.ComplexityLE Q)
  [TopologicalSpace (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [T2Space (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  (V : E.UnitVerticalObservable (T.realSubgroup s (r + 1)) (Fin W.family.outputDim) Q)
  (g : ZMod N → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
  (hg : ∀ h, E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (g h) = 1)
  {out' : Fin W.family.outputDim} {H' : Finset (ZMod N)} {p' q' P' : ℝ}
  {R' : NativeRankRelation (W.replacementFamily E T hbQ hT V g hg) out' H' p' q'}
  (D' : R'.CommonData P')

def CorrelatedLocalInducedFamily (hs : 2 ≤ s) (Bound : ℝ) : Prop :=
    let Λ := (P' + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s
    let C := sharedFreeCorrelationBudget s hs P'
    let B := P' + Λ + C
    let Qc := C + sharedFreeComparisonBasisBudget Q P' + 2
    let S := D.comparisonCoefficientSpace E T hbQ hT V g hg D'
    ∃ J ⊆ H', J.Nonempty ∧ Real.exp (-((B + 4) ^ 7)) * N ≤ (J.card : ℝ) ∧
      ∃ t : ℕ, (t : ℝ) ≤ Λ ∧ ∃ (h₀ : ZMod N) (u c : Fin t → ℝ)
        (x : ∀ j : Fin s, (D.coefficientFreeSpan j).baseChange ℝ)
        (y : ∀ j : Fin s, Fin t → (D.dependentFreeSpan j).baseChange ℝ),
        (∀ i, u i ∈ Set.Ico (0 : ℝ) 1) ∧
        (∀ i, ∃ k : ℤ, (N : ℝ) * u i = (k : ℝ)) ∧
        (∀ i, |c i| ≤ properCyclicCoordinateBound t (Real.exp (-B)) + 1 / 16) ∧
        ∃ A K U : {h // h ∈ J} → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1),
          (∀ h : {h // h ∈ J},
            (∀ i, |affineCyclicTorusLocalLift u c h₀ h.val i| ≤ 1 / 16) ∧
            (A h).log = positiveUnivariate (fun j => (x j).val +
              ∑ i, affineCyclicTorusLocalLift u c h₀ h.val i • (y j i).val) ∧
            E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (A h) = 1 ∧
            E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (K h) = 1 ∧
            E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (U h) = 1 ∧
            (∀ j : Fin s,
              coefficients (K h).log (Finsupp.single () (j.val + 1)) ∈
                (T.filtration.layer (j.val + 1) 2).baseChange ℝ ∧
              coefficients (U h).log (Finsupp.single () (j.val + 1)) ∈
                (fourPetalSpace (D.dependentFreeSpan j)
                  (fourRefinedRelation (D.coefficientFreeSpan j) (D.dependentFreeSpan j)
                    (D'.coefficientFourSpace ⟨j.val + 1, by omega⟩))).baseChange ℝ) ∧
            ∀ n : ℤ,
              (markedShiftEval D.coefficientFreeFiltration D.coefficientFreeGenerator
                D.coefficientWeight D.coefficientIsDependent t
                  (fun i => (-affineCyclicTorusCarry u c h₀ h.val i : ℤ))).baseChange ℝ
                    (D.localAffineMarkedLift t x y u c h₀ h.val n) =
                      (E.filtration.realification.polynomialOrbitEval
                        (fun _ : Unit => 1) (fun _ => n) (A h)).coord) ∧
          ∃ Δ : Subgroup E.filtration.Group, Δ ≤ E.lattice ∧
            (Δ.subgroupOf E.lattice).Characteristic ∧ (Δ.subgroupOf E.lattice).Normal ∧
            (Δ.subgroupOf E.lattice).FiniteIndex ∧ (Δ.relIndex E.lattice : ℝ) ≤ Real.exp C ∧
            ∃ (l : ℕ) (hl : 0 < l)
              (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates E.basis Δ)
              (hout : bchSubgroupCoordinates E.basis Δ ⊆ denominatorGrid l),
              (T.withLattice Δ l hl hin hout).ComplexityLE C ∧
              ∃ V₁ : (E.withLattice Δ l hl hin hout).UnitVerticalObservable
                  ((T.withLattice Δ l hl hin hout).realSubgroup s (r + 1)) (Fin W.family.outputDim) C,
                V₁.frequency = V.frequency ∧
                (∀ h : {h // h ∈ J}, Nonempty (NativeVectorCorrelation (s - 1) N C
                  (W.replacedRankResidual h.val (fun i z => V₁.observable i (QuotientGroup.mk
                    (E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
                      (fun _ => (z.val : ℤ)) (A h * K h * U h))))))) ∧
                (∃ hCZ : C ≤ Q + Λ + C + 2,
                  D.HasCoveredInducedCorrelationFamily (degree := s - 1)
                    t (E.withLattice Δ l hl hin hout) (T.withLattice Δ l hl hin hout)
                    (V₁.mono hCZ) x y u c h₀ (fun h : {h // h ∈ J} => h.val)
                    A (fun h => A h * K h * U h)
                    (fun h i z => multiplicativeDerivative f h.val z *
                      star (W.mixed.evalCyclic N i (correlationInput h.val z))) Bound) ∧
                ∃ M : RationalFilteredNilmanifold (SubspaceFreeLift.Algebra S (r + 1)) s
                    (finrank ℚ (SubspaceFreeLift.Algebra S (r + 1))),
                  ∃ Tm : M.DegreeRankStructure (r + 1),
                    Tm.filtration = SubspaceFreeLift.filtration S T.filtration.rank_le_degree ∧
                    Tm.ComplexityLE ((Qc + nativePairModelConstant s) ^ nativePairModelConstant s) ∧
                    M.HasLowerRankOrbitFamily Tm (fun _ : Unit => 1)
                      (fun h (i : Fin W.family.outputDim × Fin W.family.outputDim) z =>
                        V₁.observable i.1 (QuotientGroup.mk
                          (E.filtration.realification.polynomialOrbitEval
                            (fun _ : Unit => 1) z (A h * K h * U h))) *
                        star (V₁.observable i.2 (QuotientGroup.mk
                          (E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) z (A h)))))
                      (nativeLowerPairModelBudget s Qc)

theorem CorrelatedLocalMarkedFamily.induce
    (B₀ : D.CoefficientBases Q) (F : FreeCoordinateFrame E.basis Q)
    (hTfil : T.filtration = D.coefficientFreeFiltration)
    (hfreq : V.frequency = B₀.freeFrequency D)
    (hs : 2 ≤ s) (hP' : 0 ≤ P')
    (hlocal : D.CorrelatedLocalMarkedFamily E T hbQ hT V g hg D' hs) :
    let Z := Q + (P' + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s +
      sharedFreeCorrelationBudget s hs P' + 2
    let C := (exists_covered_induced_correlation_family s (by omega)).choose
    D.CorrelatedLocalInducedFamily E T hbQ hT V g hg D' hs ((Z + C) ^ C) := by
  intro Z Cout
  obtain ⟨J, hJH, hJ, hJcard, t, ht, h₀, u, c, x, y, hu, hperiod, hc,
    A, K, U, hdata, Δ, hΔ, hchar, hnormal, hfinite, hindex, l, hl, hin, hout,
    hRank, V₁, hVfreq, hcorr, M, Tm, hTm, hTmc, hfamily⟩ := hlocal
  let Λ := (P' + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s
  let Cc := sharedFreeCorrelationBudget s hs P'
  have hQ : 0 ≤ Q := (Nat.cast_nonneg W.family.dim).trans (W.family.complexity.1.1.trans hbQ)
  have hΛ : 0 ≤ Λ := by dsimp [Λ]; positivity
  have hCc : 0 ≤ Cc :=
    (show 0 ≤ sharedFreeCorrelationInput s P' by
      linarith only [(sharedFreeCorrelationInput_bounds s hP' le_rfl hP').1]).trans
        (sharedFreeCorrelationInput_le_budget s hs hP')
  have hCZ : Cc ≤ Z := by
    change Cc ≤ Q + Λ + Cc + 2
    linarith
  have hQZ : Q ≤ Z := by
    change Q ≤ Q + Λ + Cc + 2
    linarith
  have hΛZ : Λ ≤ Z := by
    change Λ ≤ Q + Λ + Cc + 2
    linarith
  have hZ : 0 ≤ Z := hCc.trans hCZ
  refine ⟨J, hJH, hJ, hJcard, t, ht, h₀, u, c, x, y, hu, hperiod, hc,
    A, K, U, hdata, Δ, hΔ, hchar, hnormal, hfinite, hindex, l, hl, hin, hout,
    hRank, V₁, hVfreq, hcorr, ?_, M, Tm, hTm, hTmc, hfamily⟩
  refine ⟨hCZ, ?_⟩
  apply (exists_covered_induced_correlation_family s (by omega)).choose_spec.2
    D B₀ t (E.withLattice Δ l hl hin hout) (T.withLattice Δ l hl hin hout) (V₁.mono hCZ)
    hTfil (hVfreq.trans hfreq) hZ (hRank.mono _ hCZ) (ht.trans hΛZ)
    (fun i j => (F.generator_height (by omega) i j).trans hQZ)
    (by
      simpa only [Fintype.card_fin] using
        W.family.output_bound.trans (Real.exp_le_exp.mpr (hbQ.trans hQZ)))
    x y u c h₀ (fun h : {h // h ∈ J} => h.val) A (fun h => A h * K h * U h)
    (fun h i => ((hdata h).1 i).trans (by norm_num))
    (fun h => (hdata h).2.1) (fun h => (hdata h).2.2.1)
  intro h
  exact (hcorr h).map (fun B => B.mono hCZ)

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3

open Module RationalFilteredNilmanifold VectorPolynomial
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

def NativeCorrelationStructure.HasLocalMarkedFamily
    {s r N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
    (W : NativeCorrelationStructure s (r + 1) N p f) (hs : 2 ≤ s) (C : ℕ) : Prop :=
  let Z := (p + nativeSharedFreeRelationConstant s hs) ^ nativeSharedFreeRelationConstant s hs
  ∃ (A : ℝ) (hpA : p ≤ A), A ≤ Z ∧
  ∃ (out : Fin W.family.outputDim) (H : Finset (ZMod N)) (q P : ℝ),
    H ⊆ W.shifts ∧ H.Nonempty ∧ CyclicShortShiftSet H ∧ p ≤ q ∧ q ≤ P ∧ P ≤ A ∧
    ∃ (R : NativeRankRelation W.family out H q q) (D : R.CommonData P)
      (B : D.CoefficientBases A)
      (E : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s
        (finrank ℚ D.CoefficientFreeLieAlgebra))
      (T : E.DegreeRankStructure (r + 1)) (hT : T.ComplexityLE A),
      T.filtration = D.coefficientFreeFiltration ∧ IsCentralLieBasis E.basis ∧
      Nonempty (FreeCoordinateFrame E.basis A) ∧
      (letI := moduleTopology ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)
       letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra) :=
         IsModuleTopology.isTopologicalAddGroup ℝ _
       letI := realification_moduleTopology_t2 E.basis
       ∃ V : E.UnitVerticalObservable (T.realSubgroup s (r + 1)) (Fin W.family.outputDim) A,
         V.frequency = B.freeFrequency D ∧
         ∃ (ξ : E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
           (hξ : E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 ξ = 1),
           (∀ d : Fin s, coefficients ξ.log (Finsupp.single () (d.val + 1)) ∈
             (D.commonFreeSpan d).baseChange ℝ) ∧
           ∃ (v : ZMod N → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
             (hv : ∀ h, E.filtration.realification.polynomialOrbitEval
               (fun _ : Unit => 1) 0 (v h) = 1),
             (∀ h (d : Fin s), coefficients (v h).log (Finsupp.single () (d.val + 1)) ∈
               (D.dependentFreeSpan d).baseChange ℝ) ∧
             (let U := W.replacementFamily E T hpA hT V (fun h => ξ * v h)
                (fun h => by rw [map_mul, hξ, hv h, one_mul])
              ∃ (out' : Fin U.outputDim) (H' : Finset (ZMod N)) (q' : ℝ),
                H' ⊆ W.shifts ∧ H'.Nonempty ∧ CyclicShortShiftSet H' ∧
                Real.exp (-Z) * Fintype.card (ZMod N) ≤ (H'.card : ℝ) ∧
                A ≤ q' ∧ q' ≤ Z ∧
                ∃ (R' : NativeRankRelation U out' H' q' q') (D' : R'.CommonData Z),
                  D.CorrelatedLocalMarkedFamily E T hpA hT V (fun h => ξ * v h)
                    (fun h => by rw [map_mul, hξ, hv h, one_mul]) D' hs ∧
                  (Z + (Z + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s +
                    sharedFreeCorrelationBudget s hs Z + 4) ^ 7 ≤ (p + C) ^ C ∧
                  ((sharedFreeCorrelationBudget s hs Z + sharedFreeComparisonBasisBudget A Z + 2) +
                    nativePairModelConstant s) ^ nativePairModelConstant s ≤ (p + C) ^ C ∧
                  nativeLowerPairModelBudget s
                    (sharedFreeCorrelationBudget s hs Z + sharedFreeComparisonBasisBudget A Z + 2) ≤
                    (p + C) ^ C))

theorem exists_native_local_marked_family (s : ℕ) (hs : 2 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {r N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
      (W : NativeCorrelationStructure s (r + 1) N p f), (∀ x, ‖f x‖ ≤ 1) →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) → W.HasLocalMarkedFamily hs C := by
  obtain ⟨a, _, hsource⟩ := exists_native_correlated_affine_comparison s hs
  let A₀ : Polynomial ℕ := (Polynomial.X + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget (A₀ + (A₀ + 4) ^ 7)
  refine ⟨C, hC, ?_⟩
  intro r N _ p f W hf hN
  have hp : 0 ≤ p := (Nat.cast_nonneg _).trans W.family.complexity.1.1
  have hsum : (p + a) ^ a + ((p + a) ^ a + 4) ^ 7 ≤ (p + C) ^ C := by
    simpa [A₀, Polynomial.eval₂_pow] using hbound p hp
  have ha0 : 0 ≤ (p + a) ^ a := pow_nonneg (add_nonneg hp (Nat.cast_nonneg _)) _
  have haC : (p + a) ^ a ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (by positivity)).trans hsum
  have hchart : ((p + a) ^ a + 4) ^ 7 ≤ (p + C) ^ C :=
    (le_add_of_nonneg_left ha0).trans hsum
  obtain ⟨A, hpA, hAZ, out, H, q, P, hHW, hH, hshort, hpq, hqP, hPA,
      R, D, B, E, T, hT, hTfil, hcentral, hframe, hdata⟩ :=
    hsource W hf ((Real.exp_le_exp.mpr haC).trans hN)
  let Z := (p + nativeSharedFreeRelationConstant s hs) ^ nativeSharedFreeRelationConstant s hs
  have hZ : 0 ≤ Z := pow_nonneg (add_nonneg hp (Nat.cast_nonneg _)) _
  let := moduleTopology ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 E.basis
  obtain ⟨V, hfreq, ξ, hξ, hcommon, v, hv, hdep, out', H', q',
      hsub, hH', hshort', hdense, hAq', hq'Z, R', D', hcomp, htotal, hpair, hlower⟩ := hdata
  have hdense' : Real.exp (-Z) * N ≤ (H'.card : ℝ) := by
    simpa only [ZMod.card] using hdense
  have hlocal := hcomp.localMarkedFamily D E T hpA hT V (fun h => ξ * v h)
    (fun h => by rw [map_mul, hξ, hv h, one_mul]) D' hs hZ hdense'
  have htotal0 : 0 ≤ Z + (Z + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s +
      sharedFreeCorrelationBudget s hs Z := by
    have hcorr0 : 0 ≤ sharedFreeCorrelationBudget s hs Z :=
      (show 0 ≤ sharedFreeCorrelationInput s Z by
        linarith only [(sharedFreeCorrelationInput_bounds s hZ le_rfl hZ).1]).trans
          (sharedFreeCorrelationInput_le_budget s hs hZ)
    exact add_nonneg (add_nonneg hZ (pow_nonneg (add_nonneg hZ (Nat.cast_nonneg _)) _)) hcorr0
  have htotalC : (Z + (Z + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s +
      sharedFreeCorrelationBudget s hs Z + 4) ^ 7 ≤ (p + C) ^ C :=
    (pow_le_pow_left₀ (add_nonneg htotal0 (by norm_num))
      (add_le_add htotal (le_rfl : (4 : ℝ) ≤ 4)) 7).trans hchart
  exact ⟨A, hpA, hAZ, out, H, q, P, hHW, hH, hshort, hpq, hqP, hPA,
    R, D, B, E, T, hT, hTfil, hcentral, hframe, V, hfreq, ξ, hξ, hcommon,
    v, hv, hdep, out', H', q', hsub, hH', hshort', hdense, hAq', hq'Z,
    R', D', hlocal, htotalC, hpair.trans haC, hlower.trans haC⟩

end Erdos3

end

section

namespace Erdos3.NativeRankRelation.CommonData

open Module VectorPolynomial RationalFilteredNilmanifold
open scoped BigOperators TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P Q : ℝ} {f : ZMod N → ℂ}
  {W : NativeCorrelationStructure s (r + 1) N b f} {out : Fin W.family.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W.family out H p q} (D : R.CommonData P)
  (E : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s
    (finrank ℚ D.CoefficientFreeLieAlgebra))
  (T : E.DegreeRankStructure (r + 1)) (hbQ : b ≤ Q) (hT : T.ComplexityLE Q)
  [TopologicalSpace (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [T2Space (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  (V : E.UnitVerticalObservable (T.realSubgroup s (r + 1)) (Fin W.family.outputDim) Q)
  (g : ZMod N → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
  (hg : ∀ h, E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (g h) = 1)
  {out' : Fin W.family.outputDim} {H' : Finset (ZMod N)} {p' q' P' : ℝ}
  {R' : NativeRankRelation (W.replacementFamily E T hbQ hT V g hg) out' H' p' q'}
  (D' : R'.CommonData P')

theorem CorrelatedLocalInducedFamily.product (hs : 2 ≤ s) {Bound : ℝ}
    (hlocal : D.CorrelatedLocalInducedFamily E T hbQ hT V g hg D' hs Bound) :
    let Λ := (P' + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s
    let C := sharedFreeCorrelationBudget s hs P'
    let B := P' + Λ + C
    let Qc := C + sharedFreeComparisonBasisBudget Q P' + 2
    0 ≤ Bound ∧ 0 ≤ nativeLowerPairModelBudget s Qc ∧
    ∃ J : Finset (ZMod N), J ⊆ H' ∧ J.Nonempty ∧
      Real.exp (-((B + 4) ^ 7)) * N ≤ (J.card : ℝ) ∧
      HasBoundedProductCorrelation (I := Fin W.family.outputDim) (s := s) (r := r) (degree := s - 1)
        (fun h : {h // h ∈ J} => h.val) (fun h z => multiplicativeDerivative f h.val z)
        W.mixed.outputDim Bound
        (productNiltestBudget (nativeLowerPairModelBudget s Qc + Bound + 2))
        (productNiltestBudget (b + Bound + 2 + 4)) := by
  intro Λ C B Qc
  obtain ⟨J, hJH, hJ, hJcard, t, _, h₀, u, c, x, y, _, _, _,
    A, K, U, _, Δ, _, _, _, _, _, l, hl, hin, hout,
    _, V₁, _, _, hcovered, M, Tm, _, _, hfirst⟩ := hlocal
  obtain ⟨hCZ, hcovered⟩ := hcovered
  have hBound : 0 ≤ Bound := by
    obtain ⟨Δ₂, _, l₂, hl₂, hin₂, hout₂, hT₂, _⟩ := hcovered
    exact (Nat.cast_nonneg _).trans hT₂.1.1
  have hFirst : 0 ≤ nativeLowerPairModelBudget s Qc := by
    obtain ⟨n₀, _, Q₀, R₀, hR₀, _⟩ := hfirst
    exact (Nat.cast_nonneg n₀).trans hR₀.1.1
  have hunit := HasCoveredInducedCorrelationFamily.combineLower
    D t x y u c h₀ (fun h : {h // h ∈ J} => h.val)
    (fun h i z => multiplicativeDerivative f h.val z *
      star (W.mixed.evalCyclic N i (correlationInput h.val z)))
    (E.withLattice Δ l hl hin hout) (T.withLattice Δ l hl hin hout)
    (V₁.mono hCZ) A (fun h => A h * K h * U h)
    hBound hFirst hcovered M Tm hfirst
  refine ⟨hBound, hFirst, J, hJH, hJ, hJcard, ?_⟩
  exact HasUnitRankInducedCorrelationFamily.combineMixed D t x y u c h₀
    (fun h : {h // h ∈ J} => h.val) (fun h z => multiplicativeDerivative f h.val z)
    W.mixed hBound hunit

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3

open Module RationalFilteredNilmanifold VectorPolynomial
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem exists_localCoveredInducedBudget_bound (s : ℕ) (hs : 2 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ q p : ℝ, 0 ≤ q → q ≤ p → 0 ≤ p →
      localCoveredInducedBudget s hs q p ≤ (p + C) ^ C := by
  obtain ⟨a, _, hsource⟩ := exists_sharedFreeCorrelationBudget_bound s hs
  let c := (NativeRankRelation.CommonData.exists_covered_induced_correlation_family s (by omega)).choose
  let P : Polynomial ℕ := (Polynomial.X + (Polynomial.X + Polynomial.C a) ^ a +
    2 + Polynomial.C c) ^ c
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro q p hq hqp hp
  obtain ⟨hsize, _, _⟩ := hsource q p hq hqp hp
  have hcorr : 0 ≤ sharedFreeCorrelationBudget s hs p :=
    (show 0 ≤ sharedFreeCorrelationInput s p by
      linarith only [(sharedFreeCorrelationInput_bounds s hp le_rfl hp).1]).trans
        (sharedFreeCorrelationInput_le_budget s hs hp)
  have hbase : 0 ≤ q + (p + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s +
      sharedFreeCorrelationBudget s hs p + 2 + c := by positivity
  have hle : q + (p + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s +
      sharedFreeCorrelationBudget s hs p + 2 + c ≤ p + (p + a) ^ a + 2 + c := by linarith
  have hb : (p + (p + a) ^ a + 2 + c) ^ c ≤ (p + C) ^ C := by
    simpa [P, Polynomial.eval₂_pow] using hbudget p hp
  exact (pow_le_pow_left₀ hbase hle c).trans hb

def NativeCorrelationStructure.HasLocalInducedFamily
    {s r N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
    (W : NativeCorrelationStructure s (r + 1) N p f) (hs : 2 ≤ s) (C : ℕ) : Prop :=
  let Z := (p + nativeSharedFreeRelationConstant s hs) ^ nativeSharedFreeRelationConstant s hs
  ∃ (A : ℝ) (hpA : p ≤ A), A ≤ Z ∧
  ∃ (out : Fin W.family.outputDim) (H : Finset (ZMod N)) (q P : ℝ),
    H ⊆ W.shifts ∧ H.Nonempty ∧ CyclicShortShiftSet H ∧ p ≤ q ∧ q ≤ P ∧ P ≤ A ∧
    ∃ (R : NativeRankRelation W.family out H q q) (D : R.CommonData P)
      (B : D.CoefficientBases A)
      (E : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s
        (finrank ℚ D.CoefficientFreeLieAlgebra))
      (T : E.DegreeRankStructure (r + 1)) (hT : T.ComplexityLE A),
      T.filtration = D.coefficientFreeFiltration ∧ IsCentralLieBasis E.basis ∧
      Nonempty (FreeCoordinateFrame E.basis A) ∧
      (letI := moduleTopology ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)
       letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra) :=
         IsModuleTopology.isTopologicalAddGroup ℝ _
       letI := realification_moduleTopology_t2 E.basis
       ∃ V : E.UnitVerticalObservable (T.realSubgroup s (r + 1)) (Fin W.family.outputDim) A,
         V.frequency = B.freeFrequency D ∧
         ∃ (ξ : E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
           (hξ : E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 ξ = 1),
           (∀ d : Fin s, coefficients ξ.log (Finsupp.single () (d.val + 1)) ∈
             (D.commonFreeSpan d).baseChange ℝ) ∧
           ∃ (v : ZMod N → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
             (hv : ∀ h, E.filtration.realification.polynomialOrbitEval
               (fun _ : Unit => 1) 0 (v h) = 1),
             (∀ h (d : Fin s), coefficients (v h).log (Finsupp.single () (d.val + 1)) ∈
               (D.dependentFreeSpan d).baseChange ℝ) ∧
             (let U := W.replacementFamily E T hpA hT V (fun h => ξ * v h)
                (fun h => by rw [map_mul, hξ, hv h, one_mul])
              ∃ (out' : Fin U.outputDim) (H' : Finset (ZMod N)) (q' : ℝ),
                H' ⊆ W.shifts ∧ H'.Nonempty ∧ CyclicShortShiftSet H' ∧
                Real.exp (-Z) * Fintype.card (ZMod N) ≤ (H'.card : ℝ) ∧
                A ≤ q' ∧ q' ≤ Z ∧
                ∃ (R' : NativeRankRelation U out' H' q' q') (D' : R'.CommonData Z),
                  D.CorrelatedLocalInducedFamily E T hpA hT V (fun h => ξ * v h)
                    (fun h => by rw [map_mul, hξ, hv h, one_mul]) D' hs
                    (localCoveredInducedBudget s hs A Z) ∧
                  localCoveredInducedBudget s hs A Z ≤ (p + C) ^ C ∧
                  (Z + (Z + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s +
                    sharedFreeCorrelationBudget s hs Z + 4) ^ 7 ≤ (p + C) ^ C ∧
                  ((sharedFreeCorrelationBudget s hs Z + sharedFreeComparisonBasisBudget A Z + 2) +
                    nativePairModelConstant s) ^ nativePairModelConstant s ≤ (p + C) ^ C ∧
                  nativeLowerPairModelBudget s
                    (sharedFreeCorrelationBudget s hs Z + sharedFreeComparisonBasisBudget A Z + 2) ≤
                    (p + C) ^ C))

theorem exists_native_local_induced_family (s : ℕ) (hs : 2 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {r N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
      (W : NativeCorrelationStructure s (r + 1) N p f), (∀ x, ‖f x‖ ≤ 1) →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) → W.HasLocalInducedFamily hs C := by
  obtain ⟨a, _, hsource⟩ := exists_native_local_marked_family s hs
  obtain ⟨b, _, hlocalBudget⟩ := exists_localCoveredInducedBudget_bound s hs
  let A₀ : Polynomial ℕ := (Polynomial.X + Polynomial.C a) ^ a
  let Z₀ : Polynomial ℕ := (Polynomial.X + Polynomial.C (nativeSharedFreeRelationConstant s hs)) ^
    nativeSharedFreeRelationConstant s hs
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (A₀ + (Z₀ + Polynomial.C b) ^ b)
  refine ⟨C, hC, ?_⟩
  intro r N _ p f W hf hN
  have hp : 0 ≤ p := (Nat.cast_nonneg W.family.dim).trans W.family.complexity.1.1
  let Z := (p + nativeSharedFreeRelationConstant s hs) ^ nativeSharedFreeRelationConstant s hs
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have htotal : (p + a) ^ a + (Z + b) ^ b ≤ (p + C) ^ C := by
    simpa [A₀, Z₀, Z, Polynomial.eval₂_pow] using hbudget p hp
  have haC : (p + a) ^ a ≤ (p + C) ^ C := (le_add_of_nonneg_right (by positivity)).trans htotal
  have hbC : (Z + b) ^ b ≤ (p + C) ^ C := (le_add_of_nonneg_left (by positivity)).trans htotal
  obtain ⟨A, hpA, hAZ, out, H, q, P, hHW, hH, hshort, hpq, hqP, hPA,
    R, D, B, E, T, hT, hTfil, hcentral, hframe, hdata⟩ :=
    hsource W hf ((Real.exp_le_exp.mpr haC).trans hN)
  let := moduleTopology ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 E.basis
  obtain ⟨V, hfreq, ξ, hξ, hcommon, v, hv, hdep, out', H', q', hsub, hH',
    hshort', hdense, hAq', hq'Z, R', D', hlocal, hchart, hpair, hlower⟩ := hdata
  obtain ⟨F⟩ := hframe
  have hinduced := hlocal.induce D E T hpA hT V (fun h => ξ * v h)
    (fun h => by rw [map_mul, hξ, hv h, one_mul]) D' B F hTfil hfreq hs hZ
  have hbound : localCoveredInducedBudget s hs A Z ≤ (p + C) ^ C :=
    (hlocalBudget A Z (hp.trans hpA) hAZ hZ).trans hbC
  refine ⟨A, hpA, hAZ, out, H, q, P, hHW, hH, hshort, hpq, hqP, hPA,
    R, D, B, E, T, hT, hTfil, hcentral, ⟨F⟩, V, hfreq, ξ, hξ, hcommon,
    v, hv, hdep, out', H', q', hsub, hH', hshort', hdense, hAq', hq'Z, R', D',
    hinduced, hbound, hchart.trans haC, hpair.trans haC, hlower.trans haC⟩

end Erdos3

end

section

namespace Erdos3

open Module RationalFilteredNilmanifold VectorPolynomial
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem productNiltestBudget_mono {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    productNiltestBudget p ≤ productNiltestBudget q := by
  unfold productNiltestBudget productObservableLipBudget
  gcongr

theorem exists_native_product_correlation (s : ℕ) (hs : 2 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {r N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
      (W : NativeCorrelationStructure s (r + 1) N p f), (∀ x, ‖f x‖ ≤ 1) →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∃ J : Finset (ZMod N), J ⊆ W.shifts ∧ J.Nonempty ∧
        Real.exp (-((p + C) ^ C)) * N ≤ (J.card : ℝ) ∧
        HasBoundedProductCorrelation (I := Fin W.family.outputDim) (s := s) (r := r) (degree := s - 1)
          (fun h : {h // h ∈ J} => h.val) (fun h z => multiplicativeDerivative f h.val z)
          W.mixed.outputDim ((p + C) ^ C) ((p + C) ^ C) ((p + C) ^ C) := by
  obtain ⟨a, _, hsource⟩ := exists_native_local_induced_family s hs
  let X : Polynomial ℕ := Polynomial.X
  let R₀ : Polynomial ℕ := (X + Polynomial.C a) ^ a
  let P₀ : Polynomial ℕ := X + 2 * R₀ + 6
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (R₀ + ((P₀ + 2) ^ 2 + P₀ + (P₀ + (P₀ ^ 2 + P₀ + 3) ^ 2) + P₀ ^ 2 + 4) + 1)
  refine ⟨C, hC, ?_⟩
  intro r N _ p f W hf hN
  have hp : 0 ≤ p := (Nat.cast_nonneg W.family.dim).trans W.family.complexity.1.1
  let Rcap := (p + a) ^ a
  let Pcap := p + 2 * Rcap + 6
  have hRcap : 0 ≤ Rcap := by dsimp [Rcap]; positivity
  have hPcap : 0 ≤ Pcap := by dsimp [Pcap]; positivity
  have htotal : Rcap + productNiltestBudget Pcap + 1 ≤ (p + C) ^ C := by
    simpa [X, R₀, P₀, Rcap, Pcap, productNiltestBudget, productObservableLipBudget,
      Polynomial.eval₂_pow] using hbudget p hp
  have hprod0 : 0 ≤ productNiltestBudget Pcap :=
    (sq_nonneg (Pcap + 2)).trans (productNiltestBudget_geometry hPcap)
  have hRC : Rcap ≤ (p + C) ^ C := by linarith
  have hPC : productNiltestBudget Pcap ≤ (p + C) ^ C := by linarith
  obtain ⟨A, hpA, hAZ, out, H, q, P, hHW, hH, hshort, hpq, hqP, hPA,
    R, D, B, E, T, hT, hTfil, hcentral, hframe, hdata⟩ :=
    hsource W hf ((Real.exp_le_exp.mpr hRC).trans hN)
  let := moduleTopology ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 E.basis
  obtain ⟨V, hfreq, ξ, hξ, hcommon, v, hv, hdep, out', H', q', hsub, hH',
    hshort', hdense, hAq', hq'Z, R', D', hlocal, hbound, hchart, hpair, hlower⟩ := hdata
  obtain ⟨hBound, hFirst, J, hJH, hJ, hJcard, hproduct⟩ :=
    hlocal.product D E T hpA hT V (fun h => ξ * v h)
      (fun h => by rw [map_mul, hξ, hv h, one_mul]) D' hs
  refine ⟨J, hJH.trans hsub, hJ, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (neg_le_neg (hchart.trans hRC))) (Nat.cast_nonneg N)).trans hJcard
  · apply hproduct.mono (hbound.trans hRC)
    · apply le_trans (productNiltestBudget_mono (by positivity) _) hPC
      change _ ≤ p + 2 * Rcap + 6
      change _ ≤ Rcap at hlower hbound
      linarith
    · apply le_trans (productNiltestBudget_mono (by positivity) _) hPC
      change _ ≤ p + 2 * Rcap + 6
      change _ ≤ Rcap at hbound
      linarith

end Erdos3

end

section

namespace Erdos3

open Module RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

theorem exists_mixed_pair_orbit_factors (n : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q r : ℝ}
      {W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p}
      {N : ℕ} [NeZero N] {i j : Fin W.outputDim}
      {V : NativeSampleCorrelation (fun _ : Fin (n + 2) => 1) (n + 1) q
        Finset.univ (fun z : Fin (n + 2) → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => W.mixedAntisymmetric i j (fun k => ((z k).val : ℤ)))}
      (_F : NativeMixedPairFactorization V r), 0 ≤ r →
      Real.exp ((p + q + r + C) ^ C) ≤ (N : ℝ) →
      Nonempty (NativePolynomialOrbitFactors (pi V.mixedPairModels)
        V.mixedPairPolynomial (piFrequency V.mixedPairFrequencies)
        (fun _ : Fin (n + 2) => (N : ℝ)) ((p + q + r + C) ^ C)) := by
  obtain ⟨a, _, hconstruct⟩ := exists_native_polynomial_orbit_factors
    (∑ _ : MixedReplicatedIndex (n + 1), 1)
  let X : Polynomial ℕ := Polynomial.X
  let B := 4 * (X + 1) + (X + (X + 2) ^ 2 + 3) + 6
  let T := (B + 2) ^ 2 + B + (B + (B ^ 2 + B + 3) ^ 2) + B ^ 2 + 4 + X + Polynomial.C (n + 2)
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((T + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro p q r W N _ i j V F hr hN
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hq : 0 ≤ q := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  let u := p + q + r
  let b := 4 * (u + 1) + raisedNiltestBudget u + 6
  let t := productNiltestBudget b + u + ((n + 2 : ℕ) : ℝ)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hpqu : p + q ≤ u := le_add_of_nonneg_right hr
  have hb : 0 ≤ b := by dsimp [b, raisedNiltestBudget]; positivity
  have hprod : 0 ≤ productNiltestBudget b := by
    unfold productNiltestBudget productObservableLipBudget
    positivity
  have hdim : (0 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hrt : r ≤ t := by dsimp [t, u]; linarith
  have hdimt : ((n + 2 : ℕ) : ℝ) ≤ t := by dsimp [t]; linarith
  have hBt : mixedPairBudget p q ≤ b := by
    dsimp [mixedPairBudget, b, raisedNiltestBudget]
    gcongr
  have hB0 : 0 ≤ mixedPairBudget p q :=
    (by norm_num : (0 : ℝ) ≤ 6).trans V.mixedPairBudget_six_le
  have hprodmono : productNiltestBudget (mixedPairBudget p q) ≤ productNiltestBudget b := by
    exact productNiltestBudget_mono hB0 hBt
  have htest : productNiltestBudget (mixedPairBudget p q) ≤ t :=
    hprodmono.trans (by dsimp [t]; linarith)
  have hcost : (t + a) ^ a ≤ (p + q + r + C) ^ C := by
    simpa [X, B, T, t, b, u, raisedNiltestBudget, productNiltestBudget,
      productObservableLipBudget, Polynomial.eval₂_pow] using hbudget u hu
  let := F.topology
  let := F.topologicalAdd
  let := F.continuousSMul
  let := F.hausdorff
  let D := pi V.mixedPairModels
  have hfactor : D.filtration.ControlledSymbolFactorization F.basis F.weight F.adapted
      (piFrequency V.mixedPairFrequencies) (fun _ : Fin (n + 2) => (N : ℝ))
      (D.filtration.realPolynomialSymbolHom F.basis F.weight F.adapted
        (fun _ => 1) V.mixedPairPolynomial) t := by
    have h := F.factorization
    rw [V.mixedPairNiltest_symbol] at h
    have H := NilpotentLieFiltration.ControlledSymbolFactorization.mono
      (pi V.mixedPairModels).filtration F.basis F.weight F.adapted h hrt
      (fun _ => by exact_mod_cast NeZero.pos N)
    dsimp only [D]
    exact H
  obtain ⟨R⟩ := hconstruct D F.basis F.weight F.adapted ht
    (V.mixedPairNiltest_complexity.1.mono D htest) (by simpa only [Fintype.card_fin] using hdimt)
    (fun a b => (F.height a b).trans hrt) V.mixedPairPolynomial
    (piFrequency V.mixedPairFrequencies) (fun _ : Fin (n + 2) => (N : ℝ))
    (fun _ => (Real.exp_le_exp.mpr hcost).trans hN) hfactor
  exact ⟨R.mono hcost (fun _ => by exact_mod_cast NeZero.pos N)⟩

end Erdos3

end

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

theorem exists_mixed_pair_outer_control (n : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q r : ℝ}
      {W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p}
      {N : ℕ} [NeZero N] {i j : Fin W.outputDim}
      {V : NativeSampleCorrelation (fun _ : Fin (n + 2) => 1) (n + 1) q
        Finset.univ (fun z : Fin (n + 2) → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => W.mixedAntisymmetric i j (fun k => ((z k).val : ℤ)))}
      (R : NativePolynomialOrbitFactors (pi V.mixedPairModels)
        V.mixedPairPolynomial (piFrequency V.mixedPairFrequencies)
        (fun _ : Fin (n + 2) => (N : ℝ)) r), 0 ≤ r →
      R.HasOuterValueControl ((p + q + r + C) ^ C) := by
  obtain ⟨a, _, hcontrol⟩ := exists_native_orbit_outer_control
    (∑ _ : MixedReplicatedIndex (n + 1), 1) (n + 2)
  let X : Polynomial ℕ := Polynomial.X
  let B := 4 * (X + 1) + (X + (X + 2) ^ 2 + 3) + 6
  let T := (B + 2) ^ 2 + B + (B + (B ^ 2 + B + 3) ^ 2) + B ^ 2 + 4 + X + 3
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((T + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro p q r W N _ i j V R hr
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hq : 0 ≤ q := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  let u := p + q + r
  let b := 4 * (u + 1) + raisedNiltestBudget u + 6
  let t := productNiltestBudget b + u + 3
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hpqu : p + q ≤ u := le_add_of_nonneg_right hr
  have hb : 0 ≤ b := by dsimp [b, raisedNiltestBudget]; positivity
  have hprod : 0 ≤ productNiltestBudget b := by
    unfold productNiltestBudget productObservableLipBudget
    positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hrt : r ≤ t := by dsimp [t, u]; linarith
  have hBt : mixedPairBudget p q ≤ b := by
    dsimp [mixedPairBudget, b, raisedNiltestBudget]
    gcongr
  have hB0 : 0 ≤ mixedPairBudget p q :=
    (by norm_num : (0 : ℝ) ≤ 6).trans V.mixedPairBudget_six_le
  have hprodmono : productNiltestBudget (mixedPairBudget p q) ≤ productNiltestBudget b :=
    productNiltestBudget_mono hB0 hBt
  have htest : productNiltestBudget (mixedPairBudget p q) ≤ t :=
    hprodmono.trans (by dsimp [t]; linarith)
  let D := pi V.mixedPairModels
  have hD : D.GeometryComplexityLE t := by
    apply (pi_geometry V.mixedPairModels hB0
      (by simpa using (show (3 : ℝ) ≤ mixedPairBudget p q from
        (by norm_num : (3 : ℝ) ≤ 6).trans V.mixedPairBudget_six_le))
      (fun k => (V.mixedPairTests_complexity k).1)).mono D
    exact (productNiltestBudget_geometry hB0).trans htest
  have hcost : (t + a) ^ a ≤ (p + q + r + C) ^ C := by
    simpa [X, B, T, t, b, u, raisedNiltestBudget, productNiltestBudget,
      productObservableLipBudget, Polynomial.eval₂_pow] using hbudget u hu
  have hN : ∀ _k : Fin (n + 2), (0 : ℝ) < N := fun _ => Nat.cast_pos.mpr (NeZero.pos N)
  have hout : R.HasOuterValueControl ((t + a) ^ a) :=
    hcontrol (R.mono hrt hN) ht hD hN (by simp)
  exact R.hasOuterValueControl_mono hout hcost

end Erdos3

end

section

namespace Erdos3.NativePolynomialOrbitFactors

open RationalFilteredNilmanifold VectorPolynomial
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

variable {n : ℕ} {p q r : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p} {i j : Fin W.outputDim}
  {V : NativeSampleCorrelation (fun _ : Fin (n + 2) => 1) (n + 1) q
    Finset.univ (fun z : Fin (n + 2) → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.mixedAntisymmetric i j (fun k => ((z k).val : ℤ)))}
  (R : NativePolynomialOrbitFactors (pi V.mixedPairModels)
    V.mixedPairPolynomial (piFrequency V.mixedPairFrequencies)
    (fun _ : Fin (n + 2) => (N : ℝ)) r)

theorem mixed_pair_top_agreement (x : ℝ ⊗[ℚ] V.MixedPairAlgebra)
    (hx : x ∈ (pi V.mixedPairModels).filtration.realGradedRefiltrationLayer
      R.subalgebra (∑ _ : MixedReplicatedIndex (n + 1), 1)) :
    realifyFunctional W.vertical.frequency (realificationLieHom (V.mixedPairProjection 0) x) =
      realifyFunctional W.vertical.frequency (realificationLieHom (V.mixedPairProjection 1) x) := by
  have h := R.kills_top x hx
  rw [V.mixedPairFrequency_real] at h
  linarith

theorem mixed_pair_middle_top_agreement (α : (Fin (n + 2)) →₀ ℕ)
    (hα : Finsupp.weight (fun _ => 1) α = ∑ _ : MixedReplicatedIndex (n + 1), 1) :
    realifyFunctional W.vertical.frequency (realificationLieHom (V.mixedPairProjection 0)
      (coefficients (R.middle.coord : VectorPolynomial (Fin (n + 2)) ℚ
        (ℝ ⊗[ℚ] V.MixedPairAlgebra)) α)) =
    realifyFunctional W.vertical.frequency (realificationLieHom (V.mixedPairProjection 1)
      (coefficients (R.middle.coord : VectorPolynomial (Fin (n + 2)) ℚ
        (ℝ ⊗[ℚ] V.MixedPairAlgebra)) α)) := by
  apply R.mixed_pair_top_agreement
  simpa only [hα] using R.middle_coefficients α

theorem mixed_pair_middle_bracket_agreement (α β : (Fin (n + 2)) →₀ ℕ)
    (hαβ : Finsupp.weight (fun _ => 1) α + Finsupp.weight (fun _ => 1) β =
      ∑ _ : MixedReplicatedIndex (n + 1), 1) :
    realifyFunctional W.vertical.frequency
      ⁅realificationLieHom (V.mixedPairProjection 0)
          (coefficients (R.middle.coord : VectorPolynomial (Fin (n + 2)) ℚ
            (ℝ ⊗[ℚ] V.MixedPairAlgebra)) α),
        realificationLieHom (V.mixedPairProjection 0)
          (coefficients (R.middle.coord : VectorPolynomial (Fin (n + 2)) ℚ
            (ℝ ⊗[ℚ] V.MixedPairAlgebra)) β)⁆ =
    realifyFunctional W.vertical.frequency
      ⁅realificationLieHom (V.mixedPairProjection 1)
          (coefficients (R.middle.coord : VectorPolynomial (Fin (n + 2)) ℚ
            (ℝ ⊗[ℚ] V.MixedPairAlgebra)) α),
        realificationLieHom (V.mixedPairProjection 1)
          (coefficients (R.middle.coord : VectorPolynomial (Fin (n + 2)) ℚ
            (ℝ ⊗[ℚ] V.MixedPairAlgebra)) β)⁆ := by
  have h := R.middle_bracket_frequency α β hαβ
  rw [V.mixedPairFrequency_real] at h
  simp only [LieHom.map_lie] at h
  linarith

variable [TopologicalSpace (ℝ ⊗[ℚ] V.MixedPairAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] V.MixedPairAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] V.MixedPairAlgebra)]
  [T2Space (ℝ ⊗[ℚ] V.MixedPairAlgebra)]

theorem mixed_pair_eval_factors (x : Fin (n + 2) → ℤ) :
    W.mixedAntisymmetric i j x * star (V.test.eval x) =
      V.mixedPairNiltest.observable (QuotientGroup.mk
        ((pi V.mixedPairModels).filtration.adaptedPolynomialRealValueHom
            (fun _ : Fin (n + 2) => 1) (fun k => (x k : ℝ)) R.slow *
          (pi V.mixedPairModels).filtration.adaptedPolynomialRealValueHom
            (fun _ : Fin (n + 2) => 1) (fun k => (x k : ℝ)) R.middle *
          (pi V.mixedPairModels).filtration.adaptedPolynomialRealValueHom
            (fun _ : Fin (n + 2) => 1) (fun k => (x k : ℝ)) R.rational)) := by
  rw [← V.mixedPairNiltest_eval x]
  exact R.eval_niltest V.mixedPairNiltest V.mixedPairPolynomial_eq_test x

theorem mixed_pair_top_layer_invariant (z : (pi V.mixedPairModels).RealGroup)
    (hz : z.coord ∈ (pi V.mixedPairModels).filtration.realGradedRefiltrationLayer
      R.subalgebra (∑ _ : MixedReplicatedIndex (n + 1), 1)) (x : (pi V.mixedPairModels).Space) :
    V.mixedPairNiltest.observable (z • x) = V.mixedPairNiltest.observable x := by
  have htop : z ∈ (pi V.mixedPairModels).filtration.realification.subgroup
      (∑ _ : MixedReplicatedIndex (n + 1), 1) :=
    (pi V.mixedPairModels).filtration.realGradedRefiltrationLayer_le R.subalgebra _ hz
  rw [V.mixedPairNiltest_vertical z htop, R.kills_top z.coord hz]
  simp only [AddCircle.coe_zero, CircleFourier.character_zero, one_mul]

end Erdos3.NativePolynomialOrbitFactors

end

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

namespace NativeSampleCorrelation

variable {n : ℕ} {p q : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p} {i j : Fin W.outputDim}
  (V : NativeSampleCorrelation (fun _ : Fin (n + 2) => 1) (n + 1) q
    Finset.univ (fun z : Fin (n + 2) → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.mixedAntisymmetric i j (fun k => ((z k).val : ℤ))))

include V in
theorem mixedPairComparison_component_cost : p + 4 ≤ mixedPairBudget p q := by
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hq : 0 ≤ q := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  have hr : 0 ≤ raisedNiltestBudget (p + q) :=
    (add_nonneg hp hq).trans (le_raisedNiltestBudget _)
  unfold mixedPairBudget
  linarith

noncomputable def mixedPairComparisonTests (a b : Fin W.outputDim) :
    ∀ k, (V.mixedPairModels k).Niltest (fun _ : Fin (n + 2) => 1)
  | none => (V.test.raiseStep (by rw [mixedReplicated_totalDegree]; omega :
      n + 1 ≤ ∑ _ : MixedReplicatedIndex (n + 1), 1)).oneOnOrbit
  | some k => ![W.mixedPairComponent a id, (W.mixedPairComponent b (mixedExchangeCoordinate n)).conjugate] k

theorem mixedPairComparisonTests_complexity (a b : Fin W.outputDim) (k : Option (Fin 2)) :
    (V.mixedPairComparisonTests a b k).ComplexityLE (mixedPairBudget p q) := by
  cases k with
  | none =>
    exact Niltest.oneOnOrbit_complexity _
      ((by norm_num : (2 : ℝ) ≤ 6).trans V.mixedPairBudget_six_le)
      (V.mixedPairTests_complexity none).1
  | some k =>
    fin_cases k
    · exact (W.mixedPairComponent_complexity a id).mono V.mixedPairComparison_component_cost
    · exact (W.mixedPairComponent_complexity b (mixedExchangeCoordinate n)).mono V.mixedPairComparison_component_cost

theorem mixedPairComparisonTests_vertical (a b : Fin W.outputDim) (k : Option (Fin 2))
    (z : (V.mixedPairModels k).RealGroup)
    (hz : z ∈ (V.mixedPairModels k).filtration.realification.subgroup
      (∑ _ : MixedReplicatedIndex (n + 1), 1)) (x : (V.mixedPairModels k).Space) :
    (V.mixedPairComparisonTests a b k).observable (z • x) =
      CircleFourier.character
        ((realifyFunctional (V.mixedPairFrequencies k) z.coord : ℝ) :
          CircleFourier.Circle) * (V.mixedPairComparisonTests a b k).observable x := by
  cases k with
  | none => exact Niltest.oneOnOrbit_vertical _ z x
  | some k =>
    fin_cases k
    · exact W.mixedPairComponent_vertical a id z hz x
    · exact Niltest.conjugate_vertical _ _ (W.mixedPairComponent_vertical b (mixedExchangeCoordinate n)) z hz x

variable [TopologicalSpace (ℝ ⊗[ℚ] V.MixedPairAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] V.MixedPairAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] V.MixedPairAlgebra)]
  [T2Space (ℝ ⊗[ℚ] V.MixedPairAlgebra)]

noncomputable def mixedPairComparisonNiltest (a b : Fin W.outputDim) :
    (pi V.mixedPairModels).Niltest (fun _ : Fin (n + 2) => 1) :=
  piNiltest V.mixedPairModels (V.mixedPairComparisonTests a b)
    ((by norm_num : (0 : ℝ) ≤ 6).trans V.mixedPairBudget_six_le)
    (by simpa using (show (3 : ℝ) ≤ mixedPairBudget p q from
      (by norm_num : (3 : ℝ) ≤ 6).trans V.mixedPairBudget_six_le))
    (V.mixedPairComparisonTests_complexity a b)

theorem mixedPairComparisonNiltest_complexity (a b : Fin W.outputDim) :
    (V.mixedPairComparisonNiltest a b).ComplexityLE
      (productNiltestBudget (mixedPairBudget p q)) :=
  piNiltest_complexity V.mixedPairModels (V.mixedPairComparisonTests a b) _ _ _

theorem mixedPairComparisonNiltest_orbit (a b : Fin W.outputDim) :
    (V.mixedPairComparisonNiltest a b).orbit = V.mixedPairNiltest.orbit := by
  change NilpotentLieFiltration.piRealOrbit _ _ = NilpotentLieFiltration.piRealOrbit _ _
  apply congrArg (NilpotentLieFiltration.piRealOrbit
    (fun k => (V.mixedPairModels k).filtration))
  funext k
  cases k with
  | none => rfl
  | some k => fin_cases k <;> rfl

theorem mixedPairComparisonNiltest_observable (a b : Fin W.outputDim)
    (x : (pi V.mixedPairModels).Space) :
    (V.mixedPairComparisonNiltest a b).observable x =
      W.vertical.observable a (productProjection V.mixedPairModels (some 0) x) *
        star (W.vertical.observable b (productProjection V.mixedPairModels (some 1) x)) := by
  change (∏ k, (V.mixedPairComparisonTests a b k).observable
    (productProjection V.mixedPairModels k x)) = _
  rw [Fintype.prod_option, Fin.prod_univ_two]
  change 1 * (W.vertical.observable a
    (productProjection V.mixedPairModels (some 0) x) *
      star (W.vertical.observable b (productProjection V.mixedPairModels (some 1) x))) = _
  exact one_mul _

theorem mixedPairComparisonNiltest_vertical (a b : Fin W.outputDim)
    (z : (pi V.mixedPairModels).RealGroup)
    (hz : z ∈ (pi V.mixedPairModels).filtration.realification.subgroup
      (∑ _ : MixedReplicatedIndex (n + 1), 1)) (x : (pi V.mixedPairModels).Space) :
    (V.mixedPairComparisonNiltest a b).observable (z • x) =
      CircleFourier.character
        ((realifyFunctional (piFrequency V.mixedPairFrequencies) z.coord : ℝ) :
          CircleFourier.Circle) * (V.mixedPairComparisonNiltest a b).observable x :=
  piNiltest_vertical V.mixedPairModels (V.mixedPairComparisonTests a b)
    V.mixedPairFrequencies _ _ _ (V.mixedPairComparisonTests_vertical a b) z hz x

end NativeSampleCorrelation

namespace NativePolynomialOrbitFactors

variable {n : ℕ} {p q r : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p} {i j : Fin W.outputDim}
  {V : NativeSampleCorrelation (fun _ : Fin (n + 2) => 1) (n + 1) q
    Finset.univ (fun z : Fin (n + 2) → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.mixedAntisymmetric i j (fun k => ((z k).val : ℤ)))}
  (R : NativePolynomialOrbitFactors (pi V.mixedPairModels)
    V.mixedPairPolynomial (piFrequency V.mixedPairFrequencies)
    (fun _ : Fin (n + 2) => (N : ℝ)) r)
  [TopologicalSpace (ℝ ⊗[ℚ] V.MixedPairAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] V.MixedPairAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] V.MixedPairAlgebra)]
  [T2Space (ℝ ⊗[ℚ] V.MixedPairAlgebra)]

theorem mixed_pair_comparison_invariant (a b : Fin W.outputDim)
    (z : (pi V.mixedPairModels).RealGroup)
    (hz : z.coord ∈ (pi V.mixedPairModels).filtration.realGradedRefiltrationLayer
      R.subalgebra (∑ _ : MixedReplicatedIndex (n + 1), 1)) (x : (pi V.mixedPairModels).Space) :
    (V.mixedPairComparisonNiltest a b).observable (z • x) =
      (V.mixedPairComparisonNiltest a b).observable x := by
  have htop : z ∈ (pi V.mixedPairModels).filtration.realification.subgroup
      (∑ _ : MixedReplicatedIndex (n + 1), 1) :=
    (pi V.mixedPairModels).filtration.realGradedRefiltrationLayer_le R.subalgebra _ hz
  rw [V.mixedPairComparisonNiltest_vertical a b z htop, R.kills_top z.coord hz]
  simp only [AddCircle.coe_zero, CircleFourier.character_zero, one_mul]

end NativePolynomialOrbitFactors

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.DiagonalRowTransfer
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem exists_native_common_factor_products :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ J K : Type*} [Fintype K] {w : σ → ℕ} {s : ℕ} {p : ℝ},
      0 ≤ p → (Fintype.card K : ℝ) ≤ Real.exp p →
      ∀ (F : J → K → (σ → ℤ) → ℂ) (U : K → (σ → ℤ) → ℂ),
        (∀ j k, Nonempty (NativeIntegerExpansion w s p (F j k))) →
        (∀ a b, Nonempty (NativeIntegerExpansion w s p
          (fun x => U a x * star (U b x)))) →
        ∀ i j, Nonempty (NativeIntegerExpansion w s ((p + C) ^ C)
          (fun x => (∑ a, F i a x * U a x) * star (∑ b, F j b x * U b x))) := by
  obtain ⟨A, _, hmul⟩ := NativeIntegerExpansion.exists_mul_budget
  let X : Polynomial ℕ := Polynomial.X
  let R := X + (X + Polynomial.C A) ^ A + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((R + Polynomial.C A) ^ A + 2 * X)
  refine ⟨C, hC, ?_⟩
  intro σ J K _ w s p hp hK F U hF hU i j
  classical
  let r := p + (p + A) ^ A + 2
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hpr : p ≤ r := by
    have : 0 ≤ (p + A) ^ A := by positivity
    dsimp [r]
    linarith
  have har : (p + A) ^ A ≤ r := by dsimp [r]; linarith
  have hcost : (r + A) ^ A + 2 * p ≤ (p + C) ^ C := by
    simpa [X, R, r, Polynomial.eval₂_pow] using hbudget p hp
  have hterm (a b : K) : Nonempty (NativeIntegerExpansion w s ((r + A) ^ A)
      (fun x => (F i a x * star (F j b x)) * (U a x * star (U b x)))) := by
    obtain ⟨E⟩ := hmul hp (Classical.choice (hF i a)) (Classical.choice (hF j b)).conjugate
    exact hmul hr (E.mono har) ((Classical.choice (hU a b)).mono hpr)
  have hcount : (Fintype.card (K × K) : ℝ) ≤ Real.exp (2 * p) := by
    rw [Fintype.card_prod, Nat.cast_mul, two_mul, Real.exp_add]
    exact mul_le_mul hK hK (Nat.cast_nonneg _) (Real.exp_nonneg _)
  have hcoeff : (∑ _ : K × K, ‖(1 : ℂ)‖) ≤ Real.exp (2 * p) := by simpa using hcount
  let E := (NativeIntegerExpansion.weightedSum
    (fun ab : K × K => Classical.choice (hterm ab.1 ab.2)) (fun _ => (1 : ℂ))
    (by positivity : 0 ≤ 2 * p) hcount hcoeff).mono hcost
  have heq : (fun x => ∑ ab : K × K,
      (1 : ℂ) * ((F i ab.1 x * star (F j ab.2 x)) * (U ab.1 x * star (U ab.2 x)))) =
      (fun x => (∑ a, F i a x * U a x) * star (∑ b, F j b x * U b x)) := by
    funext x
    simp only [one_mul, Fintype.sum_prod_type, star_sum, star_mul]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  exact ⟨heq ▸ E⟩

theorem norm_mul_star_sub_mul_star_le_of_le_one {a b c d : ℂ}
    (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    ‖a * star b - c * star d‖ ≤ ‖a - c‖ + ‖b - d‖ := by
  calc
    _ = ‖(a - c) * star b + c * star (b - d)‖ := by
      congr 1
      simp only [star_sub]
      ring
    _ ≤ ‖(a - c) * star b‖ + ‖c * star (b - d)‖ := norm_add_le _ _
    _ = ‖a - c‖ * ‖b‖ + ‖c‖ * ‖b - d‖ := by simp only [norm_mul, norm_star]
    _ ≤ _ := add_le_add (mul_le_of_le_one_right (norm_nonneg _) hb)
      (mul_le_of_le_one_left (norm_nonneg _) hc)

end Erdos3

end

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff
  NativePairPartition.finite

theorem NativePairPartition.partition_sum_norm {p q r b ε : ℝ}
    {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p}
    {N : ℕ} [NeZero N] {i j : Fin W.outputDim}
    {V : NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 q
      Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
      (fun z => W.antisymmetricKernel i j ((z 0).val : ℤ) ((z 1).val : ℤ))}
    {R : NativePolynomialOrbitFactors (pi V.antisymmetricPairModels)
      V.antisymmetricPairPolynomial (piFrequency V.antisymmetricPairFrequencies)
      (fun _ : Fin 2 => (N : ℝ)) r}
    (P : NativePairPartition R b ε) (k : Fin 2) (out : Fin W.outputDim)
    (x : Fin 2 → ZMod N) :
    ‖∑ cell, ((∏ z, P.weight (cell z) (x z) : ℝ) : ℂ) *
      R.pairAnchoredVector (fun z => ((P.anchor cell z).val : ℤ)) k out
        (fun z => ((x z).val : ℤ))‖ ≤ 1 := by
  classical
  exact norm_positive_partition_sum_le_one
    (fun cell : Fin 2 → P.I => ∏ z, P.weight (cell z) (x z))
    (fun cell => R.pairAnchoredVector (fun z => ((P.anchor cell z).val : ℤ)) k out
      (fun z => ((x z).val : ℤ)))
    (fun cell => Finset.prod_nonneg (fun z _ => ((P.positive (cell z)).unit_interval (x z)).1))
    (sum_productPartitionWeight (fun (_ : Fin 2) a x => P.weight a x) (fun _ => P.total) x)
    (fun cell => R.pairAnchoredVector_norm _ _ _ _)

theorem exists_global_pair_comparison :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q r u b ε : ℝ}
      {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p}
      {N : ℕ} [NeZero N] {i j : Fin W.outputDim}
      {V : NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 q
        Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => W.antisymmetricKernel i j ((z 0).val : ℤ) ((z 1).val : ℤ))}
      (R : NativePolynomialOrbitFactors (pi V.antisymmetricPairModels)
        V.antisymmetricPairPolynomial (piFrequency V.antisymmetricPairFrequencies)
        (fun _ : Fin 2 => (N : ℝ)) r),
      0 ≤ r → 0 ≤ u → 0 ≤ b → R.HasOuterValueControl u →
      NativePairPartition R b ε →
      ∃ G : Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ,
        (∀ out₀ out₁, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1
          ((p + q + r + u + b + C) ^ C) (G out₀ out₁))) ∧
        (∀ a b (x : Fin 2 → ZMod N), ‖G a b (fun z => ((x z).val : ℤ))‖ ≤ 1) ∧
        (∀ a b, (𝔼 x : Fin 2 → ZMod N,
          ‖W.antisymmetricKernel a b ((x 0).val : ℤ) ((x 1).val : ℤ) -
            G a b (fun z => ((x z).val : ℤ))‖) ≤ 2 * ε) := by
  obtain ⟨A, _, hcommon⟩ := exists_common_anchor_approximation
  obtain ⟨B, _, hanchor⟩ := exists_antisymmetric_anchor_equivalence
  obtain ⟨D, _, hproducts⟩ := exists_native_common_factor_products
  let X : Polynomial ℕ := Polynomial.X
  let T := X + (X + Polynomial.C A) ^ A + (X + Polynomial.C B) ^ B + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((T + Polynomial.C D) ^ D)
  refine ⟨C, hC, ?_⟩
  intro p q r u b ε W N _ i j V R hr hu hb houter P
  classical
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hq : 0 ≤ q := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  let v := p + q + r + u + b
  let t := v + (v + A) ^ A + (v + B) ^ B + 2
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hA : 0 ≤ (v + A) ^ A := by positivity
  have hB : 0 ≤ (v + B) ^ B := by positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hpt : p ≤ t := by dsimp [t, v]; linarith
  have hAt : (p + q + r + u + b + A) ^ A ≤ t := by change (v + A) ^ A ≤ t; dsimp [t]; linarith
  have hBt : (p + q + r + u + B) ^ B ≤ t := by
    calc
      _ ≤ (v + B) ^ B := by
        apply pow_le_pow_left₀ (by positivity)
        dsimp [v]
        linarith
      _ ≤ t := by dsimp [t]; linarith
  have hcost : (t + D) ^ D ≤ (p + q + r + u + b + C) ^ C := by
    simpa [X, T, t, v, Polynomial.eval₂_pow] using hbudget v hv
  have hzero (k : Fin 2) : |((0 : Fin 2 → ℤ) k : ℝ)| ≤ (N : ℝ) := by simp
  obtain ⟨F, hF, _, hrepr, herr⟩ := hcommon R hr hu hb houter P 0 hzero 0
  let U := R.pairAnchoredVector 0 0
  let Q (k : Fin 2) (out : Fin W.outputDim) (x : Fin 2 → ℤ) := ∑ a, F k out a x * U a x
  let G (a b : Fin W.outputDim) (x : Fin 2 → ℤ) := Q 1 b x * star (Q 0 a x)
  have hU := (hanchor R hr hu houter 0 0 hzero hzero 0 0).mono hBt
  have hG (out₀ out₁ : Fin W.outputDim) : Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1
      ((p + q + r + u + b + C) ^ C) (G out₀ out₁)) := by
    obtain ⟨E⟩ := hproducts ht
      (by simpa only [Fintype.card_fin] using W.output_bound.trans (Real.exp_le_exp.mpr hpt))
      (fun k : Fin 2 × Fin W.outputDim => F k.1 k.2) U
      (fun k a => ⟨(Classical.choice (hF k.1 k.2 a)).mono hAt⟩)
      hU.expansion (1, out₁) (0, out₀)
    exact ⟨E.mono hcost⟩
  have hQcap (k : Fin 2) (out : Fin W.outputDim) (x : Fin 2 → ZMod N) :
      ‖Q k out (fun z => ((x z).val : ℤ))‖ ≤ 1 := by
    have heq := hrepr k out x
    change Q k out (fun z => ((x z).val : ℤ)) = _ at heq
    rw [heq]
    exact P.partition_sum_norm k out x
  refine ⟨G, hG, ?_, ?_⟩
  · intro a b x
    dsimp only [G]
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hQcap 1 b x)).trans (hQcap 0 a x)
  · intro a b
    have hpoint (x : Fin 2 → ZMod N) :
        ‖W.antisymmetricKernel a b ((x 0).val : ℤ) ((x 1).val : ℤ) -
          G a b (fun z => ((x z).val : ℤ))‖ ≤
        ‖W.eval b (correlationInput ((x 1).val : ℤ) ((x 0).val : ℤ)) -
          Q 1 b (fun z => ((x z).val : ℤ))‖ +
        ‖W.eval a (correlationInput ((x 0).val : ℤ) ((x 1).val : ℤ)) -
          Q 0 a (fun z => ((x z).val : ℤ))‖ := by
      dsimp only [NativeMultidegreeNilcharacter.antisymmetricKernel, G]
      rw [mul_comm (star _) (W.eval b _)]
      exact norm_mul_star_sub_mul_star_le_of_le_one (W.norm_eval a _) (hQcap 1 b x)
    have hmean := Finset.expect_le_expect (s := Finset.univ) (fun x _ => hpoint x)
    rw [Finset.expect_add_distrib] at hmean
    have hfirst := herr 1 b
    have hsecond := herr 0 a
    change (𝔼 x : Fin 2 → ZMod N,
      ‖W.eval b (correlationInput ((x 1).val : ℤ) ((x 0).val : ℤ)) -
        Q 1 b (fun z => ((x z).val : ℤ))‖) ≤ ε at hfirst
    change (𝔼 x : Fin 2 → ZMod N,
      ‖W.eval a (correlationInput ((x 0).val : ℤ) ((x 1).val : ℤ)) -
        Q 0 a (fun z => ((x z).val : ℤ))‖) ≤ ε at hsecond
    linarith

end Erdos3

end

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

theorem exists_precise_global_pair_comparison :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q r e : ℝ}
      {W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p}
      {N : ℕ} [NeZero N] {i j : Fin W.outputDim}
      {V : NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 q
        Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => W.antisymmetricKernel i j ((z 0).val : ℤ) ((z 1).val : ℤ))}
      (_R : NativePolynomialOrbitFactors (pi V.antisymmetricPairModels)
        V.antisymmetricPairPolynomial (piFrequency V.antisymmetricPairFrequencies)
        (fun _ : Fin 2 => (N : ℝ)) r),
      0 ≤ r → 0 ≤ e → Real.exp ((p + q + r + e + C) ^ C) ≤ (N : ℝ) →
      ∃ G : Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ,
        (∀ a b, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1
          ((p + q + r + e + C) ^ C) (G a b))) ∧
        (∀ a b (x : Fin 2 → ZMod N), ‖G a b (fun z => ((x z).val : ℤ))‖ ≤ 1) ∧
        (∀ a b, (𝔼 x : Fin 2 → ZMod N,
          ‖W.antisymmetricKernel a b ((x 0).val : ℤ) ((x 1).val : ℤ) -
            G a b (fun z => ((x z).val : ℤ))‖) ≤ Real.exp (-e)) := by
  obtain ⟨A, _, hlocal⟩ := exists_antisymmetric_pair_local_approximation
  obtain ⟨B, _, hfrozen⟩ := exists_antisymmetric_pair_frozen_reduction
  obtain ⟨D, _, hpartition⟩ := exists_antisymmetric_pair_precise_partition
  obtain ⟨E, _, hglobal⟩ := exists_global_pair_comparison
  let X : Polynomial ℕ := Polynomial.X
  let L := (X + Polynomial.C A) ^ A
  let K := (X + Polynomial.C B) ^ B
  let T := L + K + X + 2
  let Z := (T + (X + 1) + Polynomial.C D) ^ D
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (Z + (X + K + Z + Polynomial.C E) ^ E)
  refine ⟨C, hC, ?_⟩
  intro p q r e W N _ i j V R hr he hN
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hq : 0 ≤ q := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  let v := p + q + r + e
  let b := (v + A) ^ A
  let c := (v + B) ^ B
  let t := b + c + v + 2
  let z := (t + (e + 1) + D) ^ D
  let zmax := (t + (v + 1) + D) ^ D
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hev : e ≤ v := by dsimp [v]; linarith
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hzmax : 0 ≤ zmax := by dsimp [zmax]; positivity
  have hbt : b ≤ t := by dsimp [t]; linarith
  have hct : c ≤ t := by dsimp [t]; linarith
  have hzz : z ≤ zmax := by
    apply pow_le_pow_left₀ (by positivity)
    dsimp [v]
    linarith
  have hsum : zmax + (v + c + zmax + E) ^ E ≤ (p + q + r + e + C) ^ C := by
    simpa [X, L, K, T, Z, b, c, t, zmax, v, Polynomial.eval₂_pow] using hbudget v hv
  have hzC : zmax ≤ (p + q + r + e + C) ^ C :=
    (le_add_of_nonneg_right (by positivity)).trans hsum
  have hGC : (v + c + zmax + E) ^ E ≤ (p + q + r + e + C) ^ C :=
    (le_add_of_nonneg_left hzmax).trans hsum
  have hloc : R.HasPairLocalApproximation b :=
    R.hasPairLocalApproximation_mono (hlocal R hr) (by
      apply pow_le_pow_left₀ (by positivity)
      dsimp [v]
      linarith)
  have hred : R.HasPairFrozenReduction c :=
    R.hasPairFrozenReduction_mono (hfrozen R hr) (by
      apply pow_le_pow_left₀ (by positivity)
      dsimp [v]
      linarith)
  obtain ⟨P⟩ := hpartition R hloc hred ht (by linarith : 0 ≤ e + 1) hbt hct
    ((Real.exp_le_exp.mpr (hzz.trans hzC)).trans hN)
  obtain ⟨u, hu, huc, houter, _⟩ := hred
  obtain ⟨G, hG, hcap, herr⟩ := hglobal R hr hu hz houter P
  have hcost : (p + q + r + u + z + E) ^ E ≤ (p + q + r + e + C) ^ C := by
    apply le_trans _ hGC
    apply pow_le_pow_left₀ (by positivity)
    dsimp [v]
    linarith
  refine ⟨G, ?_, hcap, ?_⟩
  · intro a b
    exact ⟨(Classical.choice (hG a b)).mono hcost⟩
  · intro a b
    apply (herr a b).trans
    have hh := exp_sub_one_le_half_exp (-e)
    have hid : -(e + 1) = -e - 1 := by ring
    rw [hid]
    linarith

end Erdos3

end

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

theorem exists_quadratic_pair_orbit_factors :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm 3 f →
      ∃ q r : ℝ, 0 ≤ q ∧ q ≤ (p + C) ^ C ∧ 0 ≤ r ∧ r ≤ (p + C) ^ C ∧
        ∃ H : Finset (ZMod N), H.Nonempty ∧ Real.exp (-q) * N ≤ (H.card : ℝ) ∧
          ∃ M : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) q,
            ∃ i : Fin M.outputDim,
              (∀ h ∈ H, Real.exp (-q) ≤
                ‖𝔼 n : ZMod N, multiplicativeDerivative f h n *
                  star (M.evalCyclic N i (correlationInput h n))‖) ∧
              ∃ i' j' : Fin M.outputDim,
                ∃ V : NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 r
                  Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
                  (fun z => M.antisymmetricKernel i' j' ((z 0).val : ℤ) ((z 1).val : ℤ)),
                  Nonempty (NativePolynomialOrbitFactors (pi V.antisymmetricPairModels)
                    V.antisymmetricPairPolynomial (piFrequency V.antisymmetricPairFrequencies)
                    (fun _ : Fin 2 => (N : ℝ)) ((p + C) ^ C)) := by
  obtain ⟨A, _, hdrop⟩ := exists_quadratic_pair_step_drop
  obtain ⟨B, _, horbit⟩ := exists_antisymmetric_pair_orbit_factors
  let X : Polynomial ℕ := Polynomial.X
  let T := (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (T + (3 * T + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp hN f hf hG
  let t := (p + A) ^ A
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hcost : t + (3 * t + B) ^ B ≤ (p + C) ^ C := by
    simpa [X, T, t, Polynomial.eval₂_pow] using hbudget p hp
  have htC : t ≤ (p + C) ^ C := (le_add_of_nonneg_right (by positivity)).trans hcost
  have hBC : (3 * t + B) ^ B ≤ (p + C) ^ C := (le_add_of_nonneg_left ht).trans hcost
  obtain ⟨q, r, hq, hqt, hr, hrt, H, hH, hdense, M, i, hderiv, i', j', V, ⟨F⟩⟩ :=
    hdrop hp ((Real.exp_le_exp.mpr htC).trans hN) f hf hG
  have hbound : (q + r + t + B) ^ B ≤ (p + C) ^ C := by
    apply le_trans _ hBC
    apply pow_le_pow_left₀ (by positivity)
    change q + r + t + B ≤ 3 * t + B
    linarith
  obtain ⟨R⟩ := horbit F ht ((Real.exp_le_exp.mpr hbound).trans hN)
  exact ⟨q, r, hq, hqt.trans htC, hr, hrt.trans htC, H, hH, hdense, M, i, hderiv, i', j', V,
    ⟨R.mono hbound (fun _ => by exact_mod_cast NeZero.pos N)⟩⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_quadratic_global_exchange :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p e : ℝ}, 0 ≤ p → 0 ≤ e →
      Real.exp ((p + e + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm 3 f →
      ∃ q : ℝ, 0 ≤ q ∧ q ≤ (p + C) ^ C ∧
        ∃ H : Finset (ZMod N), H.Nonempty ∧ Real.exp (-q) * N ≤ (H.card : ℝ) ∧
          ∃ M : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) q,
            ∃ i : Fin M.outputDim,
              (∀ h ∈ H, Real.exp (-q) ≤
                ‖𝔼 n : ZMod N, multiplicativeDerivative f h n *
                  star (M.evalCyclic N i (correlationInput h n))‖) ∧
              ∃ G : Fin M.outputDim → Fin M.outputDim → (Fin 2 → ℤ) → ℂ,
                (∀ a b, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1
                  ((p + e + C) ^ C) (G a b))) ∧
                (∀ a b (x : Fin 2 → ZMod N), ‖G a b (fun z => ((x z).val : ℤ))‖ ≤ 1) ∧
                (∀ a b, (𝔼 x : Fin 2 → ZMod N,
                  ‖M.antisymmetricKernel a b ((x 0).val : ℤ) ((x 1).val : ℤ) -
                    G a b (fun z => ((x z).val : ℤ))‖) ≤ Real.exp (-e)) := by
  obtain ⟨A, _, hpair⟩ := exists_quadratic_pair_orbit_factors
  obtain ⟨B, _, hcomparison⟩ := exists_precise_global_pair_comparison
  let X : Polynomial ℕ := Polynomial.X
  let T := (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (T + (3 * T + X + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro N _ p e hp he hN f hf hGowers
  let t := (p + e + A) ^ A
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hbase : (p + A) ^ A ≤ t := by
    apply pow_le_pow_left₀ (by positivity)
    linarith
  have hsum : t + (3 * t + (p + e) + B) ^ B ≤ (p + e + C) ^ C := by
    simpa [X, T, t, Polynomial.eval₂_pow] using hbudget (p + e) (add_nonneg hp he)
  have htC : t ≤ (p + e + C) ^ C :=
    (le_add_of_nonneg_right (by positivity)).trans hsum
  have hBC : (3 * t + (p + e) + B) ^ B ≤ (p + e + C) ^ C :=
    (le_add_of_nonneg_left ht).trans hsum
  have hbaseC : (p + A) ^ A ≤ (p + C) ^ C := by
    have hh : (p + A) ^ A + (3 * (p + A) ^ A + p + B) ^ B ≤ (p + C) ^ C := by
      simpa [X, T, Polynomial.eval₂_pow] using hbudget p hp
    exact (le_add_of_nonneg_right (by positivity)).trans hh
  obtain ⟨q, r, hq, hqt, hr, hrt, H, hH, hdense, M, i, hderiv, i', j', V, ⟨R⟩⟩ :=
    hpair hp ((Real.exp_le_exp.mpr (hbase.trans htC)).trans hN) f hf hGowers
  have hcost : (q + r + (p + A) ^ A + e + B) ^ B ≤ (p + e + C) ^ C := by
    apply le_trans _ hBC
    apply pow_le_pow_left₀ (by positivity)
    have hq' := hqt.trans hbase
    have hr' := hrt.trans hbase
    linarith
  obtain ⟨G, hG, hcap, herr⟩ := hcomparison R
    (by positivity : 0 ≤ (p + A) ^ A) he ((Real.exp_le_exp.mpr hcost).trans hN)
  refine ⟨q, hq, hqt.trans hbaseC, H, hH, hdense, M, i, hderiv, G, ?_, hcap, herr⟩
  intro a b
  exact ⟨(Classical.choice (hG a b)).mono hcost⟩

end Erdos3

end

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

theorem exists_quadratic_pair_projected_factors :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm 3 f →
      ∃ q r u : ℝ, 0 ≤ q ∧ q ≤ (p + C) ^ C ∧ 0 ≤ r ∧ r ≤ (p + C) ^ C ∧
        0 ≤ u ∧ u ≤ (p + C) ^ C ∧
        ∃ H : Finset (ZMod N), H.Nonempty ∧ Real.exp (-q) * N ≤ (H.card : ℝ) ∧
          ∃ M : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) q,
            ∃ i : Fin M.outputDim,
              (∀ h ∈ H, Real.exp (-q) ≤
                ‖𝔼 n : ZMod N, multiplicativeDerivative f h n *
                  star (M.evalCyclic N i (correlationInput h n))‖) ∧
              ∃ i' j' : Fin M.outputDim,
                ∃ V : NativeSampleCorrelation (fun _ : Fin 2 => 1) 1 r
                  Finset.univ (fun z : Fin 2 → ZMod N => fun k => ((z k).val : ℤ))
                  (fun z => M.antisymmetricKernel i' j' ((z 0).val : ℤ) ((z 1).val : ℤ)),
                  ∃ R : NativePolynomialOrbitFactors (pi V.antisymmetricPairModels)
                    V.antisymmetricPairPolynomial (piFrequency V.antisymmetricPairFrequencies)
                    (fun _ : Fin 2 => (N : ℝ)) u,
                    R.HasPairProjectionControl ((p + C) ^ C) := by
  obtain ⟨A, _, horbit⟩ := exists_quadratic_pair_orbit_factors
  obtain ⟨B, _, hcontrol⟩ := exists_antisymmetric_pair_projection_control
  let X : Polynomial ℕ := Polynomial.X
  let T := (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (T + (3 * T + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp hN f hf hG
  let t := (p + A) ^ A
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hcost : t + (3 * t + B) ^ B ≤ (p + C) ^ C := by
    simpa [X, T, t, Polynomial.eval₂_pow] using hbudget p hp
  have htC : t ≤ (p + C) ^ C := (le_add_of_nonneg_right (by positivity)).trans hcost
  have hBC : (3 * t + B) ^ B ≤ (p + C) ^ C := (le_add_of_nonneg_left ht).trans hcost
  obtain ⟨q, r, hq, hqt, hr, hrt, H, hH, hdense, M, i, hderiv, i', j', V, ⟨R⟩⟩ :=
    horbit hp ((Real.exp_le_exp.mpr htC).trans hN) f hf hG
  have hbound : (q + r + t + B) ^ B ≤ (p + C) ^ C := by
    apply le_trans _ hBC
    apply pow_le_pow_left₀ (by positivity)
    change q + r + t + B ≤ 3 * t + B
    linarith
  have hproj : R.HasPairProjectionControl ((q + r + t + B) ^ B) := hcontrol R ht
  exact ⟨q, r, t, hq, hqt.trans htC, hr, hrt.trans htC, ht, htC, H, hH, hdense,
    M, i, hderiv, i', j', V, R, R.hasPairProjectionControl_mono hproj hbound⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_quadratic_approximate_integration :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p e : ℝ}, 0 ≤ p → 0 ≤ e →
      Real.exp ((p + e + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm 3 f →
      ∃ q : ℝ, 0 ≤ q ∧ q ≤ (p + C) ^ C ∧
        ∃ H : Finset (ZMod N), H.Nonempty ∧ Real.exp (-q) * N ≤ (H.card : ℝ) ∧
          ∃ M : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) q,
            ∃ i : Fin M.outputDim,
              (∀ h ∈ H, Real.exp (-q) ≤
                ‖𝔼 n : ZMod N, multiplicativeDerivative f h n *
                  star (M.evalCyclic N i (correlationInput h n))‖) ∧
              ∃ F : (Fin M.outputDim × Fin M.outputDim) →
                  (Fin M.outputDim × Fin M.outputDim × Fin M.outputDim) → (Fin 2 → ℤ) → ℂ,
                (∀ a b, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1
                  ((p + e + C) ^ C) (F a b))) ∧
                (∀ a b (x : Fin 2 → ZMod N), ‖F a b (fun z => ((x z).val : ℤ))‖ ≤ M.outputDim) ∧
                (∀ a b, (𝔼 x : Fin 2 → ZMod N,
                  ‖M.quadraticDiagonalDerivative a (fun z => ((x z).val : ℤ)) *
                      star (M.quadraticSquareTriple b (fun z => ((x z).val : ℤ))) -
                    F a b (fun z => ((x z).val : ℤ))‖) ≤ Real.exp (-e)) := by
  obtain ⟨A, _, hglobal⟩ := exists_quadratic_global_exchange
  obtain ⟨B, _, hcompare⟩ := NativeMultidegreeNilcharacter.exists_quadratic_diagonal_square_comparison
  let X : Polynomial ℕ := Polynomial.X
  let U := (X + Polynomial.C A) ^ A
  let T := (X + U + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (U + T + (U + T + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro N _ p e hp he hN f hf hGowers
  let u := (p + A) ^ A
  let v := p + e
  let umax := (v + A) ^ A
  let t := (p + (e + u) + A) ^ A
  let tmax := (v + umax + A) ^ A
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have humax : 0 ≤ umax := by dsimp [umax]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have htmax : 0 ≤ tmax := by dsimp [tmax]; positivity
  have hsum : umax + tmax + (umax + tmax + B) ^ B ≤ (p + e + C) ^ C := by
    simpa [X, U, T, umax, tmax, v, Polynomial.eval₂_pow] using hbudget v hv
  have htC : tmax ≤ (p + e + C) ^ C := by
    have : 0 ≤ (umax + tmax + B) ^ B := by positivity
    linarith
  have hcompareC : (umax + tmax + B) ^ B ≤ (p + e + C) ^ C := by linarith
  have hqu : u ≤ (p + C) ^ C := by
    have hh : u + (p + u + A) ^ A + (u + (p + u + A) ^ A + B) ^ B ≤ (p + C) ^ C := by
      simpa [X, U, T, u, Polynomial.eval₂_pow] using hbudget p hp
    have h₁ : 0 ≤ (p + u + A) ^ A := by positivity
    have h₂ : 0 ≤ (u + (p + u + A) ^ A + B) ^ B := by positivity
    linarith
  have hu_le : u ≤ umax := by
    apply pow_le_pow_left₀ (by positivity)
    dsimp [v]
    linarith
  have ht_le : t ≤ tmax := by
    apply pow_le_pow_left₀ (by positivity)
    dsimp [v]
    linarith
  obtain ⟨q, hq, hqb, H, hH, hdense, M, i, hderiv, G, hG, hcap, herr⟩ :=
    hglobal hp (add_nonneg he hu) ((Real.exp_le_exp.mpr (ht_le.trans htC)).trans hN) f hf hGowers
  obtain ⟨F, hF, hnorm, herror⟩ := hcompare M G ht hG hcap herr
  have hcost : (q + t + B) ^ B ≤ (p + e + C) ^ C := by
    apply le_trans _ hcompareC
    apply pow_le_pow_left₀ (by positivity)
    change q + t + B ≤ umax + tmax + B
    have hqmax := hqb.trans hu_le
    linarith
  have herrorC : (M.outputDim : ℝ) * Real.exp (-(e + u)) ≤ Real.exp (-e) := by
    calc
      _ ≤ Real.exp q * Real.exp (-(e + u)) :=
        mul_le_mul_of_nonneg_right M.output_bound (Real.exp_nonneg _)
      _ = Real.exp (q - (e + u)) := by rw [← Real.exp_add]; rfl
      _ ≤ _ := Real.exp_le_exp.mpr (by change q ≤ u at hqb; linarith)
  refine ⟨q, hq, hqb.trans hqu, H, hH, hdense, M, i, hderiv, F, ?_, hnorm, ?_⟩
  · intro a b
    exact ⟨(Classical.choice (hF a b)).mono hcost⟩
  · intro a b
    exact (herror a b).trans herrorC

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

theorem quadratic_original_error_bound {d u e N : ℝ} (hd : 0 ≤ d) (hu : 0 ≤ u)
    (hdu : d ≤ Real.exp u) (hN : Real.exp (e + 4 * u + 40) ≤ N) :
    d ^ 4 * ((d ^ 2 + 1) * (d ^ 2 * ((1 + d ^ 2) *
      (4 * d ^ 2 * Real.exp (-(e + 12 * u + 40))))) +
        12 * Real.exp (-(e + 4 * u + 40)) + 2 / N) ≤ Real.exp (-e) := by
  have hp (n : ℕ) : d ^ n ≤ Real.exp ((n : ℝ) * u) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hd hdu n
  have h2 : d ^ 2 + 1 ≤ 2 * Real.exp (2 * u) := by
    have hh := hp 2
    norm_num only [Nat.cast_ofNat] at hh
    linarith [Real.one_le_exp (show 0 ≤ 2 * u by positivity)]
  have hplus : (d ^ 2 + 1) ^ 2 ≤ 4 * Real.exp (4 * u) := by
    calc
      _ ≤ (2 * Real.exp (2 * u)) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      _ = 4 * Real.exp (4 * u) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        norm_num
        ring_nf
  have hcoef : 4 * d ^ 8 * (d ^ 2 + 1) ^ 2 ≤ 16 * Real.exp (12 * u) := by
    calc
      _ ≤ 4 * Real.exp (8 * u) * (4 * Real.exp (4 * u)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_ofNat] using hp 8)
          (by norm_num)) hplus (by positivity) (by positivity)
      _ = _ := by rw [show 4 * Real.exp (8 * u) * (4 * Real.exp (4 * u)) =
        16 * (Real.exp (8 * u) * Real.exp (4 * u)) by ring, ← Real.exp_add]; congr 2; ring
  have hfirst : d ^ 4 * ((d ^ 2 + 1) * (d ^ 2 * ((1 + d ^ 2) *
      (4 * d ^ 2 * Real.exp (-(e + 12 * u + 40)))))) ≤ 16 * Real.exp (-(e + 40)) := by
    calc
      _ = (4 * d ^ 8 * (d ^ 2 + 1) ^ 2) * Real.exp (-(e + 12 * u + 40)) := by ring
      _ ≤ (16 * Real.exp (12 * u)) * Real.exp (-(e + 12 * u + 40)) :=
        mul_le_mul_of_nonneg_right hcoef (Real.exp_nonneg _)
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hfour : d ^ 4 ≤ Real.exp (4 * u) := by simpa only [Nat.cast_ofNat] using hp 4
  have hscaled : d ^ 4 * Real.exp (-(e + 4 * u + 40)) ≤ Real.exp (-(e + 40)) := by
    calc
      _ ≤ Real.exp (4 * u) * Real.exp (-(e + 4 * u + 40)) :=
        mul_le_mul_of_nonneg_right hfour (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hrecip : 1 / N ≤ Real.exp (-(e + 4 * u + 40)) := by
    have hh := one_div_le_one_div_of_le (Real.exp_pos _) hN
    simpa only [one_div, ← Real.exp_neg] using hh
  have hthird : d ^ 4 * (2 / N) ≤ 2 * Real.exp (-(e + 40)) := by
    have hh := (mul_le_mul_of_nonneg_left hrecip (pow_nonneg hd 4)).trans hscaled
    calc
      _ = 2 * (d ^ 4 * (1 / N)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (by norm_num)
  have hsum : d ^ 4 * ((d ^ 2 + 1) * (d ^ 2 * ((1 + d ^ 2) *
      (4 * d ^ 2 * Real.exp (-(e + 12 * u + 40))))) +
        12 * Real.exp (-(e + 4 * u + 40)) + 2 / N) ≤ 30 * Real.exp (-(e + 40)) := by
    nlinarith
  apply hsum.trans
  calc
    _ ≤ Real.exp 40 * Real.exp (-(e + 40)) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (40 : ℝ)]) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem exists_quadratic_original_integration :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p e : ℝ}, 0 ≤ p → 0 ≤ e →
      Real.exp ((p + e + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm 3 f →
      ∃ q : ℝ, 0 ≤ q ∧ q ≤ (p + C) ^ C ∧
        ∃ H : Finset (ZMod N), H.Nonempty ∧ Real.exp (-q) * N ≤ (H.card : ℝ) ∧
          ∃ M : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) q,
            ∃ i : Fin M.outputDim,
              (∀ h ∈ H, Real.exp (-q) ≤
                ‖𝔼 n : ZMod N, multiplicativeDerivative f h n *
                  star (M.evalCyclic N i (correlationInput h n))‖) ∧
              ∃ K : (Fin M.quadraticRoot.outputDim × Fin M.quadraticRoot.outputDim) →
                  Fin M.outputDim → Fin M.quadraticRoot.outputDim → (Fin 2 → ℤ) → ℂ,
                (∀ a j c, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1
                  ((p + e + C) ^ C) (K a j c))) ∧
                (∀ a j c, (𝔼 x : Fin 2 → ZMod N,
                  ‖M.quadraticRoot.cyclicDiagonalDerivative a x *
                      (M.eval j (fun k => ((x k).val : ℤ)) *
                        M.quadraticRoot.eval c (fun _ => ((x 0).val : ℤ))) -
                    K a j c (fun k => ((x k).val : ℤ))‖) ≤ Real.exp (-e)) := by
  obtain ⟨A, _, hglobal⟩ := exists_quadratic_global_exchange
  obtain ⟨B, _, hroot⟩ := NativeMultidegreeNilcharacter.exists_rootCyclicCorrection_expansion
  obtain ⟨D, _, horiginal⟩ := NativeMultidegreeNilcharacter.exists_originalDiagonalCorrection_expansion
  let X : Polynomial ℕ := Polynomial.X
  let U := (X + Polynomial.C A) ^ A
  let T := (X + 12 * U + 40 + Polynomial.C A) ^ A
  let S := (U + T + X + 4 * U + 40 + Polynomial.C B) ^ B
  let R := (U + S + Polynomial.C D) ^ D
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (U + T + X + 4 * U + 40 + S + R)
  refine ⟨C, hC, ?_⟩
  intro N _ p e hp he hN f hf hGowers
  let v := p + e
  let u := (p + A) ^ A
  let umax := (v + A) ^ A
  let t := (p + (e + 12 * u + 40) + A) ^ A
  let tmax := (v + 12 * umax + 40 + A) ^ A
  let b := e + 4 * u + 40
  let smax := (umax + tmax + v + 4 * umax + 40 + B) ^ B
  let rmax := (umax + smax + D) ^ D
  let δ : ℝ≥0 := ⟨Real.exp (-b), (Real.exp_pos _).le⟩
  have hδval : (δ : ℝ) = Real.exp (-b) := rfl
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have humax : 0 ≤ umax := by dsimp [umax]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have htmax : 0 ≤ tmax := by dsimp [tmax]; positivity
  have hsmax : 0 ≤ smax := by dsimp [smax]; positivity
  have hrmax : 0 ≤ rmax := by dsimp [rmax]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hδ : 0 < δ := Real.exp_pos _
  have hinv : (δ : ℝ)⁻¹ ≤ Real.exp b := by rw [hδval, ← Real.exp_neg, neg_neg]
  have hsum : umax + tmax + v + 4 * umax + 40 + smax + rmax ≤ (p + e + C) ^ C := by
    simpa [X, U, T, S, R, umax, tmax, smax, rmax, v, Polynomial.eval₂_pow] using hbudget v hv
  have hum : u ≤ umax := by
    apply pow_le_pow_left₀ (by positivity)
    dsimp [v]
    linarith
  have htm : t ≤ tmax := by
    apply pow_le_pow_left₀ (by positivity)
    dsimp [v]
    linarith
  have htC : tmax ≤ (p + e + C) ^ C := by linarith
  have hsC : smax ≤ (p + e + C) ^ C := by linarith
  have hrC : rmax ≤ (p + e + C) ^ C := by linarith
  have hbC : b ≤ (p + e + C) ^ C := by dsimp [b, v] at *; linarith
  have huC : u ≤ (p + C) ^ C := by
    have hh : u + (p + 12 * u + 40 + A) ^ A + p + 4 * u + 40 +
        (u + (p + 12 * u + 40 + A) ^ A + p + 4 * u + 40 + B) ^ B +
        (u + (u + (p + 12 * u + 40 + A) ^ A + p + 4 * u + 40 + B) ^ B + D) ^ D ≤ (p + C) ^ C := by
      simpa [X, U, T, S, R, u, Polynomial.eval₂_pow] using hbudget p hp
    have h1 : 0 ≤ (p + 12 * u + 40 + A) ^ A := by positivity
    have h2 : 0 ≤ (u + (p + 12 * u + 40 + A) ^ A + p + 4 * u + 40 + B) ^ B := by positivity
    have h3 : 0 ≤ (u + (u + (p + 12 * u + 40 + A) ^ A + p + 4 * u + 40 + B) ^ B + D) ^ D := by positivity
    linarith
  obtain ⟨q, hq, hqu, H, hH, hdense, M, i, hderiv, G, hG, hcap, herr⟩ :=
    hglobal hp (by positivity : 0 ≤ e + 12 * u + 40)
      ((Real.exp_le_exp.mpr (htm.trans htC)).trans hN) f hf hGowers
  have hqmax := hqu.trans hum
  have hs : (q + t + b + B) ^ B ≤ smax := by
    apply pow_le_pow_left₀ (by positivity)
    dsimp [b, v]
    linarith
  have hF (a c) : Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 smax
      (M.rootCyclicCorrection N δ G a c)) :=
    ⟨(Classical.choice (hroot M N δ hδ ht hb hinv G hG a c)).mono hs⟩
  have hfinal : (q + smax + D) ^ D ≤ (p + e + C) ^ C := by
    apply le_trans _ hrC
    apply pow_le_pow_left₀ (by positivity)
    linarith
  have herror := quadratic_original_error_bound (Nat.cast_nonneg M.outputDim) hu
    (M.output_bound.trans (Real.exp_le_exp.mpr hqu)) ((Real.exp_le_exp.mpr hbC).trans hN)
  have hrootError := M.rootCyclicCorrection_mean_error δ hδ G hcap herr
  refine ⟨q, hq, hqu.trans huC, H, hH, hdense, M, i, hderiv,
    M.originalDiagonalCorrection (M.rootCyclicCorrection N δ G), ?_, ?_⟩
  · intro a j c
    exact ⟨(Classical.choice (horiginal M hsmax (M.rootCyclicCorrection N δ G) hF a j c)).mono hfinal⟩
  · intro a j c
    apply (M.originalDiagonalCorrection_mean_error (M.rootCyclicCorrection N δ G) hrootError a j c).trans
    have hdim : M.quadraticRoot.outputDim = M.outputDim ^ 2 := rfl
    simp only [hdim, Nat.cast_pow, hδval]
    dsimp [b] at *
    simpa only [← pow_mul, Nat.reduceMul] using herror

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem unit_row_correlation_bound {H X I J : Type*}
    [Fintype H] [Fintype X] [Fintype I] [Fintype J]
    (f q : H → X → ℂ) (u : I → H → X → ℂ) (v : J → H → ℂ)
    (K : I → J → H → X → ℂ)
    (hf : ∀ h x, ‖f h x‖ ≤ 1)
    (hu : ∀ h x, ∑ i, ‖u i h x‖ ^ 2 = 1) (hv : ∀ h, ∑ j, ‖v j h‖ ^ 2 = 1)
    (huc : ∀ i h x, ‖u i h x‖ ≤ 1) (hvc : ∀ j h, ‖v j h‖ ≤ 1)
    {ε : ℝ} (herr : ∀ i j, (𝔼 h, 𝔼 x, ‖q h x * (u i h x * v j h) - K i j h x‖) ≤ ε) :
    (𝔼 h, ‖𝔼 x, f h x * star (q h x)‖) ≤
      (∑ ij : I × J, 𝔼 h, ‖𝔼 x, f h x * u ij.1 h x * star (K ij.1 ij.2 h x)‖) +
        Fintype.card (I × J) * ε := by
  let z (ij : I × J) (h : H) (x : X) := u ij.1 h x * v ij.2 h
  have hz (h : H) (x : X) : ∑ ij : I × J, ‖z ij h x‖ ^ 2 = 1 := by
    simp only [z, Fintype.sum_prod_type, norm_mul, mul_pow, ← Finset.mul_sum, hv, mul_one, hu]
  have hzc (ij : I × J) (h : H) (x : X) : ‖z ij h x‖ ≤ 1 := by
    dsimp only [z]
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (huc _ _ _)).trans (hvc _ _)
  let t (ij : I × J) (h : H) (x : X) := star (z ij h x) * K ij.1 ij.2 h x
  have he (h : H) (x : X) : ‖q h x - ∑ ij, t ij h x‖ ≤
      ∑ ij : I × J, ‖q h x * z ij h x - K ij.1 ij.2 h x‖ := by
    have hh := norm_unit_vector_exchange_error (fun ij => star (z ij h x))
      (by simpa only [norm_star] using hz h x)
      (fun ij => by simpa only [norm_star] using hzc ij h x)
      (q h x) (fun ij => star (K ij.1 ij.2 h x))
    simpa only [t, star_star, ← star_mul, ← star_sub, norm_star, mul_comm] using hh
  have hterm (ij : I × J) (h : H) :
      ‖𝔼 x, f h x * star (t ij h x)‖ ≤ ‖𝔼 x, f h x * u ij.1 h x * star (K ij.1 ij.2 h x)‖ := by
    have heq : (𝔼 x, f h x * star (t ij h x)) =
        v ij.2 h * (𝔼 x, f h x * u ij.1 h x * star (K ij.1 ij.2 h x)) := by
      rw [Finset.mul_expect]
      apply Finset.expect_congr rfl
      intro x _
      simp only [t, z, star_mul, star_star]
      ring
    rw [heq, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hvc _ _)
  have hp (h : H) : ‖𝔼 x, f h x * star (q h x)‖ ≤
      (∑ ij : I × J, ‖𝔼 x, f h x * u ij.1 h x * star (K ij.1 ij.2 h x)‖) +
        (𝔼 x, ∑ ij : I × J, ‖q h x * z ij h x - K ij.1 ij.2 h x‖) := by
    apply (norm_correlation_partition_bound (f h) (q h) (fun ij => t ij h) (hf h)).trans
    exact add_le_add (Finset.sum_le_sum (fun ij _ => hterm ij h))
      (Finset.expect_le_expect (fun x _ => he h x))
  have hm := Finset.expect_le_expect (s := Finset.univ) (fun h _ => hp h)
  simp only [Finset.expect_add_distrib, Finset.expect_sum_comm] at hm
  apply hm.trans
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ _ij : I × J, ε := Finset.sum_le_sum (fun ij _ => herr ij.1 ij.2)
    _ = _ := by simp

namespace NativeMultidegreeNilcharacter

theorem cyclicDiagonalDerivative_unit {p : ℝ} {N : ℕ} [NeZero N]
    (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p) (x : Fin 2 → ZMod N) :
    ∑ a : Fin W.outputDim × Fin W.outputDim, ‖W.cyclicDiagonalDerivative a x‖ ^ 2 = 1 := by
  simp only [cyclicDiagonalDerivative, Fintype.sum_prod_type, norm_mul, norm_star,
    mul_pow, ← Finset.mul_sum, W.unit_eval, mul_one]

theorem cyclicDiagonalDerivative_norm {p : ℝ} {N : ℕ} [NeZero N]
    (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p)
    (a : Fin W.outputDim × Fin W.outputDim) (x : Fin 2 → ZMod N) :
    ‖W.cyclicDiagonalDerivative a x‖ ≤ 1 := by
  rw [cyclicDiagonalDerivative, norm_mul, norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) (W.norm_eval _ _)).trans (W.norm_eval _ _)

theorem original_diagonal_row_correlation_bound {p ε : ℝ} {N : ℕ} [NeZero N]
    (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p) (i : Fin W.outputDim)
    (f : ZMod N → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (K : (Fin W.quadraticRoot.outputDim × Fin W.quadraticRoot.outputDim) →
      Fin W.quadraticRoot.outputDim → (Fin 2 → ℤ) → ℂ)
    (herr : ∀ a c, (𝔼 x : Fin 2 → ZMod N,
      ‖W.quadraticRoot.cyclicDiagonalDerivative a x *
        (W.eval i (fun k => ((x k).val : ℤ)) * W.quadraticRoot.eval c (fun _ => ((x 0).val : ℤ))) -
        K a c (fun k => ((x k).val : ℤ))‖) ≤ ε) :
    (𝔼 h : ZMod N, ‖𝔼 n : ZMod N, multiplicativeDerivative f h n *
        star (W.evalCyclic N i (correlationInput h n))‖) ≤
      (∑ ac : (Fin W.quadraticRoot.outputDim × Fin W.quadraticRoot.outputDim) × Fin W.quadraticRoot.outputDim,
        𝔼 h : ZMod N, ‖𝔼 n : ZMod N, multiplicativeDerivative f h n *
          W.quadraticRoot.cyclicDiagonalDerivative ac.1 ![h, n] *
            star (K ac.1 ac.2 ![(h.val : ℤ), (n.val : ℤ)])‖) +
        (W.quadraticRoot.outputDim : ℝ) ^ 3 * ε := by
  have hinput (h n : ZMod N) : (fun k => ((![h, n] k).val : ℤ)) = ![(h.val : ℤ), (n.val : ℤ)] := by
    funext k
    fin_cases k <;> rfl
  have heval (h n : ZMod N) : W.evalCyclic N i (correlationInput h n) = W.eval i ![(h.val : ℤ), (n.val : ℤ)] := by
    unfold evalCyclic
    congr 1
    funext k
    fin_cases k <;> rfl
  have hh := unit_row_correlation_bound (multiplicativeDerivative f)
    (fun h n => W.eval i ![(h.val : ℤ), (n.val : ℤ)])
    (fun a h n => W.quadraticRoot.cyclicDiagonalDerivative a ![h, n])
    (fun c h => W.quadraticRoot.eval c (fun _ => (h.val : ℤ)))
    (fun a c h n => K a c ![(h.val : ℤ), (n.val : ℤ)])
    (fun h => multiplicativeDerivative_norm_le_one f hf h)
    (fun h n => W.quadraticRoot.cyclicDiagonalDerivative_unit ![h, n])
    (fun h => W.quadraticRoot.unit_eval _) (fun a h n => W.quadraticRoot.cyclicDiagonalDerivative_norm a ![h, n])
    (fun c h => W.quadraticRoot.norm_eval _ _) (ε := ε) (by
      intro a c
      have he := herr a c
      rw [expect_fin_two] at he
      simpa only [hinput, Matrix.cons_val_zero, mul_assoc, mul_comm, mul_left_comm] using he)
  have hc : (Fintype.card ((Fin W.quadraticRoot.outputDim × Fin W.quadraticRoot.outputDim) × Fin W.quadraticRoot.outputDim) : ℝ) =
      (W.quadraticRoot.outputDim : ℝ) ^ 3 := by simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; ring
  simpa only [heval, hc] using hh

end NativeMultidegreeNilcharacter
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.NativeRankIteration
noncomputable section
namespace OAI

section

namespace Erdos3.NativeCorrelationStructure

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff

variable {s N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}

noncomputable def absorbRankZero (W : NativeCorrelationStructure (s + 1) 0 N p f) (hp : 0 ≤ p) :
    NativeMixedCorrelation (s + 1) N (productNiltestBudget (p + 4)) f := by
  have hq : 0 ≤ p + 4 := by linarith
  have hpq : p ≤ productNiltestBudget (p + 4) :=
    (show p ≤ p + 4 by linarith).trans (le_productNiltestBudget hq)
  refine {
    shifts := W.shifts
    nonempty := W.nonempty
    density := (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hpq))
      (Nat.cast_nonneg _)).trans W.density
    mixed := W.mixed.mono hpq
    correlation := ?_
  }
  intro h hh
  have hin : Nonempty (NativeVectorCorrelation s N p
      (fun ij : Fin W.mixed.outputDim × Fin W.family.outputDim => fun x =>
        nativeMixedResidual f W.mixed h ij.1 x *
          star ((W.family.lowerComponent ij.2 h).evalCyclic N (fun _ => x)))) := by
    have hc := W.correlation h hh
    change Nonempty (NativeVectorCorrelation s N p
      (fun (ij : Fin W.mixed.outputDim × Fin W.family.outputDim) x =>
        multiplicativeDerivative f h x * star (W.mixed.evalCyclic N ij.1 (correlationInput h x)) *
          star (W.family.evalCyclic N ij.2 h x))) at hc
    simpa only [nativeMixedResidual, NativeDegreeRankFamily.lowerComponent_evalCyclic] using hc
  obtain ⟨V⟩ := hin
  exact NativeVectorCorrelation.exists_absorb
    (W.family.model.dropTop W.family.rankZero_top_eq_bot)
    (fun j => W.family.lowerComponent j h) (nativeMixedResidual f W.mixed h)
    (by linarith : 2 ≤ p + 4) (fun j => W.family.lowerComponent_complexity hp j h)
    (V.mono (by linarith))

theorem exists_absorbRankZero_budget :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {s N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      ∀ f : ZMod N → ℂ, NativeCorrelationStructure (s + 1) 0 N p f →
        Nonempty (NativeMixedCorrelation (s + 1) N ((p + C) ^ C) f) := by
  obtain ⟨a, _, ha⟩ := exists_productNiltestBudget_bound
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + Polynomial.C (4 + a)) ^ a)
  refine ⟨C, hC, ?_⟩
  intro s N _ p hp f W
  have hcost : (p + 4 + a) ^ a ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow, Nat.cast_add, add_assoc] using hbudget p hp
  have hq : productNiltestBudget (p + 4) ≤ (p + C) ^ C :=
    (ha (p + 4) (by linarith)).trans hcost
  exact ⟨(W.absorbRankZero hp).mono hq⟩

end Erdos3.NativeCorrelationStructure

end

section

namespace Erdos3

theorem exists_native_rank_descent (s : ℕ) (hs : 2 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {r N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
      (_W : NativeCorrelationStructure s (r + 1) N p f), (∀ x, ‖f x‖ ≤ 1) →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      Nonempty (NativeCorrelationStructure s r N ((p + C) ^ C) f) := by
  obtain ⟨a, _, hproduct⟩ := exists_native_product_correlation s hs
  obtain ⟨b, _, hvertical⟩ := exists_native_product_verticalization s
  let X : Polynomial ℕ := Polynomial.X
  let R : Polynomial ℕ := X + (X + Polynomial.C a) ^ a + 2
  let Q : Polynomial ℕ := (R + Polynomial.C b) ^ b
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (R + Q)
  refine ⟨C, hC, ?_⟩
  intro r N _ p f W hf hN
  have hp : 0 ≤ p := (Nat.cast_nonneg W.family.dim).trans W.family.complexity.1.1
  let p₀ := (p + a) ^ a
  let p₁ := p + p₀ + 2
  let p₂ := (p₁ + b) ^ b
  have hp₀ : 0 ≤ p₀ := by dsimp [p₀]; positivity
  have hp₁ : 0 ≤ p₁ := by dsimp [p₁]; positivity
  have hp₂ : 0 ≤ p₂ := by dsimp [p₂]; positivity
  have htotal : p₁ + p₂ ≤ (p + C) ^ C := by
    simpa [X, R, Q, p₀, p₁, p₂, Polynomial.eval₂_pow] using hbudget p hp
  have hpp₁ : p ≤ p₁ := by dsimp [p₁]; linarith
  have hp₀p₁ : p₀ ≤ p₁ := by dsimp [p₁]; linarith
  have hp₀C : p₀ ≤ (p + C) ^ C := by linarith
  have hp₂C : p₂ ≤ (p + C) ^ C := by linarith
  obtain ⟨J, _, hJ, hdense, hcorr⟩ :=
    hproduct W hf ((Real.exp_le_exp.mpr hp₀C).trans hN)
  have hdense' : Real.exp (-p₁) * N ≤ (J.card : ℝ) :=
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hp₀p₁))
      (Nat.cast_nonneg _)).trans hdense
  have hdim : (W.mixed.outputDim : ℝ) ≤ Real.exp p₁ :=
    W.mixed.output_bound.trans (Real.exp_le_exp.mpr hpp₁)
  have hI : (Fintype.card (Fin W.family.outputDim) : ℝ) ≤ Real.exp p₁ := by
    simpa only [Fintype.card_fin] using W.family.output_bound.trans (Real.exp_le_exp.mpr hpp₁)
  obtain ⟨V⟩ := hvertical J W.mixed.outputDim hp₁ hf hJ hdense' hdim hI
    (hcorr.mono hp₀p₁ hp₀p₁ hp₀p₁)
  exact ⟨V.mono hp₂C⟩

end Erdos3

end

section

namespace Erdos3

theorem exists_native_rank_zero_reduction (s : ℕ) (hs : 2 ≤ s) (r : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
      (_W : NativeCorrelationStructure s r N p f), (∀ x, ‖f x‖ ≤ 1) →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      Nonempty (NativeCorrelationStructure s 0 N ((p + C) ^ C) f) := by
  induction r with
  | zero =>
      refine ⟨2, le_rfl, ?_⟩
      intro N _ p f W _ _
      have hp : 0 ≤ p := (Nat.cast_nonneg W.family.dim).trans W.family.complexity.1.1
      exact ⟨W.mono (by norm_num; nlinarith [sq_nonneg p])⟩
  | succ r ih =>
      obtain ⟨a, _, hstep⟩ := exists_native_rank_descent s hs
      obtain ⟨b, _, hiterate⟩ := ih
      let X : Polynomial ℕ := Polynomial.X
      let Q : Polynomial ℕ := (X + Polynomial.C a) ^ a
      obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
        (Q + (Q + Polynomial.C b) ^ b)
      refine ⟨C, hC, ?_⟩
      intro N _ p f W hf hN
      have hp : 0 ≤ p := (Nat.cast_nonneg W.family.dim).trans W.family.complexity.1.1
      let q := (p + a) ^ a
      let q₂ := (q + b) ^ b
      have hq : 0 ≤ q := by dsimp [q]; positivity
      have hq₂ : 0 ≤ q₂ := by dsimp [q₂]; positivity
      have htotal : q + q₂ ≤ (p + C) ^ C := by
        simpa [X, Q, q, q₂, Polynomial.eval₂_pow] using hbudget p hp
      have hqC : q ≤ (p + C) ^ C := by linarith
      have hq₂C : q₂ ≤ (p + C) ^ C := by linarith
      obtain ⟨W₁⟩ := hstep W hf ((Real.exp_le_exp.mpr hqC).trans hN)
      obtain ⟨W₀⟩ := hiterate W₁ hf ((Real.exp_le_exp.mpr hq₂C).trans hN)
      exact ⟨W₀.mono hq₂C⟩

theorem exists_native_rank_elimination (s : ℕ) (hs : 2 ≤ s) (r : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
      (_W : NativeCorrelationStructure s r N p f), (∀ x, ‖f x‖ ≤ 1) →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      Nonempty (NativeMixedCorrelation s N ((p + C) ^ C) f) := by
  obtain ⟨a, _, hzero⟩ := exists_native_rank_zero_reduction s hs r
  obtain ⟨b, _, habsorb⟩ := NativeCorrelationStructure.exists_absorbRankZero_budget
  let X : Polynomial ℕ := Polynomial.X
  let Q : Polynomial ℕ := (X + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (Q + (Q + Polynomial.C b) ^ b)
  refine ⟨C, hC, ?_⟩
  intro N _ p f W hf hN
  have hp : 0 ≤ p := (Nat.cast_nonneg W.family.dim).trans W.family.complexity.1.1
  let q := (p + a) ^ a
  let q₂ := (q + b) ^ b
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq₂ : 0 ≤ q₂ := by dsimp [q₂]; positivity
  have htotal : q + q₂ ≤ (p + C) ^ C := by
    simpa [X, Q, q, q₂, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by linarith
  have hq₂C : q₂ ≤ (p + C) ^ C := by linarith
  obtain ⟨W₀⟩ := hzero W hf ((Real.exp_le_exp.mpr hqC).trans hN)
  cases s with
  | zero => omega
  | succ s =>
      obtain ⟨M⟩ := habsorb hq f W₀
      exact ⟨M.mono hq₂C⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.QuadraticCyclicIntegration
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal

namespace NativeMultidegreeNilcharacter

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff

theorem exists_quadratic_diagonal_niltest {p : ℝ}
    (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p) (i : Fin W.outputDim) :
    ∃ T : W.model.Niltest (fun _ : Unit => 1), T.normBound = 1 ∧ T.ComplexityLE (p + 4) ∧
      ∀ n : ℤ, T.eval (fun _ => n) = W.eval i (fun _ => n) := by
  obtain ⟨T, hT, hcomplexity, heval⟩ := W.exists_linear_niltest i
    (fun _ => { toFun := fun x : Unit → ℤ => x (), map_zero' := rfl, map_add' := fun _ _ => rfl })
  exact ⟨T, hT, hcomplexity, fun n => heval (fun _ => n)⟩

theorem cyclicDiagonalDerivative_same_coordinate {p : ℝ} {N : ℕ} [NeZero N]
    (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p) (i : Fin W.outputDim)
    (h n : ZMod N) :
    W.cyclicDiagonalDerivative (i, i) ![h, n] =
      multiplicativeDerivative (fun x : ZMod N => W.eval i (fun _ => (x.val : ℤ))) h n := by
  simp [cyclicDiagonalDerivative, multiplicativeDerivative, add_comm]

end NativeMultidegreeNilcharacter

theorem exists_quadratic_cyclic_integration :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p e : ℝ}, 0 ≤ p → 0 ≤ e →
      Real.exp ((p + e + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm 3 f →
      ∃ q : ℝ, 0 ≤ q ∧ q ≤ (p + C) ^ C ∧
        ∃ H : Finset (ZMod N), H.Nonempty ∧ Real.exp (-q) * N ≤ (H.card : ℝ) ∧
          ∃ M : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) q,
            ∃ i : Fin M.outputDim,
              (∀ h ∈ H, Real.exp (-q) ≤
                ‖𝔼 n : ZMod N, multiplicativeDerivative f h n *
                  star (M.evalCyclic N i (correlationInput h n))‖) ∧
              ∃ K : (Fin M.outputDim × Fin M.outputDim) →
                  (Fin M.outputDim × Fin M.outputDim × Fin M.outputDim) → (Fin 2 → ℤ) → ℂ,
                (∀ a b, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1
                  ((p + e + C) ^ C) (K a b))) ∧
                (∀ a b, (𝔼 x : Fin 2 → ZMod N,
                  ‖M.cyclicDiagonalDerivative a x *
                      star (M.quadraticSquareTriple b (fun z => ((x z).val : ℤ))) -
                    K a b (fun z => ((x z).val : ℤ))‖) ≤ Real.exp (-e)) := by
  obtain ⟨A, _, hintegrate⟩ := exists_quadratic_approximate_integration
  obtain ⟨B, _, hcorrect⟩ := NativeMultidegreeNilcharacter.exists_cyclicDiagonalCorrection_expansion
  let X : Polynomial ℕ := Polynomial.X
  let U := (X + Polynomial.C A) ^ A
  let F := (X + U + 20 + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (U + F + X + 20 + (U + F + X + 20 + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro N _ p e hp he hN f hf hGowers
  let u := (p + A) ^ A
  let v := p + e
  let umax := (v + A) ^ A
  let t := (p + (e + u + 20) + A) ^ A
  let tmax := (v + umax + 20 + A) ^ A
  let δ : ℝ≥0 := ⟨Real.exp (-(e + 20)), (Real.exp_pos _).le⟩
  have hδval : (δ : ℝ) = Real.exp (-(e + 20)) := rfl
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have humax : 0 ≤ umax := by dsimp [umax]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have htmax : 0 ≤ tmax := by dsimp [tmax]; positivity
  have hδ : 0 < δ := Real.exp_pos _
  have hinv : (δ : ℝ)⁻¹ ≤ Real.exp (e + 20) := by
    rw [hδval, ← Real.exp_neg, neg_neg]
  have hsum : umax + tmax + v + 20 + (umax + tmax + v + 20 + B) ^ B ≤ (p + e + C) ^ C := by
    simpa [X, U, F, umax, tmax, v, Polynomial.eval₂_pow] using hbudget v hv
  have hlast : 0 ≤ (umax + tmax + v + 20 + B) ^ B := by positivity
  have htC : tmax ≤ (p + e + C) ^ C := by linarith
  have hscale : e + 20 ≤ (p + e + C) ^ C := by dsimp [v] at hsum; linarith
  have hCC : (umax + tmax + v + 20 + B) ^ B ≤ (p + e + C) ^ C := by linarith
  have hqu : u ≤ (p + C) ^ C := by
    have hh : u + (p + u + 20 + A) ^ A + p + 20 +
        (u + (p + u + 20 + A) ^ A + p + 20 + B) ^ B ≤ (p + C) ^ C := by
      simpa [X, U, F, u, Polynomial.eval₂_pow] using hbudget p hp
    have h₁ : 0 ≤ (p + u + 20 + A) ^ A := by positivity
    have h₂ : 0 ≤ (u + (p + u + 20 + A) ^ A + p + 20 + B) ^ B := by positivity
    linarith
  have hu_le : u ≤ umax := by
    apply pow_le_pow_left₀ (by positivity)
    dsimp [v]
    linarith
  have ht_le : t ≤ tmax := by
    apply pow_le_pow_left₀ (by positivity)
    dsimp [v]
    linarith
  obtain ⟨q, hq, hqb, H, hH, hdense, M, i, hderiv, G, hG, _hcap, herr⟩ :=
    hintegrate hp (by linarith : 0 ≤ e + u + 20)
      ((Real.exp_le_exp.mpr (ht_le.trans htC)).trans hN) f hf hGowers
  have hcost : (q + t + (e + 20) + B) ^ B ≤ (p + e + C) ^ C := by
    apply le_trans _ hCC
    apply pow_le_pow_left₀ (by positivity)
    have hqmax := hqb.trans hu_le
    dsimp [v]
    linarith
  have hrecip : 1 / (N : ℝ) ≤ δ := by
    rw [hδval]
    have hh := one_div_le_one_div_of_le (Real.exp_pos (e + 20))
      ((Real.exp_le_exp.mpr hscale).trans hN)
    simpa only [one_div, ← Real.exp_neg] using hh
  have hmodel : (M.outputDim : ℝ) + 1 ≤ 2 * Real.exp u := by
    have hd := M.output_bound.trans (Real.exp_le_exp.mpr hqb)
    have h1 := Real.one_le_exp hu
    linarith
  have hfirst : ((M.outputDim : ℝ) + 1) * Real.exp (-(e + u + 20)) ≤ 2 * (δ : ℝ) := by
    calc
      _ ≤ 2 * Real.exp u * Real.exp (-(e + u + 20)) :=
        mul_le_mul_of_nonneg_right hmodel (Real.exp_nonneg _)
      _ = 2 * (δ : ℝ) := by
        rw [mul_assoc, ← Real.exp_add]
        rw [hδval]
        congr 2
        ring
  have hfinal : (16 : ℝ) * δ ≤ Real.exp (-e) := by
    have h16 : (16 : ℝ) ≤ Real.exp 20 := by linarith [Real.add_one_le_exp (20 : ℝ)]
    calc
      _ ≤ Real.exp 20 * δ := mul_le_mul_of_nonneg_right h16 δ.coe_nonneg
      _ = _ := by rw [hδval, ← Real.exp_add]; congr 1; ring
  have htwo : 2 / (N : ℝ) ≤ 2 * (δ : ℝ) := by
    simpa only [one_div, div_eq_mul_inv, one_mul] using
      mul_le_mul_of_nonneg_left hrecip (by norm_num : (0 : ℝ) ≤ 2)
  refine ⟨q, hq, hqb.trans hqu, H, hH, hdense, M, i, hderiv,
    M.cyclicDiagonalCorrection N δ G, ?_, ?_⟩
  · intro a b
    exact ⟨(Classical.choice (hcorrect M N δ hδ ht (by linarith) hinv G hG a b)).mono hcost⟩
  · intro a b
    have hh := M.cyclicDiagonalCorrection_mean_error δ hδ G herr a b
    apply hh.trans
    calc
      _ ≤ 2 * (δ : ℝ) + 12 * (δ : ℝ) + 2 * (δ : ℝ) :=
        add_le_add (add_le_add hfirst le_rfl) htwo
      _ = 16 * (δ : ℝ) := by ring
      _ ≤ _ := hfinal

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeRetainedInverseIntervals
noncomputable section
namespace OAI

section

namespace Erdos3.NativeDegreeRankDerivativeData

open scoped BigOperators

attribute [local instance] NativeCommonDerivativeModels.lie NativeCommonDerivativeModels.algebra
  NativeCommonDerivativeModels.topology NativeCommonDerivativeModels.topologicalAdd
  NativeCommonDerivativeModels.continuousSMul NativeCommonDerivativeModels.hausdorff

variable {s r N : ℕ} [NeZero N] {p q : ℝ} {f : ZMod N → ℂ}
  {B : NativeCommonDerivativeModels s N p f} (W : NativeDegreeRankDerivativeData B r q)

noncomputable def toCorrelationStructure (hcor : p + 1 ≤ q) (hq : 2 ≤ q) :
    NativeCorrelationStructure s r N q f := by
  have hpq : p ≤ q := by linarith
  have hq0 : 0 ≤ q := by linarith
  refine {
    shifts := B.shifts
    nonempty := B.nonempty
    density := (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hpq))
      (Nat.cast_nonneg _)).trans B.density
    mixed := NativeMultidegreeNilcharacter.constOne (mixedCorrelationDegree s) hq0
    family := W.toFamily hpq
    correlation := ?_
  }
  intro h hh
  apply NativeVectorCorrelation.exists_of_mean (s - 1) N _ hq
  refine ⟨((0 : Fin 1), (0 : Fin (W.unit.tailDim + 1))), ?_⟩
  have hc := (Real.exp_le_exp.mpr (neg_le_neg hcor)).trans (W.toFamily_correlation hpq h hh)
  simpa only [nativeCorrelationResidual, NativeMultidegreeNilcharacter.constOne_evalCyclic,
    star_one, mul_one] using hc

end Erdos3.NativeDegreeRankDerivativeData

end

section

namespace Erdos3

theorem exists_initial_native_correlation_structure {s C : ℕ} (hI : CyclicNativeInverse s C) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm (s + 2) f →
      Nonempty (NativeCorrelationStructure s s N ((p + D) ^ D) f) := by
  obtain ⟨a, _, hmodels⟩ := exists_degree_rank_native_inverse_models hI
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨D, hD, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + Polynomial.C a) ^ a + Polynomial.C 2)
  refine ⟨D, hD, ?_⟩
  intro N _ p hp f hf hG
  have hq : 0 ≤ (p + a) ^ a := by positivity
  have hcost : (p + a) ^ a + 2 ≤ (p + D) ^ D := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  have hqD : (p + a) ^ a ≤ (p + D) ^ D := by linarith
  obtain ⟨B, ⟨W⟩⟩ := hmodels hp f hf hG
  exact ⟨(W.mono le_rfl hqD).toCorrelationStructure (by linarith) (by linarith)⟩

theorem exists_initial_native_correlation_structure_one :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm 3 f →
      Nonempty (NativeCorrelationStructure 1 1 N ((p + D) ^ D) f) :=
  exists_initial_native_correlation_structure cyclicNativeInverse_one

end Erdos3

end

section

namespace Erdos3

theorem exists_adapted_initial_correlation_structure {s C : ℕ} (hI : CyclicNativeInverse s C) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm (s + 2) f →
      ∃ W : NativeCorrelationStructure s s N ((p + D) ^ D) f, W.family.AdaptedCoordinates := by
  obtain ⟨a, _, hinit⟩ := exists_initial_native_correlation_structure hI
  obtain ⟨b, _, hadapt⟩ := exists_adapted_correlation_structure
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨D, hD, hbudget⟩ := exists_natPolynomial_eval_budget
    (((X + Polynomial.C a) ^ a + Polynomial.C b) ^ b)
  refine ⟨D, hD, ?_⟩
  intro N _ p hp f hf hG
  obtain ⟨W⟩ := hinit hp f hf hG
  obtain ⟨V, hV, _⟩ := hadapt W
  have hcost : ((p + a) ^ a + b) ^ b ≤ (p + D) ^ D := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  exact ⟨V.mono hcost, hV⟩

theorem exists_adapted_initial_correlation_structure_one :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm 3 f →
      ∃ W : NativeCorrelationStructure 1 1 N ((p + D) ^ D) f, W.family.AdaptedCoordinates :=
  exists_adapted_initial_correlation_structure cyclicNativeInverse_one

end Erdos3

end

section

namespace Erdos3

theorem exists_retained_inverse_intervals {s A : ℕ} (hs : 2 ≤ s)
    (hI : CyclicNativeInverse s A) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm (s + 2) f →
      ∃ q : ℝ, 0 ≤ q ∧ q ≤ (p + C) ^ C ∧
      ∃ W : NativeCorrelationStructure s 0 N q f,
      ∃ r : ℝ, 0 ≤ r ∧ r ≤ (p + C) ^ C ∧
      ∃ B : NativeRetainedMultilinearIntervalFamily W r,
      ∃ M : NativeMixedCorrelation s N ((p + C) ^ C) f,
        M.shifts = W.shifts ∧ M.mixed.dim = W.mixed.dim ∧
        NativeIntegerVectorEquivalence s ((p + C) ^ C) M.mixed.eval
          (fun k x => B.mixed.eval k (fun j => x j.1)) := by
  cases s with
  | zero => omega
  | succ s =>
    obtain ⟨a, _, hinitial⟩ := exists_initial_native_correlation_structure hI
    obtain ⟨b, _, hzero⟩ := exists_native_rank_zero_reduction (s + 1) hs (s + 1)
    obtain ⟨c, _, hfamily⟩ := exists_native_retained_multilinear_interval_family (s + 1)
    let X : Polynomial ℕ := Polynomial.X
    let P := (X + Polynomial.C a) ^ a
    let Q := (P + Polynomial.C b) ^ b
    let R := (Q + Polynomial.C c) ^ c
    let T := Q + 4
    let U := (T + 2) ^ 2 + T + (T + (T ^ 2 + T + 3) ^ 2) + T ^ 2 + 4
    obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (P + Q + R + U)
    refine ⟨C, hC, ?_⟩
    intro N _ p hp hN f hf hG
    let p₀ := (p + a) ^ a
    let q := (p₀ + b) ^ b
    let r := (q + c) ^ c
    have hp₀ : 0 ≤ p₀ := by dsimp [p₀]; positivity
    have hq : 0 ≤ q := by dsimp [q]; positivity
    have hr : 0 ≤ r := by dsimp [r]; positivity
    have hu : 0 ≤ productNiltestBudget (q + 4) := by
      unfold productNiltestBudget productObservableLipBudget
      positivity
    have hsum : p₀ + q + r + productNiltestBudget (q + 4) ≤ (p + C) ^ C := by
      simpa [X, P, Q, R, T, U, p₀, q, r, productNiltestBudget,
        productObservableLipBudget, Polynomial.eval₂_pow] using hbudget p hp
    have hqC : q ≤ (p + C) ^ C := by linarith
    have hrC : r ≤ (p + C) ^ C := by linarith
    have huC : productNiltestBudget (q + 4) ≤ (p + C) ^ C := by linarith
    obtain ⟨W₁⟩ := hinitial hp f hf hG
    obtain ⟨W⟩ := hzero W₁ hf ((Real.exp_le_exp.mpr hqC).trans hN)
    obtain ⟨B⟩ := hfamily W hf
    let M := (W.absorbRankZero hq).mono huC
    exact ⟨q, hq, hqC, W, r, hr, hrC, B, M, rfl, rfl, B.equivalence.mono hrC⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.QuadraticPrimitiveNiltest
noncomputable section
namespace OAI

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff

theorem exists_quadratic_primitive_niltest_budget :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      ∀ W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p,
      ∀ i : Fin W.outputDim, ∀ χ : AddChar (ZMod N) ℂ,
      (fun n : ZMod N => star (W.eval i (fun _ => (n.val : ℤ))) * χ n) ∈
        nativeCyclicFunctions 2 N ((p + C) ^ C) := by
  obtain ⟨A, _, hproduct⟩ := exists_productNiltestBudget_bound
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((Polynomial.X + 216 + Polynomial.C A) ^ A)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp W i χ
  obtain ⟨T, hTnorm, hT, hTeval⟩ := W.exists_quadratic_diagonal_niltest i
  obtain ⟨U, hUnorm, hU, hUeval⟩ := exists_cyclic_character_niltest χ
  let hdegree : 1 ≤ 2 := by omega
  let r := p + 216
  have hr : 0 ≤ r := by dsimp [r]; linarith
  let K : Bool → Type := BoolLieFamily W.L (RationalTorus.Algebra 1)
  let dims : Bool → ℕ := fun b => Bool.rec 1 W.dim b
  let models : ∀ b, RationalFilteredNilmanifold (K b) 2 (dims b) := fun b => by
    cases b
    · exact (RationalTorus.nilmanifold 1).raiseStep hdegree
    · exact W.model
  let tests : ∀ b, (models b).Niltest (fun _ : Unit => 1) := fun b => by
    cases b
    · exact U.raiseStep hdegree
    · exact T.conjugate
  have htests : ∀ b, (tests b).ComplexityLE r := by
    intro b
    cases b
    · apply (U.raiseStep_complexity hdegree (by norm_num) hU).mono
      dsimp [raisedNiltestBudget, r]
      linarith
    · exact hT.mono (by dsimp [r]; linarith)
  have hcap : ∀ b, (tests b).normBound ≤ 1 := by
    intro b
    cases b
    · exact hUnorm
    · exact hTnorm.le
  have hcard : (Fintype.card Bool : ℝ) ≤ r := by
    simp only [Fintype.card_bool, Nat.cast_ofNat]
    dsimp [r]
    linarith
  let : FiniteDimensional ℚ (∀ b, K b) :=
    (RationalFilteredNilmanifold.productFinBasis models).finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ b, K b))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ b, K b)) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (∀ b, K b)) :=
    realification_moduleTopology_t2 (RationalFilteredNilmanifold.productFinBasis models)
  let S := RationalFilteredNilmanifold.unitBoundedPiNiltest models tests hr hcard htests hcap
  have hcost : productNiltestBudget r ≤ (p + C) ^ C := by
    apply (hproduct r hr).trans
    simpa [r, Polynomial.eval₂_pow] using hbudget p hp
  refine ⟨{
    L := ∀ b, K b
    dim := _
    model := RationalFilteredNilmanifold.pi models
    test := S
    norm := le_rfl
    complexity := (RationalFilteredNilmanifold.unitBoundedPiNiltest_complexity
      models tests hr hcard htests hcap).mono hcost
    eval := ?_ }⟩
  intro n
  change _ = S.eval (fun _ => (n.val : ℤ))
  rw [RationalFilteredNilmanifold.unitBoundedPiNiltest_eval, Fintype.prod_bool]
  change _ = star (T.eval (fun _ => (n.val : ℤ))) *
    (U.raiseStep hdegree).eval (fun _ => (n.val : ℤ))
  rw [hTeval, RationalFilteredNilmanifold.Niltest.raiseStep_eval]
  change _ = star (W.eval i (fun _ => (n.val : ℤ))) * U.evalCyclic N (fun _ => n)
  rw [hUeval]

end Erdos3.NativeMultidegreeNilcharacter

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.HigherResidualRowDifferences
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct BigOperators

attribute [local instance] NativeMeanRowCorrelation.lie NativeMeanRowCorrelation.algebra
  NativeMeanRowCorrelation.topology NativeMeanRowCorrelation.topologicalAdd
  NativeMeanRowCorrelation.continuousSMul NativeMeanRowCorrelation.hausdorff

theorem exists_unit_row_model_with_differences (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      ∀ (f : ZMod N → ℂ) (R : (Unit → ℤ) → ℂ), (∀ n, ‖f n‖ ≤ 1) →
      Nonempty (NativeIntegerExpansion (fun _ : Unit => 1) (s + 1) p R) →
      Real.exp (-p) ≤ ‖𝔼 n : ZMod N, f n * star (R (fun _ => (n.val : ℤ)))‖ →
      ∃ g : (Unit → ℤ) → ℂ,
        (∀ x, ‖g x‖ ≤ 1) ∧
        Nonempty (NativeIntegerExpansion (fun _ : Unit => 1) (s + 1) ((p + C) ^ C) g) ∧
        Real.exp (-((p + C) ^ C)) ≤ ‖𝔼 n : ZMod N, f n * star (g (fun _ => (n.val : ℤ)))‖ ∧
        ∀ {e : ℝ}, 0 ≤ e → Real.exp (e + 16) ≤ (N : ℝ) →
          ∀ k : ZMod N, ∃ K : (Unit → ℤ) → ℂ,
            Nonempty (NativeIntegerExpansion (fun _ : Unit => 1) s ((p + e + C) ^ C) K) ∧
            (𝔼 n : ZMod N,
              ‖g (fun _ => (n.val : ℤ)) * star (g (fun _ => ((n + k).val : ℤ))) -
                K (fun _ => (n.val : ℤ))‖) ≤ Real.exp (-e) := by
  obtain ⟨A, _, hunit⟩ := RationalFilteredNilmanifold.exists_unit_vertical_mean_row_model (s + 1)
  obtain ⟨B, _, hdifference⟩ :=
    RationalFilteredNilmanifold.UnitVerticalObservable.exists_univariate_cyclic_difference_models s hs
  let X : Polynomial ℕ := Polynomial.X
  let U := (2 * X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (U + 4 + (U + X + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp f R hf hR hcorr
  let sample (_ : Unit) (n : ZMod N) : Unit → ℤ := fun _ => (n.val : ℤ)
  have hc : Real.exp (-p) ≤ 𝔼 _h : Unit, ‖𝔼 n : ZMod N, f n * star (R (sample () n))‖ := by
    simpa only [Fintype.expect_const] using hcorr
  obtain ⟨P⟩ := NativeMeanRowCorrelation.exists_of_expansion (Classical.choice hR) hp hc
  have hpp : p + p = 2 * p := by ring
  rw [hpp] at P
  obtain ⟨n, hn, hncard, V, hD, hV⟩ := hunit P.model P.test
    (by positivity : 0 ≤ 2 * p) P.complexity sample (fun _ n => f n) (fun _ n => hf n) P.correlation
  let u := (2 * p + A) ^ A
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hsum : u + 4 + (u + p + B) ^ B ≤ (p + C) ^ C := by
    simpa [X, U, u, Polynomial.eval₂_pow] using hbudget p hp
  have huC : u + 4 ≤ (p + C) ^ C := (le_add_of_nonneg_right (by positivity)).trans hsum
  have huC' : u ≤ (p + C) ^ C := by linarith
  let g : (Unit → ℤ) → ℂ := (V.test P.test.orbit 0).eval
  have hcard : (Fintype.card (Fin (n + 1)) : ℝ) ≤ Real.exp u := by
    simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hncard
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro x
    exact (V.test P.test.orbit 0).norm_eval_le x
  · exact ⟨(NativeIntegerExpansion.ofTest (V.test P.test.orbit 0)
      (V.test_complexity P.test.orbit hu hD 0) (fun _ => rfl)).mono huC⟩
  · apply (Real.exp_le_exp.mpr (neg_le_neg huC')).trans
    simpa only [sample, Fintype.expect_const] using hV
  · intro e he hN k
    obtain ⟨K, ⟨E⟩, herr⟩ := hdifference P.model V P.test.orbit hu hD hcard he hN 0 0 k
    have hcost : (u + e + B) ^ B ≤ (p + e + C) ^ C := by
      have hu' : u ≤ (2 * (p + e) + A) ^ A :=
        pow_le_pow_left₀ (by positivity) (by linarith) A
      have hb : (2 * (p + e) + A) ^ A + 4 +
          ((2 * (p + e) + A) ^ A + (p + e) + B) ^ B ≤ (p + e + C) ^ C := by
        simpa [X, U, Polynomial.eval₂_pow] using hbudget (p + e) (add_nonneg hp he)
      apply le_trans _ ((le_add_of_nonneg_left (by positivity)).trans hb)
      exact pow_le_pow_left₀ (by positivity) (by linarith) B
    exact ⟨K, ⟨E.mono hcost⟩, herr⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators TensorProduct

attribute [local instance] NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff
  NativeCyclicModel.lie NativeCyclicModel.algebra NativeCyclicModel.topology
  NativeCyclicModel.topologicalAdd NativeCyclicModel.continuousSMul NativeCyclicModel.hausdorff

theorem dense_set_mean_lower_bound {I : Type*} [Fintype I] [Nonempty I]
    (H : Finset I) (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) {α δ : ℝ} (hδ : 0 ≤ δ)
    (hdensity : α * Fintype.card I ≤ (H.card : ℝ))
    (hlarge : ∀ i ∈ H, δ ≤ f i) : α * δ ≤ 𝔼 i, f i := by
  classical
  have hcard : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hindicator : (𝔼 i : I, if i ∈ H then δ else 0) =
      (H.card : ℝ) * δ / Fintype.card I := by
    rw [Fintype.expect_eq_sum_div_card]
    simp
  calc
    _ ≤ (H.card : ℝ) * δ / Fintype.card I := by
      apply (le_div_iff₀ hcard).mpr
      nlinarith [mul_le_mul_of_nonneg_right hdensity hδ]
    _ = _ := hindicator.symm
    _ ≤ _ := by
      apply Finset.expect_le_expect
      intro i _
      split_ifs with hi
      · exact hlarge i hi
      · exact hf i

theorem exists_quadratic_primitive_correlation_large_modulus :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm 3 f →
      ∃ g ∈ nativeCyclicFunctions 2 N ((p + C) ^ C),
        Real.exp (-((p + C) ^ C)) ≤ ‖𝔼 n, f n * star (g n)‖ := by
  obtain ⟨A, _, hintegrate⟩ := exists_quadratic_original_integration
  obtain ⟨B, _, hfourier⟩ := exists_fourier_of_stepOne_cross_correlation
  obtain ⟨D, _, hprimitive⟩ :=
    NativeMultidegreeNilcharacter.exists_quadratic_primitive_niltest_budget
  let X : Polynomial ℕ := Polynomial.X
  let U := (X + Polynomial.C A) ^ A
  let R := 3 * (U + 1)
  let E := 2 * U + 3 * R + 4
  let T := (X + E + Polynomial.C A) ^ A
  let V := 2 * U + 2 + 3 * R + T
  let F := (V + Polynomial.C B) ^ B
  let G := (R + Polynomial.C D) ^ D
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (U + R + E + T + V + F + G)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp hN f hf hGowers
  let u := (p + A) ^ A
  let r := 3 * (u + 1)
  let e := 2 * u + 3 * r + 4
  let t := (p + e + A) ^ A
  let v := 2 * u + 2 + 3 * r + t
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have he : 0 ≤ e := by dsimp [e]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hsum : u + r + e + t + v + (v + B) ^ B + (r + D) ^ D ≤ (p + C) ^ C := by
    simpa [X, U, R, E, T, V, F, G, u, r, e, t, v, Polynomial.eval₂_pow] using hbudget p hp
  have hF : 0 ≤ (v + B) ^ B := by positivity
  have hG : 0 ≤ (r + D) ^ D := by positivity
  have htC : t ≤ (p + C) ^ C := by linarith
  have hFC : (v + B) ^ B ≤ (p + C) ^ C := by linarith
  have hGC : (r + D) ^ D ≤ (p + C) ^ C := by linarith
  obtain ⟨q, hq, hqu, H, _hH, hdense, M, i, hderiv, K, hK, herr⟩ :=
    hintegrate hp he ((Real.exp_le_exp.mpr htC).trans hN) f hf hGowers
  let W := M.quadraticRoot
  have hroot : tensorPowerBudget 2 q ≤ r := by
    norm_num only [tensorPowerBudget, Nat.cast_ofNat, show (2 : ℝ) + 1 = 3 by norm_num]
    dsimp only [r]
    linarith
  have hroot0 : 0 ≤ tensorPowerBudget 2 q := by
    unfold tensorPowerBudget
    positivity
  have hdim : (W.outputDim : ℝ) ≤ Real.exp r :=
    W.output_bound.trans (Real.exp_le_exp.mpr hroot)
  have hdim3 : (W.outputDim : ℝ) ^ 3 ≤ Real.exp (3 * r) := by
    calc
      _ ≤ Real.exp r ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hdim 3
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  let J := (Fin W.outputDim × Fin W.outputDim) × Fin W.outputDim
  let z (ac : J) := 𝔼 h : ZMod N, ‖𝔼 n : ZMod N,
    multiplicativeDerivative f h n * W.cyclicDiagonalDerivative ac.1 ![h, n] *
      star (K ac.1 i ac.2 ![(h.val : ℤ), (n.val : ℤ)])‖
  have hcard : (Fintype.card J : ℝ) ≤ Real.exp (3 * r) := by
    have hcount : (Fintype.card J : ℝ) = (W.outputDim : ℝ) ^ 3 := by
      simp only [J, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      ring
    rw [hcount]
    exact hdim3
  have hmass : Real.exp (-(2 * u)) ≤ 𝔼 h : ZMod N,
      ‖𝔼 n : ZMod N, multiplicativeDerivative f h n *
        star (M.evalCyclic N i (correlationInput h n))‖ := by
    have hh := dense_set_mean_lower_bound H
      (fun h : ZMod N => ‖𝔼 n : ZMod N, multiplicativeDerivative f h n *
        star (M.evalCyclic N i (correlationInput h n))‖)
      (fun _ => norm_nonneg _) (Real.exp_nonneg (-q))
      (by simpa only [ZMod.card] using hdense) hderiv
    have heq : Real.exp (-q) * Real.exp (-q) = Real.exp (-(2 * q)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [heq] at hh
    exact (Real.exp_le_exp.mpr (by dsimp [u]; linarith)).trans hh
  have htransfer := M.original_diagonal_row_correlation_bound i f hf
    (fun a c => K a i c) (fun a c => herr a i c)
  change _ ≤ (∑ ac : J, z ac) + (W.outputDim : ℝ) ^ 3 * Real.exp (-e) at htransfer
  let δ := Real.exp (-(2 * u + 2))
  have hδ : 0 < δ := Real.exp_pos _
  have herror : (W.outputDim : ℝ) ^ 3 * Real.exp (-e) ≤ δ := by
    calc
      _ ≤ Real.exp (3 * r) * Real.exp (-e) :=
        mul_le_mul_of_nonneg_right hdim3 (Real.exp_nonneg _)
      _ = Real.exp (-(2 * u + 4)) := by rw [← Real.exp_add]; congr 1; dsimp [e]; ring
      _ ≤ δ := Real.exp_le_exp.mpr (by linarith)
  have htwo : 2 * δ ≤ Real.exp (-(2 * u)) := by
    calc
      _ ≤ Real.exp 2 * δ := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (2 : ℝ)]) hδ.le
      _ = _ := by dsimp [δ]; rw [← Real.exp_add]; congr 1; ring
  have hmass' : δ ≤ ∑ ac : J, z ac := by linarith
  obtain ⟨ac, hac⟩ := exists_large_nonnegative_weighted_term (fun _ : J => (1 : ℝ)) z
    (fun _ => by norm_num) (fun _ => Finset.expect_nonneg (fun _ _ => norm_nonneg _))
    hδ (Real.exp_pos _) (by simpa using hcard) (by simpa only [one_mul] using hmass')
  have hac' : Real.exp (-(2 * u + 2 + 3 * r)) ≤ z ac := by
    have heq : δ / Real.exp (3 * r) = Real.exp (-(2 * u + 2 + 3 * r)) := by
      dsimp [δ]
      rw [← Real.exp_sub]
      congr 1
      ring
    rwa [heq] at hac
  let expansion := Classical.choice (hK ac.1 i ac.2)
  obtain ⟨j, hj⟩ := expansion.select_mean_row_correlation
    (fun h n : ZMod N => ![(h.val : ℤ), (n.val : ℤ)])
    (fun h n : ZMod N => multiplicativeDerivative f h n *
      W.cyclicDiagonalDerivative ac.1 ![h, n]) (Real.exp_pos _) hac'
  let f₀ (n : ZMod N) := f n * W.eval ac.1.1 (fun _ => (n.val : ℤ))
  let f₁ (n : ZMod N) := f n * W.eval ac.1.2 (fun _ => (n.val : ℤ))
  have hf₀ (n : ZMod N) : ‖f₀ n‖ ≤ 1 := by
    dsimp only [f₀]
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf n)).trans (W.norm_eval _ _)
  have hf₁ (n : ZMod N) : ‖f₁ n‖ ≤ 1 := by
    dsimp only [f₁]
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf n)).trans (W.norm_eval _ _)
  have hid (h n : ZMod N) :
      multiplicativeDerivative f h n * W.cyclicDiagonalDerivative ac.1 ![h, n] =
        f₀ n * star (f₁ (n + h)) := by
    simp only [multiplicativeDerivative, NativeMultidegreeNilcharacter.cyclicDiagonalDerivative,
      Matrix.cons_val_zero, Matrix.cons_val_one, f₀, f₁, star_mul]
    rw [add_comm h n]
    ring
  have htest : Real.exp (-v) ≤ 𝔼 h : ZMod N,
      ‖𝔼 n : ZMod N, f₀ n * star (f₁ (n + h)) *
        star ((expansion.test j).eval ![(h.val : ℤ), (n.val : ℤ)])‖ := by
    have heq : Real.exp (-(2 * u + 2 + 3 * r)) / Real.exp t = Real.exp (-v) := by
      rw [← Real.exp_sub]
      congr 1
      dsimp [v]
      ring
    change Real.exp (-(2 * u + 2 + 3 * r)) / Real.exp t ≤ _ at hj
    simpa only [heq, hid] using hj
  obtain ⟨χ, hχ⟩ := hfourier (expansion.model j) hv (expansion.test j)
    ((expansion.complexity j).mono (by dsimp [v]; linarith)) f₀ f₁ hf₀ hf₁ htest
  let g (n : ZMod N) := star (W.eval ac.1.2 (fun _ => (n.val : ℤ))) * χ n
  have hg : g ∈ nativeCyclicFunctions 2 N ((p + C) ^ C) := by
    obtain ⟨model⟩ := hprimitive hroot0 W ac.1.2 χ
    have hcost : (tensorPowerBudget 2 q + D) ^ D ≤ (p + C) ^ C :=
      (pow_le_pow_left₀ (by positivity) (add_le_add hroot le_rfl) D).trans hGC
    exact ⟨{ model with complexity := model.complexity.mono hcost }⟩
  refine ⟨g, hg, (Real.exp_le_exp.mpr (neg_le_neg hFC)).trans ?_⟩
  have heq : finiteFourierCoeff f₁ χ = 𝔼 n, f n * star (g n) := by
    unfold finiteFourierCoeff
    apply Finset.expect_congr rfl
    intro n _
    simp only [f₁, g, star_mul, star_star]
    ring
  rwa [heq] at hχ

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators TensorProduct

attribute [local instance] NativeCyclicModel.lie NativeCyclicModel.algebra
  NativeCyclicModel.topology NativeCyclicModel.topologicalAdd
  NativeCyclicModel.continuousSMul NativeCyclicModel.hausdorff

theorem exists_cyclicNativeInverse_two : ∃ C : ℕ, 2 ≤ C ∧ CyclicNativeInverse 2 C := by
  obtain ⟨A, _, hlarge⟩ := exists_quadratic_primitive_correlation_large_modulus
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + Polynomial.C A) ^ A + 8 * X + 211)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp f hf hGowers
  have hp0 : 0 ≤ p := by linarith
  let u := (p + A) ^ A
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hsum : u + 8 * p + 211 ≤ (p + C) ^ C := by
    simpa [X, u, Polynomial.eval₂_pow] using hbudget p hp0
  have huC : u ≤ (p + C) ^ C := by linarith
  by_cases hN : Real.exp u ≤ (N : ℝ)
  · obtain ⟨g, ⟨model⟩, hcorr⟩ := hlarge hp0 hN f hf hGowers
    exact ⟨g, ⟨{ model with complexity := model.complexity.mono huC }⟩,
      (Real.exp_le_exp.mpr (neg_le_neg huC)).trans hcorr⟩
  · obtain ⟨g, ⟨model⟩, hcorr⟩ :=
      exists_quadratic_small_modulus_correlation (not_le.mp hN).le f hf hGowers
    have h211 : (211 : ℝ) ≤ (p + C) ^ C := by linarith
    have hc : 8 * p + u ≤ (p + C) ^ C := by linarith
    exact ⟨g, ⟨{ model with complexity := model.complexity.mono h211 }⟩,
      (Real.exp_le_exp.mpr (neg_le_neg hc)).trans hcorr⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_unit_row_family_with_differences (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {H : Type*} [Fintype H] [Nonempty H] {N : ℕ} [NeZero N]
      {p : ℝ}, 0 ≤ p → ∀ (F : H → ZMod N → ℂ) (R : H → (Unit → ℤ) → ℂ),
      (∀ h n, ‖F h n‖ ≤ 1) →
      (∀ h (n : ZMod N), ‖R h (fun _ => (n.val : ℤ))‖ ≤ 1) →
      (∀ h, Nonempty (NativeIntegerExpansion (fun _ : Unit => 1) (s + 1) p (R h))) →
      Real.exp (-p) ≤ (𝔼 h, ‖𝔼 n : ZMod N, F h n * star (R h (fun _ => (n.val : ℤ)))‖) →
      ∃ g : H → (Unit → ℤ) → ℂ,
        (∀ h x, ‖g h x‖ ≤ 1) ∧
        (∀ h, Nonempty (NativeIntegerExpansion (fun _ : Unit => 1) (s + 1) ((p + C) ^ C) (g h))) ∧
        Real.exp (-((p + C) ^ C)) ≤
          (𝔼 h, ‖𝔼 n : ZMod N, F h n * star (g h (fun _ => (n.val : ℤ)))‖) ∧
        ∀ {e : ℝ}, 0 ≤ e → Real.exp (e + 16) ≤ (N : ℝ) →
          ∀ (h : H) (k : ZMod N), ∃ K : (Unit → ℤ) → ℂ,
            Nonempty (NativeIntegerExpansion (fun _ : Unit => 1) s ((p + e + C) ^ C) K) ∧
            (𝔼 n : ZMod N,
              ‖g h (fun _ => (n.val : ℤ)) * star (g h (fun _ => ((n + k).val : ℤ))) -
                K (fun _ => (n.val : ℤ))‖) ≤ Real.exp (-e) := by
  obtain ⟨A, _, hmodel⟩ := exists_unit_row_model_with_differences s hs
  let X : Polynomial ℕ := Polynomial.X
  let T := X + 2
  let U := (T + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (T + U + 2)
  refine ⟨C, hC, ?_⟩
  intro H _ _ N _ p hp F R hF hR hE hcorr
  classical
  let t := p + 2
  let a := (t + A) ^ A
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hpt : p ≤ t := by dsimp [t]; linarith
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hsum : t + a + 2 ≤ (p + C) ^ C := by
    simpa [X, T, U, t, a, Polynomial.eval₂_pow] using hbudget p hp
  have haC : a ≤ (p + C) ^ C := by linarith
  have htaC : t + a ≤ (p + C) ^ C := by linarith
  have htwo : 2 ≤ (p + C) ^ C := by linarith
  have hcost (e : ℝ) (he : 0 ≤ e) : (t + e + A) ^ A ≤ (p + e + C) ^ C := by
    have hh : (p + e + 2) + (p + e + 2 + A) ^ A + 2 ≤ (p + e + C) ^ C := by
      simpa [X, T, U, Polynomial.eval₂_pow] using hbudget (p + e) (add_nonneg hp he)
    have heq : t + e + A = p + e + 2 + A := by dsimp [t]; ring
    rw [heq]
    linarith
  have htwo' (e : ℝ) (he : 0 ≤ e) : 2 ≤ (p + e + C) ^ C := by
    have hh : (p + e + 2) + (p + e + 2 + A) ^ A + 2 ≤ (p + e + C) ^ C := by
      simpa [X, T, U, Polynomial.eval₂_pow] using hbudget (p + e) (add_nonneg hp he)
    have hpow : 0 ≤ (p + e + 2 + A) ^ A := by positivity
    linarith
  let c (h : H) := ‖𝔼 n : ZMod N, F h n * star (R h (fun _ => (n.val : ℤ)))‖
  have hcap (h : H) : c h ≤ 1 := by
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    apply Finset.expect_le Finset.univ_nonempty
    intro n _
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hF h n)).trans (hR h n)
  obtain ⟨S, hS, hlarge⟩ := exists_dense_level_set c (Real.exp_nonneg (-p)) hcap hcorr
  have hhalf : Real.exp (-t) ≤ Real.exp (-p) / 2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    calc
      _ ≤ Real.exp (-t) * Real.exp 2 := mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp (2 : ℝ)]) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [t]; ring
  have hgood (h : H) (hh : h ∈ S) :=
    hmodel ht (F h) (R h) (hF h) ⟨(Classical.choice (hE h)).mono hpt⟩
      (hhalf.trans (hlarge h hh))
  let g₀ (h : H) (hh : h ∈ S) := Classical.choose (hgood h hh)
  have hg₀ (h : H) (hh : h ∈ S) := Classical.choose_spec (hgood h hh)
  let g : H → (Unit → ℤ) → ℂ := fun h => if hh : h ∈ S then g₀ h hh else fun _ => 1
  have hg (h : H) (hh : h ∈ S) : g h = g₀ h hh := dite_eq_left hh
  have hgnot (h : H) (hh : h ∉ S) : g h = fun _ => 1 := dite_eq_right hh
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro h x
    by_cases hh : h ∈ S
    · rw [hg h hh]
      exact (hg₀ h hh).1 x
    · rw [hgnot h hh]
      simp
  · intro h
    by_cases hh : h ∈ S
    · rw [hg h hh]
      exact ⟨(Classical.choice (hg₀ h hh).2.1).mono haC⟩
    · rw [hgnot h hh]
      exact ⟨NativeIntegerExpansion.constOne _ _ htwo⟩
  · have hmass := dense_set_mean_lower_bound S
      (fun h => ‖𝔼 n : ZMod N, F h n * star (g h (fun _ => (n.val : ℤ)))‖)
      (fun _ => norm_nonneg _) (Real.exp_nonneg (-a))
      ((mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg _)).trans hS) (by
        intro h hh
        rw [hg h hh]
        exact (hg₀ h hh).2.2.1)
    apply (Real.exp_le_exp.mpr (neg_le_neg htaC)).trans
    have heq : Real.exp (-(t + a)) = Real.exp (-t) * Real.exp (-a) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rwa [heq]
  · intro e he hN h k
    by_cases hh : h ∈ S
    · obtain ⟨K, ⟨E⟩, herr⟩ := (hg₀ h hh).2.2.2 he hN k
      refine ⟨K, ⟨E.mono (hcost e he)⟩, ?_⟩
      simpa only [hg h hh] using herr
    · refine ⟨fun _ => 1, ⟨NativeIntegerExpansion.constOne _ _ (htwo' e he)⟩, ?_⟩
      simp only [hgnot h hh, star_one, mul_one, sub_self, norm_zero, Finset.expect_const_zero]
      exact Real.exp_nonneg _

end Erdos3

end

section

namespace Erdos3

theorem exists_native_mixed_from_inverse {s A : ℕ} (hs : 2 ≤ s)
    (hI : CyclicNativeInverse s A) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm (s + 2) f →
      Nonempty (NativeMixedCorrelation s N ((p + C) ^ C) f) := by
  obtain ⟨B, _, hinitial⟩ := exists_initial_native_correlation_structure hI
  obtain ⟨D, _, heliminate⟩ := exists_native_rank_elimination s hs s
  let X : Polynomial ℕ := Polynomial.X
  let Q := (X + Polynomial.C B) ^ B
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (Q + (Q + Polynomial.C D) ^ D)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp hN f hf hGowers
  let q := (p + B) ^ B
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hbound : q + (q + D) ^ D ≤ (p + C) ^ C := by
    simpa [X, Q, q, Polynomial.eval₂_pow] using hbudget p hp
  have hcost : (q + D) ^ D ≤ (p + C) ^ C := by linarith
  obtain ⟨W⟩ := hinitial hp f hf hGowers
  obtain ⟨V⟩ := heliminate W hf ((Real.exp_le_exp.mpr hcost).trans hN)
  exact ⟨V.mono hcost⟩

theorem exists_cubic_native_mixed_correlation :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm 4 f →
      Nonempty (NativeMixedCorrelation 2 N ((p + C) ^ C) f) := by
  obtain ⟨A, _, hI⟩ := exists_cyclicNativeInverse_two
  exact exists_native_mixed_from_inverse (by omega : 2 ≤ 2) hI

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct BigOperators

theorem exists_residual_row_differences_degree (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L (s + 3) d)
      (T : D.Niltest (fun _ : Fin 2 => 1)) {p : ℝ}, 0 ≤ p → T.ComplexityLE p →
      ∀ {N : ℕ} [NeZero N], Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ (F : ZMod N → ZMod N → ℂ) (R : ZMod N → (Unit → ℤ) → ℂ),
      (∀ h n, ‖F h n‖ ≤ 1) →
      (∀ h (n : ZMod N), ‖R h (fun _ => (n.val : ℤ))‖ ≤ 1) →
      (∀ h, Nonempty (NativeIntegerExpansion (fun _ : Unit => 1) (s + 2) p (R h))) →
      Real.exp (-p) ≤ (𝔼 h, ‖𝔼 n : ZMod N,
        (F h n * star (R h (fun _ => (n.val : ℤ)))) *
          star (T.eval ![(h.val : ℤ), (n.val : ℤ)])‖) →
      ∃ K : ZMod N → (Fin 2 → ℤ) → ℂ,
      ∃ J : ZMod N → ZMod N → (Unit → ℤ) → ℂ,
        (∀ k, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) (s + 2) ((p + C) ^ C) (K k))) ∧
        (∀ k h, Nonempty (NativeIntegerExpansion (fun _ : Unit => 1) (s + 1) ((p + C) ^ C) (J k h))) ∧
        Real.exp (-((p + C) ^ C)) ≤ (𝔼 k, 𝔼 h, ‖𝔼 n : ZMod N,
          multiplicativeDerivative (F h) k n * star (K k ![(h.val : ℤ), (n.val : ℤ)]) *
            star (J k h (fun _ => (n.val : ℤ)))‖) := by
  obtain ⟨A, _, hunit⟩ := exists_unit_vertical_mean_row_model (s + 3)
  obtain ⟨B, _, hrows⟩ := exists_unit_row_family_with_differences (s + 1) (by omega)
  obtain ⟨D₀, _, hcyclic⟩ :=
    UnitVerticalObservable.exists_cyclic_second_difference_models_degree (s + 2) (by omega)
  let X : Polynomial ℕ := Polynomial.X
  let Q := (X + Polynomial.C A) ^ A
  let T₀ := X + Q + 4
  let V₀ := (T₀ + Polynomial.C B) ^ B
  let E₁ := 2 * V₀ + 4
  let A₀ := (Q + E₁ + Polynomial.C D₀) ^ D₀
  let E₂ := E₁ + 2 * A₀
  let B₀ := (T₀ + E₂ + Polynomial.C B) ^ B
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (A₀ + B₀ + 2 * V₀ + E₂ + 20)
  refine ⟨C, hC, ?_⟩
  intro L _ _ _ _ _ _ d D T p hp hT N _ hN F R hF hR hRE hcorr
  classical
  let q := (p + A) ^ A
  let t := p + q + 4
  let v := (t + B) ^ B
  let e₁ := 2 * v + 4
  let a := (q + e₁ + D₀) ^ D₀
  let e₂ := e₁ + 2 * a
  let b := (t + e₂ + B) ^ B
  let z := 2 * v + 2
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have he₁ : 0 ≤ e₁ := by dsimp [e₁]; linarith
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have he₂ : 0 ≤ e₂ := by dsimp [e₂]; linarith
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hpt : p ≤ t := by dsimp [t]; linarith
  have hqt : q ≤ t := by dsimp [t]; linarith
  have hsum : a + b + 2 * v + e₂ + 20 ≤ (p + C) ^ C := by
    simpa [X, Q, T₀, V₀, E₁, A₀, E₂, B₀, q, t, v, e₁, a, e₂, b,
      Polynomial.eval₂_pow] using hbudget p hp
  have haC : a ≤ (p + C) ^ C := by linarith
  have hbC : b ≤ (p + C) ^ C := by linarith
  have hzC : z ≤ (p + C) ^ C := by dsimp [z]; linarith
  have hN₁ : Real.exp (e₁ + 16) ≤ (N : ℝ) := by
    apply (Real.exp_le_exp.mpr ?_).trans hN
    dsimp [e₂] at hsum
    linarith
  have hN₂ : Real.exp (e₂ + 16) ≤ (N : ℝ) :=
    (Real.exp_le_exp.mpr (by linarith)).trans hN
  obtain ⟨m, _, hmcard, V, hD, hVcorr⟩ := hunit D T hp hT
    (fun h n : ZMod N => ![(h.val : ℤ), (n.val : ℤ)])
    (fun h n => F h n * star (R h (fun _ => (n.val : ℤ)))) (by
      intro h n
      rw [norm_mul, norm_star]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hF h n)).trans (hR h n)) hcorr
  let u (h n : ZMod N) := (V.test T.orbit 0).eval ![(h.val : ℤ), (n.val : ℤ)]
  have hu (h n : ZMod N) : ‖u h n‖ ≤ 1 := (V.test T.orbit 0).norm_eval_le _
  have hcard : (Fintype.card (Fin (m + 1)) : ℝ) ≤ Real.exp q := by
    simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hmcard
  have hrowcorr : Real.exp (-t) ≤ (𝔼 h, ‖𝔼 n : ZMod N,
      (F h n * star (u h n)) * star (R h (fun _ => (n.val : ℤ)))‖) := by
    apply (Real.exp_le_exp.mpr (neg_le_neg hqt)).trans
    apply hVcorr.trans_eq
    apply Finset.expect_congr rfl
    intro h _
    apply congrArg (fun z : ℂ => ‖z‖)
    apply Finset.expect_congr rfl
    intro n _
    exact mul_right_comm _ _ _
  obtain ⟨G, hG, _, hGcorr, hGdiff⟩ := hrows ht
    (fun h n => F h n * star (u h n)) R (by
      intro h n
      rw [norm_mul, norm_star]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hF h n)).trans (hu h n)) hR
    (fun h => ⟨(Classical.choice (hRE h)).mono hpt⟩) hrowcorr
  have hbase : Real.exp (-v) ≤ (𝔼 h, ‖𝔼 n : ZMod N,
      F h n * star (u h n * G h (fun _ => (n.val : ℤ)))‖) := by
    simpa only [star_mul, mul_comm, mul_left_comm, mul_assoc] using hGcorr
  have hmodels (k : ZMod N) : ∃ K : (Fin 2 → ℤ) → ℂ,
      Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) (s + 2) a K) ∧
      ∀ h : ℤ, (𝔼 n : ZMod N,
        ‖cyclicSecondDifference (V.test T.orbit 0).eval (V.test T.orbit 0).eval k h n -
          K ![h, (n.val : ℤ)]‖) ≤ Real.exp (-e₁) :=
    hcyclic D V T.orbit hq hD hcard he₁ hN₁ 0 0 k
  choose K hK herrK using hmodels
  have hrowmodels (k h : ZMod N) : ∃ J : (Unit → ℤ) → ℂ,
      Nonempty (NativeIntegerExpansion (fun _ : Unit => 1) (s + 1) b J) ∧
      (𝔼 n : ZMod N,
        ‖G h (fun _ => (n.val : ℤ)) * star (G h (fun _ => ((n + k).val : ℤ))) -
          J (fun _ => (n.val : ℤ))‖) ≤ Real.exp (-e₂) :=
    hGdiff he₂ hN₂ h k
  choose J hJ herrJ using hrowmodels
  have hd := mean_row_correlation_sq_le_product_derivatives F u
    (fun h n => G h (fun _ => (n.val : ℤ)))
    (fun k h n => K k ![(h.val : ℤ), (n.val : ℤ)])
    (fun k h n => J k h (fun _ => (n.val : ℤ)))
    (B := Real.exp (2 * a)) (ε := Real.exp (-e₁)) (δ := Real.exp (-e₂))
    hF (fun h n => hG h _) (Real.exp_nonneg _) (by
      intro k h n
      exact (Classical.choice (hK k)).norm_eval_le _) (by
      intro k h
      simpa only [u, multiplicativeDerivative, cyclicSecondDifference] using herrK k h.val) (by
      intro k h
      simpa only [multiplicativeDerivative] using herrJ k h)
  have hlarge : Real.exp (-(2 * v)) ≤ (𝔼 k, 𝔼 h, ‖𝔼 n : ZMod N,
      multiplicativeDerivative (F h) k n * star (K k ![(h.val : ℤ), (n.val : ℤ)]) *
        star (J k h (fun _ => (n.val : ℤ)))‖) +
          (Real.exp (-e₁) + Real.exp (2 * a) * Real.exp (-e₂)) := by
    have hsquare := (pow_le_pow_left₀ (Real.exp_nonneg (-v)) hbase 2).trans hd
    have hexp : Real.exp (-v) ^ 2 = Real.exp (-(2 * v)) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    simpa only [hexp, star_mul, mul_comm, mul_left_comm, mul_assoc] using hsquare
  have herror : Real.exp (-e₁) + Real.exp (2 * a) * Real.exp (-e₂) ≤ Real.exp (-z) := by
    have hmul : Real.exp (2 * a) * Real.exp (-e₂) = Real.exp (-e₁) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [e₂]
      ring
    rw [hmul]
    calc
      _ = 2 * Real.exp (-e₁) := by ring
      _ ≤ Real.exp 2 * Real.exp (-e₁) := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (2 : ℝ)]) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [e₁, z]; ring
  have htwo : 2 * Real.exp (-z) ≤ Real.exp (-(2 * v)) := by
    calc
      _ ≤ Real.exp 2 * Real.exp (-z) := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (2 : ℝ)]) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [z]; ring
  refine ⟨K, J, fun k => ⟨(Classical.choice (hK k)).mono haC⟩,
    fun k h => ⟨(Classical.choice (hJ k h)).mono hbC⟩, ?_⟩
  apply (Real.exp_le_exp.mpr (neg_le_neg hzC)).trans
  linarith

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.CubicResidualPhase
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators TensorProduct

attribute [local instance] NativeVectorCorrelation.lie NativeVectorCorrelation.algebra
  NativeVectorCorrelation.topology NativeVectorCorrelation.topologicalAdd
  NativeVectorCorrelation.continuousSMul NativeVectorCorrelation.hausdorff

namespace NativeMixedCorrelation

theorem exists_fixed_residual_coordinate {s N : ℕ} [NeZero N] {p : ℝ}
    {f : ZMod N → ℂ} (W : NativeMixedCorrelation s N p f) :
    ∃ i : Fin W.mixed.outputDim, ∃ H ⊆ W.shifts, H.Nonempty ∧
      Real.exp (-(2 * p)) * N ≤ (H.card : ℝ) ∧
      ∀ h ∈ H, Nonempty (NativeVectorCorrelation (s - 1) N p
        (fun _ : Unit => nativeMixedResidual f W.mixed h i)) := by
  obtain ⟨i, H, hsub, hH, hdense, hcorr⟩ := NativeVectorCorrelation.exists_fixed_coordinate
    W.shifts W.nonempty (nativeMixedResidual f W.mixed)
    (by simpa only [Fintype.card_fin] using W.mixed.output_bound) W.correlation
  refine ⟨i, H, hsub, hH, ?_, hcorr⟩
  have hW : Real.exp (-p) * N ≤ (W.shifts.card : ℝ) := by
    simpa only [ZMod.card] using W.density
  calc
    Real.exp (-(2 * p)) * N = Real.exp (-p) * (Real.exp (-p) * N) := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ Real.exp (-p) * W.shifts.card := mul_le_mul_of_nonneg_left hW (Real.exp_nonneg _)
    _ ≤ H.card := hdense

theorem exists_cubic_residual_phases :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}, 0 ≤ p →
      (∀ x, ‖f x‖ ≤ 1) → ∀ W : NativeMixedCorrelation 2 N p f,
      ∃ i : Fin W.mixed.outputDim, ∃ H ⊆ W.shifts, H.Nonempty ∧
        Real.exp (-((p + C) ^ C)) * N ≤ (H.card : ℝ) ∧
        ∃ θ : ZMod N → ℝ, ∀ h ∈ H, Real.exp (-((p + C) ^ C)) ≤
          ‖𝔼 n : ZMod N, nativeMixedResidual f W.mixed h i n *
            star (CircleFourier.character (((n.val : ℝ) * θ h : ℝ) : CircleFourier.Circle))‖ := by
  obtain ⟨A, _, hphase⟩ := exists_stepOne_scalar_phase_budget
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (2 * X + (X + Polynomial.C A) ^ A)
  refine ⟨C, hC, ?_⟩
  intro N _ p f hp hf W
  classical
  have hcost : 2 * p + (p + A) ^ A ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  have hpow : 0 ≤ (p + A) ^ A := by positivity
  have h2p : 2 * p ≤ (p + C) ^ C := by linarith
  have hphaseCost : (p + A) ^ A ≤ (p + C) ^ C := by linarith
  obtain ⟨i, H, hsub, hH, hdense, hcorr⟩ := W.exists_fixed_residual_coordinate
  have hlinear (h : ZMod N) (hh : h ∈ H) : ∃ β : ℝ,
      Real.exp (-((p + A) ^ A)) ≤ ‖𝔼 n : ZMod N, nativeMixedResidual f W.mixed h i n *
        star (CircleFourier.character (((n.val : ℝ) * β : ℝ) : CircleFourier.Circle))‖ := by
    obtain ⟨V⟩ := hcorr h hh
    apply hphase V.model hp V.test V.complexity (nativeMixedResidual f W.mixed h i)
    · intro n
      change ‖multiplicativeDerivative f h n * star (W.mixed.evalCyclic N i (correlationInput h n))‖ ≤ 1
      rw [norm_mul, norm_star]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (multiplicativeDerivative_norm_le_one f hf h n)).trans (W.mixed.norm_eval _ _)
    · exact V.correlation
  let θ (h : ZMod N) := if hh : h ∈ H then Classical.choose (hlinear h hh) else 0
  refine ⟨i, H, hsub, hH, ?_, θ, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg h2p))
      (Nat.cast_nonneg _)).trans hdense
  · intro h hh
    dsimp only [θ]
    rw [dite_eq_left hh]
    exact (Real.exp_le_exp.mpr (neg_le_neg hphaseCost)).trans (Classical.choose_spec (hlinear h hh))

end NativeMixedCorrelation

theorem exists_cubic_fixed_phase_correlation :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm 4 f →
      ∃ H : Finset (ZMod N), H.Nonempty ∧ Real.exp (-((p + C) ^ C)) * N ≤ (H.card : ℝ) ∧
        ∃ M : NativeMultidegreeNilcharacter (mixedCorrelationDegree 2) ((p + C) ^ C),
          ∃ i : Fin M.outputDim, ∃ θ : ZMod N → ℝ, ∀ h ∈ H,
            Real.exp (-((p + C) ^ C)) ≤
              ‖𝔼 n : ZMod N, multiplicativeDerivative f h n *
                star (M.evalCyclic N i (correlationInput h n)) *
                star (CircleFourier.character (((n.val : ℝ) * θ h : ℝ) : CircleFourier.Circle))‖ := by
  obtain ⟨A, _, hmixed⟩ := exists_cubic_native_mixed_correlation
  obtain ⟨B, _, hphase⟩ := NativeMixedCorrelation.exists_cubic_residual_phases
  let X : Polynomial ℕ := Polynomial.X
  let Q := (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (Q + (Q + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp hN f hf hGowers
  let q := (p + A) ^ A
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have htotal : q + (q + B) ^ B ≤ (p + C) ^ C := by
    simpa [X, Q, q, Polynomial.eval₂_pow] using hbudget p hp
  have hpow : 0 ≤ (q + B) ^ B := by positivity
  have hqC : q ≤ (p + C) ^ C := by linarith
  have hphaseC : (q + B) ^ B ≤ (p + C) ^ C := by linarith
  obtain ⟨W⟩ := hmixed hp ((Real.exp_le_exp.mpr hqC).trans hN) f hf hGowers
  obtain ⟨i, H, _, hH, hdense, θ, hcorr⟩ := hphase hq hf W
  refine ⟨H, hH, ?_, W.mixed.mono hqC, i, θ, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hphaseC))
      (Nat.cast_nonneg _)).trans hdense
  · intro h hh
    exact (Real.exp_le_exp.mpr (neg_le_neg hphaseC)).trans (hcorr h hh)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeMixedCubeResiduals
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem nativeMixedResidual_norm_le_one {s N : ℕ} [NeZero N] {p : ℝ}
    (f : ZMod N → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (M : NativeMultidegreeNilcharacter (mixedCorrelationDegree s) p)
    (h : ZMod N) (i : Fin M.outputDim) (x : ZMod N) :
    ‖nativeMixedResidual f M h i x‖ ≤ 1 := by
  rw [nativeMixedResidual, norm_mul, norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (multiplicativeDerivative_norm_le_one f hf h x)).trans (M.norm_eval _ _)

noncomputable def nativeMixedCubeResidual {d N : ℕ} [NeZero N] {p : ℝ}
    (f : ZMod N → ℂ) (M : NativeMultidegreeNilcharacter (mixedCorrelationDegree (d + 2)) p)
    (i : Fin M.outputDim) (u : Fin (d + 1) → ZMod N) : ZMod N → ℂ :=
  cubeProduct (nativeMixedResidual f M (u 0) i) (List.ofFn (Fin.tail u))

theorem nativeMixedCubeResidual_norm_le_one {d N : ℕ} [NeZero N] {p : ℝ}
    (f : ZMod N → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (M : NativeMultidegreeNilcharacter (mixedCorrelationDegree (d + 2)) p)
    (i : Fin M.outputDim) (u : Fin (d + 1) → ZMod N) (x : ZMod N) :
    ‖nativeMixedCubeResidual f M i u x‖ ≤ 1 :=
  cubeProduct_norm_le_one _ (nativeMixedResidual_norm_le_one f hf M (u 0) i) _ x

theorem nativeMixedCubeResidual_eq {d N : ℕ} [NeZero N] {p : ℝ}
    (f : ZMod N → ℂ) (M : NativeMultidegreeNilcharacter (mixedCorrelationDegree (d + 2)) p)
    (i : Fin M.outputDim) (u : Fin (d + 1) → ZMod N) (x : ZMod N) :
    nativeMixedCubeResidual f M i u x =
      cubeProduct f (List.ofFn u) x *
        star (cubeProduct (fun y => M.evalCyclic N i (correlationInput (u 0) y))
          (List.ofFn (Fin.tail u)) x) := by
  change cubeProduct (fun y => multiplicativeDerivative f (u 0) y *
    star (M.evalCyclic N i (correlationInput (u 0) y))) (List.ofFn (Fin.tail u)) x = _
  rw [cubeProduct_mul, cubeProduct_star, List.ofFn_succ, cubeProduct_cons_eq_derivative]
  rfl

namespace NativeMixedCorrelation

theorem exists_degree_one_cube_residuals (d : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) →
      ∀ M : NativeMixedCorrelation (d + 2) N p f,
      ∃ i : Fin M.mixed.outputDim, ∃ Q : Finset (Fin (d + 1) → ZMod N), Q.Nonempty ∧
        Real.exp (-((p + C) ^ C)) * (N : ℝ) ^ (d + 1) ≤ (Q.card : ℝ) ∧
        ∀ u ∈ Q, u 0 ∈ M.shifts ∧
          Nonempty (NativeVectorCorrelation 1 N ((p + C) ^ C)
            (fun _ : Unit => nativeMixedCubeResidual f M.mixed i u)) := by
  obtain ⟨a, _, hiter⟩ := exists_iterated_native_derivative_correlations 1 d (by omega)
  let X : Polynomial ℕ := Polynomial.X
  let P := (X + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (2 * X + P)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp hN f hf M
  classical
  let q := (p + a) ^ a
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hsum : 2 * p + q ≤ (p + C) ^ C := by
    simpa [X, P, q, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by linarith
  obtain ⟨i, H, hsub, hH, hHdense, hHcorr⟩ := M.exists_fixed_residual_coordinate
  have hdata (h : H) := hiter hp ((Real.exp_le_exp.mpr hqC).trans hN)
    (nativeMixedResidual f M.mixed h.val i)
    (nativeMixedResidual_norm_le_one f hf M.mixed h.val i)
    (by simpa only [show d + 2 - 1 = 1 + d by omega] using hHcorr h.val h.property)
  choose K _hK hKdense hKcorr using hdata
  obtain ⟨Q, hQdense, hQmem⟩ := dense_tuple_fibers d H K (Real.exp_nonneg (-q))
    (by simpa only [ZMod.card] using hHdense)
    (fun h => by simpa only [ZMod.card] using hKdense h)
  have hQ : Q.Nonempty := by
    apply Finset.card_pos.mp
    exact_mod_cast lt_of_lt_of_le
      (by positivity : 0 < Real.exp (-(2 * p)) * Real.exp (-q) *
        (Fintype.card (ZMod N) : ℝ) ^ (d + 1)) hQdense
  refine ⟨i, Q, hQ, ?_, ?_⟩
  · have heq : Real.exp (-(2 * p + q)) = Real.exp (-(2 * p)) * Real.exp (-q) := by
      rw [neg_add, Real.exp_add]
    have hsmall := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hsum))
      (pow_nonneg (Nat.cast_nonneg N) (d + 1))
    rw [heq] at hsmall
    exact hsmall.trans (by simpa only [ZMod.card] using hQdense)
  · intro u hu
    obtain ⟨h, hh, htail⟩ := (hQmem u).mp hu
    refine ⟨hsub (hh ▸ h.property), ?_⟩
    obtain ⟨V⟩ := hKcorr h (Fin.tail u) htail
    change Nonempty (NativeVectorCorrelation 1 N ((p + C) ^ C)
      (fun _ : Unit => cubeProduct (nativeMixedResidual f M.mixed (u 0) i)
        (List.ofFn (Fin.tail u))))
    rw [← hh]
    exact ⟨V.mono hqC⟩

end NativeMixedCorrelation
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeMixedSeparatedFamily
noncomputable section
namespace OAI

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

theorem exists_mixed_separated_family (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex s => 1) p),
      (∀ (e : ReplicatedPermutation (mixedCorrelationDegree s)) k x,
        W.eval k (fun j => x ((replicatedPermutation (mixedCorrelationDegree s) e).symm j)) = W.eval k x) →
      ∀ {G Ω : Type*} (H : Finset G), H.Nonempty →
      ∀ (S : G → Finset Ω), (∀ h ∈ H, (S h).Nonempty) →
      ∀ (sample : G → Ω → Fin (s + 1) → ℤ) (f : G → Ω → ℂ),
      (∀ h ∈ H, ∀ u ∈ S h, ‖f h u‖ ≤ 1) →
      ∀ (j : Fin W.outputDim) (A : Fin (s + 1) → (Fin (s + 1) → ℤ) → ℂ),
      (∀ i x, ‖A i x‖ ≤ 1) →
      (∀ i x y, (∀ l, l ≠ i → x l = y l) → A i x = A i y) →
      (∀ h ∈ H, Real.exp (-p) ≤ ‖𝔼 u ∈ S h, f h u * star (W.eval j
        (mixedReplicatedInput (sample h u 0) (fun _ : Fin s => ∑ l : Fin s, sample h u l.succ))) *
          ∏ i, A i (sample h u)‖) →
      ∃ (a : Equiv.Perm (Fin s) → Fin W.outputDim)
        (B : Fin (s + 1) → (Fin (s + 1) → ℤ) → ℂ),
        (∀ i x, ‖B i x‖ ≤ 1) ∧
        (∀ i x y, (∀ l, l ≠ i → x l = y l) → B i x = B i y) ∧
        ∃ H' : Finset G, H' ⊆ H ∧ H'.Nonempty ∧
          Real.exp (-((p + C) ^ C)) * (H.card : ℝ) ≤ (H'.card : ℝ) ∧
          ∀ h ∈ H', Real.exp (-((p + C) ^ C)) ≤
            ‖𝔼 u ∈ S h, f h u * star (mixedPermutationProduct W.eval a (sample h u)) *
              ∏ i, B i (sample h u)‖ := by
  obtain ⟨a, _, hexpand⟩ := exists_mixed_permutation_partition_expansion s hs
  obtain ⟨b, _, htransfer⟩ := exists_separated_family_correlation s
  let X : Polynomial ℕ := Polynomial.X
  let Q := (X + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + Q + 2 + Polynomial.C b) ^ b)
  refine ⟨C, hC, ?_⟩
  intro p W hsym G Ω H hH S hS sample f hf j A hA hAind hcorr
  classical
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  let q := (p + a) ^ a
  let r := p + q + 2
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have hpr : p ≤ r := by dsimp only [r]; linarith
  have hqr : q ≤ r := by dsimp only [r]; linarith
  have E : NativeIntegerVectorEquivalence s q
      (fun i (x : Fin (s + 1) → ℤ) => W.eval i
        (mixedReplicatedInput (x 0) (fun _ : Fin s => ∑ l : Fin s, x l.succ)))
      (mixedAssignmentPartitionVector W.eval) := hexpand W hsym
  obtain ⟨k, B, hB, hBind, H', hsub, hH', hsize, hBcorr⟩ := htransfer hr (E.mono hqr)
    (mixedAssignmentPartitionVector_unit W.eval W.unit_eval) H hH S hS sample f hf j A hA hAind
    (fun h hh => (Real.exp_le_exp.mpr (neg_le_neg hpr)).trans (hcorr h hh))
  obtain ⟨D, hD, hDind, hDprod⟩ := W.exists_mixed_missing_factors (fun v => k (Sum.inr v))
  have hcost : (r + b) ^ b ≤ (p + C) ^ C := by
    simpa [X, Q, q, r, Polynomial.eval₂_pow] using hbudget p hp
  refine ⟨(fun e => k (Sum.inl e)), (fun i x => B i x * star (D i x)),
    ?_, ?_, H', hsub, hH', ?_, ?_⟩
  · intro i x
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hB i x)).trans (hD i x)
  · intro i x y hxy
    change B i x * star (D i x) = B i y * star (D i y)
    rw [hBind i x y hxy, hDind i x y hxy]
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hcost))
      (Nat.cast_nonneg _)).trans hsize
  · intro h hh
    simp only [Finset.prod_mul_distrib, ← star_prod, hDprod]
    simpa only [mixedAssignmentPartitionVector, star_mul, mul_comm, mul_left_comm, mul_assoc] using
      (Real.exp_le_exp.mpr (neg_le_neg hcost)).trans (hBcorr h hh)

end Erdos3.NativeMultidegreeNilcharacter

end

end OAI
end

