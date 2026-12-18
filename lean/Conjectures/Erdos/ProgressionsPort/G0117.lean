import Conjectures.Erdos.ProgressionsPort.G0111
import Conjectures.Erdos.ProgressionsPort.G0112

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.QuarticPairFactors
noncomputable section
namespace OAI

section

namespace Erdos3.NativeMultidegreeNilcharacter

open RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff

variable {p : ℝ} (W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p)

noncomputable def quarticPairComponent (out : Fin W.outputDim) (v : Fin 4 → Fin 4) :
    W.model.Niltest (fun _ : Fin 4 => 1) :=
  (W.component out).affinePullback
    (fun j a => if a = (if j.1 = 0 then v 0 else if j.2.val = 0 then v 1
      else if j.2.val = 1 then v 2 else v 3) then 1 else 0) (fun _ => 0)

theorem quarticPairComponent_eval (out : Fin W.outputDim) (v : Fin 4 → Fin 4)
    (n : Fin 4 → ℤ) :
    (W.quarticPairComponent out v).eval n =
      W.eval out (quarticInput (n (v 0)) ![n (v 1), n (v 2), n (v 3)]) := by
  rw [quarticPairComponent, Niltest.eval_affinePullback, component_eval]
  apply congrArg (W.eval out)
  funext j
  rcases j with ⟨j, a⟩
  fin_cases j <;> fin_cases a <;>
    simp [integerAffineMap, quarticInput, ite_mul]

theorem quarticPairComponent_complexity (out : Fin W.outputDim) (v : Fin 4 → Fin 4) :
    (W.quarticPairComponent out v).ComplexityLE (p + 4) := W.component_complexity out

theorem quarticPairComponent_vertical (out : Fin W.outputDim) (v : Fin 4 → Fin 4)
    (z : W.model.RealGroup)
    (hz : z ∈ W.model.filtration.realification.subgroup (∑ _ : QuarticReplicatedIndex, 1))
    (x : W.model.Space) :
    (W.quarticPairComponent out v).observable (z • x) =
      CircleFourier.character
        ((realifyFunctional W.vertical.frequency z.coord : ℝ) : CircleFourier.Circle) *
          (W.quarticPairComponent out v).observable x := by
  exact W.vertical.vertical out z (by rwa [W.multi.realSubgroup_top]) x

theorem quarticPairComponent_orbit_eq (out out' : Fin W.outputDim) (v : Fin 4 → Fin 4) :
    (W.quarticPairComponent out v).orbit = (W.quarticPairComponent out' v).orbit := rfl

end Erdos3.NativeMultidegreeNilcharacter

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

def quarticPairBudget (p q : ℝ) : ℝ := 4 * (p + q + 1) + raisedNiltestBudget (p + q) + 6

namespace NativeSampleCorrelation

variable {p q : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p}
  {i j : Fin W.outputDim}
  (V : NativeSampleCorrelation (fun _ : Fin 4 => 1) 3 q
    Finset.univ (fun z : Fin 4 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.quarticAntisymmetric i j (fun k => ((z k).val : ℤ))))

abbrev QuarticPairAlgebra := ∀ k : Option (Fin 2), optionLieSpace V.L (fun _ : Fin 2 => W.L) k

noncomputable def quarticPairModels : ∀ k : Option (Fin 2),
    RationalFilteredNilmanifold (optionLieSpace V.L (fun _ : Fin 2 => W.L) k)
      (∑ _ : QuarticReplicatedIndex, 1) (optionDimension V.dim (fun _ : Fin 2 => W.dim) k) :=
  optionFactors (V.model.raiseStep (by decide)) (fun _ : Fin 2 => W.model)

noncomputable def quarticPairTests :
    ∀ k, (V.quarticPairModels k).Niltest (fun _ : Fin 4 => 1)
  | none => (V.test.raiseStep (by decide)).conjugate
  | some k => ![W.quarticPairComponent i id,
      (W.quarticPairComponent j ![1, 0, 2, 3]).conjugate] k

noncomputable def quarticPairFrequencies :
    ∀ k, optionLieSpace V.L (fun _ : Fin 2 => W.L) k →ₗ[ℚ] ℚ
  | none => 0
  | some k => ![W.vertical.frequency, -W.vertical.frequency] k

theorem quarticPairTests_eval (n : Fin 4 → ℤ) :
    (∏ k, (V.quarticPairTests k).eval n) =
      W.quarticAntisymmetric i j n * star (V.test.eval n) := by
  rw [Fintype.prod_option, Fin.prod_univ_two]
  change (V.test.raiseStep (by decide : 3 ≤ ∑ _ : QuarticReplicatedIndex, 1)).conjugate.eval n *
    ((W.quarticPairComponent i id).eval n *
      (W.quarticPairComponent j ![1, 0, 2, 3]).conjugate.eval n) = _
  rw [Niltest.eval_conjugate, Niltest.raiseStep_eval, Niltest.eval_conjugate,
    W.quarticPairComponent_eval, W.quarticPairComponent_eval]
  have h0 : (![1, 0, 2, 3] : Fin 4 → Fin 4) 0 = 1 := rfl
  have h1 : (![1, 0, 2, 3] : Fin 4 → Fin 4) 1 = 0 := rfl
  have h2 : (![1, 0, 2, 3] : Fin 4 → Fin 4) 2 = 2 := rfl
  have h3 : (![1, 0, 2, 3] : Fin 4 → Fin 4) 3 = 3 := rfl
  simp only [id_eq, h0, h1, h2, h3, NativeMultidegreeNilcharacter.quarticAntisymmetric]
  ring

theorem quarticPairTests_vertical (k : Option (Fin 2))
    (z : (V.quarticPairModels k).RealGroup)
    (hz : z ∈ (V.quarticPairModels k).filtration.realification.subgroup (∑ _ : QuarticReplicatedIndex, 1))
    (x : (V.quarticPairModels k).Space) :
    (V.quarticPairTests k).observable (z • x) =
      CircleFourier.character
        ((realifyFunctional (V.quarticPairFrequencies k) z.coord : ℝ) : CircleFourier.Circle) *
          (V.quarticPairTests k).observable x := by
  cases k with
  | none =>
    exact V.test.conjugate.raiseStep_top_vertical
      (by decide : 3 < ∑ _ : QuarticReplicatedIndex, 1) z hz x
  | some k =>
    fin_cases k
    · exact W.quarticPairComponent_vertical i id z hz x
    · exact Niltest.conjugate_vertical _ _ (W.quarticPairComponent_vertical j ![1, 0, 2, 3]) z hz x

include V in
theorem quarticPairBudget_six_le : 6 ≤ quarticPairBudget p q := by
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hq : 0 ≤ q := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  unfold quarticPairBudget raisedNiltestBudget
  nlinarith [sq_nonneg (p + q + 2)]

theorem quarticPairTests_complexity (k : Option (Fin 2)) :
    (V.quarticPairTests k).ComplexityLE (quarticPairBudget p q) := by
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hq : 0 ≤ q := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  have hpq : 0 ≤ p + q := add_nonneg hp hq
  have hr : 0 ≤ raisedNiltestBudget (p + q) := hpq.trans (le_raisedNiltestBudget _)
  cases k with
  | none =>
    exact (V.test.raiseStep_complexity (by decide) hpq
      (V.complexity.mono (le_add_of_nonneg_left hp))).mono
        (by unfold quarticPairBudget; linarith)
  | some k =>
    have hcost : p + 4 ≤ quarticPairBudget p q := by
      unfold quarticPairBudget
      linarith
    fin_cases k
    · exact (W.quarticPairComponent_complexity i id).mono hcost
    · exact (W.quarticPairComponent_complexity j ![1, 0, 2, 3]).mono hcost

end NativeSampleCorrelation
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.QuarticPairNiltest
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
  {W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p}
  {i j : Fin W.outputDim}
  (V : NativeSampleCorrelation (fun _ : Fin 4 => 1) 3 q
    Finset.univ (fun z : Fin 4 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.quarticAntisymmetric i j (fun k => ((z k).val : ℤ))))
  [TopologicalSpace (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]
  [T2Space (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]

noncomputable def quarticPairNiltest : (pi V.quarticPairModels).Niltest (fun _ : Fin 4 => 1) :=
  piNiltest V.quarticPairModels V.quarticPairTests
    ((by norm_num : (0 : ℝ) ≤ 6).trans V.quarticPairBudget_six_le)
    (by simpa using (show (3 : ℝ) ≤ quarticPairBudget p q from
      (by norm_num : (3 : ℝ) ≤ 6).trans V.quarticPairBudget_six_le))
    V.quarticPairTests_complexity

theorem quarticPairNiltest_complexity :
    V.quarticPairNiltest.ComplexityLE (productNiltestBudget (quarticPairBudget p q)) :=
  piNiltest_complexity V.quarticPairModels V.quarticPairTests _ _ _

theorem quarticPairNiltest_eval (n : Fin 4 → ℤ) :
    V.quarticPairNiltest.eval n =
      W.quarticAntisymmetric i j n * star (V.test.eval n) := by
  rw [quarticPairNiltest, piNiltest_eval]
  exact V.quarticPairTests_eval n

theorem quarticPairNiltest_vertical (z : (pi V.quarticPairModels).RealGroup)
    (hz : z ∈ (pi V.quarticPairModels).filtration.realification.subgroup (∑ _ : QuarticReplicatedIndex, 1))
    (x : (pi V.quarticPairModels).Space) :
    V.quarticPairNiltest.observable (z • x) =
      CircleFourier.character
        ((realifyFunctional (piFrequency V.quarticPairFrequencies) z.coord : ℝ) : CircleFourier.Circle) *
          V.quarticPairNiltest.observable x :=
  piNiltest_vertical V.quarticPairModels V.quarticPairTests V.quarticPairFrequencies _ _ _
    V.quarticPairTests_vertical z hz x

theorem quarticPairNiltest_bias :
    Real.exp (-q) ≤ ‖𝔼 n ∈ integerBox (fun _ : Fin 4 => N), V.quarticPairNiltest.eval n‖ := by
  rw [integerBox_expect_eq_zmod]
  simp_rw [V.quarticPairNiltest_eval]
  exact V.correlation

end Erdos3.NativeSampleCorrelation

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.QuarticPairPolynomial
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
  {W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p}
  {i j : Fin W.outputDim}
  (V : NativeSampleCorrelation (fun _ : Fin 4 => 1) 3 q
    Finset.univ (fun z : Fin 4 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.quarticAntisymmetric i j (fun k => ((z k).val : ℤ))))

noncomputable def quarticPairPolynomial :
    ((pi V.quarticPairModels).filtration.realification.adaptedPolynomialFiltration
      (fun _ : Fin 4 => 1)).Group :=
  let o := NilpotentLieFiltration.piRealOrbit (fun k => (V.quarticPairModels k).filtration)
    (fun k => (V.quarticPairTests k).orbit)
  ⟨⟨o.log, o.property⟩⟩

def quarticPairProjection (k : Fin 2) : V.QuarticPairAlgebra →ₗ⁅ℚ⁆ W.L := liePiEval (some k)

theorem quarticPairFrequency_apply (x : V.QuarticPairAlgebra) :
    piFrequency V.quarticPairFrequencies x =
      W.vertical.frequency (V.quarticPairProjection 0 x) -
        W.vertical.frequency (V.quarticPairProjection 1 x) := by
  have h (x₀ x₁ : W.L) :
      0 + (W.vertical.frequency x₀ + (-W.vertical.frequency) x₁) =
        W.vertical.frequency x₀ - W.vertical.frequency x₁ := by
    simp only [LinearMap.neg_apply]
    ring
  rw [piFrequency_apply, Fintype.sum_option, Fin.sum_univ_two]
  exact h (x (some 0)) (x (some 1))

theorem quarticPairFrequency_real (x : ℝ ⊗[ℚ] V.QuarticPairAlgebra) :
    realifyFunctional (piFrequency V.quarticPairFrequencies) x =
      realifyFunctional W.vertical.frequency (realificationLieHom (V.quarticPairProjection 0) x) -
        realifyFunctional W.vertical.frequency (realificationLieHom (V.quarticPairProjection 1) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    simp only [realifyFunctional_tmul, V.quarticPairFrequency_apply,
      realificationLieHom_tmul, Rat.cast_sub, mul_sub]
  | add x y hx hy => simp only [map_add, hx, hy]; ring

variable
  [TopologicalSpace (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]
  [T2Space (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]

theorem quarticPairPolynomial_eq_test : V.quarticPairPolynomial =
    ⟨⟨V.quarticPairNiltest.orbit.log, V.quarticPairNiltest.orbit.property⟩⟩ := rfl

theorem quarticPairNiltest_symbol {ι : Type*}
    (b : Module.Basis ι ℚ V.QuarticPairAlgebra) (w : ι → ℕ)
    (hF : ∀ k, (pi V.quarticPairModels).filtration.layer k =
      Submodule.span ℚ (b '' {a | k ≤ w a})) :
    V.quarticPairNiltest.symbol b w hF =
      (pi V.quarticPairModels).filtration.realPolynomialSymbolHom b w hF
        (fun _ : Fin 4 => 1) V.quarticPairPolynomial := rfl

end Erdos3.NativeSampleCorrelation

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.MixedRootLosses
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

def mixedSwapSample {s : ℕ} (π : Fin (s + 3) → Fin 2) : Fin (s + 3) → Fin 2 :=
  fun k => π (mixedExchangeCoordinate (s + 1) k)

theorem mixedSwapSample_input {s : ℕ} (π : Fin (s + 3) → Fin 2) (x : Fin 2 → ℤ) :
    mixedSampledInput (mixedSwapSample π) x =
      mixedSlotInput (x (π 1)) (x (π 0)) (fun j => x (π j.succ.succ)) := by
  rw [mixedSampledInput_slots]
  rfl

namespace NativeMultidegreeNilcharacter

variable {s : ℕ} {p : ℝ} (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (s + 2) => 1) p)

noncomputable def divisionMixedExchangeCorrection (d : ℕ)
    (G : (Fin (s + 3) → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ)
    (π : Fin (s + 3) → Fin 2) (a b : Fin W.outputDim) (x : Fin 2 → ℤ) : ℂ :=
  complexCrossContraction
    ((W.rationalDilation ((d : ℚ)⁻¹)).eval a (mixedSampledInput π x))
    ((W.rationalDilation ((d : ℚ)⁻¹)).eval b (mixedSampledInput (mixedSwapSample π) x))
    (fun i => W.eval i (mixedSampledInput π (fun k => x k / (d : ℤ))))
    (fun j => W.eval j (mixedSampledInput (mixedSwapSample π) (fun k => x k / (d : ℤ))))
    (fun i j => G π i j (fun k => x k / (d : ℤ)))

theorem divisionMixedExchangeCorrection_pointwise_error (d : ℕ)
    (G : (Fin (s + 3) → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ)
    (π : Fin (s + 3) → Fin 2) (a b : Fin W.outputDim) (x : Fin 2 → ℤ) :
    ‖(W.rationalDilation ((d : ℚ)⁻¹)).eval a (mixedSampledInput π x) *
        star ((W.rationalDilation ((d : ℚ)⁻¹)).eval b (mixedSampledInput (mixedSwapSample π) x)) -
      W.divisionMixedExchangeCorrection d G π a b x‖ ≤
      ∑ ij : Fin W.outputDim × Fin W.outputDim,
        ‖W.eval ij.1 (mixedSampledInput π (fun k => x k / (d : ℤ))) *
            star (W.eval ij.2 (mixedSampledInput (mixedSwapSample π) (fun k => x k / (d : ℤ)))) -
          G π ij.1 ij.2 (fun k => x k / (d : ℤ))‖ := by
  exact norm_sub_complexCrossContraction_le_sum _ _ _ _ _
    ((W.rationalDilation ((d : ℚ)⁻¹)).norm_eval _ _) ((W.rationalDilation ((d : ℚ)⁻¹)).norm_eval _ _)
    (W.unit_eval _) (W.unit_eval _) (fun i => W.norm_eval i _) (fun j => W.norm_eval j _)

theorem divisionMixedExchangeCorrection_mean_error (d : ℕ) [NeZero d]
    {N : ℕ} [NeZero N] {ε : ℝ}
    (G : (Fin (s + 3) → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ)
    (herr : ∀ π i j, (𝔼 x : Fin 2 → ZMod N,
      ‖W.eval i (mixedSampledInput π (fun k => ((x k).val : ℤ))) *
          star (W.eval j (mixedSampledInput (mixedSwapSample π) (fun k => ((x k).val : ℤ)))) -
        G π i j (fun k => ((x k).val : ℤ))‖) ≤ ε)
    (π : Fin (s + 3) → Fin 2) (a b : Fin W.outputDim) :
    (𝔼 x : Fin 2 → ZMod N,
      ‖(W.rationalDilation ((d : ℚ)⁻¹)).eval a (mixedSampledInput π (fun k => ((x k).val : ℤ))) *
          star ((W.rationalDilation ((d : ℚ)⁻¹)).eval b
            (mixedSampledInput (mixedSwapSample π) (fun k => ((x k).val : ℤ)))) -
        W.divisionMixedExchangeCorrection d G π a b (fun k => ((x k).val : ℤ))‖) ≤
      (d : ℝ) ^ 2 * (W.outputDim : ℝ) ^ 2 * ε := by
  have hmean := Finset.expect_le_expect (s := Finset.univ)
    (fun (x : Fin 2 → ZMod N) _ => W.divisionMixedExchangeCorrection_pointwise_error d G π a b
      (fun k => ((x k).val : ℤ)))
  rw [Finset.expect_sum_comm] at hmean
  have he (ij : Fin W.outputDim × Fin W.outputDim) :
      (𝔼 x : Fin 2 → ZMod N,
        ‖W.eval ij.1 (mixedSampledInput π (fun k => ((x k).val : ℤ) / (d : ℤ))) *
            star (W.eval ij.2 (mixedSampledInput (mixedSwapSample π)
              (fun k => ((x k).val : ℤ) / (d : ℤ)))) -
          G π ij.1 ij.2 (fun k => ((x k).val : ℤ) / (d : ℤ))‖) ≤ (d : ℝ) ^ 2 * ε := by
    have h := expect_pair_cyclicDivision_le d (fun x : Fin 2 → ZMod N =>
      ‖W.eval ij.1 (mixedSampledInput π (fun k => ((x k).val : ℤ))) *
          star (W.eval ij.2 (mixedSampledInput (mixedSwapSample π) (fun k => ((x k).val : ℤ)))) -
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

theorem divisionMixedExchangeCorrection_norm (d : ℕ) [NeZero d]
    {N : ℕ} [NeZero N] {B : ℝ}
    (G : (Fin (s + 3) → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ)
    (hG : ∀ π i j (x : Fin 2 → ZMod N), ‖G π i j (fun k => ((x k).val : ℤ))‖ ≤ B)
    (π : Fin (s + 3) → Fin 2) (a b : Fin W.outputDim) (x : Fin 2 → ZMod N) :
    ‖W.divisionMixedExchangeCorrection d G π a b (fun k => ((x k).val : ℤ))‖ ≤
      (W.outputDim : ℝ) ^ 2 * B := by
  unfold divisionMixedExchangeCorrection complexCrossContraction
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
        exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          ((mul_le_of_le_one_left (norm_nonneg _)
            ((W.rationalDilation ((d : ℚ)⁻¹)).norm_eval _ _)).trans (W.norm_eval _ _))).trans
          ((mul_le_of_le_one_left (norm_nonneg _)
            ((W.rationalDilation ((d : ℚ)⁻¹)).norm_eval _ _)).trans (W.norm_eval _ _))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul, pow_two]

theorem exists_divisionMixedExchangeCorrection_expansion (s d : ℕ) [NeZero d] :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (s + 2) => 1) p), 0 ≤ q →
      ∀ G : (Fin (s + 3) → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ,
      (∀ π i j, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) (s + 2) q (G π i j))) →
      ∀ π a b, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) (s + 2) ((p + q + C) ^ C)
        (W.divisionMixedExchangeCorrection d G π a b)) := by
  obtain ⟨A, _, hcompare⟩ := exists_mixed_rational_division_equivalence s d
  obtain ⟨B, _, hdivision⟩ := NativeIntegerExpansion.exists_division_expansion d (s + 2) (by omega)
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
  have hF (i j : Fin W.outputDim) : Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) (s + 2) t
      (fun x => G π i j (fun k => x k / (d : ℤ)))) :=
    ⟨(Classical.choice (hdivision hq (Classical.choice (hG π i j)))).mono hBt⟩
  have H := hcontract (fun i j x => G π i j (fun k => x k / (d : ℤ))) ht
    ((hcompare W π).mono hAt) ((hcompare W (mixedSwapSample π)).mono hAt) hF a b
  have hcost : (t + D) ^ D ≤ (p + q + C) ^ C := by
    simpa [X, T, t, Polynomial.eval₂_pow] using hbudget (p + q) (add_nonneg hp hq)
  exact ⟨(Classical.choice H).mono hcost⟩

end NativeMultidegreeNilcharacter
end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

namespace NativeMultidegreeNilcharacter

theorem exists_division_mixed_last_slots_equivalence (d D : ℕ) [NeZero D] :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (d + 2) => 1) p),
      (∀ (a : ReplicatedPermutation (mixedCorrelationDegree (d + 2))) i x,
        W.eval i (fun j => x ((replicatedPermutation (mixedCorrelationDegree (d + 2)) a).symm j)) = W.eval i x) →
      ∀ (e : Equiv.Perm (Fin (d + 2))) (π : Fin (d + 3) → Fin 2),
      NativeIntegerVectorEquivalence (d + 2) ((p + C) ^ C)
        (fun i (x : Fin 2 → ℤ) => (W.rationalDilation ((D : ℚ)⁻¹)).eval i (mixedSampledInput π x))
        (fun i x => (W.rationalDilation ((D : ℚ)⁻¹)).eval i
          (mixedSampledInput (mixedPermuteSample e π) x)) := by
  obtain ⟨A, _, hcompare⟩ := exists_mixed_rational_division_equivalence d D
  obtain ⟨B, _, htrans⟩ := NativeIntegerVectorEquivalence.exists_trans_budget
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (((X + Polynomial.C A) ^ A + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro p W hsymm e π
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hu : 0 ≤ (p + A) ^ A := by positivity
  have heq : (fun i (x : Fin 2 → ℤ) => W.eval i (mixedSampledInput π (fun k => x k / (D : ℤ)))) =
      (fun i x => W.eval i (mixedSampledInput (mixedPermuteSample e π) (fun k => x k / (D : ℤ)))) := by
    funext i x
    symm
    change W.eval i (mixedReplicatedInput (x (π 0) / (D : ℤ)) (fun j => x (π (e j).succ) / (D : ℤ))) =
      W.eval i (mixedReplicatedInput (x (π 0) / (D : ℤ)) (fun j => x (π j.succ) / (D : ℤ)))
    exact W.mixed_permutation_eval hsymm e i (x (π 0) / (D : ℤ)) (fun j => x (π j.succ) / (D : ℤ))
  have F : NativeIntegerVectorEquivalence (d + 2) ((p + A) ^ A)
      (fun i (x : Fin 2 → ℤ) => W.eval i (mixedSampledInput π (fun k => x k / (D : ℤ))))
      (fun i x => (W.rationalDilation ((D : ℚ)⁻¹)).eval i
        (mixedSampledInput (mixedPermuteSample e π) x)) := by
    rw [heq]
    exact (hcompare W (mixedPermuteSample e π)).symm
  have H := htrans hu (hcompare W π) F (fun x => W.unit_eval _)
  have hcost : ((p + A) ^ A + B) ^ B ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  exact H.mono hcost

theorem exists_division_mixed_tensor_last_slots_equivalence (d D n : ℕ) [NeZero D] :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (d + 2) => 1) p),
      (∀ (a : ReplicatedPermutation (mixedCorrelationDegree (d + 2))) i x,
        W.eval i (fun j => x ((replicatedPermutation (mixedCorrelationDegree (d + 2)) a).symm j)) = W.eval i x) →
      ∀ (e : Equiv.Perm (Fin (d + 2))) (π : Fin (d + 3) → Fin 2),
      NativeIntegerVectorEquivalence (d + 2) ((p + C) ^ C)
        (fun i (x : Fin 2 → ℤ) => ((W.rationalDilation ((D : ℚ)⁻¹)).tensorPower n).eval i (mixedSampledInput π x))
        (fun i x => ((W.rationalDilation ((D : ℚ)⁻¹)).tensorPower n).eval i (mixedSampledInput (mixedPermuteSample e π) x)) := by
  obtain ⟨A, _, hdivision⟩ := exists_division_mixed_last_slots_equivalence d D
  obtain ⟨B, _, htensor⟩ := NativeIntegerVectorEquivalence.exists_tensor_power_budget n
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (((X + Polynomial.C A) ^ A + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro p W hsymm e π
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hu : 0 ≤ (p + A) ^ A := by positivity
  have H := htensor hu (hdivision W hsymm e π)
  have hcost : ((p + A) ^ A + B) ^ B ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  have E := H.mono hcost
  have hdim : (Fintype.card (Fin ((W.rationalDilation ((D : ℚ)⁻¹)).tensorPower n).outputDim) : ℝ) ≤ Real.exp ((p + C) ^ C) := by
    rw [Fintype.card_fin]
    change ((W.outputDim ^ n : ℕ) : ℝ) ≤ _
    have h := E.left_dimension
    simp only [Fintype.card_fun, Fintype.card_fin] at h
    change ((W.outputDim ^ n : ℕ) : ℝ) ≤ _ at h
    exact h
  apply E.of_coordinate_maps _ _ (tensorIndexEquiv W.outputDim n).symm
    (tensorIndexEquiv W.outputDim n).symm _ _ hdim hdim (le_refl _)
  · intro i x
    exact (W.rationalDilation ((D : ℚ)⁻¹)).tensorPower_eval n i (mixedSampledInput π x)
  · intro i x
    exact (W.rationalDilation ((D : ℚ)⁻¹)).tensorPower_eval n i
      (mixedSampledInput (mixedPermuteSample e π) x)

theorem exists_mixed_root_last_slots_equivalence (d : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (d + 2) => 1) p),
      (∀ (a : ReplicatedPermutation (mixedCorrelationDegree (d + 2))) i x,
        W.eval i (fun j => x ((replicatedPermutation (mixedCorrelationDegree (d + 2)) a).symm j)) = W.eval i x) →
      ∀ (e : Equiv.Perm (Fin (d + 2))) (π : Fin (d + 3) → Fin 2),
      NativeIntegerVectorEquivalence (d + 2) ((p + C) ^ C)
        (fun i (x : Fin 2 → ℤ) => W.mixedIntegrationRoot.eval i (mixedSampledInput π x))
        (fun i x => W.mixedIntegrationRoot.eval i (mixedSampledInput (mixedPermuteSample e π) x)) := by
  obtain ⟨C, hC, h⟩ := exists_division_mixed_tensor_last_slots_equivalence d (d + 3) ((d + 3) ^ (d + 2))
  refine ⟨C, hC, ?_⟩
  intro p W hsymm e π
  exact h W hsymm e π

end NativeMultidegreeNilcharacter
end Erdos3

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

variable {s : ℕ} {p : ℝ} (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (s + 2) => 1) p)

noncomputable def mixedTensorExchangeCorrection (n : ℕ)
    (G : (Fin (s + 3) → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ)
    (π : Fin (s + 3) → Fin 2) (a b : Fin (W.outputDim ^ n)) (x : Fin 2 → ℤ) : ℂ :=
  ∏ k : Fin n, G π ((tensorIndexEquiv W.outputDim n).symm a k)
    ((tensorIndexEquiv W.outputDim n).symm b k) x

theorem mixedTensorExchange_kernel (n : ℕ) (π : Fin (s + 3) → Fin 2)
    (a b : Fin (W.outputDim ^ n)) (x : Fin 2 → ℤ) :
    (W.tensorPower n).eval a (mixedSampledInput π x) *
        star ((W.tensorPower n).eval b (mixedSampledInput (mixedSwapSample π) x)) =
      ∏ k : Fin n, W.eval ((tensorIndexEquiv W.outputDim n).symm a k) (mixedSampledInput π x) *
        star (W.eval ((tensorIndexEquiv W.outputDim n).symm b k)
          (mixedSampledInput (mixedSwapSample π) x)) := by
  simp only [tensorPower_eval, star_prod, Finset.prod_mul_distrib]

theorem mixedTensorExchangeCorrection_norm (n : ℕ) {N : ℕ} [NeZero N] {B : ℝ}
    (G : (Fin (s + 3) → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ)
    (hG : ∀ π i j (x : Fin 2 → ZMod N), ‖G π i j (fun k => ((x k).val : ℤ))‖ ≤ B)
    (π : Fin (s + 3) → Fin 2) (a b : Fin (W.outputDim ^ n)) (x : Fin 2 → ZMod N) :
    ‖W.mixedTensorExchangeCorrection n G π a b (fun k => ((x k).val : ℤ))‖ ≤ B ^ n := by
  rw [mixedTensorExchangeCorrection, norm_prod]
  calc
    _ ≤ ∏ _ : Fin n, B := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => hG _ _ _ x)
    _ = _ := by simp

theorem mixedTensorExchangeCorrection_mean_error (n : ℕ) {N : ℕ} [NeZero N] {B ε : ℝ}
    (G : (Fin (s + 3) → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ) (hB : 1 ≤ B)
    (hG : ∀ π i j (x : Fin 2 → ZMod N), ‖G π i j (fun k => ((x k).val : ℤ))‖ ≤ B)
    (herr : ∀ π i j, (𝔼 x : Fin 2 → ZMod N,
      ‖W.eval i (mixedSampledInput π (fun k => ((x k).val : ℤ))) *
          star (W.eval j (mixedSampledInput (mixedSwapSample π) (fun k => ((x k).val : ℤ)))) -
        G π i j (fun k => ((x k).val : ℤ))‖) ≤ ε)
    (π : Fin (s + 3) → Fin 2) (a b : Fin (W.outputDim ^ n)) :
    (𝔼 x : Fin 2 → ZMod N,
      ‖(W.tensorPower n).eval a (mixedSampledInput π (fun k => ((x k).val : ℤ))) *
          star ((W.tensorPower n).eval b
            (mixedSampledInput (mixedSwapSample π) (fun k => ((x k).val : ℤ)))) -
        W.mixedTensorExchangeCorrection n G π a b (fun k => ((x k).val : ℤ))‖) ≤ B ^ n * (n * ε) := by
  let i := (tensorIndexEquiv W.outputDim n).symm a
  let j := (tensorIndexEquiv W.outputDim n).symm b
  have h := mean_prod_error_le
    (fun k (x : Fin 2 → ZMod N) =>
      W.eval (i k) (mixedSampledInput π (fun l => ((x l).val : ℤ))) *
        star (W.eval (j k) (mixedSampledInput (mixedSwapSample π) (fun l => ((x l).val : ℤ)))))
    (fun k (x : Fin 2 → ZMod N) => G π (i k) (j k) (fun l => ((x l).val : ℤ))) hB
    (fun k x => (by
      rw [norm_mul, norm_star]
      exact ((mul_le_of_le_one_left (norm_nonneg _) (W.norm_eval _ _)).trans
        (W.norm_eval _ _)).trans hB))
    (fun _ x => hG _ _ _ x) (fun k => herr π (i k) (j k))
  simpa only [Fintype.card_fin, mixedTensorExchange_kernel, mixedTensorExchangeCorrection, i, j] using h

theorem exists_mixedTensorExchangeCorrection_expansion (s n : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (s + 2) => 1) p), 0 ≤ q →
      ∀ G : (Fin (s + 3) → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ,
      (∀ π i j, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) (s + 2) q (G π i j))) →
      ∀ π a b, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) (s + 2) ((q + C) ^ C)
        (W.mixedTensorExchangeCorrection n G π a b)) := by
  obtain ⟨C, hC, hprod⟩ := NativeIntegerExpansion.exists_fin_prod_budget n
  refine ⟨C, hC, ?_⟩
  intro p q W hq G hG π a b
  exact hprod _ hq (fun _ => hG _ _ _)

theorem dilationTensorMixedExchangeCorrection_mean_error (d n : ℕ) [NeZero d]
    {N : ℕ} [NeZero N] {ε : ℝ}
    (G : (Fin (s + 3) → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ)
    (hG : ∀ π i j (x : Fin 2 → ZMod N), ‖G π i j (fun k => ((x k).val : ℤ))‖ ≤ 1)
    (herr : ∀ π i j, (𝔼 x : Fin 2 → ZMod N,
      ‖W.eval i (mixedSampledInput π (fun k => ((x k).val : ℤ))) *
          star (W.eval j (mixedSampledInput (mixedSwapSample π) (fun k => ((x k).val : ℤ)))) -
        G π i j (fun k => ((x k).val : ℤ))‖) ≤ ε)
    (π : Fin (s + 3) → Fin 2) (a b : Fin (W.outputDim ^ n)) :
    (𝔼 x : Fin 2 → ZMod N,
      ‖((W.rationalDilation ((d : ℚ)⁻¹)).tensorPower n).eval a
            (mixedSampledInput π (fun k => ((x k).val : ℤ))) *
          star (((W.rationalDilation ((d : ℚ)⁻¹)).tensorPower n).eval b
            (mixedSampledInput (mixedSwapSample π) (fun k => ((x k).val : ℤ)))) -
        (W.rationalDilation ((d : ℚ)⁻¹)).mixedTensorExchangeCorrection n
          (W.divisionMixedExchangeCorrection d G) π a b (fun k => ((x k).val : ℤ))‖) ≤
      (W.outputDim : ℝ) ^ (2 * n) * (n * ((d : ℝ) ^ 2 * (W.outputDim : ℝ) ^ 2 * ε)) := by
  have hd : (1 : ℝ) ≤ W.outputDim := by exact_mod_cast W.output_pos
  have hB : 1 ≤ (W.outputDim : ℝ) ^ 2 := by nlinarith
  have hH (π : Fin (s + 3) → Fin 2) (i j : Fin W.outputDim) (x : Fin 2 → ZMod N) :
      ‖W.divisionMixedExchangeCorrection d G π i j (fun k => ((x k).val : ℤ))‖ ≤ (W.outputDim : ℝ) ^ 2 := by
    simpa only [mul_one] using W.divisionMixedExchangeCorrection_norm d G hG π i j x
  have h := (W.rationalDilation ((d : ℚ)⁻¹)).mixedTensorExchangeCorrection_mean_error n
    (W.divisionMixedExchangeCorrection d G) hB hH
    (W.divisionMixedExchangeCorrection_mean_error d G herr) π a b
  simpa only [← pow_mul] using h

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3

open scoped BigOperators

def mixedCornerWeight {s : ℕ} (v : Fin (s + 3) → Fin 2) : ℕ := ∑ k, (v k).val

def mixedCornerSample {s : ℕ} (v : Fin (s + 3) → Fin 2) : Fin (s + 3) → Fin 2 :=
  fun k => (v k).rev

def mixedCanonicalSample {s : ℕ} (v : Fin (s + 3) → Fin 2) : Fin (s + 3) → Fin 2 :=
  fun k => if k.val < mixedCornerWeight v then 0 else 1

def mixedTailSortPermutation {s : ℕ} (v : Fin (s + 3) → Fin 2) : Equiv.Perm (Fin (s + 2)) :=
  Tuple.sort (fun j => mixedCornerSample v j.succ)

noncomputable def mixedHeadIndex {s : ℕ} (v : Fin (s + 3) → Fin 2) : Fin (s + 2) :=
  if h : ∃ j : Fin (s + 2), v j.succ = 1 then Classical.choose h else 0

noncomputable def mixedHeadPermutation {s : ℕ} (v : Fin (s + 3) → Fin 2) :
    Equiv.Perm (Fin (s + 2)) := Equiv.swap 0 (mixedHeadIndex v)

noncomputable def mixedPreExchangeSample {s : ℕ} (v : Fin (s + 3) → Fin 2) : Fin (s + 3) → Fin 2 :=
  mixedPermuteSample (mixedHeadPermutation v) (mixedCornerSample v)

noncomputable def mixedPostExchangePermutation {s : ℕ} (v : Fin (s + 3) → Fin 2) :
    Equiv.Perm (Fin (s + 2)) :=
  Tuple.sort (fun j => mixedSwapSample (mixedPreExchangeSample v) j.succ)

def mixedExchangePermutation (s : ℕ) : Equiv.Perm (Fin (s + 3)) where
  toFun := mixedExchangeCoordinate (s + 1)
  invFun := mixedExchangeCoordinate (s + 1)
  left_inv := mixedExchangeCoordinate_involutive (s + 1)
  right_inv := mixedExchangeCoordinate_involutive (s + 1)

theorem mixedPermuteSample_eq_comp {s : ℕ} (e : Equiv.Perm (Fin (s + 2)))
    (π : Fin (s + 3) → Fin 2) : mixedPermuteSample e π = π ∘ zeroFixedPermutation e := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j <;> rfl

theorem mixedCornerSample_input {s : ℕ} (v : Fin (s + 3) → Fin 2) (x : Fin 2 → ℤ) :
    mixedDiagonalCorner v x = mixedSampledInput (mixedCornerSample v) x := rfl

theorem mixedCornerSample_zeroCount {s : ℕ} (v : Fin (s + 3) → Fin 2) :
    binaryZeroCount (mixedCornerSample v) = mixedCornerWeight v := by
  rw [binaryZeroCount, Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  change (if (v i).rev = 0 then 1 else 0) = (v i).val
  have H (b : Fin 2) : (if b.rev = 0 then 1 else 0) = b.val := by
    fin_cases b <;> decide
  exact H (v i)

theorem mixedCanonicalSample_eq_sorted {s : ℕ} (v : Fin (s + 3) → Fin 2) :
    mixedCanonicalSample v = binarySorted (mixedCornerSample v) := by
  funext k
  rw [binarySorted_threshold, mixedCornerSample_zeroCount]
  rfl

theorem mixedCanonicalSample_of_first_one {s : ℕ} (v : Fin (s + 3) → Fin 2) (h0 : v 0 = 1) :
    mixedCanonicalSample v = mixedPermuteSample (mixedTailSortPermutation v) (mixedCornerSample v) := by
  rw [mixedCanonicalSample_eq_sorted, mixedPermuteSample_eq_comp]
  exact binarySorted_tail _ (by change (v 0).rev = 0; rw [h0]; rfl)

theorem mixedCorner_exists_tail_one {s : ℕ} (v : MixedNonconstantCorner s) (h0 : v.val 0 = 0) :
    ∃ j : Fin (s + 2), v.val j.succ = 1 := by
  classical
  by_contra h
  apply v.property
  funext j
  refine Fin.cases h0 (fun j => ?_) j
  exact binary_eq_zero_of_ne_one _ (fun hj => h ⟨j, hj⟩)

theorem mixedHeadIndex_one {s : ℕ} (v : MixedNonconstantCorner s) (h0 : v.val 0 = 0) :
    v.val (mixedHeadIndex v.val).succ = 1 := by
  have h := mixedCorner_exists_tail_one v h0
  simp only [mixedHeadIndex, dite_eq_left h]
  exact Classical.choose_spec h

theorem mixedPreExchangeSample_one {s : ℕ} (v : MixedNonconstantCorner s) (h0 : v.val 0 = 0) :
    mixedPreExchangeSample v.val 1 = 0 := by
  change (v.val ((Equiv.swap 0 (mixedHeadIndex v.val)) 0).succ).rev = 0
  rw [Equiv.swap_apply_left, mixedHeadIndex_one v h0]
  rfl

theorem mixedCanonicalSample_of_first_zero {s : ℕ} (v : MixedNonconstantCorner s)
    (h0 : v.val 0 = 0) :
    mixedCanonicalSample v.val = mixedPermuteSample (mixedPostExchangePermutation v.val)
      (mixedSwapSample (mixedPreExchangeSample v.val)) := by
  calc
    mixedCanonicalSample v.val = binarySorted (mixedCornerSample v.val) :=
      mixedCanonicalSample_eq_sorted _
    _ = binarySorted (mixedPreExchangeSample v.val) := by
      rw [mixedPreExchangeSample, mixedPermuteSample_eq_comp, binarySorted_comp]
    _ = binarySorted (mixedSwapSample (mixedPreExchangeSample v.val)) := by
      exact (binarySorted_comp (mixedPreExchangeSample v.val) (mixedExchangePermutation s)).symm
    _ = _ := by
      rw [mixedPermuteSample_eq_comp]
      exact binarySorted_tail _ (mixedPreExchangeSample_one v h0)

end Erdos3

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

variable {s : ℕ} {p : ℝ}
  (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (s + 2) => 1) p)

noncomputable def mixedRootExchangeCorrection
    (G : (Fin (s + 3) → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ) :=
  (W.rationalDilation (((s + 3 : ℕ) : ℚ)⁻¹)).mixedTensorExchangeCorrection ((s + 3) ^ (s + 2)) (W.divisionMixedExchangeCorrection (s + 3) G)

theorem mixedRootExchangeCorrection_norm {N : ℕ} [NeZero N]
    (G : (Fin (s + 3) → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ)
    (hG : ∀ π i j (x : Fin 2 → ZMod N), ‖G π i j (fun k => ((x k).val : ℤ))‖ ≤ 1)
    (π : Fin (s + 3) → Fin 2) (a b : Fin W.mixedIntegrationRoot.outputDim) (x : Fin 2 → ZMod N) :
    ‖W.mixedRootExchangeCorrection G π a b (fun k => ((x k).val : ℤ))‖ ≤ (W.outputDim : ℝ) ^ (2 * ((s + 3) ^ (s + 2))) := by
  have hH (π : Fin (s + 3) → Fin 2) (i j : Fin W.outputDim) (x : Fin 2 → ZMod N) :
      ‖W.divisionMixedExchangeCorrection (s + 3) G π i j (fun k => ((x k).val : ℤ))‖ ≤ (W.outputDim : ℝ) ^ 2 := by
    simpa only [mul_one] using W.divisionMixedExchangeCorrection_norm (s + 3) G hG π i j x
  simpa only [mixedRootExchangeCorrection, ← pow_mul] using
    (W.rationalDilation (((s + 3 : ℕ) : ℚ)⁻¹)).mixedTensorExchangeCorrection_norm ((s + 3) ^ (s + 2))
      (W.divisionMixedExchangeCorrection (s + 3) G) hH π a b x

theorem mixedRootExchangeCorrection_mean_error {N : ℕ} [NeZero N] {ε : ℝ}
    (G : (Fin (s + 3) → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ)
    (hG : ∀ π i j (x : Fin 2 → ZMod N), ‖G π i j (fun k => ((x k).val : ℤ))‖ ≤ 1)
    (herr : ∀ π i j, (𝔼 x : Fin 2 → ZMod N,
      ‖W.eval i (mixedSampledInput π (fun k => ((x k).val : ℤ))) *
          star (W.eval j (mixedSampledInput (mixedSwapSample π) (fun k => ((x k).val : ℤ)))) -
        G π i j (fun k => ((x k).val : ℤ))‖) ≤ ε)
    (π : Fin (s + 3) → Fin 2) (a b : Fin W.mixedIntegrationRoot.outputDim) :
    (𝔼 x : Fin 2 → ZMod N,
      ‖W.mixedIntegrationRoot.eval a (mixedSampledInput π (fun k => ((x k).val : ℤ))) *
          star (W.mixedIntegrationRoot.eval b
            (mixedSampledInput (mixedSwapSample π) (fun k => ((x k).val : ℤ)))) -
        W.mixedRootExchangeCorrection G π a b (fun k => ((x k).val : ℤ))‖) ≤
      (W.outputDim : ℝ) ^ (2 * ((s + 3) ^ (s + 2))) *
        ((((s + 3) ^ (s + 2) : ℕ) : ℝ) *
          (((s + 3 : ℕ) : ℝ) ^ 2 * (W.outputDim : ℝ) ^ 2 * ε)) := by
  exact W.dilationTensorMixedExchangeCorrection_mean_error
    (s + 3) ((s + 3) ^ (s + 2)) G hG herr π a b

theorem exists_mixedRootExchangeCorrection_expansion (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (s + 2) => 1) p), 0 ≤ q →
      ∀ G : (Fin (s + 3) → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ,
      (∀ π i j, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) (s + 2) q (G π i j))) →
      ∀ π a b, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) (s + 2) ((p + q + C) ^ C)
        (W.mixedRootExchangeCorrection G π a b)) := by
  obtain ⟨A, _, hdivision⟩ := exists_divisionMixedExchangeCorrection_expansion s (s + 3)
  obtain ⟨B, _, htensor⟩ := exists_mixedTensorExchangeCorrection_expansion s ((s + 3) ^ (s + 2))
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (((X + Polynomial.C A) ^ A + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro p q W hq G hG π a b
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  obtain ⟨E⟩ := htensor (W.rationalDilation (((s + 3 : ℕ) : ℚ)⁻¹)) (by positivity : 0 ≤ (p + q + A) ^ A)
    (W.divisionMixedExchangeCorrection (s + 3) G) (hdivision W hq G hG) π a b
  have hcost : ((p + q + A) ^ A + B) ^ B ≤ (p + q + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget (p + q) (add_nonneg hp hq)
  exact ⟨E.mono hcost⟩

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3

def mixedCornerCount (s : ℕ) : ℕ := 2 ^ (s + 3) - 1

theorem mixedNonconstantCorner_card_eq (s : ℕ) :
    Fintype.card (MixedNonconstantCorner s) = mixedCornerCount s := mixedNonconstantCorner_card s

namespace NativeMultidegreeNilcharacter

open scoped BigOperators

variable {s : ℕ} {p : ℝ} (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (s + 2) => 1) p)

noncomputable def mixedRawCornerFactor (a b : MixedNonconstantCorner s → Fin W.outputDim)
    (v : MixedNonconstantCorner s) (x : Fin 2 → ℤ) : ℂ :=
  W.eval (a v) (mixedDiagonalCorner v.val x) *
    star (W.eval (b v) (mixedSampledInput (mixedCanonicalSample v.val) x))

theorem mixedRawCornerFactor_norm (a b : MixedNonconstantCorner s → Fin W.outputDim)
    (v : MixedNonconstantCorner s) (x : Fin 2 → ℤ) : ‖W.mixedRawCornerFactor a b v x‖ ≤ 1 := by
  rw [mixedRawCornerFactor, norm_mul, norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) (W.norm_eval _ _)).trans (W.norm_eval _ _)

noncomputable def mixedCornerExchangeFactor
    (G : (Fin (s + 3) → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ)
    (a b : MixedNonconstantCorner s → Fin W.outputDim)
    (v : MixedNonconstantCorner s) (x : Fin 2 → ℤ) : ℂ :=
  if v.val 0 = 1 then W.mixedRawCornerFactor a b v x else
    complexCrossContraction
      (W.eval (a v) (mixedDiagonalCorner v.val x))
      (W.eval (b v) (mixedSampledInput (mixedCanonicalSample v.val) x))
      (fun i => W.eval i (mixedSampledInput (mixedPreExchangeSample v.val) x))
      (fun j => W.eval j (mixedSampledInput (mixedSwapSample (mixedPreExchangeSample v.val)) x))
      (fun i j => G (mixedPreExchangeSample v.val) i j x)

theorem mixedCornerExchangeFactor_norm {N : ℕ} [NeZero N] {B : ℝ}
    (G : (Fin (s + 3) → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ)
    (hB : 1 ≤ B)
    (hG : ∀ π i j (x : Fin 2 → ZMod N), ‖G π i j (fun k => ((x k).val : ℤ))‖ ≤ B)
    (a b : MixedNonconstantCorner s → Fin W.outputDim) (v : MixedNonconstantCorner s)
    (x : Fin 2 → ZMod N) :
    ‖W.mixedCornerExchangeFactor G a b v (fun k => ((x k).val : ℤ))‖ ≤
      (W.outputDim : ℝ) ^ 2 * B := by
  have hd : (1 : ℝ) ≤ W.outputDim := by exact_mod_cast W.output_pos
  have hd2 : (1 : ℝ) ≤ (W.outputDim : ℝ) ^ 2 := by nlinarith
  have hQ : 1 ≤ (W.outputDim : ℝ) ^ 2 * B :=
    hB.trans (le_mul_of_one_le_left (zero_le_one.trans hB) hd2)
  by_cases hv : v.val 0 = 1
  · rw [mixedCornerExchangeFactor, ite_eq_left hv]
    exact (W.mixedRawCornerFactor_norm a b v _).trans hQ
  · rw [mixedCornerExchangeFactor, ite_eq_right hv]
    have h := norm_complexCrossContraction_le_card
      (W.eval (a v) (mixedDiagonalCorner v.val (fun k => ((x k).val : ℤ))))
      (W.eval (b v) (mixedSampledInput (mixedCanonicalSample v.val) (fun k => ((x k).val : ℤ))))
      (fun i => W.eval i (mixedSampledInput (mixedPreExchangeSample v.val) (fun k => ((x k).val : ℤ))))
      (fun j => W.eval j (mixedSampledInput (mixedSwapSample (mixedPreExchangeSample v.val))
        (fun k => ((x k).val : ℤ))))
      (fun i j => G (mixedPreExchangeSample v.val) i j (fun k => ((x k).val : ℤ)))
      (W.norm_eval _ _) (W.norm_eval _ _) (fun _ => W.norm_eval _ _) (fun _ => W.norm_eval _ _)
      (fun i j => hG _ i j x)
    convert h using 1; first | rfl | simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, pow_two]

theorem mixedCornerExchangeFactor_mean_error {N : ℕ} [NeZero N] {ε : ℝ}
    (G : (Fin (s + 3) → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ)
    (hε : 0 ≤ ε)
    (herr : ∀ π i j, (𝔼 x : Fin 2 → ZMod N,
      ‖W.eval i (mixedSampledInput π (fun k => ((x k).val : ℤ))) *
          star (W.eval j (mixedSampledInput (mixedSwapSample π) (fun k => ((x k).val : ℤ)))) -
        G π i j (fun k => ((x k).val : ℤ))‖) ≤ ε)
    (a b : MixedNonconstantCorner s → Fin W.outputDim) (v : MixedNonconstantCorner s) :
    (𝔼 x : Fin 2 → ZMod N,
      ‖W.mixedRawCornerFactor a b v (fun k => ((x k).val : ℤ)) -
        W.mixedCornerExchangeFactor G a b v (fun k => ((x k).val : ℤ))‖) ≤
      (W.outputDim : ℝ) ^ 2 * ε := by
  by_cases hv : v.val 0 = 1
  · simpa [mixedCornerExchangeFactor, hv] using mul_nonneg (sq_nonneg (W.outputDim : ℝ)) hε
  · simp only [mixedCornerExchangeFactor, ite_eq_right hv, mixedRawCornerFactor]
    have h := mean_complexCrossContraction_error_le_card
      (fun x : Fin 2 → ZMod N => W.eval (a v) (mixedDiagonalCorner v.val (fun k => ((x k).val : ℤ))))
      (fun x => W.eval (b v) (mixedSampledInput (mixedCanonicalSample v.val) (fun k => ((x k).val : ℤ))))
      (fun i x => W.eval i (mixedSampledInput (mixedPreExchangeSample v.val) (fun k => ((x k).val : ℤ))))
      (fun j x => W.eval j (mixedSampledInput (mixedSwapSample (mixedPreExchangeSample v.val))
        (fun k => ((x k).val : ℤ))))
      (fun i j x => G (mixedPreExchangeSample v.val) i j (fun k => ((x k).val : ℤ)))
      (fun _ => W.norm_eval _ _) (fun _ => W.norm_eval _ _)
      (fun _ => W.unit_eval _) (fun _ => W.unit_eval _)
      (fun _ _ => W.norm_eval _ _) (fun _ _ => W.norm_eval _ _) (herr (mixedPreExchangeSample v.val))
    convert h using 1; first | rfl | simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, pow_two]

end NativeMultidegreeNilcharacter
end Erdos3

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

variable {s : ℕ} {p : ℝ} (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (s + 2) => 1) p)

noncomputable def mixedCanonicalTensor (a : MixedNonconstantCorner s → Fin W.outputDim)
    (x : Fin 2 → ℤ) : ℂ :=
  star (∏ v, W.eval (a v) (mixedSampledInput (mixedCanonicalSample v.val) x))

theorem mixedCanonicalTensor_norm (a : MixedNonconstantCorner s → Fin W.outputDim)
    (x : Fin 2 → ℤ) : ‖W.mixedCanonicalTensor a x‖ ≤ 1 := by
  rw [mixedCanonicalTensor, norm_star, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => W.norm_eval _ _)

theorem mixedCanonicalTensor_unit (x : Fin 2 → ℤ) :
    ∑ a : MixedNonconstantCorner s → Fin W.outputDim, ‖W.mixedCanonicalTensor a x‖ ^ 2 = 1 := by
  simp only [mixedCanonicalTensor, norm_star, norm_prod, ← Finset.prod_pow]
  calc
    _ = ∏ v : MixedNonconstantCorner s, ∑ a : Fin W.outputDim,
        ‖W.eval a (mixedSampledInput (mixedCanonicalSample v.val) x)‖ ^ 2 := (Fintype.prod_sum _).symm
    _ = 1 := by simp only [W.unit_eval, Finset.prod_const_one]

theorem mixedNonconstantTensor_cross_symmetric
    (a b : MixedNonconstantCorner s → Fin W.outputDim) (x : Fin 2 → ℤ) :
    W.mixedNonconstantTensor a x * star (W.mixedCanonicalTensor b x) =
      star (∏ v, W.mixedRawCornerFactor a b v x) := by
  simp only [mixedNonconstantTensor, mixedCanonicalTensor, mixedRawCornerFactor,
    Finset.prod_mul_distrib, star_prod, star_mul, star_star]
  ring

noncomputable def mixedCornerExchangeProduct
    (G : (Fin (s + 3) → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ)
    (a b : MixedNonconstantCorner s → Fin W.outputDim) (x : Fin 2 → ℤ) : ℂ :=
  star (∏ v, W.mixedCornerExchangeFactor G a b v x)

theorem mixedCornerExchangeProduct_norm {N : ℕ} [NeZero N] {B : ℝ}
    (G : (Fin (s + 3) → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ)
    (hB : 1 ≤ B)
    (hG : ∀ π i j (x : Fin 2 → ZMod N), ‖G π i j (fun k => ((x k).val : ℤ))‖ ≤ B)
    (a b : MixedNonconstantCorner s → Fin W.outputDim) (x : Fin 2 → ZMod N) :
    ‖W.mixedCornerExchangeProduct G a b (fun k => ((x k).val : ℤ))‖ ≤
      ((W.outputDim : ℝ) ^ 2 * B) ^ (mixedCornerCount s) := by
  rw [mixedCornerExchangeProduct, norm_star, norm_prod]
  calc
    _ ≤ ∏ _ : MixedNonconstantCorner s, (W.outputDim : ℝ) ^ 2 * B :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun v _ => W.mixedCornerExchangeFactor_norm G hB hG a b v x)
    _ = _ := by simp only [Finset.prod_const, Finset.card_univ, mixedNonconstantCorner_card_eq]

theorem mixedCornerExchangeProduct_mean_error {N : ℕ} [NeZero N] {B ε : ℝ}
    (G : (Fin (s + 3) → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ)
    (hB : 1 ≤ B) (hε : 0 ≤ ε)
    (hG : ∀ π i j (x : Fin 2 → ZMod N), ‖G π i j (fun k => ((x k).val : ℤ))‖ ≤ B)
    (herr : ∀ π i j, (𝔼 x : Fin 2 → ZMod N,
      ‖W.eval i (mixedSampledInput π (fun k => ((x k).val : ℤ))) *
          star (W.eval j (mixedSampledInput (mixedSwapSample π) (fun k => ((x k).val : ℤ)))) -
        G π i j (fun k => ((x k).val : ℤ))‖) ≤ ε)
    (a b : MixedNonconstantCorner s → Fin W.outputDim) :
    (𝔼 x : Fin 2 → ZMod N,
      ‖W.mixedNonconstantTensor a (fun k => ((x k).val : ℤ)) *
          star (W.mixedCanonicalTensor b (fun k => ((x k).val : ℤ))) -
        W.mixedCornerExchangeProduct G a b (fun k => ((x k).val : ℤ))‖) ≤
      ((W.outputDim : ℝ) ^ 2 * B) ^ (mixedCornerCount s) * ((mixedCornerCount s) * ((W.outputDim : ℝ) ^ 2 * ε)) := by
  have hd : (1 : ℝ) ≤ W.outputDim := by exact_mod_cast W.output_pos
  have hd2 : (1 : ℝ) ≤ (W.outputDim : ℝ) ^ 2 := by nlinarith
  have hQ : 1 ≤ (W.outputDim : ℝ) ^ 2 * B :=
    hB.trans (le_mul_of_one_le_left (zero_le_one.trans hB) hd2)
  have h := mean_prod_error_le
    (fun v (x : Fin 2 → ZMod N) => W.mixedRawCornerFactor a b v (fun k => ((x k).val : ℤ)))
    (fun v (x : Fin 2 → ZMod N) => W.mixedCornerExchangeFactor G a b v (fun k => ((x k).val : ℤ))) hQ
    (fun v x => (W.mixedRawCornerFactor_norm a b v _).trans hQ)
    (fun v x => W.mixedCornerExchangeFactor_norm G hB hG a b v x)
    (fun v => W.mixedCornerExchangeFactor_mean_error G hε herr a b v)
  simpa only [W.mixedNonconstantTensor_cross_symmetric, mixedCornerExchangeProduct,
    ← star_sub, norm_star, mixedNonconstantCorner_card_eq] using h

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

theorem exists_mixed_corner_exchange_expansion (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q r : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (s + 2) => 1) p)
      (G : (Fin (s + 3) → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ),
      0 ≤ q → 0 ≤ r →
      (∀ π i j, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) (s + 2) q (G π i j))) →
      (∀ (e : Equiv.Perm (Fin (s + 2))) (π : Fin (s + 3) → Fin 2), NativeIntegerVectorEquivalence (s + 2) r
        (fun i (x : Fin 2 → ℤ) => W.eval i (mixedSampledInput π x))
        (fun i x => W.eval i (mixedSampledInput (mixedPermuteSample e π) x))) →
      ∀ a b v, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) (s + 2) ((q + r + C) ^ C)
        (W.mixedCornerExchangeFactor G a b v)) := by
  obtain ⟨A, _, hcontract⟩ := exists_native_cross_contraction
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (X + (X + Polynomial.C A) ^ A)
  refine ⟨C, hC, ?_⟩
  intro p q r W G hq hr hG hperm a b v
  let t := q + r
  have ht : 0 ≤ t := add_nonneg hq hr
  have hqt : q ≤ t := by dsimp [t]; linarith
  have hrt : r ≤ t := by dsimp [t]; linarith
  have hsum : t + (t + A) ^ A ≤ (q + r + C) ^ C := by
    simpa [X, t, Polynomial.eval₂_pow] using hbudget (q + r) (add_nonneg hq hr)
  have htC : t ≤ (q + r + C) ^ C := (le_add_of_nonneg_right (by positivity)).trans hsum
  have hAC : (t + A) ^ A ≤ (q + r + C) ^ C := (le_add_of_nonneg_left ht).trans hsum
  by_cases hv : v.val 0 = 1
  · have hcanon := mixedCanonicalSample_of_first_one v.val hv
    obtain ⟨F⟩ := ((hperm (mixedTailSortPermutation v.val)
      (mixedCornerSample v.val)).mono hrt).expansion (a v) (b v)
    have heq : (fun x => W.eval (a v) (mixedSampledInput (mixedCornerSample v.val) x) *
        star (W.eval (b v) (mixedSampledInput
          (mixedPermuteSample (mixedTailSortPermutation v.val)
            (mixedCornerSample v.val)) x))) = W.mixedCornerExchangeFactor G a b v := by
      funext x
      simp only [mixedCornerExchangeFactor, ite_eq_left hv, mixedRawCornerFactor,
        mixedCornerSample_input, hcanon]
    exact ⟨heq ▸ F.mono htC⟩
  · have hv0 := binary_eq_zero_of_ne_one (v.val 0) hv
    have hcanon := mixedCanonicalSample_of_first_zero v hv0
    have Eleft : NativeIntegerVectorEquivalence (s + 2) t
        (fun i (x : Fin 2 → ℤ) => W.eval i (mixedDiagonalCorner v.val x))
        (fun i x => W.eval i (mixedSampledInput (mixedPreExchangeSample v.val) x)) := by
      simpa only [mixedCornerSample_input, mixedPreExchangeSample] using
        (hperm (mixedHeadPermutation v.val) (mixedCornerSample v.val)).mono hrt
    have Eright : NativeIntegerVectorEquivalence (s + 2) t
        (fun i (x : Fin 2 → ℤ) => W.eval i (mixedSampledInput (mixedCanonicalSample v.val) x))
        (fun i x => W.eval i (mixedSampledInput (mixedSwapSample (mixedPreExchangeSample v.val)) x)) := by
      rw [hcanon]
      exact ((hperm (mixedPostExchangePermutation v.val)
        (mixedSwapSample (mixedPreExchangeSample v.val))).mono hrt).symm
    have H := hcontract (fun i j x => G (mixedPreExchangeSample v.val) i j x) ht Eleft Eright
      (fun i j => ⟨(Classical.choice (hG _ i j)).mono hqt⟩) (a v) (b v)
    have heq : (fun x => complexCrossContraction
        (W.eval (a v) (mixedDiagonalCorner v.val x))
        (W.eval (b v) (mixedSampledInput (mixedCanonicalSample v.val) x))
        (fun i => W.eval i (mixedSampledInput (mixedPreExchangeSample v.val) x))
        (fun j => W.eval j (mixedSampledInput (mixedSwapSample (mixedPreExchangeSample v.val)) x))
        (fun i j => G (mixedPreExchangeSample v.val) i j x)) = W.mixedCornerExchangeFactor G a b v := by
      funext x
      simp only [mixedCornerExchangeFactor, ite_eq_right hv]
    exact ⟨heq ▸ (Classical.choice H).mono hAC⟩

theorem exists_mixed_corner_product_expansion (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q r : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (s + 2) => 1) p)
      (G : (Fin (s + 3) → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ),
      0 ≤ q → 0 ≤ r →
      (∀ π i j, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) (s + 2) q (G π i j))) →
      (∀ (e : Equiv.Perm (Fin (s + 2))) (π : Fin (s + 3) → Fin 2), NativeIntegerVectorEquivalence (s + 2) r
        (fun i (x : Fin 2 → ℤ) => W.eval i (mixedSampledInput π x))
        (fun i x => W.eval i (mixedSampledInput (mixedPermuteSample e π) x))) →
      ∀ a b, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) (s + 2) ((q + r + C) ^ C)
        (W.mixedCornerExchangeProduct G a b)) := by
  obtain ⟨A, _, hfactor⟩ := exists_mixed_corner_exchange_expansion s
  obtain ⟨B, _, hprod⟩ := NativeIntegerExpansion.exists_fin_prod_budget (mixedCornerCount s)
  let X : Polynomial ℕ := Polynomial.X
  let T := (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((T + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro p q r W G hq hr hG hperm a b
  let e : Fin (mixedCornerCount s) ≃ MixedNonconstantCorner s := (Fintype.equivFinOfCardEq (mixedNonconstantCorner_card_eq s)).symm
  obtain ⟨F⟩ := hprod (fun k => W.mixedCornerExchangeFactor G a b (e k))
    (by positivity : 0 ≤ (q + r + A) ^ A)
    (fun k => hfactor W G hq hr hG hperm a b (e k))
  have hcost : ((q + r + A) ^ A + B) ^ B ≤ (q + r + C) ^ C := by
    simpa [X, T, Polynomial.eval₂_pow] using hbudget (q + r) (add_nonneg hq hr)
  have heq : (fun x => star (∏ k : Fin (mixedCornerCount s), W.mixedCornerExchangeFactor G a b (e k) x)) =
      W.mixedCornerExchangeProduct G a b := by
    funext x
    exact congrArg star (e.prod_comp (fun v => W.mixedCornerExchangeFactor G a b v x))
  exact ⟨heq ▸ F.conjugate.mono hcost⟩

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

variable {s : ℕ} {p : ℝ} (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (s + 2) => 1) p)

noncomputable def mixedPermutedDiagonalCorrection
    (G : (Fin (s + 3) → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ)
    (a : Fin W.outputDim × Fin W.outputDim) (b : MixedNonconstantCorner s → Fin W.outputDim)
    (x : Fin 2 → ℤ) : ℂ :=
  ∑ c : MixedNonconstantCorner s → Fin W.outputDim,
    (W.mixedDiagonalDerivative a x * star (W.mixedNonconstantTensor c x)) *
      W.mixedCornerExchangeProduct G c b x

theorem mixedPermutedDiagonalCorrection_norm {N : ℕ} [NeZero N] {B : ℝ}
    (G : (Fin (s + 3) → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ) (hB : 1 ≤ B)
    (hG : ∀ π a b (x : Fin 2 → ZMod N), ‖G π a b (fun z => ((x z).val : ℤ))‖ ≤ B)
    (a : Fin W.outputDim × Fin W.outputDim) (b : MixedNonconstantCorner s → Fin W.outputDim)
    (x : Fin 2 → ZMod N) :
    ‖W.mixedPermutedDiagonalCorrection G a b (fun z => ((x z).val : ℤ))‖ ≤
      (W.outputDim : ℝ) ^ (mixedCornerCount s) * ((W.outputDim : ℝ) ^ 2 * B) ^ (mixedCornerCount s) := by
  unfold mixedPermutedDiagonalCorrection
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : MixedNonconstantCorner s → Fin W.outputDim, ((W.outputDim : ℝ) ^ 2 * B) ^ (mixedCornerCount s) := by
      apply Finset.sum_le_sum
      intro c _
      rw [norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) ?_).trans
        (W.mixedCornerExchangeProduct_norm G hB hG c b x)
      rw [norm_mul, norm_star]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (W.mixedDiagonalDerivative_norm _ _)).trans (W.mixedNonconstantTensor_norm _ _)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        mixedNonconstantCorner_card_eq, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]

theorem mixedPermutedDiagonalCorrection_mean_error {N : ℕ} [NeZero N] {B ε : ℝ}
    (G : (Fin (s + 3) → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ) (hB : 1 ≤ B)
    (hG : ∀ π a b (x : Fin 2 → ZMod N), ‖G π a b (fun z => ((x z).val : ℤ))‖ ≤ B)
    (hε : 0 ≤ ε)
    (herr : ∀ π i j, (𝔼 x : Fin 2 → ZMod N,
      ‖W.eval i (mixedSampledInput π (fun k => ((x k).val : ℤ))) *
          star (W.eval j (mixedSampledInput (mixedSwapSample π) (fun k => ((x k).val : ℤ)))) -
        G π i j (fun k => ((x k).val : ℤ))‖) ≤ ε)
    (a : Fin W.outputDim × Fin W.outputDim) (b : MixedNonconstantCorner s → Fin W.outputDim) :
    (𝔼 x : Fin 2 → ZMod N,
      ‖W.mixedDiagonalDerivative a (fun z => ((x z).val : ℤ)) *
          star (W.mixedCanonicalTensor b (fun z => ((x z).val : ℤ))) -
        W.mixedPermutedDiagonalCorrection G a b (fun z => ((x z).val : ℤ))‖) ≤
      (W.outputDim : ℝ) ^ (mixedCornerCount s) * (((W.outputDim : ℝ) ^ 2 * B) ^ (mixedCornerCount s) * ((mixedCornerCount s) * ((W.outputDim : ℝ) ^ 2 * ε))) := by
  have hid (x : Fin 2 → ℤ) :
      W.mixedDiagonalDerivative a x * star (W.mixedCanonicalTensor b x) =
        ∑ c : MixedNonconstantCorner s → Fin W.outputDim,
          (W.mixedDiagonalDerivative a x * star (W.mixedNonconstantTensor c x)) *
            (W.mixedNonconstantTensor c x * star (W.mixedCanonicalTensor b x)) := by
    calc
      _ = ∑ c, ((W.mixedDiagonalDerivative a x * star (W.mixedCanonicalTensor b x)) *
          star (W.mixedNonconstantTensor c x)) * W.mixedNonconstantTensor c x :=
        complex_unit_vector_resolution _ (W.mixedNonconstantTensor_unit x) _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro c _
        ring
  have hpoint (x : Fin 2 → ZMod N) :
      ‖W.mixedDiagonalDerivative a (fun z => ((x z).val : ℤ)) *
          star (W.mixedCanonicalTensor b (fun z => ((x z).val : ℤ))) -
        W.mixedPermutedDiagonalCorrection G a b (fun z => ((x z).val : ℤ))‖ ≤
      ∑ c : MixedNonconstantCorner s → Fin W.outputDim,
        ‖W.mixedNonconstantTensor c (fun z => ((x z).val : ℤ)) *
            star (W.mixedCanonicalTensor b (fun z => ((x z).val : ℤ))) -
          W.mixedCornerExchangeProduct G c b (fun z => ((x z).val : ℤ))‖ := by
    rw [hid, mixedPermutedDiagonalCorrection, ← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro c _
    rw [← mul_sub, norm_mul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (W.mixedDiagonalDerivative_norm _ _)).trans (W.mixedNonconstantTensor_norm _ _)
  calc
    _ ≤ 𝔼 x : Fin 2 → ZMod N, ∑ c : MixedNonconstantCorner s → Fin W.outputDim,
        ‖W.mixedNonconstantTensor c (fun z => ((x z).val : ℤ)) *
            star (W.mixedCanonicalTensor b (fun z => ((x z).val : ℤ))) -
          W.mixedCornerExchangeProduct G c b (fun z => ((x z).val : ℤ))‖ :=
      Finset.expect_le_expect (fun x _ => hpoint x)
    _ = ∑ c : MixedNonconstantCorner s → Fin W.outputDim, 𝔼 x : Fin 2 → ZMod N,
        ‖W.mixedNonconstantTensor c (fun z => ((x z).val : ℤ)) *
            star (W.mixedCanonicalTensor b (fun z => ((x z).val : ℤ))) -
          W.mixedCornerExchangeProduct G c b (fun z => ((x z).val : ℤ))‖ :=
      Finset.expect_sum_comm _ _ _
    _ ≤ ∑ _ : MixedNonconstantCorner s → Fin W.outputDim,
        ((W.outputDim : ℝ) ^ 2 * B) ^ (mixedCornerCount s) * ((mixedCornerCount s) * ((W.outputDim : ℝ) ^ 2 * ε)) :=
      Finset.sum_le_sum (fun c _ => W.mixedCornerExchangeProduct_mean_error G hB hε hG herr c b)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        mixedNonconstantCorner_card_eq, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]

theorem exists_mixed_permuted_diagonal_expansion (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q r : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (s + 2) => 1) p)
      (G : (Fin (s + 3) → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ), 0 ≤ q → 0 ≤ r →
      (∀ π i j, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) (s + 2) q (G π i j))) →
      (∀ (e : Equiv.Perm (Fin (s + 2))) (π : Fin (s + 3) → Fin 2), NativeIntegerVectorEquivalence (s + 2) r
        (fun i (x : Fin 2 → ℤ) => W.eval i (mixedSampledInput π x))
        (fun i x => W.eval i (mixedSampledInput (mixedPermuteSample e π) x))) →
      ∀ a b, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) (s + 2) ((p + q + r + C) ^ C)
        (W.mixedPermutedDiagonalCorrection G a b)) := by
  obtain ⟨A, _, hderivative⟩ := exists_mixed_diagonal_derivative_equivalence s
  obtain ⟨B, _, hseven⟩ := exists_mixed_corner_product_expansion s
  obtain ⟨D, _, hmul⟩ := NativeIntegerExpansion.exists_mul_budget
  let X : Polynomial ℕ := Polynomial.X
  let T := (X + Polynomial.C A) ^ A + (X + Polynomial.C B) ^ B
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((T + Polynomial.C D) ^ D + Polynomial.C (mixedCornerCount s) * X)
  refine ⟨C, hC, ?_⟩
  intro p q r W G hq hr hG hperm a b
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  let t := (p + q + r + A) ^ A + (p + q + r + B) ^ B
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hAt : (p + A) ^ A ≤ t := by
    apply le_trans _ (le_add_of_nonneg_right (by positivity))
    exact pow_le_pow_left₀ (by positivity) (by linarith) A
  have hBt : (q + r + B) ^ B ≤ t := by
    apply le_trans _ (le_add_of_nonneg_left (by positivity))
    apply pow_le_pow_left₀ (by positivity)
    linarith
  have hterm (c : MixedNonconstantCorner s → Fin W.outputDim) :
      Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) (s + 2) ((t + D) ^ D)
        (fun x => (W.mixedDiagonalDerivative a x * star (W.mixedNonconstantTensor c x)) *
          W.mixedCornerExchangeProduct G c b x)) := by
    exact hmul ht (Classical.choice (((hderivative W).mono hAt).expansion a c))
      ((Classical.choice (hseven W G hq hr hG hperm c b)).mono hBt)
  have hdim : (Fintype.card (MixedNonconstantCorner s → Fin W.outputDim) : ℝ) ≤ Real.exp ((mixedCornerCount s) * p) := by
    simp only [Fintype.card_fun, mixedNonconstantCorner_card_eq, Fintype.card_fin, Nat.cast_pow]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) W.output_bound (mixedCornerCount s)).trans_eq
      (Real.exp_nat_mul p (mixedCornerCount s)).symm
  have hcoeff : (∑ _ : MixedNonconstantCorner s → Fin W.outputDim, ‖(1 : ℂ)‖) ≤ Real.exp ((mixedCornerCount s) * p) := by
    simpa using hdim
  have H := NativeIntegerExpansion.weightedSum (fun c => Classical.choice (hterm c))
    (fun _ => 1) (by positivity : 0 ≤ (mixedCornerCount s) * p) hdim hcoeff
  have hcost : (t + D) ^ D + (mixedCornerCount s) * p ≤ (p + q + r + C) ^ C := by
    have hb : (t + D) ^ D + (mixedCornerCount s) * (p + q + r) ≤ (p + q + r + C) ^ C := by
      simpa [X, T, t, Polynomial.eval₂_pow] using hbudget (p + q + r) (by positivity)
    have hmono : (mixedCornerCount s : ℝ) * p ≤ (mixedCornerCount s : ℝ) * (p + q + r) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith
  refine ⟨?_⟩
  change NativeIntegerExpansion (fun _ : Fin 2 => 1) (s + 2) ((p + q + r + C) ^ C)
    (fun x => ∑ c : MixedNonconstantCorner s → Fin W.outputDim,
      (W.mixedDiagonalDerivative a x * star (W.mixedNonconstantTensor c x)) *
        W.mixedCornerExchangeProduct G c b x)
  simpa only [one_mul] using H.mono hcost

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

variable {s : ℕ} {p : ℝ}
  (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (s + 2) => 1) p)

noncomputable def mixedRootCornerCorrection
    (G : (Fin (s + 3) → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ) :=
  W.mixedIntegrationRoot.mixedPermutedDiagonalCorrection (W.mixedRootExchangeCorrection G)

theorem mixedRootCornerCorrection_norm {N : ℕ} [NeZero N]
    (G : (Fin (s + 3) → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ)
    (hG : ∀ π i j (x : Fin 2 → ZMod N), ‖G π i j (fun k => ((x k).val : ℤ))‖ ≤ 1)
    (a : Fin W.mixedIntegrationRoot.outputDim × Fin W.mixedIntegrationRoot.outputDim)
    (b : MixedNonconstantCorner s → Fin W.mixedIntegrationRoot.outputDim) (x : Fin 2 → ZMod N) :
    ‖W.mixedRootCornerCorrection G a b (fun k => ((x k).val : ℤ))‖ ≤
      (W.mixedIntegrationRoot.outputDim : ℝ) ^ mixedCornerCount s *
        ((W.mixedIntegrationRoot.outputDim : ℝ) ^ 2 *
          (W.outputDim : ℝ) ^ (2 * ((s + 3) ^ (s + 2)))) ^ mixedCornerCount s := by
  have hd : (1 : ℝ) ≤ W.outputDim := by exact_mod_cast W.output_pos
  have hB : 1 ≤ (W.outputDim : ℝ) ^ (2 * ((s + 3) ^ (s + 2))) := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hd (2 * ((s + 3) ^ (s + 2)))
  exact W.mixedIntegrationRoot.mixedPermutedDiagonalCorrection_norm
    (W.mixedRootExchangeCorrection G) hB (W.mixedRootExchangeCorrection_norm G hG) a b x

theorem mixedRootCornerCorrection_mean_error {N : ℕ} [NeZero N] {ε : ℝ}
    (G : (Fin (s + 3) → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ)
    (hε : 0 ≤ ε)
    (hG : ∀ π i j (x : Fin 2 → ZMod N), ‖G π i j (fun k => ((x k).val : ℤ))‖ ≤ 1)
    (herr : ∀ π i j, (𝔼 x : Fin 2 → ZMod N,
      ‖W.eval i (mixedSampledInput π (fun k => ((x k).val : ℤ))) *
          star (W.eval j (mixedSampledInput (mixedSwapSample π) (fun k => ((x k).val : ℤ)))) -
        G π i j (fun k => ((x k).val : ℤ))‖) ≤ ε)
    (a : Fin W.mixedIntegrationRoot.outputDim × Fin W.mixedIntegrationRoot.outputDim)
    (b : MixedNonconstantCorner s → Fin W.mixedIntegrationRoot.outputDim) :
    (𝔼 x : Fin 2 → ZMod N,
      ‖W.mixedIntegrationRoot.mixedDiagonalDerivative a (fun k => ((x k).val : ℤ)) *
          star (W.mixedIntegrationRoot.mixedCanonicalTensor b (fun k => ((x k).val : ℤ))) -
        W.mixedRootCornerCorrection G a b (fun k => ((x k).val : ℤ))‖) ≤
      (W.mixedIntegrationRoot.outputDim : ℝ) ^ mixedCornerCount s *
        (((W.mixedIntegrationRoot.outputDim : ℝ) ^ 2 *
            (W.outputDim : ℝ) ^ (2 * ((s + 3) ^ (s + 2)))) ^ mixedCornerCount s *
          ((mixedCornerCount s : ℝ) * ((W.mixedIntegrationRoot.outputDim : ℝ) ^ 2 *
            ((W.outputDim : ℝ) ^ (2 * ((s + 3) ^ (s + 2))) *
              ((((s + 3) ^ (s + 2) : ℕ) : ℝ) *
                (((s + 3 : ℕ) : ℝ) ^ 2 * (W.outputDim : ℝ) ^ 2 * ε)))))) := by
  have hd : (1 : ℝ) ≤ W.outputDim := by exact_mod_cast W.output_pos
  have hB : 1 ≤ (W.outputDim : ℝ) ^ (2 * ((s + 3) ^ (s + 2))) := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hd (2 * ((s + 3) ^ (s + 2)))
  exact W.mixedIntegrationRoot.mixedPermutedDiagonalCorrection_mean_error
    (W.mixedRootExchangeCorrection G) hB (W.mixedRootExchangeCorrection_norm G hG)
    (by positivity) (W.mixedRootExchangeCorrection_mean_error G hG herr) a b

theorem exists_mixedRootCornerCorrection_expansion (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (s + 2) => 1) p), 0 ≤ q →
      (∀ (a : ReplicatedPermutation (mixedCorrelationDegree (s + 2))) i x,
        W.eval i (fun j => x ((replicatedPermutation (mixedCorrelationDegree (s + 2)) a).symm j)) = W.eval i x) →
      ∀ G : (Fin (s + 3) → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ,
      (∀ π i j, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) (s + 2) q (G π i j))) →
      ∀ a b, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) (s + 2) ((p + q + C) ^ C)
        (W.mixedRootCornerCorrection G a b)) := by
  obtain ⟨A, _, hroot⟩ := exists_mixedRootExchangeCorrection_expansion s
  obtain ⟨B, _, hperm⟩ := exists_mixed_root_last_slots_equivalence s
  obtain ⟨D, _, hdiagonal⟩ := exists_mixed_permuted_diagonal_expansion s
  let n := (s + 3) ^ (s + 2)
  let X : Polynomial ℕ := Polynomial.X
  let T := Polynomial.C (n + 1) * (X + 1) + (X + Polynomial.C A) ^ A + (X + Polynomial.C B) ^ B
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((T + Polynomial.C D) ^ D)
  refine ⟨C, hC, ?_⟩
  intro p q W hq hsymm G hG a b
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  obtain ⟨E⟩ := hdiagonal W.mixedIntegrationRoot (W.mixedRootExchangeCorrection G)
    (by positivity : 0 ≤ (p + q + A) ^ A) (by positivity : 0 ≤ (p + B) ^ B)
    (hroot W hq G hG) (hperm W hsymm) a b
  have hcost : (tensorPowerBudget n p + (p + q + A) ^ A + (p + B) ^ B + D) ^ D ≤
      (p + q + C) ^ C := by
    have hmono : (p + B) ^ B ≤ (p + q + B) ^ B :=
      pow_le_pow_left₀ (by positivity) (by linarith) B
    have hbase : tensorPowerBudget n p ≤ (n + 1 : ℝ) * (p + q + 1) := by
      unfold tensorPowerBudget
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hbound : ((n + 1 : ℝ) * (p + q + 1) + (p + q + A) ^ A + (p + q + B) ^ B + D) ^ D ≤
        (p + q + C) ^ C := by
      simpa [X, T, Polynomial.eval₂_pow] using hbudget (p + q) (add_nonneg hp hq)
    apply le_trans _ hbound
    apply pow_le_pow_left₀ (by unfold tensorPowerBudget; positivity)
    linarith
  exact ⟨E.mono hcost⟩

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3

open scoped BigOperators

def mixedRootTensorExponent (s : ℕ) : ℕ := (s + 3) ^ (s + 2)

def mixedRootCornerExponent (s : ℕ) : ℕ :=
  5 * mixedRootTensorExponent s * mixedCornerCount s + 4 * mixedRootTensorExponent s + 2

def mixedRootCornerCoefficient (s : ℕ) : ℕ :=
  mixedCornerCount s * mixedRootTensorExponent s * (s + 3) ^ 2

theorem root_corner_loss_identity (D : ℝ) (n m q : ℕ) (ε : ℝ) :
    (D ^ n) ^ m * (((D ^ n) ^ 2 * D ^ (2 * n)) ^ m *
      ((m : ℝ) * ((D ^ n) ^ 2 * (D ^ (2 * n) *
        ((n : ℝ) * ((q : ℝ) ^ 2 * D ^ 2 * ε)))))) =
      ((m * n * q ^ 2 : ℕ) : ℝ) * D ^ (5 * n * m + 4 * n + 2) * ε := by
  have hp0 : (D ^ n) ^ m = D ^ (n * m) := (pow_mul D n m).symm
  have hp1 : ((D ^ n) ^ 2 * D ^ (2 * n)) ^ m = D ^ ((n * 2 + 2 * n) * m) := by
    simp only [← pow_mul, ← pow_add]
  have hp2 : (D ^ n) ^ 2 = D ^ (n * 2) := (pow_mul D n 2).symm
  have hp : D ^ (n * m) * D ^ ((n * 2 + 2 * n) * m) * D ^ (n * 2) * D ^ (2 * n) * D ^ 2 =
      D ^ (5 * n * m + 4 * n + 2) := by
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    ring
  rw [hp0, hp1, hp2]
  calc
    _ = ((m : ℝ) * n * (q : ℝ) ^ 2) *
        (D ^ (n * m) * D ^ ((n * 2 + 2 * n) * m) * D ^ (n * 2) * D ^ (2 * n) * D ^ 2) * ε := by ring
    _ = _ := by rw [hp]; simp only [Nat.cast_mul, Nat.cast_pow]

namespace NativeMultidegreeNilcharacter

variable {s : ℕ} {p : ℝ}
  (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (s + 2) => 1) p)

theorem mixedIntegrationRoot_outputDim :
    W.mixedIntegrationRoot.outputDim = W.outputDim ^ mixedRootTensorExponent s := rfl

theorem mixedRootCornerCorrection_mean_error_power {N : ℕ} [NeZero N] {ε : ℝ}
    (G : (Fin (s + 3) → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ)
    (hε : 0 ≤ ε)
    (hG : ∀ π i j (x : Fin 2 → ZMod N), ‖G π i j (fun k => ((x k).val : ℤ))‖ ≤ 1)
    (herr : ∀ π i j, (𝔼 x : Fin 2 → ZMod N,
      ‖W.eval i (mixedSampledInput π (fun k => ((x k).val : ℤ))) *
          star (W.eval j (mixedSampledInput (mixedSwapSample π) (fun k => ((x k).val : ℤ)))) -
        G π i j (fun k => ((x k).val : ℤ))‖) ≤ ε)
    (a : Fin W.mixedIntegrationRoot.outputDim × Fin W.mixedIntegrationRoot.outputDim)
    (b : MixedNonconstantCorner s → Fin W.mixedIntegrationRoot.outputDim) :
    (𝔼 x : Fin 2 → ZMod N,
      ‖W.mixedIntegrationRoot.mixedDiagonalDerivative a (fun k => ((x k).val : ℤ)) *
          star (W.mixedIntegrationRoot.mixedCanonicalTensor b (fun k => ((x k).val : ℤ))) -
        W.mixedRootCornerCorrection G a b (fun k => ((x k).val : ℤ))‖) ≤
      (mixedRootCornerCoefficient s : ℝ) * (W.outputDim : ℝ) ^ mixedRootCornerExponent s * ε := by
  have H := W.mixedRootCornerCorrection_mean_error G hε hG herr a b
  apply H.trans_eq
  rw [W.mixedIntegrationRoot_outputDim, Nat.cast_pow]
  exact root_corner_loss_identity (W.outputDim : ℝ) (mixedRootTensorExponent s) (mixedCornerCount s) (s + 3) ε

end NativeMultidegreeNilcharacter
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.MixedCyclicErrorBudget
noncomputable section
namespace OAI

section

namespace Erdos3

def mixedCyclicErrorSlope (s : ℕ) : ℕ := mixedRootTensorExponent s + mixedRootCornerExponent s

def mixedCyclicErrorBuffer (s : ℕ) : ℕ := 2 * mixedRootCornerCoefficient s + 14

theorem mixed_cyclic_error_bound (s : ℕ) {d u e N : ℝ} (hd : 0 ≤ d) (hu : 0 ≤ u)
    (hdu : d ≤ Real.exp u) (hN : Real.exp (e + mixedCyclicErrorBuffer s) ≤ N) :
    (d ^ mixedRootTensorExponent s + 1) *
        ((mixedRootCornerCoefficient s : ℝ) * d ^ mixedRootCornerExponent s *
          Real.exp (-(e + (mixedCyclicErrorSlope s : ℝ) * u + mixedCyclicErrorBuffer s))) +
      12 * Real.exp (-(e + mixedCyclicErrorBuffer s)) + 2 / N ≤ Real.exp (-e) := by
  have hp (n : ℕ) : d ^ n ≤ Real.exp ((n : ℝ) * u) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hd hdu n
  have hn : d ^ mixedRootTensorExponent s + 1 ≤
      2 * Real.exp ((mixedRootTensorExponent s : ℝ) * u) := by
    have h := hp (mixedRootTensorExponent s)
    linarith [Real.one_le_exp (show 0 ≤ (mixedRootTensorExponent s : ℝ) * u by positivity)]
  have hcoef : (d ^ mixedRootTensorExponent s + 1) *
      ((mixedRootCornerCoefficient s : ℝ) * d ^ mixedRootCornerExponent s) ≤
      (2 * mixedRootCornerCoefficient s : ℝ) * Real.exp ((mixedCyclicErrorSlope s : ℝ) * u) := by
    calc
      _ ≤ (2 * Real.exp ((mixedRootTensorExponent s : ℝ) * u)) *
          ((mixedRootCornerCoefficient s : ℝ) * Real.exp ((mixedRootCornerExponent s : ℝ) * u)) :=
        mul_le_mul hn (mul_le_mul_of_nonneg_left (hp (mixedRootCornerExponent s)) (Nat.cast_nonneg _))
          (by positivity) (by positivity)
      _ = (2 * mixedRootCornerCoefficient s : ℝ) *
          Real.exp ((mixedRootTensorExponent s : ℝ) * u + (mixedRootCornerExponent s : ℝ) * u) := by
        rw [Real.exp_add]
        ring
      _ = _ := by simp only [mixedCyclicErrorSlope, Nat.cast_add, add_mul]
  have hfirst : (d ^ mixedRootTensorExponent s + 1) *
      ((mixedRootCornerCoefficient s : ℝ) * d ^ mixedRootCornerExponent s *
        Real.exp (-(e + (mixedCyclicErrorSlope s : ℝ) * u + mixedCyclicErrorBuffer s))) ≤
      (2 * mixedRootCornerCoefficient s : ℝ) * Real.exp (-(e + mixedCyclicErrorBuffer s)) := by
    calc
      _ = ((d ^ mixedRootTensorExponent s + 1) *
          ((mixedRootCornerCoefficient s : ℝ) * d ^ mixedRootCornerExponent s)) *
            Real.exp (-(e + (mixedCyclicErrorSlope s : ℝ) * u + mixedCyclicErrorBuffer s)) := by ring
      _ ≤ ((2 * mixedRootCornerCoefficient s : ℝ) * Real.exp ((mixedCyclicErrorSlope s : ℝ) * u)) *
          Real.exp (-(e + (mixedCyclicErrorSlope s : ℝ) * u + mixedCyclicErrorBuffer s)) :=
        mul_le_mul_of_nonneg_right hcoef (Real.exp_nonneg _)
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hrecip : 1 / N ≤ Real.exp (-(e + mixedCyclicErrorBuffer s)) := by
    have h := one_div_le_one_div_of_le (Real.exp_pos _) hN
    simpa only [one_div, ← Real.exp_neg] using h
  have hthird : 2 / N ≤ 2 * Real.exp (-(e + mixedCyclicErrorBuffer s)) := by
    calc
      _ = 2 * (1 / N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hrecip (by norm_num)
  calc
    _ ≤ (mixedCyclicErrorBuffer s : ℝ) * Real.exp (-(e + mixedCyclicErrorBuffer s)) := by
      have h := add_le_add (add_le_add hfirst (le_refl (12 * Real.exp (-(e + mixedCyclicErrorBuffer s))))) hthird
      apply h.trans_eq
      have hB : (mixedCyclicErrorBuffer s : ℝ) = 2 * mixedRootCornerCoefficient s + 14 := by
        simp only [mixedCyclicErrorBuffer, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      rw [hB]
      ring
    _ ≤ Real.exp (mixedCyclicErrorBuffer s : ℝ) * Real.exp (-(e + mixedCyclicErrorBuffer s)) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (mixedCyclicErrorBuffer s : ℝ)])
        (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.MixedFrozenMiddleRows
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

abbrev MixedWeightCorner (s k : ℕ) :=
  {v : Fin (s + 3) → Fin 2 // mixedCornerWeight v = k}

def mixedWeightSupportEquiv (s k : ℕ) :
    MixedWeightCorner s k ≃ {S : Finset (Fin (s + 3)) // S.card = k} :=
  (binaryWordSupportEquiv (s + 3)).subtypeEquiv (fun v => by
    change mixedCornerWeight v = k ↔ (binaryWordSupport v).card = k
    rw [binaryWordSupport_card]
    rfl)

theorem mixedWeightCorner_card (s k : ℕ) :
    Fintype.card (MixedWeightCorner s k) = (s + 3).choose k := by
  calc
    _ = Fintype.card {S : Finset (Fin (s + 3)) // S.card = k} :=
      Fintype.card_congr (mixedWeightSupportEquiv s k)
    _ = _ := by simpa only [Fintype.card_fin] using
      Fintype.card_finset_len (α := Fin (s + 3)) k

theorem mixedCornerWeight_zero_iff {s : ℕ} (v : Fin (s + 3) → Fin 2) :
    mixedCornerWeight v = 0 ↔ v = fun _ => 0 := by
  constructor
  · intro h
    have hc : (binaryWordSupport v).card = 0 := by
      simpa only [binaryWordSupport_card, mixedCornerWeight] using h
    apply (binaryWordSupportEquiv (s + 3)).injective
    exact (Finset.card_eq_zero.mp hc).trans (binaryWordSupport_zero (s + 3)).symm
  · rintro rfl
    simp [mixedCornerWeight]

theorem mixedCornerWeight_le {s : ℕ} (v : Fin (s + 3) → Fin 2) :
    mixedCornerWeight v ≤ s + 3 := by
  have h := (binaryWordSupport v).card_le_univ
  simpa only [binaryWordSupport_card, Fintype.card_fin, mixedCornerWeight] using h

theorem mixedCornerWeight_pos {s : ℕ} (v : MixedNonconstantCorner s) :
    0 < mixedCornerWeight v.val := by
  have h : mixedCornerWeight v.val ≠ 0 := fun h => v.property ((mixedCornerWeight_zero_iff _).mp h)
  omega

noncomputable def mixedWeightOneEquiv (s : ℕ) : Fin (s + 3) ≃ MixedWeightCorner s 1 :=
  (Fintype.equivFinOfCardEq (by simp only [mixedWeightCorner_card, Nat.choose_one_right])).symm

def mixedWeightSample (s : ℕ) (k : Fin (s + 3)) : Fin (s + 3) → Fin 2 :=
  fun j => if j.val < k.val + 1 then 0 else 1

end Erdos3

end

section

namespace Erdos3

abbrev MixedWeightBlock (s : ℕ) := (k : Fin (s + 3)) × MixedWeightCorner s (k.val + 1)

def mixedWeightBlockCorner {s : ℕ} (z : MixedWeightBlock s) : MixedNonconstantCorner s :=
  ⟨z.2.val, by
    intro h
    have hz := (mixedCornerWeight_zero_iff z.2.val).mpr h
    rw [z.2.property] at hz
    omega⟩

theorem mixedWeightBlockCorner_injective (s : ℕ) :
    Function.Injective (mixedWeightBlockCorner (s := s)) := by
  rintro ⟨i, v⟩ ⟨j, w⟩ h
  have hvw : v.val = w.val := congrArg Subtype.val h
  have hij : i.val + 1 = j.val + 1 :=
    v.property.symm.trans ((congrArg mixedCornerWeight hvw).trans w.property)
  have hi : i = j := Fin.ext (by omega)
  subst j
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext hvw))

theorem mixedWeightBlockCorner_surjective (s : ℕ) :
    Function.Surjective (mixedWeightBlockCorner (s := s)) := by
  intro v
  have hp := mixedCornerWeight_pos v
  have hl := mixedCornerWeight_le v.val
  let k : Fin (s + 3) := ⟨mixedCornerWeight v.val - 1, by omega⟩
  have hk : mixedCornerWeight v.val = k.val + 1 := by dsimp [k]; omega
  exact ⟨⟨k, ⟨v.val, hk⟩⟩, Subtype.ext rfl⟩

noncomputable def mixedWeightBlockEquiv (s : ℕ) : MixedWeightBlock s ≃ MixedNonconstantCorner s :=
  Equiv.ofBijective mixedWeightBlockCorner
    ⟨mixedWeightBlockCorner_injective s, mixedWeightBlockCorner_surjective s⟩

theorem mixedWeightBlock_canonical {s : ℕ} (z : MixedWeightBlock s) :
    mixedCanonicalSample (mixedWeightBlockEquiv s z).val = mixedWeightSample s z.1 := by
  change (fun j : Fin (s + 3) => if j.val < mixedCornerWeight z.2.val then (0 : Fin 2) else 1) =
    (fun j : Fin (s + 3) => if j.val < z.1.val + 1 then 0 else 1)
  rw [z.2.property]

noncomputable def mixedWeightMerge {s : ℕ} {I : Type*}
    (a : (k : Fin (s + 3)) → MixedWeightCorner s (k.val + 1) → I)
    (v : MixedNonconstantCorner s) : I :=
  a ((mixedWeightBlockEquiv s).symm v).1 ((mixedWeightBlockEquiv s).symm v).2

theorem mixedWeightMerge_block {s : ℕ} {I : Type*}
    (a : (k : Fin (s + 3)) → MixedWeightCorner s (k.val + 1) → I) (z : MixedWeightBlock s) :
    mixedWeightMerge a (mixedWeightBlockEquiv s z) = a z.1 z.2 := by
  unfold mixedWeightMerge
  rw [Equiv.symm_apply_apply]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem mixedWeightSample_first_input (s : ℕ) (x : Fin 2 → ℤ) :
    mixedSampledInput (mixedWeightSample s 0) x =
      fun j : MixedReplicatedIndex (s + 2) => x j.1 := by
  funext j
  rcases mixedReplicated_cases j with rfl | ⟨i, rfl⟩
  · rfl
  · change x (if i.succ.val < (0 : Fin (s + 3)).val + 1 then 0 else 1) = x 1
    rw [ite_eq_right (by simp only [Fin.val_succ, Fin.val_zero]; omega)]

namespace NativeMultidegreeNilcharacter

variable {s : ℕ} {p : ℝ}
  (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (s + 2) => 1) p)

noncomputable def mixedWeightTensor (k : Fin (s + 3))
    (a : MixedWeightCorner s (k.val + 1) → Fin W.outputDim) (x : Fin 2 → ℤ) : ℂ :=
  ∏ v, W.eval (a v) (mixedSampledInput (mixedWeightSample s k) x)

noncomputable def mixedFirstTensor (a : Fin (s + 3) → Fin W.outputDim) (x : Fin 2 → ℤ) : ℂ :=
  tensorVector W.eval (s + 3) a (fun j => x j.1)

theorem mixedWeightTensor_norm (k : Fin (s + 3))
    (a : MixedWeightCorner s (k.val + 1) → Fin W.outputDim) (x : Fin 2 → ℤ) :
    ‖W.mixedWeightTensor k a x‖ ≤ 1 := by
  rw [mixedWeightTensor, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => W.norm_eval _ _)

theorem mixedWeightTensor_unit (k : Fin (s + 3)) (x : Fin 2 → ℤ) :
    ∑ a : MixedWeightCorner s (k.val + 1) → Fin W.outputDim, ‖W.mixedWeightTensor k a x‖ ^ 2 = 1 := by
  simp only [mixedWeightTensor, norm_prod, ← Finset.prod_pow]
  calc
    _ = ∏ _v : MixedWeightCorner s (k.val + 1), ∑ a : Fin W.outputDim,
        ‖W.eval a (mixedSampledInput (mixedWeightSample s k) x)‖ ^ 2 := (Fintype.prod_sum _).symm
    _ = 1 := by simp only [W.unit_eval, Finset.prod_const_one]

theorem mixedFirstTensor_norm (a : Fin (s + 3) → Fin W.outputDim) (x : Fin 2 → ℤ) :
    ‖W.mixedFirstTensor a x‖ ≤ 1 := by
  rw [mixedFirstTensor, tensorVector, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => W.norm_eval _ _)

theorem mixedFirstTensor_unit (x : Fin 2 → ℤ) :
    ∑ a : Fin (s + 3) → Fin W.outputDim, ‖W.mixedFirstTensor a x‖ ^ 2 = 1 :=
  tensorVector_unit W.eval W.unit_eval (s + 3) _

theorem mixedWeightTensor_first (a : Fin (s + 3) → Fin W.outputDim) (x : Fin 2 → ℤ) :
    W.mixedWeightTensor 0 (fun v => a ((mixedWeightOneEquiv s).symm v)) x = W.mixedFirstTensor a x := by
  unfold mixedWeightTensor mixedFirstTensor tensorVector
  rw [mixedWeightSample_first_input]
  exact (mixedWeightOneEquiv s).symm.prod_comp
    (fun d : Fin (s + 3) => W.eval (a d) (fun j => x j.1))

theorem mixedCanonicalTensor_weight_merge
    (a : (k : Fin (s + 3)) → MixedWeightCorner s (k.val + 1) → Fin W.outputDim)
    (x : Fin 2 → ℤ) :
    star (W.mixedCanonicalTensor (mixedWeightMerge a) x) = ∏ k, W.mixedWeightTensor k (a k) x := by
  rw [mixedCanonicalTensor, star_star]
  calc
    _ = ∏ z : MixedWeightBlock s,
        W.eval (mixedWeightMerge a (mixedWeightBlockEquiv s z))
          (mixedSampledInput (mixedCanonicalSample (mixedWeightBlockEquiv s z).val) x) :=
      ((mixedWeightBlockEquiv s).prod_comp _).symm
    _ = ∏ z : MixedWeightBlock s,
        W.eval (a z.1 z.2) (mixedSampledInput (mixedWeightSample s z.1) x) := by
      apply Finset.prod_congr rfl
      intro z _
      rw [mixedWeightMerge_block, mixedWeightBlock_canonical]
    _ = _ := by simp only [Fintype.prod_sigma, mixedWeightTensor]

end NativeMultidegreeNilcharacter
end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

abbrev MixedHigherCorner (s : ℕ) := (k : Fin (s + 2)) × MixedWeightCorner s (k.val + 2)

noncomputable def mixedGroupedWeightMerge {s : ℕ} {I : Type*}
    (a : Fin (s + 3) → I) (b : MixedHigherCorner s → I) : MixedNonconstantCorner s → I :=
  mixedWeightMerge (Fin.cases (motive := fun k : Fin (s + 3) => MixedWeightCorner s (k.val + 1) → I)
    (fun v => a ((mixedWeightOneEquiv s).symm v)) (fun k v => b ⟨k, v⟩))

namespace NativeMultidegreeNilcharacter

variable {s : ℕ} {p : ℝ}
  (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (s + 2) => 1) p)

noncomputable def mixedHigherTensor (b : MixedHigherCorner s → Fin W.outputDim)
    (x : Fin 2 → ℤ) : ℂ :=
  ∏ z, W.eval (b z) (mixedSampledInput (mixedWeightSample s z.1.succ) x)

theorem mixedHigherTensor_norm (b : MixedHigherCorner s → Fin W.outputDim) (x : Fin 2 → ℤ) :
    ‖W.mixedHigherTensor b x‖ ≤ 1 := by
  rw [mixedHigherTensor, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => W.norm_eval _ _)

theorem mixedHigherTensor_unit (x : Fin 2 → ℤ) :
    ∑ b : MixedHigherCorner s → Fin W.outputDim, ‖W.mixedHigherTensor b x‖ ^ 2 = 1 := by
  simp only [mixedHigherTensor, norm_prod, ← Finset.prod_pow]
  calc
    _ = ∏ z : MixedHigherCorner s, ∑ i : Fin W.outputDim,
        ‖W.eval i (mixedSampledInput (mixedWeightSample s z.1.succ) x)‖ ^ 2 := (Fintype.prod_sum _).symm
    _ = 1 := by simp only [W.unit_eval, Finset.prod_const_one]

theorem mixedCanonicalTensor_grouped_merge (a : Fin (s + 3) → Fin W.outputDim)
    (b : MixedHigherCorner s → Fin W.outputDim) (x : Fin 2 → ℤ) :
    star (W.mixedCanonicalTensor (mixedGroupedWeightMerge a b) x) =
      W.mixedFirstTensor a x * W.mixedHigherTensor b x := by
  rw [mixedGroupedWeightMerge, W.mixedCanonicalTensor_weight_merge, Fin.prod_univ_succ]
  change W.mixedWeightTensor 0 (fun v => a ((mixedWeightOneEquiv s).symm v)) x *
    (∏ k : Fin (s + 2), W.mixedWeightTensor k.succ (fun v => b ⟨k, v⟩) x) = _
  rw [W.mixedWeightTensor_first]
  congr 1
  exact (Fintype.prod_sigma (fun z : MixedHigherCorner s =>
    W.eval (b z) (mixedSampledInput (mixedWeightSample s z.1.succ) x))).symm

end NativeMultidegreeNilcharacter
end Erdos3

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

theorem exists_original_mixed_first_tensor_equivalence (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (M : NativeMultidegreeNilcharacter (mixedCorrelationDegree (s + 2)) p)
      (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (s + 2) => 1) p),
      NativeIntegerVectorEquivalence (s + 2) p M.eval
        (fun k x => W.eval k (fun j => x j.1)) →
      NativeIntegerVectorEquivalence (s + 2) ((p + C) ^ C) M.eval W.mixedIntegrationRoot.mixedFirstTensor := by
  obtain ⟨C, hC, h⟩ := exists_original_mixed_root_equivalence s
  refine ⟨C, hC, ?_⟩
  intro p M W E
  exact h M W E

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3

open scoped BigOperators

abbrev MixedMiddleCorner (s : ℕ) := (k : Fin (s + 1)) × MixedWeightCorner s (k.val + 2)

def mixedSplitHigherMerge {s : ℕ} {I : Type*} (b : MixedMiddleCorner s → I) (c : I)
    (z : MixedHigherCorner s) : I :=
  if h : z.1.val < s + 1 then b ⟨⟨z.1.val, h⟩, z.2⟩ else c

theorem mixedSplitHigherMerge_castSucc {s : ℕ} {I : Type*} (b : MixedMiddleCorner s → I) (c : I)
    (k : Fin (s + 1)) (v : MixedWeightCorner s (k.val + 2)) :
    mixedSplitHigherMerge b c ⟨k.castSucc, v⟩ = b ⟨k, v⟩ := by
  simp only [mixedSplitHigherMerge, Fin.val_castSucc, dite_eq_left k.isLt]

theorem mixedSplitHigherMerge_last {s : ℕ} {I : Type*} (b : MixedMiddleCorner s → I) (c : I)
    (v : MixedWeightCorner s (s + 3)) :
    mixedSplitHigherMerge b c ⟨Fin.last (s + 1), v⟩ = c := by
  unfold mixedSplitHigherMerge
  exact dite_eq_right (Nat.lt_irrefl (s + 1))

theorem mixedWeightSample_last_input (s : ℕ) (x : Fin 2 → ℤ) :
    mixedSampledInput (mixedWeightSample s (Fin.last (s + 1)).succ) x = fun _ => x 0 := by
  have hs : mixedWeightSample s (Fin.last (s + 1)).succ = fun _ => (0 : Fin 2) := by
    funext j
    unfold mixedWeightSample
    apply ite_eq_left
    simpa only [Fin.val_succ, Fin.val_last] using j.isLt
  rw [hs, ← mixedSampledInput_coordinates]

namespace NativeMultidegreeNilcharacter

variable {s : ℕ} {p : ℝ}
  (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (s + 2) => 1) p)

noncomputable def mixedMiddleTensor (b : MixedMiddleCorner s → Fin W.outputDim)
    (x : Fin 2 → ℤ) : ℂ :=
  ∏ z, W.eval (b z) (mixedSampledInput (mixedWeightSample s z.1.castSucc.succ) x)

theorem mixedMiddleTensor_norm (b : MixedMiddleCorner s → Fin W.outputDim) (x : Fin 2 → ℤ) :
    ‖W.mixedMiddleTensor b x‖ ≤ 1 := by
  rw [mixedMiddleTensor, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => W.norm_eval _ _)

theorem mixedMiddleTensor_unit (x : Fin 2 → ℤ) :
    ∑ b : MixedMiddleCorner s → Fin W.outputDim, ‖W.mixedMiddleTensor b x‖ ^ 2 = 1 := by
  simp only [mixedMiddleTensor, norm_prod, ← Finset.prod_pow]
  calc
    _ = ∏ z : MixedMiddleCorner s, ∑ i : Fin W.outputDim,
        ‖W.eval i (mixedSampledInput (mixedWeightSample s z.1.castSucc.succ) x)‖ ^ 2 :=
      (Fintype.prod_sum _).symm
    _ = 1 := by simp only [W.unit_eval, Finset.prod_const_one]

theorem mixedHigherTensor_split (b : MixedMiddleCorner s → Fin W.outputDim)
    (c : Fin W.outputDim) (x : Fin 2 → ℤ) :
    W.mixedHigherTensor (mixedSplitHigherMerge b c) x =
      W.mixedMiddleTensor b x * W.eval c (fun _ => x 0) := by
  unfold mixedHigherTensor
  rw [Fintype.prod_sigma, Fin.prod_univ_castSucc]
  congr 1
  · simp only [mixedSplitHigherMerge_castSucc]
    exact (Fintype.prod_sigma (fun z : MixedMiddleCorner s =>
      W.eval (b z) (mixedSampledInput (mixedWeightSample s z.1.castSucc.succ) x))).symm
  · simp only [Fin.val_last, mixedSplitHigherMerge_last, mixedWeightSample_last_input,
      Finset.prod_const, Finset.card_univ, mixedWeightCorner_card, Nat.choose_self, pow_one]

theorem mixedCanonicalTensor_split_merge (a : Fin (s + 3) → Fin W.outputDim)
    (b : MixedMiddleCorner s → Fin W.outputDim) (c : Fin W.outputDim) (x : Fin 2 → ℤ) :
    star (W.mixedCanonicalTensor (mixedGroupedWeightMerge a (mixedSplitHigherMerge b c)) x) =
      W.mixedFirstTensor a x * (W.mixedMiddleTensor b x * W.eval c (fun _ => x 0)) := by
  rw [W.mixedCanonicalTensor_grouped_merge, W.mixedHigherTensor_split]

end NativeMultidegreeNilcharacter
end Erdos3

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

variable {s : ℕ} {p : ℝ}
  (M : NativeMultidegreeNilcharacter (mixedCorrelationDegree (s + 2)) p)
  (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (s + 2) => 1) p)

noncomputable def mixedOriginalWeightCorrection
    (F : (Fin W.mixedIntegrationRoot.outputDim × Fin W.mixedIntegrationRoot.outputDim) →
      (MixedNonconstantCorner s → Fin W.mixedIntegrationRoot.outputDim) → (Fin 2 → ℤ) → ℂ)
    (a : Fin W.mixedIntegrationRoot.outputDim × Fin W.mixedIntegrationRoot.outputDim)
    (i : Fin M.outputDim) (b : MixedHigherCorner s → Fin W.mixedIntegrationRoot.outputDim)
    (x : Fin 2 → ℤ) : ℂ :=
  ∑ d : Fin (s + 3) → Fin W.mixedIntegrationRoot.outputDim,
    (M.eval i x * star (W.mixedIntegrationRoot.mixedFirstTensor d x)) *
      F a (mixedGroupedWeightMerge d b) x

theorem mixedOriginalWeightCorrection_pointwise_error
    (F : (Fin W.mixedIntegrationRoot.outputDim × Fin W.mixedIntegrationRoot.outputDim) →
      (MixedNonconstantCorner s → Fin W.mixedIntegrationRoot.outputDim) → (Fin 2 → ℤ) → ℂ)
    (a : Fin W.mixedIntegrationRoot.outputDim × Fin W.mixedIntegrationRoot.outputDim)
    (i : Fin M.outputDim) (b : MixedHigherCorner s → Fin W.mixedIntegrationRoot.outputDim)
    (x : Fin 2 → ℤ) (D : ℂ) :
    ‖D * (M.eval i x * W.mixedIntegrationRoot.mixedHigherTensor b x) -
      M.mixedOriginalWeightCorrection W F a i b x‖ ≤
      ∑ d : Fin (s + 3) → Fin W.mixedIntegrationRoot.outputDim,
        ‖D * star (W.mixedIntegrationRoot.mixedCanonicalTensor (mixedGroupedWeightMerge d b) x) -
          F a (mixedGroupedWeightMerge d b) x‖ := by
  let R := W.mixedIntegrationRoot
  have hres := complex_unit_vector_resolution (fun d => R.mixedFirstTensor d x)
    (R.mixedFirstTensor_unit x) (M.eval i x)
  have heq : D * (M.eval i x * R.mixedHigherTensor b x) =
      ∑ d : Fin (s + 3) → Fin R.outputDim,
        (M.eval i x * star (R.mixedFirstTensor d x)) *
          (D * star (R.mixedCanonicalTensor (mixedGroupedWeightMerge d b) x)) := by
    calc
      _ = D * ((∑ d, (M.eval i x * star (R.mixedFirstTensor d x)) * R.mixedFirstTensor d x) *
          R.mixedHigherTensor b x) := by rw [← hres]
      _ = _ := by
        rw [Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d _
        rw [R.mixedCanonicalTensor_grouped_merge]
        ring
  rw [heq, mixedOriginalWeightCorrection, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro d _
  rw [← mul_sub, norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [norm_mul, norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) (M.norm_eval i x)).trans
    (R.mixedFirstTensor_norm d x)

theorem mixedOriginalWeightCorrection_mean_error {N : ℕ} [NeZero N] {ε : ℝ}
    (F : (Fin W.mixedIntegrationRoot.outputDim × Fin W.mixedIntegrationRoot.outputDim) →
      (MixedNonconstantCorner s → Fin W.mixedIntegrationRoot.outputDim) → (Fin 2 → ℤ) → ℂ)
    (D : (Fin W.mixedIntegrationRoot.outputDim × Fin W.mixedIntegrationRoot.outputDim) →
      (Fin 2 → ZMod N) → ℂ)
    (herr : ∀ a b, (𝔼 x : Fin 2 → ZMod N,
      ‖D a x * star (W.mixedIntegrationRoot.mixedCanonicalTensor b (fun k => ((x k).val : ℤ))) -
        F a b (fun k => ((x k).val : ℤ))‖) ≤ ε)
    (a : Fin W.mixedIntegrationRoot.outputDim × Fin W.mixedIntegrationRoot.outputDim)
    (i : Fin M.outputDim) (b : MixedHigherCorner s → Fin W.mixedIntegrationRoot.outputDim) :
    (𝔼 x : Fin 2 → ZMod N,
      ‖D a x * (M.eval i (fun k => ((x k).val : ℤ)) *
          W.mixedIntegrationRoot.mixedHigherTensor b (fun k => ((x k).val : ℤ))) -
        M.mixedOriginalWeightCorrection W F a i b (fun k => ((x k).val : ℤ))‖) ≤
      (W.mixedIntegrationRoot.outputDim : ℝ) ^ (s + 3) * ε := by
  have hm := Finset.expect_le_expect (s := Finset.univ)
    (fun (x : Fin 2 → ZMod N) _ => M.mixedOriginalWeightCorrection_pointwise_error W F a i b
      (fun k => ((x k).val : ℤ)) (D a x))
  rw [Finset.expect_sum_comm] at hm
  apply hm.trans
  calc
    _ ≤ ∑ _ : Fin (s + 3) → Fin W.mixedIntegrationRoot.outputDim, ε :=
      Finset.sum_le_sum (fun d _ => herr a (mixedGroupedWeightMerge d b))
    _ = _ := by simp

theorem exists_mixedOriginalWeightCorrection_expansion (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q : ℝ}
      (M : NativeMultidegreeNilcharacter (mixedCorrelationDegree (s + 2)) p)
      (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (s + 2) => 1) p), 0 ≤ q →
      NativeIntegerVectorEquivalence (s + 2) p M.eval
        (fun k x => W.eval k (fun j => x j.1)) →
      ∀ F : (Fin W.mixedIntegrationRoot.outputDim × Fin W.mixedIntegrationRoot.outputDim) →
        (MixedNonconstantCorner s → Fin W.mixedIntegrationRoot.outputDim) → (Fin 2 → ℤ) → ℂ,
      (∀ a b, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) (s + 2) q (F a b))) →
      ∀ a i b, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) (s + 2) ((p + q + C) ^ C)
        (M.mixedOriginalWeightCorrection W F a i b)) := by
  obtain ⟨A, _, hcompare⟩ := exists_original_mixed_first_tensor_equivalence s
  obtain ⟨B, _, hmul⟩ := NativeIntegerExpansion.exists_mul_budget
  let n := (s + 3) ^ (s + 2)
  let K := (s + 3) * (n + 1)
  let X : Polynomial ℕ := Polynomial.X
  let T := (X + Polynomial.C A) ^ A + X + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((T + Polynomial.C B) ^ B + Polynomial.C K * (X + 1))
  refine ⟨C, hC, ?_⟩
  intro p q M W hq E F hF a i b
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  let v := p + q
  let t := (v + A) ^ A + v + 2
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hqt : q ≤ t := by
    have hh : 0 ≤ (v + A) ^ A := by positivity
    dsimp [t, v] at *
    linarith
  have hAt : (p + A) ^ A ≤ t := by
    apply (pow_le_pow_left₀ (by positivity) (show p + A ≤ v + A by dsimp [v]; linarith) A).trans
    dsimp [t]
    linarith
  have hterm (d : Fin (s + 3) → Fin W.mixedIntegrationRoot.outputDim) :
      Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) (s + 2) ((t + B) ^ B)
        (fun x => (M.eval i x * star (W.mixedIntegrationRoot.mixedFirstTensor d x)) *
          F a (mixedGroupedWeightMerge d b) x)) :=
    hmul ht ((Classical.choice ((hcompare M W E).expansion i d)).mono hAt)
      ((Classical.choice (hF a (mixedGroupedWeightMerge d b))).mono hqt)
  have hcard : (Fintype.card (Fin (s + 3) → Fin W.mixedIntegrationRoot.outputDim) : ℝ) ≤
      Real.exp ((K : ℝ) * (v + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    calc
      _ ≤ Real.exp (tensorPowerBudget n p) ^ (s + 3) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) W.mixedIntegrationRoot.output_bound _
      _ = Real.exp (((s + 3 : ℕ) : ℝ) * tensorPowerBudget n p) :=
        (Real.exp_nat_mul (tensorPowerBudget n p) (s + 3)).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have heq : (((s + 3 : ℕ) : ℝ) * tensorPowerBudget n p) = (K : ℝ) * (p + 1) := by
          simp only [K, tensorPowerBudget, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
          ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left (by dsimp [v]; linarith) (Nat.cast_nonneg _)
  have hcoeff : (∑ _ : Fin (s + 3) → Fin W.mixedIntegrationRoot.outputDim, ‖(1 : ℂ)‖) ≤
      Real.exp ((K : ℝ) * (v + 1)) := by simpa using hcard
  have H := NativeIntegerExpansion.weightedSum (fun d => Classical.choice (hterm d))
    (fun _ => (1 : ℂ)) (by positivity : 0 ≤ (K : ℝ) * (v + 1)) hcard hcoeff
  have hcost : (t + B) ^ B + (K : ℝ) * (v + 1) ≤ (p + q + C) ^ C := by
    simpa [X, T, t, v, Polynomial.eval₂_pow] using hbudget v hv
  refine ⟨?_⟩
  change NativeIntegerExpansion (fun _ : Fin 2 => 1) (s + 2) ((p + q + C) ^ C)
    (fun x => ∑ d : Fin (s + 3) → Fin W.mixedIntegrationRoot.outputDim,
      (M.eval i x * star (W.mixedIntegrationRoot.mixedFirstTensor d x)) * F a (mixedGroupedWeightMerge d b) x)
  simpa only [one_mul] using H.mono hcost

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

theorem exists_mixed_middle_factor_row_expansion (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (s + 2) => 1) p)
      (h : ℤ) (k : Fin (s + 1)) (a : Fin W.outputDim),
      Nonempty (NativeIntegerExpansion (fun _ : Unit => 1) (s + 1) ((p + C) ^ C)
        (fun x => W.eval a (mixedSampledInput (mixedWeightSample s k.castSucc.succ) ![h, x ()]))) := by
  obtain ⟨C, hC, hfreeze⟩ := exists_frozen_affine_expansion (fun _ : MixedReplicatedIndex (s + 2) => 1)
  refine ⟨C, hC, ?_⟩
  intro p W h k a
  classical
  let S : Finset (MixedReplicatedIndex (s + 2)) :=
    Finset.univ.image (fun i : Fin (s + 1) => mixedReplica i.succ)
  let A : MixedReplicatedIndex (s + 2) → ℤ :=
    fun j => if (mixedInputCoordinate (s + 1) j).val < k.val + 2 then 0 else 1
  let b : MixedReplicatedIndex (s + 2) → ℤ :=
    fun j => if (mixedInputCoordinate (s + 1) j).val < k.val + 2 then h else 0
  have hA : ∀ j, j ∉ S → A j = 0 := by
    intro j hj
    rcases mixedReplicated_cases j with rfl | ⟨i, rfl⟩
    · change (if (0 : ℕ) < k.val + 2 then (0 : ℤ) else 1) = 0
      simp
    · revert hj
      refine Fin.cases ?_ (fun i => ?_) i
      · intro _
        change (if (1 : ℕ) < k.val + 2 then (0 : ℤ) else 1) = 0
        split_ifs <;> omega
      · intro hj
        exact False.elim (hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  have hi : Function.Injective (fun i : Fin (s + 1) => mixedReplica i.succ) := by
    intro i j hij
    exact Fin.succ_injective _ (mixedReplica_injective _ hij)
  have hc : S.card = s + 1 := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ hi]
    simp
  have hdegree : (∑ i ∈ S, (fun _ : MixedReplicatedIndex (s + 2) => 1) i) = s + 1 := by
    simpa using hc
  obtain ⟨E, _⟩ := hfreeze W S A b a hA
  have hin (x : Unit → ℤ) : (fun j => b j + A j * x ()) =
      mixedSampledInput (mixedWeightSample s k.castSucc.succ) ![h, x ()] := by
    rw [← mixedSampledInput_coordinates]
    funext j
    simp only [A, b, mixedWeightSample, Fin.val_succ, Fin.val_castSucc, Nat.add_assoc]
    split_ifs <;> simp
  have heq : (fun x : Unit → ℤ => W.eval a (fun j => b j + A j * x ())) =
      (fun x => W.eval a (mixedSampledInput (mixedWeightSample s k.castSucc.succ) ![h, x ()])) := by
    funext x
    rw [hin]
  rw [hdegree, heq] at E
  exact ⟨E⟩

theorem exists_mixedMiddleTensor_row_expansion (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (s + 2) => 1) p)
      (h : ℤ) (b : MixedMiddleCorner s → Fin W.outputDim),
      Nonempty (NativeIntegerExpansion (fun _ : Unit => 1) (s + 1) ((p + C) ^ C)
        (fun x => W.mixedMiddleTensor b ![h, x ()])) := by
  obtain ⟨A, _, hfactor⟩ := exists_mixed_middle_factor_row_expansion s
  obtain ⟨B, _, hprod⟩ := NativeIntegerExpansion.exists_fin_prod_budget (Fintype.card (MixedMiddleCorner s))
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (((X + Polynomial.C A) ^ A + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro p W h b
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  let e := (Fintype.equivFin (MixedMiddleCorner s)).symm
  obtain ⟨F⟩ := hprod
    (fun i (x : Unit → ℤ) => W.eval (b (e i))
      (mixedSampledInput (mixedWeightSample s (e i).1.castSucc.succ) ![h, x ()]))
    (by positivity : 0 ≤ (p + A) ^ A) (fun i => hfactor W h (e i).1 (b (e i)))
  have hcost : ((p + A) ^ A + B) ^ B ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  have heq : (fun x : Unit → ℤ => ∏ i, W.eval (b (e i))
      (mixedSampledInput (mixedWeightSample s (e i).1.castSucc.succ) ![h, x ()])) =
      (fun x => W.mixedMiddleTensor b ![h, x ()]) := by
    funext x
    exact e.prod_comp (fun z => W.eval (b z)
      (mixedSampledInput (mixedWeightSample s z.1.castSucc.succ) ![h, x ()]))
  exact ⟨heq ▸ F.mono hcost⟩

end Erdos3.NativeMultidegreeNilcharacter

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.MixedRootCyclicComparison
noncomputable section
namespace OAI

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators NNReal

variable {s : ℕ} {p : ℝ} (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (s + 2) => 1) p)

noncomputable def mixedWrappedDiagonalCorrection (N : ℕ)
    (F : (Fin W.outputDim × Fin W.outputDim) →
      (MixedNonconstantCorner s → Fin W.outputDim) → (Fin 2 → ℤ) → ℂ)
    (a : Fin W.outputDim × Fin W.outputDim)
    (b : MixedNonconstantCorner s → Fin W.outputDim) (x : Fin 2 → ℤ) : ℂ :=
  ∑ k, W.mixedDiagonalWrapCoefficient N a.2 k x * F (a.1, k) b x

noncomputable def mixedCyclicDiagonalCorrection (N : ℕ) (δ : ℝ≥0)
    (F : (Fin W.outputDim × Fin W.outputDim) →
      (MixedNonconstantCorner s → Fin W.outputDim) → (Fin 2 → ℤ) → ℂ)
    (a : Fin W.outputDim × Fin W.outputDim)
    (b : MixedNonconstantCorner s → Fin W.outputDim) (x : Fin 2 → ℤ) : ℂ :=
  (1 - (smoothCyclicCarry N δ x : ℂ)) * F a b x +
    (smoothCyclicCarry N δ x : ℂ) * W.mixedWrappedDiagonalCorrection N F a b x

theorem mixedWrappedDiagonalCorrection_mean_error {N : ℕ} [NeZero N] {ε : ℝ}
    (F : (Fin W.outputDim × Fin W.outputDim) →
      (MixedNonconstantCorner s → Fin W.outputDim) → (Fin 2 → ℤ) → ℂ)
    (herr : ∀ a b, (𝔼 x : Fin 2 → ZMod N,
      ‖W.mixedDiagonalDerivative a (fun z => ((x z).val : ℤ)) *
          star (W.mixedCanonicalTensor b (fun z => ((x z).val : ℤ))) -
        F a b (fun z => ((x z).val : ℤ))‖) ≤ ε)
    (a : Fin W.outputDim × Fin W.outputDim)
    (b : MixedNonconstantCorner s → Fin W.outputDim) :
    (𝔼 x : Fin 2 → ZMod N,
      ‖W.mixedWrappedDiagonalDerivative N a (fun z => ((x z).val : ℤ)) *
          star (W.mixedCanonicalTensor b (fun z => ((x z).val : ℤ))) -
        W.mixedWrappedDiagonalCorrection N F a b (fun z => ((x z).val : ℤ))‖) ≤ W.outputDim * ε := by
  have hpoint (x : Fin 2 → ℤ) :
      ‖W.mixedWrappedDiagonalDerivative N a x * star (W.mixedCanonicalTensor b x) -
        W.mixedWrappedDiagonalCorrection N F a b x‖ ≤
      ∑ k, ‖W.mixedDiagonalDerivative (a.1, k) x * star (W.mixedCanonicalTensor b x) -
        F (a.1, k) b x‖ := by
    have heq : W.mixedWrappedDiagonalDerivative N a x * star (W.mixedCanonicalTensor b x) -
        W.mixedWrappedDiagonalCorrection N F a b x =
        ∑ k, W.mixedDiagonalWrapCoefficient N a.2 k x *
          (W.mixedDiagonalDerivative (a.1, k) x * star (W.mixedCanonicalTensor b x) -
            F (a.1, k) b x) := by
      rw [W.mixedWrappedDiagonalDerivative_resolution, Finset.sum_mul]
      simp only [mixedWrappedDiagonalCorrection, mul_sub, Finset.sum_sub_distrib, mul_assoc]
    rw [heq]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro k _
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (W.mixedDiagonalWrapCoefficient_norm N a.2 k x)
  calc
    _ ≤ 𝔼 x : Fin 2 → ZMod N,
        ∑ k, ‖W.mixedDiagonalDerivative (a.1, k) (fun z => ((x z).val : ℤ)) *
            star (W.mixedCanonicalTensor b (fun z => ((x z).val : ℤ))) -
          F (a.1, k) b (fun z => ((x z).val : ℤ))‖ :=
      Finset.expect_le_expect (fun x _ => hpoint _)
    _ = ∑ k, 𝔼 x : Fin 2 → ZMod N,
        ‖W.mixedDiagonalDerivative (a.1, k) (fun z => ((x z).val : ℤ)) *
            star (W.mixedCanonicalTensor b (fun z => ((x z).val : ℤ))) -
          F (a.1, k) b (fun z => ((x z).val : ℤ))‖ := Finset.expect_sum_comm _ _ _
    _ ≤ ∑ _k : Fin W.outputDim, ε := Finset.sum_le_sum (fun k _ => herr (a.1, k) b)
    _ = _ := by simp

theorem mixedCyclicDiagonalCorrection_mean_error {N : ℕ} [NeZero N] {ε : ℝ}
    (δ : ℝ≥0) (hδ : 0 < δ)
    (F : (Fin W.outputDim × Fin W.outputDim) →
      (MixedNonconstantCorner s → Fin W.outputDim) → (Fin 2 → ℤ) → ℂ)
    (herr : ∀ a b, (𝔼 x : Fin 2 → ZMod N,
      ‖W.mixedDiagonalDerivative a (fun z => ((x z).val : ℤ)) *
          star (W.mixedCanonicalTensor b (fun z => ((x z).val : ℤ))) -
        F a b (fun z => ((x z).val : ℤ))‖) ≤ ε)
    (a : Fin W.outputDim × Fin W.outputDim)
    (b : MixedNonconstantCorner s → Fin W.outputDim) :
    (𝔼 x : Fin 2 → ZMod N,
      ‖W.mixedCyclicDiagonalDerivative a x * star (W.mixedCanonicalTensor b (fun z => ((x z).val : ℤ))) -
        W.mixedCyclicDiagonalCorrection N δ F a b (fun z => ((x z).val : ℤ))‖) ≤
      (W.outputDim + 1) * ε + 12 * (δ : ℝ) + 2 / N := by
  have hpoint (x : Fin 2 → ZMod N) := norm_smoothed_branch_error
    (cyclicCarry (x 0) (x 1)) (smoothCyclicCarry N δ (fun z => ((x z).val : ℤ)))
    (circleCarryCutoff_range δ _)
    (W.mixedDiagonalDerivative a (fun z => ((x z).val : ℤ)) *
      star (W.mixedCanonicalTensor b (fun z => ((x z).val : ℤ))))
    (W.mixedWrappedDiagonalDerivative N a (fun z => ((x z).val : ℤ)) *
      star (W.mixedCanonicalTensor b (fun z => ((x z).val : ℤ))))
    (F a b (fun z => ((x z).val : ℤ)))
    (W.mixedWrappedDiagonalCorrection N F a b (fun z => ((x z).val : ℤ)))
    (by
      rw [norm_mul, norm_star]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (W.mixedDiagonalDerivative_norm a _)).trans (W.mixedCanonicalTensor_norm b _))
    (by
      rw [norm_mul, norm_star]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (W.mixedWrappedDiagonalDerivative_norm N a _)).trans (W.mixedCanonicalTensor_norm b _))
  have hm := Finset.expect_le_expect (s := Finset.univ) (fun x _ => hpoint x)
  simp only [Complex.ofReal_sub, Complex.ofReal_one, ← mul_assoc, ← add_mul,
    ← W.mixedCyclicDiagonalDerivative_branches] at hm
  simp only [Finset.expect_add_distrib, ← Finset.mul_expect] at hm
  have hi := herr a b
  have hw := W.mixedWrappedDiagonalCorrection_mean_error F herr a b
  have hc := smoothCyclicCarry_mean_error (N := N) δ hδ
  dsimp only [mixedCyclicDiagonalCorrection]
  exact hm.trans ((add_le_add (add_le_add hi hw)
    (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 2))).trans_eq (by ring))

theorem exists_mixedCyclicDiagonalCorrection_expansion (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q e : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (s + 2) => 1) p) (N : ℕ)
      (δ : ℝ≥0), 0 < δ → 0 ≤ q → 0 ≤ e → (δ : ℝ)⁻¹ ≤ Real.exp e →
      ∀ F : (Fin W.outputDim × Fin W.outputDim) →
          (MixedNonconstantCorner s → Fin W.outputDim) → (Fin 2 → ℤ) → ℂ,
        (∀ a b, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) (s + 2) q (F a b))) →
        ∀ a b, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) (s + 2)
          ((p + q + e + C) ^ C) (W.mixedCyclicDiagonalCorrection N δ F a b)) := by
  obtain ⟨A, _, hwrap⟩ := exists_mixedDiagonalWrapCoefficient_expansion s
  obtain ⟨B, _, hmul⟩ := NativeIntegerExpansion.exists_mul_budget
  let X : Polynomial ℕ := Polynomial.X
  let R := (X + Polynomial.C A) ^ A + X + (X + 6) ^ 2 + 13
  let T := (R + Polynomial.C B) ^ B + X + R + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((T + Polynomial.C B) ^ B + T + 2)
  refine ⟨C, hC, ?_⟩
  intro p q e W N δ hδ hq he hinv F hF a b
  classical
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  let v := p + q + e
  let r := (v + A) ^ A + v + (v + 6) ^ 2 + 13
  let t := (r + B) ^ B + v + r + 2
  let d := (t + B) ^ B + t
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have har : (p + A) ^ A ≤ r := by
    calc
      _ ≤ (v + A) ^ A := pow_le_pow_left₀ (by positivity) (by dsimp [v]; linarith) A
      _ ≤ r := by dsimp [r]; nlinarith [sq_nonneg (v + 6)]
  have hqr : q ≤ r := by
    have : 0 ≤ (v + A) ^ A := by positivity
    have hs : 0 ≤ (v + 6) ^ 2 := sq_nonneg _
    dsimp [r, v] at *
    linarith
  have her : raisedNiltestBudget (e + 4) ≤ r := by
    have hpow : (e + 6) ^ 2 ≤ (v + 6) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by dsimp [v]; linarith) 2
    have hA : 0 ≤ (v + A) ^ A := by positivity
    have hev : e ≤ v := by dsimp [v]; linarith
    dsimp [raisedNiltestBudget, r]
    nlinarith
  have hrt : r ≤ t := by
    have : 0 ≤ (r + B) ^ B := by positivity
    dsimp [t]
    linarith
  have hwt : (r + B) ^ B + p ≤ t := by dsimp [t, v]; linarith
  have htd : t ≤ d := le_add_of_nonneg_left (by positivity)
  have hpd : (t + B) ^ B ≤ d := le_add_of_nonneg_right ht
  have hcost : d + 2 ≤ (p + q + e + C) ^ C := by
    simpa [X, R, T, r, t, d, v, Polynomial.eval₂_pow] using hbudget v hv
  have hdim : (Fintype.card (Fin W.outputDim) : ℝ) ≤ Real.exp p := by
    simpa only [Fintype.card_fin] using W.output_bound
  have hcoeff : (∑ _k : Fin W.outputDim, ‖(1 : ℂ)‖) ≤ Real.exp p := by simpa using hdim
  have hterms (k : Fin W.outputDim) := hmul hr
    ((Classical.choice (hwrap W N a.2 k)).mono har) ((Classical.choice (hF (a.1, k) b)).mono hqr)
  have EW : NativeIntegerExpansion (fun _ : Fin 2 => 1) (s + 2) t
      (W.mixedWrappedDiagonalCorrection N F a b) := by
    have E := (NativeIntegerExpansion.weightedSum (fun k => Classical.choice (hterms k))
      (fun _ => (1 : ℂ)) hp hdim hcoeff).mono hwt
    change NativeIntegerExpansion (fun _ : Fin 2 => 1) (s + 2) t
      (fun x => ∑ k, W.mixedDiagonalWrapCoefficient N a.2 k x * F (a.1, k) b x)
    simpa only [one_mul] using E
  let w := fun x => (smoothCyclicCarry N δ x : ℂ)
  have EC := ((Classical.choice (exists_smoothCyclicCarry_expansion N δ hδ he hinv)).raiseStep
    (by omega : 1 ≤ s + 2) (by positivity : 0 ≤ e + 4)).mono (her.trans hrt)
  have E₀ := (Classical.choice (hF a b)).mono (hqr.trans (hrt.trans htd))
  have E₁ := (Classical.choice (hmul ht EC EW)).mono hpd
  have E₂ := (Classical.choice (hmul ht EC ((Classical.choice (hF a b)).mono (hqr.trans hrt)))).mono hpd
  let fs : Fin 3 → (Fin 2 → ℤ) → ℂ := ![F a b,
    (fun x => w x * W.mixedWrappedDiagonalCorrection N F a b x), (fun x => w x * F a b x)]
  have Efs (j : Fin 3) : Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) (s + 2) d (fs j)) := by
    fin_cases j
    · exact ⟨E₀⟩
    · exact ⟨E₁⟩
    · exact ⟨E₂⟩
  let cs : Fin 3 → ℂ := ![1, 1, -1]
  have hthree : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have E := (NativeIntegerExpansion.weightedSum (fun j => Classical.choice (Efs j)) cs
    (by norm_num : (0 : ℝ) ≤ 2) (by simpa using hthree)
    (by convert hthree using 1; norm_num [cs, Fin.sum_univ_succ])).mono hcost
  have heq : (fun x => ∑ j, cs j * fs j x) = W.mixedCyclicDiagonalCorrection N δ F a b := by
    funext x
    simp [cs, fs, Fin.sum_univ_succ, w, mixedCyclicDiagonalCorrection]
    ring
  exact ⟨heq ▸ E⟩

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators NNReal

variable {s : ℕ} {p : ℝ} (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (s + 2) => 1) p)

noncomputable def mixedRootCyclicCorrection (N : ℕ) (δ : ℝ≥0)
    (G : (Fin (s + 3) → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ) :=
  W.mixedIntegrationRoot.mixedCyclicDiagonalCorrection N δ (W.mixedRootCornerCorrection G)

theorem mixedRootCyclicCorrection_mean_error {N : ℕ} [NeZero N] (δ : ℝ≥0) (hδ : 0 < δ)
    (G : (Fin (s + 3) → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ) {ε : ℝ}
    (hε : 0 ≤ ε)
    (hG : ∀ π i j (x : Fin 2 → ZMod N), ‖G π i j (fun k => ((x k).val : ℤ))‖ ≤ 1)
    (herr : ∀ π i j, (𝔼 x : Fin 2 → ZMod N,
      ‖W.eval i (mixedSampledInput π (fun k => ((x k).val : ℤ))) *
          star (W.eval j (mixedSampledInput (mixedSwapSample π) (fun k => ((x k).val : ℤ)))) -
        G π i j (fun k => ((x k).val : ℤ))‖) ≤ ε)
    (a : Fin W.mixedIntegrationRoot.outputDim × Fin W.mixedIntegrationRoot.outputDim)
    (b : MixedNonconstantCorner s → Fin W.mixedIntegrationRoot.outputDim) :
    (𝔼 x : Fin 2 → ZMod N,
      ‖W.mixedIntegrationRoot.mixedCyclicDiagonalDerivative a x *
          star (W.mixedIntegrationRoot.mixedCanonicalTensor b (fun k => ((x k).val : ℤ))) -
        W.mixedRootCyclicCorrection N δ G a b (fun k => ((x k).val : ℤ))‖) ≤
      (W.mixedIntegrationRoot.outputDim + 1) *
        ((mixedRootCornerCoefficient s : ℝ) * (W.outputDim : ℝ) ^ mixedRootCornerExponent s * ε) +
          12 * (δ : ℝ) + 2 / N :=
  W.mixedIntegrationRoot.mixedCyclicDiagonalCorrection_mean_error δ hδ (W.mixedRootCornerCorrection G)
    (W.mixedRootCornerCorrection_mean_error_power G hε hG herr) a b

theorem exists_mixedRootCyclicCorrection_expansion (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q e : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (s + 2) => 1) p) (N : ℕ) (δ : ℝ≥0),
      0 < δ → 0 ≤ q → 0 ≤ e → (δ : ℝ)⁻¹ ≤ Real.exp e →
      (∀ (a : ReplicatedPermutation (mixedCorrelationDegree (s + 2))) k x,
        W.eval k (fun j => x ((replicatedPermutation (mixedCorrelationDegree (s + 2)) a).symm j)) = W.eval k x) →
      ∀ G : (Fin (s + 3) → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ,
      (∀ π a b, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) (s + 2) q (G π a b))) →
      ∀ a b, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) (s + 2) ((p + q + e + C) ^ C)
        (W.mixedRootCyclicCorrection N δ G a b)) := by
  obtain ⟨A, _, hroot⟩ := exists_mixedRootCornerCorrection_expansion s
  obtain ⟨B, _, hcyclic⟩ := exists_mixedCyclicDiagonalCorrection_expansion s
  let n := mixedRootTensorExponent s
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((Polynomial.C (n + 1) * (X + 1) + (X + Polynomial.C A) ^ A + X + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro p q e W N δ hδ hq he hinv hsymm G hG a b
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  let v := p + q + e
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hA : (p + q + A) ^ A ≤ (v + A) ^ A :=
    pow_le_pow_left₀ (by positivity) (by dsimp [v]; linarith) A
  have hbound : (tensorPowerBudget n p + (p + q + A) ^ A + e + B) ^ B ≤
      (p + q + e + C) ^ C := by
    have hh : ((n + 1 : ℝ) * (v + 1) + (v + A) ^ A + v + B) ^ B ≤ (v + C) ^ C := by
      simpa [X, Polynomial.eval₂_pow] using hbudget v hv
    apply le_trans _ hh
    apply pow_le_pow_left₀ (by unfold tensorPowerBudget; positivity)
    have hb : tensorPowerBudget n p ≤ (n + 1 : ℝ) * (v + 1) := by
      unfold tensorPowerBudget
      exact mul_le_mul_of_nonneg_left (by dsimp [v]; linarith) (by positivity)
    dsimp only [v] at *
    linarith
  obtain ⟨E⟩ := hcyclic W.mixedIntegrationRoot N δ hδ (by positivity : 0 ≤ (p + q + A) ^ A) he hinv
    (W.mixedRootCornerCorrection G) (hroot W hq hsymm G hG) a b
  exact ⟨E.mono hbound⟩

end Erdos3.NativeMultidegreeNilcharacter

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CoarseSpatialPartitionBudget
noncomputable section
namespace OAI

section

namespace Erdos3

def coarseSpatialReciprocalLog {A : Type*} [Semiring A] (P : A) : A :=
  2 * (P + spatialTupleToleranceLog P) + 8

def coarseSpatialPartitionLog {A : Type*} [Semiring A] (P : A) : A :=
  let R := P + coarseSpatialReciprocalLog P + 4
  R * ((3 * R + 4) * R + 2 * R)

theorem coarseSpatialLogs_nonneg {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ coarseSpatialReciprocalLog P ∧ 0 ≤ coarseSpatialPartitionLog P := by
  have ht := spatialTupleToleranceLog_nonneg hP
  have hL : 0 ≤ coarseSpatialReciprocalLog P := by unfold coarseSpatialReciprocalLog; positivity
  exact ⟨hL, by unfold coarseSpatialPartitionLog; positivity⟩

theorem spatialTupleCoarseMesh_inv_bound (d : ℕ) {G V K ε P : ℝ}
    (hG : 0 ≤ G) (hV : 0 ≤ V) (hK : 0 ≤ K) (hε : 0 < ε) (hP : 0 ≤ P)
    (hd : (d : ℝ) ≤ P) (hGP : G ≤ Real.exp P) (hVP : V ≤ Real.exp P)
    (hKP : K ≤ Real.exp P) (hεP : ε⁻¹ ≤ Real.exp P) :
    (spatialTupleCoarseMesh d G V K ε)⁻¹ ≤ Real.exp (coarseSpatialReciprocalLog P) := by
  have hwidth := spatialTupleEarlyWidth_inv_bound d hG hV hK hε hP hd hGP hVP hKP hεP
  have ht := (spatialTupleTolerance_spec d hG hV hε).1
  have hw := (twoTermErrorWidth_spec hK ht).1
  have hfour : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  unfold spatialTupleCoarseMesh
  rw [inv_div, div_eq_mul_inv]
  calc
    _ ≤ Real.exp 4 * Real.exp (2 * (P + spatialTupleToleranceLog P) + 4) :=
      mul_le_mul hfour hwidth (inv_nonneg.mpr hw.le) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; unfold coarseSpatialReciprocalLog; ring

theorem spatialTupleCoarseMesh_partition_budget (d n : ℕ) {G V K ε μ C P : ℝ}
    (hG : 0 ≤ G) (hV : 0 ≤ V) (hK : 0 ≤ K) (hμ : 0 ≤ μ) (hC : 0 ≤ C)
    (hε : 0 < ε) (hP : 0 ≤ P) (hd : (d : ℝ) ≤ P) (hn : (n : ℝ) ≤ P)
    (hGP : G ≤ Real.exp P) (hVP : V ≤ Real.exp P) (hKP : K ≤ Real.exp P)
    (hεP : ε⁻¹ ≤ Real.exp P) (hμP : μ ≤ Real.exp P)
    (hΓP : μ ^ n ≤ Real.exp P) (hCP : C ≤ Real.exp P) :
    let r := spatialTupleCoarseMesh d G V K ε
    r⁻¹ ≤ Real.exp (coarseSpatialReciprocalLog P) ∧
      (μ ^ n * (intervalSiteCount 4 r : ℝ) ^ n * (μ ^ n * C)) ^ d ≤
        Real.exp (coarseSpatialPartitionLog P) := by
  intro r
  have hri := spatialTupleCoarseMesh_inv_bound d hG hV hK hε hP hd hGP hVP hKP hεP
  refine ⟨hri, ?_⟩
  have hr : 0 < r := (spatialTupleCoarseMesh_spec d hG hV hK hε).1
  have hL := (coarseSpatialLogs_nonneg hP).1
  let R := P + coarseSpatialReciprocalLog P + 4
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hPR : P ≤ R := by dsimp [R]; linarith
  have hLR : coarseSpatialReciprocalLog P ≤ R := by dsimp [R]; linarith
  have hfour : (4 : ℝ) ≤ Real.exp R := by
    have hR4 : 4 ≤ R := by dsimp [R]; linarith
    linarith [Real.add_one_le_exp R]
  have hcount := intervalSiteCount_le_exp (by norm_num : (0 : ℝ) ≤ 4) hr hR hfour
    (by simpa only [one_div] using hri.trans (Real.exp_le_exp.mpr hLR))
  have he := Real.exp_le_exp.mpr hPR
  have hbase := siteCoefficientAllowance_le_exp n hμ (Nat.cast_nonneg _) (pow_nonneg hμ _) hC
    (hμP.trans he) hcount (hΓP.trans he) (hCP.trans he)
  have hpower := vectorSiteAllowance_le_exp d (by positivity) hbase
  apply hpower.trans
  apply Real.exp_le_exp.mpr
  change (d : ℝ) * ((3 * R + 4) * n + 2 * R) ≤ R * ((3 * R + 4) * R + 2 * R)
  gcongr
  · exact hd.trans hPR
  · exact hn.trans hPR

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedDensitySourceFamily
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory Polynomial
open scoped BigOperators Classical NNReal

theorem exists_allocated_projected_density_family (m q : ℕ) :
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
    ∀ [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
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
    let cover := quotientIntegerCover (coefficientIntegerLattice U) d
    let ξ := Measure.pi (fun j => Measure.pi (fun _ : BoundedBooleanJet (Fin q) (j.val + 1) => ν j))
    ∃ g : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin q) (allocatedPrincipalSides B U b S) →
        EuclideanJetLayers U (fun j => BoundedBooleanJet (Fin q) (j.val + 1)) → ℝ,
      (∀ y, Continuous (g y)) ∧ (∀ y z, g y z ∈ Set.Icc (0 : ℝ) cap) ∧
      (∀ y, Integrable (g y) ξ) ∧ (∀ y, (∫ z, g y z ∂ξ) = 1) ∧
      (∀ y, (realDensityMeasure μ (fun z => density (cover z))).map
        (euclideanCoefficientJetMap U (allocatedPhysicalCubeRoot B U b S c x y)
          (allocatedPhysicalCubeDirections B U b S x y)
          (fun j => (Subtype.val : BoundedBooleanJet (Fin q) (j.val + 1) → Finset (Fin q)))) =
            realDensityMeasure ξ (g y)) ∧
      (∀ y, physicalDensityProjection U (allocatedPhysicalCubeRoot B U b S c x y)
        (allocatedPhysicalCubeDirections B U b S x y) d density (g y)) ∧
      ∀ (_hm : (m : ℝ) ≤ P)
        (_hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
        (_hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (_hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
        (_hcount : ∀ j : Fin m,
          (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ P)
        (_hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (_hn : ∀ j, (n j : ℝ) ≤ P)
        (_hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
        (_hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
        (_hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (_hVP : ∀ j, (V j : ℝ) ≤ Real.exp P) (y),
        (∀ {δ : ℝ} (_hδ : 0 < δ) (_hδP : δ⁻¹ ≤ Real.exp P),
        let Q := allocatedJetFourierBudget m q A P
        ∃ (Index : Type) (inst : Fintype Index), let _ := inst
        ∃ (frequency : Index → ∀ j, (Fin q →₀ ℕ) → J j → ℤ) (coeff : Index → ℂ),
          (∀ a j e, e.degree ≤ j.val + 1 → ∀ t, |(frequency a j e t : ℝ)| ≤ Real.exp Q) ∧
          (∑ a, ‖coeff a‖) ≤ Real.exp Q ∧
          ∀ z : CoefficientTorus (K := Fin q) U,
            ‖(g y (standardPhysicalJetMap U z) : ℂ) - coefficientTorusFourierSum U frequency coeff z‖ ≤ δ) ∧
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
          (∑ v ∈ spatialWindow H 4, g y (physicalCubeEuclideanSample U d p hm
              (physicalResidueReconstruction (allocatedPhysicalCubeRoot B U b S c x y₀)
                (allocatedPhysicalCubeDirections B U b S x y₀) base
                (boundedColumnResidueRepresentative stride residue) stride v))) ≤
            (4 * (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin q) × X)) *
              (∏ t, ∏ _i : Unit ⊕ Fin q, H t) := by
  obtain ⟨A, T, hA, hT, hsource⟩ := exists_allocated_projected_reference_jet_mass m q
  refine ⟨A, T, hA, hT, ?_⟩
  intro G _ I _ n B _ J _ U b R σ S c x P hP hG hc hL M hperiod
  obtain ⟨d, hd, hdb, hsource⟩ := hsource B U b S c x hP hG hc hL hperiod
  refine ⟨d, hd, hdb, ?_⟩
  intro _ _ _ _ _ _ hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall μ _ _ ν _ _
    density cap cover ξ
  choose g hgc hgb hgi hgm hglaw hprojection hdata using
    fun y => hsource y hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall μ ν
  refine ⟨g, hgc, hgb, hgi, hgm, hglaw, hprojection, ?_⟩
  intro hm hK hRP hσP hcount hI hn hJ hAP hCP hVP y
  exact hdata y hm hK hRP hσP hcount hI hn hJ hAP hCP hVP

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory Polynomial
open scoped BigOperators Classical NNReal

universe uX

def AllocatedDensitySourceFamilyAt (m dim A T K : ℕ) : Prop :=
    ∀ {G : Type*} [Fintype G] [DecidableEq G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
    (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    {P : ℝ} (_hP : 0 ≤ P) (_hG : (Fintype.card G : ℝ) ≤ P)
    (_hL : (S.value : ℝ) ≤ Real.exp P)
    {M : ℕ} (_hperiod : HasBoundedScalarPeriod (scalarCubeDifferenceMatrix x).mulVecLin.range M),
    ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ Real.exp ((P + A) ^ A) ∧
    ∀ [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (SiteTorus (Finset (Fin dim)) U)] [BorelSpace (SiteTorus (Finset (Fin dim)) U)]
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
    let cover := quotientIntegerCover (coefficientIntegerLattice U) d
    let ξ := Measure.pi (fun j => Measure.pi (fun _ : BoundedBooleanJet (Fin dim) (j.val + 1) => ν j))
    ∃ g : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S) →
        EuclideanJetLayers U (fun j => BoundedBooleanJet (Fin dim) (j.val + 1)) → ℝ,
      (∀ y, Continuous (g y)) ∧ (∀ y z, g y z ∈ Set.Icc (0 : ℝ) cap) ∧
      (∀ y, Integrable (g y) ξ) ∧ (∀ y, (∫ z, g y z ∂ξ) = 1) ∧
      (∀ y, (realDensityMeasure μ (fun z => density (cover z))).map
        (euclideanCoefficientJetMap U (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
          (allocatedPhysicalCubeDirections B U b S x y)
          (fun j => (Subtype.val : BoundedBooleanJet (Fin dim) (j.val + 1) → Finset (Fin dim)))) =
            realDensityMeasure ξ (g y)) ∧
      (∀ y, physicalDensityProjection.{_, _, uX, 0} U (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
        (allocatedPhysicalCubeDirections B U b S x y) d density (g y)) ∧
      ∀ (_hm : (m : ℝ) ≤ P)
        (_hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
        (_hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (_hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
        (_hcount : ∀ j : Fin m,
          (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ P)
        (_hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (_hn : ∀ j, (n j : ℝ) ≤ P)
        (_hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
        (_hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
        (_hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (_hVP : ∀ j, (V j : ℝ) ≤ Real.exp P),
        AllocatedOriginalSourceProjectionAt.{uX} B U b hR hσ S x hb o d g P K ∧
        ∀ y,
        (∀ {δ : ℝ} (_hδ : 0 < δ) (_hδP : δ⁻¹ ≤ Real.exp P),
        let Q := allocatedJetFourierBudget m dim A P
        ∃ (Index : Type) (inst : Fintype Index), let _ := inst
        ∃ (frequency : Index → ∀ j, (Fin dim →₀ ℕ) → J j → ℤ) (coeff : Index → ℂ),
          (∀ a j e, e.degree ≤ j.val + 1 → ∀ t, |(frequency a j e t : ℝ)| ≤ Real.exp Q) ∧
          (∑ a, ‖coeff a‖) ≤ Real.exp Q ∧
          ∀ z : CoefficientTorus (K := Fin dim) U,
            ‖(g y (standardPhysicalJetMap U z) : ℂ) - coefficientTorusFourierSum U frequency coeff z‖ ≤ δ) ∧
        ∀ {X : Type uX} [Fintype X] [DecidableEq X]
          {Pmass : ℝ} (_hQ : allocatedJetFourierBudget m dim A P ≤ Pmass)
          (_hX : (Fintype.card X : ℝ) ≤ Pmass)
          (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ Pmass)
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
            (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0))) ≤ ρ)
          (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
          (base : X → ℤ)
          (residue : ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride),
          let H := trimmedSpatialRootScale τ N stride
          (∑ v ∈ spatialWindow H 4, g y (physicalCubeEuclideanSample U d p hm
              (physicalResidueReconstruction (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y₀)
                (allocatedPhysicalCubeDirections B U b S x y₀) base
                (boundedColumnResidueRepresentative stride residue) stride v))) ≤
            (4 * (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X)) *
              (∏ t, ∏ _i : Unit ⊕ Fin dim, H t)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

universe uX

theorem exists_allocated_density_source_family (m dim : ℕ) :
    ∃ A T K : ℕ, 2 ≤ A ∧ 2 ≤ T ∧ 2 ≤ K ∧ AllocatedDensitySourceFamilyAt.{uX} m dim A T K := by
  obtain ⟨A, T, hA, hT, hfamily⟩ := exists_allocated_projected_density_family m dim
  obtain ⟨K, hK, hprojection⟩ := exists_allocated_original_source_projection.{uX} m dim
  refine ⟨A, T, K, hA, hT, hK, ?_⟩
  unfold AllocatedDensitySourceFamilyAt
  intro G _ _ I _ _ n B _ _ J _ U b R σ S x P hP hG hL M hperiod
  obtain ⟨d, hd, hdb, hfamily⟩ := hfamily B U b S (fun _ => 0) x hP hG
    (fun _ => by simpa only [Int.cast_zero, abs_zero] using (Real.exp_pos P).le) hL hperiod
  refine ⟨d, hd, hdb, ?_⟩
  intro _ _ _ _ _ _ hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall μ _ _ ν _ _
    density cap cover ξ
  obtain ⟨g, hgc, hgb, hgi, hgm, hglaw, hproject, hdata⟩ :=
    hfamily hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall μ ν
  refine ⟨g, hgc, hgb, hgi, hgm, hglaw, hproject, ?_⟩
  intro hm hvars hRP hσP hcount hI hn hJ hAP hCP hVP
  refine ⟨?_, fun y => hdata hm hvars hRP hσP hcount hI hn hJ hAP hCP hVP y⟩
  exact hprojection B U b S x hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall
    hP hm hvars hL hRP hσP hcount hI hn hJ hAP hCP hVP hperiod d g hproject

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.SharedWidthNormalizedTupleSideBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open BooleanCubeKernel
open scoped NNReal

noncomputable def normalizedTupleLateBudget (X N : Type*) [Fintype X] [Fintype N]
    {G : Type*} [Fintype G] {q : ℕ} (s : Fin q ↪ G) (p E l : ℝ) : ℝ :=
  let j := Fintype.card (Unit ⊕ Fin q)
  let d := Fintype.card (UnselectedColumn s ⊕ N)
  spatialDiscretizationLog j d p l + anisotropicSpatialMeshLog j d p l +
    (p ^ 3 + anisotropicSpatialCapLog p +
      2 * spatialProfileLog j (Fintype.card (UnselectedColumn s)) p + l + 1) +
    spatialTupleToleranceLog (anisotropicTupleEarlyBudget N s p (E + 3)) + E + 3 + 2 * l +
    Fintype.card (Option (G ⊕ N)) + Fintype.card (Option (G ⊕ N) × X) + Fintype.card N + 40

theorem normalizedTupleLateParameters_bound (X N : Type*) [Fintype X] [Fintype N]
    {G : Type*} [Fintype G] {q M : ℕ} (s : Fin q ↪ G)
    {p E l C₀ W Cg Centry : ℝ} (hp : 0 ≤ p) (hE : 0 ≤ E) (hl : 0 ≤ l)
    (hM : 0 < M) (hMp : (M : ℝ) ≤ Real.exp p)
    (hq : (Fintype.card (Unit ⊕ Fin q) : ℝ) ≤ p)
    (hG : (Fintype.card G : ℝ) ≤ p) (hX : (Fintype.card X : ℝ) ≤ p)
    (hC₀ : 0 ≤ C₀) (hW : 0 ≤ W) (hCentry : 0 ≤ Centry)
    (hC₀l : C₀ ≤ Real.exp l) (hWl : W ≤ Real.exp l) (hCgl : Cg ≤ Real.exp l)
    (hCentryl : Centry ≤ Real.exp l) (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp l) :
    let P := normalizedTupleLateBudget X N s p E l
    let δ := normalizedTupleRadius X s M p E W
    let mesh := δ / 4
    let ρ := normalizedTupleResolution X N s M p E C₀ W Cg Centry
    δ⁻¹ ≤ Real.exp (3 * P + 8) ∧ mesh⁻¹ ≤ Real.exp (3 * P + 8) ∧
      ρ ≤ Real.exp (3 * P + 8) := by
  intro P δ mesh ρ
  let j := Fintype.card (Unit ⊕ Fin q)
  let d := Fintype.card (UnselectedColumn s ⊕ N)
  let Alog := spatialDiscretizationLog j d p l
  let Tlog := anisotropicSpatialMeshLog j d p l
  let Klog := p ^ 3 + anisotropicSpatialCapLog p +
    2 * spatialProfileLog j (Fintype.card (UnselectedColumn s)) p + l + 1
  let tlog := spatialTupleToleranceLog (anisotropicTupleEarlyBudget N s p (E + 3))
  let n₁ : ℝ := Fintype.card (Option (G ⊕ N))
  let n₂ : ℝ := Fintype.card (Option (G ⊕ N) × X)
  let n₃ : ℝ := Fintype.card N
  have hearly := anisotropicTupleEarlyBudget_bounds N s hp (by linarith : 0 ≤ E + 3)
  have hAlog : 0 ≤ Alog := by
    have := spatialProfileLog_nonneg j d hp
    dsimp [Alog, spatialDiscretizationLog]
    positivity
  have hTlog : 0 ≤ Tlog := by
    have := spatialProfileLog_nonneg j d hp
    dsimp [Tlog, anisotropicSpatialMeshLog]
    positivity
  have hKlog : 0 ≤ Klog := by
    have := anisotropicSpatialCapLog_nonneg hp
    have := spatialProfileLog_nonneg j (Fintype.card (UnselectedColumn s)) hp
    dsimp [Klog]
    positivity
  have htlog : 0 ≤ tlog := spatialTupleToleranceLog_nonneg hearly.1
  have hn₁ : 0 ≤ n₁ := Nat.cast_nonneg _
  have hn₂ : 0 ≤ n₂ := Nat.cast_nonneg _
  have hn₃ : 0 ≤ n₃ := Nat.cast_nonneg _
  have hPeq : P = Alog + Tlog + Klog + tlog + E + 3 + 2 * l + n₁ + n₂ + n₃ + 40 := rfl
  have hP : 0 ≤ P := by rw [hPeq]; positivity
  have hAP : Alog ≤ P := by linarith
  have hKP : Klog ≤ P := by linarith
  have htP : tlog ≤ P := by linarith
  have hEP : E + 3 ≤ P := by linarith
  have hTP : Tlog + l + n₁ + 10 ≤ P := by linarith
  have hQP : 2 * l + n₂ + 24 ≤ P := by linarith
  have hDP : l + n₃ + 2 ≤ P := by linarith
  have hε : 0 < normalizedSpatialShare E / 2 := half_pos (Real.exp_pos _)
  have hεE : (normalizedSpatialShare E / 2)⁻¹ ≤ Real.exp (E + 3) := by
    unfold normalizedSpatialShare
    rw [inv_div, div_eq_mul_inv, ← Real.exp_neg, neg_neg]
    calc
      _ ≤ Real.exp 1 * Real.exp (E + 2) := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have ht : 0 < normalizedTupleTolerance X p E :=
    (spatialTupleTolerance_spec (Fintype.card X) (Real.exp_nonneg _) (Real.exp_nonneg _) hε).1
  have hit : (normalizedTupleTolerance X p E)⁻¹ ≤ Real.exp P := by
    have h := spatialTupleTolerance_inv_bound (Fintype.card X) (Real.exp_nonneg _)
      (Real.exp_nonneg _) hε hearly.1 (hX.trans hearly.2.1)
      (Real.exp_le_exp.mpr hearly.2.2.1) (Real.exp_le_exp.mpr hearly.2.2.2.1)
      (hεE.trans (Real.exp_le_exp.mpr hearly.2.2.2.2.2))
    exact h.trans (Real.exp_le_exp.mpr htP)
  have hA := (anisotropicSpatialDiscretizationCost_le_exp N s hp hMp hC₀ hC₀l).trans
    (Real.exp_le_exp.mpr hAP)
  have hκ : 0 ≤ 1 / (M : ℝ) := (one_div_pos.mpr (Nat.cast_pos.mpr hM)).le
  have hlip0 := anisotropicSpatialDensityLip_nonneg s hκ
  have hK : Real.exp (p ^ 3) * (anisotropicSpatialDensityLip s (1 / (M : ℝ)) * (1 + W)) ≤ Real.exp P := by
    calc
      _ ≤ Real.exp (p ^ 3) *
          (Real.exp (anisotropicSpatialCapLog p + 2 * spatialProfileLog j (Fintype.card (UnselectedColumn s)) p) *
            Real.exp (l + 1)) := by
        gcongr
        · exact anisotropicSpatialDensityLip_le_exp s hp hM hMp hq hG
        · exact one_add_le_exp_succ hl hWl
      _ = Real.exp Klog := by simp only [← Real.exp_add]; congr 1; dsimp [Klog]; ring
      _ ≤ _ := Real.exp_le_exp.mpr hKP
  have hn₁exp : n₁ ≤ Real.exp n₁ := by linarith [Real.add_one_le_exp n₁]
  have hn₂exp : n₂ ≤ Real.exp n₂ := by linarith [Real.add_one_le_exp n₂]
  have hn₃exp : n₃ ≤ Real.exp n₃ := by linarith [Real.add_one_le_exp n₃]
  have hprof : 8 * (probabilityProfileLipschitz : ℝ) ≤ Real.exp (l + 8) := by
    calc
      _ ≤ Real.exp 8 * Real.exp l := by gcongr; linarith [Real.add_one_le_exp (8 : ℝ)]
      _ = _ := by rw [← Real.exp_add, add_comm]
  have hshift : 2 * n₁ * (2 * Centry) ≤ Real.exp (l + n₁ + 4) := by
    calc
      _ = 4 * n₁ * Centry := by ring
      _ ≤ Real.exp 4 * Real.exp n₁ * Real.exp l := by gcongr; linarith [Real.add_one_le_exp (4 : ℝ)]
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hT : anisotropicSpatialMeshThreshold s N C₀ + 8 * probabilityProfileLipschitz +
      2 * n₁ * (2 * Centry) ≤ Real.exp P := by
    have h₁ := (anisotropicSpatialMeshThreshold_le_exp N s hp hC₀ hC₀l).trans
      (Real.exp_le_exp.mpr (show Tlog ≤ Tlog + l + n₁ + 8 by linarith))
    have h₂ := hprof.trans (Real.exp_le_exp.mpr (show l + 8 ≤ Tlog + l + n₁ + 8 by linarith))
    have h₃ := hshift.trans (Real.exp_le_exp.mpr (show l + n₁ + 4 ≤ Tlog + l + n₁ + 8 by linarith))
    calc
      _ ≤ 3 * Real.exp (Tlog + l + n₁ + 8) := by linarith
      _ ≤ Real.exp 2 * Real.exp (Tlog + l + n₁ + 8) := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (2 : ℝ)]) (Real.exp_pos _).le
      _ = Real.exp (Tlog + l + n₁ + 10) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr hTP
  have hQ : Cg * (24 * probabilityProfileLipschitz * n₂) ≤ Real.exp P := by
    calc
      _ ≤ Real.exp l * (Real.exp 24 * Real.exp l * Real.exp n₂) := by
        gcongr
        linarith [Real.add_one_le_exp (24 : ℝ)]
      _ = Real.exp (2 * l + n₂ + 24) := by simp only [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr hQP
  have hD : n₃ * (2 * Centry) ≤ Real.exp P := by
    calc
      _ ≤ Real.exp n₃ * (Real.exp 2 * Real.exp l) := by gcongr; linarith [Real.add_one_le_exp (2 : ℝ)]
      _ = Real.exp (l + n₃ + 2) := by simp only [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr hDP
  exact spatialTupleLateParameters_bound (anisotropicSpatialDiscretizationCost_nonneg N s M hC₀)
    (by positivity) ht hε hP hA hK hT hQ hD hit (hεE.trans (Real.exp_le_exp.mpr hEP))

end Erdos3

end

section

namespace Erdos3

open BooleanCubeKernel
open scoped NNReal

noncomputable def normalizedTupleWidthLog (N : Type*) [Fintype N]
    {G : Type*} [Fintype G] {q : ℕ} (s : Fin q ↪ G) (p E : ℝ) : ℝ :=
  let Q := anisotropicTupleEarlyBudget N s p (E + 3)
  2 * (Q + spatialTupleToleranceLog Q) + 4

noncomputable def normalizedTupleSideLog (X N : Type*) [Fintype X] [Fintype N]
    {G : Type*} [Fintype G] {q : ℕ} (s : Fin q ↪ G) (p E l : ℝ) : ℝ :=
  3 * normalizedTupleLateBudget X N s p E l + normalizedTupleWidthLog N s p E + 3 * l + 17

theorem spatialSize_of_log_bounds {W q ρ ξ τ N R B l : ℝ}
    (hW : 0 ≤ W) (hq : 0 ≤ q) (hρ : 0 ≤ ρ) (hξ : 0 < ξ) (hτ : 0 < τ) (hl : 0 ≤ l)
    (hWl : W ≤ Real.exp l) (hql : q ≤ Real.exp l) (hρR : ρ ≤ Real.exp R)
    (hξB : ξ⁻¹ ≤ Real.exp B) (hτl : τ⁻¹ ≤ Real.exp l)
    (hN : Real.exp (R + B + 3 * l + 9) ≤ N) :
    8 * (1 + W) * q * ρ ≤ (ξ * τ) * N := by
  have hs : 8 * (1 + W) * q * ρ * ξ⁻¹ * τ⁻¹ ≤ N := by
    calc
      _ ≤ Real.exp 8 * Real.exp (l + 1) * Real.exp l * Real.exp R * Real.exp B * Real.exp l := by
        gcongr
        · linarith [Real.add_one_le_exp (8 : ℝ)]
        · exact one_add_le_exp_succ hl hWl
      _ = Real.exp (R + B + 3 * l + 9) := by simp only [← Real.exp_add]; congr 1; ring
      _ ≤ _ := hN
  have hs' : (8 * (1 + W) * q * ρ) / (ξ * τ) ≤ N := by
    simpa only [div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm] using hs
  simpa only [mul_comm N] using (div_le_iff₀ (mul_pos hξ hτ)).mp hs'

theorem normalizedTupleSpatialSize (X N : Type*) [Fintype X] [Fintype N]
    {G : Type*} [Fintype G] {q m M : ℕ} (s : Fin q ↪ G)
    {p E l C₀ W Cg Centry stride τ side : ℝ}
    (hp : 0 ≤ p) (hE : 0 ≤ E) (hl : 0 ≤ l) (hM : 0 < M)
    (hm : ((m + 1 : ℕ) : ℝ) ≤ p) (hq : ((q + 1 : ℕ) : ℝ) ≤ p)
    (hG : (Fintype.card G : ℝ) ≤ p) (hX : (Fintype.card X : ℝ) ≤ p)
    (hMp : (M : ℝ) ≤ Real.exp p)
    (hC₀ : 0 ≤ C₀) (hW : 0 ≤ W) (hCg : 0 ≤ Cg) (hCentry : 0 ≤ Centry)
    (hC₀l : C₀ ≤ Real.exp l) (hWl : W ≤ Real.exp l) (hCgl : Cg ≤ Real.exp l)
    (hCentryl : Centry ≤ Real.exp l) (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp l)
    (hstride : 0 ≤ stride) (hstridel : stride ≤ Real.exp l) (hτ : 0 < τ) (hτl : τ⁻¹ ≤ Real.exp l)
    (hside : Real.exp (normalizedTupleSideLog X N s p E l) ≤ side) :
    8 * (1 + W) * stride * normalizedTupleResolution X N s M p E C₀ W Cg Centry ≤
      (normalizedTupleNarrowWidth X N s M p E * τ) * side := by
  obtain ⟨hξ, _, hξlog, hc⟩ := normalizedTupleSpatialChoices (N := N) (X := X)
    (m := m) s hM hp hE hm hq hG hX hMp
  have hρ := (hc (C₀ := C₀) (W := W) (L := 1 + W) (Cg := Cg) (Centry := Centry)
    (growth := 1) hC₀ hW (by linarith) hCg hCentry (Real.one_le_exp hp) (by linarith)).2.2.2.1
  have hq' : (Fintype.card (Unit ⊕ Fin q) : ℝ) ≤ p := by
    simpa only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Nat.add_comm 1] using hq
  have hlate := normalizedTupleLateParameters_bound X N s hp hE hl hM hMp hq' hG hX
    hC₀ hW hCentry hC₀l hWl hCgl hCentryl hprofile
  apply spatialSize_of_log_bounds hW hstride hρ.le hξ hτ hl hWl hstridel hlate.2.2 hξlog hτl
  convert hside using 1
  unfold normalizedTupleSideLog normalizedTupleWidthLog
  congr 1
  ring

end Erdos3

end

section

namespace Erdos3

open BooleanCubeKernel
open scoped NNReal

noncomputable def sharedWidthNormalizedTupleSideLog (X N : Type*) [Fintype X] [Fintype N]
    {G : Type*} [Fintype G] {q : ℕ} (s : Fin q ↪ G) (p E l Bξ : ℝ) : ℝ :=
  3 * normalizedTupleLateBudget X N s p E l + Bξ + 3 * l + 17

theorem sharedWidthNormalizedTupleSpatialSize (X N : Type*) [Fintype X] [Fintype N]
    {G : Type*} [Fintype G] {q m M : ℕ} (s : Fin q ↪ G)
    {p E l C₀ W Cg Centry stride ξ Bξ τ side : ℝ}
    (hp : 0 ≤ p) (hE : 0 ≤ E) (hl : 0 ≤ l) (hM : 0 < M)
    (hm : ((m + 1 : ℕ) : ℝ) ≤ p) (hq : ((q + 1 : ℕ) : ℝ) ≤ p)
    (hG : (Fintype.card G : ℝ) ≤ p) (hX : (Fintype.card X : ℝ) ≤ p)
    (hMp : (M : ℝ) ≤ Real.exp p)
    (hC₀ : 0 ≤ C₀) (hW : 0 ≤ W) (hCg : 0 ≤ Cg) (hCentry : 0 ≤ Centry)
    (hC₀l : C₀ ≤ Real.exp l) (hWl : W ≤ Real.exp l) (hCgl : Cg ≤ Real.exp l)
    (hCentryl : Centry ≤ Real.exp l) (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp l)
    (hstride : 0 ≤ stride) (hstridel : stride ≤ Real.exp l) (hτ : 0 < τ) (hτl : τ⁻¹ ≤ Real.exp l)
    (hξ : 0 < ξ) (hξB : ξ⁻¹ ≤ Real.exp Bξ)
    (hside : Real.exp (sharedWidthNormalizedTupleSideLog X N s p E l Bξ) ≤ side) :
    8 * (1 + W) * stride * normalizedTupleResolution X N s M p E C₀ W Cg Centry ≤
      (ξ * τ) * side := by
  obtain ⟨_, _, _, hc⟩ := normalizedTupleSpatialChoices (N := N) (X := X)
    (m := m) s hM hp hE hm hq hG hX hMp
  have hρ := (hc (C₀ := C₀) (W := W) (L := 1 + W) (Cg := Cg) (Centry := Centry)
    (growth := 1) hC₀ hW (by linarith) hCg hCentry (Real.one_le_exp hp) (by linarith)).2.2.2.1
  have hq' : (Fintype.card (Unit ⊕ Fin q) : ℝ) ≤ p := by
    simpa only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Nat.add_comm 1] using hq
  have hlate := normalizedTupleLateParameters_bound X N s hp hE hl hM hMp hq' hG hX
    hC₀ hW hCentry hC₀l hWl hCgl hCentryl hprofile
  apply spatialSize_of_log_bounds hW hstride hρ.le hξ hτ hl hWl hstridel hlate.2.2 hξB hτl
  convert hside using 1
  unfold sharedWidthNormalizedTupleSideLog
  congr 1
  ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedNormalizedScaleChoice
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

noncomputable def allocatedNormalizedInitialScale (m : ℕ) (p Pc E T : ℝ) : ℕ :=
  ⌈Real.exp (allocatedNormalizedInitialLog m p Pc E T)⌉₊

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)

noncomputable def allocatedNormalizedScale (p Pc E T : ℝ) :
    LayerSamplerScale (G := G) B U b R σ :=
  selectedLayerSamplerScale (G := G) B U b R σ hR hσ (allocatedNormalizedInitialScale m p Pc E T)

theorem allocatedNormalizedScale_lower (p Pc E T : ℝ) :
    Real.exp (allocatedNormalizedInitialLog m p Pc E T) ≤
      ((allocatedNormalizedScale (G := G) B U b hR hσ p Pc E T).value : ℝ) :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr
    (selectedLayerSamplerScale_bounds (G := G) B U b R σ hR hσ
      (allocatedNormalizedInitialScale m p Pc E T)).1)

theorem allocatedNormalizedScale_upper {p Pc E T : ℝ}
    (hp : 0 ≤ p) (hPc : 0 ≤ Pc) (hE : 0 ≤ E) (hT : 0 ≤ T)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hn : ∀ j, (n j : ℝ) ≤ p)
    (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp Pc) (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp Pc) :
    ((allocatedNormalizedScale (G := G) B U b hR hσ p Pc E T).value : ℝ) ≤
      Real.exp (allocatedNormalizedScaleLog m p Pc E T) := by
  obtain ⟨_, hm, hpD, _, hcount, _, _, _, hprofile⟩ := allocatedComparisonDimension_bounds m hp
  obtain ⟨hL, hQ, hDQ, hPcQ, hLQ, _⟩ := allocatedNormalizedScaleBudget_bounds m hp hPc hE hT
  let Q := allocatedNormalizedScaleInput m p Pc E T
  have hmQ : (m : ℝ) ≤ Q :=
    (Nat.cast_le.mpr (Nat.le_succ m)).trans (hm.trans hDQ)
  have hA : (probabilityProfileLipschitz : ℝ) ≤ Real.exp Q :=
    (probabilityProfileLipschitz_le_comparisonProfileBound.trans (hprofile.trans hDQ)).trans
      (by linarith [Real.add_one_le_exp Q])
  have hL₀ : (allocatedNormalizedInitialScale m p Pc E T : ℝ) ≤ Real.exp Q :=
    (natCeil_le_exp_succ_of_le hL le_rfl).trans (Real.exp_le_exp.mpr hLQ)
  exact selectedLayerSamplerScale_exp_bound (G := G) B U b R σ hR hσ _ hQ hmQ
    (fun j => (hn j).trans (hpD.trans hDQ))
    (fun j => (hRi j).trans (Real.exp_le_exp.mpr hPcQ))
    (fun j => (hσi j).trans (Real.exp_le_exp.mpr hPcQ))
    (fun j => (boundedCoefficientExponent_card_le_geometricSiteBudget m 0
      (Nat.succ_le_of_lt j.isLt) hp hvars).trans (hcount.trans hDQ)) hA hL₀

theorem allocatedNormalizedScale_ready
    {α : Type*} [Fintype α] {O : Fin m → Type*} [∀ j, Fintype (O j)]
    (rows : ∀ j, O j → Finset α) (hq : Fintype.card α ≤ m + 1)
    (hinj : ∀ j, Function.Injective (rows j)) (X : Type*) [Fintype X]
    {p Pc E T : ℝ} (hp : 0 ≤ p) (hPc : 0 ≤ Pc) (hE : 0 ≤ E) (hT : 0 ≤ T)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (hX : (Fintype.card X : ℝ) ≤ p) :
    Real.exp (allocatedRefinedJointLengthLog (G := G) B α O Pc
      (allocatedCoefficientAccuracyLog m p (E + 3))
      ((m + 1 : ℕ) * Pc + Fintype.card X * T)) ≤
        ((allocatedNormalizedScale (G := G) B U b hR hσ p Pc E T).value : ℝ) :=
  (Real.exp_le_exp.mpr (allocatedRefinedLengthLog_le_normalizedInitial B rows hq hinj X
    hp hPc hE hT hvars hI hn hX)).trans
      (allocatedNormalizedScale_lower (G := G) B U b hR hσ p Pc E T)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.AllocatedProjectedFourierData
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel MeasureTheory
open scoped BigOperators Classical NNReal

variable {m q : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (C V : Fin m → ℝ≥0) (d : ℕ)
variable (g : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin q) (allocatedPrincipalSides B U b S) →
  EuclideanJetLayers U (fun j => BoundedBooleanJet (Fin q) (j.val + 1)) → ℝ)

def allocatedProjectedFourierData (A : ℕ) (P : ℝ) : Prop :=
    (d : ℝ) ≤ Real.exp (allocatedJetFourierBudget m q A P) ∧
    ∀ (_hm : (m : ℝ) ≤ P)
        (_hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
        (_hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (_hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
        (_hcount : ∀ j : Fin m,
          (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ P)
        (_hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (_hn : ∀ j, (n j : ℝ) ≤ P)
        (_hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
        (_hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
        (_hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (_hVP : ∀ j, (V j : ℝ) ≤ Real.exp P) (y),
        ∀ {δ : ℝ} (_hδ : 0 < δ) (_hδP : δ⁻¹ ≤ Real.exp P),
        let Q := allocatedJetFourierBudget m q A P
        ∃ (Index : Type) (inst : Fintype Index), let _ := inst
        ∃ (frequency : Index → ∀ j, (Fin q →₀ ℕ) → J j → ℤ) (coeff : Index → ℂ),
          (∀ a j e, e.degree ≤ j.val + 1 → ∀ t, |(frequency a j e t : ℝ)| ≤ Real.exp Q) ∧
          (∑ a, ‖coeff a‖) ≤ Real.exp Q ∧
          ∀ z : CoefficientTorus (K := Fin q) U,
            ‖(g y (standardPhysicalJetMap U z) : ℂ) - coefficientTorusFourierSum U frequency coeff z‖ ≤ δ

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AllocatedUniformMixtureProjection
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel MeasureTheory
open scoped BigOperators Classical NNReal

universe uX

theorem exists_allocated_uniform_mixture_projection (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {G : Type*} [Fintype G] [DecidableEq G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
    [DecidableEq (LayerSamplerVariables G I n B)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
    (c : LayerSamplerVariables G I n B → ℤ) (x : G → IntegerScalarCubeBox (Fin q) S.value)
    (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (C Vcap : Fin m → ℝ≥0)
    (_hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j) z‖ ≤ C j * ‖z‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ≤ Vcap j)
    (_hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm z‖ ≤ Cinv j * ‖z‖)
    (_hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    {P W : ℝ} (_hP : 0 ≤ P) (_hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (_hW : 0 ≤ W) (_hbudget : allocatedPhysicalRootBudget B U basis S c ≤ W)
    (_hWP : W ≤ Real.exp P) (_hL : (S.value : ℝ) ≤ Real.exp P)
    (_hm : (m : ℝ) ≤ P)
    (_hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (_hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (_hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ P)
    (_hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (_hn : ∀ j, (n j : ℝ) ≤ P)
    (_hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (_hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (_hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (_hVP : ∀ j, (Vcap j : ℝ) ≤ Real.exp P)
    {M : ℕ} (_hperiod : HasBoundedScalarPeriod (scalarCubeDifferenceMatrix x).mulVecLin.range M)
    {X : Type uX} [Fintype X] [DecidableEq X]
    (_hX : (Fintype.card X : ℝ) ≤ P)
    (_hdim : (Fintype.card (Option (LayerSamplerVariables G I n B) × X) : ℝ) ≤ P)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j) (base : X → ℤ)
    (stride : X → ℕ) (_hs : ∀ d, 0 < stride d) (_hsP : ∀ d, (stride d : ℝ) ≤ Real.exp P)
    {τ ξ ε : ℝ} (_hτ : 0 < τ) (_hτP : τ⁻¹ ≤ Real.exp P)
    (_hξ : 0 < ξ) (_hξ1 : ξ ≤ 1) (_hξP : ξ⁻¹ ≤ Real.exp P)
    (_hε : 0 < ε) (_hεP : ε⁻¹ ≤ Real.exp P)
    (N : X → ℕ) (_hsize : ∀ d, Real.exp ((P + A) ^ A) ≤ (N d : ℝ))
    {rank : ℝ} (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun d => (N d : ℝ)) rank (U j) (p j))
    (_hRank : Real.exp ((P + A) ^ A) ≤ rank)
    (test : Finset (Fin q) → (X → ℝ) → ℂ) (_htest : ∀ s v, ‖test s v‖ ≤ 1)
    (T : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)) (_hT : T.Nonempty),
    let density := allocatedCoefficientDensity B U basis hb o hR hσ S
    ∀ (D : ℕ)
    (f : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin q) (allocatedPrincipalSides B U basis S) →
      EuclideanJetLayers U (fun j : Fin m => BoundedBooleanJet (Fin q) (j.val + 1)) → ℝ)
    (_hproject : ∀ y, physicalDensityProjection.{_, _, uX, 0} U
      (allocatedPhysicalCubeRoot B U basis S c x y)
      (allocatedPhysicalCubeDirections B U basis S x y) D density (f y))
    {η : ℝ} (_hη : 0 < η) (_hηP : η⁻¹ ≤ Real.exp P)
    {Z : ℝ} (_hZnorm : 0 < Z),
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    ∀ (hV : ∀ z, 0 < V z) (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride T V z),
    let law := principalTupleWeights (α := Fin q) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)
    let source := fun y => ∑' z,
      ((selectedResidueSmoothPMF stride T V hV hmass z).toReal : ℂ) *
        (physicalCubeSiteTest test (physicalCubeRootDifferences
          (allocatedPhysicalCubeRoot B U basis S c x y)
          (allocatedPhysicalCubeDirections B U basis S x y) base z) *
          (density (affineSampleCoefficientTorus U
            (fun j => translate (fun t => (base t : ℝ)) (p j))
            (fun j => coefficients_translate_mem (U j) (fun t => (base t : ℝ)) (p j) (hm j))
            (fun k t => (z (k, t) : ℝ))) : ℂ))
    let projected := fun y => ∑' z,
      ((selectedResidueSmoothPMF stride T V hV hmass z).toReal : ℂ) *
        physicalCubePositiveTest U D p hm (f y) test (physicalCubeRootDifferences
          (allocatedPhysicalCubeRoot B U basis S c x y)
          (allocatedPhysicalCubeDirections B U basis S x y) base z)
    ‖law.complexMean source / (Z : ℂ) - law.complexMean projected / (Z : ℂ)‖ ≤ (2 * η + ε) / Z := by
  obtain ⟨A₀, _, hprojection⟩ := exists_allocated_mixture_density_projection m q
  obtain ⟨b, _, hfourierBound⟩ := exists_allocatedFourierOutputBudget_bound m
  obtain ⟨A, hA, hbudget⟩ := exists_natPolynomial_eval_budget
    (((Polynomial.X + Polynomial.C b) ^ b + Polynomial.X + Polynomial.C A₀) ^ A₀)
  refine ⟨A, hA, ?_⟩
  intro G _ _ I _ _ n B _ _ _ J _ U basis R σ S c x hb o hR hσ C Vcap hC hV hσ1
    Cinv hCinv hchart hsmall P W hP hK hW hroot hWP hL hm₀ hRP hσP hcount hI hn hJ
    hAP hCP hVP M hperiod X _ _ hX hdim p hp hm base stride hs hsP
    τ ξ ε hτ hτP hξ hξ1 hξP hε hεP N hsize rank hrank hRank test htest T hT
    density D f hproject η hη hηP Z hZnorm V hVpos hmass law source projected
  let Q := allocatedFourierOutputBudget m P + P
  have hlog := allocatedFourierLogBudget_nonneg m hP
  have hF0 : 0 ≤ allocatedFourierOutputBudget m P := by
    unfold allocatedFourierOutputBudget
    positivity
  have hPQ : P ≤ Q := le_add_of_nonneg_left hF0
  have hFQ : allocatedFourierOutputBudget m P ≤ Q := le_add_of_nonneg_right hP
  have hQ : 0 ≤ Q := hP.trans hPQ
  have hcost : (Q + A₀) ^ A₀ ≤ (P + A) ^ A := by
    calc
      _ ≤ ((P + b) ^ b + P + A₀) ^ A₀ :=
        pow_le_pow_left₀ (by positivity) (by dsimp [Q]; linarith [hfourierBound P hP]) A₀
      _ ≤ _ := by simpa [Polynomial.eval₂_pow] using hbudget P hP
  obtain ⟨F, inst, frequency, coeff, _, hfrequency, hcoeff, happrox⟩ :=
    exists_allocated_coefficient_uniform_fourier B U basis hb o S C Vcap hC hV
      hR hσ hσ1 Cinv hCinv hchart hsmall hP hm₀ hK hRP hσP hcount hI hn hJ
      hAP hL hCP hVP hη hηP
  let _ := inst
  have houtputs := allocatedFourierOutputBudget_dominates m hP
  have he := Real.exp_le_exp.mpr hPQ
  exact hprojection B U basis S c x hQ (hK.trans hPQ) hW hroot (hWP.trans he) (hL.trans he)
    hperiod (hX.trans hPQ) (hdim.trans hPQ) frequency
    (fun a j e he' t => (hfrequency a j e he' t).trans
      (Real.exp_le_exp.mpr (houtputs.2.1.trans hFQ))) coeff
    (hcoeff.trans (Real.exp_le_exp.mpr (houtputs.2.2.trans hFQ))) p hp hm base stride hs
    (fun t => (hsP t).trans he) hτ (hτP.trans he) hξ hξ1 (hξP.trans he)
    hε (hεP.trans he) N (fun t => (Real.exp_le_exp.mpr hcost).trans (hsize t)) hrank
    ((Real.exp_le_exp.mpr hcost).trans hRank) test htest T hT density D f hproject
    hη.le happrox hZnorm hVpos hmass

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AllocatedOriginalDensityProjectionLaw
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

universe uX

theorem exists_allocated_original_density_projection_law (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {G : Type*} [Fintype G] [DecidableEq G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
    [DecidableEq (LayerSamplerVariables G I n B)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (basis : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
    (c : LayerSamplerVariables G I n B → ℤ) (x : G → IntegerScalarCubeBox (Fin q) S.value)
    (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (C V : Fin m → ℝ≥0)
    (_hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j) z‖ ≤ C j * ‖z‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ≤ V j)
    (_hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm z‖ ≤ Cinv j * ‖z‖)
    (_hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    {P W : ℝ} (_hP : 0 ≤ P) (_hm : (m : ℝ) ≤ P)
    (_hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (_hW : 0 ≤ W) (_hbudget : allocatedPhysicalRootBudget B U basis S c ≤ W)
    (_hWP : W ≤ Real.exp P) (_hL : (S.value : ℝ) ≤ Real.exp P)
    (_hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (_hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (_hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ P)
    (_hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (_hn : ∀ j, (n j : ℝ) ≤ P)
    (_hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (_hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (_hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (_hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    {M : ℕ} (_hperiod : HasBoundedScalarPeriod (scalarCubeDifferenceMatrix x).mulVecLin.range M)
    {X : Type uX} [Fintype X] [DecidableEq X]
    (_hX : (Fintype.card X : ℝ) ≤ P)
    (_hdim : (Fintype.card (Option (LayerSamplerVariables G I n B) × X) : ℝ) ≤ P)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j) (base : X → ℤ)
    (stride : X → ℕ) (_hs : ∀ d, 0 < stride d) (_hsP : ∀ d, (stride d : ℝ) ≤ Real.exp P)
    {τ ξ : ℝ} (_hτ : 0 < τ) (_hτP : τ⁻¹ ≤ Real.exp P)
    (_hξ : 0 < ξ) (_hξ1 : ξ ≤ 1) (_hξP : ξ⁻¹ ≤ Real.exp P)
    (N : X → ℕ) (_hsize : ∀ d, Real.exp ((P + A) ^ A) ≤ (N d : ℝ))
    {rank : ℝ} (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun d => (N d : ℝ)) rank (U j) (p j))
    (_hRank : Real.exp ((P + A) ^ A) ≤ rank)
    (test : Finset (Fin q) → (X → ℝ) → ℂ) (_htest : ∀ s v, ‖test s v‖ ≤ 1)
    (T : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)) (_hT : T.Nonempty)
    (D : ℕ)
    (f : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin q) (allocatedPrincipalSides B U basis S) →
      EuclideanJetLayers U (fun j : Fin m => BoundedBooleanJet (Fin q) (j.val + 1)) → ℝ),
    let density := allocatedCoefficientDensity B U basis hb o hR hσ S
    ∀ (_hproject : ∀ y, physicalDensityProjection.{_, _, uX, 0} U
      (allocatedPhysicalCubeRoot B U basis S c x y)
      (allocatedPhysicalCubeDirections B U basis S x y) D density (f y))
    {Z : ℝ} (_hZ : 0 < Z) (_hZi : Z⁻¹ ≤ Real.exp P),
    let widths := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    ∀ (hwidths : ∀ z, 0 < widths z) (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride T widths z),
    ∀ law : FiniteProbabilityWeights (PrincipalIntegerTuples B (layerSamplerDegree I n)
      (Fin q) (allocatedPrincipalSides B U basis S)),
    let source := fun y => ∑' z,
      ((selectedResidueSmoothPMF stride T widths hwidths hmass z).toReal : ℂ) *
        (physicalCubeSiteTest test (physicalCubeRootDifferences
          (allocatedPhysicalCubeRoot B U basis S c x y)
          (allocatedPhysicalCubeDirections B U basis S x y) base z) *
          (density (affineSampleCoefficientTorus U
            (fun j => translate (fun t => (base t : ℝ)) (p j))
            (fun j => coefficients_translate_mem (U j) (fun t => (base t : ℝ)) (p j) (hm j))
            (fun k t => (z (k, t) : ℝ))) : ℂ))
    let projected := fun y => ∑' z,
      ((selectedResidueSmoothPMF stride T widths hwidths hmass z).toReal : ℂ) *
        physicalCubePositiveTest U D p hm (f y) test (physicalCubeRootDifferences
          (allocatedPhysicalCubeRoot B U basis S c x y)
          (allocatedPhysicalCubeDirections B U basis S x y) base z)
    ‖law.complexMean source / (Z : ℂ) - law.complexMean projected / (Z : ℂ)‖ ≤ Real.exp (-P) := by
  obtain ⟨A₀, _, hprojection⟩ := exists_allocated_mixture_density_projection_law m q
  obtain ⟨b, _, hbnd⟩ := exists_positiveComparisonDataBudget_bound m q
  obtain ⟨A, hA, hbudget⟩ := exists_natPolynomial_eval_budget
    (((Polynomial.X + Polynomial.C b) ^ b + Polynomial.C A₀) ^ A₀)
  refine ⟨A, hA, ?_⟩
  intro G _ _ I _ _ n B _ _ _ J _ U basis R σ S c x hb o hR hσ C V hC hV
    hσ1 Cinv hCinv hchart hsmall P W hP hmSize hK hW hroot hWP hL hRP hσP hcount hI hn hJ
    hAP hCP hVP M hperiod X _ _ hX hdim p hp hm base stride hs hsP τ ξ hτ hτP hξ hξ1 hξP
    N hsize rank hrank hRank test htest T hT D f density hproject Z hZ hZi widths hwidths hmass
    law source projected
  let Q := positiveComparisonDataBudget m q P
  obtain ⟨hQ, hPQ, haccQ, _, _⟩ := positiveComparisonDataBudget_bounds m q hP
  have hExp := Real.exp_le_exp.mpr hPQ
  have hcut : (Q + A₀) ^ A₀ ≤ (P + A) ^ A := by
    calc
      _ ≤ ((P + b) ^ b + A₀) ^ A₀ :=
        pow_le_pow_left₀ (add_nonneg hQ (Nat.cast_nonneg A₀))
          (add_le_add (hbnd P hP) le_rfl) A₀
      _ ≤ _ := by simpa [Polynomial.eval₂_pow] using hbudget P hP
  obtain ⟨_, F, inst, frequency, coeff, hfreq, hcoeff, happ⟩ :=
    exists_allocated_positive_fourier_data B U basis hb o S C V hC hV q
      hR hσ hσ1 Cinv hCinv hchart hsmall hP hmSize hK hRP hσP hcount hI hn hJ hAP hL hCP hVP
  let _ := inst
  have hη : 0 < positiveProjectionAccuracy P := Real.exp_pos _
  have hηQ : (positiveProjectionAccuracy P)⁻¹ ≤ Real.exp Q := by
    simp only [positiveProjectionAccuracy, Real.exp_neg, inv_inv]
    exact Real.exp_le_exp.mpr haccQ
  have he := hprojection B U basis S c x hQ (hK.trans hPQ) hW hroot
    (hWP.trans hExp) (hL.trans hExp) hperiod (hX.trans hPQ) (hdim.trans hPQ)
    frequency hfreq coeff hcoeff p hp hm base stride hs (fun t => (hsP t).trans hExp)
    hτ (hτP.trans hExp) hξ hξ1 (hξP.trans hExp) hη hηQ N
    (fun t => (Real.exp_le_exp.mpr hcut).trans (hsize t)) hrank
    ((Real.exp_le_exp.mpr hcut).trans hRank) test htest T hT density D f hproject hη.le happ hZ
    hwidths hmass law
  apply he.trans
  calc
    (2 * positiveProjectionAccuracy P + positiveProjectionAccuracy P) / Z =
        3 * positiveProjectionAccuracy P * Z⁻¹ := by ring
    _ ≤ 3 * positiveProjectionAccuracy P * Real.exp P :=
      mul_le_mul_of_nonneg_left hZi (by positivity)
    _ = 3 * Real.exp (-(P + 4)) := by
      rw [mul_assoc, positiveProjectionAccuracy, ← Real.exp_add]
      congr 2
      ring
    _ ≤ Real.exp 4 * Real.exp (-(P + 4)) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (4 : ℝ)]) (Real.exp_nonneg _)
    _ = Real.exp (-P) := by rw [← Real.exp_add]; congr 1; ring

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.TranslationMajorTwistedCorrelationStepDrop
noncomputable section
namespace OAI

universe u

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial CircleFourier
open scoped TensorProduct BigOperators NNReal

theorem exists_translation_major_vertical_selection :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {X U L : Type*} [LieRing L] [LieAlgebra ℚ L]
      {m d t e : ℕ} (w : Fin m → ℕ) (hw : ∀ i, 0 < w i)
      (hd : 0 < d) (hwd : ∀ i, w i ≤ d)
      [Fintype (WeightedBasisIndex w d)]
      [TopologicalSpace (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [T2Space (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L t e) (htd : t < d) (ω : U → ℕ)
      (Ψ : PatchKernel m) (D₀ : MvPolynomial (Fin m) ℝ) (M : ℝ≥0)
      (_hdegree : D₀.totalDegree ≤ d) (_hD : realPolynomialMass D₀ ≤ M)
      (orbit : (weightedFiltration w d hwd).realification.PolynomialOrbit ω)
      (R : D.Niltest ω) (p : ℝ), 0 ≤ p →
      (weightedTranslationNilmanifold w d hw hwd).GeometryComplexityLE p →
      Real.log (3 + (2 * bufferedTranslationTermLip w d Ψ M : ℝ≥0)) ≤ p →
      R.ComplexityLE p → (R.normBound : ℝ) ≤ 1 →
      ∀ (B : Finset X), B.Nonempty → ∀ (sample : X → U → ℤ) (multiplier : X → ℂ),
      (∀ x ∈ B, ‖multiplier x‖ ≤ 1) →
      Real.exp (-p) ≤ ‖𝔼 x ∈ B, multiplier x *
        bufferedTranslationPhase Ψ D₀ (bchRealTranslationHom w d hwd
          ((weightedFiltration w d hwd).realification.polynomialOrbitEval ω (sample x) orbit)) *
        R.eval (sample x)‖ →
      ∃ (η : weightedSubalgebra w d →ₗ[ℚ] ℚ)
        (V : (weightedTranslationNilmanifold w d hw hwd).Niltest ω)
        (W : (D.raiseStep htd.le).Niltest ω),
        V.ComplexityLE ((raisedNiltestBudget p + C) ^ C) ∧
        V.orbit = orbit ∧ V.normBound = 1 ∧
        W.ComplexityLE ((raisedNiltestBudget p + C) ^ C) ∧
        W.orbit = D.raiseStepRealOrbit htd.le R.orbit ∧ W.normBound = R.normBound ∧
        (∀ i, rationalLogHeight (η ((weightedTranslationNilmanifold w d hw hwd).basis i)) ≤
          (raisedNiltestBudget p + C) ^ C) ∧
        η (centralRationalElement w d hd 1) = 1 ∧
        (∀ z, z ∈ (weightedFiltration w d hwd).realification.subgroup d → ∀ x,
          V.observable (z • x) =
            character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * V.observable x) ∧
        (∀ z, z ∈ (D.raiseStep htd.le).filtration.realification.subgroup d → ∀ x,
          W.observable (z • x) =
            character ((realifyFunctional (0 : L →ₗ[ℚ] ℚ) z.coord : ℝ) : CircleFourier.Circle) *
              W.observable x) ∧
        (∃ x, V.observable x ≠ 0) ∧ (∃ x, W.observable x ≠ 0) ∧
        Real.exp (-((raisedNiltestBudget p + C) ^ C)) ≤
          ‖𝔼 x ∈ B, multiplier x * V.eval (sample x) * W.eval (sample x)‖ := by
  obtain ⟨C, hC, hselect⟩ := exists_native_vertical_pair_preserving_characters_power
  refine ⟨C, hC, ?_⟩
  intro X U L _ _ m d t e w hw hd hwd _ _ _ _ _ _ _ _ _ D htd ω Ψ D₀ M hdegree hD
    orbit R p hp hgeometry hbound hR hRcap B hB sample multiplier hmultiplier hcorr
  let Q := weightedTranslationBufferedNiltest w d hw hwd ω hd Ψ D₀ M hdegree hD orbit
  have hQ : Q.ComplexityLE p :=
    weightedTranslationBufferedNiltest_complexity w d hw hwd ω hd Ψ D₀ M hdegree hD orbit
      hgeometry hbound
  have hraise := le_raisedNiltestBudget p
  have hraisedcorr : Real.exp (-(raisedNiltestBudget p)) ≤
      ‖𝔼 x ∈ B, multiplier x * Q.eval (sample x) * (R.raiseStep htd.le).eval (sample x)‖ := by
    apply (Real.exp_le_exp.mpr (neg_le_neg hraise)).trans
    simpa only [Q, weightedTranslationBufferedNiltest_eval,
      RationalFilteredNilmanifold.Niltest.raiseStep_eval] using hcorr
  obtain ⟨η, η', V, W, hVc, hVo, hVn, hWc, hWo, hWn, hVheight, _, hvertV, _,
      hpresV, _, hVne, hWne, hbias⟩ :=
    hselect (weightedTranslationNilmanifold w d hw hwd) (D.raiseStep htd.le)
      Q (R.raiseStep htd.le) (raisedNiltestBudget p) (hp.trans hraise)
      (hQ.mono hraise) (R.raiseStep_complexity htd.le hp hR)
      (by change (1 : ℝ) ≤ 1; exact le_rfl) hRcap
      B hB sample multiplier hmultiplier hraisedcorr
  have hη : η (centralRationalElement w d hd 1) = 1 :=
    weightedTranslation_selected_frequency_one w d hw hd hwd Ψ D₀ η V.observable
      hvertV hVne hpresV
  exact ⟨η, V, W, hVc, hVo, hVn, hWc, hWo, hWn, hVheight, hη, hvertV,
    D.raiseStep_observable_top_vertical htd W.observable, hVne, hWne, hbias⟩

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3

open Module
open scoped TensorProduct BigOperators

namespace RationalFilteredNilmanifold

variable {L M : Type u} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d e : ℕ}

abbrev PairAlgebra (L M : Type u) := ∀ i : Bool, BoolLieFamily L M i

def pairModels (D : RationalFilteredNilmanifold L s d)
    (E : RationalFilteredNilmanifold M s e) :
    ∀ i : Bool, RationalFilteredNilmanifold (BoolLieFamily L M i) s (Bool.rec e d i)
  | false => E
  | true => D

def pairFrequencies (η : L →ₗ[ℚ] ℚ) (θ : M →ₗ[ℚ] ℚ) :
    ∀ i : Bool, BoolLieFamily L M i →ₗ[ℚ] ℚ
  | false => θ
  | true => η

noncomputable def pairFrequency (η : L →ₗ[ℚ] ℚ) (θ : M →ₗ[ℚ] ℚ) :
    PairAlgebra L M →ₗ[ℚ] ℚ := piFrequency (pairFrequencies η θ)

@[simp] theorem pairFrequency_apply (η : L →ₗ[ℚ] ℚ) (θ : M →ₗ[ℚ] ℚ)
    (x : PairAlgebra L M) : pairFrequency η θ x = η (x true) + θ (x false) := by
  rw [pairFrequency, piFrequency_apply, Fintype.sum_bool]
  rfl

variable (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M s e)
    {σ ι : Type*} {w : σ → ℕ}

noncomputable def pairOrbit (p : D.filtration.realification.PolynomialOrbit w)
    (q : E.filtration.realification.PolynomialOrbit w) :
    (pi (pairModels D E)).filtration.realification.PolynomialOrbit w :=
  NilpotentLieFiltration.piRealOrbit (fun i => (pairModels D E i).filtration)
    (fun i => by cases i; exact q; exact p)

noncomputable def pairOrbitSymbol (p : D.filtration.realification.PolynomialOrbit w)
    (q : E.filtration.realification.PolynomialOrbit w)
    (b : Basis ι ℚ (PairAlgebra L M)) (ω : ι → ℕ)
    (hF : ∀ k, (pi (pairModels D E)).filtration.layer k =
      Submodule.span ℚ (b '' {i | k ≤ ω i})) :
    (pi (pairModels D E)).filtration.RealPolynomialSymbolGroup w :=
  (pi (pairModels D E)).filtration.realPolynomialSymbolHom b ω hF w
    ⟨⟨(pairOrbit D E p q).log, (pairOrbit D E p q).property⟩⟩

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]

noncomputable def pairTests (V : D.Niltest w) (W : E.Niltest w) :
    ∀ i : Bool, (pairModels D E i).Niltest w
  | false => W
  | true => V

theorem pairTests_complexity (V : D.Niltest w) (W : E.Niltest w) {p : ℝ}
    (hV : V.ComplexityLE p) (hW : W.ComplexityLE p) :
    ∀ i, (pairTests D E V W i).ComplexityLE p := by
  intro i
  cases i
  · exact hW
  · exact hV

section ProductTopology

variable [TopologicalSpace (ℝ ⊗[ℚ] PairAlgebra L M)]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] PairAlgebra L M)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] PairAlgebra L M)]
    [T2Space (ℝ ⊗[ℚ] PairAlgebra L M)]

noncomputable def pairNiltest (V : D.Niltest w) (W : E.Niltest w) {p : ℝ}
    (hp : 2 ≤ p) (hV : V.ComplexityLE p) (hW : W.ComplexityLE p) :
    (pi (pairModels D E)).Niltest w :=
  piNiltest (pairModels D E) (pairTests D E V W) (by linarith)
    (by simpa only [Fintype.card_bool, Nat.cast_ofNat] using hp)
    (pairTests_complexity D E V W hV hW)

theorem pairNiltest_eval (V : D.Niltest w) (W : E.Niltest w) {p : ℝ}
    (hp : 2 ≤ p) (hV : V.ComplexityLE p) (hW : W.ComplexityLE p) (x : σ → ℤ) :
    (pairNiltest D E V W hp hV hW).eval x = V.eval x * W.eval x := by
  rw [pairNiltest, piNiltest_eval, Fintype.prod_bool]
  rfl

theorem pairNiltest_complexity (V : D.Niltest w) (W : E.Niltest w) {p : ℝ}
    (hp : 2 ≤ p) (hV : V.ComplexityLE p) (hW : W.ComplexityLE p) :
    (pairNiltest D E V W hp hV hW).ComplexityLE (productNiltestBudget p) :=
  piNiltest_complexity (pairModels D E) (pairTests D E V W) (by linarith)
    (by simpa only [Fintype.card_bool, Nat.cast_ofNat] using hp)
    (pairTests_complexity D E V W hV hW)

@[simp] theorem pairNiltest_orbit (V : D.Niltest w) (W : E.Niltest w) {p : ℝ}
    (hp : 2 ≤ p) (hV : V.ComplexityLE p) (hW : W.ComplexityLE p) :
    (pairNiltest D E V W hp hV hW).orbit = pairOrbit D E V.orbit W.orbit := rfl

@[simp] theorem pairNiltest_symbol (V : D.Niltest w) (W : E.Niltest w) {p : ℝ}
    (hp : 2 ≤ p) (hV : V.ComplexityLE p) (hW : W.ComplexityLE p)
    (b : Basis ι ℚ (PairAlgebra L M)) (ω : ι → ℕ)
    (hF : ∀ k, (pi (pairModels D E)).filtration.layer k =
      Submodule.span ℚ (b '' {i | k ≤ ω i})) :
    (pairNiltest D E V W hp hV hW).symbol b ω hF =
      pairOrbitSymbol D E V.orbit W.orbit b ω hF := rfl

theorem pairNiltest_orbit_eq (V V' : D.Niltest w) (W W' : E.Niltest w)
    {p q : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hV : V.ComplexityLE p) (hW : W.ComplexityLE p)
    (hV' : V'.ComplexityLE q) (hW' : W'.ComplexityLE q)
    (hVo : V.orbit = V'.orbit) (hWo : W.orbit = W'.orbit) :
    (pairNiltest D E V W hp hV hW).orbit =
      (pairNiltest D E V' W' hq hV' hW').orbit := by
  rw [pairNiltest_orbit, pairNiltest_orbit, hVo, hWo]

theorem pairNiltest_symbol_eq_of_orbit_eq (V V' : D.Niltest w) (W W' : E.Niltest w)
    {p q : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hV : V.ComplexityLE p) (hW : W.ComplexityLE p)
    (hV' : V'.ComplexityLE q) (hW' : W'.ComplexityLE q)
    (hVo : V.orbit = V'.orbit) (hWo : W.orbit = W'.orbit)
    (b : Basis ι ℚ (PairAlgebra L M)) (ω : ι → ℕ)
    (hF : ∀ k, (pi (pairModels D E)).filtration.layer k =
      Submodule.span ℚ (b '' {i | k ≤ ω i})) :
    (pairNiltest D E V W hp hV hW).symbol b ω hF =
      (pairNiltest D E V' W' hq hV' hW').symbol b ω hF := by
  rw [pairNiltest_symbol, pairNiltest_symbol, hVo, hWo]

end ProductTopology
end RationalFilteredNilmanifold

open RationalFilteredNilmanifold

theorem exists_native_pair_vertical_step_drop (s : ℕ) (hs : 2 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ : Type*} [Fintype σ] [DecidableEq σ]
      {L M : Type u} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      {d e : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
      (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M s e)
      (V : D.Niltest (fun _ : σ => 1)) (W : E.Niltest (fun _ : σ => 1))
      {p : ℝ} (_hp : 2 ≤ p) (_hV : V.ComplexityLE p) (_hW : W.ComplexityLE p),
      ∃ (b : Basis (Fin (finrank ℚ (PairAlgebra L M))) ℚ (PairAlgebra L M))
        (ω : Fin (finrank ℚ (PairAlgebra L M)) → ℕ)
        (hF : ∀ k, (pi (pairModels D E)).filtration.layer k =
          Submodule.span ℚ (b '' {i | k ≤ ω i})),
        (∀ i j, rationalLogHeight ((pi (pairModels D E)).basis.repr (b i) j) ≤ (p + C) ^ C) ∧
        ∀ (η : L →ₗ[ℚ] ℚ) (θ : M →ₗ[ℚ] ℚ),
          (∀ z, z ∈ D.filtration.realification.subgroup s → ∀ x,
            V.observable (z • x) = CircleFourier.character
              ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * V.observable x) →
          (∀ z, z ∈ E.filtration.realification.subgroup s → ∀ x,
            W.observable (z • x) = CircleFourier.character
              ((realifyFunctional θ z.coord : ℝ) : CircleFourier.Circle) * W.observable x) →
          ∀ (origin : σ → ℤ) (lengths : σ → ℕ), (∀ i, 0 < lengths i) →
          (Fintype.card σ : ℝ) ≤ p →
          (∀ i, Real.exp ((p + C) ^ C) ≤ (lengths i : ℝ)) →
          Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox origin lengths, V.eval x * W.eval x‖ →
          (pi (pairModels D E)).filtration.ControlledSymbolFactorization b ω hF
            (pairFrequency η θ) (fun i => (lengths i : ℝ))
            (pairOrbitSymbol D E V.orbit W.orbit b ω hF) ((p + C) ^ C) := by
  obtain ⟨C, hC, hstep⟩ := exists_finite_product_vertical_step_drop s hs
  refine ⟨C, hC, ?_⟩
  intro σ _ _ L M _ _ _ _ d e _ _ _ _ _ _ _ _ D E V W p hp hV hW
  let models := pairModels D E
  let tests := pairTests D E V W
  let : FiniteDimensional ℚ (PairAlgebra L M) :=
    (productFinBasis models).finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] PairAlgebra L M)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] PairAlgebra L M) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] PairAlgebra L M) :=
    realification_moduleTopology_t2 (productFinBasis models)
  have hp0 : 0 ≤ p := by linarith
  have hcard : (Fintype.card Bool : ℝ) ≤ p := by
    simpa only [Fintype.card_bool, Nat.cast_ofNat] using hp
  have htests : ∀ i, (tests i).ComplexityLE p := pairTests_complexity D E V W hV hW
  obtain ⟨b, ω, hF, hb, hconstruct⟩ := hstep models tests hp0 hcard htests
  refine ⟨b, ω, hF, hb, ?_⟩
  intro η θ hη hθ origin lengths hlengths hσ hlarge hbias
  have hvert : ∀ i z, z ∈ (models i).filtration.realification.subgroup s → ∀ x,
      (tests i).observable (z • x) = CircleFourier.character
        ((realifyFunctional (pairFrequencies η θ i) z.coord : ℝ) : CircleFourier.Circle) *
          (tests i).observable x := by
    intro i
    cases i
    · exact hθ
    · exact hη
  have hbias' : Real.exp (-p) ≤
      ‖𝔼 x ∈ translatedIntegerBox origin lengths, ∏ i, (tests i).eval x‖ := by
    have heval (x : σ → ℤ) : (∏ i, (tests i).eval x) = V.eval x * W.eval x := by
      rw [Fintype.prod_bool]
      rfl
    simp_rw [heval]
    exact hbias
  exact hconstruct (pairFrequencies η θ) hvert origin lengths hlengths hσ hlarge hbias'

end Erdos3

end

section

namespace Erdos3

open Module RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

theorem pairFrequency_logHeight
    {L M : Type u} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d e : ℕ} (D : RationalFilteredNilmanifold L s d)
    (E : RationalFilteredNilmanifold M s e)
    (η : L →ₗ[ℚ] ℚ) (θ : M →ₗ[ℚ] ℚ) {p : ℝ}
    (hη : ∀ i, rationalLogHeight (η (D.basis i)) ≤ p)
    (hθ : ∀ i, rationalLogHeight (θ (E.basis i)) ≤ p)
    (k : Fin (Fintype.card (Σ i : Bool, Fin (Bool.rec e d i)))) :
    rationalLogHeight (pairFrequency η θ ((pi (pairModels D E)).basis k)) ≤ p := by
  apply piFrequency_logHeight (pairModels D E) (pairFrequencies η θ)
  intro i
  cases i
  · exact hθ
  · exact hη

theorem exists_native_pair_positive_step_drop (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ : Type*} [Fintype σ] [DecidableEq σ]
      {L M : Type u} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      {d e : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
      (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M s e)
      (V : D.Niltest (fun _ : σ => 1)) (W : E.Niltest (fun _ : σ => 1))
      {p : ℝ} (_hp : 2 ≤ p) (_hV : V.ComplexityLE p) (_hW : W.ComplexityLE p),
      ∃ (b : Basis (Fin (finrank ℚ (PairAlgebra L M))) ℚ (PairAlgebra L M))
        (ω : Fin (finrank ℚ (PairAlgebra L M)) → ℕ)
        (hF : ∀ k, (pi (pairModels D E)).filtration.layer k =
          Submodule.span ℚ (b '' {i | k ≤ ω i})),
        (∀ i j, rationalLogHeight ((pi (pairModels D E)).basis.repr (b i) j) ≤ (p + C) ^ C) ∧
        ∀ (η : L →ₗ[ℚ] ℚ) (θ : M →ₗ[ℚ] ℚ),
          (∀ i, rationalLogHeight (η (D.basis i)) ≤ p) →
          (∀ i, rationalLogHeight (θ (E.basis i)) ≤ p) →
          (∀ z, z ∈ D.filtration.realification.subgroup s → ∀ x,
            V.observable (z • x) = CircleFourier.character
              ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * V.observable x) →
          (∀ z, z ∈ E.filtration.realification.subgroup s → ∀ x,
            W.observable (z • x) = CircleFourier.character
              ((realifyFunctional θ z.coord : ℝ) : CircleFourier.Circle) * W.observable x) →
          ∀ (origin : σ → ℤ) (lengths : σ → ℕ), (∀ i, 0 < lengths i) →
          (Fintype.card σ : ℝ) ≤ p →
          (∀ i, Real.exp ((p + C) ^ C) ≤ (lengths i : ℝ)) →
          Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox origin lengths, V.eval x * W.eval x‖ →
          (pi (pairModels D E)).filtration.ControlledSymbolFactorization b ω hF
            (pairFrequency η θ) (fun i => (lengths i : ℝ))
            (pairOrbitSymbol D E V.orbit W.orbit b ω hF) ((p + C) ^ C) := by
  by_cases hs2 : 2 ≤ s
  · obtain ⟨C, hC, hstep⟩ := exists_native_pair_vertical_step_drop s hs2
    refine ⟨C, hC, ?_⟩
    intro σ _ _ L M _ _ _ _ d e _ _ _ _ _ _ _ _ D E V W p hp hV hW
    obtain ⟨b, ω, hF, hb, hconstruct⟩ := hstep D E V W hp hV hW
    exact ⟨b, ω, hF, hb, fun η θ _ _ => hconstruct η θ⟩
  · have hs1 : s = 1 := by omega
    subst s
    let X : Polynomial ℕ := Polynomial.X
    let Q := (X + 2) ^ 2 + X + (X + (X ^ 2 + X + 3) ^ 2) + X ^ 2 + 4
    obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((Q + 2) ^ 4)
    refine ⟨C, hC, ?_⟩
    intro σ _ _ L M _ _ _ _ d e _ _ _ _ _ _ _ _ D E V W p hp hV hW
    let models := pairModels D E
    let N := pi models
    let : FiniteDimensional ℚ (PairAlgebra L M) :=
      (productFinBasis models).finiteDimensional_of_finite
    let := moduleTopology ℝ (ℝ ⊗[ℚ] PairAlgebra L M)
    let : IsTopologicalAddGroup (ℝ ⊗[ℚ] PairAlgebra L M) :=
      IsModuleTopology.isTopologicalAddGroup ℝ _
    let : T2Space (ℝ ⊗[ℚ] PairAlgebra L M) :=
      realification_moduleTopology_t2 (productFinBasis models)
    have hp0 : 0 ≤ p := by linarith
    have hpq : p ≤ productNiltestBudget p := by
      have hr := productObservableLipBudget_nonneg hp0
      unfold productNiltestBudget
      nlinarith [sq_nonneg (p + 2), sq_nonneg p]
    have hq : 0 ≤ productNiltestBudget p := hp0.trans hpq
    have hcost : (productNiltestBudget p + 2) ^ 4 ≤ (p + C) ^ C := by
      simpa [X, Q, productNiltestBudget, productObservableLipBudget, Polynomial.eval₂_pow]
        using hbudget p hp0
    have hnonneg : 0 ≤ (p + C) ^ C := by positivity
    have hdim : finrank ℚ (PairAlgebra L M) =
        Fintype.card (Σ i : Bool, Fin (Bool.rec e d i)) := by
      simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis N.basis
    rw [hdim]
    let ω : Fin (Fintype.card (Σ i : Bool, Fin (Bool.rec e d i))) → ℕ := fun _ => 1
    have hF : ∀ k, N.filtration.layer k =
        Submodule.span ℚ (N.basis '' {i | k ≤ ω i}) :=
      N.filtration.stepOne_basis_layers N.basis
    refine ⟨N.basis, ω, hF, ?_, ?_⟩
    · intro i j
      rw [Basis.repr_self, Finsupp.single_apply]
      split_ifs <;> simpa [rationalLogHeight] using hnonneg
    · intro η θ hηheight hθheight hη hθ origin lengths hlengths _hσ _hlarge hbias
      let T := pairNiltest D E V W hp hV hW
      have hT : T.ComplexityLE (productNiltestBudget p) :=
        pairNiltest_complexity D E V W hp hV hW
      have hfreq : ∀ i, rationalLogHeight (pairFrequency η θ (N.basis i)) ≤
          productNiltestBudget p :=
        fun i => (pairFrequency_logHeight D E η θ hηheight hθheight i).trans hpq
      have hvert : ∀ z, z ∈ N.filtration.realification.subgroup 1 → ∀ x,
          T.observable (z • x) = CircleFourier.character
            ((realifyFunctional (pairFrequency η θ) z.coord : ℝ) : CircleFourier.Circle) *
              T.observable x := by
        apply piNiltest_vertical (pairModels D E) (pairTests D E V W)
          (pairFrequencies η θ)
        intro i
        cases i
        · exact hθ
        · exact hη
      have hbias' : Real.exp (-productNiltestBudget p) ≤
          ‖𝔼 x ∈ translatedIntegerBox origin lengths, T.eval x‖ := by
        simp_rw [show ∀ x, T.eval x = V.eval x * W.eval x from
          pairNiltest_eval D E V W hp hV hW]
        exact (Real.exp_le_exp.mpr (neg_le_neg hpq)).trans hbias
      have hf := N.stepOne_controlled_symbol_factorization ω hF T (pairFrequency η θ)
        hq hT hfreq hvert origin lengths hlengths hbias'
      have hf' := NilpotentLieFiltration.ControlledSymbolFactorization.mono
        N.filtration N.basis ω hF hf hcost (fun i => by exact_mod_cast hlengths i)
      exact hf'

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module VectorPolynomial NilpotentLieFiltration
open scoped TensorProduct BigOperators

theorem pairOrbitSymbol_eq_of_right_symbol_eq
    {L M : Type u} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d e : ℕ} {σ ι κ : Type*} {w : σ → ℕ}
    (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M s e)
    (b : Basis ι ℚ (PairAlgebra L M)) (ω : ι → ℕ)
    (hF : ∀ j, (pi (pairModels D E)).filtration.layer j =
      Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (c : Basis κ ℚ M) (ν : κ → ℕ)
    (hE : ∀ j, E.filtration.layer j = Submodule.span ℚ (c '' {i | j ≤ ν i}))
    (p : D.filtration.realification.PolynomialOrbit w)
    (q q' : E.filtration.realification.PolynomialOrbit w)
    (hq : E.filtration.realPolynomialSymbolHom c ν hE w
        (E.filtration.realification.polynomialOrbitCoordinates w q) =
      E.filtration.realPolynomialSymbolHom c ν hE w
        (E.filtration.realification.polynomialOrbitCoordinates w q')) :
    pairOrbitSymbol D E p q b ω hF = pairOrbitSymbol D E p q' b ω hF := by
  classical
  have hq' : E.filtration.realSymbolOfPolynomial c ν hE w q.log =
      E.filtration.realSymbolOfPolynomial c ν hE w q'.log :=
    congrArg NilpotentLieBCHGroup.coord hq
  have hcoeff := (E.filtration.realification.polynomialSymbolMap_eq_iff w
    ⟨q.log, q.property⟩ ⟨q'.log, q'.property⟩).mp
      ((E.filtration.realSymbolOfPolynomial_eq_iff_symbolMap_eq c ν hE w
        ⟨q.log, q.property⟩ ⟨q'.log, q'.property⟩).mp hq')
  have hlog : (pairOrbit D E p q).log - (pairOrbit D E p q').log =
      VectorPolynomial.map
        ((realProductSingle (L := BoolLieFamily L M) false).restrictScalars ℚ)
        (q.log - q'.log) := by
    simp only [pairOrbit, piRealOrbit, Fintype.sum_bool]
    let f := VectorPolynomial.map (σ := σ)
      ((realProductSingle (L := BoolLieFamily L M) false).restrictScalars ℚ)
    let f₀ := VectorPolynomial.map (σ := σ)
      ((realProductSingle (L := BoolLieFamily L M) true).restrictScalars ℚ)
    change f₀ p.log + f q.log - (f₀ p.log + f q'.log) = f (q.log - q'.log)
    calc
      _ = f q.log - f q'.log := by abel
      _ = _ := (map_sub f q.log q'.log).symm
  apply NilpotentLieBCHGroup.ext
  change (pi (pairModels D E)).filtration.realSymbolOfPolynomial b ω hF w
      (pairOrbit D E p q).log =
    (pi (pairModels D E)).filtration.realSymbolOfPolynomial b ω hF w
      (pairOrbit D E p q').log
  apply ((pi (pairModels D E)).filtration.realSymbolOfPolynomial_eq_iff_symbolMap_eq
    b ω hF w
    ⟨(pairOrbit D E p q).log, (pairOrbit D E p q).property⟩
    ⟨(pairOrbit D E p q').log, (pairOrbit D E p q').property⟩).mpr
  apply ((pi (pairModels D E)).filtration.realification.polynomialSymbolMap_eq_iff w
    ⟨(pairOrbit D E p q).log, (pairOrbit D E p q).property⟩
    ⟨(pairOrbit D E p q').log, (pairOrbit D E p q').property⟩).mpr
  intro α
  change coefficients ((pairOrbit D E p q).log - (pairOrbit D E p q').log) α ∈ _
  rw [hlog]
  have hmap := VectorPolynomial.coefficients_map
    ((realProductSingle (L := BoolLieFamily L M) false).restrictScalars ℚ)
    (q.log - q'.log) α
  rw [hmap]
  exact realProductSingle_mem_layer (fun i => (pairModels D E i).filtration)
    false _ (hcoeff α)

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial Module RationalFilteredNilmanifold
open scoped TensorProduct BigOperators NNReal

theorem exists_translation_major_correlation_step_drop (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {U L : Type} [Fintype U] [DecidableEq U]
      [LieRing L] [LieAlgebra ℚ L] {m t e : ℕ}
      (w : Fin m → ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
      [Fintype (WeightedBasisIndex w d)]
      [TopologicalSpace (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [T2Space (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L t e) (htd : t < d)
      (Ψ : PatchKernel m) (D₀ : MvPolynomial (Fin m) ℝ) (M : ℝ≥0)
      (_hdegree : D₀.totalDegree ≤ d) (_hD : realPolynomialMass D₀ ≤ M)
      (orbit : (weightedFiltration w d hwd).realification.PolynomialOrbit (fun _ : U => 1))
      (R : D.Niltest (fun _ : U => 1)) (p : ℝ), 0 ≤ p →
      (weightedTranslationNilmanifold w d hw hwd).GeometryComplexityLE p →
      Real.log (3 + (2 * bufferedTranslationTermLip w d Ψ M : ℝ≥0)) ≤ p →
      R.ComplexityLE p → (R.normBound : ℝ) ≤ 1 →
      ∀ (origin : U → ℤ) (lengths : U → ℕ), (∀ i, 0 < lengths i) →
      (Fintype.card U : ℝ) ≤ p →
      (∀ i, Real.exp ((p + C) ^ C) ≤ (lengths i : ℝ)) →
      Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox origin lengths,
        bufferedTranslationPhase Ψ D₀ (bchRealTranslationHom w d hwd
          ((weightedFiltration w d hwd).realification.polynomialOrbitEval
            (fun _ : U => 1) x orbit)) * R.eval x‖ →
      let N := pi (pairModels (weightedTranslationNilmanifold w d hw hwd) (D.raiseStep htd.le))
      ∃ (η : weightedSubalgebra w d →ₗ[ℚ] ℚ)
        (b : Basis (Fin (finrank ℚ (PairAlgebra (weightedSubalgebra w d) L)))
          ℚ (PairAlgebra (weightedSubalgebra w d) L))
        (ω : Fin (finrank ℚ (PairAlgebra (weightedSubalgebra w d) L)) → ℕ)
        (hF : ∀ j, N.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})),
        η (centralRationalElement w d (by omega) 1) = 1 ∧
        (∀ i, rationalLogHeight (η ((weightedTranslationNilmanifold w d hw hwd).basis i)) ≤
          (p + C) ^ C) ∧
        (∀ i j, rationalLogHeight (N.basis.repr (b i) j) ≤ (p + C) ^ C) ∧
        N.filtration.ControlledSymbolFactorization b ω hF
          (pairFrequency η (0 : L →ₗ[ℚ] ℚ)) (fun i => (lengths i : ℝ))
          (pairOrbitSymbol (weightedTranslationNilmanifold w d hw hwd) (D.raiseStep htd.le)
            orbit (D.raiseStepRealOrbit htd.le R.orbit) b ω hF) ((p + C) ^ C) := by
  obtain ⟨a, ha, hselect⟩ := exists_translation_major_vertical_selection
  obtain ⟨c, _hc, hstep⟩ := exists_native_pair_positive_step_drop d hd
  obtain ⟨C, hC, hbudget⟩ := exists_translationMajorCorrelationBudget a c
  refine ⟨C, hC, ?_⟩
  intro U L _ _ _ _ m t e w hw hwd _ _ _ _ _ _ _ _ _ D htd Ψ D₀ M hdegree hD
    orbit R p hp hgeometry hbound hR hRcap origin lengths hlengths hU hlarge hcorr
  dsimp only
  have hbox : (translatedIntegerBox origin lengths).Nonempty := by
    refine ⟨origin, (mem_translatedIntegerBox origin lengths origin).mpr ?_⟩
    intro i
    exact ⟨le_rfl, by have hi := hlengths i; omega⟩
  obtain ⟨η, V, W, hVc, hVo, _hVn, hWc, hWo, _hWn, hheight, hη, hvertV, hvertW,
      _hVne, _hWne, hbias⟩ :=
    hselect w hw (by omega) hwd D htd (fun _ : U => 1) Ψ D₀ M hdegree hD
      orbit R p hp hgeometry hbound hR hRcap (translatedIntegerBox origin lengths) hbox
      (fun x => x) (fun _ => 1) (fun _ _ => by simp)
      (by simpa only [one_mul] using hcorr)
  let r := translationMajorPairBudget a p
  have hcontrols := translationMajorPairBudget_controls a hp ha
  have hpr : p ≤ r := hcontrols.1.trans hcontrols.2.1
  have hr : 2 ≤ r := hcontrols.2.2
  have hcost := hbudget p hp
  obtain ⟨b, ω, hF, hb, hconstruct⟩ :=
    hstep (weightedTranslationNilmanifold w d hw hwd) (D.raiseStep htd.le) V W hr hVc hWc
  have hzeroheight : ∀ i, rationalLogHeight ((0 : L →ₗ[ℚ] ℚ)
      ((D.raiseStep htd.le).basis i)) ≤ r := by
    intro i
    simpa [rationalLogHeight] using (show 0 ≤ r by linarith)
  have hfactor := hconstruct η (0 : L →ₗ[ℚ] ℚ) hheight hzeroheight hvertV hvertW origin lengths hlengths
    (hU.trans hpr) (fun i => (Real.exp_le_exp.mpr hcost.2).trans (hlarge i))
    (by simpa only [one_mul, r, translationMajorPairBudget] using hbias)
  rw [hVo, hWo] at hfactor
  refine ⟨η, b, ω, hF, hη, fun i => (hheight i).trans hcost.1,
    fun i j => (hb i j).trans hcost.2, ?_⟩
  exact NilpotentLieFiltration.ControlledSymbolFactorization.mono _ b ω hF hfactor hcost.2
    (fun i => by exact_mod_cast hlengths i)

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial Module RationalFilteredNilmanifold
open scoped TensorProduct BigOperators NNReal

theorem exists_translation_major_twisted_correlation_step_drop (d : ℕ) (hd : 0 < d) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {U L : Type} [Fintype U] [DecidableEq U]
      [LieRing L] [LieAlgebra ℚ L] {m t e : ℕ}
      (w : Fin m → ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
      [Fintype (WeightedBasisIndex w d)]
      [TopologicalSpace (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [T2Space (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (M : ℕ) (hM : 0 < M)
      (D : RationalFilteredNilmanifold L t e) (htd : t < d)
      (Ψ : PatchKernel m) (D₀ : MvPolynomial (Fin m) ℝ) (B K : ℝ≥0)
      (_hdegree : D₀.totalDegree ≤ d) (_hD : realPolynomialMass D₀ ≤ B)
      (T : (Fin m → ℝ) → (Fin m → ZMod M) → ℂ)
      (_hT : ∀ x r, ‖T x r‖ ≤ 1) (_hLip : ∀ r, LipschitzWith K (fun x => T x r))
      (orbit : (weightedFiltration w d hwd).realification.PolynomialOrbit (fun _ : U => 1))
      (R : D.Niltest (fun _ : U => 1)) (p : ℝ), 0 ≤ p →
      (weightedTranslationResidueNilmanifold w d hw hwd M hM).GeometryComplexityLE p →
      Real.log (3 + (2 * twistedBufferedTranslationTermLip w d Ψ B K : ℝ≥0)) ≤ p →
      R.ComplexityLE p → (R.normBound : ℝ) ≤ 1 →
      ∀ (origin : U → ℤ) (lengths : U → ℕ), (∀ i, 0 < lengths i) →
      (Fintype.card U : ℝ) ≤ p →
      (∀ i, Real.exp ((p + C) ^ C) ≤ (lengths i : ℝ)) →
      Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox origin lengths,
        twistedBufferedTranslationPhase M Ψ D₀ T (bchRealTranslationHom w d hwd
          ((weightedFiltration w d hwd).realification.polynomialOrbitEval
            (fun _ : U => 1) x orbit)) * R.eval x‖ →
      let N := pi (pairModels
        (weightedTranslationResidueNilmanifold w d hw hwd M hM) (D.raiseStep htd.le))
      ∃ (η : weightedSubalgebra w d →ₗ[ℚ] ℚ)
        (b : Basis (Fin (finrank ℚ (PairAlgebra (weightedSubalgebra w d) L)))
          ℚ (PairAlgebra (weightedSubalgebra w d) L))
        (ω : Fin (finrank ℚ (PairAlgebra (weightedSubalgebra w d) L)) → ℕ)
        (hF : ∀ j, N.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})),
        η (centralRationalElement w d hd 1) = 1 ∧
        (∀ i, rationalLogHeight
          (η ((weightedTranslationResidueNilmanifold w d hw hwd M hM).basis i)) ≤
            (p + C) ^ C) ∧
        (∀ i j, rationalLogHeight (N.basis.repr (b i) j) ≤ (p + C) ^ C) ∧
        N.filtration.ControlledSymbolFactorization b ω hF
          (pairFrequency η (0 : L →ₗ[ℚ] ℚ)) (fun i => (lengths i : ℝ))
          (pairOrbitSymbol (weightedTranslationResidueNilmanifold w d hw hwd M hM)
            (D.raiseStep htd.le) orbit (D.raiseStepRealOrbit htd.le R.orbit) b ω hF)
          ((p + C) ^ C) := by
  obtain ⟨a, ha, hselect⟩ := exists_translation_major_twisted_vertical_selection
  obtain ⟨c, _hc, hstep⟩ := exists_native_pair_positive_step_drop d hd
  obtain ⟨C, hC, hbudget⟩ := exists_translationMajorCorrelationBudget a c
  refine ⟨C, hC, ?_⟩
  intro U L _ _ _ _ m t e w hw hwd _ _ _ _ _ _ _ _ _ M hM D htd Ψ D₀ B K hdegree hD
    T hT hLip orbit R p hp hgeometry hbound hR hRcap origin lengths hlengths hU hlarge hcorr
  dsimp only
  have hbox : (translatedIntegerBox origin lengths).Nonempty := by
    refine ⟨origin, (mem_translatedIntegerBox origin lengths origin).mpr ?_⟩
    intro i
    exact ⟨le_rfl, by have hi := hlengths i; omega⟩
  obtain ⟨η, V, W, hVc, hVo, _hVn, hWc, hWo, _hWn, hheight, hη, hvertV, hvertW,
      _hVne, _hWne, hbias⟩ :=
    hselect w hw hd hwd M hM D htd (fun _ : U => 1) Ψ D₀ B K hdegree hD
      T hT hLip orbit R p hp hgeometry hbound hR hRcap
      (translatedIntegerBox origin lengths) hbox
      (fun x => x) (fun _ => 1) (fun _ _ => by simp)
      (by simpa only [one_mul] using hcorr)
  let r := translationMajorPairBudget a p
  have hcontrols := translationMajorPairBudget_controls a hp ha
  have hpr : p ≤ r := hcontrols.1.trans hcontrols.2.1
  have hr : 2 ≤ r := hcontrols.2.2
  have hcost := hbudget p hp
  obtain ⟨b, ω, hF, hb, hconstruct⟩ :=
    hstep (weightedTranslationResidueNilmanifold w d hw hwd M hM)
      (D.raiseStep htd.le) V W hr hVc hWc
  have hzero : ∀ i, rationalLogHeight
      ((0 : L →ₗ[ℚ] ℚ) ((D.raiseStep htd.le).basis i)) ≤ r := by
    intro i
    simpa [rationalLogHeight] using (show (0 : ℝ) ≤ r by linarith)
  have hfactor := hconstruct η (0 : L →ₗ[ℚ] ℚ) hheight hzero
    hvertV hvertW origin lengths hlengths (hU.trans hpr)
    (fun i => (Real.exp_le_exp.mpr hcost.2).trans (hlarge i))
    (by simpa only [one_mul, r, translationMajorPairBudget] using hbias)
  rw [hVo, hWo] at hfactor
  refine ⟨η, b, ω, hF, hη, fun i => (hheight i).trans hcost.1,
    fun i j => (hb i j).trans hcost.2, ?_⟩
  exact NilpotentLieFiltration.ControlledSymbolFactorization.mono _ b ω hF hfactor hcost.2
    (fun i => by exact_mod_cast hlengths i)

end Erdos3.PolynomialTranslationLie

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.NativePairSymbolProjection
noncomputable section
namespace OAI

universe sourceLevel

section

namespace Erdos3.RationalFilteredNilmanifold
open Module
variable {ι : Type*} [Fintype ι] {L : ι → Type*}
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ} {d : ι → ℕ}
    (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))

 theorem productProjection_repr (x : ∀ i, L i) (i : ι) (j : Fin (d i)) :
    (D i).basis.repr (x i) j =
      (pi D).basis.repr x (Fintype.equivFin (Σ i, Fin (d i)) ⟨i, j⟩) := by
  change _ = (productFinBasis D).repr x _
  rw [productFinBasis, Basis.repr_reindex_apply]
  simp only [Equiv.symm_apply_apply, Pi.basis_repr]

 theorem productProjection_coordinate_logHeight {p : ℝ} (x : ∀ i, L i)
    (hx : ∀ k, rationalLogHeight ((pi D).basis.repr x k) ≤ p) (i : ι) (j : Fin (d i)) :
    rationalLogHeight ((D i).basis.repr (x i) j) ≤ p := by
  rw [productProjection_repr D x i j]
  exact hx _

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold
open Module
variable {L M : Type sourceLevel} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d e : ℕ}

 theorem pairFirstProjection_filtered (D : RationalFilteredNilmanifold L s d)
    (E : RationalFilteredNilmanifold M s e) (j : ℕ)
    (x : PairAlgebra L M) (hx : x ∈ (pi (pairModels D E)).filtration.layer j) :
    liePiEval (R := ℚ) true x ∈ D.filtration.layer j :=
  (NilpotentLieFiltration.mem_pi_layer (fun i => (pairModels D E i).filtration) j x).mp hx true

 theorem pairFrequency_zero_comp (η : L →ₗ[ℚ] ℚ) :
    pairFrequency η (0 : M →ₗ[ℚ] ℚ) =
      η.comp (liePiEval (R := ℚ) (M := BoolLieFamily L M) true).toLinearMap := by
  apply LinearMap.ext
  intro x
  change pairFrequency η (0 : M →ₗ[ℚ] ℚ) x = η (x true)
  rw [pairFrequency_apply]
  exact add_zero _

end Erdos3.RationalFilteredNilmanifold

namespace Erdos3.PolynomialTranslationLie
open Module RationalFilteredNilmanifold
variable {σ L : Type} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
    (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    [Fintype (WeightedBasisIndex w d)] {e : ℕ}
    (D : RationalFilteredNilmanifold L d e)

theorem pairTranslationProjection_coordinate_logHeight {p : ℝ}
    (x : PairAlgebra (weightedSubalgebra w d) L)
    (hx : ∀ j, rationalLogHeight
      ((pi (pairModels (weightedTranslationNilmanifold w d hw hwd) D)).basis.repr x j) ≤ p)
    (i : WeightedBasisIndex w d) :
    rationalLogHeight ((weightedBasis w d hw).repr (x true) i) ≤ p := by
  have h := productProjection_coordinate_logHeight
    (pairModels (weightedTranslationNilmanifold w d hw hwd) D) x hx true
    (weightedIndexOrder w d i)
  change rationalLogHeight ((weightedOrderedBasis w d hw).repr (x true)
    (weightedIndexOrder w d i)) ≤ p at h
  have he := weightedOrderedBasis_repr w d hw (x true) (weightedIndexOrder w d i)
  have he' : (weightedOrderedBasis w d hw).repr (x true) (weightedIndexOrder w d i) =
      (weightedBasis w d hw).repr (x true) i :=
    he.trans (congrArg ((weightedBasis w d hw).repr (x true)) ((weightedIndexOrder w d).symm_apply_apply i))
  exact he' ▸ h

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.RationalFilteredNilmanifold
open Module VectorPolynomial
open scoped TensorProduct

variable {L M : Type sourceLevel} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d e : ℕ} (D : RationalFilteredNilmanifold L s d)
    (E : RationalFilteredNilmanifold M s e)
    {σ ι κ : Type*} (w : σ → ℕ)
    (b : Basis ι ℚ (PairAlgebra L M)) (ω : ι → ℕ)
    (hF : ∀ j, (pi (pairModels D E)).filtration.layer j =
      Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (c : Basis κ ℚ L) (ν : κ → ℕ)
    (hG : ∀ j, D.filtration.layer j = Submodule.span ℚ (c '' {i | j ≤ ν i}))

theorem pairOrbit_first_projection_log
    (p : D.filtration.realification.PolynomialOrbit w)
    (q : E.filtration.realification.PolynomialOrbit w) :
    VectorPolynomial.map ((realificationLieHom (liePiEval (R := ℚ)
      (M := BoolLieFamily L M) true)).toLinearMap.restrictScalars ℚ) (pairOrbit D E p q).log = p.log := by
  let g : ∀ i : Bool, (pairModels D E i).filtration.realification.PolynomialOrbit w :=
    fun i => by cases i; exact q; exact p
  have h := NilpotentLieFiltration.piRealOrbit_projection_log
    (fun i => (pairModels D E i).filtration) g true
  change VectorPolynomial.map ((realificationLieHom (liePiEval (R := ℚ)
      (M := BoolLieFamily L M) true)).toLinearMap.restrictScalars ℚ) (pairOrbit D E p q).log = p.log at h
  exact h

theorem pairOrbitSymbol_first_projection
    (p : D.filtration.realification.PolynomialOrbit w)
    (q : E.filtration.realification.PolynomialOrbit w) :
    realificationLieHom
      ((pi (pairModels D E)).filtration.filteredPolynomialSymbolMap D.filtration
        (liePiEval (R := ℚ) true) (pairFirstProjection_filtered D E) w)
      (pairOrbitSymbol D E p q b ω hF).coord =
        D.filtration.realSymbolOfPolynomial c ν hG w p.log := by
  have h := (pi (pairModels D E)).filtration.realFilteredPolynomialSymbolMap_polynomial
    D.filtration (liePiEval (R := ℚ) true) (pairFirstProjection_filtered D E)
    b ω hF c ν hG w ⟨(pairOrbit D E p q).log, (pairOrbit D E p q).property⟩
  change realificationLieHom
      ((pi (pairModels D E)).filtration.filteredPolynomialSymbolMap D.filtration
        (liePiEval (R := ℚ) true) (pairFirstProjection_filtered D E) w)
      (pairOrbitSymbol D E p q b ω hF).coord =
    D.filtration.realSymbolOfPolynomial c ν hG w
      (VectorPolynomial.map ((realificationLieHom (liePiEval (R := ℚ)
        (M := BoolLieFamily L M) true)).toLinearMap.restrictScalars ℚ) (pairOrbit D E p q).log) at h
  refine h.trans (congrArg (D.filtration.realSymbolOfPolynomial c ν hG w) ?_)
  exact pairOrbit_first_projection_log D E w p q

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ControlledDetectedTranslationBaseBounds
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (hb : BasisHomogeneousBrackets b ω) (w : σ → ℕ)

theorem realSymbolRepresentative_eq_homogeneous_map (x : F.RealPolynomialSymbol w) :
    F.realSymbolRepresentative b ω hF w x =
      VectorPolynomial.map
        ((realificationLieHom (F.homogeneousAssociatedGradedEquiv b ω hF hb).toLieHom).toLinearMap.restrictScalars ℚ)
        (F.realGradedSymbolPolynomial b ω hF w x) :=
  F.realSymbolRepresentative_eq_map b ω hF w x

theorem realSymbolRepresentative_homogeneous_coefficient (x : F.RealPolynomialSymbol w)
    (α : σ →₀ ℕ) :
    coefficients (F.realSymbolRepresentative b ω hF w x) α =
      realificationLieHom (F.homogeneousAssociatedGradedEquiv b ω hF hb).toLieHom
        (coefficients (F.realGradedSymbolPolynomial b ω hF w x) α) :=
  F.realSymbolRepresentative_coefficient_splitting b ω hF w x α

theorem realSymbolRepresentative_homogeneous_eval (x : F.RealPolynomialSymbol w)
    (t : σ → ℝ) :
    eval₂ t (F.realSymbolRepresentative b ω hF w x) =
      realificationLieHom (F.homogeneousAssociatedGradedEquiv b ω hF hb).toLieHom
        (eval₂ t (F.realGradedSymbolPolynomial b ω hF w x)) :=
  F.realSymbolRepresentative_eval₂ b ω hF w x t

theorem realSymbolRepresentative_mem_homogeneous_image
    (W : LieSubalgebra ℚ F.AssociatedGraded) (x : F.RealPolynomialSymbol w)
    (hx : x ∈ realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF w W))
    (t : σ → ℝ) :
    eval₂ t (F.realSymbolRepresentative b ω hF w x) ∈
      realificationLieSubalgebra (W.map (F.homogeneousAssociatedGradedEquiv b ω hF hb).toLieHom) := by
  rw [F.realSymbolRepresentative_homogeneous_eval b ω hF hb w x t,
    realificationLieSubalgebra_map]
  exact ⟨_, (F.mem_real_symbolPointwiseSubalgebra_iff_values b ω hF w W x).mp hx t, rfl⟩

theorem realSymbolRepresentative_coefficients_mem_homogeneous_image
    (W : LieSubalgebra ℚ F.AssociatedGraded) (x : F.RealPolynomialSymbol w)
    (hx : x ∈ realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF w W))
    (α : σ →₀ ℕ) :
    coefficients (F.realSymbolRepresentative b ω hF w x) α ∈
      realificationLieSubalgebra (W.map (F.homogeneousAssociatedGradedEquiv b ω hF hb).toLieHom) := by
  rw [F.realSymbolRepresentative_homogeneous_coefficient b ω hF hb w x α,
    realificationLieSubalgebra_map]
  exact ⟨_, (F.mem_real_symbolPointwiseSubalgebra_iff_coefficients b ω hF w W x).mp hx α, rfl⟩

end Erdos3.NilpotentLieFiltration

namespace Erdos3.PolynomialTranslationLie

open Module VectorPolynomial
open scoped TensorProduct

variable {B U : Type*} [Fintype B]
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)

theorem weightedSymbolRepresentative_mem_associatedGraded_image
    (v : U → ℕ) (W : LieSubalgebra ℚ (weightedFiltration w d hwd).AssociatedGraded)
    (x : (weightedFiltration w d hwd).RealPolynomialSymbol v)
    (hx : x ∈ realificationLieSubalgebra
      ((weightedFiltration w d hwd).symbolPointwiseSubalgebra
        (weightedBasis w d hw) (weightedBasisGrade w d)
        (weightedFiltration_layer_eq_span w d hw hwd) v W)) (t : U → ℝ) :
    eval₂ t ((weightedFiltration w d hwd).realSymbolRepresentative
      (weightedBasis w d hw) (weightedBasisGrade w d)
      (weightedFiltration_layer_eq_span w d hw hwd) v x) ∈
      realificationLieSubalgebra (W.map (weightedAssociatedGradedEquiv w d hw hwd).toLieHom) :=
  (weightedFiltration w d hwd).realSymbolRepresentative_mem_homogeneous_image
    (weightedBasis w d hw) (weightedBasisGrade w d)
    (weightedFiltration_layer_eq_span w d hw hwd)
    (weightedBasis_homogeneous_brackets w d hw) v W x hx t

theorem translationPolynomialSymbolLift_value_mem_associatedGraded_image
    (W : LieSubalgebra ℚ (weightedFiltration w d hwd).AssociatedGraded)
    (P : (weightedFiltration w d hwd).RealPolynomialSymbolGroup (fun _ : U => 1))
    (hP : P.coord ∈ realificationLieSubalgebra
      ((weightedFiltration w d hwd).symbolPointwiseSubalgebra
        (weightedBasis w d hw) (weightedBasisGrade w d)
        (weightedFiltration_layer_eq_span w d hw hwd) (fun _ : U => 1) W)) (t : U → ℝ) :
    ((weightedFiltration w d hwd).realification.polynomialOrbitRealEval
      (fun _ : U => 1) t (translationPolynomialSymbolLift w d hw hwd P)).coord ∈
      realificationLieSubalgebra (W.map (weightedAssociatedGradedEquiv w d hw hwd).toLieHom) := by
  have h := weightedSymbolRepresentative_mem_associatedGraded_image w d hw hwd
    (fun _ : U => 1) W P.coord hP t
  change eval₂ t (translationPolynomialSymbolLift w d hw hwd P).log ∈ _
  rw [translationPolynomialSymbolLift_log]
  convert h using 1

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.NilpotentLieFiltration
open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι κ L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s t : ℕ}
    (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (c : Basis κ ℚ M) (ν : κ → ℕ)
    (hG : ∀ j, G.layer j = Submodule.span ℚ (c '' {i | j ≤ ν i}))
    (hc : BasisHomogeneousBrackets c ν)
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)
    (w : σ → ℕ)

 theorem realGradedSymbolPolynomial_filteredMap_coefficient
    (x : F.RealPolynomialSymbol w) (α : σ →₀ ℕ) :
    coefficients (G.realGradedSymbolPolynomial c ν hG w
      (realificationLieHom (F.filteredPolynomialSymbolMap G φ hφ w) x)) α =
      realificationLieHom (F.associatedGradedMap G φ hφ)
        (coefficients (F.realGradedSymbolPolynomial b ω hF w x) α) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    rw [realificationLieHom_tmul, G.realGradedSymbolPolynomial_coefficient_tmul,
      F.realGradedSymbolPolynomial_coefficient_tmul, realificationLieHom_tmul,
      F.gradedSymbolPolynomial_filteredMap_coefficient G b ω hF c ν hG φ hφ w]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

 theorem projected_realSymbolRepresentative_coefficient
    (x : F.RealPolynomialSymbol w) (α : σ →₀ ℕ) :
    coefficients (G.realSymbolRepresentative c ν hG w
      (realificationLieHom (F.filteredPolynomialSymbolMap G φ hφ w) x)) α =
      realificationLieHom (F.homogeneousGradedProjection G c ν hG hc φ hφ)
        (coefficients (F.realGradedSymbolPolynomial b ω hF w x) α) := by
  rw [G.realSymbolRepresentative_homogeneous_coefficient c ν hG hc,
    F.realGradedSymbolPolynomial_filteredMap_coefficient G b ω hF c ν hG φ hφ w]
  change (G.homogeneousAssociatedGradedEquiv c ν hG hc).toLinearEquiv.toLinearMap.baseChange ℝ
      ((F.associatedGradedMap G φ hφ).toLinearMap.baseChange ℝ _) =
    (((G.homogeneousAssociatedGradedEquiv c ν hG hc).toLinearEquiv.toLinearMap.comp
      (F.associatedGradedMap G φ hφ).toLinearMap).baseChange ℝ) _
  rw [LinearMap.baseChange_comp]
  rfl

theorem homogeneousProjected_scalar_coordinate (η : M →ₗ[ℚ] ℚ)
    (x : F.RealPolynomialSymbol w) :
    coordinate (realifyFunctional
      (η.comp (F.homogeneousGradedProjection G c ν hG hc φ hφ).toLinearMap)).toAddMonoidHom
        (F.realGradedSymbolPolynomial b ω hF w x) =
      coordinate (realifyFunctional η).toAddMonoidHom
        (G.realSymbolRepresentative c ν hG w
          (realificationLieHom (F.filteredPolynomialSymbolMap G φ hφ w) x)) := by
  apply MvPolynomial.ext
  intro α
  rw [coeff_coordinate, coeff_coordinate,
    F.projected_realSymbolRepresentative_coefficient G b ω hF c ν hG hc φ hφ w]
  exact realifyFunctional_comp η
    (F.homogeneousGradedProjection G c ν hG hc φ hφ).toLinearMap _

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

theorem homogeneousProjected_scalar_identity
    {σ ι κ L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s t : ℕ}
    (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (c : Basis κ ℚ M) (ν : κ → ℕ)
    (hG : ∀ j, G.layer j = Submodule.span ℚ (c '' {i | j ≤ ν i}))
    (hc : BasisHomogeneousBrackets c ν)
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)
    (w : σ → ℕ) (η : M →ₗ[ℚ] ℚ)
    (x : F.RealPolynomialSymbol w) (y : G.RealPolynomialSymbol w)
    (P : MvPolynomial σ ℝ)
    (hmap : realificationLieHom (F.filteredPolynomialSymbolMap G φ hφ w) x = y)
    (hread : coordinate (realifyFunctional η).toAddMonoidHom
      (G.realSymbolRepresentative c ν hG w y) = P) :
    coordinate (realifyFunctional
      (η.comp (F.homogeneousGradedProjection G c ν hG hc φ hφ).toLinearMap)).toAddMonoidHom
      (F.realGradedSymbolPolynomial b ω hF w x) = P := by
  rw [F.homogeneousProjected_scalar_coordinate G b ω hF c ν hG hc φ hφ w η x,
    hmap, hread]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.PolynomialTranslationLie
open Module RationalFilteredNilmanifold

variable {B L : Type} [Fintype B] [LieRing L] [LieAlgebra ℚ L]
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    [Fintype (WeightedBasisIndex w d)] (M : ℕ) (hM : 0 < M)
    {e : ℕ} (D : RationalFilteredNilmanifold L d e)

noncomputable def detectedTranslationBaseMap :
    (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.AssociatedGraded →ₗ[ℚ]
      (B → ℚ) :=
  (baseLinear.comp (weightedSubalgebra w d).subtype).comp
    (weightedTranslationGradedProjection
      (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration
      w d hw hwd (liePiEval (R := ℚ) true)
      (pairFirstProjection_filtered (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).toLinearMap

noncomputable def detectedTranslationBaseFunctional (i : B) :
    (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.AssociatedGraded →ₗ[ℚ] ℚ :=
  (LinearMap.proj i).comp (detectedTranslationBaseMap w d hw hwd M hM D)

 theorem detectedTranslationBaseFunctional_lie (i : B)
    (x y : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.AssociatedGraded) :
    detectedTranslationBaseFunctional w d hw hwd M hM D i ⁅x, y⁆ = 0 := by
  change (weightedTranslationGradedProjection
    (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration
    w d hw hwd (liePiEval (R := ℚ) true)
    (pairFirstProjection_filtered (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)
      ⁅x, y⁆).val.base i = 0
  rw [LieHom.map_lie]
  rfl

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie
open Module RationalFilteredNilmanifold

variable {B L : Type} [Fintype B] [LieRing L] [LieAlgebra ℚ L]
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    [Fintype (WeightedBasisIndex w d)] (M : ℕ) (hM : 0 < M)
    {e : ℕ} (D : RationalFilteredNilmanifold L d e)

 theorem pairResidueTranslationProjection_coordinate_logHeight {p : ℝ}
    (x : PairAlgebra (weightedSubalgebra w d) L)
    (hx : ∀ j, rationalLogHeight
      ((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).basis.repr x j) ≤ p)
    (i : WeightedBasisIndex w d) :
    rationalLogHeight ((weightedBasis w d hw).repr (x true) i) ≤ p := by
  have h := productProjection_coordinate_logHeight
    (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D) x hx true
    (weightedIndexOrder w d i)
  change rationalLogHeight ((weightedOrderedBasis w d hw).repr (x true)
    (weightedIndexOrder w d i)) ≤ p at h
  have he := weightedOrderedBasis_repr w d hw (x true) (weightedIndexOrder w d i)
  have he' : (weightedOrderedBasis w d hw).repr (x true) (weightedIndexOrder w d i) =
      (weightedBasis w d hw).repr (x true) i :=
    he.trans (congrArg ((weightedBasis w d hw).repr (x true)) ((weightedIndexOrder w d).symm_apply_apply i))
  exact he' ▸ h

 theorem detectedTranslationBaseFunctional_basis_apply
    {ι : Type*} (b : Basis ι ℚ (PairAlgebra (weightedSubalgebra w d) L)) (ω : ι → ℕ)
    (hF : ∀ j,
      (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.layer j =
        Submodule.span ℚ (b '' {i | j ≤ ω i})) (i : B) (j : ι) :
    detectedTranslationBaseFunctional w d hw hwd M hM D i
      ((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.associatedGradedBasis b ω hF j) =
      if ω j = w i then (b j true).val.base i else 0 := by
  let F := (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration
  let φ : PairAlgebra (weightedSubalgebra w d) L →ₗ⁅ℚ⁆ weightedSubalgebra w d :=
    liePiEval (R := ℚ) (M := BoolLieFamily (weightedSubalgebra w d) L) true
  exact weightedTranslationGradedProjection_basis_base F w d hw hwd φ
    (pairFirstProjection_filtered (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)
    b ω hF j i

 theorem detectedTranslationBaseFunctional_basis_logHeight
    {ι : Type*} (b : Basis ι ℚ (PairAlgebra (weightedSubalgebra w d) L)) (ω : ι → ℕ)
    (hF : ∀ j,
      (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.layer j =
        Submodule.span ℚ (b '' {i | j ≤ ω i}))
    {p : ℝ} (hp : 0 ≤ p)
    (hb : ∀ i j, rationalLogHeight
      ((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).basis.repr (b i) j) ≤ p)
    (i : B) (j : ι) :
    rationalLogHeight (detectedTranslationBaseFunctional w d hw hwd M hM D i
      ((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.associatedGradedBasis b ω hF j)) ≤ p := by
  rw [detectedTranslationBaseFunctional_basis_apply w d hw hwd M hM D b ω hF i j]
  split_ifs
  · have hh := pairResidueTranslationProjection_coordinate_logHeight w d hw hwd M hM D
      (b j) (hb j) (Sum.inl i)
    exact (weightedBasis_repr_inl w d hw (b j true) i) ▸ hh
  · simpa [rationalLogHeight] using hp

 theorem detectedTranslationBaseFunctional_basis_height
    {ι : Type*} (b : Basis ι ℚ (PairAlgebra (weightedSubalgebra w d) L)) (ω : ι → ℕ)
    (hF : ∀ j,
      (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.layer j =
        Submodule.span ℚ (b '' {i | j ≤ ω i}))
    {p : ℝ} (hp : 0 ≤ p)
    (hb : ∀ i j, rationalLogHeight
      ((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).basis.repr (b i) j) ≤ p)
    (i : B) (j : ι) :
    RationalHeightLE (detectedTranslationBaseFunctional w d hw hwd M hM D i
      ((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.associatedGradedBasis b ω hF j))
      ⌈Real.exp p⌉₊ :=
  rationalHeightLE_ceil_exp
    (detectedTranslationBaseFunctional_basis_logHeight w d hw hwd M hM D b ω hF hp hb i j)

theorem detectedTranslationBaseFunctional_value_logHeight
    {ι : Type*} [Fintype ι]
    (b : Basis ι ℚ (PairAlgebra (weightedSubalgebra w d) L)) (ω : ι → ℕ)
    (hF : ∀ j,
      (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.layer j =
        Submodule.span ℚ (b '' {i | j ≤ ω i}))
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hb : ∀ i j, rationalLogHeight
      ((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).basis.repr (b i) j) ≤ p)
    (x : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.AssociatedGraded)
    (hx : ∀ j, rationalLogHeight
      (((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.associatedGradedBasis b ω hF).repr x j) ≤ p)
    (i : B) :
    rationalLogHeight (detectedTranslationBaseFunctional w d hw hwd M hM D i x) ≤ (p + 2)^4 :=
  rational_functional_value_logHeight _ _ hp hι
    (detectedTranslationBaseFunctional_basis_logHeight w d hw hwd M hM D b ω hF hp hb i) x hx

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.NilpotentLieFiltration
open Module VectorPolynomial MvPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (v : σ → ℕ)

theorem realSymbolRepresentative_coordinate_top
    (P : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) (i : ι) :
    coordinate ((b.baseChange ℝ).coord i).toAddMonoidHom
      (F.realSymbolRepresentative b ω hF v (F.realSymbolOfPolynomial b ω hF v P)) =
      weightedHomogeneousComponent v (ω i)
        (coordinate ((b.baseChange ℝ).coord i).toAddMonoidHom P) := by
  classical
  apply MvPolynomial.ext
  intro α
  rw [coeff_coordinate, coeff_weightedHomogeneousComponent, coeff_coordinate]
  simp only [LinearMap.toAddMonoidHom_coe, Basis.coord_apply]
  by_cases h : Finsupp.weight v α = ω i
  · rw [ite_eq_left h]
    have hh := (F.realSymbolRepresentative_coefficient b ω hF v _ ⟨(α, i), h⟩).trans
      (F.realSymbolOfPolynomial_coordinate b ω hF v P ⟨(α, i), h⟩)
    convert hh using 1
  · rw [ite_eq_right h]
    have hh := F.realSymbolRepresentative_coefficient_of_ne b ω hF v
      (F.realSymbolOfPolynomial b ω hF v P) α i h
    convert hh using 1

end Erdos3.NilpotentLieFiltration

namespace Erdos3.PolynomialTranslationLie
open Module VectorPolynomial MvPolynomial RationalFilteredNilmanifold
open scoped TensorProduct

variable {U B L ι : Type} [Fintype B] [LieRing L] [LieAlgebra ℚ L]
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    [Fintype (WeightedBasisIndex w d)] (M : ℕ) (hM : 0 < M)
    {e : ℕ} (D : RationalFilteredNilmanifold L d e)

omit [Fintype (WeightedBasisIndex w d)] in
theorem realifyTranslationBaseFunctional_eq_coord (i : B) :
    realifyFunctional ((LinearMap.proj i).comp
      (baseLinear.comp (weightedSubalgebra w d).subtype)) =
      ((weightedBasis w d hw).baseChange ℝ).coord (Sum.inl i) := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    rw [realifyFunctional_tmul]
    change a * (x.val.base i : ℝ) =
      ((weightedBasis w d hw).baseChange ℝ).repr (a ⊗ₜ[ℚ] x) (Sum.inl i)
    rw [Basis.baseChange_repr_tmul, weightedBasis_repr_inl]
    simp only [Rat.smul_def, mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

variable (b : Basis ι ℚ (PairAlgebra (weightedSubalgebra w d) L)) (ω : ι → ℕ)
    (hLayers : ∀ j,
      (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.layer j =
        Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem detectedTranslationBaseFunctional_pairOrbitSymbol
    (p : (weightedFiltration w d hwd).realification.PolynomialOrbit (fun _ : U => 1))
    (q : D.filtration.realification.PolynomialOrbit (fun _ : U => 1)) (i : B) :
    (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.scalarSymbolPolynomial
      b ω hLayers (fun _ : U => 1) (detectedTranslationBaseFunctional w d hw hwd M hM D i)
      (pairOrbitSymbol (weightedTranslationResidueNilmanifold w d hw hwd M hM) D
        p q b ω hLayers) =
      weightedHomogeneousComponent (fun _ : U => 1) (w i)
        (coordinate (((weightedBasis w d hw).baseChange ℝ).coord (Sum.inl i)).toAddMonoidHom p.log) := by
  let N := pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)
  let G := weightedFiltration w d hwd
  let η := (LinearMap.proj i).comp (baseLinear.comp (weightedSubalgebra w d).subtype)
  have h := N.filtration.homogeneousProjected_scalar_coordinate G b ω hLayers
    (weightedBasis w d hw) (weightedBasisGrade w d)
    (weightedFiltration_layer_eq_span w d hw hwd)
    (weightedBasis_homogeneous_brackets w d hw)
    (liePiEval (R := ℚ) true)
    (pairFirstProjection_filtered (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)
    (fun _ : U => 1) η
    (pairOrbitSymbol (weightedTranslationResidueNilmanifold w d hw hwd M hM) D
      p q b ω hLayers).coord
  change N.filtration.scalarSymbolPolynomial b ω hLayers (fun _ : U => 1)
      (detectedTranslationBaseFunctional w d hw hwd M hM D i)
      (pairOrbitSymbol (weightedTranslationResidueNilmanifold w d hw hwd M hM) D
        p q b ω hLayers) = _ at h
  have hp := pairOrbitSymbol_first_projection
    (weightedTranslationResidueNilmanifold w d hw hwd M hM) D (fun _ : U => 1)
    b ω hLayers (weightedBasis w d hw) (weightedBasisGrade w d)
    (weightedFiltration_layer_eq_span w d hw hwd) p q
  change realificationLieHom
    (N.filtration.filteredPolynomialSymbolMap G (liePiEval (R := ℚ) true)
      (pairFirstProjection_filtered (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)
      (fun _ : U => 1))
      (pairOrbitSymbol (weightedTranslationResidueNilmanifold w d hw hwd M hM) D
        p q b ω hLayers).coord =
    G.realSymbolOfPolynomial (weightedBasis w d hw) (weightedBasisGrade w d)
      (weightedFiltration_layer_eq_span w d hw hwd) (fun _ : U => 1) p.log at hp
  rw [hp] at h
  dsimp only [η] at h
  rw [realifyTranslationBaseFunctional_eq_coord w d hw] at h
  exact h.trans (G.realSymbolRepresentative_coordinate_top
    (weightedBasis w d hw) (weightedBasisGrade w d)
    (weightedFiltration_layer_eq_span w d hw hwd) (fun _ : U => 1) p.log (Sum.inl i))

theorem detectedTranslationBaseFunctional_majorOrbitSymbol
    (F : MvPolynomial (U ⊕ B) ℝ)
    (hF : F ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
    (A : B → MvPolynomial U ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i)
    (q : D.filtration.realification.PolynomialOrbit (fun _ : U => 1)) (i : B) :
    (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.scalarSymbolPolynomial
      b ω hLayers (fun _ : U => 1) (detectedTranslationBaseFunctional w d hw hwd M hM D i)
      (pairOrbitSymbol (weightedTranslationResidueNilmanifold w d hw hwd M hM) D
        (majorTranslationPolynomialOrbit w d hw hwd F hF A hA) q b ω hLayers) =
      weightedHomogeneousComponent (fun _ : U => 1) (w i) (A i) := by
  rw [detectedTranslationBaseFunctional_pairOrbitSymbol w d hw hwd M hM D b ω hLayers,
    majorTranslationPolynomialOrbit_base_coordinate w d hw hwd F hF A hA]

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie
open Module RationalFilteredNilmanifold VectorPolynomial

variable {B L : Type} [Fintype B] [LieRing L] [LieAlgebra ℚ L]
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    [Fintype (WeightedBasisIndex w d)] (M : ℕ) (hM : 0 < M)
    {e : ℕ} (D : RationalFilteredNilmanifold L d e)
    {ι : Type*} [Fintype ι]
    (b : Basis ι ℚ (PairAlgebra (weightedSubalgebra w d) L)) (ω : ι → ℕ)
    (hF : ∀ j,
      (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.layer j =
        Submodule.span ℚ (b '' {i | j ≤ ω i}))

 theorem detectedTranslationBase_slow_coefficients
    {σ : Type*} (u : σ → ℕ) (T : σ → ℝ) (hT : ∀ a, 0 < T a)
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hb : ∀ i j, rationalLogHeight
      ((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).basis.repr (b i) j) ≤ p)
    (E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup u)
    (hE : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.SymbolSlowBound
      b ω hF u T (Real.exp p) E) (i : B) (α : σ →₀ ℕ) :
    |((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.scalarSymbolPolynomial
        b ω hF u (detectedTranslationBaseFunctional w d hw hwd M hM D i) E).coeff α| ≤
      Real.exp ((p + 3)^3) / monomialScale T α := by
  have hcoeff := (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.scalarSymbolPolynomial_slow_coefficients_of_height b ω hF u
    (detectedTranslationBaseFunctional w d hw hwd M hM D i) T hT (Real.exp_pos p).le
    (detectedTranslationBaseFunctional_basis_height w d hw hwd M hM D b ω hF hp hb i) E hE α
  exact le_trans hcoeff
    (div_le_div_of_nonneg_right
      (detectedTranslationCoordinate_slow_factor_le_exp (Fintype.card ι) hp hι)
      (monomialScale_pos T hT α).le)

 theorem detectedTranslationBase_exists_common_coefficient_grid
    {σ : Type*} (u : σ → ℕ)
    {p : ℝ} (hp : 0 ≤ p) (hB : (Fintype.card B : ℝ) ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p)
    (hb : ∀ i j, rationalLogHeight
      ((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).basis.repr (b i) j) ≤ p)
    (m : ℕ) (hm : 0 < m) (hmp : (m : ℝ) ≤ Real.exp p)
    (Q : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup u)
    (hQ : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.SymbolRationalGrid
      b ω hF u m Q) :
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.exp ((p + 3)^3) ∧
      ∀ i, realPolynomialCoefficientGrid q
        ((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.scalarSymbolPolynomial
          b ω hF u (detectedTranslationBaseFunctional w d hw hwd M hM D i) Q) := by
  let F := (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration
  obtain ⟨q, hq, hqbound, hgrid⟩ := F.scalarSymbolPolynomial_family_exists_coefficient_grid
    b ω hF u (detectedTranslationBaseFunctional w d hw hwd M hM D)
    (detectedTranslationBaseFunctional_basis_height w d hw hwd M hM D b ω hF hp hb)
    m hm Q hQ
  exact ⟨q, hq,
    detectedTranslationCoordinate_denominator_le_exp (Fintype.card B) (Fintype.card ι) m q
      hp hB hι hmp hqbound, hgrid⟩

end Erdos3.PolynomialTranslationLie

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.TranslationMajorDetectedPotential
noncomputable section
namespace OAI

section

namespace Erdos3

theorem linearRestrictionArithmeticBudget_le_exp (n m d H K : ℕ) {p P Q : ℝ}
    (hp : 0 ≤ p) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hn : (n : ℝ) ≤ p) (hm : (m : ℝ) ≤ p)
    (hH : (H : ℝ) ≤ Real.exp P) (hK : (K : ℝ) ≤ Real.exp Q) :
    (((((n + 1) ^ d * K) * (m * H + 1) ^ d) *
      (K ^ ((n + 1) ^ d) * H ^ ((n * m) * d)) : ℕ) : ℝ) ≤
        Real.exp ((d : ℝ) * p + Q + (d : ℝ) * (p + P + 1) +
          (p + 1) ^ d * Q + p * p * d * P) := by
  have hn1 : (n : ℝ) + 1 ≤ Real.exp p :=
    (add_le_add hn (le_refl 1)).trans (Real.add_one_le_exp p)
  have hnPow : ((n : ℝ) + 1) ^ d ≤ Real.exp ((d : ℝ) * p) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) hn1 d
  have hmexp : (m : ℝ) ≤ Real.exp p := by
    exact hm.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp p))
  have hmH : (m : ℝ) * H ≤ Real.exp (p + P) := by
    rw [Real.exp_add]
    exact mul_le_mul hmexp hH (Nat.cast_nonneg H) (Real.exp_nonneg p)
  have hmH1 : (m : ℝ) * H + 1 ≤ Real.exp (p + P + 1) := by
    simpa only [add_comm] using one_add_le_exp_succ (add_nonneg hp hP) hmH
  have hmPow : ((m : ℝ) * H + 1) ^ d ≤ Real.exp ((d : ℝ) * (p + P + 1)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) hmH1 d
  have hKPow : (K : ℝ) ^ ((n + 1) ^ d) ≤ Real.exp ((p + 1) ^ d * Q) := by
    calc
      _ ≤ (Real.exp Q) ^ ((n + 1) ^ d) := pow_le_pow_left₀ (Nat.cast_nonneg K) hK _
      _ = Real.exp ((((n : ℝ) + 1) ^ d) * Q) := by
        rw [← Real.exp_nat_mul]
        simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (add_le_add hn (le_refl 1)) d) hQ)
  have hHPow : (H : ℝ) ^ ((n * m) * d) ≤ Real.exp (p * p * d * P) := by
    calc
      _ ≤ (Real.exp P) ^ ((n * m) * d) := pow_le_pow_left₀ (Nat.cast_nonneg H) hH _
      _ = Real.exp ((n : ℝ) * m * d * P) := by
        rw [← Real.exp_nat_mul]
        simp only [Nat.cast_mul]
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul hn hm (Nat.cast_nonneg m) hp)
          (Nat.cast_nonneg d)) hP)
  have hfront := mul_le_mul hnPow hK (Nat.cast_nonneg K) (Real.exp_nonneg _)
  have hscaled := mul_le_mul hfront hmPow (by positivity) (by positivity)
  have hden := mul_le_mul hKPow hHPow (by positivity) (Real.exp_nonneg _)
  have htotal := mul_le_mul hscaled hden (by positivity) (by positivity)
  push_cast
  refine htotal.trans_eq ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

end Erdos3

end

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators

variable {σ : Type*} [Fintype σ]

theorem weightedPolynomialPotential_coeff (w : σ → ℕ) (d : ℕ)
    (P : σ → MvPolynomial σ ℚ) (m : σ →₀ ℕ) :
    (weightedPolynomialPotential w d P).coeff m =
      ∑ i, ((w i : ℚ) / d) * (X i * P i).coeff m := by
  classical
  rw [weightedPolynomialPotential, Finset.smul_sum, coeff_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, coeff_smul]
  simp only [smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem weightedPolynomialPotential_height (w : σ → ℕ) {d H : ℕ}
    (hd : 0 < d) (P : σ → MvPolynomial σ ℚ)
    (hweight : ∀ i, w i ≤ d) (hP : ∀ i, RationalPolynomialHeightLE (P i) H) :
    RationalPolynomialHeightLE (weightedPolynomialPotential w d P)
      ((Fintype.card σ + 1) * (d * H) ^ Fintype.card σ) := by
  classical
  intro m
  rw [weightedPolynomialPotential_coeff]
  apply rationalHeightLE_sum
  intro i
  have hw : RationalHeightLE ((w i : ℚ) / d) d := by
    simpa only [Int.cast_natCast, Int.natAbs_natCast] using
      rationalHeightLE_fraction (w i : ℤ) (d : ℤ)
        (by exact_mod_cast hd.ne') (by simpa using hweight i) (by simp)
  exact hw.mul (by simpa only [mul_comm] using (hP i).mul_X i m)

theorem weightedPolynomialPotential_coefficient_grid (w : σ → ℕ) {d : ℕ}
    (hd : 0 < d) (P : σ → MvPolynomial σ ℚ) (l : ℕ)
    (hP : ∀ i m, ∃ z : ℤ, (z : ℚ) = (l : ℚ) * (P i).coeff m)
    (m : σ →₀ ℕ) :
    ∃ z : ℤ, (z : ℚ) = ((d * l : ℕ) : ℚ) *
      (weightedPolynomialPotential w d P).coeff m := by
  classical
  have hX (i : σ) : ∃ z : ℤ, (z : ℚ) = (l : ℚ) * (X i * P i).coeff m := by
    rw [coeff_X_mul']
    split_ifs
    · exact hP i _
    · exact ⟨0, by simp⟩
  choose z hz using hX
  refine ⟨∑ i, (w i : ℤ) * z i, ?_⟩
  rw [weightedPolynomialPotential_coeff, Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [hz]
  field_simp

theorem exists_controlled_weighted_polynomial_primitive (w : σ → ℕ) {d H : ℕ}
    (hd : 0 < d) (P : σ → MvPolynomial σ ℚ)
    (hweight : ∀ i, w i ≤ d)
    (hhom : ∀ i, (P i).IsWeightedHomogeneous w (d - w i))
    (hclosed : ∀ i j, pderiv i (P j) = pderiv j (P i))
    (hP : ∀ i, RationalPolynomialHeightLE (P i) H) :
    ∃ V : MvPolynomial σ ℚ, V.IsWeightedHomogeneous w d ∧
      (∀ i, pderiv i V = P i) ∧
      RationalPolynomialHeightLE V
        ((Fintype.card σ + 1) * (d * H) ^ Fintype.card σ) :=
  ⟨weightedPolynomialPotential w d P,
    weightedPolynomialPotential_homogeneous w d P hweight hhom,
    weightedPolynomialPotential_pderiv w hd P hweight hhom hclosed,
    weightedPolynomialPotential_height w hd P hweight hP⟩

end Erdos3

end

section

namespace Erdos3

noncomputable def linearRestrictionLogPolynomial (d : ℕ) (P Q : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C d * Polynomial.X + Q +
    Polynomial.C d * (Polynomial.X + P + 1) +
    (Polynomial.X + 1) ^ d * Q +
    Polynomial.X * Polynomial.X * Polynomial.C d * P

theorem linearRestrictionLogPolynomial_eval (d : ℕ) (P Q : Polynomial ℕ) (p : ℝ) :
    (linearRestrictionLogPolynomial d P Q).eval₂ (Nat.castRingHom ℝ) p =
      (d : ℝ) * p + Q.eval₂ (Nat.castRingHom ℝ) p +
      (d : ℝ) * (p + P.eval₂ (Nat.castRingHom ℝ) p + 1) +
      (p + 1) ^ d * Q.eval₂ (Nat.castRingHom ℝ) p +
      p * p * d * P.eval₂ (Nat.castRingHom ℝ) p := by
  simp only [linearRestrictionLogPolynomial, Polynomial.eval₂_add,
    Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C, Polynomial.eval₂_one, Nat.coe_castRingHom]

noncomputable def projectedPotentialLogPolynomial (d : ℕ) : Polynomial ℕ :=
  let U := linearRestrictionLogPolynomial d Polynomial.X Polynomial.X
  let V := Polynomial.X + Polynomial.X * (Polynomial.C d + U)
  linearRestrictionLogPolynomial d ((Polynomial.X + 2) ^ 7) V

theorem potential_integration_height_le_exp (n d K : ℕ) {p P : ℝ}
    (hP : 0 ≤ P) (hn : (n : ℝ) ≤ p)
    (hK : (K : ℝ) ≤ Real.exp P) :
    (((n + 1) * (d * K) ^ n : ℕ) : ℝ) ≤
      Real.exp (p + p * ((d : ℝ) + P)) := by
  have hn1 : (n : ℝ) + 1 ≤ Real.exp p :=
    (add_le_add hn (le_refl 1)).trans (Real.add_one_le_exp p)
  have hd : (d : ℝ) ≤ Real.exp d := by linarith [Real.add_one_le_exp (d : ℝ)]
  have hbase : (d : ℝ) * K ≤ Real.exp ((d : ℝ) + P) := by
    rw [Real.exp_add]
    exact mul_le_mul hd hK (Nat.cast_nonneg _) (Real.exp_nonneg _)
  have hpow := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg K)) hbase n
  rw [← Real.exp_nat_mul] at hpow
  push_cast
  calc
    _ ≤ Real.exp p * Real.exp ((n : ℝ) * ((d : ℝ) + P)) :=
      mul_le_mul hn1 hpow (by positivity) (Real.exp_nonneg _)
    _ = Real.exp (p + (n : ℝ) * ((d : ℝ) + P)) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr
      (add_le_add (le_refl p) (mul_le_mul_of_nonneg_right hn (by positivity)))

theorem linearRestrictionHeight_le_exp_logPolynomial (n m d H K : ℕ)
    (P Q : Polynomial ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hn : (n : ℝ) ≤ p) (hm : (m : ℝ) ≤ p)
    (hH : (H : ℝ) ≤ Real.exp (P.eval₂ (Nat.castRingHom ℝ) p))
    (hK : (K : ℝ) ≤ Real.exp (Q.eval₂ (Nat.castRingHom ℝ) p)) :
    (linearRestrictionHeight n m d H K : ℝ) ≤
      Real.exp ((linearRestrictionLogPolynomial d P Q).eval₂ (Nat.castRingHom ℝ) p) := by
  rw [linearRestrictionLogPolynomial_eval]
  exact linearRestrictionArithmeticBudget_le_exp n m d H K hp
    (natPolynomial_eval_nonneg P hp) (natPolynomial_eval_nonneg Q hp) hn hm hH hK

def projectedPotentialHeight (N n d H : ℕ) : ℕ :=
  linearRestrictionHeight n N d (rationalKernelHeight N H)
    ((n + 1) * (d * linearRestrictionHeight N n d H H) ^ n)

theorem projectedPotentialHeight_le_exp_logPolynomial (N n d H : ℕ) {p : ℝ}
    (hp : 0 ≤ p) (hn : n ≤ N) (hN : (N : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p) :
    (projectedPotentialHeight N n d H : ℝ) ≤
      Real.exp ((projectedPotentialLogPolynomial d).eval₂ (Nat.castRingHom ℝ) p) := by
  let U := linearRestrictionLogPolynomial d Polynomial.X Polynomial.X
  let V := Polynomial.X + Polynomial.X * (Polynomial.C d + U)
  have hnp : (n : ℝ) ≤ p := (Nat.cast_le.mpr hn).trans hN
  have hfirst : (linearRestrictionHeight N n d H H : ℝ) ≤
      Real.exp (U.eval₂ (Nat.castRingHom ℝ) p) := by
    exact linearRestrictionHeight_le_exp_logPolynomial N n d H H
      Polynomial.X Polynomial.X hp hN hnp (by simpa using hH) (by simpa using hH)
  have hsecond : (((n + 1) * (d * linearRestrictionHeight N n d H H) ^ n : ℕ) : ℝ) ≤
      Real.exp (V.eval₂ (Nat.castRingHom ℝ) p) := by
    simpa only [V, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_X, Polynomial.eval₂_C, Nat.coe_castRingHom] using
      potential_integration_height_le_exp n d (linearRestrictionHeight N n d H H)
        (natPolynomial_eval_nonneg U hp) hnp hfirst
  have hkernel : (rationalKernelHeight N H : ℝ) ≤
      Real.exp (((Polynomial.X + 2) ^ 7 : Polynomial ℕ).eval₂ (Nat.castRingHom ℝ) p) := by
    simpa only [Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_X,
      Polynomial.eval₂_ofNat] using rationalKernelHeight_le_budget N H hp hN hH
  exact linearRestrictionHeight_le_exp_logPolynomial n N d (rationalKernelHeight N H)
    ((n + 1) * (d * linearRestrictionHeight N n d H H) ^ n)
    ((Polynomial.X + 2) ^ 7) V hp hnp hN hkernel hsecond

theorem exists_projectedPotential_height_budget (d : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (N n H : ℕ) (p : ℝ),
      0 ≤ p → n ≤ N → (N : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (projectedPotentialHeight N n d H : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
      ((projectedPotentialHeight N n d H * (N + 1) ^ d : ℕ) : ℝ) ≤
        Real.exp ((p + C) ^ C) ∧
      ((projectedPotentialHeight N n d H ^ ((N + 1) ^ d) : ℕ) : ℝ) ≤
        Real.exp ((p + C) ^ C) := by
  let W := projectedPotentialLogPolynomial d
  let T := W + (W + Polynomial.C d * Polynomial.X) + (Polynomial.X + 1) ^ d * W
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget T
  refine ⟨C, hC, ?_⟩
  intro N n H p hp hn hN hH
  let w := W.eval₂ (Nat.castRingHom ℝ) p
  have hw : 0 ≤ w := natPolynomial_eval_nonneg W hp
  have hd : 0 ≤ (d : ℝ) * p := mul_nonneg (Nat.cast_nonneg _) hp
  have hsw : 0 ≤ (p + 1) ^ d * w := by positivity
  have htotal : w + (w + (d : ℝ) * p) + (p + 1) ^ d * w ≤ (p + C) ^ C := by
    simpa only [T, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_one,
      Nat.coe_castRingHom] using hbound p hp
  have hheight := projectedPotentialHeight_le_exp_logPolynomial N n d H hp hn hN hH
  have hsupport : (((N + 1) ^ d : ℕ) : ℝ) ≤ Real.exp ((d : ℝ) * p) := by
    rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity)
      ((add_le_add hN (le_refl 1)).trans (Real.add_one_le_exp p)) d
  have hsupport' : (((N + 1) ^ d : ℕ) : ℝ) ≤ (p + 1) ^ d := by
    rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    exact pow_le_pow_left₀ (by positivity) (add_le_add hN (le_refl 1)) d
  refine ⟨hheight.trans (Real.exp_le_exp.mpr (by change w ≤ _; linarith)), ?_, ?_⟩
  · calc
      _ ≤ Real.exp w * Real.exp ((d : ℝ) * p) := by
        rw [Nat.cast_mul]
        exact mul_le_mul hheight hsupport (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (w + (d : ℝ) * p) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  · calc
      _ ≤ (Real.exp w) ^ ((N + 1) ^ d) := by
        rw [Nat.cast_pow]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hheight _
      _ = Real.exp ((((N + 1) ^ d : ℕ) : ℝ) * w) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp ((p + 1) ^ d * w) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hsupport' hw)
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

end Erdos3

end

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial
variable {σ : Type*} [Fintype σ]

theorem exists_weighted_potential_on_base_image (w : σ → ℕ) {d : ℕ}
    (hw : ∀ i, 0 < w i) (hd : 0 < d) (hwd : ∀ i, w i ≤ d)
    (U : LieSubalgebra ℚ (PolynomialTranslationLie σ))
    (hbound : U.toSubmodule ≤ (weightedSubalgebra w d).toSubmodule)
    (hgraded : BasisGradedSubmodule (weightedBasis w d hw) (weightedBasisGrade w d)
      (U.toSubmodule.comap (weightedSubalgebra w d).subtype))
    (frequency : PolynomialTranslationLie σ →ₗ[ℚ] ℚ)
    (hfrequency : frequency constantDirection ≠ 0)
    (hkill : ∀ x ∈ U, x ∈ weightedLayer w d d → frequency x = 0) :
    ∃ W : MvPolynomial σ ℚ, W.IsWeightedHomogeneous w d ∧
      ∀ x ∈ U, ∀ z ∈ U.toSubmodule.map baseLinear,
        eval z (scalarDirectionalDerivative x.base W) = eval z x.polynomial := by
  classical
  obtain ⟨n,v,A,_,hv,hvd,hA,hrange,hweight⟩ :=
    exists_ambient_translation_base_coordinates w d hw hwd U.toSubmodule hbound hgraded
  have hbase : ∀ z : Fin n → ℚ, ∃ x ∈ U, x.base = A z := by
    intro z
    have hz : A z ∈ U.toSubmodule.map baseLinear := hrange ▸ A.mem_range_self z
    obtain ⟨x,hx,hxz⟩ := hz
    exact ⟨x,hx,hxz⟩
  obtain ⟨V,hV,hderiv⟩ := exists_potential_on_projected_base_of_graded A hA v w hweight
    hd hw hv hwd hvd U hbound hgraded frequency hfrequency hkill hbase
  obtain ⟨W,hW,hres⟩ := exists_weighted_polynomial_extension A v w hweight hA V hV
  refine ⟨W,hW,fun x hx z hz => ?_⟩
  have hxrange : x.base ∈ A.range := by
    rw [hrange]
    exact ⟨x,hx,rfl⟩
  let x' : baseRange A := ⟨x,hxrange⟩
  obtain ⟨t,ht⟩ := (show z ∈ A.range by rwa [hrange])
  have hpoly : polynomialLinearRestriction A (scalarDirectionalDerivative x.base W) =
      polynomialLinearRestriction A x.polynomial := by
    rw [← apply_projectedBaseCoordinates A hA x', ← scalarDirectionalDerivative_linearRestriction,
      hres]
    exact hderiv x' hx
  have he := congrArg (eval t) hpoly
  simpa only [eval_polynomialLinearRestriction, ht] using he

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial Module

variable {σ τ : Type*} [Fintype σ] [Fintype τ]

theorem weightedBasis_polynomial_height_of_coordinates
    (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
    (x : weightedSubalgebra w d) {H : ℕ} (hH : 1 ≤ H)
    (hx : ∀ i, RationalHeightLE ((weightedBasis w d hw).repr x i) H) :
    RationalPolynomialHeightLE x.val.polynomial H := by
  intro α
  by_cases hα : Finsupp.weight w α < d
  · exact hx (Sum.inr ⟨α, hα⟩)
  · have hz : x.val.polynomial.coeff α = 0 := by
      by_contra hne
      have hb := x.property.2 (MvPolynomial.mem_support_iff.mpr hne)
      change Finsupp.weight w α + 1 ≤ d at hb
      omega
    rw [hz]
    exact rationalHeightLE_zero hH

theorem explicit_projected_weighted_potential
    (w : σ → ℕ) (v : τ → ℕ) {d : ℕ}
    (hd : 0 < d) (hvd : ∀ i, v i ≤ d)
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (hA : Function.Injective A)
    (B : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)) (hBA : ∀ x, B (A x) = x)
    [DecidableEq σ] [DecidableEq τ]
    (hweight : ∀ j i, v j ≠ w i → A (Pi.single j 1) i = 0)
    (hBweight : ∀ i j, w i ≠ v j → B (Pi.single i 1) j = 0)
    (U : LieSubalgebra ℚ (PolynomialTranslationLie σ))
    (hgraded : ∀ x ∈ U, topProjection w d x ∈ U)
    (frequency : PolynomialTranslationLie σ →ₗ[ℚ] ℚ)
    (hfrequency : frequency constantDirection ≠ 0)
    (hkill : ∀ x ∈ U, x ∈ weightedLayer w d d → frequency x = 0)
    (L : τ → PolynomialTranslationLie σ)
    (hL : ∀ j, L j ∈ U) (hbase : ∀ j, (L j).base = A (Pi.single j 1))
    (hhom : ∀ j, (L j).polynomial.IsWeightedHomogeneous w (d - v j)) :
    let P := fun j => polynomialLinearRestriction A (L j).polynomial
    let W := polynomialLinearRestriction B (weightedPolynomialPotential v d P)
    W.IsWeightedHomogeneous w d ∧
      ∀ x ∈ U, x.base ∈ A.range → ∀ z ∈ A.range,
        eval z (scalarDirectionalDerivative x.base W) = eval z x.polynomial := by
  let P := fun j => polynomialLinearRestriction A (L j).polynomial
  let V := weightedPolynomialPotential v d P
  let W := polynomialLinearRestriction B V
  let rel := projectedPotentialRelation A hA w d U hgraded frequency hfrequency hkill
  have hPhom : ∀ j, (P j).IsWeightedHomogeneous v (d - v j) :=
    fun j => polynomialLinearRestriction_isWeightedHomogeneous A v w hweight (hhom j)
  have hlift : ∀ j, (Pi.single j 1, P j) ∈ rel.space := by
    intro j
    apply (mem_relationSpace _ _ _).mpr
    let y : baseRange A := ⟨L j, by
      change (L j).base ∈ A.range
      rw [hbase j]
      exact A.mem_range_self (Pi.single j 1)⟩
    refine ⟨y, hL j, ?_⟩
    apply PolynomialTranslationLie.ext
    · apply hA
      exact (apply_projectedBaseCoordinates A hA y).trans (hbase j)
    · rfl
  have hV : V.IsWeightedHomogeneous v d :=
    weightedPolynomialPotential_homogeneous v d P hvd hPhom
  have hres : polynomialLinearRestriction A W = V :=
    polynomialLinearRestriction_leftInverse A B hBA V
  refine ⟨polynomialLinearRestriction_isWeightedHomogeneous B w v hBweight hV, ?_⟩
  intro x hx hxrange z hz
  let x' : baseRange A := ⟨x, hxrange⟩
  have hderiv : scalarDirectionalDerivative (projectedBaseCoordinates A hA x') V =
      polynomialLinearRestriction A x.polynomial :=
    rel.weighted_potential_derivative P hlift v hd hvd hPhom _ _
      ((mem_relationSpace _ _ _).mpr ⟨x', hx, rfl⟩)
  have hpoly : polynomialLinearRestriction A (scalarDirectionalDerivative x.base W) =
      polynomialLinearRestriction A x.polynomial := by
    rw [← apply_projectedBaseCoordinates A hA x',
      ← scalarDirectionalDerivative_linearRestriction, hres]
    exact hderiv
  obtain ⟨t, ht⟩ := hz
  have he := congrArg (eval t) hpoly
  simpa only [eval_polynomialLinearRestriction, ht] using he

theorem weightedBasis_projection_polynomial_height
    (w : σ → ℕ) (d j : ℕ) (hw : ∀ i, 0 < w i)
    (x : weightedSubalgebra w d) {H : ℕ} (hH : 1 ≤ H)
    (hx : RationalPolynomialHeightLE x.val.polynomial H) :
    RationalPolynomialHeightLE
      (basisGradeProjection (weightedBasis w d hw) (weightedBasisGrade w d) j x).val.polynomial H := by
  intro α
  by_cases hα : Finsupp.weight w α < d
  · rw [weightedBasis_projection_coeff w d j hw x ⟨α, hα⟩]
    split_ifs
    · exact hx α
    · exact rationalHeightLE_zero hH
  · have hz :
        (basisGradeProjection (weightedBasis w d hw) (weightedBasisGrade w d) j x).val.polynomial.coeff α = 0 := by
      by_contra hne
      have hb := (basisGradeProjection (weightedBasis w d hw) (weightedBasisGrade w d) j x).property.2
        (MvPolynomial.mem_support_iff.mpr hne)
      change Finsupp.weight w α + 1 ≤ d at hb
      omega
    rw [hz]
    exact rationalHeightLE_zero hH

end Erdos3.PolynomialTranslationLie

end

section

namespace MvPolynomial
open scoped _root_.MvPolynomial

theorem IsWeightedHomogeneous.totalDegree_le_of_positive_weights
    {σ R : Type*} [CommRing R] {w : σ → ℕ} {d : ℕ}
    {P : MvPolynomial σ R} (hP : P.IsWeightedHomogeneous w d)
    (hw : ∀ i, 0 < w i) : P.totalDegree ≤ d := by
  apply Erdos3.totalDegree_le_of_positive_weightedSupport w hw
  intro α hα
  exact (hP (MvPolynomial.mem_support_iff.mp hα)).le

end MvPolynomial

namespace Erdos3.PolynomialTranslationLie

open _root_.MvPolynomial Module

variable {σ J : Type*} [Fintype σ]

theorem exists_controlled_projected_potential_lifts
    (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (U : Submodule ℚ (PolynomialTranslationLie σ))
    (hU : U ≤ (weightedSubalgebra w d).toSubmodule)
    (hgraded : BasisGradedSubmodule (weightedBasis w d hw) (weightedBasisGrade w d)
      (U.comap (weightedSubalgebra w d).subtype))
    (g : J → PolynomialTranslationLie σ)
    (hspan : Submodule.span ℚ (Set.range g) = U)
    {H : ℕ} (hH : 1 ≤ H)
    (hbaseHeight : ∀ j i, RationalHeightLE ((g j).base i) H)
    (hpolyHeight : ∀ j, RationalPolynomialHeightLE (g j).polynomial H) :
    ∃ (n : ℕ) (v : Fin n → ℕ) (A : (Fin n → ℚ) →ₗ[ℚ] (σ → ℚ))
      (L : Fin n → PolynomialTranslationLie σ),
      n ≤ Fintype.card σ ∧ (∀ j, 0 < v j) ∧ (∀ j, v j ≤ d) ∧
      Function.Injective A ∧ A.range = U.map baseLinear ∧
      (∀ j i, v j ≠ w i → A (Pi.single j 1) i = 0) ∧
      (∀ j i, RationalHeightLE (A (Pi.single j 1) i) H) ∧
      (∀ j, L j ∈ U) ∧ (∀ j, (L j).base = A (Pi.single j 1)) ∧
      (∀ j, (L j).polynomial.IsWeightedHomogeneous w (d - v j)) ∧
      (∀ j, RationalPolynomialHeightLE (L j).polynomial H) ∧
      ∀ j, (L j).polynomial.totalDegree ≤ d := by
  classical
  have hgm : ∀ a, g a ∈ U := by
    intro a
    rw [← hspan]
    exact Submodule.subset_span ⟨a, rfl⟩
  have hspanbase : Submodule.span ℚ (Set.range (fun a => (g a).base)) =
      U.map baseLinear := by
    rw [← hspan, Submodule.map_span, ← Set.range_comp]
    rfl
  obtain ⟨n, v, A, hn, hv, hvd, hinj, hrange, hweight, hheight, hselected⟩ :=
    exists_controlled_graded_base_coordinates w d hw hwd (U.map baseLinear)
      (basisGradedSubmodule_ambient_base_image w d hw U hU hgraded)
      (fun a => (g a).base) hspanbase hH hbaseHeight
  choose a ha using hselected
  let x (j : Fin n) : weightedSubalgebra w d := ⟨g (a j), hU (hgm (a j))⟩
  let y (j : Fin n) : weightedSubalgebra w d :=
    basisGradeProjection (weightedBasis w d hw) (weightedBasisGrade w d) (v j) (x j)
  refine ⟨n, v, A, fun j => (y j).val, hn, hv, hvd, hinj, hrange, hweight,
    hheight, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact hgraded (v j) (x j) (hgm (a j))
  · intro j
    change weightedBaseLinear w d (y j) = A (Pi.single j 1)
    rw [show y j = basisGradeProjection (weightedBasis w d hw)
      (weightedBasisGrade w d) (v j) (x j) from rfl, base_gradeProjection]
    exact (ha j).symm
  · intro j
    exact weightedBasis_projection_isWeightedHomogeneous w d (v j) hw (x j)
  · intro j
    exact weightedBasis_projection_polynomial_height w d (v j) hw (x j) hH
      (hpolyHeight (a j))
  · intro j
    have hhom := weightedBasis_projection_isWeightedHomogeneous w d (v j) hw (x j)
    exact (_root_.OAI.MvPolynomial.IsWeightedHomogeneous.totalDegree_le_of_positive_weights hhom hw).trans (Nat.sub_le d (v j))

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie

open _root_.MvPolynomial Module

variable {σ J : Type*} [Fintype σ]

theorem exists_controlled_projected_potential
    (w : σ → ℕ) {d H : ℕ} (hw : ∀ i, 0 < w i) (hd : 0 < d)
    (hwd : ∀ i, w i ≤ d)
    (U : LieSubalgebra ℚ (PolynomialTranslationLie σ))
    (hbound : U.toSubmodule ≤ (weightedSubalgebra w d).toSubmodule)
    (hgraded : BasisGradedSubmodule (weightedBasis w d hw) (weightedBasisGrade w d)
      (U.toSubmodule.comap (weightedSubalgebra w d).subtype))
    (g : J → PolynomialTranslationLie σ)
    (hspan : Submodule.span ℚ (Set.range g) = U.toSubmodule) (hH : 1 ≤ H)
    (hbase : ∀ j i, RationalHeightLE ((g j).base i) H)
    (hpoly : ∀ j, RationalPolynomialHeightLE (g j).polynomial H)
    (frequency : PolynomialTranslationLie σ →ₗ[ℚ] ℚ)
    (hfrequency : frequency constantDirection ≠ 0)
    (hkill : ∀ x ∈ U, x ∈ weightedLayer w d d → frequency x = 0) :
    ∃ (n : ℕ) (W : MvPolynomial σ ℚ), n ≤ Fintype.card σ ∧
      W.IsWeightedHomogeneous w d ∧
      (∀ x ∈ U, ∀ z ∈ U.toSubmodule.map baseLinear,
        eval z (scalarDirectionalDerivative x.base W) = eval z x.polynomial) ∧
      RationalPolynomialHeightLE W
        (linearRestrictionHeight n (Fintype.card σ) d
          (rationalKernelHeight (Fintype.card σ) H)
          ((n + 1) * (d * linearRestrictionHeight (Fintype.card σ) n d H H) ^ n)) := by
  classical
  obtain ⟨n, v, A, L, hn, hv, hvd, hA, hrange, hweight, hAheight,
    hL, hLbase, hLhom, hLheight, hLdegree⟩ :=
    exists_controlled_projected_potential_lifts w d hw hwd U.toSubmodule
      hbound hgraded g hspan hH hbase hpoly
  obtain ⟨B, hBA, hBweight, hBheight⟩ :=
    exists_controlled_weighted_leftInverse A v w hweight hA hH hAheight
  let P := fun j => polynomialLinearRestriction A (L j).polynomial
  let V := weightedPolynomialPotential v d P
  let W := polynomialLinearRestriction B V
  have hPheight : ∀ j, RationalPolynomialHeightLE (P j)
      (linearRestrictionHeight (Fintype.card σ) n d H H) := by
    intro j
    simpa only [Fintype.card_fin] using polynomialLinearRestriction_height
      A (L j).polynomial (fun i k => hAheight k i) (hLheight j) (hLdegree j)
  have hPhom : ∀ j, (P j).IsWeightedHomogeneous v (d - v j) :=
    fun j => polynomialLinearRestriction_isWeightedHomogeneous A v w hweight (hLhom j)
  have hVheight : RationalPolynomialHeightLE V
      ((n + 1) * (d * linearRestrictionHeight (Fintype.card σ) n d H H) ^ n) := by
    simpa only [Fintype.card_fin] using weightedPolynomialPotential_height v hd P hvd hPheight
  have hVhom : V.IsWeightedHomogeneous v d :=
    weightedPolynomialPotential_homogeneous v d P hvd hPhom
  have hW := explicit_projected_weighted_potential w v hd hvd A hA B hBA hweight hBweight
    U (fun _ hx => topProjection_mem_of_basisGraded w d hw hd U.toSubmodule hbound hgraded hx)
    frequency hfrequency hkill L hL hLbase hLhom
  refine ⟨n, W, hn, hW.1, ?_, ?_⟩
  · intro x hx z hz
    apply hW.2 x hx
    · rw [hrange]
      exact ⟨x, hx, rfl⟩
    · rwa [hrange]
  · simpa only [Fintype.card_fin] using polynomialLinearRestriction_height B V
      (fun i j => hBheight j i) hVheight (_root_.OAI.MvPolynomial.IsWeightedHomogeneous.totalDegree_le_of_positive_weights hVhom hv)

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie

open _root_.MvPolynomial

theorem exists_controlled_projected_potential_bounds (d : ℕ) (hd : 0 < d) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ J : Type*} [Fintype σ] (w : σ → ℕ) (hw : ∀ i, 0 < w i),
      (∀ i, w i ≤ d) →
      ∀ U : LieSubalgebra ℚ (PolynomialTranslationLie σ),
      U.toSubmodule ≤ (weightedSubalgebra w d).toSubmodule →
      BasisGradedSubmodule (weightedBasis w d hw) (weightedBasisGrade w d)
        (U.toSubmodule.comap (weightedSubalgebra w d).subtype) →
      ∀ (g : J → PolynomialTranslationLie σ),
      Submodule.span ℚ (Set.range g) = U.toSubmodule →
      ∀ H : ℕ, 1 ≤ H →
      (∀ j i, RationalHeightLE ((g j).base i) H) →
      (∀ j, RationalPolynomialHeightLE (g j).polynomial H) →
      ∀ (frequency : PolynomialTranslationLie σ →ₗ[ℚ] ℚ),
      frequency constantDirection ≠ 0 →
      (∀ x ∈ U, x ∈ weightedLayer w d d → frequency x = 0) →
      ∀ p : ℝ, 0 ≤ p → (Fintype.card σ : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      ∃ (W : MvPolynomial σ ℚ) (q : ℕ),
        W.IsWeightedHomogeneous w d ∧
        (∀ x ∈ U, ∀ z ∈ U.toSubmodule.map baseLinear,
          eval z (scalarDirectionalDerivative x.base W) = eval z x.polynomial) ∧
        0 < q ∧ (q : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        (fun α => W.coeff α) ∈ denominatorGrid q ∧
        realPolynomialMass (map (algebraMap ℚ ℝ) W) ≤ Real.exp ((p + C) ^ C) ∧
        ∀ α, ((W.coeff α).num.natAbs : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
          ((W.coeff α).den : ℝ) ≤ Real.exp ((p + C) ^ C) := by
  obtain ⟨C, hC, hbudget⟩ := exists_projectedPotential_height_budget d
  refine ⟨C, hC, ?_⟩
  intro σ J _ w hw hwd U hbound hgraded g hspan H hH hbase hpoly
    frequency hfrequency hkill p hp hN hHp
  obtain ⟨n, W, hn, hW, hderiv, hheight⟩ := exists_controlled_projected_potential
    w hw hd hwd U hbound hgraded g hspan hH hbase hpoly frequency hfrequency hkill
  change RationalPolynomialHeightLE W (projectedPotentialHeight (Fintype.card σ) n d H) at hheight
  have hb := hbudget (Fintype.card σ) n H p hp hn hN hHp
  have hdegree := _root_.OAI.MvPolynomial.IsWeightedHomogeneous.totalDegree_le_of_positive_weights hW hw
  have hcard : W.support.card ≤ (Fintype.card σ + 1) ^ d :=
    boundedExponentSet_card_le W.support d (fun _ hα => (le_totalDegree hα).trans hdegree)
  have hden : polynomialDenominator W ≤
      projectedPotentialHeight (Fintype.card σ) n d H ^ ((Fintype.card σ + 1) ^ d) :=
    (polynomialDenominator_le W hheight).trans
      (Nat.pow_le_pow_right hheight.one_le hcard)
  refine ⟨W, polynomialDenominator W, hW, hderiv, polynomialDenominator_pos W,
    (Nat.cast_le.mpr hden).trans hb.2.2, polynomialDenominator_coefficientGrid W, ?_, ?_⟩
  · have hm := rationalPolynomial_realMass_le W hheight hdegree
    exact hm.trans (by simpa only [Nat.mul_comm] using hb.2.1)
  · intro α
    exact ⟨(Nat.cast_le.mpr (hheight α).1).trans hb.1,
      (Nat.cast_le.mpr (hheight α).2).trans hb.1⟩

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie

open _root_.MvPolynomial

theorem exists_intrinsic_controlled_projected_potential_bounds (d : ℕ) (hd : 0 < d) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ J : Type*} [Fintype σ] (w : σ → ℕ) (hw : ∀ i, 0 < w i)
      (hwd : ∀ i, w i ≤ d),
      ∀ U : LieSubalgebra ℚ (weightedSubalgebra w d),
      BasisGradedSubmodule (weightedBasis w d hw) (weightedBasisGrade w d) U.toSubmodule →
      ∀ (g : J → weightedSubalgebra w d),
      Submodule.span ℚ (Set.range g) = U.toSubmodule →
      ∀ H : ℕ, 1 ≤ H →
      (∀ j i, RationalHeightLE ((g j).val.base i) H) →
      (∀ j, RationalPolynomialHeightLE (g j).val.polynomial H) →
      ∀ (frequency : weightedSubalgebra w d →ₗ[ℚ] ℚ),
      frequency (centralRationalElement w d hd 1) = 1 →
      (∀ x ∈ U, x ∈ (weightedFiltration w d hwd).layer d → frequency x = 0) →
      ∀ p : ℝ, 0 ≤ p → (Fintype.card σ : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      ∃ (W : MvPolynomial σ ℚ) (q : ℕ),
        W.IsWeightedHomogeneous w d ∧
        (∀ x ∈ U, ∀ z ∈ U.toSubmodule.map
            (baseLinear.comp (weightedSubalgebra w d).subtype),
          eval z (scalarDirectionalDerivative x.val.base W) = eval z x.val.polynomial) ∧
        0 < q ∧ (q : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        (fun α => W.coeff α) ∈ denominatorGrid q ∧
        realPolynomialMass (map (algebraMap ℚ ℝ) W) ≤ Real.exp ((p + C) ^ C) ∧
        ∀ α, ((W.coeff α).num.natAbs : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
          ((W.coeff α).den : ℝ) ≤ Real.exp ((p + C) ^ C) := by
  obtain ⟨C, hC, hpotential⟩ := exists_controlled_projected_potential_bounds d hd
  refine ⟨C, hC, ?_⟩
  intro σ J _ w hw hwd U hgraded g hspan H hH hbase hpoly
    frequency hfrequency hkill p hp hN hHp
  let V : LieSubalgebra ℚ (PolynomialTranslationLie σ) :=
    U.map (weightedSubalgebra w d).incl
  have hVsub : V.toSubmodule =
      U.toSubmodule.map (weightedSubalgebra w d).subtype := rfl
  have hbound : V.toSubmodule ≤ (weightedSubalgebra w d).toSubmodule := by
    rintro x ⟨y, hy, rfl⟩
    exact y.property
  have hVgraded : BasisGradedSubmodule (weightedBasis w d hw) (weightedBasisGrade w d)
      (V.toSubmodule.comap (weightedSubalgebra w d).subtype) := by
    rw [hVsub, Submodule.comap_map_eq_of_injective
      (weightedSubalgebra w d).subtype_injective]
    exact hgraded
  have hVspan : Submodule.span ℚ (Set.range (fun j => (g j).val)) = V.toSubmodule := by
    rw [hVsub, ← hspan, ← Submodule.span_image, ← Set.range_comp]
    rfl
  obtain ⟨η, hη⟩ := LinearMap.exists_extend
    (show (weightedSubalgebra w d).toSubmodule →ₗ[ℚ] ℚ from frequency)
  have hext (x : weightedSubalgebra w d) : η x.val = frequency x :=
    congrArg (fun f : weightedSubalgebra w d →ₗ[ℚ] ℚ => f x) hη
  have hconstant : (centralRationalElement w d hd 1).val =
      (constantDirection : PolynomialTranslationLie σ) := by
    apply PolynomialTranslationLie.ext <;> simp [centralRationalElement, constantDirection]
  have hηconstant : η constantDirection ≠ 0 := by
    rw [← hconstant, hext, hfrequency]
    exact one_ne_zero
  have hηkill : ∀ x ∈ V, x ∈ weightedLayer w d d → η x = 0 := by
    rintro x ⟨y, hy, rfl⟩ htop
    change η y.val = 0
    rw [hext]
    exact hkill y hy htop
  obtain ⟨W, q, hW, hderiv, hq, hqp, hgrid, hmass, hcoeff⟩ :=
    hpotential w hw hwd V hbound hVgraded (fun j => (g j).val) hVspan
      H hH hbase hpoly η hηconstant hηkill p hp hN hHp
  refine ⟨W, q, hW, ?_, hq, hqp, hgrid, hmass, hcoeff⟩
  intro x hx z hz
  obtain ⟨y, hy, rfl⟩ := hz
  exact hderiv x.val ⟨x, hx, rfl⟩ _ ⟨y.val, ⟨y, hy, rfl⟩, rfl⟩

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie

open _root_.MvPolynomial Module

theorem exists_associatedGraded_controlled_potential (d : ℕ) (hd : 0 < d) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι J L : Type*} [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L d) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (w : σ → ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
      (φ : L →ₗ⁅ℚ⁆ weightedSubalgebra w d)
      (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ (weightedFiltration w d hwd).layer j)
      (W : LieSubalgebra ℚ F.AssociatedGraded),
      BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω W.toSubmodule →
      ∀ (v : J → F.AssociatedGraded), Submodule.span ℚ (Set.range v) = W.toSubmodule →
      ∀ (p : ℝ), 0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p →
      (∀ i j, rationalLogHeight ((weightedBasis w d hw).repr (φ (b i)) j) ≤ p) →
      (∀ j i, rationalLogHeight ((F.associatedGradedBasis b ω hF).repr (v j) i) ≤ p) →
      ∀ η : weightedSubalgebra w d →ₗ[ℚ] ℚ,
      η (centralRationalElement w d hd 1) = 1 →
      (∀ x ∈ W, basisGradeProjection (F.associatedGradedBasis b ω hF) ω d x = x →
        F.gradedFrequency b ω hF (η.comp φ.toLinearMap) x = 0) →
      let U := W.map (weightedTranslationGradedProjection F w d hw hwd φ hφ)
      ∃ (V : MvPolynomial σ ℚ) (q : ℕ),
        V.IsWeightedHomogeneous w d ∧
        (∀ x ∈ U, ∀ z ∈ U.toSubmodule.map
            (baseLinear.comp (weightedSubalgebra w d).subtype),
          eval z (scalarDirectionalDerivative x.val.base V) = eval z x.val.polynomial) ∧
        0 < q ∧ (q : ℝ) ≤ Real.exp ((p + (p + 2)^4 + 1 + C)^C) ∧
        (fun α => V.coeff α) ∈ denominatorGrid q ∧
        realPolynomialMass (map (algebraMap ℚ ℝ) V) ≤
          Real.exp ((p + (p + 2)^4 + 1 + C)^C) ∧
        ∀ α, ((V.coeff α).num.natAbs : ℝ) ≤ Real.exp ((p + (p + 2)^4 + 1 + C)^C) ∧
          ((V.coeff α).den : ℝ) ≤ Real.exp ((p + (p + 2)^4 + 1 + C)^C) := by
  obtain ⟨C, hC, hpotential⟩ := exists_intrinsic_controlled_projected_potential_bounds d hd
  refine ⟨C, hC, ?_⟩
  intro σ ι J L _ _ _ _ F b ω hF w hw hwd φ hφ W hW v hv
    p hp hι hσ hentries hcoords η hη hkill U
  let π := weightedTranslationGradedProjection F w d hw hwd φ hφ
  let g : J → weightedSubalgebra w d := fun j => π (v j)
  let H := ⌈Real.exp ((p + 2)^4)⌉₊
  have hH : 1 ≤ H := one_le_ceil_exp _
  have hgraded : BasisGradedSubmodule (weightedBasis w d hw) (weightedBasisGrade w d)
      U.toSubmodule :=
    weightedTranslationGradedProjection_image_graded F w d hw hwd φ hφ b ω hF W hW
  have hspan : Submodule.span ℚ (Set.range g) = U.toSubmodule :=
    F.homogeneousGradedProjection_span (weightedFiltration w d hwd)
      (weightedBasis w d hw) (weightedBasisGrade w d)
      (weightedFiltration_layer_eq_span w d hw hwd)
      (weightedBasis_homogeneous_brackets w d hw) φ hφ W v hv
  have hheight (j : J) (i : WeightedBasisIndex w d) :
      RationalHeightLE ((weightedBasis w d hw).repr (g j) i) H :=
    F.homogeneousGradedProjection_coordinate_ceil_height (weightedFiltration w d hwd)
      (weightedBasis w d hw) (weightedBasisGrade w d)
      (weightedFiltration_layer_eq_span w d hw hwd)
      (weightedBasis_homogeneous_brackets w d hw) φ hφ b ω hF
      hp hι hentries (v j) (hcoords j) i
  have hbase (j : J) (i : σ) : RationalHeightLE ((g j).val.base i) H :=
    weightedBasis_base_height w d hw (g j) (hheight j) i
  have hpoly (j : J) : RationalPolynomialHeightLE (g j).val.polynomial H :=
    weightedBasis_polynomial_height_of_coordinates w d hw (g j) hH (hheight j)
  have hfrequency : ∀ x ∈ U, x ∈ (weightedFiltration w d hwd).layer d → η x = 0 := by
    intro x hx htop
    exact F.homogeneousGradedProjection_top_frequency_zero (weightedFiltration w d hwd)
      (weightedBasis w d hw) (weightedBasisGrade w d)
      (weightedFiltration_layer_eq_span w d hw hwd)
      (weightedBasis_homogeneous_brackets w d hw) φ hφ b ω hF W hW η hkill hx htop
  have hpow : 0 ≤ (p + 2)^4 := by positivity
  have hp' : 0 ≤ p + (p + 2)^4 + 1 := by linarith
  have hσ' : (Fintype.card σ : ℝ) ≤ p + (p + 2)^4 + 1 := by linarith
  have hHp : (H : ℝ) ≤ Real.exp (p + (p + 2)^4 + 1) :=
    (ceil_exp_le_exp_add_one hpow).trans (Real.exp_le_exp.mpr (by linarith))
  exact hpotential w hw hwd U hgraded g hspan H hH hbase hpoly η hη hfrequency
    (p + (p + 2)^4 + 1) hp' hσ' hHp

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie
open _root_.MvPolynomial Module VectorPolynomial RationalFilteredNilmanifold
open scoped TensorProduct

theorem exists_translationMajorDetectedPotential (d : ℕ) (hd : 0 < d) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ B L ι : Type} [Fintype B] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (w : B → ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
      [Fintype (WeightedBasisIndex w d)] (M : ℕ) (hM : 0 < M)
      {e : ℕ} (D : RationalFilteredNilmanifold L d e),
      let N := pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)
      ∀ (orbit : (weightedFiltration w d hwd).realification.PolynomialOrbit (fun _ : σ => 1))
        (partner : D.filtration.realification.PolynomialOrbit (fun _ : σ => 1))
        (b : Basis ι ℚ (PairAlgebra (weightedSubalgebra w d) L)) (ω : ι → ℕ)
        (hLayers : ∀ j, N.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
        (η : weightedSubalgebra w d →ₗ[ℚ] ℚ),
        η (centralRationalElement w d hd 1) = 1 →
      ∀ (T : σ → ℝ) (p : ℝ), 0 ≤ p → (Fintype.card ι : ℝ) ≤ p →
        (Fintype.card B : ℝ) ≤ p →
        (∀ i j, rationalLogHeight (N.basis.repr (b i) j) ≤ p) →
        N.filtration.ControlledSymbolFactorization b ω hLayers
          (pairFrequency η (0 : L →ₗ[ℚ] ℚ)) T
          (pairOrbitSymbol (weightedTranslationResidueNilmanifold w d hw hwd M hM)
            D orbit partner b ω hLayers) p →
      ∃ (l : ℕ) (E P R : N.filtration.RealPolynomialSymbolGroup (fun _ : σ => 1))
        (U : LieSubalgebra ℚ (weightedSubalgebra w d)) (V : MvPolynomial B ℚ) (q : ℕ),
        0 < l ∧ (l : ℝ) ≤ Real.exp p ∧
        E * P * R = pairOrbitSymbol (weightedTranslationResidueNilmanifold w d hw hwd M hM)
          D orbit partner b ω hLayers ∧
        N.filtration.SymbolSlowBound b ω hLayers (fun _ => 1) T (Real.exp p) E ∧
        N.filtration.SymbolRationalGrid b ω hLayers (fun _ => 1) l R ∧
        (∀ t : σ → ℝ,
          eval₂ t ((weightedFiltration w d hwd).realSymbolRepresentative
            (weightedBasis w d hw) (weightedBasisGrade w d)
            (weightedFiltration_layer_eq_span w d hw hwd) (fun _ : σ => 1)
            (realificationLieHom (N.filtration.filteredPolynomialSymbolMap
              (weightedFiltration w d hwd) (liePiEval (R := ℚ) true)
              (pairFirstProjection_filtered
                (weightedTranslationResidueNilmanifold w d hw hwd M hM) D) (fun _ : σ => 1))
              P.coord)) ∈ realificationLieSubalgebra U) ∧
        V.IsWeightedHomogeneous w d ∧
        (∀ x ∈ U, ∀ z ∈ U.toSubmodule.map
            (baseLinear.comp (weightedSubalgebra w d).subtype),
          eval z (scalarDirectionalDerivative x.val.base V) = eval z x.val.polynomial) ∧
        0 < q ∧ (q : ℝ) ≤ Real.exp ((p + (p + 2)^4 + 1 + C)^C) ∧
        (fun α => V.coeff α) ∈ denominatorGrid q ∧
        realPolynomialMass (MvPolynomial.map (algebraMap ℚ ℝ) V) ≤
          Real.exp ((p + (p + 2)^4 + 1 + C)^C) ∧
        ∀ α, ((V.coeff α).num.natAbs : ℝ) ≤ Real.exp ((p + (p + 2)^4 + 1 + C)^C) ∧
          ((V.coeff α).den : ℝ) ≤ Real.exp ((p + (p + 2)^4 + 1 + C)^C) := by
  obtain ⟨C, hC, hpotential⟩ := exists_associatedGraded_controlled_potential d hd
  refine ⟨C, hC, ?_⟩
  intro σ B L ι _ _ _ _ w hw hwd _ M hM e D N orbit partner b ω hLayers η hη
    T p hp hι hB hb hfactor
  obtain ⟨l, E, P, R, W, v, hl, hlp, hprod, hE, hR, hv, hW, hheight, hkill, hP⟩ := hfactor
  let φ : PairAlgebra (weightedSubalgebra w d) L →ₗ⁅ℚ⁆ weightedSubalgebra w d := liePiEval true
  have hφ : ∀ j, ∀ x ∈ N.filtration.layer j, φ x ∈ (weightedFiltration w d hwd).layer j :=
    pairFirstProjection_filtered (weightedTranslationResidueNilmanifold w d hw hwd M hM) D
  let U := W.map (weightedTranslationGradedProjection N.filtration w d hw hwd φ hφ)
  have hentries (i : ι) (j : WeightedBasisIndex w d) :
      rationalLogHeight ((weightedBasis w d hw).repr (φ (b i)) j) ≤ p := by
    have h := productProjection_coordinate_logHeight
      (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)
      (b i) (hb i) true (weightedIndexOrder w d j)
    change rationalLogHeight ((weightedOrderedBasis w d hw).repr (φ (b i))
      (weightedIndexOrder w d j)) ≤ p at h
    have he := weightedOrderedBasis_repr w d hw (φ (b i)) (weightedIndexOrder w d j)
    have he' : (weightedOrderedBasis w d hw).repr (φ (b i)) (weightedIndexOrder w d j) =
        (weightedBasis w d hw).repr (φ (b i)) j :=
      he.trans (congrArg ((weightedBasis w d hw).repr (φ (b i)))
        ((weightedIndexOrder w d).symm_apply_apply j))
    exact he' ▸ h
  have hkill' : ∀ x ∈ W,
      basisGradeProjection (N.filtration.associatedGradedBasis b ω hLayers) ω d x = x →
      N.filtration.gradedFrequency b ω hLayers (η.comp φ.toLinearMap) x = 0 := by
    simpa only [pairFrequency_zero_comp] using hkill
  obtain ⟨V, q, hV, hderiv, hq, hqp, hgrid, hmass, hcoeff⟩ :=
    hpotential N.filtration b ω hLayers w hw hwd φ hφ W hW v hv p hp hι hB
      hentries hheight η hη hkill'
  refine ⟨l, E, P, R, U, V, q, hl, hlp, hprod, hE, hR, ?_, hV, hderiv,
    hq, hqp, hgrid, hmass, hcoeff⟩
  intro t
  have hm := N.filtration.projected_realSymbolRepresentative_mem_homogeneous_image
    (weightedFiltration w d hwd) b ω hLayers
    (weightedBasis w d hw) (weightedBasisGrade w d) (weightedFiltration_layer_eq_span w d hw hwd)
    (weightedBasis_homogeneous_brackets w d hw) φ hφ (fun _ : σ => 1) W P.coord hP t
  convert hm using 1
  rfl

end Erdos3.PolynomialTranslationLie

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.DetectedTranslationBasePolynomialBounds
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialTranslationLie
open Module RationalFilteredNilmanifold VectorPolynomial

variable {B L : Type} {σ ι : Type*} [Fintype B] [LieRing L] [LieAlgebra ℚ L]
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    [Fintype (WeightedBasisIndex w d)] (M : ℕ) (hM : 0 < M)
    {e : ℕ} (D : RationalFilteredNilmanifold L d e)

variable (b : Basis ι ℚ (PairAlgebra (weightedSubalgebra w d) L)) (ω : ι → ℕ)
    (hN : ∀ j, (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

noncomputable def detectedTranslationBasePolynomial
    (g : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : σ => 1)) :
    VectorPolynomial σ ℝ (B → ℝ) :=
  ofCoordinates (Pi.basisFun ℝ B) (fun i =>
    (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.scalarSymbolPolynomial b ω hN (fun _ : σ => 1)
      (detectedTranslationBaseFunctional w d hw hwd M hM D i) g)

@[simp] theorem detectedTranslationBasePolynomial_coordinate
    (g : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : σ => 1)) (i : B) :
    coordinate (LinearMap.proj i : (B → ℝ) →ₗ[ℝ] ℝ).toAddMonoidHom
      (detectedTranslationBasePolynomial w d hw hwd M hM D b ω hN g) =
    (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.scalarSymbolPolynomial b ω hN (fun _ : σ => 1)
      (detectedTranslationBaseFunctional w d hw hwd M hM D i) g := by
  exact coordinate_ofCoordinates (Pi.basisFun ℝ B) _ i

@[simp] theorem detectedTranslationBasePolynomial_coefficients_apply
    (g : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : σ => 1)) (α : σ →₀ ℕ) (i : B) :
    coefficients (detectedTranslationBasePolynomial w d hw hwd M hM D b ω hN g) α i =
      ((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.scalarSymbolPolynomial b ω hN (fun _ : σ => 1)
        (detectedTranslationBaseFunctional w d hw hwd M hM D i) g).coeff α := by
  rw [← detectedTranslationBasePolynomial_coordinate w d hw hwd M hM D b ω hN g i,
    coeff_coordinate]
  rfl

 theorem detectedTranslationBasePolynomial_coefficients
    (g : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : σ => 1)) (α : σ →₀ ℕ) :
    coefficients (detectedTranslationBasePolynomial w d hw hwd M hM D b ω hN g) α =
      realifyCoordinateMap (detectedTranslationBaseMap w d hw hwd M hM D)
        (coefficients ((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.realGradedSymbolPolynomial b ω hN (fun _ : σ => 1) g.coord) α) := by
  funext i
  rw [detectedTranslationBasePolynomial_coefficients_apply,
    NilpotentLieFiltration.coeff_scalarSymbolPolynomial]
  rfl

 theorem detectedTranslationBasePolynomial_mul (hd : 1 ≤ d)
    (x y : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : σ => 1)) :
    detectedTranslationBasePolynomial w d hw hwd M hM D b ω hN (x * y) =
      detectedTranslationBasePolynomial w d hw hwd M hM D b ω hN x +
      detectedTranslationBasePolynomial w d hw hwd M hM D b ω hN y := by
  apply coefficients.injective
  ext α i
  simp only [map_add, Finsupp.add_apply, Pi.add_apply,
    detectedTranslationBasePolynomial_coefficients_apply]
  rw [(pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.scalarSymbolPolynomial_mul b ω hN (fun _ : σ => 1)
    (detectedTranslationBaseFunctional w d hw hwd M hM D i)
    (detectedTranslationBaseFunctional_lie w d hw hwd M hM D i) hd,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

 theorem detectedTranslationBasePolynomial_factorization (hd : 1 ≤ d)
    (E P Q X : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : σ => 1))
    (hprod : E * P * Q = X) :
    detectedTranslationBasePolynomial w d hw hwd M hM D b ω hN X =
      detectedTranslationBasePolynomial w d hw hwd M hM D b ω hN E +
      detectedTranslationBasePolynomial w d hw hwd M hM D b ω hN P +
      detectedTranslationBasePolynomial w d hw hwd M hM D b ω hN Q := by
  rw [← hprod, detectedTranslationBasePolynomial_mul w d hw hwd M hM D b ω hN hd,
    detectedTranslationBasePolynomial_mul w d hw hwd M hM D b ω hN hd]

 theorem detectedTranslationBasePolynomial_fast_coefficients_mem_span {J : Type*}
    (W : LieSubalgebra ℚ (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.AssociatedGraded) (v : J → (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.AssociatedGraded)
    (hv : Submodule.span ℚ (Set.range v) = W.toSubmodule)
    (P : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : σ => 1))
    (hP : P.coord ∈ realificationLieSubalgebra
      ((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.symbolPointwiseSubalgebra b ω hN (fun _ : σ => 1) W)) (α : σ →₀ ℕ) :
    coefficients (detectedTranslationBasePolynomial w d hw hwd M hM D b ω hN P) α ∈
      Submodule.span ℝ (Set.range (fun j i =>
        (detectedTranslationBaseMap w d hw hwd M hM D (v j) i : ℝ))) := by
  rw [detectedTranslationBasePolynomial_coefficients]
  exact realifyCoordinateMap_mem_span W.toSubmodule v hv _
    (((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.mem_real_symbolPointwiseSubalgebra_iff_coefficients
      b ω hN (fun _ : σ => 1) W P.coord).mp hP α)

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie
open Module RationalFilteredNilmanifold VectorPolynomial

variable {B L : Type} {σ ι : Type*} [Fintype B] [Fintype ι]
    [LieRing L] [LieAlgebra ℚ L]
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    [Fintype (WeightedBasisIndex w d)] (M : ℕ) (hM : 0 < M)
    {e : ℕ} (D : RationalFilteredNilmanifold L d e)

variable (b : Basis ι ℚ (PairAlgebra (weightedSubalgebra w d) L)) (ω : ι → ℕ)
    (hN : ∀ j, (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hb : ∀ i j, rationalLogHeight ((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).basis.repr (b i) j) ≤ p)

include hp hι hb

 theorem detectedTranslationBasePolynomial_slow_coefficients
    (T : σ → ℝ) (hT : ∀ a, 0 < T a)
    (E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : σ => 1))
    (hE : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.SymbolSlowBound b ω hN (fun _ => 1) T (Real.exp p) E) :
    ∀ α i, |coefficients (detectedTranslationBasePolynomial w d hw hwd M hM D b ω hN E) α i| ≤
      Real.exp ((p + 3)^3) / monomialScale T α := by
  intro α i
  rw [detectedTranslationBasePolynomial_coefficients_apply]
  exact detectedTranslationBase_slow_coefficients w d hw hwd M hM D b ω hN
    (fun _ => 1) T hT hp hι hb E hE i α

 theorem detectedTranslationBasePolynomial_exists_coefficient_grid
    (hB : (Fintype.card B : ℝ) ≤ p)
    (m : ℕ) (hm : 0 < m) (hmp : (m : ℝ) ≤ Real.exp p)
    (Q : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : σ => 1))
    (hQ : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.SymbolRationalGrid b ω hN (fun _ => 1) m Q) :
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.exp ((p + 3)^3) ∧
      ∀ α, coefficients (detectedTranslationBasePolynomial w d hw hwd M hM D b ω hN Q) α ∈
        realDenominatorGrid q := by
  obtain ⟨q, hq, hqb, hgrid⟩ := detectedTranslationBase_exists_common_coefficient_grid
    w d hw hwd M hM D b ω hN (fun _ => 1) hp hB hι hb m hm hmp Q hQ
  refine ⟨q, hq, hqb, ?_⟩
  exact coefficients_ofCoordinates_mem_realDenominatorGrid _ q hgrid

end Erdos3.PolynomialTranslationLie

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.TranslationMajorDimensionBudget
noncomputable section
namespace OAI

section

universe level

namespace Erdos3

open Module

namespace RationalFilteredNilmanifold

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s t d e : ℕ}

theorem finrank_eq_dimension (D : RationalFilteredNilmanifold L s d) :
    finrank ℚ L = d := by
  rw [finrank_eq_card_basis D.basis, Fintype.card_fin]

theorem geometry_finrank_le (D : RationalFilteredNilmanifold L s d) {p : ℝ}
    (hD : D.GeometryComplexityLE p) : (finrank ℚ L : ℝ) ≤ p := by
  rw [D.finrank_eq_dimension]
  exact hD.1

theorem geometry_prod_finrank_le (D : RationalFilteredNilmanifold L s d)
    (E : RationalFilteredNilmanifold M t e) {p q : ℝ}
    (hD : D.GeometryComplexityLE p) (hE : E.GeometryComplexityLE q) :
    (finrank ℚ (L × M) : ℝ) ≤ p + q := by
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  let : FiniteDimensional ℚ M := E.basis.finiteDimensional_of_finite
  rw [finrank_prod, Nat.cast_add]
  exact add_le_add (D.geometry_finrank_le hD) (E.geometry_finrank_le hE)

end RationalFilteredNilmanifold

namespace RationalFilteredNilmanifold

variable {L M : Type level} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s t d e : ℕ}

theorem geometry_pair_finrank_le (D : RationalFilteredNilmanifold L s d)
    (E : RationalFilteredNilmanifold M t e) {p q : ℝ}
    (hD : D.GeometryComplexityLE p) (hE : E.GeometryComplexityLE q) :
    (finrank ℚ (PairAlgebra L M) : ℝ) ≤ p + q := by
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  let : FiniteDimensional ℚ M := E.basis.finiteDimensional_of_finite
  let : ∀ i : Bool, Module.Finite ℚ (BoolLieFamily L M i) := by
    intro i
    cases i
    · exact (inferInstance : Module.Finite ℚ M)
    · exact (inferInstance : Module.Finite ℚ L)
  have hpair : finrank ℚ (PairAlgebra L M) = finrank ℚ L + finrank ℚ M := by
    change finrank ℚ (∀ i : Bool, BoolLieFamily L M i) = _
    rw [finrank_pi_fintype, Fintype.sum_bool]
    rfl
  rw [hpair, Nat.cast_add]
  exact add_le_add (D.geometry_finrank_le hD) (E.geometry_finrank_le hE)

end RationalFilteredNilmanifold

theorem two_mul_le_translation_major_budget {p : ℝ} (hp : 0 ≤ p) {a : ℕ} (ha : 2 ≤ a) :
    2 * p ≤ (p + (a : ℝ)) ^ a := by
  have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hsq : 2 * p ≤ (p + (a : ℝ)) ^ 2 := by
    nlinarith [sq_nonneg (p + (a : ℝ) - 1)]
  exact hsq.trans (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ p + (a : ℝ)) ha)

namespace RationalFilteredNilmanifold

theorem geometry_pair_finrank_le_budget
    {L M : Type level} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s t d e : ℕ} (D : RationalFilteredNilmanifold L s d)
    (E : RationalFilteredNilmanifold M t e) {p : ℝ}
    (hD : D.GeometryComplexityLE p) (hE : E.GeometryComplexityLE p)
    {a : ℕ} (ha : 2 ≤ a) :
    (finrank ℚ (PairAlgebra L M) : ℝ) ≤ (p + (a : ℝ)) ^ a := by
  have hp : 0 ≤ p := (Nat.cast_nonneg d).trans hD.1
  have hpair : (finrank ℚ (PairAlgebra L M) : ℝ) ≤ 2 * p := by
    simpa only [two_mul] using D.geometry_pair_finrank_le E hD hE
  exact hpair.trans (two_mul_le_translation_major_budget hp ha)

theorem geometry_prod_finrank_le_budget
    {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s t d e : ℕ} (D : RationalFilteredNilmanifold L s d)
    (E : RationalFilteredNilmanifold M t e) {p : ℝ}
    (hD : D.GeometryComplexityLE p) (hE : E.GeometryComplexityLE p)
    {a : ℕ} (ha : 2 ≤ a) :
    (finrank ℚ (L × M) : ℝ) ≤ (p + (a : ℝ)) ^ a := by
  have hp : 0 ≤ p := (Nat.cast_nonneg d).trans hD.1
  have hpair : (finrank ℚ (L × M) : ℝ) ≤ 2 * p := by
    simpa only [two_mul] using D.geometry_prod_finrank_le E hD hE
  exact hpair.trans (two_mul_le_translation_major_budget hp ha)

end RationalFilteredNilmanifold

namespace PolynomialTranslationLie

variable {σ : Type*} [Fintype σ]

theorem card_le_weightedBasisIndex (w : σ → ℕ) (d : ℕ)
    [Fintype (WeightedBasisIndex w d)] :
    Fintype.card σ ≤ Fintype.card (WeightedBasisIndex w d) :=
  Fintype.card_le_of_injective (Sum.inl : σ → WeightedBasisIndex w d) Sum.inl_injective

variable (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    [Fintype (WeightedBasisIndex w d)] (M : ℕ) (hM : 0 < M)

theorem weightedTranslationResidueNilmanifold_base_card_le {p : ℝ}
    (hG : (weightedTranslationResidueNilmanifold w d hw hwd M hM).GeometryComplexityLE p) :
    (Fintype.card σ : ℝ) ≤ p :=
  (Nat.cast_le.mpr (card_le_weightedBasisIndex w d)).trans hG.1

theorem weightedTranslationResidueNilmanifold_finrank_le {p : ℝ}
    (hG : (weightedTranslationResidueNilmanifold w d hw hwd M hM).GeometryComplexityLE p) :
    (finrank ℚ (weightedSubalgebra w d) : ℝ) ≤ p :=
  (weightedTranslationResidueNilmanifold w d hw hwd M hM).geometry_finrank_le hG

theorem weightedTranslationResidueNilmanifold_prod_finrank_le
    {L : Type*} [LieRing L] [LieAlgebra ℚ L] {t e : ℕ}
    (D : RationalFilteredNilmanifold L t e) {p : ℝ}
    (hG : (weightedTranslationResidueNilmanifold w d hw hwd M hM).GeometryComplexityLE p)
    (hD : D.GeometryComplexityLE p) :
    (finrank ℚ (weightedSubalgebra w d × L) : ℝ) ≤ 2 * p := by
  simpa only [two_mul] using
    (weightedTranslationResidueNilmanifold w d hw hwd M hM).geometry_prod_finrank_le D hG hD

end PolynomialTranslationLie
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.WeightedTranslationProjectionGridBudget
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialTranslationLie

universe u v

private theorem projection_dimension_cost (d : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    p + (p + 1) ^ d ≤ (p + 2) ^ (d + 1) := by
  have hpow : 1 ≤ (p + 2) ^ d := one_le_pow₀ (by linarith)
  calc
    p + (p + 1) ^ d ≤ p * (p + 2) ^ d + (p + 2) ^ d := by
      exact add_le_add (by nlinarith) (pow_le_pow_left₀ (by linarith) (by linarith) d)
    _ = (p + 1) * (p + 2) ^ d := by ring
    _ ≤ (p + 2) * (p + 2) ^ d := by gcongr; linarith
    _ = (p + 2) ^ (d + 1) := by rw [pow_succ]; ring

theorem projection_grid_power_le_exp (d n r H m : ℕ) {p : ℝ}
    (hp : 0 ≤ p) (hn : (n : ℝ) ≤ p + (p + 1) ^ d) (hr : (r : ℝ) ≤ p)
    (hH : (H : ℝ) ≤ Real.exp (p + 1)) (hm : (m : ℝ) ≤ Real.exp p) :
    ((H ^ (n * r) * m : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ (d + 4)) := by
  have ht : 1 ≤ p + 2 := by linarith
  have hn' := hn.trans (projection_dimension_cost d hp)
  have hexponent : ((n * r : ℕ) : ℝ) * (p + 1) + p ≤ (p + 2) ^ (d + 4) := by
    have hfirst : ((n * r : ℕ) : ℝ) * (p + 1) ≤ (p + 2) ^ (d + 3) := by
      calc
        _ ≤ (p + 2) ^ (d + 1) * (p + 2) * (p + 2) := by
          rw [Nat.cast_mul]
          apply mul_le_mul
          · exact mul_le_mul hn' (hr.trans (by linarith)) (Nat.cast_nonneg _) (by positivity)
          · linarith
          · linarith
          · positivity
        _ = _ := by simp only [pow_succ]
    have hpterm : p ≤ (p + 2) ^ (d + 3) :=
      (by linarith : p ≤ p + 2).trans
        (by simpa only [pow_one] using pow_le_pow_right₀ ht (show 1 ≤ d + 3 by omega))
    calc
      _ ≤ 2 * (p + 2) ^ (d + 3) := by linarith
      _ ≤ (p + 2) * (p + 2) ^ (d + 3) := by gcongr; linarith
      _ = _ := by rw [show d + 4 = (d + 3) + 1 by omega, pow_succ]; ring
  calc
    _ ≤ (Real.exp (p + 1)) ^ (n * r) * Real.exp p := by
      simp only [Nat.cast_mul, Nat.cast_pow]
      exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hH _) hm
        (Nat.cast_nonneg _) (by positivity)
    _ = Real.exp (((n * r : ℕ) : ℝ) * (p + 1) + p) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr hexponent

variable {σ : Type u} {ι : Type v} [Fintype σ] [Fintype ι]
    (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) [Fintype (WeightedBasisIndex w d)]

include hw in
theorem weightedTranslationProjectionGrid_le_exp {p : ℝ} (hp : 0 ≤ p)
    (hσ : (Fintype.card σ : ℝ) ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (m : ℕ) (hm : (m : ℝ) ≤ Real.exp p) :
    ((⌈Real.exp p⌉₊ ^ (Fintype.card (WeightedBasisIndex w d) * Fintype.card ι) * m : ℕ) : ℝ)
      ≤ Real.exp ((p + 2) ^ (d + 4)) := by
  apply projection_grid_power_le_exp d _ _ _ _ hp _ hι (ceil_exp_le_exp_add_one hp) hm
  have hcard := weightedBasisIndex_card_le w d hw
  have hcast : (Fintype.card (WeightedBasisIndex w d) : ℝ) ≤
      (Fintype.card σ : ℝ) + ((Fintype.card σ : ℝ) + 1) ^ d := by exact_mod_cast hcard
  exact hcast.trans (add_le_add hσ (pow_le_pow_left₀ (by positivity) (by linarith) d))

include hw in
theorem weightedTranslationProjectionGrid_fixed_degree {p : ℝ} (hp : 0 ≤ p)
    (hσ : (Fintype.card σ : ℝ) ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (m : ℕ) (hm : (m : ℝ) ≤ Real.exp p) :
    ((⌈Real.exp p⌉₊ ^ (Fintype.card (WeightedBasisIndex w d) * Fintype.card ι) * m : ℕ) : ℝ)
      ≤ Real.exp ((p + (d + 4 : ℕ)) ^ (d + 4)) := by
  apply (weightedTranslationProjectionGrid_le_exp w d hw hp hσ hι m hm).trans
  apply Real.exp_le_exp.mpr
  exact pow_le_pow_left₀ (by linarith) (by push_cast; linarith) _

include hw in

theorem weightedBasisIndex_card_le_pair_basis
    {L : Type u} [LieRing L] [LieAlgebra ℚ L]
    (b : Module.Basis ι ℚ
      (RationalFilteredNilmanifold.PairAlgebra (weightedSubalgebra w d) L)) :
    Fintype.card (WeightedBasisIndex w d) ≤ Fintype.card ι := by
  let : Module.Finite ℚ
      (RationalFilteredNilmanifold.PairAlgebra (weightedSubalgebra w d) L) :=
    b.finiteDimensional_of_finite
  have hproj := LinearMap.finrank_le_finrank_of_surjective
    (LinearMap.proj_surjective (R := ℚ) (φ := BoolLieFamily (weightedSubalgebra w d) L) true)
  change Module.finrank ℚ (weightedSubalgebra w d) ≤
    Module.finrank ℚ (RationalFilteredNilmanifold.PairAlgebra (weightedSubalgebra w d) L) at hproj
  rw [Module.finrank_eq_card_basis (weightedBasis w d hw),
    Module.finrank_eq_card_basis b] at hproj
  exact hproj

end Erdos3.PolynomialTranslationLie

end

end OAI
end

