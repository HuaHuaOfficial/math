import Conjectures.Erdos.ProgressionsPort.G0106
import Conjectures.Erdos.ProgressionsPort.G0107

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.UnitVerticalNativeInverseModels
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem exists_native_derivative_correlators {s C N : ℕ} [NeZero N]
    (hI : CyclicNativeInverse s C) (f : ZMod N → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    {p : ℝ} (hp : 0 ≤ p) (hG : Real.exp (-p) ≤ gowersNorm (s + 2) f) :
    ∃ H : Finset (ZMod N), H.Nonempty ∧
      Real.exp (-derivativeInverseBudget s p) * Fintype.card (ZMod N) ≤ (H.card : ℝ) ∧
      ∃ (g : {h // h ∈ H} → ZMod N → ℂ)
        (_F : ∀ h, NativeCyclicModel s N ((derivativeInverseBudget s p + C) ^ C) (g h)),
        ∀ h, Real.exp (-((derivativeInverseBudget s p + C) ^ C)) ≤
          ‖𝔼 x, multiplicativeDerivative f h.val x * star (g h x)‖ := by
  classical
  obtain ⟨H, hH, hdense, hlarge⟩ := exists_many_large_gowers_derivatives s f hf hp hG
  have hchoose (h : {h // h ∈ H}) :
      ∃ g ∈ nativeCyclicFunctions s N ((derivativeInverseBudget s p + C) ^ C),
        Real.exp (-((derivativeInverseBudget s p + C) ^ C)) ≤
          ‖𝔼 x, multiplicativeDerivative f h.val x * star (g x)‖ :=
    hI (derivativeInverseBudget_ge_two s hp) (multiplicativeDerivative f h.val)
      (multiplicativeDerivative_norm_le_one f hf h.val) (hlarge h.val h.property)
  choose g hg hcorr using hchoose
  exact ⟨H, hH, hdense, g, (fun h => Classical.choice (hg h)), hcorr⟩

theorem exists_native_degree_one_derivative_correlators {N : ℕ} [NeZero N]
    (f : ZMod N → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) {p : ℝ} (hp : 0 ≤ p)
    (hG : Real.exp (-p) ≤ gowersNorm 3 f) :
    ∃ H : Finset (ZMod N), H.Nonempty ∧
      Real.exp (-(8 * p + 2)) * Fintype.card (ZMod N) ≤ (H.card : ℝ) ∧
      ∃ (g : {h // h ∈ H} → ZMod N → ℂ)
        (_F : ∀ h, NativeCyclicModel 1 N ((8 * p + 4) ^ 2) (g h)),
        ∀ h, Real.exp (-((8 * p + 4) ^ 2)) ≤
          ‖𝔼 x, multiplicativeDerivative f h.val x * star (g h x)‖ := by
  have hbudget : (derivativeInverseBudget 1 p + (2 : ℕ)) ^ 2 = (8 * p + 4) ^ 2 := by
    norm_num [derivativeInverseBudget]
    ring
  obtain ⟨H, hH, hdense, g, F, hcorr⟩ :=
    exists_native_derivative_correlators cyclicNativeInverse_one f hf hp hG
  refine ⟨H, hH, ?_, g, ?_, ?_⟩
  · simpa only [derivativeInverseBudget, Nat.reduceAdd, Nat.reducePow, Nat.cast_ofNat] using hdense
  · intro h
    rw [← hbudget]
    exact F h
  · intro h
    simpa only [hbudget] using hcorr h

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct BigOperators

theorem exists_common_observable_correlators (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {G : Type*} {L : G → Type*}
      [∀ h, LieRing (L h)] [∀ h, LieAlgebra ℚ (L h)]
      [∀ h, TopologicalSpace (ℝ ⊗[ℚ] L h)] [∀ h, IsTopologicalAddGroup (ℝ ⊗[ℚ] L h)]
      [∀ h, ContinuousSMul ℝ (ℝ ⊗[ℚ] L h)] [∀ h, T2Space (ℝ ⊗[ℚ] L h)] {d : G → ℕ}
      (D : ∀ h, RationalFilteredNilmanifold (L h) s (d h))
      (T : ∀ h, (D h).Niltest (fun _ : Unit => 1)) (H : Finset G), H.Nonempty →
      ∀ {p : ℝ}, 0 ≤ p → (∀ h, (T h).ComplexityLE p) →
      (∀ h ∈ H, (T h).normBound ≤ 1) → ∀ {N : ℕ} [NeZero N]
      (weight : G → ZMod N → ℂ), (∀ h ∈ H, ∀ x, ‖weight h x‖ ≤ 1) →
      (∀ h ∈ H, Real.exp (-p) ≤
        ‖𝔼 x, weight h x * star ((T h).evalCyclic N (fun _ => x))‖) →
      ∃ h₀ ∈ H, ∃ E : RationalFilteredNilmanifold (L h₀) s (d h₀),
        E.GeometryComplexityLE ((p + C) ^ C) ∧
        ∃ (H' : Finset G) (S : G → E.Niltest (fun _ : Unit => 1)),
          H' ⊆ H ∧ H'.Nonempty ∧ Real.exp (-((p + C) ^ C)) * H.card ≤ (H'.card : ℝ) ∧
          (∀ h, (S h).normBound ≤ 1 ∧ (S h).UnitIntervalValued ∧
            (S h).ComplexityLE ((p + C) ^ C)) ∧
          (∀ h k, (S h).observable = (S k).observable) ∧
          ∀ h ∈ H', Real.exp (-((p + C) ^ C)) ≤
            ‖𝔼 x, weight h x * star ((S h).evalCyclic N (fun _ => x))‖ := by
  obtain ⟨c, _, hmodels⟩ := exists_common_variable_dimension_niltest_model s
  obtain ⟨k, _, hfixed⟩ := exists_fixed_observable_correlators s
  let X : Polynomial ℕ := Polynomial.X
  let Q := X + (X + Polynomial.C c) ^ c + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (Q + (Q + Polynomial.C k) ^ k + (X + Polynomial.C c) ^ c)
  refine ⟨C, hC, ?_⟩
  intro G L _ _ _ _ _ _ d D T H hH p hp hT hcap N _ weight hweight hcorr
  let q := p + (p + c) ^ c + 2
  have hpow : 0 ≤ (p + c) ^ c := by positivity
  have hpq : p ≤ q := by dsimp [q]; linarith
  have hmodelq : (p + c) ^ c ≤ q := by dsimp [q]; linarith
  have hq : 0 ≤ q := hp.trans hpq
  have hfixed0 : 0 ≤ (q + k) ^ k := by positivity
  have hcost : q + (q + k) ^ k + (p + c) ^ c ≤ (p + C) ^ C := by
    simpa [Q, X, q, Polynomial.eval₂_pow] using hbudget p hp
  have hfixedC : (q + k) ^ k ≤ (p + C) ^ C := by linarith
  have hmodelC : (p + c) ^ c ≤ (p + C) ^ C := by linarith
  obtain ⟨h₀, hh₀, E, hE, H₁, P, hsub₁, hh₀', hlarge₁, hP⟩ :=
    hmodels D T H hH hp hT
  have hPeval (h : G) (hh : h ∈ H₁) (x : ZMod N) :
      (P h).evalCyclic N (fun _ => x) = (T h).evalCyclic N (fun _ => x) :=
    (hP h hh).2.2.1 _
  obtain ⟨H₂, S, hsub₂, hH₂, hlarge₂, hS, hsame, hcorrS⟩ :=
    hfixed E P H₁ ⟨h₀, hh₀'⟩ hq (hE.mono E hmodelq)
      (fun h hh => (hP h hh).1.mono hmodelq)
      (fun h hh => by rw [(hP h hh).2.1]; exact hcap h (hsub₁ hh)) weight
      (fun h hh x => hweight h (hsub₁ hh) x)
      (fun h hh => by
        simp_rw [hPeval h hh]
        exact (Real.exp_le_exp.mpr (neg_le_neg hpq)).trans (hcorr h (hsub₁ hh)))
  refine ⟨h₀, hh₀, E, hE.mono E hmodelC, H₂, S, hsub₂.trans hsub₁, hH₂, ?_,
    fun h => ⟨(hS h).2.1, (hS h).2.2.1, (hS h).2.2.2.mono hfixedC⟩, hsame, ?_⟩
  · calc
      Real.exp (-((p + C) ^ C)) * H.card ≤
          Real.exp (-((q + k) ^ k + (p + c) ^ c)) * H.card :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (by linarith)))
          (Nat.cast_nonneg _)
      _ = Real.exp (-((q + k) ^ k)) * (Real.exp (-((p + c) ^ c)) * H.card) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (-((q + k) ^ k)) * H₁.card :=
        mul_le_mul_of_nonneg_left hlarge₁ (Real.exp_nonneg _)
      _ ≤ _ := hlarge₂
  · intro h hh
    exact (Real.exp_le_exp.mpr (neg_le_neg hfixedC)).trans (hcorrS h hh)

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3

open scoped TensorProduct BigOperators NNReal

attribute [local instance] NativeCommonDerivativeModels.lie NativeCommonDerivativeModels.algebra
  NativeCommonDerivativeModels.topology NativeCommonDerivativeModels.topologicalAdd
  NativeCommonDerivativeModels.continuousSMul NativeCommonDerivativeModels.hausdorff

structure NativeUnitVerticalData {s N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
    (B : NativeCommonDerivativeModels s N p f) (V : NativeVerticalDerivativeData B) (q : ℝ) where
  tailDim : ℕ
  dimension : (tailDim + 1 : ℝ) ≤ Real.exp q
  observable : Fin (tailDim + 1) → B.model.Space → ℂ
  lipBound : ℝ≥0
  lip_bound : (lipBound : ℝ) ≤ Real.exp q
  unit : ∀ x, ∑ i, ‖observable i x‖ ^ 2 = 1
  norm : ∀ i x, ‖observable i x‖ ≤ 1
  lipschitz : letI := B.model.metricSpace; ∀ i, LipschitzWith lipBound (observable i)
  scalar : ∀ h x, observable 0 x = (B.test h).observable x / 2
  vertical : ∀ i z, z ∈ B.model.filtration.realification.subgroup s → ∀ x,
    observable i (z • x) =
      CircleFourier.character ((realifyFunctional V.frequency z.coord : ℝ) : CircleFourier.Circle) *
        observable i x

namespace NativeUnitVerticalData

variable {s N : ℕ} [NeZero N] {p q : ℝ} {f : ZMod N → ℂ}
  {B : NativeCommonDerivativeModels s N p f} {V : NativeVerticalDerivativeData B}
  (U : NativeUnitVerticalData B V q)

noncomputable def mono {p' q' : ℝ} (hp : p ≤ p') (hq : q ≤ q') :
    NativeUnitVerticalData (B.mono hp) (V.mono hp) q' where
  tailDim := U.tailDim
  dimension := U.dimension.trans (Real.exp_le_exp.mpr hq)
  observable := U.observable
  lipBound := U.lipBound
  lip_bound := U.lip_bound.trans (Real.exp_le_exp.mpr hq)
  unit := U.unit
  norm := U.norm
  lipschitz := U.lipschitz
  scalar := U.scalar
  vertical := U.vertical

noncomputable def test (i : Fin (U.tailDim + 1)) (h : ZMod N) :
    B.model.Niltest (fun _ : Unit => 1) where
  orbit := (B.test h).orbit
  observable := U.observable i
  normBound := 1
  lipBound := U.lipBound
  norm_le := U.norm i
  lipschitz := U.lipschitz i

theorem test_zero_evalCyclic (h x : ZMod N) :
    (U.test 0 h).evalCyclic N (fun _ => x) = (B.test h).evalCyclic N (fun _ => x) / 2 :=
  U.scalar h _

theorem test_normalized (i : Fin (U.tailDim + 1)) (h : ZMod N) :
    B.model.filtration.realification.polynomialOrbitEval (fun _ => 1) 0 (U.test i h).orbit = 1 :=
  V.normalized h

theorem test_complexity (hpq : p ≤ q) (hq : 0 ≤ q)
    (i : Fin (U.tailDim + 1)) (h : ZMod N) : (U.test i h).ComplexityLE (q + 4) := by
  refine ⟨B.geometry.mono B.model (by linarith), ?_⟩
  have ht := niltest_log_bound_of_exp (1 : ℝ≥0) U.lipBound (a := 0) (b := q)
    (by norm_num) hq (by simp) U.lip_bound
  simpa only [test, zero_add] using ht

theorem test_zero_correlation (h : ZMod N) (hh : h ∈ B.shifts) :
    Real.exp (-(p + 1)) ≤
      ‖𝔼 x, multiplicativeDerivative f h x * star ((U.test 0 h).evalCyclic N (fun _ => x))‖ := by
  have heq :
      (𝔼 x, multiplicativeDerivative f h x * star ((U.test 0 h).evalCyclic N (fun _ => x))) =
      (𝔼 x, multiplicativeDerivative f h x * star ((B.test h).evalCyclic N (fun _ => x))) / 2 := by
    simp only [U.test_zero_evalCyclic, star_div₀, star_ofNat, ← mul_div_assoc, ← Finset.expect_div]
  rw [heq, norm_div]
  have htwo : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
  rw [htwo]
  have hsmall : Real.exp (-(p + 1)) ≤ Real.exp (-p) / 2 := by
    simpa only [neg_add, sub_eq_add_neg] using exp_sub_one_le_half_exp (-p)
  exact hsmall.trans (div_le_div_of_nonneg_right (B.correlation h hh) (by norm_num))

end NativeUnitVerticalData

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_native_inverse_quadruples {s C N : ℕ} [NeZero N]
    (hI : CyclicNativeInverse s C) (f : ZMod N → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    {p : ℝ} (hp : 0 ≤ p) (hG : Real.exp (-p) ≤ gowersNorm (s + 2) f) :
    let q := derivativeInverseBudget s p
    let r := (q + C) ^ C
    let rho := (Real.exp (-q) * Real.exp (-r)) ^ 4 / 2
    ∃ (H : Finset (ZMod N)) (g : ZMod N → ZMod N → ℂ), H.Nonempty ∧
      Real.exp (-q) * Fintype.card (ZMod N) ≤ (H.card : ℝ) ∧
      (∀ h ∈ H, g h ∈ nativeCyclicFunctions s N r) ∧
      (∀ h x, ‖g h x‖ ≤ 1) ∧
      (∀ h, h ∉ H → ∀ x, g h x = 0) ∧
      (∀ h ∈ H, Real.exp (-r) ≤
        ‖𝔼 x, multiplicativeDerivative f h x * star (g h x)‖) ∧
      ∃ Q : Finset (ZMod N × ZMod N × ZMod N), Q.Nonempty ∧
        rho * (Fintype.card (ZMod N) : ℝ) ^ 3 ≤ (Q.card : ℝ) ∧
        ∀ t ∈ Q, t.2.1 ∈ H ∧ t.2.1 - t.1 ∈ H ∧ t.2.2 ∈ H ∧ t.2.2 - t.1 ∈ H ∧
          rho ≤ additiveQuadrupleCorrelation g t.1 t.2.1 t.2.2 := by
  classical
  dsimp only
  obtain ⟨H, hH, hdense, g₀, F, hcorr⟩ := exists_native_derivative_correlators hI f hf hp hG
  let g : ZMod N → ZMod N → ℂ := fun h => if hh : h ∈ H then g₀ ⟨h, hh⟩ else 0
  have hnative (h : ZMod N) (hh : h ∈ H) :
      g h ∈ nativeCyclicFunctions s N ((derivativeInverseBudget s p + C) ^ C) := by
    simp only [g, dite_eq_left hh]
    exact ⟨F ⟨h, hh⟩⟩
  have hzero (h : ZMod N) (hh : h ∉ H) (x : ZMod N) : g h x = 0 := by
    simp only [g, dite_eq_right hh, Pi.zero_apply]
  have hunit (h x : ZMod N) : ‖g h x‖ ≤ 1 := by
    by_cases hh : h ∈ H
    · exact nativeCyclicFunctions_norm (hnative h hh) x
    · rw [hzero h hh x, norm_zero]
      norm_num
  have hlarge (h : ZMod N) (hh : h ∈ H) :
      Real.exp (-((derivativeInverseBudget s p + C) ^ C)) ≤
        ‖𝔼 x, multiplicativeDerivative f h x * star (g h x)‖ := by
    simpa only [g, dite_eq_left hh] using hcorr ⟨h, hh⟩
  obtain ⟨Q, hQ, hQdense, hQcorr⟩ := exists_many_correlated_additive_quadruples
    f g H hf hunit hzero (Real.exp_pos _) (Real.exp_pos _) hdense hlarge
  exact ⟨H, g, hH, hdense, hnative, hunit, hzero, hlarge, Q, hQ, hQdense, hQcorr⟩

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

attribute [local instance] NativeCyclicModel.lie NativeCyclicModel.algebra
  NativeCyclicModel.topology NativeCyclicModel.topologicalAdd
  NativeCyclicModel.continuousSMul NativeCyclicModel.hausdorff

theorem exists_native_common_derivative_models {s C : ℕ} (hI : CyclicNativeInverse s C) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) →
      Real.exp (-p) ≤ gowersNorm (s + 2) f →
      Nonempty (NativeCommonDerivativeModels s N ((p + D) ^ D) f) := by
  classical
  obtain ⟨a, _, hcommon⟩ := RationalFilteredNilmanifold.exists_common_observable_correlators s
  let X : Polynomial ℕ := Polynomial.X
  let Q := Polynomial.C (2 ^ (s + 2)) * X + 2
  let R := (Q + Polynomial.C C) ^ C
  obtain ⟨D, hD, hbudget⟩ := exists_natPolynomial_eval_budget
    (Q + (R + Polynomial.C a) ^ a + 2)
  refine ⟨D, hD, ?_⟩
  intro N _ p hp f hf hG
  let q := derivativeInverseBudget s p
  let r := (q + C) ^ C
  have hq : 0 ≤ q := by dsimp [q, derivativeInverseBudget]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hshared : 0 ≤ (r + a) ^ a := by positivity
  have hcost : q + (r + a) ^ a + 2 ≤ (p + D) ^ D := by
    simpa [Q, R, X, q, r, derivativeInverseBudget, Polynomial.eval₂_pow] using hbudget p hp
  have hsharedD : (r + a) ^ a ≤ (p + D) ^ D := by linarith
  obtain ⟨H, hH, hdense, g, F, hcorr⟩ := exists_native_derivative_correlators hI f hf hp hG
  let J := {h // h ∈ H}
  have hJ : (Finset.univ : Finset J).Nonempty := by
    obtain ⟨h, hh⟩ := hH
    exact ⟨⟨h, hh⟩, Finset.mem_univ _⟩
  obtain ⟨h₀, _, E, hE, H₁, S, _, hH₁, hdense₁, hS, hsame, hcS⟩ :=
    hcommon (fun h : J => (F h).model) (fun h => (F h).test) Finset.univ hJ hr
      (fun h => (F h).complexity) (fun h _ => (F h).norm)
      (fun h x => multiplicativeDerivative f h.val x)
      (fun h _ x => multiplicativeDerivative_norm_le_one f hf h.val x)
      (fun h _ => by simpa only [← (F h).eval] using hcorr h)
  let H' := H₁.image Subtype.val
  let selected (h : ZMod N) : J := if hh : h ∈ H then ⟨h, hh⟩ else h₀
  have hcard : H'.card = H₁.card := Finset.card_image_of_injective _ Subtype.val_injective
  have huniv : (Finset.univ : Finset J).card = H.card := by simp [J]
  have hfinaldensity : Real.exp (-((p + D) ^ D)) * Fintype.card (ZMod N) ≤ (H'.card : ℝ) := by
    calc
      _ ≤ Real.exp (-(q + (r + a) ^ a)) * Fintype.card (ZMod N) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (by linarith)))
          (Nat.cast_nonneg _)
      _ = Real.exp (-((r + a) ^ a)) * (Real.exp (-q) * Fintype.card (ZMod N)) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (-((r + a) ^ a)) * H.card :=
        mul_le_mul_of_nonneg_left hdense (Real.exp_nonneg _)
      _ ≤ _ := by simpa only [hcard, huniv] using hdense₁
  refine ⟨{
    L := (F h₀).L
    dim := (F h₀).dim
    model := E
    geometry := hE.mono E hsharedD
    shifts := H'
    nonempty := hH₁.image _
    density := hfinaldensity
    test := fun h => S (selected h)
    norm := fun h => (hS (selected h)).1
    complexity := fun h => (hS (selected h)).2.2.mono hsharedD
    common_observable := fun h k => hsame (selected h) (selected k)
    correlation := ?_ }⟩
  intro h hh
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hh
  have hselect : selected j.val = j := by simp only [selected, dite_eq_left j.property]
  rw [hselect]
  exact (Real.exp_le_exp.mpr (neg_le_neg hsharedD)).trans (hcS j hj)

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

attribute [local instance] NativeCommonDerivativeModels.lie NativeCommonDerivativeModels.algebra
  NativeCommonDerivativeModels.topology NativeCommonDerivativeModels.topologicalAdd
  NativeCommonDerivativeModels.continuousSMul NativeCommonDerivativeModels.hausdorff

theorem NativeCommonDerivativeModels.exists_large_common_observable {s N : ℕ} [NeZero N]
    {p : ℝ} {f : ZMod N → ℂ} (B : NativeCommonDerivativeModels s N p f)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∃ y : B.model.Space, Real.exp (-p) ≤ ‖(B.test 0).observable y‖ := by
  obtain ⟨h, hh⟩ := B.nonempty
  have hmean : Real.exp (-p) ≤ 𝔼 x, ‖(B.test h).evalCyclic N (fun _ => x)‖ := by
    apply (B.correlation h hh).trans
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    apply Finset.expect_le_expect
    intro x _
    rw [norm_mul, norm_star]
    exact mul_le_of_le_one_left (norm_nonneg _) (multiplicativeDerivative_norm_le_one f hf h x)
  obtain ⟨x, _, hx⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty hmean
  refine ⟨QuotientGroup.mk (B.model.filtration.realification.polynomialOrbitEval
    (fun _ : Unit => 1) (fun _ => (x.val : ℤ)) (B.test h).orbit), ?_⟩
  rw [B.common_observable 0 h]
  exact hx

theorem exists_native_unit_vertical_data (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
      (B : NativeCommonDerivativeModels s N p f) (V : NativeVerticalDerivativeData B),
      0 ≤ p → (∀ x, ‖f x‖ ≤ 1) →
      Nonempty (NativeUnitVerticalData B V ((p + C) ^ C)) := by
  obtain ⟨C, hC, hcomplete⟩ := RationalFilteredNilmanifold.exists_native_unit_vertical_completion s
  refine ⟨C, hC, ?_⟩
  intro N _ p f B V hp hf
  obtain ⟨y, hy⟩ := B.exists_large_common_observable hf
  obtain ⟨n, _, hn, K, hK, v, hv0, hvunit, hvnorm, hvLip, hvvertical⟩ :=
    hcomplete B.model (B.test 0) hp (B.complexity 0) (B.norm 0) V.frequency
      (V.vertical 0) y hy
  refine ⟨{
    tailDim := n
    dimension := hn
    observable := v
    lipBound := K
    lip_bound := hK
    unit := hvunit
    norm := hvnorm
    lipschitz := hvLip
    scalar := ?_
    vertical := hvvertical
  }⟩
  intro h x
  rw [hv0, B.common_observable 0 h]

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct

attribute [local instance] NativeCommonDerivativeModels.lie NativeCommonDerivativeModels.algebra
  NativeCommonDerivativeModels.topology NativeCommonDerivativeModels.topologicalAdd
  NativeCommonDerivativeModels.continuousSMul NativeCommonDerivativeModels.hausdorff

theorem exists_normalized_native_inverse_models {s C : ℕ} (hI : CyclicNativeInverse s C) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm (s + 2) f →
      ∃ R : NativeCommonDerivativeModels s N ((p + D) ^ D) f,
        ∀ h, R.model.filtration.realification.polynomialOrbitEval (fun _ => 1) 0
          (R.test h).orbit = 1 := by
  obtain ⟨a, _, hmodels⟩ := exists_native_common_derivative_models hI
  obtain ⟨b, _, hnormalize⟩ := exists_normalized_native_common_models s
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨D, hD, hbudget⟩ := exists_natPolynomial_eval_budget
    (((X + Polynomial.C a) ^ a + Polynomial.C b) ^ b)
  refine ⟨D, hD, ?_⟩
  intro N _ p hp f hf hG
  have hq : 0 ≤ (p + a) ^ a := by positivity
  have hcost : ((p + a) ^ a + b) ^ b ≤ (p + D) ^ D := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  obtain ⟨B⟩ := hmodels hp f hf hG
  obtain ⟨R, hR⟩ := hnormalize hq hf B
  exact ⟨R.mono hcost, hR⟩

end Erdos3

end

section

namespace Erdos3

theorem exists_vertical_native_inverse_models {s C : ℕ} (hI : CyclicNativeInverse s C) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm (s + 2) f →
      ∃ R : NativeCommonDerivativeModels s N ((p + D) ^ D) f,
        Nonempty (NativeVerticalDerivativeData R) := by
  obtain ⟨a, _, hmodels⟩ := exists_normalized_native_inverse_models hI
  obtain ⟨b, _, hvertical⟩ := exists_native_vertical_derivative_models
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨D, hD, hbudget⟩ := exists_natPolynomial_eval_budget
    (((X + Polynomial.C a) ^ a + Polynomial.C b) ^ b)
  refine ⟨D, hD, ?_⟩
  intro N _ p hp f hf hG
  have hq : 0 ≤ (p + a) ^ a := by positivity
  have hcost : ((p + a) ^ a + b) ^ b ≤ (p + D) ^ D := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  obtain ⟨B, hB⟩ := hmodels hp f hf hG
  obtain ⟨R, ⟨V⟩⟩ := hvertical hq hf B hB
  exact ⟨R.mono hcost, ⟨V.mono hcost⟩⟩

end Erdos3

end

section

namespace Erdos3

theorem exists_unit_vertical_native_inverse_models {s C : ℕ} (hI : CyclicNativeInverse s C) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm (s + 2) f →
      ∃ R : NativeCommonDerivativeModels s N ((p + D) ^ D) f,
      ∃ V : NativeVerticalDerivativeData R,
        Nonempty (NativeUnitVerticalData R V ((p + D) ^ D)) := by
  obtain ⟨a, _, hmodels⟩ := exists_vertical_native_inverse_models hI
  obtain ⟨b, _, hunit⟩ := exists_native_unit_vertical_data s
  let X : Polynomial ℕ := Polynomial.X
  let P := (X + Polynomial.C a) ^ a
  obtain ⟨D, hD, hbudget⟩ := exists_natPolynomial_eval_budget (P + (P + Polynomial.C b) ^ b)
  refine ⟨D, hD, ?_⟩
  intro N _ p hp f hf hG
  have hp0 : 0 ≤ (p + a) ^ a := by positivity
  have hp1 : 0 ≤ ((p + a) ^ a + b) ^ b := by positivity
  have htotal : (p + a) ^ a + ((p + a) ^ a + b) ^ b ≤ (p + D) ^ D := by
    simpa [P, X, Polynomial.eval₂_pow] using hbudget p hp
  have h0 : (p + a) ^ a ≤ (p + D) ^ D := by linarith
  have h1 : ((p + a) ^ a + b) ^ b ≤ (p + D) ^ D := by linarith
  obtain ⟨B, ⟨V⟩⟩ := hmodels hp f hf hG
  obtain ⟨U⟩ := hunit B V hp0 hf
  exact ⟨B.mono h0, V.mono h0, ⟨U.mono h0 h1⟩⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.DegreeRankNativeInverseModels
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct BigOperators

attribute [local instance] NativeCommonDerivativeModels.lie NativeCommonDerivativeModels.algebra
  NativeCommonDerivativeModels.topology NativeCommonDerivativeModels.topologicalAdd
  NativeCommonDerivativeModels.continuousSMul NativeCommonDerivativeModels.hausdorff

structure NativeDegreeRankDerivativeData {s N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
    (B : NativeCommonDerivativeModels s N p f) (r : ℕ) (q : ℝ) where
  vertical : NativeVerticalDerivativeData B
  unit : NativeUnitVerticalData B vertical q
  rank : B.model.DegreeRankStructure r
  complexity : rank.ComplexityLE q

namespace NativeDegreeRankDerivativeData

variable {s N r : ℕ} [NeZero N] {p q : ℝ} {f : ZMod N → ℂ}
  {B : NativeCommonDerivativeModels s N p f} (W : NativeDegreeRankDerivativeData B r q)

noncomputable def mono {p' q' : ℝ} (hp : p ≤ p') (hq : q ≤ q') :
    NativeDegreeRankDerivativeData (B.mono hp) r q' where
  vertical := W.vertical.mono hp
  unit := W.unit.mono hp hq
  rank := W.rank
  complexity := W.complexity.mono W.rank hq

theorem rank_vertical (i : Fin (W.unit.tailDim + 1)) (z : B.model.RealGroup)
    (hz : z ∈ W.rank.realSubgroup s r) (x : B.model.Space) :
    W.unit.observable i (z • x) =
      CircleFourier.character ((realifyFunctional W.vertical.frequency z.coord : ℝ) :
        CircleFourier.Circle) * W.unit.observable i x :=
  W.unit.vertical i z (W.rank.realSubgroup_le_degree s r hz) x

theorem rank_integral (z : B.model.RealGroup) (hz : z ∈ W.rank.realSubgroup s r)
    (hΓ : z ∈ B.model.realLattice) : ∃ n : ℤ, realifyFunctional W.vertical.frequency z.coord = n :=
  W.vertical.integral z (W.rank.realSubgroup_le_degree s r hz) hΓ

theorem rank_orbit_normalized (i : Fin (W.unit.tailDim + 1)) (h : ZMod N) :
    W.rank.filtration.realification.associatedDegree.polynomialOrbitEval (fun _ : Unit => 1) 0
      (W.rank.orbitEquiv (fun _ : Unit => 1) (W.unit.test i h).orbit) = 1 := by
  rw [W.rank.orbitEquiv_eval]
  exact W.unit.test_normalized i h

theorem rank_correlation (h : ZMod N) (hh : h ∈ B.shifts) :
    Real.exp (-(p + 1)) ≤ ‖𝔼 x : ZMod N, multiplicativeDerivative f h x * star
      (W.unit.observable 0 (QuotientGroup.mk
        (W.rank.filtration.realification.associatedDegree.polynomialOrbitEval (fun _ : Unit => 1)
          (fun _ => (x.val : ℤ)) (W.rank.orbitEquiv (fun _ : Unit => 1) (W.unit.test 0 h).orbit))))‖ := by
  simp only [W.rank.orbitEquiv_eval]
  exact W.unit.test_zero_correlation h hh

end NativeDegreeRankDerivativeData

end Erdos3

end

section

namespace Erdos3

attribute [local instance] NativeCommonDerivativeModels.lie NativeCommonDerivativeModels.algebra
  NativeCommonDerivativeModels.topology NativeCommonDerivativeModels.topologicalAdd
  NativeCommonDerivativeModels.continuousSMul NativeCommonDerivativeModels.hausdorff

theorem exists_degree_rank_native_inverse_models {s C : ℕ} (hI : CyclicNativeInverse s C) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm (s + 2) f →
      ∃ B : NativeCommonDerivativeModels s N ((p + D) ^ D) f,
        Nonempty (NativeDegreeRankDerivativeData B s ((p + D) ^ D)) := by
  obtain ⟨a, _, hmodels⟩ := exists_unit_vertical_native_inverse_models hI
  obtain ⟨b, _, hrank⟩ := RationalFilteredNilmanifold.exists_native_degree_rank_structure s
  let X : Polynomial ℕ := Polynomial.X
  let P := (X + Polynomial.C a) ^ a
  obtain ⟨D, hD, hbudget⟩ := exists_natPolynomial_eval_budget (P + (P + Polynomial.C b) ^ b)
  refine ⟨D, hD, ?_⟩
  intro N _ p hp f hf hG
  have hq : 0 ≤ (p + a) ^ a := by positivity
  have ht : 0 ≤ ((p + a) ^ a + b) ^ b := by positivity
  have hcost : (p + a) ^ a + ((p + a) ^ a + b) ^ b ≤ (p + D) ^ D := by
    simpa [P, X, Polynomial.eval₂_pow] using hbudget p hp
  have hqD : (p + a) ^ a ≤ (p + D) ^ D := by linarith
  have htD : ((p + a) ^ a + b) ^ b ≤ (p + D) ^ D := by linarith
  obtain ⟨B, V, ⟨U⟩⟩ := hmodels hp f hf hG
  obtain ⟨R, _, hR⟩ := hrank B.model hq B.geometry
  refine ⟨B.mono hqD, ⟨{
    vertical := V.mono hqD
    unit := U.mono hqD hqD
    rank := R
    complexity := hR.mono R htD
  }⟩⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.NativeRankFamilyConstruction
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

noncomputable def toFamily (hpq : p ≤ q) : NativeDegreeRankFamily s r (ZMod N) q where
  L := B.L
  dim := B.dim
  model := B.model
  rank := W.rank
  complexity := W.complexity
  orbit h := (B.test h).orbit
  normalized := W.vertical.normalized
  outputDim := W.unit.tailDim + 1
  output_pos := by omega
  output_bound := by simpa only [Nat.cast_add, Nat.cast_one] using W.unit.dimension
  vertical := {
    observable := W.unit.observable
    unit := W.unit.unit
    norm := W.unit.norm
    lipBound := W.unit.lipBound
    lip_bound := W.unit.lip_bound
    lipschitz := W.unit.lipschitz
    frequency := W.vertical.frequency
    height := fun i => (W.vertical.height i).trans hpq
    vertical := W.rank_vertical
    integral := W.rank_integral
  }

theorem toFamily_evalCyclic (hpq : p ≤ q) (i : Fin (W.unit.tailDim + 1)) (h x : ZMod N) :
    (W.toFamily hpq).evalCyclic N i h x = (W.unit.test i h).evalCyclic N (fun _ => x) := rfl

theorem toFamily_correlation (hpq : p ≤ q) (h : ZMod N) (hh : h ∈ B.shifts) :
    Real.exp (-(p + 1)) ≤
      ‖𝔼 x, multiplicativeDerivative f h x *
        star ((W.toFamily hpq).evalCyclic N (0 : Fin (W.unit.tailDim + 1)) h x)‖ := by
  simp only [W.toFamily_evalCyclic]
  exact W.unit.test_zero_correlation h hh

end Erdos3.NativeDegreeRankDerivativeData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeDetectorContradictionSpec
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieFiltration CircleFourier
open scoped TensorProduct NNReal

theorem exists_controlled_prescribed_square_model (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L (s + 1) d)
      [TopologicalSpace (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra)]
      [T2Space (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra)]
      [TopologicalSpace (ℝ ⊗[ℚ] (D.filtration.squareLieSubalgebra ⧸
        D.filtration.squareFiltration.layerIdeal (s + 1)))]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] (D.filtration.squareLieSubalgebra ⧸
        D.filtration.squareFiltration.layerIdeal (s + 1)))]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] (D.filtration.squareLieSubalgebra ⧸
        D.filtration.squareFiltration.layerIdeal (s + 1)))]
      [T2Space (ℝ ⊗[ℚ] (D.filtration.squareLieSubalgebra ⧸
        D.filtration.squareFiltration.layerIdeal (s + 1)))]
      {p : ℝ}, 0 ≤ p → D.GeometryComplexityLE p →
      ∃ (b : Basis (Fin (finrank ℚ L)) ℚ L) (v : Fin (finrank ℚ L) → ℕ)
        (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ v i}))
        (M : ℕ) (hM : 0 < M)
        (hin : scaledIntegerGrid M ⊆ bchSubgroupCoordinates
          (D.filtration.squareFinBasis b v (hF 2)) (D.filtration.squareLattice D.lattice))
        (hout : bchSubgroupCoordinates (D.filtration.squareFinBasis b v (hF 2))
          (D.filtration.squareLattice D.lattice) ⊆ denominatorGrid M),
        (∀ i j, rationalLogHeight (D.basis.repr (b i) j) ≤ (p + C) ^ C) ∧
        (D.filtration.squareFiltration.ofAdaptedBasis
          (D.filtration.squareFinBasis b v (hF 2)) (squareFinWeight v)
          (D.filtration.squareFinBasis_layers b v hF)
          (D.filtration.squareLattice D.lattice) M hM hin hout).GeometryComplexityLE ((p + C) ^ C) ∧
        let Q := D.filtration.squareFiltration.topQuotientModel
          (D.filtration.squareFinBasis b v (hF 2)) (squareFinWeight v)
          (D.filtration.squareFinBasis_layers b v hF)
          (D.filtration.squareLattice D.lattice) M hM hin hout
        Q.GeometryComplexityLE ((p + C) ^ C) ∧
        ∀ (w : σ → ℕ), (∀ i, 0 < w i) → ∀ T : D.Niltest w, T.ComplexityLE p →
        ∀ χ : D.RealGroup → CircleFourier.Circle,
          (∀ z ∈ D.filtration.realification.subgroup (s + 1), ∀ x,
            T.observable (z • x) = character (χ z) * T.observable x) →
        ∀ a b₀ : σ → ℤ, ∃ η γ : D.RealGroup, γ ∈ D.realLattice ∧
          (∀ i, |(D.basis.baseChange ℝ).repr η.coord i| ≤ Real.exp ((p + C) ^ C)) ∧
          ∃ (rSq : D.filtration.squareFiltration.realification.PolynomialOrbit w) (S : Q.Niltest w),
            (∀ x : σ → ℤ,
              D.filtration.realSquareFstHom
                (D.filtration.squareFiltration.realification.polynomialOrbitEval w x rSq) =
                  η⁻¹ * D.filtration.realification.polynomialOrbitEval w (x + a) T.orbit * γ⁻¹ ∧
              D.filtration.realSquareSndHom
                (D.filtration.squareFiltration.realification.polynomialOrbitEval w x rSq) =
                  D.filtration.realification.polynomialOrbitEval w (x + b₀) T.orbit) ∧
            S.orbit = D.filtration.squareFiltration.realQuotientPolynomialOrbit
              (D.filtration.squareFiltration.layerIdeal (s + 1)) (t := s) le_rfl rSq ∧
            S.normBound = T.normBound ^ 2 ∧ S.ComplexityLE ((p + C) ^ C) ∧
            ∀ x : σ → ℤ, S.eval x = T.eval (x + a) * star (T.eval (x + b₀)) := by
  obtain ⟨a, _, hnormalize⟩ := exists_native_two_shift_normalization (s + 1)
  obtain ⟨g, _, hgeometry⟩ := squareGeometryBudget_polynomial
  obtain ⟨k, _, htest⟩ := exists_specified_square_niltest s
  let X : Polynomial ℕ := Polynomial.X
  let P := X + 1 + (X + Polynomial.C g) ^ g + (X + 1 + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (P + (P + Polynomial.C k) ^ k)
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ d _ _ _ _ D _ _ _ _ _ _ _ _ p hp hD
  let q := p + 1 + (p + g) ^ g + (p + 1 + a) ^ a
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hgp : 0 ≤ (p + g) ^ g := by positivity
  have hap : 0 ≤ (p + 1 + a) ^ a := by positivity
  have hpq : p ≤ q := by dsimp [q]; linarith
  have hp1q : p + 1 ≤ q := by dsimp [q]; linarith
  have hgeomq : squareGeometryBudget p ≤ q := by
    have hg := hgeometry p hp
    dsimp [q]
    linarith
  have hnormq : (p + 1 + a) ^ a ≤ q := by dsimp [q]; linarith
  have hbud : q + (q + k) ^ k ≤ (p + C) ^ C := by
    simpa [P, X, q, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by
    have hnonneg : 0 ≤ (q + k) ^ k := by positivity
    linarith
  have htestC : (q + k) ^ k ≤ (p + C) ^ C := by linarith
  obtain ⟨b, v, hF, M, hM, hin, hout, hb, hV⟩ := D.exists_controlled_square_geometry hp hD
  let V := D.filtration.squareFiltration.ofAdaptedBasis
    (D.filtration.squareFinBasis b v (hF 2)) (squareFinWeight v)
    (D.filtration.squareFinBasis_layers b v hF) (D.filtration.squareLattice D.lattice) M hM hin hout
  let Q := D.filtration.squareFiltration.topQuotientModel
    (D.filtration.squareFinBasis b v (hF 2)) (squareFinWeight v)
    (D.filtration.squareFinBasis_layers b v hF) (D.filtration.squareLattice D.lattice) M hM hin hout
  have hVq : V.GeometryComplexityLE q := hV.mono V hgeomq
  have hQq : Q.GeometryComplexityLE q :=
    D.filtration.squareFiltration.topQuotientModel_geometry
      (D.filtration.squareFinBasis b v (hF 2)) (squareFinWeight v)
      (D.filtration.squareFinBasis_layers b v hF) (D.filtration.squareLattice D.lattice)
      M hM hin hout hq hVq
  refine ⟨b, v, hF, M, hM, hin, hout, (fun i j => (hb i j).trans (hp1q.trans hqC)),
    hVq.mono V hqC, hQq.mono Q hqC, ?_⟩
  intro w hw T hT χ hvert left right
  obtain ⟨η, γ, hγ, hη, rSq, hnorm⟩ := hnormalize D hp hD w hw left right T.orbit
  have hηq (i) : |(D.basis.baseChange ℝ).repr η.coord i| ≤ Real.exp q :=
    (hη i).trans (Real.exp_le_exp.mpr hnormq)
  obtain ⟨S, hSo, _, hSn, hSc, hSeval⟩ := htest D b v hF M hM hin hout T hq
    (hT.mono hpq) hVq (fun i j => (hb i j).trans hp1q) η hηq rSq χ hvert
  refine ⟨η, γ, hγ, (fun i => (hηq i).trans (Real.exp_le_exp.mpr hqC)), rSq, S,
    hnorm, hSo, hSn, hSc.mono htestC, ?_⟩
  intro x
  exact (hSeval x).trans (D.filtration.realSquareObservable_recovers_product D.lattice η γ
    (D.filtration.realification.polynomialOrbitEval w (x + left) T.orbit)
    (D.filtration.realification.polynomialOrbitEval w (x + right) T.orbit) hγ T.observable
    (D.filtration.squareFiltration.realification.polynomialOrbitEval w x rSq)
    (hnorm x).1 (hnorm x).2)

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieFiltration CircleFourier
open scoped TensorProduct NNReal

theorem exists_controlled_prescribed_square_family (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {G J σ : Type*} {L : J → Type*}
      [∀ j, LieRing (L j)] [∀ j, LieAlgebra ℚ (L j)] {d : J → ℕ}
      [∀ j, TopologicalSpace (ℝ ⊗[ℚ] L j)] [∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] L j)]
      [∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] L j)] [∀ j, T2Space (ℝ ⊗[ℚ] L j)]
      (D : ∀ j, RationalFilteredNilmanifold (L j) (s + 1) (d j))
      [∀ j, TopologicalSpace (ℝ ⊗[ℚ] (D j).filtration.squareLieSubalgebra)]
      [∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] (D j).filtration.squareLieSubalgebra)]
      [∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] (D j).filtration.squareLieSubalgebra)]
      [∀ j, T2Space (ℝ ⊗[ℚ] (D j).filtration.squareLieSubalgebra)]
      [∀ j, TopologicalSpace (ℝ ⊗[ℚ] ((D j).filtration.squareLieSubalgebra ⧸
        (D j).filtration.squareFiltration.layerIdeal (s + 1)))]
      [∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] ((D j).filtration.squareLieSubalgebra ⧸
        (D j).filtration.squareFiltration.layerIdeal (s + 1)))]
      [∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] ((D j).filtration.squareLieSubalgebra ⧸
        (D j).filtration.squareFiltration.layerIdeal (s + 1)))]
      [∀ j, T2Space (ℝ ⊗[ℚ] ((D j).filtration.squareLieSubalgebra ⧸
        (D j).filtration.squareFiltration.layerIdeal (s + 1)))]
      {p : ℝ}, 0 ≤ p → (∀ j, (D j).GeometryComplexityLE p) →
      ∃ (b : ∀ j, Basis (Fin (finrank ℚ (L j))) ℚ (L j))
        (v : ∀ j, Fin (finrank ℚ (L j)) → ℕ)
        (hF : ∀ j i, (D j).filtration.layer i = Submodule.span ℚ (b j '' {k | i ≤ v j k}))
        (M : J → ℕ) (hM : ∀ j, 0 < M j)
        (hin : ∀ j, scaledIntegerGrid (M j) ⊆ bchSubgroupCoordinates
          ((D j).filtration.squareFinBasis (b j) (v j) (hF j 2)) ((D j).filtration.squareLattice (D j).lattice))
        (hout : ∀ j, bchSubgroupCoordinates ((D j).filtration.squareFinBasis (b j) (v j) (hF j 2))
          ((D j).filtration.squareLattice (D j).lattice) ⊆ denominatorGrid (M j)),
        (∀ j i k, rationalLogHeight ((D j).basis.repr (b j i) k) ≤ (p + C) ^ C) ∧
        (∀ j, ((D j).filtration.squareFiltration.ofAdaptedBasis
          ((D j).filtration.squareFinBasis (b j) (v j) (hF j 2)) (squareFinWeight (v j))
          ((D j).filtration.squareFinBasis_layers (b j) (v j) (hF j))
          ((D j).filtration.squareLattice (D j).lattice) (M j) (hM j) (hin j) (hout j)).GeometryComplexityLE ((p + C) ^ C)) ∧
        let Q := fun j => (D j).filtration.squareFiltration.topQuotientModel
          ((D j).filtration.squareFinBasis (b j) (v j) (hF j 2)) (squareFinWeight (v j))
          ((D j).filtration.squareFinBasis_layers (b j) (v j) (hF j))
          ((D j).filtration.squareLattice (D j).lattice) (M j) (hM j) (hin j) (hout j)
        (∀ j, (Q j).GeometryComplexityLE ((p + C) ^ C)) ∧
        ∀ (w : σ → ℕ), (∀ i, 0 < w i) →
        ∀ T : ∀ j, (D j).Niltest w, (∀ j, (T j).ComplexityLE p) →
        ∀ χ : ∀ j, (D j).RealGroup → CircleFourier.Circle,
          (∀ j z, z ∈ (D j).filtration.realification.subgroup (s + 1) → ∀ x,
            (T j).observable (z • x) = character (χ j z) * (T j).observable x) →
        ∀ left right : G → J → σ → ℤ,
        ∃ (η γ : G → ∀ j, (D j).RealGroup)
          (rSq : G → ∀ j, (D j).filtration.squareFiltration.realification.PolynomialOrbit w)
          (S : G → ∀ j, (Q j).Niltest w),
          ∀ h j, γ h j ∈ (D j).realLattice ∧
            (∀ i, |((D j).basis.baseChange ℝ).repr (η h j).coord i| ≤ Real.exp ((p + C) ^ C)) ∧
            (∀ x : σ → ℤ,
              (D j).filtration.realSquareFstHom
                ((D j).filtration.squareFiltration.realification.polynomialOrbitEval w x (rSq h j)) =
                  (η h j)⁻¹ * (D j).filtration.realification.polynomialOrbitEval w (x + left h j) (T j).orbit * (γ h j)⁻¹ ∧
              (D j).filtration.realSquareSndHom
                ((D j).filtration.squareFiltration.realification.polynomialOrbitEval w x (rSq h j)) =
                  (D j).filtration.realification.polynomialOrbitEval w (x + right h j) (T j).orbit) ∧
            (S h j).orbit = (D j).filtration.squareFiltration.realQuotientPolynomialOrbit
              ((D j).filtration.squareFiltration.layerIdeal (s + 1)) (t := s) le_rfl (rSq h j) ∧
            (S h j).normBound = (T j).normBound ^ 2 ∧ (S h j).ComplexityLE ((p + C) ^ C) ∧
            ∀ x : σ → ℤ, (S h j).eval x = (T j).eval (x + left h j) * star ((T j).eval (x + right h j)) := by
  classical
  obtain ⟨C, hC, hmodel⟩ := exists_controlled_prescribed_square_model s
  refine ⟨C, hC, ?_⟩
  intro G J σ L _ _ d _ _ _ _ D _ _ _ _ _ _ _ _ p hp hD
  have hmodels (j : J) := hmodel (σ := σ) (D j) hp (hD j)
  choose b v hF M hM hin hout hb hV hQ hbuild using hmodels
  refine ⟨b, v, hF, M, hM, hin, hout, hb, hV, hQ, ?_⟩
  intro w hw T hT χ hvert left right
  have hchoices (h : G) (j : J) := hbuild j w hw (T j) (hT j) (χ j) (hvert j) (left h j) (right h j)
  choose η γ hγ hη rSq S hnorm hSo hSn hSc hSval using hchoices
  exact ⟨η, γ, rSq, S, fun h j => ⟨hγ h j, hη h j, hnorm h j, hSo h j, hSn h j, hSc h j, hSval h j⟩⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.PositiveShiftBasis

open scoped TensorProduct BigOperators

attribute [local instance] PositiveShiftBasis.lie PositiveShiftBasis.algebra
  PositiveShiftBasis.topology PositiveShiftBasis.topologicalAdd
  PositiveShiftBasis.continuousSMul PositiveShiftBasis.hausdorff

theorem exists_native_partner_intervals {s N : ℕ} [NeZero N] {q : ℝ}
    {a J : ZMod N → ℝ} (B : PositiveShiftBasis s N q a J)
    {L M : Fin B.count → Type*}
    [∀ j, LieRing (L j)] [∀ j, LieAlgebra ℚ (L j)]
    [∀ j, LieRing (M j)] [∀ j, LieAlgebra ℚ (M j)]
    [∀ j, TopologicalSpace (ℝ ⊗[ℚ] L j)] [∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] L j)]
    [∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] L j)] [∀ j, T2Space (ℝ ⊗[ℚ] L j)]
    [∀ j, TopologicalSpace (ℝ ⊗[ℚ] M j)] [∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] M j)]
    [∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] M j)] [∀ j, T2Space (ℝ ⊗[ℚ] M j)]
    {d e : Fin B.count → ℕ}
    (D : ∀ j, RationalFilteredNilmanifold (L j) (s + 1) (d j))
    (E : ∀ j, RationalFilteredNilmanifold (M j) (s + 1) (e j))
    (Q : ∀ j, (D j).Niltest (fun _ : Unit => 1))
    (R : ∀ j, (E j).Niltest (fun _ : Unit => 1))
    (H : Finset (ZMod N)) (hsub : H ⊆ B.shifts) {p : ℝ} (hp : 2 ≤ p) (hqp : q ≤ p)
    (hsize : Real.exp (-p) * N ≤ (H.card : ℝ))
    (hQ : ∀ j, (Q j).normBound ≤ 1) (hR : ∀ j, (R j).normBound ≤ 1)
    (hcorr : ∀ h ∈ H, ∀ j, Real.exp (-p) ≤ ‖𝔼 n,
      (B.mode h j).evalCyclic N (fun _ => n) * (Q j).evalCyclic N (fun _ => n) *
        (R j).evalCyclic N (fun _ => n + h)‖) :
    ∃ h₀ ∈ H, ∃ (branches : Fin B.count → Bool × Bool) (S : Finset (ZMod N)),
      S ⊆ H ∧ S.Nonempty ∧ Real.exp (-((p + 2) ^ 3)) * N ≤ (S.card : ℝ) ∧
      ∀ h ∈ S, ∀ j, ∃ start len : ℕ, 0 < len ∧ start + len ≤ N ∧
        2 * ((len : ℤ) - 1) < N ∧ Real.exp (-((p + 2) ^ 3)) * N ≤ (len : ℝ) ∧
        Real.exp (-((p + 2) ^ 3)) ≤
          ‖𝔼 x ∈ translatedIntegerBox (fun _ : Unit => (start : ℤ)) (fun _ => len),
            (B.mode h j).eval x * star ((B.mode h₀ j).eval x) *
              ((Q j).eval x * star ((Q j).eval x)) *
              ((R j).eval (x + fun _ => cyclicBranchOffset h (branches j).1) *
                star ((R j).eval (x + fun _ => cyclicBranchOffset h₀ (branches j).2)))‖ := by
  have hm : (Fintype.card (Fin B.count) : ℝ) ≤ p := by
    rw [Fintype.card_fin]
    exact (Nat.cast_le.mpr B.count_le_dim).trans (B.geometry.1.trans hqp)
  obtain ⟨h₀, hh₀, branches, S, hSH, hSn, hlarge, hinterval⟩ :=
    exists_anchored_integer_intervals_power H
      (fun h j n => (B.mode h j).eval (fun _ => n))
      (fun j n => (Q j).eval (fun _ => n)) (fun j n => (R j).eval (fun _ => n))
      hp hm le_rfl hsize
      (fun h hh j n => ((B.mode h j).norm_eval_le _).trans (B.mode_norm h (hsub hh) j))
      (fun j n => ((Q j).norm_eval_le _).trans (hQ j))
      (fun j n => ((R j).norm_eval_le _).trans (hR j)) hcorr
  refine ⟨h₀, hh₀, branches, S, hSH, hSn, hlarge, ?_⟩
  intro h hh j
  obtain ⟨start, len, hlen, hbound, hshort, hbias, hvol⟩ := hinterval h hh j
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  refine ⟨start, len, hlen, hbound, hshort, (le_div_iff₀ hN).mp hvol, ?_⟩
  rw [unitIntervalBox_expect]
  have hshift (n c : ℤ) : ((fun _ : Unit => n) + fun _ => c) = (fun _ => n + c) := rfl
  simpa only [hshift, partnerAnchorWeight, mul_assoc] using hbias

end Erdos3.PositiveShiftBasis

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieFiltration

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}

structure SquareModelData (D : RationalFilteredNilmanifold L (s + 1) d) where
  basis : Basis (Fin (finrank ℚ L)) ℚ L
  weight : Fin (finrank ℚ L) → ℕ
  layers : ∀ i, D.filtration.layer i = Submodule.span ℚ (basis '' {j | i ≤ weight j})
  grid : ℕ
  grid_pos : 0 < grid
  inner : scaledIntegerGrid grid ⊆ bchSubgroupCoordinates
    (D.filtration.squareFinBasis basis weight (layers 2)) (D.filtration.squareLattice D.lattice)
  outer : bchSubgroupCoordinates (D.filtration.squareFinBasis basis weight (layers 2))
    (D.filtration.squareLattice D.lattice) ⊆ denominatorGrid grid

namespace SquareModelData

variable {D : RationalFilteredNilmanifold L (s + 1) d}

noncomputable def fullModel (F : D.SquareModelData) :=
  D.filtration.squareFiltration.ofAdaptedBasis
    (D.filtration.squareFinBasis F.basis F.weight (F.layers 2)) (squareFinWeight F.weight)
    (D.filtration.squareFinBasis_layers F.basis F.weight F.layers)
    (D.filtration.squareLattice D.lattice) F.grid F.grid_pos F.inner F.outer

noncomputable def quotientModel (F : D.SquareModelData) :=
  D.filtration.squareFiltration.topQuotientModel
    (D.filtration.squareFinBasis F.basis F.weight (F.layers 2)) (squareFinWeight F.weight)
    (D.filtration.squareFinBasis_layers F.basis F.weight F.layers)
    (D.filtration.squareLattice D.lattice) F.grid F.grid_pos F.inner F.outer

theorem quotientModel_adapted (F : D.SquareModelData) :
    ∃ w : _ → ℕ, ∀ j, F.quotientModel.filtration.layer j =
      Submodule.span ℚ (F.quotientModel.basis '' {i | j ≤ w i}) := by
  classical
  refine ⟨quotientFinWeight (squareFinWeight F.weight)
    {i | s + 1 ≤ squareFinWeight F.weight i}, ?_⟩
  exact D.filtration.squareFiltration.topQuotientModel_basis_layers
    (D.filtration.squareFinBasis F.basis F.weight (F.layers 2)) (squareFinWeight F.weight)
    (D.filtration.squareFinBasis_layers F.basis F.weight F.layers)
    (D.filtration.squareLattice D.lattice) F.grid F.grid_pos F.inner F.outer

end SquareModelData
end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.PositiveShiftBasis

open Module NilpotentLieFiltration CircleFourier
open scoped TensorProduct BigOperators NNReal

attribute [local instance] PositiveShiftBasis.lie PositiveShiftBasis.algebra
  PositiveShiftBasis.topology PositiveShiftBasis.topologicalAdd
  PositiveShiftBasis.continuousSMul PositiveShiftBasis.hausdorff

theorem exists_prescribed_lower_inputs (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {q : ℝ} {a J : ZMod N → ℝ}
      (B : PositiveShiftBasis s N q a J) {L : (Fin B.count × Bool) → Type*}
      [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {d : (Fin B.count × Bool) → ℕ}
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
      (D : ∀ i, RationalFilteredNilmanifold (L i) (s + 1) (d i))
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] (D i).filtration.squareLieSubalgebra)]
      [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] (D i).filtration.squareLieSubalgebra)]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] (D i).filtration.squareLieSubalgebra)]
      [∀ i, T2Space (ℝ ⊗[ℚ] (D i).filtration.squareLieSubalgebra)]
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] ((D i).filtration.squareLieSubalgebra ⧸
        (D i).filtration.squareFiltration.layerIdeal (s + 1)))]
      [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] ((D i).filtration.squareLieSubalgebra ⧸
        (D i).filtration.squareFiltration.layerIdeal (s + 1)))]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] ((D i).filtration.squareLieSubalgebra ⧸
        (D i).filtration.squareFiltration.layerIdeal (s + 1)))]
      [∀ i, T2Space (ℝ ⊗[ℚ] ((D i).filtration.squareLieSubalgebra ⧸
        (D i).filtration.squareFiltration.layerIdeal (s + 1)))]
      (T : ∀ i, (D i).Niltest (fun _ : Unit => 1))
      (H : Finset (ZMod N)), H ⊆ B.shifts →
      ∀ {p : ℝ}, 2 ≤ p → q ≤ p → Real.exp (-p) * N ≤ (H.card : ℝ) →
      (∀ i, (T i).ComplexityLE p) → (∀ i, (T i).normBound ≤ 1) →
      ∀ χ : ∀ i, (D i).RealGroup → CircleFourier.Circle,
      (∀ i z, z ∈ (D i).filtration.realification.subgroup (s + 1) → ∀ x,
        (T i).observable (z • x) = character (χ i z) * (T i).observable x) →
      (∀ h ∈ H, ∀ j, Real.exp (-p) ≤ ‖𝔼 n,
        (B.mode h j).evalCyclic N (fun _ => n) * (T (j, true)).evalCyclic N (fun _ => n) *
          (T (j, false)).evalCyclic N (fun _ => n + h)‖) →
      ∃ F : ∀ i, (D i).SquareModelData,
        (∀ i, (F i).fullModel.GeometryComplexityLE ((p + C) ^ C)) ∧
        (∀ i, (F i).quotientModel.GeometryComplexityLE ((p + C) ^ C)) ∧
        (∀ i j k, rationalLogHeight ((D i).basis.repr ((F i).basis j) k) ≤ (p + C) ^ C) ∧
        ∃ h₀ ∈ H, ∃ (branches : Fin B.count → Bool × Bool) (S : Finset (ZMod N)),
          S ⊆ H ∧ S.Nonempty ∧ Real.exp (-((p + C) ^ C)) * N ≤ (S.card : ℝ) ∧
          ∃ (A : ∀ j, (F (j, true)).quotientModel.Niltest (fun _ : Unit => 1))
            (R : ZMod N → ∀ j, (F (j, false)).quotientModel.Niltest (fun _ : Unit => 1))
            (η γ : ZMod N → ∀ j, (D (j, false)).RealGroup)
            (rSq : ZMod N → ∀ j,
              (D (j, false)).filtration.squareFiltration.realification.PolynomialOrbit (fun _ : Unit => 1)),
            (∀ j, (A j).normBound ≤ 1 ∧ (A j).ComplexityLE ((p + C) ^ C) ∧
              ∀ x, (A j).eval x = (T (j, true)).eval x * star ((T (j, true)).eval x)) ∧
            (∀ h j, γ h j ∈ (D (j, false)).realLattice ∧
              (∀ i, |((D (j, false)).basis.baseChange ℝ).repr (η h j).coord i| ≤ Real.exp ((p + C) ^ C)) ∧
              (∀ x : Unit → ℤ,
                (D (j, false)).filtration.realSquareFstHom
                  ((D (j, false)).filtration.squareFiltration.realification.polynomialOrbitEval
                    (fun _ => 1) x (rSq h j)) =
                    (η h j)⁻¹ * (D (j, false)).filtration.realification.polynomialOrbitEval (fun _ => 1)
                      (x + fun _ => cyclicBranchOffset h (branches j).1) (T (j, false)).orbit * (γ h j)⁻¹ ∧
                (D (j, false)).filtration.realSquareSndHom
                  ((D (j, false)).filtration.squareFiltration.realification.polynomialOrbitEval
                    (fun _ => 1) x (rSq h j)) =
                    (D (j, false)).filtration.realification.polynomialOrbitEval (fun _ => 1)
                      (x + fun _ => cyclicBranchOffset h₀ (branches j).2) (T (j, false)).orbit) ∧
              (R h j).orbit = (D (j, false)).filtration.squareFiltration.realQuotientPolynomialOrbit
                ((D (j, false)).filtration.squareFiltration.layerIdeal (s + 1)) (t := s) le_rfl (rSq h j) ∧
              (R h j).normBound ≤ 1 ∧ (R h j).ComplexityLE ((p + C) ^ C) ∧
              ∀ x, (R h j).eval x =
                (T (j, false)).eval (x + fun _ => cyclicBranchOffset h (branches j).1) *
                  star ((T (j, false)).eval (x + fun _ => cyclicBranchOffset h₀ (branches j).2))) ∧
            ∀ h ∈ S, ∀ j, ∃ start len : ℕ, 0 < len ∧ start + len ≤ N ∧
              2 * ((len : ℤ) - 1) < N ∧ Real.exp (-((p + C) ^ C)) * N ≤ (len : ℝ) ∧
              Real.exp (-((p + C) ^ C)) ≤
                ‖𝔼 x ∈ translatedIntegerBox (fun _ : Unit => (start : ℤ)) (fun _ => len),
                  (B.mode h j).eval x * star ((B.mode h₀ j).eval x) * (A j).eval x * (R h j).eval x‖ := by
  classical
  obtain ⟨c, _, hfamily⟩ := RationalFilteredNilmanifold.exists_controlled_prescribed_square_family s
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((X + Polynomial.C c) ^ c + (X + 2) ^ 3 + X + 2)
  refine ⟨C, hC, ?_⟩
  intro N _ q a J B L _ _ d _ _ _ _ D _ _ _ _ _ _ _ _ T H hH p hp hqp hsize hTc hTn χ hvert hcorr
  have hp0 : 0 ≤ p := by linarith
  have hbud : (p + c) ^ c + (p + 2) ^ 3 + p + 2 ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp0
  have hc0 : 0 ≤ (p + c) ^ c := by positivity
  have hi0 : 0 ≤ (p + 2) ^ 3 := by positivity
  have hcC : (p + c) ^ c ≤ (p + C) ^ C := by linarith
  have hiC : (p + 2) ^ 3 ≤ (p + C) ^ C := by linarith
  obtain ⟨b, v, hF, M, hM, hin, hout, hb, hV, hQ, hbuild⟩ :=
    hfamily (G := Option (ZMod N)) (σ := Unit) D hp0 (fun i => (hTc i).1)
  let F : ∀ i, (D i).SquareModelData := fun i =>
    { basis := b i, weight := v i, layers := hF i, grid := M i,
      grid_pos := hM i, inner := hin i, outer := hout i }
  obtain ⟨h₀, hh₀, branches, S, hSH, hSn, hlarge, hinterval⟩ := B.exists_native_partner_intervals
    (fun j => D (j, true)) (fun j => D (j, false))
    (fun j => T (j, true)) (fun j => T (j, false)) H hH hp hqp hsize
    (fun j => hTn (j, true)) (fun j => hTn (j, false)) hcorr
  let left : Option (ZMod N) → (Fin B.count × Bool) → Unit → ℤ := fun h i =>
    match h with
    | none => 0
    | some h => if i.2 then 0 else fun _ => cyclicBranchOffset h (branches i.1).1
  let right : Option (ZMod N) → (Fin B.count × Bool) → Unit → ℤ := fun h i =>
    match h with
    | none => 0
    | some _ => if i.2 then 0 else fun _ => cyclicBranchOffset h₀ (branches i.1).2
  obtain ⟨η, γ, rSq, U, hdata⟩ := hbuild (fun _ => 1) (fun _ => by norm_num) T hTc χ hvert left right
  let A : ∀ j, (F (j, true)).quotientModel.Niltest (fun _ : Unit => 1) := fun j => U none (j, true)
  let R : ZMod N → ∀ j, (F (j, false)).quotientModel.Niltest (fun _ : Unit => 1) :=
    fun h j => U (some h) (j, false)
  have hAval (j) (x) : (A j).eval x = (T (j, true)).eval x * star ((T (j, true)).eval x) := by
    change (U none (j, true)).eval x = _
    simpa only [left, right, add_zero] using (hdata none (j, true)).2.2.2.2.2.2 x
  have hRval (h j) (x) : (R h j).eval x =
      (T (j, false)).eval (x + fun _ => cyclicBranchOffset h (branches j).1) *
        star ((T (j, false)).eval (x + fun _ => cyclicBranchOffset h₀ (branches j).2)) := by
    change (U (some h) (j, false)).eval x = _
    simpa only [left, right, Bool.false_eq_true, ↓reduceIte] using
      (hdata (some h) (j, false)).2.2.2.2.2.2 x
  refine ⟨F, ?_, ?_, (fun i j k => (hb i j k).trans hcC), h₀, hh₀, branches, S, hSH, hSn, ?_,
    A, R, (fun h j => η (some h) (j, false)), (fun h j => γ (some h) (j, false)),
    (fun h j => rSq (some h) (j, false)), ?_, ?_, ?_⟩
  · exact fun i => (hV i).mono (F i).fullModel hcC
  · exact fun i => (hQ i).mono (F i).quotientModel hcC
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hiC))
      (Nat.cast_nonneg N)).trans hlarge
  · intro j
    obtain ⟨_, _, _, _, hn, hc, _⟩ := hdata none (j, true)
    refine ⟨?_, hc.mono hcC, hAval j⟩
    change (U none (j, true)).normBound ≤ 1
    rw [hn]
    exact pow_le_one₀ (by positivity) (hTn (j, true))
  · intro h j
    obtain ⟨hγ, hη, hnorm, hOrbit, hn, hc, _⟩ := hdata (some h) (j, false)
    refine ⟨hγ, (fun i => (hη i).trans (Real.exp_le_exp.mpr hcC)), ?_, hOrbit, ?_, hc.mono hcC, hRval h j⟩
    · simpa only [left, right, Bool.false_eq_true, ↓reduceIte] using hnorm
    · change (U (some h) (j, false)).normBound ≤ 1
      rw [hn]
      exact pow_le_one₀ (by positivity) (hTn (j, false))
  · intro h hh j
    obtain ⟨start, len, hlen, hbound, hshort, hvol, hbias⟩ := hinterval h hh j
    refine ⟨start, len, hlen, hbound, hshort, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hiC))
        (Nat.cast_nonneg N)).trans hvol
    · simp only [hAval, hRval]
      exact (Real.exp_le_exp.mpr (neg_le_neg hiC)).trans hbias

end Erdos3.PositiveShiftBasis

end

section

universe u

namespace Erdos3.PositiveShiftBasis

open Module NilpotentLieFiltration CircleFourier
open scoped TensorProduct BigOperators

attribute [local instance] PositiveShiftBasis.lie PositiveShiftBasis.algebra
  PositiveShiftBasis.topology PositiveShiftBasis.topologicalAdd
  PositiveShiftBasis.continuousSMul PositiveShiftBasis.hausdorff

def PrescribedCommonFactorizationSpec (s C : ℕ) : Prop :=
    ∀ {N : ℕ} [NeZero N] {q : ℝ} {a J : ZMod N → ℝ}
      (B : PositiveShiftBasis.{u} s N q a J) (w : Fin B.dim → ℕ),
      (∀ k, B.model.filtration.layer k = Submodule.span ℚ (B.model.basis '' {i | k ≤ w i})) →
      ∀ {L : (Fin B.count × Bool) → Type u}
        [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {d : (Fin B.count × Bool) → ℕ}
        [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
        [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
        (D : ∀ i, RationalFilteredNilmanifold (L i) (s + 1) (d i))
        [∀ i, TopologicalSpace (ℝ ⊗[ℚ] (D i).filtration.squareLieSubalgebra)]
        [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] (D i).filtration.squareLieSubalgebra)]
        [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] (D i).filtration.squareLieSubalgebra)]
        [∀ i, T2Space (ℝ ⊗[ℚ] (D i).filtration.squareLieSubalgebra)]
        [∀ i, TopologicalSpace (ℝ ⊗[ℚ] ((D i).filtration.squareLieSubalgebra ⧸
          (D i).filtration.squareFiltration.layerIdeal (s + 1)))]
        [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] ((D i).filtration.squareLieSubalgebra ⧸
          (D i).filtration.squareFiltration.layerIdeal (s + 1)))]
        [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] ((D i).filtration.squareLieSubalgebra ⧸
          (D i).filtration.squareFiltration.layerIdeal (s + 1)))]
        [∀ i, T2Space (ℝ ⊗[ℚ] ((D i).filtration.squareLieSubalgebra ⧸
          (D i).filtration.squareFiltration.layerIdeal (s + 1)))]
        (T : ∀ i, (D i).Niltest (fun _ : Unit => 1)) (H : Finset (ZMod N)),
      H ⊆ B.shifts → ∀ {p : ℝ}, 2 ≤ p → q ≤ p → Real.exp (-p) * N ≤ (H.card : ℝ) →
      (∀ i, (T i).ComplexityLE p) → (∀ i, (T i).normBound ≤ 1) →
      ∀ χ : ∀ i, (D i).RealGroup → CircleFourier.Circle,
      (∀ i z, z ∈ (D i).filtration.realification.subgroup (s + 1) → ∀ x,
        (T i).observable (z • x) = character (χ i z) * (T i).observable x) →
      (∀ h ∈ H, ∀ j, Real.exp (-p) ≤ ‖𝔼 n,
        (B.mode h j).evalCyclic N (fun _ => n) * (T (j, true)).evalCyclic N (fun _ => n) *
          (T (j, false)).evalCyclic N (fun _ => n + h)‖) →
      Real.exp ((p + C) ^ C) ≤ N →
      ∃ F : ∀ i, (D i).SquareModelData,
        (∀ i, (F i).fullModel.GeometryComplexityLE ((p + C) ^ C)) ∧
        (∀ i, (F i).quotientModel.GeometryComplexityLE ((p + C) ^ C)) ∧
        (∀ i j k, rationalLogHeight ((D i).basis.repr ((F i).basis j) k) ≤ (p + C) ^ C) ∧
        ∃ h₀ ∈ H, ∃ branches : Fin B.count → Bool × Bool,
          ∃ (A : ∀ j, (F (j, true)).quotientModel.Niltest (fun _ : Unit => 1))
            (R : ZMod N → ∀ j, (F (j, false)).quotientModel.Niltest (fun _ : Unit => 1))
            (η γ : ZMod N → ∀ j, (D (j, false)).RealGroup)
            (rSq : ZMod N → ∀ j,
              (D (j, false)).filtration.squareFiltration.realification.PolynomialOrbit (fun _ : Unit => 1)),
            (∀ j, (A j).normBound ≤ 1 ∧ (A j).ComplexityLE ((p + C) ^ C) ∧
              ∀ x, (A j).eval x = (T (j, true)).eval x * star ((T (j, true)).eval x)) ∧
            (∀ h j, γ h j ∈ (D (j, false)).realLattice ∧
              (∀ i, |((D (j, false)).basis.baseChange ℝ).repr (η h j).coord i| ≤ Real.exp ((p + C) ^ C)) ∧
              (∀ x : Unit → ℤ,
                (D (j, false)).filtration.realSquareFstHom
                  ((D (j, false)).filtration.squareFiltration.realification.polynomialOrbitEval
                    (fun _ => 1) x (rSq h j)) =
                    (η h j)⁻¹ * (D (j, false)).filtration.realification.polynomialOrbitEval (fun _ => 1)
                      (x + fun _ => cyclicBranchOffset h (branches j).1) (T (j, false)).orbit * (γ h j)⁻¹ ∧
                (D (j, false)).filtration.realSquareSndHom
                  ((D (j, false)).filtration.squareFiltration.realification.polynomialOrbitEval
                    (fun _ => 1) x (rSq h j)) =
                    (D (j, false)).filtration.realification.polynomialOrbitEval (fun _ => 1)
                      (x + fun _ => cyclicBranchOffset h₀ (branches j).2) (T (j, false)).orbit) ∧
              (R h j).orbit = (D (j, false)).filtration.squareFiltration.realQuotientPolynomialOrbit
                ((D (j, false)).filtration.squareFiltration.layerIdeal (s + 1)) (t := s) le_rfl (rSq h j) ∧
              (R h j).normBound ≤ 1 ∧ (R h j).ComplexityLE ((p + C) ^ C) ∧
              ∀ x, (R h j).eval x =
                (T (j, false)).eval (x + fun _ => cyclicBranchOffset h (branches j).1) *
                  star ((T (j, false)).eval (x + fun _ => cyclicBranchOffset h₀ (branches j).2))) ∧
            Nonempty (B.CommonFactorization (fun j => (F (j, true)).quotientModel)
              (fun j => (F (j, false)).quotientModel) A R h₀ H ((p + C) ^ C))

end Erdos3.PositiveShiftBasis

end

section

namespace Erdos3.PositiveShiftBasis

open Module RationalFilteredNilmanifold NilpotentLieFiltration
open scoped TensorProduct BigOperators

attribute [local instance] PositiveShiftBasis.lie PositiveShiftBasis.algebra
  PositiveShiftBasis.topology PositiveShiftBasis.topologicalAdd
  PositiveShiftBasis.continuousSMul PositiveShiftBasis.hausdorff
attribute [local instance_reducible] optionLieSpace

def FactoredPositiveShiftContradictionSpec (s Dexp : ℕ) (epsilon : ℝ) : Prop :=
    ∀ {N : ℕ} [NeZero N] {q : ℝ} {f₁ f₂ weight : ZMod N → ℝ}
      (B : PositiveShiftBasis.{0} (s + 1) N q (fun n => f₁ n - (1 + epsilon) * f₂ n) weight)
      {L M : Fin B.count → Type}
      [∀ j, LieRing (L j)] [∀ j, LieAlgebra ℚ (L j)]
      [∀ j, LieRing (M j)] [∀ j, LieAlgebra ℚ (M j)] {d e : Fin B.count → ℕ}
      [∀ j, TopologicalSpace (ℝ ⊗[ℚ] L j)] [∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] L j)]
      [∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] L j)] [∀ j, T2Space (ℝ ⊗[ℚ] L j)]
      [∀ j, TopologicalSpace (ℝ ⊗[ℚ] M j)] [∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] M j)]
      [∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] M j)] [∀ j, T2Space (ℝ ⊗[ℚ] M j)]
      (D : ∀ j, RationalFilteredNilmanifold (L j) (s + 1) (d j))
      (E : ∀ j, RationalFilteredNilmanifold (M j) (s + 1 + 1) (e j))
      [∀ j, TopologicalSpace (ℝ ⊗[ℚ] (E j).filtration.squareLieSubalgebra)]
      [∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] (E j).filtration.squareLieSubalgebra)]
      [∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] (E j).filtration.squareLieSubalgebra)]
      [∀ j, T2Space (ℝ ⊗[ℚ] (E j).filtration.squareLieSubalgebra)]
      [∀ j, TopologicalSpace (ℝ ⊗[ℚ] ((E j).filtration.squareLieSubalgebra ⧸
        (E j).filtration.squareFiltration.layerIdeal (s + 1 + 1)))]
      [∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] ((E j).filtration.squareLieSubalgebra ⧸
        (E j).filtration.squareFiltration.layerIdeal (s + 1 + 1)))]
      [∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] ((E j).filtration.squareLieSubalgebra ⧸
        (E j).filtration.squareFiltration.layerIdeal (s + 1 + 1)))]
      [∀ j, T2Space (ℝ ⊗[ℚ] ((E j).filtration.squareLieSubalgebra ⧸
        (E j).filtration.squareFiltration.layerIdeal (s + 1 + 1)))]
      (Y : ∀ j, (E j).SquareModelData)
      (A : ∀ j, (D j).Niltest (fun _ : Unit => 1))
      (R : ZMod N → ∀ j, (Y j).quotientModel.Niltest (fun _ : Unit => 1))
      (anchor : ZMod N) (H : Finset (ZMod N)) {p : ℝ}
      (F : B.CommonFactorization D (fun j => (Y j).quotientModel) A R anchor H p),
      H ⊆ B.shifts → 2 ≤ p → q ≤ p →
      (∀ j, (D j).GeometryComplexityLE p) → (∀ j, (E j).GeometryComplexityLE p) →
      (∀ j, (Y j).fullModel.GeometryComplexityLE p) →
      (∀ j, (Y j).quotientModel.GeometryComplexityLE p) →
      (∀ j i k, rationalLogHeight ((E j).basis.repr ((Y j).basis i) k) ≤ p) →
      ∀ (g₀ : ∀ j, (E j).filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
        (branches : Fin B.count → Bool × Bool)
        (η γ : ZMod N → ∀ j, (E j).RealGroup)
        (rSq : ZMod N → ∀ j,
          (E j).filtration.squareFiltration.realification.PolynomialOrbit (fun _ : Unit => 1)),
        (∀ h ∈ F.shifts, ∀ j, γ h j ∈ (E j).realLattice) →
        (∀ h ∈ F.shifts, ∀ j i, |((E j).basis.baseChange ℝ).repr (η h j).coord i| ≤ Real.exp p) →
        (∀ h ∈ F.shifts, ∀ j (x : Unit → ℤ),
          (E j).filtration.realSquareFstHom
            ((E j).filtration.squareFiltration.realification.polynomialOrbitEval
              (fun _ => 1) x (rSq h j)) =
              (η h j)⁻¹ * (E j).filtration.realification.polynomialOrbitEval (fun _ => 1)
                (x + fun _ => cyclicBranchOffset h (branches j).1) (g₀ j) * (γ h j)⁻¹ ∧
          (E j).filtration.realSquareSndHom
            ((E j).filtration.squareFiltration.realification.polynomialOrbitEval
              (fun _ => 1) x (rSq h j)) =
              (E j).filtration.realification.polynomialOrbitEval (fun _ => 1)
                (x + fun _ => cyclicBranchOffset anchor (branches j).2) (g₀ j)) →
        (∀ h ∈ F.shifts, ∀ j, (R h j).orbit =
          (E j).filtration.squareFiltration.realQuotientPolynomialOrbit
            ((E j).filtration.squareFiltration.layerIdeal (s + 1 + 1)) (t := s + 1) le_rfl (rSq h j)) →
        Odd N → Real.exp ((productExpansionBudget p + 2) ^ Dexp) ≤ N →
        (∀ n, 0 ≤ f₁ n ∧ f₁ n ≤ Real.exp p) →
        (∀ n, 0 ≤ f₂ n ∧ f₂ n ≤ Real.exp p) →
        (∀ n, 0 ≤ weight n ∧ weight n ≤ Real.exp p) →
        CyclicNiltestUpperComparison.{0} (s + 2) N ((productExpansionBudget p + 2) ^ Dexp)
          (Real.exp (-((productExpansionBudget p + 2) ^ Dexp))) f₁ f₂ → False

end Erdos3.PositiveShiftBasis

end

section

namespace Erdos3.PositiveShiftBasis

open Module NilpotentLieFiltration CircleFourier
open scoped TensorProduct BigOperators

attribute [local instance] PositiveShiftBasis.lie PositiveShiftBasis.algebra
  PositiveShiftBasis.topology PositiveShiftBasis.topologicalAdd
  PositiveShiftBasis.continuousSMul PositiveShiftBasis.hausdorff

def NativePartnerContradictionSpec (s C : ℕ) (epsilon : ℝ) : Prop :=
    ∀ {N : ℕ} [NeZero N] {q : ℝ} {f₁ f₂ weight : ZMod N → ℝ}
      (B : PositiveShiftBasis.{0} (s + 1) N q (fun n => f₁ n - (1 + epsilon) * f₂ n) weight) (w : Fin B.dim → ℕ),
      (∀ k, B.model.filtration.layer k = Submodule.span ℚ (B.model.basis '' {i | k ≤ w i})) →
      ∀ {L : (Fin B.count × Bool) → Type}
        [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {d : (Fin B.count × Bool) → ℕ}
        [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
        [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
        (D : ∀ i, RationalFilteredNilmanifold (L i) (s + 1 + 1) (d i))
        [∀ i, TopologicalSpace (ℝ ⊗[ℚ] (D i).filtration.squareLieSubalgebra)]
        [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] (D i).filtration.squareLieSubalgebra)]
        [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] (D i).filtration.squareLieSubalgebra)]
        [∀ i, T2Space (ℝ ⊗[ℚ] (D i).filtration.squareLieSubalgebra)]
        [∀ i, TopologicalSpace (ℝ ⊗[ℚ] ((D i).filtration.squareLieSubalgebra ⧸
          (D i).filtration.squareFiltration.layerIdeal (s + 1 + 1)))]
        [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] ((D i).filtration.squareLieSubalgebra ⧸
          (D i).filtration.squareFiltration.layerIdeal (s + 1 + 1)))]
        [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] ((D i).filtration.squareLieSubalgebra ⧸
          (D i).filtration.squareFiltration.layerIdeal (s + 1 + 1)))]
        [∀ i, T2Space (ℝ ⊗[ℚ] ((D i).filtration.squareLieSubalgebra ⧸
          (D i).filtration.squareFiltration.layerIdeal (s + 1 + 1)))]
        (T : ∀ i, (D i).Niltest (fun _ : Unit => 1)) (H : Finset (ZMod N)),
      H ⊆ B.shifts → ∀ {p : ℝ}, 2 ≤ p → q ≤ p → Real.exp (-p) * N ≤ (H.card : ℝ) →
      (∀ i, (T i).ComplexityLE p) → (∀ i, (T i).normBound ≤ 1) →
      ∀ χ : ∀ i, (D i).RealGroup → CircleFourier.Circle,
      (∀ i z, z ∈ (D i).filtration.realification.subgroup (s + 1 + 1) → ∀ x,
        (T i).observable (z • x) = character (χ i z) * (T i).observable x) →
      (∀ h ∈ H, ∀ j, Real.exp (-p) ≤ ‖𝔼 n,
        (B.mode h j).evalCyclic N (fun _ => n) * (T (j, true)).evalCyclic N (fun _ => n) *
          (T (j, false)).evalCyclic N (fun _ => n + h)‖) →
      Odd N → Real.exp ((p + C) ^ C) ≤ N →
      (∀ n, 0 ≤ f₁ n ∧ f₁ n ≤ Real.exp p) →
      (∀ n, 0 ≤ f₂ n ∧ f₂ n ≤ Real.exp p) →
      (∀ n, 0 ≤ weight n ∧ weight n ≤ Real.exp p) →
      CyclicNiltestUpperComparison.{0} (s + 2) N ((p + C) ^ C)
        (Real.exp (-((p + C) ^ C))) f₁ f₂ → False

end Erdos3.PositiveShiftBasis

end

section

namespace Erdos3.PositiveShiftBasis

open Module NilpotentLieFiltration CircleFourier
open scoped TensorProduct BigOperators

attribute [local instance] PositiveShiftBasis.lie PositiveShiftBasis.algebra
  PositiveShiftBasis.topology PositiveShiftBasis.topologicalAdd
  PositiveShiftBasis.continuousSMul PositiveShiftBasis.hausdorff

def NativePartnerPairContradictionSpec (s C : ℕ) (epsilon : ℝ) : Prop :=
    ∀ {N : ℕ} [NeZero N] {q : ℝ} {f₁ f₂ weight : ZMod N → ℝ}
      (B : PositiveShiftBasis.{0} (s + 1) N q (fun n => f₁ n - (1 + epsilon) * f₂ n) weight)
      (w : Fin B.dim → ℕ),
      (∀ k, B.model.filtration.layer k = Submodule.span ℚ (B.model.basis '' {i | k ≤ w i})) →
      ∀ {L M : Fin B.count → Type}
        [∀ j, LieRing (L j)] [∀ j, LieAlgebra ℚ (L j)]
        [∀ j, LieRing (M j)] [∀ j, LieAlgebra ℚ (M j)] {d e : Fin B.count → ℕ}
        [∀ j, TopologicalSpace (ℝ ⊗[ℚ] L j)] [∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] L j)]
        [∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] L j)] [∀ j, T2Space (ℝ ⊗[ℚ] L j)]
        [∀ j, TopologicalSpace (ℝ ⊗[ℚ] M j)] [∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] M j)]
        [∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] M j)] [∀ j, T2Space (ℝ ⊗[ℚ] M j)]
        (D : ∀ j, RationalFilteredNilmanifold (L j) (s + 1 + 1) (d j))
        (E : ∀ j, RationalFilteredNilmanifold (M j) (s + 1 + 1) (e j))
        (V : ∀ j, (D j).Niltest (fun _ : Unit => 1))
        (W : ∀ j, (E j).Niltest (fun _ : Unit => 1)) (H : Finset (ZMod N)),
      H ⊆ B.shifts → ∀ {p : ℝ}, 2 ≤ p → q ≤ p → Real.exp (-p) * N ≤ (H.card : ℝ) →
      (∀ j, (V j).ComplexityLE p) → (∀ j, (W j).ComplexityLE p) →
      (∀ j, (V j).normBound ≤ 1) → (∀ j, (W j).normBound ≤ 1) →
      ∀ (χ : ∀ j, (D j).RealGroup → CircleFourier.Circle)
        (χ' : ∀ j, (E j).RealGroup → CircleFourier.Circle),
      (∀ j z, z ∈ (D j).filtration.realification.subgroup (s + 1 + 1) → ∀ x,
        (V j).observable (z • x) = character (χ j z) * (V j).observable x) →
      (∀ j z, z ∈ (E j).filtration.realification.subgroup (s + 1 + 1) → ∀ x,
        (W j).observable (z • x) = character (χ' j z) * (W j).observable x) →
      (∀ h ∈ H, ∀ j, Real.exp (-p) ≤ ‖𝔼 n,
        (B.mode h j).evalCyclic N (fun _ => n) * (V j).evalCyclic N (fun _ => n) *
          (W j).evalCyclic N (fun _ => n + h)‖) →
      Odd N → Real.exp ((p + C) ^ C) ≤ N →
      (∀ n, 0 ≤ f₁ n ∧ f₁ n ≤ Real.exp p) →
      (∀ n, 0 ≤ f₂ n ∧ f₂ n ≤ Real.exp p) →
      (∀ n, 0 ≤ weight n ∧ weight n ≤ Real.exp p) →
      CyclicNiltestUpperComparison.{0} (s + 2) N ((p + C) ^ C)
        (Real.exp (-((p + C) ^ C))) f₁ f₂ → False

end Erdos3.PositiveShiftBasis

end

section

namespace Erdos3.PositiveShiftBasis

open Module
open scoped TensorProduct BigOperators

attribute [local instance] PositiveShiftBasis.lie PositiveShiftBasis.algebra
  PositiveShiftBasis.topology PositiveShiftBasis.topologicalAdd
  PositiveShiftBasis.continuousSMul PositiveShiftBasis.hausdorff

def TwoSiteModelContradictionSpec (s C : ℕ) (epsilon : ℝ) : Prop :=
    ∀ {N : ℕ} [NeZero N] {q : ℝ} {f₁ f₂ weight : ZMod N → ℝ}
      (B : PositiveShiftBasis.{0} (s + 1) N q (fun n => f₁ n - (1 + epsilon) * f₂ n) weight)
      (w : Fin B.dim → ℕ),
      (∀ k, B.model.filtration.layer k = Submodule.span ℚ (B.model.basis '' {i | k ≤ w i})) →
      ∀ {I : Type} {K : I → Type} [Fintype I] [∀ i, Fintype (K i)]
        {L : I → Type} {M : ∀ i, K i → Type}
        [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
        [∀ i k, LieRing (M i k)] [∀ i k, LieAlgebra ℚ (M i k)]
        [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
        [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
        [∀ i k, TopologicalSpace (ℝ ⊗[ℚ] M i k)] [∀ i k, IsTopologicalAddGroup (ℝ ⊗[ℚ] M i k)]
        [∀ i k, ContinuousSMul ℝ (ℝ ⊗[ℚ] M i k)] [∀ i k, T2Space (ℝ ⊗[ℚ] M i k)]
        {d : I → ℕ} {e : ∀ i, K i → ℕ}
        (D : ∀ i, RationalFilteredNilmanifold (L i) (s + 1 + 1) (d i))
        (E : ∀ i k, RationalFilteredNilmanifold (M i k) (s + 1 + 1) (e i k))
        (Q : ∀ i, (D i).Niltest (fun _ : Unit => 1))
        (R : ∀ i k, (E i k).Niltest (fun _ : Unit => 1))
        (ea : ZMod N → ℂ) (eb : I → ZMod N → ℂ) (c : I → ℂ) (b : ∀ i, K i → ℂ),
      (∀ n, ((f₁ n - (1 + epsilon) * f₂ n : ℝ) : ℂ) =
        (∑ i, c i * (Q i).evalCyclic N (fun _ => n)) + ea n) →
      (∀ i n, (weight n : ℂ) = (∑ k, b i k * (R i k).evalCyclic N (fun _ => n)) + eb i n) →
      ∀ {p : ℝ}, 2 ≤ p → q ≤ p →
      (∑ i, ‖c i‖) ≤ Real.exp p → (∀ i, (∑ k, ‖b i k‖) ≤ Real.exp p) →
      (∀ i, (Q i).ComplexityLE p) → (∀ i k, (R i k).ComplexityLE p) →
      (∀ i, (Q i).normBound ≤ 1) → (∀ i k, (R i k).normBound ≤ 1) →
      (shiftTestingSeminorm (fun n => (weight n : ℂ)) B.testingFamily ea +
        ∑ i, ‖c i‖ * shiftTestingSeminorm (fun n => (Q i).evalCyclic N (fun _ => n))
          (translatedTestFamily B.testingFamily) (eb i) ≤ Real.exp (-(2 * q + 2))) →
      (Fintype.card (Sigma K) : ℝ) ≤ Real.exp p →
      Odd N → Real.exp ((p + C) ^ C) ≤ N →
      (∀ n, 0 ≤ f₁ n ∧ f₁ n ≤ Real.exp p) →
      (∀ n, 0 ≤ f₂ n ∧ f₂ n ≤ Real.exp p) →
      (∀ n, 0 ≤ weight n ∧ weight n ≤ Real.exp p) →
      CyclicNiltestUpperComparison.{0} (s + 2) N ((p + C) ^ C)
        (Real.exp (-((p + C) ^ C))) f₁ f₂ → False

end Erdos3.PositiveShiftBasis

end

section

namespace Erdos3.PositiveShiftBasis

open Module
open scoped TensorProduct BigOperators

attribute [local instance] PositiveShiftBasis.lie PositiveShiftBasis.algebra
  PositiveShiftBasis.topology PositiveShiftBasis.topologicalAdd
  PositiveShiftBasis.continuousSMul PositiveShiftBasis.hausdorff

def NativeDetectorContradictionSpec (s C : ℕ) (epsilon : ℝ) : Prop :=
  ∀ {N : ℕ} [NeZero N] {q : ℝ} {f₁ f₂ weight : ZMod N → ℝ}
    (B : PositiveShiftBasis.{0} (s + 1) N q (fun n => f₁ n - (1 + epsilon) * f₂ n) weight)
    (w : Fin B.dim → ℕ),
    (∀ k, B.model.filtration.layer k = Submodule.span ℚ (B.model.basis '' {i | k ≤ w i})) →
    ∀ {p p₁ p₂ K M beta₁ beta₂ : ℝ},
      2 ≤ p → 2 ≤ p₁ → 2 ≤ p₂ → q ≤ p → p₁ ≤ p → p₂ ≤ p →
      0 < K → 0 < M → 0 < beta₁ → 0 < beta₂ →
      (∀ n, ‖((f₁ n - (1 + epsilon) * f₂ n : ℝ) : ℂ)‖ ≤ M) →
      (∀ n, ‖(weight n : ℂ)‖ ≤ K) →
      2 / beta₁ ≤ Real.exp p → 2 / beta₂ ≤ Real.exp p →
      let eta := Real.exp (-(2 * q + 2))
      (1 + 4 * K ^ 2 / (beta₁ ^ 2 * (eta / 4) ^ 2)) *
        (1 + 4 / (beta₂ ^ 2 * (eta * beta₁ / 8) ^ 2)) ≤ Real.exp p →
      NativeModelDetector (s + 1 + 1) N p₁
        (shiftTestingSeminorm (fun n => (weight n : ℂ)) B.testingFamily) K M beta₁ (eta / 4) →
      (∀ f ∈ nativeCyclicFunctions (s + 1 + 1) N p₁,
        NativeModelDetector (s + 1 + 1) N p₂
          (shiftTestingSeminorm f (translatedTestFamily B.testingFamily))
          1 K beta₂ (eta * beta₁ / 8)) →
      Odd N → Real.exp ((p + C) ^ C) ≤ N →
      (∀ n, 0 ≤ f₁ n ∧ f₁ n ≤ Real.exp p) →
      (∀ n, 0 ≤ f₂ n ∧ f₂ n ≤ Real.exp p) →
      (∀ n, 0 ≤ weight n ∧ weight n ≤ Real.exp p) →
      CyclicNiltestUpperComparison.{0} (s + 2) N ((p + C) ^ C)
        (Real.exp (-((p + C) ^ C))) f₁ f₂ → False

end Erdos3.PositiveShiftBasis

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FactoredPositiveShiftContradiction
noncomputable section
namespace OAI


namespace Erdos3

open scoped BigOperators

theorem exists_avoiding_exceptional_family {G K : Type*} [Fintype G] [Nonempty G]
    [Fintype K] (H : Finset G) (E : K → Finset G) {sigma eta : ℝ}
    (hH : sigma * Fintype.card G ≤ (H.card : ℝ))
    (hE : ∀ k, ((E k).card : ℝ) ≤ eta * Fintype.card G)
    (hsmall : (Fintype.card K : ℝ) * eta < sigma) :
    ∃ h ∈ H, ∀ k, h ∉ E k := by
  classical
  by_contra hnone
  push Not at hnone
  have hcover : H ⊆ Finset.univ.biUnion E := by
    intro h hh
    obtain ⟨k, hk⟩ := hnone h hh
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hk⟩
  have hbound : (H.card : ℝ) ≤ (Fintype.card K : ℝ) * (eta * Fintype.card G) := by
    calc
      _ ≤ ((Finset.univ.biUnion E).card : ℝ) := by exact_mod_cast Finset.card_le_card hcover
      _ ≤ ((∑ k, (E k).card : ℕ) : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ = ∑ k, ((E k).card : ℝ) := by simp
      _ ≤ ∑ _k : K, eta * Fintype.card G := Finset.sum_le_sum (fun k _ => hE k)
      _ = _ := by simp
  have hcard : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hstrict := mul_lt_mul_of_pos_right hsmall hcard
  nlinarith only [hH, hbound, hstrict]

end Erdos3


namespace Erdos3

open scoped BigOperators

theorem abs_expect_mul_le_cap {G : Type*} [Fintype G]
    (w e : G → ℝ) {M : ℝ} (hw : ∀ x, |w x| ≤ M) :
    |𝔼 x, w x * e x| ≤ M * (𝔼 x, |e x|) := by
  rw [Finset.mul_expect]
  apply (Finset.abs_expect_le _ _).trans
  apply Finset.expect_le_expect
  intro x _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hw x) (abs_nonneg _)

theorem signed_shift_weight_bound {f g J p epsilon : ℝ}
    (hf : 0 ≤ f ∧ f ≤ Real.exp p) (hg : 0 ≤ g ∧ g ≤ Real.exp p)
    (hJ : 0 ≤ J ∧ J ≤ Real.exp p) (hepsilon : 0 ≤ epsilon) (hepsilon1 : epsilon ≤ 1) :
    |(f - (1 + epsilon) * g) * J| ≤ 3 * Real.exp (2 * p) := by
  have hnonneg : 0 ≤ (1 + epsilon) * g := mul_nonneg (by linarith) hg.1
  have hupper := mul_le_mul_of_nonneg_right (show 1 + epsilon ≤ 2 by linarith) hg.1
  have habs : |f - (1 + epsilon) * g| ≤ 3 * Real.exp p :=
    abs_le.mpr ⟨by nlinarith [Real.exp_pos p], by nlinarith [Real.exp_pos p]⟩
  rw [abs_mul, abs_of_nonneg hJ.1]
  calc
    _ ≤ (3 * Real.exp p) * Real.exp p :=
      mul_le_mul habs hJ.2 hJ.1 (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.exp_add, show p + p = 2 * p by ring]

theorem fixed_list_error_cost {G : Type*} [Fintype G]
    (w e : G → ℝ) {p delta : ℝ}
    (hw : ∀ x, |w x| ≤ 3 * Real.exp (2 * p))
    (he : (𝔼 x, |e x|) ≤ delta * Real.exp (-2 * p) / 6) :
    (𝔼 x, w x * e x) ≤ delta / 2 := by
  have hexp : Real.exp (2 * p) * Real.exp (-2 * p) = 1 := by
    rw [← Real.exp_add]
    rw [show 2 * p + -2 * p = (0 : ℝ) by ring, Real.exp_zero]
  calc
    _ ≤ |𝔼 x, w x * e x| := le_abs_self _
    _ ≤ (3 * Real.exp (2 * p)) * (𝔼 x, |e x|) := abs_expect_mul_le_cap w e hw
    _ ≤ (3 * Real.exp (2 * p)) * (delta * Real.exp (-2 * p) / 6) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = (delta / 2) * (Real.exp (2 * p) * Real.exp (-2 * p)) := by ring
    _ = delta / 2 := by rw [hexp, mul_one]

theorem larger_slack_weighted_term_le {f g J A B C epsilon : ℝ}
    (hg : 0 ≤ g) (hJ : 0 ≤ J) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hepsilon : 0 ≤ epsilon) :
    (f - (1 + epsilon) * g) * J * (A * B * C) ≤
      (f * A - (1 + epsilon / 2) * (g * A)) * (J * B) * C := by
  have hbase : f - (1 + epsilon) * g ≤ f - (1 + epsilon / 2) * g := by
    nlinarith [mul_nonneg hepsilon hg]
  have hw : 0 ≤ J * A * B * C := by positivity
  calc
    _ = (f - (1 + epsilon) * g) * (J * A * B * C) := by ring
    _ ≤ (f - (1 + epsilon / 2) * g) * (J * A * B * C) :=
      mul_le_mul_of_nonneg_right hbase hw
    _ = _ := by ring

end Erdos3


namespace Erdos3

theorem partition_expansion_error_small {p R E A N δ : ℝ}
    (hE : 0 ≤ E) (hA : E + R + 2 * p + 32 ≤ A)
    (hN : Real.exp A ≤ N) (hδ : Real.exp (-R) ≤ δ) :
    Real.exp E * Real.exp (-A) + 3 / N ≤ δ * Real.exp (-2 * p) / 6 := by
  let z := Real.exp (-R - 2 * p - 32)
  have hfirst : Real.exp E * Real.exp (-A) ≤ z := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hrecip : 1 / N ≤ Real.exp (-A) := by
    have hh := one_div_le_one_div_of_le (Real.exp_pos A) hN
    simpa only [one_div, Real.exp_neg] using hh
  have hsecond : 3 / N ≤ 3 * z := by
    have hh : Real.exp (-A) ≤ z := Real.exp_le_exp.mpr (by linarith)
    calc
      3 / N = 3 * (1 / N) := by ring
      _ ≤ 3 * Real.exp (-A) := mul_le_mul_of_nonneg_left hrecip (by norm_num)
      _ ≤ 3 * z := mul_le_mul_of_nonneg_left hh (by norm_num)
  have h32 : (24 : ℝ) ≤ Real.exp 32 := by linarith [Real.add_one_le_exp (32 : ℝ)]
  have hcancel : z * Real.exp 32 = Real.exp (-R) * Real.exp (-2 * p) := by
    dsimp [z]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hcap : 24 * z ≤ δ * Real.exp (-2 * p) := by
    calc
      _ ≤ z * Real.exp 32 := by nlinarith [Real.exp_pos (-R - 2 * p - 32)]
      _ = Real.exp (-R) * Real.exp (-2 * p) := hcancel
      _ ≤ δ * Real.exp (-2 * p) := mul_le_mul_of_nonneg_right hδ (Real.exp_pos _).le
  linarith

theorem exists_partition_expansion_precision (B k : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ p : ℝ, 0 ≤ p →
      (p + B) ^ B + (p + 2) ^ k + 2 * p + 32 ≤ (p + 2) ^ a := by
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨a, ha, hbound⟩ := exists_natPolynomial_fixed_power_budget
    ((X + Polynomial.C B) ^ B + (X + 2) ^ k + 2 * X + 32)
  refine ⟨a, ha, ?_⟩
  intro p hp
  simpa [X, Polynomial.eval₂_pow] using hbound p hp

theorem partition_expansion_precision_properties {p : ℝ} (hp : 0 ≤ p) (a : ℕ) :
    0 < Real.exp (-((p + 2) ^ a)) ∧ Real.exp (-((p + 2) ^ a)) ≤ 1 ∧
      1 / Real.exp (-((p + 2) ^ a)) = Real.exp ((p + 2) ^ a) := by
  refine ⟨Real.exp_pos _, ?_, ?_⟩
  · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (pow_nonneg (by linarith) _))
  · simp only [one_div, Real.exp_neg, inv_inv]

end Erdos3


namespace Erdos3

open scoped BigOperators

theorem density_parameter_le_one {G : Type*} [Fintype G] [Nonempty G]
    (H : Finset G) {sigma : ℝ} (hH : sigma * Fintype.card G ≤ (H.card : ℝ)) :
    sigma ≤ 1 := by
  have hcard : (H.card : ℝ) ≤ Fintype.card G := by exact_mod_cast Finset.card_le_univ H
  have hpos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  nlinarith

theorem positive_shift_mean_cap {G : Type*} [Fintype G] [Nonempty G]
    (f g J T : G → ℝ) {p epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (hf : ∀ n, 0 ≤ f n ∧ f n ≤ Real.exp p)
    (hg : ∀ n, 0 ≤ g n) (hJ : ∀ n, 0 ≤ J n ∧ J n ≤ Real.exp p)
    (hT : ∀ n, 0 ≤ T n ∧ T n ≤ 1) :
    (𝔼 n, (f n - (1 + epsilon) * g n) * J n * T n) ≤ Real.exp (2 * p) := by
  have hpoint (n : G) :
      (f n - (1 + epsilon) * g n) * J n * T n ≤ Real.exp (2 * p) := by
    have hsub : f n - (1 + epsilon) * g n ≤ f n :=
      sub_le_self _ (mul_nonneg (by linarith) (hg n))
    calc
      _ ≤ f n * J n * T n := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsub (hJ n).1) (hT n).1
      _ ≤ Real.exp p * Real.exp p * 1 :=
        mul_le_mul (mul_le_mul (hf n).2 (hJ n).2 (hJ n).1 (Real.exp_nonneg _))
          (hT n).2 (hT n).1 (by positivity)
      _ = _ := by rw [mul_one, ← Real.exp_add]; congr 1; ring
  exact (Finset.expect_le_expect (fun n _ => hpoint n)).trans_eq
    (Finset.expect_const Finset.univ_nonempty _)

theorem fixed_list_log_components {p Q F M sigma delta b : ℝ}
    (hQ : 0 ≤ Q) (hF : 0 ≤ F) (hM : 0 ≤ M)
    (hsigma : 0 < sigma) (hsigma1 : sigma ≤ 1)
    (hdelta : 0 < delta) (hdeltaCap : delta ≤ Real.exp (2 * p))
    (hbudget : Q + Real.log (F + M + 2) + Real.log (1 / sigma) +
      Real.log (1 / delta) ≤ b) :
    Q ≤ b + 2 * p ∧ Real.log (F + M + 2) ≤ b + 2 * p ∧
      Real.log (1 / sigma) ≤ b + 2 * p ∧ Real.log (1 / delta) ≤ b := by
  have hL : 0 ≤ Real.log (F + M + 2) := Real.log_nonneg (by linarith)
  have hS : 0 ≤ Real.log (1 / sigma) := Real.log_nonneg ((le_div_iff₀ hsigma).mpr (by simpa))
  have hD : -2 * p ≤ Real.log (1 / delta) := by
    rw [one_div, Real.log_inv]
    have hd := (Real.log_le_iff_le_exp hdelta).mpr hdeltaCap
    linarith
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end Erdos3


namespace Erdos3

open scoped BigOperators

theorem fixed_list_contradiction_of_pair_bounds
    {G I J K : Type*} [AddCommGroup G] [Fintype G]
    [Fintype I] [Fintype J] [Fintype K]
    (f g weight : G → ℝ) (A : I → G → ℝ) (B : J → G → ℝ)
    (H : Finset G) (E : I → J → Finset G)
    (i : G → K → I) (j : G → K → J) (C : G → K → G → ℝ)
    (T e : G → G → ℝ) {p epsilon sigma delta eta : ℝ}
    (hepsilon : 0 ≤ epsilon) (hepsilon1 : epsilon ≤ 1)
    (hf : ∀ n, 0 ≤ f n ∧ f n ≤ Real.exp p)
    (hg : ∀ n, 0 ≤ g n ∧ g n ≤ Real.exp p)
    (hweight : ∀ n, 0 ≤ weight n ∧ weight n ≤ Real.exp p)
    (hA : ∀ a n, 0 ≤ A a n) (hB : ∀ b n, 0 ≤ B b n) (hC : ∀ h k n, 0 ≤ C h k n)
    (hH : sigma * Fintype.card G ≤ (H.card : ℝ))
    (hE : ∀ a b, ((E a b).card : ℝ) ≤ eta * Fintype.card G)
    (hpairs : (Fintype.card I : ℝ) * Fintype.card J * eta < sigma)
    (hterms : (Fintype.card K : ℝ) * eta ≤ delta / 2)
    (happrox : ∀ h ∈ H, ∀ n, T h n =
      (∑ k, A (i h k) n * B (j h k) (n + h) * C h k n) + e h n)
    (herror : ∀ h ∈ H, (𝔼 n, |e h n|) ≤ delta * Real.exp (-2 * p) / 6)
    (hbound : ∀ a b h, h ∉ E a b → ∀ k,
      (𝔼 n, (f n * A a n - (1 + epsilon / 2) * (g n * A a n)) *
        (weight (n + h) * B b (n + h)) * C h k n) ≤ eta)
    (hviolate : ∀ h ∈ H,
      delta < 𝔼 n, (f n - (1 + epsilon) * g n) * weight (n + h) * T h n) : False := by
  obtain ⟨h, hh, hgood⟩ := exists_avoiding_exceptional_family H
    (fun ab : I × J => E ab.1 ab.2) hH (fun ab => hE ab.1 ab.2)
    (by simpa only [Fintype.card_prod, Nat.cast_mul] using hpairs)
  let w : G → ℝ := fun n => (f n - (1 + epsilon) * g n) * weight (n + h)
  have hterm (k : K) :
      (𝔼 n, w n * (A (i h k) n * B (j h k) (n + h) * C h k n)) ≤ eta := by
    apply (Finset.expect_le_expect (fun n (_ : n ∈ (Finset.univ : Finset G)) =>
      larger_slack_weighted_term_le (hg n).1 (hweight (n + h)).1
        (hA (i h k) n) (hB (j h k) (n + h)) (hC h k n) hepsilon)).trans
    exact hbound (i h k) (j h k) h (hgood (i h k, j h k)) k
  have hsum :
      (∑ k, 𝔼 n, w n * (A (i h k) n * B (j h k) (n + h) * C h k n)) ≤
        (Fintype.card K : ℝ) * eta := by
    exact (Finset.sum_le_sum (fun k (_ : k ∈ (Finset.univ : Finset K)) => hterm k)).trans_eq
      (by simp)
  have hw : ∀ n, |w n| ≤ 3 * Real.exp (2 * p) := fun n =>
    signed_shift_weight_bound (hf n) (hg n) (hweight (n + h)) hepsilon hepsilon1
  have herr := fixed_list_error_cost w (e h) hw (herror h hh)
  have hid : (𝔼 n, w n * T h n) =
      (∑ k, 𝔼 n, w n * (A (i h k) n * B (j h k) (n + h) * C h k n)) +
        (𝔼 n, w n * e h n) := by
    simp_rw [happrox h hh, mul_add, Finset.mul_sum, Finset.expect_add_distrib]
    rw [Finset.expect_sum_comm]
  have hupper : (𝔼 n, w n * T h n) ≤ delta := by
    rw [hid]
    linarith
  exact (hviolate h hh).not_ge hupper

end Erdos3


namespace Erdos3

theorem fixed_list_working_budget_suffices {p Q F M sigma delta b : ℝ}
    (hp : 0 ≤ p) (hb : 0 ≤ b) (hQ : 0 ≤ Q) (hF : 0 ≤ F) (hM : 0 ≤ M)
    (hsigma : 0 < sigma) (hsigma1 : sigma ≤ 1)
    (hdelta : 0 < delta) (hdeltaCap : delta ≤ Real.exp (2 * p))
    (hbudget : Q + Real.log (F + M + 2) + Real.log (1 / sigma) +
      Real.log (1 / delta) ≤ b) :
    2 ≤ fixedListWorkingBudget p b ∧ p ≤ fixedListWorkingBudget p b ∧
      Q ≤ fixedListWorkingBudget p b ∧
      F ^ 2 * Real.exp (-fixedListWorkingBudget p b) < sigma ∧
      M * Real.exp (-fixedListWorkingBudget p b) ≤ delta / 2 := by
  obtain ⟨hQb, hLb, hSb, hDb⟩ :=
    fixed_list_log_components hQ hF hM hsigma hsigma1 hdelta hdeltaCap hbudget
  obtain ⟨hq2, hpq⟩ := fixedListWorkingBudget_lower hp hb
  refine ⟨hq2, hpq, ?_, ?_, ?_⟩
  · unfold fixedListWorkingBudget
    linarith
  · let L := Real.log (F + M + 2)
    let S := Real.log (1 / sigma)
    let q := fixedListWorkingBudget p b
    have hFL : F ≤ Real.exp L :=
      (show F ≤ F + M + 2 by linarith).trans (Real.le_exp_log _)
    calc
      F ^ 2 * Real.exp (-q) ≤ Real.exp L ^ 2 * Real.exp (-q) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hF hFL 2) (Real.exp_nonneg _)
      _ = Real.exp (2 * L - q) := by
        rw [pow_two, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      _ < Real.exp (-S) := Real.exp_lt_exp.mpr (by
        dsimp [L, S, q, fixedListWorkingBudget]
        linarith)
      _ = sigma := by
        dsimp [S]
        rw [one_div, Real.log_inv, neg_neg, Real.exp_log hsigma]
  · let L := Real.log (F + M + 2)
    let D := Real.log (1 / delta)
    let q := fixedListWorkingBudget p b
    have hML : M ≤ Real.exp L :=
      (show M ≤ F + M + 2 by linarith).trans (Real.le_exp_log _)
    have hterm : M * Real.exp (-q) ≤ Real.exp (L - q) := by
      calc
        _ ≤ Real.exp L * Real.exp (-q) :=
          mul_le_mul_of_nonneg_right hML (Real.exp_nonneg _)
        _ = _ := by rw [← Real.exp_add, sub_eq_add_neg]
    have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hcap : Real.exp (L - q) * 2 ≤ delta := by
      calc
        _ ≤ Real.exp (L - q) * Real.exp 1 :=
          mul_le_mul_of_nonneg_left htwo (Real.exp_nonneg _)
        _ = Real.exp (L - q + 1) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (-D) := Real.exp_le_exp.mpr (by
          dsimp [L, D, q, fixedListWorkingBudget]
          linarith)
        _ = delta := by
          dsimp [D]
          rw [one_div, Real.log_inv, neg_neg, Real.exp_log hdelta]
    linarith

end Erdos3


namespace Erdos3

open scoped BigOperators

universe u

theorem cyclic_fixed_list_contradiction
    {N r : ℕ} [NeZero N] {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (f g weight : ZMod N → ℝ) (A : I → ZMod N → ℝ) (B : J → ZMod N → ℝ)
    (H : Finset (ZMod N)) (i : ZMod N → K → I) (j : ZMod N → K → J)
    (C : ZMod N → K → ZMod N → ℝ) (T e : ZMod N → ZMod N → ℝ)
    {p Q q R P epsilon sigma delta : ℝ}
    (hepsilon : 0 ≤ epsilon) (hepsilon1 : epsilon ≤ 1)
    (hpq : p ≤ q) (hQq : Q ≤ q) (hq : 0 ≤ q) (hqR : q ≤ R) (hRP : R ≤ P)
    (hBudget : productNiltestBudget (raisedNiltestBudget R) ≤ P)
    (hf : ∀ n, 0 ≤ f n ∧ f n ≤ Real.exp p)
    (hg : ∀ n, 0 ≤ g n ∧ g n ≤ Real.exp p)
    (hweight : ∀ n, 0 ≤ weight n ∧ weight n ≤ Real.exp p)
    (hA : ∀ a, PositiveCyclicNiltest.{u} (r + 1) N Q (A a))
    (hB : ∀ b, PositiveCyclicNiltest.{u} (r + 1) N Q (B b))
    (hC : ∀ h k, PositiveCyclicNiltest.{u} (r - 1) N Q (C h k))
    (hH : sigma * N ≤ (H.card : ℝ))
    (hpairs : (Fintype.card I : ℝ) * Fintype.card J * Real.exp (-q) < sigma)
    (hterms : (Fintype.card K : ℝ) * Real.exp (-q) ≤ delta / 2)
    (happrox : ∀ h ∈ H, ∀ n, T h n =
      (∑ k, A (i h k) n * B (j h k) (n + h) * C h k n) + e h n)
    (herror : ∀ h ∈ H, (𝔼 n, |e h n|) ≤ delta * Real.exp (-2 * p) / 6)
    (hshift : ∀ a b w : ZMod N → ℝ,
      (∀ n, 0 ≤ a n ∧ a n ≤ Real.exp q) →
      (∀ n, 0 ≤ b n ∧ b n ≤ Real.exp q) →
      (∀ n, 0 ≤ w n ∧ w n ≤ Real.exp q) →
      CyclicNiltestUpperComparison.{u} r N R (Real.exp (-R)) a b →
      ∃ E : Finset (ZMod N), (E.card : ℝ) ≤ Real.exp (-q) * N ∧
        CyclicNiltestShiftBound.{u} (r - 1) N q (Real.exp (-q))
          (fun n => a n - (1 + epsilon / 2) * b n) w E)
    (hcompare : CyclicNiltestUpperComparison.{u} (r + 1) N P (Real.exp (-P)) f g)
    (hviolate : ∀ h ∈ H,
      delta < 𝔼 n, (f n - (1 + epsilon) * g n) * weight (n + h) * T h n) : False := by
  classical
  have hcap {v a : ZMod N → ℝ}
      (hv : ∀ n, 0 ≤ v n ∧ v n ≤ Real.exp p)
      (ha : ∀ n, 0 ≤ a n ∧ a n ≤ 1) (n : ZMod N) :
      0 ≤ v n * a n ∧ v n * a n ≤ Real.exp q := by
    refine ⟨mul_nonneg (hv n).1 (ha n).1, ?_⟩
    calc
      v n * a n ≤ v n * 1 := mul_le_mul_of_nonneg_left (ha n).2 (hv n).1
      _ = v n := mul_one _
      _ ≤ Real.exp p := (hv n).2
      _ ≤ Real.exp q := Real.exp_le_exp.mpr hpq
  have hpair (a : I) (b : J) :
      ∃ E : Finset (ZMod N), (E.card : ℝ) ≤ Real.exp (-q) * N ∧
        CyclicNiltestShiftBound.{u} (r - 1) N q (Real.exp (-q))
          (fun n => f n * A a n - (1 + epsilon / 2) * (g n * A a n))
          (fun n => weight n * B b n) E := by
    apply hshift _ _ _ (hcap hf (hA a).unit_interval)
      (hcap hg (hA a).unit_interval) (hcap hweight (hB b).unit_interval)
    have hmul : CyclicNiltestUpperComparison.{u} r N R (Real.exp (-P))
        (fun n => f n * A a n) (fun n => g n * A a n) :=
      @PositiveCyclicNiltest.mul_upperComparison (r + 1) r N _ P R (Real.exp (-P))
        (A a) f g ((hA a).mono le_rfl (hQq.trans hqR))
        @hcompare (Nat.le_succ r) (hq.trans hqR) hBudget
    intro L _ _ s dim _ _ _ _ D hs S hS hSc
    exact (hmul D hs S hS hSc).trans (Real.exp_le_exp.mpr (neg_le_neg hRP))
  choose E hE hbound using hpair
  apply fixed_list_contradiction_of_pair_bounds f g weight A B H E i j C T e
    hepsilon hepsilon1 hf hg hweight
    (fun a n => ((hA a).unit_interval n).1)
    (fun b n => ((hB b).unit_interval n).1)
    (fun h k n => ((hC h k).unit_interval n).1)
    (by simpa only [ZMod.card] using hH)
    (fun a b => by simpa only [ZMod.card] using hE a b)
    hpairs hterms happrox herror _ hviolate
  intro a b h hh k
  exact ((hC h k).mono le_rfl hQq).apply_shiftBound (hbound a b) hh

end Erdos3


namespace Erdos3.RationalFilteredNilmanifold

theorem exists_prescribed_partition_expansion (s r b₀ : ℕ) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ k₀ a : ℕ, ∃ C : ℕ, 2 ≤ C ∧
      PrescribedPartitionExpansionSpec s r b₀ k₀ a B C := by
  obtain ⟨B₀, _, hpartition⟩ := exists_prescribed_complement_input_partition (s + 1)
  let X : Polynomial ℕ := Polynomial.X
  let R₀ := (X + Polynomial.C b₀) ^ b₀
  let T₀ := X + R₀ + 2
  obtain ⟨B, hB, hmetricBudget⟩ :=
    exists_natPolynomial_eval_budget (R₀ + (T₀ + Polynomial.C B₀) ^ B₀ + 10)
  refine ⟨B, hB, ?_⟩
  intro k₀ a
  obtain ⟨J, _, hpartition⟩ := hpartition k₀ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (T₀ + (T₀ + Polynomial.C J) ^ J)
  refine ⟨C, hC, prescribed_partition_expansion_from_partition s r b₀ k₀ a B C B₀ J hpartition ?_ ?_⟩
  · intro p hp
    simpa [R₀, T₀, X, Polynomial.eval₂_pow] using hbudget p hp
  · intro p hp
    simpa [R₀, T₀, X, Polynomial.eval₂_pow] using hmetricBudget p hp

end Erdos3.RationalFilteredNilmanifold


namespace Erdos3

def CyclicShiftComparison.{u} (degree : ℕ) (epsilon : ℝ) (c : ℕ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (p : ℝ), 2 ≤ p → Odd N →
    Real.exp ((p + 2) ^ c) ≤ N → ∀ f g J : ZMod N → ℝ,
    (∀ n, 0 ≤ f n ∧ f n ≤ Real.exp p) →
    (∀ n, 0 ≤ g n ∧ g n ≤ Real.exp p) →
    (∀ n, 0 ≤ J n ∧ J n ≤ Real.exp p) →
    CyclicNiltestUpperComparison.{u} degree N ((p + 2) ^ c)
      (Real.exp (-((p + 2) ^ c))) f g →
    ∃ E : Finset (ZMod N), (E.card : ℝ) ≤ Real.exp (-p) * N ∧
      CyclicNiltestShiftBound.{u} (degree - 1) N p (Real.exp (-p))
        (fun n => f n - (1 + epsilon) * g n) J E

theorem exists_degree_one_cyclicShiftComparison {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (hepsilon1 : epsilon < 1) :
    ∃ c : ℕ, 2 ≤ c ∧ CyclicShiftComparison.{0} 1 epsilon c := by
  obtain ⟨c, hc, hbound⟩ := exists_degree_one_shift_comparison hepsilon hepsilon1
  refine ⟨c, hc, ?_⟩
  intro N hN p hp _ _ f g J hf hg hJ hcompare
  exact hbound N p hp f g J hf hg hJ hcompare

end Erdos3


namespace Erdos3

open scoped BigOperators

universe u v

theorem exists_cyclic_fixed_list_power (B c r : ℕ) (hc : 2 ≤ c)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon1 : epsilon < 1)
    (hshift : CyclicShiftComparison.{u} r (epsilon / 2) c) :
    ∃ D : ℕ, 2 ≤ D ∧
      ∀ (N : ℕ) [NeZero N] (p Q sigma delta : ℝ) (F : ℕ)
        (I J K : Type v) [Fintype I] [Fintype J] [Fintype K]
        (f g weight : ZMod N → ℝ) (A : I → ZMod N → ℝ) (Btest : J → ZMod N → ℝ)
        (H : Finset (ZMod N)) (i : ZMod N → K → I) (j : ZMod N → K → J)
        (C : ZMod N → K → ZMod N → ℝ) (T e : ZMod N → ZMod N → ℝ),
      2 ≤ p → 2 ≤ Q → 0 < sigma → 0 < delta → Odd N →
      Real.exp ((p + 2) ^ D) ≤ N → Fintype.card I ≤ F → Fintype.card J ≤ F →
      Q + Real.log ((F : ℝ) + Fintype.card K + 2) + Real.log (1 / sigma) +
        Real.log (1 / delta) ≤ (p + 2) ^ B →
      (∀ n, 0 ≤ f n ∧ f n ≤ Real.exp p) →
      (∀ n, 0 ≤ g n ∧ g n ≤ Real.exp p) →
      (∀ n, 0 ≤ weight n ∧ weight n ≤ Real.exp p) →
      (∀ a, PositiveCyclicNiltest.{u} (r + 1) N Q (A a)) →
      (∀ b, PositiveCyclicNiltest.{u} (r + 1) N Q (Btest b)) →
      (∀ h k, PositiveCyclicNiltest.{u} (r - 1) N Q (C h k)) →
      sigma * N ≤ (H.card : ℝ) →
      (∀ h ∈ H, ∀ n, 0 ≤ T h n ∧ T h n ≤ 1) →
      (∀ h ∈ H, ∀ n, T h n =
        (∑ k, A (i h k) n * Btest (j h k) (n + h) * C h k n) + e h n) →
      (∀ h ∈ H, (𝔼 n, |e h n|) ≤ delta * Real.exp (-2 * p) / 6) →
      CyclicNiltestUpperComparison.{u} (r + 1) N ((p + 2) ^ D)
        (Real.exp (-((p + 2) ^ D))) f g →
      (∀ h ∈ H, delta < 𝔼 n, (f n - (1 + epsilon) * g n) * weight (n + h) * T h n) →
      False := by
  obtain ⟨D, hD, hpower⟩ := exists_fixedListBudget_power B c
  refine ⟨D, hD, ?_⟩
  intro N hNz p Q sigma delta F I J K hI hJ hK f g weight A Btest H i j C T e
    hp hQ hsigma hdelta hodd hN hIF hJF hlog hf hg hweight hA hB hC hH hT
    happrox herror hcompare hviolate
  have hp0 : 0 ≤ p := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hHpos : (0 : ℝ) < H.card := (mul_pos hsigma hN0).trans_le hH
  obtain ⟨h, hh⟩ : H.Nonempty := Finset.card_pos.mp (by exact_mod_cast hHpos)
  have hsigma1 : sigma ≤ 1 := density_parameter_le_one H (by simpa only [ZMod.card] using hH)
  have hdeltaCap : delta ≤ Real.exp (2 * p) := (hviolate h hh).le.trans
    (positive_shift_mean_cap f g (fun n => weight (n + h)) (T h) hepsilon.le
      hf (fun n => (hg n).1) (fun n => hweight (n + h)) (hT h hh))
  let q := fixedListWorkingBudget p ((p + 2) ^ B)
  let R := fixedListComparisonBudget B c p
  obtain ⟨hq2, hpq, hQq, hpairsF, hterms⟩ := fixed_list_working_budget_suffices
    hp0 (show 0 ≤ (p + 2) ^ B by positivity) (show 0 ≤ Q by linarith)
    (show (0 : ℝ) ≤ F by positivity) (show (0 : ℝ) ≤ Fintype.card K by positivity)
    hsigma hsigma1 hdelta hdeltaCap hlog
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hqR : q ≤ R := le_power_budget hq0 (by omega)
  have hRP : R ≤ (p + 2) ^ D := (hpower p hp0).1
  have hproduct : productNiltestBudget (raisedNiltestBudget R) ≤ (p + 2) ^ D :=
    (hpower p hp0).2
  have hRN : Real.exp R ≤ N := (Real.exp_le_exp.mpr hRP).trans hN
  have hcardProduct : (Fintype.card I : ℝ) * Fintype.card J ≤ (F : ℝ) ^ 2 := by
    have hiF : (Fintype.card I : ℝ) ≤ F := by exact_mod_cast hIF
    have hjF : (Fintype.card J : ℝ) ≤ F := by exact_mod_cast hJF
    calc
      _ ≤ (F : ℝ) * F := mul_le_mul hiF hjF (by positivity) (by positivity)
      _ = _ := (pow_two _).symm
  have hpairs : (Fintype.card I : ℝ) * Fintype.card J * Real.exp (-q) < sigma :=
    (mul_le_mul_of_nonneg_right hcardProduct (Real.exp_nonneg _)).trans_lt hpairsF
  refine cyclic_fixed_list_contradiction f g weight A Btest H i j C T e
    hepsilon.le hepsilon1.le hpq hQq hq0 hqR hRP hproduct hf hg hweight hA hB hC hH
    hpairs hterms happrox herror ?_ @hcompare hviolate
  intro a b w ha hb hw hab
  exact hshift N q hq2 hodd hRN a b w ha hb hw @hab

end Erdos3


section

universe u v

namespace Erdos3

open scoped BigOperators

theorem exists_cyclic_partition_expansion_contradiction (B k c r : ℕ) (hc : 2 ≤ c)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon1 : epsilon < 1)
    (hshift : CyclicShiftComparison.{u} r (epsilon / 2) c) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ C : ℕ, ∃ D : ℕ, 2 ≤ D ∧ a ≤ D ∧
      ∀ (N : ℕ) [NeZero N] {I : Type v} [Fintype I] (p sigma delta : ℝ)
        (f g weight : ZMod N → ℝ) (A : I → ZMod N → ℝ) (H : Finset (ZMod N))
        (U : I → I → ZMod N → ZMod N → ℝ) (T err : ZMod N → ZMod N → ℝ),
      2 ≤ p → Odd N → Real.exp ((p + 2) ^ D) ≤ N →
      (Fintype.card I : ℝ) ≤ Real.exp ((p + C) ^ C) →
      Real.exp (-((p + 2) ^ k)) ≤ sigma → Real.exp (-((p + 2) ^ k)) ≤ delta →
      (∀ n, 0 ≤ f n ∧ f n ≤ Real.exp p) →
      (∀ n, 0 ≤ g n ∧ g n ≤ Real.exp p) →
      (∀ n, 0 ≤ weight n ∧ weight n ≤ Real.exp p) →
      (∀ i, PositiveCyclicNiltest.{u} (r + 1) N ((p + C) ^ C) (A i)) →
      (∀ i j h, PositiveCyclicNiltest.{u} (r - 1) N ((p + C) ^ C) (U i j h)) →
      sigma * N ≤ (H.card : ℝ) →
      (∀ h ∈ H, ∀ n, 0 ≤ T h n ∧ T h n ≤ 1) →
      (∀ h ∈ H, ∀ n, T h n = (∑ i, ∑ j, A i n * A j (n + h) * U i j h n) + err h n) →
      (∀ h ∈ H, (𝔼 n, |err h n|) ≤
        Real.exp ((p + B) ^ B) * Real.exp (-((p + 2) ^ a)) + 3 / N) →
      CyclicNiltestUpperComparison.{u} (r + 1) N ((p + 2) ^ D)
        (Real.exp (-((p + 2) ^ D))) f g →
      (∀ h ∈ H, delta < 𝔼 n, (f n - (1 + epsilon) * g n) * weight (n + h) * T h n) → False := by
  obtain ⟨a, ha, hprecision⟩ := exists_partition_expansion_precision B k
  refine ⟨a, ha, ?_⟩
  intro C
  obtain ⟨b, _, hlogBudget⟩ := exists_partition_fixed_list_log_budget C k
  obtain ⟨D₀, hD₀, hfixed⟩ := exists_cyclic_fixed_list_power.{u, v} b c r hc hepsilon hepsilon1 hshift
  let D := max D₀ a
  refine ⟨D, hD₀.trans (le_max_left _ _), le_max_right _ _, ?_⟩
  intro N _ I _ p sigma delta f g weight A H U T err hp hodd hN hcard hsigma hdelta
    hf hg hweight hA hU hH hT happrox herror hcompare hviolate
  have hp0 : 0 ≤ p := by linarith
  have hbase : 1 ≤ p + 2 := by linarith
  have hD₀D : (p + 2) ^ D₀ ≤ (p + 2) ^ D := pow_le_pow_right₀ hbase (le_max_left _ _)
  have haD : (p + 2) ^ a ≤ (p + 2) ^ D := pow_le_pow_right₀ hbase (le_max_right _ _)
  have hND₀ : Real.exp ((p + 2) ^ D₀) ≤ N := (Real.exp_le_exp.mpr hD₀D).trans hN
  have hNa : Real.exp ((p + 2) ^ a) ≤ N := (Real.exp_le_exp.mpr haD).trans hN
  have hsigma0 : 0 < sigma := (Real.exp_pos _).trans_le hsigma
  have hdelta0 : 0 < delta := (Real.exp_pos _).trans_le hdelta
  let Q := (p + C) ^ C + 2
  have hpow : 0 ≤ (p + C) ^ C := by positivity
  have hQ : 2 ≤ Q := by dsimp [Q]; linarith
  have hCQ : (p + C) ^ C ≤ Q := by dsimp [Q]; linarith
  have hcardQ : (Fintype.card I : ℝ) ≤ Real.exp Q := hcard.trans (Real.exp_le_exp.mpr hCQ)
  have hpairs : Real.log ((Fintype.card I : ℝ) + Fintype.card (I × I) + 2) ≤ 2 * Q + 4 := by
    simpa only [Fintype.card_prod, Nat.cast_mul, pow_two] using
      partition_pair_log_bound (Nat.cast_nonneg (Fintype.card I)) (by linarith : 0 ≤ Q) hcardQ
  have hlog : Q + Real.log ((Fintype.card I : ℝ) + Fintype.card (I × I) + 2) +
      Real.log (1 / sigma) + Real.log (1 / delta) ≤ (p + 2) ^ b := by
    have hs := log_reciprocal_of_exp_lower hsigma
    have hd := log_reciprocal_of_exp_lower hdelta
    have hb : 3 * Q + 4 + 2 * (p + 2) ^ k ≤ (p + 2) ^ b := hlogBudget p hp0
    linarith
  have hsmall (h : ZMod N) (hh : h ∈ H) : (𝔼 n, |err h n|) ≤ delta * Real.exp (-2 * p) / 6 :=
    (herror h hh).trans (partition_expansion_error_small
      (by positivity : 0 ≤ (p + B) ^ B) (hprecision p hp0) hNa hdelta)
  have hcompare₀ : CyclicNiltestUpperComparison.{u} (r + 1) N ((p + 2) ^ D₀)
      (Real.exp (-((p + 2) ^ D₀))) f g := by
    intro L _ _ s dim _ _ _ _ E hs S hS hSc
    exact (hcompare E hs S hS (hSc.mono hD₀D)).trans (Real.exp_le_exp.mpr (neg_le_neg hD₀D))
  apply hfixed N p Q sigma delta (Fintype.card I) I I (I × I) f g weight A A H
    (fun _ z => z.1) (fun _ z => z.2) (fun h z => U z.1 z.2 h) T err
    hp hQ hsigma0 hdelta0 hodd hND₀ le_rfl le_rfl hlog hf hg hweight
    (fun i => (hA i).mono le_rfl hCQ) (fun i => (hA i).mono le_rfl hCQ)
    (fun h z => (hU z.1 z.2 h).mono le_rfl hCQ) hH hT _ hsmall @hcompare₀ hviolate
  intro h hh n
  simpa only [Fintype.sum_prod_type] using happrox h hh n

end Erdos3

end

section

universe u v

namespace Erdos3

open scoped TensorProduct BigOperators

theorem exists_native_partition_expansion_contradiction (B k c s : ℕ) (hc : 2 ≤ c)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon1 : epsilon < 1)
    (hshift : CyclicShiftComparison.{u} (s + 1) (epsilon / 2) c) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ C : ℕ, ∃ D : ℕ, 2 ≤ D ∧ a ≤ D ∧
      ∀ {L M : Type u} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
        [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
        [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
        [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
        [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)] {d e : ℕ}
        (D₀ : RationalFilteredNilmanifold L (s + 1) d) (Q : RationalFilteredNilmanifold M s e)
        (N : ℕ) [NeZero N] {I : Type v} [Fintype I] (p sigma delta : ℝ)
        (f g weight : ZMod N → ℝ) (A : I → ZMod N → ℝ) (H : Finset (ZMod N))
        (U : I → I → ZMod N → Q.Niltest (fun _ : Unit => 1))
        (S : ZMod N → D₀.Niltest (fun _ : Unit => 1)) (err : ZMod N → ZMod N → ℝ),
      2 ≤ p → Odd N → Real.exp ((p + 2) ^ D) ≤ N →
      (Fintype.card I : ℝ) ≤ Real.exp ((p + C) ^ C) →
      Real.exp (-((p + 2) ^ k)) ≤ sigma → Real.exp (-((p + 2) ^ k)) ≤ delta →
      (∀ n, 0 ≤ f n ∧ f n ≤ Real.exp p) →
      (∀ n, 0 ≤ g n ∧ g n ≤ Real.exp p) →
      (∀ n, 0 ≤ weight n ∧ weight n ≤ Real.exp p) →
      (∀ i, PositiveCyclicNiltest.{u} (s + 2) N ((p + C) ^ C) (A i)) →
      (∀ i j h, (U i j h).UnitIntervalValued) →
      (∀ i j h, (U i j h).ComplexityLE ((p + C) ^ C)) →
      sigma * N ≤ (H.card : ℝ) → (∀ h ∈ H, (S h).UnitIntervalValued) →
      (∀ h ∈ H, ∀ n, ((S h).evalCyclic N (fun _ => n)).re =
        (∑ i, ∑ j, A i n * A j (n + h) * ((U i j h).evalCyclic N (fun _ => n)).re) + err h n) →
      (∀ h ∈ H, (𝔼 n, |err h n|) ≤
        Real.exp ((p + B) ^ B) * Real.exp (-((p + 2) ^ a)) + 3 / N) →
      CyclicNiltestUpperComparison.{u} (s + 2) N ((p + 2) ^ D)
        (Real.exp (-((p + 2) ^ D))) f g →
      (∀ h ∈ H, delta < 𝔼 n, (f n - (1 + epsilon) * g n) * weight (n + h) *
        ((S h).evalCyclic N (fun _ => n)).re) → False := by
  obtain ⟨a, ha, hcontra⟩ := exists_cyclic_partition_expansion_contradiction.{u, v}
    B k c (s + 1) hc hepsilon hepsilon1 hshift
  refine ⟨a, ha, ?_⟩
  intro C
  obtain ⟨D, hD, haD, hcontra⟩ := hcontra C
  refine ⟨D, hD, haD, ?_⟩
  intro L M _ _ _ _ _ _ _ _ _ _ _ _ d e D₀ Q N _ I _ p sigma delta
    f g weight A H U S err hp hodd hN hcard hsigma hdelta hf hg hweight hA hU hUc hH hS
    happrox herror hcompare hviolate
  apply hcontra N p sigma delta f g weight A H
    (fun i j h n => ((U i j h).evalCyclic N (fun _ => n)).re)
    (fun h n => ((S h).evalCyclic N (fun _ => n)).re) err
    hp hodd hN hcard hsigma hdelta hf hg hweight hA _ hH _ happrox herror @hcompare hviolate
  · intro i j h
    exact .of_test Q (by omega) (U i j h) (hU i j h) (hUc i j h) (fun _ => rfl)
  · intro h hh n
    exact ((S h).unit_interval_evalCyclic (hS h hh) N (fun _ => n)).2

end Erdos3

end


namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieFiltration
open scoped TensorProduct BigOperators

attribute [local instance_reducible] optionLieSpace

theorem exists_prepared_higher_shift_contradiction (s r b₀ k₀ k c : ℕ) (hc : 2 ≤ c)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon1 : epsilon < 1)
    (hshift : CyclicShiftComparison.{0} (s + 1) (epsilon / 2) c) :
    ∃ Dexp : ℕ, 2 ≤ Dexp ∧ PreparedHigherShiftContradictionSpec s r b₀ k₀ k Dexp epsilon := by
  obtain ⟨B, _, hpartition⟩ := exists_prescribed_partition_expansion s r b₀
  obtain ⟨a, _, hcontra⟩ := exists_native_partition_expansion_contradiction.{0, 0}
    B k c s hc hepsilon hepsilon1 hshift
  obtain ⟨C, _, hpartition⟩ := hpartition k₀ a
  obtain ⟨Dexp, hDexp, _, hcontra⟩ := hcontra C
  refine ⟨Dexp, hDexp, ?_⟩
  dsimp only [PreparedHigherShiftContradictionSpec]
  intro ι κ _ _ _ _ L _ _ d m _ _ _ _ K _ _ e _ _ _ _ D _ _ _ _ _ _ _ _
    b v hF M hM hin hout E L₀ _ _ d₀ D₀ W dR dQ R Q₀ _ _ _ _ p cost q
    hp hι hκ hD hV hb hE hcost hcostb hbase g g₀ anchor N _ hodd hN
    f₁ f₂ weight sigma delta hsigma hdelta hf₁ hf₂ hweight J₀ freq hfreq S hS hpositive hinvariant
    Hsh gT branch η γ rSq qSq horbit hother hγ hη hnorm hqSq slow middle rat ζ
    hζ hfactor hslow hrat hcoeff hzero hH hcompare hviolate
  classical
  let Q := fun i => (D i).filtration.squareFiltration.topQuotientModel
    ((D i).filtration.squareFinBasis (b i) (v i) (hF i 2)) (squareFinWeight (v i))
    ((D i).filtration.squareFinBasis_layers (b i) (v i) (hF i))
    ((D i).filtration.squareLattice (D i).lattice) (M i) (hM i) (hin i) (hout i)
  let Z := sumFactors E Q
  let T := optionFactors D₀ Z
  let H := (pi T).filtration.gradedRefiltrationSubalgebra W
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (H ⧸ R.filtration.layerIdeal (s + 1)))
  let := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] (H ⧸ R.filtration.layerIdeal (s + 1)))
  let := realification_moduleTopology_t2 Q₀.basis
  have hdata := hpartition D b v hF M hM hin hout E D₀ W R Q₀ q
    hp hι hκ hD hV hb hE hcost hcostb hbase
  let Q' := Classical.choose hdata
  have hQdata := Classical.choose_spec hdata
  obtain ⟨_, _, _, _, hpart⟩ := hQdata
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨hρ, hρ1, hρinv⟩ := partition_expansion_precision_properties hp0 a
  have hpartData := hpart g g₀ anchor N hρ hρ1 (le_of_eq hρinv)
  let I : Type := Classical.choose hpartData
  have hpartI := Classical.choose_spec hpartData
  let inst : Fintype I := Classical.choose hpartI
  have hpartInst := Classical.choose_spec hpartI
  obtain ⟨hcount, A, hA, _, _, hexp⟩ := hpartInst
  let := inst
  have hexpData := hexp freq hfreq S hS hpositive hinvariant (↑Hsh : Set (ZMod N))
    gT branch η γ rSq qSq horbit hother hγ hη hnorm hqSq
    slow middle rat ζ hζ hfactor hslow hrat hcoeff hzero
  let U := Classical.choose hexpData
  have hUdata := Classical.choose_spec hexpData
  obtain ⟨hU, hUc, _, err, heval, hmean⟩ := hUdata
  exact hcontra (T none) Q' N p sigma delta f₁ f₂ weight A Hsh U S err
    hp hodd hN hcount hsigma hdelta hf₁ hf₂ hweight hA hU hUc hH
    (fun h _ => hpositive h) heval (fun h _ => hmean h) @hcompare hviolate

end Erdos3.RationalFilteredNilmanifold


namespace Erdos3.PositiveShiftBasis

open Module RationalFilteredNilmanifold NilpotentLieFiltration
open scoped TensorProduct BigOperators

attribute [local instance] PositiveShiftBasis.lie PositiveShiftBasis.algebra
  PositiveShiftBasis.topology PositiveShiftBasis.topologicalAdd
  PositiveShiftBasis.continuousSMul PositiveShiftBasis.hausdorff
attribute [local instance_reducible] optionLieSpace

theorem exists_factored_positive_shift_contradiction (s c : ℕ) (hc : 2 ≤ c)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon1 : epsilon < 1)
    (hshift : CyclicShiftComparison.{0} (s + 1) (epsilon / 2) c) :
    ∃ Dexp : ℕ, 2 ≤ Dexp ∧ FactoredPositiveShiftContradictionSpec s Dexp epsilon := by
  classical
  obtain ⟨C, _, hmodels⟩ := exists_common_refiltered_expansion s 1
  obtain ⟨Dexp, hDexp, hcontra⟩ :=
    exists_prepared_higher_shift_contradiction s 1 C 1 1 c hc hepsilon hepsilon1 hshift
  refine ⟨Dexp, hDexp, ?_⟩
  dsimp only [FactoredPositiveShiftContradictionSpec]
  intro N _ q f₁ f₂ weight B L M _ _ _ _ d e _ _ _ _ _ _ _ _ D E _ _ _ _ _ _ _ _ Y A R
    anchor H p F hH hp hqp hD hE hYfull hYquot hYheight g₀ branches η γ rSq hγ hη hnorm horbit
    hodd hN hf₁ hf₂ hweight hcompare
  let t := productExpansionBudget p
  let Q := fun j => (Y j).quotientModel
  let T := B.anchoredFactors D Q
  let fixed := optionFactors B.model D
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨ht, hpt, _⟩ := productExpansionBudget_bounds hp0
  have hpt' : p ≤ t + 2 := by dsimp [t]; linarith
  obtain ⟨U, _, _, _, n, _, Q₀, _, _, _, _, cost, hcost, hcostb, hexp⟩ :=
    hmodels B D Q A R anchor H F hp hqp hD hYquot
  obtain ⟨S, hSsame, hS, hpositive, hinvariant⟩ := F.exists_test_extension hH hqp
  obtain ⟨κ, slow, middle, rat, hκ, hfactor, hslow, hrat, hzero, hcoeff⟩ := F.exists_factor_family
  let g : ∀ i, (fixed i).filtration.realification.PolynomialOrbit (fun _ : Unit => 1)
    | none => (B.test anchor).orbit
    | some j => (A j).orbit
  let gT (h : ZMod N) : ∀ i, (T i).filtration.realification.PolynomialOrbit (fun _ : Unit => 1) :=
    fun i => (anchoredOptionReferenceData (D := T) (B.test h) (B.test anchor) A (R h) i).orbit
  let branch (_h : ZMod N) (j : Fin B.count) : Fin 2 := if (branches j).1 then 1 else 0
  have hbranch (h : ZMod N) (j) :
      (h.val : ℤ) - ((branch h j).val : ℤ) * N = cyclicBranchOffset h (branches j).1 := by
    cases hb : (branches j).1 <;> simp [branch, cyclicBranchOffset, hb]
  have hcurrent (h) (hh : h ∈ F.shifts) : gT h none = (S h).orbit := by
    rw [hSsame h hh]
    rfl
  have hother (h) (_hh : h ∈ F.shifts) (i) :
      gT h (some i) = sumOrbits fixed Q g (fun j => (R h j).orbit) i := by
    rcases i with (_ | j) | j <;> rfl
  have hnormal (h) (hh : h ∈ F.shifts) (j) (x : Unit → ℤ) :
      (E j).filtration.realSquareFstHom
        ((E j).filtration.squareFiltration.realification.polynomialOrbitEval
          (fun _ => 1) x (rSq h j)) =
          (η h j)⁻¹ * (E j).filtration.realification.polynomialOrbitEval (fun _ => 1)
            (x + fun _ => (h.val : ℤ) - ((branch h j).val : ℤ) * N) (g₀ j) * (γ h j)⁻¹ ∧
      (E j).filtration.realSquareSndHom
        ((E j).filtration.squareFiltration.realification.polynomialOrbitEval
          (fun _ => 1) x (rSq h j)) =
          (E j).filtration.realification.polynomialOrbitEval (fun _ => 1)
            (x + fun _ => cyclicBranchOffset anchor (branches j).2) (g₀ j) := by
    simpa only [hbranch] using hnorm h hh j x
  have hslow' (h) (hh : h ∈ F.shifts) :
      (pi T).filtration.PolynomialSlowBound (pi T).basis (fun _ : Unit => 1)
        (fun _ => (N : ℝ)) (Real.exp ((t + 2) ^ 1)) (slow h) := by
    apply (pi T).filtration.polynomialSlowBound_mono (pi T).basis (fun _ : Unit => 1)
      (fun _ => (N : ℝ)) (fun _ => by exact_mod_cast NeZero.pos N)
      (Real.exp_le_exp.mpr (by simpa only [pow_one] using hpt')) (slow h)
    exact hslow h hh
  have hcount : (B.count : ℝ) ≤ p :=
    (Nat.cast_le.mpr B.count_le_dim).trans (B.geometry.1.trans hqp)
  have hcount' : (Fintype.card (Fin B.count) : ℝ) ≤ t := by
    simpa only [Fintype.card_fin] using hcount.trans hpt
  have hfixedCount : (Fintype.card (Option (Fin B.count)) : ℝ) ≤ t := by
    simp only [Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    dsimp [t, productExpansionBudget]
    nlinarith [sq_nonneg (2 * p + 4)]
  have hfixed (i) : (fixed i).GeometryComplexityLE t := by
    rcases i with _ | j
    · exact B.geometry.mono B.model (hqp.trans hpt)
    · exact (hD j).mono (D j) hpt
  have hdensity : Real.exp (-((t + 2) ^ 1)) ≤ Real.exp (-p) := by
    exact Real.exp_le_exp.mpr (by simpa only [pow_one] using neg_le_neg hpt')
  have hdelta : Real.exp (-((t + 2) ^ 1)) ≤ Real.exp (-q) := by
    exact Real.exp_le_exp.mpr (by simpa only [pow_one] using neg_le_neg (hqp.trans hpt'))
  have hviolation (h) (hh : h ∈ F.shifts) : Real.exp (-q) <
      𝔼 n, (f₁ n - (1 + epsilon) * f₂ n) * weight (n + h) *
        ((S h).evalCyclic N (fun _ => n)).re := by
    rw [hSsame h hh]
    exact B.test_violation h (hH (F.shifts_sub hh))
  exact hcontra E (fun j => (Y j).basis) (fun j => (Y j).weight) (fun j => (Y j).layers)
    (fun j => (Y j).grid) (fun j => (Y j).grid_pos) (fun j => (Y j).inner) (fun j => (Y j).outer)
    fixed B.model F.subalgebra U Q₀ F.denominator ht hcount' hfixedCount
    (fun j => (hE j).mono (E j) hpt) (fun j => (hYfull j).mono (Y j).fullModel hpt)
    (fun j i k => (hYheight j i k).trans hpt) hfixed hcost hcostb hexp
    g g₀ (fun j => cyclicBranchOffset anchor (branches j).2) N hodd hN
    f₁ f₂ weight (Real.exp (-p)) (Real.exp (-q)) hdensity hdelta
    (fun n => ⟨(hf₁ n).1, (hf₁ n).2.trans (Real.exp_le_exp.mpr hpt)⟩)
    (fun n => ⟨(hf₂ n).1, (hf₂ n).2.trans (Real.exp_le_exp.mpr hpt)⟩)
    (fun n => ⟨(hweight n).1, (hweight n).2.trans (Real.exp_le_exp.mpr hpt)⟩)
    F.frequency F.frequency_zero S (fun h => (hS h).mono hpt) hpositive hinvariant
    F.shifts gT branch η γ rSq (fun h j => (R h j).orbit) hcurrent hother hγ
    (fun h hh j i => (hη h hh j i).trans (Real.exp_le_exp.mpr (by simpa only [pow_one] using hpt')))
    hnormal horbit slow middle rat κ hκ hfactor hslow' hrat hcoeff hzero
    F.shifts_large hcompare hviolation

end Erdos3.PositiveShiftBasis

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeDetectorContradiction
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module VectorPolynomial
open scoped TensorProduct BigOperators

theorem exists_selected_product_factorization (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {ι J σ : Type*} [Fintype ι] [Fintype J] [Fintype σ] [DecidableEq σ]
      {L : ι → Type*} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {d : ι → ℕ}
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
      [TopologicalSpace (ℝ ⊗[ℚ] (∀ i, L i))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L i))]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, L i))] [T2Space (ℝ ⊗[ℚ] (∀ i, L i))]
      (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))
      (base : ∀ i, (D i).Niltest (fun _ : σ => 1))
      (rows : J → ∀ i, (D i).Niltest (fun _ : σ => 1))
      (active : J → Finset ι) (eta : J → ∀ i, L i →ₗ[ℚ] ℚ) {p : ℝ},
      2 ≤ p → (Fintype.card ι : ℝ) ≤ p → (Fintype.card J : ℝ) ≤ p →
      (Fintype.card σ : ℝ) ≤ p → (∀ i, (D i).GeometryComplexityLE p) →
      (∀ j i, i ∈ active j → (rows j i).orbit = (base i).orbit) →
      (∀ j i, i ∈ active j → (rows j i).ComplexityLE p) →
      (∀ j i, i ∈ active j → (rows j i).normBound ≤ 1) →
      (∀ j i, i ∈ active j → ∀ k, rationalLogHeight (eta j i ((D i).basis k)) ≤ p) →
      (∀ j i, i ∈ active j → ∀ z, z ∈ (D i).filtration.realification.subgroup s → ∀ x,
        (rows j i).observable (z • x) = CircleFourier.character
          ((realifyFunctional (eta j i) z.coord : ℝ) : CircleFourier.Circle) * (rows j i).observable x) →
      ∀ (weight : ∀ i, Fin (d i) → ℕ)
        (hFlayers : ∀ i j, (D i).filtration.layer j = Submodule.span ℚ ((D i).basis '' {k | j ≤ weight i k}))
        (origin : J → σ → ℤ) (lengths : J → σ → ℕ),
      (∀ j i, 0 < lengths j i) →
      (∀ j, Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox (origin j) (lengths j),
        ∏ i ∈ active j, (rows j i).eval x‖) →
      ∀ side : σ → ℝ, (∀ i, Real.exp ((p + C) ^ C) ≤ side i) →
      (∀ j i, Real.exp (-p) * side i ≤ lengths j i) →
    let omega := productBasisWeight weight
    let hTotal := pi_layer_span D weight hFlayers
    let orbit := NilpotentLieFiltration.piRealOrbit (fun i => (D i).filtration)
      (fun i => (base i).orbit)
    let g : ((pi D).filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group :=
      ⟨⟨orbit.log, orbit.property⟩⟩
    let freq := fun j => piFrequency
      (selectedOrbitFrequencies (eta j) (active j))
    ∃ (W : LieSubalgebra ℚ (pi D).filtration.AssociatedGraded)
      (v : Fin (Fintype.card (Σ i, Fin (d i))) → (pi D).filtration.AssociatedGraded)
      (m : ℕ) (κ : (pi D).RealGroup)
      (E b R : ((pi D).filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group),
      Submodule.span ℚ (Set.range v) = W.toSubmodule ∧
      BasisGradedSubmodule ((pi D).filtration.associatedGradedBasis (pi D).basis omega hTotal) omega W.toSubmodule ∧
      (∀ i k, rationalLogHeight (((pi D).filtration.associatedGradedBasis (pi D).basis omega hTotal).repr (v i) k) ≤
        (p + C) ^ C) ∧
      (∀ j x, x ∈ (pi D).filtration.realGradedRefiltrationLayer W s → realifyFunctional (freq j) x = 0) ∧
      0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ κ ∈ (pi D).realLattice ∧
      E * b * R * (pi D).filtration.realification.adaptedConstantGroupHom (fun _ => 1) κ = g ∧
      (∀ α i, |((pi D).basis.baseChange ℝ).repr
        (coefficients (E.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] (∀ i, L i))) α) i| ≤
          Real.exp ((p + C) ^ C) / monomialScale side α) ∧
      ((fun z : (σ →₀ ℕ) × Fin (Fintype.card (Σ i, Fin (d i))) => ((pi D).basis.baseChange ℝ).repr
        (coefficients (R.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] (∀ i, L i))) z.1) z.2) ∈ realDenominatorGrid m) ∧
      coefficients (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] (∀ i, L i))) 0 = 0 ∧
      coefficients (R.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] (∀ i, L i))) 0 = 0 ∧
      (∀ α, coefficients (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] (∀ i, L i))) α ∈
        (pi D).filtration.realGradedRefiltrationLayer W (Finsupp.weight (fun _ => 1) α)) ∧
      (∀ t : σ → ℝ, eval₂ t (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] (∀ i, L i))) ∈
        realificationLieSubalgebra ((pi D).filtration.gradedRefiltrationSubalgebra W)) := by
  obtain ⟨c, _, hfactor⟩ := exists_lattice_normalized_niltest_factorization s hs
  let X : Polynomial ℕ := Polynomial.X
  let Q := (X + 2) ^ 2 + X + (X + (X ^ 2 + X + 3) ^ 2) + X ^ 2 + 4
  let F := Q + (Q + Polynomial.C c) ^ c
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget F
  refine ⟨C, hC, ?_⟩
  intro ι J σ _ _ _ _ L _ _ d _ _ _ _ _ _ _ _ D base rows active eta p
    hp hι hJ hσ hD horbit hcomp hcap hheight hvert weight hFlayers
    origin lengths hlengths hbias side hside hrelative
  have hp0 : 0 ≤ p := by linarith
  let q := productNiltestBudget p
  have hpq : p ≤ q := by
    exact (by nlinarith [sq_nonneg p] : p ≤ (p + 2) ^ 2).trans (productNiltestBudget_geometry hp0)
  have hq : 0 ≤ q := hp0.trans hpq
  have hbudget' : q + (q + c) ^ c ≤ (p + C) ^ C := by
    simpa [F, Q, X, q, productNiltestBudget, productObservableLipBudget, Polynomial.eval₂_pow] using hbudget p hp0
  have hcC : (q + c) ^ c ≤ (p + C) ^ C := by linarith
  have hsidepos : ∀ i, 0 < side i := fun i => (Real.exp_pos _).trans_le (hside i)
  obtain ⟨S0, S, hS0, hS0c, hS⟩ := exists_common_product_niltest_family D base rows active eta
    hp hι hD horbit hcomp hcap hheight hvert
  let omega := productBasisWeight weight
  let hTotal := pi_layer_span D weight hFlayers
  let freq := fun j => piFrequency
    (selectedOrbitFrequencies (eta j) (active j))
  have hcorr : ∀ j, Real.exp (-q) ≤ ‖𝔼 x ∈ translatedIntegerBox (origin j) (lengths j), (S j).eval x‖ := by
    intro j
    apply (Real.exp_le_exp.mpr (neg_le_neg hpq)).trans
    simpa only [(hS j).2.2.2.1] using hbias j
  have hrel : ∀ j i, Real.exp (-q) * side i ≤ lengths j i := fun j i =>
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hpq)) (hsidepos i).le).trans (hrelative j i)
  obtain ⟨W, v, m, κ, E, b, R, hv, hW, hheight, hfreq, hm, hmp, hκ, hebr,
      hE, hR, hb0, hR0, hcoeff, hvalues⟩ :=
    hfactor (pi D) omega hTotal S0 S (fun j => (hS j).1) freq q hq hS0c.1
      (by exact (show (Fintype.card σ : ℝ) ≤ p from hσ).trans hpq)
      (hJ.trans hpq) (fun j => (hS j).2.2.1)
      (fun j k => ((hS j).2.2.2.2.1 k).trans hpq) (fun j => (hS j).2.2.2.2.2)
      origin lengths hlengths hcorr side (fun i => (Real.exp_le_exp.mpr hcC).trans (hside i)) hrel
  let orbit := NilpotentLieFiltration.piRealOrbit (fun i => (D i).filtration)
    (fun i => (base i).orbit)
  let g : ((pi D).filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group :=
    ⟨⟨orbit.log, orbit.property⟩⟩
  have hg : (⟨⟨S0.orbit.log, S0.orbit.property⟩⟩ :
      ((pi D).filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group) = g := by
    apply NilpotentLieBCHGroup.ext
    apply Subtype.ext
    exact congrArg (fun o : (pi D).filtration.realification.PolynomialOrbit (fun _ : σ => 1) => o.log) hS0
  refine ⟨W, v, m, κ, E, b, R, hv, hW, (fun i k => (hheight i k).trans hcC), hfreq, hm,
    hmp.trans (Real.exp_le_exp.mpr hcC), hκ, hebr.trans hg, ?_, hR, hb0, hR0, hcoeff, hvalues⟩
  intro α i
  exact (hE α i).trans (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hcC)
    (monomialScale_pos side hsidepos α).le)

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module VectorPolynomial
open scoped TensorProduct BigOperators

theorem exists_anchored_option_product_factorization (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {J σ : Type*} [Fintype J] [Fintype σ] [DecidableEq σ] {L : (Option (Option J ⊕ J)) → Type*}
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {d : (Option (Option J ⊕ J)) → ℕ}
  [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
  [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
  [TopologicalSpace (ℝ ⊗[ℚ] (∀ i, L i))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L i))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, L i))] [T2Space (ℝ ⊗[ℚ] (∀ i, L i))]
    (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))
    (P : (D none).Niltest (fun _ : σ => 1)) (P₀ : (D (some (.inl none))).Niltest (fun _ : σ => 1))
    (U : J → (D none).Niltest (fun _ : σ => 1)) (V : J → (D (some (.inl none))).Niltest (fun _ : σ => 1))
    (A : ∀ j, (D (some (.inl (some j)))).Niltest (fun _ : σ => 1)) (B : ∀ j, (D (some (.inr j))).Niltest (fun _ : σ => 1))
    (eta : J → L none →ₗ[ℚ] ℚ) (theta : J → L (some (.inl none)) →ₗ[ℚ] ℚ)
    (alpha : ∀ j, L (some (.inl (some j))) →ₗ[ℚ] ℚ) (beta : ∀ j, L (some (.inr j)) →ₗ[ℚ] ℚ)
    {p : ℝ} (_hp : 2 ≤ p) (_hcard : (Fintype.card (Option (Option J ⊕ J)) : ℝ) ≤ p)
    (_hσ : (Fintype.card σ : ℝ) ≤ p)
    (_hD : ∀ i, (D i).GeometryComplexityLE p)
    (_hU : ∀ j, (U j).ComplexityLE p ∧ (U j).orbit = P.orbit ∧ (U j).normBound ≤ 1)
    (_hV : ∀ j, (V j).ComplexityLE p ∧ (V j).orbit = P₀.orbit ∧ (V j).normBound ≤ 1)
    (_hA : ∀ j, (A j).ComplexityLE p ∧ (A j).normBound ≤ 1)
    (_hB : ∀ j, (B j).ComplexityLE p ∧ (B j).normBound ≤ 1)
    (_heta : ∀ j k, rationalLogHeight (eta j ((D none).basis k)) ≤ p)
    (_htheta : ∀ j k, rationalLogHeight (theta j ((D (some (.inl none))).basis k)) ≤ p)
    (_halpha : ∀ j k, rationalLogHeight (alpha j ((D (some (.inl (some j)))).basis k)) ≤ p)
    (_hbeta : ∀ j k, rationalLogHeight (beta j ((D (some (.inr j))).basis k)) ≤ p)
    (_hvertU : ∀ j z, z ∈ (D none).filtration.realification.subgroup s → ∀ x,
      (U j).observable (z • x) = CircleFourier.character
        ((realifyFunctional (eta j) z.coord : ℝ) : CircleFourier.Circle) * (U j).observable x)
    (_hvertV : ∀ j z, z ∈ (D (some (.inl none))).filtration.realification.subgroup s → ∀ x,
      (V j).observable (z • x) = CircleFourier.character
        ((realifyFunctional (theta j) z.coord : ℝ) : CircleFourier.Circle) * (V j).observable x)
    (_hvertA : ∀ j z, z ∈ (D (some (.inl (some j)))).filtration.realification.subgroup s → ∀ x,
      (A j).observable (z • x) = CircleFourier.character
        ((realifyFunctional (alpha j) z.coord : ℝ) : CircleFourier.Circle) * (A j).observable x)
    (_hvertB : ∀ j z, z ∈ (D (some (.inr j))).filtration.realification.subgroup s → ∀ x,
      (B j).observable (z • x) = CircleFourier.character
        ((realifyFunctional (beta j) z.coord : ℝ) : CircleFourier.Circle) * (B j).observable x)
    (weight : ∀ i, Fin (d i) → ℕ)
    (hFlayers : ∀ i j, (D i).filtration.layer j = Submodule.span ℚ ((D i).basis '' {k | j ≤ weight i k}))
    (origin : J → σ → ℤ) (lengths : J → σ → ℕ) (_hlengths : ∀ j i, 0 < lengths j i)
    (_hbias : ∀ j, Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox (origin j) (lengths j),
      (U j).eval x * star ((V j).eval x) * (A j).eval x * (B j).eval x‖)
    (side : σ → ℝ) (_hside : ∀ i, Real.exp ((p + C) ^ C) ≤ side i)
    (_hrelative : ∀ j i, Real.exp (-p) * side i ≤ lengths j i),
    let omega := productBasisWeight weight
    let hTotal := pi_layer_span D weight hFlayers
    let orbit := NilpotentLieFiltration.piRealOrbit (fun i => (D i).filtration)
      (fun i => (anchoredOptionReferenceData P P₀ A B i).orbit)
    let g : ((pi D).filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group :=
      ⟨⟨orbit.log, orbit.property⟩⟩
    let freq := fun j => piFrequency
      (selectedOrbitFrequencies (anchoredOptionFrequencyData eta theta alpha beta j) (anchoredOptionInputs j))
    ∃ (W : LieSubalgebra ℚ (pi D).filtration.AssociatedGraded)
      (v : Fin (Fintype.card (Σ i, Fin (d i))) → (pi D).filtration.AssociatedGraded)
      (m : ℕ) (κ : (pi D).RealGroup)
      (E b R : ((pi D).filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group),
      Submodule.span ℚ (Set.range v) = W.toSubmodule ∧
      BasisGradedSubmodule ((pi D).filtration.associatedGradedBasis (pi D).basis omega hTotal) omega W.toSubmodule ∧
      (∀ i k, rationalLogHeight (((pi D).filtration.associatedGradedBasis (pi D).basis omega hTotal).repr (v i) k) ≤
        (p + C) ^ C) ∧
      (∀ j x, x ∈ (pi D).filtration.realGradedRefiltrationLayer W s → realifyFunctional (freq j) x = 0) ∧
      0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ κ ∈ (pi D).realLattice ∧
      E * b * R * (pi D).filtration.realification.adaptedConstantGroupHom (fun _ => 1) κ = g ∧
      (∀ α i, |((pi D).basis.baseChange ℝ).repr
        (coefficients (E.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] (∀ i, L i))) α) i| ≤
          Real.exp ((p + C) ^ C) / monomialScale side α) ∧
      ((fun z : (σ →₀ ℕ) × Fin (Fintype.card (Σ i, Fin (d i))) => ((pi D).basis.baseChange ℝ).repr
        (coefficients (R.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] (∀ i, L i))) z.1) z.2) ∈ realDenominatorGrid m) ∧
      coefficients (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] (∀ i, L i))) 0 = 0 ∧
      coefficients (R.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] (∀ i, L i))) 0 = 0 ∧
      (∀ α, coefficients (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] (∀ i, L i))) α ∈
        (pi D).filtration.realGradedRefiltrationLayer W (Finsupp.weight (fun _ => 1) α)) ∧
      (∀ t : σ → ℝ, eval₂ t (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] (∀ i, L i))) ∈
        realificationLieSubalgebra ((pi D).filtration.gradedRefiltrationSubalgebra W)) := by
  obtain ⟨C, hC, hfactor⟩ := exists_selected_product_factorization s hs
  refine ⟨C, hC, ?_⟩
  intro J σ _ _ _ L _ _ d _ _ _ _ _ _ _ _ D P P₀ U V A B eta theta alpha beta p
    hp hcard hσ hD hU hV hA hB heta htheta halpha hbeta hvertU hvertV hvertA hvertB
    weight hFlayers origin lengths hlengths hbias side hside hrelative
  let base := anchoredOptionReferenceData P P₀ A B
  let rows := anchoredOptionObservableData U V A B
  let freq := anchoredOptionFrequencyData eta theta alpha beta
  have hJ : (Fintype.card J : ℝ) ≤ p := by
    have hh := hcard
    simp only [Fintype.card_option, Fintype.card_sum, Nat.cast_add, Nat.cast_one] at hh
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card J)]
  have horbit (j i) (_hi : i ∈ anchoredOptionInputs j) : (rows j i).orbit = (base i).orbit := by
    rcases i with _ | ((_ | k) | k)
    · exact (hU j).2.1
    · exact (hV j).2.1
    · rfl
    · rfl
  have hcomp (j i) (_hi : i ∈ anchoredOptionInputs j) : (rows j i).ComplexityLE p := by
    rcases i with _ | ((_ | k) | k)
    · exact (hU j).1
    · exact (hV j).1
    · exact (hA k).1
    · exact (hB k).1
  have hcap (j i) (_hi : i ∈ anchoredOptionInputs j) : (rows j i).normBound ≤ 1 := by
    rcases i with _ | ((_ | k) | k)
    · exact (hU j).2.2
    · exact (hV j).2.2
    · exact (hA k).2
    · exact (hB k).2
  have hheight (j i) (_hi : i ∈ anchoredOptionInputs j) (t) :
      rationalLogHeight (freq j i ((D i).basis t)) ≤ p := by
    rcases i with _ | ((_ | k) | k)
    · exact heta j t
    · change rationalLogHeight ((-theta j) ((D (some (.inl none))).basis t)) ≤ p
      simpa [rationalLogHeight] using htheta j t
    · exact halpha k t
    · exact hbeta k t
  have hvert (j i) (_hi : i ∈ anchoredOptionInputs j) (z)
      (hz : z ∈ (D i).filtration.realification.subgroup s) (x) :
      (rows j i).observable (z • x) = CircleFourier.character
        ((realifyFunctional (freq j i) z.coord : ℝ) : CircleFourier.Circle) * (rows j i).observable x := by
    rcases i with _ | ((_ | k) | k)
    · exact hvertU j z hz x
    · exact (V j).conjugate_vertical (theta j) (hvertV j) z hz x
    · exact hvertA k z hz x
    · exact hvertB k z hz x
  have hbias' (j) : Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox (origin j) (lengths j),
      ∏ i ∈ anchoredOptionInputs j, (rows j i).eval x‖ := by
    simpa only [rows, anchoredOptionObservableData_product] using hbias j
  exact hfactor D base rows anchoredOptionInputs freq hp hcard hJ hσ hD horbit hcomp hcap hheight hvert
    weight hFlayers origin lengths hlengths hbias' side hside hrelative

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module VectorPolynomial
open scoped TensorProduct BigOperators

theorem exists_anchored_option_mode_factorization (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {J σ : Type*} [Fintype J] [Fintype σ] [DecidableEq σ] {L : (Option (Option J ⊕ J)) → Type*}
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {d : (Option (Option J ⊕ J)) → ℕ}
  [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
  [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
  [TopologicalSpace (ℝ ⊗[ℚ] (∀ i, L i))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L i))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, L i))] [T2Space (ℝ ⊗[ℚ] (∀ i, L i))]
    (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))
    (P : (D none).Niltest (fun _ : σ => 1)) (P₀ : (D (some (.inl none))).Niltest (fun _ : σ => 1))
    (U : J → (D none).Niltest (fun _ : σ => 1)) (V : J → (D (some (.inl none))).Niltest (fun _ : σ => 1))
    (A : ∀ j, (D (some (.inl (some j)))).Niltest (fun _ : σ => 1)) (B : ∀ j, (D (some (.inr j))).Niltest (fun _ : σ => 1))
    (eta : J → L none →ₗ[ℚ] ℚ) (theta : J → L (some (.inl none)) →ₗ[ℚ] ℚ)
    {p : ℝ} (_hp : 2 ≤ p) (_hcard : (Fintype.card (Option (Option J ⊕ J)) : ℝ) ≤ p)
    (_hσ : (Fintype.card σ : ℝ) ≤ p)
    (_hD : ∀ i, (D i).GeometryComplexityLE p)
    (_hU : ∀ j, (U j).ComplexityLE p ∧ (U j).orbit = P.orbit ∧ (U j).normBound ≤ 1)
    (_hV : ∀ j, (V j).ComplexityLE p ∧ (V j).orbit = P₀.orbit ∧ (V j).normBound ≤ 1)
    (_hA : ∀ j, (A j).ComplexityLE p ∧ (A j).normBound ≤ 1)
    (_hB : ∀ j, (B j).ComplexityLE p ∧ (B j).normBound ≤ 1)
    (_heta : ∀ j k, rationalLogHeight (eta j ((D none).basis k)) ≤ p)
    (_htheta : ∀ j k, rationalLogHeight (theta j ((D (some (.inl none))).basis k)) ≤ p)
    (_hvertU : ∀ j z, z ∈ (D none).filtration.realification.subgroup s → ∀ x,
      (U j).observable (z • x) = CircleFourier.character
        ((realifyFunctional (eta j) z.coord : ℝ) : CircleFourier.Circle) * (U j).observable x)
    (_hvertV : ∀ j z, z ∈ (D (some (.inl none))).filtration.realification.subgroup s → ∀ x,
      (V j).observable (z • x) = CircleFourier.character
        ((realifyFunctional (theta j) z.coord : ℝ) : CircleFourier.Circle) * (V j).observable x)
    (weight : ∀ i, Fin (d i) → ℕ)
    (hFlayers : ∀ i j, (D i).filtration.layer j = Submodule.span ℚ ((D i).basis '' {k | j ≤ weight i k}))
    (origin : J → σ → ℤ) (lengths : J → σ → ℕ) (_hlengths : ∀ j i, 0 < lengths j i)
    (_hbias : ∀ j, Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox (origin j) (lengths j),
      (U j).eval x * star ((V j).eval x) * (A j).eval x * (B j).eval x‖)
    (side : σ → ℝ) (_hside : ∀ i, Real.exp ((p + C) ^ C) ≤ side i)
    (_hrelative : ∀ j i, Real.exp (-p) * side i ≤ lengths j i),
    let omega := productBasisWeight weight
    let hTotal := pi_layer_span D weight hFlayers
    ∃ (W : LieSubalgebra ℚ (pi D).filtration.AssociatedGraded)
      (v : Fin (Fintype.card (Σ i, Fin (d i))) → (pi D).filtration.AssociatedGraded) (m : ℕ),
      Submodule.span ℚ (Set.range v) = W.toSubmodule ∧
      BasisGradedSubmodule ((pi D).filtration.associatedGradedBasis (pi D).basis omega hTotal)
        omega W.toSubmodule ∧
      (∀ i k, rationalLogHeight
        (((pi D).filtration.associatedGradedBasis (pi D).basis omega hTotal).repr (v i) k) ≤
          (p + C) ^ C) ∧
      0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
      HasFixedProductOrbitFactors D none
        (fun i => (anchoredOptionReferenceData P P₀ A B i).orbit) eta side ((p + C) ^ C) m W := by
  classical
  obtain ⟨c, _, hmodes⟩ := exists_native_vertical_pair_power
  obtain ⟨k, _, hfactor⟩ := exists_anchored_option_product_factorization s hs
  let X : Polynomial ℕ := Polynomial.X
  let Q := X + (X + Polynomial.C c) ^ c + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (Q + (Q + Polynomial.C k) ^ k)
  refine ⟨C, hC, ?_⟩
  intro J σ _ _ _ L _ _ d _ _ _ _ _ _ _ _ D P P₀ U V A B eta theta p
    hp hcard hσ hD hU hV hA hB heta htheta hvertU hvertV
    weight hFlayers origin lengths hlengths hbias side hside hrelative
  have hp0 : 0 ≤ p := by linarith
  let q := p + (p + c) ^ c + 2
  have hpow : 0 ≤ (p + c) ^ c := pow_nonneg (by positivity) _
  have hpq : p ≤ q := by dsimp [q]; linarith
  have hq : 2 ≤ q := by dsimp [q]; linarith
  have hmodeq : (p + c) ^ c ≤ q := by dsimp [q]; linarith
  have hbud : q + (q + k) ^ k ≤ (p + C) ^ C := by
    simpa [Q, X, q, Polynomial.eval₂_pow] using hbudget p hp0
  have hkC : (q + k) ^ k ≤ (p + C) ^ C := by linarith
  have hsidepos (i) : 0 < side i := (Real.exp_pos _).trans_le (hside i)
  have hmodes' (j : J) := hmodes (D (some (.inl (some j)))) (D (some (.inr j)))
    (A j) (B j) p hp0 (hA j).1 (hB j).1
    (by exact_mod_cast (hA j).2) (by exact_mod_cast (hB j).2)
    (translatedIntegerBox (origin j) (lengths j))
    (by
      refine ⟨origin j, (mem_translatedIntegerBox _ _ _).mpr ?_⟩
      intro i
      have hi := hlengths j i
      constructor <;> omega)
    (fun x => x) (fun x => (U j).eval x * star ((V j).eval x))
    (by
      intro x _
      rw [norm_mul, norm_star]
      have hu : ‖(U j).eval x‖ ≤ 1 :=
        ((U j).norm_eval_le x).trans (by exact_mod_cast (hU j).2.2)
      have hv : ‖(V j).eval x‖ ≤ 1 :=
        ((V j).norm_eval_le x).trans (by exact_mod_cast (hV j).2.2)
      simpa only [one_mul] using mul_le_mul hu hv (norm_nonneg _) zero_le_one)
    (hbias j)
  choose alpha beta A' B' hAc hAo hAn hBc hBo hBn hAh hBh hAv hBv hcorr using hmodes'
  have hAcap (j) : (A' j).normBound ≤ 1 := by rw [hAn j]; exact (hA j).2
  have hBcap (j) : (B' j).normBound ≤ 1 := by rw [hBn j]; exact (hB j).2
  have hcorrq (j) : Real.exp (-q) ≤ ‖𝔼 x ∈ translatedIntegerBox (origin j) (lengths j),
      (U j).eval x * star ((V j).eval x) * (A' j).eval x * (B' j).eval x‖ :=
    (Real.exp_le_exp.mpr (neg_le_neg hmodeq)).trans (hcorr j)
  obtain ⟨W, v, m, κ, slow, middle, rat, hv, hW, hh, hf, hm, hmb, hκ, heq,
      hslow, hrat, hm0, hr0, hcoeff, hvalues⟩ :=
    hfactor D P P₀ U V A' B' eta theta alpha beta hq (hcard.trans hpq) (hσ.trans hpq)
      (fun i => (hD i).mono (D i) hpq)
      (fun j => ⟨(hU j).1.mono hpq, (hU j).2⟩)
      (fun j => ⟨(hV j).1.mono hpq, (hV j).2⟩)
      (fun j => ⟨(hAc j).mono hmodeq, hAcap j⟩)
      (fun j => ⟨(hBc j).mono hmodeq, hBcap j⟩)
      (fun j i => (heta j i).trans hpq) (fun j i => (htheta j i).trans hpq)
      (fun j i => (hAh j i).trans hmodeq) (fun j i => (hBh j i).trans hmodeq)
      hvertU hvertV hAv hBv weight hFlayers origin lengths hlengths hcorrq side
      (fun i => (Real.exp_le_exp.mpr hkC).trans (hside i))
      (fun j i => (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hpq))
        (hsidepos i).le).trans (hrelative j i))
  refine ⟨W, v, m, hv, hW, (fun i j => (hh i j).trans hkC), hm,
    hmb.trans (Real.exp_le_exp.mpr hkC), ?_⟩
  refine ⟨(fun j => selectedOrbitFrequencies
      (anchoredOptionFrequencyData eta theta alpha beta j) (anchoredOptionInputs j)), ?_, hf,
    κ, slow, middle, rat, hκ, ?_, ?_, hrat, hm0, hr0, hcoeff, hvalues⟩
  · intro j
    simp [selectedOrbitFrequencies, anchoredOptionFrequencyData, anchoredOptionInputs]
  · have hbase : (fun i => (anchoredOptionReferenceData P P₀ A' B' i).orbit) =
        (fun i => (anchoredOptionReferenceData P P₀ A B i).orbit) := by
      funext i
      rcases i with _ | ((_ | j) | j)
      · rfl
      · rfl
      · exact hAo j
      · exact hBo j
    simpa only [hbase] using heq
  · exact (pi D).filtration.polynomialSlowBound_mono (pi D).basis (fun _ => 1)
      side hsidepos (Real.exp_le_exp.mpr hkC) slow hslow

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module VectorPolynomial
open scoped TensorProduct BigOperators

theorem exists_common_anchored_option_factors (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {G J σ : Type*} [Fintype J] [Fintype σ] [DecidableEq σ] {L : (Option (Option J ⊕ J)) → Type*}
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {d : (Option (Option J ⊕ J)) → ℕ}
  [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
  [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
  [TopologicalSpace (ℝ ⊗[ℚ] (∀ i, L i))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L i))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, L i))] [T2Space (ℝ ⊗[ℚ] (∀ i, L i))]
    (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))
    (H : Finset G) (_hH : H.Nonempty)
    (P : G → (D none).Niltest (fun _ : σ => 1)) (P₀ : (D (some (.inl none))).Niltest (fun _ : σ => 1))
    (U : G → J → (D none).Niltest (fun _ : σ => 1)) (V : J → (D (some (.inl none))).Niltest (fun _ : σ => 1))
    (A : ∀ j, (D (some (.inl (some j)))).Niltest (fun _ : σ => 1)) (B : G → ∀ j, (D (some (.inr j))).Niltest (fun _ : σ => 1))
    (eta : G → J → L none →ₗ[ℚ] ℚ) (theta : J → L (some (.inl none)) →ₗ[ℚ] ℚ)
    {p : ℝ} (_hp : 2 ≤ p) (_hcard : (Fintype.card (Option (Option J ⊕ J)) : ℝ) ≤ p)
    (_hσ : (Fintype.card σ : ℝ) ≤ p)
    (_hD : ∀ i, (D i).GeometryComplexityLE p)
    (_hU : ∀ h ∈ H, ∀ j, (U h j).ComplexityLE p ∧ (U h j).orbit = (P h).orbit ∧ (U h j).normBound ≤ 1)
    (_hV : ∀ j, (V j).ComplexityLE p ∧ (V j).orbit = P₀.orbit ∧ (V j).normBound ≤ 1)
    (_hA : ∀ j, (A j).ComplexityLE p ∧ (A j).normBound ≤ 1)
    (_hB : ∀ h ∈ H, ∀ j, (B h j).ComplexityLE p ∧ (B h j).normBound ≤ 1)
    (_heta : ∀ h ∈ H, ∀ j k, rationalLogHeight (eta h j ((D none).basis k)) ≤ p)
    (_htheta : ∀ j k, rationalLogHeight (theta j ((D (some (.inl none))).basis k)) ≤ p)
    (_hvertU : ∀ h ∈ H, ∀ j z, z ∈ (D none).filtration.realification.subgroup s → ∀ x,
      (U h j).observable (z • x) = CircleFourier.character
        ((realifyFunctional (eta h j) z.coord : ℝ) : CircleFourier.Circle) * (U h j).observable x)
    (_hvertV : ∀ j z, z ∈ (D (some (.inl none))).filtration.realification.subgroup s → ∀ x,
      (V j).observable (z • x) = CircleFourier.character
        ((realifyFunctional (theta j) z.coord : ℝ) : CircleFourier.Circle) * (V j).observable x)
    (_hinvariant : ∀ h ∈ H, ∀ z, z ∈ (D none).filtration.realification.subgroup s →
      (∀ j, realifyFunctional (eta h j) z.coord = 0) → ∀ x,
        (P h).observable (z • x) = (P h).observable x)
    (weight : ∀ i, Fin (d i) → ℕ)
    (hFlayers : ∀ i j, (D i).filtration.layer j = Submodule.span ℚ ((D i).basis '' {k | j ≤ weight i k}))
    (origin : G → J → σ → ℤ) (lengths : G → J → σ → ℕ) (_hlengths : ∀ h ∈ H, ∀ j i, 0 < lengths h j i)
    (_hbias : ∀ h ∈ H, ∀ j, Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox (origin h j) (lengths h j),
      (U h j).eval x * star ((V j).eval x) * (A j).eval x * (B h j).eval x‖)
    (side : σ → ℝ) (_hside : ∀ i, Real.exp ((p + C) ^ C) ≤ side i)
    (_hrelative : ∀ h ∈ H, ∀ j i, Real.exp (-p) * side i ≤ lengths h j i),
    let omega := productBasisWeight weight
    let hTotal := pi_layer_span D weight hFlayers
    ∃ (W : LieSubalgebra ℚ (pi D).filtration.AssociatedGraded)
      (v : Fin (Fintype.card (Σ i, Fin (d i))) → (pi D).filtration.AssociatedGraded)
      (m : ℕ) (H' : Finset G),
      H' ⊆ H ∧ H'.Nonempty ∧ Real.exp (-((p + C) ^ C)) * H.card ≤ (H'.card : ℝ) ∧
      Submodule.span ℚ (Set.range v) = W.toSubmodule ∧
      BasisGradedSubmodule ((pi D).filtration.associatedGradedBasis (pi D).basis omega hTotal)
        omega W.toSubmodule ∧
      (∀ i k, rationalLogHeight
        (((pi D).filtration.associatedGradedBasis (pi D).basis omega hTotal).repr (v i) k) ≤
          (p + C) ^ C) ∧
      0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
      (∀ h ∈ H', HasFixedProductOrbitFactors D none
        (fun i => (anchoredOptionReferenceData (P h) P₀ A (B h) i).orbit)
        (eta h) side ((p + C) ^ C) m W) ∧
      ∃ freq : ({h // h ∈ H'} × J) → ∀ i, L i →ₗ[ℚ] ℚ,
        (∀ j x, x ∈ (pi D).filtration.realGradedRefiltrationLayer W s →
          realifyFunctional (piFrequency (freq j)) x = 0) ∧
        (∀ h ∈ H', ∀ z, z ∈ (D none).filtration.realification.subgroup s →
          (∀ j, realifyFunctional (freq j none) z.coord = 0) → ∀ x,
            (P h).observable (z • x) = (P h).observable x) := by
  classical
  obtain ⟨c, _, hfactor⟩ := exists_anchored_option_mode_factorization s hs
  let X : Polynomial ℕ := Polynomial.X
  let Q := (X + Polynomial.C c) ^ c + (X + 2) ^ 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (Q + ((Q + 2) ^ 5 + Q))
  refine ⟨C, hC, ?_⟩
  intro G J σ _ _ _ L _ _ d _ _ _ _ _ _ _ _ D H hH P P₀ U V A B eta theta p
    hp hcard hσ hD hU hV hA hB heta htheta hvertU hvertV hinvariant
    weight hFlayers origin lengths hlengths hbias side hside hrelative
  have hp0 : 0 ≤ p := by linarith
  let q := (p + c) ^ c + (p + 2) ^ 2
  have hpow : 0 ≤ (p + c) ^ c := pow_nonneg (by positivity) _
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hfactorq : (p + c) ^ c ≤ q := le_add_of_nonneg_right (sq_nonneg _)
  have hdimq : (p + 2) ^ 2 ≤ q := le_add_of_nonneg_left hpow
  have hbud : q + ((q + 2) ^ 5 + q) ≤ (p + C) ^ C := by
    simpa [Q, X, q, Polynomial.eval₂_pow] using hbudget p hp0
  have hqC : q ≤ (p + C) ^ C := by
    have hn : 0 ≤ (q + 2) ^ 5 := by positivity
    linarith
  have hloss : (q + 2) ^ 5 + q ≤ (p + C) ^ C := by linarith
  have hsidepos (i) : 0 < side i := (Real.exp_pos _).trans_le (hside i)
  let g := fun h i => (anchoredOptionReferenceData (P h) P₀ A (B h) i).orbit
  have hdata (h : G) (hh : h ∈ H) :
      ∃ (W : LieSubalgebra ℚ (pi D).filtration.AssociatedGraded)
        (v : Fin (Fintype.card (Σ i, Fin (d i))) → (pi D).filtration.AssociatedGraded) (m : ℕ),
        Submodule.span ℚ (Set.range v) = W.toSubmodule ∧
        BasisGradedSubmodule ((pi D).filtration.associatedGradedBasis (pi D).basis
          (productBasisWeight weight) (pi_layer_span D weight hFlayers))
          (productBasisWeight weight) W.toSubmodule ∧
        (∀ i j, rationalLogHeight
          (((pi D).filtration.associatedGradedBasis (pi D).basis
            (productBasisWeight weight) (pi_layer_span D weight hFlayers)).repr (v i) j) ≤ q) ∧
        0 < m ∧ (m : ℝ) ≤ Real.exp q ∧
        HasFixedProductOrbitFactors D none (g h) (eta h) side q m W := by
    obtain ⟨W, v, m, hv, hW, hheight, hm, hmp, hf⟩ :=
      hfactor D (P h) P₀ (U h) V A (B h) (eta h) theta hp hcard hσ hD
        (hU h hh) hV hA (hB h hh) (heta h hh) htheta (hvertU h hh) hvertV
        weight hFlayers (origin h) (lengths h) (hlengths h hh) (hbias h hh) side
        (fun i => (Real.exp_le_exp.mpr (hfactorq.trans hqC)).trans (hside i)) (hrelative h hh)
    exact ⟨W, v, m, hv, hW, (fun i j => (hheight i j).trans hfactorq), hm,
      hmp.trans (Real.exp_le_exp.mpr hfactorq), hf.mono D none hfactorq hsidepos⟩
  have hdim : (Fintype.card (Σ i, Fin (d i)) : ℝ) ≤ q :=
    ((pi_geometry D hp0 hcard hD).1).trans hdimq
  obtain ⟨W, v, m, H', hsub, hnonempty, hlarge, hv, hW, hheight, hm, hmp, hf⟩ :=
    exists_common_product_orbit_factors D none weight hFlayers H hH g eta side hq0 hdim hdata
  have hf' (h : G) (hh : h ∈ H') :
      HasFixedProductOrbitFactors D none (g h) (eta h) side ((p + C) ^ C) m W :=
    (hf h hh).mono D none hqC hsidepos
  obtain ⟨freq, hfreq, hinv⟩ := exists_common_product_frequency_family D none H'
    g eta side ((p + C) ^ C) m W hf' (fun h => (P h).observable)
    (fun h hh => hinvariant h (hsub hh))
  refine ⟨W, v, m, H', hsub, hnonempty, ?_, hv, hW,
    (fun i j => (hheight i j).trans hqC), hm, hmp.trans (Real.exp_le_exp.mpr hqC),
    hf', freq, hfreq, hinv⟩
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hloss))
    (Nat.cast_nonneg _)).trans hlarge

end Erdos3.RationalFilteredNilmanifold

end

section

universe u

namespace Erdos3.PositiveShiftBasis

open Module RationalFilteredNilmanifold NilpotentLieFiltration
open scoped TensorProduct BigOperators

attribute [local instance] PositiveShiftBasis.lie PositiveShiftBasis.algebra
  PositiveShiftBasis.topology PositiveShiftBasis.topologicalAdd
  PositiveShiftBasis.continuousSMul PositiveShiftBasis.hausdorff
attribute [local instance_reducible] optionLieSpace

theorem exists_common_product_factors (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {q : ℝ} {a J : ZMod N → ℝ}
      (B : PositiveShiftBasis.{u} s N q a J) {L M : Fin B.count → Type u}
      [∀ j, LieRing (L j)] [∀ j, LieAlgebra ℚ (L j)]
      [∀ j, LieRing (M j)] [∀ j, LieAlgebra ℚ (M j)] {d e : Fin B.count → ℕ}
      [∀ j, TopologicalSpace (ℝ ⊗[ℚ] L j)] [∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] L j)]
      [∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] L j)] [∀ j, T2Space (ℝ ⊗[ℚ] L j)]
      [∀ j, TopologicalSpace (ℝ ⊗[ℚ] M j)] [∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] M j)]
      [∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] M j)] [∀ j, T2Space (ℝ ⊗[ℚ] M j)]
      (D : ∀ j, RationalFilteredNilmanifold (L j) s (d j))
      (E : ∀ j, RationalFilteredNilmanifold (M j) s (e j))
      (w : Fin B.dim → ℕ) (v : ∀ j, Fin (d j) → ℕ) (v' : ∀ j, Fin (e j) → ℕ)
      (hw : ∀ k, B.model.filtration.layer k = Submodule.span ℚ (B.model.basis '' {i | k ≤ w i}))
      (hv : ∀ j k, (D j).filtration.layer k = Submodule.span ℚ ((D j).basis '' {i | k ≤ v j i}))
      (hv' : ∀ j k, (E j).filtration.layer k = Submodule.span ℚ ((E j).basis '' {i | k ≤ v' j i}))
      (A : ∀ j, (D j).Niltest (fun _ : Unit => 1))
      (R : ZMod N → ∀ j, (E j).Niltest (fun _ : Unit => 1))
      (H : Finset (ZMod N)) (h₀ : ZMod N), H ⊆ B.shifts → h₀ ∈ B.shifts →
      ∀ {p : ℝ}, 2 ≤ p → q ≤ p → Real.exp (-p) * N ≤ (H.card : ℝ) →
      (∀ j, (D j).GeometryComplexityLE p) → (∀ j, (E j).GeometryComplexityLE p) →
      (∀ j, (A j).ComplexityLE p ∧ (A j).normBound ≤ 1) →
      (∀ h ∈ H, ∀ j, (R h j).ComplexityLE p ∧ (R h j).normBound ≤ 1) →
      ∀ (origin : ZMod N → Fin B.count → Unit → ℤ) (lengths : ZMod N → Fin B.count → Unit → ℕ),
      (∀ h ∈ H, ∀ j i, 0 < lengths h j i) →
      (∀ h ∈ H, ∀ j, Real.exp (-p) ≤
        ‖𝔼 x ∈ translatedIntegerBox (origin h j) (lengths h j),
          (B.mode h j).eval x * star ((B.mode h₀ j).eval x) * (A j).eval x * (R h j).eval x‖) →
      (∀ h ∈ H, ∀ j i, Real.exp (-p) * N ≤ (lengths h j i : ℝ)) →
      Real.exp ((p + C) ^ C) ≤ N →
      let T := B.anchoredFactors D E
      let weight := B.anchoredWeights w v v'
      let hT := B.anchoredFactors_layers D E w v v' hw hv hv'
      ∃ (W : LieSubalgebra ℚ (pi T).filtration.AssociatedGraded)
        (b : Fin (Fintype.card (Σ i, Fin (B.anchoredDimension d e i))) → (pi T).filtration.AssociatedGraded)
        (m : ℕ) (H' : Finset (ZMod N)),
        H' ⊆ H ∧ H'.Nonempty ∧ Real.exp (-((p + C) ^ C)) * N ≤ (H'.card : ℝ) ∧
        Submodule.span ℚ (Set.range b) = W.toSubmodule ∧
        BasisGradedSubmodule ((pi T).filtration.associatedGradedBasis (pi T).basis
          (productBasisWeight weight) (pi_layer_span T weight hT))
          (productBasisWeight weight) W.toSubmodule ∧
        (∀ i k, rationalLogHeight (((pi T).filtration.associatedGradedBasis (pi T).basis
          (productBasisWeight weight) (pi_layer_span T weight hT)).repr (b i) k) ≤ (p + C) ^ C) ∧
        0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        (∀ h ∈ H', HasFixedProductOrbitFactors T none
          (fun i => (anchoredOptionReferenceData (B.test h) (B.test h₀) A (R h) i).orbit)
          (B.frequency h) (fun _ : Unit => (N : ℝ)) ((p + C) ^ C) m W) ∧
        ∃ freq : ({h // h ∈ H'} × Fin B.count) → ∀ i, B.anchoredLieSpace L M i →ₗ[ℚ] ℚ,
          (∀ j x, x ∈ (pi T).filtration.realGradedRefiltrationLayer W s →
            realifyFunctional (piFrequency (freq j)) x = 0) ∧
          (∀ h ∈ H', ∀ z : B.model.RealGroup, z ∈ B.model.filtration.realification.subgroup s →
            (∀ j, realifyFunctional (freq j none) z.coord = 0) → ∀ x,
              (B.test h).observable (z • x) = (B.test h).observable x) := by
  classical
  obtain ⟨c, _, hfactor⟩ := exists_common_anchored_option_factors s hs
  let X : Polynomial ℕ := Polynomial.X
  let P := 2 * X + 4
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((P + Polynomial.C c) ^ c + X + P)
  refine ⟨C, hC, ?_⟩
  intro N _ q a J B L M _ _ _ _ d e _ _ _ _ _ _ _ _ D E w v v' hw hv hv' A R H h₀
    hsub hh₀ p hp hqp hH hD hE hA hR origin lengths hlengths hbias hrelative hN
  let T := B.anchoredFactors D E
  let weight := B.anchoredWeights w v v'
  have hT := B.anchoredFactors_layers D E w v v' hw hv hv'
  let : FiniteDimensional ℚ (∀ i, B.anchoredLieSpace L M i) :=
    (productFinBasis T).finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i, B.anchoredLieSpace L M i))
  let := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] (∀ i, B.anchoredLieSpace L M i))
  let := realification_moduleTopology_t2 (pi T).basis
  let t := 2 * p + 4
  have hp0 : 0 ≤ p := by linarith
  have ht : 2 ≤ t := by dsimp [t]; linarith
  have hpt : p ≤ t := by dsimp [t]; linarith
  have hqt : q ≤ t := hqp.trans hpt
  have hbud : (t + c) ^ c + p + t ≤ (p + C) ^ C := by
    simpa [P, X, t, Polynomial.eval₂_pow] using hbudget p hp0
  have hfC : (t + c) ^ c ≤ (p + C) ^ C := by linarith
  have hloss : (t + c) ^ c + p ≤ (p + C) ^ C := by linarith
  have hNm : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hHn : H.Nonempty := Finset.card_pos.mp (by
    exact_mod_cast ((mul_pos (Real.exp_pos (-p)) hNm).trans_le hH))
  have hm : (B.count : ℝ) ≤ p := (Nat.cast_le.mpr B.count_le_dim).trans (B.geometry.1.trans hqp)
  have hcard : (Fintype.card (Option (Option (Fin B.count) ⊕ Fin B.count)) : ℝ) ≤ t := by
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    dsimp [t]
    linarith
  have hgeometry (i) : (T i).GeometryComplexityLE t :=
    (B.anchoredFactors_geometry D E hqp hD hE i).mono (T i) hpt
  obtain ⟨W, b, m, H', hHH, hH'n, hlarge, hspan, hgraded, hheight, hmpos, hmbound, hfactors, freq, hfreq, hinv⟩ :=
    hfactor T H hHn B.test (B.test h₀) B.mode (B.mode h₀) A R B.frequency (B.frequency h₀)
      ht hcard (by simpa only [Fintype.card_unit, Nat.cast_one] using (by linarith : (1 : ℝ) ≤ t))
      hgeometry
      (fun h hh j => ⟨(B.mode_complexity h (hsub hh) j).mono hqt, B.mode_orbit h (hsub hh) j, B.mode_norm h (hsub hh) j⟩)
      (fun j => ⟨(B.mode_complexity h₀ hh₀ j).mono hqt, B.mode_orbit h₀ hh₀ j, B.mode_norm h₀ hh₀ j⟩)
      (fun j => ⟨(hA j).1.mono hpt, (hA j).2⟩)
      (fun h hh j => ⟨(hR h hh j).1.mono hpt, (hR h hh j).2⟩)
      (fun h hh j i => (B.frequency_height h (hsub hh) j i).trans hqt)
      (fun j i => (B.frequency_height h₀ hh₀ j i).trans hqt)
      (fun h hh => B.mode_vertical h (hsub hh)) (B.mode_vertical h₀ hh₀)
      (fun h hh => B.test_invariant h (hsub hh)) weight hT origin lengths hlengths
      (fun h hh j => (Real.exp_le_exp.mpr (neg_le_neg hpt)).trans (hbias h hh j))
      (fun _ : Unit => (N : ℝ)) (fun _ => (Real.exp_le_exp.mpr hfC).trans hN)
      (fun h hh j i => (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hpt)) hNm.le).trans
        (hrelative h hh j i))
  refine ⟨W, b, m, H', hHH, hH'n, ?_, hspan, hgraded,
    (fun i k => (hheight i k).trans hfC), hmpos, hmbound.trans (Real.exp_le_exp.mpr hfC),
    (fun h hh => (hfactors h hh).mono T none hfC (fun _ => hNm)), freq, hfreq, hinv⟩
  calc
    _ ≤ Real.exp (-((t + c) ^ c + p)) * N :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hloss)) hNm.le
    _ = Real.exp (-((t + c) ^ c)) * (Real.exp (-p) * N) := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ Real.exp (-((t + c) ^ c)) * H.card := mul_le_mul_of_nonneg_left hH (Real.exp_pos _).le
    _ ≤ H'.card := hlarge

end Erdos3.PositiveShiftBasis

end

section

universe u

namespace Erdos3.PositiveShiftBasis

open Module RationalFilteredNilmanifold NilpotentLieFiltration
open scoped TensorProduct BigOperators

attribute [local instance] PositiveShiftBasis.lie PositiveShiftBasis.algebra
  PositiveShiftBasis.topology PositiveShiftBasis.topologicalAdd
  PositiveShiftBasis.continuousSMul PositiveShiftBasis.hausdorff

theorem exists_prescribed_common_factorization (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ PrescribedCommonFactorizationSpec.{u} s C := by
  classical
  obtain ⟨c, _, hlower⟩ := exists_prescribed_lower_inputs s
  obtain ⟨k, _, hcommon⟩ := exists_common_product_factors s hs
  let X : Polynomial ℕ := Polynomial.X
  let V := (X + Polynomial.C c) ^ c
  let P := X + 2 + V
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (V + (P + Polynomial.C k) ^ k + P)
  refine ⟨C, hC, ?_⟩
  dsimp only [PrescribedCommonFactorizationSpec]
  intro N _ q a J B w hw L _ _ d _ _ _ _ D _ _ _ _ _ _ _ _ T H hH p hp hqp hsize hTc hTn χ hvert hcorr hN
  have hp0 : 0 ≤ p := by linarith
  let r := p + 2 + (p + c) ^ c
  have hV0 : 0 ≤ (p + c) ^ c := by positivity
  have hpr : p ≤ r := by dsimp [r]; linarith
  have hVr : (p + c) ^ c ≤ r := by dsimp [r]; linarith
  have hr : 2 ≤ r := by dsimp [r]; linarith
  have hr0 : 0 ≤ r := by linarith
  have hbud : (p + c) ^ c + (r + k) ^ k + r ≤ (p + C) ^ C := by
    simpa [V, P, X, r, Polynomial.eval₂_pow] using hbudget p hp0
  have hk0 : 0 ≤ (r + k) ^ k := by positivity
  have hVC : (p + c) ^ c ≤ (p + C) ^ C := by linarith
  have hkC : (r + k) ^ k ≤ (p + C) ^ C := by linarith
  obtain ⟨F, hFfull, hFquot, hFheight, h₀, hh₀, branches, S₀, hS₀H, hS₀n, hS₀large,
      A, R, η, γ, rSq, hA, hR, hinterval⟩ := hlower B D T H hH hp hqp hsize hTc hTn χ hvert hcorr
  let E := fun j => (F (j, true)).quotientModel
  let Q := fun j => (F (j, false)).quotientModel
  choose v hv using fun j => (F (j, true)).quotientModel_adapted
  choose v' hv' using fun j => (F (j, false)).quotientModel_adapted
  choose start len hlen hbound hshort hvol hbias using hinterval
  let origin (h : ZMod N) (j : Fin B.count) : Unit → ℤ :=
    if hh : h ∈ S₀ then fun _ => (start h hh j : ℤ) else 0
  let lengths (h : ZMod N) (j : Fin B.count) : Unit → ℕ :=
    if hh : h ∈ S₀ then fun _ => len h hh j else fun _ => 1
  have hlengths (h) (hh : h ∈ S₀) (j i) : 0 < lengths h j i := by
    simpa only [lengths, dite_eq_left hh] using hlen h hh j
  have hcorr' (h) (hh : h ∈ S₀) (j) : Real.exp (-r) ≤
      ‖𝔼 x ∈ translatedIntegerBox (origin h j) (lengths h j),
        (B.mode h j).eval x * star ((B.mode h₀ j).eval x) * (A j).eval x * (R h j).eval x‖ := by
    simpa only [origin, lengths, dite_eq_left hh] using
      (Real.exp_le_exp.mpr (neg_le_neg hVr)).trans (hbias h hh j)
  have hrelative (h) (hh : h ∈ S₀) (j i) : Real.exp (-r) * N ≤ (lengths h j i : ℝ) := by
    simpa only [lengths, dite_eq_left hh] using
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hVr)) (Nat.cast_nonneg N)).trans (hvol h hh j)
  have hsize' : Real.exp (-r) * N ≤ (S₀.card : ℝ) :=
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hVr)) (Nat.cast_nonneg N)).trans hS₀large
  have hRsmall (h j) : (R h j).ComplexityLE r ∧ (R h j).normBound ≤ 1 := by
    obtain ⟨_, _, _, _, hn, hc, _⟩ := hR h j
    exact ⟨hc.mono hVr, hn⟩
  obtain ⟨W, b, m, S, hSS₀, hSn, hSlarge, hspan, hgraded, hheight, hm, hmb, hfactors, freq, hfreq, hinv⟩ :=
    hcommon B E Q w v v' hw hv hv' A R S₀ h₀ (hS₀H.trans hH) (hH hh₀)
      hr (hqp.trans hpr) hsize'
      (fun j => (hFquot (j, true)).mono (E j) hVr)
      (fun j => (hFquot (j, false)).mono (Q j) hVr)
      (fun j => ⟨(hA j).2.1.mono hVr, (hA j).1⟩) (fun h _ j => hRsmall h j)
      origin lengths hlengths hcorr' hrelative ((Real.exp_le_exp.mpr hkC).trans hN)
  let G : B.CommonFactorization E Q A R h₀ H ((r + k) ^ k) := {
    weight := B.anchoredWeights w v v'
    adapted := B.anchoredFactors_layers E Q w v v' hw hv hv'
    subalgebra := W
    spanning := b
    span_eq := hspan
    graded := hgraded
    height := hheight
    denominator := m
    denominator_pos := hm
    denominator_bound := hmb
    shifts := S
    shifts_sub := hSS₀.trans hS₀H
    shifts_nonempty := hSn
    shifts_large := hSlarge
    factors := hfactors
    frequency := freq
    frequency_zero := hfreq
    invariant := hinv }
  refine ⟨F, (fun i => (hFfull i).mono (F i).fullModel hVC),
    (fun i => (hFquot i).mono (F i).quotientModel hVC),
    (fun i j l => (hFheight i j l).trans hVC), h₀, hh₀, branches, A, R, η, γ, rSq, ?_, ?_, ⟨G.mono hkC⟩⟩
  · exact fun j => ⟨(hA j).1, (hA j).2.1.mono hVC, (hA j).2.2⟩
  · intro h j
    obtain ⟨hγ, hη, hnorm, hOrbit, hn, hc, hval⟩ := hR h j
    exact ⟨hγ, (fun i => (hη i).trans (Real.exp_le_exp.mpr hVC)), hnorm, hOrbit, hn, hc.mono hVC, hval⟩

end Erdos3.PositiveShiftBasis

end

section

namespace Erdos3.PositiveShiftBasis

open Module RationalFilteredNilmanifold NilpotentLieFiltration
open scoped TensorProduct BigOperators

attribute [local instance] PositiveShiftBasis.lie PositiveShiftBasis.algebra
  PositiveShiftBasis.topology PositiveShiftBasis.topologicalAdd
  PositiveShiftBasis.continuousSMul PositiveShiftBasis.hausdorff

theorem exists_native_partner_contradiction (s c : ℕ) (hc : 2 ≤ c)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon1 : epsilon < 1)
    (hshift : CyclicShiftComparison.{0} (s + 1) (epsilon / 2) c) :
    ∃ C : ℕ, 2 ≤ C ∧ NativePartnerContradictionSpec s C epsilon := by
  classical
  obtain ⟨k, _, hfactor⟩ := exists_prescribed_common_factorization (s + 1) (by omega)
  obtain ⟨d, _, hcontra⟩ := exists_factored_positive_shift_contradiction s c hc hepsilon hepsilon1 hshift
  let X : Polynomial ℕ := Polynomial.X
  let V := (X + Polynomial.C k) ^ k
  let P := X + 2 + V
  let Z := (2 * P + 4) ^ 2 + P + 4
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (Z ^ d + V + P)
  refine ⟨C, hC, ?_⟩
  dsimp only [NativePartnerContradictionSpec]
  intro N _ q f₁ f₂ weight B w hw L _ _ dims _ _ _ _ D _ _ _ _ _ _ _ _ T H
    hH p hp hqp hsize hTc hTn χ hvertical hcorrelation hodd hN hf₁ hf₂ hweight hcompare
  have hp0 : 0 ≤ p := by linarith
  let v := (p + k) ^ k
  let r := p + 2 + v
  have hv0 : 0 ≤ v := by dsimp [v]; positivity
  have hr : 2 ≤ r := by dsimp [r]; linarith
  have hpr : p ≤ r := by dsimp [r]; linarith
  have hvr : v ≤ r := by dsimp [r]; linarith
  have hbud : (productExpansionBudget r + 2) ^ d + v + r ≤ (p + C) ^ C := by
    have heq : productExpansionBudget r + 2 = (2 * r + 4) ^ 2 + r + 4 := by
      dsimp [productExpansionBudget]
      ring
    rw [heq]
    simpa [Z, P, V, X, r, v, Polynomial.eval₂_pow] using hbudget p hp0
  have hcut0 : 0 ≤ (productExpansionBudget r + 2) ^ d := by
    have := (productExpansionBudget_bounds (by linarith : 0 ≤ r)).1
    positivity
  have hvC : v ≤ (p + C) ^ C := by linarith
  have hcutC : (productExpansionBudget r + 2) ^ d ≤ (p + C) ^ C := by linarith
  obtain ⟨Y, hYfull, hYquot, hYheight, anchor, _, branches, A, R, η, γ, rSq, _, hR, ⟨F⟩⟩ :=
    hfactor B w hw D T H hH hp hqp hsize hTc hTn χ hvertical hcorrelation
      ((Real.exp_le_exp.mpr hvC).trans hN)
  let G := F.mono hvr
  have hcomparison : CyclicNiltestUpperComparison.{0} (s + 2) N ((productExpansionBudget r + 2) ^ d)
      (Real.exp (-((productExpansionBudget r + 2) ^ d))) f₁ f₂ := by
    intro K _ _ degree dim _ _ _ _ E hdegree S hS hSc
    exact (hcompare E hdegree S hS (hSc.mono hcutC)).trans
      (Real.exp_le_exp.mpr (neg_le_neg hcutC))
  exact hcontra B (fun j => (Y (j, true)).quotientModel) (fun j => D (j, false))
    (fun j => Y (j, false)) A R anchor H G hH hr (hqp.trans hpr)
    (fun j => (hYquot (j, true)).mono (Y (j, true)).quotientModel hvr)
    (fun j => (hTc (j, false)).1.mono (D (j, false)) hpr)
    (fun j => (hYfull (j, false)).mono (Y (j, false)).fullModel hvr)
    (fun j => (hYquot (j, false)).mono (Y (j, false)).quotientModel hvr)
    (fun j i l => (hYheight (j, false) i l).trans hvr)
    (fun j => (T (j, false)).orbit) branches η γ rSq
    (fun h _ j => (hR h j).1)
    (fun h _ j i => ((hR h j).2.1 i).trans (Real.exp_le_exp.mpr hvr))
    (fun h _ j => (hR h j).2.2.1) (fun h _ j => (hR h j).2.2.2.1)
    hodd ((Real.exp_le_exp.mpr hcutC).trans hN)
    (fun n => ⟨(hf₁ n).1, (hf₁ n).2.trans (Real.exp_le_exp.mpr hpr)⟩)
    (fun n => ⟨(hf₂ n).1, (hf₂ n).2.trans (Real.exp_le_exp.mpr hpr)⟩)
    (fun n => ⟨(hweight n).1, (hweight n).2.trans (Real.exp_le_exp.mpr hpr)⟩)
    hcomparison

end Erdos3.PositiveShiftBasis

end

section

namespace Erdos3.PositiveShiftBasis

open Module RationalFilteredNilmanifold NilpotentLieFiltration CircleFourier
open scoped TensorProduct BigOperators

attribute [local instance] PositiveShiftBasis.lie PositiveShiftBasis.algebra
  PositiveShiftBasis.topology PositiveShiftBasis.topologicalAdd
  PositiveShiftBasis.continuousSMul PositiveShiftBasis.hausdorff

theorem exists_native_partner_pair_contradiction (s c : ℕ) (hc : 2 ≤ c)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon1 : epsilon < 1)
    (hshift : CyclicShiftComparison.{0} (s + 1) (epsilon / 2) c) :
    ∃ C : ℕ, 2 ≤ C ∧ NativePartnerPairContradictionSpec s C epsilon := by
  classical
  obtain ⟨C, hC, hcontra⟩ := exists_native_partner_contradiction s c hc hepsilon hepsilon1 hshift
  refine ⟨C, hC, ?_⟩
  dsimp only [NativePartnerPairContradictionSpec]
  intro N _ q f₁ f₂ weight B w hw L M _ _ _ _ d e _ _ _ _ _ _ _ _ D E V W H
    hH p hp hqp hsize hV hW hVn hWn χ χ' hχ hχ' hbias hodd hN hf₁ hf₂ hweight hcompare
  let K : Fin B.count × Bool → Type := fun j => BoolLieFamily (L j.1) (M j.1) j.2
  let dims : Fin B.count × Bool → ℕ := fun j => Bool.rec (e j.1) (d j.1) j.2
  let T : ∀ j, RationalFilteredNilmanifold (K j) (s + 1 + 1) (dims j) := fun j => by
    rcases j with ⟨j, b⟩
    cases b
    · exact E j
    · exact D j
  let U : ∀ j, (T j).Niltest (fun _ : Unit => 1) := fun j => by
    rcases j with ⟨j, b⟩
    cases b
    · exact W j
    · exact V j
  let char : ∀ j, (T j).RealGroup → CircleFourier.Circle := fun j => by
    rcases j with ⟨j, b⟩
    cases b
    · exact χ' j
    · exact χ j
  let : ∀ j, FiniteDimensional ℚ (K j) := by
    intro j
    exact (T j).basis.finiteDimensional_of_finite
  let Sq := fun j => (T j).filtration.squareLieSubalgebra
  let Qu := fun j => Sq j ⧸ (T j).filtration.squareFiltration.layerIdeal (s + 1 + 1)
  let : ∀ j, FiniteDimensional ℚ (Sq j) := fun _ => inferInstance
  let : ∀ j, FiniteDimensional ℚ (Qu j) := fun _ => inferInstance
  let : ∀ j, TopologicalSpace (ℝ ⊗[ℚ] Sq j) := fun j => moduleTopology ℝ (ℝ ⊗[ℚ] Sq j)
  let : ∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] Sq j) := fun _ => IsModuleTopology.isTopologicalAddGroup ℝ _
  let : ∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] Sq j) := fun _ => inferInstance
  let : ∀ j, T2Space (ℝ ⊗[ℚ] Sq j) := fun j => realification_moduleTopology_t2 (Module.finBasis ℚ (Sq j))
  let : ∀ j, TopologicalSpace (ℝ ⊗[ℚ] Qu j) := fun j => moduleTopology ℝ (ℝ ⊗[ℚ] Qu j)
  let : ∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] Qu j) := fun _ => IsModuleTopology.isTopologicalAddGroup ℝ _
  let : ∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] Qu j) := fun _ => inferInstance
  let : ∀ j, T2Space (ℝ ⊗[ℚ] Qu j) := fun j => realification_moduleTopology_t2 (Module.finBasis ℚ (Qu j))
  have hU (j) : (U j).ComplexityLE p := by
    rcases j with ⟨j, b⟩
    cases b
    · exact hW j
    · exact hV j
  have hUn (j) : (U j).normBound ≤ 1 := by
    rcases j with ⟨j, b⟩
    cases b
    · exact hWn j
    · exact hVn j
  have hchar (j z) (hz : z ∈ (T j).filtration.realification.subgroup (s + 1 + 1)) (x) :
      (U j).observable (z • x) = character (char j z) * (U j).observable x := by
    rcases j with ⟨j, b⟩
    cases b
    · exact hχ' j z hz x
    · exact hχ j z hz x
  exact hcontra B w hw T U H hH hp hqp hsize hU hUn char hchar hbias
    hodd hN hf₁ hf₂ hweight hcompare

end Erdos3.PositiveShiftBasis

end

section

namespace Erdos3.PositiveShiftBasis

open Module RationalFilteredNilmanifold NilpotentLieFiltration CircleFourier
open scoped TensorProduct BigOperators

attribute [local instance] PositiveShiftBasis.lie PositiveShiftBasis.algebra
  PositiveShiftBasis.topology PositiveShiftBasis.topologicalAdd
  PositiveShiftBasis.continuousSMul PositiveShiftBasis.hausdorff

theorem exists_two_site_model_contradiction (s c : ℕ) (hc : 2 ≤ c)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon1 : epsilon < 1)
    (hshift : CyclicShiftComparison.{0} (s + 1) (epsilon / 2) c) :
    ∃ C : ℕ, 2 ≤ C ∧ TwoSiteModelContradictionSpec s C epsilon := by
  classical
  obtain ⟨a, _, hpartners⟩ := exists_fixed_native_partners
  obtain ⟨k, _, hcontra⟩ := exists_native_partner_pair_contradiction s c hc hepsilon hepsilon1 hshift
  let X : Polynomial ℕ := Polynomial.X
  let V := (X + Polynomial.C a) ^ a
  let P := X + 2 + V
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((P + Polynomial.C k) ^ k + P)
  refine ⟨C, hC, ?_⟩
  dsimp only [TwoSiteModelContradictionSpec]
  intro N _ q f₁ f₂ weight B w hw I K _ _ L M _ _ _ _ _ _ _ _ _ _ _ _ d e D E Q R
    ea eb coeff coeff' ha hb p hp hqp hcoeff hcoeff' hQ hR hQn hRn herror hcount
    hodd hN hf₁ hf₂ hweight hcompare
  have hp0 : 0 ≤ p := by linarith
  let v := (p + a) ^ a
  let r := p + 2 + v
  have hv0 : 0 ≤ v := by dsimp [v]; positivity
  have hr : 2 ≤ r := by dsimp [r]; linarith
  have hpr : p ≤ r := by dsimp [r]; linarith
  have hvr : v ≤ r := by dsimp [r]; linarith
  have hbud : (r + k) ^ k + r ≤ (p + C) ^ C := by
    simpa [P, V, X, r, v, Polynomial.eval₂_pow] using hbudget p hp0
  have hcut : (r + k) ^ k ≤ (p + C) ^ C := by linarith
  have hweight' (n) : |weight n| ≤ Real.exp p := by
    rw [abs_of_nonneg (hweight n).1]
    exact (hweight n).2
  obtain ⟨choice, freq, freq', V₀, W₀, H, hH, _, hsize, hV, hW, _, _, hvertV, hvertW, hbias⟩ :=
    hpartners B D E Q R ea eb coeff coeff' ha hb hqp hcoeff hcoeff' hweight' hQ hR hQn hRn herror hcount
  have hcomparison : CyclicNiltestUpperComparison.{0} (s + 2) N ((r + k) ^ k)
      (Real.exp (-((r + k) ^ k))) f₁ f₂ := by
    intro J _ _ degree dim _ _ _ _ F hdegree S hS hSc
    exact (hcompare F hdegree S hS (hSc.mono hcut)).trans
      (Real.exp_le_exp.mpr (neg_le_neg hcut))
  exact hcontra B w hw (fun j => D (choice j).1) (fun j => E (choice j).1 (choice j).2)
    V₀ W₀ H hH hr (hqp.trans hpr)
    ((mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hvr)) (Nat.cast_nonneg N)).trans hsize)
    (fun j => (hV j).1.mono hvr) (fun j => (hW j).1.mono hvr)
    (fun j => (hV j).2.2) (fun j => (hW j).2.2)
    (fun j z => ((realifyFunctional (freq j) z.coord : ℝ) : CircleFourier.Circle))
    (fun j z => ((realifyFunctional (freq' j) z.coord : ℝ) : CircleFourier.Circle))
    hvertV hvertW (fun h hh j => (Real.exp_le_exp.mpr (neg_le_neg hvr)).trans (hbias h hh j))
    hodd ((Real.exp_le_exp.mpr hcut).trans hN)
    (fun n => ⟨(hf₁ n).1, (hf₁ n).2.trans (Real.exp_le_exp.mpr hpr)⟩)
    (fun n => ⟨(hf₂ n).1, (hf₂ n).2.trans (Real.exp_le_exp.mpr hpr)⟩)
    (fun n => ⟨(hweight n).1, (hweight n).2.trans (Real.exp_le_exp.mpr hpr)⟩)
    hcomparison

end Erdos3.PositiveShiftBasis

end

section

namespace Erdos3.PositiveShiftBasis

open Module RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] PositiveShiftBasis.lie PositiveShiftBasis.algebra
  PositiveShiftBasis.topology PositiveShiftBasis.topologicalAdd
  PositiveShiftBasis.continuousSMul PositiveShiftBasis.hausdorff
attribute [local instance] NativeCyclicModel.lie NativeCyclicModel.algebra
  NativeCyclicModel.topology NativeCyclicModel.topologicalAdd
  NativeCyclicModel.continuousSMul NativeCyclicModel.hausdorff

theorem exists_native_detector_contradiction (s c : ℕ) (hc : 2 ≤ c)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon1 : epsilon < 1)
    (hshift : CyclicShiftComparison.{0} (s + 1) (epsilon / 2) c) :
    ∃ C : ℕ, 2 ≤ C ∧ NativeDetectorContradictionSpec s C epsilon := by
  classical
  obtain ⟨C, hC, hcontra⟩ := exists_two_site_model_contradiction s c hc hepsilon hepsilon1 hshift
  refine ⟨C, hC, ?_⟩
  dsimp only [NativeDetectorContradictionSpec]
  intro N _ q f₁ f₂ weight B w hw p p₁ p₂ K M beta₁ beta₂ hp hp₁ hp₂ hqp hp₁p hp₂p
    hK hM hbeta₁ hbeta₂ ha hb hcoeff₁ hcoeff₂ hlength hdetect₁ hdetect₂
    hodd hN hf₁ hf₂ hweight hcompare
  have hdata := exists_shift_native_two_site_models (by omega : 1 ≤ s + 1 + 1) hp₁ hp₂
    B.testingFamily B.testingFamily_norm_le
    (fun n => ((f₁ n - (1 + epsilon) * f₂ n : ℝ) : ℂ)) (fun n => (weight n : ℂ))
    hK hM hbeta₁ hbeta₂ (Real.exp_pos _) ha hb hdetect₁ hdetect₂
  obtain ⟨n, _, f, F, coeff, ea, m, _, g, G, coeff', eb,
    hfirst, hsecond, hcoeff, hcoeff', herr, _, _, htotal⟩ := hdata
  have hvalues (i : Fin n) : (fun x => (F i).test.evalCyclic N (fun _ => x)) = f i :=
    funext (fun x => ((F i).eval x).symm)
  have herr' : shiftTestingSeminorm (fun n => (weight n : ℂ)) B.testingFamily ea +
      ∑ i, ‖coeff i‖ * shiftTestingSeminorm
        (fun x => (F i).test.evalCyclic N (fun _ => x))
        (translatedTestFamily B.testingFamily) (eb i) ≤ Real.exp (-(2 * q + 2)) := by
    simpa only [hvalues] using herr
  have htotal' : (Fintype.card (Σ i, Fin (m i)) : ℝ) ≤ Real.exp p := by
    apply htotal.trans
    simpa only [one_pow, mul_one] using hlength
  exact hcontra B w hw (fun i => (F i).model) (fun i j => (G i j).model)
    (fun i => (F i).test) (fun i j => (G i j).test) ea eb coeff coeff'
    hfirst hsecond hp hqp (hcoeff.trans hcoeff₁) (fun i => (hcoeff' i).trans hcoeff₂)
    (fun i => (F i).complexity.mono hp₁p) (fun i j => (G i j).complexity.mono hp₂p)
    (fun i => (F i).norm) (fun i j => (G i j).norm) herr' htotal'
    hodd hN hf₁ hf₂ hweight hcompare

end Erdos3.PositiveShiftBasis

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AllocatedOriginalSourceProjection
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel

def physicalDensityProjection.{uK, uJ, uX, uF} {K : Type uK} [Fintype K] {m q : ℕ}
    {J : Fin m → Type uJ} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (root : K → ℤ) (dirs : Fin q → K → ℤ) (d : ℕ)
    (density : CoefficientTorus (K := K) U → ℝ)
    (f : EuclideanJetLayers U (fun j => BoundedBooleanJet (Fin q) (j.val + 1)) → ℝ) : Prop :=
  ∀ {X : Type uX} {F : Type uF} [Fintype F]
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ) (coeff : F → ℂ) {η : ℝ},
    (∀ z, ‖coefficientTorusFourierSum U frequency coeff z - (density z : ℂ)‖ ≤ η) →
    ∀ (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)),
    (∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j)) →
    ∀ (hm : ∀ j e, coefficients (p j) e ∈ U j) (v : Option K → X → ℝ),
      ‖affineCubeFourierProjection U root dirs frequency p coeff v -
        (f (euclideanCoefficientJetMap U root (Matrix.of dirs)
          (fun j => (Subtype.val : BoundedBooleanJet (Fin q) (j.val + 1) → Finset (Fin q)))
          (affineCoefficientCoverSample U p hm d v)) : ℂ)‖ ≤ η

universe uK uJ uX uF

theorem physicalDensityProjection_sample {K : Type uK} {X : Type uX} {F : Type uF} [Fintype K] [Fintype F] {m q : ℕ}
    {J : Fin m → Type uJ} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (root : K → ℤ) (dirs : Fin q → K → ℤ) (d : ℕ)
    (density : CoefficientTorus (K := K) U → ℝ)
    (f : EuclideanJetLayers U (fun j => BoundedBooleanJet (Fin q) (j.val + 1)) → ℝ)
    (h : physicalDensityProjection.{uK, uJ, uX, uF} U root dirs d density f)
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ) (coeff : F → ℂ) {η : ℝ}
    (happrox : ∀ z, ‖coefficientTorusFourierSum U frequency coeff z - (density z : ℂ)‖ ≤ η)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j e, coefficients (p j) e ∈ U j) (base : X → ℤ) (z : Option K × X → ℤ) :
    ‖affineCubeFourierProjection U root dirs frequency
        (fun j => translate (fun i => (base i : ℝ)) (p j)) coeff (fun k i => (z (k,i) : ℝ)) -
      (f (physicalCubeEuclideanSample U d p hm (physicalCubeRootDifferences root (Matrix.of dirs) base z)) : ℂ)‖ ≤ η := by
  rw [← coefficientCoverSample_physicalJet U root dirs d p hp hm base z]
  exact @h X F _ frequency coeff η happrox
    (fun j => translate (fun i => (base i : ℝ)) (p j))
    (fun j => degreeLE_translate (1 : X → ℕ) (fun _ => by norm_num) _ (p j) (hp j))
    (fun j => coefficients_translate_mem (U j) (fun i => (base i : ℝ)) (p j) (hm j))
    (fun k i => (z (k,i) : ℝ))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel MeasureTheory
open scoped BigOperators

theorem exists_allocated_narrow_density_projection (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {G : Type*} [Fintype G] [DecidableEq G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    [DecidableEq (LayerSamplerVariables G I n B)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
    (c : LayerSamplerVariables G I n B → ℤ) (x : G → IntegerScalarCubeBox (Fin q) S.value)
    {P W : ℝ} (_hP : 0 ≤ P) (_hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (_hW : 0 ≤ W) (_hbudget : allocatedPhysicalRootBudget B U basis S c ≤ W)
    (_hWP : W ≤ Real.exp P) (_hL : (S.value : ℝ) ≤ Real.exp P)
    {M : ℕ} (_hperiod : HasBoundedScalarPeriod (scalarCubeDifferenceMatrix x).mulVecLin.range M)
    (y : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin q) (allocatedPrincipalSides B U basis S))
    {X : Type*} [Fintype X] [DecidableEq X]
    (_hX : (Fintype.card X : ℝ) ≤ P)
    (_hdim : (Fintype.card (Option (LayerSamplerVariables G I n B) × X) : ℝ) ≤ P)
    {F : Type*} [Fintype F]
    (frequency : F → ∀ j, (LayerSamplerVariables G I n B →₀ ℕ) → J j → ℤ)
    (_hfrequency : ∀ a j d, d.degree ≤ j.val + 1 → ∀ t, |(frequency a j d t : ℝ)| ≤ Real.exp P)
    (coeff : F → ℂ) (_hcoeff : (∑ a, ‖coeff a‖) ≤ Real.exp P)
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
    (T : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)) (_hT : T.Nonempty)
    (density : CoefficientTorus (K := LayerSamplerVariables G I n B) U → ℝ)
    (D : ℕ) (f : EuclideanJetLayers U (fun j : Fin m => BoundedBooleanJet (Fin q) (j.val + 1)) → ℝ)
    {η : ℝ} (_hη : 0 ≤ η)
    (_happrox : ∀ v, ‖(density v : ℂ) - coefficientTorusFourierSum U frequency coeff v‖ ≤ η)
    {Z : ℝ} (_hZnorm : 0 < Z),
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    let root := allocatedPhysicalCubeRoot B U basis S c x y
    let dirs := allocatedPhysicalCubeDirections B U basis S x y
    let pa := fun j => translate (fun d => (base d : ℝ)) (p j)
    let hma := fun j => coefficients_translate_mem (U j) (fun d => (base d : ℝ)) (p j) (hm j)
    ∀ (_hpositive : ∀ z : Option (LayerSamplerVariables G I n B) × X → ℤ,
      ‖affineCubeFourierProjection U root dirs frequency pa coeff (fun k d => (z (k, d) : ℝ)) -
        (f (euclideanCoefficientJetMap U root dirs
          (fun j => (Subtype.val : BoundedBooleanJet (Fin q) (j.val + 1) → Finset (Fin q)))
          (affineCoefficientCoverSample U pa hma D (fun k d => (z (k, d) : ℝ)))) : ℂ)‖ ≤ η),
    ∃ (hV : ∀ z, 0 < V z) (hZ : 0 < ∑' z, selectedResidueSmoothWeight stride T V z),
      ‖(∑' z, ((selectedResidueSmoothPMF stride T V hV hZ z).toReal : ℂ) *
        (physicalCubeSiteTest test (physicalCubeRootDifferences root dirs base z) *
          (density (affineSampleCoefficientTorus U pa hma (fun k d => (z (k, d) : ℝ))) : ℂ))) / (Z : ℂ) -
        (∑' z, ((selectedResidueSmoothPMF stride T V hV hZ z).toReal : ℂ) *
          physicalCubePositiveTest U D p hm f test (physicalCubeRootDifferences root dirs base z)) /
          (Z : ℂ)‖ ≤ (2 * η + ε) / Z := by
  obtain ⟨A₀, _, hprojection⟩ := exists_affine_cube_fourier_projection m q
  obtain ⟨A, hA, hbudget⟩ := exists_natPolynomial_eval_budget
    ((8 * Polynomial.X + Polynomial.C (q + 130 + A₀)) ^ A₀)
  refine ⟨A, hA, ?_⟩
  intro G _ _ I _ n B _ _ J _ U basis R σ S c x P W hP hK hW hroot hWP hL M hperiod y
    X _ _ hX hdim F _ frequency hfrequency coeff hcoeff p hp hm base stride hs hsP
    τ ξ ε hτ hτP hξ hξ1 hξP hε hεP N hsize rank hrank hRank test htest T hT density D f η hη happrox Z hZnorm
    V root dirs pa hma hpositive
  let Q := spatialSamplingBudget (2 * P) + (q + 2 : ℕ)
  have hP2 : 0 ≤ 2 * P := by positivity
  have hPQ : P ≤ Q := by dsimp [Q, spatialSamplingBudget]; linarith [Nat.cast_nonneg (α := ℝ) (q + 2)]
  have hQ : 0 ≤ Q := hP.trans hPQ
  have hsiteQ : P + (q + 2 : ℕ) ≤ Q := by dsimp [Q, spatialSamplingBudget]; linarith
  have heval : Q + A₀ = 8 * P + (q + 130 + A₀ : ℕ) := by
    dsimp [Q, spatialSamplingBudget]
    push_cast
    ring
  have hcost : (Q + A₀) ^ A₀ ≤ (P + A) ^ A := by
    rw [heval]
    simpa [Polynomial.eval₂_pow] using hbudget P hP
  have hExp := Real.exp_le_exp.mpr hPQ
  obtain ⟨a, ha, _, hperiod⟩ := hperiod
  have hlin : LinearIndependent ℝ (fun i k => (dirs i k : ℝ)) :=
    linearIndependent_of_fixed_kernel_period (scalarCubeDifferenceMatrix x) dirs Sum.inl
      (fun _ _ => rfl) (by exact_mod_cast ha.ne') hperiod
  have hpa (j) : DegreeLE (1 : X → ℕ) (j.val + 1) (pa j) :=
    degreeLE_translate (1 : X → ℕ) (fun _ => by norm_num) _ (p j) (hp j)
  have hra (j) : HasLayerSamplingRank (j.val + 1) (fun d => (N d : ℝ)) rank (U j) (pa j) :=
    (hasLayerSamplingRank_translate_iff (fun d => (base d : ℝ)) (j.val + 1)
      (fun d => (N d : ℝ)) rank (U j) (p j) (hp j)).mpr (hrank j)
  have hN (d) : 0 < N d := by exact_mod_cast (Real.exp_pos _).trans_le (hsize d)
  have hV : ∀ z, 0 < V z := narrowTrimmedSpatialWidths_pos hW hτ hξ N hN
  have hξτ : 0 < ξ * τ := mul_pos hξ hτ
  have hξτP : (ξ * τ)⁻¹ ≤ Real.exp (2 * P) := by
    rw [mul_inv_rev]
    calc
      _ ≤ Real.exp P * Real.exp P := mul_le_mul hτP hξP (inv_nonneg.mpr hξ.le) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, ← two_mul]
  have hρP : 1 / spatialWidthFraction (2 * P) (ξ * τ) ≤ Real.exp Q :=
    (spatialWidthFraction_inv_le hP2 hξτ hξτP).trans
      (Real.exp_le_exp.mpr (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  have hwidth (z) : spatialWidthFraction (2 * P) (ξ * τ) * (N z.2 : ℝ) ≤ V z :=
    (spatialWidthFraction_le_allocated_width hP2 hW
      (hWP.trans (Real.exp_le_exp.mpr (by linarith))) hξτ.le N z).trans
        (narrowTrimmedSpatialWidths_lower hW hτ hξ1 N hN z)
  obtain ⟨hZ, hraw⟩ := hprojection hQ (hX.trans hPQ) (hdim.trans hPQ) U root dirs hlin
    (Real.exp_nonneg Q) (Real.exp_nonneg Q) le_rfl le_rfl
    (fun s k => (allocatedPhysicalCube_site_le_exp B U basis S c x y (hroot.trans hWP) hL s k).trans
      (Real.exp_le_exp.mpr hsiteQ)) frequency (fun a j d hd t => (hfrequency a j d hd t).trans hExp)
    coeff (Real.exp_nonneg Q) le_rfl (hcoeff.trans hExp) pa hpa hma stride hs
    (Real.exp_nonneg Q) le_rfl (spatialWidthFraction_pos (2 * P) hξτ) hε hρP
    (by simpa only [one_div] using hεP.trans hExp) (fun d => (hsP d).trans hExp)
    (fun d => (N d : ℝ)) (fun d => (Real.exp_le_exp.mpr hcost).trans (hsize d)) hra
    ((Real.exp_le_exp.mpr hcost).trans hRank) 0 (by simp)
    (fun s u => test s ((fun d => (base d : ℝ)) + u)) (fun s u => htest s _)
    T hT V hV hwidth
  have hweight (z : Option (LayerSamplerVariables G I n B) × X → ℤ) :
      layeredSiteWeight 0 (fun s => affineSite root dirs s)
        (fun s u => test s ((fun d => (base d : ℝ)) + u)) (fun k d => (z (k, d) : ℝ)) =
        physicalCubeSiteTest test (physicalCubeRootDifferences root dirs base z) :=
    layeredSiteWeight_physicalCube root dirs base test z
  have hdirs : Matrix.of dirs = dirs := rfl
  have hfirst := selectedResidue_positive_density_projection_error U root dirs D p hp hm
    frequency coeff test htest base stride T V hV hZ density f hη happrox hpositive
    (by simpa only [hweight, hdirs, pa] using hraw)
  refine ⟨hV, hZ, ?_⟩
  rw [← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZnorm]
  exact div_le_div_of_nonneg_right hfirst hZnorm.le

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel MeasureTheory
open scoped BigOperators Classical

universe uX uF

theorem exists_allocated_mixture_density_projection (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {G : Type*} [Fintype G] [DecidableEq G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
    [DecidableEq (LayerSamplerVariables G I n B)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
    (c : LayerSamplerVariables G I n B → ℤ) (x : G → IntegerScalarCubeBox (Fin q) S.value)
    {P W : ℝ} (_hP : 0 ≤ P) (_hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (_hW : 0 ≤ W) (_hbudget : allocatedPhysicalRootBudget B U basis S c ≤ W)
    (_hWP : W ≤ Real.exp P) (_hL : (S.value : ℝ) ≤ Real.exp P)
    {M : ℕ} (_hperiod : HasBoundedScalarPeriod (scalarCubeDifferenceMatrix x).mulVecLin.range M)
    {X : Type uX} [Fintype X] [DecidableEq X]
    (_hX : (Fintype.card X : ℝ) ≤ P)
    (_hdim : (Fintype.card (Option (LayerSamplerVariables G I n B) × X) : ℝ) ≤ P)
    {F : Type uF} [Fintype F]
    (frequency : F → ∀ j, (LayerSamplerVariables G I n B →₀ ℕ) → J j → ℤ)
    (_hfrequency : ∀ a j d, d.degree ≤ j.val + 1 → ∀ t, |(frequency a j d t : ℝ)| ≤ Real.exp P)
    (coeff : F → ℂ) (_hcoeff : (∑ a, ‖coeff a‖) ≤ Real.exp P)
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
    (T : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)) (_hT : T.Nonempty)
    (density : CoefficientTorus (K := LayerSamplerVariables G I n B) U → ℝ)
    (D : ℕ)
    (f : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin q) (allocatedPrincipalSides B U basis S) →
      EuclideanJetLayers U (fun j : Fin m => BoundedBooleanJet (Fin q) (j.val + 1)) → ℝ)
    (_hproject : ∀ y, physicalDensityProjection.{_, _, uX, uF} U
      (allocatedPhysicalCubeRoot B U basis S c x y)
      (allocatedPhysicalCubeDirections B U basis S x y) D density (f y))
    {η : ℝ} (_hη : 0 ≤ η)
    (_happrox : ∀ v, ‖(density v : ℂ) - coefficientTorusFourierSum U frequency coeff v‖ ≤ η)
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
  obtain ⟨A, hA, hprojection⟩ := exists_allocated_narrow_density_projection m q
  refine ⟨A, hA, ?_⟩
  intro G _ _ I _ _ n B _ _ _ J _ U basis R σ S c x P W hP hK hW hroot hWP hL M hperiod
    X _ _ hX hdim F _ frequency hfrequency coeff hcoeff p hp hm base stride hs hsP
    τ ξ ε hτ hτP hξ hξ1 hξP hε hεP N hsize rank hrank hRank test htest T hT density D f
    hproject η hη happrox Z hZnorm V hV hmass law source projected
  have hpoint (y) : ‖source y / (Z : ℂ) - projected y / (Z : ℂ)‖ ≤ (2 * η + ε) / Z := by
    obtain ⟨_, _, he⟩ := hprojection B U basis S c x hP hK hW hroot hWP hL hperiod y
      hX hdim frequency hfrequency coeff hcoeff p hp hm base stride hs hsP
      hτ hτP hξ hξ1 hξP hε hεP N hsize hrank hRank test htest T hT density D (f y)
      hη happrox hZnorm
      (fun z => (hproject y) frequency coeff
        (fun v => by rw [norm_sub_rev]; exact happrox v)
        (fun j => translate (fun t => (base t : ℝ)) (p j))
        (fun j => degreeLE_translate (1 : X → ℕ) (fun _ => by norm_num) _ (p j) (hp j))
        (fun j => coefficients_translate_mem (U j) (fun t => (base t : ℝ)) (p j) (hm j))
        (fun k t => (z (k, t) : ℝ)))
    exact he
  have hmean := law.norm_complexMean_sub_le
    (fun y => source y / (Z : ℂ)) (fun y => projected y / (Z : ℂ))
    (fun _ => (2 * η + ε) / Z) (fun y _ => hpoint y)
  rw [law.mean_const] at hmean
  simpa only [FiniteProbabilityWeights.complexMean, mul_div_assoc, Finset.sum_div] using hmean

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel MeasureTheory
open scoped BigOperators Classical

universe uX uF

theorem exists_allocated_mixture_density_projection_law (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {G : Type*} [Fintype G] [DecidableEq G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
    [DecidableEq (LayerSamplerVariables G I n B)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
    (c : LayerSamplerVariables G I n B → ℤ) (x : G → IntegerScalarCubeBox (Fin q) S.value)
    {P W : ℝ} (_hP : 0 ≤ P) (_hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (_hW : 0 ≤ W) (_hbudget : allocatedPhysicalRootBudget B U basis S c ≤ W)
    (_hWP : W ≤ Real.exp P) (_hL : (S.value : ℝ) ≤ Real.exp P)
    {M : ℕ} (_hperiod : HasBoundedScalarPeriod (scalarCubeDifferenceMatrix x).mulVecLin.range M)
    {X : Type uX} [Fintype X] [DecidableEq X]
    (_hX : (Fintype.card X : ℝ) ≤ P)
    (_hdim : (Fintype.card (Option (LayerSamplerVariables G I n B) × X) : ℝ) ≤ P)
    {F : Type uF} [Fintype F]
    (frequency : F → ∀ j, (LayerSamplerVariables G I n B →₀ ℕ) → J j → ℤ)
    (_hfrequency : ∀ a j d, d.degree ≤ j.val + 1 → ∀ t, |(frequency a j d t : ℝ)| ≤ Real.exp P)
    (coeff : F → ℂ) (_hcoeff : (∑ a, ‖coeff a‖) ≤ Real.exp P)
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
    (T : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)) (_hT : T.Nonempty)
    (density : CoefficientTorus (K := LayerSamplerVariables G I n B) U → ℝ)
    (D : ℕ)
    (f : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin q) (allocatedPrincipalSides B U basis S) →
      EuclideanJetLayers U (fun j : Fin m => BoundedBooleanJet (Fin q) (j.val + 1)) → ℝ)
    (_hproject : ∀ y, physicalDensityProjection.{_, _, uX, uF} U
      (allocatedPhysicalCubeRoot B U basis S c x y)
      (allocatedPhysicalCubeDirections B U basis S x y) D density (f y))
    {η : ℝ} (_hη : 0 ≤ η)
    (_happrox : ∀ v, ‖(density v : ℂ) - coefficientTorusFourierSum U frequency coeff v‖ ≤ η)
    {Z : ℝ} (_hZnorm : 0 < Z),
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    ∀ (hV : ∀ z, 0 < V z) (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride T V z),
    ∀ law : FiniteProbabilityWeights (PrincipalIntegerTuples B (layerSamplerDegree I n)
      (Fin q) (allocatedPrincipalSides B U basis S)),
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
  obtain ⟨A, hA, hprojection⟩ := exists_allocated_narrow_density_projection m q
  refine ⟨A, hA, ?_⟩
  intro G _ _ I _ _ n B _ _ _ J _ U basis R σ S c x P W hP hK hW hroot hWP hL M hperiod
    X _ _ hX hdim F _ frequency hfrequency coeff hcoeff p hp hm base stride hs hsP
    τ ξ ε hτ hτP hξ hξ1 hξP hε hεP N hsize rank hrank hRank test htest T hT density D f
    hproject η hη happrox Z hZnorm V hV hmass law source projected
  have hpoint (y) : ‖source y / (Z : ℂ) - projected y / (Z : ℂ)‖ ≤ (2 * η + ε) / Z := by
    obtain ⟨_, _, he⟩ := hprojection B U basis S c x hP hK hW hroot hWP hL hperiod y
      hX hdim frequency hfrequency coeff hcoeff p hp hm base stride hs hsP
      hτ hτP hξ hξ1 hξP hε hεP N hsize hrank hRank test htest T hT density D (f y)
      hη happrox hZnorm
      (fun z => (hproject y) frequency coeff
        (fun v => by rw [norm_sub_rev]; exact happrox v)
        (fun j => translate (fun t => (base t : ℝ)) (p j))
        (fun j => degreeLE_translate (1 : X → ℕ) (fun _ => by norm_num) _ (p j) (hp j))
        (fun j => coefficients_translate_mem (U j) (fun t => (base t : ℝ)) (p j) (hm j))
        (fun k t => (z (k, t) : ℝ)))
    exact he
  have hmean := law.norm_complexMean_sub_le
    (fun y => source y / (Z : ℂ)) (fun y => projected y / (Z : ℂ))
    (fun _ => (2 * η + ε) / Z) (fun y _ => hpoint y)
  rw [law.mean_const] at hmean
  simpa only [FiniteProbabilityWeights.complexMean, mul_div_assoc, Finset.sum_div] using hmean

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

universe uX

theorem exists_allocated_original_density_projection (m q : ℕ) :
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
    let law := principalTupleWeights (α := Fin q) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)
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
  obtain ⟨A₀, _, hprojection⟩ := exists_allocated_mixture_density_projection m q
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
    hwidths hmass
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

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

universe uX

variable {m dim : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))) (d : ℕ)
variable (g : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S) →
  EuclideanJetLayers U (fun j => BoundedBooleanJet (Fin dim) (j.val + 1)) → ℝ)

def AllocatedOriginalSourceProjectionAt (P : ℝ) (K : ℕ) : Prop :=
  ∀ {Q : ℝ}, P ≤ Q → 1 ≤ Q →
  ∀ {X : Type uX} [Fintype X] [DecidableEq X],
  (Fintype.card X : ℝ) ≤ Q →
  (Fintype.card (Option (LayerSamplerVariables G I n B) × X) : ℝ) ≤ Q →
  ∀ (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)),
  (∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j)) →
  ∀ (hmem : ∀ j e, coefficients (poly j) e ∈ U j) (base : X → ℤ)
    (stride : X → ℕ), (∀ t, 0 < stride t) → (∀ t, (stride t : ℝ) ≤ Real.exp Q) →
  ∀ {W τ ξ : ℝ} (hW : 0 ≤ W),
  allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W → W ≤ Real.exp Q →
  ∀ (hτ : 0 < τ), τ⁻¹ ≤ Real.exp Q →
  ∀ (hξ : 0 < ξ), ξ ≤ 1 → ξ⁻¹ ≤ Real.exp Q →
  ∀ (N : X → ℕ) (hN : ∀ t, 0 < N t),
  (∀ t, Real.exp ((Q + K) ^ K) ≤ (N t : ℝ)) →
  ∀ {rank : ℝ},
  (∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) rank (U j) (poly j)) →
  Real.exp ((Q + K) ^ K) ≤ rank →
  ∀ (test : Finset (Fin dim) → (X → ℝ) → ℂ), (∀ s v, ‖test s v‖ ≤ 1) →
  ∀ (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)),
  cells.Nonempty → ∀ {Z : ℝ}, 1 / 2 ≤ Z →
  ∀ (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells
    (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z),
  ‖allocatedOriginalTupleSource B U b hR hσ S x X stride hb o N hN hW hτ hξ base cells hmass
      (physicalCubeSiteTest test) Z poly hmem -
    allocatedProjectedTupleSource B U b S x X stride g N hN hW hτ hξ base cells hmass
      (physicalCubeEuclideanSample U d poly hmem) (physicalCubeSiteTest test) Z‖ ≤ Real.exp (-Q)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

universe uX

theorem exists_allocated_original_source_projection (m dim : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {G : Type*} [Fintype G] [DecidableEq G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
    [DecidableEq (LayerSamplerVariables G I n B)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (basis : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
    (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (C V : Fin m → ℝ≥0)
    (_hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j) z‖ ≤ C j * ‖z‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ≤ V j)
    (_hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm z‖ ≤ Cinv j * ‖z‖)
    (_hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    {P : ℝ} (_hP : 0 ≤ P) (_hm : (m : ℝ) ≤ P)
    (_hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (_hL : (S.value : ℝ) ≤ Real.exp P)
    (_hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (_hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (_hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ P)
    (_hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (_hn : ∀ j, (n j : ℝ) ≤ P)
    (_hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (_hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (_hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (_hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    {M : ℕ} (_hperiod : HasBoundedScalarPeriod (scalarCubeDifferenceMatrix x).mulVecLin.range M)
    (d : ℕ)
    (g : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U basis S) →
      EuclideanJetLayers U (fun j => BoundedBooleanJet (Fin dim) (j.val + 1)) → ℝ)
    (_hproject : ∀ y, physicalDensityProjection.{_, _, uX, 0} U
      (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y)
      (allocatedPhysicalCubeDirections B U basis S x y) d
      (allocatedCoefficientDensity B U basis hb o hR hσ S) (g y)),
    AllocatedOriginalSourceProjectionAt.{uX} B U basis hR hσ S x hb o d g P A := by
  obtain ⟨A, hA, hprojection⟩ := exists_allocated_original_density_projection m dim
  refine ⟨A, hA, ?_⟩
  intro G _ _ I _ _ n B _ _ _ J _ U b R σ S x hb o hR hσ C V hC hV
    hσ1 Cinv hCinv hchart hsmall P hP hm hK hL hRP hσP hcount hI hn hJ hAP hCP hVP
    M hperiod d g hproject
  unfold AllocatedOriginalSourceProjectionAt
  intro Q hPQ hQ1 X _ _ hX hdim poly hpoly hmem base stride hs hsQ W τ ξ hW hbudget hWQ
    hτ hτQ hξ hξ1 hξQ N hN hsize rank hrank hRank test htest cells hcells Z hZ hmass
  have hQ : 0 ≤ Q := hP.trans hPQ
  have hExp := Real.exp_le_exp.mpr hPQ
  have hZpos : 0 < Z := by linarith
  have hZi : Z⁻¹ ≤ Real.exp Q := by
    have hi := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hZ
    have hi' : Z⁻¹ ≤ (2 : ℝ) := by simpa only [one_div, inv_inv] using hi
    exact hi'.trans (by linarith [Real.add_one_le_exp Q])
  have h := hprojection B U b S (fun _ => 0) x hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart
    hsmall hQ (hm.trans hPQ) (hK.trans hPQ) hW hbudget hWQ (hL.trans hExp)
    (fun j => (hRP j).trans hExp) (fun j => (hσP j).trans hExp)
    (fun j => (hcount j).trans hPQ) (fun j => (hI j).trans hPQ)
    (fun j => (hn j).trans hPQ) (fun j => (hJ j).trans hPQ) (hAP.trans hExp)
    (fun j => (hCP j).trans hExp) (fun j => (hVP j).trans hExp) hperiod hX hdim
    poly hpoly hmem base stride hs hsQ hτ hτQ hξ hξ1 hξQ N hsize hrank hRank
    test htest cells hcells d g hproject hZpos hZi
    (narrowTrimmedSpatialWidths_pos hW hτ hξ N hN) hmass
  simpa only [allocatedOriginalTupleSource, allocatedProjectedTupleSource, physicalCubePositiveTest] using h

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.CommonSectionAmbientDensityMultiple
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open MeasureTheory
open scoped Classical NNReal

variable {K : Type*} [Fintype K] {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable [MeasurableSpace (CoefficientTorus (K := K) U)]
variable [BorelSpace (CoefficientTorus (K := K) U)]
variable (R : CoefficientArray (K := K) U →ₗ[ℝ] CoefficientArray (K := K) U)
variable (hR : ∀ x ∈ coefficientIntegerLattice U, R x ∈ coefficientIntegerLattice U)
variable (μ : Measure (CoefficientTorus (K := K) U)) [IsProbabilityMeasure μ]

noncomputable def coefficientResidualAmbientDensity
    (f : (CoefficientAmbientIndex K J → UnitAddCircle) → ℝ)
    (z : CoefficientAmbientIndex K J → UnitAddCircle) : ℝ :=
  ∫ y, f (z + coefficientAmbientTorus U
    (linearQuotientEndomorphism (coefficientIntegerLattice U) R hR y)) ∂μ

omit [Fintype K] [∀ j, Fintype (J j)] [BorelSpace (CoefficientTorus (K := K) U)]
  [IsProbabilityMeasure μ] in
theorem coefficientResidualAmbientDensity_eq
    (f : (CoefficientAmbientIndex K J → UnitAddCircle) → ℝ)
    (x : CoefficientTorus (K := K) U) :
    coefficientResidualAmbientDensity U R hR μ f (coefficientAmbientTorus U x) =
      linearQuotientAverage (coefficientIntegerLattice U) R hR μ
        (fun z => f (coefficientAmbientTorus U z)) x := by
  apply integral_congr_ae
  filter_upwards [] with y
  congr 1
  funext t
  simp only [coefficientAmbientTorus, map_add, Pi.add_apply]

omit [Fintype K] [∀ j, Fintype (J j)] [BorelSpace (CoefficientTorus (K := K) U)] in
theorem coefficientResidualAmbientDensity_bounds
    (f : (CoefficientAmbientIndex K J → UnitAddCircle) → ℝ) {C : ℝ}
    (hf : ∀ z, f z ∈ Set.Icc (0 : ℝ) C) (z) :
    coefficientResidualAmbientDensity U R hR μ f z ∈ Set.Icc (0 : ℝ) C := by
  have h0 : 0 ≤ coefficientResidualAmbientDensity U R hR μ f z :=
    integral_nonneg (fun y => (hf _).1)
  refine ⟨h0, ?_⟩
  have hn := norm_integral_le_of_norm_le_const (μ := μ)
    (Filter.Eventually.of_forall (fun y =>
      show ‖f (z + coefficientAmbientTorus U
        (linearQuotientEndomorphism (coefficientIntegerLattice U) R hR y))‖ ≤ C from
      by rw [Real.norm_of_nonneg (hf _).1]; exact (hf _).2))
  change ‖coefficientResidualAmbientDensity U R hR μ f z‖ ≤ C * μ.real Set.univ at hn
  simpa only [probReal_univ, mul_one, Real.norm_of_nonneg h0] using hn

theorem coefficientResidualAmbientDensity_lipschitz
    (f : (CoefficientAmbientIndex K J → UnitAddCircle) → ℝ) {L : ℝ≥0}
    (hf : LipschitzWith L f) {C : ℝ} (hfb : ∀ z, ‖f z‖ ≤ C) :
    LipschitzWith L (coefficientResidualAmbientDensity U R hR μ f) := by
  have hRc := linearQuotientEndomorphism_continuous (coefficientIntegerLattice U) R hR
    R.continuous_of_finiteDimensional
  have hi (z : CoefficientAmbientIndex K J → UnitAddCircle) :
      Integrable (fun y => f (z + coefficientAmbientTorus U
        (linearQuotientEndomorphism (coefficientIntegerLattice U) R hR y))) μ := by
    apply Integrable.of_bound (C := C)
    · exact (hf.continuous.comp (continuous_const.add
        ((coefficientAmbientTorus_continuous U).comp hRc))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun _ => hfb _)
  apply LipschitzWith.of_dist_le_mul
  intro z w
  rw [Real.dist_eq, ← Real.norm_eq_abs]
  change ‖(∫ y, f (z + coefficientAmbientTorus U
      (linearQuotientEndomorphism (coefficientIntegerLattice U) R hR y)) ∂μ) -
    ∫ y, f (w + coefficientAmbientTorus U
      (linearQuotientEndomorphism (coefficientIntegerLattice U) R hR y)) ∂μ‖ ≤ _
  rw [← integral_sub (hi z) (hi w)]
  calc
    _ ≤ ((L : ℝ) * dist z w) * μ.real Set.univ := by
      apply norm_integral_le_of_norm_le_const
      filter_upwards [] with y
      have h := hf.dist_le_mul (z + coefficientAmbientTorus U
        (linearQuotientEndomorphism (coefficientIntegerLattice U) R hR y))
        (w + coefficientAmbientTorus U
        (linearQuotientEndomorphism (coefficientIntegerLattice U) R hR y))
      rw [dist_add_right] at h
      exact h
    _ = _ := by rw [probReal_univ, mul_one]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory VectorPolynomial
open scoped BigOperators Classical

theorem exists_fixed_kernel_density_projected_fourier (m q : ℕ) :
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
        (∀ {I F : Type*} [Fintype F]
          (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ) (c : F → ℂ) {η : ℝ},
          (∀ x, ‖coefficientTorusFourierSum U frequency c x - (D x : ℂ)‖ ≤ η) →
          ∀ (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ)),
          (∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j)) →
          ∀ (hm : ∀ j e, coefficients (p j) e ∈ U j) (z : Option K → I → ℝ),
            ‖affineCubeFourierProjection U root difference frequency p c z -
              (g (π (affineCoefficientCoverSample U p hm d z)) : ℂ)‖ ≤ η) ∧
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
  refine ⟨g, hgc, hgb, hgi, hgmass, hlaw, ?_, ?_⟩
  · intro I F _ frequency c η happrox p hp hm b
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

theorem exists_fixed_kernel_euclidean_density_projected_fourier (m q : ℕ) :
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
        physicalDensityProjection U root difference d D f ∧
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
  obtain ⟨A, hA, hcover⟩ := exists_fixed_kernel_density_projected_fourier m q
  refine ⟨A, hA, ?_⟩
  intro K₀ _ root₀ difference₀ a ha hperiod P hP hK hsite
  obtain ⟨d, hd, hdb, hcover⟩ := hcover root₀ difference₀ a ha hperiod hP hK hsite
  refine ⟨d, hd, hdb, ?_⟩
  intro K _ root difference e hroot hdifference J _ U _ _ _ _ _ μ _ _ ν _ _ D hD B hcap hmass F C ξ
  have hfull := hperiod.trans (integerPeriod_range_le_of_columns
    (Matrix.of difference₀) (Matrix.of difference) e hdifference)
  obtain ⟨g, hgc, hgb, _, hgmass, hglaw, hgprojection, hgapprox⟩ :=
    hcover root difference e hroot hdifference U μ D hD hcap hmass
  obtain ⟨hfc, hfb, hfi, hfmass, hvalue, hflaw⟩ := siteImage_density_euclideanJet U root
    (Matrix.of difference) a ha hfull μ ν (realDensityMeasure μ (fun x => D (C x)))
    g hgc hgb hgmass hglaw
  refine ⟨_, hfc, hfb, hfi, hfmass, hflaw, ?_, ?_⟩
  · intro X G _ frequency coeff η hDapprox p hp hm b
    have he := hvalue (Set.rangeFactorization
      (coefficientSiteTorusMap U (integerAffineCube root (Matrix.of difference)))
      (affineCoefficientCoverSample U p hm d b))
    change (g ((euclideanSiteImageHomeomorph U root (Matrix.of difference) a ha hfull).symm
      (F (affineCoefficientCoverSample U p hm d b)))) = _ at he
    change ‖affineCubeFourierProjection U root difference frequency p coeff b -
      (g ((euclideanSiteImageHomeomorph U root (Matrix.of difference) a ha hfull).symm
        (F (affineCoefficientCoverSample U p hm d b))) : ℂ)‖ ≤ η
    rw [he]
    exact hgprojection frequency coeff hDapprox p hp hm b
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

section

namespace Erdos3.VectorPolynomial
open MeasureTheory
open scoped Classical BigOperators NNReal

private theorem unitAddCircle_coe_sum {A : Type*} [Fintype A] (a : A → ℝ) :
    ((∑ t, a t : ℝ) : UnitAddCircle) = ∑ t, (a t : UnitAddCircle) :=
  map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) a Finset.univ

variable {K S : Type*} [Fintype K] [Fintype S] {m : ℕ}
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]

noncomputable def coefficientAmbientSiteSection
    (T : ∀ j : Fin m, Matrix (BoundedCoefficientExponent K (j.val + 1)) S ℤ)
    (z : JetAmbientIndex (fun _ : Fin m => S) J → UnitAddCircle) :
    CoefficientAmbientIndex K J → UnitAddCircle :=
  fun t => ∑ s, T t.1.1 t.1.2 s • z ⟨t.1.1, s, t.2⟩

noncomputable def coefficientAmbientSiteEvaluation (site : S → K → ℤ)
    (z : CoefficientAmbientIndex K J → UnitAddCircle) :
    JetAmbientIndex (fun _ : Fin m => S) J → UnitAddCircle :=
  fun t => ∑ e, boundedSiteMatrix (t.1.val + 1) site t.2.1 e • z ⟨⟨t.1, e⟩, t.2.2⟩

theorem coefficientAmbientSiteSection_lipschitz
    (T : ∀ j : Fin m, Matrix (BoundedCoefficientExponent K (j.val + 1)) S ℤ)
    {L : ℝ≥0} (hT : ∀ j e, ∑ s, ‖T j e s‖ ≤ L) :
    LipschitzWith L (coefficientAmbientSiteSection (J := J) T) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  apply (dist_pi_le_iff (by positivity)).mpr
  rintro ⟨⟨j, e⟩, i⟩
  calc
    _ ≤ ∑ s, dist (T j e s • z ⟨j,s,i⟩) (T j e s • w ⟨j,s,i⟩) := dist_sum_sum_le _ _ _
    _ ≤ ∑ s, ‖T j e s‖ * dist z w := by
      apply Finset.sum_le_sum
      intro s _
      rw [dist_eq_norm, ← smul_sub]
      exact (norm_zsmul_le _ _).trans (mul_le_mul_of_nonneg_left
        (by simpa only [dist_eq_norm] using dist_le_pi_dist z w ⟨j,s,i⟩) (norm_nonneg _))
    _ = (∑ s, ‖T j e s‖) * dist z w := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (hT j e) dist_nonneg

variable (U : ∀ j, Submodule ℝ (J j → ℝ)) (site : S → K → ℤ) (q : ℕ)
variable (T : ∀ j : Fin m, Matrix (BoundedCoefficientExponent K (j.val + 1)) S ℤ)

local notation "R" => coefficientSiteResidual U site (fun _ => q) T
local notation "hR" => coefficientSiteResidual_preserves_lattice U site (fun _ => q) T

omit [∀ j, Fintype (J j)] in
theorem coefficientAmbientSiteSection_residual (x : CoefficientTorus (K := K) U) :
    coefficientAmbientSiteSection T (coefficientAmbientSiteEvaluation site (coefficientAmbientTorus U x)) +
      coefficientAmbientTorus U (linearQuotientEndomorphism (coefficientIntegerLattice U) R hR x) =
    coefficientAmbientTorus U (quotientIntegerCover (coefficientIntegerLattice U) q x) := by
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective (coefficientIntegerLattice U) x
  rw [quotientIntegerCover_mk]
  funext t
  rcases t with ⟨⟨j, e⟩, i⟩
  change (∑ s, T j e s • ∑ a, boundedSiteMatrix (j.val + 1) site s a •
    ((v ⟨j,a⟩).val i : UnitAddCircle)) +
      (((q : ℝ) * (v ⟨j,e⟩).val i -
        (matrixModuleAction (fun a s => (T j a s : ℝ))
          (matrixModuleAction (fun s a => (boundedSiteMatrix (j.val + 1) site s a : ℝ))
            (coefficientLayerArray U j v)) e).val i : ℝ) : UnitAddCircle) =
      (((q : ℝ) * (v ⟨j,e⟩).val i : ℝ) : UnitAddCircle)
  have he : ((matrixModuleAction (fun a s => (T j a s : ℝ))
      (matrixModuleAction (fun s a => (boundedSiteMatrix (j.val + 1) site s a : ℝ))
        (coefficientLayerArray U j v)) e).val i : UnitAddCircle) =
      ∑ s, T j e s • ∑ a, boundedSiteMatrix (j.val + 1) site s a •
        ((v ⟨j,a⟩).val i : UnitAddCircle) := by
    change ((((∑ s : S, (T j e s : ℝ) • ∑ a : BoundedCoefficientExponent K (j.val + 1),
      (boundedSiteMatrix (j.val + 1) site s a : ℝ) • (v ⟨j,a⟩ : U j)) : U j).val i : ℝ) : UnitAddCircle) = _
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
      smul_eq_mul, ← zsmul_eq_mul, unitAddCircle_coe_sum, AddCircle.coe_zsmul]
  rw [AddCircle.coe_sub, he]
  exact add_sub_cancel _ _

variable [MeasurableSpace (CoefficientTorus (K := K) U)]
variable [BorelSpace (CoefficientTorus (K := K) U)]
variable (μ : Measure (CoefficientTorus (K := K) U)) [IsProbabilityMeasure μ]

noncomputable def coefficientSectionAmbientDensity
    (f : (CoefficientAmbientIndex K J → UnitAddCircle) → ℝ)
    (z : JetAmbientIndex (fun _ : Fin m => S) J → UnitAddCircle) : ℝ :=
  coefficientResidualAmbientDensity U R hR μ f (coefficientAmbientSiteSection T z)

theorem coefficientSectionAmbientDensity_lipschitz
    (f : (CoefficientAmbientIndex K J → UnitAddCircle) → ℝ) {L A : ℝ≥0}
    (hf : LipschitzWith L f) {C : ℝ} (hfb : ∀ z, ‖f z‖ ≤ C)
    (hT : ∀ j e, ∑ s, ‖T j e s‖ ≤ A) :
    LipschitzWith (L * A) (coefficientSectionAmbientDensity U site q T μ f) :=
  (coefficientResidualAmbientDensity_lipschitz U R hR μ f hf hfb).comp
    (coefficientAmbientSiteSection_lipschitz T hT)

omit [∀ j, Fintype (J j)] [BorelSpace (CoefficientTorus (K := K) U)] in
theorem coefficientSectionAmbientDensity_bounds
    (f : (CoefficientAmbientIndex K J → UnitAddCircle) → ℝ) {C : ℝ}
    (hf : ∀ z, f z ∈ Set.Icc (0 : ℝ) C) (z) :
    coefficientSectionAmbientDensity U site q T μ f z ∈ Set.Icc (0 : ℝ) C :=
  coefficientResidualAmbientDensity_bounds U R hR μ f hf _

omit [∀ j, Fintype (J j)] [IsProbabilityMeasure μ] in
theorem coefficientSectionAmbientDensity_eq [μ.IsAddLeftInvariant]
    (f : (CoefficientAmbientIndex K J → UnitAddCircle) → ℝ)
    (x : CoefficientTorus (K := K) U) :
    coefficientSectionAmbientDensity U site q T μ f
      (coefficientAmbientSiteEvaluation site (coefficientAmbientTorus U x)) =
    linearQuotientAverage (coefficientIntegerLattice U) R hR μ
      (fun z => f (coefficientAmbientTorus U z))
      (quotientIntegerCover (coefficientIntegerLattice U) q x) := by
  let r := linearQuotientEndomorphism (coefficientIntegerLattice U) R hR
  have hadd (a b : CoefficientTorus (K := K) U) :
      coefficientAmbientTorus U (r (a + b)) =
        coefficientAmbientTorus U (r a) + coefficientAmbientTorus U (r b) := by
    funext t
    simp only [map_add, coefficientAmbientTorus, Pi.add_apply]
  have hinv (z : CoefficientAmbientIndex K J → UnitAddCircle) :
      coefficientResidualAmbientDensity U R hR μ f (z + coefficientAmbientTorus U (r x)) =
        coefficientResidualAmbientDensity U R hR μ f z := by
    have ht := integral_add_left_eq_self (μ := μ)
      (fun y => f (z + coefficientAmbientTorus U (r y))) x
    simpa only [coefficientResidualAmbientDensity, hadd, add_assoc] using ht
  rw [coefficientSectionAmbientDensity, ← hinv,
    coefficientAmbientSiteSection_residual U site q T x]
  exact coefficientResidualAmbientDensity_eq U R hR μ f _

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.BooleanCubeKernel
open MeasureTheory VectorPolynomial
open scoped BigOperators Classical NNReal

theorem exists_fixed_kernel_ambient_density (m q : ℕ) :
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
    (_hdifference : ∀ i k, difference i (e k) = difference₀ i k)
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := K) U)]
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    [MeasurableSpace (SiteTorus (Finset (Fin q)) U)] [BorelSpace (SiteTorus (Finset (Fin q)) U)]
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (f : (CoefficientAmbientIndex K J → UnitAddCircle) → ℝ) {L C : ℝ≥0}
    (_hf : LipschitzWith L f) (_hcap : ∀ z, f z ∈ Set.Icc (0 : ℝ) C)
    (_hmass : (∫ x, f (coefficientAmbientTorus U x) ∂μ) = 1),
    let site := fun s k => affineSite root difference s (some k)
    let E := coefficientSiteTorusMap U site
    let π := Set.rangeFactorization E
    let cover := quotientIntegerCover (coefficientIntegerLattice U) d
    ∃ (g : Set.range E → ℝ)
      (F : (JetAmbientIndex (fun _ : Fin m => Finset (Fin q)) J → UnitAddCircle) → ℝ),
      Continuous g ∧ (∀ y, g y ∈ Set.Icc (0 : ℝ) C) ∧
      Integrable g (μ.map π) ∧ (∫ y, g y ∂μ.map π) = 1 ∧
      (realDensityMeasure μ (fun x => f (coefficientAmbientTorus U (cover x)))).map π =
        realDensityMeasure (μ.map π) g ∧
      (∀ z, F z ∈ Set.Icc (0 : ℝ) C) ∧
      LipschitzWith (L * (Fintype.card (Finset (Fin q)) *
        Real.toNNReal (Real.exp ((P + A) ^ A)))) F ∧
      (∀ x, g (π x) = F (coefficientAmbientSiteEvaluation site (coefficientAmbientTorus U x))) ∧
      ∀ {X Index : Type*} [Fintype Index]
        (frequency : Index → ∀ j, (K →₀ ℕ) → J j → ℤ) (coeff : Index → ℂ) {η : ℝ},
        (∀ x, ‖coefficientTorusFourierSum U frequency coeff x - (f (coefficientAmbientTorus U x) : ℂ)‖ ≤ η) →
        ∀ (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)),
        (∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j)) →
        ∀ (hm : ∀ j e, coefficients (p j) e ∈ U j) (z : Option K → X → ℝ),
          ‖affineCubeFourierProjection U root difference frequency p coeff z -
            (g (π (affineCoefficientCoverSample U p hm d z)) : ℂ)‖ ≤ η := by
  obtain ⟨A, hA, hsection⟩ := exists_fixed_kernel_bounded_section m q
  refine ⟨A, hA, ?_⟩
  intro K₀ _ root₀ difference₀ a ha hperiod P hP hK hsite
  obtain ⟨d, hd, hdb, hsection⟩ := hsection root₀ difference₀ a ha hperiod hP hK hsite
  refine ⟨d, hd, hdb, ?_⟩
  intro K _ root difference e hroot hdifference J _ U _ _ _ _ _ μ _ _ f L C hf hcap hmass site E π cover
  obtain ⟨T, hTb, hT⟩ := hsection root difference e hroot hdifference
  have hb (z) : ‖f z‖ ≤ C := by rw [Real.norm_of_nonneg (hcap z).1]; exact (hcap z).2
  obtain ⟨g, hgc, hgb, hgi, hgm, hg, hglaw⟩ :=
    exists_covered_coefficient_density U site d hd T (fun j x => hT j x) μ
      (fun x => f (coefficientAmbientTorus U x))
      (hf.continuous.comp (coefficientAmbientTorus_continuous U))
      (fun x => hcap _) hmass
  refine ⟨g, coefficientSectionAmbientDensity U site d T μ f,
    hgc, hgb, hgi, hgm, hglaw,
    coefficientSectionAmbientDensity_bounds U site d T μ f hcap, ?_, ?_, ?_⟩
  · apply coefficientSectionAmbientDensity_lipschitz U site d T μ f hf hb
    intro j i
    have hentry (s) : ‖T j i s‖ ≤ Real.exp ((P + A) ^ A) := by
      have h := (Finset.single_le_sum (fun k _ => abs_nonneg (T j k s : ℝ))
        (Finset.mem_univ i)).trans (hTb j s)
      simpa only [← Int.norm_cast_real, Real.norm_eq_abs] using h
    calc
      _ ≤ ∑ _s : Finset (Fin q), Real.exp ((P + A) ^ A) :=
        Finset.sum_le_sum (fun s _ => hentry s)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        NNReal.coe_mul, NNReal.coe_natCast, Real.toNNReal_of_nonneg (Real.exp_pos _).le]
                  rfl
  · intro x
    exact (hg x).trans (coefficientSectionAmbientDensity_eq U site d T μ f x).symm
  · intro X Index _ frequency coeff η happrox p hp hm z
    let R := coefficientSiteResidual U site (fun _ => d) T
    let hR := coefficientSiteResidual_preserves_lattice U site (fun _ => d) T
    have hfactor (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ) :
        (coefficientArrayFunctional U frequency).comp R = 0 ↔
          affineCubeModeFactors U root difference frequency := by
      change (coefficientArrayFunctional U frequency).comp
        (coefficientSiteResidual U site (fun _ => d) T) = 0 ↔ _
      rw [coefficientSiteResidual_zero_iff U site (fun _ => d) T (fun _ => hd) (fun j x => hT j x),
        affineCubeModeFactors_iff_bounded]
    have he := coefficientTorusFourierProjection_approx_residualAverage U R hR root difference hfactor
      frequency coeff μ (fun x => f (coefficientAmbientTorus U x)) happrox
      (affineSampleCoefficientTorus U p hm z)
      (coefficientResidual_section_integrable U R hR μ _
        (hf.continuous.comp (coefficientAmbientTorus_continuous U)) (fun x => hb _) _)
    have hvalue := hg (affineCoefficientCoverSample U p hm d z)
    rw [affineCoefficientCoverSample_projection U p hm d hd z] at hvalue
    rw [hvalue]
    simpa only [coefficientTorusCharacter_sample U _ p hp hm z, affineCubeFourierProjection] using he

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel
open MeasureTheory VectorPolynomial
open scoped BigOperators Classical NNReal

theorem exists_fixed_kernel_ambient_density_multiple (m q : ℕ) :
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
    (_hdifference : ∀ i k, difference i (e k) = difference₀ i k)
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := K) U)]
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    [MeasurableSpace (SiteTorus (Finset (Fin q)) U)] [BorelSpace (SiteTorus (Finset (Fin q)) U)]
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (f : (CoefficientAmbientIndex K J → UnitAddCircle) → ℝ) {L C : ℝ≥0}
    (_hf : LipschitzWith L f) (_hcap : ∀ z, f z ∈ Set.Icc (0 : ℝ) C)
    (_hmass : (∫ x, f (coefficientAmbientTorus U x) ∂μ) = 1),
    let site := fun s k => affineSite root difference s (some k)
    let E := coefficientSiteTorusMap U site
    let π := Set.rangeFactorization E
    let cover := quotientIntegerCover (coefficientIntegerLattice U) d
    ∃ (g : Set.range E → ℝ)
      (F : (JetAmbientIndex (fun _ : Fin m => Finset (Fin q)) J → UnitAddCircle) → ℝ),
      Continuous g ∧ (∀ y, g y ∈ Set.Icc (0 : ℝ) C) ∧
      Integrable g (μ.map π) ∧ (∫ y, g y ∂μ.map π) = 1 ∧
      (realDensityMeasure μ (fun x => f (coefficientAmbientTorus U (cover x)))).map π =
        realDensityMeasure (μ.map π) g ∧
      (∀ z, F z ∈ Set.Icc (0 : ℝ) C) ∧
      LipschitzWith (L * (Fintype.card (Finset (Fin q)) *
        Real.toNNReal (Real.exp ((P + A) ^ A)))) F ∧
      (∀ x, g (π x) = F (coefficientAmbientSiteEvaluation site (coefficientAmbientTorus U x))) ∧
      ∀ {X Index : Type*} [Fintype Index]
        (frequency : Index → ∀ j, (K →₀ ℕ) → J j → ℤ) (coeff : Index → ℂ) {η : ℝ},
        (∀ x, ‖coefficientTorusFourierSum U frequency coeff x - (f (coefficientAmbientTorus U x) : ℂ)‖ ≤ η) →
        ∀ (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)),
        (∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j)) →
        ∀ (hm : ∀ j e, coefficients (p j) e ∈ U j) (z : Option K → X → ℝ),
          ‖affineCubeFourierProjection U root difference frequency p coeff z -
            (g (π (affineCoefficientCoverSample U p hm d z)) : ℂ)‖ ≤ η := by
  obtain ⟨A, hA, hsection⟩ := exists_fixed_kernel_bounded_section_multiple m q
  refine ⟨A, hA, ?_⟩
  intro K₀ _ root₀ difference₀ a ha hperiod P hP hK hsite period hp hpP
  obtain ⟨d, hdiv, hd, hdb, hsection⟩ := hsection root₀ difference₀ a ha hperiod hP hK hsite period hp hpP
  refine ⟨d, hdiv, hd, hdb, ?_⟩
  intro K _ root difference e hroot hdifference J _ U _ _ _ _ _ μ _ _ f L C hf hcap hmass site E π cover
  obtain ⟨T, hTb, hT⟩ := hsection root difference e hroot hdifference
  have hb (z) : ‖f z‖ ≤ C := by rw [Real.norm_of_nonneg (hcap z).1]; exact (hcap z).2
  obtain ⟨g, hgc, hgb, hgi, hgm, hg, hglaw⟩ :=
    exists_covered_coefficient_density U site d hd T (fun j x => hT j x) μ
      (fun x => f (coefficientAmbientTorus U x))
      (hf.continuous.comp (coefficientAmbientTorus_continuous U))
      (fun x => hcap _) hmass
  refine ⟨g, coefficientSectionAmbientDensity U site d T μ f,
    hgc, hgb, hgi, hgm, hglaw,
    coefficientSectionAmbientDensity_bounds U site d T μ f hcap, ?_, ?_, ?_⟩
  · apply coefficientSectionAmbientDensity_lipschitz U site d T μ f hf hb
    intro j i
    have hentry (s) : ‖T j i s‖ ≤ Real.exp ((P + A) ^ A) := by
      have h := (Finset.single_le_sum (fun k _ => abs_nonneg (T j k s : ℝ))
        (Finset.mem_univ i)).trans (hTb j s)
      simpa only [← Int.norm_cast_real, Real.norm_eq_abs] using h
    calc
      _ ≤ ∑ _s : Finset (Fin q), Real.exp ((P + A) ^ A) :=
        Finset.sum_le_sum (fun s _ => hentry s)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        NNReal.coe_mul, NNReal.coe_natCast, Real.toNNReal_of_nonneg (Real.exp_pos _).le]
                  rfl
  · intro x
    exact (hg x).trans (coefficientSectionAmbientDensity_eq U site d T μ f x).symm
  · intro X Index _ frequency coeff η happrox p hp hm z
    let R := coefficientSiteResidual U site (fun _ => d) T
    let hR := coefficientSiteResidual_preserves_lattice U site (fun _ => d) T
    have hfactor (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ) :
        (coefficientArrayFunctional U frequency).comp R = 0 ↔
          affineCubeModeFactors U root difference frequency := by
      change (coefficientArrayFunctional U frequency).comp
        (coefficientSiteResidual U site (fun _ => d) T) = 0 ↔ _
      rw [coefficientSiteResidual_zero_iff U site (fun _ => d) T (fun _ => hd) (fun j x => hT j x),
        affineCubeModeFactors_iff_bounded]
    have he := coefficientTorusFourierProjection_approx_residualAverage U R hR root difference hfactor
      frequency coeff μ (fun x => f (coefficientAmbientTorus U x)) happrox
      (affineSampleCoefficientTorus U p hm z)
      (coefficientResidual_section_integrable U R hR μ _
        (hf.continuous.comp (coefficientAmbientTorus_continuous U)) (fun x => hb _) _)
    have hvalue := hg (affineCoefficientCoverSample U p hm d z)
    rw [affineCoefficientCoverSample_projection U p hm d hd z] at hvalue
    rw [hvalue]
    simpa only [coefficientTorusCharacter_sample U _ p hp hm z, affineCubeFourierProjection] using he

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.AllocatedFixedProjectedFourier
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory Polynomial
open scoped Classical NNReal

theorem exists_allocated_fixed_projected_fourier (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {G : Type*} [Fintype G]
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
      physicalDensityProjection U root dirs d density f ∧
      ∀ {T : Type*} [Fintype T]
        (frequency : T → ∀ j, (LayerSamplerVariables G I n B →₀ ℕ) → J j → ℤ) {L : ℝ}, 0 ≤ L →
        (∀ a j e, e.degree ≤ j.val + 1 → ∀ t, |(frequency a j e t : ℝ)| ≤ L) →
        ∃ rows : T → ∀ j, Matrix (Finset (Fin q)) (J j) ℤ,
          (∀ a j s t, |(rows a j s t : ℝ)| ≤ Real.exp ((P + A) ^ A) * L) ∧
          ∀ {X : Type*} (coeff : T → ℂ) {η : ℝ},
            (∀ z, ‖coefficientTorusFourierSum U frequency coeff z - (density z : ℂ)‖ ≤ η) →
            ∀ (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)),
            (∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j)) →
            ∀ (hm : ∀ j e, coefficients (p j) e ∈ U j)
              (v : Option (LayerSamplerVariables G I n B) → X → ℝ),
              ‖retainedSiteFourierSum U root dirs frequency rows coeff
                  (affineCoveredSiteSample U root dirs d p hm v) -
                (f (F (affineCoefficientCoverSample U p hm d v)) : ℂ)‖ ≤ η := by
  obtain ⟨A₀, _, hcover⟩ := exists_fixed_kernel_euclidean_density_projected_fourier m q
  obtain ⟨A, hA, hbudget⟩ := exists_natPolynomial_eval_budget ((X + C (q + 2 + A₀)) ^ A₀)
  refine ⟨A, hA, ?_⟩
  intro G _ I _ n B _ J _ U b R σ S c x P hP hG hc hL M hperiod
  let Q := P + (q + 2 : ℕ)
  have hPQ : P ≤ Q := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hQ : 0 ≤ Q := hP.trans hPQ
  have hbound : (Q + A₀) ^ A₀ ≤ (P + A) ^ A := by
    simpa [Q, Polynomial.eval₂_pow, Nat.cast_add, add_assoc] using hbudget P hP
  obtain ⟨a, ha, _, hperiod⟩ := hperiod
  obtain ⟨d, hd, hdb, hcover⟩ := hcover (fun g => c (.inl g) + (x g none : ℤ))
    (fun i g => (x g (some i) : ℤ)) (a : ℤ) (by exact_mod_cast ha.ne') hperiod hQ (hG.trans hPQ)
    (kernelCubeBox_site_le_exp (fun g => c (.inl g)) x hc hL)
  refine ⟨d, hd, hdb.trans (Real.exp_le_exp.mpr hbound), ?_⟩
  intro y _ _ _ _ _ _ hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall μ _ _ ν _ _
  have hs := allocatedCoefficientDensity_positive_spec B U b hb o hR hσ S C V hC hV
    hσ1 Cinv hCinv hchart hsmall μ ν
  intro density cap root dirs F cover ξ
  obtain ⟨f, hfc, hfb, hfi, hfm, hflaw, hprojection, hf⟩ := hcover (allocatedPhysicalCubeRoot B U b S c x y) (allocatedPhysicalCubeDirections B U b S x y)
    Sum.inl (fun _ => rfl) (fun _ _ => rfl) U μ ν _ hs.1 hs.2.1 hs.2.2.2.1
  refine ⟨f, hfc, hfb, hfi, hfm, hflaw, hprojection, ?_⟩
  intro T _ frequency L hL hfrequency
  obtain ⟨rows, hrows, happ⟩ := hf frequency hL hfrequency
  refine ⟨rows, ?_, happ⟩
  intro a j s t
  exact (hrows a j s t).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hbound) hL)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SpatialNumericEnvelopeFunctoriality
noncomputable section
namespace OAI

section

namespace Erdos3

open BooleanCubeKernel
open scoped NNReal

noncomputable def anisotropicSpatialMeshLog (j d : ℕ) (p l : ℝ) : ℝ :=
  (j : ℝ) ^ 2 + j * l + 4 * (j + d) + spatialProfileLog j d p + 3

theorem anisotropicSpatialMeshThreshold_le_exp {I J : Type*} [Fintype I] [Fintype J]
    (N : Type*) [Fintype N] (s : I ↪ J) {C p l : ℝ}
    (hp : 0 ≤ p) (hC : 0 ≤ C) (hCl : C ≤ Real.exp l) :
    anisotropicSpatialMeshThreshold s N C ≤
      Real.exp (anisotropicSpatialMeshLog (Fintype.card (Unit ⊕ I))
        (Fintype.card (UnselectedColumn s ⊕ N)) p l) := by
  let j := Fintype.card (Unit ⊕ I)
  let d := Fintype.card (UnselectedColumn s ⊕ N)
  let P := spatialProfileLog j d p
  let Q := ((j + d : ℕ) : ℝ) * 4 + P
  have hP : 0 ≤ P := spatialProfileLog_nonneg j d hp
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hK : ((d + j : ℝ) * probabilityProfileLipschitz) ≤ Real.exp P :=
    (spatialProfileLog_bounds N s (M := 0) hp (by simpa using Real.exp_nonneg p)).2.2.2
  have hfour : (4 : ℝ) ^ (j + d) ≤ Real.exp (((j + d : ℕ) : ℝ) * 4) :=
    pow_le_exp_mul_of_le_exp (by norm_num) (by linarith [Real.add_one_le_exp (4 : ℝ)])
      (by norm_num) (j + d) le_rfl
  have hprod : 4 ^ (j + d) * ((d + j : ℝ) * probabilityProfileLipschitz) ≤ Real.exp Q := by
    calc
      _ ≤ Real.exp (((j + d : ℕ) : ℝ) * 4) * Real.exp P := by gcongr
      _ = _ := (Real.exp_add _ _).symm
  have hsum := one_add_le_exp_succ hQ hprod
  have hdet : (j.factorial : ℝ) * C ^ j ≤ Real.exp ((j : ℝ) ^ 2 + j * l) := by
    calc
      _ ≤ Real.exp ((j : ℝ) ^ 2) * (Real.exp l) ^ j := by
        gcongr
        exact factorial_le_exp_sq j
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]
  change 2 * (1 + 4 ^ (j + d) * ((d + j : ℝ) * probabilityProfileLipschitz)) *
    (j.factorial * C ^ j) ≤ _
  calc
    _ ≤ Real.exp 2 * Real.exp (Q + 1) * Real.exp ((j : ℝ) ^ 2 + j * l) := by
      gcongr
      linarith [Real.add_one_le_exp (2 : ℝ)]
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp [anisotropicSpatialMeshLog, Q, P]
      push_cast
      ring

theorem anisotropicSpatialDensityLip_le_exp {I J : Type*} [Fintype I] [Fintype J]
    (s : I ↪ J) {M : ℕ} {p : ℝ} (hp : 0 ≤ p) (hM : 0 < M)
    (hMp : (M : ℝ) ≤ Real.exp p)
    (hI : (Fintype.card (Unit ⊕ I) : ℝ) ≤ p) (hJ : (Fintype.card J : ℝ) ≤ p) :
    anisotropicSpatialDensityLip s (1 / (M : ℝ)) ≤
      Real.exp (anisotropicSpatialCapLog p +
        2 * spatialProfileLog (Fintype.card (Unit ⊕ I)) (Fintype.card (UnselectedColumn s)) p) := by
  let P := spatialProfileLog (Fintype.card (Unit ⊕ I)) (Fintype.card (UnselectedColumn s)) p
  have hdata := spatialProfileLog_bounds Empty s hp hMp
  have hinv : physicalSpatialInverseBound I (1 / (M : ℝ)) ≤ Real.exp P := by
    rw [physicalSpatialInverseBound_eq_scalar]
    simpa only [P, Fintype.card_sum, Fintype.card_empty, add_zero] using hdata.2.1
  have hK : ((Fintype.card (UnselectedColumn s) + Fintype.card (Unit ⊕ I) : ℝ) *
      probabilityProfileLipschitz) ≤ Real.exp P := by
    simpa only [P, Fintype.card_sum, Fintype.card_empty, add_zero] using hdata.2.2.2
  have hcap := anisotropicSpatialDensityCap_exp_bound s hp hM hMp hI hJ
  have hcap0 := anisotropicSpatialDensityCap_nonneg s
    (show 0 ≤ 1 / (M : ℝ) by positivity)
  have hinv0 : 0 ≤ physicalSpatialInverseBound I (1 / (M : ℝ)) := by
    unfold physicalSpatialInverseBound
    positivity
  unfold anisotropicSpatialDensityLip
  calc
    _ ≤ Real.exp (anisotropicSpatialCapLog p) * Real.exp P * Real.exp P := by gcongr
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem probabilityProfileLipschitz_le_comparisonProfileBound :
    (probabilityProfileLipschitz : ℝ) ≤ VectorPolynomial.comparisonProfileBound :=
  (Nat.le_ceil _).trans (by unfold VectorPolynomial.comparisonProfileBound; push_cast; linarith)

noncomputable def spatialFixedProfileEnvelope {A : Type*} [Semiring A] (p : A) : A :=
  (p + 1) * p + p ^ 2 + 4 * p + (VectorPolynomial.comparisonProfileBound : ℕ) + 1

noncomputable def spatialDisplacementEnvelope {A : Type*} [Semiring A] (p : A) : A :=
  p ^ 2 + (p + 3) * spatialFixedProfileEnvelope p + 2 * p + p

noncomputable def spatialDiscretizationEnvelope {A : Type*} [Semiring A] (p l : A) : A :=
  2 * p ^ 2 + (2 * p + 4) * spatialFixedProfileEnvelope p +
    (p + 2 * (2 * p)) * (spatialFixedProfileEnvelope p + 4) + 4 + p * l

noncomputable def spatialMeshEnvelope {A : Type*} [Semiring A] (p l : A) : A :=
  p ^ 2 + p * l + 4 * (p + 2 * p) + spatialFixedProfileEnvelope p + 3

noncomputable def spatialLipschitzEnvelope {A : Type*} [Semiring A] (p : A) : A :=
  anisotropicSpatialCapLog p + 2 * spatialFixedProfileEnvelope p

theorem spatialCostEnvelopes_nonneg {p l : ℝ} (hp : 0 ≤ p) (hl : 0 ≤ l) :
    0 ≤ spatialFixedProfileEnvelope p ∧ 0 ≤ spatialDisplacementEnvelope p ∧
      0 ≤ spatialDiscretizationEnvelope p l ∧ 0 ≤ spatialMeshEnvelope p l ∧
      0 ≤ spatialLipschitzEnvelope p := by
  dsimp only [spatialDisplacementEnvelope, spatialDiscretizationEnvelope,
    spatialMeshEnvelope, spatialLipschitzEnvelope, spatialFixedProfileEnvelope, anisotropicSpatialCapLog]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> positivity

theorem spatialProfileLog_le_fixedEnvelope (j d : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hj : (j : ℝ) ≤ p) (hd : (d : ℝ) ≤ 2 * p) :
    spatialProfileLog j d p ≤ spatialFixedProfileEnvelope p := by
  have hprofile := probabilityProfileLipschitz_le_comparisonProfileBound
  calc
    _ ≤ (p + 1) * p + p ^ 2 + 2 * p + 2 * p +
        (VectorPolynomial.comparisonProfileBound : ℝ) + 1 := by
      unfold spatialProfileLog
      gcongr
    _ = _ := by unfold spatialFixedProfileEnvelope; ring

theorem spatialDisplacementLog_le_envelope (j d e n : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hj : (j : ℝ) ≤ p) (hd : (d : ℝ) ≤ 2 * p)
    (he : (e : ℝ) ≤ p) (hn : (n : ℝ) ≤ p) :
    spatialDisplacementLog j d e n p ≤ spatialDisplacementEnvelope p := by
  have hprofile := spatialProfileLog_le_fixedEnvelope j d hp hj hd
  have hprofile0 := spatialProfileLog_nonneg j d hp
  unfold spatialDisplacementLog spatialDisplacementEnvelope
  gcongr

theorem spatialDiscretizationLog_le_envelope (j d : ℕ) {p l : ℝ}
    (hp : 0 ≤ p) (hl : 0 ≤ l) (hj : (j : ℝ) ≤ p) (hd : (d : ℝ) ≤ 2 * p) :
    spatialDiscretizationLog j d p l ≤ spatialDiscretizationEnvelope p l := by
  have hprofile := spatialProfileLog_le_fixedEnvelope j d hp hj hd
  have hprofile0 := spatialProfileLog_nonneg j d hp
  dsimp only [spatialDiscretizationLog, spatialDiscretizationEnvelope]
  gcongr

theorem anisotropicSpatialMeshLog_le_envelope (j d : ℕ) {p l : ℝ}
    (hp : 0 ≤ p) (hl : 0 ≤ l) (hj : (j : ℝ) ≤ p) (hd : (d : ℝ) ≤ 2 * p) :
    anisotropicSpatialMeshLog j d p l ≤ spatialMeshEnvelope p l := by
  have hprofile := spatialProfileLog_le_fixedEnvelope j d hp hj hd
  unfold anisotropicSpatialMeshLog spatialMeshEnvelope
  gcongr

end Erdos3

end

section

namespace Erdos3

open BooleanCubeKernel
open scoped NNReal

noncomputable def spatialLipschitzCostEnvelope {A : Type*} [Semiring A] (p l : A) : A :=
  p ^ 3 + spatialLipschitzEnvelope p + l + 1

noncomputable def spatialThresholdEnvelope {A : Type*} [Semiring A] (p l : A) : A :=
  spatialMeshEnvelope p l + (VectorPolynomial.comparisonProfileBound : ℕ) + 2 * p + l + 16

noncomputable def spatialBoundaryEnvelope {A : Type*} [Semiring A] (p l : A) : A :=
  l + (VectorPolynomial.comparisonProfileBound : ℕ) + 3 * p + 25

def spatialMovementEnvelope {A : Type*} [Semiring A] (p l : A) : A := p + l + 2

theorem spatialAuxiliaryDimensions {I G N : Type*} [Fintype I] [Fintype G] [Fintype N]
    (s : I ↪ G) {p : ℝ} (hG : (Fintype.card G : ℝ) ≤ p) (hN : (Fintype.card N : ℝ) ≤ p) :
    (Fintype.card (UnselectedColumn s) : ℝ) ≤ p ∧
      (Fintype.card (UnselectedColumn s ⊕ N) : ℝ) ≤ 2 * p ∧
      (Fintype.card (Option (G ⊕ N)) : ℝ) ≤ 1 + 2 * p := by
  have he : (Fintype.card (UnselectedColumn s) : ℝ) ≤ p :=
    (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans hG
  refine ⟨he, ?_, ?_⟩
  · simp only [Fintype.card_sum, Nat.cast_add]
    linarith
  · simp only [Fintype.card_option, Fintype.card_sum, Nat.cast_add, Nat.cast_one]
    linarith

theorem spatialPrimitiveCost_bounds {I G N X : Type*}
    [Fintype I] [Fintype G] [Fintype N] [Fintype X] (s : I ↪ G)
    {M : ℕ} {p l C₀ W Cg Centry : ℝ} (hp : 0 ≤ p) (hl : 0 ≤ l)
    (hM : 0 < M) (hMp : (M : ℝ) ≤ Real.exp p)
    (hI : (Fintype.card (Unit ⊕ I) : ℝ) ≤ p) (hG : (Fintype.card G : ℝ) ≤ p)
    (hN : (Fintype.card N : ℝ) ≤ p) (hX : (Fintype.card X : ℝ) ≤ p)
    (hC₀ : 0 ≤ C₀) (hC₀l : C₀ ≤ Real.exp l) (hW : 0 ≤ W) (hWl : W ≤ Real.exp l)
    (_hCg : 0 ≤ Cg) (hCgl : Cg ≤ Real.exp l)
    (hCentry : 0 ≤ Centry) (hCentryl : Centry ≤ Real.exp l) :
    anisotropicSpatialDiscretizationCost N s M C₀ ≤ Real.exp (spatialDiscretizationEnvelope p l) ∧
      Real.exp (p ^ 3) * (anisotropicSpatialDensityLip s (1 / (M : ℝ)) * (1 + W)) ≤
        Real.exp (spatialLipschitzCostEnvelope p l) ∧
      anisotropicSpatialMeshThreshold s N C₀ + 8 * probabilityProfileLipschitz +
        2 * Fintype.card (Option (G ⊕ N)) * (2 * Centry) ≤ Real.exp (spatialThresholdEnvelope p l) ∧
      Cg * (24 * probabilityProfileLipschitz * Fintype.card (Option (G ⊕ N) × X)) ≤
        Real.exp (spatialBoundaryEnvelope p l) ∧
      Fintype.card N * (2 * Centry) ≤ Real.exp (spatialMovementEnvelope p l) ∧
      smoothSpatialDisplacementCost N s M ≤ Real.exp (spatialDisplacementEnvelope p) := by
  obtain ⟨he, hd, hcoords⟩ := spatialAuxiliaryDimensions (N := N) s hG hN
  have hprofile := spatialProfileLog_le_fixedEnvelope (Fintype.card (Unit ⊕ I))
    (Fintype.card (UnselectedColumn s)) hp hI (by linarith)
  have hA := (anisotropicSpatialDiscretizationCost_le_exp N s hp hMp hC₀ hC₀l).trans
    (Real.exp_le_exp.mpr (spatialDiscretizationLog_le_envelope _ _ hp hl hI hd))
  have hB := (smoothSpatialDisplacementCost_le_exp N s hp hMp).trans
    (Real.exp_le_exp.mpr (spatialDisplacementLog_le_envelope _ _ _ _ hp hI hd he hN))
  have hLip : anisotropicSpatialDensityLip s (1 / (M : ℝ)) ≤
      Real.exp (spatialLipschitzEnvelope p) :=
    (anisotropicSpatialDensityLip_le_exp s hp hM hMp hI hG).trans
      (Real.exp_le_exp.mpr (by unfold spatialLipschitzEnvelope; linarith))
  have hLip0 := anisotropicSpatialDensityLip_nonneg s
    (show 0 ≤ 1 / (M : ℝ) by positivity)
  have hK : Real.exp (p ^ 3) * (anisotropicSpatialDensityLip s (1 / (M : ℝ)) * (1 + W)) ≤
      Real.exp (spatialLipschitzCostEnvelope p l) := by
    have hW1 := one_add_le_exp_succ hl hWl
    calc
      _ ≤ Real.exp (p ^ 3) * (Real.exp (spatialLipschitzEnvelope p) * Real.exp (l + 1)) := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; unfold spatialLipschitzCostEnvelope; ring
  have hmesh := (anisotropicSpatialMeshThreshold_le_exp N s hp hC₀ hC₀l).trans
    (Real.exp_le_exp.mpr (anisotropicSpatialMeshLog_le_envelope _ _ hp hl hI hd))
  have hP0 : (0 : ℝ) ≤ VectorPolynomial.comparisonProfileBound := Nat.cast_nonneg _
  have hLP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp VectorPolynomial.comparisonProfileBound :=
    probabilityProfileLipschitz_le_comparisonProfileBound.trans
      (by linarith [Real.add_one_le_exp (VectorPolynomial.comparisonProfileBound : ℝ)])
  have hprofileCost : 8 * (probabilityProfileLipschitz : ℝ) ≤
      Real.exp ((VectorPolynomial.comparisonProfileBound : ℝ) + 8) := by
    calc
      _ ≤ Real.exp 8 * Real.exp VectorPolynomial.comparisonProfileBound :=
        mul_le_mul (by linarith [Real.add_one_le_exp (8 : ℝ)]) hLP (NNReal.coe_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, add_comm]
  have hcoordsExp : (Fintype.card (Option (G ⊕ N)) : ℝ) ≤ Real.exp (1 + 2 * p) :=
    hcoords.trans (by linarith [Real.add_one_le_exp (1 + 2 * p)])
  have hXexp : (Fintype.card X : ℝ) ≤ Real.exp p := hX.trans (by linarith [Real.add_one_le_exp p])
  have hNexp : (Fintype.card N : ℝ) ≤ Real.exp p := hN.trans (by linarith [Real.add_one_le_exp p])
  have hshift : 2 * (Fintype.card (Option (G ⊕ N)) : ℝ) * (2 * Centry) ≤
      Real.exp (2 * p + l + 5) := by
    calc
      _ = 4 * Fintype.card (Option (G ⊕ N)) * Centry := by ring
      _ ≤ Real.exp 4 * Real.exp (1 + 2 * p) * Real.exp l := by
        gcongr
        linarith [Real.add_one_le_exp (4 : ℝ)]
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hT : anisotropicSpatialMeshThreshold s N C₀ + 8 * probabilityProfileLipschitz +
      2 * Fintype.card (Option (G ⊕ N)) * (2 * Centry) ≤ Real.exp (spatialThresholdEnvelope p l) := by
    let R := spatialMeshEnvelope p l + (VectorPolynomial.comparisonProfileBound : ℝ) + 2 * p + l + 13
    have hm0 := (spatialCostEnvelopes_nonneg hp hl).2.2.2.1
    have h1 := hmesh.trans (Real.exp_le_exp.mpr (show spatialMeshEnvelope p l ≤ R by dsimp [R]; linarith))
    have h2 := hprofileCost.trans (Real.exp_le_exp.mpr
      (show (VectorPolynomial.comparisonProfileBound : ℝ) + 8 ≤ R by dsimp [R]; linarith))
    have h3 := hshift.trans (Real.exp_le_exp.mpr (show 2 * p + l + 5 ≤ R by dsimp [R]; linarith))
    calc
      _ ≤ 3 * Real.exp R := by linarith
      _ ≤ Real.exp 3 * Real.exp R := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (3 : ℝ)]) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; unfold spatialThresholdEnvelope; dsimp [R]; ring
  have hQ : Cg * (24 * probabilityProfileLipschitz * Fintype.card (Option (G ⊕ N) × X)) ≤
      Real.exp (spatialBoundaryEnvelope p l) := by
    simp only [Fintype.card_prod, Nat.cast_mul]
    calc
      _ ≤ Real.exp l * (Real.exp 24 * Real.exp VectorPolynomial.comparisonProfileBound *
          (Real.exp (1 + 2 * p) * Real.exp p)) := by
        gcongr
        linarith [Real.add_one_le_exp (24 : ℝ)]
      _ = _ := by simp only [← Real.exp_add]; congr 1; unfold spatialBoundaryEnvelope; ring
  have hD : (Fintype.card N : ℝ) * (2 * Centry) ≤ Real.exp (spatialMovementEnvelope p l) := by
    calc
      _ ≤ Real.exp p * (Real.exp 2 * Real.exp l) := by
        gcongr
        linarith [Real.add_one_le_exp (2 : ℝ)]
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; unfold spatialMovementEnvelope; ring
  exact ⟨hA, hK, hT, hQ, hD, hB⟩

end Erdos3

end

section

namespace Erdos3

open BooleanCubeKernel VectorPolynomial
open scoped NNReal

noncomputable def normalizedTupleTolerance (X : Type*) [Fintype X] (p E : ℝ) : ℝ :=
  spatialTupleTolerance (Fintype.card X) (Real.exp (p ^ 3 + anisotropicSpatialCapLog p))
    (Real.exp (coefficientErrorVolumeLog p + 4)) (normalizedSpatialShare E / 2)

noncomputable def normalizedTupleNarrowWidth (X N : Type*) [Fintype X] [Fintype N]
    {G : Type*} [Fintype G] {q : ℕ} (s : Fin q ↪ G) (M : ℕ) (p E : ℝ) : ℝ :=
  twoTermErrorWidth (smoothSpatialDisplacementCost N s M) (normalizedTupleTolerance X p E)

noncomputable def normalizedTupleRadius (X : Type*) [Fintype X]
    {G : Type*} [Fintype G] {q : ℕ} (s : Fin q ↪ G) (M : ℕ) (p E W : ℝ) : ℝ :=
  twoTermErrorWidth (Real.exp (p ^ 3) * (anisotropicSpatialDensityLip s (1 / (M : ℝ)) * (1 + W)))
    (normalizedTupleTolerance X p E)

noncomputable def normalizedTupleResolution (X N : Type*) [Fintype X] [Fintype N]
    {G : Type*} [Fintype G] {q : ℕ} (s : Fin q ↪ G) (M : ℕ)
    (p E C₀ W Cg Centry : ℝ) : ℝ :=
  twoTermErrorResolution
    (anisotropicSpatialMeshThreshold s N C₀ + 8 * probabilityProfileLipschitz +
      2 * Fintype.card (Option (G ⊕ N)) * (2 * Centry))
    (anisotropicSpatialDiscretizationCost N s M C₀) (normalizedTupleTolerance X p E) +
    (Cg * (24 * probabilityProfileLipschitz * Fintype.card (Option (G ⊕ N) × X))) /
      (normalizedSpatialShare E / 2) +
    (Fintype.card N * (2 * Centry)) / normalizedTupleRadius X s M p E W

theorem normalizedTupleNarrowWidth_pos (X N : Type*) [Fintype X] [Fintype N]
    {G : Type*} [Fintype G] {q : ℕ} (s : Fin q ↪ G) (M : ℕ) (p E : ℝ) :
    0 < normalizedTupleNarrowWidth X N s M p E := by
  have ht : 0 < normalizedTupleTolerance X p E := (spatialTupleTolerance_spec (Fintype.card X) (Real.exp_nonneg _)
    (Real.exp_nonneg _) (half_pos (Real.exp_pos (-(E + 2))))).1
  exact (twoTermErrorWidth_spec (smoothSpatialDisplacementCost_nonneg N s M) ht).1

theorem normalizedTupleSpatialChoices {G N X : Type*}
    [Fintype G] [Fintype N] [Fintype X] {q m M : ℕ} (s : Fin q ↪ G)
    (hM : 0 < M) {p E : ℝ} (hp : 0 ≤ p) (hE : 0 ≤ E)
    (hm : ((m + 1 : ℕ) : ℝ) ≤ p) (hq : ((q + 1 : ℕ) : ℝ) ≤ p)
    (hG : (Fintype.card G : ℝ) ≤ p) (hX : (Fintype.card X : ℝ) ≤ p)
    (hMp : (M : ℝ) ≤ Real.exp p) :
    let ξ := normalizedTupleNarrowWidth X N s M p E
    let Qearly := anisotropicTupleEarlyBudget N s p (E + 3)
    0 < ξ ∧ ξ ≤ 1 ∧ ξ⁻¹ ≤ Real.exp (2 * (Qearly + spatialTupleToleranceLog Qearly) + 4) ∧
    ∀ {C₀ W L Cg Centry growth : ℝ}, 0 ≤ C₀ → 0 ≤ W → 1 ≤ L →
      0 ≤ Cg → 0 ≤ Centry → growth ≤ Real.exp p → W ≤ growth * L →
      let δ := normalizedTupleRadius X s M p E W
      let mesh := δ / 4
      let ρ := normalizedTupleResolution X N s M p E C₀ W Cg Centry
      0 < δ ∧ δ ≤ 1 ∧ 0 < mesh ∧ 0 < ρ ∧
        anisotropicSpatialMeshThreshold s N C₀ ≤ ρ ∧
        8 * probabilityProfileLipschitz ≤ ρ ∧
        2 * Fintype.card (Option (G ⊕ N)) * (2 * Centry) ≤ ρ ∧
        Fintype.card N * (2 * Centry) ≤ δ * ρ ∧
        Cg * (24 * probabilityProfileLipschitz * Fintype.card (Option (G ⊕ N) × X) / ρ) ≤
          normalizedSpatialShare E / 2 ∧
        ∀ (period : ℕ), period ≤ M ^ (m + 1) →
          allocatedTupleSpatialError (Fintype.card X) s N M period C₀ ρ ξ W δ mesh *
            coarseReferenceMassConstant q X W L ≤ normalizedSpatialShare E / 2 := by
  have hε : 0 < normalizedSpatialShare E / 2 := half_pos (Real.exp_pos _)
  have hεE : (normalizedSpatialShare E / 2)⁻¹ ≤ Real.exp (E + 3) := by
    unfold normalizedSpatialShare
    rw [inv_div, div_eq_mul_inv, ← Real.exp_neg, neg_neg]
    calc
      _ ≤ Real.exp 1 * Real.exp (E + 2) := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have h := boundedAnisotropicSpatialTuple_error_choices (N := N) (X := X) q s hM hp
    (by linarith : 0 ≤ E + 3) hm hq hG hX hMp hε hεE
  simpa only [normalizedTupleNarrowWidth, normalizedTupleTolerance, normalizedTupleRadius,
    normalizedTupleResolution, allocatedTupleSpatialError, mul_assoc] using h

end Erdos3

end

section

namespace Erdos3

open BooleanCubeKernel VectorPolynomial
open scoped NNReal

theorem canonicalSlicedSpatialChoices {G N X : Type*}
    [Fintype G] [Fintype N] [Fintype X] {q m M : ℕ} (selection : Fin q ↪ G)
    (hM : 0 < M) {p target : ℝ} (hp : 0 ≤ p) (htarget : 0 ≤ target)
    (hm : ((m + 1 : ℕ) : ℝ) ≤ p) (hq : ((q + 1 : ℕ) : ℝ) ≤ p)
    (hG : (Fintype.card G : ℝ) ≤ p) (hX : (Fintype.card X : ℝ) ≤ p)
    (hMp : (M : ℝ) ≤ Real.exp p) :
    let ξ := normalizedTupleNarrowWidth X N selection M p target
    let Qearly := anisotropicTupleEarlyBudget N selection p (target + 3)
    0 < ξ ∧ ξ ≤ 1 ∧ ξ⁻¹ ≤ Real.exp (2 * (Qearly + spatialTupleToleranceLog Qearly) + 4) ∧
    ∀ {C₀ W L Cg Centry growth earlyMesh : ℝ},
      0 ≤ C₀ → 0 ≤ W → 1 ≤ L → 0 ≤ Cg → 0 ≤ Centry →
      growth ≤ Real.exp p → W ≤ growth * L → 0 < earlyMesh →
      let δ := normalizedTupleRadius X selection M p target W
      let ρ := normalizedTupleResolution X N selection M p target C₀ W Cg Centry
      let mesh := min (δ / 4) earlyMesh
      0 < δ ∧ δ ≤ 1 ∧ 0 < ρ ∧ 0 < mesh ∧
        mesh ≤ earlyMesh ∧ mesh ≤ δ / 4 ∧
        anisotropicSpatialMeshThreshold selection N C₀ ≤ ρ ∧
        8 * probabilityProfileLipschitz ≤ ρ ∧
        2 * Fintype.card (Option (G ⊕ N)) * (2 * Centry) ≤ ρ ∧
        Fintype.card N * (2 * Centry) ≤ δ * ρ ∧
        Cg * (24 * probabilityProfileLipschitz * Fintype.card (Option (G ⊕ N) × X) / ρ) ≤
          normalizedSpatialShare target / 2 ∧
        ∀ (period : ℕ), period ≤ M ^ (m + 1) →
          allocatedTupleSpatialError (Fintype.card X) selection N M period C₀ ρ ξ W δ mesh *
            coarseReferenceMassConstant q X W L ≤ normalizedSpatialShare target / 2 := by
  intro ξ Qearly
  obtain ⟨hξ, hξ1, hξlog, hchoices⟩ :=
    normalizedTupleSpatialChoices (N := N) (X := X) (m := m) selection hM hp htarget
      hm hq hG hX hMp
  refine ⟨hξ, hξ1, hξlog, ?_⟩
  intro C₀ W L Cg Centry growth earlyMesh hC₀ hW hL hCg hCentry hgrowth hWscale hearlyMesh
    δ ρ mesh
  obtain ⟨hδ, hδ1, hmesh₀, hρ, hthreshold, hρ8, hshift, hmove, hboundary, hsite⟩ :=
    hchoices hC₀ hW hL hCg hCentry hgrowth hWscale
  have hfine : mesh ≤ δ / 4 := min_le_left _ _
  refine ⟨hδ, hδ1, hρ, lt_min hmesh₀ hearlyMesh, min_le_right _ _, hfine,
    hthreshold, hρ8, hshift, hmove, hboundary, ?_⟩
  intro period hperiod
  have hmass : 0 ≤ coarseReferenceMassConstant q X W L := by
    have hprofile := smoothProbabilityProfile_pos_zero
    unfold coarseReferenceMassConstant
    positivity
  exact (mul_le_mul_of_nonneg_right
    (allocatedTupleSpatialError_mono_mesh (Fintype.card X) selection N M period
      hC₀ hρ.le hξ.le hW hδ.le hfine) hmass).trans (hsite period hperiod)

end Erdos3

end

section

namespace Erdos3

open BooleanCubeKernel VectorPolynomial

noncomputable def spatialTupleCoarseMesh (n : ℕ) (G V K ε : ℝ) : ℝ :=
  twoTermErrorWidth K (spatialTupleTolerance n G V ε) / 4

theorem spatialTupleCoarseMesh_spec (n : ℕ) {G V K ε : ℝ}
    (hG : 0 ≤ G) (hV : 0 ≤ V) (hK : 0 ≤ K) (hε : 0 < ε) :
    0 < spatialTupleCoarseMesh n G V K ε ∧ spatialTupleCoarseMesh n G V K ε ≤ 1 / 4 ∧
      ∀ {g k v : ℝ}, 0 ≤ g → g ≤ G → 0 ≤ k → k ≤ K → 0 ≤ v → v ≤ V →
        n * (8 * k * spatialTupleCoarseMesh n G V K ε) * (1 + g)^n * v ≤ ε := by
  let t := spatialTupleTolerance n G V ε
  let δ := twoTermErrorWidth K t
  have ht := spatialTupleTolerance_spec n hG hV hε
  have hδ := twoTermErrorWidth_spec hK ht.1
  have ht0 : 0 < t := ht.1
  have hδ0 : 0 < δ := hδ.1
  have hr : 0 < spatialTupleCoarseMesh n G V K ε := div_pos hδ.1 (by norm_num)
  refine ⟨hr, div_le_div_of_nonneg_right hδ.2.1 (by norm_num), ?_⟩
  intro g k v hg hgG hk hkK hv hvV
  have hinner : 8 * k * spatialTupleCoarseMesh n G V K ε ≤ t := by
    have hkδ : k * δ ≤ K * δ := mul_le_mul_of_nonneg_right hkK hδ0.le
    change 8 * k * (δ / 4) ≤ t
    linarith [hδ.2.2]
  have hp : (1 + g)^n ≤ (2 + G)^n :=
    pow_le_pow_left₀ (by positivity) (by linarith) n
  calc
    _ ≤ n * t * (2 + G)^n * V := by gcongr
    _ = t * (2 + G)^n * (n * V) := by ring
    _ ≤ t * (2 + G)^n * (2 * (n + 1) * (1 + V)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    _ = t * (2 * (n + 1) * (2 + G)^n * (1 + V)) := by ring
    _ ≤ ε := ht.2.2

theorem twoTermErrorWidth_budget_antitone {B C ε : ℝ}
    (hB : 0 ≤ B) (hε : 0 ≤ ε) (hBC : B ≤ C) :
    twoTermErrorWidth C ε ≤ twoTermErrorWidth B ε := by
  unfold twoTermErrorWidth
  apply min_le_min_left
  exact div_le_div_of_nonneg_left hε (by positivity) (by linarith)

theorem normalizedTupleRadius_le_coarse (X : Type*) [Fintype X]
    {G : Type*} [Fintype G] {q : ℕ} (s : Fin q ↪ G) (M : ℕ) (p E : ℝ)
    {growth W : ℝ} (hgrowth : 0 ≤ growth) (hW : growth ≤ W) :
    normalizedTupleRadius X s M p E W / 4 ≤ normalizedTupleRadius X s M p E growth / 4 := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  unfold normalizedTupleRadius
  have hlip := anisotropicSpatialDensityLip_nonneg s (show 0 ≤ 1 / (M : ℝ) by positivity)
  apply twoTermErrorWidth_budget_antitone (by positivity)
  · exact (spatialTupleTolerance_spec (Fintype.card X) (Real.exp_nonneg _)
      (Real.exp_nonneg _) (half_pos (Real.exp_pos _))).1.le
  · gcongr

theorem normalizedTupleCoarseMesh_budget (X : Type*) [Fintype X]
    {G : Type*} [Fintype G] {q : ℕ} (s : Fin q ↪ G) (M : ℕ) (p E : ℝ)
    {growth : ℝ} (hgrowth : 0 ≤ growth) :
    let coarse := normalizedTupleRadius X s M p E growth / 4
    0 < coarse ∧ coarse ≤ 1 / 4 ∧
      ∀ {g k v : ℝ}, 0 ≤ g → g ≤ Real.exp (p^3 + anisotropicSpatialCapLog p) →
        0 ≤ k → k ≤ Real.exp (p^3) * (anisotropicSpatialDensityLip s (1 / (M : ℝ)) * (1 + growth)) →
        0 ≤ v → v ≤ Real.exp (coefficientErrorVolumeLog p + 4) →
        Fintype.card X * (8 * k * coarse) * (1 + g)^Fintype.card X * v ≤ normalizedSpatialShare E / 2 := by
  have hlip := anisotropicSpatialDensityLip_nonneg s (show 0 ≤ 1 / (M : ℝ) by positivity)
  exact spatialTupleCoarseMesh_spec (Fintype.card X) (Real.exp_nonneg _)
    (Real.exp_nonneg _) (by positivity) (half_pos (Real.exp_pos _))

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped NNReal

theorem allocatedTupleSpatialError_mono_width {I J : Type*} [Fintype I] [Fintype J]
    (n : ℕ) (selection : I ↪ J) (N : Type*) [Fintype N] (M period : ℕ)
    {Czero rho xi small W delta mesh : ℝ}
    (hC : 0 ≤ Czero) (hρ : 0 ≤ rho) (hsmall : 0 ≤ small)
    (hwidth : small ≤ xi) (hW : 0 ≤ W) (hδ : 0 ≤ delta) (hmesh : 0 ≤ mesh) :
    allocatedTupleSpatialError n selection N M period Czero rho small W delta mesh ≤
      allocatedTupleSpatialError n selection N M period Czero rho xi W delta mesh := by
  have hκ : 0 ≤ 1 / (M : ℝ) := by positivity
  have hE := anisotropicSpatialError_nonneg selection N M hκ hC hρ hsmall
  have hcap := anisotropicSpatialDensityCap_nonneg selection hκ
  have hlip := anisotropicSpatialDensityLip_nonneg selection hκ
  have hmono : anisotropicSpatialError selection N M (1 / (M : ℝ)) Czero rho small ≤
      anisotropicSpatialError selection N M (1 / (M : ℝ)) Czero rho xi := by
    rw [anisotropicSpatialError_decomposition, anisotropicSpatialError_decomposition]
    exact add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hwidth (smoothSpatialDisplacementCost_nonneg N selection M))
  have hE' := hE.trans hmono
  unfold allocatedTupleSpatialError
  dsimp only
  gcongr

end Erdos3.VectorPolynomial

namespace Erdos3

open BooleanCubeKernel VectorPolynomial
open scoped NNReal

theorem sharedWidthNormalizedTupleSpatialChoices {G N X : Type*}
    [Fintype G] [Fintype N] [Fintype X] {q m M : ℕ} (s : Fin q ↪ G)
    (hM : 0 < M) {p E : ℝ} (hp : 0 ≤ p) (hE : 0 ≤ E)
    (hm : ((m + 1 : ℕ) : ℝ) ≤ p) (hq : ((q + 1 : ℕ) : ℝ) ≤ p)
    (hG : (Fintype.card G : ℝ) ≤ p) (hX : (Fintype.card X : ℝ) ≤ p)
    (hMp : (M : ℝ) ≤ Real.exp p) {ξ : ℝ}
    (hξ : 0 < ξ) (hξle : ξ ≤ normalizedTupleNarrowWidth X N s M p E) :
    ξ ≤ 1 ∧
    ∀ {C₀ W L Cg Centry growth : ℝ}, 0 ≤ C₀ → 0 ≤ W → 1 ≤ L →
      0 ≤ Cg → 0 ≤ Centry → growth ≤ Real.exp p → W ≤ growth * L →
      let δ := normalizedTupleRadius X s M p E W
      let mesh := δ / 4
      let ρ := normalizedTupleResolution X N s M p E C₀ W Cg Centry
      0 < δ ∧ δ ≤ 1 ∧ 0 < mesh ∧ 0 < ρ ∧
        anisotropicSpatialMeshThreshold s N C₀ ≤ ρ ∧
        8 * probabilityProfileLipschitz ≤ ρ ∧
        2 * Fintype.card (Option (G ⊕ N)) * (2 * Centry) ≤ ρ ∧
        Fintype.card N * (2 * Centry) ≤ δ * ρ ∧
        Cg * (24 * probabilityProfileLipschitz * Fintype.card (Option (G ⊕ N) × X) / ρ) ≤
          normalizedSpatialShare E / 2 ∧
        ∀ (period : ℕ), period ≤ M ^ (m + 1) →
          allocatedTupleSpatialError (Fintype.card X) s N M period C₀ ρ ξ W δ mesh *
            coarseReferenceMassConstant q X W L ≤ normalizedSpatialShare E / 2 := by
  obtain ⟨_, hcanonical, _, hchoices⟩ := normalizedTupleSpatialChoices
    (N := N) (X := X) (m := m) s hM hp hE hm hq hG hX hMp
  refine ⟨hξle.trans hcanonical, ?_⟩
  intro C₀ W L Cg Centry growth hC₀ hW hL hCg hCentry hgrowth hWscale δ mesh ρ
  obtain ⟨hδ, hδ1, hmesh, hρ, hthreshold, hprofile, hshift, hmove, hboundary, hsite⟩ :=
    hchoices hC₀ hW hL hCg hCentry hgrowth hWscale
  refine ⟨hδ, hδ1, hmesh, hρ, hthreshold, hprofile, hshift, hmove, hboundary, ?_⟩
  intro period hperiod
  have hmass : 0 ≤ coarseReferenceMassConstant q X W L := by
    have hprofile0 := smoothProbabilityProfile_pos_zero
    unfold coarseReferenceMassConstant
    positivity
  exact (mul_le_mul_of_nonneg_right
    (allocatedTupleSpatialError_mono_width (Fintype.card X) s N M period hC₀ hρ.le
      hξ.le hξle hW hδ.le hmesh.le) hmass).trans (hsite period hperiod)

end Erdos3

end

section

namespace Erdos3

noncomputable def spatialPrimitiveEnvelope {A : Type*} [Semiring A] (p E l : A) : A :=
  p + E + l + 3 + (p ^ 3 + anisotropicSpatialCapLog p) +
    (coefficientErrorVolumeLog p + 4) + spatialDisplacementEnvelope p +
    spatialDiscretizationEnvelope p l + spatialLipschitzCostEnvelope p l +
    spatialThresholdEnvelope p l + spatialBoundaryEnvelope p l + spatialMovementEnvelope p l

noncomputable def spatialParameterBudget {A : Type*} [Semiring A] (p E l : A) : A :=
  let R := spatialPrimitiveEnvelope p E l
  3 * (2 * (R + spatialTupleToleranceLog R) + 4) + 8

theorem spatialPrimitiveEnvelope_bounds {p E l : ℝ}
    (hp : 0 ≤ p) (hE : 0 ≤ E) (hl : 0 ≤ l) :
    let R := spatialPrimitiveEnvelope p E l
    0 ≤ R ∧ p ≤ R ∧ E + 3 ≤ R ∧ p ^ 3 + anisotropicSpatialCapLog p ≤ R ∧
      coefficientErrorVolumeLog p + 4 ≤ R ∧ spatialDisplacementEnvelope p ≤ R ∧
      spatialDiscretizationEnvelope p l ≤ R ∧ spatialLipschitzCostEnvelope p l ≤ R ∧
      spatialThresholdEnvelope p l ≤ R ∧ spatialBoundaryEnvelope p l ≤ R ∧
      spatialMovementEnvelope p l ≤ R := by
  obtain ⟨_, hd, ha, hm, hk⟩ := spatialCostEnvelopes_nonneg hp hl
  have hcap : 0 ≤ p ^ 3 + anisotropicSpatialCapLog p := by
    have := anisotropicSpatialCapLog_nonneg hp
    positivity
  have hvol : 0 ≤ coefficientErrorVolumeLog p + 4 := by
    unfold coefficientErrorVolumeLog
    positivity
  have hK : 0 ≤ spatialLipschitzCostEnvelope p l := by
    unfold spatialLipschitzCostEnvelope
    positivity
  have hT : 0 ≤ spatialThresholdEnvelope p l := by
    unfold spatialThresholdEnvelope
    positivity
  have hQ : 0 ≤ spatialBoundaryEnvelope p l := by
    unfold spatialBoundaryEnvelope
    positivity
  have hD : 0 ≤ spatialMovementEnvelope p l := by
    unfold spatialMovementEnvelope
    positivity
  dsimp only [spatialPrimitiveEnvelope]
  repeat' apply And.intro
  all_goals linarith

theorem spatialParameterBudget_bounds {p E l : ℝ}
    (hp : 0 ≤ p) (hE : 0 ≤ E) (hl : 0 ≤ l) :
    let R := spatialPrimitiveEnvelope p E l
    let B := 2 * (R + spatialTupleToleranceLog R) + 4
    0 ≤ spatialParameterBudget p E l ∧ B ≤ spatialParameterBudget p E l ∧
      R ≤ B ∧ spatialTupleToleranceLog R ≤ B := by
  have hR := (spatialPrimitiveEnvelope_bounds hp hE hl).1
  have ht := spatialTupleToleranceLog_nonneg hR
  dsimp only [spatialParameterBudget]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem exists_spatialParameterBudget_bound :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ {p E l : ℝ}, 0 ≤ p → 0 ≤ E → 0 ≤ l →
      spatialParameterBudget p E l ≤ (p + E + l + a) ^ a := by
  let poly : Polynomial ℕ := spatialParameterBudget Polynomial.X Polynomial.X Polynomial.X
  obtain ⟨a, ha, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro p E l hp hE hl
  have hpq : p ≤ p + E + l := by linarith
  have hEq : E ≤ p + E + l := by linarith
  have hlq : l ≤ p + E + l := by linarith
  have hmono : spatialParameterBudget p E l ≤
      spatialParameterBudget (p + E + l) (p + E + l) (p + E + l) := by
    dsimp only [spatialParameterBudget, spatialPrimitiveEnvelope, spatialTupleToleranceLog,
      spatialDisplacementEnvelope, spatialDiscretizationEnvelope, spatialLipschitzCostEnvelope,
      spatialThresholdEnvelope, spatialBoundaryEnvelope, spatialMovementEnvelope,
      spatialMeshEnvelope, spatialLipschitzEnvelope, spatialFixedProfileEnvelope,
      coefficientErrorVolumeLog, anisotropicSpatialCapLog]
    gcongr
  apply hmono.trans
  simpa [poly, spatialParameterBudget, spatialPrimitiveEnvelope, spatialTupleToleranceLog,
    spatialDisplacementEnvelope, spatialDiscretizationEnvelope, spatialLipschitzCostEnvelope,
    spatialThresholdEnvelope, spatialBoundaryEnvelope, spatialMovementEnvelope,
    spatialMeshEnvelope, spatialLipschitzEnvelope, spatialFixedProfileEnvelope,
    coefficientErrorVolumeLog, anisotropicSpatialCapLog, Polynomial.eval₂_pow]
    using hbound (p + E + l) (by positivity)

end Erdos3

end

section

namespace Erdos3

section Maps

variable {α β : Type*} [Semiring α] [Semiring β] (f : α →+* β)

@[simp] theorem map_coefficientErrorSpatialLog (p : α) :
    f (coefficientErrorSpatialLog p) = coefficientErrorSpatialLog (f p) := by
  simp [coefficientErrorSpatialLog, coefficientErrorVolumeLog, anisotropicSpatialCapLog,
    map_ofNat]

@[simp] theorem map_spatialPrimitiveEnvelope (p E l : α) :
    f (spatialPrimitiveEnvelope p E l) = spatialPrimitiveEnvelope (f p) (f E) (f l) := by
  simp [spatialPrimitiveEnvelope, spatialDisplacementEnvelope,
    spatialDiscretizationEnvelope, spatialLipschitzCostEnvelope,
    spatialThresholdEnvelope, spatialBoundaryEnvelope, spatialMovementEnvelope,
    spatialMeshEnvelope, spatialLipschitzEnvelope, spatialFixedProfileEnvelope,
    coefficientErrorVolumeLog, anisotropicSpatialCapLog, map_ofNat]

@[simp] theorem map_spatialTupleToleranceLog (p : α) :
    f (spatialTupleToleranceLog p) = spatialTupleToleranceLog (f p) := by
  simp [spatialTupleToleranceLog, map_ofNat]

@[simp] theorem map_spatialParameterBudget (p E l : α) :
    f (spatialParameterBudget p E l) = spatialParameterBudget (f p) (f E) (f l) := by
  simp only [spatialParameterBudget, map_add, map_mul, map_ofNat,
    map_spatialPrimitiveEnvelope, map_spatialTupleToleranceLog]

end Maps

theorem coefficientErrorSpatialLog_mono {p p' : ℝ}
    (hp : 0 ≤ p) (hpp : p ≤ p') :
    coefficientErrorSpatialLog p ≤ coefficientErrorSpatialLog p' := by
  have hp' : 0 ≤ p' := hp.trans hpp
  dsimp only [coefficientErrorSpatialLog, coefficientErrorVolumeLog,
    anisotropicSpatialCapLog]
  gcongr

theorem spatialPrimitiveEnvelope_mono {p E l p' E' l' : ℝ}
    (hp : 0 ≤ p) (_hE : 0 ≤ E) (hl : 0 ≤ l)
    (hpp : p ≤ p') (hEE : E ≤ E') (hll : l ≤ l') :
    spatialPrimitiveEnvelope p E l ≤ spatialPrimitiveEnvelope p' E' l' := by
  have hp' : 0 ≤ p' := hp.trans hpp
  dsimp only [spatialPrimitiveEnvelope, spatialDisplacementEnvelope,
    spatialDiscretizationEnvelope, spatialLipschitzCostEnvelope,
    spatialThresholdEnvelope, spatialBoundaryEnvelope, spatialMovementEnvelope,
    spatialMeshEnvelope, spatialLipschitzEnvelope, spatialFixedProfileEnvelope,
    coefficientErrorVolumeLog, anisotropicSpatialCapLog]
  gcongr

theorem spatialTupleToleranceLog_mono {p p' : ℝ}
    (hp : 0 ≤ p) (hpp : p ≤ p') :
    spatialTupleToleranceLog p ≤ spatialTupleToleranceLog p' := by
  dsimp only [spatialTupleToleranceLog]
  gcongr

theorem spatialParameterBudget_mono {p E l p' E' l' : ℝ}
    (hp : 0 ≤ p) (hE : 0 ≤ E) (hl : 0 ≤ l)
    (hpp : p ≤ p') (hEE : E ≤ E') (hll : l ≤ l') :
    spatialParameterBudget p E l ≤ spatialParameterBudget p' E' l' := by
  have hR := (spatialPrimitiveEnvelope_bounds hp hE hl).1
  have hRR := spatialPrimitiveEnvelope_mono hp hE hl hpp hEE hll
  have hT := spatialTupleToleranceLog_mono hR hRR
  dsimp only [spatialParameterBudget]
  linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedProjectedReferenceData
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory Polynomial
open scoped BigOperators Classical NNReal

theorem exists_allocated_projected_reference_jet_mass (m q : ℕ) :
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
      physicalDensityProjection U root dirs d density f ∧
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
        ∃ (Index : Type) (inst : Fintype Index), let _ := inst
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
  obtain ⟨A, hA, hdata⟩ := exists_allocated_fixed_projected_fourier m q
  obtain ⟨T, hT, hmass⟩ := exists_coarse_reference_jet_mass m q
  refine ⟨A, T, hA, hT, ?_⟩
  intro G _ I _ n B _ J _ U b R σ S c x P hP hG hc hL M hperiod
  obtain ⟨d, hd, hdb, hdata⟩ := hdata B U b S c x hP hG hc hL hperiod
  refine ⟨d, hd, hdb, ?_⟩
  intro y _ _ _ _ _ _ hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall μ _ _ ν _ _
    density cap root dirs F cover ξ
  obtain ⟨f, hfc, hfb, hfi, hfm, hflaw, hprojection, hrows⟩ :=
    hdata y hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall μ ν
  have hfourier : ∀ (_hm : (m : ℝ) ≤ P)
        (_hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
        (_hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (_hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
        (_hcount : ∀ j : Fin m,
          (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ P)
        (_hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (_hn : ∀ j, (n j : ℝ) ≤ P)
        (_hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
        (_hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
        (_hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (_hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
        {δ : ℝ} (_hδ : 0 < δ) (_hδP : δ⁻¹ ≤ Real.exp P),
        let Q := allocatedJetFourierBudget m q A P
        ∃ (Index : Type) (inst : Fintype Index), let _ := inst
        ∃ (frequency : Index → ∀ j, (Fin q →₀ ℕ) → J j → ℤ) (coeff : Index → ℂ),
          (∀ a j e, e.degree ≤ j.val + 1 → ∀ t, |(frequency a j e t : ℝ)| ≤ Real.exp Q) ∧
          (∑ a, ‖coeff a‖) ≤ Real.exp Q ∧
          ∀ z : CoefficientTorus (K := Fin q) U,
            ‖(f (standardPhysicalJetMap U z) : ℂ) - coefficientTorusFourierSum U frequency coeff z‖ ≤ δ := by
    intro hm₀ hK hRP hσP hcount hI hn hJ hAP hCP hVP δ hδ hδP Q
    obtain ⟨Index, inst, frequency, coeff, _, hfreq, hcoeff, herr⟩ :=
      exists_allocated_coefficient_uniform_fourier B U b hb o S C V hC hV
        hR hσ hσ1 Cinv hCinv hchart hsmall hP hm₀ hK hRP hσP hcount hI hn hJ
        hAP hL hCP hVP hδ hδP
    let _ := inst
    obtain ⟨rows, hrowsbound, happ⟩ := hrows frequency (Real.exp_pos _).le hfreq
    have hbudget := allocatedJetFourierBudget_dominates m q A hP
    refine ⟨Index, inst, (fun a => sitePullbackFrequency standardPhysicalSite (rows a)),
      retainedSiteCoefficient U root dirs frequency coeff, ?_, ?_, ?_⟩
    · intro a j e _ t
      exact (standardSiteFrequency_bound (rows a) (hrowsbound a) j e t).trans hbudget.2.1
    · exact (retainedSiteCoefficient_norm_sum U root dirs frequency coeff).trans
        (hcoeff.trans hbudget.2.2)
    · obtain ⟨a, ha, _, hperiod⟩ := hperiod
      have hdirs : integerScalarLattice (Fin q) (a : ℤ) ≤ dirs.mulVecLin.range :=
        hperiod.trans (integerPeriod_range_le_of_columns (scalarCubeDifferenceMatrix x) dirs Sum.inl
          (fun _ _ => rfl))
      intro z
      exact sampled_density_standard_fourier U root dirs d hd (a : ℤ)
        (by exact_mod_cast ha.ne') hdirs frequency rows coeff f
        (happ coeff (fun z => by rw [norm_sub_rev]; exact herr z)) z
  refine ⟨f, hfc, hfb, hfi, hfm, hflaw, hprojection, ?_⟩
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

