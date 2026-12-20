import Conjectures.Erdos.ProgressionsPort.G0119

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.CubicPairPartitionPrecision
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

theorem exists_cubic_pair_outer_control :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q r : ℝ}
      {W : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p}
      {N : ℕ} [NeZero N] {i j : Fin W.outputDim × Fin W.outputDim} {shift : ℤ}
      {V : NativeSampleCorrelation (fun _ : Fin 3 => 1) 2 q
        Finset.univ (fun z : Fin 3 → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => W.cubicAntisymmetricPair i j (z 1).val (z 2).val (((z 0).val : ℤ) + shift))}
      (R : NativePolynomialOrbitFactors (pi V.cubicPairModels)
        V.cubicPairPolynomial (piFrequency V.cubicPairFrequencies)
        (fun _ : Fin 3 => (N : ℝ)) r), 0 ≤ r →
      R.HasOuterValueControl ((p + q + r + C) ^ C) := by
  obtain ⟨a, _, hcontrol⟩ := exists_native_orbit_outer_control 3 3
  let X : Polynomial ℕ := Polynomial.X
  let B := 4 * (X + 1) + (X + (X + 2) ^ 2 + 3) + 6
  let T := (B + 2) ^ 2 + B + (B + (B ^ 2 + B + 3) ^ 2) + B ^ 2 + 4 + X + 3
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((T + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro p q r W N _ i j shift V R hr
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
  have hBt : cubicPairBudget p q ≤ b := by
    dsimp [cubicPairBudget, b, raisedNiltestBudget]
    gcongr
  have hB0 : 0 ≤ cubicPairBudget p q :=
    (by norm_num : (0 : ℝ) ≤ 6).trans V.cubicPairBudget_six_le
  have hprodmono : productNiltestBudget (cubicPairBudget p q) ≤ productNiltestBudget b := by
    unfold productNiltestBudget productObservableLipBudget
    gcongr
  have htest : productNiltestBudget (cubicPairBudget p q) ≤ t :=
    hprodmono.trans (by dsimp [t]; linarith)
  let D := pi V.cubicPairModels
  have hD : D.GeometryComplexityLE t := by
    apply (pi_geometry V.cubicPairModels hB0
      (by simpa using (show (3 : ℝ) ≤ cubicPairBudget p q from
        (by norm_num : (3 : ℝ) ≤ 6).trans V.cubicPairBudget_six_le))
      (fun k => (V.cubicPairTests_complexity k).1)).mono D
    exact (productNiltestBudget_geometry hB0).trans htest
  have hcost : (t + a) ^ a ≤ (p + q + r + C) ^ C := by
    simpa [X, B, T, t, b, u, raisedNiltestBudget, productNiltestBudget,
      productObservableLipBudget, Polynomial.eval₂_pow] using hbudget u hu
  have hN : ∀ _k : Fin 3, (0 : ℝ) < N := fun _ => Nat.cast_pos.mpr (NeZero.pos N)
  have hout : R.HasOuterValueControl ((t + a) ^ a) :=
    hcontrol (R.mono hrt hN) ht hD hN (by simp)
  exact R.hasOuterValueControl_mono hout hcost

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
  {W : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p} {i j : Fin W.outputDim × Fin W.outputDim} {shift : ℤ}
  {V : NativeSampleCorrelation (fun _ : Fin 3 => 1) 2 q
    Finset.univ (fun z : Fin 3 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.cubicAntisymmetricPair i j (z 1).val (z 2).val (((z 0).val : ℤ) + shift))}
  (R : NativePolynomialOrbitFactors (pi V.cubicPairModels)
    V.cubicPairPolynomial (piFrequency V.cubicPairFrequencies)
    (fun _ : Fin 3 => (N : ℝ)) r)

noncomputable def cubicPairAnchoredVector (y : Fin 3 → ℤ)
    (k : Fin 2) (out : Fin W.outputDim) (x : Fin 3 → ℤ) : ℂ :=
  R.cubicPairFrozenVector k (R.slowValue y) (R.rationalValue y) out x

def HasCubicPairLocalApproximation (b : ℝ) : Prop :=
  ∃ P : ℕ, 0 < P ∧ (P : ℝ) ≤ Real.exp b ∧
    ∀ y : Fin 3 → ℤ, (∀ i, |(y i : ℝ)| ≤ (N : ℝ)) →
      ∀ (k : Fin 2) (out : Fin W.outputDim) (x : Fin 3 → ℤ) (δ : ℝ), 0 ≤ δ →
        (∀ i, |(x i : ℝ)| ≤ (N : ℝ)) → (∀ i, (P : ℤ) ∣ x i - y i) →
        (∀ i, |(x i : ℝ) - (y i : ℝ)| ≤ (N : ℝ) * δ) →
        ‖W.eval out (cubicTrilinearInput (x k.succ) (x k.rev.succ) (x 0 + shift)) -
          R.cubicPairFrozenVector k (R.slowValue y) (R.rationalValue y) out x‖ ≤ Real.exp b * δ

theorem hasCubicPairLocalApproximation_mono {a b : ℝ}
    (h : R.HasCubicPairLocalApproximation a) (hab : a ≤ b) : R.HasCubicPairLocalApproximation b := by
  obtain ⟨P, hP, hPb, hlocal⟩ := h
  refine ⟨P, hP, hPb.trans (Real.exp_le_exp.mpr hab), ?_⟩
  intro y hy k out x δ hδ hx hres hnear
  exact (hlocal y hy k out x δ hδ hx hres hnear).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hab) hδ)

variable [TopologicalSpace (ℝ ⊗[ℚ] V.CubicPairAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] V.CubicPairAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] V.CubicPairAlgebra)]
  [T2Space (ℝ ⊗[ℚ] V.CubicPairAlgebra)]

theorem cubicPairFrozenVector_diagonal (k : Fin 2) (out : Fin W.outputDim) (x : Fin 3 → ℤ) :
    W.eval out (cubicTrilinearInput (x k.succ) (x k.rev.succ) (x 0 + shift)) =
      R.cubicPairFrozenVector k (R.slowValue x) (R.rationalValue x) out x := by
  have hpoly : V.cubicPairPolynomial =
      ⟨⟨(V.cubicPairCoordinateNiltest k out).orbit.log,
        (V.cubicPairCoordinateNiltest k out).orbit.property⟩⟩ := by
    rw [V.cubicPairCoordinateNiltest_orbit]
    exact V.cubicPairPolynomial_eq_test
  calc
    _ = (V.cubicPairCoordinateNiltest k out).eval x :=
      (V.cubicPairCoordinateNiltest_eval k out x).symm
    _ = _ := (R.eval_niltest (V.cubicPairCoordinateNiltest k out) hpoly x).trans
      (V.cubicPairCoordinateNiltest_observable k out _)

theorem cubicPairFrozenVector_error (k : Fin 2) (out : Fin W.outputDim) (x y : Fin 3 → ℤ)
    (hcoset : (QuotientGroup.mk (R.rationalValue x) : (pi V.cubicPairModels).Space) =
      QuotientGroup.mk (R.rationalValue y)) :
    letI := rightMetricSpace
      (hnil := (pi V.cubicPairModels).filtration.realification.lowerCentralSeries_eq_bot)
      ((pi V.cubicPairModels).basis.baseChange ℝ)
    ‖W.eval out (cubicTrilinearInput (x k.succ) (x k.rev.succ) (x 0 + shift)) -
        R.cubicPairFrozenVector k (R.slowValue y) (R.rationalValue y) out x‖ ≤
      Real.exp (productNiltestBudget (cubicPairBudget p q)) *
        dist (R.slowValue x) (R.slowValue y) := by
  let D := pi V.cubicPairModels
  let T := V.cubicPairCoordinateNiltest k out
  let b := D.filtration.adaptedPolynomialRealValueHom
    (fun _ : Fin 3 => 1) (fun i => (x i : ℝ)) R.middle
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  have hright := D.observable_frozen_right_eq T.observable (R.slowValue x) b
    (R.rationalValue x) (R.rationalValue y) hcoset
  have hchange := D.frozen_observable_change_left T.observable T.lipschitz
    (R.slowValue x) (R.slowValue y) b (R.rationalValue y)
  rw [← hright] at hchange
  have hlip : (T.lipBound : ℝ) ≤ Real.exp (productNiltestBudget (cubicPairBudget p q)) := by
    have h := T.observable_budget (V.cubicPairCoordinateNiltest_complexity k out)
    linarith [T.normBound.coe_nonneg]
  have hraw : ‖R.cubicPairFrozenVector k (R.slowValue x) (R.rationalValue x) out x -
      R.cubicPairFrozenVector k (R.slowValue y) (R.rationalValue y) out x‖ ≤
      Real.exp (productNiltestBudget (cubicPairBudget p q)) *
        dist (R.slowValue x) (R.slowValue y) := by
    simpa only [T, V.cubicPairCoordinateNiltest_observable, cubicPairFrozenVector, frozenMiddleValue, b] using
      hchange.trans (mul_le_mul_of_nonneg_right hlip dist_nonneg)
  simpa only [← R.cubicPairFrozenVector_diagonal k out x] using hraw

end Erdos3.NativePolynomialOrbitFactors

namespace Erdos3

open RationalFilteredNilmanifold NilpotentLieBCHGroup
open scoped TensorProduct

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

theorem exists_cubic_pair_local_approximation :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q r : ℝ}
      {W : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p}
      {N : ℕ} [NeZero N] {i j : Fin W.outputDim × Fin W.outputDim} {shift : ℤ}
      {V : NativeSampleCorrelation (fun _ : Fin 3 => 1) 2 q
        Finset.univ (fun z : Fin 3 → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => W.cubicAntisymmetricPair i j (z 1).val (z 2).val (((z 0).val : ℤ) + shift))}
      (R : NativePolynomialOrbitFactors (pi V.cubicPairModels)
        V.cubicPairPolynomial (piFrequency V.cubicPairFrequencies)
        (fun _ : Fin 3 => (N : ℝ)) r), 0 ≤ r →
      R.HasCubicPairLocalApproximation ((p + q + r + C) ^ C) := by
  obtain ⟨a, _, hcontrol⟩ := exists_native_orbit_local_control 3
  let X : Polynomial ℕ := Polynomial.X
  let B := 4 * (X + 1) + (X + (X + 2) ^ 2 + 3) + 6
  let T := (B + 2) ^ 2 + B + (B + (B ^ 2 + B + 3) ^ 2) + B ^ 2 + 4 + X + 3
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (T + (T + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro p q r W N _ i j shift V R hr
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
  have htwo : (Fintype.card (Fin 3) : ℝ) ≤ t := by norm_num; dsimp [t]; linarith
  have hBt : cubicPairBudget p q ≤ b := by
    dsimp [cubicPairBudget, b, raisedNiltestBudget]
    gcongr
  have hB0 : 0 ≤ cubicPairBudget p q :=
    (by norm_num : (0 : ℝ) ≤ 6).trans V.cubicPairBudget_six_le
  have hprodmono : productNiltestBudget (cubicPairBudget p q) ≤ productNiltestBudget b := by
    unfold productNiltestBudget productObservableLipBudget
    gcongr
  have htest : productNiltestBudget (cubicPairBudget p q) ≤ t :=
    hprodmono.trans (by dsimp [t]; linarith)
  have hcost : t + (t + a) ^ a ≤ (p + q + r + C) ^ C := by
    simpa [X, B, T, t, b, u, raisedNiltestBudget, productNiltestBudget,
      productObservableLipBudget, Polynomial.eval₂_pow] using hbudget u hu
  have hlocal : (t + a) ^ a ≤ (p + q + r + C) ^ C :=
    (le_add_of_nonneg_left ht).trans hcost
  let : TopologicalSpace (ℝ ⊗[ℚ] V.CubicPairAlgebra) := moduleTopology ℝ _
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] V.CubicPairAlgebra) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 (pi V.cubicPairModels).basis
  let D := pi V.cubicPairModels
  have hD : D.GeometryComplexityLE t :=
    (V.cubicPairNiltest_complexity).1.mono D htest
  have hN : ∀ _k : Fin 3, (0 : ℝ) < N := fun _ => Nat.cast_pos.mpr (NeZero.pos N)
  obtain ⟨P, hP, hPb, hcosets, hmotion⟩ := hcontrol (R.mono hrt hN) ht hD htwo hN
  refine ⟨P, hP, hPb.trans (Real.exp_le_exp.mpr hlocal), ?_⟩
  intro y hy k out x δ hδ hx hres hnear
  let : MetricSpace (pi V.cubicPairModels).RealGroup :=
    rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
      (D.basis.baseChange ℝ)
  have herror := R.cubicPairFrozenVector_error k out x y (hcosets x y hres).1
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
open scoped TensorProduct

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

namespace NativePolynomialOrbitFactors

variable {p q r : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p} {i j : Fin W.outputDim × Fin W.outputDim} {shift : ℤ}
  {V : NativeSampleCorrelation (fun _ : Fin 3 => 1) 2 q
    Finset.univ (fun z : Fin 3 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.cubicAntisymmetricPair i j (z 1).val (z 2).val (((z 0).val : ℤ) + shift))}
  (R : NativePolynomialOrbitFactors (pi V.cubicPairModels)
    V.cubicPairPolynomial (piFrequency V.cubicPairFrequencies)
    (fun _ : Fin 3 => (N : ℝ)) r)

theorem hasCubicPairFrozenEquivalence_mono {u a b : ℝ}
    (h : R.HasCubicPairFrozenEquivalence u a) (hab : a ≤ b) : R.HasCubicPairFrozenEquivalence u b := by
  intro m hm hmb left right hleft hright
  exact (h m hm hmb left right hleft hright).mono hab

def HasCubicPairFrozenReduction (b : ℝ) : Prop :=
  ∃ u : ℝ, 0 ≤ u ∧ u ≤ b ∧ R.HasOuterValueControl u ∧ R.HasCubicPairFrozenEquivalence u b

theorem hasCubicPairFrozenReduction_mono {a b : ℝ}
    (h : R.HasCubicPairFrozenReduction a) (hab : a ≤ b) : R.HasCubicPairFrozenReduction b := by
  obtain ⟨u, hu, hua, houter, hequiv⟩ := h
  exact ⟨u, hu, hua.trans hab, houter, R.hasCubicPairFrozenEquivalence_mono hequiv hab⟩

theorem cubicPairFrozenEquivalence_at {b : ℝ} (h : R.HasCubicPairFrozenReduction b)
    (x : Fin 3 → ℤ) (hx : ∀ k, |(x k : ℝ)| ≤ (N : ℝ)) :
    NativeIntegerVectorEquivalence 2 b
      (R.cubicPairFrozenVector 0 (R.slowValue x) (R.rationalValue x))
      (R.cubicPairFrozenVector 1 (R.slowValue x) (R.rationalValue x)) := by
  obtain ⟨u, _hu, _hub, ⟨m, hm, hmb, hrat, hslow⟩, hequiv⟩ := h
  exact hequiv m hm hmb (R.slowValue x) (R.rationalValue x) (hslow x hx) (hrat x)

end NativePolynomialOrbitFactors

theorem exists_cubic_pair_frozen_reduction :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q r : ℝ}
      {W : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p}
      {N : ℕ} [NeZero N] {i j : Fin W.outputDim × Fin W.outputDim} {shift : ℤ}
      {V : NativeSampleCorrelation (fun _ : Fin 3 => 1) 2 q
        Finset.univ (fun z : Fin 3 → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => W.cubicAntisymmetricPair i j (z 1).val (z 2).val (((z 0).val : ℤ) + shift))}
      (R : NativePolynomialOrbitFactors (pi V.cubicPairModels)
        V.cubicPairPolynomial (piFrequency V.cubicPairFrequencies)
        (fun _ : Fin 3 => (N : ℝ)) r), 0 ≤ r →
      R.HasCubicPairFrozenReduction ((p + q + r + C) ^ C) := by
  obtain ⟨A, _, houter⟩ := exists_cubic_pair_outer_control
  obtain ⟨B, _, hfrozen⟩ := exists_cubic_pair_frozen_equivalence
  let X : Polynomial ℕ := Polynomial.X
  let U := (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (U + (X + U + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro p q r W N _ i j shift V R hr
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
  let : TopologicalSpace (ℝ ⊗[ℚ] V.CubicPairAlgebra) := moduleTopology ℝ _
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] V.CubicPairAlgebra) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 (pi V.cubicPairModels).basis
  exact ⟨u, hu, huC, houter R hr,
    R.hasCubicPairFrozenEquivalence_mono (hfrozen R hr hu) hBC⟩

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
  {W : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p} {i j : Fin W.outputDim × Fin W.outputDim} {shift : ℤ}
  {V : NativeSampleCorrelation (fun _ : Fin 3 => 1) 2 q
    Finset.univ (fun z : Fin 3 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.cubicAntisymmetricPair i j (z 1).val (z 2).val (((z 0).val : ℤ) + shift))}
  {R : NativePolynomialOrbitFactors (pi V.cubicPairModels)
    V.cubicPairPolynomial (piFrequency V.cubicPairFrequencies)
    (fun _ : Fin 3 => (N : ℝ)) r}
  [TopologicalSpace (ℝ ⊗[ℚ] V.CubicPairAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] V.CubicPairAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] V.CubicPairAlgebra)]
  [T2Space (ℝ ⊗[ℚ] V.CubicPairAlgebra)]
  [TopologicalSpace (ℝ ⊗[ℚ]
    (pi V.cubicPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ]
    (pi V.cubicPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ]
    (pi V.cubicPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra)]
  [T2Space (ℝ ⊗[ℚ]
    (pi V.cubicPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra)]
  {a c : (pi V.cubicPairModels).RealGroup}
  (M : R.FrozenMiddleRealization a c b)

noncomputable def cubicPairMiddleTest (k : Fin 2) (out : Fin W.outputDim) :
    M.model.Niltest (fun _ : Fin 3 => 1) :=
  M.pullTest (V.cubicPairCoordinateNiltest k out) (fun x => by
    rw [V.cubicPairCoordinateNiltest_observable]
    exact W.vertical.norm out _)

theorem cubicPairMiddleTest_eval (k : Fin 2) (out : Fin W.outputDim) (x : Fin 3 → ℤ) :
    (M.cubicPairMiddleTest k out).eval x = R.cubicPairFrozenVector k a c out x := by
  rw [cubicPairMiddleTest, M.pullTest_eval, V.cubicPairCoordinateNiltest_observable]
  rfl

theorem cubicPairMiddleTest_unit (k : Fin 2) (x : M.model.Space) :
    ∑ out, ‖(M.cubicPairMiddleTest k out).observable x‖ ^ 2 = 1 := by
  change ∑ out, ‖(V.cubicPairCoordinateNiltest k out).observable (M.spaceMap x)‖ ^ 2 = 1
  simp only [V.cubicPairCoordinateNiltest_observable]
  exact W.vertical.unit _

theorem cubicPairMiddleTest_complexity (hb : 0 ≤ b) (k : Fin 2) (out : Fin W.outputDim) :
    (M.cubicPairMiddleTest k out).ComplexityLE
      (productNiltestBudget (cubicPairBudget p q) + b + 4) := by
  apply M.pullTest_complexity _ _ _ hb (V.cubicPairCoordinateNiltest_complexity k out)
  have hB : 0 ≤ cubicPairBudget p q :=
    (by norm_num : (0 : ℝ) ≤ 6).trans V.cubicPairBudget_six_le
  unfold productNiltestBudget productObservableLipBudget
  positivity

theorem cubicPairMiddleTest_common_vertical (k : Fin 2) (out : Fin W.outputDim)
    (z : M.model.RealGroup)
    (hz : z ∈ M.model.filtration.realification.subgroup (∑ _ : CubicReplicatedIndex, 1))
    (x : M.model.Space) :
    (M.cubicPairMiddleTest k out).observable (z • x) =
      CircleFourier.character
        ((realifyFunctional W.vertical.frequency
          (realificationLieHom (V.cubicPairProjection 0)
            (realificationLieHom
              ((pi V.cubicPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra).incl
              z.coord)) : ℝ) : CircleFourier.Circle) *
      (M.cubicPairMiddleTest k out).observable x := by
  let D := pi V.cubicPairModels
  let φ := realificationMap (hnil := M.model.filtration.lowerCentralSeries_eq_bot)
    (hM := D.filtration.lowerCentralSeries_eq_bot)
    (D.filtration.gradedRefiltrationSubalgebra R.subalgebra).incl
  have htop : φ z ∈ D.filtration.realification.subgroup (∑ _ : CubicReplicatedIndex, 1) :=
    D.filtration.realGradedRefiltrationLayer_le R.subalgebra _ (M.inclusion_mem_top z hz)
  have heq := R.cubic_pair_top_agreement (φ z).coord (M.inclusion_mem_top z hz)
  change (V.cubicPairCoordinateNiltest k out).observable (M.spaceMap (z • x)) = _
  rw [M.spaceMap_top_smul z hz, V.cubicPairCoordinateNiltest_observable,
    productProjection_smul]
  have hv := W.cubicOriginalComponent_vertical out k.succ k.rev.succ 0 shift
    (productProjectionHom V.cubicPairModels (some k) (φ z))
    (productProjectionHom_mem_layer V.cubicPairModels (some k) _ (φ z) htop)
    (productProjection V.cubicPairModels (some k) (M.spaceMap x))
  change W.vertical.observable out _ = _ at hv
  refine hv.trans ?_
  change CircleFourier.character
      ((realifyFunctional W.vertical.frequency
        (realificationLieHom (V.cubicPairProjection k) (φ z).coord) : ℝ) :
        CircleFourier.Circle) * W.vertical.observable out _ = _
  have hphase : realifyFunctional W.vertical.frequency
      (realificationLieHom (V.cubicPairProjection k) (φ z).coord) =
    realifyFunctional W.vertical.frequency
      (realificationLieHom (V.cubicPairProjection 0) (φ z).coord) := by
    fin_cases k
    · rfl
    · exact heq.symm
  rw [hphase]
  congr 1
  exact (V.cubicPairCoordinateNiltest_observable k out (M.spaceMap x)).symm

end NativePolynomialOrbitFactors.FrozenMiddleRealization

theorem exists_cubic_pair_middle_model :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q r u : ℝ}
      {W : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p}
      {N : ℕ} [NeZero N] {i j : Fin W.outputDim × Fin W.outputDim} {shift : ℤ}
      {V : NativeSampleCorrelation (fun _ : Fin 3 => 1) 2 q
        Finset.univ (fun z : Fin 3 → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => W.cubicAntisymmetricPair i j (z 1).val (z 2).val (((z 0).val : ℤ) + shift))}
      (R : NativePolynomialOrbitFactors (pi V.cubicPairModels)
        V.cubicPairPolynomial (piFrequency V.cubicPairFrequencies)
        (fun _ : Fin 3 => (N : ℝ)) r)
      [TopologicalSpace (ℝ ⊗[ℚ] V.CubicPairAlgebra)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] V.CubicPairAlgebra)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] V.CubicPairAlgebra)]
      [T2Space (ℝ ⊗[ℚ] V.CubicPairAlgebra)]
      [TopologicalSpace (ℝ ⊗[ℚ]
        (pi V.cubicPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ]
        (pi V.cubicPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ]
        (pi V.cubicPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra)]
      [T2Space (ℝ ⊗[ℚ]
        (pi V.cubicPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra)],
      0 ≤ r → 0 ≤ u → R.HasOuterValueControl u → ∀ y : Fin 3 → ℤ,
      (∀ k, |(y k : ℝ)| ≤ (N : ℝ)) →
      ∃ M : R.FrozenMiddleRealization (R.slowValue y) (R.rationalValue y)
          ((p + q + r + u + C) ^ C),
        (∀ k out, (M.cubicPairMiddleTest k out).ComplexityLE ((p + q + r + u + C) ^ C)) ∧
        (∀ k out x, (M.cubicPairMiddleTest k out).eval x = R.cubicPairAnchoredVector y k out x) := by
  obtain ⟨a, _, hmodel⟩ := exists_native_frozen_middle_realization 3
  let X : Polynomial ℕ := Polynomial.X
  let B := 4 * (X + 1) + (X + (X + 2) ^ 2 + 3) + 6
  let T := (B + 2) ^ 2 + B + (B + (B ^ 2 + B + 3) ^ 2) + B ^ 2 + 4 + X + 3
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (T + (T + Polynomial.C a) ^ a + 4)
  refine ⟨C, hC, ?_⟩
  intro p q r u W N _ i j shift V R _ _ _ _ _ _ _ _ hr hu houter y hy
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hq : 0 ≤ q := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  let v := p + q + r + u
  let b := 4 * (v + 1) + raisedNiltestBudget v + 6
  let t := productNiltestBudget b + v + 3
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hpqv : p + q ≤ v := by dsimp [v]; linarith
  have hb : 0 ≤ b := by dsimp [b, raisedNiltestBudget]; positivity
  have hprod : 0 ≤ productNiltestBudget b := by
    unfold productNiltestBudget productObservableLipBudget
    positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hrt : r ≤ t := by dsimp [t, v]; linarith
  have hut : u ≤ t := by dsimp [t, v]; linarith
  have hBt : cubicPairBudget p q ≤ b := by
    dsimp [cubicPairBudget, b, raisedNiltestBudget]
    gcongr
  have hB0 : 0 ≤ cubicPairBudget p q :=
    (by norm_num : (0 : ℝ) ≤ 6).trans V.cubicPairBudget_six_le
  have hprodmono : productNiltestBudget (cubicPairBudget p q) ≤ productNiltestBudget b := by
    unfold productNiltestBudget productObservableLipBudget
    gcongr
  have htest : productNiltestBudget (cubicPairBudget p q) ≤ t :=
    hprodmono.trans (by dsimp [t]; linarith)
  have hsum : t + (t + a) ^ a + 4 ≤ (p + q + r + u + C) ^ C := by
    simpa [X, B, T, t, b, v, raisedNiltestBudget, productNiltestBudget,
      productObservableLipBudget, Polynomial.eval₂_pow] using hbudget v hv
  have hcost : (t + a) ^ a ≤ (p + q + r + u + C) ^ C := by linarith
  have hN : ∀ _k : Fin 3, (0 : ℝ) < N := fun _ => Nat.cast_pos.mpr (NeZero.pos N)
  obtain ⟨m, hm, hmb, hrat, hslow⟩ := houter
  obtain ⟨M⟩ := @hmodel V.CubicPairAlgebra (Fin 3) _ _ _ _ _ _ _
    (pi V.cubicPairModels) _ _ _ t (R.mono hrt hN)
    (inferInstanceAs (TopologicalSpace (ℝ ⊗[ℚ]
      (pi V.cubicPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra)))
    (inferInstanceAs (IsTopologicalAddGroup (ℝ ⊗[ℚ]
      (pi V.cubicPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra)))
    (inferInstanceAs (ContinuousSMul ℝ (ℝ ⊗[ℚ]
      (pi V.cubicPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra)))
    (inferInstanceAs (T2Space (ℝ ⊗[ℚ]
      (pi V.cubicPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra))) ht
    (V.cubicPairNiltest_complexity.mono htest).1
    m hm (hmb.trans (Real.exp_le_exp.mpr hut)) (R.slowValue y) (R.rationalValue y)
    (fun k => (hslow y hy k).trans (Real.exp_le_exp.mpr hut)) (hrat y)
  rcases M with ⟨D', hD'F, hD', hinc, orbit, hzero, heval, f, hf, K, hK, hLip⟩
  let M' : R.FrozenMiddleRealization (R.slowValue y) (R.rationalValue y) ((t + a) ^ a) :=
    ⟨D', hD'F, hD', hinc, orbit, hzero, heval, f, hf, K, hK, hLip⟩
  refine ⟨M'.mono hcost, ?_, ?_⟩
  · intro k out
    exact (M'.cubicPairMiddleTest_complexity (by positivity) k out).mono
      ((by linarith : productNiltestBudget (cubicPairBudget p q) + (t + a) ^ a + 4 ≤
        t + (t + a) ^ a + 4).trans hsum)
  · intro k out x
    exact (M'.mono hcost).cubicPairMiddleTest_eval k out x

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

theorem norm_sub_positive_sum_le_weighted {I : Type*} [Fintype I]
    (w : I → ℝ) (c : I → ℂ) (t : ℂ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    ‖t - ∑ i, (w i : ℂ) * c i‖ ≤ ∑ i, w i * ‖t - c i‖ := by
  have hsumC : (∑ i, (w i : ℂ)) = 1 := by exact_mod_cast hsum
  have hid : t - ∑ i, (w i : ℂ) * c i = ∑ i, (w i : ℂ) * (t - c i) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsumC, one_mul]
  rw [hid]
  apply (norm_sum_le _ _).trans_eq
  apply Finset.sum_congr rfl
  intro i _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i)]

theorem weighted_partition_mean_error {I X : Type*}
    [Fintype I] [Fintype X] [Nonempty X]
    (E : Finset X) (w : I → X → ℝ) (c : I → X → ℂ) (T : X → ℂ)
    {ε : ℝ} (hε : 0 ≤ ε) (hw : ∀ i x, 0 ≤ w i x)
    (hsum : ∀ x, ∑ i, w i x = 1) (hc : ∀ i x, ‖c i x‖ ≤ 1)
    (hT : ∀ x, ‖T x‖ ≤ 1)
    (hgood : ∀ i x, x ∉ E → 0 < w i x → ‖T x - c i x‖ ≤ ε) :
    (𝔼 x, ∑ i, w i x * ‖T x - c i x‖) ≤ ε + 2 * (E.card : ℝ) / Fintype.card X := by
  have hn (x : X) : 0 ≤ ∑ i, w i x * ‖T x - c i x‖ :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i x) (norm_nonneg _))
  have hb (x : X) (d : ℝ) (h : ∀ i, 0 < w i x → ‖T x - c i x‖ ≤ d) :
      (∑ i, w i x * ‖T x - c i x‖) ≤ d := by
    calc
      _ ≤ ∑ i, w i x * d := by
        apply Finset.sum_le_sum
        intro i _
        rcases (hw i x).eq_or_lt with hi | hi
        · rw [← hi, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (h i hi) (hw i x)
      _ = d := by rw [← Finset.sum_mul, hsum, one_mul]
  have ha (x : X) : |∑ i, w i x * ‖T x - c i x‖| = ∑ i, w i x * ‖T x - c i x‖ :=
    abs_of_nonneg (hn x)
  have herr := expect_abs_le_of_exceptional_set E
    (fun x => ∑ i, w i x * ‖T x - c i x‖) hε
    (fun x => by
      rw [ha]
      exact hb x 2 (fun i _ => (norm_sub_le _ _).trans (by linarith [hT x, hc i x])))
    (fun x hx => by rw [ha]; exact hb x ε (fun i hi => hgood i x hx hi))
  simpa only [ha] using herr

namespace NativePolynomialOrbitFactors

variable {p q r : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p} {i j : Fin W.outputDim × Fin W.outputDim} {shift : ℤ}
  {V : NativeSampleCorrelation (fun _ : Fin 3 => 1) 2 q
    Finset.univ (fun z : Fin 3 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.cubicAntisymmetricPair i j (z 1).val (z 2).val (((z 0).val : ℤ) + shift))}
  (R : NativePolynomialOrbitFactors (pi V.cubicPairModels)
    V.cubicPairPolynomial (piFrequency V.cubicPairFrequencies)
    (fun _ : Fin 3 => (N : ℝ)) r)

theorem cubicPairAnchoredVector_norm (y : Fin 3 → ℤ) (k : Fin 2)
    (out : Fin W.outputDim) (x : Fin 3 → ℤ) : ‖R.cubicPairAnchoredVector y k out x‖ ≤ 1 :=
  W.vertical.norm out _

theorem select_cubic_pair_local_partition {b c : ℝ}
    (hlocal : R.HasCubicPairLocalApproximation b) (hred : R.HasCubicPairFrozenReduction c) :
    ∃ P : ℕ, 0 < P ∧ (P : ℝ) ≤ Real.exp b ∧
      ∀ {I : Type*} [Fintype I] (B : Finset (ZMod N))
        (A : I → (Fin 3 → ZMod N) → ℝ) {ρ : ℝ}, 0 ≤ ρ →
        (∀ j x, 0 ≤ A j x) → (∀ x, ∑ j, A j x = 1) →
        (∀ j x y, (∀ i, x i ∉ B) → (∀ i, y i ∉ B) → 0 < A j x → 0 < A j y →
          (∀ i, (P : ℤ) ∣ ((x i).val : ℤ) - (y i).val) ∧
          (∀ i, |((x i).val : ℝ) - (y i).val| ≤ (N : ℝ) * ρ)) →
        ∃ y : I → (Fin 3 → ZMod N),
          (∀ j, NativeIntegerVectorEquivalence 2 c
            (R.cubicPairAnchoredVector (fun i => ((y j i).val : ℤ)) 0)
            (R.cubicPairAnchoredVector (fun i => ((y j i).val : ℤ)) 1)) ∧
          ∀ (k : Fin 2) (out : Fin W.outputDim),
            (𝔼 x : Fin 3 → ZMod N,
              ∑ j, A j x * ‖W.eval out
                (cubicTrilinearInput ((x k.succ).val : ℤ) ((x k.rev.succ).val : ℤ) (((x 0).val : ℤ) + shift)) -
                  R.cubicPairAnchoredVector (fun i => ((y j i).val : ℤ)) k out
                    (fun i => ((x i).val : ℤ))‖) ≤
              Real.exp b * ρ + 6 * B.card / N := by
  classical
  obtain ⟨P, hP, hPb, hmodel⟩ := hlocal
  refine ⟨P, hP, hPb, ?_⟩
  intro I _ B A ρ hρ hA hsum hcells
  let v := fun (x : Fin 3 → ZMod N) (i : Fin 3) => ((x i).val : ℤ)
  have hv (x : Fin 3 → ZMod N) (i : Fin 3) : |(v x i : ℝ)| ≤ (N : ℝ) := by
    simp only [v, Int.cast_natCast]
    rw [abs_of_nonneg (Nat.cast_nonneg ((x i).val))]
    exact Nat.cast_le.mpr (x i).val_lt.le
  have hchoose (j : I) : ∃ y : Fin 3 → ZMod N,
      ∀ x, (∀ i, x i ∉ B) → 0 < A j x → (∀ i, y i ∉ B) ∧ 0 < A j y := by
    by_cases h : ∃ y, (∀ i, y i ∉ B) ∧ 0 < A j y
    · obtain ⟨y, hy⟩ := h
      exact ⟨y, fun _ _ _ => hy⟩
    · exact ⟨0, fun x hx hAx => False.elim (h ⟨x, hx, hAx⟩)⟩
  choose y hy using hchoose
  refine ⟨y, fun j => R.cubicPairFrozenEquivalence_at hred (v (y j)) (hv (y j)), ?_⟩
  intro k out
  let F := fun x : Fin 3 → ZMod N => W.eval out (cubicTrilinearInput (v x k.succ) (v x k.rev.succ) (v x 0 + shift))
  let G := fun j (x : Fin 3 → ZMod N) => R.cubicPairAnchoredVector (v (y j)) k out (v x)
  let E := coordinateExceptional (ι := Fin 3) B
  have hpoint (j : I) (x : Fin 3 → ZMod N) (hx : x ∉ E) (hAx : 0 < A j x) :
      ‖F x - G j x‖ ≤ Real.exp b * ρ := by
    have hx' := (not_mem_coordinateExceptional B x).mp hx
    obtain ⟨hy', hAy⟩ := hy j x hx' hAx
    obtain ⟨hres, hnear⟩ := hcells j x (y j) hx' hy' hAx hAy
    exact hmodel (v (y j)) (hv (y j)) k out (v x) ρ hρ (hv x) hres
      (by simpa only [v, Int.cast_natCast] using hnear)
  have herr := weighted_partition_mean_error E A G F
    (mul_nonneg (Real.exp_nonneg b) hρ) hA hsum
    (fun j x => R.cubicPairAnchoredVector_norm _ _ _ _)
    (fun x => W.norm_eval out _) (fun j x hx hAx => hpoint j x hx hAx)
  have hdensity : (E.card : ℝ) / Fintype.card (Fin 3 → ZMod N) ≤ 3 * (B.card : ℝ) / N := by
    simpa only [Fintype.card_fin, ZMod.card, Nat.cast_ofNat] using
      coordinateExceptional_density_le (ι := Fin 3) B
  have herr' : (𝔼 x : Fin 3 → ZMod N, ∑ j, A j x * ‖F x - G j x‖) ≤
      Real.exp b * ρ + 2 * ((E.card : ℝ) / Fintype.card (Fin 3 → ZMod N)) := by
    simpa only [mul_div_assoc] using herr
  apply herr'.trans
  calc
    _ ≤ Real.exp b * ρ + 2 * (3 * (B.card : ℝ) / N) := by gcongr
    _ = _ := by ring

end NativePolynomialOrbitFactors

theorem exists_cubic_pair_local_partition (a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q r b c t : ℝ}
      {W : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p}
      {N : ℕ} [NeZero N] {i j : Fin W.outputDim × Fin W.outputDim} {shift : ℤ}
      {V : NativeSampleCorrelation (fun _ : Fin 3 => 1) 2 q
        Finset.univ (fun z : Fin 3 → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => W.cubicAntisymmetricPair i j (z 1).val (z 2).val (((z 0).val : ℤ) + shift))}
      (R : NativePolynomialOrbitFactors (pi V.cubicPairModels)
        V.cubicPairPolynomial (piFrequency V.cubicPairFrequencies)
        (fun _ : Fin 3 => (N : ℝ)) r),
      R.HasCubicPairLocalApproximation b → R.HasCubicPairFrozenReduction c →
      0 ≤ t → b ≤ t → c ≤ t → ∀ {ρ : ℝ}, 0 < ρ → 1 / ρ ≤ Real.exp ((t + 2) ^ a) →
      ∃ P : ℕ, ∃ hP : 0 < P,
        letI : NeZero P := ⟨hP.ne'⟩
        (P : ℝ) ≤ Real.exp ((t + C) ^ C) ∧
        ∃ n : ℕ, 0 < n ∧
          (Fintype.card (Fin 3 → Fin n × ZMod P) : ℝ) ≤ Real.exp ((t + C) ^ C) ∧
          ∃ A : (Fin n × ZMod P) → ZMod N → ℝ,
            (∀ j, PositiveCyclicNiltest.{0} 1 N ((t + C) ^ C) (A j)) ∧
            (∀ x, ∑ j, A j x = 1) ∧
            ∃ y : (Fin 3 → Fin n × ZMod P) → (Fin 3 → ZMod N),
              (∀ j, NativeIntegerVectorEquivalence 2 ((t + C) ^ C)
                (R.cubicPairAnchoredVector (fun i => ((y j i).val : ℤ)) 0)
                (R.cubicPairAnchoredVector (fun i => ((y j i).val : ℤ)) 1)) ∧
              ∀ (k : Fin 2) (out : Fin W.outputDim),
                (𝔼 x : Fin 3 → ZMod N,
                  ∑ j, (∏ i, A (j i) (x i) : ℝ) * ‖W.eval out
                    (cubicTrilinearInput ((x k.succ).val : ℤ) ((x k.rev.succ).val : ℤ) (((x 0).val : ℤ) + shift)) -
                      R.cubicPairAnchoredVector (fun i => ((y j i).val : ℤ)) k out
                        (fun i => ((x i).val : ℤ))‖) ≤
                  Real.exp (t + 60) * (ρ + 1 / N) := by
  obtain ⟨B, _, hpartition⟩ := exists_interval_residue_partition a
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (X + 60 + 3 * (X + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro p q r b c t W N _ i j shift V R hlocal hred ht hbt hct ρ hρ hprec
  obtain ⟨P, hP, hPb, hselect⟩ := R.select_cubic_pair_local_partition hlocal hred
  let : NeZero P := ⟨hP.ne'⟩
  have hPt : (P : ℝ) ≤ Real.exp t := hPb.trans (Real.exp_le_exp.mpr hbt)
  obtain ⟨n, hn, hcard, A, hA, hsum, hdiam⟩ := hpartition N P ht hPt hρ hprec
  have htotal : t + 60 + 3 * (t + B) ^ B ≤ (t + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget t ht
  have hpow : 0 ≤ (t + B) ^ B := by positivity
  have htC : t ≤ (t + C) ^ C := by linarith
  have hcost : (t + B) ^ B ≤ (t + C) ^ C := by linarith
  have hthree : 3 * (t + B) ^ B ≤ (t + C) ^ C := by linarith
  let w := productPartitionWeight (fun _ : Fin 3 => A)
  let E := cyclicWrapExceptional (0 : ZMod N) ρ
  have hnonneg : ∀ i j x, 0 ≤ (fun _ : Fin 3 => A) i j x :=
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
      _ ≤ (Real.exp ((t + B) ^ B)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 3
      _ = Real.exp (3 * (t + B) ^ B) := (Real.exp_nat_mul _ 3).symm
      _ ≤ _ := Real.exp_le_exp.mpr hthree
  · intro k out
    have hE := cyclicWrapExceptional_density_le (0 : ZMod N) hρ.le
    have hN : 0 ≤ (1 : ℝ) / N := one_div_nonneg.mpr (Nat.cast_nonneg N)
    have h60 : (60 : ℝ) ≤ Real.exp 60 := by linarith [Real.add_one_le_exp (60 : ℝ)]
    apply (herr k out).trans
    calc
      _ = Real.exp b * ρ + 6 * ((E.card : ℝ) / N) := by ring
      _ ≤ Real.exp t * ρ + 6 * (6 * ρ + 3 / N) := by gcongr
      _ ≤ Real.exp t * ρ + 6 * Real.exp t * (6 * ρ + 3 / N) := by
        gcongr
        nlinarith [Real.one_le_exp ht]
      _ = Real.exp t * (37 * ρ + 18 * (1 / N)) := by ring
      _ ≤ Real.exp t * (60 * (ρ + 1 / N)) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg t)
      _ = 60 * Real.exp t * (ρ + 1 / N) := by ring
      _ ≤ Real.exp 60 * Real.exp t * (ρ + 1 / N) := by gcongr
      _ = Real.exp (t + 60) * (ρ + 1 / N) := by rw [← Real.exp_add, add_comm 60 t]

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
  {W : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p} {i j : Fin W.outputDim × Fin W.outputDim} {shift : ℤ}
  {V : NativeSampleCorrelation (fun _ : Fin 3 => 1) 2 q
    Finset.univ (fun z : Fin 3 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.cubicAntisymmetricPair i j (z 1).val (z 2).val (((z 0).val : ℤ) + shift))}

structure NativeCubicPairPartition
    (R : NativePolynomialOrbitFactors (pi V.cubicPairModels)
      V.cubicPairPolynomial (piFrequency V.cubicPairFrequencies)
      (fun _ : Fin 3 => (N : ℝ)) r) (b ε : ℝ) where
  I : Type
  [finite : Fintype I]
  card_bound : (Fintype.card (Fin 3 → I) : ℝ) ≤ Real.exp b
  weight : I → ZMod N → ℝ
  positive : ∀ j, PositiveCyclicNiltest.{0} 1 N b (weight j)
  total : ∀ x, ∑ j, weight j x = 1
  anchor : (Fin 3 → I) → (Fin 3 → ZMod N)
  equivalence : ∀ j, NativeIntegerVectorEquivalence 2 b
    (R.cubicPairAnchoredVector (fun k => ((anchor j k).val : ℤ)) 0)
    (R.cubicPairAnchoredVector (fun k => ((anchor j k).val : ℤ)) 1)
  weighted_approximation : ∀ (k : Fin 2) (out : Fin W.outputDim),
    (𝔼 x : Fin 3 → ZMod N,
      ∑ j, (∏ l, weight (j l) (x l) : ℝ) * ‖W.eval out
        (cubicTrilinearInput ((x k.succ).val : ℤ) ((x k.rev.succ).val : ℤ) (((x 0).val : ℤ) + shift)) -
          R.cubicPairAnchoredVector (fun l => ((anchor j l).val : ℤ)) k out
            (fun l => ((x l).val : ℤ))‖) ≤ ε

attribute [local instance] NativeCubicPairPartition.finite

noncomputable def NativeCubicPairPartition.mono
    {R : NativePolynomialOrbitFactors (pi V.cubicPairModels)
      V.cubicPairPolynomial (piFrequency V.cubicPairFrequencies)
      (fun _ : Fin 3 => (N : ℝ)) r} {a b ε δ : ℝ}
    (P : NativeCubicPairPartition R a ε) (hab : a ≤ b) (hεδ : ε ≤ δ) : NativeCubicPairPartition R b δ :=
  { P with
    card_bound := P.card_bound.trans (Real.exp_le_exp.mpr hab)
    positive := fun j => (P.positive j).mono le_rfl hab
    equivalence := fun j => (P.equivalence j).mono hab
    weighted_approximation := fun k out => (P.weighted_approximation k out).trans hεδ }

end Data

theorem exists_cubic_pair_precise_partition :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q r b c t e : ℝ}
      {W : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p}
      {N : ℕ} [NeZero N] {i j : Fin W.outputDim × Fin W.outputDim} {shift : ℤ}
      {V : NativeSampleCorrelation (fun _ : Fin 3 => 1) 2 q
        Finset.univ (fun z : Fin 3 → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => W.cubicAntisymmetricPair i j (z 1).val (z 2).val (((z 0).val : ℤ) + shift))}
      (R : NativePolynomialOrbitFactors (pi V.cubicPairModels)
        V.cubicPairPolynomial (piFrequency V.cubicPairFrequencies)
        (fun _ : Fin 3 => (N : ℝ)) r),
      R.HasCubicPairLocalApproximation b → R.HasCubicPairFrozenReduction c →
      0 ≤ t → 0 ≤ e → b ≤ t → c ≤ t → Real.exp ((t + e + C) ^ C) ≤ (N : ℝ) →
      Nonempty (NativeCubicPairPartition R ((t + e + C) ^ C) (Real.exp (-e))) := by
  obtain ⟨A, _, hpartition⟩ := exists_cubic_pair_local_partition 2
  let X : Polynomial ℕ := Polynomial.X
  let T := X + 100
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((T + Polynomial.C A) ^ A + 2 * T)
  refine ⟨C, hC, ?_⟩
  intro p q r b c t e W N _ i j shift V R hlocal hred ht he hbt hct hN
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
  have herror : Real.exp (u + 60) * (ρ + 1 / N) ≤ Real.exp (-e) := by
    calc
      _ ≤ Real.exp (u + 60) * (2 * ρ) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
      _ = 2 * Real.exp (60 - u) := by
        dsimp [ρ]
        rw [← mul_assoc, mul_comm (Real.exp (u + 60)) 2, mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ 2 * (Real.exp (-e) / 2) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply (Real.exp_le_exp.mpr (show 60 - u ≤ -e - 1 by dsimp [u]; linarith)).trans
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
    weighted_approximation := fun k out => (herr k out).trans herror }⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.MixedPairPartitionPrecision
noncomputable section
namespace OAI

section

namespace Erdos3.NativePolynomialOrbitFactors

open RationalFilteredNilmanifold NilpotentLieBCHGroup
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

variable {n m : ℕ} {p q r : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p} {i j : Fin (W.tensorPower m).outputDim}
  {V : NativeSampleCorrelation (fun _ : Fin (n + 2) => 1) (n + 1) q
    Finset.univ (fun z : Fin (n + 2) → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => (W.tensorPower m).mixedAntisymmetric i j (fun k => ((z k).val : ℤ)))}
  (R : NativePolynomialOrbitFactors (pi V.mixedPairModels)
    V.mixedPairPolynomial (piFrequency V.mixedPairFrequencies)
    (fun _ : Fin (n + 2) => (N : ℝ)) r)

noncomputable def mixedPairAnchoredVector (y : Fin (n + 2) → ℤ)
    (k : Fin 2) (out : Fin W.outputDim) (x : Fin (n + 2) → ℤ) : ℂ :=
  R.mixedPairFrozenVector k (R.slowValue y) (R.rationalValue y) out x

def HasMixedPairLocalApproximation (b : ℝ) : Prop :=
  ∃ P : ℕ, 0 < P ∧ (P : ℝ) ≤ Real.exp b ∧
    ∀ y : Fin (n + 2) → ℤ, (∀ i, |(y i : ℝ)| ≤ (N : ℝ)) →
      ∀ (k : Fin 2) (out : Fin W.outputDim) (x : Fin (n + 2) → ℤ) (δ : ℝ), 0 ≤ δ →
        (∀ i, |(x i : ℝ)| ≤ (N : ℝ)) → (∀ i, (P : ℤ) ∣ x i - y i) →
        (∀ i, |(x i : ℝ) - (y i : ℝ)| ≤ (N : ℝ) * δ) →
        ‖W.eval out (mixedSlotInput (x (![0, 1] k)) (x (![1, 0] k)) (fun j => x j.succ.succ)) -
          R.mixedPairFrozenVector k (R.slowValue y) (R.rationalValue y) out x‖ ≤ Real.exp b * δ

theorem hasMixedPairLocalApproximation_mono {a b : ℝ}
    (h : R.HasMixedPairLocalApproximation a) (hab : a ≤ b) : R.HasMixedPairLocalApproximation b := by
  obtain ⟨P, hP, hPb, hlocal⟩ := h
  refine ⟨P, hP, hPb.trans (Real.exp_le_exp.mpr hab), ?_⟩
  intro y hy k out x δ hδ hx hres hnear
  exact (hlocal y hy k out x δ hδ hx hres hnear).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hab) hδ)

variable [TopologicalSpace (ℝ ⊗[ℚ] V.MixedPairAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] V.MixedPairAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] V.MixedPairAlgebra)]
  [T2Space (ℝ ⊗[ℚ] V.MixedPairAlgebra)]

theorem mixedPairFrozenVector_diagonal (k : Fin 2) (out : Fin W.outputDim) (x : Fin (n + 2) → ℤ) :
    W.eval out (mixedSlotInput (x (![0, 1] k)) (x (![1, 0] k)) (fun j => x j.succ.succ)) =
      R.mixedPairFrozenVector k (R.slowValue x) (R.rationalValue x) out x := by
  have hpoly : V.mixedPairPolynomial =
      ⟨⟨(V.mixedPairCoordinateNiltest k out).orbit.log,
        (V.mixedPairCoordinateNiltest k out).orbit.property⟩⟩ := by
    rw [V.mixedPairCoordinateNiltest_orbit]
    exact V.mixedPairPolynomial_eq_test
  calc
    _ = (V.mixedPairCoordinateNiltest k out).eval x :=
      (V.mixedPairCoordinateNiltest_eval k out x).symm
    _ = _ := (R.eval_niltest (V.mixedPairCoordinateNiltest k out) hpoly x).trans
      (V.mixedPairCoordinateNiltest_observable k out _)

theorem mixedPairFrozenVector_error (k : Fin 2) (out : Fin W.outputDim) (x y : Fin (n + 2) → ℤ)
    (hcoset : (QuotientGroup.mk (R.rationalValue x) : (pi V.mixedPairModels).Space) =
      QuotientGroup.mk (R.rationalValue y)) :
    letI := rightMetricSpace
      (hnil := (pi V.mixedPairModels).filtration.realification.lowerCentralSeries_eq_bot)
      ((pi V.mixedPairModels).basis.baseChange ℝ)
    ‖W.eval out (mixedSlotInput (x (![0, 1] k)) (x (![1, 0] k)) (fun j => x j.succ.succ)) -
        R.mixedPairFrozenVector k (R.slowValue y) (R.rationalValue y) out x‖ ≤
      Real.exp (productNiltestBudget (mixedPairBudget (tensorPowerBudget m p) q)) *
        dist (R.slowValue x) (R.slowValue y) := by
  let D := pi V.mixedPairModels
  let T := V.mixedPairCoordinateNiltest k out
  let b := D.filtration.adaptedPolynomialRealValueHom
    (fun _ : Fin (n + 2) => 1) (fun i => (x i : ℝ)) R.middle
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  have hright := D.observable_frozen_right_eq T.observable (R.slowValue x) b
    (R.rationalValue x) (R.rationalValue y) hcoset
  have hchange := D.frozen_observable_change_left T.observable T.lipschitz
    (R.slowValue x) (R.slowValue y) b (R.rationalValue y)
  rw [← hright] at hchange
  have hlip : (T.lipBound : ℝ) ≤ Real.exp (productNiltestBudget (mixedPairBudget (tensorPowerBudget m p) q)) := by
    have h := T.observable_budget (V.mixedPairCoordinateNiltest_complexity k out)
    linarith [T.normBound.coe_nonneg]
  have hraw : ‖R.mixedPairFrozenVector k (R.slowValue x) (R.rationalValue x) out x -
      R.mixedPairFrozenVector k (R.slowValue y) (R.rationalValue y) out x‖ ≤
      Real.exp (productNiltestBudget (mixedPairBudget (tensorPowerBudget m p) q)) *
        dist (R.slowValue x) (R.slowValue y) := by
    simpa only [T, V.mixedPairCoordinateNiltest_observable, mixedPairFrozenVector, frozenMiddleValue, b] using
      hchange.trans (mul_le_mul_of_nonneg_right hlip dist_nonneg)
  simpa only [← R.mixedPairFrozenVector_diagonal k out x] using hraw

end Erdos3.NativePolynomialOrbitFactors

namespace Erdos3

open RationalFilteredNilmanifold NilpotentLieBCHGroup
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

theorem exists_mixed_pair_local_approximation (n : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q r : ℝ} {m : ℕ}
      {W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p}
      {N : ℕ} [NeZero N] {i j : Fin (W.tensorPower m).outputDim}
      {V : NativeSampleCorrelation (fun _ : Fin (n + 2) => 1) (n + 1) q
        Finset.univ (fun z : Fin (n + 2) → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => (W.tensorPower m).mixedAntisymmetric i j (fun k => ((z k).val : ℤ)))}
      (R : NativePolynomialOrbitFactors (pi V.mixedPairModels)
        V.mixedPairPolynomial (piFrequency V.mixedPairFrequencies)
        (fun _ : Fin (n + 2) => (N : ℝ)) r), 0 ≤ r →
      R.HasMixedPairLocalApproximation ((tensorPowerBudget m p + q + r + C) ^ C) := by
  obtain ⟨a, _, hcontrol⟩ := exists_native_orbit_local_control
    (∑ _ : MixedReplicatedIndex (n + 1), 1)
  let X : Polynomial ℕ := Polynomial.X
  let B := 4 * (X + 1) + (X + (X + 2) ^ 2 + 3) + 6
  let T := (B + 2) ^ 2 + B + (B + (B ^ 2 + B + 3) ^ 2) + B ^ 2 + 4 + X + Polynomial.C (n + 2)
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (T + (T + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro p q r m W N _ i j V R hr
  have hW : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hp : 0 ≤ tensorPowerBudget m p := hW.trans (tensorPowerBudget_bounds m hW).1
  have hq : 0 ≤ q := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  let u := tensorPowerBudget m p + q + r
  let b := 4 * (u + 1) + raisedNiltestBudget u + 6
  let t := productNiltestBudget b + u + ((n + 2 : ℕ) : ℝ)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hpqu : tensorPowerBudget m p + q ≤ u := le_add_of_nonneg_right hr
  have hb : 0 ≤ b := by dsimp [b, raisedNiltestBudget]; positivity
  have hprod : 0 ≤ productNiltestBudget b := by
    unfold productNiltestBudget productObservableLipBudget
    positivity
  have hdim : (0 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hrt : r ≤ t := by dsimp [t, u]; linarith
  have htwo : (Fintype.card (Fin (n + 2)) : ℝ) ≤ t := by
    simp only [Fintype.card_fin]
    dsimp [t]
    linarith
  have hBt : mixedPairBudget (tensorPowerBudget m p) q ≤ b := by
    dsimp [mixedPairBudget, b, raisedNiltestBudget]
    gcongr
  have hB0 : 0 ≤ mixedPairBudget (tensorPowerBudget m p) q :=
    (by norm_num : (0 : ℝ) ≤ 6).trans V.mixedPairBudget_six_le
  have hprodmono : productNiltestBudget (mixedPairBudget (tensorPowerBudget m p) q) ≤ productNiltestBudget b :=
    productNiltestBudget_mono hB0 hBt
  have htest : productNiltestBudget (mixedPairBudget (tensorPowerBudget m p) q) ≤ t :=
    hprodmono.trans (by dsimp [t]; linarith)
  have hcost : t + (t + a) ^ a ≤ (tensorPowerBudget m p + q + r + C) ^ C := by
    simpa [X, B, T, t, b, u, raisedNiltestBudget, productNiltestBudget,
      productObservableLipBudget, Polynomial.eval₂_pow] using hbudget u hu
  have hlocal : (t + a) ^ a ≤ (tensorPowerBudget m p + q + r + C) ^ C :=
    (le_add_of_nonneg_left ht).trans hcost
  let : TopologicalSpace (ℝ ⊗[ℚ] V.MixedPairAlgebra) := moduleTopology ℝ _
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] V.MixedPairAlgebra) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 (pi V.mixedPairModels).basis
  let D := pi V.mixedPairModels
  have hD : D.GeometryComplexityLE t :=
    (V.mixedPairNiltest_complexity).1.mono D htest
  have hN : ∀ _k : Fin (n + 2), (0 : ℝ) < N := fun _ => Nat.cast_pos.mpr (NeZero.pos N)
  obtain ⟨P, hP, hPb, hcosets, hmotion⟩ := hcontrol (R.mono hrt hN) ht hD htwo hN
  refine ⟨P, hP, hPb.trans (Real.exp_le_exp.mpr hlocal), ?_⟩
  intro y hy k out x δ hδ hx hres hnear
  let : MetricSpace (pi V.mixedPairModels).RealGroup :=
    rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
      (D.basis.baseChange ℝ)
  have herror := R.mixedPairFrozenVector_error k out x y (hcosets x y hres).1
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
open scoped TensorProduct

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

namespace NativePolynomialOrbitFactors

variable {n m : ℕ} {p q r : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p} {i j : Fin (W.tensorPower m).outputDim}
  {V : NativeSampleCorrelation (fun _ : Fin (n + 2) => 1) (n + 1) q
    Finset.univ (fun z : Fin (n + 2) → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => (W.tensorPower m).mixedAntisymmetric i j (fun k => ((z k).val : ℤ)))}
  (R : NativePolynomialOrbitFactors (pi V.mixedPairModels)
    V.mixedPairPolynomial (piFrequency V.mixedPairFrequencies)
    (fun _ : Fin (n + 2) => (N : ℝ)) r)

theorem hasMixedPairFrozenEquivalence_mono {u a b : ℝ}
    (h : R.HasMixedPairFrozenEquivalence u a) (hab : a ≤ b) : R.HasMixedPairFrozenEquivalence u b := by
  intro den hm hmb left right hleft hright
  exact (h den hm hmb left right hleft hright).mono hab

def HasMixedPairFrozenReduction (b : ℝ) : Prop :=
  ∃ u : ℝ, 0 ≤ u ∧ u ≤ b ∧ R.HasOuterValueControl u ∧ R.HasMixedPairFrozenEquivalence u b

theorem hasMixedPairFrozenReduction_mono {a b : ℝ}
    (h : R.HasMixedPairFrozenReduction a) (hab : a ≤ b) : R.HasMixedPairFrozenReduction b := by
  obtain ⟨u, hu, hua, houter, hequiv⟩ := h
  exact ⟨u, hu, hua.trans hab, houter, R.hasMixedPairFrozenEquivalence_mono hequiv hab⟩

theorem mixedPairFrozenEquivalence_at {b : ℝ} (h : R.HasMixedPairFrozenReduction b)
    (x : Fin (n + 2) → ℤ) (hx : ∀ k, |(x k : ℝ)| ≤ (N : ℝ)) :
    NativeIntegerVectorEquivalence (n + 1) b
      (R.mixedPairFrozenVector 0 (R.slowValue x) (R.rationalValue x))
      (R.mixedPairFrozenVector 1 (R.slowValue x) (R.rationalValue x)) := by
  obtain ⟨u, _hu, _hub, ⟨den, hm, hmb, hrat, hslow⟩, hequiv⟩ := h
  exact hequiv den hm hmb (R.slowValue x) (R.rationalValue x) (hslow x hx) (hrat x)

end NativePolynomialOrbitFactors

theorem exists_mixed_pair_frozen_reduction (n : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q r : ℝ} {m : ℕ} [NeZero m]
      {W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p}
      {N : ℕ} [NeZero N] {i j : Fin (W.tensorPower m).outputDim}
      {V : NativeSampleCorrelation (fun _ : Fin (n + 2) => 1) (n + 1) q
        Finset.univ (fun z : Fin (n + 2) → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => (W.tensorPower m).mixedAntisymmetric i j (fun k => ((z k).val : ℤ)))}
      (R : NativePolynomialOrbitFactors (pi V.mixedPairModels)
        V.mixedPairPolynomial (piFrequency V.mixedPairFrequencies)
        (fun _ : Fin (n + 2) => (N : ℝ)) r), 0 ≤ r →
      R.HasMixedPairFrozenReduction ((tensorPowerBudget m p + q + r + C) ^ C) := by
  obtain ⟨A, _, houter⟩ := exists_mixed_pair_outer_control n
  obtain ⟨B, _, hfrozen⟩ := exists_mixed_pair_frozen_equivalence n
  let X : Polynomial ℕ := Polynomial.X
  let U := (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (U + (X + U + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro p q r m _ W N _ i j V R hr
  have hW : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hp : 0 ≤ tensorPowerBudget m p := hW.trans (tensorPowerBudget_bounds m hW).1
  have hq : 0 ≤ q := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  let v := tensorPowerBudget m p + q + r
  let u := (v + A) ^ A
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hsum : u + (v + u + B) ^ B ≤ (tensorPowerBudget m p + q + r + C) ^ C := by
    simpa [X, U, u, v, Polynomial.eval₂_pow] using hbudget v hv
  have huC : u ≤ (tensorPowerBudget m p + q + r + C) ^ C :=
    (le_add_of_nonneg_right (by positivity)).trans hsum
  have hBC : (v + u + B) ^ B ≤ (tensorPowerBudget m p + q + r + C) ^ C :=
    (le_add_of_nonneg_left hu).trans hsum
  let : TopologicalSpace (ℝ ⊗[ℚ] V.MixedPairAlgebra) := moduleTopology ℝ _
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] V.MixedPairAlgebra) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 (pi V.mixedPairModels).basis
  exact ⟨u, hu, huC, houter (W := W.tensorPower m) (V := V) R hr,
    R.hasMixedPairFrozenEquivalence_mono (hfrozen (W := W) (V := V) R hr hu) hBC⟩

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

def mixedPairPartitionErrorBudget (n : ℕ) : ℕ := 12 * (n + 2) + 12

namespace NativePolynomialOrbitFactors

variable {n m : ℕ} {p q r : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p} {i j : Fin (W.tensorPower m).outputDim}
  {V : NativeSampleCorrelation (fun _ : Fin (n + 2) => 1) (n + 1) q
    Finset.univ (fun z : Fin (n + 2) → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => (W.tensorPower m).mixedAntisymmetric i j (fun k => ((z k).val : ℤ)))}
  (R : NativePolynomialOrbitFactors (pi V.mixedPairModels)
    V.mixedPairPolynomial (piFrequency V.mixedPairFrequencies)
    (fun _ : Fin (n + 2) => (N : ℝ)) r)

theorem mixedPairAnchoredVector_norm (y : Fin (n + 2) → ℤ) (k : Fin 2)
    (out : Fin W.outputDim) (x : Fin (n + 2) → ℤ) : ‖R.mixedPairAnchoredVector y k out x‖ ≤ 1 :=
  W.vertical.norm out _

theorem select_mixed_pair_local_partition {b c : ℝ}
    (hlocal : R.HasMixedPairLocalApproximation b) (hred : R.HasMixedPairFrozenReduction c) :
    ∃ P : ℕ, 0 < P ∧ (P : ℝ) ≤ Real.exp b ∧
      ∀ {I : Type*} [Fintype I] (B : Finset (ZMod N))
        (A : I → (Fin (n + 2) → ZMod N) → ℝ) {ρ : ℝ}, 0 ≤ ρ →
        (∀ j x, 0 ≤ A j x) → (∀ x, ∑ j, A j x = 1) →
        (∀ j x y, (∀ i, x i ∉ B) → (∀ i, y i ∉ B) → 0 < A j x → 0 < A j y →
          (∀ i, (P : ℤ) ∣ ((x i).val : ℤ) - (y i).val) ∧
          (∀ i, |((x i).val : ℝ) - (y i).val| ≤ (N : ℝ) * ρ)) →
        ∃ y : I → (Fin (n + 2) → ZMod N),
          (∀ j, NativeIntegerVectorEquivalence (n + 1) c
            (R.mixedPairAnchoredVector (fun i => ((y j i).val : ℤ)) 0)
            (R.mixedPairAnchoredVector (fun i => ((y j i).val : ℤ)) 1)) ∧
          ∀ (k : Fin 2) (out : Fin W.outputDim),
            (𝔼 x : Fin (n + 2) → ZMod N,
              ∑ j, A j x * ‖W.eval out
                (mixedSlotInput ((x (![0, 1] k)).val : ℤ) ((x (![1, 0] k)).val : ℤ)
                  (fun j => ((x j.succ.succ).val : ℤ))) -
                  R.mixedPairAnchoredVector (fun i => ((y j i).val : ℤ)) k out
                    (fun i => ((x i).val : ℤ))‖) ≤
              Real.exp b * ρ + 2 * ((n + 2 : ℕ) : ℝ) * B.card / N := by
  classical
  obtain ⟨P, hP, hPb, hmodel⟩ := hlocal
  refine ⟨P, hP, hPb, ?_⟩
  intro I _ B A ρ hρ hA hsum hcells
  let v := fun (x : Fin (n + 2) → ZMod N) (i : Fin (n + 2)) => ((x i).val : ℤ)
  have hv (x : Fin (n + 2) → ZMod N) (i : Fin (n + 2)) : |(v x i : ℝ)| ≤ (N : ℝ) := by
    simp only [v, Int.cast_natCast]
    rw [abs_of_nonneg (Nat.cast_nonneg ((x i).val))]
    exact Nat.cast_le.mpr (x i).val_lt.le
  have hchoose (j : I) : ∃ y : Fin (n + 2) → ZMod N,
      ∀ x, (∀ i, x i ∉ B) → 0 < A j x → (∀ i, y i ∉ B) ∧ 0 < A j y := by
    by_cases h : ∃ y, (∀ i, y i ∉ B) ∧ 0 < A j y
    · obtain ⟨y, hy⟩ := h
      exact ⟨y, fun _ _ _ => hy⟩
    · exact ⟨0, fun x hx hAx => False.elim (h ⟨x, hx, hAx⟩)⟩
  choose y hy using hchoose
  refine ⟨y, fun j => R.mixedPairFrozenEquivalence_at hred (v (y j)) (hv (y j)), ?_⟩
  intro k out
  let F := fun x : Fin (n + 2) → ZMod N => W.eval out (mixedSlotInput (v x (![0, 1] k)) (v x (![1, 0] k)) (fun j => v x j.succ.succ))
  let G := fun j (x : Fin (n + 2) → ZMod N) => R.mixedPairAnchoredVector (v (y j)) k out (v x)
  let E := coordinateExceptional (ι := Fin (n + 2)) B
  have hpoint (j : I) (x : Fin (n + 2) → ZMod N) (hx : x ∉ E) (hAx : 0 < A j x) :
      ‖F x - G j x‖ ≤ Real.exp b * ρ := by
    have hx' := (not_mem_coordinateExceptional B x).mp hx
    obtain ⟨hy', hAy⟩ := hy j x hx' hAx
    obtain ⟨hres, hnear⟩ := hcells j x (y j) hx' hy' hAx hAy
    exact hmodel (v (y j)) (hv (y j)) k out (v x) ρ hρ (hv x) hres
      (by simpa only [v, Int.cast_natCast] using hnear)
  have herr := weighted_partition_mean_error E A G F
    (mul_nonneg (Real.exp_nonneg b) hρ) hA hsum
    (fun j x => R.mixedPairAnchoredVector_norm _ _ _ _)
    (fun x => W.norm_eval out _) (fun j x hx hAx => hpoint j x hx hAx)
  have hdensity : (E.card : ℝ) / Fintype.card (Fin (n + 2) → ZMod N) ≤ ((n + 2 : ℕ) : ℝ) * (B.card : ℝ) / N := by
    simpa only [Fintype.card_fin, ZMod.card, Nat.cast_ofNat] using
      coordinateExceptional_density_le (ι := Fin (n + 2)) B
  have herr' : (𝔼 x : Fin (n + 2) → ZMod N, ∑ j, A j x * ‖F x - G j x‖) ≤
      Real.exp b * ρ + 2 * ((E.card : ℝ) / Fintype.card (Fin (n + 2) → ZMod N)) := by
    simpa only [mul_div_assoc] using herr
  apply herr'.trans
  calc
    _ ≤ Real.exp b * ρ + 2 * (((n + 2 : ℕ) : ℝ) * (B.card : ℝ) / N) := by gcongr
    _ = _ := by ring

end NativePolynomialOrbitFactors

theorem exists_mixed_pair_local_partition (n a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q r b c t : ℝ} {m : ℕ}
      {W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p}
      {N : ℕ} [NeZero N] {i j : Fin (W.tensorPower m).outputDim}
      {V : NativeSampleCorrelation (fun _ : Fin (n + 2) => 1) (n + 1) q
        Finset.univ (fun z : Fin (n + 2) → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => (W.tensorPower m).mixedAntisymmetric i j (fun k => ((z k).val : ℤ)))}
      (R : NativePolynomialOrbitFactors (pi V.mixedPairModels)
        V.mixedPairPolynomial (piFrequency V.mixedPairFrequencies)
        (fun _ : Fin (n + 2) => (N : ℝ)) r),
      R.HasMixedPairLocalApproximation b → R.HasMixedPairFrozenReduction c →
      0 ≤ t → b ≤ t → c ≤ t → ∀ {ρ : ℝ}, 0 < ρ → 1 / ρ ≤ Real.exp ((t + 2) ^ a) →
      ∃ P : ℕ, ∃ hP : 0 < P,
        letI : NeZero P := ⟨hP.ne'⟩
        (P : ℝ) ≤ Real.exp ((t + C) ^ C) ∧
        ∃ cells : ℕ, 0 < cells ∧
          (Fintype.card (Fin (n + 2) → Fin cells × ZMod P) : ℝ) ≤ Real.exp ((t + C) ^ C) ∧
          ∃ A : (Fin cells × ZMod P) → ZMod N → ℝ,
            (∀ j, PositiveCyclicNiltest.{0} 1 N ((t + C) ^ C) (A j)) ∧
            (∀ x, ∑ j, A j x = 1) ∧
            ∃ y : (Fin (n + 2) → Fin cells × ZMod P) → (Fin (n + 2) → ZMod N),
              (∀ j, NativeIntegerVectorEquivalence (n + 1) ((t + C) ^ C)
                (R.mixedPairAnchoredVector (fun i => ((y j i).val : ℤ)) 0)
                (R.mixedPairAnchoredVector (fun i => ((y j i).val : ℤ)) 1)) ∧
              ∀ (k : Fin 2) (out : Fin W.outputDim),
                (𝔼 x : Fin (n + 2) → ZMod N,
                  ∑ j, (∏ i, A (j i) (x i) : ℝ) * ‖W.eval out
                    (mixedSlotInput ((x (![0, 1] k)).val : ℤ) ((x (![1, 0] k)).val : ℤ)
                  (fun j => ((x j.succ.succ).val : ℤ))) -
                      R.mixedPairAnchoredVector (fun i => ((y j i).val : ℤ)) k out
                        (fun i => ((x i).val : ℤ))‖) ≤
                  Real.exp (t + mixedPairPartitionErrorBudget n) * (ρ + 1 / N) := by
  obtain ⟨B, _, hpartition⟩ := exists_interval_residue_partition a
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (X + Polynomial.C (mixedPairPartitionErrorBudget n) +
      Polynomial.C (n + 2) * (X + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro p q r b c t m W N _ i j V R hlocal hred ht hbt hct ρ hρ hprec
  obtain ⟨P, hP, hPb, hselect⟩ := R.select_mixed_pair_local_partition hlocal hred
  let : NeZero P := ⟨hP.ne'⟩
  have hPt : (P : ℝ) ≤ Real.exp t := hPb.trans (Real.exp_le_exp.mpr hbt)
  obtain ⟨cells, hn, hcard, A, hA, hsum, hdiam⟩ := hpartition N P ht hPt hρ hprec
  have htotal : t + mixedPairPartitionErrorBudget n + ((n + 2 : ℕ) : ℝ) * (t + B) ^ B ≤ (t + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget t ht
  have hpow : 0 ≤ (t + B) ^ B := by positivity
  have hdim : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 2 by omega)
  have hK : (0 : ℝ) ≤ mixedPairPartitionErrorBudget n := Nat.cast_nonneg _
  have hmul : 0 ≤ ((n + 2 : ℕ) : ℝ) * (t + B) ^ B := mul_nonneg (by linarith) hpow
  have htC : t ≤ (t + C) ^ C := by linarith
  have hdimCost : ((n + 2 : ℕ) : ℝ) * (t + B) ^ B ≤ (t + C) ^ C := by linarith
  have hcost : (t + B) ^ B ≤ (t + C) ^ C :=
    (le_mul_of_one_le_left hpow hdim).trans hdimCost
  let w := productPartitionWeight (fun _ : Fin (n + 2) => A)
  let E := cyclicWrapExceptional (0 : ZMod N) ρ
  have hnonneg : ∀ i j x, 0 ≤ (fun _ : Fin (n + 2) => A) i j x :=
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
  refine ⟨P, hP, hPt.trans (Real.exp_le_exp.mpr htC), cells, hn, ?_, A,
    fun j => (hA j).mono le_rfl hcost, hsum, y,
    fun j => (hequiv j).mono (hct.trans htC), ?_⟩
  · simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    calc
      _ ≤ (Real.exp ((t + B) ^ B)) ^ (n + 2) := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard (n + 2)
      _ = Real.exp (((n + 2 : ℕ) : ℝ) * (t + B) ^ B) := (Real.exp_nat_mul _ (n + 2)).symm
      _ ≤ _ := Real.exp_le_exp.mpr hdimCost
  · intro k out
    have hE := cyclicWrapExceptional_density_le (0 : ZMod N) hρ.le
    have hN : 0 ≤ (1 : ℝ) / N := one_div_nonneg.mpr (Nat.cast_nonneg N)
    let d : ℝ := (n + 2 : ℕ)
    let K : ℝ := mixedPairPartitionErrorBudget n
    have hd : 0 ≤ d := Nat.cast_nonneg _
    have hKexp : K ≤ Real.exp K := by linarith [Real.add_one_le_exp K]
    have hcoeff : 1 + 12 * d ≤ K := by
      dsimp [d, K, mixedPairPartitionErrorBudget]
      push_cast
      linarith
    have hcoeff' : 6 * d ≤ K := by linarith
    have hscaleD : 2 * d ≤ 2 * d * Real.exp t :=
      le_mul_of_one_le_right (by positivity) (Real.one_le_exp ht)
    apply (herr k out).trans
    calc
      _ = Real.exp b * ρ + 2 * d * ((E.card : ℝ) / N) := by ring
      _ ≤ Real.exp t * ρ + 2 * d * (6 * ρ + 3 / N) := by gcongr
      _ ≤ Real.exp t * ρ + 2 * d * Real.exp t * (6 * ρ + 3 / N) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hscaleD
          (by positivity : (0 : ℝ) ≤ 6 * ρ + 3 / N))
      _ = Real.exp t * ((1 + 12 * d) * ρ + (6 * d) * (1 / N)) := by ring
      _ ≤ Real.exp t * (K * ρ + K * (1 / N)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_right hcoeff hρ.le)
            (mul_le_mul_of_nonneg_right hcoeff' hN)) (Real.exp_nonneg t)
      _ = K * Real.exp t * (ρ + 1 / N) := by ring
      _ ≤ Real.exp K * Real.exp t * (ρ + 1 / N) := by gcongr
      _ = Real.exp (t + mixedPairPartitionErrorBudget n) * (ρ + 1 / N) := by
        rw [← Real.exp_add, add_comm K t]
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

variable {n m : ℕ} {p q r : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p} {i j : Fin (W.tensorPower m).outputDim}
  {V : NativeSampleCorrelation (fun _ : Fin (n + 2) => 1) (n + 1) q
    Finset.univ (fun z : Fin (n + 2) → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => (W.tensorPower m).mixedAntisymmetric i j (fun k => ((z k).val : ℤ)))}

structure NativeMixedPairPartition
    (R : NativePolynomialOrbitFactors (pi V.mixedPairModels)
      V.mixedPairPolynomial (piFrequency V.mixedPairFrequencies)
      (fun _ : Fin (n + 2) => (N : ℝ)) r) (b ε : ℝ) where
  I : Type
  [finite : Fintype I]
  card_bound : (Fintype.card (Fin (n + 2) → I) : ℝ) ≤ Real.exp b
  weight : I → ZMod N → ℝ
  positive : ∀ j, PositiveCyclicNiltest.{0} 1 N b (weight j)
  total : ∀ x, ∑ j, weight j x = 1
  anchor : (Fin (n + 2) → I) → (Fin (n + 2) → ZMod N)
  equivalence : ∀ j, NativeIntegerVectorEquivalence (n + 1) b
    (R.mixedPairAnchoredVector (fun k => ((anchor j k).val : ℤ)) 0)
    (R.mixedPairAnchoredVector (fun k => ((anchor j k).val : ℤ)) 1)
  weighted_approximation : ∀ (k : Fin 2) (out : Fin W.outputDim),
    (𝔼 x : Fin (n + 2) → ZMod N,
      ∑ j, (∏ l, weight (j l) (x l) : ℝ) * ‖W.eval out
        (mixedSlotInput ((x (![0, 1] k)).val : ℤ) ((x (![1, 0] k)).val : ℤ)
                  (fun j => ((x j.succ.succ).val : ℤ))) -
          R.mixedPairAnchoredVector (fun l => ((anchor j l).val : ℤ)) k out
            (fun l => ((x l).val : ℤ))‖) ≤ ε

attribute [local instance] NativeMixedPairPartition.finite

noncomputable def NativeMixedPairPartition.mono
    {R : NativePolynomialOrbitFactors (pi V.mixedPairModels)
      V.mixedPairPolynomial (piFrequency V.mixedPairFrequencies)
      (fun _ : Fin (n + 2) => (N : ℝ)) r} {a b ε δ : ℝ}
    (P : NativeMixedPairPartition R a ε) (hab : a ≤ b) (hεδ : ε ≤ δ) : NativeMixedPairPartition R b δ :=
  { P with
    card_bound := P.card_bound.trans (Real.exp_le_exp.mpr hab)
    positive := fun j => (P.positive j).mono le_rfl hab
    equivalence := fun j => (P.equivalence j).mono hab
    weighted_approximation := fun k out => (P.weighted_approximation k out).trans hεδ }

end Data

theorem exists_mixed_pair_precise_partition (n : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q r b c t e : ℝ} {m : ℕ}
      {W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p}
      {N : ℕ} [NeZero N] {i j : Fin (W.tensorPower m).outputDim}
      {V : NativeSampleCorrelation (fun _ : Fin (n + 2) => 1) (n + 1) q
        Finset.univ (fun z : Fin (n + 2) → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => (W.tensorPower m).mixedAntisymmetric i j (fun k => ((z k).val : ℤ)))}
      (R : NativePolynomialOrbitFactors (pi V.mixedPairModels)
        V.mixedPairPolynomial (piFrequency V.mixedPairFrequencies)
        (fun _ : Fin (n + 2) => (N : ℝ)) r),
      R.HasMixedPairLocalApproximation b → R.HasMixedPairFrozenReduction c →
      0 ≤ t → 0 ≤ e → b ≤ t → c ≤ t → Real.exp ((t + e + C) ^ C) ≤ (N : ℝ) →
      Nonempty (NativeMixedPairPartition R ((t + e + C) ^ C) (Real.exp (-e))) := by
  obtain ⟨A, _, hpartition⟩ := exists_mixed_pair_local_partition n 2
  let X : Polynomial ℕ := Polynomial.X
  let T := X + Polynomial.C (mixedPairPartitionErrorBudget n + 40)
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((T + Polynomial.C A) ^ A + 2 * T)
  refine ⟨C, hC, ?_⟩
  intro p q r b c t e m W N _ i j V R hlocal hred ht he hbt hct hN
  let u := t + e + ((mixedPairPartitionErrorBudget n + 40 : ℕ) : ℝ)
  have hK : (0 : ℝ) ≤ mixedPairPartitionErrorBudget n := Nat.cast_nonneg _
  have hu : 0 ≤ u := by dsimp [u]; positivity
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
  obtain ⟨P, hP, hPb, cells, hn, hcard, weight, hpositive, htotal, anchor, hequiv, herr⟩ :=
    hpartition R hlocal hred hu (hbt.trans (by dsimp [u]; push_cast; linarith))
      (hct.trans (by dsimp [u]; push_cast; linarith)) hρ hprec
  let : NeZero P := ⟨hP.ne'⟩
  have hrecip : 1 / (N : ℝ) ≤ ρ := by
    have hh := one_div_le_one_div_of_le (Real.exp_pos (2 * u))
      ((Real.exp_le_exp.mpr hscale).trans hN)
    simpa only [ρ, one_div, Real.exp_neg] using hh
  have herror : Real.exp (u + mixedPairPartitionErrorBudget n) * (ρ + 1 / N) ≤ Real.exp (-e) := by
    calc
      _ ≤ Real.exp (u + mixedPairPartitionErrorBudget n) * (2 * ρ) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
      _ = 2 * Real.exp (mixedPairPartitionErrorBudget n - u) := by
        dsimp [ρ]
        rw [← mul_assoc, mul_comm (Real.exp (u + mixedPairPartitionErrorBudget n)) 2, mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ 2 * (Real.exp (-e) / 2) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply (Real.exp_le_exp.mpr (show (mixedPairPartitionErrorBudget n : ℝ) - u ≤ -e - 1 by dsimp [u]; push_cast; linarith)).trans
        exact exp_sub_one_le_half_exp (-e)
      _ = _ := by ring
  exact ⟨{
    I := Fin cells × ZMod P
    card_bound := hcard.trans (Real.exp_le_exp.mpr hcost)
    weight := weight
    positive := fun j => (hpositive j).mono le_rfl hcost
    total := htotal
    anchor := anchor
    equivalence := fun j => (hequiv j).mono hcost
    weighted_approximation := fun k out => (herr k out).trans herror }⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.QuarticPairPartitionPrecision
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

theorem exists_quartic_pair_outer_control :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q r : ℝ}
      {W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p}
      {N : ℕ} [NeZero N] {i j : Fin W.outputDim}
      {V : NativeSampleCorrelation (fun _ : Fin 4 => 1) 3 q
        Finset.univ (fun z : Fin 4 → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => W.quarticAntisymmetric i j (fun k => ((z k).val : ℤ)))}
      (R : NativePolynomialOrbitFactors (pi V.quarticPairModels)
        V.quarticPairPolynomial (piFrequency V.quarticPairFrequencies)
        (fun _ : Fin 4 => (N : ℝ)) r), 0 ≤ r →
      R.HasOuterValueControl ((p + q + r + C) ^ C) := by
  obtain ⟨a, _, hcontrol⟩ := exists_native_orbit_outer_control 4 4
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
  have hBt : quarticPairBudget p q ≤ b := by
    dsimp [quarticPairBudget, b, raisedNiltestBudget]
    gcongr
  have hB0 : 0 ≤ quarticPairBudget p q :=
    (by norm_num : (0 : ℝ) ≤ 6).trans V.quarticPairBudget_six_le
  have hprodmono : productNiltestBudget (quarticPairBudget p q) ≤ productNiltestBudget b :=
    productNiltestBudget_mono hB0 hBt
  have htest : productNiltestBudget (quarticPairBudget p q) ≤ t :=
    hprodmono.trans (by dsimp [t]; linarith)
  let D := pi V.quarticPairModels
  have hD : D.GeometryComplexityLE t := by
    apply (pi_geometry V.quarticPairModels hB0
      (by simpa using (show (3 : ℝ) ≤ quarticPairBudget p q from
        (by norm_num : (3 : ℝ) ≤ 6).trans V.quarticPairBudget_six_le))
      (fun k => (V.quarticPairTests_complexity k).1)).mono D
    exact (productNiltestBudget_geometry hB0).trans htest
  have hcost : (t + a) ^ a ≤ (p + q + r + C) ^ C := by
    simpa [X, B, T, t, b, u, raisedNiltestBudget, productNiltestBudget,
      productObservableLipBudget, Polynomial.eval₂_pow] using hbudget u hu
  have hN : ∀ _k : Fin 4, (0 : ℝ) < N := fun _ => Nat.cast_pos.mpr (NeZero.pos N)
  have hout : R.HasOuterValueControl ((t + a) ^ a) :=
    hcontrol (R.mono hrt hN) ht hD hN (by simp)
  exact R.hasOuterValueControl_mono hout hcost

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
  {W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p} {i j : Fin (W.tensorPower 6).outputDim}
  {V : NativeSampleCorrelation (fun _ : Fin 4 => 1) 3 q
    Finset.univ (fun z : Fin 4 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => (W.tensorPower 6).quarticAntisymmetric i j (fun k => ((z k).val : ℤ)))}
  (R : NativePolynomialOrbitFactors (pi V.quarticPairModels)
    V.quarticPairPolynomial (piFrequency V.quarticPairFrequencies)
    (fun _ : Fin 4 => (N : ℝ)) r)

noncomputable def quarticPairAnchoredVector (y : Fin 4 → ℤ)
    (k : Fin 2) (out : Fin W.outputDim) (x : Fin 4 → ℤ) : ℂ :=
  R.quarticPairFrozenVector k (R.slowValue y) (R.rationalValue y) out x

def HasQuarticPairLocalApproximation (b : ℝ) : Prop :=
  ∃ P : ℕ, 0 < P ∧ (P : ℝ) ≤ Real.exp b ∧
    ∀ y : Fin 4 → ℤ, (∀ i, |(y i : ℝ)| ≤ (N : ℝ)) →
      ∀ (k : Fin 2) (out : Fin W.outputDim) (x : Fin 4 → ℤ) (δ : ℝ), 0 ≤ δ →
        (∀ i, |(x i : ℝ)| ≤ (N : ℝ)) → (∀ i, (P : ℤ) ∣ x i - y i) →
        (∀ i, |(x i : ℝ) - (y i : ℝ)| ≤ (N : ℝ) * δ) →
        ‖W.eval out (quarticInput (x (![0, 1] k)) ![x (![1, 0] k), x 2, x 3]) -
          R.quarticPairFrozenVector k (R.slowValue y) (R.rationalValue y) out x‖ ≤ Real.exp b * δ

theorem hasQuarticPairLocalApproximation_mono {a b : ℝ}
    (h : R.HasQuarticPairLocalApproximation a) (hab : a ≤ b) : R.HasQuarticPairLocalApproximation b := by
  obtain ⟨P, hP, hPb, hlocal⟩ := h
  refine ⟨P, hP, hPb.trans (Real.exp_le_exp.mpr hab), ?_⟩
  intro y hy k out x δ hδ hx hres hnear
  exact (hlocal y hy k out x δ hδ hx hres hnear).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hab) hδ)

variable [TopologicalSpace (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]
  [T2Space (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]

theorem quarticPairFrozenVector_diagonal (k : Fin 2) (out : Fin W.outputDim) (x : Fin 4 → ℤ) :
    W.eval out (quarticInput (x (![0, 1] k)) ![x (![1, 0] k), x 2, x 3]) =
      R.quarticPairFrozenVector k (R.slowValue x) (R.rationalValue x) out x := by
  have hpoly : V.quarticPairPolynomial =
      ⟨⟨(V.quarticPairCoordinateNiltest k out).orbit.log,
        (V.quarticPairCoordinateNiltest k out).orbit.property⟩⟩ := by
    rw [V.quarticPairCoordinateNiltest_orbit]
    exact V.quarticPairPolynomial_eq_test
  calc
    _ = (V.quarticPairCoordinateNiltest k out).eval x :=
      (V.quarticPairCoordinateNiltest_eval k out x).symm
    _ = _ := (R.eval_niltest (V.quarticPairCoordinateNiltest k out) hpoly x).trans
      (V.quarticPairCoordinateNiltest_observable k out _)

theorem quarticPairFrozenVector_error (k : Fin 2) (out : Fin W.outputDim) (x y : Fin 4 → ℤ)
    (hcoset : (QuotientGroup.mk (R.rationalValue x) : (pi V.quarticPairModels).Space) =
      QuotientGroup.mk (R.rationalValue y)) :
    letI := rightMetricSpace
      (hnil := (pi V.quarticPairModels).filtration.realification.lowerCentralSeries_eq_bot)
      ((pi V.quarticPairModels).basis.baseChange ℝ)
    ‖W.eval out (quarticInput (x (![0, 1] k)) ![x (![1, 0] k), x 2, x 3]) -
        R.quarticPairFrozenVector k (R.slowValue y) (R.rationalValue y) out x‖ ≤
      Real.exp (productNiltestBudget (quarticPairBudget (tensorPowerBudget 6 p) q)) *
        dist (R.slowValue x) (R.slowValue y) := by
  let D := pi V.quarticPairModels
  let T := V.quarticPairCoordinateNiltest k out
  let b := D.filtration.adaptedPolynomialRealValueHom
    (fun _ : Fin 4 => 1) (fun i => (x i : ℝ)) R.middle
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  have hright := D.observable_frozen_right_eq T.observable (R.slowValue x) b
    (R.rationalValue x) (R.rationalValue y) hcoset
  have hchange := D.frozen_observable_change_left T.observable T.lipschitz
    (R.slowValue x) (R.slowValue y) b (R.rationalValue y)
  rw [← hright] at hchange
  have hlip : (T.lipBound : ℝ) ≤ Real.exp (productNiltestBudget (quarticPairBudget (tensorPowerBudget 6 p) q)) := by
    have h := T.observable_budget (V.quarticPairCoordinateNiltest_complexity k out)
    linarith [T.normBound.coe_nonneg]
  have hraw : ‖R.quarticPairFrozenVector k (R.slowValue x) (R.rationalValue x) out x -
      R.quarticPairFrozenVector k (R.slowValue y) (R.rationalValue y) out x‖ ≤
      Real.exp (productNiltestBudget (quarticPairBudget (tensorPowerBudget 6 p) q)) *
        dist (R.slowValue x) (R.slowValue y) := by
    simpa only [T, V.quarticPairCoordinateNiltest_observable, quarticPairFrozenVector, frozenMiddleValue, b] using
      hchange.trans (mul_le_mul_of_nonneg_right hlip dist_nonneg)
  simpa only [← R.quarticPairFrozenVector_diagonal k out x] using hraw

end Erdos3.NativePolynomialOrbitFactors

namespace Erdos3

open RationalFilteredNilmanifold NilpotentLieBCHGroup
open scoped TensorProduct

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

theorem exists_quartic_pair_local_approximation :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q r : ℝ}
      {W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p}
      {N : ℕ} [NeZero N] {i j : Fin (W.tensorPower 6).outputDim}
      {V : NativeSampleCorrelation (fun _ : Fin 4 => 1) 3 q
        Finset.univ (fun z : Fin 4 → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => (W.tensorPower 6).quarticAntisymmetric i j (fun k => ((z k).val : ℤ)))}
      (R : NativePolynomialOrbitFactors (pi V.quarticPairModels)
        V.quarticPairPolynomial (piFrequency V.quarticPairFrequencies)
        (fun _ : Fin 4 => (N : ℝ)) r), 0 ≤ r →
      R.HasQuarticPairLocalApproximation ((tensorPowerBudget 6 p + q + r + C) ^ C) := by
  obtain ⟨a, _, hcontrol⟩ := exists_native_orbit_local_control 4
  let X : Polynomial ℕ := Polynomial.X
  let B := 4 * (X + 1) + (X + (X + 2) ^ 2 + 3) + 6
  let T := (B + 2) ^ 2 + B + (B + (B ^ 2 + B + 3) ^ 2) + B ^ 2 + 4 + X + 4
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (T + (T + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro p q r W N _ i j V R hr
  have hW : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hp : 0 ≤ tensorPowerBudget 6 p := hW.trans (tensorPowerBudget_bounds 6 hW).1
  have hq : 0 ≤ q := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  let u := tensorPowerBudget 6 p + q + r
  let b := 4 * (u + 1) + raisedNiltestBudget u + 6
  let t := productNiltestBudget b + u + 4
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hpqu : tensorPowerBudget 6 p + q ≤ u := le_add_of_nonneg_right hr
  have hb : 0 ≤ b := by dsimp [b, raisedNiltestBudget]; positivity
  have hprod : 0 ≤ productNiltestBudget b := by
    unfold productNiltestBudget productObservableLipBudget
    positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hrt : r ≤ t := by dsimp [t, u]; linarith
  have htwo : (Fintype.card (Fin 4) : ℝ) ≤ t := by norm_num; dsimp [t]; linarith
  have hBt : quarticPairBudget (tensorPowerBudget 6 p) q ≤ b := by
    dsimp [quarticPairBudget, b, raisedNiltestBudget]
    gcongr
  have hB0 : 0 ≤ quarticPairBudget (tensorPowerBudget 6 p) q :=
    (by norm_num : (0 : ℝ) ≤ 6).trans V.quarticPairBudget_six_le
  have hprodmono : productNiltestBudget (quarticPairBudget (tensorPowerBudget 6 p) q) ≤ productNiltestBudget b :=
    productNiltestBudget_mono hB0 hBt
  have htest : productNiltestBudget (quarticPairBudget (tensorPowerBudget 6 p) q) ≤ t :=
    hprodmono.trans (by dsimp [t]; linarith)
  have hcost : t + (t + a) ^ a ≤ (tensorPowerBudget 6 p + q + r + C) ^ C := by
    simpa [X, B, T, t, b, u, raisedNiltestBudget, productNiltestBudget,
      productObservableLipBudget, Polynomial.eval₂_pow] using hbudget u hu
  have hlocal : (t + a) ^ a ≤ (tensorPowerBudget 6 p + q + r + C) ^ C :=
    (le_add_of_nonneg_left ht).trans hcost
  let : TopologicalSpace (ℝ ⊗[ℚ] V.QuarticPairAlgebra) := moduleTopology ℝ _
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] V.QuarticPairAlgebra) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 (pi V.quarticPairModels).basis
  let D := pi V.quarticPairModels
  have hD : D.GeometryComplexityLE t :=
    (V.quarticPairNiltest_complexity).1.mono D htest
  have hN : ∀ _k : Fin 4, (0 : ℝ) < N := fun _ => Nat.cast_pos.mpr (NeZero.pos N)
  obtain ⟨P, hP, hPb, hcosets, hmotion⟩ := hcontrol (R.mono hrt hN) ht hD htwo hN
  refine ⟨P, hP, hPb.trans (Real.exp_le_exp.mpr hlocal), ?_⟩
  intro y hy k out x δ hδ hx hres hnear
  let : MetricSpace (pi V.quarticPairModels).RealGroup :=
    rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
      (D.basis.baseChange ℝ)
  have herror := R.quarticPairFrozenVector_error k out x y (hcosets x y hres).1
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
open scoped TensorProduct

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

namespace NativePolynomialOrbitFactors

variable {p q r : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p} {i j : Fin (W.tensorPower 6).outputDim}
  {V : NativeSampleCorrelation (fun _ : Fin 4 => 1) 3 q
    Finset.univ (fun z : Fin 4 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => (W.tensorPower 6).quarticAntisymmetric i j (fun k => ((z k).val : ℤ)))}
  (R : NativePolynomialOrbitFactors (pi V.quarticPairModels)
    V.quarticPairPolynomial (piFrequency V.quarticPairFrequencies)
    (fun _ : Fin 4 => (N : ℝ)) r)

theorem hasQuarticPairFrozenEquivalence_mono {u a b : ℝ}
    (h : R.HasQuarticPairFrozenEquivalence u a) (hab : a ≤ b) : R.HasQuarticPairFrozenEquivalence u b := by
  intro m hm hmb left right hleft hright
  exact (h m hm hmb left right hleft hright).mono hab

def HasQuarticPairFrozenReduction (b : ℝ) : Prop :=
  ∃ u : ℝ, 0 ≤ u ∧ u ≤ b ∧ R.HasOuterValueControl u ∧ R.HasQuarticPairFrozenEquivalence u b

theorem hasQuarticPairFrozenReduction_mono {a b : ℝ}
    (h : R.HasQuarticPairFrozenReduction a) (hab : a ≤ b) : R.HasQuarticPairFrozenReduction b := by
  obtain ⟨u, hu, hua, houter, hequiv⟩ := h
  exact ⟨u, hu, hua.trans hab, houter, R.hasQuarticPairFrozenEquivalence_mono hequiv hab⟩

theorem quarticPairFrozenEquivalence_at {b : ℝ} (h : R.HasQuarticPairFrozenReduction b)
    (x : Fin 4 → ℤ) (hx : ∀ k, |(x k : ℝ)| ≤ (N : ℝ)) :
    NativeIntegerVectorEquivalence 3 b
      (R.quarticPairFrozenVector 0 (R.slowValue x) (R.rationalValue x))
      (R.quarticPairFrozenVector 1 (R.slowValue x) (R.rationalValue x)) := by
  obtain ⟨u, _hu, _hub, ⟨m, hm, hmb, hrat, hslow⟩, hequiv⟩ := h
  exact hequiv m hm hmb (R.slowValue x) (R.rationalValue x) (hslow x hx) (hrat x)

end NativePolynomialOrbitFactors

theorem exists_quartic_pair_frozen_reduction :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q r : ℝ}
      {W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p}
      {N : ℕ} [NeZero N] {i j : Fin (W.tensorPower 6).outputDim}
      {V : NativeSampleCorrelation (fun _ : Fin 4 => 1) 3 q
        Finset.univ (fun z : Fin 4 → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => (W.tensorPower 6).quarticAntisymmetric i j (fun k => ((z k).val : ℤ)))}
      (R : NativePolynomialOrbitFactors (pi V.quarticPairModels)
        V.quarticPairPolynomial (piFrequency V.quarticPairFrequencies)
        (fun _ : Fin 4 => (N : ℝ)) r), 0 ≤ r →
      R.HasQuarticPairFrozenReduction ((tensorPowerBudget 6 p + q + r + C) ^ C) := by
  obtain ⟨A, _, houter⟩ := exists_quartic_pair_outer_control
  obtain ⟨B, _, hfrozen⟩ := exists_quartic_pair_frozen_equivalence
  let X : Polynomial ℕ := Polynomial.X
  let U := (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (U + (X + U + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro p q r W N _ i j V R hr
  have hW : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hp : 0 ≤ tensorPowerBudget 6 p := hW.trans (tensorPowerBudget_bounds 6 hW).1
  have hq : 0 ≤ q := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  let v := tensorPowerBudget 6 p + q + r
  let u := (v + A) ^ A
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hsum : u + (v + u + B) ^ B ≤ (tensorPowerBudget 6 p + q + r + C) ^ C := by
    simpa [X, U, u, v, Polynomial.eval₂_pow] using hbudget v hv
  have huC : u ≤ (tensorPowerBudget 6 p + q + r + C) ^ C :=
    (le_add_of_nonneg_right (by positivity)).trans hsum
  have hBC : (v + u + B) ^ B ≤ (tensorPowerBudget 6 p + q + r + C) ^ C :=
    (le_add_of_nonneg_left hu).trans hsum
  let : TopologicalSpace (ℝ ⊗[ℚ] V.QuarticPairAlgebra) := moduleTopology ℝ _
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] V.QuarticPairAlgebra) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 (pi V.quarticPairModels).basis
  exact ⟨u, hu, huC, houter (W := W.tensorPower 6) (V := V) R hr,
    R.hasQuarticPairFrozenEquivalence_mono (hfrozen (W := W) (V := V) R hr hu) hBC⟩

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
  {W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p} {i j : Fin (W.tensorPower 6).outputDim}
  {V : NativeSampleCorrelation (fun _ : Fin 4 => 1) 3 q
    Finset.univ (fun z : Fin 4 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => (W.tensorPower 6).quarticAntisymmetric i j (fun k => ((z k).val : ℤ)))}
  {R : NativePolynomialOrbitFactors (pi V.quarticPairModels)
    V.quarticPairPolynomial (piFrequency V.quarticPairFrequencies)
    (fun _ : Fin 4 => (N : ℝ)) r}
  [TopologicalSpace (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]
  [T2Space (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]
  [TopologicalSpace (ℝ ⊗[ℚ]
    (pi V.quarticPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ]
    (pi V.quarticPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ]
    (pi V.quarticPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra)]
  [T2Space (ℝ ⊗[ℚ]
    (pi V.quarticPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra)]
  {a c : (pi V.quarticPairModels).RealGroup}
  (M : R.FrozenMiddleRealization a c b)

noncomputable def quarticPairMiddleTest (k : Fin 2) (out : Fin W.outputDim) :
    M.model.Niltest (fun _ : Fin 4 => 1) :=
  M.pullTest (V.quarticPairCoordinateNiltest k out) (fun x => by
    rw [V.quarticPairCoordinateNiltest_observable]
    exact W.vertical.norm out _)

theorem quarticPairMiddleTest_eval (k : Fin 2) (out : Fin W.outputDim) (x : Fin 4 → ℤ) :
    (M.quarticPairMiddleTest k out).eval x = R.quarticPairFrozenVector k a c out x := by
  rw [quarticPairMiddleTest, M.pullTest_eval, V.quarticPairCoordinateNiltest_observable]
  rfl

theorem quarticPairMiddleTest_unit (k : Fin 2) (x : M.model.Space) :
    ∑ out, ‖(M.quarticPairMiddleTest k out).observable x‖ ^ 2 = 1 := by
  change ∑ out, ‖(V.quarticPairCoordinateNiltest k out).observable (M.spaceMap x)‖ ^ 2 = 1
  simp only [V.quarticPairCoordinateNiltest_observable]
  exact W.vertical.unit _

theorem quarticPairMiddleTest_complexity (hb : 0 ≤ b) (k : Fin 2) (out : Fin W.outputDim) :
    (M.quarticPairMiddleTest k out).ComplexityLE
      (productNiltestBudget (quarticPairBudget (tensorPowerBudget 6 p) q) + b + 4) := by
  apply M.pullTest_complexity _ _ _ hb (V.quarticPairCoordinateNiltest_complexity k out)
  have hB : 0 ≤ quarticPairBudget (tensorPowerBudget 6 p) q :=
    (by norm_num : (0 : ℝ) ≤ 6).trans V.quarticPairBudget_six_le
  unfold productNiltestBudget productObservableLipBudget
  positivity

theorem quarticPairMiddleTest_common_vertical (k : Fin 2) (out : Fin W.outputDim)
    (z : M.model.RealGroup)
    (hz : z ∈ M.model.filtration.realification.subgroup (∑ _ : QuarticReplicatedIndex, 1))
    (x : M.model.Space) :
    (M.quarticPairMiddleTest k out).observable (z • x) =
      CircleFourier.character
        ((realifyFunctional W.vertical.frequency
          (realificationLieHom (V.quarticOriginalPairProjection 0)
            (realificationLieHom
              ((pi V.quarticPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra).incl
              z.coord)) : ℝ) : CircleFourier.Circle) *
      (M.quarticPairMiddleTest k out).observable x := by
  let D := pi V.quarticPairModels
  let φ := realificationMap (hnil := M.model.filtration.lowerCentralSeries_eq_bot)
    (hM := D.filtration.lowerCentralSeries_eq_bot)
    (D.filtration.gradedRefiltrationSubalgebra R.subalgebra).incl
  have htop : φ z ∈ D.filtration.realification.subgroup (∑ _ : QuarticReplicatedIndex, 1) :=
    D.filtration.realGradedRefiltrationLayer_le R.subalgebra _ (M.inclusion_mem_top z hz)
  have heq := R.quartic_original_pair_top_agreement (φ z).coord (M.inclusion_mem_top z hz)
  change (V.quarticPairCoordinateNiltest k out).observable (M.spaceMap (z • x)) = _
  rw [M.spaceMap_top_smul z hz, V.quarticPairCoordinateNiltest_observable,
    productProjection_smul]
  have hv := W.quarticPairComponent_vertical out id
    (productProjectionHom V.quarticPairModels (some k) (φ z))
    (productProjectionHom_mem_layer V.quarticPairModels (some k) _ (φ z) htop)
    (productProjection V.quarticPairModels (some k) (M.spaceMap x))
  change W.vertical.observable out _ = _ at hv
  refine hv.trans ?_
  change CircleFourier.character
      ((realifyFunctional W.vertical.frequency
        (realificationLieHom (V.quarticOriginalPairProjection k) (φ z).coord) : ℝ) :
        CircleFourier.Circle) * W.vertical.observable out _ = _
  have hphase : realifyFunctional W.vertical.frequency
      (realificationLieHom (V.quarticOriginalPairProjection k) (φ z).coord) =
    realifyFunctional W.vertical.frequency
      (realificationLieHom (V.quarticOriginalPairProjection 0) (φ z).coord) := by
    fin_cases k
    · rfl
    · exact heq.symm
  rw [hphase]
  congr 1
  exact (V.quarticPairCoordinateNiltest_observable k out (M.spaceMap x)).symm

end NativePolynomialOrbitFactors.FrozenMiddleRealization

theorem exists_quartic_pair_middle_model :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q r u : ℝ}
      {W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p}
      {N : ℕ} [NeZero N] {i j : Fin (W.tensorPower 6).outputDim}
      {V : NativeSampleCorrelation (fun _ : Fin 4 => 1) 3 q
        Finset.univ (fun z : Fin 4 → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => (W.tensorPower 6).quarticAntisymmetric i j (fun k => ((z k).val : ℤ)))}
      (R : NativePolynomialOrbitFactors (pi V.quarticPairModels)
        V.quarticPairPolynomial (piFrequency V.quarticPairFrequencies)
        (fun _ : Fin 4 => (N : ℝ)) r)
      [TopologicalSpace (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]
      [T2Space (ℝ ⊗[ℚ] V.QuarticPairAlgebra)]
      [TopologicalSpace (ℝ ⊗[ℚ]
        (pi V.quarticPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ]
        (pi V.quarticPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ]
        (pi V.quarticPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra)]
      [T2Space (ℝ ⊗[ℚ]
        (pi V.quarticPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra)],
      0 ≤ r → 0 ≤ u → R.HasOuterValueControl u → ∀ y : Fin 4 → ℤ,
      (∀ k, |(y k : ℝ)| ≤ (N : ℝ)) →
      ∃ M : R.FrozenMiddleRealization (R.slowValue y) (R.rationalValue y)
          ((tensorPowerBudget 6 p + q + r + u + C) ^ C),
        (∀ k out, (M.quarticPairMiddleTest k out).ComplexityLE ((tensorPowerBudget 6 p + q + r + u + C) ^ C)) ∧
        (∀ k out x, (M.quarticPairMiddleTest k out).eval x = R.quarticPairAnchoredVector y k out x) := by
  obtain ⟨a, _, hmodel⟩ := exists_native_frozen_middle_realization 4
  let X : Polynomial ℕ := Polynomial.X
  let B := 4 * (X + 1) + (X + (X + 2) ^ 2 + 3) + 6
  let T := (B + 2) ^ 2 + B + (B + (B ^ 2 + B + 3) ^ 2) + B ^ 2 + 4 + X + 4
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (T + (T + Polynomial.C a) ^ a + 4)
  refine ⟨C, hC, ?_⟩
  intro p q r u W N _ i j V R _ _ _ _ _ _ _ _ hr hu houter y hy
  have hW : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hp : 0 ≤ tensorPowerBudget 6 p := hW.trans (tensorPowerBudget_bounds 6 hW).1
  have hq : 0 ≤ q := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  let v := tensorPowerBudget 6 p + q + r + u
  let b := 4 * (v + 1) + raisedNiltestBudget v + 6
  let t := productNiltestBudget b + v + 4
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hpqv : tensorPowerBudget 6 p + q ≤ v := by dsimp [v]; linarith
  have hb : 0 ≤ b := by dsimp [b, raisedNiltestBudget]; positivity
  have hprod : 0 ≤ productNiltestBudget b := by
    unfold productNiltestBudget productObservableLipBudget
    positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hrt : r ≤ t := by dsimp [t, v]; linarith
  have hut : u ≤ t := by dsimp [t, v]; linarith
  have hBt : quarticPairBudget (tensorPowerBudget 6 p) q ≤ b := by
    dsimp [quarticPairBudget, b, raisedNiltestBudget]
    gcongr
  have hB0 : 0 ≤ quarticPairBudget (tensorPowerBudget 6 p) q :=
    (by norm_num : (0 : ℝ) ≤ 6).trans V.quarticPairBudget_six_le
  have hprodmono : productNiltestBudget (quarticPairBudget (tensorPowerBudget 6 p) q) ≤ productNiltestBudget b :=
    productNiltestBudget_mono hB0 hBt
  have htest : productNiltestBudget (quarticPairBudget (tensorPowerBudget 6 p) q) ≤ t :=
    hprodmono.trans (by dsimp [t]; linarith)
  have hsum : t + (t + a) ^ a + 4 ≤ (tensorPowerBudget 6 p + q + r + u + C) ^ C := by
    simpa [X, B, T, t, b, v, raisedNiltestBudget, productNiltestBudget,
      productObservableLipBudget, Polynomial.eval₂_pow] using hbudget v hv
  have hcost : (t + a) ^ a ≤ (tensorPowerBudget 6 p + q + r + u + C) ^ C := by linarith
  have hN : ∀ _k : Fin 4, (0 : ℝ) < N := fun _ => Nat.cast_pos.mpr (NeZero.pos N)
  obtain ⟨m, hm, hmb, hrat, hslow⟩ := houter
  obtain ⟨M⟩ := @hmodel V.QuarticPairAlgebra (Fin 4) _ _ _ _ _ _ _
    (pi V.quarticPairModels) _ _ _ t (R.mono hrt hN)
    (inferInstanceAs (TopologicalSpace (ℝ ⊗[ℚ]
      (pi V.quarticPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra)))
    (inferInstanceAs (IsTopologicalAddGroup (ℝ ⊗[ℚ]
      (pi V.quarticPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra)))
    (inferInstanceAs (ContinuousSMul ℝ (ℝ ⊗[ℚ]
      (pi V.quarticPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra)))
    (inferInstanceAs (T2Space (ℝ ⊗[ℚ]
      (pi V.quarticPairModels).filtration.gradedRefiltrationSubalgebra R.subalgebra))) ht
    (V.quarticPairNiltest_complexity.mono htest).1
    m hm (hmb.trans (Real.exp_le_exp.mpr hut)) (R.slowValue y) (R.rationalValue y)
    (fun k => (hslow y hy k).trans (Real.exp_le_exp.mpr hut)) (hrat y)
  rcases M with ⟨D', hD'F, hD', hinc, orbit, hzero, heval, f, hf, K, hK, hLip⟩
  let M' : R.FrozenMiddleRealization (R.slowValue y) (R.rationalValue y) ((t + a) ^ a) :=
    ⟨D', hD'F, hD', hinc, orbit, hzero, heval, f, hf, K, hK, hLip⟩
  refine ⟨M'.mono hcost, ?_, ?_⟩
  · intro k out
    exact (M'.quarticPairMiddleTest_complexity (by positivity) k out).mono
      ((by linarith : productNiltestBudget (quarticPairBudget (tensorPowerBudget 6 p) q) + (t + a) ^ a + 4 ≤
        t + (t + a) ^ a + 4).trans hsum)
  · intro k out x
    exact (M'.mono hcost).quarticPairMiddleTest_eval k out x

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
  {W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p} {i j : Fin (W.tensorPower 6).outputDim}
  {V : NativeSampleCorrelation (fun _ : Fin 4 => 1) 3 q
    Finset.univ (fun z : Fin 4 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => (W.tensorPower 6).quarticAntisymmetric i j (fun k => ((z k).val : ℤ)))}
  (R : NativePolynomialOrbitFactors (pi V.quarticPairModels)
    V.quarticPairPolynomial (piFrequency V.quarticPairFrequencies)
    (fun _ : Fin 4 => (N : ℝ)) r)

theorem quarticPairAnchoredVector_norm (y : Fin 4 → ℤ) (k : Fin 2)
    (out : Fin W.outputDim) (x : Fin 4 → ℤ) : ‖R.quarticPairAnchoredVector y k out x‖ ≤ 1 :=
  W.vertical.norm out _

theorem select_quartic_pair_local_partition {b c : ℝ}
    (hlocal : R.HasQuarticPairLocalApproximation b) (hred : R.HasQuarticPairFrozenReduction c) :
    ∃ P : ℕ, 0 < P ∧ (P : ℝ) ≤ Real.exp b ∧
      ∀ {I : Type*} [Fintype I] (B : Finset (ZMod N))
        (A : I → (Fin 4 → ZMod N) → ℝ) {ρ : ℝ}, 0 ≤ ρ →
        (∀ j x, 0 ≤ A j x) → (∀ x, ∑ j, A j x = 1) →
        (∀ j x y, (∀ i, x i ∉ B) → (∀ i, y i ∉ B) → 0 < A j x → 0 < A j y →
          (∀ i, (P : ℤ) ∣ ((x i).val : ℤ) - (y i).val) ∧
          (∀ i, |((x i).val : ℝ) - (y i).val| ≤ (N : ℝ) * ρ)) →
        ∃ y : I → (Fin 4 → ZMod N),
          (∀ j, NativeIntegerVectorEquivalence 3 c
            (R.quarticPairAnchoredVector (fun i => ((y j i).val : ℤ)) 0)
            (R.quarticPairAnchoredVector (fun i => ((y j i).val : ℤ)) 1)) ∧
          ∀ (k : Fin 2) (out : Fin W.outputDim),
            (𝔼 x : Fin 4 → ZMod N,
              ∑ j, A j x * ‖W.eval out
                (quarticInput ((x (![0, 1] k)).val : ℤ) ![((x (![1, 0] k)).val : ℤ), ((x 2).val : ℤ), ((x 3).val : ℤ)]) -
                  R.quarticPairAnchoredVector (fun i => ((y j i).val : ℤ)) k out
                    (fun i => ((x i).val : ℤ))‖) ≤
              Real.exp b * ρ + 8 * B.card / N := by
  classical
  obtain ⟨P, hP, hPb, hmodel⟩ := hlocal
  refine ⟨P, hP, hPb, ?_⟩
  intro I _ B A ρ hρ hA hsum hcells
  let v := fun (x : Fin 4 → ZMod N) (i : Fin 4) => ((x i).val : ℤ)
  have hv (x : Fin 4 → ZMod N) (i : Fin 4) : |(v x i : ℝ)| ≤ (N : ℝ) := by
    simp only [v, Int.cast_natCast]
    rw [abs_of_nonneg (Nat.cast_nonneg ((x i).val))]
    exact Nat.cast_le.mpr (x i).val_lt.le
  have hchoose (j : I) : ∃ y : Fin 4 → ZMod N,
      ∀ x, (∀ i, x i ∉ B) → 0 < A j x → (∀ i, y i ∉ B) ∧ 0 < A j y := by
    by_cases h : ∃ y, (∀ i, y i ∉ B) ∧ 0 < A j y
    · obtain ⟨y, hy⟩ := h
      exact ⟨y, fun _ _ _ => hy⟩
    · exact ⟨0, fun x hx hAx => False.elim (h ⟨x, hx, hAx⟩)⟩
  choose y hy using hchoose
  refine ⟨y, fun j => R.quarticPairFrozenEquivalence_at hred (v (y j)) (hv (y j)), ?_⟩
  intro k out
  let F := fun x : Fin 4 → ZMod N => W.eval out (quarticInput (v x (![0, 1] k)) ![v x (![1, 0] k), v x 2, v x 3])
  let G := fun j (x : Fin 4 → ZMod N) => R.quarticPairAnchoredVector (v (y j)) k out (v x)
  let E := coordinateExceptional (ι := Fin 4) B
  have hpoint (j : I) (x : Fin 4 → ZMod N) (hx : x ∉ E) (hAx : 0 < A j x) :
      ‖F x - G j x‖ ≤ Real.exp b * ρ := by
    have hx' := (not_mem_coordinateExceptional B x).mp hx
    obtain ⟨hy', hAy⟩ := hy j x hx' hAx
    obtain ⟨hres, hnear⟩ := hcells j x (y j) hx' hy' hAx hAy
    exact hmodel (v (y j)) (hv (y j)) k out (v x) ρ hρ (hv x) hres
      (by simpa only [v, Int.cast_natCast] using hnear)
  have herr := weighted_partition_mean_error E A G F
    (mul_nonneg (Real.exp_nonneg b) hρ) hA hsum
    (fun j x => R.quarticPairAnchoredVector_norm _ _ _ _)
    (fun x => W.norm_eval out _) (fun j x hx hAx => hpoint j x hx hAx)
  have hdensity : (E.card : ℝ) / Fintype.card (Fin 4 → ZMod N) ≤ 4 * (B.card : ℝ) / N := by
    simpa only [Fintype.card_fin, ZMod.card, Nat.cast_ofNat] using
      coordinateExceptional_density_le (ι := Fin 4) B
  have herr' : (𝔼 x : Fin 4 → ZMod N, ∑ j, A j x * ‖F x - G j x‖) ≤
      Real.exp b * ρ + 2 * ((E.card : ℝ) / Fintype.card (Fin 4 → ZMod N)) := by
    simpa only [mul_div_assoc] using herr
  apply herr'.trans
  calc
    _ ≤ Real.exp b * ρ + 2 * (4 * (B.card : ℝ) / N) := by gcongr
    _ = _ := by ring

end NativePolynomialOrbitFactors

theorem exists_quartic_pair_local_partition (a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q r b c t : ℝ}
      {W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p}
      {N : ℕ} [NeZero N] {i j : Fin (W.tensorPower 6).outputDim}
      {V : NativeSampleCorrelation (fun _ : Fin 4 => 1) 3 q
        Finset.univ (fun z : Fin 4 → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => (W.tensorPower 6).quarticAntisymmetric i j (fun k => ((z k).val : ℤ)))}
      (R : NativePolynomialOrbitFactors (pi V.quarticPairModels)
        V.quarticPairPolynomial (piFrequency V.quarticPairFrequencies)
        (fun _ : Fin 4 => (N : ℝ)) r),
      R.HasQuarticPairLocalApproximation b → R.HasQuarticPairFrozenReduction c →
      0 ≤ t → b ≤ t → c ≤ t → ∀ {ρ : ℝ}, 0 < ρ → 1 / ρ ≤ Real.exp ((t + 2) ^ a) →
      ∃ P : ℕ, ∃ hP : 0 < P,
        letI : NeZero P := ⟨hP.ne'⟩
        (P : ℝ) ≤ Real.exp ((t + C) ^ C) ∧
        ∃ n : ℕ, 0 < n ∧
          (Fintype.card (Fin 4 → Fin n × ZMod P) : ℝ) ≤ Real.exp ((t + C) ^ C) ∧
          ∃ A : (Fin n × ZMod P) → ZMod N → ℝ,
            (∀ j, PositiveCyclicNiltest.{0} 1 N ((t + C) ^ C) (A j)) ∧
            (∀ x, ∑ j, A j x = 1) ∧
            ∃ y : (Fin 4 → Fin n × ZMod P) → (Fin 4 → ZMod N),
              (∀ j, NativeIntegerVectorEquivalence 3 ((t + C) ^ C)
                (R.quarticPairAnchoredVector (fun i => ((y j i).val : ℤ)) 0)
                (R.quarticPairAnchoredVector (fun i => ((y j i).val : ℤ)) 1)) ∧
              ∀ (k : Fin 2) (out : Fin W.outputDim),
                (𝔼 x : Fin 4 → ZMod N,
                  ∑ j, (∏ i, A (j i) (x i) : ℝ) * ‖W.eval out
                    (quarticInput ((x (![0, 1] k)).val : ℤ) ![((x (![1, 0] k)).val : ℤ), ((x 2).val : ℤ), ((x 3).val : ℤ)]) -
                      R.quarticPairAnchoredVector (fun i => ((y j i).val : ℤ)) k out
                        (fun i => ((x i).val : ℤ))‖) ≤
                  Real.exp (t + 60) * (ρ + 1 / N) := by
  obtain ⟨B, _, hpartition⟩ := exists_interval_residue_partition a
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (X + 60 + 4 * (X + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro p q r b c t W N _ i j V R hlocal hred ht hbt hct ρ hρ hprec
  obtain ⟨P, hP, hPb, hselect⟩ := R.select_quartic_pair_local_partition hlocal hred
  let : NeZero P := ⟨hP.ne'⟩
  have hPt : (P : ℝ) ≤ Real.exp t := hPb.trans (Real.exp_le_exp.mpr hbt)
  obtain ⟨n, hn, hcard, A, hA, hsum, hdiam⟩ := hpartition N P ht hPt hρ hprec
  have htotal : t + 60 + 4 * (t + B) ^ B ≤ (t + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget t ht
  have hpow : 0 ≤ (t + B) ^ B := by positivity
  have htC : t ≤ (t + C) ^ C := by linarith
  have hcost : (t + B) ^ B ≤ (t + C) ^ C := by linarith
  have hfour : 4 * (t + B) ^ B ≤ (t + C) ^ C := by linarith
  let w := productPartitionWeight (fun _ : Fin 4 => A)
  let E := cyclicWrapExceptional (0 : ZMod N) ρ
  have hnonneg : ∀ i j x, 0 ≤ (fun _ : Fin 4 => A) i j x :=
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
      _ ≤ (Real.exp ((t + B) ^ B)) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 4
      _ = Real.exp (4 * (t + B) ^ B) := (Real.exp_nat_mul _ 4).symm
      _ ≤ _ := Real.exp_le_exp.mpr hfour
  · intro k out
    have hE := cyclicWrapExceptional_density_le (0 : ZMod N) hρ.le
    have hN : 0 ≤ (1 : ℝ) / N := one_div_nonneg.mpr (Nat.cast_nonneg N)
    have h60 : (60 : ℝ) ≤ Real.exp 60 := by linarith [Real.add_one_le_exp (60 : ℝ)]
    apply (herr k out).trans
    calc
      _ = Real.exp b * ρ + 8 * ((E.card : ℝ) / N) := by ring
      _ ≤ Real.exp t * ρ + 8 * (6 * ρ + 3 / N) := by gcongr
      _ ≤ Real.exp t * ρ + 8 * Real.exp t * (6 * ρ + 3 / N) := by
        gcongr
        nlinarith [Real.one_le_exp ht]
      _ = Real.exp t * (49 * ρ + 24 * (1 / N)) := by ring
      _ ≤ Real.exp t * (60 * (ρ + 1 / N)) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg t)
      _ = 60 * Real.exp t * (ρ + 1 / N) := by ring
      _ ≤ Real.exp 60 * Real.exp t * (ρ + 1 / N) := by gcongr
      _ = Real.exp (t + 60) * (ρ + 1 / N) := by rw [← Real.exp_add, add_comm 60 t]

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
  {W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p} {i j : Fin (W.tensorPower 6).outputDim}
  {V : NativeSampleCorrelation (fun _ : Fin 4 => 1) 3 q
    Finset.univ (fun z : Fin 4 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => (W.tensorPower 6).quarticAntisymmetric i j (fun k => ((z k).val : ℤ)))}

structure NativeQuarticPairPartition
    (R : NativePolynomialOrbitFactors (pi V.quarticPairModels)
      V.quarticPairPolynomial (piFrequency V.quarticPairFrequencies)
      (fun _ : Fin 4 => (N : ℝ)) r) (b ε : ℝ) where
  I : Type
  [finite : Fintype I]
  card_bound : (Fintype.card (Fin 4 → I) : ℝ) ≤ Real.exp b
  weight : I → ZMod N → ℝ
  positive : ∀ j, PositiveCyclicNiltest.{0} 1 N b (weight j)
  total : ∀ x, ∑ j, weight j x = 1
  anchor : (Fin 4 → I) → (Fin 4 → ZMod N)
  equivalence : ∀ j, NativeIntegerVectorEquivalence 3 b
    (R.quarticPairAnchoredVector (fun k => ((anchor j k).val : ℤ)) 0)
    (R.quarticPairAnchoredVector (fun k => ((anchor j k).val : ℤ)) 1)
  weighted_approximation : ∀ (k : Fin 2) (out : Fin W.outputDim),
    (𝔼 x : Fin 4 → ZMod N,
      ∑ j, (∏ l, weight (j l) (x l) : ℝ) * ‖W.eval out
        (quarticInput ((x (![0, 1] k)).val : ℤ) ![((x (![1, 0] k)).val : ℤ), ((x 2).val : ℤ), ((x 3).val : ℤ)]) -
          R.quarticPairAnchoredVector (fun l => ((anchor j l).val : ℤ)) k out
            (fun l => ((x l).val : ℤ))‖) ≤ ε

attribute [local instance] NativeQuarticPairPartition.finite

noncomputable def NativeQuarticPairPartition.mono
    {R : NativePolynomialOrbitFactors (pi V.quarticPairModels)
      V.quarticPairPolynomial (piFrequency V.quarticPairFrequencies)
      (fun _ : Fin 4 => (N : ℝ)) r} {a b ε δ : ℝ}
    (P : NativeQuarticPairPartition R a ε) (hab : a ≤ b) (hεδ : ε ≤ δ) : NativeQuarticPairPartition R b δ :=
  { P with
    card_bound := P.card_bound.trans (Real.exp_le_exp.mpr hab)
    positive := fun j => (P.positive j).mono le_rfl hab
    equivalence := fun j => (P.equivalence j).mono hab
    weighted_approximation := fun k out => (P.weighted_approximation k out).trans hεδ }

end Data

theorem exists_quartic_pair_precise_partition :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q r b c t e : ℝ}
      {W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p}
      {N : ℕ} [NeZero N] {i j : Fin (W.tensorPower 6).outputDim}
      {V : NativeSampleCorrelation (fun _ : Fin 4 => 1) 3 q
        Finset.univ (fun z : Fin 4 → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => (W.tensorPower 6).quarticAntisymmetric i j (fun k => ((z k).val : ℤ)))}
      (R : NativePolynomialOrbitFactors (pi V.quarticPairModels)
        V.quarticPairPolynomial (piFrequency V.quarticPairFrequencies)
        (fun _ : Fin 4 => (N : ℝ)) r),
      R.HasQuarticPairLocalApproximation b → R.HasQuarticPairFrozenReduction c →
      0 ≤ t → 0 ≤ e → b ≤ t → c ≤ t → Real.exp ((t + e + C) ^ C) ≤ (N : ℝ) →
      Nonempty (NativeQuarticPairPartition R ((t + e + C) ^ C) (Real.exp (-e))) := by
  obtain ⟨A, _, hpartition⟩ := exists_quartic_pair_local_partition 2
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
  have herror : Real.exp (u + 60) * (ρ + 1 / N) ≤ Real.exp (-e) := by
    calc
      _ ≤ Real.exp (u + 60) * (2 * ρ) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
      _ = 2 * Real.exp (60 - u) := by
        dsimp [ρ]
        rw [← mul_assoc, mul_comm (Real.exp (u + 60)) 2, mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ 2 * (Real.exp (-e) / 2) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply (Real.exp_le_exp.mpr (show 60 - u ≤ -e - 1 by dsimp [u]; linarith)).trans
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
    weighted_approximation := fun k out => (herr k out).trans herror }⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.MixedPairPartitionKernel
noncomputable section
namespace OAI

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped BigOperators

theorem norm_unit_prod_sub_prod_le_sum {I : Type*} (S : Finset I) (f g : I → ℂ)
    (hf : ∀ i ∈ S, ‖f i‖ ≤ 1) (hg : ∀ i ∈ S, ‖g i‖ ≤ 1) :
    ‖(∏ i ∈ S, f i) - ∏ i ∈ S, g i‖ ≤ ∑ i ∈ S, ‖f i - g i‖ := by
  classical
  revert hf hg
  induction S using Finset.induction_on with
  | empty => intro _ _; simp
  | @insert i S hi ih =>
    intro hf hg
    have hrec := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      (fun j hj => hg j (Finset.mem_insert_of_mem hj))
    have hprod : ‖∏ j ∈ S, g j‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
        (fun j hj => hg j (Finset.mem_insert_of_mem hj))
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    calc
      _ = ‖f i * ((∏ j ∈ S, f j) - ∏ j ∈ S, g j) +
          (f i - g i) * ∏ j ∈ S, g j‖ := by congr 1; ring
      _ ≤ ‖f i‖ * ‖(∏ j ∈ S, f j) - ∏ j ∈ S, g j‖ +
          ‖f i - g i‖ * ‖∏ j ∈ S, g j‖ := by
        simpa only [norm_mul] using norm_add_le
          (f i * ((∏ j ∈ S, f j) - ∏ j ∈ S, g j)) ((f i - g i) * ∏ j ∈ S, g j)
      _ ≤ ‖(∏ j ∈ S, f j) - ∏ j ∈ S, g j‖ + ‖f i - g i‖ :=
        add_le_add (mul_le_of_le_one_left (norm_nonneg _) (hf i (Finset.mem_insert_self _ _)))
          (mul_le_of_le_one_right (norm_nonneg _) hprod)
      _ ≤ _ := by linarith

theorem norm_cubic_pair_product_sub_le (a b c d A B C D : ℂ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (hC : ‖C‖ ≤ 1) (hD : ‖D‖ ≤ 1) :
    ‖(star a * b) * (star c * d) - (star A * B) * (star C * D)‖ ≤
      ‖a - A‖ + ‖b - B‖ + ‖c - C‖ + ‖d - D‖ := by
  have h := norm_unit_prod_sub_prod_le_sum Finset.univ ![star a, b, star c, d] ![star A, B, star C, D]
    (by intro k _; fin_cases k
        · simpa using ha
        · simpa using hb
        · simpa using hc
        · simpa using hd)
    (by intro k _; fin_cases k
        · simpa using hA
        · simpa using hB
        · simpa using hC
        · simpa using hD)
  rw [Fin.prod_univ_four, Fin.prod_univ_four, Fin.sum_univ_four] at h
  change ‖star a * b * star c * d - star A * B * star C * D‖ ≤
    ‖star a - star A‖ + ‖b - B‖ + ‖star c - star C‖ + ‖d - D‖ at h
  rw [← star_sub, ← star_sub, norm_star, norm_star] at h
  simpa only [mul_assoc] using h

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

variable {p q r : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p} {i j : Fin W.outputDim × Fin W.outputDim} {shift : ℤ}
  {V : NativeSampleCorrelation (fun _ : Fin 3 => 1) 2 q
    Finset.univ (fun z : Fin 3 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => W.cubicAntisymmetricPair i j (z 1).val (z 2).val (((z 0).val : ℤ) + shift))}

namespace NativeCubicPairPartition

attribute [local instance] NativeCubicPairPartition.finite

variable {b ε : ℝ}
  {R : NativePolynomialOrbitFactors (pi V.cubicPairModels)
    V.cubicPairPolynomial (piFrequency V.cubicPairFrequencies)
    (fun _ : Fin 3 => (N : ℝ)) r}
  (P : NativeCubicPairPartition R b ε)

noncomputable def cellWeight (a : Fin 3 → P.I) (x : Fin 3 → ZMod N) : ℝ :=
  ∏ l, P.weight (a l) (x l)

theorem cellWeight_nonneg (a : Fin 3 → P.I) (x : Fin 3 → ZMod N) : 0 ≤ P.cellWeight a x :=
  Finset.prod_nonneg (fun l _ => ((P.positive (a l)).unit_interval (x l)).1)

theorem cellWeight_total (x : Fin 3 → ZMod N) : ∑ a, P.cellWeight a x = 1 :=
  sum_productPartitionWeight (fun _ : Fin 3 => P.weight) (fun _ => P.total) x

noncomputable def cellVector (a : Fin 3 → P.I) (k : Fin 2) (out : Fin W.outputDim)
    (x : Fin 3 → ZMod N) : ℂ :=
  R.cubicPairAnchoredVector (fun l => ((P.anchor a l).val : ℤ)) k out (fun l => ((x l).val : ℤ))

theorem cellVector_norm (a : Fin 3 → P.I) (k : Fin 2) (out : Fin W.outputDim)
    (x : Fin 3 → ZMod N) : ‖P.cellVector a k out x‖ ≤ 1 :=
  R.cubicPairAnchoredVector_norm _ _ _ _

noncomputable def cellKernel (a : Fin 3 → P.I) (x : Fin 3 → ZMod N) : ℂ :=
  (star (P.cellVector a 0 i.1 x) * P.cellVector a 1 j.1 x) *
    (star (P.cellVector a 0 i.2 x) * P.cellVector a 1 j.2 x)

theorem weighted_kernel_error :
    (𝔼 x : Fin 3 → ZMod N, ∑ a, P.cellWeight a x *
      ‖W.cubicAntisymmetricPair i j (x 1).val (x 2).val (((x 0).val : ℤ) + shift) - P.cellKernel a x‖) ≤
        4 * ε := by
  let F := fun (k : Fin 2) (out : Fin W.outputDim) (x : Fin 3 → ZMod N) =>
    W.eval out (cubicTrilinearInput (x k.succ).val (x k.rev.succ).val (((x 0).val : ℤ) + shift))
  let e := fun k out a x => ‖F k out x - P.cellVector a k out x‖
  have he (k : Fin 2) (out : Fin W.outputDim) :
      (𝔼 x, ∑ a, P.cellWeight a x * e k out a x) ≤ ε :=
    P.weighted_approximation k out
  have hpoint (a : Fin 3 → P.I) (x : Fin 3 → ZMod N) :
      ‖W.cubicAntisymmetricPair i j (x 1).val (x 2).val (((x 0).val : ℤ) + shift) - P.cellKernel a x‖ ≤
        e 0 i.1 a x + e 1 j.1 a x + e 0 i.2 a x + e 1 j.2 a x :=
    norm_cubic_pair_product_sub_le _ _ _ _ _ _ _ _
      (W.norm_eval _ _) (W.norm_eval _ _) (W.norm_eval _ _) (W.norm_eval _ _)
      (P.cellVector_norm _ _ _ _) (P.cellVector_norm _ _ _ _)
      (P.cellVector_norm _ _ _ _) (P.cellVector_norm _ _ _ _)
  calc
    _ ≤ 𝔼 x, ∑ a, P.cellWeight a x *
        (e 0 i.1 a x + e 1 j.1 a x + e 0 i.2 a x + e 1 j.2 a x) :=
      Finset.expect_le_expect (fun x _ => Finset.sum_le_sum
        (fun a _ => mul_le_mul_of_nonneg_left (hpoint a x) (P.cellWeight_nonneg a x)))
    _ = (𝔼 x, ∑ a, P.cellWeight a x * e 0 i.1 a x) +
        (𝔼 x, ∑ a, P.cellWeight a x * e 1 j.1 a x) +
        (𝔼 x, ∑ a, P.cellWeight a x * e 0 i.2 a x) +
        (𝔼 x, ∑ a, P.cellWeight a x * e 1 j.2 a x) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.expect_add_distrib]
    _ ≤ ε + ε + ε + ε := add_le_add (add_le_add (add_le_add (he _ _) (he _ _)) (he _ _)) (he _ _)
    _ = _ := by ring

theorem kernel_approximation :
    (𝔼 x : Fin 3 → ZMod N,
      ‖W.cubicAntisymmetricPair i j (x 1).val (x 2).val (((x 0).val : ℤ) + shift) -
        ∑ a, (P.cellWeight a x : ℂ) * P.cellKernel a x‖) ≤ 4 * ε := by
  apply le_trans _ P.weighted_kernel_error
  exact Finset.expect_le_expect (fun x _ => norm_sub_positive_sum_le_weighted
    (fun a => P.cellWeight a x) (fun a => P.cellKernel a x) _
    (fun a => P.cellWeight_nonneg a x) (P.cellWeight_total x))

theorem exists_correlating_cell (f : (Fin 3 → ZMod N) → ℂ) {δ : ℝ}
    (hδ : 0 < δ) (hf : ∀ x, ‖f x‖ ≤ 1) (herr : 4 * ε ≤ δ / 2)
    (hcorr : δ ≤ ‖𝔼 x, f x * star
      (W.cubicAntisymmetricPair i j (x 1).val (x 2).val (((x 0).val : ℤ) + shift))‖) :
    ∃ a : Fin 3 → P.I, δ / (2 * Real.exp b) ≤
      ‖𝔼 x, f x * star ((P.cellWeight a x : ℂ) * P.cellKernel a x)‖ :=
  exists_correlating_summand_of_mean f _ (fun a x => (P.cellWeight a x : ℂ) * P.cellKernel a x)
    hδ (Real.exp_pos b) P.card_bound hf (P.kernel_approximation.trans herr) hcorr

end NativeCubicPairPartition
end Erdos3

end

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped BigOperators

theorem norm_unit_pair_products_sub_le {I : Type*} [Fintype I]
    (f g F G : I → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) (hg : ∀ i, ‖g i‖ ≤ 1)
    (hF : ∀ i, ‖F i‖ ≤ 1) (hG : ∀ i, ‖G i‖ ≤ 1) :
    ‖(∏ i, f i) * star (∏ i, g i) - (∏ i, F i) * star (∏ i, G i)‖ ≤
      (∑ i, ‖f i - F i‖) + ∑ i, ‖g i - G i‖ := by
  have hnorm (u : I → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) : ‖∏ i, u i‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hu i)
  have h := norm_unit_prod_sub_prod_le_sum Finset.univ
    ![∏ i, f i, star (∏ i, g i)] ![∏ i, F i, star (∏ i, G i)]
    (by intro k _; fin_cases k
        · exact hnorm f hf
        · change ‖star (∏ i, g i)‖ ≤ 1
          rw [norm_star]
          exact hnorm g hg)
    (by intro k _; fin_cases k
        · exact hnorm F hF
        · change ‖star (∏ i, G i)‖ ≤ 1
          rw [norm_star]
          exact hnorm G hG)
  rw [Fin.prod_univ_two, Fin.prod_univ_two, Fin.sum_univ_two] at h
  change ‖(∏ i, f i) * star (∏ i, g i) - (∏ i, F i) * star (∏ i, G i)‖ ≤
    ‖(∏ i, f i) - ∏ i, F i‖ + ‖star (∏ i, g i) - star (∏ i, G i)‖ at h
  rw [← star_sub, norm_star] at h
  exact h.trans (add_le_add
    (norm_unit_prod_sub_prod_le_sum Finset.univ f F (fun i _ => hf i) (fun i _ => hF i))
    (norm_unit_prod_sub_prod_le_sum Finset.univ g G (fun i _ => hg i) (fun i _ => hG i)))

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff
  NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

namespace NativeMultidegreeNilcharacter

variable {p : ℝ} (W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p)

noncomputable def quarticTensorIndex (i : Fin (W.tensorPower 6).outputDim) : Fin 6 → Fin W.outputDim :=
  (tensorIndexEquiv W.outputDim 6).symm i

theorem quarticTensor_eval (i : Fin (W.tensorPower 6).outputDim) (x : QuarticReplicatedIndex → ℤ) :
    (W.tensorPower 6).eval i x = ∏ l, W.eval (W.quarticTensorIndex i l) x := rfl

end NativeMultidegreeNilcharacter

variable {p q r : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (fun _ : QuarticReplicatedIndex => 1) p}
  {i j : Fin (W.tensorPower 6).outputDim}
  {V : NativeSampleCorrelation (fun _ : Fin 4 => 1) 3 q
    Finset.univ (fun z : Fin 4 → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => (W.tensorPower 6).quarticAntisymmetric i j (fun k => ((z k).val : ℤ)))}

namespace NativeQuarticPairPartition

attribute [local instance] NativeQuarticPairPartition.finite

variable {b ε : ℝ}
  {R : NativePolynomialOrbitFactors (pi V.quarticPairModels)
    V.quarticPairPolynomial (piFrequency V.quarticPairFrequencies)
    (fun _ : Fin 4 => (N : ℝ)) r}
  (P : NativeQuarticPairPartition R b ε)

noncomputable def cellWeight (a : Fin 4 → P.I) (x : Fin 4 → ZMod N) : ℝ :=
  ∏ l, P.weight (a l) (x l)

theorem cellWeight_nonneg (a : Fin 4 → P.I) (x : Fin 4 → ZMod N) : 0 ≤ P.cellWeight a x :=
  Finset.prod_nonneg (fun l _ => ((P.positive (a l)).unit_interval (x l)).1)

theorem cellWeight_total (x : Fin 4 → ZMod N) : ∑ a, P.cellWeight a x = 1 :=
  sum_productPartitionWeight (fun _ : Fin 4 => P.weight) (fun _ => P.total) x

noncomputable def cellVector (a : Fin 4 → P.I) (k : Fin 2) (out : Fin W.outputDim)
    (x : Fin 4 → ZMod N) : ℂ :=
  R.quarticPairAnchoredVector (fun l => ((P.anchor a l).val : ℤ)) k out (fun l => ((x l).val : ℤ))

theorem cellVector_norm (a : Fin 4 → P.I) (k : Fin 2) (out : Fin W.outputDim)
    (x : Fin 4 → ZMod N) : ‖P.cellVector a k out x‖ ≤ 1 :=
  R.quarticPairAnchoredVector_norm _ _ _ _

noncomputable def cellKernel (a : Fin 4 → P.I) (x : Fin 4 → ZMod N) : ℂ :=
  (∏ l, P.cellVector a 0 (W.quarticTensorIndex i l) x) *
    star (∏ l, P.cellVector a 1 (W.quarticTensorIndex j l) x)

theorem weighted_kernel_error :
    (𝔼 x : Fin 4 → ZMod N, ∑ a, P.cellWeight a x *
      ‖(W.tensorPower 6).quarticAntisymmetric i j (fun k => ((x k).val : ℤ)) - P.cellKernel a x‖) ≤
        12 * ε := by
  let F := fun (k : Fin 2) (out : Fin W.outputDim) (x : Fin 4 → ZMod N) =>
    W.eval out (quarticInput ((x (![0, 1] k)).val : ℤ)
      ![((x (![1, 0] k)).val : ℤ), ((x 2).val : ℤ), ((x 3).val : ℤ)])
  let e := fun k out a x => ‖F k out x - P.cellVector a k out x‖
  have he (k : Fin 2) (out : Fin W.outputDim) :
      (𝔼 x, ∑ a, P.cellWeight a x * e k out a x) ≤ ε := P.weighted_approximation k out
  have hpoint (a : Fin 4 → P.I) (x : Fin 4 → ZMod N) :
      ‖(W.tensorPower 6).quarticAntisymmetric i j (fun k => ((x k).val : ℤ)) - P.cellKernel a x‖ ≤
        (∑ l, e 0 (W.quarticTensorIndex i l) a x) + ∑ l, e 1 (W.quarticTensorIndex j l) a x := by
    change ‖(∏ l, F 0 (W.quarticTensorIndex i l) x) * star (∏ l, F 1 (W.quarticTensorIndex j l) x) -
      (∏ l, P.cellVector a 0 (W.quarticTensorIndex i l) x) *
        star (∏ l, P.cellVector a 1 (W.quarticTensorIndex j l) x)‖ ≤ _
    exact norm_unit_pair_products_sub_le _ _ _ _
      (fun _ => W.norm_eval _ _) (fun _ => W.norm_eval _ _)
      (fun _ => P.cellVector_norm _ _ _ _) (fun _ => P.cellVector_norm _ _ _ _)
  have hsum (E : Fin 6 → (Fin 4 → P.I) → (Fin 4 → ZMod N) → ℝ) :
      (𝔼 x, ∑ a, P.cellWeight a x * ∑ l, E l a x) =
        ∑ l, 𝔼 x, ∑ a, P.cellWeight a x * E l a x := by
    calc
      _ = 𝔼 x, ∑ l, ∑ a, P.cellWeight a x * E l a x := by
        apply Finset.expect_congr rfl
        intro x _
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
      _ = _ := Finset.expect_sum_comm _ _ _
  calc
    _ ≤ 𝔼 x, ∑ a, P.cellWeight a x *
        ((∑ l, e 0 (W.quarticTensorIndex i l) a x) + ∑ l, e 1 (W.quarticTensorIndex j l) a x) :=
      Finset.expect_le_expect (fun x _ => Finset.sum_le_sum
        (fun a _ => mul_le_mul_of_nonneg_left (hpoint a x) (P.cellWeight_nonneg a x)))
    _ = (∑ l, 𝔼 x, ∑ a, P.cellWeight a x * e 0 (W.quarticTensorIndex i l) a x) +
        ∑ l, 𝔼 x, ∑ a, P.cellWeight a x * e 1 (W.quarticTensorIndex j l) a x := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.expect_add_distrib]
      rw [hsum, hsum]
    _ ≤ (∑ _l : Fin 6, ε) + ∑ _l : Fin 6, ε :=
      add_le_add (Finset.sum_le_sum (fun l _ => he _ _)) (Finset.sum_le_sum (fun l _ => he _ _))
    _ = _ := by simp; ring

theorem kernel_approximation :
    (𝔼 x : Fin 4 → ZMod N,
      ‖(W.tensorPower 6).quarticAntisymmetric i j (fun k => ((x k).val : ℤ)) -
        ∑ a, (P.cellWeight a x : ℂ) * P.cellKernel a x‖) ≤ 12 * ε := by
  apply le_trans _ P.weighted_kernel_error
  exact Finset.expect_le_expect (fun x _ => norm_sub_positive_sum_le_weighted
    (fun a => P.cellWeight a x) (fun a => P.cellKernel a x) _
    (fun a => P.cellWeight_nonneg a x) (P.cellWeight_total x))

theorem exists_correlating_cell (f : (Fin 4 → ZMod N) → ℂ) {δ : ℝ}
    (hδ : 0 < δ) (hf : ∀ x, ‖f x‖ ≤ 1) (herr : 12 * ε ≤ δ / 2)
    (hcorr : δ ≤ ‖𝔼 x, f x * star
      ((W.tensorPower 6).quarticAntisymmetric i j (fun k => ((x k).val : ℤ)))‖) :
    ∃ a : Fin 4 → P.I, δ / (2 * Real.exp b) ≤
      ‖𝔼 x, f x * star ((P.cellWeight a x : ℂ) * P.cellKernel a x)‖ :=
  exists_correlating_summand_of_mean f _ (fun a x => (P.cellWeight a x : ℂ) * P.cellKernel a x)
    hδ (Real.exp_pos b) P.card_bound hf (P.kernel_approximation.trans herr) hcorr

end NativeQuarticPairPartition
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

variable {n m : ℕ} {p q r : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p}
  {i j : Fin (W.tensorPower m).outputDim}
  {V : NativeSampleCorrelation (fun _ : Fin (n + 2) => 1) (n + 1) q
    Finset.univ (fun z : Fin (n + 2) → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => (W.tensorPower m).mixedAntisymmetric i j (fun k => ((z k).val : ℤ)))}

namespace NativeMixedPairPartition

attribute [local instance] NativeMixedPairPartition.finite

variable {b ε : ℝ}
  {R : NativePolynomialOrbitFactors (pi V.mixedPairModels)
    V.mixedPairPolynomial (piFrequency V.mixedPairFrequencies)
    (fun _ : Fin (n + 2) => (N : ℝ)) r}
  (P : NativeMixedPairPartition R b ε)

noncomputable def cellWeight (a : Fin (n + 2) → P.I) (x : Fin (n + 2) → ZMod N) : ℝ :=
  ∏ l, P.weight (a l) (x l)

theorem cellWeight_nonneg (a : Fin (n + 2) → P.I) (x : Fin (n + 2) → ZMod N) : 0 ≤ P.cellWeight a x :=
  Finset.prod_nonneg (fun l _ => ((P.positive (a l)).unit_interval (x l)).1)

theorem cellWeight_total (x : Fin (n + 2) → ZMod N) : ∑ a, P.cellWeight a x = 1 :=
  sum_productPartitionWeight (fun _ : Fin (n + 2) => P.weight) (fun _ => P.total) x

noncomputable def cellVector (a : Fin (n + 2) → P.I) (k : Fin 2) (out : Fin W.outputDim)
    (x : Fin (n + 2) → ZMod N) : ℂ :=
  R.mixedPairAnchoredVector (fun l => ((P.anchor a l).val : ℤ)) k out (fun l => ((x l).val : ℤ))

theorem cellVector_norm (a : Fin (n + 2) → P.I) (k : Fin 2) (out : Fin W.outputDim)
    (x : Fin (n + 2) → ZMod N) : ‖P.cellVector a k out x‖ ≤ 1 :=
  R.mixedPairAnchoredVector_norm _ _ _ _

noncomputable def cellKernel (a : Fin (n + 2) → P.I) (x : Fin (n + 2) → ZMod N) : ℂ :=
  (∏ l, P.cellVector a 0 ((tensorIndexEquiv W.outputDim m).symm i l) x) *
    star (∏ l, P.cellVector a 1 ((tensorIndexEquiv W.outputDim m).symm j l) x)

theorem weighted_kernel_error :
    (𝔼 x : Fin (n + 2) → ZMod N, ∑ a, P.cellWeight a x *
      ‖(W.tensorPower m).mixedAntisymmetric i j (fun k => ((x k).val : ℤ)) - P.cellKernel a x‖) ≤
        2 * (m : ℝ) * ε := by
  let F := fun (k : Fin 2) (out : Fin W.outputDim) (x : Fin (n + 2) → ZMod N) =>
    W.eval out (mixedSlotInput ((x (![0, 1] k)).val : ℤ) ((x (![1, 0] k)).val : ℤ) (fun l => ((x l.succ.succ).val : ℤ)))
  let e := fun k out a x => ‖F k out x - P.cellVector a k out x‖
  have he (k : Fin 2) (out : Fin W.outputDim) :
      (𝔼 x, ∑ a, P.cellWeight a x * e k out a x) ≤ ε := P.weighted_approximation k out
  have hpoint (a : Fin (n + 2) → P.I) (x : Fin (n + 2) → ZMod N) :
      ‖(W.tensorPower m).mixedAntisymmetric i j (fun k => ((x k).val : ℤ)) - P.cellKernel a x‖ ≤
        (∑ l, e 0 ((tensorIndexEquiv W.outputDim m).symm i l) a x) + ∑ l, e 1 ((tensorIndexEquiv W.outputDim m).symm j l) a x := by
    change ‖(∏ l, F 0 ((tensorIndexEquiv W.outputDim m).symm i l) x) * star (∏ l, F 1 ((tensorIndexEquiv W.outputDim m).symm j l) x) -
      (∏ l, P.cellVector a 0 ((tensorIndexEquiv W.outputDim m).symm i l) x) *
        star (∏ l, P.cellVector a 1 ((tensorIndexEquiv W.outputDim m).symm j l) x)‖ ≤ _
    exact norm_unit_pair_products_sub_le _ _ _ _
      (fun _ => W.norm_eval _ _) (fun _ => W.norm_eval _ _)
      (fun _ => P.cellVector_norm _ _ _ _) (fun _ => P.cellVector_norm _ _ _ _)
  have hsum (E : Fin m → (Fin (n + 2) → P.I) → (Fin (n + 2) → ZMod N) → ℝ) :
      (𝔼 x, ∑ a, P.cellWeight a x * ∑ l, E l a x) =
        ∑ l, 𝔼 x, ∑ a, P.cellWeight a x * E l a x := by
    calc
      _ = 𝔼 x, ∑ l, ∑ a, P.cellWeight a x * E l a x := by
        apply Finset.expect_congr rfl
        intro x _
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
      _ = _ := Finset.expect_sum_comm _ _ _
  calc
    _ ≤ 𝔼 x, ∑ a, P.cellWeight a x *
        ((∑ l, e 0 ((tensorIndexEquiv W.outputDim m).symm i l) a x) + ∑ l, e 1 ((tensorIndexEquiv W.outputDim m).symm j l) a x) :=
      Finset.expect_le_expect (fun x _ => Finset.sum_le_sum
        (fun a _ => mul_le_mul_of_nonneg_left (hpoint a x) (P.cellWeight_nonneg a x)))
    _ = (∑ l, 𝔼 x, ∑ a, P.cellWeight a x * e 0 ((tensorIndexEquiv W.outputDim m).symm i l) a x) +
        ∑ l, 𝔼 x, ∑ a, P.cellWeight a x * e 1 ((tensorIndexEquiv W.outputDim m).symm j l) a x := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.expect_add_distrib]
      rw [hsum, hsum]
    _ ≤ (∑ _l : Fin m, ε) + ∑ _l : Fin m, ε :=
      add_le_add (Finset.sum_le_sum (fun l _ => he _ _)) (Finset.sum_le_sum (fun l _ => he _ _))
    _ = _ := by simp; ring

theorem kernel_approximation :
    (𝔼 x : Fin (n + 2) → ZMod N,
      ‖(W.tensorPower m).mixedAntisymmetric i j (fun k => ((x k).val : ℤ)) -
        ∑ a, (P.cellWeight a x : ℂ) * P.cellKernel a x‖) ≤ 2 * (m : ℝ) * ε := by
  apply le_trans _ P.weighted_kernel_error
  exact Finset.expect_le_expect (fun x _ => norm_sub_positive_sum_le_weighted
    (fun a => P.cellWeight a x) (fun a => P.cellKernel a x) _
    (fun a => P.cellWeight_nonneg a x) (P.cellWeight_total x))

theorem exists_correlating_cell (f : (Fin (n + 2) → ZMod N) → ℂ) {δ : ℝ}
    (hδ : 0 < δ) (hf : ∀ x, ‖f x‖ ≤ 1) (herr : 2 * (m : ℝ) * ε ≤ δ / 2)
    (hcorr : δ ≤ ‖𝔼 x, f x * star
      ((W.tensorPower m).mixedAntisymmetric i j (fun k => ((x k).val : ℤ)))‖) :
    ∃ a : Fin (n + 2) → P.I, δ / (2 * Real.exp b) ≤
      ‖𝔼 x, f x * star ((P.cellWeight a x : ℂ) * P.cellKernel a x)‖ :=
  exists_correlating_summand_of_mean f _ (fun a x => (P.cellWeight a x : ℂ) * P.cellKernel a x)
    hδ (Real.exp_pos b) P.card_bound hf (P.kernel_approximation.trans herr) hcorr

end NativeMixedPairPartition
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeResidualCrossInduction
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem norm_fourierCoeff_le_gowers_two {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) (χ : AddChar G ℂ) : ‖finiteFourierCoeff f χ‖ ≤ gowersNorm 2 f := by
  classical
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (gowersNorm_nonneg 1 f)
    (by norm_num : (4 : ℕ) ≠ 0)).mp
  rw [gowersNorm_two_fourier]
  exact Finset.single_le_sum (fun ψ _ => pow_nonneg (norm_nonneg _) 4) (Finset.mem_univ χ)

theorem mean_derivative_gowers_power_le {G : Type*} [AddCommGroup G] [Fintype G]
    (s : ℕ) (f : G → ℂ) :
    (𝔼 k, gowersNorm (s + 1) (multiplicativeDerivative f k)) ^ (2 ^ (s + 1)) ≤
      gowersNorm (s + 2) f ^ (2 ^ (s + 2)) := by
  rw [gowersNorm_derivative]
  exact expect_pow_two_pow_le (s + 1) _ (fun k => gowersNorm_nonneg s _)

theorem exp_le_gowers_of_mean_derivative {G : Type*} [AddCommGroup G] [Fintype G]
    (s : ℕ) (f : G → ℂ) {p : ℝ} (hp : 0 ≤ p)
    (hcorr : Real.exp (-p) ≤ 𝔼 k, gowersNorm (s + 1) (multiplicativeDerivative f k)) :
    Real.exp (-p) ≤ gowersNorm (s + 2) f := by
  have hexp : Real.exp (-p) ^ (2 ^ (s + 2)) ≤ Real.exp (-p) ^ (2 ^ (s + 1)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    rw [show s + 2 = (s + 1) + 1 by omega, pow_succ]
    push_cast
    nlinarith [mul_nonneg hp (show (0 : ℝ) ≤ 2 ^ (s + 1) by positivity)]
  have hpower := hexp.trans ((pow_le_pow_left₀ (Real.exp_nonneg _) hcorr _).trans
    (mean_derivative_gowers_power_le s f))
  exact (pow_le_pow_iff_left₀ (Real.exp_nonneg _) (gowersNorm_nonneg (s + 1) f)
    (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0))).mp hpower

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

def NativeCrossRowDetection (s C : ℕ) : Prop :=
  ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {d : ℕ} (D : RationalFilteredNilmanifold L s d)
    (T : D.Niltest (fun _ : Fin 2 => 1)) {p : ℝ}, 0 ≤ p → T.ComplexityLE p →
    ∀ {N : ℕ} [NeZero N], Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
    ∀ f g : ZMod N → ℂ, (∀ n, ‖f n‖ ≤ 1) → (∀ n, ‖g n‖ ≤ 1) →
    Real.exp (-p) ≤ (𝔼 h : ZMod N, ‖𝔼 n : ZMod N,
      (f n * star (g (n + h))) * star (T.eval ![(h.val : ℤ), (n.val : ℤ)])‖) →
    Real.exp (-((p + C) ^ C)) ≤ gowersNorm (s + 1) g

def NativeCharacterCrossRowDetection (s C : ℕ) : Prop :=
  ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {d : ℕ} (D : RationalFilteredNilmanifold L s d)
    (T : D.Niltest (fun _ : Fin 2 => 1)) {p : ℝ}, 0 ≤ p → T.ComplexityLE p →
    ∀ {N : ℕ} [NeZero N], Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
    ∀ (f g : ZMod N → ℂ) (χ : ZMod N → AddChar (ZMod N) ℂ),
    (∀ n, ‖f n‖ ≤ 1) → (∀ n, ‖g n‖ ≤ 1) →
    Real.exp (-p) ≤ (𝔼 h : ZMod N, ‖𝔼 n : ZMod N,
      characterCrossRow f g χ h n * star (T.eval ![(h.val : ℤ), (n.val : ℤ)])‖) →
    Real.exp (-((p + C) ^ C)) ≤ gowersNorm (s + 1) g

theorem exists_native_cross_row_detection_one :
    ∃ C : ℕ, 2 ≤ C ∧ NativeCrossRowDetection 1 C := by
  obtain ⟨C, hC, hfourier⟩ := exists_fourier_of_stepOne_cross_correlation
  refine ⟨C, hC, ?_⟩
  intro L _ _ _ _ _ _ d D T p hp hT N _ _hN f g hf hg hcorr
  obtain ⟨χ, hχ⟩ := hfourier D hp T hT f g hf hg hcorr
  exact hχ.trans (norm_fourierCoeff_le_gowers_two g χ)

attribute [local instance] NativeMeanRowCorrelation.lie NativeMeanRowCorrelation.algebra
  NativeMeanRowCorrelation.topology NativeMeanRowCorrelation.topologicalAdd
  NativeMeanRowCorrelation.continuousSMul NativeMeanRowCorrelation.hausdorff

theorem exists_gowers_of_native_cross_family {s A : ℕ} (hdetect : NativeCrossRowDetection s A) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {I : Type*} [Fintype I] [Nonempty I] {N : ℕ} [NeZero N]
      {p : ℝ}, 0 ≤ p → Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ (a b : I → ZMod N → ℂ) (K : I → (Fin 2 → ℤ) → ℂ),
      (∀ i n, ‖a i n‖ ≤ 1) → (∀ i n, ‖b i n‖ ≤ 1) →
      (∀ i, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) s p (K i))) →
      Real.exp (-p) ≤ (𝔼 i, 𝔼 h : ZMod N, ‖𝔼 n : ZMod N,
        (a i n * star (b i (n + h))) * star (K i ![(h.val : ℤ), (n.val : ℤ)])‖) →
      Real.exp (-((p + C) ^ C)) ≤ 𝔼 i, gowersNorm (s + 1) (b i) := by
  let X : Polynomial ℕ := Polynomial.X
  let T := 3 * X + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (T + (T + X + Polynomial.C A) ^ A)
  refine ⟨C, hC, ?_⟩
  intro I _ _ N _ p hp hN a b K ha hb hK hcorr
  classical
  let c (i : I) := 𝔼 h : ZMod N, ‖𝔼 n : ZMod N,
    (a i n * star (b i (n + h))) * star (K i ![(h.val : ℤ), (n.val : ℤ)])‖
  let z (i : I) := Real.exp (-(2 * p)) * c i
  let t := 3 * p + 2
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hc0 (i : I) : 0 ≤ c i := Finset.expect_nonneg (fun _ _ => norm_nonneg _)
  have hcap (i : I) : c i ≤ Real.exp (2 * p) := by
    apply Finset.expect_le Finset.univ_nonempty
    intro h _
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    apply Finset.expect_le Finset.univ_nonempty
    intro n _
    rw [norm_mul, norm_star]
    apply (mul_le_of_le_one_left (norm_nonneg _) ?_).trans
      ((Classical.choice (hK i)).norm_eval_le _)
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ha i n)).trans (hb i (n + h))
  have hzcap (i : I) : z i ≤ 1 := by
    calc
      _ ≤ Real.exp (-(2 * p)) * Real.exp (2 * p) :=
        mul_le_mul_of_nonneg_left (hcap i) (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hzmean : Real.exp (-(3 * p)) ≤ 𝔼 i, z i := by
    change Real.exp (-(3 * p)) ≤ 𝔼 i, Real.exp (-(2 * p)) * c i
    rw [← Finset.mul_expect]
    have heq : Real.exp (-(3 * p)) = Real.exp (-(2 * p)) * Real.exp (-p) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hcorr (Real.exp_nonneg _)
  obtain ⟨S, hS, hlarge⟩ := exists_dense_level_set z (Real.exp_nonneg (-(3 * p))) hzcap hzmean
  have hhalf : Real.exp (-t) ≤ Real.exp (-(3 * p)) / 2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    calc
      _ ≤ Real.exp (-t) * Real.exp 2 := mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp (2 : ℝ)]) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [t]; ring
  have hzle (i : I) : z i ≤ c i := mul_le_of_le_one_left (hc0 i)
    (Real.exp_le_one_iff.mpr (by linarith))
  have hcost : t + (t + p + A) ^ A ≤ (p + C) ^ C := by
    simpa [X, T, t, Polynomial.eval₂_pow] using hbudget p hp
  have hN' : Real.exp ((t + p + A) ^ A) ≤ (N : ℝ) :=
    (Real.exp_le_exp.mpr (by linarith)).trans hN
  have hnorm (i : I) (hi : i ∈ S) :
      Real.exp (-((t + p + A) ^ A)) ≤ gowersNorm (s + 1) (b i) := by
    have hc : Real.exp (-t) ≤ c i := hhalf.trans ((hlarge i hi).trans (hzle i))
    obtain ⟨V⟩ := NativeMeanRowCorrelation.exists_of_expansion
      (Classical.choice (hK i)) ht hc
    exact hdetect V.model V.test (by linarith : 0 ≤ t + p) V.complexity hN'
      (a i) (b i) (ha i) (hb i) V.correlation
  have hmass := dense_set_mean_lower_bound S (fun i => gowersNorm (s + 1) (b i))
    (fun i => gowersNorm_nonneg s (b i)) (Real.exp_nonneg (-((t + p + A) ^ A)))
    ((mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg _)).trans hS) hnorm
  apply (Real.exp_le_exp.mpr (neg_le_neg hcost)).trans
  have heq : Real.exp (-(t + (t + p + A) ^ A)) =
      Real.exp (-t) * Real.exp (-((t + p + A) ^ A)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rwa [heq]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_characters_of_stepOne_rows :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {H : Type*} [Fintype H] [Nonempty H] {N : ℕ} [NeZero N] {p : ℝ},
      0 ≤ p → ∀ (F : H → ZMod N → ℂ) (g : H → (Unit → ℤ) → ℂ),
      (∀ h n, ‖F h n‖ ≤ Real.exp p) →
      (∀ h (n : ZMod N), ‖g h (fun _ => (n.val : ℤ))‖ ≤ 1) →
      (∀ h, Nonempty (NativeIntegerExpansion (fun _ : Unit => 1) 1 p (g h))) →
      Real.exp (-p) ≤ (𝔼 h, ‖𝔼 n : ZMod N, F h n * star (g h (fun _ => (n.val : ℤ)))‖) →
      ∃ χ : H → AddChar (ZMod N) ℂ,
        Real.exp (-((p + C) ^ C)) ≤ 𝔼 h, ‖finiteFourierCoeff (F h) (χ h)‖ := by
  obtain ⟨A, _, hfourier⟩ := exists_fourier_of_stepOne_expansion
  let X : Polynomial ℕ := Polynomial.X
  let T := 2 * X + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (T + (T + Polynomial.C A) ^ A)
  refine ⟨C, hC, ?_⟩
  intro H _ _ N _ p hp F g hF hg hE hcorr
  classical
  let F' : H → ZMod N → ℂ := fun h n => (Real.exp (-p) : ℂ) * F h n
  let t := 2 * p + 2
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hpt : p ≤ t := by dsimp [t]; linarith
  have hF' (h : H) (n : ZMod N) : ‖F' h n‖ ≤ 1 := by
    simp only [F', norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (-p) * Real.exp p := mul_le_mul_of_nonneg_left (hF h n) (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hscale (h : H) :
      ‖𝔼 n : ZMod N, F' h n * star (g h (fun _ => (n.val : ℤ)))‖ =
        Real.exp (-p) * ‖𝔼 n : ZMod N, F h n * star (g h (fun _ => (n.val : ℤ)))‖ := by
    have heq : (𝔼 n : ZMod N, F' h n * star (g h (fun _ => (n.val : ℤ)))) =
        (Real.exp (-p) : ℂ) * (𝔼 n : ZMod N, F h n * star (g h (fun _ => (n.val : ℤ)))) := by
      rw [Finset.mul_expect]
      apply Finset.expect_congr rfl
      intro n _
      dsimp [F']
      ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hmean : Real.exp (-(2 * p)) ≤
      𝔼 h, ‖𝔼 n : ZMod N, F' h n * star (g h (fun _ => (n.val : ℤ)))‖ := by
    simp only [hscale, ← Finset.mul_expect]
    have heq : Real.exp (-(2 * p)) = Real.exp (-p) * Real.exp (-p) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hcorr (Real.exp_nonneg _)
  have hcap (h : H) : ‖𝔼 n : ZMod N, F' h n * star (g h (fun _ => (n.val : ℤ)))‖ ≤ 1 := by
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    apply Finset.expect_le Finset.univ_nonempty
    intro n _
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hF' h n)).trans (hg h n)
  obtain ⟨S, hS, hlarge⟩ := exists_dense_level_set _ (Real.exp_nonneg (-(2 * p))) hcap hmean
  have hhalf : Real.exp (-t) ≤ Real.exp (-(2 * p)) / 2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    calc
      _ ≤ Real.exp (-t) * Real.exp 2 :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (2 : ℝ)]) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [t]; ring
  have hcharacter (h : H) (hh : h ∈ S) : ∃ χ : AddChar (ZMod N) ℂ,
      Real.exp (-((t + A) ^ A)) ≤ ‖finiteFourierCoeff (F' h) χ‖ :=
    hfourier ht ((Classical.choice (hE h)).mono hpt) (F' h) (hF' h) (hhalf.trans (hlarge h hh))
  let χ (h : H) : AddChar (ZMod N) ℂ := if hh : h ∈ S then Classical.choose (hcharacter h hh) else 1
  have hmass := dense_set_mean_lower_bound S (fun h => ‖finiteFourierCoeff (F' h) (χ h)‖)
    (fun _ => norm_nonneg _) (Real.exp_nonneg (-((t + A) ^ A)))
    ((mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg _)).trans hS)
    (fun h hh => by simpa only [χ, dite_eq_left hh] using Classical.choose_spec (hcharacter h hh))
  have hmono (h : H) : ‖finiteFourierCoeff (F' h) (χ h)‖ ≤ ‖finiteFourierCoeff (F h) (χ h)‖ := by
    have heq : finiteFourierCoeff (F' h) (χ h) = (Real.exp (-p) : ℂ) * finiteFourierCoeff (F h) (χ h) := by
      unfold finiteFourierCoeff
      rw [Finset.mul_expect]
      apply Finset.expect_congr rfl
      intro n _
      dsimp [F']
      ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp))
  have hcost : t + (t + A) ^ A ≤ (p + C) ^ C := by
    simpa [X, T, t, Polynomial.eval₂_pow] using hbudget p hp
  refine ⟨χ, (Real.exp_le_exp.mpr (neg_le_neg hcost)).trans ?_⟩
  have heq : Real.exp (-(t + (t + A) ^ A)) = Real.exp (-t) * Real.exp (-((t + A) ^ A)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [heq]
  exact hmass.trans (Finset.expect_le_expect (fun h _ => hmono h))

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

theorem exists_native_character_cross_row_step {s A : ℕ} (hs : 1 ≤ s)
    (hdetect : NativeCrossRowDetection s A) :
    ∃ C : ℕ, 2 ≤ C ∧ NativeCharacterCrossRowDetection (s + 1) C := by
  obtain ⟨B, _, hdifference⟩ := RationalFilteredNilmanifold.exists_differenced_rows_degree s hs
  obtain ⟨D, _, hfamily⟩ := exists_gowers_of_native_cross_family hdetect
  let X : Polynomial ℕ := Polynomial.X
  let U := (X + Polynomial.C B) ^ B
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (U + (U + Polynomial.C D) ^ D)
  refine ⟨C, hC, ?_⟩
  intro L _ _ _ _ _ _ d M T p hp hT N _ hN f g χ hf hg hcorr
  let u := (p + B) ^ B
  let v := (u + D) ^ D
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have htotal : u + v ≤ (p + C) ^ C := by
    simpa [X, U, u, v, Polynomial.eval₂_pow] using hbudget p hp
  have huC : u ≤ (p + C) ^ C := by linarith
  have hvC : v ≤ (p + C) ^ C := by linarith
  obtain ⟨K, hK, hKcorr⟩ := hdifference M T hp hT
    ((Real.exp_le_exp.mpr huC).trans hN) (characterCrossRow f g χ)
    (characterCrossRow_norm f g χ hf hg) hcorr
  have hclean : Real.exp (-u) ≤ (𝔼 k : ZMod N, 𝔼 h : ZMod N, ‖𝔼 n : ZMod N,
      (multiplicativeDerivative f k n * star (multiplicativeDerivative g k (n + h))) *
        star (K k ![(h.val : ℤ), (n.val : ℤ)])‖) := by
    simpa only [characterCrossRow_derivative_correlation_norm] using hKcorr
  have hmean := hfamily hu ((Real.exp_le_exp.mpr hvC).trans hN)
    (fun k => multiplicativeDerivative f k) (fun k => multiplicativeDerivative g k) K
    (multiplicativeDerivative_norm_le_one f hf) (multiplicativeDerivative_norm_le_one g hg)
    hK hclean
  exact (Real.exp_le_exp.mpr (neg_le_neg hvC)).trans
    (exp_le_gowers_of_mean_derivative s g hv hmean)

theorem exists_native_cross_row_detection (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ NativeCrossRowDetection s C := by
  have hall : ∀ n : ℕ, ∃ C : ℕ, 2 ≤ C ∧ NativeCrossRowDetection (n + 1) C := by
    intro n
    induction n with
    | zero => exact exists_native_cross_row_detection_one
    | succ n ih =>
        obtain ⟨A, _, hdetect⟩ := ih
        obtain ⟨C, hC, hstep⟩ := exists_native_character_cross_row_step
          (by omega : 1 ≤ n + 1) hdetect
        refine ⟨C, hC, ?_⟩
        intro L _ _ _ _ _ _ d M T p hp hT N _ hN f g hf hg hcorr
        apply hstep M T hp hT hN f g (fun _ => 1) hf hg
        simpa [characterCrossRow] using hcorr
  cases s with
  | zero => omega
  | succ n => exact hall n

theorem exists_native_character_cross_row_detection (s : ℕ) (hs : 2 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ NativeCharacterCrossRowDetection s C := by
  cases s with
  | zero => omega
  | succ n =>
      have hn : 1 ≤ n := by omega
      obtain ⟨A, _, hdetect⟩ := exists_native_cross_row_detection n hn
      exact exists_native_character_cross_row_step hn hdetect

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

def NativeResidualCrossRowDetection (s C : ℕ) : Prop :=
  ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {d : ℕ} (D : RationalFilteredNilmanifold L (s + 2) d)
    (T : D.Niltest (fun _ : Fin 2 => 1)) {p : ℝ}, 0 ≤ p → T.ComplexityLE p →
    ∀ {N : ℕ} [NeZero N], Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
    ∀ (f g : ZMod N → ℂ) (R : ZMod N → (Unit → ℤ) → ℂ),
    (∀ n, ‖f n‖ ≤ 1) → (∀ n, ‖g n‖ ≤ 1) →
    (∀ h (n : ZMod N), ‖R h (fun _ => (n.val : ℤ))‖ ≤ 1) →
    (∀ h, Nonempty (NativeIntegerExpansion (fun _ : Unit => 1) (s + 1) p (R h))) →
    Real.exp (-p) ≤ (𝔼 h, ‖𝔼 n : ZMod N,
      ((f n * star (g (n + h))) * star (R h (fun _ => (n.val : ℤ)))) *
        star (T.eval ![(h.val : ℤ), (n.val : ℤ)])‖) →
    Real.exp (-((p + C) ^ C)) ≤ gowersNorm (s + 3) g

theorem exists_native_residual_cross_row_detection_zero :
    ∃ C : ℕ, 2 ≤ C ∧ NativeResidualCrossRowDetection 0 C := by
  obtain ⟨A, _, hlinear⟩ := exists_characters_of_stepOne_rows
  obtain ⟨B, _, hdetect⟩ := exists_native_character_cross_row_detection 2 (by omega)
  let X : Polynomial ℕ := Polynomial.X
  let Q := X + (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (Q + (Q + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro L _ _ _ _ _ _ d D T p hp hT N _ hN f g R hf hg hR hRE hcorr
  let q := p + (p + A) ^ A
  have hpow : 0 ≤ (p + A) ^ A := by positivity
  have hq : 0 ≤ q := by dsimp [q]; linarith
  have hpq : p ≤ q := by dsimp [q]; linarith
  have hscore : (p + A) ^ A ≤ q := by dsimp [q]; linarith
  have hsum : q + (q + B) ^ B ≤ (p + C) ^ C := by
    simpa [X, Q, q, Polynomial.eval₂_pow] using hbudget p hp
  have hresult : (q + B) ^ B ≤ (p + C) ^ C := by linarith
  let F (h n : ZMod N) := (f n * star (g (n + h))) *
    star (T.eval ![(h.val : ℤ), (n.val : ℤ)])
  have hF (h n : ZMod N) : ‖F h n‖ ≤ Real.exp p := by
    have hcross : ‖f n * star (g (n + h))‖ ≤ 1 := by
      rw [norm_mul, norm_star]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hf n)).trans (hg (n + h))
    change ‖(f n * star (g (n + h))) * star (T.eval _)‖ ≤ _
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) hcross).trans (T.eval_budget hT _)
  have hFcorr : Real.exp (-p) ≤ (𝔼 h, ‖𝔼 n : ZMod N,
      F h n * star (R h (fun _ => (n.val : ℤ)))‖) := by
    apply hcorr.trans_eq
    apply Finset.expect_congr rfl
    intro h _
    apply congrArg (fun z : ℂ => ‖z‖)
    apply Finset.expect_congr rfl
    intro n _
    exact mul_right_comm _ _ _
  obtain ⟨χ, hχ⟩ := hlinear hp F R hF hR hRE hFcorr
  have hchars : Real.exp (-q) ≤ (𝔼 h, ‖𝔼 n : ZMod N,
      characterCrossRow f g χ h n * star (T.eval ![(h.val : ℤ), (n.val : ℤ)])‖) := by
    apply (Real.exp_le_exp.mpr (neg_le_neg hscore)).trans
    apply hχ.trans_eq
    apply Finset.expect_congr rfl
    intro h _
    congr 1
    unfold finiteFourierCoeff
    apply Finset.expect_congr rfl
    intro n _
    dsimp [F, characterCrossRow]
    ring
  exact (Real.exp_le_exp.mpr (neg_le_neg hresult)).trans
    (hdetect D T hq (hT.mono hpq) ((Real.exp_le_exp.mpr hresult).trans hN)
      f g χ hf hg hchars)

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

attribute [local instance] NativeMeanRowCorrelation.lie NativeMeanRowCorrelation.algebra
  NativeMeanRowCorrelation.topology NativeMeanRowCorrelation.topologicalAdd
  NativeMeanRowCorrelation.continuousSMul NativeMeanRowCorrelation.hausdorff

theorem exists_gowers_of_bounded_native_residual_cross_family {s A : ℕ}
    (hdetect : NativeResidualCrossRowDetection s A) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {I : Type*} [Fintype I] [Nonempty I] {N : ℕ} [NeZero N]
      {p : ℝ}, 0 ≤ p → Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ (a b : I → ZMod N → ℂ) (K : I → (Fin 2 → ℤ) → ℂ)
        (R : I → ZMod N → (Unit → ℤ) → ℂ),
      (∀ i n, ‖a i n‖ ≤ 1) → (∀ i n, ‖b i n‖ ≤ 1) →
      (∀ i h (n : ZMod N), ‖R i h (fun _ => (n.val : ℤ))‖ ≤ 1) →
      (∀ i, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) (s + 2) p (K i))) →
      (∀ i h, Nonempty (NativeIntegerExpansion (fun _ : Unit => 1) (s + 1) p (R i h))) →
      Real.exp (-p) ≤ (𝔼 i, 𝔼 h : ZMod N, ‖𝔼 n : ZMod N,
        ((a i n * star (b i (n + h))) * star (R i h (fun _ => (n.val : ℤ)))) *
          star (K i ![(h.val : ℤ), (n.val : ℤ)])‖) →
      Real.exp (-((p + C) ^ C)) ≤ 𝔼 i, gowersNorm (s + 3) (b i) := by
  let X : Polynomial ℕ := Polynomial.X
  let T := 3 * X + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (T + (T + X + Polynomial.C A) ^ A)
  refine ⟨C, hC, ?_⟩
  intro I _ _ N _ p hp hN a b K R ha hb hR hK hRE hcorr
  classical
  let c (i : I) := 𝔼 h : ZMod N, ‖𝔼 n : ZMod N,
    ((a i n * star (b i (n + h))) * star (R i h (fun _ => (n.val : ℤ)))) *
      star (K i ![(h.val : ℤ), (n.val : ℤ)])‖
  let z (i : I) := Real.exp (-(2 * p)) * c i
  let t := 3 * p + 2
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hc0 (i : I) : 0 ≤ c i := Finset.expect_nonneg (fun _ _ => norm_nonneg _)
  have hunit (i : I) (h n : ZMod N) :
      ‖(a i n * star (b i (n + h))) * star (R i h (fun _ => (n.val : ℤ)))‖ ≤ 1 := by
    rw [norm_mul, norm_star]
    apply (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hR i h n)
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ha i n)).trans (hb i (n + h))
  have hcap (i : I) : c i ≤ Real.exp (2 * p) := by
    apply Finset.expect_le Finset.univ_nonempty
    intro h _
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    apply Finset.expect_le Finset.univ_nonempty
    intro n _
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hunit i h n)).trans
      ((Classical.choice (hK i)).norm_eval_le _)
  have hzcap (i : I) : z i ≤ 1 := by
    calc
      _ ≤ Real.exp (-(2 * p)) * Real.exp (2 * p) :=
        mul_le_mul_of_nonneg_left (hcap i) (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hzmean : Real.exp (-(3 * p)) ≤ 𝔼 i, z i := by
    change Real.exp (-(3 * p)) ≤ 𝔼 i, Real.exp (-(2 * p)) * c i
    rw [← Finset.mul_expect]
    have heq : Real.exp (-(3 * p)) = Real.exp (-(2 * p)) * Real.exp (-p) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hcorr (Real.exp_nonneg _)
  obtain ⟨S, hS, hlarge⟩ := exists_dense_level_set z (Real.exp_nonneg (-(3 * p))) hzcap hzmean
  have hhalf : Real.exp (-t) ≤ Real.exp (-(3 * p)) / 2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    calc
      _ ≤ Real.exp (-t) * Real.exp 2 := mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp (2 : ℝ)]) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [t]; ring
  have hzle (i : I) : z i ≤ c i := mul_le_of_le_one_left (hc0 i)
    (Real.exp_le_one_iff.mpr (by linarith))
  have hcost : t + (t + p + A) ^ A ≤ (p + C) ^ C := by
    simpa [X, T, t, Polynomial.eval₂_pow] using hbudget p hp
  have hN' : Real.exp ((t + p + A) ^ A) ≤ (N : ℝ) :=
    (Real.exp_le_exp.mpr (by linarith)).trans hN
  have hnorm (i : I) (hi : i ∈ S) :
      Real.exp (-((t + p + A) ^ A)) ≤ gowersNorm (s + 3) (b i) := by
    have hc : Real.exp (-t) ≤ c i := hhalf.trans ((hlarge i hi).trans (hzle i))
    obtain ⟨V⟩ := NativeMeanRowCorrelation.exists_of_expansion
      (Classical.choice (hK i)) ht hc
    exact hdetect V.model V.test (by linarith : 0 ≤ t + p) V.complexity hN'
      (a i) (b i) (R i) (ha i) (hb i) (hR i)
      (fun h => ⟨(Classical.choice (hRE i h)).mono (by linarith)⟩) V.correlation
  have hmass := dense_set_mean_lower_bound S (fun i => gowersNorm (s + 3) (b i))
    (fun i => gowersNorm_nonneg (s + 2) (b i)) (Real.exp_nonneg (-((t + p + A) ^ A)))
    ((mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg _)).trans hS) hnorm
  apply (Real.exp_le_exp.mpr (neg_le_neg hcost)).trans
  have heq : Real.exp (-(t + (t + p + A) ^ A)) =
      Real.exp (-t) * Real.exp (-((t + p + A) ^ A)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rwa [heq]

theorem exists_gowers_of_native_residual_cross_family {s A : ℕ}
    (hdetect : NativeResidualCrossRowDetection s A) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {I : Type*} [Fintype I] [Nonempty I] {N : ℕ} [NeZero N]
      {p : ℝ}, 0 ≤ p → Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ (a b : I → ZMod N → ℂ) (K : I → (Fin 2 → ℤ) → ℂ)
        (R : I → ZMod N → (Unit → ℤ) → ℂ),
      (∀ i n, ‖a i n‖ ≤ 1) → (∀ i n, ‖b i n‖ ≤ 1) →
      (∀ i, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) (s + 2) p (K i))) →
      (∀ i h, Nonempty (NativeIntegerExpansion (fun _ : Unit => 1) (s + 1) p (R i h))) →
      Real.exp (-p) ≤ (𝔼 i, 𝔼 h : ZMod N, ‖𝔼 n : ZMod N,
        ((a i n * star (b i (n + h))) * star (R i h (fun _ => (n.val : ℤ)))) *
          star (K i ![(h.val : ℤ), (n.val : ℤ)])‖) →
      Real.exp (-((p + C) ^ C)) ≤ 𝔼 i, gowersNorm (s + 3) (b i) := by
  obtain ⟨B, _, hfamily⟩ := exists_gowers_of_bounded_native_residual_cross_family hdetect
  let X : Polynomial ℕ := Polynomial.X
  let Q := 3 * X + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (Q + (Q + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro I _ _ N _ p hp hN a b K R ha hb hK hRE hcorr
  classical
  let q := 3 * p + 2
  have hq : 0 ≤ q := by dsimp [q]; linarith
  have hpq : p ≤ q := by dsimp [q]; linarith
  have hsum : q + (q + B) ^ B ≤ (p + C) ^ C := by
    simpa [X, Q, q, Polynomial.eval₂_pow] using hbudget p hp
  have hresult : (q + B) ^ B ≤ (p + C) ^ C := by linarith
  let R₀ : I → ZMod N → (Unit → ℤ) → ℂ := fun i h x =>
    (Real.exp (-(2 * p)) : ℂ) * R i h x
  have hR₀ (i : I) (h n : ZMod N) : ‖R₀ i h (fun _ => (n.val : ℤ))‖ ≤ 1 := by
    simp only [R₀, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (-(2 * p)) * Real.exp (2 * p) :=
        mul_le_mul_of_nonneg_left ((Classical.choice (hRE i h)).norm_eval_le _)
          (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hR₀E (i : I) (h : ZMod N) :
      Nonempty (NativeIntegerExpansion (fun _ : Unit => 1) (s + 1) q (R₀ i h)) := by
    apply Nonempty.intro
    apply NativeIntegerExpansion.mono _ hpq
    apply (Classical.choice (hRE i h)).scaleNormLeOne
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
      (Real.exp_le_one_iff.mpr (by linarith : -(2 * p) ≤ 0))
  have hscale (i : I) (h : ZMod N) :
      ‖𝔼 n : ZMod N, ((a i n * star (b i (n + h))) *
        star (R₀ i h (fun _ => (n.val : ℤ)))) * star (K i ![(h.val : ℤ), (n.val : ℤ)])‖ =
      Real.exp (-(2 * p)) * ‖𝔼 n : ZMod N, ((a i n * star (b i (n + h))) *
        star (R i h (fun _ => (n.val : ℤ)))) * star (K i ![(h.val : ℤ), (n.val : ℤ)])‖ := by
    have heq : (𝔼 n : ZMod N, ((a i n * star (b i (n + h))) *
        star (R₀ i h (fun _ => (n.val : ℤ)))) * star (K i ![(h.val : ℤ), (n.val : ℤ)])) =
      (Real.exp (-(2 * p)) : ℂ) * (𝔼 n : ZMod N, ((a i n * star (b i (n + h))) *
        star (R i h (fun _ => (n.val : ℤ)))) * star (K i ![(h.val : ℤ), (n.val : ℤ)])) := by
      rw [Finset.mul_expect]
      apply Finset.expect_congr rfl
      intro n _
      simp only [R₀, star_mul]
      rw [show star ((Real.exp (-(2 * p))) : ℂ) = (Real.exp (-(2 * p)) : ℂ) from
        Complex.conj_ofReal _]
      ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hscaled : Real.exp (-q) ≤ (𝔼 i, 𝔼 h : ZMod N, ‖𝔼 n : ZMod N,
      ((a i n * star (b i (n + h))) * star (R₀ i h (fun _ => (n.val : ℤ)))) *
        star (K i ![(h.val : ℤ), (n.val : ℤ)])‖) := by
    simp only [hscale, ← Finset.mul_expect]
    apply (Real.exp_le_exp.mpr (show -q ≤ -(3 * p) by dsimp [q]; linarith)).trans
    have heq : Real.exp (-(3 * p)) = Real.exp (-(2 * p)) * Real.exp (-p) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hcorr (Real.exp_nonneg _)
  exact (Real.exp_le_exp.mpr (neg_le_neg hresult)).trans
    (hfamily hq ((Real.exp_le_exp.mpr hresult).trans hN) a b K R₀ ha hb hR₀
      (fun i => ⟨(Classical.choice (hK i)).mono hpq⟩) hR₀E hscaled)

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

theorem exists_native_residual_cross_row_step {s A : ℕ}
    (hdetect : NativeResidualCrossRowDetection s A) :
    ∃ C : ℕ, 2 ≤ C ∧ NativeResidualCrossRowDetection (s + 1) C := by
  obtain ⟨B, _, hdifference⟩ := RationalFilteredNilmanifold.exists_residual_row_differences_degree s
  obtain ⟨D, _, hfamily⟩ := exists_gowers_of_native_residual_cross_family hdetect
  let X : Polynomial ℕ := Polynomial.X
  let U := (X + Polynomial.C B) ^ B
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (U + (U + Polynomial.C D) ^ D)
  refine ⟨C, hC, ?_⟩
  intro L _ _ _ _ _ _ d M T p hp hT N _ hN f g R hf hg hR hRE hcorr
  let u := (p + B) ^ B
  let v := (u + D) ^ D
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hsum : u + v ≤ (p + C) ^ C := by
    simpa [X, U, u, v, Polynomial.eval₂_pow] using hbudget p hp
  have huC : u ≤ (p + C) ^ C := by linarith
  have hvC : v ≤ (p + C) ^ C := by linarith
  obtain ⟨K, J, hK, hJ, hdiff⟩ := hdifference M T hp hT
    ((Real.exp_le_exp.mpr huC).trans hN) (fun h n => f n * star (g (n + h))) R
    (by
      intro h n
      rw [norm_mul, norm_star]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hf n)).trans (hg (n + h))) hR hRE hcorr
  have hderiv (h k n : ZMod N) :
      multiplicativeDerivative (fun n => f n * star (g (n + h))) k n =
        multiplicativeDerivative f k n * star (multiplicativeDerivative g k (n + h)) := by
    simp only [multiplicativeDerivative, star_mul, star_star]
    rw [add_right_comm n k h]
    ring
  have hclean : Real.exp (-u) ≤ (𝔼 k, 𝔼 h, ‖𝔼 n : ZMod N,
      ((multiplicativeDerivative f k n * star (multiplicativeDerivative g k (n + h))) *
        star (J k h (fun _ => (n.val : ℤ)))) *
        star (K k ![(h.val : ℤ), (n.val : ℤ)])‖) := by
    simpa only [hderiv, mul_comm, mul_left_comm, mul_assoc] using hdiff
  have hmean := hfamily hu ((Real.exp_le_exp.mpr hvC).trans hN)
    (multiplicativeDerivative f) (multiplicativeDerivative g) K J
    (multiplicativeDerivative_norm_le_one f hf) (multiplicativeDerivative_norm_le_one g hg)
    hK hJ hclean
  exact (Real.exp_le_exp.mpr (neg_le_neg hvC)).trans
    (exp_le_gowers_of_mean_derivative (s + 2) g hv hmean)

theorem exists_native_residual_cross_row_detection (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ NativeResidualCrossRowDetection s C := by
  induction s with
  | zero => exact exists_native_residual_cross_row_detection_zero
  | succ s ih =>
      obtain ⟨A, _, hdetect⟩ := ih
      exact exists_native_residual_cross_row_step hdetect

theorem RationalFilteredNilmanifold.exists_gowers_of_residual_cross_rows (s : ℕ) (hs : 2 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d)
      (T : D.Niltest (fun _ : Fin 2 => 1)) {p : ℝ}, 0 ≤ p → T.ComplexityLE p →
      ∀ {N : ℕ} [NeZero N], Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ (f g : ZMod N → ℂ) (R : ZMod N → (Unit → ℤ) → ℂ),
      (∀ n, ‖f n‖ ≤ 1) → (∀ n, ‖g n‖ ≤ 1) →
      (∀ h (n : ZMod N), ‖R h (fun _ => (n.val : ℤ))‖ ≤ 1) →
      (∀ h, Nonempty (NativeIntegerExpansion (fun _ : Unit => 1) (s - 1) p (R h))) →
      Real.exp (-p) ≤ (𝔼 h, ‖𝔼 n : ZMod N,
        ((f n * star (g (n + h))) * star (R h (fun _ => (n.val : ℤ)))) *
          star (T.eval ![(h.val : ℤ), (n.val : ℤ)])‖) →
      Real.exp (-((p + C) ^ C)) ≤ gowersNorm (s + 1) g := by
  cases s with
  | zero => omega
  | succ s =>
      cases s with
      | zero => omega
      | succ s => exact exists_native_residual_cross_row_detection s

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeSeparatedSumIntervals
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct BigOperators

theorem exists_absorb_pair_missing_coordinate_errors (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M : Type} [LieRing L] [LieAlgebra ℚ L]
      [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
      {d e : ℕ} {D : RationalFilteredNilmanifold L s d}
      {E : RationalFilteredNilmanifold M s e} {p : ℝ}
      (T : D.Niltest (fun _ : Fin (s + 1) => 1))
      (U : E.Niltest (fun _ : Fin (s + 1) => 1)), T.ComplexityLE p → U.ComplexityLE p →
      ∀ {G X : Type*} (H : Finset G), H.Nonempty →
      ∀ (S : G → Finset X), (∀ h ∈ H, (S h).Nonempty) →
      ∀ (sample : G → X → Fin (s + 1) → ℤ) (f : G → X → ℂ),
      (∀ h ∈ H, ∀ x ∈ S h, ‖f h x‖ ≤ 1) →
      (∀ h ∈ H, Real.exp (-p) ≤
        ‖𝔼 x ∈ S h, f h x * star (T.eval (sample h x)) * star (U.eval (sample h x))‖) →
      ∃ A : Fin (s + 1) → (Fin (s + 1) → ℤ) → ℂ,
        (∀ i x, ‖A i x‖ ≤ 1) ∧
        (∀ i x y, (∀ k, k ≠ i → x k = y k) → A i x = A i y) ∧
        ∃ H' : Finset G, H' ⊆ H ∧ H'.Nonempty ∧
          Real.exp (-((p + C) ^ C)) * (H.card : ℝ) ≤ (H'.card : ℝ) ∧
          ∀ h ∈ H', Real.exp (-((p + C) ^ C)) ≤
            ‖𝔼 x ∈ S h, f h x * ∏ i, A i (sample h x)‖ := by
  obtain ⟨a, _, habsorb⟩ := exists_absorb_missing_coordinate_error s
  let X : Polynomial ℕ := Polynomial.X
  let Q := (2 * X + Polynomial.C a) ^ a
  let R := (X + Q + 2 + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (Q + R)
  refine ⟨C, hC, ?_⟩
  intro L M _ _ _ _ _ _ _ _ _ _ _ _ d e D E p T U hT hU G Ω H hH S hS sample f hf hcorr
  classical
  have hp : 0 ≤ p := (Nat.cast_nonneg d).trans hT.1.1
  let q := (2 * p + a) ^ a
  let t := p + q + 2
  let r := (t + a) ^ a
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hpt : p ≤ t := by dsimp [t]; linarith
  have hqt : q ≤ t := by dsimp [t]; linarith
  have htotal : q + r ≤ (p + C) ^ C := by
    simpa [X, Q, R, q, t, r, Polynomial.eval₂_pow] using hbudget p hp
  have hrC : r ≤ (p + C) ^ C := by linarith
  let V := U.expNormalize p
  have hV : V.ComplexityLE p := U.expNormalize_complexity hU
  have hVnorm (x : Fin (s + 1) → ℤ) : ‖V.eval x‖ ≤ 1 :=
    (V.norm_eval_le x).trans (U.expNormalize_norm hU)
  let g (h : G) (x : Ω) := f h x * star (V.eval (sample h x))
  have hg : ∀ h ∈ H, ∀ x ∈ S h, ‖g h x‖ ≤ 1 := by
    intro h hh x hx
    dsimp only [g]
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf h hh x hx)).trans (hVnorm _)
  have hgcorr : ∀ h ∈ H, Real.exp (-(2 * p)) ≤
      ‖𝔼 x ∈ S h, g h x * star (T.eval (sample h x))‖ := by
    intro h hh
    have heq : (𝔼 x ∈ S h, g h x * star (T.eval (sample h x))) =
        (Real.exp (-p) : ℂ) *
          (𝔼 x ∈ S h, f h x * star (T.eval (sample h x)) * star (U.eval (sample h x))) := by
      rw [Finset.mul_expect]
      apply Finset.expect_congr rfl
      intro x _
      simp only [g, V, RationalFilteredNilmanifold.Niltest.expNormalize_eval,
        star_mul, Complex.star_def, Complex.conj_ofReal]
      ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    calc
      _ = Real.exp (-p) * Real.exp (-p) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hcorr h hh) (Real.exp_nonneg _)
  obtain ⟨A, hA, hAind, H₁, hsub₁, hH₁, hsize₁, hcorr₁⟩ :=
    habsorb T (hT.mono (by linarith : p ≤ 2 * p)) H hH S hS sample g hg hgcorr
  let g₁ (h : G) (x : Ω) := f h x * ∏ i, A i (sample h x)
  have hg₁ : ∀ h ∈ H₁, ∀ x ∈ S h, ‖g₁ h x‖ ≤ 1 := by
    intro h hh x hx
    dsimp only [g₁]
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (hf h (hsub₁ hh) x hx)).trans
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hA i _)
  have hgcorr₁ : ∀ h ∈ H₁, Real.exp (-t) ≤
      ‖𝔼 x ∈ S h, g₁ h x * star (V.eval (sample h x))‖ := by
    intro h hh
    have heq : (𝔼 x ∈ S h, g h x * ∏ i, A i (sample h x)) =
        (𝔼 x ∈ S h, g₁ h x * star (V.eval (sample h x))) := by
      apply Finset.expect_congr rfl
      intro x _
      exact mul_right_comm _ _ _
    rw [← heq]
    exact (Real.exp_le_exp.mpr (neg_le_neg hqt)).trans (hcorr₁ h hh)
  obtain ⟨B, hB, hBind, H₂, hsub₂, hH₂, hsize₂, hcorr₂⟩ :=
    habsorb V (hV.mono hpt) H₁ hH₁ S (fun h hh => hS h (hsub₁ hh)) sample g₁ hg₁ hgcorr₁
  refine ⟨(fun i x => A i x * B i x), ?_, ?_, H₂, hsub₂.trans hsub₁, hH₂, ?_, ?_⟩
  · intro i x
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hA i x)).trans (hB i x)
  · intro i x y hxy
    change A i x * B i x = A i y * B i y
    rw [hAind i x y hxy, hBind i x y hxy]
  · calc
      _ ≤ Real.exp (-(q + r)) * (H.card : ℝ) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg htotal)) (Nat.cast_nonneg _)
      _ = Real.exp (-r) * (Real.exp (-q) * (H.card : ℝ)) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (-r) * (H₁.card : ℝ) := mul_le_mul_of_nonneg_left hsize₁ (Real.exp_nonneg _)
      _ ≤ _ := hsize₂
  · intro h hh
    simpa only [g₁, Finset.prod_mul_distrib, mul_assoc] using
      (Real.exp_le_exp.mpr (neg_le_neg hrC)).trans (hcorr₂ h hh)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_fullCube_proper_factors {G : Type*} [AddCommGroup G] {d : ℕ}
    (f : G → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1) :
    ∃ A : Fin (d + 3) → (Fin (d + 3) → G) → ℂ,
      (∀ i x, ‖A i x‖ ≤ 1) ∧
      (∀ i x y, (∀ k, k ≠ i → x k = y k) → A i x = A i y) ∧
      ∀ x, fullCubeSignal f x = conjugationPower (d + 2) (f (∑ i, x i)) * ∏ i, A i x := by
  classical
  let S : Finset (Fin (d + 2) → Bool) := Finset.univ.erase (fun _ => true)
  let F (ω : S) (x : Fin (d + 3) → G) := conjugationPower (booleanWeight ω.val)
    (f (x 1 + cubeShift (fun j => x ((1 : Fin (d + 3)).succAbove j)) ω.val))
  have hF : ∀ ω x, ‖F ω x‖ ≤ 1 := by
    intro ω x
    exact (conjugationPower_norm _ _).trans_le (hf _)
  have hFi : ∀ ω, ∃ i, ∀ x y, (∀ k, k ≠ i → x k = y k) → F ω x = F ω y := by
    intro ω
    obtain ⟨j, hj⟩ := exists_false_of_ne_true (Finset.mem_erase.mp ω.property).1
    refine ⟨(1 : Fin (d + 3)).succAbove j, ?_⟩
    intro x y hxy
    exact congrArg (fun z => conjugationPower (booleanWeight ω.val) (f z))
      (fullCube_input_independent ω.val j hj x y hxy)
  obtain ⟨A, hA, hAi, hprod⟩ := exists_missing_coordinate_product_factors F hF hFi
  refine ⟨A, hA, hAi, ?_⟩
  intro x
  have hsum : x 1 + (∑ j : Fin (d + 2), x ((1 : Fin (d + 3)).succAbove j)) = ∑ i, x i :=
    (Fin.sum_univ_succAbove x 1).symm
  calc
    fullCubeSignal f x = conjugationPower (d + 2) (f (∑ i, x i)) *
        ∏ ω ∈ S, conjugationPower (booleanWeight ω)
          (f (x 1 + cubeShift (fun j => x ((1 : Fin (d + 3)).succAbove j)) ω)) := by
      unfold fullCubeSignal
      rw [cubeProduct_eq_boolean_product]
      rw [← Finset.mul_prod_erase Finset.univ
        (fun ω => conjugationPower (booleanWeight ω)
          (f (x 1 + cubeShift (fun j => x ((1 : Fin (d + 3)).succAbove j)) ω)))
        (Finset.mem_univ (fun _ : Fin (d + 2) => true))]
      rw [booleanWeight_true, cubeShift_true, hsum]
    _ = _ := by
      rw [hprod]
      congr 1
      exact (Finset.prod_coe_sort S (fun ω => conjugationPower (booleanWeight ω)
        (f (x 1 + cubeShift (fun j => x ((1 : Fin (d + 3)).succAbove j)) ω)))).symm

theorem exists_mixedCube_proper_factors {J : Type*} {d : ℕ}
    (η : J → (Fin 2 → ℤ) → ℂ) (hη : ∀ j x, ‖η j x‖ ≤ 1) (w : (Fin d → Bool) → J) :
    ∃ A : Fin (d + 2) → (Fin (d + 2) → ℤ) → ℂ,
      (∀ i x, ‖A i x‖ ≤ 1) ∧
      (∀ i x y, (∀ k, k ≠ i → x k = y k) → A i x = A i y) ∧
      ∀ x, mixedCubeObservable η w x =
        conjugationPower d (η (w (fun _ => true)) (correlationInput (x 0) (∑ j : Fin (d + 1), x j.succ))) *
          ∏ i, A i x := by
  classical
  let S : Finset (Fin d → Bool) := Finset.univ.erase (fun _ => true)
  let F (ω : S) (x : Fin (d + 2) → ℤ) :=
    conjugationPower (booleanWeight ω.val) (η (w ω.val) (mixedCubeInput ω.val x))
  have hF : ∀ ω x, ‖F ω x‖ ≤ 1 := by
    intro ω x
    exact (conjugationPower_norm _ _).trans_le (hη _ _)
  have hFi : ∀ ω, ∃ i, ∀ x y, (∀ k, k ≠ i → x k = y k) → F ω x = F ω y := by
    intro ω
    obtain ⟨j, hj⟩ := exists_false_of_ne_true (Finset.mem_erase.mp ω.property).1
    refine ⟨j.succ.succ, ?_⟩
    intro x y hxy
    exact congrArg (fun z => conjugationPower (booleanWeight ω.val) (η (w ω.val) z))
      (mixedCubeInput_independent ω.val j hj x y hxy)
  obtain ⟨A, hA, hAi, hprod⟩ := exists_missing_coordinate_product_factors F hF hFi
  refine ⟨A, hA, hAi, ?_⟩
  intro x
  calc
    mixedCubeObservable η w x =
        conjugationPower d (η (w (fun _ => true)) (correlationInput (x 0) (∑ j : Fin (d + 1), x j.succ))) *
          ∏ ω ∈ S, conjugationPower (booleanWeight ω) (η (w ω) (mixedCubeInput ω x)) := by
      unfold mixedCubeObservable
      rw [← Finset.mul_prod_erase Finset.univ
        (fun ω => conjugationPower (booleanWeight ω) (η (w ω) (mixedCubeInput ω x)))
        (Finset.mem_univ (fun _ : Fin d => true))]
      rw [booleanWeight_true, mixedCubeInput_true]
    _ = _ := by
      rw [hprod]
      congr 1
      exact (Finset.prod_coe_sort S (fun ω => conjugationPower (booleanWeight ω)
        (η (w ω) (mixedCubeInput ω x)))).symm

theorem exists_full_mixed_cube_proper_factors {J : Type*} {d : ℕ}
    (f : ℤ → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1)
    (η : J → (Fin 2 → ℤ) → ℂ) (hη : ∀ j x, ‖η j x‖ ≤ 1) (w : (Fin (d + 1) → Bool) → J) :
    ∃ A : Fin (d + 3) → (Fin (d + 3) → ℤ) → ℂ,
      (∀ i x, ‖A i x‖ ≤ 1) ∧
      (∀ i x y, (∀ k, k ≠ i → x k = y k) → A i x = A i y) ∧
      ∀ x, fullCubeSignal f x * star (mixedCubeObservable η w x) =
        conjugationPower (d + 2) (f (∑ i, x i) *
          η (w (fun _ => true)) (correlationInput (x 0) (∑ j : Fin (d + 2), x j.succ))) *
            ∏ i, A i x := by
  obtain ⟨A, hA, hAi, hAfactor⟩ := exists_fullCube_proper_factors (d := d) f hf
  obtain ⟨B, hB, hBi, hBfactor⟩ := exists_mixedCube_proper_factors η hη w
  refine ⟨(fun i x => A i x * star (B i x)), ?_, ?_, ?_⟩
  · intro i x
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hA i x)).trans (hB i x)
  · intro i x y hxy
    change A i x * star (B i x) = A i y * star (B i y)
    rw [hAi i x y hxy, hBi i x y hxy]
  · intro x
    have hstep (z : ℂ) : conjugationPower (d + 2) z = star (conjugationPower (d + 1) z) := rfl
    rw [hAfactor, hBfactor]
    simp only [Finset.prod_mul_distrib, star_prod, map_mul, hstep, star_mul]
    ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_normalized_cube_weights {J : Type*} {d : ℕ}
    (f : ℤ → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1)
    (η : J → (Fin 2 → ℤ) → ℂ) (hη : ∀ j x, ‖η j x‖ ≤ 1) (w : (Fin (d + 1) → Bool) → J)
    (A : Fin (d + 3) → (Fin (d + 3) → ℤ) → ℂ) (hA : ∀ i x, ‖A i x‖ ≤ 1)
    (hAi : ∀ i x y, (∀ k, k ≠ i → x k = y k) → A i x = A i y) :
    ∃ B : Fin (d + 3) → (Fin (d + 3) → ℤ) → ℂ,
      (∀ i x, ‖B i x‖ ≤ 1) ∧
      (∀ i x y, (∀ k, k ≠ i → x k = y k) → B i x = B i y) ∧
      ∀ x, conjugationPower (d + 3)
          ((fullCubeSignal f x * star (mixedCubeObservable η w x)) * ∏ i, A i x) =
        star (f (∑ i, x i)) *
          star (η (w (fun _ => true)) (correlationInput (x 0) (∑ j : Fin (d + 2), x j.succ))) *
            ∏ i, B i x := by
  obtain ⟨P, hP, hPi, hfactor⟩ := exists_full_mixed_cube_proper_factors f hf η hη w
  refine ⟨(fun i x => conjugationPower (d + 3) (P i x * A i x)), ?_, ?_, ?_⟩
  · intro i x
    change ‖conjugationPower (d + 3) (P i x * A i x)‖ ≤ 1
    rw [conjugationPower_norm, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hP i x)).trans (hA i x)
  · intro i x y hxy
    change conjugationPower (d + 3) (P i x * A i x) = conjugationPower (d + 3) (P i y * A i y)
    rw [hPi i x y hxy, hAi i x y hxy]
  · intro x
    rw [hfactor]
    have hprod : (conjugationPower (d + 2) (f (∑ i, x i) *
        η (w (fun _ => true)) (correlationInput (x 0) (∑ j : Fin (d + 2), x j.succ))) * ∏ i, P i x) *
          (∏ i, A i x) =
        conjugationPower (d + 2) (f (∑ i, x i) *
          η (w (fun _ => true)) (correlationInput (x 0) (∑ j : Fin (d + 2), x j.succ))) *
            ∏ i, P i x * A i x := by
      rw [Finset.prod_mul_distrib]
      ring
    rw [hprod, map_mul, conjugationPower_next_self, map_prod, star_mul]
    ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators TensorProduct

attribute [local instance] NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem exists_absorb_fixed_target_cube_errors (d : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {J : Type*} [Fintype J] {N : ℕ} [NeZero N] {p q : ℝ}, 0 ≤ q →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) →
      ∀ (M : NativeMixedCorrelation (d + 2) N p f) (η : J → (Fin 2 → ℤ) → ℂ),
      (∀ j x, ‖η j x‖ ≤ 1) → HasFixedTargetCubeIntervals f M η q →
      HasWeightedTargetCubeIntervals f M η ((q + C) ^ C) := by
  obtain ⟨a, _, habsorb⟩ := exists_absorb_pair_missing_coordinate_errors (d + 2)
  let X : Polynomial ℕ := Polynomial.X
  let P := (X + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (X + P)
  refine ⟨C, hC, ?_⟩
  intro J _ N _ p q hq f hf M η hη H
  classical
  let r := (q + a) ^ a
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have htotal : q + r ≤ (q + C) ^ C := by
    simpa [X, P, r, Polynomial.eval₂_pow] using hbudget q hq
  have hqC : q ≤ (q + C) ^ C := by linarith
  have hrC : r ≤ (q + C) ^ C := by linarith
  obtain ⟨r₀, u, hr₀, hr₀q, hu, huq, E, F, i, b, v, l, w, z, Q, hQ, hdense, hcorr⟩ := H
  let T := ((E b).selectedExpansion (fun _ => i) v).test l
  let U := (F.selectedExpansion v w).test z
  have hT : T.ComplexityLE q := (((E b).selectedExpansion (fun _ => i) v).complexity l).mono hr₀q
  have hU : U.ComplexityLE q := ((F.selectedExpansion v w).complexity z).mono huq
  have hdata (t : Q) := hcorr t.val t.property
  choose hshift start len hlen hend hshort hvol hcor using hdata
  let I (t : Q) := Finset.Ico (start t : ℤ) (start t + len t)
  let sample (t : Q) := mixedDifferencePoint t.val
  let signal (t : Q) (n : ℤ) := cubeProduct f (t.val.2 :: List.ofFn t.val.1) (n : ZMod N) *
    star (mixedCubeObservable η w (sample t n))
  let : Nonempty Q := hQ.to_subtype
  have hI (t : Q) : (I t).Nonempty := Finset.nonempty_Ico.mpr (by
    have hh := hlen t
    change (start t : ℤ) < start t + len t
    omega)
  have hsignal (t : Q) (n : ℤ) : ‖signal t n‖ ≤ 1 := by
    dsimp only [signal]
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (cubeProduct_norm_le_one f hf _ _)).trans
      (mixedCubeObservable_norm_le_one η hη w _)
  obtain ⟨A, hA, hAi, S, _, hS, hSdense, hScor⟩ := habsorb T U hT hU
    Finset.univ Finset.univ_nonempty I (fun t _ => hI t) sample signal
    (fun t _ n _ => hsignal t n) (fun t _ => hcor t)
  let embed : Q ↪ ((Fin (d + 1) → ZMod N) × ZMod N) := ⟨Subtype.val, Subtype.val_injective⟩
  let Q' := S.map embed
  have hQ' : Q'.Nonempty := hS.map
  have hsize : Real.exp (-r) * (Q.card : ℝ) ≤ (Q'.card : ℝ) := by
    simpa only [Q', Finset.card_map, Finset.card_univ, Fintype.card_coe] using hSdense
  refine ⟨w, A, hA, hAi, Q', hQ', ?_, ?_⟩
  · calc
      _ ≤ Real.exp (-(q + r)) * (N : ℝ) ^ (d + 2) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg htotal)) (by positivity)
      _ = Real.exp (-r) * (Real.exp (-q) * (N : ℝ) ^ (d + 2)) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (-r) * (Q.card : ℝ) := mul_le_mul_of_nonneg_left hdense (Real.exp_nonneg _)
      _ ≤ _ := hsize
  · intro t ht
    obtain ⟨t', ht', rfl⟩ := Finset.mem_map.mp ht
    exact ⟨hshift t', start t', len t', hlen t', hend t', hshort t',
      (Real.exp_le_exp.mpr (neg_le_neg hqC)).trans (hvol t'),
      (Real.exp_le_exp.mpr (neg_le_neg hrC)).trans (hScor t' ht')⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def HasSumTargetIntervals {J : Type*} [Fintype J] {d N : ℕ} [NeZero N] {p : ℝ}
    (f : ZMod N → ℂ) (M : NativeMixedCorrelation (d + 2) N p f)
    (η : J → (Fin 2 → ℤ) → ℂ) (q : ℝ) : Prop :=
  ∃ (j : J) (A : Fin (d + 3) → (Fin (d + 3) → ℤ) → ℂ),
    (∀ i x, ‖A i x‖ ≤ 1) ∧
    (∀ i x y, (∀ k, k ≠ i → x k = y k) → A i x = A i y) ∧
    ∃ Q : Finset ((Fin (d + 1) → ZMod N) × ZMod N), Q.Nonempty ∧
      Real.exp (-q) * (N : ℝ) ^ (d + 2) ≤ (Q.card : ℝ) ∧
      ∀ t ∈ Q, t.1 0 ∈ M.shifts ∧ ∃ a len : ℕ,
        0 < len ∧ a + len ≤ N ∧ 2 * ((len : ℤ) - 1) < N ∧
        Real.exp (-q) ≤ (len : ℝ) / N ∧ Real.exp (-q) ≤
          ‖𝔼 n ∈ Finset.Ico (a : ℤ) (a + len),
            star (f ((∑ k, mixedDifferencePoint t n k : ℤ) : ZMod N)) *
              star (η j (correlationInput (mixedDifferencePoint t n 0)
                (∑ k : Fin (d + 2), mixedDifferencePoint t n k.succ))) *
              ∏ i, A i (mixedDifferencePoint t n)‖

theorem HasSumTargetIntervals.mono {J : Type*} [Fintype J] {d N : ℕ} [NeZero N]
    {p q q' : ℝ} {f : ZMod N → ℂ} {M : NativeMixedCorrelation (d + 2) N p f}
    {η : J → (Fin 2 → ℤ) → ℂ} (H : HasSumTargetIntervals f M η q) (hqq' : q ≤ q') :
    HasSumTargetIntervals f M η q' := by
  obtain ⟨j, A, hA, hAi, Q, hQ, hdense, hcorr⟩ := H
  refine ⟨j, A, hA, hAi, Q, hQ, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hqq'))
      (pow_nonneg (Nat.cast_nonneg N) _)).trans hdense
  · intro t ht
    obtain ⟨hs, a, len, hlen, hend, hshort, hvol, hc⟩ := hcorr t ht
    exact ⟨hs, a, len, hlen, hend, hshort,
      (Real.exp_le_exp.mpr (neg_le_neg hqq')).trans hvol,
      (Real.exp_le_exp.mpr (neg_le_neg hqq')).trans hc⟩

theorem HasWeightedTargetCubeIntervals.to_sum {J : Type*} [Fintype J] {d N : ℕ} [NeZero N]
    {p q : ℝ} {f : ZMod N → ℂ} {M : NativeMixedCorrelation (d + 2) N p f}
    {η : J → (Fin 2 → ℤ) → ℂ} (H : HasWeightedTargetCubeIntervals f M η q)
    (hf : ∀ z, ‖f z‖ ≤ 1) (hη : ∀ j x, ‖η j x‖ ≤ 1) : HasSumTargetIntervals f M η q := by
  obtain ⟨w, A, hA, hAi, Q, hQ, hdense, hcorr⟩ := H
  obtain ⟨B, hB, hBi, hnorm⟩ := exists_normalized_cube_weights
    (fun z : ℤ => f (z : ZMod N)) (fun z => hf _) η hη w A hA hAi
  refine ⟨w (fun _ => true), B, hB, hBi, Q, hQ, hdense, ?_⟩
  intro t ht
  obtain ⟨hs, a, len, hlen, hend, hshort, hvol, hc⟩ := hcorr t ht
  refine ⟨hs, a, len, hlen, hend, hshort, hvol, ?_⟩
  have hpoint (n : ℤ) :
      conjugationPower (d + 3)
        ((cubeProduct f (t.2 :: List.ofFn t.1) (n : ZMod N) *
          star (mixedCubeObservable η w (mixedDifferencePoint t n))) * ∏ i, A i (mixedDifferencePoint t n)) =
      star (f ((∑ k, mixedDifferencePoint t n k : ℤ) : ZMod N)) *
        star (η (w (fun _ => true)) (correlationInput (mixedDifferencePoint t n 0)
          (∑ k : Fin (d + 2), mixedDifferencePoint t n k.succ))) *
        ∏ i, B i (mixedDifferencePoint t n) := by
    simpa only [fullCubeSignal_profile] using hnorm (mixedDifferencePoint t n)
  have hc' := hc.trans_eq (norm_expect_conjugationPower (Finset.Ico (a : ℤ) (a + len)) (d + 3)
    (fun n => (cubeProduct f (t.2 :: List.ofFn t.1) (n : ZMod N) *
      star (mixedCubeObservable η w (mixedDifferencePoint t n))) * ∏ i, A i (mixedDifferencePoint t n))).symm
  simpa only [hpoint] using hc'

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def HasMixedTargetIntervals {J : Type*} {d N : ℕ} [NeZero N] {p : ℝ}
    (f : ZMod N → ℂ) (M : NativeMixedCorrelation (d + 2) N p f)
    (η : J → (Fin (d + 3) → ℤ) → ℂ) (q : ℝ) : Prop :=
  ∃ (j : J) (A : Fin (d + 3) → (Fin (d + 3) → ℤ) → ℂ),
    (∀ i x, ‖A i x‖ ≤ 1) ∧
    (∀ i x y, (∀ k, k ≠ i → x k = y k) → A i x = A i y) ∧
    ∃ Q : Finset ((Fin (d + 1) → ZMod N) × ZMod N), Q.Nonempty ∧
      Real.exp (-q) * (N : ℝ) ^ (d + 2) ≤ (Q.card : ℝ) ∧
      ∀ t ∈ Q, t.1 0 ∈ M.shifts ∧ ∃ a len : ℕ,
        0 < len ∧ a + len ≤ N ∧ 2 * ((len : ℤ) - 1) < N ∧
        Real.exp (-q) ≤ (len : ℝ) / N ∧ Real.exp (-q) ≤
          ‖𝔼 n ∈ Finset.Ico (a : ℤ) (a + len),
            star (f ((∑ k, mixedDifferencePoint t n k : ℤ) : ZMod N)) *
              star (η j (mixedDifferencePoint t n)) * ∏ i, A i (mixedDifferencePoint t n)‖

def HasCommonMixedTargetInterval {J : Type*} {d N : ℕ} [NeZero N] {p : ℝ}
    (f : ZMod N → ℂ) (M : NativeMixedCorrelation (d + 2) N p f)
    (η : J → (Fin (d + 3) → ℤ) → ℂ) (q : ℝ) : Prop :=
  ∃ (j : J) (A : Fin (d + 3) → (Fin (d + 3) → ℤ) → ℂ),
    (∀ i x, ‖A i x‖ ≤ 1) ∧
    (∀ i x y, (∀ k, k ≠ i → x k = y k) → A i x = A i y) ∧
    ∃ a len : ℕ, 0 < len ∧ a + len ≤ N ∧ 2 * ((len : ℤ) - 1) < N ∧
      Real.exp (-q) ≤ (len : ℝ) / N ∧
      ∃ Q : Finset ((Fin (d + 1) → ZMod N) × ZMod N), Q.Nonempty ∧
        Real.exp (-q) * (N : ℝ) ^ (d + 2) ≤ (Q.card : ℝ) ∧
        ∀ t ∈ Q, t.1 0 ∈ M.shifts ∧ Real.exp (-q) ≤
          ‖𝔼 n ∈ Finset.Ico (a : ℤ) (a + len),
            star (f ((∑ k, mixedDifferencePoint t n k : ℤ) : ZMod N)) *
              star (η j (mixedDifferencePoint t n)) * ∏ i, A i (mixedDifferencePoint t n)‖

theorem HasMixedTargetIntervals.mono {J : Type*} {d N : ℕ} [NeZero N] {p q q' : ℝ}
    {f : ZMod N → ℂ} {M : NativeMixedCorrelation (d + 2) N p f}
    {η : J → (Fin (d + 3) → ℤ) → ℂ} (H : HasMixedTargetIntervals f M η q) (hqq' : q ≤ q') :
    HasMixedTargetIntervals f M η q' := by
  obtain ⟨j, A, hA, hAi, Q, hQ, hdense, hcorr⟩ := H
  refine ⟨j, A, hA, hAi, Q, hQ, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hqq'))
      (pow_nonneg (Nat.cast_nonneg N) _)).trans hdense
  · intro t ht
    obtain ⟨hs, a, len, hlen, hend, hshort, hvol, hc⟩ := hcorr t ht
    exact ⟨hs, a, len, hlen, hend, hshort,
      (Real.exp_le_exp.mpr (neg_le_neg hqq')).trans hvol,
      (Real.exp_le_exp.mpr (neg_le_neg hqq')).trans hc⟩

theorem HasCommonMixedTargetInterval.mono {J : Type*} {d N : ℕ} [NeZero N] {p q q' : ℝ}
    {f : ZMod N → ℂ} {M : NativeMixedCorrelation (d + 2) N p f}
    {η : J → (Fin (d + 3) → ℤ) → ℂ} (H : HasCommonMixedTargetInterval f M η q) (hqq' : q ≤ q') :
    HasCommonMixedTargetInterval f M η q' := by
  obtain ⟨j, A, hA, hAi, a, len, hlen, hend, hshort, hvol, Q, hQ, hdense, hcorr⟩ := H
  refine ⟨j, A, hA, hAi, a, len, hlen, hend, hshort,
    (Real.exp_le_exp.mpr (neg_le_neg hqq')).trans hvol, Q, hQ, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hqq'))
      (pow_nonneg (Nat.cast_nonneg N) _)).trans hdense
  · intro t ht
    exact ⟨(hcorr t ht).1, (Real.exp_le_exp.mpr (neg_le_neg hqq')).trans (hcorr t ht).2⟩

end Erdos3

end

section

namespace Erdos3

theorem exists_retained_sum_target_intervals (d : ℕ) {A : ℕ}
    (hI : CyclicNativeInverse (d + 2) A) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm (d + 4) f →
      ∃ q : ℝ, 0 ≤ q ∧ q ≤ (p + C) ^ C ∧
      ∃ M : NativeMixedCorrelation (d + 2) N q f,
      ∃ W : NativeMultidegreeNilcharacter
        (fun _ : ReplicatedIndex (mixedCorrelationDegree (d + 2)) => 1) q,
        W.dim ≤ 2 ^ (d + 3) * M.mixed.dim ∧
        (∀ (e : ReplicatedPermutation (mixedCorrelationDegree (d + 2))) k x,
          W.eval k (fun j => x ((replicatedPermutation (mixedCorrelationDegree (d + 2)) e).symm j)) = W.eval k x) ∧
        NativeIntegerVectorEquivalence (d + 2) q M.mixed.eval
          (fun k x => W.eval k (fun j => x j.1)) ∧
        HasSumTargetIntervals f M (fun k x => W.eval k (fun j => x j.1)) ((p + C) ^ C) := by
  obtain ⟨a, _, hretained⟩ := exists_retained_target_cube_intervals d hI
  obtain ⟨b, _, habsorb⟩ := exists_absorb_fixed_target_cube_errors d
  let X : Polynomial ℕ := Polynomial.X
  let P := (X + Polynomial.C a) ^ a
  let R := (P + Polynomial.C b) ^ b
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (P + R)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp hN f hf hG
  let q := (p + a) ^ a
  let r := (q + b) ^ b
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have htotal : q + r ≤ (p + C) ^ C := by
    simpa [X, P, R, q, r, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by linarith
  have hrC : r ≤ (p + C) ^ C := by linarith
  obtain ⟨q₀, hq₀, hq₀q, M, W, hdim, hsym, E, H⟩ :=
    hretained hp ((Real.exp_le_exp.mpr hqC).trans hN) f hf hG
  have hW : ∀ (k : Fin W.outputDim) (x : Fin 2 → ℤ),
      ‖W.eval k (fun j => x j.1)‖ ≤ 1 := fun k x => W.norm_eval k _
  have Hweighted := habsorb hq f hf M (fun k x => W.eval k (fun j => x j.1)) hW H
  exact ⟨q₀, hq₀, hq₀q.trans hqC, M, W, hdim, hsym, E, (Hweighted.to_sum hf hW).mono hrC⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem HasMixedTargetIntervals.common {J : Type*} {d N : ℕ} [NeZero N] {p q : ℝ}
    {f : ZMod N → ℂ} {M : NativeMixedCorrelation (d + 2) N p f}
    {η : J → (Fin (d + 3) → ℤ) → ℂ} (H : HasMixedTargetIntervals f M η q)
    (hq : 0 ≤ q) (hN : Real.exp (2 * q + 8) ≤ (N : ℝ))
    (hf : ∀ x, ‖f x‖ ≤ 1) (hη : ∀ j x, ‖η j x‖ ≤ 1) :
    HasCommonMixedTargetInterval f M η (5 * q + 10) := by
  classical
  obtain ⟨j, A, hA, hAi, Q, hQ, hdense, hcorr⟩ := H
  have hdata (t : Q) := hcorr t.val t.property
  choose hshift start len hlen hend hshort hvol hcor using hdata
  let signal (t : Q) (n : ℤ) :=
    star (f ((∑ k, mixedDifferencePoint t.val n k : ℤ) : ZMod N)) *
      star (η j (mixedDifferencePoint t.val n)) * ∏ i, A i (mixedDifferencePoint t.val n)
  let : Nonempty Q := hQ.to_subtype
  have hNpos : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hsignal (t : Q) (n : ℤ) : ‖signal t n‖ ≤ 1 := by
    dsimp only [signal]
    rw [norm_mul, norm_mul, norm_star, norm_star]
    apply (mul_le_of_le_one_left (norm_nonneg _)
      ((mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (hη j _))).trans
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hA i _)
  obtain ⟨S, _, hS, hSdense, a, len', hlen', hend', hshort', hvol', hScor⟩ :=
    exists_common_integer_interval hq hN Finset.univ Finset.univ_nonempty start len
      (fun t _ => hend t) (fun t _ => hshort t)
      (fun t _ => (le_div_iff₀ hNpos).mp (hvol t)) signal
      (fun t _ n => hsignal t n) (fun t _ => hcor t)
  let embed : Q ↪ ((Fin (d + 1) → ZMod N) × ZMod N) := ⟨Subtype.val, Subtype.val_injective⟩
  let Q' := S.map embed
  have hsize : Real.exp (-(4 * q + 10)) * (Q.card : ℝ) ≤ (Q'.card : ℝ) := by
    simpa only [Q', Finset.card_map, Finset.card_univ, Fintype.card_coe] using hSdense
  have hbudget : q + 1 ≤ 5 * q + 10 := by linarith
  refine ⟨j, A, hA, hAi, a, len', hlen', hend', hshort', ?_, Q', hS.map, ?_, ?_⟩
  · apply (le_div_iff₀ hNpos).mpr
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hbudget)) hNpos.le).trans hvol'
  · calc
      _ = Real.exp (-(4 * q + 10)) * (Real.exp (-q) * (N : ℝ) ^ (d + 2)) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (-(4 * q + 10)) * (Q.card : ℝ) :=
        mul_le_mul_of_nonneg_left hdense (Real.exp_nonneg _)
      _ ≤ _ := hsize
  · intro t ht
    obtain ⟨t', ht', rfl⟩ := Finset.mem_map.mp ht
    exact ⟨hshift t', (Real.exp_le_exp.mpr (neg_le_neg hbudget)).trans (hScor t' ht')⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_separated_sum_intervals (d : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p q r : ℝ}, 0 ≤ q → r ≤ q →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) →
      ∀ (M : NativeMixedCorrelation (d + 2) N p f)
        (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (d + 2) => 1) r),
      (∀ (e : ReplicatedPermutation (mixedCorrelationDegree (d + 2))) k x,
        W.eval k (fun j => x ((replicatedPermutation (mixedCorrelationDegree (d + 2)) e).symm j)) = W.eval k x) →
      HasSumTargetIntervals f M (fun k x => W.eval k (fun j => x j.1)) q →
      HasMixedTargetIntervals f M
        (fun k x => (W.tensorPower (d + 2).factorial).eval k
          (mixedReplicatedInput (x 0) (fun j => x j.succ))) ((q + C) ^ C) := by
  obtain ⟨a, _, hseparate⟩ := NativeMultidegreeNilcharacter.exists_mixed_separated_family
    (d + 2) (by omega)
  let X : Polynomial ℕ := Polynomial.X
  let P := (X + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (X + P)
  refine ⟨C, hC, ?_⟩
  intro N _ p q r hq hrq f hf M W hsym H
  classical
  let v := (q + a) ^ a
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have htotal : q + v ≤ (q + C) ^ C := by
    simpa [X, P, v, Polynomial.eval₂_pow] using hbudget q hq
  have hqC : q ≤ (q + C) ^ C := by linarith
  have hvC : v ≤ (q + C) ^ C := by linarith
  obtain ⟨j, A, hA, hAi, Q, hQ, hdense, hcorr⟩ := H
  have hdata (t : Q) := hcorr t.val t.property
  choose hshift start len hlen hend hshort hvol hcor using hdata
  let I (t : Q) := Finset.Ico (start t : ℤ) (start t + len t)
  let sample (t : Q) := mixedDifferencePoint t.val
  let signal (t : Q) (n : ℤ) := star (f ((∑ k, sample t n k : ℤ) : ZMod N))
  let : Nonempty Q := hQ.to_subtype
  have hI (t : Q) : (I t).Nonempty := Finset.nonempty_Ico.mpr (by
    have hh := hlen t
    change (start t : ℤ) < start t + len t
    omega)
  obtain ⟨a', B, hB, hBi, S, _, hS, hSdense, hScor⟩ := hseparate (W.mono hrq) hsym
    Finset.univ Finset.univ_nonempty I (fun t _ => hI t) sample signal
    (fun t _ n _ => by simpa only [signal, norm_star] using hf _) j A hA hAi
    (fun t _ => by simpa only [I, signal, sample, mixedReplicatedInput_diagonal, NativeMultidegreeNilcharacter.mono_eval] using hcor t)
  let embed : Q ↪ ((Fin (d + 1) → ZMod N) × ZMod N) := ⟨Subtype.val, Subtype.val_injective⟩
  let Q' := S.map embed
  have hsize : Real.exp (-v) * (Q.card : ℝ) ≤ (Q'.card : ℝ) := by
    simpa only [Q', Finset.card_map, Finset.card_univ, Fintype.card_coe] using hSdense
  have htarget (x : Fin (d + 3) → ℤ) :
      (W.tensorPower (d + 2).factorial).eval (mixedPermutationTensorIndex W.outputDim a')
        (mixedReplicatedInput (x 0) (fun j => x j.succ)) =
      mixedPermutationProduct (W.mono hrq).eval a' x :=
    (W.mixedPermutationProduct_tensorPower a' x).symm
  refine ⟨mixedPermutationTensorIndex W.outputDim a', B, hB, hBi, Q', hS.map, ?_, ?_⟩
  · calc
      _ ≤ Real.exp (-(q + v)) * (N : ℝ) ^ (d + 2) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg htotal)) (by positivity)
      _ = Real.exp (-v) * (Real.exp (-q) * (N : ℝ) ^ (d + 2)) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (-v) * (Q.card : ℝ) := mul_le_mul_of_nonneg_left hdense (Real.exp_nonneg _)
      _ ≤ _ := hsize
  · intro t ht
    obtain ⟨t', ht', rfl⟩ := Finset.mem_map.mp ht
    refine ⟨hshift t', start t', len t', hlen t', hend t', hshort t',
      (Real.exp_le_exp.mpr (neg_le_neg hqC)).trans (hvol t'), ?_⟩
    simpa only [htarget, I, signal, sample, embed, Function.Embedding.coeFn_mk] using (Real.exp_le_exp.mpr (neg_le_neg hvC)).trans (hScor t' ht')

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.MixedPreciseSampledExchange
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

variable {n m : ℕ} {p q r : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p} {i j : Fin (W.tensorPower m).outputDim}
  {V : NativeSampleCorrelation (fun _ : Fin (n + 2) => 1) (n + 1) q
    Finset.univ (fun z : Fin (n + 2) → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => (W.tensorPower m).mixedAntisymmetric i j (fun k => ((z k).val : ℤ)))}
  {R : NativePolynomialOrbitFactors (pi V.mixedPairModels)
    V.mixedPairPolynomial (piFrequency V.mixedPairFrequencies)
    (fun _ : Fin (n + 2) => (N : ℝ)) r}

structure NativeMixedPointwisePartition
    (R : NativePolynomialOrbitFactors (pi V.mixedPairModels)
      V.mixedPairPolynomial (piFrequency V.mixedPairFrequencies)
      (fun _ : Fin (n + 2) => (N : ℝ)) r) (b δ β : ℝ) where
  partition : NativeMixedPairPartition R b (δ + 2 * ((n + 2 : ℕ) : ℝ) * β)
  error_nonneg : 0 ≤ δ
  density_nonneg : 0 ≤ β
  bad : Finset (ZMod N)
  bad_density : (bad.card : ℝ) / N ≤ β
  pointwise : ∀ a x, (∀ l, x l ∉ bad) → 0 < partition.cellWeight a x →
    ∀ (k : Fin 2) (out : Fin W.outputDim),
      ‖W.eval out (mixedSlotInput ((x (![0, 1] k)).val : ℤ) ((x (![1, 0] k)).val : ℤ) (fun l => ((x l.succ.succ).val : ℤ))) - partition.cellVector a k out x‖ ≤ δ

namespace NativeMixedPointwisePartition

attribute [local instance] NativeMixedPairPartition.finite

variable {b δ β : ℝ} (P : NativeMixedPointwisePartition R b δ β)

noncomputable def mono {b' δ' β' : ℝ} (hb : b ≤ b') (hδ : δ ≤ δ') (hβ : β ≤ β') :
    NativeMixedPointwisePartition R b' δ' β' where
  partition := P.partition.mono hb (add_le_add hδ
    (mul_le_mul_of_nonneg_left hβ (by positivity)))
  error_nonneg := P.error_nonneg.trans hδ
  density_nonneg := P.density_nonneg.trans hβ
  bad := P.bad
  bad_density := P.bad_density.trans hβ
  pointwise := fun a x hx hax k out => (P.pointwise a x hx hax k out).trans hδ

theorem sampled_error {X : Type*} [Fintype X] [Nonempty X]
    (sample : X → Fin (n + 2) → ZMod N) (E : Finset X)
    (hE : ∀ x, x ∉ E → ∀ l, sample x l ∉ P.bad) (k : Fin 2) (out : Fin W.outputDim) :
    (𝔼 x, ∑ a, P.partition.cellWeight a (sample x) *
      ‖W.eval out (mixedSlotInput ((sample x (![0, 1] k)).val : ℤ) ((sample x (![1, 0] k)).val : ℤ) (fun l => ((sample x l.succ.succ).val : ℤ))) - P.partition.cellVector a k out (sample x)‖) ≤
      δ + 2 * (E.card : ℝ) / Fintype.card X := by
  exact weighted_partition_mean_error E
    (fun a x => P.partition.cellWeight a (sample x))
    (fun a x => P.partition.cellVector a k out (sample x)) _ P.error_nonneg
    (fun a x => P.partition.cellWeight_nonneg a (sample x))
    (fun x => P.partition.cellWeight_total (sample x))
    (fun a x => P.partition.cellVector_norm a k out (sample x))
    (fun x => W.norm_eval out _) (fun a x hx hax => P.pointwise a (sample x) (hE x hx) hax k out)

theorem sampled_approximation {X : Type*} [Fintype X] [Nonempty X]
    (sample : X → Fin (n + 2) → ZMod N) (E : Finset X)
    (hE : ∀ x, x ∉ E → ∀ l, sample x l ∉ P.bad) (k : Fin 2) (out : Fin W.outputDim) :
    (𝔼 x, ‖W.eval out (mixedSlotInput ((sample x (![0, 1] k)).val : ℤ) ((sample x (![1, 0] k)).val : ℤ) (fun l => ((sample x l.succ.succ).val : ℤ))) -
      ∑ a, (P.partition.cellWeight a (sample x) : ℂ) * P.partition.cellVector a k out (sample x)‖) ≤
      δ + 2 * (E.card : ℝ) / Fintype.card X := by
  apply le_trans _ (P.sampled_error sample E hE k out)
  exact Finset.expect_le_expect (fun x _ => norm_sub_positive_sum_le_weighted
    (fun a => P.partition.cellWeight a (sample x))
    (fun a => P.partition.cellVector a k out (sample x)) _
    (fun a => P.partition.cellWeight_nonneg a (sample x)) (P.partition.cellWeight_total (sample x)))

end NativeMixedPointwisePartition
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

variable {n m : ℕ} {p q r : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p} {i j : Fin (W.tensorPower m).outputDim}
  {V : NativeSampleCorrelation (fun _ : Fin (n + 2) => 1) (n + 1) q
    Finset.univ (fun z : Fin (n + 2) → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => (W.tensorPower m).mixedAntisymmetric i j (fun k => ((z k).val : ℤ)))}
  (R : NativePolynomialOrbitFactors (pi V.mixedPairModels)
    V.mixedPairPolynomial (piFrequency V.mixedPairFrequencies)
    (fun _ : Fin (n + 2) => (N : ℝ)) r)

theorem select_mixed_pointwise_partition {b c : ℝ}
    (hlocal : R.HasMixedPairLocalApproximation b) (hred : R.HasMixedPairFrozenReduction c) :
    ∃ P : ℕ, 0 < P ∧ (P : ℝ) ≤ Real.exp b ∧
      ∀ {I : Type*} [Fintype I] (B : Finset (ZMod N))
        (A : I → (Fin (n + 2) → ZMod N) → ℝ) {ρ : ℝ}, 0 ≤ ρ →
        (∀ j x, 0 ≤ A j x) → (∀ x, ∑ j, A j x = 1) →
        (∀ j x y, (∀ i, x i ∉ B) → (∀ i, y i ∉ B) → 0 < A j x → 0 < A j y →
          (∀ i, (P : ℤ) ∣ ((x i).val : ℤ) - (y i).val) ∧
          (∀ i, |((x i).val : ℝ) - (y i).val| ≤ (N : ℝ) * ρ)) →
        ∃ y : I → (Fin (n + 2) → ZMod N),
          (∀ j, NativeIntegerVectorEquivalence (n + 1) c
            (R.mixedPairAnchoredVector (fun i => ((y j i).val : ℤ)) 0)
            (R.mixedPairAnchoredVector (fun i => ((y j i).val : ℤ)) 1)) ∧
          ∀ a x, (∀ l, x l ∉ B) → 0 < A a x →
            ∀ (k : Fin 2) (out : Fin W.outputDim),
              ‖W.eval out (mixedSlotInput ((x (![0, 1] k)).val : ℤ) ((x (![1, 0] k)).val : ℤ) (fun l => ((x l.succ.succ).val : ℤ))) -
                R.mixedPairAnchoredVector (fun l => ((y a l).val : ℤ)) k out
                  (fun l => ((x l).val : ℤ))‖ ≤ Real.exp b * ρ := by
  classical
  obtain ⟨P, hP, hPb, hmodel⟩ := hlocal
  refine ⟨P, hP, hPb, ?_⟩
  intro I _ B A ρ hρ hA hsum hcells
  let v := fun (x : Fin (n + 2) → ZMod N) (i : Fin (n + 2)) => ((x i).val : ℤ)
  have hv (x : Fin (n + 2) → ZMod N) (i : Fin (n + 2)) : |(v x i : ℝ)| ≤ (N : ℝ) := by
    simp only [v, Int.cast_natCast]
    rw [abs_of_nonneg (Nat.cast_nonneg ((x i).val))]
    exact Nat.cast_le.mpr (x i).val_lt.le
  have hchoose (j : I) : ∃ y : Fin (n + 2) → ZMod N,
      ∀ x, (∀ i, x i ∉ B) → 0 < A j x → (∀ i, y i ∉ B) ∧ 0 < A j y := by
    by_cases h : ∃ y, (∀ i, y i ∉ B) ∧ 0 < A j y
    · obtain ⟨y, hy⟩ := h
      exact ⟨y, fun _ _ _ => hy⟩
    · exact ⟨0, fun x hx hAx => False.elim (h ⟨x, hx, hAx⟩)⟩
  choose y hy using hchoose
  refine ⟨y, fun j => R.mixedPairFrozenEquivalence_at hred (v (y j)) (hv (y j)), ?_⟩
  intro a x hx hax k out
  obtain ⟨hy', hAy⟩ := hy a x hx hax
  obtain ⟨hres, hnear⟩ := hcells a x (y a) hx hy' hax hAy
  exact hmodel (v (y a)) (hv (y a)) k out (v x) ρ hρ (hv x) hres
    (by simpa only [v, Int.cast_natCast] using hnear)

end NativePolynomialOrbitFactors

theorem exists_mixed_pointwise_partition (n a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q r b c t : ℝ} {m : ℕ}
      {W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p}
      {N : ℕ} [NeZero N] {i j : Fin (W.tensorPower m).outputDim}
      {V : NativeSampleCorrelation (fun _ : Fin (n + 2) => 1) (n + 1) q
        Finset.univ (fun z : Fin (n + 2) → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => (W.tensorPower m).mixedAntisymmetric i j (fun k => ((z k).val : ℤ)))}
      (R : NativePolynomialOrbitFactors (pi V.mixedPairModels)
        V.mixedPairPolynomial (piFrequency V.mixedPairFrequencies)
        (fun _ : Fin (n + 2) => (N : ℝ)) r),
      R.HasMixedPairLocalApproximation b → R.HasMixedPairFrozenReduction c →
      0 ≤ t → b ≤ t → c ≤ t → ∀ {ρ : ℝ}, 0 < ρ → 1 / ρ ≤ Real.exp ((t + 2) ^ a) →
      Nonempty (NativeMixedPointwisePartition R ((t + C) ^ C)
        (Real.exp t * ρ) (6 * ρ + 3 / N)) := by
  obtain ⟨B, _, hpartition⟩ := exists_interval_residue_partition a
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (X + 60 + Polynomial.C (n + 2) * (X + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro p q r b c t m W N _ i j V R hlocal hred ht hbt hct ρ hρ hprec
  obtain ⟨P, hP, hPb, hselect⟩ := R.select_mixed_pointwise_partition hlocal hred
  let : NeZero P := ⟨hP.ne'⟩
  have hPt : (P : ℝ) ≤ Real.exp t := hPb.trans (Real.exp_le_exp.mpr hbt)
  obtain ⟨cells, hn, hcard, A, hA, hsum, hdiam⟩ := hpartition N P ht hPt hρ hprec
  have htotal : t + 60 + ((n + 2 : ℕ) : ℝ) * (t + B) ^ B ≤ (t + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget t ht
  have hpow : 0 ≤ (t + B) ^ B := by positivity
  have hdim : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 2 by omega)
  have hmul : 0 ≤ ((n + 2 : ℕ) : ℝ) * (t + B) ^ B := mul_nonneg (by linarith) hpow
  have htC : t ≤ (t + C) ^ C := by linarith
  have hdimCost : ((n + 2 : ℕ) : ℝ) * (t + B) ^ B ≤ (t + C) ^ C := by linarith
  have hcost : (t + B) ^ B ≤ (t + C) ^ C :=
    (le_mul_of_one_le_left hpow hdim).trans hdimCost
  let w := productPartitionWeight (fun _ : Fin (n + 2) => A)
  let E := cyclicWrapExceptional (0 : ZMod N) ρ
  have hnonneg : ∀ i j x, 0 ≤ (fun _ : Fin (n + 2) => A) i j x :=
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
  obtain ⟨y, hequiv, hpoint⟩ := hselect E w hρ.le hw hwSum hcells
  let δ := Real.exp t * ρ
  let β := 6 * ρ + 3 / (N : ℝ)
  have hδ : 0 ≤ δ := mul_nonneg (Real.exp_nonneg _) hρ.le
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hbad : (E.card : ℝ) / N ≤ β := cyclicWrapExceptional_density_le (0 : ZMod N) hρ.le
  have hcard' : (Fintype.card (Fin (n + 2) → Fin cells × ZMod P) : ℝ) ≤ Real.exp ((t + C) ^ C) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    calc
      _ ≤ (Real.exp ((t + B) ^ B)) ^ (n + 2) := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard (n + 2)
      _ = Real.exp (((n + 2 : ℕ) : ℝ) * (t + B) ^ B) := (Real.exp_nat_mul _ (n + 2)).symm
      _ ≤ _ := Real.exp_le_exp.mpr hdimCost
  have hpoint' (a) (x) (hx : ∀ l, x l ∉ E) (hax : 0 < w a x) (k : Fin 2) (out : Fin W.outputDim) :
      ‖W.eval out (mixedSlotInput ((x (![0, 1] k)).val : ℤ) ((x (![1, 0] k)).val : ℤ) (fun l => ((x l.succ.succ).val : ℤ))) - R.mixedPairAnchoredVector
        (fun l => ((y a l).val : ℤ)) k out (fun l => ((x l).val : ℤ))‖ ≤ δ :=
    (hpoint a x hx hax k out).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hbt) hρ.le)
  have herr (k : Fin 2) (out : Fin W.outputDim) :
      (𝔼 x : Fin (n + 2) → ZMod N, ∑ a, w a x *
        ‖W.eval out (mixedSlotInput ((x (![0, 1] k)).val : ℤ) ((x (![1, 0] k)).val : ℤ) (fun l => ((x l.succ.succ).val : ℤ))) - R.mixedPairAnchoredVector
          (fun l => ((y a l).val : ℤ)) k out (fun l => ((x l).val : ℤ))‖) ≤ δ + 2 * ((n + 2 : ℕ) : ℝ) * β := by
    have h := weighted_partition_mean_error (coordinateExceptional E) w
      (fun a x => R.mixedPairAnchoredVector (fun l => ((y a l).val : ℤ)) k out
        (fun l => ((x l).val : ℤ))) _ hδ hw hwSum
      (fun a x => R.mixedPairAnchoredVector_norm _ _ _ _)
      (fun x => W.norm_eval out _) (fun a x hx hax =>
        hpoint' a x ((not_mem_coordinateExceptional E x).mp hx) hax k out)
    have hd : ((coordinateExceptional (ι := Fin (n + 2)) E).card : ℝ) / Fintype.card (Fin (n + 2) → ZMod N) ≤
        ((n + 2 : ℕ) : ℝ) * ((E.card : ℝ) / N) := by
      simpa only [Fintype.card_fin, ZMod.card, Nat.cast_ofNat, mul_div_assoc] using
        coordinateExceptional_density_le (ι := Fin (n + 2)) E
    have hbad' : ((n + 2 : ℕ) : ℝ) * ((E.card : ℝ) / N) ≤ ((n + 2 : ℕ) : ℝ) * β :=
      mul_le_mul_of_nonneg_left hbad (Nat.cast_nonneg _)
    have hsmall := hd.trans hbad'
    rw [mul_div_assoc] at h
    linarith
  let core : NativeMixedPairPartition R ((t + C) ^ C) (δ + 2 * ((n + 2 : ℕ) : ℝ) * β) := {
    I := Fin cells × ZMod P
    card_bound := hcard'
    weight := A
    positive := fun j => (hA j).mono le_rfl hcost
    total := hsum
    anchor := y
    equivalence := fun j => (hequiv j).mono (hct.trans htC)
    weighted_approximation := herr }
  exact ⟨{
    partition := core
    error_nonneg := hδ
    density_nonneg := hβ
    bad := E
    bad_density := hbad
    pointwise := hpoint' }⟩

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

def mixedDiagonalSample {n : ℕ} {X : Type*} (x : Fin 2 → X) : Fin (n + 2) → X :=
  Fin.cases (x 0) (fun _ => x 1)

theorem mixedDiagonalSample_avoids {n : ℕ} {X : Type*} (B : Set X) (x : Fin 2 → X)
    (hx : ∀ k, x k ∉ B) : ∀ l, mixedDiagonalSample (n := n) x l ∉ B := by
  intro l
  refine Fin.cases ?_ ?_ l
  · exact hx 0
  · intro _
    exact hx 1

variable {n m : ℕ} {p q r : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p} {i j : Fin (W.tensorPower m).outputDim}
  {V : NativeSampleCorrelation (fun _ : Fin (n + 2) => 1) (n + 1) q
    Finset.univ (fun z : Fin (n + 2) → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => (W.tensorPower m).mixedAntisymmetric i j (fun k => ((z k).val : ℤ)))}
  {R : NativePolynomialOrbitFactors (pi V.mixedPairModels)
    V.mixedPairPolynomial (piFrequency V.mixedPairFrequencies)
    (fun _ : Fin (n + 2) => (N : ℝ)) r}

namespace NativeMixedPointwisePartition

attribute [local instance] NativeMixedPairPartition.finite

variable {b δ β : ℝ} (P : NativeMixedPointwisePartition R b δ β)

theorem weighted_diagonal_error (out : Fin W.outputDim) :
    (𝔼 x : Fin 2 → ZMod N, ∑ a, P.partition.cellWeight a (mixedDiagonalSample (n := n) x) *
      ‖W.eval out (mixedSlotInput ((x 0).val : ℤ) ((x 1).val : ℤ) (fun _ => ((x 1).val : ℤ))) -
        P.partition.cellVector a 0 out (mixedDiagonalSample (n := n) x)‖) ≤ δ + 4 * β := by
  let E := coordinateExceptional (ι := Fin 2) P.bad
  have h := P.sampled_error (mixedDiagonalSample (n := n)) E (fun x hx =>
    mixedDiagonalSample_avoids (n := n) (P.bad : Set (ZMod N)) x ((not_mem_coordinateExceptional P.bad x).mp hx)) 0 out
  have hd : (E.card : ℝ) / Fintype.card (Fin 2 → ZMod N) ≤ 2 * β := by
    have hD := coordinateExceptional_density_le (ι := Fin 2) P.bad
    simp only [Fintype.card_fin, ZMod.card, Nat.cast_ofNat, mul_div_assoc] at hD
    exact hD.trans (mul_le_mul_of_nonneg_left P.bad_density (by norm_num))
  change (𝔼 x : Fin 2 → ZMod N, ∑ a, P.partition.cellWeight a (mixedDiagonalSample (n := n) x) *
      ‖W.eval out (mixedSlotInput ((x 0).val : ℤ) ((x 1).val : ℤ) (fun _ => ((x 1).val : ℤ))) -
        P.partition.cellVector a 0 out (mixedDiagonalSample (n := n) x)‖) ≤
    δ + 2 * (E.card : ℝ) / Fintype.card (Fin 2 → ZMod N) at h
  rw [mul_div_assoc] at h
  linarith

theorem diagonal_approximation (out : Fin W.outputDim) :
    (𝔼 x : Fin 2 → ZMod N,
      ‖W.eval out (mixedSlotInput ((x 0).val : ℤ) ((x 1).val : ℤ) (fun _ => ((x 1).val : ℤ))) -
        ∑ a, (P.partition.cellWeight a (mixedDiagonalSample (n := n) x) : ℂ) *
          P.partition.cellVector a 0 out (mixedDiagonalSample (n := n) x)‖) ≤ δ + 4 * β := by
  apply le_trans _ (P.weighted_diagonal_error out)
  exact Finset.expect_le_expect (fun x _ => norm_sub_positive_sum_le_weighted
    (fun a => P.partition.cellWeight a (mixedDiagonalSample (n := n) x))
    (fun a => P.partition.cellVector a 0 out (mixedDiagonalSample (n := n) x)) _
    (fun a => P.partition.cellWeight_nonneg a (mixedDiagonalSample (n := n) x))
    (P.partition.cellWeight_total (mixedDiagonalSample (n := n) x)))

end NativeMixedPointwisePartition

theorem exists_mixed_diagonal_partition (n : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q r b c t e : ℝ} {m : ℕ}
      {W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p}
      {N : ℕ} [NeZero N] {i j : Fin (W.tensorPower m).outputDim}
      {V : NativeSampleCorrelation (fun _ : Fin (n + 2) => 1) (n + 1) q
        Finset.univ (fun z : Fin (n + 2) → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => (W.tensorPower m).mixedAntisymmetric i j (fun k => ((z k).val : ℤ)))}
      (R : NativePolynomialOrbitFactors (pi V.mixedPairModels)
        V.mixedPairPolynomial (piFrequency V.mixedPairFrequencies)
        (fun _ : Fin (n + 2) => (N : ℝ)) r),
      R.HasMixedPairLocalApproximation b → R.HasMixedPairFrozenReduction c →
      0 ≤ t → 0 ≤ e → b ≤ t → c ≤ t → Real.exp ((t + e + C) ^ C) ≤ (N : ℝ) →
      ∃ δ β : ℝ, ∃ _P : NativeMixedPointwisePartition R ((t + e + C) ^ C) δ β,
        δ + 4 * β ≤ Real.exp (-e) := by
  obtain ⟨A, _, hpartition⟩ := exists_mixed_pointwise_partition n 2
  let X : Polynomial ℕ := Polynomial.X
  let T := X + 100
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((T + Polynomial.C A) ^ A + 2 * T)
  refine ⟨C, hC, ?_⟩
  intro p q r b c t e m W N _ i j V R hlocal hred ht he hbt hct hN
  let u := t + e + 100
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hsum : (u + A) ^ A + 2 * u ≤ (t + e + C) ^ C := by
    simpa [X, T, u, Polynomial.eval₂_pow] using hbudget (t + e) (add_nonneg ht he)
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
  obtain ⟨P⟩ := hpartition R hlocal hred hu
    (hbt.trans (by dsimp [u]; linarith)) (hct.trans (by dsimp [u]; linarith)) hρ hprec
  have hrecip : 1 / (N : ℝ) ≤ ρ := by
    have h := one_div_le_one_div_of_le (Real.exp_pos (2 * u))
      ((Real.exp_le_exp.mpr hscale).trans hN)
    simpa only [ρ, one_div, Real.exp_neg] using h
  have hρle : ρ ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith)
  have hthree : (3 : ℝ) / N ≤ 3 * ρ := by
    calc
      _ = 3 * (1 / (N : ℝ)) := by ring
      _ ≤ 3 * ρ := mul_le_mul_of_nonneg_left hrecip (by norm_num)
  have hδ : Real.exp u * ρ = Real.exp (-u) := by
    dsimp [ρ]
    rw [← Real.exp_add]
    congr 1
    ring
  refine ⟨Real.exp u * ρ, 6 * ρ + 3 / N, P.mono hcost le_rfl le_rfl, ?_⟩
  calc
    _ ≤ 37 * Real.exp (-u) := by rw [hδ]; linarith
    _ ≤ Real.exp 100 * Real.exp (-u) := by
      gcongr
      linarith [Real.add_one_le_exp (100 : ℝ)]
    _ = Real.exp (100 - u) := by simp only [← Real.exp_add, sub_eq_add_neg]
    _ ≤ _ := Real.exp_le_exp.mpr (by dsimp [u]; linarith)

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
  NativeMixedPairPartition.finite

namespace NativeMixedPointwisePartition

variable {n m : ℕ} {p q r b δ β : ℝ} {N : ℕ} [NeZero N]
  {W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p}
  {i j : Fin (W.tensorPower m).outputDim}
  {V : NativeSampleCorrelation (fun _ : Fin (n + 2) => 1) (n + 1) q
    Finset.univ (fun z : Fin (n + 2) → ZMod N => fun k => ((z k).val : ℤ))
    (fun z => (W.tensorPower m).mixedAntisymmetric i j (fun k => ((z k).val : ℤ)))}
  {R : NativePolynomialOrbitFactors (pi V.mixedPairModels)
    V.mixedPairPolynomial (piFrequency V.mixedPairFrequencies)
    (fun _ : Fin (n + 2) => (N : ℝ)) r}
  (P : NativeMixedPointwisePartition R b δ β)

theorem weighted_two_variable_error (π : Fin (n + 2) → Fin 2)
    (k : Fin 2) (out : Fin W.outputDim) :
    (𝔼 x : Fin 2 → ZMod N, ∑ a, P.partition.cellWeight a (fun l => x (π l)) *
      ‖W.eval out (mixedSlotInput ((x (π (![0, 1] k))).val : ℤ) ((x (π (![1, 0] k))).val : ℤ) (fun l => ((x (π l.succ.succ)).val : ℤ))) -
        P.partition.cellVector a k out (fun l => x (π l))‖) ≤ δ + 4 * β := by
  let E := coordinateExceptional (ι := Fin 2) P.bad
  have h := P.sampled_error (fun x l => x (π l)) E
    (fun x hx l => (not_mem_coordinateExceptional P.bad x).mp hx (π l)) k out
  have hd : (E.card : ℝ) / Fintype.card (Fin 2 → ZMod N) ≤ 2 * β := by
    have hD := coordinateExceptional_density_le (ι := Fin 2) P.bad
    simp only [Fintype.card_fin, ZMod.card, Nat.cast_ofNat, mul_div_assoc] at hD
    exact hD.trans (mul_le_mul_of_nonneg_left P.bad_density (by norm_num))
  rw [mul_div_assoc] at h
  linarith

theorem weighted_two_variable_exchange_error (π : Fin (n + 2) → Fin 2) (out₀ out₁ : Fin W.outputDim) :
    (𝔼 x : Fin 2 → ZMod N, ∑ a, P.partition.cellWeight a (fun l => x (π l)) *
      ‖W.eval out₀ (mixedSlotInput ((x (π 0)).val : ℤ) ((x (π 1)).val : ℤ) (fun l => ((x (π l.succ.succ)).val : ℤ))) *
          star (W.eval out₁ (mixedSlotInput ((x (π 1)).val : ℤ) ((x (π 0)).val : ℤ) (fun l => ((x (π l.succ.succ)).val : ℤ)))) -
        P.partition.cellVector a 0 out₀ (fun l => x (π l)) *
          star (P.partition.cellVector a 1 out₁ (fun l => x (π l)))‖) ≤ 2 * (δ + 4 * β) := by
  let err := fun (k : Fin 2) (out : Fin W.outputDim) (a : Fin (n + 2) → P.partition.I)
      (x : Fin 2 → ZMod N) =>
    ‖W.eval out (mixedSlotInput ((x (π (![0, 1] k))).val : ℤ) ((x (π (![1, 0] k))).val : ℤ) (fun l => ((x (π l.succ.succ)).val : ℤ))) -
      P.partition.cellVector a k out (fun l => x (π l))‖
  have hbound (k : Fin 2) (out : Fin W.outputDim) :
      (𝔼 x : Fin 2 → ZMod N, ∑ a, P.partition.cellWeight a (fun l => x (π l)) * err k out a x) ≤
        δ + 4 * β := P.weighted_two_variable_error π k out
  calc
    _ ≤ 𝔼 x : Fin 2 → ZMod N, ∑ a, P.partition.cellWeight a (fun l => x (π l)) *
        (err 0 out₀ a x + err 1 out₁ a x) := by
      apply Finset.expect_le_expect
      intro x _
      apply Finset.sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_left _ (P.partition.cellWeight_nonneg _ _)
      exact norm_mul_star_sub_mul_star_le_of_le_one (W.norm_eval out₁ _)
        (P.partition.cellVector_norm a 0 out₀ _)
    _ = (𝔼 x : Fin 2 → ZMod N, ∑ a, P.partition.cellWeight a (fun l => x (π l)) * err 0 out₀ a x) +
        (𝔼 x : Fin 2 → ZMod N, ∑ a, P.partition.cellWeight a (fun l => x (π l)) * err 1 out₁ a x) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.expect_add_distrib]
    _ ≤ _ := by linarith [hbound 0 out₀, hbound 1 out₁]

theorem two_variable_exchange_approximation (π : Fin (n + 2) → Fin 2) (out₀ out₁ : Fin W.outputDim) :
    (𝔼 x : Fin 2 → ZMod N,
      ‖W.eval out₀ (mixedSlotInput ((x (π 0)).val : ℤ) ((x (π 1)).val : ℤ) (fun l => ((x (π l.succ.succ)).val : ℤ))) *
          star (W.eval out₁ (mixedSlotInput ((x (π 1)).val : ℤ) ((x (π 0)).val : ℤ) (fun l => ((x (π l.succ.succ)).val : ℤ)))) -
        ∑ a, (P.partition.cellWeight a (fun l => x (π l)) : ℂ) *
          (P.partition.cellVector a 0 out₀ (fun l => x (π l)) *
            star (P.partition.cellVector a 1 out₁ (fun l => x (π l))))‖) ≤ 2 * (δ + 4 * β) := by
  apply le_trans _ (P.weighted_two_variable_exchange_error π out₀ out₁)
  exact Finset.expect_le_expect (fun x _ => norm_sub_positive_sum_le_weighted
    (fun a => P.partition.cellWeight a (fun l => x (π l)))
    (fun a => P.partition.cellVector a 0 out₀ (fun l => x (π l)) *
      star (P.partition.cellVector a 1 out₁ (fun l => x (π l)))) _
    (fun a => P.partition.cellWeight_nonneg a _) (P.partition.cellWeight_total _))

end NativeMixedPointwisePartition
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
  NativeMixedPairPartition.finite

theorem exists_mixed_sampled_exchange (n : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q r b δ β : ℝ} {m N : ℕ} [NeZero N]
      {W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p}
      {i j : Fin (W.tensorPower m).outputDim}
      {V : NativeSampleCorrelation (fun _ : Fin (n + 2) => 1) (n + 1) q
        Finset.univ (fun z : Fin (n + 2) → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => (W.tensorPower m).mixedAntisymmetric i j (fun k => ((z k).val : ℤ)))}
      {R : NativePolynomialOrbitFactors (pi V.mixedPairModels)
        V.mixedPairPolynomial (piFrequency V.mixedPairFrequencies)
        (fun _ : Fin (n + 2) => (N : ℝ)) r}
      (P : NativeMixedPointwisePartition R b δ β), 0 ≤ b →
      ∃ G : (Fin (n + 2) → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ,
        (∀ π a c, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) (n + 1)
          ((b + C) ^ C) (G π a c))) ∧
        (∀ π a c (x : Fin 2 → ZMod N), G π a c (fun z => ((x z).val : ℤ)) =
          ∑ cell, (P.partition.cellWeight cell (fun l => x (π l)) : ℂ) *
            (P.partition.cellVector cell 0 a (fun l => x (π l)) *
              star (P.partition.cellVector cell 1 c (fun l => x (π l))))) ∧
        (∀ π a c (x : Fin 2 → ZMod N), ‖G π a c (fun z => ((x z).val : ℤ))‖ ≤ 1) ∧
        (∀ π a c, (𝔼 x : Fin 2 → ZMod N,
          ‖W.eval a (mixedSlotInput ((x (π 0)).val : ℤ) ((x (π 1)).val : ℤ) (fun l => ((x (π l.succ.succ)).val : ℤ))) *
              star (W.eval c (mixedSlotInput ((x (π 1)).val : ℤ) ((x (π 0)).val : ℤ) (fun l => ((x (π l.succ.succ)).val : ℤ)))) -
            G π a c (fun z => ((x z).val : ℤ))‖) ≤ 2 * (δ + 4 * β)) := by
  obtain ⟨A, _, hpartition⟩ := exists_positive_partition_integer_expansion
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((X + Polynomial.C (n + 2) + Polynomial.C A) ^ A)
  refine ⟨C, hC, ?_⟩
  intro p q r b δ β m N _ W i j V R P hb
  classical
  let t := b + ((n + 2 : ℕ) : ℝ)
  have hdim : (0 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hbt : b ≤ t := by dsimp [t]; linarith
  have hσ : (Fintype.card (Fin (n + 2)) : ℝ) ≤ t := by simp only [Fintype.card_fin]; dsimp [t]; linarith
  let v := fun (cell : Fin (n + 2) → P.partition.I) (ac : Fin W.outputDim × Fin W.outputDim)
      (x : Fin (n + 2) → ℤ) =>
    R.mixedPairAnchoredVector (fun k => ((P.partition.anchor cell k).val : ℤ)) 0 ac.1 x *
      star (R.mixedPairAnchoredVector (fun k => ((P.partition.anchor cell k).val : ℤ)) 1 ac.2 x)
  have hv (cell : Fin (n + 2) → P.partition.I) (ac : Fin W.outputDim × Fin W.outputDim) :
      Nonempty (NativeIntegerExpansion (fun _ : Fin (n + 2) => 1) (n + 1) t (v cell ac)) :=
    ((P.partition.equivalence cell).mono hbt).expansion ac.1 ac.2
  obtain ⟨F, hF, hFeval⟩ := hpartition ht hσ
    (P.partition.card_bound.trans (Real.exp_le_exp.mpr hbt))
    (fun cell k => P.partition.weight (cell k)) v
    (fun cell k => (P.partition.positive (cell k)).mono (by omega : 1 ≤ n + 1) hbt) hv
  let G := fun (π : Fin (n + 2) → Fin 2) (a c : Fin W.outputDim) (x : Fin 2 → ℤ) =>
    F (a, c) (fun l => x (π l))
  have hcost : (t + A) ^ A ≤ (b + C) ^ C := by
    simpa [X, t, Polynomial.eval₂_pow] using hbudget b hb
  have hexp (π : Fin (n + 2) → Fin 2) (a c : Fin W.outputDim) :
      Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) (n + 1) ((b + C) ^ C) (G π a c)) := by
    let f : Fin (n + 2) → ((Fin 2 → ℤ) →+ ℤ) :=
      fun k => ⟨⟨fun x => x (π k), rfl⟩, fun _ _ => rfl⟩
    exact ⟨((Classical.choice (hF (a, c))).linearPullbackHom f).mono hcost⟩
  have heval (π : Fin (n + 2) → Fin 2) (a c : Fin W.outputDim) (x : Fin 2 → ZMod N) :
      G π a c (fun z => ((x z).val : ℤ)) =
        ∑ cell, (P.partition.cellWeight cell (fun l => x (π l)) : ℂ) *
          (P.partition.cellVector cell 0 a (fun l => x (π l)) *
            star (P.partition.cellVector cell 1 c (fun l => x (π l)))) :=
    hFeval (a, c) (fun l => x (π l))
  refine ⟨G, hexp, heval, ?_, ?_⟩
  · intro π a c x
    rw [heval]
    apply norm_positive_partition_sum_le_one
      (fun cell => P.partition.cellWeight cell (fun l => x (π l)))
      (fun cell => P.partition.cellVector cell 0 a (fun l => x (π l)) *
        star (P.partition.cellVector cell 1 c (fun l => x (π l))))
      (fun cell => P.partition.cellWeight_nonneg cell _) (P.partition.cellWeight_total _)
    intro cell
    rw [norm_mul, norm_star]
    exact (mul_le_mul_of_nonneg_right (P.partition.cellVector_norm cell 0 a _)
      (norm_nonneg _)).trans (by
        simpa only [one_mul] using P.partition.cellVector_norm cell 1 c _)
  · intro π a c
    simpa only [heval] using P.two_variable_exchange_approximation π a c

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

theorem exists_mixed_precise_sampled_exchange (n : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q r e : ℝ} {m : ℕ} [NeZero m]
      {W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex (n + 1) => 1) p}
      {N : ℕ} [NeZero N] {i j : Fin (W.tensorPower m).outputDim}
      {V : NativeSampleCorrelation (fun _ : Fin (n + 2) => 1) (n + 1) q
        Finset.univ (fun z : Fin (n + 2) → ZMod N => fun k => ((z k).val : ℤ))
        (fun z => (W.tensorPower m).mixedAntisymmetric i j (fun k => ((z k).val : ℤ)))}
      (_R : NativePolynomialOrbitFactors (pi V.mixedPairModels)
        V.mixedPairPolynomial (piFrequency V.mixedPairFrequencies)
        (fun _ : Fin (n + 2) => (N : ℝ)) r),
      0 ≤ r → 0 ≤ e → Real.exp ((tensorPowerBudget m p + q + r + e + C) ^ C) ≤ (N : ℝ) →
      ∃ G : (Fin (n + 2) → Fin 2) → Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ,
        (∀ π a c, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) (n + 1)
          ((tensorPowerBudget m p + q + r + e + C) ^ C) (G π a c))) ∧
        (∀ π a c (x : Fin 2 → ZMod N), ‖G π a c (fun z => ((x z).val : ℤ))‖ ≤ 1) ∧
        (∀ π a c, (𝔼 x : Fin 2 → ZMod N,
          ‖W.eval a (mixedSlotInput ((x (π 0)).val : ℤ) ((x (π 1)).val : ℤ) (fun l => ((x (π l.succ.succ)).val : ℤ))) *
              star (W.eval c (mixedSlotInput ((x (π 1)).val : ℤ) ((x (π 0)).val : ℤ) (fun l => ((x (π l.succ.succ)).val : ℤ)))) -
            G π a c (fun z => ((x z).val : ℤ))‖) ≤ Real.exp (-e)) := by
  obtain ⟨a, _, hlocal⟩ := exists_mixed_pair_local_approximation n
  obtain ⟨b, _, hfrozen⟩ := exists_mixed_pair_frozen_reduction n
  obtain ⟨d, _, hpartition⟩ := exists_mixed_diagonal_partition n
  obtain ⟨c, _, hexchange⟩ := exists_mixed_sampled_exchange n
  let X : Polynomial ℕ := Polynomial.X
  let T := (X + Polynomial.C a) ^ a + (X + Polynomial.C b) ^ b
  let Z := (T + X + 1 + Polynomial.C d) ^ d
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (Z + (Z + Polynomial.C c) ^ c)
  refine ⟨C, hC, ?_⟩
  intro p q r e m _ W N _ i j V R hr he hN
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hk : 0 ≤ tensorPowerBudget m p := hp.trans (tensorPowerBudget_bounds m hp).1
  have hq : 0 ≤ q := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  let v := tensorPowerBudget m p + q + r + e
  let t := (v + a) ^ a + (v + b) ^ b
  let z := (t + (e + 1) + d) ^ d
  let zmax := (t + v + 1 + d) ^ d
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hzm : 0 ≤ zmax := by dsimp [zmax]; positivity
  have hzz : z ≤ zmax := by
    apply pow_le_pow_left₀ (by positivity)
    dsimp [v]
    linarith
  have hsum : zmax + (zmax + c) ^ c ≤ (v + C) ^ C := by
    simpa [X, T, Z, zmax, t, Polynomial.eval₂_pow] using hbudget v hv
  have hzC : z ≤ (v + C) ^ C :=
    hzz.trans ((le_add_of_nonneg_right (by positivity)).trans hsum)
  have hcost : (z + c) ^ c ≤ (v + C) ^ C :=
    (pow_le_pow_left₀ (by positivity) (by linarith : z + c ≤ zmax + c) c).trans
      ((le_add_of_nonneg_left hzm).trans hsum)
  have ha : (tensorPowerBudget m p + q + r + a) ^ a ≤ t := by
    apply le_trans _ (le_add_of_nonneg_right (by positivity))
    apply pow_le_pow_left₀ (by positivity)
    dsimp [v]
    linarith
  have hb : (tensorPowerBudget m p + q + r + b) ^ b ≤ t := by
    apply le_trans _ (le_add_of_nonneg_left (by positivity))
    apply pow_le_pow_left₀ (by positivity)
    dsimp [v]
    linarith
  obtain ⟨δ, β, P, herr⟩ := hpartition R (hlocal (W := W) R hr) (hfrozen (W := W) R hr)
    ht (by positivity : 0 ≤ e + 1) ha hb ((Real.exp_le_exp.mpr hzC).trans hN)
  obtain ⟨G, hG, _, hcap, herror⟩ := hexchange P hz
  refine ⟨G, fun π a c => ⟨(Classical.choice (hG π a c)).mono hcost⟩, hcap, ?_⟩
  intro π a c
  apply (herror π a c).trans
  have hhalf := exp_sub_one_le_half_exp (-e)
  have hid : -(e + 1) = -e - 1 := by ring
  rw [← hid] at hhalf
  linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.TranslationMajorTwistedCorrelationStepDropPolynomial
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialTranslationLie

open _root_.MvPolynomial _root_.OAI.MvPolynomial Module RationalFilteredNilmanifold
open scoped TensorProduct BigOperators NNReal

theorem majorTranslationDegreeReduced_twisted_integerEval
    {U : Type*} {m : ℕ} (w : Fin m → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (M : ℕ) (Ψ : PatchKernel m) (F : MvPolynomial (U ⊕ Fin m) ℝ)
    (hF : F ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
    (A : Fin m → MvPolynomial U ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i)
    (T : (Fin m → ℝ) → (Fin m → ZMod M) → ℂ)
    (x : U → ℤ) (β : Fin m → ℤ)
    (hβ : ∀ i, |eval (fun j => (x j : ℝ)) (A i) - (β i : ℝ)| ≤ 1 / 2) :
    twistedBufferedTranslationPhase M Ψ
        (specializeMajorParameters (RingHom.id ℝ) (fractionalCoefficientPolynomial F) 0) T
        (bchRealTranslationHom w d hwd
          ((weightedFiltration w d hwd).realification.polynomialOrbitEval
            (fun _ : U => 1) x
            (majorTranslationPolynomialOrbit w d hw hwd (fractionalCoefficientPolynomial F)
              (fractionalCoefficientPolynomial_mem_weightedSupportLE F
                (Sum.elim (fun _ : U => 1) w) d hF) A hA))) =
      T (fun i => eval (fun j => (x j : ℝ)) (A i) - (β i : ℝ))
          (fun i => (β i : ZMod M)) *
        (Ψ.value (fun i => eval (fun j => (x j : ℝ)) (A i) - (β i : ℝ)) : ℂ) *
        (Real.fourierChar (eval (fun j => ((Sum.elim x β j : ℤ) : ℝ)) F) : ℂ) := by
  rw [majorTranslationPolynomialOrbit_integerEval,
    twistedBufferedTranslationPhase_majorSymbol M Ψ _ _ T A _ β hβ]
  have hcast : Sum.elim (fun j => (x j : ℝ)) (fun i => (β i : ℝ)) =
      (fun j => ((Sum.elim x β j : ℤ) : ℝ)) := by
    funext j
    cases j <;> rfl
  rw [hcast, fractionalCoefficientPolynomial_fourierChar]

theorem exists_reduced_majorPolynomial_degree_twisted_correlation_step_drop
    (d : ℕ) (hd : 0 < d) :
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
      (Ψ : PatchKernel m) (F : MvPolynomial (U ⊕ Fin m) ℝ)
      (hF : F ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
      (A : Fin m → MvPolynomial U ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i)
      (K : ℝ≥0) (T : (Fin m → ℝ) → (Fin m → ZMod M) → ℂ)
      (_hT : ∀ x r, ‖T x r‖ ≤ 1) (_hLip : ∀ r, LipschitzWith K (fun x => T x r))
      (R : D.Niltest (fun _ : U => 1)) (p : ℝ), 0 ≤ p →
      (weightedTranslationResidueNilmanifold w d hw hwd M hM).GeometryComplexityLE p →
      Real.log (3 + (2 * twistedBufferedTranslationTermLip w d Ψ
        (((Fintype.card U + m + 1 : ℕ) : ℝ≥0) ^ d) K : ℝ≥0)) ≤ p →
      R.ComplexityLE p → (R.normBound : ℝ) ≤ 1 →
      ∀ (origin : U → ℤ) (lengths : U → ℕ), (∀ i, 0 < lengths i) →
      (Fintype.card U : ℝ) ≤ p →
      (∀ i, Real.exp ((p + C) ^ C) ≤ (lengths i : ℝ)) →
      ∀ (β : (U → ℤ) → Fin m → ℤ),
      (∀ x ∈ translatedIntegerBox origin lengths, ∀ i,
        |eval (fun j => (x j : ℝ)) (A i) - (β x i : ℝ)| ≤ 1 / 2) →
      Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox origin lengths,
        T (fun i => eval (fun j => (x j : ℝ)) (A i) - (β x i : ℝ))
            (fun i => (β x i : ZMod M)) *
          (Ψ.value (fun i => eval (fun j => (x j : ℝ)) (A i) - (β x i : ℝ)) : ℂ) *
          (Real.fourierChar (eval (fun j => ((Sum.elim x (β x) j : ℤ) : ℝ)) F) : ℂ) *
          R.eval x‖ →
      let N := pi (pairModels
        (weightedTranslationResidueNilmanifold w d hw hwd M hM) (D.raiseStep htd.le))
      ∃ (η : weightedSubalgebra w d →ₗ[ℚ] ℚ)
        (b : Basis (Fin (finrank ℚ (PairAlgebra (weightedSubalgebra w d) L)))
          ℚ (PairAlgebra (weightedSubalgebra w d) L))
        (ω : Fin (finrank ℚ (PairAlgebra (weightedSubalgebra w d) L)) → ℕ)
        (hLayers : ∀ j, N.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})),
        η (centralRationalElement w d hd 1) = 1 ∧
        (∀ i, rationalLogHeight
          (η ((weightedTranslationResidueNilmanifold w d hw hwd M hM).basis i)) ≤
            (p + C) ^ C) ∧
        (∀ i j, rationalLogHeight (N.basis.repr (b i) j) ≤ (p + C) ^ C) ∧
        N.filtration.ControlledSymbolFactorization b ω hLayers
          (pairFrequency η (0 : L →ₗ[ℚ] ℚ)) (fun i => (lengths i : ℝ))
          (pairOrbitSymbol (weightedTranslationResidueNilmanifold w d hw hwd M hM)
            (D.raiseStep htd.le)
            (majorTranslationPolynomialOrbit w d hw hwd (fractionalCoefficientPolynomial F)
              (fractionalCoefficientPolynomial_mem_weightedSupportLE F
                (Sum.elim (fun _ : U => 1) w) d hF) A hA)
            (D.raiseStepRealOrbit htd.le R.orbit) b ω hLayers) ((p + C) ^ C) := by
  obtain ⟨C, hC, hstep⟩ := exists_translation_major_twisted_correlation_step_drop d hd
  refine ⟨C, hC, ?_⟩
  intro U L _ _ _ _ m t e w hw hwd _ _ _ _ _ _ _ _ _ M hM D htd Ψ F hF A hA
    K T hT hLip R p hp hgeometry hbound hR hRcap origin lengths hlengths hU hlarge β hβ hcorr
  let B : ℝ≥0 := ((Fintype.card U + m + 1 : ℕ) : ℝ≥0) ^ d
  have hmass : realPolynomialMass (fractionalCoefficientPolynomial F) ≤ B := by
    change realPolynomialMass (fractionalCoefficientPolynomial F) ≤
      (((Fintype.card U + m + 1 : ℕ) : ℝ) ^ d)
    have hv : ∀ i : U ⊕ Fin m, 0 < Sum.elim (fun _ : U => 1) w i := by
      intro i
      cases i with
      | inl i => exact Nat.zero_lt_one
      | inr i => exact hw i
    have hh := fractionalCoefficientPolynomial_mass_le_of_weightedSupportLE F
      (Sum.elim (fun _ : U => 1) w) hv d hF
    simpa only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hh
  apply hstep w hw hwd M hM D htd Ψ
    (specializeMajorParameters (RingHom.id ℝ) (fractionalCoefficientPolynomial F) 0) B K
    (majorZeroParameterSlice_degree w hw (fractionalCoefficientPolynomial_mem_weightedSupportLE F
                (Sum.elim (fun _ : U => 1) w) d hF))
    ((majorZeroParameterSlice_mass _).trans hmass) T hT hLip
    (majorTranslationPolynomialOrbit w d hw hwd (fractionalCoefficientPolynomial F)
      (fractionalCoefficientPolynomial_mem_weightedSupportLE F
                (Sum.elim (fun _ : U => 1) w) d hF) A hA)
    R p hp hgeometry hbound hR hRcap origin lengths hlengths hU hlarge
  convert hcorr using 1
  congr 1
  apply Finset.expect_congr rfl
  intro x hx
  rw [majorTranslationDegreeReduced_twisted_integerEval w d hw hwd M Ψ F hF A hA T x (β x) (hβ x hx)]

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie

open _root_.MvPolynomial _root_.OAI.MvPolynomial Module VectorPolynomial RationalFilteredNilmanifold
open scoped TensorProduct BigOperators NNReal

theorem exists_reduced_majorPolynomial_degree_twisted_correlation_potential
    (d : ℕ) (hd : 0 < d) :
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
      (Ψ : PatchKernel m) (F : MvPolynomial (U ⊕ Fin m) ℝ)
      (hF : F ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
      (A : Fin m → MvPolynomial U ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i)
      (K : ℝ≥0) (T : (Fin m → ℝ) → (Fin m → ZMod M) → ℂ)
      (_hT : ∀ x r, ‖T x r‖ ≤ 1) (_hLip : ∀ r, LipschitzWith K (fun x => T x r))
      (R : D.Niltest (fun _ : U => 1)) (p : ℝ), 0 ≤ p →
      (weightedTranslationResidueNilmanifold w d hw hwd M hM).GeometryComplexityLE p →
      Real.log (3 + (2 * twistedBufferedTranslationTermLip w d Ψ
        (((Fintype.card U + m + 1 : ℕ) : ℝ≥0) ^ d) K : ℝ≥0)) ≤ p →
      R.ComplexityLE p → (R.normBound : ℝ) ≤ 1 →
      ∀ (origin : U → ℤ) (lengths : U → ℕ), (∀ i, 0 < lengths i) →
      (Fintype.card U : ℝ) ≤ p →
      (∀ i, Real.exp ((p + C) ^ C) ≤ (lengths i : ℝ)) →
      ∀ (β : (U → ℤ) → Fin m → ℤ),
      (∀ x ∈ translatedIntegerBox origin lengths, ∀ i,
        |eval (fun j => (x j : ℝ)) (A i) - (β x i : ℝ)| ≤ 1 / 2) →
      Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox origin lengths,
        T (fun i => eval (fun j => (x j : ℝ)) (A i) - (β x i : ℝ))
            (fun i => (β x i : ZMod M)) *
          (Ψ.value (fun i => eval (fun j => (x j : ℝ)) (A i) - (β x i : ℝ)) : ℂ) *
          (Real.fourierChar (eval (fun j => ((Sum.elim x (β x) j : ℤ) : ℝ)) F) : ℂ) *
          R.eval x‖ →
      let N := pi (pairModels
        (weightedTranslationResidueNilmanifold w d hw hwd M hM) (D.raiseStep htd.le))
      let orbit := majorTranslationPolynomialOrbit w d hw hwd (fractionalCoefficientPolynomial F)
        (fractionalCoefficientPolynomial_mem_weightedSupportLE F
          (Sum.elim (fun _ : U => 1) w) d hF) A hA
      let partner := D.raiseStepRealOrbit htd.le R.orbit
      ∃ (b : Basis (Fin (finrank ℚ (PairAlgebra (weightedSubalgebra w d) L)))
          ℚ (PairAlgebra (weightedSubalgebra w d) L))
        (ω : Fin (finrank ℚ (PairAlgebra (weightedSubalgebra w d) L)) → ℕ)
        (hLayers : ∀ j, N.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})),
        (∀ i j, rationalLogHeight (N.basis.repr (b i) j) ≤ (p + C)^C) ∧
      ∃ (l : ℕ) (E P S : N.filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
        (Vfast : LieSubalgebra ℚ (weightedSubalgebra w d)) (V : MvPolynomial (Fin m) ℚ) (q : ℕ),
        0 < l ∧ (l : ℝ) ≤ Real.exp ((p + C)^C) ∧
        E * P * S = pairOrbitSymbol (weightedTranslationResidueNilmanifold w d hw hwd M hM)
          (D.raiseStep htd.le) orbit partner b ω hLayers ∧
        N.filtration.SymbolSlowBound b ω hLayers (fun _ => 1)
          (fun i => (lengths i : ℝ)) (Real.exp ((p + C)^C)) E ∧
        N.filtration.SymbolRationalGrid b ω hLayers (fun _ => 1) l S ∧
        (∀ t : U → ℝ,
          eval₂ t ((weightedFiltration w d hwd).realSymbolRepresentative
            (weightedBasis w d hw) (weightedBasisGrade w d)
            (weightedFiltration_layer_eq_span w d hw hwd) (fun _ : U => 1)
            (realificationLieHom (N.filtration.filteredPolynomialSymbolMap
              (weightedFiltration w d hwd) (liePiEval (R := ℚ) true)
              (pairFirstProjection_filtered
                (weightedTranslationResidueNilmanifold w d hw hwd M hM) (D.raiseStep htd.le))
              (fun _ : U => 1)) P.coord)) ∈ realificationLieSubalgebra Vfast) ∧
        V.IsWeightedHomogeneous w d ∧
        (∀ x ∈ Vfast, ∀ z ∈ Vfast.toSubmodule.map
            (baseLinear.comp (weightedSubalgebra w d).subtype),
          eval z (scalarDirectionalDerivative x.val.base V) = eval z x.val.polynomial) ∧
        0 < q ∧ (q : ℝ) ≤ Real.exp ((p + C)^C) ∧
        (fun α => V.coeff α) ∈ denominatorGrid q ∧
        realPolynomialMass (MvPolynomial.map (algebraMap ℚ ℝ) V) ≤ Real.exp ((p + C)^C) ∧
        ∀ α, ((V.coeff α).num.natAbs : ℝ) ≤ Real.exp ((p + C)^C) ∧
          ((V.coeff α).den : ℝ) ≤ Real.exp ((p + C)^C) := by
  obtain ⟨a, ha, hdetect⟩ := exists_reduced_majorPolynomial_degree_twisted_correlation_step_drop d hd
  obtain ⟨c, hc, hpotential⟩ := exists_translationMajorDetectedPotential d hd
  obtain ⟨C, hC, hbudget⟩ := exists_translationMajor_detected_potential_budget a c
  refine ⟨C, hC, ?_⟩
  intro U L _ _ _ _ m t e w hw hwd _ _ _ _ _ _ _ _ _ M hM D htd Ψ F hF A hA
    K T hT hLip R p hp hgeometry hbound hR hRcap origin lengths hlengths hU hlarge β hβ hcorr
    N orbit partner
  let p₁ : ℝ := (p + a)^a
  have hp₁ : 0 ≤ p₁ := (translationMajor_initial_budget_bounds a ha p hp).1
  have hpp₁ : p ≤ p₁ := (translationMajor_initial_budget_bounds a ha p hp).2.1
  have hbudget₁ : p₁ ≤ (p + C)^C := (hbudget p hp).2
  have hbudget₂ : (p₁ + (p₁ + 2)^4 + 1 + c)^c ≤ (p + C)^C := (hbudget p hp).1
  have hlarge₁ (i : U) : Real.exp ((p + a)^a) ≤ (lengths i : ℝ) :=
    (Real.exp_le_exp.mpr hbudget₁).trans (hlarge i)
  obtain ⟨η, b, ω, hLayers, hη, _, hb, hfactor⟩ :=
    hdetect w hw hwd M hM D htd Ψ F hF A hA K T hT hLip R p hp hgeometry hbound hR hRcap
      origin lengths hlengths hU hlarge₁ β hβ hcorr
  have hdim : (Fintype.card (Fin (finrank ℚ (PairAlgebra (weightedSubalgebra w d) L))) : ℝ) ≤ p₁ := by
    simpa only [Fintype.card_fin] using
      (weightedTranslationResidueNilmanifold w d hw hwd M hM).geometry_pair_finrank_le_budget
        (D.raiseStep htd.le) hgeometry (D.raiseStep_geometry htd.le hR.1) ha
  have hbase : (Fintype.card (Fin m) : ℝ) ≤ p₁ :=
    (weightedTranslationResidueNilmanifold_base_card_le w d hw hwd M hM hgeometry).trans hpp₁
  obtain ⟨l, E, P, S, Vfast, V, q, hl, hlp, hprod, hE, hS, hfast, hV,
      hderiv, hq, hqp, hgrid, hmass, hcoeff⟩ :=
    hpotential w hw hwd M hM (D.raiseStep htd.le) orbit partner b ω hLayers η hη
      (fun i => (lengths i : ℝ)) p₁ hp₁ hdim hbase hb hfactor
  have hexp₁ := Real.exp_le_exp.mpr hbudget₁
  have hexp₂ := Real.exp_le_exp.mpr hbudget₂
  refine ⟨b, ω, hLayers, fun i j => (hb i j).trans hbudget₁,
    l, E, P, S, Vfast, V, q, hl, hlp.trans hexp₁, hprod, ?_, hS, ?_, hV,
    hderiv, hq, hqp.trans hexp₂, hgrid, hmass.trans hexp₂, ?_⟩
  · exact N.filtration.symbolSlowBound_mono b ω hLayers (fun _ : U => 1)
      (fun i => (lengths i : ℝ)) (fun i => by exact_mod_cast hlengths i) hexp₁ E hE
  · convert hfast using 1
  · intro α
    exact ⟨(hcoeff α).1.trans hexp₂, (hcoeff α).2.trans hexp₂⟩

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie

open _root_.MvPolynomial _root_.OAI.MvPolynomial Module VectorPolynomial RationalFilteredNilmanifold
open scoped TensorProduct BigOperators NNReal

theorem exists_reduced_majorPolynomial_degree_twisted_correlation_potential_data
    (d : ℕ) (hd : 0 < d) :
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
      (Ψ : PatchKernel m) (F : MvPolynomial (U ⊕ Fin m) ℝ)
      (hF : F ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
      (A : Fin m → MvPolynomial U ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i)
      (K : ℝ≥0) (T : (Fin m → ℝ) → (Fin m → ZMod M) → ℂ)
      (_hT : ∀ x r, ‖T x r‖ ≤ 1) (_hLip : ∀ r, LipschitzWith K (fun x => T x r))
      (R : D.Niltest (fun _ : U => 1)) (p : ℝ), 0 ≤ p →
      (weightedTranslationResidueNilmanifold w d hw hwd M hM).GeometryComplexityLE p →
      Real.log (3 + (2 * twistedBufferedTranslationTermLip w d Ψ
        (((Fintype.card U + m + 1 : ℕ) : ℝ≥0) ^ d) K : ℝ≥0)) ≤ p →
      R.ComplexityLE p → (R.normBound : ℝ) ≤ 1 →
      ∀ (origin : U → ℤ) (lengths : U → ℕ), (∀ i, 0 < lengths i) →
      (Fintype.card U : ℝ) ≤ p →
      (∀ i, Real.exp ((p + C) ^ C) ≤ (lengths i : ℝ)) →
      ∀ (β : (U → ℤ) → Fin m → ℤ),
      (∀ x ∈ translatedIntegerBox origin lengths, ∀ i,
        |eval (fun j => (x j : ℝ)) (A i) - (β x i : ℝ)| ≤ 1 / 2) →
      Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox origin lengths,
        T (fun i => eval (fun j => (x j : ℝ)) (A i) - (β x i : ℝ))
            (fun i => (β x i : ZMod M)) *
          (Ψ.value (fun i => eval (fun j => (x j : ℝ)) (A i) - (β x i : ℝ)) : ℂ) *
          (Real.fourierChar (eval (fun j => ((Sum.elim x (β x) j : ℤ) : ℝ)) F) : ℂ) *
          R.eval x‖ →
      let N := pi (pairModels
        (weightedTranslationResidueNilmanifold w d hw hwd M hM) (D.raiseStep htd.le))
      let orbit := majorTranslationPolynomialOrbit w d hw hwd (fractionalCoefficientPolynomial F)
        (fractionalCoefficientPolynomial_mem_weightedSupportLE F
          (Sum.elim (fun _ : U => 1) w) d hF) A hA
      let partner := D.raiseStepRealOrbit htd.le R.orbit
      ∃ (b : Basis (Fin (finrank ℚ (PairAlgebra (weightedSubalgebra w d) L)))
          ℚ (PairAlgebra (weightedSubalgebra w d) L))
        (ω : Fin (finrank ℚ (PairAlgebra (weightedSubalgebra w d) L)) → ℕ)
        (hLayers : ∀ j, N.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})),
        (∀ i j, rationalLogHeight (N.basis.repr (b i) j) ≤ (p + C)^C) ∧
      ∃ (l : ℕ) (E P S : N.filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
        (W : LieSubalgebra ℚ N.filtration.AssociatedGraded)
        (v : Fin (finrank ℚ (PairAlgebra (weightedSubalgebra w d) L)) → N.filtration.AssociatedGraded)
        (Vfast : LieSubalgebra ℚ (weightedSubalgebra w d)) (V : MvPolynomial (Fin m) ℚ) (q : ℕ),
        0 < l ∧ (l : ℝ) ≤ Real.exp ((p + C)^C) ∧
        E * P * S = pairOrbitSymbol (weightedTranslationResidueNilmanifold w d hw hwd M hM)
          (D.raiseStep htd.le) orbit partner b ω hLayers ∧
        N.filtration.SymbolSlowBound b ω hLayers (fun _ => 1)
          (fun i => (lengths i : ℝ)) (Real.exp ((p + C)^C)) E ∧
        N.filtration.SymbolRationalGrid b ω hLayers (fun _ => 1) l S ∧
        (∀ t : U → ℝ,
          eval₂ t ((weightedFiltration w d hwd).realSymbolRepresentative
            (weightedBasis w d hw) (weightedBasisGrade w d)
            (weightedFiltration_layer_eq_span w d hw hwd) (fun _ : U => 1)
            (realificationLieHom (N.filtration.filteredPolynomialSymbolMap
              (weightedFiltration w d hwd) (liePiEval (R := ℚ) true)
              (pairFirstProjection_filtered
                (weightedTranslationResidueNilmanifold w d hw hwd M hM) (D.raiseStep htd.le))
              (fun _ : U => 1)) P.coord)) ∈ realificationLieSubalgebra Vfast) ∧
        Vfast = W.map (weightedTranslationGradedProjection N.filtration w d hw hwd
          (liePiEval (R := ℚ) true) (pairFirstProjection_filtered
            (weightedTranslationResidueNilmanifold w d hw hwd M hM) (D.raiseStep htd.le))) ∧
        Submodule.span ℚ (Set.range v) = W.toSubmodule ∧
        BasisGradedSubmodule (N.filtration.associatedGradedBasis b ω hLayers) ω W.toSubmodule ∧
        (∀ i j, rationalLogHeight ((N.filtration.associatedGradedBasis b ω hLayers).repr (v i) j) ≤ (p+C)^C) ∧
        P.coord ∈ realificationLieSubalgebra
          (N.filtration.symbolPointwiseSubalgebra b ω hLayers (fun _ : U => 1) W) ∧
        V.IsWeightedHomogeneous w d ∧
        (∀ x ∈ Vfast, ∀ z ∈ Vfast.toSubmodule.map
            (baseLinear.comp (weightedSubalgebra w d).subtype),
          eval z (scalarDirectionalDerivative x.val.base V) = eval z x.val.polynomial) ∧
        0 < q ∧ (q : ℝ) ≤ Real.exp ((p + C)^C) ∧
        (fun α => V.coeff α) ∈ denominatorGrid q ∧
        realPolynomialMass (MvPolynomial.map (algebraMap ℚ ℝ) V) ≤ Real.exp ((p + C)^C) ∧
        ∀ α, ((V.coeff α).num.natAbs : ℝ) ≤ Real.exp ((p + C)^C) ∧
          ((V.coeff α).den : ℝ) ≤ Real.exp ((p + C)^C) := by
  obtain ⟨a, ha, hdetect⟩ := exists_reduced_majorPolynomial_degree_twisted_correlation_step_drop d hd
  obtain ⟨c, hc, hpotential⟩ := exists_translationMajorDetectedPotentialData d hd
  obtain ⟨C, hC, hbudget⟩ := exists_translationMajor_detected_potential_budget a c
  refine ⟨C, hC, ?_⟩
  intro U L _ _ _ _ m t e w hw hwd _ _ _ _ _ _ _ _ _ M hM D htd Ψ F hF A hA
    K T hT hLip R p hp hgeometry hbound hR hRcap origin lengths hlengths hU hlarge β hβ hcorr
    N orbit partner
  let p₁ : ℝ := (p + a)^a
  have hp₁ : 0 ≤ p₁ := (translationMajor_initial_budget_bounds a ha p hp).1
  have hpp₁ : p ≤ p₁ := (translationMajor_initial_budget_bounds a ha p hp).2.1
  have hbudget₁ : p₁ ≤ (p + C)^C := (hbudget p hp).2
  have hbudget₂ : (p₁ + (p₁ + 2)^4 + 1 + c)^c ≤ (p + C)^C := (hbudget p hp).1
  have hlarge₁ (i : U) : Real.exp ((p + a)^a) ≤ (lengths i : ℝ) :=
    (Real.exp_le_exp.mpr hbudget₁).trans (hlarge i)
  obtain ⟨η, b, ω, hLayers, hη, _, hb, hfactor⟩ :=
    hdetect w hw hwd M hM D htd Ψ F hF A hA K T hT hLip R p hp hgeometry hbound hR hRcap
      origin lengths hlengths hU hlarge₁ β hβ hcorr
  have hdim : (Fintype.card (Fin (finrank ℚ (PairAlgebra (weightedSubalgebra w d) L))) : ℝ) ≤ p₁ := by
    simpa only [Fintype.card_fin] using
      (weightedTranslationResidueNilmanifold w d hw hwd M hM).geometry_pair_finrank_le_budget
        (D.raiseStep htd.le) hgeometry (D.raiseStep_geometry htd.le hR.1) ha
  have hbase : (Fintype.card (Fin m) : ℝ) ≤ p₁ :=
    (weightedTranslationResidueNilmanifold_base_card_le w d hw hwd M hM hgeometry).trans hpp₁
  obtain ⟨l, E, P, S, W, v, Vfast, V, q, hl, hlp, hprod, hE, hS, hfast, hVfast, hv, hW, hh, hP, hV,
      hderiv, hq, hqp, hgrid, hmass, hcoeff⟩ :=
    hpotential w hw hwd M hM (D.raiseStep htd.le) orbit partner b ω hLayers η hη
      (fun i => (lengths i : ℝ)) p₁ hp₁ hdim hbase hb hfactor
  have hexp₁ := Real.exp_le_exp.mpr hbudget₁
  have hexp₂ := Real.exp_le_exp.mpr hbudget₂
  refine ⟨b, ω, hLayers, fun i j => (hb i j).trans hbudget₁, ?_⟩
  refine ⟨l, E, P, S, W, v, Vfast, V, q, hl, hlp.trans hexp₁, hprod, ?_⟩
  refine ⟨?_, hS, ?_⟩
  · exact N.filtration.symbolSlowBound_mono b ω hLayers (fun _ : U => 1)
      (fun i => (lengths i : ℝ)) (fun i => by exact_mod_cast hlengths i) hexp₁ E hE
  refine ⟨?_, hVfast, hv, ?_⟩
  · convert hfast using 1
  refine ⟨hW, ?_, ?_, hV, hderiv, ?_⟩
  · exact fun i j => (hh i j).trans hbudget₁
  · convert hP using 1
  refine ⟨hq, hqp.trans hexp₂, hgrid, hmass.trans hexp₂, ?_⟩
  intro α
  exact ⟨(hcoeff α).1.trans hexp₂, (hcoeff α).2.trans hexp₂⟩

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie

open _root_.MvPolynomial _root_.OAI.MvPolynomial Module RationalFilteredNilmanifold
open scoped TensorProduct BigOperators NNReal

theorem fractionalMajor_mem_weightedSupportLE {U : Type*} {m d : ℕ}
    (w : Fin m → ℕ) (F : MvPolynomial (U ⊕ Fin m) ℝ)
    (hF : F.IsWeightedHomogeneous (Sum.elim (fun _ : U => 1) w) d) :
    fractionalCoefficientPolynomial F ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d :=
  fun _ hα => (fractionalCoefficientPolynomial_isWeightedHomogeneous F
    (Sum.elim (fun _ : U => 1) w) d hF (mem_support_iff.mp hα)).le

theorem majorTranslationReduced_twisted_integerEval
    {U : Type*} {m : ℕ} (w : Fin m → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (M : ℕ) (Ψ : PatchKernel m) (F : MvPolynomial (U ⊕ Fin m) ℝ)
    (hF : F.IsWeightedHomogeneous (Sum.elim (fun _ : U => 1) w) d)
    (A : Fin m → MvPolynomial U ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i)
    (T : (Fin m → ℝ) → (Fin m → ZMod M) → ℂ)
    (x : U → ℤ) (β : Fin m → ℤ)
    (hβ : ∀ i, |eval (fun j => (x j : ℝ)) (A i) - (β i : ℝ)| ≤ 1 / 2) :
    twistedBufferedTranslationPhase M Ψ
        (specializeMajorParameters (RingHom.id ℝ) (fractionalCoefficientPolynomial F) 0) T
        (bchRealTranslationHom w d hwd
          ((weightedFiltration w d hwd).realification.polynomialOrbitEval
            (fun _ : U => 1) x
            (majorTranslationPolynomialOrbit w d hw hwd (fractionalCoefficientPolynomial F)
              (fractionalMajor_mem_weightedSupportLE w F hF) A hA))) =
      T (fun i => eval (fun j => (x j : ℝ)) (A i) - (β i : ℝ))
          (fun i => (β i : ZMod M)) *
        (Ψ.value (fun i => eval (fun j => (x j : ℝ)) (A i) - (β i : ℝ)) : ℂ) *
        (Real.fourierChar (eval (fun j => ((Sum.elim x β j : ℤ) : ℝ)) F) : ℂ) := by
  exact majorTranslationDegreeReduced_twisted_integerEval w d hw hwd M Ψ F
    (fun _ hα => (hF (mem_support_iff.mp hα)).le) A hA T x β hβ

theorem exists_reduced_majorPolynomial_twisted_correlation_step_drop
    (d : ℕ) (hd : 0 < d) :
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
      (Ψ : PatchKernel m) (F : MvPolynomial (U ⊕ Fin m) ℝ)
      (hF : F.IsWeightedHomogeneous (Sum.elim (fun _ : U => 1) w) d)
      (A : Fin m → MvPolynomial U ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i)
      (K : ℝ≥0) (T : (Fin m → ℝ) → (Fin m → ZMod M) → ℂ)
      (_hT : ∀ x r, ‖T x r‖ ≤ 1) (_hLip : ∀ r, LipschitzWith K (fun x => T x r))
      (R : D.Niltest (fun _ : U => 1)) (p : ℝ), 0 ≤ p →
      (weightedTranslationResidueNilmanifold w d hw hwd M hM).GeometryComplexityLE p →
      Real.log (3 + (2 * twistedBufferedTranslationTermLip w d Ψ
        (((Fintype.card U + m + 1 : ℕ) : ℝ≥0) ^ d) K : ℝ≥0)) ≤ p →
      R.ComplexityLE p → (R.normBound : ℝ) ≤ 1 →
      ∀ (origin : U → ℤ) (lengths : U → ℕ), (∀ i, 0 < lengths i) →
      (Fintype.card U : ℝ) ≤ p →
      (∀ i, Real.exp ((p + C) ^ C) ≤ (lengths i : ℝ)) →
      ∀ (β : (U → ℤ) → Fin m → ℤ),
      (∀ x ∈ translatedIntegerBox origin lengths, ∀ i,
        |eval (fun j => (x j : ℝ)) (A i) - (β x i : ℝ)| ≤ 1 / 2) →
      Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox origin lengths,
        T (fun i => eval (fun j => (x j : ℝ)) (A i) - (β x i : ℝ))
            (fun i => (β x i : ZMod M)) *
          (Ψ.value (fun i => eval (fun j => (x j : ℝ)) (A i) - (β x i : ℝ)) : ℂ) *
          (Real.fourierChar (eval (fun j => ((Sum.elim x (β x) j : ℤ) : ℝ)) F) : ℂ) *
          R.eval x‖ →
      let N := pi (pairModels
        (weightedTranslationResidueNilmanifold w d hw hwd M hM) (D.raiseStep htd.le))
      ∃ (η : weightedSubalgebra w d →ₗ[ℚ] ℚ)
        (b : Basis (Fin (finrank ℚ (PairAlgebra (weightedSubalgebra w d) L)))
          ℚ (PairAlgebra (weightedSubalgebra w d) L))
        (ω : Fin (finrank ℚ (PairAlgebra (weightedSubalgebra w d) L)) → ℕ)
        (hLayers : ∀ j, N.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})),
        η (centralRationalElement w d hd 1) = 1 ∧
        (∀ i, rationalLogHeight
          (η ((weightedTranslationResidueNilmanifold w d hw hwd M hM).basis i)) ≤
            (p + C) ^ C) ∧
        (∀ i j, rationalLogHeight (N.basis.repr (b i) j) ≤ (p + C) ^ C) ∧
        N.filtration.ControlledSymbolFactorization b ω hLayers
          (pairFrequency η (0 : L →ₗ[ℚ] ℚ)) (fun i => (lengths i : ℝ))
          (pairOrbitSymbol (weightedTranslationResidueNilmanifold w d hw hwd M hM)
            (D.raiseStep htd.le)
            (majorTranslationPolynomialOrbit w d hw hwd (fractionalCoefficientPolynomial F)
              (fractionalMajor_mem_weightedSupportLE w F hF) A hA)
            (D.raiseStepRealOrbit htd.le R.orbit) b ω hLayers) ((p + C) ^ C) := by
  obtain ⟨C, hC, hstep⟩ := exists_reduced_majorPolynomial_degree_twisted_correlation_step_drop d hd
  refine ⟨C, hC, ?_⟩
  intro U L _ _ _ _ m t e w hw hwd _ _ _ _ _ _ _ _ _ M hM D htd Ψ F hF A hA
    K T hT hLip R p hp hgeometry hbound hR hRcap origin lengths hlengths hU hlarge β hβ hcorr
  exact hstep w hw hwd M hM D htd Ψ F
    (fun _ hα => (hF (mem_support_iff.mp hα)).le) A hA K T hT hLip R p hp
    hgeometry hbound hR hRcap origin lengths hlengths hU hlarge β hβ hcorr

end Erdos3.PolynomialTranslationLie

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.DetectedTranslationMajorSamplingContainment
noncomputable section
namespace OAI

section

namespace Erdos3

theorem realSpanIntegerRowBound_le_exp_of_imageHeight (n m H : ℕ) {p a : ℝ}
    (hp : 0 ≤ p) (ha : 0 ≤ a) (hm : (m : ℝ) ≤ p)
    (himage : (imageDefiningHeight n m H : ℝ) ≤ Real.exp a) :
    (realSpanIntegerRowBound n m H : ℝ) ≤ Real.exp ((p * p + 1) * a) := by
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg (imageDefiningHeight n m H)) himage (m * m)
  rw [← Real.exp_nat_mul] at hpow
  rw [realSpanIntegerRowBound, Nat.cast_mul, Nat.cast_pow]
  calc
    _ ≤ Real.exp ((m * m : ℕ) * a) * Real.exp a :=
      mul_le_mul hpow himage (Nat.cast_nonneg _) (Real.exp_nonneg _)
    _ = Real.exp ((((m : ℝ) * m) + 1) * a) := by
      rw [← Real.exp_add, Nat.cast_mul]
      congr 1
      ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_right _ ha
      have hsq := mul_le_mul hm hm (Nat.cast_nonneg _) hp
      linarith

theorem samplingProjectedImage_row_le_exp (n m : ℕ) {p : ℝ}
    (hp : 0 ≤ p) (hn : (n : ℝ) ≤ p) (hm : (m : ℝ) ≤ p) :
    (realSpanIntegerRowBound n m ⌈Real.exp ((p + 2) ^ 4)⌉₊ : ℝ) ≤
      Real.exp ((p * p + 1) * (((p + 2) ^ 4 + 3) ^ 10)) := by
  have hpq : p ≤ (p + 2) ^ 4 + 1 :=
    (le_power_budget hp (by decide : 1 ≤ 4)).trans (le_add_of_nonneg_right (by norm_num))
  have hheight := imageDefiningHeight_le_exp n m ⌈Real.exp ((p + 2) ^ 4)⌉₊
    (by positivity : 0 ≤ (p + 2) ^ 4 + 1) (hn.trans hpq) (hm.trans hpq)
    (ceil_exp_le_exp_add_one (by positivity : 0 ≤ (p + 2) ^ 4))
  apply realSpanIntegerRowBound_le_exp_of_imageHeight n m _ hp (by positivity) hm
  convert hheight using 1
  congr 2
  ring

theorem exists_samplingProjectedImage_budget :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (n m : ℕ) (p : ℝ),
      0 ≤ p → (n : ℝ) ≤ p → (m : ℝ) ≤ p →
      (realSpanIntegerRowBound n m ⌈Real.exp ((p + 2) ^ 4)⌉₊ : ℝ) ≤
        Real.exp ((p + C) ^ C) ∧
      (m : ℝ) * realSpanIntegerRowBound n m ⌈Real.exp ((p + 2) ^ 4)⌉₊ *
          Real.exp ((p + 3) ^ 3) ≤ Real.exp ((p + C) ^ C) := by
  let T : Polynomial ℕ := Polynomial.X +
    (Polynomial.X * Polynomial.X + 1) * (((Polynomial.X + 2) ^ 4 + 3) ^ 10) +
      (Polynomial.X + 3) ^ 3
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget T
  refine ⟨C, hC, ?_⟩
  intro n m p hp hn hm
  let R : ℝ := (p * p + 1) * (((p + 2) ^ 4 + 3) ^ 10)
  have htotal : p + R + (p + 3) ^ 3 ≤ (p + C) ^ C := by
    simpa only [T, R, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_one, Polynomial.eval₂_ofNat]
      using hbudget p hp
  have hrow := samplingProjectedImage_row_le_exp n m hp hn hm
  change (realSpanIntegerRowBound n m ⌈Real.exp ((p + 2) ^ 4)⌉₊ : ℝ) ≤ Real.exp R at hrow
  have hR : R ≤ (p + C) ^ C := by
    have hcubic : 0 ≤ (p + 3) ^ 3 := by positivity
    linarith
  refine ⟨hrow.trans (Real.exp_le_exp.mpr hR), ?_⟩
  have hmexp : (m : ℝ) ≤ Real.exp p := hm.trans (by linarith [Real.add_one_le_exp p])
  calc
    _ ≤ Real.exp p * Real.exp R * Real.exp ((p + 3) ^ 3) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hmexp hrow (Nat.cast_nonneg _) (Real.exp_nonneg _)) (Real.exp_nonneg _)
    _ = Real.exp (p + R + (p + 3) ^ 3) := by rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr htotal

end Erdos3

end

section

namespace Erdos3

theorem exists_samplingProjectedImage_complete_budget :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (n m : ℕ) (p : ℝ),
      0 ≤ p → (n : ℝ) ≤ p → (m : ℝ) ≤ p →
      Real.exp ((p + 3) ^ 3) ≤ Real.exp ((p + C) ^ C) ∧
      (realSpanIntegerRowBound n m ⌈Real.exp ((p + 2) ^ 4)⌉₊ : ℝ) ≤
        Real.exp ((p + C) ^ C) ∧
      (m : ℝ) * realSpanIntegerRowBound n m ⌈Real.exp ((p + 2) ^ 4)⌉₊ *
        Real.exp ((p + 3) ^ 3) ≤ Real.exp ((p + C) ^ C) := by
  obtain ⟨a, ha, hbudget⟩ := exists_samplingProjectedImage_budget
  refine ⟨a + 3, by omega, ?_⟩
  intro n m p hp hn hm
  have hbase : (1 : ℝ) ≤ p + (a + 3 : ℕ) := by
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    push_cast
    linarith
  have haC : p + a ≤ p + (a + 3 : ℕ) := by push_cast; linarith
  have hthreeC : p + 3 ≤ p + (a + 3 : ℕ) := by
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    push_cast
    linarith
  have hlarge : (p + a) ^ a ≤ (p + (a + 3 : ℕ)) ^ (a + 3) :=
    (pow_le_pow_left₀ (by positivity) haC a).trans
      (pow_le_pow_right₀ hbase (by omega))
  have hsmall : (p + 3) ^ 3 ≤ (p + (a + 3 : ℕ)) ^ (a + 3) :=
    (pow_le_pow_left₀ (by positivity) hthreeC 3).trans
      (pow_le_pow_right₀ hbase (by omega))
  obtain ⟨hrow, herror⟩ := hbudget n m p hp hn hm
  exact ⟨Real.exp_le_exp.mpr hsmall,
    hrow.trans (Real.exp_le_exp.mpr hlarge),
    herror.trans (Real.exp_le_exp.mpr hlarge)⟩

end Erdos3

end

section

namespace Erdos3.PolynomialTranslationLie
open Module RationalFilteredNilmanifold VectorPolynomial
open scoped Matrix

variable {B L : Type} {σ ι J : Type*} [Fintype B] [Fintype ι] [Fintype J]
    [LieRing L] [LieAlgebra ℚ L]
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    [Fintype (WeightedBasisIndex w d)] (M : ℕ) (hM : 0 < M)
    {e : ℕ} (D : RationalFilteredNilmanifold L d e)
    (b : Basis ι ℚ (PairAlgebra (weightedSubalgebra w d) L)) (ω : ι → ℕ)
    (hN : ∀ j,
      (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.layer j =
        Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem detectedTranslation_samplingRank_le_base_span
    (hd : 1 ≤ d) {p : ℝ} (hp : 0 ≤ p)
    (hB : (Fintype.card B : ℝ) ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hb : ∀ i j, rationalLogHeight
      ((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).basis.repr (b i) j) ≤ p)
    (W : LieSubalgebra ℚ
      (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.AssociatedGraded)
    (v : J → (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.AssociatedGraded)
    (hv : Submodule.span ℚ (Set.range v) = W.toSubmodule)
    (hvheight : ∀ j i, rationalLogHeight
      (((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.associatedGradedBasis b ω hN).repr (v j) i) ≤ p)
    (E P Q X : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : σ => 1))
    (hprod : E * P * Q = X)
    (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    (hE : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.SymbolSlowBound
      b ω hN (fun _ : σ => 1) T (Real.exp p) E)
    (hP : P.coord ∈ realificationLieSubalgebra
      ((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.symbolPointwiseSubalgebra
        b ω hN (fun _ : σ => 1) W))
    (m : ℕ) (hm : 0 < m) (hmp : (m : ℝ) ≤ Real.exp p)
    (hQ : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.SymbolRationalGrid
      b ω hN (fun _ : σ => 1) m Q)
    (h : ℕ) (R : ℝ) (retained : Submodule ℝ (B → ℝ))
    (hrank : HasLayerSamplingRank h T R retained
      (detectedTranslationBasePolynomial w d hw hwd M hM D b ω hN X))
    (hgridR : Real.exp ((p + 3)^3) ≤ R)
    (hrowR : (realSpanIntegerRowBound (Fintype.card J) (Fintype.card B)
      ⌈Real.exp ((p + 2)^4)⌉₊ : ℝ) ≤ R)
    (hcost : (Fintype.card B : ℝ) *
      (realSpanIntegerRowBound (Fintype.card J) (Fintype.card B)
        ⌈Real.exp ((p + 2)^4)⌉₊ : ℝ) * Real.exp ((p + 3)^3) ≤ R) :
    retained ≤ Submodule.span ℝ (Set.range (fun j i =>
      (detectedTranslationBaseMap w d hw hwd M hM D (v j) i : ℝ))) := by
  let H : ℕ := ⌈Real.exp ((p + 2)^4)⌉₊
  let A : Matrix B J ℚ := fun i j => detectedTranslationBaseMap w d hw hwd M hM D (v j) i
  have hA : ∀ i j, RationalHeightLE (A i j) H := by
    intro i j
    exact rationalHeightLE_ceil_exp
      (detectedTranslationBaseFunctional_value_logHeight w d hw hwd M hM D
        b ω hN hp hι hb (v j) (hvheight j) i)
  obtain ⟨q, hq, hqbound, hgrid⟩ :=
    detectedTranslationBasePolynomial_exists_coefficient_grid w d hw hwd M hM D
      b ω hN hp hι hb hB m hm hmp Q hQ
  apply samplingRank_le_real_column_span_of_decomposition A (one_le_ceil_exp _) hA
    h T R (Real.exp ((p + 3)^3)) retained
    (detectedTranslationBasePolynomial w d hw hwd M hM D b ω hN X)
    (detectedTranslationBasePolynomial w d hw hwd M hM D b ω hN E)
    (detectedTranslationBasePolynomial w d hw hwd M hM D b ω hN P)
    (detectedTranslationBasePolynomial w d hw hwd M hM D b ω hN Q)
    q hq hT hrank
    (detectedTranslationBasePolynomial_factorization w d hw hwd M hM D b ω hN hd E P Q X hprod)
    (detectedTranslationBasePolynomial_slow_coefficients w d hw hwd M hM D b ω hN hp hι hb T hT E hE)
    (detectedTranslationBasePolynomial_fast_coefficients_mem_span w d hw hwd M hM D b ω hN W v hv P hP)
    hgrid (hqbound.trans hgridR) hrowR hcost

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie
open Module RationalFilteredNilmanifold VectorPolynomial
open scoped Matrix

universe u v z

theorem exists_detectedTranslation_samplingRank_le_base_span :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {B L : Type} {σ : Type u} {ι : Type v} {J : Type z}
    [Fintype B] [Fintype ι] [Fintype J] [LieRing L] [LieAlgebra ℚ L]
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    [Fintype (WeightedBasisIndex w d)] (M : ℕ) (hM : 0 < M)
    {e : ℕ} (D : RationalFilteredNilmanifold L d e)
    (b : Basis ι ℚ (PairAlgebra (weightedSubalgebra w d) L)) (ω : ι → ℕ)
    (hN : ∀ j,
      (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.layer j =
        Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (_hd : 1 ≤ d) {p : ℝ} (_hp : 0 ≤ p)
    (_hB : (Fintype.card B : ℝ) ≤ p) (_hι : (Fintype.card ι : ℝ) ≤ p)
    (_hJ : (Fintype.card J : ℝ) ≤ p)
    (_hb : ∀ i j, rationalLogHeight
      ((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).basis.repr (b i) j) ≤ p)
    (W : LieSubalgebra ℚ
      (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.AssociatedGraded)
    (v : J → (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.AssociatedGraded)
    (_hv : Submodule.span ℚ (Set.range v) = W.toSubmodule)
    (_hvheight : ∀ j i, rationalLogHeight
      (((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.associatedGradedBasis b ω hN).repr (v j) i) ≤ p)
    (E P Q X : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : σ => 1))
    (_hprod : E * P * Q = X)
    (T : σ → ℝ) (_hT : ∀ i, 0 < T i)
    (_hE : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.SymbolSlowBound
      b ω hN (fun _ : σ => 1) T (Real.exp p) E)
    (_hP : P.coord ∈ realificationLieSubalgebra
      ((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.symbolPointwiseSubalgebra
        b ω hN (fun _ : σ => 1) W))
    (m : ℕ) (_hm : 0 < m) (_hmp : (m : ℝ) ≤ Real.exp p)
    (_hQ : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.SymbolRationalGrid
      b ω hN (fun _ : σ => 1) m Q)
    (h : ℕ) (R : ℝ) (retained : Submodule ℝ (B → ℝ))
    (_hrank : HasLayerSamplingRank h T R retained
      (detectedTranslationBasePolynomial w d hw hwd M hM D b ω hN X))
    (_hR : Real.exp ((p + C)^C) ≤ R),
    retained ≤ Submodule.span ℝ (Set.range (fun j i =>
      (detectedTranslationBaseMap w d hw hwd M hM D (v j) i : ℝ))) := by
  obtain ⟨C, hC, hbudget⟩ := exists_samplingProjectedImage_complete_budget
  refine ⟨C, hC, ?_⟩
  intro B L σ ι J _ _ _ _ _ w d hw hwd _ M hM e D b ω hN hd p hp hB hι hJ
    hb W v hv hvheight E P Q X hprod T hT hE hP m hm hmp hQ h R retained hrank hR
  obtain ⟨hgrid, hrow, hcost⟩ := hbudget (Fintype.card J) (Fintype.card B) p hp hJ hB
  exact detectedTranslation_samplingRank_le_base_span w d hw hwd M hM D b ω hN
    hd hp hB hι hb W v hv hvheight E P Q X hprod T hT hE hP m hm hmp hQ
    h R retained hrank (hgrid.trans hR) (hrow.trans hR) (hcost.trans hR)

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie
open Module RationalFilteredNilmanifold VectorPolynomial _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped Matrix

theorem exists_majorTranslation_samplingRank_le_real_base_image :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {B L : Type} {σ ι J : Type}
    [Fintype B] [Fintype ι] [Fintype J] [LieRing L] [LieAlgebra ℚ L]
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    [Fintype (WeightedBasisIndex w d)] (M : ℕ) (hM : 0 < M)
    {e : ℕ} (D : RationalFilteredNilmanifold L d e)
    (b : Basis ι ℚ (PairAlgebra (weightedSubalgebra w d) L)) (ω : ι → ℕ)
    (hN : ∀ j,
      (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.layer j =
        Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (_hd : 1 ≤ d) {p : ℝ} (_hp : 0 ≤ p)
    (_hB : (Fintype.card B : ℝ) ≤ p) (_hι : (Fintype.card ι : ℝ) ≤ p)
    (_hJ : (Fintype.card J : ℝ) ≤ p)
    (_hb : ∀ i j, rationalLogHeight
      ((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).basis.repr (b i) j) ≤ p)
    (W : LieSubalgebra ℚ
      (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.AssociatedGraded)
    (v : J → (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.AssociatedGraded)
    (_hv : Submodule.span ℚ (Set.range v) = W.toSubmodule)
    (_hvheight : ∀ j i, rationalLogHeight
      (((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.associatedGradedBasis b ω hN).repr (v j) i) ≤ p)
    (F : MvPolynomial (σ ⊕ B) ℝ)
    (hF : F ∈ weightedSupportLE (Sum.elim (fun _ : σ => 1) w) d)
    (A : B → MvPolynomial σ ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i)
    (partner : D.filtration.realification.PolynomialOrbit (fun _ : σ => 1))
    (E P Q : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : σ => 1))
    (_hprod : E * P * Q = pairOrbitSymbol
      (weightedTranslationResidueNilmanifold w d hw hwd M hM) D
      (majorTranslationPolynomialOrbit w d hw hwd F hF A hA) partner b ω hN)
    (T : σ → ℝ) (_hT : ∀ i, 0 < T i)
    (_hE : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.SymbolSlowBound
      b ω hN (fun _ : σ => 1) T (Real.exp p) E)
    (_hP : P.coord ∈ realificationLieSubalgebra
      ((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.symbolPointwiseSubalgebra
        b ω hN (fun _ : σ => 1) W))
    (m : ℕ) (_hm : 0 < m) (_hmp : (m : ℝ) ≤ Real.exp p)
    (_hQ : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.SymbolRationalGrid
      b ω hN (fun _ : σ => 1) m Q)
    (h : ℕ) (R : ℝ) (retained : Submodule ℝ (B → ℝ))
    (_hrank : HasLayerSamplingRank h T R retained
      (ofCoordinates (R := ℝ) (Pi.basisFun ℝ B)
        (fun i => weightedHomogeneousComponent (fun _ : σ => 1) (w i) (A i))))
    (_hR : Real.exp ((p + C)^C) ≤ R),
    retained ≤
      (((W.map (weightedTranslationGradedProjection
        (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration
        w d hw hwd (liePiEval (R := ℚ) true)
        (pairFirstProjection_filtered (weightedTranslationResidueNilmanifold w d hw hwd M hM) D))).toSubmodule).baseChange ℝ).map
          (realifyCoordinateMap (baseLinear.comp (weightedSubalgebra w d).subtype)) := by
  obtain ⟨C, hC, hcontain⟩ := exists_detectedTranslation_samplingRank_le_base_span
  refine ⟨C, hC, ?_⟩
  intro B L σ ι J _ _ _ _ _ w d hw hwd _ M hM e D b ω hN hd p hp hB hι hJ
    hb W v hv hvheight F hF A hA partner E P Q hprod T hT hE hP m hm hmp hQ
    h R retained hrank hR
  rw [← detectedTranslationBase_span_eq_real_image w d hw hwd M hM D W v hv]
  apply hcontain w d hw hwd M hM D b ω hN hd hp hB hι hJ hb W v hv hvheight
    E P Q _ hprod T hT hE hP m hm hmp hQ h R retained _ hR
  rw [detectedTranslationBasePolynomial_majorOrbitSymbol w d hw hwd M hM D b ω hN F hF A hA partner]
  exact hrank

end Erdos3.PolynomialTranslationLie

end

end OAI
end

