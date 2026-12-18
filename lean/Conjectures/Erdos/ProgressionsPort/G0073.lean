import Conjectures.Erdos.ProgressionsPort.G0070
import Conjectures.Erdos.ProgressionsPort.G0071

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Linear.NativeReplacedRankFamily
noncomputable section
namespace OAI

section

namespace Erdos3.NativeCorrelationStructure

open scoped TensorProduct BigOperators

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeVectorCorrelation.lie NativeVectorCorrelation.algebra
  NativeVectorCorrelation.topology NativeVectorCorrelation.topologicalAdd
  NativeVectorCorrelation.continuousSMul NativeVectorCorrelation.hausdorff

variable {s r N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
  (W : NativeCorrelationStructure s r N p f)

noncomputable def replacedRankResidual (h : ZMod N)
    (c : Fin W.family.outputDim → ZMod N → ℂ)
    (ij : Fin W.mixed.outputDim × Fin W.family.outputDim) (x : ZMod N) : ℂ :=
  multiplicativeDerivative f h x * star (W.mixed.evalCyclic N ij.1 (correlationInput h x)) *
    star (c ij.2 x)

theorem exists_rank_approximation_correlation {J : Type*} [Fintype J]
    (hf : ∀ x, ‖f x‖ ≤ 1) (h : W.shifts) (A : J → ZMod N → ℝ)
    (c : J → Fin W.family.outputDim → ZMod N → ℂ) {q : ℝ}
    (hq : 2 ≤ q) (hcard : (Fintype.card J : ℝ) ≤ Real.exp q)
    (hA : ∀ j, PositiveCyclicNiltest.{0} (s - 1) N q (A j))
    (herr : (𝔼 x, ‖W.selectedRank h x -
      ∑ j, (A j x : ℂ) * c j (W.selectedWitness h).coordinate.2 x‖) ≤ Real.exp (-(2 * p)) / 2) :
    ∃ j, Nonempty (NativeVectorCorrelation (s - 1) N
      (productNiltestBudget (raisedNiltestBudget (p + q + 2))) (W.replacedRankResidual h.val (c j))) := by
  have hp : 0 ≤ p := (Nat.cast_nonneg W.family.dim).trans W.family.complexity.1.1
  let b (x : ZMod N) := W.selectedMixed h x * W.selectedLower h x
  have hb (x : ZMod N) : ‖b x‖ ≤ Real.exp p := by
    have hm := W.mixed.norm_eval (W.selectedWitness h).coordinate.1
      (fun i => (((correlationInput h.val x) i).val : ℤ))
    have hl := (W.selectedWitness h).test.eval_budget (W.selectedWitness h).complexity
      (fun _ : Unit => (x.val : ℤ))
    exact (norm_mul _ _).trans_le ((mul_le_mul hm hl (norm_nonneg _) (by norm_num)).trans_eq (one_mul _))
  let v (j : J) (x : ZMod N) := (A j x : ℂ) * c j (W.selectedWitness h).coordinate.2 x * b x
  have hmean : (𝔼 x, ‖W.selectedProduct h x - ∑ j, v j x‖) ≤ Real.exp (-p) / 2 := by
    have he := mean_error_mul_bounded (W.selectedRank h)
      (fun x => ∑ j, (A j x : ℂ) * c j (W.selectedWitness h).coordinate.2 x) b
      (Real.exp_pos p).le hb herr
    have hid (x : ZMod N) : W.selectedProduct h x - ∑ j, v j x =
        W.selectedRank h x * b x -
        (∑ j, (A j x : ℂ) * c j (W.selectedWitness h).coordinate.2 x) * b x := by
      rw [Finset.sum_mul]
      simp only [v, b, W.selectedProduct_eq]
      ring
    have hexp : Real.exp p * (Real.exp (-(2 * p)) / 2) = Real.exp (-p) / 2 := by
      rw [← mul_div_assoc, ← Real.exp_add]
      congr 2
      ring
    simpa only [hid, hexp] using he
  obtain ⟨j, hj⟩ := exists_correlating_summand_of_mean (multiplicativeDerivative f h.val)
    (W.selectedProduct h) v (Real.exp_pos (-p)) (Real.exp_pos q) hcard
    (multiplicativeDerivative_norm_le_one f hf h.val) hmean (W.selectedProduct_correlation h)
  have hthreshold : Real.exp (-(p + q + 2)) ≤ Real.exp (-p) / (2 * Real.exp q) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have he : Real.exp (-(p + q + 2)) * (2 * Real.exp q) = 2 * Real.exp (-p - 2) := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    rw [he]
    have htwo : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    calc
      _ ≤ Real.exp 2 * Real.exp (-p - 2) := mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
      _ = Real.exp (-p) := by rw [← Real.exp_add]; congr 1; ring
  have hpR : p ≤ p + q + 2 := by linarith
  have hqR : q ≤ p + q + 2 := by linarith
  let V : NativeVectorCorrelation (s - 1) N (p + q + 2)
      (fun ij x => (A j x : ℂ) * W.replacedRankResidual h.val (c j) ij x) := {
    L := (W.selectedWitness h).L
    dim := (W.selectedWitness h).dim
    model := (W.selectedWitness h).model
    test := (W.selectedWitness h).test
    complexity := (W.selectedWitness h).complexity.mono hpR
    coordinate := (W.selectedWitness h).coordinate
    correlation := by
      have hc := hthreshold.trans hj
      have heq (x : ZMod N) : multiplicativeDerivative f h.val x * star (v j x) =
          ((A j x : ℂ) * W.replacedRankResidual h.val (c j) (W.selectedWitness h).coordinate x) *
            star ((W.selectedWitness h).test.evalCyclic N (fun _ => x)) := by
        simp only [v, b, selectedMixed, selectedLower, replacedRankResidual, star_mul,
          Complex.star_def, Complex.conj_ofReal]
        ring
      simpa only [heq] using hc }
  exact ⟨j, V.exists_absorb_positive (W.replacedRankResidual h.val (c j)) (A j)
    (by linarith) ((hA j).mono le_rfl hqR)⟩

end Erdos3.NativeCorrelationStructure

end

section

namespace Erdos3

open VectorPolynomial RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff

theorem exists_native_frozen_rank_correlation (s a : ℕ) (hs : 2 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {r N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
      (W : NativeCorrelationStructure s r N p f), (∀ x, ‖f x‖ ≤ 1) →
      ∀ (h : W.shifts) (P : ℝ), 2 ≤ P → p ≤ P →
      ∀ M : ℕ, 0 < M → (M : ℝ) ≤ Real.exp P →
      ∀ ε ξ v γ : W.family.model.filtration.realification.PolynomialOrbit (fun _ : Unit => 1),
      ε * ξ * v * γ = W.family.orbit h.val →
      CoefficientBound (W.family.model.basis.baseChange ℝ) (fun _ : Unit => (N : ℝ))
        (Real.exp ((P + 2) ^ a)) ε.log →
      (∀ x y : Unit → ℤ, (∀ j, (M : ℤ) ∣ x j - y j) →
        (QuotientGroup.mk (W.family.model.filtration.realification.polynomialOrbitEval
          (fun _ : Unit => 1) x γ) : W.family.model.Space) =
        QuotientGroup.mk (W.family.model.filtration.realification.polynomialOrbitEval
          (fun _ : Unit => 1) y γ)) →
      Real.exp ((P + C) ^ C) ≤ N →
      ∃ y : ZMod N,
        (∀ x, ∑ i, ‖W.family.model.frozenCyclicOrbitValue
          (W.family.vertical.observable i) ε (ξ * v) γ y x‖ ^ 2 = 1) ∧
        Nonempty (NativeVectorCorrelation (s - 1) N ((P + C) ^ C)
          (W.replacedRankResidual h.val (fun i x => W.family.model.frozenCyclicOrbitValue
            (W.family.vertical.observable i) ε (ξ * v) γ y x))) := by
  obtain ⟨c, _, hfreeze⟩ := exists_partition_orbit_freezing s a
  obtain ⟨b, _, hpart⟩ := exists_interval_residue_partition 1
  obtain ⟨C, hC, hbudget⟩ := exists_frozen_correlation_budget c b
  refine ⟨C, hC, ?_⟩
  intro r N _ p f W hf h P hP hpP M hM hMP ε ξ v γ hprod hε hperiod hN
  classical
  let : NeZero M := ⟨hM.ne'⟩
  have hp : 0 ≤ p := (Nat.cast_nonneg W.family.dim).trans W.family.complexity.1.1
  have hP0 : 0 ≤ P := by linarith
  let D := (P + c) ^ c
  let L := D + 2 * P + 40
  let Q := P + (L + b) ^ b + 2
  let ρ := Real.exp (-L)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hPL : P ≤ L := by dsimp only [L]; linarith
  have hρ : 0 < ρ := Real.exp_pos _
  obtain ⟨hLC, hQC⟩ := hbudget P hP0
  have hlarge : Real.exp L ≤ N := (Real.exp_le_exp.mpr hLC).trans hN
  have hprec : 1 / ρ ≤ Real.exp ((L + 2) ^ 1) := by
    rw [pow_one]
    have he : 1 / ρ = Real.exp L := by simp only [ρ, Real.exp_neg, one_div, inv_inv]
    rw [he]
    exact Real.exp_le_exp.mpr (by linarith)
  obtain ⟨n, hn, hcard, A, hA, hsum, hcells⟩ := hpart N M hL
    (hMP.trans (Real.exp_le_exp.mpr hPL)) hρ hprec
  have hqQ : (L + b) ^ b ≤ Q := by dsimp only [Q]; linarith
  have hQ : 2 ≤ Q := by
    have ht : 0 ≤ (L + b) ^ b := by positivity
    dsimp only [Q]
    linarith
  have hDgeom := W.family.complexity.1.mono W.family.model hpP
  have hprod' : ε * (ξ * v) * γ = W.family.orbit h.val := by
    simpa only [mul_assoc] using hprod
  obtain ⟨y, _, hmean⟩ := hfreeze W.family.model (by linarith : 1 ≤ P) hDgeom hρ A
    (fun j x => ((hA j).unit_interval x).1) hsum hcells
    (W.family.vertical.observable (W.selectedWitness h).coordinate.2) W.family.vertical.lipBound
    (W.family.vertical.norm _) (W.family.vertical.lipschitz _)
    (W.family.vertical.lip_bound.trans (Real.exp_le_exp.mpr hpP))
    ε (ξ * v) γ (W.family.orbit h.val) hprod' hε hperiod
  let B (j : Fin n × ZMod M) (i : Fin W.family.outputDim) (x : ZMod N) :=
    W.family.model.frozenCyclicOrbitValue (W.family.vertical.observable i) ε (ξ * v) γ (y j) x
  have herror : (𝔼 x, ‖W.selectedRank h x -
      ∑ j, (A j x : ℂ) * B j (W.selectedWitness h).coordinate.2 x‖) ≤ Real.exp (-(2 * p)) / 2 := by
    apply hmean.trans
    exact (frozen_correlation_precision_error P D hD (NeZero.pos N) hlarge).trans
      (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by norm_num))
  obtain ⟨j, V⟩ := W.exists_rank_approximation_correlation hf h A B hQ
    (hcard.trans (Real.exp_le_exp.mpr hqQ))
    (fun j => (hA j).mono (by omega) hqQ) herror
  have hcost : productNiltestBudget (raisedNiltestBudget (p + Q + 2)) ≤ (P + C) ^ C :=
    (frozen_witness_budget_mono (by positivity) (by linarith)).trans hQC
  refine ⟨y j, fun x => W.family.vertical.unit _, ?_⟩
  exact ⟨(Classical.choice V).mono hcost⟩

end Erdos3

end

section

namespace Erdos3.NativeCorrelationStructure

open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff

variable {s r N : ℕ} [NeZero N] {p q : ℝ} {f : ZMod N → ℂ}
  (W : NativeCorrelationStructure s r N p f)
  {L : Type} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (E : RationalFilteredNilmanifold L s d) (T : E.DegreeRankStructure r)
  (hpq : p ≤ q) (hT : T.ComplexityLE q)
  (V : E.UnitVerticalObservable (T.realSubgroup s r) (Fin W.family.outputDim) q)
  (g : ZMod N → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
  (hg : ∀ h, E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (g h) = 1)

noncomputable def replacementFamily : NativeDegreeRankFamily s r (ZMod N) q where
  L := L
  dim := d
  model := E
  rank := T
  complexity := hT
  orbit := g
  normalized := hg
  outputDim := W.family.outputDim
  output_pos := W.family.output_pos
  output_bound := W.family.output_bound.trans (Real.exp_le_exp.mpr hpq)
  vertical := V

theorem replacementFamily_evalCyclic (i : Fin W.family.outputDim) (h x : ZMod N) :
    (W.replacementFamily E T hpq hT V g hg).evalCyclic N i h x =
      V.observable i (QuotientGroup.mk (E.filtration.realification.polynomialOrbitEval
        (fun _ : Unit => 1) (fun _ => (x.val : ℤ)) (g h))) := rfl

theorem replacementFamily_residual (h : ZMod N) :
    nativeCorrelationResidual f (W.mixed.mono hpq)
        (W.replacementFamily E T hpq hT V g hg) h =
      W.replacedRankResidual h (fun i x => V.observable i (QuotientGroup.mk
        (E.filtration.realification.polynomialOrbitEval
          (fun _ : Unit => 1) (fun _ => (x.val : ℤ)) (g h)))) := rfl

noncomputable def replaceRank (H : Finset (ZMod N)) (hne : H.Nonempty)
    (hdense : Real.exp (-q) * Fintype.card (ZMod N) ≤ (H.card : ℝ))
    (hcorr : ∀ h ∈ H, Nonempty (NativeVectorCorrelation (s - 1) N q
      (W.replacedRankResidual h (fun i x => V.observable i (QuotientGroup.mk
        (E.filtration.realification.polynomialOrbitEval
          (fun _ : Unit => 1) (fun _ => (x.val : ℤ)) (g h))))))) :
    NativeCorrelationStructure s r N q f where
  shifts := H
  nonempty := hne
  density := hdense
  mixed := W.mixed.mono hpq
  family := W.replacementFamily E T hpq hT V g hg
  correlation := hcorr

end Erdos3.NativeCorrelationStructure

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.TopInvariantNiltestBudget
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct NNReal

variable {L σ : Type*} [LieRing L] [LieAlgebra ℚ L] {s d n : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (D : RationalFilteredNilmanifold L (s + 1) d)
  [TopologicalSpace (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1)))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1)))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1)))]
  [T2Space (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1)))]

theorem exists_topInvariant_niltest
    (Q : RationalFilteredNilmanifold (L ⧸ D.filtration.layerIdeal (s + 1)) s n)
    (hQF : Q.filtration = D.filtration.quotientTop)
    (hQL : Q.lattice = D.lattice.map
      (D.filtration.quotientStepHom (D.filtration.layerIdeal (s + 1)) le_rfl))
    {w : σ → ℕ} (T : D.Niltest w)
    (hinv : ∀ z ∈ D.filtration.realification.subgroup (s + 1), ∀ x,
      T.observable (z • x) = T.observable x)
    (H : ℕ) (hH : 1 ≤ H)
    (he : ∀ i j, RationalHeightLE (Q.basis.repr
      (lieQuotientMap (D.filtration.layerIdeal (s + 1)) (D.basis j)) i) H)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants Q.basis i j k) H) :
    ∃ S : Q.Niltest w,
      S.orbit = D.topQuotientOrbit Q hQF T.orbit ∧
      S.normBound = T.normBound ∧
      S.lipBound = rationalReconstructionLipschitzBound s d n H T.lipBound T.normBound ∧
      ∀ x, S.eval x = T.eval x := by
  have hcover : Q.lattice ≤ D.lattice.map
      (mapOfSteps (lieQuotientMap (D.filtration.layerIdeal (s + 1)))) := by
    rw [hQL]
    exact le_rfl
  obtain ⟨f, hf, hfLip, hfBound⟩ := exists_lipschitz_realification_reconstruction
    D.basis Q.basis (lieQuotientMap (D.filtration.layerIdeal (s + 1)))
    (lieQuotientMap_surjective _) D.lattice Q.lattice hcover
    D.grid Q.grid H D.grid_pos Q.grid_pos hH D.outer_grid Q.outer_grid he hc
    T.observable (fun k hk x => hinv k (by
      apply (realification_mkQ_eq_zero_iff
        (D.filtration.layerIdeal (s + 1)).toSubmodule k.coord).mp
      exact congrArg (fun z : Q.RealGroup => z.coord) (MonoidHom.mem_ker.mp hk))
      (QuotientGroup.mk x)) T.lipBound T.normBound T.lipschitz T.norm_le
  let S : Q.Niltest w := {
    orbit := D.topQuotientOrbit Q hQF T.orbit
    observable := f
    normBound := T.normBound
    lipBound := rationalReconstructionLipschitzBound s d n H T.lipBound T.normBound
    norm_le := hfBound
    lipschitz := by
      let : MetricSpace (Q.RealGroup ⧸ Q.lattice.map realificationHom) :=
        realificationQuotientMetricSpace Q.basis Q.lattice Q.grid Q.grid_pos Q.outer_grid
      exact hfLip.weaken (by simp only [Fintype.card_fin]; exact le_rfl)
  }
  refine ⟨S, rfl, rfl, rfl, ?_⟩
  intro x
  exact (congrArg (fun z : Q.RealGroup => f (QuotientGroup.mk z))
    (D.topQuotientOrbit_eval Q hQF T.orbit x)).trans (hf _)

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct NNReal

theorem exists_topInvariant_niltest_budget (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L σ : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d n : ℕ} (D : RationalFilteredNilmanifold L (s + 1) d)
      [TopologicalSpace (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1)))]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1)))]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1)))]
      [T2Space (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1)))]
      (Q : RationalFilteredNilmanifold (L ⧸ D.filtration.layerIdeal (s + 1)) s n)
      (hQF : Q.filtration = D.filtration.quotientTop)
      (_hQL : Q.lattice = D.lattice.map
        (D.filtration.quotientStepHom (D.filtration.layerIdeal (s + 1)) le_rfl))
      {w : σ → ℕ} (T : D.Niltest w) (p : ℝ),
      0 ≤ p → T.ComplexityLE p → Q.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (Q.basis.repr
        (lieQuotientMap (D.filtration.layerIdeal (s + 1)) (D.basis j)) i) ≤ p) →
      (∀ z ∈ D.filtration.realification.subgroup (s + 1), ∀ x,
        T.observable (z • x) = T.observable x) →
      ∃ S : Q.Niltest w, S.orbit = D.topQuotientOrbit Q hQF T.orbit ∧
        S.normBound = T.normBound ∧ S.ComplexityLE ((p + C) ^ C) ∧
        ∀ x, S.eval x = T.eval x := by
  obtain ⟨a, _, hcost⟩ := exists_rationalReconstructionLipschitzBound_exp s
  let X : Polynomial ℕ := Polynomial.X
  let P := (X + 1 + Polynomial.C a) ^ a + X + 4
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro L σ _ _ _ _ _ _ d n D _ _ _ _ Q hQF hQL w T p hp hT hQ he hinv
  let H := ⌈Real.exp p⌉₊
  obtain ⟨S, hSo, hSn, hSl, hSe⟩ := D.exists_topInvariant_niltest Q hQF hQL T hinv H
    (one_le_ceil_exp p) (fun i j => rationalHeightLE_ceil_exp (he i j))
    (fun i j k => rationalHeightLE_ceil_exp (hQ.2.2.1 i j k))
  have hB : (T.normBound : ℝ) ≤ Real.exp p := by
    linarith [T.observable_budget hT, T.lipBound.coe_nonneg]
  have hL : (T.lipBound : ℝ) ≤ Real.exp p := by
    linarith [T.observable_budget hT, T.normBound.coe_nonneg]
  have hpp : Real.exp p ≤ Real.exp (p + 1) := Real.exp_le_exp.mpr (by linarith)
  let r := (p + 1 + a) ^ a
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hK : (S.lipBound : ℝ) ≤ Real.exp r := by
    rw [hSl]
    exact hcost d n H T.lipBound T.normBound (p + 1) (by linarith)
      (hT.1.1.trans (by linarith)) (hQ.1.trans (by linarith))
      (ceil_exp_le_exp_add_one hp) (hL.trans hpp) (hB.trans hpp)
  have hnum : 2 + (S.normBound : ℝ) + (S.lipBound : ℝ) ≤ Real.exp (r + p + 4) := by
    have hSn' : (S.normBound : ℝ) ≤ Real.exp (r + p) := by
      rw [hSn]
      exact hB.trans (Real.exp_le_exp.mpr (by linarith))
    have hSl' : (S.lipBound : ℝ) ≤ Real.exp (r + p) :=
      hK.trans (Real.exp_le_exp.mpr (by linarith))
    calc
      _ ≤ 4 * Real.exp (r + p) := by linarith [Real.one_le_exp (show 0 ≤ r + p by linarith)]
      _ ≤ Real.exp 4 * Real.exp (r + p) := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (4 : ℝ)]) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hbound : r + p + 4 ≤ (p + C) ^ C := by
    simpa [r, P, X, Polynomial.eval₂_pow] using hbudget p hp
  refine ⟨S, hSo, hSn, ⟨hQ.mono Q ((by linarith : p ≤ r + p + 4).trans hbound), ?_⟩, hSe⟩
  exact ((Real.log_le_iff_le_exp (by positivity)).mpr hnum).trans hbound

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeSharedFrozenCorrelations
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct NNReal

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
  {s d e : ℕ} (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M s e)
  (φ : L →ₗ⁅ℚ⁆ M) (a r : E.RealGroup)
  (h : ∀ γ ∈ D.realLattice,
    r⁻¹ * realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := E.filtration.lowerCentralSeries_eq_bot) φ γ * r ∈ E.realLattice)

theorem lipschitz_native_frozenCosetMap {A C : ℝ≥0}
    (hφ : letI := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
      letI := rightMetricSpace (hnil := E.filtration.realification.lowerCentralSeries_eq_bot) (E.basis.baseChange ℝ)
      LipschitzWith C (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := E.filtration.lowerCentralSeries_eq_bot) φ))
    (ha : letI := rightMetricSpace (hnil := E.filtration.realification.lowerCentralSeries_eq_bot) (E.basis.baseChange ℝ)
      LipschitzWith A (fun x => a * x)) :
    letI := D.metricSpace
    letI := E.metricSpace
    LipschitzWith (A * C) (frozenCosetMap D.realLattice E.realLattice
      (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := E.filtration.lowerCentralSeries_eq_bot) φ) a r h) := by
  let : FiniteDimensional ℝ (ℝ ⊗[ℚ] L) := (D.basis.baseChange ℝ).finiteDimensional_of_finite
  let : FiniteDimensional ℝ (ℝ ⊗[ℚ] M) := (E.basis.baseChange ℝ).finiteDimensional_of_finite
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
  let := rightMetricSpace (hnil := E.filtration.realification.lowerCentralSeries_eq_bot) (E.basis.baseChange ℝ)
  let := rightMetricSpace_isIsometricSMul (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
  let := rightMetricSpace_isIsometricSMul (hnil := E.filtration.realification.lowerCentralSeries_eq_bot) (E.basis.baseChange ℝ)
  exact lipschitz_frozenCosetMap D.realLattice E.realLattice D.realLattice_closed_discrete.1
    E.realLattice_closed_discrete.1 _ a r h hφ ha

include h in
theorem exists_positive_frozen_observable {A C ℓ : ℝ≥0}
    (hφ : letI := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
      letI := rightMetricSpace (hnil := E.filtration.realification.lowerCentralSeries_eq_bot) (E.basis.baseChange ℝ)
      LipschitzWith C (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := E.filtration.lowerCentralSeries_eq_bot) φ))
    (ha : letI := rightMetricSpace (hnil := E.filtration.realification.lowerCentralSeries_eq_bot) (E.basis.baseChange ℝ)
      LipschitzWith A (fun x => a * x))
    (u : E.Space → ℂ) (hu : letI := E.metricSpace; LipschitzWith ℓ u)
    (hunit : ∀ x, (u x).im = 0 ∧ 0 ≤ (u x).re ∧ (u x).re ≤ 1) :
    ∃ v : D.Space → ℂ,
      (letI := D.metricSpace; LipschitzWith (ℓ * (A * C)) v) ∧
      (∀ x, (v x).im = 0 ∧ 0 ≤ (v x).re ∧ (v x).re ≤ 1) ∧ (∀ x, ‖v x‖ ≤ 1) ∧
      ∀ x : D.RealGroup, v (QuotientGroup.mk x) = u (QuotientGroup.mk
        (a * realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := E.filtration.lowerCentralSeries_eq_bot) φ x * r)) := by
  let := D.metricSpace
  let := E.metricSpace
  let f := frozenCosetMap D.realLattice E.realLattice
    (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := E.filtration.lowerCentralSeries_eq_bot) φ) a r h
  have hf : LipschitzWith (A * C) f := D.lipschitz_native_frozenCosetMap E φ a r h hφ ha
  refine ⟨u ∘ f, hu.comp hf, fun x => hunit (f x), ?_, fun _ => rfl⟩
  intro x
  change ‖u (f x)‖ ≤ 1
  rw [← positiveClip_eq_self (u (f x)) (hunit (f x))]
  exact norm_positiveClip_le_one _

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

theorem native_frozenCosetMap_dist_le {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)] {s d e : ℕ}
    (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M s e)
    (φ : L →ₗ⁅ℚ⁆ M) (r a b : E.RealGroup)
    (h : ∀ γ ∈ D.realLattice, r⁻¹ * realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := E.filtration.lowerCentralSeries_eq_bot) φ γ * r ∈ E.realLattice)
    {A C : ℝ≥0}
    (hφ :
      letI := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
      letI := rightMetricSpace (hnil := E.filtration.realification.lowerCentralSeries_eq_bot) (E.basis.baseChange ℝ)
      LipschitzWith C (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := E.filtration.lowerCentralSeries_eq_bot) φ))
    (ha :
      letI := rightMetricSpace (hnil := E.filtration.realification.lowerCentralSeries_eq_bot) (E.basis.baseChange ℝ)
      LipschitzWith A (fun x => a * x)) (x y : D.RealGroup) :
    letI := rightMetricSpace (hnil := E.filtration.realification.lowerCentralSeries_eq_bot)
      (E.basis.baseChange ℝ)
    letI := D.metricSpace
    letI := E.metricSpace
    let ψ := realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := E.filtration.lowerCentralSeries_eq_bot) φ
    dist (QuotientGroup.mk (a * ψ x * r) : E.Space) (QuotientGroup.mk (b * ψ y * r)) ≤
      (A * C : ℝ≥0) * dist (QuotientGroup.mk x : D.Space) (QuotientGroup.mk y) + dist a b := by
  let : FiniteDimensional ℝ (ℝ ⊗[ℚ] L) := (D.basis.baseChange ℝ).finiteDimensional_of_finite
  let : FiniteDimensional ℝ (ℝ ⊗[ℚ] M) := (E.basis.baseChange ℝ).finiteDimensional_of_finite
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
  let := rightMetricSpace (hnil := E.filtration.realification.lowerCentralSeries_eq_bot) (E.basis.baseChange ℝ)
  let := rightMetricSpace_isIsometricSMul (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  let := rightMetricSpace_isIsometricSMul (hnil := E.filtration.realification.lowerCentralSeries_eq_bot)
    (E.basis.baseChange ℝ)
  exact frozenCosetMap_dist_le D.realLattice E.realLattice D.realLattice_closed_discrete.1
    E.realLattice_closed_discrete.1 _ r h a b hφ ha (QuotientGroup.mk x) (QuotientGroup.mk y)

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup

noncomputable def conjugationPullback {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d e : ℕ}
    (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M s e)
    (φ : L →ₗ⁅ℚ⁆ M) (q : ℕ) : Subgroup D.filtration.Group :=
  ⨅ z : {z : E.filtration.Group // E.basis.equivFun z.coord ∈ denominatorGrid q},
    (E.lattice.map (MulAut.conj z.val).toMonoidHom).comap
      (NilpotentLieBCHGroup.map (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := E.filtration.lowerCentralSeries_eq_bot) φ)

theorem exists_uniform_conjugated_source_cover (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
      [LieRing M] [LieAlgebra ℚ M] {d e : ℕ}
      (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M s e)
      (φ : L →ₗ⁅ℚ⁆ M) (p : ℝ), 0 ≤ p → D.GeometryComplexityLE p → E.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (E.basis.repr (φ (D.basis j)) i) ≤ p) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
      ∃ Λ : Subgroup D.filtration.Group,
        Λ ≤ D.conjugationPullback E φ q ∧ Λ ≤ D.lattice ∧
        (Λ.subgroupOf D.lattice).Characteristic ∧ (Λ.subgroupOf D.lattice).Normal ∧
        (Λ.subgroupOf D.lattice).FiniteIndex ∧ (Λ.relIndex D.lattice : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ (N : ℕ) (hN : 0 < N)
          (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates D.basis Λ)
          (hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid N),
          (D.withLattice Λ N hN hin hout).GeometryComplexityLE ((p + C) ^ C) := by
  obtain ⟨a, _, hconj⟩ := exists_uniform_conjugated_inner_grid s
  let X : Polynomial ℕ := Polynomial.X
  let U := X + 1 + (X + 1 + Polynomial.C a) ^ a + (X + 2) ^ 3
  let P := U + 2 * U ^ 2 + (U + 2) ^ 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro L M _ _ _ _ d e D E φ p hp hD hE hφ q hq hqp
  classical
  let t := p + 1
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hpt : p ≤ t := le_add_of_nonneg_right zero_le_one
  let H := ⌈Real.exp p⌉₊
  have hH : (H : ℝ) ≤ Real.exp t := ceil_exp_le_exp_add_one hp
  obtain ⟨B, hB, hBb, hBgrid⟩ := hconj E.basis E.filtration.lowerCentralSeries_eq_bot
    E.lattice E.grid q H t E.grid_pos hq E.inner_grid ht
    (by simpa only [Fintype.card_fin] using hE.1.trans hpt) hH
    (fun i j k => rationalHeightLE_ceil_exp (hE.2.2.1 i j k))
    (hE.2.1.trans (Real.exp_le_exp.mpr hpt)) (hqp.trans (Real.exp_le_exp.mpr hpt))
  let A := LinearMap.toMatrix D.basis E.basis φ.toLinearMap
  have hAb : (matrixDenominator A : ℝ) ≤ Real.exp ((p + 2) ^ 3) := by
    apply matrixDenominator_le_exp_power A hp 1
      (by simpa only [Fintype.card_fin] using hE.1)
      (by simpa only [Fintype.card_fin] using hD.1)
    intro i j
    have h := ((rationalLogHeight_le_iff _ p).mp (hφ i j)).2
    dsimp only [A]
    rw [LinearMap.toMatrix_apply]
    exact h.trans (Real.exp_le_exp.mpr (by simp only [pow_one]; linarith))
  let N₀ := B * matrixDenominator A
  have hN₀ : 0 < N₀ := Nat.mul_pos hB (matrixDenominator_pos A)
  have hgrid : scaledIntegerGrid N₀ ⊆ bchSubgroupCoordinates D.basis (D.conjugationPullback E φ q) := by
    intro x hx
    change (⟨D.basis.equivFun.symm x⟩ : D.filtration.Group) ∈ D.conjugationPullback E φ q
    apply Subgroup.mem_iInf.mpr
    intro z
    change x ∈ bchSubgroupCoordinates D.basis
      ((E.lattice.map (MulAut.conj z.val).toMonoidHom).comap
        (NilpotentLieBCHGroup.map (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := E.filtration.lowerCentralSeries_eq_bot) φ))
    rw [bchSubgroupCoordinates_comap D.basis E.basis φ]
    exact hBgrid z.val z.property (matrix_mulVec_fine_grid A B hx)
  let u := t + (t + a) ^ a + (p + 2) ^ 3
  have htu : t ≤ u := by
    exact (le_add_of_nonneg_right (pow_nonneg (add_nonneg ht (Nat.cast_nonneg a)) _)).trans
      (le_add_of_nonneg_right (pow_nonneg (by linarith) _))
  have hu : 0 ≤ u := ht.trans htu
  have hpu : p ≤ u := hpt.trans htu
  have hN₀b : (N₀ : ℝ) ≤ Real.exp u := by
    calc
      _ = (B : ℝ) * matrixDenominator A := Nat.cast_mul _ _
      _ ≤ Real.exp ((t + a) ^ a) * Real.exp ((p + 2) ^ 3) :=
        mul_le_mul hBb hAb (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp ((t + a) ^ a + (p + 2) ^ 3) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by dsimp only [u]; linarith)
  obtain ⟨Λ, htarget, hΛ, hchar, hnormal, hfinite, hindex, N, hN, hNb, hin, hout⟩ :=
    D.filtration.exists_normal_cover_exp_quadratic D.basis D.lattice (D.conjugationPullback E φ q)
      D.grid N₀ D.grid_pos hN₀ D.inner_grid D.outer_grid hgrid hu
      (by simpa only [Fintype.card_fin] using hD.1.trans hpu)
      (hD.2.1.trans (Real.exp_le_exp.mpr hpu)) hN₀b
  have hsum : u + 2 * u ^ 2 + (u + 2) ^ 2 ≤ (p + C) ^ C := by
    simpa [P, U, X, u, t, Polynomial.eval₂_pow] using hbudget p hp
  have huC : u ≤ (p + C) ^ C :=
    ((le_add_of_nonneg_right (by positivity : 0 ≤ 2 * u ^ 2)).trans
      (le_add_of_nonneg_right (sq_nonneg (u + 2)))).trans hsum
  have hiC : 2 * u ^ 2 ≤ (p + C) ^ C :=
    ((le_add_of_nonneg_left hu).trans (le_add_of_nonneg_right (sq_nonneg (u + 2)))).trans hsum
  have hgC : (u + 2) ^ 2 ≤ (p + C) ^ C :=
    (le_add_of_nonneg_left (add_nonneg hu (by positivity))).trans hsum
  exact ⟨Λ, htarget, hΛ, hchar, hnormal, hfinite,
    hindex.trans (Real.exp_le_exp.mpr hiC), N, hN, hin, hout,
    D.withLattice_geometry Λ N hN hin hout hD (hpu.trans huC) (hNb.trans (Real.exp_le_exp.mpr hgC))⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct

theorem real_conjugationPullback_property {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d e : ℕ}
    (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M s e)
    (φ : L →ₗ⁅ℚ⁆ M) (q : ℕ) (hq : 0 < q) (Λ : Subgroup D.filtration.Group)
    (hΛ : Λ ≤ D.conjugationPullback E φ q)
    (r : E.RealGroup) (hr : (E.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid q) :
    ∀ γ ∈ Λ.map realificationHom,
      r⁻¹ * realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := E.filtration.lowerCentralSeries_eq_bot) φ γ * r ∈ E.realLattice := by
  obtain ⟨z, hz, rfl⟩ := (realification_grid_iff
    (hnil := E.filtration.lowerCentralSeries_eq_bot) E.basis q hq r).mp hr
  intro γ hγ
  obtain ⟨c, hc, rfl⟩ := Subgroup.mem_map.mp hγ
  have h := Subgroup.mem_iInf.mp (hΛ hc) ⟨z, hz⟩
  change NilpotentLieBCHGroup.map (hnil := D.filtration.lowerCentralSeries_eq_bot)
    (hM := E.filtration.lowerCentralSeries_eq_bot) φ c ∈
      E.lattice.map (MulAut.conj z).toMonoidHom at h
  obtain ⟨v, hv, heq⟩ := Subgroup.mem_map.mp h
  have hconj : z⁻¹ * NilpotentLieBCHGroup.map (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := E.filtration.lowerCentralSeries_eq_bot) φ c * z = v := by
    rw [← heq]
    change z⁻¹ * (z * v * z⁻¹) * z = v
    group
  rw [realificationMap_realificationHom, ← map_inv, ← map_mul, ← map_mul, hconj]
  exact Subgroup.mem_map.mpr ⟨v, hv, rfl⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3

theorem mapped_normal_conjugation_mem {G H : Type*} [Group G] [Group H]
    (Γ Λ : Subgroup G) (hle : Λ ≤ Γ) (hnormal : (Λ.subgroupOf Γ).Normal)
    (f : G →* H) {κ x : H} (hκ : κ ∈ Γ.map f) (hx : x ∈ Λ.map f) :
    κ * x * κ⁻¹ ∈ Λ.map f := by
  obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.mp hκ
  obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
  refine Subgroup.mem_map.mpr ⟨k * y * k⁻¹,
    (Subgroup.normal_subgroupOf_iff hle).mp hnormal y k hy hk, ?_⟩
  simp only [map_mul, map_inv]

namespace RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct

theorem normalized_right_compatibility {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d e : ℕ}
    (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M s e)
    (φ : L →ₗ⁅ℚ⁆ M) (q : ℕ) (hq : 0 < q) (Λ : Subgroup D.filtration.Group)
    (hconj : Λ ≤ D.conjugationPullback E φ q) (hle : Λ ≤ D.lattice)
    (hnormal : (Λ.subgroupOf D.lattice).Normal)
    (κ : D.RealGroup) (hκ : κ ∈ D.realLattice) (r : E.RealGroup)
    (hr : (E.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid q) :
    let ψ := realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := E.filtration.lowerCentralSeries_eq_bot) φ
    ∀ x ∈ Λ.map realificationHom, (ψ κ⁻¹ * r)⁻¹ * ψ x * (ψ κ⁻¹ * r) ∈ E.realLattice := by
  let ψ := realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
    (hM := E.filtration.lowerCentralSeries_eq_bot) φ
  have hright := D.real_conjugationPullback_property E φ q hq Λ hconj r hr
  dsimp only
  intro x hx
  have hmem := mapped_normal_conjugation_mem D.lattice Λ hle hnormal realificationHom hκ hx
  have heq : (ψ κ⁻¹ * r)⁻¹ * ψ x * (ψ κ⁻¹ * r) = r⁻¹ * ψ (κ * x * κ⁻¹) * r := by
    simp only [map_mul, map_inv]
    group
  rw [heq]
  exact hright _ hmem

end RationalFilteredNilmanifold
end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct NNReal

theorem exists_uniform_frozen_coset_map (s k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
      [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
      {d e : ℕ} (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M s e)
      (φ : L →ₗ⁅ℚ⁆ M) (p : ℝ), 0 ≤ p → D.GeometryComplexityLE p → E.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (E.basis.repr (φ (D.basis j)) i) ≤ p) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
      ∃ Λ : Subgroup D.filtration.Group, Λ ≤ D.lattice ∧
        (Λ.subgroupOf D.lattice).Characteristic ∧ (Λ.subgroupOf D.lattice).Normal ∧
        (Λ.subgroupOf D.lattice).FiniteIndex ∧ (Λ.relIndex D.lattice : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ (N : ℕ) (hN : 0 < N)
          (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates D.basis Λ)
          (hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid N),
          let Q := D.withLattice Λ N hN hin hout
          Q.GeometryComplexityLE ((p + C) ^ C) ∧
          ∀ a r : E.RealGroup,
            (∀ i, |(E.basis.baseChange ℝ).repr a.coord i| ≤ Real.exp ((p + 2) ^ k)) →
            (E.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid q →
            ∃ (f : Q.Space → E.Space) (K : ℝ≥0),
              (K : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
              (letI := Q.metricSpace; letI := E.metricSpace; LipschitzWith K f) ∧
              ∀ x : Q.RealGroup, f (QuotientGroup.mk x) = QuotientGroup.mk
                (a * realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
                  (hM := E.filtration.lowerCentralSeries_eq_bot) φ x * r) := by
  obtain ⟨c₀, _, hcover⟩ := exists_uniform_conjugated_source_cover s
  obtain ⟨c₁, _, hleft⟩ := exists_uniform_left_lipschitz_exp_bound s k
  let X : Polynomial ℕ := Polynomial.X
  let P := (X + Polynomial.C c₀) ^ c₀ + X +
    (X + 1 + Polynomial.C c₁) ^ c₁ + (X + 1 + 2) ^ 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro L M _ _ _ _ _ _ _ _ _ _ _ _ d e D E φ p hp hD hE hφ q hq hqp
  obtain ⟨Λ, htarget, hΛ, hchar, hnormal, hfinite, hindex, N, hN, hin, hout, hQ⟩ :=
    hcover D E φ p hp hD hE hφ q hq hqp
  let Q := D.withLattice Λ N hN hin hout
  let t := p + 1
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hpt : p ≤ t := le_add_of_nonneg_right zero_le_one
  have hsum : (p + c₀) ^ c₀ + p + (t + c₁) ^ c₁ + (t + 2) ^ 2 ≤ (p + C) ^ C := by
    simpa [P, X, t, Polynomial.eval₂_pow] using hbudget p hp
  have hcovC : (p + c₀) ^ c₀ ≤ (p + C) ^ C := by
    exact (((le_add_of_nonneg_right hp).trans
      (le_add_of_nonneg_right (pow_nonneg (add_nonneg ht (Nat.cast_nonneg c₁)) _))).trans
      (le_add_of_nonneg_right (sq_nonneg (t + 2)))).trans hsum
  have hcostC : p + (t + c₁) ^ c₁ + (t + 2) ^ 2 ≤ (p + C) ^ C := by
    have hc : 0 ≤ (p + c₀) ^ c₀ := pow_nonneg (add_nonneg hp (Nat.cast_nonneg c₀)) _
    linarith
  let H := ⌈Real.exp p⌉₊
  have hH : (H : ℝ) ≤ Real.exp t := ceil_exp_le_exp_add_one hp
  have hd : (Fintype.card (Fin d) : ℝ) ≤ t := by simpa only [Fintype.card_fin] using hD.1.trans hpt
  have he : (Fintype.card (Fin e) : ℝ) ≤ t := by simpa only [Fintype.card_fin] using hE.1.trans hpt
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
  let := rightMetricSpace (hnil := E.filtration.realification.lowerCentralSeries_eq_bot) (E.basis.baseChange ℝ)
  obtain ⟨A, _, hA, hALip⟩ := hleft (E.basis.baseChange ℝ) (lieStructureConstants E.basis) H t
    E.filtration.realification.lowerCentralSeries_eq_bot
    (fun i j k => (realLieBasis_structure E.basis i j k).symm) ht he hH
    (fun i j k => rationalHeightLE_ceil_exp (hE.2.2.1 i j k))
  obtain ⟨B, _, hB, hBLip⟩ := exists_realificationMap_lipschitz_exp_bound
    (hnil := D.filtration.lowerCentralSeries_eq_bot) (hM := E.filtration.lowerCentralSeries_eq_bot)
    D.basis E.basis φ H ht hd he hH (fun i j => rationalHeightLE_ceil_exp (hφ i j))
  refine ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex.trans (Real.exp_le_exp.mpr hcovC),
    N, hN, hin, hout, hQ.mono Q hcovC, ?_⟩
  intro a r ha hr
  have hconj := D.real_conjugationPullback_property E φ q hq Λ htarget r hr
  have ha' : LipschitzWith A (fun x => a * x) := hALip a (fun i =>
    (ha i).trans (Real.exp_le_exp.mpr (pow_le_pow_left₀ (by linarith) (by dsimp [t]; linarith) _)))
  let f := frozenCosetMap Q.realLattice E.realLattice
    (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := E.filtration.lowerCentralSeries_eq_bot) φ) a r hconj
  have hf : letI := Q.metricSpace; letI := E.metricSpace; LipschitzWith (A * B) f :=
    Q.lipschitz_native_frozenCosetMap E φ a r hconj hBLip ha'
  refine ⟨f, A * B, ?_, hf, fun _ => rfl⟩
  calc
    _ = (A : ℝ) * B := by simp only [NNReal.coe_mul]
    _ ≤ Real.exp ((t + c₁) ^ c₁) * Real.exp ((t + 2) ^ 2) :=
      mul_le_mul hA hB B.coe_nonneg (Real.exp_pos _).le
    _ = Real.exp ((t + c₁) ^ c₁ + (t + 2) ^ 2) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct NNReal

theorem exists_uniform_frozen_map (s k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
      [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
      {d e : ℕ} (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M s e)
      (φ : L →ₗ⁅ℚ⁆ M) (p : ℝ), 0 ≤ p → D.GeometryComplexityLE p → E.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (E.basis.repr (φ (D.basis j)) i) ≤ p) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
      ∃ Λ : Subgroup D.filtration.Group, Λ ≤ D.lattice ∧
        (Λ.subgroupOf D.lattice).Characteristic ∧ (Λ.subgroupOf D.lattice).Normal ∧
        (Λ.subgroupOf D.lattice).FiniteIndex ∧ (Λ.relIndex D.lattice : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ (N : ℕ) (hN : 0 < N)
          (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates D.basis Λ)
          (hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid N),
          let Q := D.withLattice Λ N hN hin hout
          Q.GeometryComplexityLE ((p + C) ^ C) ∧
          ∀ a r : E.RealGroup,
            (∀ i, |(E.basis.baseChange ℝ).repr a.coord i| ≤ Real.exp ((p + 2) ^ k)) →
            (E.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid q →
            ∃ h : ∀ γ ∈ Q.realLattice,
                r⁻¹ * realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
                  (hM := E.filtration.lowerCentralSeries_eq_bot) φ γ * r ∈ E.realLattice,
              ∃ K : ℝ≥0, (K : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
                (letI := Q.metricSpace
                 letI := E.metricSpace
                 LipschitzWith K (frozenCosetMap Q.realLattice E.realLattice
                   (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
                     (hM := E.filtration.lowerCentralSeries_eq_bot) φ) a r h)) := by
  obtain ⟨c₀, _, hcover⟩ := exists_uniform_conjugated_source_cover s
  obtain ⟨c₁, _, hleft⟩ := exists_uniform_left_lipschitz_exp_bound s k
  let X : Polynomial ℕ := Polynomial.X
  let P := (X + Polynomial.C c₀) ^ c₀ + X +
    (X + 1 + Polynomial.C c₁) ^ c₁ + (X + 1 + 2) ^ 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro L M _ _ _ _ _ _ _ _ _ _ _ _ d e D E φ p hp hD hE hφ q hq hqp
  obtain ⟨Λ, htarget, hΛ, hchar, hnormal, hfinite, hindex, N, hN, hin, hout, hQ⟩ :=
    hcover D E φ p hp hD hE hφ q hq hqp
  let Q := D.withLattice Λ N hN hin hout
  let t := p + 1
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hpt : p ≤ t := le_add_of_nonneg_right zero_le_one
  have hsum : (p + c₀) ^ c₀ + p + (t + c₁) ^ c₁ + (t + 2) ^ 2 ≤ (p + C) ^ C := by
    simpa [P, X, t, Polynomial.eval₂_pow] using hbudget p hp
  have hcovC : (p + c₀) ^ c₀ ≤ (p + C) ^ C := by
    exact (((le_add_of_nonneg_right hp).trans
      (le_add_of_nonneg_right (pow_nonneg (add_nonneg ht (Nat.cast_nonneg c₁)) _))).trans
      (le_add_of_nonneg_right (sq_nonneg (t + 2)))).trans hsum
  have hcostC : p + (t + c₁) ^ c₁ + (t + 2) ^ 2 ≤ (p + C) ^ C := by
    have hc : 0 ≤ (p + c₀) ^ c₀ := pow_nonneg (add_nonneg hp (Nat.cast_nonneg c₀)) _
    linarith
  let H := ⌈Real.exp p⌉₊
  have hH : (H : ℝ) ≤ Real.exp t := ceil_exp_le_exp_add_one hp
  have hd : (Fintype.card (Fin d) : ℝ) ≤ t := by simpa only [Fintype.card_fin] using hD.1.trans hpt
  have he : (Fintype.card (Fin e) : ℝ) ≤ t := by simpa only [Fintype.card_fin] using hE.1.trans hpt
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
  let := rightMetricSpace (hnil := E.filtration.realification.lowerCentralSeries_eq_bot) (E.basis.baseChange ℝ)
  obtain ⟨A, _, hA, hALip⟩ := hleft (E.basis.baseChange ℝ) (lieStructureConstants E.basis) H t
    E.filtration.realification.lowerCentralSeries_eq_bot
    (fun i j k => (realLieBasis_structure E.basis i j k).symm) ht he hH
    (fun i j k => rationalHeightLE_ceil_exp (hE.2.2.1 i j k))
  obtain ⟨B, _, hB, hBLip⟩ := exists_realificationMap_lipschitz_exp_bound
    (hnil := D.filtration.lowerCentralSeries_eq_bot) (hM := E.filtration.lowerCentralSeries_eq_bot)
    D.basis E.basis φ H ht hd he hH (fun i j => rationalHeightLE_ceil_exp (hφ i j))
  refine ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex.trans (Real.exp_le_exp.mpr hcovC),
    N, hN, hin, hout, hQ.mono Q hcovC, ?_⟩
  intro a r ha hr
  have hconj := D.real_conjugationPullback_property E φ q hq Λ htarget r hr
  have ha' : LipschitzWith A (fun x => a * x) := hALip a (fun i =>
    (ha i).trans (Real.exp_le_exp.mpr (pow_le_pow_left₀ (by linarith) (by dsimp [t]; linarith) _)))
  refine ⟨hconj, A * B, ?_, Q.lipschitz_native_frozenCosetMap E φ a r hconj hBLip ha'⟩
  calc
    _ = (A : ℝ) * B := by simp only [NNReal.coe_mul]
    _ ≤ Real.exp ((t + c₁) ^ c₁) * Real.exp ((t + 2) ^ 2) :=
      mul_le_mul hA hB B.coe_nonneg (Real.exp_pos _).le
    _ = Real.exp ((t + c₁) ^ c₁ + (t + 2) ^ 2) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

theorem realificationMap_id_apply {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    (D : RationalFilteredNilmanifold L s d) (x : D.RealGroup) :
    realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := D.filtration.lowerCentralSeries_eq_bot) (LieHom.id : L →ₗ⁅ℚ⁆ L) x = x := by
  apply NilpotentLieBCHGroup.ext
  change realificationLieHom (LieHom.id : L →ₗ⁅ℚ⁆ L) x.coord = x.coord
  generalize x.coord = y
  induction y using TensorProduct.inductionOn with
  | tmul a y => rfl
  | add y z hy hz => simp only [map_add, hy, hz]

theorem exists_uniform_unit_frozen_cover (s k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L I : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype I]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d r : ℕ} (D : RationalFilteredNilmanifold L s d) (R : D.DegreeRankStructure r)
      (p : ℝ), 0 ≤ p → R.ComplexityLE p →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
      ∃ Λ : Subgroup D.filtration.Group, Λ ≤ D.lattice ∧
        (Λ.subgroupOf D.lattice).Characteristic ∧ (Λ.subgroupOf D.lattice).Normal ∧
        (Λ.subgroupOf D.lattice).FiniteIndex ∧ (Λ.relIndex D.lattice : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ (N : ℕ) (hN : 0 < N)
          (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates D.basis Λ)
          (hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid N),
          (R.withLattice Λ N hN hin hout).ComplexityLE ((p + C) ^ C) ∧
          ∀ (V : D.UnitVerticalObservable (R.realSubgroup s r) I p) (a u : D.RealGroup),
            (∀ i, |(D.basis.baseChange ℝ).repr a.coord i| ≤ Real.exp ((p + 2) ^ k)) →
            (D.basis.baseChange ℝ).equivFun u.coord ∈ realDenominatorGrid q →
            ∃ U : (D.withLattice Λ N hN hin hout).UnitVerticalObservable
                ((R.withLattice Λ N hN hin hout).realSubgroup s r) I ((p + C) ^ C),
              U.frequency = V.frequency ∧ ∀ i x,
                U.observable i (QuotientGroup.mk x) = V.observable i (QuotientGroup.mk (a * x * u)) := by
  obtain ⟨b, _, hcover⟩ := exists_uniform_frozen_coset_map s k
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (Polynomial.X + (Polynomial.X + Polynomial.C b) ^ b)
  refine ⟨C, hC, ?_⟩
  intro L I _ _ _ _ _ _ _ d r D R p hp hR q hq hqp
  classical
  have hcost : p + (p + b) ^ b ≤ (p + C) ^ C := by
    simpa [Polynomial.eval₂_pow] using hbudget p hp
  have hbp : 0 ≤ (p + b) ^ b := by positivity
  have hpC : p ≤ (p + C) ^ C := by linarith
  have hbC : (p + b) ^ b ≤ (p + C) ^ C := by linarith
  have hidheight (i j : Fin d) : rationalLogHeight (D.basis.repr ((LieHom.id : L →ₗ⁅ℚ⁆ L) (D.basis j)) i) ≤ p := by
    change rationalLogHeight (D.basis.repr (D.basis j) i) ≤ p
    by_cases hji : j = i
    · subst i
      simpa [rationalLogHeight] using hp
    · simpa [Basis.repr_self, Finsupp.single_apply, hji, rationalLogHeight] using hp
  obtain ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex, N, hN, hin, hout, hQ, hmaps⟩ :=
    hcover D D (LieHom.id : L →ₗ⁅ℚ⁆ L) p hp hR.1 hR.1 hidheight q hq hqp
  refine ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex.trans (Real.exp_le_exp.mpr hbC),
    N, hN, hin, hout, R.withLattice_complexity Λ N hN hin hout hR hpC
      (hQ.mono _ hbC), ?_⟩
  intro V a u ha hu
  obtain ⟨f, K, hK, hLip, hf⟩ := hmaps a u ha hu
  have hfid (x : D.RealGroup) : f (QuotientGroup.mk x) = QuotientGroup.mk (a * x * u) := by
    simpa only [D.realificationMap_id_apply] using hf x
  have hVK : ((V.lipBound * K : ℝ≥0) : ℝ) ≤ Real.exp ((p + C) ^ C) := by
    calc
      _ = (V.lipBound : ℝ) * K := NNReal.coe_mul _ _
      _ ≤ Real.exp p * Real.exp ((p + b) ^ b) :=
        mul_le_mul V.lip_bound hK K.coe_nonneg (Real.exp_pos p).le
      _ = Real.exp (p + (p + b) ^ b) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr hcost
  let U := V.frozenCover R Λ hΛ N hN hin hout a u f hfid K hLip hpC hVK
  refine ⟨U, rfl, ?_⟩
  intro i x
  exact congrArg (V.observable i) (hfid x)

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct NNReal

theorem exists_shared_frozen_unit_observable (s k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {G L I : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype I]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] {d r : ℕ}
      (D : RationalFilteredNilmanifold L s d) (R : D.DegreeRankStructure r) {p ε : ℝ},
      0 ≤ p → R.ComplexityLE p → 0 < ε → 1 / ε ≤ Real.exp p →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
      ∀ (V : D.UnitVerticalObservable (R.realSubgroup s r) I p)
        (H : Finset G) (a u : G → D.RealGroup), H.Nonempty →
      (∀ h ∈ H, ∀ i, |(D.basis.baseChange ℝ).repr (a h).coord i| ≤ Real.exp ((p + 2) ^ k)) →
      (∀ h ∈ H, ∀ i, |(D.basis.baseChange ℝ).repr (u h).coord i| ≤ Real.exp ((p + 2) ^ k)) →
      (∀ h ∈ H, (D.basis.baseChange ℝ).equivFun (u h).coord ∈ realDenominatorGrid q) →
      ∃ Λ : Subgroup D.filtration.Group, Λ ≤ D.lattice ∧
        (Λ.subgroupOf D.lattice).Characteristic ∧ (Λ.subgroupOf D.lattice).Normal ∧
        (Λ.subgroupOf D.lattice).FiniteIndex ∧ (Λ.relIndex D.lattice : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ (m : ℕ) (hm : 0 < m)
          (hin : scaledIntegerGrid m ⊆ bchSubgroupCoordinates D.basis Λ)
          (hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid m),
          (R.withLattice Λ m hm hin hout).ComplexityLE ((p + C) ^ C) ∧
          ∃ H' : Finset G, H' ⊆ H ∧ H'.Nonempty ∧
            Real.exp (-((p + C) ^ C)) * H.card ≤ (H'.card : ℝ) ∧
            ∃ U : (D.withLattice Λ m hm hin hout).UnitVerticalObservable
                ((R.withLattice Λ m hm hin hout).realSubgroup s r) I ((p + C) ^ C),
              U.frequency = V.frequency ∧
              ∀ h ∈ H', ∀ i x, ‖V.observable i (QuotientGroup.mk (a h * x * u h)) -
                U.observable i (QuotientGroup.mk x)‖ ≤ (V.lipBound : ℝ) * ε := by
  obtain ⟨b, _, hselect⟩ := exists_native_frozen_parameter_fiber s k
  obtain ⟨c, _, hcover⟩ := exists_uniform_unit_frozen_cover s k
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((Polynomial.X + Polynomial.C b) ^ b + (Polynomial.X + Polynomial.C c) ^ c)
  refine ⟨C, hC, ?_⟩
  intro G L I _ _ _ _ _ _ _ d r D R p ε hp hR hε hεp q hq hqp V H a u hH ha hu hugrid
  have hsum : (p + b) ^ b + (p + c) ^ c ≤ (p + C) ^ C := by
    simpa [Polynomial.eval₂_pow] using hbudget p hp
  have hb : (p + b) ^ b ≤ (p + C) ^ C := by
    have : 0 ≤ (p + c) ^ c := by positivity
    linarith
  have hc : (p + c) ^ c ≤ (p + C) ^ C := by
    have : 0 ≤ (p + b) ^ b := by positivity
    linarith
  obtain ⟨H', hsub, hnonempty, hdense, a₀, u₀, ha₀, _, hu₀, hclose⟩ :=
    hselect D hp hR.1 hε hεp q hq hqp H a u hH ha hu hugrid
  obtain ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex, m, hm, hin, hout, hRank, hU⟩ :=
    hcover (I := I) D R p hp hR q hq hqp
  obtain ⟨U, hfreq, hval⟩ := hU V a₀ u₀ ha₀ hu₀
  refine ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex.trans (Real.exp_le_exp.mpr hc),
    m, hm, hin, hout, hRank.mono _ hc, H', hsub, hnonempty, ?_, U.mono hc, hfreq, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hb))
      (Nat.cast_nonneg _)).trans hdense
  · intro h hh i x
    let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
      (D.basis.baseChange ℝ)
    obtain ⟨hdist, hu⟩ := hclose h hh
    change ‖V.observable i (QuotientGroup.mk (a h * x * u h)) -
      U.observable i (QuotientGroup.mk x)‖ ≤ _
    rw [hval, hu]
    exact (D.frozen_observable_change_left (V.observable i) (V.lipschitz i) (a h) a₀ x u₀).trans
      (mul_le_mul_of_nonneg_left hdist V.lipBound.coe_nonneg)

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3

open RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff

theorem NativeCorrelationStructure.replacedRankResidual_norm_sub_le
    {s r N : ℕ} [NeZero N] {p : ℝ} {F : ZMod N → ℂ}
    (W : NativeCorrelationStructure s r N p F) (hF : ∀ x, ‖F x‖ ≤ 1)
    (h : ZMod N) (c c' : Fin W.family.outputDim → ZMod N → ℂ)
    (ij : Fin W.mixed.outputDim × Fin W.family.outputDim) (x : ZMod N) :
    ‖W.replacedRankResidual h c ij x - W.replacedRankResidual h c' ij x‖ ≤
      ‖c ij.2 x - c' ij.2 x‖ := by
  unfold NativeCorrelationStructure.replacedRankResidual
  rw [← mul_sub, ← star_sub, norm_mul, norm_mul, norm_star, norm_star]
  have hd := multiplicativeDerivative_norm_le_one F hF h x
  have hm := W.mixed.norm_eval ij.1 (fun j => (((correlationInput h x) j).val : ℤ))
  have hmul : ‖multiplicativeDerivative F h x‖ *
      ‖W.mixed.evalCyclic N ij.1 (correlationInput h x)‖ ≤ 1 := by
    exact (mul_le_mul hd hm (norm_nonneg _) (by norm_num)).trans_eq (one_mul 1)
  exact mul_le_of_le_one_left (norm_nonneg _) hmul

theorem exists_native_shared_frozen_correlations (s k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {r N : ℕ} [NeZero N] {p P : ℝ} {F : ZMod N → ℂ}
      (W : NativeCorrelationStructure s r N p F), (∀ x, ‖F x‖ ≤ 1) →
      0 ≤ P → p ≤ P → ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp P →
      ∀ (H : Finset (ZMod N)) (a u : ZMod N → W.family.model.RealGroup)
        (b : ZMod N → ZMod N → W.family.model.RealGroup), H.Nonempty →
      (∀ h ∈ H, ∀ i, |(W.family.model.basis.baseChange ℝ).repr (a h).coord i| ≤ Real.exp ((P + 2) ^ k)) →
      (∀ h ∈ H, ∀ i, |(W.family.model.basis.baseChange ℝ).repr (u h).coord i| ≤ Real.exp ((P + 2) ^ k)) →
      (∀ h ∈ H, (W.family.model.basis.baseChange ℝ).equivFun (u h).coord ∈ realDenominatorGrid q) →
      (∀ h ∈ H, Nonempty (NativeVectorCorrelation (s - 1) N P
        (W.replacedRankResidual h (fun i x => W.family.vertical.observable i
          (QuotientGroup.mk (a h * b h x * u h)))))) →
      ∃ Λ : Subgroup W.family.model.filtration.Group, Λ ≤ W.family.model.lattice ∧
        (Λ.subgroupOf W.family.model.lattice).Characteristic ∧
        (Λ.subgroupOf W.family.model.lattice).Normal ∧
        (Λ.subgroupOf W.family.model.lattice).FiniteIndex ∧
        (Λ.relIndex W.family.model.lattice : ℝ) ≤ Real.exp ((P + C) ^ C) ∧
        ∃ (m : ℕ) (hm : 0 < m)
          (hin : scaledIntegerGrid m ⊆ bchSubgroupCoordinates W.family.model.basis Λ)
          (hout : bchSubgroupCoordinates W.family.model.basis Λ ⊆ denominatorGrid m),
          (W.family.rank.withLattice Λ m hm hin hout).ComplexityLE ((P + C) ^ C) ∧
          ∃ H' : Finset (ZMod N), H' ⊆ H ∧ H'.Nonempty ∧
            Real.exp (-((P + C) ^ C)) * H.card ≤ (H'.card : ℝ) ∧
            ∃ U : (W.family.model.withLattice Λ m hm hin hout).UnitVerticalObservable
                ((W.family.rank.withLattice Λ m hm hin hout).realSubgroup s r)
                (Fin W.family.outputDim) ((P + C) ^ C),
              U.frequency = W.family.vertical.frequency ∧
              ∀ h ∈ H', Nonempty (NativeVectorCorrelation (s - 1) N ((P + C) ^ C)
                (W.replacedRankResidual h (fun i x => U.observable i (QuotientGroup.mk (b h x))))) := by
  obtain ⟨a₀, _, hshared⟩ := exists_shared_frozen_unit_observable s k
  let Q : Polynomial ℕ := 3 * Polynomial.X + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (Q + (Q + Polynomial.C a₀) ^ a₀ + 2)
  refine ⟨C, hC, ?_⟩
  intro r N _ p P F W hF hP hpP q hq hqP H a u b hH ha hu hugrid hcorr
  let T := 3 * P + 2
  let ε := Real.exp (-T)
  have hPT : P ≤ T := by dsimp only [T]; linarith
  have hpT : p ≤ T := hpP.trans hPT
  have hT : 0 ≤ T := hP.trans hPT
  have hε : 0 < ε := Real.exp_pos _
  have hεT : 1 / ε ≤ Real.exp T := by simp only [ε, one_div, ← Real.exp_neg, neg_neg, le_refl]
  have hsum : T + (T + a₀) ^ a₀ + 2 ≤ (P + C) ^ C := by
    simpa [Q, T, Polynomial.eval₂_pow] using hbudget P hP
  have hTC : (T + a₀) ^ a₀ ≤ (P + C) ^ C := by linarith
  have hPC : P + 1 ≤ (P + C) ^ C := by
    have : 0 ≤ (T + a₀) ^ a₀ := by positivity
    linarith
  have hbound : Real.exp ((P + 2) ^ k) ≤ Real.exp ((T + 2) ^ k) :=
    Real.exp_le_exp.mpr (pow_le_pow_left₀ (by linarith) (by linarith) k)
  obtain ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex, m, hm, hin, hout,
      hRank, H', hsub, hnonempty, hdense, U, hfreq, happ⟩ :=
    hshared W.family.model W.family.rank hT (W.family.complexity.mono _ hpT)
      hε hεT q hq (hqP.trans (Real.exp_le_exp.mpr hPT))
      (W.family.vertical.mono hpT) H a u hH
      (fun h hh i => (ha h hh i).trans hbound)
      (fun h hh i => (hu h hh i).trans hbound) hugrid
  refine ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex.trans (Real.exp_le_exp.mpr hTC),
    m, hm, hin, hout, hRank.mono _ hTC, H', hsub, hnonempty, ?_, U.mono hTC, hfreq, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hTC))
      (Nat.cast_nonneg _)).trans hdense
  · intro h hh
    have hprecision : (W.family.vertical.lipBound : ℝ) * ε ≤ Real.exp (-(2 * P)) / 2 := by
      calc
        _ ≤ Real.exp P * ε := mul_le_mul_of_nonneg_right
          (W.family.vertical.lip_bound.trans (Real.exp_le_exp.mpr hpP)) hε.le
        _ = Real.exp (-(2 * P) - 2) := by
          dsimp only [ε, T]
          rw [← Real.exp_add]
          congr 1
          ring
        _ ≤ Real.exp (-(2 * P) - 1) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ _ := exp_sub_one_le_half_exp _
    obtain ⟨V⟩ := hcorr h (hsub hh)
    obtain ⟨V'⟩ := V.exists_of_uniform_approx
      (W.replacedRankResidual h (fun i x => (U.mono hTC).observable i (QuotientGroup.mk (b h x))))
      (fun ij x => (W.replacedRankResidual_norm_sub_le hF h _ _ ij x).trans
        ((happ h hh ij.2 (b h x)).trans hprecision))
    exact ⟨V'.mono hPC⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FixedObservableMarkedFiberGlobalLift
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct NNReal

variable {L σ τ Ω : Type*} [LieRing L] [LieAlgebra ℚ L] {s d n : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (D : RationalFilteredNilmanifold L (s + 1) d)
  [TopologicalSpace (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1)))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1)))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1)))]
  [T2Space (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1)))]

theorem exists_fixedObservable_topInvariant_descent
    (Q : RationalFilteredNilmanifold (L ⧸ D.filtration.layerIdeal (s + 1)) s n)
    (hQF : Q.filtration = D.filtration.quotientTop)
    (hQL : Q.lattice = D.lattice.map
      (D.filtration.quotientStepHom (D.filtration.layerIdeal (s + 1)) le_rfl))
    {v : σ → ℕ} {w : τ → ℕ} (T : D.Niltest v)
    (localTests : Ω → D.Niltest w)
    (hcommon : ∀ a, (localTests a).observable = T.observable)
    (hunit : T.UnitIntervalValued)
    (hinv : ∀ z ∈ D.filtration.realification.subgroup (s + 1), ∀ x,
      T.observable (z • x) = T.observable x)
    (H : ℕ) (hH : 1 ≤ H)
    (he : ∀ i j, RationalHeightLE (Q.basis.repr
      (lieQuotientMap (D.filtration.layerIdeal (s + 1)) (D.basis j)) i) H)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants Q.basis i j k) H) :
    ∃ (S : Q.Niltest v) (quotientTests : Ω → Q.Niltest w),
      S.orbit = D.topQuotientOrbit Q hQF T.orbit ∧
      S.normBound = T.normBound ∧
      S.lipBound = rationalReconstructionLipschitzBound s d n H T.lipBound T.normBound ∧
      S.UnitIntervalValued ∧
      (∀ g : D.RealGroup, S.observable (QuotientGroup.mk
        (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := Q.filtration.lowerCentralSeries_eq_bot)
          (lieQuotientMap (D.filtration.layerIdeal (s + 1))) g)) =
        T.observable (QuotientGroup.mk g)) ∧
      (∀ x, S.eval x = T.eval x) ∧
      ∀ a, (quotientTests a).observable = S.observable ∧
        (quotientTests a).orbit = D.topQuotientOrbit Q hQF (localTests a).orbit ∧
        (quotientTests a).normBound = S.normBound ∧
        (quotientTests a).lipBound = S.lipBound ∧
        (quotientTests a).UnitIntervalValued ∧
        ∀ x, (quotientTests a).eval x = (localTests a).eval x := by
  have hcover : Q.lattice ≤ D.lattice.map
      (mapOfSteps (lieQuotientMap (D.filtration.layerIdeal (s + 1)))) := by
    rw [hQL]
    exact le_rfl
  obtain ⟨f, hf, hfLip, hfBound⟩ := exists_lipschitz_realification_reconstruction
    D.basis Q.basis (lieQuotientMap (D.filtration.layerIdeal (s + 1)))
    (lieQuotientMap_surjective _) D.lattice Q.lattice hcover
    D.grid Q.grid H D.grid_pos Q.grid_pos hH D.outer_grid Q.outer_grid he hc
    T.observable (fun k hk x => hinv k (by
      apply (realification_mkQ_eq_zero_iff
        (D.filtration.layerIdeal (s + 1)).toSubmodule k.coord).mp
      exact congrArg (fun z : Q.RealGroup => z.coord) (MonoidHom.mem_ker.mp hk))
      (QuotientGroup.mk x)) T.lipBound T.normBound T.lipschitz T.norm_le
  let S : Q.Niltest v := {
    orbit := D.topQuotientOrbit Q hQF T.orbit
    observable := f
    normBound := T.normBound
    lipBound := rationalReconstructionLipschitzBound s d n H T.lipBound T.normBound
    norm_le := hfBound
    lipschitz := by
      let : MetricSpace (Q.RealGroup ⧸ Q.lattice.map realificationHom) :=
        realificationQuotientMetricSpace Q.basis Q.lattice Q.grid Q.grid_pos Q.outer_grid
      exact hfLip.weaken (by simp only [Fintype.card_fin]; exact le_rfl)
  }
  have hsurj : Function.Surjective
      (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := Q.filtration.lowerCentralSeries_eq_bot)
        (lieQuotientMap (D.filtration.layerIdeal (s + 1)))) := by
    intro g
    obtain ⟨x, hx⟩ := LinearMap.lTensor_surjective ℝ
      (lieQuotientMap_surjective (D.filtration.layerIdeal (s + 1))) g.coord
    exact ⟨⟨x⟩, NilpotentLieBCHGroup.ext hx⟩
  have hSunit : S.UnitIntervalValued := by
    intro y
    induction y using Quotient.inductionOn with
    | h g =>
      obtain ⟨x, rfl⟩ := hsurj g
      change (f _).im = 0 ∧ 0 ≤ (f _).re ∧ (f _).re ≤ 1
      exact Eq.mpr (congrArg (fun z : ℂ => z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ 1)
        (hf x)) (hunit (QuotientGroup.mk x))
  refine ⟨S, fun a => S.withOrbit (D.topQuotientOrbit Q hQF (localTests a).orbit),
    rfl, rfl, rfl, hSunit, hf, ?_, ?_⟩
  · intro x
    exact (congrArg (fun z : Q.RealGroup => f (QuotientGroup.mk z))
      (D.topQuotientOrbit_eval Q hQF T.orbit x)).trans (hf _)
  · intro a
    refine ⟨rfl, rfl, rfl, rfl, hSunit, ?_⟩
    intro x
    change f (QuotientGroup.mk (Q.filtration.realification.polynomialOrbitEval w x
      (D.topQuotientOrbit Q hQF (localTests a).orbit))) = _
    rw [D.topQuotientOrbit_eval Q hQF (localTests a).orbit x, hf]
    exact (congrFun (hcommon a) _).symm

 theorem exists_fixedObservable_topInvariant_descent_budget (s : ℕ) :
     ∃ C : ℕ, 2 ≤ C ∧ ∀ {L σ τ Ω : Type*} [LieRing L] [LieAlgebra ℚ L]
       [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
       [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
       {d n : ℕ} (D : RationalFilteredNilmanifold L (s + 1) d)
       [TopologicalSpace (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1)))]
       [IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1)))]
       [ContinuousSMul ℝ (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1)))]
       [T2Space (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1)))]
       (Q : RationalFilteredNilmanifold (L ⧸ D.filtration.layerIdeal (s + 1)) s n)
       (hQF : Q.filtration = D.filtration.quotientTop)
       (_hQL : Q.lattice = D.lattice.map
         (D.filtration.quotientStepHom (D.filtration.layerIdeal (s + 1)) le_rfl))
       {v : σ → ℕ} {w : τ → ℕ} (T : D.Niltest v)
       (localTests : Ω → D.Niltest w),
       (∀ a, (localTests a).observable = T.observable) → T.UnitIntervalValued →
       ∀ p : ℝ, 0 ≤ p → T.ComplexityLE p → Q.GeometryComplexityLE p →
       (∀ i j, rationalLogHeight (Q.basis.repr
         (lieQuotientMap (D.filtration.layerIdeal (s + 1)) (D.basis j)) i) ≤ p) →
       (∀ z ∈ D.filtration.realification.subgroup (s + 1), ∀ x,
         T.observable (z • x) = T.observable x) →
       ∃ (S : Q.Niltest v) (quotientTests : Ω → Q.Niltest w),
         S.orbit = D.topQuotientOrbit Q hQF T.orbit ∧
         S.normBound = T.normBound ∧
         S.lipBound = rationalReconstructionLipschitzBound s d n ⌈Real.exp p⌉₊
           T.lipBound T.normBound ∧
         S.UnitIntervalValued ∧ S.ComplexityLE ((p + C) ^ C) ∧
         (∀ g : D.RealGroup, S.observable (QuotientGroup.mk
           (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
             (hM := Q.filtration.lowerCentralSeries_eq_bot)
             (lieQuotientMap (D.filtration.layerIdeal (s + 1))) g)) =
           T.observable (QuotientGroup.mk g)) ∧
         (∀ x, S.eval x = T.eval x) ∧
         ∀ a, (quotientTests a).observable = S.observable ∧
           (quotientTests a).orbit = D.topQuotientOrbit Q hQF (localTests a).orbit ∧
           (quotientTests a).normBound = S.normBound ∧
           (quotientTests a).lipBound = S.lipBound ∧
           (quotientTests a).UnitIntervalValued ∧
           (quotientTests a).ComplexityLE ((p + C) ^ C) ∧
           ∀ x, (quotientTests a).eval x = (localTests a).eval x := by
   obtain ⟨C, hC, hbudget⟩ := exists_topInvariant_reconstruction_budget s
   refine ⟨C, hC, ?_⟩
   intro L σ τ Ω _ _ _ _ _ _ d n D _ _ _ _ Q hQF hQL v w T localTests
     hcommon hunit p hp hT hQ he hinv
   obtain ⟨S, quotientTests, hSo, hSn, hSl, hSu, hrec, hSe, hfamily⟩ :=
     D.exists_fixedObservable_topInvariant_descent Q hQF hQL T localTests hcommon hunit
       hinv ⌈Real.exp p⌉₊ (one_le_ceil_exp p)
       (fun i j => rationalHeightLE_ceil_exp (he i j))
       (fun i j k => rationalHeightLE_ceil_exp (hQ.2.2.1 i j k))
   have hSc := hbudget D Q T S p hp hT hQ hSn hSl
   refine ⟨S, quotientTests, hSo, hSn, hSl, hSu, hSc, hrec, hSe, ?_⟩
   intro a
   obtain ⟨hobs, ho, hn, hl, hu, heval⟩ := hfamily a
   refine ⟨hobs, ho, hn, hl, hu, ?_, heval⟩
   change Q.GeometryComplexityLE _ ∧ _
   rw [hn, hl]
   exact hSc

 end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct NNReal

variable {L σ τ : Type*} [LieRing L] [LieAlgebra ℚ L] {s d n : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (D : RationalFilteredNilmanifold L (s + 1) d)
  [TopologicalSpace (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1)))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1)))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1)))]
  [T2Space (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1)))]

theorem exists_fixedObservable_topInvariant_global_lift
    (Q : RationalFilteredNilmanifold (L ⧸ D.filtration.layerIdeal (s + 1)) s n)
    (hQF : Q.filtration = D.filtration.quotientTop)
    {v : σ → ℕ} {w : τ → ℕ} (T : D.Niltest v) (S : Q.Niltest v)
    (hrec : ∀ g : D.RealGroup, S.observable (QuotientGroup.mk
      (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := Q.filtration.lowerCentralSeries_eq_bot)
        (lieQuotientMap (D.filtration.layerIdeal (s + 1))) g)) =
      T.observable (QuotientGroup.mk g))
    (ambient : Q.Niltest w) (hcommon : ambient.observable = S.observable)
    (hunit : T.UnitIntervalValued) :
    ∃ lifted : D.Niltest w,
      lifted.observable = T.observable ∧
      lifted.normBound = T.normBound ∧ lifted.lipBound = T.lipBound ∧
      lifted.UnitIntervalValued ∧
      D.topQuotientOrbit Q hQF lifted.orbit = ambient.orbit ∧
      (∀ p, lifted.ComplexityLE p ↔ T.ComplexityLE p) ∧
      ∀ x, lifted.eval x = ambient.eval x := by
  obtain ⟨g, hg⟩ := D.topQuotientOrbit_surjective Q hQF ambient.orbit
  refine ⟨T.withOrbit g, rfl, rfl, rfl, hunit, hg, fun _ => Iff.rfl, ?_⟩
  intro x
  have heval := D.topQuotientOrbit_eval Q hQF g x
  rw [hg] at heval
  calc
    (T.withOrbit g).eval x = S.observable (QuotientGroup.mk
        (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := Q.filtration.lowerCentralSeries_eq_bot)
          (lieQuotientMap (D.filtration.layerIdeal (s + 1)))
          (D.filtration.realification.polynomialOrbitEval w x g))) := (hrec _).symm
    _ = S.observable (QuotientGroup.mk
        (Q.filtration.realification.polynomialOrbitEval w x ambient.orbit)) :=
      congrArg (fun z : Q.RealGroup => S.observable (QuotientGroup.mk z)) heval.symm
    _ = ambient.eval x := (congrFun hcommon _).symm

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup NilpotentLieFiltration VectorPolynomial
open scoped TensorProduct NNReal

variable {L M σ τ : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d n : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L (s + 1) d)
    [TopologicalSpace (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1)))]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1)))]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1)))]
    [T2Space (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1)))]

theorem exists_fixedObservable_marked_fiber_global_lift
    (G : NilpotentLieFiltration M (s + 1))
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ G.layer j)
    (hsurj : ∀ j, ∀ y ∈ G.layer j, ∃ x ∈ D.filtration.layer j, φ x = y)
    (Q : RationalFilteredNilmanifold (L ⧸ D.filtration.layerIdeal (s + 1)) s n)
    (hQF : Q.filtration = D.filtration.quotientTop)
    {v : σ → ℕ} {w : τ → ℕ} (T : D.Niltest v) (S : Q.Niltest v)
    (hrec : ∀ g : D.RealGroup, S.observable (QuotientGroup.mk
      (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := Q.filtration.lowerCentralSeries_eq_bot)
        (lieQuotientMap (D.filtration.layerIdeal (s + 1))) g)) =
      T.observable (QuotientGroup.mk g))
    (ambient : Q.Niltest w) (hcommon : ambient.observable = S.observable)
    (hunit : T.UnitIntervalValued)
    (marked : G.realification.PolynomialOrbit w)
    (hcompat : map
      (realLieHomToRat (realificationLieHom
        (lieQuotientProjection (D.filtration.layerIdeal (s + 1))
          (G.layerIdeal (s + 1)) φ (hφ (s + 1))))).toLinearMap ambient.orbit.log =
      map (realLieHomToRat (realificationLieHom
        (lieQuotientMap (G.layerIdeal (s + 1))))).toLinearMap marked.log) :
    ∃ lifted : D.Niltest w,
      lifted.observable = T.observable ∧
      lifted.normBound = T.normBound ∧ lifted.lipBound = T.lipBound ∧
      lifted.UnitIntervalValued ∧
      D.topQuotientOrbit Q hQF lifted.orbit = ambient.orbit ∧
      map (realLieHomToRat (realificationLieHom φ)).toLinearMap lifted.orbit.log =
        marked.log ∧
      (∀ p, lifted.ComplexityLE p ↔ T.ComplexityLE p) ∧
      (∀ x, lifted.eval x = ambient.eval x) ∧
      ∀ z : τ → ℝ, realificationMap
        (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := G.lowerCentralSeries_eq_bot) φ
        (D.filtration.realification.polynomialOrbitRealEval w z lifted.orbit) =
          G.realification.polynomialOrbitRealEval w z marked := by
  obtain ⟨g, hg, hm, _, hmeval⟩ :=
    D.exists_prescribed_marked_topQuotientOrbit_lift G φ hφ Q hQF hsurj
      ambient.orbit marked hcompat
  refine ⟨T.withOrbit g, rfl, rfl, rfl, hunit, hg, hm, fun _ => Iff.rfl, ?_, hmeval⟩
  intro x
  have heval := D.topQuotientOrbit_eval Q hQF g x
  rw [hg] at heval
  calc
    (T.withOrbit g).eval x = S.observable (QuotientGroup.mk
        (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := Q.filtration.lowerCentralSeries_eq_bot)
          (lieQuotientMap (D.filtration.layerIdeal (s + 1)))
          (D.filtration.realification.polynomialOrbitEval w x g))) := (hrec _).symm
    _ = S.observable (QuotientGroup.mk
        (Q.filtration.realification.polynomialOrbitEval w x ambient.orbit)) :=
      congrArg (fun z : Q.RealGroup => S.observable (QuotientGroup.mk z)) heval.symm
    _ = ambient.eval x := (congrFun hcommon _).symm

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.FrozenComplexNiltest
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct NNReal

variable {L M σ : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
  {s d e : ℕ} (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M s e)
  (φ : L →ₗ⁅ℚ⁆ M) (a r : E.RealGroup)
  (h : ∀ γ ∈ D.realLattice,
    r⁻¹ * realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := E.filtration.lowerCentralSeries_eq_bot) φ γ * r ∈ E.realLattice)
  {w : σ → ℕ} (T : E.Niltest w) (g : D.filtration.realification.PolynomialOrbit w)
  (K : ℝ≥0)
  (hK : letI := D.metricSpace
    letI := E.metricSpace
    LipschitzWith K (frozenCosetMap D.realLattice E.realLattice
      (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := E.filtration.lowerCentralSeries_eq_bot) φ) a r h))

noncomputable def frozenComplexNiltest : D.Niltest w where
  orbit := g
  observable := T.observable ∘ frozenCosetMap D.realLattice E.realLattice
    (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := E.filtration.lowerCentralSeries_eq_bot) φ) a r h
  normBound := T.normBound
  lipBound := T.lipBound * K
  norm_le x := T.norm_le _
  lipschitz := by
    let := D.metricSpace
    let := E.metricSpace
    exact T.lipschitz.comp hK

theorem frozenComplexNiltest_eval (x : σ → ℤ) :
    (D.frozenComplexNiltest E φ a r h T g K hK).eval x =
      T.observable (QuotientGroup.mk
        (a * realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := E.filtration.lowerCentralSeries_eq_bot) φ
          (D.filtration.realification.polynomialOrbitEval w x g) * r)) := rfl

theorem frozenComplexNiltest_complexity {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hD : D.GeometryComplexityLE q) (hT : T.ComplexityLE p)
    (hbound : (K : ℝ) ≤ Real.exp q) :
    (D.frozenComplexNiltest E φ a r h T g K hK).ComplexityLE (p + q + 4) := by
  have hb := T.observable_budget hT
  have hnorm : (T.normBound : ℝ) ≤ Real.exp (p + q) :=
    (by linarith [T.lipBound.coe_nonneg] : (T.normBound : ℝ) ≤ Real.exp p).trans
      (Real.exp_le_exp.mpr (by linarith))
  have hlip : (T.lipBound : ℝ) * K ≤ Real.exp (p + q) := by
    rw [Real.exp_add]
    exact mul_le_mul (by linarith [T.normBound.coe_nonneg]) hbound K.coe_nonneg (Real.exp_pos _).le
  refine ⟨hD.mono D (by linarith), ?_⟩
  change Real.log (2 + (T.normBound : ℝ) + ((T.lipBound * K : ℝ≥0) : ℝ)) ≤ p + q + 4
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  calc
    _ ≤ 4 * Real.exp (p + q) := by
      simp only [NNReal.coe_mul]
      linarith [Real.one_le_exp (show 0 ≤ p + q by linarith)]
    _ ≤ Real.exp 4 * Real.exp (p + q) := mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (4 : ℝ)]) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem frozenComplexNiltest_top_invariant
    (hinv : ∀ z ∈ D.filtration.realification.subgroup s, ∀ x : D.RealGroup,
      T.observable (QuotientGroup.mk
        (a * realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := E.filtration.lowerCentralSeries_eq_bot) φ (z * x) * r)) =
      T.observable (QuotientGroup.mk
        (a * realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := E.filtration.lowerCentralSeries_eq_bot) φ x * r)))
    (z : D.RealGroup) (hz : z ∈ D.filtration.realification.subgroup s) (x : D.Space) :
    (D.frozenComplexNiltest E φ a r h T g K hK).observable (z • x) =
      (D.frozenComplexNiltest E φ a r h T g K hK).observable x := by
  induction x using Quotient.inductionOn with
  | h x => exact hinv z hz x

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.UniformFrozenDescent
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (b : Basis (Fin d) ℚ L) (w : Fin d → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ w i}))

noncomputable def topQuotientModel (Γ : Subgroup F.Group) (N : ℕ) (hN : 0 < N)
    (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates b Γ)
    (hout : bchSubgroupCoordinates b Γ ⊆ denominatorGrid N) :
    RationalFilteredNilmanifold (L ⧸ F.layerIdeal (s + 1)) s
      (Fintype.card {i : Fin d // ¬ s + 1 ≤ w i}) :=
  F.coordinateQuotientModel b w hlayers (F.layerIdeal (s + 1)) le_rfl
    {i | s + 1 ≤ w i} (hlayers (s + 1)) Γ N hN hin hout

theorem topQuotientModel_geometry (Γ : Subgroup F.Group) (N : ℕ) (hN : 0 < N)
    (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates b Γ)
    (hout : bchSubgroupCoordinates b Γ ⊆ denominatorGrid N)
    {p : ℝ} (hp : 0 ≤ p)
    (hgeom : (F.ofAdaptedBasis b w hlayers Γ N hN hin hout).GeometryComplexityLE p) :
    (F.topQuotientModel b w hlayers Γ N hN hin hout).GeometryComplexityLE p := by
  apply F.coordinateQuotientModel_geometry b w hlayers (F.layerIdeal (s + 1)) le_rfl
    {i | s + 1 ≤ w i} (hlayers (s + 1)) Γ N hN hin hout hp
  · simpa only [Fintype.card_fin] using hgeom.1
  · exact hgeom.2.1
  · exact hgeom.2.2.1

@[simp] theorem topQuotientModel_filtration (Γ : Subgroup F.Group) (N : ℕ) (hN : 0 < N)
    (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates b Γ)
    (hout : bchSubgroupCoordinates b Γ ⊆ denominatorGrid N) :
    (F.topQuotientModel b w hlayers Γ N hN hin hout).filtration = F.quotientTop := rfl

@[simp] theorem topQuotientModel_lattice (Γ : Subgroup F.Group) (N : ℕ) (hN : 0 < N)
    (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates b Γ)
    (hout : bchSubgroupCoordinates b Γ ⊆ denominatorGrid N) :
    (F.topQuotientModel b w hlayers Γ N hN hin hout).lattice =
      Γ.map (F.quotientStepHom (F.layerIdeal (s + 1)) le_rfl) := rfl

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

theorem quotientFinBasis_repr_mk {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι]
    (b : Basis ι ℚ L) (I : LieIdeal ℚ L) (S : Set ι) [DecidablePred (· ∈ S)]
    (hspan : I.toSubmodule = Submodule.span ℚ (b '' S))
    (x : L) (k : Fin (Fintype.card {i // i ∉ S})) :
    (quotientFinBasis b I S hspan).repr (lieQuotientMap I x) k =
      b.repr x ((Fintype.equivFin {i // i ∉ S}).symm k) := by
  rw [quotientFinBasis, Basis.repr_reindex_apply]
  exact supportedQuotientBasis_repr_mk b I.toSubmodule S hspan x _

end Erdos3.NilpotentLieFiltration

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieFiltration

theorem exists_controlled_top_quotient {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s d : ℕ} (D : RationalFilteredNilmanifold L (s + 1) d)
    {p : ℝ} (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p) :
    ∃ n : ℕ, n ≤ d ∧
      ∃ Q : RationalFilteredNilmanifold (L ⧸ D.filtration.layerIdeal (s + 1)) s n,
        Q.filtration = D.filtration.quotientTop ∧
        Q.lattice = D.lattice.map
          (D.filtration.quotientStepHom (D.filtration.layerIdeal (s + 1)) le_rfl) ∧
        Q.GeometryComplexityLE ((p + 3) ^ 11) ∧
        (∀ i k, rationalLogHeight (Q.basis.repr
          (lieQuotientMap (D.filtration.layerIdeal (s + 1)) (D.basis i)) k) ≤ (p + 3) ^ 5) ∧
        ∃ w : Fin n → ℕ, ∀ j, Q.filtration.layer j = Submodule.span ℚ (Q.basis '' {i | j ≤ w i}) := by
  classical
  obtain ⟨b, w, N, _, _, hF, _, hinverse, hbracket, hN, hNp, hin, hout⟩ :=
    D.exists_controlled_adapted_basis hp hD
  let Q := D.filtration.topQuotientModel b w hF D.lattice N hN hin hout
  have hdim : finrank ℚ L = d := by simpa only [Fintype.card_fin] using finrank_eq_card_basis D.basis
  have hn : Fintype.card {i : Fin (finrank ℚ L) // ¬ s + 1 ≤ w i} ≤ d := by
    simpa only [Fintype.card_fin, hdim] using
      Fintype.card_subtype_le (fun i : Fin (finrank ℚ L) => ¬ s + 1 ≤ w i)
  have hp1 : 0 ≤ p + 1 := by linarith
  have hpPow : p + 1 ≤ (p + 3) ^ 11 := by
    simpa only [show p + 1 + 2 = p + 3 by ring] using
      (le_power_budget hp1 (by decide : 1 ≤ 11))
  have hpr : p ≤ (p + 3) ^ 11 := (by linarith : p ≤ p + 1).trans hpPow
  have hbase : 1 ≤ p + 3 := by linarith
  have h9 : (p + 3) ^ 9 ≤ (p + 3) ^ 11 := pow_le_pow_right₀ hbase (by decide)
  have hgeom : Q.GeometryComplexityLE ((p + 3) ^ 11) := by
    apply D.filtration.topQuotientModel_geometry b w hF D.lattice N hN hin hout (by positivity)
    apply D.filtration.ofAdaptedBasis_geometry b w hF D.lattice N hN hin hout (by positivity)
    · exact (by simpa only [hdim] using hD.1 : (finrank ℚ L : ℝ) ≤ p).trans hpr
    · exact hNp.trans (Real.exp_le_exp.mpr h9)
    · exact hbracket
  refine ⟨_, hn, Q, rfl, rfl, hgeom, ?_, quotientFinWeight w {i | s + 1 ≤ w i}, ?_⟩
  · intro i k
    have hspan : (D.filtration.layerIdeal (s + 1)).toSubmodule =
        Submodule.span ℚ (b '' {i | s + 1 ≤ w i}) := hF (s + 1)
    have hcoord := quotientFinBasis_repr_mk b (D.filtration.layerIdeal (s + 1))
      {i | s + 1 ≤ w i} hspan (D.basis i) k
    exact (congrArg rationalLogHeight hcoord).le.trans (hinverse i _)
  · intro j
    exact D.filtration.quotientFinBasis_layers b w hF (D.filtration.layerIdeal (s + 1)) le_rfl
      {i | s + 1 ≤ w i} (hF (s + 1)) j

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieFiltration

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L (s + 1) d)

theorem exists_controlled_reduced_square_geometry {p : ℝ}
    (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p) :
    ∃ (b : Basis (Fin (finrank ℚ L)) ℚ L) (w : Fin (finrank ℚ L) → ℕ)
      (hlayers : ∀ j, D.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ w i}))
      (N : ℕ) (hN : 0 < N)
      (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates
        (D.filtration.squareFinBasis b w (hlayers 2)) (D.filtration.squareLattice D.lattice))
      (hout : bchSubgroupCoordinates (D.filtration.squareFinBasis b w (hlayers 2))
        (D.filtration.squareLattice D.lattice) ⊆ denominatorGrid N),
      (∀ i j, rationalLogHeight (D.basis.repr (b i) j) ≤ p + 1) ∧
      (D.filtration.squareFiltration.ofAdaptedBasis
        (D.filtration.squareFinBasis b w (hlayers 2)) (squareFinWeight w)
        (D.filtration.squareFinBasis_layers b w hlayers)
        (D.filtration.squareLattice D.lattice) N hN hin hout).GeometryComplexityLE
          (squareGeometryBudget p) ∧
      (D.filtration.squareFiltration.topQuotientModel
        (D.filtration.squareFinBasis b w (hlayers 2)) (squareFinWeight w)
        (D.filtration.squareFinBasis_layers b w hlayers)
        (D.filtration.squareLattice D.lattice) N hN hin hout).GeometryComplexityLE
          (squareGeometryBudget p) := by
  obtain ⟨b, w, hlayers, N, hN, hin, hout, hb, hgeom⟩ :=
    D.exists_controlled_square_geometry hp hD
  exact ⟨b, w, hlayers, N, hN, hin, hout, hb, hgeom,
    D.filtration.squareFiltration.topQuotientModel_geometry _ _ _ _ _ _ _ _
      (squareGeometryBudget_nonneg hp) hgeom⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieFiltration

theorem exists_controlled_top_subspace_quotient
    {L κ : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    (D : RationalFilteredNilmanifold L s d) (hs : 1 ≤ s)
    (K : Submodule ℚ L) (hK : K ≤ D.filtration.layer s)
    (vK : κ → K) (hspanK : Submodule.span ℚ (Set.range vK) = ⊤)
    {p : ℝ} (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p)
    (hvK : ∀ j i, rationalLogHeight (D.basis.repr (vK j : L) i) ≤ p) :
    let I := D.filtration.topSubspaceIdeal K hK
    let hI : D.filtration.layer (s + 1) ≤ I.toSubmodule := by rw [D.filtration.terminal]; exact bot_le
    ∃ n : ℕ, n ≤ d ∧ ∃ Q : RationalFilteredNilmanifold (L ⧸ I) s n,
      Q.filtration = D.filtration.quotientLie I hI ∧
      Q.lattice = D.lattice.map (D.filtration.quotientStepHom I hI) ∧
      Q.GeometryComplexityLE ((p + 3) ^ 11) ∧
      ∀ i j, rationalLogHeight (Q.basis.repr (lieQuotientMap I (D.basis i)) j) ≤ (p + 3) ^ 5 := by
  classical
  intro I hI
  let H := ⌈Real.exp p⌉₊
  have hH : 1 ≤ H := one_le_ceil_exp p
  have hHp : (H : ℝ) ≤ Real.exp (p + 1) := ceil_exp_le_exp_add_one hp
  obtain ⟨b, w, S, hw, hcentral, hb, hlayers, hKS⟩ :=
    D.filtration.exists_bounded_adapted_basis_with_top_subspace hs D.basis
      (fun i => D.layerBasis i) (fun i => (D.layerBasis i).span_eq) K hK vK hspanK
      (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.2 i j k))
      (fun j i => rationalHeightLE_ceil_exp (hvK j i))
  have hdim : finrank ℚ L = d := by simpa only [Fintype.card_fin] using finrank_eq_card_basis D.basis
  have hd : (Fintype.card (Fin d) : ℝ) ≤ p + 1 := by
    simpa only [Fintype.card_fin] using hD.1.trans (show p ≤ p + 1 by linarith)
  have hr : (Fintype.card (Fin (finrank ℚ L)) : ℝ) ≤ p + 1 := by simpa only [hdim] using hd
  obtain ⟨N, hN, hNp, hin, hout⟩ := exists_basis_change_grid_exp_bound D.basis b D.lattice
    hH D.grid_pos hb D.inner_grid D.outer_grid (by linarith : 0 ≤ p + 1) hd hr hHp
    (hD.2.1.trans (Real.exp_le_exp.mpr (by linarith)))
  have hbinv := inverse_basis_entries_height D.basis b hH hb
  have hc := basis_change_structure_height D.basis b hH hb
    (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k))
  have hcb := rationalLieStructureHeight_inverse_budget (Fintype.card (Fin d))
    (Fintype.card (Fin (finrank ℚ L))) H (by linarith : 0 ≤ p + 1) hd hr hHp
  have hsolve := rationalSolveHeight_le_budget (Fintype.card (Fin (finrank ℚ L))) H
    (by linarith : 0 ≤ p + 1) hr hHp
  have hspanI : I.toSubmodule = Submodule.span ℚ (b '' S) := hKS
  let Q := D.filtration.coordinateQuotientModel b w hlayers I hI S hspanI D.lattice N hN hin hout
  have hbig : p + 1 ≤ (p + 3) ^ 11 := by
    simpa only [show p + 1 + 2 = p + 3 by ring] using
      le_power_budget (by linarith : 0 ≤ p + 1) (by decide : 1 ≤ 11)
  have hgeometry : Q.GeometryComplexityLE ((p + 3) ^ 11) := by
    apply D.filtration.coordinateQuotientModel_geometry b w hlayers I hI S hspanI
      D.lattice N hN hin hout (by positivity) (hr.trans hbig)
    · apply hNp.trans (Real.exp_le_exp.mpr ?_)
      rw [show p + 1 + 2 = p + 3 by ring]
      exact pow_le_pow_right₀ (by linarith : 1 ≤ p + 3) (by decide : 9 ≤ 11)
    · intro i j k
      apply rationalLogHeight_le_of_height (hc i j k)
      simpa only [show p + 1 + 2 = p + 3 by ring] using hcb
  refine ⟨_, ?_, Q, rfl, rfl, hgeometry, ?_⟩
  · simpa only [Fintype.card_fin, hdim] using Fintype.card_subtype_le (fun i => i ∉ S)
  · intro i j
    have hcoord := quotientFinBasis_repr_mk b I S hspanI (D.basis i) j
    change rationalLogHeight ((quotientFinBasis b I S hspanI).repr (lieQuotientMap I (D.basis i)) j) ≤ _
    rw [hcoord]
    apply rationalLogHeight_le_of_height (hbinv i _)
    simpa only [show p + 1 + 2 = p + 3 by ring] using hsolve

end Erdos3.RationalFilteredNilmanifold

end

section

universe u v

namespace Erdos3.RationalFilteredNilmanifold

open Module
open scoped TensorProduct

theorem exists_topQuotientOtherTarget :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι : Type v} [Fintype ι] {H : Type u} {L : ι → Type u}
      [LieRing H] [LieAlgebra ℚ H] [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
      {s d : ℕ} {e : ι → ℕ} (D : RationalFilteredNilmanifold H (s + 1) d)
      (E : ∀ i, RationalFilteredNilmanifold (L i) (s + 1) (e i))
      (ψ : ∀ i, H →ₗ⁅ℚ⁆ L i) {p : ℝ},
      0 ≤ p → D.GeometryComplexityLE p → (Fintype.card ι : ℝ) ≤ p →
      (∀ i, (E i).GeometryComplexityLE p) →
      (∀ a i j, rationalLogHeight ((E a).basis.repr (ψ a (D.basis j)) i) ≤ p) →
      ∃ n : ℕ, n ≤ d ∧
        ∃ Q : RationalFilteredNilmanifold (H ⧸ D.filtration.layerIdeal (s + 1)) s n,
          Q.filtration = D.filtration.quotientTop ∧
          Q.lattice = D.lattice.map
            (D.filtration.quotientStepHom (D.filtration.layerIdeal (s + 1)) le_rfl) ∧
          Q.GeometryComplexityLE ((p + C) ^ C) ∧
          (optionProduct (Q.raiseStep (Nat.le_succ s)) E).GeometryComplexityLE ((p + C) ^ C) ∧
          ∀ i j, rationalLogHeight ((optionProduct (Q.raiseStep (Nat.le_succ s)) E).basis.repr
            (optionProductMap (lieQuotientMap (D.filtration.layerIdeal (s + 1))) ψ (D.basis j)) i) ≤
              (p + C) ^ C := by
  let X : Polynomial ℕ := Polynomial.X
  let R := (X + 3) ^ 11
  let P := R + (R + 3) ^ 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro ι _ H L _ _ _ _ s d e D E ψ p hp hD hι hE hψ
  obtain ⟨n, hn, Q, hQF, hQL, hQ, hproj, _⟩ := D.exists_controlled_top_quotient hp hD
  let t := (p + 3) ^ 11
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hpt : p ≤ t := by
    apply (show p ≤ p + 3 by linarith).trans
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ p + 3) (show 1 ≤ 11 by omega)
  have h5 : (p + 3) ^ 5 ≤ t := pow_le_pow_right₀ (by linarith) (by omega)
  have hsum : t + (t + 3) ^ 2 ≤ (p + C) ^ C := by
    simpa [P, R, X, t, Polynomial.eval₂_pow] using hbudget p hp
  have htC : t ≤ (p + C) ^ C := (le_add_of_nonneg_right (sq_nonneg _)).trans hsum
  have htargetC : (t + 3) ^ 2 ≤ (p + C) ^ C := (le_add_of_nonneg_left ht).trans hsum
  have hgeom := optionProduct_geometry (Q.raiseStep (Nat.le_succ s)) E ht (hι.trans hpt)
    (Q.raiseStep_geometry (Nat.le_succ s) hQ) (fun i => (hE i).mono (E i) hpt)
  refine ⟨n, hn, Q, hQF, hQL, hQ.mono Q htC, hgeom.mono _ htargetC, ?_⟩
  intro i j
  apply (optionProductMap_logHeight (Q.raiseStep (Nat.le_succ s)) E D.basis
    (lieQuotientMap (D.filtration.layerIdeal (s + 1))) ψ
    (fun i j => (hproj j i).trans h5) (fun a i j => (hψ a i j).trans hpt) i j).trans htC

theorem topQuotientOtherMap_real_kernel {ι : Type v} [Fintype ι]
    {H : Type u} {L : ι → Type u} [LieRing H] [LieAlgebra ℚ H]
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s d n : ℕ} {e : ι → ℕ}
    (D : RationalFilteredNilmanifold H (s + 1) d)
    (Q : RationalFilteredNilmanifold (H ⧸ D.filtration.layerIdeal (s + 1)) s n)
    (E : ∀ i, RationalFilteredNilmanifold (L i) (s + 1) (e i))
    (ψ : ∀ i, H →ₗ⁅ℚ⁆ L i) (x : ℝ ⊗[ℚ] H) :
    realificationLieHom (optionProductMap (lieQuotientMap (D.filtration.layerIdeal (s + 1))) ψ) x = 0 ↔
      x ∈ D.filtration.realification.layer (s + 1) ∧ ∀ i, realificationLieHom (ψ i) x = 0 := by
  rw [optionProductMap_real_kernel (Q.raiseStep (Nat.le_succ s)) E]
  exact and_congr (realification_mkQ_eq_zero_iff (D.filtration.layerIdeal (s + 1)).toSubmodule x) Iff.rfl

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold
open NilpotentLieBCHGroup
open scoped TensorProduct NNReal

theorem exists_constructed_fixedObservable_topInvariant_descent (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L σ τ Ω : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L (s + 1) d)
      {v : σ → ℕ} {w : τ → ℕ} (T : D.Niltest v)
      (localTests : Ω → D.Niltest w),
      (∀ a, (localTests a).observable = T.observable) → T.UnitIntervalValued →
      ∀ p : ℝ, 0 ≤ p → T.ComplexityLE p →
      (∀ z ∈ D.filtration.realification.subgroup (s + 1), ∀ x,
        T.observable (z • x) = T.observable x) →
      ∃ n : ℕ, n ≤ d ∧
        ∃ Q : RationalFilteredNilmanifold (L ⧸ D.filtration.layerIdeal (s + 1)) s n,
        ∃ hQF : Q.filtration = D.filtration.quotientTop,
          Q.lattice = D.lattice.map
            (D.filtration.quotientStepHom (D.filtration.layerIdeal (s + 1)) le_rfl) ∧
          letI := moduleTopology ℝ (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1)))
          letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1))) :=
            IsModuleTopology.isTopologicalAddGroup ℝ _
          letI : T2Space (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1))) :=
            realification_moduleTopology_t2 Q.basis
          ∃ (S : Q.Niltest v) (quotientTests : Ω → Q.Niltest w),
            S.orbit = D.topQuotientOrbit Q hQF T.orbit ∧
            S.normBound = T.normBound ∧
            S.lipBound = rationalReconstructionLipschitzBound s d n
              ⌈Real.exp ((p + 3) ^ 11)⌉₊ T.lipBound T.normBound ∧
            S.UnitIntervalValued ∧ S.ComplexityLE ((p + C) ^ C) ∧
            (∀ g : D.RealGroup, S.observable (QuotientGroup.mk
              (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
                (hM := Q.filtration.lowerCentralSeries_eq_bot)
                (lieQuotientMap (D.filtration.layerIdeal (s + 1))) g)) =
              T.observable (QuotientGroup.mk g)) ∧
            (∀ x, S.eval x = T.eval x) ∧
            ∀ a, (quotientTests a).observable = S.observable ∧
              (quotientTests a).orbit = D.topQuotientOrbit Q hQF (localTests a).orbit ∧
              (quotientTests a).normBound = S.normBound ∧
              (quotientTests a).lipBound = S.lipBound ∧
              (quotientTests a).UnitIntervalValued ∧
              (quotientTests a).ComplexityLE ((p + C) ^ C) ∧
              ∀ x, (quotientTests a).eval x = (localTests a).eval x := by
  obtain ⟨a, _, hdescent⟩ := exists_fixedObservable_topInvariant_descent_budget s
  let X : Polynomial ℕ := Polynomial.X
  let R := (X + 3) ^ 11
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((R + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro L σ τ Ω _ _ _ _ _ _ d D v w T localTests hcommon hunit p hp hT hinv
  let q := (p + 3) ^ 11
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hpq : p ≤ q := by
    apply (show p ≤ p + 3 by linarith).trans
    simpa only [pow_one] using pow_le_pow_right₀
      (by linarith : (1 : ℝ) ≤ p + 3) (by decide : 1 ≤ 11)
  obtain ⟨n, hn, Q, hQF, hQL, hQ, he, _⟩ := D.exists_controlled_top_quotient hp hT.1
  have heq : ∀ i j, rationalLogHeight (Q.basis.repr
      (lieQuotientMap (D.filtration.layerIdeal (s + 1)) (D.basis j)) i) ≤ q := by
    intro i j
    exact (he j i).trans (pow_le_pow_right₀
      (by linarith : (1 : ℝ) ≤ p + 3) (by decide : 5 ≤ 11))
  let _ := moduleTopology ℝ (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1)))
  let _ : IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1))) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let _ : T2Space (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1))) :=
    realification_moduleTopology_t2 Q.basis
  obtain ⟨S, quotientTests, hSo, hSn, hSl, hSu, hSc, hrec, hSe, hfamily⟩ :=
    hdescent D Q hQF hQL T localTests hcommon hunit q hq (hT.mono hpq) hQ heq hinv
  have hfinal : (q + a) ^ a ≤ (p + C) ^ C := by
    simpa [X, R, q, Polynomial.eval₂_pow] using hbudget p hp
  refine ⟨n, hn, Q, hQF, hQL, S, quotientTests, hSo, hSn, hSl, hSu,
    hSc.mono hfinal, hrec, hSe, ?_⟩
  intro k
  obtain ⟨hobs, ho, hnorm, hlip, hu, hc, heval⟩ := hfamily k
  exact ⟨hobs, ho, hnorm, hlip, hu, hc.mono hfinal, heval⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct NNReal

theorem exists_uniform_frozen_descent (s k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M σ : Type*} [LieRing L] [LieAlgebra ℚ L]
      [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
      {d e : ℕ} (D : RationalFilteredNilmanifold L (s + 1) d)
      (E : RationalFilteredNilmanifold M (s + 1) e) (φ : L →ₗ⁅ℚ⁆ M)
      {w : σ → ℕ} (T : E.Niltest w)
      (g : D.filtration.realification.PolynomialOrbit w) {p : ℝ},
      0 ≤ p → D.GeometryComplexityLE p → T.ComplexityLE p →
      (∀ i j, rationalLogHeight (E.basis.repr (φ (D.basis j)) i) ≤ p) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
      ∃ Λ : Subgroup D.filtration.Group, Λ ≤ D.lattice ∧
        (Λ.subgroupOf D.lattice).Characteristic ∧ (Λ.subgroupOf D.lattice).Normal ∧
        (Λ.subgroupOf D.lattice).FiniteIndex ∧
        (Λ.relIndex D.lattice : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ n : ℕ, n ≤ d ∧
          ∃ Q : RationalFilteredNilmanifold (L ⧸ D.filtration.layerIdeal (s + 1)) s n,
            ∃ hQF : Q.filtration = D.filtration.quotientTop,
              Q.lattice = Λ.map
                (D.filtration.quotientStepHom (D.filtration.layerIdeal (s + 1)) le_rfl) ∧
              Q.GeometryComplexityLE ((p + C) ^ C) ∧
              (letI := moduleTopology ℝ (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1)))
               letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1))) :=
                 IsModuleTopology.isTopologicalAddGroup ℝ _
               letI := realification_moduleTopology_t2 Q.basis
               ∀ a r : E.RealGroup,
                 (∀ i, |(E.basis.baseChange ℝ).repr a.coord i| ≤ Real.exp ((p + 2) ^ k)) →
                 (E.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid q →
                 (∀ z ∈ D.filtration.realification.subgroup (s + 1), ∀ x : D.RealGroup,
                   T.observable (QuotientGroup.mk
                     (a * realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
                       (hM := E.filtration.lowerCentralSeries_eq_bot) φ (z * x) * r)) =
                   T.observable (QuotientGroup.mk
                     (a * realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
                       (hM := E.filtration.lowerCentralSeries_eq_bot) φ x * r))) →
                 ∃ S : Q.Niltest w, S.orbit = D.topQuotientOrbit Q hQF g ∧
                   S.normBound = T.normBound ∧ S.ComplexityLE ((p + C) ^ C) ∧
                   ∀ x : σ → ℤ, S.eval x = T.observable (QuotientGroup.mk
                     (a * realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
                       (hM := E.filtration.lowerCentralSeries_eq_bot) φ
                       (D.filtration.realification.polynomialOrbitEval w x g) * r))) := by
  obtain ⟨A, _, hmaps⟩ := exists_uniform_frozen_map (s + 1) k
  obtain ⟨B, _, hdesc⟩ := exists_topInvariant_niltest_budget s
  let X : Polynomial ℕ := Polynomial.X
  let U := (X + Polynomial.C A) ^ A
  let P := X + U + 4
  let R := P + (P + 3) ^ 11 + 4
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (R + (R + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro L M σ _ _ _ _ _ _ _ _ _ _ _ _ d e D E φ w T g p hp hD hT hφ q hq hqp
  obtain ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex, N, hN, hin, hout, hF, hmap⟩ :=
    hmaps D E φ p hp hD hT.1 hφ q hq hqp
  let F := D.withLattice Λ N hN hin hout
  let u := (p + A) ^ A
  let t := p + u + 4
  let r := t + (t + 3) ^ 11 + 4
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hut : u ≤ t := by dsimp [t]; linarith
  have htr : t ≤ r := by dsimp [r]; linarith [pow_nonneg (by linarith : 0 ≤ t + 3) 11]
  have hr : 0 ≤ r := ht.trans htr
  have hQr : (t + 3) ^ 11 ≤ r := by dsimp [r]; linarith
  have hsum : r + (r + B) ^ B ≤ (p + C) ^ C := by
    simpa [R, P, U, X, r, t, u, Polynomial.eval₂_pow] using hbudget p hp
  have hrC : r ≤ (p + C) ^ C := (le_add_of_nonneg_right (by positivity)).trans hsum
  have hcost : (r + B) ^ B ≤ (p + C) ^ C := (le_add_of_nonneg_left hr).trans hsum
  obtain ⟨n, hn, Q, hQF, hQL, hQ, hproj, _⟩ :=
    F.exists_controlled_top_quotient ht (hF.mono F hut)
  refine ⟨Λ, hΛ, hchar, hnormal, hfinite,
    hindex.trans (Real.exp_le_exp.mpr ((hut.trans htr).trans hrC)),
    n, hn, Q, hQF, hQL, hQ.mono Q (hQr.trans hrC), ?_⟩
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1)))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1))) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let : TopologicalSpace (ℝ ⊗[ℚ] (L ⧸ F.filtration.layerIdeal (s + 1))) :=
    moduleTopology ℝ _
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ F.filtration.layerIdeal (s + 1))) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 Q.basis
  intro a b ha hb hinvariant
  obtain ⟨hconj, K, hK, hKlip⟩ := hmap a b ha hb
  let T' := F.frozenComplexNiltest E φ a b hconj T g K hKlip
  have hT' : T'.ComplexityLE t :=
    F.frozenComplexNiltest_complexity E φ a b hconj T g K hKlip hp hu hF hT hK
  have h5 : (t + 3) ^ 5 ≤ (t + 3) ^ 11 := pow_le_pow_right₀ (by linarith) (by decide)
  obtain ⟨S, hSo, hSn, hSc, hSe⟩ := hdesc F Q hQF hQL T' r hr (hT'.mono htr)
    (hQ.mono Q hQr) (fun i j => (hproj j i).trans (h5.trans hQr))
    (F.frozenComplexNiltest_top_invariant E φ a b hconj T g K hKlip hinvariant)
  refine ⟨S, hSo, hSn, hSc.mono hcost, ?_⟩
  intro x
  exact (hSe x).trans (F.frozenComplexNiltest_eval E φ a b hconj T g K hKlip x)

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.TopInvariantIntegerExpansion
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct

theorem exists_topInvariant_integer_expansion (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type} {σ : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L (s + 1) d) {w : σ → ℕ}
      (T : D.Niltest w) {p : ℝ}, 0 ≤ p → T.ComplexityLE p →
      (∀ z ∈ D.filtration.realification.subgroup (s + 1), ∀ x,
        T.observable (z • x) = T.observable x) →
      Nonempty (NativeIntegerExpansion w s ((p + C) ^ C) T.eval) := by
  obtain ⟨a, _, hdescent⟩ := exists_topInvariant_niltest_budget s
  let X : Polynomial ℕ := Polynomial.X
  let R := (X + 3) ^ 11
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((R + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro L σ _ _ _ _ _ _ d D w T p hp hT hinv
  let q := (p + 3) ^ 11
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := by
    apply (show p ≤ p + 3 by linarith).trans
    simpa only [pow_one] using pow_le_pow_right₀
      (by linarith : (1 : ℝ) ≤ p + 3) (by decide : 1 ≤ 11)
  obtain ⟨n, _, Q, hQF, hQL, hQ, he, _⟩ := D.exists_controlled_top_quotient hp hT.1
  have heq : ∀ i j, rationalLogHeight (Q.basis.repr
      (lieQuotientMap (D.filtration.layerIdeal (s + 1)) (D.basis j)) i) ≤ q := by
    intro i j
    apply (he j i).trans
    exact pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ p + 3) (by decide : 5 ≤ 11)
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1)))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1))) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1))) :=
    realification_moduleTopology_t2 Q.basis
  obtain ⟨S, _, _, hS, hSe⟩ := hdescent D Q hQF hQL T q hq (hT.mono hpq) hQ heq hinv
  have hfinal : (q + a) ^ a ≤ (p + C) ^ C := by
    simpa [X, R, q, Polynomial.eval₂_pow] using hbudget p hp
  exact ⟨NativeIntegerExpansion.ofTest S (hS.mono hfinal) (fun x => (hSe x).symm)⟩

noncomputable def topInvariantIntegerExponent (s : ℕ) : ℕ :=
  (exists_topInvariant_integer_expansion.{0} s).choose

theorem topInvariant_integer_expansion {L σ : Type} [LieRing L] [LieAlgebra ℚ L]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {s d : ℕ} (D : RationalFilteredNilmanifold L (s + 1) d) {w : σ → ℕ}
    (T : D.Niltest w) {p : ℝ} (hp : 0 ≤ p) (hT : T.ComplexityLE p)
    (hinv : ∀ z ∈ D.filtration.realification.subgroup (s + 1), ∀ x,
      T.observable (z • x) = T.observable x) :
    Nonempty (NativeIntegerExpansion w s
      ((p + topInvariantIntegerExponent s) ^ topInvariantIntegerExponent s) T.eval) :=
  (exists_topInvariant_integer_expansion s).choose_spec.2 D T hp hT hinv

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.ComparisonEquivalenceBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

noncomputable def normalizedSquareProjectionBudget (p : ℝ) : ℝ :=
  (squareGeometryBudget p + p + 4) ^ 2

noncomputable def normalizedSquareLeftBudget (a b : ℕ) (p : ℝ) : ℝ :=
  (p + a + 2 + b) ^ b

noncomputable def normalizedSquareObservableBudget (a b : ℕ) (p : ℝ) : ℝ :=
  2 * p + normalizedSquareProjectionBudget p + normalizedSquareLeftBudget a b p + 1

noncomputable def normalizedSquareReconstructionBudget (a b : ℕ) (p : ℝ) : ℝ :=
  squareGeometryBudget p + 1 + normalizedSquareObservableBudget a b p + 2 * p

noncomputable def normalizedSquareComplexityBudget (a b c : ℕ) (p : ℝ) : ℝ :=
  squareGeometryBudget p + 2 * p + (normalizedSquareReconstructionBudget a b p + c) ^ c + 4

theorem normalizedSquareProjectionBudget_nonneg (p : ℝ) :
    0 ≤ normalizedSquareProjectionBudget p := sq_nonneg _

theorem normalizedSquareLeftBudget_nonneg (a b : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ normalizedSquareLeftBudget a b p := by
  unfold normalizedSquareLeftBudget
  positivity

theorem normalizedSquareObservableBudget_nonneg (a b : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ normalizedSquareObservableBudget a b p := by
  have h1 := normalizedSquareProjectionBudget_nonneg p
  have h2 := normalizedSquareLeftBudget_nonneg a b hp
  unfold normalizedSquareObservableBudget
  linarith

theorem normalizedSquareReconstructionBudget_nonneg (a b : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ normalizedSquareReconstructionBudget a b p := by
  have h1 := squareGeometryBudget_nonneg hp
  have h2 := normalizedSquareObservableBudget_nonneg a b hp
  unfold normalizedSquareReconstructionBudget
  linarith

theorem exists_normalizedSquareComplexityBudget_bound (a b c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → normalizedSquareComplexityBudget a b c p ≤ (p + C) ^ C := by
  let X : Polynomial ℕ := Polynomial.X
  let Q := ((X + 3) ^ 11 + 2 * X + 5) ^ 11
  let U := 2 * X + (Q + X + 4) ^ 2 + (X + Polynomial.C a + 2 + Polynomial.C b) ^ b + 1
  let R := Q + 1 + U + 2 * X
  let P := Q + 2 * X + (R + Polynomial.C c) ^ c + 4
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, fun p hp => ?_⟩
  simpa [P, R, U, Q, X, Polynomial.eval₂_pow, normalizedSquareComplexityBudget, normalizedSquareReconstructionBudget,
    normalizedSquareObservableBudget, normalizedSquareProjectionBudget,
    normalizedSquareLeftBudget, squareGeometryBudget] using hbound p hp

theorem squareObservableLipschitz_le_exp (A B K J : ℝ≥0) {p q r : ℝ}
    (hr : 0 ≤ r) (hA : (A : ℝ) ≤ Real.exp r) (hB : (B : ℝ) ≤ Real.exp p)
    (hK : (K : ℝ) ≤ Real.exp p) (hJ : (J : ℝ) ≤ Real.exp q) :
    ((B * (K * J) + B * (K * (A * J)) : ℝ≥0) : ℝ) ≤ Real.exp (2 * p + q + r + 1) := by
  have hfirst : (B : ℝ) * (K * J) ≤ Real.exp (2 * p + q) := by
    calc
      _ ≤ Real.exp p * (Real.exp p * Real.exp q) := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hsecond : (B : ℝ) * (K * (A * J)) ≤ Real.exp (2 * p + q + r) := by
    calc
      _ ≤ Real.exp p * (Real.exp p * (Real.exp r * Real.exp q)) := by gcongr
      _ = _ := by simp only [← Real.exp_add]; congr 1; ring
  have hfirst' := hfirst.trans (Real.exp_le_exp.mpr (by linarith : 2 * p + q ≤ 2 * p + q + r))
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  change (B : ℝ) * (K * J) + B * (K * (A * J)) ≤ _
  calc
    _ ≤ 2 * Real.exp (2 * p + q + r) := by linarith
    _ ≤ Real.exp 1 * Real.exp (2 * p + q + r) :=
      mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem niltest_log_bound_of_exp (x y : ℝ≥0) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : (x : ℝ) ≤ Real.exp a) (hy : (y : ℝ) ≤ Real.exp b) :
    Real.log (2 + (x : ℝ) + y) ≤ a + b + 4 := by
  apply (Real.log_le_iff_le_exp (by positivity : 0 < 2 + (x : ℝ) + y)).mpr
  have hx' := hx.trans (Real.exp_le_exp.mpr (by linarith : a ≤ a + b))
  have hy' := hy.trans (Real.exp_le_exp.mpr (by linarith : b ≤ a + b))
  have h1 : 1 ≤ Real.exp (a + b) := Real.one_le_exp (by linarith)
  have h4 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  calc
    _ ≤ 4 * Real.exp (a + b) := by linarith
    _ ≤ Real.exp 4 * Real.exp (a + b) := mul_le_mul_of_nonneg_right h4 (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

theorem exists_bounded_normalization_left_lipschitz (s a : ℕ) :
    ∃ b : ℕ, 2 ≤ b ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) (p : ℝ),
      0 ≤ p → D.GeometryComplexityLE p →
      ∃ A : ℝ≥0, 0 < A ∧ (A : ℝ) ≤ Real.exp (normalizedSquareLeftBudget a b p) ∧
        ∀ ε : D.RealGroup,
          (∀ i, |(D.basis.baseChange ℝ).repr ε.coord i| ≤ Real.exp ((p + 1 + a) ^ a)) →
          letI := D.metricSpace
          LipschitzWith A (fun x : D.Space => ε • x) := by
  obtain ⟨b, hb, hleft⟩ := exists_uniform_quotient_left_lipschitz_exp_bound s a
  refine ⟨b, hb, ?_⟩
  intro L _ _ d _ _ _ _ D p hp hD
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  let q := p + a + 2
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := by dsimp [q]; linarith
  have hH : (⌈Real.exp p⌉₊ : ℝ) ≤ Real.exp q :=
    (ceil_exp_le_exp_add_one hp).trans (Real.exp_le_exp.mpr (by dsimp [q]; linarith))
  obtain ⟨A, hA, hAp, hLip⟩ := hleft (D.basis.baseChange ℝ)
    (lieStructureConstants D.basis) ⌈Real.exp p⌉₊ q
    D.filtration.realification.lowerCentralSeries_eq_bot
    (fun i j k => (realLieBasis_structure D.basis i j k).symm) hq
    (by simpa only [Fintype.card_fin] using hD.1.trans hpq) hH
    (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k))
  refine ⟨A, hA, hAp, ?_⟩
  intro ε hε
  apply hLip D.realLattice (D.realLattice_closed_discrete).1 ε
  intro i
  apply (hε i).trans (Real.exp_le_exp.mpr _)
  apply pow_le_pow_left₀ (by positivity)
  dsimp [q]
  linarith

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

noncomputable def comparisonProductLip (c : ℕ) (K L A : ℝ≥0) (p : ℝ) : ℝ≥0 :=
  c * K * (A * ⟨Real.exp ((p + 3) ^ 2), (Real.exp_pos _).le⟩) +
    L * ⟨Real.exp ((p + 3) ^ 2), (Real.exp_pos _).le⟩

theorem comparisonProductLip_le_exp (c : ℕ) (K L A : ℝ≥0) {p : ℝ} (hp : 0 ≤ p)
    (hc : (c : ℝ) ≤ Real.exp p) (hK : (K : ℝ) ≤ Real.exp p)
    (hL : (L : ℝ) ≤ Real.exp p) (hA : (A : ℝ) ≤ Real.exp p) :
    (comparisonProductLip c K L A p : ℝ) ≤ Real.exp ((p + 3) ^ 2 + 3 * p + 1) := by
  have hleft : (c : ℝ) * K * A ≤ Real.exp (3 * p) := by
    calc
      _ ≤ Real.exp p * Real.exp p * Real.exp p :=
        mul_le_mul (mul_le_mul hc hK K.coe_nonneg (Real.exp_pos _).le) hA
          A.coe_nonneg (by positivity)
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hright : (L : ℝ) ≤ Real.exp (3 * p) :=
    hL.trans (Real.exp_le_exp.mpr (by linarith))
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  change (c : ℝ) * K * (A * Real.exp ((p + 3) ^ 2)) + L * Real.exp ((p + 3) ^ 2) ≤ _
  calc
    _ = ((c : ℝ) * K * A + L) * Real.exp ((p + 3) ^ 2) := by ring
    _ ≤ (2 * Real.exp (3 * p)) * Real.exp ((p + 3) ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ ≤ (Real.exp 1 * Real.exp (3 * p)) * Real.exp ((p + 3) ^ 2) := by gcongr
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

noncomputable def comparisonProductCost (p : ℝ) : ℝ := (p + 3) ^ 2 + 3 * p + 5

noncomputable def comparisonDescentBudget (s : ℕ) (p : ℝ) : ℝ :=
  (comparisonProductCost p + RationalFilteredNilmanifold.topInvariantIntegerExponent s) ^
    RationalFilteredNilmanifold.topInvariantIntegerExponent s

theorem exists_comparisonDescent_cost (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → comparisonDescentBudget s p ≤ (p + C) ^ C := by
  let X : Polynomial ℕ := Polynomial.X
  let a := RationalFilteredNilmanifold.topInvariantIntegerExponent s
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (((X + 3) ^ 2 + 3 * X + 5 + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro p hp
  simpa [comparisonDescentBudget, comparisonProductCost, a, X, Polynomial.eval₂_pow] using hbudget p hp

end Erdos3

end

section

namespace Erdos3

noncomputable def comparisonEquivalenceBudget (s : ℕ) (p : ℝ) : ℝ :=
  comparisonDescentBudget s p + ((s + 1).factorial + 1 : ℝ) * (p + 1)

theorem comparisonEquivalenceBudget_bounds (s : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    comparisonDescentBudget s p ≤ comparisonEquivalenceBudget s p ∧
    p ≤ comparisonEquivalenceBudget s p ∧
    ((s + 1).factorial : ℝ) * p ≤ comparisonEquivalenceBudget s p := by
  have hdescent : 0 ≤ comparisonDescentBudget s p := by
    dsimp [comparisonDescentBudget, comparisonProductCost]
    positivity
  have hf : 0 ≤ ((s + 1).factorial : ℝ) := Nat.cast_nonneg _
  dsimp [comparisonEquivalenceBudget]
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem exists_comparisonEquivalence_cost (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → comparisonEquivalenceBudget s p ≤ (p + C) ^ C := by
  let X : Polynomial ℕ := Polynomial.X
  let a := RationalFilteredNilmanifold.topInvariantIntegerExponent s
  let P := ((X + 3) ^ 2 + 3 * X + 5 + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (P + Polynomial.C ((s + 1).factorial + 1) * (X + 1))
  refine ⟨C, hC, ?_⟩
  intro p hp
  simpa [comparisonEquivalenceBudget, comparisonDescentBudget, comparisonProductCost,
    a, X, P, Polynomial.eval₂_pow] using hbudget p hp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.RealComparisonPolynomialProjections
noncomputable section
namespace OAI

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial
open scoped TensorProduct BigOperators

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)

noncomputable def realComparisonLog (p : F.realification.adaptedLieSubalgebra) :
    VectorPolynomial σ ℚ (ℝ ⊗[ℚ] F.comparisonSubalgebra π) :=
  ∑ a ∈ (coefficients p.val).support, monomial a (F.realComparisonCoefficient π p a)

theorem realComparisonLog_coefficient (p : F.realification.adaptedLieSubalgebra) (a : σ →₀ ℕ) :
    coefficients (F.realComparisonLog π p) a = F.realComparisonCoefficient π p a := by
  classical
  simp only [realComparisonLog, map_sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single a]
  · rw [coefficients_monomial, Finsupp.single_eq_same]
  · intro b _ hba
    rw [coefficients_monomial]
    exact Finsupp.single_eq_of_ne (Ne.symm hba)
  · intro ha
    rw [coefficients_monomial, Finsupp.single_eq_same]
    exact F.realComparisonCoefficient_zero_value π p a (Finsupp.notMem_support_iff.mp ha)

theorem realComparisonLog_adapted (p : F.realification.adaptedLieSubalgebra) :
    (F.comparisonFiltration π).realification.Adapted (fun _ => 1) (F.realComparisonLog π p) := by
  apply ((F.comparisonFiltration π).realification.adapted_iff_coefficients _ _).mpr
  intro a
  rw [F.realComparisonLog_coefficient]
  exact F.realComparisonCoefficient_mem π p a

theorem realComparisonLog_eval (p : F.realification.adaptedLieSubalgebra) (x : σ → ℚ) :
    eval x (F.realComparisonLog π p) =
      ∑ a ∈ (coefficients p.val).support,
        (a.prod fun i n => x i ^ n) • F.realComparisonCoefficient π p a := by
  simp only [realComparisonLog, map_sum, eval_monomial]

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)

theorem realComparisonLog_first (p : F.realification.adaptedLieSubalgebra)
    (hp : coefficients p.val 0 = 0) :
    VectorPolynomial.map ((realificationLieHom (F.comparisonFirst π)).toLinearMap.restrictScalars ℚ)
      (F.realComparisonLog π p) = p.val := by
  apply coefficients.injective
  ext a
  rw [coefficients_map, F.realComparisonLog_coefficient]
  exact F.realComparisonCoefficient_first π p hp a

theorem realComparisonLog_first_eval (p : F.realification.adaptedLieSubalgebra)
    (hp : coefficients p.val 0 = 0) (x : σ → ℚ) :
    realificationLieHom (F.comparisonFirst π) (eval x (F.realComparisonLog π p)) = eval x p.val := by
  change ((realificationLieHom (F.comparisonFirst π)).toLinearMap.restrictScalars ℚ)
    (eval x (F.realComparisonLog π p)) = _
  rw [← eval_map, F.realComparisonLog_first π p hp]

theorem realComparisonLog_second_ambient (p : F.realification.adaptedLieSubalgebra)
    (hp : coefficients p.val 0 = 0) (x : σ → ℚ) :
    F.realSquarefreeInclusion π
        (realificationLieHom (F.comparisonSecond π) (eval x (F.realComparisonLog π p))) =
      realBlockPolynomialEval π p.val x := by
  rw [F.realComparisonLog_eval]
  simp only [map_sum, map_rat_smul, F.realComparisonCoefficient_second π p hp]
  rfl

theorem realComparisonLog_second_eval (p : F.realification.adaptedLieSubalgebra)
    (hp : coefficients p.val 0 = 0) (x : σ → ℚ) :
    realificationLieHom (F.comparisonSecond π) (eval x (F.realComparisonLog π p)) =
      eval (fun j => x (π j)) (F.realPolarizedLog π p) := by
  apply F.realSquarefreeInclusion_injective π
  rw [F.realComparisonLog_second_ambient π p hp, F.realPolarizedLog_diagonal π p hp]

end Erdos3.MultidegreeLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.NativeVerticalTranslateFrame
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup CircleFourier
open scoped TensorProduct NNReal

theorem exists_native_vertical_translate_frame (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) {w : σ → ℕ} (T : D.Niltest w)
      {p : ℝ}, 0 ≤ p → T.ComplexityLE p → T.normBound ≤ 1 →
      ∀ eta : L →ₗ[ℚ] ℚ,
      (∀ z, z ∈ D.filtration.realification.subgroup s → ∀ x,
        T.observable (z • x) =
          character ((realifyFunctional eta z.coord : ℝ) : CircleFourier.Circle) * T.observable x) →
      ∀ y : D.Space, Real.exp (-p) ≤ ‖T.observable y‖ →
      ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
      ∃ K : ℝ≥0, (K : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
      ∃ u : Fin n → D.Space → ℂ,
        (∀ i x, ‖u i x‖ ≤ 1) ∧
        (letI := D.metricSpace; ∀ i, LipschitzWith K (u i)) ∧
        (∀ x, ∃ i, Real.exp (-(p + 1)) ≤ ‖u i x‖) ∧
        ∀ i z, z ∈ D.filtration.realification.subgroup s → ∀ x,
          u i (z • x) =
            character ((realifyFunctional eta z.coord : ℝ) : CircleFourier.Circle) * u i x := by
  obtain ⟨a, _, hrep⟩ := exists_realification_representatives_exp_bound s
  obtain ⟨b, _, hleft⟩ := exists_bounded_normalization_left_lipschitz s a
  obtain ⟨c, _, hcover⟩ := exists_native_quotient_parameter_cover s
  let X : Polynomial ℕ := Polynomial.X
  let Q := 2 * X + 2 * (X + Polynomial.C a + 2 + Polynomial.C b) ^ b + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (X + Q + (Q + Polynomial.C c) ^ c + 1)
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ _ _ _ _ d D w T p hp hT hnorm eta hvertical y hy
  let := D.metricSpace
  let l := normalizedSquareLeftBudget a b p
  let q := 2 * p + 2 * l + 2
  have hl : 0 ≤ l := normalizedSquareLeftBudget_nonneg a b hp
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := by dsimp [q]; linarith
  have htotal : p + q + (q + c) ^ c + 1 ≤ (p + C) ^ C := by
    simpa [X, Q, q, l, normalizedSquareLeftBudget, Polynomial.eval₂_pow] using hbudget p hp
  have hcp : 0 ≤ (q + c) ^ c := by positivity
  have hqp : q ≤ (p + C) ^ C := by linarith
  have hcount : (q + c) ^ c ≤ (p + C) ^ C := by linarith
  obtain ⟨A, _, hA, hLip⟩ := hleft D p hp hT.1
  have hrepresentatives : ∀ x : D.Space, ∃ r : D.RealGroup,
      (∀ i, |(D.basis.baseChange ℝ).repr r.coord i| ≤ Real.exp ((p + 1 + a) ^ a)) ∧
      QuotientGroup.mk r = x := by
    intro x
    induction x using Quotient.inductionOn with
    | h g =>
      obtain ⟨r, hr, γ, hγ, hg⟩ :=
        hrep D.basis D.filtration.lowerCentralSeries_eq_bot D.lattice D.grid
          ⌈Real.exp p⌉₊ (p + 1) D.grid_pos D.inner_grid
          (fun i j k => rationalHeightLE_ceil_exp (hT.1.2.2.1 i j k))
          (by linarith)
          (by simpa only [Fintype.card_fin] using hT.1.1.trans (show p ≤ p + 1 by linarith))
          (ceil_exp_le_exp_add_one hp) (hT.1.2.1.trans (Real.exp_le_exp.mpr (by linarith))) g
      refine ⟨r, hr, ?_⟩
      change (QuotientGroup.mk r : D.Space) = QuotientGroup.mk g
      rw [hg]
      exact (QuotientGroup.mk_mul_of_mem r (show γ ∈ D.realLattice from hγ)).symm
  choose r hr hrc using hrepresentatives
  have hInv (x : D.Space) : ∀ i,
      |(D.basis.baseChange ℝ).repr (r x)⁻¹.coord i| ≤ Real.exp ((p + 1 + a) ^ a) := by
    intro i
    simpa only [coord_inv, map_neg, Finsupp.neg_apply, abs_neg] using hr x i
  let ε := Real.exp (-q)
  have hε : 0 < ε := Real.exp_pos _
  have hεinv : 1 / ε ≤ Real.exp q := by
    simp only [ε, Real.exp_neg, one_div, inv_inv, le_refl]
  obtain ⟨n, hn, hnc, centers, hcenters⟩ :=
    hcover D hq (hT.1.mono D hpq) hε hεinv
  let K := T.lipBound * (A * A)
  let u (i : Fin n) (x : D.Space) := T.observable (r y • ((r (centers i))⁻¹ • x))
  have hK : (K : ℝ) ≤ Real.exp (p + 2 * l) := by
    have hTlip : (T.lipBound : ℝ) ≤ Real.exp p := by
      linarith [Niltest.observable_budget hT, T.normBound.coe_nonneg]
    calc
      _ ≤ Real.exp p * (Real.exp l * Real.exp l) := by
        dsimp [K]
        exact mul_le_mul hTlip (mul_le_mul hA hA A.coe_nonneg (Real.exp_nonneg _))
          (mul_nonneg A.coe_nonneg A.coe_nonneg) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have huLip (i : Fin n) : LipschitzWith K (u i) :=
    T.lipschitz.comp ((hLip (r y) (hr y)).comp (hLip ((r (centers i))⁻¹) (hInv _)))
  have hcenter (i : Fin n) : u i (centers i) = T.observable y := by
    change T.observable (r y • ((r (centers i))⁻¹ • centers i)) = T.observable y
    have heq : (r (centers i))⁻¹ • centers i = (QuotientGroup.mk (1 : D.RealGroup) : D.Space) := by
      calc
        _ = (r (centers i))⁻¹ • QuotientGroup.mk (r (centers i)) :=
          congrArg (fun x : D.Space => (r (centers i))⁻¹ • x) (hrc _).symm
        _ = _ := by simp only [MulAction.Quotient.smul_mk, smul_eq_mul, inv_mul_cancel]
    rw [heq]
    simp only [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, hrc]
  have herror : (K : ℝ) * ε ≤ Real.exp (-p) / 2 := by
    calc
      _ ≤ Real.exp (p + 2 * l) * Real.exp (-q) := mul_le_mul_of_nonneg_right hK hε.le
      _ = Real.exp (-p - 2) := by rw [← Real.exp_add]; congr 1; dsimp [q]; ring
      _ ≤ Real.exp (-p - 1) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ _ := exp_sub_one_le_half_exp (-p)
  refine ⟨n, hn, hnc.trans (Real.exp_le_exp.mpr hcount), K,
    hK.trans (Real.exp_le_exp.mpr (by dsimp [q] at hqp; linarith)), u, ?_, huLip, ?_, ?_⟩
  · intro i x
    have hnorm' : (T.normBound : ℝ) ≤ (1 : ℝ) := by exact_mod_cast hnorm
    exact (T.norm_le _).trans hnorm'
  · intro x
    obtain ⟨i, hi⟩ := hcenters x
    have hdist := (huLip i).dist_le_mul x (centers i)
    have herr : ‖u i (centers i) - u i x‖ ≤ Real.exp (-p) / 2 := by
      have h := hdist.trans ((mul_le_mul_of_nonneg_left hi K.coe_nonneg).trans herror)
      simpa only [dist_eq_norm, norm_sub_rev] using h
    have ht := norm_sub_norm_le (u i (centers i)) (u i x)
    rw [hcenter] at ht herr
    refine ⟨i, ?_⟩
    have hh : Real.exp (-(p + 1)) ≤ Real.exp (-p) / 2 := by
      simpa only [neg_add, sub_eq_add_neg] using exp_sub_one_le_half_exp (-p)
    linarith
  · intro i z hz x
    exact D.vertical_left_translate (fun x => T.observable (r y • x)) eta
      (fun z hz x => D.vertical_left_translate T.observable eta hvertical (r y) z hz x)
      ((r (centers i))⁻¹) z hz x

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NormalizedComparisonOrbit
noncomputable section
namespace OAI

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial
open scoped BigOperators

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)

theorem realPolarizedLog_eval_permute (p : F.realification.adaptedLieSubalgebra)
    (e : Equiv.Perm ι) (he : ∀ i, π (e i) = π i) (x : ι → ℚ) :
    (F.squarefreeBlockPermute π e he).toLinearMap.baseChange ℝ (eval x (F.realPolarizedLog π p)) =
      eval (fun i => x (e.symm i)) (F.realPolarizedLog π p) := by
  rw [F.realPolarizedLog_eval, F.realPolarizedLog_eval]
  simp only [map_sum, LinearMap.map_smul_of_tower, F.realPolarizedCoefficient_permute π p e he]
  symm
  calc
    (∑ a : SquarefreeIndex ι, (a.val.prod fun i n => x (e.symm i) ^ n) •
        F.realPolarizedCoefficient π p a) =
      ∑ a : SquarefreeIndex ι,
        ((SquarefreeIndex.permute e a).val.prod fun i n => x (e.symm i) ^ n) •
        F.realPolarizedCoefficient π p (SquarefreeIndex.permute e a) :=
      (Equiv.sum_comp (SquarefreeIndex.permute e) _).symm
    _ = _ := by simp only [SquarefreeIndex.permute_weight]

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)

noncomputable def polarizeRealOrbit (p : F.realification.PolynomialOrbit) :
    (F.squarefreeMultidegreeFiltration π).realification.PolynomialOrbit :=
  F.realPolarizedOrbit π
    ⟨PolynomialOrbit.log F.realification p, PolynomialOrbit.adapted F.realification p⟩

theorem polarizeRealOrbit_zero (p : F.realification.PolynomialOrbit) :
    (F.squarefreeMultidegreeFiltration π).realification.polynomialOrbitEval 0
      (F.polarizeRealOrbit π p) = 1 :=
  F.realPolarizedOrbit_eval_zero π _

theorem polarizeRealOrbit_permute (p : F.realification.PolynomialOrbit)
    (e : Equiv.Perm ι) (he : ∀ i, π (e i) = π i) (x : ι → ℤ) :
    NilpotentLieBCHGroup.mapReal (realificationLieHom (F.squarefreeBlockPermute π e he).toLieHom)
        ((F.squarefreeMultidegreeFiltration π).realification.polynomialOrbitEval x
          (F.polarizeRealOrbit π p)) =
      (F.squarefreeMultidegreeFiltration π).realification.polynomialOrbitEval
        (fun i => x (e.symm i)) (F.polarizeRealOrbit π p) := by
  apply NilpotentLieBCHGroup.ext
  exact F.realPolarizedLog_eval_permute π
    ⟨PolynomialOrbit.log F.realification p, PolynomialOrbit.adapted F.realification p⟩
    e he (fun i => (x i : ℚ))

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)

noncomputable def compareRealOrbit (p : F.realification.PolynomialOrbit) :
    (F.comparisonFiltration π).realification.PolynomialOrbit (fun _ : σ => 1) :=
  NilpotentLieFiltration.polynomialOrbitOfLog
    (F := (F.comparisonFiltration π).realification)
    (F.realComparisonLog π ⟨p.log F.realification, p.adapted F.realification⟩)
    (F.realComparisonLog_adapted π ⟨p.log F.realification, p.adapted F.realification⟩)

theorem compareRealOrbit_zero (p : F.realification.PolynomialOrbit) :
    (F.comparisonFiltration π).realification.polynomialOrbitEval (fun _ => 1) 0
      (F.compareRealOrbit π p) = 1 := by
  apply NilpotentLieBCHGroup.ext
  change eval (fun _ => 0)
    (F.realComparisonLog π ⟨p.log F.realification, p.adapted F.realification⟩) = 0
  rw [eval_zero_eq_coefficient, F.realComparisonLog_coefficient, F.realComparisonCoefficient_zero_index]

theorem compareRealOrbit_projections (p : F.realification.PolynomialOrbit)
    (hp : F.realification.polynomialOrbitEval 0 p = 1) (x : σ → ℤ) :
    NilpotentLieBCHGroup.mapReal (realificationLieHom (F.comparisonFirst π))
        ((F.comparisonFiltration π).realification.polynomialOrbitEval (fun _ => 1) x
          (F.compareRealOrbit π p)) = F.realification.polynomialOrbitEval x p ∧
      NilpotentLieBCHGroup.mapReal (realificationLieHom (F.comparisonSecond π))
        ((F.comparisonFiltration π).realification.polynomialOrbitEval (fun _ => 1) x
          (F.compareRealOrbit π p)) =
      (F.squarefreeMultidegreeFiltration π).realification.polynomialOrbitEval
        (fun j => x (π j)) (F.polarizeRealOrbit π p) := by
  have hz : coefficients (p.log F.realification) 0 = 0 := by
    have h := congrArg NilpotentLieBCHGroup.coord hp
    change eval (fun _ => 0) (p.log F.realification) = 0 at h
    rwa [eval_zero_eq_coefficient] at h
  constructor
  · apply NilpotentLieBCHGroup.ext
    exact F.realComparisonLog_first_eval π
      ⟨p.log F.realification, p.adapted F.realification⟩ hz (fun i => (x i : ℚ))
  · apply NilpotentLieBCHGroup.ext
    exact F.realComparisonLog_second_eval π
      ⟨p.log F.realification, p.adapted F.realification⟩ hz (fun i => (x i : ℚ))

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open NilpotentLieBCHGroup

variable {σ : Type} {L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s d r : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound)

theorem comparisonSpaceOrbit_projections (p : ℝ) (B : ℕ) (hB : 0 < B)
    (hstable : M.SquarefreeGridStable p B)
    (E : RationalFilteredNilmanifold
      (M.filtration.comparisonSubalgebra (fun i : ReplicatedIndex bound => i.1))
      (max s (Fintype.card (ReplicatedIndex bound))) r)
    (hEL : E.lattice = M.comparisonLattice p B hB hstable)
    (g : M.filtration.realification.PolynomialOrbit)
    (hg : M.filtration.realification.polynomialOrbitEval 0 g = 1) (x : σ → ℤ) :
    let π := fun i : ReplicatedIndex bound => i.1
    let z := (M.filtration.comparisonFiltration π).realification.polynomialOrbitEval
      (fun _ => 1) x (M.filtration.compareRealOrbit π g)
    M.comparisonFirstSpace p B hB hstable E hEL (QuotientGroup.mk z) =
      QuotientGroup.mk (M.filtration.realification.polynomialOrbitEval x g) ∧
    M.comparisonSecondSpace p B hB hstable E hEL (QuotientGroup.mk z) =
      QuotientGroup.mk ((M.filtration.squarefreeMultidegreeFiltration π).realification.polynomialOrbitEval
        (fun i => x (π i)) (M.filtration.polarizeRealOrbit π g)) := by
  have h := M.filtration.compareRealOrbit_projections
    (fun i : ReplicatedIndex bound => i.1) g hg x
  constructor
  · simpa only [comparisonFirstSpace_mk, realificationMap] using
      congrArg (fun y : D.RealGroup => (QuotientGroup.mk y : D.Space)) h.1
  · simpa only [comparisonSecondSpace_mk, realificationMap] using
      congrArg (fun y : (M.squarefreeModel p B hB hstable).RealGroup =>
        (QuotientGroup.mk y : (M.squarefreeModel p B hB hstable).Space)) h.2

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open NilpotentLieBCHGroup

variable {σ : Type} {L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s d r : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound)

theorem exists_normalized_comparison_orbit (p : ℝ) (B : ℕ) (hB : 0 < B)
    (hstable : M.SquarefreeGridStable p B)
    (E : RationalFilteredNilmanifold
      (M.filtration.comparisonSubalgebra (fun j : ReplicatedIndex bound => j.1))
      (max s (Fintype.card (ReplicatedIndex bound))) r)
    (hEF : E.filtration = M.filtration.comparisonFiltration (fun j : ReplicatedIndex bound => j.1))
    (hEL : E.lattice = M.comparisonLattice p B hB hstable)
    (g : M.filtration.realification.PolynomialOrbit) (ε γ : D.RealGroup)
    (hγ : γ ∈ D.realLattice) (hfactor : M.filtration.realification.polynomialOrbitEval 0 g = ε * γ) :
    let g₀ := M.filtration.realification.normalizeMultidegreeOrbit g ε γ
    ∃ h : E.filtration.realification.PolynomialOrbit (fun _ : σ => 1),
      E.filtration.realification.polynomialOrbitEval _ 0 h = 1 ∧
      ∀ x : σ → ℤ,
        ε • M.comparisonFirstSpace p B hB hstable E hEL
          (QuotientGroup.mk (E.filtration.realification.polynomialOrbitEval _ x h)) =
            QuotientGroup.mk (M.filtration.realification.polynomialOrbitEval x g) ∧
        M.comparisonSecondSpace p B hB hstable E hEL
          (QuotientGroup.mk (E.filtration.realification.polynomialOrbitEval _ x h)) =
            QuotientGroup.mk
              ((M.filtration.squarefreeMultidegreeFiltration (fun j : ReplicatedIndex bound => j.1)).realification.polynomialOrbitEval
                (fun j => x j.1) (M.filtration.polarizeRealOrbit (fun j : ReplicatedIndex bound => j.1) g₀)) := by
  let π := fun j : ReplicatedIndex bound => j.1
  let g₀ := M.filtration.realification.normalizeMultidegreeOrbit g ε γ
  have hg₀ : M.filtration.realification.polynomialOrbitEval 0 g₀ = 1 :=
    M.filtration.realification.normalizeMultidegreeOrbit_zero g ε γ hfactor
  have hF : (M.filtration.comparisonFiltration π).realification = E.filtration.realification := by rw [hEF]
  let h := (M.filtration.comparisonFiltration π).realification.orbitEquivOfEq hF (fun _ : σ => 1)
    (M.filtration.compareRealOrbit π g₀)
  have heval (x : σ → ℤ) : E.filtration.realification.polynomialOrbitEval _ x h =
      (M.filtration.comparisonFiltration π).realification.polynomialOrbitEval _ x
        (M.filtration.compareRealOrbit π g₀) :=
    (M.filtration.comparisonFiltration π).realification.orbitEquivOfEq_eval hF _ _ x
  refine ⟨h, (heval 0).trans (M.filtration.compareRealOrbit_zero π g₀), fun x => ?_⟩
  rw [heval]
  obtain ⟨h₁, h₂⟩ := M.comparisonSpaceOrbit_projections p B hB hstable E hEL g₀ hg₀ x
  constructor
  · rw [h₁]
    change (QuotientGroup.mk (ε * M.filtration.realification.polynomialOrbitEval x g₀) : D.Space) = _
    change (QuotientGroup.mk (ε * M.filtration.realification.polynomialOrbitEval x
      (M.filtration.realification.normalizeMultidegreeOrbit g ε γ)) : D.Space) = _
    rw [M.filtration.realification.normalizeMultidegreeOrbit_eval]
    simp only [← mul_assoc, mul_inv_cancel, one_mul]
    exact QuotientGroup.mk_mul_of_mem _ (D.realLattice.inv_mem hγ)
  · exact h₂

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PrescribedInvariantUnit
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal

theorem sqrt_complement_lipschitz {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hrhalf : r ≤ 1 / 2) (hthalf : t ≤ 1 / 2) :
    |Real.sqrt (1 - r ^ 2) - Real.sqrt (1 - t ^ 2)| ≤ |r - t| := by
  let a := Real.sqrt (1 - r ^ 2)
  let b := Real.sqrt (1 - t ^ 2)
  have hrq : 0 ≤ 1 - r ^ 2 := by nlinarith
  have htq : 0 ≤ 1 - t ^ 2 := by nlinarith
  have ha : 1 / 2 ≤ a := Real.le_sqrt_of_sq_le (by nlinarith)
  have hb : 1 / 2 ≤ b := Real.le_sqrt_of_sq_le (by nlinarith)
  have ha2 : a ^ 2 = 1 - r ^ 2 := Real.sq_sqrt hrq
  have hb2 : b ^ 2 = 1 - t ^ 2 := Real.sq_sqrt htq
  have heq : |a - b| * (a + b) = |r - t| * (r + t) := by
    calc
      _ = |(a - b) * (a + b)| := by rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ a + b)]
      _ = |(t - r) * (r + t)| := congrArg abs (by nlinarith)
      _ = _ := by rw [abs_mul, abs_sub_comm t r, abs_of_nonneg (by linarith : 0 ≤ r + t)]
  calc
    _ ≤ |a - b| * (a + b) := le_mul_of_one_le_right (abs_nonneg _) (by linarith)
    _ = |r - t| * (r + t) := heq
    _ ≤ _ := mul_le_of_le_one_right (abs_nonneg _) (by linarith)

theorem exists_complex_unit_completion {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (f : X → ℂ) (v : Fin n → X → ℂ) {K J : ℝ≥0}
    (hf : ∀ x, ‖f x‖ ≤ 1 / 2) (hfLip : LipschitzWith K f)
    (hv : ∀ x, ∑ i, ‖v i x‖ ^ 2 = 1) (hvnorm : ∀ i x, ‖v i x‖ ≤ 1)
    (hvLip : ∀ i, LipschitzWith J (v i)) :
    ∃ u : Fin (n + 1) → X → ℂ,
      (∀ x, u 0 x = f x) ∧
      (∀ x, ∑ i, ‖u i x‖ ^ 2 = 1) ∧
      (∀ i x, ‖u i x‖ ≤ 1) ∧
      (∀ i, LipschitzWith (K + J) (u i)) ∧
      ∀ x y c, ‖c‖ = 1 → f x = c * f y → (∀ i, v i x = c * v i y) →
        ∀ i, u i x = c * u i y := by
  let t (x : X) : ℂ := Real.sqrt (1 - ‖f x‖ ^ 2)
  have ht (x : X) : ‖t x‖ = Real.sqrt (1 - ‖f x‖ ^ 2) := by
    exact (Complex.norm_real _).trans (Real.norm_of_nonneg (Real.sqrt_nonneg _))
  have htbound (x : X) : ‖t x‖ ≤ 1 := by
    rw [ht]
    exact Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg ‖f x‖])
  have htsq (x : X) : ‖t x‖ ^ 2 = 1 - ‖f x‖ ^ 2 := by
    rw [ht]
    exact Real.sq_sqrt (by nlinarith [hf x, norm_nonneg (f x)])
  have htLip : LipschitzWith K t := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm]
    change ‖(Real.sqrt (1 - ‖f x‖ ^ 2) : ℂ) - (Real.sqrt (1 - ‖f y‖ ^ 2) : ℂ)‖ ≤ _
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact (sqrt_complement_lipschitz (norm_nonneg _) (norm_nonneg _) (hf x) (hf y)).trans
      ((abs_norm_sub_norm_le (f x) (f y)).trans (by
        simpa only [dist_eq_norm] using hfLip.dist_le_mul x y))
  let u : Fin (n + 1) → X → ℂ := Fin.cases f (fun i x => t x * v i x)
  have htailLip (i : Fin n) : LipschitzWith (K + J) (fun x => t x * v i x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm]
    calc
      _ = ‖(t x - t y) * v i x + t y * (v i x - v i y)‖ := by congr 1; ring
      _ ≤ ‖(t x - t y) * v i x‖ + ‖t y * (v i x - v i y)‖ := norm_add_le _ _
      _ ≤ ‖t x - t y‖ + ‖v i x - v i y‖ := by
        simp only [norm_mul]
        exact add_le_add
          (mul_le_of_le_one_right (norm_nonneg _) (hvnorm i x))
          (mul_le_of_le_one_left (norm_nonneg _) (htbound y))
      _ ≤ (K : ℝ) * dist x y + (J : ℝ) * dist x y := add_le_add
        (by simpa only [dist_eq_norm] using htLip.dist_le_mul x y)
        (by simpa only [dist_eq_norm] using (hvLip i).dist_le_mul x y)
      _ = _ := by push_cast; ring
  refine ⟨u, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [Fin.sum_univ_succ, u, Fin.cases_zero, Fin.cases_succ, norm_mul, mul_pow]
    rw [← Finset.mul_sum, hv, mul_one, htsq]
    ring
  · intro i x
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (hf x).trans (by norm_num)
    · change ‖t x * v j x‖ ≤ 1
      rw [norm_mul]
      exact (mul_le_mul (htbound x) (hvnorm j x) (norm_nonneg _) (by norm_num)).trans_eq (one_mul 1)
  · intro i
    refine Fin.cases ?_ htailLip i
    exact hfLip.weaken (le_add_of_nonneg_right (show 0 ≤ J by positivity))
  · intro x y c hc hfc hvc i
    have htx : t x = t y := by
      dsimp [t]
      rw [hfc, norm_mul, hc, one_mul]
    refine Fin.cases hfc (fun j => ?_) i
    change t x * v j x = c * (t y * v j y)
    rw [htx, hvc]
    ring

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct NNReal

theorem exists_native_prescribed_scalar (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) {p : ℝ},
      0 ≤ p → D.GeometryComplexityLE p → ∀ η : L →ₗ[ℚ] ℚ,
      (∀ i, rationalLogHeight (η (D.basis i)) ≤ p) →
      (∀ z : D.RealGroup, z ∈ D.realLattice → ∃ n : ℤ, realifyFunctional η z.coord = n) →
      ∃ K : ℝ≥0, (K : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
      ∃ f : D.Space → ℂ, (letI := D.metricSpace; LipschitzWith K f) ∧
        (∀ x, ‖f x‖ ≤ 2) ∧
        (∀ z : D.RealGroup, z ∈ D.filtration.realification.subgroup s → ∀ x,
          f (z • x) = logCharacter (realifyFunctional η) z * f x) ∧
        f (QuotientGroup.mk (1 : D.RealGroup)) = 1 := by
  obtain ⟨C, hC, hseed⟩ := exists_native_central_seed s
  refine ⟨C, hC, ?_⟩
  intro L _ _ _ _ _ _ d D p hp hD η hη hint
  obtain ⟨K, hK, f, hf, hb, hcentral⟩ := hseed D hp hD η hη hint
  obtain ⟨g, hg, hgb, hvertical, hone⟩ :=
    D.exists_native_prescribed_projection hp hD η f hf hb hcentral
  exact ⟨K, hK, g, hg, hgb, hvertical, hone⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open CircleFourier
open scoped TensorProduct NNReal BigOperators

theorem exists_native_unit_vertical_family (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) {w : σ → ℕ} (T : D.Niltest w)
      {p : ℝ}, 0 ≤ p → T.ComplexityLE p → T.normBound ≤ 1 →
      ∀ eta : L →ₗ[ℚ] ℚ,
      (∀ z, z ∈ D.filtration.realification.subgroup s → ∀ x,
        T.observable (z • x) =
          character ((realifyFunctional eta z.coord : ℝ) : CircleFourier.Circle) * T.observable x) →
      ∀ y : D.Space, Real.exp (-p) ≤ ‖T.observable y‖ →
      ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
      ∃ K : ℝ≥0, (K : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
      ∃ v : Fin n → D.Space → ℂ,
        (∀ x, ∑ i, ‖v i x‖ ^ 2 = 1) ∧
        (∀ i x, ‖v i x‖ ≤ 1) ∧
        (letI := D.metricSpace; ∀ i, LipschitzWith K (v i)) ∧
        ∀ i z, z ∈ D.filtration.realification.subgroup s → ∀ x,
          v i (z • x) =
            character ((realifyFunctional eta z.coord : ℝ) : CircleFourier.Circle) * v i x := by
  obtain ⟨a, _, hframe⟩ := exists_native_vertical_translate_frame s
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (X + 2 * (X + Polynomial.C a) ^ a + 3)
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ _ _ _ _ d D w T p hp hT hnorm eta hvertical y hy
  let := D.metricSpace
  let P := (p + a) ^ a
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have htotal : p + 2 * P + 3 ≤ (p + C) ^ C := by
    simpa [P, X, Polynomial.eval₂_pow] using hbudget p hp
  obtain ⟨n, hn, hnc, K, hK, u, _, hLip, hlower, hphase⟩ :=
    hframe D T hp hT hnorm eta hvertical y hy
  let rho : ℝ≥0 := ⟨Real.exp (-(p + 1)), (Real.exp_pos _).le⟩
  have hrho : 0 < rho := Real.exp_pos _
  obtain ⟨v, hvunit, hvnorm, hvLip, hvphase⟩ :=
    exists_normalized_complex_family u hrho hLip hlower
  let B : ℝ≥0 := 2 / rho * ((n + 1 : ℝ≥0) * K)
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hnplus : (n : ℝ) + 1 ≤ Real.exp (P + 1) := by
    calc
      _ ≤ 2 * Real.exp P := by linarith [Real.one_le_exp hP]
      _ ≤ Real.exp 1 * Real.exp P := mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add, add_comm]
  have hscale : 2 / (rho : ℝ) ≤ Real.exp (p + 2) := by
    calc
      _ = 2 * Real.exp (p + 1) := by
        change 2 / Real.exp (-(p + 1)) = _
        rw [Real.exp_neg, div_inv_eq_mul]
      _ ≤ Real.exp 1 * Real.exp (p + 1) := mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hB : (B : ℝ) ≤ Real.exp (p + 2 * P + 3) := by
    calc
      _ ≤ Real.exp (p + 2) * (Real.exp (P + 1) * Real.exp P) := by
        dsimp [B]
        push_cast
        exact mul_le_mul hscale (mul_le_mul hnplus hK K.coe_nonneg (Real.exp_nonneg _))
          (by positivity) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  refine ⟨n, hn, hnc.trans (Real.exp_le_exp.mpr (by dsimp [P] at *; linarith)),
    B, hB.trans (Real.exp_le_exp.mpr htotal), v, hvunit, hvnorm, ?_, ?_⟩
  · intro i
    simpa only [Fintype.card_fin] using hvLip i
  · intro i z hz x
    exact hvphase (z • x) x _ (norm_character _) (fun j => hphase j z hz x) i

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct NNReal

theorem exists_native_prescribed_unit (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) {p : ℝ},
      0 ≤ p → D.GeometryComplexityLE p → ∀ η : L →ₗ[ℚ] ℚ,
      (∀ i, rationalLogHeight (η (D.basis i)) ≤ p) →
      (∀ z : D.RealGroup, z ∈ D.realLattice → ∃ n : ℤ, realifyFunctional η z.coord = n) →
      ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
      ∃ V : D.UnitVerticalObservable (D.filtration.realification.subgroup s) (Fin n)
        ((p + C) ^ C), V.frequency = η := by
  obtain ⟨a, _, hscalar⟩ := exists_native_prescribed_scalar s
  obtain ⟨b, _, hfamily⟩ := exists_native_unit_vertical_family s
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (X + (X + (X + Polynomial.C a) ^ a + 4 + Polynomial.C b) ^ b)
  refine ⟨C, hC, ?_⟩
  intro L _ _ _ _ _ _ d D p hp hD η hη hint
  let := D.metricSpace
  obtain ⟨K, hK, f, hf, hb, hvertical, hone⟩ := hscalar D hp hD η hη hint
  let P := (p + a) ^ a
  let q := p + P + 4
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := by dsimp [q]; linarith
  have htwoNorm : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
  let T : D.Niltest (fun _ : Unit => 1) := {
    orbit := 1
    observable := fun x => f x / 2
    normBound := 1
    lipBound := K
    norm_le := fun x => by
      rw [norm_div, htwoNorm]
      simpa only [NNReal.coe_one, div_self (by norm_num : (2 : ℝ) ≠ 0)] using
        div_le_div_of_nonneg_right (hb x) (by norm_num : (0 : ℝ) ≤ 2)
    lipschitz := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [dist_eq_norm, ← sub_div, norm_div, htwoNorm]
      have h := hf.dist_le_mul x y
      rw [dist_eq_norm] at h
      linarith [norm_nonneg (f x - f y)] }
  have hT : T.ComplexityLE q := by
    refine ⟨hD.mono D hpq, ?_⟩
    have h := niltest_log_bound_of_exp (1 : ℝ≥0) K (a := 0) (b := P)
      (by norm_num) hP (by simp) hK
    simp only [NNReal.coe_one, zero_add] at h
    change Real.log (2 + ((1 : ℝ≥0) : ℝ) + K) ≤ q
    dsimp [q]
    linarith
  have hphase : ∀ z : D.RealGroup, z ∈ D.filtration.realification.subgroup s → ∀ x,
      T.observable (z • x) = CircleFourier.character
        ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * T.observable x := by
    intro z hz x
    change f (z • x) / 2 = _ * (f x / 2)
    rw [hvertical z hz]
    exact mul_div_assoc _ _ _
  have hy : Real.exp (-q) ≤ ‖T.observable (QuotientGroup.mk (1 : D.RealGroup))‖ := by
    change Real.exp (-q) ≤ ‖f (QuotientGroup.mk (1 : D.RealGroup)) / 2‖
    rw [hone, norm_div, norm_one, htwoNorm]
    have htwo : (2 : ℝ) ≤ Real.exp q := by
      have he := Real.add_one_le_exp q
      dsimp [q] at *
      linarith
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) htwo
  obtain ⟨n, hn, hnc, K', hK', v, hvunit, hvnorm, hvLip, hvphase⟩ :=
    hfamily D T hq hT (by exact le_rfl) η hphase
      (QuotientGroup.mk (1 : D.RealGroup)) hy
  have htotal : p + (q + b) ^ b ≤ (p + C) ^ C := by
    simpa [X, q, P, Polynomial.eval₂_pow] using hbudget p hp
  have hqb : (q + b) ^ b ≤ (p + C) ^ C := by linarith
  have hpc : p ≤ (p + C) ^ C := by
    have : 0 ≤ (q + b) ^ b := by positivity
    linarith
  refine ⟨n, hn, hnc.trans (Real.exp_le_exp.mpr hqb), ?_⟩
  exact ⟨{
    observable := v
    unit := hvunit
    norm := hvnorm
    lipBound := K'
    lip_bound := hK'.trans (Real.exp_le_exp.mpr hqb)
    lipschitz := hvLip
    frequency := η
    height := fun i => (hη i).trans hpc
    vertical := hvphase
    integral := fun z _ hz => hint z hz }, rfl⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open CircleFourier
open scoped TensorProduct NNReal BigOperators

theorem exists_native_unit_vertical_completion (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) {w : σ → ℕ} (T : D.Niltest w)
      {p : ℝ}, 0 ≤ p → T.ComplexityLE p → T.normBound ≤ 1 →
      ∀ eta : L →ₗ[ℚ] ℚ,
      (∀ z, z ∈ D.filtration.realification.subgroup s → ∀ x,
        T.observable (z • x) =
          character ((realifyFunctional eta z.coord : ℝ) : CircleFourier.Circle) * T.observable x) →
      ∀ y : D.Space, Real.exp (-p) ≤ ‖T.observable y‖ →
      ∃ n : ℕ, 0 < n ∧ (n + 1 : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
      ∃ K : ℝ≥0, (K : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
      ∃ v : Fin (n + 1) → D.Space → ℂ,
        (∀ x, v 0 x = T.observable x / 2) ∧
        (∀ x, ∑ i, ‖v i x‖ ^ 2 = 1) ∧
        (∀ i x, ‖v i x‖ ≤ 1) ∧
        (letI := D.metricSpace; ∀ i, LipschitzWith K (v i)) ∧
        ∀ i z, z ∈ D.filtration.realification.subgroup s → ∀ x,
          v i (z • x) =
            character ((realifyFunctional eta z.coord : ℝ) : CircleFourier.Circle) * v i x := by
  obtain ⟨a, _, hfamily⟩ := exists_native_unit_vertical_family s
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (X + (X + Polynomial.C a) ^ a + 1)
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ _ _ _ _ d D w T p hp hT hnorm eta hvertical y hy
  let := D.metricSpace
  let P := (p + a) ^ a
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have htotal : p + P + 1 ≤ (p + C) ^ C := by
    simpa [X, P, Polynomial.eval₂_pow] using hbudget p hp
  obtain ⟨n, hn, hnc, K, hK, v, hvunit, hvnorm, hvLip, hvphase⟩ :=
    hfamily D T hp hT hnorm eta hvertical y hy
  let f (x : D.Space) := T.observable x / 2
  have htwoNorm : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
  have hf (x : D.Space) : ‖f x‖ ≤ 1 / 2 := by
    have hn' : (T.normBound : ℝ) ≤ (1 : ℝ) := by exact_mod_cast hnorm
    dsimp [f]
    rw [norm_div, htwoNorm]
    exact div_le_div_of_nonneg_right ((T.norm_le x).trans hn') (by norm_num)
  have hfLip : LipschitzWith T.lipBound f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (T.observable x / 2) (T.observable y / 2) ≤ _
    rw [dist_eq_norm, ← sub_div, norm_div, htwoNorm]
    have h := T.lipschitz.dist_le_mul x y
    rw [dist_eq_norm] at h
    linarith [norm_nonneg (T.observable x - T.observable y)]
  obtain ⟨u, hu0, huunit, hunorm, huLip, huphase⟩ :=
    exists_complex_unit_completion f v hf hfLip hvunit hvnorm hvLip
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hcount : (n : ℝ) + 1 ≤ Real.exp (P + 1) := by
    calc
      _ ≤ 2 * Real.exp P := by linarith [Real.one_le_exp hP]
      _ ≤ Real.exp 1 * Real.exp P := mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add, add_comm]
  have hsum : ((T.lipBound + K : ℝ≥0) : ℝ) ≤ Real.exp (p + P + 1) := by
    have hTlip : (T.lipBound : ℝ) ≤ Real.exp p := by
      linarith [Niltest.observable_budget hT, T.normBound.coe_nonneg]
    have ht := hTlip.trans (Real.exp_le_exp.mpr (show p ≤ p + P by linarith))
    have hk := hK.trans (Real.exp_le_exp.mpr (show (p + a) ^ a ≤ p + P by dsimp [P]; linarith))
    calc
      _ ≤ 2 * Real.exp (p + P) := by push_cast; linarith
      _ ≤ Real.exp 1 * Real.exp (p + P) := mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  refine ⟨n, hn, hcount.trans (Real.exp_le_exp.mpr (by linarith)),
    T.lipBound + K, hsum.trans (Real.exp_le_exp.mpr htotal), u, hu0, huunit, hunorm, huLip, ?_⟩
  intro i z hz x
  apply huphase (z • x) x _ (norm_character _) ?_ (fun j => hvphase j z hz x) i
  dsimp [f]
  rw [hvertical z hz]
  ring

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct

theorem exists_canonical_prescribed_unit_with_budget (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) {p : ℝ},
      0 ≤ p → D.GeometryComplexityLE p → ∀ η : L →ₗ[ℚ] ℚ,
      (∀ i, rationalLogHeight (η (D.basis i)) ≤ p) →
      (∀ z : D.filtration.Group, z ∈ D.lattice → ∃ n : ℤ, η z.coord = n) →
      ∀ q : ℝ, (p + C) ^ C ≤ q →
      letI := moduleTopology ℝ (ℝ ⊗[ℚ] L)
      letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] L) := IsModuleTopology.isTopologicalAddGroup ℝ _
      letI := realification_moduleTopology_t2 D.basis
      ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ Real.exp q ∧
        ∃ V : D.UnitVerticalObservable (D.filtration.realification.subgroup s) (Fin n)
          q, V.frequency = η := by
  obtain ⟨C, hC, hunit⟩ := exists_native_prescribed_unit s
  refine ⟨C, hC, ?_⟩
  intro L _ _ d D p hp hD η hη hint q hq
  let := moduleTopology ℝ (ℝ ⊗[ℚ] L)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] L) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 D.basis
  obtain ⟨n, hn, hnc, V, hV⟩ := hunit D hp hD η hη (D.realLattice_functional_integral η hint)
  exact ⟨n, hn, hnc.trans (Real.exp_le_exp.mpr hq), V.mono hq, hV⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct NNReal

theorem exists_prescribed_invariant_unit (s M : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {Γ L : Type*} [Group Γ] [Fintype Γ]
      [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) [MulAction Γ D.Space],
      Fintype.card Γ ≤ M → ∀ {p : ℝ}, 0 ≤ p → D.GeometryComplexityLE p →
      (letI := D.metricSpace; ∀ a : Γ,
        LipschitzWith ⟨Real.exp ((p + 3) ^ 2), (Real.exp_pos _).le⟩ (fun x : D.Space => a • x)) →
      (∀ (a : Γ) (z : D.RealGroup), z ∈ D.filtration.realification.subgroup s → ∀ x : D.Space,
        a • (z • x) = z • (a • x)) →
      ∀ η : L →ₗ[ℚ] ℚ, (∀ i, rationalLogHeight (η (D.basis i)) ≤ p) →
      (∀ z : D.RealGroup, z ∈ D.realLattice → ∃ n : ℤ, realifyFunctional η z.coord = n) →
      ∃ n : ℕ, 0 < n ∧
        (Fintype.card (SymmetricEvaluationIndex (Fintype.card Γ) (Fin n)) : ℝ) ≤
          Real.exp ((p + C) ^ C) ∧
      ∃ W : D.UnitVerticalObservable (D.filtration.realification.subgroup s)
          (SymmetricEvaluationIndex (Fintype.card Γ) (Fin n)) ((p + C) ^ C),
        W.frequency = Fintype.card Γ • η ∧
        ∀ (a : Γ) k x, W.observable k (a • x) = W.observable k x := by
  obtain ⟨a, _, hunit⟩ := exists_native_prescribed_unit s
  obtain ⟨b, _, hcost⟩ := exists_uniform_invariantVertical_cost M
  let X : Polynomial ℕ := Polynomial.X
  let R := X + (X + Polynomial.C a) ^ a + (X + 3) ^ 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((R + Polynomial.C b) ^ b)
  refine ⟨C, hC, ?_⟩
  intro Γ L _ _ _ _ _ _ _ _ d D _ hM p hp hD hact hcomm η hη hint
  let := D.metricSpace
  obtain ⟨n, hn, hnc, V, hV⟩ := hunit D hp hD η hη hint
  let P := (p + a) ^ a
  let r := p + P + (p + 3) ^ 2
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hPr : P ≤ r := by dsimp [r]; nlinarith [sq_nonneg (p + 3)]
  have hAr : (p + 3) ^ 2 ≤ r := by dsimp [r]; linarith
  let V' := V.mono hPr
  have hn' : (Fintype.card (Fin n) : ℝ) ≤ Real.exp r := by
    simpa only [Fintype.card_fin] using hnc.trans (Real.exp_le_exp.mpr hPr)
  obtain ⟨W, hW, hWinv, hWcard⟩ := V'.exists_invariant hr hn'
    ⟨Real.exp ((p + 3) ^ 2), (Real.exp_pos _).le⟩ (Real.exp_le_exp.mpr hAr) hact hcomm
  have htotal : invariantVerticalBudget (Fintype.card Γ) r ≤ (p + C) ^ C := by
    apply (hcost (Fintype.card Γ) hM r hr).trans
    simpa [R, X, r, P, Polynomial.eval₂_pow] using hbudget p hp
  refine ⟨n, hn, hWcard.trans (Real.exp_le_exp.mpr htotal), W.mono htotal, ?_, hWinv⟩
  change W.frequency = _
  rw [hW]
  change Fintype.card Γ • V.frequency = _
  rw [hV]

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SymmetricSquarefreeMonotonicity
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.UnitVerticalObservable

open CircleFourier
open scoped TensorProduct BigOperators NNReal

variable {L I : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype I] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {T : Subgroup D.RealGroup} {p : ℝ}

noncomputable def tensorPower (V : D.UnitVerticalObservable T I p) (n : ℕ) :
    D.UnitVerticalObservable T (Fin n → I) (p + n + 1) where
  observable a x := ∏ j, V.observable (a j) x
  unit x := by
    simp only [norm_prod, ← Finset.prod_pow]
    calc
      _ = ∏ _j : Fin n, ∑ a : I, ‖V.observable a x‖ ^ 2 := (Fintype.prod_sum _).symm
      _ = 1 := by simp only [V.unit, Finset.prod_const_one]
  norm a x := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => V.norm (a j) x)
  lipBound := n * V.lipBound
  lip_bound := by
    change (n : ℝ) * V.lipBound ≤ Real.exp (p + n + 1)
    calc
      _ ≤ Real.exp ((n : ℝ) + 1) * Real.exp p :=
        mul_le_mul (by linarith [Real.add_one_le_exp ((n : ℝ) + 1)]) V.lip_bound
          V.lipBound.coe_nonneg (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  lipschitz := by
    let := D.metricSpace
    intro a
    have h := bounded_lipschitz_fintype_prod (fun j x => V.observable (a j) x)
      (B := 1) le_rfl (fun j => V.lipschitz (a j)) (fun j x => V.norm (a j) x)
    simpa only [Fintype.card_fin, one_pow, mul_one] using h.2
  frequency := n • V.frequency
  height i := by
    simpa only [LinearMap.smul_apply, nsmul_eq_mul] using rationalLogHeight_nat_mul n (V.height i)
  vertical a z hz x := by
    simp only [V.vertical _ z hz x, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, realifyFunctional_nsmul, AddCircle.coe_nsmul, character_nsmul]
  integral z hz hL := by
    obtain ⟨m, hm⟩ := V.integral z hz hL
    refine ⟨(n : ℤ) * m, ?_⟩
    rw [realifyFunctional_nsmul, hm]
    simp only [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]

noncomputable def reindex {J : Type*} [Fintype J]
    (V : D.UnitVerticalObservable T I p) (e : I ≃ J) : D.UnitVerticalObservable T J p where
  observable j := V.observable (e.symm j)
  unit x := (e.symm.sum_comp (fun i => ‖V.observable i x‖ ^ 2)).trans (V.unit x)
  norm j := V.norm (e.symm j)
  lipBound := V.lipBound
  lip_bound := V.lip_bound
  lipschitz := fun j => V.lipschitz (e.symm j)
  frequency := V.frequency
  height := V.height
  vertical j := V.vertical (e.symm j)
  integral := V.integral

end Erdos3.RationalFilteredNilmanifold.UnitVerticalObservable

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped TensorProduct BigOperators

theorem exists_of_unit_data {σ I : Type*} {L : Type}
    [Fintype σ] [Fintype I] [LieRing L] [LieAlgebra ℚ L]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {t d : ℕ} {bound : σ → ℕ} (D : RationalFilteredNilmanifold L t d)
    (M : D.MultidegreeStructure bound) (hstep : t = ∑ i, bound i)
    {p : ℝ} (hM : M.ComplexityLE p)
    (g : M.filtration.realification.PolynomialOrbit)
    (V : D.UnitVerticalObservable (D.filtration.realification.subgroup t) I p)
    (hI : (Fintype.card I : ℝ) ≤ Real.exp p) :
    ∃ W : NativeMultidegreeNilcharacter bound p, ∃ e : I ≃ Fin W.outputDim,
      W.dim = d ∧ ∀ i x, W.eval (e i) x = V.observable i
        (QuotientGroup.mk (M.filtration.realification.polynomialOrbitEval x g)) := by
  classical
  subst hstep
  let V' : D.UnitVerticalObservable (M.realSubgroup bound) I p :=
    { V with
      vertical := fun i z hz x => V.vertical i z (M.realSubgroup_top ▸ hz) x
      integral := fun z hz hL => V.integral z (M.realSubgroup_top ▸ hz) hL }
  obtain ⟨i, _⟩ := exists_large_unit_coordinate
    (fun i => V.observable i (QuotientGroup.mk 1)) (V.unit _)
  let W : NativeMultidegreeNilcharacter bound p :=
    { L := L
      dim := d
      model := D
      multi := M
      complexity := hM
      orbit := g
      outputDim := Fintype.card I
      output_pos := Fintype.card_pos_iff.mpr ⟨i⟩
      output_bound := hI
      vertical := V'.reindex (Fintype.equivFin I) }
  refine ⟨W, Fintype.equivFin I, rfl, ?_⟩
  intro i x
  change V.observable ((Fintype.equivFin I).symm ((Fintype.equivFin I) i)) _ = _
  rw [Equiv.symm_apply_apply]

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

noncomputable def tensorIndexEquiv (d n : ℕ) : (Fin n → Fin d) ≃ Fin (d ^ n) :=
  Fintype.equivFinOfCardEq (by simp only [Fintype.card_fun, Fintype.card_fin])

noncomputable def tensorPowerBudget (n : ℕ) (p : ℝ) : ℝ := (n + 1) * (p + 1)

theorem tensorPowerBudget_bounds (n : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    p ≤ tensorPowerBudget n p ∧ p + n + 1 ≤ tensorPowerBudget n p ∧
      (n : ℝ) * p ≤ tensorPowerBudget n p := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  unfold tensorPowerBudget
  constructor
  · nlinarith [mul_nonneg hn hp]
  constructor <;> nlinarith [mul_nonneg hn hp]

namespace NativeMultidegreeNilcharacter

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff

variable {σ : Type*} [Fintype σ] {bound : σ → ℕ} {p : ℝ}
  (W : NativeMultidegreeNilcharacter bound p)

noncomputable def tensorPower (n : ℕ) : NativeMultidegreeNilcharacter bound (tensorPowerBudget n p) := by
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hb := tensorPowerBudget_bounds n hp
  exact {
    L := W.L
    dim := W.dim
    model := W.model
    multi := W.multi
    complexity := W.complexity.mono W.multi hb.1
    orbit := W.orbit
    outputDim := W.outputDim ^ n
    output_pos := pow_pos W.output_pos n
    output_bound := by
      simpa only [Nat.cast_pow] using
        (pow_le_pow_left₀ (Nat.cast_nonneg W.outputDim) W.output_bound n).trans
          (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr hb.2.2)
    vertical := ((W.vertical.tensorPower n).reindex (tensorIndexEquiv W.outputDim n)).mono hb.2.1 }

theorem tensorPower_eval (n : ℕ) (a : Fin (W.outputDim ^ n)) (x : σ → ℤ) :
    (W.tensorPower n).eval a x = ∏ j, W.eval ((tensorIndexEquiv W.outputDim n).symm a j) x := rfl

end NativeMultidegreeNilcharacter

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def tensorVector {σ I : Type*} (f : I → (σ → ℤ) → ℂ)
    (n : ℕ) (a : Fin n → I) (x : σ → ℤ) : ℂ := ∏ j, f (a j) x

theorem product_flatten {q n N : ℕ} (e : (Fin q × Fin n) ≃ Fin N)
    (f : Fin q → Fin n → ℂ) :
    (∏ i, ∏ j, f i j) = ∏ k, f (e.symm k).1 (e.symm k).2 := by
  calc
    _ = ∏ a : Fin q × Fin n, f a.1 a.2 := (Fintype.prod_prod_type (fun a => f a.1 a.2)).symm
    _ = _ := (e.symm.prod_comp (fun a => f a.1 a.2)).symm

noncomputable def rootTensorEquiv (q t : ℕ) (ht : 1 ≤ t) :
    (Fin q × Fin (q ^ (t - 1))) ≃ Fin (((q : ℤ) ^ t).natAbs) :=
  finProdFinEquiv.trans (finCongr (by
    have h : q * q ^ (t - 1) = q ^ t := by rw [← pow_succ', Nat.sub_add_cancel ht]
    simpa only [Int.natAbs_pow, Int.natAbs_natCast] using h))

noncomputable def rootTensorIndex (d q t : ℕ) (ht : 1 ≤ t)
    (a : Fin q → Fin (d ^ (q ^ (t - 1)))) : Fin (((q : ℤ) ^ t).natAbs) → Fin d :=
  fun k => (tensorIndexEquiv d (q ^ (t - 1))).symm
    (a ((rootTensorEquiv q t ht).symm k).1) ((rootTensorEquiv q t ht).symm k).2

theorem NativeMultidegreeNilcharacter.tensorPower_tensor_eval
    {σ : Type*} [Fintype σ] {bound : σ → ℕ} {p : ℝ}
    (W : NativeMultidegreeNilcharacter bound p) (q t : ℕ) (ht : 1 ≤ t)
    (a : Fin q → Fin (W.outputDim ^ (q ^ (t - 1)))) (x : σ → ℤ) :
    tensorVector (W.tensorPower (q ^ (t - 1))).eval q a x =
      signedTensorVector W.eval ((q : ℤ) ^ t) (rootTensorIndex W.outputDim q t ht a) x := by
  unfold tensorVector
  simp_rw [W.tensorPower_eval]
  have hnonneg : 0 ≤ (q : ℤ) ^ t := pow_nonneg (Int.natCast_nonneg q) _
  simp only [signedTensorVector, signedTensorProduct, ite_eq_right (not_lt.mpr hnonneg)]
  exact product_flatten (rootTensorEquiv q t ht) _

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem tensorVector_unit {σ I : Type*} [Fintype I] (f : I → (σ → ℤ) → ℂ)
    (hunit : ∀ x, ∑ i, ‖f i x‖ ^ 2 = 1) (n : ℕ) (x : σ → ℤ) :
    ∑ a : Fin n → I, ‖tensorVector f n a x‖ ^ 2 = 1 := by
  simp only [tensorVector, norm_prod, ← Finset.prod_pow]
  calc
    _ = ∏ _j : Fin n, ∑ i : I, ‖f i x‖ ^ 2 := (Fintype.prod_sum _).symm
    _ = 1 := by simp only [hunit, Finset.prod_const_one]

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open scoped TensorProduct

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound)
  [TopologicalSpace (ℝ ⊗[ℚ] M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1))]
  [T2Space (ℝ ⊗[ℚ] M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1))]

structure SymmetricSquarefreeUnitData (p : ℝ) (η : L →ₗ[ℚ] ℚ) (q : ℝ) where
  grid : ℕ
  grid_pos : 0 < grid
  stable : M.SquarefreeGridStable p grid
  complexity : (M.squarefreeModelMultidegree p grid grid_pos stable).ComplexityLE q
  coordinateCount : ℕ
  coordinateCount_pos : 0 < coordinateCount
  observable : (M.squarefreeModel p grid grid_pos stable).UnitVerticalObservable
    ((M.squarefreeModel p grid grid_pos stable).filtration.realification.subgroup
      (Fintype.card (ReplicatedIndex bound)))
    (SymmetricEvaluationIndex (Fintype.card (ReplicatedPermutation bound)) (Fin coordinateCount)) q
  frequency : observable.frequency = M.filtration.replicatedFrequency η
  invariant : ∀ (e : ReplicatedPermutation bound) k x,
    observable.observable k (M.squarefreeSpacePermute p grid grid_pos stable e x) =
      observable.observable k x
  dimension :
    (Fintype.card (SymmetricEvaluationIndex (Fintype.card (ReplicatedPermutation bound))
      (Fin coordinateCount)) : ℝ) ≤ Real.exp q

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open scoped TensorProduct BigOperators NNReal

variable {σ : Type} {L I : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L] [Fintype I]
  {s d r : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (M : D.MultidegreeStructure bound) {p q v : ℝ}
  [TopologicalSpace (ℝ ⊗[ℚ] M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1))]
  [T2Space (ℝ ⊗[ℚ] M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1))]
  (V : D.UnitVerticalObservable (D.filtration.realification.subgroup s) I v)
  (U : M.SymmetricSquarefreeUnitData p V.frequency q)
  (E : RationalFilteredNilmanifold
    (M.filtration.comparisonSubalgebra (fun j : ReplicatedIndex bound => j.1))
    (max s (Fintype.card (ReplicatedIndex bound))) r)
  (hEL : E.lattice = M.comparisonLattice p U.grid U.grid_pos U.stable)

noncomputable def comparisonVerticalProduct (ε : D.RealGroup)
    (a : Fin (multidegreeFactorial bound) → I)
    (k : SymmetricEvaluationIndex (Fintype.card (ReplicatedPermutation bound)) (Fin U.coordinateCount))
    (x : E.Space) : ℂ :=
  (V.tensorPower (multidegreeFactorial bound)).observable a
    (ε • M.comparisonFirstSpace p U.grid U.grid_pos U.stable E hEL x) *
  star (U.observable.observable k (M.comparisonSecondSpace p U.grid U.grid_pos U.stable E hEL x))

theorem comparisonVerticalProduct_norm (ε : D.RealGroup)
    (a : Fin (multidegreeFactorial bound) → I)
    (k : SymmetricEvaluationIndex (Fintype.card (ReplicatedPermutation bound)) (Fin U.coordinateCount))
    (x : E.Space) : ‖M.comparisonVerticalProduct V U E hEL ε a k x‖ ≤ 1 := by
  unfold comparisonVerticalProduct
  rw [norm_mul, norm_star]
  simpa only [mul_one] using mul_le_mul
    ((V.tensorPower (multidegreeFactorial bound)).norm a _) (U.observable.norm k _)
    (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open scoped TensorProduct BigOperators

theorem exists_controlled_symmetric_squarefree_unit (t : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
      {s d : ℕ} (D : RationalFilteredNilmanifold L s d) {bound : σ → ℕ}
      (M : D.MultidegreeStructure bound), (∑ i, bound i) = t →
      ∀ [TopologicalSpace (ℝ ⊗[ℚ] M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1))]
        [IsTopologicalAddGroup (ℝ ⊗[ℚ] M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1))]
        [ContinuousSMul ℝ (ℝ ⊗[ℚ] M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1))]
        [T2Space (ℝ ⊗[ℚ] M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1))]
        {p : ℝ}, M.ComplexityLE p → ∀ η : L →ₗ[ℚ] ℚ,
      (∀ i, rationalLogHeight (η (D.basis i)) ≤ p) →
      Nonempty (M.SymmetricSquarefreeUnitData (p + t.factorial + 1) η ((p + C) ^ C)) := by
  obtain ⟨a, _, hinvariant⟩ := exists_prescribed_invariant_unit t t.factorial
  obtain ⟨b, _, hfrequency⟩ := exists_squarefreeFrequency_cost t
  let X : Polynomial ℕ := Polynomial.X
  let Q := X + Polynomial.C t.factorial + 1
  let R := (Q + Polynomial.C b) ^ b
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (Q + R + (R + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ _ s d D bound M ht _ _ _ _ p hM η hη
  have hp : 0 ≤ p := (Nat.cast_nonneg d).trans hM.1.1
  let q := p + t.factorial + 1
  let m := Fintype.card (ReplicatedPermutation bound)
  have hm : 0 < m := Fintype.card_pos_iff.mpr ⟨1⟩
  have hmle : m ≤ t.factorial := by
    simpa only [ht] using replicatedPermutation_card_le bound
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := by dsimp [q]; linarith [Nat.cast_nonneg (α := ℝ) t.factorial]
  have hηdiv (i) : rationalLogHeight (dividedFrequency m η (D.basis i)) ≤ q := by
    apply (dividedFrequency_height m hm η (D.basis i) (hη i)).trans
    have hmr : (m : ℝ) ≤ t.factorial := by exact_mod_cast hmle
    dsimp [q]
    linarith
  obtain ⟨B, hB, hstable, hE, hηE, hint⟩ :=
    M.exists_controlled_replicated_frequency (hM.mono M hpq) (dividedFrequency m η) hηdiv
  rw [ht] at hE hηE
  let r := (q + b) ^ b
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hqr : squarefreeFrequencyModelBudget t q ≤ r := hfrequency q hq
  have hEr := hE.mono (M.squarefreeModelMultidegree q B hB hstable) hqr
  let E := M.squarefreeModel q B hB hstable
  let := M.squarefreeSpaceAction q B hB hstable
  have hstep : Fintype.card (ReplicatedIndex bound) = t := (replicatedIndex_card bound).trans ht
  rw [← hstep] at hinvariant
  obtain ⟨n, hn, hdim, W, hW, hWinv⟩ := hinvariant (Γ := ReplicatedPermutation bound) E
    (by simpa only [hstep] using hmle) hr hEr.1
    (fun e => M.squarefreeSpacePermute_lipschitz q B hB hstable hr hEr.1 e)
    (fun e z hz x => M.squarefreeSpacePermute_commutes_top q B hB hstable e z hz x)
    (M.filtration.replicatedFrequency (dividedFrequency m η)) (fun i => (hηE i).trans hqr) hint
  have htotal : q + r + (r + a) ^ a ≤ (p + C) ^ C := by
    simpa [Q, R, X, q, r, Polynomial.eval₂_pow] using hbudget p hp
  have hra : 0 ≤ (r + a) ^ a := by positivity
  have hrC : r ≤ (p + C) ^ C := by linarith
  have hWC : (r + a) ^ a ≤ (p + C) ^ C := by linarith
  refine ⟨{
    grid := B
    grid_pos := hB
    stable := hstable
    complexity := hEr.mono (M.squarefreeModelMultidegree q B hB hstable) hrC
    coordinateCount := n
    coordinateCount_pos := hn
    observable := W.mono hWC
    frequency := ?_
    invariant := hWinv
    dimension := hdim.trans (Real.exp_le_exp.mpr hWC) }⟩
  change W.frequency = M.filtration.replicatedFrequency η
  rw [hW]
  ext x
  simp only [LinearMap.smul_apply, nsmul_eq_mul, MultidegreeLieFiltration.replicatedFrequency_apply,
    dividedFrequency, smul_eq_mul]
  change (m : ℚ) * ((m : ℚ)⁻¹ * η _) = _
  rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hm.ne' : (m : ℚ) ≠ 0), one_mul]

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure.SymmetricSquarefreeUnitData

open scoped TensorProduct BigOperators

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  {M : D.MultidegreeStructure bound} {p q : ℝ} {η : L →ₗ[ℚ] ℚ}
  [TopologicalSpace (ℝ ⊗[ℚ] M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1))]
  [T2Space (ℝ ⊗[ℚ] M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1))]
  (U : M.SymmetricSquarefreeUnitData p η q)

noncomputable def eval (g : M.filtration.realification.PolynomialOrbit)
    (k : SymmetricEvaluationIndex (Fintype.card (ReplicatedPermutation bound)) (Fin U.coordinateCount))
    (x : ReplicatedIndex bound → ℤ) : ℂ :=
  U.observable.observable k (QuotientGroup.mk
    ((M.filtration.squarefreeMultidegreeFiltration (fun j : ReplicatedIndex bound => j.1)).realification.polynomialOrbitEval
      x (M.filtration.polarizeRealOrbit (fun j : ReplicatedIndex bound => j.1) g)))

theorem eval_permute (g : M.filtration.realification.PolynomialOrbit)
    (e : ReplicatedPermutation bound)
    (k : SymmetricEvaluationIndex (Fintype.card (ReplicatedPermutation bound)) (Fin U.coordinateCount))
    (x : ReplicatedIndex bound → ℤ) :
    U.eval g k (fun j => x ((replicatedPermutation bound e).symm j)) = U.eval g k x := by
  unfold eval
  rw [← M.filtration.polarizeRealOrbit_permute (fun j : ReplicatedIndex bound => j.1)
    g (replicatedPermutation bound e) (replicatedPermutation_block bound e) x]
  change U.observable.observable k (QuotientGroup.mk
    (M.squarefreeRealPermute p U.grid U.grid_pos U.stable e _)) = _
  rw [← M.squarefreeSpacePermute_mk]
  exact U.invariant e k _

theorem unit_eval (g : M.filtration.realification.PolynomialOrbit)
    (x : ReplicatedIndex bound → ℤ) : ∑ k, ‖U.eval g k x‖ ^ 2 = 1 :=
  U.observable.unit _

theorem norm_eval (g : M.filtration.realification.PolynomialOrbit)
    (k : SymmetricEvaluationIndex (Fintype.card (ReplicatedPermutation bound)) (Fin U.coordinateCount))
    (x : ReplicatedIndex bound → ℤ) : ‖U.eval g k x‖ ≤ 1 := U.observable.norm k _

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure.SymmetricSquarefreeUnitData

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure.SymmetricSquarefreeUnitData

open scoped TensorProduct

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  {M : D.MultidegreeStructure bound} {p q r : ℝ} {η : L →ₗ[ℚ] ℚ}
  [TopologicalSpace (ℝ ⊗[ℚ] M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1))]
  [T2Space (ℝ ⊗[ℚ] M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1))]

noncomputable def mono (U : M.SymmetricSquarefreeUnitData p η q) (hqr : q ≤ r) :
    M.SymmetricSquarefreeUnitData p η r := {
  U with
  complexity := U.complexity.mono _ hqr
  observable := U.observable.mono hqr
  dimension := U.dimension.trans (Real.exp_le_exp.mpr hqr) }

theorem mono_eval (U : M.SymmetricSquarefreeUnitData p η q) (hqr : q ≤ r)
    (g : M.filtration.realification.PolynomialOrbit)
    (k : SymmetricEvaluationIndex (Fintype.card (ReplicatedPermutation bound)) (Fin U.coordinateCount))
    (x : ReplicatedIndex bound → ℤ) : (U.mono hqr).eval g k x = U.eval g k x := rfl

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure.SymmetricSquarefreeUnitData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.NativeIntegerHalving
noncomputable section
namespace OAI

section

namespace Erdos3.NativeIntegerExpansion

open scoped TensorProduct BigOperators

attribute [local instance] NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

noncomputable def ofProduct {L M : Type} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
    {σ : Type*} {w : σ → ℕ} {s d e : ℕ} {p : ℝ}
    (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M s e)
    (T : D.Niltest w) (U : E.Niltest w)
    (hp : 2 ≤ p) (hT : T.ComplexityLE p) (hU : U.ComplexityLE p) :
    NativeIntegerExpansion w s (productNiltestBudget p)
      (fun x => T.eval x * U.eval x) := by
  have hp0 : 0 ≤ p := by linarith
  let K : Bool → Type := BoolLieFamily L M
  let dims : Bool → ℕ := fun b => Bool.rec e d b
  let models : ∀ b, RationalFilteredNilmanifold (K b) s (dims b) := fun b => by
    cases b
    · exact E
    · exact D
  let tests : ∀ b, (models b).Niltest w := fun b => by
    cases b
    · exact U
    · exact T
  have htests : ∀ b, (tests b).ComplexityLE p := by
    intro b
    cases b
    · exact hU
    · exact hT
  have hcard : (Fintype.card Bool : ℝ) ≤ p := by
    simpa only [Fintype.card_bool, Nat.cast_ofNat] using hp
  let : FiniteDimensional ℚ (∀ b, K b) :=
    (RationalFilteredNilmanifold.productFinBasis models).finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ b, K b))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ b, K b)) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (∀ b, K b)) :=
    realification_moduleTopology_t2 (RationalFilteredNilmanifold.productFinBasis models)
  let S := RationalFilteredNilmanifold.piNiltest models tests hp0 hcard htests
  have heval (x : σ → ℤ) : S.eval x =
      T.eval x * U.eval x := by
    change (RationalFilteredNilmanifold.piNiltest models tests hp0 hcard htests).eval
      x = _
    rw [RationalFilteredNilmanifold.piNiltest_eval, Fintype.prod_bool]
    rfl
  exact ofTest S
    (RationalFilteredNilmanifold.piNiltest_complexity models tests hp0 hcard htests)
    (fun x => (heval x).symm)

noncomputable def mul {σ : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {f g : (σ → ℤ) → ℂ}
    (E : NativeIntegerExpansion w s p f) (F : NativeIntegerExpansion w s p g)
    (hp : 2 ≤ p) :
    NativeIntegerExpansion w s (productNiltestBudget p + 2 * p) (fun x => f x * g x) := by
  let c : Fin E.count × Fin F.count → ℂ := fun ij => E.coefficient ij.1 * F.coefficient ij.2
  let v : Fin E.count × Fin F.count → (σ → ℤ) → ℂ := fun ij x =>
    (E.test ij.1).eval x * (F.test ij.2).eval x
  let R : ∀ ij, NativeIntegerExpansion w s (productNiltestBudget p) (v ij) :=
    fun ij => ofProduct (E.model ij.1) (F.model ij.2) (E.test ij.1) (F.test ij.2)
      hp (E.complexity ij.1) (F.complexity ij.2)
  have hexp : Real.exp p * Real.exp p = Real.exp (2 * p) := by
    rw [← Real.exp_add, two_mul]
  have hcard : (Fintype.card (Fin E.count × Fin F.count) : ℝ) ≤ Real.exp (2 * p) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    exact (mul_le_mul E.count_bound F.count_bound (Nat.cast_nonneg _) (Real.exp_nonneg _)).trans_eq hexp
  have hc : (∑ ij, ‖c ij‖) ≤ Real.exp (2 * p) := by
    calc
      _ = (∑ i, ‖E.coefficient i‖) * (∑ j, ‖F.coefficient j‖) := by
        simp only [c, norm_mul, Fintype.sum_prod_type, Finset.sum_mul_sum]
      _ ≤ Real.exp p * Real.exp p :=
        mul_le_mul E.cost F.cost (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Real.exp_nonneg _)
      _ = _ := hexp
  have heq : (fun x => ∑ ij, c ij * v ij x) = (fun x => f x * g x) := by
    funext x
    rw [E.eval x, F.eval x]
    simp only [c, v, Fintype.sum_prod_type, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  exact heq ▸ weightedSum R c (by linarith) hcard hc

end Erdos3.NativeIntegerExpansion

end

section

namespace Erdos3.NativeIntegerVectorEquivalence

open scoped BigOperators

theorem trans {σ J K M : Type*} [Fintype J] [Fintype K] [Fintype M]
    {s : ℕ} {p : ℝ}
    {chi : J → (σ → ℤ) → ℂ} {eta : K → (σ → ℤ) → ℂ} {psi : M → (σ → ℤ) → ℂ}
    (E : NativeIntegerVectorEquivalence s p chi eta) (F : NativeIntegerVectorEquivalence s p eta psi)
    (hunit : ∀ x, ∑ k, ‖eta k x‖ ^ 2 = 1) (hp : 2 ≤ p) :
    NativeIntegerVectorEquivalence s (productNiltestBudget p + 2 * p + p) chi psi := by
  classical
  have hp0 : 0 ≤ p := by linarith
  have hB : 0 ≤ productNiltestBudget p :=
    (sq_nonneg (p + 2)).trans (productNiltestBudget_geometry hp0)
  have hpq : p ≤ productNiltestBudget p + 2 * p + p := by linarith
  refine {
    left_dimension := E.left_dimension.trans (Real.exp_le_exp.mpr hpq)
    right_dimension := F.right_dimension.trans (Real.exp_le_exp.mpr hpq)
    expansion := ?_
  }
  intro j l
  let A : ∀ k, NativeIntegerExpansion (fun _ : σ => 1) s p (fun x => chi j x * star (eta k x)) :=
    fun k => Classical.choice (E.expansion j k)
  let B : ∀ k, NativeIntegerExpansion (fun _ : σ => 1) s p (fun x => eta k x * star (psi l x)) :=
    fun k => Classical.choice (F.expansion k l)
  let R := fun k => (A k).mul (B k) hp
  have hc : (∑ _ : K, ‖(1 : ℂ)‖) ≤ Real.exp p := by
    simpa only [norm_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      using E.right_dimension
  let S := NativeIntegerExpansion.weightedSum R (fun _ => 1) hp0 E.right_dimension hc
  have heq : (fun x => ∑ k, (1 : ℂ) *
      ((chi j x * star (eta k x)) * (eta k x * star (psi l x)))) =
      (fun x => chi j x * star (psi l x)) := by
    funext x
    calc
      _ = ∑ k, ((chi j x * star (psi l x)) * star (eta k x)) * eta k x := by
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := (complex_unit_vector_resolution (fun k => eta k x) (hunit x) _).symm
  exact ⟨heq ▸ S⟩

theorem exists_trans_budget :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ J K M : Type*} [Fintype J] [Fintype K] [Fintype M]
      {s : ℕ} {p : ℝ}
      {chi : J → (σ → ℤ) → ℂ} {eta : K → (σ → ℤ) → ℂ} {psi : M → (σ → ℤ) → ℂ},
      0 ≤ p → NativeIntegerVectorEquivalence s p chi eta → NativeIntegerVectorEquivalence s p eta psi →
      (∀ x, ∑ k, ‖eta k x‖ ^ 2 = 1) → NativeIntegerVectorEquivalence s ((p + C) ^ C) chi psi := by
  let Y : Polynomial ℕ := Polynomial.X + 2
  let P := (Y + 2) ^ 2 + Y + (Y + (Y ^ 2 + Y + 3) ^ 2) + Y ^ 2 + 4 + 2 * Y + Y
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro σ J K M _ _ _ s p chi eta psi hp E F hunit
  have hpq : p ≤ p + 2 := by linarith
  have hbudget : productNiltestBudget (p + 2) + 2 * (p + 2) + (p + 2) ≤ (p + C) ^ C := by
    simpa [P, Y, Polynomial.eval₂_pow, productNiltestBudget, productObservableLipBudget]
      using hbound p hp
  exact ((E.mono hpq).trans (F.mono hpq) hunit (by linarith)).mono hbudget

end Erdos3.NativeIntegerVectorEquivalence

end

section

namespace Erdos3.NativeIntegerExpansion

noncomputable def constOne {σ : Type*} (w : σ → ℕ) (s : ℕ) {p : ℝ} (hp : 2 ≤ p) :
    NativeIntegerExpansion w s p (fun _ => 1) :=
  ofTest (RationalFilteredNilmanifold.Niltest.const (RationalTorus.trivialNilmanifold s) w 1)
    (RationalTorus.trivialNilmanifold_const_one_complexity s w hp) (fun _ => rfl)

theorem exists_mul_budget :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ}
      {f g : (σ → ℤ) → ℂ}, 0 ≤ p →
      NativeIntegerExpansion w s p f → NativeIntegerExpansion w s p g →
      Nonempty (NativeIntegerExpansion w s ((p + C) ^ C) (fun x => f x * g x)) := by
  obtain ⟨a, _, ha⟩ := exists_productNiltestBudget_bound
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + 2 + Polynomial.C a) ^ a + 2 * (X + 2))
  refine ⟨C, hC, ?_⟩
  intro σ w s p f g hp E F
  have hpq : p ≤ p + 2 := by linarith
  have hcost : (p + 2 + a) ^ a + 2 * (p + 2) ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  have hbound : productNiltestBudget (p + 2) + 2 * (p + 2) ≤ (p + C) ^ C :=
    (add_le_add (ha _ (by linarith)) (le_refl _)).trans hcost
  exact ⟨(((E.mono hpq).mul (F.mono hpq) (by linarith)).mono hbound)⟩

end Erdos3.NativeIntegerExpansion

end

section

namespace Erdos3

theorem card_product_le_exp_two {A B : Type*} [Fintype A] [Fintype B] {p : ℝ}
    (ha : (Fintype.card A : ℝ) ≤ Real.exp p) (hb : (Fintype.card B : ℝ) ≤ Real.exp p) :
    (Fintype.card (A × B) : ℝ) ≤ Real.exp (2 * p) := by
  simp only [Fintype.card_prod, Nat.cast_mul]
  exact (mul_le_mul ha hb (Nat.cast_nonneg _) (Real.exp_nonneg _)).trans_eq
    (by rw [← Real.exp_add, two_mul])

theorem complex_tensor_cross_product (a b c d : ℂ) :
    (a * star b) * (c * star d) = (a * c) * star (b * d) := by
  simp only [star_mul]
  ring

noncomputable def NativeIntegerExpansion.tensorCrossProduct {σ : Type*} {s : ℕ} {p : ℝ}
    {f g h k : (σ → ℤ) → ℂ}
    (A : NativeIntegerExpansion (fun _ : σ => 1) s p (fun x => f x * star (h x)))
    (B : NativeIntegerExpansion (fun _ : σ => 1) s p (fun x => g x * star (k x)))
    (hp : 2 ≤ p) :
    NativeIntegerExpansion (fun _ : σ => 1) s (productNiltestBudget p + 2 * p)
      (fun x => (f x * g x) * star (h x * k x)) := by
  have heq : (fun x => (f x * star (h x)) * (g x * star (k x))) =
      (fun x => (f x * g x) * star (h x * k x)) :=
    funext (fun x => complex_tensor_cross_product (f x) (h x) (g x) (k x))
  exact heq ▸ A.mul B hp

namespace NativeIntegerVectorEquivalence

theorem tensor {σ J K L M : Type*} [Fintype J] [Fintype K] [Fintype L] [Fintype M]
    {s : ℕ} {p : ℝ} {chi : J → (σ → ℤ) → ℂ} {eta : K → (σ → ℤ) → ℂ}
    {psi : L → (σ → ℤ) → ℂ} {phi : M → (σ → ℤ) → ℂ}
    (E : NativeIntegerVectorEquivalence s p chi eta)
    (F : NativeIntegerVectorEquivalence s p psi phi) (hp : 2 ≤ p) :
    NativeIntegerVectorEquivalence s (productNiltestBudget p + 2 * p)
      (fun jl : J × L => fun x => chi jl.1 x * psi jl.2 x)
      (fun km : K × M => fun x => eta km.1 x * phi km.2 x) := by
  have hp0 : 0 ≤ p := by linarith
  have hB : 0 ≤ productNiltestBudget p :=
    (sq_nonneg (p + 2)).trans (productNiltestBudget_geometry hp0)
  have hcost : Real.exp (2 * p) ≤ Real.exp (productNiltestBudget p + 2 * p) :=
    Real.exp_le_exp.mpr (le_add_of_nonneg_left hB)
  refine ⟨(card_product_le_exp_two E.left_dimension F.left_dimension).trans hcost,
    (card_product_le_exp_two E.right_dimension F.right_dimension).trans hcost, ?_⟩
  intro jl km
  obtain ⟨A⟩ := E.expansion jl.1 km.1
  obtain ⟨B⟩ := F.expansion jl.2 km.2
  exact ⟨A.tensorCrossProduct B hp⟩

theorem exists_tensor_budget :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ J K L M : Type*}
      [Fintype J] [Fintype K] [Fintype L] [Fintype M] {s : ℕ} {p : ℝ}
      {chi : J → (σ → ℤ) → ℂ} {eta : K → (σ → ℤ) → ℂ}
      {psi : L → (σ → ℤ) → ℂ} {phi : M → (σ → ℤ) → ℂ},
      0 ≤ p → NativeIntegerVectorEquivalence s p chi eta →
      NativeIntegerVectorEquivalence s p psi phi →
      NativeIntegerVectorEquivalence s ((p + C) ^ C)
        (fun jl : J × L => fun x => chi jl.1 x * psi jl.2 x)
        (fun km : K × M => fun x => eta km.1 x * phi km.2 x) := by
  obtain ⟨a, _, ha⟩ := exists_productNiltestBudget_bound
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + 2 + Polynomial.C a) ^ a + 2 * (X + 2))
  refine ⟨C, hC, ?_⟩
  intro σ J K L M _ _ _ _ s p chi eta psi phi hp E F
  have hpq : p ≤ p + 2 := by linarith
  have hcost : (p + 2 + a) ^ a + 2 * (p + 2) ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  have hbound : productNiltestBudget (p + 2) + 2 * (p + 2) ≤ (p + C) ^ C :=
    (add_le_add (ha _ (by linarith)) (le_refl _)).trans hcost
  exact ((E.mono hpq).tensor (F.mono hpq) (by linarith)).mono hbound

end NativeIntegerVectorEquivalence

end Erdos3

end

section

namespace Erdos3.NativeIntegerExpansion

open scoped BigOperators

theorem exists_fin_prod_budget (n : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ}
      (f : Fin n → (σ → ℤ) → ℂ), 0 ≤ p →
      (∀ i, Nonempty (NativeIntegerExpansion w s p (f i))) →
      Nonempty (NativeIntegerExpansion w s ((p + C) ^ C) (fun x => ∏ i, f i x)) := by
  induction n with
  | zero =>
    obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (Polynomial.X + 2)
    refine ⟨C, hC, ?_⟩
    intro σ w s p f hp _
    have hcost : p + 2 ≤ (p + C) ^ C := by simpa using hbudget p hp
    exact ⟨by simpa using (constOne w s (by linarith : 2 ≤ p + 2)).mono hcost⟩
  | succ n ih =>
    obtain ⟨A, _, hprod⟩ := ih
    obtain ⟨B, _, hmul⟩ := exists_mul_budget
    let X : Polynomial ℕ := Polynomial.X
    let T := X + (X + Polynomial.C A) ^ A
    obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((T + Polynomial.C B) ^ B)
    refine ⟨C, hC, ?_⟩
    intro σ w s p f hp hf
    let t := p + (p + A) ^ A
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have hpt : p ≤ t := le_add_of_nonneg_right (by positivity)
    have hAt : (p + A) ^ A ≤ t := le_add_of_nonneg_left hp
    obtain ⟨tail⟩ := hprod (fun i => f i.succ) hp (fun i => hf i.succ)
    obtain ⟨H⟩ := hmul ht ((Classical.choice (hf 0)).mono hpt) (tail.mono hAt)
    have hcost : (t + B) ^ B ≤ (p + C) ^ C := by
      simpa [X, T, t, Polynomial.eval₂_pow] using hbudget p hp
    exact ⟨by simpa only [Fin.prod_univ_succ] using H.mono hcost⟩

end Erdos3.NativeIntegerExpansion

end

section

namespace Erdos3.NativeIntegerVectorEquivalence

open scoped BigOperators

theorem exists_cancel_left_tensor_budget :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ I J K L : Type*}
      [Fintype I] [Fintype J] [Fintype K] [Fintype L] {s : ℕ} {p : ℝ}
      {a : I → (σ → ℤ) → ℂ} {b : J → (σ → ℤ) → ℂ}
      {c : K → (σ → ℤ) → ℂ} {d : L → (σ → ℤ) → ℂ},
      0 ≤ p → NativeIntegerVectorEquivalence s p a b →
      NativeIntegerVectorEquivalence s p c (fun jl : J × L => fun x => b jl.1 x * d jl.2 x) →
      (∀ x, ∑ j, ‖b j x‖ ^ 2 = 1) → (Fintype.card L : ℝ) ≤ Real.exp p →
      NativeIntegerVectorEquivalence s ((p + C) ^ C)
        (fun ik : I × K => fun x => a ik.1 x * star (c ik.2 x)) (fun l x => star (d l x)) := by
  obtain ⟨A, _, hmul⟩ := NativeIntegerExpansion.exists_mul_budget
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((X + Polynomial.C A) ^ A + 3 * X + 2)
  refine ⟨C, hC, ?_⟩
  intro σ I J K L _ _ _ _ s p a b c d hp E F hunit hdim
  have hcost : (p + A) ^ A + 3 * p + 2 ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  have hpow : 0 ≤ (p + A) ^ A := by positivity
  have hpC : p ≤ (p + C) ^ C := by linarith
  have htwo : 2 * p ≤ (p + C) ^ C := by linarith
  have hsumCost : (p + A) ^ A + p ≤ (p + C) ^ C := by linarith
  refine ⟨(card_product_le_exp_two E.left_dimension F.left_dimension).trans
    (Real.exp_le_exp.mpr htwo), hdim.trans (Real.exp_le_exp.mpr hpC), ?_⟩
  intro ik l
  let term (j : J) (x : σ → ℤ) :=
    (a ik.1 x * star (b j x)) * star (c ik.2 x * star (b j x * d l x))
  have hterm (j : J) : Nonempty (NativeIntegerExpansion (fun _ : σ => 1) s ((p + A) ^ A) (term j)) :=
    hmul hp (Classical.choice (E.expansion ik.1 j)) (Classical.choice (F.expansion ik.2 (j, l))).conjugate
  have hcoeff : (∑ _j : J, ‖(1 : ℂ)‖) ≤ Real.exp p := by simpa using E.right_dimension
  have S := (NativeIntegerExpansion.weightedSum (fun j => Classical.choice (hterm j))
    (fun _ => (1 : ℂ)) hp E.right_dimension hcoeff).mono hsumCost
  have heq : (fun x => ∑ j : J, (1 : ℂ) * term j x) =
      (fun x => (a ik.1 x * star (c ik.2 x)) * star (star (d l x))) := by
    funext x
    simp only [one_mul, star_star]
    calc
      _ = (∑ j : J, (a ik.1 x * star (b j x)) * b j x) * (star (c ik.2 x) * d l x) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        simp only [term, star_mul, star_star]
        ring
      _ = _ := by
        rw [← complex_unit_vector_resolution (fun j => b j x) (hunit x) (a ik.1 x)]
        ring
  exact ⟨heq ▸ S⟩

end Erdos3.NativeIntegerVectorEquivalence

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

theorem RationalTorus.residueNiltest_eval {q : ℕ} [NeZero q] (j : ZMod q) (n : ℤ) :
    (residueNiltest j).eval (fun _ : Unit => n) = if (n : ZMod q) = j then 1 else 0 := by
  classical
  unfold residueNiltest realAffineNiltest
  rw [affineNiltest_eval]
  simp only [reindexedRealObservable, Equiv.refl_apply,
    Finset.univ_unique, Finset.sum_singleton, Pi.add_apply, Pi.smul_apply,
    zero_add, smul_eq_mul, mul_one_div]
  rw [← ZMod.toAddCircle_intCast, CircleFourier.residueCutoff_at_grid]
  split_ifs <;> rfl

theorem exists_coordinate_residue_expansion {σ : Type*} [Fintype σ]
    {q : ℕ} [NeZero q] (k : σ) (j : ZMod q) {p : ℝ}
    (hp : 0 ≤ p) (hq : (q : ℝ) ≤ Real.exp p) :
    Nonempty (NativeIntegerExpansion (fun _ : σ => 1) 1 (p + 2)
      (fun x => if (x k : ZMod q) = j then 1 else 0)) := by
  let T := RationalTorus.residueNiltest j
  let a : (σ → ℤ) →+ ℤ := { toFun := fun x => x k, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let U := T.linearPullbackHom (fun _ : Unit => a)
  refine ⟨NativeIntegerExpansion.ofTest U (RationalTorus.residueNiltest_complexity j hp hq) ?_⟩
  intro x
  rw [RationalFilteredNilmanifold.Niltest.eval_linearPullbackHom]
  exact (RationalTorus.residueNiltest_eval j (x k)).symm

noncomputable def pairParityIndicator (r : Fin 2 → ZMod 2) (x : Fin 2 → ℤ) : ℂ :=
  if (fun i => (x i : ZMod 2)) = r then 1 else 0

theorem pairParityIndicator_product (r : Fin 2 → ZMod 2) (x : Fin 2 → ℤ) :
    pairParityIndicator r x =
      (if (x 0 : ZMod 2) = r 0 then 1 else 0) *
        (if (x 1 : ZMod 2) = r 1 then 1 else 0) := by
  classical
  have heq : (fun i => (x i : ZMod 2)) = r ↔ (x 0 : ZMod 2) = r 0 ∧ (x 1 : ZMod 2) = r 1 := by
    constructor
    · intro h
      exact ⟨congrFun h 0, congrFun h 1⟩
    · rintro ⟨h0, h1⟩
      funext i
      fin_cases i <;> assumption
  unfold pairParityIndicator
  simp only [heq]
  split_ifs <;> simp_all

theorem exists_pairParityIndicator_expansion :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ r : Fin 2 → ZMod 2,
      Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 (C : ℝ) (pairParityIndicator r)) := by
  obtain ⟨A, hA, hmul⟩ := NativeIntegerExpansion.exists_mul_budget
  refine ⟨(4 + A) ^ A + 2, by omega, ?_⟩
  intro r
  have htwo : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  obtain ⟨E0⟩ := exists_coordinate_residue_expansion (σ := Fin 2) 0 (r 0) (by norm_num : (0 : ℝ) ≤ 2) htwo
  obtain ⟨E1⟩ := exists_coordinate_residue_expansion (σ := Fin 2) 1 (r 1) (by norm_num : (0 : ℝ) ≤ 2) htwo
  obtain ⟨E⟩ := hmul (by norm_num : (0 : ℝ) ≤ 2 + 2) E0 E1
  have hb : ((2 : ℝ) + 2 + A) ^ A ≤ (((4 + A) ^ A + 2 : ℕ) : ℝ) := by
    push_cast
    norm_num
  have heq : (fun x => (if (x 0 : ZMod 2) = r 0 then (1 : ℂ) else 0) *
      (if (x 1 : ZMod 2) = r 1 then 1 else 0)) = pairParityIndicator r := by
    funext x
    exact (pairParityIndicator_product r x).symm
  rw [heq] at E
  exact ⟨E.mono hb⟩

end Erdos3

end

section

namespace Erdos3.NativeIntegerVectorEquivalence

open scoped BigOperators

theorem exists_tensor_power_budget (n : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ I J : Type*} [Fintype I] [Fintype J] {s : ℕ} {p : ℝ}
      {f : I → (σ → ℤ) → ℂ} {g : J → (σ → ℤ) → ℂ},
      0 ≤ p → NativeIntegerVectorEquivalence s p f g →
      NativeIntegerVectorEquivalence s ((p + C) ^ C) (tensorVector f n) (tensorVector g n) := by
  obtain ⟨A, _, hprod⟩ := NativeIntegerExpansion.exists_fin_prod_budget n
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + Polynomial.C A) ^ A + Polynomial.C n * X)
  refine ⟨C, hC, ?_⟩
  intro σ I J _ _ s p f g hp E
  have hsum : (p + A) ^ A + n * p ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  have hcost : (p + A) ^ A ≤ (p + C) ^ C := by
    have hn : 0 ≤ (n : ℝ) * p := mul_nonneg (Nat.cast_nonneg _) hp
    linarith
  have hnp : (n : ℝ) * p ≤ (p + C) ^ C := by
    have ha : 0 ≤ (p + A) ^ A := by positivity
    linarith
  have hI : (Fintype.card (Fin n → I) : ℝ) ≤ Real.exp ((p + C) ^ C) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    calc
      _ ≤ (Real.exp p) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg _) E.left_dimension n
      _ = Real.exp ((n : ℝ) * p) := (Real.exp_nat_mul p n).symm
      _ ≤ _ := Real.exp_le_exp.mpr hnp
  have hJ : (Fintype.card (Fin n → J) : ℝ) ≤ Real.exp ((p + C) ^ C) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    calc
      _ ≤ (Real.exp p) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg _) E.right_dimension n
      _ = Real.exp ((n : ℝ) * p) := (Real.exp_nat_mul p n).symm
      _ ≤ _ := Real.exp_le_exp.mpr hnp
  refine ⟨hI, hJ, ?_⟩
  intro a b
  obtain ⟨F⟩ := hprod (fun k x => f (a k) x * star (g (b k) x)) hp
    (fun k => E.expansion (a k) (b k))
  have heq : (fun x => ∏ k, f (a k) x * star (g (b k) x)) =
      (fun x => tensorVector f n a x * star (tensorVector g n b x)) := by
    funext x
    simp only [tensorVector, Finset.prod_mul_distrib, star_prod]
  exact ⟨heq ▸ F.mono hcost⟩

end Erdos3.NativeIntegerVectorEquivalence

end

section

namespace Erdos3.NativeIntegerExpansion

open scoped BigOperators

theorem exists_halving_expansion :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ} {f : (Fin 2 → ℤ) → ℂ}, 0 ≤ p →
      NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 p f →
      Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 ((p + C) ^ C)
        (fun x => f (fun i => x i / 2))) := by
  obtain ⟨A, hA, hparity⟩ := exists_pairParityIndicator_expansion
  obtain ⟨B, _, hmul⟩ := exists_mul_budget
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + Polynomial.C A + 2 + Polynomial.C B) ^ B + 2)
  refine ⟨C, hC, ?_⟩
  intro p f hp E
  classical
  let t : ℝ := p + A + 2
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hpt : p ≤ t := by dsimp [t]; have := Nat.cast_nonneg (α := ℝ) A; linarith
  have hAt : (A : ℝ) ≤ t := by dsimp [t]; linarith
  let P (r : Fin 2 → ZMod 2) := halvingPolynomial (fun i => ((r i).val : ℤ))
  have hP (r : Fin 2 → ZMod 2) (i : Fin 2) :
      P r i ∈ weightedSupportLE (fun _ : Fin 2 => 1) 1 := halvingPolynomial_support _ i
  let F (r : Fin 2 → ZMod 2) := E.substitutedValue (P r) (hP r)
  have hF (r : Fin 2 → ZMod 2) : Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1
      ((t + B) ^ B) (fun x => pairParityIndicator r x * F r x)) :=
    hmul ht ((Classical.choice (hparity r)).mono hAt)
      ((E.substituteExpansion (P r) (hP r)).mono hpt)
  have hc : (Fintype.card (Fin 2 → ZMod 2) : ℝ) ≤ Real.exp 2 := by
    norm_num only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hh := Real.add_one_le_exp (1 : ℝ)
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have hcost : (∑ _ : Fin 2 → ZMod 2, ‖(1 : ℂ)‖) ≤ Real.exp 2 := by simpa using hc
  let S := weightedSum (fun r => Classical.choice (hF r)) (fun _ => 1)
    (by norm_num : (0 : ℝ) ≤ 2) hc hcost
  have heq : (fun x => ∑ r : Fin 2 → ZMod 2, (1 : ℂ) * (pairParityIndicator r x * F r x)) =
      (fun x => f (fun i => x i / 2)) := by
    funext x
    let r : Fin 2 → ZMod 2 := fun i => (x i : ZMod 2)
    rw [Finset.sum_eq_single r]
    · simp only [pairParityIndicator, r, ite_true, one_mul]
      apply E.substitutedValue_eq (P r) (hP r) x (fun i => x i / 2)
      exact halvingPolynomial_eval _ x (fun i => (ZMod.val_intCast (x i)).symm)
    · intro a _ ha
      have hne : (fun i => (x i : ZMod 2)) ≠ a := fun h => ha h.symm
      simp only [pairParityIndicator, hne, ite_false, zero_mul, mul_zero]
    · simp
  have hb : (t + B) ^ B + 2 ≤ (p + C) ^ C := by
    simpa [t, X, Polynomial.eval₂_pow] using hbudget p hp
  rw [heq] at S
  exact ⟨S.mono hb⟩

end Erdos3.NativeIntegerExpansion

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PositiveWeightedExpansion
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct BigOperators

theorem exists_positive_weighted_expansion :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ : Type} [Fintype σ] {s N : ℕ} [NeZero N]
      {p : ℝ} {L : Type} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} {D : RationalFilteredNilmanifold L s d}
      (T : D.Niltest (fun _ : σ => 1)), 0 ≤ p → (Fintype.card σ : ℝ) ≤ p →
      T.ComplexityLE p → ∀ f : σ → ZMod N → ℝ,
      (∀ i, PositiveCyclicNiltest.{0} s N p (f i)) →
      ∃ g : (σ → ℤ) → ℂ,
        Nonempty (NativeIntegerExpansion (fun _ : σ => 1) s ((p + C) ^ C) g) ∧
        ∀ x : σ → ZMod N, g (fun i => ((x i).val : ℤ)) =
          (∏ i, (f i (x i) : ℂ)) * T.evalCyclic N x := by
  obtain ⟨A, _, hprod⟩ := exists_productNiltestBudget_bound
  obtain ⟨B, _, hmul⟩ := NativeIntegerExpansion.exists_mul_budget
  let X : Polynomial ℕ := Polynomial.X
  let Y := X + (X + 2) ^ 2 + 3
  let Q := (Y + Polynomial.C A) ^ A + X + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((Q + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro σ _ s N _ p L _ _ _ _ _ _ d D T hp hσ hT f hf
  have hp' : 0 ≤ raisedNiltestBudget p := hp.trans (le_raisedNiltestBudget p)
  let q := (raisedNiltestBudget p + A) ^ A + p + 2
  have hpower : 0 ≤ (raisedNiltestBudget p + A) ^ A := by positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := by dsimp [q]; linarith
  have hweight : productNiltestBudget (raisedNiltestBudget p) ≤ q := by
    exact (hprod _ hp').trans (by dsimp [q]; linarith)
  have hqC : (q + B) ^ B ≤ (p + C) ^ C := by
    simpa [Q, Y, X, q, raisedNiltestBudget, Polynomial.eval₂_pow] using hbudget p hp
  obtain ⟨g, ⟨E⟩, he⟩ := exists_positive_coordinate_product hp hσ hf
  let F := NativeIntegerExpansion.ofTest T hT (fun _ => rfl)
  obtain ⟨G⟩ := hmul hq (E.mono hweight) (F.mono hpq)
  refine ⟨fun x => g x * T.eval x, ⟨G.mono hqC⟩, ?_⟩
  intro x
  change g (fun i => ((x i).val : ℤ)) * T.evalCyclic N x = _
  rw [he]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.PositivePartitionIntegerExpansion
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem exists_positive_weighted_integer_expansion :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ : Type} [Fintype σ] {s N : ℕ} [NeZero N]
      {p : ℝ} {f : (σ → ℤ) → ℂ}
      (_E : NativeIntegerExpansion (fun _ : σ => 1) s p f),
      0 ≤ p → (Fintype.card σ : ℝ) ≤ p → ∀ w : σ → ZMod N → ℝ,
      (∀ i, PositiveCyclicNiltest.{0} s N p (w i)) →
      ∃ g : (σ → ℤ) → ℂ,
        Nonempty (NativeIntegerExpansion (fun _ : σ => 1) s ((p + C) ^ C) g) ∧
        ∀ x : σ → ZMod N, g (fun i => ((x i).val : ℤ)) =
          (∏ i, (w i (x i) : ℂ)) * f (fun i => ((x i).val : ℤ)) := by
  obtain ⟨A, _, hprod⟩ := exists_productNiltestBudget_bound
  obtain ⟨B, _, hmul⟩ := NativeIntegerExpansion.exists_mul_budget
  let X : Polynomial ℕ := Polynomial.X
  let Y := X + (X + 2) ^ 2 + 3
  let Q := (Y + Polynomial.C A) ^ A + X + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((Q + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro σ _ s N _ p f E hp hσ w hw
  have hp' : 0 ≤ raisedNiltestBudget p := hp.trans (le_raisedNiltestBudget p)
  let q := (raisedNiltestBudget p + A) ^ A + p + 2
  have hpower : 0 ≤ (raisedNiltestBudget p + A) ^ A := by positivity
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hpq : p ≤ q := by dsimp only [q]; linarith only [hpower]
  have hweight : productNiltestBudget (raisedNiltestBudget p) ≤ q :=
    (hprod _ hp').trans (by dsimp only [q]; linarith only [hp])
  have hqC : (q + B) ^ B ≤ (p + C) ^ C := by
    simpa [Q, Y, X, q, raisedNiltestBudget, Polynomial.eval₂_pow] using hbudget p hp
  obtain ⟨g, ⟨W⟩, he⟩ := exists_positive_coordinate_product hp hσ hw
  obtain ⟨G⟩ := hmul hq (W.mono hweight) (E.mono hpq)
  refine ⟨fun x => g x * f x, ⟨G.mono hqC⟩, ?_⟩
  intro x
  exact congrArg (fun z : ℂ => z * f (fun i => ((x i).val : ℤ))) (he x)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_positive_partition_integer_expansion :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ : Type} {I J : Type*} [Fintype σ] [Fintype I]
      {s N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p → (Fintype.card σ : ℝ) ≤ p →
      (Fintype.card I : ℝ) ≤ Real.exp p →
      ∀ (w : I → σ → ZMod N → ℝ) (v : I → J → (σ → ℤ) → ℂ),
        (∀ i k, PositiveCyclicNiltest.{0} s N p (w i k)) →
        (∀ i j, Nonempty (NativeIntegerExpansion (fun _ : σ => 1) s p (v i j))) →
        ∃ F : J → (σ → ℤ) → ℂ,
          (∀ j, Nonempty (NativeIntegerExpansion (fun _ : σ => 1) s ((p + C) ^ C) (F j))) ∧
          ∀ j (x : σ → ZMod N), F j (fun k => ((x k).val : ℤ)) =
            ∑ i, ((∏ k, w i k (x k) : ℝ) : ℂ) * v i j (fun k => ((x k).val : ℤ)) := by
  obtain ⟨A, _, hweighted⟩ := exists_positive_weighted_integer_expansion
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((X + Polynomial.C A) ^ A + X)
  refine ⟨C, hC, ?_⟩
  intro σ I J _ _ s N _ p hp hσ hI w v hw hv
  classical
  have hfamily (i : I) (j : J) : ∃ g : (σ → ℤ) → ℂ,
      Nonempty (NativeIntegerExpansion (fun _ : σ => 1) s ((p + A) ^ A) g) ∧
      ∀ x : σ → ZMod N, g (fun k => ((x k).val : ℤ)) =
        ((∏ k, w i k (x k) : ℝ) : ℂ) * v i j (fun k => ((x k).val : ℤ)) := by
    obtain ⟨g, hg, he⟩ := hweighted (Classical.choice (hv i j)) hp hσ (w i) (hw i)
    exact ⟨g, hg, fun x => by simpa only [Complex.ofReal_prod] using he x⟩
  choose g hg he using hfamily
  let F := fun (j : J) (x : σ → ℤ) => ∑ i, g i j x
  have hcost : (p + A) ^ A + p ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  refine ⟨F, ?_, ?_⟩
  · intro j
    have hc : (∑ _i : I, ‖(1 : ℂ)‖) ≤ Real.exp p := by simpa using hI
    exact ⟨by simpa only [F, one_mul] using
      ((NativeIntegerExpansion.weightedSum (fun i => Classical.choice (hg i j))
        (fun _ => 1) hp hI hc).mono hcost)⟩
  · intro j x
    exact Finset.sum_congr rfl (fun i _ => he i j x)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeBoundedVariablePatchExpansion
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {α : Type*} [Fintype α] {κ X : α → Type*}
  (ψ : ∀ a, κ a → X a → ℝ)

noncomputable def productPartitionWeight (j : ∀ a, κ a) (x : ∀ a, X a) : ℝ :=
  ∏ a, ψ a (j a) (x a)

theorem productPartitionWeight_nonneg (hψ : ∀ a j x, 0 ≤ ψ a j x)
    (j : ∀ a, κ a) (x : ∀ a, X a) : 0 ≤ productPartitionWeight ψ j x :=
  Finset.prod_nonneg (fun a _ => hψ a (j a) (x a))

theorem productPartitionWeight_pos_coordinate (hψ : ∀ a j x, 0 ≤ ψ a j x)
    (j : ∀ a, κ a) (x : ∀ a, X a) (hx : 0 < productPartitionWeight ψ j x) (a : α) :
    0 < ψ a (j a) (x a) := by
  classical
  apply lt_of_le_of_ne (hψ a (j a) (x a))
  intro hz
  have hw : productPartitionWeight ψ j x = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ a) hz.symm
  linarith

variable [DecidableEq α] [∀ a, Fintype (κ a)]

theorem sum_productPartitionWeight (hsum : ∀ a x, ∑ j, ψ a j x = 1) (x : ∀ a, X a) :
    ∑ j, productPartitionWeight ψ j x = 1 := by
  unfold productPartitionWeight
  rw [← Fintype.prod_sum (fun a j => ψ a j (x a))]
  simp only [hsum, Finset.prod_const_one]

variable [∀ a, PseudoMetricSpace (X a)]

omit [DecidableEq α] [∀ a, Fintype (κ a)] in
theorem productPartitionWeight_diameter {rho : ℝ} (hrho : 0 ≤ rho)
    (hψ : ∀ a j x, 0 ≤ ψ a j x)
    (hdiam : ∀ a j x y, 0 < ψ a j x → 0 < ψ a j y → dist x y ≤ rho)
    (j : ∀ a, κ a) (x y : ∀ a, X a)
    (hx : 0 < productPartitionWeight ψ j x) (hy : 0 < productPartitionWeight ψ j y) :
    dist x y ≤ rho := by
  apply (dist_pi_le_iff hrho).mpr
  intro a
  exact hdiam a (j a) (x a) (y a)
    (productPartitionWeight_pos_coordinate ψ hψ j x hx a)
    (productPartitionWeight_pos_coordinate ψ hψ j y hy a)

end Erdos3

end

section

namespace Erdos3

open scoped NNReal BigOperators

noncomputable def intervalTensorWeight {S : Type*} [Fintype S] (B r : ℝ)
    (k : S → Fin (intervalSiteCount B r)) (x : S → ℝ) : ℝ :=
  ∏ i, intervalSiteWeight B r (k i) (x i)

noncomputable def intervalTensorApprox {S : Type*} [Fintype S] [DecidableEq S]
    (B r : ℝ) (F : (S → ℝ) → ℂ) (x : S → ℝ) : ℂ :=
  ∑ k : S → Fin (intervalSiteCount B r),
    (intervalTensorWeight B r k x : ℂ) * F (fun i => intervalSiteCenter B r (k i))

theorem intervalTensorWeight_nonneg {S : Type*} [Fintype S] (B : ℝ) {r : ℝ} (hr : 0 < r)
    (k : S → Fin (intervalSiteCount B r)) (x : S → ℝ) : 0 ≤ intervalTensorWeight B r k x :=
  Finset.prod_nonneg (fun i _ => (intervalSiteWeight_range B hr (k i) (x i)).1)

theorem intervalTensorWeight_sum {S : Type*} [Fintype S] [DecidableEq S]
    {B r : ℝ} (hB : 0 < B) (hr : 0 < r) (x : S → ℝ) (hx : ∀ i, |x i| ≤ B) :
    ∑ k : S → Fin (intervalSiteCount B r), intervalTensorWeight B r k x = 1 := by
  unfold intervalTensorWeight
  rw [← Fintype.prod_sum (fun i k => intervalSiteWeight B r k (x i))]
  simp only [intervalSiteWeight_sum hB hr _ (hx _), Finset.prod_const_one]

theorem intervalTensorWeight_near {S : Type*} [Fintype S] {B r : ℝ} (hr : 0 < r)
    (k : S → Fin (intervalSiteCount B r)) (x : S → ℝ) (hx : 0 < intervalTensorWeight B r k x) :
    dist x (fun i => intervalSiteCenter B r (k i)) ≤ 2 * r := by
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  have hp := productPartitionWeight_pos_coordinate (fun _ : S => intervalSiteWeight B r)
    (fun _ j x => (intervalSiteWeight_range B hr j x).1) k x hx i
  exact (intervalSiteWeight_near B r (k i) (x i) hp).le

theorem intervalTensorApprox_error {S : Type*} [Fintype S] [DecidableEq S]
    {B r : ℝ} (hB : 0 < B) (hr : 0 < r) (F : (S → ℝ) → ℂ) {K : ℝ≥0}
    (hF : LipschitzWith K F) (x : S → ℝ) (hx : ∀ i, |x i| ≤ B) :
    ‖F x - intervalTensorApprox B r F x‖ ≤ 2 * K * r := by
  apply norm_sub_positive_sum_le (fun k => intervalTensorWeight B r k x)
    (fun k => F (fun i => intervalSiteCenter B r (k i))) (F x) _
    (fun k => intervalTensorWeight_nonneg B hr k x) (intervalTensorWeight_sum hB hr x hx)
  intro k hk
  have h := hF.dist_le_mul x (fun i => intervalSiteCenter B r (k i))
  rw [dist_eq_norm] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (intervalTensorWeight_near hr k x hk) K.coe_nonneg).trans_eq (by ring))

theorem intervalTensorApprox_coefficient_sum {S : Type*} [Fintype S] [DecidableEq S]
    (B r : ℝ) (F : (S → ℝ) → ℂ) {A : ℝ} (hF : ∀ x, ‖F x‖ ≤ A) :
    (∑ k : S → Fin (intervalSiteCount B r), ‖F (fun i => intervalSiteCenter B r (k i))‖) ≤
      (intervalSiteCount B r : ℝ)^Fintype.card S * A := by
  calc
    _ ≤ ∑ _k : S → Fin (intervalSiteCount B r), A := Finset.sum_le_sum (fun k _ => hF _)
    _ = _ := by simp

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct NNReal BigOperators

theorem exists_native_product_partition_approximation (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {α : Type*} [Fintype α] [DecidableEq α]
      {L : α → Type*} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
      [TopologicalSpace (ℝ ⊗[ℚ] (∀ i, L i))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L i))]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, L i))] [T2Space (ℝ ⊗[ℚ] (∀ i, L i))]
      {d : α → ℕ} (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i)) {p rho : ℝ},
      0 ≤ p → (Fintype.card α : ℝ) ≤ p → (∀ i, (D i).GeometryComplexityLE p) →
      0 < rho → 1 / rho ≤ Real.exp ((p + 2) ^ a) →
      letI : ∀ i, MetricSpace (D i).Space := fun i => (D i).metricSpace
      letI := (pi D).metricSpace
      ∃ n : α → ℕ, (∀ i, 0 < n i) ∧ (∀ i, (n i : ℝ) ≤ Real.exp ((p + C) ^ C)) ∧
        (Fintype.card (∀ i, Fin (n i)) : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ K : α → ℝ≥0, (∀ i, (K i : ℝ) ≤ Real.exp ((p + C) ^ C)) ∧
          ∃ ψ : ∀ i, Fin (n i) → (D i).Space → ℝ,
            (∀ i j x, 0 ≤ ψ i j x ∧ ψ i j x ≤ 1) ∧
            (∀ i x, ∑ j, ψ i j x = 1) ∧ (∀ i j, LipschitzWith (K i) (ψ i j)) ∧
            ∀ (v : (pi D).Space → ℂ) (ell : ℝ≥0), LipschitzWith ell v → (∀ x, ‖v x‖ ≤ 2) →
              ∃ c : (∀ i, Fin (n i)) → ℂ, (∀ j, ‖c j‖ ≤ 2) ∧
                ∀ x, ‖v x - ∑ j, (∏ i, (ψ i (j i) (productProjection D i x) : ℂ)) * c j‖ ≤
                  (ell : ℝ) * (productMetricBound d : ℝ) * rho := by
  obtain ⟨C, hC, hpart⟩ := exists_native_factor_partitions s a
  refine ⟨C, hC, ?_⟩
  intro α _ _ L _ _ _ _ _ _ _ _ _ _ d D p rho hp hα hD hrho hscale
  let : ∀ i, MetricSpace (D i).Space := fun i => (D i).metricSpace
  let := (pi D).metricSpace
  obtain ⟨n, hn, hnb, hcount, K, hKb, ψ, hunit, hsum, hLip, hdiam⟩ :=
    hpart D hp hα hD hrho hscale
  refine ⟨n, hn, hnb, hcount, K, hKb, ψ, hunit, hsum, hLip, ?_⟩
  intro v ell hv hbound
  let F := v ∘ (productSpaceEquiv D).symm
  have hF : LipschitzWith (ell * productMetricBound d) F :=
    hv.comp (productSpaceEquiv_symm_lipschitz D)
  obtain ⟨c, hc, herr⟩ := exists_bounded_complex_partition_approximation
    (productPartitionWeight ψ) (productPartitionWeight_nonneg ψ (fun i j x => (hunit i j x).1))
    (sum_productPartitionWeight ψ hsum)
    (productPartitionWeight_diameter ψ hrho.le (fun i j x => (hunit i j x).1) hdiam)
    F 2 (fun x => hbound _) hF
  refine ⟨c, hc, fun x => ?_⟩
  have h := herr (productSpaceEquiv D x)
  simp only [F, Function.comp_apply, Equiv.symm_apply_apply, productPartitionWeight,
    productSpaceEquiv_apply, NNReal.coe_mul] at h
  push_cast at h
  exact h

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct NNReal BigOperators

theorem exists_controlled_native_product_approximation (s a b : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {α : Type*} [Fintype α] [DecidableEq α]
      {L : α → Type*} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
      [TopologicalSpace (ℝ ⊗[ℚ] (∀ i, L i))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L i))]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, L i))] [T2Space (ℝ ⊗[ℚ] (∀ i, L i))]
      {d : α → ℕ} (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i)) {p epsilon : ℝ},
      0 ≤ p → (Fintype.card α : ℝ) ≤ p → (∀ i, (D i).GeometryComplexityLE p) →
      0 < epsilon → 1 / epsilon ≤ Real.exp ((p + 2) ^ a) →
      letI : ∀ i, MetricSpace (D i).Space := fun i => (D i).metricSpace
      letI := (pi D).metricSpace
      ∃ n : α → ℕ, (∀ i, 0 < n i) ∧ (∀ i, (n i : ℝ) ≤ Real.exp ((p + C) ^ C)) ∧
        (Fintype.card (∀ i, Fin (n i)) : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ K : α → ℝ≥0, (∀ i, (K i : ℝ) ≤ Real.exp ((p + C) ^ C)) ∧
          ∃ ψ : ∀ i, Fin (n i) → (D i).Space → ℝ,
            (∀ i j x, 0 ≤ ψ i j x ∧ ψ i j x ≤ 1) ∧
            (∀ i x, ∑ j, ψ i j x = 1) ∧ (∀ i j, LipschitzWith (K i) (ψ i j)) ∧
            ∀ (v : (pi D).Space → ℂ) (ell : ℝ≥0),
              (ell : ℝ) ≤ Real.exp ((p + 2) ^ b) → LipschitzWith ell v → (∀ x, ‖v x‖ ≤ 2) →
              ∃ c : (∀ i, Fin (n i)) → ℂ, (∀ j, ‖c j‖ ≤ 2) ∧
                ∀ x, ‖v x - ∑ j, (∏ i, (ψ i (j i) (productProjection D i x) : ℂ)) * c j‖ ≤ epsilon := by
  obtain ⟨c, _, hpart⟩ := exists_native_product_partition_approximation s 1
  let X : Polynomial ℕ := Polynomial.X
  let Q := X + (X + 2) ^ a + (X + 2) ^ b + (X + 4) ^ 4
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((Q + Polynomial.C c) ^ c)
  refine ⟨C, hC, ?_⟩
  intro α _ _ L _ _ _ _ _ _ _ _ _ _ d D p epsilon hp hα hD hepsilon hscale
  let q := p + (p + 2) ^ a + (p + 2) ^ b + (p + 4) ^ 4
  have hpq : p ≤ q := by
    dsimp [q]
    linarith [pow_nonneg (by linarith : 0 ≤ p + 2) a,
      pow_nonneg (by linarith : 0 ≤ p + 2) b, sq_nonneg ((p + 4) ^ 2)]
  have hq : 0 ≤ q := hp.trans hpq
  let A := (p + 2) ^ b + (p + 4) ^ 4
  let rho := epsilon / Real.exp A
  have hrho : 0 < rho := div_pos hepsilon (Real.exp_pos _)
  have hrhoscale : 1 / rho ≤ Real.exp ((q + 2) ^ 1) := by
    calc
      1 / rho = Real.exp A * (1 / epsilon) := by dsimp [rho]; field_simp
      _ ≤ Real.exp A * Real.exp ((p + 2) ^ a) :=
        mul_le_mul_of_nonneg_left hscale (Real.exp_nonneg _)
      _ = Real.exp (A + (p + 2) ^ a) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by dsimp [A, q]; simp only [pow_one]; linarith)
  let : ∀ i, MetricSpace (D i).Space := fun i => (D i).metricSpace
  let := (pi D).metricSpace
  obtain ⟨n, hn, hnb, hcount, K, hKb, ψ, hunit, hsum, hLip, happ⟩ :=
    hpart D hq (hα.trans hpq) (fun i => (hD i).mono (D i) hpq) hrho hrhoscale
  have hcost : (q + c) ^ c ≤ (p + C) ^ C := by
    simpa [Q, X, q, Polynomial.eval₂_pow] using hbudget p hp
  have hexp := Real.exp_le_exp.mpr hcost
  refine ⟨n, hn, fun i => (hnb i).trans hexp, hcount.trans hexp,
    K, fun i => (hKb i).trans hexp, ψ, hunit, hsum, hLip, ?_⟩
  intro v ell hell hv hb
  obtain ⟨coeff, hcoeff, herr⟩ := happ v ell hv hb
  refine ⟨coeff, hcoeff, fun x => (herr x).trans ?_⟩
  calc
    (ell : ℝ) * (productMetricBound d : ℝ) * rho ≤
        Real.exp ((p + 2) ^ b) * Real.exp ((p + 4) ^ 4) * rho :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hell (productMetricBound_le_exp d hp hα (fun i => (hD i).1))
          (productMetricBound d).coe_nonneg (Real.exp_nonneg _)) hrho.le
    _ = epsilon := by rw [← Real.exp_add]; dsimp [rho, A]; field_simp

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_bounded_variable_patch_expansion (d a : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
      {s N P : ℕ} [NeZero N] [NeZero P] {p ρ : ℝ},
      Fintype.card σ ≤ d → 1 ≤ s → 0 ≤ p → (P : ℝ) ≤ Real.exp p → 0 < ρ →
      1 / ρ ≤ Real.exp ((p + 2) ^ a) →
      ∀ f : (σ → ℤ) → ℂ, (∀ x, ‖f x‖ ≤ 1) →
      (∀ y : σ → ℤ, (∀ k, |(y k : ℝ)| ≤ (N : ℝ)) →
        ∃ F : (σ → ℤ) → ℂ,
          Nonempty (NativeIntegerExpansion (fun _ : σ => 1) s p F) ∧
          (∀ x, ‖F x‖ ≤ 1) ∧
          ∀ (x : σ → ℤ) (δ : ℝ), 0 ≤ δ →
            (∀ k, |(x k : ℝ)| ≤ (N : ℝ)) → (∀ k, (P : ℤ) ∣ x k - y k) →
            (∀ k, |(x k : ℝ) - (y k : ℝ)| ≤ (N : ℝ) * δ) →
            ‖f x - F x‖ ≤ Real.exp p * δ) →
      ∃ F : (σ → ℤ) → ℂ,
        Nonempty (NativeIntegerExpansion (fun _ : σ => 1) s ((p + C) ^ C) F) ∧
        (∀ x : σ → ZMod N, ‖F (fun k => ((x k).val : ℤ))‖ ≤ 1) ∧
        (𝔼 x : σ → ZMod N,
          ‖f (fun k => ((x k).val : ℤ)) - F (fun k => ((x k).val : ℤ))‖) ≤
            Real.exp (p + (18 * d + 2)) * (ρ + 1 / N) := by
  obtain ⟨A, _, hpartition⟩ := exists_interval_residue_partition a
  obtain ⟨B, _, hweighted⟩ := exists_positive_weighted_integer_expansion
  let X : Polynomial ℕ := Polynomial.X
  let Q := (X + Polynomial.C A) ^ A
  let R := Polynomial.C d * Q + X + Polynomial.C d
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((R + Polynomial.C B) ^ B + R)
  refine ⟨C, hC, ?_⟩
  intro σ _ _ s N P _ _ p ρ hσ hs hp hP hρ hprec f hf hlocal
  classical
  obtain ⟨n, _hn, hcard, ψ, hψ, hsum, hdiam⟩ := hpartition N P hp hP hρ hprec
  let J := σ → Fin n × ZMod P
  let v := fun (x : σ → ZMod N) (k : σ) => ((x k).val : ℤ)
  have hv (x : σ → ZMod N) (k : σ) : |(v x k : ℝ)| ≤ (N : ℝ) := by
    simp only [v, Int.cast_natCast]
    rw [abs_of_nonneg (Nat.cast_nonneg ((x k).val))]
    exact Nat.cast_le.mpr (x k).val_lt.le
  let w := productPartitionWeight (fun _ : σ => ψ)
  let E := cyclicWrapExceptional (0 : ZMod N) ρ
  have hnonneg : ∀ k j x, 0 ≤ (fun _ : σ => ψ) k j x :=
    fun _ j x => ((hψ j).unit_interval x).1
  have hw : ∀ j x, 0 ≤ w j x := productPartitionWeight_nonneg _ hnonneg
  have hwSum : ∀ x, ∑ j, w j x = 1 := sum_productPartitionWeight _ (fun _ => hsum)
  have hchoose (j : J) : ∃ y : σ → ZMod N,
      ∀ x, (∀ k, x k ∉ E) → 0 < w j x → (∀ k, y k ∉ E) ∧ 0 < w j y := by
    by_cases h : ∃ y, (∀ k, y k ∉ E) ∧ 0 < w j y
    · obtain ⟨y, hy⟩ := h
      exact ⟨y, fun _ _ _ => hy⟩
    · exact ⟨0, fun x hx hwx => False.elim (h ⟨x, hx, hwx⟩)⟩
  choose y hy using hchoose
  choose S hS hSnorm hSlocal using fun j => hlocal (v (y j)) (hv (y j))
  have hgood (j : J) (x : σ → ZMod N)
      (hx : x ∉ coordinateExceptional E) (hwx : 0 < w j x) :
      ‖f (v x) - S j (v x)‖ ≤ Real.exp p * ρ := by
    have hx' := (not_mem_coordinateExceptional E x).mp hx
    obtain ⟨hy', hwy⟩ := hy j x hx' hwx
    have hposx := productPartitionWeight_pos_coordinate _ hnonneg j x hwx
    have hposy := productPartitionWeight_pos_coordinate _ hnonneg j (y j) hwy
    apply hSlocal j (v x) ρ hρ.le (hv x)
    · intro k
      exact (hdiam (j k) (x k) (y j k) (hx' k) (hy' k) (hposx k) (hposy k)).2
    · intro k
      simpa only [v, Int.cast_natCast] using
        (hdiam (j k) (x k) (y j k) (hx' k) (hy' k) (hposx k) (hposy k)).1
  have herr := complex_partition_approximation_mean_error (coordinateExceptional E)
    w (fun j x => S j (v x)) (fun x => f (v x))
    (mul_nonneg (Real.exp_nonneg p) hρ.le) hw hwSum
    (fun j x => hSnorm j (v x)) (fun x => hf (v x)) hgood
  let q := (p + A) ^ A
  let r := (d : ℝ) * q + p + d
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hpr : p ≤ r := by
    dsimp only [r]
    linarith only [mul_nonneg hd0 hq, hd0]
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hσd : (Fintype.card σ : ℝ) ≤ d := by exact_mod_cast hσ
  have hqr : q ≤ r := by dsimp only [r]; nlinarith only [hq, hp, hd']
  have hdr : (Fintype.card σ : ℝ) ≤ r := by
    dsimp only [r]
    nlinarith only [hq, hp, hd', hσd]
  have hJ : (Fintype.card J : ℝ) ≤ Real.exp r := by
    simp only [J, Fintype.card_fun, Nat.cast_pow]
    calc
      _ ≤ (Real.exp q) ^ Fintype.card σ :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hcard (Fintype.card σ)
      _ = Real.exp (Fintype.card σ * q) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by
        dsimp only [r]
        nlinarith only [hp, hq, hσd, hd'])
  have hfamily (j : J) : ∃ g : (σ → ℤ) → ℂ,
      Nonempty (NativeIntegerExpansion (fun _ : σ => 1) s ((r + B) ^ B) g) ∧
      ∀ x : σ → ZMod N, g (v x) = (w j x : ℂ) * S j (v x) := by
    obtain ⟨g, hg, he⟩ := hweighted ((Classical.choice (hS j)).mono hpr) hr hdr
      (fun k => ψ (j k)) (fun k => (hψ (j k)).mono hs hqr)
    refine ⟨g, hg, ?_⟩
    intro x
    simpa only [w, productPartitionWeight, Complex.ofReal_prod] using he x
  choose g hG he using hfamily
  let F := fun x => ∑ j : J, g j x
  have hcoeff : (∑ _j : J, ‖(1 : ℂ)‖) ≤ Real.exp r := by simpa using hJ
  have hcost : (r + B) ^ B + r ≤ (p + C) ^ C := by
    simpa [X, Q, R, q, r, Polynomial.eval₂_pow] using hbudget p hp
  have hF : NativeIntegerExpansion (fun _ : σ => 1) s ((p + C) ^ C) F := by
    simpa only [F, one_mul] using
      ((NativeIntegerExpansion.weightedSum (fun j => Classical.choice (hG j))
        (fun _ => 1) hr hJ hcoeff).mono hcost)
  have heval (x : σ → ZMod N) : F (v x) = ∑ j : J, (w j x : ℂ) * S j (v x) := by
    apply Finset.sum_congr rfl
    intro j _
    exact he j x
  refine ⟨F, ⟨hF⟩, ?_, ?_⟩
  · intro x
    rw [show F (fun k => ((x k).val : ℤ)) = F (v x) from rfl, heval]
    exact norm_positive_partition_sum_le_one (fun j => w j x) (fun j => S j (v x))
      (fun j => hw j x) (hwSum x) (fun j => hSnorm j (v x))
  · have hdensity : ((coordinateExceptional (ι := σ) E).card : ℝ) /
        Fintype.card (σ → ZMod N) ≤ d * (E.card : ℝ) / N := by
      have hbase := coordinateExceptional_density_le (ι := σ) E
      simp only [ZMod.card] at hbase
      exact hbase.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hσd (Nat.cast_nonneg _)) (Nat.cast_nonneg N))
    have hE := cyclicWrapExceptional_density_le (0 : ZMod N) hρ.le
    have hN : 0 ≤ (1 : ℝ) / N := one_div_nonneg.mpr (Nat.cast_nonneg N)
    have hexp : 1 ≤ Real.exp p := Real.one_le_exp hp
    have hρexp : ρ ≤ Real.exp p * ρ := le_mul_of_one_le_left hρ.le hexp
    have hNexp : (1 : ℝ) / N ≤ Real.exp p * (1 / N) := le_mul_of_one_le_left hN hexp
    have hconstant : (18 * (d : ℝ) + 2) ≤ Real.exp (18 * d + 2) := by
      linarith [Real.add_one_le_exp (18 * (d : ℝ) + 2)]
    have hbound : Real.exp p * ρ +
        2 * ((coordinateExceptional (ι := σ) E).card : ℝ) /
          Fintype.card (σ → ZMod N) ≤ Real.exp (p + (18 * d + 2)) * (ρ + 1 / N) := by
      calc
        _ = Real.exp p * ρ + 2 * (((coordinateExceptional (ι := σ) E).card : ℝ) /
            Fintype.card (σ → ZMod N)) := by ring
        _ ≤ Real.exp p * ρ + 2 * (d * (E.card : ℝ) / N) := by gcongr
        _ = Real.exp p * ρ + 2 * d * ((E.card : ℝ) / N) := by ring
        _ ≤ Real.exp p * ρ + 2 * d * (6 * ρ + 3 / N) := by gcongr
        _ = Real.exp p * ρ + 12 * d * ρ + 6 * d * (1 / N) := by ring
        _ ≤ Real.exp p * ρ + 12 * d * (Real.exp p * ρ) +
            6 * d * (Real.exp p * (1 / N)) := by gcongr
        _ = Real.exp p * ((12 * d + 1) * ρ + 6 * d * (1 / N)) := by ring
        _ ≤ Real.exp p * ((18 * d + 2) * (ρ + 1 / N)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg p)
          nlinarith [mul_nonneg (Nat.cast_nonneg d) hρ.le,
            mul_nonneg (Nat.cast_nonneg d) hN]
        _ = (18 * d + 2) * Real.exp p * (ρ + 1 / N) := by ring
        _ ≤ Real.exp (18 * d + 2) * Real.exp p * (ρ + 1 / N) := by gcongr
        _ = _ := by rw [← Real.exp_add, add_comm (18 * (d : ℝ) + 2) p]
    change (𝔼 x : σ → ZMod N, ‖f (v x) - F (v x)‖) ≤ _
    simpa only [heval] using herr.trans hbound

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeTwoVariableSplitFreezing
noncomputable section
namespace OAI

section

namespace Erdos3.NativeTwoVariableSplit

open scoped TensorProduct

attribute [local instance] NativeTwoVariableSplit.lie NativeTwoVariableSplit.algebra
  NativeTwoVariableSplit.topology NativeTwoVariableSplit.topologicalAdd
  NativeTwoVariableSplit.continuousSMul NativeTwoVariableSplit.hausdorff

theorem first_eval_eq {s d : ℕ} {p epsilon : ℝ} {f : (Fin 2 → ℤ) → ℂ}
    (R : NativeTwoVariableSplit s d p epsilon f) (j : Fin R.count)
    (x y : Fin 2 → ℤ) (hxy : x 1 = y 1) :
    (R.test false j).eval x = (R.test false j).eval y := by
  unfold RationalFilteredNilmanifold.Niltest.eval
  rw [R.test_orbit false j, (R.multi false).orbitToOrdinary_eval,
    (R.multi false).orbitToOrdinary_eval]
  apply congrArg (R.test false j).observable
  apply congrArg QuotientGroup.mk
  apply (R.multi false).filtration.realification.polynomialOrbitEval_eq_of_zero_coordinate
    0 (show totalDegreeSplitBound s false 0 = 0 from rfl) (R.orbit false) x y
  intro i hi
  fin_cases i
  · exact (hi rfl).elim
  · exact hxy

end Erdos3.NativeTwoVariableSplit

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module
open scoped TensorProduct NNReal

theorem exists_controlled_basepoint_normalization (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) {w : σ → ℕ} (T : D.Niltest w)
      {p : ℝ}, 0 ≤ p → T.ComplexityLE p →
      ∃ U : D.Niltest w, U.normBound = T.normBound ∧ U.ComplexityLE ((p + C) ^ C) ∧
        D.filtration.realification.polynomialOrbitEval w 0 U.orbit = 1 ∧
        ∀ x : σ → ℤ, U.eval x = T.eval x := by
  obtain ⟨a, _, hrep⟩ := Erdos3.exists_realification_representatives_exp_bound s
  obtain ⟨b, _, hleft⟩ := exists_bounded_normalization_left_lipschitz s a
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (X + (X + Polynomial.C a + 2 + Polynomial.C b) ^ b)
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ _ _ _ _ d D w T p hp hT
  have hcost : p + normalizedSquareLeftBudget a b p ≤ (p + C) ^ C := by
    simpa [X, normalizedSquareLeftBudget, Polynomial.eval₂_pow] using hbudget p hp
  obtain ⟨A, _, hA, hLip⟩ := hleft D p hp hT.1
  obtain ⟨ε, hε, γ, hγ, hfactor⟩ :=
    hrep D.basis D.filtration.lowerCentralSeries_eq_bot D.lattice D.grid
      ⌈Real.exp p⌉₊ (p + 1) D.grid_pos D.inner_grid
      (fun i j k => rationalHeightLE_ceil_exp (hT.1.2.2.1 i j k))
      (by linarith) (by simpa only [Fintype.card_fin] using hT.1.1.trans (show p ≤ p + 1 by linarith))
      (ceil_exp_le_exp_add_one hp) (hT.1.2.1.trans (Real.exp_le_exp.mpr (by linarith)))
      (D.filtration.realification.polynomialOrbitEval w 0 T.orbit)
  let U := T.normalizeBasepoint ε γ A (hLip ε hε)
  refine ⟨U, rfl, ?_, ?_, ?_⟩
  · exact (T.normalizeBasepoint_complexity ε γ A (hLip ε hε) hT
      (normalizedSquareLeftBudget_nonneg a b hp) hA).mono hcost
  · exact T.normalizeBasepoint_zero ε γ A (hLip ε hε) hfactor
  · intro x
    exact T.normalizeBasepoint_eval ε γ A (hLip ε hε) hγ x

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct NNReal

theorem exists_controlled_group_normalization (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) (p : ℝ), 0 ≤ p → D.GeometryComplexityLE p →
      ∀ g : D.RealGroup, ∃ (ε γ : D.RealGroup) (A : ℝ≥0),
        γ ∈ D.realLattice ∧ g = ε * γ ∧ 0 < A ∧ (A : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        letI := D.metricSpace
        LipschitzWith A (fun x : D.Space => ε • x) := by
  obtain ⟨a, _, hrep⟩ := Erdos3.exists_realification_representatives_exp_bound s
  obtain ⟨b, _, hleft⟩ := exists_bounded_normalization_left_lipschitz s a
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + Polynomial.C a + 2 + Polynomial.C b) ^ b)
  refine ⟨C, hC, ?_⟩
  intro L _ _ _ _ _ _ d D p hp hD g
  have hcost : normalizedSquareLeftBudget a b p ≤ (p + C) ^ C := by
    simpa [X, normalizedSquareLeftBudget, Polynomial.eval₂_pow] using hbudget p hp
  obtain ⟨A, hApos, hA, hLip⟩ := hleft D p hp hD
  obtain ⟨ε, hε, γ, hγ, hfactor⟩ :=
    hrep D.basis D.filtration.lowerCentralSeries_eq_bot D.lattice D.grid
      ⌈Real.exp p⌉₊ (p + 1) D.grid_pos D.inner_grid
      (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k))
      (by linarith) (by simpa only [Fintype.card_fin] using hD.1.trans (show p ≤ p + 1 by linarith))
      (ceil_exp_le_exp_add_one hp) (hD.2.1.trans (Real.exp_le_exp.mpr (by linarith))) g
  exact ⟨ε, γ, A, hγ, hfactor, hApos, hA.trans (Real.exp_le_exp.mpr hcost), hLip ε hε⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open Module
open scoped TensorProduct NNReal

theorem exists_controlled_multidegree_basepoint_normalization (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] {d : ℕ}
      {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
      (M : D.MultidegreeStructure bound) {p : ℝ}, 0 ≤ p → D.GeometryComplexityLE p →
      ∀ g : M.filtration.realification.PolynomialOrbit,
      ∃ (ε : D.RealGroup) (A : ℝ≥0), (A : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        (letI := D.metricSpace; LipschitzWith A (fun x : D.Space => ε • x)) ∧
        ∃ g' : M.filtration.realification.PolynomialOrbit,
          M.filtration.realification.polynomialOrbitEval 0 g' = 1 ∧
          ∀ x, ε • (QuotientGroup.mk (M.filtration.realification.polynomialOrbitEval x g') : D.Space) =
            QuotientGroup.mk (M.filtration.realification.polynomialOrbitEval x g) := by
  obtain ⟨a, _, hrep⟩ := Erdos3.exists_realification_representatives_exp_bound s
  obtain ⟨b, _, hleft⟩ := exists_bounded_normalization_left_lipschitz s a
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + Polynomial.C a + 2 + Polynomial.C b) ^ b)
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ _ _ _ _ _ d D bound M p hp hD g
  have hcost : normalizedSquareLeftBudget a b p ≤ (p + C) ^ C := by
    simpa [X, normalizedSquareLeftBudget, Polynomial.eval₂_pow] using hbudget p hp
  obtain ⟨A, _, hA, hLip⟩ := hleft D p hp hD
  obtain ⟨ε, hε, γ, hγ, hfactor⟩ :=
    hrep D.basis D.filtration.lowerCentralSeries_eq_bot D.lattice D.grid
      ⌈Real.exp p⌉₊ (p + 1) D.grid_pos D.inner_grid
      (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k))
      (by linarith) (by simpa only [Fintype.card_fin] using hD.1.trans (show p ≤ p + 1 by linarith))
      (ceil_exp_le_exp_add_one hp) (hD.2.1.trans (Real.exp_le_exp.mpr (by linarith)))
      (M.filtration.realification.polynomialOrbitEval 0 g)
  refine ⟨ε, A, hA.trans (Real.exp_le_exp.mpr hcost), hLip ε hε,
    M.filtration.realification.normalizeMultidegreeOrbit g ε γ,
    M.filtration.realification.normalizeMultidegreeOrbit_zero g ε γ hfactor, ?_⟩
  intro x
  rw [M.filtration.realification.normalizeMultidegreeOrbit_eval]
  simp only [MulAction.Quotient.smul_mk, smul_eq_mul, ← mul_assoc, mul_inv_cancel, one_mul]
  exact QuotientGroup.mk_mul_of_mem _ (D.realLattice.inv_mem hγ)

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct BigOperators

theorem exists_normalized_common_correlators (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {G L : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d)
      (T : G → D.Niltest (fun _ : Unit => 1)) (H : Finset G), H.Nonempty →
      ∀ {p : ℝ}, 0 ≤ p → D.GeometryComplexityLE p →
      (∀ h, (T h).ComplexityLE p) → (∀ h ∈ H, (T h).normBound ≤ 1) →
      ∀ {N : ℕ} [NeZero N] (weight : G → ZMod N → ℂ),
      (∀ h ∈ H, ∀ x, ‖weight h x‖ ≤ 1) →
      (∀ h ∈ H, Real.exp (-p) ≤
        ‖𝔼 x, weight h x * star ((T h).evalCyclic N (fun _ => x))‖) →
      ∃ (H' : Finset G) (S : G → D.Niltest (fun _ : Unit => 1)),
        H' ⊆ H ∧ H'.Nonempty ∧ Real.exp (-((p + C) ^ C)) * H.card ≤ (H'.card : ℝ) ∧
        (∀ h, (S h).normBound ≤ 1 ∧ (S h).UnitIntervalValued ∧
          (S h).ComplexityLE ((p + C) ^ C) ∧
          D.filtration.realification.polynomialOrbitEval (fun _ => 1) 0 (S h).orbit = 1) ∧
        (∀ h k, (S h).observable = (S k).observable) ∧
        ∀ h ∈ H', Real.exp (-((p + C) ^ C)) ≤
          ‖𝔼 x, weight h x * star ((S h).evalCyclic N (fun _ => x))‖ := by
  obtain ⟨a, _, hnormalize⟩ := exists_controlled_basepoint_normalization s
  obtain ⟨b, _, hfixed⟩ := exists_fixed_observable_correlators s
  let X : Polynomial ℕ := Polynomial.X
  let Q := X + (X + Polynomial.C a) ^ a + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (Q + (Q + Polynomial.C b) ^ b + 2)
  refine ⟨C, hC, ?_⟩
  intro G L _ _ _ _ _ _ d D T H hH p hp hD hT hcap N _ weight hweight hcorr
  let q := p + (p + a) ^ a + 2
  have hpow : 0 ≤ (p + a) ^ a := by positivity
  have hpq : p ≤ q := by dsimp [q]; linarith
  have hnormq : (p + a) ^ a ≤ q := by dsimp [q]; linarith
  have hq : 0 ≤ q := hp.trans hpq
  have hcost : q + (q + b) ^ b + 2 ≤ (p + C) ^ C := by
    simpa [X, Q, q, Polynomial.eval₂_pow] using hbudget p hp
  have hfixedC : (q + b) ^ b ≤ (p + C) ^ C := by linarith
  choose R hRn hRc hRzero hRvalue using fun h => hnormalize D (T h) hp (hT h)
  have hReval (h : G) (x : ZMod N) :
      (R h).evalCyclic N (fun _ => x) = (T h).evalCyclic N (fun _ => x) := hRvalue h _
  obtain ⟨H', S, hsub, hnonempty, hdense, hS, hsame, hcS⟩ :=
    hfixed D R H hH hq (hD.mono D hpq) (fun h _ => (hRc h).mono hnormq)
      (fun h hh => by rw [hRn h]; exact hcap h hh) weight hweight
      (fun h hh => by
        simp_rw [hReval h]
        exact (Real.exp_le_exp.mpr (neg_le_neg hpq)).trans (hcorr h hh))
  refine ⟨H', S, hsub, hnonempty, ?_, ?_, hsame, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hfixedC))
      (Nat.cast_nonneg _)).trans hdense
  · intro h
    refine ⟨(hS h).2.1, (hS h).2.2.1, (hS h).2.2.2.mono hfixedC, ?_⟩
    rw [(hS h).1]
    exact hRzero h
  · intro h hh
    exact (Real.exp_le_exp.mpr (neg_le_neg hfixedC)).trans (hcS h hh)

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

universe u v

open Module
open scoped TensorProduct NNReal

theorem exists_controlled_frozen_niltest (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [Fintype σ] [DecidableEq σ]
      [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} {bound : σ → ℕ} (D : RationalFilteredNilmanifold L s d)
      (M : D.MultidegreeStructure bound) (S : Finset σ) (b : σ → ℤ)
      (g : M.filtration.realification.PolynomialOrbit)
      (u : D.Space → ℂ) (ℓ B : ℝ≥0)
      (_hu : letI := D.metricSpace; LipschitzWith ℓ u) (_hub : ∀ x, ‖u x‖ ≤ B)
      {p : ℝ}, M.ComplexityLE p → (ℓ : ℝ) ≤ Real.exp p → (B : ℝ) ≤ Real.exp p →
      ∃ E : RationalFilteredNilmanifold
          (M.filtration.weightedSubalgebra (retainedCoordinateWeight S))
          (multidegreeWeight (retainedCoordinateWeight S) bound)
          (finrank ℚ (M.filtration.weightedSubalgebra (retainedCoordinateWeight S))),
        E.filtration = M.filtration.weightedFiltration (retainedCoordinateWeight S) ∧
        E.lattice = D.lattice.comap
          (NilpotentLieBCHGroup.mapOfSteps
            (M.filtration.weightedSubalgebra (retainedCoordinateWeight S)).incl) ∧
        letI := moduleTopology ℝ
          (ℝ ⊗[ℚ] M.filtration.weightedSubalgebra (retainedCoordinateWeight S))
        letI : IsTopologicalAddGroup
            (ℝ ⊗[ℚ] M.filtration.weightedSubalgebra (retainedCoordinateWeight S)) :=
          IsModuleTopology.isTopologicalAddGroup ℝ _
        letI : T2Space (ℝ ⊗[ℚ] M.filtration.weightedSubalgebra (retainedCoordinateWeight S)) :=
          realification_moduleTopology_t2 E.basis
        ∃ T : E.Niltest (fun _ : S => 1), T.normBound = B ∧
          T.ComplexityLE ((p + C) ^ C) ∧
          E.filtration.realification.polynomialOrbitEval _ 0 T.orbit = 1 ∧
          ∀ x, T.eval x = u (QuotientGroup.mk
            (M.filtration.realification.polynomialOrbitEval (freezeCoordinates S b x) g)) := by
  obtain ⟨a, _, hrep⟩ := Erdos3.exists_realification_representatives_exp_bound s
  obtain ⟨k, _, hleft⟩ := exists_bounded_normalization_left_lipschitz s a
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hpoly⟩ := exists_natPolynomial_eval_budget
    ((X + 3) ^ 11 + 2 * X + (X + Polynomial.C a + 2 + Polynomial.C k) ^ k + (X + 4) ^ 2 + 4)
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ _ _ _ _ _ _ d bound D M S b g u ℓ B hu hub p hM hℓ hB
  have hp : 0 ≤ p := (Nat.cast_nonneg d).trans hM.1.1
  let c := retainedCoordinateWeight S
  let K := M.filtration.weightedSubalgebra c
  let r := normalizedSquareLeftBudget a k p
  have hr : 0 ≤ r := normalizedSquareLeftBudget_nonneg a k hp
  have hcost : (p + 3) ^ 11 + (2 * p + r + (p + 4) ^ 2 + 4) ≤ (p + C) ^ C := by
    convert hpoly p hp using 1
    simp [X, r, normalizedSquareLeftBudget, Polynomial.eval₂_pow]
    ring
  have hgeom : (p + 3) ^ 11 ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ 2 * p + r + (p + 4) ^ 2 + 4)).trans hcost
  have hobs : 2 * p + r + (p + 4) ^ 2 + 4 ≤ (p + C) ^ C :=
    (le_add_of_nonneg_left (by positivity : 0 ≤ (p + 3) ^ 11)).trans hcost
  obtain ⟨E, hEF, hEL, hE, he⟩ := M.exists_weighted_model c hM
  obtain ⟨A, _, hAb, hA⟩ := hleft D p hp hM.1
  obtain ⟨ε, hε, γ, hγ, hfactor⟩ :=
    hrep D.basis D.filtration.lowerCentralSeries_eq_bot D.lattice D.grid
      ⌈Real.exp p⌉₊ (p + 1) D.grid_pos D.inner_grid
      (fun i j k => rationalHeightLE_ceil_exp (hM.1.2.2.1 i j k))
      (by linarith) (by simpa only [Fintype.card_fin] using hM.1.1.trans (show p ≤ p + 1 by linarith))
      (ceil_exp_le_exp_add_one hp) (hM.1.2.1.trans (Real.exp_le_exp.mpr (by linarith)))
      (M.filtration.realification.polynomialOrbitEval (freezeCoordinates S b 0) g)
  refine ⟨E, hEF, hEL, ?_⟩
  let := moduleTopology ℝ (ℝ ⊗[ℚ] K)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] K) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] K) := realification_moduleTopology_t2 E.basis
  let H := ⌈Real.exp (p + 1)⌉₊
  obtain ⟨T, hTnorm, hTlip, hTzero, hTeval⟩ := M.exists_frozen_niltest S E hEF hEL b g
    u ℓ B hu hub ε γ hγ hfactor A (hA ε hε) H
    (fun i j => rationalHeightLE_ceil_exp (he i j))
  have hdim : (finrank ℚ K : ℝ) ≤ p :=
    (Nat.cast_le.mpr (lie_subalgebra_finrank_le D.basis K)).trans
      (by simpa only [Fintype.card_fin] using hM.1.1)
  have hH : (H : ℝ) ≤ Real.exp (p + 2) := by
    simpa only [show p + 1 + 1 = p + 2 by ring] using
      ceil_exp_le_exp_add_one (by linarith : 0 ≤ p + 1)
  have hP : (coordinateLipschitzBound d (finrank ℚ K) H : ℝ) ≤ Real.exp ((p + 4) ^ 2) := by
    simpa only [NNReal.coe_natCast, show p + 2 + 2 = p + 4 by ring] using
      coordinateLipschitzBound_le_exp d (finrank ℚ K) H (by linarith : 0 ≤ p + 2)
        (hM.1.1.trans (by linarith)) (hdim.trans (by linarith)) hH
  have hTL : (T.lipBound : ℝ) ≤ Real.exp (p + r + (p + 4) ^ 2) := by
    rw [hTlip]
    change (ℓ : ℝ) * ((A : ℝ) * (coordinateLipschitzBound d (finrank ℚ K) H : ℝ)) ≤ _
    calc
      _ ≤ Real.exp p * (Real.exp r * Real.exp ((p + 4) ^ 2)) := by gcongr
      _ = _ := by simp only [← Real.exp_add]; congr 1; ring
  refine ⟨T, hTnorm, ⟨hE.mono E hgeom, ?_⟩, hTzero, hTeval⟩
  have hn : (T.normBound : ℝ) ≤ Real.exp p := by rw [hTnorm]; exact hB
  have hb := niltest_log_bound_of_exp T.normBound T.lipBound hp
    (by positivity : 0 ≤ p + r + (p + 4) ^ 2) hn hTL
  exact hb.trans (by linarith)

noncomputable def freezingExponent (s : ℕ) : ℕ :=
  Classical.choose (exists_controlled_frozen_niltest.{u, v} s)

theorem freezingExponent_ge_two (s : ℕ) : 2 ≤ freezingExponent.{u, v} s :=
  (Classical.choose_spec (exists_controlled_frozen_niltest.{u, v} s)).1

theorem freezingExponent_control {σ : Type u} {L : Type v} [Fintype σ] [DecidableEq σ]
    [LieRing L] [LieAlgebra ℚ L]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {s d : ℕ} {bound : σ → ℕ} (D : RationalFilteredNilmanifold L s d)
    (M : D.MultidegreeStructure bound) (S : Finset σ) (b : σ → ℤ)
    (g : M.filtration.realification.PolynomialOrbit)
    (f : D.Space → ℂ) (ℓ B : ℝ≥0)
    (hf : letI := D.metricSpace; LipschitzWith ℓ f) (hfb : ∀ x, ‖f x‖ ≤ B)
    {p : ℝ} (hM : M.ComplexityLE p) (hℓ : (ℓ : ℝ) ≤ Real.exp p) (hB : (B : ℝ) ≤ Real.exp p) :
    ∃ E : RationalFilteredNilmanifold
        (M.filtration.weightedSubalgebra (retainedCoordinateWeight S))
        (multidegreeWeight (retainedCoordinateWeight S) bound)
        (finrank ℚ (M.filtration.weightedSubalgebra (retainedCoordinateWeight S))),
      E.filtration = M.filtration.weightedFiltration (retainedCoordinateWeight S) ∧
      E.lattice = D.lattice.comap
        (NilpotentLieBCHGroup.mapOfSteps
          (M.filtration.weightedSubalgebra (retainedCoordinateWeight S)).incl) ∧
      letI := moduleTopology ℝ
        (ℝ ⊗[ℚ] M.filtration.weightedSubalgebra (retainedCoordinateWeight S))
      letI : IsTopologicalAddGroup
          (ℝ ⊗[ℚ] M.filtration.weightedSubalgebra (retainedCoordinateWeight S)) :=
        IsModuleTopology.isTopologicalAddGroup ℝ _
      letI : T2Space (ℝ ⊗[ℚ] M.filtration.weightedSubalgebra (retainedCoordinateWeight S)) :=
        realification_moduleTopology_t2 E.basis
      ∃ T : E.Niltest (fun _ : S => 1), T.normBound = B ∧
        T.ComplexityLE ((p + freezingExponent.{u, v} s) ^ freezingExponent.{u, v} s) ∧
        E.filtration.realification.polynomialOrbitEval _ 0 T.orbit = 1 ∧
        ∀ x, T.eval x = f (QuotientGroup.mk
          (M.filtration.realification.polynomialOrbitEval (freezeCoordinates S b x) g)) :=
  (Classical.choose_spec (exists_controlled_frozen_niltest.{u, v} s)).2
    D M S b g f ℓ B hf hfb hM hℓ hB

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

universe u

open Module
open RationalFilteredNilmanifold.MultidegreeStructure
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff

theorem exists_freezing_niltest {σ : Type u} [Fintype σ] [DecidableEq σ] (bound : σ → ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ} (W : NativeMultidegreeNilcharacter bound p)
      (S : Finset σ) (b : σ → ℤ) (i : Fin W.outputDim),
      ∃ t n : ℕ, t = (∑ j ∈ S, bound j) ∧ n ≤ W.dim ∧
        ∃ E : RationalFilteredNilmanifold
          (W.multi.filtration.weightedSubalgebra (retainedCoordinateWeight S)) t n,
          letI := moduleTopology ℝ
            (ℝ ⊗[ℚ] W.multi.filtration.weightedSubalgebra (retainedCoordinateWeight S))
          letI : IsTopologicalAddGroup
              (ℝ ⊗[ℚ] W.multi.filtration.weightedSubalgebra (retainedCoordinateWeight S)) :=
            IsModuleTopology.isTopologicalAddGroup ℝ _
          letI : T2Space
              (ℝ ⊗[ℚ] W.multi.filtration.weightedSubalgebra (retainedCoordinateWeight S)) :=
            realification_moduleTopology_t2 E.basis
          ∃ T : E.Niltest (fun _ : S => 1), T.normBound = 1 ∧
            T.ComplexityLE ((p + C) ^ C) ∧
            E.filtration.realification.polynomialOrbitEval _ 0 T.orbit = 1 ∧
            ∀ x, T.eval x = W.eval i (freezeCoordinates S b x) := by
  refine ⟨freezingExponent.{u, 0} (∑ j, bound j), freezingExponent_ge_two.{u, 0} _, ?_⟩
  intro p W S b i
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  obtain ⟨E, _, _, hE⟩ := freezingExponent_control W.model W.multi S b W.orbit (W.vertical.observable i)
    W.vertical.lipBound 1 (W.vertical.lipschitz i) (W.vertical.norm i) W.complexity
    W.vertical.lip_bound (by simpa only [NNReal.coe_one] using Real.one_le_exp hp)
  refine ⟨multidegreeWeight (retainedCoordinateWeight S) bound,
    finrank ℚ (W.multi.filtration.weightedSubalgebra (retainedCoordinateWeight S)),
    retainedCoordinate_degree S bound, ?_, E, hE⟩
  simpa only [Fintype.card_fin] using
    lie_subalgebra_finrank_le W.model.basis
      (W.multi.filtration.weightedSubalgebra (retainedCoordinateWeight S))

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3.NativeTwoVariableSplit

open Module RationalFilteredNilmanifold.MultidegreeStructure
open scoped TensorProduct BigOperators

attribute [local instance] NativeTwoVariableSplit.lie NativeTwoVariableSplit.algebra
  NativeTwoVariableSplit.topology NativeTwoVariableSplit.topologicalAdd
  NativeTwoVariableSplit.continuousSMul NativeTwoVariableSplit.hausdorff

theorem exists_second_expansion_budget (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {d : ℕ} {p epsilon : ℝ} {f : (Fin 2 → ℤ) → ℂ}
      (R : NativeTwoVariableSplit s d p epsilon f) (j : Fin R.count) (h : ℤ),
      ∃ E : NativeIntegerExpansion (fun _ : Unit => 1) (s - 1) ((p + C) ^ C)
          (fun x => (R.test true j).eval ![h, x ()]), E.count = 1 := by
  obtain ⟨C, hC, hfreeze⟩ := exists_controlled_frozen_niltest (∑ _ : Fin 2, s)
  refine ⟨C, hC, ?_⟩
  intro d p epsilon f R j h
  classical
  let S : Finset (Fin 2) := {1}
  have hp : 0 ≤ p := (Nat.cast_nonneg (R.dim true)).trans (R.complexity true).1.1
  have hlip : ((R.test true j).lipBound : ℝ) ≤ Real.exp p := by
    have hb := (R.test true j).observable_budget (R.test_complexity true j)
    have hn := (R.test true j).normBound.coe_nonneg
    linarith
  have hub : ∀ x, ‖(R.test true j).observable x‖ ≤ (1 : ℝ) := fun x =>
    ((R.test true j).norm_le x).trans
      (show ((R.test true j).normBound : ℝ) ≤ 1 from R.test_norm true j)
  obtain ⟨E, _, _, hE⟩ := hfreeze (R.model true) (R.multi true) S ![h, 0]
    (R.orbit true) (R.test true j).observable (R.test true j).lipBound 1
    (R.test true j).lipschitz hub (R.complexity true) hlip
    (by simpa only [NNReal.coe_one] using Real.one_le_exp hp)
  let K := (R.multi true).filtration.weightedSubalgebra (retainedCoordinateWeight S)
  let := moduleTopology ℝ (ℝ ⊗[ℚ] K)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] K) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] K) := realification_moduleTopology_t2 E.basis
  obtain ⟨T, _, hT, _, hTeval⟩ := hE
  let U := T.affinePullback (fun _ (_ : Unit) => (1 : ℤ)) 0
  have hU : U.ComplexityLE ((p + C) ^ C) := hT
  have hval (x : Unit → ℤ) : U.eval x = (R.test true j).eval ![h, x ()] := by
    rw [RationalFilteredNilmanifold.Niltest.eval_affinePullback, hTeval]
    unfold RationalFilteredNilmanifold.Niltest.eval
    rw [R.test_orbit true j, (R.multi true).orbitToOrdinary_eval]
    congr 2
    apply congrArg (fun z => (R.multi true).filtration.realification.polynomialOrbitEval z
      (R.orbit true))
    funext i
    fin_cases i <;> simp [S, freezeCoordinates, integerAffineMap]
  have hdegree : multidegreeWeight (retainedCoordinateWeight S) (totalDegreeSplitBound s true) =
      s - 1 := by
    rw [retainedCoordinate_degree]
    simp [S, totalDegreeSplitBound]
  have hresult : ∃ Q : NativeIntegerExpansion (fun _ : Unit => 1)
      (multidegreeWeight (retainedCoordinateWeight S) (totalDegreeSplitBound s true))
      ((p + C) ^ C) (fun x => (R.test true j).eval ![h, x ()]), Q.count = 1 :=
    ⟨NativeIntegerExpansion.ofTest U hU (fun x => (hval x).symm), rfl⟩
  exact hdegree ▸ hresult

end Erdos3.NativeTwoVariableSplit

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.CanonicalPositivePolynomialSplitting
noncomputable section
namespace OAI


namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open NilpotentLieBCHGroup VectorPolynomial
open scoped BigOperators TensorProduct NNReal

theorem exists_positivePolynomial_source_reconstruction (t : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {α σ L : Type*} [Fintype α] [DecidableEq α]
      [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
      {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
      (M : D.MultidegreeStructure bound) (J : α → Set (σ →₀ ℕ))
      [∀ a, DecidablePred (· ∈ J a)] (hJ : ∀ a, IsLowerSet (J a))
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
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
      (∑ i, bound i) = t → M.ComplexityLE p → p ≤ q → (Fintype.card α : ℝ) ≤ q →
      (M.positivePolynomialModel p B hB hstable).GeometryComplexityLE q →
      M.positivePolynomialLattice p B hstable ≤
        D.lattice.comap (mapOfSteps M.filtration.positivePolynomialEvaluation) →
      (∀ c, c ≠ 0 → (∀ a, c ∉ J a) → M.filtration.layer (fun i => c i) = ⊥) →
      ∀ (u : D.Space → ℂ) (ℓ : ℝ≥0), (ℓ : ℝ) ≤ Real.exp q →
        (letI := D.metricSpace; LipschitzWith ℓ u) → (∀ x, ‖u x‖ ≤ 1) →
        ∃ (v : (M.positivePolynomialQuotientProductModel J hJ p B hB hstable).Space → ℂ) (K : ℝ≥0),
          (K : ℝ) ≤ Real.exp ((q + C) ^ C) ∧
          (letI := (M.positivePolynomialQuotientProductModel J hJ p B hB hstable).metricSpace;
            LipschitzWith K v) ∧ (∀ y, ‖v y‖ ≤ 2) ∧
          ∀ x, v (QuotientGroup.mk (M.filtration.positivePolynomialQuotientProductRealMap J hJ x)) =
            u (QuotientGroup.mk (realificationMap
              (hnil := M.filtration.positivePolynomialMultidegree.ordinary.lowerCentralSeries_eq_bot)
              (hM := D.filtration.lowerCentralSeries_eq_bot) M.filtration.positivePolynomialEvaluation x)) := by
  obtain ⟨a, _, hrec⟩ := exists_positivePolynomial_product_reconstruction t
  let P : Polynomial ℕ := (Polynomial.X + (Polynomial.X + 3) ^ 2 + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro α σ L _ _ _ _ _ _ s d D bound M J _ hJ _ _ _ _ _ _ _ _ _ _ _ _ p q B hB hstable
    ht hM hpq hα hX hmap hcover u ℓ hℓ hu hub
  let r := q + (q + 3) ^ 2
  have hq : 0 ≤ q := (Nat.cast_nonneg _).trans hX.1
  have hqr : q ≤ r := le_add_of_nonneg_right (sq_nonneg _)
  let u₀ := u ∘ M.positivePolynomialEvaluationCosetMap p B hB hstable hmap
  obtain ⟨K₀, hK₀, hu₀⟩ := M.exists_positivePolynomial_observable_pullback hM hpq hX.1
    B hB hstable hmap u ℓ hℓ hu
  have hub₀ : ∀ x, ‖u₀ x‖ ≤ 1 := fun x => hub _
  obtain ⟨v, K, hK, hv, hb, heval⟩ := hrec M J hJ p r B hB hstable ht (hα.trans hqr)
    (hX.mono _ hqr) hcover u₀ K₀ hK₀ hu₀ hub₀
  have hcost : (r + a) ^ a ≤ (q + C) ^ C := by
    simpa [P, r, Polynomial.eval₂_pow] using hbudget q hq
  refine ⟨v, K, hK.trans (Real.exp_le_exp.mpr hcost), hv, hb, ?_⟩
  intro x
  simpa only [u₀, Function.comp_apply, M.positivePolynomialEvaluationCosetMap_mk] using heval x

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure


namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open NilpotentLieBCHGroup VectorPolynomial
open scoped BigOperators TensorProduct NNReal

theorem exists_positivePolynomial_factor_approximation (t a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {α σ L : Type*} [Fintype α] [DecidableEq α]
      [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
      {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
      (M : D.MultidegreeStructure bound) (J : α → Set (σ →₀ ℕ))
      [∀ i, DecidablePred (· ∈ J i)] (hJ : ∀ i, IsLowerSet (J i))
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] M.filtration.positivePolynomialAlgebra)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] M.filtration.positivePolynomialAlgebra)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M.filtration.positivePolynomialAlgebra)]
      [T2Space (ℝ ⊗[ℚ] M.filtration.positivePolynomialAlgebra)]
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] (M.filtration.positivePolynomialAlgebra ⧸
        restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i)))]
      [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] (M.filtration.positivePolynomialAlgebra ⧸
        restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i)))]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] (M.filtration.positivePolynomialAlgebra ⧸
        restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i)))]
      [∀ i, T2Space (ℝ ⊗[ℚ] (M.filtration.positivePolynomialAlgebra ⧸
        restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i)))]
      [TopologicalSpace (ℝ ⊗[ℚ] (∀ i, M.filtration.positivePolynomialAlgebra ⧸
        restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i)))]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, M.filtration.positivePolynomialAlgebra ⧸
        restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i)))]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, M.filtration.positivePolynomialAlgebra ⧸
        restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i)))]
      [T2Space (ℝ ⊗[ℚ] (∀ i, M.filtration.positivePolynomialAlgebra ⧸
        restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i)))]
      (p q : ℝ) (B : ℕ) (hB : 0 < B) (hstable : M.PositivePolynomialGridStable p B),
      (∑ i, bound i) = t → M.ComplexityLE p → p ≤ q → (Fintype.card α : ℝ) ≤ q →
      (M.positivePolynomialModel p B hB hstable).GeometryComplexityLE q →
      M.positivePolynomialLattice p B hstable ≤ D.lattice.comap (mapOfSteps M.filtration.positivePolynomialEvaluation) →
      (∀ c, c ≠ 0 → (∀ i, c ∉ J i) → M.filtration.layer (fun j => c j) = ⊥) →
      ∀ epsilon : ℝ, 0 < epsilon → 1 / epsilon ≤ Real.exp ((q + 2) ^ a) →
      let E := fun i => M.positivePolynomialDownsetModel (J i) (hJ i) p B hB hstable
      letI : ∀ i, MetricSpace (E i).Space := fun i => (E i).metricSpace
      ∃ n : α → ℕ, (∀ i, 0 < n i) ∧ (∀ i, (n i : ℝ) ≤ Real.exp ((q + C) ^ C)) ∧
        (Fintype.card (∀ i, Fin (n i)) : ℝ) ≤ Real.exp ((q + C) ^ C) ∧
        ∃ K : α → ℝ≥0, (∀ i, (K i : ℝ) ≤ Real.exp ((q + C) ^ C)) ∧
          ∃ ψ : ∀ i, Fin (n i) → (E i).Space → ℝ,
            (∀ i j x, 0 ≤ ψ i j x ∧ ψ i j x ≤ 1) ∧
            (∀ i x, ∑ j, ψ i j x = 1) ∧ (∀ i j, LipschitzWith (K i) (ψ i j)) ∧
            ∀ (u : D.Space → ℂ) (ell : ℝ≥0), (ell : ℝ) ≤ Real.exp q →
              (letI := D.metricSpace; LipschitzWith ell u) → (∀ x, ‖u x‖ ≤ 1) →
              ∃ c : (∀ i, Fin (n i)) → ℂ, (∀ j, ‖c j‖ ≤ 2) ∧
                ∀ x, ‖u (QuotientGroup.mk (realificationMap
                    (hnil := M.filtration.positivePolynomialMultidegree.ordinary.lowerCentralSeries_eq_bot)
                    (hM := D.filtration.lowerCentralSeries_eq_bot) M.filtration.positivePolynomialEvaluation x)) -
                  ∑ j, (∏ i, (ψ i (j i) (productProjection E i
                    (QuotientGroup.mk (M.filtration.positivePolynomialQuotientProductRealMap J hJ x))) : ℂ)) * c j‖ ≤ epsilon := by
  obtain ⟨b, _, hrec⟩ := exists_positivePolynomial_source_reconstruction t
  obtain ⟨c, _, happ⟩ := exists_controlled_native_product_approximation t a b
  let P : Polynomial ℕ := (Polynomial.X + Polynomial.C b + Polynomial.C c) ^ c
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro α σ L _ _ _ _ _ _ s d D bound M J _ hJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    p q B hB hstable ht hM hpq hα hX hmap hcover epsilon hepsilon hscale
  subst t
  let E := fun i => M.positivePolynomialDownsetModel (J i) (hJ i) p B hB hstable
  let : ∀ i, MetricSpace (E i).Space := fun i => (E i).metricSpace
  let := (pi E).metricSpace
  have hq : 0 ≤ q := (Nat.cast_nonneg _).trans hX.1
  let R := q + b
  have hqR : q ≤ R := le_add_of_nonneg_right (Nat.cast_nonneg b)
  have hR : 0 ≤ R := hq.trans hqR
  have hscaleR : 1 / epsilon ≤ Real.exp ((R + 2) ^ a) :=
    hscale.trans (Real.exp_le_exp.mpr (pow_le_pow_left₀ (by linarith) (by linarith) a))
  obtain ⟨n, hn, hnb, hcount, K, hKb, ψ, hunit, hsum, hLip, happrox⟩ := happ E hR (hα.trans hqR)
    (fun i => ((M.positivePolynomialDownsetModel_complexity (J i) (hJ i) p q B hB hstable hX).1).mono (E i) hqR)
    hepsilon hscaleR
  have hcost : (R + c) ^ c ≤ (q + C) ^ C := by
    simpa [P, R, Polynomial.eval₂_pow] using hbudget q hq
  have hexp := Real.exp_le_exp.mpr hcost
  refine ⟨n, hn, fun i => (hnb i).trans hexp, hcount.trans hexp,
    K, fun i => (hKb i).trans hexp, ψ, hunit, hsum, hLip, ?_⟩
  intro u ell hell hu hub
  obtain ⟨v, Kv, hKv, hv, hvb, heval⟩ := hrec M J hJ p q B hB hstable rfl hM hpq hα hX hmap hcover u ell hell hu hub
  have hKvR : (Kv : ℝ) ≤ Real.exp ((R + 2) ^ b) :=
    hKv.trans (Real.exp_le_exp.mpr (pow_le_pow_left₀ hR (by linarith) b))
  obtain ⟨coeff, hcoeff, herr⟩ := happrox v Kv hKvR hv hvb
  refine ⟨coeff, hcoeff, fun x => ?_⟩
  have h := herr (QuotientGroup.mk (M.filtration.positivePolynomialQuotientProductRealMap J hJ x))
  convert h using 1
  congr 2
  exact (heval x).symm

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure


namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open NilpotentLieBCHGroup VectorPolynomial
open scoped BigOperators TensorProduct NNReal

theorem exists_positivePolynomial_vector_factor_approximation (t a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {I α σ L : Type*} [Fintype I] [Fintype α] [DecidableEq α]
      [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
      {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
      (M : D.MultidegreeStructure bound) (J : α → Set (σ →₀ ℕ))
      [∀ i, DecidablePred (· ∈ J i)] (hJ : ∀ i, IsLowerSet (J i))
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] M.filtration.positivePolynomialAlgebra)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] M.filtration.positivePolynomialAlgebra)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M.filtration.positivePolynomialAlgebra)]
      [T2Space (ℝ ⊗[ℚ] M.filtration.positivePolynomialAlgebra)]
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] (M.filtration.positivePolynomialAlgebra ⧸
        restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i)))]
      [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] (M.filtration.positivePolynomialAlgebra ⧸
        restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i)))]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] (M.filtration.positivePolynomialAlgebra ⧸
        restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i)))]
      [∀ i, T2Space (ℝ ⊗[ℚ] (M.filtration.positivePolynomialAlgebra ⧸
        restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i)))]
      [TopologicalSpace (ℝ ⊗[ℚ] (∀ i, M.filtration.positivePolynomialAlgebra ⧸
        restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i)))]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, M.filtration.positivePolynomialAlgebra ⧸
        restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i)))]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, M.filtration.positivePolynomialAlgebra ⧸
        restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i)))]
      [T2Space (ℝ ⊗[ℚ] (∀ i, M.filtration.positivePolynomialAlgebra ⧸
        restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i)))]
      (p q : ℝ) (B : ℕ) (hB : 0 < B) (hstable : M.PositivePolynomialGridStable p B),
      (∑ i, bound i) = t → M.ComplexityLE p → p ≤ q → (Fintype.card α : ℝ) ≤ q →
      (M.positivePolynomialModel p B hB hstable).GeometryComplexityLE q →
      M.positivePolynomialLattice p B hstable ≤ D.lattice.comap (mapOfSteps M.filtration.positivePolynomialEvaluation) →
      (∀ c, c ≠ 0 → (∀ i, c ∉ J i) → M.filtration.layer (fun j => c j) = ⊥) →
      ∀ epsilon : ℝ, 0 < epsilon → 1 / epsilon ≤ Real.exp ((q + 2) ^ a) →
      (Fintype.card I : ℝ) ≤ Real.exp q →
      let E := fun i => M.positivePolynomialDownsetModel (J i) (hJ i) p B hB hstable
      letI : ∀ i, MetricSpace (E i).Space := fun i => (E i).metricSpace
      ∃ n : α → ℕ, (∀ i, 0 < n i) ∧ (∀ i, (n i : ℝ) ≤ Real.exp ((q + C) ^ C)) ∧
        (Fintype.card (∀ i, Fin (n i)) : ℝ) ≤ Real.exp ((q + C) ^ C) ∧
        ∃ K : α → ℝ≥0, (∀ i, (K i : ℝ) ≤ Real.exp ((q + C) ^ C)) ∧
          ∃ ψ : ∀ i, Fin (n i) → (E i).Space → ℝ,
            (∀ i j x, 0 ≤ ψ i j x ∧ ψ i j x ≤ 1) ∧
            (∀ i x, ∑ j, ψ i j x = 1) ∧ (∀ i j, LipschitzWith (K i) (ψ i j)) ∧
            ∀ (u : I → D.Space → ℂ) (ell : ℝ≥0), (ell : ℝ) ≤ Real.exp q →
              (letI := D.metricSpace; ∀ k, LipschitzWith ell (u k)) →
              (∀ k x, ‖u k x‖ ≤ 1) →
              ∃ c : (∀ i, Fin (n i)) → EuclideanSpace ℂ I,
                (∀ j k, ‖c j k‖ ≤ 2) ∧ (∀ j, ‖c j‖ ≤ Real.exp (q + 2)) ∧
                ∀ x, ‖(WithLp.toLp 2 (fun k => u k (QuotientGroup.mk (realificationMap
                    (hnil := M.filtration.positivePolynomialMultidegree.ordinary.lowerCentralSeries_eq_bot)
                    (hM := D.filtration.lowerCentralSeries_eq_bot) M.filtration.positivePolynomialEvaluation x))) : EuclideanSpace ℂ I) -
                  ∑ j, (∏ i, (ψ i (j i) (productProjection E i
                    (QuotientGroup.mk (M.filtration.positivePolynomialQuotientProductRealMap J hJ x))) : ℂ)) • c j‖ ≤ epsilon := by
  obtain ⟨C, hC, happ⟩ := exists_positivePolynomial_factor_approximation t (a + 1)
  refine ⟨C, hC, ?_⟩
  intro I α σ L _ _ _ _ _ _ _ s d D bound M J _ hJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    p q B hB hstable ht hM hpq hα hX hmap hcover epsilon hepsilon hscale hI
  classical
  let E := fun i => M.positivePolynomialDownsetModel (J i) (hJ i) p B hB hstable
  let : ∀ i, MetricSpace (E i).Space := fun i => (E i).metricSpace
  have hq : 0 ≤ q := (Nat.cast_nonneg _).trans hX.1
  obtain ⟨hprecision, hprecision_scale⟩ := vector_approximation_precision a hq hI hepsilon hscale
  obtain ⟨n, hn, hnb, hcount, K, hKb, ψ, hunit, hsum, hLip, happrox⟩ :=
    happ M J hJ p q B hB hstable ht hM hpq hα hX hmap hcover
      (epsilon / (Fintype.card I + 1 : ℝ)) hprecision hprecision_scale
  refine ⟨n, hn, hnb, hcount, K, hKb, ψ, hunit, hsum, hLip, ?_⟩
  intro u ell hell hu hub
  choose coeff hcoeff herr using (fun k => happrox (u k) ell hell (hu k) (hub k))
  let c (j : ∀ i, Fin (n i)) : EuclideanSpace ℂ I := WithLp.toLp 2 (fun k => coeff k j)
  have hc : ∀ j k, ‖c j k‖ ≤ 2 := fun j k => hcoeff k j
  refine ⟨c, hc, fun j => euclidean_coefficient_norm_le_exp hq hI (c j) (hc j), ?_⟩
  intro x
  apply euclidean_error_le_of_coordinate_errors _ hepsilon.le
  intro k
  simpa only [PiLp.sub_apply, PiLp.toLp_apply, WithLp.ofLp_sum, Finset.sum_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, c, WithLp.ofLp_toLp] using herr k x

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure


namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open NilpotentLieBCHGroup VectorPolynomial
open scoped BigOperators TensorProduct NNReal

theorem exists_uniform_positivePolynomial_splitting (t a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {I α σ L : Type*} [Fintype I] [Fintype α] [DecidableEq α]
      [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
      {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
      (M : D.MultidegreeStructure bound) (J : α → Set (σ →₀ ℕ))
      [∀ i, DecidablePred (· ∈ J i)] (hJ : ∀ i, IsLowerSet (J i))
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] M.filtration.positivePolynomialAlgebra)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] M.filtration.positivePolynomialAlgebra)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M.filtration.positivePolynomialAlgebra)]
      [T2Space (ℝ ⊗[ℚ] M.filtration.positivePolynomialAlgebra)]
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] (M.filtration.positivePolynomialAlgebra ⧸
        restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i)))]
      [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] (M.filtration.positivePolynomialAlgebra ⧸
        restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i)))]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] (M.filtration.positivePolynomialAlgebra ⧸
        restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i)))]
      [∀ i, T2Space (ℝ ⊗[ℚ] (M.filtration.positivePolynomialAlgebra ⧸
        restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i)))]
      [TopologicalSpace (ℝ ⊗[ℚ] (∀ i, M.filtration.positivePolynomialAlgebra ⧸
        restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i)))]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, M.filtration.positivePolynomialAlgebra ⧸
        restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i)))]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, M.filtration.positivePolynomialAlgebra ⧸
        restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i)))]
      [T2Space (ℝ ⊗[ℚ] (∀ i, M.filtration.positivePolynomialAlgebra ⧸
        restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i)))]
      (p : ℝ), (∑ i, bound i) = t → M.ComplexityLE p →
      (Fintype.card α : ℝ) ≤ p + 2 →
      (∀ c, c ≠ 0 → (∀ i, c ∉ J i) → M.filtration.layer (fun j => c j) = ⊥) →
      ∀ g : M.filtration.realification.PolynomialOrbit,
      M.filtration.realification.polynomialOrbitEval 0 g = 1 →
      ∀ epsilon : ℝ, 0 < epsilon → 1 / epsilon ≤ Real.exp ((p + 2) ^ a) →
      (Fintype.card I : ℝ) ≤ Real.exp p →
      ∃ (B : ℕ) (hB : 0 < B) (hstable : M.PositivePolynomialGridStable p B),
        (∀ i, (M.positivePolynomialDownsetModelMultidegree (J i) (hJ i) p B hB hstable).ComplexityLE ((p + C) ^ C)) ∧
        ∃ h : M.filtration.positivePolynomialMultidegree.realification.PolynomialOrbit,
          M.filtration.positivePolynomialMultidegree.realification.polynomialOrbitEval 0 h = 1 ∧
          ∃ n : α → ℕ, (∀ i, 0 < n i) ∧
            (∀ i, (n i : ℝ) ≤ Real.exp ((p + C) ^ C)) ∧
            (Fintype.card (∀ i, Fin (n i)) : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
            ∃ T : ∀ i, Fin (n i) → (M.positivePolynomialDownsetModel (J i) (hJ i) p B hB hstable).Niltest (fun _ : σ => 1),
              (∀ i j, (T i j).normBound = 1) ∧ (∀ i j, (T i j).UnitIntervalValued) ∧
              (∀ i j, (T i j).ComplexityLE ((p + C) ^ C)) ∧
              (∀ i j, (T i j).orbit =
                (M.positivePolynomialDownsetModelMultidegree (J i) (hJ i) p B hB hstable).orbitToOrdinary
                  (M.filtration.positivePolynomialDownsetOrbit (J i) (hJ i) h)) ∧
              ∀ (u : I → D.Space → ℂ) (ell : ℝ≥0), (ell : ℝ) ≤ Real.exp p →
                (letI := D.metricSpace; ∀ k, LipschitzWith ell (u k)) →
                (∀ k x, ‖u k x‖ ≤ 1) →
                ∃ c : (∀ i, Fin (n i)) → EuclideanSpace ℂ I,
                  (∀ j k, ‖c j k‖ ≤ 2) ∧ (∀ j, ‖c j‖ ≤ Real.exp ((p + C) ^ C)) ∧
                  ∀ x, ‖(WithLp.toLp 2 (fun k => u k
                      (QuotientGroup.mk (M.filtration.realification.polynomialOrbitEval x g))) : EuclideanSpace ℂ I) -
                    ∑ j, (∏ i, (T i (j i)).eval x) • c j‖ ≤ epsilon := by
  let hmodels_exists := exists_positivePolynomial_model_uniform t
  let b := hmodels_exists.choose
  have hmodels := hmodels_exists.choose_spec
  let happ_exists := exists_positivePolynomial_vector_factor_approximation t a
  let c := happ_exists.choose
  have happ := happ_exists.choose_spec
  let Q : Polynomial ℕ := Polynomial.X + (Polynomial.X + Polynomial.C b) ^ b + 2
  let P : Polynomial ℕ := Q + (Q + Polynomial.C c) ^ c + 2
  let hbudget_exists := exists_natPolynomial_eval_budget P
  let C := hbudget_exists.choose
  have hC : 2 ≤ C := hbudget_exists.choose_spec.1
  have hbudget : ∀ p : ℝ, 0 ≤ p →
      P.eval₂ (Nat.castRingHom ℝ) p ≤ (p + C) ^ C := hbudget_exists.choose_spec.2
  refine ⟨C, hC, ?_⟩
  intro I α σ L _ _ _ _ _ _ _ s d D bound M J _ hJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    p ht hM hα hcover g hg epsilon hepsilon hscale hI
  classical
  have hp : 0 ≤ p := (Nat.cast_nonneg d).trans hM.1.1
  let q := p + (p + b) ^ b + 2
  have hmodel_nonneg : 0 ≤ (p + b) ^ b := by positivity
  have hpq : p ≤ q := by dsimp [q]; linarith only [hmodel_nonneg]
  have hq : 0 ≤ q := hp.trans hpq
  have hαq : (Fintype.card α : ℝ) ≤ q := by dsimp [q]; linarith only [hα, hmodel_nonneg]
  have hcost : q + (q + c) ^ c + 2 ≤ (p + C) ^ C := by
    simpa [P, Q, q, Polynomial.eval₂_pow] using hbudget p hp
  have hpow : 0 ≤ (q + c) ^ c := by positivity
  have hpower_cost : (q + c) ^ c ≤ (p + C) ^ C := by linarith only [hcost, hq]
  have hq_cost : q + 2 ≤ (p + C) ^ C := by linarith only [hcost, hpow]
  let model := hmodels.2 M ht hM
  let B := model.choose
  let hB : 0 < B := model.choose_spec.choose
  let hstable : M.PositivePolynomialGridStable p B := model.choose_spec.choose_spec.choose
  have hmodel := model.choose_spec.choose_spec.choose_spec.1
  have hmap : M.positivePolynomialLattice p B hstable ≤
      D.lattice.comap (mapOfSteps M.filtration.positivePolynomialEvaluation) :=
    model.choose_spec.choose_spec.choose_spec.2
  have hX : (M.positivePolynomialModel p B hB hstable).GeometryComplexityLE q :=
    (hmodel.mono _ (by dsimp [q]; linarith only [hp])).1
  let E := fun i => M.positivePolynomialDownsetModel (J i) (hJ i) p B hB hstable
  let : ∀ i, MetricSpace (E i).Space := fun i => (E i).metricSpace
  have hE (i) := M.positivePolynomialDownsetModel_complexity (J i) (hJ i) p q B hB hstable hX
  let lift := M.filtration.exists_realPositivePolynomial_orbit g hg
  let h := lift.choose
  have hh := lift.choose_spec.1
  have hproj := lift.choose_spec.2
  have hscaleq : 1 / epsilon ≤ Real.exp ((q + 2) ^ a) :=
    hscale.trans (Real.exp_le_exp.mpr (pow_le_pow_left₀ (by linarith only [hp]) (by linarith only [hpq]) a))
  have hIq : (Fintype.card I : ℝ) ≤ Real.exp q := hI.trans (Real.exp_le_exp.mpr hpq)
  let approximation :=
    happ.2 M J hJ p q B hB hstable ht hM hpq hαq hX hmap hcover epsilon hepsilon hscaleq hIq
  let n := approximation.choose
  have hn := approximation.choose_spec.1
  have hnb := approximation.choose_spec.2.1
  have hcount := approximation.choose_spec.2.2.1
  let constants := approximation.choose_spec.2.2.2
  let K := constants.choose
  have hKb := constants.choose_spec.1
  let factors := constants.choose_spec.2
  let ψ := factors.choose
  have hunit := factors.choose_spec.1
  have hsum := factors.choose_spec.2.1
  have hLip := factors.choose_spec.2.2.1
  have happrox := factors.choose_spec.2.2.2
  let T (i) (j : Fin (n i)) :=
    M.positivePolynomialFactorNiltest (J i) (hJ i) p B hB hstable h (ψ i j) (hunit i j) (K i) (hLip i j)
  have hT (i) (j : Fin (n i)) : (T i j).ComplexityLE ((p + C) ^ C) := by
    have hgeometry := (hE i).1.mono (E i) (le_add_of_nonneg_right hpow)
    have hK : (K i : ℝ) ≤ Real.exp (q + (q + c) ^ c) :=
      (hKb i).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left hq))
    exact (M.positivePolynomialFactorNiltest_complexity (J i) (hJ i) p B hB hstable h
      (ψ i j) (hunit i j) (K i) (hLip i j) hgeometry hK).mono hcost
  refine ⟨B, hB, hstable, fun i => (hE i).mono _ (by linarith only [hq_cost]), h, hh, n, hn,
    fun i => (hnb i).trans (Real.exp_le_exp.mpr hpower_cost),
    hcount.trans (Real.exp_le_exp.mpr hpower_cost), T, fun _ _ => rfl,
    fun i j => M.positivePolynomialFactorNiltest_unit_interval (J i) (hJ i) p B hB hstable h
      (ψ i j) (hunit i j) (K i) (hLip i j), hT, fun _ _ => rfl, ?_⟩
  intro u ell hell hu hub
  let coefficients := happrox u ell (hell.trans (Real.exp_le_exp.mpr hpq)) hu hub
  let coeff := coefficients.choose
  have hcoeff := coefficients.choose_spec.1
  have hcoeffnorm := coefficients.choose_spec.2.1
  have herr := coefficients.choose_spec.2.2
  refine ⟨coeff, hcoeff, fun j => (hcoeffnorm j).trans (Real.exp_le_exp.mpr hq_cost), ?_⟩
  have horbit := M.positivePolynomial_vector_error_of_lift J hJ p B hB hstable g h hproj
    n ψ coeff u epsilon herr
  intro x
  simpa only [T, M.positivePolynomialFactorNiltest_eval] using horbit x

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure


namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open Module NilpotentLieBCHGroup VectorPolynomial
open scoped BigOperators TensorProduct NNReal

theorem exists_canonical_positivePolynomial_splitting (t a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {I α σ L : Type*} [Fintype I] [Fintype α] [DecidableEq α]
      [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
      {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
      (M : D.MultidegreeStructure bound) (J : α → Set (σ →₀ ℕ))
      [∀ i, DecidablePred (· ∈ J i)] (hJ : ∀ i, IsLowerSet (J i))
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (p : ℝ), (∑ i, bound i) = t → M.ComplexityLE p →
      (Fintype.card α : ℝ) ≤ p + 2 →
      (∀ c, c ≠ 0 → (∀ i, c ∉ J i) → M.filtration.layer (fun j => c j) = ⊥) →
      ∀ g : M.filtration.realification.PolynomialOrbit,
      M.filtration.realification.polynomialOrbitEval 0 g = 1 →
      ∀ epsilon : ℝ, 0 < epsilon → 1 / epsilon ≤ Real.exp ((p + 2) ^ a) →
      (Fintype.card I : ℝ) ≤ Real.exp p →
      letI : ∀ i, TopologicalSpace (ℝ ⊗[ℚ] (M.filtration.positivePolynomialAlgebra ⧸
        restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i))) :=
        fun _ => moduleTopology ℝ _
      letI : ∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] (M.filtration.positivePolynomialAlgebra ⧸
        restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i))) :=
        fun _ => IsModuleTopology.isTopologicalAddGroup ℝ _
      letI : ∀ i, T2Space (ℝ ⊗[ℚ] (M.filtration.positivePolynomialAlgebra ⧸
        restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i))) :=
        fun i => realification_moduleTopology_t2 (M.positivePolynomialDownsetFinBasis (J i) (hJ i) p)
      ∃ (B : ℕ) (hB : 0 < B) (hstable : M.PositivePolynomialGridStable p B),
        (∀ i, (M.positivePolynomialDownsetModelMultidegree (J i) (hJ i) p B hB hstable).ComplexityLE ((p + C) ^ C)) ∧
        ∃ h : M.filtration.positivePolynomialMultidegree.realification.PolynomialOrbit,
          M.filtration.positivePolynomialMultidegree.realification.polynomialOrbitEval 0 h = 1 ∧
          ∃ n : α → ℕ, (∀ i, 0 < n i) ∧
            (∀ i, (n i : ℝ) ≤ Real.exp ((p + C) ^ C)) ∧
            (Fintype.card (∀ i, Fin (n i)) : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
            ∃ T : ∀ i, Fin (n i) → (M.positivePolynomialDownsetModel (J i) (hJ i) p B hB hstable).Niltest (fun _ : σ => 1),
              (∀ i j, (T i j).normBound = 1) ∧ (∀ i j, (T i j).UnitIntervalValued) ∧
              (∀ i j, (T i j).ComplexityLE ((p + C) ^ C)) ∧
              (∀ i j, (T i j).orbit =
                (M.positivePolynomialDownsetModelMultidegree (J i) (hJ i) p B hB hstable).orbitToOrdinary
                  (M.filtration.positivePolynomialDownsetOrbit (J i) (hJ i) h)) ∧
              ∀ (u : I → D.Space → ℂ) (ell : ℝ≥0), (ell : ℝ) ≤ Real.exp p →
                (letI := D.metricSpace; ∀ k, LipschitzWith ell (u k)) →
                (∀ k x, ‖u k x‖ ≤ 1) →
                ∃ c : (∀ i, Fin (n i)) → EuclideanSpace ℂ I,
                  (∀ j k, ‖c j k‖ ≤ 2) ∧ (∀ j, ‖c j‖ ≤ Real.exp ((p + C) ^ C)) ∧
                  ∀ x, ‖(WithLp.toLp 2 (fun k => u k
                      (QuotientGroup.mk (M.filtration.realification.polynomialOrbitEval x g))) : EuclideanSpace ℂ I) -
                    ∑ j, (∏ i, (T i (j i)).eval x) • c j‖ ≤ epsilon := by
  obtain ⟨C, hC, hsplit⟩ := exists_uniform_positivePolynomial_splitting t a
  refine ⟨C, hC, ?_⟩
  intro I α σ L _ _ _ _ _ _ _ s d D bound M J _ hJ _ _ _ _
    p ht hM hα hcover g hg epsilon hepsilon hscale hI
  let : ∀ i, TopologicalSpace (ℝ ⊗[ℚ] (M.filtration.positivePolynomialAlgebra ⧸
        restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i))) := fun _ => moduleTopology ℝ _
  let : ∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] (M.filtration.positivePolynomialAlgebra ⧸
        restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i))) :=
    fun _ => IsModuleTopology.isTopologicalAddGroup ℝ _
  let : ∀ i, T2Space (ℝ ⊗[ℚ] (M.filtration.positivePolynomialAlgebra ⧸
        restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i))) :=
    fun i => realification_moduleTopology_t2 (M.positivePolynomialDownsetFinBasis (J i) (hJ i) p)
  let := moduleTopology ℝ (ℝ ⊗[ℚ] M.filtration.positivePolynomialAlgebra)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] M.filtration.positivePolynomialAlgebra) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] M.filtration.positivePolynomialAlgebra) :=
    realification_moduleTopology_t2 (M.positivePolynomialFinBasis p)
  let : ∀ i, FiniteDimensional ℚ (M.filtration.positivePolynomialAlgebra ⧸
      restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i)) :=
    fun i => (M.positivePolynomialDownsetFinBasis (J i) (hJ i) p).finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i, M.filtration.positivePolynomialAlgebra ⧸
    restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i)))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, M.filtration.positivePolynomialAlgebra ⧸
      restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i))) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (∀ i, M.filtration.positivePolynomialAlgebra ⧸
      restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i))) :=
    realification_moduleTopology_t2 (Module.finBasis ℚ _)
  exact hsplit M J hJ p ht hM hα hcover g hg epsilon hepsilon hscale hI

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.DilationCost
noncomputable section
namespace OAI

section

namespace Erdos3.MultilinearityBudget

open scoped TensorProduct NNReal

noncomputable def reconstructionExponent (s : ℕ) : ℕ :=
  Classical.choose (exists_rationalReconstructionLipschitzBound_exp s)

theorem reconstructionExponent_ge_two (s : ℕ) : 2 ≤ reconstructionExponent s :=
  (Classical.choose_spec (exists_rationalReconstructionLipschitzBound_exp s)).1

theorem reconstructionExponent_control (s d n H : ℕ) (A B : ℝ≥0) (p : ℝ)
    (hp : 0 ≤ p) (hd : (d : ℝ) ≤ p) (hn : (n : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p)
    (hA : (A : ℝ) ≤ Real.exp p) (hB : (B : ℝ) ≤ Real.exp p) :
    (rationalReconstructionLipschitzBound s d n H A B : ℝ) ≤
      Real.exp ((p + reconstructionExponent s) ^ reconstructionExponent s) :=
  (Classical.choose_spec (exists_rationalReconstructionLipschitzBound_exp s)).2 d n H A B p
    hp hd hn hH hA hB

theorem niltest_complexity {σ L : Type*} [LieRing L] [LieAlgebra ℚ L]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {s n : ℕ} (Q : RationalFilteredNilmanifold L s n) {w : σ → ℕ} (T : Q.Niltest w)
    (C d H : ℕ) (A : ℝ≥0) {p : ℝ} (hp : 0 ≤ p)
    (hQ : Q.GeometryComplexityLE (quotient p))
    (hd : (d : ℝ) ≤ reconstruction C p) (hH : (H : ℝ) ≤ Real.exp (reconstruction C p))
    (hA : (A : ℝ) ≤ Real.exp (reconstruction C p))
    (hnorm : T.normBound = 1) (hlip : T.lipBound = rationalReconstructionLipschitzBound s d n H A 1) :
    T.ComplexityLE (total C (reconstructionExponent s) p) := by
  have hR := reconstruction_bounds C hp
  have hQle : quotient p ≤ reconstruction C p :=
    (le_add_of_nonneg_right zero_le_one).trans hR.2.2.1
  have hTlip : (T.lipBound : ℝ) ≤
      Real.exp ((reconstruction C p + reconstructionExponent s) ^ reconstructionExponent s) := by
    rw [hlip]
    exact reconstructionExponent_control s d n H A 1 _ hR.1 hd (hQ.1.trans hQle) hH hA
      (by simpa only [NNReal.coe_one] using Real.one_le_exp hR.1)
  have hpower : 0 ≤ (reconstruction C p + reconstructionExponent s) ^ reconstructionExponent s :=
    pow_nonneg (add_nonneg hR.1 (Nat.cast_nonneg _)) _
  have hlog := niltest_log_bound_of_exp T.normBound T.lipBound (a := 0) (by norm_num) hpower
    (by simp only [hnorm, NNReal.coe_one, Real.exp_zero, le_refl]) hTlip
  refine ⟨hQ.mono Q (total_bounds C (reconstructionExponent s) hp).1, ?_⟩
  have hlog' : Real.log (2 + (T.normBound : ℝ) + T.lipBound) ≤
      (reconstruction C p + reconstructionExponent s) ^ reconstructionExponent s + 4 := by
    simpa only [zero_add] using hlog
  exact hlog'.trans (total_bounds C (reconstructionExponent s) hp).2

end Erdos3.MultilinearityBudget

end

section

namespace Erdos3.DilationBudget

open scoped TensorProduct NNReal

theorem niltest_complexity {σ L : Type*} [LieRing L] [LieAlgebra ℚ L]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {s n : ℕ} (Q : RationalFilteredNilmanifold L s n) {w : σ → ℕ} (T : Q.Niltest w)
    (t : ℕ) (q : ℤ) (d H : ℕ) (A : ℝ≥0) {p : ℝ} (hp : 0 ≤ p)
    (hQ : Q.GeometryComplexityLE p) (hd : (d : ℝ) ≤ p)
    (hH : (H : ℝ) ≤ Real.exp (p + 1))
    (hA : (A : ℝ) ≤ Real.exp (reconstruction t q p))
    (hnorm : T.normBound = 1)
    (hlip : T.lipBound = rationalReconstructionLipschitzBound s d n H A 1) :
    T.ComplexityLE (total t q (MultilinearityBudget.reconstructionExponent s) p) := by
  have hR := reconstruction_bounds t q hp
  have hpR : p ≤ reconstruction t q p := (by linarith : p ≤ p + 1).trans hR.2
  have hTlip : (T.lipBound : ℝ) ≤ Real.exp
      ((reconstruction t q p + MultilinearityBudget.reconstructionExponent s) ^
        MultilinearityBudget.reconstructionExponent s) := by
    rw [hlip]
    exact MultilinearityBudget.reconstructionExponent_control s d n H A 1 _ hR.1
      (hd.trans hpR) (hQ.1.trans hpR) (hH.trans (Real.exp_le_exp.mpr hR.2)) hA
      (by simpa only [NNReal.coe_one] using Real.one_le_exp hR.1)
  have hpower : 0 ≤ (reconstruction t q p + MultilinearityBudget.reconstructionExponent s) ^
      MultilinearityBudget.reconstructionExponent s :=
    pow_nonneg (add_nonneg hR.1 (Nat.cast_nonneg _)) _
  have hlog := niltest_log_bound_of_exp T.normBound T.lipBound (a := 0) (by norm_num) hpower
    (by simp only [hnorm, NNReal.coe_one, Real.exp_zero, le_refl]) hTlip
  refine ⟨hQ.mono Q (total_bounds t q _ hp).1, ?_⟩
  have hlog' : Real.log (2 + (T.normBound : ℝ) + T.lipBound) ≤
      (reconstruction t q p + MultilinearityBudget.reconstructionExponent s) ^
        MultilinearityBudget.reconstructionExponent s + 4 := by
    simpa only [zero_add] using hlog
  exact hlog'.trans (total_bounds t q _ hp).2

end Erdos3.DilationBudget

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.CommonProductNiltestFamily
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct BigOperators

variable {ι J σ : Type*} [Fintype ι] {L : ι → Type*}
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ} {d : ι → ℕ}
  [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
  [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
  [TopologicalSpace (ℝ ⊗[ℚ] (∀ i, L i))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L i))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, L i))] [T2Space (ℝ ⊗[ℚ] (∀ i, L i))]

theorem exists_common_product_niltest_family
    (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i)) {w : σ → ℕ}
    (base : ∀ i, (D i).Niltest w) (T : J → ∀ i, (D i).Niltest w)
    (active : J → Finset ι) (eta : J → ∀ i, L i →ₗ[ℚ] ℚ)
    {p : ℝ} (hp : 2 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hD : ∀ i, (D i).GeometryComplexityLE p)
    (horbit : ∀ j i, i ∈ active j → (T j i).orbit = (base i).orbit)
    (hcomp : ∀ j i, i ∈ active j → (T j i).ComplexityLE p)
    (hcap : ∀ j i, i ∈ active j → (T j i).normBound ≤ 1)
    (hheight : ∀ j i, i ∈ active j → ∀ k, rationalLogHeight (eta j i ((D i).basis k)) ≤ p)
    (hvert : ∀ j i, i ∈ active j → ∀ z, z ∈ (D i).filtration.realification.subgroup s → ∀ x,
      (T j i).observable (z • x) =
        CircleFourier.character ((realifyFunctional (eta j i) z.coord : ℝ) : CircleFourier.Circle) *
          (T j i).observable x) :
    ∃ (S0 : (pi D).Niltest w) (S : J → (pi D).Niltest w),
      S0.orbit = NilpotentLieFiltration.piRealOrbit (fun i => (D i).filtration) (fun i => (base i).orbit) ∧
      S0.ComplexityLE (productNiltestBudget p) ∧
      ∀ j, (S j).orbit = S0.orbit ∧
        (S j).normBound = 1 ∧ (S j).ComplexityLE (productNiltestBudget p) ∧
        (∀ x, (S j).eval x = ∏ i ∈ active j, (T j i).eval x) ∧
        (∀ k, rationalLogHeight
          (piFrequency (selectedOrbitFrequencies (eta j) (active j)) ((pi D).basis k)) ≤ p) ∧
        (∀ z, z ∈ (pi D).filtration.realification.subgroup s → ∀ x,
          (S j).observable (z • x) = CircleFourier.character
            ((realifyFunctional (piFrequency (selectedOrbitFrequencies (eta j) (active j))) z.coord : ℝ) :
              CircleFourier.Circle) * (S j).observable x) := by
  have hp0 : 0 ≤ p := by linarith
  let U := fun i => (base i).oneOnOrbit
  have hU : ∀ i, (U i).ComplexityLE p := fun i => (base i).oneOnOrbit_complexity hp (hD i)
  let S0 := piNiltest D U hp0 hι hU
  let factors := fun j => selectedOrbitFactors base (T j) (active j)
  have hfactorComp : ∀ j i, (factors j i).ComplexityLE p := fun j =>
    selectedOrbitFactors_complexity base (T j) (active j) hp hD (hcomp j)
  have hfactorCap : ∀ j i, (factors j i).normBound ≤ 1 := fun j =>
    selectedOrbitFactors_normBound base (T j) (active j) (hcap j)
  let S := fun j => unitBoundedPiNiltest D (factors j) hp0 hι (hfactorComp j) (hfactorCap j)
  refine ⟨S0, S, rfl, piNiltest_complexity D U hp0 hι hU, fun j => ?_⟩
  refine ⟨?_, rfl, unitBoundedPiNiltest_complexity D (factors j) hp0 hι (hfactorComp j) (hfactorCap j),
    ?_, ?_, ?_⟩
  · change NilpotentLieFiltration.piRealOrbit _ _ = NilpotentLieFiltration.piRealOrbit _ _
    apply congrArg (NilpotentLieFiltration.piRealOrbit (fun i => (D i).filtration))
    exact funext (selectedOrbitFactors_orbit base (T j) (active j) (horbit j))
  · intro x
    exact (unitBoundedPiNiltest_eval D (factors j) hp0 hι (hfactorComp j) (hfactorCap j) x).trans
      (selectedOrbitFactors_eval base (T j) (active j) x)
  · exact piFrequency_logHeight D _
      (selectedOrbitFrequencies_logHeight (eta j) (active j) hp0 (hheight j))
  · exact productObservable_vertical D (factors j) _
      (selectedOrbitFactors_vertical base (T j) (eta j) (active j) (hvert j))

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.NativeDilationObservableMetric
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

theorem lipschitz_signed_tensor_cross_product {X : Type*} [PseudoMetricSpace X]
    (m : ℤ) (f₀ : X → ℂ) (f : Fin m.natAbs → X → ℂ) {K : ℝ≥0}
    (hf₀ : LipschitzWith K f₀) (hf : ∀ j, LipschitzWith K (f j))
    (h₀ : ∀ x, ‖f₀ x‖ ≤ 1) (hbound : ∀ j x, ‖f j x‖ ≤ 1) :
    LipschitzWith ((m.natAbs + 1 : ℝ≥0) * K)
      (fun x => f₀ x * star (signedTensorProduct m (fun j => f j x))) := by
  have h := lipschitz_mul_star_of_bounds f₀ (fun x => signedTensorProduct m (fun j => f j x))
    (Bf := 1) (Bg := 1) hf₀ (signedTensorProduct_lipschitz m f hf hbound)
    h₀ (fun x => signedTensorProduct_norm_le m _ (fun j => hbound j x))
  convert h using 1
  ring

namespace RationalFilteredNilmanifold.MultidegreeStructure

open scoped TensorProduct

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s d r : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (M : D.MultidegreeStructure bound)

theorem dilationObservable_lipschitz (q : ℚ)
    (E : RationalFilteredNilmanifold (M.filtration.ordinary.dilationPairSubalgebra q) s r)
    (hEL : E.lattice = M.dilationPairLattice q)
    [TopologicalSpace (ℝ ⊗[ℚ] M.filtration.ordinary.dilationPairSubalgebra q)]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] M.filtration.ordinary.dilationPairSubalgebra q)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] M.filtration.ordinary.dilationPairSubalgebra q)]
    [T2Space (ℝ ⊗[ℚ] M.filtration.ordinary.dilationPairSubalgebra q)]
    {p : ℝ} (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p) (hE : E.GeometryComplexityLE p)
    (hheight : ∀ j a k, rationalLogHeight
      (D.basis.repr (M.filtration.ordinary.dilationPairProjection q j (E.basis a)) k) ≤ p)
    (m : ℤ) (ε : D.RealGroup) (u₀ : D.Space → ℂ) (u : Fin m.natAbs → D.Space → ℂ)
    (K A : ℝ≥0) (h₀ : ∀ x, ‖u₀ x‖ ≤ 1) (hu : ∀ j x, ‖u j x‖ ≤ 1)
    (hLip₀ : letI := D.metricSpace; LipschitzWith K u₀)
    (hLip : letI := D.metricSpace; ∀ j, LipschitzWith K (u j))
    (hε : letI := D.metricSpace; LipschitzWith A (fun x : D.Space => ε • x)) :
    letI := E.metricSpace
    LipschitzWith ((m.natAbs + 1 : ℝ≥0) *
      (K * (A * ⟨Real.exp ((p + 3) ^ 2), (Real.exp_pos _).le⟩)))
      (M.dilationObservable q E hEL m ε u₀ u) := by
  let := E.metricSpace
  let := D.metricSpace
  apply lipschitz_signed_tensor_cross_product m
    (fun x => u₀ (ε • M.dilationSpaceProjection q E hEL 0 x))
    (fun j x => u j (ε • M.dilationSpaceProjection q E hEL 1 x))
  · exact hLip₀.comp (hε.comp (M.dilationSpaceProjection_lipschitz q E hEL 0 hp hD hE (hheight 0)))
  · exact fun j => (hLip j).comp
      (hε.comp (M.dilationSpaceProjection_lipschitz q E hEL 1 hp hD hE (hheight 1)))
  · exact fun x => h₀ _
  · exact fun j x => hu j _

end RationalFilteredNilmanifold.MultidegreeStructure

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.NativeFrozenAffineExpansion
noncomputable section
namespace OAI

section

namespace Erdos3.NativeMultidegreeNilcharacter

open Module
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff

theorem exists_frozen_affine_expansion {σ : Type*} [Fintype σ] [DecidableEq σ]
    (bound : σ → ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ} (W : NativeMultidegreeNilcharacter bound p)
      (S : Finset σ) (A b : σ → ℤ) (k : Fin W.outputDim),
      (∀ i, i ∉ S → A i = 0) →
      ∃ E : NativeIntegerExpansion (fun _ : Unit => 1) (∑ i ∈ S, bound i) ((p + C) ^ C)
          (fun x => W.eval k (fun i => b i + A i * x ())), E.count = 1 := by
  obtain ⟨C, hC, hfreeze⟩ := exists_freezing_niltest bound
  refine ⟨C, hC, ?_⟩
  intro p W S A b k hA
  classical
  obtain ⟨t, n, ht, _, D, hD⟩ := hfreeze W S b k
  subst t
  let K := W.multi.filtration.weightedSubalgebra (retainedCoordinateWeight S)
  let := moduleTopology ℝ (ℝ ⊗[ℚ] K)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] K) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] K) := realification_moduleTopology_t2 D.basis
  obtain ⟨T, _, hT, _, heval⟩ := hD
  let U := T.affinePullback (fun i (_ : Unit) => A i.val) (fun i => b i.val)
  have hU : U.ComplexityLE ((p + C) ^ C) := hT
  have hval (x : Unit → ℤ) : U.eval x = W.eval k (fun i => b i + A i * x ()) := by
    rw [RationalFilteredNilmanifold.Niltest.eval_affinePullback, heval]
    congr 1
    funext i
    by_cases hi : i ∈ S
    · simp [freezeCoordinates, hi, integerAffineMap]
    · simp [freezeCoordinates, hi, hA i hi]
  exact ⟨NativeIntegerExpansion.ofTest U hU (fun x => (hval x).symm), rfl⟩

end Erdos3.NativeMultidegreeNilcharacter

end

end OAI
end

