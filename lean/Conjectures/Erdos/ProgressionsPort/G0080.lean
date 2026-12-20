import Conjectures.Erdos.ProgressionsPort.G0076
import Conjectures.Erdos.ProgressionsPort.G0077

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Nilpotent.CoordinateNiltestSplitting
noncomputable section
namespace OAI

section

namespace Erdos3

open Module VectorPolynomial RationalFilteredNilmanifold
open RationalFilteredNilmanifold.MultidegreeStructure
open scoped TensorProduct BigOperators NNReal

theorem exists_coordinate_niltest_splitting (σ : Type) [Fintype σ] [DecidableEq σ] [Nonempty σ]
    (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (i : σ) {L : Type} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} {D : RationalFilteredNilmanifold L s d} {p : ℝ}
      (T : D.Niltest (fun _ : σ => 1)), T.ComplexityLE p → T.normBound ≤ 1 →
      ∀ epsilon : ℝ, 0 < epsilon → 1 / epsilon ≤ Real.exp ((p + 2) ^ a) →
      Nonempty (NativeCoordinateSplit i s d ((p + C) ^ C) epsilon T.eval) := by
  obtain ⟨C, hC, hsplit⟩ := exists_two_downset_splitting s (Fintype.card σ * s) a
  refine ⟨C, hC, ?_⟩
  intro i L _ _ _ _ _ _ d D p T hT hnorm epsilon hepsilon hscale
  classical
  let M := D.totalDegreeMultidegree σ hT.1
  let J := coordinateSplitDownset s i
  have hJ : ∀ b, IsLowerSet (J b) := coordinateSplitDownset_lower s i
  let K := fun b => M.filtration.positivePolynomialAlgebra ⧸
    restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J b) (hJ b)
  let : ∀ b, TopologicalSpace (ℝ ⊗[ℚ] K b) := fun _ => moduleTopology ℝ _
  let : ∀ b, IsTopologicalAddGroup (ℝ ⊗[ℚ] K b) :=
    fun _ => IsModuleTopology.isTopologicalAddGroup ℝ _
  let : ∀ b, T2Space (ℝ ⊗[ℚ] K b) :=
    fun b => realification_moduleTopology_t2 (M.positivePolynomialDownsetFinBasis (J b) (hJ b) p)
  let g := D.filtration.realTotalDegreeOrbit T.orbit
  have hsum : (∑ _ : σ, s) = Fintype.card σ * s := by simp
  have hM : M.ComplexityLE p := D.totalDegreeMultidegree_complexity σ hT.1
  have hcover : ∀ c, c ≠ 0 → c ∉ J false ∪ J true →
      M.filtration.layer (fun j => c j) = ⊥ :=
    fun c _ hc => coordinateSplitDownset_terminal D.filtration i c hc
  obtain ⟨r, _, _, B, hB, hstable, hresult⟩ :=
    hsplit M J hJ p hsum hM hcover g epsilon hepsilon hscale
  obtain ⟨hE, hdim, hterminal, h, _, happrox⟩ := hresult
  have hlip : (T.lipBound : ℝ) ≤ Real.exp p := by
    have hb := T.observable_budget hT
    have hn := T.normBound.coe_nonneg
    linarith
  have hub : ∀ x, ‖T.observable x‖ ≤ 1 := fun x =>
    (T.norm_le x).trans (show (T.normBound : ℝ) ≤ 1 from hnorm)
  obtain ⟨N, hN, hNbound, A, B', hAnorm, hBnorm, hA, hB', hAg, hBg, herr⟩ :=
    happrox T.observable T.lipBound hlip T.lipschitz hub
  let E := fun b => M.positivePolynomialDownsetModel (J b) (hJ b) r B hB hstable
  let F := fun b => M.positivePolynomialDownsetModelMultidegree (J b) (hJ b) r B hB hstable
  have hzero (b : Bool) (v : σ → ℕ) (hv : ¬v ≤ coordinateSplitBound s i b) :
      (F b).filtration.layer v = ⊥ := by
    let c : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm v
    exact hterminal b c hv
  let R := fun b => (F b).restrictBound (coordinateSplitBound s i b)
    (coordinateSplitBound_le s i b) (hzero b)
  let tests : ∀ b, Fin N → (E b).Niltest (fun _ : σ => 1) :=
    fun b => match b with
      | false => A
      | true => B'
  refine ⟨{
    count := N
    count_pos := hN
    count_bound := hNbound
    L := K
    dim := fun b => Fintype.card (M.PositivePolynomialDownsetIndex (J b))
    model := E
    multi := R
    complexity := fun b => (F b).restrictBound_complexity (coordinateSplitBound s i b)
      (coordinateSplitBound_le s i b) (hzero b) (hE b)
    dimension_bound := hdim
    orbit := fun b => (F b).filtration.restrictBoundRealOrbit (coordinateSplitBound s i b)
      (hzero b) (M.filtration.positivePolynomialDownsetOrbit (J b) (hJ b) h)
    test := tests
    test_norm := ?_
    test_complexity := ?_
    test_orbit := ?_
    approximation := ?_ }⟩
  · intro b j
    cases b
    · exact hAnorm j
    · exact hBnorm j
  · intro b j
    cases b
    · exact hA j
    · exact hB' j
  · intro b j
    cases b
    · exact hAg j
    · exact hBg j
  · intro x
    change ‖T.eval x - ∑ j, (A j).eval x * (B' j).eval x‖ ≤ epsilon
    have heval : T.observable (QuotientGroup.mk (M.filtration.realification.polynomialOrbitEval x g)) =
        T.eval x := by
      change T.observable (QuotientGroup.mk
        ((D.filtration.totalDegreeMultifiltration σ).realification.polynomialOrbitEval x
          (D.filtration.realTotalDegreeOrbit T.orbit))) = _
      rw [D.filtration.realTotalDegreeOrbit_eval]
      rfl
    simpa only [heval] using herr x

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.NativeCoordinateErrorReduction
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_coordinate_reduction_budget (a b : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      (p + a) ^ a ≤ (p + C) ^ C ∧
      ((p + a) ^ a + b) ^ b ≤ (p + C) ^ C ∧
      3 * p + (p + a) ^ a + 1 ≤ (p + C) ^ C := by
  let X : Polynomial ℕ := Polynomial.X
  let Y := (X + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (3 * X + Y + (Y + Polynomial.C b) ^ b + 2)
  refine ⟨C, hC, fun p hp => ?_⟩
  have hY : 0 ≤ (p + a) ^ a := by positivity
  have hZ : 0 ≤ ((p + a) ^ a + b) ^ b := by positivity
  have hb : 3 * p + (p + a) ^ a + ((p + a) ^ a + b) ^ b + 2 ≤ (p + C) ^ C := by
    simpa [X, Y, Polynomial.eval₂_pow] using hbudget p hp
  constructor
  · linarith only [hp, hY, hZ, hb]
  constructor <;> linarith only [hp, hY, hZ, hb]

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

def CoordinateErrorReductionStatement (σ : Type) [Fintype σ] [DecidableEq σ] (s C : ℕ) : Prop :=
  ∀ (i : σ) {L : Type} [LieRing L] [LieAlgebra ℚ L]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {d : ℕ} {D : RationalFilteredNilmanifold L s d} {p : ℝ}
    (T : D.Niltest (fun _ : σ => 1)), 2 ≤ p → T.ComplexityLE p →
    ∀ {G X : Type} (H : Finset G), H.Nonempty →
    ∀ (S : G → Finset X) (b : G → σ → ℤ) (n : G → X → ℤ) (f : G → X → ℂ),
    (∀ h ∈ H, (S h).Nonempty) → (∀ h ∈ H, ∀ x ∈ S h, ‖f h x‖ ≤ Real.exp p) →
    (∀ h ∈ H, Real.exp (-p) ≤
      ‖𝔼 x ∈ S h, f h x * T.eval (Function.update (b h) i (n h x))‖) →
    ∃ (weight : ℤ → ℂ) (Q : Finset G), (∀ z, ‖weight z‖ ≤ 1) ∧ Q ⊆ H ∧ Q.Nonempty ∧
      Real.exp (-((p + C) ^ C)) * (H.card : ℝ) ≤ (Q.card : ℝ) ∧
      ∀ h ∈ Q, ∃ v : ℤ → ℂ,
        (∀ z, ‖v z‖ ≤ 1) ∧
        Nonempty (NativeIntegerExpansion (fun _ : Unit => 1) (s - 1) ((p + C) ^ C)
          (fun x => v (x ()))) ∧
        Real.exp (-((p + C) ^ C)) ≤
          ‖𝔼 x ∈ S h, f h x * weight (n h x) * v (n h x)‖

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

attribute [local instance] NativeCoordinateSplit.lie NativeCoordinateSplit.algebra
  NativeCoordinateSplit.topology NativeCoordinateSplit.topologicalAdd
  NativeCoordinateSplit.continuousSMul NativeCoordinateSplit.hausdorff

theorem exists_coordinate_error_reduction (σ : Type) [Fintype σ] [DecidableEq σ] [Nonempty σ]
    (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧ CoordinateErrorReductionStatement σ s C := by
  obtain ⟨a, _, hsplit⟩ := exists_coordinate_niltest_splitting σ s 2
  obtain ⟨b, _, hfreeze⟩ := NativeCoordinateSplit.exists_second_expansion_budget σ s
  obtain ⟨C, hC, hbudget⟩ := exists_coordinate_reduction_budget a b
  refine ⟨C, hC, ?_⟩
  intro i L _ _ _ _ _ _ d D p T hp hT G X H hH S z n f hS hf hcorr
  have hp0 : 0 ≤ p := le_trans (by norm_num) hp
  let U := T.conjugate.expNormalize p
  let epsilon := Real.exp (-(3 * p + 1))
  have hscale : 1 / epsilon ≤ Real.exp ((p + 2) ^ 2) := by
    dsimp [epsilon]
    rw [one_div, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    nlinarith only [hp0, sq_nonneg p]
  obtain ⟨R⟩ := hsplit i U (T.conjugate.expNormalize_complexity hT)
    (T.conjugate.expNormalize_norm hT) epsilon (Real.exp_pos _) hscale
  let sample (h : G) (x : X) := Function.update (z h) i (n h x)
  let f₀ (h : G) (x : X) := (Real.exp (-p) : ℂ) * f h x
  have hf₀ : ∀ h ∈ H, ∀ x ∈ S h, ‖f₀ h x‖ ≤ 1 :=
    fun h hh x hx => exp_scaled_norm_le_one (hf h hh x hx)
  have hc₀ : ∀ h ∈ H, Real.exp (-(3 * p)) ≤
      ‖𝔼 x ∈ S h, f₀ h x * star (U.eval (sample h x))‖ := by
    intro h hh
    have hc := finite_double_normalization (S h) (f h) (fun x => T.eval (sample h x)) p (hcorr h hh)
    simpa only [f₀, U, RationalFilteredNilmanifold.Niltest.expNormalize_eval,
      RationalFilteredNilmanifold.Niltest.eval_conjugate, star_mul,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_conj, mul_assoc, mul_left_comm, mul_comm] using hc
  have hepsilon : epsilon ≤ Real.exp (-(3 * p)) / 2 := by
    simpa only [epsilon, show -(3 * p + 1) = -(3 * p) - 1 by ring] using
      exp_sub_one_le_half_exp (-(3 * p))
  obtain ⟨j, Q, hQH, hQ, hsize, hterm⟩ := R.exists_fixed_correlating_term
    H hH S hS sample f₀ (Real.exp_pos _) hepsilon hf₀ hc₀
  let weight (x : ℤ) := star (R.firstFactor j x)
  have hweight (x : ℤ) : ‖weight x‖ ≤ 1 := by
    simpa only [weight, norm_star] using R.firstFactor_norm j x
  have hfirst (h : G) (x : X) : (R.test false j).eval (sample h x) = R.firstFactor j (n h x) := by
    simpa only [sample, Function.update_self] using R.first_eval_firstFactor j (sample h x)
  have hsmall : Real.exp (-(3 * p + (p + a) ^ a + 1)) ≤
      Real.exp (-(3 * p)) / (2 * Real.exp ((p + a) ^ a)) := by
    calc
      _ = Real.exp (-(3 * p + (p + a) ^ a) - 1) := by congr 1; ring
      _ ≤ Real.exp (-(3 * p + (p + a) ^ a)) / 2 := exp_sub_one_le_half_exp _
      _ = _ := by
        rw [show -(3 * p + (p + a) ^ a) = -(3 * p) - (p + a) ^ a by ring, Real.exp_sub]
        ring
  refine ⟨weight, Q, hweight, hQH, hQ, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (neg_le_neg (hbudget p hp0).1)) (Nat.cast_nonneg H.card)).trans hsize
  · intro h hh
    let v (x : ℤ) := star ((R.test true j).eval (Function.update (z h) i x))
    obtain ⟨E, _⟩ := hfreeze R j (z h)
    refine ⟨v, ?_, ⟨E.conjugate.mono (hbudget p hp0).2.1⟩, ?_⟩
    · intro x
      simpa only [v, norm_star] using ((R.test true j).norm_eval_le (Function.update (z h) i x)).trans
        (show ((R.test true j).normBound : ℝ) ≤ 1 from R.test_norm true j)
    · have hc : Real.exp (-(3 * p)) / (2 * Real.exp ((p + a) ^ a)) ≤
          ‖𝔼 x ∈ S h, ((Real.exp (-p) : ℂ) * f h x) * (weight (n h x) * v (n h x))‖ := by
        simpa only [f₀, hfirst, weight, v, sample, star_mul,
          mul_assoc, mul_left_comm, mul_comm] using hterm h hh
      have hout := finite_remove_normalization (S h) (f h)
        (fun x => weight (n h x) * v (n h x)) hp0 hc
      have hthreshold := (Real.exp_le_exp.mpr (neg_le_neg (hbudget p hp0).2.2)).trans
        (hsmall.trans hout)
      simpa only [mul_assoc] using hthreshold

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.RankInvariantNiltestBudget
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.DegreeRankStructure

open NilpotentLieBCHGroup
open scoped TensorProduct NNReal

variable {L σ : Type*} [LieRing L] [LieAlgebra ℚ L] {s r d n : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} (R : D.DegreeRankStructure (r + 1))
  [TopologicalSpace (ℝ ⊗[ℚ] (L ⧸ R.filtration.layerIdeal s (r + 1)))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ R.filtration.layerIdeal s (r + 1)))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (L ⧸ R.filtration.layerIdeal s (r + 1)))]
  [T2Space (ℝ ⊗[ℚ] (L ⧸ R.filtration.layerIdeal s (r + 1)))]

theorem exists_rankInvariant_niltest
    (Q : RationalFilteredNilmanifold (L ⧸ R.filtration.layerIdeal s (r + 1)) s n)
    (hQF : Q.filtration = D.filtration.quotientLie
      (R.filtration.layerIdeal s (r + 1)) R.terminal_le_topRankIdeal)
    (hQL : Q.lattice = D.lattice.map (D.filtration.quotientStepHom
      (R.filtration.layerIdeal s (r + 1)) R.terminal_le_topRankIdeal))
    {w : σ → ℕ} (T : D.Niltest w)
    (hinv : ∀ z ∈ R.realSubgroup s (r + 1), ∀ x, T.observable (z • x) = T.observable x)
    (H : ℕ) (hH : 1 ≤ H)
    (he : ∀ i j, RationalHeightLE (Q.basis.repr
      (lieQuotientMap (R.filtration.layerIdeal s (r + 1)) (D.basis j)) i) H)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants Q.basis i j k) H) :
    ∃ S : Q.Niltest w,
      S.orbit = R.rankQuotientOrbit Q hQF T.orbit ∧
      S.normBound = T.normBound ∧
      S.lipBound = rationalReconstructionLipschitzBound s d n H T.lipBound T.normBound ∧
      (∀ x : D.RealGroup, S.observable (QuotientGroup.mk
        (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := Q.filtration.lowerCentralSeries_eq_bot)
          (lieQuotientMap (R.filtration.layerIdeal s (r + 1))) x)) =
        T.observable (QuotientGroup.mk x)) ∧
      ∀ x, S.eval x = T.eval x := by
  have hcover : Q.lattice ≤ D.lattice.map
      (mapOfSteps (lieQuotientMap (R.filtration.layerIdeal s (r + 1)))) := by
    rw [hQL]
    exact le_rfl
  obtain ⟨f, hf, hfLip, hfBound⟩ := exists_lipschitz_realification_reconstruction
    D.basis Q.basis (lieQuotientMap (R.filtration.layerIdeal s (r + 1)))
    (lieQuotientMap_surjective _) D.lattice Q.lattice hcover
    D.grid Q.grid H D.grid_pos Q.grid_pos hH D.outer_grid Q.outer_grid he hc
    T.observable (fun k hk x => hinv k (by
      apply (realification_mkQ_eq_zero_iff
        (R.filtration.layerIdeal s (r + 1)).toSubmodule k.coord).mp
      exact congrArg (fun z : Q.RealGroup => z.coord) (MonoidHom.mem_ker.mp hk))
      (QuotientGroup.mk x)) T.lipBound T.normBound T.lipschitz T.norm_le
  let S : Q.Niltest w := {
    orbit := R.rankQuotientOrbit Q hQF T.orbit
    observable := f
    normBound := T.normBound
    lipBound := rationalReconstructionLipschitzBound s d n H T.lipBound T.normBound
    norm_le := hfBound
    lipschitz := by
      let : MetricSpace (Q.RealGroup ⧸ Q.lattice.map realificationHom) :=
        realificationQuotientMetricSpace Q.basis Q.lattice Q.grid Q.grid_pos Q.outer_grid
      exact hfLip.weaken (by simp only [Fintype.card_fin]; exact le_rfl)
  }
  refine ⟨S, rfl, rfl, rfl, hf, ?_⟩
  intro x
  exact (congrArg (fun z : Q.RealGroup => f (QuotientGroup.mk z))
    (R.rankQuotientOrbit_eval Q hQF T.orbit x)).trans (hf _)

end Erdos3.RationalFilteredNilmanifold.DegreeRankStructure

end

section

namespace Erdos3.RationalFilteredNilmanifold.DegreeRankStructure

open scoped TensorProduct NNReal

theorem exists_rankInvariant_niltest_budget (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L σ : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {r d n : ℕ} {D : RationalFilteredNilmanifold L s d} (R : D.DegreeRankStructure (r + 1))
      [TopologicalSpace (ℝ ⊗[ℚ] (L ⧸ R.filtration.layerIdeal s (r + 1)))]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ R.filtration.layerIdeal s (r + 1)))]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] (L ⧸ R.filtration.layerIdeal s (r + 1)))]
      [T2Space (ℝ ⊗[ℚ] (L ⧸ R.filtration.layerIdeal s (r + 1)))]
      (Q : RationalFilteredNilmanifold (L ⧸ R.filtration.layerIdeal s (r + 1)) s n)
      (hQF : Q.filtration = D.filtration.quotientLie
        (R.filtration.layerIdeal s (r + 1)) R.terminal_le_topRankIdeal)
      (_hQL : Q.lattice = D.lattice.map
        (D.filtration.quotientStepHom (R.filtration.layerIdeal s (r + 1)) R.terminal_le_topRankIdeal))
      {w : σ → ℕ} (T : D.Niltest w) (p : ℝ),
      0 ≤ p → T.ComplexityLE p → Q.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (Q.basis.repr
        (lieQuotientMap (R.filtration.layerIdeal s (r + 1)) (D.basis j)) i) ≤ p) →
      (∀ z ∈ R.realSubgroup s (r + 1), ∀ x,
        T.observable (z • x) = T.observable x) →
      ∃ S : Q.Niltest w, S.orbit = R.rankQuotientOrbit Q hQF T.orbit ∧
        S.normBound = T.normBound ∧ S.ComplexityLE ((p + C) ^ C) ∧
        (∀ x : D.RealGroup, S.observable (QuotientGroup.mk
          (NilpotentLieBCHGroup.realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
            (hM := Q.filtration.lowerCentralSeries_eq_bot)
            (lieQuotientMap (R.filtration.layerIdeal s (r + 1))) x)) =
          T.observable (QuotientGroup.mk x)) ∧
        ∀ x, S.eval x = T.eval x := by
  obtain ⟨a, _, hcost⟩ := exists_rationalReconstructionLipschitzBound_exp s
  let X : Polynomial ℕ := Polynomial.X
  let P := (X + 1 + Polynomial.C a) ^ a + X + 4
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro L σ _ _ _ _ _ _ r d n D R _ _ _ _ Q hQF hQL w T p hp hT hQ he hinv
  let H := ⌈Real.exp p⌉₊
  obtain ⟨S, hSo, hSn, hSl, hSp, hSe⟩ := R.exists_rankInvariant_niltest Q hQF hQL T hinv H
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
  refine ⟨S, hSo, hSn, ⟨hQ.mono Q ((by linarith : p ≤ r + p + 4).trans hbound), ?_⟩, hSp, hSe⟩
  exact ((Real.log_le_iff_le_exp (by positivity)).mpr hnum).trans hbound

end Erdos3.RationalFilteredNilmanifold.DegreeRankStructure

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.FreeDegreeRankNilmanifold
noncomputable section
namespace OAI

section

namespace Erdos3

theorem scaledIntegerGrid_le_denominatorGrid {ι : Type*} (a b : ℕ) :
    (scaledIntegerGrid a : Set (ι → ℚ)) ⊆ denominatorGrid b := by
  rintro x ⟨z, rfl⟩
  exact ((show IntegralVector (fun i => (z i : ℚ)) from ⟨z, fun _ => rfl⟩).nat_smul a).nat_smul b

namespace DegreeRankLieFiltration

open Module

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r d : ℕ}
  (F : DegreeRankLieFiltration L s r) (b : Basis (Fin d) ℚ L)
  (htail : ∀ i j, ∃ c ≤ d, F.layer i j = basisTail b c)

noncomputable def tailLayerBasis (i j : ℕ) :
    Basis (Fin (finrank ℚ (F.layer i j))) ℚ (F.layer i j) :=
  basisOfTail b (F.layer i j) (Classical.choose (htail i j)) (Classical.choose_spec (htail i j)).2

theorem tailLayerBasis_height (i j : ℕ) (a : Fin (finrank ℚ (F.layer i j))) (k : Fin d) :
    RationalHeightLE (b.repr (F.tailLayerBasis b htail i j a : L) k) 1 :=
  basisOfTail_height b (F.layer i j) (Classical.choose (htail i j)) (Classical.choose_spec (htail i j)).2 a k

variable (B : ℕ) (hB : 0 < B)
  (hstable : ∀ x ∈ coordinateGridModule b B, ∀ y ∈ coordinateGridModule b B,
    lieBCH s x y ∈ coordinateGridModule b B)

noncomputable def integralGridNilmanifold : RationalFilteredNilmanifold L s d where
  filtration := F.associatedDegree
  basis := b
  layerBasis i := F.tailLayerBasis b htail (i.val + 1) 0
  lattice := coordinateGridBCHSubgroup b B F.associatedDegree.lowerCentralSeries_eq_bot hstable
  grid := B
  grid_pos := hB
  inner_grid := by
    rw [coordinateGridBCHSubgroup_coordinates]
  outer_grid := by
    rw [coordinateGridBCHSubgroup_coordinates]
    exact scaledIntegerGrid_le_denominatorGrid B B

noncomputable def integralGridDegreeRank :
    (F.integralGridNilmanifold b htail B hB hstable).DegreeRankStructure r where
  filtration := F
  associated := rfl
  basis i j := F.tailLayerBasis b htail i.val j.val

theorem integralGridNilmanifold_basis : (F.integralGridNilmanifold b htail B hB hstable).basis = b := rfl

theorem integralGridDegreeRank_filtration :
    (F.integralGridDegreeRank b htail B hB hstable).filtration = F := rfl

theorem integralGridNilmanifold_coordinates :
    bchSubgroupCoordinates (F.integralGridNilmanifold b htail B hB hstable).basis
      (F.integralGridNilmanifold b htail B hB hstable).lattice = scaledIntegerGrid B :=
  coordinateGridBCHSubgroup_coordinates b B F.associatedDegree.lowerCentralSeries_eq_bot hstable

theorem integralGridDegreeRank_complexity {p : ℝ} (hp : 0 ≤ p) (hd : (d : ℝ) ≤ p)
    (hgrid : (B : ℝ) ≤ Real.exp p)
    (hc : ∀ i j k, rationalLogHeight (lieStructureConstants b i j k) ≤ p) :
    (F.integralGridDegreeRank b htail B hB hstable).ComplexityLE p := by
  have hone : ((1 : ℕ) : ℝ) ≤ Real.exp p := by
    simpa only [Nat.cast_one, Real.exp_zero] using Real.exp_le_exp.mpr hp
  refine ⟨⟨hd, hgrid, hc, ?_⟩, ?_⟩
  · intro i a k
    exact rationalLogHeight_le_of_height (F.tailLayerBasis_height b htail (i.val + 1) 0 a k) hone
  · intro i j a k
    exact rationalLogHeight_le_of_height (F.tailLayerBasis_height b htail i.val j.val a k) hone

end DegreeRankLieFiltration

end Erdos3

end

section

namespace Erdos3

open Module

theorem exists_controlled_nilmanifold_of_tails (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (L : Type*) [LieRing L] [LieAlgebra ℚ L] (r d : ℕ)
      (F : DegreeRankLieFiltration L s r) (b : Basis (Fin d) ℚ L),
      (∀ i j, ∃ c ≤ d, F.layer i j = basisTail b c) →
      ∀ (l : ℕ), 0 < l → ∀ (p : ℝ), 0 ≤ p → (d : ℝ) ≤ p → (l : ℝ) ≤ Real.exp p →
      (∀ i j k, rationalLogHeight (lieStructureConstants b i j k) ≤ p) →
      p ≤ (p + C) ^ C ∧ ∃ D : RationalFilteredNilmanifold L s d,
        ∃ R : D.DegreeRankStructure r, D.basis = b ∧ R.filtration = F ∧
          l ∣ D.grid ∧ bchSubgroupCoordinates D.basis D.lattice = scaledIntegerGrid D.grid ∧
          R.ComplexityLE ((p + C) ^ C) := by
  obtain ⟨C, hC, hgrid⟩ := exists_controlled_integral_grid s
  refine ⟨C, hC, ?_⟩
  intro L _ _ r d F b htail l hl p hp hd hlp hc
  obtain ⟨hpC, B, hB, hdiv, hBbound, hstable⟩ := hgrid L (Fin d) b
    F.associatedDegree.lowerCentralSeries_eq_bot l hl p hp
    (by simpa only [Fintype.card_fin] using hd) hlp hc
  refine ⟨hpC, F.integralGridNilmanifold b htail B hB hstable,
    F.integralGridDegreeRank b htail B hB hstable, rfl, rfl, hdiv,
    F.integralGridNilmanifold_coordinates b htail B hB hstable, ?_⟩
  exact F.integralGridDegreeRank_complexity b htail B hB hstable
    (hp.trans hpC) (hd.trans hpC) hBbound (fun i j k => (hc i j k).trans hpC)

end Erdos3

end

section

namespace Erdos3

open Module
open scoped Matrix

theorem exists_free_degree_rank_nilmanifold (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (X : Type*) [Fintype X] (r : ℕ) (hr : r ≤ s)
      (w : X → ℕ) (hw : ∀ x, 0 < w x) (l : ℕ), 0 < l →
      ∀ (p : ℝ), 0 ≤ p → (Fintype.card X : ℝ) ≤ p → (l : ℝ) ≤ Real.exp p →
      ∃ D : RationalFilteredNilmanifold (FreeDegreeRankLieAlgebra X s r w hw) s
          (finrank ℚ (FreeDegreeRankLieAlgebra X s r w hw)),
        ∃ R : D.DegreeRankStructure r,
          R.filtration = FreeDegreeRankLieAlgebra.filtration X s r w hw hr ∧
          R.ComplexityLE ((p + C) ^ C) ∧ IsCentralLieBasis D.basis ∧ l ∣ D.grid ∧
          bchSubgroupCoordinates D.basis D.lattice = scaledIntegerGrid D.grid ∧
          (∀ x ∈ FreeNilpotentLieAlgebra.treeGenerators X s, ∀ i,
            rationalLogHeight (D.basis.repr (FreeDegreeRankLieAlgebra.projection X s r w hw x) i) ≤ (p + C) ^ C) ∧
          ∃ e : Basis (Fin (finrank ℚ (FreeNilpotentLieAlgebra X s))) ℚ (FreeNilpotentLieAlgebra X s),
            (∀ i, e i ∈ FreeNilpotentLieAlgebra.treeGenerators X s) ∧
            (finrank ℚ (FreeNilpotentLieAlgebra X s) : ℝ) ≤ (p + C) ^ C ∧
            ∃ S : Matrix (Fin (finrank ℚ (FreeNilpotentLieAlgebra X s)))
                (Fin (finrank ℚ (FreeDegreeRankLieAlgebra X s r w hw))) ℚ,
              LinearMap.toMatrix e D.basis (FreeDegreeRankLieAlgebra.projection X s r w hw).toLinearMap * S = 1 ∧
              ∀ i j, rationalLogHeight (S i j) ≤ (p + C) ^ C := by
  obtain ⟨a, _, hfree⟩ := exists_adapted_free_degree_rank_model s
  obtain ⟨c, _, hnative⟩ := exists_controlled_nilmanifold_of_tails s
  let Q : Polynomial ℕ := Polynomial.X + (Polynomial.X + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (Q + (Q + Polynomial.C c) ^ c)
  refine ⟨C, hC, ?_⟩
  intro X _ r hr w hw l hl p hp hX hlp
  let B := (p + a) ^ a
  let T := p + B
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hBT : B ≤ T := le_add_of_nonneg_left hp
  have hpT : p ≤ T := le_add_of_nonneg_right hB
  have hT : 0 ≤ T := hp.trans hpT
  have hsum : T + (T + c) ^ c ≤ (p + C) ^ C := by
    simpa [Q, T, B, Polynomial.eval₂_pow] using hbudget p hp
  have hTC : T ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ (T + c) ^ c)).trans hsum
  have hNC : (T + c) ^ c ≤ (p + C) ^ C := (le_add_of_nonneg_left hT).trans hsum
  obtain ⟨hdim, b, hcentral, htail, hstructure, htree, e, he, hdim₀, S, hS, hSH⟩ :=
    hfree X r hr w hw p hp hX
  obtain ⟨_, D, R, hb, hR, hdiv, hcoords, hcomplexity⟩ :=
    hnative (FreeDegreeRankLieAlgebra X s r w hw) r _
      (FreeDegreeRankLieAlgebra.filtration X s r w hw hr) b htail l hl T hT
      (hdim.trans hBT) (hlp.trans (Real.exp_le_exp.mpr hpT))
      (fun i j k => (hstructure i j k).trans hBT)
  refine ⟨D, R, hR, hcomplexity.mono R hNC, ?_, hdiv, hcoords, ?_, e, he,
    hdim₀.trans (hBT.trans hTC), S, ?_, fun i j => (hSH i j).trans (hBT.trans hTC)⟩
  · rw [hb]
    exact hcentral
  · intro x hx i
    rw [hb]
    exact (htree x hx i).trans (hBT.trans hTC)
  · rw [hb]
    exact hS

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.BoundedRankIntegralModel
noncomputable section
namespace OAI

section

namespace Erdos3.DegreeRankLieFiltration

open Module

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r d : ℕ}
  (F : DegreeRankLieFiltration L s r) (e : Basis (Fin d) ℚ L)
  (b : ∀ i : Fin (s + 1), Basis (Fin (finrank ℚ (F.associatedDegree.layer (i.val + 1))))
    ℚ (F.associatedDegree.layer (i.val + 1)))
  (c : ∀ i j : Fin (s + 1), Basis (Fin (finrank ℚ (F.layer i.val j.val)))
    ℚ (F.layer i.val j.val))
  (B : ℕ) (hB : 0 < B)
  (hstable : ∀ x ∈ coordinateGridModule e B, ∀ y ∈ coordinateGridModule e B,
    lieBCH s x y ∈ coordinateGridModule e B)

noncomputable def boundedRankIntegralModel : RationalFilteredNilmanifold L s d where
  filtration := F.associatedDegree
  basis := e
  layerBasis := b
  lattice := coordinateGridBCHSubgroup e B F.associatedDegree.lowerCentralSeries_eq_bot hstable
  grid := B
  grid_pos := hB
  inner_grid := by rw [coordinateGridBCHSubgroup_coordinates]
  outer_grid := by
    rw [coordinateGridBCHSubgroup_coordinates]
    exact scaledIntegerGrid_le_denominatorGrid B B

noncomputable def boundedRankIntegralStructure :
    (F.boundedRankIntegralModel e b B hB hstable).DegreeRankStructure r where
  filtration := F
  associated := rfl
  basis := c

theorem boundedRankIntegralModel_coordinates :
    bchSubgroupCoordinates (F.boundedRankIntegralModel e b B hB hstable).basis
      (F.boundedRankIntegralModel e b B hB hstable).lattice = scaledIntegerGrid B :=
  coordinateGridBCHSubgroup_coordinates e B F.associatedDegree.lowerCentralSeries_eq_bot hstable

theorem boundedRankIntegralStructure_complexity {H : ℕ}
    (hb : ∀ i a j, RationalHeightLE (e.repr (b i a).val j) H)
    (hc : ∀ i j a k, RationalHeightLE (e.repr (c i j a).val k) H)
    (hbracket : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H)
    {p : ℝ} (hd : (d : ℝ) ≤ p) (hgrid : (B : ℝ) ≤ Real.exp p)
    (hheight : (H : ℝ) ≤ Real.exp p) :
    (F.boundedRankIntegralStructure e b c B hB hstable).ComplexityLE p :=
  ⟨⟨hd, hgrid, fun i j k => rationalLogHeight_le_of_height (hbracket i j k) hheight,
    fun i a j => rationalLogHeight_le_of_height (hb i a j) hheight⟩,
    fun i j a k => rationalLogHeight_le_of_height (hc i j a k) hheight⟩

omit B hB hstable in
theorem exists_bounded_rank_integral_model {H : ℕ}
    (hb : ∀ i a j, RationalHeightLE (e.repr (b i a).val j) H)
    (hc : ∀ i j a k, RationalHeightLE (e.repr (c i j a).val k) H)
    (hbracket : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H)
    (l : ℕ) (hl : 0 < l) :
    ∃ B : ℕ, 0 < B ∧ l ∣ B ∧ B ≤ bchIntegralDenominatorBound s * H ^ (d ^ 3) * l ∧
      ∃ D : RationalFilteredNilmanifold L s d, ∃ T : D.DegreeRankStructure r,
        T.filtration = F ∧ D.basis = e ∧ D.grid = B ∧
        bchSubgroupCoordinates D.basis D.lattice = scaledIntegerGrid B ∧
        ∀ p : ℝ, (d : ℝ) ≤ p → (B : ℝ) ≤ Real.exp p → (H : ℝ) ≤ Real.exp p → T.ComplexityLE p := by
  obtain ⟨B, hB, hdiv, hbound, hstable⟩ :=
    exists_bch_stable_integral_grid e F.associatedDegree.lowerCentralSeries_eq_bot l hl hbracket
  exact ⟨B, hB, hdiv, by simpa only [Fintype.card_fin] using hbound,
    F.boundedRankIntegralModel e b B hB hstable,
    F.boundedRankIntegralStructure e b c B hB hstable, rfl, rfl, rfl,
    F.boundedRankIntegralModel_coordinates e b B hB hstable,
    fun _ hd hg hh => F.boundedRankIntegralStructure_complexity e b c B hB hstable
      hb hc hbracket hd hg hh⟩

omit B hB hstable in
theorem exists_bounded_rank_integral_model_with_frequency {H : ℕ}
    (hb : ∀ i a j, RationalHeightLE (e.repr (b i a).val j) H)
    (hc : ∀ i j a k, RationalHeightLE (e.repr (c i j a).val k) H)
    (hbracket : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H)
    (ξ : L →ₗ[ℚ] ℚ) (hξ : ∀ i, RationalHeightLE (ξ (e i)) H)
    (l : ℕ) (hl : 0 < l) :
    ∃ B : ℕ, 0 < B ∧ l ∣ B ∧
      B ≤ bchIntegralDenominatorBound s * H ^ (d ^ 3) * (l * H ^ d) ∧
      ∃ D : RationalFilteredNilmanifold L s d, ∃ T : D.DegreeRankStructure r,
        T.filtration = F ∧ D.basis = e ∧ D.grid = B ∧
        bchSubgroupCoordinates D.basis D.lattice = scaledIntegerGrid B ∧
        (∀ z : D.filtration.Group, z ∈ D.lattice → ∃ n : ℤ, ξ z.coord = n) ∧
        ∀ p : ℝ, (d : ℝ) ≤ p → (B : ℝ) ≤ Real.exp p → (H : ℝ) ≤ Real.exp p → T.ComplexityLE p := by
  classical
  let k := arrayDenominator (fun i => ξ (e i))
  have hk : 0 < k := arrayDenominator_pos _
  have hkH : k ≤ H ^ d := by
    simpa only [Fintype.card_fin] using arrayDenominator_le (fun i => ξ (e i)) (fun i => (hξ i).2)
  obtain ⟨B, hB, hdiv, hbound, D, T, hTF, hDe, hDB, hcoords, hcomplex⟩ :=
    F.exists_bounded_rank_integral_model e b c hb hc hbracket (l * k) (Nat.mul_pos hl hk)
  refine ⟨B, hB, (dvd_mul_right l k).trans hdiv,
    hbound.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left l hkH)),
    D, T, hTF, hDe, hDB, hcoords, ?_, hcomplex⟩
  intro z hz
  have hgrid : D.basis.equivFun z.coord ∈ scaledIntegerGrid B := by
    rw [← hcoords]
    change (⟨D.basis.equivFun.symm (D.basis.equivFun z.coord)⟩ : D.filtration.Group) ∈ D.lattice
    simpa only [LinearEquiv.symm_apply_apply] using hz
  rw [hDe] at hgrid
  exact coordinateGrid_functional_integral e ξ k B ((dvd_mul_left k l).trans hdiv)
    (fun i => ⟨clearedArray (fun j => ξ (e j)) i, (clearedArray_cast _ i).symm⟩) hgrid

end Erdos3.DegreeRankLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.MultidegreeIntegralModel
noncomputable section
namespace OAI

section

namespace Erdos3.MultidegreeLieFiltration

open Module

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s d : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)
  (e : Basis (Fin d) ℚ L)
  (b : ∀ a, Basis (Fin (finrank ℚ (F.layer a))) ℚ (F.layer a))
  {H : ℕ} (hb : ∀ a i j, RationalHeightLE (e.repr ((b a) i).val j) H)
  (B : ℕ) (hB : 0 < B)
  (hstable : ∀ x ∈ coordinateGridModule e B, ∀ y ∈ coordinateGridModule e B,
    lieBCH s x y ∈ coordinateGridModule e B)

noncomputable def boundedIntegralModel : RationalFilteredNilmanifold L s d where
  filtration := F.ordinary
  basis := e
  layerBasis i := (F.exists_bounded_ordinaryLayer_basis b e hb (i.val + 1)).choose
  lattice := coordinateGridBCHSubgroup e B F.ordinary.lowerCentralSeries_eq_bot hstable
  grid := B
  grid_pos := hB
  inner_grid := by rw [coordinateGridBCHSubgroup_coordinates]
  outer_grid := by
    rw [coordinateGridBCHSubgroup_coordinates]
    exact scaledIntegerGrid_le_denominatorGrid B B

noncomputable def boundedIntegralStructure :
    (F.boundedIntegralModel e b hb B hB hstable).MultidegreeStructure bound where
  filtration := F
  ordinary := rfl
  basis a := b (fun i => (a i).val)

theorem boundedIntegralModel_basis : (F.boundedIntegralModel e b hb B hB hstable).basis = e := rfl

theorem boundedIntegralStructure_filtration :
    (F.boundedIntegralStructure e b hb B hB hstable).filtration = F := rfl

theorem boundedIntegralModel_coordinates :
    bchSubgroupCoordinates (F.boundedIntegralModel e b hb B hB hstable).basis
      (F.boundedIntegralModel e b hb B hB hstable).lattice = scaledIntegerGrid B :=
  coordinateGridBCHSubgroup_coordinates e B F.ordinary.lowerCentralSeries_eq_bot hstable

theorem boundedIntegralStructure_complexity {p : ℝ} (hd : (d : ℝ) ≤ p)
    (hgrid : (B : ℝ) ≤ Real.exp p) (hheight : (H : ℝ) ≤ Real.exp p)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) :
    (F.boundedIntegralStructure e b hb B hB hstable).ComplexityLE p := by
  refine ⟨⟨hd, hgrid, ?_, ?_⟩, ?_⟩
  · exact fun i j k => rationalLogHeight_le_of_height (hc i j k) hheight
  · intro i j k
    exact rationalLogHeight_le_of_height
      ((F.exists_bounded_ordinaryLayer_basis b e hb (i.val + 1)).choose_spec j k) hheight
  · intro a i j
    exact rationalLogHeight_le_of_height (hb (fun k => (a k).val) i j) hheight

omit B hB hstable in
include b hb in
theorem exists_bounded_integral_model
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H)
    (l : ℕ) (hl : 0 < l) :
    ∃ B : ℕ, 0 < B ∧ l ∣ B ∧ B ≤ bchIntegralDenominatorBound s * H ^ (d ^ 3) * l ∧
      ∃ D : RationalFilteredNilmanifold L s d, ∃ M : D.MultidegreeStructure bound,
        M.filtration = F ∧ D.basis = e ∧ D.grid = B ∧
        bchSubgroupCoordinates D.basis D.lattice = scaledIntegerGrid B ∧
        ∀ p : ℝ, (d : ℝ) ≤ p → (B : ℝ) ≤ Real.exp p → (H : ℝ) ≤ Real.exp p → M.ComplexityLE p := by
  obtain ⟨B, hB, hdiv, hbound, hstable⟩ :=
    exists_bch_stable_integral_grid e F.ordinary.lowerCentralSeries_eq_bot l hl hc
  refine ⟨B, hB, hdiv, ?_, F.boundedIntegralModel e b hb B hB hstable,
    F.boundedIntegralStructure e b hb B hB hstable, rfl, rfl, rfl,
    F.boundedIntegralModel_coordinates e b hb B hB hstable, ?_⟩
  · simpa only [Fintype.card_fin] using hbound
  · intro p hd hgrid hheight
    exact F.boundedIntegralStructure_complexity e b hb B hB hstable hd hgrid hheight hc

end Erdos3.MultidegreeLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.UniformRegularizedProfileComparison
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal ContDiff

theorem exists_retained_boolean_regularization_with_radius {Ω D α : Type*} [MeasurableSpace Ω]
    [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
    {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
    [∀ d, Fintype (O d)] [∀ d, DecidableEq (O d)] [∀ d, Nonempty (O d)]
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (sets : ∀ d, O d → Finset α)
    (hsets : ∀ d, Function.Injective (sets d)) (hcard : ∀ d o, (sets d o).card ≤ h d)
    (block : ∀ d, O d → B d) (hblock : ∀ d, Function.Injective (block d))
    (c₀ C : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧
      (δ : ℝ) = booleanRegularizationRadius (B := B) (O := O) (α := α) h c₀ C A T ε ∧
      ∀ (c : Ω → ∀ d, B d → ℝ) (b : Ω → (Σ d, O d) → ℝ),
      (∀ d j, Measurable (fun a => c a d j)) → Measurable b →
      ∀ μ : Measure Ω, IsProbabilityMeasure μ →
      (∀ᵐ a ∂μ, (∀ d o, c₀ d ≤ |c a d (block d o)|) ∧ (∀ d o, |c a d (block d o)| ≤ C d)) →
      ∀ φ : Ω × ((Σ d, O d) → ℝ) → ℝ, Measurable φ → (∀ p, ‖φ p‖ ≤ 1) →
      |(∫ p, regularizedImageDensity (jointBooleanSource h)
          (fun x => b p.1+jointBooleanSampler h (c p.1) sets x) δ p.2*φ p ∂μ.prod volume) -
        ∫ p, φ (p.1, b p.1+jointBooleanSampler h (c p.1) sets p.2) ∂μ.prod (jointBooleanSource h)| ≤ ε := by
  obtain ⟨δ, hδ, hδ1, heq, herr⟩ := exists_uniform_boolean_regularization_with_radius h hh sets hsets hcard block hblock
    c₀ C hc₀ hC ψ hψ hrange hzero hone A T hLip hTransition hε
  refine ⟨δ, hδ, hδ1, heq, ?_⟩
  intro c b hc hb μ hμ hgood φ hφ hbound
  let : IsProbabilityMeasure μ := hμ
  have hU : Measurable (fun p : Ω × (JointBlockParameter B h α → ℝ) =>
      b p.1+jointBooleanSampler h (c p.1) sets p.2) :=
    (hb.comp measurable_fst).add (jointBooleanSampler_measurable_frozen h sets c hc)
  apply conditionalRegularizedDensity_test_error μ (jointBooleanSource h) _ hU δ hδ _ φ hφ hbound
  filter_upwards [hgood] with a ha
  exact herr (c a) ha.1 ha.2 (b a)

theorem exists_retained_boolean_regularization {Ω D α : Type*} [MeasurableSpace Ω]
    [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
    {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
    [∀ d, Fintype (O d)] [∀ d, DecidableEq (O d)] [∀ d, Nonempty (O d)]
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (sets : ∀ d, O d → Finset α)
    (hsets : ∀ d, Function.Injective (sets d)) (hcard : ∀ d o, (sets d o).card ≤ h d)
    (block : ∀ d, O d → B d) (hblock : ∀ d, Function.Injective (block d))
    (c₀ C : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧
      ∀ (c : Ω → ∀ d, B d → ℝ) (b : Ω → (Σ d, O d) → ℝ),
      (∀ d j, Measurable (fun a => c a d j)) → Measurable b →
      ∀ μ : Measure Ω, IsProbabilityMeasure μ →
      (∀ᵐ a ∂μ, (∀ d o, c₀ d ≤ |c a d (block d o)|) ∧ (∀ d o, |c a d (block d o)| ≤ C d)) →
      ∀ φ : Ω × ((Σ d, O d) → ℝ) → ℝ, Measurable φ → (∀ p, ‖φ p‖ ≤ 1) →
      |(∫ p, regularizedImageDensity (jointBooleanSource h)
          (fun x => b p.1+jointBooleanSampler h (c p.1) sets x) δ p.2*φ p ∂μ.prod volume) -
        ∫ p, φ (p.1, b p.1+jointBooleanSampler h (c p.1) sets p.2) ∂μ.prod (jointBooleanSource h)| ≤ ε := by
  obtain ⟨δ, hpos, hone, _, herr⟩ := exists_retained_boolean_regularization_with_radius (Ω := Ω) h hh sets hsets hcard block hblock
    c₀ C hc₀ hC ψ hψ hrange hzero hone A T hLip hTransition hε
  exact ⟨δ, hpos, hone, herr⟩

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff NNReal BigOperators

theorem partitioned_coefficient_global_tolerance
    {Ω D G K Z α Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [Fintype D] [Fintype G] [Fintype Z] [Fintype α] [DecidableEq α]
    {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
    [∀ d, Nonempty (O d)]
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (P : D → Prop) [DecidablePred P]
    {L : {d // ¬P d} → Type*}
    (c : Ω → ∀ d : {d // ¬P d}, B d.val → ℝ)
    (hc : ∀ d b, Measurable (fun a => c a d b))
    (z : Ω → PartitionedProfileNoiseIndex G Z α B h P → ℝ)
    (hz : ∀ j, Measurable (fun a => z a j))
    (sets : ∀ d : {d // ¬P d}, O d.val → Finset α)
    (hsets : ∀ d, Function.Injective (sets d))
    (hcard : ∀ d o, (sets d o).card ≤ h d.val)
    (block : ∀ d : {d // ¬P d}, O d.val → B d.val)
    (hblock : ∀ d, Function.Injective (block d))
    (c₀ C : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (terms : ∀ d, Finset (L d)) (weight : ∀ d, L d → ℝ)
    (exponent : ∀ d, L d → K →₀ ℕ)
    (coefficientIndex : ∀ d, L d → PartitionedProfileNoiseIndex G Z α B h P)
    (inputIndex : K → Option α → PartitionedProfileNoiseIndex G Z α B h P ⊕
      PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d))
    {degree : ℕ}
    (htaildegree : ∀ d n, n ∈ terms d → (exponent d n).sum (fun _ e => e) ≤ degree)
    {Wsum : ℝ} (hWsum : 0 ≤ Wsum)
    (hwsum : ∀ d, (∑ n ∈ terms d, |weight d n|) ≤ Wsum)
    {ε : ℝ} (hε : 0 < ε) :
    let t := booleanMassPerturbationScale (B := B) (O := O) (α := α)
      (Z ⊕ (Σ d, SamplerCoefficientSlot G B h d)) h c₀ C A T degree Wsum ε
    0 < t ∧ t ≤ 1 ∧ ∀ s : ℝ, |s| ≤ t →
      ∀ μ : Measure Ω, IsProbabilityMeasure μ →
      (∀ᵐ a ∂μ, ∀ j, |z a j| ≤ 1) →
      (∀ᵐ a ∂μ, ∀ d o, c₀ d.val ≤ |c a d (block d o)|) →
      (∀ᵐ a ∂μ, ∀ d o, |c a d (block d o)| ≤ C d.val) →
      ∀ F : Ω × ((Σ d : {d // ¬P d}, O d.val) → ℝ) → Y, Measurable F →
      ∀ φ : Y → ℝ, Measurable φ → (∀ y, ‖φ y‖ ≤ 1) →
        |(∫ p, φ (F (p.1, jointBooleanSampler (fun d : {d // ¬P d} => h d.val)
              (c p.1) sets p.2)) ∂μ.prod (jointBooleanSource (fun d : {d // ¬P d} => h d.val))) -
          ∫ p, φ (F (p.1, coefficientArraySampler (fun d : {d // ¬P d} => h d.val)
            (c p.1) sets terms weight exponent coefficientIndex inputIndex s (z p.1) p.2))
              ∂μ.prod (jointBooleanSource (fun d : {d // ¬P d} => h d.val))| ≤ ε := by
  classical
  let η : D → ℝ := fun _ => (ε / 4) / ((Fintype.card D : ℝ) + 1)
  have hη (d : D) : 0 < η d := by dsimp [η]; positivity
  have hsum : (∑ d, η d) ≤ ε / 4 := by
    simp only [η, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have hsumP : (∑ d : {d // ¬P d}, η d.val) ≤ ∑ d, η d :=
    nonnegative_axis_sum_restrict_le (fun d => ¬P d) η (fun d => (hη d).le)
  let κ := fun d => canonicalCubeMinorThreshold Unit (O d) α (h d) (c₀ d) (η d)
  have hκ (d : D) : 0 < κ d :=
    canonicalCubeMinorThreshold_pos Unit (O d) α (hh d) (hc₀ d) (hη d)
  let r := fun d (_ : B d × Fin (h d)) =>
    scalarCubeProductBoundaryRadius (B d × Fin (h d)) α (η d / 2)
  have hr (d : D) (i : B d × Fin (h d)) : 0 < r d i :=
    scalarCubeProductBoundaryRadius_pos (B d × Fin (h d)) α (half_pos (hη d))
  let Kinv := jointBooleanInverseBudget (O := O) (α := α) h C κ
  let Hderiv := jointBooleanDerivativeBudget (B := B) (O := O) (α := α) h C
  let S := jointBooleanWeightBudget (O := O) (α := α) h C A T r κ
  have hS : 0 ≤ S := jointBooleanWeightBudget_nonneg h C hC A T r
    (fun d i => (hr d i).le) κ (fun d => (hκ d).le)
  let SP := jointBooleanWeightBudget (B := fun d : {d // ¬P d} => B d.val)
    (O := fun d : {d // ¬P d} => O d.val) (α := α)
    (fun d => h d.val) (fun d => C d.val) A T (fun d => r d.val) (fun d => κ d.val)
  have hSP : SP ≤ S := jointBooleanWeightBudget_restrict_le (fun d => ¬P d)
    h C hC A T r (fun d i => (hr d i).le) κ (fun d => (hκ d).le)
  let M := booleanMassToleranceC2 (B := B) (α := α)
    (Z ⊕ (Σ d, SamplerCoefficientSlot G B h d)) h degree Wsum
  have hM : 0 ≤ M := booleanMassToleranceC2_nonneg _ h degree hWsum
  have hMP : polynomialMassC2Budget
      (Fintype.card (PolynomialParameter (PartitionedProfileNoiseIndex G Z α B h P)
        (PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d))))
      (degree + 1) (booleanJetMassBudget (Fintype.card α) degree Wsum) = M :=
    partitionedMassToleranceC2_eq h P degree Wsum
  have hdim : (Fintype.card (PrincipalAxisParameter (B := B) (h := h) (α := α)
      (fun d => ¬P d)) : ℝ) ≤ Fintype.card (JointBlockParameter B h α) := by
    exact_mod_cast dependentAxis_card_restrict_le
      (fun d => BlockParameter (B d) (Fin (h d)) α) (fun d => ¬P d)
  have hout : (Fintype.card (Σ d : {d // ¬P d}, O d.val) : ℝ) ≤ Fintype.card (Σ d, O d) := by
    exact_mod_cast dependentAxis_card_restrict_le O (fun d => ¬P d)
  let Q := 1 + 2 * (Kinv : ℝ) * S + (Fintype.card (JointBlockParameter B h α) : ℝ) *
    ((2 * (Kinv : ℝ)) ^ 2 * ((Hderiv : ℝ) + 1))
  let QP := 1 + 2 * (Kinv : ℝ) * SP +
    (Fintype.card (PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d)) : ℝ) *
      ((2 * (Kinv : ℝ)) ^ 2 * ((Hderiv : ℝ) + 1))
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hQP : QP ≤ Q := by
    dsimp only [QP, Q]
    gcongr
  let t := polynomialPerturbationScale Kinv M Q (ε / 2) (Fintype.card (Σ d, O d))
  have ht := polynomialPerturbationScale_spec Kinv.coe_nonneg hM hQ (half_pos hε)
    (Fintype.card (Σ d, O d))
  have htpos : 0 < t := ht.1
  change 0 < t ∧ t ≤ 1 ∧ _
  refine ⟨ht.1, ht.2.1, ?_⟩
  intro s hs μ hμ hbox hclow hcup F hF φ hφ hbound
  have hratio : |s / t| ≤ 1 := by
    rw [abs_div, abs_of_pos ht.1]
    exact (div_le_one ht.1).mpr hs
  have hw : ∀ d, (∑ n ∈ terms d, |(s / t) * weight d n|) ≤ Wsum :=
    fun d => coefficientTailWeightSum_scale_le (terms d) (weight d) hratio (hwsum d)
  have hcancel : t * (s / t) = s := by field_simp [ne_of_gt htpos]
  have he := random_coefficient_array_mass_comparison c hc z hz sets hsets
    (fun d : {d // ¬P d} => h d.val) (fun d => hh d.val) hcard block hblock
    (fun d => c₀ d.val) (fun d => C d.val) (fun d => hc₀ d.val) (fun d => hC d.val)
    ψ hψ hrange hzero hone A T hLip hTransition terms (fun d n => (s / t) * weight d n)
    exponent coefficientIndex inputIndex htaildegree hWsum hw (fun d => η d.val)
    (fun d => hη d.val) Kinv Hderiv
    (fun d => jointBooleanInverseBudget_le h C κ d.val)
    (fun d => jointBooleanDerivativeBudget_le h C d.val)
    t ht.1 (by rw [hMP]; exact ht.2.2.1) (by rw [hMP]; exact ht.2.2.2.1)
    μ hμ hbox hclow hcup F hF φ hφ hbound
  have herr : 2 * (∑ d : {d // ¬P d}, η d.val) +
      4 * (Fintype.card (Σ d : {d // ¬P d}, O d.val) : ℝ) * Real.sqrt (QP * (t * (1 + M))) ≤ ε := by
    calc
      _ ≤ 2 * (∑ d, η d) +
          4 * (Fintype.card (Σ d, O d) : ℝ) * Real.sqrt (Q * (t * (1 + M))) := by
        gcongr
      _ ≤ ε / 2 + ε / 2 := add_le_add (by linarith) ht.2.2.2.2
      _ = ε := by ring
  apply le_trans _ herr
  simpa only [coefficientArraySampler_scale_weight, hcancel, hMP] using he

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators ContDiff NNReal

theorem uniform_partition_profile_comparison
    {Ω D G Z α : Type*} [MeasurableSpace Ω]
    [Fintype D] [Fintype G] [Fintype Z] [Fintype α] [DecidableEq α]
    {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
    [∀ d, Nonempty (O d)]
    (h : D → ℕ) (hh : ∀ d, 0 < h d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    {degree : ℕ} (hdegree : ∀ d, h d ≤ degree) {ε : ℝ} (hε : 0 < ε) :
    let t := booleanMassPerturbationScale (B := B) (O := O) (α := α)
      (Z ⊕ (Σ d, SamplerCoefficientSlot G B h d)) h
      (unitProfilePrincipalSize (B := B)) (fun d => 2 * unitProfilePrincipalSize (B := B) d)
      A T degree 1 ε
    0 < t ∧ t ≤ 1 ∧
      ∀ (P : D → Prop) [DecidablePred P],
      ∀ (extra : G → Option α → Z)
        (sets : ∀ d : {d // ¬P d}, O d.val → Finset α),
      (∀ d, Function.Injective (sets d)) → (∀ d o, (sets d o).card ≤ h d.val) →
      ∀ block : ∀ d : {d // ¬P d}, O d.val → B d.val,
      (∀ d, Function.Injective (block d)) →
      ∀ z : Ω → PartitionedProfileNoiseIndex G Z α B h P → ℝ,
      (∀ j, Measurable (fun a => z a j)) →
      ∀ s : ℝ, |s| ≤ t →
      ∀ μ : Measure Ω, IsProbabilityMeasure μ → (∀ᵐ a ∂μ, ∀ j, |z a j| ≤ 1) →
      ∀ R : D → ℝ, ∀ f : Ω × ((Σ d : {d // ¬P d}, O d.val) → ℝ) → ℝ,
      Measurable f → (∀ p, ‖f p‖ ≤ 1) →
      |(∫ p, f (p.1, partitionedAllocatedProfileJet h P extra sets R 0 (z p.1) p.2)
          ∂μ.prod (jointBooleanSource (fun d : {d // ¬P d} => h d.val))) -
        ∫ p, f (p.1, partitionedAllocatedProfileJet h P extra sets R s (z p.1) p.2)
          ∂μ.prod (jointBooleanSource (fun d : {d // ¬P d} => h d.val))| ≤ ε := by
  classical
  have hQ := booleanToleranceDivergence_nonneg (B := B) (O := O) (α := α) h hh
    (unitProfilePrincipalSize (B := B)) (fun d => 2 * unitProfilePrincipalSize (B := B) d)
    (unitProfilePrincipalSize_pos (B := B))
    (fun d => mul_nonneg (by norm_num) (unitProfilePrincipalSize_pos (B := B) d).le) A T hε
  have hM := booleanMassToleranceC2_nonneg (B := B) (α := α)
    (Z ⊕ (Σ d, SamplerCoefficientSlot G B h d)) h degree zero_le_one
  have ht := polynomialPerturbationScale_spec
    (jointBooleanInverseBudget (O := O) (α := α) h
      (fun d => 2 * unitProfilePrincipalSize (B := B) d)
      (booleanToleranceMinor (O := O) (α := α) h (unitProfilePrincipalSize (B := B)) ε)).coe_nonneg
    hM hQ (half_pos hε) (Fintype.card (Σ d, O d))
  refine ⟨ht.1, ht.2.1, ?_⟩
  intro P instP extra sets hsets hcard block hblock z hz
  let c := fun a => partitionedProfilePrincipal h P (unitProfilePrincipalSize (B := B)) (z a)
  have hc (d : {d // ¬P d}) (b : B d.val) : Measurable (fun a => c a d b) := by
    dsimp [c, partitionedProfilePrincipal]
    exact measurable_const.add (measurable_const.mul (hz _))
  obtain ⟨_, _, hcomp⟩ := partitioned_coefficient_global_tolerance
    (Y := Ω × ((Σ d : {d // ¬P d}, O d.val) → ℝ)) h hh P c hc z hz sets hsets
    hcard block hblock
    (unitProfilePrincipalSize (B := B))
    (fun d => 2 * unitProfilePrincipalSize (B := B) d)
    (unitProfilePrincipalSize_pos (B := B))
    (fun d => mul_nonneg (by norm_num) (unitProfilePrincipalSize_pos (B := B) d).le)
    ψ hψ hrange hzero hone A T hLip hTransition
    (partitionedProfileTerms (G := G) (B := B) h P)
    (fun d _ => unitProfileTailSize (G := G) (B := B) h d.val)
    (fun _ e => e.val) (fun d e => .inr ⟨d.val, e⟩) (partitionedProfileInput P extra)
    (fun d e _ => e.property.trans (hdegree d.val))
    (Wsum := 1) zero_le_one (partitionedProfileTail_unit_sum h P) hε
  intro s hs μ hμ hbox R f hf hfb
  have hclow : ∀ᵐ a ∂μ, ∀ d o, unitProfilePrincipalSize (B := B) d.val ≤ |c a d (block d o)| := by
    filter_upwards [hbox] with a ha
    intro d o
    exact (partitionedProfilePrincipal_unit_bounds h P (z a) ha d (block d o)).1
  have hcup : ∀ᵐ a ∂μ, ∀ d o, |c a d (block d o)| ≤ 2 * unitProfilePrincipalSize (B := B) d.val := by
    filter_upwards [hbox] with a ha
    intro d o
    exact (partitionedProfilePrincipal_unit_bounds h P (z a) ha d (block d o)).2
  let F : Ω × ((Σ d : {d // ¬P d}, O d.val) → ℝ) → Ω × ((Σ d : {d // ¬P d}, O d.val) → ℝ) := fun p =>
    (p.1, fun o => R o.1.val *
      (booleanConstantJet sets (partitionedProfileConstant h P (fun _ => 1 / 4) (z p.1)) o + p.2 o))
  have hF : Measurable F := by
    apply measurable_fst.prodMk
    apply Measurable.of_eval
    intro o
    have hzj := (hz (.inr ⟨o.1.val, constantCoefficientSlot _ _⟩)).comp
      (measurable_fst : Measurable (Prod.fst : Ω × ((Σ d : {d // ¬P d}, O d.val) → ℝ) → Ω))
    dsimp [F, booleanConstantJet, partitionedProfileConstant]
    split_ifs <;> fun_prop
  have hFactual (s : ℝ) (a : Ω)
      (x : PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ) :
      F (a, coefficientArraySampler (fun d : {d // ¬P d} => h d.val) (c a) sets
        (partitionedProfileTerms (G := G) (B := B) h P)
        (fun d _ => unitProfileTailSize (G := G) (B := B) h d.val)
        (fun _ e => e.val) (fun d e => .inr ⟨d.val, e⟩) (partitionedProfileInput P extra) s (z a) x) =
      (a, partitionedAllocatedProfileJet h P extra sets R s (z a) x) := by
    apply Prod.ext
    · rfl
    dsimp only [F]
    rw [partitionedAllocatedProfileJet_scale]
    unfold partitionedAllocatedProfileJet
    rw [partitionedProfileJet_eq h P extra sets hh]
    rfl
  have hFzero (a : Ω)
      (x : PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ) :
      F (a, jointBooleanSampler (fun d : {d // ¬P d} => h d.val) (c a) sets x) =
        (a, partitionedAllocatedProfileJet h P extra sets R 0 (z a) x) := by
    simpa only [coefficientArraySampler_zero] using hFactual 0 a x
  simpa only [hFzero, hFactual] using hcomp s hs μ hμ hbox hclow hcup F hF f hf hfb

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal ContDiff BigOperators

theorem exists_uniform_partition_regularization {Ω D α : Type*} [MeasurableSpace Ω]
    [Fintype D] [Fintype α] [DecidableEq α]
    {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)] [∀ d, Nonempty (O d)]
    (h : D → ℕ) (hh : ∀ d, 0 < h d)
    (c₀ C : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧
      (δ : ℝ) = booleanRegularizationRadius (B := B) (O := O) (α := α) h c₀ C A T ε ∧
      ∀ (P : D → Prop) [DecidablePred P],
      ∀ sets : ∀ d : {d // ¬P d}, O d.val → Finset α,
      (∀ d, Function.Injective (sets d)) → (∀ d o, (sets d o).card ≤ h d.val) →
      ∀ block : ∀ d : {d // ¬P d}, O d.val → B d.val,
      (∀ d, Function.Injective (block d)) →
      ∀ (c : Ω → ∀ d : {d // ¬P d}, B d.val → ℝ)
        (b : Ω → (Σ d : {d // ¬P d}, O d.val) → ℝ),
      (∀ d j, Measurable (fun a => c a d j)) → Measurable b →
      ∀ μ : Measure Ω, IsProbabilityMeasure μ →
      (∀ᵐ a ∂μ, (∀ d o, c₀ d.val ≤ |c a d (block d o)|) ∧
        (∀ d o, |c a d (block d o)| ≤ C d.val)) →
      ∀ φ : Ω × ((Σ d : {d // ¬P d}, O d.val) → ℝ) → ℝ,
      Measurable φ → (∀ p, ‖φ p‖ ≤ 1) →
      |(∫ p, regularizedImageDensity (jointBooleanSource (fun d : {d // ¬P d} => h d.val))
          (fun x => b p.1 + jointBooleanSampler (fun d : {d // ¬P d} => h d.val)
            (c p.1) sets x) δ p.2 * φ p ∂μ.prod volume) -
        ∫ p, φ (p.1, b p.1 + jointBooleanSampler (fun d : {d // ¬P d} => h d.val)
          (c p.1) sets p.2) ∂μ.prod (jointBooleanSource (fun d : {d // ¬P d} => h d.val))| ≤ ε := by
  classical
  let η : D → ℝ := fun _ => ε / (4 * ((Fintype.card D : ℝ) + 1))
  have hη (d : D) : 0 < η d := by dsimp [η]; positivity
  have hsmall : 2 * (∑ d, η d) ≤ ε / 2 := by
    have hn : (0 : ℝ) ≤ Fintype.card D := Nat.cast_nonneg _
    have hv : 0 ≤ ε / (4 * ((Fintype.card D : ℝ) + 1)) := by positivity
    have he : ((Fintype.card D : ℝ) + 1) *
        (ε / (4 * ((Fintype.card D : ℝ) + 1))) = ε / 4 := by field_simp
    have hm := mul_le_mul_of_nonneg_right
      (show (Fintype.card D : ℝ) ≤ (Fintype.card D : ℝ) + 1 by linarith) hv
    rw [he] at hm
    simpa only [η, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      (show 2 * ((Fintype.card D : ℝ) * (ε / (4 * ((Fintype.card D : ℝ) + 1)))) ≤ ε / 2 by linarith)
  let L := jointBooleanRegularizationBudget (B := B) (O := O) (α := α) h c₀ C A T η
  have hspec := regularizationRadius_spec L.coe_nonneg hε
  let δ : ℝ≥0 := ⟨regularizationRadius L ε, hspec.1.le⟩
  have hδ : 0 < δ := hspec.1
  have hδ1 : δ ≤ 1 := hspec.2.1
  have hnoise : (L : ℝ) * δ ≤ ε / 2 := hspec.2.2
  refine ⟨δ, hδ, hδ1, rfl, ?_⟩
  intro P instP sets hsets hcard block hblock c b hc hb μ hμ hgood φ hφ hbound
  let : IsProbabilityMeasure μ := hμ
  have hLP : (jointBooleanRegularizationBudget (B := fun d : {d // ¬P d} => B d.val)
      (O := fun d : {d // ¬P d} => O d.val) (α := α)
      (fun d => h d.val) (fun d => c₀ d.val) (fun d => C d.val) A T (fun d => η d.val) : ℝ) ≤ L := by
    exact_mod_cast jointBooleanRegularizationBudget_restrict_le (B := B) (O := O) (α := α)
      (fun d => ¬P d) h hh c₀ C hc₀ hC A T η hη
  have hsumP : (∑ d : {d // ¬P d}, η d.val) ≤ ∑ d, η d :=
    nonnegative_axis_sum_restrict_le (fun d => ¬P d) η (fun d => (hη d).le)
  have hU : Measurable (fun p : Ω ×
      (PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ) =>
      b p.1 + jointBooleanSampler (fun d : {d // ¬P d} => h d.val) (c p.1) sets p.2) :=
    (hb.comp measurable_fst).add
      (jointBooleanSampler_measurable_frozen (fun d : {d // ¬P d} => h d.val) sets c hc)
  apply conditionalRegularizedDensity_test_error μ
    (jointBooleanSource (fun d : {d // ¬P d} => h d.val)) _ hU δ hδ _ φ hφ hbound
  filter_upwards [hgood] with a ha
  intro f hf hfb
  apply regularizedImageDensity_translate_error
    (jointBooleanSource (fun d : {d // ¬P d} => h d.val))
    (jointBooleanSampler (fun d : {d // ¬P d} => h d.val) (c a) sets)
    (jointBooleanSampler_contDiff (fun d : {d // ¬P d} => h d.val) (c a) sets).continuous.measurable
    δ hδ _ (b a) f hf hfb
  intro g hg hgb
  have he := jointBoolean_regularization_choice_error
    (fun d : {d // ¬P d} => h d.val) (fun d => hh d.val) sets hsets hcard block hblock
    (fun d => c₀ d.val) (fun d => C d.val) (fun d => hc₀ d.val) (fun d => hC d.val)
    (c a) ha.1 ha.2 ψ hψ hrange hzero hone A T hLip hTransition
    (fun d => η d.val) (fun d => hη d.val) δ hδ g hg hgb
  apply he.trans
  have hm := mul_le_mul_of_nonneg_right hLP δ.coe_nonneg
  linarith

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff NNReal

theorem exists_uniform_regularized_profile_comparison
    {Ω D G Z α : Type*} [MeasurableSpace Ω]
    [Fintype D] [Fintype G] [Fintype Z] [Fintype α] [DecidableEq α]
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
      ∀ z : Ω → PartitionedProfileNoiseIndex G Z α B h P → ℝ,
      (∀ j, Measurable (fun a => z a j)) →
      ∀ s : ℝ, |s| ≤ t → ∀ μ : Measure Ω, IsProbabilityMeasure μ →
      (∀ᵐ a ∂μ, ∀ j, |z a j| ≤ 1) →
      ∀ R : D → ℝ, ∀ f : Ω × ((Σ d : {d // ¬P d}, O d.val) → ℝ) → ℝ,
      Measurable f → (∀ p, ‖f p‖ ≤ 1) →
      |(∫ p, partitionedRegularizedIdeal h P sets δ (z p.1) p.2 *
          f (p.1, fun o => R o.1.val * p.2 o) ∂μ.prod volume) -
        ∫ p, f (p.1, partitionedAllocatedProfileJet h P extra sets R s (z p.1) p.2)
          ∂μ.prod (jointBooleanSource (fun d : {d // ¬P d} => h d.val))| ≤ ε := by
  classical
  obtain ⟨δ, hδ, hδ1, hδeq, hreg⟩ := exists_uniform_partition_regularization (Ω := Ω)
    (B := B) (O := O) (α := α) h hh (unitProfilePrincipalSize (B := B))
    (fun d => 2 * unitProfilePrincipalSize (B := B) d)
    (unitProfilePrincipalSize_pos (B := B))
    (fun d => mul_nonneg (by norm_num) (unitProfilePrincipalSize_pos (B := B) d).le)
    ψ hψ hrange hzero hone A T hLip hTransition (half_pos hε)
  have ht := uniform_partition_profile_comparison (Ω := Ω) (G := G) (Z := Z) (B := B) (O := O) (α := α)
    h hh ψ hψ hrange hzero hone A T hLip hTransition hdegree (half_pos hε)
  refine ⟨δ, hδ, hδ1, hδeq, ht.1, ht.2.1, ?_⟩
  intro P instP extra sets hsets hcard block hblock z hz s hs μ hμ hbox R f hf hfb
  let c := fun a => partitionedProfilePrincipal h P (unitProfilePrincipalSize (B := B)) (z a)
  let b := fun a => booleanConstantJet sets (partitionedProfileConstant h P (fun _ => 1 / 4) (z a))
  have hc (d : {d // ¬P d}) (j : B d.val) : Measurable (fun a => c a d j) := by
    dsimp [c, partitionedProfilePrincipal]
    exact measurable_const.add (measurable_const.mul (hz _))
  have hb : Measurable b := by
    apply booleanConstantJet_measurable_comp
    intro d
    dsimp [partitionedProfileConstant]
    exact measurable_const.mul (hz _)
  have hgood : ∀ᵐ a ∂μ,
      (∀ d o, unitProfilePrincipalSize (B := B) d.val ≤ |c a d (block d o)|) ∧
      (∀ d o, |c a d (block d o)| ≤ 2 * unitProfilePrincipalSize (B := B) d.val) := by
    filter_upwards [hbox] with a ha
    exact ⟨fun d o => (partitionedProfilePrincipal_unit_bounds h P (z a) ha d (block d o)).1,
      fun d o => (partitionedProfilePrincipal_unit_bounds h P (z a) ha d (block d o)).2⟩
  let scale : Ω × ((Σ d : {d // ¬P d}, O d.val) → ℝ) →
      Ω × ((Σ d : {d // ¬P d}, O d.val) → ℝ) :=
    fun p => (p.1, fun o => R o.1.val * p.2 o)
  have hscale : Measurable scale := by
    apply measurable_fst.prodMk
    apply Measurable.of_eval
    intro o
    exact measurable_const.mul ((measurable_pi_apply o).comp measurable_snd)
  have hreg' := hreg P sets hsets hcard block hblock c b hc hb μ hμ hgood
    (fun p => f (scale p)) (hf.comp hscale) (fun p => hfb (scale p))
  have hzero' (a : Ω)
      (x : PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ) :
      scale (a, b a + jointBooleanSampler (fun d : {d // ¬P d} => h d.val) (c a) sets x) =
      (a, partitionedAllocatedProfileJet h P extra sets R 0 (z a) x) := by
    apply Prod.ext
    · rfl
    exact (partitionedAllocatedProfileJet_zero h P sets hh extra R (z a) x).symm
  simp only [hzero'] at hreg'
  have hraw := ht.2.2 P extra sets hsets hcard block hblock z hz s hs μ hμ hbox R f hf hfb
  have htri := abs_sub_le
    (∫ p, partitionedRegularizedIdeal h P sets δ (z p.1) p.2 * f (scale p) ∂μ.prod volume)
    (∫ p, f (p.1, partitionedAllocatedProfileJet h P extra sets R 0 (z p.1) p.2)
      ∂μ.prod (jointBooleanSource (fun d : {d // ¬P d} => h d.val)))
    (∫ p, f (p.1, partitionedAllocatedProfileJet h P extra sets R s (z p.1) p.2)
      ∂μ.prod (jointBooleanSource (fun d : {d // ¬P d} => h d.val)))
  apply htri.trans
  change |(∫ p, partitionedRegularizedIdeal h P sets δ (z p.1) p.2 * f (scale p) ∂μ.prod volume) -
      ∫ p, f (p.1, partitionedAllocatedProfileJet h P extra sets R 0 (z p.1) p.2)
        ∂μ.prod (jointBooleanSource (fun d : {d // ¬P d} => h d.val))| ≤ ε / 2 at hreg'
  linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.RegularizedAffineComparison
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem nonprincipalDilation_width_pos {C B K : Type*} [Fintype C] [Fintype B]
    (e : C → K →₀ ℕ) (principal : B → K →₀ ℕ) {t : ℝ} (ht : 0 < t)
    (w : C → ℝ) (hw : ∀ j, 0 < w j) (j : C) :
    0 < nonprincipalDilation e principal t j*w j :=
  mul_pos (nonprincipalDilation_pos e principal ht j) (hw j)

theorem nonprincipalDilation_width_lower {C B K : Type*} [Fintype C] [Fintype B]
    (e : C → K →₀ ℕ) (principal : B → K →₀ ℕ) {t δ : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (w : C → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hδ : ∀ j, δ ≤ w j) (j : C) :
    t*δ ≤ nonprincipalDilation e principal t j*w j :=
  (mul_le_mul_of_nonneg_left (hδ j) ht).trans
    (mul_le_mul_of_nonneg_right (nonprincipalDilation_lower e principal ht1 j) (hw j))

theorem nonprincipalDilation_profile_support {C B K : Type*} [Fintype C] [Fintype B]
    (e : C → K →₀ ℕ) (principal : B → K →₀ ℕ) {t R : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (c w : C → ℝ) (hw : ∀ j, 0 ≤ w j) (hsupport : ∀ j, |c j|+w j ≤ R) (j : C) :
    |nonprincipalDilation e principal t j*c j| + nonprincipalDilation e principal t j*w j ≤ R := by
  rw [abs_mul, abs_of_pos (nonprincipalDilation_pos e principal ht j), ← mul_add]
  exact (mul_le_of_le_one_left (add_nonneg (abs_nonneg _) (hw j))
    (nonprincipalDilation_le_one e principal ht1 j)).trans (hsupport j)

theorem affineAllowance_nonprincipal_sum_le {C B K : Type*} [Fintype C] [Fintype B]
    (e : C → K →₀ ℕ) (principal : B → K →₀ ℕ) (c w : C → ℝ) :
    (∑ j ∈ nonprincipalCoefficientSlots e principal, |affineCoefficientAllowance (c j) (w j)|) ≤
      ∑ j, affineCoefficientAllowance (c j) (w j) := by
  simp only [abs_of_pos (affineCoefficientAllowance_pos _ _)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun j _ _ => (affineCoefficientAllowance_pos (c j) (w j)).le)

theorem affinePrincipal_sum_le {C B : Type*} [Fintype B]
    (index : B → C) (c w r : C → ℝ) (hr : ∀ j, |r j| ≤ 1) :
    (∑ b, |c (index b)+w (index b)*r (index b)|) ≤ ∑ b, (|c (index b)|+|w (index b)|) :=
  Finset.sum_le_sum (fun b _ => affineParameter_abs_upper _ _ _ (hr (index b)))

theorem affineConstantCoefficient_measurable {Ω C K : Type*} [MeasurableSpace Ω] [Fintype C]
    (e : C → K →₀ ℕ) (c w : C → ℝ) (r : Ω → C → ℝ)
    (hr : ∀ j, Measurable (fun ω => r ω j)) :
    Measurable (fun ω => (monomialArrayPolynomial e (fun j => c j+w j*r ω j)).coeff 0) := by
  classical
  simp only [monomialArrayPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  apply Finset.measurable_sum
  intro j _
  split_ifs <;> fun_prop

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def canonicalAffineRawArray {D G α : Type*} [Fintype α] [DecidableEq α]
    {B O C : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (C d)]
    (h : D → ℕ) (e : ∀ d, C d → SamplerTupleIndex G B h →₀ ℕ)
    (Q : D → ℝ) (T : SamplerTupleIndex G B h → ℝ) (c w r : ∀ d, C d → ℝ)
    (sets : ∀ d, O d → Finset α) (tuple : Finset α → SamplerTupleIndex G B h → ℝ) :
    (Σ d, O d) → ℝ :=
  let p := fun d => scaledAffinePolynomial (e d) (Q d) T (c d) (w d) (r d)
  rawProductArrayJet h sets
    (fun d => fixedNonprincipalExponents (monomialExponentSet (e d)) (canonicalPrincipalExponent h d))
    (fun _ m => m) (fun d b v => .inr ⟨d, b, v⟩)
    (fun d b => (p d).coeff (canonicalPrincipalExponent h d b))
    (fun d m => (p d).coeff m) (fun d => (p d).coeff 0) Q tuple

theorem canonicalAffineRawArray_eq {D G α : Type*} [Fintype α] [DecidableEq α]
    {B O C : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (C d)]
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (e : ∀ d, C d → SamplerTupleIndex G B h →₀ ℕ)
    (Q : D → ℝ) (T : SamplerTupleIndex G B h → ℝ) (c w r : ∀ d, C d → ℝ)
    (sets : ∀ d, O d → Finset α) (tuple : Finset α → SamplerTupleIndex G B h → ℝ) :
    canonicalAffineRawArray h e Q T c w r sets tuple =
      fun o => rawAffinePolynomialJet (e o.1) (Q o.1) T tuple (sets o.1) (c o.1) (w o.1) (r o.1) o.2 := by
  funext o
  exact canonicalRawJet_of_support h hh
    (fun d => scaledAffinePolynomial (e d) (Q d) T (c d) (w d) (r d))
    (fun d => monomialExponentSet (e d))
    (fun d => scaledAffinePolynomial_support (e d) (Q d) T (c d) (w d) (r d)) sets Q tuple o

theorem scaledAffinePolynomial_principal_coefficient {D G : Type*}
    {B C : D → Type*} [∀ d, Fintype (C d)]
    (h : D → ℕ) (e : ∀ d, C d → SamplerTupleIndex G B h →₀ ℕ)
    (he : ∀ d, Function.Injective (e d)) (index : ∀ d, B d → C d)
    (hindex : ∀ d b, e d (index d b) = canonicalPrincipalExponent h d b)
    (Q : D → ℝ) (T : SamplerTupleIndex G B h → ℝ) (c w r : ∀ d, C d → ℝ) (d : D) (b : B d) :
    (scaledAffinePolynomial (e d) (Q d) T (c d) (w d) (r d)).coeff (canonicalPrincipalExponent h d b) =
      scaledPrincipalCoefficient h Q T (fun d b v => .inr ⟨d, b, v⟩)
        (fun d b => c d (index d b)+w d (index d b)*r d (index d b)) d b := by
  rw [← hindex d b, scaledAffinePolynomial_coeff (e d) (he d), hindex d b,
    monomialScale_canonicalPrincipal]
  rfl

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem canonicalAffineRawArray_eq_jointUnitMap {D G Z α : Type*} [Fintype D]
    [Fintype α] [DecidableEq α] {B O J N : D → Type*}
    [∀ d, Fintype (B d)] [∀ d, Fintype (O d)] [∀ d, DecidableEq (O d)]
    [∀ d, Fintype (J d)] [∀ d, DecidableEq (J d)] [∀ d, Fintype (N d)]
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (sets : ∀ d, O d → Finset α)
    (M : ∀ d, Matrix (O d) (J d) ℤ) (s : ∀ d, O d ↪ J d)
    (hM : ∀ d, ((M d).submatrix id (s d)).det ≠ 0)
    (S : ∀ d, J d → ℝ) (hS : ∀ d j, 0 < S d j)
    (Q : D → ℝ) (hQ : ∀ d, 0 < Q d) (T : SamplerTupleIndex G B h → ℝ)
    (hT : ∀ k, T k ≠ 0)
    (eK : ∀ d, J d → SamplerTupleIndex G B h →₀ ℕ)
    (eN : ∀ d, N d → SamplerTupleIndex G B h →₀ ℕ)
    (extra : G → Option α → Z) (z : Z → ℝ) (x : JointBlockParameter B h α → ℝ)
    (hkernel : ∀ d, normalizedIntegerColumns (M d) (S d) (fun _ => Q d) =
      realJetMatrix (fun j => MvPolynomial.monomial (eK d j) 1)
        (normalizedCubeTuple (canonicalTupleInput extra) z x) (sets d))
    (c w r : ∀ d, J d ⊕ N d → ℝ) :
    let E := fun d => normalizedPivotEquiv ((M d).submatrix id (s d)) (hM d)
      (fun j => S d (s d j)) (fun _ => Q d) (fun j => hS d (s d j)) (fun _ => hQ d)
    let F := fun d => matrixSupCLM
      (normalizedIntegerColumns (remainingMatrixColumns (M d) (s d)) (fun j => S d j.val) (fun _ => Q d))
    canonicalAffineRawArray h (fun d => Sum.elim (eK d) (eN d)) Q T c w r sets
      (rawCanonicalCubeTuple extra T z (jointCubeScale h (fun i => T (.inr i)) x)) =
      fun o => jointAffineJetUnitMap s E F eN (canonicalTupleInput extra) z sets c w x r o.1 o.2 := by
  dsimp only
  rw [canonicalAffineRawArray_eq h hh]
  funext o
  exact congrFun (rawAffinePolynomialJet_eq_affine (M o.1) (s o.1) (hM o.1) (S o.1) (hS o.1) (hQ o.1)
    (eK o.1) (eN o.1) (canonicalTupleInput extra) z (sets o.1) x (hkernel o.1) T hT
    (rawCanonicalCubeTuple extra T z (jointCubeScale h (fun i => T (.inr i)) x))
    (fun t k => rawCanonicalCubeTuple_rescale extra T z x t k) (c o.1) (w o.1) (r o.1)) o.2

end Erdos3

end

section

namespace Erdos3

theorem canonicalAffineRawArray_normalized {D G Z α : Type*} [Fintype α] [DecidableEq α]
    {B O C : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (C d)]
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (e : ∀ d, C d → SamplerTupleIndex G B h →₀ ℕ)
    (Q : D → ℝ) (T : SamplerTupleIndex G B h → ℝ)
    (hQ : ∀ d, Q d ≠ 0) (hT : ∀ k, T k ≠ 0)
    (c w r : ∀ d, C d → ℝ) (sets : ∀ d, O d → Finset α)
    (extra : G → Option α → Z) (z : Z → ℝ) (x : JointBlockParameter B h α → ℝ) :
    canonicalAffineRawArray h e Q T c w r sets
      (rawCanonicalCubeTuple extra T z (jointCubeScale h (fun i => T (.inr i)) x)) =
      fun o => booleanCoefficient (fun vertex =>
        MvPolynomial.eval (normalizedCubeTuple (canonicalTupleInput extra) z x vertex)
          (monomialArrayPolynomial (e o.1) (fun j => c o.1 j+w o.1 j*r o.1 j))) (sets o.1 o.2) := by
  rw [canonicalAffineRawArray_eq h hh]
  funext o
  unfold rawAffinePolynomialJet scaledAffinePolynomial
  have ht : rawCanonicalCubeTuple extra T z (jointCubeScale h (fun i => T (.inr i)) x) =
      fun vertex k => T k*normalizedCubeTuple (canonicalTupleInput extra) z x vertex k :=
    funext (fun vertex => funext (fun k => rawCanonicalCubeTuple_rescale extra T z x vertex k))
  rw [ht]
  exact monomialArrayPolynomial_jet_rescale (e o.1) _ T _ (Q o.1) (hQ o.1) hT _

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

theorem canonicalAffineRawArray_joint_law {D G Z α : Type*} [Fintype D]
    [Fintype α] [DecidableEq α] {B O J N : D → Type*}
    [∀ d, Fintype (B d)] [∀ d, Fintype (O d)] [∀ d, DecidableEq (O d)]
    [∀ d, Fintype (J d)] [∀ d, DecidableEq (J d)] [∀ d, Fintype (N d)]
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (sets : ∀ d, O d → Finset α)
    (M : ∀ d, Matrix (O d) (J d) ℤ) (s : ∀ d, O d ↪ J d)
    (hM : ∀ d, ((M d).submatrix id (s d)).det ≠ 0)
    (S : ∀ d, J d → ℝ) (hS : ∀ d j, 0 < S d j)
    (Q : D → ℝ) (hQ : ∀ d, 0 < Q d) (T : SamplerTupleIndex G B h → ℝ)
    (hT : ∀ k, T k ≠ 0)
    (eK : ∀ d, J d → SamplerTupleIndex G B h →₀ ℕ)
    (eN : ∀ d, N d → SamplerTupleIndex G B h →₀ ℕ)
    (extra : G → Option α → Z) (z : Z → ℝ) (x : JointBlockParameter B h α → ℝ)
    (hkernel : ∀ d, normalizedIntegerColumns (M d) (S d) (fun _ => Q d) =
      realJetMatrix (fun j => MvPolynomial.monomial (eK d j) 1)
        (normalizedCubeTuple (canonicalTupleInput extra) z x) (sets d))
    (c w : ∀ d, J d ⊕ N d → ℝ) (hw : ∀ d j, 0 < w d j)
    (R : D → ℝ≥0) (hsupport : ∀ d j, |c d j|+w d j ≤ R d) :
    let E := fun d => normalizedPivotEquiv ((M d).submatrix id (s d)) (hM d)
      (fun j => S d (s d j)) (fun _ => Q d) (fun j => hS d (s d j)) (fun _ => hQ d)
    let F := fun d => matrixSupCLM
      (normalizedIntegerColumns (remainingMatrixColumns (M d) (s d)) (fun j => S d j.val) (fun _ => Q d))
    (jointUnitCoefficientSource J N).map
      (fun r => sigmaAxisCoordinates O (canonicalAffineRawArray h (fun d => Sum.elim (eK d) (eN d))
        Q T c w r sets (rawCanonicalCubeTuple extra T z (jointCubeScale h (fun i => T (.inr i)) x)))) =
      realDensityMeasure volume (jointAffineJetDensity s E F eN (canonicalTupleInput extra) z sets c w x) := by
  dsimp only
  let E := fun d => normalizedPivotEquiv ((M d).submatrix id (s d)) (hM d)
    (fun j => S d (s d j)) (fun _ => Q d) (fun j => hS d (s d j)) (fun _ => hQ d)
  let F := fun d => matrixSupCLM
    (normalizedIntegerColumns (remainingMatrixColumns (M d) (s d)) (fun j => S d j.val) (fun _ => Q d))
  calc
    _ = (jointUnitCoefficientSource J N).map
        (jointAffineJetUnitMap s E F eN (canonicalTupleInput extra) z sets c w x) := by
      congr 1
      funext r
      exact congrArg (sigmaAxisCoordinates O)
        (canonicalAffineRawArray_eq_jointUnitMap h hh sets M s hM S hS Q hQ T hT eK eN extra z x hkernel c w r)
    _ = _ := jointAffineJetDensity_unit_law s E F eN (canonicalTupleInput extra) z sets c w hw R hsupport x

end Erdos3

end

section

namespace Erdos3

theorem rawCanonicalJet_eq_smallAffineArray {D G Z α : Type*} [Fintype α] [DecidableEq α]
    {B O C : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (C d)]
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (e : ∀ d, C d → SamplerTupleIndex G B h →₀ ℕ)
    (he : ∀ d, Function.Injective (e d)) (index : ∀ d, B d → C d)
    (hindex : ∀ d b, e d (index d b) = canonicalPrincipalExponent h d b)
    (c w r : ∀ d, C d → ℝ) (sets : ∀ d, O d → Finset α)
    (extra : G → Option α → Z) (Q : D → ℝ) (T : SamplerTupleIndex G B h → ℝ)
    (hQ : ∀ d, Q d ≠ 0) (hT : ∀ k, T k ≠ 0)
    (t : ℝ) (z : Z → ℝ) (x : JointBlockParameter B h α → ℝ) :
    rawCanonicalJet h (fun d b => c d (index d b)+w d (index d b)*r d (index d b)) sets
      (fun d => nonprincipalCoefficientSlots (e d) (canonicalPrincipalExponent h d))
      (fun d j => affineCoefficientAllowance (c d j) (w d j)) e
      affineAuxiliaryCoefficient (affineAuxiliaryExtra extra) Q T
      (fun d => (monomialArrayPolynomial (e d) (fun j => c d j+w d j*r d j)).coeff 0)
      t (affineAuxiliaryVariables c w z r) (jointCubeScale h (fun i => T (.inr i)) x) =
    canonicalAffineRawArray h e Q T
      (fun d j => nonprincipalDilation (e d) (canonicalPrincipalExponent h d) t j*c d j)
      (fun d j => nonprincipalDilation (e d) (canonicalPrincipalExponent h d) t j*w d j)
      r sets (rawCanonicalCubeTuple extra T z (jointCubeScale h (fun i => T (.inr i)) x)) := by
  rw [rawCanonicalJet_normalized_polynomial h _ sets _ _ e _ _ Q T _ hQ hT,
    canonicalAffineRawArray_normalized h hh e Q T hQ hT]
  funext o
  congr 1
  funext vertex
  rw [rawProductArrayPolynomial_affine_auxiliary h hh e he index hindex]
  have hv : normalizedCubeTuple (canonicalTupleInput (affineAuxiliaryExtra (C := C) extra))
      (affineAuxiliaryVariables c w z r) x vertex =
      normalizedCubeTuple (canonicalTupleInput extra) z x vertex :=
    funext (fun k => normalizedCubeTuple_affineAuxiliary h extra c w z r x vertex k)
  rw [hv]

end Erdos3

end

section

namespace Erdos3

noncomputable def smallAffineSourceOutput {Ω D G Z α : Type*} [Fintype α] [DecidableEq α]
    {B O C : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (C d)]
    (h : D → ℕ) (e : ∀ d, C d → SamplerTupleIndex G B h →₀ ℕ)
    (c w : ∀ d, C d → ℝ) (sets : ∀ d, O d → Finset α) (extra : G → Option α → Z)
    (Q : Ω → D → ℝ) (scale : SamplerTupleIndex G B h → ℝ) (t : ℝ)
    (z : Ω → Z → ℝ) (r : Ω → ∀ d, C d → ℝ)
    (p : Ω × (JointBlockParameter B h α → ℝ)) : (Σ d, O d) → ℝ :=
  canonicalAffineRawArray h e (Q p.1) scale
    (fun d j => nonprincipalDilation (e d) (canonicalPrincipalExponent h d) t j*c d j)
    (fun d j => nonprincipalDilation (e d) (canonicalPrincipalExponent h d) t j*w d j)
    (r p.1) sets (rawCanonicalCubeTuple extra scale (z p.1) p.2)

theorem rawSourceOutput_eq_smallAffineSource {Ω D G Z α : Type*} [Fintype α] [DecidableEq α]
    {B O C : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (C d)]
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (e : ∀ d, C d → SamplerTupleIndex G B h →₀ ℕ)
    (he : ∀ d, Function.Injective (e d)) (index : ∀ d, B d → C d)
    (hindex : ∀ d b, e d (index d b) = canonicalPrincipalExponent h d b)
    (c w : ∀ d, C d → ℝ) (sets : ∀ d, O d → Finset α) (extra : G → Option α → Z)
    (Q : Ω → D → ℝ) (scale : SamplerTupleIndex G B h → ℝ)
    (hQ : ∀ a d, Q a d ≠ 0) (hscale : ∀ k, scale k ≠ 0)
    (t : ℝ) (z : Ω → Z → ℝ) (r : Ω → ∀ d, C d → ℝ) :
    rawSourceOutput h (fun a d b => c d (index d b)+w d (index d b)*r a d (index d b)) sets
      (fun d => nonprincipalCoefficientSlots (e d) (canonicalPrincipalExponent h d))
      (fun d j => affineCoefficientAllowance (c d j) (w d j)) e
      affineAuxiliaryCoefficient (affineAuxiliaryExtra extra) Q scale
      (fun a d => (monomialArrayPolynomial (e d) (fun j => c d j+w d j*r a d j)).coeff 0)
      t (fun a => affineAuxiliaryVariables c w (z a) (r a)) =
      smallAffineSourceOutput h e c w sets extra Q scale t z r := by
  let E := jointCubeScaleHomeomorph (α := α) h (fun i => scale (.inr i)) (fun i => hscale (.inr i))
  funext p
  rcases E.surjective p.2 with ⟨x, hx⟩
  have hp : p = (p.1, jointCubeScale h (fun i => scale (.inr i)) x) := Prod.ext rfl hx.symm
  rw [hp]
  exact rawCanonicalJet_eq_smallAffineArray h hh e he index hindex c w (r p.1) sets extra
    (Q p.1) scale (hQ p.1) hscale t (z p.1) x

theorem smallAffineSourceOutput_measurable {Ω D G Z α : Type*} [MeasurableSpace Ω]
    [Fintype D] [Fintype Z] [Fintype α] [DecidableEq α]
    {B O C : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (C d)]
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (e : ∀ d, C d → SamplerTupleIndex G B h →₀ ℕ)
    (he : ∀ d, Function.Injective (e d)) (index : ∀ d, B d → C d)
    (hindex : ∀ d b, e d (index d b) = canonicalPrincipalExponent h d b)
    (c w : ∀ d, C d → ℝ) (sets : ∀ d, O d → Finset α) (extra : G → Option α → Z)
    (Q : Ω → D → ℝ) (scale : SamplerTupleIndex G B h → ℝ)
    (hQ : ∀ a d, Q a d ≠ 0) (hscale : ∀ k, scale k ≠ 0) (t : ℝ)
    (z : Ω → Z → ℝ) (hz : ∀ j, Measurable (fun a => z a j))
    (r : Ω → ∀ d, C d → ℝ) (hr : ∀ d j, Measurable (fun a => r a d j)) :
    Measurable (smallAffineSourceOutput h e c w sets extra Q scale t z r) := by
  rw [← rawSourceOutput_eq_smallAffineSource h hh e he index hindex c w sets extra Q scale hQ hscale]
  apply rawSourceOutput_measurable
  · intro d b
    exact measurable_const.add (measurable_const.mul (hr d (index d b)))
  · exact hQ
  · exact hscale
  · intro d
    exact affineConstantCoefficient_measurable (e d) (c d) (w d) (fun a => r a d) (hr d)
  · exact affineAuxiliaryVariables_measurable c w z r hz hr

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

noncomputable def regularizedAffineIdealDensity {D G α : Type*}
    [Fintype D] [Fintype α] [DecidableEq α]
    {B O C : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)] [∀ d, Fintype (C d)]
    (h : D → ℕ) (e : ∀ d, C d → SamplerTupleIndex G B h →₀ ℕ)
    (index : ∀ d, B d → C d) (c w : ∀ d, C d → ℝ)
    (sets : ∀ d, O d → Finset α) (δ : ℝ≥0) (r : ∀ d, C d → ℝ) : ((Σ d, O d) → ℝ) → ℝ :=
  regularizedImageDensity (jointBooleanSource h)
    (fun x => booleanConstantJet sets
      (fun d => (monomialArrayPolynomial (e d) (fun j => c d j+w d j*r d j)).coeff 0) +
      jointBooleanSampler h (fun d b => c d (index d b)+w d (index d b)*r d (index d b)) sets x) δ

theorem regularizedAffineIdealDensity_probability {D G α : Type*}
    [Fintype D] [Fintype α] [DecidableEq α]
    {B O C : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)] [∀ d, Fintype (C d)]
    (h : D → ℕ) (e : ∀ d, C d → SamplerTupleIndex G B h →₀ ℕ)
    (index : ∀ d, B d → C d) (c w : ∀ d, C d → ℝ)
    (sets : ∀ d, O d → Finset α) (δ : ℝ≥0) (hδ : 0 < δ) (r : ∀ d, C d → ℝ) :
    (∀ x, 0 ≤ regularizedAffineIdealDensity h e index c w sets δ r x) ∧
      Integrable (regularizedAffineIdealDensity h e index c w sets δ r) ∧
      (∫ x, regularizedAffineIdealDensity h e index c w sets δ r x) = 1 :=
  regularizedImageDensity_probability (jointBooleanSource h) _
    (measurable_const.add (jointBooleanSampler_contDiff h _ sets).continuous.measurable) δ hδ

theorem regularizedAffineIdealDensity_bounds {D G α : Type*}
    [Fintype D] [Fintype α] [DecidableEq α]
    {B O C : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)] [∀ d, Fintype (C d)]
    (h : D → ℕ) (e : ∀ d, C d → SamplerTupleIndex G B h →₀ ℕ)
    (index : ∀ d, B d → C d) (c w : ∀ d, C d → ℝ)
    (sets : ∀ d, O d → Finset α) (δ : ℝ≥0) (hδ : 0 < δ) (r : ∀ d, C d → ℝ) :
    (∀ x, regularizedAffineIdealDensity h e index c w sets δ r x ∈
      Set.Icc (0 : ℝ) (δ⁻¹ ^ Fintype.card (Σ d, O d) : ℝ≥0)) ∧
      LipschitzWith (affineProductProfileLip (Σ d, O d) δ)
        (regularizedAffineIdealDensity h e index c w sets δ r) :=
  regularizedImageDensity_bounds (jointBooleanSource h) _
    (measurable_const.add (jointBooleanSampler_contDiff h _ sets).continuous.measurable) δ hδ

theorem regularizedAffineIdealDensity_measurable_comp {Ω D G α : Type*} [MeasurableSpace Ω]
    [Fintype D] [Fintype α] [DecidableEq α]
    {B O C : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)] [∀ d, Fintype (C d)]
    (h : D → ℕ) (e : ∀ d, C d → SamplerTupleIndex G B h →₀ ℕ)
    (index : ∀ d, B d → C d) (c w : ∀ d, C d → ℝ)
    (sets : ∀ d, O d → Finset α) (δ : ℝ≥0)
    (r : Ω → ∀ d, C d → ℝ) (hr : ∀ d j, Measurable (fun a => r a d j))
    (v : Ω → (Σ d, O d) → ℝ) (hv : Measurable v) :
    Measurable (fun a => regularizedAffineIdealDensity h e index c w sets δ (r a) (v a)) := by
  let : IsProbabilityMeasure (jointBooleanSource (B := B) (α := α) h) := jointBooleanSource_probability h
  let U := fun p : Ω × (JointBlockParameter B h α → ℝ) =>
    booleanConstantJet sets
      (fun d => (monomialArrayPolynomial (e d) (fun j => c d j+w d j*r p.1 d j)).coeff 0) +
    jointBooleanSampler h (fun d b => c d (index d b)+w d (index d b)*r p.1 d (index d b)) sets p.2
  have hb := booleanConstantJet_measurable_comp (Ω := Ω) sets
    (fun a d => (monomialArrayPolynomial (e d) (fun j => c d j+w d j*r a d j)).coeff 0)
    (fun d => affineConstantCoefficient_measurable (e d) (c d) (w d) (fun a => r a d) (hr d))
  have hU : Measurable U := (hb.comp measurable_fst).add
    (jointBooleanSampler_measurable_frozen (Ω := Ω) h sets
      (fun a d b => c d (index d b)+w d (index d b)*r a d (index d b))
      (fun d b => measurable_const.add (measurable_const.mul (hr d (index d b)))))
  have hm : Measurable (fun p : Ω × (JointBlockParameter B h α → ℝ) =>
      affineProductProfile (U p) (fun _ => (δ : ℝ)) (v p.1)) :=
    affineProductProfile_measurable_center U (fun p => v p.1) (fun _ => (δ : ℝ))
      (fun i => (measurable_pi_apply i).comp hU)
      (fun i => (measurable_pi_apply i).comp (hv.comp measurable_fst))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

end Erdos3

end

section

namespace Erdos3

theorem smallAffineSourceOutput_zero_rescale {Ω D G Z α : Type*} [Fintype α] [DecidableEq α]
    {B O C : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (C d)]
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (e : ∀ d, C d → SamplerTupleIndex G B h →₀ ℕ)
    (he : ∀ d, Function.Injective (e d)) (index : ∀ d, B d → C d)
    (hindex : ∀ d b, e d (index d b) = canonicalPrincipalExponent h d b)
    (c w : ∀ d, C d → ℝ) (sets : ∀ d, O d → Finset α) (extra : G → Option α → Z)
    (Q : Ω → D → ℝ) (scale : SamplerTupleIndex G B h → ℝ)
    (hQ : ∀ a d, Q a d ≠ 0) (hscale : ∀ k, scale k ≠ 0)
    (z : Ω → Z → ℝ) (r : Ω → ∀ d, C d → ℝ) (a : Ω) (x : JointBlockParameter B h α → ℝ) :
    smallAffineSourceOutput h e c w sets extra Q scale 0 z r
      (a, jointCubeScale h (fun i => scale (.inr i)) x) =
      booleanConstantJet sets
        (fun d => (monomialArrayPolynomial (e d) (fun j => c d j+w d j*r a d j)).coeff 0) +
      jointBooleanSampler h (fun d b => c d (index d b)+w d (index d b)*r a d (index d b)) sets x := by
  rw [← rawSourceOutput_eq_smallAffineSource h hh e he index hindex c w sets extra Q scale hQ hscale]
  unfold rawSourceOutput
  rw [rawCanonicalJet_rescale]
  exact canonicalScaledProductArrayJet_zero h _ sets _ _ e _ _ (Q a) scale _ (hQ a) hscale _ x

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff NNReal BigOperators

theorem exists_small_affine_source_tolerance_with_scale
    {Ω D G Z α Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [Fintype D] [DecidableEq D] [Fintype Z] [DecidableEq Z] [Fintype α] [DecidableEq α]
    {B O J : D → Type*} [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
    [∀ d, Fintype (O d)] [∀ d, DecidableEq (O d)] [∀ d, Nonempty (O d)]
    [∀ d, Fintype (J d)]
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (e : ∀ d, J d → SamplerTupleIndex G B h →₀ ℕ)
    (he : ∀ d, Function.Injective (e d)) (index : ∀ d, B d → J d)
    (hindex : ∀ d b, e d (index d b) = canonicalPrincipalExponent h d b)
    (c w : ∀ d, J d → ℝ) (r : Ω → ∀ d, J d → ℝ)
    (hr : ∀ d j, Measurable (fun a => r a d j))
    (z : Ω → Z → ℝ) (hz : ∀ j, Measurable (fun a => z a j))
    (sets : ∀ d, O d → Finset α) (hsets : ∀ d, Function.Injective (sets d))
    (hcard : ∀ d o, (sets d o).card ≤ h d)
    (block : ∀ d, O d → B d) (hblock : ∀ d, Function.Injective (block d))
    (c₀ C : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d)
    (hclow : ∀ d o, c₀ d ≤ |c d (index d (block d o))|-|w d (index d (block d o))|)
    (hcup : ∀ d o, |c d (index d (block d o))|+|w d (index d (block d o))| ≤ C d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (extra : G → Option α → Z) {degree : ℕ} (hdegree : ∀ d, h d ≤ degree)
    (htaildegree : ∀ d j, (e d j).sum (fun _ n => n) ≤ degree)
    {Csum Wsum : ℝ} (hCsum : 0 ≤ Csum) (hWsum : 0 ≤ Wsum)
    (hcsum : ∀ d, (∑ b, (|c d (index d b)|+|w d (index d b)|)) ≤ Csum)
    (hwsum : ∀ d, (∑ j, affineCoefficientAllowance (c d j) (w d j)) ≤ Wsum)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      t = booleanPerturbationScale (B := B) (O := O) (α := α) (AffineAuxiliaryIndex Z J) h c₀ C A T degree Csum Wsum ε ∧
      ∀ (Q : Ω → D → ℝ) (scale : SamplerTupleIndex G B h → ℝ),
      (∀ a d, Q a d ≠ 0) → (∀ k, 0 < scale k) →
      ∀ μ : Measure Ω, IsProbabilityMeasure μ →
      (∀ᵐ a ∂μ, ∀ j, |z a j| ≤ 1) →
      (∀ᵐ a ∂μ, ∀ d j, |r a d j| ≤ 1) →
      ∀ P : Ω × ((Σ d, O d) → ℝ) → Y, Measurable P →
      ∀ φ : Y → ℝ, Measurable φ → (∀ y, ‖φ y‖ ≤ 1) →
        |(∫ p, φ (P (p.1, smallAffineSourceOutput h e c w sets extra Q scale 0 z r p))
            ∂μ.prod (scaledJointCubeSource h (fun i => scale (.inr i)))) -
          ∫ p, φ (P (p.1, smallAffineSourceOutput h e c w sets extra Q scale t z r p))
            ∂μ.prod (scaledJointCubeSource h (fun i => scale (.inr i)))| ≤ ε := by
  classical
  have hprincipal : ∀ d b, Measurable (fun a => c d (index d b)+w d (index d b)*r a d (index d b)) :=
    fun d b => measurable_const.add (measurable_const.mul (hr d (index d b)))
  have hweights (d) : (∑ j ∈ nonprincipalCoefficientSlots (e d) (canonicalPrincipalExponent h d),
      |affineCoefficientAllowance (c d j) (w d j)|) ≤ Wsum :=
    (affineAllowance_nonprincipal_sum_le (e d) (canonicalPrincipalExponent h d) (c d) (w d)).trans (hwsum d)
  obtain ⟨t, ht, ht1, heq, hcomp⟩ := exists_raw_source_tolerance_with_scale (Y := Y)
    (fun a d b => c d (index d b)+w d (index d b)*r a d (index d b)) hprincipal
    (fun a => affineAuxiliaryVariables c w (z a) (r a)) (affineAuxiliaryVariables_measurable c w z r hz hr)
    sets hsets h hh hcard block hblock c₀ C hc₀ hC ψ hψ hrange hzero hone A T hLip hTransition
    (fun d => nonprincipalCoefficientSlots (e d) (canonicalPrincipalExponent h d))
    (fun d j => affineCoefficientAllowance (c d j) (w d j)) e affineAuxiliaryCoefficient
    (affineAuxiliaryExtra extra) hdegree (fun d j _ => htaildegree d j) hCsum hWsum hweights hε
  refine ⟨t, ht, ht1, heq, ?_⟩
  intro Q scale hQ hscale μ hμ hzb hrb P hP φ hφ hbound
  have haux : ∀ᵐ a ∂μ, ∀ j, |affineAuxiliaryVariables c w (z a) (r a) j| ≤ 1 := by
    filter_upwards [hzb, hrb] with a ha hR
    exact affineAuxiliaryVariables_abs_le c w (z a) (r a) ha hR
  have hlower : ∀ᵐ a ∂μ, ∀ d o,
      c₀ d ≤ |c d (index d (block d o))+w d (index d (block d o))*r a d (index d (block d o))| := by
    filter_upwards [hrb] with a ha d o
    exact (hclow d o).trans (affineParameter_abs_lower _ _ _ (ha d _))
  have hupper : ∀ᵐ a ∂μ, ∀ d o,
      |c d (index d (block d o))+w d (index d (block d o))*r a d (index d (block d o))| ≤ C d := by
    filter_upwards [hrb] with a ha d o
    exact (affineParameter_abs_upper _ _ _ (ha d _)).trans (hcup d o)
  have hsum : ∀ᵐ a ∂μ, ∀ d,
      (∑ b, |c d (index d b)+w d (index d b)*r a d (index d b)|) ≤ Csum := by
    filter_upwards [hrb] with a ha d
    exact (affinePrincipal_sum_le (index d) (c d) (w d) (r a d) (ha d)).trans (hcsum d)
  have hcst : ∀ d, Measurable (fun a =>
      (monomialArrayPolynomial (e d) (fun j => c d j+w d j*r a d j)).coeff 0) :=
    fun d => affineConstantCoefficient_measurable (e d) (c d) (w d) (fun a => r a d) (hr d)
  have hresult := hcomp Q scale
    (fun a d => (monomialArrayPolynomial (e d) (fun j => c d j+w d j*r a d j)).coeff 0)
    hQ hscale hcst μ hμ haux hlower hupper hsum P hP φ hφ hbound
  rw [rawSourceOutput_eq_smallAffineSource h hh e he index hindex c w sets extra Q scale hQ
      (fun k => (hscale k).ne') 0 z r,
    rawSourceOutput_eq_smallAffineSource h hh e he index hindex c w sets extra Q scale hQ
      (fun k => (hscale k).ne') t z r] at hresult
  exact hresult

theorem exists_small_affine_source_tolerance
    {Ω D G Z α Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [Fintype D] [DecidableEq D] [Fintype Z] [DecidableEq Z] [Fintype α] [DecidableEq α]
    {B O J : D → Type*} [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
    [∀ d, Fintype (O d)] [∀ d, DecidableEq (O d)] [∀ d, Nonempty (O d)]
    [∀ d, Fintype (J d)]
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (e : ∀ d, J d → SamplerTupleIndex G B h →₀ ℕ)
    (he : ∀ d, Function.Injective (e d)) (index : ∀ d, B d → J d)
    (hindex : ∀ d b, e d (index d b) = canonicalPrincipalExponent h d b)
    (c w : ∀ d, J d → ℝ) (r : Ω → ∀ d, J d → ℝ)
    (hr : ∀ d j, Measurable (fun a => r a d j))
    (z : Ω → Z → ℝ) (hz : ∀ j, Measurable (fun a => z a j))
    (sets : ∀ d, O d → Finset α) (hsets : ∀ d, Function.Injective (sets d))
    (hcard : ∀ d o, (sets d o).card ≤ h d)
    (block : ∀ d, O d → B d) (hblock : ∀ d, Function.Injective (block d))
    (c₀ C : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d)
    (hclow : ∀ d o, c₀ d ≤ |c d (index d (block d o))|-|w d (index d (block d o))|)
    (hcup : ∀ d o, |c d (index d (block d o))|+|w d (index d (block d o))| ≤ C d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (extra : G → Option α → Z) {degree : ℕ} (hdegree : ∀ d, h d ≤ degree)
    (htaildegree : ∀ d j, (e d j).sum (fun _ n => n) ≤ degree)
    {Csum Wsum : ℝ} (hCsum : 0 ≤ Csum) (hWsum : 0 ≤ Wsum)
    (hcsum : ∀ d, (∑ b, (|c d (index d b)|+|w d (index d b)|)) ≤ Csum)
    (hwsum : ∀ d, (∑ j, affineCoefficientAllowance (c d j) (w d j)) ≤ Wsum)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      ∀ (Q : Ω → D → ℝ) (scale : SamplerTupleIndex G B h → ℝ),
      (∀ a d, Q a d ≠ 0) → (∀ k, 0 < scale k) →
      ∀ μ : Measure Ω, IsProbabilityMeasure μ →
      (∀ᵐ a ∂μ, ∀ j, |z a j| ≤ 1) →
      (∀ᵐ a ∂μ, ∀ d j, |r a d j| ≤ 1) →
      ∀ P : Ω × ((Σ d, O d) → ℝ) → Y, Measurable P →
      ∀ φ : Y → ℝ, Measurable φ → (∀ y, ‖φ y‖ ≤ 1) →
        |(∫ p, φ (P (p.1, smallAffineSourceOutput h e c w sets extra Q scale 0 z r p))
            ∂μ.prod (scaledJointCubeSource h (fun i => scale (.inr i)))) -
          ∫ p, φ (P (p.1, smallAffineSourceOutput h e c w sets extra Q scale t z r p))
            ∂μ.prod (scaledJointCubeSource h (fun i => scale (.inr i)))| ≤ ε := by
  obtain ⟨t, hpos, hone, _, herr⟩ := exists_small_affine_source_tolerance_with_scale (Y := Y) h hh e he index hindex c w r hr z hz sets hsets hcard block hblock
    c₀ C hc₀ hC hclow hcup ψ hψ hrange hzero hone A T hLip hTransition extra
    hdegree htaildegree hCsum hWsum hcsum hwsum hε
  exact ⟨t, hpos, hone, herr⟩

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

theorem smallAffineSourceOutput_zero_integral {Ω D G Z α : Type*} [MeasurableSpace Ω]
    [Fintype D] [Fintype α] [DecidableEq α]
    {B O C : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (C d)]
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (e : ∀ d, C d → SamplerTupleIndex G B h →₀ ℕ)
    (he : ∀ d, Function.Injective (e d)) (index : ∀ d, B d → C d)
    (hindex : ∀ d b, e d (index d b) = canonicalPrincipalExponent h d b)
    (c w : ∀ d, C d → ℝ) (sets : ∀ d, O d → Finset α) (extra : G → Option α → Z)
    (Q : Ω → D → ℝ) (scale : SamplerTupleIndex G B h → ℝ)
    (hQ : ∀ a d, Q a d ≠ 0) (hscale : ∀ k, 0 < scale k)
    (z : Ω → Z → ℝ) (r : Ω → ∀ d, C d → ℝ) (μ : Measure Ω) [SFinite μ]
    (φ : Ω × ((Σ d, O d) → ℝ) → ℝ) :
    (∫ p, φ (p.1, smallAffineSourceOutput h e c w sets extra Q scale 0 z r p)
      ∂μ.prod (scaledJointCubeSource h (fun i => scale (.inr i)))) =
    ∫ p, φ (p.1, booleanConstantJet sets
        (fun d => (monomialArrayPolynomial (e d) (fun j => c d j+w d j*r p.1 d j)).coeff 0) +
      jointBooleanSampler h (fun d b => c d (index d b)+w d (index d b)*r p.1 d (index d b)) sets p.2)
      ∂μ.prod (jointBooleanSource h) := by
  rw [scaledJointCubeSource_prod_integral h _ (fun i => hscale (.inr i))]
  simp_rw [smallAffineSourceOutput_zero_rescale h hh e he index hindex c w sets extra Q scale hQ
    (fun k => (hscale k).ne') z r]

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff NNReal BigOperators

theorem exists_regularized_affine_comparison_with_parameters
    {Ω D G Z α Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [Fintype D] [DecidableEq D] [Fintype Z] [DecidableEq Z] [Fintype α] [DecidableEq α]
    {B O J : D → Type*} [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
    [∀ d, Fintype (O d)] [∀ d, DecidableEq (O d)] [∀ d, Nonempty (O d)] [∀ d, Fintype (J d)]
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (e : ∀ d, J d → SamplerTupleIndex G B h →₀ ℕ)
    (he : ∀ d, Function.Injective (e d)) (index : ∀ d, B d → J d)
    (hindex : ∀ d b, e d (index d b) = canonicalPrincipalExponent h d b)
    (c w : ∀ d, J d → ℝ) (r : Ω → ∀ d, J d → ℝ)
    (hr : ∀ d j, Measurable (fun a => r a d j))
    (z : Ω → Z → ℝ) (hz : ∀ j, Measurable (fun a => z a j))
    (sets : ∀ d, O d → Finset α) (hsets : ∀ d, Function.Injective (sets d))
    (hcard : ∀ d o, (sets d o).card ≤ h d)
    (block : ∀ d, O d → B d) (hblock : ∀ d, Function.Injective (block d))
    (c₀ C : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d)
    (hclow : ∀ d o, c₀ d ≤ |c d (index d (block d o))|-|w d (index d (block d o))|)
    (hcup : ∀ d o, |c d (index d (block d o))|+|w d (index d (block d o))| ≤ C d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (extra : G → Option α → Z) {degree : ℕ} (hdegree : ∀ d, h d ≤ degree)
    (htaildegree : ∀ d j, (e d j).sum (fun _ n => n) ≤ degree)
    {Csum Wsum : ℝ} (hCsum : 0 ≤ Csum) (hWsum : 0 ≤ Wsum)
    (hcsum : ∀ d, (∑ b, (|c d (index d b)|+|w d (index d b)|)) ≤ Csum)
    (hwsum : ∀ d, (∑ j, affineCoefficientAllowance (c d j) (w d j)) ≤ Wsum)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧
      (δ : ℝ) = booleanRegularizationRadius (B := B) (O := O) (α := α) h c₀ C A T (ε/2) ∧
      ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      t = booleanPerturbationScale (B := B) (O := O) (α := α) (AffineAuxiliaryIndex Z J) h c₀ C A T degree Csum Wsum (ε/2) ∧
      ∀ (Q : Ω → D → ℝ) (scale : SamplerTupleIndex G B h → ℝ),
      (∀ a d, Q a d ≠ 0) → (∀ k, 0 < scale k) →
      ∀ μ : Measure Ω, IsProbabilityMeasure μ →
      (∀ᵐ a ∂μ, ∀ j, |z a j| ≤ 1) → (∀ᵐ a ∂μ, ∀ d j, |r a d j| ≤ 1) →
      ∀ P : Ω × ((Σ d, O d) → ℝ) → Y, Measurable P →
      ∀ φ : Y → ℝ, Measurable φ → (∀ y, ‖φ y‖ ≤ 1) →
      |(∫ p, regularizedAffineIdealDensity h e index c w sets δ (r p.1) p.2*φ (P p) ∂μ.prod volume) -
        ∫ p, φ (P (p.1, smallAffineSourceOutput h e c w sets extra Q scale t z r p))
          ∂μ.prod (scaledJointCubeSource h (fun i => scale (.inr i)))| ≤ ε := by
  obtain ⟨δ, hδ, hδ1, hδeq, hreg⟩ := exists_retained_boolean_regularization_with_radius (Ω := Ω) h hh sets hsets hcard block hblock
    c₀ C hc₀ hC ψ hψ hrange hzero hone A T hLip hTransition (half_pos hε)
  obtain ⟨t, ht, ht1, hteq, hraw⟩ := exists_small_affine_source_tolerance_with_scale (Y := Y) h hh e he index hindex c w r hr z hz
    sets hsets hcard block hblock c₀ C hc₀ hC hclow hcup ψ hψ hrange hzero hone A T hLip hTransition
    extra hdegree htaildegree hCsum hWsum hcsum hwsum (half_pos hε)
  refine ⟨δ, hδ, hδ1, hδeq, t, ht, ht1, hteq, ?_⟩
  intro Q scale hQ hscale μ hμ hzb hrb P hP φ hφ hbound
  let : IsProbabilityMeasure μ := hμ
  let cp := fun a d b => c d (index d b)+w d (index d b)*r a d (index d b)
  let b := fun a => booleanConstantJet sets
    (fun d => (monomialArrayPolynomial (e d) (fun j => c d j+w d j*r a d j)).coeff 0)
  have hcp : ∀ d j, Measurable (fun a => cp a d j) :=
    fun d j => measurable_const.add (measurable_const.mul (hr d (index d j)))
  have hb : Measurable b := booleanConstantJet_measurable_comp sets _
    (fun d => affineConstantCoefficient_measurable (e d) (c d) (w d) (fun a => r a d) (hr d))
  have hgood : ∀ᵐ a ∂μ, (∀ d o, c₀ d ≤ |cp a d (block d o)|) ∧ (∀ d o, |cp a d (block d o)| ≤ C d) := by
    filter_upwards [hrb] with a ha
    exact ⟨fun d o => (hclow d o).trans (affineParameter_abs_lower _ _ _ (ha d _)),
      fun d o => (affineParameter_abs_upper _ _ _ (ha d _)).trans (hcup d o)⟩
  have hreg' := hreg cp b hcp hb μ hμ hgood (fun p => φ (P p)) (hφ.comp hP) (fun p => hbound (P p))
  have hideal := smallAffineSourceOutput_zero_integral h hh e he index hindex c w sets extra Q scale
    hQ hscale z r μ (fun p => φ (P p))
  change (∫ p, φ (P (p.1, smallAffineSourceOutput h e c w sets extra Q scale 0 z r p))
      ∂μ.prod (scaledJointCubeSource h (fun i => scale (.inr i)))) =
    (∫ p, φ (P (p.1, b p.1+jointBooleanSampler h (cp p.1) sets p.2)) ∂μ.prod (jointBooleanSource h)) at hideal
  rw [← hideal] at hreg'
  have hraw' := hraw Q scale hQ hscale μ hμ hzb hrb P hP φ hφ hbound
  have htri := abs_sub_le
    (∫ p, regularizedAffineIdealDensity h e index c w sets δ (r p.1) p.2*φ (P p) ∂μ.prod volume)
    (∫ p, φ (P (p.1, smallAffineSourceOutput h e c w sets extra Q scale 0 z r p))
      ∂μ.prod (scaledJointCubeSource h (fun i => scale (.inr i))))
    (∫ p, φ (P (p.1, smallAffineSourceOutput h e c w sets extra Q scale t z r p))
      ∂μ.prod (scaledJointCubeSource h (fun i => scale (.inr i))))
  change |(∫ p, regularizedAffineIdealDensity h e index c w sets δ (r p.1) p.2*φ (P p) ∂μ.prod volume) -
    (∫ p, φ (P (p.1, smallAffineSourceOutput h e c w sets extra Q scale 0 z r p))
      ∂μ.prod (scaledJointCubeSource h (fun i => scale (.inr i))))| ≤ ε/2 at hreg'
  linarith

theorem exists_regularized_affine_comparison
    {Ω D G Z α Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [Fintype D] [DecidableEq D] [Fintype Z] [DecidableEq Z] [Fintype α] [DecidableEq α]
    {B O J : D → Type*} [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
    [∀ d, Fintype (O d)] [∀ d, DecidableEq (O d)] [∀ d, Nonempty (O d)] [∀ d, Fintype (J d)]
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (e : ∀ d, J d → SamplerTupleIndex G B h →₀ ℕ)
    (he : ∀ d, Function.Injective (e d)) (index : ∀ d, B d → J d)
    (hindex : ∀ d b, e d (index d b) = canonicalPrincipalExponent h d b)
    (c w : ∀ d, J d → ℝ) (r : Ω → ∀ d, J d → ℝ)
    (hr : ∀ d j, Measurable (fun a => r a d j))
    (z : Ω → Z → ℝ) (hz : ∀ j, Measurable (fun a => z a j))
    (sets : ∀ d, O d → Finset α) (hsets : ∀ d, Function.Injective (sets d))
    (hcard : ∀ d o, (sets d o).card ≤ h d)
    (block : ∀ d, O d → B d) (hblock : ∀ d, Function.Injective (block d))
    (c₀ C : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d)
    (hclow : ∀ d o, c₀ d ≤ |c d (index d (block d o))|-|w d (index d (block d o))|)
    (hcup : ∀ d o, |c d (index d (block d o))|+|w d (index d (block d o))| ≤ C d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (extra : G → Option α → Z) {degree : ℕ} (hdegree : ∀ d, h d ≤ degree)
    (htaildegree : ∀ d j, (e d j).sum (fun _ n => n) ≤ degree)
    {Csum Wsum : ℝ} (hCsum : 0 ≤ Csum) (hWsum : 0 ≤ Wsum)
    (hcsum : ∀ d, (∑ b, (|c d (index d b)|+|w d (index d b)|)) ≤ Csum)
    (hwsum : ∀ d, (∑ j, affineCoefficientAllowance (c d j) (w d j)) ≤ Wsum)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧ ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      ∀ (Q : Ω → D → ℝ) (scale : SamplerTupleIndex G B h → ℝ),
      (∀ a d, Q a d ≠ 0) → (∀ k, 0 < scale k) →
      ∀ μ : Measure Ω, IsProbabilityMeasure μ →
      (∀ᵐ a ∂μ, ∀ j, |z a j| ≤ 1) → (∀ᵐ a ∂μ, ∀ d j, |r a d j| ≤ 1) →
      ∀ P : Ω × ((Σ d, O d) → ℝ) → Y, Measurable P →
      ∀ φ : Y → ℝ, Measurable φ → (∀ y, ‖φ y‖ ≤ 1) →
      |(∫ p, regularizedAffineIdealDensity h e index c w sets δ (r p.1) p.2*φ (P p) ∂μ.prod volume) -
        ∫ p, φ (P (p.1, smallAffineSourceOutput h e c w sets extra Q scale t z r p))
          ∂μ.prod (scaledJointCubeSource h (fun i => scale (.inr i)))| ≤ ε := by
  obtain ⟨δ, hδ, hδ1, _, t, ht, ht1, _, herr⟩ := exists_regularized_affine_comparison_with_parameters (Ω := Ω) (Y := Y) h hh e he index hindex c w r hr z hz sets hsets hcard block hblock
    c₀ C hc₀ hC hclow hcup ψ hψ hrange hzero hone A T hLip hTransition extra
    hdegree htaildegree hCsum hWsum hcsum hwsum hε
  exact ⟨δ, hδ, hδ1, t, ht, ht1, herr⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ActiveAveragedProfileComparison
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

variable {S R T U : Type*} [Fintype S] [Fintype R] [Fintype T]

noncomputable def maskedSiteFactor (label : S → U → R) (r : S → R)
    (f : T → S → U → ℂ) (k : T) (s : S) (u : U) : ℂ :=
  if label s u = r s then f k s u else 0

omit [Fintype R] [Fintype T] in
theorem maskedSiteFactor_prod (label : S → U → R) (r : S → R)
    (f : T → S → U → ℂ) (k : T) (u : S → U) :
    (∏ s, maskedSiteFactor label r f k s (u s)) =
      if (fun s => label s (u s)) = r then ∏ s, f k s (u s) else 0 := by
  by_cases hr : (fun s => label s (u s)) = r
  · have hs (s : S) : label s (u s) = r s := congrFun hr s
    simp only [ite_true, maskedSiteFactor, hs]
  · simp only [hr, ite_false]
    obtain ⟨s, hs⟩ : ∃ s, label s (u s) ≠ r s := by
      by_contra hn
      apply hr
      funext s
      by_contra hs
      exact hn ⟨s, hs⟩
    exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp only [maskedSiteFactor, hs, ite_false])

theorem maskedSiteExpansion_identity [DecidableEq S] (label : S → U → R) (mask : (S → R) → ℂ)
    (c : T → ℂ) (f : T → S → U → ℂ) (u : S → U) :
    (∑ r : S → R, ∑ k, (mask r*c k)*∏ s, maskedSiteFactor label r f k s (u s)) =
      mask (fun s => label s (u s))*(∑ k, c k*∏ s, f k s (u s)) := by
  simp_rw [maskedSiteFactor_prod]
  rw [Finset.sum_eq_single (fun s => label s (u s))]
  · simp only [ite_true, Finset.mul_sum, mul_assoc]
  · intro r _ hr
    simp only [Ne.symm hr, ite_false, mul_zero, Finset.sum_const_zero]
  · simp

omit [Fintype S] [Fintype R] [Fintype T] in
theorem maskedSiteFactor_bound (label : S → U → R) (r : S → R)
    (f : T → S → U → ℂ) (hf : ∀ k s u, ‖f k s u‖ ≤ 1) (k : T) (s : S) (u : U) :
    ‖maskedSiteFactor label r f k s u‖ ≤ 1 := by
  unfold maskedSiteFactor
  split_ifs
  · exact hf k s u
  · simp

theorem maskedSiteExpansion_coefficient_sum [DecidableEq S] (mask : (S → R) → ℂ) (c : T → ℂ)
    {G A : ℝ} (hG : 0 ≤ G) (hm : ∀ r, ‖mask r‖ ≤ G) (hc : (∑ k, ‖c k‖) ≤ A) :
    (∑ r : S → R, ∑ k, ‖mask r*c k‖) ≤ (Fintype.card R : ℝ)^Fintype.card S*G*A := by
  simp_rw [norm_mul]
  calc
    _ ≤ ∑ _r : S → R, G*A := by
      apply Finset.sum_le_sum
      intro r _
      rw [← Finset.mul_sum]
      exact mul_le_mul (hm r) hc (Finset.sum_nonneg (fun k _ => norm_nonneg _)) hG
    _ = _ := by simp [mul_assoc]

theorem maskedSiteExpansion_error [DecidableEq S] (label : S → U → R) (mask : (S → R) → ℂ)
    (F : (S → U) → ℂ) (c : T → ℂ) (f : T → S → U → ℂ)
    {G ε : ℝ} (hG : 0 ≤ G) (hm : ∀ r, ‖mask r‖ ≤ G)
    (he : ∀ u, ‖F u-∑ k, c k*∏ s, f k s (u s)‖ ≤ ε) (u : S → U) :
    ‖mask (fun s => label s (u s))*F u-
      ∑ r : S → R, ∑ k, (mask r*c k)*∏ s, maskedSiteFactor label r f k s (u s)‖ ≤ G*ε := by
  rw [maskedSiteExpansion_identity, ← mul_sub, norm_mul]
  exact mul_le_mul (hm _) (he u) (norm_nonneg _) hG

theorem maskedSiteExpansion_coefficient_le_exp [DecidableEq S] (mask : (S → R) → ℂ) (c : T → ℂ)
    {P Q A : ℝ} (hR : (Fintype.card R : ℝ) ≤ Real.exp P)
    (hm : ∀ r, ‖mask r‖ ≤ Real.exp Q) (hc : (∑ k, ‖c k‖) ≤ Real.exp A) :
    (∑ r : S → R, ∑ k, ‖mask r*c k‖) ≤ Real.exp (Fintype.card S*P+Q+A) := by
  apply (maskedSiteExpansion_coefficient_sum mask c (Real.exp_nonneg Q) hm hc).trans
  calc
    _ ≤ (Real.exp P)^Fintype.card S*Real.exp Q*Real.exp A := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]

theorem maskedSiteIndex_card [DecidableEq S] :
    Fintype.card ((S → R) × T) = Fintype.card R^Fintype.card S*Fintype.card T := by simp

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

theorem unitCoefficientSource_abs_le (I : Type*) [Fintype I] :
    ∀ᵐ r ∂unitCoefficientSource I, ∀ i, |r i| ≤ 1 := by
  filter_upwards [unitCoefficientSource_norm_le I] with r hr i
  exact (Real.norm_eq_abs (r i)).symm.trans_le ((norm_le_pi_norm r i).trans hr)

theorem jointUnitCoefficientSource_abs_le {D : Type*} [Fintype D]
    (J N : D → Type*) [∀ d, Fintype (J d)] [∀ d, Fintype (N d)] :
    ∀ᵐ r ∂jointUnitCoefficientSource J N, ∀ d j, |r d j| ≤ 1 := by
  apply (ae_all_iff).mpr
  intro d
  exact (measurePreserving_eval (fun d => unitCoefficientSource (J d ⊕ N d)) d).quasiMeasurePreserving.ae
    (unitCoefficientSource_abs_le (J d ⊕ N d))

theorem affineAuxiliaryVariables_joint_unit_bound {D Z : Type*} [Fintype D]
    (J N : D → Type*) [∀ d, Fintype (J d)] [∀ d, Fintype (N d)]
    (c w : ∀ d, J d ⊕ N d → ℝ) (z : Z → ℝ) (hz : ∀ a, |z a| ≤ 1) :
    ∀ᵐ r ∂jointUnitCoefficientSource J N, ∀ a, |affineAuxiliaryVariables c w z r a| ≤ 1 := by
  filter_upwards [jointUnitCoefficientSource_abs_le J N] with r hr
  exact affineAuxiliaryVariables_abs_le c w z r hz hr

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

noncomputable def averagedRegularizedIdeal {D G α : Type*}
    [Fintype D] [Fintype α] [DecidableEq α]
    {B O J N : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
    [∀ d, Fintype (J d)] [∀ d, Fintype (N d)]
    (h : D → ℕ) (e : ∀ d, J d ⊕ N d → SamplerTupleIndex G B h →₀ ℕ)
    (index : ∀ d, B d → J d ⊕ N d) (c w : ∀ d, J d ⊕ N d → ℝ)
    (sets : ∀ d, O d → Finset α) (δ : ℝ≥0) : ((Σ d, O d) → ℝ) → ℝ :=
  densityMixture (jointUnitCoefficientSource J N) (regularizedAffineIdealDensity h e index c w sets δ)

theorem regularizedAffineIdealDensity_joint_measurable {D G α : Type*}
    [Fintype D] [Fintype α] [DecidableEq α]
    {B O J N : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
    [∀ d, Fintype (J d)] [∀ d, Fintype (N d)]
    (h : D → ℕ) (e : ∀ d, J d ⊕ N d → SamplerTupleIndex G B h →₀ ℕ)
    (index : ∀ d, B d → J d ⊕ N d) (c w : ∀ d, J d ⊕ N d → ℝ)
    (sets : ∀ d, O d → Finset α) (δ : ℝ≥0) :
    Measurable (Function.uncurry (regularizedAffineIdealDensity h e index c w sets δ)) :=
  regularizedAffineIdealDensity_measurable_comp
    (Ω := (∀ d, J d ⊕ N d → ℝ) × ((Σ d, O d) → ℝ)) h e index c w sets δ (fun p => p.1)
    (fun d j => (measurable_pi_apply j).comp ((measurable_pi_apply d).comp measurable_fst))
    (fun p => p.2) measurable_snd

theorem averagedRegularizedIdeal_measurable {D G α : Type*}
    [Fintype D] [Fintype α] [DecidableEq α]
    {B O J N : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
    [∀ d, Fintype (J d)] [∀ d, Fintype (N d)]
    (h : D → ℕ) (e : ∀ d, J d ⊕ N d → SamplerTupleIndex G B h →₀ ℕ)
    (index : ∀ d, B d → J d ⊕ N d) (c w : ∀ d, J d ⊕ N d → ℝ)
    (sets : ∀ d, O d → Finset α) (δ : ℝ≥0) :
    Measurable (averagedRegularizedIdeal h e index c w sets δ) :=
  (regularizedAffineIdealDensity_joint_measurable h e index c w sets δ).stronglyMeasurable.integral_prod_left'.measurable

theorem averagedRegularizedIdeal_spec {D G α : Type*}
    [Fintype D] [Fintype α] [DecidableEq α]
    {B O J N : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
    [∀ d, Fintype (J d)] [∀ d, Fintype (N d)]
    (h : D → ℕ) (e : ∀ d, J d ⊕ N d → SamplerTupleIndex G B h →₀ ℕ)
    (index : ∀ d, B d → J d ⊕ N d) (c w : ∀ d, J d ⊕ N d → ℝ)
    (sets : ∀ d, O d → Finset α) (δ : ℝ≥0) (hδ : 0 < δ) :
    (∀ x, averagedRegularizedIdeal h e index c w sets δ x ∈
      Set.Icc (0 : ℝ) (δ⁻¹ ^ Fintype.card (Σ d, O d) : ℝ≥0)) ∧
      LipschitzWith (affineProductProfileLip (Σ d, O d) δ) (averagedRegularizedIdeal h e index c w sets δ) ∧
      Integrable (averagedRegularizedIdeal h e index c w sets δ) ∧
      (∫ x, averagedRegularizedIdeal h e index c w sets δ x) = 1 := by
  have hm := regularizedAffineIdealDensity_joint_measurable h e index c w sets δ
  have hb := densityMixture_uniform_bound (jointUnitCoefficientSource J N) _
    (δ⁻¹ ^ Fintype.card (Σ d, O d)) (affineProductProfileLip (Σ d, O d) δ)
    (fun x => (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    (Filter.Eventually.of_forall (fun r => regularizedAffineIdealDensity_bounds h e index c w sets δ hδ r))
  have hp := densityMixture_probability_density (jointUnitCoefficientSource J N) volume _ hm
    (Filter.Eventually.of_forall (fun r => regularizedAffineIdealDensity_probability h e index c w sets δ hδ r))
  exact ⟨hb.1, hb.2, hp.2.1, hp.2.2⟩

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

noncomputable def idealSiteLogBudget (m q : ℕ) (P : ℝ) : ℝ :=
  q+(m : ℝ)*P+affineProfileLogBound m P+P+1

theorem idealSiteLogBudget_bounds (m q : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ idealSiteLogBudget m q P ∧ P ≤ idealSiteLogBudget m q P ∧
    (m : ℝ)*P ≤ idealSiteLogBudget m q P ∧
    affineProfileLogBound m P+q ≤ idealSiteLogBudget m q P := by
  have hf := affineProfileLogBound_nonneg m hP
  have hm : 0 ≤ (m : ℝ)*P := by positivity
  unfold idealSiteLogBudget
  constructor
  · positivity
  constructor
  · linarith [Nat.cast_nonneg (α := ℝ) q]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) q]

theorem idealSiteProfile_bounds (I : Type*) [Fintype I] (q : ℕ)
    (η : ℝ≥0) (hη : 0 < η) {P : ℝ} (hP : 0 ≤ P) (hηP : (η : ℝ)⁻¹ ≤ Real.exp P) :
    ((η⁻¹^Fintype.card I : ℝ≥0) : ℝ) ≤ Real.exp (idealSiteLogBudget (Fintype.card I) q P) ∧
    ((affineProductProfileLip I η*(2 : ℝ≥0)^q : ℝ≥0) : ℝ) ≤
      Real.exp (idealSiteLogBudget (Fintype.card I) q P) := by
  have hb := idealSiteLogBudget_bounds (Fintype.card I) q hP
  constructor
  · apply le_trans _ (Real.exp_le_exp.mpr hb.2.2.1)
    simpa only [NNReal.coe_pow, NNReal.coe_inv] using
      profileWidthPower_le_exp (Fintype.card I) (show (0 : ℝ) < η from hη) hηP
  · have hp := affineProductProfileLip_le_exp I hηP
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hq : (2 : ℝ)^q ≤ Real.exp q := by
      calc
        _ ≤ (Real.exp 1)^q := by gcongr
        _ = _ := by rw [← Real.exp_nat_mul]; simp
    apply le_trans _ (Real.exp_le_exp.mpr hb.2.2.2)
    simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat]
    calc
      _ ≤ Real.exp (affineProfileLogBound (Fintype.card I) P)*Real.exp q := by gcongr
      _ = _ := (Real.exp_add _ _).symm

section Ideal

variable {D G α : Type*} [Fintype D] [Fintype α] [DecidableEq α]
  {B O J N : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
  [∀ d, Fintype (J d)] [∀ d, Fintype (N d)]
  (h : D → ℕ) (e : ∀ d, J d ⊕ N d → SamplerTupleIndex G B h →₀ ℕ)
  (index : ∀ d, B d → J d ⊕ N d) (c w : ∀ d, J d ⊕ N d → ℝ)
  (sets : ∀ d, O d → Finset α)

noncomputable def averagedIdealSiteFunction (η : ℝ≥0) (x : Finset α → D → ℝ) : ℂ :=
  averagedRegularizedIdeal h e index c w sets η (booleanSiteJets sets x)

theorem averagedIdealSiteFunction_bound (η : ℝ≥0) (hη : 0 < η) (x : Finset α → D → ℝ) :
    ‖averagedIdealSiteFunction h e index c w sets η x‖ ≤ (η⁻¹^Fintype.card (Σ d, O d) : ℝ≥0) := by
  have hx := (averagedRegularizedIdeal_spec h e index c w sets η hη).1 (booleanSiteJets sets x)
  simpa only [averagedIdealSiteFunction, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2

theorem averagedIdealSiteFunction_lipschitz (η : ℝ≥0) (hη : 0 < η) :
    LipschitzWith (affineProductProfileLip (Σ d, O d) η*(2 : ℝ≥0)^Fintype.card α)
      (averagedIdealSiteFunction h e index c w sets η) := by
  unfold averagedIdealSiteFunction
  have hi := (averagedRegularizedIdeal_spec h e index c w sets η hη).2.1
  simpa only [one_mul, Function.comp_def] using
    Complex.isometry_ofReal.lipschitzWith.comp (hi.comp (booleanSiteJets_lipschitz sets))

end Ideal

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical

theorem exists_averaged_ideal_site_approximation
    {D G α : Type*} [Fintype D] [Fintype α] [DecidableEq α]
    {B O J N : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
    [∀ d, Fintype (J d)] [∀ d, Fintype (N d)]
    (h : D → ℕ) (e : ∀ d, J d ⊕ N d → SamplerTupleIndex G B h →₀ ℕ)
    (index : ∀ d, B d → J d ⊕ N d) (c w : ∀ d, J d ⊕ N d → ℝ)
    (sets : ∀ d, O d → Finset α) (η : ℝ≥0) (hη : 0 < η)
    {R ε P : ℝ} (hR : 0 < R) (hε : 0 < ε) (hP : 0 ≤ P)
    (hRP : R ≤ Real.exp P) (hεP : ε⁻¹ ≤ Real.exp P) (hηP : (η : ℝ)⁻¹ ≤ Real.exp P) :
    let Q := idealSiteLogBudget (Fintype.card (Σ d, O d)) (Fintype.card α) P
    ∃ n : ℕ, (n : ℝ) ≤ Real.exp (4*Q+8) ∧
      ∃ (a : (Finset α × D → Fin n) → ℂ)
        (f : (Finset α × D → Fin n) → Finset α → (D → ℝ) → ℂ),
        (∑ k, ‖a k‖) ≤ Real.exp ((Fintype.card (Finset α)*Fintype.card D : ℕ)*(4*Q+8)+Q) ∧
        (∀ k s x, ‖f k s x‖ ≤ 1) ∧
        (∀ k s, LipschitzWith ⟨Real.exp (Fintype.card D+6*Q+12), Real.exp_nonneg _⟩ (f k s)) ∧
        ∀ x : Finset α → D → ℝ, (∀ s d, |x s d| ≤ R) →
          ‖(averagedRegularizedIdeal h e index c w sets η (booleanSiteJets sets x) : ℂ)-
            ∑ k, a k*∏ s, f k s (x s)‖ ≤ ε := by
  have hb := idealSiteLogBudget_bounds (Fintype.card (Σ d, O d)) (Fintype.card α) hP
  have hp := idealSiteProfile_bounds (Σ d, O d) (Fintype.card α) η hη hP hηP
  have happrox := exists_grouped_site_approximation (S := Finset α) (D := D)
    (averagedIdealSiteFunction h e index c w sets η)
    (η⁻¹^Fintype.card (Σ d, O d))
    (affineProductProfileLip (Σ d, O d) η*(2 : ℝ≥0)^Fintype.card α)
    (averagedIdealSiteFunction_bound h e index c w sets η hη)
    (averagedIdealSiteFunction_lipschitz h e index c w sets η hη)
    (B := R) (ε := ε)
    (P := idealSiteLogBudget (Fintype.card (Σ d, O d)) (Fintype.card α) P)
    hR hε hb.1 (hRP.trans (Real.exp_le_exp.mpr hb.2.1)) hp.1 hp.2
    (hεP.trans (Real.exp_le_exp.mpr hb.2.1))
  dsimp only
  obtain ⟨n, hn, a, f, ha, hf, hLip, herr⟩ := happrox
  refine ⟨n, hn, a, f, ha, hf, hLip, ?_⟩
  intro x hx
  exact herr x hx

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical

theorem exists_buffered_ideal_site_approximation
    {D G α U : Type*} [Fintype D] [Fintype α] [DecidableEq α] [PseudoMetricSpace U]
    {B O J N : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
    [∀ d, Fintype (J d)] [∀ d, Fintype (N d)]
    (h : D → ℕ) (e : ∀ d, J d ⊕ N d → SamplerTupleIndex G B h →₀ ℕ)
    (index : ∀ d, B d → J d ⊕ N d) (c w : ∀ d, J d ⊕ N d → ℝ)
    (sets : ∀ d, O d → Finset α) (η : ℝ≥0) (hη : 0 < η)
    {R ε P : ℝ} (hR : 0 < R) (hε : 0 < ε) (hP : 0 ≤ P)
    (hRP : R ≤ Real.exp P) (hεP : ε⁻¹ ≤ Real.exp P) (hηP : (η : ℝ)⁻¹ ≤ Real.exp P)
    (y : Finset α → U → D → ℝ) (χ : Finset α → U → ℂ) {L C : ℝ≥0}
    (hy : ∀ s, LipschitzWith L (y s)) (hχ : ∀ s, LipschitzWith C (χ s))
    (hχ1 : ∀ s u, ‖χ s u‖ ≤ 1) (hsupport : ∀ s u, χ s u ≠ 0 → ∀ d, |y s u d| ≤ R) :
    let Q := idealSiteLogBudget (Fintype.card (Σ d, O d)) (Fintype.card α) P
    ∃ n : ℕ, (n : ℝ) ≤ Real.exp (4*Q+8) ∧
      ∃ (a : (Finset α × D → Fin n) → ℂ) (f : (Finset α × D → Fin n) → Finset α → U → ℂ),
        (∑ k, ‖a k‖) ≤ Real.exp ((Fintype.card (Finset α)*Fintype.card D : ℕ)*(4*Q+8)+Q) ∧
        (∀ k s u, ‖f k s u‖ ≤ 1) ∧
        (∀ k s, LipschitzWith (⟨Real.exp (Fintype.card D+6*Q+12), Real.exp_nonneg _⟩*L+C) (f k s)) ∧
        ∀ u : Finset α → U,
          ‖(∏ s, χ s (u s))*(averagedRegularizedIdeal h e index c w sets η
              (booleanSiteJets sets (fun s => y s (u s))) : ℂ)-
            ∑ k, a k*∏ s, f k s (u s)‖ ≤ ε := by
  obtain ⟨n, hn, a, f, ha, hf, hLip, herr⟩ :=
    exists_averaged_ideal_site_approximation h e index c w sets η hη hR hε hP hRP hεP hηP
  dsimp only
  refine ⟨n, hn, a, bufferedSiteFactor y χ f, ha, ?_, ?_, ?_⟩
  · exact bufferedSiteFactor_bound y χ f hχ1 hf
  · exact bufferedSiteFactor_lipschitz y χ f hy hχ hLip hχ1 hf
  · intro u
    exact bufferedSiteExpansion_error y χ (averagedIdealSiteFunction h e index c w sets η)
      a f hε.le hχ1 hsupport herr u

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical

theorem exists_masked_ideal_site_approximation
    {D G α U R₀ : Type*} [Fintype D] [Fintype α] [DecidableEq α]
    [PseudoMetricSpace U] [Fintype R₀]
    {B O J N : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
    [∀ d, Fintype (J d)] [∀ d, Fintype (N d)]
    (h : D → ℕ) (e : ∀ d, J d ⊕ N d → SamplerTupleIndex G B h →₀ ℕ)
    (index : ∀ d, B d → J d ⊕ N d) (c w : ∀ d, J d ⊕ N d → ℝ)
    (sets : ∀ d, O d → Finset α) (η : ℝ≥0) (hη : 0 < η)
    {R ε P Z : ℝ} (hR : 0 < R) (hε : 0 < ε) (hP : 0 ≤ P)
    (hRP : R ≤ Real.exp P) (hεP : ε⁻¹ ≤ Real.exp P) (hηP : (η : ℝ)⁻¹ ≤ Real.exp P)
    (y : Finset α → U → D → ℝ) (χ : Finset α → U → ℂ) {L C : ℝ≥0}
    (hy : ∀ s, LipschitzWith L (y s)) (hχ : ∀ s, LipschitzWith C (χ s))
    (hχ1 : ∀ s u, ‖χ s u‖ ≤ 1) (hsupport : ∀ s u, χ s u ≠ 0 → ∀ d, |y s u d| ≤ R)
    (label : Finset α → U → R₀) (mask : (Finset α → R₀) → ℂ)
    (hresidue : (Fintype.card R₀ : ℝ) ≤ Real.exp Z) (hmask : ∀ r, ‖mask r‖ ≤ Real.exp Z) :
    let Q := idealSiteLogBudget (Fintype.card (Σ d, O d)) (Fintype.card α) P
    ∃ n : ℕ, (n : ℝ) ≤ Real.exp (4*Q+8) ∧
      ∃ (a : (Finset α × D → Fin n) → ℂ) (f : (Finset α × D → Fin n) → Finset α → U → ℂ),
        (∑ r : Finset α → R₀, ∑ k, ‖mask r*a k‖) ≤
          Real.exp (Fintype.card (Finset α)*Z+Z+
            ((Fintype.card (Finset α)*Fintype.card D : ℕ)*(4*Q+8)+Q)) ∧
        (∀ k s u, ‖f k s u‖ ≤ 1) ∧
        (∀ k s, LipschitzWith (⟨Real.exp (Fintype.card D+6*Q+12), Real.exp_nonneg _⟩*L+C) (f k s)) ∧
        ∀ u : Finset α → U,
          ‖mask (fun s => label s (u s))*((∏ s, χ s (u s))*
              (averagedRegularizedIdeal h e index c w sets η
                (booleanSiteJets sets (fun s => y s (u s))) : ℂ))-
            ∑ r : Finset α → R₀, ∑ k, (mask r*a k)*∏ s, maskedSiteFactor label r f k s (u s)‖ ≤
              Real.exp Z*ε := by
  obtain ⟨n, hn, a, f, ha, hf, hLip, herr⟩ :=
    exists_buffered_ideal_site_approximation h e index c w sets η hη hR hε hP hRP hεP hηP
      y χ hy hχ hχ1 hsupport
  dsimp only
  refine ⟨n, hn, a, f, ?_, hf, hLip, ?_⟩
  · exact maskedSiteExpansion_coefficient_le_exp mask a hresidue hmask ha
  · intro u
    exact maskedSiteExpansion_error label mask
      (fun u => (∏ s, χ s (u s))*(averagedIdealSiteFunction h e index c w sets η (fun s => y s (u s))))
      a f (Real.exp_nonneg Z) hmask herr u

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

variable {D G α : Type*} [Fintype D] [Fintype G] [Fintype α] [DecidableEq α]
  (Z : Type*) [Fintype Z] {B : D → Type*} [∀ d, Fintype (B d)] (h : D → ℕ)
  (P : D → Prop) [DecidablePred P]
  {O : {d // ¬P d} → Type*} [∀ d, Fintype (O d)] (sets : ∀ d, O d → Finset α)

noncomputable def activeProfileIdeal (δ : ℝ≥0)
    (r : ActiveProfileCoefficientIndex G B h P → ℝ) : ((Σ d, O d) → ℝ) → ℝ :=
  partitionedRegularizedIdeal h P sets δ (profileNoiseWithActive (Z := Z) h P (fun _ => 0) r)

omit [Fintype G] [Fintype Z] in
theorem activeProfileIdeal_measurable (δ : ℝ≥0) :
    Measurable (Function.uncurry (activeProfileIdeal (G := G) (B := B) Z h P sets δ)) := by
  apply partitionedRegularizedIdeal_measurable h P sets δ
  intro j
  exact profileNoiseWithActive_measurable h P (fun _ _ => 0) id
    (fun _ => measurable_const) (fun i => measurable_pi_apply i) j

noncomputable def activeAveragedProfileIdeal (δ : ℝ≥0) : ((Σ d, O d) → ℝ) → ℝ :=
  densityMixture (unitCoefficientSource (ActiveProfileCoefficientIndex G B h P))
    (activeProfileIdeal Z h P sets δ)

omit [Fintype Z] in
theorem activeAveragedProfileIdeal_measurable (δ : ℝ≥0) :
    Measurable (activeAveragedProfileIdeal (G := G) (B := B) Z h P sets δ) :=
  (activeProfileIdeal_measurable (G := G) (B := B) Z h P sets δ).stronglyMeasurable.integral_prod_left'.measurable

omit [Fintype Z] in
theorem activeAveragedProfileIdeal_spec (δ : ℝ≥0) (hδ : 0 < δ) :
    (∀ v, activeAveragedProfileIdeal (G := G) (B := B) Z h P sets δ v ∈
      Set.Icc (0 : ℝ) (δ⁻¹ ^ Fintype.card (Σ d, O d) : ℝ≥0)) ∧
    LipschitzWith (affineProductProfileLip (Σ d, O d) δ)
      (activeAveragedProfileIdeal (G := G) (B := B) Z h P sets δ) ∧
    Integrable (activeAveragedProfileIdeal (G := G) (B := B) Z h P sets δ) ∧
    (∫ v, activeAveragedProfileIdeal (G := G) (B := B) Z h P sets δ v) = 1 := by
  have hm := activeProfileIdeal_measurable (G := G) (B := B) Z h P sets δ
  have hb := densityMixture_uniform_bound (unitCoefficientSource (ActiveProfileCoefficientIndex G B h P))
    (activeProfileIdeal Z h P sets δ) (δ⁻¹ ^ Fintype.card (Σ d, O d))
    (affineProductProfileLip (Σ d, O d) δ)
    (fun v => (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    (Filter.Eventually.of_forall (fun r => partitionedRegularizedIdeal_bounds h P sets δ hδ
      (profileNoiseWithActive (Z := Z) h P (fun _ => 0) r)))
  have hp := densityMixture_probability_density
    (unitCoefficientSource (ActiveProfileCoefficientIndex G B h P)) volume
    (activeProfileIdeal Z h P sets δ) hm
    (Filter.Eventually.of_forall (fun r => partitionedRegularizedIdeal_probability h P sets δ hδ
      (profileNoiseWithActive (Z := Z) h P (fun _ => 0) r)))
  exact ⟨hb.1, hb.2, hp.2.1, hp.2.2⟩

theorem activeAveragedProfileIdeal_zero_outside {degree : ℕ}
    (hdegree : ∀ d, h d ≤ degree) (δ : ℝ≥0) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (v : (Σ d, O d) → ℝ) (hv : partitionedIdealRadius α degree + 1 < ‖v‖) :
    activeAveragedProfileIdeal (G := G) (B := B) Z h P sets δ v = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [unitCoefficientSource_abs_le (ActiveProfileCoefficientIndex G B h P)] with r hr
  exact partitionedRegularizedIdeal_zero_outside h P sets hdegree δ hδ hδ1
    (profileNoiseWithActive (Z := Z) h P (fun _ => 0) r)
    (profileNoiseWithActive_abs_le h P (fun _ => 0) r (fun _ => by simp) hr) v hv

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff NNReal

noncomputable def activeProfileSample {W D G Z α : Type*}
    [Fintype D] [Fintype G] [Fintype α] [DecidableEq α]
    {B : D → Type*} [∀ d, Fintype (B d)] (h : D → ℕ)
    (P : D → Prop) [DecidablePred P] (extra : G → Option α → Z)
    {O : {d // ¬P d} → Type*} (sets : ∀ d, O d → Finset α) (R : D → ℝ) (s : ℝ)
    (z : W → PartitionedProfileNoiseIndex G Z α B h P → ℝ)
    (p : (W × (ActiveProfileCoefficientIndex G B h P → ℝ)) ×
      (PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ)) :
    W × ((Σ d, O d) → ℝ) :=
  (p.1.1, partitionedAllocatedProfileJet h P extra sets R s
    (profileNoiseWithActive h P (z p.1.1) p.1.2) p.2)

theorem exists_active_averaged_profile_comparison
    {W D G Z α : Type*} [MeasurableSpace W]
    [Fintype D] [Fintype G] [Fintype Z] [Fintype α] [DecidableEq α]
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
      ∀ z : W → PartitionedProfileNoiseIndex G Z α B h P → ℝ,
      (∀ j, Measurable (fun a => z a j)) →
      ∀ s : ℝ, |s| ≤ t → ∀ μ : Measure W, IsProbabilityMeasure μ →
      (∀ᵐ a ∂μ, ∀ j, |z a j| ≤ 1) →
      ∀ R : D → ℝ, ∀ f : W × ((Σ d : {d // ¬P d}, O d.val) → ℝ) → ℝ,
      Measurable f → (∀ p, ‖f p‖ ≤ 1) →
      |(∫ p, activeAveragedProfileIdeal (G := G) (B := B) Z h P sets δ p.2 *
          f (p.1, fun o => R o.1.val * p.2 o) ∂μ.prod volume) -
        ∫ p, f (activeProfileSample h P extra sets R s z p)
          ∂(μ.prod (unitCoefficientSource (ActiveProfileCoefficientIndex G B h P))).prod
            (jointBooleanSource (fun d : {d // ¬P d} => h d.val))| ≤ ε := by
  classical
  obtain ⟨δ, hδ, hδ1, hδeq, ht, ht1, _⟩ := exists_uniform_regularized_profile_comparison
    (Ω := W) (G := G) (Z := Z) (B := B) (O := O) (α := α)
    h hh ψ hψ hrange hzero hone A T hLip hTransition hdegree hε
  refine ⟨δ, hδ, hδ1, hδeq, ht, ht1, ?_⟩
  intro P instP extra sets hsets hcard block hblock z hz s hs μ hμ hbox R f hf hfb
  let : IsProbabilityMeasure μ := hμ
  obtain ⟨δ', _, _, hδ'eq, _, _, hcomp⟩ := exists_uniform_regularized_profile_comparison
    (Ω := W × (ActiveProfileCoefficientIndex G B h P → ℝ))
    (G := G) (Z := Z) (B := B) (O := O) (α := α)
    h hh ψ hψ hrange hzero hone A T hLip hTransition hdegree hε
  have hsame : δ' = δ := NNReal.coe_injective (hδ'eq.trans hδeq.symm)
  subst δ'
  let ζ := fun p : W × (ActiveProfileCoefficientIndex G B h P → ℝ) =>
    profileNoiseWithActive h P (z p.1) p.2
  have hζ (j : PartitionedProfileNoiseIndex G Z α B h P) : Measurable (fun p => ζ p j) :=
    profileNoiseWithActive_measurable h P
      (fun p : W × (ActiveProfileCoefficientIndex G B h P → ℝ) => z p.1) Prod.snd
      (fun i => (hz i).comp measurable_fst)
      (fun i => (measurable_pi_apply i).comp measurable_snd) j
  have hζbox : ∀ᵐ p ∂μ.prod (unitCoefficientSource (ActiveProfileCoefficientIndex G B h P)),
      ∀ j, |ζ p j| ≤ 1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hbox,
      Measure.quasiMeasurePreserving_snd.ae
        (unitCoefficientSource_abs_le (ActiveProfileCoefficientIndex G B h P))] with p hp hr
    exact profileNoiseWithActive_abs_le h P (z p.1) p.2 hp hr
  let f' := fun p : (W × (ActiveProfileCoefficientIndex G B h P → ℝ)) ×
      ((Σ d : {d // ¬P d}, O d.val) → ℝ) => f (p.1.1, p.2)
  have hf' : Measurable f' := hf.comp (measurable_fst.fst.prodMk measurable_snd)
  have he := hcomp P extra sets hsets hcard block hblock ζ hζ s hs
    (μ.prod (unitCoefficientSource (ActiveProfileCoefficientIndex G B h P))) inferInstance
    hζbox R f' hf' (fun p => hfb (p.1.1, p.2))
  simp only [ζ, partitionedRegularizedIdeal_withActive_eq] at he
  let Φ := fun p : W × ((Σ d : {d // ¬P d}, O d.val) → ℝ) =>
    f (p.1, fun o => R o.1.val * p.2 o)
  have hΦ : Measurable Φ := by
    apply hf.comp
    apply measurable_fst.prodMk
    apply Measurable.of_eval
    intro o
    exact measurable_const.mul ((measurable_pi_apply o).comp measurable_snd)
  have havg := retained_coefficient_density_average μ
    (unitCoefficientSource (ActiveProfileCoefficientIndex G B h P)) volume
    (activeProfileIdeal Z h P sets δ) (activeProfileIdeal_measurable Z h P sets δ)
    (fun r => partitionedRegularizedIdeal_probability h P sets δ hδ
      (profileNoiseWithActive (Z := Z) h P (fun _ => 0) r)) Φ hΦ
    (fun p => hfb (p.1, fun o => R o.1.val * p.2 o))
  change |(∫ p : (W × (ActiveProfileCoefficientIndex G B h P → ℝ)) ×
      ((Σ d : {d // ¬P d}, O d.val) → ℝ),
      activeProfileIdeal Z h P sets δ p.1.2 p.2 * Φ (p.1.1, p.2)
      ∂(μ.prod (unitCoefficientSource (ActiveProfileCoefficientIndex G B h P))).prod volume) -
      ∫ p, f (activeProfileSample h P extra sets R s z p)
        ∂(μ.prod (unitCoefficientSource (ActiveProfileCoefficientIndex G B h P))).prod
          (jointBooleanSource (fun d : {d // ¬P d} => h d.val))| ≤ ε at he
  rw [havg] at he
  exact he

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.PhysicalSpatialScales
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

def physicalCubeOptionEquiv (K : Type*) : (Unit ⊕ K) ≃ Option K where
  toFun := Sum.elim (fun _ => none) some
  invFun := Option.elim' (.inl ()) Sum.inr
  left_inv x := by cases x with | inl x => cases x; rfl | inr x => rfl
  right_inv x := by cases x <;> rfl

def physicalCubePivotIndex {α K : Type*} (s : α ↪ K) : (Unit ⊕ α) ↪ Option K where
  toFun := Sum.elim (fun _ => none) (fun i => some (s i))
  inj' := by
    intro i j h
    cases i with
    | inl i => cases j with
      | inl j => cases i; cases j; rfl
      | inr j => cases h
    | inr i => cases j with
      | inl j => cases h
      | inr j => exact congrArg Sum.inr (s.injective (Option.some.inj h))

theorem physicalCubePivotIndex_inl {α K : Type*} (s : α ↪ K) (i : Unit) :
    physicalCubePivotIndex s (.inl i) = none := rfl

theorem physicalCubePivotIndex_inr {α K : Type*} (s : α ↪ K) (i : α) :
    physicalCubePivotIndex s (.inr i) = some (s i) := rfl

theorem physicalCubeCoefficient_reindex {α K : Type*}
    (root : K → ℤ) (D : Matrix α K ℤ) :
    (physicalCubeCoefficient root D).submatrix id (physicalCubeOptionEquiv K) =
      rootDifferenceMatrix root D := by
  ext i j
  cases i <;> cases j <;> rfl

theorem physicalCubeCoefficient_pivot {α K : Type*}
    (root : K → ℤ) (D : Matrix α K ℤ) (s : α ↪ K) :
    (physicalCubeCoefficient root D).submatrix id (physicalCubePivotIndex s) =
      selectedSpatialPivot root D s := by
  ext i j
  cases i <;> cases j <;> rfl

noncomputable def physicalSpatialInputScale (K : Type*) (A R : ℝ) : Option K → ℝ :=
  Option.elim' A (fun _ => R)

noncomputable def physicalSpatialOutputScale (α : Type*) (A R L : ℝ) : (Unit ⊕ α) → ℝ :=
  Sum.elim (fun _ => A) (fun _ => L * R)

theorem physicalSpatialInputScale_pos (K : Type*) {A R : ℝ} (hA : 0 < A) (hR : 0 < R) :
    ∀ k, 0 < physicalSpatialInputScale K A R k := by
  intro k
  cases k
  · exact hA
  · exact hR

theorem physicalSpatialOutputScale_pos (α : Type*) {A R L : ℝ}
    (hA : 0 < A) (hR : 0 < R) (hL : 0 < L) :
    ∀ i, 0 < physicalSpatialOutputScale α A R L i := by
  intro i
  cases i
  · exact hA
  · exact mul_pos hL hR

theorem physicalCube_normalized_columns {α K : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] [DecidableEq K]
    (root : K → ℤ) (D : Matrix α K ℤ) {A R L : ℝ}
    (hA : A ≠ 0) (hR : R ≠ 0) (hL : L ≠ 0) :
    normalizedIntegerColumns (physicalCubeCoefficient root D)
        (physicalSpatialInputScale K A R) (physicalSpatialOutputScale α A R L) =
      fun i k => match i, k with
      | .inl _, none => 1
      | .inl _, some k => (root k : ℝ) * R / A
      | .inr _, none => 0
      | .inr i, some k => (D i k : ℝ) / L := by
  ext i k
  rw [normalizedIntegerColumns_entry_div]
  cases i <;> cases k <;>
    simp [physicalCubeCoefficient, physicalSpatialInputScale, physicalSpatialOutputScale, hA]
  field_simp

theorem physicalCube_normalized_pivot {α K : Type*}
    [Fintype α] [DecidableEq α]
    (root : K → ℤ) (D : Matrix α K ℤ) (s : α ↪ K) {A R L : ℝ}
    (hA : A ≠ 0) (hR : R ≠ 0) (hL : L ≠ 0) :
    normalizedIntegerPivot ((physicalCubeCoefficient root D).submatrix id (physicalCubePivotIndex s))
        (fun i => physicalSpatialInputScale K A R (physicalCubePivotIndex s i))
        (physicalSpatialOutputScale α A R L) =
      rootDifferenceMatrix (fun i => (root (s i) : ℝ) * R / A)
        (Matrix.of (fun i j => (D i (s j) : ℝ) / L)) := by
  ext i j
  rw [normalizedIntegerPivot_entry]
  cases i <;> cases j <;>
    simp [physicalCubePivotIndex_inl, physicalCubePivotIndex_inr,
      physicalCubeCoefficient, physicalSpatialInputScale,
      physicalSpatialOutputScale, rootDifferenceMatrix, Matrix.fromBlocks, hA]
  field_simp

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

theorem physicalCube_coefficient_bound {α K : Type*}
    (root : K → ℤ) (D : Matrix α K ℤ) {C : ℝ} (hC : 1 ≤ C)
    (hr : ∀ k, |(root k : ℝ)| ≤ C) (hD : ∀ i k, |(D i k : ℝ)| ≤ C) :
    ∀ i k, |(physicalCubeCoefficient root D i k : ℝ)| ≤ C := by
  rintro (i | i) (k | k)
  · simpa [physicalCubeCoefficient] using hC
  · exact hr k
  · simpa [physicalCubeCoefficient] using (zero_le_one.trans hC)
  · exact hD i k

theorem physicalCube_normalized_entry_bound {α K : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] [DecidableEq K]
    (root : K → ℤ) (D : Matrix α K ℤ) {A R L : ℝ}
    (hA : 0 < A) (hR : 0 < R) (hL : 0 < L)
    (hr : ∀ k, |(root k : ℝ)| * R ≤ A) (hD : ∀ i k, |(D i k : ℝ)| ≤ L) :
    ∀ i k, |normalizedIntegerColumns (physicalCubeCoefficient root D)
      (physicalSpatialInputScale K A R) (physicalSpatialOutputScale α A R L) i k| ≤ 1 := by
  rw [physicalCube_normalized_columns root D hA.ne' hR.ne' hL.ne']
  rintro (i | i) (k | k)
  · norm_num
  · dsimp
    rw [abs_div, abs_mul, abs_of_pos hA, abs_of_pos hR]
    exact (div_le_one hA).mpr (hr k)
  · norm_num
  · dsimp
    rw [abs_div, abs_of_pos hL]
    exact (div_le_one hL).mpr (hD i k)

theorem physicalCube_pivot_control {α K : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] [DecidableEq K]
    (root : K → ℤ) (D : Matrix α K ℤ) (s : α ↪ K) {A R L κ : ℝ}
    (hA : 0 < A) (hR : 0 < R) (hL : 0 < L) (hκ : 0 < κ)
    (hr : ∀ k, |(root k : ℝ)| * R ≤ A) (hD : ∀ i k, |(D i k : ℝ)| ≤ L)
    (hminor : κ ≤ |(Matrix.of (fun i j => (D i (s j) : ℝ) / L)).det|) :
    ((physicalCubeCoefficient root D).submatrix id (physicalCubePivotIndex s)).det ≠ 0 ∧
      ‖(matrixSupCLM (normalizedIntegerPivot
        ((physicalCubeCoefficient root D).submatrix id (physicalCubePivotIndex s))
        (fun i => physicalSpatialInputScale K A R (physicalCubePivotIndex s i))
        (physicalSpatialOutputScale α A R L))).inverse‖ ≤
        (Fintype.card (Unit ⊕ α) : ℝ) * (Fintype.card (Unit ⊕ α)).factorial / κ := by
  let M := (physicalCubeCoefficient root D).submatrix id (physicalCubePivotIndex s)
  let S := fun i => physicalSpatialInputScale K A R (physicalCubePivotIndex s i)
  let P := physicalSpatialOutputScale α A R L
  have hS : ∀ i, 0 < S i := fun i => physicalSpatialInputScale_pos K hA hR _
  have hP : ∀ i, 0 < P i := physicalSpatialOutputScale_pos α hA hR hL
  have he : normalizedIntegerPivot M S P =
      rootDifferenceMatrix (fun i => (root (s i) : ℝ) * R / A)
        (Matrix.of (fun i j => (D i (s j) : ℝ) / L)) :=
    physicalCube_normalized_pivot root D s hA.ne' hR.ne' hL.ne'
  have hd : κ ≤ |(normalizedIntegerPivot M S P).det| := by
    rw [he, rootDifferenceMatrix_det (fun i => (root (s i) : ℝ) * R / A)
      (Matrix.of (fun i j => (D i (s j) : ℝ) / L))]
    exact hminor
  have hb : ∀ i j, |normalizedIntegerPivot M S P i j| ≤ 1 := by
    intro i j
    have h := physicalCube_normalized_entry_bound root D hA hR hL hr hD i (physicalCubePivotIndex s j)
    simpa only [M, S, P, normalizedIntegerPivot_entry, normalizedIntegerColumns_entry_div,
      Matrix.submatrix_apply, id_eq] using h
  have hn : M.det ≠ 0 := by
    intro hz
    have hdet := normalizedIntegerPivot_abs_det M S P hS hP
    rw [hz, Int.natAbs_zero, Nat.cast_zero, zero_mul, zero_div] at hdet
    rw [hdet] at hd
    exact (not_le_of_gt hκ) hd
  refine ⟨hn, ?_⟩
  have h := (matrixSupCLM_inverse_norm_le (normalizedIntegerPivot M S P) zero_le_one hb hκ hd).2
  simpa only [one_pow, mul_one, mul_div_assoc] using h

theorem physicalCubeCoefficient_range {α K : Type*} [Fintype K]
    (root : K → ℤ) (D : Matrix α K ℤ) :
    (physicalCubeCoefficient root D).mulVecLin.range = (rootDifferenceMatrix root D).mulVecLin.range := by
  rw [← integerColumnEquiv_range (physicalCubeCoefficient root D) (physicalCubeOptionEquiv K),
    physicalCubeCoefficient_reindex]

theorem physicalCubeCoefficient_index {α K : Type*} [Fintype α] [Fintype K]
    (root : K → ℤ) (D : Matrix α K ℤ) {B : ℕ}
    (hperiod : HasBoundedScalarPeriod D.mulVecLin.range B) :
    (physicalCubeCoefficient root D).mulVecLin.range.toAddSubgroup.index ≤ B ^ (Fintype.card α + 1) := by
  rw [physicalCubeCoefficient_range]
  exact rootDifferenceMatrix_index_le root D hperiod

theorem physicalCube_remaining_norm {α K : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] [DecidableEq K]
    (root : K → ℤ) (D : Matrix α K ℤ) (s : α ↪ K) {A R L : ℝ}
    (hA : 0 < A) (hR : 0 < R) (hL : 0 < L)
    (hr : ∀ k, |(root k : ℝ)| * R ≤ A) (hD : ∀ i k, |(D i k : ℝ)| ≤ L) :
    ‖matrixSupCLM (normalizedIntegerColumns
      (remainingMatrixColumns (physicalCubeCoefficient root D) (physicalCubePivotIndex s))
      (fun j => physicalSpatialInputScale K A R j.val) (physicalSpatialOutputScale α A R L))‖ ≤
      Fintype.card (UnselectedColumn (physicalCubePivotIndex s)) := by
  simpa only [mul_one] using normalized_remainingMatrixColumns_norm
    (physicalCubeCoefficient root D) (physicalCubePivotIndex s)
    (physicalSpatialInputScale K A R) (physicalSpatialOutputScale α A R L) zero_le_one
    (physicalCube_normalized_entry_bound root D hA hR hL hr hD)

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory
open scoped BigOperators NNReal

noncomputable def physicalSpatialInverseBound (α : Type*) [Fintype α] (κ : ℝ) : ℝ :=
  (Fintype.card (Unit ⊕ α) : ℝ) * (Fintype.card (Unit ⊕ α)).factorial / κ

noncomputable def physicalSpatialMeshCost {α K : Type*} [Fintype α] [Fintype K]
    (s : α ↪ K) (C r : ℝ) (lip : ℝ≥0) : ℝ :=
  2 * (1 + (2 * r + 2) ^ (Fintype.card (Unit ⊕ α) +
    Fintype.card (UnselectedColumn (physicalCubePivotIndex s))) * lip) *
      ((Fintype.card (Unit ⊕ α)).factorial * C ^ Fintype.card (Unit ⊕ α))

noncomputable def physicalSpatialErrorConstant {α K : Type*} [Fintype α] [Fintype K]
    (s : α ↪ K) (B : ℕ) (κ C r cap : ℝ) (lip : ℝ≥0) : ℝ :=
  normalizedFiberErrorConstant (Fintype.card (Unit ⊕ α))
    (Fintype.card (UnselectedColumn (physicalCubePivotIndex s)))
    ((B : ℝ) ^ (Fintype.card α + 1)) (physicalSpatialInverseBound α κ)
    (Fintype.card (UnselectedColumn (physicalCubePivotIndex s))) r cap lip *
      ((Fintype.card (Unit ⊕ α)).factorial * C ^ Fintype.card (Unit ⊕ α))

theorem physicalCube_full_comparison {α K : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] [DecidableEq K]
    (root : K → ℤ) (D : Matrix α K ℤ) (s : α ↪ K) {A R L κ ρ C : ℝ} {B : ℕ}
    (hA : 0 < A) (hR : 0 < R) (hL : 0 < L) (hκ : 0 < κ) (hρ : 0 < ρ)
    (hC : 1 ≤ C) (hρA : ρ ≤ A) (hρR : ρ ≤ R)
    (hr : ∀ k, |(root k : ℝ)| * R ≤ A) (hD : ∀ i k, |(D i k : ℝ)| ≤ L)
    (hrC : ∀ k, |(root k : ℝ)| ≤ C) (hDC : ∀ i k, |(D i k : ℝ)| ≤ C)
    (hminor : κ ≤ |(Matrix.of (fun i j => (D i (s j) : ℝ) / L)).det|)
    (hperiod : HasBoundedScalarPeriod D.mulVecLin.range B)
    (f : (Option K → ℝ) → ℝ) (hf0 : ∀ x, 0 ≤ f x) {lip : ℝ≥0} (hf : LipschitzWith lip f)
    {r cap : ℝ} (hr0 : 0 ≤ r) (hcap : 0 ≤ cap)
    (hsupport : ∀ x, r < ‖x‖ → f x = 0) (hmass : (∫ x, f x) = 1)
    (hbound : ∀ x, ‖f x‖ ≤ cap) (hmesh : physicalSpatialMeshCost s C r lip ≤ ρ) :
    let hp := (physicalCube_pivot_control root D s hA hR hL hκ hr hD hminor).1
    ∃ hZ : 0 < coefficientWeightSum f (physicalSpatialInputScale K A R), ∀ v,
      |(∏ i, physicalSpatialOutputScale α A R L i) *
          (coefficientImagePMF (physicalCubeCoefficient root D) f hf0
            (physicalSpatialInputScale K A R) (physicalSpatialInputScale_pos K hA hR) hsupport hZ v).toReal -
        coefficientImageMask (physicalCubeCoefficient root D) (physicalSpatialOutputScale α A R L)
          (selectedCoefficientDensity (physicalCubeCoefficient root D) (physicalCubePivotIndex s) hp
            (physicalSpatialInputScale K A R) (physicalSpatialOutputScale α A R L)
            (physicalSpatialInputScale_pos K hA hR) (physicalSpatialOutputScale_pos α hA hR hL) f) v| ≤
        physicalSpatialErrorConstant s B κ C r cap lip / ρ := by
  let M := physicalCubeCoefficient root D
  let sel := physicalCubePivotIndex s
  let S := physicalSpatialInputScale K A R
  let P := physicalSpatialOutputScale α A R L
  have hctrl := physicalCube_pivot_control root D s hA hR hL hκ hr hD hminor
  have hc : ∀ i j, |(M i (sel j) : ℝ)| ≤ C * (1 : ℝ) ^ 0 := by
    intro i j
    simpa only [pow_zero, mul_one] using physicalCube_coefficient_bound root D hC hrC hDC i (sel j)
  have hdet : (((M.submatrix id sel).det.natAbs : ℝ)) ≤
      (Fintype.card (Unit ⊕ α)).factorial * C ^ Fintype.card (Unit ⊕ α) := by
    simpa only [one_pow, mul_one] using integerPivot_polynomial_period_bound (M.submatrix id sel) 0 hc
  have hm := enormousCoefficient_mesh_conditions (j := Fintype.card (Unit ⊕ α)) (h := 0)
    (D := (Fintype.card (Unit ⊕ α)).factorial * C ^ Fintype.card (Unit ⊕ α))
    (Z := (2 * r + 2) ^ (Fintype.card (Unit ⊕ α) + Fintype.card (UnselectedColumn sel)) * lip)
    (L := 1) (H := ρ) (by positivity) (by positivity) (by norm_num) hρ
    (by simpa only [physicalSpatialMeshCost, one_pow, mul_one] using hmesh)
  simp only [one_pow, mul_one, div_one] at hm
  have hsmall : (2 * r + 2) ^ (Fintype.card (Unit ⊕ α) + Fintype.card (UnselectedColumn sel)) * lip *
      (((M.submatrix id sel).det.natAbs : ℝ) / ρ) ≤ 1 / 2 := by
    apply le_trans _ hm.2
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdet hρ.le) (by positivity)
  have hindex : (M.mulVecLin.range.toAddSubgroup.index : ℝ) ≤ (B : ℝ) ^ (Fintype.card α + 1) := by
    exact_mod_cast physicalCubeCoefficient_index root D hperiod
  have hscale : ∀ k, ρ ≤ S k := by
    intro k
    cases k
    · exact hρA
    · exact hρR
  have he := coefficientImage_polynomial_error M sel hctrl.1 S P
    (physicalSpatialInputScale_pos K hA hR) (physicalSpatialOutputScale_pos α hA hR hL)
    f hf0 hf 0 hr0 hρ hcap hscale (hdet.trans hm.1) hc hsupport hmass hsmall hbound hindex hctrl.2
    (physicalCube_remaining_norm root D s hA hR hL hr hD)
  simpa only [physicalSpatialErrorConstant, physicalSpatialInverseBound, one_pow, mul_one] using he

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

noncomputable def physicalSpatialCommonBudget (j d n : ℕ) (b : ℝ) : ℝ :=
  (j : ℝ) * b + (j : ℝ) ^ 2 + j + b + d + affineProfileLogBound n 0 + 2

theorem physicalSpatialCommonBudget_bounds (j d n : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    b ≤ physicalSpatialCommonBudget j d n b ∧
    (j : ℝ) * b ≤ physicalSpatialCommonBudget j d n b ∧
    (j : ℝ) ^ 2 + j + b ≤ physicalSpatialCommonBudget j d n b ∧
    (d : ℝ) ≤ physicalSpatialCommonBudget j d n b ∧
    affineProfileLogBound n 0 ≤ physicalSpatialCommonBudget j d n b ∧
    2 ≤ physicalSpatialCommonBudget j d n b := by
  have hj := Nat.cast_nonneg (α := ℝ) j
  have hd := Nat.cast_nonneg (α := ℝ) d
  have hf := affineProfileLogBound_nonneg n (by norm_num : (0 : ℝ) ≤ 0)
  have hm := mul_nonneg hj hb
  have hs := sq_nonneg (j : ℝ)
  unfold physicalSpatialCommonBudget
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

noncomputable def physicalSpatialLogAllowance {α K : Type*} [Fintype α] [Fintype K]
    (s : α ↪ K) (b : ℝ) : ℝ :=
  let j := Fintype.card (Unit ⊕ α)
  let d := Fintype.card (UnselectedColumn (physicalCubePivotIndex s))
  coefficientLogAllowance j d (physicalSpatialCommonBudget j d (Fintype.card (Option K)) b)

theorem physicalSpatialLogAllowance_nonneg {α K : Type*} [Fintype α] [Fintype K]
    (s : α ↪ K) {b : ℝ} (hb : 0 ≤ b) : 0 ≤ physicalSpatialLogAllowance s b := by
  have hc := hb.trans (physicalSpatialCommonBudget_bounds (Fintype.card (Unit ⊕ α))
    (Fintype.card (UnselectedColumn (physicalCubePivotIndex s))) (Fintype.card (Option K)) hb).1
  unfold physicalSpatialLogAllowance coefficientLogAllowance
  positivity

theorem physicalSpatialInverseBound_le_exp (α : Type*) [Fintype α] {κ b : ℝ}
    (hκ : 0 < κ) (hi : κ⁻¹ ≤ Real.exp b) :
    physicalSpatialInverseBound α κ ≤
      Real.exp ((Fintype.card (Unit ⊕ α) : ℝ) ^ 2 + Fintype.card (Unit ⊕ α) + b) := by
  let j := Fintype.card (Unit ⊕ α)
  have hj : (j : ℝ) ≤ Real.exp (j : ℝ) := by linarith [Real.add_one_le_exp (j : ℝ)]
  change (j : ℝ) * j.factorial / κ ≤ _
  calc
    _ ≤ Real.exp (j : ℝ) * Real.exp ((j : ℝ) ^ 2) * Real.exp b := by
      rw [div_eq_mul_inv]
      gcongr
      exact factorial_le_exp_sq j
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

theorem physicalSpatial_constants_le_exp {α K : Type*} [Fintype α] [Fintype K]
    (s : α ↪ K) {M : ℕ} {κ C b : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) (hC0 : 0 ≤ C)
    (hM : (M : ℝ) ≤ Real.exp b) (hi : κ⁻¹ ≤ Real.exp b) (hC : C ≤ Real.exp b) :
    physicalSpatialMeshCost s C 2 (affineProductProfileLip (Option K) 1) ≤
        Real.exp (physicalSpatialLogAllowance s b) ∧
    physicalSpatialErrorConstant s M κ C 2 1 (affineProductProfileLip (Option K) 1) ≤
        Real.exp (physicalSpatialLogAllowance s b) := by
  let j := Fintype.card (Unit ⊕ α)
  let d := Fintype.card (UnselectedColumn (physicalCubePivotIndex s))
  let B := physicalSpatialCommonBudget j d (Fintype.card (Option K)) b
  have hs := physicalSpatialCommonBudget_bounds j d (Fintype.card (Option K)) hb
  have hB : 0 ≤ B := hb.trans hs.1
  have hC' : C ≤ Real.exp B := hC.trans (Real.exp_le_exp.mpr hs.1)
  have hM' : (M : ℝ) ^ (Fintype.card α + 1) ≤ Real.exp B := by
    have hj : Fintype.card α + 1 = j := by simp [j, Nat.add_comm]
    calc
      _ ≤ (Real.exp b) ^ (Fintype.card α + 1) := by gcongr
      _ = Real.exp ((j : ℝ) * b) := by rw [← Real.exp_nat_mul, hj]
      _ ≤ _ := Real.exp_le_exp.mpr hs.2.1
  have hU : physicalSpatialInverseBound α κ ≤ Real.exp B :=
    (physicalSpatialInverseBound_le_exp α hκ hi).trans (Real.exp_le_exp.mpr hs.2.2.1)
  have hd : (d : ℝ) ≤ Real.exp B := by
    have : (d : ℝ) ≤ Real.exp (d : ℝ) := by linarith [Real.add_one_le_exp (d : ℝ)]
    exact this.trans (Real.exp_le_exp.mpr hs.2.2.2.1)
  have hR : (2 : ℝ) ≤ Real.exp B := by
    have : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    exact this.trans (Real.exp_le_exp.mpr hs.2.2.2.2.2)
  have hH : (1 : ℝ) ≤ Real.exp B := Real.one_le_exp hB
  have hK : (affineProductProfileLip (Option K) 1 : ℝ) ≤ Real.exp B :=
    (affineProductProfileLip_le_exp (Option K) (δ := 1) (t := 0) (by norm_num)).trans
      (Real.exp_le_exp.mpr hs.2.2.2.2.1)
  constructor
  · exact coefficientMeshConstant_le_exp j d _ hB (by norm_num) hC0 hR hC' hK
  · exact coefficientComparisonConstant_le_exp j d _ hB (by positivity)
      (by unfold physicalSpatialInverseBound; positivity) (by positivity)
      (by norm_num) (by norm_num) hC0 hM' hU hd hR hH hK hC'

theorem physicalSpatial_tolerance_numerics {b E W q τ N ε : ℝ}
    (hb : 0 ≤ b) (hE : 0 ≤ E) (hW : 0 ≤ W) (hq : 0 ≤ q)
    (hτ : 0 < τ)
    (hWexp : W ≤ Real.exp b) (hqexp : q ≤ Real.exp b)
    (hτexp : τ⁻¹ ≤ Real.exp b) (hεexp : ε⁻¹ ≤ Real.exp b)
    (hN : Real.exp (E + 4 * b + 12) ≤ N) :
    let ρ := Real.exp (E + b + 2)
    1 ≤ ρ ∧ Real.exp E * (1 + ε⁻¹) ≤ ρ ∧ 8 * (1 + W) * q * ρ ≤ τ * N := by
  have hplus (a : ℝ) (ha : a ≤ Real.exp b) : 1 + a ≤ Real.exp (b + 2) := by
    have htwo : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    calc
      _ ≤ Real.exp b * 2 := by linarith [Real.one_le_exp hb]
      _ ≤ Real.exp b * Real.exp 2 := mul_le_mul_of_nonneg_left htwo (Real.exp_nonneg b)
      _ = _ := (Real.exp_add _ _).symm
  dsimp only
  refine ⟨Real.one_le_exp (by linarith), ?_, ?_⟩
  · calc
      _ ≤ Real.exp E * Real.exp (b + 2) :=
        mul_le_mul_of_nonneg_left (hplus ε⁻¹ hεexp) (Real.exp_nonneg E)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  · have hside : 8 * (1 + W) * q * Real.exp (E + b + 2) * τ⁻¹ ≤ N := by
      calc
        _ ≤ Real.exp 8 * Real.exp (b + 2) * Real.exp b * Real.exp (E + b + 2) * Real.exp b := by
          gcongr
          · linarith [Real.add_one_le_exp (8 : ℝ)]
          · exact hplus W hWexp
        _ = Real.exp (E + 4 * b + 12) := by
          simp only [← Real.exp_add]
          congr 1
          ring
        _ ≤ N := hN
    have hdiv : (8 * (1 + W) * q * Real.exp (E + b + 2)) / τ ≤ N := by
      simpa only [div_eq_mul_inv] using hside
    simpa only [mul_comm N τ] using (div_le_iff₀ hτ).mp hdiv

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators

noncomputable def trimmedSpatialRootScale {X : Type*} (τ : ℝ) (N modulus : X → ℕ) (x : X) : ℝ :=
  τ * (N x : ℝ) / 8 / modulus x

noncomputable def trimmedSpatialSlopeScale {X : Type*} (B τ : ℝ) (N modulus : X → ℕ) (x : X) : ℝ :=
  τ * (N x : ℝ) / (8 * (1 + B)) / modulus x

theorem trimmedSpatial_residue_scale {K X : Type*} (B τ : ℝ) (N modulus : X → ℕ) (x : X) :
    (fun k => residueProfileWidth modulus (trimmedSpatialWidths (K := K) B τ N) (k, x)) =
      physicalSpatialInputScale K (trimmedSpatialRootScale τ N modulus x)
        (trimmedSpatialSlopeScale B τ N modulus x) := by
  funext k
  cases k <;> simp only [residueProfileWidth, trimmedSpatialWidths, centeredSpatialWidths,
    physicalSpatialInputScale, Option.elim', trimmedSpatialRootScale, trimmedSpatialSlopeScale, one_mul] <;> ring

theorem trimmedSpatial_scales_pos {X : Type*} {B τ : ℝ} (hB : 0 ≤ B) (hτ : 0 < τ)
    (N modulus : X → ℕ) (x : X) (hN : 0 < N x) (hq : 0 < modulus x) :
    0 < trimmedSpatialRootScale τ N modulus x ∧ 0 < trimmedSpatialSlopeScale B τ N modulus x := by
  have hn : (0 : ℝ) < N x := by exact_mod_cast hN
  have hq' : (0 : ℝ) < modulus x := by exact_mod_cast hq
  unfold trimmedSpatialRootScale trimmedSpatialSlopeScale
  constructor <;> positivity

theorem trimmedSpatial_scale_ratio {X : Type*} {B τ : ℝ} (hB : 0 ≤ B)
    (N modulus : X → ℕ) (x : X) :
    trimmedSpatialRootScale τ N modulus x =
      (1 + B) * trimmedSpatialSlopeScale B τ N modulus x := by
  have hb : 1 + B ≠ 0 := ne_of_gt (by linarith)
  unfold trimmedSpatialRootScale trimmedSpatialSlopeScale
  field_simp

theorem trimmedSpatial_root_control {K X : Type*} [Fintype K] {B τ : ℝ}
    (hB : 0 ≤ B) (hτ : 0 < τ) (N modulus : X → ℕ) (x : X)
    (hN : 0 < N x) (hq : 0 < modulus x) (root : K → ℤ)
    (hroot : (∑ k, |(root k : ℝ)|) ≤ B) (k : K) :
    |(root k : ℝ)| * trimmedSpatialSlopeScale B τ N modulus x ≤ trimmedSpatialRootScale τ N modulus x := by
  have hr : |(root k : ℝ)| ≤ B :=
    (Finset.single_le_sum (fun j _ => abs_nonneg (root j : ℝ)) (Finset.mem_univ k)).trans hroot
  rw [trimmedSpatial_scale_ratio hB]
  exact mul_le_mul_of_nonneg_right (by linarith) (trimmedSpatial_scales_pos hB hτ N modulus x hN hq).2.le

theorem trimmedSpatial_scale_lower {X : Type*} {B τ ρ : ℝ}
    (hB : 0 ≤ B) (hρ : 0 ≤ ρ) (N modulus : X → ℕ) (x : X) (hq : 0 < modulus x)
    (hlarge : 8 * (1 + B) * (modulus x : ℝ) * ρ ≤ τ * (N x : ℝ)) :
    ρ ≤ trimmedSpatialRootScale τ N modulus x ∧ ρ ≤ trimmedSpatialSlopeScale B τ N modulus x := by
  have hq' : (0 : ℝ) < modulus x := by exact_mod_cast hq
  have hb : (0 : ℝ) < 8 * (1 + B) := by positivity
  have hs : ρ ≤ trimmedSpatialSlopeScale B τ N modulus x := by
    unfold trimmedSpatialSlopeScale
    apply (le_div_iff₀ hq').mpr
    apply (le_div_iff₀ hb).mpr
    nlinarith [hlarge]
  refine ⟨?_, hs⟩
  unfold trimmedSpatialRootScale
  apply (le_div_iff₀ hq').mpr
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr
  nlinarith [mul_nonneg hB (mul_nonneg hq'.le hρ)]

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RowRestrictedDeckSiteMask
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical Matrix

noncomputable def coefficientDeckPeriodCap {m : ℕ} (O B : Fin m → Type*)
    [∀ j, Fintype (O j)] [∀ j, Fintype (B j)] (period : ℕ) : ℝ :=
  ∏ j, ∏ _i : B j, (period : ℝ) ^ Fintype.card (O j)

theorem coefficientDeckPeriodCap_nonneg {m : ℕ} (O B : Fin m → Type*)
    [∀ j, Fintype (O j)] [∀ j, Fintype (B j)] (period : ℕ) :
    0 ≤ coefficientDeckPeriodCap O B period := by
  unfold coefficientDeckPeriodCap
  positivity

theorem coefficientDeckJetDensity_product {α K : Type*} [DecidableEq α] [Fintype K]
    {m : ℕ} {O B : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, Fintype (B j)]
    (root : K → ℤ) (D : Matrix α K ℤ) (rows : ∀ j, O j → Finset α)
    (d : ℕ) [NeZero d] (r : ∀ j, O j → B j → ZMod d) :
    coefficientDeckJetDensity root D rows d r =
      ∏ j, ∏ i : B j, (d : ℝ) ^ Fintype.card (O j) *
        (((PMF.uniformOnFinite (BoundedCoefficientExponent K (j.val + 1) → ZMod d)).map
          (fun z => integerResidueMatrix
            (boundedCoefficientJetMatrix root D (j.val + 1) (rows j)) d *ᵥ z)) (fun t => r j t i)).toReal := by
  have he : (coefficientDeckJetMap (B := B) root D rows d :
      CoefficientDeckResidues (K := K) B d → (∀ j, O j → B j → ZMod d)) =
      (fun x j t i => (integerResidueMatrix
        (boundedCoefficientJetMatrix root D (j.val + 1) (rows j)) d *ᵥ
          (fun e => x j e i)) t) := by
    funext x j t i
    exact congrFun (coefficientDeckJetMap_coordinate root D rows d x j i) t
  have hc : (Fintype.card (∀ j, O j → B j → ZMod d) : ℝ) =
      ∏ j, ∏ _i : B j, (d : ℝ) ^ Fintype.card (O j) := by
    simp only [Fintype.card_pi, ZMod.card, Nat.cast_prod, Nat.cast_pow,
      Finset.prod_const, Finset.card_univ]
    apply Finset.prod_congr rfl
    intro j _
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  unfold coefficientDeckJetDensity
  rw [he, uniformPMF_transposed_images, hc]
  simp only [Finset.prod_mul_distrib]

theorem coefficientDeckJetDensity_period_bound {α K : Type*} [DecidableEq α] [Fintype K]
    {m : ℕ} {O B : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, Fintype (B j)]
    (root : K → ℤ) (D : Matrix α K ℤ) (rows : ∀ j, O j → Finset α)
    (d period : ℕ) [NeZero d] [NeZero period]
    (hperiod : ∀ j, integerScalarLattice (O j) (period : ℤ) ≤
      (boundedCoefficientJetMatrix root D (j.val + 1) (rows j)).mulVecLin.range)
    (r : ∀ j, O j → B j → ZMod d) :
    coefficientDeckJetDensity root D rows d r ≤ coefficientDeckPeriodCap O B period := by
  have h := uniformResidueMatrix_family_density_bound
    (I := O) (J := fun j => BoundedCoefficientExponent K (j.val + 1)) (B := B)
    (fun j => boundedCoefficientJetMatrix root D (j.val + 1) (rows j)) d period hperiod r
  exact (coefficientDeckJetDensity_product root D rows d r).trans_le h

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

variable {α K : Type*} [DecidableEq α] [Fintype K]
variable {m : ℕ} {O B : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, Fintype (B j)]
variable (root : K → ℤ) (D : Matrix α K ℤ) (rows : ∀ j, O j → Finset α)
variable (d period : ℕ) [NeZero d]

noncomputable def coefficientDeckSmallPeriodDensity
    (r : ∀ j, O j → B j → ZMod period) : ℝ :=
  ∏ j, ∏ i : B j, uniformResidueSmallPeriodDensity
    (boundedCoefficientJetMatrix root D (j.val + 1) (rows j)) d period (fun t => r j t i)

theorem coefficientDeckSmallPeriodDensity_apply [NeZero period]
    (hperiod : ∀ j, integerScalarLattice (O j) (period : ℤ) ≤
      (boundedCoefficientJetMatrix root D (j.val + 1) (rows j)).mulVecLin.range)
    (v : ∀ j, O j → B j → ℤ) :
    coefficientDeckSmallPeriodDensity root D rows d period (fun j t i => (v j t i : ZMod period)) =
      coefficientDeckJetDensity root D rows d (fun j t i => (v j t i : ZMod d)) := by
  rw [coefficientDeckJetDensity_product]
  unfold coefficientDeckSmallPeriodDensity
  apply Finset.prod_congr rfl
  intro j _
  apply Finset.prod_congr rfl
  intro i _
  exact uniformResidueSmallPeriodDensity_apply
    (boundedCoefficientJetMatrix root D (j.val + 1) (rows j)) d period (hperiod j) (fun t => v j t i)

theorem coefficientDeckSmallPeriodDensity_bounds [NeZero period]
    (hperiod : ∀ j, integerScalarLattice (O j) (period : ℤ) ≤
      (boundedCoefficientJetMatrix root D (j.val + 1) (rows j)).mulVecLin.range)
    (r : ∀ j, O j → B j → ZMod period) :
    0 ≤ coefficientDeckSmallPeriodDensity root D rows d period r ∧
      coefficientDeckSmallPeriodDensity root D rows d period r ≤ coefficientDeckPeriodCap O B period := by
  have hb (j : Fin m) (i : B j) := uniformResidueSmallPeriodDensity_bounds
    (boundedCoefficientJetMatrix root D (j.val + 1) (rows j)) d period (hperiod j) (fun t => r j t i)
  constructor
  · exact Finset.prod_nonneg (fun j _ => Finset.prod_nonneg (fun i _ => (hb j i).1))
  · exact Finset.prod_le_prod₀
      (fun j _ => Finset.prod_nonneg (fun i _ => (hb j i).1))
      (fun j _ => Finset.prod_le_prod₀ (fun i _ => (hb j i).1) (fun i _ => (hb j i).2))

theorem coefficientDeckJetDensity_eq_of_period [NeZero period]
    (hperiod : ∀ j, integerScalarLattice (O j) (period : ℤ) ≤
      (boundedCoefficientJetMatrix root D (j.val + 1) (rows j)).mulVecLin.range)
    (v w : ∀ j, O j → B j → ℤ)
    (hvw : ∀ j t i, (v j t i : ZMod period) = (w j t i : ZMod period)) :
    coefficientDeckJetDensity root D rows d (fun j t i => (v j t i : ZMod d)) =
      coefficientDeckJetDensity root D rows d (fun j t i => (w j t i : ZMod d)) := by
  rw [← coefficientDeckSmallPeriodDensity_apply root D rows d period hperiod v,
    ← coefficientDeckSmallPeriodDensity_apply root D rows d period hperiod w]
  congr 1
  funext j t i
  exact hvw j t i

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical Matrix

variable {α K : Type*} [Fintype α] [DecidableEq α] [Fintype K]
variable {m : ℕ} {O B : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, Fintype (B j)]
variable (root : K → ℤ) (D : Matrix α K ℤ) (rows : ∀ j, O j → Finset α)
variable (d period : ℕ) [NeZero d] [NeZero period]

noncomputable def coefficientDeckSiteMask
    (r : Finset α → ∀ j, B j → ZMod period) : ℝ :=
  coefficientDeckSmallPeriodDensity root D rows d period (fun j t i =>
    (integerResidueMatrix (booleanJetExtractionMatrix (rows j)) period *ᵥ (fun s => r s j i)) t)

theorem coefficientDeckSiteMask_apply
    (hperiod : ∀ j, integerScalarLattice (O j) (period : ℤ) ≤
      (boundedCoefficientJetMatrix root D (j.val + 1) (rows j)).mulVecLin.range)
    (v : Finset α → ∀ j, B j → ℤ) :
    coefficientDeckSiteMask root D rows d period (fun s j i => (v s j i : ZMod period)) =
      coefficientDeckJetDensity root D rows d
        (fun j t i => ((booleanCoefficient (fun s => v s j i) (rows j t) : ℤ) : ZMod d)) := by
  rw [← coefficientDeckSmallPeriodDensity_apply root D rows d period hperiod
    (fun j t i => booleanCoefficient (fun s => v s j i) (rows j t))]
  unfold coefficientDeckSiteMask
  congr 1
  funext j t i
  have h := congrFun (integerResidueMap_mulVec (booleanJetExtractionMatrix (rows j)) period
    (fun s => v s j i)) t
  simpa only [integerResidueMap, LinearMap.coe_mk, AddHom.coe_mk,
    booleanJetExtractionMatrix_mulVec] using h.symm

theorem coefficientDeckSiteMask_bounds
    (hperiod : ∀ j, integerScalarLattice (O j) (period : ℤ) ≤
      (boundedCoefficientJetMatrix root D (j.val + 1) (rows j)).mulVecLin.range)
    (r : Finset α → ∀ j, B j → ZMod period) :
    0 ≤ coefficientDeckSiteMask root D rows d period r ∧
      coefficientDeckSiteMask root D rows d period r ≤ coefficientDeckPeriodCap O B period :=
  coefficientDeckSmallPeriodDensity_bounds root D rows d period hperiod _

theorem coefficientDeckSiteMask_expansion
    (hperiod : ∀ j, integerScalarLattice (O j) (period : ℤ) ≤
      (boundedCoefficientJetMatrix root D (j.val + 1) (rows j)).mulVecLin.range)
    {T V : Type*} [Fintype T] (lift : Finset α → V → ∀ j, B j → ℤ)
    (c : T → ℂ) (f : T → Finset α → V → ℂ) (u : Finset α → V) :
    (coefficientDeckJetDensity root D rows d
        (fun j t i => ((booleanCoefficient (fun s => lift s (u s) j i) (rows j t) : ℤ) : ZMod d)) : ℂ) *
      (∑ k, c k * ∏ s, f k s (u s)) =
    ∑ r : Finset α → ∀ j, B j → ZMod period, ∑ k,
      ((coefficientDeckSiteMask root D rows d period r : ℂ) * c k) *
        ∏ s, maskedSiteFactor (fun s v j i => (lift s v j i : ZMod period)) r f k s (u s) := by
  rw [maskedSiteExpansion_identity, coefficientDeckSiteMask_apply root D rows d period hperiod]

theorem coefficientDeckSiteMask_coefficient_sum
    (hperiod : ∀ j, integerScalarLattice (O j) (period : ℤ) ≤
      (boundedCoefficientJetMatrix root D (j.val + 1) (rows j)).mulVecLin.range)
    {T : Type*} [Fintype T] (c : T → ℂ) {C : ℝ} (hc : (∑ k, ‖c k‖) ≤ C) :
    (∑ r : Finset α → ∀ j, B j → ZMod period, ∑ k,
      ‖(coefficientDeckSiteMask root D rows d period r : ℂ) * c k‖) ≤
      (Fintype.card (∀ j, B j → ZMod period) : ℝ) ^ Fintype.card (Finset α) *
        coefficientDeckPeriodCap O B period * C := by
  apply maskedSiteExpansion_coefficient_sum _ c (coefficientDeckPeriodCap_nonneg O B period) _ hc
  intro r
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (coefficientDeckSiteMask_bounds root D rows d period hperiod r).1]
  exact (coefficientDeckSiteMask_bounds root D rows d period hperiod r).2

theorem coefficientDeckSiteMask_reconstructed
    (hperiod : ∀ j : Fin m, integerScalarLattice (BoundedBooleanJet α (j.val + 1)) (period : ℤ) ≤
      (boundedCoefficientJetMatrix root D (j.val + 1)
        (Subtype.val : BoundedBooleanJet α (j.val + 1) → Finset α)).mulVecLin.range)
    (z : ∀ j : Fin m, BoundedBooleanJet α (j.val + 1) → B j → ZMod d) :
    coefficientDeckSiteMask root D
      (fun j : Fin m => (Subtype.val : BoundedBooleanJet α (j.val + 1) → Finset α)) d period
      (fun s j i => ((∑ t, boundedBooleanReconstructionMatrix α (j.val + 1) s t • z j t i).val :
        ZMod period)) = coefficientDeckJetDensity root D
          (fun j : Fin m => (Subtype.val : BoundedBooleanJet α (j.val + 1) → Finset α)) d z := by
  let v : Finset α → ∀ j : Fin m, B j → ℤ := fun s j i =>
    ((∑ t, boundedBooleanReconstructionMatrix α (j.val + 1) s t • z j t i).val : ℤ)
  have hjet (j : Fin m) (t : BoundedBooleanJet α (j.val + 1)) (i : B j) :
      ((booleanCoefficient (fun s => v s j i) t.val : ℤ) : ZMod d) = z j t i := by
    rw [← booleanJetExtractionMatrix_mulVec
      (Subtype.val : BoundedBooleanJet α (j.val + 1) → Finset α) (fun s => v s j i) t]
    change ((∑ s, booleanJetExtractionMatrix Subtype.val t s * v s j i : ℤ) : ZMod d) = _
    simp only [Int.cast_sum, Int.cast_mul, v, Int.cast_natCast, ZMod.natCast_zmod_val]
    simpa only [zsmul_eq_mul] using
      boundedBooleanReconstruction_zsmul_inverse (j.val + 1) (fun t => z j t i) t
  have h := coefficientDeckSiteMask_apply root D
    (fun j : Fin m => (Subtype.val : BoundedBooleanJet α (j.val + 1) → Finset α)) d period hperiod v
  simp only [hjet] at h
  simpa only [v, Int.cast_natCast] using h

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators Classical

variable {m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
variable {I J Q : Fin m → Type*} {n : Fin m → ℕ}
variable [∀ j, Fintype (I j)] [∀ j, Fintype (J j)] [∀ j, Fintype (Q j)]

local notation "jets" => (fun j : Fin m => BoundedBooleanJet α ((j : ℕ) + 1))

noncomputable def mixedCoveredBooleanSiteValue (d : ℕ)
    (z : MixedCoveredJetSource I jets Q n d) (s : Finset α) :
    MixedCoveredJetSource I (fun _ => Unit) Q n d :=
  mixedCoveredJetIntegerImage d
    (fun j (_ : Unit) => boundedBooleanReconstructionMatrix α (j.val + 1) s) z

omit [∀ j, Fintype (I j)] [∀ j, Fintype (J j)] [∀ j, Fintype (Q j)] in
theorem mixedCoveredBooleanSiteValue_mixed (d : ℕ)
    (z : MixedCoveredJetSource I jets Q n d) (s : Finset α) :
    (fun j => mixedArrayRegroup _ _ _ ((mixedCoveredBooleanSiteValue d z s).1 j) ()) =
      mixedBooleanSiteValue z.1 s := rfl

variable (U : ∀ j, Submodule ℝ (J j → ℝ))

noncomputable def coveredBooleanSiteValue
    (y : EuclideanJetLayers U jets) (s : Finset α) : EuclideanJetLayers U (fun _ => Unit) :=
  fun j _ => ∑ r, boundedBooleanReconstructionMatrix α (j.val + 1) s r • y j r

variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

theorem mixedCoveredBooleanSiteValue_chart (z : MixedCoveredJetSource I jets Q n d) (s : Finset α) :
    mixedCoveredJetChart U o b hb bW d (mixedCoveredBooleanSiteValue d z s) =
      coveredBooleanSiteValue U (mixedCoveredJetChart U o b hb bW d z) s := by
  funext j t
  exact mixedCoveredJetIntegerImage_chart U o b hb bW d
    (fun j (_ : Unit) => boundedBooleanReconstructionMatrix α (j.val + 1) s) z j t

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

open scoped BigOperators Matrix Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def rowRestrictedSiteMatrix (rows : Finset (Finset α)) :
    Matrix (Finset α) rows ℤ := fun s t => booleanReconstructionMatrix α s t.val

theorem integerBooleanSitesFromRows_eq_mulVec (rows : Finset (Finset α))
    (z : rows → ℤ) :
    integerBooleanSitesFromRows rows z = rowRestrictedSiteMatrix rows *ᵥ z := by
  funext s
  let F := fun t => booleanReconstructionMatrix α s t *
    (if ht : t ∈ rows then z ⟨t, ht⟩ else 0)
  have hsub : (∑ t ∈ rows, F t) = ∑ t : Finset α, F t := by
    apply Finset.sum_subset (Finset.subset_univ rows)
    intro t _ ht
    simp only [F, dite_eq_right ht, mul_zero]
  calc
    _ = ∑ t : Finset α, F t := rfl
    _ = ∑ t ∈ rows, F t := hsub.symm
    _ = ∑ t : rows, F t := Finset.sum_subtype rows (by simp) F
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      simp only [F, dite_eq_left t.property, rowRestrictedSiteMatrix]

namespace VectorPolynomial

open Module Submodule

variable {m : ℕ} {I J E : Fin m → Type*} {n : Fin m → ℕ}
variable [∀ j, Fintype (I j)] [∀ j, Fintype (J j)] [∀ j, Fintype (E j)]
variable (rowSets : Fin m → Finset (Finset α))

local notation "rows" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})

noncomputable def mixedCoveredRowsSiteValue (d : ℕ)
    (z : MixedCoveredJetSource I rows E n d) (s : Finset α) :
    MixedCoveredJetSource I (fun _ => Unit) E n d :=
  mixedCoveredJetIntegerImage d (fun j (_ : Unit) => rowRestrictedSiteMatrix (rowSets j) s) z

omit [∀ j, Fintype (I j)] [∀ j, Fintype (J j)] [∀ j, Fintype (E j)] in
theorem mixedCoveredRowsSiteValue_integer (d : ℕ)
    (z : MixedCoveredJetSource I rows E n d) (s : Finset α) (j : Fin m) (i : Fin (n j)) :
    ((mixedCoveredRowsSiteValue rowSets d z s).1 j).2 i () =
      integerBooleanSitesFromRows (rowSets j) ((z.1 j).2 i) s := by
  rw [integerBooleanSitesFromRows_eq_mulVec]
  rfl

variable (U : ∀ j, Submodule ℝ (J j → ℝ))

noncomputable def coveredRowsSiteValue (y : EuclideanJetLayers U rows) (s : Finset α) :
    EuclideanJetLayers U (fun _ => Unit) :=
  fun j _ => ∑ t, rowRestrictedSiteMatrix (rowSets j) s t • y j t

variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

omit [Fintype α] in
theorem mixedCoveredRowsSiteValue_chart (z : MixedCoveredJetSource I rows E n d) (s : Finset α) :
    mixedCoveredJetChart U o b hb bW d (mixedCoveredRowsSiteValue rowSets d z s) =
      coveredRowsSiteValue rowSets U (mixedCoveredJetChart U o b hb bW d z) s := by
  funext j t
  exact mixedCoveredJetIntegerImage_chart U o b hb bW d
    (fun j (_ : Unit) => rowRestrictedSiteMatrix (rowSets j) s) z j t

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped Classical BigOperators Matrix

variable {α K : Type*} [Fintype α] [DecidableEq α] [Fintype K]
variable {m : ℕ} {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (root : K → ℤ) (D : Matrix α K ℤ)
variable (d period : ℕ) [NeZero d] [NeZero period]

local notation "jets" => (fun j : Fin m => BoundedBooleanJet α (Fin.val j + 1))
local notation "rows" => (fun j : Fin m => (Subtype.val : jets j → Finset α))

theorem coefficientDeckSiteMask_of_lifts
    (hperiod : ∀ j, integerScalarLattice (jets j) (period : ℤ) ≤
      (boundedCoefficientJetMatrix root D (j.val + 1) (rows j)).mulVecLin.range)
    (z : ∀ j, jets j → Q j → ZMod d) (v : Finset α → ∀ j, Q j → ℤ)
    (hv : ∀ s j i, (v s j i : ZMod d) =
      ∑ t, boundedBooleanReconstructionMatrix α (j.val + 1) s t • z j t i) :
    coefficientDeckSiteMask root D rows d period (fun s j i => (v s j i : ZMod period)) =
      coefficientDeckJetDensity root D rows d z := by
  have hjet (j : Fin m) (t : jets j) (i : Q j) :
      ((booleanCoefficient (fun s => v s j i) t.val : ℤ) : ZMod d) = z j t i := by
    rw [← booleanJetExtractionMatrix_mulVec (rows j) (fun s => v s j i) t]
    change ((∑ s, booleanJetExtractionMatrix (rows j) t s * v s j i : ℤ) : ZMod d) = _
    simp only [Int.cast_sum, Int.cast_mul, hv]
    simpa only [zsmul_eq_mul] using
      boundedBooleanReconstruction_zsmul_inverse (j.val + 1) (fun t => z j t i) t
  have h := coefficientDeckSiteMask_apply root D rows d period hperiod v
  simpa only [hjet] using h

theorem coefficientDeckSiteMask_ambient_lifts
    (hperiod : ∀ j, integerScalarLattice (jets j) (period : ℤ) ≤
      (boundedCoefficientJetMatrix root D (j.val + 1) (rows j)).mulVecLin.range)
    {I J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)] {n : Fin m → ℕ}
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (bW : ∀ j, Basis (Q j) ℤ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (z : MixedCoveredJetSource I jets Q n d) (u : Finset α → ∀ j, euclideanSubspace (U j))
    (hu : ∀ s j, (QuotientAddGroup.mk (u s j) : euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup) =
      mixedCoveredJetChart U o b hb bW d (mixedCoveredBooleanSiteValue d z s) j ()) :
    ∃ v : Finset α → ∀ j, Q j → ℤ,
      (∀ s j, normalizedLatticeRepresentative (euclideanSubspace (U j)) (b j) (hb j)
          ((mixedCoveredJetCoordinates U o d (mixedCoveredBooleanSiteValue d z s) j ()).1) +
        ((bW j).equivFun.symm (v s j)).val = (d : ℝ) • u s j) ∧
      (∀ s j, integerResidueMap (Q j) d (v s j) = (mixedCoveredBooleanSiteValue d z s).2 j ()) ∧
      coefficientDeckSiteMask root D rows d period (fun s j i => (v s j i : ZMod period)) =
        coefficientDeckJetDensity root D rows d z.2 := by
  have hex (s : Finset α) (j : Fin m) := exists_covered_representative_offset
    (euclideanSubspace (U j)) (bW j) (b j) (hb j) d (u s j)
    (mixedCoveredJetCoordinates U o d (mixedCoveredBooleanSiteValue d z s) j ()).1
    ((mixedCoveredBooleanSiteValue d z s).2 j ()) (hu s j)
  choose v hrep hres using hex
  refine ⟨v, hrep, hres, ?_⟩
  apply coefficientDeckSiteMask_of_lifts root D d period hperiod z.2 v
  intro s j i
  exact congrFun (hres s j) i

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem arrayCoordinateEquiv_integerMatrixTorusMap {I S J : Type*} [Fintype I]
    (U : Submodule ℝ (J → ℝ)) (A : Matrix S I ℤ) (x : SubspaceArrayTorus I U) (s : S) :
    arrayCoordinateEquiv U (integerMatrixTorusMap U A x) s =
      ∑ i, A s i • arrayCoordinateEquiv U x i := by
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective (subspaceArrayIntegerLattice I U) x
  change QuotientAddGroup.mk' (subspaceArrayIntegerLattice Unit U)
      (fun _ : Unit => ∑ i, (A s i : ℝ) • v i) =
    ∑ i, A s i • QuotientAddGroup.mk' (subspaceArrayIntegerLattice Unit U) (fun _ : Unit => v i)
  simp only [← map_zsmul, ← map_sum]
  congr 1
  funext u
  simp only [Finset.sum_apply, Pi.smul_apply]
  exact Finset.sum_congr rfl (fun i _ => Int.cast_smul_eq_zsmul ℝ (A s i) (v i))

namespace VectorPolynomial

variable {m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))

local notation "jets" => (fun j : Fin m => BoundedBooleanJet α ((j : ℕ) + 1))

theorem coveredBooleanSiteValue_eq_siteFromLow
    (y : EuclideanJetLayers U jets) (s : Finset α) (j : Fin m) :
    coveredBooleanSiteValue U y s j () =
      (euclideanSubspaceTorusEquiv (U j)).symm
        (arrayCoordinateEquiv (U j) (siteFromLowBooleanJets U ((euclideanJetEquiv U).symm y) j) s) := by
  change (∑ r, boundedBooleanReconstructionMatrix α (j.val + 1) s r • y j r) =
    (euclideanSubspaceTorusEquiv (U j)).symm
      (arrayCoordinateEquiv (U j) (integerMatrixTorusMap (U j)
        (boundedBooleanReconstructionMatrix α (j.val + 1)) ((euclideanJetEquiv U).symm y j)) s)
  rw [arrayCoordinateEquiv_integerMatrixTorusMap]
  simp only [map_sum, map_zsmul]
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  change y j r = (euclideanSubspaceTorusEquiv (U j)).symm
    (arrayCoordinateEquiv (U j) ((arrayCoordinateEquiv (U j)).symm
      (fun t => euclideanSubspaceTorusEquiv (U j) (y j t))) r)
  rw [AddEquiv.apply_symm_apply, AddEquiv.symm_apply_apply]

theorem coveredBooleanSiteValue_coefficient {K : Type*} [Fintype K]
    (root : K → ℤ) (D : Matrix α K ℤ) (x : CoefficientTorus (K := K) U)
    (s : Finset α) (j : Fin m) :
    coveredBooleanSiteValue U
        (euclideanJetEquiv U (coefficientBooleanJetTorusMap U root D (fun _j => Subtype.val) x)) s j () =
      (euclideanSubspaceTorusEquiv (U j)).symm
        (arrayCoordinateEquiv (U j) (coefficientSiteTorusMap U (integerAffineCube root D) x j) s) := by
  rw [coveredBooleanSiteValue_eq_siteFromLow, AddEquiv.symm_apply_apply,
    siteFromLowBooleanJets_coefficient]

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Matrix Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem rowRestrictedExtraction_mul_reconstruction (rows : Finset (Finset α)) :
    booleanJetExtractionMatrix (Subtype.val : rows → Finset α) *
      rowRestrictedSiteMatrix rows = 1 := by
  ext s r
  change (booleanJetExtractionMatrix (Subtype.val : rows → Finset α) *ᵥ
    (fun t => if r.val ⊆ t then (1 : ℤ) else 0)) s = _
  rw [booleanJetExtractionMatrix_mulVec, booleanCoefficient_monomial]
  simp only [Matrix.one_apply, Subtype.val_inj]

theorem rowRestrictedReconstruction_zsmul_inverse {W : Type*} [AddCommGroup W]
    (rows : Finset (Finset α)) (x : rows → W) (r : rows) :
    (∑ s : Finset α, booleanJetExtractionMatrix Subtype.val r s •
      ∑ t : rows, rowRestrictedSiteMatrix rows s t • x t) = x r := by
  simp_rw [Finset.smul_sum, ← mul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  change (∑ t, (booleanJetExtractionMatrix (Subtype.val : rows → Finset α) *
    rowRestrictedSiteMatrix rows) r t • x t) = x r
  rw [rowRestrictedExtraction_mul_reconstruction]
  simp [Matrix.one_apply]

namespace VectorPolynomial

variable {K : Type*} [Fintype K] {m : ℕ}
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (root : K → ℤ) (D : Matrix α K ℤ)
variable (rowSets : Fin m → Finset (Finset α))
variable (d period : ℕ) [NeZero d] [NeZero period]

local notation "rows" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rowMap" => (fun j => (Subtype.val : rows j → Finset α))

theorem coefficientDeckRowsSiteMask_of_lifts
    (hperiod : ∀ j, integerScalarLattice (rows j) (period : ℤ) ≤
      (boundedCoefficientJetMatrix root D (j.val + 1) (rowMap j)).mulVecLin.range)
    (z : ∀ j, rows j → Q j → ZMod d) (v : Finset α → ∀ j, Q j → ℤ)
    (hv : ∀ s j i, (v s j i : ZMod d) =
      ∑ t, rowRestrictedSiteMatrix (rowSets j) s t • z j t i) :
    coefficientDeckSiteMask root D rowMap d period (fun s j i => (v s j i : ZMod period)) =
      coefficientDeckJetDensity root D rowMap d z := by
  have hjet (j : Fin m) (t : rows j) (i : Q j) :
      ((booleanCoefficient (fun s => v s j i) t.val : ℤ) : ZMod d) = z j t i := by
    rw [← booleanJetExtractionMatrix_mulVec (rowMap j) (fun s => v s j i) t]
    change ((∑ s, booleanJetExtractionMatrix (rowMap j) t s * v s j i : ℤ) : ZMod d) = _
    simp only [Int.cast_sum, Int.cast_mul, hv]
    simpa only [zsmul_eq_mul] using
      rowRestrictedReconstruction_zsmul_inverse (rowSets j) (fun t => z j t i) t
  have h := coefficientDeckSiteMask_apply root D rowMap d period hperiod v
  simpa only [hjet] using h

theorem coefficientDeckRowsSiteMask_reconstructed
    (hperiod : ∀ j, integerScalarLattice (rows j) (period : ℤ) ≤
      (boundedCoefficientJetMatrix root D (j.val + 1) (rowMap j)).mulVecLin.range)
    {I : Fin m → Type*} {n : Fin m → ℕ}
    (z : MixedCoveredJetSource I rows Q n d) :
    coefficientDeckSiteMask root D rowMap d period
      (fun s j i => ((mixedCoveredRowsSiteValue rowSets d z s).2 j () i).val) =
      coefficientDeckJetDensity root D rowMap d z.2 := by
  have hv (s : Finset α) (j : Fin m) (i : Q j) :
      ((((mixedCoveredRowsSiteValue rowSets d z s).2 j () i).val : ℤ) : ZMod d) =
        ∑ t, rowRestrictedSiteMatrix (rowSets j) s t • z.2 j t i := by
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
    rfl
  have h := coefficientDeckRowsSiteMask_of_lifts root D rowSets d period hperiod z.2
    (fun s j i => ((mixedCoveredRowsSiteValue rowSets d z s).2 j () i).val) hv
  simpa only [Int.cast_natCast] using h

end VectorPolynomial
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ResidueAffineProfileLaw
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators Matrix

noncomputable def shiftedUnitProfile {I : Type*} [Fintype I] (a S : I → ℝ) : (I → ℝ) → ℝ :=
  affineProductProfile (fun i => a i / S i) (fun _ => 1)

theorem shiftedUnitProfile_nonneg {I : Type*} [Fintype I] (a S : I → ℝ) (x : I → ℝ) :
    0 ≤ shiftedUnitProfile a S x :=
  affineProductProfile_nonneg _ _ (fun _ => zero_lt_one) x

theorem shiftedUnitProfile_weight {I : Type*} [Fintype I] (a S : I → ℝ) (z : I → ℤ) :
    coefficientWeight (shiftedUnitProfile a S) S z = rectangularWeight (smoothProductProfile I) a S z := by
  simp only [coefficientWeight, shiftedUnitProfile, affineProductProfile_eq, profileWidthFactor,
    inv_one, Finset.prod_const_one, one_mul, div_one, rectangularWeight]
  congr 1
  funext i
  exact (sub_div (z i : ℝ) (a i) (S i)).symm

theorem shiftedUnitProfile_mass {I : Type*} [Fintype I] (a S : I → ℝ) :
    coefficientWeightSum (shiftedUnitProfile a S) S = shiftedSmoothProductMass a S := by
  unfold coefficientWeightSum shiftedSmoothProductMass
  simp_rw [shiftedUnitProfile_weight]

theorem shiftedUnitProfile_integral {I : Type*} [Fintype I] (a S : I → ℝ) :
    (∫ x, shiftedUnitProfile a S x) = 1 :=
  affineProductProfile_integral _ _ (fun _ => zero_lt_one)

theorem shiftedUnitProfile_lipschitz {I : Type*} [Fintype I] (a S : I → ℝ) :
    LipschitzWith (affineProductProfileLip I 1) (shiftedUnitProfile a S) :=
  affineProductProfile_lipschitz _ _ zero_lt_one (fun _ => le_rfl)

theorem shiftedUnitProfile_cap {I : Type*} [Fintype I] (a S : I → ℝ) (x : I → ℝ) :
    ‖shiftedUnitProfile a S x‖ ≤ 1 := by
  simpa only [shiftedUnitProfile, inv_one, one_pow] using
    affineProductProfile_cap (fun i => a i / S i) (fun _ => 1) zero_lt_one (fun _ => le_rfl) x

theorem shiftedUnitProfile_support {I : Type*} [Fintype I]
    (a S : I → ℝ) (hS : ∀ i, 0 < S i) (ha : ∀ i, |a i| ≤ S i) :
    ∀ x, 2 < ‖x‖ → shiftedUnitProfile a S x = 0 := by
  apply affineProductProfile_zero_outside _ _ (fun _ => zero_lt_one) (by norm_num)
  intro i
  have h : |a i / S i| ≤ 1 := by
    rw [abs_div, abs_of_pos (hS i)]
    exact (div_le_one (hS i)).mpr (ha i)
  linarith

theorem coefficientPMF_shiftedUnitProfile {I : Type*} [Fintype I]
    (a S : I → ℝ) (hS : ∀ i, 0 < S i) {r : ℝ}
    (hsupport : ∀ x, r < ‖x‖ → shiftedUnitProfile a S x = 0)
    (hZ : 0 < shiftedSmoothProductMass a S) :
    coefficientPMF (shiftedUnitProfile a S) (shiftedUnitProfile_nonneg a S) S hS hsupport
        (by rw [shiftedUnitProfile_mass]; exact hZ) =
      shiftedSmoothProductPMF a S hS hZ := by
  ext z
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [coefficientPMF_apply, shiftedSmoothProductPMF_toReal, shiftedUnitProfile_weight, shiftedUnitProfile_mass]

theorem shiftedUnitProfile_residue {K X : Type*} [Fintype K] [Fintype X]
    (residue : K × X → ℤ) (modulus : X → ℕ) (hmodulus : ∀ x, 0 < modulus x)
    (V : K × X → ℝ) (hV : ∀ z, 0 < V z) :
    shiftedUnitProfile (residueProfileCenter residue modulus) (residueProfileWidth modulus V) =
      affineProductProfile (fun z => -(residue z : ℝ) / V z) (fun _ => 1) := by
  unfold shiftedUnitProfile
  congr 1
  funext z
  have hq : (modulus z.2 : ℝ) ≠ 0 := by exact_mod_cast (hmodulus z.2).ne'
  unfold residueProfileCenter residueProfileWidth
  field_simp [(hV z).ne']

theorem residueSmoothIndexPMF_affine {K X : Type*} [Fintype K] [Fintype X]
    (residue : K × X → ℤ) (modulus : X → ℕ) (hmodulus : ∀ x, 0 < modulus x)
    (V : K × X → ℝ) (hV : ∀ z, 0 < V z)
    (ha : ∀ z, |residueProfileCenter residue modulus z| ≤ residueProfileWidth modulus V z)
    (hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue modulus) (residueProfileWidth modulus V)) :
    residueSmoothIndexPMF residue modulus hmodulus V hV hZ =
      coefficientPMF (shiftedUnitProfile (residueProfileCenter residue modulus) (residueProfileWidth modulus V))
        (shiftedUnitProfile_nonneg _ _) (residueProfileWidth modulus V)
        (residueProfileWidth_pos modulus V hmodulus hV)
        (shiftedUnitProfile_support _ _ (residueProfileWidth_pos modulus V hmodulus hV) ha)
        (by rw [shiftedUnitProfile_mass]; exact hZ) :=
  (coefficientPMF_shiftedUnitProfile _ _ (residueProfileWidth_pos modulus V hmodulus hV)
    (shiftedUnitProfile_support _ _ (residueProfileWidth_pos modulus V hmodulus hV) ha) hZ).symm

theorem residueProfileCenter_le_width {K X : Type*}
    (residue : K × X → ℤ) (modulus : X → ℕ) (hmodulus : ∀ x, 0 < modulus x)
    (V : K × X → ℝ) (hresidue : ∀ z, |(residue z : ℝ)| ≤ V z) (z : K × X) :
    |residueProfileCenter residue modulus z| ≤ residueProfileWidth modulus V z := by
  have hq : (0 : ℝ) < modulus z.2 := by exact_mod_cast hmodulus z.2
  simp only [residueProfileCenter, residueProfileWidth, abs_div, abs_neg, abs_of_pos hq]
  exact div_le_div_of_nonneg_right (hresidue z) hq.le

namespace BooleanCubeKernel

theorem physicalCube_shifted_comparison {α K : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] [DecidableEq K]
    (root : K → ℤ) (D : Matrix α K ℤ) (s : α ↪ K) {A R L κ ρ C : ℝ} {B : ℕ}
    (hA : 0 < A) (hR : 0 < R) (hL : 0 < L) (hκ : 0 < κ) (hρ : 0 < ρ)
    (hC : 1 ≤ C) (hρA : ρ ≤ A) (hρR : ρ ≤ R)
    (hr : ∀ k, |(root k : ℝ)| * R ≤ A) (hD : ∀ i k, |(D i k : ℝ)| ≤ L)
    (hrC : ∀ k, |(root k : ℝ)| ≤ C) (hDC : ∀ i k, |(D i k : ℝ)| ≤ C)
    (hminor : κ ≤ |(Matrix.of (fun i j => (D i (s j) : ℝ) / L)).det|)
    (hperiod : HasBoundedScalarPeriod D.mulVecLin.range B)
    (a : Option K → ℝ) (ha : ∀ k, |a k| ≤ physicalSpatialInputScale K A R k)
    (hmesh : physicalSpatialMeshCost s C 2 (affineProductProfileLip (Option K) 1) ≤ ρ) :
    let hp := (physicalCube_pivot_control root D s hA hR hL hκ hr hD hminor).1
    ∃ hZ : 0 < shiftedSmoothProductMass a (physicalSpatialInputScale K A R), ∀ v,
      |(∏ i, physicalSpatialOutputScale α A R L i) *
          (((shiftedSmoothProductPMF a (physicalSpatialInputScale K A R)
            (physicalSpatialInputScale_pos K hA hR) hZ).map
              (fun z => physicalCubeCoefficient root D *ᵥ z)) v).toReal -
        coefficientImageMask (physicalCubeCoefficient root D) (physicalSpatialOutputScale α A R L)
          (selectedCoefficientDensity (physicalCubeCoefficient root D) (physicalCubePivotIndex s) hp
            (physicalSpatialInputScale K A R) (physicalSpatialOutputScale α A R L)
            (physicalSpatialInputScale_pos K hA hR) (physicalSpatialOutputScale_pos α hA hR hL)
            (shiftedUnitProfile a (physicalSpatialInputScale K A R))) v| ≤
        physicalSpatialErrorConstant s B κ C 2 1 (affineProductProfileLip (Option K) 1) / ρ := by
  let S := physicalSpatialInputScale K A R
  have hS : ∀ k, 0 < S k := physicalSpatialInputScale_pos K hA hR
  have hs := shiftedUnitProfile_support a S hS ha
  obtain ⟨hZ, he⟩ := physicalCube_full_comparison root D s hA hR hL hκ hρ hC hρA hρR
    hr hD hrC hDC hminor hperiod (shiftedUnitProfile a S) (shiftedUnitProfile_nonneg a S)
    (shiftedUnitProfile_lipschitz a S) (by norm_num) zero_le_one hs
    (shiftedUnitProfile_integral a S) (shiftedUnitProfile_cap a S) hmesh
  have hZ' : 0 < shiftedSmoothProductMass a S := by
    rwa [shiftedUnitProfile_mass] at hZ
  refine ⟨hZ', ?_⟩
  have heq : coefficientPMF (shiftedUnitProfile a S) (shiftedUnitProfile_nonneg a S) S hS hs hZ =
      shiftedSmoothProductPMF a S hS hZ' := coefficientPMF_shiftedUnitProfile a S hS hs hZ'
  dsimp only [S] at he heq
  simpa only [coefficientImagePMF, heq] using he

end BooleanCubeKernel

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PhysicalRowsSiteReconstruction
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

noncomputable def identityCoefficientFrame (K : Type*) : Option K → K → ℝ :=
  fun k i => k.elim 0 (fun j => if j = i then 1 else 0)

theorem affineParameterSubstitution_identity {K : Type*} [Fintype K] :
    affineParameterSubstitution (identityCoefficientFrame K) = fun i => MvPolynomial.X i := by
  funext i
  simp [affineParameterSubstitution, identityCoefficientFrame, rowPolynomial]

theorem affineSampleCoefficientArray_identity {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ))
    (p : ∀ j, VectorPolynomial K ℝ (J j → ℝ))
    (hm : ∀ j e, coefficients (p j) e ∈ U j) (s : CoefficientSlot K m) :
    (affineSampleCoefficientArray U p hm (identityCoefficientFrame K) s).val =
      coefficients (p s.1) s.2.val := by
  rw [affineSampleCoefficientArray_val, affineParameterSubstitution_identity, substitute_X]

theorem exists_coefficient_sample_realization {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ))
    (d : ℕ) (hd : 0 < d) (x : CoefficientTorus (K := K) U) :
    ∃ (p : ∀ j, VectorPolynomial K ℝ (J j → ℝ))
      (hm : ∀ j e, coefficients (p j) e ∈ U j),
      (∀ j, DegreeLE (1 : K → ℕ) (j.val + 1) (p j)) ∧
      affineCoefficientCoverSample U p hm d (identityCoefficientFrame K) = x := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (coefficientIntegerLattice U) x
  let p := fun j : Fin m => map (U j).subtype
    (boundedArrayPolynomial (j.val + 1) (fun e => (d : ℝ) • a ⟨j,e⟩))
  have hm : ∀ j e, coefficients (p j) e ∈ U j := by
    intro j e
    rw [show p j = map (U j).subtype
      (boundedArrayPolynomial (j.val + 1) (fun e => (d : ℝ) • a ⟨j,e⟩)) from rfl,
      coefficients_map]
    exact Subtype.property _
  have hp (j) : DegreeLE (1 : K → ℕ) (j.val + 1) (p j) :=
    (boundedArrayPolynomial_degreeLE (j.val + 1) _).map (U j).subtype
  refine ⟨p, hm, hp, ?_⟩
  have ha : affineSampleCoefficientArray U p hm (identityCoefficientFrame K) = (d : ℝ) • a := by
    funext s
    apply Subtype.ext
    rw [affineSampleCoefficientArray_identity]
    dsimp only [p]
    rw [coefficients_map, boundedArrayPolynomial_coeff]
    rfl
  have hn : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  rw [affineCoefficientCoverSample, ha, smul_smul, inv_mul_cancel₀ hn, one_smul]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial
open scoped BigOperators

def physicalCubeVertexValue {I α : Type*} (v : I → (Unit ⊕ α) → ℤ) (s : Finset α) : I → ℤ :=
  fun i => v i (.inl ()) + ∑ a ∈ s, v i (.inr a)

theorem physicalCubeVertexValue_rootDifferences {I K α : Type*} [Fintype K]
    (root : K → ℤ) (difference : Matrix α K ℤ) (base : I → ℤ)
    (z : Option K × I → ℤ) (s : Finset α) :
    physicalCubeVertexValue (physicalCubeRootDifferences root difference base z) s =
      jointIntegerPhysicalSite (integerAffineCube root difference s) (base, z) := by
  funext i
  exact physicalCubeRootDifferences_vertex root difference base z i s

theorem integerSiteValue_affine_physical {I K : Type*} [Fintype K] {q : ℕ}
    (root : K → ℤ) (difference : Fin q → K → ℤ) (base : I → ℤ)
    (z : Option K × I → ℤ) (s : Finset (Fin q)) :
    (fun i => (base i : ℝ)) + integerSiteValue (affineSite root difference s)
        (fun k i => (z (k, i) : ℝ)) =
      fun i => (physicalCubeVertexValue (physicalCubeRootDifferences root (Matrix.of difference) base z) s i : ℝ) := by
  rw [physicalCubeVertexValue_rootDifferences]
  change (fun i => (base i : ℝ)) + physicalAffineSite (integerAffineCube root (Matrix.of difference) s) z = _
  exact (jointIntegerPhysicalSite_cast (integerAffineCube root (Matrix.of difference) s) (base, z)).symm

noncomputable def physicalCubeCoveredSample {I : Type*} {m q : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (D : ℕ)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (hm : ∀ j d, coefficients (p j) d ∈ U j) (v : I → (Unit ⊕ Fin q) → ℤ) :
    ∀ j, SubspaceArrayTorus (Finset (Fin q)) (U j) := fun j =>
  QuotientAddGroup.mk' (subspaceArrayIntegerLattice (Finset (Fin q)) (U j))
    ((D : ℝ)⁻¹ • fun s => eval (fun i => (physicalCubeVertexValue v s i : ℝ))
      (restrictCoefficients (U j) (p j) (hm j)))

theorem affineCoveredSiteSample_physical {I K : Type*} [Fintype K] {m q : ℕ}
    {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ))
    (root : K → ℤ) (difference : Fin q → K → ℤ) (D : ℕ)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (hm : ∀ j d, coefficients (p j) d ∈ U j) (base : I → ℤ) (z : Option K × I → ℤ) :
    affineCoveredSiteSample U root difference D
        (fun j => translate (fun i => (base i : ℝ)) (p j))
        (fun j => coefficients_translate_mem (U j) (fun i => (base i : ℝ)) (p j) (hm j))
        (fun k i => (z (k, i) : ℝ)) =
      physicalCubeCoveredSample U D p hm (physicalCubeRootDifferences root (Matrix.of difference) base z) := by
  funext j
  rw [affineCoveredSiteSample_eq_values]
  dsimp only [physicalCubeCoveredSample]
  apply congrArg (QuotientAddGroup.mk' (subspaceArrayIntegerLattice (Finset (Fin q)) (U j)))
  apply congrArg (fun v : Finset (Fin q) → U j => (D : ℝ)⁻¹ • v)
  funext s
  apply Subtype.ext
  rw [eval_restrictCoefficients, eval_restrictCoefficients, eval_translate]
  apply congrArg (fun x : I → ℝ => eval x (p j))
  funext i
  have h := congrFun (integerSiteValue_affine_physical root difference base z s) i
  simpa only [Pi.add_apply, add_comm] using h

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial
open scoped BigOperators

noncomputable def physicalCubeSiteTest {I : Type*} {q : ℕ}
    (test : Finset (Fin q) → (I → ℝ) → ℂ) (v : I → (Unit ⊕ Fin q) → ℤ) : ℂ :=
  ∏ s, test s (fun i => (physicalCubeVertexValue v s i : ℝ))

theorem physicalCubeSiteTest_norm_le {I : Type*} {q : ℕ}
    (test : Finset (Fin q) → (I → ℝ) → ℂ) (htest : ∀ s x, ‖test s x‖ ≤ 1)
    (v : I → (Unit ⊕ Fin q) → ℤ) : ‖physicalCubeSiteTest test v‖ ≤ 1 := by
  rw [physicalCubeSiteTest, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun s _ => htest s _)

theorem layeredSiteWeight_physicalCube {I K : Type*} [Fintype K] {q : ℕ}
    (root : K → ℤ) (difference : Fin q → K → ℤ) (base : I → ℤ)
    (test : Finset (Fin q) → (I → ℝ) → ℂ) (z : Option K × I → ℤ) :
    layeredSiteWeight 0 (fun s => affineSite root difference s)
        (fun s x => test s ((fun i => (base i : ℝ)) + x)) (fun k i => (z (k, i) : ℝ)) =
      physicalCubeSiteTest test (physicalCubeRootDifferences root (Matrix.of difference) base z) := by
  simp only [layeredSiteWeight, map_zero, AddCircle.coe_zero,
    CircleFourier.character_zero, one_mul, physicalCubeSiteTest]
  apply Finset.prod_congr rfl
  intro s _
  rw [integerSiteValue_affine_physical]

noncomputable def physicalCubeCoveredTest {I K F : Type*} [Fintype K] [Fintype F] {m q : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (root : K → ℤ) (difference : Fin q → K → ℤ) (D : ℕ)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ)) (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ)
    (b : F → ∀ j, Matrix (Finset (Fin q)) (J j) ℤ) (c : F → ℂ)
    (test : Finset (Fin q) → (I → ℝ) → ℂ) (v : I → (Unit ⊕ Fin q) → ℤ) : ℂ :=
  physicalCubeSiteTest test v * retainedSiteFourierSum U root difference frequency b c
    (physicalCubeCoveredSample U D p hm v)

theorem physicalCubeCoveredTest_norm_le {I K F : Type*} [Fintype K] [Fintype F] {m q : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (root : K → ℤ) (difference : Fin q → K → ℤ) (D : ℕ)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ)) (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ)
    (b : F → ∀ j, Matrix (Finset (Fin q)) (J j) ℤ) (c : F → ℂ)
    (test : Finset (Fin q) → (I → ℝ) → ℂ) (htest : ∀ s x, ‖test s x‖ ≤ 1)
    (v : I → (Unit ⊕ Fin q) → ℤ) :
    ‖physicalCubeCoveredTest U root difference D p hm frequency b c test v‖ ≤ ∑ a, ‖c a‖ := by
  unfold physicalCubeCoveredTest
  rw [norm_mul]
  exact (mul_le_mul (physicalCubeSiteTest_norm_le test htest v)
    (retainedSiteFourierSum_norm_le U root difference frequency b c _)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem physicalCubeCoveredTest_of_frame {I K F : Type*} [Fintype K] [Fintype F] {m q : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (root : K → ℤ) (difference : Fin q → K → ℤ) (D : ℕ)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ)) (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ)
    (b : F → ∀ j, Matrix (Finset (Fin q)) (J j) ℤ) (c : F → ℂ)
    (test : Finset (Fin q) → (I → ℝ) → ℂ) (base : I → ℤ) (z : Option K × I → ℤ) :
    layeredSiteWeight 0 (fun s => affineSite root difference s)
        (fun s x => test s ((fun i => (base i : ℝ)) + x)) (fun k i => (z (k, i) : ℝ)) *
      retainedSiteFourierSum U root difference frequency b c
        (affineCoveredSiteSample U root difference D
          (fun j => translate (fun i => (base i : ℝ)) (p j))
          (fun j => coefficients_translate_mem (U j) (fun i => (base i : ℝ)) (p j) (hm j))
          (fun k i => (z (k, i) : ℝ))) =
      physicalCubeCoveredTest U root difference D p hm frequency b c test
        (physicalCubeRootDifferences root (Matrix.of difference) base z) := by
  rw [layeredSiteWeight_physicalCube, affineCoveredSiteSample_physical]
  rfl

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators Classical

noncomputable def starVertexSiteFactor {α V : Type*} [Fintype α]
    (factor : Unit ⊕ α → V → ℂ) (s : Finset α) (v : V) : ℂ :=
  ∏ i, if spatialStarVertex i = s then factor i v else 1

theorem starVertexSiteFactor_bound {α V : Type*} [Fintype α]
    (factor : Unit ⊕ α → V → ℂ) (hfactor : ∀ i v, ‖factor i v‖ ≤ 1)
    (s : Finset α) (v : V) : ‖starVertexSiteFactor factor s v‖ ≤ 1 := by
  rw [starVertexSiteFactor, norm_prod]
  apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro i _
  split_ifs
  · exact hfactor i v
  · simp

theorem starVertexSiteFactor_prod {α V : Type*} [Fintype α]
    (factor : Unit ⊕ α → V → ℂ) (v : Finset α → V) :
    (∏ s, starVertexSiteFactor factor s (v s)) =
      ∏ i, factor i (v (spatialStarVertex i)) := by
  unfold starVertexSiteFactor
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  simp

theorem physicalCubeVertexValue_star {X α : Type*}
    (v : X → (Unit ⊕ α) → ℤ) (i : Unit ⊕ α) :
    physicalCubeVertexValue v (spatialStarVertex i) = fun x => spatialStar (v x) i := by
  funext x
  exact (spatialStar_vertex (v x) i).symm

theorem starVertexSiteFactor_physicalCube {X α : Type*} [Fintype α]
    (factor : Unit ⊕ α → (X → ℤ) → ℂ) (v : X → (Unit ⊕ α) → ℤ) :
    (∏ s, starVertexSiteFactor factor s (physicalCubeVertexValue v s)) =
      ∏ i, factor i (fun x => spatialStar (v x) i) := by
  rw [starVertexSiteFactor_prod]
  simp only [physicalCubeVertexValue_star]

theorem starVertexSiteFactor_test {X : Type*} {dim : ℕ}
    (factor : Unit ⊕ Fin dim → (X → ℤ) → ℂ)
    (test : Finset (Fin dim) → (X → ℝ) → ℂ) (v : X → (Unit ⊕ Fin dim) → ℤ) :
    (∏ i, factor i (fun x => spatialStar (v x) i)) * physicalCubeSiteTest test v =
      ∏ s, test s (fun x => (physicalCubeVertexValue v s x : ℝ)) *
        starVertexSiteFactor factor s (physicalCubeVertexValue v s) := by
  rw [Finset.prod_mul_distrib, starVertexSiteFactor_physicalCube]
  exact mul_comm _ _

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial

theorem coefficientTorusFourierSum_sample {I K F : Type*} [Fintype K] [Fintype F] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ) (c : F → ℂ)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j) (z : Option K → I → ℝ) :
    coefficientTorusFourierSum U frequency c (affineSampleCoefficientTorus U p hm z) =
      affineCubeFourierSum frequency p c z := by
  unfold coefficientTorusFourierSum affineCubeFourierSum
  apply Finset.sum_congr rfl
  intro a _
  rw [coefficientTorusCharacter_sample U (frequency a) p hp hm z]

theorem coefficientCoverSample_sites {I K : Type*} [Fintype K] {m q : ℕ}
    {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ))
    (root : K → ℤ) (difference : Fin q → K → ℤ) (D : ℕ)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j) (z : Option K → I → ℝ) :
    coefficientSiteTorusMap U (fun s k => affineSite root difference s (some k))
        (affineCoefficientCoverSample U p hm D z) =
      affineCoveredSiteSample U root difference D p hm z := by
  funext j
  rw [affineCoefficientCoverSample, coefficientSiteTorusMap_mk]
  change QuotientAddGroup.mk' (subspaceArrayIntegerLattice (Finset (Fin q)) (U j))
    (matrixModuleAction (fun s d =>
      (boundedSiteMatrix (j.val + 1) (fun s k => affineSite root difference s (some k)) s d : ℝ))
      ((D : ℝ)⁻¹ • fun d => coefficients
        (substitute (affineParameterSubstitution z) (restrictCoefficients (U j) (p j) (hm j))) d.val)) = _
  rw [map_smul, ← siteEvaluation_bounded_coefficients _ _
    (degreeLE_substitute_affine _ (affineParameterSubstitution_degree z) _
      (degreeLE_restrictCoefficients (U j) (p j) (hm j) (hp j)))]
  rfl

noncomputable def physicalCubeEuclideanSample {I : Type*} {m q : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (D : ℕ)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (hm : ∀ j d, coefficients (p j) d ∈ U j) (v : I → (Unit ⊕ Fin q) → ℤ) :
    EuclideanJetLayers U (fun j : Fin m => BoundedBooleanJet (Fin q) (j.val + 1)) :=
  euclideanJetEquiv U (siteBooleanJetTorusMap U
    (fun j => (Subtype.val : BoundedBooleanJet (Fin q) (j.val + 1) → Finset (Fin q)))
    (physicalCubeCoveredSample U D p hm v))

theorem coefficientCoverSample_physicalJet {I K : Type*} [Fintype K] {m q : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (root : K → ℤ) (difference : Fin q → K → ℤ) (D : ℕ)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j) (base : I → ℤ) (z : Option K × I → ℤ) :
    euclideanCoefficientJetMap U root (Matrix.of difference)
        (fun j => (Subtype.val : BoundedBooleanJet (Fin q) (j.val + 1) → Finset (Fin q)))
        (affineCoefficientCoverSample U (fun j => translate (fun i => (base i : ℝ)) (p j))
          (fun j => coefficients_translate_mem (U j) (fun i => (base i : ℝ)) (p j) (hm j))
          D (fun k i => (z (k, i) : ℝ))) =
      physicalCubeEuclideanSample U D p hm (physicalCubeRootDifferences root (Matrix.of difference) base z) := by
  have hs := coefficientCoverSample_sites U root difference D
    (fun j => translate (fun i => (base i : ℝ)) (p j))
    (fun j => degreeLE_translate (1 : I → ℕ) (fun _ => by norm_num) _ (p j) (hp j))
    (fun j => coefficients_translate_mem (U j) (fun i => (base i : ℝ)) (p j) (hm j))
    (fun k i => (z (k, i) : ℝ))
  rw [affineCoveredSiteSample_physical] at hs
  exact congrArg (fun t : SiteTorus (Finset (Fin q)) U => euclideanJetEquiv U
    (siteBooleanJetTorusMap U
      (fun j => (Subtype.val : BoundedBooleanJet (Fin q) (j.val + 1) → Finset (Fin q))) t)) hs

noncomputable def physicalCubePositiveTest {I : Type*} {m q : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (D : ℕ) (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (f : EuclideanJetLayers U (fun j : Fin m => BoundedBooleanJet (Fin q) (j.val + 1)) → ℝ)
    (test : Finset (Fin q) → (I → ℝ) → ℂ) (v : I → (Unit ⊕ Fin q) → ℤ) : ℂ :=
  physicalCubeSiteTest test v * (f (physicalCubeEuclideanSample U D p hm v) : ℂ)

theorem physicalCubePositiveTest_norm_le {I : Type*} {m q : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (D : ℕ) (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (f : EuclideanJetLayers U (fun j : Fin m => BoundedBooleanJet (Fin q) (j.val + 1)) → ℝ)
    {B : ℝ} (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) B)
    (test : Finset (Fin q) → (I → ℝ) → ℂ) (htest : ∀ s x, ‖test s x‖ ≤ 1)
    (v : I → (Unit ⊕ Fin q) → ℤ) : ‖physicalCubePositiveTest U D p hm f test v‖ ≤ B := by
  rw [physicalCubePositiveTest, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hf _).1]
  exact (mul_le_mul_of_nonneg_right (physicalCubeSiteTest_norm_le test htest v) (hf _).1).trans
    (by simpa only [one_mul] using (hf _).2)

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial

noncomputable def physicalCubeRowSample {X : Type*} {m dim : ℕ}
    {J O : Fin m → Type*} [∀ j, Fintype (J j)] [∀ j, Fintype (O j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (d : ℕ)
    (rows : ∀ j, O j → Finset (Fin dim))
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j e, coefficients (p j) e ∈ U j) (v : X → (Unit ⊕ Fin dim) → ℤ) :
    EuclideanJetLayers U O :=
  euclideanJetEquiv U (siteBooleanJetTorusMap U rows (physicalCubeCoveredSample U d p hm v))

theorem physicalCubeRowSample_standard {X : Type*} {m dim : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (d : ℕ)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j e, coefficients (p j) e ∈ U j) (v : X → (Unit ⊕ Fin dim) → ℤ) :
    physicalCubeRowSample U d
      (fun j : Fin m => (Subtype.val : BoundedBooleanJet (Fin dim) (j.val + 1) → Finset (Fin dim)))
      p hm v = physicalCubeEuclideanSample U d p hm v := rfl

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial

theorem sampled_jet_approximation_global {K : Type*} [Fintype K] {m q : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (root : K → ℤ) (difference : Fin q → K → ℤ) (d : ℕ) (hd : 0 < d)
    (φ : SiteTorus (Finset (Fin q)) U → ℂ)
    (g : EuclideanJetLayers U (fun j : Fin m => BoundedBooleanJet (Fin q) (j.val + 1)) → ℝ)
    {η : ℝ}
    (happrox : ∀ (p : ∀ j, VectorPolynomial K ℝ (J j → ℝ)),
      (∀ j, DegreeLE (1 : K → ℕ) (j.val + 1) (p j)) →
      ∀ (hm : ∀ j e, coefficients (p j) e ∈ U j) (z : Option K → K → ℝ),
        ‖φ (affineCoveredSiteSample U root difference d p hm z) -
          (g (euclideanCoefficientJetMap U root (Matrix.of difference)
            (fun j => (Subtype.val : BoundedBooleanJet (Fin q) (j.val + 1) → Finset (Fin q)))
            (affineCoefficientCoverSample U p hm d z)) : ℂ)‖ ≤ η)
    (x : CoefficientTorus (K := K) U) :
    ‖φ (coefficientSiteTorusMap U (fun s k => affineSite root difference s (some k)) x) -
      (g (euclideanCoefficientJetMap U root (Matrix.of difference)
        (fun j => (Subtype.val : BoundedBooleanJet (Fin q) (j.val + 1) → Finset (Fin q))) x) : ℂ)‖ ≤ η := by
  obtain ⟨p, hm, hp, hx⟩ := exists_coefficient_sample_realization U d hd x
  have h := happrox p hp hm (identityCoefficientFrame K)
  have hs := coefficientCoverSample_sites U root difference d p hp hm (identityCoefficientFrame K)
  rw [← hs, hx] at h
  exact h

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial
open scoped BigOperators Matrix

def standardPhysicalCubeOutput {X : Type*} {q : ℕ}
    (z : Option (Fin q) × X → ℤ) : X → (Unit ⊕ Fin q) → ℤ :=
  fun x => Sum.elim (fun _ => z (none,x)) (fun i => z (some i,x))

def standardPhysicalCubeFrame {X : Type*} {q : ℕ}
    (v : X → (Unit ⊕ Fin q) → ℤ) : Option (Fin q) × X → ℤ :=
  fun z => Option.elim' (v z.2 (.inl ())) (fun i => v z.2 (.inr i)) z.1

theorem standardPhysicalCubeOutput_frame {X : Type*} {q : ℕ}
    (v : X → (Unit ⊕ Fin q) → ℤ) :
    standardPhysicalCubeOutput (standardPhysicalCubeFrame v) = v := by
  funext x i
  rcases i with i | i
  · cases i; rfl
  · rfl

theorem standardPhysicalCubeFrame_injective {X : Type*} {q : ℕ} :
    Function.Injective (standardPhysicalCubeFrame (X := X) (q := q)) := by
  intro v w h
  have he := congrArg standardPhysicalCubeOutput h
  simpa only [standardPhysicalCubeOutput_frame] using he

theorem physicalCubeRootDifferences_standard {X : Type*} {q : ℕ}
    (z : Option (Fin q) × X → ℤ) :
    physicalCubeRootDifferences (fun _ : Fin q => 0) (1 : Matrix (Fin q) (Fin q) ℤ) 0 z =
      standardPhysicalCubeOutput z := by
  funext x i
  rcases i with i | i
  · cases i
    rw [physicalCubeRootDifferences_root]
    simp [jointIntegerPhysicalSite, integerPhysicalSite, standardPhysicalCubeOutput]
  · rw [physicalCubeRootDifferences_direction]
    simp [Matrix.one_apply, standardPhysicalCubeOutput]

noncomputable def standardPhysicalJetMap {m q : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ)) :
    CoefficientTorus (K := Fin q) U →+
      EuclideanJetLayers U (fun j : Fin m => BoundedBooleanJet (Fin q) (j.val + 1)) :=
  euclideanCoefficientJetMap U (fun _ => 0) (1 : Matrix (Fin q) (Fin q) ℤ)
    (fun j => (Subtype.val : BoundedBooleanJet (Fin q) (j.val + 1) → Finset (Fin q)))

theorem affineCoveredSiteSample_zero_base_physical {X K : Type*} [Fintype K] {m q : ℕ}
    {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ))
    (root : K → ℤ) (difference : Fin q → K → ℤ) (d : ℕ)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j e, coefficients (p j) e ∈ U j) (z : Option K × X → ℤ) :
    affineCoveredSiteSample U root difference d p hm (fun k x => (z (k,x) : ℝ)) =
      physicalCubeCoveredSample U d p hm (physicalCubeRootDifferences root (Matrix.of difference) 0 z) := by
  funext j
  rw [affineCoveredSiteSample_eq_values]
  dsimp only [physicalCubeCoveredSample]
  apply congrArg (QuotientAddGroup.mk' (subspaceArrayIntegerLattice (Finset (Fin q)) (U j)))
  apply congrArg (fun v : Finset (Fin q) → U j => (d : ℝ)⁻¹ • v)
  funext s
  apply congrArg (fun x => eval x (restrictCoefficients (U j) (p j) (hm j)))
  funext x
  have h := congrFun (integerSiteValue_affine_physical root difference (0 : X → ℤ) z s) x
  simpa only [Pi.zero_apply, Int.cast_zero, Pi.add_apply, zero_add] using h

theorem coefficientCoverSample_standardPhysicalJet {X : Type*} {m q : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (d : ℕ) (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j e, coefficients (p j) e ∈ U j) (z : Option (Fin q) × X → ℤ) :
    standardPhysicalJetMap U
      (affineCoefficientCoverSample U p hm d (fun k x => (z (k,x) : ℝ))) =
      physicalCubeEuclideanSample U d p hm (standardPhysicalCubeOutput z) := by
  let D : Fin q → Fin q → ℤ := fun i j => if i = j then 1 else 0
  have hD : Matrix.of D = (1 : Matrix (Fin q) (Fin q) ℤ) := by
    ext i j
    simp [D, Matrix.one_apply]
  have h := coefficientCoverSample_sites U (fun _ : Fin q => 0)
    D d p hp hm (fun k x => (z (k,x) : ℝ))
  have hs := affineCoveredSiteSample_zero_base_physical U (fun _ : Fin q => 0)
    D d p hm z
  rw [hs, hD, physicalCubeRootDifferences_standard] at h
  have hjet : euclideanCoefficientJetMap U (fun _ : Fin q => 0) (Matrix.of D)
      (fun j => (Subtype.val : BoundedBooleanJet (Fin q) (j.val + 1) → Finset (Fin q)))
      (affineCoefficientCoverSample U p hm d (fun k x => (z (k,x) : ℝ))) =
      physicalCubeEuclideanSample U d p hm (standardPhysicalCubeOutput z) :=
    congrArg (fun t : SiteTorus (Finset (Fin q)) U => euclideanJetEquiv U
    (siteBooleanJetTorusMap U
      (fun j => (Subtype.val : BoundedBooleanJet (Fin q) (j.val + 1) → Finset (Fin q))) t)) h
  rw [hD] at hjet
  exact hjet

theorem physicalCubeEuclideanSample_frame {X : Type*} {m q : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (d : ℕ) (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j e, coefficients (p j) e ∈ U j) (v : X → (Unit ⊕ Fin q) → ℤ) :
    physicalCubeEuclideanSample U d p hm v = standardPhysicalJetMap U
      (affineCoefficientCoverSample U p hm d (fun k x => (standardPhysicalCubeFrame v (k,x) : ℝ))) := by
  rw [coefficientCoverSample_standardPhysicalJet U d p hp hm, standardPhysicalCubeOutput_frame]

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial

theorem physicalCubeRowSample_fintype_independent
    {X : Type*} {m dim : ℕ} {J O : Fin m → Type*} [hJ : ∀ j, Fintype (J j)]
    (hO₁ hO₂ : ∀ j, Fintype (O j))
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (d : ℕ)
    (rows : ∀ j, O j → Finset (Fin dim))
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j e, coefficients (p j) e ∈ U j) :
    @physicalCubeRowSample X m dim J O hJ hO₁ U d rows p hm =
      @physicalCubeRowSample X m dim J O hJ hO₂ U d rows p hm := by
  exact congrArg (fun hO => @physicalCubeRowSample X m dim J O hJ hO U d rows p hm)
    (Subsingleton.elim hO₁ hO₂)

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.VectorPolynomial

theorem coefficientSite_eq_of_euclideanJet_eq {α K L : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] [Fintype L] {m : ℕ} {J : Fin m → Type*}
    [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (root : K → ℤ) (D : Matrix α K ℤ) (root' : L → ℤ) (D' : Matrix α L ℤ)
    (x : CoefficientTorus (K := K) U) (y : CoefficientTorus (K := L) U)
    (h : euclideanCoefficientJetMap U root D
      (fun j => (Subtype.val : BoundedBooleanJet α (j.val + 1) → Finset α)) x =
      euclideanCoefficientJetMap U root' D'
      (fun j => (Subtype.val : BoundedBooleanJet α (j.val + 1) → Finset α)) y) :
    coefficientSiteTorusMap U (integerAffineCube root D) x =
      coefficientSiteTorusMap U (integerAffineCube root' D') y := by
  have hj := (euclideanJetEquiv U).injective h
  have hs := congrArg (siteFromLowBooleanJets U) hj
  exact (siteFromLowBooleanJets_coefficient U root D x).symm.trans
    (hs.trans (siteFromLowBooleanJets_coefficient U root' D' y))

end Erdos3.VectorPolynomial

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial

def standardPhysicalSite {q : ℕ} : Finset (Fin q) → Fin q → ℤ :=
  integerAffineCube (fun _ => 0) (1 : Matrix (Fin q) (Fin q) ℤ)

theorem standard_jet_site_approximation {K : Type*} [Fintype K] {m q : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (root : K → ℤ) (D : Matrix (Fin q) K ℤ) (a : ℤ) (ha : a ≠ 0)
    (hperiod : integerScalarLattice (Fin q) a ≤ D.mulVecLin.range)
    (φ : SiteTorus (Finset (Fin q)) U → ℂ)
    (g : EuclideanJetLayers U (fun j : Fin m => BoundedBooleanJet (Fin q) (j.val + 1)) → ℝ)
    {η : ℝ}
    (happrox : ∀ x : CoefficientTorus (K := K) U,
      ‖φ (coefficientSiteTorusMap U (integerAffineCube root D) x) -
        (g (euclideanCoefficientJetMap U root D
          (fun j => (Subtype.val : BoundedBooleanJet (Fin q) (j.val + 1) → Finset (Fin q))) x) : ℂ)‖ ≤ η)
    (y : CoefficientTorus (K := Fin q) U) :
    ‖φ (coefficientSiteTorusMap U standardPhysicalSite y) - (g (standardPhysicalJetMap U y) : ℂ)‖ ≤ η := by
  obtain ⟨x, hx⟩ := euclideanCoefficientJetMap_surjective U root D a ha hperiod
    (fun j => (Subtype.val : BoundedBooleanJet (Fin q) (j.val + 1) → Finset (Fin q)))
    (fun _ => Subtype.val_injective) (fun _ o => o.property) (standardPhysicalJetMap U y)
  have hs := coefficientSite_eq_of_euclideanJet_eq U root D (fun _ => 0)
    (1 : Matrix (Fin q) (Fin q) ℤ) x y hx
  have h := happrox x
  rw [hs, hx] at h
  exact h

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory VectorPolynomial

variable {m q : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable [CompactSpace (CoefficientTorus (K := Fin q) U)]
variable [MeasurableSpace (CoefficientTorus (K := Fin q) U)]
variable [BorelSpace (CoefficientTorus (K := Fin q) U)]
variable (μ : Measure (CoefficientTorus (K := Fin q) U))
variable [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

theorem standardPhysicalJetMap_measurePreserving :
    MeasurePreserving (standardPhysicalJetMap (q := q) U) μ
      (Measure.pi (fun j => Measure.pi (fun _ : BoundedBooleanJet (Fin q) (j.val + 1) => ν j))) := by
  have hperiod : integerScalarLattice (Fin q) (1 : ℤ) ≤
      (1 : Matrix (Fin q) (Fin q) ℤ).mulVecLin.range := by
    intro v _
    exact ⟨v, by simp⟩
  exact euclideanCoefficientJetMap_measurePreserving U (fun _ => 0)
    (1 : Matrix (Fin q) (Fin q) ℤ) 1 one_ne_zero hperiod
    (fun j => (Subtype.val : BoundedBooleanJet (Fin q) (j.val + 1) → Finset (Fin q)))
    (fun _ => Subtype.val_injective) (fun _ s => s.property) μ ν

theorem standardPhysicalJetMap_density_mass
    (g : EuclideanJetLayers U (fun j : Fin m => BoundedBooleanJet (Fin q) (j.val + 1)) → ℝ)
    (hg : Integrable g
      (Measure.pi (fun j => Measure.pi (fun _ : BoundedBooleanJet (Fin q) (j.val + 1) => ν j))))
    (hmass : (∫ y, g y ∂(Measure.pi (fun j =>
      Measure.pi (fun _ : BoundedBooleanJet (Fin q) (j.val + 1) => ν j)))) = 1) :
    Integrable (fun y => g (standardPhysicalJetMap U y)) μ ∧
      (∫ y, g (standardPhysicalJetMap U y) ∂μ) = 1 := by
  have h := standardPhysicalJetMap_measurePreserving U μ ν
  refine ⟨h.integrable_comp_of_integrable hg, ?_⟩
  have hg' : AEStronglyMeasurable g (Measure.map (standardPhysicalJetMap U) μ) := by
    rw [h.map_eq]
    exact hg.aestronglyMeasurable
  rw [← hmass]
  simpa only [h.map_eq] using (integral_map h.measurable.aemeasurable hg').symm

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial
open scoped BigOperators Classical

variable {X : Type*} {m q : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ)) (d : ℕ)
variable (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hm : ∀ j e, coefficients (p j) e ∈ U j)

noncomputable def physicalSingleSiteValue (w : X → ℝ) : EuclideanJetLayers U (fun _ => Unit) :=
  fun j _ => (euclideanSubspaceTorusEquiv (U j)).symm
    (QuotientAddGroup.mk' (subspaceArrayIntegerLattice Unit (U j))
      (fun _ => (d : ℝ)⁻¹ • eval w (restrictCoefficients (U j) (p j) (hm j))))

theorem physicalCubeEuclideanSample_site_reconstruction
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (v : X → (Unit ⊕ Fin q) → ℤ) :
    siteFromLowBooleanJets U ((euclideanJetEquiv U).symm (physicalCubeEuclideanSample U d p hm v)) =
      physicalCubeCoveredSample U d p hm v := by
  rw [physicalCubeEuclideanSample_frame U d p hp hm v]
  change siteFromLowBooleanJets U ((euclideanJetEquiv U).symm (euclideanJetEquiv U
    (coefficientBooleanJetTorusMap U (fun _ : Fin q => 0) (1 : Matrix (Fin q) (Fin q) ℤ)
      (fun j => (Subtype.val : BoundedBooleanJet (Fin q) (j.val + 1) → Finset (Fin q)))
      (affineCoefficientCoverSample U p hm d
        (fun k x => (standardPhysicalCubeFrame v (k, x) : ℝ)))))) = _
  rw [AddEquiv.symm_apply_apply, siteFromLowBooleanJets_coefficient]
  let D : Fin q → Fin q → ℤ := fun i j => if i = j then 1 else 0
  have hD : Matrix.of D = (1 : Matrix (Fin q) (Fin q) ℤ) := by
    ext i j
    simp [D, Matrix.one_apply]
  have h := coefficientCoverSample_sites U (fun _ : Fin q => 0) D d p hp hm
    (fun k x => (standardPhysicalCubeFrame v (k, x) : ℝ))
  rw [affineCoveredSiteSample_zero_base_physical, hD, physicalCubeRootDifferences_standard,
    standardPhysicalCubeOutput_frame] at h
  exact h

theorem coveredBooleanSiteValue_physical
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (v : X → (Unit ⊕ Fin q) → ℤ) (s : Finset (Fin q)) :
    coveredBooleanSiteValue U (physicalCubeEuclideanSample U d p hm v) s =
      physicalSingleSiteValue U d p hm (fun x => (physicalCubeVertexValue v s x : ℝ)) := by
  funext j t
  cases t
  rw [coveredBooleanSiteValue_eq_siteFromLow, physicalCubeEuclideanSample_site_reconstruction U d p hm hp v]
  rfl

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial
open scoped BigOperators Classical

variable {X : Type*} {m dim : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ)) (d : ℕ)
variable (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hm : ∀ j e, coefficients (p j) e ∈ U j)

theorem coveredRowsSiteValue_physical
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (v : X → (Unit ⊕ Fin dim) → ℤ) (s : Finset (Fin dim)) :
    coveredRowsSiteValue (fun j : Fin m => boundedBooleanJetRows (Fin dim) (j.val + 1)) U
      (physicalCubeRowSample U d (fun _ => Subtype.val) p hm v) s =
        physicalSingleSiteValue U d p hm (fun x => (physicalCubeVertexValue v s x : ℝ)) := by
  let P (O : Fin m → Type) [∀ j, Fintype (O j)]
      (rows : ∀ j, O j → Finset (Fin dim)) : Prop :=
    ∀ (v : X → (Unit ⊕ Fin dim) → ℤ) (s : Finset (Fin dim)) (j : Fin m),
      (∑ t : O j, (if rows j t ⊆ s then (1 : ℤ) else 0) •
        physicalCubeRowSample U d rows p hm v j t) =
          physicalSingleSiteValue U d p hm (fun x => (physicalCubeVertexValue v s x : ℝ)) j ()
  have hstd : P (fun j => BoundedBooleanJet (Fin dim) (j.val + 1)) (fun _ => Subtype.val) := by
    intro v s j
    have h := congrArg (fun y => y j ()) (coveredBooleanSiteValue_physical U d p hm hp v s)
    simpa only [coveredBooleanSiteValue, boundedBooleanReconstructionMatrix,
      physicalCubeRowSample_standard] using h
  have h := boundedBooleanJetRows_family_transport (fun j : Fin m => j.val + 1) P hstd
    (fun j => Finset.Subtype.fintype (boundedBooleanJetRows (Fin dim) (j.val + 1)))
  funext j t
  cases t
  exact h v s j

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.ShiftedMatrixCountError
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators Matrix

noncomputable def shiftedMatrixCountFactor (I J : Type*) [Fintype I] [Fintype J] : ℝ :=
  (4 * (Fintype.card J : ℝ) + 1) ^ Fintype.card I

theorem shiftedMatrixCountFactor_le_exp (I J : Type*) [Fintype I] [Fintype J] :
    shiftedMatrixCountFactor I J ≤
      Real.exp ((Fintype.card I : ℝ) * (4 * (Fintype.card J : ℝ) + 1)) := by
  unfold shiftedMatrixCountFactor
  calc
    _ ≤ (Real.exp (4 * (Fintype.card J : ℝ) + 1)) ^ Fintype.card I := by
      gcongr
      linarith [Real.add_one_le_exp (4 * (Fintype.card J : ℝ) + 1)]
    _ = _ := (Real.exp_nat_mul _ _).symm

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem shiftedMatrixGridProxy_integrable (M : Matrix I J ℤ) (s : I ↪ J)
    (hM : (M.submatrix id s).det ≠ 0) (a S : J → ℝ) (P : I → ℝ)
    (hS : ∀ j, 0 < S j) (hP : ∀ i, 0 < P i) (ha : ∀ j, |a j| ≤ S j)
    (hentry : ∀ i j, |normalizedIntegerColumns M S P i j| ≤ 1) :
    Integrable (coefficientGridProxy M s hM S P hS hP (shiftedUnitProfile a S)) Measure.count := by
  apply coefficientGridProxy_integrable M s hM S P hS hP _ (shiftedUnitProfile_support a S hS ha)
  exact mul_le_mul_of_nonneg_right
    (normalized_selected_split_norm_le M s S P zero_le_one hentry) (by norm_num : (0 : ℝ) ≤ 2)

theorem shiftedMatrixImage_count_error (M : Matrix I J ℤ) (s : I ↪ J)
    (hM : (M.submatrix id s).det ≠ 0) (a S : J → ℝ) (P : I → ℝ)
    (hS : ∀ j, 0 < S j) (hP : ∀ i, 0 < P i) (hP1 : ∀ i, 1 ≤ P i)
    (ha : ∀ j, |a j| ≤ S j) (hZ : 0 < shiftedSmoothProductMass a S)
    (hentry : ∀ i j, |normalizedIntegerColumns M S P i j| ≤ 1) {ε : ℝ}
    (he : ∀ v, |(∏ i, P i) *
      (((shiftedSmoothProductPMF a S hS hZ).map (fun z => M *ᵥ z)) v).toReal -
      coefficientImageMask M P (selectedCoefficientDensity M s hM S P hS hP (shiftedUnitProfile a S)) v| ≤ ε) :
    (∫ v, |(((shiftedSmoothProductPMF a S hS hZ).map (fun z => M *ᵥ z)) v).toReal -
      coefficientGridProxy M s hM S P hS hP (shiftedUnitProfile a S) v| ∂Measure.count) ≤
      shiftedMatrixCountFactor I J * ε := by
  let f := shiftedUnitProfile a S
  have hs := shiftedUnitProfile_support a S hS ha
  have hz : 0 < coefficientWeightSum f S := by rw [shiftedUnitProfile_mass]; exact hZ
  have hmap : coefficientImagePMF M f (shiftedUnitProfile_nonneg a S) S hS hs hz =
      (shiftedSmoothProductPMF a S hS hZ).map (fun z => M *ᵥ z) := by
    unfold coefficientImagePMF
    rw [coefficientPMF_shiftedUnitProfile a S hS hs hZ]
  have hnorm : ‖matrixSupCLM (normalizedIntegerColumns M S P)‖ ≤ (Fintype.card J : ℝ) := by
    simpa only [mul_one] using matrixSupCLM_norm_le _ zero_le_one hentry
  have hsplit := normalized_selected_split_norm_le M s S P zero_le_one hentry
  have hpoint : ∀ v, |(∏ i, P i) *
      (coefficientImagePMF M f (shiftedUnitProfile_nonneg a S) S hS hs hz v).toReal -
      coefficientImageMask M P (selectedCoefficientDensity M s hM S P hS hP f) v| ≤ ε := by
    simpa only [hmap] using he
  have h := coefficientImage_count_error M s hM S P hS hP hP1 f
    (shiftedUnitProfile_nonneg a S) hs hz (T := (Fintype.card J : ℝ) * 2)
    (by positivity) (mul_le_mul_of_nonneg_right hnorm (by norm_num))
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_right hsplit (by norm_num : (0 : ℝ) ≤ 2)) hpoint
  rw [hmap] at h
  simpa only [shiftedMatrixCountFactor,
    show 2 * ((Fintype.card J : ℝ) * 2) + 1 = 4 * (Fintype.card J : ℝ) + 1 by ring] using h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.FixedKernelDensityProjection
noncomputable section
namespace OAI


namespace Erdos3

theorem linearIndependent_of_fixed_kernel_period {O K₀ K : Type*}
    [Fintype O] [DecidableEq O] [Fintype K₀]
    (A₀ : Matrix O K₀ ℤ) (A : Matrix O K ℤ) (e : K₀ → K)
    (he : ∀ i k, A i (e k) = A₀ i k) {a : ℤ} (ha : a ≠ 0)
    (hperiod : integerScalarLattice O a ≤ A₀.mulVecLin.range) :
    LinearIndependent ℝ (fun i k => (A i k : ℝ)) := by
  classical
  obtain ⟨s, hs⟩ := integerPeriod_exists_pivot A₀ ha hperiod
  have hdet : ((A₀.submatrix id s).map (fun z => (z : ℝ))).det ≠ 0 := by
    rw [← Int.cast_det]
    exact_mod_cast hs
  let restrict : (K → ℝ) →ₗ[ℝ] (O → ℝ) :=
    { toFun := fun v j => v (e (s j))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrows := Matrix.linearIndependent_rows_of_det_ne_zero hdet
  change LinearIndependent ℝ (fun i j => (A₀ i (s j) : ℝ)) at hrows
  apply LinearIndependent.of_comp restrict
  simpa only [Function.comp_def, restrict, LinearMap.coe_mk, AddHom.coe_mk,
    he] using hrows

end Erdos3


namespace Erdos3.BooleanCubeKernel

open VectorPolynomial Polynomial
open scoped BigOperators

theorem exists_fixed_kernel_covered_projection (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {K₀ : Type*} [Fintype K₀]
    (root₀ : K₀ → ℤ) (difference₀ : Fin q → K₀ → ℤ)
    (a : ℤ) (_ha : a ≠ 0)
    (_hperiod : integerScalarLattice (Fin q) a ≤ (Matrix.of difference₀).mulVecLin.range)
    {P : ℝ} (_hP : 0 ≤ P) (_hK₀ : (Fintype.card K₀ : ℝ) ≤ P)
    (_hsite₀ : ∀ (s : Finset (Fin q)) k,
      |((affineSite root₀ difference₀ s (some k) : ℤ) : ℝ)| ≤ Real.exp P),
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ Real.exp ((P + A) ^ A) ∧
    ∀ {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {F : Type*} [Fintype F]
    (_hn : (Fintype.card I : ℝ) ≤ P)
    (_hd : (Fintype.card (Option K × I) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (root : K → ℤ) (difference : Fin q → K → ℤ)
    (e : K₀ → K) (_hroot : ∀ k, root (e k) = root₀ k)
    (_hdifference : ∀ i k, difference i (e k) = difference₀ i k)
    {L C : ℝ} (_hL : 0 ≤ L) (_hC : 0 ≤ C) (_hLP : L ≤ Real.exp P) (_hCP : C ≤ Real.exp P)
    (_hsite : ∀ (s : Finset (Fin q)) k, |((affineSite root difference s (some k) : ℤ) : ℝ)| ≤ L)
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ)
    (_hbound : ∀ a j d, d.degree ≤ j.val + 1 → ∀ t, |(frequency a j d t : ℝ)| ≤ C),
    ∃ b : F → ∀ j, Matrix (Finset (Fin q)) (J j) ℤ,
      (∀ a j s t, |(b a j s t : ℝ)| ≤ Real.exp ((P + A) ^ A)) ∧
    ∀ (c : F → ℂ) {B : ℝ} (_hB : 0 ≤ B) (_hBP : B ≤ Real.exp P)
    (_hcoefficients : (∑ a, ‖c a‖) ≤ B)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ)
    (_hsize : ∀ k, Real.exp ((P + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (Q : MvPolynomial (Option K × I) ℝ) (_hQ : Q.totalDegree ≤ 0)
    (test : Finset (Fin q) → (I → ℝ) → ℂ) (_htest : ∀ t v, ‖test t v‖ ≤ 1)
    (G : Finset (ColumnResiduePattern (Option K) I stride)) (_hG : G.Nonempty)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z)
    (_hwidth : ∀ z, ρ * H z.2 ≤ V z),
    ∃ hZ : 0 < ∑' x, selectedResidueSmoothWeight stride G V x,
    ‖(∑' z : Option K × I → ℤ, ((selectedResidueSmoothPMF stride G V hV hZ z).toReal : ℂ) *
        (layeredSiteWeight Q (fun s => affineSite root difference s) test (fun k j => (z (k, j) : ℝ)) *
          affineCubeFourierSum frequency p c (fun k j => (z (k, j) : ℝ)))) -
      (∑' z : Option K × I → ℤ, ((selectedResidueSmoothPMF stride G V hV hZ z).toReal : ℂ) *
        (layeredSiteWeight Q (fun s => affineSite root difference s) test (fun k j => (z (k, j) : ℝ)) *
          retainedSiteFourierSum U root difference frequency b c
            (affineCoveredSiteSample U root difference D p hm (fun k j => (z (k, j) : ℝ)))))‖ ≤ ε := by
  obtain ⟨A₀, _, hprojection⟩ := exists_affine_cube_fourier_projection m q
  obtain ⟨A₁, _, hcover⟩ := exists_fixed_kernel_site_fourier_projection m q
  obtain ⟨A, hA, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + Polynomial.C A₀) ^ A₀ + (X + Polynomial.C A₁) ^ A₁)
  refine ⟨A, hA, ?_⟩
  intro K₀ _ root₀ difference₀ a ha hperiod P hP hK₀ hsite₀
  have hsum : (P + A₀) ^ A₀ + (P + A₁) ^ A₁ ≤ (P + A) ^ A := by
    simpa [Polynomial.eval₂_pow] using hbudget P hP
  have hb₀ : (P + A₀) ^ A₀ ≤ (P + A) ^ A := by
    linarith [pow_nonneg (add_nonneg hP (Nat.cast_nonneg A₁)) A₁]
  have hb₁ : (P + A₁) ^ A₁ ≤ (P + A) ^ A := by
    linarith [pow_nonneg (add_nonneg hP (Nat.cast_nonneg A₀)) A₀]
  obtain ⟨D, hD, hDP, hrows⟩ := hcover root₀ difference₀ a ha hperiod hP hK₀ hsite₀
  refine ⟨D, hD, hDP.trans (Real.exp_le_exp.mpr hb₁), ?_⟩
  intro I K _ _ _ J _ F _ hn hd U root difference e hroot hdifference L C hL hC hLP hCP
    hsite frequency hbound
  have hlin := linearIndependent_of_fixed_kernel_period
    (Matrix.of difference₀) (Matrix.of difference) e hdifference ha hperiod
  obtain ⟨b, hb, heq⟩ := hrows root difference e hroot hdifference U frequency
    (fun a j d hd t => (hbound a j d hd t).trans hCP)
  refine ⟨b, fun a j s t => (hb a j s t).trans (Real.exp_le_exp.mpr hb₁), ?_⟩
  intro c B hB hBP hcoefficients p hp hm stride hs R S ρ ε hS hSP hρ hε hρP hεP
    hstride H hsize hrank hR Q hQ test htest G hG V hV hwidth
  obtain ⟨hZ, hproj⟩ := hprojection hP hn hd U root difference hlin hL hC hLP hCP hsite
    frequency hbound c hB hBP hcoefficients p hp hm stride hs hS hSP hρ hε hρP hεP
    hstride H (fun k => (Real.exp_le_exp.mpr hb₀).trans (hsize k)) hrank
    ((Real.exp_le_exp.mpr hb₀).trans hR) Q hQ test htest G hG V hV hwidth
  refine ⟨hZ, ?_⟩
  have hfun : affineCubeFourierProjection U root difference frequency p c =
      fun x => retainedSiteFourierSum U root difference frequency b c
        (affineCoveredSiteSample U root difference D p hm x) := funext (fun x => heq p hp hm c x)
  rw [hfun] at hproj
  exact hproj

end Erdos3.BooleanCubeKernel


namespace Erdos3.BooleanCubeKernel

open MeasureTheory VectorPolynomial
open scoped BigOperators

theorem selectedResidue_density_projection_error
    {I K F : Type*} [Fintype I] [Fintype K] [Fintype F] {m q : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (root : K → ℤ) (difference : Fin q → K → ℤ) (D : ℕ)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ)) (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ)
    (b : F → ∀ j, Matrix (Finset (Fin q)) (J j) ℤ) (c : F → ℂ)
    (test : Finset (Fin q) → (I → ℝ) → ℂ) (htest : ∀ s x, ‖test s x‖ ≤ 1)
    (base : I → ℤ) (modulus : I → ℕ)
    (T : Finset (ColumnResiduePattern (Option K) I modulus))
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T V z)
    (density : (Option K × I → ℤ) → ℝ)
    {η δ : ℝ} (hη : 0 ≤ η)
    (happrox : ∀ z ∈ rectangularWeightIndices 0 V 1,
      ‖(density z : ℂ) - affineCubeFourierSum frequency
        (fun j => VectorPolynomial.translate (fun i => (base i : ℝ)) (p j)) c (fun k i => (z (k, i) : ℝ))‖ ≤ η)
    (hprojection :
      ‖(∑' z, ((selectedResidueSmoothPMF modulus T V hV hZ z).toReal : ℂ) *
        (layeredSiteWeight 0 (fun s => affineSite root difference s)
          (fun s x => test s ((fun i => (base i : ℝ)) + x)) (fun k i => (z (k, i) : ℝ)) *
          affineCubeFourierSum frequency (fun j => VectorPolynomial.translate (fun i => (base i : ℝ)) (p j)) c
            (fun k i => (z (k, i) : ℝ)))) -
        (∑' z, ((selectedResidueSmoothPMF modulus T V hV hZ z).toReal : ℂ) *
          (layeredSiteWeight 0 (fun s => affineSite root difference s)
            (fun s x => test s ((fun i => (base i : ℝ)) + x)) (fun k i => (z (k, i) : ℝ)) *
            retainedSiteFourierSum U root difference frequency b c
              (affineCoveredSiteSample U root difference D
                (fun j => VectorPolynomial.translate (fun i => (base i : ℝ)) (p j))
                (fun j => coefficients_translate_mem (U j) (fun i => (base i : ℝ)) (p j) (hm j))
                (fun k i => (z (k, i) : ℝ)))))‖ ≤ δ)
    : ‖(∑' z, ((selectedResidueSmoothPMF modulus T V hV hZ z).toReal : ℂ) *
        (layeredSiteWeight 0 (fun s => affineSite root difference s)
          (fun s x => test s ((fun i => (base i : ℝ)) + x)) (fun k i => (z (k, i) : ℝ)) *
          (density z : ℂ))) -
      ∑' z, ((selectedResidueSmoothPMF modulus T V hV hZ z).toReal : ℂ) *
        physicalCubeCoveredTest U root difference D p hm frequency b c test
          (physicalCubeRootDifferences root (Matrix.of difference) base z)‖ ≤ η + δ := by
  let law := selectedResidueSmoothPMF modulus T V hV hZ
  let w := fun z : Option K × I → ℤ => layeredSiteWeight 0 (fun s => affineSite root difference s)
    (fun s x => test s ((fun i => (base i : ℝ)) + x)) (fun k i => (z (k, i) : ℝ))
  let fourier := fun z : Option K × I → ℤ => affineCubeFourierSum frequency
    (fun j => VectorPolynomial.translate (fun i => (base i : ℝ)) (p j)) c (fun k i => (z (k, i) : ℝ))
  let φ := physicalCubeCoveredTest U root difference D p hm frequency b c test
  let output := physicalCubeRootDifferences root (Matrix.of difference) base
  let projected := fun z : Option K × I → ℤ => w z *
    retainedSiteFourierSum U root difference frequency b c
      (affineCoveredSiteSample U root difference D
        (fun j => VectorPolynomial.translate (fun i => (base i : ℝ)) (p j))
        (fun j => coefficients_translate_mem (U j) (fun i => (base i : ℝ)) (p j) (hm j))
        (fun k i => (z (k, i) : ℝ)))
  have hfactor : projected = fun z => φ (output z) := by
    funext z
    exact physicalCubeCoveredTest_of_frame U root difference D p hm frequency b c test base z
  have hfirst : ‖(∑' z, ((law z).toReal : ℂ) * (w z * (density z : ℂ))) -
      ∑' z, ((law z).toReal : ℂ) * (w z * fourier z)‖ ≤ η :=
    selectedResidueSmoothPMF_approximation modulus T V hV hZ w (fun z => (density z : ℂ)) fourier hη
      (fun z _ => layeredSiteWeight_norm_le 0 _ _ (fun s x => htest s _) _) happrox
  have hp := hprojection
  change ‖(∑' z, ((law z).toReal : ℂ) * (w z * fourier z)) -
    ∑' z, ((law z).toReal : ℂ) * projected z‖ ≤ δ at hp
  rw [hfactor] at hp
  have hprojected : ‖(∑' z, ((law z).toReal : ℂ) * (w z * (density z : ℂ))) -
      ∑' z, ((law z).toReal : ℂ) * φ (output z)‖ ≤ η + δ :=
    (norm_sub_le_norm_sub_add_norm_sub _
      (∑' z, ((law z).toReal : ℂ) * (w z * fourier z)) _).trans (add_le_add hfirst hp)
  exact hprojected

end Erdos3.BooleanCubeKernel


namespace Erdos3.BooleanCubeKernel

open MeasureTheory VectorPolynomial
open scoped BigOperators

theorem exists_fixed_kernel_density_projection (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {K₀ : Type*} [Fintype K₀]
    (root₀ : K₀ → ℤ) (difference₀ : Fin q → K₀ → ℤ)
    (a : ℤ) (_ha : a ≠ 0)
    (_hperiod : integerScalarLattice (Fin q) a ≤ (Matrix.of difference₀).mulVecLin.range)
    {P : ℝ} (_hP : 0 ≤ P) (_hK₀ : (Fintype.card K₀ : ℝ) ≤ P)
    (_hsite₀ : ∀ (s : Finset (Fin q)) k,
      |((affineSite root₀ difference₀ s (some k) : ℤ) : ℝ)| ≤ Real.exp P),
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ Real.exp ((P + A) ^ A) ∧
    ∀ {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] {F : Type*} [Fintype F]
    (_hn : (Fintype.card I : ℝ) ≤ P) (_hd : (Fintype.card (Option K × I) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (root : K → ℤ) (difference : Fin q → K → ℤ)
    (e : K₀ → K) (_hroot : ∀ k, root (e k) = root₀ k)
    (_hdifference : ∀ i k, difference i (e k) = difference₀ i k)
    {L C : ℝ} (_hL : 0 ≤ L) (_hC : 0 ≤ C) (_hLP : L ≤ Real.exp P) (_hCP : C ≤ Real.exp P)
    (_hsite : ∀ (s : Finset (Fin q)) k, |((affineSite root difference s (some k) : ℤ) : ℝ)| ≤ L)
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ)
    (_hbound : ∀ a j d, d.degree ≤ j.val + 1 → ∀ t, |(frequency a j d t : ℝ)| ≤ C),
    ∃ b : F → ∀ j, Matrix (Finset (Fin q)) (J j) ℤ,
      (∀ a j s t, |(b a j s t : ℝ)| ≤ Real.exp ((P + A) ^ A)) ∧
    ∀ (c : F → ℂ) {B : ℝ} (_hB : 0 ≤ B) (_hBP : B ≤ Real.exp P)
    (_hcoefficients : (∑ a, ‖c a‖) ≤ B)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j) (base : I → ℤ)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ δ : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hρ : 0 < ρ) (_hδ : 0 < δ)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hδP : 1 / δ ≤ Real.exp P)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ) (_hsize : ∀ k, Real.exp ((P + A) ^ A) ≤ H k)
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) H R (U j) (p j))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (test : Finset (Fin q) → (I → ℝ) → ℂ) (_htest : ∀ s x, ‖test s x‖ ≤ 1)
    (T : Finset (ColumnResiduePattern (Option K) I stride)) (_hT : T.Nonempty)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z) (_hwidth : ∀ z, ρ * H z.2 ≤ V z)
    (density : CoefficientTorus (K := K) U → ℝ) {η : ℝ} (_hη : 0 ≤ η)
    (_happrox : ∀ x, ‖(density x : ℂ) - coefficientTorusFourierSum U frequency c x‖ ≤ η),
    let pa := fun j => translate (fun i => (base i : ℝ)) (p j)
    let hma := fun j => coefficients_translate_mem (U j) (fun i => (base i : ℝ)) (p j) (hm j)
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride T V z,
      ‖(∑' z, ((selectedResidueSmoothPMF stride T V hV hZ z).toReal : ℂ) *
        (physicalCubeSiteTest test (physicalCubeRootDifferences root (Matrix.of difference) base z) *
          (density (affineSampleCoefficientTorus U pa hma (fun k i => (z (k, i) : ℝ))) : ℂ))) -
        ∑' z, ((selectedResidueSmoothPMF stride T V hV hZ z).toReal : ℂ) *
          physicalCubeCoveredTest U root difference D p hm frequency b c test
            (physicalCubeRootDifferences root (Matrix.of difference) base z)‖ ≤ η + δ := by
  obtain ⟨A, hA, hprojection⟩ := exists_fixed_kernel_covered_projection m q
  refine ⟨A, hA, ?_⟩
  intro K₀ _ root₀ difference₀ a ha hperiod P hP hK₀ hsite₀
  obtain ⟨D, hD, hDP, hrows⟩ := hprojection root₀ difference₀ a ha hperiod hP hK₀ hsite₀
  refine ⟨D, hD, hDP, ?_⟩
  intro I K _ _ _ J _ F _ hn hd U root difference e hroot hdifference L C hL hC hLP hCP
    hsite frequency hbound
  obtain ⟨b, hb, hproj⟩ := hrows hn hd U root difference e hroot hdifference hL hC hLP hCP hsite
    frequency hbound
  refine ⟨b, hb, ?_⟩
  intro c B hB hBP hcoefficients p hp hm base stride hs R S ρ δ hS hSP hρ hδ hρP hδP
    hstride H hsize hrank hR test htest T hT V hV hwidth density η hη happrox
  let pa := fun j => translate (fun i => (base i : ℝ)) (p j)
  let hma := fun j => coefficients_translate_mem (U j) (fun i => (base i : ℝ)) (p j) (hm j)
  have hpa (j) : DegreeLE (1 : I → ℕ) (j.val + 1) (pa j) :=
    degreeLE_translate (1 : I → ℕ) (fun _ => by norm_num) _ (p j) (hp j)
  have hra (j) : HasLayerSamplingRank (j.val + 1) H R (U j) (pa j) :=
    (hasLayerSamplingRank_translate_iff (fun i => (base i : ℝ)) (j.val + 1) H R (U j) (p j) (hp j)).mpr (hrank j)
  obtain ⟨hZ, hproj⟩ := hproj c hB hBP hcoefficients pa hpa hma stride hs
    hS hSP hρ hδ hρP hδP hstride H hsize hra hR 0 (by simp)
    (fun s x => test s ((fun i => (base i : ℝ)) + x)) (fun s x => htest s _) T hT V hV hwidth
  refine ⟨hZ, ?_⟩
  have happ (z : Option K × I → ℤ) :
      ‖(density (affineSampleCoefficientTorus U pa hma (fun k i => (z (k, i) : ℝ))) : ℂ) -
        affineCubeFourierSum frequency pa c (fun k i => (z (k, i) : ℝ))‖ ≤ η := by
    simpa only [coefficientTorusFourierSum, coefficientTorusCharacter_sample U _ pa hpa hma,
      affineCubeFourierSum] using happrox (affineSampleCoefficientTorus U pa hma (fun k i => (z (k, i) : ℝ)))
  simpa only [layeredSiteWeight_physicalCube] using
    selectedResidue_density_projection_error U root difference D p hm frequency b c test htest base
      stride T V hV hZ (fun z => density (affineSampleCoefficientTorus U pa hma (fun k i => (z (k, i) : ℝ))))
      hη (fun z _ => happ z) hproj

end Erdos3.BooleanCubeKernel

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ShiftedProductTestError
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

theorem shiftedSmoothSamples_count_integral (a S : ℝ) (hS : 0 < S) :
    (∫ k : ℤ, smoothProbabilityProfile (((k : ℝ) - a) / S) ∂Measure.count) =
      shiftedSmoothSampleSum a S := by
  have hi := count_integrable_of_zero_off_finset (sampledWeightIndices a S 1)
    (fun k : ℤ => smoothProbabilityProfile (((k : ℝ) - a) / S))
    (sampledWeight_zero_off_indices smoothProbabilityProfile hS smoothProbabilityProfile_zero_outside)
  simpa only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul,
    shiftedSmoothSampleSum] using integral_countable hi

theorem shiftedSmoothSamples_center_l1 (a b S : ℝ) (hS : 1 ≤ S) :
    (∫ k : ℤ, |smoothProbabilityProfile (((k : ℝ) - a) / S) -
      smoothProbabilityProfile (((k : ℝ) - b) / S)| ∂Measure.count) ≤
      6 * S * ((probabilityProfileLipschitz : ℝ) * (|a - b| / S)) := by
  classical
  have hS0 : 0 < S := zero_lt_one.trans_le hS
  let U := sampledWeightIndices a S 1 ∪ sampledWeightIndices b S 1
  have ha (k : ℤ) (hk : k ∉ U) : smoothProbabilityProfile (((k : ℝ) - a) / S) = 0 :=
    sampledWeight_zero_off_indices smoothProbabilityProfile hS0 smoothProbabilityProfile_zero_outside
      k (fun h => hk (Finset.mem_union_left _ h))
  have hb (k : ℤ) (hk : k ∉ U) : smoothProbabilityProfile (((k : ℝ) - b) / S) = 0 :=
    sampledWeight_zero_off_indices smoothProbabilityProfile hS0 smoothProbabilityProfile_zero_outside
      k (fun h => hk (Finset.mem_union_right _ h))
  have hc : (U.card : ℝ) ≤ 6 * S := by
    have hu : (U.card : ℝ) ≤ (sampledWeightIndices a S 1).card +
        ((sampledWeightIndices b S 1).card : ℝ) := by
      exact_mod_cast Finset.card_union_le (sampledWeightIndices a S 1) (sampledWeightIndices b S 1)
    have hca := sampledWeightIndices_card_le a S 1 hS0.le zero_le_one
    have hcb := sampledWeightIndices_card_le b S 1 hS0.le zero_le_one
    linarith
  have he (k : ℤ) : |smoothProbabilityProfile (((k : ℝ) - a) / S) -
      smoothProbabilityProfile (((k : ℝ) - b) / S)| ≤
      (probabilityProfileLipschitz : ℝ) * (|a - b| / S) := by
    have h := smoothProbabilityProfile_lipschitz.norm_sub_le
      (((k : ℝ) - a) / S) (((k : ℝ) - b) / S)
    have hid : ((k : ℝ) - a) / S - ((k : ℝ) - b) / S = (b - a) / S := by ring
    simpa only [Real.norm_eq_abs, hid, abs_div, abs_of_pos hS0, abs_sub_comm b a] using h
  exact (count_density_l1_le_card U _ _ ha hb (fun k _ => he k)).trans
    (mul_le_mul_of_nonneg_right hc (by positivity))

theorem shiftedSmoothCoefficientPMF_center_l1 (a b S : ℝ) (hS : 0 < S)
    (hZa : 0 < shiftedSmoothSampleSum a S) (hZb : 0 < shiftedSmoothSampleSum b S)
    (hlarge : 8 * (probabilityProfileLipschitz : ℝ) ≤ S) :
    (∫ k : ℤ, |(shiftedSmoothCoefficientPMF a S hS hZa k).toReal -
      (shiftedSmoothCoefficientPMF b S hS hZb k).toReal| ∂Measure.count) ≤
      24 * (probabilityProfileLipschitz : ℝ) * |a - b| / S := by
  have hS1 : 1 ≤ S := by linarith [probabilityProfileLipschitz_one_le]
  have hi (c : ℝ) := count_integrable_of_zero_off_finset (sampledWeightIndices c S 1)
    (fun k : ℤ => smoothProbabilityProfile (((k : ℝ) - c) / S))
    (sampledWeight_zero_off_indices smoothProbabilityProfile hS smoothProbabilityProfile_zero_outside)
  have h := normalized_density_l1 Measure.count _ _ (hi a) (hi b)
    (fun _ => (smoothProbabilityProfile_range _).1)
    (by rw [shiftedSmoothSamples_count_integral a S hS]; exact hZa)
    (by rw [shiftedSmoothSamples_count_integral b S hS]; exact hZb)
  rw [shiftedSmoothSamples_count_integral a S hS, shiftedSmoothSamples_count_integral b S hS] at h
  simp only [shiftedSmoothCoefficientPMF_apply]
  apply h.trans
  have hr : S / shiftedSmoothSampleSum a S ≤ 2 :=
    (div_le_iff₀ hZa).mpr (by linarith [(shiftedSmoothSampleSum_bounds a hlarge).1])
  calc
    _ ≤ 2 * (6 * S * ((probabilityProfileLipschitz : ℝ) * (|a - b| / S))) /
        shiftedSmoothSampleSum a S :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (shiftedSmoothSamples_center_l1 a b S hS1) (by norm_num)) hZa.le
    _ = 12 * (S / shiftedSmoothSampleSum a S) *
        ((probabilityProfileLipschitz : ℝ) * (|a - b| / S)) := by ring
    _ ≤ 12 * 2 * ((probabilityProfileLipschitz : ℝ) * (|a - b| / S)) := by
      gcongr
    _ = _ := by ring

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

variable {X Y : Type*} [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]
  [Countable Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

theorem pmf_image_complex_sum_eq_count_integral (p : PMF X) (f : X → Y)
    (φ : Y → ℂ) {B : ℝ} (hb : ∀ y, ‖φ y‖ ≤ B) :
    (∑' x, ((p x).toReal : ℂ) * φ (f x)) =
      ∫ y, (((p.map f) y).toReal : ℂ) * φ y ∂Measure.count := by
  have hi : Integrable (fun x => φ (f x)) p.toMeasure :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable B
      (ae_of_all _ (fun x => hb (f x)))
  calc
    _ = ∫ x, φ (f x) ∂p.toMeasure := by
      simpa only [Complex.real_smul] using (p.integral_eq_tsum (fun x => φ (f x)) hi).symm
    _ = ∫ y, φ y ∂(p.map f).toMeasure := by
      rw [← PMF.toMeasure_map f p (measurable_of_countable f)]
      exact (integral_map (measurable_of_countable f).aemeasurable
        (measurable_of_countable φ).aestronglyMeasurable).symm
    _ = _ := by
      rw [pmf_realDensity_count]
      exact realDensityMeasure_integral_complex Measure.count _ (measurable_of_countable _)
        (fun _ => ENNReal.toReal_nonneg) φ

theorem pmf_image_count_test_error (p : PMF X) (f : X → Y) (g : Y → ℝ)
    (hg : Integrable g Measure.count) {ε B : ℝ} (hB : 0 ≤ B)
    (he : (∫ y, |((p.map f) y).toReal - g y| ∂Measure.count) ≤ ε)
    (φ : Y → ℂ) (hb : ∀ y, ‖φ y‖ ≤ B) :
    ‖(∑' x, ((p x).toReal : ℂ) * φ (f x)) -
      ∫ y, (g y : ℂ) * φ y ∂Measure.count‖ ≤ B * ε := by
  rw [pmf_image_complex_sum_eq_count_integral p f φ hb]
  exact (density_bounded_complex_test_error Measure.count _ _ (pmf_real_integrable (p.map f)) hg
    φ (measurable_of_countable φ) hb).trans (mul_le_mul_of_nonneg_left he hB)

theorem pmf_projected_count_test_error (p : PMF X) (f : X → Y) (g : Y → ℝ)
    (hg : Integrable g Measure.count) (F : X → ℂ) (φ : Y → ℂ)
    {δ ε B Z : ℝ} (hB : 0 ≤ B) (hZ : 0 < Z) (hb : ∀ y, ‖φ y‖ ≤ B)
    (hprojection : ‖(∑' x, ((p x).toReal : ℂ) * F x) -
      ∑' x, ((p x).toReal : ℂ) * φ (f x)‖ ≤ δ)
    (he : (∫ y, |((p.map f) y).toReal - g y| ∂Measure.count) ≤ ε) :
    ‖(∑' x, ((p x).toReal : ℂ) * F x) / (Z : ℂ) -
      (∫ y, (g y : ℂ) * φ y ∂Measure.count) / (Z : ℂ)‖ ≤ (δ + B * ε) / Z := by
  have ht := pmf_image_count_test_error p f g hg hB he φ hb
  have h := (norm_sub_le_norm_sub_add_norm_sub (∑' x, ((p x).toReal : ℂ) * F x)
    (∑' x, ((p x).toReal : ℂ) * φ (f x))
    (∫ y, (g y : ℂ) * φ y ∂Measure.count)).trans (add_le_add hprojection ht)
  rw [← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ]
  exact div_le_div_of_nonneg_right h hZ.le

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

theorem shiftedSmoothProductMass_pos_of_large {I : Type*} [Fintype I]
    (a S : I → ℝ) (hS : ∀ i, 8 * (probabilityProfileLipschitz : ℝ) ≤ S i) :
    0 < shiftedSmoothProductMass a S := by
  rw [shiftedSmoothProductMass_eq_prod a S (fun i => smoothSamplingScale_pos (hS i))]
  exact Finset.prod_pos (fun i _ => shiftedSmoothSampleSum_pos (a i) (hS i))

theorem shiftedSmoothProductPMF_zero {I : Type*} [Fintype I]
    (S : I → ℝ) (hS : ∀ i, 0 < S i) (hZ : 0 < shiftedSmoothProductMass 0 S) :
    shiftedSmoothProductPMF 0 S hS hZ = smoothProductPMF S hS := by
  have hz (z : I → ℤ) : rectangularLatticePoint 0 S z = fun i => (z i : ℝ) / S i := by
    funext i
    change ((z i : ℝ) - 0) / S i = (z i : ℝ) / S i
    rw [sub_zero]
  ext z
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  simp only [shiftedSmoothProductPMF_toReal, smoothProductPMF, realWeightPMF_apply,
    shiftedSmoothProductMass, rectangularWeight, hz]

theorem shiftedSmoothProductPMF_center_l1 {I : Type*} [Fintype I]
    (a b S : I → ℝ) (hS : ∀ i, 0 < S i)
    (hZa : 0 < shiftedSmoothProductMass a S) (hZb : 0 < shiftedSmoothProductMass b S)
    (hlarge : ∀ i, 8 * (probabilityProfileLipschitz : ℝ) ≤ S i) :
    (∫ z, |(shiftedSmoothProductPMF a S hS hZa z).toReal -
      (shiftedSmoothProductPMF b S hS hZb z).toReal| ∂Measure.count) ≤
      24 * (probabilityProfileLipschitz : ℝ) * ∑ i, |a i - b i| / S i := by
  classical
  let pa := fun i => shiftedSmoothCoefficientPMF (a i) (S i) (hS i)
    (shiftedSmoothProductMass_coordinate_pos a S hS hZa i)
  let pb := fun i => shiftedSmoothCoefficientPMF (b i) (S i) (hS i)
    (shiftedSmoothProductMass_coordinate_pos b S hS hZb i)
  have h := tensor_density_l1_le_sum (fun _ : I => (Measure.count : Measure ℤ))
    (fun i k => (pa i k).toReal) (fun i k => (pb i k).toReal)
    (fun i => pmf_real_integrable (pa i)) (fun i => pmf_real_integrable (pb i))
    (fun _ _ => ENNReal.toReal_nonneg) (fun _ _ => ENNReal.toReal_nonneg)
    (fun i => pmf_real_integral_count (pa i)) (fun i => pmf_real_integral_count (pb i))
  rw [pi_count_measure] at h
  simp only [shiftedSmoothProductPMF_eq_independent, independentProductPMF_toReal]
  apply h.trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simpa only [mul_div_assoc] using shiftedSmoothCoefficientPMF_center_l1 (a i) (b i) (S i)
    (hS i) (shiftedSmoothProductMass_coordinate_pos a S hS hZa i)
    (shiftedSmoothProductMass_coordinate_pos b S hS hZb i) (hlarge i)

theorem shiftedSmoothProductPMF_center_test {I : Type*} [Fintype I]
    (a b S : I → ℝ) (hS : ∀ i, 0 < S i)
    (hZa : 0 < shiftedSmoothProductMass a S) (hZb : 0 < shiftedSmoothProductMass b S)
    (hlarge : ∀ i, 8 * (probabilityProfileLipschitz : ℝ) ≤ S i)
    (φ : (I → ℤ) → ℂ) {B : ℝ} (hB : 0 ≤ B) (hφ : ∀ z, ‖φ z‖ ≤ B) :
    ‖(∑' z, ((shiftedSmoothProductPMF a S hS hZa z).toReal : ℂ) * φ z) -
      ∑' z, ((shiftedSmoothProductPMF b S hS hZb z).toReal : ℂ) * φ z‖ ≤
      B * (24 * (probabilityProfileLipschitz : ℝ) * ∑ i, |a i - b i| / S i) := by
  have h := pmf_image_count_test_error (shiftedSmoothProductPMF a S hS hZa) id
    (fun z => (shiftedSmoothProductPMF b S hS hZb z).toReal)
    (pmf_real_integrable _) hB
    (by simpa only [PMF.map_id] using shiftedSmoothProductPMF_center_l1 a b S hS hZa hZb hlarge) φ hφ
  have hq := pmf_image_complex_sum_eq_count_integral (shiftedSmoothProductPMF b S hS hZb) id φ hφ
  simp only [id_eq, PMF.map_id] at h hq
  rwa [← hq] at h

theorem shiftedSmoothProductPMF_recenter_test {I : Type*} [Fintype I]
    (a S : I → ℝ) (hS : ∀ i, 0 < S i) (hZa : 0 < shiftedSmoothProductMass a S)
    (hlarge : ∀ i, 8 * (probabilityProfileLipschitz : ℝ) ≤ S i)
    (φ : (I → ℤ) → ℂ) {B : ℝ} (hB : 0 ≤ B) (hφ : ∀ z, ‖φ z‖ ≤ B) :
    ‖(∑' z, ((shiftedSmoothProductPMF a S hS hZa z).toReal : ℂ) * φ z) -
      ∑' z, ((smoothProductPMF S hS z).toReal : ℂ) * φ z‖ ≤
      B * (24 * (probabilityProfileLipschitz : ℝ) * ∑ i, |a i| / S i) := by
  have hZb := shiftedSmoothProductMass_pos_of_large (0 : I → ℝ) S hlarge
  have h := shiftedSmoothProductPMF_center_test a 0 S hS hZa hZb hlarge φ hB hφ
  simpa only [shiftedSmoothProductPMF_zero, Pi.zero_apply, sub_zero] using h

end Erdos3

end

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory VectorPolynomial
open scoped BigOperators

theorem selectedResidue_covered_reconstruction_comparison
    {I K F : Type*} [Fintype I] [Fintype K] [Fintype F] {m q : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (root : K → ℤ) (difference : Fin q → K → ℤ) (D : ℕ)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ)) (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ)
    (b : F → ∀ j, Matrix (Finset (Fin q)) (J j) ℤ) (c : F → ℂ)
    (test : Finset (Fin q) → (I → ℝ) → ℂ) (htest : ∀ s x, ‖test s x‖ ≤ 1)
    (base : I → ℤ) (modulus : I → ℕ)
    (T : Finset (ColumnResiduePattern (Option K) I modulus))
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T V z)
    (density : (Option K × I → ℤ) → ℝ)
    {Y : Type*} [Countable Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (index : (Option K × I → ℤ) → Y) (reconstruct : Y → I → (Unit ⊕ Fin q) → ℤ)
    (houtput : ∀ z, reconstruct (index z) = physicalCubeRootDifferences root (Matrix.of difference) base z)
    (proxy : Y → ℝ) (hg : Integrable proxy Measure.count)
    {η δ ε Z : ℝ} (hη : 0 ≤ η) (hZnorm : 0 < Z)
    (happrox : ∀ z ∈ rectangularWeightIndices 0 V 1,
      ‖(density z : ℂ) - affineCubeFourierSum frequency
        (fun j => translate (fun i => (base i : ℝ)) (p j)) c (fun k i => (z (k, i) : ℝ))‖ ≤ η)
    (hprojection :
      ‖(∑' z, ((selectedResidueSmoothPMF modulus T V hV hZ z).toReal : ℂ) *
        (layeredSiteWeight 0 (fun s => affineSite root difference s)
          (fun s x => test s ((fun i => (base i : ℝ)) + x)) (fun k i => (z (k, i) : ℝ)) *
          affineCubeFourierSum frequency (fun j => translate (fun i => (base i : ℝ)) (p j)) c
            (fun k i => (z (k, i) : ℝ)))) -
        (∑' z, ((selectedResidueSmoothPMF modulus T V hV hZ z).toReal : ℂ) *
          (layeredSiteWeight 0 (fun s => affineSite root difference s)
            (fun s x => test s ((fun i => (base i : ℝ)) + x)) (fun k i => (z (k, i) : ℝ)) *
            retainedSiteFourierSum U root difference frequency b c
              (affineCoveredSiteSample U root difference D
                (fun j => translate (fun i => (base i : ℝ)) (p j))
                (fun j => coefficients_translate_mem (U j) (fun i => (base i : ℝ)) (p j) (hm j))
                (fun k i => (z (k, i) : ℝ)))))‖ ≤ δ)
    (himage : (∫ v, |(((selectedResidueSmoothPMF modulus T V hV hZ).map index) v).toReal - proxy v|
        ∂Measure.count) ≤ ε) :
    ‖(∑' z, ((selectedResidueSmoothPMF modulus T V hV hZ z).toReal : ℂ) *
        (layeredSiteWeight 0 (fun s => affineSite root difference s)
          (fun s x => test s ((fun i => (base i : ℝ)) + x)) (fun k i => (z (k, i) : ℝ)) *
          (density z : ℂ))) / (Z : ℂ) -
      (∫ v, (proxy v : ℂ) * physicalCubeCoveredTest U root difference D p hm frequency b c test (reconstruct v)
        ∂Measure.count) / (Z : ℂ)‖ ≤ (η + δ + (∑ a, ‖c a‖) * ε) / Z := by
  let law := selectedResidueSmoothPMF modulus T V hV hZ
  let w := fun z : Option K × I → ℤ => layeredSiteWeight 0 (fun s => affineSite root difference s)
    (fun s x => test s ((fun i => (base i : ℝ)) + x)) (fun k i => (z (k, i) : ℝ))
  let φ := physicalCubeCoveredTest U root difference D p hm frequency b c test
  let output := physicalCubeRootDifferences root (Matrix.of difference) base
  have hprojected : ‖(∑' z, ((law z).toReal : ℂ) * (w z * (density z : ℂ))) -
      ∑' z, ((law z).toReal : ℂ) * φ (output z)‖ ≤ η + δ :=
    selectedResidue_density_projection_error U root difference D p hm frequency b c test htest
      base modulus T V hV hZ density hη happrox hprojection
  have hindexed : ‖(∑' z, ((law z).toReal : ℂ) * (w z * (density z : ℂ))) -
      ∑' z, ((law z).toReal : ℂ) * φ (reconstruct (index z))‖ ≤ η + δ := by
    simpa only [houtput] using hprojected
  exact pmf_projected_count_test_error law index proxy hg (fun z => w z * (density z : ℂ))
    (fun y => φ (reconstruct y))
    (Finset.sum_nonneg (fun a _ => norm_nonneg (c a))) hZnorm
    (fun y => physicalCubeCoveredTest_norm_le U root difference D p hm frequency b c test htest (reconstruct y))
    hindexed himage

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators Matrix

variable {K X : Type*} [Fintype K] [Fintype X]
variable {I : X → Type*} [∀ x, Fintype (I x)]

theorem shiftedSmoothProductPMF_matrix_image (a S : K × X → ℝ)
    (hS : ∀ z, 0 < S z) (hZ : 0 < shiftedSmoothProductMass a S)
    (M : ∀ x, Matrix (I x) K ℤ) :
    (shiftedSmoothProductPMF a S hS hZ).map (fun z x => M x *ᵥ (fun k => z (k, x))) =
      dependentProductPMF (fun x =>
        (shiftedSmoothProductPMF (fun k => a (k, x)) (fun k => S (k, x))
          (fun k => hS (k, x)) (shiftedSmoothProductMass_slice_pos a S hS hZ x)).map
            (fun z => M x *ᵥ z)) := by
  have hm : (fun z x => M x *ᵥ (fun k => z (k, x))) =
      (fun z x => M x *ᵥ z x) ∘ spatialCoordinateArrayEquiv K X := rfl
  rw [hm, ← PMF.map_comp, shiftedSmoothProductPMF_grouped,
    dependentProductPMF_map]

variable [DecidableEq K] [∀ x, DecidableEq (I x)]

theorem shiftedProductImage_count_error (M : ∀ x, Matrix (I x) K ℤ) (s : ∀ x, I x ↪ K)
    (hM : ∀ x, ((M x).submatrix id (s x)).det ≠ 0)
    (a S : K × X → ℝ) (P : ∀ x, I x → ℝ)
    (hS : ∀ z, 0 < S z) (hP : ∀ x i, 0 < P x i) (hP1 : ∀ x i, 1 ≤ P x i)
    (ha : ∀ z, |a z| ≤ S z) (hZ : 0 < shiftedSmoothProductMass a S)
    (hentry : ∀ x i k, |normalizedIntegerColumns (M x) (fun k => S (k, x)) (P x) i k| ≤ 1)
    (ε : X → ℝ)
    (he : ∀ x v, |(∏ i, P x i) *
        (((shiftedSmoothProductPMF (fun k => a (k, x)) (fun k => S (k, x))
          (fun k => hS (k, x)) (shiftedSmoothProductMass_slice_pos a S hS hZ x)).map
            (fun z => M x *ᵥ z)) v).toReal -
        coefficientImageMask (M x) (P x)
          (selectedCoefficientDensity (M x) (s x) (hM x) (fun k => S (k, x)) (P x)
            (fun k => hS (k, x)) (hP x) (shiftedUnitProfile (fun k => a (k, x)) (fun k => S (k, x)))) v| ≤ ε x)
    (hsmall : (∑ x, shiftedMatrixCountFactor (I x) K * ε x) ≤ 1) :
    (∫ v, |(((shiftedSmoothProductPMF a S hS hZ).map
        (fun z x => M x *ᵥ (fun k => z (k, x)))) v).toReal -
      ∏ x, coefficientGridProxy (M x) (s x) (hM x) (fun k => S (k, x)) (P x)
        (fun k => hS (k, x)) (hP x) (shiftedUnitProfile (fun k => a (k, x)) (fun k => S (k, x))) (v x)|
      ∂Measure.count) ≤ 2 * ∑ x, shiftedMatrixCountFactor (I x) K * ε x := by
  let p := fun x =>
    (shiftedSmoothProductPMF (fun k => a (k, x)) (fun k => S (k, x))
      (fun k => hS (k, x)) (shiftedSmoothProductMass_slice_pos a S hS hZ x)).map (fun z => M x *ᵥ z)
  let g := fun x => coefficientGridProxy (M x) (s x) (hM x) (fun k => S (k, x)) (P x)
    (fun k => hS (k, x)) (hP x) (shiftedUnitProfile (fun k => a (k, x)) (fun k => S (k, x)))
  have hg (x) : Integrable (g x) Measure.count :=
    shiftedMatrixGridProxy_integrable (M x) (s x) (hM x) _ _ (P x)
      (fun k => hS (k, x)) (hP x) (fun k => ha (k, x)) (hentry x)
  have hg0 (x) (v) : 0 ≤ g x v := coefficientGridProxy_nonneg (M x) (s x) (hM x)
    _ _ (fun k => hS (k, x)) (hP x) _ (shiftedUnitProfile_nonneg _ _) v
  have herr (x) : (∫ v, |(p x v).toReal - g x v| ∂Measure.count) ≤ shiftedMatrixCountFactor (I x) K * ε x :=
    shiftedMatrixImage_count_error (M x) (s x) (hM x) _ _ (P x)
      (fun k => hS (k, x)) (hP x) (hP1 x) (fun k => ha (k, x))
      (shiftedSmoothProductMass_slice_pos a S hS hZ x) (hentry x) (he x)
  have h := tensor_density_l1_le_twice_sum (fun x => (Measure.count : Measure (I x → ℤ)))
    (fun x v => (p x v).toReal) g (fun x => pmf_real_integrable (p x)) hg
    (fun _ _ => ENNReal.toReal_nonneg) hg0 (fun x => pmf_real_integral_count (p x))
    (fun x => shiftedMatrixCountFactor (I x) K * ε x) herr hsmall
  rw [pi_count_measure] at h
  simpa only [shiftedSmoothProductPMF_matrix_image, dependentProductPMF_apply, ENNReal.toReal_prod] using h

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators Matrix

variable {K X : Type*} [Fintype K] [DecidableEq K] [Fintype X]
variable {I : X → Type*} [∀ x, Fintype (I x)] [∀ x, DecidableEq (I x)]

noncomputable def shiftedProductGridProxy (M : ∀ x, Matrix (I x) K ℤ) (s : ∀ x, I x ↪ K)
    (hM : ∀ x, ((M x).submatrix id (s x)).det ≠ 0)
    (a S : K × X → ℝ) (P : ∀ x, I x → ℝ)
    (hS : ∀ z, 0 < S z) (hP : ∀ x i, 0 < P x i) (v : ∀ x, I x → ℤ) : ℝ :=
  ∏ x, coefficientGridProxy (M x) (s x) (hM x) (fun k => S (k, x)) (P x)
    (fun k => hS (k, x)) (hP x) (shiftedUnitProfile (fun k => a (k, x)) (fun k => S (k, x))) (v x)

theorem shiftedProductGridProxy_integrable (M : ∀ x, Matrix (I x) K ℤ) (s : ∀ x, I x ↪ K)
    (hM : ∀ x, ((M x).submatrix id (s x)).det ≠ 0)
    (a S : K × X → ℝ) (P : ∀ x, I x → ℝ)
    (hS : ∀ z, 0 < S z) (hP : ∀ x i, 0 < P x i)
    (ha : ∀ z, |a z| ≤ S z)
    (hentry : ∀ x i k, |normalizedIntegerColumns (M x) (fun k => S (k, x)) (P x) i k| ≤ 1) :
    Integrable (shiftedProductGridProxy M s hM a S P hS hP) Measure.count := by
  rw [← pi_count_measure]
  exact Integrable.fintype_prod_dep (fun x => shiftedMatrixGridProxy_integrable
    (M x) (s x) (hM x) _ _ (P x) (fun k => hS (k, x)) (hP x)
      (fun k => ha (k, x)) (hentry x))

theorem shiftedProduct_test_error (M : ∀ x, Matrix (I x) K ℤ) (s : ∀ x, I x ↪ K)
    (hM : ∀ x, ((M x).submatrix id (s x)).det ≠ 0)
    (a S : K × X → ℝ) (P : ∀ x, I x → ℝ)
    (hS : ∀ z, 0 < S z) (hP : ∀ x i, 0 < P x i) (hP1 : ∀ x i, 1 ≤ P x i)
    (ha : ∀ z, |a z| ≤ S z) (hZ : 0 < shiftedSmoothProductMass a S)
    (hentry : ∀ x i k, |normalizedIntegerColumns (M x) (fun k => S (k, x)) (P x) i k| ≤ 1)
    (ε : X → ℝ)
    (he : ∀ x v, |(∏ i, P x i) *
        (((shiftedSmoothProductPMF (fun k => a (k, x)) (fun k => S (k, x))
          (fun k => hS (k, x)) (shiftedSmoothProductMass_slice_pos a S hS hZ x)).map
            (fun z => M x *ᵥ z)) v).toReal -
        coefficientImageMask (M x) (P x)
          (selectedCoefficientDensity (M x) (s x) (hM x) (fun k => S (k, x)) (P x)
            (fun k => hS (k, x)) (hP x) (shiftedUnitProfile (fun k => a (k, x)) (fun k => S (k, x)))) v| ≤ ε x)
    (hsmall : (∑ x, shiftedMatrixCountFactor (I x) K * ε x) ≤ 1)
    (φ : (∀ x, I x → ℤ) → ℂ) {B : ℝ} (hB : 0 ≤ B) (hφ : ∀ v, ‖φ v‖ ≤ B) :
    ‖(∑' z, ((shiftedSmoothProductPMF a S hS hZ z).toReal : ℂ) *
      φ (fun x => M x *ᵥ (fun k => z (k, x)))) -
      ∫ v, (shiftedProductGridProxy M s hM a S P hS hP v : ℂ) * φ v ∂Measure.count‖ ≤
      B * (2 * ∑ x, shiftedMatrixCountFactor (I x) K * ε x) := by
  exact pmf_image_count_test_error (shiftedSmoothProductPMF a S hS hZ)
    (fun z x => M x *ᵥ (fun k => z (k, x))) _
    (shiftedProductGridProxy_integrable M s hM a S P hS hP ha hentry) hB
    (shiftedProductImage_count_error M s hM a S P hS hP hP1 ha hZ hentry ε he hsmall) φ hφ

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PhysicalAmbientVolumeRatio
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators Matrix

def centeredPhysicalCubeMap {K X α : Type*} [Fintype K]
    (root : K → ℤ) (D : Matrix α K ℤ) (z : Option K × X → ℤ) : X → (Unit ⊕ α) → ℤ :=
  fun d => physicalCubeCoefficient root D *ᵥ (fun k => z (k, d))

theorem centeredPhysicalCubeMap_eq {K X α : Type*} [Fintype K]
    (root : K → ℤ) (D : Matrix α K ℤ) :
    centeredPhysicalCubeMap (X := X) root D = physicalCubeRootDifferences root D 0 := by
  funext z d i
  cases i <;> simp only [centeredPhysicalCubeMap, physicalCubeRootDifferences,
    physicalCubeOffset, Pi.zero_apply, zero_add, Matrix.mulVec, dotProduct]

noncomputable def centeredPhysicalCubeWindow {K X α : Type*}
    [Fintype K] [Fintype X] [Fintype α]
    (root : K → ℤ) (D : Matrix α K ℤ) (Q : Option K × X → ℝ) : Finset (X → (Unit ⊕ α) → ℤ) :=
  (rectangularWeightIndices 0 Q 1).image (centeredPhysicalCubeMap root D)

theorem centeredPhysicalCubeMap_mem_window {K X α : Type*}
    [Fintype K] [Fintype X] [Fintype α]
    (root : K → ℤ) (D : Matrix α K ℤ) (Q : Option K × X → ℝ)
    (z : Option K × X → ℤ) (hz : z ∈ rectangularWeightIndices 0 Q 1) :
    centeredPhysicalCubeMap root D z ∈ centeredPhysicalCubeWindow root D Q := by
  classical
  exact Finset.mem_image.mpr ⟨z, hz, rfl⟩

theorem spatialStarVertex_root_sum {K α : Type*} [Fintype K]
    (root : K → ℤ) (D : Matrix α K ℤ) {W : ℝ} (hW : 0 ≤ W)
    (hroot : (∑ k, |(root k : ℝ)|) ≤ W)
    (hD : ∀ i, (∑ k, |(D i k : ℝ)|) ≤ W) (i : Unit ⊕ α) :
    (∑ k, |(integerAffineCube root D (spatialStarVertex i) k : ℝ)|) ≤ 2 * W := by
  cases i with
  | inl i =>
    simpa only [spatialStarVertex, Sum.elim_inl, integerAffineCube, Finset.sum_empty,
      add_zero] using hroot.trans (by linarith : W ≤ 2 * W)
  | inr i =>
    simp only [spatialStarVertex, Sum.elim_inr, integerAffineCube, Finset.sum_singleton, Int.cast_add]
    calc
      _ ≤ ∑ k, (|(root k : ℝ)| + |(D i k : ℝ)|) :=
        Finset.sum_le_sum (fun _ _ => abs_add_le _ _)
      _ = (∑ k, |(root k : ℝ)|) + ∑ k, |(D i k : ℝ)| := Finset.sum_add_distrib
      _ ≤ 2 * W := by linarith [hD i]

theorem centeredPhysicalCubeWindow_star_bound {K X α : Type*}
    [Fintype K] [Fintype X] [Fintype α]
    (root : K → ℤ) (D : Matrix α K ℤ) (Q : Option K × X → ℝ) (H T : X → ℝ)
    {W : ℝ} (hW : 0 ≤ W) (hH : ∀ d, 0 < H d) (hT : ∀ d, 0 ≤ T d)
    (hscale : ∀ d, H d = (1 + W) * T d)
    (hQ : ∀ d, (fun k => Q (k, d)) = physicalSpatialInputScale K (H d) (T d))
    (hroot : (∑ k, |(root k : ℝ)|) ≤ W)
    (hD : ∀ i, (∑ k, |(D i k : ℝ)|) ≤ W)
    (v : X → (Unit ⊕ α) → ℤ) (hv : v ∈ centeredPhysicalCubeWindow root D Q) :
    ∀ d i, |((spatialStar (v d) i : ℤ) : ℝ) / H d| ≤ 3 := by
  classical
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
  intro d i
  have hb := integerPhysicalSite_abs_bound (integerAffineCube root D (spatialStarVertex i)) Q z
    (rectangularWeightIndices_zero_bound Q hz) d
  have hq0 : Q (none, d) = H d := congrFun (hQ d) none
  have hqs (k : K) : Q (some k, d) = T d := congrFun (hQ d) (some k)
  simp only [physicalSiteWidth, hq0, hqs, ← Finset.sum_mul] at hb
  have hs := mul_le_mul_of_nonneg_right (spatialStarVertex_root_sum root D hW hroot hD i) (hT d)
  have hbound : |(integerPhysicalSite (integerAffineCube root D (spatialStarVertex i)) z d : ℝ)| ≤
      3 * H d := by nlinarith [hscale d, hT d]
  rw [centeredPhysicalCubeMap_eq, physicalCubeRootDifferences_star]
  simpa only [jointIntegerPhysicalSite, zero_add, abs_div, abs_of_pos (hH d)] using
    (div_le_iff₀ (hH d)).mpr hbound

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators

theorem spatialStarWindow_card {X α : Type*} [Fintype X] [Fintype α]
    (S : Finset (X → (Unit ⊕ α) → ℤ)) (H : X → ℝ) (hH : ∀ d, 1 ≤ H d)
    (hs : ∀ v ∈ S, ∀ d i, |((spatialStar (v d) i : ℤ) : ℝ) / H d| ≤ 3) :
    (S.card : ℝ) ≤ 7 ^ Fintype.card (X × (Unit ⊕ α)) * (∏ d, ∏ _i : Unit ⊕ α, H d) := by
  classical
  let : DecidableEq (X × (Unit ⊕ α)) := Classical.decEq _
  let F : (X → (Unit ⊕ α) → ℤ) → (X × (Unit ⊕ α) → ℤ) :=
    fun v z => spatialStar (v z.1) z.2
  have hinj : Function.Injective F := by
    intro v w h
    funext d
    have he : spatialStar (v d) = spatialStar (w d) := funext (fun i => congrFun h (d, i))
    have hu := congrArg spatialUnstar he
    simpa only [spatialUnstar_star] using hu
  have hinto : S.image F ⊆ rectangularWeightIndices 0 (fun z : X × (Unit ⊕ α) => H z.1) 3 := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    apply Fintype.mem_piFinset.mpr
    intro z
    have hp : 0 < H z.1 := zero_lt_one.trans_le (hH z.1)
    have hb : |((F v z : ℤ) : ℝ)| ≤ H z.1 * 3 := by
      have h := hs v hv z.1 z.2
      rw [abs_div, abs_of_pos hp, div_le_iff₀ hp] at h
      simpa only [F, mul_comm] using h
    change F v z ∈ sampledWeightIndices 0 (H z.1) 3
    simp only [sampledWeightIndices, zero_sub, zero_add, Finset.mem_Icc]
    exact ⟨Int.ceil_le.mpr (abs_le.mp hb).1, Int.le_floor.mpr (abs_le.mp hb).2⟩
  have hc : S.card ≤ (rectangularWeightIndices 0 (fun z : X × (Unit ⊕ α) => H z.1) 3).card := by
    rw [← Finset.card_image_of_injective S hinj]
    exact Finset.card_le_card hinto
  apply (Nat.cast_le.mpr hc).trans
  simpa only [show 2 * (3 : ℝ) + 1 = 7 by norm_num, Fintype.prod_prod_type] using
    rectangularWeightIndices_card_le (0 : X × (Unit ⊕ α) → ℝ)
      (fun z => H z.1) (fun z => hH z.1) (by norm_num : (0 : ℝ) ≤ 3)

theorem physicalSpatial_uniform_volume {X α : Type*} [Fintype X] [Fintype α]
    (H T : X → ℝ) {W L : ℝ} (hL : L ≠ 0) (hscale : ∀ d, H d = (1 + W) * T d) :
    (∏ d, ∏ _i : Unit ⊕ α, H d) =
      (((1 + W) / L) ^ Fintype.card α) ^ Fintype.card X *
        ∏ d, ∏ i, physicalSpatialOutputScale α (H d) (T d) L i := by
  have hrow (d) : (∏ _i : Unit ⊕ α, H d) =
      ((1 + W) / L) ^ Fintype.card α * ∏ i, physicalSpatialOutputScale α (H d) (T d) L i := by
    simp only [Fintype.prod_sum_type, physicalSpatialOutputScale, Sum.elim_inl, Sum.elim_inr,
      Finset.prod_const, Finset.card_univ, Fintype.card_unique, pow_one]
    have he : (1 + W) / L * (L * T d) = H d := by rw [hscale d]; field_simp
    rw [mul_left_comm _ (H d), ← mul_pow, he]
    simp only [Fintype.card_sum, Fintype.card_unique, pow_add, pow_one]
  simp_rw [hrow]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ]

theorem spatialStarWindow_card_anisotropic {X α : Type*} [Fintype X] [Fintype α]
    (S : Finset (X → (Unit ⊕ α) → ℤ)) (H T : X → ℝ) {W L : ℝ}
    (hH : ∀ d, 1 ≤ H d) (hL : L ≠ 0) (hscale : ∀ d, H d = (1 + W) * T d)
    (hs : ∀ v ∈ S, ∀ d i, |((spatialStar (v d) i : ℤ) : ℝ) / H d| ≤ 3) :
    (S.card : ℝ) ≤
      (7 ^ Fintype.card (X × (Unit ⊕ α)) * (((1 + W) / L) ^ Fintype.card α) ^ Fintype.card X) *
        ∏ d, ∏ i, physicalSpatialOutputScale α (H d) (T d) L i := by
  have h := spatialStarWindow_card S H hH hs
  rw [physicalSpatial_uniform_volume H T hL hscale, ← mul_assoc] at h
  exact h

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators Classical

theorem physicalSpatial_ambient_volume_ratio {X : Type*} [Fintype X]
    (dim : ℕ) (N H T : X → ℝ) {W L : ℝ}
    (hL : 0 < L) (hH : ∀ x, 0 < H x) (hT : ∀ x, 0 < T x)
    (hscale : ∀ x, H x = (1 + W) * T x) :
    (∏ x, N x) ^ (dim + 1) /
        (∏ x, ∏ i, physicalSpatialOutputScale (Fin dim) (H x) (T x) L i) =
      (∏ x, (N x / H x) ^ (dim + 1)) * (((1 + W) / L) ^ dim) ^ Fintype.card X := by
  have hvolume : 0 < ∏ x, ∏ i, physicalSpatialOutputScale (Fin dim) (H x) (T x) L i :=
    Finset.prod_pos (fun x _ => Finset.prod_pos (fun i _ => physicalSpatialOutputScale_pos
      (Fin dim) (hH x) (hT x) hL i))
  have hbase : (∏ x, H x) ^ (dim + 1) ≠ 0 :=
    (pow_pos (Finset.prod_pos (fun x _ => hH x)) _).ne'
  have hvol := physicalSpatial_uniform_volume (α := Fin dim) H T hL.ne' hscale
  have hvol' : (∏ x, H x) ^ (dim + 1) =
      (((1 + W) / L) ^ dim) ^ Fintype.card X *
        (∏ x, ∏ i, physicalSpatialOutputScale (Fin dim) (H x) (T x) L i) := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_sum, Fintype.card_unique,
      Fintype.card_fin, Nat.add_comm 1 dim, ← Finset.prod_pow] using hvol
  have hratio : (∏ x, (N x / H x) ^ (dim + 1)) =
      (∏ x, N x) ^ (dim + 1) / (∏ x, H x) ^ (dim + 1) := by
    rw [Finset.prod_pow, Finset.prod_div_distrib, div_pow]
  rw [hratio]
  apply (div_eq_iff hvolume.ne').2
  rw [mul_assoc, ← hvol', div_mul_cancel₀ _ hbase]

theorem trimmedSpatial_ambient_volume_ratio {X : Type*} [Fintype X]
    (dim : ℕ) (N q : X → ℕ) {W τ L : ℝ}
    (hW : 0 ≤ W) (hτ : 0 < τ) (hL : 0 < L) (hN : ∀ x, 0 < N x) (hq : ∀ x, 0 < q x) :
    (∏ x, (N x : ℝ)) ^ (dim + 1) /
        (∏ x, ∏ i, physicalSpatialOutputScale (Fin dim) (trimmedSpatialRootScale τ N q x)
          (trimmedSpatialSlopeScale W τ N q x) L i) =
      (∏ x, (8 * (q x : ℝ) / τ) ^ (dim + 1)) * (((1 + W) / L) ^ dim) ^ Fintype.card X := by
  have hscales (x : X) := trimmedSpatial_scales_pos hW hτ N q x (hN x) (hq x)
  rw [physicalSpatial_ambient_volume_ratio dim (fun x => (N x : ℝ))
    (trimmedSpatialRootScale τ N q) (trimmedSpatialSlopeScale W τ N q) hL
    (fun x => (hscales x).1) (fun x => (hscales x).2) (trimmedSpatial_scale_ratio (τ := τ) hW N q)]
  congr 1
  apply Finset.prod_congr rfl
  intro x _
  congr 1
  have hn : (N x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hN x).ne'
  have hq' : (q x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hq x).ne'
  unfold trimmedSpatialRootScale
  field_simp [hn, hq', hτ.ne']

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PreparedModularProductivityPrecision
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def positiveProjectionAccuracy (p : ℝ) : ℝ := Real.exp (-(2 * p + 4))

noncomputable def positiveSpatialAccuracy (q : ℕ) (p b : ℝ) : ℝ :=
  Real.exp (-(b + 3 * p + (q + 1) * (4 * p + 5) + 4))

theorem positiveComparisonAccuracy_spec (q : ℕ) (p b : ℝ) :
    0 < positiveProjectionAccuracy p ∧ 0 < positiveSpatialAccuracy q p b ∧
    (positiveProjectionAccuracy p)⁻¹ = Real.exp (2 * p + 4) ∧
    (positiveSpatialAccuracy q p b)⁻¹ = Real.exp (b + 3 * p + (q + 1) * (4 * p + 5) + 4) := by
  refine ⟨Real.exp_pos _, Real.exp_pos _, ?_, ?_⟩ <;>
    simp only [positiveProjectionAccuracy, positiveSpatialAccuracy, Real.exp_neg, inv_inv]

theorem positiveComparison_error_budget {X K : Type*} [Fintype X] [Fintype K]
    (q : ℕ) {p b cap Z : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b)
    (hX : (Fintype.card X : ℝ) ≤ p) (hK : (Fintype.card K : ℝ) ≤ p)
    (hcap : cap ≤ Real.exp b) (hZ : 0 < Z) (hZi : Z⁻¹ ≤ Real.exp p) :
    (∑ _x : X, shiftedMatrixCountFactor (Unit ⊕ Fin q) (Option K) * positiveSpatialAccuracy q p b) ≤ 1 ∧
    (2 * positiveProjectionAccuracy p + positiveProjectionAccuracy p + cap *
      (2 * ∑ _x : X, shiftedMatrixCountFactor (Unit ⊕ Fin q) (Option K) * positiveSpatialAccuracy q p b)) / Z ≤
      Real.exp (-p) := by
  let L : ℝ := (q + 1) * (4 * p + 5)
  let S := ∑ _x : X, shiftedMatrixCountFactor (Unit ⊕ Fin q) (Option K) * positiveSpatialAccuracy q p b
  have hF : shiftedMatrixCountFactor (Unit ⊕ Fin q) (Option K) ≤ Real.exp L := by
    apply (shiftedMatrixCountFactor_le_exp (Unit ⊕ Fin q) (Option K)).trans
    apply Real.exp_le_exp.mpr
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_option,
      Nat.cast_add, Nat.cast_one]
    dsimp [L]
    nlinarith [Nat.cast_nonneg (α := ℝ) q]
  have hXe : (Fintype.card X : ℝ) ≤ Real.exp p := hX.trans (by linarith [Real.add_one_le_exp p])
  have hS : S ≤ Real.exp (-(b + 2 * p + 4)) := by
    calc
      S = (Fintype.card X : ℝ) * shiftedMatrixCountFactor (Unit ⊕ Fin q) (Option K) *
          positiveSpatialAccuracy q p b := by simp [S, mul_assoc]
      _ ≤ Real.exp p * Real.exp L * positiveSpatialAccuracy q p b := by
        apply mul_le_mul_of_nonneg_right _ (le_of_lt (positiveComparisonAccuracy_spec q p b).2.1)
        exact mul_le_mul hXe hF (by unfold shiftedMatrixCountFactor; positivity) (Real.exp_nonneg p)
      _ = Real.exp (-(b + 2 * p + 4)) := by
        unfold positiveSpatialAccuracy
        simp only [← Real.exp_add]
        congr 1
        dsimp [L]
        ring
  have hS0 : 0 ≤ S := by dsimp [S, shiftedMatrixCountFactor, positiveSpatialAccuracy]; positivity
  have hs : cap * (2 * S) ≤ 2 * positiveProjectionAccuracy p := by
    calc
      _ ≤ Real.exp b * (2 * Real.exp (-(b + 2 * p + 4))) :=
        mul_le_mul hcap (mul_le_mul_of_nonneg_left hS (by norm_num)) (by positivity) (Real.exp_nonneg b)
      _ = 2 * positiveProjectionAccuracy p := by
        rw [show Real.exp b * (2 * Real.exp (-(b + 2 * p + 4))) =
          2 * (Real.exp b * Real.exp (-(b + 2 * p + 4))) by ring, ← Real.exp_add]
        congr 2
        ring
  refine ⟨hS.trans (Real.exp_le_one_iff.mpr (by linarith)), ?_⟩
  change (2 * positiveProjectionAccuracy p + positiveProjectionAccuracy p + cap * (2 * S)) / Z ≤ _
  calc
    _ ≤ (5 * positiveProjectionAccuracy p) / Z := div_le_div_of_nonneg_right (by linarith) hZ.le
    _ ≤ 5 * positiveProjectionAccuracy p * Real.exp p := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hZi (by unfold positiveProjectionAccuracy; positivity)
    _ = 5 * Real.exp (-(p + 4)) := by
      rw [mul_assoc, positiveProjectionAccuracy, ← Real.exp_add]
      congr 2
      ring
    _ ≤ Real.exp 4 * Real.exp (-(p + 4)) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (4 : ℝ)]) (Real.exp_nonneg _)
    _ = Real.exp (-p) := by rw [← Real.exp_add]; congr 1; ring

end Erdos3

end

section

namespace Erdos3

private theorem productivity_exp_eight : (256 : ℝ) ≤ Real.exp 8 := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h 8
  norm_num [← Real.exp_nat_mul] at hp ⊢
  exact hp

theorem preparedModularProductivity_precision {Pprod Pphysical gainLog gain : ℝ}
    (d : ℕ) (hg : 0 ≤ gainLog)
    (hprod : gainLog + 8 ≤ Pprod)
    (hphysical : gainLog + (d : ℝ) + 8 ≤ Pphysical)
    (hgain : Real.exp (-gainLog) ≤ gain) :
    Real.exp (-Pprod) ≤ gain / 16 ∧
      12 * positiveProjectionAccuracy Pprod +
        2 * (d : ℝ) * Real.exp (-Pphysical) ≤ gain / 8 := by
  have he : 0 < Real.exp (-gainLog) := Real.exp_pos _
  have hshift : Real.exp (-(gainLog + 8)) ≤ Real.exp (-gainLog) / 256 := by
    rw [neg_add, Real.exp_add, Real.exp_neg (8 : ℝ), ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left he.le (by norm_num) productivity_exp_eight
  have hprodExp : Real.exp (-Pprod) ≤ Real.exp (-gainLog) / 256 :=
    (Real.exp_le_exp.mpr (neg_le_neg hprod)).trans hshift
  have haccuracy : positiveProjectionAccuracy Pprod ≤ Real.exp (-Pprod) := by
    apply Real.exp_le_exp.mpr
    linarith only [hg, hprod]
  have hd : (d : ℝ) ≤ Real.exp d := by linarith [Real.add_one_le_exp (d : ℝ)]
  have hspatial : (d : ℝ) * Real.exp (-Pphysical) ≤ Real.exp (-gainLog) / 256 := by
    calc
      _ ≤ Real.exp d * Real.exp (-(gainLog + (d : ℝ) + 8)) :=
        mul_le_mul hd (Real.exp_le_exp.mpr (neg_le_neg hphysical))
          (Real.exp_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (-(gainLog + 8)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := hshift
  constructor
  · linarith
  · linarith

theorem preparedModularProductivity_physical_precision
    {Q Pk Qstride gainLog : ℝ} (m d : ℕ)
    (hPk : 0 ≤ Pk) (hstride : 0 ≤ Qstride) (hGainQ : gainLog ≤ Q) :
    gainLog + (d : ℝ) + 8 ≤ Q + Pk + Qstride + d + (m + 1 : ℕ) + 8 := by
  have hm : (0 : ℝ) ≤ (m + 1 : ℕ) := Nat.cast_nonneg _
  linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AnisotropicSpatialLaw
noncomputable section
namespace OAI

section

namespace Erdos3

open BooleanCubeKernel

noncomputable def anisotropicSpatialScale (I : Type*) (A R : ℝ) : Unit ⊕ I → ℝ :=
  Sum.elim (fun _ => A) (fun _ => R)

theorem anisotropicSpatialScale_pos (I : Type*) {A R : ℝ} (hA : 0 < A) (hR : 0 < R) :
    ∀ i, 0 < anisotropicSpatialScale I A R i := by
  rintro (i | i)
  · exact hA
  · exact hR

theorem anisotropicSpatialScale_physicalPivot {I J : Type*} (s : I ↪ J) (A R : ℝ) :
    (fun i => physicalSpatialInputScale J A R (physicalCubePivotIndex s i)) =
      anisotropicSpatialScale I A R := by
  funext i
  cases i <;> rfl

theorem selectedFullSpatial_anisotropic_scale {I J N : Type*} [Fintype I]
    (s : I ↪ J) (A R : ℝ) (Q : N → ℝ) :
    Sum.elim (anisotropicSpatialScale I A R) (Sum.elim (fun _ : UnselectedColumn s => R) Q) =
      Sum.elim (anisotropicSpatialScale J A R) Q ∘ selectedFullSpatialColumnEquiv s N := by
  funext k
  cases k with
  | inl k => cases k <;> rfl
  | inr k => cases k <;> rfl

noncomputable def anisotropicSpatialOutputLaw {I J N : Type*}
    [Fintype I] [Fintype J] [Fintype N]
    (root : J → ℤ) (D : Matrix I J ℤ) (C : Matrix (Unit ⊕ I) N ℤ)
    (A R : ℝ) (Q : N → ℝ) (hA : 0 < A) (hR : 0 < R) (hQ : ∀ j, 0 < Q j) :
    PMF ((Unit ⊕ I) → ℤ) :=
  smoothMatrixImagePMF (Matrix.fromCols (rootDifferenceMatrix root D) C)
    (Sum.elim (anisotropicSpatialScale J A R) Q)
    (fun j => Sum.rec (anisotropicSpatialScale_pos J hA hR) hQ j)

theorem smoothSelectedSpatial_anisotropic_law {I J N : Type*}
    [Fintype I] [Fintype J] [Fintype N]
    (root : J → ℤ) (D : Matrix I J ℤ) (s : I ↪ J) (C : Matrix (Unit ⊕ I) N ℤ)
    {A R : ℝ} (hA : 0 < A) (hR : 0 < R) (Q : N → ℝ) (hQ : ∀ j, 0 < Q j) :
    smoothIntegerImagePMF (selectedSpatialPivot root D s)
      (Matrix.fromCols (selectedSpatialFreeColumns root D s) C)
      (anisotropicSpatialScale I A R) (Sum.elim (fun _ : UnselectedColumn s => R) Q)
      (anisotropicSpatialScale_pos I hA hR) (fun j => Sum.rec (fun _ => hR) hQ j) =
      anisotropicSpatialOutputLaw root D C A R Q hA hR hQ := by
  rw [smoothIntegerImagePMF_eq_matrix, selectedFullSpatial_fromCols]
  simpa only [← selectedFullSpatial_anisotropic_scale s A R Q, anisotropicSpatialOutputLaw] using
    (smoothMatrixImagePMF_reindex (Matrix.fromCols (rootDifferenceMatrix root D) C)
    (selectedFullSpatialColumnEquiv s N) (Sum.elim (anisotropicSpatialScale J A R) Q)
    (fun j => Sum.rec (anisotropicSpatialScale_pos J hA hR) hQ j))

noncomputable def anisotropicSpatialKernelDensity {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (s : I ↪ J) (root : J → ℤ) (D : Matrix I J ℤ)
    (hp : (selectedSpatialPivot root D s).det ≠ 0)
    (A R L : ℝ) (hA : 0 < A) (hR : 0 < R) (hL : 0 < L) : ((Unit ⊕ I) → ℝ) → ℝ :=
  normalizedFiberDensity (selectedSpatialPivot root D s) hp (selectedSpatialFreeColumns root D s)
    (anisotropicSpatialScale I A R) (physicalSpatialOutputScale I A R L) (fun _ => R)
    (anisotropicSpatialScale_pos I hA hR) (physicalSpatialOutputScale_pos I hA hR hL)
    (smoothSplitProfile (UnselectedColumn s) (Unit ⊕ I))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NormalizedTwistCellSelection
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

noncomputable def fiberComplexMean {X R : Type*} [Fintype X] [DecidableEq R]
    (p : FiniteProbabilityWeights X) (F : X → R) (r : R) (f : X → ℂ) : ℂ :=
  p.complexMean (fun x => if F x = r then f x else 0)

theorem sum_fiberComplexMean_on {X R : Type*} [Fintype X] [DecidableEq R]
    (p : FiniteProbabilityWeights X) (F : X → R) (S : Finset R) (f : X → ℂ) :
    (∑ r ∈ S, p.fiberComplexMean F r f) = p.complexMean (fun x => if F x ∈ S then f x else 0) := by
  unfold fiberComplexMean complexMean
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.mul_sum]
  by_cases h : F x ∈ S <;> simp [eq_comm, h]

theorem mass_mul_condition_complexMean {X : Type*} [Fintype X] [DecidableEq X]
    (p : FiniteProbabilityWeights X) (G : Finset X) (hG : 0 < p.mass G) (f : X → ℂ) :
    (p.mass G : ℂ) * (p.condition G hG).complexMean f =
      p.complexMean (fun x => if x ∈ G then f x else 0) := by
  have h := p.mass_mul_condition_correlation G hG f (fun _ => 1)
  simpa only [correlation, complexMean, finiteMask_apply, star_one, mul_one] using h

theorem fiberComplexMean_eq_condition {X R : Type*} [Fintype X] [DecidableEq X] [DecidableEq R]
    (p : FiniteProbabilityWeights X) (F : X → R) (r : R) (f : X → ℂ)
    (hG : 0 < p.mass (Finset.univ.filter (fun x => F x = r))) :
    p.fiberComplexMean F r f =
      (p.mass (Finset.univ.filter (fun x => F x = r)) : ℂ) *
        (p.condition (Finset.univ.filter (fun x => F x = r)) hG).complexMean f := by
  rw [p.mass_mul_condition_complexMean]
  simp only [fiberComplexMean, Finset.mem_filter, Finset.mem_univ, true_and]

theorem sum_condition_complexMean_on {X R : Type*} [Fintype X] [DecidableEq X] [DecidableEq R]
    (p : FiniteProbabilityWeights X) (F : X → R) (S : Finset R)
    (hS : ∀ r ∈ S, 0 < p.mass (Finset.univ.filter (fun x => F x = r))) (f : X → ℂ) :
    (∑ r : S, (p.mass (Finset.univ.filter (fun x => F x = r.val)) : ℂ) *
      (p.condition (Finset.univ.filter (fun x => F x = r.val)) (hS r.val r.property)).complexMean f) =
        p.complexMean (fun x => if F x ∈ S then f x else 0) := by
  calc
    _ = ∑ r : S, p.fiberComplexMean F r.val f := by
      apply Finset.sum_congr rfl
      intro r _
      exact (p.fiberComplexMean_eq_condition F r.val f (hS r.val r.property)).symm
    _ = ∑ r ∈ S, p.fiberComplexMean F r f :=
      Finset.sum_coe_sort S (fun r => p.fiberComplexMean F r f)
    _ = _ := p.sum_fiberComplexMean_on F S f

theorem retained_condition_mixture_error {X R : Type*} [Fintype X] [DecidableEq X] [DecidableEq R]
    (p : FiniteProbabilityWeights X) (F : X → R) (S : Finset R)
    (hS : ∀ r ∈ S, 0 < p.mass (Finset.univ.filter (fun x => F x = r)))
    (f : X → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖p.complexMean f -
      ∑ r : S, (p.mass (Finset.univ.filter (fun x => F x = r.val)) : ℂ) *
        (p.condition (Finset.univ.filter (fun x => F x = r.val)) (hS r.val r.property)).complexMean f‖ ≤
      p.mass (Finset.univ.filter (fun x => F x ∉ S)) := by
  rw [p.sum_condition_complexMean_on F S hS f]
  have h := p.norm_complexMean_remove_set_le_mass (Finset.univ.filter (fun x => F x ∉ S)) f hf
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and, ite_not] using h

theorem sum_fiber_masses_le_one {X R : Type*} [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]
    (p : FiniteProbabilityWeights X) (F : X → R) (S : Finset R) :
    (∑ r : S, p.mass (Finset.univ.filter (fun x => F x = r.val))) ≤ 1 := by
  calc
    _ = ∑ r : S, (p.fiberLaw F).weight r.val := by
      apply Finset.sum_congr rfl
      intro r _
      rw [p.fiberLaw_weight_eq_mass]
    _ = (p.fiberLaw F).mass S := Finset.sum_coe_sort S (fun r => (p.fiberLaw F).weight r)
    _ ≤ 1 := (p.fiberLaw F).mass_le_one S

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

theorem ofPositiveWeights_condition_embedding_complexMean {X Y : Type*}
    [Fintype X] [Fintype Y] [DecidableEq X]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (htotal : 0 < ∑ x, w x)
    (e : Y ↪ X) (hchild : 0 < ∑ y, w (e y))
    (hG : 0 < (ofPositiveWeights w hw htotal).mass (finiteEmbeddingRange e)) (f : X → ℂ) :
    ((ofPositiveWeights w hw htotal).condition (finiteEmbeddingRange e) hG).complexMean f =
      (ofPositiveWeights (fun y => w (e y)) (fun y => hw (e y)) hchild).complexMean
        (fun y => f (e y)) := by
  have hraw : 0 < ∑ x ∈ finiteEmbeddingRange e, w x := by
    rw [sum_finiteEmbeddingRange]
    exact hchild
  change (conditionPositiveWeights w hw htotal (finiteEmbeddingRange e) hraw).complexMean f = _
  rw [ofPositiveWeights_complexMean]
  have hratio : (conditionPositiveWeights w hw htotal (finiteEmbeddingRange e) hraw).complexMean f =
      (∑ x ∈ finiteEmbeddingRange e, (w x : ℂ) * f x) /
        ((∑ x ∈ finiteEmbeddingRange e, w x : ℝ) : ℂ) := by
    simp only [complexMean, conditionPositiveWeights_weight, Complex.ofReal_div,
      div_mul_eq_mul_div, ← Finset.sum_div]
    congr 1
    simp [restrictedWeight, apply_ite, ite_mul]
  rw [hratio, sum_finiteEmbeddingRange, sum_finiteEmbeddingRange]

theorem ofPositiveWeights_embedded_fiber_complexMean {X Y R : Type*}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq R]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (htotal : 0 < ∑ x, w x)
    (F : X → R) (r : R) (e : Y ↪ X)
    (hcell : finiteEmbeddingRange e = Finset.univ.filter (fun x => F x = r))
    (hchild : 0 < ∑ y, w (e y)) (f : X → ℂ) :
    ((ofPositiveWeights w hw htotal).mass (Finset.univ.filter (fun x => F x = r)) : ℂ) *
      (ofPositiveWeights (fun y => w (e y)) (fun y => hw (e y)) hchild).complexMean
        (fun y => f (e y)) = (ofPositiveWeights w hw htotal).fiberComplexMean F r f := by
  have hG : 0 < (ofPositiveWeights w hw htotal).mass (finiteEmbeddingRange e) := by
    rw [ofPositiveWeights_mass, sum_finiteEmbeddingRange]
    exact div_pos hchild htotal
  rw [← ofPositiveWeights_condition_embedding_complexMean w hw htotal e hchild hG f,
    ← hcell, mass_mul_condition_complexMean]
  rw [hcell]
  simp only [fiberComplexMean, Finset.mem_filter, Finset.mem_univ, true_and]

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators Classical

variable {X C : Type*} [Fintype X] [DecidableEq X]
  [Fintype C] [DecidableEq C] [Nonempty C]

theorem exists_large_correlating_fiber (p : FiniteProbabilityWeights X)
    (cell : X → C) (f : X → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hbias : δ ≤ ‖p.complexMean f‖) :
    ∃ (c : C) (hc : 0 < p.mass (Finset.univ.filter (fun x => cell x = c))),
      δ / (2 * Fintype.card C) ≤ p.mass (Finset.univ.filter (fun x => cell x = c)) ∧
      δ / 2 ≤ ‖(p.condition (Finset.univ.filter (fun x => cell x = c)) hc).complexMean f‖ := by
  let mass := fun c => p.mass (Finset.univ.filter (fun x => cell x = c))
  let term := fun c => p.fiberComplexMean cell c f
  have hmass : (∑ c, mass c) = 1 := by
    simpa only [mass, ← p.fiberLaw_weight_eq_mass cell] using (p.fiberLaw cell).total
  have hsum : (∑ c, term c) = p.complexMean f := by
    simpa only [term, Finset.mem_univ, ite_true] using
      p.sum_fiberComplexMean_on cell Finset.univ f
  have hcap (c : C) : ‖term c‖ ≤ mass c := by
    apply (p.norm_complexMean_le_mean_norm _).trans
    dsimp only [mass]
    rw [← p.mean_indicator (Finset.univ.filter (fun x => cell x = c))]
    apply p.mean_mono
    intro x
    by_cases hx : cell x = c
    · simpa only [Finset.mem_filter, Finset.mem_univ, true_and, hx, ite_true] using hf x
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hx, ite_false, norm_zero, le_refl]
  have hcard : (0 : ℝ) < Fintype.card C := Nat.cast_pos.mpr Fintype.card_pos
  have hscore : δ / (2 * Fintype.card C) ≤
      𝔼 c, (‖term c‖ - δ / 2 * mass c) := by
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_sub_distrib, ← Finset.mul_sum, hmass, mul_one]
    have hn := (norm_sum_le _ _).trans' (hsum.symm ▸ hbias)
    apply (le_div_iff₀ hcard).mpr
    have he : δ / (2 * Fintype.card C) * Fintype.card C = δ / 2 := by
      field_simp
    rw [he]
    linarith
  obtain ⟨c, _, hc⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty hscore
  have hsmall : 0 < δ / (2 * Fintype.card C) := div_pos hδ (by positivity)
  have hmass0 : 0 ≤ mass c := p.mass_nonneg _
  have hmasslower : δ / (2 * Fintype.card C) ≤ mass c := by
    nlinarith [hcap c]
  have hmasspos : 0 < mass c := hsmall.trans_le hmasslower
  refine ⟨c, hmasspos, hmasslower, ?_⟩
  have hid : ‖term c‖ = mass c *
      ‖(p.condition (Finset.univ.filter (fun x => cell x = c)) hmasspos).complexMean f‖ := by
    dsimp only [term]
    rw [p.fiberComplexMean_eq_condition cell c f hmasspos, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hmass0]
  rw [hid] at hc
  nlinarith

theorem exists_large_correlating_fiber_of_approximation (p : FiniteProbabilityWeights X)
    (cell : X → C) (f : X → ℂ) (g : C → X → ℂ) {δ ε : ℝ} (hδ : 0 < δ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hbias : δ ≤ ‖p.complexMean f‖)
    (happrox : ∀ c x, cell x = c → ‖f x - g c x‖ ≤ ε) :
    ∃ (c : C) (hc : 0 < p.mass (Finset.univ.filter (fun x => cell x = c))),
      δ / (2 * Fintype.card C) ≤ p.mass (Finset.univ.filter (fun x => cell x = c)) ∧
      δ / 2 - ε ≤
        ‖(p.condition (Finset.univ.filter (fun x => cell x = c)) hc).complexMean (g c)‖ := by
  obtain ⟨c, hc, hmass, hcorr⟩ := p.exists_large_correlating_fiber cell f hδ hf hbias
  refine ⟨c, hc, hmass, ?_⟩
  let q := p.condition (Finset.univ.filter (fun x => cell x = c)) hc
  have herr : ‖q.complexMean f - q.complexMean (g c)‖ ≤ ε := by
    apply (q.norm_complexMean_sub_le f (g c) (fun _ => ε) ?_).trans_eq (q.mean_const ε)
    intro x hx
    apply happrox c x
    by_contra hn
    have hz : q.weight x = 0 := by
      simp only [q, condition, Finset.mem_filter, Finset.mem_univ, true_and,
        hn, ite_false, zero_div]
    exact hx hz
  have htri := norm_le_norm_sub_add (q.complexMean f) (q.complexMean (g c))
  change δ / 2 ≤ ‖q.complexMean f‖ at hcorr
  change δ / 2 - ε ≤ ‖q.complexMean (g c)‖
  linarith

end Erdos3.FiniteProbabilityWeights

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.AllocatedGridSpectrumSize
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

theorem allocatedGrid_modulus_cardinality (j : Fin m) (i : Fin (n j))
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    {C : ℝ} {M : ℕ} (hC : 0 ≤ C) (hM : (M : ℝ) ≤ C * basisAxisScale (basis j) i)
    (d : ℕ) :
    (M : ℝ) ^ d ≤ C ^ d * (S.value : ℝ) ^ ((layerTailDegree m + 1) * d) := by
  change basisAxisScale (basis j) i ≤ S.value ^ (layerTailDegree m + 1) at hgrid
  have hK : (basisAxisScale (basis j) i : ℝ) ≤
      (S.value : ℝ) ^ (layerTailDegree m + 1) := by exact_mod_cast hgrid
  calc
    (M : ℝ) ^ d ≤ (C * (S.value : ℝ) ^ (layerTailDegree m + 1)) ^ d :=
      pow_le_pow_left₀ (Nat.cast_nonneg M)
        (hM.trans (mul_le_mul_of_nonneg_left hK hC)) d
    _ = C ^ d * (S.value : ℝ) ^ ((layerTailDegree m + 1) * d) := by
      rw [mul_pow, ← pow_mul]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.PrincipalCoordinatePartition
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators
variable {D α : Type*} {B : D → Type*} {h : D → ℕ}
variable [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
variable [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]

theorem principalCoordinateWeights_partition_weight (P : D → Prop) [DecidablePred P]
    (L : PrincipalTupleIndex B h → ℕ) (p : ∀ j, FiniteProbabilityWeights (IntegerScalarCubeBox α (L j))) (y : PrincipalIntegerTuples B h α L) :
    (FiniteProbabilityWeights.pi p).weight y =
      (FiniteProbabilityWeights.pi (fun j : PrincipalTupleIndex (fun d : {d // P d} => B d.val) (fun d => h d.val) => p ⟨j.1.val,j.2⟩)).weight (principalAxisRestrict P y) *
      (FiniteProbabilityWeights.pi (fun j : PrincipalTupleIndex (fun d : {d // ¬P d} => B d.val) (fun d => h d.val) => p ⟨j.1.val,j.2⟩)).weight
          (principalAxisRestrict (fun d => ¬P d) y) := by
  simp only [FiniteProbabilityWeights.pi, principalAxisRestrict, Fintype.prod_sigma]
  exact (Fintype.prod_subtype_mul_prod_subtype P
    (fun d => ∏ j : B d × Fin (h d),
      (p ⟨d,j⟩).weight (y ⟨d, j⟩))).symm

theorem principalCoordinateWeights_partition (P : D → Prop) [DecidablePred P]
    (L : PrincipalTupleIndex B h → ℕ) (p : ∀ j, FiniteProbabilityWeights (IntegerScalarCubeBox α (L j))) (f : PrincipalIntegerTuples B h α L → ℂ) :
    (FiniteProbabilityWeights.pi p).complexMean f =
      (FiniteProbabilityWeights.pi (fun j : PrincipalTupleIndex (fun d : {d // P d} => B d.val) (fun d => h d.val) => p ⟨j.1.val,j.2⟩)).complexMean (fun u =>
      (FiniteProbabilityWeights.pi (fun j : PrincipalTupleIndex (fun d : {d // ¬P d} => B d.val) (fun d => h d.val) => p ⟨j.1.val,j.2⟩)).complexMean
          (fun v => f (principalAxisJoin P u v))) := by
  let pL := FiniteProbabilityWeights.pi (fun j : PrincipalTupleIndex
    (fun d : {d // P d} => B d.val) (fun d => h d.val) => p ⟨j.1.val,j.2⟩)
  let pR := FiniteProbabilityWeights.pi (fun j : PrincipalTupleIndex
    (fun d : {d // ¬P d} => B d.val) (fun d => h d.val) => p ⟨j.1.val,j.2⟩)
  calc
    _ = ∑ z : PrincipalAxisTuples (α := α) P L × PrincipalAxisTuples (α := α) (fun d => ¬P d) L,
        ((pL.weight z.1 * pR.weight z.2 : ℝ) : ℂ) * f (principalAxisJoin P z.1 z.2) := by
      apply Fintype.sum_equiv (principalAxisPartitionEquiv P L)
      intro y
      simp only [principalAxisPartitionEquiv, Equiv.coe_fn_mk, principalAxisJoin_restrict]
      rw [principalCoordinateWeights_partition_weight P L p y]
    _ = _ := by
      simp only [FiniteProbabilityWeights.complexMean, Fintype.sum_prod_type,
        Complex.ofReal_mul, Finset.mul_sum, mul_assoc, pL, pR]
      rfl

end Erdos3

end

end OAI
end

