import Conjectures.Erdos.ProgressionsPort.G0039
import Conjectures.Erdos.ProgressionsPort.G0042

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Nilpotent.IdealInvariantNiltestBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct BigOperators

namespace RationalFilteredNilmanifold.Niltest

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}

def UnitIntervalValued (T : D.Niltest w) : Prop :=
  ∀ z, (T.observable z).im = 0 ∧ 0 ≤ (T.observable z).re ∧ (T.observable z).re ≤ 1

end RationalFilteredNilmanifold.Niltest

def CyclicNiltestUpperComparison.{u} (degree N : ℕ) [NeZero N]
    (P epsilon : ℝ) (f g : ZMod N → ℝ) : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s dim : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L s dim), s ≤ degree →
    ∀ (T : D.Niltest (fun _ : Unit => 1)), T.UnitIntervalValued → T.ComplexityLE P →
    (𝔼 x : ZMod N, (f x - g x) * (T.evalCyclic N (fun _ => x)).re) ≤ epsilon

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct NNReal

variable {L σ : Type*} [LieRing L] [LieAlgebra ℚ L] {s t d n : ℕ}
  (D : RationalFilteredNilmanifold L s d) (I : LieIdeal ℚ L)
  (hI : D.filtration.layer (t + 1) ≤ I.toSubmodule)
  (Q : RationalFilteredNilmanifold (L ⧸ I) t n)
  (hQF : Q.filtration = D.filtration.quotientLie I hI)

noncomputable def idealQuotientOrbit {w : σ → ℕ}
    (g : D.filtration.realification.PolynomialOrbit w) :
    Q.filtration.realification.PolynomialOrbit w :=
  let q := D.filtration.realQuotientPolynomialOrbit I hI g
  NilpotentLieFiltration.polynomialOrbitOfLog q.log (by rw [hQF]; exact q.adapted)

theorem idealQuotientOrbit_eval {w : σ → ℕ}
    (g : D.filtration.realification.PolynomialOrbit w) (x : σ → ℤ) :
    Q.filtration.realification.polynomialOrbitEval w x (D.idealQuotientOrbit I hI Q hQF g) =
      realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := Q.filtration.lowerCentralSeries_eq_bot) (lieQuotientMap I)
        (D.filtration.realification.polynomialOrbitEval w x g) :=
  D.filtration.realQuotientPolynomialOrbit_eval I hI g x

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [TopologicalSpace (ℝ ⊗[ℚ] (L ⧸ I))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ I))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (L ⧸ I))] [T2Space (ℝ ⊗[ℚ] (L ⧸ I))]

theorem exists_idealInvariant_niltest
    (hQL : Q.lattice = D.lattice.map (D.filtration.quotientStepHom I hI))
    {w : σ → ℕ} (T : D.Niltest w)
    (hinv : ∀ z : D.RealGroup, z.coord ∈ I.toSubmodule.baseChange ℝ → ∀ x,
      T.observable (z • x) = T.observable x)
    (H : ℕ) (hH : 1 ≤ H)
    (he : ∀ i j, RationalHeightLE (Q.basis.repr (lieQuotientMap I (D.basis j)) i) H)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants Q.basis i j k) H) :
    ∃ S : Q.Niltest w,
      S.orbit = D.idealQuotientOrbit I hI Q hQF T.orbit ∧
      S.normBound = T.normBound ∧
      S.lipBound = rationalReconstructionLipschitzBound t d n H T.lipBound T.normBound ∧
      (∀ x : D.RealGroup, S.observable (QuotientGroup.mk
        (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := Q.filtration.lowerCentralSeries_eq_bot) (lieQuotientMap I) x)) =
        T.observable (QuotientGroup.mk x)) ∧
      (∀ x, S.eval x = T.eval x) ∧
      (T.UnitIntervalValued → S.UnitIntervalValued) := by
  have hcover : Q.lattice ≤ D.lattice.map
      (mapOfSteps (hL := D.filtration.lowerCentralSeries_eq_bot)
        (hM := Q.filtration.lowerCentralSeries_eq_bot) (lieQuotientMap I)) := by
    rw [hQL]
    exact le_rfl
  obtain ⟨f, hf, hfLip, hfBound⟩ := exists_lipschitz_realification_reconstruction
    D.basis Q.basis (lieQuotientMap I) (lieQuotientMap_surjective I) D.lattice Q.lattice hcover
    D.grid Q.grid H D.grid_pos Q.grid_pos hH D.outer_grid Q.outer_grid he hc
    T.observable (fun k hk x => hinv k (by
      apply (realification_mkQ_eq_zero_iff I.toSubmodule k.coord).mp
      exact congrArg (fun z : Q.RealGroup => z.coord) (MonoidHom.mem_ker.mp hk))
      (QuotientGroup.mk x)) T.lipBound T.normBound T.lipschitz T.norm_le
  let S : Q.Niltest w := {
    orbit := D.idealQuotientOrbit I hI Q hQF T.orbit
    observable := f
    normBound := T.normBound
    lipBound := rationalReconstructionLipschitzBound t d n H T.lipBound T.normBound
    norm_le := hfBound
    lipschitz := by
      let : MetricSpace (Q.RealGroup ⧸ Q.lattice.map realificationHom) :=
        realificationQuotientMetricSpace Q.basis Q.lattice Q.grid Q.grid_pos Q.outer_grid
      exact hfLip.weaken (by simp only [Fintype.card_fin]; exact le_rfl) }
  refine ⟨S, rfl, rfl, rfl, hf, ?_, ?_⟩
  · intro x
    exact (congrArg (fun z : Q.RealGroup => f (QuotientGroup.mk z))
      (D.idealQuotientOrbit_eval I hI Q hQF T.orbit x)).trans (hf _)
  · intro hT z
    induction z using Quotient.inductionOn with
    | h z =>
      obtain ⟨x, hx⟩ := LinearMap.lTensor_surjective ℝ (lieQuotientMap_surjective I) z.coord
      let g : D.RealGroup := ⟨x⟩
      have hg : realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := Q.filtration.lowerCentralSeries_eq_bot) (lieQuotientMap I) g = z :=
        NilpotentLieBCHGroup.ext hx
      have hfg := hf g
      rw [hg] at hfg
      change (f (QuotientGroup.mk z)).im = 0 ∧ 0 ≤ (f (QuotientGroup.mk z)).re ∧
        (f (QuotientGroup.mk z)).re ≤ 1
      rw [hfg]
      exact hT (QuotientGroup.mk g)

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open scoped TensorProduct

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}

noncomputable def intervalClip (T : D.Niltest w) : D.Niltest w where
  orbit := T.orbit
  observable := fun z => ((max 0 (min 1 (T.observable z).re) : ℝ) : ℂ)
  normBound := T.normBound
  lipBound := T.lipBound
  norm_le z := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact (max_le (norm_nonneg _) ((min_le_right _ _).trans (Complex.re_le_norm _))).trans (T.norm_le z)
  lipschitz := by
    let := D.metricSpace
    have hr : LipschitzWith T.lipBound (fun z => (T.observable z).re) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      calc
        dist (T.observable x).re (T.observable y).re ≤ dist (T.observable x) (T.observable y) := by
          simpa only [Real.dist_eq, dist_eq_norm, Complex.sub_re, Real.norm_eq_abs] using
            Complex.abs_re_le_norm (T.observable x - T.observable y)
        _ ≤ T.lipBound * dist x y := T.lipschitz.dist_le_mul x y
    simpa only [one_mul, Function.comp_def] using
      Complex.isometry_ofReal.lipschitzWith.comp ((hr.const_min 1).const_max 0)

theorem intervalClip_unitInterval (T : D.Niltest w) : T.intervalClip.UnitIntervalValued := by
  intro z
  exact ⟨rfl, le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem intervalClip_complexityLE (T : D.Niltest w) (p : ℝ) :
    T.intervalClip.ComplexityLE p ↔ T.ComplexityLE p := Iff.rfl

theorem intervalClip_eval (T : D.Niltest w) (x : σ → ℤ)
    (hx : (T.eval x).im = 0 ∧ 0 ≤ (T.eval x).re ∧ (T.eval x).re ≤ 1) :
    T.intervalClip.eval x = T.eval x := by
  change ((max 0 (min 1 (T.eval x).re) : ℝ) : ℂ) = T.eval x
  apply Complex.ext
  · simp only [Complex.ofReal_re, min_eq_right hx.2.2, max_eq_right hx.2.1]
  · exact hx.1.symm

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct NNReal

variable {σ K Ξ : Type*} [LieRing K] [LieAlgebra ℚ K] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] K)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)] [T2Space (ℝ ⊗[ℚ] K)]
  (D : RationalFilteredNilmanifold K s d) {w : σ → ℕ}

noncomputable def cyclicOrbitPoint
    (g : D.filtration.realification.PolynomialOrbit w)
    (N : ℕ) [NeZero N] (x : σ → ZMod N) : D.Space :=
  QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval w
    (fun i => ((x i).val : ℤ)) g)

noncomputable def sectionNiltest
    (g : D.filtration.realification.PolynomialOrbit w) (F : D.Space → Ξ → ℝ)
    (hF : ∀ z a, 0 ≤ F z a ∧ F z a ≤ 1) (M : ℝ≥0)
    (hLip : let := D.metricSpace; ∀ a, LipschitzWith M (fun z => F z a))
    (a : Option Ξ) : D.Niltest w where
  orbit := g
  observable := fun z => (frozenRealSection F a z : ℂ)
  normBound := 1
  lipBound := M
  norm_le z := by
    have h := frozenRealSection_unit_interval F hF a z
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h.1, NNReal.coe_one] using h.2
  lipschitz := by
    let := D.metricSpace
    apply LipschitzWith.of_dist_le_mul
    intro x y
    cases a with
    | none =>
      change dist (0 : ℂ) 0 ≤ (M : ℝ) * dist x y
      rw [dist_self]
      positivity
    | some a =>
      change dist (F x a : ℂ) (F y a : ℂ) ≤ (M : ℝ) * dist x y
      simpa only [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] using
        (hLip a).dist_le_mul x y

theorem sectionNiltest_unit_interval
    (g : D.filtration.realification.PolynomialOrbit w) (F : D.Space → Ξ → ℝ)
    (hF : ∀ z a, 0 ≤ F z a ∧ F z a ≤ 1) (M : ℝ≥0)
    (hLip : let := D.metricSpace; ∀ a, LipschitzWith M (fun z => F z a)) (a : Option Ξ) :
    (D.sectionNiltest g F hF M hLip a).UnitIntervalValued := by
  intro z
  exact ⟨rfl, frozenRealSection_unit_interval F hF a z⟩

theorem sectionNiltest_complexityLE
    (g : D.filtration.realification.PolynomialOrbit w) (F : D.Space → Ξ → ℝ)
    (hF : ∀ z a, 0 ≤ F z a ∧ F z a ≤ 1) (M : ℝ≥0)
    (hLip : let := D.metricSpace; ∀ a, LipschitzWith M (fun z => F z a))
    (a : Option Ξ) {p : ℝ} (hD : D.GeometryComplexityLE p)
    (hbudget : Real.log (3 + (M : ℝ)) ≤ p) :
    (D.sectionNiltest g F hF M hLip a).ComplexityLE p := by
  refine ⟨hD, ?_⟩
  change Real.log (2 + (1 : ℝ) + (M : ℝ)) ≤ p
  norm_num only [show (2 : ℝ) + 1 = 3 by norm_num]
  exact hbudget

theorem sectionNiltest_evalCyclic_re
    (g : D.filtration.realification.PolynomialOrbit w) (F : D.Space → Ξ → ℝ)
    (hF : ∀ z a, 0 ≤ F z a ∧ F z a ≤ 1) (M : ℝ≥0)
    (hLip : let := D.metricSpace; ∀ a, LipschitzWith M (fun z => F z a))
    (a : Option Ξ) (N : ℕ) [NeZero N] (x : σ → ZMod N) :
    ((D.sectionNiltest g F hF M hLip a).evalCyclic N x).re =
      frozenRealSection F a (D.cyclicOrbitPoint g N x) := rfl

theorem sectionNiltest_none_eval
    (g : D.filtration.realification.PolynomialOrbit w) (F : D.Space → Ξ → ℝ)
    (hF : ∀ z a, 0 ≤ F z a ∧ F z a ≤ 1) (M : ℝ≥0)
    (hLip : let := D.metricSpace; ∀ a, LipschitzWith M (fun z => F z a))
    (x : σ → ℤ) : (D.sectionNiltest g F hF M hLip none).eval x = 0 := rfl

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

def CyclicNiltestShiftBound.{u} (degree N : ℕ) [NeZero N]
    (p error : ℝ) (a J : ZMod N → ℝ) (E : Finset (ZMod N)) : Prop :=
  ∀ h ∉ E, ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s dim : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L s dim), s ≤ degree →
    ∀ (T : D.Niltest (fun _ : Unit => 1)), T.UnitIntervalValued → T.ComplexityLE p →
    (𝔼 x : ZMod N, a x * J (x + h) * (T.evalCyclic N (fun _ => x)).re) ≤ error

theorem cyclicNiltestShiftBound_zero_of_constants.{u} {N : ℕ} [NeZero N]
    (a J : ZMod N → ℝ) (E : Finset (ZMod N)) {p error : ℝ}
    (hbound : ∀ h ∉ E, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → realShiftCorrelation a J h * t ≤ error) :
    CyclicNiltestShiftBound.{u} 0 N p error a J E := by
  intro h hh L _ _ s dim _ _ _ _ D hs T hT _
  have hs0 : s = 0 := by omega
  subst s
  let t := (T.observable (QuotientGroup.mk (1 : D.RealGroup))).re
  have ht : 0 ≤ t ∧ t ≤ 1 := (hT _).2
  have heval (x : ZMod N) : (T.evalCyclic N (fun _ => x)).re = t := by
    exact congrArg Complex.re (RationalFilteredNilmanifold.Niltest.eval_step_zero D T _)
  simp_rw [heval]
  rw [← Finset.expect_mul]
  exact hbound h hh t ht.1 ht.2

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open scoped TensorProduct

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}

theorem UnitIntervalValued.norm_le_one {T : D.Niltest w} (hT : T.UnitIntervalValued) (x : D.Space) :
    ‖T.observable x‖ ≤ 1 := by
  have heq : ((T.observable x).re : ℂ) = T.observable x := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using (hT x).1.symm
  rw [← heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hT x).2.1]
  exact (hT x).2.2

noncomputable def withUnitBound (T : D.Niltest w) (hcap : ∀ x, ‖T.observable x‖ ≤ 1) : D.Niltest w :=
  { T with normBound := 1, norm_le := hcap }

theorem withUnitBound_orbit (T : D.Niltest w) (hcap : ∀ x, ‖T.observable x‖ ≤ 1) :
    (T.withUnitBound hcap).orbit = T.orbit := rfl

theorem withUnitBound_eval (T : D.Niltest w) (hcap : ∀ x, ‖T.observable x‖ ≤ 1) (x : σ → ℤ) :
    (T.withUnitBound hcap).eval x = T.eval x := rfl

theorem withUnitBound_complexity (T : D.Niltest w) (hcap : ∀ x, ‖T.observable x‖ ≤ 1)
    {p : ℝ} (hT : T.ComplexityLE p) : (T.withUnitBound hcap).ComplexityLE (p + 1) := by
  refine ⟨hT.1.mono D (by linarith), ?_⟩
  change Real.log (2 + 1 + (T.lipBound : ℝ)) ≤ p + 1
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  rw [Real.exp_add]
  have h := T.observable_budget hT
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hm := mul_le_mul_of_nonneg_left he (Real.exp_nonneg p)
  nlinarith [T.normBound.coe_nonneg, T.lipBound.coe_nonneg]

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open scoped TensorProduct NNReal

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}
  (T : D.Niltest w) (hT : T.UnitIntervalValued)
  (psi : D.Space → ℝ) (hpsi : ∀ z, 0 ≤ psi z ∧ psi z ≤ 1)
  (K : ℝ≥0) (hLip : letI := D.metricSpace; LipschitzWith K psi)

noncomputable def positiveLocalization : D.Niltest w where
  orbit := T.orbit
  observable z := (((T.observable z).re * psi z : ℝ) : ℂ)
  normBound := 1
  lipBound := T.lipBound + K
  norm_le z := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hT z).2.1 (hpsi z).1)]
    exact (mul_le_of_le_one_right (hT z).2.1 (hpsi z).2).trans (hT z).2.2
  lipschitz := by
    let := D.metricSpace
    have ht : LipschitzWith T.lipBound (fun z => (T.observable z).re) := by
      simpa only [one_mul, Function.comp_def, RCLike.re_eq_complex_re] using
        (RCLike.lipschitzWith_re (K := ℂ)).comp T.lipschitz
    have hproduct := bounded_weight_cutoff_lipschitz (fun z => (T.observable z).re) psi
      (B := 1)
      (fun z => by rw [abs_of_nonneg (hT z).2.1]; exact (hT z).2.2)
      (fun z => by rw [abs_of_nonneg (hpsi z).1]; exact (hpsi z).2) ht hLip
    simpa only [one_mul, Function.comp_def] using Complex.isometry_ofReal.lipschitzWith.comp hproduct

theorem positiveLocalization_orbit :
    (T.positiveLocalization hT psi hpsi K hLip).orbit = T.orbit := rfl

theorem positiveLocalization_unit_interval :
    (T.positiveLocalization hT psi hpsi K hLip).UnitIntervalValued := by
  intro z
  exact ⟨rfl, mul_nonneg (hT z).2.1 (hpsi z).1,
    (mul_le_of_le_one_right (hT z).2.1 (hpsi z).2).trans (hT z).2.2⟩

theorem positiveLocalization_eval_re (x : σ → ℤ) :
    ((T.positiveLocalization hT psi hpsi K hLip).eval x).re =
      (T.eval x).re * psi (QuotientGroup.mk
        (D.filtration.realification.polynomialOrbitEval w x T.orbit)) := rfl

theorem positiveLocalization_support :
    tsupport (T.positiveLocalization hT psi hpsi K hLip).observable ⊆ tsupport psi := by
  apply closure_mono
  intro z hz
  change psi z ≠ 0
  intro hzero
  apply hz
  change (((T.observable z).re * psi z : ℝ) : ℂ) = 0
  rw [hzero, mul_zero, Complex.ofReal_zero]

theorem positiveLocalization_complexity {p : ℝ} (hp : 0 ≤ p)
    (hcomplexity : T.ComplexityLE p) (hK : (K : ℝ) ≤ Real.exp p) :
    (T.positiveLocalization hT psi hpsi K hLip).ComplexityLE (p + 4) := by
  refine ⟨hcomplexity.1.mono D (by linarith), ?_⟩
  change Real.log (2 + (1 : ℝ) + ((T.lipBound + K : ℝ≥0) : ℝ)) ≤ p + 4
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  rw [NNReal.coe_add, Real.exp_add]
  have hbudget := observable_budget hcomplexity
  have hnorm := T.normBound.coe_nonneg
  have hone := Real.one_le_exp hp
  have hfive : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hprod := mul_le_mul_of_nonneg_right hfive (Real.exp_nonneg p)
  nlinarith

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct NNReal

theorem exists_idealInvariant_niltest_budget (t : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L σ : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {s d n : ℕ} (D : RationalFilteredNilmanifold L s d) (I : LieIdeal ℚ L)
      [TopologicalSpace (ℝ ⊗[ℚ] (L ⧸ I))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ I))]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] (L ⧸ I))] [T2Space (ℝ ⊗[ℚ] (L ⧸ I))]
      (hI : D.filtration.layer (t + 1) ≤ I.toSubmodule)
      (Q : RationalFilteredNilmanifold (L ⧸ I) t n)
      (hQF : Q.filtration = D.filtration.quotientLie I hI)
      (_hQL : Q.lattice = D.lattice.map (D.filtration.quotientStepHom I hI))
      {w : σ → ℕ} (T : D.Niltest w) (p : ℝ),
      0 ≤ p → T.ComplexityLE p → Q.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (Q.basis.repr (lieQuotientMap I (D.basis j)) i) ≤ p) →
      (∀ z : D.RealGroup, z.coord ∈ I.toSubmodule.baseChange ℝ → ∀ x,
        T.observable (z • x) = T.observable x) →
      ∃ S : Q.Niltest w, S.orbit = D.idealQuotientOrbit I hI Q hQF T.orbit ∧
        S.normBound = T.normBound ∧ S.ComplexityLE ((p + 2) ^ C) ∧
        (∀ x : D.RealGroup, S.observable (QuotientGroup.mk
          (NilpotentLieBCHGroup.realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
            (hM := Q.filtration.lowerCentralSeries_eq_bot) (lieQuotientMap I) x)) =
          T.observable (QuotientGroup.mk x)) ∧
        (∀ x, S.eval x = T.eval x) ∧ (T.UnitIntervalValued → S.UnitIntervalValued) := by
  obtain ⟨a, _, hcost⟩ := exists_rationalReconstructionLipschitzBound_exp t
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_fixed_power_budget
    ((X + 1 + Polynomial.C a) ^ a + X + 4)
  refine ⟨C, hC, ?_⟩
  intro L σ _ _ _ _ _ _ s d n D I _ _ _ _ hI Q hQF hQL w T p hp hT hQ he hinv
  let H := ⌈Real.exp p⌉₊
  obtain ⟨S, hSo, hSn, hSl, hObs, hSe, hPos⟩ := D.exists_idealInvariant_niltest I hI Q hQF hQL T hinv H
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
  have hbound : r + p + 4 ≤ (p + 2) ^ C := by
    simpa [r, X, Polynomial.eval₂_pow] using hbudget p hp
  refine ⟨S, hSo, hSn, ⟨hQ.mono Q ((by linarith : p ≤ r + p + 4).trans hbound), ?_⟩,
    hObs, hSe, hPos⟩
  exact ((Real.log_le_iff_le_exp (by positivity)).mpr hnum).trans hbound

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.NativeChartKernel
noncomputable section
namespace OAI

section

namespace Erdos3

open _root_.Set
open scoped NNReal

variable {ι X : Type*} [Fintype ι] [MetricSpace X]

noncomputable def chartCoordinateKernel (phi : OpenPartialHomeomorph (ι → ℝ) X)
    (F : X → ℝ) : (ι → ℝ) → ℝ := chartCutoff phi.symm F

omit [Fintype ι] in
theorem chartCoordinateKernel_of_mem (phi : OpenPartialHomeomorph (ι → ℝ) X)
    (F : X → ℝ) {v : ι → ℝ} (hv : v ∈ phi.source) :
    chartCoordinateKernel phi F v = F (phi v) := by
  classical
  change (if v ∈ phi.source then F (phi v) else 0) = _
  rw [ite_eq_left hv]

omit [Fintype ι] in
theorem chartCoordinateKernel_of_not_mem (phi : OpenPartialHomeomorph (ι → ℝ) X)
    (F : X → ℝ) {v : ι → ℝ} (hv : v ∉ phi.source) :
    chartCoordinateKernel phi F v = 0 := by
  classical
  change (if v ∈ phi.source then F (phi v) else 0) = _
  rw [ite_eq_right hv]

omit [Fintype ι] in
theorem chartCoordinateKernel_recover (phi : OpenPartialHomeomorph (ι → ℝ) X)
    (F : X → ℝ) {x : X} (hx : x ∈ phi.target) :
    chartCoordinateKernel phi F (phi.symm x) = F x :=
  chartCutoff_apply phi.symm F hx

omit [Fintype ι] in
theorem chartCoordinateKernel_range (phi : OpenPartialHomeomorph (ι → ℝ) X)
    (F : X → ℝ) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (v : ι → ℝ) :
    0 ≤ chartCoordinateKernel phi F v ∧ chartCoordinateKernel phi F v ≤ 1 :=
  chartCutoff_range phi.symm F hF v

theorem chartCoordinateKernel_support (phi : OpenPartialHomeomorph (ι → ℝ) X)
    (F : X → ℝ) {r : ℝ} (hr : 0 < r)
    (hsource : phi.source = {v | ∀ i, |v i| < r})
    (hinner : tsupport F ⊆ phi '' Metric.closedBall 0 (3 * r / 4)) :
    Function.support (chartCoordinateKernel phi F) ⊆ Metric.closedBall 0 (3 * r / 4) := by
  intro v hv
  change chartCoordinateKernel phi F v ≠ 0 at hv
  have hvs : v ∈ phi.source := by
    by_contra h
    exact hv (chartCoordinateKernel_of_not_mem phi F h)
  have hFv : F (phi v) ≠ 0 := by
    rwa [chartCoordinateKernel_of_mem phi F hvs] at hv
  obtain ⟨u, hu, heq⟩ := hinner (subset_closure hFv)
  have hus := closedBox_subset_chart_source phi hr hsource hu
  have huv : u = v := by
    calc
      u = phi.symm (phi u) := (phi.left_inv hus).symm
      _ = phi.symm (phi v) := congrArg phi.symm heq
      _ = v := phi.left_inv hvs
  exact huv ▸ hu

theorem chartCoordinateKernel_lipschitz (phi : OpenPartialHomeomorph (ι → ℝ) X)
    (F : X → ℝ) (A K r : ℝ≥0) (hr : 0 < r)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (hLip : LipschitzWith A F)
    (hsource : phi.source = {v | ∀ i, |v i| < (r : ℝ)})
    (hinner : tsupport F ⊆ phi '' Metric.closedBall 0 (3 * (r : ℝ) / 4))
    (hForward : LipschitzOnWith K phi phi.source) :
    LipschitzWith (A * K + 1 / (r / 4)) (chartCoordinateKernel phi F) := by
  apply lipschitz_chartCutoff phi.symm F A K (r / 4) (by positivity) hF hLip hForward
  intro v hv hFv y hy
  change v ∈ phi.source at hv
  change y ∉ phi.source at hy
  have hvk : chartCoordinateKernel phi F v ≠ 0 := by
    rwa [chartCoordinateKernel_of_mem phi F hv]
  have hball := chartCoordinateKernel_support phi F hr hsource hinner hvk
  rw [Metric.mem_closedBall, dist_zero_right] at hball
  obtain ⟨i, hyi⟩ : ∃ i, (r : ℝ) ≤ |y i| := by
    simpa only [hsource, mem_ofPred_eq, not_forall, not_lt] using hy
  have hvi : |v i| ≤ 3 * (r : ℝ) / 4 := by
    calc
      |v i| = ‖v i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖v‖ := norm_le_pi_norm v i
      _ ≤ _ := hball
  have hd : |y i - v i| ≤ dist v y := by
    simpa only [Real.dist_eq, abs_sub_comm] using dist_le_pi_dist v y i
  have ht : |y i| ≤ |y i - v i| + |v i| := by
    simpa only [sub_add_cancel] using abs_add_le (y i - v i) (v i)
  change (r : ℝ) / 4 ≤ dist v y
  linarith

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem chartKernelScaling_lipschitz (d B : ℕ) :
    LipschitzWith (B : ℝ≥0) (fun x : Fin d → ℝ => (B : ℝ) • x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) B), NNReal.coe_natCast]
  exact le_rfl

variable {X : Type*} [MetricSpace X] {d : ℕ}
  (phi : OpenPartialHomeomorph (Fin d → ℝ) X) (F : X → ℝ)
  (A K r : ℝ≥0) (hr : 0 < r) (hr1 : r ≤ 1)
  (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (hLip : LipschitzWith A F)
  (hsource : phi.source = {v | ∀ i, |v i| < (r : ℝ)})
  (hinner : tsupport F ⊆ phi '' Metric.closedBall 0 (3 * (r : ℝ) / 4))
  (hForward : LipschitzOnWith K phi phi.source) (B : ℕ) (hB : 4 ≤ B)

noncomputable def scaledChartKernel : PatchKernel d where
  value x := chartCoordinateKernel phi F ((B : ℝ) • x)
  nonneg x := (chartCoordinateKernel_range phi F hF _).1
  le_one x := (chartCoordinateKernel_range phi F hF _).2
  support x hx i := by
    have hb := chartCoordinateKernel_support phi F hr hsource hinner hx
    rw [Metric.mem_closedBall, dist_zero_right] at hb
    have hi : (B : ℝ) * |x i| ≤ 3 * (r : ℝ) / 4 := by
      calc
        (B : ℝ) * |x i| = ‖((B : ℝ) • x) i‖ := by
          simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (Nat.cast_nonneg (α := ℝ) B)]
        _ ≤ ‖(B : ℝ) • x‖ := norm_le_pi_norm ((B : ℝ) • x) i
        _ ≤ _ := hb
    have hBr : (4 : ℝ) ≤ B := by exact_mod_cast hB
    have hsmall := mul_le_mul_of_nonneg_right hBr (abs_nonneg (x i))
    have hr1' : (r : ℝ) ≤ 1 := hr1
    linarith
  lip := (A * K + 1 / (r / 4)) * B
  lipschitz := by
    simpa only [Function.comp_def] using
      (chartCoordinateKernel_lipschitz phi F A K r hr hF hLip hsource hinner hForward).comp
        (chartKernelScaling_lipschitz d B)

theorem scaledChartKernel_value (x : Fin d → ℝ) :
    (scaledChartKernel phi F A K r hr hr1 hF hLip hsource hinner hForward B hB).value x =
      chartCoordinateKernel phi F ((B : ℝ) • x) := rfl

theorem scaledChartKernel_lip :
    (scaledChartKernel phi F A K r hr hr1 hF hLip hsource hinner hForward B hB).lip =
      (A * K + 1 / (r / 4)) * B := rfl

theorem scaledChartKernel_recover {x : X} (hx : x ∈ phi.target) :
    (scaledChartKernel phi F A K r hr hr1 hF hLip hsource hinner hForward B hB).value
      (fun i => phi.symm x i / B) = F x := by
  have hB0 : (B : ℝ) ≠ 0 := by exact_mod_cast (show B ≠ 0 by omega)
  have he : (B : ℝ) • (fun i => phi.symm x i / B) = phi.symm x := by
    funext i
    change (B : ℝ) * (phi.symm x i / B) = phi.symm x i
    field_simp [hB0]
  rw [scaledChartKernel_value, he]
  exact chartCoordinateKernel_recover phi F hx

theorem chartKernel_log_bound {A K r : ℝ≥0} {B : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (hA : (A : ℝ) ≤ Real.exp p) (hK : (K : ℝ) ≤ Real.exp p)
    (hr : 1 / (r : ℝ) ≤ Real.exp p) (hB : (B : ℝ) ≤ Real.exp p) :
    Real.log (2 + (((A * K + 1 / (r / 4)) * B : ℝ≥0) : ℝ)) ≤ 3 * p + 6 := by
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  simp only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_div,
    NNReal.coe_natCast, NNReal.coe_one, NNReal.coe_ofNat]
  rw [show 1 / ((r : ℝ) / 4) = 4 * (1 / (r : ℝ)) by ring]
  have he : 1 ≤ Real.exp p := Real.one_le_exp hp
  have he3 : 1 ≤ Real.exp p ^ 3 := one_le_pow₀ he
  have he23 : Real.exp p ^ 2 ≤ Real.exp p ^ 3 := pow_le_pow_right₀ he (by decide)
  have hAK := mul_le_mul hA hK K.coe_nonneg (Real.exp_nonneg p)
  have hfour := mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 4)
  have hprod := mul_le_mul (add_le_add hAK hfour) hB (Nat.cast_nonneg B)
    (show 0 ≤ Real.exp p * Real.exp p + 4 * Real.exp p by positivity)
  have hseven : (7 : ℝ) ≤ Real.exp 6 := by linarith [Real.add_one_le_exp (6 : ℝ)]
  have hlast := mul_le_mul_of_nonneg_left hseven (show 0 ≤ Real.exp p ^ 3 by positivity)
  rw [Real.exp_add]
  have heq : Real.exp (3 * p) = Real.exp p ^ 3 := by
    simpa using Real.exp_nat_mul p 3
  rw [heq]
  nlinarith

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open scoped TensorProduct NNReal

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ} (T : D.Niltest w)

theorem realObservable_lipschitz :
    letI := D.metricSpace
    LipschitzWith T.lipBound (fun x => (T.observable x).re) := by
  let := D.metricSpace
  simpa only [one_mul, Function.comp_def, RCLike.re_eq_complex_re] using
    (RCLike.lipschitzWith_re (K := ℂ)).comp T.lipschitz

theorem realObservable_tsupport :
    tsupport (fun x => (T.observable x).re) ⊆ tsupport T.observable := by
  apply closure_mono
  intro x hx
  change T.observable x ≠ 0
  intro hzero
  apply hx
  change (T.observable x).re = 0
  rw [hzero, Complex.zero_re]

variable (hT : T.UnitIntervalValued) (phi : OpenPartialHomeomorph (Fin d → ℝ) D.Space)
  (K r : ℝ≥0) (hr : 0 < r) (hr1 : r ≤ 1)
  (hsource : phi.source = {v | ∀ i, |v i| < (r : ℝ)})
  (hinner : tsupport T.observable ⊆ phi '' Metric.closedBall 0 (3 * (r : ℝ) / 4))
  (hForward : letI := D.metricSpace; LipschitzOnWith K phi phi.source) (hgrid : 4 ≤ D.grid)

noncomputable def chartKernel : PatchKernel d := by
  let := D.metricSpace
  exact scaledChartKernel phi (fun x => (T.observable x).re) T.lipBound K r hr hr1
    (fun x => (hT x).2) T.realObservable_lipschitz hsource
    (T.realObservable_tsupport.trans hinner) hForward D.grid hgrid

theorem chartKernel_lip :
    (T.chartKernel hT phi K r hr hr1 hsource hinner hForward hgrid).lip =
      (T.lipBound * K + 1 / (r / 4)) * D.grid := rfl

theorem chartKernel_value (v : Fin d → ℝ) :
    letI := D.metricSpace
    (T.chartKernel hT phi K r hr hr1 hsource hinner hForward hgrid).value v =
      chartCoordinateKernel phi (fun x => (T.observable x).re) ((D.grid : ℝ) • v) := rfl

theorem chartKernel_recover {x : D.Space} (hx : x ∈ phi.target) :
    (T.chartKernel hT phi K r hr hr1 hsource hinner hForward hgrid).value
      (fun i => phi.symm x i / D.grid) = (T.observable x).re := by
  let := D.metricSpace
  exact scaledChartKernel_recover phi (fun x => (T.observable x).re) T.lipBound K r hr hr1
    (fun x => (hT x).2) T.realObservable_lipschitz hsource
    (T.realObservable_tsupport.trans hinner) hForward D.grid hgrid hx

theorem chartKernel_log_bound {p : ℝ} (hp : 0 ≤ p) (hcomplexity : T.ComplexityLE p)
    (hK : (K : ℝ) ≤ Real.exp p) (hri : 1 / (r : ℝ) ≤ Real.exp p) :
    Real.log (2 + ((T.chartKernel hT phi K r hr hr1 hsource hinner hForward hgrid).lip : ℝ)) ≤
      3 * p + 6 := by
  rw [T.chartKernel_lip]
  apply Erdos3.chartKernel_log_bound hp ?_ hK hri hcomplexity.1.2.1
  have hb := observable_budget hcomplexity
  linarith [T.normBound.coe_nonneg]

end Erdos3.RationalFilteredNilmanifold.Niltest

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ChartLatticePeriodization
noncomputable section
namespace OAI

section

namespace Erdos3

theorem triangular_patchValue_eq_chartObservable {G : Type*} [Group G] {d : ℕ}
    (Λ : Subgroup G) [MetricSpace (G ⧸ Λ)] (q : G ≃ (Fin d → ℝ))
    (gamma : (Fin d → ℤ) → G) (hgamma : ∀ b, gamma b ∈ Λ)
    (hsurj : ∀ a ∈ Λ, ∃ b, gamma b = a) (z g : G)
    (phi : OpenPartialHomeomorph (Fin d → ℝ) (G ⧸ Λ))
    (hphi : ∀ v, phi v = QuotientGroup.mk (z * q.symm v))
    (F : (G ⧸ Λ) → ℝ) (hF : Function.support F ⊆ phi.target)
    (A : TriangularSlots d) (Phi : PatchKernel d) (B : ℝ)
    (hPhi : ∀ v, Phi.value v = chartCoordinateKernel phi F (B • v))
    (hA : ∀ b, B • A.residual b = q (z⁻¹ * g * gamma b)) :
    A.patchValue Phi = F (QuotientGroup.mk g) := by
  have hchart (b : Fin d → ℤ) : phi (B • A.residual b) = QuotientGroup.mk g := by
    rw [hphi, hA, q.symm_apply_apply]
    simp only [← mul_assoc, mul_inv_cancel, one_mul]
    exact QuotientGroup.mk_mul_of_mem g (hgamma b)
  by_cases hzero : F (QuotientGroup.mk g) = 0
  · rw [hzero]
    apply A.patchValue_eq_zero
    intro b
    rw [hPhi]
    by_cases hb : B • A.residual b ∈ phi.source
    · rw [chartCoordinateKernel_of_mem phi F hb, hchart b, hzero]
    · exact chartCoordinateKernel_of_not_mem phi F hb
  · have hx : QuotientGroup.mk g ∈ phi.target := hF hzero
    let v := phi.symm (QuotientGroup.mk g)
    have hv : v ∈ phi.source := phi.map_target hx
    have heq : (QuotientGroup.mk (z * q.symm v) : G ⧸ Λ) = QuotientGroup.mk g :=
      (hphi v).symm.trans (phi.right_inv hx)
    have hmem : g⁻¹ * (z * q.symm v) ∈ Λ := QuotientGroup.eq.mp heq.symm
    obtain ⟨b, hb⟩ := hsurj _ hmem
    have hcoord : B • A.residual b = v := by
      rw [hA, hb]
      have hcancel : z⁻¹ * g * (g⁻¹ * (z * q.symm v)) = q.symm v := by group
      rw [hcancel, q.apply_symm_apply]
    have hvalue : Phi.value (A.residual b) = F (QuotientGroup.mk g) := by
      rw [hPhi, hcoord, chartCoordinateKernel_of_mem phi F hv, phi.right_inv hx]
    have hnz : Phi.value (A.residual b) ≠ 0 := by rwa [hvalue]
    exact (A.patchValue_eq_of_nonzero Phi hnz).trans hvalue

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.RealOrderedChartPatch
noncomputable section
namespace OAI

section

namespace Erdos3.IsCentralLieBasis

open Module NilpotentLieBCHGroup
open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d s : ℕ}
  {e : Basis (Fin d) ℚ L} (he : IsCentralLieBasis e)
  (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
  (Λ : Subgroup (NilpotentLieBCHGroup L s hnil))
  [MetricSpace (NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s
    (realification_lowerCentralSeries_eq_bot hnil) ⧸ Λ.map realificationHom)]

include he

theorem realOrderedSlots_patchValue (B : ℕ) (hB : 0 < B)
    (hgrid : bchSubgroupCoordinates e Λ = scaledIntegerGrid B)
    (z g : NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil))
    (phi : OpenPartialHomeomorph (Fin d → ℝ)
      (NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s
        (realification_lowerCentralSeries_eq_bot hnil) ⧸ Λ.map realificationHom))
    (hphi : ∀ v, phi v = QuotientGroup.mk
      (z * (⟨(e.baseChange ℝ).equivFun.symm v⟩ : NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s
        (realification_lowerCentralSeries_eq_bot hnil))))
    (F : (NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s
      (realification_lowerCentralSeries_eq_bot hnil) ⧸ Λ.map realificationHom) → ℝ)
    (hF : Function.support F ⊆ phi.target) (Phi : PatchKernel d)
    (hPhi : ∀ v, Phi.value v = chartCoordinateKernel phi F ((B : ℝ) • v)) :
    (realOrderedSlots (e.baseChange ℝ) (realification_lowerCentralSeries_eq_bot hnil)
      (B : ℝ) (z⁻¹ * g)).patchValue Phi = F (QuotientGroup.mk g) := by
  let q : NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil) ≃
      (Fin d → ℝ) :=
    { toFun := fun a => (e.baseChange ℝ).equivFun a.coord
      invFun := fun v => ⟨(e.baseChange ℝ).equivFun.symm v⟩
      left_inv := fun a => NilpotentLieBCHGroup.ext
        ((e.baseChange ℝ).equivFun.symm_apply_apply a.coord)
      right_inv := fun v => (e.baseChange ℝ).equivFun.apply_symm_apply v }
  apply triangular_patchValue_eq_chartObservable (Λ.map realificationHom)
    q (realIntegralOrderedBasisProduct e hnil B)
    (realIntegralOrderedBasisProduct_mem e hnil Λ B hgrid)
    (he.exists_realIntegralOrderedBasisProduct hnil Λ B hgrid) z g phi hphi F hF
    _ Phi (B : ℝ) hPhi
  intro b
  exact he.real_baseChange.smul_realOrderedSlots_residual
    (realification_lowerCentralSeries_eq_bot hnil) (B : ℝ)
    (by exact_mod_cast hB.ne') (z⁻¹ * g) b

end Erdos3.IsCentralLieBasis

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.RealCoordinatePolynomialSymbol
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped TensorProduct

variable {σ τ R S V : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup V] [Module R V] [Module S V] [IsScalarTower R S V]

theorem eval₂_substitute (f : σ → MvPolynomial τ R) (x : τ → S)
    (p : VectorPolynomial σ R V) :
    eval₂ x (substitute f p) = eval₂ (fun i => MvPolynomial.aeval x (f i)) p := by
  induction p using TensorProduct.inductionOn with
  | tmul q v =>
      simp only [substitute_tmul, eval₂_tmul]
      rw [MvPolynomial.comp_aeval_apply]
  | add p q hp hq => simp only [map_add, hp, hq]

end Erdos3.VectorPolynomial

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ τ L : Type*} [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] {s : ℕ} (F : NilpotentLieFiltration L s)

theorem polynomialOrbitSubstitute_realEval {w : σ → ℕ} {v : τ → ℕ}
    (f : σ → MvPolynomial τ ℚ) (hf : ∀ i, f i ∈ weightedSupportLE v (w i))
    (p : F.PolynomialOrbit w) (x : τ → ℝ) :
    F.polynomialOrbitRealEval v x (F.polynomialOrbitSubstitute f hf p) =
      F.polynomialOrbitRealEval w (fun i => MvPolynomial.aeval x (f i)) p := by
  apply NilpotentLieBCHGroup.ext
  exact eval₂_substitute f x p.log

theorem polynomialOrbitRealEval_constant (w : σ → ℕ) (a : F.Group) (x : σ → ℝ) :
    F.polynomialOrbitRealEval w x (F.constantPolynomialOrbit w a) = a := by
  apply NilpotentLieBCHGroup.ext
  change eval₂ x (monomial 0 a.coord) = a.coord
  rw [eval₂_monomial, Finsupp.prod_zero_index, one_smul]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem real_adapted_coordinate_degree (e : Basis ι ℚ L) (omega : ι → ℕ)
    (hlayer : ∀ k, F.layer k = Submodule.span ℚ (e '' {j | k ≤ omega j}))
    {w : σ → ℕ} (p : F.realification.PolynomialOrbit w) (j : ι) :
    coordinate ((e.baseChange ℝ).coord j).toAddMonoidHom p.log ∈
      weightedSupportLE w (omega j) := by
  rw [mem_weightedSupportLE_iff, scalar_weightedDegree_le_iff]
  intro α hα
  rw [coeff_coordinate]
  change (e.baseChange ℝ).repr (coefficients p.log α) j = 0
  have hm := (F.realification.adapted_iff_coefficients w p.log).mp p.adapted α
  change coefficients p.log α ∈ (F.realLayer (Finsupp.weight w α)).toSubmodule at hm
  rw [F.realLayer_eq_span_basis e _ _ (hlayer _), (e.baseChange ℝ).mem_span_image] at hm
  by_contra h
  exact (not_le_of_gt hα) (hm (Finsupp.mem_support_iff.mpr h))

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {d s : ℕ}
  (F : NilpotentLieFiltration L s) (e : Basis (Fin d) ℚ L) (omega : Fin d → ℕ)
  (hlayer : ∀ k, F.layer k = Submodule.span ℚ (e '' {j | k ≤ omega j}))

include hlayer

theorem real_scaled_adapted_basis_mem (B : ℝ) (j : Fin d) :
    B • (e.baseChange ℝ) j ∈ F.realification.layer (omega j) := by
  change B • (e.baseChange ℝ) j ∈ (F.realLayer (omega j)).toSubmodule
  rw [F.realLayer_eq_span_basis e _ _ (hlayer _)]
  exact Submodule.smul_mem _ B (Submodule.subset_span ⟨j, by simp, rfl⟩)

noncomputable def orderedSlotFactor (B : ℝ) (i j : Fin d) :
    F.realification.PolynomialOrbit (patchVariableWeight (σ := σ) omega i) := by
  classical
  exact if h : j.val < i.val then
    polynomialOrbitOfLog
      (monomial (Finsupp.single (Sum.inr (⟨j.val, h⟩ : Fin i.val)) 1)
        (B • (e.baseChange ℝ) j)) (by
      apply (F.realification.mem_adaptedSubmodule _ _).mp
      apply F.realification.monomial_mem_adaptedSubmodule
      simpa only [Finsupp.weight_single, one_smul, patchVariableWeight,
        Sum.elim_inr, earlierSlot, Fin.eta] using
        F.real_scaled_adapted_basis_mem e omega hlayer B j)
  else 1

theorem orderedSlotFactor_realEval (B : ℝ) (i j : Fin d)
    (u : σ → ℝ) (v : Fin d → ℝ) :
    F.realification.polynomialOrbitRealEval (patchVariableWeight omega i)
      (Sum.elim u (fun k => v (earlierSlot i k)))
      (F.orderedSlotFactor e omega hlayer B i j) =
      (⟨(if j.val < i.val then B * v j else 0) • (e.baseChange ℝ) j⟩ :
        F.realification.Group) := by
  classical
  by_cases h : j.val < i.val
  · apply NilpotentLieBCHGroup.ext
    simp only [orderedSlotFactor, dite_eq_left h, polynomialOrbitRealEval_coord,
      polynomialOrbitOfLog_log, eval₂_monomial, pow_zero, Finsupp.prod_single_index,
      pow_one, Sum.elim_inr, earlierSlot, Fin.eta, ite_eq_left h, smul_smul]
    rw [mul_comm]
  · simp only [orderedSlotFactor, dite_eq_right h, map_one, ite_eq_right h, zero_smul]
    rfl

noncomputable def orderedSlotOrbit (B : ℝ) (a : F.realification.Group)
    (p : F.realification.PolynomialOrbit (fun _ : σ => 1)) (i : Fin d) :
    F.realification.PolynomialOrbit (patchVariableWeight (σ := σ) omega i) :=
  F.realification.constantPolynomialOrbit _ a *
    F.realification.polynomialOrbitSubstitute
      (w := fun _ : σ => 1) (v := patchVariableWeight omega i)
      (fun x => (MvPolynomial.X (Sum.inl x) : MvPolynomial (σ ⊕ Fin i.val) ℚ))
      (by
        intro x
        simpa only [patchVariableWeight, Sum.elim_inl] using
          (weightedSupportLE_X (R := ℚ) (patchVariableWeight (σ := σ) omega i) (Sum.inl x))) p *
    ((List.finRange d).map (F.orderedSlotFactor e omega hlayer B i)).prod

theorem orderedSlotOrbit_realEval (B : ℝ) (a : F.realification.Group)
    (p : F.realification.PolynomialOrbit (fun _ : σ => 1)) (i : Fin d)
    (u : σ → ℝ) (v : Fin d → ℝ) :
    F.realification.polynomialOrbitRealEval (patchVariableWeight omega i)
      (Sum.elim u (fun k => v (earlierSlot i k)))
      (F.orderedSlotOrbit e omega hlayer B a p i) =
      a * F.realification.polynomialOrbitRealEval (fun _ : σ => 1) u p *
        realOrderedBasisProduct (e.baseChange ℝ) F.realification.lowerCentralSeries_eq_bot
          (fun j => if j.val < i.val then B * v j else 0) := by
  classical
  simp only [orderedSlotOrbit, map_mul, polynomialOrbitRealEval_constant,
    map_list_prod, List.map_map, Function.comp_def, orderedSlotFactor_realEval]
  rw [F.realification.polynomialOrbitSubstitute_realEval]
  simp only [MvPolynomial.aeval_X, Sum.elim_inl]
  rfl

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s)
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hlayers : ∀ k, F.layer k = Submodule.span ℚ (b '' {i | k ≤ ω i}))
    (v : σ → ℕ) (P : ι → MvPolynomial σ ℝ)
    (hP : ∀ i, P i ∈ weightedSupportLE v (ω i))

include hlayers hP

theorem real_ofCoordinates_adapted :
    F.realification.Adapted v (ofCoordinates (R := ℚ) (b.baseChange ℝ) P) := by
  classical
  apply (F.realification.adapted_iff_coefficients v _).mpr
  intro α
  change coefficients (ofCoordinates (R := ℚ) (b.baseChange ℝ) P) α ∈
    (F.realLayer (Finsupp.weight v α)).toSubmodule
  rw [coefficients_ofCoordinates, F.realLayer_eq_span_basis b _ _ (hlayers _)]
  apply Submodule.sum_mem
  intro i _
  by_cases hα : Finsupp.weight v α ≤ ω i
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hα, rfl⟩)
  · have hc : (P i).coeff α = 0 := by
      by_contra hne
      exact hα (hP i (MvPolynomial.mem_support_iff.mpr hne))
    rw [hc, zero_smul]
    exact Submodule.zero_mem _

noncomputable def realCoordinatePolynomialOrbit : F.realification.PolynomialOrbit v :=
  polynomialOrbitOfLog (ofCoordinates (R := ℚ) (b.baseChange ℝ) P)
    (F.real_ofCoordinates_adapted b ω hlayers v P hP)

@[simp] theorem realCoordinatePolynomialOrbit_log :
    (F.realCoordinatePolynomialOrbit b ω hlayers v P hP).log =
      ofCoordinates (R := ℚ) (b.baseChange ℝ) P := rfl

theorem realCoordinatePolynomialOrbit_coefficients (α : σ →₀ ℕ) :
    coefficients (F.realCoordinatePolynomialOrbit b ω hlayers v P hP).log α =
      ∑ i, (P i).coeff α • (b.baseChange ℝ) i :=
  coefficients_ofCoordinates (b.baseChange ℝ) P α

@[simp] theorem realCoordinatePolynomialOrbit_coordinate (i : ι) :
    coordinate ((b.baseChange ℝ).coord i).toAddMonoidHom
      (F.realCoordinatePolynomialOrbit b ω hlayers v P hP).log = P i :=
  coordinate_ofCoordinates (b.baseChange ℝ) P i

theorem realCoordinatePolynomialOrbit_eval_coordinates (u : σ → ℝ) (i : ι) :
    (b.baseChange ℝ).repr
      (F.realification.polynomialOrbitRealEval v u
        (F.realCoordinatePolynomialOrbit b ω hlayers v P hP)).coord i =
      MvPolynomial.eval u (P i) := by
  change (b.baseChange ℝ).coord i
    (eval₂ u (F.realCoordinatePolynomialOrbit b ω hlayers v P hP).log) = _
  rw [coordinate_eval₂, realCoordinatePolynomialOrbit_coordinate]

theorem exists_real_coordinate_polynomialOrbit :
    ∃ p : F.realification.PolynomialOrbit v,
      p.log = ofCoordinates (R := ℚ) (b.baseChange ℝ) P ∧
      ∀ u : σ → ℝ, ∀ i, (b.baseChange ℝ).repr
        (F.realification.polynomialOrbitRealEval v u p).coord i =
          MvPolynomial.eval u (P i) :=
  ⟨F.realCoordinatePolynomialOrbit b ω hlayers v P hP, rfl,
    F.realCoordinatePolynomialOrbit_eval_coordinates b ω hlayers v P hP⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {d s : ℕ}
  (F : NilpotentLieFiltration L s) (e : Basis (Fin d) ℚ L) (omega : Fin d → ℕ)
  (hlayer : ∀ k, F.layer k = Submodule.span ℚ (e '' {j | k ≤ omega j}))

theorem orderedSlotOrbit_coordinate (he : IsCentralLieBasis e) (B : ℝ)
    (a : F.realification.Group) (p : F.realification.PolynomialOrbit (fun _ : σ => 1))
    (i : Fin d) (u : σ → ℝ) (v : Fin d → ℝ) :
    MvPolynomial.eval (Sum.elim u (fun k => v (earlierSlot i k)))
      (coordinate ((e.baseChange ℝ).coord i).toAddMonoidHom
        (F.orderedSlotOrbit e omega hlayer B a p i).log) =
      (e.baseChange ℝ).repr
        ((a * F.realification.polynomialOrbitRealEval (fun _ : σ => 1) u p) *
          realOrderedBasisPrefixProduct (e.baseChange ℝ)
            F.realification.lowerCentralSeries_eq_bot i.val (fun j => B * v j)).coord i := by
  rw [← coordinate_eval₂]
  change (e.baseChange ℝ).repr
    (F.realification.polynomialOrbitRealEval _ _
      (F.orderedSlotOrbit e omega hlayer B a p i)).coord i = _
  rw [F.orderedSlotOrbit_realEval,
    he.real_baseChange.mul_realOrderedBasisProduct_coordinate,
    ite_eq_right (lt_irrefl i.val), add_zero]
  have hp : realOrderedBasisPrefixProduct (e.baseChange ℝ)
      F.realification.lowerCentralSeries_eq_bot i.val
      (fun j => if j.val < i.val then B * v j else 0) =
      realOrderedBasisPrefixProduct (e.baseChange ℝ)
        F.realification.lowerCentralSeries_eq_bot i.val (fun j => B * v j) := by
    apply realOrderedBasisPrefixProduct_congr
    intro j hj
    exact ite_eq_left hj
  rw [hp]

noncomputable def orderedPolynomialSlots (B : ℝ) (a : F.realification.Group)
    (p : F.realification.PolynomialOrbit (fun _ : σ => 1)) : PolynomialSlots σ d omega where
  center i := MvPolynomial.C (-1 / B) *
    coordinate ((e.baseChange ℝ).coord i).toAddMonoidHom
      (F.orderedSlotOrbit e omega hlayer B a p i).log
  degree i := by
    simpa only [zero_add] using weightedSupportLE_mul
      (weightedSupportLE_C (patchVariableWeight omega i) 0 (-1 / B))
      (F.real_adapted_coordinate_degree e omega hlayer
        (F.orderedSlotOrbit e omega hlayer B a p i) i)

theorem orderedPolynomialSlots_slots (he : IsCentralLieBasis e) (B : ℝ)
    (a : F.realification.Group) (p : F.realification.PolynomialOrbit (fun _ : σ => 1))
    (u : σ → ℝ) :
    (F.orderedPolynomialSlots e omega hlayer B a p).slots u =
      realOrderedSlots (e.baseChange ℝ) F.realification.lowerCentralSeries_eq_bot B
        (a * F.realification.polynomialOrbitRealEval (fun _ : σ => 1) u p) := by
  apply TriangularSlots.ext
  intro v i
  change MvPolynomial.aeval (Sum.elim u (fun k => v (earlierSlot i k)))
    (MvPolynomial.C (-1 / B) * coordinate ((e.baseChange ℝ).coord i).toAddMonoidHom
      (F.orderedSlotOrbit e omega hlayer B a p i).log) = _
  rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_eq_eval,
    F.orderedSlotOrbit_coordinate e omega hlayer he]
  dsimp only [realOrderedSlots]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, div_eq_mul_inv]
  ring

noncomputable def orderedPolynomialPatch (hpos : ∀ i, 1 ≤ omega i)
    (hmax : ∀ i, omega i ≤ s) (hmono : Monotone omega) (B : ℝ)
    (a : F.realification.Group) (p : F.realification.PolynomialOrbit (fun _ : σ => 1))
    (Phi : PatchKernel d) : PolynomialPatch σ s d where
  weight := omega
  weight_pos := hpos
  weight_le := hmax
  weight_mono := hmono
  form := F.orderedPolynomialSlots e omega hlayer B a p
  kernel := Phi

theorem orderedPolynomialPatch_value (he : IsCentralLieBasis e)
    (hpos : ∀ i, 1 ≤ omega i) (hmax : ∀ i, omega i ≤ s) (hmono : Monotone omega)
    (B : ℝ) (a : F.realification.Group)
    (p : F.realification.PolynomialOrbit (fun _ : σ => 1)) (Phi : PatchKernel d)
    (u : σ → ℝ) :
    (F.orderedPolynomialPatch e omega hlayer hpos hmax hmono B a p Phi).value u =
      (realOrderedSlots (e.baseChange ℝ) F.realification.lowerCentralSeries_eq_bot B
        (a * F.realification.polynomialOrbitRealEval (fun _ : σ => 1) u p)).patchValue Phi := by
  change ((F.orderedPolynomialSlots e omega hlayer B a p).slots u).patchValue Phi = _
  rw [F.orderedPolynomialSlots_slots e omega hlayer he]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (w : σ → ℕ)

noncomputable def realExtendedSymbolMap :
    (ℝ ⊗[ℚ] F.adaptedLieSubalgebra w) →ₗ⁅ℚ⁆ F.RealPolynomialSymbol w :=
  LieAlgebra.ExtendScalars.map (AlgHom.id ℚ ℝ) (F.polynomialSymbolMap w)

theorem realSymbolOfPolynomial_realAdaptedPolynomialMap
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra w) :
    F.realSymbolOfPolynomial b ω hlayers w (F.realAdaptedPolynomialMap w x) =
      F.realExtendedSymbolMap w x := by
  induction x using TensorProduct.inductionOn with
  | tmul a p =>
    apply ((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ).repr.injective
    ext z
    rw [F.realSymbolOfPolynomial_coordinate, F.realAdaptedPolynomialMap_coefficient_tmul]
    change (b.baseChange ℝ).repr (a ⊗ₜ[ℚ] coefficients (p : VectorPolynomial σ ℚ L) z.val.1) z.val.2 =
      ((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ).repr
        (a ⊗ₜ[ℚ] F.polynomialSymbolMap w p) z
    rw [Basis.baseChange_repr_tmul, Basis.baseChange_repr_tmul, F.polynomialSymbolBasis_repr_map]
  | add x y hx hy => simp only [map_add, hx, hy]

noncomputable def realPolynomialSymbolMap :
    F.realification.adaptedLieSubalgebra w →ₗ⁅ℚ⁆ F.RealPolynomialSymbol w where
  toLinearMap := (F.realSymbolOfPolynomial b ω hlayers w).comp
    (F.realification.adaptedLieSubalgebra w).incl.toLinearMap
  map_lie' {p q} := by
    change F.realSymbolOfPolynomial b ω hlayers w (↑⁅p, q⁆) =
      ⁅F.realSymbolOfPolynomial b ω hlayers w p, F.realSymbolOfPolynomial b ω hlayers w q⁆
    obtain ⟨x, rfl⟩ := F.realAdaptedPolynomialTensor_surjective w b ω hlayers p
    obtain ⟨y, rfl⟩ := F.realAdaptedPolynomialTensor_surjective w b ω hlayers q
    rw [← (F.realAdaptedPolynomialTensor w).map_lie x y]
    simp only [F.realAdaptedPolynomialTensor_coe, F.realSymbolOfPolynomial_realAdaptedPolynomialMap]
    exact (F.realExtendedSymbolMap w).map_lie x y

@[simp] theorem realPolynomialSymbolMap_apply (p : F.realification.adaptedLieSubalgebra w) :
    F.realPolynomialSymbolMap b ω hlayers w p = F.realSymbolOfPolynomial b ω hlayers w p := rfl

@[simp] theorem realPolynomialSymbolMap_representative (x : F.RealPolynomialSymbol w) :
    F.realPolynomialSymbolMap b ω hlayers w (F.realAdaptedSymbolRepresentative b ω hlayers w x) = x := by
  rw [F.realPolynomialSymbolMap_apply, F.realAdaptedSymbolRepresentative_coe,
    F.realSymbolOfPolynomial_representative]

theorem realPolynomialSymbolMap_surjective :
    Function.Surjective (F.realPolynomialSymbolMap b ω hlayers w) :=
  fun x => ⟨F.realAdaptedSymbolRepresentative b ω hlayers w x,
    F.realPolynomialSymbolMap_representative b ω hlayers w x⟩

theorem realPolynomialSymbolMap_eq_zero_iff (p : F.realification.adaptedLieSubalgebra w) :
    F.realPolynomialSymbolMap b ω hlayers w p = 0 ↔
      F.realification.polynomialSymbolMap w p = 0 := by
  rw [F.realPolynomialSymbolMap_apply, F.realSymbolOfPolynomial_eq_zero_iff,
    F.realification.polynomialSymbolMap_eq_zero_iff]

noncomputable def realPolynomialSymbolHom :
    (F.realification.adaptedPolynomialFiltration w).Group →* F.RealPolynomialSymbolGroup w :=
  NilpotentLieBCHGroup.map (F.realPolynomialSymbolMap b ω hlayers w)

@[simp] theorem realPolynomialSymbolHom_coord
    (g : (F.realification.adaptedPolynomialFiltration w).Group) :
    (F.realPolynomialSymbolHom b ω hlayers w g).coord =
      F.realPolynomialSymbolMap b ω hlayers w g.coord := rfl

noncomputable def realPolynomialSymbolLift (g : F.RealPolynomialSymbolGroup w) :
    (F.realification.adaptedPolynomialFiltration w).Group :=
  ⟨F.realAdaptedSymbolRepresentative b ω hlayers w g.coord⟩

@[simp] theorem realPolynomialSymbolHom_lift (g : F.RealPolynomialSymbolGroup w) :
    F.realPolynomialSymbolHom b ω hlayers w (F.realPolynomialSymbolLift b ω hlayers w g) = g := by
  apply NilpotentLieBCHGroup.ext
  simp only [F.realPolynomialSymbolHom_coord, realPolynomialSymbolLift,
    F.realPolynomialSymbolMap_representative]

theorem realPolynomialSymbolHom_surjective :
    Function.Surjective (F.realPolynomialSymbolHom b ω hlayers w) :=
  fun g => ⟨F.realPolynomialSymbolLift b ω hlayers w g,
    F.realPolynomialSymbolHom_lift b ω hlayers w g⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module NilpotentLieBCHGroup
open scoped TensorProduct

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {d s : ℕ}
  (F : NilpotentLieFiltration L s) (e : Basis (Fin d) ℚ L) (omega : Fin d → ℕ)
  (hlayer : ∀ k, F.layer k = Submodule.span ℚ (e '' {j | k ≤ omega j}))
  (Λ : Subgroup F.Group) [MetricSpace (F.realification.Group ⧸ Λ.map realificationHom)]

theorem orderedPolynomialPatch_chart_value (he : IsCentralLieBasis e)
    (hpos : ∀ i, 1 ≤ omega i) (hmax : ∀ i, omega i ≤ s) (hmono : Monotone omega)
    (B : ℕ) (hB : 0 < B) (hgrid : bchSubgroupCoordinates e Λ = scaledIntegerGrid B)
    (z : F.realification.Group) (p : F.realification.PolynomialOrbit (fun _ : σ => 1))
    (phi : OpenPartialHomeomorph (Fin d → ℝ) (F.realification.Group ⧸ Λ.map realificationHom))
    (hphi : ∀ v, phi v = QuotientGroup.mk
      (z * (⟨(e.baseChange ℝ).equivFun.symm v⟩ : F.realification.Group)))
    (f : (F.realification.Group ⧸ Λ.map realificationHom) → ℝ)
    (hf : Function.support f ⊆ phi.target) (Phi : PatchKernel d)
    (hPhi : ∀ v, Phi.value v = chartCoordinateKernel phi f ((B : ℝ) • v)) (u : σ → ℝ) :
    (F.orderedPolynomialPatch e omega hlayer hpos hmax hmono (B : ℝ) z⁻¹ p Phi).value u =
      f (QuotientGroup.mk (F.realification.polynomialOrbitRealEval (fun _ : σ => 1) u p)) := by
  rw [F.orderedPolynomialPatch_value e omega hlayer he]
  exact he.realOrderedSlots_patchValue F.lowerCentralSeries_eq_bot Λ B hB hgrid z
    (F.realification.polynomialOrbitRealEval (fun _ : σ => 1) u p) phi hphi f hf Phi hPhi

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

open MvPolynomial

theorem weightedHomogeneousComponent_mem_weightedSupportLE
    {σ R : Type*} [CommRing R] (v : σ → ℕ) (d : ℕ) (P : MvPolynomial σ R) :
    weightedHomogeneousComponent v d P ∈ weightedSupportLE v d := by
  intro α hα
  exact (weightedHomogeneousComponent_isWeightedHomogeneous d P
    (MvPolynomial.mem_support_iff.mp hα)).le

namespace NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s)
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hlayers : ∀ k, F.layer k = Submodule.span ℚ (b '' {i | k ≤ ω i}))
    (v : σ → ℕ) (P : ι → MvPolynomial σ ℝ)

private theorem repr_coefficients_ofCoordinates (α : σ →₀ ℕ) (i : ι) :
    (b.baseChange ℝ).repr (coefficients
      (ofCoordinates (R := ℚ) (b.baseChange ℝ) P) α) i = (P i).coeff α := by
  exact congrArg (fun polynomial : MvPolynomial σ ℝ => polynomial.coeff α)
    (coordinate_ofCoordinates (R := ℚ) (b.baseChange ℝ) P i)

theorem realSymbolRepresentative_ofCoordinates :
    F.realSymbolRepresentative b ω hlayers v
      (F.realSymbolOfPolynomial b ω hlayers v
        (ofCoordinates (R := ℚ) (b.baseChange ℝ) P)) =
      ofCoordinates (R := ℚ) (b.baseChange ℝ)
        (fun i => weightedHomogeneousComponent v (ω i) (P i)) := by
  classical
  apply coefficients.injective
  apply Finsupp.ext
  intro α
  apply (b.baseChange ℝ).repr.injective
  ext i
  by_cases h : Finsupp.weight v α = ω i
  · have hc := F.realSymbolRepresentative_coefficient b ω hlayers v
      (F.realSymbolOfPolynomial b ω hlayers v
        (ofCoordinates (R := ℚ) (b.baseChange ℝ) P)) ⟨(α, i), h⟩
    have hs := F.realSymbolOfPolynomial_coordinate b ω hlayers v
      (ofCoordinates (R := ℚ) (b.baseChange ℝ) P) ⟨(α, i), h⟩
    rw [hc, hs, repr_coefficients_ofCoordinates, repr_coefficients_ofCoordinates,
      coeff_weightedHomogeneousComponent, ite_eq_left h]
  · rw [F.realSymbolRepresentative_coefficient_of_ne b ω hlayers v _ α i h,
      repr_coefficients_ofCoordinates, coeff_weightedHomogeneousComponent, ite_eq_right h]

theorem realSymbolOfPolynomial_ofCoordinates_top :
    F.realSymbolOfPolynomial b ω hlayers v
      (ofCoordinates (R := ℚ) (b.baseChange ℝ) P) =
    F.realSymbolOfPolynomial b ω hlayers v
      (ofCoordinates (R := ℚ) (b.baseChange ℝ)
        (fun i => weightedHomogeneousComponent v (ω i) (P i))) := by
  rw [← F.realSymbolRepresentative_ofCoordinates b ω hlayers v P]
  exact (F.realSymbolOfPolynomial_representative b ω hlayers v _).symm

variable (hP : ∀ i, P i ∈ weightedSupportLE v (ω i))

theorem realCoordinatePolynomialOrbit_symbol_top :
    F.realPolynomialSymbolHom b ω hlayers v
      (F.realification.polynomialOrbitCoordinates v
        (F.realCoordinatePolynomialOrbit b ω hlayers v P hP)) =
    F.realPolynomialSymbolHom b ω hlayers v
      (F.realification.polynomialOrbitCoordinates v
        (F.realCoordinatePolynomialOrbit b ω hlayers v
          (fun i => weightedHomogeneousComponent v (ω i) (P i))
          (fun i => weightedHomogeneousComponent_mem_weightedSupportLE v (ω i) (P i)))) := by
  apply NilpotentLieBCHGroup.ext
  simp only [realPolynomialSymbolHom_coord, realPolynomialSymbolMap_apply,
    polynomialOrbitCoordinates_log, realCoordinatePolynomialOrbit_log]
  exact F.realSymbolOfPolynomial_ofCoordinates_top b ω hlayers v P

theorem realCoordinatePolynomialOrbit_symbol_eq_of_top
    (Q : ι → MvPolynomial σ ℝ)
    (hQ : ∀ i, Q i ∈ weightedSupportLE v (ω i))
    (hPQ : ∀ i, weightedHomogeneousComponent v (ω i) (P i) = Q i) :
    F.realPolynomialSymbolHom b ω hlayers v
      (F.realification.polynomialOrbitCoordinates v
        (F.realCoordinatePolynomialOrbit b ω hlayers v P hP)) =
    F.realPolynomialSymbolHom b ω hlayers v
      (F.realification.polynomialOrbitCoordinates v
        (F.realCoordinatePolynomialOrbit b ω hlayers v Q hQ)) := by
  apply NilpotentLieBCHGroup.ext
  simp only [realPolynomialSymbolHom_coord, realPolynomialSymbolMap_apply,
    polynomialOrbitCoordinates_log, realCoordinatePolynomialOrbit_log]
  rw [F.realSymbolOfPolynomial_ofCoordinates_top b ω hlayers v P, funext hPQ]

theorem realCoordinatePolynomialOrbit_symbol_representative :
    F.realSymbolRepresentative b ω hlayers v
      (F.realPolynomialSymbolHom b ω hlayers v
        (F.realification.polynomialOrbitCoordinates v
          (F.realCoordinatePolynomialOrbit b ω hlayers v P hP))).coord =
      ofCoordinates (R := ℚ) (b.baseChange ℝ)
        (fun i => weightedHomogeneousComponent v (ω i) (P i)) := by
  simp only [realPolynomialSymbolHom_coord, realPolynomialSymbolMap_apply,
    polynomialOrbitCoordinates_log, realCoordinatePolynomialOrbit_log]
  rw [realSymbolRepresentative_ofCoordinates]

end NilpotentLieFiltration

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AssociatedGradedBasisIndependence
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

noncomputable def gradedPieceProjection (j : ℕ) : L →ₗ[ℚ] F.AssociatedGraded :=
  (F.associatedGradedBasis b ω hlayers).repr.symm.toLinearMap.comp
    (b.repr.toLinearMap.comp (basisGradeProjection b ω j))

theorem gradedPieceProjection_coordinate (j : ℕ) (v : L) (i : ι) :
    (F.associatedGradedBasis b ω hlayers).repr (F.gradedPieceProjection b ω hlayers j v) i =
      if ω i = j then b.repr v i else 0 := by
  simp only [gradedPieceProjection, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, basisGradeProjection_repr]

theorem gradedPieceProjection_eq_pieceMap (j : ℕ) (v : F.layer j) :
    F.gradedPieceProjection b ω hlayers j v = F.associatedGradedPieceMap j v := by
  apply (F.associatedGradedBasis b ω hlayers).repr.injective
  ext i
  rw [F.gradedPieceProjection_coordinate, F.associatedGradedPieceMap_coordinate]
  simp only [eq_comm]

theorem gradedRefiltrationLayer_eq_inf_comap (U : LieSubalgebra ℚ F.AssociatedGraded) (j : ℕ) :
    F.gradedRefiltrationLayer U j =
      F.layer j ⊓ U.toSubmodule.comap (F.gradedPieceProjection b ω hlayers j) := by
  ext v
  rw [F.mem_gradedRefiltrationLayer, Submodule.mem_inf, Submodule.mem_comap]
  constructor
  · rintro ⟨hv, hU⟩
    exact ⟨hv, (F.gradedPieceProjection_eq_pieceMap b ω hlayers j ⟨v, hv⟩).symm ▸ hU⟩
  · rintro ⟨hv, hU⟩
    exact ⟨hv, F.gradedPieceProjection_eq_pieceMap b ω hlayers j ⟨v, hv⟩ ▸ hU⟩

theorem real_gradedPieceProjection_coordinate (j : ℕ) (v : ℝ ⊗[ℚ] L) (i : ι) :
    ((F.associatedGradedBasis b ω hlayers).baseChange ℝ).repr
      ((F.gradedPieceProjection b ω hlayers j).baseChange ℝ v) i =
      if ω i = j then (b.baseChange ℝ).repr v i else 0 := by
  induction v using TensorProduct.inductionOn with
  | tmul a v =>
    rw [LinearMap.baseChange_tmul, Basis.baseChange_repr_tmul,
      F.gradedPieceProjection_coordinate, Basis.baseChange_repr_tmul]
    split_ifs <;> simp only [zero_smul]
  | add v z hv hz =>
    simp only [map_add, Finsupp.add_apply, hv, hz]
    split_ifs <;> simp only [add_zero]

theorem realGradedSymbolPolynomial_coefficient_of_polynomial
    (w : σ → ℕ) (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) (α : σ →₀ ℕ) :
    coefficients (F.realGradedSymbolPolynomial b ω hlayers w
      (F.realSymbolOfPolynomial b ω hlayers w p)) α =
        (F.gradedPieceProjection b ω hlayers (Finsupp.weight w α)).baseChange ℝ (coefficients p α) := by
  apply ((F.associatedGradedBasis b ω hlayers).baseChange ℝ).repr.injective
  ext i
  rw [F.real_gradedPieceProjection_coordinate]
  by_cases h : Finsupp.weight w α = ω i
  · rw [ite_eq_left h.symm]
    exact (F.realGradedSymbolPolynomial_coordinate b ω hlayers w _ ⟨(α, i), h⟩).trans
      (F.realSymbolOfPolynomial_coordinate b ω hlayers w p ⟨(α, i), h⟩)
  · rw [ite_eq_right (Ne.symm h)]
    exact F.realGradedSymbolPolynomial_coordinate_of_ne b ω hlayers w _ α i h

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {L ι κ : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hb : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem associatedGradedPieceMap_repr_symm (j : ℕ) (x : F.layer j) :
    b.repr.symm ((F.associatedGradedBasis b ω hb).repr (F.associatedGradedPieceMap j x)) =
      basisGradeProjection b ω j x.val := by
  apply b.repr.injective
  ext i
  rw [b.repr.apply_symm_apply, F.associatedGradedPieceMap_coordinate,
    basisGradeProjection_repr]
  simp only [eq_comm]

theorem associatedGradedBasis_repr_symm_eq_projection
    (c : Basis κ ℚ L) (ν : κ → ℕ)
    (hc : ∀ j, F.layer j = Submodule.span ℚ (c '' {i | j ≤ ν i})) (i : κ) :
    b.repr.symm ((F.associatedGradedBasis b ω hb).repr
      (F.associatedGradedBasis c ν hc i)) = basisGradeProjection b ω (ν i) (c i) := by
  rw [← F.associatedGradedPieceMap_basis c ν hc (ν i) i le_rfl rfl]
  exact F.associatedGradedPieceMap_repr_symm b ω hb (ν i) _

theorem associatedGradedBasis_repr_change
    (c : Basis κ ℚ L) (ν : κ → ℕ)
    (hc : ∀ j, F.layer j = Submodule.span ℚ (c '' {i | j ≤ ν i})) (i : κ) (k : ι) :
    (F.associatedGradedBasis b ω hb).repr (F.associatedGradedBasis c ν hc i) k =
      if ω k = ν i then b.repr (c i) k else 0 := by
  have h := congrArg (fun x : L => b.repr x k)
    (F.associatedGradedBasis_repr_symm_eq_projection b ω hb c ν hc i)
  simpa only [b.repr.apply_symm_apply, basisGradeProjection_repr] using h

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {ι κ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s)
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hb : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem associatedGradedBasis_projection_pieceMap (r j : ℕ) (x : F.layer j) :
    basisGradeProjection (F.associatedGradedBasis b ω hb) ω r (F.associatedGradedPieceMap j x) =
      if j = r then F.associatedGradedPieceMap j x else 0 := by
  classical
  apply (F.associatedGradedBasis b ω hb).repr.injective
  ext i
  rw [basisGradeProjection_repr, F.associatedGradedPieceMap_coordinate]
  split_ifs <;> simp_all only [F.associatedGradedPieceMap_coordinate,
    map_zero, Finsupp.zero_apply, ite_true, ite_false, eq_comm, not_true_eq_false]

theorem associatedGradedBasis_projection_independent
    (c : Basis κ ℚ L) (ν : κ → ℕ)
    (hc : ∀ j, F.layer j = Submodule.span ℚ (c '' {i | j ≤ ν i})) (r : ℕ) :
    basisGradeProjection (F.associatedGradedBasis b ω hb) ω r =
      basisGradeProjection (F.associatedGradedBasis c ν hc) ν r := by
  apply (F.associatedGradedBasis b ω hb).ext
  intro i
  rw [← F.associatedGradedPieceMap_basis b ω hb (ω i) i le_rfl rfl,
    F.associatedGradedBasis_projection_pieceMap b ω hb,
    F.associatedGradedBasis_projection_pieceMap c ν hc]

theorem associatedGradedBasis_gradedSubmodule_independent
    (c : Basis κ ℚ L) (ν : κ → ℕ)
    (hc : ∀ j, F.layer j = Submodule.span ℚ (c '' {i | j ≤ ν i}))
    (U : Submodule ℚ F.AssociatedGraded) :
    BasisGradedSubmodule (F.associatedGradedBasis b ω hb) ω U ↔
      BasisGradedSubmodule (F.associatedGradedBasis c ν hc) ν U := by
  unfold BasisGradedSubmodule
  simp only [F.associatedGradedBasis_projection_independent b ω hb c ν hc]

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.ShiftedGradedPolynomial
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (w : σ → ℕ)

noncomputable def shiftedGradedPolynomial (k : ℕ) :
    VectorPolynomial σ ℚ L →ₗ[ℚ] VectorPolynomial σ ℚ F.AssociatedGraded where
  toFun p := coefficients.symm (Finsupp.onFinset (coefficients p).support
    (fun α => F.gradedPieceProjection b ω hlayers (Finsupp.weight w α + k) (coefficients p α)) (by
      intro α hα
      apply Finsupp.mem_support_iff.mpr
      intro hc
      apply hα
      rw [hc, map_zero]))
  map_add' p q := by
    apply coefficients.injective
    apply Finsupp.ext
    intro α
    simp only [LinearEquiv.apply_symm_apply, Finsupp.onFinset_apply, map_add, Finsupp.add_apply]
  map_smul' c p := by
    apply coefficients.injective
    apply Finsupp.ext
    intro α
    simp only [LinearEquiv.apply_symm_apply, Finsupp.onFinset_apply, map_smul, Finsupp.smul_apply,
      RingHom.id_apply]

@[simp] theorem shiftedGradedPolynomial_coefficient (k : ℕ) (p : VectorPolynomial σ ℚ L)
    (α : σ →₀ ℕ) :
    coefficients (F.shiftedGradedPolynomial b ω hlayers w k p) α =
      F.gradedPieceProjection b ω hlayers (Finsupp.weight w α + k) (coefficients p α) := by
  simp only [shiftedGradedPolynomial, LinearMap.coe_mk, AddHom.coe_mk,
    LinearEquiv.apply_symm_apply, Finsupp.onFinset_apply]

theorem shiftedGradedPolynomial_monomial (k : ℕ) (α : σ →₀ ℕ) (v : L) :
    F.shiftedGradedPolynomial b ω hlayers w k (monomial α v) =
      monomial α (F.gradedPieceProjection b ω hlayers (Finsupp.weight w α + k) v) := by
  classical
  apply coefficients.injective
  apply Finsupp.ext
  intro β
  rw [F.shiftedGradedPolynomial_coefficient, coefficients_monomial, coefficients_monomial]
  by_cases h : α = β
  · subst β
    rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne (Ne.symm h), Finsupp.single_eq_of_ne (Ne.symm h), map_zero]

theorem shiftedGradedPolynomial_coefficient_of_mem (k : ℕ) {p : VectorPolynomial σ ℚ L}
    (hp : p ∈ F.shiftedAdaptedSubmodule w k) (α : σ →₀ ℕ) :
    coefficients (F.shiftedGradedPolynomial b ω hlayers w k p) α =
      F.associatedGradedPieceMap (Finsupp.weight w α + k) ⟨coefficients p α, hp α⟩ := by
  rw [F.shiftedGradedPolynomial_coefficient]
  exact F.gradedPieceProjection_eq_pieceMap b ω hlayers (Finsupp.weight w α + k)
    ⟨coefficients p α, hp α⟩

theorem shiftedGradedPolynomial_eq_zero_iff (k : ℕ) {p : VectorPolynomial σ ℚ L}
    (hp : p ∈ F.shiftedAdaptedSubmodule w k) :
    F.shiftedGradedPolynomial b ω hlayers w k p = 0 ↔
      p ∈ F.shiftedAdaptedSubmodule w (k + 1) := by
  constructor
  · intro hz α
    have hc := congrArg (fun q : VectorPolynomial σ ℚ F.AssociatedGraded => coefficients q α) hz
    rw [F.shiftedGradedPolynomial_coefficient_of_mem b ω hlayers w k hp,
      map_zero, Finsupp.zero_apply] at hc
    have hh := (F.associatedGradedPieceMap_eq_zero_iff _ _).mp hc
    simpa only [Nat.add_assoc] using hh
  · intro hp'
    apply coefficients.injective
    apply Finsupp.ext
    intro α
    rw [F.shiftedGradedPolynomial_coefficient_of_mem b ω hlayers w k hp, map_zero, Finsupp.zero_apply]
    apply (F.associatedGradedPieceMap_eq_zero_iff _ _).mpr
    simpa only [Nat.add_assoc] using hp' α

theorem shiftedGradedPolynomial_zero (p : F.adaptedLieSubalgebra w) :
    F.shiftedGradedPolynomial b ω hlayers w 0 p.val =
      F.gradedSymbolPolynomial b ω hlayers w (F.polynomialSymbolMap w p) := by
  apply coefficients.injective
  apply Finsupp.ext
  intro α
  apply (F.associatedGradedBasis b ω hlayers).repr.injective
  apply Finsupp.ext
  intro i
  rw [F.shiftedGradedPolynomial_coefficient, Nat.add_zero, F.gradedPieceProjection_coordinate]
  by_cases hd : Finsupp.weight w α = ω i
  · rw [ite_eq_left hd.symm]
    exact ((F.gradedSymbolPolynomial_coefficient b ω hlayers w (F.polynomialSymbolMap w p)
      ⟨(α, i), hd⟩).trans (F.polynomialSymbolBasis_repr_map b ω hlayers w p ⟨(α, i), hd⟩)).symm
  · rw [ite_eq_right (Ne.symm hd)]
    exact (F.gradedSymbolPolynomial_coefficient_of_ne b ω hlayers w _ α i hd).symm

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ShiftedGradedCalculus
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (w : σ → ℕ)

abbrev FilteredFirstJet := F.adaptedLieSubalgebra w ⧸ F.shiftedPolynomialIdeal w 2

noncomputable def filteredFirstJetMap : F.adaptedLieSubalgebra w →ₗ⁅ℚ⁆ F.FilteredFirstJet w :=
  lieQuotientMap (F.shiftedPolynomialIdeal w 2)

theorem filteredFirstJetMap_surjective : Function.Surjective (F.filteredFirstJetMap w) :=
  lieQuotientMap_surjective _

theorem filteredFirstJetMap_eq_zero_iff (p : F.adaptedLieSubalgebra w) :
    F.filteredFirstJetMap w p = 0 ↔ ∀ α, coefficients p.val α ∈ F.layer (Finsupp.weight w α + 2) :=
  lieQuotientMap_eq_zero _ p

theorem filteredFirstJetMap_eq_iff (p q : F.adaptedLieSubalgebra w) :
    F.filteredFirstJetMap w p = F.filteredFirstJetMap w q ↔
      ∀ α, coefficients (p.val - q.val) α ∈ F.layer (Finsupp.weight w α + 2) := by
  rw [← sub_eq_zero, ← map_sub, F.filteredFirstJetMap_eq_zero_iff]
  rfl

noncomputable def filteredFirstJetSymbol : F.FilteredFirstJet w →ₗ⁅ℚ⁆ F.PolynomialSymbol w :=
  { toLinearMap := (F.shiftedPolynomialIdeal w 2).toSubmodule.liftQ
      (F.polynomialSymbolMap w).toLinearMap (by
        intro p hp
        apply (F.polynomialSymbolMap_eq_zero_iff w p).mpr
        exact F.shiftedAdaptedSubmodule_antitone w (by decide : 1 ≤ 2) hp)
    map_lie' {x y} := by
      obtain ⟨p, rfl⟩ := F.filteredFirstJetMap_surjective w x
      obtain ⟨q, rfl⟩ := F.filteredFirstJetMap_surjective w y
      change F.polynomialSymbolMap w ⁅p, q⁆ = ⁅F.polynomialSymbolMap w p, F.polynomialSymbolMap w q⁆
      exact (F.polynomialSymbolMap w).map_lie p q }

@[simp] theorem filteredFirstJetSymbol_map (p : F.adaptedLieSubalgebra w) :
    F.filteredFirstJetSymbol w (F.filteredFirstJetMap w p) = F.polynomialSymbolMap w p := rfl

theorem filteredFirstJetSymbol_surjective : Function.Surjective (F.filteredFirstJetSymbol w) := by
  intro x
  obtain ⟨p, rfl⟩ := F.polynomialSymbolMap_surjective w x
  exact ⟨F.filteredFirstJetMap w p, rfl⟩

theorem filteredFirstJet_kernel_lie_eq_zero {x y : F.FilteredFirstJet w}
    (hx : F.filteredFirstJetSymbol w x = 0) (hy : F.filteredFirstJetSymbol w y = 0) : ⁅x, y⁆ = 0 := by
  obtain ⟨p, rfl⟩ := F.filteredFirstJetMap_surjective w x
  obtain ⟨q, rfl⟩ := F.filteredFirstJetMap_surjective w y
  change F.polynomialSymbolMap w p = 0 at hx
  change F.polynomialSymbolMap w q = 0 at hy
  have hp : p ∈ F.shiftedPolynomialIdeal w 1 :=
    (F.polynomialSymbolMap_eq_zero_iff w p).mp hx
  have hq : q ∈ F.shiftedPolynomialIdeal w 1 :=
    (F.polynomialSymbolMap_eq_zero_iff w q).mp hy
  have hpq : ⁅p, q⁆ ∈ F.shiftedPolynomialIdeal w 2 :=
    F.shiftedPolynomialIdeal_lie_mem w (i := 1) (j := 1) hp hq
  exact ((F.filteredFirstJetMap w).map_lie p q).symm.trans
    ((lieQuotientMap_eq_zero (F.shiftedPolynomialIdeal w 2) ⁅p, q⁆).mpr hpq)

theorem filteredFirstJet_lowerCentralSeries_eq_bot :
    LieModule.lowerCentralSeries ℚ (F.FilteredFirstJet w) (F.FilteredFirstJet w) s = ⊥ :=
  lie_quotient_lowerCentralSeries_eq_bot (F.adaptedPolynomialFiltration w).lowerCentralSeries_eq_bot _

abbrev FilteredFirstJetGroup :=
  NilpotentLieBCHGroup (F.FilteredFirstJet w) s (F.filteredFirstJet_lowerCentralSeries_eq_bot w)

noncomputable def filteredFirstJetHom : (F.adaptedPolynomialFiltration w).Group →* F.FilteredFirstJetGroup w :=
  NilpotentLieBCHGroup.map (F.filteredFirstJetMap w)

noncomputable def filteredFirstJetSymbolHom : F.FilteredFirstJetGroup w →* F.PolynomialSymbolGroup w :=
  NilpotentLieBCHGroup.map (F.filteredFirstJetSymbol w)

theorem filteredFirstJet_kernel_mul (x y : F.FilteredFirstJetGroup w)
    (hx : F.filteredFirstJetSymbolHom w x = 1) (hy : F.filteredFirstJetSymbolHom w y = 1) :
    (x * y).coord = x.coord + y.coord :=
  lieBCH_eq_add_of_lie_eq_zero (F.filteredFirstJet_lowerCentralSeries_eq_bot w)
    (F.filteredFirstJet_kernel_lie_eq_zero w (congrArg NilpotentLieBCHGroup.coord hx)
      (congrArg NilpotentLieBCHGroup.coord hy))

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieBCHGroup

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem common_derivative_identity (A B D : NilpotentLieBCHGroup L s hnil)
    (YA YB YD YX e m u Z v : L)
    (hprod : YX = YA + dualAdjoint A YB + dualAdjoint (A * B) YD)
    (hsquare : YX - e - dualAdjoint (A * B * D) m =
      u + dualAdjoint A Z + dualAdjoint (A * B) v) :
    YB = dualAdjoint A⁻¹ (e + u - YA) +
      dualAdjoint B (v + dualAdjoint D m - YD) + Z := by
  apply dualAdjoint_injective A
  simp only [dualAdjoint_add, dualAdjoint_sub, ← dualAdjoint_mul, mul_inv_cancel,
    dualAdjoint_one, ← mul_assoc]
  calc
    dualAdjoint A YB =
        (YX - e - dualAdjoint (A * B * D) m) - YA - dualAdjoint (A * B) YD +
          e + dualAdjoint (A * B * D) m := by rw [hprod]; abel
    _ = (u + dualAdjoint A Z + dualAdjoint (A * B) v) - YA -
        dualAdjoint (A * B) YD + e + dualAdjoint (A * B * D) m := by rw [hsquare]
    _ = _ := by abel

theorem common_derivative_mod_submodule (V : Submodule ℚ L)
    (A B D : NilpotentLieBCHGroup L s hnil) (YA YB YD YX e m u Z v ZB : L)
    (hprod : YX = YA + dualAdjoint A YB + dualAdjoint (A * B) YD)
    (hsquare : YX - e - dualAdjoint (A * B * D) m =
      u + dualAdjoint A Z + dualAdjoint (A * B) v)
    (hZ : Z - ZB ∈ V) :
    YB - (dualAdjoint A⁻¹ (e + u - YA) +
      dualAdjoint B (v + dualAdjoint D m - YD) + ZB) ∈ V := by
  rw [common_derivative_identity A B D YA YB YD YX e m u Z v hprod hsquare]
  convert hZ using 1; abel

theorem common_derivative_difference (V : Submodule ℚ L)
    (B : NilpotentLieBCHGroup L s hnil) (Y Y₀ S S₀ R R₀ ZB : L)
    (hY : Y - (S + dualAdjoint B R + ZB) ∈ V)
    (hY₀ : Y₀ - (S₀ + dualAdjoint B R₀ + ZB) ∈ V) :
    (Y - Y₀) - ((S - S₀) + dualAdjoint B (R - R₀)) ∈ V := by
  have hd := V.sub_mem hY hY₀
  rw [dualAdjoint_sub]
  convert hd using 1; abel

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

namespace VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L]

theorem coefficients_pderiv (i : σ) (p : VectorPolynomial σ ℚ L) (α : σ →₀ ℕ) :
    coefficients ((MvPolynomial.pderiv i).toLinearMap.rTensor L p) α =
      (α i + 1 : ℚ) • coefficients p (α + Finsupp.single i 1) := by
  induction p using TensorProduct.inductionOn with
  | tmul q x =>
    rw [LinearMap.rTensor_tmul]
    rw [coefficients_tmul, coefficients_tmul]
    change (MvPolynomial.pderiv i q).coeff α • x =
      (α i + 1 : ℚ) • (q.coeff (α + Finsupp.single i 1) • x)
    rw [MvPolynomial.coeff_pderiv, smul_smul]
    congr 1
    ring
  | add p q hp hq => simp only [map_add, Finsupp.add_apply, hp, hq, smul_add]

theorem coefficients_directionalDerivative [Fintype σ]
    (h : σ → ℚ) (p : VectorPolynomial σ ℚ L) (α : σ →₀ ℕ) :
    coefficients (directionalDerivative h p) α =
      ∑ i, h i • ((α i + 1 : ℚ) • coefficients p (α + Finsupp.single i 1)) := by
  simp only [directionalDerivative, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
    Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply, coefficients_pderiv]

end VectorPolynomial

namespace NilpotentLieFiltration

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem directionalDerivative_mem_shifted [Fintype σ] (h : σ → ℚ) (k : ℕ)
    {p : VectorPolynomial σ ℚ L} (hp : p ∈ F.shiftedAdaptedSubmodule (fun _ => 1) k) :
    directionalDerivative h p ∈ F.shiftedAdaptedSubmodule (fun _ => 1) (k + 1) := by
  intro α
  rw [coefficients_directionalDerivative]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  apply Submodule.smul_mem
  have hi := hp (α + Finsupp.single i 1)
  simpa only [map_add, Finsupp.weight_single, one_smul, Nat.add_right_comm, Nat.add_assoc] using hi

theorem directionalDerivative_mem_next [Fintype σ] (h : σ → ℚ)
    (p : F.adaptedLieSubalgebra (fun _ : σ => 1)) :
    directionalDerivative h p.val ∈ F.shiftedAdaptedSubmodule (fun _ => 1) 1 := by
  apply F.directionalDerivative_mem_shifted h 0
  intro α
  simpa only [Nat.add_zero] using p.property α

end NilpotentLieFiltration
end Erdos3

end

section

namespace Erdos3.NilpotentLieBCHGroup

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem common_derivative_defect (A B D : NilpotentLieBCHGroup L s hnil)
    (YA YB YD YX e m u Z v : L)
    (hprod : YX = YA + dualAdjoint A YB + dualAdjoint (A * B) YD) :
    YB - (dualAdjoint A⁻¹ (e + u - YA) +
      dualAdjoint B (v + dualAdjoint D m - YD) + Z) =
    dualAdjoint A⁻¹ (YX - e - dualAdjoint (A * B * D) m -
      (u + dualAdjoint A Z + dualAdjoint (A * B) v)) := by
  apply dualAdjoint_injective A
  simp only [dualAdjoint_add, dualAdjoint_sub, ← dualAdjoint_mul, mul_inv_cancel,
    dualAdjoint_one, ← mul_assoc, one_mul, hprod]
  abel

theorem common_derivative_mod_of_defect (V W : Submodule ℚ L)
    (A B D : NilpotentLieBCHGroup L s hnil) (YA YB YD YX e m u Z v ZB : L)
    (hprod : YX = YA + dualAdjoint A YB + dualAdjoint (A * B) YD)
    (hdefect : YX - e - dualAdjoint (A * B * D) m -
      (u + dualAdjoint A Z + dualAdjoint (A * B) v) ∈ W)
    (htransport : ∀ x ∈ W, dualAdjoint A⁻¹ x ∈ V) (hZ : Z - ZB ∈ V) :
    YB - (dualAdjoint A⁻¹ (e + u - YA) +
      dualAdjoint B (v + dualAdjoint D m - YD) + ZB) ∈ V := by
  have hd := htransport _ hdefect
  rw [← common_derivative_defect A B D YA YB YD YX e m u Z v hprod] at hd
  convert V.add_mem hd hZ using 1; abel

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

namespace VectorPolynomial

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]

noncomputable def taylorRemainder (h : σ → ℚ) :
    VectorPolynomial σ ℚ L →ₗ[ℚ] VectorPolynomial σ ℚ L :=
  (scalarTaylorRemainder h).rTensor L

theorem taylorRemainder_apply (h : σ → ℚ) (p : VectorPolynomial σ ℚ L) :
    taylorRemainder h p = translate h p - p - directionalDerivative h p := by
  induction p using TensorProduct.inductionOn with
  | tmul q x =>
    change scalarTaylorRemainder h q ⊗ₜ[ℚ] x = _
    rw [scalarTaylorRemainder_apply, TensorProduct.sub_tmul, TensorProduct.sub_tmul,
      translate_tmul, directionalDerivative_tmul, scalarDirectionalDerivative_apply, TensorProduct.sum_tmul]
    simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    abel

theorem coefficients_taylorRemainder_monomial (h : σ → ℚ) (α β : σ →₀ ℕ) (x : L) :
    coefficients (taylorRemainder h (monomial α x)) β =
      (scalarTaylorRemainder h (MvPolynomial.monomial α 1)).coeff β • x := by
  change coefficients (scalarTaylorRemainder h (MvPolynomial.monomial α 1) ⊗ₜ[ℚ] x) β = _
  exact coefficients_tmul _ _ _

theorem coefficients_taylorRemainder (h : σ → ℚ) (p : VectorPolynomial σ ℚ L) (α : σ →₀ ℕ) :
    coefficients (taylorRemainder h p) α = ∑ β ∈ (coefficients p).support,
      (scalarTaylorRemainder h (MvPolynomial.monomial β 1)).coeff α • coefficients p β := by
  conv_lhs => rw [← sum_monomial_coefficients p]
  simp only [Finsupp.sum, map_sum, Finsupp.finsetSum_apply, coefficients_taylorRemainder_monomial]

end VectorPolynomial

namespace NilpotentLieFiltration

open VectorPolynomial

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem taylorRemainder_mem_shifted (h : σ → ℚ) (k : ℕ) {p : VectorPolynomial σ ℚ L}
    (hp : p ∈ F.shiftedAdaptedSubmodule (fun _ => 1) k) :
    translate h p - p - directionalDerivative h p ∈ F.shiftedAdaptedSubmodule (fun _ => 1) (k + 2) := by
  rw [← taylorRemainder_apply]
  intro α
  rw [coefficients_taylorRemainder]
  apply Submodule.sum_mem
  intro β _
  by_cases hc : (scalarTaylorRemainder h (MvPolynomial.monomial β 1)).coeff α = 0
  · rw [hc, zero_smul]
    exact Submodule.zero_mem _
  · apply Submodule.smul_mem
    apply F.antitone _ (hp β)
    have hd := scalarTaylorRemainder_monomial h β (MvPolynomial.mem_support_iff.mpr hc)
    change Finsupp.weight (fun _ : σ => 1) α + 2 ≤ Finsupp.weight (fun _ : σ => 1) β at hd
    omega

end NilpotentLieFiltration
end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (h : σ → ℚ)

noncomputable def adaptedDirectionalDerivative :
    F.adaptedLieSubalgebra (fun _ : σ => 1) →ₗ[ℚ] F.adaptedLieSubalgebra (fun _ : σ => 1) :=
  ((directionalDerivative h).comp (F.adaptedLieSubalgebra (fun _ => 1)).incl.toLinearMap).codRestrict
    (F.adaptedLieSubalgebra (fun _ => 1)).toSubmodule (by
      intro p α
      exact F.antitone (Nat.le_succ _) (F.directionalDerivative_mem_next h p α))

@[simp] theorem adaptedDirectionalDerivative_coe (p : F.adaptedLieSubalgebra (fun _ : σ => 1)) :
    (F.adaptedDirectionalDerivative h p : VectorPolynomial σ ℚ L) = directionalDerivative h p.val := rfl

theorem adaptedDirectionalDerivative_mem_shifted (k : ℕ)
    {p : F.adaptedLieSubalgebra (fun _ : σ => 1)}
    (hp : p ∈ F.shiftedPolynomialIdeal (fun _ => 1) k) :
    F.adaptedDirectionalDerivative h p ∈ F.shiftedPolynomialIdeal (fun _ => 1) (k + 1) :=
  F.directionalDerivative_mem_shifted h k hp

noncomputable def symbolFirstDerivative :
    F.PolynomialSymbol (fun _ : σ => 1) →ₗ[ℚ] F.FilteredFirstJet (fun _ : σ => 1) :=
  (F.shiftedAdaptedIdeal (fun _ => 1)).toSubmodule.liftQ
    ((F.filteredFirstJetMap (fun _ => 1)).toLinearMap.comp (F.adaptedDirectionalDerivative h)) (by
      intro p hp
      exact (F.filteredFirstJetMap_eq_zero_iff (fun _ => 1) _).mpr
        (F.adaptedDirectionalDerivative_mem_shifted h 1 hp))

@[simp] theorem symbolFirstDerivative_map (p : F.adaptedLieSubalgebra (fun _ : σ => 1)) :
    F.symbolFirstDerivative h (F.polynomialSymbolMap (fun _ => 1) p) =
      F.filteredFirstJetMap (fun _ => 1) (F.adaptedDirectionalDerivative h p) := rfl

theorem symbolFirstDerivative_in_kernel (x : F.PolynomialSymbol (fun _ : σ => 1)) :
    F.filteredFirstJetSymbol (fun _ => 1) (F.symbolFirstDerivative h x) = 0 := by
  obtain ⟨p, rfl⟩ := F.polynomialSymbolMap_surjective (fun _ => 1) x
  rw [F.symbolFirstDerivative_map, F.filteredFirstJetSymbol_map]
  exact (F.polynomialSymbolMap_eq_zero_iff (fun _ => 1) _).mpr
    (F.directionalDerivative_mem_next h p)

theorem filteredFirstJet_translate (p : F.adaptedLieSubalgebra (fun _ : σ => 1)) :
    F.filteredFirstJetMap (fun _ => 1)
      ⟨translate h p.val, (F.mem_adaptedSubmodule (fun _ => 1) _).mpr
        (F.adapted_translate (fun _ => 1) (by simp) h
          ((F.mem_adaptedSubmodule (fun _ => 1) _).mp p.property))⟩ =
      F.filteredFirstJetMap (fun _ => 1) p +
        F.symbolFirstDerivative h (F.polynomialSymbolMap (fun _ => 1) p) := by
  rw [F.symbolFirstDerivative_map, ← map_add]
  apply (F.filteredFirstJetMap_eq_iff (fun _ => 1) _ _).mpr
  have hp : p.val ∈ F.shiftedAdaptedSubmodule (fun _ => 1) 0 := by
    intro α
    simpa only [Nat.add_zero] using p.property α
  have hr := F.taylorRemainder_mem_shifted h 0 hp
  change ∀ α, coefficients (translate h p.val - (p.val + directionalDerivative h p.val)) α ∈ _
  rw [show translate h p.val - (p.val + directionalDerivative h p.val) =
      translate h p.val - p.val - directionalDerivative h p.val by abel]
  exact hr

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem filteredFirstJet_constant_eq (w : σ → ℕ) {a b : L} (hab : a - b ∈ F.layer 2) :
    F.filteredFirstJetMap w (F.adaptedConstant w a) = F.filteredFirstJetMap w (F.adaptedConstant w b) := by
  change F.filteredFirstJetMap w (F.adaptedConstantLieHom w a) =
    F.filteredFirstJetMap w (F.adaptedConstantLieHom w b)
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  apply (F.filteredFirstJetMap_eq_zero_iff w _).mpr
  exact F.adaptedConstant_mem_shiftedPolynomialIdeal w 2 hab

theorem filteredFirstJet_normalizedShift [Fintype σ] (h : σ → ℚ) (a b : L)
    (p : F.adaptedLieSubalgebra (fun _ : σ => 1)) :
    F.filteredFirstJetMap (fun _ => 1)
      ⟨normalizedShiftLog s h a b p.val,
        (F.mem_adaptedSubmodule (fun _ => 1) _).mpr
          (F.normalizedShiftLog_adapted (fun _ => 1) (by simp) h a b
            ((F.mem_adaptedSubmodule (fun _ => 1) _).mp p.property))⟩ =
      lieBCH s (F.filteredFirstJetMap (fun _ => 1) (F.adaptedConstant (fun _ => 1) a))
        (lieBCH s (F.filteredFirstJetMap (fun _ => 1) p +
          F.symbolFirstDerivative h (F.polynomialSymbolMap (fun _ => 1) p))
            (F.filteredFirstJetMap (fun _ => 1) (F.adaptedConstant (fun _ => 1) b))) := by
  let q : F.adaptedLieSubalgebra (fun _ : σ => 1) :=
    ⟨translate h p.val, (F.mem_adaptedSubmodule (fun _ => 1) _).mpr
      (F.adapted_translate (fun _ => 1) (by simp) h
        ((F.mem_adaptedSubmodule (fun _ => 1) _).mp p.property))⟩
  have he : (⟨normalizedShiftLog s h a b p.val,
        (F.mem_adaptedSubmodule (fun _ => 1) _).mpr
          (F.normalizedShiftLog_adapted (fun _ => 1) (by simp) h a b
            ((F.mem_adaptedSubmodule (fun _ => 1) _).mp p.property))⟩ :
      F.adaptedLieSubalgebra (fun _ : σ => 1)) =
      lieBCH s (F.adaptedConstant (fun _ => 1) a)
        (lieBCH s q (F.adaptedConstant (fun _ => 1) b)) := by
    apply Subtype.ext
    change normalizedShiftLog s h a b p.val =
      (F.adaptedLieSubalgebra (fun _ : σ => 1)).incl
        (lieBCH s (F.adaptedConstant (fun _ => 1) a) (lieBCH s q (F.adaptedConstant (fun _ => 1) b)))
    rw [map_lieBCH, map_lieBCH]
    rfl
  rw [he, map_lieBCH, map_lieBCH]
  have ht : F.filteredFirstJetMap (fun _ => 1) q = F.filteredFirstJetMap (fun _ => 1) p +
      F.symbolFirstDerivative h (F.polynomialSymbolMap (fun _ => 1) p) := F.filteredFirstJet_translate h p
  rw [ht]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial NilpotentLieBCHGroup

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (h : σ → ℚ)

noncomputable def adaptedPolynomialJet (p : F.adaptedLieSubalgebra (fun _ : σ => 1)) :
    DualGroup (F.adaptedPolynomialFiltration (fun _ : σ => 1)).lowerCentralSeries_eq_bot :=
  ⟨dualConstantLie p + dualInfinitesimal (F.adaptedDirectionalDerivative h p)⟩

@[simp] theorem adaptedPolynomialJet_base (p : F.adaptedLieSubalgebra (fun _ : σ => 1)) :
    dualBaseLinear (F.adaptedPolynomialJet h p).coord = p := by
  change dualBaseLinear (dualConstantLie p + dualInfinitesimal (F.adaptedDirectionalDerivative h p)) = p
  rw [map_add, dualBaseLinear_constant, dualBaseLinear_infinitesimal, add_zero]

@[simp] theorem adaptedPolynomialJet_tangent (p : F.adaptedLieSubalgebra (fun _ : σ => 1)) :
    dualTangentLinear (F.adaptedPolynomialJet h p).coord = F.adaptedDirectionalDerivative h p := by
  change dualTangentLinear (dualConstantLie p + dualInfinitesimal (F.adaptedDirectionalDerivative h p)) = _
  rw [map_add, dualTangentLinear_constant, dualTangentLinear_infinitesimal, zero_add]

@[simp] theorem adaptedPolynomialJet_baseHom (p : F.adaptedLieSubalgebra (fun _ : σ => 1)) :
    dualBaseHom (F.adaptedPolynomialJet h p) =
      (⟨p⟩ : (F.adaptedPolynomialFiltration (fun _ : σ => 1)).Group) := by
  apply NilpotentLieBCHGroup.ext
  exact F.adaptedPolynomialJet_base h p

noncomputable def normalizedShiftAdapted (a b : L)
    (p : F.adaptedLieSubalgebra (fun _ : σ => 1)) : F.adaptedLieSubalgebra (fun _ : σ => 1) :=
  ⟨normalizedShiftLog s h a b p.val, (F.mem_adaptedSubmodule (fun _ => 1) _).mpr
    (F.normalizedShiftLog_adapted (fun _ => 1) (by simp) h a b
      ((F.mem_adaptedSubmodule (fun _ => 1) _).mp p.property))⟩

noncomputable def normalizedRelativeLog (e m : L)
    (p : F.adaptedLieSubalgebra (fun _ : σ => 1)) : F.adaptedLieSubalgebra (fun _ : σ => 1) :=
  lieBCH s (F.normalizedShiftAdapted h (-e) (-m) p) (-p)

noncomputable def adaptedLogDerivative (p : F.adaptedLieSubalgebra (fun _ : σ => 1)) :
    F.adaptedLieSubalgebra (fun _ : σ => 1) := dualLogDerivative (F.adaptedPolynomialJet h p)

theorem filteredFirstJet_normalizedRelativeLog (e m : L)
    (p : F.adaptedLieSubalgebra (fun _ : σ => 1)) :
    F.filteredFirstJetMap (fun _ => 1) (F.normalizedRelativeLog h e m p) =
      F.filteredFirstJetMap (fun _ => 1)
        (F.adaptedLogDerivative h p - F.adaptedConstant (fun _ => 1) e -
          dualAdjoint (⟨p⟩ : (F.adaptedPolynomialFiltration (fun _ : σ => 1)).Group)
            (F.adaptedConstant (fun _ => 1) m)) := by
  have hbracket : ∀ x ∈ F.shiftedPolynomialIdeal (fun _ : σ => 1) 1,
      ∀ y ∈ F.shiftedPolynomialIdeal (fun _ : σ => 1) 1,
        ⁅x, y⁆ ∈ F.shiftedPolynomialIdeal (fun _ : σ => 1) 2 := by
    intro x hx y hy
    exact F.shiftedPolynomialIdeal_lie_mem (fun _ => 1) (i := 1) (j := 1) hx hy
  have hz : dualTangentLinear (F.adaptedPolynomialJet h p).coord ∈
      F.shiftedPolynomialIdeal (fun _ : σ => 1) 1 := by
    rw [F.adaptedPolynomialJet_tangent]
    exact F.directionalDerivative_mem_next h p
  have hid := dualBCH_insertion_quotient
    (F.shiftedPolynomialIdeal (fun _ : σ => 1) 1) (F.shiftedPolynomialIdeal (fun _ : σ => 1) 2)
    hbracket (F.adaptedPolynomialJet h p)
    (F.adaptedConstant (fun _ => 1) e) (F.adaptedConstant (fun _ => 1) m) hz
    (F.adaptedConstant_mem_shiftedIdeal (fun _ => 1) e)
    (F.adaptedConstant_mem_shiftedIdeal (fun _ => 1) m)
  rw [F.adaptedPolynomialJet_base, F.adaptedPolynomialJet_tangent,
    F.adaptedPolynomialJet_baseHom] at hid
  change F.filteredFirstJetMap (fun _ => 1)
    (lieBCH s (F.normalizedShiftAdapted h (-e) (-m) p) (-p)) = _
  rw [map_lieBCH, map_neg]
  have hn := F.filteredFirstJet_normalizedShift h (-e) (-m) p
  change F.filteredFirstJetMap (fun _ => 1) (F.normalizedShiftAdapted h (-e) (-m) p) = _ at hn
  rw [hn, F.symbolFirstDerivative_map]
  have hc (a : L) : F.adaptedConstant (fun _ : σ => 1) (-a) =
      -F.adaptedConstant (fun _ : σ => 1) a := (F.adaptedConstantLieHom (fun _ => 1)).map_neg a
  rw [hc e, hc m, map_neg, map_neg,
    ← lieBCH_assoc (F.filteredFirstJet_lowerCentralSeries_eq_bot (fun _ : σ => 1))]
  rw [map_add] at hid
  exact hid

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial NilpotentLieBCHGroup

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (h : σ → ℚ)

theorem adaptedDirectionalDerivative_lie (p q : F.adaptedLieSubalgebra (fun _ : σ => 1)) :
    F.adaptedDirectionalDerivative h ⁅p, q⁆ =
      ⁅F.adaptedDirectionalDerivative h p, q⁆ + ⁅p, F.adaptedDirectionalDerivative h q⁆ := by
  apply Subtype.ext
  exact directionalDerivative_lie h p.val q.val

noncomputable def adaptedPolynomialJetLie :
    F.adaptedLieSubalgebra (fun _ : σ => 1) →ₗ⁅ℚ⁆
      DualLieAlgebra (F.adaptedLieSubalgebra (fun _ : σ => 1)) where
  toLinearMap := dualConstantLie.toLinearMap +
    dualInfinitesimal.comp (F.adaptedDirectionalDerivative h)
  map_lie' {p q} := by
    change dualConstantLie ⁅p, q⁆ + dualInfinitesimal (F.adaptedDirectionalDerivative h ⁅p, q⁆) =
      ⁅dualConstantLie p + dualInfinitesimal (F.adaptedDirectionalDerivative h p),
        dualConstantLie q + dualInfinitesimal (F.adaptedDirectionalDerivative h q)⁆
    apply dual_ext
    · simp only [map_add, dualBaseLinear_constant,
        dualBaseLinear_infinitesimal, add_zero, dualBaseLinear_lie]
    · simp only [map_add, dualTangentLinear_constant,
        dualTangentLinear_infinitesimal, zero_add, dualTangentLinear_lie,
        dualBaseLinear_constant, dualBaseLinear_infinitesimal, add_zero]
      rw [F.adaptedDirectionalDerivative_lie]
      exact add_comm _ _

noncomputable def adaptedPolynomialJetHom :
    (F.adaptedPolynomialFiltration (fun _ : σ => 1)).Group →*
      DualGroup (F.adaptedPolynomialFiltration (fun _ : σ => 1)).lowerCentralSeries_eq_bot :=
  NilpotentLieBCHGroup.map (F.adaptedPolynomialJetLie h)

@[simp] theorem adaptedPolynomialJetHom_apply
    (P : (F.adaptedPolynomialFiltration (fun _ : σ => 1)).Group) :
    F.adaptedPolynomialJetHom h P = F.adaptedPolynomialJet h P.coord := rfl

theorem adaptedLogDerivative_mul
    (P Q : (F.adaptedPolynomialFiltration (fun _ : σ => 1)).Group) :
    F.adaptedLogDerivative h (P * Q).coord =
      F.adaptedLogDerivative h P.coord + dualAdjoint P (F.adaptedLogDerivative h Q.coord) := by
  change dualLogDerivative (F.adaptedPolynomialJetHom h (P * Q)) = _
  rw [map_mul, dualLogDerivative_mul, F.adaptedPolynomialJetHom_apply,
    F.adaptedPolynomialJet_baseHom]
  rfl

theorem adaptedLogDerivative_triple
    (A B D : (F.adaptedPolynomialFiltration (fun _ : σ => 1)).Group) :
    F.adaptedLogDerivative h (A * B * D).coord =
      F.adaptedLogDerivative h A.coord + dualAdjoint A (F.adaptedLogDerivative h B.coord) +
        dualAdjoint (A * B) (F.adaptedLogDerivative h D.coord) := by
  rw [F.adaptedLogDerivative_mul, F.adaptedLogDerivative_mul]

theorem adapted_common_derivative_identity
    (A B D : (F.adaptedPolynomialFiltration (fun _ : σ => 1)).Group)
    (e m u Z v : F.adaptedLieSubalgebra (fun _ : σ => 1))
    (hsquare : F.adaptedLogDerivative h (A * B * D).coord - e - dualAdjoint (A * B * D) m =
      u + dualAdjoint A Z + dualAdjoint (A * B) v) :
    F.adaptedLogDerivative h B.coord =
      dualAdjoint A⁻¹ (e + u - F.adaptedLogDerivative h A.coord) +
        dualAdjoint B (v + dualAdjoint D m - F.adaptedLogDerivative h D.coord) + Z :=
  common_derivative_identity A B D _ _ _ _ e m u Z v
    (F.adaptedLogDerivative_triple h A B D) hsquare

theorem adapted_common_derivative_mod_submodule
    (V : Submodule ℚ (F.adaptedLieSubalgebra (fun _ : σ => 1)))
    (A B D : (F.adaptedPolynomialFiltration (fun _ : σ => 1)).Group)
    (e m u Z v ZB : F.adaptedLieSubalgebra (fun _ : σ => 1))
    (hsquare : F.adaptedLogDerivative h (A * B * D).coord - e - dualAdjoint (A * B * D) m =
      u + dualAdjoint A Z + dualAdjoint (A * B) v) (hZ : Z - ZB ∈ V) :
    F.adaptedLogDerivative h B.coord -
      (dualAdjoint A⁻¹ (e + u - F.adaptedLogDerivative h A.coord) +
        dualAdjoint B (v + dualAdjoint D m - F.adaptedLogDerivative h D.coord) + ZB) ∈ V :=
  common_derivative_mod_submodule V A B D _ _ _ _ e m u Z v ZB
    (F.adaptedLogDerivative_triple h A B D) hsquare hZ

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieBCHGroup

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem dualLogDerivative_tangent (x : L) :
    dualLogDerivative (hnil := hnil) (dualTangentElement x) = x := by
  simpa only [map_one, mul_one] using
    dualLogDerivative_tangent_mul_constant x (1 : NilpotentLieBCHGroup L s hnil)

end Erdos3.NilpotentLieBCHGroup

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial NilpotentLieBCHGroup

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem adaptedLogDerivative_constant (h : σ → ℚ)
    (p : F.adaptedLieSubalgebra (fun _ : σ => 1))
    (hp : coefficients p.val 0 = 0) :
    coefficients (F.adaptedLogDerivative h p).val 0 =
      coefficients (directionalDerivative h p.val) 0 := by
  let φ : F.adaptedLieSubalgebra (fun _ : σ => 1) →ₗ⁅ℚ⁆ L :=
    (evalLie (0 : σ → ℚ)).comp (F.adaptedLieSubalgebra (fun _ => 1)).incl
  have hφ (q : F.adaptedLieSubalgebra (fun _ : σ => 1)) :
      φ q = coefficients q.val 0 := eval_zero_eq_coefficient q.val
  have hjet : dualLinearLift φ φ.toLinearMap (F.adaptedPolynomialJet h p).coord =
      (dualTangentElement (hnil := F.lowerCentralSeries_eq_bot)
        (φ (F.adaptedDirectionalDerivative h p))).coord := by
    rw [dualLinearLift_apply, F.adaptedPolynomialJet_base, F.adaptedPolynomialJet_tangent]
    change dualConstantLie (φ p) + dualInfinitesimal (φ (F.adaptedDirectionalDerivative h p)) = _
    rw [hφ p, hp, map_zero, zero_add]
    rfl
  have he := dualLinearLift_logDerivative_eq F.lowerCentralSeries_eq_bot
    (⊤ : LieIdeal ℚ (F.adaptedLieSubalgebra (fun _ : σ => 1))) φ φ.toLinearMap
    (fun x y _ => φ.map_lie x y) (F.adaptedPolynomialJet h p) (by trivial)
    (dualTangentElement (φ (F.adaptedDirectionalDerivative h p))) hjet
  rw [dualLogDerivative_tangent] at he
  change φ (F.adaptedLogDerivative h p) = φ (F.adaptedDirectionalDerivative h p) at he
  simpa only [hφ, F.adaptedDirectionalDerivative_coe] using he

theorem adaptedLogDerivative_constant_unit [DecidableEq σ] (i : σ)
    (p : F.adaptedLieSubalgebra (fun _ : σ => 1))
    (hp : coefficients p.val 0 = 0) :
    coefficients (F.adaptedLogDerivative (Pi.single i 1) p).val 0 =
      coefficients p.val (Finsupp.single i 1) := by
  classical
  rw [F.adaptedLogDerivative_constant _ p hp, coefficients_directionalDerivative]
  simp [Pi.single_apply]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial NilpotentLieBCHGroup

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

noncomputable def adaptedDirectionalTangent
    (p : F.adaptedLieSubalgebra (fun _ : σ => 1)) :
    (σ → ℚ) →ₗ[ℚ] F.adaptedLieSubalgebra (fun _ : σ => 1) where
  toFun h := F.adaptedDirectionalDerivative h p
  map_add' h k := Subtype.ext (directionalDerivative_direction_add h k p.val)
  map_smul' r h := Subtype.ext (directionalDerivative_direction_smul r h p.val)

noncomputable def adaptedLogDerivativeLinear
    (p : F.adaptedLieSubalgebra (fun _ : σ => 1)) :
    (σ → ℚ) →ₗ[ℚ] F.adaptedLieSubalgebra (fun _ : σ => 1) :=
  (dualLogarithmicDifferential
    (hnil := (F.adaptedPolynomialFiltration (fun _ : σ => 1)).lowerCentralSeries_eq_bot) p).comp
      (F.adaptedDirectionalTangent p)

@[simp] theorem adaptedLogDerivativeLinear_apply
    (p : F.adaptedLieSubalgebra (fun _ : σ => 1)) (h : σ → ℚ) :
    F.adaptedLogDerivativeLinear p h = F.adaptedLogDerivative h p := rfl

theorem adaptedLogDerivative_direction_sub
    (p : F.adaptedLieSubalgebra (fun _ : σ => 1)) (h k : σ → ℚ) :
    F.adaptedLogDerivative (h - k) p = F.adaptedLogDerivative h p - F.adaptedLogDerivative k p :=
  (F.adaptedLogDerivativeLinear p).map_sub h k

theorem adapted_common_derivative_difference
    (V : Submodule ℚ (F.adaptedLieSubalgebra (fun _ : σ => 1)))
    (B : (F.adaptedPolynomialFiltration (fun _ : σ => 1)).Group)
    (h h₀ : σ → ℚ) (S S₀ R R₀ ZB : F.adaptedLieSubalgebra (fun _ : σ => 1))
    (hh : F.adaptedLogDerivative h B.coord - (S + dualAdjoint B R + ZB) ∈ V)
    (hh₀ : F.adaptedLogDerivative h₀ B.coord - (S₀ + dualAdjoint B R₀ + ZB) ∈ V) :
    F.adaptedLogDerivative (h - h₀) B.coord -
      ((S - S₀) + dualAdjoint B (R - R₀)) ∈ V := by
  rw [F.adaptedLogDerivative_direction_sub]
  exact common_derivative_difference V B _ _ S S₀ R R₀ ZB hh hh₀

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem gradedPieceProjection_lie {i j : ℕ} {u v : L}
    (hu : u ∈ F.layer i) (hv : v ∈ F.layer j) :
    F.gradedPieceProjection b ω hlayers (i + j) ⁅u, v⁆ =
      ⁅F.gradedPieceProjection b ω hlayers i u, F.gradedPieceProjection b ω hlayers j v⁆ := by
  have hi := F.gradedPieceProjection_eq_pieceMap b ω hlayers i ⟨u, hu⟩
  have hj := F.gradedPieceProjection_eq_pieceMap b ω hlayers j ⟨v, hv⟩
  have hij := F.gradedPieceProjection_eq_pieceMap b ω hlayers (i + j) ⟨⁅u, v⁆, F.lie_mem hu hv⟩
  change F.gradedPieceProjection b ω hlayers i u = _ at hi
  change F.gradedPieceProjection b ω hlayers j v = _ at hj
  change F.gradedPieceProjection b ω hlayers (i + j) ⁅u, v⁆ = _ at hij
  rw [hi, hj, hij, F.associatedGradedPieceMap_lie]

theorem shiftedGradedPolynomial_lie (w : σ → ℕ) {i j : ℕ} {p q : VectorPolynomial σ ℚ L}
    (hp : p ∈ F.shiftedAdaptedSubmodule w i) (hq : q ∈ F.shiftedAdaptedSubmodule w j) :
    F.shiftedGradedPolynomial b ω hlayers w (i + j) ⁅p, q⁆ =
      ⁅F.shiftedGradedPolynomial b ω hlayers w i p, F.shiftedGradedPolynomial b ω hlayers w j q⁆ := by
  classical
  rw [← sum_monomial_coefficients p, ← sum_monomial_coefficients q]
  simp only [Finsupp.sum, sum_lie_sum, map_sum, lie_monomial, F.shiftedGradedPolynomial_monomial]
  apply Finset.sum_congr rfl
  intro α _
  apply Finset.sum_congr rfl
  intro β _
  have hdeg : Finsupp.weight w (α + β) + (i + j) =
      (Finsupp.weight w α + i) + (Finsupp.weight w β + j) := by
    rw [map_add]
    omega
  rw [hdeg, F.gradedPieceProjection_lie b ω hlayers (hp α) (hq β)]

theorem shiftedGradedPolynomial_directionalDerivative [Fintype σ] (h : σ → ℚ)
    (k : ℕ) (p : VectorPolynomial σ ℚ L) :
    F.shiftedGradedPolynomial b ω hlayers (fun _ : σ => 1) (k + 1) (directionalDerivative h p) =
      directionalDerivative h (F.shiftedGradedPolynomial b ω hlayers (fun _ : σ => 1) k p) := by
  apply coefficients.injective
  apply Finsupp.ext
  intro α
  rw [F.shiftedGradedPolynomial_coefficient, coefficients_directionalDerivative,
    coefficients_directionalDerivative, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_smul, F.shiftedGradedPolynomial_coefficient]
  simp only [map_add, Finsupp.weight_single, one_smul, Nat.add_right_comm, Nat.add_assoc]

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.RelativeSquarePolynomial
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (w : σ → ℕ) (hw : ∀ i, 0 < w i)

noncomputable def normalizedRelativeSubmodule : Submodule ℚ (F.adaptedLieSubalgebra w) :=
  (F.shiftedAdaptedIdeal w).toSubmodule ⊓ (F.layer 2).comap (F.adaptedCoefficientMap w 0)

include hw in
theorem normalizedRelative_coefficient_mem_two (p : F.normalizedRelativeSubmodule w) (α : σ →₀ ℕ) :
    coefficients p.val.val α ∈ F.layer 2 := by
  by_cases hα : α = 0
  · subst α
    exact p.property.2
  · exact F.antitone (by have := positive_weight_of_ne_zero w hw hα; omega) (p.property.1 α)

noncomputable def relativeSquarePolynomial (p : F.normalizedRelativeSubmodule w) :
    VectorPolynomial σ ℚ F.squareLieSubalgebra :=
  restrictCoefficients F.squareLieSubalgebra.toSubmodule (pair p.val.val 0) (by
    intro α
    rw [coefficients_pair, map_zero, Finsupp.zero_apply]
    apply (F.mem_squareLieSubalgebra _).mpr
    simpa only [sub_zero] using F.normalizedRelative_coefficient_mem_two w hw p α)

theorem relativeSquarePolynomial_coefficient (p : F.normalizedRelativeSubmodule w) (α : σ →₀ ℕ) :
    (coefficients (F.relativeSquarePolynomial w hw p) α : L × L) = (coefficients p.val.val α, 0) := by
  rw [relativeSquarePolynomial, coefficients_restrictCoefficients, coefficients_pair, map_zero,
    Finsupp.zero_apply]

theorem relativeSquarePolynomial_adapted (p : F.normalizedRelativeSubmodule w) :
    F.relativeSquarePolynomial w hw p ∈ F.squareFiltration.adaptedLieSubalgebra w := by
  intro α
  change (coefficients (F.relativeSquarePolynomial w hw p) α : L × L) ∈ F.squareLayer (Finsupp.weight w α)
  rw [F.relativeSquarePolynomial_coefficient]
  refine ⟨p.val.property α, (F.layer _).zero_mem, ?_⟩
  change coefficients p.val.val α - 0 ∈ F.layer (Finsupp.weight w α + 1)
  rw [sub_zero]
  exact p.property.1 α

noncomputable def relativeSquareLift :
    F.normalizedRelativeSubmodule w →ₗ[ℚ] F.squareFiltration.adaptedLieSubalgebra w where
  toFun p := ⟨F.relativeSquarePolynomial w hw p, F.relativeSquarePolynomial_adapted w hw p⟩
  map_add' p q := by
    apply Subtype.ext
    apply coefficients.injective
    apply Finsupp.ext
    intro α
    change coefficients (F.relativeSquarePolynomial w hw (p + q)) α =
      coefficients (F.relativeSquarePolynomial w hw p + F.relativeSquarePolynomial w hw q) α
    rw [map_add, Finsupp.add_apply]
    apply Subtype.ext
    change (coefficients (F.relativeSquarePolynomial w hw (p + q)) α : L × L) =
      (coefficients (F.relativeSquarePolynomial w hw p) α : L × L) +
        (coefficients (F.relativeSquarePolynomial w hw q) α : L × L)
    rw [F.relativeSquarePolynomial_coefficient, F.relativeSquarePolynomial_coefficient,
      F.relativeSquarePolynomial_coefficient]
    change (coefficients (p.val.val + q.val.val) α, 0) = _
    simp only [map_add, Finsupp.add_apply, Prod.mk_add_mk, add_zero]
  map_smul' c p := by
    apply Subtype.ext
    apply coefficients.injective
    apply Finsupp.ext
    intro α
    change coefficients (F.relativeSquarePolynomial w hw (c • p)) α =
      coefficients (c • F.relativeSquarePolynomial w hw p) α
    rw [map_smul, Finsupp.smul_apply]
    apply Subtype.ext
    change (coefficients (F.relativeSquarePolynomial w hw (c • p)) α : L × L) =
      c • (coefficients (F.relativeSquarePolynomial w hw p) α : L × L)
    rw [F.relativeSquarePolynomial_coefficient, F.relativeSquarePolynomial_coefficient]
    change (coefficients (c • p.val.val) α, 0) = _
    simp only [map_smul, Finsupp.smul_apply, Prod.smul_mk, smul_zero]

noncomputable def relativeSquareSymbolMap :
    F.normalizedRelativeSubmodule w →ₗ[ℚ] F.squareFiltration.PolynomialSymbol w :=
  (F.squareFiltration.polynomialSymbolMap w).toLinearMap.comp (F.relativeSquareLift w hw)

theorem relativeSquareSymbolMap_eq_zero_iff (p : F.normalizedRelativeSubmodule w) :
    F.relativeSquareSymbolMap w hw p = 0 ↔ p.val ∈ F.shiftedPolynomialIdeal w 2 := by
  change F.squareFiltration.polynomialSymbolMap w (F.relativeSquareLift w hw p) = 0 ↔ _
  rw [F.squareFiltration.polynomialSymbolMap_eq_zero_iff]
  constructor
  · intro hp α
    have ha := hp α
    change (coefficients (F.relativeSquarePolynomial w hw p) α : L × L) ∈
      F.squareLayer (Finsupp.weight w α + 1) at ha
    rw [F.relativeSquarePolynomial_coefficient] at ha
    change coefficients p.val.val α ∈ F.layer (Finsupp.weight w α + 2)
    simpa only [sub_zero] using ha.2.2
  · intro hp α
    change (coefficients (F.relativeSquarePolynomial w hw p) α : L × L) ∈
      F.squareLayer (Finsupp.weight w α + 1)
    rw [F.relativeSquarePolynomial_coefficient]
    refine ⟨p.property.1 α, (F.layer _).zero_mem, ?_⟩
    change coefficients p.val.val α - 0 ∈ F.layer (Finsupp.weight w α + 2)
    rw [sub_zero]
    exact hp α

noncomputable def normalizedRelativeFirstJet : F.normalizedRelativeSubmodule w →ₗ[ℚ] F.FilteredFirstJet w :=
  (F.filteredFirstJetMap w).toLinearMap.comp (F.normalizedRelativeSubmodule w).subtype

theorem relativeSquareSymbolMap_eq_iff (p q : F.normalizedRelativeSubmodule w) :
    F.relativeSquareSymbolMap w hw p = F.relativeSquareSymbolMap w hw q ↔
      F.normalizedRelativeFirstJet w p = F.normalizedRelativeFirstJet w q := by
  rw [← sub_eq_zero, ← map_sub, F.relativeSquareSymbolMap_eq_zero_iff]
  rw [← sub_eq_zero, ← map_sub]
  exact (F.filteredFirstJetMap_eq_zero_iff w (p - q).val).symm

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.SquareSymbolProjection
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (w : σ → ℕ)

noncomputable def filteredFirstJetConstant : F.FilteredFirstJet w →ₗ[ℚ] L ⧸ F.layer 2 :=
  (F.shiftedPolynomialIdeal w 2).toSubmodule.liftQ
    ((F.layer 2).mkQ.comp (F.adaptedCoefficientMap w 0)) (by
      intro p hp
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      change coefficients p.val 0 ∈ F.layer 2
      have hc : coefficients p.val 0 ∈ F.layer (Finsupp.weight w 0 + 2) := hp 0
      simpa only [map_zero, Nat.zero_add] using hc)

@[simp] theorem filteredFirstJetConstant_map (p : F.adaptedLieSubalgebra w) :
    F.filteredFirstJetConstant w (F.filteredFirstJetMap w p) =
      (F.layer 2).mkQ (coefficients p.val 0) := rfl

noncomputable def normalizedFirstJetKernel : Submodule ℚ (F.FilteredFirstJet w) :=
  LinearMap.ker (F.filteredFirstJetSymbol w).toLinearMap ⊓ LinearMap.ker (F.filteredFirstJetConstant w)

theorem normalizedRelativeFirstJet_range :
    LinearMap.range (F.normalizedRelativeFirstJet w) = F.normalizedFirstJetKernel w := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    constructor
    · change F.polynomialSymbolMap w p.val = 0
      exact (F.polynomialSymbolMap_eq_zero_iff w p.val).mpr p.property.1
    · change (F.layer 2).mkQ (coefficients p.val.val 0) = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr p.property.2
  · intro hx
    obtain ⟨p, rfl⟩ := F.filteredFirstJetMap_surjective w x
    have hp : p ∈ F.shiftedAdaptedIdeal w :=
      (F.polynomialSymbolMap_eq_zero_iff w p).mp hx.1
    have hzero : coefficients p.val 0 ∈ F.layer 2 :=
      (Submodule.Quotient.mk_eq_zero _).mp hx.2
    exact ⟨⟨p, hp, hzero⟩, rfl⟩

variable (hw : ∀ i, 0 < w i)

theorem relativeSquareSymbolMap_ker :
    LinearMap.ker (F.normalizedRelativeFirstJet w) = LinearMap.ker (F.relativeSquareSymbolMap w hw) := by
  ext p
  change F.normalizedRelativeFirstJet w p = 0 ↔ F.relativeSquareSymbolMap w hw p = 0
  simpa only [map_zero] using (F.relativeSquareSymbolMap_eq_iff w hw p 0).symm

noncomputable def relativeFirstJetRangeEquiv :
    LinearMap.range (F.normalizedRelativeFirstJet w) ≃ₗ[ℚ]
      LinearMap.range (F.relativeSquareSymbolMap w hw) :=
  (F.normalizedRelativeFirstJet w).quotKerEquivRange.symm.trans
    ((Submodule.quotEquivOfEq _ _ (F.relativeSquareSymbolMap_ker w hw)).trans
      (F.relativeSquareSymbolMap w hw).quotKerEquivRange)

theorem relativeFirstJetRangeEquiv_apply (p : F.normalizedRelativeSubmodule w) :
    (F.relativeFirstJetRangeEquiv w hw ⟨F.normalizedRelativeFirstJet w p, ⟨p, rfl⟩⟩ :
      F.squareFiltration.PolynomialSymbol w) = F.relativeSquareSymbolMap w hw p := by
  dsimp only [relativeFirstJetRangeEquiv, LinearEquiv.trans_apply]
  rw [(F.normalizedRelativeFirstJet w).quotKerEquivRange_symm_apply_image p ⟨p, rfl⟩]
  rfl

noncomputable def normalizedRelativeKernelEquiv :
    F.normalizedFirstJetKernel w ≃ₗ[ℚ] LinearMap.range (F.relativeSquareSymbolMap w hw) :=
  (LinearEquiv.ofEq _ _ (F.normalizedRelativeFirstJet_range w).symm).trans
    (F.relativeFirstJetRangeEquiv w hw)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (w : σ → ℕ)

noncomputable def squareSndSymbolMap : F.squareFiltration.PolynomialSymbol w →ₗ⁅ℚ⁆ F.PolynomialSymbol w :=
  F.squareFiltration.filteredPolynomialSymbolMap F F.squareSnd (fun _ _ hx => hx.2.1) w

theorem squareSndSymbolMap_map_eq_zero_iff (r : F.squareFiltration.adaptedLieSubalgebra w) :
    F.squareSndSymbolMap w (F.squareFiltration.polynomialSymbolMap w r) = 0 ↔
      ∀ α, (coefficients r.val α).val.2 ∈ F.layer (Finsupp.weight w α + 1) := by
  change F.polynomialSymbolMap w
    (F.squareFiltration.filteredPolynomialMap F F.squareSnd (fun _ _ hx => hx.2.1) w r) = 0 ↔ _
  rw [F.polynomialSymbolMap_eq_zero_iff]
  change (∀ α, coefficients (VectorPolynomial.map F.squareSnd.toLinearMap r.val) α ∈
    F.layer (Finsupp.weight w α + 1)) ↔ _
  simp only [coefficients_map]
  rfl

variable (hw : ∀ i, 0 < w i)

theorem squareSndSymbolMap_relative (p : F.normalizedRelativeSubmodule w) :
    F.squareSndSymbolMap w (F.relativeSquareSymbolMap w hw p) = 0 := by
  apply (F.squareSndSymbolMap_map_eq_zero_iff w (F.relativeSquareLift w hw p)).mpr
  intro α
  change (coefficients (F.relativeSquarePolynomial w hw p) α).val.2 ∈ _
  rw [F.relativeSquarePolynomial_coefficient]
  exact (F.layer _).zero_mem

theorem relativeSquareSymbolMap_range :
    LinearMap.range (F.relativeSquareSymbolMap w hw) = (F.squareSndSymbolMap w).ker.toSubmodule := by
  apply le_antisymm
  · rintro x ⟨p, rfl⟩
    exact F.squareSndSymbolMap_relative w hw p
  · intro x hx
    obtain ⟨r, rfl⟩ := F.squareFiltration.polynomialSymbolMap_surjective w x
    have hs : ∀ α, (coefficients r.val α).val.2 ∈ F.layer (Finsupp.weight w α + 1) :=
      (F.squareSndSymbolMap_map_eq_zero_iff w r).mp hx
    let p : VectorPolynomial σ ℚ L :=
      VectorPolynomial.map F.squareFst.toLinearMap r.val - VectorPolynomial.map F.squareSnd.toLinearMap r.val
    have hc (α : σ →₀ ℕ) : coefficients p α =
        (coefficients r.val α).val.1 - (coefficients r.val α).val.2 := by
      simp only [p, map_sub, Finsupp.sub_apply, coefficients_map]
      rfl
    have hp : ∀ α, coefficients p α ∈ F.layer (Finsupp.weight w α + 1) := by
      intro α
      rw [hc]
      exact (r.property α).2.2
    have hpa : p ∈ F.adaptedLieSubalgebra w :=
      fun α => F.antitone (Nat.le_succ _) (hp α)
    have hp0 : coefficients p 0 ∈ F.layer 2 := by
      rw [hc]
      exact (F.mem_squareLieSubalgebra _).mp (coefficients r.val 0).property
    let q : F.normalizedRelativeSubmodule w := ⟨⟨p, hpa⟩, hp, hp0⟩
    refine ⟨q, ?_⟩
    apply (F.squareFiltration.polynomialSymbolMap_eq_iff w (F.relativeSquareLift w hw q) r).mpr
    intro α
    rw [map_sub, Finsupp.sub_apply]
    change (coefficients (F.relativeSquarePolynomial w hw q) α).val - (coefficients r.val α).val ∈
      F.squareLayer (Finsupp.weight w α + 1)
    rw [F.relativeSquarePolynomial_coefficient]
    change (coefficients p α, (0 : L)) - (coefficients r.val α).val ∈ _
    rw [hc]
    have he : ((coefficients r.val α).val.1 - (coefficients r.val α).val.2, (0 : L)) -
        (coefficients r.val α).val = (-(coefficients r.val α).val.2, -(coefficients r.val α).val.2) := by
      apply Prod.ext <;> dsimp <;> abel
    rw [he]
    exact ⟨(F.layer _).neg_mem (hs α), (F.layer _).neg_mem (hs α), by simp⟩

noncomputable def normalizedRelativeSquareKernelEquiv :
    F.normalizedFirstJetKernel w ≃ₗ[ℚ] (F.squareSndSymbolMap w).ker :=
  (F.normalizedRelativeKernelEquiv w hw).trans
    (LinearEquiv.ofEq _ _ (F.relativeSquareSymbolMap_range w hw))

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.SquarePolynomialCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (w : σ → ℕ)

def squareDiagonalLie : L →ₗ⁅ℚ⁆ F.squareLieSubalgebra where
  toFun x := ⟨(x, x), (F.mem_squareLieSubalgebra _).mpr (by simp)⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
  map_lie' := Subtype.ext rfl

noncomputable def squareFstPolynomialMap :
    F.squareFiltration.adaptedLieSubalgebra w →ₗ⁅ℚ⁆ F.adaptedLieSubalgebra w :=
  F.squareFiltration.filteredPolynomialMap F F.squareFst (fun _ _ hx => hx.1) w

noncomputable def squareSndPolynomialMap :
    F.squareFiltration.adaptedLieSubalgebra w →ₗ⁅ℚ⁆ F.adaptedLieSubalgebra w :=
  F.squareFiltration.filteredPolynomialMap F F.squareSnd (fun _ _ hx => hx.2.1) w

noncomputable def squareDiagonalPolynomialMap :
    F.adaptedLieSubalgebra w →ₗ⁅ℚ⁆ F.squareFiltration.adaptedLieSubalgebra w :=
  F.filteredPolynomialMap F.squareFiltration F.squareDiagonalLie
    (fun j x hx => ⟨hx, hx, by change x - x ∈ F.layer (j + 1); simp⟩) w

theorem squareFstPolynomialMap_coefficient (r : F.squareFiltration.adaptedLieSubalgebra w)
    (α : σ →₀ ℕ) : coefficients (F.squareFstPolynomialMap w r).val α =
      (coefficients r.val α).val.1 := by
  change coefficients (VectorPolynomial.map F.squareFst.toLinearMap r.val) α = _
  rw [coefficients_map]
  rfl

theorem squareSndPolynomialMap_coefficient (r : F.squareFiltration.adaptedLieSubalgebra w)
    (α : σ →₀ ℕ) : coefficients (F.squareSndPolynomialMap w r).val α =
      (coefficients r.val α).val.2 := by
  change coefficients (VectorPolynomial.map F.squareSnd.toLinearMap r.val) α = _
  rw [coefficients_map]
  rfl

theorem squareDiagonalPolynomialMap_coefficient (p : F.adaptedLieSubalgebra w) (α : σ →₀ ℕ) :
    (coefficients (F.squareDiagonalPolynomialMap w p).val α).val =
      (coefficients p.val α, coefficients p.val α) := by
  change (coefficients (VectorPolynomial.map F.squareDiagonalLie.toLinearMap p.val) α).val = _
  rw [coefficients_map]
  rfl

theorem square_polynomial_ext {r q : F.squareFiltration.adaptedLieSubalgebra w}
    (hf : F.squareFstPolynomialMap w r = F.squareFstPolynomialMap w q)
    (hs : F.squareSndPolynomialMap w r = F.squareSndPolynomialMap w q) : r = q := by
  apply Subtype.ext
  apply coefficients.injective
  apply Finsupp.ext
  intro α
  apply Subtype.ext
  apply Prod.ext
  · have he := congrArg (fun p : F.adaptedLieSubalgebra w => coefficients p.val α) hf
    simpa only [F.squareFstPolynomialMap_coefficient] using he
  · have he := congrArg (fun p : F.adaptedLieSubalgebra w => coefficients p.val α) hs
    simpa only [F.squareSndPolynomialMap_coefficient] using he

@[simp] theorem squareFstPolynomialMap_diagonal (p : F.adaptedLieSubalgebra w) :
    F.squareFstPolynomialMap w (F.squareDiagonalPolynomialMap w p) = p := by
  apply Subtype.ext
  apply coefficients.injective
  apply Finsupp.ext
  intro α
  rw [F.squareFstPolynomialMap_coefficient, F.squareDiagonalPolynomialMap_coefficient]

@[simp] theorem squareSndPolynomialMap_diagonal (p : F.adaptedLieSubalgebra w) :
    F.squareSndPolynomialMap w (F.squareDiagonalPolynomialMap w p) = p := by
  apply Subtype.ext
  apply coefficients.injective
  apply Finsupp.ext
  intro α
  rw [F.squareSndPolynomialMap_coefficient, F.squareDiagonalPolynomialMap_coefficient]

@[simp] theorem squareFstPolynomialMap_relative (hw : ∀ i, 0 < w i)
    (p : F.normalizedRelativeSubmodule w) :
    F.squareFstPolynomialMap w (F.relativeSquareLift w hw p) = p.val := by
  apply Subtype.ext
  apply coefficients.injective
  apply Finsupp.ext
  intro α
  rw [F.squareFstPolynomialMap_coefficient]
  change (coefficients (F.relativeSquarePolynomial w hw p) α).val.1 = _
  rw [F.relativeSquarePolynomial_coefficient]

@[simp] theorem squareSndPolynomialMap_relative (hw : ∀ i, 0 < w i)
    (p : F.normalizedRelativeSubmodule w) :
    F.squareSndPolynomialMap w (F.relativeSquareLift w hw p) = 0 := by
  apply Subtype.ext
  apply coefficients.injective
  apply Finsupp.ext
  intro α
  rw [F.squareSndPolynomialMap_coefficient]
  change (coefficients (F.relativeSquarePolynomial w hw p) α).val.2 = coefficients 0 α
  rw [F.relativeSquarePolynomial_coefficient, map_zero, Finsupp.zero_apply]

noncomputable def squareDiagonalSymbolMap :
    F.PolynomialSymbol w →ₗ⁅ℚ⁆ F.squareFiltration.PolynomialSymbol w :=
  F.filteredPolynomialSymbolMap F.squareFiltration F.squareDiagonalLie
    (fun j x hx => ⟨hx, hx, by change x - x ∈ F.layer (j + 1); simp⟩) w

@[simp] theorem squareDiagonalSymbolMap_symbol (p : F.adaptedLieSubalgebra w) :
    F.squareDiagonalSymbolMap w (F.polynomialSymbolMap w p) =
      F.squareFiltration.polynomialSymbolMap w (F.squareDiagonalPolynomialMap w p) := rfl

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ReducedSquareSymbol
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s t : ℕ}
  (F : NilpotentLieFiltration L s)

theorem quotientLie_mem_iff (I : LieIdeal ℚ L) (hI : F.layer (t + 1) ≤ I.toSubmodule)
    (j : ℕ) (x : L) :
    lieQuotientMap I x ∈ (F.quotientLie I hI).layer j ↔ x ∈ F.layer j ⊔ I.toSubmodule := by
  change x ∈ ((F.layer j).map I.toSubmodule.mkQ).comap I.toSubmodule.mkQ ↔ _
  rw [Submodule.comap_map_mkQ, sup_comm]

noncomputable def quotientGradedMap (I : LieIdeal ℚ L) (hI : F.layer (t + 1) ≤ I.toSubmodule) :
    F.AssociatedGraded →ₗ⁅ℚ⁆ (F.quotientLie I hI).AssociatedGraded :=
  F.associatedGradedMap (F.quotientLie I hI) (lieQuotientMap I)
    (fun _ _ hx => F.quotientLie_mem I hI hx)

@[simp] theorem quotientGradedMap_piece (I : LieIdeal ℚ L) (hI : F.layer (t + 1) ≤ I.toSubmodule)
    (j : ℕ) (x : F.layer j) :
    F.quotientGradedMap I hI (F.associatedGradedPieceMap j x) =
      (F.quotientLie I hI).associatedGradedPieceMap j
        ⟨lieQuotientMap I x, F.quotientLie_mem I hI x.property⟩ :=
  F.associatedGradedMap_piece _ _ _ j x

theorem quotientGradedMap_piece_eq_zero_iff (I : LieIdeal ℚ L)
    (hI : F.layer (t + 1) ≤ I.toSubmodule) (j : ℕ) (x : F.layer j) :
    F.quotientGradedMap I hI (F.associatedGradedPieceMap j x) = 0 ↔
      (x : L) ∈ F.layer (j + 1) ⊔ I.toSubmodule := by
  rw [F.quotientGradedMap_piece, associatedGradedPieceMap_eq_zero_iff,
    F.quotientLie_mem_iff]

variable (F : NilpotentLieFiltration L (s + 1))

noncomputable def quotientTopGradedMap : F.AssociatedGraded →ₗ⁅ℚ⁆ F.quotientTop.AssociatedGraded :=
  F.quotientGradedMap (F.layerIdeal (s + 1)) le_rfl

theorem quotientTopGradedMap_piece_eq_zero_iff (j : ℕ) (hj : j ≤ s) (x : F.layer j) :
    F.quotientTopGradedMap (F.associatedGradedPieceMap j x) = 0 ↔ (x : L) ∈ F.layer (j + 1) := by
  have hle : (F.layerIdeal (s + 1)).toSubmodule ≤ F.layer (j + 1) :=
    F.antitone (Nat.add_le_add_right hj 1)
  have h := F.quotientGradedMap_piece_eq_zero_iff (F.layerIdeal (s + 1)) (t := s) le_rfl j x
  rw [sup_eq_left.mpr hle] at h
  convert h using 1
  rfl

theorem quotientTopGradedMap_top (x : F.layer (s + 1)) :
    F.quotientTopGradedMap (F.associatedGradedPieceMap (s + 1) x) = 0 := by
  apply (F.quotientGradedMap_piece_eq_zero_iff (F.layerIdeal (s + 1)) le_rfl (s + 1) x).mpr
  exact (show (F.layerIdeal (s + 1)).toSubmodule ≤
    F.layer (s + 1 + 1) ⊔ (F.layerIdeal (s + 1)).toSubmodule from le_sup_right) x.property

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial NilpotentLieBCHGroup

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem mem_normalizedRelative_iff_firstJet (w : σ → ℕ) (p : F.adaptedLieSubalgebra w) :
    p ∈ F.normalizedRelativeSubmodule w ↔
      F.filteredFirstJetMap w p ∈ F.normalizedFirstJetKernel w := by
  change (p ∈ F.shiftedAdaptedIdeal w ∧ coefficients p.val 0 ∈ F.layer 2) ↔
    (F.polynomialSymbolMap w p = 0 ∧ (F.layer 2).mkQ (coefficients p.val 0) = 0)
  rw [F.polynomialSymbolMap_eq_zero_iff]
  constructor
  · rintro ⟨hp, hc⟩
    exact ⟨hp, (Submodule.Quotient.mk_eq_zero _).mpr hc⟩
  · rintro ⟨hp, hc⟩
    exact ⟨hp, (Submodule.Quotient.mk_eq_zero _).mp hc⟩

theorem normalizedRelative_mem_of_firstJet_eq (w : σ → ℕ) {p q : F.adaptedLieSubalgebra w}
    (hp : p ∈ F.normalizedRelativeSubmodule w)
    (hpq : F.filteredFirstJetMap w p = F.filteredFirstJetMap w q) :
    q ∈ F.normalizedRelativeSubmodule w := by
  rw [F.mem_normalizedRelative_iff_firstJet] at hp ⊢
  rw [← hpq]
  exact hp

variable (h : σ → ℚ) (e m : L)
  (p : F.adaptedLieSubalgebra (fun _ : σ => 1))

theorem normalizedRelativeLog_shifted :
    F.normalizedRelativeLog h e m p ∈ F.shiftedAdaptedIdeal (fun _ : σ => 1) := by
  apply (F.polynomialSymbolMap_eq_zero_iff (fun _ => 1) _).mp
  change F.polynomialSymbolMap (fun _ => 1)
    (lieBCH s (F.normalizedShiftAdapted h (-e) (-m) p) (-p)) = 0
  rw [map_lieBCH, map_neg]
  have he : F.polynomialSymbolMap (fun _ => 1) (F.normalizedShiftAdapted h (-e) (-m) p) =
      F.polynomialSymbolMap (fun _ => 1) p := by
    apply (F.polynomialSymbolMap_eq_iff (fun _ => 1) _ _).mpr
    exact F.normalizedShiftLog_sub_coefficient_mem (fun _ => 1) (by simp) h (-e) (-m)
      ((F.mem_adaptedSubmodule (fun _ => 1) _).mp p.property)
  rw [he]
  exact congrArg NilpotentLieBCHGroup.coord
    (mul_inv_cancel (⟨F.polynomialSymbolMap (fun _ => 1) p⟩ :
      F.PolynomialSymbolGroup (fun _ : σ => 1)))

theorem normalizedRelativeLog_horizontal
    (hzero : coefficients (normalizedShiftLog s h (-e) (-m) p.val - p.val) 0 ∈ F.layer 2) :
    coefficients (F.normalizedRelativeLog h e m p).val 0 ∈ F.layer 2 := by
  apply (lieQuotientMap_eq_zero (F.layerIdeal 2) _).mp
  rw [← eval_zero_eq_coefficient]
  change lieQuotientMap (F.layerIdeal 2)
    (eval (0 : σ → ℚ) ((F.adaptedLieSubalgebra (fun _ => 1)).incl
      (lieBCH s (F.normalizedShiftAdapted h (-e) (-m) p) (-p)))) = 0
  rw [map_lieBCH, eval_lieBCH, F.horizontal_bch, map_neg, map_neg, map_neg]
  have hz := (lieQuotientMap_eq_zero (F.layerIdeal 2) _).mpr hzero
  rw [← eval_zero_eq_coefficient, map_sub, map_sub] at hz
  rw [sub_eq_add_neg] at hz
  exact hz

theorem normalizedRelativeLog_mem
    (hzero : coefficients (normalizedShiftLog s h (-e) (-m) p.val - p.val) 0 ∈ F.layer 2) :
    F.normalizedRelativeLog h e m p ∈ F.normalizedRelativeSubmodule (fun _ : σ => 1) :=
  ⟨F.normalizedRelativeLog_shifted h e m p, F.normalizedRelativeLog_horizontal h e m p hzero⟩

variable [Fintype σ]

noncomputable def differentiatedRelativeLog : F.adaptedLieSubalgebra (fun _ : σ => 1) :=
  F.adaptedLogDerivative h p - F.adaptedConstant (fun _ => 1) e -
    dualAdjoint (⟨p⟩ : (F.adaptedPolynomialFiltration (fun _ : σ => 1)).Group)
      (F.adaptedConstant (fun _ => 1) m)

theorem differentiatedRelativeLog_mem
    (hzero : coefficients (normalizedShiftLog s h (-e) (-m) p.val - p.val) 0 ∈ F.layer 2) :
    F.differentiatedRelativeLog h e m p ∈ F.normalizedRelativeSubmodule (fun _ : σ => 1) :=
  F.normalizedRelative_mem_of_firstJet_eq (fun _ => 1)
    (F.normalizedRelativeLog_mem h e m p hzero) (F.filteredFirstJet_normalizedRelativeLog h e m p)

theorem normalizedRelative_square_symbol
    (hzero : coefficients (normalizedShiftLog s h (-e) (-m) p.val - p.val) 0 ∈ F.layer 2) :
    F.relativeSquareSymbolMap (fun _ => 1) (by simp)
        ⟨F.normalizedRelativeLog h e m p, F.normalizedRelativeLog_mem h e m p hzero⟩ =
      F.relativeSquareSymbolMap (fun _ => 1) (by simp)
        ⟨F.differentiatedRelativeLog h e m p, F.differentiatedRelativeLog_mem h e m p hzero⟩ := by
  apply (F.relativeSquareSymbolMap_eq_iff (fun _ => 1) (by simp) _ _).mpr
  exact F.filteredFirstJet_normalizedRelativeLog h e m p

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1))

noncomputable def reducedSquareGradedDiagonalPiece (j : ℕ) :
    F.layer j →ₗ[ℚ] F.squareFiltration.quotientTop.AssociatedGraded :=
  F.squareFiltration.quotientTopGradedMap.toLinearMap.comp (F.squareGradedDiagonalPiece j)

noncomputable def reducedSquareGradedRelativePiece (j : ℕ) (hj : 1 ≤ j) :
    F.layer (j + 1) →ₗ[ℚ] F.squareFiltration.quotientTop.AssociatedGraded :=
  F.squareFiltration.quotientTopGradedMap.toLinearMap.comp (F.squareGradedRelativePiece j hj)

theorem reducedSquareGradedDiagonalPiece_eq_zero_iff (j : ℕ) (hj : j ≤ s) (x : F.layer j) :
    F.reducedSquareGradedDiagonalPiece j x = 0 ↔ (x : L) ∈ F.layer (j + 1) := by
  change F.squareFiltration.quotientTopGradedMap
    (F.squareFiltration.associatedGradedPieceMap j (F.squareDiagonalLayer j x)) = 0 ↔ _
  rw [F.squareFiltration.quotientTopGradedMap_piece_eq_zero_iff j hj]
  exact (F.squareFiltration.associatedGradedPieceMap_eq_zero_iff j _).symm.trans
    (F.squareGradedDiagonalPiece_eq_zero_iff j x)

theorem reducedSquareGradedRelativePiece_eq_zero_iff (j : ℕ) (hpos : 1 ≤ j) (hj : j ≤ s)
    (x : F.layer (j + 1)) :
    F.reducedSquareGradedRelativePiece j hpos x = 0 ↔ (x : L) ∈ F.layer (j + 2) := by
  change F.squareFiltration.quotientTopGradedMap
    (F.squareFiltration.associatedGradedPieceMap j (F.squareRelativeLayer j hpos x)) = 0 ↔ _
  rw [F.squareFiltration.quotientTopGradedMap_piece_eq_zero_iff j hj]
  exact (F.squareFiltration.associatedGradedPieceMap_eq_zero_iff j _).symm.trans
    (F.squareGradedRelativePiece_eq_zero_iff j hpos x)

theorem reducedSquareGradedRelative_top_injective (hs : 1 ≤ s) :
    Function.Injective (F.reducedSquareGradedRelativePiece s hs) := by
  intro x y hxy
  have hz : F.reducedSquareGradedRelativePiece s hs (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have h := (F.reducedSquareGradedRelativePiece_eq_zero_iff s hs le_rfl (x - y)).mp hz
  apply Subtype.ext
  apply sub_eq_zero.mp
  simpa only [Submodule.coe_sub, F.terminal, Submodule.mem_bot] using h

theorem reducedSquareGradedDiagonal_top (x : F.layer (s + 1)) :
    F.reducedSquareGradedDiagonalPiece (s + 1) x = 0 :=
  F.squareFiltration.quotientTopGradedMap_top (F.squareDiagonalLayer (s + 1) x)

theorem reducedSquareGradedDiagonal_lie (i j : ℕ) (x : F.layer i) (y : F.layer j) :
    ⁅F.reducedSquareGradedDiagonalPiece i x, F.reducedSquareGradedDiagonalPiece j y⁆ =
      F.reducedSquareGradedDiagonalPiece (i + j)
        ⟨⁅(x : L), (y : L)⁆, F.lie_mem x.property y.property⟩ := by
  exact (F.squareFiltration.quotientTopGradedMap.map_lie _ _).symm.trans
    (congrArg F.squareFiltration.quotientTopGradedMap (F.squareGradedDiagonalPiece_lie i j x y))

theorem reducedSquareGradedDiagonal_relative_lie (i j : ℕ) (hj : 1 ≤ j)
    (x : F.layer i) (y : F.layer (j + 1)) :
    ⁅F.reducedSquareGradedDiagonalPiece i x, F.reducedSquareGradedRelativePiece j hj y⁆ =
      F.reducedSquareGradedRelativePiece (i + j) (by omega)
        ⟨⁅(x : L), (y : L)⁆, by simpa only [Nat.add_assoc] using F.lie_mem x.property y.property⟩ := by
  exact (F.squareFiltration.quotientTopGradedMap.map_lie _ _).symm.trans
    (congrArg F.squareFiltration.quotientTopGradedMap (F.squareGradedDiagonal_relative_lie i j hj x y))

theorem reducedSquareGradedRelative_lie (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (x : F.layer (i + 1)) (y : F.layer (j + 1)) :
    ⁅F.reducedSquareGradedRelativePiece i hi x, F.reducedSquareGradedRelativePiece j hj y⁆ = 0 := by
  exact (F.squareFiltration.quotientTopGradedMap.map_lie _ _).symm.trans
    ((congrArg F.squareFiltration.quotientTopGradedMap
      (F.squareGradedRelativePiece_lie_eq_zero i j hi hj x y)).trans
        (map_zero F.squareFiltration.quotientTopGradedMap))

noncomputable def reducedSquareGradedRelativeSubalgebra :
    LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded :=
  F.squareGradedRelativeSubalgebra.map F.squareFiltration.quotientTopGradedMap

theorem reducedSquareGradedRelativeSubalgebra_lie_eq_zero
    {x y : F.squareFiltration.quotientTop.AssociatedGraded}
    (hx : x ∈ F.reducedSquareGradedRelativeSubalgebra)
    (hy : y ∈ F.reducedSquareGradedRelativeSubalgebra) : ⁅x, y⁆ = 0 := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact (F.squareFiltration.quotientTopGradedMap.map_lie a b).symm.trans
    ((congrArg F.squareFiltration.quotientTopGradedMap
      (F.squareGradedRelative_lie_eq_zero ha hb)).trans (map_zero F.squareFiltration.quotientTopGradedMap))

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial NilpotentLieBCHGroup

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (w : σ → ℕ) (hw : ∀ i, 0 < w i)

theorem square_relative_diagonal_factorization
    (r : F.squareFiltration.adaptedLieSubalgebra w) (q p : F.adaptedLieSubalgebra w)
    (y : F.normalizedRelativeSubmodule w)
    (hf : F.squareFstPolynomialMap w r = q) (hs : F.squareSndPolynomialMap w r = p)
    (hy : y.val = lieBCH s q (-p)) :
    r = lieBCH s (F.relativeSquareLift w hw y) (F.squareDiagonalPolynomialMap w p) := by
  apply F.square_polynomial_ext w
  · rw [hf, map_lieBCH, F.squareFstPolynomialMap_relative, F.squareFstPolynomialMap_diagonal, hy]
    have he : ((⟨q⟩ : (F.adaptedPolynomialFiltration w).Group) * ⟨p⟩⁻¹) * ⟨p⟩ = ⟨q⟩ := by group
    exact (congrArg NilpotentLieBCHGroup.coord he).symm
  · rw [hs, map_lieBCH, F.squareSndPolynomialMap_relative, F.squareSndPolynomialMap_diagonal]
    exact (lieBCH_zero_left (F.adaptedPolynomialFiltration w).lowerCentralSeries_eq_bot p).symm

variable [Fintype σ] (h : σ → ℚ) (e m : L)
  (p : F.adaptedLieSubalgebra (fun _ : σ => 1))

theorem normalized_square_symbol_factorization
    (hzero : coefficients (normalizedShiftLog s h (-e) (-m) p.val - p.val) 0 ∈ F.layer 2)
    (r : F.squareFiltration.adaptedLieSubalgebra (fun _ : σ => 1))
    (hf : F.squareFstPolynomialMap (fun _ => 1) r = F.normalizedShiftAdapted h (-e) (-m) p)
    (hs : F.squareSndPolynomialMap (fun _ => 1) r = p) :
    F.squareFiltration.polynomialSymbolMap (fun _ => 1) r =
      lieBCH s
        (F.relativeSquareSymbolMap (fun _ => 1) (by simp)
          ⟨F.differentiatedRelativeLog h e m p, F.differentiatedRelativeLog_mem h e m p hzero⟩)
        (F.squareDiagonalSymbolMap (fun _ => 1) (F.polynomialSymbolMap (fun _ => 1) p)) := by
  have hr := F.square_relative_diagonal_factorization (fun _ => 1) (by simp) r
    (F.normalizedShiftAdapted h (-e) (-m) p) p
    ⟨F.normalizedRelativeLog h e m p, F.normalizedRelativeLog_mem h e m p hzero⟩ hf hs rfl
  rw [hr, map_lieBCH]
  change lieBCH s
    (F.relativeSquareSymbolMap (fun _ => 1) (by simp)
      ⟨F.normalizedRelativeLog h e m p, F.normalizedRelativeLog_mem h e m p hzero⟩)
    (F.squareFiltration.polynomialSymbolMap (fun _ => 1) (F.squareDiagonalPolynomialMap (fun _ => 1) p)) = _
  rw [F.normalizedRelative_square_symbol h e m p hzero, F.squareDiagonalSymbolMap_symbol]

theorem exists_normalized_square_symbol_factorization
    (hzero : coefficients (normalizedShiftLog s h (-e) (-m) p.val - p.val) 0 ∈ F.layer 2) :
    ∃ r : F.squareFiltration.adaptedLieSubalgebra (fun _ : σ => 1),
      F.squareFstPolynomialMap (fun _ => 1) r = F.normalizedShiftAdapted h (-e) (-m) p ∧
      F.squareSndPolynomialMap (fun _ => 1) r = p ∧
      F.squareFiltration.polynomialSymbolMap (fun _ => 1) r =
        lieBCH s
          (F.relativeSquareSymbolMap (fun _ => 1) (by simp)
            ⟨F.differentiatedRelativeLog h e m p, F.differentiatedRelativeLog_mem h e m p hzero⟩)
          (F.squareDiagonalSymbolMap (fun _ => 1) (F.polynomialSymbolMap (fun _ => 1) p)) := by
  obtain ⟨r, hr, hf, hs⟩ := F.exists_normalized_shift_square (fun _ => 1) (by simp) h (-e) (-m)
    p.val ((F.mem_adaptedSubmodule (fun _ => 1) _).mp p.property) hzero
  let r' : F.squareFiltration.adaptedLieSubalgebra (fun _ : σ => 1) :=
    ⟨r, (F.squareFiltration.mem_adaptedSubmodule (fun _ => 1) _).mpr hr⟩
  have hf' : F.squareFstPolynomialMap (fun _ => 1) r' = F.normalizedShiftAdapted h (-e) (-m) p :=
    Subtype.ext hf
  have hs' : F.squareSndPolynomialMap (fun _ => 1) r' = p := Subtype.ext hs
  exact ⟨r', hf', hs', F.normalized_square_symbol_factorization h e m p hzero r' hf' hs'⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial NilpotentLieBCHGroup

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (h : σ → ℚ)

theorem adaptedLogDerivative_sub_mem {p q : F.adaptedLieSubalgebra (fun _ : σ => 1)}
    (hpq : F.polynomialSymbolMap (fun _ => 1) p = F.polynomialSymbolMap (fun _ => 1) q) :
    F.adaptedLogDerivative h p - F.adaptedLogDerivative h q ∈
      F.shiftedPolynomialIdeal (fun _ : σ => 1) 2 := by
  have hd : p - q ∈ F.shiftedPolynomialIdeal (fun _ : σ => 1) 1 :=
    (F.polynomialSymbolMap_eq_iff (fun _ => 1) p q).mp hpq
  have hbracket : ∀ x ∈ F.shiftedPolynomialIdeal (fun _ : σ => 1) 1,
      ∀ y ∈ F.shiftedPolynomialIdeal (fun _ : σ => 1) 1,
        ⁅x, y⁆ ∈ F.shiftedPolynomialIdeal (fun _ : σ => 1) 2 := by
    intro x hx y hy
    exact F.shiftedPolynomialIdeal_lie_mem (fun _ => 1) (i := 1) (j := 1) hx hy
  apply dualLogDerivative_sub_mem _ _ hbracket
    (F.adaptedPolynomialJet h p) (F.adaptedPolynomialJet h q)
  · rw [F.adaptedPolynomialJet_tangent]
    exact F.directionalDerivative_mem_next h p
  · rw [F.adaptedPolynomialJet_tangent]
    exact F.directionalDerivative_mem_next h q
  · constructor
    · simpa only [map_sub, F.adaptedPolynomialJet_base] using hd
    · have ht := F.adaptedDirectionalDerivative_mem_shifted h 1 hd
      rw [map_sub] at ht
      simpa only [map_sub, F.adaptedPolynomialJet_tangent] using ht

omit [Fintype σ] in
theorem adaptedAdjointConstant_sub_mem {p q : F.adaptedLieSubalgebra (fun _ : σ => 1)}
    (hpq : F.polynomialSymbolMap (fun _ => 1) p = F.polynomialSymbolMap (fun _ => 1) q)
    {m n : L} (hmn : m - n ∈ F.layer 2) :
    dualAdjoint (⟨p⟩ : (F.adaptedPolynomialFiltration (fun _ : σ => 1)).Group)
        (F.adaptedConstant (fun _ => 1) m) -
      dualAdjoint (⟨q⟩ : (F.adaptedPolynomialFiltration (fun _ : σ => 1)).Group)
        (F.adaptedConstant (fun _ => 1) n) ∈ F.shiftedPolynomialIdeal (fun _ : σ => 1) 2 := by
  have hd : p - q ∈ F.shiftedPolynomialIdeal (fun _ : σ => 1) 1 :=
    (F.polynomialSymbolMap_eq_iff (fun _ => 1) p q).mp hpq
  have hbracket : ∀ x ∈ F.shiftedPolynomialIdeal (fun _ : σ => 1) 1,
      ∀ y ∈ F.shiftedPolynomialIdeal (fun _ : σ => 1) 1,
        ⁅x, y⁆ ∈ F.shiftedPolynomialIdeal (fun _ : σ => 1) 2 := by
    intro x hx y hy
    exact F.shiftedPolynomialIdeal_lie_mem (fun _ => 1) (i := 1) (j := 1) hx hy
  apply dualAdjoint_sub_mem _ _ hbracket _ _ _ _
    (F.adaptedConstant_mem_shiftedIdeal (fun _ => 1) m)
    (F.adaptedConstant_mem_shiftedIdeal (fun _ => 1) n) hd
  change F.adaptedConstantLieHom (fun _ : σ => 1) m - F.adaptedConstantLieHom (fun _ => 1) n ∈ _
  rw [← map_sub]
  exact F.adaptedConstant_mem_shiftedPolynomialIdeal (fun _ => 1) 2 hmn

theorem filteredFirstJet_logDerivative_eq {p q : F.adaptedLieSubalgebra (fun _ : σ => 1)}
    (hpq : F.polynomialSymbolMap (fun _ => 1) p = F.polynomialSymbolMap (fun _ => 1) q) :
    F.filteredFirstJetMap (fun _ => 1) (F.adaptedLogDerivative h p) =
      F.filteredFirstJetMap (fun _ => 1) (F.adaptedLogDerivative h q) := by
  rw [← sub_eq_zero, ← map_sub]
  exact (F.filteredFirstJetMap_eq_zero_iff (fun _ => 1) _).mpr (F.adaptedLogDerivative_sub_mem h hpq)

noncomputable def symbolLogDerivative (x : F.PolynomialSymbol (fun _ : σ => 1)) :
    F.FilteredFirstJet (fun _ : σ => 1) :=
  F.filteredFirstJetMap (fun _ => 1)
    (F.adaptedLogDerivative h (Classical.choose (F.polynomialSymbolMap_surjective (fun _ => 1) x)))

@[simp] theorem symbolLogDerivative_map (p : F.adaptedLieSubalgebra (fun _ : σ => 1)) :
    F.symbolLogDerivative h (F.polynomialSymbolMap (fun _ => 1) p) =
      F.filteredFirstJetMap (fun _ => 1) (F.adaptedLogDerivative h p) :=
  F.filteredFirstJet_logDerivative_eq h (Classical.choose_spec
    (F.polynomialSymbolMap_surjective (fun _ => 1) (F.polynomialSymbolMap (fun _ => 1) p)))

noncomputable def symbolAdjointConstant (x : F.PolynomialSymbol (fun _ : σ => 1)) (m : L) :
    F.FilteredFirstJet (fun _ : σ => 1) :=
  F.filteredFirstJetMap (fun _ => 1)
    (dualAdjoint (⟨Classical.choose (F.polynomialSymbolMap_surjective (fun _ => 1) x)⟩ :
      (F.adaptedPolynomialFiltration (fun _ : σ => 1)).Group) (F.adaptedConstant (fun _ => 1) m))

omit [Fintype σ] in
@[simp] theorem symbolAdjointConstant_map (p : F.adaptedLieSubalgebra (fun _ : σ => 1)) (m : L) :
    F.symbolAdjointConstant (F.polynomialSymbolMap (fun _ => 1) p) m =
      F.filteredFirstJetMap (fun _ => 1)
        (dualAdjoint (⟨p⟩ : (F.adaptedPolynomialFiltration (fun _ : σ => 1)).Group)
          (F.adaptedConstant (fun _ => 1) m)) := by
  change F.filteredFirstJetMap (fun _ => 1) _ = F.filteredFirstJetMap (fun _ => 1) _
  rw [← sub_eq_zero, ← map_sub]
  apply (F.filteredFirstJetMap_eq_zero_iff (fun _ => 1) _).mpr
  exact F.adaptedAdjointConstant_sub_mem (Classical.choose_spec
    (F.polynomialSymbolMap_surjective (fun _ => 1) (F.polynomialSymbolMap (fun _ => 1) p))) (by simp)

theorem normalizedRelativeLog_symbol_formula (e m : L)
    (p : F.adaptedLieSubalgebra (fun _ : σ => 1)) :
    F.filteredFirstJetMap (fun _ => 1) (F.normalizedRelativeLog h e m p) =
      F.symbolLogDerivative h (F.polynomialSymbolMap (fun _ => 1) p) -
        F.filteredFirstJetMap (fun _ => 1) (F.adaptedConstant (fun _ => 1) e) -
        F.symbolAdjointConstant (F.polynomialSymbolMap (fun _ => 1) p) m := by
  rw [F.symbolLogDerivative_map, F.symbolAdjointConstant_map,
    F.filteredFirstJet_normalizedRelativeLog, map_sub, map_sub]

theorem differentiatedRelativeLog_firstJet_eq
    {p q : F.adaptedLieSubalgebra (fun _ : σ => 1)}
    (hpq : F.polynomialSymbolMap (fun _ => 1) p = F.polynomialSymbolMap (fun _ => 1) q)
    {e e' m m' : L} (he : e - e' ∈ F.layer 2) (hm : m - m' ∈ F.layer 2) :
    F.filteredFirstJetMap (fun _ => 1) (F.differentiatedRelativeLog h e m p) =
      F.filteredFirstJetMap (fun _ => 1) (F.differentiatedRelativeLog h e' m' q) := by
  change F.filteredFirstJetMap (fun _ => 1) (_ - _ - _) =
    F.filteredFirstJetMap (fun _ => 1) (_ - _ - _)
  rw [map_sub, map_sub, map_sub, map_sub, F.filteredFirstJet_logDerivative_eq h hpq,
    F.filteredFirstJet_constant_eq (fun _ => 1) he]
  congr 1
  rw [← sub_eq_zero, ← map_sub]
  exact (F.filteredFirstJetMap_eq_zero_iff (fun _ => 1) _).mpr (F.adaptedAdjointConstant_sub_mem hpq hm)

theorem normalizedRelative_square_symbol_congr
    {p q : F.adaptedLieSubalgebra (fun _ : σ => 1)}
    (hpq : F.polynomialSymbolMap (fun _ => 1) p = F.polynomialSymbolMap (fun _ => 1) q)
    {e e' m m' : L} (he : e - e' ∈ F.layer 2) (hm : m - m' ∈ F.layer 2)
    (hpzero : coefficients (normalizedShiftLog s h (-e) (-m) p.val - p.val) 0 ∈ F.layer 2)
    (hqzero : coefficients (normalizedShiftLog s h (-e') (-m') q.val - q.val) 0 ∈ F.layer 2) :
    F.relativeSquareSymbolMap (fun _ => 1) (by simp)
        ⟨F.normalizedRelativeLog h e m p, F.normalizedRelativeLog_mem h e m p hpzero⟩ =
      F.relativeSquareSymbolMap (fun _ => 1) (by simp)
        ⟨F.normalizedRelativeLog h e' m' q, F.normalizedRelativeLog_mem h e' m' q hqzero⟩ := by
  apply (F.relativeSquareSymbolMap_eq_iff (fun _ => 1) (by simp) _ _).mpr
  exact (F.filteredFirstJet_normalizedRelativeLog h e m p).trans
    ((F.differentiatedRelativeLog_firstJet_eq h hpq he hm).trans
      (F.filteredFirstJet_normalizedRelativeLog h e' m' q).symm)

theorem normalized_square_symbol_congr
    {p q : F.adaptedLieSubalgebra (fun _ : σ => 1)}
    (hpq : F.polynomialSymbolMap (fun _ => 1) p = F.polynomialSymbolMap (fun _ => 1) q)
    {e e' m m' : L} (he : e - e' ∈ F.layer 2) (hm : m - m' ∈ F.layer 2)
    (hpzero : coefficients (normalizedShiftLog s h (-e) (-m) p.val - p.val) 0 ∈ F.layer 2)
    (hqzero : coefficients (normalizedShiftLog s h (-e') (-m') q.val - q.val) 0 ∈ F.layer 2)
    (r r' : F.squareFiltration.adaptedLieSubalgebra (fun _ : σ => 1))
    (hrf : F.squareFstPolynomialMap (fun _ => 1) r = F.normalizedShiftAdapted h (-e) (-m) p)
    (hrs : F.squareSndPolynomialMap (fun _ => 1) r = p)
    (hrf' : F.squareFstPolynomialMap (fun _ => 1) r' = F.normalizedShiftAdapted h (-e') (-m') q)
    (hrs' : F.squareSndPolynomialMap (fun _ => 1) r' = q) :
    F.squareFiltration.polynomialSymbolMap (fun _ => 1) r =
      F.squareFiltration.polynomialSymbolMap (fun _ => 1) r' := by
  rw [F.normalized_square_symbol_factorization h e m p hpzero r hrf hrs,
    F.normalized_square_symbol_factorization h e' m' q hqzero r' hrf' hrs']
  apply congrArg₂ (lieBCH s)
  · apply (F.relativeSquareSymbolMap_eq_iff (fun _ => 1) (by simp) _ _).mpr
    exact F.differentiatedRelativeLog_firstJet_eq h hpq he hm
  · rw [hpq]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (w : σ → ℕ)

noncomputable def reducedSquarePolynomialMap :
    F.squareFiltration.adaptedLieSubalgebra w →ₗ⁅ℚ⁆
      F.squareFiltration.quotientTop.adaptedLieSubalgebra w :=
  F.squareFiltration.filteredPolynomialMap F.squareFiltration.quotientTop
    (lieQuotientMap (F.squareFiltration.layerIdeal (s + 1)))
    (fun _ _ hx => F.squareFiltration.quotientLie_mem _ le_rfl hx) w

noncomputable def reducedSquareSymbolMap :
    F.squareFiltration.PolynomialSymbol w →ₗ⁅ℚ⁆ F.squareFiltration.quotientTop.PolynomialSymbol w :=
  F.squareFiltration.filteredPolynomialSymbolMap F.squareFiltration.quotientTop
    (lieQuotientMap (F.squareFiltration.layerIdeal (s + 1)))
    (fun _ _ hx => F.squareFiltration.quotientLie_mem _ le_rfl hx) w

@[simp] theorem reducedSquareSymbolMap_symbol (r : F.squareFiltration.adaptedLieSubalgebra w) :
    F.reducedSquareSymbolMap w (F.squareFiltration.polynomialSymbolMap w r) =
      F.squareFiltration.quotientTop.polynomialSymbolMap w (F.reducedSquarePolynomialMap w r) := rfl

theorem reducedSquareSymbolMap_lieBCH (x y : F.squareFiltration.PolynomialSymbol w) :
    F.reducedSquareSymbolMap w (lieBCH (s + 1) x y) =
      lieBCH s (F.reducedSquareSymbolMap w x) (F.reducedSquareSymbolMap w y) :=
  map_lieBCH_of_nilpotent_steps (F.reducedSquareSymbolMap w)
    (F.squareFiltration.polynomialSymbol_lowerCentralSeries_eq_bot w)
    (F.squareFiltration.quotientTop.polynomialSymbol_lowerCentralSeries_eq_bot w) x y

variable [Fintype σ] (h : σ → ℚ) (e m : L)
  (p : F.adaptedLieSubalgebra (fun _ : σ => 1))

theorem normalized_reduced_square_symbol_factorization
    (hzero : coefficients (normalizedShiftLog (s + 1) h (-e) (-m) p.val - p.val) 0 ∈ F.layer 2)
    (r : F.squareFiltration.adaptedLieSubalgebra (fun _ : σ => 1))
    (hf : F.squareFstPolynomialMap (fun _ => 1) r = F.normalizedShiftAdapted h (-e) (-m) p)
    (hs : F.squareSndPolynomialMap (fun _ => 1) r = p) :
    F.squareFiltration.quotientTop.polynomialSymbolMap (fun _ => 1)
        (F.reducedSquarePolynomialMap (fun _ => 1) r) =
      lieBCH s
        (F.reducedSquareSymbolMap (fun _ => 1)
          (F.relativeSquareSymbolMap (fun _ => 1) (by simp)
            ⟨F.differentiatedRelativeLog h e m p, F.differentiatedRelativeLog_mem h e m p hzero⟩))
        (F.reducedSquareSymbolMap (fun _ => 1)
          (F.squareDiagonalSymbolMap (fun _ => 1) (F.polynomialSymbolMap (fun _ => 1) p))) := by
  have hh := congrArg (F.reducedSquareSymbolMap (fun _ => 1))
    (F.normalized_square_symbol_factorization h e m p hzero r hf hs)
  rw [F.reducedSquareSymbolMap_symbol, F.reducedSquareSymbolMap_lieBCH] at hh
  exact hh

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SquareSymbolRelative
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (w : σ → ℕ) (hw : ∀ i, 0 < w i)

theorem relativeSquareSymbol_lie_eq_zero (p q : F.normalizedRelativeSubmodule w) :
    ⁅F.relativeSquareSymbolMap w hw p, F.relativeSquareSymbolMap w hw q⁆ = 0 := by
  have hpq : ⁅p.val, q.val⁆ ∈ F.shiftedPolynomialIdeal w 2 :=
    F.shiftedPolynomialIdeal_lie_mem w (i := 1) (j := 1) p.property.1 q.property.1
  have hpq0 : coefficients ⁅p.val, q.val⁆.val 0 ∈ F.layer 2 := by
    have hh := hpq 0
    change coefficients ⁅p.val, q.val⁆.val 0 ∈ F.layer (Finsupp.weight w 0 + 2) at hh
    rw [map_zero, Nat.zero_add] at hh
    exact hh
  let r : F.normalizedRelativeSubmodule w :=
    ⟨⁅p.val, q.val⁆, F.shiftedPolynomialIdeal_antitone w (by decide : 1 ≤ 2) hpq, hpq0⟩
  have he : ⁅F.relativeSquareLift w hw p, F.relativeSquareLift w hw q⁆ =
      F.relativeSquareLift w hw r := by
    apply F.square_polynomial_ext w
    · rw [LieHom.map_lie, F.squareFstPolynomialMap_relative, F.squareFstPolynomialMap_relative,
        F.squareFstPolynomialMap_relative]
    · rw [LieHom.map_lie, F.squareSndPolynomialMap_relative, F.squareSndPolynomialMap_relative,
        F.squareSndPolynomialMap_relative, lie_zero]
  change ⁅F.squareFiltration.polynomialSymbolMap w (F.relativeSquareLift w hw p),
    F.squareFiltration.polynomialSymbolMap w (F.relativeSquareLift w hw q)⁆ = 0
  rw [← LieHom.map_lie, he]
  exact (F.relativeSquareSymbolMap_eq_zero_iff w hw r).mpr hpq

include hw in
theorem squareSndSymbolKernel_lie_eq_zero {x y : F.squareFiltration.PolynomialSymbol w}
    (hx : F.squareSndSymbolMap w x = 0) (hy : F.squareSndSymbolMap w y = 0) : ⁅x, y⁆ = 0 := by
  have hx' : x ∈ LinearMap.range (F.relativeSquareSymbolMap w hw) := by
    rw [F.relativeSquareSymbolMap_range w hw]
    exact hx
  have hy' : y ∈ LinearMap.range (F.relativeSquareSymbolMap w hw) := by
    rw [F.relativeSquareSymbolMap_range w hw]
    exact hy
  obtain ⟨p, rfl⟩ := hx'
  obtain ⟨q, rfl⟩ := hy'
  exact F.relativeSquareSymbol_lie_eq_zero w hw p q

include hw in
theorem squareSndSymbolKernel_bch {x y : F.squareFiltration.PolynomialSymbol w}
    (hx : F.squareSndSymbolMap w x = 0) (hy : F.squareSndSymbolMap w y = 0) :
    lieBCH s x y = x + y :=
  lieBCH_eq_add_of_lie_eq_zero (F.squareFiltration.polynomialSymbol_lowerCentralSeries_eq_bot w)
    (F.squareSndSymbolKernel_lie_eq_zero w hw hx hy)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open NilpotentLieBCHGroup

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (w : σ → ℕ)

@[simp] theorem squareSndSymbolMap_symbol (r : F.squareFiltration.adaptedLieSubalgebra w) :
    F.squareSndSymbolMap w (F.squareFiltration.polynomialSymbolMap w r) =
      F.polynomialSymbolMap w (F.squareSndPolynomialMap w r) := rfl

@[simp] theorem squareSndSymbolMap_diagonal (x : F.PolynomialSymbol w) :
    F.squareSndSymbolMap w (F.squareDiagonalSymbolMap w x) = x := by
  obtain ⟨p, rfl⟩ := F.polynomialSymbolMap_surjective w x
  rw [F.squareDiagonalSymbolMap_symbol, F.squareSndSymbolMap_symbol, F.squareSndPolynomialMap_diagonal]

noncomputable def squareSndSymbolHom : F.squareFiltration.PolynomialSymbolGroup w →* F.PolynomialSymbolGroup w :=
  NilpotentLieBCHGroup.map (F.squareSndSymbolMap w)

noncomputable def squareDiagonalSymbolHom : F.PolynomialSymbolGroup w →* F.squareFiltration.PolynomialSymbolGroup w :=
  NilpotentLieBCHGroup.map (F.squareDiagonalSymbolMap w)

@[simp] theorem squareSndSymbolHom_diagonal (g : F.PolynomialSymbolGroup w) :
    F.squareSndSymbolHom w (F.squareDiagonalSymbolHom w g) = g := by
  apply NilpotentLieBCHGroup.ext
  exact F.squareSndSymbolMap_diagonal w g.coord

noncomputable def squareRelativeGroupPart (g : F.squareFiltration.PolynomialSymbolGroup w) :
    F.squareFiltration.PolynomialSymbolGroup w :=
  splitRelativePart (F.squareSndSymbolHom w) (F.squareDiagonalSymbolHom w) g

@[simp] theorem squareRelativeGroupPart_projection (g : F.squareFiltration.PolynomialSymbolGroup w) :
    F.squareSndSymbolHom w (F.squareRelativeGroupPart w g) = 1 :=
  splitRelativePart_projection _ _ (F.squareSndSymbolHom_diagonal w) g

theorem squareRelativeGroupPart_coord_kernel (g : F.squareFiltration.PolynomialSymbolGroup w) :
    F.squareSndSymbolMap w (F.squareRelativeGroupPart w g).coord = 0 :=
  congrArg NilpotentLieBCHGroup.coord (F.squareRelativeGroupPart_projection w g)

theorem squareRelativeGroupPart_factorization (g : F.squareFiltration.PolynomialSymbolGroup w) :
    F.squareRelativeGroupPart w g * F.squareDiagonalSymbolHom w (F.squareSndSymbolHom w g) = g :=
  splitRelativePart_factorization _ _ g

theorem squareRelativeGroupPart_mul (g h : F.squareFiltration.PolynomialSymbolGroup w) :
    F.squareRelativeGroupPart w (g * h) = F.squareRelativeGroupPart w g *
      (F.squareDiagonalSymbolHom w (F.squareSndSymbolHom w g) * F.squareRelativeGroupPart w h *
        (F.squareDiagonalSymbolHom w (F.squareSndSymbolHom w g))⁻¹) :=
  splitRelativePart_mul _ _ g h

variable (hw : ∀ i, 0 < w i)

include hw in
theorem squareRelativeGroupPart_mul_coord (g h : F.squareFiltration.PolynomialSymbolGroup w) :
    (F.squareRelativeGroupPart w (g * h)).coord = (F.squareRelativeGroupPart w g).coord +
      (F.squareDiagonalSymbolHom w (F.squareSndSymbolHom w g) * F.squareRelativeGroupPart w h *
        (F.squareDiagonalSymbolHom w (F.squareSndSymbolHom w g))⁻¹).coord := by
  have hk : F.squareSndSymbolHom w
      (F.squareDiagonalSymbolHom w (F.squareSndSymbolHom w g) * F.squareRelativeGroupPart w h *
        (F.squareDiagonalSymbolHom w (F.squareSndSymbolHom w g))⁻¹) = 1 := by
    simp only [map_mul, map_inv, F.squareSndSymbolHom_diagonal, F.squareRelativeGroupPart_projection,
      mul_one, mul_inv_cancel]
  rw [F.squareRelativeGroupPart_mul, coord_mul]
  exact F.squareSndSymbolKernel_bch w hw (F.squareRelativeGroupPart_coord_kernel w g)
    (congrArg NilpotentLieBCHGroup.coord hk)

include hw in
theorem squareRelative_same_diagonal_mod_kernel
    (U : LieSubalgebra ℚ (F.squareFiltration.PolynomialSymbol w))
    {g h : F.squareFiltration.PolynomialSymbolGroup w}
    (hg : g.coord ∈ U) (hh : h.coord ∈ U)
    (hproj : F.squareSndSymbolHom w g = F.squareSndSymbolHom w h) :
    (F.squareRelativeGroupPart w g).coord - (F.squareRelativeGroupPart w h).coord ∈
      U.toSubmodule ⊓ (F.squareSndSymbolMap w).ker.toSubmodule := by
  have hpair := splitRelativePart_pair_mem (F.squareSndSymbolHom w) (F.squareDiagonalSymbolHom w)
    (F.squareSndSymbolHom_diagonal w) (NilpotentLieBCHGroup.subgroup U) hg hh hproj
  have hneg : F.squareSndSymbolMap w (-(F.squareRelativeGroupPart w h).coord) = 0 := by
    rw [map_neg, F.squareRelativeGroupPart_coord_kernel, neg_zero]
  have he : (F.squareRelativeGroupPart w g * (F.squareRelativeGroupPart w h)⁻¹).coord =
      (F.squareRelativeGroupPart w g).coord - (F.squareRelativeGroupPart w h).coord := by
    rw [coord_mul, coord_inv, F.squareSndSymbolKernel_bch w hw
      (F.squareRelativeGroupPart_coord_kernel w g) hneg]
    rw [sub_eq_add_neg]
  constructor
  · have hm : (F.squareRelativeGroupPart w g * (F.squareRelativeGroupPart w h)⁻¹).coord ∈ U := hpair.1
    rwa [he] at hm
  · change F.squareSndSymbolMap w
      ((F.squareRelativeGroupPart w g).coord - (F.squareRelativeGroupPart w h).coord) = 0
    rw [map_sub, F.squareRelativeGroupPart_coord_kernel, F.squareRelativeGroupPart_coord_kernel, sub_self]

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialDerivativeInvariant
noncomputable section
namespace OAI

section

namespace Erdos3

namespace VectorPolynomial

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]

theorem directionalDerivative_mem_coefficientSubmodule (V : Submodule ℚ L)
    (h : σ → ℚ) (P : VectorPolynomial σ ℚ L)
    (hP : ∀ α, coefficients P α ∈ V) :
    ∀ α, coefficients (directionalDerivative h P) α ∈ V := by
  intro α
  rw [coefficients_directionalDerivative]
  exact V.sum_mem (fun i _ => V.smul_mem _ (V.smul_mem _ (hP _)))

end VectorPolynomial

namespace NilpotentLieBCHGroup

open VectorPolynomial

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem polynomialLogDerivative_mem_of_coefficients
    (U : LieSubalgebra ℚ L) (V : Submodule ℚ L)
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V)
    (A : PolynomialGroup σ hnil)
    (hAU : ∀ α, coefficients A.coord α ∈ U)
    (hAV : ∀ α, coefficients A.coord α ∈ V) (t h : σ → ℚ) :
    polynomialLogDerivative t h A ∈ V := by
  apply dualLogDerivative_mem_of_invariant U V hUV (polynomialFirstJetHom t h A)
  · change dualBaseLinear (dualEvalLie t h A.coord) ∈ U
    rw [dualEvalLie_base]
    exact (eval_mem_iff_coefficients U.toSubmodule A.coord).mpr hAU t
  · change dualTangentLinear (dualEvalLie t h A.coord) ∈ V
    rw [dualEvalLie_tangent]
    exact (eval_mem_iff_coefficients V _).mpr
      (directionalDerivative_mem_coefficientSubmodule V h A.coord hAV) t

omit [Fintype σ] in
theorem polynomialDerivativeSystem_remove (t h : σ → ℚ)
    (A Z C : PolynomialGroup σ hnil) (small rational extra : L)
    (hsystem : polynomialLogDerivative t h Z =
      small + dualAdjoint (polynomialValueHom t Z) rational + extra) :
    polynomialLogDerivative t h (A⁻¹ * Z * C⁻¹) =
      dualAdjoint (polynomialValueHom t A)⁻¹ (small - polynomialLogDerivative t h A) +
        dualAdjoint (polynomialValueHom t (A⁻¹ * Z * C⁻¹))
          (dualAdjoint (polynomialValueHom t C) rational - polynomialLogDerivative t h C) +
        dualAdjoint (polynomialValueHom t A)⁻¹ extra := by
  have hsource : dualLogDerivative (polynomialFirstJetHom t h Z) =
      small + dualAdjoint (dualBaseHom (polynomialFirstJetHom t h Z)) rational + extra := by
    simpa only [polynomialFirstJet_base, polynomialLogDerivative] using hsystem
  have he := dualDerivativeSystem_remove (polynomialFirstJetHom t h A)
    (polynomialFirstJetHom t h Z) (polynomialFirstJetHom t h C) small rational extra hsource
  simpa only [map_mul, map_inv, polynomialFirstJet_base, polynomialLogDerivative] using he

end NilpotentLieBCHGroup

namespace NilpotentLieFiltration

open NilpotentLieBCHGroup VectorPolynomial

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem polynomial_removal_preserves_derivative_layers
    (U : LieSubalgebra ℚ L) (V : Submodule ℚ L)
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V) (j : ℕ)
    (A C : PolynomialGroup σ F.lowerCentralSeries_eq_bot)
    (hAU : ∀ α, coefficients A.coord α ∈ U) (hCU : ∀ α, coefficients C.coord α ∈ U)
    (hAV : ∀ α, coefficients A.coord α ∈ V) (hCV : ∀ α, coefficients C.coord α ∈ V)
    (t h : σ → ℚ) (small rational : L)
    (hsmall : small ∈ V ⊔ F.layer j) (hrational : rational ∈ V ⊔ F.layer j) :
    dualAdjoint (polynomialValueHom t A)⁻¹ (small - polynomialLogDerivative t h A)
        ∈ V ⊔ F.layer j ∧
      dualAdjoint (polynomialValueHom t C) rational - polynomialLogDerivative t h C
        ∈ V ⊔ F.layer j := by
  have haU : dualBaseLinear (polynomialFirstJetHom t h A).coord ∈ U := by
    change dualBaseLinear (dualEvalLie t h A.coord) ∈ U
    rw [dualEvalLie_base]
    exact (eval_mem_iff_coefficients U.toSubmodule _).mpr hAU t
  have hcU : dualBaseLinear (polynomialFirstJetHom t h C).coord ∈ U := by
    change dualBaseLinear (dualEvalLie t h C.coord) ∈ U
    rw [dualEvalLie_base]
    exact (eval_mem_iff_coefficients U.toSubmodule _).mpr hCU t
  have haV : dualTangentLinear (polynomialFirstJetHom t h A).coord ∈ V := by
    change dualTangentLinear (dualEvalLie t h A.coord) ∈ V
    rw [dualEvalLie_tangent]
    exact (eval_mem_iff_coefficients V _).mpr
      (directionalDerivative_mem_coefficientSubmodule V h A.coord hAV) t
  have hcV : dualTangentLinear (polynomialFirstJetHom t h C).coord ∈ V := by
    change dualTangentLinear (dualEvalLie t h C.coord) ∈ V
    rw [dualEvalLie_tangent]
    exact (eval_mem_iff_coefficients V _).mpr
      (directionalDerivative_mem_coefficientSubmodule V h C.coord hCV) t
  have he := F.derivative_removal_preserves_quotient_layers U V hUV j
    (polynomialFirstJetHom t h A) (polynomialFirstJetHom t h C)
    haU hcU haV hcV small rational hsmall hrational
  simpa only [polynomialFirstJet_base, polynomialLogDerivative] using he

end NilpotentLieFiltration
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.SquareBasisGeometry
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {L ι κ : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

def squareCoordinates : F.squareLieSubalgebra ≃ₗ[ℚ] L × F.layer 2 where
  toFun x := (x.val.2, ⟨x.val.1 - x.val.2, (F.mem_squareLieSubalgebra x.val).mp x.property⟩)
  invFun x := ⟨(x.1 + x.2, x.1), (F.mem_squareLieSubalgebra _).mpr (by
    change x.1 + (x.2 : L) - x.1 ∈ F.layer 2
    rw [add_sub_cancel_left]
    exact x.2.property)⟩
  left_inv x := by apply Subtype.ext; apply Prod.ext <;> simp
  right_inv x := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext; simp
  map_add' x y := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext; dsimp; abel
  map_smul' r x := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext; exact (smul_sub r _ _).symm

noncomputable def squareBasis (b : Basis ι ℚ L) (c : Basis κ ℚ (F.layer 2)) :
    Basis (ι ⊕ κ) ℚ F.squareLieSubalgebra :=
  (b.prod c).map F.squareCoordinates.symm

@[simp] theorem squareBasis_inl (b : Basis ι ℚ L) (c : Basis κ ℚ (F.layer 2)) (i : ι) :
    (F.squareBasis b c (Sum.inl i)).val = (b i, b i) := by
  simp [squareBasis, Basis.map_apply, squareCoordinates]

@[simp] theorem squareBasis_inr (b : Basis ι ℚ L) (c : Basis κ ℚ (F.layer 2)) (i : κ) :
    (F.squareBasis b c (Sum.inr i)).val = ((c i : L), 0) := by
  simp [squareBasis, Basis.map_apply, squareCoordinates]

theorem squareBasis_repr_inl (b : Basis ι ℚ L) (c : Basis κ ℚ (F.layer 2))
    (x : F.squareLieSubalgebra) (i : ι) :
    (F.squareBasis b c).repr x (Sum.inl i) = b.repr x.val.2 i := by
  simp [squareBasis, Basis.map_repr, squareCoordinates]

theorem squareBasis_repr_inr (b : Basis ι ℚ L) (c : Basis κ ℚ (F.layer 2))
    (x : F.squareLieSubalgebra) (i : κ) :
    (F.squareBasis b c).repr x (Sum.inr i) =
      c.repr ⟨x.val.1 - x.val.2, (F.mem_squareLieSubalgebra x.val).mp x.property⟩ i := by
  simp [squareBasis, Basis.map_repr, squareCoordinates]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem mem_squareLayer_iff_second_and_difference (j : ℕ) (x : L × L) :
    x ∈ F.squareLayer j ↔ x.2 ∈ F.layer j ∧ x.1 - x.2 ∈ F.layer (j + 1) := by
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h.1, h.2⟩
    have hx := (F.layer j).add_mem (F.antitone (Nat.le_succ j) h.2) h.1
    simpa only [sub_add_cancel] using hx

noncomputable def adaptedSquareBasis (b : Basis ι ℚ L) (w : ι → ℕ)
    (h : F.layer 2 = Submodule.span ℚ (b '' {i | 2 ≤ w i})) :
    Basis (ι ⊕ {i // 2 ≤ w i}) ℚ F.squareLieSubalgebra :=
  F.squareBasis b (supportedSubmoduleBasis b (F.layer 2) {i | 2 ≤ w i} h)

@[simp] theorem adaptedSquareBasis_inl (b : Basis ι ℚ L) (w : ι → ℕ)
    (h : F.layer 2 = Submodule.span ℚ (b '' {i | 2 ≤ w i})) (i : ι) :
    (F.adaptedSquareBasis b w h (Sum.inl i)).val = (b i, b i) :=
  F.squareBasis_inl b _ i

@[simp] theorem adaptedSquareBasis_inr (b : Basis ι ℚ L) (w : ι → ℕ)
    (h : F.layer 2 = Submodule.span ℚ (b '' {i | 2 ≤ w i})) (i : {i // 2 ≤ w i}) :
    (F.adaptedSquareBasis b w h (Sum.inr i)).val = (b i, 0) := by
  simp only [adaptedSquareBasis, F.squareBasis_inr]
  apply Prod.ext
  · exact supportedSubmoduleBasis_coe b (F.layer 2) {i | 2 ≤ w i} h i
  · rfl

def squareBasisWeight (w : ι → ℕ) : (ι ⊕ {i // 2 ≤ w i}) → ℕ :=
  Sum.elim w (fun i => w i - 1)

theorem adaptedSquareBasis_layers (b : Basis ι ℚ L) (w : ι → ℕ)
    (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ w i})) (j : ℕ) :
    F.squareFiltration.layer j = Submodule.span ℚ
      (F.adaptedSquareBasis b w (hlayers 2) '' {i | j ≤ squareBasisWeight w i}) := by
  have hmem (k : ℕ) (x : L) : x ∈ F.layer k ↔ ∀ i, ¬ k ≤ w i → b.repr x i = 0 := by
    rw [hlayers k, basis_mem_span_image_iff]
    rfl
  ext x
  rw [F.mem_squareFiltration_layer, F.mem_squareLayer_iff_second_and_difference,
    basis_mem_span_image_iff, hmem, hmem]
  constructor
  · rintro ⟨hy, hz⟩ i hi
    cases i with
    | inl i =>
      change (F.squareBasis b _).repr x (Sum.inl i) = 0
      rw [F.squareBasis_repr_inl]
      exact hy i hi
    | inr i =>
      change (F.squareBasis b _).repr x (Sum.inr i) = 0
      rw [F.squareBasis_repr_inr, supportedSubmoduleBasis_repr]
      exact hz i (by change ¬ j ≤ w i - 1 at hi; have := i.property; omega)
  · intro hx
    constructor
    · intro i hi
      have hh := hx (Sum.inl i) hi
      change (F.squareBasis b _).repr x (Sum.inl i) = 0 at hh
      simpa only [F.squareBasis_repr_inl] using hh
    · intro i hi
      by_cases h2 : 2 ≤ w i
      · have hsmall : ¬ j ≤ squareBasisWeight w (Sum.inr (⟨i, h2⟩ : {i // 2 ≤ w i})) := by
          change ¬ j ≤ w i - 1
          omega
        have hh := hx (Sum.inr ⟨i, h2⟩) hsmall
        change (F.squareBasis b _).repr x
          (Sum.inr (⟨i, h2⟩ : {i // 2 ≤ w i})) = 0 at hh
        rw [F.squareBasis_repr_inr] at hh
        exact (supportedSubmoduleBasis_repr b (F.layer 2) {i | 2 ≤ w i}
          (hlayers 2) _ (⟨i, h2⟩ : {i // 2 ≤ w i})).symm.trans hh
      · exact (hmem 2 (x.val.1 - x.val.2)).mp
          ((F.mem_squareLieSubalgebra x.val).mp x.property) i h2

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

abbrev QuotientTopBasisIndex (s : ℕ) (ω : ι → ℕ) := {i : ι // ¬ s + 1 ≤ ω i}

variable (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))

noncomputable def quotientTopBasis :
    Basis (QuotientTopBasisIndex s ω) ℚ (L ⧸ F.layerIdeal (s + 1)) :=
  supportedQuotientBasis e (F.layerIdeal (s + 1)).toSubmodule {i | s + 1 ≤ ω i} (hF (s + 1))

@[simp] theorem quotientTopBasis_apply (i : QuotientTopBasisIndex s ω) :
    F.quotientTopBasis e ω hF i = lieQuotientMap (F.layerIdeal (s + 1)) (e i.val) :=
  supportedQuotientBasis_apply e (F.layerIdeal (s + 1)).toSubmodule {i | s + 1 ≤ ω i} (hF (s + 1)) i

theorem quotientTopBasis_repr_mk (x : L) (i : QuotientTopBasisIndex s ω) :
    (F.quotientTopBasis e ω hF).repr (lieQuotientMap (F.layerIdeal (s + 1)) x) i = e.repr x i.val :=
  supportedQuotientBasis_repr_mk e (F.layerIdeal (s + 1)).toSubmodule {i | s + 1 ≤ ω i} (hF (s + 1)) x i

theorem quotientTopBasis_layers (j : ℕ) :
    F.quotientTop.layer j = Submodule.span ℚ
      (F.quotientTopBasis e ω hF '' {i | j ≤ ω i.val}) :=
  F.supportedQuotientBasis_layers e ω hF (F.layerIdeal (s + 1)) le_rfl
    {i | s + 1 ≤ ω i} (hF (s + 1)) j

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1))

noncomputable def reducedSquareSnd :
    (F.squareLieSubalgebra ⧸ F.squareFiltration.layerIdeal (s + 1)) →ₗ⁅ℚ⁆
      (L ⧸ F.layerIdeal (s + 1)) :=
  lieQuotientDescend (F.squareFiltration.layerIdeal (s + 1))
    ((lieQuotientMap (F.layerIdeal (s + 1))).comp F.squareSnd) (by
      intro x hx
      exact (lieQuotientMap_eq_zero _ _).mpr hx.2.1)

noncomputable def reducedSquareDiagonal :
    (L ⧸ F.layerIdeal (s + 1)) →ₗ⁅ℚ⁆
      (F.squareLieSubalgebra ⧸ F.squareFiltration.layerIdeal (s + 1)) :=
  lieQuotientDescend (F.layerIdeal (s + 1))
    ((lieQuotientMap (F.squareFiltration.layerIdeal (s + 1))).comp F.squareDiagonalLie) (by
      intro x hx
      apply (lieQuotientMap_eq_zero _ _).mpr
      exact ⟨hx, hx, by change x - x ∈ F.layer (s + 1 + 1); simp⟩)

@[simp] theorem reducedSquareSnd_mk (x : F.squareLieSubalgebra) :
    F.reducedSquareSnd (lieQuotientMap (F.squareFiltration.layerIdeal (s + 1)) x) =
      lieQuotientMap (F.layerIdeal (s + 1)) (F.squareSnd x) := rfl

@[simp] theorem reducedSquareDiagonal_mk (x : L) :
    F.reducedSquareDiagonal (lieQuotientMap (F.layerIdeal (s + 1)) x) =
      lieQuotientMap (F.squareFiltration.layerIdeal (s + 1)) (F.squareDiagonalLie x) := rfl

@[simp] theorem reducedSquareSnd_diagonal (x : L ⧸ F.layerIdeal (s + 1)) :
    F.reducedSquareSnd (F.reducedSquareDiagonal x) = x := by
  obtain ⟨a, rfl⟩ := lieQuotientMap_surjective (F.layerIdeal (s + 1)) x
  rfl

theorem reducedSquareSnd_mem (j : ℕ)
    (x : F.squareLieSubalgebra ⧸ F.squareFiltration.layerIdeal (s + 1))
    (hx : x ∈ F.squareFiltration.quotientTop.layer j) :
    F.reducedSquareSnd x ∈ F.quotientTop.layer j := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact F.quotientLie_mem _ le_rfl ha.2.1

theorem reducedSquareDiagonal_mem (j : ℕ) (x : L ⧸ F.layerIdeal (s + 1))
    (hx : x ∈ F.quotientTop.layer j) :
    F.reducedSquareDiagonal x ∈ F.squareFiltration.quotientTop.layer j := by
  obtain ⟨a, ha, rfl⟩ := hx
  apply F.squareFiltration.quotientLie_mem _ le_rfl
  exact ⟨ha, ha, by change a - a ∈ F.layer (j + 1); simp⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module NilpotentLieBCHGroup

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

def squarePairMap : F.squareLieSubalgebra →ₗ⁅ℚ⁆ (Bool → L) :=
  liePiMap (fun i : Bool => cond i F.squareFst F.squareSnd)

@[simp] theorem squarePairMap_false (x : F.squareLieSubalgebra) : F.squarePairMap x false = x.val.2 := rfl
@[simp] theorem squarePairMap_true (x : F.squareLieSubalgebra) : F.squarePairMap x true = x.val.1 := rfl

theorem squarePairMap_injective : Function.Injective F.squarePairMap := by
  intro x y h
  apply Subtype.ext
  exact Prod.ext (congrFun h true) (congrFun h false)

theorem squareLattice_eq_pair_comap (Γ : Subgroup F.Group) :
    F.squareLattice Γ =
      (piBCHSubgroup (fun _ : Bool => F) (fun _ => Γ)).comap
        (map (hnil := F.squareFiltration.lowerCentralSeries_eq_bot)
          (hM := (pi (fun _ : Bool => F)).lowerCentralSeries_eq_bot) F.squarePairMap) := by
  ext g
  rw [F.mem_squareLattice, Subgroup.mem_comap, mem_piBCHSubgroup]
  constructor
  · intro h i
    cases i
    · exact h.2
    · exact h.1
  · intro h
    exact ⟨h true, h false⟩

variable [Fintype ι]

theorem card_squareBasis_index_le (w : ι → ℕ) :
    Fintype.card (ι ⊕ {i // 2 ≤ w i}) ≤ 2 * Fintype.card ι := by
  rw [Fintype.card_sum]
  have h := Fintype.card_subtype_le (fun i => 2 ≤ w i)
  omega

omit [Fintype ι] in

theorem adaptedSquareBasis_pairMap_height (b : Basis ι ℚ L) (w : ι → ℕ)
    (h : F.layer 2 = Submodule.span ℚ (b '' {i | 2 ≤ w i}))
    (k : Σ _ : Bool, ι) (j : ι ⊕ {i // 2 ≤ w i}) :
    RationalHeightLE ((Pi.basis (fun _ : Bool => b)).repr
      (F.squarePairMap (F.adaptedSquareBasis b w h j)) k) 1 := by
  rcases k with ⟨flag, i⟩
  rw [Pi.basis_repr]
  cases j with
  | inl j =>
    cases flag <;>
      simpa only [squarePairMap_false, squarePairMap_true, adaptedSquareBasis_inl] using
        basis_repr_height_one b j i
  | inr j =>
    cases flag
    · simp only [squarePairMap_false, adaptedSquareBasis_inr, map_zero, Finsupp.zero_apply]
      exact rationalHeightLE_zero le_rfl
    · simpa only [squarePairMap_true, adaptedSquareBasis_inr] using basis_repr_height_one b j i

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (w : σ → ℕ)

noncomputable def reducedSquareSndPolynomialMap :
    F.squareFiltration.quotientTop.adaptedLieSubalgebra w →ₗ⁅ℚ⁆
      F.quotientTop.adaptedLieSubalgebra w :=
  F.squareFiltration.quotientTop.filteredPolynomialMap F.quotientTop
    F.reducedSquareSnd F.reducedSquareSnd_mem w

noncomputable def reducedSquareDiagonalPolynomialMap :
    F.quotientTop.adaptedLieSubalgebra w →ₗ⁅ℚ⁆
      F.squareFiltration.quotientTop.adaptedLieSubalgebra w :=
  F.quotientTop.filteredPolynomialMap F.squareFiltration.quotientTop
    F.reducedSquareDiagonal F.reducedSquareDiagonal_mem w

noncomputable def reducedSquareSndSymbolMap :
    F.squareFiltration.quotientTop.PolynomialSymbol w →ₗ⁅ℚ⁆ F.quotientTop.PolynomialSymbol w :=
  F.squareFiltration.quotientTop.filteredPolynomialSymbolMap F.quotientTop
    F.reducedSquareSnd F.reducedSquareSnd_mem w

noncomputable def reducedSquareDiagonalSymbolMap :
    F.quotientTop.PolynomialSymbol w →ₗ⁅ℚ⁆ F.squareFiltration.quotientTop.PolynomialSymbol w :=
  F.quotientTop.filteredPolynomialSymbolMap F.squareFiltration.quotientTop
    F.reducedSquareDiagonal F.reducedSquareDiagonal_mem w

@[simp] theorem reducedSquareSndSymbolMap_symbol
    (r : F.squareFiltration.quotientTop.adaptedLieSubalgebra w) :
    F.reducedSquareSndSymbolMap w (F.squareFiltration.quotientTop.polynomialSymbolMap w r) =
      F.quotientTop.polynomialSymbolMap w (F.reducedSquareSndPolynomialMap w r) := rfl

@[simp] theorem reducedSquareDiagonalSymbolMap_symbol (p : F.quotientTop.adaptedLieSubalgebra w) :
    F.reducedSquareDiagonalSymbolMap w (F.quotientTop.polynomialSymbolMap w p) =
      F.squareFiltration.quotientTop.polynomialSymbolMap w (F.reducedSquareDiagonalPolynomialMap w p) := rfl

@[simp] theorem reducedSquareSndPolynomialMap_diagonal (p : F.quotientTop.adaptedLieSubalgebra w) :
    F.reducedSquareSndPolynomialMap w (F.reducedSquareDiagonalPolynomialMap w p) = p := by
  apply Subtype.ext
  apply coefficients.injective
  apply Finsupp.ext
  intro α
  simp only [reducedSquareSndPolynomialMap, reducedSquareDiagonalPolynomialMap,
    filteredPolynomialMap_coefficient, F.reducedSquareSnd_diagonal]

@[simp] theorem reducedSquareSndSymbolMap_diagonal (x : F.quotientTop.PolynomialSymbol w) :
    F.reducedSquareSndSymbolMap w (F.reducedSquareDiagonalSymbolMap w x) = x := by
  obtain ⟨p, rfl⟩ := F.quotientTop.polynomialSymbolMap_surjective w x
  rw [F.reducedSquareDiagonalSymbolMap_symbol, F.reducedSquareSndSymbolMap_symbol,
    F.reducedSquareSndPolynomialMap_diagonal]

theorem reducedSquareSndPolynomialMap_quotient (p : F.squareFiltration.adaptedLieSubalgebra w) :
    F.reducedSquareSndPolynomialMap w (F.reducedSquarePolynomialMap w p) =
      F.quotientTopPolynomialMap w (F.squareSndPolynomialMap w p) := by
  apply Subtype.ext
  apply coefficients.injective
  apply Finsupp.ext
  intro α
  change coefficients (VectorPolynomial.map F.reducedSquareSnd.toLinearMap
      (VectorPolynomial.map (lieQuotientMap (F.squareFiltration.layerIdeal (s + 1))).toLinearMap p.val)) α =
    coefficients (VectorPolynomial.map (lieQuotientMap (F.layerIdeal (s + 1))).toLinearMap
      (VectorPolynomial.map F.squareSnd.toLinearMap p.val)) α
  simp only [coefficients_map]
  rfl

theorem reducedSquareDiagonalPolynomialMap_quotient (p : F.adaptedLieSubalgebra w) :
    F.reducedSquareDiagonalPolynomialMap w (F.quotientTopPolynomialMap w p) =
      F.reducedSquarePolynomialMap w (F.squareDiagonalPolynomialMap w p) := by
  apply Subtype.ext
  apply coefficients.injective
  apply Finsupp.ext
  intro α
  change coefficients (VectorPolynomial.map F.reducedSquareDiagonal.toLinearMap
      (VectorPolynomial.map (lieQuotientMap (F.layerIdeal (s + 1))).toLinearMap p.val)) α =
    coefficients (VectorPolynomial.map (lieQuotientMap (F.squareFiltration.layerIdeal (s + 1))).toLinearMap
      (VectorPolynomial.map F.squareDiagonalLie.toLinearMap p.val)) α
  simp only [coefficients_map]
  rfl

theorem reducedSquareSndSymbolMap_quotient (x : F.squareFiltration.PolynomialSymbol w) :
    F.reducedSquareSndSymbolMap w (F.reducedSquareSymbolMap w x) =
      F.quotientTopSymbolMap w (F.squareSndSymbolMap w x) := by
  obtain ⟨p, rfl⟩ := F.squareFiltration.polynomialSymbolMap_surjective w x
  rw [F.reducedSquareSymbolMap_symbol, F.reducedSquareSndSymbolMap_symbol,
    F.squareSndSymbolMap_symbol, F.quotientTopSymbolMap_symbol,
    F.reducedSquareSndPolynomialMap_quotient]

theorem reducedSquareDiagonalSymbolMap_quotient (x : F.PolynomialSymbol w) :
    F.reducedSquareDiagonalSymbolMap w (F.quotientTopSymbolMap w x) =
      F.reducedSquareSymbolMap w (F.squareDiagonalSymbolMap w x) := by
  obtain ⟨p, rfl⟩ := F.polynomialSymbolMap_surjective w x
  rw [F.quotientTopSymbolMap_symbol, F.reducedSquareDiagonalSymbolMap_symbol,
    F.squareDiagonalSymbolMap_symbol, F.reducedSquareSymbolMap_symbol,
    F.reducedSquareDiagonalPolynomialMap_quotient]

theorem reducedSquareSymbolMap_surjective : Function.Surjective (F.reducedSquareSymbolMap w) :=
  F.squareFiltration.quotientTopSymbolMap_surjective w

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

abbrev ReducedSquareBasisIndex (s : ℕ) (ω : ι → ℕ) :=
  QuotientTopBasisIndex s (squareBasisWeight ω)

variable (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))

noncomputable def reducedSquareBasis :
    Basis (ReducedSquareBasisIndex s ω) ℚ
      (F.squareLieSubalgebra ⧸ F.squareFiltration.layerIdeal (s + 1)) :=
  F.squareFiltration.quotientTopBasis (F.adaptedSquareBasis e ω (hF 2))
    (squareBasisWeight ω) (F.adaptedSquareBasis_layers e ω hF)

theorem reducedSquareBasis_layers (j : ℕ) :
    F.squareFiltration.quotientTop.layer j = Submodule.span ℚ
      (F.reducedSquareBasis e ω hF '' {i | j ≤ squareBasisWeight ω i.val}) :=
  F.squareFiltration.quotientTopBasis_layers (F.adaptedSquareBasis e ω (hF 2))
    (squareBasisWeight ω) (F.adaptedSquareBasis_layers e ω hF) j

theorem reducedSquareSnd_basis_height
    (a : ReducedSquareBasisIndex s ω) (b : QuotientTopBasisIndex s ω) :
    RationalHeightLE ((F.quotientTopBasis e ω hF).repr
      (F.reducedSquareSnd (F.reducedSquareBasis e ω hF a)) b) 1 := by
  dsimp only [reducedSquareBasis]
  rw [F.squareFiltration.quotientTopBasis_apply, F.reducedSquareSnd_mk, F.quotientTopBasis_repr_mk]
  rcases a with ⟨a, ha⟩
  cases a with
  | inl i =>
    change RationalHeightLE (e.repr ((F.adaptedSquareBasis e ω (hF 2) (Sum.inl i)).val.2) b.val) 1
    rw [F.adaptedSquareBasis_inl]
    exact basis_repr_height_one e i b.val
  | inr i =>
    change RationalHeightLE (e.repr ((F.adaptedSquareBasis e ω (hF 2) (Sum.inr i)).val.2) b.val) 1
    rw [F.adaptedSquareBasis_inr, map_zero, Finsupp.zero_apply]
    exact rationalHeightLE_zero le_rfl

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

abbrev QuotientTopSymbolIndex (s : ℕ) (w : σ → ℕ) (ω : ι → ℕ) :=
  SymbolBasisIndex w (fun i : QuotientTopBasisIndex s ω => ω i.val)

abbrev ReducedSquareSymbolIndex (s : ℕ) (w : σ → ℕ) (ω : ι → ℕ) :=
  SymbolBasisIndex w (fun i : ReducedSquareBasisIndex s ω => squareBasisWeight ω i.val)

variable (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i})) (w : σ → ℕ)

noncomputable def quotientTopSymbolBasis :
    Basis (QuotientTopSymbolIndex s w ω) ℚ (F.quotientTop.PolynomialSymbol w) :=
  F.quotientTop.polynomialSymbolBasis (F.quotientTopBasis e ω hF)
    (fun i => ω i.val) (F.quotientTopBasis_layers e ω hF) w

noncomputable def reducedSquareSymbolBasis :
    Basis (ReducedSquareSymbolIndex s w ω) ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w) :=
  F.squareFiltration.quotientTop.polynomialSymbolBasis (F.reducedSquareBasis e ω hF)
    (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers e ω hF) w

theorem reducedSquareSndSymbolMap_basis_height
    (a : ReducedSquareSymbolIndex s w ω) (b : QuotientTopSymbolIndex s w ω) :
    RationalHeightLE ((F.quotientTopSymbolBasis e ω hF w).repr
      (F.reducedSquareSndSymbolMap w (F.reducedSquareSymbolBasis e ω hF w a)) b) 1 :=
  filteredPolynomialSymbolMap_basis_height F.squareFiltration.quotientTop F.quotientTop
    (F.reducedSquareBasis e ω hF) (fun i => squareBasisWeight ω i.val)
    (F.reducedSquareBasis_layers e ω hF)
    (F.quotientTopBasis e ω hF) (fun i => ω i.val) (F.quotientTopBasis_layers e ω hF)
    F.reducedSquareSnd F.reducedSquareSnd_mem w le_rfl
    (fun i j => F.reducedSquareSnd_basis_height e ω hF j i) a b

theorem reducedSquareSndSymbolMap_monomial_blocks
    (a : ReducedSquareSymbolIndex s w ω) (b : QuotientTopSymbolIndex s w ω)
    (hab : b.val.1 ≠ a.val.1) :
    (F.quotientTopSymbolBasis e ω hF w).repr
      (F.reducedSquareSndSymbolMap w (F.reducedSquareSymbolBasis e ω hF w a)) b = 0 :=
  filteredPolynomialSymbolMap_monomial_blocks F.squareFiltration.quotientTop F.quotientTop
    (F.reducedSquareBasis e ω hF) (fun i => squareBasisWeight ω i.val)
    (F.reducedSquareBasis_layers e ω hF)
    (F.quotientTopBasis e ω hF) (fun i => ω i.val) (F.quotientTopBasis_layers e ω hF)
    F.reducedSquareSnd F.reducedSquareSnd_mem w a b hab

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem adaptedSquareBasis_structure_bound (b : Basis ι ℚ L) (w : ι → ℕ)
    (h : F.layer 2 = Submodule.span ℚ (b '' {i | 2 ≤ w i}))
    {H : ℕ} (hH : 1 ≤ H)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants b i j k) H)
    {p : ℝ} (hp : 0 ≤ p) (hd : 2 * (Fintype.card ι : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (i j k : ι ⊕ {i // 2 ≤ w i}) :
    rationalLogHeight (lieStructureConstants (F.adaptedSquareBasis b w h) i j k) ≤
      (p + 2) ^ 11 := by
  classical
  have hB (i j) : RationalHeightLE
      (LinearMap.toMatrix (F.adaptedSquareBasis b w h) (Pi.basis (fun _ : Bool => b))
        F.squarePairMap.toLinearMap i j) H := by
    rw [LinearMap.toMatrix_apply]
    exact (F.adaptedSquareBasis_pairMap_height b w h i j).mono hH
  obtain ⟨_, _, _, hbr⟩ := exists_bounded_lie_embedding_retraction
    (F.adaptedSquareBasis b w h) (Pi.basis (fun _ : Bool => b))
    F.squarePairMap F.squarePairMap_injective hH
    (lie_pi_structure_height (fun _ : Bool => b) hH (fun _ => hc))
    hB
  apply rationalLogHeight_le_of_height (hbr i j k)
  apply rationalLieStructureHeight_inverse_budget _ _ _ hp
  · simpa only [Fintype.card_sigma, Finset.sum_const, Finset.card_univ,
      Fintype.card_bool, smul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] using hd
  · exact (Nat.cast_le.mpr (card_squareBasis_index_le w)).trans (by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hd)
  · exact hHp

theorem exists_adaptedSquareBasis_grid (b : Basis ι ℚ L) (w : ι → ℕ)
    (h : F.layer 2 = Submodule.span ℚ (b '' {i | 2 ≤ w i}))
    (Γ : Subgroup F.Group) {l : ℕ} (hl : 0 < l)
    (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates b Γ)
    (hout : bchSubgroupCoordinates b Γ ⊆ denominatorGrid l)
    {p : ℝ} (hp : 0 ≤ p) (hd : 2 * (Fintype.card ι : ℝ) ≤ p)
    (hlp : (l : ℝ) ≤ Real.exp p) :
    ∃ N : ℕ, 0 < N ∧ (N : ℝ) ≤ Real.exp ((p + 2) ^ 9) ∧
      scaledIntegerGrid N ⊆ bchSubgroupCoordinates
        (F.adaptedSquareBasis b w h) (F.squareLattice Γ) ∧
      bchSubgroupCoordinates (F.adaptedSquareBasis b w h) (F.squareLattice Γ) ⊆
        denominatorGrid N := by
  classical
  have hB (i j) : RationalHeightLE
      (LinearMap.toMatrix (F.adaptedSquareBasis b w h) (Pi.basis (fun _ : Bool => b))
        F.squarePairMap.toLinearMap i j) 1 := by
    rw [LinearMap.toMatrix_apply]
    exact F.adaptedSquareBasis_pairMap_height b w h i j
  rw [F.squareLattice_eq_pair_comap]
  apply exists_bchSubgroup_comap_grid_exp_bound
    (F.adaptedSquareBasis b w h) (Pi.basis (fun _ : Bool => b))
    F.squarePairMap F.squarePairMap_injective _ (H := 1) le_rfl hl
    hB
    (piBCHSubgroup_inner_grid (fun _ : Bool => F) (fun _ => b) (fun _ => Γ) l
      (fun _ => hin))
    (piBCHSubgroup_outer_grid (fun _ : Bool => F) (fun _ => b) (fun _ => Γ) l
      (fun _ => hout)) hp
  · simpa only [Fintype.card_sigma, Finset.sum_const, Finset.card_univ,
      Fintype.card_bool, smul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] using hd
  · exact (Nat.cast_le.mpr (card_squareBasis_index_le w)).trans (by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hd)
  · simpa only [Nat.cast_one] using Real.one_le_exp hp
  · exact hlp

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CurrentLayerPreservation
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open NilpotentLieBCHGroup

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem lie_mem_invariant_sup_layer_of_degree
    (U : LieSubalgebra ℚ L) (V : Submodule ℚ L)
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V) {i j : ℕ}
    {u v : L} (hu : u ∈ U) (hui : u ∈ F.layer i) (hv : v ∈ V ⊔ F.layer j) :
    ⁅u, v⁆ ∈ V ⊔ F.layer (i + j) := by
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
  rw [lie_add]
  exact (V ⊔ F.layer (i + j)).add_mem
    (Submodule.mem_sup_left (hUV _ hu _ hx))
    (Submodule.mem_sup_right (F.lie_mem hui hy))

theorem correction_adjoint_sub_current_bracket_mem (hs : 2 ≤ s)
    (U : LieSubalgebra ℚ L) (V : Submodule ℚ L)
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V) {j : ℕ} (hj : 2 ≤ j)
    (a : F.Group) (haU : a.coord ∈ U) (ha : a.coord ∈ F.layer (j - 1))
    (x k : L) (hx : x - k ∈ V ⊔ F.layer 2) :
    dualAdjoint a x - (x + ⁅a.coord, k⁆) ∈ V ⊔ F.layer (j + 1) := by
  have hx1 : x ∈ F.layer 1 := by rw [F.one_eq_top]; trivial
  have hrem := F.dualAdjoint_sub_first_bracket_mem_layer hs a ha x hx1
  have hrem' : dualAdjoint a x - (x + ⁅a.coord, x⁆) ∈ F.layer (j + 1) :=
    F.antitone (by omega) hrem
  have hbr : ⁅a.coord, x - k⁆ ∈ V ⊔ F.layer (j + 1) := by
    have h := F.lie_mem_invariant_sup_layer_of_degree U V hUV haU ha hx
    have he : j - 1 + 2 = j + 1 := by omega
    simpa only [he] using h
  have h := (V ⊔ F.layer (j + 1)).add_mem (Submodule.mem_sup_right hrem') hbr
  rw [lie_sub] at h
  convert h using 1; abel

theorem correction_inverse_adjoint_sub_current_bracket_mem (hs : 2 ≤ s)
    (U : LieSubalgebra ℚ L) (V : Submodule ℚ L)
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V) {j : ℕ} (hj : 2 ≤ j)
    (a : F.Group) (haU : a.coord ∈ U) (ha : a.coord ∈ F.layer (j - 1))
    (x k : L) (hx : x - k ∈ V ⊔ F.layer 2) :
    dualAdjoint a⁻¹ x - (x - ⁅a.coord, k⁆) ∈ V ⊔ F.layer (j + 1) := by
  have h := F.correction_adjoint_sub_current_bracket_mem hs U V hUV hj a⁻¹
    (U.neg_mem haU) ((F.layer (j - 1)).neg_mem ha) x k hx
  simpa only [coord_inv, neg_lie, ← sub_eq_add_neg] using h

theorem correction_removal_coord_sub_mem_layer {j : ℕ}
    (a g c : F.Group) (ha : a.coord ∈ F.layer (j - 1))
    (hc : c.coord ∈ F.layer (j - 1)) (hj : 1 ≤ j) :
    (a⁻¹ * g * c⁻¹).coord - (g.coord - a.coord - c.coord) ∈ F.layer j := by
  have hg1 : g.coord ∈ F.layer 1 := by rw [F.one_eq_top]; trivial
  have hag1 : (a⁻¹ * g).coord ∈ F.layer 1 := by rw [F.one_eq_top]; trivial
  have ha' : -a.coord ∈ F.layer (j - 1) := (F.layer (j - 1)).neg_mem ha
  have hc' : -c.coord ∈ F.layer (j - 1) := (F.layer (j - 1)).neg_mem hc
  have hleft : ⁅-a.coord, g.coord⁆ ∈ F.layer j := by
    simpa only [Nat.sub_add_cancel hj] using F.lie_mem ha' hg1
  have hright : ⁅(a⁻¹ * g).coord, -c.coord⁆ ∈ F.layer j := by
    have he : 1 + (j - 1) = j := by omega
    simpa only [he] using F.lie_mem hag1 hc'
  have h1 := lieBCH_sub_add_mem F.lowerCentralSeries_eq_bot (F.layerIdeal j)
    (-a.coord) g.coord hleft
  have h2 := lieBCH_sub_add_mem F.lowerCentralSeries_eq_bot (F.layerIdeal j)
    (a⁻¹ * g).coord (-c.coord) hright
  change (a⁻¹ * g).coord - (-a.coord + g.coord) ∈ F.layer j at h1
  change (a⁻¹ * g * c⁻¹).coord - ((a⁻¹ * g).coord + -c.coord) ∈ F.layer j at h2
  convert (F.layer j).add_mem h2 h1 using 1; abel

theorem correction_removal_preserves_lower_layers {j : ℕ}
    (a g c : F.Group) (ha : a.coord ∈ F.layer (j - 1))
    (hc : c.coord ∈ F.layer (j - 1)) (hj : 1 ≤ j) :
    (a⁻¹ * g * c⁻¹).coord - g.coord ∈ F.layer (j - 1) := by
  have h := F.antitone (by omega : j - 1 ≤ j)
    (F.correction_removal_coord_sub_mem_layer a g c ha hc hj)
  have hneg := (F.layer (j - 1)).neg_mem ((F.layer (j - 1)).add_mem ha hc)
  convert (F.layer (j - 1)).add_mem h hneg using 1; abel

theorem correction_removal_preserves_mod_invariant {j : ℕ}
    (V : Submodule ℚ L) (a g c : F.Group) (ha : a.coord ∈ F.layer (j - 1))
    (hc : c.coord ∈ F.layer (j - 1)) (hj : 1 ≤ j)
    (haV : a.coord ∈ V) (hcV : c.coord ∈ V) :
    (a⁻¹ * g * c⁻¹).coord - g.coord ∈ V ⊔ F.layer j := by
  have h := F.correction_removal_coord_sub_mem_layer a g c ha hc hj
  have hneg := V.neg_mem (V.add_mem haV hcV)
  have he := (V ⊔ F.layer j).add_mem (Submodule.mem_sup_right h) (Submodule.mem_sup_left hneg)
  convert he using 1; abel

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open NilpotentLieBCHGroup

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem removal_adjoint_relation (a g c : F.Group) (x y : L)
    (hxy : x = dualAdjoint g y) :
    dualAdjoint a⁻¹ x = dualAdjoint (a⁻¹ * g * c⁻¹) (dualAdjoint c y) := by
  rw [dualAdjoint_mul, dualAdjoint_mul, dualAdjoint_inv_cancel, hxy]

theorem current_layer_normalization {κ : Type*} (hs : 2 ≤ s)
    (U : LieSubalgebra ℚ L) (V : Submodule ℚ L)
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V) {j : ℕ} (hj : 2 ≤ j)
    (g a c : F.Group) (hg : g.coord ∈ U) (haU : a.coord ∈ U) (hcU : c.coord ∈ U)
    (ha : a.coord ∈ F.layer (j - 1)) (hc : c.coord ∈ F.layer (j - 1))
    (S R k : κ → L) (p : L) (hp : p ∈ F.layer (j - 1))
    (hSR : ∀ b, S b = dualAdjoint g (R b))
    (hR : ∀ b, R b - k b ∈ V ⊔ F.layer j)
    (hlower : ∀ b, ⁅g.coord - p, k b⁆ ∈ V ⊔ F.layer (j + 1))
    (hleft : ∀ b, S b - k b - ⁅a.coord, k b⁆ ∈ V ⊔ F.layer (j + 1))
    (hright : ∀ b, R b - k b + ⁅c.coord, k b⁆ ∈ V ⊔ F.layer (j + 1)) :
    let g' := a⁻¹ * g * c⁻¹
    let S' := fun b => dualAdjoint a⁻¹ (S b)
    let R' := fun b => dualAdjoint c (R b)
    let p' := p - a.coord - c.coord
    a * g' * c = g ∧ g'.coord ∈ U ∧ p' ∈ F.layer (j - 1) ∧
      g'.coord - (g.coord - a.coord - c.coord) ∈ F.layer j ∧
      (∀ b, S' b = dualAdjoint g' (R' b)) ∧
      ∀ b, S' b - k b ∈ V ⊔ F.layer (j + 1) ∧
        R' b - k b ∈ V ⊔ F.layer (j + 1) ∧
        ⁅p', k b⁆ ∈ V ⊔ F.layer (j + 1) := by
  intro g' S' R' p'
  have hj1 : 1 ≤ j := by omega
  have hdown : V ⊔ F.layer j ≤ V ⊔ F.layer 2 :=
    sup_le le_sup_left ((F.antitone hj).trans le_sup_right)
  have hR2 (b : κ) : R b - k b ∈ V ⊔ F.layer 2 := hdown (hR b)
  have hS2 (b : κ) : S b - k b ∈ V ⊔ F.layer 2 := by
    have hx : R b ∈ F.layer 1 := by rw [F.one_eq_top]; trivial
    have h := F.dualAdjoint_sub_mem_next_layer 1 g (R b) hx
    rw [hSR b]
    convert (V ⊔ F.layer 2).add_mem (Submodule.mem_sup_right h) (hR2 b) using 1
    abel
  refine ⟨?_, ?_, (F.layer (j - 1)).sub_mem ((F.layer (j - 1)).sub_mem hp ha) hc,
    F.correction_removal_coord_sub_mem_layer a g c ha hc hj1,
    fun b => F.removal_adjoint_relation a g c (S b) (R b) (hSR b), ?_⟩
  · dsimp [g']
    group
  · exact lieBCH_mem U s (lieBCH_mem U s (U.neg_mem haU) hg) (U.neg_mem hcU)
  · intro b
    have hSa := F.correction_inverse_adjoint_sub_current_bracket_mem hs U V hUV hj
      a haU ha (S b) (k b) (hS2 b)
    have hRc := F.correction_adjoint_sub_current_bracket_mem hs U V hUV hj
      c hcU hc (R b) (k b) (hR2 b)
    have hk1 : k b ∈ F.layer 1 := by rw [F.one_eq_top]; trivial
    have hbr := F.adjoint_current_layer_relation U V hUV hs hj1 g hg (R b) (k b)
      p hp hk1 (hR b) (hlower b)
    rw [← hSR b] at hbr
    refine ⟨?_, ?_, ?_⟩
    · convert (V ⊔ F.layer (j + 1)).add_mem hSa (hleft b) using 1; dsimp [S']; abel
    · convert (V ⊔ F.layer (j + 1)).add_mem hRc (hright b) using 1; dsimp [R']; abel
    · have h := (V ⊔ F.layer (j + 1)).sub_mem
        ((V ⊔ F.layer (j + 1)).add_mem hbr (hleft b)) (hright b)
      dsimp [p']
      rw [sub_lie, sub_lie]
      convert h using 1; abel

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open NilpotentLieBCHGroup

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem logDerivative_current_layer_of_lower_brackets (hs : 1 ≤ s)
    (U : LieSubalgebra ℚ L) (V : Submodule ℚ L)
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V) (j : ℕ)
    (z : DualGroup F.lowerCentralSeries_eq_bot) (hz : dualBaseLinear z.coord ∈ U)
    (k : L) (ht : dualTangentLinear z.coord - k ∈ V ⊔ F.layer j)
    (hk : ⁅dualBaseLinear z.coord, k⁆ ∈ V ⊔ F.layer (j + 1)) :
    dualLogDerivative z - dualTangentLinear z.coord ∈ V ⊔ F.layer (j + 1) := by
  apply F.logDerivative_current_layer_relation hs U V hUV j z hz
  have h := (V ⊔ F.layer (j + 1)).add_mem
    (F.lie_mem_invariant_sup_next_layer U V hUV j hz ht) hk
  simpa only [lie_sub, sub_add_cancel] using h

theorem adjoint_sub_mem_invariant_next_layer (hs : 2 ≤ s)
    (U : LieSubalgebra ℚ L) (V : Submodule ℚ L)
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V) (j : ℕ)
    (g : F.Group) (hg : g.coord ∈ U) (r : L) (hr : r ∈ V ⊔ F.layer j) :
    dualAdjoint g r - r ∈ V ⊔ F.layer (j + 1) := by
  have hbr := F.lie_mem_invariant_sup_next_layer U V hUV j hg hr
  have hW := F.invariant_sup_layer U V hUV (j + 1)
  have hrem := dualAdjoint_sub_first_bracket_mem hs U (V ⊔ F.layer (j + 1))
    hW g hg r (hW _ hg _ hbr)
  convert (V ⊔ F.layer (j + 1)).add_mem hrem hbr using 1; abel

theorem current_layer_derivative_system (hs : 2 ≤ s)
    (U : LieSubalgebra ℚ L) (V : Submodule ℚ L)
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V) (j : ℕ)
    (z : DualGroup F.lowerCentralSeries_eq_bot) (hz : dualBaseLinear z.coord ∈ U)
    (k small rational extra : L)
    (ht : dualTangentLinear z.coord - k ∈ V ⊔ F.layer j)
    (hk : ⁅dualBaseLinear z.coord, k⁆ ∈ V ⊔ F.layer (j + 1))
    (hr : rational ∈ V ⊔ F.layer j) (he : extra - k ∈ V ⊔ F.layer (j + 1))
    (hsystem : dualLogDerivative z = small + dualAdjoint (dualBaseHom z) rational + extra) :
    dualTangentLinear z.coord - k - (small + rational) ∈ V ⊔ F.layer (j + 1) := by
  have hY := F.logDerivative_current_layer_of_lower_brackets (by omega) U V hUV j z hz k ht hk
  have hA := F.adjoint_sub_mem_invariant_next_layer hs U V hUV j (dualBaseHom z) hz rational hr
  rw [hsystem] at hY
  convert (V ⊔ F.layer (j + 1)).add_mem
    ((V ⊔ F.layer (j + 1)).neg_mem hY) ((V ⊔ F.layer (j + 1)).add_mem hA he) using 1
  abel

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped TensorProduct

variable {ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (w : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ w i}))

include hlayers in
theorem realGradeProjection_mem_layer (k : ℕ) (x : ℝ ⊗[ℚ] L) :
    basisGradeProjection (b.baseChange ℝ) w k x ∈ F.realification.layer k := by
  change basisGradeProjection (b.baseChange ℝ) w k x ∈ (F.realLayer k).toSubmodule
  rw [F.realLayer_eq_span_basis b k _ (hlayers k)]
  apply Submodule.span_mono (Set.image_mono ?_)
    (basisCoordinateProjection_mem_span (b.baseChange ℝ) {i | w i = k} x)
  intro i hi
  exact (show w i = k from hi).ge

include hlayers in

theorem real_corrected_middle_mem_next_layer
    (U : Submodule ℝ (ℝ ⊗[ℚ] L))
    (hU : BasisGradedSubmodule (b.baseChange ℝ) w U) (k : ℕ)
    (Y A D : F.realification.Group)
    (hY : Y.coord ∈ U ⊔ (F.realLayer k).toSubmodule)
    (hA : A.coord ∈ F.realification.layer k)
    (hD : D.coord ∈ F.realification.layer k)
    (hgrade : basisGradeProjection (b.baseChange ℝ) w k Y.coord -
      basisGradeProjection (b.baseChange ℝ) w k A.coord -
      basisGradeProjection (b.baseChange ℝ) w k D.coord ∈ U) :
    (A⁻¹ * Y * D⁻¹).coord ∈ U ⊔ (F.realLayer (k + 1)).toSubmodule := by
  let P := A⁻¹ * Y * D⁻¹
  have hAn : -A.coord ∈ F.realification.layer k := (F.realification.layer k).neg_mem hA
  have hDn : -D.coord ∈ F.realification.layer k := (F.realification.layer k).neg_mem hD
  have hrem : P.coord - (-A.coord + Y.coord + -D.coord) ∈
      F.realification.layer (k + 1) :=
    F.realification.bch_triple_sub_sum_mem_next_layer k _ _ _ hAn hDn
  have hsum : -A.coord + Y.coord + -D.coord ∈ U ⊔ (F.realLayer k).toSubmodule :=
    (U ⊔ (F.realLayer k).toSubmodule).add_mem
      ((U ⊔ (F.realLayer k).toSubmodule).add_mem (Submodule.mem_sup_right hAn) hY)
      (Submodule.mem_sup_right hDn)
  have hP : P.coord ∈ U ⊔ (F.realLayer k).toSubmodule := by
    have hsmall : P.coord - (-A.coord + Y.coord + -D.coord) ∈ (F.realLayer k).toSubmodule :=
      F.realification.antitone (Nat.le_succ k) hrem
    have h := (U ⊔ (F.realLayer k).toSubmodule).add_mem (Submodule.mem_sup_right hsmall) hsum
    simpa only [sub_add_cancel] using h
  have hPg : basisGradeProjection (b.baseChange ℝ) w k P.coord ∈ U := by
    have h := F.realGradeProjection_bch_triple b w hlayers k (-A.coord) Y.coord (-D.coord) hAn hDn
    change basisGradeProjection (b.baseChange ℝ) w k P.coord = _ at h
    rw [h, map_neg, map_neg]
    convert hgrade using 1
    abel
  rw [F.realLayer_eq_span_basis b k _ (hlayers k)] at hP
  change P.coord ∈ U ⊔ (F.realLayer (k + 1)).toSubmodule
  rw [F.realLayer_eq_span_basis b (k + 1) _ (hlayers (k + 1))]
  exact hU.mem_sup_higher_of_grade (b.baseChange ℝ) w U k P.coord hP hPg

theorem real_quotient_mem_subgroup_iff (U : LieSubalgebra ℝ (ℝ ⊗[ℚ] L))
    (k : ℕ) (g : F.realification.Group) :
    NilpotentLieBCHGroup.quotientHom (F.realification.layerIdeal k) g ∈
      (NilpotentLieBCHGroup.realLieSubgroup
        (hnil := F.realification.lowerCentralSeries_eq_bot) U).map
        (NilpotentLieBCHGroup.quotientHom (hnil := F.realification.lowerCentralSeries_eq_bot)
          (F.realification.layerIdeal k)) ↔
      g.coord ∈ U.toSubmodule ⊔ (F.realLayer k).toSubmodule := by
  rw [NilpotentLieBCHGroup.realLieSubgroup,
    NilpotentLieBCHGroup.quotient_mem_map_subgroup_iff]
  change g.coord ∈ U.toSubmodule.restrictScalars ℚ ⊔
    (F.realLayer k).toSubmodule.restrictScalars ℚ ↔ _
  rw [← Submodule.restrictScalars_sup]
  rfl

include hlayers in
theorem real_corrected_middle_quotient_mem_next_layer
    (U : LieSubalgebra ℝ (ℝ ⊗[ℚ] L))
    (hU : BasisGradedSubmodule (b.baseChange ℝ) w U.toSubmodule) (k : ℕ)
    (Y A D : F.realification.Group)
    (hY : NilpotentLieBCHGroup.quotientHom (F.realification.layerIdeal k) Y ∈
      (NilpotentLieBCHGroup.realLieSubgroup
        (hnil := F.realification.lowerCentralSeries_eq_bot) U).map
        (NilpotentLieBCHGroup.quotientHom (hnil := F.realification.lowerCentralSeries_eq_bot)
          (F.realification.layerIdeal k)))
    (hA : A.coord ∈ F.realification.layer k)
    (hD : D.coord ∈ F.realification.layer k)
    (hgrade : basisGradeProjection (b.baseChange ℝ) w k Y.coord -
      basisGradeProjection (b.baseChange ℝ) w k A.coord -
      basisGradeProjection (b.baseChange ℝ) w k D.coord ∈ U) :
    NilpotentLieBCHGroup.quotientHom (F.realification.layerIdeal (k + 1)) (A⁻¹ * Y * D⁻¹) ∈
      (NilpotentLieBCHGroup.realLieSubgroup
        (hnil := F.realification.lowerCentralSeries_eq_bot) U).map
        (NilpotentLieBCHGroup.quotientHom (hnil := F.realification.lowerCentralSeries_eq_bot)
          (F.realification.layerIdeal (k + 1))) := by
  apply (F.real_quotient_mem_subgroup_iff U (k + 1) _).mpr
  exact F.real_corrected_middle_mem_next_layer b w hlayers U.toSubmodule hU k Y A D
    ((F.real_quotient_mem_subgroup_iff U k Y).mp hY) hA hD hgrade

include hlayers in

theorem simultaneous_real_grade_correction {η : Type*}
    (U : η → LieSubalgebra ℝ (ℝ ⊗[ℚ] L))
    (hU : ∀ i, BasisGradedSubmodule (b.baseChange ℝ) w (U i).toSubmodule)
    (k : ℕ) (X E₀ R₀ A D : F.realification.Group)
    (hY : ∀ i, (E₀⁻¹ * X * R₀⁻¹).coord ∈ (U i).toSubmodule ⊔ (F.realLayer k).toSubmodule)
    (hA : A.coord ∈ F.realification.layer k)
    (hD : D.coord ∈ F.realification.layer k)
    (hgrade : ∀ i, basisGradeProjection (b.baseChange ℝ) w k (E₀⁻¹ * X * R₀⁻¹).coord -
      basisGradeProjection (b.baseChange ℝ) w k A.coord -
      basisGradeProjection (b.baseChange ℝ) w k D.coord ∈ U i) :
    (E₀ * A) * (A⁻¹ * (E₀⁻¹ * X * R₀⁻¹) * D⁻¹) * (D * R₀) = X ∧
      NilpotentLieBCHGroup.quotientHom (F.realification.layerIdeal k) (E₀ * A) =
        NilpotentLieBCHGroup.quotientHom (F.realification.layerIdeal k) E₀ ∧
      NilpotentLieBCHGroup.quotientHom (F.realification.layerIdeal k) (D * R₀) =
        NilpotentLieBCHGroup.quotientHom (F.realification.layerIdeal k) R₀ ∧
      ∀ i, (A⁻¹ * (E₀⁻¹ * X * R₀⁻¹) * D⁻¹).coord ∈
        (U i).toSubmodule ⊔ (F.realLayer (k + 1)).toSubmodule := by
  have hqA : NilpotentLieBCHGroup.quotientHom (F.realification.layerIdeal k) A = 1 := by
    apply NilpotentLieBCHGroup.ext
    exact (lieQuotientMap_eq_zero (F.realification.layerIdeal k) _).mpr hA
  have hqD : NilpotentLieBCHGroup.quotientHom (F.realification.layerIdeal k) D = 1 := by
    apply NilpotentLieBCHGroup.ext
    exact (lieQuotientMap_eq_zero (F.realification.layerIdeal k) _).mpr hD
  refine ⟨by group, ?_, ?_, ?_⟩
  · rw [map_mul, hqA, mul_one]
  · rw [map_mul, hqD, one_mul]
  · intro i
    exact F.real_corrected_middle_mem_next_layer b w hlayers (U i).toSubmodule (hU i) k
      (E₀⁻¹ * X * R₀⁻¹) A D (hY i) hA hD (hgrade i)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {ι L σ : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (w : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ w i}))

include hlayers in
theorem real_correction_removal_current_grade
    (E V : Submodule ℝ (ℝ ⊗[ℚ] L)) (j : ℕ)
    (hE : ∀ x ∈ E, basisGradeProjection (b.baseChange ℝ) w j x = x)
    (a g c : F.realification.Group) (ha : a.coord ∈ E) (hc : c.coord ∈ E)
    (hres : basisGradeProjection (b.baseChange ℝ) w j g.coord - a.coord - c.coord ∈ E ⊓ V) :
    a * (a⁻¹ * g * c⁻¹) * c = g ∧
      basisGradeProjection (b.baseChange ℝ) w j (a⁻¹ * g * c⁻¹).coord ∈ E ⊓ V ∧
      ∀ k < j, basisGradeProjection (b.baseChange ℝ) w k (a⁻¹ * g * c⁻¹).coord =
        basisGradeProjection (b.baseChange ℝ) w k g.coord := by
  have hga := hE a.coord ha
  have hgc := hE c.coord hc
  have hal : a.coord ∈ F.realification.layer j := by
    simpa only [hga] using F.realGradeProjection_mem_layer b w hlayers j a.coord
  have hcl : c.coord ∈ F.realification.layer j := by
    simpa only [hgc] using F.realGradeProjection_mem_layer b w hlayers j c.coord
  refine ⟨by group, ?_, ?_⟩
  · have hg := F.realGradeProjection_bch_triple b w hlayers j (-a.coord) g.coord (-c.coord)
      ((F.realification.layer j).neg_mem hal) ((F.realification.layer j).neg_mem hcl)
    change basisGradeProjection (b.baseChange ℝ) w j (a⁻¹ * g * c⁻¹).coord = _ at hg
    rw [hg, map_neg, map_neg, hga, hgc]
    convert hres using 1
    abel
  · intro k hk
    have hdiff : (a⁻¹ * g * c⁻¹).coord - g.coord ∈ F.realification.layer j := by
      have h := F.realification.correction_removal_preserves_lower_layers (j := j + 1)
        a g c (by simpa using hal) (by simpa using hcl) (by omega)
      simpa only [Nat.add_sub_cancel] using h
    have hzero := F.realGradeProjection_eq_zero_of_mem_next_layer b w hlayers k _
      (F.realification.antitone (Nat.succ_le_of_lt hk) hdiff)
    exact sub_eq_zero.mp (by simpa only [map_sub] using hzero)

include hlayers in

theorem real_polynomial_correction_removal
    (E V : Submodule ℚ L) (j : ℕ)
    (hE : ∀ x ∈ E.baseChange ℝ, basisGradeProjection (b.baseChange ℝ) w j x = x)
    (P A B : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hA : ∀ α, coefficients A α ∈ E.baseChange ℝ)
    (hB : ∀ α, coefficients B α ∈ E.baseChange ℝ)
    (hres : ∀ α, coefficients (P - A - B) α ∈ (E ⊓ V).baseChange ℝ)
    (t : σ → ℝ) (g : F.realification.Group)
    (hg : basisGradeProjection (b.baseChange ℝ) w j g.coord = eval₂ t P) :
    let a : F.realification.Group := ⟨eval₂ t A⟩
    let c : F.realification.Group := ⟨eval₂ t B⟩
    a * (a⁻¹ * g * c⁻¹) * c = g ∧
      basisGradeProjection (b.baseChange ℝ) w j (a⁻¹ * g * c⁻¹).coord ∈ (E ⊓ V).baseChange ℝ ∧
      ∀ k < j, basisGradeProjection (b.baseChange ℝ) w k (a⁻¹ * g * c⁻¹).coord =
        basisGradeProjection (b.baseChange ℝ) w k g.coord := by
  dsimp only
  have ha := eval₂_mem_of_coefficients (E.baseChange ℝ) A hA t
  have hb := eval₂_mem_of_coefficients (E.baseChange ℝ) B hB t
  have hr := eval₂_mem_of_coefficients ((E ⊓ V).baseChange ℝ) (P - A - B) hres t
  rw [realification_inf] at hr ⊢
  simp only [map_sub] at hr
  exact F.real_correction_removal_current_grade b w hlayers (E.baseChange ℝ)
    (V.baseChange ℝ) j hE ⟨eval₂ t A⟩ g ⟨eval₂ t B⟩ ha hb (by simpa only [hg] using hr)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

open Module

theorem basisBelowProjection_succ {K L ι : Type*} [Field K] [AddCommGroup L] [Module K L]
    (b : Basis ι K L) (w : ι → ℕ) (j : ℕ) (x : L) :
    basisBelowProjection b w (j + 1) x =
      basisBelowProjection b w j x + basisGradeProjection b w j x := by
  rw [basisBelowProjection_eq_sum_grades, Finset.sum_range_succ,
    ← basisBelowProjection_eq_sum_grades]

namespace NilpotentLieFiltration

open NilpotentLieBCHGroup
open scoped TensorProduct

variable {ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (w : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ w i}))

include hlayers in
theorem real_current_bracket_remainder (V : Submodule ℝ (ℝ ⊗[ℚ] L)) (j : ℕ)
    (x k : ℝ ⊗[ℚ] L) (hk : k ∈ F.realification.layer 1)
    (hlower : ∀ d < j, ⁅basisGradeProjection (b.baseChange ℝ) w d x, k⁆ ∈ V) :
    ⁅x - basisGradeProjection (b.baseChange ℝ) w j x, k⁆ ∈
      V ⊔ (F.realLayer (j + 2)).toSubmodule := by
  have hlow : ⁅basisBelowProjection (b.baseChange ℝ) w j x, k⁆ ∈ V := by
    rw [basisBelowProjection_eq_sum_grades, sum_lie]
    exact V.sum_mem (fun d hd => hlower d (Finset.mem_range.mp hd))
  have hhigh : ⁅x - basisBelowProjection (b.baseChange ℝ) w (j + 1) x, k⁆ ∈
      F.realification.layer (j + 2) := by
    have h := F.realification.lie_mem (i := j + 1) (j := 1)
      (F.sub_realGradeTruncation_mem b w hlayers (j + 1) x) hk
    simpa only [Nat.add_assoc] using h
  have h := (V ⊔ (F.realLayer (j + 2)).toSubmodule).add_mem
    (Submodule.mem_sup_right hhigh) (Submodule.mem_sup_left hlow)
  rw [basisBelowProjection_succ, sub_lie, add_lie] at h
  convert h using 1
  rw [sub_lie]
  abel

include hlayers in
theorem realGradeProjection_mem_of_mem_sup_next
    (V : Submodule ℝ (ℝ ⊗[ℚ] L)) (hV : BasisGradedSubmodule (b.baseChange ℝ) w V)
    (j : ℕ) (x : ℝ ⊗[ℚ] L) (hx : x ∈ V ⊔ (F.realLayer (j + 1)).toSubmodule) :
    basisGradeProjection (b.baseChange ℝ) w j x ∈ V := by
  obtain ⟨v, hv, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add, F.realGradeProjection_eq_zero_of_mem_next_layer b w hlayers j z hz, add_zero]
  exact hV j v hv

include hlayers in
theorem real_mem_of_homogeneous_mem_sup_next
    (V : Submodule ℝ (ℝ ⊗[ℚ] L)) (hV : BasisGradedSubmodule (b.baseChange ℝ) w V)
    (j : ℕ) (x : ℝ ⊗[ℚ] L) (hgrade : basisGradeProjection (b.baseChange ℝ) w j x = x)
    (hx : x ∈ V ⊔ (F.realLayer (j + 1)).toSubmodule) : x ∈ V := by
  have h := F.realGradeProjection_mem_of_mem_sup_next b w hlayers V hV j x hx
  rwa [hgrade] at h

include hlayers in
theorem real_correction_preserves_grades_below (j : ℕ) (a g c : F.realification.Group)
    (ha : a.coord ∈ F.realification.layer j) (hc : c.coord ∈ F.realification.layer j) :
    ∀ d < j, basisGradeProjection (b.baseChange ℝ) w d (a⁻¹ * g * c⁻¹).coord =
      basisGradeProjection (b.baseChange ℝ) w d g.coord := by
  have hdiff : (a⁻¹ * g * c⁻¹).coord - g.coord ∈ F.realification.layer j := by
    have h := F.realification.correction_removal_preserves_lower_layers (j := j + 1)
      a g c (by simpa using ha) (by simpa using hc) (by omega)
    simpa only [Nat.add_sub_cancel] using h
  intro d hd
  have hz := F.realGradeProjection_eq_zero_of_mem_next_layer b w hlayers d _
    (F.realification.antitone (Nat.succ_le_of_lt hd) hdiff)
  exact sub_eq_zero.mp (by simpa only [map_sub] using hz)

include hlayers in
theorem real_correction_current_grade (j : ℕ) (a g c : F.realification.Group)
    (ha : a.coord ∈ F.realification.layer j) (hc : c.coord ∈ F.realification.layer j) :
    basisGradeProjection (b.baseChange ℝ) w j (a⁻¹ * g * c⁻¹).coord =
      basisGradeProjection (b.baseChange ℝ) w j g.coord -
        basisGradeProjection (b.baseChange ℝ) w j a.coord -
        basisGradeProjection (b.baseChange ℝ) w j c.coord := by
  have h := F.realGradeProjection_bch_triple b w hlayers j (-a.coord) g.coord (-c.coord)
    ((F.realification.layer j).neg_mem ha) ((F.realification.layer j).neg_mem hc)
  change basisGradeProjection (b.baseChange ℝ) w j (a⁻¹ * g * c⁻¹).coord = _ at h
  rw [h, map_neg, map_neg]
  abel

end NilpotentLieFiltration
end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module NilpotentLieBCHGroup
open scoped TensorProduct

section Rational

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem adjoint_correction_sub_mem_layer (hs : 2 ≤ s) (j : ℕ)
    (a : F.Group) (ha : a.coord ∈ F.layer j) (x : L) :
    dualAdjoint a x - x ∈ F.layer (j + 1) := by
  have hx : x ∈ F.layer 1 := by rw [F.one_eq_top]; trivial
  have hrem := F.dualAdjoint_sub_first_bracket_mem_layer hs a ha x hx
  have hsmall : dualAdjoint a x - (x + ⁅a.coord, x⁆) ∈ F.layer (j + 1) :=
    F.antitone (by omega) hrem
  have hbr : ⁅a.coord, x⁆ ∈ F.layer (j + 1) := F.lie_mem ha hx
  convert (F.layer (j + 1)).add_mem hsmall hbr using 1
  abel

theorem current_layer_correction_preserves_lifts {κ : Type*} (hs : 2 ≤ s)
    (V : Submodule ℚ L) (j : ℕ) (a g c : F.Group)
    (ha : a.coord ∈ F.layer j) (hc : c.coord ∈ F.layer j)
    (S R k : κ → L) (hSR : ∀ t, S t = dualAdjoint g (R t))
    (hS : ∀ t, S t - k t ∈ V ⊔ F.layer (j + 1))
    (hR : ∀ t, R t - k t ∈ V ⊔ F.layer (j + 1)) :
    ∀ t, dualAdjoint a⁻¹ (S t) = dualAdjoint (a⁻¹ * g * c⁻¹) (dualAdjoint c (R t)) ∧
      dualAdjoint a⁻¹ (S t) - k t ∈ V ⊔ F.layer (j + 1) ∧
      dualAdjoint c (R t) - k t ∈ V ⊔ F.layer (j + 1) := by
  intro t
  refine ⟨?_, ?_, ?_⟩
  · rw [dualAdjoint_mul, dualAdjoint_mul, dualAdjoint_inv_cancel, hSR t]
  · have h := F.adjoint_correction_sub_mem_layer hs j a⁻¹ ((F.layer j).neg_mem ha) (S t)
    convert (V ⊔ F.layer (j + 1)).add_mem (Submodule.mem_sup_right h) (hS t) using 1
    abel
  · have h := F.adjoint_correction_sub_mem_layer hs j c hc (R t)
    convert (V ⊔ F.layer (j + 1)).add_mem (Submodule.mem_sup_right h) (hR t) using 1
    abel

theorem derivative_removal_preserves_layer_mod_invariant
    (U : LieSubalgebra ℚ L) (V : Submodule ℚ L)
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V) (j : ℕ)
    (a c : DualGroup F.lowerCentralSeries_eq_bot)
    (haU : dualBaseLinear a.coord ∈ U) (hcU : dualBaseLinear c.coord ∈ U)
    (haT : dualTangentLinear a.coord ∈ V ⊔ F.layer j)
    (hcT : dualTangentLinear c.coord ∈ V ⊔ F.layer j)
    (small rational : L) (hsmall : small ∈ V ⊔ F.layer j) (hrational : rational ∈ V ⊔ F.layer j) :
    dualAdjoint (dualBaseHom a)⁻¹ (small - dualLogDerivative a) ∈ V ⊔ F.layer j ∧
      dualAdjoint (dualBaseHom c) rational - dualLogDerivative c ∈ V ⊔ F.layer j := by
  have hW := F.invariant_sup_layer U V hUV j
  have hYa := dualLogDerivative_mem_of_invariant U (V ⊔ F.layer j) hW a haU haT
  have hYc := dualLogDerivative_mem_of_invariant U (V ⊔ F.layer j) hW c hcU hcT
  constructor
  · exact dualAdjoint_mem_of_invariant U (V ⊔ F.layer j) hW _ (U.neg_mem haU) _
      ((V ⊔ F.layer j).sub_mem hsmall hYa)
  · exact (V ⊔ F.layer j).sub_mem
      (dualAdjoint_mem_of_invariant U (V ⊔ F.layer j) hW _ hcU rational hrational) hYc

end Rational

section Real

variable {ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (w : ι → ℕ)
  (hlayers : ∀ d, F.layer d = Submodule.span ℚ (b '' {i | d ≤ w i}))

include hlayers in
theorem real_pure_correction_preserves_log_conditions
    (V K : Submodule ℝ (ℝ ⊗[ℚ] L)) {j : ℕ} (hj : 2 ≤ j)
    (a g c : F.realification.Group)
    (ha : basisGradeProjection (b.baseChange ℝ) w (j - 1) a.coord = a.coord)
    (hc : basisGradeProjection (b.baseChange ℝ) w (j - 1) c.coord = c.coord)
    (haK : j = 2 → a.coord ∈ K) (hcK : j = 2 → c.coord ∈ K)
    (haV : 2 < j → a.coord ∈ V) (hcV : 2 < j → c.coord ∈ V)
    (hK : basisGradeProjection (b.baseChange ℝ) w 1 g.coord ∈ K)
    (hV : ∀ d, 2 ≤ d → d < j → basisGradeProjection (b.baseChange ℝ) w d g.coord ∈ V) :
    basisGradeProjection (b.baseChange ℝ) w 1 (a⁻¹ * g * c⁻¹).coord ∈ K ∧
      ∀ d, 2 ≤ d → d < j → basisGradeProjection (b.baseChange ℝ) w d (a⁻¹ * g * c⁻¹).coord ∈ V := by
  have hal : a.coord ∈ F.realification.layer (j - 1) := by
    simpa only [ha] using F.realGradeProjection_mem_layer b w hlayers (j - 1) a.coord
  have hcl : c.coord ∈ F.realification.layer (j - 1) := by
    simpa only [hc] using F.realGradeProjection_mem_layer b w hlayers (j - 1) c.coord
  have hbelow := F.real_correction_preserves_grades_below b w hlayers (j - 1) a g c hal hcl
  have hcurrent := F.real_correction_current_grade b w hlayers (j - 1) a g c hal hcl
  rw [ha, hc] at hcurrent
  constructor
  · by_cases hj2 : j = 2
    · have h := K.sub_mem (K.sub_mem hK (haK hj2)) (hcK hj2)
      rw [hj2] at hcurrent
      change basisGradeProjection (b.baseChange ℝ) w 1 (a⁻¹ * g * c⁻¹).coord = _ at hcurrent
      rwa [hcurrent]
    · rw [hbelow 1 (by omega)]
      exact hK
  · intro d hd hdj
    rcases lt_or_eq_of_le (show d ≤ j - 1 by omega) with hlt | rfl
    · rw [hbelow d hlt]
      exact hV d hd hdj
    · rw [hcurrent]
      exact V.sub_mem (V.sub_mem (hV (j - 1) hd hdj) (haV (by omega))) (hcV (by omega))

end Real
end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FastCoefficientImage
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

abbrev FirstCoefficientModule (F : NilpotentLieFiltration L s) (w : σ → ℕ) :=
  (F.shiftedPolynomialIdeal w 1) ⧸
    (F.shiftedPolynomialIdeal w 2).toSubmodule.comap (F.shiftedPolynomialIdeal w 1).toSubmodule.subtype

noncomputable def firstCoefficientMap (F : NilpotentLieFiltration L s) (w : σ → ℕ) :
    (F.shiftedPolynomialIdeal w 1) →ₗ[ℚ] F.FirstCoefficientModule w :=
  ((F.shiftedPolynomialIdeal w 2).toSubmodule.comap
    (F.shiftedPolynomialIdeal w 1).toSubmodule.subtype).mkQ

theorem firstCoefficientMap_eq_zero_iff (F : NilpotentLieFiltration L s) (w : σ → ℕ)
    (p : F.shiftedPolynomialIdeal w 1) :
    F.firstCoefficientMap w p = 0 ↔
      ∀ α, coefficients (p.val : VectorPolynomial σ ℚ L) α ∈ F.layer (Finsupp.weight w α + 2) :=
  Submodule.Quotient.mk_eq_zero _

abbrev FirstCoefficientIndex (w : σ → ℕ) (ω : ι → ℕ) :=
  {z : (σ →₀ ℕ) × ι // Finsupp.weight w z.1 + 1 = ω z.2}

def firstCoefficientSurvivorEquiv (w : σ → ℕ) (ω : ι → ℕ) :
    {z : ShiftedMonomialIndex w ω 1 //
      ¬ Finsupp.weight w z.val.val.1 + 2 ≤ ω z.val.val.2} ≃ FirstCoefficientIndex w ω where
  toFun z := ⟨z.val.val.val, by
    have h : Finsupp.weight w z.val.val.val.1 + 1 ≤ ω z.val.val.val.2 := z.val.property
    have hn : ¬ Finsupp.weight w z.val.val.val.1 + 2 ≤ ω z.val.val.val.2 := z.property
    omega⟩
  invFun z := ⟨⟨⟨z.val, by have h := z.property; omega⟩, z.property.le⟩, by
    change ¬ Finsupp.weight w z.val.1 + 2 ≤ ω z.val.2
    have h := z.property
    omega⟩
  left_inv z := by apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; rfl
  right_inv z := by apply Subtype.ext; rfl

variable (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

noncomputable def firstCoefficientBasis (w : σ → ℕ) :
    Basis (FirstCoefficientIndex w ω) ℚ (F.FirstCoefficientModule w) :=
  (supportedQuotientBasis (F.shiftedMonomialBasis b ω hF w 1)
    ((F.shiftedPolynomialIdeal w 2).toSubmodule.comap
      (F.shiftedPolynomialIdeal w 1).toSubmodule.subtype)
    {z | Finsupp.weight w z.val.val.1 + 2 ≤ ω z.val.val.2}
    (F.shiftedPolynomial_next_eq_span b ω hF w 1)).reindex (firstCoefficientSurvivorEquiv w ω)

theorem firstCoefficientBasis_repr_map (w : σ → ℕ) (p : F.shiftedPolynomialIdeal w 1)
    (z : FirstCoefficientIndex w ω) :
    (F.firstCoefficientBasis b ω hF w).repr (F.firstCoefficientMap w p) z =
      b.repr (coefficients (p.val : VectorPolynomial σ ℚ L) z.val.1) z.val.2 := by
  rw [firstCoefficientBasis, Basis.repr_reindex_apply]
  change (supportedQuotientBasis _ _ _ _).repr
    (((F.shiftedPolynomialIdeal w 2).toSubmodule.comap
      (F.shiftedPolynomialIdeal w 1).toSubmodule.subtype).mkQ p) _ = _
  rw [supportedQuotientBasis_repr_mk, F.shiftedMonomialBasis_repr]
  rfl

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (w : σ → ℕ)

theorem firstCoefficientMap_surjective : Function.Surjective (F.firstCoefficientMap w) :=
  Submodule.mkQ_surjective _

noncomputable def firstCoefficientHorizontal : F.FirstCoefficientModule w →ₗ[ℚ] L ⧸ F.layer 2 :=
  ((F.shiftedPolynomialIdeal w 2).toSubmodule.comap
    (F.shiftedPolynomialIdeal w 1).toSubmodule.subtype).liftQ
    (((F.layer 2).mkQ.comp (F.adaptedCoefficientMap w 0)).comp
      (F.shiftedPolynomialIdeal w 1).toSubmodule.subtype) (by
        intro p hp
        apply (Submodule.Quotient.mk_eq_zero _).mpr
        change coefficients p.val.val 0 ∈ F.layer 2
        have h := hp 0
        change coefficients p.val.val 0 ∈ F.layer (Finsupp.weight w 0 + 2) at h
        simpa only [map_zero, Nat.zero_add] using h)

@[simp] theorem firstCoefficientHorizontal_map (p : F.shiftedPolynomialIdeal w 1) :
    F.firstCoefficientHorizontal w (F.firstCoefficientMap w p) =
      (F.layer 2).mkQ (coefficients p.val.val 0) := rfl

noncomputable def firstCoefficientConstant : L →ₗ[ℚ] F.FirstCoefficientModule w :=
  (F.firstCoefficientMap w).comp
    ((F.adaptedConstantLieHom w).toLinearMap.codRestrict
      (F.shiftedPolynomialIdeal w 1).toSubmodule (F.adaptedConstant_mem_shiftedIdeal w))

@[simp] theorem firstCoefficientHorizontal_constant (x : L) :
    F.firstCoefficientHorizontal w (F.firstCoefficientConstant w x) = (F.layer 2).mkQ x := by
  change (F.layer 2).mkQ (coefficients (monomial 0 x) 0) = _
  simp only [coefficients_monomial, Finsupp.single_eq_same]

noncomputable def firstCoefficientHorizontalSection : (L ⧸ F.layer 2) →ₗ[ℚ] F.FirstCoefficientModule w :=
  (F.layer 2).liftQ (F.firstCoefficientConstant w) (by
    intro x hx
    change F.firstCoefficientMap w ⟨F.adaptedConstant w x, F.adaptedConstant_mem_shiftedIdeal w x⟩ = 0
    apply (F.firstCoefficientMap_eq_zero_iff w _).mpr
    exact F.adaptedConstant_mem_shiftedPolynomialIdeal w 2 hx)

@[simp] theorem firstCoefficientHorizontalSection_mk (x : L) :
    F.firstCoefficientHorizontalSection w ((F.layer 2).mkQ x) = F.firstCoefficientConstant w x := rfl

theorem firstCoefficientHorizontal_section (x : L ⧸ F.layer 2) :
    F.firstCoefficientHorizontal w (F.firstCoefficientHorizontalSection w x) = x := by
  obtain ⟨v, rfl⟩ := (F.layer 2).mkQ_surjective x
  rw [F.firstCoefficientHorizontalSection_mk, F.firstCoefficientHorizontal_constant]

noncomputable def normalizedFirstCoefficientMap :
    F.normalizedRelativeSubmodule w →ₗ[ℚ] F.FirstCoefficientModule w :=
  (F.firstCoefficientMap w).comp
    ((F.normalizedRelativeSubmodule w).subtype.codRestrict
      (F.shiftedPolynomialIdeal w 1).toSubmodule (fun p => p.property.1))

theorem normalizedFirstCoefficientMap_eq_zero_iff (p : F.normalizedRelativeSubmodule w) :
    F.normalizedFirstCoefficientMap w p = 0 ↔ p.val ∈ F.shiftedPolynomialIdeal w 2 :=
  F.firstCoefficientMap_eq_zero_iff w _

theorem normalizedFirstCoefficientMap_range :
    LinearMap.range (F.normalizedFirstCoefficientMap w) = LinearMap.ker (F.firstCoefficientHorizontal w) := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr p.property.2
  · intro hx
    obtain ⟨p, rfl⟩ := F.firstCoefficientMap_surjective w x
    have hp : coefficients p.val.val 0 ∈ F.layer 2 := (Submodule.Quotient.mk_eq_zero _).mp hx
    exact ⟨⟨p.val, p.property, hp⟩, rfl⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

theorem firstCoefficientIndex_grade_pos {σ ι : Type*} (ω : ι → ℕ)
    (z : FirstCoefficientIndex (fun _ : σ => 1) ω) : 1 ≤ ω z.val.2 := by
  have h := z.property
  omega

theorem firstCoefficientIndex_zero_iff_grade_one {σ ι : Type*} (ω : ι → ℕ)
    (z : FirstCoefficientIndex (fun _ : σ => 1) ω) :
    z.val.1 = 0 ↔ ω z.val.2 = 1 := by
  constructor
  · intro hz
    have h := z.property
    simpa only [hz, map_zero, zero_add] using h.symm
  · intro hz
    apply Finsupp.ext
    intro i
    change z.val.1 i = 0
    by_contra hi
    have hw := Finsupp.le_weight_of_ne_zero' (fun _ : σ => (1 : ℕ)) hi
    have h := z.property
    omega

theorem exists_sorted_firstCoefficient_rows {σ ι : Type*} {d : ℕ}
    (ω : ι → ℕ) (rows : Fin d → FirstCoefficientIndex (fun _ : σ => 1) ω) :
    ∃ (e : Equiv.Perm (Fin d)) (a : ℕ), a ≤ d ∧
      Monotone (fun i => ω (rows (e i)).val.2) ∧
      ∀ i, i.val < a ↔ (rows (e i)).val.1 = 0 := by
  obtain ⟨e, a, ha, hm, hi⟩ := exists_sorted_positive_weights
    (fun i => ω (rows i).val.2) (fun i => firstCoefficientIndex_grade_pos ω (rows i))
  refine ⟨e, a, ha, hm, ?_⟩
  intro i
  exact (hi i).trans (firstCoefficientIndex_zero_iff_grade_one ω (rows (e i))).symm

theorem sorted_firstCoefficient_scale_bounds {σ ι : Type*} {d a : ℕ}
    (ω : ι → ℕ) (rows : Fin d → FirstCoefficientIndex (fun _ : σ => 1) ω)
    (hzero : ∀ i, i.val < a ↔ (rows i).val.1 = 0)
    (T : σ → ℝ) (Tmin : ℝ) (hmin : 1 ≤ Tmin) (hT : ∀ i, Tmin ≤ T i) :
    (∀ i, i.val < a → monomialScale T (rows i).val.1 = 1) ∧
      (∀ i, a ≤ i.val → Tmin ≤ monomialScale T (rows i).val.1) := by
  constructor
  · intro i hi
    rw [(hzero i).mp hi, monomialScale_zero]
  · intro i hi
    apply le_monomialScale_of_ne_zero T hmin hT
    intro hz
    exact (not_lt_of_ge hi) ((hzero i).mpr hz)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (w : σ → ℕ)

theorem reducedSquareSndSymbolKernel_lift {x : F.squareFiltration.quotientTop.PolynomialSymbol w}
    (hx : F.reducedSquareSndSymbolMap w x = 0) :
    ∃ y : F.squareFiltration.PolynomialSymbol w,
      F.squareSndSymbolMap w y = 0 ∧ F.reducedSquareSymbolMap w y = x := by
  obtain ⟨y, rfl⟩ := F.reducedSquareSymbolMap_surjective w x
  refine ⟨y - F.squareDiagonalSymbolMap w (F.squareSndSymbolMap w y), ?_, ?_⟩
  · rw [map_sub, F.squareSndSymbolMap_diagonal, sub_self]
  · rw [map_sub, ← F.reducedSquareDiagonalSymbolMap_quotient,
      ← F.reducedSquareSndSymbolMap_quotient, hx, map_zero, sub_zero]

theorem reducedSquareSndSymbolKernel_lie_eq_zero (hw : ∀ i, 0 < w i)
    {x y : F.squareFiltration.quotientTop.PolynomialSymbol w}
    (hx : F.reducedSquareSndSymbolMap w x = 0) (hy : F.reducedSquareSndSymbolMap w y = 0) :
    ⁅x, y⁆ = 0 := by
  obtain ⟨a, ha, rfl⟩ := F.reducedSquareSndSymbolKernel_lift w hx
  obtain ⟨b, hb, rfl⟩ := F.reducedSquareSndSymbolKernel_lift w hy
  rw [← LieHom.map_lie, F.squareSndSymbolKernel_lie_eq_zero w hw ha hb, map_zero]

theorem reducedSquareSndSymbolKernel_bch (hw : ∀ i, 0 < w i)
    {x y : F.squareFiltration.quotientTop.PolynomialSymbol w}
    (hx : F.reducedSquareSndSymbolMap w x = 0) (hy : F.reducedSquareSndSymbolMap w y = 0) :
    lieBCH s x y = x + y :=
  lieBCH_eq_add_of_lie_eq_zero
    (F.squareFiltration.quotientTop.polynomialSymbol_lowerCentralSeries_eq_bot w)
    (F.reducedSquareSndSymbolKernel_lie_eq_zero w hw hx hy)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open NilpotentLieBCHGroup

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (w : σ → ℕ)

noncomputable def reducedSquareSndSymbolHom : F.squareFiltration.quotientTop.PolynomialSymbolGroup w →* F.quotientTop.PolynomialSymbolGroup w :=
  NilpotentLieBCHGroup.map (F.reducedSquareSndSymbolMap w)

noncomputable def reducedSquareDiagonalSymbolHom : F.quotientTop.PolynomialSymbolGroup w →* F.squareFiltration.quotientTop.PolynomialSymbolGroup w :=
  NilpotentLieBCHGroup.map (F.reducedSquareDiagonalSymbolMap w)

@[simp] theorem reducedSquareSndSymbolHom_diagonal (g : F.quotientTop.PolynomialSymbolGroup w) :
    F.reducedSquareSndSymbolHom w (F.reducedSquareDiagonalSymbolHom w g) = g := by
  apply NilpotentLieBCHGroup.ext
  exact F.reducedSquareSndSymbolMap_diagonal w g.coord

noncomputable def reducedSquareRelativeGroupPart (g : F.squareFiltration.quotientTop.PolynomialSymbolGroup w) :
    F.squareFiltration.quotientTop.PolynomialSymbolGroup w :=
  splitRelativePart (F.reducedSquareSndSymbolHom w) (F.reducedSquareDiagonalSymbolHom w) g

@[simp] theorem reducedSquareRelativeGroupPart_projection (g : F.squareFiltration.quotientTop.PolynomialSymbolGroup w) :
    F.reducedSquareSndSymbolHom w (F.reducedSquareRelativeGroupPart w g) = 1 :=
  splitRelativePart_projection _ _ (F.reducedSquareSndSymbolHom_diagonal w) g

theorem reducedSquareRelativeGroupPart_coord_kernel (g : F.squareFiltration.quotientTop.PolynomialSymbolGroup w) :
    F.reducedSquareSndSymbolMap w (F.reducedSquareRelativeGroupPart w g).coord = 0 :=
  congrArg NilpotentLieBCHGroup.coord (F.reducedSquareRelativeGroupPart_projection w g)

theorem reducedSquareRelativeGroupPart_factorization (g : F.squareFiltration.quotientTop.PolynomialSymbolGroup w) :
    F.reducedSquareRelativeGroupPart w g * F.reducedSquareDiagonalSymbolHom w (F.reducedSquareSndSymbolHom w g) = g :=
  splitRelativePart_factorization _ _ g

theorem reducedSquareRelativeGroupPart_mul (g h : F.squareFiltration.quotientTop.PolynomialSymbolGroup w) :
    F.reducedSquareRelativeGroupPart w (g * h) = F.reducedSquareRelativeGroupPart w g *
      (F.reducedSquareDiagonalSymbolHom w (F.reducedSquareSndSymbolHom w g) * F.reducedSquareRelativeGroupPart w h *
        (F.reducedSquareDiagonalSymbolHom w (F.reducedSquareSndSymbolHom w g))⁻¹) :=
  splitRelativePart_mul _ _ g h

variable (hw : ∀ i, 0 < w i)

include hw in
theorem reducedSquareRelativeGroupPart_mul_coord (g h : F.squareFiltration.quotientTop.PolynomialSymbolGroup w) :
    (F.reducedSquareRelativeGroupPart w (g * h)).coord = (F.reducedSquareRelativeGroupPart w g).coord +
      (F.reducedSquareDiagonalSymbolHom w (F.reducedSquareSndSymbolHom w g) * F.reducedSquareRelativeGroupPart w h *
        (F.reducedSquareDiagonalSymbolHom w (F.reducedSquareSndSymbolHom w g))⁻¹).coord := by
  have hk : F.reducedSquareSndSymbolHom w
      (F.reducedSquareDiagonalSymbolHom w (F.reducedSquareSndSymbolHom w g) * F.reducedSquareRelativeGroupPart w h *
        (F.reducedSquareDiagonalSymbolHom w (F.reducedSquareSndSymbolHom w g))⁻¹) = 1 := by
    simp only [map_mul, map_inv, F.reducedSquareSndSymbolHom_diagonal, F.reducedSquareRelativeGroupPart_projection,
      mul_one, mul_inv_cancel]
  rw [F.reducedSquareRelativeGroupPart_mul, coord_mul]
  exact F.reducedSquareSndSymbolKernel_bch w hw (F.reducedSquareRelativeGroupPart_coord_kernel w g)
    (congrArg NilpotentLieBCHGroup.coord hk)

include hw in
theorem reducedSquareRelative_same_diagonal_mod_kernel
    (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))
    {g h : F.squareFiltration.quotientTop.PolynomialSymbolGroup w}
    (hg : g.coord ∈ U) (hh : h.coord ∈ U)
    (hproj : F.reducedSquareSndSymbolHom w g = F.reducedSquareSndSymbolHom w h) :
    (F.reducedSquareRelativeGroupPart w g).coord - (F.reducedSquareRelativeGroupPart w h).coord ∈
      U.toSubmodule ⊓ (F.reducedSquareSndSymbolMap w).ker.toSubmodule := by
  have hpair := splitRelativePart_pair_mem (F.reducedSquareSndSymbolHom w) (F.reducedSquareDiagonalSymbolHom w)
    (F.reducedSquareSndSymbolHom_diagonal w) (NilpotentLieBCHGroup.subgroup U) hg hh hproj
  have hneg : F.reducedSquareSndSymbolMap w (-(F.reducedSquareRelativeGroupPart w h).coord) = 0 := by
    rw [map_neg, F.reducedSquareRelativeGroupPart_coord_kernel, neg_zero]
  have he : (F.reducedSquareRelativeGroupPart w g * (F.reducedSquareRelativeGroupPart w h)⁻¹).coord =
      (F.reducedSquareRelativeGroupPart w g).coord - (F.reducedSquareRelativeGroupPart w h).coord := by
    rw [coord_mul, coord_inv, F.reducedSquareSndSymbolKernel_bch w hw
      (F.reducedSquareRelativeGroupPart_coord_kernel w g) hneg]
    rw [sub_eq_add_neg]
  constructor
  · have hm : (F.reducedSquareRelativeGroupPart w g * (F.reducedSquareRelativeGroupPart w h)⁻¹).coord ∈ U := hpair.1
    rwa [he] at hm
  · change F.reducedSquareSndSymbolMap w
      ((F.reducedSquareRelativeGroupPart w g).coord - (F.reducedSquareRelativeGroupPart w h).coord) = 0
    rw [map_sub, F.reducedSquareRelativeGroupPart_coord_kernel, F.reducedSquareRelativeGroupPart_coord_kernel, sub_self]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (w : σ → ℕ) (hw : ∀ i, 0 < w i)

noncomputable def reducedRelativeSquareSymbolMap :
    F.normalizedRelativeSubmodule w →ₗ[ℚ] F.squareFiltration.quotientTop.PolynomialSymbol w :=
  (F.reducedSquareSymbolMap w).toLinearMap.comp (F.relativeSquareSymbolMap w hw)

@[simp] theorem reducedRelativeSquareSymbolMap_apply (p : F.normalizedRelativeSubmodule w) :
    F.reducedRelativeSquareSymbolMap w hw p =
      F.reducedSquareSymbolMap w (F.relativeSquareSymbolMap w hw p) := rfl

@[simp] theorem reducedRelativeSquareSymbolMap_projection (p : F.normalizedRelativeSubmodule w) :
    F.reducedSquareSndSymbolMap w (F.reducedRelativeSquareSymbolMap w hw p) = 0 := by
  rw [F.reducedRelativeSquareSymbolMap_apply, F.reducedSquareSndSymbolMap_quotient,
    F.squareSndSymbolMap_relative, map_zero]

theorem reducedRelativeSquareSymbolMap_range :
    LinearMap.range (F.reducedRelativeSquareSymbolMap w hw) =
      (F.reducedSquareSndSymbolMap w).ker.toSubmodule := by
  apply le_antisymm
  · rintro x ⟨p, rfl⟩
    exact F.reducedRelativeSquareSymbolMap_projection w hw p
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := F.reducedSquareSndSymbolKernel_lift w hx
    have hr : y ∈ LinearMap.range (F.relativeSquareSymbolMap w hw) := by
      rw [F.relativeSquareSymbolMap_range w hw]
      exact hy
    obtain ⟨p, rfl⟩ := hr
    exact ⟨p, rfl⟩

theorem reducedSquareRelativeGroupPart_of_factors
    (k : F.squareFiltration.quotientTop.PolynomialSymbolGroup w)
    (x : F.quotientTop.PolynomialSymbolGroup w) (hk : F.reducedSquareSndSymbolHom w k = 1) :
    F.reducedSquareRelativeGroupPart w (k * F.reducedSquareDiagonalSymbolHom w x) = k := by
  change (k * F.reducedSquareDiagonalSymbolHom w x) *
    (F.reducedSquareDiagonalSymbolHom w
      (F.reducedSquareSndSymbolHom w (k * F.reducedSquareDiagonalSymbolHom w x)))⁻¹ = k
  rw [map_mul, F.reducedSquareSndSymbolHom_diagonal, hk, one_mul]
  group

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1))

noncomputable def reducedSquareDifference :
    (F.squareLieSubalgebra ⧸ F.squareFiltration.layerIdeal (s + 1)) →ₗ[ℚ] L :=
  (F.squareFiltration.layerIdeal (s + 1)).toSubmodule.liftQ
    (F.squareFst.toLinearMap - F.squareSnd.toLinearMap) (by
      intro x hx
      change x.val.1 - x.val.2 = 0
      exact sub_eq_zero.mpr ((F.mem_squareFiltration_top x).mp hx).2)

@[simp] theorem reducedSquareDifference_mk (x : F.squareLieSubalgebra) :
    F.reducedSquareDifference (lieQuotientMap (F.squareFiltration.layerIdeal (s + 1)) x) =
      x.val.1 - x.val.2 := rfl

theorem reducedSquareDifference_mem_layer (j : ℕ)
    (x : F.squareLieSubalgebra ⧸ F.squareFiltration.layerIdeal (s + 1))
    (hx : x ∈ F.squareFiltration.quotientTop.layer j) :
    F.reducedSquareDifference x ∈ F.layer (j + 1) := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact hy.2.2

theorem reducedRelativeSquareSymbolMap_eq_zero_iff (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (p : F.normalizedRelativeSubmodule w) :
    F.reducedRelativeSquareSymbolMap w hw p = 0 ↔ p.val ∈ F.shiftedPolynomialIdeal w 2 := by
  constructor
  · intro hp α
    change coefficients p.val.val α ∈ F.layer (Finsupp.weight w α + 2)
    change F.squareFiltration.quotientTop.polynomialSymbolMap w
      (F.reducedSquarePolynomialMap w (F.relativeSquareLift w hw p)) = 0 at hp
    have hα := (F.squareFiltration.quotientTop.polynomialSymbolMap_eq_zero_iff w _).mp hp α
    have hd := F.reducedSquareDifference_mem_layer (Finsupp.weight w α + 1) _ hα
    change F.reducedSquareDifference
      (coefficients (map (lieQuotientMap (F.squareFiltration.layerIdeal (s + 1))).toLinearMap
        (F.relativeSquarePolynomial w hw p)) α) ∈ _ at hd
    rw [coefficients_map] at hd
    change F.reducedSquareDifference
      (lieQuotientMap (F.squareFiltration.layerIdeal (s + 1))
        (coefficients (F.relativeSquarePolynomial w hw p) α)) ∈ _ at hd
    rw [F.reducedSquareDifference_mk, F.relativeSquarePolynomial_coefficient] at hd
    simpa only [sub_zero, Nat.add_assoc] using hd
  · intro hp
    rw [F.reducedRelativeSquareSymbolMap_apply,
      (F.relativeSquareSymbolMap_eq_zero_iff w hw p).mpr hp, map_zero]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial NilpotentLieBCHGroup

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (h : σ → ℚ) (e m : L)
  (p : F.adaptedLieSubalgebra (fun _ : σ => 1))

theorem normalized_reduced_square_relative_coord
    (hzero : coefficients (normalizedShiftLog (s + 1) h (-e) (-m) p.val - p.val) 0 ∈ F.layer 2)
    (r : F.squareFiltration.adaptedLieSubalgebra (fun _ : σ => 1))
    (hf : F.squareFstPolynomialMap (fun _ => 1) r = F.normalizedShiftAdapted h (-e) (-m) p)
    (hs : F.squareSndPolynomialMap (fun _ => 1) r = p) :
    (F.reducedSquareRelativeGroupPart (fun _ => 1)
      ⟨F.squareFiltration.quotientTop.polynomialSymbolMap (fun _ => 1)
        (F.reducedSquarePolynomialMap (fun _ => 1) r)⟩).coord =
      F.reducedRelativeSquareSymbolMap (fun _ => 1) (by simp)
        ⟨F.differentiatedRelativeLog h e m p, F.differentiatedRelativeLog_mem h e m p hzero⟩ := by
  let k : F.squareFiltration.quotientTop.PolynomialSymbolGroup (fun _ : σ => 1) :=
    ⟨F.reducedRelativeSquareSymbolMap (fun _ => 1) (by simp)
      ⟨F.differentiatedRelativeLog h e m p, F.differentiatedRelativeLog_mem h e m p hzero⟩⟩
  let x : F.quotientTop.PolynomialSymbolGroup (fun _ : σ => 1) :=
    ⟨F.quotientTopSymbolMap (fun _ => 1) (F.polynomialSymbolMap (fun _ => 1) p)⟩
  have hk : F.reducedSquareSndSymbolHom (fun _ => 1) k = 1 := by
    apply NilpotentLieBCHGroup.ext
    exact F.reducedRelativeSquareSymbolMap_projection (fun _ => 1) (by simp) _
  have heq : (⟨F.squareFiltration.quotientTop.polynomialSymbolMap (fun _ => 1)
      (F.reducedSquarePolynomialMap (fun _ => 1) r)⟩ :
        F.squareFiltration.quotientTop.PolynomialSymbolGroup (fun _ : σ => 1)) =
      k * F.reducedSquareDiagonalSymbolHom (fun _ => 1) x := by
    apply NilpotentLieBCHGroup.ext
    change F.squareFiltration.quotientTop.polynomialSymbolMap (fun _ => 1)
        (F.reducedSquarePolynomialMap (fun _ => 1) r) =
      lieBCH s _ (F.reducedSquareDiagonalSymbolMap (fun _ => 1)
        (F.quotientTopSymbolMap (fun _ => 1) (F.polynomialSymbolMap (fun _ => 1) p)))
    rw [F.reducedSquareDiagonalSymbolMap_quotient]
    exact F.normalized_reduced_square_symbol_factorization h e m p hzero r hf hs
  rw [heq, F.reducedSquareRelativeGroupPart_of_factors (fun _ => 1) k x hk]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (w : σ → ℕ) (hw : ∀ i, 0 < w i)

theorem normalizedFirstCoefficientMap_ker :
    LinearMap.ker (F.normalizedFirstCoefficientMap w) =
      LinearMap.ker (F.reducedRelativeSquareSymbolMap w hw) := by
  ext p
  change F.normalizedFirstCoefficientMap w p = 0 ↔ F.reducedRelativeSquareSymbolMap w hw p = 0
  rw [F.normalizedFirstCoefficientMap_eq_zero_iff, F.reducedRelativeSquareSymbolMap_eq_zero_iff]

noncomputable def firstCoefficientRelativeRangeEquiv :
    LinearMap.range (F.normalizedFirstCoefficientMap w) ≃ₗ[ℚ]
      LinearMap.range (F.reducedRelativeSquareSymbolMap w hw) :=
  commonKernelRangeEquiv (F.normalizedFirstCoefficientMap w) (F.reducedRelativeSquareSymbolMap w hw)
    (F.normalizedFirstCoefficientMap_ker w hw)

theorem firstCoefficientRelativeRangeEquiv_apply (p : F.normalizedRelativeSubmodule w) :
    (F.firstCoefficientRelativeRangeEquiv w hw ⟨F.normalizedFirstCoefficientMap w p, ⟨p, rfl⟩⟩ :
      F.squareFiltration.quotientTop.PolynomialSymbol w) = F.reducedRelativeSquareSymbolMap w hw p :=
  commonKernelRangeEquiv_apply _ _ _ p

noncomputable def firstCoefficientRelativeEquiv :
    LinearMap.ker (F.firstCoefficientHorizontal w) ≃ₗ[ℚ]
      (F.reducedSquareSndSymbolMap w).ker :=
  (LinearEquiv.ofEq _ _ (F.normalizedFirstCoefficientMap_range w).symm).trans
    ((F.firstCoefficientRelativeRangeEquiv w hw).trans
      (LinearEquiv.ofEq _ _ (F.reducedRelativeSquareSymbolMap_range w hw)))

theorem firstCoefficientRelativeEquiv_apply (p : F.normalizedRelativeSubmodule w)
    (hp : F.normalizedFirstCoefficientMap w p ∈ LinearMap.ker (F.firstCoefficientHorizontal w)) :
    (F.firstCoefficientRelativeEquiv w hw ⟨F.normalizedFirstCoefficientMap w p, hp⟩ :
      F.squareFiltration.quotientTop.PolynomialSymbol w) = F.reducedRelativeSquareSymbolMap w hw p :=
  F.firstCoefficientRelativeRangeEquiv_apply w hw p

noncomputable def firstCoefficientRelativeMap :
    LinearMap.ker (F.firstCoefficientHorizontal w) →ₗ[ℚ]
      F.squareFiltration.quotientTop.PolynomialSymbol w :=
  (F.reducedSquareSndSymbolMap w).ker.toSubmodule.subtype.comp
    (F.firstCoefficientRelativeEquiv w hw).toLinearMap

theorem firstCoefficientRelativeMap_injective : Function.Injective (F.firstCoefficientRelativeMap w hw) :=
  Subtype.val_injective.comp (F.firstCoefficientRelativeEquiv w hw).injective

noncomputable def firstCoefficientFastSubmodule
    (U : Submodule ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w)) :
    Submodule ℚ (F.FirstCoefficientModule w) :=
  (U.comap (F.firstCoefficientRelativeMap w hw)).map (LinearMap.ker (F.firstCoefficientHorizontal w)).subtype

theorem firstCoefficientFastSubmodule_le_horizontal_ker
    (U : Submodule ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w)) :
    F.firstCoefficientFastSubmodule w hw U ≤ LinearMap.ker (F.firstCoefficientHorizontal w) := by
  rintro x ⟨y, _, rfl⟩
  exact y.property

theorem normalizedFirstCoefficientMap_mem_fast_iff
    (U : Submodule ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))
    (p : F.normalizedRelativeSubmodule w) :
    F.normalizedFirstCoefficientMap w p ∈ F.firstCoefficientFastSubmodule w hw U ↔
      F.reducedRelativeSquareSymbolMap w hw p ∈ U := by
  have hp : F.normalizedFirstCoefficientMap w p ∈ LinearMap.ker (F.firstCoefficientHorizontal w) := by
    rw [← F.normalizedFirstCoefficientMap_range w]
    exact ⟨p, rfl⟩
  constructor
  · rintro ⟨y, hy, he⟩
    have hy' : y = ⟨F.normalizedFirstCoefficientMap w p, hp⟩ := Subtype.ext he
    rw [hy'] at hy
    change (F.firstCoefficientRelativeEquiv w hw ⟨F.normalizedFirstCoefficientMap w p, hp⟩ :
      F.squareFiltration.quotientTop.PolynomialSymbol w) ∈ U at hy
    rwa [F.firstCoefficientRelativeEquiv_apply] at hy
  · intro h
    refine ⟨⟨F.normalizedFirstCoefficientMap w p, hp⟩, ?_, rfl⟩
    change (F.firstCoefficientRelativeEquiv w hw ⟨F.normalizedFirstCoefficientMap w p, hp⟩ :
      F.squareFiltration.quotientTop.PolynomialSymbol w) ∈ U
    rwa [F.firstCoefficientRelativeEquiv_apply]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1))

theorem reducedSquareRelativeGroupPart_triple_coord (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (E P R : F.squareFiltration.quotientTop.PolynomialSymbolGroup w) :
    (F.reducedSquareRelativeGroupPart w (E * P * R)).coord =
      (F.reducedSquareRelativeGroupPart w E).coord +
        (F.reducedSquareDiagonalSymbolHom w (F.reducedSquareSndSymbolHom w E) *
          F.reducedSquareRelativeGroupPart w P *
            (F.reducedSquareDiagonalSymbolHom w (F.reducedSquareSndSymbolHom w E))⁻¹).coord +
        (F.reducedSquareDiagonalSymbolHom w (F.reducedSquareSndSymbolHom w (E * P)) *
          F.reducedSquareRelativeGroupPart w R *
            (F.reducedSquareDiagonalSymbolHom w (F.reducedSquareSndSymbolHom w (E * P)))⁻¹).coord := by
  rw [F.reducedSquareRelativeGroupPart_mul_coord w hw (E * P) R,
    F.reducedSquareRelativeGroupPart_mul_coord w hw E P]

variable [Fintype σ]

theorem normalized_reduced_square_derivative_factors (h : σ → ℚ) (e m : L)
    (p : F.adaptedLieSubalgebra (fun _ : σ => 1))
    (hzero : coefficients (normalizedShiftLog (s + 1) h (-e) (-m) p.val - p.val) 0 ∈ F.layer 2)
    (r : F.squareFiltration.adaptedLieSubalgebra (fun _ : σ => 1))
    (hf : F.squareFstPolynomialMap (fun _ => 1) r = F.normalizedShiftAdapted h (-e) (-m) p)
    (hs : F.squareSndPolynomialMap (fun _ => 1) r = p)
    (E P R : F.squareFiltration.quotientTop.PolynomialSymbolGroup (fun _ : σ => 1))
    (hfactor : (⟨F.squareFiltration.quotientTop.polynomialSymbolMap (fun _ => 1)
      (F.reducedSquarePolynomialMap (fun _ => 1) r)⟩ :
        F.squareFiltration.quotientTop.PolynomialSymbolGroup (fun _ : σ => 1)) = E * P * R) :
    F.reducedRelativeSquareSymbolMap (fun _ => 1) (by simp)
        ⟨F.differentiatedRelativeLog h e m p, F.differentiatedRelativeLog_mem h e m p hzero⟩ =
      (F.reducedSquareRelativeGroupPart (fun _ => 1) E).coord +
        (F.reducedSquareDiagonalSymbolHom (fun _ => 1) (F.reducedSquareSndSymbolHom (fun _ => 1) E) *
          F.reducedSquareRelativeGroupPart (fun _ => 1) P *
            (F.reducedSquareDiagonalSymbolHom (fun _ => 1)
              (F.reducedSquareSndSymbolHom (fun _ => 1) E))⁻¹).coord +
        (F.reducedSquareDiagonalSymbolHom (fun _ => 1)
          (F.reducedSquareSndSymbolHom (fun _ => 1) (E * P)) *
          F.reducedSquareRelativeGroupPart (fun _ => 1) R *
            (F.reducedSquareDiagonalSymbolHom (fun _ => 1)
              (F.reducedSquareSndSymbolHom (fun _ => 1) (E * P)))⁻¹).coord := by
  rw [← F.normalized_reduced_square_relative_coord h e m p hzero r hf hs, hfactor]
  exact F.reducedSquareRelativeGroupPart_triple_coord (fun _ => 1) (by simp) E P R

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (w : σ → ℕ)

theorem reducedSquareDifference_mem_two
    (x : F.squareLieSubalgebra ⧸ F.squareFiltration.layerIdeal (s + 1)) :
    F.reducedSquareDifference x ∈ F.layer 2 := by
  obtain ⟨y, rfl⟩ := lieQuotientMap_surjective (F.squareFiltration.layerIdeal (s + 1)) x
  rw [F.reducedSquareDifference_mk]
  exact (F.mem_squareLieSubalgebra y.val).mp y.property

noncomputable def reducedSquareDifferenceAdapted :
    F.squareFiltration.quotientTop.adaptedLieSubalgebra w →ₗ[ℚ] F.adaptedLieSubalgebra w :=
  ((VectorPolynomial.map F.reducedSquareDifference).comp
    (F.squareFiltration.quotientTop.adaptedLieSubalgebra w).incl.toLinearMap).codRestrict
      (F.adaptedLieSubalgebra w).toSubmodule (by
        intro p α
        change coefficients (VectorPolynomial.map F.reducedSquareDifference p.val) α ∈ _
        rw [coefficients_map]
        exact F.antitone (Nat.le_succ _) (F.reducedSquareDifference_mem_layer _ _ (p.property α)))

noncomputable def reducedSquareDifferenceRelative :
    F.squareFiltration.quotientTop.adaptedLieSubalgebra w →ₗ[ℚ] F.normalizedRelativeSubmodule w :=
  (F.reducedSquareDifferenceAdapted w).codRestrict (F.normalizedRelativeSubmodule w) (by
    intro p
    constructor
    · intro α
      change coefficients (VectorPolynomial.map F.reducedSquareDifference p.val) α ∈ _
      rw [coefficients_map]
      exact F.reducedSquareDifference_mem_layer _ _ (p.property α)
    · change coefficients (VectorPolynomial.map F.reducedSquareDifference p.val) 0 ∈ F.layer 2
      rw [coefficients_map]
      exact F.reducedSquareDifference_mem_two _)

theorem reducedSquareDifferenceRelative_coefficient
    (p : F.squareFiltration.quotientTop.adaptedLieSubalgebra w) (α : σ →₀ ℕ) :
    coefficients (F.reducedSquareDifferenceRelative w p).val.val α =
      F.reducedSquareDifference (coefficients p.val α) :=
  coefficients_map F.reducedSquareDifference p.val α

noncomputable def reducedSquareCoefficientMap :
    F.squareFiltration.quotientTop.PolynomialSymbol w →ₗ[ℚ] F.FirstCoefficientModule w :=
  (F.squareFiltration.quotientTop.shiftedAdaptedIdeal w).toSubmodule.liftQ
    ((F.normalizedFirstCoefficientMap w).comp (F.reducedSquareDifferenceRelative w)) (by
      intro p hp
      apply (F.normalizedFirstCoefficientMap_eq_zero_iff w _).mpr
      intro α
      change coefficients (F.reducedSquareDifferenceRelative w p).val.val α ∈ _
      rw [F.reducedSquareDifferenceRelative_coefficient]
      exact F.reducedSquareDifference_mem_layer _ _ (hp α))

@[simp] theorem reducedSquareCoefficientMap_symbol
    (p : F.squareFiltration.quotientTop.adaptedLieSubalgebra w) :
    F.reducedSquareCoefficientMap w (F.squareFiltration.quotientTop.polynomialSymbolMap w p) =
      F.normalizedFirstCoefficientMap w (F.reducedSquareDifferenceRelative w p) := rfl

theorem reducedSquareDifferenceRelative_relative (hw : ∀ i, 0 < w i)
    (p : F.normalizedRelativeSubmodule w) :
    F.reducedSquareDifferenceRelative w
      (F.reducedSquarePolynomialMap w (F.relativeSquareLift w hw p)) = p := by
  apply Subtype.ext
  apply Subtype.ext
  apply coefficients.injective
  apply Finsupp.ext
  intro α
  rw [F.reducedSquareDifferenceRelative_coefficient]
  change F.reducedSquareDifference
    (coefficients (VectorPolynomial.map
      (lieQuotientMap (F.squareFiltration.layerIdeal (s + 1))).toLinearMap
      (F.relativeSquarePolynomial w hw p)) α) = _
  rw [coefficients_map]
  change F.reducedSquareDifference
    (lieQuotientMap (F.squareFiltration.layerIdeal (s + 1))
      (coefficients (F.relativeSquarePolynomial w hw p) α)) = _
  rw [F.reducedSquareDifference_mk, F.relativeSquarePolynomial_coefficient, sub_zero]

@[simp] theorem reducedSquareCoefficientMap_relative (hw : ∀ i, 0 < w i)
    (p : F.normalizedRelativeSubmodule w) :
    F.reducedSquareCoefficientMap w (F.reducedRelativeSquareSymbolMap w hw p) =
      F.normalizedFirstCoefficientMap w p := by
  change F.reducedSquareCoefficientMap w (F.squareFiltration.quotientTop.polynomialSymbolMap w
    (F.reducedSquarePolynomialMap w (F.relativeSquareLift w hw p))) = _
  rw [F.reducedSquareCoefficientMap_symbol, F.reducedSquareDifferenceRelative_relative]

theorem reducedSquareCoefficientMap_horizontal
    (x : F.squareFiltration.quotientTop.PolynomialSymbol w) :
    F.firstCoefficientHorizontal w (F.reducedSquareCoefficientMap w x) = 0 := by
  obtain ⟨p, rfl⟩ := F.squareFiltration.quotientTop.polynomialSymbolMap_surjective w x
  rw [F.reducedSquareCoefficientMap_symbol]
  exact (F.normalizedFirstCoefficientMap_range w).le ⟨F.reducedSquareDifferenceRelative w p, rfl⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (w : σ → ℕ) (hw : ∀ i, 0 < w i)

theorem reducedSquareCoefficientMap_relativeMap
    (x : LinearMap.ker (F.firstCoefficientHorizontal w)) :
    F.reducedSquareCoefficientMap w (F.firstCoefficientRelativeMap w hw x) = x.val := by
  have hx : x.val ∈ LinearMap.range (F.normalizedFirstCoefficientMap w) :=
    (F.normalizedFirstCoefficientMap_range w).ge x.property
  obtain ⟨p, hp⟩ := hx
  have hm : F.normalizedFirstCoefficientMap w p ∈ LinearMap.ker (F.firstCoefficientHorizontal w) :=
    (F.normalizedFirstCoefficientMap_range w).le ⟨p, rfl⟩
  have he : x = ⟨F.normalizedFirstCoefficientMap w p, hm⟩ := Subtype.ext hp.symm
  rw [he]
  change F.reducedSquareCoefficientMap w
    (F.firstCoefficientRelativeEquiv w hw ⟨F.normalizedFirstCoefficientMap w p, hm⟩).val = _
  rw [F.firstCoefficientRelativeEquiv_apply, F.reducedSquareCoefficientMap_relative]

theorem firstCoefficientRelativeMap_coefficientMap
    (x : F.squareFiltration.quotientTop.PolynomialSymbol w)
    (hx : x ∈ (F.reducedSquareSndSymbolMap w).ker) :
    F.firstCoefficientRelativeMap w hw
      ⟨F.reducedSquareCoefficientMap w x, F.reducedSquareCoefficientMap_horizontal w x⟩ = x := by
  have hx' : x ∈ LinearMap.range (F.reducedRelativeSquareSymbolMap w hw) :=
    (F.reducedRelativeSquareSymbolMap_range w hw).ge hx
  obtain ⟨p, rfl⟩ := hx'
  have hm : F.normalizedFirstCoefficientMap w p ∈ LinearMap.ker (F.firstCoefficientHorizontal w) :=
    (F.normalizedFirstCoefficientMap_range w).le ⟨p, rfl⟩
  have he : (⟨F.reducedSquareCoefficientMap w (F.reducedRelativeSquareSymbolMap w hw p),
      F.reducedSquareCoefficientMap_horizontal w _⟩ : LinearMap.ker (F.firstCoefficientHorizontal w)) =
      ⟨F.normalizedFirstCoefficientMap w p, hm⟩ :=
    Subtype.ext (F.reducedSquareCoefficientMap_relative w hw p)
  exact (congrArg (F.firstCoefficientRelativeMap w hw) he).trans
    (F.firstCoefficientRelativeEquiv_apply w hw p hm)

theorem firstCoefficientFastSubmodule_eq_image
    (U : Submodule ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w)) :
    F.firstCoefficientFastSubmodule w hw U =
      (U ⊓ (F.reducedSquareSndSymbolMap w).ker.toSubmodule).map (F.reducedSquareCoefficientMap w) := by
  apply le_antisymm
  · rintro y ⟨x, hx, rfl⟩
    refine ⟨F.firstCoefficientRelativeMap w hw x, ⟨hx, ?_⟩,
      F.reducedSquareCoefficientMap_relativeMap w hw x⟩
    exact (F.firstCoefficientRelativeEquiv w hw x).property
  · rintro y ⟨x, hx, rfl⟩
    refine ⟨⟨F.reducedSquareCoefficientMap w x, F.reducedSquareCoefficientMap_horizontal w x⟩, ?_, rfl⟩
    change F.firstCoefficientRelativeMap w hw
      ⟨F.reducedSquareCoefficientMap w x, F.reducedSquareCoefficientMap_horizontal w x⟩ ∈ U
    rw [F.firstCoefficientRelativeMap_coefficientMap w hw x hx.2]
    exact hx.1

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RealProjectedCoefficientLift
noncomputable section
namespace OAI

section

namespace Erdos3

theorem lieTreeEval_hom {I L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] (φ : L →ₗ⁅ℚ⁆ M) (v : I → L) (a : FreeMagma I) :
    lieTreeEval (fun i => φ (v i)) a = φ (lieTreeEval v a) := by
  induction a using FreeMagma.rec with
  | of i => rfl
  | mul a b ha hb =>
    simp only [lieTreeEval, ha, hb, LieHom.map_lie]

namespace DegreeRankLieFiltration

variable {I L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s r : ℕ} (F : DegreeRankLieFiltration L s r) (P : DegreeRankLieFiltration M s r)
  (φ : M →ₗ⁅ℚ⁆ (Fin 4 → L))
  (hφ : ∀ d x, x ∈ P.layer d 1 → ∀ k, φ x k ∈ F.layer d 1)

def horizontalProjectionMap (d : ℕ) : P.layer d 1 →ₗ[ℚ] (Fin 4 → F.HigherHorizontal d) :=
  (F.fourHorizontalMap d).comp
    (((φ : M →ₗ[ℚ] (Fin 4 → L)).comp (P.layer d 1).subtype).codRestrict
      (F.fourHorizontalLayer d)
      (fun x => (F.mem_fourHorizontalLayer d (φ x.val)).mpr (hφ d x.val x.property)))

def horizontalProjectionImage (K : LieSubalgebra ℚ M) (d : ℕ) :
    Submodule ℚ (Fin 4 → F.HigherHorizontal d) :=
  (K.toSubmodule.comap (P.layer d 1).subtype).map (F.horizontalProjectionMap P φ hφ d)

theorem mem_horizontalProjectionImage (K : LieSubalgebra ℚ M) (d : ℕ)
    (v : Fin 4 → F.HigherHorizontal d) :
    v ∈ F.horizontalProjectionImage P φ hφ K d ↔
      ∃ w : P.layer d 1, w.val ∈ K ∧ F.horizontalProjectionMap P φ hφ d w = v := Iff.rfl

theorem horizontalProjectionImage_frequency {E : Type*} [AddCommGroup E] [Module ℚ E]
    (K : LieSubalgebra ℚ M) (η : L →ₗ[ℚ] E)
    (hK : ∀ x ∈ K, x ∈ P.layer s r →
      η (φ x 0) + η (φ x 1) - η (φ x 2) - η (φ x 3) = 0)
    (d : I → ℕ) (a : FreeMagma I) (hd : lieTreeWeight d a = s) (hr : a.length = r)
    (v : ∀ i, Fin 4 → F.HigherHorizontal (d i))
    (hv : ∀ i, v i ∈ F.horizontalProjectionImage P φ hφ K (d i)) :
    η (F.horizontalTreeValue d a (fun i => v i 0)) +
      η (F.horizontalTreeValue d a (fun i => v i 1)) -
      η (F.horizontalTreeValue d a (fun i => v i 2)) -
      η (F.horizontalTreeValue d a (fun i => v i 3)) = 0 := by
  classical
  have hlift (i : I) := (F.mem_horizontalProjectionImage P φ hφ K (d i) (v i)).mp (hv i)
  choose w hwK hwm using hlift
  let u (i : I) : M := (w i).val
  let lifted (k : Fin 4) (i : I) : F.layer (d i) 1 := ⟨φ (u i) k, hφ (d i) (u i) (w i).property k⟩
  have hmap (k : Fin 4) :
      (fun i => F.higherHorizontalMk (d i) (lifted k i)) = (fun i => v i k) := by
    funext i
    exact congrFun (hwm i) k
  have hvalue (k : Fin 4) : F.horizontalTreeValue d a (fun i => v i k) = φ (lieTreeEval u a) k := by
    rw [← hmap k]
    calc
      _ = lieTreeEval (fun i => φ (u i) k) a := F.horizontalTreeValue_mk d a hd hr (lifted k)
      _ = lieTreeEval (fun i => φ (u i)) a k := (lieTreeEval_pi _ a k).symm
      _ = _ := congrFun (lieTreeEval_hom φ u a) k
  have htree : lieTreeEval u a ∈ K := by
    have hmem (t : FreeMagma I) : lieTreeEval u t ∈ K := by
      induction t using FreeMagma.rec with
      | of i => exact hwK i
      | mul a b ha hb => exact K.lie_mem ha hb
    exact hmem a
  have htop : lieTreeEval u a ∈ P.layer s r := by
    simpa only [hd, hr] using P.lieTreeEval_mem_length u d (fun i => (w i).property) a
  rw [hvalue 0, hvalue 1, hvalue 2, hvalue 3]
  exact hK _ htree htop

end DegreeRankLieFiltration

end Erdos3

end

section

namespace Erdos3.DegreeRankLieFiltration

variable {I L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s r : ℕ} (F : DegreeRankLieFiltration L s r) (A : ℕ → Submodule ℚ M)
  (φ : M →ₗ⁅ℚ⁆ (Fin 4 → L))
  (hφ : ∀ d x, x ∈ A d → ∀ k, φ x k ∈ F.layer d 1)

def layerHorizontalMap (d : ℕ) : A d →ₗ[ℚ] (Fin 4 → F.HigherHorizontal d) :=
  (F.fourHorizontalMap d).comp
    (((φ : M →ₗ[ℚ] (Fin 4 → L)).comp (A d).subtype).codRestrict
      (F.fourHorizontalLayer d)
      (fun x => (F.mem_fourHorizontalLayer d (φ x.val)).mpr (hφ d x.val x.property)))

def layerHorizontalImage (d : ℕ) : Submodule ℚ (Fin 4 → F.HigherHorizontal d) :=
  LinearMap.range (F.layerHorizontalMap A φ hφ d)

theorem mem_layerHorizontalImage (d : ℕ) (v : Fin 4 → F.HigherHorizontal d) :
    v ∈ F.layerHorizontalImage A φ hφ d ↔
      ∃ w : A d, F.layerHorizontalMap A φ hφ d w = v := Iff.rfl

theorem layerHorizontalImage_frequency {E : Type*} [AddCommGroup E] [Module ℚ E]
    (η : L →ₗ[ℚ] E) (d : I → ℕ) (a : FreeMagma I)
    (hd : lieTreeWeight d a = s) (hr : a.length = r)
    (hker : ∀ u : I → M, (∀ i, u i ∈ A (d i)) →
      η (φ (lieTreeEval u a) 0) + η (φ (lieTreeEval u a) 1) -
        η (φ (lieTreeEval u a) 2) - η (φ (lieTreeEval u a) 3) = 0)
    (v : ∀ i, Fin 4 → F.HigherHorizontal (d i))
    (hv : ∀ i, v i ∈ F.layerHorizontalImage A φ hφ (d i)) :
    η (F.horizontalTreeValue d a (fun i => v i 0)) +
      η (F.horizontalTreeValue d a (fun i => v i 1)) -
      η (F.horizontalTreeValue d a (fun i => v i 2)) -
      η (F.horizontalTreeValue d a (fun i => v i 3)) = 0 := by
  classical
  have hlift (i : I) := (F.mem_layerHorizontalImage A φ hφ (d i) (v i)).mp (hv i)
  choose w hw using hlift
  let u (i : I) : M := (w i).val
  let lifted (k : Fin 4) (i : I) : F.layer (d i) 1 :=
    ⟨φ (u i) k, hφ (d i) (u i) (w i).property k⟩
  have hmap (k : Fin 4) :
      (fun i => F.higherHorizontalMk (d i) (lifted k i)) = (fun i => v i k) := by
    funext i
    exact congrFun (hw i) k
  have hvalue (k : Fin 4) : F.horizontalTreeValue d a (fun i => v i k) = φ (lieTreeEval u a) k := by
    rw [← hmap k]
    calc
      _ = lieTreeEval (fun i => φ (u i) k) a := F.horizontalTreeValue_mk d a hd hr (lifted k)
      _ = lieTreeEval (fun i => φ (u i)) a k := (lieTreeEval_pi _ a k).symm
      _ = _ := congrFun (lieTreeEval_hom φ u a) k
  rw [hvalue 0, hvalue 1, hvalue 2, hvalue 3]
  exact hker u (fun i => (w i).property)

end Erdos3.DegreeRankLieFiltration

end

section

namespace Erdos3.DegreeRankLieFiltration

variable {I L M E : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [AddCommGroup E] [Module ℚ E] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (P : DegreeRankLieFiltration M s r)
  (φ : M →ₗ⁅ℚ⁆ (Fin 4 → L))
  (hφ : ∀ d x, x ∈ P.layer d 1 → ∀ k, φ x k ∈ F.layer d 1)

theorem projected_sunflower_bracket
    (K : LieSubalgebra ℚ M) (η : L →ₗ[ℚ] E)
    (hK : ∀ x ∈ K, x ∈ P.layer s r →
      η (φ x 0) + η (φ x 1) - η (φ x 2) - η (φ x 3) = 0)
    (d : I → ℕ) (a : FreeMagma I) (hd : lieTreeWeight d a = s) (hr : a.length = r)
    (v : ∀ i, F.HigherHorizontal (d i))
    (hv : ∀ i, v i ∈ fourFirstProjection (F.horizontalProjectionImage P φ hφ K (d i)))
    (i j : I) (hij : i ≠ j) (hi : i ∈ lieTreeSupport a) (hj : j ∈ lieTreeSupport a)
    (hvi : v i ∈ fourDependentProjection (F.horizontalProjectionImage P φ hφ K (d i)))
    (hvj : v j ∈ fourDependentProjection (F.horizontalProjectionImage P φ hφ K (d j))) :
    η (F.horizontalTreeValue d a v) = 0 :=
  four_dependent_inputs_vanish (lieTreeSupport a) (F.horizontalTreeValue d a)
    (fun u k hk hu => F.horizontalTreeValue_zero_of_leaf d a u (i := k) hk hu)
    η (map_zero η) (fun k => F.horizontalProjectionImage P φ hφ K (d k))
    (F.horizontalProjectionImage_frequency P φ hφ K η hK d a hd hr) v hv i j hij hi hj hvi hvj

theorem projected_sunflower_representatives
    (K : LieSubalgebra ℚ M) (η : L →ₗ[ℚ] E)
    (hK : ∀ x ∈ K, x ∈ P.layer s r →
      η (φ x 0) + η (φ x 1) - η (φ x 2) - η (φ x 3) = 0)
    (d : I → ℕ) (a : FreeMagma I) (hd : lieTreeWeight d a = s) (hr : a.length = r)
    (v : ∀ i, F.layer (d i) 1)
    (hv : ∀ i, F.higherHorizontalMk (d i) (v i) ∈
      fourFirstProjection (F.horizontalProjectionImage P φ hφ K (d i)))
    (i j : I) (hij : i ≠ j) (hi : i ∈ lieTreeSupport a) (hj : j ∈ lieTreeSupport a)
    (hvi : F.higherHorizontalMk (d i) (v i) ∈
      fourDependentProjection (F.horizontalProjectionImage P φ hφ K (d i)))
    (hvj : F.higherHorizontalMk (d j) (v j) ∈
      fourDependentProjection (F.horizontalProjectionImage P φ hφ K (d j))) :
    η (lieTreeEval (fun i => (v i).val) a) = 0 := by
  have h := F.projected_sunflower_bracket P φ hφ K η hK d a hd hr
    (fun k => F.higherHorizontalMk (d k) (v k)) hv i j hij hi hj hvi hvj
  rwa [F.horizontalTreeValue_mk d a hd hr v] at h

end Erdos3.DegreeRankLieFiltration

end

section

namespace Erdos3.DegreeRankLieFiltration

variable {I L M E : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [AddCommGroup E] [Module ℚ E] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (A : ℕ → Submodule ℚ M)
  (φ : M →ₗ⁅ℚ⁆ (Fin 4 → L))
  (hφ : ∀ d x, x ∈ A d → ∀ k, φ x k ∈ F.layer d 1)

theorem layer_sunflower_bracket (η : L →ₗ[ℚ] E) (d : I → ℕ) (a : FreeMagma I)
    (hd : lieTreeWeight d a = s) (hr : a.length = r)
    (hker : ∀ u : I → M, (∀ i, u i ∈ A (d i)) →
      η (φ (lieTreeEval u a) 0) + η (φ (lieTreeEval u a) 1) -
        η (φ (lieTreeEval u a) 2) - η (φ (lieTreeEval u a) 3) = 0)
    (v : ∀ i, F.HigherHorizontal (d i))
    (hv : ∀ i, v i ∈ fourFirstProjection (F.layerHorizontalImage A φ hφ (d i)))
    (i j : I) (hij : i ≠ j) (hi : i ∈ lieTreeSupport a) (hj : j ∈ lieTreeSupport a)
    (hvi : v i ∈ fourDependentProjection (F.layerHorizontalImage A φ hφ (d i)))
    (hvj : v j ∈ fourDependentProjection (F.layerHorizontalImage A φ hφ (d j))) :
    η (F.horizontalTreeValue d a v) = 0 :=
  four_dependent_inputs_vanish (lieTreeSupport a) (F.horizontalTreeValue d a)
    (fun u k hk hu => F.horizontalTreeValue_zero_of_leaf d a u (i := k) hk hu)
    η (map_zero η) (fun k => F.layerHorizontalImage A φ hφ (d k))
    (F.layerHorizontalImage_frequency A φ hφ η d a hd hr hker) v hv i j hij hi hj hvi hvj

theorem layer_sunflower_representatives (η : L →ₗ[ℚ] E) (d : I → ℕ) (a : FreeMagma I)
    (hd : lieTreeWeight d a = s) (hr : a.length = r)
    (hker : ∀ u : I → M, (∀ i, u i ∈ A (d i)) →
      η (φ (lieTreeEval u a) 0) + η (φ (lieTreeEval u a) 1) -
        η (φ (lieTreeEval u a) 2) - η (φ (lieTreeEval u a) 3) = 0)
    (v : ∀ i, F.layer (d i) 1)
    (hv : ∀ i, F.higherHorizontalMk (d i) (v i) ∈
      fourFirstProjection (F.layerHorizontalImage A φ hφ (d i)))
    (i j : I) (hij : i ≠ j) (hi : i ∈ lieTreeSupport a) (hj : j ∈ lieTreeSupport a)
    (hvi : F.higherHorizontalMk (d i) (v i) ∈
      fourDependentProjection (F.layerHorizontalImage A φ hφ (d i)))
    (hvj : F.higherHorizontalMk (d j) (v j) ∈
      fourDependentProjection (F.layerHorizontalImage A φ hφ (d j))) :
    η (lieTreeEval (fun i => (v i).val) a) = 0 := by
  have h := F.layer_sunflower_bracket A φ hφ η d a hd hr hker
    (fun k => F.higherHorizontalMk (d k) (v k)) hv i j hij hi hj hvi hvj
  rwa [F.horizontalTreeValue_mk d a hd hr v] at h

end Erdos3.DegreeRankLieFiltration

end

section

namespace Erdos3.DegreeRankLieFiltration

open VectorPolynomial

variable {σ L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s t r : ℕ} (G : DegreeRankLieFiltration L s r) (F : NilpotentLieFiltration M t)
  (φ : M →ₗ⁅ℚ⁆ (Fin 4 → L))
  (hφ : ∀ d x, x ∈ F.layer d → ∀ k, φ x k ∈ G.layer d 1)

include hφ in
theorem projectedComponent_mem_layer (k : Fin 4) (d : ℕ) (x : M) (hx : x ∈ F.layer d) :
    ((liePiEval k).comp φ) x ∈ G.associatedDegree.layer d := by
  change φ x k ∈ G.layer d 0
  rw [G.rank_zero_eq_one]
  exact hφ d x hx k

noncomputable def projectedComponentSymbolMap (w : σ → ℕ) (k : Fin 4) :
    F.PolynomialSymbol w →ₗ⁅ℚ⁆ G.associatedDegree.PolynomialSymbol w :=
  F.filteredPolynomialSymbolMap G.associatedDegree ((liePiEval k).comp φ)
    (G.projectedComponent_mem_layer F φ hφ k) w

noncomputable def projectedHorizontalSymbolCoefficient (w : σ → ℕ) (α : σ →₀ ℕ) :
    F.PolynomialSymbol w →ₗ[ℚ] (Fin 4 → G.HigherHorizontal (Finsupp.weight w α)) :=
  LinearMap.pi (fun k => (G.higherHorizontalSymbolCoefficient w α).comp
    (G.projectedComponentSymbolMap F φ hφ w k).toLinearMap)

theorem projectedHorizontalSymbolCoefficient_symbol (w : σ → ℕ) (α : σ →₀ ℕ)
    (p : F.adaptedLieSubalgebra w) :
    G.projectedHorizontalSymbolCoefficient F φ hφ w α (F.polynomialSymbolMap w p) =
      G.layerHorizontalMap F.layer φ hφ (Finsupp.weight w α)
        ⟨coefficients p.val α, p.property α⟩ := by
  funext k
  change G.higherHorizontalSymbolCoefficient w α
    (F.filteredPolynomialSymbolMap G.associatedDegree ((liePiEval k).comp φ)
      (G.projectedComponent_mem_layer F φ hφ k) w (F.polynomialSymbolMap w p)) = _
  rw [F.filteredPolynomialSymbolMap_symbol, G.higherHorizontalSymbolCoefficient_map]
  apply congrArg (G.higherHorizontalMk (Finsupp.weight w α))
  apply Subtype.ext
  exact F.filteredPolynomialMap_coefficient G.associatedDegree ((liePiEval k).comp φ)
    (G.projectedComponent_mem_layer F φ hφ k) w p α

theorem projectedHorizontalSymbolCoefficient_lie (w : σ → ℕ) (α : σ →₀ ℕ)
    (x y : F.PolynomialSymbol w) :
    G.projectedHorizontalSymbolCoefficient F φ hφ w α ⁅x, y⁆ = 0 := by
  funext k
  change G.higherHorizontalSymbolCoefficient w α
    ((G.projectedComponentSymbolMap F φ hφ w k) ⁅x, y⁆) = 0
  rw [LieHom.map_lie]
  exact G.higherHorizontalSymbolCoefficient_lie w α _ _

end Erdos3.DegreeRankLieFiltration

end

section

namespace Erdos3.DegreeRankLieFiltration

open scoped TensorProduct

variable {σ L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s t r : ℕ} (G : DegreeRankLieFiltration L s r) (F : NilpotentLieFiltration M t)
  (φ : M →ₗ⁅ℚ⁆ (Fin 4 → L))
  (hφ : ∀ d x, x ∈ F.layer d → ∀ k, φ x k ∈ G.layer d 1)

noncomputable def realProjectedHorizontalSymbolHom (ht : 1 ≤ t) (w : σ → ℕ) (α : σ →₀ ℕ) :
    F.RealPolynomialSymbolGroup w →*
      Multiplicative (ℝ ⊗[ℚ] (Fin 4 → G.HigherHorizontal (Finsupp.weight w α))) where
  toFun X := Multiplicative.ofAdd
    ((G.projectedHorizontalSymbolCoefficient F φ hφ w α).baseChange ℝ X.coord)
  map_one' := by
    change Multiplicative.ofAdd ((G.projectedHorizontalSymbolCoefficient F φ hφ w α).baseChange ℝ 0) = 1
    rw [map_zero]
    rfl
  map_mul' X Y := by
    change Multiplicative.ofAdd ((G.projectedHorizontalSymbolCoefficient F φ hφ w α).baseChange ℝ
      (lieBCH t X.coord Y.coord)) = Multiplicative.ofAdd
        ((G.projectedHorizontalSymbolCoefficient F φ hφ w α).baseChange ℝ X.coord +
          (G.projectedHorizontalSymbolCoefficient F φ hφ w α).baseChange ℝ Y.coord)
    exact congrArg Multiplicative.ofAdd (linearMap_baseChange_lieBCH_eq_add
      (G.projectedHorizontalSymbolCoefficient F φ hφ w α)
      (G.projectedHorizontalSymbolCoefficient_lie F φ hφ w α) ht X.coord Y.coord)

@[simp] theorem realProjectedHorizontalSymbolHom_apply (ht : 1 ≤ t) (w : σ → ℕ) (α : σ →₀ ℕ)
    (X : F.RealPolynomialSymbolGroup w) :
    Multiplicative.toAdd (G.realProjectedHorizontalSymbolHom F φ hφ ht w α X) =
      (G.projectedHorizontalSymbolCoefficient F φ hφ w α).baseChange ℝ X.coord := rfl

theorem real_projectedHorizontalSymbolCoefficient_component (w : σ → ℕ) (α : σ →₀ ℕ)
    (x : ℝ ⊗[ℚ] F.PolynomialSymbol w) (k : Fin 4) :
    (LinearMap.proj k : (Fin 4 → G.HigherHorizontal (Finsupp.weight w α)) →ₗ[ℚ]
      G.HigherHorizontal (Finsupp.weight w α)).baseChange ℝ
        ((G.projectedHorizontalSymbolCoefficient F φ hφ w α).baseChange ℝ x) =
      (G.higherHorizontalSymbolCoefficient w α).baseChange ℝ
        ((G.projectedComponentSymbolMap F φ hφ w k).toLinearMap.baseChange ℝ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x => simp only [LinearMap.baseChange_tmul]; rfl
  | add x y hx hy => simp only [map_add, hx, hy]

end Erdos3.DegreeRankLieFiltration

end

section

namespace Erdos3.DegreeRankLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s t r : ℕ} (G : DegreeRankLieFiltration L s r)

noncomputable def realFourHorizontalMap (d : ℕ) :
    (G.fourHorizontalLayer d).baseChange ℝ →ₗ[ℝ]
      ℝ ⊗[ℚ] (Fin 4 → G.HigherHorizontal d) :=
  ((G.fourHorizontalMap d).baseChange ℝ).comp
    (realificationSubmoduleEquiv (G.fourHorizontalLayer d)).symm.toLinearMap

@[simp] theorem realFourHorizontalMap_baseChange (d : ℕ)
    (v : ℝ ⊗[ℚ] G.fourHorizontalLayer d) :
    G.realFourHorizontalMap d (realificationSubmoduleEquiv (G.fourHorizontalLayer d) v) =
      (G.fourHorizontalMap d).baseChange ℝ v := by
  exact congrArg ((G.fourHorizontalMap d).baseChange ℝ)
    ((realificationSubmoduleEquiv (G.fourHorizontalLayer d)).symm_apply_apply v)

variable (F : NilpotentLieFiltration M t) (φ : M →ₗ⁅ℚ⁆ (Fin 4 → L))
  (hφ : ∀ d x, x ∈ F.layer d → ∀ k, φ x k ∈ G.layer d 1)

noncomputable def projectedLayerCoefficient (w : σ → ℕ) (α : σ →₀ ℕ) :
    F.adaptedLieSubalgebra w →ₗ[ℚ] G.fourHorizontalLayer (Finsupp.weight w α) :=
  (φ.toLinearMap.comp (F.adaptedCoefficientMap w α)).codRestrict
    (G.fourHorizontalLayer (Finsupp.weight w α))
    (fun p => (G.mem_fourHorizontalLayer _ _).mpr (hφ _ _ (p.property α)))

@[simp] theorem projectedLayerCoefficient_coe (w : σ → ℕ) (α : σ →₀ ℕ)
    (p : F.adaptedLieSubalgebra w) :
    (G.projectedLayerCoefficient F φ hφ w α p : Fin 4 → L) = φ (coefficients p.val α) := rfl

theorem projectedLayerCoefficient_horizontal (w : σ → ℕ) (α : σ →₀ ℕ)
    (p : F.adaptedLieSubalgebra w) :
    G.fourHorizontalMap (Finsupp.weight w α) (G.projectedLayerCoefficient F φ hφ w α p) =
      G.projectedHorizontalSymbolCoefficient F φ hφ w α (F.polynomialSymbolMap w p) := by
  rw [G.projectedHorizontalSymbolCoefficient_symbol]
  rfl

theorem projectedLayerCoefficient_tensor_coe (w : σ → ℕ) (α : σ →₀ ℕ)
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra w) :
    (G.fourHorizontalLayer (Finsupp.weight w α)).subtype.baseChange ℝ
        ((G.projectedLayerCoefficient F φ hφ w α).baseChange ℝ x) =
      φ.toLinearMap.baseChange ℝ (coefficients (F.realAdaptedPolynomialMap w x) α) := by
  induction x using TensorProduct.inductionOn with
  | tmul a p =>
    simp only [LinearMap.baseChange_tmul, G.projectedLayerCoefficient_coe,
      F.realAdaptedPolynomialMap_coefficient_tmul, Submodule.subtype_apply]
    rfl
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

theorem projectedLayerCoefficient_tensor_horizontal (w : σ → ℕ) (α : σ →₀ ℕ)
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra w) :
    (G.fourHorizontalMap (Finsupp.weight w α)).baseChange ℝ
        ((G.projectedLayerCoefficient F φ hφ w α).baseChange ℝ x) =
      (G.projectedHorizontalSymbolCoefficient F φ hφ w α).baseChange ℝ
        (F.realExtendedSymbolMap w x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a p =>
    change (G.fourHorizontalMap (Finsupp.weight w α)).baseChange ℝ
      ((G.projectedLayerCoefficient F φ hφ w α).baseChange ℝ (a ⊗ₜ[ℚ] p)) =
        (G.projectedHorizontalSymbolCoefficient F φ hφ w α).baseChange ℝ
          (a ⊗ₜ[ℚ] F.polynomialSymbolMap w p)
    simp only [LinearMap.baseChange_tmul, G.projectedLayerCoefficient_horizontal]
  | add x y hx hy => simp only [map_add, hx, hy]

variable (b : Basis ι ℚ M) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

include hφ hF in
theorem real_projectedCoefficient_mem (w : σ → ℕ) (α : σ →₀ ℕ)
    (p : F.realification.adaptedLieSubalgebra w) :
    φ.toLinearMap.baseChange ℝ (coefficients p.val α) ∈
      (G.fourHorizontalLayer (Finsupp.weight w α)).baseChange ℝ := by
  obtain ⟨x, rfl⟩ := F.realAdaptedPolynomialTensor_surjective w b ω hF p
  rw [F.realAdaptedPolynomialTensor_coe, ← G.projectedLayerCoefficient_tensor_coe F φ hφ]
  exact (realificationSubmoduleEquiv (G.fourHorizontalLayer (Finsupp.weight w α))
    ((G.projectedLayerCoefficient F φ hφ w α).baseChange ℝ x)).property

theorem real_projectedCoefficient_horizontal (w : σ → ℕ) (α : σ →₀ ℕ)
    (p : F.realification.adaptedLieSubalgebra w)
    (v : (G.fourHorizontalLayer (Finsupp.weight w α)).baseChange ℝ)
    (hv : v.val = φ.toLinearMap.baseChange ℝ (coefficients p.val α)) :
    G.realFourHorizontalMap (Finsupp.weight w α) v =
      (G.projectedHorizontalSymbolCoefficient F φ hφ w α).baseChange ℝ
        (F.realPolynomialSymbolMap b ω hF w p) := by
  obtain ⟨x, rfl⟩ := F.realAdaptedPolynomialTensor_surjective w b ω hF p
  have heq : v = realificationSubmoduleEquiv (G.fourHorizontalLayer (Finsupp.weight w α))
      ((G.projectedLayerCoefficient F φ hφ w α).baseChange ℝ x) := by
    apply Subtype.ext
    exact hv.trans (G.projectedLayerCoefficient_tensor_coe F φ hφ w α x).symm
  rw [heq, G.realFourHorizontalMap_baseChange, G.projectedLayerCoefficient_tensor_horizontal]
  change _ = (G.projectedHorizontalSymbolCoefficient F φ hφ w α).baseChange ℝ
    (F.realSymbolOfPolynomial b ω hF w (F.realAdaptedPolynomialMap w x))
  rw [F.realSymbolOfPolynomial_realAdaptedPolynomialMap]

end Erdos3.DegreeRankLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.CurrentBracketInductionStep
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped TensorProduct

section General

variable {R L ι : Type*} [Field R] [LieRing L] [LieAlgebra R L]

def BasisHomogeneousBrackets (b : Basis ι R L) (w : ι → ℕ) : Prop :=
  ∀ i j k, w k ≠ w i + w j → b.repr ⁅b i, b j⁆ k = 0

theorem BasisHomogeneousBrackets.lie_mem_span (b : Basis ι R L) (w : ι → ℕ)
    (hb : BasisHomogeneousBrackets b w) {i j : ℕ} {x y : L}
    (hx : x ∈ Submodule.span R (b '' {k | w k = i}))
    (hy : y ∈ Submodule.span R (b '' {k | w k = j})) :
    ⁅x, y⁆ ∈ Submodule.span R (b '' {k | w k = i + j}) := by
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨c, hc, rfl⟩ := hy
    change w a = i at ha
    change w c = j at hc
    apply (basis_mem_span_image_iff b _ _).mpr
    intro k hk
    change w k ≠ i + j at hk
    exact hb a c k (by simpa only [ha, hc] using hk)
  | zero_left y _ => rw [zero_lie]; exact Submodule.zero_mem _
  | zero_right x _ => rw [lie_zero]; exact Submodule.zero_mem _
  | add_left x y z _ _ _ hx hy => rw [add_lie]; exact Submodule.add_mem _ hx hy
  | add_right x y z _ _ _ hx hy => rw [lie_add]; exact Submodule.add_mem _ hx hy
  | smul_left r x y _ _ h => rw [smul_lie]; exact Submodule.smul_mem _ r h
  | smul_right r x y _ _ h => rw [lie_smul]; exact Submodule.smul_mem _ r h

theorem BasisHomogeneousBrackets.projection_lie (b : Basis ι R L) (w : ι → ℕ)
    (hb : BasisHomogeneousBrackets b w) {i j : ℕ} {x y : L}
    (hx : basisGradeProjection b w i x = x) (hy : basisGradeProjection b w j y = y) :
    basisGradeProjection b w (i + j) ⁅x, y⁆ = ⁅x, y⁆ := by
  apply basisCoordinateProjection_eq_self
  apply hb.lie_mem_span b w
  · rw [← hx]
    exact basisCoordinateProjection_mem_span b _ _
  · rw [← hy]
    exact basisCoordinateProjection_mem_span b _ _

end General

theorem BasisHomogeneousBrackets.baseChange {L ι : Type*} [LieRing L] [LieAlgebra ℚ L]
    (b : Basis ι ℚ L) (w : ι → ℕ) (hb : BasisHomogeneousBrackets b w) :
    BasisHomogeneousBrackets (b.baseChange ℝ) w := by
  intro i j k hk
  rw [Basis.baseChange_apply, Basis.baseChange_apply,
    LieAlgebra.ExtendScalars.bracket_tmul, one_mul, Basis.baseChange_repr_tmul, hb i j k hk]
  exact zero_smul ℚ (1 : ℝ)

namespace NilpotentLieFiltration

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (w : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ w i}))

theorem associatedGradedBasis_homogeneous_brackets :
    BasisHomogeneousBrackets (F.associatedGradedBasis b w hlayers) w := by
  intro i j k hk
  rw [F.associatedGradedBasis_bracket b w hlayers, ite_eq_right (Ne.symm hk)]

theorem realAssociatedGradedBasis_homogeneous_brackets :
    BasisHomogeneousBrackets ((F.associatedGradedBasis b w hlayers).baseChange ℝ) w :=
  (F.associatedGradedBasis_homogeneous_brackets b w hlayers).baseChange _ _

end NilpotentLieFiltration
end Erdos3

end

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial Module

variable {σ : Type*} [Fintype σ]

@[simp] theorem weightedBasis_inl_base [DecidableEq σ] (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
    (i : σ) : (weightedBasis w d hw (Sum.inl i)).val.base = Pi.single i 1 := by
  classical
  unfold weightedBasis
  erw [Basis.map_apply]
  rw [Basis.prod_apply]
  simp [weightedCoordinatesEquiv]
  rfl

@[simp] theorem weightedBasis_inl_polynomial (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (i : σ) :
    (weightedBasis w d hw (Sum.inl i)).val.polynomial = 0 := by
  unfold weightedBasis
  erw [Basis.map_apply]
  rw [Basis.prod_apply]
  simp [weightedCoordinatesEquiv]
  rfl

@[simp] theorem weightedBasis_inr_base (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
    (a : {a : σ →₀ ℕ | Finsupp.weight w a < d}) :
    (weightedBasis w d hw (Sum.inr a)).val.base = 0 := by
  unfold weightedBasis
  erw [Basis.map_apply]
  rw [Basis.prod_apply]
  simp [weightedCoordinatesEquiv]
  rfl

@[simp] theorem weightedBasis_inr_polynomial (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (a : {a : σ →₀ ℕ | Finsupp.weight w a < d}) :
    (weightedBasis w d hw (Sum.inr a)).val.polynomial = monomial a.val 1 := by
  classical
  apply MvPolynomial.ext
  intro t
  by_cases ht : Finsupp.weight w t < d
  · rw [← weightedBasis_repr_inr w d hw _ ⟨t, ht⟩]
    simp [Basis.repr_self, Finsupp.single_apply, coeff_monomial, Subtype.ext_iff]
  · have hcoeff : (weightedBasis w d hw (Sum.inr a)).val.polynomial.coeff t = 0 := by
      by_contra hn
      have hh := (weightedBasis w d hw (Sum.inr a)).property.2 (mem_support_iff.mpr hn)
      change Finsupp.weight w t + 1 ≤ d at hh
      omega
    rw [hcoeff, coeff_monomial]
    have hne : a.val ≠ t := by
      intro he
      exact ht (he ▸ a.property)
    simp [hne]

private theorem single_direction_derivative [DecidableEq σ] (i : σ)
    (P : MvPolynomial σ ℚ) : scalarDirectionalDerivative (Pi.single i 1) P = pderiv i P := by
  classical
  simp [scalarDirectionalDerivative_apply, Pi.single_apply]

omit [Fintype σ] in
private theorem coeff_pderiv_monomial_grade (w : σ → ℕ) (d : ℕ)
    (i : σ) (a c : {a : σ →₀ ℕ | Finsupp.weight w a < d})
    (h : d - Finsupp.weight w c.val ≠ w i + (d - Finsupp.weight w a.val)) :
    (pderiv i (monomial a.val (1 : ℚ))).coeff c.val = 0 := by
  classical
  have hne : a.val ≠ c.val + Finsupp.single i 1 := by
    intro he
    have hh := congrArg (Finsupp.weight w) he
    simp only [map_add, Finsupp.weight_single, one_smul] at hh
    have ha : Finsupp.weight w a.val < d := a.property
    have hc : Finsupp.weight w c.val < d := c.property
    omega
  rw [coeff_pderiv, coeff_monomial, ite_eq_right hne, zero_mul]

theorem weightedBasis_homogeneous_brackets (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) :
    BasisHomogeneousBrackets (weightedBasis w d hw) (weightedBasisGrade w d) := by
  classical
  intro i j k hk
  cases k with
  | inl k =>
      rw [weightedBasis_repr_inl]
      rfl
  | inr c =>
      rw [weightedBasis_repr_inr]
      change (scalarDirectionalDerivative (weightedBasis w d hw i).val.base
        (weightedBasis w d hw j).val.polynomial -
        scalarDirectionalDerivative (weightedBasis w d hw j).val.base
          (weightedBasis w d hw i).val.polynomial).coeff c.val = 0
      cases i with
      | inl i =>
          cases j with
          | inl j => simp
          | inr a =>
              simp only [weightedBasis_inl_base, weightedBasis_inr_polynomial,
                weightedBasis_inr_base, weightedBasis_inl_polynomial,
                scalarDirectionalDerivative_direction_zero, sub_zero,
                single_direction_derivative]
              exact coeff_pderiv_monomial_grade w d i a c hk
      | inr a =>
          cases j with
          | inl i =>
              simp only [weightedBasis_inl_base, weightedBasis_inr_polynomial,
                weightedBasis_inr_base, weightedBasis_inl_polynomial,
                scalarDirectionalDerivative_direction_zero, zero_sub,
                single_direction_derivative, coeff_neg, neg_eq_zero]
              exact coeff_pderiv_monomial_grade w d i a c (by
                simpa only [weightedBasisGrade_inl, weightedBasisGrade_inr, Nat.add_comm] using hk)
          | inr b => simp

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.NilpotentLieFiltration

open Module NilpotentLieBCHGroup
open scoped TensorProduct

variable {ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (w : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ w i}))

include hlayers in
theorem real_bracket_induction_step (hgraded : BasisHomogeneousBrackets b w) (hs : 2 ≤ s)
    (U : LieSubalgebra ℚ (ℝ ⊗[ℚ] L)) (V K : Submodule ℝ (ℝ ⊗[ℚ] L))
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V)
    (hV : BasisGradedSubmodule (b.baseChange ℝ) w V)
    (hK : ∀ k ∈ K, basisGradeProjection (b.baseChange ℝ) w 1 k = k)
    {j : ℕ} (hj : 2 ≤ j) (g a c : F.realification.Group)
    (hg : g.coord ∈ U) (haU : a.coord ∈ U) (hcU : c.coord ∈ U)
    (ha : basisGradeProjection (b.baseChange ℝ) w (j - 1) a.coord = a.coord)
    (hc : basisGradeProjection (b.baseChange ℝ) w (j - 1) c.coord = c.coord)
    (S R : K → ℝ ⊗[ℚ] L) (hSR : ∀ k, S k = dualAdjoint g (R k))
    (hR : ∀ k, R k - k.val ∈ V ⊔ (F.realLayer j).toSubmodule)
    (hlower : ∀ d < j - 1, ∀ k : K,
      ⁅basisGradeProjection (b.baseChange ℝ) w d g.coord, k.val⁆ ∈ V)
    (hleft : ∀ k, S k - k.val - ⁅a.coord, k.val⁆ ∈ V ⊔ (F.realLayer (j + 1)).toSubmodule)
    (hright : ∀ k, R k - k.val + ⁅c.coord, k.val⁆ ∈ V ⊔ (F.realLayer (j + 1)).toSubmodule) :
    let g' := a⁻¹ * g * c⁻¹
    let S' := fun k => dualAdjoint a⁻¹ (S k)
    let R' := fun k => dualAdjoint c (R k)
    a * g' * c = g ∧ g'.coord ∈ U ∧
      (∀ d < j - 1, basisGradeProjection (b.baseChange ℝ) w d g'.coord =
        basisGradeProjection (b.baseChange ℝ) w d g.coord) ∧
      (∀ d < j, ∀ k : K, ⁅basisGradeProjection (b.baseChange ℝ) w d g'.coord, k.val⁆ ∈ V) ∧
      (∀ k, S' k = dualAdjoint g' (R' k)) ∧
      ∀ k, S' k - k.val ∈ V ⊔ (F.realLayer (j + 1)).toSubmodule ∧
        R' k - k.val ∈ V ⊔ (F.realLayer (j + 1)).toSubmodule ∧
        ⁅g'.coord, k.val⁆ ∈ V ⊔ (F.realLayer (j + 1)).toSubmodule := by
  intro g' S' R'
  have hW (d : ℕ) (x : ℝ ⊗[ℚ] L) :
      x ∈ V.restrictScalars ℚ ⊔ F.realification.layer d ↔
        x ∈ V ⊔ (F.realLayer d).toSubmodule := by
    change x ∈ V.restrictScalars ℚ ⊔ (F.realLayer d).toSubmodule.restrictScalars ℚ ↔ _
    rw [← Submodule.restrictScalars_sup]
    rfl
  let p := basisGradeProjection (b.baseChange ℝ) w (j - 1) g.coord
  have hstep : j - 1 + 2 = j + 1 := by omega
  have hp : p ∈ F.realification.layer (j - 1) :=
    F.realGradeProjection_mem_layer b w hlayers (j - 1) g.coord
  have hal : a.coord ∈ F.realification.layer (j - 1) := by
    simpa only [ha] using F.realGradeProjection_mem_layer b w hlayers (j - 1) a.coord
  have hcl : c.coord ∈ F.realification.layer (j - 1) := by
    simpa only [hc] using F.realGradeProjection_mem_layer b w hlayers (j - 1) c.coord
  have hkl (k : K) : k.val ∈ F.realification.layer 1 := by
    rw [F.realification.one_eq_top]
    trivial
  have hrem (k : K) : ⁅g.coord - p, k.val⁆ ∈ V ⊔ (F.realLayer (j + 1)).toSubmodule := by
    have h := F.real_current_bracket_remainder b w hlayers V (j - 1) g.coord k.val (hkl k)
      (fun d hd => hlower d hd k)
    simpa only [hstep] using h
  have hnorm := F.realification.current_layer_normalization hs U (V.restrictScalars ℚ)
    hUV hj g a c hg haU hcU hal hcl S R (fun k => k.val) p hp hSR
    (fun k => (hW j _).mpr (hR k)) (fun k => (hW (j + 1) _).mpr (hrem k))
    (fun k => (hW (j + 1) _).mpr (hleft k)) (fun k => (hW (j + 1) _).mpr (hright k))
  obtain ⟨hprod, hg', _, _, hSR', hcurrent⟩ := hnorm
  have hbelow := F.real_correction_preserves_grades_below b w hlayers (j - 1) a g c hal hcl
  have hgrade : basisGradeProjection (b.baseChange ℝ) w (j - 1) g'.coord = p - a.coord - c.coord := by
    have h := F.real_correction_current_grade b w hlayers (j - 1) a g c hal hcl
    simpa only [ha, hc] using h
  have hcur (k : K) : ⁅basisGradeProjection (b.baseChange ℝ) w (j - 1) g'.coord, k.val⁆ ∈ V := by
    apply F.real_mem_of_homogeneous_mem_sup_next b w hlayers V hV j
    · have h := (hgraded.baseChange b w).projection_lie (b.baseChange ℝ) w
        (basisCoordinateProjection_idempotent (b.baseChange ℝ) {i | w i = j - 1} g'.coord)
        (hK k.val k.property)
      simp only [Nat.sub_add_cancel (by omega : 1 ≤ j)] at h
      exact h
    · rw [hgrade]
      exact (hW (j + 1) _).mp (hcurrent k).2.2
  have hall (d : ℕ) (hd : d < j) (k : K) :
      ⁅basisGradeProjection (b.baseChange ℝ) w d g'.coord, k.val⁆ ∈ V := by
    rcases lt_or_eq_of_le (show d ≤ j - 1 by omega) with hlt | rfl
    · rw [hbelow d hlt]
      exact hlower d hlt k
    · exact hcur k
  refine ⟨hprod, hg', hbelow, hall, hSR', fun k =>
    ⟨(hW (j + 1) _).mp (hcurrent k).1, (hW (j + 1) _).mp (hcurrent k).2.1, ?_⟩⟩
  have hrem' := F.real_current_bracket_remainder b w hlayers V (j - 1) g'.coord k.val (hkl k)
    (fun d hd => hall d (by omega) k)
  rw [hstep] at hrem'
  have h := (V ⊔ (F.realLayer (j + 1)).toSubmodule).add_mem hrem'
    (Submodule.mem_sup_left (hcur k))
  simpa only [sub_lie, sub_add_cancel] using h

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RealSymbolGradeEvaluation
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (w : σ → ℕ)

theorem realGradedSymbolPolynomial_gradeProjection_coefficient
    (d : ℕ) (x : F.RealPolynomialSymbol w) (α : σ →₀ ℕ) :
    coefficients (F.realGradedSymbolPolynomial b ω hlayers w
      (basisGradeProjection ((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ)
        (fun z => ω z.val.2) d x)) α =
      basisGradeProjection ((F.associatedGradedBasis b ω hlayers).baseChange ℝ) ω d
        (coefficients (F.realGradedSymbolPolynomial b ω hlayers w x) α) := by
  apply ((F.associatedGradedBasis b ω hlayers).baseChange ℝ).repr.injective
  ext i
  rw [basisGradeProjection_repr]
  by_cases h : Finsupp.weight w α = ω i
  · rw [F.realGradedSymbolPolynomial_coordinate b ω hlayers w _ ⟨(α, i), h⟩,
      basisGradeProjection_repr,
      F.realGradedSymbolPolynomial_coordinate b ω hlayers w x ⟨(α, i), h⟩]
  · rw [F.realGradedSymbolPolynomial_coordinate_of_ne b ω hlayers w _ α i h,
      F.realGradedSymbolPolynomial_coordinate_of_ne b ω hlayers w x α i h]
    simp

theorem realGradedSymbolPolynomial_gradeProjection
    (d : ℕ) (x : F.RealPolynomialSymbol w) :
    F.realGradedSymbolPolynomial b ω hlayers w
      (basisGradeProjection ((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ)
        (fun z => ω z.val.2) d x) =
      VectorPolynomial.map
        ((basisGradeProjection ((F.associatedGradedBasis b ω hlayers).baseChange ℝ)
          ω d).restrictScalars ℚ)
        (F.realGradedSymbolPolynomial b ω hlayers w x) := by
  apply coefficients.injective
  ext α
  rw [coefficients_map]
  exact F.realGradedSymbolPolynomial_gradeProjection_coefficient b ω hlayers w d x α

theorem realGradedSymbolPolynomial_gradeProjection_homogeneous
    (d : ℕ) (x : F.RealPolynomialSymbol w) (α : σ →₀ ℕ)
    (hα : Finsupp.weight w α ≠ d) :
    coefficients (F.realGradedSymbolPolynomial b ω hlayers w
      (basisGradeProjection ((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ)
        (fun z => ω z.val.2) d x)) α = 0 := by
  rw [F.realGradedSymbolPolynomial_gradeProjection_coefficient]
  apply ((F.associatedGradedBasis b ω hlayers).baseChange ℝ).repr.injective
  ext i
  simp only [basisGradeProjection_repr, map_zero, Finsupp.zero_apply]
  split_ifs with hi
  · exact F.realGradedSymbolPolynomial_coordinate_of_ne b ω hlayers w x α i
      (fun h => hα (h.trans hi))
  · rfl

theorem realGradedSymbolPolynomial_gradeProjection_map_homogeneous
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    (f : (ℝ ⊗[ℚ] F.AssociatedGraded) →ₗ[ℚ] V)
    (d : ℕ) (x : F.RealPolynomialSymbol w) (α : σ →₀ ℕ)
    (hα : Finsupp.weight w α ≠ d) :
    coefficients (VectorPolynomial.map f
      (F.realGradedSymbolPolynomial b ω hlayers w
        (basisGradeProjection ((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ)
          (fun z => ω z.val.2) d x))) α = 0 := by
  rw [coefficients_map,
    F.realGradedSymbolPolynomial_gradeProjection_homogeneous b ω hlayers w d x α hα,
    map_zero]

theorem realGradedSymbolPolynomial_eval₂_gradeProjection
    (d : ℕ) (x : F.RealPolynomialSymbol w) (t : σ → ℝ) :
    eval₂ t (F.realGradedSymbolPolynomial b ω hlayers w
      (basisGradeProjection ((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ)
        (fun z => ω z.val.2) d x)) =
      basisGradeProjection ((F.associatedGradedBasis b ω hlayers).baseChange ℝ) ω d
        (eval₂ t (F.realGradedSymbolPolynomial b ω hlayers w x)) := by
  rw [F.realGradedSymbolPolynomial_gradeProjection, eval₂_map]

noncomputable def realSymbolGradeEvaluation (d : ℕ) (t : σ → ℝ) :
    F.RealPolynomialSymbol w →ₗ[ℚ] (ℝ ⊗[ℚ] F.AssociatedGraded) :=
  (eval₂ t).comp ((F.realGradedSymbolPolynomial b ω hlayers w).toLinearMap.comp
    ((basisGradeProjection ((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ)
      (fun z => ω z.val.2) d).restrictScalars ℚ))

@[simp] theorem realSymbolGradeEvaluation_apply (d : ℕ) (t : σ → ℝ)
    (x : F.RealPolynomialSymbol w) :
    F.realSymbolGradeEvaluation b ω hlayers w d t x =
      eval₂ t (F.realGradedSymbolPolynomial b ω hlayers w
        (basisGradeProjection ((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ)
          (fun z => ω z.val.2) d x)) := rfl

theorem realSymbolGradeEvaluation_eq_projection (d : ℕ) (t : σ → ℝ)
    (x : F.RealPolynomialSymbol w) :
    F.realSymbolGradeEvaluation b ω hlayers w d t x =
      basisGradeProjection ((F.associatedGradedBasis b ω hlayers).baseChange ℝ) ω d
        (eval₂ t (F.realGradedSymbolPolynomial b ω hlayers w x)) :=
  F.realGradedSymbolPolynomial_eval₂_gradeProjection b ω hlayers w d x t

theorem realSymbolGradeEvaluation_homogeneous (d : ℕ) (t : σ → ℝ)
    (x : F.RealPolynomialSymbol w) :
    basisGradeProjection ((F.associatedGradedBasis b ω hlayers).baseChange ℝ) ω d
      (F.realSymbolGradeEvaluation b ω hlayers w d t x) =
        F.realSymbolGradeEvaluation b ω hlayers w d t x := by
  simp only [F.realSymbolGradeEvaluation_eq_projection]
  exact basisCoordinateProjection_idempotent
    ((F.associatedGradedBasis b ω hlayers).baseChange ℝ) {i | ω i = d} _

theorem realSymbolGradeEvaluation_current_correction (d : ℕ) (t : σ → ℝ)
    (a g c : F.RealPolynomialSymbolGroup w)
    (ha : a.coord ∈ (F.polynomialSymbolFiltration w).realification.layer d)
    (hc : c.coord ∈ (F.polynomialSymbolFiltration w).realification.layer d) :
    F.realSymbolGradeEvaluation b ω hlayers w d t (a⁻¹ * g * c⁻¹).coord =
      F.realSymbolGradeEvaluation b ω hlayers w d t g.coord -
        F.realSymbolGradeEvaluation b ω hlayers w d t a.coord -
        F.realSymbolGradeEvaluation b ω hlayers w d t c.coord := by
  have h := (F.polynomialSymbolFiltration w).real_correction_current_grade
    (F.polynomialSymbolBasis b ω hlayers w) (fun z => ω z.val.2)
    (F.polynomialSymbolFiltration_layer b ω hlayers w) d a g c ha hc
  have he := congrArg (fun x => eval₂ t (F.realGradedSymbolPolynomial b ω hlayers w x)) h
  simpa only [realSymbolGradeEvaluation_apply, map_sub] using he

theorem realSymbolGradeEvaluation_correction_below (d : ℕ) (t : σ → ℝ)
    (a g c : F.RealPolynomialSymbolGroup w)
    (ha : a.coord ∈ (F.polynomialSymbolFiltration w).realification.layer d)
    (hc : c.coord ∈ (F.polynomialSymbolFiltration w).realification.layer d)
    (j : ℕ) (hj : j < d) :
    F.realSymbolGradeEvaluation b ω hlayers w j t (a⁻¹ * g * c⁻¹).coord =
      F.realSymbolGradeEvaluation b ω hlayers w j t g.coord := by
  have h := (F.polynomialSymbolFiltration w).real_correction_preserves_grades_below
    (F.polynomialSymbolBasis b ω hlayers w) (fun z => ω z.val.2)
    (F.polynomialSymbolFiltration_layer b ω hlayers w) d a g c ha hc j hj
  exact congrArg (fun x => eval₂ t (F.realGradedSymbolPolynomial b ω hlayers w x)) h

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.ReducedSquareCoefficientCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i})) (w : σ → ℕ)

theorem reducedSquareDifference_basis_height (a : ReducedSquareBasisIndex s ω) (i : ι) :
    RationalHeightLE (e.repr (F.reducedSquareDifference (F.reducedSquareBasis e ω hF a)) i) 1 := by
  dsimp only [reducedSquareBasis]
  rw [F.squareFiltration.quotientTopBasis_apply, F.reducedSquareDifference_mk]
  rcases a with ⟨a, ha⟩
  cases a with
  | inl j =>
    rw [F.adaptedSquareBasis_inl, sub_self, map_zero, Finsupp.zero_apply]
    exact rationalHeightLE_zero le_rfl
  | inr j =>
    rw [F.adaptedSquareBasis_inr, sub_zero]
    exact basis_repr_height_one e j.val i

theorem reducedSquareCoefficientMap_repr_symbol
    (p : F.squareFiltration.quotientTop.adaptedLieSubalgebra w) (i : FirstCoefficientIndex w ω) :
    (F.firstCoefficientBasis e ω hF w).repr
      (F.reducedSquareCoefficientMap w (F.squareFiltration.quotientTop.polynomialSymbolMap w p)) i =
      e.repr (F.reducedSquareDifference (coefficients p.val i.val.1)) i.val.2 := by
  rw [F.reducedSquareCoefficientMap_symbol]
  change (F.firstCoefficientBasis e ω hF w).repr
    (F.firstCoefficientMap w ⟨(F.reducedSquareDifferenceRelative w p).val, _⟩) i = _
  rw [F.firstCoefficientBasis_repr_map, F.reducedSquareDifferenceRelative_coefficient]

theorem reducedSquareCoefficientMap_basis_repr [DecidableEq σ]
    (a : ReducedSquareSymbolIndex s w ω) (i : FirstCoefficientIndex w ω) :
    (F.firstCoefficientBasis e ω hF w).repr
      (F.reducedSquareCoefficientMap w (F.reducedSquareSymbolBasis e ω hF w a)) i =
      if a.val.1 = i.val.1 then
        e.repr (F.reducedSquareDifference (F.reducedSquareBasis e ω hF a.val.2)) i.val.2 else 0 := by
  change (F.firstCoefficientBasis e ω hF w).repr
    (F.reducedSquareCoefficientMap w
      (F.squareFiltration.quotientTop.polynomialSymbolBasis (F.reducedSquareBasis e ω hF)
        (fun j => squareBasisWeight ω j.val) (F.reducedSquareBasis_layers e ω hF) w a)) i = _
  rw [F.squareFiltration.quotientTop.polynomialSymbolBasis_apply,
    F.reducedSquareCoefficientMap_repr_symbol, F.squareFiltration.quotientTop.adaptedMonomialBasis_coe,
    coefficients_monomial]
  by_cases hai : a.val.1 = i.val.1
  · simp only [hai, Finsupp.single_eq_same, ite_true]
  · rw [Finsupp.single_eq_of_ne (Ne.symm hai), map_zero, map_zero,
      Finsupp.zero_apply, ite_eq_right hai]

theorem reducedSquareCoefficientMap_basis_height
    (a : ReducedSquareSymbolIndex s w ω) (i : FirstCoefficientIndex w ω) :
    RationalHeightLE ((F.firstCoefficientBasis e ω hF w).repr
      (F.reducedSquareCoefficientMap w (F.reducedSquareSymbolBasis e ω hF w a)) i) 1 := by
  classical
  rw [F.reducedSquareCoefficientMap_basis_repr]
  split_ifs
  · exact F.reducedSquareDifference_basis_height e ω hF a.val.2 i.val.2
  · exact rationalHeightLE_zero le_rfl

theorem reducedSquareCoefficientMap_monomial_blocks
    (a : ReducedSquareSymbolIndex s w ω) (i : FirstCoefficientIndex w ω) (hai : i.val.1 ≠ a.val.1) :
    (F.firstCoefficientBasis e ω hF w).repr
      (F.reducedSquareCoefficientMap w (F.reducedSquareSymbolBasis e ω hF w a)) i = 0 := by
  classical
  rw [F.reducedSquareCoefficientMap_basis_repr, ite_eq_right (Ne.symm hai)]

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.WeightedTranslationAssociatedGraded
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration
open Module

variable {ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

noncomputable def homogeneousAssociatedGradedEquiv
    (hb : BasisHomogeneousBrackets b ω) : F.AssociatedGraded ≃ₗ⁅ℚ⁆ L :=
  { (F.associatedGradedBasis b ω hF).repr.trans b.repr.symm with
    map_lie' {x y} := by
      let f := (F.associatedGradedBasis b ω hF).repr.trans b.repr.symm
      change f ⁅x, y⁆ = ⁅f x, f y⁆
      apply linear_map_lie_of_basis (F.associatedGradedBasis b ω hF) f.toLinearMap
      intro i j
      apply b.repr.injective
      ext k
      have hf (z : F.AssociatedGraded) : b.repr (f z) =
          (F.associatedGradedBasis b ω hF).repr z := b.repr.apply_symm_apply _
      have hbi (a : ι) : f (F.associatedGradedBasis b ω hF a) = b a := by
        apply b.repr.injective
        rw [hf]
        simp only [Basis.repr_self]
      change b.repr (f ⁅F.associatedGradedBasis b ω hF i, F.associatedGradedBasis b ω hF j⁆) k =
        b.repr ⁅f (F.associatedGradedBasis b ω hF i), f (F.associatedGradedBasis b ω hF j)⁆ k
      rw [hf, hbi, hbi, F.associatedGradedBasis_bracket]
      by_cases h : ω i + ω j = ω k
      · simp only [h, ite_true]
      · rw [ite_eq_right h, hb i j k (Ne.symm h)] }

@[simp] theorem homogeneousAssociatedGradedEquiv_repr
    (hb : BasisHomogeneousBrackets b ω) (x : F.AssociatedGraded) (i : ι) :
    b.repr (F.homogeneousAssociatedGradedEquiv b ω hF hb x) i =
      (F.associatedGradedBasis b ω hF).repr x i := by
  exact congrArg (fun z : ι →₀ ℚ => z i) (b.repr.apply_symm_apply _)

@[simp] theorem homogeneousAssociatedGradedEquiv_basis
    (hb : BasisHomogeneousBrackets b ω) (i : ι) :
    F.homogeneousAssociatedGradedEquiv b ω hF hb (F.associatedGradedBasis b ω hF i) = b i := by
  apply b.repr.injective
  ext k
  rw [homogeneousAssociatedGradedEquiv_repr]
  simp only [Basis.repr_self]

end Erdos3.NilpotentLieFiltration

namespace Erdos3.PolynomialTranslationLie
open Module
variable {σ : Type*} [Fintype σ]

noncomputable def weightedAssociatedGradedEquiv (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d) :
    (weightedFiltration w d hwd).AssociatedGraded ≃ₗ⁅ℚ⁆ weightedSubalgebra w d :=
  (weightedFiltration w d hwd).homogeneousAssociatedGradedEquiv
    (weightedBasis w d hw) (weightedBasisGrade w d)
    (weightedFiltration_layer_eq_span w d hw hwd)
    (weightedBasis_homogeneous_brackets w d hw)

@[simp] theorem weightedAssociatedGradedEquiv_repr (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (x : (weightedFiltration w d hwd).AssociatedGraded) (i : WeightedBasisIndex w d) :
    (weightedBasis w d hw).repr (weightedAssociatedGradedEquiv w d hw hwd x) i =
      ((weightedFiltration w d hwd).associatedGradedBasis (weightedBasis w d hw)
        (weightedBasisGrade w d) (weightedFiltration_layer_eq_span w d hw hwd)).repr x i :=
  (weightedFiltration w d hwd).homogeneousAssociatedGradedEquiv_repr _ _ _ _ x i

end Erdos3.PolynomialTranslationLie

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.RealifiedSquareCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

noncomputable def realifiedSquareEquiv :
    (ℝ ⊗[ℚ] F.squareLieSubalgebra) ≃ₗ[ℚ] F.realification.squareLieSubalgebra :=
  let e := ((F.squareCoordinates.baseChange ℚ ℝ _ _).trans
    (TensorProduct.prodRight ℚ ℝ ℝ L (F.layer 2))).trans
      ((LinearEquiv.refl ℝ (ℝ ⊗[ℚ] L)).prodCongr (realificationSubmoduleEquiv (F.layer 2)))
  (e.restrictScalars ℚ).trans F.realification.squareCoordinates.symm

theorem realifiedSquareEquiv_tmul (r : ℝ) (x : F.squareLieSubalgebra) :
    (F.realifiedSquareEquiv (r ⊗ₜ[ℚ] x)).val =
      (r ⊗ₜ[ℚ] x.val.1, r ⊗ₜ[ℚ] x.val.2) := by
  apply Prod.ext
  · change r ⊗ₜ[ℚ] x.val.2 + r ⊗ₜ[ℚ] (x.val.1 - x.val.2) = r ⊗ₜ[ℚ] x.val.1
    rw [← TensorProduct.tmul_add]
    congr 1
    abel
  · rfl

theorem realifiedSquareEquiv_fst (x : ℝ ⊗[ℚ] F.squareLieSubalgebra) :
    F.realification.squareFst (F.realifiedSquareEquiv x) = realificationLieHom F.squareFst x := by
  induction x using TensorProduct.inductionOn with
  | tmul r x => exact congrArg Prod.fst (F.realifiedSquareEquiv_tmul r x)
  | add x y hx hy => simp only [map_add, hx, hy]

theorem realifiedSquareEquiv_snd (x : ℝ ⊗[ℚ] F.squareLieSubalgebra) :
    F.realification.squareSnd (F.realifiedSquareEquiv x) = realificationLieHom F.squareSnd x := by
  induction x using TensorProduct.inductionOn with
  | tmul r x => exact congrArg Prod.snd (F.realifiedSquareEquiv_tmul r x)
  | add x y hx hy => simp only [map_add, hx, hy]

noncomputable def realifiedSquareLieEquiv :
    (ℝ ⊗[ℚ] F.squareLieSubalgebra) ≃ₗ⁅ℚ⁆ F.realification.squareLieSubalgebra where
  toFun := F.realifiedSquareEquiv
  invFun := F.realifiedSquareEquiv.symm
  left_inv := F.realifiedSquareEquiv.left_inv
  right_inv := F.realifiedSquareEquiv.right_inv
  map_add' := F.realifiedSquareEquiv.map_add
  map_smul' := F.realifiedSquareEquiv.map_smul
  map_lie' := by
    intro x y
    apply Subtype.ext
    apply Prod.ext
    · change F.realification.squareFst (F.realifiedSquareEquiv ⁅x, y⁆) =
        F.realification.squareFst ⁅F.realifiedSquareEquiv x, F.realifiedSquareEquiv y⁆
      simp only [realifiedSquareEquiv_fst, LieHom.map_lie]
    · change F.realification.squareSnd (F.realifiedSquareEquiv ⁅x, y⁆) =
        F.realification.squareSnd ⁅F.realifiedSquareEquiv x, F.realifiedSquareEquiv y⁆
      simp only [realifiedSquareEquiv_snd, LieHom.map_lie]

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.GradedPieceRepresentative
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module

theorem exists_associatedGradedPieceMap_of_pure
    {ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
    (j : ℕ) (x : F.AssociatedGraded)
    (hx : basisGradeProjection (F.associatedGradedBasis e ω hF) ω j x = x) :
    ∃ v : F.layer j, F.associatedGradedPieceMap j v = x := by
  have hm := basisCoordinateProjection_mem_span (F.associatedGradedBasis e ω hF)
    {i | ω i = j} x
  change basisGradeProjection (F.associatedGradedBasis e ω hF) ω j x ∈ _ at hm
  rw [hx, ← F.associatedGradedPieceMap_range e ω hF j] at hm
  exact hm

end Erdos3.NilpotentLieFiltration

end

end OAI
end

