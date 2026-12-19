import Conjectures.Erdos.ProgressionsPort.G0079

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.CubicAntisymmetricTransfer
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct

theorem topInvariant_integer_expansion_of_step {L σ : Type}
    [LieRing L] [LieAlgebra ℚ L]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {s t d : ℕ} (ht : t = s + 1) (D : RationalFilteredNilmanifold L t d)
    {w : σ → ℕ} (T : D.Niltest w) {p : ℝ} (hp : 0 ≤ p) (hT : T.ComplexityLE p)
    (hinv : ∀ z ∈ D.filtration.realification.subgroup t, ∀ x,
      T.observable (z • x) = T.observable x) :
    Nonempty (NativeIntegerExpansion w s
      ((p + topInvariantIntegerExponent s) ^ topInvariantIntegerExponent s) T.eval) := by
  subst t
  exact topInvariant_integer_expansion D T hp hT hinv

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open NilpotentLieBCHGroup
open scoped TensorProduct BigOperators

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

theorem comparisonVerticalProduct_top_invariant (hstep : s = ∑ i, bound i)
    (hEF : E.filtration = M.filtration.comparisonFiltration (fun j : ReplicatedIndex bound => j.1))
    (ε : D.RealGroup) (a : Fin (multidegreeFactorial bound) → I)
    (k : SymmetricEvaluationIndex (Fintype.card (ReplicatedPermutation bound)) (Fin U.coordinateCount))
    (z : E.RealGroup) (hz : z ∈ E.filtration.realification.subgroup
      (max s (Fintype.card (ReplicatedIndex bound)))) (x : E.Space) :
    M.comparisonVerticalProduct V U E hEL ε a k (z • x) =
      M.comparisonVerticalProduct V U E hEL ε a k x := by
  let π := fun j : ReplicatedIndex bound => j.1
  have hcard : Fintype.card (ReplicatedIndex bound) = s := (replicatedIndex_card bound).trans hstep.symm
  have hzF : z.coord ∈ (M.filtration.comparisonFiltration π).realification.layer s := by
    have hh : z.coord ∈ E.filtration.realification.layer s :=
      E.filtration.realification.antitone (le_max_left s _) hz
    simpa only [hEF] using hh
  let z₁ : D.RealGroup := realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
    (hM := D.filtration.lowerCentralSeries_eq_bot) (M.filtration.comparisonFirst π) z
  let z₂ : (M.squarefreeModel p U.grid U.grid_pos U.stable).RealGroup :=
    realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
      (hM := (M.squarefreeModel p U.grid U.grid_pos U.stable).filtration.lowerCentralSeries_eq_bot)
      (M.filtration.comparisonSecond π) z
  have hz₁ : z₁ ∈ D.filtration.realification.subgroup s := by
    change realificationLieHom (M.filtration.comparisonFirst π) z.coord ∈ D.filtration.realification.layer s
    rw [← M.ordinary]
    exact M.filtration.comparisonFirst_real_mem_layer π s z.coord hzF
  have hz₂ : z₂ ∈ (M.squarefreeModel p U.grid U.grid_pos U.stable).filtration.realification.subgroup
      (Fintype.card (ReplicatedIndex bound)) := by
    change realificationLieHom (M.filtration.comparisonSecond π) z.coord ∈
      (M.filtration.squarefreeOrdinaryFiltration π).realification.layer (Fintype.card (ReplicatedIndex bound))
    rw [congrArg (fun n => (M.filtration.squarefreeOrdinaryFiltration π).realification.layer n) hcard]
    exact M.filtration.comparisonSecond_real_mem_layer π s z.coord hzF
  have hfreq : realifyFunctional (V.tensorPower (multidegreeFactorial bound)).frequency z₁.coord =
      realifyFunctional U.observable.frequency z₂.coord := by
    change realifyFunctional (multidegreeFactorial bound • V.frequency)
      (realificationLieHom (M.filtration.comparisonFirst π) z.coord) =
      realifyFunctional U.observable.frequency (realificationLieHom (M.filtration.comparisonSecond π) z.coord)
    rw [realifyFunctional_nsmul, U.frequency, nsmul_eq_mul]
    exact M.filtration.realComparisonTop_frequency hstep V.frequency hzF
  have hcomm : Commute z₁ ε := commute_of_lie_eq_zero z₁ ε
    (D.filtration.realification.top_layer_central hz₁ ε.coord)
  have hswap (y : D.Space) : ε • (z₁ • y) = z₁ • (ε • y) := by
    rw [← mul_smul, ← hcomm.eq, mul_smul]
  let c := CircleFourier.character ((realifyFunctional U.observable.frequency z₂.coord : ℝ) : CircleFourier.Circle)
  have hc : c * star c = 1 := by
    change CircleFourier.character ((realifyFunctional U.observable.frequency z₂.coord : ℝ) : CircleFourier.Circle) *
      star (CircleFourier.character ((realifyFunctional U.observable.frequency z₂.coord : ℝ) : CircleFourier.Circle)) = 1
    rw [← CircleFourier.character_neg, ← CircleFourier.character_add,
      add_neg_cancel, CircleFourier.character_zero]
  unfold comparisonVerticalProduct
  rw [M.comparisonFirstSpace_smul, M.comparisonSecondSpace_smul]
  change (V.tensorPower (multidegreeFactorial bound)).observable a
    (ε • (z₁ • M.comparisonFirstSpace p U.grid U.grid_pos U.stable E hEL x)) *
    star (U.observable.observable k (z₂ • M.comparisonSecondSpace p U.grid U.grid_pos U.stable E hEL x)) = _
  rw [hswap, (V.tensorPower (multidegreeFactorial bound)).vertical a z₁ hz₁,
    U.observable.vertical k z₂ hz₂, hfreq, star_mul]
  let u := (V.tensorPower (multidegreeFactorial bound)).observable a
    (ε • M.comparisonFirstSpace p U.grid U.grid_pos U.stable E hEL x)
  let w := U.observable.observable k (M.comparisonSecondSpace p U.grid U.grid_pos U.stable E hEL x)
  change (c * u) * (star w * star c) = u * star w
  calc
    _ = (c * star c) * (u * star w) := by ring
    _ = _ := by rw [hc, one_mul]

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure.SymmetricSquarefreeUnitData

open scoped TensorProduct

theorem exists_nilcharacter {σ L : Type} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
    {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
    {M : D.MultidegreeStructure bound} {p q : ℝ} {η : L →ₗ[ℚ] ℚ}
    [TopologicalSpace (ℝ ⊗[ℚ] M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1))]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1))]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1))]
    [T2Space (ℝ ⊗[ℚ] M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1))]
    (U : M.SymmetricSquarefreeUnitData p η q)
    (g : M.filtration.realification.PolynomialOrbit) :
    ∃ W : NativeMultidegreeNilcharacter (fun _ : ReplicatedIndex bound => 1) q,
    ∃ e : SymmetricEvaluationIndex (Fintype.card (ReplicatedPermutation bound))
        (Fin U.coordinateCount) ≃ Fin W.outputDim,
      W.dim = Fintype.card M.SquarefreeBasisIndex ∧
      (∀ k x, W.eval (e k) x = U.eval g k x) ∧
      ∀ (a : ReplicatedPermutation bound) k x,
        W.eval k (fun j => x ((replicatedPermutation bound a).symm j)) = W.eval k x := by
  classical
  obtain ⟨W, e, hdim, heval⟩ := NativeMultidegreeNilcharacter.exists_of_unit_data
    (M.squarefreeModel p U.grid U.grid_pos U.stable)
    (M.squarefreeModelMultidegree p U.grid U.grid_pos U.stable)
    (by simp) U.complexity
    (M.filtration.polarizeRealOrbit (fun j : ReplicatedIndex bound => j.1) g)
    U.observable U.dimension
  change ∀ k x, W.eval (e k) x = U.eval g k x at heval
  refine ⟨W, e, hdim, heval, ?_⟩
  intro a k x
  have h (y : ReplicatedIndex bound → ℤ) : W.eval k y = U.eval g (e.symm k) y := by
    simpa only [Equiv.apply_symm_apply] using heval (e.symm k) y
  rw [h, h, U.eval_permute]

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure.SymmetricSquarefreeUnitData

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open scoped TensorProduct BigOperators NNReal

variable {σ L : Type} {I : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L] [Fintype I]
  {s d r : ℕ} {D : RationalFilteredNilmanifold L (s + 1) d} {bound : σ → ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (M : D.MultidegreeStructure bound) {p q v : ℝ}
  [TopologicalSpace (ℝ ⊗[ℚ] M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1))]
  [T2Space (ℝ ⊗[ℚ] M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1))]
  (V : D.UnitVerticalObservable (D.filtration.realification.subgroup (s + 1)) I v)
  (U : M.SymmetricSquarefreeUnitData p V.frequency q)
  (E : RationalFilteredNilmanifold
    (M.filtration.comparisonSubalgebra (fun j : ReplicatedIndex bound => j.1))
    (max (s + 1) (Fintype.card (ReplicatedIndex bound))) r)
  (hEL : E.lattice = M.comparisonLattice p U.grid U.grid_pos U.stable)
  [TopologicalSpace (ℝ ⊗[ℚ] M.filtration.comparisonSubalgebra (fun j : ReplicatedIndex bound => j.1))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] M.filtration.comparisonSubalgebra (fun j : ReplicatedIndex bound => j.1))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] M.filtration.comparisonSubalgebra (fun j : ReplicatedIndex bound => j.1))]
  [T2Space (ℝ ⊗[ℚ] M.filtration.comparisonSubalgebra (fun j : ReplicatedIndex bound => j.1))]

include hEL in
theorem comparison_diagonal_expansion
    (hstep : s + 1 = ∑ i, bound i)
    (hEF : E.filtration = M.filtration.comparisonFiltration (fun j : ReplicatedIndex bound => j.1))
    {R : ℝ} (hR : 0 ≤ R) (hD : D.GeometryComplexityLE R) (hE : E.GeometryComplexityLE R)
    (hv : v ≤ R) (hq : q ≤ R)
    (hfirst : ∀ j k, rationalLogHeight (D.basis.repr (E.basis j).val.1 k) ≤ R)
    (hsecond : ∀ j k, rationalLogHeight ((M.squarefreeFinBasis p).repr (E.basis j).val.2 k) ≤ R)
    (hc : (multidegreeFactorial bound : ℝ) ≤ Real.exp R)
    (g : M.filtration.realification.PolynomialOrbit) (ε γ : D.RealGroup) (A : ℝ≥0)
    (hγ : γ ∈ D.realLattice) (hfactor : M.filtration.realification.polynomialOrbitEval 0 g = ε * γ)
    (hA : (A : ℝ) ≤ Real.exp R)
    (hε : letI := D.metricSpace; LipschitzWith A (fun x : D.Space => ε • x))
    (a : Fin (multidegreeFactorial bound) → I)
    (k : SymmetricEvaluationIndex (Fintype.card (ReplicatedPermutation bound)) (Fin U.coordinateCount)) :
    Nonempty (NativeIntegerExpansion (fun _ : σ => 1) s (comparisonDescentBudget s R)
      (fun x => (∏ j, V.observable (a j) (QuotientGroup.mk
          (M.filtration.realification.polynomialOrbitEval x g))) *
        star (U.eval (M.filtration.realification.normalizeMultidegreeOrbit g ε γ) k (fun j => x j.1)))) := by
  let := E.metricSpace
  obtain ⟨h, _, hdiag⟩ := M.exists_normalized_comparison_orbit p U.grid U.grid_pos U.stable
    E hEF hEL g ε γ hγ hfactor
  let K := comparisonProductLip (multidegreeFactorial bound) V.lipBound U.observable.lipBound A R
  have hLip : LipschitzWith K (M.comparisonVerticalProduct V U E hEL ε a k) :=
    M.comparisonVerticalProduct_lipschitz V U E hEL hR hD
      (U.complexity.1.mono _ hq) hE hfirst hsecond ε A hε a k
  let T : E.Niltest (fun _ : σ => 1) := {
    orbit := h
    observable := M.comparisonVerticalProduct V U E hEL ε a k
    normBound := 1
    lipBound := K
    norm_le := M.comparisonVerticalProduct_norm V U E hEL ε a k
    lipschitz := hLip }
  have hK : (K : ℝ) ≤ Real.exp ((R + 3) ^ 2 + 3 * R + 1) :=
    comparisonProductLip_le_exp _ _ _ _ hR hc
      (V.lip_bound.trans (Real.exp_le_exp.mpr hv))
      (U.observable.lip_bound.trans (Real.exp_le_exp.mpr hq)) hA
  have hcost : 0 ≤ comparisonProductCost R := by dsimp [comparisonProductCost]; positivity
  have hT : T.ComplexityLE (comparisonProductCost R) := by
    refine ⟨hE.mono E ?_, ?_⟩
    · dsimp [comparisonProductCost]
      nlinarith [sq_nonneg (R + 3)]
    · have hh := niltest_log_bound_of_exp (1 : ℝ≥0) K (a := 0)
        (b := (R + 3) ^ 2 + 3 * R + 1) (by norm_num) (by positivity) (by simp) hK
      simp only [NNReal.coe_one, zero_add] at hh
      change Real.log (2 + (1 : ℝ) + K) ≤ comparisonProductCost R
      dsimp [comparisonProductCost]
      linarith
  have heq : max (s + 1) (Fintype.card (ReplicatedIndex bound)) = s + 1 := by
    rw [replicatedIndex_card, ← hstep, max_self]
  have hexp : Nonempty (NativeIntegerExpansion (fun _ : σ => 1) s
      (comparisonDescentBudget s R) T.eval) :=
    topInvariant_integer_expansion_of_step heq E T hcost hT
      (fun z hz x => M.comparisonVerticalProduct_top_invariant V U E hEL hstep hEF ε a k z hz x)
  have heval : T.eval = (fun x => (∏ j, V.observable (a j) (QuotientGroup.mk
        (M.filtration.realification.polynomialOrbitEval x g))) *
      star (U.eval (M.filtration.realification.normalizeMultidegreeOrbit g ε γ) k (fun j => x j.1))) := by
    funext x
    change M.comparisonVerticalProduct V U E hEL ε a k
      (QuotientGroup.mk (E.filtration.realification.polynomialOrbitEval _ x h)) = _
    unfold comparisonVerticalProduct
    rw [(hdiag x).1, (hdiag x).2]
    rfl
  exact heval ▸ hexp

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open scoped TensorProduct BigOperators NNReal

variable {σ L : Type} {I : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L] [Fintype I]
  {s d r : ℕ} {D : RationalFilteredNilmanifold L (s + 1) d} {bound : σ → ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (M : D.MultidegreeStructure bound) {p q v : ℝ}
  [TopologicalSpace (ℝ ⊗[ℚ] M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1))]
  [T2Space (ℝ ⊗[ℚ] M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1))]
  (V : D.UnitVerticalObservable (D.filtration.realification.subgroup (s + 1)) I v)
  (U : M.SymmetricSquarefreeUnitData p V.frequency q)
  (E : RationalFilteredNilmanifold
    (M.filtration.comparisonSubalgebra (fun j : ReplicatedIndex bound => j.1))
    (max (s + 1) (Fintype.card (ReplicatedIndex bound))) r)
  (hEL : E.lattice = M.comparisonLattice p U.grid U.grid_pos U.stable)
  [TopologicalSpace (ℝ ⊗[ℚ] M.filtration.comparisonSubalgebra (fun j : ReplicatedIndex bound => j.1))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] M.filtration.comparisonSubalgebra (fun j : ReplicatedIndex bound => j.1))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] M.filtration.comparisonSubalgebra (fun j : ReplicatedIndex bound => j.1))]
  [T2Space (ℝ ⊗[ℚ] M.filtration.comparisonSubalgebra (fun j : ReplicatedIndex bound => j.1))]

include hEL in
theorem comparison_diagonal_equivalence
    (hstep : s + 1 = ∑ i, bound i)
    (hEF : E.filtration = M.filtration.comparisonFiltration (fun j : ReplicatedIndex bound => j.1))
    {R : ℝ} (hR : 0 ≤ R) (hD : D.GeometryComplexityLE R) (hE : E.GeometryComplexityLE R)
    (hv : v ≤ R) (hq : q ≤ R)
    (hfirst : ∀ j k, rationalLogHeight (D.basis.repr (E.basis j).val.1 k) ≤ R)
    (hsecond : ∀ j k, rationalLogHeight ((M.squarefreeFinBasis p).repr (E.basis j).val.2 k) ≤ R)
    (hc : (multidegreeFactorial bound : ℝ) ≤ Real.exp R)
    (hI : (Fintype.card I : ℝ) ≤ Real.exp R)
    (g : M.filtration.realification.PolynomialOrbit) (ε γ : D.RealGroup) (A : ℝ≥0)
    (hγ : γ ∈ D.realLattice) (hfactor : M.filtration.realification.polynomialOrbitEval 0 g = ε * γ)
    (hA : (A : ℝ) ≤ Real.exp R)
    (hε : letI := D.metricSpace; LipschitzWith A (fun x : D.Space => ε • x)) :
    NativeIntegerVectorEquivalence s (comparisonEquivalenceBudget s R)
      (fun (a : Fin (multidegreeFactorial bound) → I) x =>
        ∏ j, V.observable (a j) (QuotientGroup.mk (M.filtration.realification.polynomialOrbitEval x g)))
      (fun k x => U.eval (M.filtration.realification.normalizeMultidegreeOrbit g ε γ) k (fun j => x j.1)) := by
  obtain ⟨hdesc, hbase, htensor⟩ := comparisonEquivalenceBudget_bounds s hR
  refine ⟨?_, U.dimension.trans ((Real.exp_le_exp.mpr hq).trans (Real.exp_le_exp.mpr hbase)), ?_⟩
  · have hfac : multidegreeFactorial bound ≤ (s + 1).factorial := by
      simpa only [← hstep] using multidegreeFactorial_le_total bound
    have hfacR : (multidegreeFactorial bound : ℝ) ≤ (s + 1).factorial := by exact_mod_cast hfac
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    calc
      _ ≤ (Real.exp R) ^ multidegreeFactorial bound :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hI _
      _ = Real.exp ((multidegreeFactorial bound : ℝ) * R) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (((s + 1).factorial : ℝ) * R) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hfacR hR)
      _ ≤ _ := Real.exp_le_exp.mpr htensor
  · intro a k
    obtain ⟨F⟩ := M.comparison_diagonal_expansion V U E hEL hstep hEF hR hD hE hv hq
      hfirst hsecond hc g ε γ A hγ hfactor hA hε a k
    exact ⟨F.mono hdesc⟩

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open Module
open scoped TensorProduct BigOperators

theorem exists_controlled_diagonal_comparison (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type} {I : Type*}
      [Fintype σ] [Fintype I] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {t d : ℕ} {bound : σ → ℕ} (D : RationalFilteredNilmanifold L t d)
      (M : D.MultidegreeStructure bound), (∑ i, bound i) = t → t = s + 1 →
      ∀ {p : ℝ}, M.ComplexityLE p →
      ∀ (V : D.UnitVerticalObservable (D.filtration.realification.subgroup t) I p),
      (Fintype.card I : ℝ) ≤ Real.exp p → ∀ g : M.filtration.realification.PolynomialOrbit,
      let P := p + (s + 1).factorial + 1
      letI := moduleTopology ℝ (ℝ ⊗[ℚ] M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1))
      letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1)) :=
        IsModuleTopology.isTopologicalAddGroup ℝ _
      letI : T2Space (ℝ ⊗[ℚ] M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1)) :=
        realification_moduleTopology_t2 (M.squarefreeFinBasis P)
      ∃ U : M.SymmetricSquarefreeUnitData P V.frequency ((p + C) ^ C),
      ∃ ε γ : D.RealGroup, γ ∈ D.realLattice ∧
        M.filtration.realification.polynomialOrbitEval 0 g = ε * γ ∧
        NativeIntegerVectorEquivalence s ((p + C) ^ C)
          (fun (a : Fin (multidegreeFactorial bound) → I) x =>
            ∏ j, V.observable (a j) (QuotientGroup.mk (M.filtration.realification.polynomialOrbitEval x g)))
          (fun k x => U.eval (M.filtration.realification.normalizeMultidegreeOrbit g ε γ) k (fun j => x j.1)) := by
  obtain ⟨a, _, hsymm⟩ := exists_controlled_symmetric_squarefree_unit (s + 1)
  obtain ⟨b, _, hnormal⟩ := exists_controlled_group_normalization (s + 1)
  obtain ⟨c, _, hequivalence⟩ := exists_comparisonEquivalence_cost s
  let X : Polynomial ℕ := Polynomial.X
  let P₀ := X + Polynomial.C (s + 1).factorial + 1
  let Q₀ := (X + Polynomial.C a) ^ a
  let H₀ := P₀ + 1 + Polynomial.C ((s + 1) ^ 2)
  let G₀ := ((P₀ + Q₀ + 4) ^ 2 + H₀ + 6) ^ 11
  let N₀ := (X + Polynomial.C b) ^ b
  let R₀ := X + P₀ + Q₀ + H₀ + G₀ + N₀ + Polynomial.C (s + 1).factorial + 1
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (R₀ + Q₀ + (R₀ + Polynomial.C c) ^ c)
  refine ⟨C, hC, ?_⟩
  intro σ L I _ _ _ _ _ _ _ _ t d bound D M hs ht p hM V hI g
  subst ht
  have hp : 0 ≤ p := (Nat.cast_nonneg d).trans hM.1.1
  let P := p + (s + 1).factorial + 1
  let Q := (p + a) ^ a
  let H := comparisonBasisBudget (s + 1) P
  let G := comparisonGeometryBudget (s + 1) P Q
  let N := (p + b) ^ b
  let R := p + P + Q + H + G + N + (s + 1).factorial + 1
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hH : 0 ≤ H := by dsimp [H, comparisonBasisBudget]; positivity
  have hG : 0 ≤ G := by dsimp [G, comparisonGeometryBudget]; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hF : 0 ≤ ((s + 1).factorial : ℝ) := Nat.cast_nonneg _
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hpP : p ≤ P := by dsimp [P]; linarith
  have hpR : p ≤ R := by dsimp [R]; linarith
  have hQR : Q ≤ R := by dsimp [R]; linarith
  have hHR : H ≤ R := by dsimp [R]; linarith
  have hGR : G ≤ R := by dsimp [R]; linarith
  have hNR : N ≤ R := by dsimp [R]; linarith
  have hFR : ((s + 1).factorial : ℝ) ≤ R := by dsimp [R]; linarith
  let := moduleTopology ℝ (ℝ ⊗[ℚ] M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1)) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] M.filtration.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1)) :=
    realification_moduleTopology_t2 (M.squarefreeFinBasis P)
  obtain ⟨U⟩ := hsymm D M hs hM V.frequency V.height
  obtain ⟨E, hEF, hEL, hE, he⟩ := M.exists_comparison_model (hM.mono M hpP)
    U.grid U.grid_pos U.stable U.complexity.1
  rw [hs] at hE he
  let K := M.filtration.comparisonSubalgebra (fun j : ReplicatedIndex bound => j.1)
  let := moduleTopology ℝ (ℝ ⊗[ℚ] K)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] K) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] K) := realification_moduleTopology_t2 E.basis
  obtain ⟨ε, γ, A, hγ, hfactor, _, hA, hε⟩ := hnormal D p hp hM.1
    (M.filtration.realification.polynomialOrbitEval 0 g)
  have hfirst (j k) : rationalLogHeight (D.basis.repr (E.basis j).val.1 k) ≤ R := by
    have hh := (he j (Sum.inl k)).trans hHR
    simpa only [Basis.prod_repr_inl] using hh
  have hsecond (j k) : rationalLogHeight ((M.squarefreeFinBasis P).repr (E.basis j).val.2 k) ≤ R := by
    have hh := (he j (Sum.inr k)).trans hHR
    simpa only [Basis.prod_repr_inr] using hh
  have hc : (multidegreeFactorial bound : ℝ) ≤ Real.exp R := by
    have hh : multidegreeFactorial bound ≤ (s + 1).factorial := by
      simpa only [hs] using multidegreeFactorial_le_total bound
    exact (Nat.cast_le.mpr hh).trans (hFR.trans (by linarith [Real.add_one_le_exp R]))
  have hcompare := M.comparison_diagonal_equivalence V U E hEL hs.symm hEF hR
    (hM.1.mono D hpR) (hE.mono E hGR) hpR hQR hfirst hsecond hc
    (hI.trans (Real.exp_le_exp.mpr hpR)) g ε γ A hγ hfactor
    (hA.trans (Real.exp_le_exp.mpr hNR)) hε
  have htotal : R + Q + (R + c) ^ c ≤ (p + C) ^ C := by
    simpa [R₀, G₀, H₀, N₀, P₀, Q₀, X, R, G, H, N, P, Q,
      comparisonGeometryBudget, comparisonBasisBudget, Polynomial.eval₂_pow] using hbudget p hp
  have hRc : 0 ≤ (R + c) ^ c := by positivity
  have hQC : Q ≤ (p + C) ^ C := by linarith
  have hcompareC : comparisonEquivalenceBudget s R ≤ (p + C) ^ C :=
    (hequivalence R hR).trans (by linarith)
  exact ⟨U.mono hQC, ε, γ, hγ, hfactor, hcompare.mono hcompareC⟩

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open Module
open RationalFilteredNilmanifold.MultidegreeStructure
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff

theorem exists_factorial_diagonal (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ : Type} [Fintype σ] (bound : σ → ℕ),
      (∑ i, bound i) = s + 1 → ∀ {p : ℝ} (W : NativeMultidegreeNilcharacter bound p),
      ∃ V : NativeMultidegreeNilcharacter (fun _ : ReplicatedIndex bound => 1) ((p + C) ^ C),
        V.dim ≤ 2 ^ (s + 1) * W.dim ∧
        (∀ (e : ReplicatedPermutation bound) k x,
          V.eval k (fun j => x ((replicatedPermutation bound e).symm j)) = V.eval k x) ∧
        NativeIntegerVectorEquivalence s ((p + C) ^ C)
          (tensorVector W.eval (multidegreeFactorial bound))
          (fun k x => V.eval k (fun j => x j.1)) := by
  obtain ⟨C, hC, hcompare⟩ := exists_controlled_diagonal_comparison s
  refine ⟨C, hC, ?_⟩
  intro σ _ bound hs p W
  classical
  let T : W.model.UnitVerticalObservable
      (W.model.filtration.realification.subgroup (∑ i, bound i)) (Fin W.outputDim) p :=
    { W.vertical with
      vertical := fun i z hz x => W.vertical.vertical i z (W.multi.realSubgroup_top.symm ▸ hz) x
      integral := fun z hz hL => W.vertical.integral z (W.multi.realSubgroup_top.symm ▸ hz) hL }
  let P := p + (s + 1).factorial + 1
  let := moduleTopology ℝ (ℝ ⊗[ℚ] W.multi.filtration.SquarefreeAlgebra
    (fun j : ReplicatedIndex bound => j.1))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] W.multi.filtration.SquarefreeAlgebra
      (fun j : ReplicatedIndex bound => j.1)) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] W.multi.filtration.SquarefreeAlgebra
      (fun j : ReplicatedIndex bound => j.1)) :=
    realification_moduleTopology_t2 (W.multi.squarefreeFinBasis P)
  obtain ⟨U, ε, γ, _, _, hE⟩ := hcompare W.model W.multi rfl hs W.complexity T
    (by simpa only [Fintype.card_fin] using W.output_bound) W.orbit
  obtain ⟨V, e, hdim, heval, hsymm⟩ := U.exists_nilcharacter
    (W.multi.filtration.realification.normalizeMultidegreeOrbit W.orbit ε γ)
  refine ⟨V, ?_, hsymm, ?_⟩
  · rw [hdim]
    simpa only [hs] using W.multi.squarefreeBasisIndex_card_le P
  refine hE.of_coordinate_maps _ _ id e.symm (fun _ _ => rfl) ?_ hE.left_dimension ?_ le_rfl
  · intro k x
    simpa only [Equiv.apply_symm_apply] using heval (e.symm k) (fun j => x j.1)
  · simpa only [Fintype.card_fin] using V.output_bound

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

theorem exists_symmetric_multilinearization (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ : Type} [Fintype σ] (bound : σ → ℕ),
      (∑ i, bound i) = s + 1 → ∀ {p : ℝ} (W : NativeMultidegreeNilcharacter bound p),
      ∃ V : NativeMultidegreeNilcharacter (fun _ : ReplicatedIndex bound => 1) ((p + C) ^ C),
        V.dim ≤ 2 ^ (s + 1) * W.dim ∧
        (∀ (e : ReplicatedPermutation bound) k x,
          V.eval k (fun j => x ((replicatedPermutation bound e).symm j)) = V.eval k x) ∧
        NativeIntegerVectorEquivalence s ((p + C) ^ C)
          W.eval (fun k x => V.eval k (fun j => x j.1)) := by
  obtain ⟨a, _, hroot⟩ := exists_bounded_root_degree_equivalence s (s + 1).factorial
  obtain ⟨b, _, hdiagonal⟩ := exists_factorial_diagonal s
  obtain ⟨c, _, htrans⟩ := NativeIntegerVectorEquivalence.exists_trans_budget
  let X : Polynomial ℕ := Polynomial.X
  let A₀ := (X + Polynomial.C a) ^ a
  let B₀ := (A₀ + Polynomial.C b) ^ b
  let R₀ := A₀ + B₀
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (B₀ + (R₀ + Polynomial.C c) ^ c)
  refine ⟨C, hC, ?_⟩
  intro σ _ bound hs p W
  classical
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hq : multidegreeFactorial bound ≤ (s + 1).factorial := by
    simpa only [hs] using multidegreeFactorial_le_total bound
  obtain ⟨R, hRdim, hER⟩ := hroot (multidegreeFactorial_pos bound) hq bound hs W
  obtain ⟨V, hVdim, hsymm, hEV⟩ := hdiagonal bound hs R
  let A := (p + a) ^ a
  let B := (A + b) ^ b
  let r := A + B
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hr : 0 ≤ r := add_nonneg hA hB
  have hAr : A ≤ r := le_add_of_nonneg_right hB
  have hBr : B ≤ r := le_add_of_nonneg_left hA
  have hE := htrans hr (hER.mono hAr) (hEV.mono hBr)
    (tensorVector_unit R.eval R.unit_eval (multidegreeFactorial bound))
  have hb : B + (r + c) ^ c ≤ (p + C) ^ C := by
    simpa [X, A₀, B₀, R₀, A, B, r, Polynomial.eval₂_pow] using hbudget p hp
  have hc : 0 ≤ (r + c) ^ c := by positivity
  have hBC : B ≤ (p + C) ^ C := by linarith
  have hEC : (r + c) ^ c ≤ (p + C) ^ C := by linarith
  exact ⟨V.mono hBC, hRdim ▸ hVdim, hsymm, hE.mono hEC⟩

theorem exists_symmetric_multilinearization_of_positive {σ : Type} [Fintype σ]
    (bound : σ → ℕ) (hpos : 1 ≤ ∑ i, bound i) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ} (W : NativeMultidegreeNilcharacter bound p),
      ∃ V : NativeMultidegreeNilcharacter (fun _ : ReplicatedIndex bound => 1) ((p + C) ^ C),
        V.dim ≤ 2 ^ (∑ i, bound i) * W.dim ∧
        (∀ (e : ReplicatedPermutation bound) k x,
          V.eval k (fun j => x ((replicatedPermutation bound e).symm j)) = V.eval k x) ∧
        NativeIntegerVectorEquivalence ((∑ i, bound i) - 1) ((p + C) ^ C)
          W.eval (fun k x => V.eval k (fun j => x j.1)) := by
  obtain ⟨C, hC, h⟩ := exists_symmetric_multilinearization ((∑ i, bound i) - 1)
  refine ⟨C, hC, ?_⟩
  intro p W
  simpa only [Nat.sub_add_cancel hpos] using h bound (Nat.sub_add_cancel hpos).symm W

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3

open scoped BigOperators

abbrev CubicReplicatedIndex := ReplicatedIndex (mixedCorrelationDegree 2)

def cubicLeftReplica : CubicReplicatedIndex := ⟨1, ⟨0, by decide⟩⟩

def cubicRightReplica : CubicReplicatedIndex := ⟨1, ⟨1, by decide⟩⟩

def cubicTrilinearInput (h u v : ℤ) (j : CubicReplicatedIndex) : ℤ :=
  if j.1 = 0 then h else if j.2.val = 0 then u else v

theorem cubicTrilinearInput_diagonal (h n : ℤ) :
    cubicTrilinearInput h n n = fun j : CubicReplicatedIndex => correlationInput h n j.1 := by
  funext j
  rcases j with ⟨j, k⟩
  fin_cases j
  all_goals simp [cubicTrilinearInput, correlationInput]
  all_goals rfl

def cubicTranslationInput (x : Fin 3 → ℤ) : Option CubicReplicatedIndex → ℤ
  | none => x 2
  | some j => if j.1 = 0 then x 0 else x 1

def cubicTranslationHom (j : Option CubicReplicatedIndex) : ((Fin 3 → ℤ) →+ ℤ) where
  toFun x := cubicTranslationInput x j
  map_zero' := by cases j <;> simp [cubicTranslationInput]
  map_add' x y := by cases j <;> simp [cubicTranslationInput, Pi.add_apply]; split_ifs <;> rfl

theorem cubic_translated_input (x : Fin 3 → ℤ) :
    coordinateTranslatedInput [cubicLeftReplica, cubicRightReplica] (cubicTranslationInput x) =
      cubicTrilinearInput (x 0) (x 1 + x 2) (x 1 + x 2) := by
  funext j
  rcases j with ⟨j, k⟩
  fin_cases j <;> fin_cases k <;>
    simp [coordinateTranslatedInput, cubicTranslationInput, cubicTrilinearInput,
      cubicLeftReplica, cubicRightReplica]

theorem cubic_translation_expansion {I : Type*} (v : I → (CubicReplicatedIndex → ℤ) → ℂ)
    (a : (I × I) × (I × I)) (x : Fin 3 → ℤ) :
    coordinateTranslationExpansion v [cubicLeftReplica, cubicRightReplica] a (cubicTranslationInput x) =
      (v a.1.1 (cubicTrilinearInput (x 0) (x 1) (x 1)) *
        v a.1.2 (cubicTrilinearInput (x 0) (x 1) (x 2))) *
      (v a.2.1 (cubicTrilinearInput (x 0) (x 2) (x 1)) *
        v a.2.2 (cubicTrilinearInput (x 0) (x 2) (x 2))) := by
  have h00 : (fun j => cubicTranslationInput x (some j)) = cubicTrilinearInput (x 0) (x 1) (x 1) := by
    funext j
    rcases j with ⟨j, k⟩
    fin_cases j <;> fin_cases k <;> simp [cubicTranslationInput, cubicTrilinearInput]
  have h01 : (fun j => coordinateReplaceInput cubicRightReplica (cubicTranslationInput x) (some j)) =
      cubicTrilinearInput (x 0) (x 1) (x 2) := by
    funext j
    rcases j with ⟨j, k⟩
    fin_cases j <;> fin_cases k <;>
      simp [coordinateReplaceInput, coordinateReplaceIndex, cubicTranslationInput,
        cubicTrilinearInput, cubicRightReplica]
  have h10 : (fun j => coordinateReplaceInput cubicLeftReplica (cubicTranslationInput x) (some j)) =
      cubicTrilinearInput (x 0) (x 2) (x 1) := by
    funext j
    rcases j with ⟨j, k⟩
    fin_cases j <;> fin_cases k <;>
      simp [coordinateReplaceInput, coordinateReplaceIndex, cubicTranslationInput,
        cubicTrilinearInput, cubicLeftReplica, Fin.ext_iff]
  have h11 : (fun j => coordinateReplaceInput cubicRightReplica
      (coordinateReplaceInput cubicLeftReplica (cubicTranslationInput x)) (some j)) =
      cubicTrilinearInput (x 0) (x 2) (x 2) := by
    funext j
    rcases j with ⟨j, k⟩
    fin_cases j <;> fin_cases k <;>
      simp [coordinateReplaceInput, coordinateReplaceIndex, cubicTranslationInput,
        cubicTrilinearInput, cubicLeftReplica, cubicRightReplica]
  simp only [coordinateTranslationExpansion, h00, h01, h10, h11]

namespace NativeMultidegreeNilcharacter

theorem exists_cubic_translation_equivalence :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (V : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p),
      NativeIntegerVectorEquivalence 2 ((p + C) ^ C)
        (fun i => fun x : Fin 3 → ℤ => V.eval i (cubicTrilinearInput (x 0) (x 1 + x 2) (x 1 + x 2)))
        (fun a : Fin V.outputDim × (Fin V.outputDim × Fin V.outputDim × Fin V.outputDim) =>
          fun x : Fin 3 → ℤ => V.eval a.1 (cubicTrilinearInput (x 0) (x 1) (x 1)) *
            ((V.eval a.2.1 (cubicTrilinearInput (x 0) (x 1) (x 2)) *
              V.eval a.2.2.1 (cubicTrilinearInput (x 0) (x 2) (x 1))) *
                V.eval a.2.2.2 (cubicTrilinearInput (x 0) (x 2) (x 2)))) := by
  let : Nonempty CubicReplicatedIndex := ⟨cubicLeftReplica⟩
  obtain ⟨C, hC, hexpand⟩ := exists_translation_expansion_equivalence [cubicLeftReplica, cubicRightReplica]
  refine ⟨C, hC, ?_⟩
  intro p V
  have hnodup : [cubicLeftReplica, cubicRightReplica].Nodup := by
    decide
  have E := (hexpand V hnodup).linearPullbackHom cubicTranslationHom
  have hcard : Fintype.card CubicReplicatedIndex - 1 = 2 := by
    have hc : Fintype.card CubicReplicatedIndex = 3 := by
      calc
        _ = ∑ i : Fin 2, mixedCorrelationDegree 2 i := replicatedIndex_card _
        _ = 3 := by rw [Fin.sum_univ_two]; rfl
    omega
  rw [hcard] at E
  refine ⟨E.left_dimension, ?_, ?_⟩
  · let e : BinaryTensorIndex (Fin V.outputDim) 2 ≃
        (Fin V.outputDim × (Fin V.outputDim × Fin V.outputDim × Fin V.outputDim)) :=
      Equiv.prodAssoc _ _ _
    have hc := Fintype.card_congr e.symm
    exact (congrArg (fun n : ℕ => (n : ℝ)) hc).trans_le E.right_dimension
  · intro i a
    obtain ⟨T⟩ := E.expansion i ((a.1, a.2.1), (a.2.2.1, a.2.2.2))
    have heq : (fun x : Fin 3 → ℤ => V.eval i
        (coordinateTranslatedInput [cubicLeftReplica, cubicRightReplica] (fun j => cubicTranslationHom j x)) *
        star (coordinateTranslationExpansion V.eval [cubicLeftReplica, cubicRightReplica]
          ((a.1, a.2.1), (a.2.2.1, a.2.2.2)) (fun j => cubicTranslationHom j x))) =
        (fun x : Fin 3 → ℤ => V.eval i (cubicTrilinearInput (x 0) (x 1 + x 2) (x 1 + x 2)) *
          star (V.eval a.1 (cubicTrilinearInput (x 0) (x 1) (x 1)) *
            ((V.eval a.2.1 (cubicTrilinearInput (x 0) (x 1) (x 2)) *
              V.eval a.2.2.1 (cubicTrilinearInput (x 0) (x 2) (x 1))) *
                V.eval a.2.2.2 (cubicTrilinearInput (x 0) (x 2) (x 2))))) := by
      funext x
      change V.eval i (coordinateTranslatedInput [cubicLeftReplica, cubicRightReplica] (cubicTranslationInput x)) *
        star (coordinateTranslationExpansion V.eval [cubicLeftReplica, cubicRightReplica]
          ((a.1, a.2.1), (a.2.2.1, a.2.2.2)) (cubicTranslationInput x)) = _
      rw [cubic_translated_input]
      calc
        _ = V.eval i (cubicTrilinearInput (x 0) (x 1 + x 2) (x 1 + x 2)) *
            star ((V.eval a.1 (cubicTrilinearInput (x 0) (x 1) (x 1)) *
              V.eval a.2.1 (cubicTrilinearInput (x 0) (x 1) (x 2))) *
              (V.eval a.2.2.1 (cubicTrilinearInput (x 0) (x 2) (x 1)) *
                V.eval a.2.2.2 (cubicTrilinearInput (x 0) (x 2) (x 2)))) :=
          congrArg (fun z : ℂ => V.eval i (cubicTrilinearInput (x 0) (x 1 + x 2) (x 1 + x 2)) * star z)
            (cubic_translation_expansion V.eval ((a.1, a.2.1), (a.2.2.1, a.2.2.2)) x)
        _ = _ := by simp only [mul_assoc]
    exact ⟨heq ▸ T⟩

end NativeMultidegreeNilcharacter
end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

attribute [local instance] NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff
  NativeVectorCorrelation.lie NativeVectorCorrelation.algebra
  NativeVectorCorrelation.topology NativeVectorCorrelation.topologicalAdd
  NativeVectorCorrelation.continuousSMul NativeVectorCorrelation.hausdorff

theorem map_correlationInput {A B : Type*} (g : A → B) (h n : A) :
    (fun i => g (correlationInput h n i)) = correlationInput (g h) (g n) := by
  funext i
  fin_cases i <;> rfl

namespace NativeCorrelationStructure

variable {s r N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
  (W : NativeCorrelationStructure s r N p f)

theorem mixed_correlation_transfer {K : Type*} [Fintype K] {q : ℝ}
    {eta : K → (Fin 2 → ℤ) → ℂ}
    (E : NativeIntegerVectorEquivalence s q W.mixed.eval eta)
    (hunit : ∀ x, ∑ k, ‖eta k x‖ ^ 2 = 1) (h : W.shifts) :
    ∃ (k : K) (a : Fin (E.selectedExpansion (W.selectedWitness h).coordinate.1 k).count),
      Real.exp (-(p + 2 * q)) ≤
        ‖𝔼 x, multiplicativeDerivative f h.val x * star
          (eta k (correlationInput (h.val.val : ℤ) (x.val : ℤ)) *
            W.family.evalCyclic N (W.selectedWitness h).coordinate.2 h.val x *
            (W.selectedWitness h).test.evalCyclic N (fun _ => x) *
            ((E.selectedExpansion (W.selectedWitness h).coordinate.1 k).test a).eval
              (correlationInput (h.val.val : ℤ) (x.val : ℤ)))‖ := by
  have hinput (x : ZMod N) :
      (fun i => ((correlationInput h.val x i).val : ℤ)) =
        correlationInput (h.val.val : ℤ) (x.val : ℤ) :=
    map_correlationInput (fun z : ZMod N => (z.val : ℤ)) h.val x
  have hcorr : Real.exp (-p) ≤
      ‖𝔼 x, (multiplicativeDerivative f h.val x *
          star (W.family.evalCyclic N (W.selectedWitness h).coordinate.2 h.val x) *
          star ((W.selectedWitness h).test.evalCyclic N (fun _ => x))) *
        star (W.mixed.eval (W.selectedWitness h).coordinate.1
          (correlationInput (h.val.val : ℤ) (x.val : ℤ)))‖ := by
    simpa only [nativeCorrelationResidual, NativeMultidegreeNilcharacter.evalCyclic,
      hinput, mul_assoc, mul_left_comm, mul_comm]
      using (W.selectedWitness h).correlation
  obtain ⟨k, a, hka⟩ := E.transfer_sample_correlation Finset.univ
    (fun x : ZMod N => correlationInput (h.val.val : ℤ) (x.val : ℤ))
    (W.selectedWitness h).coordinate.1
    (fun x => multiplicativeDerivative f h.val x *
      star (W.family.evalCyclic N (W.selectedWitness h).coordinate.2 h.val x) *
      star ((W.selectedWitness h).test.evalCyclic N (fun _ => x)))
    (fun x _ => hunit _) hcorr
  refine ⟨k, a, ?_⟩
  simpa only [star_mul, mul_assoc, mul_left_comm, mul_comm] using hka

end NativeCorrelationStructure

theorem exists_multilinearized_correlation (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {r N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
      (W : NativeCorrelationStructure s r N p f),
      ∃ V : NativeMultidegreeNilcharacter
          (fun _ : ReplicatedIndex (mixedCorrelationDegree s) => 1) ((p + C) ^ C),
        V.dim ≤ 2 ^ (s + 1) * W.mixed.dim ∧
        (∀ (e : ReplicatedPermutation (mixedCorrelationDegree s)) k x,
          V.eval k (fun j => x ((replicatedPermutation (mixedCorrelationDegree s) e).symm j)) =
            V.eval k x) ∧
        ∃ E : NativeIntegerVectorEquivalence s ((p + C) ^ C)
            W.mixed.eval (fun k x => V.eval k (fun j => x j.1)),
          ∀ h : W.shifts,
            ∃ (k : Fin V.outputDim)
              (a : Fin (E.selectedExpansion (W.selectedWitness h).coordinate.1 k).count),
              Real.exp (-(p + 2 * (p + C) ^ C)) ≤
                ‖𝔼 x, multiplicativeDerivative f h.val x * star
                  (V.eval k (fun j => correlationInput (h.val.val : ℤ) (x.val : ℤ) j.1) *
                    W.family.evalCyclic N (W.selectedWitness h).coordinate.2 h.val x *
                    (W.selectedWitness h).test.evalCyclic N (fun _ => x) *
                    ((E.selectedExpansion (W.selectedWitness h).coordinate.1 k).test a).eval
                      (correlationInput (h.val.val : ℤ) (x.val : ℤ)))‖ := by
  obtain ⟨C, hC, hmulti⟩ := NativeMultidegreeNilcharacter.exists_symmetric_multilinearization s
  refine ⟨C, hC, ?_⟩
  intro r N _ p f W
  have hsum : (∑ i, mixedCorrelationDegree s i) = s + 1 := by
    rw [Fin.sum_univ_two]
    change 1 + s = s + 1
    omega
  obtain ⟨V, hdim, hsymm, E⟩ := hmulti (mixedCorrelationDegree s) hsum W.mixed
  exact ⟨V, hdim, hsymm, E, fun h => W.mixed_correlation_transfer E
    (fun x => V.unit_eval (fun j => x j.1)) h⟩

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

theorem exists_absorb_global_cubic_error :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} {D : RationalFilteredNilmanifold L 2 d} {p : ℝ}
      (T : D.Niltest (fun _ : Fin 3 => 1)), T.ComplexityLE p →
      ∀ {Ω : Type*} (S : Finset Ω), S.Nonempty →
      ∀ (x y z : Ω → ℤ) (f : Ω → ℂ), (∀ u ∈ S, ‖f u‖ ≤ 1) →
      Real.exp (-p) ≤ ‖𝔼 u ∈ S, f u * star (T.eval ![x u, y u, z u])‖ →
      ∃ A B D : ℤ → ℤ → ℂ,
        (∀ x y, ‖A x y‖ ≤ 1) ∧ (∀ y z, ‖B y z‖ ≤ 1) ∧ (∀ x z, ‖D x z‖ ≤ 1) ∧
        Real.exp (-((p + C) ^ C)) ≤
          ‖𝔼 u ∈ S, f u * A (x u) (y u) * B (y u) (z u) * D (x u) (z u)‖ := by
  obtain ⟨C, hC, habsorb⟩ := exists_absorb_missing_coordinate_error 2
  refine ⟨C, hC, ?_⟩
  intro L _ _ _ _ _ _ d D p T hT Ω S hS x y z f hf hcorr
  obtain ⟨F, hF, hdep, H, _, hH, _, hfixed⟩ := habsorb T hT
    (Finset.univ : Finset Unit) Finset.univ_nonempty (fun _ => S) (fun _ _ => hS)
    (fun _ u => ![x u, y u, z u]) (fun _ => f) (fun _ _ => hf) (fun _ _ => hcorr)
  obtain ⟨u, hu⟩ := hH
  cases u
  have hc := hfixed () hu
  let A (x y : ℤ) := F 2 ![x, y, 0]
  let B (y z : ℤ) := F 0 ![0, y, z]
  let E (x z : ℤ) := F 1 ![x, 0, z]
  have hzero (x y z : ℤ) : F 0 ![x, y, z] = F 0 ![0, y, z] := by
    apply hdep
    intro i hi
    fin_cases i
    · exact (hi rfl).elim
    · rfl
    · rfl
  have hone (x y z : ℤ) : F 1 ![x, y, z] = F 1 ![x, 0, z] := by
    apply hdep
    intro i hi
    fin_cases i
    · rfl
    · exact (hi rfl).elim
    · rfl
  have htwo (x y z : ℤ) : F 2 ![x, y, z] = F 2 ![x, y, 0] := by
    apply hdep
    intro i hi
    fin_cases i
    · rfl
    · rfl
    · exact (hi rfl).elim
  have heq (u : Ω) : (∏ i, F i ![x u, y u, z u]) = A (x u) (y u) * B (y u) (z u) * E (x u) (z u) := by
    rw [Fin.prod_univ_three, hzero, hone, htwo]
    dsimp only [A, B, E]
    ring
  refine ⟨A, B, E, (fun x y => hF 2 _), (fun y z => hF 0 _), (fun x z => hF 1 _), ?_⟩
  simpa only [heq, mul_assoc] using hc

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def cubicFirstReplica : CubicReplicatedIndex := ⟨0, ⟨0, by decide⟩⟩

def cubicDiagonalCorner (i : Fin 8) (x : Fin 2 → ℤ) : CubicReplicatedIndex → ℤ :=
  ![cubicTrilinearInput (x 1) (x 1) (x 1),
    cubicTrilinearInput (x 1) (x 1) (x 0),
    cubicTrilinearInput (x 1) (x 0) (x 1),
    cubicTrilinearInput (x 1) (x 0) (x 0),
    cubicTrilinearInput (x 0) (x 1) (x 1),
    cubicTrilinearInput (x 0) (x 1) (x 0),
    cubicTrilinearInput (x 0) (x 0) (x 1),
    cubicTrilinearInput (x 0) (x 0) (x 0)] i

namespace NativeMultidegreeNilcharacter

variable {p : ℝ} (W : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p)

noncomputable def cubicDiagonalTensor (a : Fin 8 → Fin W.outputDim) (x : Fin 2 → ℤ) : ℂ :=
  ∏ i, W.eval (a i) (cubicDiagonalCorner i x)

theorem cubicDiagonalTensor_norm (a : Fin 8 → Fin W.outputDim) (x : Fin 2 → ℤ) :
    ‖W.cubicDiagonalTensor a x‖ ≤ 1 := by
  rw [cubicDiagonalTensor, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => W.norm_eval _ _)

theorem cubicDiagonalTensor_unit (x : Fin 2 → ℤ) :
    ∑ a : Fin 8 → Fin W.outputDim, ‖W.cubicDiagonalTensor a x‖ ^ 2 = 1 := by
  simp only [cubicDiagonalTensor, norm_prod, ← Finset.prod_pow]
  calc
    _ = ∏ i : Fin 8, ∑ a : Fin W.outputDim, ‖W.eval a (cubicDiagonalCorner i x)‖ ^ 2 :=
      (Fintype.prod_sum _).symm
    _ = 1 := by simp only [W.unit_eval, Finset.prod_const_one]

end NativeMultidegreeNilcharacter
end Erdos3

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

noncomputable def cubicReflectionSource {p : ℝ}
    (V : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p)
    (c : ℤ) (a : Fin V.outputDim × Fin V.outputDim) (x : Fin 3 → ℤ) : ℂ :=
  V.eval a.1 (cubicTrilinearInput (x 0) (c - x 0 - x 1) (x 2)) *
    star (V.eval a.2 (cubicTrilinearInput (x 1) (c - x 0 - x 1) (x 2)))

noncomputable def cubicReflectionTarget {p : ℝ}
    (V : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p)
    (c : ℤ) (a : (Fin V.outputDim × Fin V.outputDim) × (Fin V.outputDim × Fin V.outputDim))
    (x : Fin 3 → ℤ) : ℂ :=
  V.eval a.1.1 (cubicTrilinearInput (x 0) (c - x 0) (x 2)) *
    star (V.eval a.2.1 (cubicTrilinearInput (x 1) (c - x 1) (x 2))) *
    star (V.eval a.1.2 (cubicTrilinearInput (x 0) (x 1) (x 2))) *
    V.eval a.2.2 (cubicTrilinearInput (x 1) (x 0) (x 2))

theorem exists_cubic_reflected_factor_equivalence :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (V : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p) (c : ℤ),
      NativeIntegerVectorEquivalence 2 ((p + C) ^ C)
        (fun i (x : Fin 3 → ℤ) => V.eval i (cubicTrilinearInput (x 0) (c - x 0 - x 1) (x 2)))
        (fun a : Fin V.outputDim × Fin V.outputDim => fun x =>
          V.eval a.1 (cubicTrilinearInput (x 0) (c - x 0) (x 2)) *
            star (V.eval a.2 (cubicTrilinearInput (x 0) (x 1) (x 2)))) := by
  obtain ⟨C, hC, hadd⟩ := exists_addition_equivalence (fun _ : CubicReplicatedIndex => 1)
  refine ⟨C, hC, ?_⟩
  intro p V c
  let A : Option CubicReplicatedIndex → Fin 3 → ℤ := fun j => match j with
    | none => ![0, 1, 0]
    | some j => if j.1 = 0 then ![1, 0, 0] else if j.2.val = 0 then ![-1, -1, 0] else ![0, 0, 1]
  let b : Option CubicReplicatedIndex → ℤ := fun j => match j with
    | none => 0
    | some j => if j.1 = 0 then 0 else if j.2.val = 0 then c else 0
  have hne : cubicRightReplica ≠ cubicLeftReplica := by decide
  simp only [cubicRightReplica, cubicLeftReplica] at hne
  have hsum (x : Fin 3 → ℤ) :
      coordinateAdditionInputs cubicLeftReplica (integerAffineMap A b x) 0 =
        cubicTrilinearInput (x 0) (c - x 0) (x 2) := by
    funext j
    rcases j with ⟨j, k⟩
    fin_cases j <;> fin_cases k <;>
      simp [coordinateAdditionInputs, integerAffineMap, A, b, cubicLeftReplica,
        cubicTrilinearInput, Fin.sum_univ_three, hne]
    ring
  have hleft (x : Fin 3 → ℤ) :
      coordinateAdditionInputs cubicLeftReplica (integerAffineMap A b x) 1 =
        cubicTrilinearInput (x 0) (c - x 0 - x 1) (x 2) := by
    funext j
    rcases j with ⟨j, k⟩
    fin_cases j <;> fin_cases k <;>
      simp [coordinateAdditionInputs, integerAffineMap, A, b, cubicLeftReplica,
        cubicTrilinearInput, Fin.sum_univ_three]
    ring
  have hright (x : Fin 3 → ℤ) :
      coordinateAdditionInputs cubicLeftReplica (integerAffineMap A b x) 2 =
        cubicTrilinearInput (x 0) (x 1) (x 2) := by
    funext j
    rcases j with ⟨j, k⟩
    fin_cases j <;> fin_cases k <;>
      simp [coordinateAdditionInputs, integerAffineMap, A, b, cubicLeftReplica,
        cubicTrilinearInput, Fin.sum_univ_three, hne]
  have hdegree : (∑ _ : CubicReplicatedIndex, 1) - 1 = 2 := by
    have hc : Fintype.card CubicReplicatedIndex = 3 := by
      calc
        _ = ∑ i : Fin 2, mixedCorrelationDegree 2 i := replicatedIndex_card _
        _ = 3 := by rw [Fin.sum_univ_two]; rfl
    simp [hc]
  have E := (hadd V cubicLeftReplica rfl).affinePullback A b
  have E' : NativeIntegerVectorEquivalence 2 ((p + C) ^ C)
      (fun i (x : Fin 3 → ℤ) => V.eval i (cubicTrilinearInput (x 0) (c - x 0) (x 2)))
      (fun a : Fin V.outputDim × Fin V.outputDim => fun x =>
        V.eval a.1 (cubicTrilinearInput (x 0) (c - x 0 - x 1) (x 2)) *
          V.eval a.2 (cubicTrilinearInput (x 0) (x 1) (x 2))) := by
    simpa only [hdegree, coordinateSumVector, coordinateTensorVector, hsum, hleft, hright] using E
  refine ⟨E'.left_dimension, E'.right_dimension, ?_⟩
  intro i a
  obtain ⟨R⟩ := E'.symm.expansion (i, a.2) a.1
  have heq : (fun x : Fin 3 → ℤ =>
      (V.eval i (cubicTrilinearInput (x 0) (c - x 0 - x 1) (x 2)) *
        V.eval a.2 (cubicTrilinearInput (x 0) (x 1) (x 2))) *
          star (V.eval a.1 (cubicTrilinearInput (x 0) (c - x 0) (x 2)))) =
      (fun x => V.eval i (cubicTrilinearInput (x 0) (c - x 0 - x 1) (x 2)) *
        star (V.eval a.1 (cubicTrilinearInput (x 0) (c - x 0) (x 2)) *
          star (V.eval a.2 (cubicTrilinearInput (x 0) (x 1) (x 2))))) := by
    funext x
    simp only [star_mul, star_star]
    ring
  exact ⟨heq ▸ R⟩

theorem exists_cubic_reflected_pair_equivalence :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (V : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p) (c : ℤ),
      NativeIntegerVectorEquivalence 2 ((p + C) ^ C)
        (V.cubicReflectionSource c) (V.cubicReflectionTarget c) := by
  obtain ⟨a, _, hfactor⟩ := exists_cubic_reflected_factor_equivalence
  obtain ⟨b, _, htensor⟩ := NativeIntegerVectorEquivalence.exists_tensor_budget
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (((X + Polynomial.C a) ^ a + Polynomial.C b) ^ b)
  refine ⟨C, hC, ?_⟩
  intro p V c
  have hp : 0 ≤ p := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  let q := (p + a) ^ a
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have E := hfactor V c
  have F := (E.coordinatePullback (![1, 0, 2] : Fin 3 → Fin 3)).conjugate
  have R := htensor hq E F
  have hcost : (q + b) ^ b ≤ (p + C) ^ C := by
    simpa [X, q, Polynomial.eval₂_pow] using hbudget p hp
  have hsub (x : Fin 3 → ℤ) : c - x 1 - x 0 = c - x 0 - x 1 := by abel
  unfold cubicReflectionSource cubicReflectionTarget
  simpa only [Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    hsub, star_mul, star_star, mul_assoc, mul_comm, mul_left_comm] using R.mono hcost

theorem cubic_reflection_target_unit {p : ℝ}
    (V : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p)
    (c : ℤ) (x : Fin 3 → ℤ) :
    (∑ a, ‖V.cubicReflectionTarget c a x‖ ^ 2) = 1 := by
  have heq (a : (Fin V.outputDim × Fin V.outputDim) × (Fin V.outputDim × Fin V.outputDim)) :
      V.cubicReflectionTarget c a x =
        (V.eval a.1.1 (cubicTrilinearInput (x 0) (c - x 0) (x 2)) *
          star (V.eval a.1.2 (cubicTrilinearInput (x 0) (x 1) (x 2)))) *
        star (V.eval a.2.1 (cubicTrilinearInput (x 1) (c - x 1) (x 2)) *
          star (V.eval a.2.2 (cubicTrilinearInput (x 1) (x 0) (x 2)))) := by
    simp only [cubicReflectionTarget, star_mul, star_star]
    ring
  simp only [heq, norm_mul, norm_star, mul_pow, Fintype.sum_prod_type,
    ← Finset.mul_sum, V.unit_eval, mul_one]

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3

theorem cubicTrilinearInput_reverse (h u v : ℤ) :
    (fun j => cubicTrilinearInput h u v
      ((replicatedPermutation (mixedCorrelationDegree 2) (fun _ => Fin.revPerm)).symm j)) =
        cubicTrilinearInput h v u := by
  funext j
  rcases j with ⟨j, k⟩
  change cubicTrilinearInput h u v ⟨j, Fin.rev k⟩ = cubicTrilinearInput h v u ⟨j, k⟩
  fin_cases j
  · rfl
  · fin_cases k <;> rfl

theorem NativeMultidegreeNilcharacter.eval_cubicTrilinearInput_swap {p : ℝ}
    (V : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p)
    (hsymm : ∀ (e : ReplicatedPermutation (mixedCorrelationDegree 2)) i x,
      V.eval i (fun j => x ((replicatedPermutation (mixedCorrelationDegree 2) e).symm j)) =
        V.eval i x)
    (i : Fin V.outputDim) (h u v : ℤ) :
    V.eval i (cubicTrilinearInput h u v) = V.eval i (cubicTrilinearInput h v u) := by
  have hswap := hsymm (fun _ => Fin.revPerm) i (cubicTrilinearInput h u v)
  rw [cubicTrilinearInput_reverse] at hswap
  exact hswap.symm

end Erdos3

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

theorem exists_cubic_doubled_reflected_equivalence :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (V : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p) (c : ℤ),
      NativeIntegerVectorEquivalence 2 ((p + C) ^ C)
        (fun a : (Fin V.outputDim × Fin V.outputDim) × (Fin V.outputDim × Fin V.outputDim) =>
          fun x => V.cubicReflectionSource c a.1 x * V.cubicReflectionSource c a.2 x)
        (fun a : ((Fin V.outputDim × Fin V.outputDim) × (Fin V.outputDim × Fin V.outputDim)) ×
            ((Fin V.outputDim × Fin V.outputDim) × (Fin V.outputDim × Fin V.outputDim)) =>
          fun x => V.cubicReflectionTarget c a.1 x * V.cubicReflectionTarget c a.2 x) := by
  obtain ⟨a, _, hpair⟩ := exists_cubic_reflected_pair_equivalence
  obtain ⟨b, _, htensor⟩ := NativeIntegerVectorEquivalence.exists_tensor_budget
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (((X + Polynomial.C a) ^ a + Polynomial.C b) ^ b)
  refine ⟨C, hC, ?_⟩
  intro p V c
  have hp : 0 ≤ p := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  let q := (p + a) ^ a
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hcost : (q + b) ^ b ≤ (p + C) ^ C := by
    simpa [X, q, Polynomial.eval₂_pow] using hbudget p hp
  exact (htensor hq (hpair V c) (hpair V c)).mono hcost

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

attribute [local instance] NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

noncomputable def NativeMultidegreeNilcharacter.cubicAntisymmetricPair {p : ℝ}
    (V : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p)
    (i j : Fin V.outputDim × Fin V.outputDim) (h n k : ℤ) : ℂ :=
  (star (V.eval i.1 (cubicTrilinearInput h n k)) * V.eval j.1 (cubicTrilinearInput n h k)) *
    (star (V.eval i.2 (cubicTrilinearInput h n k)) * V.eval j.2 (cubicTrilinearInput n h k))

theorem exists_cubic_antisymmetric_transfer :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (V : NativeMultidegreeNilcharacter (fun _ : CubicReplicatedIndex => 1) p)
      (c : ℤ) (i j : Fin V.outputDim) {Ω : Type*} (S : Finset Ω), S.Nonempty →
      ∀ (x y z : Ω → ℤ) (a b d : ℤ → ℤ → ℂ),
      (∀ x z, ‖a x z‖ ≤ 1) → (∀ y z, ‖b y z‖ ≤ 1) → (∀ x y, ‖d x y‖ ≤ 1) →
      Real.exp (-p) ≤ ‖𝔼 u ∈ S,
        (V.cubicReflectionSource c (i, i) ![x u, y u, z u] *
          V.cubicReflectionSource c (j, j) ![x u, y u, z u]) *
            a (x u) (z u) * b (y u) (z u) * d (x u) (y u)‖ →
      ∃ (i' j' : Fin V.outputDim × Fin V.outputDim) (A B D : ℤ → ℤ → ℂ),
        (∀ x z, ‖A x z‖ ≤ 1) ∧ (∀ y z, ‖B y z‖ ≤ 1) ∧ (∀ x y, ‖D x y‖ ≤ 1) ∧
        Real.exp (-((p + C) ^ C)) ≤ ‖𝔼 u ∈ S,
          V.cubicAntisymmetricPair i' j' (x u) (y u) (z u) *
            A (x u) (z u) * B (y u) (z u) * D (x u) (y u)‖ := by
  obtain ⟨e, _, hcompare⟩ := NativeMultidegreeNilcharacter.exists_cubic_doubled_reflected_equivalence
  obtain ⟨d₀, _, habsorb⟩ := exists_absorb_global_cubic_error
  let X : Polynomial ℕ := Polynomial.X
  let Q := (X + Polynomial.C e) ^ e
  let R := X + 2 * Q + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((R + Polynomial.C d₀) ^ d₀)
  refine ⟨C, hC, ?_⟩
  intro p V c i j Ω S hS x y z a b d ha hb hd hcorr
  have hp : 0 ≤ p := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  let q := (p + e) ^ e
  let r := p + 2 * q + 2
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hqr : q ≤ r := by dsimp only [r]; linarith only [hp, hq]
  have hpr : p + 2 * q ≤ r := by dsimp only [r]; linarith
  let E := (hcompare V c).conjugate
  have hunit (u : Ω) :
      (∑ k : ((Fin V.outputDim × Fin V.outputDim) × (Fin V.outputDim × Fin V.outputDim)) ×
          ((Fin V.outputDim × Fin V.outputDim) × (Fin V.outputDim × Fin V.outputDim)),
        ‖star (V.cubicReflectionTarget c k.1 ![x u, y u, z u] *
        V.cubicReflectionTarget c k.2 ![x u, y u, z u])‖ ^ 2) = 1 := by
    simp only [norm_star, norm_mul, mul_pow]
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, V.cubic_reflection_target_unit, mul_one]
  obtain ⟨k, l, htransfer⟩ := E.transfer_sample_correlation S (fun u => ![x u, y u, z u])
    ((i, i), (j, j)) (fun u => a (x u) (z u) * b (y u) (z u) * d (x u) (y u))
    (fun u _ => hunit u) (by
      simpa only [star_star, mul_assoc, mul_comm, mul_left_comm] using hcorr)
  let T := (E.selectedExpansion ((i, i), (j, j)) k).test l
  let I := (k.1.1.2, k.2.1.2)
  let J := (k.1.2.2, k.2.2.2)
  let A (x z : ℤ) := (a x z * V.eval k.1.1.1 (cubicTrilinearInput x (c - x) z)) *
    V.eval k.2.1.1 (cubicTrilinearInput x (c - x) z)
  let B (y z : ℤ) := (b y z * star (V.eval k.1.2.1 (cubicTrilinearInput y (c - y) z))) *
    star (V.eval k.2.2.1 (cubicTrilinearInput y (c - y) z))
  let F (u : Ω) := V.cubicAntisymmetricPair I J (x u) (y u) (z u) *
    A (x u) (z u) * B (y u) (z u) * d (x u) (y u)
  have mul_bound {left right : ℝ} (hleft : left ≤ 1) (hright : 0 ≤ right)
      (hright_one : right ≤ 1) : left * right ≤ 1 :=
    (mul_le_of_le_one_left hright hleft).trans hright_one
  have hA (x z : ℤ) : ‖A x z‖ ≤ 1 := by
    simp only [A, norm_mul]
    exact mul_bound (mul_bound (ha x z) (norm_nonneg _) (V.norm_eval _ _))
      (norm_nonneg _) (V.norm_eval _ _)
  have hB (y z : ℤ) : ‖B y z‖ ≤ 1 := by
    simp only [B, norm_mul, norm_star]
    exact mul_bound (mul_bound (hb y z) (norm_nonneg _) (V.norm_eval _ _))
      (norm_nonneg _) (V.norm_eval _ _)
  have hcross (x y z : ℤ) : ‖V.cubicAntisymmetricPair I J x y z‖ ≤ 1 := by
    simp only [NativeMultidegreeNilcharacter.cubicAntisymmetricPair, norm_mul, norm_star]
    exact mul_bound (mul_bound (V.norm_eval _ _) (norm_nonneg _) (V.norm_eval _ _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_bound (V.norm_eval _ _) (norm_nonneg _) (V.norm_eval _ _))
  have hF (u : Ω) : ‖F u‖ ≤ 1 := by
    simp only [F, norm_mul]
    exact mul_bound
      (mul_bound (mul_bound (hcross _ _ _) (norm_nonneg _) (hA _ _))
        (norm_nonneg _) (hB _ _)) (norm_nonneg _) (hd _ _)
  have hT : T.ComplexityLE r := ((E.selectedExpansion ((i, i), (j, j)) k).complexity l).mono hqr
  have hF_eq (u : Ω) :
      (a (x u) (z u) * b (y u) (z u) * d (x u) (y u)) *
        (V.cubicReflectionTarget c k.1 ![x u, y u, z u] *
          V.cubicReflectionTarget c k.2 ![x u, y u, z u]) = F u := by
    simp only [F, A, B, I, J, NativeMultidegreeNilcharacter.cubicAntisymmetricPair,
      NativeMultidegreeNilcharacter.cubicReflectionTarget, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hFcorr : Real.exp (-r) ≤ ‖𝔼 u ∈ S, F u * star (T.eval ![x u, y u, z u])‖ := by
    simp only [star_star] at htransfer
    change Real.exp (-(p + 2 * q)) ≤ ‖𝔼 u ∈ S,
      ((a (x u) (z u) * b (y u) (z u) * d (x u) (y u)) *
        (V.cubicReflectionTarget c k.1 ![x u, y u, z u] *
          V.cubicReflectionTarget c k.2 ![x u, y u, z u])) *
            star (T.eval ![x u, y u, z u])‖ at htransfer
    have hlarge := (Real.exp_le_exp.mpr (neg_le_neg hpr)).trans htransfer
    simpa only [hF_eq] using hlarge
  obtain ⟨A₁, B₁, D₁, hP, hQ, hR, hfinal⟩ := habsorb T hT S hS x y z F (fun u _ => hF u) hFcorr
  have hcost : (r + d₀) ^ d₀ ≤ (p + C) ^ C := by
    simpa [X, Q, R, q, r, Polynomial.eval₂_pow] using hbudget p hp
  refine ⟨I, J, (fun x z => A x z * D₁ x z), (fun y z => B y z * B₁ y z),
    (fun x y => d x y * A₁ x y), ?_, ?_, ?_, ?_⟩
  · intro x z
    rw [norm_mul]
    exact mul_bound (hA x z) (norm_nonneg _) (hR x z)
  · intro y z
    rw [norm_mul]
    exact mul_bound (hB y z) (norm_nonneg _) (hQ y z)
  · intro x y
    rw [norm_mul]
    exact mul_bound (hd x y) (norm_nonneg _) (hP x y)
  · simpa only [F, mul_assoc, mul_comm, mul_left_comm] using
      (Real.exp_le_exp.mpr (neg_le_neg hcost)).trans hfinal

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CommonFixedNativeSquareFamily
noncomputable section
namespace OAI

section

namespace Erdos3

open Module NilpotentLieFiltration NilpotentLieBCHGroup VectorPolynomial CircleFourier
open scoped TensorProduct BigOperators

universe uσ uL

def UniformNativeBiasedSquareSpec (s C : ℕ) : Prop :=
  ∀ (hs : 1 ≤ s) {σ : Type uσ} {L : Type uL}
    [Fintype σ] [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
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
    (p : ℝ) (_hp : 0 ≤ p) (T : D.Niltest (fun _ : σ => 1)) (_hT : T.ComplexityLE p),
    ∃ (e : Basis (Fin (finrank ℚ L)) ℚ L) (ω : Fin (finrank ℚ L) → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
      (N : ℕ) (hN : 0 < N)
      (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates
        (D.filtration.squareFinBasis e ω (hF 2)) (D.filtration.squareLattice D.lattice))
      (hout : bchSubgroupCoordinates (D.filtration.squareFinBasis e ω (hF 2))
        (D.filtration.squareLattice D.lattice) ⊆ denominatorGrid N),
      (∀ i j, rationalLogHeight (D.basis.repr (e i) j) ≤ p + 1) ∧
      (D.filtration.squareFiltration.topQuotientModel
        (D.filtration.squareFinBasis e ω (hF 2)) (squareFinWeight ω)
        (D.filtration.squareFinBasis_layers e ω hF)
        (D.filtration.squareLattice D.lattice) N hN hin hout).GeometryComplexityLE (squareGeometryBudget p) ∧
      ∀ (g : D.filtration.RealAdaptedPolynomialGroup (fun _ : σ => 1)),
        D.filtration.nativePolynomialOrbit (fun _ => 1) g = T.orbit →
      ∀ (η : L →ₗ[ℚ] ℚ),
        (∀ z ∈ D.filtration.realification.subgroup (s + 1), ∀ x,
          T.observable (z • x) = character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) *
            T.observable x) →
      ∀ (h : σ → ℤ) (A : Finset (σ → ℤ)), A.Nonempty →
        Real.exp (-(2 * p + 1)) ≤ ‖𝔼 x ∈ A, T.eval (x + h) * star (T.eval x)‖ →
        D.HasNativeBiasedSquareInModel
          (D.filtration.squareFinBasis e ω (hF 2)) (squareFinWeight ω)
          (D.filtration.squareFinBasis_layers e ω hF) N hN hin hout hs g η A h ((p + C) ^ C)

theorem exists_uniform_native_biased_square (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ UniformNativeBiasedSquareSpec.{uσ, uL} s C := by
  obtain ⟨a, _, hnorm⟩ := exists_native_normalized_square.{uσ, 0, uL} s
  obtain ⟨b, _, hleft⟩ := exists_bounded_normalization_left_lipschitz (s + 1) a
  obtain ⟨c, _, hrec⟩ := exists_rationalReconstructionLipschitzBound_exp s
  obtain ⟨d, _, hbudget⟩ := exists_normalizedSquareComplexityBudget_bound a b c
  obtain ⟨v, _, hvertical⟩ := exists_verticalDecompositionBudget_bound
  let R : Polynomial ℕ := (Polynomial.X + Polynomial.C d) ^ d +
    (Polynomial.X + 1 + Polynomial.C a) ^ a + 2 * Polynomial.X + 2
  let P : Polynomial ℕ := R + (R + Polynomial.C v) ^ v + 2 * Polynomial.X + 2
  obtain ⟨C, hC, hfinal⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro hs σ L _ _ _ n _ _ _ _ D _ _ _ _ _ _ _ _ p hp T hT
  let q := (p + d) ^ d + (p + 1 + a) ^ a + 2 * p + 2
  have hd0 : 0 ≤ (p + d) ^ d := by positivity
  have ha0 : 0 ≤ (p + 1 + a) ^ a := by positivity
  have hdq : (p + d) ^ d ≤ q := by dsimp [q]; linarith
  have haq : (p + 1 + a) ^ a ≤ q := by dsimp [q]; linarith
  have hpq : 2 * p + 2 ≤ q := by dsimp [q]; linarith
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hv := hvertical q hq
  have hpow : 0 ≤ (q + v) ^ v := by positivity
  have hfinal' : q + (q + v) ^ v + 2 * p + 2 ≤ (p + C) ^ C := by
    simpa [P, R, q, Polynomial.eval₂_pow] using hfinal p hp
  have hqC : q ≤ (p + C) ^ C := by linarith
  have hvC : verticalDecompositionBudget q ≤ (p + C) ^ C := by linarith
  have hbC : 2 * p + 2 + verticalDecompositionBudget q ≤ (p + C) ^ C := by linarith
  obtain ⟨e, ω, hF, N, hN, hin, hout, he, hgeom, hconstruct⟩ :=
    D.exists_uniform_square_niltest_with_budget T hp hT a b c hrec
  obtain ⟨A₀, _, hA₀, hLip⟩ := hleft D p hp hT.1
  refine ⟨e, ω, hF, N, hN, hin, hout, he, hgeom, ?_⟩
  intro g hg η hvert h A hA hbias
  obtain ⟨ε, γ, hγ, hε, r, hf, hsecond, hderivative⟩ :=
    hnorm D e ω hF p hp hT.1 (fun i => (h i : ℚ)) g
  let qr := D.filtration.squareFiltration.nativePolynomialOrbit (fun _ : σ => 1) r
  obtain ⟨S, hOrbit, hObs, _, hS, hSval⟩ := hconstruct ε qr
    (fun z => ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle))
    hvert A₀ hA₀ (hLip ε hε)
  have hEval (x : σ → ℤ) : S.eval x = T.eval (x + h) * star (T.eval x) := by
    apply (hSval x).trans
    have hprod := D.filtration.nativeNormalizedSquareObservable_product (fun _ => 1)
      D.lattice h ε γ hγ T.observable g r hf hsecond x
    rw [hg] at hprod
    exact hprod
  have herror : (Real.exp (-(2 * p + 1)) / 2)⁻¹ ≤ Real.exp q := by
    have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      _ = 2 * Real.exp (2 * p + 1) := by rw [inv_div, Real.exp_neg, div_inv_eq_mul]
      _ ≤ Real.exp 1 * Real.exp (2 * p + 1) :=
        mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg _)
      _ = Real.exp (2 * p + 2) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr hpq
  have hc : Real.exp (-(2 * p + 1)) ≤ ‖finiteCorrelation A (fun _ => 1) S.eval‖ := by
    rw [norm_finiteCorrelation_one]
    have hmean : (𝔼 x ∈ A, S.eval x) = 𝔼 x ∈ A, T.eval (x + h) * star (T.eval x) :=
      Finset.expect_congr rfl (fun x _ => hEval x)
    rw [hmean]
    exact hbias
  obtain ⟨ξ, V, hV, hVO, hheight, hchar, hint, hrestriction, hCorr⟩ :=
    D.filtration.exists_correlating_square_vertical_mode D.lattice
      (D.filtration.squareFinBasis e ω (hF 2)) (squareFinWeight ω)
      (D.filtration.squareFinBasis_layers e ω hF) N hN hin hout
      hs (fun _ : σ => 1) ε η T.observable hvert r S hOrbit hObs hq
      (hS.mono ((hbudget p hp).trans hdq)) (Real.exp_pos _) herror hA
      (fun _ => 1) (fun _ _ => by norm_num) hc
  refine ⟨ε, γ, hγ, (fun i => (hε i).trans (Real.exp_le_exp.mpr (haq.trans hqC))),
    r, hf, hsecond, ?_, ξ, V, hVO, hV.mono hqC,
    (fun i => (hheight i).trans hvC), hchar, hint, hrestriction, ?_⟩
  · simpa only [Rat.cast_intCast] using hderivative
  · rw [norm_finiteCorrelation_one] at hCorr
    apply le_trans _ hCorr
    calc
      _ ≤ Real.exp ((-(2 * p + 1) - verticalDecompositionBudget q) - 1) := by
        apply Real.exp_le_exp.mpr
        linarith
      _ ≤ Real.exp (-(2 * p + 1) - verticalDecompositionBudget q) / 2 := exp_sub_one_le_half_exp _
      _ = _ := by rw [Real.exp_sub]; ring

end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieFiltration NilpotentLieBCHGroup VectorPolynomial CircleFourier
open scoped TensorProduct BigOperators

universe uσ uL

def CommonNativeSquareFamilySpec (s C : ℕ) : Prop :=
  ∀ (hs : 1 ≤ s) {σ : Type uσ} {L : Type uL}
    [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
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
    (p : ℝ) (_hp : 0 ≤ p) (T : D.Niltest (fun _ : σ => 1)) (_hT : T.ComplexityLE p),
    ∃ (e : Basis (Fin (finrank ℚ L)) ℚ L) (ω : Fin (finrank ℚ L) → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
      (N : ℕ) (hN : 0 < N)
      (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates
        (D.filtration.squareFinBasis e ω (hF 2)) (D.filtration.squareLattice D.lattice))
      (hout : bchSubgroupCoordinates (D.filtration.squareFinBasis e ω (hF 2))
        (D.filtration.squareLattice D.lattice) ⊆ denominatorGrid N),
      (∀ i j, rationalLogHeight (D.basis.repr (e i) j) ≤ p + 1) ∧
      (D.filtration.squareFiltration.topQuotientModel
        (D.filtration.squareFinBasis e ω (hF 2)) (squareFinWeight ω)
        (D.filtration.squareFinBasis_layers e ω hF)
        (D.filtration.squareLattice D.lattice) N hN hin hout).GeometryComplexityLE (squareGeometryBudget p) ∧
      ∀ (g : D.filtration.RealAdaptedPolynomialGroup (fun _ : σ => 1)),
        D.filtration.nativePolynomialOrbit (fun _ => 1) g = T.orbit →
      ∀ (η : L →ₗ[ℚ] ℚ),
        (∀ z ∈ D.filtration.realification.subgroup (s + 1), ∀ x,
          T.observable (z • x) = character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) *
            T.observable x) →
      ∀ (origin : σ → ℤ) (lengths : σ → ℕ), (∀ i, 0 < lengths i) →
        (Fintype.card σ : ℝ) ≤ p →
        Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox origin lengths, T.eval x‖ →
        ∃ H : Finset (σ → ℤ), H.Nonempty ∧
          Real.exp (-((p + C) ^ C)) * (∏ i, (lengths i : ℝ)) ≤ H.card ∧
          ∀ h ∈ H,
            (∀ i, |(h i : ℝ)| ≤ lengths i) ∧
            (∀ i, Real.exp (-((p + C) ^ C)) * lengths i <
              (((lengths i : ℤ) - |h i|).toNat : ℝ)) ∧
            D.HasNativeBiasedSquareInModel
              (D.filtration.squareFinBasis e ω (hF 2)) (squareFinWeight ω)
              (D.filtration.squareFinBasis_layers e ω hF) N hN hin hout hs g η
              (derivativeSupport (translatedIntegerBox origin lengths) h) h ((p + C) ^ C)

theorem exists_common_native_square_family (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ CommonNativeSquareFamilySpec.{uσ, uL} s C := by
  obtain ⟨a, _, hsingle⟩ := exists_uniform_native_biased_square.{uσ, uL} s
  let P : Polynomial ℕ := (Polynomial.X + Polynomial.C a) ^ a + 5 * Polynomial.X + 6
  obtain ⟨C, hC, hfinal⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro hs σ L _ _ _ _ n _ _ _ _ D _ _ _ _ _ _ _ _ p hp T hT
  have hbound : (p + a) ^ a + 5 * p + 6 ≤ (p + C) ^ C := by
    simpa [P, Polynomial.eval₂_pow] using hfinal p hp
  have hpow : 0 ≤ (p + a) ^ a := by positivity
  have haC : (p + a) ^ a ≤ (p + C) ^ C := by linarith
  have h5 : 5 * p + 6 ≤ (p + C) ^ C := by linarith
  have h4 : 4 * p + 6 ≤ (p + C) ^ C := by linarith
  obtain ⟨e, ω, hF, N, hN, hin, hout, he, hgeom, hconstruct⟩ := hsingle hs D p hp T hT
  refine ⟨e, ω, hF, N, hN, hin, hout, he, hgeom, ?_⟩
  intro g hg η hvert origin lengths hlengths hσ hbias
  obtain ⟨H, hH, hcount, hgood⟩ := exists_many_biased_box_shifts origin lengths hlengths T.eval hp hσ
    (fun x _ => T.eval_budget hT x) hbias
  refine ⟨H, hH, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg h4))
      (Finset.prod_nonneg (fun i _ => Nat.cast_nonneg (lengths i)))).trans hcount
  · intro h hh
    obtain ⟨hbox, hsides, hmean⟩ := hgood h hh
    refine ⟨hbox, ?_, ?_⟩
    · intro i
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg h5))
        (Nat.cast_nonneg (lengths i))).trans_lt (hsides i)
    · have hA : (derivativeSupport (translatedIntegerBox origin lengths) h).Nonempty := by
        by_contra hn
        rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.expect_empty, norm_zero] at hmean
        exact (not_le_of_gt (Real.exp_pos _)) hmean
      exact RationalFilteredNilmanifold.HasNativeBiasedSquareInModel.mono D
        (D.filtration.squareFinBasis e ω (hF 2)) (squareFinWeight ω)
        (D.filtration.squareFinBasis_layers e ω hF) N hN hin hout
        (hconstruct g hg η hvert h (derivativeSupport (translatedIntegerBox origin lengths) h) hA hmean) haC

end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieFiltration NilpotentLieBCHGroup VectorPolynomial CircleFourier
open scoped TensorProduct BigOperators

universe uσ uL

namespace RationalFilteredNilmanifold

theorem HasNativeFactoredSquareInModel.mono
    {σ : Type uσ} {L : Type uL} [Fintype σ] [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    (D : RationalFilteredNilmanifold L (s + 1) d)
    {m : ℕ} (bs : Basis (Fin m) ℚ D.filtration.squareLieSubalgebra) (v : Fin m → ℕ)
    (hls : ∀ j, D.filtration.squareFiltration.layer j = Submodule.span ℚ (bs '' {i | j ≤ v i}))
    (N : ℕ) (hN : 0 < N)
    (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates bs (D.filtration.squareLattice D.lattice))
    (hout : bchSubgroupCoordinates bs (D.filtration.squareLattice D.lattice) ⊆ denominatorGrid N)
    {hs : 1 ≤ s} {g : D.filtration.RealAdaptedPolynomialGroup (fun _ : σ => 1)}
    {η : L →ₗ[ℚ] ℚ} {S : σ → ℝ} {h : σ → ℤ} {p q p' q' : ℝ}
    (hdata : D.HasNativeFactoredSquareInModel bs v hls N hN hin hout hs g η S h p q)
    (hpp : p ≤ p') (hqq : q ≤ q') (hS : ∀ i, 0 < S i) :
    D.HasNativeFactoredSquareInModel bs v hls N hN hin hout hs g η S h p' q' := by
  obtain ⟨ε, γ, hγ, hε, r, hf, hsecond, hderivative, ξ, hheight, hrestriction, hfactor⟩ := hdata
  refine ⟨ε, γ, hγ, (fun i => (hε i).trans (Real.exp_le_exp.mpr hpp)), r,
    hf, hsecond, hderivative, ξ, (fun i => (hheight i).trans hpp), hrestriction, ?_⟩
  exact NilpotentLieFiltration.ControlledSymbolFactorization.mono _ _ _ _ hfactor hqq hS

theorem HasNativeFactoredSquareInModel.rescale
    {σ : Type uσ} {L : Type uL} [Fintype σ] [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    (D : RationalFilteredNilmanifold L (s + 1) d)
    {m : ℕ} (bs : Basis (Fin m) ℚ D.filtration.squareLieSubalgebra) (v : Fin m → ℕ)
    (hls : ∀ j, D.filtration.squareFiltration.layer j = Submodule.span ℚ (bs '' {i | j ≤ v i}))
    (N : ℕ) (hN : 0 < N)
    (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates bs (D.filtration.squareLattice D.lattice))
    (hout : bchSubgroupCoordinates bs (D.filtration.squareLattice D.lattice) ⊆ denominatorGrid N)
    {hs : 1 ≤ s} {g : D.filtration.RealAdaptedPolynomialGroup (fun _ : σ => 1)}
    {η : L →ₗ[ℚ] ℚ} {S T : σ → ℝ} {h : σ → ℤ} {p q r : ℝ}
    (hdata : D.HasNativeFactoredSquareInModel bs v hls N hN hin hout hs g η S h p q)
    (hS : ∀ i, 0 < S i) (hT : ∀ i, 0 < T i)
    (hr : 0 ≤ r) (hST : ∀ i, Real.exp (-r) * T i ≤ S i) :
    D.HasNativeFactoredSquareInModel bs v hls N hN hin hout hs g η T h p (q + (s : ℝ) * r) := by
  obtain ⟨ε, γ, hγ, hε, a, hf, hsecond, hderivative, ξ, hheight, hrestriction, hfactor⟩ := hdata
  refine ⟨ε, γ, hγ, hε, a, hf, hsecond, hderivative, ξ, hheight, hrestriction, ?_⟩
  exact NilpotentLieFiltration.ControlledSymbolFactorization.rescale _ _ _ _ hfactor hS hT hr hST

end RationalFilteredNilmanifold

def InductiveNativeSquareFamilySpec (s C : ℕ) : Prop :=
  ∀ (hs : 1 ≤ s) {σ : Type uσ} {L : Type uL}
    [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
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
    (p : ℝ) (_hp : 0 ≤ p) (T : D.Niltest (fun _ : σ => 1)) (_hT : T.ComplexityLE p),
    ∃ (e : Basis (Fin (finrank ℚ L)) ℚ L) (ω : Fin (finrank ℚ L) → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
      (N : ℕ) (hN : 0 < N)
      (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates
        (D.filtration.squareFinBasis e ω (hF 2)) (D.filtration.squareLattice D.lattice))
      (hout : bchSubgroupCoordinates (D.filtration.squareFinBasis e ω (hF 2))
        (D.filtration.squareLattice D.lattice) ⊆ denominatorGrid N),
      (∀ i j, rationalLogHeight (D.basis.repr (e i) j) ≤ p + 1) ∧
      (D.filtration.squareFiltration.topQuotientModel
        (D.filtration.squareFinBasis e ω (hF 2)) (squareFinWeight ω)
        (D.filtration.squareFinBasis_layers e ω hF)
        (D.filtration.squareLattice D.lattice) N hN hin hout).GeometryComplexityLE (squareGeometryBudget p) ∧
      ∀ (g : D.filtration.RealAdaptedPolynomialGroup (fun _ : σ => 1)),
        D.filtration.nativePolynomialOrbit (fun _ => 1) g = T.orbit →
      ∀ (η : L →ₗ[ℚ] ℚ),
        (∀ z ∈ D.filtration.realification.subgroup (s + 1), ∀ x,
          T.observable (z • x) = character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) *
            T.observable x) →
      ∀ (origin : σ → ℤ) (lengths : σ → ℕ), (∀ i, 0 < lengths i) →
        (Fintype.card σ : ℝ) ≤ p →
        (∀ i, Real.exp ((p + C) ^ C) ≤ (lengths i : ℝ)) →
        Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox origin lengths, T.eval x‖ →
        ∃ H : Finset (σ → ℤ), H.Nonempty ∧
          Real.exp (-((p + C) ^ C)) * (∏ i, (lengths i : ℝ)) ≤ H.card ∧
          ∀ h ∈ H,
            (∀ i, |(h i : ℝ)| ≤ lengths i) ∧
            (∀ i, Real.exp (-((p + C) ^ C)) * lengths i <
              (((lengths i : ℤ) - |h i|).toNat : ℝ)) ∧
            D.HasNativeFactoredSquareInModel
              (D.filtration.squareFinBasis e ω (hF 2)) (squareFinWeight ω)
              (D.filtration.squareFinBasis_layers e ω hF) N hN hin hout hs g η
              (fun i => (lengths i : ℝ)) h ((p + C) ^ C) ((p + C) ^ C)

theorem exists_inductive_native_square_family (s c : ℕ)
    (hI : TranslatedStepDropSpec.{uσ, uL} s c) :
    ∃ C : ℕ, 2 ≤ C ∧ InductiveNativeSquareFamilySpec.{uσ, uL} s C := by
  obtain ⟨a, ha, hfamily⟩ := exists_common_native_square_family.{uσ, uL} s
  let B : Polynomial ℕ := (Polynomial.X + Polynomial.C a) ^ a
  let P : Polynomial ℕ := B + ((B + Polynomial.C c) ^ c + Polynomial.C s * B)
  obtain ⟨C, hC, hfinal⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro hs σ L _ _ _ _ d _ _ _ _ D _ _ _ _ _ _ _ _ p hp T hT
  let q : ℝ := (p + a) ^ a
  let r : ℝ := (q + c) ^ c
  let t : ℝ := r + (s : ℝ) * q
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hbound : q + t ≤ (p + C) ^ C := by
    simpa [P, B, q, r, t, Polynomial.eval₂_pow] using hfinal p hp
  have hqC : q ≤ (p + C) ^ C := (le_add_of_nonneg_right ht).trans hbound
  have htC : t ≤ (p + C) ^ C := (le_add_of_nonneg_left hq).trans hbound
  have hqr : q + r ≤ (p + C) ^ C := by
    have hrt : r ≤ t := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg s) hq)
    exact (add_le_add (le_refl q) hrt).trans hbound
  have hpq : p ≤ q := by
    have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha
    apply (show p ≤ p + a by linarith).trans
    exact (pow_one (p + a)).symm.le.trans
      (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ p + a) (by omega : 1 ≤ a))
  obtain ⟨e, ω, hF, N, hN, hin, hout, he, hgeom, hconstruct⟩ := hfamily hs D p hp T hT
  refine ⟨e, ω, hF, N, hN, hin, hout, he, hgeom, ?_⟩
  intro g hg η hvert origin lengths hlengths hσ hlarge hbias
  obtain ⟨H, hH, hcount, hgood⟩ := hconstruct g hg η hvert origin lengths hlengths hσ hbias
  refine ⟨H, hH, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hqC))
      (Finset.prod_nonneg (fun i _ => Nat.cast_nonneg (lengths i)))).trans hcount
  · intro h hh
    obtain ⟨hbox, hsides, hdata⟩ := hgood h hh
    have hlargeOverlap : ∀ i, Real.exp r ≤ (((lengths i : ℤ) - |h i|).toNat : ℝ) := by
      intro i
      have hsize : Real.exp (q + r) ≤ (lengths i : ℝ) :=
        (Real.exp_le_exp.mpr hqr).trans (hlarge i)
      have heq : Real.exp r = Real.exp (-q) * Real.exp (q + r) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [heq]
      exact (mul_le_mul_of_nonneg_left hsize (Real.exp_pos _).le).trans (hsides i).le
    have hpos : ∀ i, 0 < ((lengths i : ℤ) - |h i|).toNat := by
      intro i
      have hposR := (Real.exp_pos r).trans_le (hlargeOverlap i)
      exact_mod_cast hposR
    rw [derivativeSupport_translatedIntegerBox] at hdata
    have hfactor := RationalFilteredNilmanifold.HasNativeBiasedSquareInModel.factorization D
      (D.filtration.squareFinBasis e ω (hF 2)) (squareFinWeight ω)
      (D.filtration.squareFinBasis_layers e ω hF) N hN hin hout
      hI hq (hσ.trans hpq) hpos hlargeOverlap hdata
    have hscaled := RationalFilteredNilmanifold.HasNativeFactoredSquareInModel.rescale D
      (D.filtration.squareFinBasis e ω (hF 2)) (squareFinWeight ω)
      (D.filtration.squareFinBasis_layers e ω hF) N hN hin hout hfactor
      (fun i => by exact_mod_cast hpos i) (fun i => by exact_mod_cast hlengths i)
      hq (fun i => (hsides i).le)
    refine ⟨hbox, ?_, ?_⟩
    · intro i
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hqC))
        (Nat.cast_nonneg (lengths i))).trans_lt (hsides i)
    · exact RationalFilteredNilmanifold.HasNativeFactoredSquareInModel.mono D
        (D.filtration.squareFinBasis e ω (hF 2)) (squareFinWeight ω)
        (D.filtration.squareFinBasis_layers e ω hF) N hN hin hout
        hscaled hqC htC (fun i => by exact_mod_cast hlengths i)

theorem exists_stepTwo_native_square_family :
    ∃ C : ℕ, 2 ≤ C ∧ InductiveNativeSquareFamilySpec.{uσ, uL} 1 C :=
  exists_inductive_native_square_family 1 4 translatedStepDropSpec_one

end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieFiltration NilpotentLieBCHGroup VectorPolynomial CircleFourier
open scoped TensorProduct BigOperators

universe uσ uL

def CommonFixedNativeSquareFamilySpec (s C : ℕ) : Prop :=
  ∀ (hs : 1 ≤ s) {σ : Type uσ} {L : Type uL}
    [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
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
    (p : ℝ) (_hp : 0 ≤ p) (T : D.Niltest (fun _ : σ => 1)) (_hT : T.ComplexityLE p),
    ∃ (e : Basis (Fin (finrank ℚ L)) ℚ L) (ω : Fin (finrank ℚ L) → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
      (N : ℕ) (hN : 0 < N)
      (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates
        (D.filtration.squareFinBasis e ω (hF 2)) (D.filtration.squareLattice D.lattice))
      (hout : bchSubgroupCoordinates (D.filtration.squareFinBasis e ω (hF 2))
        (D.filtration.squareLattice D.lattice) ⊆ denominatorGrid N),
      (∀ i j, rationalLogHeight (D.basis.repr (e i) j) ≤ p + 1) ∧
      (D.filtration.squareFiltration.topQuotientModel
        (D.filtration.squareFinBasis e ω (hF 2)) (squareFinWeight ω)
        (D.filtration.squareFinBasis_layers e ω hF)
        (D.filtration.squareLattice D.lattice) N hN hin hout).GeometryComplexityLE (squareGeometryBudget p) ∧
      ∀ (g : D.filtration.RealAdaptedPolynomialGroup (fun _ : σ => 1)),
        D.filtration.nativePolynomialOrbit (fun _ => 1) g = T.orbit →
      ∀ (η : L →ₗ[ℚ] ℚ),
        (∀ z ∈ D.filtration.realification.subgroup (s + 1), ∀ x,
          T.observable (z • x) = character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) *
            T.observable x) →
      ∀ (origin : σ → ℤ) (lengths : σ → ℕ), (∀ i, 0 < lengths i) →
        (Fintype.card σ : ℝ) ≤ p →
        (∀ i, Real.exp ((p + C) ^ C) ≤ (lengths i : ℝ)) →
        Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox origin lengths, T.eval x‖ →
        let Q := D.filtration.squareFiltration.topQuotientModel
          (D.filtration.squareFinBasis e ω (hF 2)) (squareFinWeight ω)
          (D.filtration.squareFinBasis_layers e ω hF)
          (D.filtration.squareLattice D.lattice) N hN hin hout
        let ν := quotientFinWeight (squareFinWeight ω) {i | s + 1 ≤ squareFinWeight ω i}
        let hQ := D.filtration.squareFiltration.topQuotientModel_basis_layers
          (D.filtration.squareFinBasis e ω (hF 2)) (squareFinWeight ω)
          (D.filtration.squareFinBasis_layers e ω hF)
          (D.filtration.squareLattice D.lattice) N hN hin hout
        ∃ (H : Finset (σ → ℤ)) (l : ℕ) (W : LieSubalgebra ℚ Q.filtration.AssociatedGraded)
          (u : Fin (Fintype.card {i // ¬ s + 1 ≤ squareFinWeight ω i}) → Q.filtration.AssociatedGraded),
          H.Nonempty ∧ Real.exp (-((p + C) ^ C)) * (∏ i, (lengths i : ℝ)) ≤ H.card ∧
          0 < l ∧ (l : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
          Submodule.span ℚ (Set.range u) = W.toSubmodule ∧
          BasisGradedSubmodule (Q.filtration.associatedGradedBasis Q.basis ν hQ) ν W.toSubmodule ∧
          BasisFamilyLogHeight (Q.filtration.associatedGradedBasis Q.basis ν hQ) u ((p + C) ^ C) ∧
          ∀ h ∈ H,
            (∀ i, |(h i : ℝ)| ≤ lengths i) ∧
            (∀ i, Real.exp (-((p + C) ^ C)) * lengths i <
              (((lengths i : ℤ) - |h i|).toNat : ℝ)) ∧
            D.HasFixedNativeSquareFactors
              (D.filtration.squareFinBasis e ω (hF 2)) (squareFinWeight ω)
              (D.filtration.squareFinBasis_layers e ω hF) N hN hin hout hs g η
              (fun i => (lengths i : ℝ)) h ((p + C) ^ C) l W

theorem exists_common_fixed_native_square_family (s c : ℕ)
    (hI : TranslatedStepDropSpec.{uσ, uL} s c) :
    ∃ C : ℕ, 2 ≤ C ∧ CommonFixedNativeSquareFamilySpec.{uσ, uL} s C := by
  obtain ⟨a, _, hfamily⟩ := exists_inductive_native_square_family s c hI
  let B : Polynomial ℕ := (Polynomial.X + Polynomial.C a) ^ a
  let G : Polynomial ℕ := ((Polynomial.X + 3) ^ 11 + 2 * Polynomial.X + 5) ^ 11
  let Q : Polynomial ℕ := B + G
  let P : Polynomial ℕ := B + ((Q + 2) ^ 5 + Q) + Q
  obtain ⟨C, hC, hfinal⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro hs σ L _ _ _ _ d _ _ _ _ D _ _ _ _ _ _ _ _ p hp T hT
  let b : ℝ := (p + a) ^ a
  let q : ℝ := b + squareGeometryBudget p
  let k : ℝ := (q + 2) ^ 5 + q
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hg := squareGeometryBudget_nonneg hp
  have hq : 0 ≤ q := add_nonneg hb hg
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hbound : b + k + q ≤ (p + C) ^ C := by
    simpa [P, Q, B, G, b, q, k, squareGeometryBudget, Polynomial.eval₂_pow] using hfinal p hp
  have hbC : b ≤ (p + C) ^ C := by linarith
  have hqC : q ≤ (p + C) ^ C := by linarith
  have hbkC : b + k ≤ (p + C) ^ C := by linarith
  have hbq : b ≤ q := le_add_of_nonneg_right hg
  have hgq : squareGeometryBudget p ≤ q := le_add_of_nonneg_left hb
  obtain ⟨e, ω, hF, N, hN, hin, hout, he, hgeom, hconstruct⟩ := hfamily hs D p hp T hT
  refine ⟨e, ω, hF, N, hN, hin, hout, he, hgeom, ?_⟩
  intro g hgOrbit η hvert origin lengths hlengths hσ hlarge hbias
  have hTpos : ∀ i, 0 < (lengths i : ℝ) := fun i => by exact_mod_cast hlengths i
  obtain ⟨H, hH, hcount, hgood⟩ := hconstruct g hgOrbit η hvert origin lengths hlengths hσ
    (fun i => (Real.exp_le_exp.mpr hbC).trans (hlarge i)) hbias
  have hdata : ∀ h ∈ H, D.HasNativeFactoredSquareInModel
      (D.filtration.squareFinBasis e ω (hF 2)) (squareFinWeight ω)
      (D.filtration.squareFinBasis_layers e ω hF) N hN hin hout hs g η
      (fun i => (lengths i : ℝ)) h q q := by
    intro h hh
    exact RationalFilteredNilmanifold.HasNativeFactoredSquareInModel.mono D
      (D.filtration.squareFinBasis e ω (hF 2)) (squareFinWeight ω)
      (D.filtration.squareFinBasis_layers e ω hF) N hN hin hout
      (hgood h hh).2.2 hbq hbq hTpos
  obtain ⟨l, W, u, H', hsub, hH', hlarge', hl, hlq, hu, hW, hheight, hfixed⟩ :=
    D.exists_common_native_square_factors
      (D.filtration.squareFinBasis e ω (hF 2)) (squareFinWeight ω)
      (D.filtration.squareFinBasis_layers e ω hF) N hN hin hout
      hs g η (fun i => (lengths i : ℝ)) H hH hq (hgeom.1.trans hgq) hdata
  refine ⟨H', l, W, u, hH', ?_, hl, hlq.trans (Real.exp_le_exp.mpr hqC), hu, hW,
    ?_, ?_⟩
  · calc
      Real.exp (-((p + C) ^ C)) * (∏ i, (lengths i : ℝ)) ≤
          Real.exp (-(b + k)) * (∏ i, (lengths i : ℝ)) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hbkC))
          (Finset.prod_nonneg (fun i _ => Nat.cast_nonneg (lengths i)))
      _ = Real.exp (-k) * (Real.exp (-b) * (∏ i, (lengths i : ℝ))) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (-k) * H.card := mul_le_mul_of_nonneg_left hcount (Real.exp_pos _).le
      _ ≤ H'.card := hlarge'
  · intro i j
    exact (hheight i j).trans hqC
  · intro h hh
    have hprior := hgood h (hsub hh)
    refine ⟨hprior.1, ?_, ?_⟩
    · intro i
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hbC))
        (Nat.cast_nonneg (lengths i))).trans_lt (hprior.2.1 i)
    · exact RationalFilteredNilmanifold.HasFixedNativeSquareFactors.mono D
        (D.filtration.squareFinBasis e ω (hF 2)) (squareFinWeight ω)
        (D.filtration.squareFinBasis_layers e ω hF) N hN hin hout
        (hfixed h hh) hqC hTpos

theorem exists_stepTwo_common_fixed_square_family :
    ∃ C : ℕ, 2 ≤ C ∧ CommonFixedNativeSquareFamilySpec.{uσ, uL} 1 C :=
  exists_common_fixed_native_square_family 1 4 translatedStepDropSpec_one

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SquareQuotientHeightTransport
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {σ ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (Γ : Subgroup F.squareFiltration.Group) (N : ℕ) (hN : 0 < N)
  (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates (F.squareFinBasis b ω (hF 2)) Γ)
  (hout : bchSubgroupCoordinates (F.squareFinBasis b ω (hF 2)) Γ ⊆ denominatorGrid N)

local notation "Q" => F.squareFiltration.topQuotientModel (F.squareFinBasis b ω (hF 2))
  (squareFinWeight ω) (F.squareFinBasis_layers b ω hF) Γ N hN hin hout
local notation "hQ" => F.squareFiltration.topQuotientModel_basis_layers
  (F.squareFinBasis b ω (hF 2)) (squareFinWeight ω) (F.squareFinBasis_layers b ω hF) Γ N hN hin hout
local notation "bq" => F.reducedSquareBasis b ω hF
local notation "ωq" => (fun i : ReducedSquareBasisIndex s ω => squareBasisWeight ω (Subtype.val i))
local notation "hq" => F.reducedSquareBasis_layers b ω hF

theorem squareTopQuotientModel_factorization_iff (T : σ → ℝ)
    (X : F.squareFiltration.quotientTop.RealPolynomialSymbolGroup (fun _ : σ => 1))
    (p : ℝ) (l : ℕ) (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded) :
    (Q).filtration.SymbolFactorizationIn (Q).basis
        (quotientFinWeight (squareFinWeight ω) {i | s + 1 ≤ squareFinWeight ω i}) hQ T X p l W ↔
      F.squareFiltration.quotientTop.SymbolFactorizationIn bq ωq hq T X p l W := by
  exact F.squareFiltration.quotientTop.symbolFactorizationIn_iff_of_basis_reindex bq ωq hq
    (reducedSquareFinIndexEquiv s ω) (Q).basis
    (quotientFinWeight (squareFinWeight ω) {i | s + 1 ≤ squareFinWeight ω i}) hQ
    (F.squareTopQuotientModel_basis_reindex b ω hF Γ N hN hin hout) rfl T X p l W

theorem squareTopQuotientModel_graded_iff
    (U : Submodule ℚ F.squareFiltration.quotientTop.AssociatedGraded) :
    BasisGradedSubmodule ((Q).filtration.associatedGradedBasis (Q).basis
        (quotientFinWeight (squareFinWeight ω) {i | s + 1 ≤ squareFinWeight ω i}) hQ)
        (quotientFinWeight (squareFinWeight ω) {i | s + 1 ≤ squareFinWeight ω i}) U ↔
      BasisGradedSubmodule (F.squareFiltration.quotientTop.associatedGradedBasis bq ωq hq) ωq U := by
  exact F.squareFiltration.quotientTop.graded_submodule_iff_of_basis_reindex bq ωq hq
    (reducedSquareFinIndexEquiv s ω) (Q).basis
    (quotientFinWeight (squareFinWeight ω) {i | s + 1 ≤ squareFinWeight ω i}) hQ
    (F.squareTopQuotientModel_basis_reindex b ω hF Γ N hN hin hout) rfl U

theorem squareTopQuotientModel_graded_repr (x : F.squareFiltration.quotientTop.AssociatedGraded)
    (i : ReducedSquareBasisIndex s ω) :
    ((Q).filtration.associatedGradedBasis (Q).basis
      (quotientFinWeight (squareFinWeight ω) {i | s + 1 ≤ squareFinWeight ω i}) hQ).repr x
        (reducedSquareFinIndexEquiv s ω i) =
      (F.squareFiltration.quotientTop.associatedGradedBasis bq ωq hq).repr x i := by
  exact F.squareFiltration.quotientTop.associatedGradedBasis_repr_of_basis_reindex bq ωq hq
    (reducedSquareFinIndexEquiv s ω) (Q).basis
    (quotientFinWeight (squareFinWeight ω) {i | s + 1 ≤ squareFinWeight ω i}) hQ
    (F.squareTopQuotientModel_basis_reindex b ω hF Γ N hN hin hout) rfl x i

theorem squareTopQuotientModel_top_annihilation_iff
    (ξ : (F.squareLieSubalgebra ⧸ F.squareFiltration.layerIdeal (s + 1)) →ₗ[ℚ] ℚ)
    (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded) :
    (∀ x ∈ W, basisGradeProjection ((Q).filtration.associatedGradedBasis (Q).basis
          (quotientFinWeight (squareFinWeight ω) {i | s + 1 ≤ squareFinWeight ω i}) hQ)
          (quotientFinWeight (squareFinWeight ω) {i | s + 1 ≤ squareFinWeight ω i}) s x = x →
      (Q).filtration.gradedFrequency (Q).basis
        (quotientFinWeight (squareFinWeight ω) {i | s + 1 ≤ squareFinWeight ω i}) hQ ξ x = 0) ↔
    (∀ x ∈ W, basisGradeProjection (F.squareFiltration.quotientTop.associatedGradedBasis bq ωq hq)
        ωq s x = x → F.squareFiltration.quotientTop.gradedFrequency bq ωq hq ξ x = 0) := by
  exact F.squareFiltration.quotientTop.graded_top_annihilation_iff_of_basis_reindex bq ωq hq
    (reducedSquareFinIndexEquiv s ω) (Q).basis
    (quotientFinWeight (squareFinWeight ω) {i | s + 1 ≤ squareFinWeight ω i}) hQ
    (F.squareTopQuotientModel_basis_reindex b ω hF Γ N hN hin hout) rfl ξ W

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

theorem squareTopQuotientModel_graded_logHeight
    {ι κ L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L (s + 1)) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (Γ : Subgroup F.squareFiltration.Group) (N : ℕ) (hN : 0 < N)
    (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates (F.squareFinBasis b ω (hF 2)) Γ)
    (hout : bchSubgroupCoordinates (F.squareFinBasis b ω (hF 2)) Γ ⊆ denominatorGrid N)
    (v : κ → F.squareFiltration.quotientTop.AssociatedGraded) {p : ℝ}
    (hheight : BasisFamilyLogHeight
      ((F.squareFiltration.topQuotientModel (F.squareFinBasis b ω (hF 2))
        (squareFinWeight ω) (F.squareFinBasis_layers b ω hF) Γ N hN hin hout).filtration.associatedGradedBasis
        (F.squareFiltration.topQuotientModel (F.squareFinBasis b ω (hF 2))
          (squareFinWeight ω) (F.squareFinBasis_layers b ω hF) Γ N hN hin hout).basis
        (quotientFinWeight (squareFinWeight ω) {i | s + 1 ≤ squareFinWeight ω i})
        (F.squareFiltration.topQuotientModel_basis_layers (F.squareFinBasis b ω (hF 2))
          (squareFinWeight ω) (F.squareFinBasis_layers b ω hF) Γ N hN hin hout)) v p) :
    BasisFamilyLogHeight
      (F.squareFiltration.quotientTop.associatedGradedBasis
        (F.reducedSquareBasis b ω hF) (fun i => squareBasisWeight ω i.val)
        (F.reducedSquareBasis_layers b ω hF)) v p := by
  intro i j
  have heq := F.squareTopQuotientModel_graded_repr b ω hF Γ N hN hin hout (v i) j
  exact (congrArg rationalLogHeight heq).symm.le.trans
    (hheight i (reducedSquareFinIndexEquiv s ω j))

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.FrozenDiagramKernelInvariance
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct

theorem realification_map_mem_of_kernel
    {H L M : Type*} [AddCommGroup H] [Module ℚ H]
    [AddCommGroup L] [Module ℚ L] [AddCommGroup M] [Module ℚ M]
    (φ : H →ₗ[ℚ] L) (ψ : H →ₗ[ℚ] M) (K : Submodule ℚ L)
    (hker : ∀ x, ψ x = 0 → φ x ∈ K)
    (x : ℝ ⊗[ℚ] H) (hx : ψ.baseChange ℝ x = 0) :
    φ.baseChange ℝ x ∈ K.baseChange ℝ := by
  have hle : LinearMap.ker ψ ≤ K.comap φ := fun y hy => hker y hy
  have hreal := Submodule.baseChange_mono ℝ hle
  rw [realification_ker, realification_comap] at hreal
  exact hreal hx

theorem realificationLieHom_injective
    {H M : Type*} [LieRing H] [LieAlgebra ℚ H] [LieRing M] [LieAlgebra ℚ M]
    (ψ : H →ₗ⁅ℚ⁆ M) (hψ : Function.Injective ψ) :
    Function.Injective (realificationLieHom ψ) := by
  let _ : Module.Free ℚ ℝ := Module.Free.of_divisionRing ℚ ℝ
  exact Module.Flat.lTensor_preserves_injective_linearMap (M := ℝ) ψ.toLinearMap hψ

namespace NilpotentLieBCHGroup

theorem realificationMap_injective
    {H M : Type*} [LieRing H] [LieAlgebra ℚ H] [LieRing M] [LieAlgebra ℚ M]
    {s t : ℕ} {hH : LieModule.lowerCentralSeries ℚ H H s = ⊥}
    {hM : LieModule.lowerCentralSeries ℚ M M t = ⊥}
    (ψ : H →ₗ⁅ℚ⁆ M) (hψ : Function.Injective ψ) :
    Function.Injective (realificationMap (hnil := hH) (hM := hM) ψ) := by
  intro x y hxy
  apply ext
  apply realificationLieHom_injective ψ hψ
  exact congrArg coord hxy

end NilpotentLieBCHGroup

namespace RationalFilteredNilmanifold

open NilpotentLieBCHGroup

theorem frozenDiagramKernelInvariance_of_injective
    {H L M : Type*} [LieRing H] [LieAlgebra ℚ H]
    [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s t r d e f : ℕ}
    (D : RationalFilteredNilmanifold H s d)
    (E : RationalFilteredNilmanifold L t e)
    (T : RationalFilteredNilmanifold M r f)
    (φ : H →ₗ⁅ℚ⁆ L) (ψ : H →ₗ⁅ℚ⁆ M) (hψ : Function.Injective ψ)
    (u : E.Space → ℂ) (a b : E.RealGroup) :
    ∀ z ∈ (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := T.filtration.lowerCentralSeries_eq_bot) ψ).ker, ∀ x : D.RealGroup,
      u (QuotientGroup.mk (a * realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := E.filtration.lowerCentralSeries_eq_bot) φ (z * x) * b)) =
      u (QuotientGroup.mk (a * realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := E.filtration.lowerCentralSeries_eq_bot) φ x * b)) := by
  intro z hz x
  have hz1 : z = 1 := realificationMap_injective ψ hψ
    ((MonoidHom.mem_ker.mp hz).trans (map_one _).symm)
  rw [hz1, one_mul]

end RationalFilteredNilmanifold

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeSquareRecovery
noncomputable section
namespace OAI

section

namespace Erdos3

theorem recover_middle_coset_of_left_class {G : Type*} [Group G] (Γ : Subgroup G)
    (e b r κ t z γ : G) (hfactor : e * b * r * κ = t)
    (hγ : γ ∈ Γ) (hr : r = γ * z) :
    (QuotientGroup.mk b : G ⧸ Γ) = QuotientGroup.mk (e⁻¹ * t * κ⁻¹ * z⁻¹) := by
  have heq : e⁻¹ * t * κ⁻¹ * z⁻¹ = b * γ := by
    rw [← hfactor, hr]
    group
  rw [heq]
  exact (QuotientGroup.mk_mul_of_mem b hγ).symm

theorem recover_mapped_middle_coset_of_left_class {G H : Type*} [Group G] [Group H]
    (φ : G →* H) (Λ : Subgroup H) (e b r κ t : G) (z γ : H)
    (hfactor : e * b * r * κ = t) (hγ : γ ∈ Λ) (hr : φ r = γ * z) :
    (QuotientGroup.mk (φ b) : H ⧸ Λ) =
      QuotientGroup.mk ((φ e)⁻¹ * φ t * (φ κ)⁻¹ * z⁻¹) := by
  apply recover_middle_coset_of_left_class Λ (φ e) (φ b) (φ r) (φ κ) (φ t) z γ _ hγ hr
  simpa only [map_mul] using congrArg φ hfactor

end Erdos3

end

section

namespace Erdos3

open Module

theorem bchSubgroup_inner_grid_of_reindex {ι κ L : Type*} [Fintype ι] [Fintype κ]
    [LieRing L] [LieAlgebra ℚ L] {s : ℕ} {hL : LieModule.lowerCentralSeries ℚ L L s = ⊥}
    (b : Basis ι ℚ L) (e : ι ≃ κ) (Γ : Subgroup (NilpotentLieBCHGroup L s hL)) {N : ℕ}
    (h : scaledIntegerGrid N ⊆ bchSubgroupCoordinates (b.reindex e) Γ) :
    scaledIntegerGrid N ⊆ bchSubgroupCoordinates b Γ := by
  have hb : (b.reindex e).reindex e.symm = b := by
    ext i
    simp only [Basis.reindex_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
  have h' := bchSubgroup_inner_grid_reindex (b.reindex e) e.symm Γ h
  rwa [hb] at h'

namespace RationalFilteredNilmanifold

theorem exists_native_factorwise_covers :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ι → Type*}
      [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ} {d : ι → ℕ}
      (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))
      (Λ : Subgroup (pi D).filtration.Group) (m : ℕ), 0 < m →
      (scaledIntegerGrid m ⊆ bchSubgroupCoordinates (pi D).basis Λ) →
      ∀ {p : ℝ}, 0 ≤ p → (Fintype.card ι : ℝ) ≤ p →
      (∀ i, (D i).GeometryComplexityLE p) → (m : ℝ) ≤ Real.exp p →
      ∃ (Δ : ∀ i, Subgroup (D i).filtration.Group) (N : ι → ℕ)
        (hN : ∀ i, 0 < N i)
        (hin : ∀ i, scaledIntegerGrid (N i) ⊆ bchSubgroupCoordinates (D i).basis (Δ i))
        (hout : ∀ i, bchSubgroupCoordinates (D i).basis (Δ i) ⊆ denominatorGrid (N i)),
        let E := fun i => (D i).withLattice (Δ i) (N i) (hN i) (hin i) (hout i)
        (∀ i, Δ i ≤ (D i).lattice ∧ ((Δ i).subgroupOf (D i).lattice).Characteristic ∧
          ((Δ i).subgroupOf (D i).lattice).Normal ∧ ((Δ i).subgroupOf (D i).lattice).FiniteIndex ∧
          ((Δ i).relIndex (D i).lattice : ℝ) ≤ Real.exp ((p + C) ^ C)) ∧
        (∀ i, (E i).GeometryComplexityLE ((p + C) ^ C)) ∧
        (pi E).GeometryComplexityLE ((p + C) ^ C) ∧ (pi E).lattice ≤ Λ := by
  let X : Polynomial ℕ := Polynomial.X
  let Q := (X + 2) ^ 2
  let P := 2 * X ^ 2 + Q + (Q + 2) ^ 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro ι _ _ L _ _ s d D Λ m hm hΛ p hp hι hD hmp
  have hraw : scaledIntegerGrid m ⊆ bchSubgroupCoordinates (Pi.basis (fun i => (D i).basis)) Λ :=
    bchSubgroup_inner_grid_of_reindex _ (Fintype.equivFin _) Λ hΛ
  obtain ⟨Δ, N, hdata, hsubset⟩ := exists_factorwise_bch_covers
    (fun i => (D i).filtration) (fun i => (D i).basis) (fun i => (D i).lattice)
    (fun i => (D i).grid) (fun i => (D i).grid_pos) (fun i => (D i).inner_grid)
    (fun i => (D i).outer_grid) Λ m hm hraw hp
    (fun i => by simpa only [Fintype.card_fin] using (hD i).1) (fun i => (hD i).2.1) hmp
  have hN : ∀ i, 0 < N i := fun i => by rcases hdata i with ⟨_, _, _, _, _, h, _, _, _⟩; exact h
  have hNb : ∀ i, (N i : ℝ) ≤ Real.exp ((p + 2) ^ 2) :=
    fun i => by rcases hdata i with ⟨_, _, _, _, _, _, h, _, _⟩; exact h
  have hin : ∀ i, scaledIntegerGrid (N i) ⊆ bchSubgroupCoordinates (D i).basis (Δ i) :=
    fun i => by rcases hdata i with ⟨_, _, _, _, _, _, _, h, _⟩; exact h
  have hout : ∀ i, bchSubgroupCoordinates (D i).basis (Δ i) ⊆ denominatorGrid (N i) :=
    fun i => by rcases hdata i with ⟨_, _, _, _, _, _, _, _, h⟩; exact h
  let E := fun i => (D i).withLattice (Δ i) (N i) (hN i) (hin i) (hout i)
  have hpq : p ≤ (p + 2) ^ 2 := by nlinarith [sq_nonneg p]
  have hE : ∀ i, (E i).GeometryComplexityLE ((p + 2) ^ 2) := fun i =>
    (D i).withLattice_geometry (Δ i) (N i) (hN i) (hin i) (hout i) (hD i) hpq (hNb i)
  have hprod := pi_geometry E (sq_nonneg (p + 2)) (hι.trans hpq) hE
  have hsum : 2 * p ^ 2 + (p + 2) ^ 2 + ((p + 2) ^ 2 + 2) ^ 2 ≤ (p + C) ^ C := by
    simpa [P, Q, X, Polynomial.eval₂_pow] using hbudget p hp
  have hidx : 2 * p ^ 2 ≤ (p + C) ^ C := by nlinarith [sq_nonneg (p + 2), sq_nonneg ((p + 2) ^ 2 + 2)]
  have hgeom : (p + 2) ^ 2 ≤ (p + C) ^ C := by nlinarith [sq_nonneg p, sq_nonneg ((p + 2) ^ 2 + 2)]
  have hprodgeom : ((p + 2) ^ 2 + 2) ^ 2 ≤ (p + C) ^ C := by nlinarith [sq_nonneg p, sq_nonneg (p + 2)]
  refine ⟨Δ, N, hN, hin, hout, ?_, fun i => (hE i).mono (E i) hgeom,
    hprod.mono (pi E) hprodgeom, hsubset⟩
  intro i
  rcases hdata i with ⟨hle, hchar, hnormal, hfinite, hindex, _, _, _, _⟩
  exact ⟨hle, hchar, hnormal, hfinite, hindex.trans (Real.exp_le_exp.mpr hidx)⟩

end RationalFilteredNilmanifold
end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct NNReal

theorem exists_factorwise_reconstruction_cover :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ι → Type*}
      [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
      [TopologicalSpace (ℝ ⊗[ℚ] (∀ i, L i))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L i))]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, L i))] [T2Space (ℝ ⊗[ℚ] (∀ i, L i))]
      {s : ℕ} {d : ι → ℕ} (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))
      (Λ : Subgroup (pi D).filtration.Group) (m : ℕ) (hm : 0 < m)
      (hΛin : scaledIntegerGrid m ⊆ bchSubgroupCoordinates (pi D).basis Λ)
      (hΛout : bchSubgroupCoordinates (pi D).basis Λ ⊆ denominatorGrid m)
      {p : ℝ}, 0 ≤ p → (Fintype.card ι : ℝ) ≤ p →
      (∀ i, (D i).GeometryComplexityLE p) → (m : ℝ) ≤ Real.exp p →
      ∃ (Δ : ∀ i, Subgroup (D i).filtration.Group) (N : ι → ℕ)
        (hN : ∀ i, 0 < N i)
        (hin : ∀ i, scaledIntegerGrid (N i) ⊆ bchSubgroupCoordinates (D i).basis (Δ i))
        (hout : ∀ i, bchSubgroupCoordinates (D i).basis (Δ i) ⊆ denominatorGrid (N i)),
        let E := fun i => (D i).withLattice (Δ i) (N i) (hN i) (hin i) (hout i)
        ∃ hsub : (pi E).lattice ≤ Λ,
          (∀ i, Δ i ≤ (D i).lattice ∧ ((Δ i).subgroupOf (D i).lattice).Characteristic ∧
            ((Δ i).subgroupOf (D i).lattice).Normal ∧ ((Δ i).subgroupOf (D i).lattice).FiniteIndex ∧
            ((Δ i).relIndex (D i).lattice : ℝ) ≤ Real.exp ((p + C) ^ C)) ∧
          (∀ i, (E i).GeometryComplexityLE ((p + C) ^ C)) ∧
          (pi E).GeometryComplexityLE ((p + C) ^ C) ∧
          let V := (pi D).withLattice Λ m hm hΛin hΛout
          let π := sublatticeProjection V (pi E) hsub
          Function.Surjective π ∧
          (letI := (pi E).metricSpace; letI := V.metricSpace; LipschitzWith 1 π) ∧
          (∀ x : (pi E).RealGroup, π (QuotientGroup.mk x) = QuotientGroup.mk x) ∧
          ∀ (u : V.Space → ℂ) (K : ℝ≥0), (letI := V.metricSpace; LipschitzWith K u) →
            (letI := (pi E).metricSpace; LipschitzWith K (u ∘ π)) ∧
            ∀ x : (pi E).RealGroup, (u ∘ π) (QuotientGroup.mk x) = u (QuotientGroup.mk x) := by
  obtain ⟨C, hC, hcover⟩ := exists_native_factorwise_covers
  refine ⟨C, hC, ?_⟩
  intro ι _ _ L _ _ _ _ _ _ s d D Λ m hm hΛin hΛout p hp hι hD hmp
  obtain ⟨Δ, N, hN, hin, hout, hidx, hE, hprod, hsub⟩ := hcover D Λ m hm hΛin hp hι hD hmp
  let E := fun i => (D i).withLattice (Δ i) (N i) (hN i) (hin i) (hout i)
  let V := (pi D).withLattice Λ m hm hΛin hΛout
  have hb : (pi E).basis = V.basis := rfl
  refine ⟨Δ, N, hN, hin, hout, hsub, hidx, hE, hprod,
    sublatticeProjection_surjective V (pi E) hsub,
    sublatticeProjection_lipschitz V (pi E) hsub hb,
    fun x => sublatticeProjection_mk V (pi E) hsub x, ?_⟩
  intro u K hu
  exact ⟨sublattice_pullback_lipschitz V (pi E) hsub hb u hu, fun _ => rfl⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct NNReal

theorem exists_uniform_normalized_recovery (s k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
      [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
      {d e : ℕ} (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M s e)
      (φ : L →ₗ⁅ℚ⁆ M) {p : ℝ}, 0 ≤ p → D.GeometryComplexityLE p → E.GeometryComplexityLE p →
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
          letI := rightMetricSpace (hnil := E.filtration.realification.lowerCentralSeries_eq_bot)
            (E.basis.baseChange ℝ)
          letI := Q.metricSpace
          letI := E.metricSpace
          let ψ := realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
            (hM := E.filtration.lowerCentralSeries_eq_bot) φ
          ∀ κ : D.RealGroup, κ ∈ D.realLattice → ∀ r : E.RealGroup,
            (E.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid q →
            ∀ a b : E.RealGroup,
              (∀ i, |(E.basis.baseChange ℝ).repr a.coord i| ≤ Real.exp ((p + 2) ^ k)) →
              ∀ x y : D.RealGroup,
                dist (QuotientGroup.mk (a * ψ x * (ψ κ⁻¹ * r)) : E.Space)
                    (QuotientGroup.mk (b * ψ y * (ψ κ⁻¹ * r))) ≤
                  Real.exp ((p + C) ^ C) * dist (QuotientGroup.mk x : Q.Space) (QuotientGroup.mk y) +
                    dist a b := by
  obtain ⟨c₀, _, hcover⟩ := exists_uniform_conjugated_source_cover s
  obtain ⟨c₁, _, hleft⟩ := exists_uniform_left_lipschitz_exp_bound s k
  let X : Polynomial ℕ := Polynomial.X
  let P := (X + Polynomial.C c₀) ^ c₀ + (X + 1 + Polynomial.C c₁) ^ c₁ + (X + 1 + 2) ^ 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro L M _ _ _ _ _ _ _ _ _ _ _ _ d e D E φ p hp hD hE hφ q hq hqp
  obtain ⟨Λ, htarget, hΛ, hchar, hnormal, hfinite, hindex, N, hN, hin, hout, hQ⟩ :=
    hcover D E φ p hp hD hE hφ q hq hqp
  let Q := D.withLattice Λ N hN hin hout
  let t := p + 1
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hpt : p ≤ t := by dsimp [t]; linarith
  have hsum : (p + c₀) ^ c₀ + (t + c₁) ^ c₁ + (t + 2) ^ 2 ≤ (p + C) ^ C := by
    simpa [P, X, t, Polynomial.eval₂_pow] using hbudget p hp
  have hcoverC : (p + c₀) ^ c₀ ≤ (p + C) ^ C := by
    nlinarith [pow_nonneg (show 0 ≤ t + c₁ by positivity) c₁, sq_nonneg (t + 2)]
  have hmetricC : (t + c₁) ^ c₁ + (t + 2) ^ 2 ≤ (p + C) ^ C := by
    nlinarith [pow_nonneg (show 0 ≤ p + c₀ by positivity) c₀]
  let H := ⌈Real.exp p⌉₊
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
  let := rightMetricSpace (hnil := E.filtration.realification.lowerCentralSeries_eq_bot) (E.basis.baseChange ℝ)
  obtain ⟨A, _, hA, hALip⟩ := hleft (E.basis.baseChange ℝ) (lieStructureConstants E.basis) H t
    E.filtration.realification.lowerCentralSeries_eq_bot
    (fun i j k => (realLieBasis_structure E.basis i j k).symm) ht
    (by simpa only [Fintype.card_fin] using hE.1.trans hpt) (ceil_exp_le_exp_add_one hp)
    (fun i j k => rationalHeightLE_ceil_exp (hE.2.2.1 i j k))
  obtain ⟨B, _, hB, hBLip⟩ := exists_realificationMap_lipschitz_exp_bound
    (hnil := D.filtration.lowerCentralSeries_eq_bot) (hM := E.filtration.lowerCentralSeries_eq_bot)
    D.basis E.basis φ H ht
    (by simpa only [Fintype.card_fin] using hD.1.trans hpt)
    (by simpa only [Fintype.card_fin] using hE.1.trans hpt) (ceil_exp_le_exp_add_one hp)
    (fun i j => rationalHeightLE_ceil_exp (hφ i j))
  have hAB : ((A * B : ℝ≥0) : ℝ) ≤ Real.exp ((p + C) ^ C) := by
    calc
      _ ≤ Real.exp ((t + c₁) ^ c₁) * Real.exp ((t + 2) ^ 2) := by push_cast; gcongr
      _ = Real.exp ((t + c₁) ^ c₁ + (t + 2) ^ 2) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr hmetricC
  refine ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex.trans (Real.exp_le_exp.mpr hcoverC),
    N, hN, hin, hout, hQ.mono Q hcoverC, ?_⟩
  let := Q.metricSpace
  let := E.metricSpace
  dsimp only
  intro κ hκ r hr a b ha x y
  have ha' : LipschitzWith A (fun z => a * z) := hALip a (fun i =>
    (ha i).trans (Real.exp_le_exp.mpr (pow_le_pow_left₀ (by linarith) (by dsimp [t]; linarith) k)))
  have hcompat := D.normalized_right_compatibility E φ q hq Λ htarget hΛ hnormal κ hκ r hr
  have hdist := native_frozenCosetMap_dist_le Q E φ _ a b hcompat hBLip ha' x y
  exact hdist.trans (add_le_add (mul_le_mul_of_nonneg_right hAB dist_nonneg) le_rfl)

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct NNReal

theorem exists_uniform_left_class_recovery (s k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
      [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
      {d e : ℕ} (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M s e)
      (φ : L →ₗ⁅ℚ⁆ M) {p : ℝ}, 0 ≤ p → D.GeometryComplexityLE p → E.GeometryComplexityLE p →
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
          letI := rightMetricSpace (hnil := E.filtration.realification.lowerCentralSeries_eq_bot)
            (E.basis.baseChange ℝ)
          letI := Q.metricSpace
          letI := E.metricSpace
          let ψ := realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
            (hM := E.filtration.lowerCentralSeries_eq_bot) φ
          ∀ κ : D.RealGroup, κ ∈ D.realLattice → ∀ z : E.RealGroup,
            (E.basis.baseChange ℝ).equivFun z.coord ∈ realDenominatorGrid q →
            ∀ a a' b b' r r' x x' : D.RealGroup,
              a * b * r * κ = x → a' * b' * r' * κ = x' →
              (∃ γ ∈ E.realLattice, ψ r = γ * z) → (∃ γ ∈ E.realLattice, ψ r' = γ * z) →
              (∀ i, |(E.basis.baseChange ℝ).repr ((ψ a)⁻¹).coord i| ≤ Real.exp ((p + 2) ^ k)) →
              dist (QuotientGroup.mk (ψ b) : E.Space) (QuotientGroup.mk (ψ b')) ≤
                Real.exp ((p + C) ^ C) * dist (QuotientGroup.mk x : Q.Space) (QuotientGroup.mk x') +
                  dist (ψ a)⁻¹ (ψ a')⁻¹ := by
  obtain ⟨C, hC, hrecovery⟩ := exists_uniform_normalized_recovery s k
  refine ⟨C, hC, ?_⟩
  intro L M _ _ _ _ _ _ _ _ _ _ _ _ d e D E φ p hp hD hE hφ q hq hqp
  obtain ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex, N, hN, hin, hout, hQ, hmetric⟩ :=
    hrecovery D E φ hp hD hE hφ q hq hqp
  let Q := D.withLattice Λ N hN hin hout
  let ψ := realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
    (hM := E.filtration.lowerCentralSeries_eq_bot) φ
  refine ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex, N, hN, hin, hout, hQ, ?_⟩
  let := rightMetricSpace (hnil := E.filtration.realification.lowerCentralSeries_eq_bot) (E.basis.baseChange ℝ)
  let := Q.metricSpace
  let := E.metricSpace
  dsimp only
  intro κ hκ z hz a a' b b' r r' x x' hfactor hfactor' hr hr' ha
  obtain ⟨γ, hγ, hr⟩ := hr
  obtain ⟨γ', hγ', hr'⟩ := hr'
  have hrecover := recover_mapped_middle_coset_of_left_class ψ E.realLattice a b r κ x z γ hfactor hγ hr
  have hrecover' := recover_mapped_middle_coset_of_left_class ψ E.realLattice a' b' r' κ x' z γ' hfactor' hγ' hr'
  have hzinv : (E.basis.baseChange ℝ).equivFun (z⁻¹).coord ∈ realDenominatorGrid q := by
    simpa only [coord_inv, map_neg] using realDenominatorGrid_neg q hz
  rw [hrecover, hrecover']
  simpa only [map_inv, mul_assoc] using hmetric κ hκ z⁻¹ hzinv (ψ a)⁻¹ (ψ a')⁻¹ ha x x'

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

theorem exists_uniform_subgroup_recovery (s k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
      [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)] {d e : ℕ}
      (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M s e)
      (φ : L →ₗ⁅ℚ⁆ M), Function.Injective φ → ∀ {p : ℝ},
      0 ≤ p → D.GeometryComplexityLE p → E.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (E.basis.repr (φ (D.basis j)) i) ≤ p) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
      ∃ Λ : Subgroup E.filtration.Group, Λ ≤ E.lattice ∧
        (Λ.subgroupOf E.lattice).Characteristic ∧ (Λ.subgroupOf E.lattice).Normal ∧
        (Λ.subgroupOf E.lattice).FiniteIndex ∧ (Λ.relIndex E.lattice : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ (N : ℕ) (hN : 0 < N)
          (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates E.basis Λ)
          (hout : bchSubgroupCoordinates E.basis Λ ⊆ denominatorGrid N),
          let Q := E.withLattice Λ N hN hin hout
          Q.GeometryComplexityLE ((p + C) ^ C) ∧
          letI := rightMetricSpace (hnil := E.filtration.realification.lowerCentralSeries_eq_bot)
            (E.basis.baseChange ℝ)
          letI := D.metricSpace
          letI := Q.metricSpace
          let ψ := realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
            (hM := E.filtration.lowerCentralSeries_eq_bot) φ
          ∀ κ : E.RealGroup, κ ∈ E.realLattice → ∀ r : E.RealGroup,
            (E.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid q →
            ∀ a b x y : E.RealGroup, ∀ u v : D.RealGroup,
              (∀ i, |(E.basis.baseChange ℝ).repr a.coord i| ≤ Real.exp ((p + 2) ^ k)) →
              a * x * (κ⁻¹ * r) = ψ u → b * y * (κ⁻¹ * r) = ψ v →
              dist (QuotientGroup.mk x : Q.Space) (QuotientGroup.mk y) + dist a b <
                Real.exp (-((p + C) ^ C)) →
              dist (QuotientGroup.mk u : D.Space) (QuotientGroup.mk v) ≤
                Real.exp ((p + C) ^ C) *
                  (dist (QuotientGroup.mk x : Q.Space) (QuotientGroup.mk y) + dist a b) := by
  obtain ⟨A, _, hinverse⟩ := exists_native_immersion_local_inverse s
  obtain ⟨B, _, hnormalize⟩ := exists_uniform_normalized_recovery s k
  let X : Polynomial ℕ := Polynomial.X
  let T := X + (X + Polynomial.C A) ^ A
  let P := T + (T + Polynomial.C B) ^ B
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro L M _ _ _ _ _ _ _ _ _ _ _ _ d e D E φ hφ p hp hD hE hheight q hq hqp
  obtain ⟨Λ₀, _, _, _, _, _, N₀, hN₀, hin₀, hout₀, hE₀, hlocal⟩ :=
    hinverse D E φ hφ hp hD hE hheight
  let E₀ := E.withLattice Λ₀ N₀ hN₀ hin₀ hout₀
  let t := p + (p + A) ^ A
  have hpt : p ≤ t := le_add_of_nonneg_right (pow_nonneg (by positivity) _)
  have ht : 0 ≤ t := hp.trans hpt
  have hAt : (p + A) ^ A ≤ t := le_add_of_nonneg_left hp
  have hidHeight : ∀ i j, rationalLogHeight (E₀.basis.repr ((LieHom.id : M →ₗ⁅ℚ⁆ M) (E.basis j)) i) ≤ t := by
    intro i j
    apply rationalLogHeight_le_of_height (H := 1) _ (by simpa using Real.one_le_exp ht)
    change RationalHeightLE (E.basis.repr (E.basis j) i) 1
    rw [Basis.repr_self]
    by_cases h : j = i <;> simp [h, RationalHeightLE]
  obtain ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex, N, hN, hin, hout, hQ, hnorm⟩ :=
    hnormalize E E₀ (LieHom.id : M →ₗ⁅ℚ⁆ M) ht (hE.mono E hpt) (hE₀.mono E₀ hAt)
      hidHeight q hq (hqp.trans (Real.exp_le_exp.mpr hpt))
  let Q := E.withLattice Λ N hN hin hout
  let ψ := realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
    (hM := E.filtration.lowerCentralSeries_eq_bot) φ
  have hsum : t + (t + B) ^ B ≤ (p + C) ^ C := by
    simpa [P, T, X, t, Polynomial.eval₂_pow] using hbudget p hp
  have hBC : (t + B) ^ B ≤ (p + C) ^ C := (le_add_of_nonneg_left ht).trans hsum
  have hABC : (p + A) ^ A + (t + B) ^ B ≤ (p + C) ^ C := by
    dsimp [t] at hsum
    linarith
  refine ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex.trans (Real.exp_le_exp.mpr hBC),
    N, hN, hin, hout, hQ.mono Q hBC, ?_⟩
  let := rightMetricSpace (hnil := E.filtration.realification.lowerCentralSeries_eq_bot) (E.basis.baseChange ℝ)
  let := D.metricSpace
  let := Q.metricSpace
  let := E₀.metricSpace
  have hid (z : E.RealGroup) : realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
      (hM := E₀.filtration.lowerCentralSeries_eq_bot) (LieHom.id : M →ₗ⁅ℚ⁆ M) z = z := by
    apply NilpotentLieBCHGroup.ext
    exact realificationLieHom_id_apply z.coord
  dsimp only
  intro κ hκ r hr a b x y u v ha hu hv hnear
  have ha' : ∀ i, |(E.basis.baseChange ℝ).repr a.coord i| ≤ Real.exp ((t + 2) ^ k) :=
    fun i => (ha i).trans (Real.exp_le_exp.mpr (pow_le_pow_left₀ (by linarith) (by linarith) k))
  have hd := hnorm κ hκ r hr a b ha' x y
  simp only [hid] at hd
  rw [hu, hv] at hd
  change dist (QuotientGroup.mk (ψ u) : E₀.Space) (QuotientGroup.mk (ψ v)) ≤
    Real.exp ((t + B) ^ B) * dist (QuotientGroup.mk x : Q.Space) (QuotientGroup.mk y) +
      dist a b at hd
  let delta := dist (QuotientGroup.mk x : Q.Space) (QuotientGroup.mk y) + dist a b
  have hdelta : 0 ≤ delta := add_nonneg dist_nonneg dist_nonneg
  have hNpos : 1 ≤ Real.exp ((t + B) ^ B) := Real.one_le_exp (pow_nonneg (by positivity) _)
  have hbound : dist (QuotientGroup.mk (ψ u) : E₀.Space) (QuotientGroup.mk (ψ v)) ≤
      Real.exp ((t + B) ^ B) * delta := by
    apply hd.trans
    dsimp [delta]
    calc
      _ ≤ Real.exp ((t + B) ^ B) *
          dist (QuotientGroup.mk x : Q.Space) (QuotientGroup.mk y) +
          Real.exp ((t + B) ^ B) * dist a b :=
        add_le_add le_rfl (by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hNpos (show 0 ≤ dist a b from dist_nonneg))
      _ = _ := (mul_add _ _ _).symm
  have hsmall : dist (QuotientGroup.mk (ψ u) : E₀.Space) (QuotientGroup.mk (ψ v)) <
      Real.exp (-((p + A) ^ A)) := by
    apply hbound.trans_lt
    calc
      _ < Real.exp ((t + B) ^ B) * Real.exp (-((p + C) ^ C)) :=
        mul_lt_mul_of_pos_left hnear (Real.exp_pos _)
      _ = Real.exp ((t + B) ^ B - (p + C) ^ C) := by rw [← Real.exp_add, sub_eq_add_neg]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  apply (hlocal u v hsmall).trans
  calc
    _ ≤ Real.exp ((p + A) ^ A) * (Real.exp ((t + B) ^ B) * delta) :=
      mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
    _ = Real.exp ((p + A) ^ A + (t + B) ^ B) * delta := by rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hABC) hdelta

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct NNReal

theorem exists_factorwise_subgroup_recovery (s k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
      {L : ι → Type*} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
      [TopologicalSpace (ℝ ⊗[ℚ] (∀ i, L i))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L i))]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, L i))] [T2Space (ℝ ⊗[ℚ] (∀ i, L i))]
      {M : Type*} [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
      {d : ι → ℕ} {e : ℕ} (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))
      (V : RationalFilteredNilmanifold M s e) (φ : M →ₗ⁅ℚ⁆ (∀ i, L i)),
      Function.Injective φ → ∀ {p : ℝ}, 0 ≤ p → (Fintype.card ι : ℝ) ≤ p →
      (∀ i, (D i).GeometryComplexityLE p) → (pi D).GeometryComplexityLE p →
      V.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight ((pi D).basis.repr (φ (V.basis j)) i) ≤ p) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
      ∃ (Δ : ∀ i, Subgroup (D i).filtration.Group) (N : ι → ℕ)
        (hN : ∀ i, 0 < N i)
        (hin : ∀ i, scaledIntegerGrid (N i) ⊆ bchSubgroupCoordinates (D i).basis (Δ i))
        (hout : ∀ i, bchSubgroupCoordinates (D i).basis (Δ i) ⊆ denominatorGrid (N i)),
        let E := fun i => (D i).withLattice (Δ i) (N i) (hN i) (hin i) (hout i)
        (∀ i, Δ i ≤ (D i).lattice ∧ ((Δ i).subgroupOf (D i).lattice).Characteristic ∧
          ((Δ i).subgroupOf (D i).lattice).Normal ∧ ((Δ i).subgroupOf (D i).lattice).FiniteIndex ∧
          ((Δ i).relIndex (D i).lattice : ℝ) ≤ Real.exp ((p + C) ^ C)) ∧
        (∀ i, (E i).GeometryComplexityLE ((p + C) ^ C)) ∧
        (pi E).GeometryComplexityLE ((p + C) ^ C) ∧
        letI : ∀ i, MetricSpace (E i).Space := fun i => (E i).metricSpace
        letI := V.metricSpace
        let ψ := realificationMap (hnil := V.filtration.lowerCentralSeries_eq_bot)
          (hM := (pi D).filtration.lowerCentralSeries_eq_bot) φ
        ∀ κ : (pi D).RealGroup, κ ∈ (pi D).realLattice → ∀ r : (pi D).RealGroup,
          ((pi D).basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid q →
          ∀ a b x y : (pi D).RealGroup, ∀ u v : V.RealGroup,
            (∀ i, |((pi D).basis.baseChange ℝ).repr a.coord i| ≤ Real.exp ((p + 2) ^ k)) →
            a * x * (κ⁻¹ * r) = ψ u → b * y * (κ⁻¹ * r) = ψ v →
            ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ Real.exp (-((p + C) ^ C)) →
              (∀ i, dist (QuotientGroup.mk (productProjectionHom D i x) : (E i).Space)
                (QuotientGroup.mk (productProjectionHom D i y)) ≤ ρ) →
              (∀ i,
                letI := rightMetricSpace (hnil := (D i).filtration.realification.lowerCentralSeries_eq_bot)
                  ((D i).basis.baseChange ℝ)
                dist (productProjectionHom D i a) (productProjectionHom D i b) ≤ ρ) →
              dist (QuotientGroup.mk u : V.Space) (QuotientGroup.mk v) ≤ Real.exp ((p + C) ^ C) * ρ := by
  obtain ⟨A, _, hrecovery⟩ := exists_uniform_subgroup_recovery s k
  obtain ⟨B, _, hfactor⟩ := exists_native_factorwise_covers
  let X : Polynomial ℕ := Polynomial.X
  let T := X + (X + Polynomial.C A) ^ A
  let F := (X + 4) ^ 4 + 1
  let P := T + (T + Polynomial.C B) ^ B + F + 1
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro ι _ _ L _ _ _ _ _ _ _ _ _ _ M _ _ _ _ _ _ d e D V φ hφ p hp hι hD hprod hV hheight q hq hqp
  obtain ⟨Λ, _, _, _, _, _, m, hm, hin₀, hout₀, hQ, hrecover⟩ :=
    hrecovery V (pi D) φ hφ hp hV hprod hheight q hq hqp
  let Q := (pi D).withLattice Λ m hm hin₀ hout₀
  let t := p + (p + A) ^ A
  have hpt : p ≤ t := le_add_of_nonneg_right (pow_nonneg (by positivity) _)
  have ht : 0 ≤ t := hp.trans hpt
  have hAt : (p + A) ^ A ≤ t := le_add_of_nonneg_left hp
  obtain ⟨Δ, N, hN, hin, hout, hindex, hE, hpi, hsub⟩ :=
    hfactor D Λ m hm hin₀ ht (hι.trans hpt) (fun i => (hD i).mono (D i) hpt)
      (hQ.2.1.trans (Real.exp_le_exp.mpr hAt))
  let E := fun i => (D i).withLattice (Δ i) (N i) (hN i) (hin i) (hout i)
  have hsum : t + (t + B) ^ B + ((p + 4) ^ 4 + 1) + 1 ≤ (p + C) ^ C := by
    simpa [P, F, T, X, t, Polynomial.eval₂_pow] using hbudget p hp
  have hBC : (t + B) ^ B ≤ (p + C) ^ C := by
    linarith [show 0 ≤ (p + 4) ^ 4 from by positivity]
  have hAC : (p + A) ^ A + ((p + 4) ^ 4 + 1) + 1 ≤ (p + C) ^ C := by
    linarith [show 0 ≤ (t + B) ^ B from by positivity]
  refine ⟨Δ, N, hN, hin, hout, ?_, fun i => (hE i).mono (E i) hBC, hpi.mono (pi E) hBC, ?_⟩
  · intro i
    rcases hindex i with ⟨hle, hchar, hnormal, hfinite, hi⟩
    exact ⟨hle, hchar, hnormal, hfinite, hi.trans (Real.exp_le_exp.mpr hBC)⟩
  let : ∀ i, MetricSpace (E i).Space := fun i => (E i).metricSpace
  let := V.metricSpace
  let := Q.metricSpace
  let := (pi E).metricSpace
  let := rightMetricSpace (hnil := (pi D).filtration.realification.lowerCentralSeries_eq_bot)
    ((pi D).basis.baseChange ℝ)
  dsimp only
  intro κ hκ r hr a b x y u v ha hu hv ρ hρ hsmall hinput hleft
  have hcoord : dist (productSpaceEquiv E (QuotientGroup.mk x))
      (productSpaceEquiv E (QuotientGroup.mk y)) ≤ ρ := (dist_pi_le_iff hρ).mpr hinput
  have hfull := (productSpaceEquiv_symm_lipschitz E).dist_le_mul
    (productSpaceEquiv E (QuotientGroup.mk x)) (productSpaceEquiv E (QuotientGroup.mk y))
  simp only [Equiv.symm_apply_apply] at hfull
  have hprojection : dist (QuotientGroup.mk x : Q.Space) (QuotientGroup.mk y) ≤
      dist (QuotientGroup.mk x : (pi E).Space) (QuotientGroup.mk y) := by
    have h := (sublatticeProjection_lipschitz Q (pi E) hsub rfl).dist_le_mul
      (QuotientGroup.mk x) (QuotientGroup.mk y)
    change dist (QuotientGroup.mk x : Q.Space) (QuotientGroup.mk y) ≤
      (1 : ℝ) * dist (QuotientGroup.mk x : (pi E).Space) (QuotientGroup.mk y) at h
    simpa only [one_mul] using h
  have hcovered : dist (QuotientGroup.mk x : Q.Space) (QuotientGroup.mk y) ≤
      (productMetricBound d : ℝ) * ρ :=
    hprojection.trans (hfull.trans (mul_le_mul_of_nonneg_left hcoord (productMetricBound d).coe_nonneg))
  have hleftbound := native_product_group_dist_le D a b hρ hleft
  have hK : 2 * (productMetricBound d : ℝ) ≤ Real.exp ((p + 4) ^ 4 + 1) := by
    calc
      _ ≤ Real.exp 1 * Real.exp ((p + 4) ^ 4) :=
        mul_le_mul (by linarith [Real.add_one_le_exp (1 : ℝ)])
          (productMetricBound_le_exp d hp hι (fun i => (hD i).1))
          (productMetricBound d).coe_nonneg (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, add_comm]
  have htotal : dist (QuotientGroup.mk x : Q.Space) (QuotientGroup.mk y) + dist a b ≤
      Real.exp ((p + 4) ^ 4 + 1) * ρ := by
    calc
      _ ≤ (productMetricBound d : ℝ) * ρ + (productMetricBound d : ℝ) * ρ :=
        add_le_add hcovered hleftbound
      _ = (2 * (productMetricBound d : ℝ)) * ρ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hK hρ
  have hnear : dist (QuotientGroup.mk x : Q.Space) (QuotientGroup.mk y) + dist a b <
      Real.exp (-((p + A) ^ A)) := by
    calc
      _ ≤ Real.exp ((p + 4) ^ 4 + 1) * ρ := htotal
      _ ≤ Real.exp ((p + 4) ^ 4 + 1) * Real.exp (-((p + C) ^ C)) :=
        mul_le_mul_of_nonneg_left hsmall (Real.exp_pos _).le
      _ = Real.exp (((p + 4) ^ 4 + 1) - (p + C) ^ C) := by
        rw [← Real.exp_add, sub_eq_add_neg]
      _ < _ := Real.exp_lt_exp.mpr (by linarith)
  apply (hrecover κ hκ r hr a b x y u v ha hu hv hnear).trans
  calc
    _ ≤ Real.exp ((p + A) ^ A) * (Real.exp ((p + 4) ^ 4 + 1) * ρ) :=
      mul_le_mul_of_nonneg_left htotal (Real.exp_pos _).le
    _ = Real.exp ((p + A) ^ A + ((p + 4) ^ 4 + 1)) * ρ := by rw [← mul_assoc, ← Real.exp_add]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hρ

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct

theorem exists_native_square_recovery (s k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d)
      [TopologicalSpace (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra)]
      [T2Space (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra)] {p : ℝ},
      2 ≤ p → D.GeometryComplexityLE p →
      ∃ (b : Basis (Fin (finrank ℚ L)) ℚ L) (w : Fin (finrank ℚ L) → ℕ)
        (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ w i}))
        (m : ℕ) (hm : 0 < m)
        (hin : scaledIntegerGrid m ⊆ bchSubgroupCoordinates
          (D.filtration.squareFinBasis b w (hF 2)) (D.filtration.squareLattice D.lattice))
        (hout : bchSubgroupCoordinates (D.filtration.squareFinBasis b w (hF 2))
          (D.filtration.squareLattice D.lattice) ⊆ denominatorGrid m),
        let V := D.filtration.squareFiltration.ofAdaptedBasis
          (D.filtration.squareFinBasis b w (hF 2)) (NilpotentLieFiltration.squareFinWeight w)
          (D.filtration.squareFinBasis_layers b w hF)
          (D.filtration.squareLattice D.lattice) m hm hin hout
        (∀ i j, rationalLogHeight (D.basis.repr (b i) j) ≤ (p + C) ^ C) ∧
        V.GeometryComplexityLE ((p + C) ^ C) ∧
        ∃ (Δ : Bool → Subgroup D.filtration.Group) (l : Bool → ℕ)
          (hl : ∀ i, 0 < l i)
          (hlin : ∀ i, scaledIntegerGrid (l i) ⊆ bchSubgroupCoordinates D.basis (Δ i))
          (hlout : ∀ i, bchSubgroupCoordinates D.basis (Δ i) ⊆ denominatorGrid (l i)),
          let E := fun i => D.withLattice (Δ i) (l i) (hl i) (hlin i) (hlout i)
          (∀ i, Δ i ≤ D.lattice ∧ ((Δ i).subgroupOf D.lattice).Characteristic ∧
            ((Δ i).subgroupOf D.lattice).Normal ∧ ((Δ i).subgroupOf D.lattice).FiniteIndex ∧
            ((Δ i).relIndex D.lattice : ℝ) ≤ Real.exp ((p + C) ^ C)) ∧
          (∀ i, (E i).GeometryComplexityLE ((p + C) ^ C)) ∧
          letI : ∀ i, MetricSpace (E i).Space := fun i => (E i).metricSpace
          letI := V.metricSpace
          ∀ ε γ : D.RealGroup, γ ∈ D.realLattice →
            (∀ i, |(D.basis.baseChange ℝ).repr ε.coord i| ≤ Real.exp ((p + 2) ^ k)) →
            ∀ a b c d : D.RealGroup, ∀ u v : D.filtration.squareFiltration.realification.Group,
              D.filtration.realSquareFstHom u = ε⁻¹ * a * γ⁻¹ →
              D.filtration.realSquareSndHom u = b →
              D.filtration.realSquareFstHom v = ε⁻¹ * c * γ⁻¹ →
              D.filtration.realSquareSndHom v = d →
              ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ Real.exp (-((p + C) ^ C)) →
                dist (QuotientGroup.mk a : (E true).Space) (QuotientGroup.mk c) ≤ ρ →
                dist (QuotientGroup.mk b : (E false).Space) (QuotientGroup.mk d) ≤ ρ →
                dist (QuotientGroup.mk u : V.Space) (QuotientGroup.mk v) ≤
                  Real.exp ((p + C) ^ C) * ρ := by
  obtain ⟨A, _, hrecovery⟩ := exists_factorwise_subgroup_recovery s k
  let X : Polynomial ℕ := Polynomial.X
  let S := ((X + 3) ^ 11 + 2 * X + 5) ^ 11
  let T := X + S + (X + 4) ^ 2 + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (T + (T + Polynomial.C A) ^ A)
  refine ⟨C, hC, ?_⟩
  intro L _ _ d _ _ _ _ D _ _ _ _ p hp hD
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨b, w, hF, m, hm, hin, hout, hb, hV⟩ := D.exists_controlled_square_geometry hp0 hD
  let V := D.filtration.squareFiltration.ofAdaptedBasis
    (D.filtration.squareFinBasis b w (hF 2)) (NilpotentLieFiltration.squareFinWeight w)
    (D.filtration.squareFinBasis_layers b w hF)
    (D.filtration.squareLattice D.lattice) m hm hin hout
  let D₂ := fun _ : Bool => D
  let : FiniteDimensional ℚ (Bool → L) := (productFinBasis D₂).finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (Bool → L))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (Bool → L)) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (Bool → L)) := realification_moduleTopology_t2 (productFinBasis D₂)
  let r := p + squareGeometryBudget p + (p + 4) ^ 2 + 2
  have hS : 0 ≤ squareGeometryBudget p := squareGeometryBudget_nonneg hp0
  have hpr : p ≤ r := by dsimp [r]; nlinarith [sq_nonneg (p + 4)]
  have hpr2 : p + 2 ≤ r := by dsimp [r]; nlinarith [sq_nonneg (p + 4)]
  have hSr : squareGeometryBudget p ≤ r := by dsimp [r]; nlinarith [sq_nonneg (p + 4)]
  have hrr : (p + 2) ^ 2 ≤ r := by dsimp [r]; nlinarith
  have hr : 0 ≤ r := hp0.trans hpr
  have hbool : (Fintype.card Bool : ℝ) ≤ p := by
    simpa only [Fintype.card_bool, Nat.cast_ofNat] using hp
  have hprod := (pi_geometry D₂ hp0 hbool (fun _ => hD)).mono (pi D₂) hrr
  have hmatrix : ∀ i j, rationalLogHeight ((pi D₂).basis.repr
      (D.filtration.squarePairMap (V.basis j)) i) ≤ r := by
    intro i j
    exact (D.squarePairMap_matrix_logHeight b w (hF 2) (by linarith : 0 ≤ p + 1)
      (fun i j => hb j i) i j).trans (by linarith)
  obtain ⟨Δ, l, hl, hlin, hlout, hindex, hE, _, hrecover⟩ :=
    hrecovery D₂ V D.filtration.squarePairMap D.filtration.squarePairMap_injective
      hr (hbool.trans hpr) (fun _ => hD.mono D hpr) hprod (hV.mono V hSr) hmatrix
      1 (by decide) (by simpa only [Nat.cast_one] using Real.one_le_exp hr)
  let E := fun i => D.withLattice (Δ i) (l i) (hl i) (hlin i) (hlout i)
  have hsum : r + (r + A) ^ A ≤ (p + C) ^ C := by
    simpa [X, S, T, r, squareGeometryBudget, Polynomial.eval₂_pow] using hbudget p hp0
  have hAC : (r + A) ^ A ≤ (p + C) ^ C := (le_add_of_nonneg_left hr).trans hsum
  have hrC : r ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (pow_nonneg (by positivity) _)).trans hsum
  refine ⟨b, w, hF, m, hm, hin, hout, fun i j => (hb i j).trans (by linarith),
    hV.mono V (hSr.trans hrC),
    Δ, l, hl, hlin, hlout, ?_, fun i => (hE i).mono (E i) hAC, ?_⟩
  · intro i
    rcases hindex i with ⟨hle, hchar, hnormal, hfinite, hbound⟩
    exact ⟨hle, hchar, hnormal, hfinite, hbound.trans (Real.exp_le_exp.mpr hAC)⟩
  let : ∀ i, MetricSpace (E i).Space := fun i => (E i).metricSpace
  let := V.metricSpace
  dsimp only
  intro ε γ hγ hε a b c d u v huf hus hvf hvs ρ hρ hsmall hfirst hsecond
  let e := realBCHPiEquiv (fun _ : Bool => D.filtration)
  let K := e.symm (fun flag => cond flag γ 1)
  let B := e.symm (fun flag => cond flag ε⁻¹ 1)
  let P := e.symm (fun flag => cond flag a b)
  let Q := e.symm (fun flag => cond flag c d)
  have hK : K ∈ (pi D₂).realLattice := by
    apply pi_symm_mem_realLattice D₂
    intro flag
    cases flag
    · exact D.realLattice.one_mem
    · exact hγ
  have hgrid : ((pi D₂).basis.baseChange ℝ).equivFun (1 : (pi D₂).RealGroup).coord ∈
      realDenominatorGrid 1 := by
    refine ⟨fun _ => 0, ?_⟩
    simp only [coord_one, map_zero, Nat.cast_one, one_smul, Int.cast_zero, Pi.zero_def]
  have hB : ∀ i, |((pi D₂).basis.baseChange ℝ).repr B.coord i| ≤ Real.exp ((r + 2) ^ k) := by
    intro i
    exact (D.squareNormalizer_coordinate_bound ε (Real.exp_pos _).le hε i).trans
      (Real.exp_le_exp.mpr (pow_le_pow_left₀ (by positivity) (by linarith) k))
  have hu : B * P * (K⁻¹ * 1) = D.filtration.realSquarePairHom u := by
    simpa only [mul_one] using D.filtration.realSquarePairHom_normalization ε γ a b u huf hus
  have hv : B * Q * (K⁻¹ * 1) = D.filtration.realSquarePairHom v := by
    simpa only [mul_one] using D.filtration.realSquarePairHom_normalization ε γ c d v hvf hvs
  have hnear : ρ ≤ Real.exp (-((r + A) ^ A)) :=
    hsmall.trans (Real.exp_le_exp.mpr (neg_le_neg hAC))
  have hP (flag : Bool) : productProjectionHom D₂ flag P = cond flag a b :=
    productProjectionHom_pi_symm D₂ (fun flag => cond flag a b) flag
  have hQ (flag : Bool) : productProjectionHom D₂ flag Q = cond flag c d :=
    productProjectionHom_pi_symm D₂ (fun flag => cond flag c d) flag
  have hinput : ∀ i, dist (QuotientGroup.mk (productProjectionHom D₂ i P) : (E i).Space)
      (QuotientGroup.mk (productProjectionHom D₂ i Q)) ≤ ρ := by
    intro flag
    rw [hP, hQ]
    cases flag
    · exact hsecond
    · exact hfirst
  have hd := hrecover K hK 1 hgrid B B P Q u v hB hu hv ρ hρ hnear hinput
    (fun _ => by simpa only [dist_self] using hρ)
  exact hd.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hAC) hρ)

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeMultilinearQuadruples
noncomputable section
namespace OAI

section

namespace Erdos3.NativeCorrelationStructure

open scoped TensorProduct BigOperators

attribute [local instance] NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff
  NativeVectorCorrelation.lie NativeVectorCorrelation.algebra
  NativeVectorCorrelation.topology NativeVectorCorrelation.topologicalAdd
  NativeVectorCorrelation.continuousSMul NativeVectorCorrelation.hausdorff

variable {s r N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
  (W : NativeCorrelationStructure s r N p f)

theorem exists_fixed_transferred_correlation {K : Type*} [Fintype K] {q : ℝ}
    {eta : K → (Fin 2 → ℤ) → ℂ}
    (E : NativeIntegerVectorEquivalence s q W.mixed.eval eta)
    (hunit : ∀ x, ∑ k, ‖eta k x‖ ^ 2 = 1) :
    ∃ (j : Fin W.mixed.outputDim) (k : K)
      (a : Fin (E.selectedExpansion j k).count) (i : Fin W.family.outputDim)
      (H : Finset (ZMod N)), H ⊆ W.shifts ∧ H.Nonempty ∧
      Real.exp (-(3 * p + 2 * q)) * Fintype.card (ZMod N) ≤ (H.card : ℝ) ∧
      ∀ h ∈ H, ∃ hh : h ∈ W.shifts,
        (W.selectedWitness ⟨h, hh⟩).coordinate = (j, i) ∧
        Real.exp (-(p + 2 * q)) ≤
          ‖𝔼 x, multiplicativeDerivative f h x * star
            (eta k (correlationInput (h.val : ℤ) (x.val : ℤ)) *
              W.family.evalCyclic N i h x *
              (W.selectedWitness ⟨h, hh⟩).test.evalCyclic N (fun _ => x) *
              ((E.selectedExpansion j k).test a).eval
                (correlationInput (h.val : ℤ) (x.val : ℤ)))‖ := by
  classical
  let P := E.ExpansionIndex × Fin W.family.outputDim
  let rel (h : ZMod N) (_ : Unit) (c : P) : Prop :=
    ∃ hh : h ∈ W.shifts,
      (W.selectedWitness ⟨h, hh⟩).coordinate = (c.1.1, c.2) ∧
      Real.exp (-(p + 2 * q)) ≤
        ‖𝔼 x, multiplicativeDerivative f h x * star
          (eta c.1.2.1 (correlationInput (h.val : ℤ) (x.val : ℤ)) *
            W.family.evalCyclic N c.2 h x *
            (W.selectedWitness ⟨h, hh⟩).test.evalCyclic N (fun _ => x) *
            ((E.selectedExpansion c.1.1 c.1.2.1).test c.1.2.2).eval
              (correlationInput (h.val : ℤ) (x.val : ℤ)))‖
  have hchoice : ∀ h ∈ W.shifts, ∀ u, ∃ c, rel h u c := by
    intro h hh _
    obtain ⟨k, a, hcorr⟩ := W.mixed_correlation_transfer E hunit ⟨h, hh⟩
    refine ⟨(⟨(W.selectedWitness ⟨h, hh⟩).coordinate.1, k, a⟩,
      (W.selectedWitness ⟨h, hh⟩).coordinate.2), hh, ?_, hcorr⟩
    exact (Prod.eta _).symm
  have hcount : (Fintype.card P : ℝ) ≤ Real.exp (2 * p + 2 * q) := by
    have hleft : (Fintype.card (Fin W.mixed.outputDim) : ℝ) ≤ Real.exp p := by
      simpa only [Fintype.card_fin] using W.mixed.output_bound
    have hindex := E.expansionIndex_card_bound hleft E.right_dimension
    change (Fintype.card (E.ExpansionIndex × Fin W.family.outputDim) : ℝ) ≤ _
    rw [Fintype.card_prod, Nat.cast_mul, Fintype.card_fin]
    calc
      _ ≤ Real.exp (p + q + q) * Real.exp p :=
        mul_le_mul hindex W.family.output_bound (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  obtain ⟨c, H, hsub, hH, hsize, hfixed⟩ :=
    exists_large_fixed_choices W.shifts W.nonempty rel hchoice hcount
  have hsize' : Real.exp (-(2 * p + 2 * q)) * (W.shifts.card : ℝ) ≤ (H.card : ℝ) := by
    simpa only [Fintype.card_unit, Nat.cast_one, mul_one] using hsize
  refine ⟨(c ()).1.1, (c ()).1.2.1, (c ()).1.2.2, (c ()).2, H, hsub, hH,
    ?_, fun h hh => hfixed h hh ()⟩
  calc
    _ = Real.exp (-(2 * p + 2 * q)) *
        (Real.exp (-p) * Fintype.card (ZMod N)) := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ Real.exp (-(2 * p + 2 * q)) * (W.shifts.card : ℝ) :=
      mul_le_mul_of_nonneg_left W.density (Real.exp_nonneg _)
    _ ≤ _ := hsize'

end Erdos3.NativeCorrelationStructure

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

attribute [local instance] NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff
  NativeVectorCorrelation.lie NativeVectorCorrelation.algebra
  NativeVectorCorrelation.topology NativeVectorCorrelation.topologicalAdd
  NativeVectorCorrelation.continuousSMul NativeVectorCorrelation.hausdorff

theorem exists_fixed_multilinearized_correlation (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {r N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
      (W : NativeCorrelationStructure s r N p f),
      ∃ V : NativeMultidegreeNilcharacter
          (fun _ : ReplicatedIndex (mixedCorrelationDegree s) => 1) ((p + C) ^ C),
        V.dim ≤ 2 ^ (s + 1) * W.mixed.dim ∧
        (∀ (e : ReplicatedPermutation (mixedCorrelationDegree s)) k x,
          V.eval k (fun j => x ((replicatedPermutation (mixedCorrelationDegree s) e).symm j)) =
            V.eval k x) ∧
        ∃ E : NativeIntegerVectorEquivalence s ((p + C) ^ C)
            W.mixed.eval (fun k x => V.eval k (fun j => x j.1)),
          ∃ (j : Fin W.mixed.outputDim) (k : Fin V.outputDim)
            (a : Fin (E.selectedExpansion j k).count) (i : Fin W.family.outputDim)
            (H : Finset (ZMod N)), H ⊆ W.shifts ∧ H.Nonempty ∧
            Real.exp (-(3 * p + 2 * (p + C) ^ C)) * Fintype.card (ZMod N) ≤ (H.card : ℝ) ∧
            ∀ h ∈ H, ∃ hh : h ∈ W.shifts,
              (W.selectedWitness ⟨h, hh⟩).coordinate = (j, i) ∧
              Real.exp (-(p + 2 * (p + C) ^ C)) ≤
                ‖𝔼 x, multiplicativeDerivative f h x * star
                  (V.eval k (fun l => correlationInput (h.val : ℤ) (x.val : ℤ) l.1) *
                    W.family.evalCyclic N i h x *
                    (W.selectedWitness ⟨h, hh⟩).test.evalCyclic N (fun _ => x) *
                    ((E.selectedExpansion j k).test a).eval
                      (correlationInput (h.val : ℤ) (x.val : ℤ)))‖ := by
  obtain ⟨C, hC, htransfer⟩ := exists_multilinearized_correlation s
  refine ⟨C, hC, ?_⟩
  intro r N _ p f W
  obtain ⟨V, hdim, hsymm, E, _⟩ := htransfer W
  exact ⟨V, hdim, hsymm, E, W.exists_fixed_transferred_correlation E
    (fun x => V.unit_eval (fun j => x j.1))⟩

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

attribute [local instance] NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff
  NativeVectorCorrelation.lie NativeVectorCorrelation.algebra
  NativeVectorCorrelation.topology NativeVectorCorrelation.topologicalAdd
  NativeVectorCorrelation.continuousSMul NativeVectorCorrelation.hausdorff

theorem exists_weighted_multilinear_correlation_with_equivalence (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {r N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
      (W : NativeCorrelationStructure s r N p f), (∀ x, ‖f x‖ ≤ 1) →
      ∃ V : NativeMultidegreeNilcharacter
          (fun _ : ReplicatedIndex (mixedCorrelationDegree s) => 1) ((p + C) ^ C),
        V.dim ≤ 2 ^ (s + 1) * W.mixed.dim ∧
        (∀ (e : ReplicatedPermutation (mixedCorrelationDegree s)) k x,
          V.eval k (fun j => x ((replicatedPermutation (mixedCorrelationDegree s) e).symm j)) =
            V.eval k x) ∧
        NativeIntegerVectorEquivalence s ((p + C) ^ C) W.mixed.eval
          (fun k x => V.eval k (fun j => x j.1)) ∧
        ∃ (k : Fin V.outputDim) (i : Fin W.family.outputDim) (weight : ZMod N → ℂ)
          (H : Finset (ZMod N)), (∀ x, ‖weight x‖ ≤ 1) ∧ H ⊆ W.shifts ∧ H.Nonempty ∧
          Real.exp (-((p + C) ^ C)) * Fintype.card (ZMod N) ≤ (H.card : ℝ) ∧
          ∀ h ∈ H, Nonempty (NativeVectorCorrelation (s - 1) N ((p + C) ^ C)
            (fun _ : Unit => fun x => multiplicativeDerivative f h x * star
              ((V.eval k (fun j => correlationInput (h.val : ℤ) (x.val : ℤ) j.1) *
                W.family.evalCyclic N i h x) * weight x))) := by
  obtain ⟨a, _, hmulti⟩ := exists_fixed_multilinearized_correlation s
  obtain ⟨c, _, hsplit⟩ := exists_split_global_error s
  let X : Polynomial ℕ := Polynomial.X
  let Q₀ := (X + Polynomial.C a) ^ a
  let B₀ := 2 * X + 3 * Q₀ + 3
  let R₀ := (B₀ + Polynomial.C c) ^ c
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (4 * X + 4 * Q₀ + R₀ + 4)
  refine ⟨C, hC, ?_⟩
  intro r N _ p f W hf
  have hp : 0 ≤ p := (Nat.cast_nonneg W.mixed.dim).trans W.mixed.complexity.1.1
  let q := (p + a) ^ a
  let b := 2 * p + 3 * q + 3
  let R := (b + c) ^ c
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hb : 2 ≤ b := by dsimp [b]; linarith only [hp, hq]
  have hpb : p ≤ b := by dsimp [b]; linarith only [hp, hq]
  have hqb : q ≤ b := by dsimp [b]; linarith only [hp, hq]
  have hcb : p + 2 * q ≤ b := by dsimp [b]; linarith only [hp, hq]
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hpoly : 4 * p + 4 * q + R + 4 ≤ (p + C) ^ C := by
    simpa [X, Q₀, B₀, R₀, q, b, R, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by linarith only [hp, hq, hR, hpoly]
  have hRC : R ≤ (p + C) ^ C := by linarith only [hp, hq, hR, hpoly]
  have hdenseC : 3 * p + 2 * q + R ≤ (p + C) ^ C := by linarith only [hp, hq, hR, hpoly]
  obtain ⟨V, hdim, hsymm, E, j, k, z, i, H, hsub, hH, hdense, hcorr⟩ := hmulti W
  let T := (E.selectedExpansion j k).test z
  let m (h x : ZMod N) :=
    V.eval k (fun l => correlationInput (h.val : ℤ) (x.val : ℤ) l.1) *
      W.family.evalCyclic N i h x
  have hm (h x : ZMod N) : ‖m h x‖ ≤ 1 := by
    dsimp only [m]
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (V.norm_eval k _)).trans
      (W.family.norm_eval i h (x.val : ℤ))
  have hinput (h n : ℤ) : correlationInput h n = ![h, n] := by
    funext t
    fin_cases t <;> rfl
  have hcor' (h : ZMod N) (hh : h ∈ H) : Real.exp (-b) ≤
      ‖𝔼 x, multiplicativeDerivative f h x * star
        (m h x * (W.selectedWitness ⟨h, hsub hh⟩).test.evalCyclic N (fun _ => x) *
          T.eval ![(h.val : ℤ), (x.val : ℤ)])‖ := by
    obtain ⟨hh', _, hc⟩ := hcorr h hh
    apply (Real.exp_le_exp.mpr (neg_le_neg hcb)).trans
    simpa only [m, T, hinput] using hc
  obtain ⟨weight, S, hweight, hSH, hS, hsize, hnew⟩ := hsplit W T b hb hpb
    (((E.selectedExpansion j k).complexity z).mono hqb) H hsub hH m hm hf hcor'
  have htotal : Real.exp (-(3 * p + 2 * q + R)) * Fintype.card (ZMod N) ≤ (S.card : ℝ) := by
    calc
      _ = Real.exp (-R) * (Real.exp (-(3 * p + 2 * q)) * Fintype.card (ZMod N)) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (-R) * (H.card : ℝ) := mul_le_mul_of_nonneg_left hdense (Real.exp_nonneg _)
      _ ≤ _ := hsize
  refine ⟨V.mono hqC, hdim, hsymm, E.mono hqC, k, i, weight, S, hweight, hSH.trans hsub, hS, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hdenseC))
      (Nat.cast_nonneg _)).trans htotal
  · intro h hh
    obtain ⟨Z⟩ := hnew h hh
    exact ⟨Z.mono hRC⟩

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

attribute [local instance] NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff
  NativeVectorCorrelation.lie NativeVectorCorrelation.algebra
  NativeVectorCorrelation.topology NativeVectorCorrelation.topologicalAdd
  NativeVectorCorrelation.continuousSMul NativeVectorCorrelation.hausdorff

theorem exists_weighted_multilinear_correlation (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {r N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
      (W : NativeCorrelationStructure s r N p f), (∀ x, ‖f x‖ ≤ 1) →
      ∃ V : NativeMultidegreeNilcharacter
          (fun _ : ReplicatedIndex (mixedCorrelationDegree s) => 1) ((p + C) ^ C),
        V.dim ≤ 2 ^ (s + 1) * W.mixed.dim ∧
        (∀ (e : ReplicatedPermutation (mixedCorrelationDegree s)) k x,
          V.eval k (fun j => x ((replicatedPermutation (mixedCorrelationDegree s) e).symm j)) =
            V.eval k x) ∧
        ∃ (k : Fin V.outputDim) (i : Fin W.family.outputDim) (weight : ZMod N → ℂ)
          (H : Finset (ZMod N)), (∀ x, ‖weight x‖ ≤ 1) ∧ H ⊆ W.shifts ∧ H.Nonempty ∧
          Real.exp (-((p + C) ^ C)) * Fintype.card (ZMod N) ≤ (H.card : ℝ) ∧
          ∀ h ∈ H, Nonempty (NativeVectorCorrelation (s - 1) N ((p + C) ^ C)
            (fun _ : Unit => fun x => multiplicativeDerivative f h x * star
              ((V.eval k (fun j => correlationInput (h.val : ℤ) (x.val : ℤ) j.1) *
                W.family.evalCyclic N i h x) * weight x))) := by
  obtain ⟨a, _, hmulti⟩ := exists_fixed_multilinearized_correlation s
  obtain ⟨c, _, hsplit⟩ := exists_split_global_error s
  let X : Polynomial ℕ := Polynomial.X
  let Q₀ := (X + Polynomial.C a) ^ a
  let B₀ := 2 * X + 3 * Q₀ + 3
  let R₀ := (B₀ + Polynomial.C c) ^ c
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (4 * X + 4 * Q₀ + R₀ + 4)
  refine ⟨C, hC, ?_⟩
  intro r N _ p f W hf
  have hp : 0 ≤ p := (Nat.cast_nonneg W.mixed.dim).trans W.mixed.complexity.1.1
  let q := (p + a) ^ a
  let b := 2 * p + 3 * q + 3
  let R := (b + c) ^ c
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hb : 2 ≤ b := by dsimp [b]; linarith only [hp, hq]
  have hpb : p ≤ b := by dsimp [b]; linarith only [hp, hq]
  have hqb : q ≤ b := by dsimp [b]; linarith only [hp, hq]
  have hcb : p + 2 * q ≤ b := by dsimp [b]; linarith only [hp, hq]
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hpoly : 4 * p + 4 * q + R + 4 ≤ (p + C) ^ C := by
    simpa [X, Q₀, B₀, R₀, q, b, R, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by linarith only [hp, hq, hR, hpoly]
  have hRC : R ≤ (p + C) ^ C := by linarith only [hp, hq, hR, hpoly]
  have hdenseC : 3 * p + 2 * q + R ≤ (p + C) ^ C := by linarith only [hp, hq, hR, hpoly]
  obtain ⟨V, hdim, hsymm, E, j, k, z, i, H, hsub, hH, hdense, hcorr⟩ := hmulti W
  let T := (E.selectedExpansion j k).test z
  let m (h x : ZMod N) :=
    V.eval k (fun l => correlationInput (h.val : ℤ) (x.val : ℤ) l.1) *
      W.family.evalCyclic N i h x
  have hm (h x : ZMod N) : ‖m h x‖ ≤ 1 := by
    dsimp only [m]
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (V.norm_eval k _)).trans
      (W.family.norm_eval i h (x.val : ℤ))
  have hinput (h n : ℤ) : correlationInput h n = ![h, n] := by
    funext t
    fin_cases t <;> rfl
  have hcor' (h : ZMod N) (hh : h ∈ H) : Real.exp (-b) ≤
      ‖𝔼 x, multiplicativeDerivative f h x * star
        (m h x * (W.selectedWitness ⟨h, hsub hh⟩).test.evalCyclic N (fun _ => x) *
          T.eval ![(h.val : ℤ), (x.val : ℤ)])‖ := by
    obtain ⟨hh', _, hc⟩ := hcorr h hh
    apply (Real.exp_le_exp.mpr (neg_le_neg hcb)).trans
    simpa only [m, T, hinput] using hc
  obtain ⟨weight, S, hweight, hSH, hS, hsize, hnew⟩ := hsplit W T b hb hpb
    (((E.selectedExpansion j k).complexity z).mono hqb) H hsub hH m hm hf hcor'
  have htotal : Real.exp (-(3 * p + 2 * q + R)) * Fintype.card (ZMod N) ≤ (S.card : ℝ) := by
    calc
      _ = Real.exp (-R) * (Real.exp (-(3 * p + 2 * q)) * Fintype.card (ZMod N)) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (-R) * (H.card : ℝ) := mul_le_mul_of_nonneg_left hdense (Real.exp_nonneg _)
      _ ≤ _ := hsize
  refine ⟨V.mono hqC, hdim, hsymm, k, i, weight, S, hweight, hSH.trans hsub, hS, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hdenseC))
      (Nat.cast_nonneg _)).trans htotal
  · intro h hh
    obtain ⟨Z⟩ := hnew h hh
    exact ⟨Z.mono hRC⟩

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

attribute [local instance] NativeVectorCorrelation.lie NativeVectorCorrelation.algebra
  NativeVectorCorrelation.topology NativeVectorCorrelation.topologicalAdd
  NativeVectorCorrelation.continuousSMul NativeVectorCorrelation.hausdorff

theorem exists_multilinear_quadruples_with_equivalence (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {r N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
      (W : NativeCorrelationStructure s r N p f), (∀ x, ‖f x‖ ≤ 1) →
      ∃ V : NativeMultidegreeNilcharacter
          (fun _ : ReplicatedIndex (mixedCorrelationDegree s) => 1) ((p + C) ^ C),
        V.dim ≤ 2 ^ (s + 1) * W.mixed.dim ∧
        (∀ (e : ReplicatedPermutation (mixedCorrelationDegree s)) k x,
          V.eval k (fun j => x ((replicatedPermutation (mixedCorrelationDegree s) e).symm j)) =
            V.eval k x) ∧
        NativeIntegerVectorEquivalence s ((p + C) ^ C) W.mixed.eval
          (fun k x => V.eval k (fun j => x j.1)) ∧
        ∃ (k : Fin V.outputDim) (i : Fin W.family.outputDim) (weight : ZMod N → ℂ)
          (H : Finset (ZMod N)), (∀ x, ‖weight x‖ ≤ 1) ∧ H ⊆ W.shifts ∧ H.Nonempty ∧
          Real.exp (-((p + C) ^ C)) * Fintype.card (ZMod N) ≤ (H.card : ℝ) ∧
          ∃ U : NativeCrossWitnesses (s - 1) N ((p + C) ^ C)
              (fun x => f x * star (weight x)) f
              (fun h x => V.eval k (fun j => correlationInput (h.val : ℤ) (x.val : ℤ) j.1) *
                W.family.evalCyclic N i h x) H,
            ∃ Q : Finset (ZMod N × ZMod N × ZMod N), Q.Nonempty ∧
              Real.exp (-((p + C) ^ C)) * (Fintype.card (ZMod N) : ℝ) ^ 3 ≤ (Q.card : ℝ) ∧
              ∀ t ∈ Q, t.2.1 ∈ H ∧ t.2.1 - t.1 ∈ H ∧ t.2.2 ∈ H ∧ t.2.2 - t.1 ∈ H ∧
                Real.exp (-((p + C) ^ C)) ≤
                  additiveQuadrupleCorrelation U.extension t.1 t.2.1 t.2.2 := by
  obtain ⟨a, _, hweighted⟩ := exists_weighted_multilinear_correlation_with_equivalence s
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (13 * (X + Polynomial.C a) ^ a + 2)
  refine ⟨C, hC, ?_⟩
  intro r N _ p f W hf
  classical
  have hp : 0 ≤ p := (Nat.cast_nonneg W.mixed.dim).trans W.mixed.complexity.1.1
  let q := (p + a) ^ a
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hQbudget : 13 * q + 2 ≤ (p + C) ^ C := by
    simpa [X, q, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by linarith only [hq, hQbudget]
  obtain ⟨V, hdim, hsymm, E, k, i, weight, H, hweight, hsub, hH, hdense, hcorr⟩ := hweighted W hf
  let f₀ (x : ZMod N) := f x * star (weight x)
  let m (h x : ZMod N) := V.eval k (fun j => correlationInput (h.val : ℤ) (x.val : ℤ) j.1) *
    W.family.evalCyclic N i h x
  have hf₀ (x : ZMod N) : ‖f₀ x‖ ≤ 1 := by
    simp only [f₀, norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf x)).trans (hweight x)
  have hm (h x : ZMod N) : ‖m h x‖ ≤ 1 := by
    simp only [m, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (V.norm_eval k _)).trans
      (W.family.norm_eval i h (x.val : ℤ))
  have hc (h : H) : Nonempty (NativeVectorCorrelation (s - 1) N q (nativeCrossResidual f₀ f m h.val)) := by
    obtain ⟨R⟩ := hcorr h.val h.property
    refine ⟨{ R with correlation := ?_ }⟩
    simpa only [nativeCrossResidual, f₀, m, multiplicativeDerivative, star_mul,
      mul_assoc, mul_left_comm, mul_comm] using R.correlation
  let U : NativeCrossWitnesses (s - 1) N q f₀ f m H := fun h => Classical.choice (hc h)
  obtain ⟨Q, hQ, hsize, hquad⟩ := U.exists_quadruples_budget hH hf₀ hf hm hdense
  refine ⟨V.mono hqC, hdim, hsymm, E.mono hqC, k, i, weight, H, hweight, hsub, hH, ?_, U.mono hqC,
    Q, hQ, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hqC))
      (Nat.cast_nonneg _)).trans hdense
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hQbudget))
      (by positivity)).trans hsize
  · intro t ht
    obtain ⟨h₁, h₂, h₃, h₄, hcor⟩ := hquad t ht
    refine ⟨h₁, h₂, h₃, h₄, ?_⟩
    change Real.exp (-((p + C) ^ C)) ≤ additiveQuadrupleCorrelation U.extension t.1 t.2.1 t.2.2
    exact (Real.exp_le_exp.mpr (neg_le_neg hQbudget)).trans hcor

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

attribute [local instance] NativeVectorCorrelation.lie NativeVectorCorrelation.algebra
  NativeVectorCorrelation.topology NativeVectorCorrelation.topologicalAdd
  NativeVectorCorrelation.continuousSMul NativeVectorCorrelation.hausdorff

theorem exists_multilinear_quadruples (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {r N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
      (W : NativeCorrelationStructure s r N p f), (∀ x, ‖f x‖ ≤ 1) →
      ∃ V : NativeMultidegreeNilcharacter
          (fun _ : ReplicatedIndex (mixedCorrelationDegree s) => 1) ((p + C) ^ C),
        V.dim ≤ 2 ^ (s + 1) * W.mixed.dim ∧
        (∀ (e : ReplicatedPermutation (mixedCorrelationDegree s)) k x,
          V.eval k (fun j => x ((replicatedPermutation (mixedCorrelationDegree s) e).symm j)) =
            V.eval k x) ∧
        ∃ (k : Fin V.outputDim) (i : Fin W.family.outputDim) (weight : ZMod N → ℂ)
          (H : Finset (ZMod N)), (∀ x, ‖weight x‖ ≤ 1) ∧ H ⊆ W.shifts ∧ H.Nonempty ∧
          Real.exp (-((p + C) ^ C)) * Fintype.card (ZMod N) ≤ (H.card : ℝ) ∧
          ∃ U : NativeCrossWitnesses (s - 1) N ((p + C) ^ C)
              (fun x => f x * star (weight x)) f
              (fun h x => V.eval k (fun j => correlationInput (h.val : ℤ) (x.val : ℤ) j.1) *
                W.family.evalCyclic N i h x) H,
            ∃ Q : Finset (ZMod N × ZMod N × ZMod N), Q.Nonempty ∧
              Real.exp (-((p + C) ^ C)) * (Fintype.card (ZMod N) : ℝ) ^ 3 ≤ (Q.card : ℝ) ∧
              ∀ t ∈ Q, t.2.1 ∈ H ∧ t.2.1 - t.1 ∈ H ∧ t.2.2 ∈ H ∧ t.2.2 - t.1 ∈ H ∧
                Real.exp (-((p + C) ^ C)) ≤
                  additiveQuadrupleCorrelation U.extension t.1 t.2.1 t.2.2 := by
  obtain ⟨a, _, hweighted⟩ := exists_weighted_multilinear_correlation s
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (13 * (X + Polynomial.C a) ^ a + 2)
  refine ⟨C, hC, ?_⟩
  intro r N _ p f W hf
  classical
  have hp : 0 ≤ p := (Nat.cast_nonneg W.mixed.dim).trans W.mixed.complexity.1.1
  let q := (p + a) ^ a
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hQbudget : 13 * q + 2 ≤ (p + C) ^ C := by
    simpa [X, q, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by linarith only [hq, hQbudget]
  obtain ⟨V, hdim, hsymm, k, i, weight, H, hweight, hsub, hH, hdense, hcorr⟩ := hweighted W hf
  let f₀ (x : ZMod N) := f x * star (weight x)
  let m (h x : ZMod N) := V.eval k (fun j => correlationInput (h.val : ℤ) (x.val : ℤ) j.1) *
    W.family.evalCyclic N i h x
  have hf₀ (x : ZMod N) : ‖f₀ x‖ ≤ 1 := by
    simp only [f₀, norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf x)).trans (hweight x)
  have hm (h x : ZMod N) : ‖m h x‖ ≤ 1 := by
    simp only [m, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (V.norm_eval k _)).trans
      (W.family.norm_eval i h (x.val : ℤ))
  have hc (h : H) : Nonempty (NativeVectorCorrelation (s - 1) N q (nativeCrossResidual f₀ f m h.val)) := by
    obtain ⟨R⟩ := hcorr h.val h.property
    refine ⟨{ R with correlation := ?_ }⟩
    simpa only [nativeCrossResidual, f₀, m, multiplicativeDerivative, star_mul,
      mul_assoc, mul_left_comm, mul_comm] using R.correlation
  let U : NativeCrossWitnesses (s - 1) N q f₀ f m H := fun h => Classical.choice (hc h)
  obtain ⟨Q, hQ, hsize, hquad⟩ := U.exists_quadruples_budget hH hf₀ hf hm hdense
  refine ⟨V.mono hqC, hdim, hsymm, k, i, weight, H, hweight, hsub, hH, ?_, U.mono hqC,
    Q, hQ, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hqC))
      (Nat.cast_nonneg _)).trans hdense
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hQbudget))
      (by positivity)).trans hsize
  · intro t ht
    obtain ⟨h₁, h₂, h₃, h₄, hcor⟩ := hquad t ht
    refine ⟨h₁, h₂, h₃, h₄, ?_⟩
    change Real.exp (-((p + C) ^ C)) ≤ additiveQuadrupleCorrelation U.extension t.1 t.2.1 t.2.2
    exact (Real.exp_le_exp.mpr (neg_le_neg hQbudget)).trans hcor

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.IntervalSplitBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem mixedErrorPairBudget_mono {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    mixedErrorPairBudget p ≤ mixedErrorPairBudget q := by
  unfold mixedErrorPairBudget productNiltestBudget productObservableLipBudget
  gcongr

theorem mixedErrorBudget_mono {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    mixedErrorBudget p ≤ mixedErrorBudget q := by
  exact mixedErrorPairBudget_mono (hp.trans (le_mixedErrorPairBudget hp))
    (mixedErrorPairBudget_mono hp hpq)

def intervalErrorBaseBudget (p : ℝ) : ℝ := mixedErrorBudget (p + 2) + p + 2

def intervalErrorBudget (p : ℝ) : ℝ := mixedErrorPairBudget (intervalErrorBaseBudget p)

theorem intervalErrorBaseBudget_bounds {p : ℝ} (hp : 0 ≤ p) :
    2 ≤ intervalErrorBaseBudget p ∧ p ≤ intervalErrorBaseBudget p ∧
      mixedErrorBudget (p + 2) ≤ intervalErrorBaseBudget p := by
  have hp2 : 0 ≤ p + 2 := by linarith
  have hpair := hp2.trans (le_mixedErrorPairBudget hp2)
  have hglobal : 0 ≤ mixedErrorBudget (p + 2) := hpair.trans (le_mixedErrorPairBudget hpair)
  unfold intervalErrorBaseBudget
  constructor
  · linarith only [hp, hglobal]
  constructor <;> linarith only [hp, hglobal]

theorem exists_interval_error_budget :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → intervalErrorBudget p ≤ (p + C) ^ C := by
  obtain ⟨a, _, ha⟩ := exists_mixed_error_budget
  let X : Polynomial ℕ := Polynomial.X
  let Y := (X + 2 + Polynomial.C a) ^ a + X + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((Y + Polynomial.C a) ^ a)
  refine ⟨C, hC, fun p hp => ?_⟩
  have hbase := intervalErrorBaseBudget_bounds hp
  have hbase0 : 0 ≤ intervalErrorBaseBudget p := le_trans (by norm_num) hbase.1
  have hbound : intervalErrorBaseBudget p ≤ (p + 2 + a) ^ a + p + 2 := by
    unfold intervalErrorBaseBudget
    gcongr
    exact (ha (p + 2) (by linarith)).2
  have hpoly : ((p + 2 + a) ^ a + p + 2 + a) ^ a ≤ (p + C) ^ C := by
    simpa [X, Y, Polynomial.eval₂_pow] using hbudget p hp
  have hmono : (intervalErrorBaseBudget p + a) ^ a ≤
      ((p + 2 + a) ^ a + p + 2 + a) ^ a := by gcongr
  exact (ha _ hbase0).1.trans (hmono.trans hpoly)

end Erdos3

end

section

namespace Erdos3

def intervalSplitInput (K : ℝ) : ℝ := 2 * K + 2 * intervalErrorBudget K + 2

def intervalSplitTermBudget (c : ℕ) (K : ℝ) : ℝ := (intervalSplitInput K + c) ^ c

def intervalSplitLocalBudget (c : ℕ) (K : ℝ) : ℝ :=
  mixedErrorPairBudget (intervalErrorBudget K + intervalSplitTermBudget c K + 2)

theorem intervalErrorBudget_nonneg {K : ℝ} (hK : 0 ≤ K) : 0 ≤ intervalErrorBudget K := by
  have hb : 0 ≤ intervalErrorBaseBudget K := le_trans (by norm_num) (intervalErrorBaseBudget_bounds hK).1
  exact hb.trans (le_mixedErrorPairBudget hb)

theorem intervalSplitInput_bounds {K : ℝ} (hK : 0 ≤ K) :
    2 ≤ intervalSplitInput K ∧ K ≤ intervalSplitInput K ∧
      2 * K ≤ intervalSplitInput K ∧ 2 * intervalErrorBudget K ≤ intervalSplitInput K := by
  have hL := intervalErrorBudget_nonneg hK
  unfold intervalSplitInput
  constructor
  · linarith only [hK, hL]
  constructor
  · linarith only [hK, hL]
  constructor <;> linarith only [hK, hL]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.BiasedSynchronizedSquareFamily
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {α σ ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (w : σ → ℕ) (hw : ∀ i, 0 < w i)

include hw in
theorem exists_common_real_reduced_fast_relative
    (e : Basis ι ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))
    (S : Finset α) (hS : S.Nonempty)
    (K : α → LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))
    (g : α → F.squareFiltration.quotientTop.RealPolynomialSymbolGroup w)
    (hg : ∀ a ∈ S, (g a).coord ∈ realificationLieSubalgebra (K a))
    (x : F.quotientTop.RealPolynomialSymbolGroup w)
    (hdiag : ∀ a ∈ S, F.reducedSquareRealSymbolHom w (g a) = x)
    (m : ℕ) {p : ℝ} (hp : 0 ≤ p) (hm : (m : ℝ) ≤ p) (hd : (Fintype.card ι : ℝ) ≤ p)
    (hK : ∀ a ∈ S, ∃ v : Fin m → F.squareFiltration.quotientTop.PolynomialSymbol w,
      Submodule.span ℚ (Set.range v) = (K a).toSubmodule ∧
        ∀ i j, rationalLogHeight (e.repr (v i) j) ≤ p) :
    ∃ a₀ ∈ S, ∃ T : Finset α, T ⊆ S ∧ a₀ ∈ T ∧ (∀ a ∈ T, K a = K a₀) ∧
      (∀ a ∈ T, (F.reducedSquareRealRelativePart w (g a)).coord -
        (F.reducedSquareRealRelativePart w (g a₀)).coord ∈
          (F.reducedSquareFastRelativeSubmodule w (K a₀)).baseChange ℝ) ∧
      Real.exp (-((p + 2) ^ 5)) * S.card ≤ (T.card : ℝ) := by
  have hcommonExists := exists_common_fast_subalgebra e S hS K m hp hm hd hK
  obtain ⟨a₀, ha₀, T, hTS, haT, hcommon, hlarge⟩ := hcommonExists
  refine ⟨a₀, ha₀, T, hTS, haT, hcommon, ?_, hlarge⟩
  intro a ha
  have hga : (g a).coord ∈ realificationLieSubalgebra (K a₀) := by
    rw [← hcommon a ha]
    exact hg a (hTS ha)
  exact F.reducedSquareRealRelative_same_diagonal_mod_kernel w hw (K a₀)
    hga (hg a₀ ha₀) ((hdiag a (hTS ha)).trans (hdiag a₀ ha₀).symm)

include hw in
theorem synchronized_real_reduced_fast_relative
    (W : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))
    (E P R c d Z : F.squareFiltration.quotientTop.RealPolynomialSymbolGroup w)
    (A D : F.quotientTop.RealPolynomialSymbolGroup w)
    (hP : P.coord ∈ realificationLieSubalgebra W)
    (hc : c.coord ∈ realificationLieSubalgebra W)
    (hd : d.coord ∈ realificationLieSubalgebra W)
    (hZ : Z.coord ∈ realificationLieSubalgebra W)
    (hcq : F.reducedSquareRealSymbolHom w c = A⁻¹ * F.reducedSquareRealSymbolHom w E)
    (hdq : F.reducedSquareRealSymbolHom w d = F.reducedSquareRealSymbolHom w R * D⁻¹)
    (hZq : F.reducedSquareRealSymbolHom w Z =
      A⁻¹ * F.reducedSquareRealSymbolHom w (E * P * R) * D⁻¹) :
    (F.reducedSquareRealRelativePart w (c * P * d)).coord -
      (F.reducedSquareRealRelativePart w Z).coord ∈
        (F.reducedSquareFastRelativeSubmodule w W).baseChange ℝ := by
  have hreset := synchronize_splitting_projection (F.reducedSquareRealSymbolHom w)
    (NilpotentLieBCHGroup.realificationSubgroup
      (hnil := F.squareFiltration.quotientTop.polynomialSymbol_lowerCentralSeries_eq_bot w) W)
    E P R c d A D hP hc hd hcq hdq
  exact F.reducedSquareRealRelative_same_diagonal_mod_kernel w hw W hreset.2.1 hZ
    (hreset.2.2.2.2.trans hZq.symm)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped TensorProduct

def ReducedSquareRelativeCongruent {σ L : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s : ℕ} (F : NilpotentLieFiltration L (s + 1)) (w : σ → ℕ)
    (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))
    (P Q : F.squareFiltration.quotientTop.RealPolynomialSymbolGroup w) : Prop :=
  (F.reducedSquareRealRelativePart w P).coord - (F.reducedSquareRealRelativePart w Q).coord ∈
    (F.reducedSquareFastRelativeSubmodule w U).baseChange ℝ

theorem symbolFastIn_reducedSquareRealSymbolHom {σ L : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s : ℕ} (F : NilpotentLieFiltration L (s + 1)) (w : σ → ℕ)
    (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))
    (g : F.squareFiltration.quotientTop.RealPolynomialSymbolGroup w)
    (hg : F.squareFiltration.quotientTop.SymbolFastIn w U g) :
    F.quotientTop.SymbolFastIn w (U.map (F.reducedSquareSndSymbolMap w))
      (F.reducedSquareRealSymbolHom w g) := F.reducedSquareRealSymbolHom_fast w U g hg

def SynchronizedReducedSquareFamilySpec (s C : ℕ) : Prop :=
  ∀ {σ ι κ L : Type*} [Fintype σ] [Fintype ι] [Fintype κ] [LieRing L] [LieAlgebra ℚ L]
    (F : NilpotentLieFiltration L (s + 1)) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (w : σ → ℕ) (_hw : ∀ i, 0 < w i)
    (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))
    (v : κ → F.squareFiltration.quotientTop.PolynomialSymbol w)
    (_hv : Submodule.span ℚ (Set.range v) = U.toSubmodule)
    (_hU : BasisBlockInvariant (F.reducedSquareSymbolBasis b ω hF w) (fun z => z.val.1) U.toSubmodule)
    (H l : ℕ) (p : ℝ) (_hH : 1 ≤ H) (_hl : 0 < l) (_hp : 0 ≤ p)
    (_hι : (Fintype.card ι : ℝ) ≤ p) (_hσ : (Fintype.card σ : ℝ) ≤ p)
    (_hκ : (Fintype.card κ : ℝ) ≤ p) (_hHp : (H : ℝ) ≤ Real.exp p) (_hlp : (l : ℝ) ≤ Real.exp p)
    (_hc : ∀ i j k, RationalHeightLE (b.repr ⁅b i, b j⁆ k) H)
    (_hh : ∀ i j, RationalHeightLE ((F.reducedSquareSymbolBasis b ω hF w).repr (v i) j) H),
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
      ∀ {α : Type*} (T : σ → ℝ) (_hT : ∀ i, Real.exp ((p + C) ^ C) ≤ T i)
        (S : Finset α) (a₀ : α) (_ha₀ : a₀ ∈ S)
        (E P R : α → F.squareFiltration.quotientTop.RealPolynomialSymbolGroup w)
        (_hP : ∀ a ∈ S, F.squareFiltration.quotientTop.SymbolFastIn w U (P a))
        (_hE : ∀ a ∈ S, F.squareFiltration.quotientTop.SymbolSlowBound (F.reducedSquareBasis b ω hF)
          (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers b ω hF) w T (Real.exp p) (E a))
        (_hR : ∀ a ∈ S, F.squareFiltration.quotientTop.SymbolRationalGrid (F.reducedSquareBasis b ω hF)
          (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers b ω hF) w l (R a))
        (_hprojection : ∀ a ∈ S, F.reducedSquareRealSymbolHom w (E a * P a * R a) =
          F.reducedSquareRealSymbolHom w (E a₀ * P a₀ * R a₀)),
        ∃ E' P' R' : α → F.squareFiltration.quotientTop.RealPolynomialSymbolGroup w,
          (∀ a ∈ S, E' a * P' a * R' a = E a * P a * R a ∧
            F.squareFiltration.quotientTop.SymbolFastIn w U (P' a) ∧
            F.reducedSquareRealSymbolHom w (E' a) = F.reducedSquareRealSymbolHom w (E a₀) ∧
            F.reducedSquareRealSymbolHom w (R' a) = F.reducedSquareRealSymbolHom w (R a₀) ∧
            F.reducedSquareRealSymbolHom w (P' a) = F.reducedSquareRealSymbolHom w (P a₀) ∧
            F.squareFiltration.quotientTop.SymbolSlowBound (F.reducedSquareBasis b ω hF)
              (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers b ω hF)
              w T (Real.exp ((p + C) ^ C)) (E' a) ∧
            F.squareFiltration.quotientTop.SymbolRationalGrid (F.reducedSquareBasis b ω hF)
              (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers b ω hF) w m (R' a)) ∧
          ∀ a ∈ S, F.ReducedSquareRelativeCongruent w U (P' a) (P' a₀)

theorem exists_synchronized_reduced_square_family (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ SynchronizedReducedSquareFamilySpec s C := by
  obtain ⟨C, hC, hreset⟩ := exists_compatible_reduced_fast_reset s 1
  refine ⟨C, hC, ?_⟩
  intro σ ι κ L _ _ _ _ _ F b ω hF w hw U v hv hU H l p hH hl hp hι hσ hκ hHp hlp hc hh
  obtain ⟨sectionMap, m, hm, hmp, hlm, hsync⟩ :=
    hreset F b ω hF w hw U v hv hU H l p hH hl hp hι hσ hκ hHp hlp hc hh
  refine ⟨m, hm, hmp, hlm, ?_⟩
  intro α T hT S a₀ ha₀ E P R hP hE hR hprojection
  let π := F.reducedSquareRealSymbolHom w
  let A := π (E a₀)
  let B := π (P a₀)
  let D := π (R a₀)
  let c := fun a => F.reducedSquareRealLinearLift w sectionMap (A⁻¹ * π (E a))
  let d := fun a => F.reducedSquareRealLinearLift w sectionMap (π (R a) * D⁻¹)
  let E' := fun a => E a * (c a)⁻¹
  let P' := fun a => c a * P a * d a
  let R' := fun a => (d a)⁻¹ * R a
  have hTpos : ∀ i, 0 < T i := fun i => (Real.exp_pos _).trans_le (hT i)
  have hEin : ∀ a ∈ S, F.squareFiltration.quotientTop.SymbolSlowBound (F.reducedSquareBasis b ω hF)
      (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers b ω hF) w T
      (Real.exp ((p + 2) ^ 1)) (E a) := by
    intro a ha
    exact F.squareFiltration.quotientTop.symbolSlowBound_mono (F.reducedSquareBasis b ω hF)
      (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers b ω hF) w T hTpos
      (Real.exp_le_exp.mpr (by norm_num)) (E a) (hE a ha)
  have hA := F.reducedSquareRealSymbolHom_slow b ω hF w T (Real.exp ((p + 2) ^ 1)) (E a₀) (hEin a₀ ha₀)
  have hD := F.reducedSquareRealSymbolHom_grid b ω hF w l (R a₀) (hR a₀ ha₀)
  have hB := F.reducedSquareRealSymbolHom_fast w U (P a₀) (hP a₀ ha₀)
  have hresult : ∀ a ∈ S, E' a * P' a * R' a = E a * P a * R a ∧
      F.squareFiltration.quotientTop.SymbolFastIn w U (P' a) ∧
      π (E' a) = A ∧ π (R' a) = D ∧ π (P' a) = B ∧
      F.squareFiltration.quotientTop.SymbolSlowBound (F.reducedSquareBasis b ω hF)
        (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers b ω hF)
        w T (Real.exp ((p + C) ^ C)) (E' a) ∧
      F.squareFiltration.quotientTop.SymbolRationalGrid (F.reducedSquareBasis b ω hF)
        (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers b ω hF) w m (R' a) := by
    intro a ha
    have heq : A * B * D = π (E a * P a * R a) := by
      simpa only [A, B, D, π, map_mul] using (hprojection a ha).symm
    exact hsync T hT (E a) (P a) (R a) A B D (hP a ha) hB heq
      (hEin a ha) (hR a ha) hA hD
  refine ⟨E', P', R', hresult, ?_⟩
  intro a ha
  exact F.reducedSquareRealRelative_same_diagonal_mod_kernel w hw U
    (hresult a ha).2.1 (hresult a₀ ha₀).2.1
    ((hresult a ha).2.2.2.2.1.trans (hresult a₀ ha₀).2.2.2.2.1.symm)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped TensorProduct

def PointwiseSynchronizedSquareFamilySpec (s C : ℕ) : Prop :=
  ∀ {σ ι κ L : Type*} [Fintype σ] [Fintype ι] [Fintype κ] [LieRing L] [LieAlgebra ℚ L]
    (F : NilpotentLieFiltration L (s + 1)) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (w : σ → ℕ) (_hw : ∀ i, 0 < w i)
    (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)
    (v : κ → F.squareFiltration.quotientTop.AssociatedGraded)
    (_hv : Submodule.span ℚ (Set.range v) = W.toSubmodule)
    (_hW : BasisGradedSubmodule
      (F.squareFiltration.quotientTop.associatedGradedBasis (F.reducedSquareBasis b ω hF)
        (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers b ω hF))
      (fun i => squareBasisWeight ω i.val) W.toSubmodule)
    (H l : ℕ) (p : ℝ) (_hH : 1 ≤ H) (_hl : 0 < l) (_hp : 0 ≤ p)
    (_hι : 2 * (Fintype.card ι : ℝ) ≤ p) (_hσ : (Fintype.card σ : ℝ) ≤ p)
    (_hκ : (Fintype.card κ : ℝ) ≤ p) (_hHp : (H : ℝ) ≤ Real.exp p) (_hlp : (l : ℝ) ≤ Real.exp p)
    (_hc : ∀ i j k, RationalHeightLE (b.repr ⁅b i, b j⁆ k) H)
    (_hh : ∀ i j, RationalHeightLE
      ((F.squareFiltration.quotientTop.associatedGradedBasis (F.reducedSquareBasis b ω hF)
        (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers b ω hF)).repr (v i) j) H),
    let U := F.squareFiltration.quotientTop.symbolPointwiseSubalgebra (F.reducedSquareBasis b ω hF)
      (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers b ω hF) w W
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
      ∀ {α : Type*} (T : σ → ℝ) (_hT : ∀ i, Real.exp ((p + C) ^ C) ≤ T i)
        (S : Finset α) (a₀ : α) (_ha₀ : a₀ ∈ S)
        (E P R : α → F.squareFiltration.quotientTop.RealPolynomialSymbolGroup w)
        (_hP : ∀ a ∈ S, F.squareFiltration.quotientTop.SymbolFastIn w U (P a))
        (_hE : ∀ a ∈ S, F.squareFiltration.quotientTop.SymbolSlowBound (F.reducedSquareBasis b ω hF)
          (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers b ω hF) w T (Real.exp p) (E a))
        (_hR : ∀ a ∈ S, F.squareFiltration.quotientTop.SymbolRationalGrid (F.reducedSquareBasis b ω hF)
          (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers b ω hF) w l (R a))
        (_hprojection : ∀ a ∈ S, F.reducedSquareRealSymbolHom w (E a * P a * R a) =
          F.reducedSquareRealSymbolHom w (E a₀ * P a₀ * R a₀)),
        ∃ E' P' R' : α → F.squareFiltration.quotientTop.RealPolynomialSymbolGroup w,
          (∀ a ∈ S, E' a * P' a * R' a = E a * P a * R a ∧
            F.squareFiltration.quotientTop.SymbolFastIn w U (P' a) ∧
            F.reducedSquareRealSymbolHom w (E' a) = F.reducedSquareRealSymbolHom w (E a₀) ∧
            F.reducedSquareRealSymbolHom w (R' a) = F.reducedSquareRealSymbolHom w (R a₀) ∧
            F.reducedSquareRealSymbolHom w (P' a) = F.reducedSquareRealSymbolHom w (P a₀) ∧
            F.squareFiltration.quotientTop.SymbolSlowBound (F.reducedSquareBasis b ω hF)
              (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers b ω hF)
              w T (Real.exp ((p + C) ^ C)) (E' a) ∧
            F.squareFiltration.quotientTop.SymbolRationalGrid (F.reducedSquareBasis b ω hF)
              (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers b ω hF) w m (R' a)) ∧
          ∀ a ∈ S, F.ReducedSquareRelativeCongruent w U (P' a) (P' a₀)

theorem exists_pointwise_synchronized_square_family (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ PointwiseSynchronizedSquareFamilySpec s C := by
  obtain ⟨a, _, hfamily⟩ := exists_synchronized_reduced_square_family s
  let Q : Polynomial ℕ := (Polynomial.X + Polynomial.C (s + 3)) ^ (s + 3)
  let B : Polynomial ℕ := (Q + Polynomial.C a) ^ a
  obtain ⟨C, hC, hfinal⟩ := exists_natPolynomial_eval_budget B
  refine ⟨C, hC, ?_⟩
  intro σ ι κ L _ _ _ _ _ F b ω hF w hw W v hv hW H l p hH hl hp hι hσ hκ hHp hlp hc hh
  let bq := F.reducedSquareBasis b ω hF
  let ωq := fun i : ReducedSquareBasisIndex s ω => squareBasisWeight ω i.val
  let hq := F.reducedSquareBasis_layers b ω hF
  let U := F.squareFiltration.quotientTop.symbolPointwiseSubalgebra bq ωq hq w W
  let v' := F.squareFiltration.quotientTop.pointwiseSymbolSpanningFamily bq ωq hq w v
  let : Fintype (ReducedSquareSymbolIndex s w ω) :=
    symbolBasisIndexFintype w ωq s hw
      (F.squareFiltration.quotientTop.adaptedBasis_weight_le_step bq ωq hq)
  let q : ℝ := (p + (s + 3)) ^ (s + 3)
  have hqpos : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := symbol_spanning_parameter_ge s hp
  have hιp : (Fintype.card ι : ℝ) ≤ p := by
    have hi := Nat.cast_nonneg (α := ℝ) (Fintype.card ι)
    linarith
  have hdim : (Fintype.card (ReducedSquareBasisIndex s ω) : ℝ) ≤ p := by
    have hnat : Fintype.card (ReducedSquareBasisIndex s ω) ≤ 2 * Fintype.card ι :=
      (Fintype.card_subtype_le _).trans (card_squareBasis_index_le ω)
    have hreal : (Fintype.card (ReducedSquareBasisIndex s ω) : ℝ) ≤ 2 * (Fintype.card ι : ℝ) := by
      exact_mod_cast hnat
    exact hreal.trans hι
  have hcount : (Fintype.card (ReducedSquareSymbolIndex s w ω × κ) : ℝ) ≤ q := by
    have hnat : Fintype.card (ReducedSquareSymbolIndex s w ω × κ) ≤
        Fintype.card (ReducedSquareBasisIndex s ω) * (s + 1) * (Fintype.card σ + 1) ^ s *
          Fintype.card κ := by
      rw [Fintype.card_prod]
      exact Nat.mul_le_mul_right _ (symbolBasisIndex_card_le w ωq s hw
        (F.squareFiltration.quotientTop.adaptedBasis_weight_le_step bq ωq hq))
    exact (Nat.cast_le.mpr hnat).trans (symbol_spanning_count_bound s _ _ _ hp hdim hσ hκ)
  have hbound : (q + a) ^ a ≤ (p + C) ^ C := by
    simpa [B, Q, q, Polynomial.eval₂_pow] using hfinal p hp
  obtain ⟨m, hm, hmp, hlm, hsync⟩ := hfamily F b ω hF w hw U v'
    (F.squareFiltration.quotientTop.pointwiseSymbolSpanningFamily_span bq ωq hq w W hW v hv)
    (F.squareFiltration.quotientTop.symbolPointwiseSubalgebra_blockInvariant bq ωq hq w W)
    H l q hH hl hqpos (hιp.trans hpq) (hσ.trans hpq) hcount
    (hHp.trans (Real.exp_le_exp.mpr hpq)) (hlp.trans (Real.exp_le_exp.mpr hpq)) hc
    (F.squareFiltration.quotientTop.pointwiseSymbolSpanningFamily_height bq ωq hq w v hH hh)
  refine ⟨m, hm, hmp.trans (Real.exp_le_exp.mpr hbound), hlm, ?_⟩
  intro α T hT S a₀ ha₀ E P R hP hE hR hprojection
  have hTpos : ∀ i, 0 < T i := fun i => (Real.exp_pos _).trans_le (hT i)
  have hEin : ∀ x ∈ S, F.squareFiltration.quotientTop.SymbolSlowBound bq ωq hq w T
      (Real.exp q) (E x) := fun x hx =>
    F.squareFiltration.quotientTop.symbolSlowBound_mono bq ωq hq w T hTpos
      (Real.exp_le_exp.mpr hpq) (E x) (hE x hx)
  have hchosen := hsync T
    (fun i => (Real.exp_le_exp.mpr hbound).trans (hT i)) S a₀ ha₀ E P R
  obtain ⟨E', P', R', hgood, hrelative⟩ := hchosen hP hEin hR hprojection
  refine ⟨E', P', R', ?_, hrelative⟩
  intro x hx
  obtain ⟨heq, hfast, hleft, hright, hmiddle, hslow, hrat⟩ := hgood x hx
  exact ⟨heq, hfast, hleft, hright, hmiddle,
    F.squareFiltration.quotientTop.symbolSlowBound_mono bq ωq hq w T hTpos
      (Real.exp_le_exp.mpr hbound) (E' x) hslow, hrat⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieFiltration NilpotentLieBCHGroup VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L (s + 1) d) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (N : ℕ) (hN : 0 < N)
  (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates
    (D.filtration.squareFinBasis b ω (hF 2)) (D.filtration.squareLattice D.lattice))
  (hout : bchSubgroupCoordinates (D.filtration.squareFinBasis b ω (hF 2))
    (D.filtration.squareLattice D.lattice) ⊆ denominatorGrid N)

local notation "Q" => D.filtration.squareFiltration.topQuotientModel
  (D.filtration.squareFinBasis b ω (hF 2)) (squareFinWeight ω)
  (D.filtration.squareFinBasis_layers b ω hF) (D.filtration.squareLattice D.lattice) N hN hin hout
local notation "hQ" => D.filtration.squareFiltration.topQuotientModel_basis_layers
  (D.filtration.squareFinBasis b ω (hF 2)) (squareFinWeight ω)
  (D.filtration.squareFinBasis_layers b ω hF) (D.filtration.squareLattice D.lattice) N hN hin hout
local notation "bq" => D.filtration.reducedSquareBasis b ω hF
local notation "ωq" => (fun i : ReducedSquareBasisIndex s ω => squareBasisWeight ω (Subtype.val i))
local notation "hq" => D.filtration.reducedSquareBasis_layers b ω hF

theorem HasFixedNativeSquareFactors.canonical_factors {hs : 1 ≤ s}
    {g : D.filtration.RealAdaptedPolynomialGroup (fun _ : σ => 1)} {η : L →ₗ[ℚ] ℚ}
    {T : σ → ℝ} {h : σ → ℤ} {p : ℝ} {l : ℕ}
    {W : LieSubalgebra ℚ D.filtration.squareFiltration.quotientTop.AssociatedGraded}
    (hdata : D.HasFixedNativeSquareFactors (D.filtration.squareFinBasis b ω (hF 2))
      (squareFinWeight ω) (D.filtration.squareFinBasis_layers b ω hF)
      N hN hin hout hs g η T h p l W) :
    ∃ ε γ : D.RealGroup, γ ∈ D.realLattice ∧
      (∀ i, |(D.basis.baseChange ℝ).repr ε.coord i| ≤ Real.exp p) ∧
      ∃ r : D.filtration.squareFiltration.RealAdaptedPolynomialGroup (fun _ : σ => 1),
        D.filtration.realAdaptedPolynomialMap (fun _ => 1)
            (D.filtration.realSquareFstPolynomialHom (fun _ => 1) r).coord =
          normalizedShiftLog (s + 1) (fun i => (h i : ℚ)) (-ε.coord) (-γ.coord)
            (D.filtration.realAdaptedPolynomialMap (fun _ => 1) g.coord) ∧
        D.filtration.realSquareSndPolynomialHom (fun _ => 1) r = g ∧
        D.filtration.realFirstCoefficientDirectionMap g.coord (fun i => (h i : ℝ)) -
            D.filtration.realFirstCoefficientConstant (fun _ => 1) ε.coord -
            D.filtration.realFirstCoefficientAdjoint (fun _ => 1) g
              (D.filtration.realFirstCoefficientConstant (fun _ => 1) γ.coord) =
          D.filtration.realReducedRelativeCoefficient (fun _ => 1) (fun _ => Nat.zero_lt_one)
            (D.filtration.squareFiltration.adaptedReducedRealSymbolHom (fun _ => 1) r) ∧
        D.filtration.squareFiltration.quotientTop.SymbolFactorizationIn bq ωq hq T
          (D.filtration.squareFiltration.adaptedReducedRealSymbolHom (fun _ => 1) r) p l W := by
  obtain ⟨ε, γ, hγ, hε, r, hf, hsecond, hderivative, ξ, _, _, _, hfixed⟩ := hdata
  refine ⟨ε, γ, hγ, hε, r, hf, hsecond, hderivative, ?_⟩
  exact (D.filtration.squareTopQuotientModel_factorization_iff b ω hF
    (D.filtration.squareLattice D.lattice) N hN hin hout T _ p l W).mp hfixed

theorem HasFixedNativeSquareFactors.fullFast_top_frequency {hs : 1 ≤ s}
    {g : D.filtration.RealAdaptedPolynomialGroup (fun _ : σ => 1)} {η : L →ₗ[ℚ] ℚ}
    {T : σ → ℝ} {h : σ → ℤ} {p : ℝ} {l : ℕ}
    {W : LieSubalgebra ℚ D.filtration.squareFiltration.quotientTop.AssociatedGraded}
    (hdata : D.HasFixedNativeSquareFactors (D.filtration.squareFinBasis b ω (hF 2))
      (squareFinWeight ω) (D.filtration.squareFinBasis_layers b ω hF)
      N hN hin hout hs g η T h p l W)
    (hW : BasisGradedSubmodule ((Q).filtration.associatedGradedBasis (Q).basis
        (quotientFinWeight (squareFinWeight ω) {i | s + 1 ≤ squareFinWeight ω i}) hQ)
        (quotientFinWeight (squareFinWeight ω) {i | s + 1 ≤ squareFinWeight ω i}) W.toSubmodule) :
    ∀ x ∈ D.filtration.fullFastGradedRelative b ω hF W,
      basisGradeProjection (D.filtration.associatedGradedBasis b ω hF) ω (s + 1) x = x →
        D.filtration.gradedFrequency b ω hF η x = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, ξ, _, hrestriction, hξ, _⟩ := hdata
  exact D.filtration.square_mode_fullFast_top_frequency b ω hF hs η ξ hrestriction W
    ((D.filtration.squareTopQuotientModel_graded_iff b ω hF
      (D.filtration.squareLattice D.lattice) N hN hin hout W.toSubmodule).mp hW)
    ((D.filtration.squareTopQuotientModel_top_annihilation_iff b ω hF
      (D.filtration.squareLattice D.lattice) N hN hin hout ξ W).mp hξ)

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieFiltration NilpotentLieBCHGroup VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L (s + 1) d) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

def SynchronizedNativeSquareData (T : σ → ℝ)
    (g : D.filtration.RealAdaptedPolynomialGroup (fun _ : σ => 1))
    (S : Finset (σ → ℤ)) (h₀ : σ → ℤ)
    (W : LieSubalgebra ℚ D.filtration.squareFiltration.quotientTop.AssociatedGraded)
    (p q : ℝ) (l m : ℕ) : Prop :=
  let U := D.filtration.fastPointwiseSquare b ω hF (fun _ : σ => 1) W
  ∃ (ε γ : (σ → ℤ) → D.RealGroup)
    (r : (σ → ℤ) → D.filtration.squareFiltration.RealAdaptedPolynomialGroup (fun _ : σ => 1))
    (E P R : (σ → ℤ) → D.filtration.squareFiltration.quotientTop.RealPolynomialSymbolGroup (fun _ : σ => 1))
    (A B D₀ : D.filtration.quotientTop.RealPolynomialSymbolGroup (fun _ : σ => 1)),
    A * B * D₀ = D.filtration.adaptedReducedRealSymbolHom (fun _ => 1) g ∧
    D.filtration.quotientTop.SymbolSlowBound (D.filtration.quotientTopBasis b ω hF)
      (fun i => ω i.val) (D.filtration.quotientTopBasis_layers b ω hF)
      (fun _ => 1) T (Real.exp p) A ∧
    D.filtration.quotientTop.SymbolRationalGrid (D.filtration.quotientTopBasis b ω hF)
      (fun i => ω i.val) (D.filtration.quotientTopBasis_layers b ω hF) (fun _ => 1) l D₀ ∧
    D.filtration.quotientTop.SymbolFastIn (fun _ => 1)
      (U.map (D.filtration.reducedSquareSndSymbolMap (fun _ => 1))) B ∧
    (∀ h ∈ S, γ h ∈ D.realLattice ∧
      (∀ i, |(D.basis.baseChange ℝ).repr (ε h).coord i| ≤ Real.exp p) ∧
      D.filtration.realAdaptedPolynomialMap (fun _ => 1)
          (D.filtration.realSquareFstPolynomialHom (fun _ => 1) (r h)).coord =
        normalizedShiftLog (s + 1) (fun i => (h i : ℚ)) (-(ε h).coord) (-(γ h).coord)
          (D.filtration.realAdaptedPolynomialMap (fun _ => 1) g.coord) ∧
      D.filtration.realSquareSndPolynomialHom (fun _ => 1) (r h) = g ∧
      D.filtration.realFirstCoefficientDirectionMap g.coord (fun i => (h i : ℝ)) -
          D.filtration.realFirstCoefficientConstant (fun _ => 1) (ε h).coord -
          D.filtration.realFirstCoefficientAdjoint (fun _ => 1) g
            (D.filtration.realFirstCoefficientConstant (fun _ => 1) (γ h).coord) =
        D.filtration.realReducedRelativeCoefficient (fun _ => 1) (fun _ => Nat.zero_lt_one)
          (D.filtration.squareFiltration.adaptedReducedRealSymbolHom (fun _ => 1) (r h)) ∧
      E h * P h * R h = D.filtration.squareFiltration.adaptedReducedRealSymbolHom (fun _ => 1) (r h) ∧
      D.filtration.squareFiltration.quotientTop.SymbolFastIn (fun _ => 1) U (P h) ∧
      D.filtration.reducedSquareRealSymbolHom (fun _ => 1) (E h) = A ∧
      D.filtration.reducedSquareRealSymbolHom (fun _ => 1) (R h) = D₀ ∧
      D.filtration.reducedSquareRealSymbolHom (fun _ => 1) (P h) = B ∧
      D.filtration.squareFiltration.quotientTop.SymbolSlowBound
        (D.filtration.reducedSquareBasis b ω hF) (fun i => squareBasisWeight ω i.val)
        (D.filtration.reducedSquareBasis_layers b ω hF) (fun _ => 1) T (Real.exp q) (E h) ∧
      D.filtration.squareFiltration.quotientTop.SymbolRationalGrid
        (D.filtration.reducedSquareBasis b ω hF) (fun i => squareBasisWeight ω i.val)
        (D.filtration.reducedSquareBasis_layers b ω hF) (fun _ => 1) m (R h)) ∧
    ∀ h ∈ S, D.filtration.ReducedSquareRelativeCongruent (fun _ => 1) U (P h) (P h₀)

omit [Fintype ι] in
theorem SynchronizedNativeSquareData.mono {T : σ → ℝ}
    {g : D.filtration.RealAdaptedPolynomialGroup (fun _ : σ => 1)}
    {S : Finset (σ → ℤ)} {h₀ : σ → ℤ}
    {W : LieSubalgebra ℚ D.filtration.squareFiltration.quotientTop.AssociatedGraded}
    {p q p' q' : ℝ} {l m : ℕ}
    (hdata : D.SynchronizedNativeSquareData b ω hF T g S h₀ W p q l m)
    (hp : p ≤ p') (hq : q ≤ q') (hT : ∀ i, 0 < T i) :
    D.SynchronizedNativeSquareData b ω hF T g S h₀ W p' q' l m := by
  obtain ⟨ε, γ, r, E, P, R, A, B, D₀, hprod, hA, hD, hB, hgood, hrelative⟩ := hdata
  refine ⟨ε, γ, r, E, P, R, A, B, D₀, hprod, ?_, hD, hB, ?_, hrelative⟩
  · exact D.filtration.quotientTop.symbolSlowBound_mono
      (D.filtration.quotientTopBasis b ω hF) (fun i => ω i.val)
      (D.filtration.quotientTopBasis_layers b ω hF) (fun _ => 1) T hT
      (Real.exp_le_exp.mpr hp) A hA
  · intro h hh
    obtain ⟨hγ, hε, hf, hs, hderivative, hfactor, hfast, hleft, hright, hmiddle, hslow, hrat⟩ := hgood h hh
    refine ⟨hγ, (fun i => (hε i).trans (Real.exp_le_exp.mpr hp)), hf, hs, hderivative,
      hfactor, hfast, hleft, hright, hmiddle, ?_, hrat⟩
    exact D.filtration.squareFiltration.quotientTop.symbolSlowBound_mono
      (D.filtration.reducedSquareBasis b ω hF) (fun i => squareBasisWeight ω i.val)
      (D.filtration.reducedSquareBasis_layers b ω hF) (fun _ => 1) T hT
      (Real.exp_le_exp.mpr hq) (E h) hslow

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3

open Module NilpotentLieFiltration NilpotentLieBCHGroup VectorPolynomial
open scoped TensorProduct

def SynchronizedNativeCommonCoefficientSpec (s C : ℕ) : Prop :=
  ∀ {σ ι L : Type*} [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
    {d : ℕ} (D : RationalFilteredNilmanifold L (s + 1) d)
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (H l m : ℕ) (p : ℝ) (_hH : 1 ≤ H) (_hl : 0 < l) (_hm : 0 < m) (_hp : 0 ≤ p)
    (_hι : (Fintype.card ι : ℝ) ≤ p) (_hσ : (Fintype.card σ : ℝ) ≤ p) (_hd : (d : ℝ) ≤ p)
    (_hHp : (H : ℝ) ≤ Real.exp p) (_hlp : (l : ℝ) ≤ Real.exp p) (_hmp : (m : ℝ) ≤ Real.exp p)
    (_hgrid : (D.grid : ℝ) ≤ Real.exp p)
    (_hc : ∀ i j k, RationalHeightLE (b.repr ⁅b i, b j⁆ k) H)
    (_hb : ∀ i j, RationalHeightLE (b.repr (D.basis j) i) H)
    (T : σ → ℝ) (_hT : ∀ i, 0 < T i)
    (g : D.filtration.RealAdaptedPolynomialGroup (fun _ : σ => 1))
    (S : Finset (σ → ℤ)) (h₀ : σ → ℤ) (_hh₀ : h₀ ∈ S)
    (W : LieSubalgebra ℚ D.filtration.squareFiltration.quotientTop.AssociatedGraded)
    (_hbox : ∀ h ∈ S, ∀ i, |(h i : ℝ)| ≤ T i)
    (_hdata : D.SynchronizedNativeSquareData b ω hF T g S h₀ W p p l m),
    let q := (p + 2) ^ 3 + 3 * p + 1
    let U := D.filtration.fastPointwiseSquare b ω hF (fun _ : σ => 1) W
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ Real.exp ((q + C) ^ C) ∧ l ∣ n ∧ m ∣ n ∧
      ∃ (A B R : D.filtration.RealAdaptedPolynomialGroup (fun _ : σ => 1))
        (small rational : (σ → ℤ) → D.filtration.RealFirstCoefficientModule (fun _ : σ => 1))
        (Z : D.filtration.RealFirstCoefficientModule (fun _ : σ => 1)),
        A * B * R = g ∧ B ∈ D.filtration.realFastDiagonalSubgroup (fun _ => 1) U ∧
        D.filtration.RealAdaptedCoefficientBound b ω hF (fun _ => 1) T (Real.exp p) A.coord ∧
        D.filtration.RealAdaptedCoefficientGrid b ω hF (fun _ => 1) l R.coord ∧
        coefficients (D.filtration.realAdaptedPolynomialMap (fun _ => 1) A.coord) 0 = 0 ∧
        coefficients (D.filtration.realAdaptedPolynomialMap (fun _ => 1) R.coord) 0 = 0 ∧
        coefficients (D.filtration.realAdaptedPolynomialMap (fun _ => 1) B.coord) 0 =
          coefficients (D.filtration.realAdaptedPolynomialMap (fun _ => 1) g.coord) 0 ∧
        ∀ h ∈ S,
          (D.filtration.realFirstCoefficientDirectionMap B.coord (fun i => (h i : ℝ)) -
            (small h + D.filtration.realFirstCoefficientAdjoint (fun _ => 1) B (rational h) + Z) ∈
              D.filtration.realFirstCoefficientFastSubmodule (fun _ => 1) (fun _ => Nat.zero_lt_one)
                (D.filtration.reducedSquareFastRelativeSubmodule (fun _ => 1) U)) ∧
          D.filtration.FirstCoefficientSlowBound b ω hF (fun _ => 1) T
            (Real.exp ((q + C) ^ C)) (small h) ∧
          D.filtration.FirstCoefficientGrid b ω hF (fun _ => 1) n (rational h)

theorem exists_synchronized_native_common_coefficients (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ SynchronizedNativeCommonCoefficientSpec s C := by
  obtain ⟨C, hC, hfamily⟩ := exists_normalized_common_family s
  refine ⟨C, hC, ?_⟩
  intro σ ι L _ _ _ _ d D b ω hF H l m p hH hl hm hp hι hσ hd hHp hlp hmp hgrid hc hb
    T hT g S h₀ hh₀ W hbox hdata
  let U := D.filtration.fastPointwiseSquare b ω hF (fun _ : σ => 1) W
  let δ := matrixDenominator (fun i j => b.repr (D.basis j) i)
  let k := δ * D.grid * l * m
  let q := (p + 2) ^ 3 + 3 * p + 1
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := by
    have h3 : 0 ≤ (p + 2) ^ 3 := by positivity
    dsimp [q]
    linarith
  have h2q : (p + 2) ^ 2 ≤ q := by
    have h23 : (p + 2) ^ 2 ≤ (p + 2) ^ 3 := pow_le_pow_right₀ (by linarith) (by decide)
    dsimp [q]
    linarith
  have hd' : (Fintype.card (Fin d) : ℝ) ≤ p := by simpa only [Fintype.card_fin] using hd
  have hδ : 0 < δ := matrixDenominator_pos _
  have hk : 0 < k := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hδ D.grid_pos) hl) hm
  have hδp : (δ : ℝ) ≤ Real.exp ((p + 2) ^ 3) :=
    real_basis_transfer_denominator D.basis b hp hd' hι hHp hb
  have hkq : (k : ℝ) ≤ Real.exp q := by
    dsimp only [k]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    calc
      _ ≤ Real.exp ((p + 2) ^ 3) * Real.exp p * Real.exp p * Real.exp p :=
        mul_le_mul (mul_le_mul (mul_le_mul hδp hgrid (Nat.cast_nonneg _) (Real.exp_nonneg _))
          hlp (Nat.cast_nonneg _) (by positivity)) hmp (Nat.cast_nonneg _) (by positivity)
      _ = Real.exp ((p + 2) ^ 3 + 3 * p) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp q := Real.exp_le_exp.mpr (by dsimp [q]; linarith)
  have hlk : l ∣ k := dvd_mul_of_dvd_left (dvd_mul_left l (δ * D.grid)) m
  have hmk : m ∣ k := dvd_mul_left m (δ * D.grid * l)
  have hδk : δ * D.grid ∣ k :=
    (dvd_mul_right (δ * D.grid) l).trans (dvd_mul_right (δ * D.grid * l) m)
  obtain ⟨ε, γ, r, E, P, R, A₀, B₀, R₀, hproduct, hA₀, hR₀, hB₀, hgood, _⟩ := hdata
  obtain ⟨A, B, D₀, hABD, hA, hB, hD, hAslow, hDgrid, hAzero, hDzero, hBzero⟩ :=
    D.filtration.exists_reduced_native_factorization b ω hF (fun _ : σ => 1)
      T hT (Real.exp_nonneg p) l g A₀ B₀ R₀ hproduct hA₀ hR₀
  have hBfast : B ∈ D.filtration.realFastDiagonalSubgroup (fun _ => 1) U := by
    change (D.filtration.adaptedReducedRealSymbolHom (fun _ => 1) B).coord ∈
      realificationLieSubalgebra (U.map (D.filtration.reducedSquareSndSymbolMap (fun _ => 1)))
    rw [hB]
    exact hB₀
  obtain ⟨n, hn, hnq, hkn, hcoeff⟩ := hfamily D.filtration b ω hF U H q hH hq
    (hι.trans hpq) (hσ.trans hpq) (hHp.trans (Real.exp_le_exp.mpr hpq)) hc k hk hkq
  have hE : ∀ h ∈ S, D.filtration.squareFiltration.quotientTop.SymbolSlowBound
      (D.filtration.reducedSquareBasis b ω hF) (fun i => squareBasisWeight ω i.val)
      (D.filtration.reducedSquareBasis_layers b ω hF) (fun _ => 1) T (Real.exp q) (E h) := by
    intro h hh
    exact D.filtration.squareFiltration.quotientTop.symbolSlowBound_mono
      (D.filtration.reducedSquareBasis b ω hF) (fun i => squareBasisWeight ω i.val)
      (D.filtration.reducedSquareBasis_layers b ω hF) (fun _ => 1) T hT
      (Real.exp_le_exp.mpr hpq) (E h) (hgood h hh).2.2.2.2.2.2.2.2.2.2.1
  have hR : ∀ h ∈ S, D.filtration.squareFiltration.quotientTop.SymbolRationalGrid
      (D.filtration.reducedSquareBasis b ω hF) (fun i => squareBasisWeight ω i.val)
      (D.filtration.reducedSquareBasis_layers b ω hF) (fun _ => 1) k (R h) := by
    intro h hh
    exact D.filtration.squareFiltration.quotientTop.symbolRationalGrid_mono
      (D.filtration.reducedSquareBasis b ω hF) (fun i => squareBasisWeight ω i.val)
      (D.filtration.reducedSquareBasis_layers b ω hF) (fun _ => 1) hm hmk (R h)
      (hgood h hh).2.2.2.2.2.2.2.2.2.2.2
  have hε : ∀ h ∈ S, ∀ i, |(b.baseChange ℝ).repr (ε h).coord i| ≤ Real.exp q := by
    intro h hh i
    exact (real_basis_coordinates_exp_bound D.basis b hp hd' hHp hb (ε h).coord
      (hgood h hh).2.1 i).trans (Real.exp_le_exp.mpr h2q)
  have hγ : ∀ h ∈ S, (fun i => (b.baseChange ℝ).repr (γ h).coord i) ∈ realDenominatorGrid k := by
    intro h hh
    have hdeclared := realification_subgroup_grid D.basis D.lattice D.grid D.outer_grid
      (γ h) (hgood h hh).1
    exact realDenominatorGrid_subset_of_dvd (Nat.mul_pos hδ D.grid_pos) hδk
      (real_basis_coordinates_grid D.basis b D.grid (γ h).coord hdeclared)
  obtain ⟨small, rational, hcommon⟩ := hcoeff T hT A B D₀
    (D.filtration.realAdaptedCoefficientBound_mono b ω hF (fun _ => 1) T hT
      (Real.exp_le_exp.mpr hpq) A.coord hAslow)
    (D.filtration.realAdaptedCoefficientGrid_mono b ω hF (fun _ => 1) hl hlk D₀.coord hDgrid)
    S r E P R (P h₀) (fun h => (ε h).coord) (fun h => (γ h).coord) hbox
    (by intro h hh; rw [hABD]; exact (hgood h hh).2.2.1)
    (by intro h hh; rw [hABD, (hgood h hh).2.2.2.1])
    (fun h hh => (hgood h hh).2.2.2.2.2.1.symm)
    (fun h hh => hA.trans (hgood h hh).2.2.2.2.2.2.2.1.symm)
    (fun h hh => hB.trans (hgood h hh).2.2.2.2.2.2.2.2.2.1.symm)
    (fun h hh => (hgood h hh).2.2.2.2.2.2.1)
    (hgood h₀ hh₀).2.2.2.2.2.2.1
    (fun h hh => (hgood h hh).2.2.2.2.2.2.2.2.2.1.trans
      (hgood h₀ hh₀).2.2.2.2.2.2.2.2.2.1.symm) hE hR hε hγ
  exact ⟨n, hn, hnq, hlk.trans hkn, hmk.trans hkn, A, B, D₀, small, rational,
    D.filtration.realReducedRelativeCoefficient (fun _ => 1) (fun _ => Nat.zero_lt_one) (P h₀),
    hABD, hBfast, hAslow, hDgrid, hAzero, hDzero, hBzero, hcommon⟩

end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieFiltration NilpotentLieBCHGroup VectorPolynomial
open scoped TensorProduct

def SynchronizedNativeSquareFamilySpec (s C : ℕ) : Prop :=
  ∀ {σ ι κ L : Type*} [Fintype σ] [Fintype ι] [Fintype κ] [LieRing L] [LieAlgebra ℚ L]
    {d : ℕ} (D : RationalFilteredNilmanifold L (s + 1) d)
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (N : ℕ) (hN : 0 < N)
    (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates
      (D.filtration.squareFinBasis b ω (hF 2)) (D.filtration.squareLattice D.lattice))
    (hout : bchSubgroupCoordinates (D.filtration.squareFinBasis b ω (hF 2))
      (D.filtration.squareLattice D.lattice) ⊆ denominatorGrid N)
    (W : LieSubalgebra ℚ D.filtration.squareFiltration.quotientTop.AssociatedGraded)
    (v : κ → D.filtration.squareFiltration.quotientTop.AssociatedGraded)
    (_hv : Submodule.span ℚ (Set.range v) = W.toSubmodule)
    (_hW : BasisGradedSubmodule
      (D.filtration.squareFiltration.quotientTop.associatedGradedBasis
        (D.filtration.reducedSquareBasis b ω hF)
        (fun i => squareBasisWeight ω i.val) (D.filtration.reducedSquareBasis_layers b ω hF))
      (fun i => squareBasisWeight ω i.val) W.toSubmodule)
    (H l : ℕ) (p : ℝ) (_hH : 1 ≤ H) (_hl : 0 < l) (_hp : 0 ≤ p)
    (_hι : 2 * (Fintype.card ι : ℝ) ≤ p) (_hσ : (Fintype.card σ : ℝ) ≤ p)
    (_hκ : (Fintype.card κ : ℝ) ≤ p) (_hHp : (H : ℝ) ≤ Real.exp p) (_hlp : (l : ℝ) ≤ Real.exp p)
    (_hc : ∀ i j k, RationalHeightLE (b.repr ⁅b i, b j⁆ k) H)
    (_hh : ∀ i j, RationalHeightLE
      ((D.filtration.squareFiltration.quotientTop.associatedGradedBasis
        (D.filtration.reducedSquareBasis b ω hF)
        (fun i => squareBasisWeight ω i.val) (D.filtration.reducedSquareBasis_layers b ω hF)).repr
          (v i) j) H),
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
      ∀ (T : σ → ℝ) (_hT : ∀ i, Real.exp ((p + C) ^ C) ≤ T i)
        (hs : 1 ≤ s) (g : D.filtration.RealAdaptedPolynomialGroup (fun _ : σ => 1))
        (η : L →ₗ[ℚ] ℚ) (S : Finset (σ → ℤ)) (h₀ : σ → ℤ) (_hh₀ : h₀ ∈ S)
        (_hdata : ∀ h ∈ S, D.HasFixedNativeSquareFactors
          (D.filtration.squareFinBasis b ω (hF 2)) (squareFinWeight ω)
          (D.filtration.squareFinBasis_layers b ω hF) N hN hin hout hs g η T h p l W),
        D.SynchronizedNativeSquareData b ω hF T g S h₀ W p ((p + C) ^ C) l m

theorem exists_synchronized_native_square_family (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ SynchronizedNativeSquareFamilySpec s C := by
  obtain ⟨C, hC, hfamily⟩ := exists_pointwise_synchronized_square_family s
  refine ⟨C, hC, ?_⟩
  intro σ ι κ L _ _ _ _ _ d D b ω hF N hN hin hout W v hv hW H l p hH hl hp hι hσ hκ hHp hlp hc hh
  obtain ⟨m, hm, hmp, hlm, hsync⟩ := hfamily D.filtration b ω hF (fun _ : σ => 1)
    (fun _ => Nat.zero_lt_one) W v hv hW H l p hH hl hp hι hσ hκ hHp hlp hc hh
  refine ⟨m, hm, hmp, hlm, ?_⟩
  intro T hT hs g η S h₀ hh₀ hdata
  have hcanonical := fun h hh =>
    RationalFilteredNilmanifold.HasFixedNativeSquareFactors.canonical_factors D b ω hF
      N hN hin hout (hdata h hh)
  choose! ε γ hγ hε r hf hsecond hderivative hfactor using hcanonical
  have hfastFactors := fun h hh => SymbolFactorizationIn.exists_fast_factors
    D.filtration.squareFiltration.quotientTop (D.filtration.reducedSquareBasis b ω hF)
    (fun i => squareBasisWeight ω i.val) (D.filtration.reducedSquareBasis_layers b ω hF) (hfactor h hh)
  choose! E P R hprod hE hR hP using hfastFactors
  let π := D.filtration.reducedSquareRealSymbolHom (fun _ : σ => 1)
  have hprojection : ∀ h ∈ S, π (E h * P h * R h) = D.filtration.adaptedReducedRealSymbolHom (fun _ => 1) g := by
    intro h hh
    rw [hprod h hh]
    change D.filtration.reducedSquareRealSymbolHom (fun _ => 1)
      (D.filtration.squareFiltration.adaptedReducedRealSymbolHom (fun _ => 1) (r h)) = _
    rw [D.filtration.adaptedReducedRealSymbolHom_square_projection, hsecond h hh]
  obtain ⟨E', P', R', hgood, hrelative⟩ := hsync T hT S h₀ hh₀ E P R hP hE hR
    (fun h hh => (hprojection h hh).trans (hprojection h₀ hh₀).symm)
  refine ⟨ε, γ, r, E', P', R', π (E h₀), π (P h₀), π (R h₀), ?_, ?_, ?_, ?_, ?_, hrelative⟩
  · rw [← map_mul, ← map_mul]
    exact hprojection h₀ hh₀
  · exact D.filtration.reducedSquareRealSymbolHom_slow b ω hF (fun _ => 1) T (Real.exp p) (E h₀) (hE h₀ hh₀)
  · exact D.filtration.reducedSquareRealSymbolHom_grid b ω hF (fun _ => 1) l (R h₀) (hR h₀ hh₀)
  · exact D.filtration.symbolFastIn_reducedSquareRealSymbolHom (fun _ => 1) _ (P h₀) (hP h₀ hh₀)
  · intro h hh
    obtain ⟨heq, hfast, hleft, hright, hmiddle, hslow, hrat⟩ := hgood h hh
    exact ⟨hγ h hh, hε h hh, hf h hh, hsecond h hh, hderivative h hh,
      heq.trans (hprod h hh), hfast, hleft, hright, hmiddle, hslow, hrat⟩

end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieFiltration NilpotentLieBCHGroup VectorPolynomial CircleFourier
open scoped TensorProduct BigOperators

universe uσ uL

def BiasedSynchronizedSquareFamilySpec (s C : ℕ) : Prop :=
  ∀ (_hs : 1 ≤ s) {σ : Type uσ} {L : Type uL}
    [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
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
    (p : ℝ) (_hp : 0 ≤ p) (T : D.Niltest (fun _ : σ => 1)) (_hT : T.ComplexityLE p),
    ∃ (e : Basis (Fin (finrank ℚ L)) ℚ L) (ω : Fin (finrank ℚ L) → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
      (N : ℕ) (hN : 0 < N)
      (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates
        (D.filtration.squareFinBasis e ω (hF 2)) (D.filtration.squareLattice D.lattice))
      (hout : bchSubgroupCoordinates (D.filtration.squareFinBasis e ω (hF 2))
        (D.filtration.squareLattice D.lattice) ⊆ denominatorGrid N),
      (∀ i j, rationalLogHeight (D.basis.repr (e i) j) ≤ p + 1) ∧
      (D.filtration.squareFiltration.topQuotientModel
        (D.filtration.squareFinBasis e ω (hF 2)) (squareFinWeight ω)
        (D.filtration.squareFinBasis_layers e ω hF)
        (D.filtration.squareLattice D.lattice) N hN hin hout).GeometryComplexityLE (squareGeometryBudget p) ∧
      ∀ (g : D.filtration.RealAdaptedPolynomialGroup (fun _ : σ => 1)),
        D.filtration.nativePolynomialOrbit (fun _ => 1) g = T.orbit →
      ∀ (η : L →ₗ[ℚ] ℚ),
        (∀ z ∈ D.filtration.realification.subgroup (s + 1), ∀ x,
          T.observable (z • x) = character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) *
            T.observable x) →
      ∀ (origin : σ → ℤ) (lengths : σ → ℕ), (∀ i, 0 < lengths i) →
        (Fintype.card σ : ℝ) ≤ p →
        (∀ i, Real.exp ((p + C) ^ C) ≤ (lengths i : ℝ)) →
        Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox origin lengths, T.eval x‖ →
        ∃ (S : Finset (σ → ℤ)) (h₀ : σ → ℤ) (l m : ℕ)
          (W : LieSubalgebra ℚ D.filtration.squareFiltration.quotientTop.AssociatedGraded)
          (u : Fin (Fintype.card {i // ¬ s + 1 ≤ squareFinWeight ω i}) →
            D.filtration.squareFiltration.quotientTop.AssociatedGraded),
          h₀ ∈ S ∧ Real.exp (-((p + C) ^ C)) * (∏ i, (lengths i : ℝ)) ≤ S.card ∧
          0 < l ∧ (l : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
          0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
          Submodule.span ℚ (Set.range u) = W.toSubmodule ∧
          BasisGradedSubmodule
            (D.filtration.squareFiltration.quotientTop.associatedGradedBasis
              (D.filtration.reducedSquareBasis e ω hF) (fun i => squareBasisWeight ω i.val)
              (D.filtration.reducedSquareBasis_layers e ω hF))
            (fun i => squareBasisWeight ω i.val) W.toSubmodule ∧
          (∀ i j, rationalLogHeight
            ((D.filtration.squareFiltration.quotientTop.associatedGradedBasis
              (D.filtration.reducedSquareBasis e ω hF) (fun i => squareBasisWeight ω i.val)
              (D.filtration.reducedSquareBasis_layers e ω hF)).repr (u i) j) ≤ (p + C) ^ C) ∧
          (∀ x ∈ D.filtration.fullFastGradedRelative e ω hF W,
            basisGradeProjection (D.filtration.associatedGradedBasis e ω hF) ω (s + 1) x = x →
              D.filtration.gradedFrequency e ω hF η x = 0) ∧
          (∀ h ∈ S, (∀ i, |(h i : ℝ)| ≤ lengths i) ∧
            ∀ i, Real.exp (-((p + C) ^ C)) * lengths i <
              (((lengths i : ℤ) - |h i|).toNat : ℝ)) ∧
          D.SynchronizedNativeSquareData e ω hF (fun i => (lengths i : ℝ)) g S h₀ W
            ((p + C) ^ C) ((p + C) ^ C) l m

theorem exists_biased_synchronized_square_family (s c : ℕ)
    (hI : TranslatedStepDropSpec.{uσ, uL} s c) :
    ∃ C : ℕ, 2 ≤ C ∧ BiasedSynchronizedSquareFamilySpec.{uσ, uL} s C := by
  obtain ⟨a, _, hfamily⟩ := exists_common_fixed_native_square_family s c hI
  obtain ⟨b, _, hsynchronize⟩ := exists_synchronized_native_square_family s
  let B : Polynomial ℕ := (Polynomial.X + Polynomial.C a) ^ a
  let G : Polynomial ℕ := ((Polynomial.X + 3) ^ 11 + 2 * Polynomial.X + 5) ^ 11
  let Q : Polynomial ℕ := B + (Polynomial.X + 4) ^ 11 + G + 2 * Polynomial.X + 2
  let P : Polynomial ℕ := B + (Q + 1) + (Q + 1 + Polynomial.C b) ^ b
  obtain ⟨C, hC, hfinal⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro hs σ L _ _ _ _ d _ _ _ _ D _ _ _ _ _ _ _ _ p hp T hT
  let k : ℝ := (p + a) ^ a
  let q : ℝ := k + (p + 4) ^ 11 + squareGeometryBudget p + 2 * p + 2
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hbracket : 0 ≤ (p + 4) ^ 11 := by positivity
  have hgeompos := squareGeometryBudget_nonneg hp
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hkq : k ≤ q := by dsimp [q]; linarith
  have hbracketq : (p + 4) ^ 11 ≤ q := by dsimp [q]; linarith
  have hgeomq : squareGeometryBudget p ≤ q := by dsimp [q]; linarith
  have h2pq : 2 * p ≤ q := by dsimp [q]; linarith
  have hpq : p ≤ q := by linarith
  have hq1 : 0 ≤ q + 1 := by linarith
  have hbq : 0 ≤ (q + 1 + b) ^ b := by positivity
  have hbound : k + (q + 1) + (q + 1 + b) ^ b ≤ (p + C) ^ C := by
    simpa [P, Q, B, G, k, q, squareGeometryBudget, Polynomial.eval₂_pow] using hfinal p hp
  have hkC : k ≤ (p + C) ^ C := by linarith
  have hqC : q + 1 ≤ (p + C) ^ C := by linarith
  have hbC : (q + 1 + b) ^ b ≤ (p + C) ^ C := by linarith
  obtain ⟨e, ω, hF, N, hN, hin, hout, he, hgeometry, hconstruct⟩ := hfamily hs D p hp T hT
  obtain ⟨hdim, _, hstructure⟩ := D.basis_geometry_of_forward_height e hp hT.1 he
  refine ⟨e, ω, hF, N, hN, hin, hout, he, hgeometry, ?_⟩
  intro g hgOrbit η hvert origin lengths hlengths hσ hlarge hbias
  have hTpos : ∀ i, 0 < (lengths i : ℝ) := fun i => by exact_mod_cast hlengths i
  obtain ⟨S, l, W, u, hS, hcount, hl, hlk, hu, hW, hheight, hgood⟩ :=
    hconstruct g hgOrbit η hvert origin lengths hlengths hσ
      (fun i => (Real.exp_le_exp.mpr hkC).trans (hlarge i)) hbias
  obtain ⟨h₀, hh₀⟩ := hS
  have hWcanonical := (D.filtration.squareTopQuotientModel_graded_iff e ω hF
    (D.filtration.squareLattice D.lattice) N hN hin hout W.toSubmodule).mp hW
  have hcanonicalHeight : BasisFamilyLogHeight
      (D.filtration.squareFiltration.quotientTop.associatedGradedBasis
        (D.filtration.reducedSquareBasis e ω hF) (fun i => squareBasisWeight ω i.val)
        (D.filtration.reducedSquareBasis_layers e ω hF)) u k :=
    D.filtration.squareTopQuotientModel_graded_logHeight e ω hF
      (D.filtration.squareLattice D.lattice) N hN hin hout u hheight
  let H := ⌈Real.exp q⌉₊
  have hH : 1 ≤ H := one_le_ceil_exp q
  have hHq : (H : ℝ) ≤ Real.exp (q + 1) := ceil_exp_le_exp_add_one hq
  have hdimq : 2 * (Fintype.card (Fin (finrank ℚ L)) : ℝ) ≤ q + 1 := by
    have := mul_le_mul_of_nonneg_left hdim (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hκq : (Fintype.card (Fin (Fintype.card {i // ¬ s + 1 ≤ squareFinWeight ω i})) : ℝ) ≤ q + 1 := by
    rw [Fintype.card_fin]
    exact hgeometry.1.trans (hgeomq.trans (by linarith))
  have hσq : (Fintype.card σ : ℝ) ≤ q + 1 := hσ.trans (hpq.trans (by linarith))
  have hlq : (l : ℝ) ≤ Real.exp (q + 1) :=
    hlk.trans (Real.exp_le_exp.mpr (hkq.trans (by linarith)))
  have hc : ∀ i j k, RationalHeightLE (e.repr ⁅e i, e j⁆ k) H :=
    fun i j k => rationalHeightLE_ceil_exp ((hstructure i j k).trans hbracketq)
  have hh : ∀ i j, RationalHeightLE
      ((D.filtration.squareFiltration.quotientTop.associatedGradedBasis
        (D.filtration.reducedSquareBasis e ω hF) (fun i => squareBasisWeight ω i.val)
        (D.filtration.reducedSquareBasis_layers e ω hF)).repr (u i) j) H :=
    fun i j => rationalHeightLE_ceil_exp ((hcanonicalHeight i j).trans hkq)
  obtain ⟨m, hm, hmb, hlm, hsync⟩ := hsynchronize D e ω hF N hN hin hout W u hu hWcanonical
    H l (q + 1) hH hl hq1 hdimq hσq hκq hHq hlq hc hh
  have hfixed : ∀ h ∈ S, D.HasFixedNativeSquareFactors
      (D.filtration.squareFinBasis e ω (hF 2)) (squareFinWeight ω)
      (D.filtration.squareFinBasis_layers e ω hF) N hN hin hout hs g η
      (fun i => (lengths i : ℝ)) h (q + 1) l W := by
    intro h hh
    exact RationalFilteredNilmanifold.HasFixedNativeSquareFactors.mono D
      (D.filtration.squareFinBasis e ω (hF 2)) (squareFinWeight ω)
      (D.filtration.squareFinBasis_layers e ω hF) N hN hin hout
      (hgood h hh).2.2 (hkq.trans (by linarith)) hTpos
  have hdata := hsync (fun i => (lengths i : ℝ))
    (fun i => (Real.exp_le_exp.mpr hbC).trans (hlarge i)) hs g η S h₀ hh₀ hfixed
  refine ⟨S, h₀, l, m, W, u, hh₀, ?_, hl, hlk.trans (Real.exp_le_exp.mpr hkC),
    hm, hmb.trans (Real.exp_le_exp.mpr hbC), hlm, hu, hWcanonical, ?_, ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hkC))
      (Finset.prod_nonneg (fun i _ => Nat.cast_nonneg (lengths i)))).trans hcount
  · exact fun i j => (hcanonicalHeight i j).trans hkC
  · exact RationalFilteredNilmanifold.HasFixedNativeSquareFactors.fullFast_top_frequency
      D e ω hF N hN hin hout (hgood h₀ hh₀).2.2 hW
  · intro h hh
    exact ⟨(hgood h hh).1, fun i =>
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hkC))
        (Nat.cast_nonneg (lengths i))).trans_lt ((hgood h hh).2.1 i)⟩
  · exact RationalFilteredNilmanifold.SynchronizedNativeSquareData.mono
      D e ω hF hdata hqC hbC hTpos

theorem exists_stepTwo_biased_synchronized_square_family :
    ∃ C : ℕ, 2 ≤ C ∧ BiasedSynchronizedSquareFamilySpec.{uσ, uL} 1 C :=
  exists_biased_synchronized_square_family 1 4 translatedStepDropSpec_one

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedMarkedDictionaryRecovery
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieBCHGroup

open scoped TensorProduct

theorem realificationMap_id_eq_changeStep {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s t : ℕ} (hs : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (ht : LieModule.lowerCentralSeries ℚ L L t = ⊥) :
    (realificationMap (hnil := hs) (hM := ht) (LieHom.id : L →ₗ⁅ℚ⁆ L) : _ → _) =
      (changeStep (realification_lowerCentralSeries_eq_bot hs)
        (realification_lowerCentralSeries_eq_bot ht) : _ → _) := by
  funext x
  apply ext
  exact realificationLieHom_id_apply x.coord

end Erdos3.NilpotentLieBCHGroup

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s t d : ℕ}
  (D : RationalFilteredNilmanifold L s d) (hst : s ≤ t)
  (Λ : Subgroup (D.raiseStep hst).filtration.Group) (N : ℕ) (hN : 0 < N)
  (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates D.basis Λ)
  (hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid N)

noncomputable def loweredCoverMap :
    (D.loweredCover hst Λ N hN hin hout).Space →
      ((D.raiseStep hst).withLattice Λ N hN hin hout).Space :=
  cosetMap (D.loweredCover hst Λ N hN hin hout).realLattice
    ((D.raiseStep hst).withLattice Λ N hN hin hout).realLattice
    (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := (D.raiseStep hst).filtration.lowerCentralSeries_eq_bot) (LieHom.id : L →ₗ⁅ℚ⁆ L))
    (realificationMap_subgroup (LieHom.id : L →ₗ⁅ℚ⁆ L) (D.lowerCoverLattice hst Λ) Λ
      (D.lowerCoverLattice_forward hst Λ))

theorem loweredCoverMap_mk (x : (D.loweredCover hst Λ N hN hin hout).RealGroup) :
    D.loweredCoverMap hst Λ N hN hin hout (QuotientGroup.mk x) =
      QuotientGroup.mk (changeStep D.filtration.realification.lowerCentralSeries_eq_bot
        (D.raiseStep hst).filtration.realification.lowerCentralSeries_eq_bot x) := by
  change QuotientGroup.mk (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
    (hM := (D.raiseStep hst).filtration.lowerCentralSeries_eq_bot) (LieHom.id : L →ₗ⁅ℚ⁆ L) x) = _
  rw [realificationMap_id_eq_changeStep]

theorem loweredCoverMap_surjective :
    Function.Surjective (D.loweredCoverMap hst Λ N hN hin hout) := by
  apply cosetMap_surjective
  rw [realificationMap_id_eq_changeStep]
  exact (changeStep _ _).surjective

section Metric

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem loweredCoverMap_lipschitz :
    letI := (D.loweredCover hst Λ N hN hin hout).metricSpace
    letI := ((D.raiseStep hst).withLattice Λ N hN hin hout).metricSpace
    LipschitzWith 1 (D.loweredCoverMap hst Λ N hN hin hout) := by
  let : FiniteDimensional ℝ (ℝ ⊗[ℚ] L) := (D.basis.baseChange ℝ).finiteDimensional_of_finite
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  let := rightMetricSpace (hnil := (D.raiseStep hst).filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  let := rightMetricSpace_isIsometricSMul (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  let := rightMetricSpace_isIsometricSMul
    (hnil := (D.raiseStep hst).filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
  have hLip : LipschitzWith 1
      (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := (D.raiseStep hst).filtration.lowerCentralSeries_eq_bot) (LieHom.id : L →ₗ⁅ℚ⁆ L)) := by
    rw [realificationMap_id_eq_changeStep]
    exact lipschitz_changeStep (D.basis.baseChange ℝ) _ _
  exact lipschitz_cosetMap (D.loweredCover hst Λ N hN hin hout).realLattice
    ((D.raiseStep hst).withLattice Λ N hN hin hout).realLattice
    (D.loweredCover hst Λ N hN hin hout).realLattice_closed_discrete.1
    ((D.raiseStep hst).withLattice Λ N hN hin hout).realLattice_closed_discrete.1
    _ _ hLip

end Metric

theorem loweredCoverMap_orbit {σ : Type*} {w : σ → ℕ}
    (g : D.filtration.realification.PolynomialOrbit w) (x : σ → ℤ) :
    D.loweredCoverMap hst Λ N hN hin hout
      (QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval w x g)) =
      QuotientGroup.mk ((D.raiseStep hst).filtration.realification.polynomialOrbitEval w x
        (D.raiseStepRealOrbit hst g)) := by
  rw [D.loweredCoverMap_mk]
  rfl

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct NNReal

variable {L Z : Type*} [LieRing L] [LieAlgebra ℚ L] {s t d : ℕ}
  (D : RationalFilteredNilmanifold L s d) (hst : s ≤ t)
  (Λ : Subgroup (D.raiseStep hst).filtration.Group) (N : ℕ) (hN : 0 < N)
  (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates D.basis Λ)
  (hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid N)
  (v : ((D.raiseStep hst).withLattice Λ N hN hin hout).Space × Z → ℂ)

noncomputable def loweredCoverPullback : (D.loweredCover hst Λ N hN hin hout).Space × Z → ℂ :=
  fun y => v (D.loweredCoverMap hst Λ N hN hin hout y.1, y.2)

theorem loweredCoverPullback_mk (x : D.RealGroup) (z : Z) :
    D.loweredCoverPullback hst Λ N hN hin hout v (QuotientGroup.mk x, z) =
      v (QuotientGroup.mk (changeStep D.filtration.realification.lowerCentralSeries_eq_bot
        (D.raiseStep hst).filtration.realification.lowerCentralSeries_eq_bot x), z) := by
  unfold loweredCoverPullback
  rw [D.loweredCoverMap_mk]

theorem loweredCoverPullback_orbit {σ : Type*} {w : σ → ℕ}
    (g : D.filtration.realification.PolynomialOrbit w) (x : σ → ℤ) (z : Z) :
    D.loweredCoverPullback hst Λ N hN hin hout v
      (QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval w x g), z) =
      v (QuotientGroup.mk ((D.raiseStep hst).filtration.realification.polynomialOrbitEval w x
        (D.raiseStepRealOrbit hst g)), z) := by
  unfold loweredCoverPullback
  rw [D.loweredCoverMap_orbit]

theorem loweredCoverPullback_bounds
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] [PseudoMetricSpace Z]
    {K : ℝ≥0}
    (hv : letI := ((D.raiseStep hst).withLattice Λ N hN hin hout).metricSpace; LipschitzWith K v)
    (hpositive : ∀ y, (v y).im = 0 ∧ 0 ≤ (v y).re ∧ (v y).re ≤ 1) :
    letI := (D.loweredCover hst Λ N hN hin hout).metricSpace
    LipschitzWith K (D.loweredCoverPullback hst Λ N hN hin hout v) ∧
      ∀ y, (D.loweredCoverPullback hst Λ N hN hin hout v y).im = 0 ∧
        0 ≤ (D.loweredCoverPullback hst Λ N hN hin hout v y).re ∧
        (D.loweredCoverPullback hst Λ N hN hin hout v y).re ≤ 1 := by
  let := (D.loweredCover hst Λ N hN hin hout).metricSpace
  let := ((D.raiseStep hst).withLattice Λ N hN hin hout).metricSpace
  have hm := ((D.loweredCoverMap_lipschitz hst Λ N hN hin hout).comp
    (LipschitzWith.prod_fst (β := Z))).prodMk
      (LipschitzWith.prod_snd (α := (D.loweredCover hst Λ N hN hin hout).Space))
  have hpair : LipschitzWith 1 (fun y : (D.loweredCover hst Λ N hN hin hout).Space × Z =>
      (D.loweredCoverMap hst Λ N hN hin hout y.1, y.2)) := by
    simpa only [mul_one, max_self, Function.comp_def] using hm
  refine ⟨?_, fun y => hpositive _⟩
  unfold loweredCoverPullback
  simpa only [mul_one, Function.comp_def] using hv.comp hpair

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct NNReal

theorem exists_split_reconstruction_cover :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
      {L : Option ι → Type*} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
      [TopologicalSpace (ℝ ⊗[ℚ] (∀ i, L i))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L i))]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, L i))] [T2Space (ℝ ⊗[ℚ] (∀ i, L i))]
      [TopologicalSpace (ℝ ⊗[ℚ] (∀ i, L (some i)))]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L (some i)))]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, L (some i)))]
      [T2Space (ℝ ⊗[ℚ] (∀ i, L (some i)))]
      {s : ℕ} {d : Option ι → ℕ}
      (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))
      (Λ : Subgroup (pi D).filtration.Group) (m : ℕ) (hm : 0 < m)
      (hΛin : scaledIntegerGrid m ⊆ bchSubgroupCoordinates (pi D).basis Λ)
      (hΛout : bchSubgroupCoordinates (pi D).basis Λ ⊆ denominatorGrid m)
      {p : ℝ}, 0 ≤ p → (Fintype.card (Option ι) : ℝ) ≤ p →
      (∀ i, (D i).GeometryComplexityLE p) → (m : ℝ) ≤ Real.exp p →
      ∃ (Δ : ∀ i, Subgroup (D i).filtration.Group) (N : Option ι → ℕ)
        (hN : ∀ i, 0 < N i)
        (hin : ∀ i, scaledIntegerGrid (N i) ⊆ bchSubgroupCoordinates (D i).basis (Δ i))
        (hout : ∀ i, bchSubgroupCoordinates (D i).basis (Δ i) ⊆ denominatorGrid (N i)),
        let E := fun i => (D i).withLattice (Δ i) (N i) (hN i) (hin i) (hout i)
        ∃ _hsub : (pi E).lattice ≤ Λ,
          (∀ i, Δ i ≤ (D i).lattice ∧ ((Δ i).subgroupOf (D i).lattice).Characteristic ∧
            ((Δ i).subgroupOf (D i).lattice).Normal ∧ ((Δ i).subgroupOf (D i).lattice).FiniteIndex ∧
            ((Δ i).relIndex (D i).lattice : ℝ) ≤ Real.exp ((p + C) ^ C)) ∧
          (∀ i, (E i).GeometryComplexityLE ((p + C) ^ C)) ∧
          (pi E).GeometryComplexityLE ((p + C) ^ C) ∧
          (pi (fun i => E (some i))).GeometryComplexityLE ((p + C) ^ C) ∧
          let V := (pi D).withLattice Λ m hm hΛin hΛout
          ∀ (u : V.Space → ℂ) (ℓ : ℝ≥0), (ℓ : ℝ) ≤ Real.exp p →
            (letI := V.metricSpace; LipschitzWith ℓ u) →
            (∀ x, (u x).im = 0 ∧ 0 ≤ (u x).re ∧ (u x).re ≤ 1) →
            ∃ (v : (E none).Space × (pi (fun i => E (some i))).Space → ℂ) (K : ℝ≥0),
              (K : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
              (letI := (E none).metricSpace
               letI := (pi (fun i => E (some i))).metricSpace
               LipschitzWith K v) ∧
              (∀ x, (v x).im = 0 ∧ 0 ≤ (v x).re ∧ (v x).re ≤ 1) ∧
              ∀ x : (pi E).RealGroup,
                v (optionProductSpaceEquiv E (QuotientGroup.mk x)) = u (QuotientGroup.mk x) := by
  obtain ⟨A, _, hcover⟩ := exists_native_factorwise_covers
  obtain ⟨B, _, hmetric⟩ := exists_optionProductMetric_budget
  let X : Polynomial ℕ := Polynomial.X
  let T := X + (X + Polynomial.C A) ^ A
  let P := T + (T + 2) ^ 2 + X + (X + Polynomial.C B) ^ B
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro ι _ _ L _ _ _ _ _ _ _ _ _ _ _ _ _ _ s d D Λ m hm hΛin hΛout p hp hι hD hmp
  obtain ⟨Δ, N, hN, hin, hout, hindex, hE, hprod, hsub⟩ :=
    hcover D Λ m hm hΛin hp hι hD hmp
  let E := fun i => (D i).withLattice (Δ i) (N i) (hN i) (hin i) (hout i)
  let V := (pi D).withLattice Λ m hm hΛin hΛout
  let t := p + (p + A) ^ A
  have hAt : (p + A) ^ A ≤ t := le_add_of_nonneg_left hp
  have hpt : p ≤ t := le_add_of_nonneg_right (pow_nonneg (by positivity) _)
  have hsum : t + (t + 2) ^ 2 + p + (p + B) ^ B ≤ (p + C) ^ C := by
    simpa [P, T, X, t, Polynomial.eval₂_pow] using hbudget p hp
  have htc : t ≤ (p + C) ^ C := by
    nlinarith [sq_nonneg (t + 2), pow_nonneg (show 0 ≤ p + B by positivity) B]
  have hrestc : (t + 2) ^ 2 ≤ (p + C) ^ C := by
    nlinarith [pow_nonneg (show 0 ≤ p + B by positivity) B]
  have hlipc : p + (p + B) ^ B ≤ (p + C) ^ C := by
    nlinarith [sq_nonneg (t + 2)]
  have hι' : (Fintype.card ι : ℝ) ≤ t := by
    simp only [Fintype.card_option, Nat.cast_add, Nat.cast_one] at hι
    linarith
  have hrest := pi_geometry (fun i => E (some i)) (hp.trans hpt) hι'
    (fun i => (hE (some i)).mono _ hAt)
  refine ⟨Δ, N, hN, hin, hout, hsub, ?_, fun i => (hE i).mono _ (hAt.trans htc),
    hprod.mono _ (hAt.trans htc), hrest.mono _ hrestc, ?_⟩
  · intro i
    obtain ⟨hle, hc, hn, hf, hi⟩ := hindex i
    exact ⟨hle, hc, hn, hf, hi.trans (Real.exp_le_exp.mpr (hAt.trans htc))⟩
  · dsimp only
    intro u ℓ hℓ hu hpositive
    let M := (1 + productMetricBound (fun i => d (some i))) * productMetricBound d
    have hM : (M : ℝ) ≤ Real.exp ((p + B) ^ B) := hmetric d hp hι (fun i => (hD i).1)
    have hK : ((ℓ * M : ℝ≥0) : ℝ) ≤ Real.exp ((p + C) ^ C) := by
      calc
        _ ≤ Real.exp p * Real.exp ((p + B) ^ B) := by push_cast; gcongr
        _ = Real.exp (p + (p + B) ^ B) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.mpr hlipc
    obtain ⟨hLip, hunit, heval⟩ := splitCoverProjection_pullback E V hsub rfl u hu hpositive
    exact ⟨u ∘ splitCoverProjection E V hsub, ℓ * M, hK, hLip, hunit, heval⟩

end Erdos3.RationalFilteredNilmanifold

end

section

universe u v

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct NNReal

attribute [local instance_reducible] optionLieSpace

theorem exists_lowered_split_reconstruction_cover :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι : Type v} [Fintype ι] [DecidableEq ι]
      {L₀ : Type u} {L : ι → Type u}
      [LieRing L₀] [LieAlgebra ℚ L₀] [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
      [TopologicalSpace (ℝ ⊗[ℚ] L₀)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L₀)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L₀)] [T2Space (ℝ ⊗[ℚ] L₀)]
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
      [TopologicalSpace (ℝ ⊗[ℚ] (∀ i, optionLieSpace L₀ L i))]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, optionLieSpace L₀ L i))]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, optionLieSpace L₀ L i))]
      [T2Space (ℝ ⊗[ℚ] (∀ i, optionLieSpace L₀ L i))]
      [TopologicalSpace (ℝ ⊗[ℚ] (∀ i, L i))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L i))]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, L i))] [T2Space (ℝ ⊗[ℚ] (∀ i, L i))]
      {s t d₀ : ℕ} {d : ι → ℕ} (Q : RationalFilteredNilmanifold L₀ s d₀) (hst : s ≤ t)
      (D : ∀ i, RationalFilteredNilmanifold (L i) t (d i)),
      let F := optionFactors (Q.raiseStep hst) D
      ∀ (Λ : Subgroup (pi F).filtration.Group) (m : ℕ) (hm : 0 < m)
        (hΛin : scaledIntegerGrid m ⊆ bchSubgroupCoordinates (pi F).basis Λ)
        (hΛout : bchSubgroupCoordinates (pi F).basis Λ ⊆ denominatorGrid m) {p : ℝ},
        0 ≤ p → (Fintype.card ι : ℝ) ≤ p → Q.GeometryComplexityLE p →
        (∀ i, (D i).GeometryComplexityLE p) → (m : ℝ) ≤ Real.exp p →
        ∃ (Δ : ∀ i, Subgroup (F i).filtration.Group) (N : Option ι → ℕ)
          (hN : ∀ i, 0 < N i)
          (hin : ∀ i, scaledIntegerGrid (N i) ⊆ bchSubgroupCoordinates (F i).basis (Δ i))
          (hout : ∀ i, bchSubgroupCoordinates (F i).basis (Δ i) ⊆ denominatorGrid (N i)),
          let E := fun i => (F i).withLattice (Δ i) (N i) (hN i) (hin i) (hout i)
          let Q' := Q.loweredCover hst (Δ none) (N none) (hN none) (hin none) (hout none)
          ∃ _hsub : (pi E).lattice ≤ Λ,
            (∀ i, Δ i ≤ (F i).lattice ∧ ((Δ i).subgroupOf (F i).lattice).Characteristic ∧
              ((Δ i).subgroupOf (F i).lattice).Normal ∧ ((Δ i).subgroupOf (F i).lattice).FiniteIndex ∧
              ((Δ i).relIndex (F i).lattice : ℝ) ≤ Real.exp ((p + C) ^ C)) ∧
            Q'.filtration = Q.filtration ∧ Q'.lattice ≤ Q.lattice ∧
            Q'.GeometryComplexityLE ((p + C) ^ C) ∧
            (∀ i, (E i).GeometryComplexityLE ((p + C) ^ C)) ∧
            (pi (fun i => E (some i))).GeometryComplexityLE ((p + C) ^ C) ∧
            let V := (pi F).withLattice Λ m hm hΛin hΛout
            ∀ (u : V.Space → ℂ) (ℓ : ℝ≥0), (ℓ : ℝ) ≤ Real.exp p →
              (letI := V.metricSpace; LipschitzWith ℓ u) →
              (∀ x, (u x).im = 0 ∧ 0 ≤ (u x).re ∧ (u x).re ≤ 1) →
              ∃ (v : Q'.Space × (pi (fun i => E (some i))).Space → ℂ) (K : ℝ≥0),
                (K : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
                (letI := Q'.metricSpace
                 letI := (pi (fun i => E (some i))).metricSpace
                 LipschitzWith K v) ∧
                (∀ x, (v x).im = 0 ∧ 0 ≤ (v x).re ∧ (v x).re ≤ 1) ∧
                ∀ x : (pi E).RealGroup,
                  v (QuotientGroup.mk (changeStep (E none).filtration.realification.lowerCentralSeries_eq_bot
                      Q.filtration.realification.lowerCentralSeries_eq_bot (productProjectionHom E none x)),
                    (optionProductSpaceEquiv E (QuotientGroup.mk x)).2) = u (QuotientGroup.mk x) := by
  obtain ⟨A, _, hsplit⟩ := exists_split_reconstruction_cover
  let X : Polynomial ℕ := Polynomial.X
  let P := X + (X + 1 + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro ι _ _ L₀ L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    s t d₀ d Q hst D F Λ m hm hΛin hΛout p hp hι hQ hD hmp
  let : ∀ i, TopologicalSpace (ℝ ⊗[ℚ] optionLieSpace L₀ L i) := fun i =>
    match i with
    | none => inferInstance
    | some i => inferInstance
  let : ∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] optionLieSpace L₀ L i) := by
    intro i
    cases i <;> infer_instance
  let : ∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] optionLieSpace L₀ L i) := by
    intro i
    cases i <;> infer_instance
  let : ∀ i, T2Space (ℝ ⊗[ℚ] optionLieSpace L₀ L i) := by
    intro i
    cases i <;> infer_instance
  have hpp : p ≤ p + 1 := by linarith
  have hF : ∀ i, (F i).GeometryComplexityLE (p + 1) := by
    intro i
    cases i with
    | none => exact (Q.raiseStep_geometry hst hQ).mono _ hpp
    | some i => exact (hD i).mono _ hpp
  obtain ⟨Δ, N, hN, hin, hout, hsub, hindex, hE, _, hrest, hrec⟩ :=
    hsplit F Λ m hm hΛin hΛout (by linarith : 0 ≤ p + 1)
      (by simp only [Fintype.card_option, Nat.cast_add, Nat.cast_one]; linarith)
      hF (hmp.trans (Real.exp_le_exp.mpr hpp))
  let E := fun i => (F i).withLattice (Δ i) (N i) (hN i) (hin i) (hout i)
  let Q' := Q.loweredCover hst (Δ none) (N none) (hN none) (hin none) (hout none)
  have hsum : p + (p + 1 + A) ^ A ≤ (p + C) ^ C := by
    simpa [P, X, Polynomial.eval₂_pow] using hbudget p hp
  have hpC : p ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (pow_nonneg (by positivity) A)).trans hsum
  have hcost : (p + 1 + A) ^ A ≤ (p + C) ^ C := (le_add_of_nonneg_left hp).trans hsum
  have hlow : Q'.GeometryComplexityLE ((p + C) ^ C) :=
    Q.loweredCover_geometry hst (Δ none) (N none) (hN none) (hin none) (hout none) hQ hpC
      ((hE none).2.1.trans (Real.exp_le_exp.mpr hcost))
  refine ⟨Δ, N, hN, hin, hout, hsub, ?_, rfl,
    Q.lowerCoverLattice_le hst (Δ none) (hindex none).1, hlow,
    fun i => (hE i).mono _ hcost, hrest.mono _ hcost, ?_⟩
  · intro i
    obtain ⟨hle, hc, hn, hf, hi⟩ := hindex i
    exact ⟨hle, hc, hn, hf, hi.trans (Real.exp_le_exp.mpr hcost)⟩
  · dsimp only
    intro u ℓ hℓ hu hpositive
    obtain ⟨v, K, hK, hv, hunit, heval⟩ := hrec u ℓ
      (hℓ.trans (Real.exp_le_exp.mpr hpp)) hu hpositive
    let := (pi (fun i => E (some i))).metricSpace
    obtain ⟨hLip, hpos⟩ := Q.loweredCoverPullback_bounds hst (Δ none) (N none)
      (hN none) (hin none) (hout none) v hv hunit
    refine ⟨Q.loweredCoverPullback hst (Δ none) (N none) (hN none) (hin none) (hout none) v,
      K, hK.trans (Real.exp_le_exp.mpr hcost), hLip, hpos, ?_⟩
    intro x
    have h := Q.loweredCoverPullback_mk hst (Δ none) (N none) (hN none) (hin none) (hout none) v
      (changeStep (E none).filtration.realification.lowerCentralSeries_eq_bot
        Q.filtration.realification.lowerCentralSeries_eq_bot (productProjectionHom E none x))
      (optionProductSpaceEquiv E (QuotientGroup.mk x)).2
    apply h.trans
    change v ((optionProductSpaceEquiv E (QuotientGroup.mk x)).1,
      (optionProductSpaceEquiv E (QuotientGroup.mk x)).2) = u (QuotientGroup.mk x)
    simpa only [Prod.mk.eta] using heval x

end Erdos3.RationalFilteredNilmanifold

end

section

universe u

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

attribute [local instance_reducible] optionLieSpace

theorem exists_uniform_frozen_split_reconstruction (t k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {H M L₀ ι : Type u} [Fintype ι] [DecidableEq ι]
      {L : ι → Type u}
      [LieRing H] [LieAlgebra ℚ H] [LieRing M] [LieAlgebra ℚ M]
      [LieRing L₀] [LieAlgebra ℚ L₀] [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
      [TopologicalSpace (ℝ ⊗[ℚ] H)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] H)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] H)] [T2Space (ℝ ⊗[ℚ] H)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
      [TopologicalSpace (ℝ ⊗[ℚ] L₀)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L₀)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L₀)] [T2Space (ℝ ⊗[ℚ] L₀)]
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
      {s e f d₀ : ℕ} {d : ι → ℕ}
      (E : RationalFilteredNilmanifold H t e) (D : RationalFilteredNilmanifold M t f)
      (Q : RationalFilteredNilmanifold L₀ s d₀) (_hst : s ≤ t)
      (F : ∀ i, RationalFilteredNilmanifold (L i) t (d i))
      (φ : H →ₗ⁅ℚ⁆ M) (ψ₀ : H →ₗ⁅ℚ⁆ L₀) (ψ : ∀ i, H →ₗ⁅ℚ⁆ L i) {p : ℝ},
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p →
      E.GeometryComplexityLE p → D.GeometryComplexityLE p → Q.GeometryComplexityLE p →
      (∀ i, (F i).GeometryComplexityLE p) →
      (∀ i j, rationalLogHeight (D.basis.repr (φ (E.basis j)) i) ≤ p) →
      (∀ i j, rationalLogHeight (Q.basis.repr (ψ₀ (E.basis j)) i) ≤ p) →
      (∀ a i j, rationalLogHeight ((F a).basis.repr (ψ a (E.basis j)) i) ≤ p) →
      Function.Injective (optionProductMap ψ₀ ψ) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
      let Z₀ := pi F
      letI := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i, L i))
      letI := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] (∀ i, L i))
      letI := realification_moduleTopology_t2 Z₀.basis
      ∃ Q' : RationalFilteredNilmanifold L₀ s d₀,
        Q'.filtration = Q.filtration ∧ Q'.basis = Q.basis ∧ Q'.lattice ≤ Q.lattice ∧
        Q'.GeometryComplexityLE ((p + C) ^ C) ∧
        ∃ Z : RationalFilteredNilmanifold (∀ i, L i) t (Fintype.card (Σ i, Fin (d i))),
          Z.filtration = Z₀.filtration ∧ Z.basis = Z₀.basis ∧ Z.lattice ≤ Z₀.lattice ∧
          Z.GeometryComplexityLE ((p + C) ^ C) ∧
          ∀ a r : D.RealGroup,
            (∀ i, |(D.basis.baseChange ℝ).repr a.coord i| ≤ Real.exp ((p + 2) ^ k)) →
            (D.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid q →
            ∀ (S : D.Space → ℂ) (ℓ : ℝ≥0), (ℓ : ℝ) ≤ Real.exp p →
              (letI := D.metricSpace; LipschitzWith ℓ S) →
              (∀ x, (S x).im = 0 ∧ 0 ≤ (S x).re ∧ (S x).re ≤ 1) →
              ∃ (v : Q'.Space × Z.Space → ℂ) (K : ℝ≥0),
                (K : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
                (letI := Q'.metricSpace; letI := Z.metricSpace; LipschitzWith K v) ∧
                (∀ x, (v x).im = 0 ∧ 0 ≤ (v x).re ∧ (v x).re ≤ 1) ∧
                ∀ x : E.RealGroup,
                  v (QuotientGroup.mk (realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
                      (hM := Q'.filtration.lowerCentralSeries_eq_bot) ψ₀ x),
                    QuotientGroup.mk (realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
                      (hM := Z.filtration.lowerCentralSeries_eq_bot) (liePiMap ψ) x)) =
                    S (QuotientGroup.mk (a * realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
                      (hM := D.filtration.lowerCentralSeries_eq_bot) φ x * r)) := by
  obtain ⟨A, _, hfrozen⟩ := exists_uniform_frozen_reconstruction t k
  obtain ⟨B, _, hsplit⟩ := exists_lowered_split_reconstruction_cover
  let X : Polynomial ℕ := Polynomial.X
  let P₀ := (X + 3) ^ 2
  let P₁ := P₀ + (P₀ + Polynomial.C A) ^ A
  let P₂ := P₁ + (P₁ + Polynomial.C B) ^ B
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P₂
  refine ⟨C, hC, ?_⟩
  intro H M L₀ ι _ _ L _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    s e f d₀ d E D Q hst F φ ψ₀ ψ p hp hι hE hD hQ hF hφ hψ₀ hψ hψinj q hq hqp
    Z₀
  let T := optionProduct (Q.raiseStep hst) F
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i, L i))
  let := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] (∀ i, L i))
  let := realification_moduleTopology_t2 Z₀.basis
  let Mprod := ∀ i : Option ι, optionLieSpace L₀ L i
  let Aprod := optionFactors (Q.raiseStep hst) F
  let := moduleTopology ℝ (ℝ ⊗[ℚ] Mprod)
  let := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] Mprod)
  let := realification_moduleTopology_t2 T.basis
  let p₀ := (p + 3) ^ 2
  let p₁ := p₀ + (p₀ + A) ^ A
  have hp₀ : 0 ≤ p₀ := sq_nonneg _
  have hpp₀ : p ≤ p₀ := by dsimp only [p₀]; nlinarith [sq_nonneg p]
  have hp₀p₁ : p₀ ≤ p₁ := le_add_of_nonneg_right (pow_nonneg (by positivity) _)
  have hp₁ : 0 ≤ p₁ := hp₀.trans hp₀p₁
  have hAp₁ : (p₀ + A) ^ A ≤ p₁ := le_add_of_nonneg_left hp₀
  have hsum : p₁ + (p₁ + B) ^ B ≤ (p + C) ^ C := by
    simpa [P₂, P₁, P₀, X, p₀, p₁, Polynomial.eval₂_pow] using hbudget p hp
  have hcost : (p₁ + B) ^ B ≤ (p + C) ^ C := (le_add_of_nonneg_left hp₁).trans hsum
  have hT : T.GeometryComplexityLE p₀ :=
    optionProduct_geometry (Q.raiseStep hst) F hp hι (Q.raiseStep_geometry hst hQ) hF
  have hmap : ∀ i j, rationalLogHeight (T.basis.repr (optionProductMap ψ₀ ψ (E.basis j)) i) ≤ p₀ := by
    intro i j
    exact (optionProductMap_logHeight (Q.raiseStep hst) F E.basis ψ₀ ψ hψ₀ hψ i j).trans hpp₀
  obtain ⟨Λ, _, _, _, _, _, m, hm, hin, hout, hV, hrec⟩ :=
    hfrozen E D T φ (optionProductMap ψ₀ ψ) p₀ hp₀ (hE.mono E hpp₀)
      (hD.mono D hpp₀) hT (fun i j => (hφ i j).trans hpp₀) hmap q hq
      (hqp.trans (Real.exp_le_exp.mpr hpp₀))
  obtain ⟨Δ, N, hN, hNin, hNout, _, hindex, hQfil, hQle, hQgeom, _, hZgeom, hsplitrec⟩ :=
    hsplit Q hst F Λ m hm hin hout hp₁ (hι.trans (hpp₀.trans hp₀p₁))
      (hQ.mono Q (hpp₀.trans hp₀p₁))
      (fun i => (hF i).mono (F i) (hpp₀.trans hp₀p₁))
      (hV.2.1.trans (Real.exp_le_exp.mpr hAp₁))
  let G := fun i => (Aprod i).withLattice (Δ i) (N i) (hN i) (hNin i) (hNout i)
  let Q' := Q.loweredCover hst (Δ none) (N none) (hN none) (hNin none) (hNout none)
  let Z := pi (fun i : ι => G (some i))
  have hZle : Z.lattice ≤ Z₀.lattice := by
    intro x hx
    have hmem := (mem_piBCHSubgroup (fun i : ι => (G (some i)).filtration)
      (fun i : ι => (G (some i)).lattice) x).mp hx
    apply (mem_piBCHSubgroup (fun i : ι => (F i).filtration)
      (fun i : ι => (F i).lattice) x).mpr
    intro i
    exact (hindex (some i)).1 (hmem i)
  refine ⟨Q', hQfil, rfl, hQle, hQgeom.mono Q' hcost,
    Z, rfl, rfl, hZle, hZgeom.mono Z hcost, ?_⟩
  intro a r ha hr S ℓ hℓ hS hpositive
  have hkernel := frozenDiagramKernelInvariance_of_injective E D T φ (optionProductMap ψ₀ ψ)
    hψinj S a r
  have ha₀ : ∀ i, |(D.basis.baseChange ℝ).repr a.coord i| ≤ Real.exp ((p₀ + 2) ^ k) := by
    intro i
    exact (ha i).trans (Real.exp_le_exp.mpr
      (pow_le_pow_left₀ (by linarith) (by linarith) k))
  obtain ⟨u, K₀, hK₀, hu, hunit, _, heval⟩ := hrec a r ha₀ hr S ℓ
    (hℓ.trans (Real.exp_le_exp.mpr hpp₀)) hS hpositive hkernel
  obtain ⟨v, K, hK, hv, hpos, hveval⟩ :=
    hsplitrec u K₀ (hK₀.trans (Real.exp_le_exp.mpr hAp₁)) hu hunit
  refine ⟨v, K, hK.trans (Real.exp_le_exp.mpr hcost), hv, hpos, ?_⟩
  intro x
  let maps := optionMaps ψ₀ ψ
  let y : (pi G).RealGroup := realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
    (hM := (pi G).filtration.lowerCentralSeries_eq_bot) (liePiMap maps) x
  have hfirst := lowered_productProjectionHom_realificationMap E.filtration G Q maps x
  have hsecond := congrArg Prod.snd (optionProductSpaceEquiv_realificationMap E.filtration G maps x)
  have hargs := congrArg₂ Prod.mk
    (congrArg (QuotientGroup.mk : Q'.RealGroup → Q'.Space) hfirst.symm) hsecond.symm
  exact (congrArg v hargs).trans ((hveval y).trans (heval x))

end Erdos3.RationalFilteredNilmanifold

end

section

universe u

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

attribute [local instance_reducible] optionLieSpace

theorem exists_diagram_native_external_net (s t k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {H M L₀ ι : Type u} [Fintype ι] [DecidableEq ι]
      {L : ι → Type u}
      [LieRing H] [LieAlgebra ℚ H] [LieRing M] [LieAlgebra ℚ M]
      [LieRing L₀] [LieAlgebra ℚ L₀] [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
      [TopologicalSpace (ℝ ⊗[ℚ] H)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] H)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] H)] [T2Space (ℝ ⊗[ℚ] H)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
      [TopologicalSpace (ℝ ⊗[ℚ] L₀)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L₀)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L₀)] [T2Space (ℝ ⊗[ℚ] L₀)]
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
      {e f d₀ : ℕ} {d : ι → ℕ}
      (E : RationalFilteredNilmanifold H t e) (D : RationalFilteredNilmanifold M t f)
      (Q : RationalFilteredNilmanifold L₀ s d₀) (_hst : s ≤ t)
      (F : ∀ i, RationalFilteredNilmanifold (L i) t (d i))
      (φ : H →ₗ⁅ℚ⁆ M) (ψ₀ : H →ₗ⁅ℚ⁆ L₀) (ψ : ∀ i, H →ₗ⁅ℚ⁆ L i) {p : ℝ},
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p →
      E.GeometryComplexityLE p → D.GeometryComplexityLE p → Q.GeometryComplexityLE p →
      (∀ i, (F i).GeometryComplexityLE p) →
      (∀ i j, rationalLogHeight (D.basis.repr (φ (E.basis j)) i) ≤ p) →
      (∀ i j, rationalLogHeight (Q.basis.repr (ψ₀ (E.basis j)) i) ≤ p) →
      (∀ a i j, rationalLogHeight ((F a).basis.repr (ψ a (E.basis j)) i) ≤ p) →
      Function.Injective (optionProductMap ψ₀ ψ) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
      let Z₀ := pi F
      letI := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i, L i))
      letI := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] (∀ i, L i))
      letI := realification_moduleTopology_t2 Z₀.basis
      ∃ Q' : RationalFilteredNilmanifold L₀ s d₀,
        Q'.filtration = Q.filtration ∧ Q'.basis = Q.basis ∧ Q'.lattice ≤ Q.lattice ∧
        Q'.GeometryComplexityLE ((p + C) ^ C) ∧
        ∃ Z : RationalFilteredNilmanifold (∀ i, L i) t (Fintype.card (Σ i, Fin (d i))),
          Z.filtration = Z₀.filtration ∧ Z.basis = Z₀.basis ∧ Z.lattice ≤ Z₀.lattice ∧
          Z.GeometryComplexityLE ((p + C) ^ C) ∧
          ∃ K : ℝ≥0, (K : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
          letI := Q'.metricSpace
          letI := Z.metricSpace
          let diagram := fun x : E.RealGroup =>
            ((QuotientGroup.mk (realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
                (hM := Q'.filtration.lowerCentralSeries_eq_bot) ψ₀ x) : Q'.Space),
              (QuotientGroup.mk (realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
                (hM := Z.filtration.lowerCentralSeries_eq_bot) (liePiMap ψ) x) : Z.Space))
          ∀ {O R IO : Type*} [Fintype R] [Fintype IO]
            (S : O → D.Space → ℂ) (oc : IO → O) (r : R → D.RealGroup)
            (ℓ B : ℝ≥0) {ε : ℝ},
            (ℓ : ℝ) ≤ Real.exp p → 1 ≤ B → (B : ℝ) ≤ Real.exp ((p + 2) ^ k) →
            0 < ε → 1 / ε ≤ Real.exp p →
            (Fintype.card IO : ℝ) ≤ Real.exp p → (Fintype.card R : ℝ) ≤ Real.exp p →
            (∀ o, letI := D.metricSpace; LipschitzWith ℓ (S o)) →
            (∀ o x, (S o x).im = 0 ∧ 0 ≤ (S o x).re ∧ (S o x).re ≤ 1) →
            (∀ o, ∃ i, ∀ x, ‖S o x - S (oc i) x‖ ≤ ε / 3) →
            (∀ j, (D.basis.baseChange ℝ).equivFun (r j).coord ∈ realDenominatorGrid q) →
            let A := coordinateBox (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
              (D.basis.baseChange ℝ) B
            let frozen := fun o (a : A) j (x : E.RealGroup) =>
              S o (QuotientGroup.mk (a.val * realificationMap
                (hnil := E.filtration.lowerCentralSeries_eq_bot)
                (hM := D.filtration.lowerCentralSeries_eq_bot) φ x * r j))
            ∃ n : ℕ, (n : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
              ∃ centers : Fin n → Q'.Space → ℂ,
                (∀ i, LipschitzWith K (centers i)) ∧
                (∀ i y, (centers i y).im = 0 ∧ 0 ≤ (centers i y).re ∧ (centers i y).re ≤ 1) ∧
                (∀ i y, ‖centers i y‖ ≤ 1) ∧
                (∀ o a j x, positiveImageSlice diagram K (frozen o a j)
                  (diagram x).2 (diagram x).1 = frozen o a j x) ∧
                ∀ o a j z, ∃ i, ∀ y,
                  ‖positiveImageSlice diagram K (frozen o a j) z y - centers i y‖ ≤ ε := by
  obtain ⟨A, _, hrec⟩ := exists_uniform_frozen_split_reconstruction t k
  obtain ⟨B, _, hnet⟩ := exists_controlled_native_external_net t t k
  let X : Polynomial ℕ := Polynomial.X
  let R := X + (X + Polynomial.C A) ^ A
  let P := R + (R + Polynomial.C B) ^ B
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro H M L₀ ι _ _ L _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    e f d₀ d E D Q hst F φ ψ₀ ψ p hp hι hE hD hQ hF hφ hψ₀ hψ hinj q hq hqp
  let Z₀ := pi F
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i, L i))
  let := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] (∀ i, L i))
  let := realification_moduleTopology_t2 Z₀.basis
  obtain ⟨Q', hQF, hQb, hQle, hQgeom, Z, hZF, hZb, hZle, hZgeom, hrecovery⟩ :=
    hrec E D Q hst F φ ψ₀ ψ hp hι hE hD hQ hF hφ hψ₀ hψ hinj q hq hqp
  let b := (p + A) ^ A
  let p' := p + b
  have hb : 0 ≤ b := pow_nonneg (by positivity) _
  have hpp : p ≤ p' := le_add_of_nonneg_right hb
  have hp' : 0 ≤ p' := hp.trans hpp
  have hbp : b ≤ p' := le_add_of_nonneg_left hp
  have hsum : p' + (p' + B) ^ B ≤ (p + C) ^ C := by
    simpa [P, R, X, p', b, Polynomial.eval₂_pow] using hbudget p hp
  have hcost : (p' + B) ^ B ≤ (p + C) ^ C :=
    (le_add_of_nonneg_left hp').trans hsum
  have hpC : p' ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (pow_nonneg (by positivity) B)).trans hsum
  let K : ℝ≥0 := ⟨Real.exp b, (Real.exp_pos _).le⟩
  refine ⟨Q', hQF, hQb, hQle, hQgeom.mono Q' (hbp.trans hpC),
    Z, hZF, hZb, hZle, hZgeom.mono Z (hbp.trans hpC),
    K, Real.exp_le_exp.mpr (hbp.trans hpC), ?_⟩
  let := Q'.metricSpace
  let := Z.metricSpace
  intro diagram O J IO _ _ S oc r ℓ Bbox ε hℓ hBbox hBbound hε hεinv hIO hJ hS hpositive hO hr
  have hBp : (Bbox : ℝ) ≤ Real.exp ((p' + 2) ^ k) := hBbound.trans
    (Real.exp_le_exp.mpr (pow_le_pow_left₀ (by linarith) (by linarith) k))
  have hexp := Real.exp_le_exp.mpr hpp
  have hconstructed := hnet D Z Bbox K ℓ hp' (hD.mono D hpp) (hZgeom.mono Z hbp)
    hBbox hBp (Real.exp_le_exp.mpr hbp) (hℓ.trans hexp)
    hε (hεinv.trans hexp) (hIO.trans hexp) (hJ.trans hexp)
    S (realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
      (hM := D.filtration.lowerCentralSeries_eq_bot) φ) r diagram oc hS hpositive hO
      (fun o a j => by
        obtain ⟨v, K', hK', hv, _, heval⟩ := hrecovery a.val (r j)
          (fun i => (a.property i).trans hBbound) (hr j) (S o) ℓ hℓ (hS o) (hpositive o)
        exact ⟨v, K', hK', hv, heval⟩)
  obtain ⟨n, hn, centers, hLip, hunit, hcap, heval, hcover⟩ := hconstructed
  exact ⟨n, hn.trans (Real.exp_le_exp.mpr hcost), centers, hLip, hunit, hcap, heval, hcover⟩

end Erdos3.RationalFilteredNilmanifold

end

section

universe u

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

attribute [local instance_reducible] optionLieSpace optionDimension

theorem exists_uniform_frozen_two_target_reconstruction (t k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {H M L₀ L₁ : Type u}
      [LieRing H] [LieAlgebra ℚ H] [LieRing M] [LieAlgebra ℚ M]
      [LieRing L₀] [LieAlgebra ℚ L₀] [LieRing L₁] [LieAlgebra ℚ L₁]
      [TopologicalSpace (ℝ ⊗[ℚ] H)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] H)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] H)] [T2Space (ℝ ⊗[ℚ] H)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
      [TopologicalSpace (ℝ ⊗[ℚ] L₀)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L₀)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L₀)] [T2Space (ℝ ⊗[ℚ] L₀)]
      [TopologicalSpace (ℝ ⊗[ℚ] L₁)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L₁)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L₁)] [T2Space (ℝ ⊗[ℚ] L₁)]
      {s e f d₀ d₁ : ℕ}
      (E : RationalFilteredNilmanifold H t e) (D : RationalFilteredNilmanifold M t f)
      (Q : RationalFilteredNilmanifold L₀ s d₀) (_hst : s ≤ t)
      (F₁ : RationalFilteredNilmanifold L₁ t d₁)
      (φ : H →ₗ⁅ℚ⁆ M) (ψ₀ : H →ₗ⁅ℚ⁆ L₀) (ψ₁ : H →ₗ⁅ℚ⁆ L₁) {p : ℝ},
      1 ≤ p →
      E.GeometryComplexityLE p → D.GeometryComplexityLE p → Q.GeometryComplexityLE p →
      F₁.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (D.basis.repr (φ (E.basis j)) i) ≤ p) →
      (∀ i j, rationalLogHeight (Q.basis.repr (ψ₀ (E.basis j)) i) ≤ p) →
      (∀ i j, rationalLogHeight (F₁.basis.repr (ψ₁ (E.basis j)) i) ≤ p) →
      Function.Injective (optionProductMap ψ₀ (fun _ : Unit => ψ₁)) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
      ∃ Q' : RationalFilteredNilmanifold L₀ s d₀,
        Q'.filtration = Q.filtration ∧ Q'.basis = Q.basis ∧ Q'.lattice ≤ Q.lattice ∧
        Q'.GeometryComplexityLE ((p + C) ^ C) ∧
        ∃ F' : RationalFilteredNilmanifold L₁ t d₁,
          F'.filtration = F₁.filtration ∧ F'.basis = F₁.basis ∧ F'.lattice ≤ F₁.lattice ∧
          F'.GeometryComplexityLE ((p + C) ^ C) ∧
          ∀ a r : D.RealGroup,
            (∀ i, |(D.basis.baseChange ℝ).repr a.coord i| ≤ Real.exp ((p + 2) ^ k)) →
            (D.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid q →
            ∀ (S : D.Space → ℂ) (ℓ : ℝ≥0), (ℓ : ℝ) ≤ Real.exp p →
              (letI := D.metricSpace; LipschitzWith ℓ S) →
              (∀ x, (S x).im = 0 ∧ 0 ≤ (S x).re ∧ (S x).re ≤ 1) →
              ∃ (v : Q'.Space × F'.Space → ℂ) (K : ℝ≥0),
                (K : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
                (letI := Q'.metricSpace; letI := F'.metricSpace; LipschitzWith K v) ∧
                (∀ x, (v x).im = 0 ∧ 0 ≤ (v x).re ∧ (v x).re ≤ 1) ∧
                ∀ x : E.RealGroup,
                  v (QuotientGroup.mk (realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
                      (hM := Q'.filtration.lowerCentralSeries_eq_bot) ψ₀ x),
                    QuotientGroup.mk (realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
                      (hM := F'.filtration.lowerCentralSeries_eq_bot) ψ₁ x)) =
                    S (QuotientGroup.mk (a * realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
                      (hM := D.filtration.lowerCentralSeries_eq_bot) φ x * r)) := by
  obtain ⟨A, _, hfrozen⟩ := exists_uniform_frozen_reconstruction t k
  obtain ⟨B, _, hsplit⟩ := exists_lowered_split_reconstruction_cover
  let X : Polynomial ℕ := Polynomial.X
  let P₀ := (X + 3) ^ 2
  let P₁ := P₀ + (P₀ + Polynomial.C A) ^ A
  let P₂ := P₁ + (P₁ + Polynomial.C B) ^ B + (X + 2) ^ 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P₂
  refine ⟨C, hC, ?_⟩
  intro H M L₀ L₁ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    s e f d₀ d₁ E D Q hst F₁ φ ψ₀ ψ₁ p hpone hE hD hQ hF₁ hφ hψ₀ hψ₁ hψinj q hq hqp
  have hp : 0 ≤ p := le_trans zero_le_one hpone
  let F := fun _ : Unit => F₁
  let ψ := fun _ : Unit => ψ₁
  have hι : (Fintype.card Unit : ℝ) ≤ p := by simpa using hpone
  have hF : ∀ i, (F i).GeometryComplexityLE p := fun _ => hF₁
  have hψ : ∀ a i j, rationalLogHeight ((F a).basis.repr (ψ a (E.basis j)) i) ≤ p :=
    fun _ => hψ₁
  let Z₀ := pi F
  let T := optionProduct (Q.raiseStep hst) F
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (Unit → L₁))
  let := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] (Unit → L₁))
  let := realification_moduleTopology_t2 Z₀.basis
  let Mprod := ∀ i : Option Unit, optionLieSpace L₀ (fun _ : Unit => L₁) i
  let Aprod := optionFactors (Q.raiseStep hst) F
  let := moduleTopology ℝ (ℝ ⊗[ℚ] Mprod)
  let := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] Mprod)
  let := realification_moduleTopology_t2 T.basis
  let p₀ := (p + 3) ^ 2
  let p₁ := p₀ + (p₀ + A) ^ A
  have hp₀ : 0 ≤ p₀ := sq_nonneg _
  have hpp₀ : p ≤ p₀ := by dsimp only [p₀]; nlinarith [sq_nonneg p]
  have hp₀p₁ : p₀ ≤ p₁ := le_add_of_nonneg_right (pow_nonneg (by positivity) _)
  have hp₁ : 0 ≤ p₁ := hp₀.trans hp₀p₁
  have hAp₁ : (p₀ + A) ^ A ≤ p₁ := le_add_of_nonneg_left hp₀
  have hsum : p₁ + (p₁ + B) ^ B + (p + 2) ^ 2 ≤ (p + C) ^ C := by
    simpa [P₂, P₁, P₀, X, p₀, p₁, Polynomial.eval₂_pow] using hbudget p hp
  have hcost : (p₁ + B) ^ B ≤ (p + C) ^ C := by
    nlinarith [sq_nonneg (p + 2)]
  have htotal : (p₁ + B) ^ B + (p + 2) ^ 2 ≤ (p + C) ^ C := by linarith
  have hT : T.GeometryComplexityLE p₀ :=
    optionProduct_geometry (Q.raiseStep hst) F hp hι (Q.raiseStep_geometry hst hQ) hF
  have hmap : ∀ i j, rationalLogHeight (T.basis.repr (optionProductMap ψ₀ ψ (E.basis j)) i) ≤ p₀ := by
    intro i j
    exact (optionProductMap_logHeight (Q.raiseStep hst) F E.basis ψ₀ ψ hψ₀ hψ i j).trans hpp₀
  obtain ⟨Λ, _, _, _, _, _, m, hm, hin, hout, hV, hrec⟩ :=
    hfrozen E D T φ (optionProductMap ψ₀ ψ) p₀ hp₀ (hE.mono E hpp₀)
      (hD.mono D hpp₀) hT (fun i j => (hφ i j).trans hpp₀) hmap q hq
      (hqp.trans (Real.exp_le_exp.mpr hpp₀))
  obtain ⟨Δ, N, hN, hNin, hNout, _, hindex, hQfil, hQle, hQgeom, hGgeom, hZgeom, hsplitrec⟩ :=
    hsplit Q hst F Λ m hm hin hout hp₁ (hι.trans (hpp₀.trans hp₀p₁))
      (hQ.mono Q (hpp₀.trans hp₀p₁))
      (fun i => (hF i).mono (F i) (hpp₀.trans hp₀p₁))
      (hV.2.1.trans (Real.exp_le_exp.mpr hAp₁))
  let G := fun i => (Aprod i).withLattice (Δ i) (N i) (hN i) (hNin i) (hNout i)
  let Q' := Q.loweredCover hst (Δ none) (N none) (hN none) (hNin none) (hNout none)
  let F' : RationalFilteredNilmanifold L₁ t d₁ := G (some ())
  let Z := pi (fun _ : Unit => F')
  refine ⟨Q', hQfil, rfl, hQle, hQgeom.mono Q' hcost,
    F', rfl, rfl, (hindex (some ())).1, (hGgeom (some ())).mono F' hcost, ?_⟩
  intro a r ha hr S ℓ hℓ hS hpositive
  have hkernel := frozenDiagramKernelInvariance_of_injective E D T φ (optionProductMap ψ₀ ψ)
    hψinj S a r
  have ha₀ : ∀ i, |(D.basis.baseChange ℝ).repr a.coord i| ≤ Real.exp ((p₀ + 2) ^ k) := by
    intro i
    exact (ha i).trans (Real.exp_le_exp.mpr
      (pow_le_pow_left₀ (by linarith) (by linarith) k))
  obtain ⟨u, K₀, hK₀, hu, hunit, _, heval⟩ := hrec a r ha₀ hr S ℓ
    (hℓ.trans (Real.exp_le_exp.mpr hpp₀)) hS hpositive hkernel
  obtain ⟨v, K, hK, hv, hpos, hveval⟩ :=
    hsplitrec u K₀ (hK₀.trans (Real.exp_le_exp.mpr hAp₁)) hu hunit
  let := Q'.metricSpace
  let := F'.metricSpace
  let := Z.metricSpace
  let L : ℝ≥0 := max 1 (productMetricBound (fun _ : Unit => d₁))
  let v' : Q'.Space × F'.Space → ℂ := fun z => v (z.1, F'.singletonProductSpace z.2)
  have hmapLip : LipschitzWith L (fun z : Q'.Space × F'.Space =>
      (z.1, F'.singletonProductSpace z.2)) := by
    have h := (LipschitzWith.prod_fst (β := F'.Space)).prodMk
      (F'.singletonProductSpace_lipschitz.comp
        (LipschitzWith.prod_snd (α := Q'.Space)))
    simpa only [mul_one, Function.comp_def, optionDimension, L] using h
  have hL : (L : ℝ) ≤ Real.exp ((p + 2) ^ 2) := by
    exact max_le (Real.one_le_exp (sq_nonneg _))
      (productMetricBound_singleton_le_exp hp hF₁.1)
  have hKL : (K * L : ℝ≥0) ≤ Real.exp ((p + C) ^ C) := by
    calc
      (K * L : ℝ≥0) = (K : ℝ) * (L : ℝ) := NNReal.coe_mul K L
      _ ≤ Real.exp ((p₁ + B) ^ B) * Real.exp ((p + 2) ^ 2) :=
        mul_le_mul hK hL (NNReal.coe_nonneg L) (Real.exp_nonneg _)
      _ = Real.exp ((p₁ + B) ^ B + (p + 2) ^ 2) := (Real.exp_add _ _).symm
      _ ≤ Real.exp ((p + C) ^ C) := Real.exp_le_exp.mpr htotal
  refine ⟨v', K * L, hKL, hv.comp hmapLip, fun z => hpos _, ?_⟩
  intro x
  dsimp only [v', Prod.fst, Prod.snd]
  rw [F'.singletonProductSpace_realificationMap E.filtration ψ₁ x]
  let maps := optionMaps ψ₀ ψ
  let y : (pi G).RealGroup := realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
    (hM := (pi G).filtration.lowerCentralSeries_eq_bot) (liePiMap maps) x
  have hfirst := lowered_productProjectionHom_realificationMap E.filtration G Q maps x
  have hsecond := congrArg Prod.snd (optionProductSpaceEquiv_realificationMap E.filtration G maps x)
  have hargs := congrArg₂ Prod.mk
    (congrArg (QuotientGroup.mk : Q'.RealGroup → Q'.Space) hfirst.symm) hsecond.symm
  exact (congrArg v hargs).trans ((hveval y).trans (heval x))

end Erdos3.RationalFilteredNilmanifold

end

section

universe u

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

section Conclusion

variable {L M : Type u} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d f nD nF nQ : ℕ}
    (D : RationalFilteredNilmanifold L (s + 1) d)
    (Fmark : RationalFilteredNilmanifold M (s + 1) f)
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (Dref : RationalFilteredNilmanifold
      (D.filtration.gradedRefiltrationSubalgebra W) (s + 1) nD)
    (Fref : RationalFilteredNilmanifold
      (Fmark.filtration.gradedRefiltrationSubalgebra
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))) (s + 1) nF)
    (Q : RationalFilteredNilmanifold
      ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ Dref.filtration.layerIdeal (s + 1)) s nQ)
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    [TopologicalSpace (ℝ ⊗[ℚ] (D.filtration.gradedRefiltrationSubalgebra W))]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] (D.filtration.gradedRefiltrationSubalgebra W))]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] (D.filtration.gradedRefiltrationSubalgebra W))]
    [T2Space (ℝ ⊗[ℚ] (D.filtration.gradedRefiltrationSubalgebra W))]
    [TopologicalSpace (ℝ ⊗[ℚ] (Fmark.filtration.gradedRefiltrationSubalgebra
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))))]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] (Fmark.filtration.gradedRefiltrationSubalgebra
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))))]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] (Fmark.filtration.gradedRefiltrationSubalgebra
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))))]
    [T2Space (ℝ ⊗[ℚ] (Fmark.filtration.gradedRefiltrationSubalgebra
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))))]
    [TopologicalSpace (ℝ ⊗[ℚ] ((D.filtration.gradedRefiltrationSubalgebra W) ⧸
      Dref.filtration.layerIdeal (s + 1)))]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] ((D.filtration.gradedRefiltrationSubalgebra W) ⧸
      Dref.filtration.layerIdeal (s + 1)))]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] ((D.filtration.gradedRefiltrationSubalgebra W) ⧸
      Dref.filtration.layerIdeal (s + 1)))]
    [T2Space (ℝ ⊗[ℚ] ((D.filtration.gradedRefiltrationSubalgebra W) ⧸
      Dref.filtration.layerIdeal (s + 1)))]

def AllocatedMarkedDiagramRecoveryCovers (k q : ℕ) (p cost : ℝ) : Prop :=
  ∃ Q' : RationalFilteredNilmanifold
      ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ Dref.filtration.layerIdeal (s + 1)) s nQ,
    Q'.filtration = Q.filtration ∧ Q'.basis = Q.basis ∧ Q'.lattice ≤ Q.lattice ∧
    Q'.GeometryComplexityLE cost ∧
    ∃ F' : RationalFilteredNilmanifold
        (Fmark.filtration.gradedRefiltrationSubalgebra
          (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))) (s + 1) nF,
      F'.filtration = Fref.filtration ∧ F'.basis = Fref.basis ∧ F'.lattice ≤ Fref.lattice ∧
      F'.GeometryComplexityLE cost ∧
      let K : ℝ≥0 := ⟨Real.exp cost, (Real.exp_pos _).le⟩
      letI := Q'.metricSpace
      letI := F'.metricSpace
      let diagram := Dref.markedTopQuotientDiagram F'
        (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) Q'
      ∀ a r : D.RealGroup,
        (∀ i, |(D.basis.baseChange ℝ).repr a.coord i| ≤ Real.exp ((p + 2) ^ k)) →
        (D.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid q →
        ∀ (S : D.Space → ℂ) (ℓ : ℝ≥0), (ℓ : ℝ) ≤ Real.exp p →
          (letI := D.metricSpace; LipschitzWith ℓ S) →
          (∀ y, (S y).im = 0 ∧ 0 ≤ (S y).re ∧ (S y).re ≤ 1) →
          let frozen := fun x : Dref.RealGroup => S (QuotientGroup.mk
            (a * realificationMap (hnil := Dref.filtration.lowerCentralSeries_eq_bot)
              (hM := D.filtration.lowerCentralSeries_eq_bot)
              (D.filtration.gradedRefiltrationSubalgebra W).incl x * r))
          ∀ x : Dref.RealGroup,
            positiveImageSlice diagram K frozen (diagram x).2 (diagram x).1 = frozen x

end Conclusion

theorem exists_allocated_marked_diagram_recovery_covers (s k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M : Type u}
      [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      {d f nD nF nQ : ℕ}
      (D : RationalFilteredNilmanifold L (s + 1) d)
      (Fmark : RationalFilteredNilmanifold M (s + 1) f)
      (φ : L →ₗ⁅ℚ⁆ M)
      (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
      (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
      (Dref : RationalFilteredNilmanifold
        (D.filtration.gradedRefiltrationSubalgebra W) (s + 1) nD)
      (_hDref : Dref.filtration = D.filtration.gradedRefiltration W)
      (Fref : RationalFilteredNilmanifold
        (Fmark.filtration.gradedRefiltrationSubalgebra
          (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))) (s + 1) nF)
      (Q : RationalFilteredNilmanifold
        ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ Dref.filtration.layerIdeal (s + 1)) s nQ)
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] (D.filtration.gradedRefiltrationSubalgebra W))]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] (D.filtration.gradedRefiltrationSubalgebra W))]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] (D.filtration.gradedRefiltrationSubalgebra W))]
      [T2Space (ℝ ⊗[ℚ] (D.filtration.gradedRefiltrationSubalgebra W))]
      [TopologicalSpace (ℝ ⊗[ℚ] (Fmark.filtration.gradedRefiltrationSubalgebra
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))))]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] (Fmark.filtration.gradedRefiltrationSubalgebra
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))))]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] (Fmark.filtration.gradedRefiltrationSubalgebra
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))))]
      [T2Space (ℝ ⊗[ℚ] (Fmark.filtration.gradedRefiltrationSubalgebra
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))))]
      [TopologicalSpace (ℝ ⊗[ℚ] ((D.filtration.gradedRefiltrationSubalgebra W) ⧸
        Dref.filtration.layerIdeal (s + 1)))]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] ((D.filtration.gradedRefiltrationSubalgebra W) ⧸
        Dref.filtration.layerIdeal (s + 1)))]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] ((D.filtration.gradedRefiltrationSubalgebra W) ⧸
        Dref.filtration.layerIdeal (s + 1)))]
      [T2Space (ℝ ⊗[ℚ] ((D.filtration.gradedRefiltrationSubalgebra W) ⧸
        Dref.filtration.layerIdeal (s + 1)))] {p : ℝ},
      1 ≤ p → Dref.GeometryComplexityLE p → D.GeometryComplexityLE p →
      Q.GeometryComplexityLE p → Fref.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (D.basis.repr (Dref.basis j : L) i) ≤ p) →
      (∀ i j, rationalLogHeight (Q.basis.repr
        (lieQuotientMap (Dref.filtration.layerIdeal (s + 1)) (Dref.basis j)) i) ≤ p) →
      (∀ i j, rationalLogHeight (Fref.basis.repr
        (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W (Dref.basis j)) i) ≤ p) →
      (∀ x : L, x ∈ D.filtration.gradedRefiltrationLayer W (s + 1) → φ x = 0 → x = 0) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
        AllocatedMarkedDiagramRecoveryCovers D Fmark φ hφ W Dref Fref Q k q p ((p + C) ^ C) := by
  obtain ⟨C, hC, hconstruct⟩ := exists_uniform_frozen_two_target_reconstruction (s + 1) k
  refine ⟨C, hC, ?_⟩
  intro L M _ _ _ _ d f nD nF nQ D Fmark φ hφ W Dref hDref Fref Q
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p hp hDrefGeom hDGeom hQGeom hFrefGeom
    hinc hquot hmark hker q hq hqp
  obtain ⟨Q', hQfil, hQbasis, hQlat, hQgeom, F', hFfil, hFbasis, hFlat, hFgeom, hrec⟩ :=
    hconstruct Dref D Q (Nat.le_succ s) Fref
      (D.filtration.gradedRefiltrationSubalgebra W).incl
      (lieQuotientMap (Dref.filtration.layerIdeal (s + 1)))
      (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W)
      hp hDrefGeom hDGeom hQGeom hFrefGeom hinc hquot hmark
      (D.allocatedMarkedDiagram_injective_of_top_kernel Fmark φ hφ W Dref hDref hker)
      q hq hqp
  refine ⟨Q', hQfil, hQbasis, hQlat, hQgeom, F', hFfil, hFbasis, hFlat, hFgeom, ?_⟩
  let K : ℝ≥0 := ⟨Real.exp ((p + C) ^ C), (Real.exp_pos _).le⟩
  let := Q'.metricSpace
  let := F'.metricSpace
  dsimp only
  intro a r ha hr S ℓ hℓ hS hpositive x
  obtain ⟨v, Lrec, hLrec, hv, _, heval⟩ := hrec a r ha hr S ℓ hℓ hS hpositive
  have hL : Lrec ≤ K := hLrec
  refine positiveImageSlice_eq _ _ _ (fun x => hpositive _) ?_ x
  intro y z
  have h := (hv.weaken hL).dist_le_mul
    (Dref.markedTopQuotientDiagram F'
      (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) Q' y)
    (Dref.markedTopQuotientDiagram F'
      (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) Q' z)
  simpa only [dist_eq_norm, markedTopQuotientDiagram, heval] using h

end Erdos3.RationalFilteredNilmanifold

end

section

universe u

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

section Conclusion

variable {L M : Type u} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d f nD nF nQ : ℕ}
    (D : RationalFilteredNilmanifold L (s + 1) d)
    (Fmark : RationalFilteredNilmanifold M (s + 1) f)
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (Dref : RationalFilteredNilmanifold
      (D.filtration.gradedRefiltrationSubalgebra W) (s + 1) nD)
    (Fref : RationalFilteredNilmanifold
      (Fmark.filtration.gradedRefiltrationSubalgebra
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))) (s + 1) nF)
    (Q : RationalFilteredNilmanifold
      ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ Dref.filtration.layerIdeal (s + 1)) s nQ)
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    [TopologicalSpace (ℝ ⊗[ℚ] (Fmark.filtration.gradedRefiltrationSubalgebra
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))))]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] (Fmark.filtration.gradedRefiltrationSubalgebra
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))))]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] (Fmark.filtration.gradedRefiltrationSubalgebra
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))))]
    [T2Space (ℝ ⊗[ℚ] (Fmark.filtration.gradedRefiltrationSubalgebra
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))))]
    [TopologicalSpace (ℝ ⊗[ℚ] ((D.filtration.gradedRefiltrationSubalgebra W) ⧸
      Dref.filtration.layerIdeal (s + 1)))]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] ((D.filtration.gradedRefiltrationSubalgebra W) ⧸
      Dref.filtration.layerIdeal (s + 1)))]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] ((D.filtration.gradedRefiltrationSubalgebra W) ⧸
      Dref.filtration.layerIdeal (s + 1)))]
    [T2Space (ℝ ⊗[ℚ] ((D.filtration.gradedRefiltrationSubalgebra W) ⧸
      Dref.filtration.layerIdeal (s + 1)))]

omit [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] in

theorem NativeGridRightDictionary.markedTopQuotient_recovery
    {inputDenominator : ℕ} {bound : ℝ}
    (dictionary : D.NativeGridRightDictionary inputDenominator bound)
    (K : ℝ≥0) (observable : D.Space → ℂ) (a r : D.RealGroup)
    (hr : (D.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid inputDenominator)
    (hrecovery :
      letI := Q.metricSpace
      letI := Fref.metricSpace
      let diagram := Dref.markedTopQuotientDiagram Fref
        (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) Q
      ∀ j : Fin dictionary.count,
        let frozen := fun source : Dref.RealGroup => observable (QuotientGroup.mk
          (a * realificationMap (hnil := Dref.filtration.lowerCentralSeries_eq_bot)
            (hM := D.filtration.lowerCentralSeries_eq_bot)
            (D.filtration.gradedRefiltrationSubalgebra W).incl source * dictionary.representative j))
        ∀ source, positiveImageSlice diagram K frozen
          (diagram source).2 (diagram source).1 = frozen source) :
    letI := Q.metricSpace
    letI := Fref.metricSpace
    let diagram := Dref.markedTopQuotientDiagram Fref
      (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) Q
    let frozen := fun source : Dref.RealGroup => observable (QuotientGroup.mk
      (a * realificationMap (hnil := Dref.filtration.lowerCentralSeries_eq_bot)
        (hM := D.filtration.lowerCentralSeries_eq_bot)
        (D.filtration.gradedRefiltrationSubalgebra W).incl source * r))
    ∀ source, positiveImageSlice diagram K frozen
      (diagram source).2 (diagram source).1 = frozen source := by
  let := Q.metricSpace
  let := Fref.metricSpace
  dsimp only at hrecovery ⊢
  obtain ⟨label, hlabel⟩ := dictionary.labeling (fun _ : Unit => r) (fun _ => hr)
  let inclusion : Dref.RealGroup → D.RealGroup :=
    realificationMap (hnil := Dref.filtration.lowerCentralSeries_eq_bot)
      (hM := D.filtration.lowerCentralSeries_eq_bot)
      (D.filtration.gradedRefiltrationSubalgebra W).incl
  have hfrozen : (fun source : Dref.RealGroup => observable (QuotientGroup.mk
        (a * inclusion source * r))) =
      (fun source : Dref.RealGroup => observable (QuotientGroup.mk
        (a * inclusion source * dictionary.representative (label ())))) := by
    funext source
    exact congrArg observable ((hlabel ()).2 (a * inclusion source))
  change ∀ source, positiveImageSlice
    (Dref.markedTopQuotientDiagram Fref
      (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) Q) K
    (fun x => observable (QuotientGroup.mk (a * inclusion x * r)))
    ((Dref.markedTopQuotientDiagram Fref
      (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) Q) source).2
    ((Dref.markedTopQuotientDiagram Fref
      (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) Q) source).1 =
      (fun x => observable (QuotientGroup.mk (a * inclusion x * r))) source
  rw [hfrozen]
  exact hrecovery (label ())

theorem AllocatedMarkedDiagramRecoveryCovers.of_nativeGridRightDictionary
    {inputDenominator k : ℕ} {bound p cost : ℝ}
    (dictionary : D.NativeGridRightDictionary inputDenominator bound)
    (hcovers : AllocatedMarkedDiagramRecoveryCovers D Fmark φ hφ W Dref Fref Q
      k dictionary.denominator p cost) :
    AllocatedMarkedDiagramRecoveryCovers D Fmark φ hφ W Dref Fref Q
      k inputDenominator p cost := by
  obtain ⟨Q', hQfil, hQbasis, hQlat, hQgeom, F', hFfil, hFbasis, hFlat, hFgeom, hrec⟩ :=
    hcovers
  refine ⟨Q', hQfil, hQbasis, hQlat, hQgeom, F', hFfil, hFbasis, hFlat, hFgeom, ?_⟩
  let K : ℝ≥0 := ⟨Real.exp cost, (Real.exp_pos _).le⟩
  let := Q'.metricSpace
  let := F'.metricSpace
  dsimp only at hrec ⊢
  intro a r ha hr observable ℓ hℓ hLip hpositive
  apply dictionary.markedTopQuotient_recovery D Fmark φ hφ W Dref F' Q' K
    observable a r hr
  dsimp only
  intro j
  exact hrec a (dictionary.representative j) ha
    (dictionary.representative_bounds j).2 observable ℓ hℓ hLip hpositive

end Conclusion

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.AntisymmetricBoxPolynomial
noncomputable section
namespace OAI

section

namespace Erdos3.NativeMultidegreeNilcharacter

open RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff

variable {p q : ℝ} (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p)

noncomputable def antisymmetricBoxPolynomial (i j : Fin W.outputDim) :
    ((pi (fun _ : Fin 8 => W.model)).filtration.realification.adaptedPolynomialFiltration
      (fun _ : Fin 4 => 1)).Group :=
  let o := NilpotentLieFiltration.piRealOrbit (fun _ : Fin 8 => W.model.filtration)
    (fun k => (W.antisymmetricBoxFactors i j k).orbit)
  ⟨⟨o.log, o.property⟩⟩

theorem antisymmetricBoxPolynomial_mono (hpq : p ≤ q) (i j : Fin W.outputDim) :
    (W.mono hpq).antisymmetricBoxPolynomial i j = W.antisymmetricBoxPolynomial i j := by
  apply NilpotentLieBCHGroup.ext
  apply Subtype.ext
  apply congrArg (fun o : (pi (fun _ : Fin 8 => W.model)).filtration.realification.PolynomialOrbit
    (fun _ : Fin 4 => 1) => o.log)
  apply congrArg (NilpotentLieFiltration.piRealOrbit (fun _ : Fin 8 => W.model.filtration))
  funext k
  fin_cases k <;> rfl

variable [TopologicalSpace (ℝ ⊗[ℚ] (Fin 8 → W.L))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] (Fin 8 → W.L))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (Fin 8 → W.L))] [T2Space (ℝ ⊗[ℚ] (Fin 8 → W.L))]

theorem antisymmetricBoxPolynomial_eq_test (hp : 0 ≤ p) (i j : Fin W.outputDim) :
    W.antisymmetricBoxPolynomial i j =
      ⟨⟨(W.antisymmetricBoxNiltest hp i j).orbit.log,
        (W.antisymmetricBoxNiltest hp i j).orbit.property⟩⟩ := rfl

theorem antisymmetricBoxNiltest_symbol (hp : 0 ≤ p) (i j : Fin W.outputDim)
    {ι : Type*} (b : Module.Basis ι ℚ (Fin 8 → W.L)) (ω : ι → ℕ)
    (hF : ∀ k, (pi (fun _ : Fin 8 => W.model)).filtration.layer k =
      Submodule.span ℚ (b '' {a | k ≤ ω a})) :
    (W.antisymmetricBoxNiltest hp i j).symbol b ω hF =
      (pi (fun _ : Fin 8 => W.model)).filtration.realPolynomialSymbolHom b ω hF
        (fun _ : Fin 4 => 1) (W.antisymmetricBoxPolynomial i j) := rfl

end Erdos3.NativeMultidegreeNilcharacter

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.MixedQuadrupleBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_native_mixed_reduction_data (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (V : NativeMultidegreeNilcharacter (fun _ : ReplicatedIndex (mixedCorrelationDegree s) => 1) p),
      Nonempty (NativeMixedReductionData V ((p + C) ^ C)) := by
  obtain ⟨a, _, htranslation⟩ := NativeMultidegreeNilcharacter.exists_mixed_translation_equivalence s
  obtain ⟨b, _, hlower⟩ := NativeMultidegreeNilcharacter.exists_mixed_remainder_expansion s
  obtain ⟨c, _, hquad⟩ := NativeMultidegreeNilcharacter.exists_mixed_parallelogram_expansion s
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + Polynomial.C a) ^ a + (X + Polynomial.C b) ^ b + (X + Polynomial.C c) ^ c + 2)
  refine ⟨C, hC, ?_⟩
  intro p V
  have hp : 0 ≤ p := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  have ha : 0 ≤ (p + a) ^ a := by positivity
  have hb : 0 ≤ (p + b) ^ b := by positivity
  have hc : 0 ≤ (p + c) ^ c := by positivity
  have hs : (p + a) ^ a + (p + b) ^ b + (p + c) ^ c + 2 ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  refine ⟨{
    budget_two := by linarith only [ha, hb, hc, hs]
    translation := (htranslation V).mono (by linarith only [hb, hc, hs])
    lower := fun h δ j => (Classical.choice (hlower V h δ j)).mono (by linarith only [ha, hc, hs])
    parallelogram := fun k => (Classical.choice (hquad V k)).mono (by linarith only [ha, hb, hs]) }⟩

end Erdos3

end

section

namespace Erdos3

theorem exists_mixed_quadruple_budget (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (V : NativeMultidegreeNilcharacter (fun _ : ReplicatedIndex (mixedCorrelationDegree s) => 1) p),
      ∃ P : ℝ, Nonempty (NativeMixedReductionData V P) ∧
        7 * P ≤ (p + C) ^ C ∧ mixedErrorPairBudget P ≤ (p + C) ^ C ∧
        mixedErrorBudget P ≤ (p + C) ^ C := by
  obtain ⟨a, _, hdata⟩ := exists_native_mixed_reduction_data s
  obtain ⟨b, _, herror⟩ := exists_mixed_error_budget
  let X : Polynomial ℕ := Polynomial.X
  let Y := (X + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (7 * Y + (Y + Polynomial.C b) ^ b)
  refine ⟨C, hC, ?_⟩
  intro p V
  have hp : 0 ≤ p := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  let P := (p + a) ^ a
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hE : 0 ≤ (P + b) ^ b := by positivity
  have hb : 7 * P + (P + b) ^ b ≤ (p + C) ^ C := by
    simpa [X, Y, P, Polynomial.eval₂_pow] using hbudget p hp
  refine ⟨P, hdata V, ?_, ?_, ?_⟩
  · linarith only [hb, hE]
  · exact (herror P hP).1.trans (by linarith only [hb, hP])
  · exact (herror P hP).2.trans (by linarith only [hb, hP])

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.MixedFixedReduction
noncomputable section
namespace OAI

section

namespace Erdos3.NativeMixedReductionData

open scoped BigOperators

variable {s : ℕ} {p P : ℝ}
  {V : NativeMultidegreeNilcharacter (fun _ : ReplicatedIndex (mixedCorrelationDegree s) => 1) p}
  (D : NativeMixedReductionData V P)

def translationCodeEquiv (k : Fin 4 → Fin V.outputDim) :
    D.TranslationCode k ≃
      (Σ a₂ : MixedExpansionIndex V, Σ a₄ : MixedExpansionIndex V,
        Fin (D.translation.selectedExpansion (k 1) a₂).count ×
          Fin (D.translation.selectedExpansion (k 3) a₄).count) where
  toFun t := ⟨t.second, t.fourth, t.secondTerm, t.fourthTerm⟩
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance translationCodeFintype (k : Fin 4 → Fin V.outputDim) :
    Fintype (D.TranslationCode k) :=
  Fintype.ofEquiv _ (D.translationCodeEquiv k).symm

def reductionCodeEquiv (k : Fin 4 → Fin V.outputDim) :
    D.ReductionCode k ≃ (Σ t : D.TranslationCode k,
      Fin (D.parallelogram (D.translationCoordinates k t)).count) where
  toFun a := ⟨a.translations, a.term⟩
  invFun a := ⟨a.1, a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance reductionCodeFintype (k : Fin 4 → Fin V.outputDim) :
    Fintype (D.ReductionCode k) :=
  Fintype.ofEquiv _ (D.reductionCodeEquiv k).symm

theorem translationCode_card (k : Fin 4 → Fin V.outputDim) :
    (Fintype.card (D.TranslationCode k) : ℝ) ≤ Real.exp (4 * P) := by
  classical
  have he := D.translation.right_dimension
  calc
    (Fintype.card (D.TranslationCode k) : ℝ) =
        ∑ a₂ : MixedExpansionIndex V, ∑ a₄ : MixedExpansionIndex V,
          ((D.translation.selectedExpansion (k 1) a₂).count : ℝ) *
            ((D.translation.selectedExpansion (k 3) a₄).count : ℝ) := by
      rw [Fintype.card_congr (D.translationCodeEquiv k)]
      simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin,
        Nat.cast_sum, Nat.cast_mul]
    _ ≤ ∑ _ : MixedExpansionIndex V, ∑ _ : MixedExpansionIndex V,
        Real.exp P * Real.exp P := by
      apply Finset.sum_le_sum
      intro a₂ _
      apply Finset.sum_le_sum
      intro a₄ _
      exact mul_le_mul (D.translation.selectedExpansion (k 1) a₂).count_bound
        (D.translation.selectedExpansion (k 3) a₄).count_bound
        (Nat.cast_nonneg _) (Real.exp_nonneg _)
    _ = (Fintype.card (MixedExpansionIndex V) : ℝ) *
        ((Fintype.card (MixedExpansionIndex V) : ℝ) * (Real.exp P * Real.exp P)) := by
      simp
    _ ≤ Real.exp P * (Real.exp P * (Real.exp P * Real.exp P)) := by
      gcongr
    _ = Real.exp (4 * P) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

theorem reductionCode_card (k : Fin 4 → Fin V.outputDim) :
    (Fintype.card (D.ReductionCode k) : ℝ) ≤ Real.exp (5 * P) := by
  classical
  calc
    (Fintype.card (D.ReductionCode k) : ℝ) =
        ∑ t : D.TranslationCode k, ((D.parallelogram (D.translationCoordinates k t)).count : ℝ) := by
      rw [Fintype.card_congr (D.reductionCodeEquiv k)]
      simp only [Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum]
    _ ≤ ∑ _ : D.TranslationCode k, Real.exp P := by
      exact Finset.sum_le_sum (fun t _ => (D.parallelogram (D.translationCoordinates k t)).count_bound)
    _ = (Fintype.card (D.TranslationCode k) : ℝ) * Real.exp P := by simp
    _ ≤ Real.exp (4 * P) * Real.exp P :=
      mul_le_mul_of_nonneg_right (D.translationCode_card k) (Real.exp_nonneg P)
    _ = Real.exp (5 * P) := by
      rw [← Real.exp_add]
      congr 1
      ring

end Erdos3.NativeMixedReductionData

end

section

namespace Erdos3.NativeMixedReductionData

open scoped BigOperators

variable {s : ℕ} {p P : ℝ}
  {V : NativeMultidegreeNilcharacter (fun _ : ReplicatedIndex (mixedCorrelationDegree s) => 1) p}
  (D : NativeMixedReductionData V P)

theorem double_translation (h₁ h₂ h₃ h₄ δ : ℤ)
    (hrel : -h₁ + h₂ + h₃ - h₄ = 0) {X : Type*} (S : Finset X) (n : X → ℤ)
    (k : Fin 4 → Fin V.outputDim) (f : X → ℂ) (q : ℝ)
    (hcorr : Real.exp (-q) ≤
      ‖𝔼 u ∈ S, f u * translatedMixedProduct V k h₁ h₂ h₃ h₄ δ (n u)‖) :
    ∃ (t : D.TranslationCode k) (c : D.LowerCode t h₂ h₄ δ),
      Real.exp (-(q + 6 * P)) ≤ ‖𝔼 u ∈ S,
        f u * D.translationGlobal k t ![h₁, h₂, h₃, n u, δ] *
          D.translationLower t h₂ h₄ δ c (n u) *
          untranslatedMixedProduct V (D.translationCoordinates k t) h₁ h₂ h₃ h₄ (n u)‖ := by
  let f₄ (u : X) := f u * star (V.eval (k 0) (fun j => correlationInput h₁ (n u) j.1)) *
    V.eval (k 1) (fun j => correlationInput h₂ (n u + δ) j.1) *
    V.eval (k 2) (fun j => correlationInput h₃ (n u) j.1)
  have hc₄ : Real.exp (-q) ≤ ‖𝔼 u ∈ S, f₄ u *
      star (V.eval (k 3) (fun j => correlationInput h₄ (n u + δ) j.1))‖ := by
    simpa only [f₄, translatedMixedProduct, fourPointProduct, mul_assoc] using hcorr
  obtain ⟨a₄, b₄, c₄, h₄'⟩ := D.translation_negative h₄ δ S n (k 3) f₄ q hc₄
  let f₂ (u : X) := f u * star (V.eval (k 0) (fun j => correlationInput h₁ (n u) j.1)) *
    V.eval (k 2) (fun j => correlationInput h₃ (n u) j.1) *
    star (D.correction h₄ δ (k 3) a₄ b₄ c₄ (n u))
  have hc₂ : Real.exp (-(q + 3 * P)) ≤ ‖𝔼 u ∈ S, f₂ u *
      V.eval (k 1) (fun j => correlationInput h₂ (n u + δ) j.1)‖ := by
    simpa only [f₄, f₂, mul_assoc, mul_left_comm, mul_comm] using h₄'
  obtain ⟨a₂, b₂, c₂, h₂'⟩ := D.translation_positive h₂ δ S n (k 1) f₂ (q + 3 * P) hc₂
  let t : D.TranslationCode k := ⟨a₂, a₄, b₂, b₄⟩
  let c : D.LowerCode t h₂ h₄ δ := ⟨c₂, c₄⟩
  refine ⟨t, c, ?_⟩
  rw [show (q + 3 * P) + 3 * P = q + 6 * P by ring] at h₂'
  have hmean : (𝔼 u ∈ S, f₂ u * D.correction h₂ δ (k 1) a₂ b₂ c₂ (n u)) =
      𝔼 u ∈ S, f u * D.translationGlobal k t ![h₁, h₂, h₃, n u, δ] *
        D.translationLower t h₂ h₄ δ c (n u) *
        untranslatedMixedProduct V (D.translationCoordinates k t) h₁ h₂ h₃ h₄ (n u) := by
    apply Finset.expect_congr rfl
    intro u _
    exact D.correction_factorization k t h₁ h₂ h₃ h₄ δ (n u) c (f u) hrel
  rwa [← hmean]

end Erdos3.NativeMixedReductionData

end

section

namespace Erdos3.NativeMixedReductionData

open scoped BigOperators

attribute [local instance] NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s : ℕ} {p P : ℝ}
  {V : NativeMultidegreeNilcharacter (fun _ : ReplicatedIndex (mixedCorrelationDegree s) => 1) p}
  (D : NativeMixedReductionData V P)

theorem reduce_quadruple (h₁ h₂ h₃ h₄ δ : ℤ)
    (hrel : -h₁ + h₂ + h₃ - h₄ = 0) {X : Type*} (S : Finset X) (n : X → ℤ)
    (k : Fin 4 → Fin V.outputDim) (f : X → ℂ) (q : ℝ)
    (hcorr : Real.exp (-q) ≤
      ‖𝔼 u ∈ S, f u * translatedMixedProduct V k h₁ h₂ h₃ h₄ δ (n u)‖) :
    ∃ (a : D.ReductionCode k) (c : D.LowerCode a.translations h₂ h₄ δ),
      Real.exp (-(q + 7 * P)) ≤ ‖𝔼 u ∈ S,
        f u * D.globalError k a ![h₁, h₂, h₃, n u, δ] *
          D.translationLower a.translations h₂ h₄ δ c (n u)‖ := by
  obtain ⟨t, c, ht⟩ := D.double_translation h₁ h₂ h₃ h₄ δ hrel S n k f q hcorr
  let g (u : X) := f u * D.translationGlobal k t ![h₁, h₂, h₃, n u, δ] *
    D.translationLower t h₂ h₄ δ c (n u)
  have hg : Real.exp (-(q + 6 * P)) ≤ ‖𝔼 u ∈ S, g u *
      mixedParallelogramProduct V (D.translationCoordinates k t) ![h₁, h₂, h₃, n u]‖ := by
    simpa only [g, untranslatedMixedProduct_eq V (D.translationCoordinates k t)
      h₁ h₂ h₃ h₄ _ hrel] using ht
  obtain ⟨j, hj⟩ := (D.parallelogram (D.translationCoordinates k t)).select_sample_product_correlation
    S (fun u => ![h₁, h₂, h₃, n u]) g hg
  refine ⟨⟨t, j⟩, c, ?_⟩
  rw [show (q + 6 * P) + P = q + 7 * P by ring] at hj
  have hglobal (u : X) : D.globalError k ⟨t, j⟩ ![h₁, h₂, h₃, n u, δ] =
      D.translationGlobal k t ![h₁, h₂, h₃, n u, δ] *
        ((D.parallelogram (D.translationCoordinates k t)).test j).eval ![h₁, h₂, h₃, n u] := rfl
  simpa only [hglobal, g, mul_assoc, mul_left_comm, mul_comm] using hj

end Erdos3.NativeMixedReductionData

end

section

namespace Erdos3.NativeMixedReductionData

open scoped BigOperators

variable {s : ℕ} {p P : ℝ}
  {V : NativeMultidegreeNilcharacter (fun _ : ReplicatedIndex (mixedCorrelationDegree s) => 1) p}
  (D : NativeMixedReductionData V P)

theorem reduce_family {I X : Type*} (H : Finset I) (hH : H.Nonempty)
    (S : I → Finset X) (n : I → X → ℤ) (h₁ h₂ h₃ h₄ δ : I → ℤ)
    (k : Fin 4 → Fin V.outputDim) (f : I → X → ℂ) (q : ℝ)
    (hrel : ∀ i ∈ H, -h₁ i + h₂ i + h₃ i - h₄ i = 0)
    (hcorr : ∀ i ∈ H, Real.exp (-q) ≤
      ‖𝔼 u ∈ S i, f i u * translatedMixedProduct V k (h₁ i) (h₂ i) (h₃ i) (h₄ i) (δ i) (n i u)‖) :
    ∃ (a : D.ReductionCode k) (Q : Finset I), Q ⊆ H ∧ Q.Nonempty ∧
      Real.exp (-(5 * P)) * (H.card : ℝ) ≤ (Q.card : ℝ) ∧
      ∀ i ∈ Q, ∃ c : D.LowerCode a.translations (h₂ i) (h₄ i) (δ i),
        Real.exp (-(q + 7 * P)) ≤ ‖𝔼 u ∈ S i,
          f i u * D.globalError k a ![h₁ i, h₂ i, h₃ i, n i u, δ i] *
            D.translationLower a.translations (h₂ i) (h₄ i) (δ i) c (n i u)‖ := by
  let rel (i : I) (_ : Unit) (a : D.ReductionCode k) : Prop :=
    ∃ c : D.LowerCode a.translations (h₂ i) (h₄ i) (δ i),
      Real.exp (-(q + 7 * P)) ≤ ‖𝔼 u ∈ S i,
        f i u * D.globalError k a ![h₁ i, h₂ i, h₃ i, n i u, δ i] *
          D.translationLower a.translations (h₂ i) (h₄ i) (δ i) c (n i u)‖
  have hchoice : ∀ i ∈ H, ∀ b, ∃ a, rel i b a := by
    intro i hi _
    exact D.reduce_quadruple (h₁ i) (h₂ i) (h₃ i) (h₄ i) (δ i) (hrel i hi)
      (S i) (n i) k (f i) q (hcorr i hi)
  obtain ⟨a, Q, hsub, hQ, hsize, hfixed⟩ :=
    exists_large_fixed_choices H hH rel hchoice (D.reductionCode_card k)
  refine ⟨a (), Q, hsub, hQ, ?_, fun i hi => hfixed i hi ()⟩
  simpa only [Fintype.card_unit, Nat.cast_one, mul_one] using hsize

end Erdos3.NativeMixedReductionData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.IntervalSplitPolynomialBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_interval_split_budget (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ K : ℝ, 0 ≤ K →
      2 * K + intervalSplitTermBudget c K ≤ (K + C) ^ C ∧
      intervalSplitLocalBudget c K ≤ (K + C) ^ C := by
  obtain ⟨a, _, ha⟩ := exists_interval_error_budget
  obtain ⟨b, _, hb⟩ := exists_mixed_error_budget
  let X : Polynomial ℕ := Polynomial.X
  let Y := (X + Polynomial.C a) ^ a
  let V := (2 * X + 2 * Y + 2 + Polynomial.C c) ^ c
  let Z := (Y + V + 2 + Polynomial.C b) ^ b
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (2 * X + V + Z)
  refine ⟨C, hC, fun K hK => ?_⟩
  have hL : 0 ≤ intervalErrorBudget K := intervalErrorBudget_nonneg hK
  have hI : 0 ≤ intervalSplitInput K := le_trans (by norm_num) (intervalSplitInput_bounds hK).1
  have hF : 0 ≤ intervalSplitTermBudget c K := by unfold intervalSplitTermBudget; positivity
  have hi : intervalSplitInput K ≤ 2 * K + 2 * (K + a) ^ a + 2 := by
    unfold intervalSplitInput
    gcongr
    exact ha K hK
  have hv : intervalSplitTermBudget c K ≤ (2 * K + 2 * (K + a) ^ a + 2 + c) ^ c := by
    unfold intervalSplitTermBudget
    gcongr
  have hm : 0 ≤ intervalErrorBudget K + intervalSplitTermBudget c K + 2 := by positivity
  have hz : intervalSplitLocalBudget c K ≤
      ((K + a) ^ a + (2 * K + 2 * (K + a) ^ a + 2 + c) ^ c + 2 + b) ^ b := by
    apply (hb _ hm).1.trans
    gcongr
    exact ha K hK
  have hZ : 0 ≤ ((K + a) ^ a + (2 * K + 2 * (K + a) ^ a + 2 + c) ^ c + 2 + b) ^ b := by
    positivity
  have hbound : 2 * K + (2 * K + 2 * (K + a) ^ a + 2 + c) ^ c +
      ((K + a) ^ a + (2 * K + 2 * (K + a) ^ a + 2 + c) ^ c + 2 + b) ^ b ≤ (K + C) ^ C := by
    simpa [X, Y, V, Z, Polynomial.eval₂_pow] using hbudget K hK
  constructor
  · linarith only [hv, hZ, hbound]
  · have hv0 : 0 ≤ (2 * K + 2 * (K + a) ^ a + 2 + c) ^ c := by positivity
    linarith only [hz, hK, hv0, hbound]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RankRelationBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_rank_relation_budget (a c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      let K := (p + a) ^ a
      let q := K + (K + c) ^ c + 2
      11 * q + 7 ≤ (p + C) ^ C ∧ mixedErrorPairBudget q ≤ (p + C) ^ C := by
  obtain ⟨b, _, hpair⟩ := exists_mixed_error_budget
  let X : Polynomial ℕ := Polynomial.X
  let Y := (X + Polynomial.C a) ^ a
  let Z := Y + (Y + Polynomial.C c) ^ c + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (11 * Z + 7 + (Z + Polynomial.C b) ^ b)
  refine ⟨C, hC, ?_⟩
  intro p hp K q
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hterm : 0 ≤ (q + b) ^ b := by positivity
  have hbound : 11 * q + 7 + (q + b) ^ b ≤ (p + C) ^ C := by
    simpa [X, Y, Z, K, q, Polynomial.eval₂_pow] using hbudget p hp
  exact ⟨by linarith only [hterm, hbound],
    (hpair q hq).1.trans (by linarith only [hq, hbound])⟩

end Erdos3

end

end OAI
end

