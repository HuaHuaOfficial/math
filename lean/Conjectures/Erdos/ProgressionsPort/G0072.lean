import Conjectures.Erdos.ProgressionsPort.G0059
import Conjectures.Erdos.ProgressionsPort.G0068

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Nilpotent.PolarizedVerticalNiltest
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.UnitVerticalObservable

open scoped TensorProduct NNReal

variable {L I σ : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype I] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {T : Subgroup D.RealGroup} {p : ℝ}
  (V : D.UnitVerticalObservable T I p)

noncomputable def coordinateCombination (i j : I) (c : ℂ) (x : D.Space) : ℂ :=
  V.observable i x + c * V.observable j x

theorem coordinateCombination_norm (i j : I) (c : ℂ) (hc : ‖c‖ ≤ 1) (x : D.Space) :
    ‖V.coordinateCombination i j c x‖ ≤ 2 := by
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  have hmul := mul_le_mul hc (V.norm j x) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  linarith [V.norm i x]

theorem coordinateCombination_lipschitz (i j : I) (c : ℂ) (hc : ‖c‖ ≤ 1) :
    letI := D.metricSpace
    LipschitzWith (2 * V.lipBound) (V.coordinateCombination i j c) := by
  let := D.metricSpace
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hi := (V.lipschitz i).dist_le_mul x y
  have hj := (V.lipschitz j).dist_le_mul x y
  rw [dist_eq_norm] at hi hj ⊢
  have he : V.coordinateCombination i j c x - V.coordinateCombination i j c y =
      (V.observable i x - V.observable i y) + c * (V.observable j x - V.observable j y) := by
    unfold coordinateCombination
    ring
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  have hm := mul_le_mul_of_nonneg_right hc (norm_nonneg (V.observable j x - V.observable j y))
  simp only [NNReal.coe_mul, NNReal.coe_ofNat]
  nlinarith

theorem coordinateCombination_vertical (i j : I) (c : ℂ) (z : D.RealGroup) (hz : z ∈ T)
    (x : D.Space) : V.coordinateCombination i j c (z • x) =
      CircleFourier.character ((realifyFunctional V.frequency z.coord : ℝ) : CircleFourier.Circle) *
        V.coordinateCombination i j c x := by
  unfold coordinateCombination
  rw [V.vertical i z hz, V.vertical j z hz]
  ring

noncomputable def combinationNiltest {w : σ → ℕ}
    (g : D.filtration.realification.PolynomialOrbit w) (i j : I) (c : ℂ) (hc : ‖c‖ ≤ 1) :
    D.Niltest w where
  orbit := g
  observable := V.coordinateCombination i j c
  normBound := 2
  lipBound := 2 * V.lipBound
  norm_le := V.coordinateCombination_norm i j c hc
  lipschitz := V.coordinateCombination_lipschitz i j c hc

theorem combinationNiltest_complexity {w : σ → ℕ}
    (g : D.filtration.realification.PolynomialOrbit w) (i j : I) (c : ℂ) (hc : ‖c‖ ≤ 1)
    (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p) :
    (V.combinationNiltest g i j c hc).ComplexityLE (p + 5) := by
  refine ⟨hD.mono D (by linarith), ?_⟩
  change Real.log (2 + (2 : ℝ) + ((2 * V.lipBound : ℝ≥0) : ℝ)) ≤ p + 5
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  simp only [NNReal.coe_mul, NNReal.coe_ofNat]
  calc
    _ ≤ 6 * Real.exp p := by nlinarith [V.lip_bound, Real.one_le_exp hp]
    _ ≤ Real.exp 5 * Real.exp p := mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (5 : ℝ)]) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add, add_comm]

end Erdos3.RationalFilteredNilmanifold.UnitVerticalObservable

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.NativeMultidegreeNiltest
noncomputable section
namespace OAI

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff

variable {σ τ : Type*} [Fintype σ] {bound : σ → ℕ} {p : ℝ}
  (W : NativeMultidegreeNilcharacter bound p)

noncomputable def component (i : Fin W.outputDim) : W.model.Niltest (fun _ : σ => 1) where
  orbit := W.multi.orbitToOrdinary W.orbit
  observable := W.vertical.observable i
  normBound := 1
  lipBound := W.vertical.lipBound
  norm_le := W.vertical.norm i
  lipschitz := W.vertical.lipschitz i

theorem component_eval (i : Fin W.outputDim) (x : σ → ℤ) : (W.component i).eval x = W.eval i x := by
  exact congrArg (fun z : W.model.RealGroup => W.vertical.observable i (QuotientGroup.mk z))
    (W.multi.orbitToOrdinary_eval W.orbit x)

theorem component_complexity (i : Fin W.outputDim) : (W.component i).ComplexityLE (p + 4) := by
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  refine ⟨W.complexity.1.mono W.model (by linarith), ?_⟩
  change Real.log (2 + (1 : ℝ) + (W.vertical.lipBound : ℝ)) ≤ p + 4
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  calc
    _ ≤ 4 * Real.exp p := by linarith [W.vertical.lip_bound, Real.one_le_exp hp]
    _ ≤ Real.exp 4 * Real.exp p := mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (4 : ℝ)]) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add, add_comm]

theorem exists_affine_niltest [Fintype τ] (i : Fin W.outputDim) (A : σ → τ → ℤ) (b : σ → ℤ) :
    ∃ T : W.model.Niltest (fun _ : τ => 1), T.normBound = 1 ∧ T.ComplexityLE (p + 4) ∧
      ∀ x, T.eval x = W.eval i (integerAffineMap A b x) := by
  refine ⟨(W.component i).affinePullback A b, rfl, W.component_complexity i, ?_⟩
  intro x
  rw [RationalFilteredNilmanifold.Niltest.eval_affinePullback, W.component_eval]

theorem exists_linear_niltest [Fintype τ] (i : Fin W.outputDim) (f : σ → ((τ → ℤ) →+ ℤ)) :
    ∃ T : W.model.Niltest (fun _ : τ => 1), T.normBound = 1 ∧ T.ComplexityLE (p + 4) ∧
      ∀ x, T.eval x = W.eval i (fun j => f j x) := by
  refine ⟨(W.component i).linearPullbackHom f, rfl, W.component_complexity i, ?_⟩
  intro x
  rw [RationalFilteredNilmanifold.Niltest.eval_linearPullbackHom, W.component_eval]

end Erdos3.NativeMultidegreeNilcharacter

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.StepOneSymbolLinearPart
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial CircleFourier
open scoped TensorProduct BigOperators

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

noncomputable def stepOneFrequencyKernel (F : NilpotentLieFiltration L 1) (η : L →ₗ[ℚ] ℚ) :
    LieSubalgebra ℚ L :=
  { LinearMap.ker η with
    lie_mem' := fun {a b} _ _ => by
      change η ⁅a, b⁆ = 0
      rw [F.stepOne_lie_eq_zero, map_zero] }

theorem mem_real_stepOneFrequencyKernel (F : NilpotentLieFiltration L 1) (η : L →ₗ[ℚ] ℚ)
    (x : ℝ ⊗[ℚ] L) :
    x ∈ realificationLieSubalgebra (F.stepOneFrequencyKernel η) ↔ realifyFunctional η x = 0 :=
  mem_realified_frequency_kernel_iff η x

theorem exists_stepOne_linear_splitting {σ ι : Type*} [Fintype σ] [DecidableEq σ]
    (F : NilpotentLieFiltration L 1) (b : Basis ι ℚ L)
    (η : L →ₗ[ℚ] ℚ) {H : ℕ} (hH : 1 ≤ H)
    (hheight : ∀ i, RationalHeightLE (η (b i)) H)
    (T : σ → ℕ) (hT : ∀ i, 0 < T i) (a : σ → ℝ ⊗[ℚ] L)
    {δ : ℝ} (hδ : 0 < δ)
    (hbias : δ ≤ ‖linearPhaseMean T (fun i => (realifyFunctional η (a i) : CircleFourier.Circle))‖) :
    ∃ (m : ℕ) (E P R : (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group),
      0 < m ∧ m ≤ H ∧ E * P * R = F.realification.linearPolynomialGroup a ∧
      F.PolynomialSlowBound b (fun _ => 1) (fun i => (T i : ℝ)) ((H : ℝ) / (2 * δ)) E ∧
      F.PolynomialRationalGrid b (fun _ => 1) m R ∧
      (∀ t : σ → ℝ, eval₂ t (P.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) ∈
        realificationLieSubalgebra (F.stepOneFrequencyKernel η)) ∧
      coefficients (P.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 := by
  obtain ⟨m, e, p, r, hm, hmH, hsum, hp, he, hr⟩ :=
    exists_linear_frequency_splitting b η hH hheight T hT a hδ hbias
  let E := F.realification.linearPolynomialGroup e
  let P := F.realification.linearPolynomialGroup p
  let R := F.realification.linearPolynomialGroup r
  refine ⟨m, E, P, R, hm, hmH, ?_, ?_, F.polynomialRationalGrid_linear b m r hr, ?_, ?_⟩
  · apply NilpotentLieBCHGroup.ext
    rw [(F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).stepOne_coord_mul,
      (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).stepOne_coord_mul]
    apply Subtype.ext
    change linearPolynomial e + linearPolynomial p + linearPolynomial r = linearPolynomial a
    rw [← map_add, ← map_add]
    congr 1
    funext i
    exact hsum i
  · apply F.polynomialSlowBound_linear b (fun i => (T i : ℝ)) (fun i => Nat.cast_pos.mpr (hT i))
      (div_nonneg (Nat.cast_nonneg H) (by positivity))
    intro i j
    apply (he i j).trans_eq
    field_simp
  · intro t
    rw [F.mem_real_stepOneFrequencyKernel]
    change realifyFunctional η (eval₂ t (linearPolynomial p)) = 0
    simp only [eval₂_linearPolynomial, map_sum, map_smul, hp, smul_zero, Finset.sum_const_zero]
  · exact coefficients_linearPolynomial_zero p

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {ι L : Type*} [LieRing L] [LieAlgebra ℚ L]
  (F : NilpotentLieFiltration L 1) (b : Basis ι ℚ L)

theorem stepOne_basis_layers (j : ℕ) :
    F.layer j = Submodule.span ℚ (b '' {i | j ≤ (fun _ : ι => 1) i}) := by
  by_cases hj : j ≤ 1
  · have htop : F.layer j = ⊤ := top_unique (F.one_eq_top ▸ F.antitone hj)
    simpa only [hj, Set.ofPred_true, Set.image_univ, b.span_eq] using htop
  · have hbot : F.layer j = ⊥ := bot_unique ((F.antitone (by omega : 2 ≤ j)).trans F.terminal.le)
    simpa only [hj, Set.ofPred_false, Set.image_empty, Submodule.span_empty] using hbot

variable (ω : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

include F b hlayers in
theorem stepOne_basis_weight (i : ι) : ω i = 1 := by
  have hpos := F.adaptedBasis_weight_pos b ω hlayers i
  have hle := F.adaptedBasis_weight_le_step b ω hlayers i
  omega

noncomputable def stepOneGradedEquiv : L ≃ₗ⁅ℚ⁆ F.AssociatedGraded :=
  { b.repr.trans (F.associatedGradedBasis b ω hlayers).repr.symm with
  map_lie' {x y} := by
    rw [F.stepOne_lie_eq_zero, F.associatedGradedFiltration.stepOne_lie_eq_zero]
    exact map_zero (b.repr.trans (F.associatedGradedBasis b ω hlayers).repr.symm) }

@[simp] theorem stepOneGradedEquiv_coordinate (x : L) (i : ι) :
    (F.associatedGradedBasis b ω hlayers).repr (F.stepOneGradedEquiv b ω hlayers x) i =
      b.repr x i := by
  change (F.associatedGradedBasis b ω hlayers).repr
    ((F.associatedGradedBasis b ω hlayers).repr.symm (b.repr x)) i = _
  rw [LinearEquiv.apply_symm_apply]

theorem stepOne_gradedPieceProjection (j : ℕ) (x : L) :
    F.gradedPieceProjection b ω hlayers j x =
      if j = 1 then F.stepOneGradedEquiv b ω hlayers x else 0 := by
  classical
  apply (F.associatedGradedBasis b ω hlayers).repr.injective
  ext i
  rw [F.gradedPieceProjection_coordinate, F.stepOne_basis_weight b ω hlayers i]
  by_cases hj : j = 1
  · simp only [hj, ite_true, F.stepOneGradedEquiv_coordinate]
  · simp only [hj, Ne.symm hj, ite_false, map_zero, Finsupp.zero_apply]

theorem stepOne_graded_submodule (U : Submodule ℚ F.AssociatedGraded) :
    BasisGradedSubmodule (F.associatedGradedBasis b ω hlayers) ω U := by
  intro j x hx
  have he : basisGradeProjection (F.associatedGradedBasis b ω hlayers) ω j x =
      if j = 1 then x else 0 := by
    classical
    apply (F.associatedGradedBasis b ω hlayers).repr.injective
    ext i
    rw [basisGradeProjection_repr, F.stepOne_basis_weight b ω hlayers i]
    by_cases hj : j = 1
    · simp only [hj, ite_true]
    · simp only [hj, Ne.symm hj, ite_false, map_zero, Finsupp.zero_apply]
  rw [he]
  split_ifs
  · exact hx
  · exact U.zero_mem

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  (F : NilpotentLieFiltration L 1)

theorem stepOne_symbol_linearPart (p : F.adaptedLieSubalgebra (fun _ : σ => 1)) :
    F.polynomialSymbolMap (fun _ => 1)
      (F.linearPolynomialGroup (fun i => coefficients p.val (Finsupp.single i 1))).coord =
      F.polynomialSymbolMap (fun _ => 1) p := by
  have hp : DegreeLE (fun _ : σ => 1) 1 p.val :=
    F.adapted_degreeLE _ ((F.mem_adaptedSubmodule _ _).mp p.property)
  have he : F.adaptedConstant (fun _ : σ => 1) (coefficients p.val 0) +
      (F.linearPolynomialGroup (fun i => coefficients p.val (Finsupp.single i 1))).coord = p := by
    apply Subtype.ext
    exact (eq_affine_of_degreeLE_one p.val hp).symm
  calc
    _ = F.polynomialSymbolMap (fun _ : σ => 1)
        (F.adaptedConstant (fun _ : σ => 1) (coefficients p.val 0) +
          (F.linearPolynomialGroup (fun i => coefficients p.val (Finsupp.single i 1))).coord) := by
      rw [map_add, F.polynomialSymbolMap_constant, zero_add]
    _ = _ := congrArg (F.polynomialSymbolMap (fun _ : σ => 1)) he

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeBoundedSubalgebraRepresentatives
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct BigOperators

theorem exists_native_subalgebra_rational_representatives (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {κ L : Type*} [Fintype κ] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d) (K : LieSubalgebra ℚ L)
      (bk : Basis κ ℚ K) (l H : ℕ) (p : ℝ),
      0 ≤ p → D.GeometryComplexityLE p → (Fintype.card κ : ℝ) ≤ p →
      0 < l →
      scaledIntegerGrid l ⊆ bchSubgroupCoordinates bk
        (D.lattice.comap (map (hnil := lie_subalgebra_lowerCentralSeries_eq_bot
          D.filtration.lowerCentralSeries_eq_bot K) K.incl)) →
      (∀ i j k, RationalHeightLE (lieStructureConstants bk i j k) H) →
      (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      (∀ i j, |(D.basis.repr (bk j : L) i : ℝ)| ≤ Real.exp p) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∀ g : D.RealGroup, g ∈ realificationSubgroup (hnil := D.filtration.lowerCentralSeries_eq_bot) K →
          (D.basis.baseChange ℝ).equivFun g.coord ∈ realDenominatorGrid q →
          ∃ r : D.RealGroup, r ∈ realificationSubgroup (hnil := D.filtration.lowerCentralSeries_eq_bot) K ∧
            (∀ i, |(D.basis.baseChange ℝ).repr r.coord i| ≤ Real.exp ((p + C) ^ C)) ∧
            (D.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid m ∧
            ∃ γ ∈ D.realLattice, g = r * γ := by
  obtain ⟨a, _, hrep⟩ := exists_realification_representatives_exp_bound s
  obtain ⟨b, _, hclosure⟩ := exists_real_bch_rational_closure s
  let X : Polynomial ℕ := Polynomial.X
  let P := (X + Polynomial.C a) ^ a + 2 * X + (2 * X + 1 + Polynomial.C b) ^ b
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro κ L _ _ _ _ _ _ _ d D K bk l H p hp hD hκ hl hinner hc hH hlp hentries q hq hqp
  classical
  let t := 2 * p + 1
  have ht : 0 ≤ t := by dsimp [t]; positivity
  let H0 := ⌈Real.exp p⌉₊
  have hH0 : (H0 : ℝ) ≤ Real.exp t := (ceil_exp_le_exp_add_one hp).trans
    (Real.exp_le_exp.mpr (by dsimp [t]; linarith))
  have hd : (Fintype.card (Fin d) : ℝ) ≤ t := by
    simpa only [Fintype.card_fin] using hD.1.trans (show p ≤ t by dsimp [t]; linarith)
  have hc0 : ∀ i j k, RationalHeightLE (lieStructureConstants D.basis i j k) H0 :=
    fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k)
  have hprod : ((q * D.grid : ℕ) : ℝ) ≤ Real.exp t := by
    rw [Nat.cast_mul]
    calc
      _ ≤ Real.exp p * Real.exp p := mul_le_mul hqp hD.2.1 (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (2 * p) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by dsimp [t]; linarith)
  obtain ⟨m, hm, hmb, _, hmul, _⟩ := hclosure D.basis H0 t
    D.filtration.lowerCentralSeries_eq_bot ht hd hH0 hc0 (q * D.grid)
    (Nat.mul_pos hq D.grid_pos) hprod
  have hsum : (p + a) ^ a + 2 * p + (t + b) ^ b ≤ (p + C) ^ C := by
    simpa [P, X, t, Polynomial.eval₂_pow] using hbudget p hp
  have haC : (p + a) ^ a + 2 * p ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (pow_nonneg (add_nonneg ht (Nat.cast_nonneg b)) _)).trans hsum
  have hbC : (t + b) ^ b ≤ (p + C) ^ C :=
    (le_add_of_nonneg_left (by positivity : 0 ≤ (p + a) ^ a + 2 * p)).trans hsum
  refine ⟨m, hm, hmb.trans (Real.exp_le_exp.mpr hbC), ?_⟩
  intro g hgK hg
  let := moduleTopology ℝ (ℝ ⊗[ℚ] K)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] K) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let hnilK := lie_subalgebra_lowerCentralSeries_eq_bot D.filtration.lowerCentralSeries_eq_bot K
  let f := realificationMap (hnil := hnilK) (hM := D.filtration.lowerCentralSeries_eq_bot) K.incl
  obtain ⟨gK, hgK⟩ := (show g ∈ f.range from by
    rwa [realificationMap_incl_range])
  obtain ⟨rK, hrK, γK, hγK, hfac⟩ := hrep bk hnilK
    (D.lattice.comap (map K.incl)) l H p hl hinner hc hp hκ hH hlp gK
  have hγ : f γK ∈ D.realLattice := by
    change γK ∈ D.realLattice.comap f
    dsimp only [realLattice, f]
    rw [realification_subgroup_comap_incl]
    exact hγK
  have heq : g = f rK * f γK := by rw [← hgK, hfac, map_mul]
  refine ⟨f rK, realificationMap_incl_mem K rK, ?_, ?_, f γK, hγ, heq⟩
  · intro i
    change |(D.basis.baseChange ℝ).repr (K.incl.toLinearMap.baseChange ℝ rK.coord) i| ≤ _
    rw [scalarExtension_coordinate_sum D.basis bk K.incl.toLinearMap rK.coord i]
    calc
      _ ≤ ∑ j, |(bk.baseChange ℝ).repr rK.coord j * (D.basis.repr (K.incl (bk j)) i : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : κ, Real.exp ((p + a) ^ a) * Real.exp p := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (hrK j) (hentries i j) (abs_nonneg _) (Real.exp_pos _).le
      _ = (Fintype.card κ : ℝ) * (Real.exp ((p + a) ^ a) * Real.exp p) := by simp
      _ ≤ Real.exp p * (Real.exp ((p + a) ^ a) * Real.exp p) := by
        exact mul_le_mul_of_nonneg_right (hκ.trans (by linarith [Real.add_one_le_exp p])) (by positivity)
      _ = Real.exp ((p + a) ^ a + 2 * p) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := Real.exp_le_exp.mpr haC
  · have hγgrid := realification_subgroup_grid D.basis D.lattice D.grid D.outer_grid
      (f γK)⁻¹ (D.realLattice.inv_mem hγ)
    have h := hmul g (f γK)⁻¹
      (realDenominatorGrid_subset_of_dvd hq (dvd_mul_right q D.grid) hg)
      (realDenominatorGrid_subset_of_dvd D.grid_pos (dvd_mul_left D.grid q) hγgrid)
    simpa only [heq, mul_inv_cancel_right] using h

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct

theorem exists_native_bounded_subalgebra_representatives (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {κ L : Type*} [Fintype κ] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d) (K : LieSubalgebra ℚ L)
      (bk : Basis κ ℚ K) (p : ℝ),
      0 ≤ p → D.GeometryComplexityLE p → (Fintype.card κ : ℝ) ≤ p →
      (∀ i j, rationalLogHeight (D.basis.repr (bk j : L) i) ≤ p) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∀ g : D.RealGroup,
          g ∈ realificationSubgroup (hnil := D.filtration.lowerCentralSeries_eq_bot) K →
          (D.basis.baseChange ℝ).equivFun g.coord ∈ realDenominatorGrid q →
          ∃ r : D.RealGroup,
            r ∈ realificationSubgroup (hnil := D.filtration.lowerCentralSeries_eq_bot) K ∧
            (∀ i, |(D.basis.baseChange ℝ).repr r.coord i| ≤ Real.exp ((p + C) ^ C)) ∧
            (D.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid m ∧
            ∃ γ ∈ D.realLattice, g = r * γ := by
  obtain ⟨a, _, hrep⟩ := exists_native_subalgebra_rational_representatives s
  let P : Polynomial ℕ := ((Polynomial.X + 3) ^ 12 + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro κ L _ _ _ _ _ _ _ d D K bk p hp hD hκ hinc q hq hqp
  classical
  let H := ⌈Real.exp p⌉₊
  let p0 := p + 1
  let t := lieSubalgebraRepresentativeParameter p0
  have hp0 : 0 ≤ p0 := by dsimp [p0]; positivity
  have hpt : p ≤ t := (show p ≤ p0 by dsimp [p0]; linarith).trans
    (le_power_budget hp0 (by decide : 1 ≤ 12))
  have ht : 0 ≤ t := (lieSubalgebraRepresentativeParameter_pos hp0).le
  have hd0 : (Fintype.card (Fin d) : ℝ) ≤ p0 := by
    simpa only [Fintype.card_fin] using hD.1.trans (show p ≤ p0 by dsimp [p0]; linarith)
  have hκ0 : (Fintype.card κ : ℝ) ≤ p0 := hκ.trans (by dsimp [p0]; linarith)
  have hH : (H : ℝ) ≤ Real.exp p0 := ceil_exp_le_exp_add_one hp
  have hc : ∀ i j k, RationalHeightLE (lieStructureConstants D.basis i j k) H :=
    fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k)
  have hincH : ∀ i j, RationalHeightLE (D.basis.repr (bk j : L) i) H :=
    fun i j => rationalHeightLE_ceil_exp (hinc i j)
  let HC := lieSubalgebraRepresentativeHeight (Fintype.card (Fin d)) (Fintype.card κ) H
  have hHC : (HC : ℝ) ≤ Real.exp t :=
    lieSubalgebraRepresentativeHeight_le_exp_parameter _ _ _ hp0 hd0 hκ0 hH
  have hcK : ∀ i j k, RationalHeightLE (lieStructureConstants bk i j k) HC :=
    lieSubalgebraRepresentative_bracket_height D.basis K bk (one_le_ceil_exp p) hc hincH
  let A : Matrix (Fin d) κ ℚ := fun i j => D.basis.repr (bk j : L) i
  let qI := matrixDenominator A
  have hqI : 0 < qI := matrixDenominator_pos A
  have hcolumns : ∀ j, D.basis.equivFun (bk j : L) ∈ denominatorGrid qI := by
    intro j
    refine ⟨fun i => clearedMatrix A i j, fun i => ?_⟩
    exact (congrFun (congrFun (clearedMatrix_cast A) i) j).symm
  have hqIb : (qI : ℝ) ≤ Real.exp ((p0 + 2) ^ 3) := by
    apply matrixDenominator_le_exp_power A hp0 1 hd0 hκ0
    intro i j
    exact ((Nat.cast_le.mpr (hincH i j).2).trans hH).trans
      (Real.exp_le_exp.mpr (le_power_budget hp0 (by decide : 1 ≤ 1)))
  have hlb : ((D.grid * qI : ℕ) : ℝ) ≤ Real.exp t := by
    rw [Nat.cast_mul]
    calc
      _ ≤ Real.exp p0 * Real.exp ((p0 + 2) ^ 3) :=
        mul_le_mul (hD.2.1.trans (Real.exp_le_exp.mpr (by dsimp [p0]; linarith)))
          hqIb (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (p0 + (p0 + 2) ^ 3) := (Real.exp_add _ _).symm
      _ ≤ Real.exp ((p0 + 2) ^ 4) := by
        apply Real.exp_le_exp.mpr
        have hpow := le_power_budget hp0 (by decide : 1 ≤ 3)
        have hnon : 0 ≤ (p0 + 2) ^ 3 := by positivity
        rw [pow_succ]
        nlinarith
      _ ≤ _ := Real.exp_le_exp.mpr
        (pow_le_pow_right₀ (by linarith : 1 ≤ p0 + 2) (by decide : 4 ≤ 12))
  have hinner := lieSubalgebra_comap_inner_grid_of_columns K bk D.basis D.lattice
    D.grid qI D.inner_grid hcolumns
  obtain ⟨m, hm, hmb, hreps⟩ := hrep D K bk (D.grid * qI) HC t ht (GeometryComplexityLE.mono D hD hpt)
    (hκ.trans hpt) (Nat.mul_pos D.grid_pos hqI) hinner hcK hHC hlb
    (fun i j => ((hincH i j).abs_real_le.trans hH).trans
      (Real.exp_le_exp.mpr (le_power_budget hp0 (by decide : 1 ≤ 12))))
    q hq (hqp.trans (Real.exp_le_exp.mpr hpt))
  have hb : (t + a) ^ a ≤ (p + C) ^ C := by
    simpa [P, t, lieSubalgebraRepresentativeParameter, p0, Polynomial.eval₂_pow, add_assoc, show (1 : ℝ) + 2 = 3 by norm_num]
      using hbudget p hp
  refine ⟨m, hm, hmb.trans (Real.exp_le_exp.mpr hb), ?_⟩
  intro g hgK hg
  obtain ⟨r, hrK, hr, hrgrid, γ, hγ, hfac⟩ := hreps g hgK hg
  exact ⟨r, hrK, fun i => (hr i).trans (Real.exp_le_exp.mpr hb), hrgrid, γ, hγ, hfac⟩

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.StepOneGradedKernel
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L]
  (F : NilpotentLieFiltration L 1) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

noncomputable def stepOneGradedFrequency (η : L →ₗ[ℚ] ℚ) : F.AssociatedGraded →ₗ[ℚ] ℚ :=
  η.comp (F.stepOneGradedEquiv b ω hlayers).symm.toLinearEquiv.toLinearMap

@[simp] theorem stepOneGradedFrequency_equiv (η : L →ₗ[ℚ] ℚ) (x : L) :
    F.stepOneGradedFrequency b ω hlayers η (F.stepOneGradedEquiv b ω hlayers x) = η x := by
  change η ((F.stepOneGradedEquiv b ω hlayers).symm (F.stepOneGradedEquiv b ω hlayers x)) = _
  rw [LieEquiv.symm_apply_apply]

noncomputable def stepOneGradedKernel (η : L →ₗ[ℚ] ℚ) : LieSubalgebra ℚ F.AssociatedGraded :=
  F.associatedGradedFiltration.stepOneFrequencyKernel (F.stepOneGradedFrequency b ω hlayers η)

theorem mem_stepOneGradedKernel (η : L →ₗ[ℚ] ℚ) (x : F.AssociatedGraded) :
    x ∈ F.stepOneGradedKernel b ω hlayers η ↔ F.stepOneGradedFrequency b ω hlayers η x = 0 := Iff.rfl

theorem stepOneGradedKernel_span {κ : Type*} (η : L →ₗ[ℚ] ℚ) (v : κ → L)
    (hv : Submodule.span ℚ (Set.range v) = (F.stepOneFrequencyKernel η).toSubmodule) :
    Submodule.span ℚ (Set.range (fun i => F.stepOneGradedEquiv b ω hlayers (v i))) =
      (F.stepOneGradedKernel b ω hlayers η).toSubmodule := by
  have hmap : (F.stepOneFrequencyKernel η).toSubmodule.map
      (F.stepOneGradedEquiv b ω hlayers).toLinearEquiv.toLinearMap =
      (F.stepOneGradedKernel b ω hlayers η).toSubmodule := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change F.stepOneGradedFrequency b ω hlayers η (F.stepOneGradedEquiv b ω hlayers x) = 0
      rw [F.stepOneGradedFrequency_equiv]
      exact hx
    · intro hy
      refine ⟨(F.stepOneGradedEquiv b ω hlayers).symm y, hy, ?_⟩
      exact (F.stepOneGradedEquiv b ω hlayers).apply_symm_apply y
  calc
    _ = (Submodule.span ℚ (Set.range v)).map
        (F.stepOneGradedEquiv b ω hlayers).toLinearEquiv.toLinearMap := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    _ = _ := by rw [hv, hmap]

theorem stepOne_gradedPieceProjection_mem_kernel (η : L →ₗ[ℚ] ℚ) (j : ℕ)
    {x : L} (hx : x ∈ F.stepOneFrequencyKernel η) :
    F.gradedPieceProjection b ω hlayers j x ∈ F.stepOneGradedKernel b ω hlayers η := by
  rw [F.stepOne_gradedPieceProjection]
  split_ifs
  · change F.stepOneGradedFrequency b ω hlayers η (F.stepOneGradedEquiv b ω hlayers x) = 0
    rw [F.stepOneGradedFrequency_equiv]
    exact hx
  · exact (F.stepOneGradedKernel b ω hlayers η).zero_mem

theorem stepOne_symbol_values_in_gradedKernel (η : L →ₗ[ℚ] ℚ)
    (w : σ → ℕ) (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hp : ∀ t : σ → ℝ, eval₂ t p ∈ realificationLieSubalgebra (F.stepOneFrequencyKernel η)) :
    ∀ t : σ → ℝ, eval₂ t (F.realGradedSymbolPolynomial b ω hlayers w
      (F.realSymbolOfPolynomial b ω hlayers w p)) ∈
        realificationLieSubalgebra (F.stepOneGradedKernel b ω hlayers η) := by
  have hc := (eval₂_mem_iff_coefficients
    (realificationLieSubalgebra (F.stepOneFrequencyKernel η)).toSubmodule p).mp hp
  apply (eval₂_mem_iff_coefficients
    (realificationLieSubalgebra (F.stepOneGradedKernel b ω hlayers η)).toSubmodule _).mpr
  intro α
  rw [F.realGradedSymbolPolynomial_coefficient_of_polynomial]
  exact baseChange_mem_of_mapsTo (F.stepOneFrequencyKernel η).toSubmodule
    (F.stepOneGradedKernel b ω hlayers η).toSubmodule
    (F.gradedPieceProjection b ω hlayers (Finsupp.weight w α))
    (fun _ hx => F.stepOne_gradedPieceProjection_mem_kernel b ω hlayers η _ hx) (hc α)

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeLocalPivotVerticalPartners
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem exp_scaled_norm_le_one {b : ℝ} {z : ℂ} (hz : ‖z‖ ≤ Real.exp b) :
    ‖(Real.exp (-b) : ℂ) * z‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-b) * Real.exp b := mul_le_mul_of_nonneg_left hz (Real.exp_nonneg _)
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

theorem finite_double_normalization {X : Type*} (S : Finset X) (f g : X → ℂ) (b : ℝ)
    (hcorr : Real.exp (-b) ≤ ‖𝔼 x ∈ S, f x * g x‖) :
    Real.exp (-(3 * b)) ≤ ‖𝔼 x ∈ S,
      ((Real.exp (-b) : ℂ) * f x) * ((Real.exp (-b) : ℂ) * g x)‖ := by
  have hmean : (𝔼 x ∈ S, ((Real.exp (-b) : ℂ) * f x) * ((Real.exp (-b) : ℂ) * g x)) =
      ((Real.exp (-b) : ℂ) * (Real.exp (-b) : ℂ)) * (𝔼 x ∈ S, f x * g x) := by
    rw [Finset.mul_expect]
    apply Finset.expect_congr rfl
    intro x _
    ring
  rw [hmean, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (-(3 * b)) = (Real.exp (-b) * Real.exp (-b)) * Real.exp (-b) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcorr (by positivity)

theorem finite_remove_normalization {X : Type*} (S : Finset X) (f g : X → ℂ)
    {b rho : ℝ} (hb : 0 ≤ b)
    (hcorr : rho ≤ ‖𝔼 x ∈ S, ((Real.exp (-b) : ℂ) * f x) * g x‖) :
    rho ≤ ‖𝔼 x ∈ S, f x * g x‖ := by
  have hmean : (𝔼 x ∈ S, ((Real.exp (-b) : ℂ) * f x) * g x) =
      (Real.exp (-b) : ℂ) * (𝔼 x ∈ S, f x * g x) := by
    rw [Finset.mul_expect]
    apply Finset.expect_congr rfl
    intro x _
    ring
  rw [hmean, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at hcorr
  exact hcorr.trans (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb)))

end Erdos3

end

section

namespace Erdos3

open CircleFourier
open scoped TensorProduct BigOperators

private theorem weighted_fixed_choices {Ω K : Type*} {I : K → Type*}
    [Fintype Ω] [Fintype K] [∀ k, Fintype (I k)]
    (outer : FiniteProbabilityWeights Ω) (H : Finset Ω) (hH : 0 < outer.mass H)
    (rel : ∀ (_ : Ω) (k : K), I k → Prop)
    (hex : ∀ a ∈ H, ∀ k, ∃ i, rel a k i) {b : ℝ}
    (hcard : ∀ k, (Fintype.card (I k) : ℝ) ≤ Real.exp b) :
    ∃ (choice : ∀ k, I k) (S : Finset Ω), S ⊆ H ∧ 0 < outer.mass S ∧
      Real.exp (-b * Fintype.card K) * outer.mass H ≤ outer.mass S ∧
      ∀ a ∈ S, ∀ k, rel a k (choice k) := by
  classical
  have hHne : H.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he] at hH
    simp only [FiniteProbabilityWeights.mass, Finset.sum_empty, lt_self_iff_false] at hH
  obtain ⟨a0, ha0⟩ := hHne
  let : ∀ k, Nonempty (I k) := fun k => ⟨(hex a0 ha0 k).choose⟩
  let code : Ω → ∀ k, I k := fun a k =>
    if ha : a ∈ H then (hex a ha k).choose else (hex a0 ha0 k).choose
  have hcode (a : Ω) (ha : a ∈ H) (k : K) : rel a k (code a k) := by
    simpa only [code, dite_eq_left ha] using (hex a ha k).choose_spec
  have hc : (Fintype.card (∀ k, I k) : ℝ) ≤ Real.exp (b * Fintype.card K) := by
    rw [Fintype.card_pi, Nat.cast_prod]
    calc
      _ ≤ ∏ _k : K, Real.exp b :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun k _ => hcard k)
      _ = (Real.exp b) ^ Fintype.card K := by simp
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  obtain ⟨choice, hchoice⟩ := outer.exists_code_fiber_mass H code
  let S := H.filter (fun a => code a = choice)
  have hmass : Real.exp (-b * Fintype.card K) * outer.mass H ≤ outer.mass S := by
    calc
      _ = outer.mass H / Real.exp (b * Fintype.card K) := by
        rw [show -b * (Fintype.card K : ℝ) = -(b * Fintype.card K) by ring,
          Real.exp_neg, div_eq_mul_inv, mul_comm]
      _ ≤ outer.mass H / Fintype.card (∀ k, I k) :=
        div_le_div_of_nonneg_left hH.le (by positivity) hc
      _ ≤ _ := hchoice
      _ = outer.mass S := by
        congr 1
        ext a
        simp only [S, Finset.mem_filter]
  refine ⟨choice, S, Finset.filter_subset _ _, (mul_pos (Real.exp_pos _) hH).trans_le hmass,
    hmass, ?_⟩
  intro a ha k
  obtain ⟨haH, he⟩ := Finset.mem_filter.mp ha
  rw [← he]
  exact hcode a haH k

theorem exists_weighted_native_vertical_partners
    {Ω K T σ : Type*} [Fintype Ω] [Fintype K] {L : K → Type*}
    [∀ k, LieRing (L k)] [∀ k, LieAlgebra ℚ (L k)] {s : ℕ} {d : K → ℕ}
    [∀ k, TopologicalSpace (ℝ ⊗[ℚ] L k)] [∀ k, IsTopologicalAddGroup (ℝ ⊗[ℚ] L k)]
    [∀ k, ContinuousSMul ℝ (ℝ ⊗[ℚ] L k)] [∀ k, T2Space (ℝ ⊗[ℚ] L k)]
    (D : ∀ k, RationalFilteredNilmanifold (L k) s (d k)) {w : σ → ℕ}
    (Q : ∀ k, (D k).Niltest w)
    (outer : FiniteProbabilityWeights Ω) (H : Finset Ω) (hH : 0 < outer.mass H)
    (S : Ω → K → Finset T) (point : Ω → T → σ → ℤ)
    (weight : Ω → K → T → ℂ) {p q delta : ℝ}
    (hq : 0 ≤ q) (hpq : p ≤ q) (hdelta : 0 < delta)
    (hprecision : (delta / 2)⁻¹ ≤ Real.exp q)
    (hQ : ∀ k, (Q k).ComplexityLE p) (hcap : ∀ k, ((Q k).normBound : ℝ) ≤ 1)
    (hS : ∀ a ∈ H, ∀ k, (S a k).Nonempty)
    (hweight : ∀ a ∈ H, ∀ k t, t ∈ S a k → ‖weight a k t‖ ≤ 1)
    (hcorr : ∀ a ∈ H, ∀ k, delta ≤
      ‖𝔼 t ∈ S a k, weight a k t * (Q k).eval (point a t)‖) :
    ∃ (freq : ∀ k, L k →ₗ[ℚ] ℚ) (V : ∀ k, (D k).Niltest w) (retained : Finset Ω),
      retained ⊆ H ∧ 0 < outer.mass retained ∧
      Real.exp (-verticalDecompositionBudget q * Fintype.card K) * outer.mass H ≤
        outer.mass retained ∧
      (∀ k, (V k).ComplexityLE p ∧ (V k).orbit = (Q k).orbit ∧
        (V k).normBound = (Q k).normBound ∧ (V k).lipBound = (Q k).lipBound ∧
        ((V k).normBound : ℝ) ≤ 1) ∧
      (∀ k i, rationalLogHeight (freq k ((D k).basis i)) ≤ verticalDecompositionBudget q) ∧
      (∀ k (z : (D k).RealGroup), z ∈ (D k).filtration.realification.subgroup s → ∀ x,
        (V k).observable (z • x) =
          character ((realifyFunctional (freq k) z.coord : ℝ) : CircleFourier.Circle) *
            (V k).observable x) ∧
      (∀ k (z : (D k).RealGroup), z ∈ (D k).filtration.realification.subgroup s →
        z ∈ (D k).realLattice → ∃ n : ℤ, realifyFunctional (freq k) z.coord = n) ∧
      (∀ k (z : (D k).RealGroup) (c : ℂ),
        (∀ x, (Q k).observable (z • x) = c * (Q k).observable x) →
        ∀ x, (V k).observable (z • x) = c * (V k).observable x) ∧
      ∀ a ∈ retained, ∀ k, delta / (2 * Real.exp (verticalDecompositionBudget q)) ≤
        ‖𝔼 t ∈ S a k, weight a k t * (V k).eval (point a t)‖ := by
  classical
  choose I instI freq V hcard hheight hcert hvert hint hpres hobs happrox using
    fun k => (Q k).exists_vertical_decomposition_preserving_bounds_and_characters
      hq ((hQ k).mono hpq) (by positivity : 0 < delta / 2) hprecision
  let : ∀ k, Fintype (I k) := instI
  let rel : ∀ (_ : Ω) (k : K), I k → Prop := fun a k i =>
    delta / (2 * Real.exp (verticalDecompositionBudget q)) ≤
      ‖𝔼 t ∈ S a k, weight a k t * (V k i).eval (point a t)‖
  have hex (a : Ω) (ha : a ∈ H) (k : K) : ∃ i, rel a k i := by
    have hh := exists_correlating_summand (hS a ha k) (weight a k)
      (fun t => star ((Q k).eval (point a t)))
      (fun i t => star ((V k i).eval (point a t))) hdelta (Real.exp_pos _)
      (hcard k) (hweight a ha k)
    apply (by simpa only [finiteCorrelation, star_star, rel] using hh)
    · intro t _
      simpa only [← star_sum, ← star_sub, norm_star] using happrox k (point a t)
    · simpa only [finiteCorrelation, star_star] using hcorr a ha k
  obtain ⟨choice, retained, hsub, hpos, hmass, hselected⟩ :=
    weighted_fixed_choices outer H hH rel hex hcard
  have hnonzero (k : K) : ∃ x, (V k (choice k)).observable x ≠ 0 := by
    by_contra! hz
    have hne : retained.Nonempty := by
      by_contra he
      rw [Finset.not_nonempty_iff_eq_empty.mp he] at hpos
      simp only [FiniteProbabilityWeights.mass, Finset.sum_empty, lt_self_iff_false] at hpos
    obtain ⟨a, ha⟩ := hne
    have he := hselected a ha k
    have heval (t : T) : (V k (choice k)).eval (point a t) = 0 := hz _
    change delta / (2 * Real.exp (verticalDecompositionBudget q)) ≤ _ at he
    simp only [heval, mul_zero, Finset.expect_const_zero, norm_zero] at he
    exact (not_le_of_gt (by positivity : 0 < delta / (2 * Real.exp
      (verticalDecompositionBudget q)))) he
  refine ⟨fun k => freq k (choice k), fun k => V k (choice k), retained,
    hsub, hpos, hmass, ?_, fun k => hheight k (choice k), fun k => hvert k (choice k),
    fun k => hint k (choice k) (hnonzero k), fun k z c hc x => hpres k z c hc (choice k) x,
    hselected⟩
  intro k
  obtain ⟨_, ho, hn, hl⟩ := hcert k (choice k)
  have hcOriginal : (V k (choice k)).ComplexityLE p := by
    refine ⟨(hQ k).1, ?_⟩
    rw [hn, hl]
    exact (hQ k).2
  exact ⟨hcOriginal, ho, hn, hl, hn ▸ hcap k⟩

end Erdos3

end

section

namespace Erdos3

open CircleFourier
open scoped TensorProduct BigOperators

private theorem norm_expect_scaled_product {T : Type*} (S : Finset T)
    (c : ℝ) (hc : 0 ≤ c) (f g : T → ℂ) :
    ‖𝔼 t ∈ S, ((c : ℂ) * f t) * g t‖ = c * ‖𝔼 t ∈ S, f t * g t‖ := by
  have he : (𝔼 t ∈ S, ((c : ℂ) * f t) * g t) =
      (c : ℂ) * (𝔼 t ∈ S, f t * g t) := by
    simp only [mul_assoc, Finset.mul_expect]
  rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]

theorem exists_localPivot_weighted_native_vertical_partners
    {Ω K T σ τ : Type*} [Fintype Ω] [Fintype K]
    {L : K → Type*} {Llocal : Ω → K → Type*}
    [∀ k, LieRing (L k)] [∀ k, LieAlgebra ℚ (L k)]
    [∀ a k, LieRing (Llocal a k)] [∀ a k, LieAlgebra ℚ (Llocal a k)]
    {s : ℕ} {d : K → ℕ} {sLocal dLocal : Ω → K → ℕ}
    [∀ k, TopologicalSpace (ℝ ⊗[ℚ] L k)]
    [∀ k, IsTopologicalAddGroup (ℝ ⊗[ℚ] L k)]
    [∀ k, ContinuousSMul ℝ (ℝ ⊗[ℚ] L k)] [∀ k, T2Space (ℝ ⊗[ℚ] L k)]
    [∀ a k, TopologicalSpace (ℝ ⊗[ℚ] Llocal a k)]
    [∀ a k, IsTopologicalAddGroup (ℝ ⊗[ℚ] Llocal a k)]
    [∀ a k, ContinuousSMul ℝ (ℝ ⊗[ℚ] Llocal a k)]
    [∀ a k, T2Space (ℝ ⊗[ℚ] Llocal a k)]
    (D : ∀ k, RationalFilteredNilmanifold (L k) s (d k))
    (Dlocal : ∀ a k, RationalFilteredNilmanifold (Llocal a k) (sLocal a k) (dLocal a k))
    {w : σ → ℕ} {wLocal : τ → ℕ}
    (Q : ∀ k, (D k).Niltest w) (P : ∀ a k, (Dlocal a k).Niltest wLocal)
    (outer : FiniteProbabilityWeights Ω) (H : Finset Ω) (hH : 0 < outer.mass H)
    (S : Ω → K → Finset T)
    (pointAmbient : Ω → T → σ → ℤ) (pointLocal : Ω → K → T → τ → ℤ)
    (twist : Ω → K → T → ℂ) {pNative pLocal r q : ℝ}
    (hpLocal : 0 ≤ pLocal) (hr : 0 ≤ r) (hpq : pNative ≤ q)
    (hprecision : pLocal + r + 1 ≤ q)
    (hQ : ∀ k, (Q k).ComplexityLE pNative)
    (hcap : ∀ k, ((Q k).normBound : ℝ) ≤ 1)
    (hP : ∀ a ∈ H, ∀ k, (P a k).ComplexityLE pLocal)
    (htwist : ∀ a ∈ H, ∀ k t, t ∈ S a k → ‖twist a k t‖ ≤ 1)
    (hcorr : ∀ a ∈ H, ∀ k, Real.exp (-r) ≤
      ‖𝔼 t ∈ S a k,
        ((P a k).eval (pointLocal a k t) * twist a k t) * (Q k).eval (pointAmbient a t)‖) :
    ∃ (freq : ∀ k, L k →ₗ[ℚ] ℚ) (V : ∀ k, (D k).Niltest w) (retained : Finset Ω),
      retained ⊆ H ∧ 0 < outer.mass retained ∧
      Real.exp (-verticalDecompositionBudget q * Fintype.card K) * outer.mass H ≤
        outer.mass retained ∧
      (∀ k, (V k).ComplexityLE pNative ∧ (V k).orbit = (Q k).orbit ∧
        (V k).normBound = (Q k).normBound ∧ (V k).lipBound = (Q k).lipBound ∧
        ((V k).normBound : ℝ) ≤ 1) ∧
      (∀ k i, rationalLogHeight (freq k ((D k).basis i)) ≤ verticalDecompositionBudget q) ∧
      (∀ k (z : (D k).RealGroup), z ∈ (D k).filtration.realification.subgroup s → ∀ x,
        (V k).observable (z • x) =
          character ((realifyFunctional (freq k) z.coord : ℝ) : CircleFourier.Circle) *
            (V k).observable x) ∧
      (∀ k (z : (D k).RealGroup), z ∈ (D k).filtration.realification.subgroup s →
        z ∈ (D k).realLattice → ∃ n : ℤ, realifyFunctional (freq k) z.coord = n) ∧
      (∀ k (z : (D k).RealGroup) (c : ℂ),
        (∀ x, (Q k).observable (z • x) = c * (Q k).observable x) →
        ∀ x, (V k).observable (z • x) = c * (V k).observable x) ∧
      ∀ a ∈ retained, ∀ k, Real.exp (-r) / (2 * Real.exp (verticalDecompositionBudget q)) ≤
        ‖𝔼 t ∈ S a k,
          ((P a k).eval (pointLocal a k t) * twist a k t) * (V k).eval (pointAmbient a t)‖ := by
  classical
  let weight : Ω → K → T → ℂ := fun a k t =>
    (Real.exp (-pLocal) : ℂ) * ((P a k).eval (pointLocal a k t) * twist a k t)
  have hweight (a : Ω) (ha : a ∈ H) (k : K) (t : T) (ht : t ∈ S a k) :
      ‖weight a k t‖ ≤ 1 := by
    change ‖((Real.exp (-pLocal) : ℂ) *
      ((P a k).eval (pointLocal a k t) * twist a k t))‖ ≤ 1
    rw [← mul_assoc, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (exp_scaled_norm_le_one ((P a k).eval_budget (hP a ha k) _))).trans
      (htwist a ha k t ht)
  have hS (a : Ω) (ha : a ∈ H) (k : K) : (S a k).Nonempty := by
    by_contra hn
    have hh := hcorr a ha k
    rw [Finset.not_nonempty_iff_eq_empty.mp hn] at hh
    simp only [Finset.expect_empty, norm_zero] at hh
    exact (not_le_of_gt (Real.exp_pos _)) hh
  have hnormalized (a : Ω) (ha : a ∈ H) (k : K) :
      Real.exp (-pLocal) * Real.exp (-r) ≤
        ‖𝔼 t ∈ S a k, weight a k t * (Q k).eval (pointAmbient a t)‖ := by
    change _ ≤ ‖𝔼 t ∈ S a k,
      ((Real.exp (-pLocal) : ℂ) * ((P a k).eval (pointLocal a k t) * twist a k t)) *
        (Q k).eval (pointAmbient a t)‖
    rw [norm_expect_scaled_product _ _ (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hcorr a ha k) (Real.exp_nonneg _)
  obtain ⟨freq, V, retained, hsub, hpos, hmass, hcert, hheight, hvert, hint,
      hpres, hselected⟩ := exists_weighted_native_vertical_partners D Q outer H hH S
    pointAmbient weight (by linarith : 0 ≤ q) hpq (by positivity)
    (nativeLocalPivotVertical_inverse_precision_le_exp hprecision) hQ hcap hS hweight hnormalized
  refine ⟨freq, V, retained, hsub, hpos, hmass, hcert, hheight, hvert, hint, hpres, ?_⟩
  intro a ha k
  have hs := hselected a ha k
  change (Real.exp (-pLocal) * Real.exp (-r)) /
      (2 * Real.exp (verticalDecompositionBudget q)) ≤
    ‖𝔼 t ∈ S a k,
      ((Real.exp (-pLocal) : ℂ) * ((P a k).eval (pointLocal a k t) * twist a k t)) *
        (V k).eval (pointAmbient a t)‖ at hs
  rw [norm_expect_scaled_product _ _ (Real.exp_nonneg _), mul_div_assoc] at hs
  exact (mul_le_mul_iff_right₀ (Real.exp_pos (-pLocal))).mp
    (by simpa only [mul_comm] using hs)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.NativeMarkedKernelRepresentatives
noncomputable section
namespace OAI

section

namespace Erdos3
open Module
open scoped Classical Matrix

section Linear
variable {ι κ V W : Type*} [Fintype ι] [Fintype κ]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

noncomputable def basisMatrixKernelEquiv (b : Basis ι ℚ V) (c : Basis κ ℚ W)
    (T : V →ₗ[ℚ] W) :
    LinearMap.ker (LinearMap.toMatrix b c T).mulVecLin ≃ₗ[ℚ] LinearMap.ker T := by
  have hker : LinearMap.ker (LinearMap.toMatrix b c T).mulVecLin =
      (LinearMap.ker T).comap b.equivFun.symm.toLinearMap := by
    ext x
    have heq : LinearMap.toMatrix b c T *ᵥ x = c.equivFun (T (b.equivFun.symm x)) := by
      simpa only [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply] using
        LinearMap.toMatrix_mulVec_repr b c T (b.equivFun.symm x)
    simp only [Submodule.mem_comap, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    rw [heq]
    exact c.equivFun.map_eq_zero_iff
  exact (LinearEquiv.ofEq _ _ hker).trans
    (b.equivFun.symm.ofSubmodule' (LinearMap.ker T))

@[simp] theorem basisMatrixKernelEquiv_repr (b : Basis ι ℚ V) (c : Basis κ ℚ W)
    (T : V →ₗ[ℚ] W) (x : LinearMap.ker (LinearMap.toMatrix b c T).mulVecLin) (i : ι) :
    b.repr (basisMatrixKernelEquiv b c T x : V) i = (x : ι → ℚ) i := by
  change b.repr (b.equivFun.symm (x : ι → ℚ)) i = (x : ι → ℚ) i
  rw [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

theorem exists_bounded_linearMap_kernel_basis
    (b : Basis ι ℚ V) (c : Basis κ ℚ W) (T : V →ₗ[ℚ] W)
    {H : ℕ} (hH : 1 ≤ H)
    (hT : ∀ i j, RationalHeightLE (c.repr (T (b j)) i) H) :
    ∃ r : ℕ, r ≤ Fintype.card ι ∧
      ∃ bk : Basis (Fin r) ℚ (LinearMap.ker T),
        ∀ j i, RationalHeightLE (b.repr (bk j : V) i)
          (rationalKernelHeight (Fintype.card κ) H) := by
  let A := LinearMap.toMatrix b c T
  have hA : ∀ i j, RationalHeightLE (A i j) H := by
    simpa only [A, LinearMap.toMatrix_apply] using hT
  obtain ⟨t, ht, bk, hbk⟩ := exists_bounded_rational_kernel_basis A hH hA
  refine ⟨Module.finrank ℚ (LinearMap.ker A.mulVecLin), ?_,
    bk.map (basisMatrixKernelEquiv b c T), ?_⟩
  · simpa only [Module.finrank_pi, Module.finrank_self, Nat.mul_one] using
      (LinearMap.ker A.mulVecLin).finrank_le
  · intro j i
    simp only [Basis.map_apply]
    rw [basisMatrixKernelEquiv_repr b c T (bk j) i]
    exact (hbk j i).mono (rationalKernelHeight_mono hH ht)

end Linear

section Lie
variable {ι κ L M : Type*} [Fintype ι] [Fintype κ]
    [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]

theorem exists_bounded_lie_kernel_basis
    (b : Basis ι ℚ L) (c : Basis κ ℚ M) (φ : L →ₗ⁅ℚ⁆ M)
    {H : ℕ} (hH : 1 ≤ H)
    (hφ : ∀ i j, RationalHeightLE (c.repr (φ (b j)) i) H) :
    ∃ r : ℕ, r ≤ Fintype.card ι ∧
      ∃ bk : Basis (Fin r) ℚ (LinearMap.ker φ.toLinearMap),
        ∀ j i, RationalHeightLE (b.repr (bk j : L) i)
          (rationalKernelHeight (Fintype.card κ) H) :=
  exists_bounded_linearMap_kernel_basis b c φ.toLinearMap hH hφ

theorem exists_bounded_lie_kernel_subalgebra_basis
    (b : Basis ι ℚ L) (c : Basis κ ℚ M) (φ : L →ₗ⁅ℚ⁆ M)
    {H : ℕ} (hH : 1 ≤ H)
    (hφ : ∀ i j, RationalHeightLE (c.repr (φ (b j)) i) H) :
    ∃ r : ℕ, r ≤ Fintype.card ι ∧
      ∃ bk : Basis (Fin r) ℚ φ.ker.toLieSubalgebra,
        ∀ j i, RationalHeightLE (b.repr (bk j : L) i)
          (rationalKernelHeight (Fintype.card κ) H) :=
  exists_bounded_lie_kernel_basis b c φ hH hφ

theorem exists_lie_kernel_basis_exp_height
    (b : Basis ι ℚ L) (c : Basis κ ℚ M) (φ : L →ₗ⁅ℚ⁆ M)
    {H : ℕ} (hHpos : 1 ≤ H)
    (hφ : ∀ i j, RationalHeightLE (c.repr (φ (b j)) i) H)
    {p : ℝ} (hp : 0 ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hH : (H : ℝ) ≤ Real.exp p) :
    ∃ r : ℕ, r ≤ Fintype.card ι ∧
      ∃ bk : Basis (Fin r) ℚ (LinearMap.ker φ.toLinearMap), ∀ j i,
        ((b.repr (bk j : L) i).num.natAbs : ℝ) ≤ Real.exp ((p + 2) ^ 7) ∧
        ((b.repr (bk j : L) i).den : ℝ) ≤ Real.exp ((p + 2) ^ 7) := by
  obtain ⟨r, hr, bk, hbk⟩ := exists_bounded_lie_kernel_basis b c φ hHpos hφ
  have hbudget := rationalKernelHeight_le_budget (Fintype.card κ) H hp hκ hH
  exact ⟨r, hr, bk, fun j i =>
    ⟨(Nat.cast_le.mpr (hbk j i).1).trans hbudget,
      (Nat.cast_le.mpr (hbk j i).2).trans hbudget⟩⟩

theorem exists_lie_kernel_subalgebra_basis_logHeight
    (b : Basis ι ℚ L) (c : Basis κ ℚ M) (φ : L →ₗ⁅ℚ⁆ M)
    {p : ℝ} (hp : 0 ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hφ : ∀ i j, rationalLogHeight (c.repr (φ (b j)) i) ≤ p) :
    ∃ r : ℕ, r ≤ Fintype.card ι ∧
      ∃ bk : Basis (Fin r) ℚ φ.ker.toLieSubalgebra, ∀ j i,
        ((b.repr (bk j : L) i).num.natAbs : ℝ) ≤ Real.exp ((p + 3) ^ 7) ∧
        ((b.repr (bk j : L) i).den : ℝ) ≤ Real.exp ((p + 3) ^ 7) := by
  obtain ⟨r, hr, bk, hbk⟩ := exists_lie_kernel_basis_exp_height b c φ (one_le_ceil_exp p)
    (fun i j => rationalHeightLE_ceil_exp (hφ i j))
    (by linarith : 0 ≤ p + 1) (hκ.trans (by linarith))
    (ceil_exp_le_exp_add_one hp)
  refine ⟨r, hr, bk, fun j i => ?_⟩
  rw [show p + 1 + 2 = p + 3 by ring] at hbk
  exact hbk j i

end Lie
end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold
open Module

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    (D : RationalFilteredNilmanifold L s d)

theorem exists_topLayer_basis_logHeight (hs : 1 ≤ s) {p : ℝ}
    (hD : D.GeometryComplexityLE p) :
    ∃ r : ℕ, ∃ b : Basis (Fin r) ℚ ((D.filtration.layerIdeal s).toLieSubalgebra),
      ∀ a i, rationalLogHeight (D.basis.repr (b a : L) i) ≤ p := by
  obtain ⟨b, hb⟩ := D.exists_positive_layer_basis s hs hD
  exact ⟨finrank ℚ (D.filtration.layer s), b, hb⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3

open Module

noncomputable def markedKernelCommonHeight (p : ℝ) : ℕ :=
  ⌈Real.exp ((p + 3) ^ 7)⌉₊

theorem markedKernelCommonHeight_pos (p : ℝ) :
    1 ≤ markedKernelCommonHeight p :=
  one_le_ceil_exp _

theorem markedKernelCommonHeight_le_exp {p : ℝ} (hp : 0 ≤ p) :
    (markedKernelCommonHeight p : ℝ) ≤ Real.exp ((p + 3) ^ 7 + 1) :=
  ceil_exp_le_exp_add_one (by positivity)

theorem rationalHeightLE_markedKernelCommonHeight {q : ℚ} {p : ℝ}
    (hp : 0 ≤ p) (hq : rationalLogHeight q ≤ p) :
    RationalHeightLE q (markedKernelCommonHeight p) := by
  have hpow : (p + 3) ^ 1 ≤ (p + 3) ^ 7 :=
    pow_le_pow_right₀ (by linarith) (by omega)
  apply rationalHeightLE_ceil_exp
  exact hq.trans (by simpa only [pow_one] using (show p ≤ (p + 3) ^ 7 by
    calc
      p ≤ p + 3 := by linarith
      _ = (p + 3) ^ 1 := (pow_one _).symm
      _ ≤ (p + 3) ^ 7 := hpow))

section Lie

variable {ι κ L M : Type*} [Fintype ι] [Fintype κ]
    [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]

theorem exists_marked_kernel_basis_commonHeight
    (b : Basis ι ℚ L) (c : Basis κ ℚ M) (φ : L →ₗ⁅ℚ⁆ M)
    {p : ℝ} (hp : 0 ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hφ : ∀ i j, rationalLogHeight (c.repr (φ (b j)) i) ≤ p) :
    ∃ r : ℕ, r ≤ Fintype.card ι ∧
      ∃ bk : Basis (Fin r) ℚ (LinearMap.ker φ.toLinearMap),
        ∀ j i, RationalHeightLE (b.repr (bk j : L) i)
          (markedKernelCommonHeight p) := by
  obtain ⟨r, hr, bk, hbk⟩ :=
    exists_lie_kernel_subalgebra_basis_logHeight b c φ hp hκ hφ
  exact ⟨r, hr, bk, fun j i => rationalHeightLE_ceil_exp_of_entries (hbk j i)⟩

theorem exists_marked_kernel_basis_commonHeight_of_dim
    (b : Basis ι ℚ L) (c : Basis κ ℚ M) (φ : L →ₗ⁅ℚ⁆ M)
    {p : ℝ} (hp : 0 ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hφ : ∀ i j, rationalLogHeight (c.repr (φ (b j)) i) ≤ p) :
    ∃ r : ℕ, r ≤ Fintype.card ι ∧ (r : ℝ) ≤ p ∧
      ∃ bk : Basis (Fin r) ℚ (LinearMap.ker φ.toLinearMap),
        ∀ j i, RationalHeightLE (b.repr (bk j : L) i)
          (markedKernelCommonHeight p) := by
  obtain ⟨r, hr, bk, hbk⟩ := exists_marked_kernel_basis_commonHeight b c φ hp hκ hφ
  exact ⟨r, hr, (Nat.cast_le.mpr hr).trans hι, bk, hbk⟩

end Lie
end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold
open Module

theorem exists_nativeTopMarkKernel_spanning_budget :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      {s d e : ℕ} (D : RationalFilteredNilmanifold L s d)
      (b : Basis (Fin e) ℚ M) (φ : L →ₗ⁅ℚ⁆ M) (p : ℝ),
      1 ≤ s → 0 ≤ p → D.GeometryComplexityLE p → (e : ℝ) ≤ p →
      (∀ i j, rationalLogHeight (b.repr (φ (D.basis j)) i) ≤ p) →
      ∃ vP : Fin d → L,
        Submodule.span ℚ (Set.range vP) =
          D.filtration.layer s ⊓ LinearMap.ker φ.toLinearMap ∧
        ∀ i j, rationalLogHeight (D.basis.repr (vP i) j) ≤ (p + 2) ^ C := by
  let P : Polynomial ℕ := ((((Polynomial.X + 3) ^ 7 + 4) ^ 2 + 2) ^ 63 + 3)
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_fixed_power_budget P
  refine ⟨C, hC, ?_⟩
  intro L M _ _ _ _ s d e D b φ p hs hp hD he hφ
  classical
  obtain ⟨r, btop, hbtop⟩ := D.exists_topLayer_basis_logHeight hs hD
  obtain ⟨rk, _, bk, hbk⟩ := exists_lie_kernel_subalgebra_basis_logHeight
    D.basis b φ hp (by simpa only [Fintype.card_fin] using he) hφ
  let q : ℝ := (p + 3) ^ 7
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := by
    have h := pow_le_pow_right₀ (show (1 : ℝ) ≤ p + 3 by linarith)
      (show 1 ≤ (7 : ℕ) by decide)
    have h' : p + 3 ≤ q := by simpa only [pow_one] using h
    linarith
  have htop : ∀ a i, rationalLogHeight (D.basis.repr (btop a : L) i) ≤ q :=
    fun a i => (hbtop a i).trans hpq
  have hk : ∀ a i, rationalLogHeight (D.basis.repr (bk a : L) i) ≤ q :=
    fun a i => (rationalLogHeight_le_iff _ _).mpr (hbk a i)
  let U := (D.filtration.layerIdeal s).toLieSubalgebra
  let V := φ.ker.toLieSubalgebra
  obtain ⟨bP, hbP⟩ := exists_binary_intersection_basis_logHeight
    D.basis U V btop bk hq
    (by simpa only [Fintype.card_fin] using hD.1.trans hpq) htop hk
  let B : ℝ := ((q + 4) ^ 2 + 2) ^ 63 + 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hspan := exists_bounded_ambient_spanning D.basis (U ⊓ V) bP bP.span_eq
    (one_le_ceil_exp B) (fun a i => rationalHeightLE_ceil_exp (hbP a i))
  obtain ⟨vP, hvP, hvPh⟩ := hspan
  let indexEquiv : Fin d ≃ Fin (Fintype.card (Fin d)) := finCongr (Fintype.card_fin d).symm
  refine ⟨fun i => vP (indexEquiv i), ?_, ?_⟩
  · have hrange : Set.range (fun i => vP (indexEquiv i)) = Set.range vP := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨indexEquiv i, rfl⟩
      · rintro ⟨i, rfl⟩
        obtain ⟨j, rfl⟩ := indexEquiv.surjective i
        exact ⟨j, rfl⟩
    rw [hrange]
    exact hvP
  intro a i
  have hheight : rationalLogHeight (D.basis.repr (vP (indexEquiv a)) i) ≤ B + 1 :=
    rationalLogHeight_le_of_height (hvPh (indexEquiv a) i) (ceil_exp_le_exp_add_one hB)
  apply hheight.trans
  simpa [P, q, B, Polynomial.eval₂_pow, add_assoc,
    show (2 : ℝ) + 1 = 3 by norm_num] using hbudget p hp

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold
open Module NilpotentLieBCHGroup
open scoped TensorProduct

theorem exists_native_marked_kernel_representatives (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {κ L M : Type*} [Fintype κ]
      [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d)
      (c : Basis κ ℚ M) (φ : L →ₗ⁅ℚ⁆ M) (p : ℝ),
      0 ≤ p → D.GeometryComplexityLE p → (Fintype.card κ : ℝ) ≤ p →
      (∀ i j, rationalLogHeight (c.repr (φ (D.basis j)) i) ≤ p) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∀ g : D.RealGroup,
          g ∈ realificationSubgroup (hnil := D.filtration.lowerCentralSeries_eq_bot)
            φ.ker.toLieSubalgebra →
          (D.basis.baseChange ℝ).equivFun g.coord ∈ realDenominatorGrid q →
          ∃ r : D.RealGroup,
            r ∈ realificationSubgroup (hnil := D.filtration.lowerCentralSeries_eq_bot)
              φ.ker.toLieSubalgebra ∧
            (∀ i, |(D.basis.baseChange ℝ).repr r.coord i| ≤ Real.exp ((p + C) ^ C)) ∧
            (D.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid m ∧
            ∃ γ ∈ D.realLattice, g = r * γ := by
  obtain ⟨a, _, hrep⟩ := exists_native_bounded_subalgebra_representatives s
  let P : Polynomial ℕ := ((Polynomial.X + 3) ^ 7 + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro κ L M _ _ _ _ _ _ _ _ _ d D c φ p hp hD hκ hφ q hq hqp
  obtain ⟨n, hn, bk, hbk⟩ :=
    exists_lie_kernel_subalgebra_basis_logHeight D.basis c φ hp hκ hφ
  let t := (p + 3) ^ 7
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hpt : p ≤ t := by
    exact (le_power_budget hp (by decide : 1 ≤ 7)).trans
      (pow_le_pow_left₀ (by linarith : 0 ≤ p + 2) (by linarith : p + 2 ≤ p + 3) 7)
  have hn' : (Fintype.card (Fin n) : ℝ) ≤ t := by
    have hnd : n ≤ d := by simpa only [Fintype.card_fin] using hn
    simpa only [Fintype.card_fin] using (Nat.cast_le.mpr hnd).trans (hD.1.trans hpt)
  have hinc : ∀ i j, rationalLogHeight (D.basis.repr (bk j : L) i) ≤ t :=
    fun i j => (rationalLogHeight_le_iff _ t).mpr (hbk j i)
  obtain ⟨m, hm, hmb, hreps⟩ := hrep D φ.ker.toLieSubalgebra bk t ht
    (GeometryComplexityLE.mono D hD hpt)
    hn' hinc q hq (hqp.trans (Real.exp_le_exp.mpr hpt))
  have hb : (t + a) ^ a ≤ (p + C) ^ C := by
    simpa [P, t, Polynomial.eval₂_pow] using hbudget p hp
  refine ⟨m, hm, hmb.trans (Real.exp_le_exp.mpr hb), ?_⟩
  intro g hgK hg
  obtain ⟨r, hrK, hr, hrgrid, γ, hγ, hfac⟩ := hreps g hgK hg
  exact ⟨r, hrK, fun i => (hr i).trans (Real.exp_le_exp.mpr hb), hrgrid, γ, hγ, hfac⟩

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.StepOneGradedNiltestSplitting
noncomputable section
namespace OAI

section

namespace Erdos3

open Module VectorPolynomial CircleFourier
open scoped TensorProduct BigOperators

theorem stepOne_vertical_character {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (F : NilpotentLieFiltration L 1) (Γ : Subgroup F.realification.Group)
    (η : L →ₗ[ℚ] ℚ) (f : F.realification.Group ⧸ Γ → ℂ)
    (hf : ∀ z : F.realification.Group, z ∈ F.realification.subgroup 1 → ∀ x,
      f (z • x) = character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * f x)
    (g : F.realification.Group) :
    f (QuotientGroup.mk g) = character ((realifyFunctional η g.coord : ℝ) : CircleFourier.Circle) *
      f (QuotientGroup.mk (1 : F.realification.Group)) := by
  have hg : g ∈ F.realification.subgroup 1 := by rw [F.realification.subgroup_one]; trivial
  simpa only [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] using
    hf g hg (QuotientGroup.mk (1 : F.realification.Group))

namespace RationalFilteredNilmanifold

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (D : RationalFilteredNilmanifold L 1 d)

omit [DecidableEq σ] in
theorem stepOne_niltest_eval_affine (P : D.Niltest (fun _ : σ => 1)) (η : L →ₗ[ℚ] ℚ)
    (hP : ∀ z : D.RealGroup, z ∈ D.filtration.realification.subgroup 1 → ∀ x,
      P.observable (z • x) = character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * P.observable x)
    (x : σ → ℤ) :
    P.eval x = P.observable (QuotientGroup.mk (1 : D.RealGroup)) *
      character (((realifyFunctional η (coefficients P.orbit.log 0) +
        ∑ i, (x i : ℝ) * realifyFunctional η (coefficients P.orbit.log (Finsupp.single i 1))) : ℝ) :
          CircleFourier.Circle) := by
  rw [Niltest.eval, ← D.filtration.realification.polynomialOrbitRealEval_integer]
  rw [stepOne_vertical_character D.filtration D.realLattice η P.observable hP,
    D.filtration.realification.polynomialOrbitRealEval_coord,
    eval₂_affine_of_degreeLE_one P.orbit.log P.orbit.degreeLE]
  simp only [map_add, map_sum, map_smul, smul_eq_mul]
  rw [mul_comm]

theorem stepOne_niltest_linear_phase_bias (P : D.Niltest (fun _ : σ => 1)) (η : L →ₗ[ℚ] ℚ)
    (hP : ∀ z : D.RealGroup, z ∈ D.filtration.realification.subgroup 1 → ∀ x,
      P.observable (z • x) = character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * P.observable x)
    (T : σ → ℕ) {M δ : ℝ} (hM : 0 < M)
    (hbound : (P.normBound : ℝ) ≤ M) (hbias : δ ≤ ‖𝔼 x ∈ integerBox T, P.eval x‖) :
    δ / M ≤ ‖linearPhaseMean T (fun i =>
      (realifyFunctional η (coefficients P.orbit.log (Finsupp.single i 1)) : CircleFourier.Circle))‖ := by
  apply linearPhaseMean_norm_ge_of_affine_bias T
    (P.observable (QuotientGroup.mk (1 : D.RealGroup)))
    (realifyFunctional η (coefficients P.orbit.log 0) : CircleFourier.Circle) _ hM
    ((P.norm_le _).trans hbound)
  rw [integerBox_expect_eq_fin] at hbias
  convert hbias using 2
  apply Finset.expect_congr rfl
  intro t _
  rw [D.stepOne_niltest_eval_affine P η hP]
  congr 2
  have hcoe (f : σ → ℝ) : ((∑ i, f i : ℝ) : CircleFourier.Circle) = ∑ i, (f i : CircleFourier.Circle) :=
    map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) f Finset.univ
  simp only [Int.cast_natCast, AddCircle.coe_add, hcoe, ← nsmul_eq_mul, AddCircle.coe_nsmul]

end RationalFilteredNilmanifold
end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module VectorPolynomial CircleFourier
open scoped TensorProduct BigOperators

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (D : RationalFilteredNilmanifold L 1 d)

theorem exists_stepOne_niltest_splitting (P : D.Niltest (fun _ : σ => 1))
    (η : L →ₗ[ℚ] ℚ) {p : ℝ} (hp : 0 ≤ p) (hP : P.ComplexityLE p)
    (hηheight : ∀ i, rationalLogHeight (η (D.basis i)) ≤ p)
    (hvertical : ∀ z : D.RealGroup, z ∈ D.filtration.realification.subgroup 1 → ∀ x,
      P.observable (z • x) = character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * P.observable x)
    (T : σ → ℕ) (hT : ∀ i, 0 < T i)
    (hbias : Real.exp (-p) ≤ ‖𝔼 x ∈ integerBox T, P.eval x‖) :
    ∃ (m : ℕ) (E Q R : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group)
      (v : Fin d → L),
      0 < m ∧ (m : ℝ) ≤ Real.exp ((p + 2) ^ 4) ∧
      D.filtration.realification.polynomialSymbolHom (fun _ => 1) (E * Q * R) =
        D.filtration.realification.polynomialSymbolHom (fun _ => 1) ⟨⟨P.orbit.log, P.orbit.property⟩⟩ ∧
      D.filtration.PolynomialSlowBound D.basis (fun _ => 1) (fun i => (T i : ℝ))
        (Real.exp ((p + 2) ^ 4)) E ∧
      D.filtration.PolynomialRationalGrid D.basis (fun _ => 1) m R ∧
      Submodule.span ℚ (Set.range v) = (D.filtration.stepOneFrequencyKernel η).toSubmodule ∧
      (∀ i j, rationalLogHeight (D.basis.repr (v i) j) ≤ (p + 2) ^ 4) ∧
      (∀ t : σ → ℝ, eval₂ t (Q.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) ∈
        realificationLieSubalgebra (D.filtration.stepOneFrequencyKernel η)) ∧
      coefficients (Q.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 := by
  let H := ⌈Real.exp p⌉₊
  have hH : 1 ≤ H := one_le_ceil_exp p
  have hheight : ∀ i, RationalHeightLE (η (D.basis i)) H :=
    fun i => rationalHeightLE_ceil_exp (hηheight i)
  have hnorm : (P.normBound : ℝ) ≤ Real.exp p := by
    have h := P.observable_budget hP
    have hl := P.lipBound.coe_nonneg
    linarith
  have hphase := D.stepOne_niltest_linear_phase_bias P η hvertical T (Real.exp_pos p) hnorm hbias
  obtain ⟨m, E, Q, R, hm, hmH, hsum, he, hr, hq, hq0⟩ :=
    D.filtration.exists_stepOne_linear_splitting D.basis η hH hheight T hT
      (fun i => coefficients P.orbit.log (Finsupp.single i 1))
      (div_pos (Real.exp_pos (-p)) (Real.exp_pos p)) hphase
  obtain ⟨v, hvspan, hvheight⟩ := exists_bounded_frequency_kernel_spanning D.basis η hH hheight
  refine ⟨m, E, Q, R, v, hm, (Nat.cast_le.mpr hmH).trans (stepOne_denominator_budget hp), ?_, ?_, hr,
    hvspan, ?_, hq, hq0⟩
  · rw [hsum]
    apply NilpotentLieBCHGroup.ext
    exact D.filtration.realification.stepOne_symbol_linearPart ⟨P.orbit.log, P.orbit.property⟩
  · exact D.filtration.polynomialSlowBound_mono D.basis (fun _ => 1) (fun i => (T i : ℝ))
      (fun i => Nat.cast_pos.mpr (hT i)) (stepOne_slow_budget hp) E he
  · intro i j
    exact rationalLogHeight_le_of_height
      (hvheight i j) (stepOne_kernel_height_budget hp)

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module VectorPolynomial CircleFourier
open scoped TensorProduct BigOperators

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (D : RationalFilteredNilmanifold L 1 d)

theorem exists_stepOne_graded_niltest_splitting
    (ω : Fin d → ℕ)
    (hlayers : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
    (P : D.Niltest (fun _ : σ => 1)) (η : L →ₗ[ℚ] ℚ)
    {p : ℝ} (hp : 0 ≤ p) (hP : P.ComplexityLE p)
    (hηheight : ∀ i, rationalLogHeight (η (D.basis i)) ≤ p)
    (hvertical : ∀ z : D.RealGroup, z ∈ D.filtration.realification.subgroup 1 → ∀ x,
      P.observable (z • x) = character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * P.observable x)
    (T : σ → ℕ) (hT : ∀ i, 0 < T i)
    (hbias : Real.exp (-p) ≤ ‖𝔼 x ∈ integerBox T, P.eval x‖) :
    ∃ (m : ℕ) (E Q R : D.filtration.RealPolynomialSymbolGroup (fun _ : σ => 1))
      (W : LieSubalgebra ℚ D.filtration.AssociatedGraded) (v : Fin d → D.filtration.AssociatedGraded),
      0 < m ∧ (m : ℝ) ≤ Real.exp ((p + 2) ^ 4) ∧
      E * Q * R = D.filtration.realPolynomialSymbolHom D.basis ω hlayers (fun _ => 1)
        ⟨⟨P.orbit.log, P.orbit.property⟩⟩ ∧
      D.filtration.SymbolSlowBound D.basis ω hlayers (fun _ => 1) (fun i => (T i : ℝ))
        (Real.exp ((p + 2) ^ 4)) E ∧
      D.filtration.SymbolRationalGrid D.basis ω hlayers (fun _ => 1) m R ∧
      Submodule.span ℚ (Set.range v) = W.toSubmodule ∧
      BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis ω hlayers) ω W.toSubmodule ∧
      (∀ i j, rationalLogHeight
        ((D.filtration.associatedGradedBasis D.basis ω hlayers).repr (v i) j) ≤ (p + 2) ^ 4) ∧
      (∀ x ∈ W, D.filtration.stepOneGradedFrequency D.basis ω hlayers η x = 0) ∧
      (∀ t : σ → ℝ, eval₂ t
        (D.filtration.realGradedSymbolPolynomial D.basis ω hlayers (fun _ => 1) Q.coord) ∈
          realificationLieSubalgebra W) := by
  obtain ⟨m, E, Q, R, v, hm, hmbound, hsymbol, he, hr, hvspan, hvheight, hq, _⟩ :=
    D.exists_stepOne_niltest_splitting P η hp hP hηheight hvertical T hT hbias
  refine ⟨m,
    D.filtration.realPolynomialSymbolHom D.basis ω hlayers (fun _ => 1) E,
    D.filtration.realPolynomialSymbolHom D.basis ω hlayers (fun _ => 1) Q,
    D.filtration.realPolynomialSymbolHom D.basis ω hlayers (fun _ => 1) R,
    D.filtration.stepOneGradedKernel D.basis ω hlayers η,
    (fun i => D.filtration.stepOneGradedEquiv D.basis ω hlayers (v i)),
    hm, hmbound, ?_,
    D.filtration.polynomialSlowBound_symbol D.basis ω hlayers (fun _ => 1) _ _ E he,
    D.filtration.polynomialRationalGrid_symbol D.basis ω hlayers (fun _ => 1) m R hr,
    D.filtration.stepOneGradedKernel_span D.basis ω hlayers η v hvspan,
    D.filtration.stepOne_graded_submodule D.basis ω hlayers _, ?_, ?_, ?_⟩
  · rw [← map_mul, ← map_mul]
    exact D.filtration.realPolynomialSymbolHom_eq_of_quotient_eq D.basis ω hlayers
      (fun _ => 1) _ _ hsymbol
  · intro i j
    rw [D.filtration.stepOneGradedEquiv_coordinate]
    exact hvheight i j
  · intro x hx
    exact (D.filtration.mem_stepOneGradedKernel D.basis ω hlayers η x).mp hx
  · exact D.filtration.stepOne_symbol_values_in_gradedKernel D.basis ω hlayers η
      (fun _ => 1) (Q.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) hq

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.NativeCorrelationCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3.NativeVectorCorrelation

open scoped TensorProduct BigOperators

attribute [local instance] lie algebra topology topologicalAdd continuousSMul hausdorff

noncomputable def mapCoordinates {I J : Type*} {degree N : ℕ} [NeZero N] {p : ℝ}
    {f : I → ZMod N → ℂ} (W : NativeVectorCorrelation degree N p f)
    (g : J → ZMod N → ℂ) (e : I → J) (he : ∀ i x, g (e i) x = f i x) :
    NativeVectorCorrelation degree N p g :=
  { W with coordinate := e W.coordinate
           correlation := by simpa only [he] using W.correlation }

noncomputable def scaleSignal {I : Type*} {degree N : ℕ} [NeZero N] {p q : ℝ}
    {f : I → ZMod N → ℂ} (W : NativeVectorCorrelation degree N p f)
    (c : ℂ) (hq : 0 ≤ q) (hc : Real.exp (-q) ≤ ‖c‖) :
    NativeVectorCorrelation degree N (p + q) (fun i x => c * f i x) :=
  { W with
    complexity := W.complexity.mono (le_add_of_nonneg_right hq)
    correlation := by
      have he : (𝔼 x, (c * f W.coordinate x) * star (W.test.evalCyclic N (fun _ => x))) =
          c * (𝔼 x, f W.coordinate x * star (W.test.evalCyclic N (fun _ => x))) := by
        simp only [mul_assoc, Finset.mul_expect]
      rw [he, norm_mul, show -(p + q) = -q + -p by ring, Real.exp_add]
      exact mul_le_mul hc W.correlation (Real.exp_nonneg _) (norm_nonneg _) }

theorem exists_half_signal {I : Type*} {degree N : ℕ} [NeZero N] {p : ℝ}
    {f : I → ZMod N → ℂ} (W : NativeVectorCorrelation degree N p f) :
    Nonempty (NativeVectorCorrelation degree N (p + 1) (fun i x => f i x / 2)) := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hc : Real.exp (-1) ≤ ‖(1 / 2 : ℂ)‖ := by
    norm_num only [norm_div, norm_one, Complex.norm_ofNat]
    rw [Real.exp_neg, one_div]
    exact (inv_le_inv₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 2)).mpr htwo
  have h := W.scaleSignal (1 / 2) (by norm_num : (0 : ℝ) ≤ 1) hc
  refine ⟨h.mapCoordinates _ id ?_⟩
  intro i x
  simp only [id_eq, div_eq_mul_inv, one_mul, mul_comm]

theorem exists_independent_product_correlation {A I J K : Type*}
    {degree N : ℕ} [NeZero N] {p : ℝ}
    (f : ZMod N → ℂ) (v : A → ZMod N → ℂ) (g : J → ZMod N → ℂ)
    (a : I → ZMod N → ℂ) (b : K → ZMod N → ℂ) (j : K → J)
    (W : NativeVectorCorrelation degree N p (fun z : A × (I × K) => fun x =>
      f x * star (v z.1 x) * star (g (j z.2.2) x) * star (a z.2.1 x) * star (b z.2.2 x))) :
    Nonempty (NativeVectorCorrelation degree N p (fun z : (A × J) × (I × K) => fun x =>
      f x * star (v z.1.1 x * g z.1.2 x) * star (a z.2.1 x * b z.2.2 x))) := by
  refine ⟨W.mapCoordinates _ (fun z => ((z.1, j z.2.2), z.2)) ?_⟩
  intro z x
  simp only [star_mul]
  ring

end Erdos3.NativeVectorCorrelation

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.NativeCoordinateFiber
noncomputable section
namespace OAI

section

namespace Erdos3.NativeVectorCorrelation

theorem exists_fixed_coordinate {G I : Type*} [Fintype I]
    {degree N : ℕ} [NeZero N] {p q : ℝ}
    (H : Finset G) (hH : H.Nonempty) (f : G → I → ZMod N → ℂ)
    (hI : (Fintype.card I : ℝ) ≤ Real.exp q)
    (hcorr : ∀ h ∈ H, Nonempty (NativeVectorCorrelation degree N p (f h))) :
    ∃ i : I, ∃ H' : Finset G, H' ⊆ H ∧ H'.Nonempty ∧
      Real.exp (-q) * H.card ≤ (H'.card : ℝ) ∧
      ∀ h ∈ H', Nonempty (NativeVectorCorrelation degree N p (fun _ : Unit => f h i)) := by
  classical
  let W (h : {h // h ∈ H}) := Classical.choice (hcorr h.val h.property)
  obtain ⟨h₀, hh₀⟩ := hH
  let code (h : G) := if hh : h ∈ H then (W ⟨h, hh⟩).coordinate else (W ⟨h₀, hh₀⟩).coordinate
  obtain ⟨i, _, H', hsub, hH', hfixed, hdense⟩ := exists_exponential_constant_fiber
    H ⟨h₀, hh₀⟩ code Set.univ (Set.toFinite _) (fun _ _ => Set.mem_univ _)
    (by simpa only [Set.ncard_univ, Nat.card_eq_fintype_card] using hI)
  refine ⟨i, H', hsub, hH', hdense, ?_⟩
  intro h hh
  let Wh := W ⟨h, hsub hh⟩
  have hi : Wh.coordinate = i := by
    simpa only [code, dite_eq_left (hsub hh)] using hfixed h hh
  exact ⟨{ Wh with
    coordinate := ()
    correlation := by simpa only [hi] using Wh.correlation }⟩

end Erdos3.NativeVectorCorrelation

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.ControlledMarkedKernelNormalization
noncomputable section
namespace OAI

section

namespace Erdos3

theorem kernel_normalization_parameter_le {p : ℝ} (hp : 0 ≤ p) :
    p ≤ (p + 2) ^ 4 :=
  le_power_budget hp (by decide)

theorem kernel_inclusion_height_mul_le_exp (n k H l : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hn : (n : ℝ) ≤ p) (hk : (k : ℝ) ≤ p)
    (hH : (H : ℝ) ≤ Real.exp p) (hl : (l : ℝ) ≤ Real.exp p) :
    ((H ^ (n * k) * l : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ 4) := by
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg H) hH (n * k)
  rw [← Real.exp_nat_mul] at hpow
  have hprod : ((n * k : ℕ) : ℝ) * p ≤ (p + 2) ^ 3 := by
    rw [Nat.cast_mul, show (3 : ℕ) = 2 + 1 by decide, pow_succ, pow_two]
    gcongr <;> linarith
  have hlog : ((n * k : ℕ) : ℝ) * p + p ≤ (p + 2) ^ 4 := by
    calc
      _ ≤ 2 * (p + 2) ^ 3 := by
        linarith [le_power_budget hp (by decide : 1 ≤ 3)]
      _ ≤ (p + 2) * (p + 2) ^ 3 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  rw [Nat.cast_mul, Nat.cast_pow]
  calc
    _ ≤ Real.exp (((n * k : ℕ) : ℝ) * p) * Real.exp p :=
      mul_le_mul hpow hl (Nat.cast_nonneg _) (Real.exp_nonneg _)
    _ = Real.exp (((n * k : ℕ) : ℝ) * p + p) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr hlog

theorem kernel_inclusion_denominator_mul_le_exp (n k H q l : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hn : (n : ℝ) ≤ p) (hk : (k : ℝ) ≤ p)
    (hH : (H : ℝ) ≤ Real.exp p) (hq : q ≤ H ^ (n * k))
    (hl : (l : ℝ) ≤ Real.exp p) :
    ((q * l : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ 4) := by
  have hql : ((q * l : ℕ) : ℝ) ≤ ((H ^ (n * k) * l : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.mul_le_mul_right l hq)
  exact hql.trans (kernel_inclusion_height_mul_le_exp n k H l hp hn hk hH hl)

theorem kernel_coordinate_factor_le_exp (k H : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hk : (k : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p) :
    (k : ℝ) * H ≤ Real.exp ((p + 2) ^ 2) := by
  have hkexp : (k : ℝ) ≤ Real.exp p :=
    hk.trans (by linarith [Real.add_one_le_exp p])
  calc
    _ ≤ Real.exp p * Real.exp p :=
      mul_le_mul hkexp hH (Nat.cast_nonneg _) (Real.exp_nonneg _)
    _ = Real.exp (p + p) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg p])

theorem kernel_coordinate_succ_factor_le_exp (k H : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hk : (k : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p) :
    ((k : ℝ) + 1) * (H + 1) ≤ Real.exp ((p + 2) ^ 2) := by
  have hkexp : (k : ℝ) + 1 ≤ Real.exp p :=
    (add_le_add hk (le_refl (1 : ℝ))).trans (Real.add_one_le_exp p)
  have hHexp : (H : ℝ) + 1 ≤ Real.exp (p + 1) := by
    have hone : 1 ≤ Real.exp p := Real.one_le_exp_iff.mpr hp
    have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      _ ≤ Real.exp p * 2 := by linarith
      _ ≤ Real.exp p * Real.exp 1 := mul_le_mul_of_nonneg_left htwo (Real.exp_nonneg _)
      _ = _ := (Real.exp_add _ _).symm
  calc
    _ ≤ Real.exp p * Real.exp (p + 1) :=
      mul_le_mul hkexp hHexp (by positivity) (Real.exp_nonneg _)
    _ = Real.exp (p + (p + 1)) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg p])

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι κ L M : Type*} [Fintype κ] [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s t : ℕ}
    (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (w : σ → ℕ)

@[simp] theorem realPolynomialSymbolHom_constant (g : F.realification.Group) :
    F.realPolynomialSymbolHom b ω hF w
      (F.realification.adaptedConstantGroupHom w g) = 1 := by
  apply NilpotentLieBCHGroup.ext
  change F.realPolynomialSymbolMap b ω hF w _ = 0
  rw [F.realPolynomialSymbolMap_eq_zero_iff]
  exact F.realification.polynomialSymbolMap_constant w g.coord

theorem exists_marked_kernel_normalized_factors
    (H : Submodule ℚ L) (hH : F.layer 2 ≤ H)
    (bk : Basis κ ℚ (LinearMap.ker φ.toLinearMap))
    (e p r : (F.realification.adaptedPolynomialFiltration w).Group)
    (hp : realificationLieHom φ
      (coefficients (p.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0) ∈
        (H.map φ.toLinearMap).baseChange ℝ) :
    ∃ (a : ℝ ⊗[ℚ] LinearMap.ker φ.toLinearMap)
      (c : LinearMap.ker φ.toLinearMap)
      (e' p' r' : (F.realification.adaptedPolynomialFiltration w).Group),
      (∀ i, 0 ≤ (bk.baseChange ℝ).repr a i ∧ (bk.baseChange ℝ).repr a i < 1) ∧
      (∀ i, ∃ z : ℤ, bk.repr c i = z) ∧
      e' = e * F.realification.adaptedConstantGroupHom w
        ⟨(LinearMap.ker φ.toLinearMap).subtype.baseChange ℝ a⟩ ∧
      r' = F.realification.adaptedConstantGroupHom w ⟨(1 : ℝ) ⊗ₜ[ℚ] (c : L)⟩ * r ∧
      e' * p' * r' = e * p * r ∧
      F.realPolynomialSymbolHom b ω hF w e' = F.realPolynomialSymbolHom b ω hF w e ∧
      F.realPolynomialSymbolHom b ω hF w p' = F.realPolynomialSymbolHom b ω hF w p ∧
      F.realPolynomialSymbolHom b ω hF w r' = F.realPolynomialSymbolHom b ω hF w r ∧
      F.realPolynomialGroupMap G φ hφ w e' = F.realPolynomialGroupMap G φ hφ w e ∧
      F.realPolynomialGroupMap G φ hφ w p' = F.realPolynomialGroupMap G φ hφ w p ∧
      F.realPolynomialGroupMap G φ hφ w r' = F.realPolynomialGroupMap G φ hφ w r ∧
      coefficients (p'.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 ∈ H.baseChange ℝ := by
  obtain ⟨a, c, ha, hc, hka, hkc, hmid⟩ :=
    F.exists_kernel_constant_factors G φ H hH bk
      (F.realification.adaptedPolynomialConstantHom w p)
      (by simpa only [F.realification.adaptedPolynomialConstantHom_coord] using hp)
  let ka : F.realification.Group := ⟨(LinearMap.ker φ.toLinearMap).subtype.baseChange ℝ a⟩
  let kc : F.realification.Group := ⟨(1 : ℝ) ⊗ₜ[ℚ] (c : L)⟩
  let C := F.realification.adaptedConstantGroupHom w
  let p' := (C ka)⁻¹ * p * (C kc)⁻¹
  have hma : F.realPolynomialGroupMap G φ hφ w (C ka) = 1 := by
    rw [F.realPolynomialGroupMap_constant, hka, map_one]
  have hmc : F.realPolynomialGroupMap G φ hφ w (C kc) = 1 := by
    rw [F.realPolynomialGroupMap_constant, hkc, map_one]
  refine ⟨a, c, e * C ka, p', C kc * r, ha, hc, rfl, rfl, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · dsimp only [p']; group
  · simp only [map_mul, C, F.realPolynomialSymbolHom_constant, mul_one]
  · simp only [p', map_mul, map_inv, C, F.realPolynomialSymbolHom_constant,
      inv_one, one_mul, mul_one]
  · simp only [map_mul, C, F.realPolynomialSymbolHom_constant, one_mul]
  · rw [map_mul, hma, mul_one]
  · simp only [p', map_mul, map_inv, hma, hmc, inv_one, one_mul, mul_one]
  · rw [map_mul, hmc, one_mul]
  · rw [← F.realification.adaptedPolynomialConstantHom_coord]
    simpa only [p', map_mul, map_inv, C,
      F.realification.adaptedPolynomialConstantHom_constant] using hmid

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

theorem exists_controlled_marked_kernel_normalization (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι κ L M : Type*} [Fintype σ] [Fintype ι] [Fintype κ]
      [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      {t : ℕ} (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
      (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)
      (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ (bk : Basis κ ℚ (LinearMap.ker φ.toLinearMap))
        (H l : ℕ) (p : ℝ), 1 ≤ H → 0 < l → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card κ : ℝ) ≤ p →
      (Fintype.card σ : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (b.repr ⁅b i, b j⁆ k) H) →
      (∀ i j, RationalHeightLE (b.repr (bk j : L) i) H) →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
        ∀ (S : Submodule ℚ L), F.layer 2 ≤ S →
        ∀ (T : σ → ℝ), (∀ i, 0 < T i) →
        ∀ e middle r : (F.realification.adaptedPolynomialFiltration w).Group,
        F.PolynomialSlowBound b w T (Real.exp ((p + 2) ^ a)) e →
        F.PolynomialRationalGrid b w l r →
        realificationLieHom φ
          (coefficients (middle.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0) ∈
            (S.map φ.toLinearMap).baseChange ℝ →
        ∃ (u : ℝ ⊗[ℚ] LinearMap.ker φ.toLinearMap)
          (v : LinearMap.ker φ.toLinearMap)
          (e' middle' r' : (F.realification.adaptedPolynomialFiltration w).Group),
          (∀ i, 0 ≤ (bk.baseChange ℝ).repr u i ∧ (bk.baseChange ℝ).repr u i < 1) ∧
          (∀ i, ∃ z : ℤ, bk.repr v i = z) ∧
          e' = e * F.realification.adaptedConstantGroupHom w
            ⟨(LinearMap.ker φ.toLinearMap).subtype.baseChange ℝ u⟩ ∧
          r' = F.realification.adaptedConstantGroupHom w ⟨(1 : ℝ) ⊗ₜ[ℚ] (v : L)⟩ * r ∧
          e' * middle' * r' = e * middle * r ∧
          F.realPolynomialSymbolHom b ω hF w e' = F.realPolynomialSymbolHom b ω hF w e ∧
          F.realPolynomialSymbolHom b ω hF w middle' =
            F.realPolynomialSymbolHom b ω hF w middle ∧
          F.realPolynomialSymbolHom b ω hF w r' = F.realPolynomialSymbolHom b ω hF w r ∧
          F.realPolynomialGroupMap G φ hφ w e' = F.realPolynomialGroupMap G φ hφ w e ∧
          F.realPolynomialGroupMap G φ hφ w middle' =
            F.realPolynomialGroupMap G φ hφ w middle ∧
          F.realPolynomialGroupMap G φ hφ w r' = F.realPolynomialGroupMap G φ hφ w r ∧
          coefficients (middle'.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 ∈
            S.baseChange ℝ ∧
          F.PolynomialSlowBound b w T (Real.exp ((p + C) ^ C)) e' ∧
          F.PolynomialRationalGrid b w m r' := by
  obtain ⟨ce, _, hslow⟩ := exists_polynomial_slow_product_bound s 1 2
  obtain ⟨cr, _, hrational⟩ := exists_polynomial_rational_product_bound s 2
  let Q : Polynomial ℕ := (Polynomial.X + 2) ^ a + (Polynomial.X + 2) ^ 4
  let B : Polynomial ℕ := (Q + Polynomial.C ce) ^ ce + (Q + Polynomial.C cr) ^ cr
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget B
  refine ⟨C, hC, ?_⟩
  intro σ ι κ L M _ _ _ _ _ _ _ t F G φ hφ b ω hF w hw bk H l p hH hl hp
    hι hκ hσ hHp hlp hbracket hkernel
  obtain ⟨q, hq, hqbound, hkb, hkg⟩ := exists_basis_image_bounds_of_height b bk
    (LinearMap.ker φ.toLinearMap).subtype H hkernel
  let P : ℝ := (p + 2) ^ a + (p + 2) ^ 4
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hp4 : p ≤ (p + 2) ^ 4 := by
    apply (show p ≤ p + 2 by linarith).trans
    simpa only [pow_one] using
      pow_le_pow_right₀ (show (1 : ℝ) ≤ p + 2 by linarith) (show 1 ≤ 4 by omega)
  have hpP : p ≤ P := hp4.trans (le_add_of_nonneg_left (by positivity))
  have hden : ((q * l : ℕ) : ℝ) ≤ Real.exp P :=
    (kernel_inclusion_denominator_mul_le_exp (Fintype.card ι) (Fintype.card κ)
      H q l hp hι hκ hHp hqbound hlp).trans
      (Real.exp_le_exp.mpr (le_add_of_nonneg_left (by positivity)))
  have hbudgetP : (P + ce) ^ ce + (P + cr) ^ cr ≤ (p + C) ^ C := by
    simpa [B, Q, P, Polynomial.eval₂_pow] using hbudget p hp
  have heBudget : (P + ce) ^ ce ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (by positivity)).trans hbudgetP
  have hrBudget : (P + cr) ^ cr ≤ (p + C) ^ C :=
    (le_add_of_nonneg_left (by positivity)).trans hbudgetP
  obtain ⟨m, hm, hmp, hqlm, hprod⟩ := hrational F b ω hF w hw H P hH hP
    (hι.trans hpP) (hσ.trans hpP) (hHp.trans (Real.exp_le_exp.mpr hpP)) hbracket
    (q * l) (Nat.mul_pos hq hl) hden
  refine ⟨m, hm, hmp.trans (Real.exp_le_exp.mpr hrBudget),
    (dvd_mul_left l q).trans hqlm, ?_⟩
  intro S hS T hT e middle r he hr hmiddle
  obtain ⟨u, v, e', middle', r', hu, hv, he', hr', hproduct, hsymE, hsymP, hsymR,
    hmarkE, hmarkP, hmarkR, hconstant⟩ :=
    F.exists_marked_kernel_normalized_factors G φ hφ b ω hF w S hS bk
      e middle r hmiddle
  refine ⟨u, v, e', middle', r', hu, hv, he', hr', hproduct, hsymE, hsymP, hsymR,
    hmarkE, hmarkP, hmarkR, hconstant, ?_, ?_⟩
  · let ku : F.realification.Group :=
      ⟨(LinearMap.ker φ.toLinearMap).subtype.baseChange ℝ u⟩
    have hku : ∀ i, |(b.baseChange ℝ).repr ku.coord i| ≤ Real.exp (P + 2) := by
      intro i
      have hcoord := scalarExtension_fractional_coordinates_bound b bk
        (LinearMap.ker φ.toLinearMap).subtype H hkb u hu i
      have hfactor := kernel_coordinate_factor_le_exp (Fintype.card κ) H hp hκ hHp
      have h24 : (p + 2) ^ 2 ≤ (p + 2) ^ 4 :=
        pow_le_pow_right₀ (by linarith) (by omega)
      exact hcoord.trans (hfactor.trans (Real.exp_le_exp.mpr
        (h24.trans (by dsimp [P]; have := pow_nonneg (by linarith : 0 ≤ p + 2) a; linarith))))
    have hcs := F.polynomialSlowBound_constant b w T hT (Real.exp_nonneg _) ku hku
    have hes := F.polynomialSlowBound_mono b w T hT
      (Real.exp_le_exp.mpr (show (p + 2) ^ a ≤ P + 2 by
        dsimp [P]; have := pow_nonneg (by linarith : 0 ≤ p + 2) 4; linarith)) e he
    have hout := hslow F b ω hF w hw H P hH hP (hι.trans hpP) (hσ.trans hpP)
      (hHp.trans (Real.exp_le_exp.mpr hpP)) hbracket T hT
      [e, F.realification.adaptedConstantGroupHom w ku] (by simp)
      (by
        intro z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · simpa only [pow_one] using hes
        · simpa only [pow_one] using hcs)
    have hout' : F.PolynomialSlowBound b w T (Real.exp ((P + ce) ^ ce)) e' := by
      simpa only [List.prod_cons, List.prod_nil, mul_one, ← he', ku] using hout
    exact F.polynomialSlowBound_mono b w T hT (Real.exp_le_exp.mpr heBudget) e' hout'
  · let kv : F.realification.Group := ⟨(1 : ℝ) ⊗ₜ[ℚ] (v : L)⟩
    have hkv := integral_basis_image_realDenominatorGrid b bk
      (LinearMap.ker φ.toLinearMap).subtype q hkg v hv
    have hcs := F.polynomialRationalGrid_constant b w q kv hkv
    have hcs' := F.polynomialRationalGrid_of_dvd b w hq (dvd_mul_right q l) _ hcs
    have hrs := F.polynomialRationalGrid_of_dvd b w hl (dvd_mul_left l q) r hr
    have hout := hprod [F.realification.adaptedConstantGroupHom w kv, r] (by simp)
      (by
        intro z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact hcs'
        · exact hrs)
    simpa only [List.prod_cons, List.prod_nil, mul_one, ← hr', kv] using hout

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FullMarkedNativeFactorization
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι κ ξ L M : Type*} [Fintype ξ] [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s t : ℕ}
    (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (c : Basis κ ℚ M) (τ : κ → ℕ)
    (hG : ∀ j, G.layer j = Submodule.span ℚ (c '' {i | j ≤ τ i}))
    (w : σ → ℕ) (hw : ∀ i, 0 < w i)

include c τ hG hw

theorem exists_marked_refiltered_factors
    (U : LieSubalgebra ℚ F.AssociatedGraded)
    (hU : BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω U.toSubmodule)
    (hsurj : ∀ j, ∀ y ∈ G.layer j, ∃ x ∈ F.layer j, φ x = y)
    (bk : Basis ξ ℚ (LinearMap.ker φ.toLinearMap))
    (e p r : (F.realification.adaptedPolynomialFiltration w).Group)
    (hP : ∀ z : σ → ℝ, eval₂ z (F.realGradedSymbolPolynomial b ω hF w
      (F.realPolynomialSymbolMap b ω hF w p.coord)) ∈ realificationLieSubalgebra U)
    (hconstant : realificationLieHom φ
      (coefficients (p.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0) ∈
        G.realGradedRefiltrationLayer (U.map (F.associatedGradedMap G φ hφ)) 1) :
    ∃ (a : ℝ ⊗[ℚ] LinearMap.ker φ.toLinearMap)
      (v : LinearMap.ker φ.toLinearMap)
      (e' p' r' : (F.realification.adaptedPolynomialFiltration w).Group)
      (q : (F.gradedRefiltration U).realification.PolynomialOrbit w),
      (∀ i, 0 ≤ (bk.baseChange ℝ).repr a i ∧ (bk.baseChange ℝ).repr a i < 1) ∧
      (∀ i, ∃ z : ℤ, bk.repr v i = z) ∧
      e' = e * F.realification.adaptedConstantGroupHom w
        ⟨(LinearMap.ker φ.toLinearMap).subtype.baseChange ℝ a⟩ ∧
      r' = F.realification.adaptedConstantGroupHom w ⟨(1 : ℝ) ⊗ₜ[ℚ] (v : L)⟩ * r ∧
      e' * p' * r' = e * p * r ∧
      F.realPolynomialSymbolHom b ω hF w e' = F.realPolynomialSymbolHom b ω hF w e ∧
      F.realPolynomialSymbolHom b ω hF w p' = F.realPolynomialSymbolHom b ω hF w p ∧
      F.realPolynomialSymbolHom b ω hF w r' = F.realPolynomialSymbolHom b ω hF w r ∧
      F.realPolynomialGroupMap G φ hφ w e' = F.realPolynomialGroupMap G φ hφ w e ∧
      F.realPolynomialGroupMap G φ hφ w p' = F.realPolynomialGroupMap G φ hφ w p ∧
      F.realPolynomialGroupMap G φ hφ w r' = F.realPolynomialGroupMap G φ hφ w r ∧
      VectorPolynomial.map
        (realLieHomToRat (realificationLieHom (F.gradedRefiltrationSubalgebra U).incl)).toLinearMap
        q.log = (p'.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) ∧
      ∀ z : σ → ℝ, NilpotentLieBCHGroup.realificationMap
        (hnil := (F.gradedRefiltration U).lowerCentralSeries_eq_bot)
        (hM := F.lowerCentralSeries_eq_bot) (F.gradedRefiltrationSubalgebra U).incl
        ((F.gradedRefiltration U).realification.polynomialOrbitRealEval w z q) =
          F.adaptedPolynomialRealValueHom w z p' := by
  have hconst : realificationLieHom φ
      (coefficients (p.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0) ∈
        ((F.gradedRefiltrationLayer U 1).map φ.toLinearMap).baseChange ℝ := by
    rw [F.gradedRefiltrationLayer_map G b ω hF c τ hG φ hφ U hU hsurj]
    exact hconstant
  obtain ⟨a, v, e', p', r', ha, hv, he', hr', hprod, hEs, hPs, hRs, heF, hpF, hrF, hp0⟩ :=
    F.exists_marked_kernel_normalized_factors G φ hφ b ω hF w
      (F.gradedRefiltrationLayer U 1) (F.layer_succ_le_gradedRefiltrationLayer U 1)
      bk e p r hconst
  have hP' : ∀ z : σ → ℝ, eval₂ z (F.realGradedSymbolPolynomial b ω hF w
      (F.realPolynomialSymbolMap b ω hF w p'.coord)) ∈ realificationLieSubalgebra U := by
    have hs := congrArg NilpotentLieBCHGroup.coord hPs
    change F.realPolynomialSymbolMap b ω hF w p'.coord =
      F.realPolynomialSymbolMap b ω hF w p.coord at hs
    intro z
    rw [hs]
    exact hP z
  obtain ⟨q, hq, hvalues⟩ := F.exists_native_pointwise_refiltered_orbit_of_constant U
    b ω hF w hw p'.coord hp0 hP'
  exact ⟨a, v, e', p', r', q, ha, hv, he', hr', hprod, hEs, hPs, hRs,
    heF, hpF, hrF, hq, hvalues⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L)

theorem exists_fractional_integral_constant_normalization (g : F.realification.Group) :
    ∃ (a : ℝ ⊗[ℚ] L) (v : L),
      (∀ i, 0 ≤ (b.baseChange ℝ).repr a i ∧ (b.baseChange ℝ).repr a i < 1) ∧
      (∀ i, ∃ z : ℤ, b.repr v i = z) ∧
      ((⟨a⟩ : F.realification.Group)⁻¹ * g *
        (⟨(1 : ℝ) ⊗ₜ[ℚ] v⟩ : F.realification.Group)⁻¹).coord ∈ F.realification.layer 2 := by
  obtain ⟨a, v, hav, ha, hv⟩ := realification_fractional_integer_split b g.coord
  refine ⟨a, v, ha, hv, ?_⟩
  have h := F.realification.bch_triple_sub_sum_mem_next_layer 1 (-a) g.coord
    (-(1 : ℝ) ⊗ₜ[ℚ] v)
    (by rw [F.realification.one_eq_top]; trivial)
    (by rw [F.realification.one_eq_top]; trivial)
  have hz : -a + g.coord + -(1 : ℝ) ⊗ₜ[ℚ] v = 0 := by rw [hav]; abel
  simpa only [hz, sub_zero, NilpotentLieBCHGroup.coord_mul,
    NilpotentLieBCHGroup.coord_inv] using h

theorem exists_fractional_integral_polynomial_normalization
    (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (w : σ → ℕ) (e p r : (F.realification.adaptedPolynomialFiltration w).Group) :
    ∃ (a : ℝ ⊗[ℚ] L) (v : L)
      (e' p' r' : (F.realification.adaptedPolynomialFiltration w).Group),
      (∀ i, 0 ≤ (b.baseChange ℝ).repr a i ∧ (b.baseChange ℝ).repr a i < 1) ∧
      (∀ i, ∃ z : ℤ, b.repr v i = z) ∧
      e' = e * F.realification.adaptedConstantGroupHom w ⟨a⟩ ∧
      r' = F.realification.adaptedConstantGroupHom w ⟨(1 : ℝ) ⊗ₜ[ℚ] v⟩ * r ∧
      e' * p' * r' = e * p * r ∧
      F.realPolynomialSymbolHom b ω hF w e' = F.realPolynomialSymbolHom b ω hF w e ∧
      F.realPolynomialSymbolHom b ω hF w p' = F.realPolynomialSymbolHom b ω hF w p ∧
      F.realPolynomialSymbolHom b ω hF w r' = F.realPolynomialSymbolHom b ω hF w r ∧
      coefficients (p'.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 ∈ F.realification.layer 2 := by
  obtain ⟨a, v, ha, hv, hmid⟩ := F.exists_fractional_integral_constant_normalization b
    (F.realification.adaptedPolynomialConstantHom w p)
  let C := F.realification.adaptedConstantGroupHom w
  let ka : F.realification.Group := ⟨a⟩
  let kr : F.realification.Group := ⟨(1 : ℝ) ⊗ₜ[ℚ] v⟩
  let p' := (C ka)⁻¹ * p * (C kr)⁻¹
  refine ⟨a, v, e * C ka, p', C kr * r, ha, hv, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [p']; group
  · simp only [map_mul, C, F.realPolynomialSymbolHom_constant, mul_one]
  · simp only [p', map_mul, map_inv, C, F.realPolynomialSymbolHom_constant,
      inv_one, one_mul, mul_one]
  · simp only [map_mul, C, F.realPolynomialSymbolHom_constant, one_mul]
  · rw [← F.realification.adaptedPolynomialConstantHom_coord]
    simpa only [p', map_mul, map_inv, C,
      F.realification.adaptedPolynomialConstantHom_constant] using hmid

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι κ ξ L M : Type*} [Fintype σ] [Fintype κ] [Fintype ξ]
    [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M] {s : ℕ}
    (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M s)
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (c : Basis κ ℚ M) (τ : κ → ℕ)
    (hG : ∀ j, G.layer j = Submodule.span ℚ (c '' {i | j ≤ τ i}))
    (w : σ → ℕ) (hw : ∀ i, 0 < w i)

include hw

theorem exists_prescribed_native_refiltered_factorization
    (U : LieSubalgebra ℚ F.AssociatedGraded)
    (hU : BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω U.toSubmodule)
    (hsurj : ∀ j, ∀ y ∈ G.layer j, ∃ x ∈ F.layer j, φ x = y)
    (bk : Basis ξ ℚ (LinearMap.ker φ.toLinearMap))
    (g : (F.realification.adaptedPolynomialFiltration w).Group)
    (E P R : F.RealPolynomialSymbolGroup w)
    (hprod : E * P * R = F.realPolynomialSymbolHom b ω hF w g)
    (hP : P.coord ∈ realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF w U))
    (EF RF : (G.realification.adaptedPolynomialFiltration w).Group)
    (hleft : ((F.realFilteredSymbolGroupMap G φ hφ w E)⁻¹ *
      G.realPolynomialSymbolHom c τ hG w EF).coord ∈ realificationLieSubalgebra
        (G.symbolPointwiseSubalgebra c τ hG w (U.map (F.associatedGradedMap G φ hφ))))
    (hright : (G.realPolynomialSymbolHom c τ hG w RF *
      (F.realFilteredSymbolGroupMap G φ hφ w R)⁻¹).coord ∈ realificationLieSubalgebra
        (G.symbolPointwiseSubalgebra c τ hG w (U.map (F.associatedGradedMap G φ hφ))))
    (hconstant : coefficients
      ((EF⁻¹ * F.realPolynomialGroupMap G φ hφ w g * RF⁻¹).coord :
        VectorPolynomial σ ℚ (ℝ ⊗[ℚ] M)) 0 ∈
      G.realGradedRefiltrationLayer (U.map (F.associatedGradedMap G φ hφ)) 1) :
    ∃ (e p r : (F.realification.adaptedPolynomialFiltration w).Group)
      (q : (F.gradedRefiltration U).realification.PolynomialOrbit w),
      e * p * r = g ∧
      F.realPolynomialGroupMap G φ hφ w e = EF ∧
      F.realPolynomialGroupMap G φ hφ w r = RF ∧
      F.realPolynomialGroupMap G φ hφ w p =
        EF⁻¹ * F.realPolynomialGroupMap G φ hφ w g * RF⁻¹ ∧
      VectorPolynomial.map
        (realLieHomToRat (realificationLieHom (F.gradedRefiltrationSubalgebra U).incl)).toLinearMap
        q.log = (p.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) ∧
      ∀ z : σ → ℝ, NilpotentLieBCHGroup.realificationMap
        (hnil := (F.gradedRefiltration U).lowerCentralSeries_eq_bot)
        (hM := F.lowerCentralSeries_eq_bot) (F.gradedRefiltrationSubalgebra U).incl
        ((F.gradedRefiltration U).realification.polynomialOrbitRealEval w z q) =
          F.adaptedPolynomialRealValueHom w z p := by
  let : Fintype (SymbolBasisIndex w τ) :=
    symbolBasisIndexFintype w τ s hw (G.adaptedBasis_weight_le_step c τ hG)
  have himage := F.symbolPointwiseSubalgebra_map G b ω hF c τ hG φ hφ w U hU
  rw [← himage] at hleft hright
  obtain ⟨e, p, r, hepr, hp, heF, hrF, hpF⟩ :=
    F.exists_prescribed_fast_polynomial_factorization G φ hφ w b ω hF c τ hG hsurj
      (F.symbolPointwiseSubalgebra b ω hF w U) g E P R hprod hP EF RF hleft hright
  have hpvalues := (F.mem_real_symbolPointwiseSubalgebra_iff_values b ω hF w U
    (F.realPolynomialSymbolHom b ω hF w p).coord).mp hp
  have hpc : realificationLieHom φ
      (coefficients (p.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0) ∈
        G.realGradedRefiltrationLayer (U.map (F.associatedGradedMap G φ hφ)) 1 := by
    have hlog := congrArg (fun z => coefficients
      (z.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] M)) 0) hpF
    rw [F.realPolynomialGroupMap_log, coefficients_map] at hlog
    change realificationLieHom φ (coefficients (p.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0) = _ at hlog
    rw [hlog]
    exact hconstant
  obtain ⟨a, v, e', p', r', q, _, _, _, _, hepr', _, _, _, heF', hpF', hrF', hq, hvalues⟩ :=
    F.exists_marked_refiltered_factors G φ hφ b ω hF c τ hG w hw U hU hsurj bk
      e p r hpvalues hpc
  exact ⟨e', p', r', q, hepr'.trans hepr, heF'.trans heF, hrF'.trans hrF,
    hpF'.trans hpF, hq, hvalues⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

theorem exists_controlled_marked_target_normalization (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι L : Type*} [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ (H l : ℕ) (p : ℝ), 1 ≤ H → 0 < l → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (b.repr ⁅b i, b j⁆ k) H) →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
        ∀ (T : σ → ℝ), (∀ i, 0 < T i) →
        ∀ e middle r : (F.realification.adaptedPolynomialFiltration w).Group,
        F.PolynomialSlowBound b w T (Real.exp ((p + 2) ^ a)) e →
        F.PolynomialRationalGrid b w l r →
        ∃ (u : ℝ ⊗[ℚ] L) (v : L)
          (e' middle' r' : (F.realification.adaptedPolynomialFiltration w).Group),
          (∀ i, 0 ≤ (b.baseChange ℝ).repr u i ∧ (b.baseChange ℝ).repr u i < 1) ∧
          (∀ i, ∃ z : ℤ, b.repr v i = z) ∧
          e' = e * F.realification.adaptedConstantGroupHom w ⟨u⟩ ∧
          r' = F.realification.adaptedConstantGroupHom w ⟨(1 : ℝ) ⊗ₜ[ℚ] v⟩ * r ∧
          e' * middle' * r' = e * middle * r ∧
          F.realPolynomialSymbolHom b ω hF w e' = F.realPolynomialSymbolHom b ω hF w e ∧
          F.realPolynomialSymbolHom b ω hF w middle' =
            F.realPolynomialSymbolHom b ω hF w middle ∧
          F.realPolynomialSymbolHom b ω hF w r' = F.realPolynomialSymbolHom b ω hF w r ∧
          coefficients (middle'.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 ∈
            F.realification.layer 2 ∧
          F.PolynomialSlowBound b w T (Real.exp ((p + C) ^ C)) e' ∧
          F.PolynomialRationalGrid b w m r' := by
  obtain ⟨ce, _, hslow⟩ := exists_polynomial_slow_product_bound s a 2
  obtain ⟨cr, _, hrational⟩ := exists_polynomial_rational_product_bound s 2
  let P : Polynomial ℕ := (Polynomial.X + Polynomial.C ce) ^ ce +
    (Polynomial.X + Polynomial.C cr) ^ cr
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro σ ι L _ _ _ _ F b ω hF w hw H l p hH hl hp hι hσ hHp hlp hbracket
  have hbound : (p + ce) ^ ce + (p + cr) ^ cr ≤ (p + C) ^ C := by
    simpa [P, Polynomial.eval₂_pow] using hbudget p hp
  have heBudget : (p + ce) ^ ce ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (by positivity)).trans hbound
  have hrBudget : (p + cr) ^ cr ≤ (p + C) ^ C :=
    (le_add_of_nonneg_left (by positivity)).trans hbound
  obtain ⟨m, hm, hmp, hlm, hprod⟩ :=
    hrational F b ω hF w hw H p hH hp hι hσ hHp hbracket l hl hlp
  refine ⟨m, hm, hmp.trans (Real.exp_le_exp.mpr hrBudget), hlm, ?_⟩
  intro T hT e middle r he hr
  obtain ⟨u, v, e', middle', r', hu, hv, he', hr', hproduct, hsymE, hsymP, hsymR, hconstant⟩ :=
    F.exists_fractional_integral_polynomial_normalization b ω hF w e middle r
  refine ⟨u, v, e', middle', r', hu, hv, he', hr', hproduct, hsymE, hsymP, hsymR,
    hconstant, ?_, ?_⟩
  · let ku : F.realification.Group := ⟨u⟩
    have hku : ∀ i, |(b.baseChange ℝ).repr ku.coord i| ≤ Real.exp ((p + 2) ^ a) := by
      intro i
      rw [abs_of_nonneg (hu i).1]
      exact (hu i).2.le.trans (Real.one_le_exp (by positivity))
    have hcs := F.polynomialSlowBound_constant b w T hT (Real.exp_nonneg _) ku hku
    have hout := hslow F b ω hF w hw H p hH hp hι hσ hHp hbracket T hT
      [e, F.realification.adaptedConstantGroupHom w ku] (by simp)
      (by
        intro z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact he
        · exact hcs)
    have hout' : F.PolynomialSlowBound b w T (Real.exp ((p + ce) ^ ce)) e' := by
      simpa only [List.prod_cons, List.prod_nil, mul_one, ← he', ku] using hout
    exact F.polynomialSlowBound_mono b w T hT (Real.exp_le_exp.mpr heBudget) e' hout'
  · let kv : F.realification.Group := ⟨(1 : ℝ) ⊗ₜ[ℚ] v⟩
    have hkv : (fun i => (b.baseChange ℝ).repr kv.coord i) ∈ realDenominatorGrid 1 := by
      classical
      choose z hz using hv
      refine ⟨z, ?_⟩
      funext i
      change (z i : ℝ) = (1 : ℕ) * (b.baseChange ℝ).repr ((1 : ℝ) ⊗ₜ[ℚ] v) i
      rw [Basis.baseChange_repr_tmul (S := ℝ), hz]
      simp only [Rat.smul_def, Rat.cast_intCast, mul_one, Nat.cast_one, one_mul]
    have hcs := F.polynomialRationalGrid_constant b w 1 kv hkv
    have hcs' := F.polynomialRationalGrid_of_dvd b w (by decide : 0 < 1) (one_dvd l) _ hcs
    have hout := hprod [F.realification.adaptedConstantGroupHom w kv, r] (by simp)
      (by
        intro z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact hcs'
        · exact hr)
    simpa only [List.prod_cons, List.prod_nil, mul_one, ← hr', kv] using hout

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι κ ξ L M : Type*} [Fintype σ] [Fintype κ] [Fintype ξ]
    [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M] {s : ℕ}
    (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M s)
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (c : Basis κ ℚ M) (τ : κ → ℕ)
    (hG : ∀ j, G.layer j = Submodule.span ℚ (c '' {i | j ≤ τ i}))
    (w : σ → ℕ) (hw : ∀ i, 0 < w i)

include hw

theorem exists_full_marked_native_factorization
    (U : LieSubalgebra ℚ F.AssociatedGraded)
    (hU : BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω U.toSubmodule)
    (hsurj : ∀ j, ∀ y ∈ G.layer j, ∃ x ∈ F.layer j, φ x = y)
    (bk : Basis ξ ℚ (LinearMap.ker φ.toLinearMap))
    (g : (F.realification.adaptedPolynomialFiltration w).Group)
    (E P R : F.RealPolynomialSymbolGroup w)
    (hprod : E * P * R = F.realPolynomialSymbolHom b ω hF w g)
    (hP : P.coord ∈ realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF w U))
    (EF RF : (G.realification.adaptedPolynomialFiltration w).Group)
    (hleft : ((F.realFilteredSymbolGroupMap G φ hφ w E)⁻¹ *
      G.realPolynomialSymbolHom c τ hG w EF).coord ∈ realificationLieSubalgebra
        (G.symbolPointwiseSubalgebra c τ hG w (U.map (F.associatedGradedMap G φ hφ))))
    (hright : (G.realPolynomialSymbolHom c τ hG w RF *
      (F.realFilteredSymbolGroupMap G φ hφ w R)⁻¹).coord ∈ realificationLieSubalgebra
        (G.symbolPointwiseSubalgebra c τ hG w (U.map (F.associatedGradedMap G φ hφ)))) :
    ∃ (a : ℝ ⊗[ℚ] M) (v : M)
      (EF' RF' : (G.realification.adaptedPolynomialFiltration w).Group)
      (e p r : (F.realification.adaptedPolynomialFiltration w).Group)
      (q : (F.gradedRefiltration U).realification.PolynomialOrbit w),
      (∀ i, 0 ≤ (c.baseChange ℝ).repr a i ∧ (c.baseChange ℝ).repr a i < 1) ∧
      (∀ i, ∃ z : ℤ, c.repr v i = z) ∧
      EF' = EF * G.realification.adaptedConstantGroupHom w ⟨a⟩ ∧
      RF' = G.realification.adaptedConstantGroupHom w ⟨(1 : ℝ) ⊗ₜ[ℚ] v⟩ * RF ∧
      G.realPolynomialSymbolHom c τ hG w EF' = G.realPolynomialSymbolHom c τ hG w EF ∧
      G.realPolynomialSymbolHom c τ hG w RF' = G.realPolynomialSymbolHom c τ hG w RF ∧
      e * p * r = g ∧
      F.realPolynomialGroupMap G φ hφ w e = EF' ∧
      F.realPolynomialGroupMap G φ hφ w r = RF' ∧
      F.realPolynomialGroupMap G φ hφ w p =
        EF'⁻¹ * F.realPolynomialGroupMap G φ hφ w g * RF'⁻¹ ∧
      VectorPolynomial.map
        (realLieHomToRat (realificationLieHom (F.gradedRefiltrationSubalgebra U).incl)).toLinearMap
        q.log = (p.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) ∧
      ∀ z : σ → ℝ, NilpotentLieBCHGroup.realificationMap
        (hnil := (F.gradedRefiltration U).lowerCentralSeries_eq_bot)
        (hM := F.lowerCentralSeries_eq_bot) (F.gradedRefiltrationSubalgebra U).incl
        ((F.gradedRefiltration U).realification.polynomialOrbitRealEval w z q) =
          F.adaptedPolynomialRealValueHom w z p := by
  let mg := F.realPolynomialGroupMap G φ hφ w g
  obtain ⟨a, v, EF', PH', RF', ha, hv, hEF, hRF, hmarkedProd, hESym, _, hRSym, hsecond⟩ :=
    G.exists_fractional_integral_polynomial_normalization c τ hG w
      EF (EF⁻¹ * mg * RF⁻¹) RF
  have hmarkedProd' : EF' * PH' * RF' = mg := hmarkedProd.trans (by group)
  have hmiddle : PH' = EF'⁻¹ * mg * RF'⁻¹ := by
    calc
      PH' = EF'⁻¹ * (EF' * PH' * RF') * RF'⁻¹ := by group
      _ = _ := by rw [hmarkedProd']
  have hfirst : coefficients (PH'.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] M)) 0 ∈
      G.realGradedRefiltrationLayer (U.map (F.associatedGradedMap G φ hφ)) 1 :=
    Submodule.baseChange_mono ℝ
      (G.layer_succ_le_gradedRefiltrationLayer (U.map (F.associatedGradedMap G φ hφ)) 1) hsecond
  rw [hmiddle] at hfirst
  have hleft' : ((F.realFilteredSymbolGroupMap G φ hφ w E)⁻¹ *
      G.realPolynomialSymbolHom c τ hG w EF').coord ∈ realificationLieSubalgebra
        (G.symbolPointwiseSubalgebra c τ hG w (U.map (F.associatedGradedMap G φ hφ))) := by
    simpa only [hESym] using hleft
  have hright' : (G.realPolynomialSymbolHom c τ hG w RF' *
      (F.realFilteredSymbolGroupMap G φ hφ w R)⁻¹).coord ∈ realificationLieSubalgebra
        (G.symbolPointwiseSubalgebra c τ hG w (U.map (F.associatedGradedMap G φ hφ))) := by
    simpa only [hRSym] using hright
  obtain ⟨e, p, r, q, hprod', he, hr, hp, hq, hvalues⟩ :=
    F.exists_prescribed_native_refiltered_factorization G φ hφ b ω hF c τ hG w hw
      U hU hsurj bk g E P R hprod hP EF' RF' hleft' hright' hfirst
  exact ⟨a, v, EF', RF', e, p, r, q, ha, hv, hEF, hRF, hESym, hRSym,
    hprod', he, hr, hp, hq, hvalues⟩

theorem exists_fixed_marked_native_factorizations
    (U : LieSubalgebra ℚ F.AssociatedGraded)
    (hU : BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω U.toSubmodule)
    (hsurj : ∀ j, ∀ y ∈ G.layer j, ∃ x ∈ F.layer j, φ x = y)
    (bk : Basis ξ ℚ (LinearMap.ker φ.toLinearMap))
    (X EF RF : (G.realification.adaptedPolynomialFiltration w).Group) :
    ∃ (a : ℝ ⊗[ℚ] M) (v : M)
      (EF' RF' : (G.realification.adaptedPolynomialFiltration w).Group),
      (∀ i, 0 ≤ (c.baseChange ℝ).repr a i ∧ (c.baseChange ℝ).repr a i < 1) ∧
      (∀ i, ∃ z : ℤ, c.repr v i = z) ∧
      EF' = EF * G.realification.adaptedConstantGroupHom w ⟨a⟩ ∧
      RF' = G.realification.adaptedConstantGroupHom w ⟨(1 : ℝ) ⊗ₜ[ℚ] v⟩ * RF ∧
      G.realPolynomialSymbolHom c τ hG w EF' = G.realPolynomialSymbolHom c τ hG w EF ∧
      G.realPolynomialSymbolHom c τ hG w RF' = G.realPolynomialSymbolHom c τ hG w RF ∧
      ∀ (g : (F.realification.adaptedPolynomialFiltration w).Group),
        F.realPolynomialGroupMap G φ hφ w g = X →
        ∀ (E P R : F.RealPolynomialSymbolGroup w),
          E * P * R = F.realPolynomialSymbolHom b ω hF w g →
          P.coord ∈ realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF w U) →
          ((F.realFilteredSymbolGroupMap G φ hφ w E)⁻¹ *
            G.realPolynomialSymbolHom c τ hG w EF).coord ∈ realificationLieSubalgebra
              (G.symbolPointwiseSubalgebra c τ hG w
                (U.map (F.associatedGradedMap G φ hφ))) →
          (G.realPolynomialSymbolHom c τ hG w RF *
            (F.realFilteredSymbolGroupMap G φ hφ w R)⁻¹).coord ∈ realificationLieSubalgebra
              (G.symbolPointwiseSubalgebra c τ hG w
                (U.map (F.associatedGradedMap G φ hφ))) →
          ∃ (e p r : (F.realification.adaptedPolynomialFiltration w).Group)
            (q : (F.gradedRefiltration U).realification.PolynomialOrbit w),
            e * p * r = g ∧
            F.realPolynomialGroupMap G φ hφ w e = EF' ∧
            F.realPolynomialGroupMap G φ hφ w r = RF' ∧
            F.realPolynomialGroupMap G φ hφ w p = EF'⁻¹ * X * RF'⁻¹ ∧
            VectorPolynomial.map
              (realLieHomToRat (realificationLieHom
                (F.gradedRefiltrationSubalgebra U).incl)).toLinearMap q.log =
              (p.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) ∧
            ∀ z : σ → ℝ, NilpotentLieBCHGroup.realificationMap
              (hnil := (F.gradedRefiltration U).lowerCentralSeries_eq_bot)
              (hM := F.lowerCentralSeries_eq_bot) (F.gradedRefiltrationSubalgebra U).incl
              ((F.gradedRefiltration U).realification.polynomialOrbitRealEval w z q) =
                F.adaptedPolynomialRealValueHom w z p := by
  obtain ⟨a, v, EF', PH', RF', ha, hv, hEF, hRF, hmarkedProd, hESym, _, hRSym, hsecond⟩ :=
    G.exists_fractional_integral_polynomial_normalization c τ hG w
      EF (EF⁻¹ * X * RF⁻¹) RF
  have hmarkedProd' : EF' * PH' * RF' = X := hmarkedProd.trans (by group)
  have hmiddle : PH' = EF'⁻¹ * X * RF'⁻¹ := by
    calc
      PH' = EF'⁻¹ * (EF' * PH' * RF') * RF'⁻¹ := by group
      _ = _ := by rw [hmarkedProd']
  have hfirst : coefficients (PH'.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] M)) 0 ∈
      G.realGradedRefiltrationLayer (U.map (F.associatedGradedMap G φ hφ)) 1 :=
    Submodule.baseChange_mono ℝ
      (G.layer_succ_le_gradedRefiltrationLayer (U.map (F.associatedGradedMap G φ hφ)) 1) hsecond
  rw [hmiddle] at hfirst
  refine ⟨a, v, EF', RF', ha, hv, hEF, hRF, hESym, hRSym, ?_⟩
  intro g hg E P R hprod hP hleft hright
  have hleft' : ((F.realFilteredSymbolGroupMap G φ hφ w E)⁻¹ *
      G.realPolynomialSymbolHom c τ hG w EF').coord ∈ realificationLieSubalgebra
        (G.symbolPointwiseSubalgebra c τ hG w (U.map (F.associatedGradedMap G φ hφ))) := by
    simpa only [hESym] using hleft
  have hright' : (G.realPolynomialSymbolHom c τ hG w RF' *
      (F.realFilteredSymbolGroupMap G φ hφ w R)⁻¹).coord ∈ realificationLieSubalgebra
        (G.symbolPointwiseSubalgebra c τ hG w (U.map (F.associatedGradedMap G φ hφ))) := by
    simpa only [hRSym] using hright
  have hconstant : coefficients
      ((EF'⁻¹ * F.realPolynomialGroupMap G φ hφ w g * RF'⁻¹).coord :
        VectorPolynomial σ ℚ (ℝ ⊗[ℚ] M)) 0 ∈
      G.realGradedRefiltrationLayer (U.map (F.associatedGradedMap G φ hφ)) 1 := by
    simpa only [hg] using hfirst
  obtain ⟨e, p, r, q, hprod', he, hr, hp, hq, hvalues⟩ :=
    F.exists_prescribed_native_refiltered_factorization G φ hφ b ω hF c τ hG w hw
      U hU hsurj bk g E P R hprod hP EF' RF' hleft' hright' hconstant
  exact ⟨e, p, r, q, hprod', he, hr, hp.trans (by rw [hg]), hq, hvalues⟩

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.ReducedTwistedTranslationBudget
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialTranslationLie

open scoped NNReal

theorem exists_weightedTranslationBuffered_scalar_budget (d : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (n N : ℕ) (p L M : ℝ),
      0 ≤ p → (n : ℝ) ≤ p → N ≤ n + (n + 1) ^ d →
      0 ≤ L → 0 ≤ M → L ≤ Real.exp p → M ≤ Real.exp p →
      ((n + (n + 1) ^ d + d.factorial + 2 * d + 1 : ℕ) : ℝ) ≤ (p + C) ^ C ∧
      2 * max (8 * weightedTranslationDisplacementConstant d n N)
        ((L + 2 * Real.pi * (1 + M * n * d)) *
          weightedTranslationDisplacementConstant d n N) ≤ Real.exp ((p + C) ^ C) := by
  obtain ⟨Z, hZ, hlog⟩ := exists_bchLogMetricConstant_exp_bound d
  let X : Polynomial ℕ := Polynomial.X
  let Q := X + (X + 1) ^ d + Polynomial.C (d.factorial + 2 * d + 1)
  let K := Polynomial.C d *
    (1 + (X + 1) * (Polynomial.C (d + 1) * (X + 2) ^ d) * Polynomial.C d) ^ d
  let P := Q + K + (Q + Polynomial.C Z) ^ Z + 3 * X + Polynomial.C (d + 15)
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro n N p L M hp hn hN hL hM hLp hMp
  let q : ℝ := p + (p + 1) ^ d + (d.factorial + 2 * d + 1 : ℕ)
  let k : ℝ := d * (1 + (p + 1) * (((d : ℝ) + 1) * (p + 2) ^ d) * d) ^ d
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have htotal : q + k + (q + Z) ^ Z + 3 * p + (d + 15 : ℕ) ≤ (p + C) ^ C := by
    simpa [X, Q, K, P, q, k, Polynomial.eval₂_pow, Nat.cast_add, Nat.cast_mul] using hbudget p hp
  have hgeom : ((n + (n + 1) ^ d + d.factorial + 2 * d + 1 : ℕ) : ℝ) ≤ q := by
    have hpow : ((n : ℝ) + 1) ^ d ≤ (p + 1) ^ d :=
      pow_le_pow_left₀ (by positivity) (by linarith) d
    dsimp [q]
    push_cast
    linarith
  have hdim : (N : ℝ) ≤ q := by
    apply (Nat.cast_le.mpr hN).trans
    have hh : ((n + (n + 1) ^ d : ℕ) : ℝ) ≤
        ((n + (n + 1) ^ d + d.factorial + 2 * d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + (n + 1)^d ≤ n + (n+1)^d + d.factorial + 2*d + 1)
    exact hh.trans hgeom
  have hHq : ((2 * d + 1 : ℕ) : ℝ) ≤ q := by
    dsimp [q]
    have hd0 := Nat.cast_nonneg (α := ℝ) d.factorial
    have hpow : 0 ≤ (p + 1) ^ d := by positivity
    push_cast
    linarith
  have hHexp : ((2 * d + 1 : ℕ) : ℝ) ≤ Real.exp q :=
    hHq.trans (by linarith [Real.add_one_le_exp q])
  have hlogbound := hlog N (2 * d + 1) q hq hdim hHexp
  have hshear : (polynomialShearDisplacementBound d (n + 1) 1 : ℝ) ≤ k := by
    dsimp [polynomialShearDisplacementBound, k]
    push_cast
    simp only [one_pow, mul_one]
    simp only [add_assoc, one_add_one_eq_two]
    gcongr
  have hshear1 : (polynomialShearDisplacementBound d (n + 1) 1 : ℝ) + 1 ≤ Real.exp k := by
    linarith [Real.add_one_le_exp k]
  have hv : 0 ≤ (q + Z) ^ Z + 1 := by positivity
  have hlog1 : (bchLogMetricConstant d N (2 * d + 1) 1 : ℝ) + 1 ≤
      Real.exp ((q + Z) ^ Z + 2) := by
    have hh := one_add_le_exp_succ hv hlogbound
    simpa only [add_comm (1 : ℝ), add_assoc, one_add_one_eq_two] using hh
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hdisp : weightedTranslationDisplacementConstant d n N ≤
      Real.exp (k + (q + Z) ^ Z + 3) := by
    unfold weightedTranslationDisplacementConstant
    calc
      _ ≤ Real.exp 1 * Real.exp k * Real.exp ((q + Z) ^ Z + 2) := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hnp : (n : ℝ) ≤ Real.exp p := hn.trans (by linarith [Real.add_one_le_exp p])
  have hdp : (d : ℝ) ≤ Real.exp d := by linarith [Real.add_one_le_exp (d : ℝ)]
  have hprod : M * (n : ℝ) * d ≤ Real.exp (2 * p + d) := by
    calc
      _ ≤ Real.exp p * Real.exp p * Real.exp d := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hprod1 : 1 + M * (n : ℝ) * d ≤ Real.exp (2 * p + d + 1) :=
    one_add_le_exp_succ (by positivity) hprod
  have hpi : 2 * Real.pi ≤ Real.exp 8 := by
    have hp4 := Real.pi_le_four
    linarith [Real.add_one_le_exp (8 : ℝ)]
  have hphase : 2 * Real.pi * (1 + M * (n : ℝ) * d) ≤ Real.exp (2 * p + d + 9) := by
    calc
      _ ≤ Real.exp 8 * Real.exp (2 * p + d + 1) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hsum : L + 2 * Real.pi * (1 + M * (n : ℝ) * d) ≤ Real.exp (3 * p + d + 10) := by
    have hh := add_le_exp_add_one hp (by positivity : 0 ≤ 2 * p + d + 9) hLp hphase
    convert hh using 1; congr 1; ring
  have height : (8 : ℝ) ≤ Real.exp (3 * p + d + 10) := by
    have hh := Real.add_one_le_exp (3 * p + d + 10)
    have hd0 := Nat.cast_nonneg (α := ℝ) d
    linarith
  have hmax : max (8 * weightedTranslationDisplacementConstant d n N)
      ((L + 2 * Real.pi * (1 + M * n * d)) * weightedTranslationDisplacementConstant d n N) ≤
        Real.exp (3 * p + d + 10) * Real.exp (k + (q + Z) ^ Z + 3) := by
    apply max_le
    · exact mul_le_mul height hdisp (weightedTranslationDisplacementConstant_pos _ _ _).le (Real.exp_nonneg _)
    · exact mul_le_mul hsum hdisp (weightedTranslationDisplacementConstant_pos _ _ _).le (Real.exp_nonneg _)
  constructor
  · apply hgeom.trans
    have hz : 0 ≤ (q + Z) ^ Z := by positivity
    have hd0 := Nat.cast_nonneg (α := ℝ) (d + 15)
    linarith
  · calc
      _ ≤ 2 * (Real.exp (3 * p + d + 10) * Real.exp (k + (q + Z) ^ Z + 3)) :=
        mul_le_mul_of_nonneg_left hmax (by norm_num)
      _ ≤ Real.exp 1 * (Real.exp (3 * p + d + 10) * Real.exp (k + (q + Z) ^ Z + 3)) :=
        mul_le_mul_of_nonneg_right htwo (by positivity)
      _ = Real.exp (k + (q + Z) ^ Z + 3 * p + d + 14) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((p + C) ^ C) := by
        apply Real.exp_le_exp.mpr
        push_cast at htotal
        linarith

theorem exists_weightedTranslationBuffered_budget (d : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {m : ℕ} (w : Fin m → ℕ) (hw : ∀ i, 0 < w i)
      (hwd : ∀ i, w i ≤ d) [Fintype (WeightedBasisIndex w d)]
      (Ψ : PatchKernel m) (M : ℝ≥0) (p : ℝ),
      0 ≤ p → (m : ℝ) ≤ p → (Ψ.lip : ℝ) ≤ Real.exp p → (M : ℝ) ≤ Real.exp p →
      (weightedTranslationNilmanifold w d hw hwd).GeometryComplexityLE ((p + C) ^ C) ∧
      ((2 * bufferedTranslationTermLip w d Ψ M : ℝ≥0) : ℝ) ≤ Real.exp ((p + C) ^ C) := by
  obtain ⟨C, hC, hbound⟩ := exists_weightedTranslationBuffered_scalar_budget d
  refine ⟨C, hC, ?_⟩
  intro m w hw hwd _ Ψ M p hp hm hΨ hM
  have hcard : Fintype.card (WeightedBasisIndex w d) ≤ m + (m + 1) ^ d := by
    simpa only [Fintype.card_fin] using weightedBasisIndex_card_le w d hw
  obtain ⟨hgeometry, hlip⟩ := hbound m (Fintype.card (WeightedBasisIndex w d)) p
    Ψ.lip M hp hm hcard Ψ.lip.coe_nonneg M.coe_nonneg hΨ hM
  constructor
  · apply RationalFilteredNilmanifold.GeometryComplexityLE.mono
      (weightedTranslationNilmanifold w d hw hwd)
      (weightedTranslationNilmanifold_complexity_budget w d hw hwd)
    simpa only [Fintype.card_fin] using hgeometry
  · change 2 * max (8 * weightedTranslationDisplacementConstant d m
        (Fintype.card (WeightedBasisIndex w d)))
      (((Ψ.lip : ℝ) + 2 * Real.pi * (1 + (M : ℝ) * m * d)) *
        weightedTranslationDisplacementConstant d m
          (Fintype.card (WeightedBasisIndex w d))) ≤ _
    exact hlip

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie

open scoped NNReal TensorProduct

theorem twistedBufferedTranslation_log_bound {m : ℕ} (w : Fin m → ℕ) (d : ℕ)
    [Fintype (WeightedBasisIndex w d)] (Ψ : PatchKernel m) (A K : ℝ≥0)
    {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hB : ((2 * bufferedTranslationTermLip w d Ψ A : ℝ≥0) : ℝ) ≤ Real.exp r)
    (hK : (K : ℝ) ≤ Real.exp p) :
    Real.log (3 + ((2 * twistedBufferedTranslationTermLip w d Ψ A K : ℝ≥0) : ℝ)) ≤
      p + r + 6 := by
  let B : ℝ := bufferedTranslationTermLip w d Ψ A
  let C : ℝ := translationDisplacementNN w d
  have hBn : 0 ≤ B := NNReal.coe_nonneg _
  have hCn : 0 ≤ C := NNReal.coe_nonneg _
  have hCB : C ≤ B := by
    have hh : 8 * C ≤ B := le_max_left _ _
    linarith
  change 2 * B ≤ Real.exp r at hB
  have hBe : B ≤ Real.exp r := by linarith
  have hCe : C ≤ Real.exp r := hCB.trans hBe
  have hBpr : B ≤ Real.exp (p + r) :=
    hBe.trans (Real.exp_le_exp.mpr (by linarith))
  have hCpr : C ≤ Real.exp (p + r) := hCB.trans hBpr
  have hKC : (K : ℝ) * C ≤ Real.exp (p + r) := by
    rw [Real.exp_add]
    exact mul_le_mul hK hCe hCn (Real.exp_nonneg _)
  have hmax : max (2 * C) (B + (K : ℝ) * C) ≤ 2 * Real.exp (p + r) := by
    exact max_le (by linarith) (by linarith)
  have hfour : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  have hLip : ((2 * twistedBufferedTranslationTermLip w d Ψ A K : ℝ≥0) : ℝ) ≤
      Real.exp (p + r + 3) := by
    change 2 * max (2 * C) (B + (K : ℝ) * C) ≤ _
    calc
      _ ≤ 4 * Real.exp (p + r) := by linarith
      _ ≤ Real.exp 3 * Real.exp (p + r) :=
        mul_le_mul_of_nonneg_right hfour (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  calc
    _ ≤ 4 * Real.exp (p + r + 3) := by
      linarith [Real.one_le_exp (show 0 ≤ p + r + 3 by linarith)]
    _ ≤ Real.exp 3 * Real.exp (p + r + 3) :=
      mul_le_mul_of_nonneg_right hfour (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem exists_weightedTwistedTranslation_budget (d : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {m : ℕ} (w : Fin m → ℕ) (hw : ∀ i, 0 < w i)
      (hwd : ∀ i, w i ≤ d) [Fintype (WeightedBasisIndex w d)]
      (M : ℕ) (hM : 0 < M) (Ψ : PatchKernel m) (A K : ℝ≥0) (p : ℝ),
      0 ≤ p → (m : ℝ) ≤ p → (M : ℝ) ≤ Real.exp p →
      (Ψ.lip : ℝ) ≤ Real.exp p → (A : ℝ) ≤ Real.exp p → (K : ℝ) ≤ Real.exp p →
      (weightedTranslationResidueNilmanifold w d hw hwd M hM).GeometryComplexityLE
        ((p + C) ^ C) ∧
      Real.log (3 + ((2 * twistedBufferedTranslationTermLip w d Ψ A K : ℝ≥0) : ℝ)) ≤
        (p + C) ^ C := by
  obtain ⟨a, _, hbuffer⟩ := exists_weightedTranslationBuffered_budget d
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + Polynomial.C a) ^ a + X + 6)
  refine ⟨C, hC, ?_⟩
  intro m w hw hwd _ M hM Ψ A K p hp hm hMp hΨ hA hK
  obtain ⟨hG, hB⟩ := hbuffer w hw hwd Ψ A p hp hm hΨ hA
  have hbound : (p + a) ^ a + p + 6 ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  have hlogM : Real.log (M : ℝ) ≤ p :=
    (Real.log_le_iff_le_exp (Nat.cast_pos.mpr hM)).mpr hMp
  constructor
  · apply RationalFilteredNilmanifold.GeometryComplexityLE.mono
      (weightedTranslationResidueNilmanifold w d hw hwd M hM)
      (weightedTranslationResidueNilmanifold_complexity_add_log w d hw hwd M hM hG)
    linarith
  · exact (twistedBufferedTranslation_log_bound w d Ψ A K hp (by positivity) hB hK).trans
      (by linarith)

theorem exists_weightedTranslationTwistedNiltest_budget (d : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {m : ℕ} (w : Fin m → ℕ) (hw : ∀ i, 0 < w i)
      (hwd : ∀ i, w i ≤ d) [Fintype (WeightedBasisIndex w d)]
      [TopologicalSpace (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [T2Space (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      (M : ℕ) (hM : 0 < M) {U : Type*} (ω : U → ℕ) (hd : 0 < d)
      (Ψ : PatchKernel m) (D₀ : MvPolynomial (Fin m) ℝ) (A K : ℝ≥0)
      (hdegree : D₀.totalDegree ≤ d) (hD : realPolynomialMass D₀ ≤ A)
      (T : (Fin m → ℝ) → (Fin m → ZMod M) → ℂ)
      (hT : ∀ x r, ‖T x r‖ ≤ 1) (hLip : ∀ r, LipschitzWith K (fun x => T x r))
      (q : (weightedFiltration w d hwd).realification.PolynomialOrbit ω) (p : ℝ),
      0 ≤ p → (m : ℝ) ≤ p → (M : ℝ) ≤ Real.exp p →
      (Ψ.lip : ℝ) ≤ Real.exp p → (A : ℝ) ≤ Real.exp p → (K : ℝ) ≤ Real.exp p →
      (weightedTranslationTwistedNiltest w d hw hwd M hM ω hd Ψ D₀ A K hdegree hD
        T hT hLip q).ComplexityLE ((p + C) ^ C) := by
  obtain ⟨C, hC, hbudget⟩ := exists_weightedTwistedTranslation_budget d
  refine ⟨C, hC, ?_⟩
  intro m w hw hwd _ _ _ _ _ M hM U ω hd Ψ D₀ A K hdegree hD T hT hLip q p
    hp hm hMp hΨ hA hK
  obtain ⟨hgeometry, hbound⟩ := hbudget w hw hwd M hM Ψ A K p hp hm hMp hΨ hA hK
  exact weightedTranslationTwistedNiltest_complexity w d hw hwd M hM ω hd Ψ D₀ A K
    hdegree hD T hT hLip q hgeometry hbound

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie

open scoped NNReal

theorem exists_majorRationalLift_detection_budget (d : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {U : Type*} [Fintype U] {m : ℕ}
      (w : Fin m → ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
      [Fintype (WeightedBasisIndex w d)] (M : ℕ) (hM : 0 < M)
      (Ψ : PatchKernel m) (a : Fin m → ℤ) (p : ℝ),
      0 ≤ p → ((Fintype.card U + m : ℕ) : ℝ) ≤ p →
      (M : ℝ) ≤ Real.exp p → (Ψ.lip : ℝ) ≤ Real.exp p →
      (∀ i, |(a i : ℝ)| ≤ Real.exp p) →
      (weightedTranslationResidueNilmanifold w d hw hwd M hM).GeometryComplexityLE
        ((p + C) ^ C) ∧
      Real.log (3 + ((2 * twistedBufferedTranslationTermLip w d Ψ
        (((Fintype.card U + m + 1 : ℕ) : ℝ≥0) ^ d)
        (rationalLiftCharacterTwistLip M a) : ℝ≥0) : ℝ)) ≤ (p + C) ^ C := by
  obtain ⟨b, _, htwisted⟩ := exists_weightedTwistedTranslation_budget d
  let X : Polynomial ℕ := Polynomial.X
  let Q : Polynomial ℕ :=
    (Polynomial.C (d + 2) * (X + 1) + 8 + Polynomial.C b) ^ b
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget Q
  refine ⟨C, hC, ?_⟩
  intro U _ m w hw hwd _ M hM Ψ a p hp hdim hMexp hΨ ha
  let q : ℝ := majorRationalLiftInputScale d p
  have hq := majorRationalLiftInputScale_bounds d p hp
  have hmp : (m : ℝ) ≤ p := by
    have hsum : (m : ℝ) ≤ ((Fintype.card U + m : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_left m (Fintype.card U)
    exact hsum.trans hdim
  let B : ℝ≥0 := ((Fintype.card U + m + 1 : ℕ) : ℝ≥0) ^ d
  have hB : (B : ℝ) ≤ Real.exp q :=
    majorRationalLiftInputScale_mass d p hp (Fintype.card U) m hdim
  have hK : (rationalLiftCharacterTwistLip M a : ℝ) ≤ Real.exp q := by
    apply (rationalLiftCharacterTwistLip_le_exp_of_dim M hM a p p hmp ha).trans
    apply Real.exp_le_exp.mpr
    change p + p + 8 ≤ majorRationalLiftInputScale d p
    linarith [hq.2.2]
  obtain ⟨hgeometry, hlog⟩ := htwisted w hw hwd M hM Ψ B
    (rationalLiftCharacterTwistLip M a) q hq.1 (hmp.trans hq.2.1)
    (hMexp.trans (Real.exp_le_exp.mpr hq.2.1))
    (hΨ.trans (Real.exp_le_exp.mpr hq.2.1)) hB hK
  have hcost : (q + b) ^ b ≤ (p + C) ^ C := by
    simpa [Q, X, q, majorRationalLiftInputScale, Polynomial.eval₂_pow] using hbudget p hp
  exact ⟨RationalFilteredNilmanifold.GeometryComplexityLE.mono _ hgeometry hcost,
    hlog.trans hcost⟩

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie

open scoped NNReal

theorem exists_reducedTwistedTranslation_budget (d : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (U : Type*) [Fintype U] {m : ℕ}
      (w : Fin m → ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
      [Fintype (WeightedBasisIndex w d)]
      (M : ℕ) (hM : 0 < M) (Ψ : PatchKernel m) (K : ℝ≥0) (p : ℝ),
      0 ≤ p → ((Fintype.card U + m : ℕ) : ℝ) ≤ p →
      (M : ℝ) ≤ Real.exp p → (Ψ.lip : ℝ) ≤ Real.exp p →
      (K : ℝ) ≤ Real.exp p →
      (weightedTranslationResidueNilmanifold w d hw hwd M hM).GeometryComplexityLE
        ((p + C) ^ C) ∧
      Real.log (3 + ((2 * twistedBufferedTranslationTermLip w d Ψ
        (((Fintype.card U + m + 1 : ℕ) : ℝ≥0) ^ d) K : ℝ≥0) : ℝ)) ≤
        (p + C) ^ C := by
  obtain ⟨a, _, hbudget⟩ := exists_weightedTwistedTranslation_budget d
  let X : Polynomial ℕ := Polynomial.X
  let Q := (Polynomial.C (d + 1) * (X + 1) + Polynomial.C a) ^ a
  obtain ⟨C, hC, hCbudget⟩ := exists_natPolynomial_eval_budget Q
  refine ⟨C, hC, ?_⟩
  intro U _ m w hw hwd _ M hM Ψ K p hp hdim hMp hΨ hK
  let B : ℝ≥0 := ((Fintype.card U + m + 1 : ℕ) : ℝ≥0) ^ d
  let q : ℝ := (d + 1 : ℕ) * (p + 1)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := by
    dsimp [q]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hm : (m : ℝ) ≤ q := by
    have hh : (m : ℝ) ≤ (Fintype.card U + m : ℕ) := by
      exact_mod_cast Nat.le_add_left m (Fintype.card U)
    exact hh.trans (hdim.trans hpq)
  have hB : (B : ℝ) ≤ Real.exp q := by
    have hb : ((Fintype.card U + m + 1 : ℕ) : ℝ) ≤ Real.exp (p + 1) := by
      push_cast at hdim ⊢
      linarith [Real.add_one_le_exp (p + 1)]
    calc
      (B : ℝ) ≤ (Real.exp (p + 1)) ^ d := by
        change (((Fintype.card U + m + 1 : ℕ) : ℝ) ^ d) ≤ _
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hb d
      _ = Real.exp ((d : ℝ) * (p + 1)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp q := by apply Real.exp_le_exp.mpr; dsimp [q]; push_cast; nlinarith
  obtain ⟨hgeometry, hlog⟩ := hbudget w hw hwd M hM Ψ B K q hq hm
    (hMp.trans (Real.exp_le_exp.mpr hpq)) (hΨ.trans (Real.exp_le_exp.mpr hpq))
    hB (hK.trans (Real.exp_le_exp.mpr hpq))
  have hcost : (q + a) ^ a ≤ (p + C) ^ C := by
    simpa [Q, X, q, Polynomial.eval₂_pow] using hCbudget p hp
  exact ⟨RationalFilteredNilmanifold.GeometryComplexityLE.mono _ hgeometry hcost,
    hlog.trans hcost⟩

end Erdos3.PolynomialTranslationLie

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.CanonicalReducedMajorTwistedNiltest
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial Module
open scoped NNReal TensorProduct

variable {U : Type*} {m : ℕ}

theorem majorZeroParameterSlice_eq (D : MvPolynomial (U ⊕ Fin m) ℝ) :
    specializeMajorParameters (RingHom.id ℝ) D 0 =
      aeval (Sum.elim (fun _ : U => (0 : MvPolynomial (Fin m) ℝ)) X) D := by
  simp only [specializeMajorParameters, RingHom.comp_id, Pi.zero_apply, map_zero]
  rfl

theorem majorZeroParameterSlice_mass (D : MvPolynomial (U ⊕ Fin m) ℝ) :
    realPolynomialMass (specializeMajorParameters (RingHom.id ℝ) D 0) ≤
      realPolynomialMass D := by
  rw [majorZeroParameterSlice_eq]
  exact realPolynomialMass_zeroParameterEval_le D

theorem majorZeroParameterSlice_degree (w : Fin m → ℕ) (hw : ∀ i, 0 < w i)
    {d : ℕ} {D : MvPolynomial (U ⊕ Fin m) ℝ}
    (hD : D ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d) :
    (specializeMajorParameters (RingHom.id ℝ) D 0).totalDegree ≤ d := by
  rw [majorZeroParameterSlice_eq]
  apply totalDegree_le_of_positive_weightedSupport w hw
  apply weightedSupportLE_aeval _ _ _ _ hD
  intro i
  cases i with
  | inl i => exact Submodule.zero_mem _
  | inr i => exact weightedSupportLE_X w i

variable (w : Fin m → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
    (hwd : ∀ i, w i ≤ d) [Fintype (WeightedBasisIndex w d)]
    [TopologicalSpace (ℝ ⊗[ℚ] weightedSubalgebra w d)]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] weightedSubalgebra w d)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] weightedSubalgebra w d)]
    [T2Space (ℝ ⊗[ℚ] weightedSubalgebra w d)]

theorem exists_majorTranslation_buffered_niltest (hd : 0 < d)
    (Ψ : PatchKernel m) (D : MvPolynomial (U ⊕ Fin m) ℝ)
    (hD : D ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
    (A : Fin m → MvPolynomial U ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i)
    (M : ℝ≥0) (hM : realPolynomialMass D ≤ M) :
    ∃ F : (weightedTranslationNilmanifold w d hw hwd).Niltest (fun _ : U => 1),
      F.normBound = 1 ∧ F.lipBound = 2 * bufferedTranslationTermLip w d Ψ M ∧
      F.orbit = majorTranslationPolynomialOrbit w d hw hwd D hD A hA ∧
      (∀ u : U → ℝ, ∀ β : Fin m → ℤ,
        (∀ i, |eval u (A i) - (β i : ℝ)| ≤ 1 / 2) →
        F.evalReal u = (Ψ.value (fun i => eval u (A i) - (β i : ℝ)) : ℂ) *
          (Real.fourierChar (eval (Sum.elim u (fun i => (β i : ℝ))) D) : ℂ)) ∧
      (∀ u : U → ℝ, ‖F.evalReal u‖ ≤ 1) := by
  let q := majorTranslationPolynomialOrbit w d hw hwd D hD A hA
  have hq := majorTranslationPolynomialOrbit_realEval w d hw hwd D hD A hA
  let D₀ := specializeMajorParameters (RingHom.id ℝ) D 0
  have hdegree : D₀.totalDegree ≤ d := majorZeroParameterSlice_degree w hw hD
  have hmass : realPolynomialMass D₀ ≤ M := (majorZeroParameterSlice_mass D).trans hM
  let F := weightedTranslationBufferedNiltest w d hw hwd (fun _ : U => 1)
    hd Ψ D₀ M hdegree hmass q
  refine ⟨F, rfl, rfl, rfl, ?_, ?_⟩
  · intro u β hβ
    change bufferedTranslationPhase Ψ D₀
      (bchRealTranslationHom w d hwd
        ((weightedFiltration w d hwd).realification.polynomialOrbitRealEval
          (fun _ : U => 1) u q)) = _
    rw [hq u]
    exact bufferedTranslationPhase_majorSymbol Ψ D D₀ A u β hβ
  · intro u
    exact weightedTranslationBufferedObservable_norm_le_one w d hw hwd Ψ D₀ _

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3

open MvPolynomial

theorem fractionalCoefficientPolynomial_mem_weightedSupportLE {σ : Type*}
    (D : MvPolynomial σ ℝ) (w : σ → ℕ) (d : ℕ)
    (hD : D ∈ weightedSupportLE w d) :
    fractionalCoefficientPolynomial D ∈ weightedSupportLE w d := by
  intro a ha
  apply hD
  apply mem_support_iff.mpr
  intro hz
  change D.coeff a = 0 at hz
  have hcoeff := mem_support_iff.mp ha
  apply hcoeff
  change (fractionalCoefficientPolynomial D).coeff a = 0
  simp only [fractionalCoefficientPolynomial_coeff, hz, Int.fract_zero]

theorem fractionalCoefficientPolynomial_mass_le_of_weightedSupportLE
    {σ : Type*} [Fintype σ] (D : MvPolynomial σ ℝ)
    (w : σ → ℕ) (hw : ∀ i, 0 < w i) (d : ℕ)
    (hD : D ∈ weightedSupportLE w d) :
    realPolynomialMass (fractionalCoefficientPolynomial D) ≤
      ((Fintype.card σ : ℝ) + 1) ^ d := by
  refine (fractionalCoefficientPolynomial_mass_le_card D).trans ?_
  have hcard := boundedExponentSet_card_le (fractionalCoefficientPolynomial D).support d
    (fun a ha => (exponentSum_le_positive_weight w hw a).trans
      (fractionalCoefficientPolynomial_mem_weightedSupportLE D w d hD ha))
  exact_mod_cast hcard

end Erdos3

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial Module
open scoped NNReal TensorProduct

set_option maxHeartbeats 470000 in
theorem exists_majorTranslation_degree_reduced_niltest (d : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {U : Type*} [Fintype U] {m : ℕ}
      (w : Fin m → ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
      [Fintype (WeightedBasisIndex w d)]
      [TopologicalSpace (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [T2Space (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      (_hd : 0 < d) (Ψ : PatchKernel m) (D : MvPolynomial (U ⊕ Fin m) ℝ)
      (hD : D ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
      (A : Fin m → MvPolynomial U ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i)
      {p : ℝ} (_hp : 0 ≤ p) (_hdim : (Fintype.card U + m : ℕ) ≤ p)
      (_hΨ : (Ψ.lip : ℝ) ≤ Real.exp p),
      ∃ F : (weightedTranslationNilmanifold w d hw hwd).Niltest (fun _ : U => 1),
        F.normBound = 1 ∧ F.ComplexityLE ((p + C) ^ C) ∧
        F.orbit = majorTranslationPolynomialOrbit w d hw hwd
          (fractionalCoefficientPolynomial D)
          (fractionalCoefficientPolynomial_mem_weightedSupportLE D
            (Sum.elim (fun _ : U => 1) w) d hD) A hA ∧
        ∀ u : U → ℤ, ∀ β : Fin m → ℤ,
          (∀ i, |eval (fun j => (u j : ℝ)) (A i) - (β i : ℝ)| ≤ 1 / 2) →
          F.eval u =
            (Ψ.value (fun i => eval (fun j => (u j : ℝ)) (A i) - (β i : ℝ)) : ℂ) *
              (Real.fourierChar (eval (fun j => ((Sum.elim u β j : ℤ) : ℝ)) D) : ℂ) := by
  obtain ⟨a, ha, hbudget⟩ := exists_weightedTranslationBuffered_budget d
  let X : Polynomial ℕ := Polynomial.X
  let Q := (Polynomial.C (d + 1) * (X + 1) + Polynomial.C a) ^ a + 4
  obtain ⟨C, hC, hCbudget⟩ := exists_natPolynomial_eval_budget Q
  refine ⟨C, hC, ?_⟩
  intro U _ m w hw hwd _ _ _ _ _ hd Ψ D hD A hA p hp hdim hΨ
  let v : U ⊕ Fin m → ℕ := Sum.elim (fun _ : U => 1) w
  have hv : ∀ i, 0 < v i := by intro i; cases i with
    | inl i => exact Nat.zero_lt_one
    | inr i => exact hw i
  let Dred := fractionalCoefficientPolynomial D
  have hDred : Dred ∈ weightedSupportLE v d :=
    fractionalCoefficientPolynomial_mem_weightedSupportLE D v d hD
  let M : ℝ≥0 := ((Fintype.card U + m + 1 : ℕ) : ℝ≥0) ^ d
  have hmass : realPolynomialMass Dred ≤ M := by
    change realPolynomialMass Dred ≤ (((Fintype.card U + m + 1 : ℕ) : ℝ) ^ d)
    have hh := fractionalCoefficientPolynomial_mass_le_of_weightedSupportLE D v hv d hD
    simpa only [Dred,
      Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hh
  obtain ⟨F, hnorm, hlip, horbit, heval, _⟩ := exists_majorTranslation_buffered_niltest
    w d hw hwd hd Ψ Dred hDred A hA M hmass
  let q : ℝ := (d + 1 : ℕ) * (p + 1)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := by
    dsimp [q]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hm : (m : ℝ) ≤ q := by
    have hh : (m : ℝ) ≤ (Fintype.card U + m : ℕ) := by exact_mod_cast Nat.le_add_left m (Fintype.card U)
    exact hh.trans (hdim.trans hpq)
  have hM : (M : ℝ) ≤ Real.exp q := by
    have hb : ((Fintype.card U + m + 1 : ℕ) : ℝ) ≤ Real.exp (p + 1) := by
      push_cast at hdim ⊢
      linarith [Real.add_one_le_exp (p + 1)]
    calc
      (M : ℝ) ≤ (Real.exp (p + 1)) ^ d := by
        change (((Fintype.card U + m + 1 : ℕ) : ℝ) ^ d) ≤ _
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hb d
      _ = Real.exp ((d : ℝ) * (p + 1)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp q := by apply Real.exp_le_exp.mpr; dsimp [q]; push_cast; nlinarith
  obtain ⟨hgeometry, hlipBudget⟩ := hbudget w hw hwd Ψ M q hq hm
    (hΨ.trans (Real.exp_le_exp.mpr hpq)) hM
  have hcost : (q + a) ^ a + 4 ≤ (p + C) ^ C := by
    simpa [Q, X, q, Polynomial.eval₂_pow] using hCbudget p hp
  have hlog : Real.log (3 + (F.lipBound : ℝ)) ≤ (q + a) ^ a + 4 := by
    have hnonneg : 0 ≤ (q + a) ^ a := by positivity
    have hh := add_le_exp_add_one (by norm_num : (0 : ℝ) ≤ 3) hnonneg
      (show (3 : ℝ) ≤ Real.exp 3 by linarith [Real.add_one_le_exp (3 : ℝ)])
      (show (F.lipBound : ℝ) ≤ Real.exp ((q + a) ^ a) by rw [hlip]; exact hlipBudget)
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    convert hh using 1
    congr 1
    ring
  refine ⟨F, hnorm, ⟨RationalFilteredNilmanifold.GeometryComplexityLE.mono _
    hgeometry (by linarith), ?_⟩, horbit, ?_⟩
  · simpa only [hnorm, NNReal.coe_one, show (2 : ℝ) + 1 = 3 by norm_num]
      using hlog.trans hcost
  · intro u β hβ
    rw [← F.evalReal_integer u, heval _ β hβ]
    have hcast : Sum.elim (fun j => (u j : ℝ)) (fun i => (β i : ℝ)) =
        (fun j => ((Sum.elim u β j : ℤ) : ℝ)) := by
      funext j
      cases j <;> rfl
    rw [hcast]
    refine congrArg₂ (fun x y : ℂ => x * y) rfl ?_
    exact congrArg (fun z : Circle => (z : ℂ))
      (fractionalCoefficientPolynomial_fourierChar D (Sum.elim u β))

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial Module
open scoped NNReal TensorProduct

set_option maxHeartbeats 470000 in
theorem exists_majorTranslation_reduced_niltest (d : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {U : Type*} [Fintype U] {m : ℕ}
      (w : Fin m → ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
      [Fintype (WeightedBasisIndex w d)]
      [TopologicalSpace (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [T2Space (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      (_hd : 0 < d) (Ψ : PatchKernel m) (D : MvPolynomial (U ⊕ Fin m) ℝ)
      (hD : D.IsWeightedHomogeneous (Sum.elim (fun _ : U => 1) w) d)
      (A : Fin m → MvPolynomial U ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i)
      {p : ℝ} (_hp : 0 ≤ p) (_hdim : (Fintype.card U + m : ℕ) ≤ p)
      (_hΨ : (Ψ.lip : ℝ) ≤ Real.exp p),
      ∃ F : (weightedTranslationNilmanifold w d hw hwd).Niltest (fun _ : U => 1),
        F.normBound = 1 ∧ F.ComplexityLE ((p + C) ^ C) ∧
        F.orbit = majorTranslationPolynomialOrbit w d hw hwd
          (fractionalCoefficientPolynomial D)
          (fun _α hα => (fractionalCoefficientPolynomial_isWeightedHomogeneous D
            (Sum.elim (fun _ : U => 1) w) d hD (mem_support_iff.mp hα)).le) A hA ∧
        ∀ u : U → ℤ, ∀ β : Fin m → ℤ,
          (∀ i, |eval (fun j => (u j : ℝ)) (A i) - (β i : ℝ)| ≤ 1 / 2) →
          F.eval u =
            (Ψ.value (fun i => eval (fun j => (u j : ℝ)) (A i) - (β i : ℝ)) : ℂ) *
              (Real.fourierChar (eval (fun j => ((Sum.elim u β j : ℤ) : ℝ)) D) : ℂ) := by
  obtain ⟨a, ha, hbudget⟩ := exists_weightedTranslationBuffered_budget d
  let X : Polynomial ℕ := Polynomial.X
  let Q := (Polynomial.C (d + 1) * (X + 1) + Polynomial.C a) ^ a + 4
  obtain ⟨C, hC, hCbudget⟩ := exists_natPolynomial_eval_budget Q
  refine ⟨C, hC, ?_⟩
  intro U _ m w hw hwd _ _ _ _ _ hd Ψ D hD A hA p hp hdim hΨ
  let v : U ⊕ Fin m → ℕ := Sum.elim (fun _ : U => 1) w
  have hv : ∀ i, 0 < v i := by intro i; cases i with
    | inl i => exact Nat.zero_lt_one
    | inr i => exact hw i
  let Dred := fractionalCoefficientPolynomial D
  have hDred : Dred.IsWeightedHomogeneous v d :=
    fractionalCoefficientPolynomial_isWeightedHomogeneous D v d hD
  let M : ℝ≥0 := ((Fintype.card U + m + 1 : ℕ) : ℝ≥0) ^ d
  have hmass : realPolynomialMass Dred ≤ M := by
    change realPolynomialMass Dred ≤ (((Fintype.card U + m + 1 : ℕ) : ℝ) ^ d)
    have hh := fractionalCoefficientPolynomial_mass_le D v hv d hD
    simpa only [Dred,
      Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hh
  obtain ⟨F, hnorm, hlip, horbit, heval, _⟩ := exists_majorTranslation_buffered_niltest
    w d hw hwd hd Ψ Dred (fun α hα => (hDred (mem_support_iff.mp hα)).le) A hA M hmass
  let q : ℝ := (d + 1 : ℕ) * (p + 1)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := by
    dsimp [q]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hm : (m : ℝ) ≤ q := by
    have hh : (m : ℝ) ≤ (Fintype.card U + m : ℕ) := by exact_mod_cast Nat.le_add_left m (Fintype.card U)
    exact hh.trans (hdim.trans hpq)
  have hM : (M : ℝ) ≤ Real.exp q := by
    have hb : ((Fintype.card U + m + 1 : ℕ) : ℝ) ≤ Real.exp (p + 1) := by
      push_cast at hdim ⊢
      linarith [Real.add_one_le_exp (p + 1)]
    calc
      (M : ℝ) ≤ (Real.exp (p + 1)) ^ d := by
        change (((Fintype.card U + m + 1 : ℕ) : ℝ) ^ d) ≤ _
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hb d
      _ = Real.exp ((d : ℝ) * (p + 1)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp q := by apply Real.exp_le_exp.mpr; dsimp [q]; push_cast; nlinarith
  obtain ⟨hgeometry, hlipBudget⟩ := hbudget w hw hwd Ψ M q hq hm
    (hΨ.trans (Real.exp_le_exp.mpr hpq)) hM
  have hcost : (q + a) ^ a + 4 ≤ (p + C) ^ C := by
    simpa [Q, X, q, Polynomial.eval₂_pow] using hCbudget p hp
  have hlog : Real.log (3 + (F.lipBound : ℝ)) ≤ (q + a) ^ a + 4 := by
    have hnonneg : 0 ≤ (q + a) ^ a := by positivity
    have hh := add_le_exp_add_one (by norm_num : (0 : ℝ) ≤ 3) hnonneg
      (show (3 : ℝ) ≤ Real.exp 3 by linarith [Real.add_one_le_exp (3 : ℝ)])
      (show (F.lipBound : ℝ) ≤ Real.exp ((q + a) ^ a) by rw [hlip]; exact hlipBudget)
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    convert hh using 1
    congr 1
    ring
  refine ⟨F, hnorm, ⟨RationalFilteredNilmanifold.GeometryComplexityLE.mono _
    hgeometry (by linarith), ?_⟩, horbit, ?_⟩
  · simpa only [hnorm, NNReal.coe_one, show (2 : ℝ) + 1 = 3 by norm_num]
      using hlog.trans hcost
  · intro u β hβ
    rw [← F.evalReal_integer u, heval _ β hβ]
    have hcast : Sum.elim (fun j => (u j : ℝ)) (fun i => (β i : ℝ)) =
        (fun j => ((Sum.elim u β j : ℤ) : ℝ)) := by
      funext j
      cases j <;> rfl
    rw [hcast]
    refine congrArg₂ (fun x y : ℂ => x * y) rfl ?_
    exact congrArg (fun z : Circle => (z : ℂ))
      (fractionalCoefficientPolynomial_fourierChar D (Sum.elim u β))

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial Module
open scoped NNReal TensorProduct

section Construction

variable {U : Type*} {m : ℕ} (w : Fin m → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
    (hwd : ∀ i, w i ≤ d) [Fintype (WeightedBasisIndex w d)]
    [TopologicalSpace (ℝ ⊗[ℚ] weightedSubalgebra w d)]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] weightedSubalgebra w d)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] weightedSubalgebra w d)]
    [T2Space (ℝ ⊗[ℚ] weightedSubalgebra w d)]

theorem exists_majorTranslation_twisted_niltest (hd : 0 < d)
    (M : ℕ) (hM : 0 < M) (Ψ : PatchKernel m) (D : MvPolynomial (U ⊕ Fin m) ℝ)
    (hD : D ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
    (A : Fin m → MvPolynomial U ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i)
    (B K : ℝ≥0) (hB : realPolynomialMass D ≤ B)
    (T : (Fin m → ℝ) → (Fin m → ZMod M) → ℂ)
    (hT : ∀ x r, ‖T x r‖ ≤ 1) (hLip : ∀ r, LipschitzWith K (fun x => T x r)) :
    ∃ F : (weightedTranslationResidueNilmanifold w d hw hwd M hM).Niltest (fun _ : U => 1),
      F.normBound = 1 ∧ F.lipBound = 2 * twistedBufferedTranslationTermLip w d Ψ B K ∧
      F.orbit = majorTranslationPolynomialOrbit w d hw hwd D hD A hA ∧
      ∀ u : U → ℝ, ∀ β : Fin m → ℤ,
        (∀ i, |eval u (A i) - (β i : ℝ)| ≤ 1 / 2) →
        F.evalReal u =
          T (fun i => eval u (A i) - (β i : ℝ)) (fun i => (β i : ZMod M)) *
            (Ψ.value (fun i => eval u (A i) - (β i : ℝ)) : ℂ) *
              (Real.fourierChar (eval (Sum.elim u (fun i => (β i : ℝ))) D) : ℂ) := by
  let q := majorTranslationPolynomialOrbit w d hw hwd D hD A hA
  have hq := majorTranslationPolynomialOrbit_realEval w d hw hwd D hD A hA
  let D₀ := specializeMajorParameters (RingHom.id ℝ) D 0
  have hdegree : D₀.totalDegree ≤ d := majorZeroParameterSlice_degree w hw hD
  have hmass : realPolynomialMass D₀ ≤ B := (majorZeroParameterSlice_mass D).trans hB
  let F := weightedTranslationTwistedNiltest w d hw hwd M hM (fun _ : U => 1)
    hd Ψ D₀ B K hdegree hmass T hT hLip q
  refine ⟨F, rfl, rfl, rfl, ?_⟩
  intro u β hβ
  change twistedBufferedTranslationPhase M Ψ D₀ T
    (bchRealTranslationHom w d hwd
      ((weightedFiltration w d hwd).realification.polynomialOrbitRealEval
        (fun _ : U => 1) u q)) = _
  rw [hq u]
  exact twistedBufferedTranslationPhase_majorSymbol M Ψ D D₀ T A u β hβ

end Construction

set_option maxHeartbeats 470000 in
theorem exists_majorTranslation_reduced_twisted_niltest (d : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {U : Type*} [Fintype U] {m : ℕ}
      (w : Fin m → ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
      [Fintype (WeightedBasisIndex w d)]
      [TopologicalSpace (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [T2Space (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      (_hd : 0 < d) (M : ℕ) (hM : 0 < M) (Ψ : PatchKernel m)
      (D : MvPolynomial (U ⊕ Fin m) ℝ)
      (hD : D.IsWeightedHomogeneous (Sum.elim (fun _ : U => 1) w) d)
      (A : Fin m → MvPolynomial U ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i)
      (K : ℝ≥0) (T : (Fin m → ℝ) → (Fin m → ZMod M) → ℂ)
      (_hT : ∀ x r, ‖T x r‖ ≤ 1) (_hLip : ∀ r, LipschitzWith K (fun x => T x r))
      {p : ℝ} (_hp : 0 ≤ p) (_hdim : (Fintype.card U + m : ℕ) ≤ p)
      (_hMp : (M : ℝ) ≤ Real.exp p) (_hΨ : (Ψ.lip : ℝ) ≤ Real.exp p)
      (_hK : (K : ℝ) ≤ Real.exp p),
      ∃ F : (weightedTranslationResidueNilmanifold w d hw hwd M hM).Niltest (fun _ : U => 1),
        F.normBound = 1 ∧ F.ComplexityLE ((p + C) ^ C) ∧
        F.orbit = majorTranslationPolynomialOrbit w d hw hwd
          (fractionalCoefficientPolynomial D)
          (fun _ hα => (fractionalCoefficientPolynomial_isWeightedHomogeneous D
            (Sum.elim (fun _ : U => 1) w) d hD (mem_support_iff.mp hα)).le) A hA ∧
        ∀ u : U → ℤ, ∀ β : Fin m → ℤ,
          (∀ i, |eval (fun j => (u j : ℝ)) (A i) - (β i : ℝ)| ≤ 1 / 2) →
          F.eval u =
            T (fun i => eval (fun j => (u j : ℝ)) (A i) - (β i : ℝ))
              (fun i => (β i : ZMod M)) *
            (Ψ.value (fun i => eval (fun j => (u j : ℝ)) (A i) - (β i : ℝ)) : ℂ) *
              (Real.fourierChar (eval (fun j => ((Sum.elim u β j : ℤ) : ℝ)) D) : ℂ) := by
  obtain ⟨a, _, hbudget⟩ := exists_weightedTwistedTranslation_budget d
  let X : Polynomial ℕ := Polynomial.X
  let Q := (Polynomial.C (d + 1) * (X + 1) + Polynomial.C a) ^ a
  obtain ⟨C, hC, hCbudget⟩ := exists_natPolynomial_eval_budget Q
  refine ⟨C, hC, ?_⟩
  intro U _ m w hw hwd _ _ _ _ _ hd M hM Ψ D hD A hA K T hT hLip p hp hdim hMp hΨ hK
  let v : U ⊕ Fin m → ℕ := Sum.elim (fun _ : U => 1) w
  have hv : ∀ i, 0 < v i := by
    intro i
    cases i with
    | inl i => exact Nat.zero_lt_one
    | inr i => exact hw i
  let Dred := fractionalCoefficientPolynomial D
  have hDred : Dred.IsWeightedHomogeneous v d :=
    fractionalCoefficientPolynomial_isWeightedHomogeneous D v d hD
  let B : ℝ≥0 := ((Fintype.card U + m + 1 : ℕ) : ℝ≥0) ^ d
  have hmass : realPolynomialMass Dred ≤ B := by
    change realPolynomialMass Dred ≤ (((Fintype.card U + m + 1 : ℕ) : ℝ) ^ d)
    have hh := fractionalCoefficientPolynomial_mass_le D v hv d hD
    simpa only [Dred, Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hh
  obtain ⟨F, hnorm, hlip, horbit, heval⟩ := exists_majorTranslation_twisted_niltest
    w d hw hwd hd M hM Ψ Dred (fun _ hα => (hDred (mem_support_iff.mp hα)).le)
      A hA B K hmass T hT hLip
  let q : ℝ := (d + 1 : ℕ) * (p + 1)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := by
    dsimp [q]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hm : (m : ℝ) ≤ q := by
    have hh : (m : ℝ) ≤ (Fintype.card U + m : ℕ) := by
      exact_mod_cast Nat.le_add_left m (Fintype.card U)
    exact hh.trans (hdim.trans hpq)
  have hB : (B : ℝ) ≤ Real.exp q := by
    have hb : ((Fintype.card U + m + 1 : ℕ) : ℝ) ≤ Real.exp (p + 1) := by
      push_cast at hdim ⊢
      linarith [Real.add_one_le_exp (p + 1)]
    calc
      (B : ℝ) ≤ (Real.exp (p + 1)) ^ d := by
        change (((Fintype.card U + m + 1 : ℕ) : ℝ) ^ d) ≤ _
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hb d
      _ = Real.exp ((d : ℝ) * (p + 1)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp q := by apply Real.exp_le_exp.mpr; dsimp [q]; push_cast; nlinarith
  obtain ⟨hgeometry, hlog⟩ := hbudget w hw hwd M hM Ψ B K q hq hm
    (hMp.trans (Real.exp_le_exp.mpr hpq)) (hΨ.trans (Real.exp_le_exp.mpr hpq))
    hB (hK.trans (Real.exp_le_exp.mpr hpq))
  have hcost : (q + a) ^ a ≤ (p + C) ^ C := by
    simpa [Q, X, q, Polynomial.eval₂_pow] using hCbudget p hp
  refine ⟨F, hnorm,
    ⟨RationalFilteredNilmanifold.GeometryComplexityLE.mono _ hgeometry hcost, ?_⟩,
    horbit, ?_⟩
  · simpa only [hnorm, hlip, NNReal.coe_one, show (2 : ℝ) + 1 = 3 by norm_num]
      using hlog.trans hcost
  · intro u β hβ
    rw [← F.evalReal_integer u, heval _ β hβ]
    have hcast : Sum.elim (fun j => (u j : ℝ)) (fun i => (β i : ℝ)) =
        (fun j => ((Sum.elim u β j : ℤ) : ℝ)) := by
      funext j
      cases j <;> rfl
    rw [hcast]
    refine congrArg₂ (fun x y : ℂ => x * y) rfl ?_
    exact congrArg (fun z : Circle => (z : ℂ))
      (fractionalCoefficientPolynomial_fourierChar D (Sum.elim u β))

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial Module
open scoped NNReal TensorProduct

section Construction

variable {U : Type*} [Fintype U] {m : ℕ}

omit [Fintype U] in
theorem fractionalMajorPolynomial_support (w : Fin m → ℕ) (d : ℕ)
    (D : MvPolynomial (U ⊕ Fin m) ℝ)
    (hD : D.IsWeightedHomogeneous (Sum.elim (fun _ : U => 1) w) d) :
    fractionalCoefficientPolynomial D ∈
      weightedSupportLE (Sum.elim (fun _ : U => 1) w) d :=
  fun _ hα => (fractionalCoefficientPolynomial_isWeightedHomogeneous D
    (Sum.elim (fun _ : U => 1) w) d hD (mem_support_iff.mp hα)).le

theorem fractionalMajorPolynomial_mass (w : Fin m → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (D : MvPolynomial (U ⊕ Fin m) ℝ)
    (hD : D.IsWeightedHomogeneous (Sum.elim (fun _ : U => 1) w) d) :
    realPolynomialMass (fractionalCoefficientPolynomial D) ≤
      ((((Fintype.card U + m + 1 : ℕ) : ℝ≥0) ^ d : ℝ≥0) : ℝ) := by
  change realPolynomialMass (fractionalCoefficientPolynomial D) ≤
    (((Fintype.card U + m + 1 : ℕ) : ℝ) ^ d)
  have hv : ∀ i, 0 < Sum.elim (fun _ : U => 1) w i := by
    intro i
    cases i with
    | inl i => exact Nat.zero_lt_one
    | inr i => exact hw i
  simpa only [Fintype.card_sum, Fintype.card_fin, NNReal.coe_pow,
    NNReal.coe_natCast, Nat.cast_add, Nat.cast_one] using
    fractionalCoefficientPolynomial_mass_le D (Sum.elim (fun _ : U => 1) w) hv d hD

variable (w : Fin m → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
    (hwd : ∀ i, w i ≤ d) [Fintype (WeightedBasisIndex w d)]
    [TopologicalSpace (ℝ ⊗[ℚ] weightedSubalgebra w d)]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] weightedSubalgebra w d)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] weightedSubalgebra w d)]
    [T2Space (ℝ ⊗[ℚ] weightedSubalgebra w d)]

noncomputable def reducedMajorTranslationTwistedNiltest (hd : 0 < d)
    (M : ℕ) (hM : 0 < M) (Ψ : PatchKernel m)
    (D : MvPolynomial (U ⊕ Fin m) ℝ)
    (hD : D.IsWeightedHomogeneous (Sum.elim (fun _ : U => 1) w) d)
    (A : Fin m → MvPolynomial U ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i)
    (K : ℝ≥0) (T : (Fin m → ℝ) → (Fin m → ZMod M) → ℂ)
    (hT : ∀ x r, ‖T x r‖ ≤ 1) (hLip : ∀ r, LipschitzWith K (fun x => T x r)) :
    (weightedTranslationResidueNilmanifold w d hw hwd M hM).Niltest (fun _ : U => 1) :=
  weightedTranslationTwistedNiltest w d hw hwd M hM (fun _ : U => 1) hd Ψ
    (specializeMajorParameters (RingHom.id ℝ) (fractionalCoefficientPolynomial D) 0)
    (((Fintype.card U + m + 1 : ℕ) : ℝ≥0) ^ d) K
    (majorZeroParameterSlice_degree w hw (fractionalMajorPolynomial_support w d D hD))
    ((majorZeroParameterSlice_mass (fractionalCoefficientPolynomial D)).trans
      (fractionalMajorPolynomial_mass w d hw D hD)) T hT hLip
    (majorTranslationPolynomialOrbit w d hw hwd (fractionalCoefficientPolynomial D)
      (fractionalMajorPolynomial_support w d D hD) A hA)

variable (hd : 0 < d) (M : ℕ) (hM : 0 < M) (Ψ : PatchKernel m)
    (D : MvPolynomial (U ⊕ Fin m) ℝ)
    (hD : D.IsWeightedHomogeneous (Sum.elim (fun _ : U => 1) w) d)
    (A : Fin m → MvPolynomial U ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i)
    (K : ℝ≥0) (T : (Fin m → ℝ) → (Fin m → ZMod M) → ℂ)
    (hT : ∀ x r, ‖T x r‖ ≤ 1) (hLip : ∀ r, LipschitzWith K (fun x => T x r))

@[simp] theorem reducedMajorTranslationTwistedNiltest_normBound :
    (reducedMajorTranslationTwistedNiltest w d hw hwd hd M hM Ψ D hD A hA K T hT hLip).normBound = 1 := rfl

@[simp] theorem reducedMajorTranslationTwistedNiltest_lipBound :
    (reducedMajorTranslationTwistedNiltest w d hw hwd hd M hM Ψ D hD A hA K T hT hLip).lipBound = 2 * twistedBufferedTranslationTermLip w d Ψ
        (((Fintype.card U + m + 1 : ℕ) : ℝ≥0) ^ d) K := rfl

@[simp] theorem reducedMajorTranslationTwistedNiltest_orbit :
    (reducedMajorTranslationTwistedNiltest w d hw hwd hd M hM Ψ D hD A hA K T hT hLip).orbit = majorTranslationPolynomialOrbit w d hw hwd (fractionalCoefficientPolynomial D)
        (fractionalMajorPolynomial_support w d D hD) A hA := rfl

@[simp] theorem reducedMajorTranslationTwistedNiltest_observable :
    (reducedMajorTranslationTwistedNiltest w d hw hwd hd M hM Ψ D hD A hA K T hT hLip).observable = weightedTranslationTwistedObservable w d hw hwd M hM Ψ
        (specializeMajorParameters (RingHom.id ℝ) (fractionalCoefficientPolynomial D) 0) T := rfl

theorem reducedMajorTranslationTwistedNiltest_evalReal
    (u : U → ℝ) (β : Fin m → ℤ)
    (hβ : ∀ i, |eval u (A i) - (β i : ℝ)| ≤ 1 / 2) :
    (reducedMajorTranslationTwistedNiltest w d hw hwd hd M hM Ψ D hD A hA K T hT hLip).evalReal u =
      T (fun i => eval u (A i) - (β i : ℝ)) (fun i => (β i : ZMod M)) *
        (Ψ.value (fun i => eval u (A i) - (β i : ℝ)) : ℂ) *
          (Real.fourierChar (eval (Sum.elim u (fun i => (β i : ℝ)))
            (fractionalCoefficientPolynomial D)) : ℂ) := by
  change twistedBufferedTranslationPhase M Ψ
    (specializeMajorParameters (RingHom.id ℝ) (fractionalCoefficientPolynomial D) 0) T
    (bchRealTranslationHom w d hwd
      ((weightedFiltration w d hwd).realification.polynomialOrbitRealEval
        (fun _ : U => 1) u
        (majorTranslationPolynomialOrbit w d hw hwd (fractionalCoefficientPolynomial D)
          (fractionalMajorPolynomial_support w d D hD) A hA))) = _
  rw [majorTranslationPolynomialOrbit_realEval]
  exact twistedBufferedTranslationPhase_majorSymbol M Ψ (fractionalCoefficientPolynomial D)
    (specializeMajorParameters (RingHom.id ℝ) (fractionalCoefficientPolynomial D) 0) T A u β hβ

set_option maxHeartbeats 470000 in
theorem reducedMajorTranslationTwistedNiltest_eval
    (u : U → ℤ) (β : Fin m → ℤ)
    (hβ : ∀ i, |eval (fun j => (u j : ℝ)) (A i) - (β i : ℝ)| ≤ 1 / 2) :
    (reducedMajorTranslationTwistedNiltest w d hw hwd hd M hM Ψ D hD A hA K T hT hLip).eval u =
      T (fun i => eval (fun j => (u j : ℝ)) (A i) - (β i : ℝ))
        (fun i => (β i : ZMod M)) *
        (Ψ.value (fun i => eval (fun j => (u j : ℝ)) (A i) - (β i : ℝ)) : ℂ) *
          (Real.fourierChar (eval (fun j => ((Sum.elim u β j : ℤ) : ℝ)) D) : ℂ) := by
  rw [← RationalFilteredNilmanifold.Niltest.evalReal_integer,
    reducedMajorTranslationTwistedNiltest_evalReal w d hw hwd hd M hM Ψ D hD A hA K T hT hLip
      _ β hβ]
  have hcast : Sum.elim (fun j => (u j : ℝ)) (fun i => (β i : ℝ)) =
      (fun j => ((Sum.elim u β j : ℤ) : ℝ)) := by
    funext j
    cases j <;> rfl
  rw [hcast]
  refine congrArg₂ (fun x y : ℂ => x * y) rfl ?_
  exact congrArg (fun z : Circle => (z : ℂ))
    (fractionalCoefficientPolynomial_fourierChar D (Sum.elim u β))

end Construction

theorem exists_reducedMajorTranslationTwistedNiltest_complexity (d : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {U : Type*} [Fintype U] {m : ℕ}
      (w : Fin m → ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
      [Fintype (WeightedBasisIndex w d)]
      [TopologicalSpace (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [T2Space (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      (hd : 0 < d) (M : ℕ) (hM : 0 < M) (Ψ : PatchKernel m)
      (D : MvPolynomial (U ⊕ Fin m) ℝ)
      (hD : D.IsWeightedHomogeneous (Sum.elim (fun _ : U => 1) w) d)
      (A : Fin m → MvPolynomial U ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i)
      (K : ℝ≥0) (T : (Fin m → ℝ) → (Fin m → ZMod M) → ℂ)
      (hT : ∀ x r, ‖T x r‖ ≤ 1) (hLip : ∀ r, LipschitzWith K (fun x => T x r))
      {p : ℝ} (_hp : 0 ≤ p) (_hdim : (Fintype.card U + m : ℕ) ≤ p)
      (_hMp : (M : ℝ) ≤ Real.exp p) (_hΨ : (Ψ.lip : ℝ) ≤ Real.exp p)
      (_hK : (K : ℝ) ≤ Real.exp p),
      (reducedMajorTranslationTwistedNiltest w d hw hwd hd M hM Ψ D hD A hA K T hT hLip).ComplexityLE ((p + C) ^ C) := by
  obtain ⟨C, hC, hbudget⟩ := exists_reducedTwistedTranslation_budget d
  refine ⟨C, hC, ?_⟩
  intro U _ m w hw hwd _ _ _ _ _ hd M hM Ψ D hD A hA K T hT hLip p hp hdim hMp hΨ hK
  obtain ⟨hgeometry, hlog⟩ := hbudget U w hw hwd M hM Ψ K p hp hdim hMp hΨ hK
  refine ⟨hgeometry, ?_⟩
  simpa only [reducedMajorTranslationTwistedNiltest_normBound,
    reducedMajorTranslationTwistedNiltest_lipBound, NNReal.coe_one,
    show (2 : ℝ) + 1 = 3 by norm_num] using hlog

end Erdos3.PolynomialTranslationLie

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ReducedTranslationMajorTwistedVerticalSelection
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial CircleFourier
open scoped TensorProduct BigOperators NNReal

theorem exists_translation_major_twisted_vertical_selection :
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
      (M : ℕ) (hM : 0 < M) (D : RationalFilteredNilmanifold L t e) (htd : t < d) (ω : U → ℕ)
      (Ψ : PatchKernel m) (D₀ : MvPolynomial (Fin m) ℝ) (mass K : ℝ≥0)
      (_hdegree : D₀.totalDegree ≤ d) (_hD : realPolynomialMass D₀ ≤ mass)
      (T : (Fin m → ℝ) → (Fin m → ZMod M) → ℂ)
      (_hT : ∀ x r, ‖T x r‖ ≤ 1) (_hLip : ∀ r, LipschitzWith K (fun x => T x r))
      (orbit : (weightedFiltration w d hwd).realification.PolynomialOrbit ω)
      (R : D.Niltest ω) (p : ℝ), 0 ≤ p →
      (weightedTranslationResidueNilmanifold w d hw hwd M hM).GeometryComplexityLE p →
      Real.log (3 + (2 * twistedBufferedTranslationTermLip w d Ψ mass K : ℝ≥0)) ≤ p →
      R.ComplexityLE p → (R.normBound : ℝ) ≤ 1 →
      ∀ (B : Finset X), B.Nonempty → ∀ (sample : X → U → ℤ) (multiplier : X → ℂ),
      (∀ x ∈ B, ‖multiplier x‖ ≤ 1) →
      Real.exp (-p) ≤ ‖𝔼 x ∈ B, multiplier x *
        twistedBufferedTranslationPhase M Ψ D₀ T (bchRealTranslationHom w d hwd
          ((weightedFiltration w d hwd).realification.polynomialOrbitEval ω (sample x) orbit)) *
        R.eval (sample x)‖ →
      ∃ (η : weightedSubalgebra w d →ₗ[ℚ] ℚ)
        (V : (weightedTranslationResidueNilmanifold w d hw hwd M hM).Niltest ω)
        (W : (D.raiseStep htd.le).Niltest ω),
        V.ComplexityLE ((raisedNiltestBudget p + C) ^ C) ∧
        V.orbit = orbit ∧ V.normBound = 1 ∧
        W.ComplexityLE ((raisedNiltestBudget p + C) ^ C) ∧
        W.orbit = D.raiseStepRealOrbit htd.le R.orbit ∧ W.normBound = R.normBound ∧
        (∀ i, rationalLogHeight (η ((weightedTranslationResidueNilmanifold w d hw hwd M hM).basis i)) ≤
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
  intro X U L _ _ m d t e w hw hd hwd _ _ _ _ _ _ _ _ _ M hM D htd ω Ψ D₀ mass K hdegree hD T hT hLip
    orbit R p hp hgeometry hbound hR hRcap B hB sample multiplier hmultiplier hcorr
  let Q := weightedTranslationTwistedNiltest w d hw hwd M hM ω hd Ψ D₀ mass K hdegree hD T hT hLip orbit
  have hQ : Q.ComplexityLE p :=
    weightedTranslationTwistedNiltest_complexity w d hw hwd M hM ω hd Ψ D₀ mass K hdegree hD T hT hLip orbit
      hgeometry hbound
  have hraise := le_raisedNiltestBudget p
  have hraisedcorr : Real.exp (-(raisedNiltestBudget p)) ≤
      ‖𝔼 x ∈ B, multiplier x * Q.eval (sample x) * (R.raiseStep htd.le).eval (sample x)‖ := by
    apply (Real.exp_le_exp.mpr (neg_le_neg hraise)).trans
    simpa only [Q, weightedTranslationTwistedNiltest_eval,
      RationalFilteredNilmanifold.Niltest.raiseStep_eval] using hcorr
  obtain ⟨η, η', V, W, hVc, hVo, hVn, hWc, hWo, hWn, hVheight, _, hvertV, _,
      hpresV, _, hVne, hWne, hbias⟩ :=
    hselect (weightedTranslationResidueNilmanifold w d hw hwd M hM) (D.raiseStep htd.le)
      Q (R.raiseStep htd.le) (raisedNiltestBudget p) (hp.trans hraise)
      (hQ.mono hraise) (R.raiseStep_complexity htd.le hp hR)
      (by change (1 : ℝ) ≤ 1; exact le_rfl) hRcap
      B hB sample multiplier hmultiplier hraisedcorr
  have hη : η (centralRationalElement w d hd 1) = 1 :=
    weightedTranslation_twisted_selected_frequency_one w d hw hd hwd M hM Ψ D₀ T η V.observable
      hvertV hVne hpresV
  exact ⟨η, V, W, hVc, hVo, hVn, hWc, hWo, hWn, hVheight, hη, hvertV,
    D.raiseStep_observable_top_vertical htd W.observable, hVne, hWne, hbias⟩

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial CircleFourier
open scoped TensorProduct BigOperators NNReal

theorem exists_reduced_translation_major_twisted_vertical_selection (d : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {X U L : Type*} [Fintype U] [LieRing L] [LieAlgebra ℚ L]
      {m t e : ℕ} (w : Fin m → ℕ) (hw : ∀ i, 0 < w i)
      (hd : 0 < d) (hwd : ∀ i, w i ≤ d)
      [Fintype (WeightedBasisIndex w d)]
      [TopologicalSpace (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [T2Space (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (M : ℕ) (hM : 0 < M) (D : RationalFilteredNilmanifold L t e) (htd : t < d)
      (Ψ : PatchKernel m) (F : MvPolynomial (U ⊕ Fin m) ℝ)
      (hF : F.IsWeightedHomogeneous (Sum.elim (fun _ : U => 1) w) d)
      (A : Fin m → MvPolynomial U ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i)
      (K : ℝ≥0) (T : (Fin m → ℝ) → (Fin m → ZMod M) → ℂ),
      (∀ x r, ‖T x r‖ ≤ 1) → (∀ r, LipschitzWith K (fun x => T x r)) →
      ∀ (R : D.Niltest (fun _ : U => 1)) (p : ℝ), 0 ≤ p →
      (Fintype.card U + m : ℕ) ≤ p →
      (M : ℝ) ≤ Real.exp p → (Ψ.lip : ℝ) ≤ Real.exp p → (K : ℝ) ≤ Real.exp p →
      R.ComplexityLE p → (R.normBound : ℝ) ≤ 1 →
      ∀ (B : Finset X), B.Nonempty → ∀ (sample : X → U → ℤ)
      (β : X → Fin m → ℤ) (multiplier : X → ℂ),
      (∀ x ∈ B, ∀ i, |eval (fun j => (sample x j : ℝ)) (A i) - (β x i : ℝ)| ≤ 1 / 2) →
      (∀ x ∈ B, ‖multiplier x‖ ≤ 1) →
      Real.exp (-p) ≤ ‖𝔼 x ∈ B, multiplier x *
        (T (fun i => eval (fun j => (sample x j : ℝ)) (A i) - (β x i : ℝ))
          (fun i => (β x i : ZMod M)) *
          (Ψ.value (fun i => eval (fun j => (sample x j : ℝ)) (A i) - (β x i : ℝ)) : ℂ) *
          (Real.fourierChar (eval (fun j => ((Sum.elim (sample x) (β x) j : ℤ) : ℝ)) F) : ℂ)) *
        R.eval (sample x)‖ →
      ∃ (η : weightedSubalgebra w d →ₗ[ℚ] ℚ)
        (V : (weightedTranslationResidueNilmanifold w d hw hwd M hM).Niltest (fun _ : U => 1))
        (W : (D.raiseStep htd.le).Niltest (fun _ : U => 1)),
        V.ComplexityLE ((p + C) ^ C) ∧
        V.orbit = majorTranslationPolynomialOrbit w d hw hwd (fractionalCoefficientPolynomial F)
          (fractionalMajorPolynomial_support w d F hF) A hA ∧ V.normBound = 1 ∧
        W.ComplexityLE ((p + C) ^ C) ∧
        W.orbit = D.raiseStepRealOrbit htd.le R.orbit ∧ W.normBound = R.normBound ∧
        (∀ i, rationalLogHeight
          (η ((weightedTranslationResidueNilmanifold w d hw hwd M hM).basis i)) ≤ (p + C) ^ C) ∧
        η (centralRationalElement w d hd 1) = 1 ∧
        (∀ z, z ∈ (weightedFiltration w d hwd).realification.subgroup d → ∀ x,
          V.observable (z • x) =
            character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * V.observable x) ∧
        (∀ z, z ∈ (D.raiseStep htd.le).filtration.realification.subgroup d → ∀ x,
          W.observable (z • x) =
            character ((realifyFunctional (0 : L →ₗ[ℚ] ℚ) z.coord : ℝ) : CircleFourier.Circle) *
              W.observable x) ∧
        (∃ x, V.observable x ≠ 0) ∧ (∃ x, W.observable x ≠ 0) ∧
        Real.exp (-((p + C) ^ C)) ≤
          ‖𝔼 x ∈ B, multiplier x * V.eval (sample x) * W.eval (sample x)‖ := by
  obtain ⟨a, ha, hdetector⟩ := exists_reducedMajorTranslationTwistedNiltest_complexity d
  obtain ⟨c, _, hselect⟩ := exists_native_vertical_pair_preserving_characters_power
  obtain ⟨C, hC, hbudget⟩ := exists_reducedTwistedSelectionBudget a c
  refine ⟨C, hC, ?_⟩
  intro X U L _ _ _ m t e w hw hd hwd _ _ _ _ _ _ _ _ _ M hM D htd Ψ F hF A hA
    K T hT hLip R p hp hdim hMp hΨ hK hR hRcap B hB sample β multiplier hβ hmultiplier hcorr
  let Q := reducedMajorTranslationTwistedNiltest w d hw hwd hd M hM Ψ F hF A hA K T hT hLip
  have hQ : Q.ComplexityLE ((p + a) ^ a) :=
    hdetector w hw hwd hd M hM Ψ F hF A hA K T hT hLip hp hdim hMp hΨ hK
  have hpq : p ≤ (p + a) ^ a := le_reducedTwistedInputBudget ha hp
  have hraise := le_raisedNiltestBudget ((p + a) ^ a)
  have hbasecorr : Real.exp (-p) ≤
      ‖𝔼 x ∈ B, multiplier x * Q.eval (sample x) * R.eval (sample x)‖ := by
    convert hcorr using 1
    congr 1
    apply Finset.expect_congr rfl
    intro x hx
    rw [show Q.eval (sample x) = _ from
      reducedMajorTranslationTwistedNiltest_eval w d hw hwd hd M hM Ψ F hF A hA K T hT hLip
        (sample x) (β x) (hβ x hx)]
  have hraisedcorr : Real.exp (-(raisedNiltestBudget ((p + a) ^ a))) ≤
      ‖𝔼 x ∈ B, multiplier x * Q.eval (sample x) * (R.raiseStep htd.le).eval (sample x)‖ := by
    apply (Real.exp_le_exp.mpr (neg_le_neg (hpq.trans hraise))).trans
    simpa only [RationalFilteredNilmanifold.Niltest.raiseStep_eval] using hbasecorr
  obtain ⟨η, η', V, W, hVc, hVo, hVn, hWc, hWo, hWn, hVheight, _, hvertV, _,
      hpresV, _, hVne, hWne, hbias⟩ :=
    hselect (weightedTranslationResidueNilmanifold w d hw hwd M hM) (D.raiseStep htd.le)
      Q (R.raiseStep htd.le) (raisedNiltestBudget ((p + a) ^ a)) (hp.trans (hpq.trans hraise))
      (hQ.mono hraise) (R.raiseStep_complexity htd.le (hp.trans hpq) (hR.mono hpq))
      (by change (1 : ℝ) ≤ 1; exact le_rfl) hRcap
      B hB sample multiplier hmultiplier hraisedcorr
  have hη : η (centralRationalElement w d hd 1) = 1 :=
    weightedTranslation_twisted_selected_frequency_one w d hw hd hwd M hM Ψ
      (specializeMajorParameters (RingHom.id ℝ) (fractionalCoefficientPolynomial F) 0)
      T η V.observable hvertV hVne hpresV
  have hcost := hbudget p hp
  exact ⟨η, V, W, hVc.mono hcost, hVo, hVn, hWc.mono hcost, hWo, hWn,
    fun i => (hVheight i).trans hcost, hη, hvertV,
    D.raiseStep_observable_top_vertical htd W.observable, hVne, hWne,
    (Real.exp_le_exp.mpr (neg_le_neg hcost)).trans hbias⟩

end Erdos3.PolynomialTranslationLie

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RetainedRefiltering
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct BigOperators

theorem exists_retained_symbol_splitting (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι J L : Type*} [Fintype σ] [Fintype ι] [Fintype J]
      [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (U : J → LieSubalgebra ℚ F.AssociatedGraded) (v : J → ι → F.AssociatedGraded)
      (n : J → ℕ) (p : ℝ), 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p → (Fintype.card J : ℝ) ≤ p →
      (∀ i j k, rationalLogHeight (b.repr ⁅b i, b j⁆ k) ≤ p) →
      (∀ j, Submodule.span ℚ (Set.range (v j)) = (U j).toSubmodule) →
      (∀ j, BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω (U j).toSubmodule) →
      (∀ j i k, rationalLogHeight ((F.associatedGradedBasis b ω hF).repr (v j i) k) ≤ p) →
      (∀ j, 0 < n j) → (∀ j, (n j : ℝ) ≤ Real.exp p) →
      ∀ T : σ → ℝ, (∀ i, Real.exp ((p + 2) ^ C) ≤ T i) →
      ∀ g : (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group,
      (∀ j, F.SymbolFactorizationIn b ω hF T
        (F.realPolynomialSymbolHom b ω hF (fun _ => 1) g) p (n j) (U j)) →
      ∃ (m : ℕ) (e₀ p₀ r₀ : (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group),
        0 < m ∧ (m : ℝ) ≤ Real.exp ((p + 2) ^ C) ∧ (∀ j, n j ∣ m) ∧ e₀ * p₀ * r₀ = g ∧
        (∀ t : σ → ℝ, eval₂ t (F.realGradedSymbolPolynomial b ω hF (fun _ => 1)
          (F.realPolynomialSymbolHom b ω hF (fun _ => 1) p₀).coord) ∈
            realificationLieSubalgebra (⨅ j, U j)) ∧
        (∀ α i, |(b.baseChange ℝ).repr
          (coefficients (e₀.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α) i| ≤
            Real.exp ((p + 2) ^ C) / monomialScale T α) ∧
        ((fun z : (σ →₀ ℕ) × ι => (b.baseChange ℝ).repr
          (coefficients (r₀.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) z.1) z.2) ∈ realDenominatorGrid m) ∧
        coefficients (e₀.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 ∧
        coefficients (r₀.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 ∧
        coefficients (p₀.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 =
          coefficients (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 := by
  obtain ⟨K, hK, hsplit⟩ := exists_pointwise_polynomial_symbol_splitting s 1
  refine ⟨2 * K, by omega, ?_⟩
  intro σ ι J L _ _ _ _ _ F b ω hF U v n p hp hι hσ hJ hstructure hv hU hheight hn hnp T hT g hfactor
  classical
  choose E P R hprod hE hR hP using hfactor
  let l := ∏ j, n j
  have hl : 0 < l := Finset.prod_pos (fun j _ => hn j)
  have hdvd (j : J) : n j ∣ l := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  let q := p ^ 2 + p + 2
  have hpq : p ≤ q := by dsimp [q]; nlinarith [sq_nonneg p]
  have hq : 0 ≤ q := hp.trans hpq
  have hq1 : p + 1 ≤ q := by dsimp [q]; nlinarith [sq_nonneg p]
  have hcost : (q + 2) ^ K ≤ (p + 2) ^ (2 * K) := by
    rw [pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    dsimp [q]
    nlinarith
  have hlq : (l : ℝ) ≤ Real.exp q :=
    (product_denominator_le_budget n hp hJ hnp).trans
      (Real.exp_le_exp.mpr (by dsimp [q]; linarith))
  let H := ⌈Real.exp p⌉₊
  have hH : 1 ≤ H := one_le_ceil_exp p
  have hHq : (H : ℝ) ≤ Real.exp q :=
    (ceil_exp_le_exp_add_one hp).trans (Real.exp_le_exp.mpr hq1)
  have hTpos : ∀ i, 0 < T i := fun i => (Real.exp_pos _).trans_le (hT i)
  have hslow : ∀ j, F.SymbolSlowBound b ω hF (fun _ => 1) T (Real.exp ((q + 2) ^ 1)) (E j) := by
    intro j
    apply F.symbolSlowBound_mono b ω hF (fun _ => 1) T hTpos _ (E j) (hE j)
    exact Real.exp_le_exp.mpr (by simpa only [pow_one] using hpq.trans (by linarith : q ≤ q + 2))
  have hrat : ∀ j, F.SymbolRationalGrid b ω hF (fun _ => 1) l (R j) :=
    fun j => F.symbolRationalGrid_mono b ω hF (fun _ => 1) (hn j) (hdvd j) (R j) (hR j)
  obtain ⟨m₀, e₀, p₀, r₀, hm₀, hm₀q, hlm, hepr, hmid, he, hr, he0, hr0, hp0⟩ :=
    hsplit F b ω hF (fun _ => 1) (fun _ => Nat.zero_lt_one) U v hv hU H l q hH hl hq
      (hι.trans hpq) (hσ.trans hpq) (hι.trans hpq) (hJ.trans hpq) hHq hlq
      (fun i j k => rationalHeightLE_ceil_exp (hstructure i j k))
      (fun j i k => rationalHeightLE_ceil_exp (hheight j i k)) T
      (fun i => (Real.exp_le_exp.mpr hcost).trans (hT i)) g E P R hprod
      (fun j => (F.mem_real_symbolPointwiseSubalgebra_iff_values b ω hF (fun _ => 1) (U j) _).mp (hP j))
      hslow hrat
  refine ⟨m₀, e₀, p₀, r₀, hm₀, hm₀q.trans (Real.exp_le_exp.mpr hcost),
    (fun j => (hdvd j).trans hlm), hepr, hmid, ?_, hr, he0, hr0, hp0⟩
  intro α i
  exact (he α i).trans (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hcost)
    (monomialScale_pos T hTpos α).le)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

theorem exists_retained_refiltered_factorization (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι J L : Type*} [Fintype σ] [Fintype ι] [Fintype J]
      [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (w : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ w i}))
      (U : J → LieSubalgebra ℚ F.AssociatedGraded) (v : J → ι → F.AssociatedGraded)
      (n : J → ℕ) (p : ℝ), 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p → (Fintype.card J : ℝ) ≤ p →
      (∀ i j k, rationalLogHeight (b.repr ⁅b i, b j⁆ k) ≤ p) →
      (∀ j, Submodule.span ℚ (Set.range (v j)) = (U j).toSubmodule) →
      (∀ j, BasisGradedSubmodule (F.associatedGradedBasis b w hF) w (U j).toSubmodule) →
      (∀ j i k, rationalLogHeight ((F.associatedGradedBasis b w hF).repr (v j i) k) ≤ p) →
      (∀ j, 0 < n j) → (∀ j, (n j : ℝ) ≤ Real.exp p) →
      ∀ T : σ → ℝ, (∀ i, Real.exp ((p + 2) ^ C) ≤ T i) →
      ∀ g : (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group,
      (∀ j, F.SymbolFactorizationIn b w hF T
        (F.realPolynomialSymbolHom b w hF (fun _ => 1) g) p (n j) (U j)) →
      ∃ (v₀ : Fin (Fintype.card ι) → F.AssociatedGraded)
        (m : ℕ) (e₀ p₀ r₀ : (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group),
        Submodule.span ℚ (Set.range v₀) = (⨅ j, U j).toSubmodule ∧
        BasisGradedSubmodule (F.associatedGradedBasis b w hF) w (⨅ j, U j).toSubmodule ∧
        (∀ i k, rationalLogHeight ((F.associatedGradedBasis b w hF).repr (v₀ i) k) ≤
          ((p + 2) ^ 2 + 2) ^ 63 + 1) ∧
        0 < m ∧ (m : ℝ) ≤ Real.exp ((p + 2) ^ C) ∧ (∀ j, n j ∣ m) ∧ e₀ * p₀ * r₀ = g ∧
        (∀ t : σ → ℝ, eval₂ t (F.realGradedSymbolPolynomial b w hF (fun _ => 1)
          (F.realPolynomialSymbolHom b w hF (fun _ => 1) p₀).coord) ∈
            realificationLieSubalgebra (⨅ j, U j)) ∧
        (∀ α i, |(b.baseChange ℝ).repr
          (coefficients (e₀.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α) i| ≤
            Real.exp ((p + 2) ^ C) / monomialScale T α) ∧
        ((fun z : (σ →₀ ℕ) × ι => (b.baseChange ℝ).repr
          (coefficients (r₀.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) z.1) z.2) ∈ realDenominatorGrid m) ∧
        coefficients (e₀.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 ∧
        coefficients (r₀.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 ∧
        coefficients (p₀.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 =
          coefficients (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 ∧
        (coefficients (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 →
          ∀ t : σ → ℝ, eval₂ t (p₀.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) ∈
            realificationLieSubalgebra (F.gradedRefiltrationSubalgebra (⨅ j, U j))) := by
  obtain ⟨C, hC, hcommon⟩ := exists_retained_symbol_splitting s
  refine ⟨C, hC, ?_⟩
  intro σ ι J L _ _ _ _ _ F b w hF U v n p hp hι hσ hJ hstructure hv hU hheight hn hnp T hT g hfactor
  obtain ⟨m, e₀, p₀, r₀, hm, hmp, hnm, hepr, hmid, he, hr, he0, hr0, hp0⟩ :=
    hcommon F b w hF U v n p hp hι hσ hJ hstructure hv hU hheight hn hnp T hT g hfactor
  obtain ⟨v₀, hv₀, hheight₀⟩ := exists_intersection_spanning_logHeight
    (F.associatedGradedBasis b w hF) U v hv hp hι hι hJ hheight
  have hW : BasisGradedSubmodule (F.associatedGradedBasis b w hF) w (⨅ j, U j).toSubmodule := by
    intro k x hx
    apply (lieSubalgebra_mem_iInf U _).mpr
    intro j
    exact hU j k x ((lieSubalgebra_mem_iInf U x).mp hx j)
  refine ⟨v₀, m, e₀, p₀, r₀, hv₀, hW, hheight₀, hm, hmp, hnm, hepr,
    hmid, he, hr, he0, hr0, hp0, ?_⟩
  intro hzero
  exact F.pointwise_refiltered_values_mem b w hF (fun _ => 1) (⨅ j, U j)
    (fun _ => Nat.zero_lt_one) p₀.coord (hp0.trans hzero) hmid

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.RetainedLatticeNormalization
noncomputable section
namespace OAI

section

namespace Erdos3

open Module NilpotentLieFiltration VectorPolynomial
open scoped TensorProduct

theorem exists_retained_lattice_normalization (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ J L : Type*} [Fintype σ] [Fintype J]
      [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) (w : Fin d → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
      (U : J → LieSubalgebra ℚ D.filtration.AssociatedGraded)
      (v : J → Fin d → D.filtration.AssociatedGraded) (n : J → ℕ)
      (p : ℝ), 0 ≤ p → D.GeometryComplexityLE p →
      (Fintype.card σ : ℝ) ≤ p → (Fintype.card J : ℝ) ≤ p →
      (∀ j, Submodule.span ℚ (Set.range (v j)) = (U j).toSubmodule) →
      (∀ j, BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis w hF) w (U j).toSubmodule) →
      (∀ j i k, rationalLogHeight ((D.filtration.associatedGradedBasis D.basis w hF).repr (v j i) k) ≤ p) →
      (∀ j, 0 < n j) → (∀ j, (n j : ℝ) ≤ Real.exp p) →
      ∀ A : σ → ℝ, (∀ i, Real.exp ((p + C) ^ C) ≤ A i) →
      ∀ g : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group,
      (∀ j, D.filtration.SymbolFactorizationIn D.basis w hF A
        (D.filtration.realPolynomialSymbolHom D.basis w hF (fun _ => 1) g) p (n j) (U j)) →
      ∃ (v₀ : Fin d → D.filtration.AssociatedGraded) (m : ℕ) (κ : D.RealGroup)
        (E b R : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group),
        Submodule.span ℚ (Set.range v₀) = (⨅ j, U j).toSubmodule ∧
        BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis w hF) w (⨅ j, U j).toSubmodule ∧
        (∀ i k, rationalLogHeight ((D.filtration.associatedGradedBasis D.basis w hF).repr (v₀ i) k) ≤
          (p + C) ^ C) ∧
        0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ (∀ j, n j ∣ m) ∧ κ ∈ D.realLattice ∧
        E * b * R * D.filtration.realification.adaptedConstantGroupHom (fun _ => 1) κ = g ∧
        (∀ α i, |(D.basis.baseChange ℝ).repr
          (coefficients (E.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α) i| ≤
            Real.exp ((p + C) ^ C) / monomialScale A α) ∧
        ((fun z : (σ →₀ ℕ) × Fin d => (D.basis.baseChange ℝ).repr
          (coefficients (R.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) z.1) z.2) ∈ realDenominatorGrid m) ∧
        coefficients (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 ∧
        coefficients (R.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 ∧
        (∀ α, coefficients (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α ∈
          D.filtration.realGradedRefiltrationLayer (⨅ j, U j) (Finsupp.weight (fun _ => 1) α)) ∧
        (∀ t : σ → ℝ, eval₂ t (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) ∈
          realificationLieSubalgebra (D.filtration.gradedRefiltrationSubalgebra (⨅ j, U j))) := by
  obtain ⟨c, _, hnormalize⟩ := exists_native_polynomial_normalization s
  obtain ⟨k, _, hcommon⟩ := exists_retained_refiltered_factorization s
  obtain ⟨l, _, hleft⟩ := exists_native_slow_left_constant_bound s
  let N : Polynomial ℕ := (Polynomial.X + Polynomial.C c) ^ c
  let F : Polynomial ℕ := (Polynomial.X + 2) ^ k
  let H : Polynomial ℕ := ((Polynomial.X + 2) ^ 2 + 2) ^ 63 + 1
  let Q : Polynomial ℕ := Polynomial.X + N + F
  let P : Polynomial ℕ := F + H + (Q + Polynomial.C l) ^ l
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro σ J L _ _ _ _ d _ _ _ D w hF U v n p hp hD hσ hJ hv hU hvheight hn hnp A hA g hfactor
  let q := p + (p + c) ^ c + (p + 2) ^ k
  have hn0 : 0 ≤ (p + c) ^ c := by positivity
  have hf0 : 0 ≤ (p + 2) ^ k := by positivity
  have hh0 : 0 ≤ ((p + 2) ^ 2 + 2) ^ 63 + 1 := by positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := by dsimp [q]; linarith
  have hnq : (p + c) ^ c ≤ q := by dsimp [q]; linarith
  have hfq : (p + 2) ^ k ≤ q := by dsimp [q]; linarith
  have hb : (p + 2) ^ k + (((p + 2) ^ 2 + 2) ^ 63 + 1) + (q + l) ^ l ≤ (p + C) ^ C := by
    simpa [P, Q, N, F, H, q, Polynomial.eval₂_pow] using hbudget p hp
  have hl0 : 0 ≤ (q + l) ^ l := by positivity
  have hfC : (p + 2) ^ k ≤ (p + C) ^ C := by linarith
  have hhC : ((p + 2) ^ 2 + 2) ^ 63 + 1 ≤ (p + C) ^ C := by linarith
  have hlC : (q + l) ^ l ≤ (p + C) ^ C := by linarith
  have hApos : ∀ i, 0 < A i := fun i => (Real.exp_pos _).trans_le (hA i)
  obtain ⟨a, κ, g₀, ha, hκ, hnormalizeEq, hg₀zero, hsymbol⟩ :=
    hnormalize D w hF (fun _ : σ => 1) p hp hD g
  have hfactor₀ : ∀ j, D.filtration.SymbolFactorizationIn D.basis w hF A
      (D.filtration.realPolynomialSymbolHom D.basis w hF (fun _ => 1) g₀) p (n j) (U j) := by
    intro j
    rw [hsymbol]
    exact hfactor j
  obtain ⟨v₀, m, e₀, b, R, hv₀, hW, hheight, hm, hmp, hnm, hebr,
      hmid, he, hR, _, hR0, hb0, hvalues⟩ :=
    hcommon D.filtration D.basis w hF U v n p hp
      (by simpa only [Fintype.card_fin] using hD.1) hσ hJ (fun i j k => hD.2.2.1 i j k)
      hv hU hvheight hn hnp A (fun i => (Real.exp_le_exp.mpr hfC).trans (hA i)) g₀ hfactor₀
  let E := D.filtration.realification.adaptedConstantGroupHom (fun _ : σ => 1) a * e₀
  have hE : D.filtration.PolynomialSlowBound D.basis (fun _ : σ => 1) A
      (Real.exp ((p + C) ^ C)) E := by
    have hsmall := hleft D w hF q hq (RationalFilteredNilmanifold.GeometryComplexityLE.mono D hD hpq)
      (hσ.trans hpq) A hApos a (fun i => (ha i).trans (Real.exp_le_exp.mpr hnq)) e₀
      (D.filtration.polynomialSlowBound_mono D.basis (fun _ => 1) A hApos (Real.exp_le_exp.mpr hfq) e₀ he)
    exact D.filtration.polynomialSlowBound_mono D.basis (fun _ => 1) A hApos
      (Real.exp_le_exp.mpr hlC) E hsmall
  have hprod : E * b * R * D.filtration.realification.adaptedConstantGroupHom (fun _ => 1) κ = g := by
    calc
      _ = D.filtration.realification.adaptedConstantGroupHom (fun _ => 1) a *
          (e₀ * b * R) * D.filtration.realification.adaptedConstantGroupHom (fun _ => 1) κ := by
        simp only [E, mul_assoc]
      _ = g := by rw [hebr]; exact hnormalizeEq
  let e := Fintype.equivFin (Fin d)
  have hrange : Set.range (fun i => v₀ (e i)) = Set.range v₀ := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e i, rfl⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := e.surjective i
      exact ⟨j, congrArg v₀ hj⟩
  have hv' : Submodule.span ℚ (Set.range (fun i => v₀ (e i))) = (⨅ j, U j).toSubmodule := by
    rw [hrange]
    exact hv₀
  refine ⟨(fun i => v₀ (e i)), m, κ, E, b, R, hv', hW,
    (fun i j => (hheight (e i) j).trans hhC), hm,
    hmp.trans (Real.exp_le_exp.mpr hfC), hnm, hκ, hprod, hE, hR,
    hb0.trans hg₀zero, hR0, ?_, hvalues hg₀zero⟩
  exact (D.filtration.real_symbol_values_iff_refiltration_coefficients D.basis w hF
    (fun _ => 1) (⨅ j, U j) b.coord).mp hmid

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.ActualOrdinaryPointwiseSpanning
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {ι κ L M : Type*} [LieRing L] [LieAlgebra ℚ L]
  [LieRing M] [LieAlgebra ℚ M] {s t : ℕ}
  (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
  (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (f : Basis κ ℚ M) (ν : κ → ℕ)
  (hG : ∀ j, G.layer j = Submodule.span ℚ (f '' {i | j ≤ ν i}))
  (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)

theorem associatedGradedMap_basis_logHeight {p : ℝ} (hp : 0 ≤ p)
    (hφH : ∀ i j, rationalLogHeight (f.repr (φ (e i)) j) ≤ p) (i : ι) (j : κ) :
    rationalLogHeight ((G.associatedGradedBasis f ν hG).repr
      (F.associatedGradedMap G φ hφ (F.associatedGradedBasis e ω hF i)) j) ≤ p := by
  classical
  rw [F.associatedGradedMap_basis_repr G e ω hF f ν hG φ hφ]
  split_ifs
  · exact hφH i j
  · simpa [rationalLogHeight] using hp

theorem exists_associatedGradedMap_comap_bounded_spanning [Fintype ι] [Fintype κ]
    (U : LieSubalgebra ℚ G.AssociatedGraded) (v : κ → G.AssociatedGraded)
    (hv : Submodule.span ℚ (Set.range v) = U.toSubmodule)
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hvH : ∀ a j, rationalLogHeight ((G.associatedGradedBasis f ν hG).repr (v a) j) ≤ p)
    (hφH : ∀ i j, rationalLogHeight (f.repr (φ (e i)) j) ≤ p) :
    ∃ u : ι → F.AssociatedGraded,
      Submodule.span ℚ (Set.range u) =
        (U.comap (F.associatedGradedMap G φ hφ)).toSubmodule ∧
      ∀ a i, rationalLogHeight ((F.associatedGradedBasis e ω hF).repr (u a) i) ≤
        preimageBasisBudget p + 1 := by
  classical
  let eA := F.associatedGradedBasis e ω hF
  let fA := G.associatedGradedBasis f ν hG
  let T := (F.associatedGradedMap G φ hφ).toLinearMap
  let K := U.toSubmodule.comap T
  have heH (a i : ι) : rationalLogHeight (eA.repr (eA a) i) ≤ p := by
    rw [Basis.repr_self, Finsupp.single_apply]
    split_ifs <;> simpa [rationalLogHeight] using hp
  obtain ⟨b, hb⟩ := exists_preimage_basis_logHeight eA fA ⊤ U.toSubmodule T eA v
    eA.span_eq hv hp hκ hι hκ heH hvH
    (F.associatedGradedMap_basis_logHeight G e ω hF f ν hG φ hφ hp hφH)
  have hspan : Submodule.span ℚ (Set.range (fun a => (b a : F.AssociatedGraded))) = K := by
    change Submodule.span ℚ (Set.range ((⊤ ⊓ K).subtype ∘ b)) = K
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top,
      Submodule.range_subtype, top_inf_eq]
  obtain ⟨z, hz, hzH⟩ := exists_bounded_submodule_ambient_spanning eA K
    (fun a => (b a : F.AssociatedGraded)) hspan (one_le_ceil_exp (preimageBasisBudget p))
    (fun a i => rationalHeightLE_ceil_exp (hb a i))
  refine ⟨fun a => z (Fintype.equivFin ι a), ?_, fun a i => ?_⟩
  · change Submodule.span ℚ (Set.range (z ∘ Fintype.equivFin ι)) = K
    rw [Set.range_comp, (Fintype.equivFin ι).surjective.range_eq, Set.image_univ]
    exact hz
  · exact rationalLogHeight_le_of_height (hzH _ i)
      (ceil_exp_le_exp_add_one (preimageBasisBudget_nonneg hp))

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {ι κ γ L M : Type*} [LieRing L] [LieAlgebra ℚ L]
  [LieRing M] [LieAlgebra ℚ M] {s t : ℕ}
  (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
  (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)

noncomputable def gradedImageSpanningFamily (v : γ → F.AssociatedGraded) :
    γ → G.AssociatedGraded := fun a => F.associatedGradedMap G φ hφ (v a)

theorem gradedImageSpanningFamily_span (W : LieSubalgebra ℚ F.AssociatedGraded)
    (v : γ → F.AssociatedGraded) (hv : Submodule.span ℚ (Set.range v) = W.toSubmodule) :
    Submodule.span ℚ (Set.range (F.gradedImageSpanningFamily G φ hφ v)) =
      (W.map (F.associatedGradedMap G φ hφ)).toSubmodule := by
  change Submodule.span ℚ (Set.range ((F.associatedGradedMap G φ hφ).toLinearMap ∘ v)) =
    W.toSubmodule.map (F.associatedGradedMap G φ hφ).toLinearMap
  rw [Set.range_comp, ← Submodule.map_span, hv]

variable (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (c : Basis κ ℚ M) (ν : κ → ℕ)
  (hG : ∀ j, G.layer j = Submodule.span ℚ (c '' {i | j ≤ ν i}))

theorem gradedImageSpanningFamily_logHeight [Fintype ι]
    (v : γ → F.AssociatedGraded) {p : ℝ} (hp : 0 ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p)
    (hvH : ∀ a i, rationalLogHeight ((F.associatedGradedBasis e ω hF).repr (v a) i) ≤ p)
    (hφH : ∀ i j, rationalLogHeight (c.repr (φ (e i)) j) ≤ p) (a : γ) (j : κ) :
    rationalLogHeight ((G.associatedGradedBasis c ν hG).repr
      (F.gradedImageSpanningFamily G φ hφ v a) j) ≤ (p + 2) ^ 4 := by
  exact linearMap_coordinate_logHeight (F.associatedGradedBasis e ω hF)
    (G.associatedGradedBasis c ν hG) (F.associatedGradedMap G φ hφ).toLinearMap hp hι
    (F.associatedGradedMap_basis_logHeight G e ω hF c ν hG φ hφ hp hφH) (v a) (hvH a) j

theorem gradedImage_bounded_spanning [Fintype ι]
    (W : LieSubalgebra ℚ F.AssociatedGraded) (v : γ → F.AssociatedGraded)
    (hv : Submodule.span ℚ (Set.range v) = W.toSubmodule)
    (hW : BasisGradedSubmodule (F.associatedGradedBasis e ω hF) ω W.toSubmodule)
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hvH : ∀ a i, rationalLogHeight ((F.associatedGradedBasis e ω hF).repr (v a) i) ≤ p)
    (hφH : ∀ i j, rationalLogHeight (c.repr (φ (e i)) j) ≤ p) :
    Submodule.span ℚ (Set.range (F.gradedImageSpanningFamily G φ hφ v)) =
      (W.map (F.associatedGradedMap G φ hφ)).toSubmodule ∧
    BasisGradedSubmodule (G.associatedGradedBasis c ν hG) ν
      (W.map (F.associatedGradedMap G φ hφ)).toSubmodule ∧
    ∀ a j, rationalLogHeight ((G.associatedGradedBasis c ν hG).repr
      (F.gradedImageSpanningFamily G φ hφ v a) j) ≤ (p + 2) ^ 4 := by
  exact ⟨F.gradedImageSpanningFamily_span G φ hφ W v hv,
    F.associatedGradedMap_image_graded G e ω hF c ν hG φ hφ W hW,
    F.gradedImageSpanningFamily_logHeight G φ hφ e ω hF c ν hG v hp hι hvH hφH⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

theorem gradedImagePointwiseSpanning_heightBound {p : ℝ} (hp : 0 ≤ p) :
    (⌈Real.exp ((p + 2) ^ 4)⌉₊ : ℝ) ≤ Real.exp ((p + 2) ^ 5) := by
  apply (ceil_exp_le_exp_add_one (by positivity : 0 ≤ (p + 2) ^ 4)).trans
  apply Real.exp_le_exp.mpr
  have hpow : 1 ≤ (p + 2) ^ 4 := one_le_pow₀ (by linarith)
  calc
    (p + 2) ^ 4 + 1 ≤ (p + 2) ^ 4 + (p + 2) ^ 4 := by linarith only [hpow]
    _ = (p + 2) ^ 4 * 2 := by ring
    _ ≤ (p + 2) ^ 4 * (p + 2) :=
      mul_le_mul_of_nonneg_left (by linarith : 2 ≤ p + 2) (by positivity)
    _ = (p + 2) ^ 5 := by ring

theorem pointwiseSpanningIndex_card_le
    {σ κ γ M : Type*} [Fintype σ] [Fintype κ] [Fintype γ]
    [LieRing M] [LieAlgebra ℚ M] {t : ℕ}
    (G : NilpotentLieFiltration M t) (c : Basis κ ℚ M) (ν : κ → ℕ)
    (hG : ∀ j, G.layer j = Submodule.span ℚ (c '' {i | j ≤ ν i}))
    (w : σ → ℕ) (hw : ∀ i, 0 < w i) [Fintype (SymbolBasisIndex w ν)]
    {p : ℝ} (hp : 0 ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hγ : (Fintype.card γ : ℝ) ≤ p) (hσ : (Fintype.card σ : ℝ) ≤ p) :
    (Fintype.card (SymbolBasisIndex w ν × γ) : ℝ) ≤ pointwiseFastSectionInput t p :=
  (G.pointwiseSymbolSpanning_section_counts (ξ := γ) G c ν hG c ν hG w hw
    hp hκ hκ hγ hσ).1

variable {σ ι κ γ L M : Type*} [LieRing L] [LieAlgebra ℚ L]
  [LieRing M] [LieAlgebra ℚ M] {s t : ℕ}
  (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
  (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)
  (c : Basis κ ℚ M) (ν : κ → ℕ)
  (hG : ∀ j, G.layer j = Submodule.span ℚ (c '' {i | j ≤ ν i}))
  (w : σ → ℕ)

noncomputable def gradedImagePointwiseSpanningFamily (v : γ → F.AssociatedGraded) :
    SymbolBasisIndex w ν × γ → G.PolynomialSymbol w :=
  G.pointwiseSymbolSpanningFamily c ν hG w (F.gradedImageSpanningFamily G φ hφ v)

variable (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))

theorem gradedImagePointwiseSpanningFamily_span [Fintype (SymbolBasisIndex w ν)]
    (W : LieSubalgebra ℚ F.AssociatedGraded) (v : γ → F.AssociatedGraded)
    (hW : BasisGradedSubmodule (F.associatedGradedBasis e ω hF) ω W.toSubmodule)
    (hv : Submodule.span ℚ (Set.range v) = W.toSubmodule) :
    Submodule.span ℚ (Set.range
      (F.gradedImagePointwiseSpanningFamily G φ hφ c ν hG w v)) =
      (G.symbolPointwiseSubalgebra c ν hG w
        (W.map (F.associatedGradedMap G φ hφ))).toSubmodule := by
  exact G.pointwiseSymbolSpanningFamily_span c ν hG w
    (W.map (F.associatedGradedMap G φ hφ))
    (F.associatedGradedMap_image_graded G e ω hF c ν hG φ hφ W hW)
    (F.gradedImageSpanningFamily G φ hφ v)
    (F.gradedImageSpanningFamily_span G φ hφ W v hv)

theorem gradedImagePointwiseSpanningFamily_height [Fintype ι]
    (v : γ → F.AssociatedGraded) {p : ℝ} (hp : 0 ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p)
    (hvH : ∀ a i, rationalLogHeight
      ((F.associatedGradedBasis e ω hF).repr (v a) i) ≤ p)
    (hφH : ∀ i j, rationalLogHeight (c.repr (φ (e i)) j) ≤ p) :
    ∀ z i, RationalHeightLE ((G.polynomialSymbolBasis c ν hG w).repr
      (F.gradedImagePointwiseSpanningFamily G φ hφ c ν hG w v z) i)
        ⌈Real.exp ((p + 2) ^ 4)⌉₊ := by
  exact G.pointwiseSymbolSpanningFamily_height c ν hG w
    (F.gradedImageSpanningFamily G φ hφ v) (one_le_ceil_exp _)
    (fun a j => rationalHeightLE_ceil_exp
      (F.gradedImageSpanningFamily_logHeight G φ hφ e ω hF c ν hG v hp hι hvH hφH a j))

theorem gradedImagePointwiseSpanningFamily_controlled
    [Fintype σ] [Fintype ι] [Fintype κ] [Fintype γ]
    [Fintype (SymbolBasisIndex w ν)]
    (W : LieSubalgebra ℚ F.AssociatedGraded) (v : γ → F.AssociatedGraded)
    (hW : BasisGradedSubmodule (F.associatedGradedBasis e ω hF) ω W.toSubmodule)
    (hv : Submodule.span ℚ (Set.range v) = W.toSubmodule)
    (hw : ∀ i, 0 < w i) {p : ℝ} (hp : 0 ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hγ : (Fintype.card γ : ℝ) ≤ p) (hσ : (Fintype.card σ : ℝ) ≤ p)
    (hvH : ∀ a i, rationalLogHeight
      ((F.associatedGradedBasis e ω hF).repr (v a) i) ≤ p)
    (hφH : ∀ i j, rationalLogHeight (c.repr (φ (e i)) j) ≤ p) :
    Submodule.span ℚ (Set.range
      (F.gradedImagePointwiseSpanningFamily G φ hφ c ν hG w v)) =
        (G.symbolPointwiseSubalgebra c ν hG w
          (W.map (F.associatedGradedMap G φ hφ))).toSubmodule ∧
    BasisGradedSubmodule (G.associatedGradedBasis c ν hG) ν
      (W.map (F.associatedGradedMap G φ hφ)).toSubmodule ∧
    (∀ z i, RationalHeightLE ((G.polynomialSymbolBasis c ν hG w).repr
      (F.gradedImagePointwiseSpanningFamily G φ hφ c ν hG w v z) i)
        ⌈Real.exp ((p + 2) ^ 4)⌉₊) ∧
    (Fintype.card (SymbolBasisIndex w ν × γ) : ℝ) ≤ pointwiseFastSectionInput t p ∧
    1 ≤ ⌈Real.exp ((p + 2) ^ 4)⌉₊ ∧
    (⌈Real.exp ((p + 2) ^ 4)⌉₊ : ℝ) ≤ Real.exp ((p + 2) ^ 5) := by
  exact ⟨F.gradedImagePointwiseSpanningFamily_span G φ hφ c ν hG w e ω hF W v hW hv,
    F.associatedGradedMap_image_graded G e ω hF c ν hG φ hφ W hW,
    F.gradedImagePointwiseSpanningFamily_height G φ hφ c ν hG w e ω hF v hp hι hvH hφH,
    G.pointwiseSpanningIndex_card_le c ν hG w hw hp hκ hγ hσ,
    one_le_ceil_exp _, gradedImagePointwiseSpanning_heightBound hp⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

noncomputable def ordinaryImagePointwiseBudget (s t : ℕ) (p : ℝ) : ℝ :=
  pointwiseFastSectionInput s p + pointwiseFastSectionInput t p + (p + 2) ^ 5

private theorem sectionInput_nonneg (s : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ pointwiseFastSectionInput s p := by
  unfold pointwiseFastSectionInput
  positivity

theorem ordinaryImagePointwiseBudget_source (s t : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    pointwiseFastSectionInput s p ≤ ordinaryImagePointwiseBudget s t p := by
  have ht := sectionInput_nonneg t hp
  have hh : 0 ≤ (p + 2) ^ 5 := by positivity
  unfold ordinaryImagePointwiseBudget
  linarith

theorem ordinaryImagePointwiseBudget_target (s t : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    pointwiseFastSectionInput t p ≤ ordinaryImagePointwiseBudget s t p := by
  have hs := sectionInput_nonneg s hp
  have hh : 0 ≤ (p + 2) ^ 5 := by positivity
  unfold ordinaryImagePointwiseBudget
  linarith

theorem ordinaryImagePointwiseBudget_height (s t : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    (p + 2) ^ 5 ≤ ordinaryImagePointwiseBudget s t p := by
  have hs := sectionInput_nonneg s hp
  have ht := sectionInput_nonneg t hp
  unfold ordinaryImagePointwiseBudget
  linarith

theorem ordinaryImagePointwiseBudget_ge (s t : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    p ≤ ordinaryImagePointwiseBudget s t p :=
  (pointwiseFastSectionInput_ge s hp).trans (ordinaryImagePointwiseBudget_source s t hp)

private theorem symbolCount_le_sectionInput (s : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    (p + (s + 3)) ^ (s + 3) ≤ pointwiseFastSectionInput s p := by
  have h : 0 ≤ (p + (s + 3)) ^ (s + 3) := by positivity
  unfold pointwiseFastSectionInput
  nlinarith [sq_nonneg ((p + (s + 3)) ^ (s + 3))]

variable {σ ι κ γ L M : Type*} [Fintype σ] [Fintype ι] [Fintype κ] [Fintype γ]
  [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M] {s t : ℕ}
  (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
  (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)
  (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (c : Basis κ ℚ M) (ν : κ → ℕ)
  (hG : ∀ j, G.layer j = Submodule.span ℚ (c '' {i | j ≤ ν i}))

theorem ordinaryGradedImagePointwiseSpanning_controlled
    (W : LieSubalgebra ℚ F.AssociatedGraded) (v : γ → F.AssociatedGraded)
    (hW : BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω W.toSubmodule)
    (hv : Submodule.span ℚ (Set.range v) = W.toSubmodule)
    {p : ℝ} (hp : 0 ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hγ : (Fintype.card γ : ℝ) ≤ p) (hσ : (Fintype.card σ : ℝ) ≤ p)
    (hvH : ∀ a i, rationalLogHeight
      ((F.associatedGradedBasis b ω hF).repr (v a) i) ≤ p)
    (hφH : ∀ i j, rationalLogHeight (c.repr (φ (b i)) j) ≤ p) :
    let vg := F.gradedImagePointwiseSpanningFamily G φ hφ c ν hG (fun _ : σ => 1) v
    Submodule.span ℚ (Set.range vg) =
        (G.symbolPointwiseSubalgebra c ν hG (fun _ : σ => 1)
          (W.map (F.associatedGradedMap G φ hφ))).toSubmodule ∧
    BasisGradedSubmodule (G.associatedGradedBasis c ν hG) ν
      (W.map (F.associatedGradedMap G φ hφ)).toSubmodule ∧
    (∀ z i, RationalHeightLE ((G.polynomialSymbolBasis c ν hG (fun _ : σ => 1)).repr
      (vg z) i) ⌈Real.exp ((p + 2) ^ 4)⌉₊) ∧
    (Nat.card (SymbolBasisIndex (fun _ : σ => 1) ω) : ℝ) ≤ ordinaryImagePointwiseBudget s t p ∧
    (Nat.card (SymbolBasisIndex (fun _ : σ => 1) ν) : ℝ) ≤ ordinaryImagePointwiseBudget s t p ∧
    (Nat.card (SymbolBasisIndex (fun _ : σ => 1) ν × γ) : ℝ) ≤ ordinaryImagePointwiseBudget s t p ∧
    1 ≤ ⌈Real.exp ((p + 2) ^ 4)⌉₊ ∧
    (⌈Real.exp ((p + 2) ^ 4)⌉₊ : ℝ) ≤ Real.exp (ordinaryImagePointwiseBudget s t p) := by
  let : Fintype (SymbolBasisIndex (fun _ : σ => 1) ω) :=
    F.ordinarySymbolBasisFintype b ω hF
  let : Fintype (SymbolBasisIndex (fun _ : σ => 1) ν) :=
    G.ordinarySymbolBasisFintype c ν hG
  obtain ⟨hspan, hgraded, hheight, hcount, hH, hHexp⟩ :=
    F.gradedImagePointwiseSpanningFamily_controlled G φ hφ c ν hG (fun _ : σ => 1)
      b ω hF W v hW hv (fun _ => Nat.zero_lt_one) hp hι hκ hγ hσ hvH hφH
  refine ⟨hspan, hgraded, hheight, ?_, ?_, ?_, hH, ?_⟩
  · have hsource := F.symbolBasisIndex_card_le_spanning_budget b ω hF
      (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) hp hι hσ
    simpa only [Nat.card_eq_fintype_card] using
      (hsource.trans (symbolCount_le_sectionInput s hp)).trans
        (ordinaryImagePointwiseBudget_source s t hp)
  · have htarget := G.symbolBasisIndex_card_le_spanning_budget c ν hG
      (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) hp hκ hσ
    simpa only [Nat.card_eq_fintype_card] using
      (htarget.trans (symbolCount_le_sectionInput t hp)).trans
        (ordinaryImagePointwiseBudget_target s t hp)
  · simpa only [Nat.card_eq_fintype_card] using
      hcount.trans (ordinaryImagePointwiseBudget_target s t hp)
  · exact hHexp.trans (Real.exp_le_exp.mpr (ordinaryImagePointwiseBudget_height s t hp))

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedCandidateCommonFastGeometry
noncomputable section
namespace OAI

section

namespace Erdos3
open Module
open scoped Matrix

variable {ι η V : Type*} [Fintype ι] [Fintype η]
  [AddCommGroup V] [Module ℚ V]

theorem basis_generator_matrix_range (b : Basis ι ℚ V) (v : η → V)
    (U : Submodule ℚ V) (hspan : Submodule.span ℚ (Set.range v) = U) :
    LinearMap.range (Matrix.mulVecLin (show Matrix ι η ℚ from fun i j => b.repr (v j) i)) =
      U.map b.equivFun.toLinearMap := by
  rw [Matrix.range_mulVecLin, ← hspan, Submodule.map_span, ← Set.range_comp]
  rfl

theorem exists_submodule_quotient_presentation_exp_height
    [DecidableEq ι] (b : Basis ι ℚ V) (U : Submodule ℚ V) (v : η → V)
    (hspan : Submodule.span ℚ (Set.range v) = U) {H : ℕ} (hHpos : 1 ≤ H)
    (hv : ∀ i j, RationalHeightLE (b.repr (v j) i) H)
    {p : ℝ} (hp : 0 ≤ p) (hrows : (Fintype.card ι : ℝ) ≤ p)
    (hcols : (Fintype.card η : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p) :
    ∃ d : ℕ, d ≤ Fintype.card ι ∧
      ∃ D : Matrix (Fin d) ι ℚ, ∃ T : Matrix ι (Fin d) ℚ,
        LinearMap.ker D.mulVecLin = U.map b.equivFun.toLinearMap ∧ D * T = 1 ∧
        (∀ i j, ((D i j).num.natAbs : ℝ) ≤ Real.exp ((p + 2) ^ 7) ∧
          ((D i j).den : ℝ) ≤ Real.exp ((p + 2) ^ 7)) ∧
        ∀ i j, ((T i j).num.natAbs : ℝ) ≤ Real.exp ((p + 2) ^ 45) ∧
          ((T i j).den : ℝ) ≤ Real.exp ((p + 2) ^ 45) := by
  obtain ⟨d, hd, D, T, hker, hDT, hD, hT⟩ :=
    exists_quotient_presentation_exp_height (fun i j => b.repr (v j) i)
      hHpos hv hp hrows hcols hH
  exact ⟨d, hd, D, T, hker.trans (basis_generator_matrix_range b v U hspan), hDT, hD, hT⟩

end Erdos3

end

section

namespace Erdos3
open Module
open scoped Matrix TensorProduct Classical

theorem exists_bounded_submodule_quotient_section_with_coordinates
    {ι η V : Type*} [Fintype ι] [Fintype η] [DecidableEq ι]
    [AddCommGroup V] [Module ℚ V]
    (b : Basis ι ℚ V) (U : Submodule ℚ V) (v : η → V)
    (hspan : Submodule.span ℚ (Set.range v) = U) {H : ℕ} (hHpos : 1 ≤ H)
    (hv : ∀ i j, RationalHeightLE (b.repr (v j) i) H)
    {p : ℝ} (hp : 0 ≤ p) (hrows : (Fintype.card ι : ℝ) ≤ p)
    (hcols : (Fintype.card η : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p) :
    ∃ d : ℕ, d ≤ Fintype.card ι ∧
      ∃ (eQ : Basis (Fin d) ℚ (V ⧸ U)) (S : (V ⧸ U) →ₗ[ℚ] V) (qS : ℕ),
        Function.RightInverse S U.mkQ ∧
        Function.RightInverse (S.baseChange ℝ) (U.mkQ.baseChange ℝ) ∧
        0 < qS ∧ (qS : ℝ) ≤ Real.exp ((p + 2) ^ 47) ∧
        (∀ i j, |(b.baseChange ℝ).repr
          (S.baseChange ℝ ((eQ.baseChange ℝ) j)) i| ≤ Real.exp ((p + 2) ^ 45)) ∧
        (∀ j, (fun i => (b.baseChange ℝ).repr
          (S.baseChange ℝ ((eQ.baseChange ℝ) j)) i) ∈ realDenominatorGrid qS) ∧
        ∀ j i, RationalHeightLE (((eQ.coord j).comp U.mkQ) (b i))
          ⌈Real.exp ((p + 2) ^ 7)⌉₊ := by
  obtain ⟨d, hd, D, T, hker, hDT, hD, hT⟩ :=
    exists_submodule_quotient_presentation_exp_height b U v hspan hHpos hv hp hrows hcols hH
  obtain ⟨eQ, S, hright, hrightR, _hentryQ, hentryR, hcoord⟩ :=
    exists_submoduleQuotientSectionBasis_with_coordinates b U D T hker hDT
  have hdim : (Fintype.card (Fin d) : ℝ) ≤ p := by
    simp only [Fintype.card_fin]
    exact (Nat.cast_le.mpr hd).trans hrows
  obtain ⟨habs, qS, _heq, hqS, hqSbound, hgrid⟩ :=
    rational_section_entry_budget T hp hrows hdim hT
  refine ⟨d, hd, eQ, S, qS, hright, hrightR, hqS, hqSbound, ?_, ?_, ?_⟩
  · intro i j
    rw [hentryR]
    exact habs i j
  · intro j
    choose z hz using fun i => hgrid i j
    refine ⟨z, ?_⟩
    funext i
    change (z i : ℝ) = (qS : ℝ) * (b.baseChange ℝ).repr
      (S.baseChange ℝ ((eQ.baseChange ℝ) j)) i
    rw [hentryR]
    exact (hz i).symm
  · intro j i
    change RationalHeightLE (eQ.repr (U.mkQ (b i)) j) _
    rw [hcoord]
    exact ⟨Nat.cast_le.mp ((hD j i).1.trans (Nat.le_ceil _)),
      Nat.cast_le.mp ((hD j i).2.trans (Nat.le_ceil _))⟩

theorem exists_bounded_submodule_quotient_section
    {ι η V : Type*} [Fintype ι] [Fintype η] [DecidableEq ι]
    [AddCommGroup V] [Module ℚ V]
    (b : Basis ι ℚ V) (U : Submodule ℚ V) (v : η → V)
    (hspan : Submodule.span ℚ (Set.range v) = U) {H : ℕ} (hHpos : 1 ≤ H)
    (hv : ∀ i j, RationalHeightLE (b.repr (v j) i) H)
    {p : ℝ} (hp : 0 ≤ p) (hrows : (Fintype.card ι : ℝ) ≤ p)
    (hcols : (Fintype.card η : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p) :
    ∃ d : ℕ, d ≤ Fintype.card ι ∧
      ∃ (eQ : Basis (Fin d) ℚ (V ⧸ U)) (S : (V ⧸ U) →ₗ[ℚ] V) (qS : ℕ),
        Function.RightInverse S U.mkQ ∧
        Function.RightInverse (S.baseChange ℝ) (U.mkQ.baseChange ℝ) ∧
        0 < qS ∧ (qS : ℝ) ≤ Real.exp ((p + 2) ^ 47) ∧
        (∀ i j, |(b.baseChange ℝ).repr
          (S.baseChange ℝ ((eQ.baseChange ℝ) j)) i| ≤ Real.exp ((p + 2) ^ 45)) ∧
        ∀ j, (fun i => (b.baseChange ℝ).repr
          (S.baseChange ℝ ((eQ.baseChange ℝ) j)) i) ∈ realDenominatorGrid qS := by
  obtain ⟨d, hd, eQ, S, qS, hright, hrightR, hqS, hqSbound, hentry, hgrid, _hcoord⟩ :=
    exists_bounded_submodule_quotient_section_with_coordinates b U v hspan hHpos hv
      hp hrows hcols hH
  exact ⟨d, hd, eQ, S, qS, hright, hrightR, hqS, hqSbound, hentry, hgrid⟩

end Erdos3

end

section

namespace Erdos3

open Module
open scoped Classical TensorProduct

def allocatedCandidateCommonFastSectionInput (p : ℝ) : ℝ := (p + 2) ^ 4 + 1

def allocatedCandidateCommonFastGeometryLog (p : ℝ) : ℝ :=
  (allocatedCandidateCommonFastSectionInput p + 2) ^ 47 + 1

noncomputable def allocatedCandidateCommonFastCoordinateHeight (p : ℝ) : ℕ :=
  ⌈Real.exp ((allocatedCandidateCommonFastSectionInput p + 2) ^ 7)⌉₊

theorem allocatedCandidateCommonFastSectionInput_bounds {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ allocatedCandidateCommonFastSectionInput p ∧
    p ≤ allocatedCandidateCommonFastSectionInput p := by
  have hbase : 1 ≤ p + 2 := by linarith
  have hp4 : p + 2 ≤ (p + 2) ^ 4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hbase (show 1 ≤ (4 : ℕ) by omega)
  dsimp [allocatedCandidateCommonFastSectionInput]
  constructor <;> linarith

theorem allocatedCandidateCommonFastGeometryLog_bounds {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ allocatedCandidateCommonFastGeometryLog p ∧
    allocatedCandidateCommonFastSectionInput p ≤ allocatedCandidateCommonFastGeometryLog p := by
  have hq := (allocatedCandidateCommonFastSectionInput_bounds hp).1
  have hbase : 1 ≤ allocatedCandidateCommonFastSectionInput p + 2 := by linarith
  have hpow : allocatedCandidateCommonFastSectionInput p + 2 ≤
      (allocatedCandidateCommonFastSectionInput p + 2) ^ 47 := by
    simpa only [pow_one] using pow_le_pow_right₀ hbase (show 1 ≤ (47 : ℕ) by omega)
  dsimp [allocatedCandidateCommonFastGeometryLog]
  constructor <;> linarith

theorem allocatedCandidateCommonFastCoordinateHeight_bounds {p : ℝ} (hp : 0 ≤ p) :
    1 ≤ allocatedCandidateCommonFastCoordinateHeight p ∧
    (allocatedCandidateCommonFastCoordinateHeight p : ℝ) ≤
      Real.exp (allocatedCandidateCommonFastGeometryLog p) := by
  refine ⟨one_le_ceil_exp _, ?_⟩
  have hq := (allocatedCandidateCommonFastSectionInput_bounds hp).1
  apply (ceil_exp_le_exp_add_one (by positivity :
    0 ≤ (allocatedCandidateCommonFastSectionInput p + 2) ^ 7)).trans
  apply Real.exp_le_exp.mpr
  have hpow := pow_le_pow_right₀ (by linarith :
    1 ≤ allocatedCandidateCommonFastSectionInput p + 2) (by omega : 7 ≤ (47 : ℕ))
  dsimp [allocatedCandidateCommonFastGeometryLog]
  linarith only [hpow]

def allocatedCandidateCommonFastBudget (s : ℕ) (p : ℝ) : ℝ :=
  allocatedCandidateCommonFastGeometryLog p +
    NilpotentLieFiltration.pointwiseFastSectionInput s p

theorem allocatedCandidateCommonFastBudget_bounds (s : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    allocatedCandidateCommonFastGeometryLog p ≤ allocatedCandidateCommonFastBudget s p ∧
    NilpotentLieFiltration.pointwiseFastSectionInput s p ≤ allocatedCandidateCommonFastBudget s p ∧
    p ≤ allocatedCandidateCommonFastBudget s p := by
  have hgeom := allocatedCandidateCommonFastGeometryLog_bounds hp
  have hpoint : 0 ≤ NilpotentLieFiltration.pointwiseFastSectionInput s p := by
    dsimp [NilpotentLieFiltration.pointwiseFastSectionInput]
    positivity
  have hpg := (allocatedCandidateCommonFastSectionInput_bounds hp).2.trans hgeom.2
  dsimp [allocatedCandidateCommonFastBudget]
  constructor
  · linarith only [hpoint]
  constructor
  · linarith only [hgeom.1]
  · linarith only [hpg, hpoint]

theorem allocatedCandidateCommonFastGeneratorHeight_le {p : ℝ} (hp : 0 ≤ p) :
    (⌈Real.exp ((p + 2) ^ 4)⌉₊ : ℝ) ≤
      Real.exp (allocatedCandidateCommonFastGeometryLog p) := by
  apply (ceil_exp_le_exp_add_one (by positivity : 0 ≤ (p + 2) ^ 4)).trans
  exact Real.exp_le_exp.mpr (allocatedCandidateCommonFastGeometryLog_bounds hp).2

theorem exists_allocatedCandidateCommonFastBudget (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      allocatedCandidateCommonFastBudget s p ≤ (p + C) ^ C := by
  let X : Polynomial ℕ := Polynomial.X
  let Q := (X + 2) ^ 4 + 1
  let A := (X + Polynomial.C (s + 3)) ^ (s + 3)
  let P := (Q + 2) ^ 47 + 1 + (2 * A + A ^ 2 + X)
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro p hp
  simpa [P, Q, A, X, Polynomial.eval₂_pow, allocatedCandidateCommonFastBudget,
    allocatedCandidateCommonFastGeometryLog, allocatedCandidateCommonFastSectionInput,
    NilpotentLieFiltration.pointwiseFastSectionInput] using hbudget p hp

namespace NilpotentLieFiltration

variable {ι κ γ L M : Type*} [Fintype ι] [Fintype κ] [Fintype γ]
    [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M] {s t : ℕ}
    (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (c : Basis κ ℚ M) (ν : κ → ℕ)
    (hG : ∀ j, G.layer j = Submodule.span ℚ (c '' {i | j ≤ ν i}))
    (W : LieSubalgebra ℚ F.AssociatedGraded)
    (v : γ → F.AssociatedGraded)
    (hv : Submodule.span ℚ (Set.range v) = W.toSubmodule)
    (hW : BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω W.toSubmodule)

local notation "fast" => W.map (F.associatedGradedMap G φ hφ)
local notation "bg" => G.associatedGradedBasis c ν hG

include hv hW in

theorem exists_allocatedCandidateCommonFastGeometry
    {p : ℝ} (hp : 0 ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hγ : (Fintype.card γ : ℝ) ≤ p)
    (hvH : ∀ a i, rationalLogHeight ((F.associatedGradedBasis b ω hF).repr (v a) i) ≤ p)
    (hφH : ∀ i j, rationalLogHeight (c.repr (φ (b i)) j) ≤ p) :
    ∃ d : ℕ, d ≤ Fintype.card κ ∧
      ∃ (eQ : Basis (Fin d) ℚ (G.AssociatedGraded ⧸ (fast).toSubmodule))
        (lift : (G.AssociatedGraded ⧸ (fast).toSubmodule) →ₗ[ℚ] G.AssociatedGraded)
        (qS : ℕ),
        BasisGradedSubmodule bg ν (fast).toSubmodule ∧
        Function.RightInverse lift (fast).toSubmodule.mkQ ∧
        Function.RightInverse (lift.baseChange ℝ) ((fast).toSubmodule.mkQ.baseChange ℝ) ∧
        0 < qS ∧ (qS : ℝ) ≤ Real.exp (allocatedCandidateCommonFastGeometryLog p) ∧
        (∀ i j, |((bg).baseChange ℝ).repr
          (lift.baseChange ℝ ((eQ.baseChange ℝ) j)) i| ≤
            Real.exp (allocatedCandidateCommonFastGeometryLog p)) ∧
        (∀ j, (fun i => ((bg).baseChange ℝ).repr
          (lift.baseChange ℝ ((eQ.baseChange ℝ) j)) i) ∈ realDenominatorGrid qS) ∧
        (∀ j i, RationalHeightLE (((eQ.coord j).comp (fast).toSubmodule.mkQ) (bg i))
          (allocatedCandidateCommonFastCoordinateHeight p)) ∧
        1 ≤ allocatedCandidateCommonFastCoordinateHeight p ∧
        (allocatedCandidateCommonFastCoordinateHeight p : ℝ) ≤
          Real.exp (allocatedCandidateCommonFastGeometryLog p) := by
  classical
  obtain ⟨hspan, hfast, hheight⟩ :=
    F.gradedImage_bounded_spanning G φ hφ b ω hF c ν hG W v hv hW hp hι hvH hφH
  have hq0 := (allocatedCandidateCommonFastSectionInput_bounds hp).1
  have hpq := (allocatedCandidateCommonFastSectionInput_bounds hp).2
  obtain ⟨d, hd, eQ, lift, qS, hsection, hsectionR, hqS, hqSbound, hentry, hgrid, hθ⟩ :=
    exists_bounded_submodule_quotient_section_with_coordinates bg (fast).toSubmodule
      (F.gradedImageSpanningFamily G φ hφ v) hspan
      (one_le_ceil_exp ((p + 2) ^ 4))
      (fun i a => rationalHeightLE_ceil_exp (hheight a i))
      hq0 (hκ.trans hpq) (hγ.trans hpq)
      (ceil_exp_le_exp_add_one (by positivity : 0 ≤ (p + 2) ^ 4))
  refine ⟨d, hd, eQ, lift, qS, hfast, hsection, hsectionR, hqS, ?_, ?_, hgrid,
    hθ, allocatedCandidateCommonFastCoordinateHeight_bounds hp⟩
  · exact hqSbound.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (by norm_num)))
  · intro i j
    apply (hentry i j).trans
    apply Real.exp_le_exp.mpr
    apply (pow_le_pow_right₀ (by linarith :
      1 ≤ allocatedCandidateCommonFastSectionInput p + 2) (by omega : 45 ≤ (47 : ℕ))).trans
    exact le_add_of_nonneg_right (by norm_num)

end NilpotentLieFiltration
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.CandidateCommonFastBudgetMonotonicity
noncomputable section
namespace OAI

section

namespace Erdos3

theorem allocatedCandidateCommonFastSectionInput_mono {p q : ℝ}
    (hp : 0 ≤ p) (hpq : p ≤ q) :
    allocatedCandidateCommonFastSectionInput p ≤ allocatedCandidateCommonFastSectionInput q := by
  unfold allocatedCandidateCommonFastSectionInput
  exact add_le_add
    (pow_le_pow_left₀ (by positivity : 0 ≤ p + 2) (add_le_add hpq (le_refl 2)) 4) (le_refl 1)

theorem allocatedCandidateCommonFastGeometryLog_mono {p q : ℝ}
    (hp : 0 ≤ p) (hpq : p ≤ q) :
    allocatedCandidateCommonFastGeometryLog p ≤ allocatedCandidateCommonFastGeometryLog q := by
  have hinput := allocatedCandidateCommonFastSectionInput_mono hp hpq
  have hnonneg := (allocatedCandidateCommonFastSectionInput_bounds hp).1
  unfold allocatedCandidateCommonFastGeometryLog
  exact add_le_add
    (pow_le_pow_left₀ (by positivity : 0 ≤ allocatedCandidateCommonFastSectionInput p + 2)
      (add_le_add hinput (le_refl 2)) 47) (le_refl 1)

theorem NilpotentLieFiltration.pointwiseFastSectionInput_mono (s : ℕ) {p q : ℝ}
    (hp : 0 ≤ p) (hpq : p ≤ q) :
    NilpotentLieFiltration.pointwiseFastSectionInput s p ≤
      NilpotentLieFiltration.pointwiseFastSectionInput s q := by
  have hbase : p + ((s : ℝ) + 3) ≤ q + ((s : ℝ) + 3) := add_le_add hpq le_rfl
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ p + ((s : ℝ) + 3)) hbase (s + 3)
  have hsquare := pow_le_pow_left₀
    (by positivity : 0 ≤ (p + ((s : ℝ) + 3)) ^ (s + 3)) hpow 2
  exact add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left hpow (by norm_num)) hsquare) hpq

theorem allocatedCandidateCommonFastBudget_mono (s : ℕ) {p q : ℝ}
    (hp : 0 ≤ p) (hpq : p ≤ q) :
    allocatedCandidateCommonFastBudget s p ≤ allocatedCandidateCommonFastBudget s q := by
  exact add_le_add (allocatedCandidateCommonFastGeometryLog_mono hp hpq)
    (NilpotentLieFiltration.pointwiseFastSectionInput_mono s hp hpq)

theorem quotientInducedMarkHeightBudget_mono {p q : ℝ}
    (hp : 0 ≤ p) (hpq : p ≤ q) :
    quotientInducedMarkHeightBudget p ≤ quotientInducedMarkHeightBudget q := by
  have hseven := pow_le_pow_left₀ (by positivity : 0 ≤ p + 3) (add_le_add hpq (le_refl 3)) 7
  unfold quotientInducedMarkHeightBudget
  exact pow_le_pow_left₀ (by positivity : 0 ≤ p + (p + 3) ^ 7 + 3)
    (add_le_add (add_le_add hpq hseven) (le_refl 3)) 4

end Erdos3

end

end OAI
end

