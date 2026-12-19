import Conjectures.Erdos.ProgressionsPort.G0073

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Geometry.NativeCoordinateSplitFreezing
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

namespace VectorPolynomial

theorem eval_eq_of_support_agreement {σ R V : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] (p : VectorPolynomial σ R V) (x y : σ → R)
    (hxy : ∀ a, coefficients p a ≠ 0 → ∀ i, a i ≠ 0 → x i = y i) :
    eval x p = eval y p := by
  classical
  conv_lhs => rw [← sum_monomial_coefficients p]
  conv_rhs => rw [← sum_monomial_coefficients p]
  simp only [Finsupp.sum, map_sum, eval_monomial, Finsupp.prod]
  apply Finset.sum_congr rfl
  intro a ha
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [hxy a (Finsupp.mem_support_iff.mp ha) i (Finsupp.mem_support_iff.mp hi)]

end VectorPolynomial

namespace MultidegreeLieFiltration

open VectorPolynomial

theorem polynomialOrbitEval_eq_on_active_coordinates {σ L : Type*} [Fintype σ]
    [LieRing L] [LieAlgebra ℚ L] {s : ℕ} {bound : σ → ℕ}
    (F : MultidegreeLieFiltration σ L s bound) (g : F.PolynomialOrbit)
    (x y : σ → ℤ) (hxy : ∀ i, bound i ≠ 0 → x i = y i) :
    F.polynomialOrbitEval x g = F.polynomialOrbitEval y g := by
  apply NilpotentLieBCHGroup.ext
  apply VectorPolynomial.eval_eq_of_support_agreement (g.log F)
  intro a ha i hi
  have hle : (fun j => a j) ≤ bound := by
    by_contra hn
    have hc := g.adapted F a
    exact ha (by simpa only [F.terminal _ hn, Submodule.mem_bot] using hc)
  have hb : bound i ≠ 0 := by
    intro hz
    exact hi (Nat.eq_zero_of_le_zero (by simpa only [hz] using hle i))
  exact congrArg (fun z : ℤ => (z : ℚ)) (hxy i hb)

end MultidegreeLieFiltration

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {σ : Type*} [DecidableEq σ]

def coordinateSplitBound (s : ℕ) (i : σ) (b : Bool) (j : σ) : ℕ :=
  if b then (if j = i then s - 1 else s) else (if j = i then s else 0)

def coordinateSplitDownset (s : ℕ) (i : σ) (b : Bool) : Set (σ →₀ ℕ) :=
  {a | ∀ j, a j ≤ coordinateSplitBound s i b j}

theorem coordinateSplitBound_le (s : ℕ) (i : σ) (b : Bool) :
    coordinateSplitBound s i b ≤ fun _ => s := by
  intro j
  cases b <;> by_cases h : j = i <;> simp [coordinateSplitBound, h]

theorem coordinateSplitDownset_lower (s : ℕ) (i : σ) (b : Bool) :
    IsLowerSet (coordinateSplitDownset s i b) :=
  fun _ _ hab hb j => (hab j).trans (hb j)

theorem coordinateSplitDownset_covers [Fintype σ] (s : ℕ) (i : σ) (a : σ →₀ ℕ)
    (ha : (∑ j, a j) ≤ s) :
    a ∈ coordinateSplitDownset s i false ∪ coordinateSplitDownset s i true := by
  have hall (j : σ) : a j ≤ s :=
    (Finset.single_le_sum (fun k _ => Nat.zero_le (a k)) (Finset.mem_univ j)).trans ha
  by_cases hi : a i ≤ s - 1
  · right
    intro j
    by_cases hj : j = i
    · subst j
      simpa [coordinateSplitBound] using hi
    · simpa [coordinateSplitBound, hj] using hall j
  · left
    intro j
    by_cases hj : j = i
    · subst j
      simpa [coordinateSplitBound] using hall i
    · have htwo : a i + a j ≤ ∑ k, a k := by
        calc
          a i + a j = ∑ k ∈ ({i, j} : Finset σ), a k := by simp [Ne.symm hj]
          _ ≤ ∑ k, a k := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have hz : a j = 0 := by omega
      simp [coordinateSplitBound, hj, hz]

theorem coordinateSplitDownset_terminal [Fintype σ] [Nonempty σ]
    {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s : ℕ} (F : NilpotentLieFiltration L s) (i : σ) (a : σ →₀ ℕ)
    (ha : a ∉ coordinateSplitDownset s i false ∪ coordinateSplitDownset s i true) :
    (F.totalDegreeMultifiltration σ).layer (fun j => a j) = ⊥ := by
  apply F.layer_eq_bot_above_step
  exact Nat.lt_of_not_ge (fun h => ha (coordinateSplitDownset_covers s i a h))

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

structure NativeCoordinateSplit {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    (i : σ) (s d : ℕ) (p epsilon : ℝ) (f : (σ → ℤ) → ℂ) where
  count : ℕ
  count_pos : 0 < count
  count_bound : (count : ℝ) ≤ Real.exp p
  L : Bool → Type
  [lie : ∀ b, LieRing (L b)]
  [algebra : ∀ b, LieAlgebra ℚ (L b)]
  dim : Bool → ℕ
  [topology : ∀ b, TopologicalSpace (ℝ ⊗[ℚ] L b)]
  [topologicalAdd : ∀ b, IsTopologicalAddGroup (ℝ ⊗[ℚ] L b)]
  [continuousSMul : ∀ b, ContinuousSMul ℝ (ℝ ⊗[ℚ] L b)]
  [hausdorff : ∀ b, T2Space (ℝ ⊗[ℚ] L b)]
  model : ∀ b, RationalFilteredNilmanifold (L b) (∑ _ : σ, s) (dim b)
  multi : ∀ b, (model b).MultidegreeStructure (coordinateSplitBound s i b)
  complexity : ∀ b, (multi b).ComplexityLE p
  dimension_bound : ∀ b, dim b ≤ 2 ^ (Fintype.card σ * s) * d
  orbit : ∀ b, (multi b).filtration.realification.PolynomialOrbit
  test : ∀ b, Fin count → (model b).Niltest (fun _ : σ => 1)
  test_norm : ∀ b j, (test b j).normBound ≤ 1
  test_complexity : ∀ b j, (test b j).ComplexityLE p
  test_orbit : ∀ b j, (test b j).orbit = (multi b).orbitToOrdinary (orbit b)
  approximation : ∀ x, ‖f x - ∑ j, (test false j).eval x * (test true j).eval x‖ ≤ epsilon

end Erdos3

end

section

namespace Erdos3.NativeCoordinateSplit

open scoped TensorProduct BigOperators

attribute [local instance] NativeCoordinateSplit.lie NativeCoordinateSplit.algebra
  NativeCoordinateSplit.topology NativeCoordinateSplit.topologicalAdd
  NativeCoordinateSplit.continuousSMul NativeCoordinateSplit.hausdorff

theorem exists_fixed_correlating_term {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {i : σ} {G X : Type*} {s d : ℕ} {p epsilon rho : ℝ} {u : (σ → ℤ) → ℂ}
    (R : NativeCoordinateSplit i s d p epsilon u) (H : Finset G) (hH : H.Nonempty)
    (S : G → Finset X) (hS : ∀ h ∈ H, (S h).Nonempty)
    (sample : G → X → σ → ℤ) (f : G → X → ℂ)
    (hrho : 0 < rho) (hepsilon : epsilon ≤ rho / 2)
    (hf : ∀ h ∈ H, ∀ x ∈ S h, ‖f h x‖ ≤ 1)
    (hcorr : ∀ h ∈ H, rho ≤ ‖𝔼 x ∈ S h, f h x * star (u (sample h x))‖) :
    ∃ (j : Fin R.count) (Q : Finset G), Q ⊆ H ∧ Q.Nonempty ∧
      Real.exp (-p) * (H.card : ℝ) ≤ (Q.card : ℝ) ∧
      ∀ h ∈ Q, rho / (2 * Real.exp p) ≤
        ‖𝔼 x ∈ S h, f h x * star ((R.test false j).eval (sample h x) *
          (R.test true j).eval (sample h x))‖ := by
  classical
  let rel (h : G) (_ : Unit) (j : Fin R.count) : Prop :=
    rho / (2 * Real.exp p) ≤
      ‖𝔼 x ∈ S h, f h x * star ((R.test false j).eval (sample h x) *
        (R.test true j).eval (sample h x))‖
  have hcount : (Fintype.card (Fin R.count) : ℝ) ≤ Real.exp p := by
    simpa only [Fintype.card_fin] using R.count_bound
  have hchoice : ∀ h ∈ H, ∀ b, ∃ j, rel h b j := by
    intro h hh _
    apply exists_correlating_summand (J := Fin R.count) (hS h hh)
      (f h) (fun x => u (sample h x))
      (fun j x => (R.test false j).eval (sample h x) * (R.test true j).eval (sample h x))
      hrho (Real.exp_pos p) hcount (hf h hh) _ (hcorr h hh)
    intro x _
    rw [norm_sub_rev]
    exact (R.approximation (sample h x)).trans hepsilon
  obtain ⟨j, Q, hsub, hQ, hsize, hfixed⟩ :=
    exists_large_fixed_choices H hH rel hchoice hcount
  refine ⟨j (), Q, hsub, hQ, ?_, fun h hh => hfixed h hh ()⟩
  simpa only [Fintype.card_unit, Nat.cast_one, mul_one] using hsize

end Erdos3.NativeCoordinateSplit

end

section

namespace Erdos3.NativeCoordinateSplit

open scoped TensorProduct

attribute [local instance] NativeCoordinateSplit.lie NativeCoordinateSplit.algebra
  NativeCoordinateSplit.topology NativeCoordinateSplit.topologicalAdd
  NativeCoordinateSplit.continuousSMul NativeCoordinateSplit.hausdorff

variable {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] {i : σ} {s d : ℕ}
  {p epsilon : ℝ} {f : (σ → ℤ) → ℂ} (R : NativeCoordinateSplit i s d p epsilon f)

theorem first_eval_eq (j : Fin R.count) (x y : σ → ℤ) (hxy : x i = y i) :
    (R.test false j).eval x = (R.test false j).eval y := by
  unfold RationalFilteredNilmanifold.Niltest.eval
  rw [R.test_orbit false j, (R.multi false).orbitToOrdinary_eval,
    (R.multi false).orbitToOrdinary_eval]
  apply congrArg (R.test false j).observable
  apply congrArg QuotientGroup.mk
  apply (R.multi false).filtration.realification.polynomialOrbitEval_eq_on_active_coordinates
  intro k hk
  have hki : k = i := by
    by_contra hn
    exact hk (by simp [coordinateSplitBound, hn])
  subst k
  exact hxy

noncomputable def firstFactor (j : Fin R.count) (n : ℤ) : ℂ :=
  (R.test false j).eval (fun _ => n)

theorem first_eval_firstFactor (j : Fin R.count) (x : σ → ℤ) :
    (R.test false j).eval x = R.firstFactor j (x i) :=
  R.first_eval_eq j x (fun _ => x i) rfl

theorem firstFactor_norm (j : Fin R.count) (n : ℤ) : ‖R.firstFactor j n‖ ≤ 1 :=
  ((R.test false j).norm_eval_le _).trans
    (show ((R.test false j).normBound : ℝ) ≤ 1 from R.test_norm false j)

end Erdos3.NativeCoordinateSplit

end

section

namespace Erdos3.NativeCoordinateSplit

open Module RationalFilteredNilmanifold.MultidegreeStructure
open scoped TensorProduct BigOperators

attribute [local instance] NativeCoordinateSplit.lie NativeCoordinateSplit.algebra
  NativeCoordinateSplit.topology NativeCoordinateSplit.topologicalAdd
  NativeCoordinateSplit.continuousSMul NativeCoordinateSplit.hausdorff

theorem exists_second_expansion_budget (σ : Type) [Fintype σ] [DecidableEq σ] [Nonempty σ]
    (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {i : σ} {d : ℕ} {p epsilon : ℝ} {f : (σ → ℤ) → ℂ}
      (R : NativeCoordinateSplit i s d p epsilon f) (j : Fin R.count) (b : σ → ℤ),
      ∃ E : NativeIntegerExpansion (fun _ : Unit => 1) (s - 1) ((p + C) ^ C)
          (fun x => (R.test true j).eval (Function.update b i (x ()))), E.count = 1 := by
  obtain ⟨C, hC, hfreeze⟩ := exists_controlled_frozen_niltest (∑ _ : σ, s)
  refine ⟨C, hC, ?_⟩
  intro i d p epsilon f R j b
  classical
  let S : Finset σ := {i}
  have hp : 0 ≤ p := (Nat.cast_nonneg (R.dim true)).trans (R.complexity true).1.1
  have hlip : ((R.test true j).lipBound : ℝ) ≤ Real.exp p := by
    have hb := (R.test true j).observable_budget (R.test_complexity true j)
    have hn := (R.test true j).normBound.coe_nonneg
    linarith
  have hub : ∀ x, ‖(R.test true j).observable x‖ ≤ (1 : ℝ) := fun x =>
    ((R.test true j).norm_le x).trans
      (show ((R.test true j).normBound : ℝ) ≤ 1 from R.test_norm true j)
  obtain ⟨E, _, _, hE⟩ := hfreeze (R.model true) (R.multi true) S b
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
  have hval (x : Unit → ℤ) : U.eval x = (R.test true j).eval (Function.update b i (x ())) := by
    rw [RationalFilteredNilmanifold.Niltest.eval_affinePullback, hTeval]
    unfold RationalFilteredNilmanifold.Niltest.eval
    rw [R.test_orbit true j, (R.multi true).orbitToOrdinary_eval]
    congr 2
    apply congrArg (fun z => (R.multi true).filtration.realification.polynomialOrbitEval z
      (R.orbit true))
    funext k
    by_cases hk : k = i
    · subst k
      simp [S, freezeCoordinates, integerAffineMap]
    · simp [S, freezeCoordinates, hk]
  have hdegree : multidegreeWeight (retainedCoordinateWeight S) (coordinateSplitBound s i true) =
      s - 1 := by
    rw [retainedCoordinate_degree]
    simp [S, coordinateSplitBound]
  have hresult : ∃ Q : NativeIntegerExpansion (fun _ : Unit => 1)
      (multidegreeWeight (retainedCoordinateWeight S) (coordinateSplitBound s i true))
      ((p + C) ^ C) (fun x => (R.test true j).eval (Function.update b i (x ()))), Q.count = 1 :=
    ⟨NativeIntegerExpansion.ofTest U hU (fun x => (hval x).symm), rfl⟩
  exact hdegree ▸ hresult

end Erdos3.NativeCoordinateSplit

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.UnitVerticalMeanRowCorrelation
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem expect_fin_two {G M : Type*} [Fintype G] [AddCommMonoid M] [Module ℚ≥0 M]
    (F : (Fin 2 → G) → M) : (𝔼 x, F x) = 𝔼 h : G, 𝔼 n : G, F ![h, n] := by
  rw [expect_fin_cons]
  apply Finset.expect_congr rfl
  intro h _
  rw [expect_fin_cons]
  apply Finset.expect_congr rfl
  intro n _
  have hc (y : Fin 0 → G) : F (Fin.cons h (Fin.cons n y)) = F ![h, n] := by
    congr 1
    funext k
    fin_cases k <;> rfl
  simp only [hc, Fintype.expect_const]

theorem norm_correlation_partition_bound {X I : Type*} [Fintype X] [Fintype I]
    (f u : X → ℂ) (v : I → X → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖𝔼 x, f x * star (u x)‖ ≤
      (∑ i, ‖𝔼 x, f x * star (v i x)‖) + 𝔼 x, ‖u x - ∑ i, v i x‖ := by
  have he := norm_correlation_sub_le_mean f u (fun x => ∑ i, v i x) hf
  have ht := norm_le_norm_add_norm_sub
    (𝔼 x, f x * star (∑ i, v i x)) (𝔼 x, f x * star (u x))
  have hm : (𝔼 x, f x * star (∑ i, v i x)) = ∑ i, 𝔼 x, f x * star (v i x) := by
    simp only [star_sum, Finset.mul_sum, Finset.expect_sum_comm]
  rw [norm_sub_rev] at ht
  have hsum := norm_sum_le (s := Finset.univ) (f := fun i => 𝔼 x, f x * star (v i x))
  rw [hm] at ht he
  linarith

theorem exists_dense_row_partition_correlation {H X I : Type*}
    [Fintype H] [Nonempty H] [DecidableEq H] [Fintype X] [Nonempty X] [Fintype I]
    (S : Finset H) (f u : H → X → ℂ) (v : I → H → X → ℂ)
    {η M : ℝ} (hη : 0 < η) (hM : 0 < M) (hcard : (Fintype.card I : ℝ) ≤ M)
    (hf : ∀ h x, ‖f h x‖ ≤ 1) (hv : ∀ i h x, ‖v i h x‖ ≤ 1)
    (hmass : η ≤ 𝔼 h, if h ∈ S then ‖𝔼 x, f h x * star (u h x)‖ else 0)
    (herr : (𝔼 h, 𝔼 x, ‖u h x - ∑ i, v i h x‖) ≤ η / 2) :
    ∃ i : I, ∃ T : Finset H, T ⊆ S ∧ T.Nonempty ∧
      η / (4 * M) * Fintype.card H ≤ (T.card : ℝ) ∧
      ∀ h ∈ T, η / (4 * M) ≤ ‖𝔼 x, f h x * star (v i h x)‖ := by
  classical
  let value := fun (i : I) (h : H) => if h ∈ S then ‖𝔼 x, f h x * star (v i h x)‖ else 0
  have hnonneg (i : I) (h : H) : 0 ≤ value i h := by dsimp [value]; split_ifs <;> positivity
  have hpoint (h : H) : (if h ∈ S then ‖𝔼 x, f h x * star (u h x)‖ else 0) ≤
      (∑ i, value i h) + 𝔼 x, ‖u h x - ∑ i, v i h x‖ := by
    by_cases hh : h ∈ S
    · simpa only [value, hh, ite_true] using
        norm_correlation_partition_bound (f h) (u h) (fun i => v i h) (hf h)
    · simp only [value, hh, ite_false, Finset.sum_const_zero, zero_add]
      positivity
  have havg : η / 2 ≤ ∑ i, 𝔼 h, value i h := by
    have h := hmass.trans (Finset.expect_le_expect (fun h _ => hpoint h))
    rw [Finset.expect_add_distrib, Finset.expect_sum_comm] at h
    linarith
  have hI : (Finset.univ : Finset I).Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty] at havg
    linarith
  obtain ⟨i, _hi, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => 𝔼 h, value i h) hI
  have hmax0 : 0 ≤ 𝔼 h, value i h := Finset.expect_nonneg (fun h _ => hnonneg i h)
  have hlarge : η / (2 * M) ≤ 𝔼 h, value i h := by
    have hsum : (∑ j, 𝔼 h, value j h) ≤ M * (𝔼 h, value i h) := by
      calc
        _ ≤ ∑ _j : I, 𝔼 h, value i h :=
          Finset.sum_le_sum (fun j _ => hmax j (Finset.mem_univ j))
        _ = (Fintype.card I : ℝ) * (𝔼 h, value i h) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hcard hmax0
    have h := (div_le_iff₀ hM).mpr (by simpa only [mul_comm] using havg.trans hsum)
    simpa only [div_div] using h
  have hunit (h : H) : value i h ≤ 1 := by
    dsimp [value]
    split_ifs
    · calc
        _ ≤ 𝔼 x, ‖f h x * star (v i h x)‖ := RCLike.norm_expect_le (K := ℂ)
        _ ≤ 𝔼 _x : X, (1 : ℝ) := by
          apply Finset.expect_le_expect
          intro x _
          rw [norm_mul, norm_star]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hf h x)).trans (hv i h x)
        _ = 1 := Fintype.expect_const _
    · norm_num
  obtain ⟨T, hTsize, hT⟩ := exists_dense_level_set (value i) (by positivity) hunit hlarge
  have hthreshold : η / (2 * M) / 2 = η / (4 * M) := by ring
  rw [hthreshold] at hTsize hT
  have hsub : T ⊆ S := by
    intro h hh
    by_contra hn
    have h := hT h hh
    simp only [value, hn, ite_false] at h
    have : 0 < η / (4 * M) := by positivity
    linarith
  have hTne : T.Nonempty := by
    apply Finset.card_pos.mp
    exact_mod_cast lt_of_lt_of_le (by positivity : 0 < η / (4 * M) * (Fintype.card H : ℝ)) hTsize
  exact ⟨i, T, hsub, hTne, hTsize, fun h hh => by
    simpa only [value, hsub hh, ite_true] using hT h hh⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def cyclicDivision (d : ℕ) {N : ℕ} (x : ZMod N) : ZMod N := (x.val / d : ℕ)

theorem cyclicDivision_val (d : ℕ) {N : ℕ} [NeZero N] (x : ZMod N) :
    (cyclicDivision d x).val = x.val / d :=
  ZMod.val_natCast_of_lt ((Nat.div_le_self _ _).trans_lt x.val_lt)

theorem cyclicDivision_with_residue_injective (d : ℕ) [NeZero d] {N : ℕ} [NeZero N] :
    Function.Injective (fun x : ZMod N => (cyclicDivision d x, (x.val : ZMod d))) := by
  intro x y h
  have hq := congrArg (fun z : ZMod N × ZMod d => z.1.val) h
  have hr := congrArg (fun z : ZMod N × ZMod d => z.2.val) h
  simp only [cyclicDivision_val] at hq
  simp only [ZMod.val_natCast] at hr
  apply ZMod.val_injective
  have hx := Nat.mod_add_div x.val d
  have hy := Nat.mod_add_div y.val d
  rw [hq, hr] at hx
  exact hx.symm.trans hy

theorem expect_cyclicDivision_le (d : ℕ) [NeZero d] {N : ℕ} [NeZero N] (f : ZMod N → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    (𝔼 x : ZMod N, f (cyclicDivision d x)) ≤ d * (𝔼 x : ZMod N, f x) := by
  classical
  have hs : (∑ x : ZMod N, f (cyclicDivision d x)) ≤ ∑ z : ZMod N × ZMod d, f z.1 := by
    apply Finset.sum_le_sum_of_injOn (fun x : ZMod N => (cyclicDivision d x, (x.val : ZMod d)))
      (cyclicDivision_with_residue_injective d).injOn
    · exact Finset.subset_univ _
    · intro x _
      exact le_rfl
    · intro a _ _
      exact hf a.1
  have ht : (∑ z : ZMod N × ZMod d, f z.1) = d * ∑ x : ZMod N, f x := by
    simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, ← Finset.mul_sum]
  rw [ht] at hs
  simp only [Fintype.expect_eq_sum_div_card, ZMod.card]
  calc
    _ ≤ (d * ∑ x : ZMod N, f x) / N := div_le_div_of_nonneg_right hs (Nat.cast_nonneg _)
    _ = _ := by ring

theorem expect_pair_cyclicDivision_le (d : ℕ) [NeZero d] {N : ℕ} [NeZero N]
    (f : (Fin 2 → ZMod N) → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (𝔼 x : Fin 2 → ZMod N, f (fun i => cyclicDivision d (x i))) ≤
      (d : ℝ) ^ 2 * (𝔼 x : Fin 2 → ZMod N, f x) := by
  rw [expect_fin_two, expect_fin_two]
  have heq (h n : ZMod N) : (fun i => cyclicDivision d (![h, n] i)) =
      ![cyclicDivision d h, cyclicDivision d n] := by
    funext i
    fin_cases i <;> rfl
  simp only [heq]
  calc
    _ ≤ 𝔼 h : ZMod N, d * (𝔼 n : ZMod N, f ![cyclicDivision d h, n]) := by
      apply Finset.expect_le_expect
      intro h _
      exact expect_cyclicDivision_le d (fun n => f ![cyclicDivision d h, n]) (fun n => hf _)
    _ = d * (𝔼 h : ZMod N, 𝔼 n : ZMod N, f ![cyclicDivision d h, n]) := by
      rw [← Finset.mul_expect]
    _ ≤ d * (d * (𝔼 h : ZMod N, 𝔼 n : ZMod N, f ![h, n])) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
      exact expect_cyclicDivision_le d (fun h => 𝔼 n : ZMod N, f ![h, n])
        (fun h => Finset.expect_nonneg (fun n _ => hf _))
    _ = _ := by ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def cyclicHalf {N : ℕ} (x : ZMod N) : ZMod N := (x.val / 2 : ℕ)

theorem cyclicHalf_val {N : ℕ} [NeZero N] (x : ZMod N) :
    (cyclicHalf x).val = x.val / 2 := by
  exact ZMod.val_natCast_of_lt ((Nat.div_le_self _ _).trans_lt x.val_lt)

theorem cyclicHalf_with_parity_injective {N : ℕ} [NeZero N] :
    Function.Injective (fun x : ZMod N => (cyclicHalf x, (x.val : ZMod 2))) := by
  intro x y h
  have hq := congrArg (fun z : ZMod N × ZMod 2 => z.1.val) h
  have hr := congrArg (fun z : ZMod N × ZMod 2 => z.2.val) h
  simp only [cyclicHalf_val] at hq
  simp only [ZMod.val_natCast] at hr
  apply ZMod.val_injective
  omega

theorem expect_cyclicHalf_le {N : ℕ} [NeZero N] (f : ZMod N → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    (𝔼 x : ZMod N, f (cyclicHalf x)) ≤ 2 * (𝔼 x : ZMod N, f x) := by
  classical
  have hs : (∑ x : ZMod N, f (cyclicHalf x)) ≤ ∑ z : ZMod N × ZMod 2, f z.1 := by
    apply Finset.sum_le_sum_of_injOn (fun x : ZMod N => (cyclicHalf x, (x.val : ZMod 2)))
      cyclicHalf_with_parity_injective.injOn
    · exact Finset.subset_univ _
    · intro x _
      exact le_rfl
    · intro a _ _
      exact hf a.1
  have ht : (∑ z : ZMod N × ZMod 2, f z.1) = 2 * ∑ x : ZMod N, f x := by
    simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum]
  rw [ht] at hs
  simp only [Fintype.expect_eq_sum_div_card, ZMod.card]
  calc
    _ ≤ (2 * ∑ x : ZMod N, f x) / N := div_le_div_of_nonneg_right hs (Nat.cast_nonneg _)
    _ = _ := by ring

theorem expect_pair_cyclicHalf_le {N : ℕ} [NeZero N] (f : (Fin 2 → ZMod N) → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    (𝔼 x : Fin 2 → ZMod N, f (fun i => cyclicHalf (x i))) ≤
      4 * (𝔼 x : Fin 2 → ZMod N, f x) := by
  rw [expect_fin_two, expect_fin_two]
  have heq (h n : ZMod N) : (fun i => cyclicHalf (![h, n] i)) = ![cyclicHalf h, cyclicHalf n] := by
    funext i
    fin_cases i <;> rfl
  simp only [heq]
  calc
    _ ≤ 𝔼 h : ZMod N, 2 * (𝔼 n : ZMod N, f ![cyclicHalf h, n]) := by
      apply Finset.expect_le_expect
      intro h _
      exact expect_cyclicHalf_le (fun n => f ![cyclicHalf h, n]) (fun n => hf _)
    _ = 2 * (𝔼 h : ZMod N, 𝔼 n : ZMod N, f ![cyclicHalf h, n]) := by
      rw [← Finset.mul_expect]
    _ ≤ 2 * (2 * (𝔼 h : ZMod N, 𝔼 n : ZMod N, f ![h, n])) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact expect_cyclicHalf_le (fun h => 𝔼 n : ZMod N, f ![h, n])
        (fun h => Finset.expect_nonneg (fun n _ => hf _))
    _ = _ := by ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def cyclicThird {N : ℕ} (x : ZMod N) : ZMod N := (x.val / 3 : ℕ)

theorem cyclicThird_val {N : ℕ} [NeZero N] (x : ZMod N) :
    (cyclicThird x).val = x.val / 3 := by
  exact ZMod.val_natCast_of_lt ((Nat.div_le_self _ _).trans_lt x.val_lt)

theorem cyclicThird_with_residue_injective {N : ℕ} [NeZero N] :
    Function.Injective (fun x : ZMod N => (cyclicThird x, (x.val : ZMod 3))) := by
  intro x y h
  have hq := congrArg (fun z : ZMod N × ZMod 3 => z.1.val) h
  have hr := congrArg (fun z : ZMod N × ZMod 3 => z.2.val) h
  simp only [cyclicThird_val] at hq
  simp only [ZMod.val_natCast] at hr
  apply ZMod.val_injective
  omega

theorem expect_cyclicThird_le {N : ℕ} [NeZero N] (f : ZMod N → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    (𝔼 x : ZMod N, f (cyclicThird x)) ≤ 3 * (𝔼 x : ZMod N, f x) := by
  classical
  have hs : (∑ x : ZMod N, f (cyclicThird x)) ≤ ∑ z : ZMod N × ZMod 3, f z.1 := by
    apply Finset.sum_le_sum_of_injOn (fun x : ZMod N => (cyclicThird x, (x.val : ZMod 3)))
      cyclicThird_with_residue_injective.injOn
    · exact Finset.subset_univ _
    · intro x _
      exact le_rfl
    · intro a _ _
      exact hf a.1
  have ht : (∑ z : ZMod N × ZMod 3, f z.1) = 3 * ∑ x : ZMod N, f x := by
    simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum]
  rw [ht] at hs
  simp only [Fintype.expect_eq_sum_div_card, ZMod.card]
  calc
    _ ≤ (3 * ∑ x : ZMod N, f x) / N := div_le_div_of_nonneg_right hs (Nat.cast_nonneg _)
    _ = _ := by ring

theorem expect_pair_cyclicThird_le {N : ℕ} [NeZero N] (f : (Fin 2 → ZMod N) → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    (𝔼 x : Fin 2 → ZMod N, f (fun i => cyclicThird (x i))) ≤
      9 * (𝔼 x : Fin 2 → ZMod N, f x) := by
  rw [expect_fin_two, expect_fin_two]
  have heq (h n : ZMod N) : (fun i => cyclicThird (![h, n] i)) = ![cyclicThird h, cyclicThird n] := by
    funext i
    fin_cases i <;> rfl
  simp only [heq]
  calc
    _ ≤ 𝔼 h : ZMod N, 3 * (𝔼 n : ZMod N, f ![cyclicThird h, n]) := by
      apply Finset.expect_le_expect
      intro h _
      exact expect_cyclicThird_le (fun n => f ![cyclicThird h, n]) (fun n => hf _)
    _ = 3 * (𝔼 h : ZMod N, 𝔼 n : ZMod N, f ![cyclicThird h, n]) := by
      rw [← Finset.mul_expect]
    _ ≤ 3 * (3 * (𝔼 h : ZMod N, 𝔼 n : ZMod N, f ![h, n])) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact expect_cyclicThird_le (fun h => 𝔼 n : ZMod N, f ![h, n])
        (fun h => Finset.expect_nonneg (fun n _ => hf _))
    _ = _ := by ring

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open CircleFourier
open scoped TensorProduct BigOperators

theorem exists_unit_bounded_vertical_mean_row :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ H X L : Type*}
      [Fintype H] [Nonempty H] [Fintype X] [Nonempty X]
      [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {s d : ℕ} (D : RationalFilteredNilmanifold L s d) {w : σ → ℕ}
      (T : D.Niltest w) {p : ℝ}, 0 ≤ p → T.ComplexityLE p →
      ∀ (sample : H → X → σ → ℤ) (f : H → X → ℂ), (∀ h x, ‖f h x‖ ≤ 1) →
      Real.exp (-p) ≤ (𝔼 h, ‖𝔼 x, f h x * star (T.eval (sample h x))‖) →
      ∃ (η : L →ₗ[ℚ] ℚ) (U : D.Niltest w),
        U.ComplexityLE ((p + C) ^ C) ∧ U.normBound ≤ 1 ∧ U.orbit = T.orbit ∧
        (∀ i, rationalLogHeight (η (D.basis i)) ≤ (p + C) ^ C) ∧
        (∀ z, z ∈ D.filtration.realification.subgroup s → ∀ x,
          U.observable (z • x) =
            character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * U.observable x) ∧
        (∀ z : D.RealGroup, z ∈ D.filtration.realification.subgroup s → z ∈ D.realLattice →
          ∃ n : ℤ, realifyFunctional η z.coord = n) ∧
        Real.exp (-((p + C) ^ C)) ≤
          (𝔼 h, ‖𝔼 x, f h x * star (U.eval (sample h x))‖) := by
  obtain ⟨A, _, hvertical⟩ := exists_verticalDecompositionBudget_bound
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (X + (2 * X + 2 + Polynomial.C A) ^ A + (2 * X + 2) + 2)
  refine ⟨C, hC, ?_⟩
  intro σ H Y L _ _ _ _ _ _ _ _ _ _ s d D w T p hp hT sample f hf hcorr
  let r := 2 * p + 2
  let δ := Real.exp (-(p + 2))
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hpr : p ≤ r := by dsimp [r]; linarith
  have hδ : 0 < δ := Real.exp_pos _
  have hδr : δ⁻¹ ≤ Real.exp r := by
    dsimp [δ]
    rw [← Real.exp_neg, neg_neg]
    exact Real.exp_le_exp.mpr (by dsimp [r]; linarith)
  obtain ⟨J, inst, η, U, hcard, hheight, hU, hchar, hint, _, _, herr⟩ :=
    T.exists_controlled_vertical_decomposition hr (hT.mono hpr) δ hδ hδr
  let := inst
  have hrow (h : H) : ‖𝔼 x, f h x * star (T.eval (sample h x))‖ ≤
      (∑ j : J, ‖𝔼 x, f h x * star ((U j).eval (sample h x))‖) + δ := by
    apply (norm_correlation_partition_bound (f h)
      (fun x => T.eval (sample h x)) (fun j x => (U j).eval (sample h x)) (hf h)).trans
    apply add_le_add le_rfl
    apply Finset.expect_le Finset.univ_nonempty
    intro x _
    simpa only [norm_sub_rev] using herr (sample h x)
  have hm := Finset.expect_le_expect (s := Finset.univ) (fun h _ => hrow h)
  simp only [Finset.expect_add_distrib, Finset.expect_sum_comm, Fintype.expect_const] at hm
  have htwo : 2 * δ ≤ Real.exp (-p) := by
    calc
      _ ≤ Real.exp 2 * δ := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (2 : ℝ)]) hδ.le
      _ = _ := by dsimp [δ]; rw [← Real.exp_add]; congr 1; ring
  have hs : δ ≤ ∑ j : J, (𝔼 h, ‖𝔼 x, f h x * star ((U j).eval (sample h x))‖) := by
    linarith
  obtain ⟨j, hj⟩ := exists_large_nonnegative_weighted_term (fun _ : J => (1 : ℝ))
    (fun j => 𝔼 h, ‖𝔼 x, f h x * star ((U j).eval (sample h x))‖)
    (fun _ => by norm_num) (fun _ => Finset.expect_nonneg (fun _ _ => norm_nonneg _))
    hδ (Real.exp_pos _) (by simpa using hcard) (by simpa only [one_mul] using hs)
  have hne : ∃ x, (U j).observable x ≠ 0 := by
    by_contra! hzero
    have heval : ∀ x, (U j).eval x = 0 := fun x => hzero _
    simp only [heval, star_zero, mul_zero, Finset.expect_const_zero, norm_zero] at hj
    exact (not_le_of_gt (div_pos hδ (Real.exp_pos _))) hj
  let q := p + verticalDecompositionBudget r + r + 2
  have hq : q ≤ (p + C) ^ C := by
    have hb : p + (r + A) ^ A + r + 2 ≤ (p + C) ^ C := by
      simpa [X, r, Polynomial.eval₂_pow] using hbudget p hp
    dsimp [q]
    linarith [hvertical r hr]
  have hrq : r ≤ (p + C) ^ C := by
    have hv := verticalDecompositionBudget_nonneg hr
    dsimp [q] at hq
    linarith
  have hvq : verticalDecompositionBudget r ≤ (p + C) ^ C := by
    dsimp [q] at hq
    linarith
  have hnormcorr : Real.exp (-q) ≤
      (𝔼 h, ‖𝔼 x, f h x * star (((U j).expNormalize r).eval (sample h x))‖) := by
    simp only [expNormalize_eval]
    rw [mean_row_correlation_scale f (fun h x => (U j).eval (sample h x)) (Real.exp_nonneg _)]
    have heq : Real.exp (-r) * (δ / Real.exp (verticalDecompositionBudget r)) =
        Real.exp (-q) := by
      dsimp [δ, q]
      rw [← Real.exp_sub, ← Real.exp_add]
      congr 1
      ring
    rw [← heq]
    exact mul_le_mul_of_nonneg_left hj (Real.exp_nonneg _)
  refine ⟨η j, (U j).expNormalize r,
    ((U j).expNormalize_complexity (hU j).1).mono hrq,
    (U j).expNormalize_norm (hU j).1, (hU j).2,
    fun i => (hheight j i).trans hvq, ?_, hint j hne,
    (Real.exp_le_exp.mpr (neg_le_neg hq)).trans hnormcorr⟩
  intro z hz x
  change (Real.exp (-r) : ℂ) * (U j).observable (z • x) =
    _ * ((Real.exp (-r) : ℂ) * (U j).observable x)
  rw [hchar j z hz]
  ring

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3.RationalFilteredNilmanifold.UnitVerticalObservable

open scoped TensorProduct NNReal

variable {σ L I : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype I] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {S : Subgroup D.RealGroup} {p : ℝ} {w : σ → ℕ}

noncomputable def test (V : D.UnitVerticalObservable S I p)
    (g : D.filtration.realification.PolynomialOrbit w) (i : I) : D.Niltest w where
  orbit := g
  observable := V.observable i
  normBound := 1
  lipBound := V.lipBound
  norm_le := V.norm i
  lipschitz := V.lipschitz i

theorem test_eval (V : D.UnitVerticalObservable S I p)
    (g : D.filtration.realification.PolynomialOrbit w) (i : I) (x : σ → ℤ) :
    (V.test g i).eval x = V.observable i
      (QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval w x g)) := rfl

theorem test_complexity (V : D.UnitVerticalObservable S I p)
    (g : D.filtration.realification.PolynomialOrbit w) (hp : 0 ≤ p)
    (hD : D.GeometryComplexityLE p) (i : I) : (V.test g i).ComplexityLE (p + 4) := by
  refine ⟨hD.mono D (by linarith), ?_⟩
  have ht := niltest_log_bound_of_exp (1 : ℝ≥0) V.lipBound (a := 0) (b := p)
    (by norm_num) hp (by simp) V.lip_bound
  simpa only [test, zero_add] using ht

end Erdos3.RationalFilteredNilmanifold.UnitVerticalObservable

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct BigOperators

theorem exists_unit_vertical_mean_row_model (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ H X L : Type*}
      [Fintype H] [Nonempty H] [Fintype X] [Nonempty X]
      [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d) {w : σ → ℕ}
      (T : D.Niltest w) {p : ℝ}, 0 ≤ p → T.ComplexityLE p →
      ∀ (sample : H → X → σ → ℤ) (f : H → X → ℂ), (∀ h x, ‖f h x‖ ≤ 1) →
      Real.exp (-p) ≤ (𝔼 h, ‖𝔼 x, f h x * star (T.eval (sample h x))‖) →
      ∃ n : ℕ, 0 < n ∧ (n + 1 : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
      ∃ V : D.UnitVerticalObservable (D.filtration.realification.subgroup s)
          (Fin (n + 1)) ((p + C) ^ C),
        D.GeometryComplexityLE ((p + C) ^ C) ∧
        Real.exp (-((p + C) ^ C)) ≤
          (𝔼 h, ‖𝔼 x, f h x * star ((V.test T.orbit 0).eval (sample h x))‖) := by
  obtain ⟨A, _, hmode⟩ := Niltest.exists_unit_bounded_vertical_mean_row
  obtain ⟨B, _, hcomplete⟩ := exists_native_unit_vertical_completion s
  let X : Polynomial ℕ := Polynomial.X
  let Q := (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (Q + (Q + Polynomial.C B) ^ B + 1)
  refine ⟨C, hC, ?_⟩
  intro σ H Y L _ _ _ _ _ _ _ _ _ _ d D w T p hp hT sample f hf hcorr
  let q := (p + A) ^ A
  let r := (q + B) ^ B
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have htotal : q + r + 1 ≤ (p + C) ^ C := by
    simpa [X, Q, q, r, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by linarith
  have hrC : r ≤ (p + C) ^ C := by linarith
  obtain ⟨η, U, hU, hUnorm, horbit, hheight, hchar, hint, hcorrU⟩ :=
    hmode D T hp hT sample f hf hcorr
  obtain ⟨h, x, hx⟩ := exists_large_value_of_mean_row_correlation f
    (fun h x => U.eval (sample h x)) hf hcorrU
  let y : D.Space := QuotientGroup.mk
    (D.filtration.realification.polynomialOrbitEval w (sample h x) U.orbit)
  obtain ⟨n, hn, hncard, K, hK, v, hv0, hvunit, hvnorm, hvLip, hvchar⟩ :=
    hcomplete D U hq hU hUnorm η hchar y hx
  let V : D.UnitVerticalObservable (D.filtration.realification.subgroup s)
      (Fin (n + 1)) ((p + C) ^ C) :=
    { observable := v
      unit := hvunit
      norm := hvnorm
      lipBound := K
      lip_bound := hK.trans (Real.exp_le_exp.mpr hrC)
      lipschitz := hvLip
      frequency := η
      height := fun i => (hheight i).trans hqC
      vertical := hvchar
      integral := hint }
  have hscalar (z : σ → ℤ) : (V.test T.orbit 0).eval z = U.eval z / 2 := by
    rw [UnitVerticalObservable.test_eval]
    change v 0 _ = U.eval z / 2
    rw [hv0]
    unfold Niltest.eval
    rw [horbit]
  have hmean : (𝔼 h, ‖𝔼 x, f h x * star ((V.test T.orbit 0).eval (sample h x))‖) =
      (𝔼 h, ‖𝔼 x, f h x * star (U.eval (sample h x))‖) / 2 := by
    simp only [hscalar, star_div₀, star_ofNat, ← mul_div_assoc, ← Finset.expect_div,
      norm_div]
    norm_num
  refine ⟨n, hn, hncard.trans (Real.exp_le_exp.mpr hrC), V,
    hU.1.mono D hqC, ?_⟩
  rw [hmean]
  have hhalf : Real.exp (-(q + 1)) ≤ Real.exp (-q) / 2 := by
    simpa only [neg_add, sub_eq_add_neg] using exp_sub_one_le_half_exp (-q)
  exact (Real.exp_le_exp.mpr (by linarith)).trans
    (hhalf.trans (div_le_div_of_nonneg_right hcorrU (by norm_num)))

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.ReindexQuotientBasis
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {ι κ : Type*}

def reindexWeightSurvivors (s : ℕ) (ω : ι → ℕ) (e : ι ≃ κ) :
    QuotientTopBasisIndex s ω ≃ QuotientTopBasisIndex s (fun k => ω (e.symm k)) where
  toFun i := ⟨e i.val, by simpa only [Equiv.symm_apply_apply] using i.property⟩
  invFun i := ⟨e.symm i.val, i.property⟩
  left_inv i := by apply Subtype.ext; exact e.symm_apply_apply i.val
  right_inv i := by apply Subtype.ext; exact e.apply_symm_apply i.val

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem quotientTopBasis_reindex (e : ι ≃ κ)
    (hF' : ∀ j, F.layer j = Submodule.span ℚ ((b.reindex e) '' {k | j ≤ ω (e.symm k)})) :
    F.quotientTopBasis (b.reindex e) (fun k => ω (e.symm k)) hF' =
      (F.quotientTopBasis b ω hF).reindex (reindexWeightSurvivors s ω e) := by
  apply DFunLike.ext
  intro i
  simp only [F.quotientTopBasis_apply, Basis.reindex_apply]
  rfl

variable [Fintype ι]

noncomputable def reducedSquareFinIndexEquiv (s : ℕ) (ω : ι → ℕ) :
    ReducedSquareBasisIndex s ω ≃
      Fin (Fintype.card {i // ¬ s + 1 ≤ squareFinWeight ω i}) :=
  (reindexWeightSurvivors s (squareBasisWeight ω) (Fintype.equivFin _)).trans (Fintype.equivFin _)

theorem reducedSquareFinIndexEquiv_weight
    (i : Fin (Fintype.card {i // ¬ s + 1 ≤ squareFinWeight ω i})) :
    quotientFinWeight (squareFinWeight ω) {i | s + 1 ≤ squareFinWeight ω i} i =
      squareBasisWeight ω ((reducedSquareFinIndexEquiv s ω).symm i).val := rfl

theorem squareTopQuotientModel_basis_reindex (Γ : Subgroup F.squareFiltration.Group)
    (N : ℕ) (hN : 0 < N)
    (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates (F.squareFinBasis b ω (hF 2)) Γ)
    (hout : bchSubgroupCoordinates (F.squareFinBasis b ω (hF 2)) Γ ⊆ denominatorGrid N) :
    (F.squareFiltration.topQuotientModel (F.squareFinBasis b ω (hF 2)) (squareFinWeight ω)
      (F.squareFinBasis_layers b ω hF) Γ N hN hin hout).basis =
        (F.reducedSquareBasis b ω hF).reindex (reducedSquareFinIndexEquiv s ω) := by
  change (F.squareFiltration.quotientTopBasis (F.squareFinBasis b ω (hF 2)) (squareFinWeight ω)
    (F.squareFinBasis_layers b ω hF)).reindex (Fintype.equivFin _) = _
  have hb := F.squareFiltration.quotientTopBasis_reindex
    (F.adaptedSquareBasis b ω (hF 2)) (squareBasisWeight ω) (F.adaptedSquareBasis_layers b ω hF)
    (Fintype.equivFin _) (F.squareFinBasis_layers b ω hF)
  calc
    _ = ((F.reducedSquareBasis b ω hF).reindex
        (reindexWeightSurvivors s (squareBasisWeight ω) (Fintype.equivFin _))).reindex
          (Fintype.equivFin _) := congrArg (fun c => c.reindex (Fintype.equivFin _)) hb
    _ = _ := by
      apply DFunLike.ext
      intro i
      simp only [Basis.reindex_apply]
      exact (Basis.reindex_apply (F.reducedSquareBasis b ω hF)
        (reducedSquareFinIndexEquiv s ω) i).symm

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeCorrelatedFactorFamily
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (w : σ → ℕ)

theorem polynomialOrbit_coefficient_grid_value (q : ℕ)
    (g : F.realification.PolynomialOrbit w) (hg : CoefficientGrid (b.baseChange ℝ) q g.log)
    (x : σ → ℤ) :
    (b.baseChange ℝ).equivFun (F.realification.polynomialOrbitEval w x g).coord ∈ realDenominatorGrid q := by
  have h := F.polynomialRationalGrid_value b w q (F.realification.polynomialOrbitCoordinates w g)
    ((F.polynomialRationalGrid_iff_formal b w q _).mpr hg) x
  simpa only [F.polynomialOrbitCoordinates_realValue] using h

omit [Fintype ι] in
theorem polynomialOrbit_coefficient_bound_value
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (hw : ∀ i, 0 < w i) (T : σ → ℝ) (hT : ∀ i, 0 < T i) {M : ℝ} (hM : 0 ≤ M)
    (g : F.realification.PolynomialOrbit w) (hg : CoefficientBound (b.baseChange ℝ) T M g.log)
    (x : σ → ℤ) (hx : ∀ i, |(x i : ℝ)| ≤ T i) (i : ι) :
    |(b.baseChange ℝ).repr (F.realification.polynomialOrbitEval w x g).coord i| ≤
      ((s : ℝ) + 1) * ((Fintype.card σ : ℝ) + 1) ^ s * M := by
  have h := F.polynomialSlowBound_value b w hw T hT hM (F.realification.polynomialOrbitCoordinates w g)
    ((F.polynomialSlowBound_iff_formal b w T M _).mpr hg) (fun j => (x j : ℝ)) hx i
  simpa only [F.polynomialOrbitCoordinates_realValue] using h

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.RationalFilteredNilmanifold

open VectorPolynomial
open scoped TensorProduct

theorem exists_bounded_frozen_constants (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d N : ℕ} [NeZero N] (D : RationalFilteredNilmanifold L s d) (p : ℝ),
      0 ≤ p → D.GeometryComplexityLE p → ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∀ ε γ : D.filtration.realification.PolynomialOrbit (fun _ : Unit => 1),
          CoefficientBound (D.basis.baseChange ℝ) (fun _ : Unit => (N : ℝ))
            (Real.exp ((p + 2) ^ a)) ε.log →
          CoefficientGrid (D.basis.baseChange ℝ) q γ.log → ∀ y : ZMod N,
          (∀ i, |(D.basis.baseChange ℝ).repr
            (D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
              (fun _ => (y.val : ℤ)) ε).coord i| ≤ Real.exp ((p + C) ^ C)) ∧
          ∃ r : D.RealGroup,
            (∀ i, |(D.basis.baseChange ℝ).repr r.coord i| ≤ Real.exp ((p + C) ^ C)) ∧
            (D.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid m ∧
            ∃ δ ∈ D.realLattice,
              D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
                (fun _ => (y.val : ℤ)) γ = r * δ := by
  obtain ⟨b, _, hrep⟩ := exists_native_rational_representatives s
  let k := (s + 1) * 2 ^ s
  let Q : Polynomial ℕ := (Polynomial.X + 2) ^ a + Polynomial.C k
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (Q + (Polynomial.X + Polynomial.C b) ^ b)
  refine ⟨C, hC, ?_⟩
  intro L _ _ _ _ _ _ d N _ D p hp hD q hq hqp
  have htotal : (p + 2) ^ a + (k : ℝ) + (p + b) ^ b ≤ (p + C) ^ C := by
    simpa [Q, Polynomial.eval₂_pow] using hbudget p hp
  have hpow : 0 ≤ (p + b) ^ b := by positivity
  have hsmall : (p + 2) ^ a + (k : ℝ) ≤ (p + C) ^ C := by linarith
  have hrepC : (p + b) ^ b ≤ (p + C) ^ C := by
    have hpowa : 0 ≤ (p + 2) ^ a := by positivity
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    linarith
  obtain ⟨m, hm, hmp, hsolve⟩ := hrep D p hp hD q hq hqp
  refine ⟨m, hm, hmp.trans (Real.exp_le_exp.mpr hrepC), ?_⟩
  intro ε γ hε hγ y
  refine ⟨?_, ?_⟩
  · intro i
    have hv := D.filtration.polynomialOrbit_coefficient_bound_value D.basis (fun _ : Unit => 1)
      (fun _ => Nat.zero_lt_one) (fun _ : Unit => (N : ℝ))
      (fun _ => Nat.cast_pos.mpr (NeZero.pos N)) (Real.exp_pos _).le ε hε
      (fun _ => (y.val : ℤ)) (fun _ => by
        simpa only [Int.cast_natCast, abs_of_nonneg (show (0 : ℝ) ≤ y.val from Nat.cast_nonneg _)]
          using (Nat.cast_le.mpr y.val_lt.le : (y.val : ℝ) ≤ N)) i
    have hke : (k : ℝ) ≤ Real.exp k := by linarith [Real.add_one_le_exp (k : ℝ)]
    have hk : ((s : ℝ) + 1) * ((Fintype.card Unit : ℝ) + 1) ^ s = (k : ℝ) := by
      simp only [k, Fintype.card_unit, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
      norm_num
    rw [hk] at hv
    exact hv.trans ((mul_le_mul_of_nonneg_right hke (Real.exp_pos _).le).trans
      (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)))
  · obtain ⟨⟨r, hr, hrgrid, δ, hδ, heq⟩, _⟩ := hsolve
      (D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) (fun _ => (y.val : ℤ)) γ)
      (D.filtration.polynomialOrbit_coefficient_grid_value D.basis (fun _ : Unit => 1) q γ hγ _)
    exact ⟨r, fun i => (hr i).trans (Real.exp_le_exp.mpr hrepC), hrgrid, δ, hδ, heq⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3

theorem right_lattice_factor_mk_eq {G : Type*} [Group G] (Γ : Subgroup G)
    (a x u δ : G) (hδ : δ ∈ Γ) :
    (QuotientGroup.mk (a * x * (u * δ)) : G ⧸ Γ) = QuotientGroup.mk (a * x * u) := by
  apply QuotientGroup.eq.mpr
  convert Γ.inv_mem hδ using 1
  group

namespace RationalFilteredNilmanifold

open VectorPolynomial
open scoped TensorProduct

theorem exists_native_frozen_orbit_cover (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L I : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype I]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d r N : ℕ} [NeZero N] (D : RationalFilteredNilmanifold L s d)
      (R : D.DegreeRankStructure r) (p : ℝ), 0 ≤ p → R.ComplexityLE p →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
      ∃ Λ : Subgroup D.filtration.Group, Λ ≤ D.lattice ∧
        (Λ.subgroupOf D.lattice).Characteristic ∧ (Λ.subgroupOf D.lattice).Normal ∧
        (Λ.subgroupOf D.lattice).FiniteIndex ∧ (Λ.relIndex D.lattice : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ (m : ℕ) (hm : 0 < m)
          (hin : scaledIntegerGrid m ⊆ bchSubgroupCoordinates D.basis Λ)
          (hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid m),
          (R.withLattice Λ m hm hin hout).ComplexityLE ((p + C) ^ C) ∧
          ∀ (V : D.UnitVerticalObservable (R.realSubgroup s r) I p)
            (ε γ : D.filtration.realification.PolynomialOrbit (fun _ : Unit => 1)),
            CoefficientBound (D.basis.baseChange ℝ) (fun _ : Unit => (N : ℝ))
              (Real.exp ((p + 2) ^ a)) ε.log →
            CoefficientGrid (D.basis.baseChange ℝ) q γ.log → ∀ y : ZMod N,
            ∃ U : (D.withLattice Λ m hm hin hout).UnitVerticalObservable
                ((R.withLattice Λ m hm hin hout).realSubgroup s r) I ((p + C) ^ C),
              U.frequency = V.frequency ∧ ∀ i x,
                U.observable i (QuotientGroup.mk x) = V.observable i (QuotientGroup.mk
                  (D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
                    (fun _ => (y.val : ℤ)) ε * x *
                   D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
                    (fun _ => (y.val : ℤ)) γ)) := by
  obtain ⟨b, _, hconstants⟩ := exists_bounded_frozen_constants s a
  obtain ⟨c, _, hcover⟩ := exists_uniform_unit_frozen_cover s 1
  let P : Polynomial ℕ := Polynomial.X + (Polynomial.X + Polynomial.C b) ^ b + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (P + (P + Polynomial.C c) ^ c)
  refine ⟨C, hC, ?_⟩
  intro L I _ _ _ _ _ _ _ d r N _ D R p hp hR q hq hqp
  let t := p + (p + b) ^ b + 2
  have hb : 0 ≤ (p + b) ^ b := by positivity
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have hpt : p ≤ t := by dsimp only [t]; linarith
  have hbt : (p + b) ^ b ≤ t := by dsimp only [t]; linarith
  have hsum : t + (t + c) ^ c ≤ (p + C) ^ C := by
    simpa [P, t, Polynomial.eval₂_pow] using hbudget p hp
  have htC : (t + c) ^ c ≤ (p + C) ^ C := by linarith
  obtain ⟨l, hl, hlb, hsolve⟩ := hconstants (N := N) D p hp hR.1 q hq hqp
  obtain ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex, m, hm, hin, hout, hRank, hU⟩ :=
    hcover (I := I) D R t ht (hR.mono R hpt) l hl (hlb.trans (Real.exp_le_exp.mpr hbt))
  refine ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex.trans (Real.exp_le_exp.mpr htC),
    m, hm, hin, hout, hRank.mono _ htC, ?_⟩
  intro V ε γ hε hγ y
  obtain ⟨ha, u, hu, hugrid, δ, hδ, heq⟩ := hsolve ε γ hε hγ y
  let a₀ := D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
    (fun _ => (y.val : ℤ)) ε
  obtain ⟨U, hfreq, hval⟩ := hU (V.mono hpt) a₀ u
    (fun i => (ha i).trans (Real.exp_le_exp.mpr (by simp only [pow_one]; linarith))) hugrid
  refine ⟨U.mono htC, hfreq, ?_⟩
  intro i x
  calc
    _ = V.observable i (QuotientGroup.mk (a₀ * x * u)) := hval i x
    _ = _ := by
      rw [heq]
      exact congrArg (V.observable i) (right_lattice_factor_mk_eq D.realLattice a₀ x u δ hδ).symm

end RationalFilteredNilmanifold
end Erdos3

end

section

namespace Erdos3

open RationalFilteredNilmanifold VectorPolynomial
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff

theorem exists_native_shared_frozen_orbit_correlations (s k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {r N : ℕ} [NeZero N] {p P : ℝ} {F : ZMod N → ℂ}
      (W : NativeCorrelationStructure s r N p F), (∀ x, ‖F x‖ ≤ 1) →
      0 ≤ P → p ≤ P → ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp P →
      ∀ (H : Finset (ZMod N))
        (ε γ b : ZMod N → W.family.model.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
        (y : ZMod N → ZMod N), H.Nonempty →
      (∀ h ∈ H, CoefficientBound (W.family.model.basis.baseChange ℝ) (fun _ : Unit => (N : ℝ))
        (Real.exp ((P + 2) ^ k)) (ε h).log) →
      (∀ h ∈ H, CoefficientGrid (W.family.model.basis.baseChange ℝ) q (γ h).log) →
      (∀ h ∈ H, Nonempty (NativeVectorCorrelation (s - 1) N P
        (W.replacedRankResidual h (fun i x => W.family.model.frozenCyclicOrbitValue
          (W.family.vertical.observable i) (ε h) (b h) (γ h) (y h) x)))) →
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
                (W.replacedRankResidual h (fun i x => U.observable i (QuotientGroup.mk
                  (W.family.model.filtration.realification.polynomialOrbitEval
                    (fun _ : Unit => 1) (fun _ => (x.val : ℤ)) (b h)))))) := by
  obtain ⟨a₀, _, hconstants⟩ := exists_bounded_frozen_constants s k
  obtain ⟨b₀, _, hshared⟩ := exists_native_shared_frozen_correlations s 1
  let Q : Polynomial ℕ := Polynomial.X + (Polynomial.X + Polynomial.C a₀) ^ a₀ + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (Q + (Q + Polynomial.C b₀) ^ b₀)
  refine ⟨C, hC, ?_⟩
  intro r N _ p P F W hF hP hpP q hq hqP H ε γ b y hH hε hγ hcorr
  classical
  let T := P + (P + a₀) ^ a₀ + 2
  have hA : 0 ≤ (P + a₀) ^ a₀ := by positivity
  have hPT : P ≤ T := by dsimp only [T]; linarith
  have hAT : (P + a₀) ^ a₀ ≤ T := by dsimp only [T]; linarith
  have hT : 0 ≤ T := hP.trans hPT
  have hsum : T + (T + b₀) ^ b₀ ≤ (P + C) ^ C := by
    simpa [Q, T, Polynomial.eval₂_pow] using hbudget P hP
  have hTC : (T + b₀) ^ b₀ ≤ (P + C) ^ C := by linarith
  obtain ⟨l, hl, hlbound, hsolve⟩ := hconstants (N := N) W.family.model P hP
    (W.family.complexity.1.mono _ hpP) q hq hqP
  have hreps (h : {h // h ∈ H}) := (hsolve (ε h) (γ h) (hε h h.property) (hγ h h.property) (y h)).2
  choose u hu hugrid δ hδ heq using hreps
  let u' (h : ZMod N) : W.family.model.RealGroup := if hh : h ∈ H then u ⟨h, hh⟩ else 1
  let a (h : ZMod N) := W.family.model.filtration.realification.polynomialOrbitEval
    (fun _ : Unit => 1) (fun _ => ((y h).val : ℤ)) (ε h)
  let b' (h x : ZMod N) := W.family.model.filtration.realification.polynomialOrbitEval
    (fun _ : Unit => 1) (fun _ => (x.val : ℤ)) (b h)
  have hbound : Real.exp ((P + a₀) ^ a₀) ≤ Real.exp ((T + 2) ^ 1) :=
    Real.exp_le_exp.mpr (by simp only [pow_one]; linarith)
  have ha (h : ZMod N) (hh : h ∈ H) (i : Fin W.family.dim) :
      |(W.family.model.basis.baseChange ℝ).repr (a h).coord i| ≤ Real.exp ((T + 2) ^ 1) :=
    ((hsolve (ε h) (γ h) (hε h hh) (hγ h hh) (y h)).1 i).trans hbound
  have hu' (h : ZMod N) (hh : h ∈ H) (i : Fin W.family.dim) :
      |(W.family.model.basis.baseChange ℝ).repr (u' h).coord i| ≤ Real.exp ((T + 2) ^ 1) := by
    simpa only [u', dite_eq_left hh] using (hu ⟨h, hh⟩ i).trans hbound
  have hugrid' (h : ZMod N) (hh : h ∈ H) :
      (W.family.model.basis.baseChange ℝ).equivFun (u' h).coord ∈ realDenominatorGrid l := by
    simpa only [u', dite_eq_left hh] using hugrid ⟨h, hh⟩
  have hc (h : ZMod N) (hh : h ∈ H) : Nonempty (NativeVectorCorrelation (s - 1) N T
      (W.replacedRankResidual h (fun i x => W.family.vertical.observable i
        (QuotientGroup.mk (a h * b' h x * u' h))))) := by
    have hfun : (fun i x => W.family.vertical.observable i (QuotientGroup.mk (a h * b' h x * u' h))) =
        (fun i x => W.family.model.frozenCyclicOrbitValue
          (W.family.vertical.observable i) (ε h) (b h) (γ h) (y h) x) := by
      funext i x
      change W.family.vertical.observable i (QuotientGroup.mk (a h * b' h x * u' h)) =
        W.family.vertical.observable i (QuotientGroup.mk (a h * b' h x *
          W.family.model.filtration.realification.polynomialOrbitEval
            (fun _ : Unit => 1) (fun _ => ((y h).val : ℤ)) (γ h)))
      rw [heq ⟨h, hh⟩]
      simp only [u', dite_eq_left hh]
      exact congrArg (W.family.vertical.observable i)
        (right_lattice_factor_mk_eq W.family.model.realLattice (a h) (b' h x) (u ⟨h, hh⟩)
          (δ ⟨h, hh⟩) (hδ ⟨h, hh⟩)).symm
    rw [hfun]
    exact ⟨(Classical.choice (hcorr h hh)).mono hPT⟩
  obtain ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex, m, hm, hin, hout,
      hRank, H', hsub, hnonempty, hdense, U, hfreq, hU⟩ :=
    hshared W hF hT (hpP.trans hPT) l hl
      (hlbound.trans (Real.exp_le_exp.mpr hAT)) H a u' b' hH ha hu' hugrid' hc
  refine ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex.trans (Real.exp_le_exp.mpr hTC),
    m, hm, hin, hout, hRank.mono _ hTC, H', hsub, hnonempty, ?_, U.mono hTC, hfreq, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hTC))
      (Nat.cast_nonneg _)).trans hdense
  · intro h hh
    exact ⟨(Classical.choice (hU h hh)).mono hTC⟩

end Erdos3

end

section

namespace Erdos3

open RationalFilteredNilmanifold VectorPolynomial
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff

theorem exists_shared_factor_correlations (s : ℕ) (hs : 2 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {r N : ℕ} [NeZero N] {p P : ℝ} {f : ZMod N → ℂ}
      (W : NativeCorrelationStructure s r N p f), (∀ x, ‖f x‖ ≤ 1) →
      2 ≤ P → p ≤ P → ∀ (m M : ℕ), 0 < m → (m : ℝ) ≤ Real.exp P →
      0 < M → (M : ℝ) ≤ Real.exp P →
      ∀ (J : Finset (ZMod N)), J ⊆ W.shifts → J.Nonempty →
      ∀ ε a ρ : ZMod N → W.family.model.filtration.realification.PolynomialOrbit (fun _ : Unit => 1),
      (∀ h ∈ J, ε h * a h * ρ h = W.family.orbit h) →
      (∀ h ∈ J, CoefficientBound (W.family.model.basis.baseChange ℝ)
        (fun _ : Unit => (N : ℝ)) (Real.exp ((P + 2) ^ 1)) (ε h).log) →
      (∀ h ∈ J, CoefficientGrid (W.family.model.basis.baseChange ℝ) m (ρ h).log) →
      (∀ h ∈ J, ∀ x y : Unit → ℤ, (∀ j, (M : ℤ) ∣ x j - y j) →
        (QuotientGroup.mk (W.family.model.filtration.realification.polynomialOrbitEval
          (fun _ : Unit => 1) x (ρ h)) : W.family.model.Space) =
        QuotientGroup.mk (W.family.model.filtration.realification.polynomialOrbitEval
          (fun _ : Unit => 1) y (ρ h))) →
      Real.exp ((P + C) ^ C) ≤ (N : ℝ) →
      ∃ Λ : Subgroup W.family.model.filtration.Group, Λ ≤ W.family.model.lattice ∧
        (Λ.subgroupOf W.family.model.lattice).Characteristic ∧
        (Λ.subgroupOf W.family.model.lattice).Normal ∧
        (Λ.subgroupOf W.family.model.lattice).FiniteIndex ∧
        (Λ.relIndex W.family.model.lattice : ℝ) ≤ Real.exp ((P + C) ^ C) ∧
        ∃ (l : ℕ) (hl : 0 < l)
          (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates W.family.model.basis Λ)
          (hout : bchSubgroupCoordinates W.family.model.basis Λ ⊆ denominatorGrid l),
          (W.family.rank.withLattice Λ l hl hin hout).ComplexityLE ((P + C) ^ C) ∧
          ∃ J' : Finset (ZMod N), J' ⊆ J ∧ J'.Nonempty ∧
            Real.exp (-((P + C) ^ C)) * J.card ≤ (J'.card : ℝ) ∧
            ∃ V : (W.family.model.withLattice Λ l hl hin hout).UnitVerticalObservable
                ((W.family.rank.withLattice Λ l hl hin hout).realSubgroup s r)
                (Fin W.family.outputDim) ((P + C) ^ C),
              V.frequency = W.family.vertical.frequency ∧
              ∀ h ∈ J', Nonempty (NativeVectorCorrelation (s - 1) N ((P + C) ^ C)
                (W.replacedRankResidual h (fun i x => V.observable i (QuotientGroup.mk
                  (W.family.model.filtration.realification.polynomialOrbitEval
                    (fun _ : Unit => 1) (fun _ => (x.val : ℤ)) (a h)))))) := by
  obtain ⟨b, _, hfreeze⟩ := exists_native_frozen_rank_correlation s 1 hs
  obtain ⟨c, _, hshared⟩ := exists_native_shared_frozen_orbit_correlations s 1
  let B : Polynomial ℕ := (Polynomial.X + Polynomial.C b) ^ b + Polynomial.X + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (B + (B + Polynomial.C c) ^ c)
  refine ⟨C, hC, ?_⟩
  intro r N _ p P f W hf hP hpP m M hm hmP hM hMP J hJW hJ ε a ρ hprod hε hρ hperiod hN
  classical
  let P₁ := (P + b) ^ b + P + 2
  have hP0 : 0 ≤ P := by linarith
  have hb0 : 0 ≤ (P + b) ^ b := by positivity
  have hP₁ : 0 ≤ P₁ := by dsimp only [P₁]; positivity
  have hPP₁ : P ≤ P₁ := by dsimp only [P₁]; linarith
  have hbP₁ : (P + b) ^ b ≤ P₁ := by dsimp only [P₁]; linarith
  have hsum : P₁ + (P₁ + c) ^ c ≤ (P + C) ^ C := by
    simpa [P₁, B, Polynomial.eval₂_pow] using hbudget P hP0
  have hP₁C : P₁ ≤ (P + C) ^ C :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ (P₁ + c) ^ c)).trans hsum
  have hcC : (P₁ + c) ^ c ≤ (P + C) ^ C := (le_add_of_nonneg_left hP₁).trans hsum
  have hchoose (h : {h // h ∈ J}) : ∃ y : ZMod N,
      Nonempty (NativeVectorCorrelation (s - 1) N P₁
        (W.replacedRankResidual h.val (fun i x => W.family.model.frozenCyclicOrbitValue
          (W.family.vertical.observable i) (ε h.val) (a h.val) (ρ h.val) y x))) := by
    obtain ⟨y, _, hy⟩ := hfreeze W hf ⟨h.val, hJW h.property⟩ P hP hpP M hM hMP
      (ε h.val) (a h.val) 1 (ρ h.val) (by simpa only [mul_one] using hprod h.val h.property)
      (hε h.val h.property) (hperiod h.val h.property)
      ((Real.exp_le_exp.mpr (hbP₁.trans hP₁C)).trans hN)
    refine ⟨y, ?_⟩
    simpa only [mul_one] using
      (show Nonempty _ from ⟨(Classical.choice hy).mono hbP₁⟩)
  choose y hy using hchoose
  let y' (h : ZMod N) := if hh : h ∈ J then y ⟨h, hh⟩ else 0
  have hcorr (h : ZMod N) (hh : h ∈ J) :
      Nonempty (NativeVectorCorrelation (s - 1) N P₁
        (W.replacedRankResidual h (fun i x => W.family.model.frozenCyclicOrbitValue
          (W.family.vertical.observable i) (ε h) (a h) (ρ h) (y' h) x))) := by
    simpa only [y', dite_eq_left hh] using hy ⟨h, hh⟩
  have hε' (h : ZMod N) (hh : h ∈ J) :
      CoefficientBound (W.family.model.basis.baseChange ℝ) (fun _ : Unit => (N : ℝ))
        (Real.exp ((P₁ + 2) ^ 1)) (ε h).log :=
    CoefficientBound.mono _ _ (fun _ => Nat.cast_pos.mpr (NeZero.pos N)) (hε h hh)
      (Real.exp_le_exp.mpr (by simpa only [pow_one] using (show P + 2 ≤ P₁ + 2 by linarith)))
  obtain ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex, l, hl, hin, hout,
      hRank, J', hsub, hnonempty, hdense, V, hfreq, hV⟩ :=
    hshared W hf hP₁ (hpP.trans hPP₁) m hm
      (hmP.trans (Real.exp_le_exp.mpr hPP₁)) J ε ρ a y' hJ hε' hρ hcorr
  refine ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex.trans (Real.exp_le_exp.mpr hcC),
    l, hl, hin, hout, hRank.mono _ hcC, J', hsub, hnonempty, ?_, V.mono hcC, hfreq, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hcC))
      (Nat.cast_nonneg _)).trans hdense
  · intro h hh
    exact ⟨(Classical.choice (hV h hh)).mono hcC⟩

noncomputable def sharedFactorCorrelationConstant (s : ℕ) (hs : 2 ≤ s) : ℕ :=
  (exists_shared_factor_correlations s hs).choose

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ResidueIntervalFactors
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

noncomputable def residueSiteIndicator {m : ℕ} (r : ZMod m) (u : ℤ) : ℝ :=
  if (u : ZMod m) = r then 1 else 0

theorem residueSiteIndicator_range {m : ℕ} (r : ZMod m) (u : ℤ) :
    0 ≤ residueSiteIndicator r u ∧ residueSiteIndicator r u ≤ 1 := by
  unfold residueSiteIndicator
  split_ifs <;> norm_num

theorem prod_residueSiteIndicator {S : Type*} [Fintype S] (m : ℕ)
    (r : S → ZMod m) (u : S → ℤ) :
    (∏ i, residueSiteIndicator (r i) (u i)) = if (fun i => (u i : ZMod m)) = r then 1 else 0 := by
  classical
  by_cases h : (fun i => (u i : ZMod m)) = r
  · simp only [h, ite_true]
    apply Finset.prod_eq_one
    intro i _
    simp only [residueSiteIndicator, congrFun h i, ite_true]
  · rw [ite_eq_right h]
    have hn : ∃ i, (u i : ZMod m) ≠ r i := not_forall.mp (fun hi => h (funext hi))
    obtain ⟨i, hi⟩ := hn
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [residueSiteIndicator, hi])

noncomputable def residueIntervalSiteWeight (B r H : ℝ) {m : ℕ}
    (a : ZMod m) (k : Fin (intervalSiteCount B r)) (u : ℤ) : ℝ :=
  residueSiteIndicator a u * intervalSiteWeight B r k ((u : ℝ) / H)

theorem residueIntervalSiteWeight_range (B H : ℝ) {r : ℝ} (hr : 0 < r) {m : ℕ}
    (a : ZMod m) (k : Fin (intervalSiteCount B r)) (u : ℤ) :
    0 ≤ residueIntervalSiteWeight B r H a k u ∧ residueIntervalSiteWeight B r H a k u ≤ 1 := by
  obtain ⟨ha0, ha1⟩ := residueSiteIndicator_range a u
  obtain ⟨hw0, hw1⟩ := intervalSiteWeight_range B hr k ((u : ℝ) / H)
  exact ⟨mul_nonneg ha0 hw0, (mul_le_mul ha1 hw1 hw0 zero_le_one).trans_eq (one_mul 1)⟩

theorem prod_residueIntervalSiteWeight {S : Type*} [Fintype S] (B r H : ℝ) (m : ℕ)
    (a : S → ZMod m) (k : S → Fin (intervalSiteCount B r)) (u : S → ℤ) :
    (∏ i, residueIntervalSiteWeight B r H (a i) (k i) (u i)) =
      (if (fun i => (u i : ZMod m)) = a then 1 else 0) *
        intervalTensorWeight B r k (fun i => (u i : ℝ) / H) := by
  classical
  simp only [residueIntervalSiteWeight, Finset.prod_mul_distrib, prod_residueSiteIndicator,
    intervalTensorWeight]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.GroupedSiteTensor
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal Classical

noncomputable def vectorIntervalSiteWeight {D : Type*} [Fintype D] (b r : ℝ)
    (k : D → Fin (intervalSiteCount b r)) (x : D → ℝ) : ℂ :=
  ∏ d, (intervalSiteWeight b r (k d) (x d) : ℂ)

theorem vectorIntervalSiteWeight_bound {D : Type*} [Fintype D] (b : ℝ)
    {r : ℝ} (hr : 0 < r) (k : D → Fin (intervalSiteCount b r)) (x : D → ℝ) :
    ‖vectorIntervalSiteWeight b r k x‖ ≤ 1 := by
  unfold vectorIntervalSiteWeight
  apply siteFactorTensor_factor_bound (fun d y => (intervalSiteWeight b r (k d) y : ℂ))
  intro d y
  rw [Complex.norm_real, Real.norm_of_nonneg (intervalSiteWeight_range b hr _ _).1]
  exact (intervalSiteWeight_range b hr _ _).2

theorem vectorIntervalSiteWeight_lipschitz {D : Type*} [Fintype D] (b : ℝ)
    {r : ℝ≥0} (hr : 0 < r) (k : D → Fin (intervalSiteCount b r)) :
    LipschitzWith (Fintype.card D * ((2 * intervalSiteCount b r + 1) / r))
      (vectorIntervalSiteWeight b r k) := by
  unfold vectorIntervalSiteWeight
  apply siteFactorTensor_factor_lipschitz (fun d y => (intervalSiteWeight b r (k d) y : ℂ))
  · intro d
    simpa only [one_mul, Function.comp_def] using
      Complex.isometry_ofReal.lipschitzWith.comp (intervalSiteWeight_lipschitz b hr (k d))
  · intro d y
    have hw := intervalSiteWeight_range b (show (0 : ℝ) < r from hr) (k d) y
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw.1] using hw.2

noncomputable def vectorResidueSiteWeight {D : Type*} [Fintype D] (b r : ℝ) (H : D → ℝ)
    {m : ℕ} (a : D → ZMod m) (k : D → Fin (intervalSiteCount b r)) (u : D → ℤ) : ℂ :=
  ∏ d, (residueIntervalSiteWeight b r (H d) (a d) (k d) (u d) : ℂ)

theorem vectorResidueSiteWeight_eq {D : Type*} [Fintype D] (b r : ℝ) (H : D → ℝ)
    {m : ℕ} (a : D → ZMod m) (k : D → Fin (intervalSiteCount b r)) (u : D → ℤ) :
    vectorResidueSiteWeight b r H a k u =
      (if (fun d => (u d : ZMod m)) = a then 1 else 0) *
        vectorIntervalSiteWeight b r k (fun d => (u d : ℝ) / H d) := by
  unfold vectorResidueSiteWeight vectorIntervalSiteWeight residueIntervalSiteWeight
  simp only [Complex.ofReal_mul, Finset.prod_mul_distrib, ← Complex.ofReal_prod,
    prod_residueSiteIndicator]
  split_ifs <;> simp

theorem vectorResidueSiteWeight_bound {D : Type*} [Fintype D] (b : ℝ) {r : ℝ}
    (hr : 0 < r) (H : D → ℝ) {m : ℕ} (a : D → ZMod m)
    (k : D → Fin (intervalSiteCount b r)) (u : D → ℤ) :
    ‖vectorResidueSiteWeight b r H a k u‖ ≤ 1 := by
  rw [vectorResidueSiteWeight_eq]
  split_ifs
  · simpa using vectorIntervalSiteWeight_bound b hr k _
  · simp

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical

variable {S D : Type*} [Fintype S] [Fintype D]

noncomputable def groupedSiteCoefficient (B r : ℝ) (F : (S → D → ℝ) → ℂ)
    (k : S × D → Fin (intervalSiteCount B r)) : ℂ :=
  F (fun s d => intervalSiteCenter B r (k (s, d)))

noncomputable def groupedSiteFactor (B r : ℝ)
    (k : S × D → Fin (intervalSiteCount B r)) (s : S) (x : D → ℝ) : ℂ :=
  vectorIntervalSiteWeight B r (fun d => k (s, d)) x

noncomputable def groupedSiteApprox [DecidableEq S] [DecidableEq D]
    (B r : ℝ) (F : (S → D → ℝ) → ℂ)
    (x : S → D → ℝ) : ℂ :=
  ∑ k : S × D → Fin (intervalSiteCount B r),
    groupedSiteCoefficient B r F k * ∏ s, groupedSiteFactor B r k s (x s)

theorem siteCurry_lipschitz :
    LipschitzWith 1 (fun x : S × D → ℝ => fun s d => x (s, d)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro s
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro d
  exact dist_le_pi_dist x y (s, d)

theorem groupedSiteApprox_eq_interval [DecidableEq S] [DecidableEq D]
    (B r : ℝ) (F : (S → D → ℝ) → ℂ) (x : S → D → ℝ) :
    groupedSiteApprox B r F x =
      intervalTensorApprox B r (fun y : S × D → ℝ => F (fun s d => y (s, d)))
        (fun p => x p.1 p.2) := by
  unfold groupedSiteApprox intervalTensorApprox groupedSiteCoefficient
  apply Finset.sum_congr rfl
  intro k _
  simp only [groupedSiteFactor, vectorIntervalSiteWeight, intervalTensorWeight,
    Complex.ofReal_prod, Fintype.prod_prod_type]
  ring

theorem groupedSiteApprox_error [DecidableEq S] [DecidableEq D]
    {B r : ℝ} (hB : 0 < B) (hr : 0 < r) (F : (S → D → ℝ) → ℂ)
    {K : ℝ≥0} (hF : LipschitzWith K F) (x : S → D → ℝ)
    (hx : ∀ s d, |x s d| ≤ B) :
    ‖F x-groupedSiteApprox B r F x‖ ≤ 2*K*r := by
  rw [groupedSiteApprox_eq_interval]
  exact intervalTensorApprox_error hB hr _
    (by simpa only [mul_one, Function.comp_def] using hF.comp (siteCurry_lipschitz (S := S) (D := D)))
    (fun p : S × D => x p.1 p.2) (fun p : S × D => hx p.1 p.2)

theorem groupedSiteCoefficient_sum [DecidableEq S] [DecidableEq D]
    (B r : ℝ) (F : (S → D → ℝ) → ℂ)
    {A : ℝ} (hF : ∀ x, ‖F x‖ ≤ A) :
    (∑ k : S × D → Fin (intervalSiteCount B r), ‖groupedSiteCoefficient B r F k‖) ≤
      (intervalSiteCount B r : ℝ)^(Fintype.card S*Fintype.card D)*A := by
  calc
    _ ≤ ∑ _k : S × D → Fin (intervalSiteCount B r), A := Finset.sum_le_sum (fun k _ => hF _)
    _ = _ := by simp [Fintype.card_prod]

omit [Fintype S] in
theorem groupedSiteFactor_bound (B : ℝ) {r : ℝ} (hr : 0 < r)
    (k : S × D → Fin (intervalSiteCount B r)) (s : S) (x : D → ℝ) :
    ‖groupedSiteFactor B r k s x‖ ≤ 1 :=
  vectorIntervalSiteWeight_bound B hr _ _

omit [Fintype S] in
theorem groupedSiteFactor_lipschitz (B : ℝ) {r : ℝ≥0} (hr : 0 < r)
    (k : S × D → Fin (intervalSiteCount B r)) (s : S) :
    LipschitzWith (Fintype.card D*((2*intervalSiteCount B r+1)/r))
      (groupedSiteFactor B r k s) :=
  vectorIntervalSiteWeight_lipschitz B hr _

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.MaskedIntervalApproximation
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal BigOperators

noncomputable def maskedIntervalApprox {S : Type*} [Fintype S] [DecidableEq S]
    (B r H : ℝ) (m : ℕ) [NeZero m]
    (F : (S → ℝ) → ℂ) (M : (S → ZMod m) → ℂ) (u : S → ℤ) : ℂ :=
  ∑ a : S → ZMod m, ∑ k : S → Fin (intervalSiteCount B r),
    (M a * F (fun i => intervalSiteCenter B r (k i))) *
      ((∏ i, residueIntervalSiteWeight B r H (a i) (k i) (u i) : ℝ) : ℂ)

theorem maskedIntervalApprox_eq {S : Type*} [Fintype S] [DecidableEq S]
    (B r H : ℝ) (m : ℕ) [NeZero m]
    (F : (S → ℝ) → ℂ) (M : (S → ZMod m) → ℂ) (u : S → ℤ) :
    maskedIntervalApprox B r H m F M u =
      M (fun i => (u i : ZMod m)) * intervalTensorApprox B r F (fun i => (u i : ℝ) / H) := by
  classical
  unfold maskedIntervalApprox
  simp_rw [prod_residueIntervalSiteWeight]
  rw [Finset.sum_eq_single (fun i => (u i : ZMod m))]
  · simp only [ite_true, one_mul]
    rw [intervalTensorApprox, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  · intro a _ ha
    simp only [Ne.symm ha, ite_false, zero_mul, Complex.ofReal_zero, mul_zero, Finset.sum_const_zero]
  · simp

theorem maskedIntervalApprox_error {S : Type*} [Fintype S] [DecidableEq S]
    {B r : ℝ} (hB : 0 < B) (hr : 0 < r) (H : ℝ) (m : ℕ) [NeZero m]
    (F : (S → ℝ) → ℂ) (M : (S → ZMod m) → ℂ) {K : ℝ≥0} {G : ℝ}
    (hF : LipschitzWith K F) (hG : 0 ≤ G) (hM : ∀ a, ‖M a‖ ≤ G)
    (u : S → ℤ) (hu : ∀ i, |(u i : ℝ) / H| ≤ B) :
    ‖M (fun i => (u i : ZMod m)) * F (fun i => (u i : ℝ) / H) -
      maskedIntervalApprox B r H m F M u‖ ≤ 2 * G * K * r := by
  rw [maskedIntervalApprox_eq, ← mul_sub, norm_mul]
  exact (mul_le_mul (hM _) (intervalTensorApprox_error hB hr F hF _ hu)
    (norm_nonneg _) hG).trans_eq (by ring)

theorem maskedIntervalApprox_coefficient_sum {S : Type*} [Fintype S] [DecidableEq S]
    (B r : ℝ) (m : ℕ) [NeZero m] (F : (S → ℝ) → ℂ) (M : (S → ZMod m) → ℂ)
    {G A : ℝ} (hG : 0 ≤ G) (hM : ∀ a, ‖M a‖ ≤ G) (hF : ∀ x, ‖F x‖ ≤ A) :
    (∑ a : S → ZMod m, ∑ k : S → Fin (intervalSiteCount B r),
      ‖M a * F (fun i => intervalSiteCenter B r (k i))‖) ≤
      (m : ℝ)^Fintype.card S * (intervalSiteCount B r : ℝ)^Fintype.card S * (G * A) := by
  calc
    _ ≤ ∑ _a : S → ZMod m, ∑ _k : S → Fin (intervalSiteCount B r), G * A := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul]
      exact mul_le_mul (hM a) (hF _) (norm_nonneg _) hG
    _ = _ := by simp [mul_assoc]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SpatialSiteShift
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal BigOperators

noncomputable def spatialStarDensity {I : Type*} (f : ((Unit ⊕ I) → ℝ) → ℝ)
    (y : (Unit ⊕ I) → ℝ) : ℂ := f (spatialUnstar y)

theorem spatialStarDensity_lipschitz {I : Type*} [Fintype I]
    {f : ((Unit ⊕ I) → ℝ) → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) :
    LipschitzWith (2 * K) (spatialStarDensity f) := by
  unfold spatialStarDensity
  have h := Complex.isometry_ofReal.lipschitzWith.comp (hf.comp (spatialUnstar_lipschitz I))
  simpa only [one_mul, mul_comm K 2, Function.comp_def] using h

theorem spatialStarDensity_bound {I : Type*} (f : ((Unit ⊕ I) → ℝ) → ℝ) {C : ℝ}
    (hf : ∀ y, |f y| ≤ C) (y : (Unit ⊕ I) → ℝ) : ‖spatialStarDensity f y‖ ≤ C := by
  simpa only [spatialStarDensity, Complex.norm_real, Real.norm_eq_abs] using hf (spatialUnstar y)

noncomputable def spatialSiteApprox {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (A : Matrix (Unit ⊕ I) (Unit ⊕ I) ℤ) (B : Matrix (Unit ⊕ I) J ℤ)
    (m : ℕ) [NeZero m] (f : ((Unit ⊕ I) → ℝ) → ℝ) (H b r : ℝ)
    (v : (Unit ⊕ I) → ℤ) : ℂ :=
  maskedIntervalApprox b r H m (spatialStarDensity f) (latticeStarMask (pivotFullImage A B) m)
    (spatialStar v)

theorem spatialSiteApprox_error {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (A : Matrix (Unit ⊕ I) (Unit ⊕ I) ℤ) (B : Matrix (Unit ⊕ I) J ℤ)
    (m : ℕ) [NeZero m]
    (hperiod : integerScalarLattice (Unit ⊕ I) (m : ℤ) ≤ pivotFullImage A B)
    (f : ((Unit ⊕ I) → ℝ) → ℝ) {K : ℝ≥0} (hf : LipschitzWith K f)
    {G b r : ℝ} (hindex : ((pivotFullImage A B).toAddSubgroup.index : ℝ) ≤ G)
    (hb : 0 < b) (hr : 0 < r) (H : ℝ) (v : (Unit ⊕ I) → ℤ)
    (hv : ∀ i, |((spatialStar v i : ℤ) : ℝ) / H| ≤ b) :
    ‖(maskedIntegerImageDensity A B (fun _ => H) f v : ℂ) - spatialSiteApprox A B m f H b r v‖ ≤
      4 * G * K * r := by
  rw [maskedIntegerImageDensity_star A B m hperiod H f v]
  have hG : 0 ≤ G := (Nat.cast_nonneg _).trans hindex
  have h := maskedIntervalApprox_error hb hr H m (spatialStarDensity f)
    (latticeStarMask (pivotFullImage A B) m) (spatialStarDensity_lipschitz hf) hG
    (latticeStarMask_bound _ _ hindex) (spatialStar v) hv
  exact h.trans_eq (by push_cast; ring)

theorem spatialSiteApprox_coefficient_sum {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (A : Matrix (Unit ⊕ I) (Unit ⊕ I) ℤ) (B : Matrix (Unit ⊕ I) J ℤ)
    (m : ℕ) [NeZero m] (f : ((Unit ⊕ I) → ℝ) → ℝ) (b r : ℝ) {G C : ℝ}
    (hindex : ((pivotFullImage A B).toAddSubgroup.index : ℝ) ≤ G) (hf : ∀ y, |f y| ≤ C) :
    (∑ a : (Unit ⊕ I) → ZMod m, ∑ k : (Unit ⊕ I) → Fin (intervalSiteCount b r),
      ‖latticeStarMask (pivotFullImage A B) m a *
        spatialStarDensity f (fun i => intervalSiteCenter b r (k i))‖) ≤
      (m : ℝ)^Fintype.card (Unit ⊕ I) * (intervalSiteCount b r : ℝ)^Fintype.card (Unit ⊕ I) * (G * C) :=
  maskedIntervalApprox_coefficient_sum b r m (spatialStarDensity f)
    (latticeStarMask (pivotFullImage A B) m) ((Nat.cast_nonneg _).trans hindex)
    (latticeStarMask_bound _ _ hindex) (spatialStarDensity_bound f hf)

noncomputable def spatialSiteRadius (G K ε : ℝ) : ℝ := ε / (4 * (1 + G) * (1 + K))

theorem spatialSiteRadius_pos {G K ε : ℝ} (hG : 0 ≤ G) (hK : 0 ≤ K) (hε : 0 < ε) :
    0 < spatialSiteRadius G K ε := by unfold spatialSiteRadius; positivity

theorem spatialSiteRadius_error {G K ε : ℝ} (hG : 0 ≤ G) (hK : 0 ≤ K) (hε : 0 ≤ ε) :
    4 * G * K * spatialSiteRadius G K ε ≤ ε := by
  have hd : 0 < 4 * (1 + G) * (1 + K) := by positivity
  unfold spatialSiteRadius
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hd).mpr
  nlinarith

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem intervalTensorApprox_zero_outside {S : Type*} [Fintype S] [DecidableEq S]
    (B r : ℝ) (hr : 0 < r) (F : (S → ℝ) → ℂ) (a : ℝ)
    (hsupport : ∀ x, (∃ i, a < |x i|) → F x = 0)
    (x : S → ℝ) (hx : ∃ i, a + 2 * r < |x i|) :
    intervalTensorApprox B r F x = 0 := by
  unfold intervalTensorApprox
  apply Finset.sum_eq_zero
  intro k _
  by_cases hw : intervalTensorWeight B r k x = 0
  · simp only [hw, Complex.ofReal_zero, zero_mul]
  · have hp : 0 < intervalTensorWeight B r k x :=
      lt_of_le_of_ne (intervalTensorWeight_nonneg B hr k x) (Ne.symm hw)
    have hn := intervalTensorWeight_near hr k x hp
    obtain ⟨i, hi⟩ := hx
    have hdist := (dist_le_pi_dist x (fun i => intervalSiteCenter B r (k i)) i).trans hn
    have hcenter : a < |intervalSiteCenter B r (k i)| := by
      rw [Real.dist_eq] at hdist
      have ht : |x i| ≤ |x i - intervalSiteCenter B r (k i)| + |intervalSiteCenter B r (k i)| := by
        simpa only [sub_add_cancel] using abs_add_le (x i - intervalSiteCenter B r (k i)) (intervalSiteCenter B r (k i))
      linarith
    rw [hsupport _ ⟨i, hcenter⟩, mul_zero]

theorem spatialSiteApprox_zero_outside {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (A : Matrix (Unit ⊕ I) (Unit ⊕ I) ℤ) (B : Matrix (Unit ⊕ I) J ℤ)
    (m : ℕ) [NeZero m] (f : ((Unit ⊕ I) → ℝ) → ℝ) (H b r a : ℝ) (hr : 0 < r)
    (hsupport : ∀ v, (∃ i, a < |spatialStar v i|) → f v = 0)
    (v : (Unit ⊕ I) → ℤ)
    (hv : ∃ i, a + 2 * r < |((spatialStar v i : ℤ) : ℝ) / H|) :
    spatialSiteApprox A B m f H b r v = 0 := by
  unfold spatialSiteApprox
  rw [maskedIntervalApprox_eq]
  have hzero := intervalTensorApprox_zero_outside b r hr (spatialStarDensity f) a
    (fun x hx => by
      unfold spatialStarDensity
      rw [hsupport _ (by simpa only [spatialStar_unstar] using hx), Complex.ofReal_zero])
    (fun i => ((spatialStar v i : ℤ) : ℝ) / H) hv
  rw [hzero, mul_zero]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem intervalTensorApprox_norm_le {S : Type*} [Fintype S] [DecidableEq S]
    {B r C : ℝ} (hB : 0 < B) (hr : 0 < r) (F : (S → ℝ) → ℂ)
    (hF : ∀ y, ‖F y‖ ≤ C) (x : S → ℝ) (hx : ∀ i, |x i| ≤ B) :
    ‖intervalTensorApprox B r F x‖ ≤ C := by
  unfold intervalTensorApprox
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ k : S → Fin (intervalSiteCount B r), intervalTensorWeight B r k x * C := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (intervalTensorWeight_nonneg B hr k x)]
      exact mul_le_mul_of_nonneg_left (hF _) (intervalTensorWeight_nonneg B hr k x)
    _ = C := by rw [← Finset.sum_mul, intervalTensorWeight_sum hB hr x hx, one_mul]

theorem maskedIntegerImageDensity_abs_le {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I I ℤ) (B : Matrix I J ℤ) (P : I → ℝ) (f : (I → ℝ) → ℝ)
    {G C : ℝ} (hC : 0 ≤ C)
    (hindex : ((pivotFullImage A B).toAddSubgroup.index : ℝ) ≤ G)
    (hf : ∀ y, |f y| ≤ C) (v : I → ℤ) :
    |maskedIntegerImageDensity A B P f v| ≤ G * C := by
  unfold maskedIntegerImageDensity
  split_ifs
  · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul hindex (hf _) (abs_nonneg _) ((Nat.cast_nonneg _).trans hindex)
  · simpa using mul_nonneg ((Nat.cast_nonneg _).trans hindex) hC

theorem spatialSiteApprox_norm_le {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (A : Matrix (Unit ⊕ I) (Unit ⊕ I) ℤ) (B : Matrix (Unit ⊕ I) J ℤ)
    (m : ℕ) [NeZero m] (f : ((Unit ⊕ I) → ℝ) → ℝ) (H : ℝ)
    {b r G C : ℝ} (hb : 0 < b) (hr : 0 < r)
    (hindex : ((pivotFullImage A B).toAddSubgroup.index : ℝ) ≤ G)
    (hf : ∀ y, |f y| ≤ C) (v : (Unit ⊕ I) → ℤ)
    (hv : ∀ i, |((spatialStar v i : ℤ) : ℝ) / H| ≤ b) :
    ‖spatialSiteApprox A B m f H b r v‖ ≤ G * C := by
  rw [spatialSiteApprox, maskedIntervalApprox_eq, norm_mul]
  exact mul_le_mul (latticeStarMask_bound _ _ hindex _)
    (intervalTensorApprox_norm_le hb hr _ (spatialStarDensity_bound f hf) _ hv)
    (norm_nonneg _) ((Nat.cast_nonneg _).trans hindex)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem norm_weighted_complex_mean_sub_le {V : Type*} (t : Finset V)
    (D : V → ℝ) (a b φ : V → ℂ) {ε : ℝ}
    (hD : ∀ v ∈ t, 0 ≤ D v) (hφ : ∀ v ∈ t, ‖φ v‖ ≤ 1)
    (he : ∀ v ∈ t, ‖a v - b v‖ ≤ ε) :
    ‖(𝔼 v ∈ t, (D v : ℂ) * a v * φ v) - (𝔼 v ∈ t, (D v : ℂ) * b v * φ v)‖ ≤
      ε * (𝔼 v ∈ t, D v) := by
  rw [← Finset.expect_sub_distrib]
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  calc
    _ ≤ 𝔼 v ∈ t, ε * D v := by
      apply Finset.expect_le_expect
      intro v hv
      have hid : (D v : ℂ) * a v * φ v - (D v : ℂ) * b v * φ v =
          (D v : ℂ) * (a v - b v) * φ v := by ring
      rw [hid, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hD v hv)]
      calc
        _ ≤ D v * ‖a v - b v‖ * 1 :=
          mul_le_mul_of_nonneg_left (hφ v hv) (mul_nonneg (hD v hv) (norm_nonneg _))
        _ ≤ ε * D v := by rw [mul_one, mul_comm ε]; exact mul_le_mul_of_nonneg_left (he v hv) (hD v hv)
    _ = _ := (Finset.mul_expect _ _ _).symm

theorem norm_site_family_replacement {R V : Type*} [Fintype R] (t : Finset V)
    (D : R → V → ℝ) (a b : R → V → ℂ) (φ : V → ℂ) {ε : ℝ}
    (hD : ∀ r v, v ∈ t → 0 ≤ D r v) (hφ : ∀ v ∈ t, ‖φ v‖ ≤ 1)
    (he : ∀ r v, v ∈ t → ‖a r v - b r v‖ ≤ ε) :
    ‖(∑ r, 𝔼 v ∈ t, (D r v : ℂ) * a r v * φ v) -
      (∑ r, 𝔼 v ∈ t, (D r v : ℂ) * b r v * φ v)‖ ≤
      ε * (∑ r, 𝔼 v ∈ t, D r v) := by
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ r, ε * (𝔼 v ∈ t, D r v) := Finset.sum_le_sum (fun r _ =>
      norm_weighted_complex_mean_sub_le t (D r) (a r) (b r) φ (hD r) hφ (he r))
    _ = _ := (Finset.mul_sum _ _ _).symm

theorem norm_fiber_site_replacement {X R V : Type*} [Fintype X] [Fintype R]
    (p : FiniteProbabilityWeights X) (F : X → R) (t : Finset V)
    (D : X → V → ℝ) (a b : R → V → ℂ) (φ : V → ℂ) {ε : ℝ}
    (hD : ∀ x v, 0 ≤ D x v) (hφ : ∀ v ∈ t, ‖φ v‖ ≤ 1)
    (he : ∀ r v, v ∈ t → ‖a r v - b r v‖ ≤ ε) :
    ‖(∑ r, 𝔼 v ∈ t, (p.fiberMean F r (fun x => D x v) : ℂ) * a r v * φ v) -
      (∑ r, 𝔼 v ∈ t, (p.fiberMean F r (fun x => D x v) : ℂ) * b r v * φ v)‖ ≤
      ε * p.mean (fun x => 𝔼 v ∈ t, D x v) := by
  have hmass : (∑ r, 𝔼 v ∈ t, p.fiberMean F r (fun x => D x v)) =
      p.mean (fun x => 𝔼 v ∈ t, D x v) := by
    rw [← Finset.expect_sum_comm]
    simp_rw [p.sum_fiberMean]
    unfold FiniteProbabilityWeights.mean
    simp_rw [Finset.mul_expect]
    exact Finset.expect_sum_comm _ _ _
  have h := norm_site_family_replacement t (fun r v => p.fiberMean F r (fun x => D x v))
    a b φ (fun r v _ => p.fiberMean_nonneg F r _ (fun x => hD x v)) hφ he
  rwa [hmass] at h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

abbrev SpatialSiteLabel (I : Type*) (m : ℕ) (b r : ℝ) :=
  ((Unit ⊕ I) → ZMod m) × ((Unit ⊕ I) → Fin (intervalSiteCount b r))

noncomputable def spatialSiteCoefficient {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix (Unit ⊕ I) (Unit ⊕ I) ℤ) (B : Matrix (Unit ⊕ I) J ℤ)
    (m : ℕ) (f : ((Unit ⊕ I) → ℝ) → ℝ) (b r : ℝ) (t : SpatialSiteLabel I m b r) : ℂ :=
  latticeStarMask (pivotFullImage A B) m t.1 *
    spatialStarDensity f (fun i => intervalSiteCenter b r (t.2 i))

theorem spatialSiteApprox_sum {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (A : Matrix (Unit ⊕ I) (Unit ⊕ I) ℤ) (B : Matrix (Unit ⊕ I) J ℤ)
    (m : ℕ) [NeZero m] (f : ((Unit ⊕ I) → ℝ) → ℝ) (H b r : ℝ) (v : (Unit ⊕ I) → ℤ) :
    spatialSiteApprox A B m f H b r v =
      ∑ t : SpatialSiteLabel I m b r, spatialSiteCoefficient A B m f b r t *
        ∏ i, (residueIntervalSiteWeight b r H (t.1 i) (t.2 i) (spatialStar v i) : ℂ) := by
  simp only [spatialSiteApprox, maskedIntervalApprox, Fintype.sum_prod_type,
    spatialSiteCoefficient, Complex.ofReal_prod]

theorem spatialSiteCoefficient_sum_bound {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (A : Matrix (Unit ⊕ I) (Unit ⊕ I) ℤ) (B : Matrix (Unit ⊕ I) J ℤ)
    (m : ℕ) [NeZero m] (f : ((Unit ⊕ I) → ℝ) → ℝ) (b r : ℝ) {G C : ℝ}
    (hindex : ((pivotFullImage A B).toAddSubgroup.index : ℝ) ≤ G) (hf : ∀ y, |f y| ≤ C) :
    (∑ t : SpatialSiteLabel I m b r, ‖spatialSiteCoefficient A B m f b r t‖) ≤
      (m : ℝ)^Fintype.card (Unit ⊕ I) * (intervalSiteCount b r : ℝ)^Fintype.card (Unit ⊕ I) * (G*C) := by
  simpa only [Fintype.sum_prod_type, spatialSiteCoefficient] using
    spatialSiteApprox_coefficient_sum A B m f b r hindex hf

theorem vectorSpatialSiteExpansion {D I J : Type*}
    [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I] [Fintype J]
    (A : Matrix (Unit ⊕ I) (Unit ⊕ I) ℤ) (B : D → Matrix (Unit ⊕ I) J ℤ)
    (m : ℕ) [NeZero m] (f : D → ((Unit ⊕ I) → ℝ) → ℝ) (H : D → ℝ)
    (b r : ℝ) (v : D → (Unit ⊕ I) → ℤ) :
    (∏ d, spatialSiteApprox A (B d) m (f d) (H d) b r (v d)) =
      ∑ t : D → SpatialSiteLabel I m b r,
        (∏ d, spatialSiteCoefficient A (B d) m (f d) b r (t d)) *
          ∏ i, vectorResidueSiteWeight b r H (fun d => (t d).1 i) (fun d => (t d).2 i)
            (fun d => spatialStar (v d) i) := by
  simp_rw [spatialSiteApprox_sum]
  exact siteFactorTensor_identity _ _ _

theorem vectorSpatialSiteCoefficient_sum_bound {D I J : Type*}
    [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I] [Fintype J]
    (A : Matrix (Unit ⊕ I) (Unit ⊕ I) ℤ) (B : D → Matrix (Unit ⊕ I) J ℤ)
    (m : ℕ) [NeZero m] (f : D → ((Unit ⊕ I) → ℝ) → ℝ) (b r : ℝ) {G C : ℝ}
    (hindex : ∀ d, ((pivotFullImage A (B d)).toAddSubgroup.index : ℝ) ≤ G)
    (hf : ∀ d y, |f d y| ≤ C) :
    (∑ t : D → SpatialSiteLabel I m b r,
      ‖∏ d, spatialSiteCoefficient A (B d) m (f d) b r (t d)‖) ≤
      ((m : ℝ)^Fintype.card (Unit ⊕ I) * (intervalSiteCount b r : ℝ)^Fintype.card (Unit ⊕ I) *
        (G*C))^Fintype.card D := by
  have h := siteFactorTensor_coefficient_bound
    (fun d => spatialSiteCoefficient A (B d) m (f d) b r) _
    (fun d => spatialSiteCoefficient_sum_bound A (B d) m (f d) b r (hindex d) (hf d))
  simpa only [Finset.prod_const, Finset.card_univ] using h

theorem vectorSpatialSiteLabel_card {D I : Type*} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
    (m : ℕ) [NeZero m] (b r : ℝ) :
    Fintype.card (D → SpatialSiteLabel I m b r) =
      (m^Fintype.card (Unit ⊕ I) * (intervalSiteCount b r)^Fintype.card (Unit ⊕ I))^Fintype.card D := by
  classical
  simp only [SpatialSiteLabel, Fintype.card_fun, Fintype.card_prod, ZMod.card, Fintype.card_fin]

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

theorem spatialSiteTerm_zero_outside {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix (Unit ⊕ I) (Unit ⊕ I) ℤ) (B : Matrix (Unit ⊕ I) J ℤ)
    (m : ℕ) (f : ((Unit ⊕ I) → ℝ) → ℝ) (H b r a : ℝ) (hr : 0 < r)
    (hsupport : ∀ v, (∃ i, a < |spatialStar v i|) → f v = 0)
    (t : SpatialSiteLabel I m b r) (v : (Unit ⊕ I) → ℤ)
    (hv : ∃ i, a + 2 * r < |((spatialStar v i : ℤ) : ℝ) / H|) :
    spatialSiteCoefficient A B m f b r t *
      (∏ i, (residueIntervalSiteWeight b r H (t.1 i) (t.2 i) (spatialStar v i) : ℂ)) = 0 := by
  by_cases hc : spatialSiteCoefficient A B m f b r t = 0
  · rw [hc, zero_mul]
  by_cases hw : (∏ i, (residueIntervalSiteWeight b r H (t.1 i) (t.2 i) (spatialStar v i) : ℂ)) = 0
  · rw [hw, mul_zero]
  obtain ⟨i, hi⟩ := hv
  have hwi := (Finset.prod_ne_zero_iff.mp hw) i (Finset.mem_univ i)
  have hreal : residueIntervalSiteWeight b r H (t.1 i) (t.2 i) (spatialStar v i) ≠ 0 := by
    exact_mod_cast hwi
  have hweight : intervalSiteWeight b r (t.2 i) ((spatialStar v i : ℤ) / H) ≠ 0 :=
    (mul_ne_zero_iff.mp hreal).2
  have hnear := intervalSiteWeight_near b r (t.2 i) ((spatialStar v i : ℤ) / H)
    (lt_of_le_of_ne (intervalSiteWeight_range b hr _ _).1 hweight.symm)
  have hcenter : a < |intervalSiteCenter b r (t.2 i)| := by
    rw [Real.dist_eq] at hnear
    have ht := abs_add_le (((spatialStar v i : ℤ) : ℝ) / H - intervalSiteCenter b r (t.2 i))
      (intervalSiteCenter b r (t.2 i))
    rw [sub_add_cancel] at ht
    linarith only [hi, hnear, ht]
  have hz : spatialStarDensity f (fun j => intervalSiteCenter b r (t.2 j)) = 0 := by
    unfold spatialStarDensity
    rw [hsupport _ (by simpa only [spatialStar_unstar] using (show ∃ j, a < |intervalSiteCenter b r (t.2 j)| from ⟨i, hcenter⟩))]
    rfl
  exact (hc (by simp only [spatialSiteCoefficient, hz, mul_zero])).elim

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

theorem vectorSpatialSiteApprox_error {D I J : Type*}
    [Fintype D] [Fintype I] [DecidableEq I] [Fintype J]
    (A : Matrix (Unit ⊕ I) (Unit ⊕ I) ℤ) (B : D → Matrix (Unit ⊕ I) J ℤ)
    (m : ℕ) [NeZero m]
    (hp : ∀ d, integerScalarLattice (Unit ⊕ I) (m : ℤ) ≤ pivotFullImage A (B d))
    (f : D → ((Unit ⊕ I) → ℝ) → ℝ) {K : ℝ≥0} (hf : ∀ d, LipschitzWith K (f d))
    (H : D → ℝ) (mass : D → ((Unit ⊕ I) → ℤ) → ℝ)
    {G C E b r : ℝ} (hG : 0 ≤ G) (hC : 0 ≤ C) (hE : 0 ≤ E) (hb : 0 < b) (hr : 0 < r)
    (hi : ∀ d, ((pivotFullImage A (B d)).toAddSubgroup.index : ℝ) ≤ G)
    (hcap : ∀ d y, |f d y| ≤ C)
    (hmass : ∀ d v, |mass d v - maskedIntegerImageDensity A (B d) (fun _ => H d) (f d) v| ≤ E)
    (v : D → (Unit ⊕ I) → ℤ)
    (hv : ∀ d i, |((spatialStar (v d) i : ℤ) : ℝ) / H d| ≤ b) :
    ‖((∏ d, mass d (v d) : ℝ) : ℂ) -
      ∏ d, spatialSiteApprox A (B d) m (f d) (H d) b r (v d)‖ ≤
      Fintype.card D * (E + 4*G*K*r) * (1 + G*C + E)^Fintype.card D := by
  have hGC := mul_nonneg hG hC
  have hcapmass (d : D) : ‖(mass d (v d) : ℂ)‖ ≤ 1 + G*C + E := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hw := maskedIntegerImageDensity_abs_le A (B d) (fun _ => H d) (f d) hC (hi d) (hcap d) (v d)
    have ht := abs_add_le
      (mass d (v d) - maskedIntegerImageDensity A (B d) (fun _ => H d) (f d) (v d))
      (maskedIntegerImageDensity A (B d) (fun _ => H d) (f d) (v d))
    rw [sub_add_cancel] at ht
    linarith [hmass d (v d)]
  have hdiff (d : D) : ‖(mass d (v d) : ℂ) -
      spatialSiteApprox A (B d) m (f d) (H d) b r (v d)‖ ≤ E + 4*G*K*r := by
    have h₁ : ‖(mass d (v d) : ℂ) -
        (maskedIntegerImageDensity A (B d) (fun _ => H d) (f d) (v d) : ℂ)‖ ≤ E := by
      simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hmass d (v d)
    have h₂ := spatialSiteApprox_error A (B d) m (hp d) (f d) (hf d) (hi d) hb hr (H d) (v d) (hv d)
    apply le_trans _ (add_le_add h₁ h₂)
    simp only [← dist_eq_norm]
    exact dist_triangle _ _ _
  have h := norm_finset_prod_sub_prod_le Finset.univ
    (fun d => (mass d (v d) : ℂ))
    (fun d => spatialSiteApprox A (B d) m (f d) (H d) b r (v d))
    (show 1 ≤ 1 + G*C + E by linarith) (show 0 ≤ E + 4*G*K*r by positivity)
    (fun d _ => hcapmass d)
    (fun d _ => (spatialSiteApprox_norm_le A (B d) m (f d) (H d) hb hr
      (hi d) (hcap d) (v d) (hv d)).trans (by linarith)) (fun d _ => hdiff d)
  simpa only [Complex.ofReal_prod, Finset.card_univ] using h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

theorem spatialSiteApprox_remesh {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (A : Matrix (Unit ⊕ I) (Unit ⊕ I) ℤ) (B : Matrix (Unit ⊕ I) J ℤ)
    (m : ℕ) [NeZero m]
    (hp : integerScalarLattice (Unit ⊕ I) (m : ℤ) ≤ pivotFullImage A B)
    (f : ((Unit ⊕ I) → ℝ) → ℝ) {K : ℝ≥0} (hf : LipschitzWith K f)
    (H : ℝ) {G b r r' : ℝ}
    (hi : ((pivotFullImage A B).toAddSubgroup.index : ℝ) ≤ G)
    (hb : 0 < b) (hr : 0 < r) (hr' : 0 < r')
    (v : (Unit ⊕ I) → ℤ) (hv : ∀ i, |((spatialStar v i : ℤ) : ℝ) / H| ≤ b) :
    ‖spatialSiteApprox A B m f H b r v - spatialSiteApprox A B m f H b r' v‖ ≤
      4 * G * K * (r + r') := by
  have he := spatialSiteApprox_error A B m hp f hf hi hb hr H v hv
  have he' := spatialSiteApprox_error A B m hp f hf hi hb hr' H v hv
  calc
    _ ≤ ‖spatialSiteApprox A B m f H b r v -
          (maskedIntegerImageDensity A B (fun _ => H) f v : ℂ)‖ +
        ‖(maskedIntegerImageDensity A B (fun _ => H) f v : ℂ) -
          spatialSiteApprox A B m f H b r' v‖ := by
      simp only [← dist_eq_norm]
      exact dist_triangle _ _ _
    _ ≤ 4 * G * K * r + 4 * G * K * r' := by
      rw [norm_sub_rev (spatialSiteApprox A B m f H b r v)]
      exact add_le_add he he'
    _ = _ := by ring

theorem vectorSpatialSiteApprox_remesh {X I J : Type*}
    [Fintype X] [Fintype I] [DecidableEq I] [Fintype J]
    (A : Matrix (Unit ⊕ I) (Unit ⊕ I) ℤ) (B : X → Matrix (Unit ⊕ I) J ℤ)
    (m : ℕ) [NeZero m]
    (hp : ∀ x, integerScalarLattice (Unit ⊕ I) (m : ℤ) ≤ pivotFullImage A (B x))
    (f : X → ((Unit ⊕ I) → ℝ) → ℝ) {K : ℝ≥0} (hf : ∀ x, LipschitzWith K (f x))
    (H : X → ℝ) {G C b r r' : ℝ} (hG : 0 ≤ G) (hC : 0 ≤ C)
    (hi : ∀ x, ((pivotFullImage A (B x)).toAddSubgroup.index : ℝ) ≤ G)
    (hcap : ∀ x y, |f x y| ≤ C) (hb : 0 < b) (hr : 0 < r) (hr' : 0 < r')
    (v : X → (Unit ⊕ I) → ℤ)
    (hv : ∀ x i, |((spatialStar (v x) i : ℤ) : ℝ) / H x| ≤ b) :
    ‖(∏ x, spatialSiteApprox A (B x) m (f x) (H x) b r (v x)) -
      ∏ x, spatialSiteApprox A (B x) m (f x) (H x) b r' (v x)‖ ≤
      Fintype.card X * (4 * G * K * (r + r')) * (1 + G * C)^Fintype.card X := by
  have hGC := mul_nonneg hG hC
  have h := norm_finset_prod_sub_prod_le Finset.univ
    (fun x => spatialSiteApprox A (B x) m (f x) (H x) b r (v x))
    (fun x => spatialSiteApprox A (B x) m (f x) (H x) b r' (v x))
    (show 1 ≤ 1 + G * C by linarith)
    (show 0 ≤ 4 * G * K * (r + r') by positivity)
    (fun x _ => (spatialSiteApprox_norm_le A (B x) m (f x) (H x) hb hr
      (hi x) (hcap x) (v x) (hv x)).trans (by linarith))
    (fun x _ => (spatialSiteApprox_norm_le A (B x) m (f x) (H x) hb hr'
      (hi x) (hcap x) (v x) (hv x)).trans (by linarith))
    (fun x _ => spatialSiteApprox_remesh A (B x) m (hp x) (f x) (hf x) (H x)
      (hi x) hb hr hr' (v x) (hv x))
  simpa only [Finset.card_univ] using h

theorem weightedSpatialSiteApprox_remesh {X I J : Type*}
    [Fintype X] [Fintype I] [DecidableEq I] [Fintype J]
    (A : Matrix (Unit ⊕ I) (Unit ⊕ I) ℤ) (B : X → Matrix (Unit ⊕ I) J ℤ)
    (m : ℕ) [NeZero m]
    (hp : ∀ x, integerScalarLattice (Unit ⊕ I) (m : ℤ) ≤ pivotFullImage A (B x))
    (f : X → ((Unit ⊕ I) → ℝ) → ℝ) {K : ℝ≥0} (hf : ∀ x, LipschitzWith K (f x))
    (H : X → ℝ) {G C b r r' : ℝ} (hG : 0 ≤ G) (hC : 0 ≤ C)
    (hi : ∀ x, ((pivotFullImage A (B x)).toAddSubgroup.index : ℝ) ≤ G)
    (hcap : ∀ x y, |f x y| ≤ C) (hb : 0 < b) (hr : 0 < r) (hr' : 0 < r')
    (window : Finset (X → (Unit ⊕ I) → ℤ))
    (weight : (X → (Unit ⊕ I) → ℤ) → ℝ)
    (test : (X → (Unit ⊕ I) → ℤ) → ℂ)
    (hweight : ∀ v ∈ window, 0 ≤ weight v) (htest : ∀ v ∈ window, ‖test v‖ ≤ 1)
    (hwindow : ∀ v ∈ window, ∀ x i, |((spatialStar (v x) i : ℤ) : ℝ) / H x| ≤ b) :
    ‖(𝔼 v ∈ window, (weight v : ℂ) *
        (∏ x, spatialSiteApprox A (B x) m (f x) (H x) b r (v x)) * test v) -
      (𝔼 v ∈ window, (weight v : ℂ) *
        (∏ x, spatialSiteApprox A (B x) m (f x) (H x) b r' (v x)) * test v)‖ ≤
      (Fintype.card X * (4 * G * K * (r + r')) * (1 + G * C)^Fintype.card X) *
        (𝔼 v ∈ window, weight v) := by
  apply norm_weighted_complex_mean_sub_le window weight _ _ test hweight htest
  intro v hv
  exact vectorSpatialSiteApprox_remesh A B m hp f hf H hG hC hi hcap hb hr hr' v (hwindow v hv)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

theorem spatialSiteApprox_shift {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (A : Matrix (Unit ⊕ I) (Unit ⊕ I) ℤ) (B : Matrix (Unit ⊕ I) J ℤ)
    (m : ℕ) [NeZero m]
    (hp : integerScalarLattice (Unit ⊕ I) (m : ℤ) ≤ pivotFullImage A B)
    (f : ((Unit ⊕ I) → ℝ) → ℝ) {K : ℝ≥0} (hf : LipschitzWith K f)
    (H : ℝ) {G b r ε : ℝ}
    (hi : ((pivotFullImage A B).toAddSubgroup.index : ℝ) ≤ G)
    (hb : 0 < b) (hr : 0 < r)
    (v s : (Unit ⊕ I) → ℤ) (hs : s ∈ pivotFullImage A B)
    (hsize : ‖fun i => (s i : ℝ) / H‖ ≤ ε)
    (hv : ∀ i, |((spatialStar v i : ℤ) : ℝ) / H| ≤ b)
    (hvs : ∀ i, |((spatialStar (v + s) i : ℤ) : ℝ) / H| ≤ b) :
    ‖spatialSiteApprox A B m f H b r (v + s) - spatialSiteApprox A B m f H b r v‖ ≤
      G * K * (8 * r + ε) := by
  have hG : 0 ≤ G := (Nat.cast_nonneg _).trans hi
  have hleft := spatialSiteApprox_error A B m hp f hf hi hb hr H (v + s) hvs
  have hright := spatialSiteApprox_error A B m hp f hf hi hb hr H v hv
  have hmove := (maskedIntegerImageDensity_shift_error A B (fun _ => H) f hf s hs hi v).trans
    (mul_le_mul_of_nonneg_left hsize (mul_nonneg hG K.coe_nonneg))
  let density := fun w => (maskedIntegerImageDensity A B (fun _ => H) f w : ℂ)
  have hmiddle : ‖density (v + s) - density v‖ ≤ G * K * ε := by
    simpa only [density, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hmove
  calc
    _ ≤ ‖spatialSiteApprox A B m f H b r (v + s) - density (v + s)‖ +
        ‖density (v + s) - spatialSiteApprox A B m f H b r v‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 4 * G * K * r + (G * K * ε + 4 * G * K * r) := by
      apply add_le_add
      · rw [norm_sub_rev]
        exact hleft
      · exact (norm_sub_le_norm_sub_add_norm_sub _ (density v) _).trans
          (add_le_add hmiddle hright)
    _ = _ := by ring

theorem vectorSpatialSiteApprox_shift {X I J : Type*}
    [Fintype X] [Fintype I] [DecidableEq I] [Fintype J]
    (A : Matrix (Unit ⊕ I) (Unit ⊕ I) ℤ) (B : X → Matrix (Unit ⊕ I) J ℤ)
    (m : ℕ) [NeZero m]
    (hp : ∀ x, integerScalarLattice (Unit ⊕ I) (m : ℤ) ≤ pivotFullImage A (B x))
    (f : X → ((Unit ⊕ I) → ℝ) → ℝ) {K : ℝ≥0} (hf : ∀ x, LipschitzWith K (f x))
    (H : X → ℝ) {G C b r ε : ℝ} (hG : 0 ≤ G) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hi : ∀ x, ((pivotFullImage A (B x)).toAddSubgroup.index : ℝ) ≤ G)
    (hcap : ∀ x y, |f x y| ≤ C) (hb : 0 < b) (hr : 0 < r)
    (v s : X → (Unit ⊕ I) → ℤ)
    (hs : ∀ x, s x ∈ pivotFullImage A (B x))
    (hsize : ∀ x, ‖fun i => (s x i : ℝ) / H x‖ ≤ ε)
    (hv : ∀ x i, |((spatialStar (v x) i : ℤ) : ℝ) / H x| ≤ b)
    (hvs : ∀ x i, |((spatialStar (v x + s x) i : ℤ) : ℝ) / H x| ≤ b) :
    ‖(∏ x, spatialSiteApprox A (B x) m (f x) (H x) b r (v x + s x)) -
      ∏ x, spatialSiteApprox A (B x) m (f x) (H x) b r (v x)‖ ≤
      Fintype.card X * (G * K * (8 * r + ε)) * (1 + G * C)^Fintype.card X := by
  have hGC := mul_nonneg hG hC
  have h := norm_finset_prod_sub_prod_le Finset.univ
    (fun x => spatialSiteApprox A (B x) m (f x) (H x) b r (v x + s x))
    (fun x => spatialSiteApprox A (B x) m (f x) (H x) b r (v x))
    (show 1 ≤ 1 + G * C by linarith)
    (show 0 ≤ G * K * (8 * r + ε) by positivity)
    (fun x _ => (spatialSiteApprox_norm_le A (B x) m (f x) (H x) hb hr
      (hi x) (hcap x) (v x + s x) (hvs x)).trans (by linarith))
    (fun x _ => (spatialSiteApprox_norm_le A (B x) m (f x) (H x) hb hr
      (hi x) (hcap x) (v x) (hv x)).trans (by linarith))
    (fun x _ => spatialSiteApprox_shift A (B x) m (hp x) (f x) (hf x) (H x)
      (hi x) hb hr (v x) (s x) (hs x) (hsize x) (hv x) (hvs x))
  simpa only [Finset.card_univ] using h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.SpatialSiteResidueIdentity
noncomputable section
namespace OAI

section

namespace Erdos3

theorem spatialSiteApprox_eq_residue {I J N : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [Fintype N]
    (A : Matrix (Unit ⊕ I) (Unit ⊕ I) ℤ) (B : Matrix (Unit ⊕ I) J ℤ)
    (C : Matrix (Unit ⊕ I) N ℤ) (m : ℕ) [NeZero m]
    (hp : integerScalarLattice (Unit ⊕ I) (m : ℤ) ≤ pivotFullImage A B)
    (f : ((Unit ⊕ I) → ℝ) → ℝ) (H b r : ℝ) :
    spatialSiteApprox A (Matrix.fromCols B C) m f H b r =
      spatialSiteApprox A (Matrix.fromCols B (liftResidueMatrix (integerResidueMatrix C m))) m f H b r := by
  funext v
  unfold spatialSiteApprox
  rw [pivotFullImage_eq_of_kernel_residues A B C _ m hp (by rw [liftResidueMatrix_residue])]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.VectorSiteBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem siteTermCount (S : Type*) [Fintype S] [DecidableEq S] (m n : ℕ) [NeZero m] :
    Fintype.card ((S → ZMod m) × (S → Fin n)) = m^Fintype.card S * n^Fintype.card S := by
  simp

theorem spatialSiteRadius_inverse_le_exp {G K ε P : ℝ}
    (hG0 : 0 ≤ G) (hK0 : 0 ≤ K) (hε : 0 < ε) (hP : 0 ≤ P)
    (hG : G ≤ Real.exp P) (hK : K ≤ Real.exp P) (hεi : 1 / ε ≤ Real.exp P) :
    1 / spatialSiteRadius G K ε ≤ Real.exp (3 * P + 16) := by
  have he : 1 ≤ Real.exp P := Real.one_le_exp_iff.mpr hP
  have hG' : 1 + G ≤ 2 * Real.exp P := by linarith
  have hK' : 1 + K ≤ 2 * Real.exp P := by linarith
  have he3 : Real.exp P * Real.exp P * Real.exp P = Real.exp (3 * P) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    _ = 4 * (1 + G) * (1 + K) * (1 / ε) := by unfold spatialSiteRadius; field_simp
    _ ≤ 4 * (2 * Real.exp P) * (2 * Real.exp P) * Real.exp P := by gcongr
    _ = 16 * (Real.exp P * Real.exp P * Real.exp P) := by ring
    _ = 16 * Real.exp (3 * P) := by rw [he3]
    _ ≤ Real.exp 16 * Real.exp (3 * P) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      linarith [Real.add_one_le_exp (16 : ℝ)]
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem intervalSiteCount_bound {B r : ℝ} (hB : 0 ≤ B) (hr : 0 < r) :
    (intervalSiteCount B r : ℝ) ≤ 2 * B / r + 3 := by
  have h := (Nat.ceil_lt_add_one (show 0 ≤ 2 * B / r by positivity)).le
  simp only [intervalSiteCount, boxCoverMeshCount, NNReal.coe_one, mul_one, Nat.cast_add, Nat.cast_one]
  linarith

theorem intervalSiteCount_le_exp {B r P : ℝ} (hB0 : 0 ≤ B) (hr : 0 < r) (hP : 0 ≤ P)
    (hB : B ≤ Real.exp P) (hri : 1 / r ≤ Real.exp P) :
    (intervalSiteCount B r : ℝ) ≤ Real.exp (2 * P + 4) := by
  have he : 1 ≤ Real.exp (2 * P) := Real.one_le_exp_iff.mpr (by positivity)
  have hb : 2 * B / r ≤ 2 * Real.exp (2 * P) := by
    calc
      _ = 2 * B * (1 / r) := by ring
      _ ≤ 2 * Real.exp P * Real.exp P := by gcongr
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  calc
    _ ≤ 2 * B / r + 3 := intervalSiteCount_bound hB0 hr
    _ ≤ 5 * Real.exp (2 * P) := by linarith
    _ ≤ Real.exp 4 * Real.exp (2 * P) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      linarith [Real.add_one_le_exp (4 : ℝ)]
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem intervalSiteLipschitz_le_exp {B r P : ℝ} (hB0 : 0 ≤ B) (hr : 0 < r) (hP : 0 ≤ P)
    (hB : B ≤ Real.exp P) (hri : 1 / r ≤ Real.exp P) :
    (2 * (intervalSiteCount B r : ℝ) + 1) / r ≤ Real.exp (3 * P + 6) := by
  have hn := intervalSiteCount_le_exp hB0 hr hP hB hri
  have he : 1 ≤ Real.exp (2 * P + 4) := Real.one_le_exp_iff.mpr (by positivity)
  have hnum : 2 * (intervalSiteCount B r : ℝ) + 1 ≤ 3 * Real.exp (2 * P + 4) := by linarith
  calc
    _ = (2 * (intervalSiteCount B r : ℝ) + 1) * (1 / r) := by ring
    _ ≤ (3 * Real.exp (2 * P + 4)) * Real.exp P := by gcongr
    _ = 3 * Real.exp (3 * P + 4) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ Real.exp 2 * Real.exp (3 * P + 4) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      linarith [Real.add_one_le_exp (2 : ℝ)]
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem siteCoefficientAllowance_le_exp (n : ℕ) {m M G C P : ℝ}
    (hm0 : 0 ≤ m) (hM0 : 0 ≤ M) (hG0 : 0 ≤ G) (hC0 : 0 ≤ C)
    (hm : m ≤ Real.exp P) (hM : M ≤ Real.exp (2 * P + 4))
    (hG : G ≤ Real.exp P) (hC : C ≤ Real.exp P) :
    m^n * M^n * (G * C) ≤ Real.exp ((3 * P + 4) * n + 2 * P) := by
  calc
    _ ≤ (Real.exp P)^n * (Real.exp (2 * P + 4))^n * (Real.exp P * Real.exp P) := by gcongr
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical

theorem exists_grouped_site_approximation {S D : Type*} [Fintype S] [Fintype D]
    [DecidableEq S] [DecidableEq D]
    (F : (S → D → ℝ) → ℂ) (A K : ℝ≥0) (hA : ∀ x, ‖F x‖ ≤ A)
    (hK : LipschitzWith K F) {B ε P : ℝ} (hB : 0 < B) (hε : 0 < ε) (hP : 0 ≤ P)
    (hBP : B ≤ Real.exp P) (hAP : (A : ℝ) ≤ Real.exp P) (hKP : (K : ℝ) ≤ Real.exp P)
    (hεP : ε⁻¹ ≤ Real.exp P) :
    ∃ n : ℕ, (n : ℝ) ≤ Real.exp (4*P+8) ∧
      ∃ (c : (S × D → Fin n) → ℂ) (f : (S × D → Fin n) → S → (D → ℝ) → ℂ),
        (∑ k, ‖c k‖) ≤ Real.exp ((Fintype.card S*Fintype.card D : ℕ)*(4*P+8)+P) ∧
        (∀ k s x, ‖f k s x‖ ≤ 1) ∧
        (∀ k s, LipschitzWith ⟨Real.exp (Fintype.card D+6*P+12), Real.exp_nonneg _⟩ (f k s)) ∧
        ∀ x : S → D → ℝ, (∀ s d, |x s d| ≤ B) →
          ‖F x-∑ k, c k*∏ s, f k s (x s)‖ ≤ ε := by
  let r := regularizationRadius K ε
  have hs := regularizationRadius_spec K.coe_nonneg hε
  have hr : 0 < r := hs.1
  have hi : r⁻¹ ≤ Real.exp (2*P+2) :=
    regularizationRadius_inverse_le_exp K.coe_nonneg hε hP hKP hεP
  have hP' : 0 ≤ 2*P+2 := by positivity
  have hPP' : P ≤ 2*P+2 := by linarith
  have hB' : B ≤ Real.exp (2*P+2) := hBP.trans (Real.exp_le_exp.mpr hPP')
  have hn : (intervalSiteCount B r : ℝ) ≤ Real.exp (4*P+8) := by
    have hb := intervalSiteCount_le_exp hB.le hr hP' hB' (by simpa only [one_div] using hi)
    have he : 2*(2*P+2)+4 = 4*P+8 := by ring
    simpa only [he] using hb
  have hf : (Fintype.card D : ℝ)*((2*(intervalSiteCount B r : ℝ)+1)/r) ≤
      Real.exp (Fintype.card D+6*P+12) := by
    have hb := intervalSiteLipschitz_le_exp hB.le hr hP' hB' (by simpa only [one_div] using hi)
    have hd : (Fintype.card D : ℝ) ≤ Real.exp (Fintype.card D : ℝ) := by
      linarith [Real.add_one_le_exp (Fintype.card D : ℝ)]
    calc
      _ ≤ Real.exp (Fintype.card D : ℝ)*Real.exp (3*(2*P+2)+6) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  refine ⟨intervalSiteCount B r, hn, groupedSiteCoefficient B r F, groupedSiteFactor B r, ?_,
    (fun k s x => groupedSiteFactor_bound B hr k s x), ?_, ?_⟩
  · apply (groupedSiteCoefficient_sum B r F hA).trans
    calc
      _ ≤ (Real.exp (4*P+8))^(Fintype.card S*Fintype.card D)*Real.exp P := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]
  · intro k s
    have hl := groupedSiteFactor_lipschitz B (r := ⟨r, hr.le⟩) hr k s
    apply hl.weaken
    exact_mod_cast hf
  · intro x hx
    apply (groupedSiteApprox_error hB hr F hK x hx).trans
    have hs' : (K : ℝ)*r ≤ ε/2 := hs.2.2
    nlinarith

end Erdos3

end

section

namespace Erdos3

noncomputable def vectorSpatialAccuracy (d : ℕ) (A ε : ℝ) : ℝ :=
  ε / (2 * (d + 1) * A^d)

theorem vectorSpatialAccuracy_pos (d : ℕ) {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    0 < vectorSpatialAccuracy d A ε := by unfold vectorSpatialAccuracy; positivity

theorem vectorSpatialAccuracy_le (d : ℕ) {A ε : ℝ} (hA : 1 ≤ A) (hε : 0 ≤ ε) :
    vectorSpatialAccuracy d A ε ≤ ε := by
  have hp : 1 ≤ A^d := one_le_pow₀ hA
  have hd : (1 : ℝ) ≤ 2 * (d + 1) * A^d := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
  exact div_le_self hε hd

theorem vectorSpatialAccuracy_error (d : ℕ) {A ε : ℝ} (hA : 0 < A) (hε : 0 ≤ ε) :
    2 * d * vectorSpatialAccuracy d A ε * A^d ≤ ε := by
  have hd : 0 < 2 * (d + 1 : ℝ) * A^d := by positivity
  unfold vectorSpatialAccuracy
  calc
    _ = ε * (2 * d * A^d) / (2 * (d + 1) * A^d) := by ring
    _ ≤ ε := (div_le_iff₀ hd).mpr (by nlinarith [pow_pos hA d])

theorem vectorSpatialSiteError_le (d : ℕ) {G C K E ε : ℝ}
    (hG : 0 ≤ G) (hC : 0 ≤ C) (hK : 0 ≤ K) (hE : 0 ≤ E)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hsmall : E ≤ vectorSpatialAccuracy d (2 + G*C) ε) :
    d * (E + 4*G*K*spatialSiteRadius G K (vectorSpatialAccuracy d (2 + G*C) ε)) *
      (1 + G*C + E)^d ≤ ε := by
  have hGC := mul_nonneg hG hC
  have hA : 1 ≤ 2 + G*C := by linarith
  have hδ := vectorSpatialAccuracy_pos d (by linarith : 0 < 2 + G*C) hε
  have hE1 := hsmall.trans ((vectorSpatialAccuracy_le d hA hε.le).trans hε1)
  have hr := spatialSiteRadius_error hG hK hδ.le
  have hp : (1 + G*C + E)^d ≤ (2 + G*C)^d :=
    pow_le_pow_left₀ (by positivity) (by linarith) d
  calc
    _ ≤ (d * (2 * vectorSpatialAccuracy d (2 + G*C) ε)) * (2 + G*C)^d := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg d)
      · exact hp
      · positivity
      · positivity
    _ = 2 * d * vectorSpatialAccuracy d (2 + G*C) ε * (2 + G*C)^d := by ring
    _ ≤ ε := vectorSpatialAccuracy_error d (by positivity) hε.le

theorem vectorSpatialAccuracy_inverse_le_exp (d : ℕ) {A ε P : ℝ}
    (hA : 0 < A) (hε : 0 < ε) (hAP : A ≤ Real.exp P) (hεP : ε⁻¹ ≤ Real.exp P) :
    (vectorSpatialAccuracy d A ε)⁻¹ ≤ Real.exp ((d + 1) * P + d + 1) := by
  have hd : (d : ℝ) + 1 ≤ Real.exp d := Real.add_one_le_exp (d : ℝ)
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hn : 2 * (d + 1 : ℝ) ≤ Real.exp (d + 1) := by
    calc
      _ ≤ Real.exp 1 * Real.exp d := mul_le_mul htwo hd (by positivity) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  calc
    _ = (2 * (d + 1) * A^d) * ε⁻¹ := by simp only [vectorSpatialAccuracy, inv_div]; ring
    _ ≤ (Real.exp (d + 1) * (Real.exp P)^d) * Real.exp P := by
      exact mul_le_mul (mul_le_mul hn (pow_le_pow_left₀ hA.le hAP d) (by positivity)
        (Real.exp_pos _).le) hεP (by positivity) (by positivity)
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

theorem vectorSiteAllowance_le_exp (d : ℕ) {A P : ℝ} (hA : 0 ≤ A) (hAP : A ≤ Real.exp P) :
    A^d ≤ Real.exp (d * P) := by
  simpa only [Real.exp_nat_mul] using pow_le_pow_left₀ hA hAP d

theorem vectorSiteLipschitz_le_exp (d : ℕ) {K P : ℝ} (hK : 0 ≤ K) (hKP : K ≤ Real.exp P) :
    d * K ≤ Real.exp (P + d) := by
  have hd : (d : ℝ) ≤ Real.exp d := le_trans (by linarith) (Real.add_one_le_exp (d : ℝ))
  calc
    _ ≤ Real.exp d * Real.exp P := mul_le_mul hd hKP hK (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, add_comm]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.PrincipalSpatialSiteComparison
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Matrix

theorem rootDifferenceMatrix_vertex {I J : Type*} [Fintype J]
    (root : J → ℤ) (D : Matrix I J ℤ) (a : ℤ) (v : J → ℤ) (t : Finset I) :
    a + ∑ j, integerAffineCube root D t j * v j =
      (rootDifferenceMatrix root D *ᵥ Sum.elim (fun _ : Unit => a) v) (Sum.inl ()) +
        ∑ i ∈ t, (rootDifferenceMatrix root D *ᵥ Sum.elim (fun _ : Unit => a) v) (Sum.inr i) := by
  rw [rootDifferenceMatrix_mulVec]
  have hs : (∑ j, ∑ i ∈ t, D i j * v j) = ∑ i ∈ t, ∑ j, D i j * v j := Finset.sum_comm
  simp only [integerAffineCube, add_mul, Finset.sum_add_distrib, Finset.sum_mul,
    Sum.elim_inl, Sum.elim_inr, Matrix.mulVec, dotProduct]
  rw [hs]
  ring

theorem integerAffineCube_shifted_scalar {I J : Type*} [Fintype I] {L : ℕ}
    (x : J → IntegerScalarCubeBox I L) (c : J → ℤ) (t : Finset I) :
    integerAffineCube (fun j => c j + (x j none : ℤ)) (scalarCubeDifferenceMatrix x) t =
      fun j => c j + integerScalarCubeValue (fun i => (x j i : ℤ)) t := by
  funext j
  change (c j + (x j none : ℤ)) + ∑ i ∈ t, (x j (some i) : ℤ) =
    c j + ((x j none : ℤ) + ∑ i ∈ t, (x j (some i) : ℤ))
  ring

theorem scalarCubeWindow_root_bound {I : Type*} [Fintype I] {L K : ℕ}
    (m : Option I → ℕ) (r : ∀ i, ZMod (m i)) (x : IntegerScalarCubeBox I L) (c : ℤ)
    (hc : 0 ≤ c) (hcK : c + K ≤ L) (hx : x ∈ scalarCubeWindowResidueSet I L K m r) :
    |c + (x none : ℤ)| ≤ (L : ℤ) := by
  have h := ((mem_scalarCubeWindowResidueSet L K m r x).mp hx).1 ∅
  simp only [integerScalarCubeValue, Finset.sum_empty, add_zero] at h
  apply abs_le.mpr
  constructor <;> omega

theorem affineScalarCubeWindowWeights_root_bound {I : Type*} [Fintype I] [DecidableEq I]
    (L K M D : ℕ) (c : ℤ) (hL : 0 < L) (hKL : K ≤ L) (hDK : L ≤ D * K)
    (m : Option I → ℕ) (r : ∀ i, ZMod (m i)) (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M)
    (hsize : (Fintype.card I + 1) * M ≤ K) (x : IntegerScalarCubeBox I L)
    (hc : 0 ≤ c) (hcK : c + K ≤ L)
    (hx : (affineScalarCubeWindowWeights I L K M D c hL hKL hDK m r hm hmM hsize).weight x ≠ 0) :
    |c + (x none : ℤ)| ≤ (L : ℤ) := by
  classical
  apply scalarCubeWindow_root_bound m (shiftScalarCubeResidues c m r) x c hc hcK
  by_contra hnot
  apply hx
  simp only [affineScalarCubeWindowWeights, scalarCubeWindowWeights, FiniteProbabilityWeights.condition,
    hnot, ite_false, zero_div]

end Erdos3

end

section

namespace Erdos3

open scoped Matrix BigOperators

def scalarTupleColumn {I : Type*} (c : ℤ) (x : Option I → ℤ) : (Unit ⊕ I) → ℤ :=
  Sum.elim (fun _ => c + x none) (fun i => x (some i))

def scalarTupleSpatialColumns {I N : Type*} (T : N → ℕ) (c : N → ℤ)
    (x : ∀ j, IntegerScalarCubeBox I (T j)) : Matrix (Unit ⊕ I) N ℤ :=
  tupleColumnMatrix (fun j x => scalarTupleColumn (c j) (fun i => (x i : ℤ))) x

theorem scalarTupleColumn_residue_iff {I : Type*} (c : ℤ) (x : Option I → ℤ)
    (m : ℕ) (r : (Unit ⊕ I) → ZMod m) :
    integerResidueMap (Unit ⊕ I) m (scalarTupleColumn c x) = r ↔
      ((c + x none : ℤ) : ZMod m) = r (.inl ()) ∧
      ∀ i, (x (some i) : ZMod m) = r (.inr i) := by
  constructor
  · intro h
    exact ⟨congrFun h (.inl ()), fun i => congrFun h (.inr i)⟩
  · rintro ⟨hroot, hdiff⟩
    funext i
    cases i with
    | inl i => cases i; exact hroot
    | inr i => exact hdiff i

theorem scalarTupleColumn_bound {I : Type*} {T : ℕ} (c : ℤ)
    (x : IntegerScalarCubeBox I T) (i : Unit ⊕ I) :
    |scalarTupleColumn c (fun k => (x k : ℤ)) i| ≤ |c| + (T : ℤ) := by
  have hx (k : Option I) : |(x k : ℤ)| ≤ (T : ℤ) := by
    have h := Finset.mem_Ico.mp (x k).property
    exact abs_le.mpr ⟨h.1, h.2.le⟩
  cases i with
  | inl i => exact (abs_add_le c (x none)).trans (add_le_add le_rfl (hx none))
  | inr i => exact (hx (some i)).trans (le_add_of_nonneg_left (abs_nonneg c))

theorem scalarTupleSpatialColumns_scaled_bound {I N : Type*}
    (T : N → ℕ) (c : N → ℤ) (Q : N → ℝ) (hQ : ∀ j, 0 ≤ Q j) {ξ H : ℝ}
    (hwidth : ∀ j, ((|c j| : ℤ) + (T j : ℤ) : ℝ) * Q j ≤ ξ * H)
    (x : ∀ j, IntegerScalarCubeBox I (T j)) (i : Unit ⊕ I) (j : N) :
    |(scalarTupleSpatialColumns T c x i j : ℝ)| * Q j ≤ ξ * H := by
  have h : |(scalarTupleSpatialColumns T c x i j : ℝ)| ≤ ((|c j| : ℤ) + (T j : ℤ) : ℝ) := by
    exact_mod_cast scalarTupleColumn_bound (c j) (x j) i
  exact (mul_le_mul_of_nonneg_right h (hQ j)).trans (hwidth j)

theorem scalarTupleSpatialColumns_vertex {I N : Type*} [Fintype I] [Fintype N]
    (T : N → ℕ) (c : N → ℤ) (x : ∀ j, IntegerScalarCubeBox I (T j))
    (v : N → ℤ) (t : Finset I) :
    (scalarTupleSpatialColumns T c x *ᵥ v) (.inl ()) +
        ∑ i ∈ t, (scalarTupleSpatialColumns T c x *ᵥ v) (.inr i) =
      ∑ j, (c j + integerScalarCubeValue (fun i => (x j i : ℤ)) t) * v j := by
  have hs : (∑ i ∈ t, ∑ j, (x j (some i) : ℤ) * v j) =
      ∑ j, ∑ i ∈ t, (x j (some i) : ℤ) * v j := Finset.sum_comm
  simp only [scalarTupleSpatialColumns, tupleColumnMatrix, scalarTupleColumn,
    Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
    integerScalarCubeValue, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  rw [hs]
  ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Matrix

def principalSpatialColumns {D α N : Type*} {B : D → Type*} {h : D → ℕ}
    {L : PrincipalTupleIndex B h → ℕ} (c : N → ℤ) (index : N → PrincipalTupleIndex B h)
    (y : PrincipalIntegerTuples B h α L) : Matrix (Unit ⊕ α) N ℤ :=
  scalarTupleSpatialColumns (fun n => L (index n)) c (fun n => y (index n))

def principalSpatialResidueColumns {D α N : Type*} {B : D → Type*} {h : D → ℕ}
    (m : ℕ) (c : N → ℤ) (index : N → PrincipalTupleIndex B h)
    (r : PrincipalTupleIndex B h → Option α → ZMod m) : Matrix (Unit ⊕ α) N (ZMod m) :=
  fun i n => Sum.elim (fun _ => (c n : ZMod m)+r (index n) none)
    (fun j => r (index n) (some j)) i

theorem principalSpatialColumns_residue {D α N : Type*} {B : D → Type*} {h : D → ℕ}
    {L : PrincipalTupleIndex B h → ℕ} (m : ℕ) (c : N → ℤ) (index : N → PrincipalTupleIndex B h)
    (y : PrincipalIntegerTuples B h α L) :
    integerResidueMatrix (principalSpatialColumns c index y) m =
      principalSpatialResidueColumns m c index (principalResidueLabel m y) := by
  ext i n
  cases i <;> simp [integerResidueMatrix, principalSpatialColumns, scalarTupleSpatialColumns,
    tupleColumnMatrix, scalarTupleColumn, principalSpatialResidueColumns, principalResidueLabel]

theorem principalSpatialColumns_scaled_bound {D α N : Type*} {B : D → Type*} {h : D → ℕ}
    {L : PrincipalTupleIndex B h → ℕ} (c : N → ℤ) (index : N → PrincipalTupleIndex B h)
    (Q : N → ℝ) (hQ : ∀ n, 0 ≤ Q n) {ξ H : ℝ}
    (hwidth : ∀ n, ((|c n| : ℤ)+(L (index n) : ℤ) : ℝ)*Q n ≤ ξ*H)
    (y : PrincipalIntegerTuples B h α L) (i : Unit ⊕ α) (n : N) :
    |(principalSpatialColumns c index y i n : ℝ)| * Q n ≤ ξ*H :=
  scalarTupleSpatialColumns_scaled_bound (fun n => L (index n)) c Q hQ hwidth (fun n => y (index n)) i n

theorem principalSpatialColumns_vertex {D α N : Type*} [Fintype α] [Fintype N]
    {B : D → Type*} {h : D → ℕ} {L : PrincipalTupleIndex B h → ℕ}
    (c : N → ℤ) (index : N → PrincipalTupleIndex B h) (y : PrincipalIntegerTuples B h α L)
    (v : N → ℤ) (t : Finset α) :
    (principalSpatialColumns c index y *ᵥ v) (.inl ()) +
      ∑ i ∈ t, (principalSpatialColumns c index y *ᵥ v) (.inr i) =
      ∑ n, (c n+integerScalarCubeValue (fun i => (y (index n) i : ℤ)) t)*v n :=
  scalarTupleSpatialColumns_vertex (fun n => L (index n)) c (fun n => y (index n)) v t

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem smoothVectorSpatial_site_error {D I J N : Type*}
    [Fintype D] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype N] [DecidableEq N]
    {L B : ℕ} {ρ ξ r : ℝ} (s : I ↪ J) (x : J → IntegerScalarCubeBox I L) (root : J → ℤ)
    (hB : 0 < B) (hL : 0 < L) (hx : GoodScalarKernelTuple s (1 / (B : ℝ)) B x)
    (hroot : ∀ j, |root j| ≤ (L : ℤ)) (m : ℕ) [NeZero m]
    (hp : integerScalarLattice (Unit ⊕ I) (m : ℤ) ≤
      pivotFullImage (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) s)
        (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) s))
    (C : D → Matrix (Unit ⊕ I) N ℤ) (H : D → ℝ) (Q : D → N → ℝ)
    (hH : ∀ d, 0 < H d) (hQ : ∀ d j, 0 < Q d j) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (hC : ∀ d i j, |(C d i j : ℝ)| * Q d j ≤ ξ * H d)
    (hρ : 0 < ρ) (hscale : ∀ d, ρ ≤ H d / L) (hscaleQ : ∀ d j, ρ ≤ Q d j)
    (hlarge : smoothSpatialMeshThreshold I J N L ≤ ρ) (hr : 0 < r)
    (v : D → (Unit ⊕ I) → ℤ)
    (hv : ∀ d i, |((spatialStar (v d) i : ℤ) : ℝ) / H d| ≤ 1) :
    let A := selectedSpatialPivot root (scalarCubeDifferenceMatrix x) s
    let A' := selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) s
    let hA := goodScalarKernelTuple_spatial_det_ne_zero s x root
      (one_div_pos.mpr (by exact_mod_cast hB)) hx
    let f := fun d => smoothSpatialKernelDensity s root (scalarCubeDifferenceMatrix x) hA
      (H d) L (hH d) (by exact_mod_cast hL)
    let G := (m : ℝ)^Fintype.card (Unit ⊕ I)
    let E := smoothSpatialError N s B L ρ ξ
    ‖(((∏ d, ∏ _i : Unit ⊕ I, H d) *
        (smoothVectorSpatialOutputLaw root (scalarCubeDifferenceMatrix x) C H L Q hH
          (by exact_mod_cast hL) hQ v).toReal : ℝ) : ℂ) -
      ∏ d, spatialSiteApprox A (Matrix.fromCols A' (liftResidueMatrix (integerResidueMatrix (C d) m)))
        m (f d) (H d) 1 r (v d)‖ ≤
      Fintype.card D * (E + 4*G*smoothSpatialDensityLip s B*r) *
        (1 + G*smoothSpatialDensityCap s B + E)^Fintype.card D := by
  dsimp only
  rw [smoothVectorSpatialOutputLaw_scaled]
  have hpfull (d : D) : integerScalarLattice (Unit ⊕ I) (m : ℤ) ≤
      pivotFullImage (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) s)
        (Matrix.fromCols (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) s) (C d)) := by
    rw [pivotFullImage_split]
    exact hp.trans le_sup_left
  have hi (d : D) :
      ((pivotFullImage (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) s)
        (Matrix.fromCols (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) s) (C d))).toAddSubgroup.index : ℝ)
        ≤ (m : ℝ)^Fintype.card (Unit ⊕ I) := by
    exact_mod_cast residueLatticeImage_index_le _ m (hpfull d)
  have h := vectorSpatialSiteApprox_error _ _ m hpfull _
    (fun d => (smoothSpatialKernelDensity_bounds s x root hB hL (hH d) hx hroot).2)
    H _ (by positivity) (smoothSpatialDensityCap_nonneg s B)
    (smoothSpatialError_nonneg N s B L hρ.le hξ0) zero_lt_one hr hi
    (fun d => (smoothSpatialKernelDensity_bounds s x root hB hL (hH d) hx hroot).1)
    (fun d => smoothSpatial_original_error s x root hB hL (hH d) hx hroot (C d) (Q d) (hQ d)
      hξ0 hξ1 (hC d) hρ (hscale d) (hscaleQ d) hlarge) v hv
  rw [Real.coe_toNNReal _ (smoothSpatialDensityLip_nonneg s B)] at h
  have hid (d : D) := congrFun (spatialSiteApprox_eq_residue
    (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) s)
    (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) s) (C d) m hp
    (smoothSpatialKernelDensity s root (scalarCubeDifferenceMatrix x)
      (goodScalarKernelTuple_spatial_det_ne_zero s x root
        (one_div_pos.mpr (by exact_mod_cast hB)) hx) (H d) L (hH d) (by exact_mod_cast hL))
    (H d) 1 r) (v d)
  simpa only [← hid] using h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem principalVectorSpatial_site_error {D A α J N : Type*}
    [Fintype A] [Fintype α] [DecidableEq α] [Fintype J] [DecidableEq J]
    [Fintype N] [DecidableEq N] {B : D → Type*} {h : D → ℕ}
    {L : PrincipalTupleIndex B h → ℕ} {ℓ M : ℕ} {ρ ξ r : ℝ}
    (s : α ↪ J) (x : J → IntegerScalarCubeBox α ℓ) (root : J → ℤ)
    (hM : 0 < M) (hℓ : 0 < ℓ) (hx : GoodScalarKernelTuple s (1/(M : ℝ)) M x)
    (hroot : ∀ j, |root j| ≤ (ℓ : ℤ)) (m : ℕ) [NeZero m]
    (hp : integerScalarLattice (Unit ⊕ α) (m : ℤ) ≤
      pivotFullImage (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) s)
        (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) s))
    (c : A → N → ℤ) (index : A → N → PrincipalTupleIndex B h)
    (H : A → ℝ) (Q : A → N → ℝ) (hH : ∀ a, 0 < H a) (hQ : ∀ a n, 0 < Q a n)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (hwidth : ∀ a n, ((|c a n| : ℤ)+(L (index a n) : ℤ) : ℝ)*Q a n ≤ ξ*H a)
    (hρ : 0 < ρ) (hscale : ∀ a, ρ ≤ H a/ℓ) (hscaleQ : ∀ a n, ρ ≤ Q a n)
    (hlarge : smoothSpatialMeshThreshold α J N ℓ ≤ ρ) (hr : 0 < r)
    (y : PrincipalIntegerTuples B h α L) (v : A → (Unit ⊕ α) → ℤ)
    (hv : ∀ a i, |((spatialStar (v a) i : ℤ) : ℝ)/H a| ≤ 1) :
    let P := selectedSpatialPivot root (scalarCubeDifferenceMatrix x) s
    let F := selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) s
    let hP := goodScalarKernelTuple_spatial_det_ne_zero s x root
      (one_div_pos.mpr (by exact_mod_cast hM)) hx
    let f := fun a => smoothSpatialKernelDensity s root (scalarCubeDifferenceMatrix x) hP
      (H a) ℓ (hH a) (by exact_mod_cast hℓ)
    let G := (m : ℝ)^Fintype.card (Unit ⊕ α)
    let E := smoothSpatialError N s M ℓ ρ ξ
    ‖(((∏ a, ∏ _i : Unit ⊕ α, H a)*
        (smoothVectorSpatialOutputLaw root (scalarCubeDifferenceMatrix x)
          (fun a => principalSpatialColumns (c a) (index a) y) H ℓ Q hH
          (by exact_mod_cast hℓ) hQ v).toReal : ℝ) : ℂ) -
      ∏ a, spatialSiteApprox P
        (Matrix.fromCols F (liftResidueMatrix
          (principalSpatialResidueColumns m (c a) (index a) (principalResidueLabel m y))))
        m (f a) (H a) 1 r (v a)‖ ≤
      Fintype.card A*(E+4*G*smoothSpatialDensityLip s M*r)*
        (1+G*smoothSpatialDensityCap s M+E)^Fintype.card A := by
  dsimp only
  have he := smoothVectorSpatial_site_error s x root hM hℓ hx hroot m hp
    (fun a => principalSpatialColumns (c a) (index a) y) H Q hH hQ hξ0 hξ1
    (fun a i n => principalSpatialColumns_scaled_bound (c a) (index a) (Q a)
      (fun n => (hQ a n).le) (hwidth a) y i n)
    hρ hscale hscaleQ hlarge hr v hv
  simpa only [principalSpatialColumns_residue] using he

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.PositiveDensityRetained
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem weightedFiber_complex_functional {X R V : Type*} [Fintype X] [Fintype R]
    (p : FiniteProbabilityWeights X) (F : X → R) (t : Finset V)
    (D : X → V → ℝ) (b : R → V → ℂ) (φ : V → ℂ) :
    p.complexMean (fun x => 𝔼 v ∈ t, (D x v : ℂ) * b (F x) v * φ v) =
      ∑ a, 𝔼 v ∈ t, (p.fiberMean F a (fun x => D x v) : ℂ) * b a v * φ v := by
  rw [p.complexMean_finset_expect, ← Finset.expect_sum_comm]
  apply Finset.expect_congr rfl
  intro v _
  simpa only [mul_assoc] using p.complexMean_fiber_factor F (fun x => D x v) (fun a => b a v * φ v)

theorem weightedFiber_complex_mixture {X R V : Type*} [Fintype X] [Fintype R]
    (p : FiniteProbabilityWeights X) (F : X → R) (t : Finset V)
    (D : X → V → ℝ) (a : X → V → ℂ) (b : R → V → ℂ) (φ : V → ℂ) {ε : ℝ}
    (hD : ∀ x, p.weight x ≠ 0 → ∀ v ∈ t, 0 ≤ D x v)
    (hφ : ∀ v ∈ t, ‖φ v‖ ≤ 1)
    (he : ∀ x, p.weight x ≠ 0 → ∀ v ∈ t, ‖a x v - b (F x) v‖ ≤ ε) :
    ‖p.complexMean (fun x => 𝔼 v ∈ t, (D x v : ℂ) * a x v * φ v) -
      ∑ r, 𝔼 v ∈ t, (p.fiberMean F r (fun x => D x v) : ℂ) * b r v * φ v‖ ≤
      ε * p.mean (fun x => 𝔼 v ∈ t, D x v) := by
  rw [← weightedFiber_complex_functional]
  apply (p.norm_complexMean_sub_le _ _ (fun x => ε * (𝔼 v ∈ t, D x v)) ?_).trans_eq
    (p.mean_const_mul ε _)
  intro x hx
  exact norm_weighted_complex_mean_sub_le t (D x) (a x) (b (F x)) φ (hD x hx) hφ (he x hx)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem norm_density_complex_factor_expect_sub_le {V : Type*} (t : Finset V)
    (a c : V → ℝ) (b φ : V → ℂ) {ε : ℝ}
    (hφ : ∀ v ∈ t, ‖φ v‖ ≤ 1) (he : ∀ v ∈ t, |a v-c v| ≤ ε) :
    ‖(𝔼 v ∈ t, (a v : ℂ)*b v*φ v) - (𝔼 v ∈ t, (c v : ℂ)*b v*φ v)‖ ≤
      ε*(𝔼 v ∈ t, ‖b v‖) := by
  rw [← Finset.expect_sub_distrib]
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  calc
    _ ≤ 𝔼 v ∈ t, ε*‖b v‖ := by
      apply Finset.expect_le_expect
      intro v hv
      have hid : (a v : ℂ)*b v*φ v-(c v : ℂ)*b v*φ v =
          ((a v-c v : ℝ) : ℂ)*b v*φ v := by push_cast; ring
      rw [hid, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc
        _ ≤ |a v-c v| * ‖b v‖ * 1 := mul_le_mul_of_nonneg_left (hφ v hv) (by positivity)
        _ ≤ ε*‖b v‖ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right (he v hv) (norm_nonneg _)
    _ = _ := (Finset.mul_expect _ _ _).symm

theorem fiberDensity_site_error {X R V : Type*} [Fintype X] [Fintype R]
    (p : FiniteProbabilityWeights X) (F : X → R) (t : Finset V)
    (c : X → V → ℝ) (target : R → V → ℝ) (b : R → V → ℂ) (φ : V → ℂ) {ε : ℝ}
    (hφ : ∀ v ∈ t, ‖φ v‖ ≤ 1)
    (he : ∀ r v, v ∈ t → |p.fiberMean F r (fun x => c x v)-(p.fiberLaw F).weight r*target r v| ≤
      (p.fiberLaw F).weight r*ε) :
    ‖(∑ r, 𝔼 v ∈ t, (p.fiberMean F r (fun x => c x v) : ℂ)*b r v*φ v) -
      (∑ r, 𝔼 v ∈ t, (((p.fiberLaw F).weight r*target r v : ℝ) : ℂ)*b r v*φ v)‖ ≤
        ε*(p.fiberLaw F).mean (fun r => 𝔼 v ∈ t, ‖b r v‖) := by
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ r, ((p.fiberLaw F).weight r*ε)*(𝔼 v ∈ t, ‖b r v‖) :=
      Finset.sum_le_sum (fun r _ => norm_density_complex_factor_expect_sub_le t _ _ _ φ hφ (he r))
    _ = _ := by
      unfold FiniteProbabilityWeights.mean
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring

theorem mixed_residue_comparison {X R V : Type*} [Fintype X] [Fintype R]
    (p : FiniteProbabilityWeights X) (F : X → R) (t : Finset V)
    (c : X → V → ℝ) (target : R → V → ℝ)
    (a : X → V → ℂ) (b : R → V → ℂ) (φ : V → ℂ) {δ ε : ℝ}
    (hc : ∀ x, p.weight x ≠ 0 → ∀ v ∈ t, 0 ≤ c x v)
    (hφ : ∀ v ∈ t, ‖φ v‖ ≤ 1)
    (hspatial : ∀ x, p.weight x ≠ 0 → ∀ v ∈ t, ‖a x v-b (F x) v‖ ≤ δ)
    (hcoeff : ∀ r v, v ∈ t → |p.fiberMean F r (fun x => c x v)-(p.fiberLaw F).weight r*target r v| ≤
      (p.fiberLaw F).weight r*ε) :
    ‖p.complexMean (fun x => 𝔼 v ∈ t, (c x v : ℂ)*a x v*φ v) -
      (∑ r, 𝔼 v ∈ t, (((p.fiberLaw F).weight r*target r v : ℝ) : ℂ)*b r v*φ v)‖ ≤
        δ*p.mean (fun x => 𝔼 v ∈ t, c x v) +
          ε*(p.fiberLaw F).mean (fun r => 𝔼 v ∈ t, ‖b r v‖) := by
  have h₁ := weightedFiber_complex_mixture p F t c a b φ hc hφ hspatial
  have h₂ := fiberDensity_site_error p F t c target b φ hφ hcoeff
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₂)

end Erdos3

end

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

variable {X R : Type*} [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]

theorem fiberLaw_weight_eq_mass (p : FiniteProbabilityWeights X) (F : X → R) (r : R) :
    (p.fiberLaw F).weight r = p.mass (Finset.univ.filter (fun x => F x = r)) := by
  simpa only [fiberLaw_weight, fiberMean, Finset.mem_filter, Finset.mem_univ, true_and]
    using p.mean_indicator (Finset.univ.filter (fun x => F x = r))

theorem fiberMean_zero (p : FiniteProbabilityWeights X) (F : X → R) (r : R)
    (hr : (p.fiberLaw F).weight r = 0) (f : X → ℝ) : p.fiberMean F r f = 0 := by
  rw [fiberLaw_weight_eq_mass] at hr
  calc
    _ = p.mean (fun x => if x ∈ Finset.univ.filter (fun x => F x = r) then f x else 0) := by
      unfold fiberMean
      congr 1
      funext x
      by_cases hx : F x = r <;> simp [hx]
    _ = 0 := p.mean_mask_zero _ hr f

theorem fiberMean_condition_error (p : FiniteProbabilityWeights X) (F : X → R) (r : R)
    (f : X → ℝ) {target ε : ℝ}
    (he : ∀ hr : 0 < p.mass (Finset.univ.filter (fun x => F x = r)),
      |(p.condition _ hr).mean f-target| ≤ ε) :
    |p.fiberMean F r f-(p.fiberLaw F).weight r*target| ≤ (p.fiberLaw F).weight r*ε := by
  by_cases hr : 0 < p.mass (Finset.univ.filter (fun x => F x = r))
  · rw [fiberMean_eq_mass_mul_condition p F r f hr, fiberLaw_weight_eq_mass,
      ← mul_sub, abs_mul, abs_of_nonneg (p.mass_nonneg _)]
    exact mul_le_mul_of_nonneg_left (he hr) (p.mass_nonneg _)
  · have hz : (p.fiberLaw F).weight r = 0 := by
      rw [fiberLaw_weight_eq_mass]
      exact le_antisymm (le_of_not_gt hr) (p.mass_nonneg _)
    rw [fiberMean_zero p F r hz f, hz]
    simp

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3

open scoped BigOperators

theorem frozen_mixed_residue_comparison {Z : Type*} [Fintype Z]
    {X R V : Z → Type*} [∀ z, Fintype (X z)] [∀ z, Fintype (R z)]
    (outer : FiniteProbabilityWeights Z) (p : ∀ z, FiniteProbabilityWeights (X z))
    (label : ∀ z, X z → R z) (t : ∀ z, Finset (V z))
    (c : ∀ z, X z → V z → ℝ) (target : ∀ z, R z → V z → ℝ)
    (a : ∀ z, X z → V z → ℂ) (b : ∀ z, R z → V z → ℂ) (φ : ∀ z, V z → ℂ)
    {δ ε : ℝ}
    (hc : ∀ z, outer.weight z ≠ 0 → ∀ x, (p z).weight x ≠ 0 → ∀ v ∈ t z, 0 ≤ c z x v)
    (hφ : ∀ z, outer.weight z ≠ 0 → ∀ v ∈ t z, ‖φ z v‖ ≤ 1)
    (hspatial : ∀ z, outer.weight z ≠ 0 → ∀ x, (p z).weight x ≠ 0 →
      ∀ v ∈ t z, ‖a z x v-b z (label z x) v‖ ≤ δ)
    (hcoeff : ∀ z, outer.weight z ≠ 0 → ∀ r v, v ∈ t z →
      |(p z).fiberMean (label z) r (fun x => c z x v)-((p z).fiberLaw (label z)).weight r*target z r v| ≤
        ((p z).fiberLaw (label z)).weight r*ε) :
    ‖outer.complexMean (fun z => (p z).complexMean
        (fun x => 𝔼 v ∈ t z, (c z x v : ℂ)*a z x v*φ z v)) -
      outer.complexMean (fun z => ∑ r, 𝔼 v ∈ t z,
        ((((p z).fiberLaw (label z)).weight r*target z r v : ℝ) : ℂ)*b z r v*φ z v)‖ ≤
      δ*outer.mean (fun z => (p z).mean (fun x => 𝔼 v ∈ t z, c z x v)) +
        ε*outer.mean (fun z => ((p z).fiberLaw (label z)).mean (fun r => 𝔼 v ∈ t z, ‖b z r v‖)) := by
  calc
    _ ≤ outer.mean (fun z => δ*(p z).mean (fun x => 𝔼 v ∈ t z, c z x v) +
        ε*((p z).fiberLaw (label z)).mean (fun r => 𝔼 v ∈ t z, ‖b z r v‖)) :=
      outer.norm_complexMean_sub_le _ _ _ (fun z hz => mixed_residue_comparison
        (p z) (label z) (t z) (c z) (target z) (a z) (b z) (φ z)
        (hc z hz) (hφ z hz) (hspatial z hz) (hcoeff z hz))
    _ = _ := by rw [outer.mean_add, outer.mean_const_mul, outer.mean_const_mul]

theorem frozen_mixed_residue_comparison_of_mass {Z : Type*} [Fintype Z]
    {X R V : Z → Type*} [∀ z, Fintype (X z)] [∀ z, Fintype (R z)]
    (outer : FiniteProbabilityWeights Z) (p : ∀ z, FiniteProbabilityWeights (X z))
    (label : ∀ z, X z → R z) (t : ∀ z, Finset (V z))
    (c : ∀ z, X z → V z → ℝ) (target : ∀ z, R z → V z → ℝ)
    (a : ∀ z, X z → V z → ℂ) (b : ∀ z, R z → V z → ℂ) (φ : ∀ z, V z → ℂ)
    {δ ε C S : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hc : ∀ z, outer.weight z ≠ 0 → ∀ x, (p z).weight x ≠ 0 → ∀ v ∈ t z, 0 ≤ c z x v)
    (hφ : ∀ z, outer.weight z ≠ 0 → ∀ v ∈ t z, ‖φ z v‖ ≤ 1)
    (hspatial : ∀ z, outer.weight z ≠ 0 → ∀ x, (p z).weight x ≠ 0 →
      ∀ v ∈ t z, ‖a z x v-b z (label z x) v‖ ≤ δ)
    (hcoeff : ∀ z, outer.weight z ≠ 0 → ∀ r v, v ∈ t z →
      |(p z).fiberMean (label z) r (fun x => c z x v)-((p z).fiberLaw (label z)).weight r*target z r v| ≤
        ((p z).fiberLaw (label z)).weight r*ε)
    (hC : ∀ z, outer.weight z ≠ 0 → (p z).mean (fun x => 𝔼 v ∈ t z, c z x v) ≤ C)
    (hS : ∀ z, outer.weight z ≠ 0 →
      ((p z).fiberLaw (label z)).mean (fun r => 𝔼 v ∈ t z, ‖b z r v‖) ≤ S) :
    ‖outer.complexMean (fun z => (p z).complexMean
        (fun x => 𝔼 v ∈ t z, (c z x v : ℂ)*a z x v*φ z v)) -
      outer.complexMean (fun z => ∑ r, 𝔼 v ∈ t z,
        ((((p z).fiberLaw (label z)).weight r*target z r v : ℝ) : ℂ)*b z r v*φ z v)‖ ≤ δ*C+ε*S := by
  apply (frozen_mixed_residue_comparison outer p label t c target a b φ hc hφ hspatial hcoeff).trans
  exact add_le_add
    (mul_le_mul_of_nonneg_left (finiteMean_le_of_support outer _ hC) hδ)
    (mul_le_mul_of_nonneg_left (finiteMean_le_of_support outer _ hS) hε)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem smoothVectorSpatial_site_mixture {D I J N X : Type*}
    [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype N] [DecidableEq N] [Fintype X]
    {L B : ℕ} {ρ ξ ε : ℝ} (s : I ↪ J) (x : J → IntegerScalarCubeBox I L) (root : J → ℤ)
    (hB : 0 < B) (hL : 0 < L) (hx : GoodScalarKernelTuple s (1 / (B : ℝ)) B x)
    (hroot : ∀ j, |root j| ≤ (L : ℤ)) (m : ℕ) [NeZero m]
    (hp : integerScalarLattice (Unit ⊕ I) (m : ℤ) ≤
      pivotFullImage (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) s)
        (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) s))
    (p : FiniteProbabilityWeights X) (C : X → D → Matrix (Unit ⊕ I) N ℤ)
    (H : D → ℝ) (Q : D → N → ℝ) (hH : ∀ d, 0 < H d) (hQ : ∀ d j, 0 < Q d j)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (hC : ∀ y, p.weight y ≠ 0 → ∀ d i j, |(C y d i j : ℝ)| * Q d j ≤ ξ * H d)
    (hρ : 0 < ρ) (hscale : ∀ d, ρ ≤ H d / L) (hscaleQ : ∀ d j, ρ ≤ Q d j)
    (hlarge : smoothSpatialMeshThreshold I J N L ≤ ρ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hsmall : smoothSpatialError N s B L ρ ξ ≤ vectorSpatialAccuracy (Fintype.card D)
      (2 + (m : ℝ)^Fintype.card (Unit ⊕ I) * smoothSpatialDensityCap s B) ε)
    (t : Finset (D → (Unit ⊕ I) → ℤ)) (W : X → (D → (Unit ⊕ I) → ℤ) → ℝ)
    (φ : (D → (Unit ⊕ I) → ℤ) → ℂ)
    (hW : ∀ y, p.weight y ≠ 0 → ∀ v ∈ t, 0 ≤ W y v)
    (hφ : ∀ v ∈ t, ‖φ v‖ ≤ 1)
    (ht : ∀ v ∈ t, ∀ d i, |((spatialStar (v d) i : ℤ) : ℝ) / H d| ≤ 1) :
    let A := selectedSpatialPivot root (scalarCubeDifferenceMatrix x) s
    let A' := selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) s
    let hA := goodScalarKernelTuple_spatial_det_ne_zero s x root
      (one_div_pos.mpr (by exact_mod_cast hB)) hx
    let f := fun d => smoothSpatialKernelDensity s root (scalarCubeDifferenceMatrix x) hA
      (H d) L (hH d) (by exact_mod_cast hL)
    let G := (m : ℝ)^Fintype.card (Unit ⊕ I)
    let δ := vectorSpatialAccuracy (Fintype.card D) (2 + G*smoothSpatialDensityCap s B) ε
    let r := spatialSiteRadius G (smoothSpatialDensityLip s B) δ
    ‖p.complexMean (fun y => 𝔼 v ∈ t, (W y v : ℂ) *
        (((∏ d, ∏ _i : Unit ⊕ I, H d) *
          (smoothVectorSpatialOutputLaw root (scalarCubeDifferenceMatrix x) (C y) H L Q hH
            (by exact_mod_cast hL) hQ v).toReal : ℝ) : ℂ) * φ v) -
      ∑ a : D → Matrix (Unit ⊕ I) N (ZMod m), 𝔼 v ∈ t,
        (p.fiberMean (fun y d => integerResidueMatrix (C y d) m) a (fun y => W y v) : ℂ) *
          (∏ d, spatialSiteApprox A (Matrix.fromCols A' (liftResidueMatrix (a d)))
            m (f d) (H d) 1 r (v d)) * φ v‖ ≤
      ε * p.mean (fun y => 𝔼 v ∈ t, W y v) := by
  dsimp only
  have hG : 0 ≤ (m : ℝ)^Fintype.card (Unit ⊕ I) := by positivity
  have hcap := smoothSpatialDensityCap_nonneg s B
  have hK := smoothSpatialDensityLip_nonneg s B
  have hδ := vectorSpatialAccuracy_pos (Fintype.card D)
    (show 0 < 2 + (m : ℝ)^Fintype.card (Unit ⊕ I) * smoothSpatialDensityCap s B by positivity) hε
  have hr := spatialSiteRadius_pos hG hK hδ
  apply weightedFiber_complex_mixture p _ t W _ _ φ hW hφ
  intro y hy v hv
  have h := smoothVectorSpatial_site_error s x root hB hL hx hroot m hp (C y) H Q hH hQ
    hξ0 hξ1 (hC y hy) hρ hscale hscaleQ hlarge hr v (ht v hv)
  exact h.trans (vectorSpatialSiteError_le (Fintype.card D) hG hcap hK
    (smoothSpatialError_nonneg N s B L hρ.le hξ0) hε hε1 hsmall)

end Erdos3

end

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators Classical

theorem reweightPositive_retained_fiber_mass_pos {X R : Type*}
    [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]
    (p : FiniteProbabilityWeights X) (F : X → R) (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hm : 0 < p.mean w) {η : ℝ} (hη : 0 < η) (r : R)
    (hr : r ∉ p.lowWeightFibers F w η)
    (hbase : 0 < p.mass (Finset.univ.filter (fun x => F x = r))) :
    0 < (p.reweightPositive w hw hm).mass (Finset.univ.filter (fun x => F x = r)) := by
  have hb : 0 < (p.fiberLaw F).weight r := by
    rw [p.fiberLaw_weight_eq_mass]
    exact hbase
  have hmean := p.retained_fiber_weight_mean_ge F w η r hr hb
  have hnum : 0 < p.fiberMean F r w :=
    (mul_pos hη hb).trans_le ((le_div_iff₀ hb).mp hmean)
  rw [← fiberLaw_weight_eq_mass, reweightPositive_fiberLaw_weight]
  exact div_pos hnum hm

end Erdos3.FiniteProbabilityWeights

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PrincipalMixedComparison
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

theorem principal_mixed_comparison {D α V : Type*}
    [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
    (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)] (h : D → ℕ)
    (L : PrincipalTupleIndex B h → ℕ) (hL : ∀ j, 0 < L j) (m : ℕ) [NeZero m] (hm : 0 < m)
    (hsize : ∀ j, (Fintype.card α+1)*m ≤ L j) (t : Finset V)
    (c : PrincipalIntegerTuples B h α L → V → ℝ)
    (target : (PrincipalTupleIndex B h → Option α → ZMod m) → V → ℝ)
    (a : PrincipalIntegerTuples B h α L → V → ℂ)
    (b : (PrincipalTupleIndex B h → Option α → ZMod m) → V → ℂ)
    (φ : V → ℂ) {δ ε : ℝ}
    (hc : ∀ y, (principalTupleWeights (α := α) B h L hL).weight y ≠ 0 → ∀ v ∈ t, 0 ≤ c y v)
    (hφ : ∀ v ∈ t, ‖φ v‖ ≤ 1)
    (hspatial : ∀ y, (principalTupleWeights (α := α) B h L hL).weight y ≠ 0 →
      ∀ v ∈ t, ‖a y v-b (principalResidueLabel m y) v‖ ≤ δ)
    (hcoeff : ∀ r v, v ∈ t →
      |(principalResidueWeights B h L hL m hm r hsize).mean (fun y => c y v)-target r v| ≤ ε) :
    let p := principalTupleWeights (α := α) B h L hL
    let q := p.fiberLaw (principalResidueLabel m)
    ‖p.complexMean (fun y => 𝔼 v ∈ t, (c y v : ℂ)*a y v*φ v) -
      (∑ r, 𝔼 v ∈ t, ((q.weight r*target r v : ℝ) : ℂ)*b r v*φ v)‖ ≤
        δ*p.mean (fun y => 𝔼 v ∈ t, c y v)+ε*q.mean (fun r => 𝔼 v ∈ t, ‖b r v‖) := by
  classical
  dsimp only
  apply mixed_residue_comparison _ (principalResidueLabel m) t c target a b φ hc hφ hspatial
  intro r v hv
  apply FiniteProbabilityWeights.fiberMean_condition_error
  intro hr
  simpa only [principalResidueWeights_eq_condition] using hcoeff r v hv

theorem principal_jointCoefficient_mixed_comparison {D α Q V : Type*}
    [Fintype Q] [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
    {X : Q → Type*} [∀ q, Countable (X q)] [∀ q, MeasurableSpace (X q)]
    [∀ q, MeasurableSingletonClass (X q)]
    (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)] (h : D → ℕ)
    (L : PrincipalTupleIndex B h → ℕ) (hL : ∀ j, 0 < L j) (m : ℕ) [NeZero m] (hm : 0 < m)
    (hsize : ∀ j, (Fintype.card α+1)*m ≤ L j)
    (hsmall : ∀ j, scalarCubeGridBoundaryConstant α * ((m : ℝ)/L j) < volume.real (scalarCubeDomain α))
    (p : PrincipalIntegerTuples B h α L → ∀ q, PMF (X q)) (S : Q → ℝ) (hS : ∀ q, 0 ≤ S q)
    (mask : (PrincipalTupleIndex B h → Option α → ZMod m) → ∀ q, X q → ℝ)
    (f : (PrincipalTupleIndex B h → Option α → ZMod m) →
      (JointBlockParameter B h α → ℝ) → ∀ q, X q → ℝ)
    (C K : ℝ≥0) (hC : 1 ≤ C) {G ε δ : ℝ} (hG : 0 ≤ G) (hε : 0 ≤ ε)
    (hcap : ∀ r y q x, |f r y q x| ≤ C)
    (hLip : ∀ r q x, LipschitzOnWith K (fun y => f r y q x) (Metric.closedBall 0 1))
    (hmask : ∀ r q x, 0 ≤ mask r q x ∧ mask r q x ≤ G)
    (he : ∀ r y, (principalResidueWeights B h L hL m hm r hsize).weight y ≠ 0 → ∀ q x,
      |S q*(p y q x).toReal-mask r q x*f r (principalTupleNormalized L y) q x| ≤ ε)
    (t : Finset V) (out : V → ∀ q, X q)
    (a : PrincipalIntegerTuples B h α L → V → ℂ)
    (b : (PrincipalTupleIndex B h → Option α → ZMod m) → V → ℂ) (φ : V → ℂ)
    (hφ : ∀ v ∈ t, ‖φ v‖ ≤ 1)
    (hspatial : ∀ y, (principalTupleWeights (α := α) B h L hL).weight y ≠ 0 →
      ∀ v ∈ t, ‖a y v-b (principalResidueLabel m y) v‖ ≤ δ) :
    let source := principalTupleWeights (α := α) B h L hL
    let residues := source.fiberLaw (principalResidueLabel m)
    let mass := fun y v => (∏ q, S q)*(dependentProductPMF (p y) (out v)).toReal
    let target := fun r v => (∏ q, mask r q (out v q)) *
      (∫ y, (∏ q, f r y q (out v q)) ∂jointBooleanSource h)
    let E := Fintype.card Q*ε*(1+G*C+ε)^Fintype.card Q+
      G^Fintype.card Q*jointTupleQuadratureError (α := α) B h (Fintype.card Q) C K L m
    ‖source.complexMean (fun y => 𝔼 v ∈ t, (mass y v : ℂ)*a y v*φ v) -
      (∑ r, 𝔼 v ∈ t, ((residues.weight r*target r v : ℝ) : ℂ)*b r v*φ v)‖ ≤
        δ*source.mean (fun y => 𝔼 v ∈ t, mass y v)+E*residues.mean (fun r => 𝔼 v ∈ t, ‖b r v‖) := by
  dsimp only
  refine principal_mixed_comparison B h L hL m hm hsize t _ _ a b φ ?_ hφ hspatial ?_
  · intro y _ v _
    exact mul_nonneg (Finset.prod_nonneg (fun q _ => hS q)) ENNReal.toReal_nonneg
  · intro r v _
    exact jointCoefficient_principalTuple_comparison B h L hL m hm r hsize hsmall p S (mask r) (f r)
      C K hC hG hε (hcap r) (hLip r) (hmask r) (he r) (out v)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.SpatialResidueMass
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem residueSpatialSite_norm_le {D I J N : Type*}
    [Fintype D] [Fintype I] [DecidableEq I] [Fintype J] [Fintype N]
    (A : Matrix (Unit ⊕ I) (Unit ⊕ I) ℤ) (B : Matrix (Unit ⊕ I) J ℤ)
    (m : ℕ) [NeZero m]
    (hp : integerScalarLattice (Unit ⊕ I) (m : ℤ) ≤ pivotFullImage A B)
    (f : D → ((Unit ⊕ I) → ℝ) → ℝ) (H : D → ℝ)
    {b r C : ℝ} (hb : 0 < b) (hr : 0 < r) (_hC : 0 ≤ C) (hf : ∀ d y, |f d y| ≤ C)
    (residue : D → Matrix (Unit ⊕ I) N (ZMod m)) (v : D → (Unit ⊕ I) → ℤ)
    (hv : ∀ d i, |((spatialStar (v d) i : ℤ) : ℝ)/H d| ≤ b) :
    ‖∏ d, spatialSiteApprox A (Matrix.fromCols B (liftResidueMatrix (residue d))) m (f d) (H d) b r (v d)‖ ≤
      ((m : ℝ)^Fintype.card (Unit ⊕ I)*C)^Fintype.card D := by
  have hfull (d : D) : integerScalarLattice (Unit ⊕ I) (m : ℤ) ≤
      pivotFullImage A (Matrix.fromCols B (liftResidueMatrix (residue d))) := by
    rw [pivotFullImage_split]
    exact hp.trans le_sup_left
  have hi (d : D) :
      ((pivotFullImage A (Matrix.fromCols B (liftResidueMatrix (residue d)))).toAddSubgroup.index : ℝ) ≤
        (m : ℝ)^Fintype.card (Unit ⊕ I) := by
    exact_mod_cast residueLatticeImage_index_le _ m (hfull d)
  calc
    _ ≤ ∏ d, ‖spatialSiteApprox A (Matrix.fromCols B (liftResidueMatrix (residue d))) m (f d) (H d) b r (v d)‖ :=
      (norm_prod _ _).le
    _ ≤ ∏ _d : D, (m : ℝ)^Fintype.card (Unit ⊕ I)*C :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun d _ =>
        spatialSiteApprox_norm_le A _ m (f d) (H d) hb hr (hi d) (hf d) (v d) (hv d))
    _ = _ := by simp

theorem residueSpatialSite_mean_norm_le {R V D I J N : Type*}
    [Fintype R] [Fintype D] [Fintype I] [DecidableEq I] [Fintype J] [Fintype N]
    (p : FiniteProbabilityWeights R) (t : Finset V) (out : V → D → (Unit ⊕ I) → ℤ)
    (A : Matrix (Unit ⊕ I) (Unit ⊕ I) ℤ) (B : Matrix (Unit ⊕ I) J ℤ)
    (m : ℕ) [NeZero m]
    (hp : integerScalarLattice (Unit ⊕ I) (m : ℤ) ≤ pivotFullImage A B)
    (f : D → ((Unit ⊕ I) → ℝ) → ℝ) (H : D → ℝ)
    {b r C : ℝ} (hb : 0 < b) (hr : 0 < r) (hC : 0 ≤ C) (hf : ∀ d y, |f d y| ≤ C)
    (residue : R → D → Matrix (Unit ⊕ I) N (ZMod m))
    (hv : ∀ v ∈ t, ∀ d i, |((spatialStar (out v d) i : ℤ) : ℝ)/H d| ≤ b) :
    p.mean (fun a => 𝔼 v ∈ t,
      ‖∏ d, spatialSiteApprox A (Matrix.fromCols B (liftResidueMatrix (residue a d)))
        m (f d) (H d) b r (out v d)‖) ≤ ((m : ℝ)^Fintype.card (Unit ⊕ I)*C)^Fintype.card D := by
  apply finiteMean_le_of_support
  intro a _
  apply finite_expect_le_of_nonneg_bound t _ (by positivity)
  intro v hvt
  exact residueSpatialSite_norm_le A B m hp f H hb hr hC hf (residue a) (out v) (hv v hvt)

theorem smoothSpatialSite_mean_norm_le {R V D I J N : Type*}
    [Fintype R] [Fintype D] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype N] {L M : ℕ} (s : I ↪ J) (x : J → IntegerScalarCubeBox I L) (root : J → ℤ)
    (hM : 0 < M) (hL : 0 < L) (hx : GoodScalarKernelTuple s (1/(M : ℝ)) M x)
    (hroot : ∀ j, |root j| ≤ (L : ℤ)) (m : ℕ) [NeZero m]
    (hp : integerScalarLattice (Unit ⊕ I) (m : ℤ) ≤
      pivotFullImage (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) s)
        (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) s))
    (H : D → ℝ) (hH : ∀ d, 0 < H d) {b r : ℝ} (hb : 0 < b) (hr : 0 < r)
    (p : FiniteProbabilityWeights R) (t : Finset V) (out : V → D → (Unit ⊕ I) → ℤ)
    (residue : R → D → Matrix (Unit ⊕ I) N (ZMod m))
    (hv : ∀ v ∈ t, ∀ d i, |((spatialStar (out v d) i : ℤ) : ℝ)/H d| ≤ b) :
    let A := selectedSpatialPivot root (scalarCubeDifferenceMatrix x) s
    let B := selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) s
    let hA := goodScalarKernelTuple_spatial_det_ne_zero s x root
      (one_div_pos.mpr (by exact_mod_cast hM)) hx
    let f := fun d => smoothSpatialKernelDensity s root (scalarCubeDifferenceMatrix x) hA
      (H d) L (hH d) (by exact_mod_cast hL)
    p.mean (fun a => 𝔼 v ∈ t,
      ‖∏ d, spatialSiteApprox A (Matrix.fromCols B (liftResidueMatrix (residue a d)))
        m (f d) (H d) b r (out v d)‖) ≤
      ((m : ℝ)^Fintype.card (Unit ⊕ I)*smoothSpatialDensityCap s M)^Fintype.card D := by
  dsimp only
  exact residueSpatialSite_mean_norm_le p t out _ _ m hp _ H hb hr
    (smoothSpatialDensityCap_nonneg s M)
    (fun d => (smoothSpatialKernelDensity_bounds s x root hM hL (hH d) hx hroot).1) residue hv

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.PrincipalSpatialMixedComparison
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem principalSpatial_mixed_comparison {D A α J N V : Type*}
    [Fintype D] [DecidableEq D] [Fintype A] [Fintype α] [DecidableEq α]
    [Fintype J] [DecidableEq J] [Fintype N] [DecidableEq N]
    (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)] (h : D → ℕ)
    (L : PrincipalTupleIndex B h → ℕ) (hL : ∀ j, 0 < L j)
    {ℓ M : ℕ} {ρ ξ r ε : ℝ} (s : α ↪ J)
    (x : J → IntegerScalarCubeBox α ℓ) (root : J → ℤ)
    (hM : 0 < M) (hℓ : 0 < ℓ) (hx : GoodScalarKernelTuple s (1/(M : ℝ)) M x)
    (hroot : ∀ j, |root j| ≤ (ℓ : ℤ)) (m : ℕ) [NeZero m] (hm : 0 < m)
    (hsize : ∀ j, (Fintype.card α+1)*m ≤ L j)
    (hp : integerScalarLattice (Unit ⊕ α) (m : ℤ) ≤
      pivotFullImage (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) s)
        (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) s))
    (c : A → N → ℤ) (index : A → N → PrincipalTupleIndex B h)
    (H : A → ℝ) (Q : A → N → ℝ) (hH : ∀ a, 0 < H a) (hQ : ∀ a n, 0 < Q a n)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (hwidth : ∀ a n, ((|c a n| : ℤ)+(L (index a n) : ℤ) : ℝ)*Q a n ≤ ξ*H a)
    (hρ : 0 < ρ) (hscale : ∀ a, ρ ≤ H a/ℓ) (hscaleQ : ∀ a n, ρ ≤ Q a n)
    (hlarge : smoothSpatialMeshThreshold α J N ℓ ≤ ρ) (hr : 0 < r)
    (t : Finset V) (out : V → A → (Unit ⊕ α) → ℤ)
    (W : PrincipalIntegerTuples B h α L → V → ℝ)
    (target : (PrincipalTupleIndex B h → Option α → ZMod m) → V → ℝ) (φ : V → ℂ)
    (hW : ∀ y, (principalTupleWeights (α := α) B h L hL).weight y ≠ 0 → ∀ v ∈ t, 0 ≤ W y v)
    (hφ : ∀ v ∈ t, ‖φ v‖ ≤ 1)
    (hbox : ∀ v ∈ t, ∀ a i, |((spatialStar (out v a) i : ℤ) : ℝ)/H a| ≤ 1)
    (hcoeff : ∀ rr v, v ∈ t →
      |(principalResidueWeights B h L hL m hm rr hsize).mean (fun y => W y v)-target rr v| ≤ ε) :
    let P := selectedSpatialPivot root (scalarCubeDifferenceMatrix x) s
    let F := selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) s
    let hP := goodScalarKernelTuple_spatial_det_ne_zero s x root
      (one_div_pos.mpr (by exact_mod_cast hM)) hx
    let f := fun a => smoothSpatialKernelDensity s root (scalarCubeDifferenceMatrix x) hP
      (H a) ℓ (hH a) (by exact_mod_cast hℓ)
    let G := (m : ℝ)^Fintype.card (Unit ⊕ α)
    let E := smoothSpatialError N s M ℓ ρ ξ
    let source := principalTupleWeights (α := α) B h L hL
    let residues := source.fiberLaw (principalResidueLabel m)
    let site := fun rr v => ∏ a, spatialSiteApprox P
      (Matrix.fromCols F (liftResidueMatrix (principalSpatialResidueColumns m (c a) (index a) rr)))
      m (f a) (H a) 1 r (out v a)
    ‖source.complexMean (fun y => 𝔼 v ∈ t, (W y v : ℂ)*
        (((∏ a, ∏ _i : Unit ⊕ α, H a)*
          (smoothVectorSpatialOutputLaw root (scalarCubeDifferenceMatrix x)
            (fun a => principalSpatialColumns (c a) (index a) y) H ℓ Q hH
            (by exact_mod_cast hℓ) hQ (out v)).toReal : ℝ) : ℂ)*φ v) -
      (∑ rr, 𝔼 v ∈ t, ((residues.weight rr*target rr v : ℝ) : ℂ)*site rr v*φ v)‖ ≤
      (Fintype.card A*(E+4*G*smoothSpatialDensityLip s M*r)*(1+G*smoothSpatialDensityCap s M+E)^Fintype.card A)*
        source.mean (fun y => 𝔼 v ∈ t, W y v) +
        ε*residues.mean (fun rr => 𝔼 v ∈ t, ‖site rr v‖) := by
  dsimp only
  refine principal_mixed_comparison B h L hL m hm hsize t W target _ _ φ hW hφ ?_ hcoeff
  intro y _ v hv
  exact principalVectorSpatial_site_error s x root hM hℓ hx hroot m hp c index H Q hH hQ
    hξ0 hξ1 hwidth hρ hscale hscaleQ hlarge hr y (out v) (hbox v hv)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.PrincipalMixedMassBound
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem pmf_sum_toReal_le_one {X : Type*} (p : PMF X) (s : Finset X) :
    (∑ x ∈ s, (p x).toReal) ≤ 1 := by
  have h : (∑ x ∈ s, p x) ≤ 1 := (ENNReal.sum_le_tsum s).trans_eq p.tsum_coe
  have hr := ENNReal.toReal_mono ENNReal.one_ne_top h
  simpa only [ENNReal.toReal_sum (fun x _ => p.apply_ne_top x), ENNReal.toReal_one] using hr

theorem scaledPMF_expect_le {X : Type*} (p : PMF X) (s : Finset X)
    {S : ℝ} (hS : 0 ≤ S) : (𝔼 x ∈ s, S*(p x).toReal) ≤ S/s.card := by
  rw [Finset.expect_eq_sum_div_card, ← Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (pmf_sum_toReal_le_one p s) hS

theorem scaledPMF_expect_le_one {X : Type*} (p : PMF X) (s : Finset X)
    {S : ℝ} (hS : 0 ≤ S) (hcard : S ≤ s.card) : (𝔼 x ∈ s, S*(p x).toReal) ≤ 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · exact (scaledPMF_expect_le p s hS).trans ((div_le_one (by exact_mod_cast hs.card_pos)).mpr hcard)

theorem scaledPMF_product_expect_le_one {X Y : Type*} (p : PMF Y) (s : Finset X) (t : Finset Y)
    {S : ℝ} (hS : 0 ≤ S) (hcard : S ≤ t.card) :
    (𝔼 v ∈ s ×ˢ t, S*(p v.2).toReal) ≤ 1 := by
  rw [Finset.expect_product]
  exact finite_expect_le_of_nonneg_bound s _ zero_le_one (fun _ _ => scaledPMF_expect_le_one p t hS hcard)

theorem scaledPMF_product_mean_le_one {Ω X Y : Type*} [Fintype Ω]
    (q : FiniteProbabilityWeights Ω) (p : Ω → PMF Y) (s : Finset X) (t : Finset Y)
    {S : ℝ} (hS : 0 ≤ S) (hcard : S ≤ t.card) :
    q.mean (fun y => 𝔼 v ∈ s ×ˢ t, S*(p y v.2).toReal) ≤ 1 :=
  finiteMean_le_of_support q _ (fun y _ => scaledPMF_product_expect_le_one (p y) s t hS hcard)

theorem jointCoefficientWindow_card {Q : Type*} [Fintype Q] [DecidableEq Q]
    {I : Q → Type*} [∀ q, Fintype (I q)] [∀ q, DecidableEq (I q)]
    (H : Q → ℝ) (T : ∀ q, I q → ℕ) (hH : ∀ q, 0 ≤ H q)
    (hT : ∀ q i, H q ≤ 2*(T q i : ℝ)+1) :
    (∏ q, H q^Fintype.card (I q)) ≤
      (Fintype.piFinset (fun q => centeredIntegerBox (T q))).card := by
  simp only [Fintype.card_piFinset, card_centeredIntegerBox, Nat.cast_prod, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one]
  apply Finset.prod_le_prod₀ (fun q _ => pow_nonneg (hH q) _)
  intro q _
  calc
    _ = ∏ _i : I q, H q := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hH q) (fun i _ => hT q i)

theorem jointCoefficientWindow_mass {Q : Type*} [Fintype Q] [DecidableEq Q]
    {I : Q → Type*} [∀ q, Fintype (I q)] [∀ q, DecidableEq (I q)]
    (p : PMF (∀ q, I q → ℤ)) (H : Q → ℝ) (T : ∀ q, I q → ℕ) (hH : ∀ q, 0 ≤ H q)
    (hT : ∀ q i, H q ≤ 2*(T q i : ℝ)+1) :
    (𝔼 v ∈ Fintype.piFinset (fun q => centeredIntegerBox (T q)),
      (∏ q, H q^Fintype.card (I q))*(p v).toReal) ≤ 1 :=
  scaledPMF_expect_le_one p _ (Finset.prod_nonneg (fun q _ => pow_nonneg (hH q) _))
    (jointCoefficientWindow_card H T hH hT)

theorem jointCoefficientWindow_scaled_mass {Q : Type*} [Fintype Q] [DecidableEq Q]
    {I : Q → Type*} [∀ q, Fintype (I q)] [∀ q, DecidableEq (I q)]
    (p : PMF (∀ q, I q → ℤ)) (H R : Q → ℝ) (hH : ∀ q, 0 ≤ H q) (hR : ∀ q, 1 ≤ R q) :
    (𝔼 v ∈ Fintype.piFinset (fun q => centeredIntegerBox (fun _ : I q => ⌈R q*H q⌉₊)),
      (∏ q, H q^Fintype.card (I q))*(p v).toReal) ≤ 1 := by
  apply jointCoefficientWindow_mass p H _ hH
  intro q _
  have hc := Nat.le_ceil (R q*H q)
  have hmul := mul_le_mul_of_nonneg_right (hR q) (hH q)
  nlinarith [Nat.cast_nonneg (α := ℝ) ⌈R q*H q⌉₊]

theorem jointCoefficientWindow_contains {Q : Type*} [Fintype Q] [DecidableEq Q]
    {I : Q → Type*} [∀ q, Fintype (I q)] [∀ q, DecidableEq (I q)]
    (H R : Q → ℝ) (v : ∀ q, I q → ℤ) (hv : ∀ q i, |(v q i : ℝ)| ≤ R q*H q) :
    v ∈ Fintype.piFinset (fun q => centeredIntegerBox (fun _ : I q => ⌈R q*H q⌉₊)) := by
  apply Fintype.mem_piFinset.mpr
  intro q
  apply (mem_centeredIntegerBox _ _).mpr
  intro i
  have hc := (hv q i).trans (Nat.le_ceil (R q*H q))
  exact_mod_cast hc

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem norm_nonneg_finite_test_le_mass {V : Type*} (s : Finset V)
    (c : V → ℝ) (φ : V → ℂ) (hc : ∀ v ∈ s, 0 ≤ c v)
    (hφ : ∀ v ∈ s, ‖φ v‖ ≤ 1) :
    ‖∑ v ∈ s, (c v : ℂ) * φ v‖ ≤ ∑ v ∈ s, c v := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro v hv
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc v hv)]
  exact (mul_le_mul_of_nonneg_left (hφ v hv) (hc v hv)).trans_eq (mul_one _)

theorem pmf_proxy_norm_mass {V : Type*} (p : PMF V) (s : Finset V)
    (b : V → ℂ) {δ : ℝ}
    (he : ∀ v ∈ s, ‖((p v).toReal : ℂ) - b v‖ ≤ δ) :
    (∑ v ∈ s, ‖b v‖) ≤ 1 + δ * s.card := by
  have hb (v) (hv : v ∈ s) : ‖b v‖ ≤ (p v).toReal + δ := by
    have ht := norm_add_le (b v - ((p v).toReal : ℂ)) ((p v).toReal : ℂ)
    rw [sub_add_cancel, norm_sub_rev, Complex.norm_real,
      Real.norm_of_nonneg ENNReal.toReal_nonneg] at ht
    linarith [he v hv]
  calc
    _ ≤ ∑ v ∈ s, ((p v).toReal + δ) := Finset.sum_le_sum hb
    _ = (∑ v ∈ s, (p v).toReal) + δ * s.card := by
      rw [Finset.sum_add_distrib]
      simp [mul_comm]
    _ ≤ 1 + δ * s.card := add_le_add (pmf_sum_toReal_le_one p s) le_rfl

theorem FiniteProbabilityWeights.complexMean_finset_sum {X V : Type*} [Fintype X]
    (p : FiniteProbabilityWeights X) (s : Finset V) (f : V → X → ℂ) :
    p.complexMean (fun x => ∑ v ∈ s, f v x) = ∑ v ∈ s, p.complexMean (f v) := by
  simp only [FiniteProbabilityWeights.complexMean, Finset.mul_sum]
  exact Finset.sum_comm

end Erdos3

end

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

theorem norm_reference_density_error_normalized {Ω V : Type*} [Fintype Ω] [Fintype V]
    (p : FiniteProbabilityWeights Ω) (source : Ω → ℂ) (factor : V → ℂ)
    (g : Ω → V → ℝ) (proxy error : V → ℝ) {δ Z : ℝ} (hZ : 0 < Z)
    (hfirst : ∀ w, p.weight w ≠ 0 →
      ‖source w / (Z : ℂ) - (∑ v, factor v * (g w v : ℂ)) / (Z : ℂ)‖ ≤ δ)
    (hcoeff : ∀ v, |p.mean (fun w => g w v) - proxy v| ≤ error v) :
    ‖p.complexMean source / (Z : ℂ) - (∑ v, factor v * (proxy v : ℂ)) / (Z : ℂ)‖ ≤
      δ + (∑ v, ‖factor v‖ * error v) / Z := by
  have hdiv (f : Ω → ℂ) : p.complexMean (fun w => f w / (Z : ℂ)) =
      p.complexMean f / (Z : ℂ) := by
    simp only [complexMean, mul_div_assoc, Finset.sum_div]
  have h₁ := p.norm_complexMean_sub_le (fun w => source w / (Z : ℂ))
    (fun w => (∑ v, factor v * (g w v : ℂ)) / (Z : ℂ)) (fun _ => δ) hfirst
  rw [hdiv, hdiv, p.mean_const] at h₁
  have heq : p.complexMean (fun w => ∑ v, factor v * (g w v : ℂ)) =
      ∑ v, factor v * (p.mean (fun w => g w v) : ℂ) := by
    rw [p.complexMean_finset_sum]
    simp_rw [p.complexMean_mul_left, p.complexMean_ofReal]
  have h₂ : ‖p.complexMean (fun w => ∑ v, factor v * (g w v : ℂ)) / (Z : ℂ) -
      (∑ v, factor v * (proxy v : ℂ)) / (Z : ℂ)‖ ≤
      (∑ v, ‖factor v‖ * error v) / Z := by
    rw [heq, ← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ]
    apply div_le_div_of_nonneg_right _ hZ.le
    rw [← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro v _
    rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hcoeff v) (norm_nonneg _)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₂)

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

theorem norm_reference_density_variable_error_normalized {Ω V : Type*} [Fintype Ω] [Fintype V]
    (p : FiniteProbabilityWeights Ω) (source : Ω → ℂ) (factor : V → ℂ)
    (g : Ω → V → ℝ) (proxy error : V → ℝ) (δ : Ω → ℝ) {Z : ℝ} (hZ : 0 < Z)
    (hfirst : ∀ w, p.weight w ≠ 0 →
      ‖source w / (Z : ℂ) - (∑ v, factor v * (g w v : ℂ)) / (Z : ℂ)‖ ≤ δ w)
    (hcoeff : ∀ v, |p.mean (fun w => g w v) - proxy v| ≤ error v) :
    ‖p.complexMean source / (Z : ℂ) - (∑ v, factor v * (proxy v : ℂ)) / (Z : ℂ)‖ ≤
      p.mean δ + (∑ v, ‖factor v‖ * error v) / Z := by
  have hdiv (f : Ω → ℂ) : p.complexMean (fun w => f w / (Z : ℂ)) =
      p.complexMean f / (Z : ℂ) := by
    simp only [complexMean, mul_div_assoc, Finset.sum_div]
  have h₁ := p.norm_complexMean_sub_le (fun w => source w / (Z : ℂ))
    (fun w => (∑ v, factor v * (g w v : ℂ)) / (Z : ℂ)) δ hfirst
  rw [hdiv, hdiv] at h₁
  have h₂ := p.norm_reference_density_error_normalized
    (fun w => ∑ v, factor v * (g w v : ℂ)) factor g proxy error (δ := 0) hZ
    (by intro w _; simp only [sub_self, norm_zero, le_refl]) hcoeff
  simp only [zero_add] at h₂
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₂)

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3

open scoped BigOperators

theorem principalSpatial_mixed_mass_bound {D A α J N V W : Type*}
    [Fintype D] [DecidableEq D] [Fintype A] [Fintype α] [DecidableEq α]
    [Fintype J] [DecidableEq J] [Fintype N] [DecidableEq N]
    (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)] (h : D → ℕ)
    (L : PrincipalTupleIndex B h → ℕ) (hL : ∀ j, 0 < L j)
    {ℓ M : ℕ} {ρ ξ r ε S : ℝ} (s : α ↪ J)
    (x : J → IntegerScalarCubeBox α ℓ) (root : J → ℤ)
    (hM : 0 < M) (hℓ : 0 < ℓ) (hx : GoodScalarKernelTuple s (1/(M : ℝ)) M x)
    (hroot : ∀ j, |root j| ≤ (ℓ : ℤ)) (m : ℕ) [NeZero m] (hm : 0 < m)
    (hsize : ∀ j, (Fintype.card α+1)*m ≤ L j)
    (hp : integerScalarLattice (Unit ⊕ α) (m : ℤ) ≤
      pivotFullImage (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) s)
        (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) s))
    (c : A → N → ℤ) (index : A → N → PrincipalTupleIndex B h)
    (H : A → ℝ) (Q : A → N → ℝ) (hH : ∀ a, 0 < H a) (hQ : ∀ a n, 0 < Q a n)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (hwidth : ∀ a n, ((|c a n| : ℤ)+(L (index a n) : ℤ) : ℝ)*Q a n ≤ ξ*H a)
    (hρ : 0 < ρ) (hscale : ∀ a, ρ ≤ H a/ℓ) (hscaleQ : ∀ a n, ρ ≤ Q a n)
    (hlarge : smoothSpatialMeshThreshold α J N ℓ ≤ ρ) (hr : 0 < r) (hε : 0 ≤ ε)
    (tv : Finset V) (tw : Finset W) (out : V → A → (Unit ⊕ α) → ℤ)
    (coefficient : PrincipalIntegerTuples B h α L → PMF W) (hS : 0 ≤ S) (hcard : S ≤ tw.card)
    (target : (PrincipalTupleIndex B h → Option α → ZMod m) → W → ℝ) (φ : V × W → ℂ)
    (hφ : ∀ v ∈ tv ×ˢ tw, ‖φ v‖ ≤ 1)
    (hbox : ∀ v ∈ tv, ∀ a i, |((spatialStar (out v a) i : ℤ) : ℝ)/H a| ≤ 1)
    (hcoeff : ∀ rr w, w ∈ tw →
      |(principalResidueWeights B h L hL m hm rr hsize).mean
        (fun y => S*(coefficient y w).toReal)-target rr w| ≤ ε) :
    let P := selectedSpatialPivot root (scalarCubeDifferenceMatrix x) s
    let F := selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) s
    let hP := goodScalarKernelTuple_spatial_det_ne_zero s x root
      (one_div_pos.mpr (by exact_mod_cast hM)) hx
    let f := fun a => smoothSpatialKernelDensity s root (scalarCubeDifferenceMatrix x) hP
      (H a) ℓ (hH a) (by exact_mod_cast hℓ)
    let G := (m : ℝ)^Fintype.card (Unit ⊕ α)
    let E := smoothSpatialError N s M ℓ ρ ξ
    let source := principalTupleWeights (α := α) B h L hL
    let residues := source.fiberLaw (principalResidueLabel m)
    let site := fun rr v => ∏ a, spatialSiteApprox P
      (Matrix.fromCols F (liftResidueMatrix (principalSpatialResidueColumns m (c a) (index a) rr)))
      m (f a) (H a) 1 r (out v a)
    ‖source.complexMean (fun y => 𝔼 v ∈ tv ×ˢ tw, ((S*(coefficient y v.2).toReal : ℝ) : ℂ)*
        (((∏ a, ∏ _i : Unit ⊕ α, H a)*
          (smoothVectorSpatialOutputLaw root (scalarCubeDifferenceMatrix x)
            (fun a => principalSpatialColumns (c a) (index a) y) H ℓ Q hH
            (by exact_mod_cast hℓ) hQ (out v.1)).toReal : ℝ) : ℂ)*φ v) -
      (∑ rr, 𝔼 v ∈ tv ×ˢ tw, ((residues.weight rr*target rr v.2 : ℝ) : ℂ)*site rr v.1*φ v)‖ ≤
      Fintype.card A*(E+4*G*smoothSpatialDensityLip s M*r)*(1+G*smoothSpatialDensityCap s M+E)^Fintype.card A +
        ε*(G*smoothSpatialDensityCap s M)^Fintype.card A := by
  dsimp only
  have hbox' (v : V × W) (hv : v ∈ tv ×ˢ tw) := hbox v.1 (Finset.mem_product.mp hv).1
  have he := principalSpatial_mixed_comparison B h L hL s x root hM hℓ hx hroot m hm hsize hp
    c index H Q hH hQ hξ0 hξ1 hwidth hρ hscale hscaleQ hlarge hr (tv ×ˢ tw) (fun v => out v.1)
    (fun y v => S*(coefficient y v.2).toReal) (fun rr v => target rr v.2) φ
    (fun _ _ _ _ => mul_nonneg hS ENNReal.toReal_nonneg) hφ hbox'
    (fun rr v hv => hcoeff rr v.2 (Finset.mem_product.mp hv).2)
  have hmass := scaledPMF_product_mean_le_one (principalTupleWeights (α := α) B h L hL)
    coefficient tv tw hS hcard
  have hsite := smoothSpatialSite_mean_norm_le s x root hM hℓ hx hroot m hp H hH zero_lt_one hr
    ((principalTupleWeights (α := α) B h L hL).fiberLaw (principalResidueLabel m)) (tv ×ˢ tw)
    (fun v => out v.1) (fun rr a => principalSpatialResidueColumns m (c a) (index a) rr) hbox'
  have hE := smoothSpatialError_nonneg N s M ℓ hρ.le hξ0
  have hC := smoothSpatialDensityCap_nonneg s M
  have hK := smoothSpatialDensityLip_nonneg s M
  apply he.trans
  calc
    _ ≤ _*1+ε*((m : ℝ)^Fintype.card (Unit ⊕ α)*smoothSpatialDensityCap s M)^Fintype.card A :=
      add_le_add (mul_le_mul_of_nonneg_left hmass (by positivity)) (mul_le_mul_of_nonneg_left hsite hε)
    _ = _ := by rw [mul_one]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedEnormousProfiles
noncomputable section
namespace OAI

section

namespace Erdos3

theorem canonicalPrincipal_normalization {D G Z α : Type*} {B : D → Type*} {h : D → ℕ}
    (extra : G → Option α → Z) (zi : Z → ℤ) (zr : Z → ℝ) (T : G → ℝ)
    (hfixed : ∀ g a, (zi (extra g a) : ℝ)/T g = zr (extra g a))
    (L : PrincipalTupleIndex B h → ℕ) (y : PrincipalIntegerTuples B h α L)
    (k : SamplerTupleIndex G B h) (a : Option α) :
    ((Sum.elim zi (principalTupleIntegers y) (canonicalTupleInput extra k a) : ℤ) : ℝ) /
        Sum.elim T (fun j => (L j : ℝ)) k =
      Sum.elim zr (principalTupleNormalized L y) (canonicalTupleInput extra k a) := by
  cases k with
  | inl g => exact hfixed g a
  | inr j =>
    rcases j with ⟨d, b, v⟩
    rfl

theorem canonicalFrozenPrincipal_normalization {D G α : Type*} {B : D → Type*} {h : D → ℕ}
    (zi : G × Option α → ℤ) (T : G → ℝ)
    (L : PrincipalTupleIndex B h → ℕ) (y : PrincipalIntegerTuples B h α L)
    (k : SamplerTupleIndex G B h) (a : Option α) :
    ((Sum.elim zi (principalTupleIntegers y) (canonicalTupleInput (fun g a => (g,a)) k a) : ℤ) : ℝ) /
        Sum.elim T (fun j => (L j : ℝ)) k =
      Sum.elim (fun z => (zi z : ℝ)/T z.1) (principalTupleNormalized L y)
        (canonicalTupleInput (fun g a => (g,a)) k a) :=
  canonicalPrincipal_normalization (fun g a => (g,a)) zi (fun z => (zi z : ℝ)/T z.1) T
    (fun _ _ => rfl) L y k a

theorem principalTupleResidues_has_lift {D α : Type*} {B : D → Type*} {h : D → ℕ}
    (m : ℕ) (r : PrincipalTupleIndex B h → Option α → ZMod m) :
    ∃ ref : JointBlockParameter B h α → ℤ, integerResidueMap _ m ref = principalTupleResidues r :=
  integerResidueMap_surjective _ m (principalTupleResidues r)

end Erdos3

end

section

namespace Erdos3

theorem principalTupleNormalized_norm_le {D α : Type*}
    [Fintype D] [Fintype α] [DecidableEq α]
    (B : D → Type*) [∀ d, Fintype (B d)] (h : D → ℕ)
    (L : PrincipalTupleIndex B h → ℕ) (hL : ∀ j, 0 < L j)
    (y : PrincipalIntegerTuples B h α L) : ‖principalTupleNormalized L y‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro a
  exact (norm_le_pi_norm (fun i => (y ⟨a.1, a.2.1, a.2.2.1⟩ i : ℝ)/L ⟨a.1, a.2.1, a.2.2.1⟩) a.2.2.2).trans
    (integerScalarCubeBox_normalized_norm_le (hL _) (y _))

theorem mappedPrincipal_normalized_bound {Z K D α : Type*}
    [Fintype D] [Fintype α] [DecidableEq α]
    (B : D → Type*) [∀ d, Fintype (B d)] (h : D → ℕ)
    (L : PrincipalTupleIndex B h → ℕ) (hL : ∀ j, 0 < L j)
    (input : K → Option α → Z ⊕ JointBlockParameter B h α)
    (zi : Z → ℤ) (zr : Z → ℝ) (hz : ∀ j, |zr j| ≤ 1) (T : K → ℝ)
    (y : PrincipalIntegerTuples B h α L)
    (hn : ∀ k a, ((Sum.elim zi (principalTupleIntegers y) (input k a) : ℤ) : ℝ)/T k =
      Sum.elim zr (principalTupleNormalized L y) (input k a)) :
    ∀ k a, |((Sum.elim zi (principalTupleIntegers y) (input k a) : ℤ) : ℝ)/T k| ≤ 1 := by
  intro k a
  rw [hn]
  cases input k a with
  | inl j => exact hz j
  | inr j =>
    exact (norm_le_pi_norm (principalTupleNormalized L y) j).trans
      (principalTupleNormalized_norm_le B h L hL y)

theorem goodScalarKernelTuple_mapped_control {α K O N V Z X : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] [DecidableEq K]
    [Fintype O] [DecidableEq O] [Fintype N] [DecidableEq N]
    {ℓ B : ℕ} {κ : ℝ} (hℓ : 0 < ℓ) (selection : α → K) (hκ : 0 < κ)
    (x : K → IntegerScalarCubeBox α ℓ) (hx : GoodScalarKernelTuple selection κ B x)
    (degree : ℕ) (rows : O → Finset α) (hr : Function.Injective rows)
    (hrows : ∀ o, (rows o).card ≤ degree) :
    ∃ s : O ↪ BoundedIntegerExponent K degree, ∀ H : ℝ, 0 < H →
      ∀ (e : N → V →₀ ℕ) (input : V → Option α → Z ⊕ X) (z : Z → ℤ) (y : X → ℤ) (T : V → ℝ),
      (∀ v, 0 < T v) → (∀ v, T v ≤ (ℓ : ℝ)) →
      (∀ n, (e n).sum (fun _ d => d) ≤ degree) →
      (∀ v a, |((Sum.elim z y (input v a) : ℤ) : ℝ)/T v| ≤ 1) →
      CoefficientFiberControl
        (Matrix.fromCols (scalarKernelIntegerJet x degree rows) (integerMappedJetMatrix e input z rows y))
        (s.trans Function.Embedding.inl)
        (Sum.elim (kernelJetCoefficientScale K degree ℓ H) (fun n => H/monomialScale T (e n)))
        H ℓ degree (kernelJetEntryAllowance (Fintype.card α) degree)
        (kernelJetInverseAllowance (Fintype.card α) (Fintype.card K) (Fintype.card O) degree κ)
        (((B^degree)^Fintype.card O : ℕ) : ℝ) := by
  obtain ⟨s, hs⟩ := goodScalarKernelTuple_monomial_control (N := N) (V := V)
    hℓ selection hκ x hx degree rows hr hrows
  refine ⟨s, fun H hH e input z y T hT hTℓ he hn => ?_⟩
  exact hs H hH (fun v => Sum.elim z y (input v none))
    (fun i v => Sum.elim z y (input v (some i))) e T hT hTℓ he
    (fun v => hn v none) (fun i v => hn v (some i))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem FiniteProbabilityWeights.scaled_condition_complexMean {X : Type*}
    [Fintype X] [DecidableEq X] (p : FiniteProbabilityWeights X) (G : Finset X)
    (hG : 0 < p.mass G) (f : X → ℂ) :
    (p.mass G : ℂ) * (p.condition G hG).complexMean f =
      p.complexMean (fun x => if x ∈ G then f x else 0) := by
  unfold FiniteProbabilityWeights.complexMean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  have hM : (p.mass G : ℂ) ≠ 0 := by exact_mod_cast hG.ne'
  by_cases hx : x ∈ G
  · simp only [FiniteProbabilityWeights.condition, hx, ite_true, Complex.ofReal_div]
    field_simp
  · simp [FiniteProbabilityWeights.condition, hx]

theorem FiniteProbabilityWeights.complexMean_disintegrate {X R : Type*}
    [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]
    (p : FiniteProbabilityWeights X) (F : X → R)
    (hp : ∀ r, 0 < p.mass (Finset.univ.filter (fun x => F x = r))) (f : R → X → ℂ) :
    p.complexMean (fun x => f (F x) x) =
      (p.fiberLaw F).complexMean (fun r =>
        (p.condition (Finset.univ.filter (fun x => F x = r)) (hp r)).complexMean (f r)) := by
  change _ = ∑ r, ((p.fiberLaw F).weight r : ℂ) * _
  simp_rw [p.fiberLaw_weight_eq_mass, p.scaled_condition_complexMean]
  unfold FiniteProbabilityWeights.complexMean
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.mul_sum]
  simp

theorem principalTuple_complex_disintegrate {D α : Type*}
    [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
    (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)] (h : D → ℕ)
    (L : PrincipalTupleIndex B h → ℕ) (hL : ∀ j, 0 < L j) (m : ℕ) [NeZero m] (hm : 0 < m)
    (hsize : ∀ j, (Fintype.card α+1)*m ≤ L j)
    (f : (PrincipalTupleIndex B h → Option α → ZMod m) → PrincipalIntegerTuples B h α L → ℂ) :
    (principalTupleWeights (α := α) B h L hL).complexMean (fun y => f (principalResidueLabel m y) y) =
      ((principalTupleWeights (α := α) B h L hL).fiberLaw (principalResidueLabel m)).complexMean
        (fun r => (principalResidueWeights B h L hL m hm r hsize).complexMean (f r)) := by
  classical
  simpa only [principalResidueWeights_eq_condition] using
    (principalTupleWeights (α := α) B h L hL).complexMean_disintegrate
      (principalResidueLabel m) (fun r => principalResidueCell_mass_pos B h L hL m hm r hsize) f

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {D α : Type*} {B : D → Type*} {h : D → ℕ}

def principalAxisLength (P : D → Prop) (L : PrincipalTupleIndex B h → ℕ) :
    PrincipalTupleIndex (fun d : {d // P d} => B d.val) (fun d => h d.val) → ℕ :=
  fun j => L ⟨j.1.val, j.2⟩

abbrev PrincipalAxisTuples (P : D → Prop) (L : PrincipalTupleIndex B h → ℕ) :=
  PrincipalIntegerTuples (fun d : {d // P d} => B d.val) (fun d => h d.val) α
    (principalAxisLength P L)

def principalAxisRestrict (P : D → Prop) {L : PrincipalTupleIndex B h → ℕ}
    (y : PrincipalIntegerTuples B h α L) : PrincipalAxisTuples (α := α) P L :=
  fun j => y ⟨j.1.val, j.2⟩

def principalAxisJoin (P : D → Prop) [DecidablePred P] {L : PrincipalTupleIndex B h → ℕ}
    (u : PrincipalAxisTuples (α := α) P L) (v : PrincipalAxisTuples (α := α) (fun d => ¬P d) L) :
    PrincipalIntegerTuples B h α L :=
  fun j => if hp : P j.1 then u ⟨⟨j.1, hp⟩, j.2⟩ else v ⟨⟨j.1, hp⟩, j.2⟩

theorem principalAxisRestrict_join_left (P : D → Prop) [DecidablePred P]
    {L : PrincipalTupleIndex B h → ℕ}
    (u : PrincipalAxisTuples (α := α) P L) (v : PrincipalAxisTuples (α := α) (fun d => ¬P d) L) :
    principalAxisRestrict P (principalAxisJoin P u v) = u := by
  funext j
  rcases j with ⟨⟨d, hd⟩, bv⟩
  simp only [principalAxisRestrict, principalAxisJoin, hd, ↓reduceDIte]

theorem principalAxisRestrict_join_right (P : D → Prop) [DecidablePred P]
    {L : PrincipalTupleIndex B h → ℕ}
    (u : PrincipalAxisTuples (α := α) P L) (v : PrincipalAxisTuples (α := α) (fun d => ¬P d) L) :
    principalAxisRestrict (fun d => ¬P d) (principalAxisJoin P u v) = v := by
  funext j
  rcases j with ⟨⟨d, hd⟩, bv⟩
  simp only [principalAxisRestrict, principalAxisJoin, hd, ↓reduceDIte]

theorem principalAxisJoin_restrict (P : D → Prop) [DecidablePred P]
    {L : PrincipalTupleIndex B h → ℕ} (y : PrincipalIntegerTuples B h α L) :
    principalAxisJoin P (principalAxisRestrict P y) (principalAxisRestrict (fun d => ¬P d) y) = y := by
  funext j
  simp only [principalAxisJoin, principalAxisRestrict]
  split <;> rfl

def principalAxisPartitionEquiv (P : D → Prop) [DecidablePred P]
    (L : PrincipalTupleIndex B h → ℕ) :
    PrincipalIntegerTuples B h α L ≃
      PrincipalAxisTuples (α := α) P L × PrincipalAxisTuples (α := α) (fun d => ¬P d) L where
  toFun y := (principalAxisRestrict P y, principalAxisRestrict (fun d => ¬P d) y)
  invFun y := principalAxisJoin P y.1 y.2
  left_inv := principalAxisJoin_restrict P
  right_inv y := Prod.ext (principalAxisRestrict_join_left P y.1 y.2)
    (principalAxisRestrict_join_right P y.1 y.2)

variable [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
variable [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]

theorem principalTupleWeights_partition_weight (P : D → Prop) [DecidablePred P]
    (L : PrincipalTupleIndex B h → ℕ) (hL : ∀ j, 0 < L j) (y : PrincipalIntegerTuples B h α L) :
    (principalTupleWeights B h L hL).weight y =
      (principalTupleWeights (fun d : {d // P d} => B d.val) (fun d => h d.val)
        (principalAxisLength P L) (fun j => hL ⟨j.1.val, j.2⟩)).weight (principalAxisRestrict P y) *
      (principalTupleWeights (fun d : {d // ¬P d} => B d.val) (fun d => h d.val)
        (principalAxisLength (fun d => ¬P d) L) (fun j => hL ⟨j.1.val, j.2⟩)).weight
          (principalAxisRestrict (fun d => ¬P d) y) := by
  simp only [principalTupleWeights, FiniteProbabilityWeights.pi, principalAxisRestrict,
    principalAxisLength, Fintype.prod_sigma]
  exact (Fintype.prod_subtype_mul_prod_subtype P
    (fun d => ∏ j : B d × Fin (h d),
      (integerScalarCubeWeights α (L ⟨d, j⟩) (hL ⟨d, j⟩)).weight (y ⟨d, j⟩))).symm

theorem principalTupleWeights_partition (P : D → Prop) [DecidablePred P]
    (L : PrincipalTupleIndex B h → ℕ) (hL : ∀ j, 0 < L j) (f : PrincipalIntegerTuples B h α L → ℂ) :
    (principalTupleWeights B h L hL).complexMean f =
      (principalTupleWeights (fun d : {d // P d} => B d.val) (fun d => h d.val)
        (principalAxisLength P L) (fun j => hL ⟨j.1.val, j.2⟩)).complexMean (fun u =>
      (principalTupleWeights (fun d : {d // ¬P d} => B d.val) (fun d => h d.val)
        (principalAxisLength (fun d => ¬P d) L) (fun j => hL ⟨j.1.val, j.2⟩)).complexMean
          (fun v => f (principalAxisJoin P u v))) := by
  let p := principalTupleWeights (α := α) (fun d : {d // P d} => B d.val) (fun d => h d.val)
    (principalAxisLength P L) (fun j => hL ⟨j.1.val, j.2⟩)
  let q := principalTupleWeights (α := α) (fun d : {d // ¬P d} => B d.val) (fun d => h d.val)
    (principalAxisLength (fun d => ¬P d) L) (fun j => hL ⟨j.1.val, j.2⟩)
  calc
    _ = ∑ z : PrincipalAxisTuples (α := α) P L × PrincipalAxisTuples (α := α) (fun d => ¬P d) L,
        ((p.weight z.1 * q.weight z.2 : ℝ) : ℂ) * f (principalAxisJoin P z.1 z.2) := by
      apply Fintype.sum_equiv (principalAxisPartitionEquiv P L)
      intro y
      simp only [principalAxisPartitionEquiv, Equiv.coe_fn_mk, principalAxisJoin_restrict]
      rw [principalTupleWeights_partition_weight P L hL y]
    _ = _ := by
      simp only [FiniteProbabilityWeights.complexMean, Fintype.sum_prod_type,
        Complex.ofReal_mul, Finset.mul_sum, mul_assoc, p, q]

theorem principalTupleWeights_partition_residues (P : D → Prop) [DecidablePred P]
    (L : PrincipalTupleIndex B h → ℕ) (hL : ∀ j, 0 < L j) (m : ℕ) [NeZero m] (hm : 0 < m)
    (hsize : ∀ j : PrincipalTupleIndex (fun d : {d // ¬P d} => B d.val) (fun d => h d.val),
      (Fintype.card α+1)*m ≤ principalAxisLength (fun d => ¬P d) L j)
    (f : PrincipalIntegerTuples B h α L → ℂ) :
    (principalTupleWeights B h L hL).complexMean f =
      (principalTupleWeights (fun d : {d // P d} => B d.val) (fun d => h d.val)
        (principalAxisLength P L) (fun j => hL ⟨j.1.val, j.2⟩)).complexMean (fun u =>
      ((principalTupleWeights (α := α) (fun d : {d // ¬P d} => B d.val) (fun d => h d.val)
        (principalAxisLength (fun d => ¬P d) L) (fun j => hL ⟨j.1.val, j.2⟩)).fiberLaw
          (principalResidueLabel m)).complexMean (fun r =>
      (principalResidueWeights (fun d : {d // ¬P d} => B d.val) (fun d => h d.val)
        (principalAxisLength (fun d => ¬P d) L) (fun j => hL ⟨j.1.val, j.2⟩) m hm r hsize).complexMean
          (fun v => f (principalAxisJoin P u v)))) := by
  rw [principalTupleWeights_partition P L hL f]
  congr 1
  funext u
  exact principalTuple_complex_disintegrate _ _ _ _ m hm hsize
    (fun _ v => f (principalAxisJoin P u v))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem principalResidue_positive_witness {D α : Type*}
    [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
    (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)] (h : D → ℕ)
    (L : PrincipalTupleIndex B h → ℕ) (hL : ∀ j, 0 < L j) (m : ℕ) (hm : 0 < m)
    (hsize : ∀ j, (Fintype.card α+1)*m ≤ L j)
    (r : PrincipalTupleIndex B h → Option α → ZMod m) :
    ∃ y : PrincipalIntegerTuples B h α L, principalResidueLabel m y = r ∧
      (principalTupleWeights (α := α) B h L hL).weight y ≠ 0 := by
  classical
  by_contra hn
  push Not at hn
  have hz : (principalTupleWeights (α := α) B h L hL).mass
      (Finset.univ.filter (fun y => principalResidueLabel m y = r)) = 0 := by
    apply Finset.sum_eq_zero
    intro y hy
    exact hn y (Finset.mem_filter.mp hy).2
  have hp := principalResidueCell_mass_pos B h L hL m hm r hsize
  linarith

theorem principalRetained_test_comparison {D α V W : Type*}
    [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
    (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)] (h : D → ℕ)
    (L : PrincipalTupleIndex B h → ℕ) (hL : ∀ j, 0 < L j) (m : ℕ) [NeZero m] (hm : 0 < m)
    (hsize : ∀ j, (Fintype.card α+1)*m ≤ L j)
    (tv : Finset V) (tw : Finset W)
    (spatial : PrincipalIntegerTuples B h α L → PMF V)
    (site : (PrincipalTupleIndex B h → Option α → ZMod m) → V → ℂ)
    (c : PrincipalIntegerTuples B h α L → W → ℝ)
    (T : (PrincipalTupleIndex B h → Option α → ZMod m) → (W → ℂ) → ℂ)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hc : ∀ y, (principalTupleWeights (α := α) B h L hL).weight y ≠ 0 → ∀ w ∈ tw, 0 ≤ c y w)
    (hmass : ∀ y, (principalTupleWeights (α := α) B h L hL).weight y ≠ 0 → (∑ w ∈ tw, c y w) ≤ 1)
    (hspatial : ∀ y, (principalTupleWeights (α := α) B h L hL).weight y ≠ 0 →
      ∀ v ∈ tv, ‖((spatial y v).toReal : ℂ) - site (principalResidueLabel m y) v‖ ≤ δ)
    (hcoeff : ∀ r ψ, (∀ w ∈ tw, ‖ψ w‖ ≤ 1) →
      ‖(principalResidueWeights B h L hL m hm r hsize).complexMean
        (fun y => ∑ w ∈ tw, (c y w : ℂ) * ψ w) - T r ψ‖ ≤ ε)
    (φ : V → W → ℂ) (hφ : ∀ v ∈ tv, ∀ w ∈ tw, ‖φ v w‖ ≤ 1) :
    let p := principalTupleWeights (α := α) B h L hL
    let q := p.fiberLaw (principalResidueLabel m)
    ‖p.complexMean (fun y => ∑ v ∈ tv, ((spatial y v).toReal : ℂ) *
        (∑ w ∈ tw, (c y w : ℂ) * φ v w)) -
      q.complexMean (fun r => ∑ v ∈ tv, site r v * T r (φ v))‖ ≤
      δ * tv.card + (1 + δ * tv.card) * ε := by
  dsimp only
  let p := principalTupleWeights (α := α) B h L hL
  let q := p.fiberLaw (principalResidueLabel m)
  let C := fun y v => ∑ w ∈ tw, (c y w : ℂ) * φ v w
  have hC (y) (hy : p.weight y ≠ 0) (v) (hv : v ∈ tv) : ‖C y v‖ ≤ 1 :=
    (norm_nonneg_finite_test_le_mass tw (c y) (φ v) (hc y hy) (hφ v hv)).trans (hmass y hy)
  have hsite (r) : (∑ v ∈ tv, ‖site r v‖) ≤ 1 + δ * tv.card := by
    obtain ⟨y, hyr, hy⟩ := principalResidue_positive_witness B h L hL m hm hsize r
    apply pmf_proxy_norm_mass (spatial y) tv (site r)
    intro v hv
    simpa only [hyr] using hspatial y hy v hv
  have hfirst : ‖p.complexMean (fun y => ∑ v ∈ tv, ((spatial y v).toReal : ℂ) * C y v) -
      p.complexMean (fun y => ∑ v ∈ tv, site (principalResidueLabel m y) v * C y v)‖ ≤ δ * tv.card := by
    apply (p.norm_complexMean_sub_le _ _ (fun _ => δ * tv.card) ?_).trans_eq (p.mean_const _)
    intro y hy
    rw [← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _v ∈ tv, δ := by
        apply Finset.sum_le_sum
        intro v hv
        rw [← sub_mul, norm_mul]
        exact (mul_le_mul (hspatial y hy v hv) (hC y hy v hv) (norm_nonneg _) hδ).trans_eq (mul_one _)
      _ = δ * tv.card := by simp [mul_comm]
  have hmid : p.complexMean (fun y => ∑ v ∈ tv, site (principalResidueLabel m y) v * C y v) =
      q.complexMean (fun r => ∑ v ∈ tv, site r v *
        (principalResidueWeights B h L hL m hm r hsize).complexMean (fun y => C y v)) := by
    rw [principalTuple_complex_disintegrate B h L hL m hm hsize
      (fun r y => ∑ v ∈ tv, site r v * C y v)]
    simp_rw [FiniteProbabilityWeights.complexMean_finset_sum,
      FiniteProbabilityWeights.complexMean_mul_left]
    rfl
  have hsecond : ‖q.complexMean (fun r => ∑ v ∈ tv, site r v *
        (principalResidueWeights B h L hL m hm r hsize).complexMean (fun y => C y v)) -
      q.complexMean (fun r => ∑ v ∈ tv, site r v * T r (φ v))‖ ≤ (1 + δ * tv.card) * ε := by
    apply (q.norm_complexMean_sub_le _ _ (fun _ => (1 + δ * tv.card) * ε) ?_).trans_eq (q.mean_const _)
    intro r _
    rw [← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ v ∈ tv, ‖site r v‖ * ε := by
        apply Finset.sum_le_sum
        intro v hv
        rw [← mul_sub, norm_mul]
        exact mul_le_mul_of_nonneg_left (hcoeff r (φ v) (hφ v hv)) (norm_nonneg _)
      _ = (∑ v ∈ tv, ‖site r v‖) * ε := (Finset.sum_mul _ _ _).symm
      _ ≤ (1 + δ * tv.card) * ε := mul_le_mul_of_nonneg_right (hsite r) hε
  rw [hmid] at hfirst
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hfirst hsecond)

end Erdos3

end

section

namespace Erdos3

open scoped Classical

variable {D α : Type*} [Fintype α] [DecidableEq α]
variable (B : D → Type*) (h : D → ℕ)
variable (L H step : PrincipalTupleIndex B h → ℕ) (c : PrincipalTupleIndex B h → ℤ)
variable (hL : ∀ j, 0 < L j)
variable (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
  Finset.Ico (0 : ℤ) (L j : ℤ))

theorem containedProgressionTupleMap_axisJoin (P : D → Prop) [DecidablePred P]
    (u : PrincipalAxisTuples (α := α) P H)
    (v : PrincipalAxisTuples (α := α) (fun d => ¬P d) H) :
    containedProgressionTupleMap B h L H step c hL hsubset (principalAxisJoin P u v) =
      principalAxisJoin P
        (containedProgressionTupleMap (fun d : {d // P d} => B d.val) (fun d => h d.val)
          (principalAxisLength P L) (principalAxisLength P H) (principalAxisLength P step)
          (fun j => c ⟨j.1.val, j.2⟩) (fun j => hL ⟨j.1.val, j.2⟩)
          (fun j => hsubset ⟨j.1.val, j.2⟩) u)
        (containedProgressionTupleMap (fun d : {d // ¬P d} => B d.val) (fun d => h d.val)
          (principalAxisLength (fun d => ¬P d) L)
          (principalAxisLength (fun d => ¬P d) H)
          (principalAxisLength (fun d => ¬P d) step)
          (fun j => c ⟨j.1.val, j.2⟩) (fun j => hL ⟨j.1.val, j.2⟩)
          (fun j => hsubset ⟨j.1.val, j.2⟩) v) := by
  funext j
  by_cases hp : P j.1 <;>
    simp only [containedProgressionTupleMap, principalAxisJoin, principalAxisLength,
      hp, ↓reduceDIte]

end Erdos3

end

section

namespace Erdos3

variable {D G Z α : Type*} {B : D → Type*} {h : D → ℕ}

abbrev PrincipalAxisParameter (P : D → Prop) :=
  JointBlockParameter (fun d : {d // P d} => B d.val) (fun d => h d.val) α

def partitionedPrincipalInput (P : D → Prop) [DecidablePred P]
    (extra : G → Option α → Z) :
    SamplerTupleIndex G B h → Option α →
      (Z ⊕ PrincipalAxisParameter (B := B) (h := h) (α := α) P) ⊕
        PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d)
  | .inl g, a => .inl (.inl (extra g a))
  | .inr ⟨d, b, v⟩, a =>
      if hp : P d then .inl (.inr ⟨⟨d, hp⟩, b, v, a⟩) else .inr ⟨⟨d, hp⟩, b, v, a⟩

theorem partitionedPrincipalInput_value (P : D → Prop) [DecidablePred P]
    (extra : G → Option α → Z) (z : Z → ℤ) {L : PrincipalTupleIndex B h → ℕ}
    (u : PrincipalAxisTuples (α := α) P L) (v : PrincipalAxisTuples (α := α) (fun d => ¬P d) L)
    (k : SamplerTupleIndex G B h) (a : Option α) :
    Sum.elim (Sum.elim z (principalTupleIntegers u)) (principalTupleIntegers v)
        (partitionedPrincipalInput P extra k a) =
      Sum.elim z (principalTupleIntegers (principalAxisJoin P u v)) (canonicalTupleInput extra k a) := by
  rcases k with g | ⟨d, b, r⟩
  · rfl
  · by_cases hp : P d <;>
      simp [partitionedPrincipalInput, canonicalTupleInput, principalTupleIntegers, principalAxisJoin, hp]

theorem partitionedPrincipalInput_cube (P : D → Prop) [DecidablePred P]
    (extra : G → Option α → Z) (z : Z → ℤ) {L : PrincipalTupleIndex B h → ℕ}
    (u : PrincipalAxisTuples (α := α) P L) (v : PrincipalAxisTuples (α := α) (fun d => ¬P d) L) :
    integerMappedCubeTuple (partitionedPrincipalInput P extra)
        (Sum.elim z (principalTupleIntegers u)) (principalTupleIntegers v) =
      integerMappedCubeTuple (canonicalTupleInput extra) z (principalTupleIntegers (principalAxisJoin P u v)) := by
  unfold integerMappedCubeTuple
  congr 1
  · funext k
    exact partitionedPrincipalInput_value P extra z u v k none
  · funext a k
    exact partitionedPrincipalInput_value P extra z u v k (some a)

theorem partitionedPrincipalInput_normalized (P : D → Prop) [DecidablePred P]
    (extra : G → Option α → Z) (zi : Z → ℤ) (zr : Z → ℝ) (T : G → ℝ)
    (hfixed : ∀ g a, (zi (extra g a) : ℝ)/T g = zr (extra g a))
    (L : PrincipalTupleIndex B h → ℕ)
    (u : PrincipalAxisTuples (α := α) P L) (v : PrincipalAxisTuples (α := α) (fun d => ¬P d) L)
    (k : SamplerTupleIndex G B h) (a : Option α) :
    ((Sum.elim (Sum.elim zi (principalTupleIntegers u)) (principalTupleIntegers v)
        (partitionedPrincipalInput P extra k a) : ℤ) : ℝ) /
        Sum.elim T (fun j => (L j : ℝ)) k =
      Sum.elim (Sum.elim zr (principalTupleNormalized (principalAxisLength P L) u))
        (principalTupleNormalized (principalAxisLength (fun d => ¬P d) L) v)
        (partitionedPrincipalInput P extra k a) := by
  rcases k with g | ⟨d, b, r⟩
  · exact hfixed g a
  · by_cases hp : P d <;>
      simp [partitionedPrincipalInput, principalTupleNormalized, principalAxisLength, hp]

theorem partitionedPrincipalInput_frozen_bound [Fintype D] [∀ d, Fintype (B d)]
    [Fintype α] [DecidableEq α] (P : D → Prop) [DecidablePred P]
    (zr : Z → ℝ) (hz : ∀ j, |zr j| ≤ 1)
    (L : PrincipalTupleIndex B h → ℕ) (hL : ∀ j, 0 < L j)
    (u : PrincipalAxisTuples (α := α) P L)
    (j : Z ⊕ PrincipalAxisParameter (B := B) (h := h) (α := α) P) :
    |Sum.elim zr (principalTupleNormalized (principalAxisLength P L) u) j| ≤ 1 := by
  cases j with
  | inl j => exact hz j
  | inr j =>
    have hb : ‖principalTupleNormalized (principalAxisLength P L) u‖ ≤ 1 :=
      principalTupleNormalized_norm_le
        (fun d : {d // P d} => B d.val) (fun d => h d.val)
        (principalAxisLength P L) (fun k => hL ⟨k.1.val, k.2⟩) u
    exact (norm_le_pi_norm (principalTupleNormalized (principalAxisLength P L) u) j).trans hb

theorem partitionedPrincipalInput_frozen_cube (P : D → Prop) [DecidablePred P]
    (extra : G → Option α → Z)
    (z : Z ⊕ PrincipalAxisParameter (B := B) (h := h) (α := α) P → ℤ)
    (x y : PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℤ)
    (t : Finset α) (d : D) (hd : P d) (b : B d) (v : Fin (h d)) :
    integerMappedCubeTuple (partitionedPrincipalInput P extra) z x t (.inr ⟨d, b, v⟩) =
      integerMappedCubeTuple (partitionedPrincipalInput P extra) z y t (.inr ⟨d, b, v⟩) := by
  simp only [integerMappedCubeTuple, integerAffineCube, partitionedPrincipalInput, hd, ↓reduceDIte,
    Sum.elim_inl]

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Matrix

variable {m : ℕ} {I : Fin m → Type*} {n : Fin m → ℕ}
variable {G : Type*} [Fintype G] [∀ j, Fintype (I j)]
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)

def allocatedGridAxis (L : ℕ) : LayerSamplerAxis I n → Prop
  | ⟨_, .inl _⟩ => False
  | ⟨j, .inr i⟩ => basisAxisScale (basis j) i ≤ L^(layerTailDegree m+1)

noncomputable instance allocatedGridAxisDecidable (L : ℕ) :
    DecidablePred (allocatedGridAxis (I := I) U basis L) := Classical.decPred _

variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

noncomputable def allocatedPrincipalSides : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ :=
  fun j => layerSamplerSides (G := G) B U basis R S.value (.inr j)

theorem allocatedPrincipalSides_pos (j : PrincipalTupleIndex B (layerSamplerDegree I n)) :
    0 < allocatedPrincipalSides B U basis S j :=
  layerSamplerSides_pos B U basis R S.positive (.inr j)

theorem allocatedPrincipalSides_long (d : LayerSamplerAxis I n)
    (hd : ¬allocatedGridAxis U basis S.value d) (b : B d) (v : Fin (layerSamplerDegree I n d)) :
    allocatedPrincipalSides B U basis S ⟨d, b, v⟩ = S.value := by
  rcases d with ⟨j, d⟩
  cases d with
  | inl i => rfl
  | inr i =>
    change ¬basisAxisScale (basis j) i ≤ S.value^(layerTailDegree m+1) at hd
    have hactive : S.value^(j.val+1) < basisAxisScale (basis j) i :=
      (Nat.pow_le_pow_right S.positive
        ((layerDegree_le_tailDegree j).trans (Nat.le_succ _))).trans_lt (Nat.lt_of_not_ge hd)
    simp only [allocatedPrincipalSides, layerSamplerSides, heterogeneousSamplerSides,
      layerSamplerDenominators, Sum.elim_inr, layerSamplerDegree,
      integerAxisSideLength, hactive, ↓reduceIte]

local notation "gridAxes" => allocatedGridAxis (I := I) U basis (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U basis S
local notation "degree" => layerSamplerDegree I n

theorem allocatedPrincipalSides_long_restricted
    (j : PrincipalTupleIndex (fun d : {d // ¬gridAxes d} => B d.val) (fun d => degree d.val)) :
    principalAxisLength (fun d => ¬gridAxes d) sides j = S.value :=
  allocatedPrincipalSides_long B U basis S j.1.val j.1.property j.2.1 j.2.2

section Law

variable [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)]
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem allocatedPrincipal_partition_residues (M : ℕ) [NeZero M] (hM : 0 < M)
    (hsize : (Fintype.card α+1)*M ≤ S.value)
    (f : PrincipalIntegerTuples B degree α sides → ℂ) :
    (principalTupleWeights B degree sides (allocatedPrincipalSides_pos B U basis S)).complexMean f =
      (principalTupleWeights (fun d : {d // gridAxes d} => B d.val) (fun d => degree d.val)
        (principalAxisLength gridAxes sides)
        (fun j => allocatedPrincipalSides_pos B U basis S ⟨j.1.val, j.2⟩)).complexMean (fun u =>
      ((principalTupleWeights (α := α) (fun d : {d // ¬gridAxes d} => B d.val) (fun d => degree d.val)
        (principalAxisLength (fun d => ¬gridAxes d) sides)
        (fun j => allocatedPrincipalSides_pos B U basis S ⟨j.1.val, j.2⟩)).fiberLaw
          (principalResidueLabel M)).complexMean (fun r =>
      (principalResidueWeights (fun d : {d // ¬gridAxes d} => B d.val) (fun d => degree d.val)
        (principalAxisLength (fun d => ¬gridAxes d) sides)
        (fun j => allocatedPrincipalSides_pos B U basis S ⟨j.1.val, j.2⟩) M hM r
        (fun j => by rw [allocatedPrincipalSides_long_restricted B U basis S j]; exact hsize)).complexMean
          (fun v => f (principalAxisJoin gridAxes u v)))) := by
  exact principalTupleWeights_partition_residues gridAxes sides
    (allocatedPrincipalSides_pos B U basis S) M hM
    (fun j => by rw [allocatedPrincipalSides_long_restricted B U basis S j]; exact hsize) f

end Law

theorem allocatedGridAxis_jet_frozen
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (j : Fin m) (i : Fin (n j)) (hgrid : gridAxes ⟨j, Sum.inr i⟩)
    (a : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1) → ℤ)
    (ha : ∀ d, a d ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S j i d).support)
    {Z α O : Type*} [DecidableEq α] (extra : G → Option α → Z)
    (z : Z ⊕ PrincipalAxisParameter (B := B) (h := degree) (α := α) gridAxes → ℤ)
    (x y : PrincipalAxisParameter (B := B) (h := degree) (α := α) (fun d => ¬gridAxes d) → ℤ)
    (rows : O → Finset α) :
    integerMappedJetMatrix Subtype.val (partitionedPrincipalInput gridAxes extra) z rows x *ᵥ a =
      integerMappedJetMatrix Subtype.val (partitionedPrincipalInput gridAxes extra) z rows y *ᵥ a := by
  apply allocatedLayerInteger_moderateJet_congr B U basis hR hσ S j i hgrid
    a a ha ha rfl (fun _ => rfl)
    (integerMappedCubeTuple (partitionedPrincipalInput gridAxes extra) z x)
    (integerMappedCubeTuple (partitionedPrincipalInput gridAxes extra) z y) rows
  intro o t _ b v
  exact partitionedPrincipalInput_frozen_cube gridAxes extra z x y t ⟨j, Sum.inr i⟩ hgrid b v

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

theorem principalIntervalLength_mul_scale_bounds {K T γ : ℝ}
    (hK : 0 < K) (hT : 0 < T) (hγ : 0 < γ)
    (hlarge : 8 * (probabilityProfileLipschitz : ℝ) ≤ (γ / 2) * (K / T)) :
    2 * γ * K ≤ (principalIntervalLength K T γ : ℝ) * T ∧
      (principalIntervalLength K T γ : ℝ) * T ≤ 4 * γ * K := by
  have hb := principalIntervalLength_bounds hK hT hγ hlarge
  constructor
  · calc
      2 * γ * K = (2 * γ * (K / T)) * T := by field_simp
      _ ≤ (principalIntervalLength K T γ : ℝ) * T := mul_le_mul_of_nonneg_right hb.1 hT.le
  · calc
      (principalIntervalLength K T γ : ℝ) * T ≤ (4 * γ * (K / T)) * T :=
        mul_le_mul_of_nonneg_right hb.2 hT.le
      _ = 4 * γ * K := by field_simp

namespace VectorPolynomial

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

theorem allocatedPrincipalSides_active (j : Fin m) (i : Fin (n j))
    (hactive : S.value ^ (j.val + 1) < basisAxisScale (basis j) i)
    (b : B ⟨j, Sum.inr i⟩) (v : Fin (j.val + 1)) :
    allocatedPrincipalSides B U basis S ⟨⟨j, Sum.inr i⟩, b, v⟩ = S.value := by
  simp only [allocatedPrincipalSides, layerSamplerSides, heterogeneousSamplerSides,
    layerSamplerDenominators, Sum.elim_inr, layerSamplerDegree,
    integerAxisSideLength, hactive, ↓reduceIte]

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "vars" => LayerSamplerVariables G I n B
local notation "grid" => allocatedGridAxis (I := I) U basis (LayerSamplerScale.value S)

abbrev AllocatedFrozenCoefficients := ∀ a : {a // grid a}, CoefficientAxisRow vars a.val

abbrev AllocatedLongCoefficients := ∀ a : {a // ¬grid a}, CoefficientAxisRow vars a.val

noncomputable def allocatedCoefficientSplit :
    CoefficientSamplerArrays (K := vars) I n ≃ᵐ
      AllocatedFrozenCoefficients B U basis S × AllocatedLongCoefficients B U basis S :=
  coefficientAxisSplitEquiv vars I n grid

noncomputable def allocatedCoefficientAxisLaw :
    ∀ a : LayerSamplerAxis I n, Measure (CoefficientAxisRow vars a) :=
  coefficientAxisLaw (allocatedLayerCenters B U basis S) (allocatedLayerWidths B U basis S)
    (allocatedLayerIntegerPMFs B U basis hR hσ S)

noncomputable def allocatedFrozenCoefficientSource : Measure (AllocatedFrozenCoefficients B U basis S) :=
  Measure.pi (fun a => allocatedCoefficientAxisLaw B U basis hR hσ S a.val)

noncomputable def allocatedLongCoefficientSource : Measure (AllocatedLongCoefficients B U basis S) :=
  Measure.pi (fun a => allocatedCoefficientAxisLaw B U basis hR hσ S a.val)

theorem allocatedCoefficientAxisLaw_probability (a : LayerSamplerAxis I n) :
    IsProbabilityMeasure (allocatedCoefficientAxisLaw B U basis hR hσ S a) :=
  coefficientAxisLaw_probability _ _ _ (allocatedLayerWidths_pos B U basis hR hσ S) a

theorem allocatedFrozenCoefficientSource_probability :
    IsProbabilityMeasure (allocatedFrozenCoefficientSource B U basis hR hσ S) := by
  let : ∀ a, IsProbabilityMeasure (allocatedCoefficientAxisLaw B U basis hR hσ S a) :=
    allocatedCoefficientAxisLaw_probability B U basis hR hσ S
  exact Measure.pi.instIsProbabilityMeasure _

theorem allocatedLongCoefficientSource_probability :
    IsProbabilityMeasure (allocatedLongCoefficientSource B U basis hR hσ S) := by
  let : ∀ a, IsProbabilityMeasure (allocatedCoefficientAxisLaw B U basis hR hσ S a) :=
    allocatedCoefficientAxisLaw_probability B U basis hR hσ S
  exact Measure.pi.instIsProbabilityMeasure _

theorem allocatedCoefficientSplit_measurePreserving :
    MeasurePreserving (allocatedCoefficientSplit B U basis S)
      (allocatedCoefficientSource B U basis hR hσ S)
      ((allocatedFrozenCoefficientSource B U basis hR hσ S).prod
        (allocatedLongCoefficientSource B U basis hR hσ S)) :=
  coefficientAxisSplitEquiv_measurePreserving _ _ _
    (allocatedLayerWidths_pos B U basis hR hσ S) grid

theorem allocatedCoefficientReconstruct_measurePreserving :
    MeasurePreserving (allocatedCoefficientSplit B U basis S).symm
      ((allocatedFrozenCoefficientSource B U basis hR hσ S).prod
        (allocatedLongCoefficientSource B U basis hR hσ S))
      (allocatedCoefficientSource B U basis hR hσ S) :=
  (allocatedCoefficientSplit_measurePreserving B U basis hR hσ S).symm
    (allocatedCoefficientSplit B U basis S)

theorem allocatedCoefficientReconstruct_grid
    (u : AllocatedFrozenCoefficients B U basis S) (v : AllocatedLongCoefficients B U basis S)
    (j : Fin m) (i : Fin (n j)) (hi : grid ⟨j, Sum.inr i⟩) :
    ((allocatedCoefficientSplit B U basis S).symm (u, v) j).2 i = u ⟨⟨j, Sum.inr i⟩, hi⟩ :=
  coefficientAxisSplitEquiv_symm_left grid u v ⟨⟨j, Sum.inr i⟩, hi⟩

theorem allocatedCoefficientReconstruct_long
    (u : AllocatedFrozenCoefficients B U basis S) (v : AllocatedLongCoefficients B U basis S)
    (a : {a // ¬grid a}) :
    coefficientAxisEquiv vars I n ((allocatedCoefficientSplit B U basis S).symm (u, v)) a.val = v a :=
  coefficientAxisSplitEquiv_symm_right grid u v a

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Matrix

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]

noncomputable def allocatedIntegerProfileCenters (R : Fin m → ℝ) (j : Fin m) (i : Fin (n j)) :
    BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1) → ℝ :=
  coefficientProfileCenter (layerIntegerPrincipalSlots B j i)
    (principalProfileSize (R j) (layerIntegerPrincipalSlots (G := G) B j i).card)

noncomputable def allocatedIntegerProfileWidths (R σ : Fin m → ℝ) (j : Fin m) (i : Fin (n j)) :
    BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1) → ℝ :=
  coefficientProfileWidth (layerIntegerPrincipalSlots B j i) (constantCoefficientSlot _ _)
    (R j/4) (principalProfileSize (R j) (layerIntegerPrincipalSlots (G := G) B j i).card)
    (tailProfileSize (R j) (σ j)
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1))))

variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)

noncomputable def allocatedIntegerProfileScales (j : Fin m) (i : Fin (n j)) :
    BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1) → ℝ :=
  fun d => (basisAxisScale (basis j) i : ℝ)/monomialScale (layerSamplerBox B U basis S) d.val

theorem allocatedIntegerProfileScales_pos (j : Fin m) (i : Fin (n j)) (d) :
    0 < allocatedIntegerProfileScales B U basis S j i d :=
  div_pos (by exact_mod_cast basisAxisScale_pos (basis j) i)
    (monomialScale_pos _ (fun v => lt_of_lt_of_le zero_lt_one (layerSamplerBox_one_le B U basis S v)) d.val)

include hR hσ in
theorem allocatedIntegerProfileWidths_pos (j : Fin m) (i : Fin (n j)) (d) :
    0 < allocatedIntegerProfileWidths (G := G) B R σ j i d :=
  coefficientProfileWidth_pos _ _ (div_pos (hR j) (by norm_num)) (principalProfileSize_pos (hR j) _)
    (tailProfileSize_pos (hR j) (hσ j) _) d

variable (j : Fin m) (i : Fin (n j)) (hσ1 : σ j ≤ 1)
variable (henormous : S.value^(layerTailDegree m+1) < basisAxisScale (basis j) i)

include henormous in
theorem allocatedEnormous_active : S.value^(j.val+1) < basisAxisScale (basis j) i :=
  (Nat.pow_le_pow_right S.positive ((layerDegree_le_tailDegree j).trans (Nat.le_succ _))).trans_lt henormous

include henormous in
theorem allocatedEnormous_principalScale (d) (hd : d ∈ layerIntegerPrincipalSlots (G := G) B j i) :
    monomialScale (layerSamplerBox B U basis S) d.val = (S.value : ℝ)^(j.val+1) := by
  rw [show monomialScale (layerSamplerBox B U basis S) d.val =
      (integerAxisSideLength (j.val+1) (basisAxisScale (basis j) i) S.value
        (principalProfileSize (R j) (layerIntegerPrincipalSlots (G := G) B j i).card) : ℝ)^(j.val+1) from
      layerSamplerSides_integer_principal B U basis R S.value j i d hd]
  simp only [integerAxisSideLength, allocatedEnormous_active B U basis S j i henormous, ↓reduceIte]

include hR hσ1 henormous in
theorem allocatedEnormous_constant_width :
    8*(probabilityProfileLipschitz : ℝ) ≤ (R j/4)*(basisAxisScale (basis j) i : ℝ) := by
  have ht : tailProfileSize (R j) (σ j)
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1))) ≤ R j/4 := by
    unfold tailProfileSize
    apply (div_le_iff₀ (by positivity)).mpr
    have hn := Nat.cast_nonneg (α := ℝ)
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)))
    have hp := mul_nonneg (hR j).le hn
    nlinarith [mul_le_mul_of_nonneg_right hσ1 (hR j).le]
  have hLK : (S.value : ℝ) ≤ basisAxisScale (basis j) i := by
    have hpow : S.value ≤ S.value^(layerTailDegree m+1) := by
      calc
        _ = S.value^1 := by simp
        _ ≤ _ := Nat.pow_le_pow_right S.positive (by omega)
    exact_mod_cast hpow.trans henormous.le
  exact (S.width j).trans (mul_le_mul ht hLK (Nat.cast_nonneg _)
    (div_pos (hR j) (by norm_num)).le)

include hR hσ hσ1 henormous in
theorem allocatedEnormous_profile_width_large (d) :
    8*(probabilityProfileLipschitz : ℝ) ≤
      allocatedIntegerProfileWidths (G := G) B R σ j i d * allocatedIntegerProfileScales B U basis S j i d := by
  exact integerPolynomialProfile_width_large
    (P := layerIntegerPrincipalSlots B j i) (j₀ := constantCoefficientSlot _ _)
    (h := j.val+1) (K := basisAxisScale (basis j) i) (L := S.value) (s := layerTailDegree m)
    (hh := Nat.zero_lt_succ _) (hL := S.positive)
    (T := layerSamplerBox B U basis S)
    (hT := fun v => lt_of_lt_of_le zero_lt_one (layerSamplerBox_one_le B U basis S v))
    (hTL := layerSamplerBox_le B U basis S) (e := Subtype.val)
    (he := fun d => d.property.trans (layerDegree_le_tailDegree j))
    (ρ := R j/4) (γ := principalProfileSize (R j) (layerIntegerPrincipalSlots (G := G) B j i).card)
    (ε := tailProfileSize (R j) (σ j)
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1))))
    (hγ := principalProfileSize_pos (hR j) _) (hε := tailProfileSize_pos (hR j) (hσ j) _)
    (hgap := S.gap j i) (hεL := S.width j)
    (ha := allocatedEnormous_active B U basis S j i henormous) (henormous := henormous)
    (hconst := allocatedEnormous_constant_width B U basis hR S j i hσ1 henormous)
    (he₀ := rfl) (hprincipal := allocatedEnormous_principalScale B U basis S j i henormous) d

include hR hσ hσ1 in
theorem allocatedIntegerProfile_support :
    ∀ x, R j < ‖x‖ → affineProductProfile (allocatedIntegerProfileCenters (G := G) B R j i)
      (allocatedIntegerProfileWidths B R σ j i) x = 0 := by
  apply affineProductProfile_zero_outside _ _ (allocatedIntegerProfileWidths_pos B hR hσ j i) (hR j).le
  intro d
  exact (allocatedProfile_term_bound (layerIntegerPrincipalSlots B j i) (constantCoefficientSlot _ _)
    (layerIntegerPrincipalSlots_not_constant B j i) (hR j) (hσ j) hσ1 d).trans (by linarith [hR j])

include hR hσ hσ1 henormous in
theorem allocatedEnormous_profile_sum_pos :
    0 < coefficientWeightSum (affineProductProfile (allocatedIntegerProfileCenters (G := G) B R j i)
      (allocatedIntegerProfileWidths B R σ j i)) (allocatedIntegerProfileScales B U basis S j i) :=
  affineProductProfile_sample_sum_pos _ _ _ (allocatedIntegerProfileWidths_pos B hR hσ j i)
    (allocatedIntegerProfileScales_pos B U basis S j i)
    (allocatedEnormous_profile_width_large B U basis hR hσ S j i hσ1 henormous)

include hR hσ in
theorem allocatedIntegerProfile_normalizer :
    coefficientWeightSum (affineProductProfile (allocatedIntegerProfileCenters (G := G) B R j i)
      (allocatedIntegerProfileWidths B R σ j i)) (allocatedIntegerProfileScales B U basis S j i) =
      profileWidthFactor (allocatedIntegerProfileWidths (G := G) B R σ j i) *
        ∏ d, shiftedSmoothSampleSum
          (allocatedIntegerProfileCenters B R j i d * allocatedIntegerProfileScales B U basis S j i d)
          (allocatedIntegerProfileWidths B R σ j i d * allocatedIntegerProfileScales B U basis S j i d) :=
  affineProductProfile_sample_sum _ _ _ (allocatedIntegerProfileWidths_pos B hR hσ j i)
    (allocatedIntegerProfileScales_pos B U basis S j i)

noncomputable def allocatedEnormousProfilePMF :
    PMF (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1) → ℤ) :=
  coefficientPMF (affineProductProfile (allocatedIntegerProfileCenters B R j i)
    (allocatedIntegerProfileWidths B R σ j i))
    (affineProductProfile_nonneg _ _ (allocatedIntegerProfileWidths_pos B hR hσ j i))
    (allocatedIntegerProfileScales B U basis S j i) (allocatedIntegerProfileScales_pos B U basis S j i)
    (allocatedIntegerProfile_support B hR hσ j i hσ1)
    (allocatedEnormous_profile_sum_pos B U basis hR hσ S j i hσ1 henormous)

theorem allocatedEnormous_coefficient_law :
    allocatedCoefficientAxisLaw B U basis hR hσ S ⟨j, Sum.inr i⟩ =
      (allocatedEnormousProfilePMF B U basis hR hσ S j i hσ1 henormous).toMeasure := by
  exact integerPolynomial_affineMeasure
    (P := layerIntegerPrincipalSlots B j i) (j₀ := constantCoefficientSlot _ _)
    (h := j.val+1) (K := basisAxisScale (basis j) i) (L := S.value) (s := layerTailDegree m)
    (hh := Nat.zero_lt_succ _) (hK := basisAxisScale_pos (basis j) i) (hL := S.positive)
    (T := layerSamplerBox B U basis S)
    (hT := fun v => lt_of_lt_of_le zero_lt_one (layerSamplerBox_one_le B U basis S v))
    (hTL := layerSamplerBox_le B U basis S) (e := Subtype.val)
    (he := fun d => d.property.trans (layerDegree_le_tailDegree j))
    (ρ := R j/4) (γ := principalProfileSize (R j) (layerIntegerPrincipalSlots (G := G) B j i).card)
    (ε := tailProfileSize (R j) (σ j)
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1))))
    (hρ := div_pos (hR j) (by norm_num)) (hγ := principalProfileSize_pos (hR j) _)
    (hε := tailProfileSize_pos (hR j) (hσ j) _)
    (hgap := S.gap j i) (hεL := S.width j)
    (ha := allocatedEnormous_active B U basis S j i henormous) (henormous := henormous)
    (hj₀ := layerIntegerPrincipalSlots_not_constant B j i) (he₀ := rfl)
    (hprincipal := allocatedEnormous_principalScale B U basis S j i henormous)
    (hwidth := allocatedEnormous_profile_width_large B U basis hR hσ S j i hσ1 henormous)
    (hsupport := allocatedIntegerProfile_support B hR hσ j i hσ1)
    (hZ := allocatedEnormous_profile_sum_pos B U basis hR hσ S j i hσ1 henormous)

theorem allocatedEnormous_image_law {O : Type*} [Fintype O]
    (A : Matrix O (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) ℤ) :
    (allocatedCoefficientAxisLaw B U basis hR hσ S ⟨j, Sum.inr i⟩).map (fun a => A *ᵥ a) =
      (coefficientImagePMF A (affineProductProfile (allocatedIntegerProfileCenters B R j i)
        (allocatedIntegerProfileWidths B R σ j i))
        (affineProductProfile_nonneg _ _ (allocatedIntegerProfileWidths_pos B hR hσ j i))
        (allocatedIntegerProfileScales B U basis S j i) (allocatedIntegerProfileScales_pos B U basis S j i)
        (allocatedIntegerProfile_support B hR hσ j i hσ1)
        (allocatedEnormous_profile_sum_pos B U basis hR hσ S j i hσ1 henormous)).toMeasure := by
  rw [allocatedEnormous_coefficient_law B U basis hR hσ S j i hσ1 henormous]
  have hlaw := PMF.toMeasure_map
    (fun a : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1) → ℤ => A *ᵥ a)
    (allocatedEnormousProfilePMF B U basis hR hσ S j i hσ1 henormous) (measurable_of_countable _)
  exact hlaw

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ActiveProfileNoise
noncomputable section
namespace OAI

section

namespace Erdos3

theorem coefficientProfileCenter_mul {J : Type*} (P : Finset J) (R γ : ℝ) (j : J) :
    coefficientProfileCenter P (R * γ) j = R * coefficientProfileCenter P γ j := by
  classical
  unfold coefficientProfileCenter
  split_ifs <;> ring

theorem coefficientProfileWidth_mul {J : Type*} (P : Finset J) (j₀ : J)
    (R ρ γ ε : ℝ) (j : J) :
    coefficientProfileWidth P j₀ (R * ρ) (R * γ) (R * ε) j =
      R * coefficientProfileWidth P j₀ ρ γ ε j := by
  classical
  unfold coefficientProfileWidth
  split_ifs <;> ring

theorem principalProfileSize_mul (R S : ℝ) (b : ℕ) :
    principalProfileSize (R * S) b = R * principalProfileSize S b := by
  unfold principalProfileSize
  ring

theorem tailProfileSize_mul (R S σ : ℝ) (b : ℕ) :
    tailProfileSize (R * S) σ b = R * tailProfileSize S σ b := by
  unfold tailProfileSize
  ring

end Erdos3

end

section

namespace Erdos3

open VectorPolynomial
open scoped BigOperators

variable {D G : Type*} [Fintype D] [Fintype G] {B : D → Type*}
variable [∀ d, Fintype (B d)] (h : D → ℕ) (d : D)

theorem bounded_mem_nonprincipalCoefficientSlots
    (e : BoundedCoefficientExponent (SamplerTupleIndex G B h) (h d)) :
    e ∈ nonprincipalCoefficientSlots Subtype.val (canonicalPrincipalExponent h d) ↔
      e ≠ constantCoefficientSlot _ _ ∧ e ∉ principalCoefficientSlots h d := by
  classical
  rw [mem_nonprincipalCoefficientSlots, mem_fixedNonprincipalExponents]
  have hz : e.val = 0 ↔ e = constantCoefficientSlot _ _ := by
    constructor
    · intro he
      exact Subtype.ext he
    · intro he
      exact congrArg Subtype.val he
  have hp : (∃ b, canonicalPrincipalExponent h d b = e.val) ↔
      e ∈ principalCoefficientSlots h d := by
    rw [mem_principalCoefficientSlots]
    constructor <;> rintro ⟨b, hb⟩
    · exact ⟨b, Subtype.ext hb⟩
    · exact ⟨b, congrArg Subtype.val hb⟩
  have hm : e.val ∈ monomialExponentSet
      (Subtype.val : BoundedCoefficientExponent (SamplerTupleIndex G B h) (h d) → _) :=
    (mem_monomialExponentSet _ _).mpr ⟨e, rfl⟩
  simp only [hm, true_and, ← not_exists, hp]
  exact and_congr (not_congr hz) Iff.rfl

theorem boundedProfileCenter_dilation (γ t : ℝ)
    (e : BoundedCoefficientExponent (SamplerTupleIndex G B h) (h d)) :
    coefficientProfileCenter (principalCoefficientSlots h d) γ e =
      nonprincipalDilation Subtype.val (canonicalPrincipalExponent h d) t e *
        coefficientProfileCenter (principalCoefficientSlots h d) γ e := by
  classical
  by_cases hp : e ∈ principalCoefficientSlots h d
  · obtain ⟨b, hb⟩ := (mem_principalCoefficientSlots h d e).mp hp
    rw [nonprincipalDilation_principal Subtype.val (canonicalPrincipalExponent h d)
      t e b (congrArg Subtype.val hb.symm), one_mul]
  · simp only [coefficientProfileCenter, hp, ite_false, mul_zero]

theorem boundedProfileWidth_dilation (ρ γ ε t : ℝ)
    (e : BoundedCoefficientExponent (SamplerTupleIndex G B h) (h d)) :
    coefficientProfileWidth (principalCoefficientSlots h d) (constantCoefficientSlot _ _)
        ρ γ (t * ε) e =
      nonprincipalDilation Subtype.val (canonicalPrincipalExponent h d) t e *
        coefficientProfileWidth (principalCoefficientSlots h d) (constantCoefficientSlot _ _)
          ρ γ ε e := by
  classical
  by_cases hz : e = constantCoefficientSlot _ _
  · rw [nonprincipalDilation_zero Subtype.val (canonicalPrincipalExponent h d)
      t e (congrArg Subtype.val hz)]
    simp only [coefficientProfileWidth, hz, ite_true, one_mul]
  · by_cases hp : e ∈ principalCoefficientSlots h d
    · obtain ⟨b, hb⟩ := (mem_principalCoefficientSlots h d e).mp hp
      rw [nonprincipalDilation_principal Subtype.val (canonicalPrincipalExponent h d)
        t e b (congrArg Subtype.val hb.symm), one_mul]
      simp only [coefficientProfileWidth, hz, hp, ite_false, ite_true]
    · rw [nonprincipalDilation_mem Subtype.val (canonicalPrincipalExponent h d) t e
        ((bounded_mem_nonprincipalCoefficientSlots h d e).mpr ⟨hz, hp⟩)]
      simp only [coefficientProfileWidth, hz, hp, ite_false]

theorem boundedProfile_polynomial_split (hd : 0 < h d) (ρ γ ε t : ℝ)
    (r : BoundedCoefficientExponent (SamplerTupleIndex G B h) (h d) → ℝ) :
    monomialArrayPolynomial Subtype.val (fun e =>
      coefficientProfileCenter (principalCoefficientSlots h d) γ e +
        coefficientProfileWidth (principalCoefficientSlots h d) (constantCoefficientSlot _ _)
          ρ γ (t * ε) e * r e) =
      MvPolynomial.C (ρ * r (constantCoefficientSlot _ _)) +
      (∑ b, MvPolynomial.monomial (canonicalPrincipalExponent h d b)
        (3 * γ / 2 + γ / 2 * r (principalCoefficientSlot h d b))) +
      ∑ e ∈ nonprincipalCoefficientSlots
          (Subtype.val : BoundedCoefficientExponent (SamplerTupleIndex G B h) (h d) → _)
          (canonicalPrincipalExponent h d),
        MvPolynomial.monomial e.val (t * (ε * r e)) := by
  classical
  let c := coefficientProfileCenter (principalCoefficientSlots (G := G) (B := B) h d) γ
  let w := coefficientProfileWidth (principalCoefficientSlots (G := G) (B := B) h d)
    (constantCoefficientSlot _ _) ρ γ ε
  have heq : (fun e => c e + coefficientProfileWidth (principalCoefficientSlots h d)
      (constantCoefficientSlot _ _) ρ γ (t * ε) e * r e) =
      (fun e => nonprincipalDilation Subtype.val (canonicalPrincipalExponent h d) t e * c e +
        (nonprincipalDilation Subtype.val (canonicalPrincipalExponent h d) t e * w e) * r e) := by
    funext e
    rw [boundedProfileWidth_dilation]
    congr 1
    exact boundedProfileCenter_dilation h d γ t e
  rw [heq, monomialArrayPolynomial_affine_dilated_split Subtype.val Subtype.val_injective
    (canonicalPrincipalExponent h d) (canonicalPrincipalExponent_injective h d hd)
    (canonicalPrincipalExponent_ne_zero h d hd) (principalCoefficientSlot h d) (fun _ => rfl)]
  have hc : (monomialArrayPolynomial Subtype.val (fun e => c e + w e * r e)).coeff 0 =
      ρ * r (constantCoefficientSlot _ _) := by
    rw [show (0 : SamplerTupleIndex G B h →₀ ℕ) =
      (constantCoefficientSlot (SamplerTupleIndex G B h) (h d)).val from rfl,
      monomialArrayPolynomial_coeff Subtype.val Subtype.val_injective]
    simp only [c, w, coefficientProfileCenter, coefficientProfileWidth,
      constantCoefficientSlot_not_principal h d hd, ite_false, ite_true, zero_add]
  rw [hc]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro b _
    have hp : principalCoefficientSlot h d b ∈ principalCoefficientSlots (G := G) h d :=
      (mem_principalCoefficientSlots h d _).mpr ⟨b, rfl⟩
    have hz : principalCoefficientSlot (G := G) h d b ≠ constantCoefficientSlot _ _ := by
      intro hz
      exact constantCoefficientSlot_not_principal h d hd (hz ▸ hp)
    simp only [c, w, coefficientProfileCenter, coefficientProfileWidth, hp, hz, ite_true, ite_false]
  · apply Finset.sum_congr rfl
    intro e he
    obtain ⟨hz, hp⟩ := (bounded_mem_nonprincipalCoefficientSlots h d e).mp he
    simp only [c, w, coefficientProfileCenter, coefficientProfileWidth, hz, hp, ite_false, zero_add]

end Erdos3

end

section

namespace Erdos3

open VectorPolynomial
open scoped BigOperators

abbrev SamplerCoefficientSlot {D : Type*} (G : Type*) (B : D → Type*)
    (h : D → ℕ) (d : D) := BoundedCoefficientExponent (SamplerTupleIndex G B h) (h d)

abbrev PartitionedProfileNoiseIndex {D : Type*} (G Z α : Type*) (B : D → Type*)
    (h : D → ℕ) (P : D → Prop) :=
  (Z ⊕ PrincipalAxisParameter (B := B) (h := h) (α := α) P) ⊕
    (Σ d, SamplerCoefficientSlot G B h d)

def partitionedProfileInput {D G Z α : Type*} {B : D → Type*} {h : D → ℕ}
    (P : D → Prop) [DecidablePred P] (extra : G → Option α → Z)
    (k : SamplerTupleIndex G B h) (a : Option α) :
    PartitionedProfileNoiseIndex G Z α B h P ⊕
      PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) :=
  Sum.map Sum.inl id (partitionedPrincipalInput P extra k a)

theorem partitionedProfileInput_principal {D G Z α : Type*} {B : D → Type*} {h : D → ℕ}
    (P : D → Prop) [DecidablePred P] (extra : G → Option α → Z)
    (d : {d // ¬P d}) (b : B d.val) (v : Fin (h d.val)) (a : Option α) :
    partitionedProfileInput (B := B) (h := h) P extra (.inr ⟨d.val, b, v⟩) a =
      .inr ⟨d, b, v, a⟩ := by
  simp [partitionedProfileInput, partitionedPrincipalInput, d.property]

theorem partitionedProfileInput_source {D G Z α : Type*} [Fintype α] [DecidableEq α]
    {B : D → Type*} {h : D → ℕ} (P : D → Prop) [DecidablePred P]
    (extra : G → Option α → Z) (y : PartitionedProfileNoiseIndex G Z α B h P → ℝ)
    (x : PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ)
    (s : Finset α) (k : SamplerTupleIndex G B h) :
    normalizedCubeTuple (partitionedProfileInput P extra) y x s k =
      normalizedCubeTuple (partitionedPrincipalInput P extra) (fun j => y (.inl j)) x s k := by
  unfold normalizedCubeTuple
  apply Finset.sum_congr rfl
  intro a _
  unfold partitionedProfileInput
  cases partitionedPrincipalInput P extra k a <;> rfl

variable {D G Z α : Type*} [Fintype D] [Fintype G] [Fintype α] [DecidableEq α]
variable {B : D → Type*} [∀ d, Fintype (B d)] (h : D → ℕ)
variable (P : D → Prop) [DecidablePred P] (extra : G → Option α → Z)
variable {O : {d // ¬P d} → Type*} (sets : ∀ d, O d → Finset α)

noncomputable def partitionedProfilePrincipal (γ : D → ℝ)
    (y : PartitionedProfileNoiseIndex G Z α B h P → ℝ)
    (d : {d // ¬P d}) (b : B d.val) : ℝ :=
  3 * γ d.val / 2 + γ d.val / 2 * y (.inr ⟨d.val, principalCoefficientSlot h d.val b⟩)

noncomputable def partitionedProfileConstant (ρ : D → ℝ)
    (y : PartitionedProfileNoiseIndex G Z α B h P → ℝ) (d : {d // ¬P d}) : ℝ :=
  ρ d.val * y (.inr ⟨d.val, constantCoefficientSlot _ _⟩)

noncomputable def partitionedProfileTerms (d : {d // ¬P d}) :
    Finset (SamplerCoefficientSlot G B h d.val) :=
  nonprincipalCoefficientSlots Subtype.val (canonicalPrincipalExponent h d.val)

noncomputable def partitionedProfileJet (ρ γ ε : D → ℝ) (t : ℝ)
    (y : PartitionedProfileNoiseIndex G Z α B h P → ℝ)
    (x : PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ)
    (o : Σ d, O d) : ℝ :=
  booleanCoefficient (fun s => MvPolynomial.eval
    (normalizedCubeTuple (partitionedProfileInput P extra) y x s)
    (monomialArrayPolynomial Subtype.val (fun e : SamplerCoefficientSlot G B h o.1.val =>
      coefficientProfileCenter (principalCoefficientSlots h o.1.val) (γ o.1.val) e +
        coefficientProfileWidth (principalCoefficientSlots h o.1.val) (constantCoefficientSlot _ _)
          (ρ o.1.val) (γ o.1.val) (t * ε o.1.val) e * y (.inr ⟨o.1.val, e⟩)))) (sets o.1 o.2)

theorem partitionedProfileJet_eq (hh : ∀ d, 0 < h d) (ρ γ ε : D → ℝ) (t : ℝ)
    (y : PartitionedProfileNoiseIndex G Z α B h P → ℝ)
    (x : PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ) :
    partitionedProfileJet h P extra sets ρ γ ε t y x =
      booleanConstantJet sets (partitionedProfileConstant h P ρ y) +
      coefficientArraySampler (fun d : {d // ¬P d} => h d.val)
        (partitionedProfilePrincipal h P γ y) sets (partitionedProfileTerms (G := G) h P)
        (fun d _ => ε d.val) (fun _ e => e.val) (fun d e => .inr ⟨d.val, e⟩)
        (partitionedProfileInput P extra) t y x := by
  classical
  funext o
  let V := normalizedCubeTuple (partitionedProfileInput P extra) y x
  have hv (s : Finset α) : MvPolynomial.eval (V s)
      (monomialArrayPolynomial Subtype.val (fun e : SamplerCoefficientSlot G B h o.1.val =>
        coefficientProfileCenter (principalCoefficientSlots h o.1.val) (γ o.1.val) e +
          coefficientProfileWidth (principalCoefficientSlots h o.1.val) (constantCoefficientSlot _ _)
            (ρ o.1.val) (γ o.1.val) (t * ε o.1.val) e * y (.inr ⟨o.1.val, e⟩))) =
      partitionedProfileConstant h P ρ y o.1 +
      (∑ b, partitionedProfilePrincipal h P γ y o.1 b *
        ∏ v, V s (.inr ⟨o.1.val, b, v⟩)) +
      t * ∑ e ∈ partitionedProfileTerms (G := G) h P o.1,
        (ε o.1.val * y (.inr ⟨o.1.val, e⟩)) * ∏ k ∈ e.val.support, V s k ^ e.val k := by
    rw [boundedProfile_polynomial_split h o.1.val (hh o.1.val)]
    simp only [map_add, map_sum, MvPolynomial.eval_C]
    congr 1
    · congr 1
      apply Finset.sum_congr rfl
      intro b _
      simp only [canonicalPrincipalExponent, productBlockExponent_monomial,
        map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X,
        partitionedProfilePrincipal]
      ring
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      simp only [MvPolynomial.eval_monomial, Finsupp.prod]
      ring
  have he : partitionedProfileJet h P extra sets ρ γ ε t y x o = _ :=
    congrArg (fun f : Finset α → ℝ => booleanCoefficient f (sets o.1 o.2)) (funext hv)
  rw [he]
  rw [booleanCoefficient_add, booleanCoefficient_add, booleanCoefficient_const,
    booleanCoefficient_const_mul]
  have hp : booleanCoefficient (fun s => ∑ b, partitionedProfilePrincipal h P γ y o.1 b *
      ∏ v, V s (.inr ⟨o.1.val, b, v⟩)) (sets o.1 o.2) =
      jointBooleanSampler (fun d : {d // ¬P d} => h d.val)
        (partitionedProfilePrincipal h P γ y) sets x o := by
    rw [jointBooleanSampler_formula]
    simp only [V, normalizedCubeTuple, partitionedProfileInput_principal, Sum.elim_inr]
  rw [hp]
  change _ + _ + t * normalizedCoefficientTailValue _ _ _ _ _ y x _ = _
  simp only [Pi.add_apply, booleanConstantJet, coefficientArraySampler, add_assoc]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {D G Z α : Type*} [Fintype D] [Fintype G] [Fintype α] [DecidableEq α]
variable {B : D → Type*} [∀ d, Fintype (B d)] (h : D → ℕ)
variable (P : D → Prop) [DecidablePred P] (extra : G → Option α → Z)
variable {O : {d // ¬P d} → Type*} (sets : ∀ d, O d → Finset α)

noncomputable def unitProfilePrincipalSize (d : D) : ℝ :=
  principalProfileSize 1 (Fintype.card (B d))

noncomputable def unitProfileTailSize (d : D) : ℝ :=
  tailProfileSize 1 1 (Fintype.card (SamplerCoefficientSlot G B h d))

noncomputable def partitionedAllocatedProfileJet (R : D → ℝ) (t : ℝ)
    (y : PartitionedProfileNoiseIndex G Z α B h P → ℝ)
    (x : PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ) :
    (Σ d, O d) → ℝ :=
  partitionedProfileJet h P extra sets (fun d => R d / 4)
    (fun d => principalProfileSize (R d) (Fintype.card (B d)))
    (fun d => tailProfileSize (R d) 1 (Fintype.card (SamplerCoefficientSlot G B h d))) t y x

theorem partitionedProfileJet_mul (R ρ γ ε : D → ℝ) (t : ℝ)
    (y : PartitionedProfileNoiseIndex G Z α B h P → ℝ)
    (x : PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ) :
    partitionedProfileJet h P extra sets (fun d => R d * ρ d) (fun d => R d * γ d)
        (fun d => R d * ε d) t y x =
      fun o => R o.1.val * partitionedProfileJet h P extra sets ρ γ ε t y x o := by
  classical
  funext o
  unfold partitionedProfileJet
  have hscale : t * (R o.1.val * ε o.1.val) = R o.1.val * (t * ε o.1.val) := by ring
  simp_rw [hscale, coefficientProfileCenter_mul, coefficientProfileWidth_mul,
    monomialArrayPolynomial_eval]
  rw [← booleanCoefficient_const_mul]
  congr 1
  funext s
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem partitionedAllocatedProfileJet_scale (R : D → ℝ) (t : ℝ)
    (y : PartitionedProfileNoiseIndex G Z α B h P → ℝ)
    (x : PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ) :
    partitionedAllocatedProfileJet h P extra sets R t y x =
      fun o => R o.1.val * partitionedAllocatedProfileJet h P extra sets (fun _ => 1) t y x o := by
  have hp (d : D) : principalProfileSize (R d) (Fintype.card (B d)) =
      R d * principalProfileSize 1 (Fintype.card (B d)) := by
    simpa only [mul_one] using principalProfileSize_mul (R d) 1 (Fintype.card (B d))
  have ht (d : D) : tailProfileSize (R d) 1 (Fintype.card (SamplerCoefficientSlot G B h d)) =
      R d * tailProfileSize 1 1 (Fintype.card (SamplerCoefficientSlot G B h d)) := by
    simpa only [mul_one] using tailProfileSize_mul (R d) 1 1 (Fintype.card (SamplerCoefficientSlot G B h d))
  unfold partitionedAllocatedProfileJet
  simp_rw [hp, ht, div_eq_mul_inv, one_mul]
  exact partitionedProfileJet_mul h P extra sets R (fun _ => 4⁻¹) _ _ t y x

omit [Fintype D] in
theorem unitProfilePrincipalSize_pos (d : D) : 0 < unitProfilePrincipalSize (B := B) d :=
  principalProfileSize_pos zero_lt_one _

theorem unitProfileTailSize_pos (d : D) : 0 < unitProfileTailSize (G := G) (B := B) h d :=
  tailProfileSize_pos zero_lt_one zero_lt_one _

omit [Fintype D] [Fintype G] [Fintype α] [DecidableEq α] [DecidablePred P] in
theorem partitionedProfilePrincipal_unit_bounds
    (y : PartitionedProfileNoiseIndex G Z α B h P → ℝ) (hy : ∀ j, |y j| ≤ 1)
    (d : {d // ¬P d}) (b : B d.val) :
    unitProfilePrincipalSize (B := B) d.val ≤
        |partitionedProfilePrincipal h P (unitProfilePrincipalSize (B := B)) y d b| ∧
      |partitionedProfilePrincipal h P (unitProfilePrincipalSize (B := B)) y d b| ≤
        2 * unitProfilePrincipalSize (B := B) d.val := by
  have hγ := unitProfilePrincipalSize_pos (B := B) d.val
  obtain ⟨hl, hu⟩ := abs_le.mp (hy (.inr ⟨d.val, principalCoefficientSlot h d.val b⟩))
  have hlo : unitProfilePrincipalSize (B := B) d.val ≤
      partitionedProfilePrincipal h P (unitProfilePrincipalSize (B := B)) y d b := by
    unfold partitionedProfilePrincipal
    nlinarith
  rw [abs_of_nonneg (hγ.le.trans hlo)]
  refine ⟨hlo, ?_⟩
  unfold partitionedProfilePrincipal
  nlinarith

omit [Fintype D] [Fintype G] [Fintype α] [DecidableEq α] [DecidablePred P] in
theorem partitionedProfilePrincipal_unit_sum
    (y : PartitionedProfileNoiseIndex G Z α B h P → ℝ) (hy : ∀ j, |y j| ≤ 1)
    (d : {d // ¬P d}) :
    (∑ b, |partitionedProfilePrincipal h P (unitProfilePrincipalSize (B := B)) y d b|) ≤ 1 := by
  have hb := allocatedProfile_budget (R := 1) (σ := 1) zero_le_one le_rfl (Fintype.card (B d.val)) 0
  simp only [Nat.cast_zero, mul_zero, add_zero] at hb
  calc
    _ ≤ ∑ _b : B d.val, 2 * unitProfilePrincipalSize (B := B) d.val :=
      Finset.sum_le_sum (fun b _ => (partitionedProfilePrincipal_unit_bounds h P y hy d b).2)
    _ = 2 * principalProfileSize 1 (Fintype.card (B d.val)) * Fintype.card (B d.val) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, unitProfilePrincipalSize]
      ring
    _ ≤ 1 := by linarith

omit [DecidablePred P] in
theorem partitionedProfileTail_unit_sum (d : {d // ¬P d}) :
    (∑ _e ∈ partitionedProfileTerms (G := G) (B := B) h P d,
      |unitProfileTailSize (G := G) (B := B) h d.val|) ≤ 1 := by
  have he := unitProfileTailSize_pos (G := G) (B := B) h d.val
  have hb := allocatedProfile_budget (R := 1) (σ := 1) zero_le_one le_rfl 0
    (Fintype.card (SamplerCoefficientSlot G B h d.val))
  simp only [Nat.cast_zero, mul_zero, add_zero] at hb
  rw [abs_of_pos he, Finset.sum_const, nsmul_eq_mul]
  calc
    _ ≤ (Fintype.card (SamplerCoefficientSlot G B h d.val) : ℝ) *
        unitProfileTailSize (G := G) (B := B) h d.val :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) he.le
    _ ≤ 1 := by unfold unitProfileTailSize; nlinarith

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {D : Type*} [Fintype D] (B : D → Type*) [∀ d, Fintype (B d)]

noncomputable def unitProfilePrincipalLowerBound : ℝ :=
  1 / (8 * (((∑ d, Fintype.card (B d) : ℕ) : ℝ) + 1))

theorem unitProfilePrincipalLowerBound_pos : 0 < unitProfilePrincipalLowerBound B := by
  unfold unitProfilePrincipalLowerBound
  positivity

theorem unitProfilePrincipalLowerBound_le (d : D) :
    unitProfilePrincipalLowerBound B ≤ unitProfilePrincipalSize (B := B) d := by
  classical
  have hcard : Fintype.card (B d) ≤ ∑ a, Fintype.card (B a) :=
    Finset.single_le_sum (f := fun a : D => Fintype.card (B a))
      (fun a _ => Nat.zero_le _) (Finset.mem_univ d)
  unfold unitProfilePrincipalLowerBound unitProfilePrincipalSize principalProfileSize
  apply one_div_le_one_div_of_le (by positivity)
  have hcardR : (Fintype.card (B d) : ℝ) ≤ ((∑ a, Fintype.card (B a) : ℕ) : ℝ) := by
    exact_mod_cast hcard
  linarith

theorem partitionedProfilePrincipal_uniform_lower_bound
    {G Z α : Type*} [Fintype G] [Fintype α] [DecidableEq α]
    (h : D → ℕ) (P : D → Prop) [DecidablePred P]
    (y : PartitionedProfileNoiseIndex G Z α B h P → ℝ) (hy : ∀ j, |y j| ≤ 1)
    (d : {d // ¬P d}) (b : B d.val) :
    unitProfilePrincipalLowerBound B ≤
      |partitionedProfilePrincipal h P (unitProfilePrincipalSize (B := B)) y d b| :=
  (unitProfilePrincipalLowerBound_le B d.val).trans
    (partitionedProfilePrincipal_unit_bounds h P y hy d b).1

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators ContDiff NNReal

theorem partitioned_profile_comparison
    {Ω D G Z α : Type*} [MeasurableSpace Ω]
    [Fintype D] [Fintype G] [Fintype Z] [Fintype α] [DecidableEq α]
    {B : D → Type*} [∀ d, Fintype (B d)]
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (P : D → Prop) [DecidablePred P]
    (extra : G → Option α → Z)
    {O : {d // ¬P d} → Type*} [∀ d, Fintype (O d)] [∀ d, Nonempty (O d)]
    (sets : ∀ d, O d → Finset α) (hsets : ∀ d, Function.Injective (sets d))
    (hcard : ∀ d o, (sets d o).card ≤ h d.val)
    (block : ∀ d, O d → B d.val) (hblock : ∀ d, Function.Injective (block d))
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    {degree : ℕ} (hdegree : ∀ d, h d ≤ degree)
    (z : Ω → PartitionedProfileNoiseIndex G Z α B h P → ℝ)
    (hz : ∀ j, Measurable (fun a => z a j)) {ε : ℝ} (hε : 0 < ε) :
    let t := booleanPerturbationScale (B := fun d : {d // ¬P d} => B d.val) (O := O) (α := α)
      (PartitionedProfileNoiseIndex G Z α B h P) (fun d : {d // ¬P d} => h d.val)
      (fun d => unitProfilePrincipalSize (B := B) d.val)
      (fun d => 2 * unitProfilePrincipalSize (B := B) d.val) A T degree 1 1 ε
    0 < t ∧ t ≤ 1 ∧
      ∀ μ : Measure Ω, IsProbabilityMeasure μ → (∀ᵐ a ∂μ, ∀ j, |z a j| ≤ 1) →
      ∀ R : D → ℝ, ∀ f : Ω × ((Σ d, O d) → ℝ) → ℝ,
      Measurable f → (∀ p, ‖f p‖ ≤ 1) →
      |(∫ p, f (p.1, partitionedAllocatedProfileJet h P extra sets R 0 (z p.1) p.2)
          ∂μ.prod (jointBooleanSource (fun d : {d // ¬P d} => h d.val))) -
        ∫ p, f (p.1, partitionedAllocatedProfileJet h P extra sets R t (z p.1) p.2)
          ∂μ.prod (jointBooleanSource (fun d : {d // ¬P d} => h d.val))| ≤ ε := by
  classical
  let c := fun a => partitionedProfilePrincipal h P (unitProfilePrincipalSize (B := B)) (z a)
  have hc (d : {d // ¬P d}) (b : B d.val) : Measurable (fun a => c a d b) := by
    dsimp [c, partitionedProfilePrincipal]
    exact measurable_const.add (measurable_const.mul (hz _))
  obtain ⟨t, ht, ht1, hteq, hcomp⟩ := exists_random_coefficient_array_tolerance_with_scale
    (Y := Ω × ((Σ d, O d) → ℝ)) c hc z hz sets hsets (fun d : {d // ¬P d} => h d.val)
    (fun d => hh d.val) hcard block hblock
    (fun d => unitProfilePrincipalSize (B := B) d.val)
    (fun d => 2 * unitProfilePrincipalSize (B := B) d.val)
    (fun d => unitProfilePrincipalSize_pos (B := B) d.val)
    (fun d => mul_nonneg (by norm_num) (unitProfilePrincipalSize_pos (B := B) d.val).le)
    ψ hψ hrange hzero hone A T hLip hTransition
    (partitionedProfileTerms (G := G) (B := B) h P)
    (fun d _ => unitProfileTailSize (G := G) (B := B) h d.val)
    (fun _ e => e.val) (fun d e => .inr ⟨d.val, e⟩) (partitionedProfileInput P extra)
    (fun d => hdegree d.val) (fun d e _ => e.property.trans (hdegree d.val))
    (Csum := 1) (Wsum := 1) zero_le_one zero_le_one (partitionedProfileTail_unit_sum h P) hε
  dsimp only
  rw [← hteq]
  refine ⟨ht, ht1, ?_⟩
  intro μ hμ hbox R f hf hfb
  have hclow : ∀ᵐ a ∂μ, ∀ d o, unitProfilePrincipalSize (B := B) d.val ≤ |c a d (block d o)| := by
    filter_upwards [hbox] with a ha
    intro d o
    exact (partitionedProfilePrincipal_unit_bounds h P (z a) ha d (block d o)).1
  have hcup : ∀ᵐ a ∂μ, ∀ d o, |c a d (block d o)| ≤ 2 * unitProfilePrincipalSize (B := B) d.val := by
    filter_upwards [hbox] with a ha
    intro d o
    exact (partitionedProfilePrincipal_unit_bounds h P (z a) ha d (block d o)).2
  have hcsum : ∀ᵐ a ∂μ, ∀ d, (∑ b, |c a d b|) ≤ 1 := by
    filter_upwards [hbox] with a ha
    exact partitionedProfilePrincipal_unit_sum h P (z a) ha
  let F : Ω × ((Σ d, O d) → ℝ) → Ω × ((Σ d, O d) → ℝ) := fun p =>
    (p.1, fun o => R o.1.val *
      (booleanConstantJet sets (partitionedProfileConstant h P (fun _ => 1 / 4) (z p.1)) o + p.2 o))
  have hF : Measurable F := by
    apply measurable_fst.prodMk
    apply Measurable.of_eval
    intro o
    have hzj := (hz (.inr ⟨o.1.val, constantCoefficientSlot _ _⟩)).comp
      (measurable_fst : Measurable (Prod.fst : Ω × ((Σ d, O d) → ℝ) → Ω))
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
  simpa only [hFzero, hFactual] using hcomp μ hμ hbox hclow hcup hcsum F hF f hf hfb

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

variable {D G Z α : Type*} [Fintype D] [Fintype G] [Fintype Z] [Fintype α] [DecidableEq α]
  {B : D → Type*} [∀ d, Fintype (B d)] (h : D → ℕ)
  (P : D → Prop) [DecidablePred P]
  {O : {d // ¬P d} → Type*} [∀ d, Fintype (O d)]
  (sets : ∀ d, O d → Finset α)

noncomputable def partitionedIdealMap
    (y : PartitionedProfileNoiseIndex G Z α B h P → ℝ)
    (x : PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ) :
    (Σ d, O d) → ℝ :=
  booleanConstantJet sets (partitionedProfileConstant h P (fun _ => 1 / 4) y) +
    jointBooleanSampler (fun d : {d // ¬P d} => h d.val)
      (partitionedProfilePrincipal h P (unitProfilePrincipalSize (B := B)) y) sets x

omit [Fintype D] [Fintype G] [Fintype Z] [DecidablePred P] [∀ d, Fintype (O d)] in
theorem partitionedIdealMap_measurable {Ω : Type*} [MeasurableSpace Ω]
    (z : Ω → PartitionedProfileNoiseIndex G Z α B h P → ℝ)
    (hz : ∀ j, Measurable (fun a => z a j)) :
    Measurable (fun p : Ω ×
      (PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ) =>
      partitionedIdealMap h P sets (z p.1) p.2) := by
  have hc (d : {d // ¬P d}) (b : B d.val) : Measurable (fun a =>
      partitionedProfilePrincipal h P (unitProfilePrincipalSize (B := B)) (z a) d b) := by
    dsimp [partitionedProfilePrincipal]
    exact measurable_const.add (measurable_const.mul (hz _))
  have hb : Measurable (fun a => booleanConstantJet sets
      (partitionedProfileConstant h P (fun _ => 1 / 4) (z a))) := by
    apply booleanConstantJet_measurable_comp sets
      (fun a => partitionedProfileConstant h P (fun _ => 1 / 4) (z a))
    intro d
    dsimp [partitionedProfileConstant]
    exact measurable_const.mul (hz _)
  unfold partitionedIdealMap
  exact (hb.comp measurable_fst).add
    (jointBooleanSampler_measurable_frozen (fun d : {d // ¬P d} => h d.val) sets
      (fun a => partitionedProfilePrincipal h P (unitProfilePrincipalSize (B := B)) (z a)) hc)

omit [Fintype Z] [∀ d, Fintype (O d)] in
theorem partitionedAllocatedProfileJet_zero (hh : ∀ d, 0 < h d)
    (extra : G → Option α → Z) (R : D → ℝ)
    (y : PartitionedProfileNoiseIndex G Z α B h P → ℝ)
    (x : PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ) :
    partitionedAllocatedProfileJet h P extra sets R 0 y x =
      fun o => R o.1.val * partitionedIdealMap h P sets y x o := by
  rw [partitionedAllocatedProfileJet_scale]
  unfold partitionedAllocatedProfileJet
  rw [partitionedProfileJet_eq h P extra sets hh, coefficientArraySampler_zero]
  rfl

noncomputable def partitionedRegularizedIdeal (δ : ℝ≥0)
    (y : PartitionedProfileNoiseIndex G Z α B h P → ℝ) : ((Σ d, O d) → ℝ) → ℝ :=
  regularizedImageDensity (jointBooleanSource (fun d : {d // ¬P d} => h d.val))
    (partitionedIdealMap h P sets y) δ

omit [Fintype G] [Fintype Z] in
theorem partitionedRegularizedIdeal_measurable {Ω : Type*} [MeasurableSpace Ω]
    (δ : ℝ≥0) (z : Ω → PartitionedProfileNoiseIndex G Z α B h P → ℝ)
    (hz : ∀ j, Measurable (fun a => z a j)) :
    Measurable (fun p : Ω × ((Σ d, O d) → ℝ) =>
      partitionedRegularizedIdeal h P sets δ (z p.1) p.2) :=
  conditionalRegularizedDensity_measurable _ _ (partitionedIdealMap_measurable h P sets z hz) δ

omit [Fintype G] [Fintype Z] in
theorem partitionedRegularizedIdeal_probability (δ : ℝ≥0) (hδ : 0 < δ)
    (y : PartitionedProfileNoiseIndex G Z α B h P → ℝ) :
    (∀ x, 0 ≤ partitionedRegularizedIdeal h P sets δ y x) ∧
      Integrable (partitionedRegularizedIdeal h P sets δ y) ∧
      (∫ x, partitionedRegularizedIdeal h P sets δ y x) = 1 := by
  apply regularizedImageDensity_probability _ _ _ δ hδ
  exact measurable_const.add
    (jointBooleanSampler_contDiff (fun d : {d // ¬P d} => h d.val) _ sets).continuous.measurable

omit [Fintype G] [Fintype Z] in
theorem partitionedRegularizedIdeal_bounds (δ : ℝ≥0) (hδ : 0 < δ)
    (y : PartitionedProfileNoiseIndex G Z α B h P → ℝ) :
    (∀ x, partitionedRegularizedIdeal h P sets δ y x ∈
      Set.Icc (0 : ℝ) (δ⁻¹ ^ Fintype.card (Σ d, O d) : ℝ≥0)) ∧
      LipschitzWith (affineProductProfileLip (Σ d, O d) δ)
        (partitionedRegularizedIdeal h P sets δ y) := by
  apply regularizedImageDensity_bounds _ _ _ δ hδ
  exact measurable_const.add
    (jointBooleanSampler_contDiff (fun d : {d // ¬P d} => h d.val) _ sets).continuous.measurable

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators ContDiff NNReal

theorem partitioned_profile_comparison_below
    {Ω D G Z α : Type*} [MeasurableSpace Ω]
    [Fintype D] [Fintype G] [Fintype Z] [Fintype α] [DecidableEq α]
    {B : D → Type*} [∀ d, Fintype (B d)]
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (P : D → Prop) [DecidablePred P]
    (extra : G → Option α → Z)
    {O : {d // ¬P d} → Type*} [∀ d, Fintype (O d)] [∀ d, Nonempty (O d)]
    (sets : ∀ d, O d → Finset α) (hsets : ∀ d, Function.Injective (sets d))
    (hcard : ∀ d o, (sets d o).card ≤ h d.val)
    (block : ∀ d, O d → B d.val) (hblock : ∀ d, Function.Injective (block d))
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    {degree : ℕ} (hdegree : ∀ d, h d ≤ degree)
    (z : Ω → PartitionedProfileNoiseIndex G Z α B h P → ℝ)
    (hz : ∀ j, Measurable (fun a => z a j)) {ε : ℝ} (hε : 0 < ε) :
    let t := booleanPerturbationScale (B := fun d : {d // ¬P d} => B d.val) (O := O) (α := α)
      (PartitionedProfileNoiseIndex G Z α B h P) (fun d : {d // ¬P d} => h d.val)
      (fun d => unitProfilePrincipalSize (B := B) d.val)
      (fun d => 2 * unitProfilePrincipalSize (B := B) d.val) A T degree 1 1 ε
    0 < t ∧ t ≤ 1 ∧
      ∀ s : ℝ, |s| ≤ t →
      ∀ μ : Measure Ω, IsProbabilityMeasure μ → (∀ᵐ a ∂μ, ∀ j, |z a j| ≤ 1) →
      ∀ R : D → ℝ, ∀ f : Ω × ((Σ d, O d) → ℝ) → ℝ,
      Measurable f → (∀ p, ‖f p‖ ≤ 1) →
      |(∫ p, f (p.1, partitionedAllocatedProfileJet h P extra sets R 0 (z p.1) p.2)
          ∂μ.prod (jointBooleanSource (fun d : {d // ¬P d} => h d.val))) -
        ∫ p, f (p.1, partitionedAllocatedProfileJet h P extra sets R s (z p.1) p.2)
          ∂μ.prod (jointBooleanSource (fun d : {d // ¬P d} => h d.val))| ≤ ε := by
  classical
  let c := fun a => partitionedProfilePrincipal h P (unitProfilePrincipalSize (B := B)) (z a)
  have hc (d : {d // ¬P d}) (b : B d.val) : Measurable (fun a => c a d b) := by
    dsimp [c, partitionedProfilePrincipal]
    exact measurable_const.add (measurable_const.mul (hz _))
  obtain ⟨t, ht, ht1, hteq, hcomp⟩ := exists_random_coefficient_smaller_tolerance_with_scale
    (Y := Ω × ((Σ d, O d) → ℝ)) c hc z hz sets hsets (fun d : {d // ¬P d} => h d.val)
    (fun d => hh d.val) hcard block hblock
    (fun d => unitProfilePrincipalSize (B := B) d.val)
    (fun d => 2 * unitProfilePrincipalSize (B := B) d.val)
    (fun d => unitProfilePrincipalSize_pos (B := B) d.val)
    (fun d => mul_nonneg (by norm_num) (unitProfilePrincipalSize_pos (B := B) d.val).le)
    ψ hψ hrange hzero hone A T hLip hTransition
    (partitionedProfileTerms (G := G) (B := B) h P)
    (fun d _ => unitProfileTailSize (G := G) (B := B) h d.val)
    (fun _ e => e.val) (fun d e => .inr ⟨d.val, e⟩) (partitionedProfileInput P extra)
    (fun d => hdegree d.val) (fun d e _ => e.property.trans (hdegree d.val))
    (Csum := 1) (Wsum := 1) zero_le_one zero_le_one (partitionedProfileTail_unit_sum h P) hε
  dsimp only
  rw [← hteq]
  refine ⟨ht, ht1, ?_⟩
  intro s hs μ hμ hbox R f hf hfb
  have hclow : ∀ᵐ a ∂μ, ∀ d o, unitProfilePrincipalSize (B := B) d.val ≤ |c a d (block d o)| := by
    filter_upwards [hbox] with a ha
    intro d o
    exact (partitionedProfilePrincipal_unit_bounds h P (z a) ha d (block d o)).1
  have hcup : ∀ᵐ a ∂μ, ∀ d o, |c a d (block d o)| ≤ 2 * unitProfilePrincipalSize (B := B) d.val := by
    filter_upwards [hbox] with a ha
    intro d o
    exact (partitionedProfilePrincipal_unit_bounds h P (z a) ha d (block d o)).2
  have hcsum : ∀ᵐ a ∂μ, ∀ d, (∑ b, |c a d b|) ≤ 1 := by
    filter_upwards [hbox] with a ha
    exact partitionedProfilePrincipal_unit_sum h P (z a) ha
  let F : Ω × ((Σ d, O d) → ℝ) → Ω × ((Σ d, O d) → ℝ) := fun p =>
    (p.1, fun o => R o.1.val *
      (booleanConstantJet sets (partitionedProfileConstant h P (fun _ => 1 / 4) (z p.1)) o + p.2 o))
  have hF : Measurable F := by
    apply measurable_fst.prodMk
    apply Measurable.of_eval
    intro o
    have hzj := (hz (.inr ⟨o.1.val, constantCoefficientSlot _ _⟩)).comp
      (measurable_fst : Measurable (Prod.fst : Ω × ((Σ d, O d) → ℝ) → Ω))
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
  simpa only [hFzero, hFactual] using hcomp s hs μ hμ hbox hclow hcup hcsum F hF f hf hfb

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

abbrev ActiveProfileCoefficientIndex {D : Type*} (G : Type*) (B : D → Type*)
    (h : D → ℕ) (P : D → Prop) := Σ d : {d // ¬P d}, SamplerCoefficientSlot G B h d.val

def profileNoiseWithActive {D G Z α : Type*} {B : D → Type*}
    (h : D → ℕ) (P : D → Prop) [DecidablePred P]
    (z : PartitionedProfileNoiseIndex G Z α B h P → ℝ)
    (r : ActiveProfileCoefficientIndex G B h P → ℝ) :
    PartitionedProfileNoiseIndex G Z α B h P → ℝ
  | .inl j => z (.inl j)
  | .inr ⟨d, e⟩ => if hp : P d then z (.inr ⟨d, e⟩) else r ⟨⟨d, hp⟩, e⟩

theorem profileNoiseWithActive_active {D G Z α : Type*} {B : D → Type*}
    (h : D → ℕ) (P : D → Prop) [DecidablePred P]
    (z : PartitionedProfileNoiseIndex G Z α B h P → ℝ)
    (r : ActiveProfileCoefficientIndex G B h P → ℝ)
    (d : {d // ¬P d}) (e : SamplerCoefficientSlot G B h d.val) :
    profileNoiseWithActive h P z r (.inr ⟨d.val, e⟩) = r ⟨d, e⟩ := by
  simp only [profileNoiseWithActive, dite_eq_right d.property]

theorem profileNoiseWithActive_abs_le {D G Z α : Type*} {B : D → Type*}
    (h : D → ℕ) (P : D → Prop) [DecidablePred P]
    (z : PartitionedProfileNoiseIndex G Z α B h P → ℝ)
    (r : ActiveProfileCoefficientIndex G B h P → ℝ)
    (hz : ∀ j, |z j| ≤ 1) (hr : ∀ j, |r j| ≤ 1)
    (j : PartitionedProfileNoiseIndex G Z α B h P) :
    |profileNoiseWithActive h P z r j| ≤ 1 := by
  rcases j with j | ⟨d, e⟩
  · exact hz _
  · dsimp only [profileNoiseWithActive]
    split_ifs with hp
    · exact hz _
    · exact hr _

theorem profileNoiseWithActive_measurable {Ω D G Z α : Type*} [MeasurableSpace Ω]
    {B : D → Type*} (h : D → ℕ) (P : D → Prop) [DecidablePred P]
    (z : Ω → PartitionedProfileNoiseIndex G Z α B h P → ℝ)
    (r : Ω → ActiveProfileCoefficientIndex G B h P → ℝ)
    (hz : ∀ j, Measurable (fun a => z a j)) (hr : ∀ j, Measurable (fun a => r a j))
    (j : PartitionedProfileNoiseIndex G Z α B h P) :
    Measurable (fun a => profileNoiseWithActive h P (z a) (r a) j) := by
  rcases j with j | ⟨d, e⟩
  · exact hz _
  · by_cases hp : P d
    · simpa only [profileNoiseWithActive, dite_eq_left hp] using hz (.inr ⟨d, e⟩)
    · simpa only [profileNoiseWithActive, dite_eq_right hp] using hr ⟨⟨d, hp⟩, e⟩

theorem partitionedIdealMap_withActive_eq {D G Z α : Type*} [Fintype α] [DecidableEq α]
    {B : D → Type*} [∀ d, Fintype (B d)] (h : D → ℕ)
    (P : D → Prop) [DecidablePred P] {O : {d // ¬P d} → Type*}
    (sets : ∀ d, O d → Finset α)
    (z : PartitionedProfileNoiseIndex G Z α B h P → ℝ)
    (r : ActiveProfileCoefficientIndex G B h P → ℝ) :
    partitionedIdealMap h P sets (profileNoiseWithActive h P z r) =
      partitionedIdealMap h P sets (profileNoiseWithActive (Z := Z) (α := α) h P (fun _ => 0) r) := by
  have hc : partitionedProfilePrincipal h P (unitProfilePrincipalSize (B := B))
      (profileNoiseWithActive h P z r) =
      partitionedProfilePrincipal h P (unitProfilePrincipalSize (B := B))
        (profileNoiseWithActive (Z := Z) (α := α) h P (fun _ => 0) r) := by
    funext d b
    simp only [partitionedProfilePrincipal, profileNoiseWithActive_active]
  have hb : partitionedProfileConstant h P (fun _ => 1 / 4) (profileNoiseWithActive h P z r) =
      partitionedProfileConstant h P (fun _ => 1 / 4) (profileNoiseWithActive (Z := Z) (α := α) h P (fun _ => 0) r) := by
    funext d
    simp only [partitionedProfileConstant, profileNoiseWithActive_active]
  unfold partitionedIdealMap
  rw [hc, hb]

theorem partitionedRegularizedIdeal_withActive_eq {D G Z α : Type*}
    [Fintype D] [Fintype α] [DecidableEq α]
    {B : D → Type*} [∀ d, Fintype (B d)] (h : D → ℕ)
    (P : D → Prop) [DecidablePred P] {O : {d // ¬P d} → Type*} [∀ d, Fintype (O d)]
    (sets : ∀ d, O d → Finset α) (δ : ℝ≥0)
    (z : PartitionedProfileNoiseIndex G Z α B h P → ℝ)
    (r : ActiveProfileCoefficientIndex G B h P → ℝ) :
    partitionedRegularizedIdeal h P sets δ (profileNoiseWithActive h P z r) =
      partitionedRegularizedIdeal h P sets δ (profileNoiseWithActive (Z := Z) (α := α) h P (fun _ => 0) r) := by
  unfold partitionedRegularizedIdeal
  rw [partitionedIdealMap_withActive_eq]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.PartitionedProfileMassComparison
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

noncomputable def booleanMassToleranceC2 {D α : Type*} [Fintype D] [Fintype α]
    {B : D → Type*} [∀ d, Fintype (B d)] (Z : Type*) [Fintype Z]
    (h : D → ℕ) (degree : ℕ) (Wsum : ℝ) : ℝ :=
  polynomialMassC2Budget (Fintype.card (PolynomialParameter Z (JointBlockParameter B h α)))
    (degree + 1) (booleanJetMassBudget (Fintype.card α) degree Wsum)

noncomputable def booleanMassPerturbationScale {D α : Type*} [Fintype D] [Fintype α] [DecidableEq α]
    {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
    (Z : Type*) [Fintype Z] (h : D → ℕ) (c₀ C : D → ℝ) (A T : ℝ≥0)
    (degree : ℕ) (Wsum ε : ℝ) : ℝ :=
  polynomialPerturbationScale
    (jointBooleanInverseBudget (O := O) (α := α) h C (booleanToleranceMinor (O := O) (α := α) h c₀ ε))
    (booleanMassToleranceC2 (B := B) (α := α) Z h degree Wsum)
    (booleanToleranceDivergence (B := B) (O := O) (α := α) h c₀ C A T ε)
    (ε / 2) (Fintype.card (Σ d, O d))

theorem booleanMassToleranceC2_nonneg {D α : Type*} [Fintype D] [Fintype α]
    {B : D → Type*} [∀ d, Fintype (B d)] (Z : Type*) [Fintype Z]
    (h : D → ℕ) (degree : ℕ) {Wsum : ℝ} (hWsum : 0 ≤ Wsum) :
    0 ≤ booleanMassToleranceC2 (B := B) (α := α) Z h degree Wsum :=
  polynomialMassC2Budget_nonneg _ _ (booleanJetMassBudget_nonneg _ _ hWsum)

theorem booleanMassToleranceC2_le_exp {D α : Type*} [Fintype D] [Fintype α]
    {B : D → Type*} [∀ d, Fintype (B d)] (Z : Type*) [Fintype Z]
    (h : D → ℕ) (degree : ℕ) {Wsum P V : ℝ} (hWsum : 0 ≤ Wsum) (hV : 0 ≤ V)
    (hW : Wsum ≤ Real.exp P)
    (hN : (Fintype.card (PolynomialParameter Z (JointBlockParameter B h α)) : ℝ) ≤ Real.exp V) :
    booleanMassToleranceC2 (B := B) (α := α) Z h degree Wsum ≤
      Real.exp (2 * V + 2 * ((degree : ℝ) + 1) + booleanJetMassLog (Fintype.card α) degree P + 2) := by
  simpa only [booleanMassToleranceC2, Nat.cast_add, Nat.cast_one] using polynomialMassC2Budget_le_exp
    (Fintype.card (PolynomialParameter Z (JointBlockParameter B h α))) (degree + 1)
    hV (booleanJetMassBudget_nonneg _ _ hWsum) hN (booleanJetMassBudget_le_exp _ _ hWsum hW)

theorem booleanMassPerturbationScale_inverse_le_exp {D α : Type*}
    [Fintype D] [Fintype α] [DecidableEq α]
    {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)] [∀ d, Nonempty (O d)]
    (Z : Type*) [Fintype Z] (h : D → ℕ) (hh : ∀ d, 0 < h d) (c₀ C : D → ℝ)
    (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d) (A T : ℝ≥0) (degree : ℕ)
    {Wsum ε P : ℝ} (hWsum : 0 ≤ Wsum) (hε : 0 < ε) (hP : 0 ≤ P)
    (hm : (Fintype.card (Σ d, O d) : ℝ) ≤ Real.exp P)
    (hK : (jointBooleanInverseBudget (O := O) (α := α) h C
      (booleanToleranceMinor (O := O) (α := α) h c₀ ε) : ℝ) ≤ Real.exp P)
    (hM : booleanMassToleranceC2 (B := B) (α := α) Z h degree Wsum ≤ Real.exp P)
    (hQ : booleanToleranceDivergence (B := B) (O := O) (α := α) h c₀ C A T ε ≤ Real.exp P)
    (hεP : (ε / 2)⁻¹ ≤ Real.exp P) :
    (booleanMassPerturbationScale (B := B) (O := O) (α := α) Z h c₀ C A T degree Wsum ε)⁻¹ ≤
      Real.exp (6 * P + 8) :=
  polynomialPerturbationScale_inverse_le_exp (by positivity)
    (booleanMassToleranceC2_nonneg Z h degree hWsum)
    (booleanToleranceDivergence_nonneg h hh c₀ C hc₀ hC A T hε)
    (half_pos hε) hP _ hm hK hM hQ hεP

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

variable {D α : Type*} [Fintype D] [Fintype α]
  {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]

noncomputable def booleanMassInputLog (h : D → ℕ) (degree : ℕ) (P E V : ℝ) : ℝ :=
  let E' := E + Fintype.card D + 3
  jointBooleanPerturbationLog (B := B) (O := O) (α := α) h P E' +
    jointBooleanInverseLog (O := O) (α := α) h P E' +
    (2 * V + 2 * ((degree : ℝ) + 1) + booleanJetMassLog (Fintype.card α) degree P + 2) +
    Fintype.card (Σ d, O d) + E + 3

theorem booleanMassInputLog_nonneg (h : D → ℕ) (degree : ℕ) {P E V : ℝ}
    (hP : 0 ≤ P) (hE : 0 ≤ E) (hV : 0 ≤ V) :
    0 ≤ booleanMassInputLog (B := B) (O := O) (α := α) h degree P E V := by
  have hE' : 0 ≤ E + Fintype.card D + 3 := by positivity
  have := jointBooleanPerturbationLog_nonneg (B := B) (O := O) (α := α) h hP hE'
  have := jointBooleanInverseLog_nonneg (O := O) (α := α) h hP hE'
  unfold booleanMassInputLog booleanJetMassLog
  positivity

theorem booleanMassPerturbationScale_input_le_exp [DecidableEq α] [∀ d, Nonempty (O d)]
    (Z : Type*) [Fintype Z] (h : D → ℕ) (hh : ∀ d, 0 < h d)
    (c₀ C : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d)
    (A T : ℝ≥0) (degree : ℕ) {Wsum ε P E V : ℝ}
    (hWsum : 0 ≤ Wsum) (hε : 0 < ε) (hP : 0 ≤ P) (hE : 0 ≤ E) (hV : 0 ≤ V)
    (hcP : ∀ d, (c₀ d)⁻¹ ≤ Real.exp P) (hCP : ∀ d, C d ≤ Real.exp P)
    (hAP : (A : ℝ) ≤ Real.exp P) (hTP : (T : ℝ) ≤ Real.exp P)
    (hWP : Wsum ≤ Real.exp P) (hεE : ε⁻¹ ≤ Real.exp E)
    (hNV : (Fintype.card (PolynomialParameter Z (JointBlockParameter B h α)) : ℝ) ≤ Real.exp V) :
    (booleanMassPerturbationScale (B := B) (O := O) (α := α) Z h c₀ C A T degree Wsum ε)⁻¹ ≤
      Real.exp (6 * booleanMassInputLog (B := B) (O := O) (α := α) h degree P E V + 8) := by
  let E' := E + Fintype.card D + 3
  have hE' : 0 ≤ E' := by dsimp [E']; positivity
  have hK0 := jointBooleanInverseLog_nonneg (O := O) (α := α) h hP hE'
  have hQ0 := jointBooleanPerturbationLog_nonneg (B := B) (O := O) (α := α) h hP hE'
  have hM0 : 0 ≤ 2 * V + 2 * ((degree : ℝ) + 1) +
      booleanJetMassLog (Fintype.card α) degree P + 2 := by
    unfold booleanJetMassLog
    positivity
  have hηE : ((ε / 4) / ((Fintype.card D : ℝ) + 1))⁻¹ ≤ Real.exp E' := by
    rw [inv_div, div_div_eq_mul_div, div_eq_mul_inv]
    calc
      _ ≤ (Real.exp (Fintype.card D) * Real.exp 3) * Real.exp E := by
        gcongr
        · exact Real.add_one_le_exp _
        · linarith [Real.add_one_le_exp (3 : ℝ)]
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [E']; ring
  have hη : ∀ _d : D, 0 < (ε / 4) / ((Fintype.card D : ℝ) + 1) := by
    intro d
    positivity
  have hK := jointBooleanInverseBudget_canonical_le_exp (O := O) (α := α)
    h hh c₀ C (fun _ => (ε / 4) / ((Fintype.card D : ℝ) + 1)) hc₀ hC hη
    hP hE' hcP hCP (fun _ => hηE)
  have hM := booleanMassToleranceC2_le_exp (B := B) (α := α) Z h degree hWsum hV hWP hNV
  have hQ := booleanToleranceDivergence_le_exp (B := B) (O := O) (α := α)
    h hh c₀ C hc₀ hC hε hP hE' hcP hCP hηE A T hAP hTP
  have hm : (Fintype.card (Σ d, O d) : ℝ) ≤ Real.exp (Fintype.card (Σ d, O d) : ℝ) := by
    linarith [Real.add_one_le_exp (Fintype.card (Σ d, O d) : ℝ)]
  have ha : (ε / 2)⁻¹ ≤ Real.exp (E + 1) := by
    rw [inv_div, div_eq_mul_inv]
    calc
      _ ≤ Real.exp 1 * Real.exp E := by
        gcongr
        linarith [Real.add_one_le_exp (1 : ℝ)]
      _ = _ := by rw [← Real.exp_add, add_comm]
  apply booleanMassPerturbationScale_inverse_le_exp Z h hh c₀ C hc₀ hC A T degree hWsum hε
    (booleanMassInputLog_nonneg h degree hP hE hV)
  · apply hm.trans
    apply Real.exp_le_exp.mpr
    unfold booleanMassInputLog
    change _ ≤ jointBooleanPerturbationLog (B := B) (O := O) (α := α) h P E' +
      jointBooleanInverseLog (O := O) (α := α) h P E' +
      (2 * V + 2 * ((degree : ℝ) + 1) + booleanJetMassLog (Fintype.card α) degree P + 2) +
      Fintype.card (Σ d, O d) + E + 3
    linarith
  · apply hK.trans
    apply Real.exp_le_exp.mpr
    unfold booleanMassInputLog
    change _ ≤ jointBooleanPerturbationLog (B := B) (O := O) (α := α) h P E' +
      jointBooleanInverseLog (O := O) (α := α) h P E' +
      (2 * V + 2 * ((degree : ℝ) + 1) + booleanJetMassLog (Fintype.card α) degree P + 2) +
      Fintype.card (Σ d, O d) + E + 3
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (Σ d, O d))]
  · apply hM.trans
    apply Real.exp_le_exp.mpr
    unfold booleanMassInputLog
    change _ ≤ jointBooleanPerturbationLog (B := B) (O := O) (α := α) h P E' +
      jointBooleanInverseLog (O := O) (α := α) h P E' +
      (2 * V + 2 * ((degree : ℝ) + 1) + booleanJetMassLog (Fintype.card α) degree P + 2) +
      Fintype.card (Σ d, O d) + E + 3
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (Σ d, O d))]
  · apply hQ.trans
    apply Real.exp_le_exp.mpr
    unfold booleanMassInputLog
    change _ ≤ jointBooleanPerturbationLog (B := B) (O := O) (α := α) h P E' +
      jointBooleanInverseLog (O := O) (α := α) h P E' +
      (2 * V + 2 * ((degree : ℝ) + 1) + booleanJetMassLog (Fintype.card α) degree P + 2) +
      Fintype.card (Σ d, O d) + E + 3
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (Σ d, O d))]
  · apply ha.trans
    apply Real.exp_le_exp.mpr
    unfold booleanMassInputLog
    change _ ≤ jointBooleanPerturbationLog (B := B) (O := O) (α := α) h P E' +
      jointBooleanInverseLog (O := O) (α := α) h P E' +
      (2 * V + 2 * ((degree : ℝ) + 1) + booleanJetMassLog (Fintype.card α) degree P + 2) +
      Fintype.card (Σ d, O d) + E + 3
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (Σ d, O d))]

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff NNReal BigOperators

theorem exists_random_coefficient_mass_tolerance_with_scale
    {Ω D K Z α Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [Fintype D] [DecidableEq D] [Fintype Z] [DecidableEq Z] [Fintype α] [DecidableEq α]
    {B O L : D → Type*} [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
    [∀ d, Fintype (O d)] [∀ d, DecidableEq (O d)] [∀ d, Nonempty (O d)]
    (c : Ω → ∀ d, B d → ℝ) (hc : ∀ d b, Measurable (fun a => c a d b))
    (z : Ω → Z → ℝ) (hz : ∀ j, Measurable (fun a => z a j))
    (sets : ∀ d, O d → Finset α) (hsets : ∀ d, Function.Injective (sets d))
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (hcard : ∀ d o, (sets d o).card ≤ h d)
    (block : ∀ d, O d → B d) (hblock : ∀ d, Function.Injective (block d))
    (c₀ C : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (terms : ∀ d, Finset (L d)) (weight : ∀ d, L d → ℝ) (exponent : ∀ d, L d → K →₀ ℕ)
    (coefficientIndex : ∀ d, L d → Z)
    (inputIndex : K → Option α → Z ⊕ JointBlockParameter B h α)
    {degree : ℕ}
    (htaildegree : ∀ d n, n ∈ terms d → (exponent d n).sum (fun _ e => e) ≤ degree)
    {Wsum : ℝ} (hWsum : 0 ≤ Wsum)
    (hwsum : ∀ d, (∑ n ∈ terms d, |weight d n|) ≤ Wsum)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      t = booleanMassPerturbationScale (B := B) (O := O) (α := α) Z h c₀ C A T degree Wsum ε ∧
      ∀ μ : Measure Ω, IsProbabilityMeasure μ →
      (∀ᵐ a ∂μ, ∀ j, |z a j| ≤ 1) →
      (∀ᵐ a ∂μ, ∀ d o, c₀ d ≤ |c a d (block d o)|) →
      (∀ᵐ a ∂μ, ∀ d o, |c a d (block d o)| ≤ C d) →
      ∀ P : Ω × ((Σ d, O d) → ℝ) → Y, Measurable P →
      ∀ φ : Y → ℝ, Measurable φ → (∀ y, ‖φ y‖ ≤ 1) →
        |(∫ p, φ (P (p.1, jointBooleanSampler h (c p.1) sets p.2)) ∂μ.prod (jointBooleanSource h)) -
          ∫ p, φ (P (p.1, coefficientArraySampler h (c p.1) sets terms weight exponent
            coefficientIndex inputIndex t (z p.1) p.2)) ∂μ.prod (jointBooleanSource h)| ≤ ε := by
  let η : D → ℝ := fun _ => (ε / 4) / ((Fintype.card D : ℝ) + 1)
  have hη (d : D) : 0 < η d := by dsimp [η]; positivity
  have hsum : (∑ d, η d) ≤ ε / 4 := by
    simp only [η, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  let κ := fun d => canonicalCubeMinorThreshold Unit (O d) α (h d) (c₀ d) (η d)
  have hκ (d : D) : 0 < κ d := canonicalCubeMinorThreshold_pos Unit (O d) α (hh d) (hc₀ d) (hη d)
  let r := fun d (_ : B d × Fin (h d)) =>
    scalarCubeProductBoundaryRadius (B d × Fin (h d)) α (η d / 2)
  have hr (d : D) (i : B d × Fin (h d)) : 0 < r d i :=
    scalarCubeProductBoundaryRadius_pos (B d × Fin (h d)) α (half_pos (hη d))
  let Kinv := jointBooleanInverseBudget (O := O) (α := α) h C κ
  let Hderiv := jointBooleanDerivativeBudget (B := B) (O := O) (α := α) h C
  let S := jointBooleanWeightBudget (O := O) (α := α) h C A T r κ
  have hS : 0 ≤ S := jointBooleanWeightBudget_nonneg h C hC A T r (fun d i => (hr d i).le)
    κ (fun d => (hκ d).le)
  let M := polynomialMassC2Budget (Fintype.card (PolynomialParameter Z (JointBlockParameter B h α)))
    (degree + 1) (booleanJetMassBudget (Fintype.card α) degree Wsum)
  have hM : 0 ≤ M := polynomialMassC2Budget_nonneg _ _ (booleanJetMassBudget_nonneg _ _ hWsum)
  let Q := 1 + 2 * (Kinv : ℝ) * S + (Fintype.card (JointBlockParameter B h α) : ℝ) *
    ((2 * (Kinv : ℝ)) ^ 2 * ((Hderiv : ℝ) + 1))
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  let t := polynomialPerturbationScale Kinv M Q (ε / 2) (Fintype.card (Σ d, O d))
  have ht := polynomialPerturbationScale_spec Kinv.coe_nonneg hM hQ (half_pos hε) (Fintype.card (Σ d, O d))
  refine ⟨t, ht.1, ht.2.1, rfl, ?_⟩
  intro μ hμ hbox hclow hcup P hP φ hφ hbound
  have he := random_coefficient_array_mass_comparison c hc z hz sets hsets h hh hcard block hblock
    c₀ C hc₀ hC ψ hψ hrange hzero hone A T hLip hTransition terms weight exponent coefficientIndex
    inputIndex htaildegree hWsum hwsum η hη Kinv Hderiv
    (jointBooleanInverseBudget_le h C κ) (jointBooleanDerivativeBudget_le h C)
    t ht.1 ht.2.2.1 ht.2.2.2.1 μ hμ hbox hclow hcup P hP φ hφ hbound
  calc
    _ ≤ 2 * (∑ d, η d) + 4 * (Fintype.card (Σ d, O d) : ℝ) * Real.sqrt (Q * (t * (1 + M))) := he
    _ ≤ ε / 2 + ε / 2 := add_le_add (by linarith) ht.2.2.2.2
    _ = ε := by ring

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff NNReal BigOperators

theorem exists_random_coefficient_mass_smaller_tolerance_with_scale
    {Ω D K Z α Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [Fintype D] [DecidableEq D] [Fintype Z] [DecidableEq Z] [Fintype α] [DecidableEq α]
    {B O L : D → Type*} [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
    [∀ d, Fintype (O d)] [∀ d, DecidableEq (O d)] [∀ d, Nonempty (O d)]
    (c : Ω → ∀ d, B d → ℝ) (hc : ∀ d b, Measurable (fun a => c a d b))
    (z : Ω → Z → ℝ) (hz : ∀ j, Measurable (fun a => z a j))
    (sets : ∀ d, O d → Finset α) (hsets : ∀ d, Function.Injective (sets d))
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (hcard : ∀ d o, (sets d o).card ≤ h d)
    (block : ∀ d, O d → B d) (hblock : ∀ d, Function.Injective (block d))
    (c₀ C : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (terms : ∀ d, Finset (L d)) (weight : ∀ d, L d → ℝ) (exponent : ∀ d, L d → K →₀ ℕ)
    (coefficientIndex : ∀ d, L d → Z)
    (inputIndex : K → Option α → Z ⊕ JointBlockParameter B h α)
    {degree : ℕ}
    (htaildegree : ∀ d n, n ∈ terms d → (exponent d n).sum (fun _ e => e) ≤ degree)
    {Wsum : ℝ} (hWsum : 0 ≤ Wsum)
    (hwsum : ∀ d, (∑ n ∈ terms d, |weight d n|) ≤ Wsum)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      t = booleanMassPerturbationScale (B := B) (O := O) (α := α) Z h c₀ C A T degree Wsum ε ∧
      ∀ s : ℝ, |s| ≤ t →
      ∀ μ : Measure Ω, IsProbabilityMeasure μ →
      (∀ᵐ a ∂μ, ∀ j, |z a j| ≤ 1) →
      (∀ᵐ a ∂μ, ∀ d o, c₀ d ≤ |c a d (block d o)|) →
      (∀ᵐ a ∂μ, ∀ d o, |c a d (block d o)| ≤ C d) →
      ∀ P : Ω × ((Σ d, O d) → ℝ) → Y, Measurable P →
      ∀ φ : Y → ℝ, Measurable φ → (∀ y, ‖φ y‖ ≤ 1) →
        |(∫ p, φ (P (p.1, jointBooleanSampler h (c p.1) sets p.2)) ∂μ.prod (jointBooleanSource h)) -
          ∫ p, φ (P (p.1, coefficientArraySampler h (c p.1) sets terms weight exponent
            coefficientIndex inputIndex s (z p.1) p.2)) ∂μ.prod (jointBooleanSource h)| ≤ ε := by
  obtain ⟨t, ht, ht1, hteq, _⟩ := exists_random_coefficient_mass_tolerance_with_scale
    (Y := Y) c hc z hz sets hsets h hh hcard block hblock c₀ C hc₀ hC ψ hψ hrange hzero hone
    A T hLip hTransition terms weight exponent coefficientIndex inputIndex htaildegree
    hWsum hwsum hε
  refine ⟨t, ht, ht1, hteq, ?_⟩
  intro s hs
  have hratio : |s / t| ≤ 1 := by
    rw [abs_div, abs_of_pos ht]
    exact (div_le_one ht).mpr hs
  have hw : ∀ d, (∑ n ∈ terms d, |(s / t) * weight d n|) ≤ Wsum :=
    fun d => coefficientTailWeightSum_scale_le (terms d) (weight d) hratio (hwsum d)
  obtain ⟨t', _, _, ht'eq, hcomp⟩ := exists_random_coefficient_mass_tolerance_with_scale
    (Y := Y) c hc z hz sets hsets h hh hcard block hblock c₀ C hc₀ hC ψ hψ hrange hzero hone
    A T hLip hTransition terms (fun d n => (s / t) * weight d n) exponent coefficientIndex inputIndex
    htaildegree hWsum hw hε
  have hsame : t' = t := ht'eq.trans hteq.symm
  subst t'
  rw [← hteq] at hcomp
  have hcancel : t * (s / t) = s := by field_simp
  intro μ hμ hbox hclow hcup P hP φ hφ hbound
  simpa only [coefficientArraySampler_scale_weight, hcancel] using
    hcomp μ hμ hbox hclow hcup P hP φ hφ hbound

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators ContDiff NNReal

theorem partitioned_profile_mass_comparison_below
    {Ω D G Z α : Type*} [MeasurableSpace Ω]
    [Fintype D] [Fintype G] [Fintype Z] [Fintype α] [DecidableEq α]
    {B : D → Type*} [∀ d, Fintype (B d)]
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (P : D → Prop) [DecidablePred P]
    (extra : G → Option α → Z)
    {O : {d // ¬P d} → Type*} [∀ d, Fintype (O d)] [∀ d, Nonempty (O d)]
    (sets : ∀ d, O d → Finset α) (hsets : ∀ d, Function.Injective (sets d))
    (hcard : ∀ d o, (sets d o).card ≤ h d.val)
    (block : ∀ d, O d → B d.val) (hblock : ∀ d, Function.Injective (block d))
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    {degree : ℕ} (hdegree : ∀ d, h d ≤ degree)
    (z : Ω → PartitionedProfileNoiseIndex G Z α B h P → ℝ)
    (hz : ∀ j, Measurable (fun a => z a j)) {ε : ℝ} (hε : 0 < ε) :
    let t := booleanMassPerturbationScale (B := fun d : {d // ¬P d} => B d.val) (O := O) (α := α)
      (PartitionedProfileNoiseIndex G Z α B h P) (fun d : {d // ¬P d} => h d.val)
      (fun d => unitProfilePrincipalSize (B := B) d.val)
      (fun d => 2 * unitProfilePrincipalSize (B := B) d.val) A T degree 1 ε
    0 < t ∧ t ≤ 1 ∧
      ∀ s : ℝ, |s| ≤ t →
      ∀ μ : Measure Ω, IsProbabilityMeasure μ → (∀ᵐ a ∂μ, ∀ j, |z a j| ≤ 1) →
      ∀ R : D → ℝ, ∀ f : Ω × ((Σ d, O d) → ℝ) → ℝ,
      Measurable f → (∀ p, ‖f p‖ ≤ 1) →
      |(∫ p, f (p.1, partitionedAllocatedProfileJet h P extra sets R 0 (z p.1) p.2)
          ∂μ.prod (jointBooleanSource (fun d : {d // ¬P d} => h d.val))) -
        ∫ p, f (p.1, partitionedAllocatedProfileJet h P extra sets R s (z p.1) p.2)
          ∂μ.prod (jointBooleanSource (fun d : {d // ¬P d} => h d.val))| ≤ ε := by
  classical
  let c := fun a => partitionedProfilePrincipal h P (unitProfilePrincipalSize (B := B)) (z a)
  have hc (d : {d // ¬P d}) (b : B d.val) : Measurable (fun a => c a d b) := by
    dsimp [c, partitionedProfilePrincipal]
    exact measurable_const.add (measurable_const.mul (hz _))
  obtain ⟨t, ht, ht1, hteq, hcomp⟩ := exists_random_coefficient_mass_smaller_tolerance_with_scale
    (Y := Ω × ((Σ d, O d) → ℝ)) c hc z hz sets hsets (fun d : {d // ¬P d} => h d.val)
    (fun d => hh d.val) hcard block hblock
    (fun d => unitProfilePrincipalSize (B := B) d.val)
    (fun d => 2 * unitProfilePrincipalSize (B := B) d.val)
    (fun d => unitProfilePrincipalSize_pos (B := B) d.val)
    (fun d => mul_nonneg (by norm_num) (unitProfilePrincipalSize_pos (B := B) d.val).le)
    ψ hψ hrange hzero hone A T hLip hTransition
    (partitionedProfileTerms (G := G) (B := B) h P)
    (fun d _ => unitProfileTailSize (G := G) (B := B) h d.val)
    (fun _ e => e.val) (fun d e => .inr ⟨d.val, e⟩) (partitionedProfileInput P extra)
    (fun d e _ => e.property.trans (hdegree d.val))
    (Wsum := 1) zero_le_one (partitionedProfileTail_unit_sum h P) hε
  dsimp only
  rw [← hteq]
  refine ⟨ht, ht1, ?_⟩
  intro s hs μ hμ hbox R f hf hfb
  have hclow : ∀ᵐ a ∂μ, ∀ d o, unitProfilePrincipalSize (B := B) d.val ≤ |c a d (block d o)| := by
    filter_upwards [hbox] with a ha
    intro d o
    exact (partitionedProfilePrincipal_unit_bounds h P (z a) ha d (block d o)).1
  have hcup : ∀ᵐ a ∂μ, ∀ d o, |c a d (block d o)| ≤ 2 * unitProfilePrincipalSize (B := B) d.val := by
    filter_upwards [hbox] with a ha
    intro d o
    exact (partitionedProfilePrincipal_unit_bounds h P (z a) ha d (block d o)).2
  let F : Ω × ((Σ d, O d) → ℝ) → Ω × ((Σ d, O d) → ℝ) := fun p =>
    (p.1, fun o => R o.1.val *
      (booleanConstantJet sets (partitionedProfileConstant h P (fun _ => 1 / 4) (z p.1)) o + p.2 o))
  have hF : Measurable F := by
    apply measurable_fst.prodMk
    apply Measurable.of_eval
    intro o
    have hzj := (hz (.inr ⟨o.1.val, constantCoefficientSlot _ _⟩)).comp
      (measurable_fst : Measurable (Prod.fst : Ω × ((Σ d, O d) → ℝ) → Ω))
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

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PartitionedRegularizationBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal

theorem dependentAxis_card_split {D : Type*} [Fintype D] (V : D → Type*)
    [∀ d, Fintype (V d)] (P : D → Prop) [DecidablePred P] :
    Fintype.card (Σ d : {d // P d}, V d.val) +
      Fintype.card (Σ d : {d // ¬P d}, V d.val) = Fintype.card (Σ d, V d) := by
  simp only [Fintype.card_sigma]
  exact Fintype.sum_subtype_add_sum_subtype P (fun d => Fintype.card (V d))

theorem dependentAxis_card_restrict_le {D : Type*} [Fintype D] (V : D → Type*)
    [∀ d, Fintype (V d)] (P : D → Prop) [DecidablePred P] :
    Fintype.card (Σ d : {d // P d}, V d.val) ≤ Fintype.card (Σ d, V d) := by
  have he := dependentAxis_card_split V P
  omega

theorem nonnegative_axis_sum_restrict_le {D : Type*} [Fintype D]
    (P : D → Prop) [DecidablePred P] (f : D → ℝ) (hf : ∀ d, 0 ≤ f d) :
    (∑ d : {d // P d}, f d.val) ≤ ∑ d, f d := by
  have he := Fintype.sum_subtype_add_sum_subtype P f
  have hn : 0 ≤ ∑ d : {d // ¬P d}, f d.val := Finset.sum_nonneg (fun d _ => hf d.val)
  linarith

theorem partitionedPolynomialParameter_card {D G Z α : Type*}
    [Fintype D] [Fintype G] [Fintype Z] [Fintype α]
    {B : D → Type*} [∀ d, Fintype (B d)] (h : D → ℕ)
    (P : D → Prop) [DecidablePred P] :
    Fintype.card (PolynomialParameter (PartitionedProfileNoiseIndex G Z α B h P)
      (PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d))) =
    Fintype.card (PolynomialParameter (Z ⊕ (Σ d, SamplerCoefficientSlot G B h d))
      (JointBlockParameter B h α)) := by
  have he := dependentAxis_card_split (fun d => BlockParameter (B d) (Fin (h d)) α) P
  change Fintype.card (PrincipalAxisParameter (B := B) (h := h) (α := α) P) +
    Fintype.card (PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d)) =
    Fintype.card (JointBlockParameter B h α) at he
  simp only [PolynomialParameter, Fintype.card_option, PartitionedProfileNoiseIndex, Fintype.card_sum]
  change (Fintype.card Z + Fintype.card (PrincipalAxisParameter (B := B) (h := h) (α := α) P) +
      Fintype.card (Σ d, SamplerCoefficientSlot G B h d) +
      Fintype.card (PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d))) + 1 =
    (Fintype.card Z + Fintype.card (Σ d, SamplerCoefficientSlot G B h d) +
      Fintype.card (JointBlockParameter B h α)) + 1
  omega

theorem partitionedMassToleranceC2_eq {D G Z α : Type*}
    [Fintype D] [Fintype G] [Fintype Z] [Fintype α]
    {B : D → Type*} [∀ d, Fintype (B d)] (h : D → ℕ)
    (P : D → Prop) [DecidablePred P] (degree : ℕ) (W : ℝ) :
    booleanMassToleranceC2 (B := fun d : {d // ¬P d} => B d.val) (α := α)
      (PartitionedProfileNoiseIndex G Z α B h P) (fun d => h d.val) degree W =
    booleanMassToleranceC2 (B := B) (α := α)
      (Z ⊕ (Σ d, SamplerCoefficientSlot G B h d)) h degree W := by
  unfold booleanMassToleranceC2
  rw [partitionedPolynomialParameter_card]

theorem jointBooleanWeightBudget_restrict_le {D α : Type*} [Fintype D] [Fintype α]
    {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
    (P : D → Prop) [DecidablePred P] (h : D → ℕ)
    (C : D → ℝ) (hC : ∀ d, 0 ≤ C d) (A T : ℝ≥0)
    (r : ∀ d, B d × Fin (h d) → ℝ) (hr : ∀ d i, 0 ≤ r d i)
    (κ : D → ℝ) (hκ : ∀ d, 0 ≤ κ d) :
    jointBooleanWeightBudget (B := fun d : {d // P d} => B d.val)
      (O := fun d : {d // P d} => O d.val) (α := α)
      (fun d => h d.val) (fun d => C d.val) A T (fun d => r d.val) (fun d => κ d.val) ≤
    jointBooleanWeightBudget (B := B) (O := O) (α := α) h C A T r κ := by
  unfold jointBooleanWeightBudget
  refine nonnegative_axis_sum_restrict_le P (fun d =>
    (∑ i, ((2 * 2 ^ Fintype.card α : ℕ) : ℝ) *
      ((Fintype.card α : ℝ) + 1) ^ 2 * T / r d i) +
    (Fintype.card (BlockParameter (B d) (Fin (h d)) α) : ℝ) * ((A : ℝ) / κ d *
      productMinorDeterminantDerivativeBound (Fintype.card (BlockParameter (B d) (Fin (h d)) α))
        (Fintype.card (O d)) (Fintype.card α) (h d) (C d) 1)) ?_
  intro d
  exact add_nonneg (Finset.sum_nonneg (fun i _ => div_nonneg (by positivity) (hr d i)))
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (div_nonneg A.coe_nonneg (hκ d))
      (productMinorDeterminantDerivativeBound_nonneg _ _ _ _ (hC d) zero_le_one)))

end Erdos3

end

section

namespace Erdos3

open scoped NNReal BigOperators

theorem nnreal_axis_sum_restrict_le {D : Type*} [Fintype D]
    (P : D → Prop) [DecidablePred P] (f : D → ℝ≥0) :
    (∑ d : {d // P d}, f d.val) ≤ ∑ d, f d := by
  calc
    _ ≤ (∑ d : {d // P d}, f d.val) + ∑ d : {d // ¬P d}, f d.val :=
      le_add_of_nonneg_right zero_le
    _ = _ := Fintype.sum_subtype_add_sum_subtype P f

theorem jointBooleanInverseBudget_restrict_le {D α : Type*} [Fintype D] [Fintype α]
    {O : D → Type*} [∀ d, Fintype (O d)]
    (P : D → Prop) [DecidablePred P] (h : D → ℕ) (C κ : D → ℝ) :
    jointBooleanInverseBudget (O := fun d : {d // P d} => O d.val) (α := α)
      (fun d => h d.val) (fun d => C d.val) (fun d => κ d.val) ≤
    jointBooleanInverseBudget (O := O) (α := α) h C κ := by
  unfold jointBooleanInverseBudget
  exact nnreal_axis_sum_restrict_le P (fun d => Real.toNNReal
    (productMinorInverseBound (Fintype.card (O d)) (Fintype.card α) (h d) (C d) 1 (κ d)))

theorem jointBooleanDerivativeBudget_restrict_le {D α : Type*} [Fintype D] [Fintype α]
    {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
    (P : D → Prop) [DecidablePred P] (h : D → ℕ) (C : D → ℝ) :
    jointBooleanDerivativeBudget (B := fun d : {d // P d} => B d.val)
      (O := fun d : {d // P d} => O d.val) (α := α) (fun d => h d.val) (fun d => C d.val) ≤
    jointBooleanDerivativeBudget (B := B) (O := O) (α := α) h C := by
  unfold jointBooleanDerivativeBudget
  exact nnreal_axis_sum_restrict_le P (fun d => Real.toNNReal
    (productMinorDerivativeBound (Fintype.card (BlockParameter (B d) (Fin (h d)) α))
      (Fintype.card (O d)) (Fintype.card α) (h d) (C d) 1))

theorem jointBooleanTranslationBudget_restrict_le {D α : Type*} [Fintype D] [Fintype α]
    {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
    (P : D → Prop) [DecidablePred P] (h : D → ℕ) (C : D → ℝ) (hC : ∀ d, 0 ≤ C d)
    (A T : ℝ≥0) (r : ∀ d, B d × Fin (h d) → ℝ) (hr : ∀ d i, 0 ≤ r d i)
    (κ : D → ℝ) (hκ : ∀ d, 0 ≤ κ d) :
    jointBooleanTranslationBudget (B := fun d : {d // P d} => B d.val)
      (O := fun d : {d // P d} => O d.val) (α := α)
      (fun d => h d.val) (fun d => C d.val) A T (fun d => r d.val) (fun d => κ d.val) ≤
    jointBooleanTranslationBudget (B := B) (O := O) (α := α) h C A T r κ := by
  have hK : (jointBooleanInverseBudget (O := fun d : {d // P d} => O d.val) (α := α)
      (fun d => h d.val) (fun d => C d.val) (fun d => κ d.val) : ℝ) ≤
      jointBooleanInverseBudget (O := O) (α := α) h C κ := by
    exact_mod_cast jointBooleanInverseBudget_restrict_le (O := O) (α := α) P h C κ
  have hH : (jointBooleanDerivativeBudget (B := fun d : {d // P d} => B d.val)
      (O := fun d : {d // P d} => O d.val) (α := α) (fun d => h d.val) (fun d => C d.val) : ℝ) ≤
      jointBooleanDerivativeBudget (B := B) (O := O) (α := α) h C := by
    exact_mod_cast jointBooleanDerivativeBudget_restrict_le (B := B) (O := O) (α := α) P h C
  have hS := jointBooleanWeightBudget_restrict_le (O := O) (α := α) P h C hC A T r hr κ hκ
  have hS0 := jointBooleanWeightBudget_nonneg (O := O) (α := α) h C hC A T r hr κ hκ
  have hSP0 := jointBooleanWeightBudget_nonneg
    (B := fun d : {d // P d} => B d.val) (O := fun d : {d // P d} => O d.val) (α := α)
    (fun d => h d.val) (fun d => C d.val) (fun d => hC d.val) A T
    (fun d => r d.val) (fun d i => hr d.val i) (fun d => κ d.val) (fun d => hκ d.val)
  have hI : (Fintype.card (JointBlockParameter (fun d : {d // P d} => B d.val)
      (fun d => h d.val) α) : ℝ) ≤ Fintype.card (JointBlockParameter B h α) := by
    exact_mod_cast dependentAxis_card_restrict_le (fun d => BlockParameter (B d) (Fin (h d)) α) P
  have hO : (Fintype.card (Σ d : {d // P d}, O d.val) : ℝ) ≤ Fintype.card (Σ d, O d) := by
    exact_mod_cast dependentAxis_card_restrict_le O P
  unfold jointBooleanTranslationBudget
  apply Real.toNNReal_mono
  gcongr

theorem jointBooleanRegularizationBudget_restrict_le {D α : Type*}
    [Fintype D] [Fintype α] [DecidableEq α]
    {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)] [∀ d, Nonempty (O d)]
    (P : D → Prop) [DecidablePred P] (h : D → ℕ) (hh : ∀ d, 0 < h d)
    (c₀ C : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d)
    (A T : ℝ≥0) (η : D → ℝ) (hη : ∀ d, 0 < η d) :
    jointBooleanRegularizationBudget (B := fun d : {d // P d} => B d.val)
      (O := fun d : {d // P d} => O d.val) (α := α)
      (fun d => h d.val) (fun d => c₀ d.val) (fun d => C d.val) A T (fun d => η d.val) ≤
    jointBooleanRegularizationBudget (B := B) (O := O) (α := α) h c₀ C A T η :=
  jointBooleanTranslationBudget_restrict_le P h C hC A T
    (fun d _ => scalarCubeProductBoundaryRadius (B d × Fin (h d)) α (η d / 2))
    (fun d _ => (scalarCubeProductBoundaryRadius_pos (B d × Fin (h d)) α (half_pos (hη d))).le)
    (fun d => canonicalCubeMinorThreshold Unit (O d) α (h d) (c₀ d) (η d))
    (fun d => (canonicalCubeMinorThreshold_pos Unit (O d) α (hh d) (hc₀ d) (hη d)).le)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.PartitionedIdealSupport
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

noncomputable def partitionedIdealRadius (α : Type*) [Fintype α] (degree : ℕ) : ℝ :=
  1 / 4 + 2 ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ degree

theorem partitionedIdealRadius_nonneg (α : Type*) [Fintype α] (degree : ℕ) :
    0 ≤ partitionedIdealRadius α degree := by
  unfold partitionedIdealRadius
  positivity

theorem partitionedIdealMap_norm_le {D G Z α : Type*}
    [Fintype D] [Fintype G] [Fintype Z] [Fintype α] [DecidableEq α]
    {B : D → Type*} [∀ d, Fintype (B d)] (h : D → ℕ)
    (P : D → Prop) [DecidablePred P]
    {O : {d // ¬P d} → Type*} [∀ d, Fintype (O d)] (sets : ∀ d, O d → Finset α)
    {degree : ℕ} (hdegree : ∀ d, h d ≤ degree)
    (y : PartitionedProfileNoiseIndex G Z α B h P → ℝ) (hy : ∀ j, |y j| ≤ 1)
    (x : PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ)
    (hx : ‖x‖ ≤ 1) :
    ‖partitionedIdealMap h P sets y x‖ ≤ partitionedIdealRadius α degree := by
  apply (pi_norm_le_iff_of_nonneg (partitionedIdealRadius_nonneg α degree)).mpr
  intro o
  have hs := partitionedProfilePrincipal_unit_sum h P y hy o.1
  have hp := jointBooleanSampler_coordinate_abs_le (fun d : {d // ¬P d} => h d.val)
    (partitionedProfilePrincipal h P (unitProfilePrincipalSize (B := B)) y) sets x hx o
  have hb : |jointBooleanSampler (fun d : {d // ¬P d} => h d.val)
      (partitionedProfilePrincipal h P (unitProfilePrincipalSize (B := B)) y) sets x o| ≤
      (2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ degree := by
    apply hp.trans
    have hpow : (2 : ℝ) ^ (sets o.1 o.2).card ≤ 2 ^ Fintype.card α :=
      pow_le_pow_right₀ (by norm_num) (Finset.card_le_univ (sets o.1 o.2))
    have hdp : ((Fintype.card α : ℝ) + 1) ^ h o.1.val ≤
        ((Fintype.card α : ℝ) + 1) ^ degree :=
      pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card α)]) (hdegree o.1.val)
    have hinner := mul_le_mul hs hdp (by positivity) (by norm_num : (0 : ℝ) ≤ 1)
    simpa only [one_mul] using mul_le_mul hpow hinner (by positivity) (by positivity)
  have hc : |booleanConstantJet sets (partitionedProfileConstant h P (fun _ => 1 / 4) y) o| ≤ 1 / 4 := by
    unfold booleanConstantJet
    split_ifs
    · dsimp only [partitionedProfileConstant]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      exact mul_le_of_le_one_right (by norm_num) (hy _)
    · norm_num
  rw [Real.norm_eq_abs]
  change |booleanConstantJet sets (partitionedProfileConstant h P (fun _ => 1 / 4) y) o +
    jointBooleanSampler (fun d : {d // ¬P d} => h d.val)
      (partitionedProfilePrincipal h P (unitProfilePrincipalSize (B := B)) y) sets x o| ≤ _
  exact (abs_add_le _ _).trans (add_le_add hc hb)

theorem partitionedRegularizedIdeal_zero_outside {D G Z α : Type*}
    [Fintype D] [Fintype G] [Fintype Z] [Fintype α] [DecidableEq α]
    {B : D → Type*} [∀ d, Fintype (B d)] (h : D → ℕ)
    (P : D → Prop) [DecidablePred P]
    {O : {d // ¬P d} → Type*} [∀ d, Fintype (O d)] (sets : ∀ d, O d → Finset α)
    {degree : ℕ} (hdegree : ∀ d, h d ≤ degree)
    (δ : ℝ≥0) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (y : PartitionedProfileNoiseIndex G Z α B h P → ℝ) (hy : ∀ j, |y j| ≤ 1)
    (v : (Σ d, O d) → ℝ) (hv : partitionedIdealRadius α degree + 1 < ‖v‖) :
    partitionedRegularizedIdeal h P sets δ y v = 0 := by
  have hs := regularizedImageDensity_support
    (jointBooleanSource (fun d : {d // ¬P d} => h d.val))
    (partitionedIdealMap h P sets y) δ hδ (partitionedIdealRadius_nonneg α degree)
  apply hs
  · filter_upwards [jointBooleanSource_ae_closedBall
      (α := α) (fun d : {d // ¬P d} => B d.val) (fun d => h d.val)] with x hx
    exact partitionedIdealMap_norm_le h P sets hdegree y hy x
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx)
  · have hd : (δ : ℝ) ≤ 1 := hδ1
    linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.PhysicalCubeMatrix
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators Matrix

def physicalCubeCoefficient {K α : Type*} (root : K → ℤ) (D : Matrix α K ℤ) :
    Matrix (Unit ⊕ α) (Option K) ℤ
  | .inl _, none => 1
  | .inl _, some k => root k
  | .inr _, none => 0
  | .inr i, some k => D i k

def physicalCubeOffset {X α : Type*} (base : X → ℤ) (x : X) : (Unit ⊕ α) → ℤ
  | .inl _ => base x
  | .inr _ => 0

def physicalCubeRootDifferences {K X α : Type*} [Fintype K]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (z : Option K × X → ℤ) : X → (Unit ⊕ α) → ℤ :=
  fun x i => physicalCubeOffset base x i + ∑ k, physicalCubeCoefficient root D i k * z (k, x)

theorem physicalCubeRootDifferences_root {K X α : Type*} [Fintype K]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (z : Option K × X → ℤ) (x : X) :
    physicalCubeRootDifferences root D base z x (.inl ()) =
      jointIntegerPhysicalSite root (base, z) x := by
  simp [physicalCubeRootDifferences, physicalCubeOffset, physicalCubeCoefficient,
    jointIntegerPhysicalSite, integerPhysicalSite]

theorem physicalCubeRootDifferences_direction {K X α : Type*} [Fintype K]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (z : Option K × X → ℤ) (x : X) (i : α) :
    physicalCubeRootDifferences root D base z x (.inr i) = ∑ k, D i k * z (some k, x) := by
  simp [physicalCubeRootDifferences, physicalCubeOffset, physicalCubeCoefficient]

theorem physicalCubeRootDifferences_vertex {K X α : Type*} [Fintype K]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (z : Option K × X → ℤ) (x : X) (t : Finset α) :
    physicalCubeRootDifferences root D base z x (.inl ()) +
        ∑ i ∈ t, physicalCubeRootDifferences root D base z x (.inr i) =
      jointIntegerPhysicalSite (integerAffineCube root D t) (base, z) x := by
  rw [physicalCubeRootDifferences_root]
  simp_rw [physicalCubeRootDifferences_direction]
  have hs : (∑ k, ∑ i ∈ t, D i k * z (some k, x)) =
      ∑ i ∈ t, ∑ k, D i k * z (some k, x) := Finset.sum_comm
  simp only [jointIntegerPhysicalSite, integerPhysicalSite, Pi.add_apply,
    integerAffineCube, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  rw [hs]
  ring

theorem physicalCubeRootDifferences_star {K X α : Type*} [Fintype K]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (z : Option K × X → ℤ) (x : X) (i : Unit ⊕ α) :
    spatialStar (physicalCubeRootDifferences root D base z x) i =
      jointIntegerPhysicalSite (integerAffineCube root D (spatialStarVertex i)) (base, z) x := by
  rw [spatialStar_vertex, physicalCubeRootDifferences_vertex]

def physicalCubeBlockMatrix {K X α : Type*} [DecidableEq X]
    (root : K → ℤ) (D : Matrix α K ℤ) : Matrix (X × (Unit ⊕ α)) (Option K × X) ℤ :=
  fun row col => if row.1 = col.2 then physicalCubeCoefficient root D row.2 col.1 else 0

theorem physicalCubeBlockMatrix_mulVec {K X α : Type*}
    [Fintype K] [Fintype X] [DecidableEq X]
    (root : K → ℤ) (D : Matrix α K ℤ) (z : Option K × X → ℤ) (x : X) (i : Unit ⊕ α) :
    (physicalCubeBlockMatrix root D *ᵥ z) (x, i) =
      ∑ k, physicalCubeCoefficient root D i k * z (k, x) := by
  simp [physicalCubeBlockMatrix, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ite_mul]

theorem physicalCubeRootDifferences_matrix {K X α : Type*}
    [Fintype K] [Fintype X] [DecidableEq X]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ) (z : Option K × X → ℤ) :
    (fun row : X × (Unit ⊕ α) => physicalCubeRootDifferences root D base z row.1 row.2) =
      (fun row => physicalCubeOffset base row.1 row.2) + physicalCubeBlockMatrix root D *ᵥ z := by
  funext row
  rw [Pi.add_apply, physicalCubeBlockMatrix_mulVec]
  rfl

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.PrincipalJoinedResidues
noncomputable section
namespace OAI

section

namespace Erdos3

variable {D α : Type*} {B : D → Type*} {h : D → ℕ}

def principalAxisResidueJoin (P : D → Prop) [DecidablePred P]
    {L : PrincipalTupleIndex B h → ℕ} (u : PrincipalAxisTuples (α := α) P L) (m : ℕ)
    (r : PrincipalTupleIndex (fun d : {d // ¬P d} => B d.val) (fun d => h d.val) → Option α → ZMod m) :
    PrincipalTupleIndex B h → Option α → ZMod m :=
  fun j i => if hp : P j.1 then ((u ⟨⟨j.1, hp⟩, j.2⟩ i : ℤ) : ZMod m)
    else r ⟨⟨j.1, hp⟩, j.2⟩ i

theorem principalResidueLabel_join (P : D → Prop) [DecidablePred P]
    {L : PrincipalTupleIndex B h → ℕ} (u : PrincipalAxisTuples (α := α) P L)
    (v : PrincipalAxisTuples (α := α) (fun d => ¬P d) L) (m : ℕ) :
    principalResidueLabel m (principalAxisJoin P u v) =
      principalAxisResidueJoin P u m (principalResidueLabel m v) := by
  funext j i
  by_cases hp : P j.1 <;>
    simp only [principalResidueLabel, principalAxisJoin, principalAxisResidueJoin, hp, ↓reduceDIte]

theorem principalSpatialColumns_join_residue {N : Type*} (P : D → Prop) [DecidablePred P]
    {L : PrincipalTupleIndex B h → ℕ} (u : PrincipalAxisTuples (α := α) P L)
    (v : PrincipalAxisTuples (α := α) (fun d => ¬P d) L) (m : ℕ)
    (c : N → ℤ) (index : N → PrincipalTupleIndex B h) :
    integerResidueMatrix (principalSpatialColumns c index (principalAxisJoin P u v)) m =
      principalSpatialResidueColumns m c index (principalAxisResidueJoin P u m (principalResidueLabel m v)) := by
  rw [principalSpatialColumns_residue, principalResidueLabel_join]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.JointFrozenSamplerLaw
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)]
variable {α : Type*} [Fintype α] [DecidableEq α]

local notation "vars" => LayerSamplerVariables G I n B
local notation "grid" => allocatedGridAxis (I := I) U basis (LayerSamplerScale.value S)
local notation "degree" => layerSamplerDegree I n
local notation "sides" => allocatedPrincipalSides B U basis S

noncomputable def allocatedFrozenTupleWeights :
    FiniteProbabilityWeights (PrincipalAxisTuples (B := B) (h := degree) (α := α) grid sides) :=
  principalTupleWeights (fun d : {d // grid d} => B d.val) (fun d => degree d.val)
    (principalAxisLength grid sides) (fun j => allocatedPrincipalSides_pos B U basis S ⟨j.1.val, j.2⟩)

noncomputable def allocatedLongTupleWeights :
    FiniteProbabilityWeights (PrincipalAxisTuples (B := B) (h := degree) (α := α) (fun d => ¬grid d) sides) :=
  principalTupleWeights (fun d : {d // ¬grid d} => B d.val) (fun d => degree d.val)
    (principalAxisLength (fun d => ¬grid d) sides)
    (fun j => allocatedPrincipalSides_pos B U basis S ⟨j.1.val, j.2⟩)

local notation "wholeWeight" => principalTupleWeights B degree sides (allocatedPrincipalSides_pos B U basis S)
local notation "frozenWeight" => allocatedFrozenTupleWeights (α := α) B U basis S
local notation "longWeight" => allocatedLongTupleWeights (α := α) B U basis S
local notation "source" => allocatedCoefficientSource B U basis hR hσ S
local notation "frozenSource" => allocatedFrozenCoefficientSource B U basis hR hσ S
local notation "longSource" => allocatedLongCoefficientSource B U basis hR hσ S
local notation "reconstruct" => MeasurableEquiv.symm (allocatedCoefficientSplit B U basis S)

variable (f : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n →
  PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U basis S) → ℂ)

set_option maxHeartbeats 610000 in
theorem allocatedJoint_source_partition :
    (∫ a, (wholeWeight).complexMean (f a) ∂source) =
      ∫ a, (frozenWeight).complexMean (fun u => (longWeight).complexMean
        (fun v => f (reconstruct a) (principalAxisJoin grid u v))) ∂(frozenSource).prod longSource := by
  calc
    _ = ∫ a, (wholeWeight).complexMean (f (reconstruct a)) ∂(frozenSource).prod longSource :=
      (allocatedCoefficientReconstruct_measurePreserving B U basis hR hσ S).integral_comp' (fun x => (wholeWeight).complexMean (f x)) |>.symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall (fun a =>
      principalTupleWeights_partition grid sides (allocatedPrincipalSides_pos B U basis S)
        (f (reconstruct a))))

set_option maxHeartbeats 610000 in
theorem allocatedJoint_source_residues (M : ℕ) [NeZero M] (hM : 0 < M)
    (hsize : (Fintype.card α+1)*M ≤ S.value) :
    (∫ a, (wholeWeight).complexMean (f a) ∂source) =
      ∫ a, (frozenWeight).complexMean (fun u =>
        ((longWeight).fiberLaw (principalResidueLabel M)).complexMean (fun r =>
          (principalResidueWeights (fun d : {d // ¬grid d} => B d.val) (fun d => degree d.val)
            (principalAxisLength (fun d => ¬grid d) sides)
            (fun j => allocatedPrincipalSides_pos B U basis S ⟨j.1.val, j.2⟩) M hM r
            (fun j => by rw [allocatedPrincipalSides_long_restricted B U basis S j]; exact hsize)).complexMean
              (fun v => f (reconstruct a) (principalAxisJoin grid u v)))) ∂(frozenSource).prod longSource := by
  calc
    _ = ∫ a, (wholeWeight).complexMean (f (reconstruct a)) ∂(frozenSource).prod longSource :=
      (allocatedCoefficientReconstruct_measurePreserving B U basis hR hσ S).integral_comp' (fun x => (wholeWeight).complexMean (f x)) |>.symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall (fun a =>
      allocatedPrincipal_partition_residues B U basis S M hM hsize (f (reconstruct a))))

theorem allocatedJoint_frozen_integral
    (hf : ∀ y, Measurable (fun a => f a y)) {C : ℝ} (hbound : ∀ a y, ‖f a y‖ ≤ C) :
    (∫ a, (wholeWeight).complexMean (f a) ∂source) =
      ∫ a₀, (frozenWeight).complexMean (fun u =>
        ∫ a₁, (longWeight).complexMean (fun v =>
          f (reconstruct (a₀, a₁)) (principalAxisJoin grid u v)) ∂longSource) ∂frozenSource := by
  let : IsProbabilityMeasure frozenSource := allocatedFrozenCoefficientSource_probability B U basis hR hσ S
  let : IsProbabilityMeasure longSource := allocatedLongCoefficientSource_probability B U basis hR hσ S
  have hpiece (y : PrincipalIntegerTuples B degree α sides) :
      Integrable (fun a => f (reconstruct a) y) ((frozenSource).prod longSource) :=
    (integrable_const C).mono' ((hf y).comp (reconstruct).measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun a => hbound (reconstruct a) y))
  have hi : Integrable (fun a => (frozenWeight).complexMean (fun u => (longWeight).complexMean
      (fun v => f (reconstruct a) (principalAxisJoin grid u v)))) ((frozenSource).prod longSource) :=
    (frozenWeight).complexMean_integrable _ _ (fun u => (longWeight).complexMean_integrable _ _
      (fun v => hpiece (principalAxisJoin grid u v)))
  rw [allocatedJoint_source_partition B U basis hR hσ S f, integral_prod _ hi]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro a₀
  apply (frozenWeight).integral_complexMean
  intro u
  apply (longWeight).complexMean_integrable
  intro v
  exact (integrable_const C).mono'
    ((hf (principalAxisJoin grid u v)).comp
      ((reconstruct).measurable.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun a₁ => hbound (reconstruct (a₀, a₁)) (principalAxisJoin grid u v)))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedPrincipalSourceScale
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j)
variable (S : LayerSamplerScale (G := G) B U basis R σ) (j : Fin m) (i : Fin (n j))
variable (hactive : S.value ^ (j.val + 1) < basisAxisScale (basis j) i)

local notation "csource" => allocatedPrincipalNormalizedSource B U basis hR S j i hactive
local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))

theorem allocatedPrincipalNormalizedSource_scale_bounds :
    2 * gamma * (basisAxisScale (basis j) i : ℝ) ≤
        ((csource).length : ℝ) * (S.value : ℝ) ^ (j.val + 1) ∧
      ((csource).length : ℝ) * (S.value : ℝ) ^ (j.val + 1) ≤
        4 * gamma * (basisAxisScale (basis j) i : ℝ) := by
  change 2 * gamma * (basisAxisScale (basis j) i : ℝ) ≤
      (principalIntervalLength (basisAxisScale (basis j) i) ((S.value : ℝ) ^ (j.val + 1)) gamma : ℝ) *
        (S.value : ℝ) ^ (j.val + 1) ∧ _
  exact principalIntervalLength_mul_scale_bounds
    (by exact_mod_cast basisAxisScale_pos (basis j) i)
    (pow_pos (by exact_mod_cast S.positive) _) (principalProfileSize_pos (hR j) _)
    (integerAxisPrincipal_width (Nat.zero_lt_succ _) S.positive
      (principalProfileSize_pos (hR j) _) (S.gap j i hactive))

theorem allocatedPrincipalNormalizedSource_grid_ratio {M : ℕ} {C : ℝ}
    (hC : 0 ≤ C) (hM : (M : ℝ) ≤ C * basisAxisScale (basis j) i) :
    (M : ℝ) / (((csource).length : ℝ) * (S.value : ℝ) ^ (j.val + 1)) ≤
      C / (2 * gamma) := by
  have hgamma : 0 < gamma := principalProfileSize_pos (hR j) _
  have hlength : 0 < ((csource).length : ℝ) := Nat.cast_pos.mpr (csource).length_pos
  have hscale : 0 < (S.value : ℝ) ^ (j.val + 1) :=
    pow_pos (by exact_mod_cast S.positive) _
  apply (div_le_iff₀ (mul_pos hlength hscale)).mpr
  calc
    (M : ℝ) ≤ C * basisAxisScale (basis j) i := hM
    _ = (C / (2 * gamma)) * (2 * gamma * basisAxisScale (basis j) i) := by field_simp
    _ ≤ (C / (2 * gamma)) * (((csource).length : ℝ) * (S.value : ℝ) ^ (j.val + 1)) :=
      mul_le_mul_of_nonneg_left
        (allocatedPrincipalNormalizedSource_scale_bounds B U basis hR S j i hactive).1
        (div_nonneg hC (by positivity))

end Erdos3.VectorPolynomial

end

end OAI
end

