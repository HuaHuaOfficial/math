import Conjectures.Erdos.ProgressionsPort.G0026
import Conjectures.Erdos.ProgressionsPort.G0027

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Polynomial.AdaptedBinomialFactorization
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Pointwise

variable {σ R : Type*} [CommRing R]

noncomputable def polynomialSupportBox (α : σ →₀ ℕ) : Submodule R (MvPolynomial σ R) where
  carrier := {p | ∀ β ∈ p.support, β ≤ α}
  zero_mem' := by simp
  add_mem' hp hq := by
    classical
    intro β hβ
    rcases Finset.mem_union.mp (MvPolynomial.support_add hβ) with h | h
    · exact hp β h
    · exact hq β h
  smul_mem' c p hp := by
    intro β hβ
    exact hp β (MvPolynomial.support_smul hβ)

theorem monomial_mem_polynomialSupportBox {α β : σ →₀ ℕ} (hβα : β ≤ α) (c : R) :
    MvPolynomial.monomial β c ∈ polynomialSupportBox α := by
  classical
  intro γ hγ
  have h : γ = β := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hγ)
  simpa only [h] using hβα

theorem polynomialSupportBox_mono {α β : σ →₀ ℕ} (hαβ : α ≤ β) :
    polynomialSupportBox (R := R) α ≤ polynomialSupportBox β :=
  fun _ hp γ hγ => (hp γ hγ).trans hαβ

theorem mul_mem_polynomialSupportBox {α β : σ →₀ ℕ} {p q : MvPolynomial σ R}
    (hp : p ∈ polynomialSupportBox α) (hq : q ∈ polynomialSupportBox β) :
    p * q ∈ polynomialSupportBox (α + β) := by
  classical
  intro γ hγ
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hγ)
  exact add_le_add (hp a ha) (hq b hb)

theorem prod_mem_polynomialSupportBox {κ : Type*} (u : Finset κ)
    (α : κ → σ →₀ ℕ) (p : κ → MvPolynomial σ R)
    (hp : ∀ i ∈ u, p i ∈ polynomialSupportBox (α i)) :
    (∏ i ∈ u, p i) ∈ polynomialSupportBox (∑ i ∈ u, α i) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    change MvPolynomial.monomial 0 (1 : R) ∈ polynomialSupportBox 0
    exact monomial_mem_polynomialSupportBox le_rfl 1
  | @insert i u hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_polynomialSupportBox (hp i (Finset.mem_insert_self ..))
      (ih (fun j hj => hp j (Finset.mem_insert_of_mem hj)))

theorem finsupp_weight_mono (w : σ → ℕ) {α β : σ →₀ ℕ} (h : α ≤ β) :
    Finsupp.weight w α ≤ Finsupp.weight w β := by
  obtain ⟨γ, rfl⟩ := exists_add_of_le h
  rw [map_add]
  exact Nat.le_add_right _ _

theorem weightedDegree_le_of_mem_polynomialSupportBox (w : σ → ℕ)
    {α : σ →₀ ℕ} {p : MvPolynomial σ R} (hp : p ∈ polynomialSupportBox α) :
    p.weightedTotalDegree w ≤ Finsupp.weight w α := by
  classical
  rw [MvPolynomial.weightedTotalDegree, Finset.sup_le_iff]
  exact fun β hβ => finsupp_weight_mono w (hp β hβ)

theorem polynomial_aeval_X_mem_supportBox (i : σ) (p : Polynomial R) {n : ℕ}
    (hp : p.natDegree ≤ n) :
    Polynomial.aeval (MvPolynomial.X i : MvPolynomial σ R) p ∈
      polynomialSupportBox (Finsupp.single i n) := by
  classical
  rw [Polynomial.aeval_eq_sum_range]
  apply Submodule.sum_mem
  intro k hk
  apply Submodule.smul_mem
  rw [MvPolynomial.X_pow_eq_monomial]
  apply monomial_mem_polynomialSupportBox
  have hkn : k ≤ n := (Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans hp
  intro j
  by_cases h : i = j
  · subst j
    simpa using hkn
  · simp [h]

end Erdos3

end

section

namespace Erdos3

variable {σ : Type*}

noncomputable def binomialVariable (i : σ) (n : ℕ) : MvPolynomial σ ℚ :=
  Polynomial.aeval (MvPolynomial.X i) (binomialPolynomial n)

@[simp] theorem binomialVariable_zero (i : σ) : binomialVariable i 0 = 1 := by
  simp [binomialVariable]

noncomputable def multivariateBinomial (α : σ →₀ ℕ) : MvPolynomial σ ℚ :=
  α.prod binomialVariable

@[simp] theorem multivariateBinomial_zero : multivariateBinomial (0 : σ →₀ ℕ) = 1 := by
  simp [multivariateBinomial]

@[simp] theorem multivariateBinomial_single (i : σ) (n : ℕ) :
    multivariateBinomial (Finsupp.single i n) = binomialVariable i n := by
  classical
  simp [multivariateBinomial]

theorem multivariateBinomial_add_of_disjoint {α β : σ →₀ ℕ}
    (h : Disjoint α.support β.support) :
    multivariateBinomial (α + β) = multivariateBinomial α * multivariateBinomial β :=
  Finsupp.prod_add_index_of_disjoint h _

theorem binomialVariable_mem_supportBox (i : σ) (n : ℕ) :
    binomialVariable i n ∈ polynomialSupportBox (Finsupp.single i n) :=
  polynomial_aeval_X_mem_supportBox i _ (le_of_eq (binomialPolynomial_natDegree n))

theorem multivariateBinomial_mem_supportBox (α : σ →₀ ℕ) :
    multivariateBinomial α ∈ polynomialSupportBox α := by
  have h := prod_mem_polynomialSupportBox α.support (fun i => Finsupp.single i (α i))
    (fun i => binomialVariable i (α i)) (fun i _ => binomialVariable_mem_supportBox i (α i))
  have heq : (∑ i ∈ α.support, Finsupp.single i (α i)) = α := Finsupp.sum_single α
  simpa only [heq, multivariateBinomial, Finsupp.prod] using h

theorem multivariateBinomial_weightedDegree (w : σ → ℕ) (α : σ →₀ ℕ) :
    (multivariateBinomial α).weightedTotalDegree w ≤ Finsupp.weight w α :=
  weightedDegree_le_of_mem_polynomialSupportBox w (multivariateBinomial_mem_supportBox α)

theorem binomialVariable_eval_nat (i : σ) (n : ℕ) (x : σ → ℕ) :
    MvPolynomial.aeval (fun j => (x j : ℚ)) (binomialVariable i n) = (Nat.choose (x i) n : ℚ) := by
  rw [binomialVariable, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  exact binomialPolynomial_eval_nat n (x i)

theorem multivariateBinomial_eval_nat (α : σ →₀ ℕ) (x : σ → ℕ) :
    MvPolynomial.aeval (fun j => (x j : ℚ)) (multivariateBinomial α) =
      α.prod (fun i n => (Nat.choose (x i) n : ℚ)) := by
  simp only [multivariateBinomial, Finsupp.prod, map_prod, binomialVariable_eval_nat]

end Erdos3

end

section

namespace Erdos3

open Polynomial

theorem binomialPolynomial_aeval_choose {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
    (n : ℕ) (x : K) : Polynomial.aeval x (binomialPolynomial n) = Ring.choose x n := by
  have hq : Polynomial.aeval x (descPochhammer ℚ n) = (descPochhammer K n).eval x := by
    rw [← descPochhammer_map (algebraMap ℚ K) n, eval_map]
    rfl
  have hz : (descPochhammer ℤ n).smeval x = (descPochhammer K n).eval x := by
    rw [← aeval_eq_smeval, ← descPochhammer_map (algebraMap ℤ K) n, eval_map]
    rfl
  simp only [binomialPolynomial, smul_eq_C_mul, map_mul, aeval_C, map_inv₀, map_natCast,
    hq, Ring.choose_eq_smul, hz, smul_eq_mul]

theorem binomialPolynomial_eval_int (n : ℕ) (x : ℤ) :
    (binomialPolynomial n).eval (x : ℚ) = (Ring.choose x n : ℤ) := by
  change Polynomial.aeval (x : ℚ) (binomialPolynomial n) = _
  rw [binomialPolynomial_aeval_choose n (x : ℚ)]
  exact (Ring.map_choose (Int.castRingHom ℚ) x n).symm

theorem multivariateBinomial_aeval_choose {σ K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
    (α : σ →₀ ℕ) (x : σ → K) :
    MvPolynomial.aeval x (multivariateBinomial α) = α.prod (fun i n => Ring.choose (x i) n) := by
  simp only [multivariateBinomial, Finsupp.prod, map_prod, binomialVariable,
    ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, binomialPolynomial_aeval_choose]

theorem multivariateBinomial_eval_int {σ : Type*} (α : σ →₀ ℕ) (x : σ → ℤ) :
    MvPolynomial.aeval (fun i => (x i : ℚ)) (multivariateBinomial α) =
      α.prod (fun i n => ((Ring.choose (x i) n : ℤ) : ℚ)) := by
  rw [multivariateBinomial_aeval_choose α (fun i => (x i : ℚ))]
  apply Finsupp.prod_congr
  intro i _
  exact (Ring.map_choose (Int.castRingHom ℚ) (x i) (α i)).symm

end Erdos3

end

section

namespace Erdos3

open scoped Pointwise

variable {σ : Type*}

noncomputable def binomialSpan (α : σ →₀ ℕ) : Submodule ℚ (MvPolynomial σ ℚ) :=
  Submodule.span ℚ (multivariateBinomial '' Set.Iic α)

theorem multivariateBinomial_mem_binomialSpan {α β : σ →₀ ℕ} (h : β ≤ α) :
    multivariateBinomial β ∈ binomialSpan α :=
  Submodule.subset_span ⟨β, h, rfl⟩

theorem binomialSpan_mono {α β : σ →₀ ℕ} (h : α ≤ β) : binomialSpan α ≤ binomialSpan β :=
  Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.mpr h))

theorem mul_mem_binomialSpan_of_disjoint {α β : σ →₀ ℕ}
    (h : Disjoint α.support β.support) {p q : MvPolynomial σ ℚ}
    (hp : p ∈ binomialSpan α) (hq : q ∈ binomialSpan β) : p * q ∈ binomialSpan (α + β) := by
  have hle : binomialSpan α * binomialSpan β ≤ binomialSpan (α + β) := by
    unfold binomialSpan
    rw [Submodule.span_mul_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    change a ≤ α at ha
    change b ≤ β at hb
    dsimp only
    rw [← multivariateBinomial_add_of_disjoint
      (h.mono (Finsupp.support_mono ha) (Finsupp.support_mono hb))]
    refine Submodule.subset_span ⟨a + b, ?_, rfl⟩
    change a + b ≤ α + β
    exact add_le_add ha hb
  exact hle (Submodule.mul_mem_mul hp hq)

theorem monomial_single_mem_binomialSpan (i : σ) (n : ℕ) :
    MvPolynomial.monomial (Finsupp.single i n) (1 : ℚ) ∈ binomialSpan (Finsupp.single i n) := by
  have h : (MvPolynomial.X i : MvPolynomial σ ℚ) ^ n =
      ∑ k ∈ Finset.range (n + 1), ((Nat.stirlingSecond n k * k.factorial : ℕ) : ℚ) •
        binomialVariable i k := by
    simpa only [map_pow, Polynomial.aeval_X, map_sum, map_smul, binomialVariable] using
      congrArg (Polynomial.aeval (MvPolynomial.X i : MvPolynomial σ ℚ))
        (X_pow_eq_sum_binomialPolynomial n)
  rw [← MvPolynomial.X_pow_eq_monomial, h]
  apply Submodule.sum_mem
  intro k hk
  apply Submodule.smul_mem
  rw [← multivariateBinomial_single]
  exact multivariateBinomial_mem_binomialSpan
    (Finsupp.single_le_single.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))

theorem monomial_mem_binomialSpan (α : σ →₀ ℕ) :
    MvPolynomial.monomial α (1 : ℚ) ∈ binomialSpan α := by
  classical
  induction α using Finsupp.induction with
  | zero =>
    simpa only [multivariateBinomial_zero, MvPolynomial.one_def] using
      multivariateBinomial_mem_binomialSpan (α := (0 : σ →₀ ℕ)) le_rfl
  | @single_add i n α hi hn ih =>
    have heq : MvPolynomial.monomial (Finsupp.single i n + α) (1 : ℚ) =
        MvPolynomial.monomial (Finsupp.single i n) 1 * MvPolynomial.monomial α 1 := by
      rw [MvPolynomial.monomial_mul_monomial, one_mul]
    rw [heq]
    apply mul_mem_binomialSpan_of_disjoint _ (monomial_single_mem_binomialSpan i n) ih
    simpa only [Finsupp.support_single i hn, Finset.disjoint_singleton_left] using hi

theorem binomialSpan_eq_supportBox (α : σ →₀ ℕ) :
    binomialSpan α = polynomialSupportBox α := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨β, hβ, rfl⟩
    exact polynomialSupportBox_mono hβ (multivariateBinomial_mem_supportBox β)
  · intro p hp
    rw [MvPolynomial.as_sum p]
    apply Submodule.sum_mem
    intro β hβ
    have h := (binomialSpan α).smul_mem (p.coeff β)
      (binomialSpan_mono (hp β hβ) (monomial_mem_binomialSpan β))
    simpa only [MvPolynomial.smul_monomial, smul_eq_mul, mul_one] using h

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial Module
open scoped Manifold ContDiff TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] {s : ℕ} (F : NilpotentLieFiltration L s)

noncomputable def polynomialOrbitRealEval (w : σ → ℕ) (x : σ → ℝ) :
    F.PolynomialOrbit w →* F.Group :=
  (NilpotentLieBCHGroup.map (eval₂Lie (R := ℚ) (L := L) x)).comp
    (F.polynomialSubgroup w).subtype

@[simp] theorem polynomialOrbitRealEval_coord (w : σ → ℕ)
    (p : F.PolynomialOrbit w) (x : σ → ℝ) :
    (F.polynomialOrbitRealEval w x p).coord = eval₂ x p.log := rfl

theorem polynomialOrbitRealEval_integer (w : σ → ℕ) (p : F.PolynomialOrbit w)
    (x : σ → ℤ) :
    F.polynomialOrbitRealEval w (fun i => (x i : ℝ)) p = F.polynomialOrbitEval w x p := by
  apply NilpotentLieBCHGroup.ext
  simpa only [polynomialOrbitRealEval_coord, polynomialOrbitEval_coord,
    map_intCast] using
    eval₂_algebraMap (S := ℝ) (fun i => (x i : ℚ)) p.log

theorem polynomialOrbitRealEval_coordinates [Fintype ι] (e : Basis ι ℝ L)
    (w : σ → ℕ) (p : F.PolynomialOrbit w) (x : σ → ℝ) :
    e.equivFun (F.polynomialOrbitRealEval w x p).coord =
      fun i => MvPolynomial.eval x (coordinate (e.coord i).toAddMonoidHom p.log) := by
  funext i
  exact coordinate_eval₂ (e.coord i) x p.log

section Smooth

variable [Fintype ι] [Fintype σ] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]

theorem contMDiff_polynomialOrbitRealEval (e : Basis ι ℝ L) (w : σ → ℕ)
    (p : F.PolynomialOrbit w) (n : ℕ∞ω) :
    letI := NilpotentLieBCHGroup.basisChartedSpace (hnil := F.lowerCentralSeries_eq_bot) e
    ContMDiff 𝓘(ℝ, σ → ℝ) 𝓘(ℝ, ι → ℝ) n (fun x => F.polynomialOrbitRealEval w x p) := by
  let := NilpotentLieBCHGroup.basisChartedSpace (hnil := F.lowerCentralSeries_eq_bot) e
  apply ContMDiff.of_comp_isOpenEmbedding
    (NilpotentLieBCHGroup.basisHomeomorph e).isOpenEmbedding
  have hp : ContDiff ℝ n (fun x : σ → ℝ => fun i =>
      MvPolynomial.eval x (coordinate (e.coord i).toAddMonoidHom p.log)) := by
    apply contDiff_pi.mpr
    intro i
    simpa only [MvPolynomial.aeval_eq_eval] using
      contDiff_mvPolynomial (coordinate (e.coord i).toAddMonoidHom p.log) n
  simpa only [Function.comp_def, NilpotentLieBCHGroup.basisHomeomorph_apply,
    polynomialOrbitRealEval_coordinates] using hp.contMDiff

end Smooth
end Erdos3.NilpotentLieFiltration

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial Module
open scoped TensorProduct

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem real_adapted_iff_quotient_coordinates {κ : ℕ → Type*}
    (e : ∀ i, Basis (κ i) ℝ ((ℝ ⊗[ℚ] L) ⧸ (F.realLayer (i + 1)).toSubmodule))
    (w : σ → ℕ) (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) :
    F.realification.Adapted w p ↔ ∀ i j,
      (coordinate ((e i).coord j).toAddMonoidHom
        (VectorPolynomial.map ((F.realLayer (i + 1)).toSubmodule.mkQ.restrictScalars ℚ) p)).weightedTotalDegree w ≤ i := by
  unfold Adapted
  apply forall_congr'
  intro i
  exact degreeLE_iff_basis_coordinates (e i) w i _

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

structure AdaptedMonomial (w : σ → ℕ) where
  exponent : σ →₀ ℕ
  coefficient : L
  coefficient_mem : coefficient ∈ F.layer (Finsupp.weight w exponent)

namespace AdaptedMonomial

variable {F} {w : σ → ℕ}

noncomputable def logarithm (u : F.AdaptedMonomial w) : F.adaptedLieSubalgebra w :=
  ⟨monomial u.exponent u.coefficient,
    F.monomial_mem_adaptedSubmodule w u.exponent u.coefficient_mem⟩

@[simp] theorem coe_logarithm (u : F.AdaptedMonomial w) :
    (u.logarithm : VectorPolynomial σ ℚ L) = monomial u.exponent u.coefficient := rfl

end AdaptedMonomial

noncomputable def adaptedBCHToOrbit (w : σ → ℕ) :
    (F.adaptedPolynomialFiltration w).Group →* F.PolynomialOrbit w :=
  (NilpotentLieBCHGroup.map (hnil := (F.adaptedPolynomialFiltration w).lowerCentralSeries_eq_bot)
    (hM := VectorPolynomial.lowerCentralSeries_eq_bot F.lowerCentralSeries_eq_bot)
    (F.adaptedLieSubalgebra w).incl).codRestrict _ (fun g => g.coord.property)

namespace AdaptedMonomial

variable {F} {w : σ → ℕ}

noncomputable def orbit (u : F.AdaptedMonomial w) : F.PolynomialOrbit w :=
  F.adaptedBCHToOrbit w ⟨u.logarithm⟩

@[simp] theorem orbit_log (u : F.AdaptedMonomial w) :
    u.orbit.log = monomial u.exponent u.coefficient := rfl

theorem eval_coord (u : F.AdaptedMonomial w) (x : σ → ℤ) :
    (F.polynomialOrbitEval w x u.orbit).coord =
      (u.exponent.prod fun i n => (x i : ℚ) ^ n) • u.coefficient := by
  rw [polynomialOrbitEval_coord, orbit_log, eval_monomial]

end AdaptedMonomial

theorem exists_layerwise_monomial_sum (w : σ → ℕ) (i : ℕ)
    (p : F.adaptedLieSubalgebra w) (hp : p ∈ (F.adaptedPolynomialFiltration w).layer i) :
    ∃ xs : List (F.adaptedLieSubalgebra w),
      (∀ q ∈ xs, q ∈ Set.range (AdaptedMonomial.logarithm (F := F) (w := w)) ∧
        q ∈ (F.adaptedPolynomialFiltration w).layer i) ∧ xs.sum = p := by
  classical
  let m (α : σ →₀ ℕ) : F.AdaptedMonomial w :=
    ⟨α, coefficients (p : VectorPolynomial σ ℚ L) α, p.property α⟩
  let xs := (coefficients (p : VectorPolynomial σ ℚ L)).support.toList.map
    (fun α => (m α).logarithm)
  refine ⟨xs, ?_, ?_⟩
  · intro q hq
    obtain ⟨α, _, rfl⟩ := List.mem_map.mp hq
    refine ⟨⟨m α, rfl⟩, ?_⟩
    change monomial α (coefficients (p : VectorPolynomial σ ℚ L) α) ∈ F.polynomialLayer i
    exact F.monomial_mem_polynomialLayer i α (hp α)
  · apply Subtype.val_injective
    change (F.adaptedLieSubalgebra w).incl xs.sum = (p : VectorPolynomial σ ℚ L)
    rw [map_list_sum]
    simp only [xs, List.map_map, Function.comp_def]
    change ((coefficients (p : VectorPolynomial σ ℚ L)).support.toList.map
      (fun α => monomial (R := ℚ) α (coefficients (p : VectorPolynomial σ ℚ L) α))).sum = _
    rw [Finset.sum_map_toList]
    exact sum_monomial_coefficients _

theorem exists_monomial_factorization (w : σ → ℕ) (p : F.PolynomialOrbit w) :
    ∃ xs : List (F.AdaptedMonomial w), (xs.map AdaptedMonomial.orbit).prod = p := by
  let a : F.adaptedLieSubalgebra w := ⟨p.log, p.property⟩
  obtain ⟨xs, hxs⟩ := (F.adaptedPolynomialFiltration w).exists_product_of_layerwise_range
    AdaptedMonomial.logarithm (fun i _ q hq => F.exists_layerwise_monomial_sum w i q hq) a
  refine ⟨xs, ?_⟩
  have h := congrArg (F.adaptedBCHToOrbit w) hxs
  rw [map_list_prod] at h
  have ha : F.adaptedBCHToOrbit w ⟨a⟩ = p := by
    apply Subtype.val_injective
    apply NilpotentLieBCHGroup.ext
    rfl
  rw [ha] at h
  change (xs.map (fun u => F.adaptedBCHToOrbit w ⟨u.logarithm⟩)).prod = p
  simpa only [List.map_map, Function.comp_def] using h

theorem exists_monomial_factorization_eval (w : σ → ℕ) (p : F.PolynomialOrbit w) :
    ∃ xs : List (F.AdaptedMonomial w), ∀ x : σ → ℤ,
      (xs.map (fun u => F.polynomialOrbitEval w x u.orbit)).prod = F.polynomialOrbitEval w x p := by
  obtain ⟨xs, hxs⟩ := F.exists_monomial_factorization w p
  refine ⟨xs, fun x => ?_⟩
  have h := congrArg (F.polynomialOrbitEval w x) hxs
  simpa only [map_list_prod, List.map_map, Function.comp_def] using h

section Real

variable [LieAlgebra ℝ L] [IsScalarTower ℚ ℝ L]

theorem AdaptedMonomial.evalReal_coord {F : NilpotentLieFiltration L s} {w : σ → ℕ}
    (u : F.AdaptedMonomial w) (x : σ → ℝ) :
    (F.polynomialOrbitRealEval w x u.orbit).coord =
      (u.exponent.prod fun i n => x i ^ n) • u.coefficient := by
  rw [polynomialOrbitRealEval_coord, AdaptedMonomial.orbit_log, eval₂_monomial]

theorem exists_monomial_factorization_evalReal (w : σ → ℕ) (p : F.PolynomialOrbit w) :
    ∃ xs : List (F.AdaptedMonomial w), ∀ x : σ → ℝ,
      (xs.map (fun u => F.polynomialOrbitRealEval w x u.orbit)).prod =
        F.polynomialOrbitRealEval w x p := by
  obtain ⟨xs, hxs⟩ := F.exists_monomial_factorization w p
  refine ⟨xs, fun x => ?_⟩
  have h := congrArg (F.polynomialOrbitRealEval w x) hxs
  simpa only [map_list_prod, List.map_map, Function.comp_def] using h

end Real

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial
open scoped TensorProduct

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F G : NilpotentLieFiltration L s) (hGF : G = F) (w : σ → ℕ)

noncomputable def realPolynomialOrbitChangeFiltration
    (orbit : F.realification.PolynomialOrbit w) : G.realification.PolynomialOrbit w :=
  polynomialOrbitOfLog orbit.log (by rw [hGF]; exact orbit.adapted)

@[simp] theorem realPolynomialOrbitChangeFiltration_log
    (orbit : F.realification.PolynomialOrbit w) :
    (F.realPolynomialOrbitChangeFiltration G hGF w orbit).log = orbit.log := rfl

theorem realPolynomialOrbitChangeFiltration_realEval
    (orbit : F.realification.PolynomialOrbit w) (t : σ → ℝ) :
    G.realification.polynomialOrbitRealEval w t
      (F.realPolynomialOrbitChangeFiltration G hGF w orbit) =
        F.realification.polynomialOrbitRealEval w t orbit := by
  apply NilpotentLieBCHGroup.ext
  rfl

theorem realPolynomialOrbitChangeFiltration_eval
    (orbit : F.realification.PolynomialOrbit w) (t : σ → ℤ) :
    G.realification.polynomialOrbitEval w t
      (F.realPolynomialOrbitChangeFiltration G hGF w orbit) =
        F.realification.polynomialOrbitEval w t orbit := by
  apply NilpotentLieBCHGroup.ext
  rfl

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial
open scoped TensorProduct

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem tensor_adapted_of_supportBox (w : σ → ℕ) {α : σ →₀ ℕ}
    {q : MvPolynomial σ ℚ} (hq : q ∈ polynomialSupportBox α) {a : L}
    (ha : a ∈ F.layer (Finsupp.weight w α)) : F.Adapted w (q ⊗ₜ[ℚ] a) := by
  apply (F.adapted_iff_coefficients w _).mpr
  intro β
  rw [coefficients_tmul]
  by_cases hc : q.coeff β = 0
  · simp [hc]
  · apply Submodule.smul_mem
    exact F.antitone (finsupp_weight_mono w (hq β (MvPolynomial.mem_support_iff.mpr hc))) ha

theorem tensor_mem_polynomialLayer (i : ℕ) (q : MvPolynomial σ ℚ) {a : L}
    (ha : a ∈ F.layer i) : q ⊗ₜ[ℚ] a ∈ F.polynomialLayer i := by
  intro β
  rw [coefficients_tmul]
  exact (F.layer i).smul_mem _ ha

structure AdaptedBinomial (w : σ → ℕ) where
  exponent : σ →₀ ℕ
  coefficient : L
  coefficient_mem : coefficient ∈ F.layer (Finsupp.weight w exponent)

namespace AdaptedBinomial

variable {F} {w : σ → ℕ}

noncomputable def logarithm (u : F.AdaptedBinomial w) : F.adaptedLieSubalgebra w :=
  ⟨multivariateBinomial u.exponent ⊗ₜ[ℚ] u.coefficient,
    (F.mem_adaptedSubmodule w _).mpr
      (F.tensor_adapted_of_supportBox w (multivariateBinomial_mem_supportBox u.exponent)
        u.coefficient_mem)⟩

@[simp] theorem coe_logarithm (u : F.AdaptedBinomial w) :
    (u.logarithm : VectorPolynomial σ ℚ L) =
      multivariateBinomial u.exponent ⊗ₜ[ℚ] u.coefficient := rfl

def scale (c : ℚ) (u : F.AdaptedBinomial w) : F.AdaptedBinomial w where
  exponent := u.exponent
  coefficient := c • u.coefficient
  coefficient_mem := (F.layer _).smul_mem c u.coefficient_mem

theorem logarithm_scale (c : ℚ) (u : F.AdaptedBinomial w) :
    (u.scale c).logarithm = c • u.logarithm := by
  apply Subtype.val_injective
  change multivariateBinomial u.exponent ⊗ₜ[ℚ] (c • u.coefficient) =
    c • (multivariateBinomial u.exponent ⊗ₜ[ℚ] u.coefficient)
  simp only [TensorProduct.tmul_smul]

theorem logarithm_mem_layer (u : F.AdaptedBinomial w) {i : ℕ}
    (hi : u.coefficient ∈ F.layer i) :
    u.logarithm ∈ (F.adaptedPolynomialFiltration w).layer i :=
  F.tensor_mem_polynomialLayer i _ hi

noncomputable def orbit (u : F.AdaptedBinomial w) : F.PolynomialOrbit w :=
  F.adaptedBCHToOrbit w ⟨u.logarithm⟩

@[simp] theorem orbit_log (u : F.AdaptedBinomial w) :
    u.orbit.log = multivariateBinomial u.exponent ⊗ₜ[ℚ] u.coefficient := rfl

end AdaptedBinomial
end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial
open scoped TensorProduct

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

def binomialLayerGenerators (w : σ → ℕ) (i : ℕ) : Set (VectorPolynomial σ ℚ L) :=
  {q | ∃ u : F.AdaptedBinomial w, u.coefficient ∈ F.layer i ∧ (u.logarithm : VectorPolynomial σ ℚ L) = q}

theorem smul_mem_binomialLayerGenerators (w : σ → ℕ) (i : ℕ) (c : ℚ)
    {p : VectorPolynomial σ ℚ L} (hp : p ∈ F.binomialLayerGenerators w i) :
    c • p ∈ F.binomialLayerGenerators w i := by
  obtain ⟨u, hu, rfl⟩ := hp
  refine ⟨u.scale c, (F.layer i).smul_mem c hu, ?_⟩
  exact congrArg (fun q : F.adaptedLieSubalgebra w => (q : VectorPolynomial σ ℚ L))
    (u.logarithm_scale c)

theorem monomial_mem_binomialLayerSpan (w : σ → ℕ) (i : ℕ) (α : σ →₀ ℕ) {a : L}
    (ha : a ∈ F.layer (Finsupp.weight w α)) (hai : a ∈ F.layer i) :
    monomial (R := ℚ) α a ∈ Submodule.span ℚ (F.binomialLayerGenerators w i) := by
  let φ : MvPolynomial σ ℚ →ₗ[ℚ] VectorPolynomial σ ℚ L :=
    (TensorProduct.mk ℚ (MvPolynomial σ ℚ) L).flip a
  have hle : binomialSpan α ≤ (Submodule.span ℚ (F.binomialLayerGenerators w i)).comap φ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨β, hβ, rfl⟩
    change φ (multivariateBinomial β) ∈ Submodule.span ℚ (F.binomialLayerGenerators w i)
    apply Submodule.subset_span
    exact ⟨⟨β, a, F.antitone (finsupp_weight_mono w hβ) ha⟩, hai, rfl⟩
  exact hle (monomial_mem_binomialSpan α)

theorem adapted_mem_binomialLayerSpan (w : σ → ℕ) (i : ℕ)
    (p : F.adaptedLieSubalgebra w) (hp : p ∈ (F.adaptedPolynomialFiltration w).layer i) :
    (p : VectorPolynomial σ ℚ L) ∈ Submodule.span ℚ (F.binomialLayerGenerators w i) := by
  rw [← sum_monomial_coefficients (p : VectorPolynomial σ ℚ L)]
  simp only [Finsupp.sum]
  apply Submodule.sum_mem
  intro α _
  exact F.monomial_mem_binomialLayerSpan w i α (p.property α) (hp α)

theorem exists_layerwise_binomial_sum (w : σ → ℕ) (i : ℕ)
    (p : F.adaptedLieSubalgebra w) (hp : p ∈ (F.adaptedPolynomialFiltration w).layer i) :
    ∃ xs : List (F.adaptedLieSubalgebra w),
      (∀ q ∈ xs, q ∈ Set.range (AdaptedBinomial.logarithm (F := F) (w := w)) ∧
        q ∈ (F.adaptedPolynomialFiltration w).layer i) ∧ xs.sum = p := by
  classical
  obtain ⟨ys, hys, hy⟩ := exists_list_sum_of_mem_span (F.binomialLayerGenerators w i)
    (fun c _ h => F.smul_mem_binomialLayerGenerators w i c h)
    (F.adapted_mem_binomialLayerSpan w i p hp)
  have hgen (y : {q : VectorPolynomial σ ℚ L // q ∈ ys}) :
      ∃ u : F.AdaptedBinomial w, u.coefficient ∈ F.layer i ∧
        (u.logarithm : VectorPolynomial σ ℚ L) = y.val := hys y.val y.property
  choose u hu using hgen
  let xs := ys.attach.map (fun y => (u y).logarithm)
  refine ⟨xs, ?_, ?_⟩
  · intro q hq
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hq
    exact ⟨⟨u y, rfl⟩, (u y).logarithm_mem_layer (hu y).1⟩
  · apply Subtype.val_injective
    change (F.adaptedLieSubalgebra w).incl xs.sum = (p : VectorPolynomial σ ℚ L)
    rw [map_list_sum]
    simp only [xs, List.map_map, Function.comp_def]
    have hfun : (fun y : {q : VectorPolynomial σ ℚ L // q ∈ ys} =>
        (F.adaptedLieSubalgebra w).incl (u y).logarithm) = Subtype.val :=
      funext (fun y => (hu y).2)
    rw [hfun, List.attach_map_subtype_val, hy]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial
open scoped TensorProduct

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem exists_binomial_factorization (w : σ → ℕ) (p : F.PolynomialOrbit w) :
    ∃ xs : List (F.AdaptedBinomial w), (xs.map AdaptedBinomial.orbit).prod = p := by
  let a : F.adaptedLieSubalgebra w := ⟨p.log, p.property⟩
  obtain ⟨xs, hxs⟩ := (F.adaptedPolynomialFiltration w).exists_product_of_layerwise_range
    AdaptedBinomial.logarithm (fun i _ q hq => F.exists_layerwise_binomial_sum w i q hq) a
  refine ⟨xs, ?_⟩
  have h := congrArg (F.adaptedBCHToOrbit w) hxs
  rw [map_list_prod] at h
  have ha : F.adaptedBCHToOrbit w ⟨a⟩ = p := by
    apply Subtype.val_injective
    apply NilpotentLieBCHGroup.ext
    rfl
  rw [ha] at h
  change (xs.map (fun u => F.adaptedBCHToOrbit w ⟨u.logarithm⟩)).prod = p
  simpa only [List.map_map, Function.comp_def] using h

theorem adapted_iff_binomial_factorization (w : σ → ℕ) (p : VectorPolynomial σ ℚ L) :
    F.Adapted w p ↔ ∃ xs : List (F.AdaptedBinomial w),
      ((xs.map AdaptedBinomial.orbit).prod).log = p := by
  constructor
  · intro hp
    obtain ⟨xs, hxs⟩ := F.exists_binomial_factorization w (polynomialOrbitOfLog p hp)
    exact ⟨xs, congrArg PolynomialOrbit.log hxs⟩
  · rintro ⟨xs, hxs⟩
    rw [← hxs]
    exact ((xs.map AdaptedBinomial.orbit).prod).adapted

theorem AdaptedBinomial.eval_coord {F : NilpotentLieFiltration L s} {w : σ → ℕ}
    (u : F.AdaptedBinomial w) (x : σ → ℤ) :
    (F.polynomialOrbitEval w x u.orbit).coord =
      MvPolynomial.aeval (fun i => (x i : ℚ)) (multivariateBinomial u.exponent) • u.coefficient := by
  rw [polynomialOrbitEval_coord, AdaptedBinomial.orbit_log, eval_tmul]

theorem AdaptedBinomial.eval_eq_choose {F : NilpotentLieFiltration L s} {w : σ → ℕ}
    (u : F.AdaptedBinomial w) (x : σ → ℤ) :
    F.polynomialOrbitEval w x u.orbit =
      (⟨(u.exponent.prod fun i n => ((Ring.choose (x i) n : ℤ) : ℚ)) • u.coefficient⟩ : F.Group) := by
  apply NilpotentLieBCHGroup.ext
  rw [u.eval_coord, multivariateBinomial_eval_int]

theorem exists_binomial_factorization_eval (w : σ → ℕ) (p : F.PolynomialOrbit w) :
    ∃ xs : List (F.AdaptedBinomial w), ∀ x : σ → ℤ,
      (xs.map (fun u => F.polynomialOrbitEval w x u.orbit)).prod = F.polynomialOrbitEval w x p := by
  obtain ⟨xs, hxs⟩ := F.exists_binomial_factorization w p
  refine ⟨xs, fun x => ?_⟩
  have h := congrArg (F.polynomialOrbitEval w x) hxs
  simpa only [map_list_prod, List.map_map, Function.comp_def] using h

theorem exists_integer_binomial_factorization (w : σ → ℕ) (p : F.PolynomialOrbit w) :
    ∃ xs : List (F.AdaptedBinomial w), ∀ x : σ → ℤ,
      (xs.map (fun u => (⟨(u.exponent.prod fun i n => ((Ring.choose (x i) n : ℤ) : ℚ)) •
        u.coefficient⟩ : F.Group))).prod = F.polynomialOrbitEval w x p := by
  simpa only [AdaptedBinomial.eval_eq_choose] using F.exists_binomial_factorization_eval w p

section Real

variable [LieAlgebra ℝ L] [IsScalarTower ℚ ℝ L]

theorem AdaptedBinomial.evalReal_coord {F : NilpotentLieFiltration L s} {w : σ → ℕ}
    (u : F.AdaptedBinomial w) (x : σ → ℝ) :
    (F.polynomialOrbitRealEval w x u.orbit).coord =
      MvPolynomial.aeval x (multivariateBinomial u.exponent) • u.coefficient := by
  rw [polynomialOrbitRealEval_coord, AdaptedBinomial.orbit_log, eval₂_tmul]

theorem AdaptedBinomial.evalReal_eq_choose {F : NilpotentLieFiltration L s} {w : σ → ℕ}
    (u : F.AdaptedBinomial w) (x : σ → ℝ) :
    F.polynomialOrbitRealEval w x u.orbit =
      (⟨(u.exponent.prod fun i n => Ring.choose (x i) n) • u.coefficient⟩ : F.Group) := by
  apply NilpotentLieBCHGroup.ext
  rw [u.evalReal_coord, multivariateBinomial_aeval_choose u.exponent x]

theorem exists_binomial_factorization_evalReal (w : σ → ℕ) (p : F.PolynomialOrbit w) :
    ∃ xs : List (F.AdaptedBinomial w), ∀ x : σ → ℝ,
      (xs.map (fun u => F.polynomialOrbitRealEval w x u.orbit)).prod =
        F.polynomialOrbitRealEval w x p := by
  obtain ⟨xs, hxs⟩ := F.exists_binomial_factorization w p
  refine ⟨xs, fun x => ?_⟩
  have h := congrArg (F.polynomialOrbitRealEval w x) hxs
  simpa only [map_list_prod, List.map_map, Function.comp_def] using h

theorem exists_real_binomial_factorization (w : σ → ℕ) (p : F.PolynomialOrbit w) :
    ∃ xs : List (F.AdaptedBinomial w), ∀ x : σ → ℝ,
      (xs.map (fun u => (⟨(u.exponent.prod fun i n => Ring.choose (x i) n) •
        u.coefficient⟩ : F.Group))).prod = F.polynomialOrbitRealEval w x p := by
  simpa only [AdaptedBinomial.evalReal_eq_choose] using F.exists_binomial_factorization_evalReal w p

end Real
end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SquarefreePermutationFiltration
noncomputable section
namespace OAI

section

namespace Erdos3

variable {ι κ L : Type*} [Fintype ι] [Fintype κ] [LieRing L] [LieAlgebra ℚ L]

theorem squarefreePermute_monomial_lie (e : ι ≃ κ) (a b : SquarefreeIndex ι) (v w : L) :
    squarefreePermute e ⁅squarefreeMonomial a v, squarefreeMonomial b w⁆ =
      ⁅squarefreePermute e (squarefreeMonomial a v),
        squarefreePermute e (squarefreeMonomial b w)⁆ := by
  by_cases hab : Disjoint a.val.support b.val.support
  · rw [squarefreeMonomial_lie_disjoint a b hab]
    simp only [squarefreePermute_monomial]
    rw [squarefreeMonomial_lie_disjoint _ _ ((SquarefreeIndex.permute_disjoint e a b).mpr hab),
      SquarefreeIndex.permute_disjointAdd]
  · rw [squarefreeMonomial_lie_overlap a b hab, map_zero]
    simp only [squarefreePermute_monomial]
    rw [squarefreeMonomial_lie_overlap _ _
      (fun h => hab ((SquarefreeIndex.permute_disjoint e a b).mp h))]

theorem squarefreePermute_lie (e : ι ≃ κ) (x y : SquarefreePolynomial ι L) :
    squarefreePermute e ⁅x, y⁆ = ⁅squarefreePermute e x, squarefreePermute e y⁆ := by
  classical
  conv_lhs =>
    rw [← sum_squarefreeMonomial x, ← sum_squarefreeMonomial y, sum_lie_sum]
    simp only [map_sum]
  conv_rhs =>
    rw [← sum_squarefreeMonomial x, ← sum_squarefreeMonomial y]
    simp only [map_sum]
    rw [sum_lie_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  exact squarefreePermute_monomial_lie e a b _ _

noncomputable def squarefreePermuteLie (e : ι ≃ κ) :
    SquarefreePolynomial ι L ≃ₗ⁅ℚ⁆ SquarefreePolynomial κ L :=
  { squarefreePermute e with map_lie' := squarefreePermute_lie e _ _ }

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s t : ℕ}

theorem layer_eq_bot_above_step (F : NilpotentLieFiltration L s) {i : ℕ}
    (hi : s < i) : F.layer i = ⊥ := by
  apply bot_unique
  rw [← F.terminal]
  exact F.antitone (by omega)

def raiseStep (F : NilpotentLieFiltration L s) (hst : s ≤ t) : NilpotentLieFiltration L t where
  layer := F.layer
  antitone := F.antitone
  one_eq_top := F.one_eq_top
  lie_mem := F.lie_mem
  terminal := F.layer_eq_bot_above_step (by omega)

theorem raiseStep_layer (F : NilpotentLieFiltration L s) (hst : s ≤ t) (i : ℕ) :
    (F.raiseStep hst).layer i = F.layer i := rfl

theorem raiseStep_realification_layer (F : NilpotentLieFiltration L s) (hst : s ≤ t) (i : ℕ) :
    (F.raiseStep hst).realification.layer i = F.realification.layer i := rfl

noncomputable def raiseStepOrbit (F : NilpotentLieFiltration L s) (hst : s ≤ t)
    {σ : Type*} {w : σ → ℕ} (g : F.PolynomialOrbit w) : (F.raiseStep hst).PolynomialOrbit w :=
  polynomialOrbitOfLog g.log g.adapted

theorem raiseStepOrbit_log (F : NilpotentLieFiltration L s) (hst : s ≤ t)
    {σ : Type*} {w : σ → ℕ} (g : F.PolynomialOrbit w) :
    (F.raiseStepOrbit hst g).log = g.log := rfl

end Erdos3.NilpotentLieFiltration

namespace Erdos3

open Module

theorem bchSubgroupCoordinates_changeStep
    {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι] {s t : ℕ}
    (hs : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (ht : LieModule.lowerCentralSeries ℚ L L t = ⊥)
    (e : Basis ι ℚ L) (Γ : Subgroup (NilpotentLieBCHGroup L s hs)) :
    bchSubgroupCoordinates e (Γ.map (NilpotentLieBCHGroup.changeStep hs ht).toMonoidHom) =
      bchSubgroupCoordinates e Γ := by
  ext x
  constructor
  · intro hx
    obtain ⟨g, hg, heq⟩ := Subgroup.mem_map.mp hx
    have hcoord := congrArg NilpotentLieBCHGroup.coord heq
    have hg' : g = ⟨e.equivFun.symm x⟩ := NilpotentLieBCHGroup.ext hcoord
    change (⟨e.equivFun.symm x⟩ : NilpotentLieBCHGroup L s hs) ∈ Γ
    rwa [← hg']
  · intro hx
    exact Subgroup.mem_map.mpr ⟨⟨e.equivFun.symm x⟩, hx, rfl⟩

end Erdos3

end

section

namespace Erdos3.MultidegreeLieFiltration

open scoped BigOperators

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)

noncomputable def squarefreeComponent (a : SquarefreeIndex ι) :
    F.SquarefreeAlgebra π →ₗ[ℚ] F.SquarefreeAlgebra π where
  toFun x := ⟨squarefreeMonomial a (squarefreePolynomialEquiv x.val a),
    F.squarefreeMonomial_component_mem π x.val x.property a⟩
  map_add' x y := by
    apply Subtype.ext
    change squarefreeMonomial a (squarefreePolynomialEquiv (x.val + y.val) a) = _
    simp only [map_add, Pi.add_apply]
    rfl
  map_smul' r x := by
    apply Subtype.ext
    change squarefreeMonomial a (squarefreePolynomialEquiv (r • x.val) a) = _
    simp only [map_smul, Pi.smul_apply]
    rfl

theorem squarefreeComponent_apply (a : SquarefreeIndex ι) (x : F.SquarefreeAlgebra π) :
    (F.squarefreeComponent π a x).val =
      squarefreeMonomial a (squarefreePolynomialEquiv x.val a) := rfl

theorem sum_squarefreeComponent (x : F.SquarefreeAlgebra π) :
    ∑ a : SquarefreeIndex ι, F.squarefreeComponent π a x = x := by
  classical
  apply Subtype.ext
  change (F.squarefreeAdaptedSubalgebra π).incl (∑ a, F.squarefreeComponent π a x) = x.val
  rw [map_sum]
  exact sum_squarefreeMonomial x.val

theorem squarefreeAlgebra_lowerCentralSeries_eq_bot :
    LieModule.lowerCentralSeries ℚ (F.SquarefreeAlgebra π) (F.SquarefreeAlgebra π) s = ⊥ :=
  lie_subalgebra_lowerCentralSeries_eq_bot
    (squarefreePolynomial_lowerCentralSeries_eq_bot F.ordinary.lowerCentralSeries_eq_bot)
    (F.squarefreeAdaptedSubalgebra π)

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (hF : F.layer (s + 1) = ⊥)

def dropTop : NilpotentLieFiltration L s where
  layer := F.layer
  antitone := F.antitone
  one_eq_top := F.one_eq_top
  lie_mem := F.lie_mem
  terminal := hF

@[simp] theorem dropTop_layer (i : ℕ) : (F.dropTop hF).layer i = F.layer i := rfl

@[simp] theorem dropTop_realification_layer (i : ℕ) :
    (F.dropTop hF).realification.layer i = F.realification.layer i := rfl

end Erdos3.NilpotentLieFiltration

namespace Erdos3.DegreeRankLieFiltration

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

theorem rank_zero_top_eq_bot (F : DegreeRankLieFiltration L s 0) :
    F.associatedDegree.layer s = ⊥ := by
  change F.layer s 0 = ⊥
  rw [F.rank_zero_eq_one]
  exact F.terminal

end Erdos3.DegreeRankLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open scoped BigOperators

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)

noncomputable def squarefreeMultidegreeLayer (c : ι → ℕ) : Submodule ℚ (F.SquarefreeAlgebra π) :=
  (squarefreeSupportModule (fun a : SquarefreeIndex ι => c ≤ fun i => a.val i)).comap
    (F.squarefreeAdaptedSubalgebra π).incl.toLinearMap

noncomputable def squarefreeDegreeLayer (n : ℕ) : Submodule ℚ (F.SquarefreeAlgebra π) :=
  (squarefreeSupportModule (fun a : SquarefreeIndex ι => n ≤ ∑ i, a.val i)).comap
    (F.squarefreeAdaptedSubalgebra π).incl.toLinearMap

theorem mem_squarefreeMultidegreeLayer (c : ι → ℕ) (x : F.SquarefreeAlgebra π) :
    x ∈ F.squarefreeMultidegreeLayer π c ↔
      ∀ a : SquarefreeIndex ι, ¬c ≤ (fun i => a.val i) → squarefreePolynomialEquiv x.val a = 0 :=
  Iff.rfl

theorem mem_squarefreeDegreeLayer (n : ℕ) (x : F.SquarefreeAlgebra π) :
    x ∈ F.squarefreeDegreeLayer π n ↔
      ∀ a : SquarefreeIndex ι, ¬n ≤ ∑ i, a.val i → squarefreePolynomialEquiv x.val a = 0 :=
  Iff.rfl

theorem squarefreeMultidegreeLayer_antitone : Antitone (F.squarefreeMultidegreeLayer π) := by
  intro c d h x hx a ha
  exact hx a (fun hd => ha (h.trans hd))

theorem squarefreeDegreeLayer_antitone : Antitone (F.squarefreeDegreeLayer π) := by
  intro n m h x hx a ha
  exact hx a (fun hm => ha (h.trans hm))

theorem squarefreeMultidegreeLayer_lie_mem {c d : ι → ℕ} {x y : F.SquarefreeAlgebra π}
    (hx : x ∈ F.squarefreeMultidegreeLayer π c) (hy : y ∈ F.squarefreeMultidegreeLayer π d) :
    ⁅x, y⁆ ∈ F.squarefreeMultidegreeLayer π (c + d) := by
  apply squarefreeSupportModule_lie_mem (x := x.val) (y := y.val) ?_ hx hy
  intro a b hab ha hb i
  exact Nat.add_le_add (ha i) (hb i)

theorem squarefreeDegreeLayer_lie_mem {n m : ℕ} {x y : F.SquarefreeAlgebra π}
    (hx : x ∈ F.squarefreeDegreeLayer π n) (hy : y ∈ F.squarefreeDegreeLayer π m) :
    ⁅x, y⁆ ∈ F.squarefreeDegreeLayer π (n + m) := by
  apply squarefreeSupportModule_lie_mem (x := x.val) (y := y.val) ?_ hx hy
  intro a b hab ha hb
  rw [squarefreeDisjointAdd_total]
  exact Nat.add_le_add ha hb

theorem squarefreeMultidegreeLayer_le_degree (c : ι → ℕ) (n : ℕ) (h : n ≤ ∑ i, c i) :
    F.squarefreeMultidegreeLayer π c ≤ F.squarefreeDegreeLayer π n := by
  intro x hx a ha
  apply hx a
  intro hca
  exact ha (h.trans (Finset.sum_le_sum fun i _ => hca i))

theorem squarefreeComponent_mem_multidegree (a : SquarefreeIndex ι) (x : F.SquarefreeAlgebra π) :
    F.squarefreeComponent π a x ∈ F.squarefreeMultidegreeLayer π (fun i => a.val i) := by
  exact squarefreeMonomial_mem_support a (fun _ => le_rfl) _

theorem squarefreeComponent_eq_zero_of_degree {n : ℕ} {x : F.SquarefreeAlgebra π}
    (hx : x ∈ F.squarefreeDegreeLayer π n) (a : SquarefreeIndex ι) (ha : ¬n ≤ ∑ i, a.val i) :
    F.squarefreeComponent π a x = 0 := by
  apply Subtype.ext
  change squarefreeMonomial a (squarefreePolynomialEquiv x.val a) = 0
  have hz : squarefreePolynomialEquiv x.val a = 0 := hx a ha
  rw [hz, map_zero]

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open scoped BigOperators

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)

theorem squarefreeDegreeLayer_one : F.squarefreeDegreeLayer π 1 = ⊤ := by
  apply top_unique
  intro x _ a ha
  have hzero : a.val = 0 := (exponent_total_eq_zero_iff a.val).mp (by omega)
  exact (x.property a).2 hzero

theorem squarefreeDegreeLayer_terminal : F.squarefreeDegreeLayer π (Fintype.card ι + 1) = ⊥ := by
  apply bot_unique
  intro x hx
  change x = 0
  apply Subtype.ext
  apply squarefreePolynomialEquiv.injective
  ext a
  apply hx a
  have h := squarefreeExponent_total_le a
  omega

noncomputable def squarefreeOrdinaryFiltration :
    NilpotentLieFiltration (F.SquarefreeAlgebra π) (Fintype.card ι) where
  layer := F.squarefreeDegreeLayer π
  antitone := F.squarefreeDegreeLayer_antitone π
  one_eq_top := F.squarefreeDegreeLayer_one π
  lie_mem := F.squarefreeDegreeLayer_lie_mem π
  terminal := F.squarefreeDegreeLayer_terminal π

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)

noncomputable def comparisonProductLayer (n : ℕ) : Submodule ℚ (L × F.SquarefreeAlgebra π) :=
  (F.ordinary.layer n).prod (F.squarefreeDegreeLayer π n)

theorem comparisonProductLayer_antitone : Antitone (F.comparisonProductLayer π) :=
  fun _ _ h _ hx => ⟨F.ordinary.antitone h hx.1, F.squarefreeDegreeLayer_antitone π h hx.2⟩

theorem comparisonProductLayer_lie_mem {i j : ℕ} {x y : L × F.SquarefreeAlgebra π}
    (hx : x ∈ F.comparisonProductLayer π i) (hy : y ∈ F.comparisonProductLayer π j) :
    ⁅x, y⁆ ∈ F.comparisonProductLayer π (i + j) :=
  ⟨F.ordinary.lie_mem hx.1 hy.1, F.squarefreeDegreeLayer_lie_mem π hx.2 hy.2⟩

theorem comparisonProductLayer_one : F.comparisonProductLayer π 1 = ⊤ := by
  unfold comparisonProductLayer
  rw [F.ordinary.one_eq_top, F.squarefreeDegreeLayer_one]
  ext x
  simp only [Submodule.mem_prod, Submodule.mem_top, and_self]

theorem comparisonProductLayer_terminal :
    F.comparisonProductLayer π (max s (Fintype.card ι) + 1) = ⊥ := by
  change (F.ordinary.layer _).prod ((F.squarefreeOrdinaryFiltration π).layer _) = ⊥
  rw [F.ordinary.layer_eq_bot_above_step (by omega),
    (F.squarefreeOrdinaryFiltration π).layer_eq_bot_above_step (by omega)]
  ext x
  simp only [Submodule.mem_prod, Submodule.mem_bot, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open scoped BigOperators

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)

theorem squarefreeMultidegreeLayer_zero : F.squarefreeMultidegreeLayer π 0 = ⊤ := by
  apply top_unique
  intro x _ a ha
  exact False.elim (ha (fun _ => Nat.zero_le _))

theorem squarefreeMultidegreeLayer_terminal (c : ι → ℕ) (hc : ¬c ≤ (fun _ => 1)) :
    F.squarefreeMultidegreeLayer π c = ⊥ := by
  apply bot_unique
  intro x hx
  change x = 0
  apply Subtype.ext
  apply squarefreePolynomialEquiv.injective
  ext a
  exact hx a (fun hca => hc (fun i => (hca i).trans (a.property i)))

theorem squarefree_degree_eq (n : ℕ) :
    F.squarefreeDegreeLayer π n =
      ⨆ (c : ι → ℕ) (_hc : n ≤ ∑ i, c i), F.squarefreeMultidegreeLayer π c := by
  classical
  apply le_antisymm
  · intro x hx
    rw [← F.sum_squarefreeComponent π x]
    apply Submodule.sum_mem
    intro a _
    by_cases ha : n ≤ ∑ i, a.val i
    · have hle : F.squarefreeMultidegreeLayer π (fun i => a.val i) ≤
          ⨆ (c : ι → ℕ) (_hc : n ≤ ∑ i, c i), F.squarefreeMultidegreeLayer π c :=
        le_iSup_of_le (fun i => a.val i) (le_iSup_of_le ha le_rfl)
      exact hle (F.squarefreeComponent_mem_multidegree π a x)
    · rw [F.squarefreeComponent_eq_zero_of_degree π hx a ha]
      exact Submodule.zero_mem _
  · apply iSup_le
    intro c
    apply iSup_le
    intro hc
    exact F.squarefreeMultidegreeLayer_le_degree π c n hc

noncomputable def squarefreeMultidegreeFiltration :
    MultidegreeLieFiltration ι (F.SquarefreeAlgebra π) (Fintype.card ι) (fun _ => 1) where
  ordinary := F.squarefreeOrdinaryFiltration π
  layer := F.squarefreeMultidegreeLayer π
  antitone := F.squarefreeMultidegreeLayer_antitone π
  zero_eq_top := F.squarefreeMultidegreeLayer_zero π
  lie_mem := F.squarefreeMultidegreeLayer_lie_mem π
  terminal := F.squarefreeMultidegreeLayer_terminal π
  degree_eq := F.squarefree_degree_eq π

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)

omit [Fintype ι] [Fintype σ] in
theorem blockPermutation_symm (e : ι ≃ ι) (he : ∀ i, π (e i) = π i) :
    ∀ i, π (e.symm i) = π i := by
  intro i
  simpa only [Equiv.apply_symm_apply] using (he (e.symm i)).symm

theorem squarefreePermute_mem_adapted (e : ι ≃ ι) (he : ∀ i, π (e i) = π i)
    (x : SquarefreePolynomial ι L) (hx : x ∈ F.squarefreeAdaptedModule π) :
    squarefreePermute e x ∈ F.squarefreeAdaptedModule π := by
  intro a
  rw [squarefreePermute_coefficient]
  have hd : blockDegree π ((SquarefreeIndex.permute e).symm a).val = blockDegree π a.val :=
    SquarefreeIndex.permute_blockDegree π e.symm (blockPermutation_symm π e he) a
  refine ⟨?_, ?_⟩
  · rw [← hd]
    exact (hx _).1
  · intro ha
    exact (hx _).2 ((SquarefreeIndex.permute_zero_iff e.symm a).mpr ha)

noncomputable def squarefreeBlockPermute (e : ι ≃ ι) (he : ∀ i, π (e i) = π i) :
    F.SquarefreeAlgebra π ≃ₗ⁅ℚ⁆ F.SquarefreeAlgebra π where
  toFun x := ⟨squarefreePermute e x.val, F.squarefreePermute_mem_adapted π e he _ x.property⟩
  invFun x := ⟨squarefreePermute e.symm x.val,
    F.squarefreePermute_mem_adapted π e.symm (blockPermutation_symm π e he) _ x.property⟩
  left_inv x := Subtype.ext (squarefreePermute_symm_apply e x.val)
  right_inv x := Subtype.ext (squarefreePermute_symm_apply e.symm x.val)
  map_add' x y := Subtype.ext (map_add (squarefreePermute e) x.val y.val)
  map_smul' r x := Subtype.ext (map_smul (squarefreePermute e) r x.val)
  map_lie' {x y} := Subtype.ext (squarefreePermute_lie e x.val y.val)

theorem squarefreeBlockPermute_apply (e : ι ≃ ι) (he : ∀ i, π (e i) = π i)
    (x : F.SquarefreeAlgebra π) :
    (F.squarefreeBlockPermute π e he x).val = squarefreePermute e x.val := rfl

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)

noncomputable def squarefreeLayerMap (a : SquarefreeIndex ι) :
    F.layer (blockDegree π a.val) →ₗ[ℚ] F.SquarefreeAlgebra π := by
  classical
  exact if ha : a.val = 0 then 0 else
    { toFun := fun v => ⟨squarefreeMonomial a v.val, F.squarefreeMonomial_mem_adapted π a ha v.val v.property⟩
      map_add' := fun v w => Subtype.ext (map_add (squarefreeMonomial a) v.val w.val)
      map_smul' := fun r v => Subtype.ext (map_smul (squarefreeMonomial a) r v.val) }

theorem squarefreeLayerMap_zero (a : SquarefreeIndex ι) (ha : a.val = 0)
    (v : F.layer (blockDegree π a.val)) : F.squarefreeLayerMap π a v = 0 := by
  simp only [squarefreeLayerMap, dite_eq_left ha, LinearMap.zero_apply]

theorem squarefreeLayerMap_coe (a : SquarefreeIndex ι) (ha : a.val ≠ 0)
    (v : F.layer (blockDegree π a.val)) :
    (F.squarefreeLayerMap π a v).val = squarefreeMonomial a v.val := by
  simp only [squarefreeLayerMap, dite_eq_right ha, LinearMap.coe_mk, AddHom.coe_mk]

theorem squarefreeLayerMap_mem (a : SquarefreeIndex ι) (v : F.layer (blockDegree π a.val)) :
    F.squarefreeLayerMap π a v ∈ F.squarefreeMultidegreeLayer π (fun i => a.val i) := by
  by_cases ha : a.val = 0
  · rw [F.squarefreeLayerMap_zero π a ha]
    exact Submodule.zero_mem _
  · change (F.squarefreeLayerMap π a v).val ∈ squarefreeSupportModule _
    rw [F.squarefreeLayerMap_coe π a ha]
    exact squarefreeMonomial_mem_support a (fun _ => le_rfl) v.val

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open scoped BigOperators

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)

theorem factorialBlockMonomial_mem_adapted (a : σ → ℕ) (ha : a ≠ 0)
    (x : L) (hx : x ∈ F.layer a) :
    factorialBlockMonomial π a x ∈ F.squarefreeAdaptedModule π := by
  classical
  intro c
  rw [factorialBlockMonomial_coefficient]
  by_cases hca : blockDegree π c.val = a
  · rw [ite_eq_left hca]
    refine ⟨?_, ?_⟩
    · rw [hca]
      exact (F.layer a).smul_mem _ hx
    · intro hc
      apply False.elim
      apply ha
      rw [hc, blockDegree_zero] at hca
      exact hca.symm
  · rw [ite_eq_right hca]
    exact ⟨(F.layer _).zero_mem, fun _ => rfl⟩

noncomputable def blockLayerMap (a : σ → ℕ) (ha : a ≠ 0) :
    F.layer a →ₗ[ℚ] F.SquarefreeAlgebra π where
  toFun x := ⟨factorialBlockMonomial π a x.val,
    F.factorialBlockMonomial_mem_adapted π a ha x.val x.property⟩
  map_add' x y := Subtype.ext (map_add (factorialBlockMonomial π a) x.val y.val)
  map_smul' r x := Subtype.ext (map_smul (factorialBlockMonomial π a) r x.val)

theorem blockLayerMap_coe (a : σ → ℕ) (ha : a ≠ 0) (x : F.layer a) :
    (F.blockLayerMap π a ha x).val = factorialBlockMonomial π a x.val := rfl

theorem blockLayerMap_mem_degree (a : σ → ℕ) (ha : a ≠ 0) (x : F.layer a) :
    F.blockLayerMap π a ha x ∈ F.squarefreeDegreeLayer π (∑ i, a i) := by
  classical
  intro c hc
  change squarefreePolynomialEquiv (factorialBlockMonomial π a x.val) c = 0
  rw [factorialBlockMonomial_coefficient]
  apply ite_eq_right
  intro hca
  apply hc
  have ht : (∑ i, a i) = ∑ j, c.val j := by
    rw [← hca]
    exact blockDegree_total π c.val
  exact ht.le

theorem blockLayerMap_permute (a : σ → ℕ) (ha : a ≠ 0) (x : F.layer a)
    (e : Equiv.Perm ι) (he : ∀ i, π (e i) = π i) :
    F.squarefreeBlockPermute π e he (F.blockLayerMap π a ha x) = F.blockLayerMap π a ha x := by
  apply Subtype.ext
  rw [F.squarefreeBlockPermute_apply, F.blockLayerMap_coe]
  apply squarefreePolynomialEquiv.injective
  ext c
  classical
  simp only [squarefreePermute_coefficient, factorialBlockMonomial_coefficient,
    SquarefreeIndex.permute_symm,
    SquarefreeIndex.permute_blockDegree π e.symm (blockPermutation_symm π e he)]

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]

omit [Fintype ι] in
theorem SquarefreeIndex.permute_one (a : SquarefreeIndex ι) : permute (1 : Equiv.Perm ι) a = a := by
  apply Subtype.ext
  ext i
  rfl

omit [Fintype ι] in
theorem SquarefreeIndex.permute_mul (e f : Equiv.Perm ι) (a : SquarefreeIndex ι) :
    permute (e * f) a = permute e (permute f a) := by
  apply Subtype.ext
  ext i
  rfl

theorem squarefreePermute_one (x : SquarefreePolynomial ι L) :
    squarefreePermute (1 : Equiv.Perm ι) x = x := by
  apply squarefreePolynomialEquiv.injective
  ext a
  rw [squarefreePermute_coefficient]
  apply congrArg (squarefreePolynomialEquiv x)
  exact SquarefreeIndex.permute_one a

theorem squarefreePermute_mul (e f : Equiv.Perm ι) (x : SquarefreePolynomial ι L) :
    squarefreePermute (e * f) x = squarefreePermute e (squarefreePermute f x) := by
  apply squarefreePolynomialEquiv.injective
  ext a
  rw [squarefreePermute_coefficient, squarefreePermute_coefficient, squarefreePermute_coefficient]
  apply congrArg (squarefreePolynomialEquiv x)
  apply Subtype.ext
  ext i
  rfl

namespace MultidegreeLieFiltration

variable {σ : Type*} [Fintype σ] {s : ℕ} {bound : σ → ℕ}
  (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)

theorem squarefreeBlockPermute_one (x : F.SquarefreeAlgebra π) :
    F.squarefreeBlockPermute π 1 (fun _ => rfl) x = x :=
  Subtype.ext (squarefreePermute_one x.val)

theorem squarefreeBlockPermute_mul (e f : Equiv.Perm ι)
    (he : ∀ i, π (e i) = π i) (hf : ∀ i, π (f i) = π i)
    (x : F.SquarefreeAlgebra π) :
    F.squarefreeBlockPermute π (e * f) (fun i => (he (f i)).trans (hf i)) x =
      F.squarefreeBlockPermute π e he (F.squarefreeBlockPermute π f hf x) :=
  Subtype.ext (squarefreePermute_mul e f x.val)

end MultidegreeLieFiltration
end Erdos3

end

section

namespace Erdos3.MultidegreeLieFiltration

open scoped BigOperators

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)

theorem squarefreeBlockPermute_mem_degree (e : ι ≃ ι) (he : ∀ i, π (e i) = π i)
    (n : ℕ) (x : F.SquarefreeAlgebra π) :
    F.squarefreeBlockPermute π e he x ∈ F.squarefreeDegreeLayer π n ↔
      x ∈ F.squarefreeDegreeLayer π n := by
  apply squarefreePermute_mem_support_iff
  intro a
  rw [SquarefreeIndex.permute_total]

theorem squarefreeBlockPermute_mem_multidegree (e : ι ≃ ι) (he : ∀ i, π (e i) = π i)
    (c : ι → ℕ) (x : F.SquarefreeAlgebra π) :
    F.squarefreeBlockPermute π e he x ∈ F.squarefreeMultidegreeLayer π (fun i => c (e.symm i)) ↔
      x ∈ F.squarefreeMultidegreeLayer π c := by
  exact squarefreePermute_mem_support_iff e _ _
    (fun a => SquarefreeIndex.permutedBound_le_iff e c a) x.val

theorem squarefreeBlockPermute_mem_topDegree (e : ι ≃ ι) (he : ∀ i, π (e i) = π i)
    (x : F.SquarefreeAlgebra π) :
    F.squarefreeBlockPermute π e he x ∈ F.squarefreeMultidegreeLayer π (fun _ => 1) ↔
      x ∈ F.squarefreeMultidegreeLayer π (fun _ => 1) :=
  F.squarefreeBlockPermute_mem_multidegree π e he (fun _ => 1) x

end Erdos3.MultidegreeLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.SquarefreeBasisPermutation
noncomputable section
namespace OAI

section

namespace Erdos3.MultidegreeLieFiltration

open Module

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)
  {κ : SquarefreeIndex ι → Type*}
  (b : ∀ a, Basis (κ a) ℚ (F.squarefreeCoefficientLayer π a))

noncomputable def squarefreeBasis : Basis (Σ a, κ a) ℚ (F.SquarefreeAlgebra π) :=
  (Pi.basis b).map (F.squarefreeAlgebraEquiv π).symm

theorem squarefreeBasis_repr (x : F.SquarefreeAlgebra π) (j : Σ a, κ a) :
    (F.squarefreeBasis π b).repr x j = (b j.1).repr (F.squarefreeAlgebraEquiv π x j.1) j.2 := by
  rfl

theorem squarefreeBasis_coefficient_self (a : SquarefreeIndex ι) (j : κ a) :
    squarefreePolynomialEquiv (F.squarefreeBasis π b ⟨a, j⟩).val a = (b a j).val := by
  classical
  change (F.squarefreeAlgebraEquiv π (F.squarefreeBasis π b ⟨a, j⟩) a).val = _
  simp only [squarefreeBasis, Basis.map_apply, LinearEquiv.apply_symm_apply, Pi.basis_apply,
    Pi.single_eq_same]

theorem squarefreeBasis_coefficient_ne (a c : SquarefreeIndex ι) (h : a ≠ c) (j : κ a) :
    squarefreePolynomialEquiv (F.squarefreeBasis π b ⟨a, j⟩).val c = 0 := by
  classical
  change (F.squarefreeAlgebraEquiv π (F.squarefreeBasis π b ⟨a, j⟩) c).val = _
  simp only [squarefreeBasis, Basis.map_apply, LinearEquiv.apply_symm_apply, Pi.basis_apply,
    Pi.single_eq_of_ne (Ne.symm h), ZeroMemClass.coe_zero]

theorem squarefreeBasis_monomial (j : Σ a, κ a) :
    (F.squarefreeBasis π b j).val = squarefreeMonomial j.1 (b j.1 j.2).val := by
  apply squarefreePolynomialEquiv.injective
  ext a
  by_cases h : j.1 = a
  · subst a
    rw [F.squarefreeBasis_coefficient_self, squarefreePolynomialEquiv_monomial_self]
  · rw [F.squarefreeBasis_coefficient_ne π b _ _ h,
      squarefreePolynomialEquiv_monomial_ne _ _ h]

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open Module

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)
  {κ : SquarefreeIndex ι → Type*}
  (b : ∀ a, Basis (κ a) ℚ (F.squarefreeCoefficientLayer π a))

theorem squarefreeSupport_eq_span (P : SquarefreeIndex ι → Prop) :
    (squarefreeSupportModule P).comap (F.squarefreeAdaptedSubalgebra π).incl.toLinearMap =
      Submodule.span ℚ (F.squarefreeBasis π b '' {j | P j.1}) := by
  ext x
  rw [basis_mem_span_image_iff]
  constructor
  · intro hx j hj
    have hz : F.squarefreeAlgebraEquiv π x j.1 = 0 := Subtype.ext (hx j.1 hj)
    rw [F.squarefreeBasis_repr, hz, map_zero, Finsupp.zero_apply]
  · intro hx a ha
    have hz : F.squarefreeAlgebraEquiv π x a = 0 := by
      apply (b a).repr.injective
      ext j
      simpa only [F.squarefreeBasis_repr, map_zero, Finsupp.zero_apply] using hx ⟨a, j⟩ ha
    exact congrArg Subtype.val hz

noncomputable def squarefreeSupportedBasis (P : SquarefreeIndex ι → Prop) :
    Basis {j : Σ a, κ a // P j.1} ℚ
      ((squarefreeSupportModule P).comap (F.squarefreeAdaptedSubalgebra π).incl.toLinearMap) :=
  supportedSubmoduleBasis (F.squarefreeBasis π b) _ _ (F.squarefreeSupport_eq_span π b P)

set_option maxHeartbeats 480000 in
theorem squarefreeSupportedBasis_coe (P : SquarefreeIndex ι → Prop)
    (j : {j : Σ a, κ a // P j.1}) :
    (F.squarefreeSupportedBasis π b P j).val = F.squarefreeBasis π b j.val :=
  supportedSubmoduleBasis_coe (F.squarefreeBasis π b)
    ((squarefreeSupportModule P).comap (F.squarefreeAdaptedSubalgebra π).incl.toLinearMap)
    _ (F.squarefreeSupport_eq_span π b P) j

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open Module

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)

theorem squarefreeCoefficientLayer_permute (e : ι ≃ ι) (he : ∀ i, π (e i) = π i)
    (a : SquarefreeIndex ι) :
    F.squarefreeCoefficientLayer π (SquarefreeIndex.permute e a) = F.squarefreeCoefficientLayer π a := by
  classical
  simp only [squarefreeCoefficientLayer, SquarefreeIndex.permute_zero_iff,
    SquarefreeIndex.permute_blockDegree π e he a]

theorem squarefreeBasis_permute
    (b : ∀ U : Submodule ℚ L, Basis (Fin (finrank ℚ U)) ℚ U)
    (e : ι ≃ ι) (he : ∀ i, π (e i) = π i)
    (j : Σ a : SquarefreeIndex ι, Fin (finrank ℚ (F.squarefreeCoefficientLayer π a))) :
    ∃ k, F.squarefreeBlockPermute π e he (F.squarefreeBasis π (fun a => b (F.squarefreeCoefficientLayer π a)) j) =
      F.squarefreeBasis π (fun a => b (F.squarefreeCoefficientLayer π a)) k := by
  have hex : ∃ k,
      (b (F.squarefreeCoefficientLayer π (SquarefreeIndex.permute e j.1)) k).val =
        (b (F.squarefreeCoefficientLayer π j.1) j.2).val := by
    rw [F.squarefreeCoefficientLayer_permute π e he]
    exact ⟨j.2, rfl⟩
  obtain ⟨k, hk⟩ := hex
  refine ⟨⟨SquarefreeIndex.permute e j.1, k⟩, ?_⟩
  apply Subtype.ext
  rw [F.squarefreeBlockPermute_apply, F.squarefreeBasis_monomial, squarefreePermute_monomial,
    F.squarefreeBasis_monomial]
  exact congrArg (squarefreeMonomial (SquarefreeIndex.permute e j.1)) hk.symm

end Erdos3.MultidegreeLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.SquarefreeBracketHeight
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct

theorem realification_inf {V : Type*} [AddCommGroup V] [Module ℚ V]
    (P Q : Submodule ℚ V) :
    (P ⊓ Q).baseChange ℝ = P.baseChange ℝ ⊓ Q.baseChange ℝ := by
  have hker : LinearMap.ker (P.mkQ.prod Q.mkQ) = P ⊓ Q := by
    ext v
    change (P.mkQ v, Q.mkQ v) = (0, 0) ↔ v ∈ P ∧ v ∈ Q
    rw [Prod.mk.injEq]
    exact and_congr (Submodule.Quotient.mk_eq_zero P) (Submodule.Quotient.mk_eq_zero Q)
  rw [← hker, realification_ker]
  ext v
  rw [LinearMap.mem_ker, realification_prod_eq_zero_iff,
    realification_mkQ_eq_zero_iff, realification_mkQ_eq_zero_iff, Submodule.mem_inf]

theorem lie_mem_real_baseChange {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (P Q W : Submodule ℚ L)
    (h : ∀ a ∈ P, ∀ b ∈ Q, ⁅a, b⁆ ∈ W)
    {a b : ℝ ⊗[ℚ] L} (ha : a ∈ P.baseChange ℝ) (hb : b ∈ Q.baseChange ℝ) :
    ⁅a, b⁆ ∈ W.baseChange ℝ := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    induction y using TensorProduct.inductionOn with
    | tmul t y =>
      change (r * t) ⊗ₜ[ℚ] ⁅(x : L), (y : L)⁆ ∈ W.baseChange ℝ
      exact Submodule.tmul_mem_baseChange_of_mem _ (h x x.property y y.property)
    | add y z hy hz =>
      simpa only [map_add, lie_add] using (W.baseChange ℝ).add_mem hy hz
  | add x z hx hz =>
    simpa only [map_add, add_lie] using (W.baseChange ℝ).add_mem hx hz

end Erdos3

end

section

namespace Erdos3

open Module
open scoped Matrix TensorProduct

variable {L ι κ ν : Type*} [LieRing L] [LieAlgebra ℚ L]
  {E V : Submodule ℚ L}

noncomputable def bracketSystemMatrix (e : Basis ν ℚ E) (f : Basis ι ℚ (L ⧸ V))
    (k : κ → L) : Matrix (κ × ι) ν ℚ :=
  fun bi n => f.repr (V.mkQ ⁅(e n : L), k bi.1⁆) bi.2

noncomputable def realBracketSystem (f : Basis ι ℚ (L ⧸ V)) (k : κ → L) :
    (ℝ ⊗[ℚ] L) →ₗ[ℝ] (κ × ι → ℝ) :=
  LinearMap.pi (fun bi => ((f.baseChange ℝ).coord bi.2).comp
    ((V.mkQ.baseChange ℝ).comp
      ({
        toFun := fun x => ⁅x, (1 : ℝ) ⊗ₜ[ℚ] k bi.1⁆
        map_add' := fun x y => add_lie x y _
        map_smul' := fun r x => smul_lie r x _ } :
          (ℝ ⊗[ℚ] L) →ₗ[ℝ] (ℝ ⊗[ℚ] L))))

@[simp] theorem realBracketSystem_apply (f : Basis ι ℚ (L ⧸ V)) (k : κ → L)
    (x : ℝ ⊗[ℚ] L) (bi : κ × ι) :
    realBracketSystem f k x bi =
      (f.baseChange ℝ).repr (V.mkQ.baseChange ℝ ⁅x, (1 : ℝ) ⊗ₜ[ℚ] k bi.1⁆) bi.2 := rfl

noncomputable def bracketSystemLift [Fintype ν] (e : Basis ν ℚ E) :
    (ν → ℝ) →ₗ[ℝ] (ℝ ⊗[ℚ] L) :=
  (E.subtype.baseChange ℝ).comp (e.baseChange ℝ).equivFun.symm.toLinearMap

theorem bracketSystemLift_mem [Fintype ν] (e : Basis ν ℚ E) (x : ν → ℝ) :
    bracketSystemLift e x ∈ E.baseChange ℝ := ⟨(e.baseChange ℝ).equivFun.symm x, rfl⟩

theorem bracketSystemLift_single [Fintype ν] [DecidableEq ν] (e : Basis ν ℚ E) (n : ν) :
    bracketSystemLift e (Pi.single n 1) = (1 : ℝ) ⊗ₜ[ℚ] (e n : L) := by
  simp [bracketSystemLift, Basis.equivFun_symm_apply]

theorem bracketSystemMatrix_real_apply [Fintype ν] (e : Basis ν ℚ E)
    (f : Basis ι ℚ (L ⧸ V)) (k : κ → L) (x : ν → ℝ) :
    (fun bi n => (bracketSystemMatrix e f k bi n : ℝ)) *ᵥ x =
      realBracketSystem f k (bracketSystemLift e x) := by
  classical
  have h : Matrix.mulVecLin (fun bi n => (bracketSystemMatrix e f k bi n : ℝ)) =
      (realBracketSystem f k).comp (bracketSystemLift e) := by
    apply (Pi.basisFun ℝ ν).ext
    intro n
    change (fun bi t => (bracketSystemMatrix e f k bi t : ℝ)) *ᵥ Pi.single n 1 =
      realBracketSystem f k (bracketSystemLift e (Pi.single n 1))
    rw [bracketSystemLift_single]
    change Matrix.of (fun bi t => (bracketSystemMatrix e f k bi t : ℝ)) *ᵥ Pi.single n 1 = _
    rw [Matrix.mulVec_single_one]
    funext bi
    rw [realBracketSystem_apply, LieAlgebra.ExtendScalars.bracket_tmul, one_mul,
      LinearMap.baseChange_tmul, Basis.baseChange_repr_tmul]
    change (f.repr (V.mkQ ⁅(e n : L), k bi.1⁆) bi.2 : ℝ) =
      (f.repr (V.mkQ ⁅(e n : L), k bi.1⁆) bi.2) • (1 : ℝ)
    simp [Algebra.smul_def]
  exact DFunLike.congr_fun h x

theorem realBracketSystem_eq_zero_iff (f : Basis ι ℚ (L ⧸ V)) (k : κ → L)
    (x : ℝ ⊗[ℚ] L) :
    realBracketSystem f k x = 0 ↔ ∀ b, ⁅x, (1 : ℝ) ⊗ₜ[ℚ] k b⁆ ∈ V.baseChange ℝ := by
  constructor
  · intro h b
    apply (realification_mkQ_eq_zero_iff V _).mp
    apply (f.baseChange ℝ).repr.injective
    ext i
    simpa only [realBracketSystem_apply, map_zero, Finsupp.zero_apply, Pi.zero_apply]
      using congrFun h (b, i)
  · intro h
    funext bi
    rw [realBracketSystem_apply, (realification_mkQ_eq_zero_iff V _).mpr (h bi.1)]
    rfl

theorem lie_bracket_coordinate_height {α : Type*} [Fintype α] (b : Basis α ℚ L)
    {H A B : ℕ} (hbr : ∀ i j n, RationalHeightLE (lieStructureConstants b i j n) H)
    (x y : L) (hx : ∀ i, RationalHeightLE (b.repr x i) A)
    (hy : ∀ i, RationalHeightLE (b.repr y i) B) (n : α) :
    RationalHeightLE (b.repr ⁅x, y⁆ n)
      ((Fintype.card α ^ 2 + 1) * (H * A * B) ^ (Fintype.card α ^ 2)) := by
  classical
  rw [lie_coordinate_formula]
  have h := rationalHeightLE_sum
    (fun ij : α × α => lieStructureConstants b ij.1 ij.2 n * b.repr x ij.1 * b.repr y ij.2)
    (fun ij => ((hbr ij.1 ij.2 n).mul (hx ij.1)).mul (hy ij.2))
  simpa only [Fintype.card_prod, ← pow_two] using h

theorem bracketSystemMatrix_height {α : Type*} [Fintype α]
    (b : Basis α ℚ L) (e : Basis ν ℚ E) (f : Basis ι ℚ (L ⧸ V)) (k : κ → L)
    {H A B C : ℕ}
    (hbr : ∀ i j n, RationalHeightLE (lieStructureConstants b i j n) H)
    (he : ∀ n i, RationalHeightLE (b.repr (e n : L) i) A)
    (hk : ∀ t i, RationalHeightLE (b.repr (k t) i) B)
    (hq : ∀ i n, RationalHeightLE (f.repr (V.mkQ (b i)) n) C) (bi : κ × ι) (n : ν) :
    RationalHeightLE (bracketSystemMatrix e f k bi n)
      ((Fintype.card α + 1) *
        (((Fintype.card α ^ 2 + 1) * (H * A * B) ^ (Fintype.card α ^ 2)) * C) ^
          Fintype.card α) :=
  linearMap_coordinate_height b f V.mkQ hq _
    (lie_bracket_coordinate_height b hbr (e n : L) (k bi.1) (he n) (hk bi.1)) bi.2

end Erdos3

end

section

namespace Erdos3

open Module

def squarefreeBracketHeight (n H : ℕ) : ℕ := (n ^ 2 + 1) * (H * H * H) ^ (n ^ 2)

theorem squarefreeBracketHeight_pos (n : ℕ) {H : ℕ} (hH : 1 ≤ H) :
    0 < squarefreeBracketHeight n H := by
  have hHpos : 0 < H := by omega
  unfold squarefreeBracketHeight
  positivity

namespace MultidegreeLieFiltration

variable {ι σ ν L : Type*} [Fintype ι] [Fintype σ] [Fintype ν] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)
  {κ : SquarefreeIndex ι → Type*}
  (b : ∀ a, Basis (κ a) ℚ (F.squarefreeCoefficientLayer π a))
  (e : Basis ν ℚ L) {H : ℕ} (hH : 1 ≤ H)
  (hb : ∀ a j k, RationalHeightLE (e.repr (b a j).val k) H)
  (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H)

include hH hb hc

theorem squarefreeBasis_bracket_coefficient_height (x y : Σ a, κ a) (a : SquarefreeIndex ι) (k : ν) :
    RationalHeightLE (e.repr
      (F.squarefreeAlgebraEquiv π ⁅F.squarefreeBasis π b x, F.squarefreeBasis π b y⁆ a).val k)
      (squarefreeBracketHeight (Fintype.card ν) H) := by
  rw [F.squarefreeAlgebraEquiv_apply]
  change RationalHeightLE (e.repr (squarefreePolynomialEquiv
    ⁅(F.squarefreeBasis π b x).val, (F.squarefreeBasis π b y).val⁆ a) k) _
  rw [F.squarefreeBasis_monomial, F.squarefreeBasis_monomial]
  by_cases hxy : Disjoint x.1.val.support y.1.val.support
  · rw [squarefreeMonomial_lie_disjoint x.1 y.1 hxy]
    by_cases ha : x.1.disjointAdd y.1 hxy = a
    · subst a
      rw [squarefreePolynomialEquiv_monomial_self]
      exact lie_bracket_coordinate_height e hc _ _ (hb x.1 x.2) (hb y.1 y.2) k
    · rw [squarefreePolynomialEquiv_monomial_ne _ _ ha, map_zero, Finsupp.zero_apply]
      exact rationalHeightLE_zero (squarefreeBracketHeight_pos _ hH)
  · rw [squarefreeMonomial_lie_overlap _ _ hxy, map_zero, Pi.zero_apply, map_zero, Finsupp.zero_apply]
    exact rationalHeightLE_zero (squarefreeBracketHeight_pos _ hH)

end MultidegreeLieFiltration

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ShiftedAdaptedIdeal
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

noncomputable def shiftedAdaptedSubmodule (w : σ → ℕ) (k : ℕ) :
    Submodule ℚ (VectorPolynomial σ ℚ L) where
  carrier := {p | ∀ α, coefficients p α ∈ F.layer (Finsupp.weight w α + k)}
  zero_mem' := by intro α; simp
  add_mem' hp hq := by
    intro α
    simpa only [map_add, Finsupp.add_apply] using (F.layer _).add_mem (hp α) (hq α)
  smul_mem' r p hp := by
    intro α
    simpa only [map_smul, Finsupp.smul_apply] using (F.layer _).smul_mem r (hp α)

theorem monomial_mem_shiftedAdaptedSubmodule (w : σ → ℕ) (k : ℕ)
    (α : σ →₀ ℕ) {a : L} (ha : a ∈ F.layer (Finsupp.weight w α + k)) :
    monomial (R := ℚ) α a ∈ F.shiftedAdaptedSubmodule w k := by
  classical
  intro β
  by_cases h : α = β
  · subst β
    simpa using ha
  · simp [h]

theorem lie_mem_shiftedAdaptedSubmodule (w : σ → ℕ) {i j : ℕ}
    {p q : VectorPolynomial σ ℚ L}
    (hp : p ∈ F.shiftedAdaptedSubmodule w i) (hq : q ∈ F.shiftedAdaptedSubmodule w j) :
    ⁅p, q⁆ ∈ F.shiftedAdaptedSubmodule w (i + j) := by
  classical
  rw [← sum_monomial_coefficients p, ← sum_monomial_coefficients q]
  simp only [Finsupp.sum]
  rw [sum_lie_sum]
  apply Submodule.sum_mem
  intro α _
  apply Submodule.sum_mem
  intro β _
  rw [lie_monomial]
  apply F.monomial_mem_shiftedAdaptedSubmodule
  simpa only [map_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using F.lie_mem (hp α) (hq β)

noncomputable def shiftedAdaptedIdeal (w : σ → ℕ) : LieIdeal ℚ (F.adaptedLieSubalgebra w) :=
  { (F.shiftedAdaptedSubmodule w 1).comap (F.adaptedLieSubalgebra w).incl.toLinearMap with
    lie_mem := by
      intro p q hq
      have hp : (p : VectorPolynomial σ ℚ L) ∈ F.shiftedAdaptedSubmodule w 0 := by
        intro α
        simpa only [Nat.add_zero] using p.property α
      exact F.lie_mem_shiftedAdaptedSubmodule w hp hq }

theorem adapted_constant (w : σ → ℕ) (a : L) : F.Adapted w (monomial 0 a) := by
  apply (F.mem_adaptedSubmodule w _).mp
  apply F.monomial_mem_adaptedSubmodule
  rw [map_zero]
  apply F.antitone (Nat.zero_le 1)
  rw [F.one_eq_top]
  trivial

noncomputable def adaptedConstant (w : σ → ℕ) (a : L) : F.adaptedLieSubalgebra w :=
  ⟨monomial 0 a, (F.mem_adaptedSubmodule w _).mpr (F.adapted_constant w a)⟩

theorem adaptedConstant_mem_shiftedIdeal (w : σ → ℕ) (a : L) :
    F.adaptedConstant w a ∈ F.shiftedAdaptedIdeal w := by
  apply F.monomial_mem_shiftedAdaptedSubmodule
  simp only [map_zero, Nat.zero_add, F.one_eq_top, Submodule.mem_top]

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AdaptedTranslation
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial
open scoped BigOperators

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem adapted_translate (w : σ → ℕ) (hw : ∀ i, 0 < w i) (h : σ → ℚ)
    {p : VectorPolynomial σ ℚ L} (hp : F.Adapted w p) : F.Adapted w (translate h p) := by
  apply (F.adapted_iff_coefficients w _).mpr
  intro α
  rw [coefficients_translate]
  apply Submodule.sum_mem
  intro β hβ
  by_cases hc : (polynomialTranslate h (MvPolynomial.monomial β 1)).coeff α = 0
  · rw [hc, zero_smul]
    exact Submodule.zero_mem _
  · apply Submodule.smul_mem
    apply F.antitone _ ((F.adapted_iff_coefficients w p).mp hp β)
    exact (polynomialTranslate_monomial_bounds h w hw β).1 (MvPolynomial.mem_support_iff.mpr hc)

theorem translate_sub_coefficient_mem (w : σ → ℕ) (hw : ∀ i, 0 < w i) (h : σ → ℚ)
    {p : VectorPolynomial σ ℚ L} (hp : F.Adapted w p) (α : σ →₀ ℕ) :
    coefficients (translate h p - p) α ∈ F.layer (Finsupp.weight w α + 1) := by
  rw [coefficients_translate_sub]
  apply Submodule.sum_mem
  intro β hβ
  by_cases hc : (polynomialTranslate h (MvPolynomial.monomial β 1) -
      MvPolynomial.monomial β 1).coeff α = 0
  · rw [hc, zero_smul]
    exact Submodule.zero_mem _
  · apply Submodule.smul_mem
    apply F.antitone _ ((F.adapted_iff_coefficients w p).mp hp β)
    exact Nat.succ_le_of_lt ((polynomialTranslate_monomial_bounds h w hw β).2
      (MvPolynomial.mem_support_iff.mpr hc))

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.ShiftedPolynomialIdeals
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (w : σ → ℕ)

theorem shiftedAdaptedSubmodule_antitone : Antitone (F.shiftedAdaptedSubmodule w) := by
  intro i j hij p hp α
  exact F.antitone (Nat.add_le_add_left hij _) (hp α)

noncomputable def shiftedPolynomialIdeal (k : ℕ) : LieIdeal ℚ (F.adaptedLieSubalgebra w) :=
  { (F.shiftedAdaptedSubmodule w k).comap (F.adaptedLieSubalgebra w).incl.toLinearMap with
    lie_mem := by
      intro p q hq
      have hp : p.val ∈ F.shiftedAdaptedSubmodule w 0 := by
        intro α
        simpa only [Nat.add_zero] using p.property α
      change ⁅p.val, q.val⁆ ∈ F.shiftedAdaptedSubmodule w k
      have hq' : q.val ∈ F.shiftedAdaptedSubmodule w k := hq
      simpa only [Nat.zero_add] using F.lie_mem_shiftedAdaptedSubmodule w hp hq' }

@[simp] theorem mem_shiftedPolynomialIdeal (k : ℕ) (p : F.adaptedLieSubalgebra w) :
    p ∈ F.shiftedPolynomialIdeal w k ↔
      ∀ α, coefficients p.val α ∈ F.layer (Finsupp.weight w α + k) := Iff.rfl

theorem shiftedPolynomialIdeal_antitone : Antitone (F.shiftedPolynomialIdeal w) := by
  intro i j hij p hp
  exact F.shiftedAdaptedSubmodule_antitone w hij hp

@[simp] theorem shiftedPolynomialIdeal_one : F.shiftedPolynomialIdeal w 1 = F.shiftedAdaptedIdeal w := by
  rfl

theorem shiftedPolynomialIdeal_lie_mem {i j : ℕ} {p q : F.adaptedLieSubalgebra w}
    (hp : p ∈ F.shiftedPolynomialIdeal w i) (hq : q ∈ F.shiftedPolynomialIdeal w j) :
    ⁅p, q⁆ ∈ F.shiftedPolynomialIdeal w (i + j) :=
  F.lie_mem_shiftedAdaptedSubmodule w hp hq

theorem adaptedConstant_mem_shiftedPolynomialIdeal (k : ℕ) {x : L} (hx : x ∈ F.layer k) :
    F.adaptedConstant w x ∈ F.shiftedPolynomialIdeal w k := by
  apply F.monomial_mem_shiftedAdaptedSubmodule
  simpa only [map_zero, Nat.zero_add] using hx

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.FiniteIndependentKernels
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

universe uA uX uY uZ

theorem dependentProductPMF_finite_bind
    {A : Type uA} [Fintype A] {X : A → Type uX} {Y : A → Type uY}
    [∀ a, Fintype (X a)] [∀ a, MeasurableSpace (X a)] [∀ a, MeasurableSingletonClass (X a)]
    [∀ a, Countable (Y a)] [∀ a, MeasurableSpace (Y a)] [∀ a, MeasurableSingletonClass (Y a)]
    (p : ∀ a, PMF (X a)) (q : ∀ a, X a → PMF (Y a)) :
    (dependentProductPMF p).bind (fun x => dependentProductPMF (fun a => q a (x a))) =
      dependentProductPMF (fun a => (p a).bind (q a)) := by
  classical
  ext y
  simp only [PMF.bind_apply, tsum_fintype, dependentProductPMF_apply,
    ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun a x => p a x * q a x (y a))).symm

theorem dependentProductPMF_eval
    {A : Type uA} [Fintype A] {X : A → Type uX}
    [∀ a, Countable (X a)] [∀ a, MeasurableSpace (X a)] [∀ a, MeasurableSingletonClass (X a)]
    (p : ∀ a, PMF (X a)) (a : A) :
    (dependentProductPMF p).map (fun x => x a) = p a := by
  apply PMF.toMeasure_injective
  rw [← PMF.toMeasure_map (fun x => x a) (dependentProductPMF p) (by fun_prop)]
  simp only [dependentProductPMF, Measure.toPMF_toMeasure]
  exact (measurePreserving_eval (fun a => (p a).toMeasure) a).map_eq

set_option maxHeartbeats 480000 in
theorem pmf_bind_of_finite_independent_coordinates
    {A : Type uA} [Fintype A] {X : A → Type uX} {Y : A → Type uY} {Z : Type uZ}
    [∀ a, Fintype (X a)] [∀ a, MeasurableSpace (X a)] [∀ a, MeasurableSingletonClass (X a)]
    [∀ a, Countable (Y a)] [∀ a, MeasurableSpace (Y a)] [∀ a, MeasurableSingletonClass (Y a)]
    (p : PMF Z) (g : Z → ∀ a, X a) (t : ∀ a, PMF (X a))
    (ht : p.map g = dependentProductPMF t) (q : ∀ a, X a → PMF (Y a)) :
    p.bind (fun z => dependentProductPMF (fun a => q a (g z a))) =
      dependentProductPMF (fun a => p.bind (fun z => q a (g z a))) := by
  have hcoord (a : A) : p.map (fun z => g z a) = t a :=
    by
      change p.map ((fun x : ∀ a, X a => x a) ∘ g) = _
      rw [← PMF.map_comp, ht]
      exact dependentProductPMF_eval t a
  have hlocal (a : A) : p.bind (fun z => q a (g z a)) = (t a).bind (q a) :=
    (PMF.bind_map p (fun z => g z a) (q a)).symm.trans
      (congrArg (fun μ : PMF (X a) => μ.bind (q a)) (hcoord a))
  calc
    _ = (p.map g).bind (fun x => dependentProductPMF (fun a => q a (x a))) :=
      (PMF.bind_map p g (fun x => dependentProductPMF (fun a => q a (x a)))).symm
    _ = (dependentProductPMF t).bind (fun x => dependentProductPMF (fun a => q a (x a))) :=
      congrArg (fun μ : PMF (∀ a, X a) => μ.bind
        (fun x => dependentProductPMF (fun a => q a (x a)))) ht
    _ = dependentProductPMF (fun a => (t a).bind (q a)) := dependentProductPMF_finite_bind t q
    _ = _ := congrArg (fun μ : ∀ a, PMF (Y a) => dependentProductPMF μ)
      (funext (fun a => (hlocal a).symm))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteDependentPMFBind
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem pmf_bind_pair_apply {X Y : Type*} (p : PMF X) (q : PMF Y) (z : X × Y) :
    (p.bind (fun x => q.map (fun y => (x, y)))) z = p z.1 * q z.2 := by
  rw [PMF.bind_apply, tsum_eq_single z.1]
  · congr 1
    exact pmf_map_injective_at q (fun y => (z.1, y))
      (fun _ _ h => congrArg Prod.snd h) z.2
  · intro x hx
    have hr : z ∉ Set.range (fun y => (x, y)) := by
      rintro ⟨y, he⟩
      exact hx (congrArg Prod.fst he)
    rw [pmf_map_zero_off_range _ _ _ hr, mul_zero]

theorem dependentProductPMF_pair {B : Type*} [Fintype B] {X Y : B → Type*}
    [∀ b, Countable (X b)] [∀ b, Countable (Y b)]
    [∀ b, MeasurableSpace (X b)] [∀ b, MeasurableSpace (Y b)]
    [∀ b, MeasurableSingletonClass (X b)] [∀ b, MeasurableSingletonClass (Y b)]
    (p : ∀ b, PMF (X b)) (q : ∀ b, PMF (Y b)) :
    (dependentProductPMF p).bind (fun x => (dependentProductPMF q).map
      (fun y b => (x b, y b))) =
      dependentProductPMF (fun b => (p b).bind (fun x => (q b).map (fun y => (x, y)))) := by
  ext z
  have hinj (x : ∀ b, X b) : Function.Injective (fun (y : ∀ b, Y b) b => (x b, y b)) := by
    intro y v h
    funext b
    exact congrArg Prod.snd (congrFun h b)
  rw [PMF.bind_apply, tsum_eq_single (fun b => (z b).1)]
  · have hm := pmf_map_injective_at (dependentProductPMF q)
      (fun (y : ∀ b, Y b) b => ((z b).1, y b)) (hinj (fun b => (z b).1))
      (fun b => (z b).2)
    rw [hm]
    simp only [dependentProductPMF_apply, pmf_bind_pair_apply, Finset.prod_mul_distrib]
  · intro x hx
    have hr : z ∉ Set.range (fun (y : ∀ b, Y b) b => (x b, y b)) := by
      rintro ⟨y, he⟩
      apply hx
      funext b
      exact congrArg Prod.fst (congrFun he b)
    rw [pmf_map_zero_off_range _ _ _ hr, mul_zero]

end Erdos3

end

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

variable {X Y : Type*} [Fintype X] [Fintype Y]

noncomputable def prod (p : FiniteProbabilityWeights X) (q : FiniteProbabilityWeights Y) :
    FiniteProbabilityWeights (X × Y) where
  weight z := p.weight z.1 * q.weight z.2
  nonneg z := mul_nonneg (p.nonneg z.1) (q.nonneg z.2)
  total := by
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, q.total, mul_one, p.total]

theorem complexMean_prod (p : FiniteProbabilityWeights X) (q : FiniteProbabilityWeights Y)
    (F : X × Y → ℂ) :
    (p.prod q).complexMean F = p.complexMean (fun x => q.complexMean (fun y => F (x, y))) := by
  simp only [complexMean, prod, Fintype.sum_prod_type, Complex.ofReal_mul, Finset.mul_sum, mul_assoc]

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators Classical

variable {X : Type*} [Fintype X]

noncomputable def toPMF (p : FiniteProbabilityWeights X) : PMF X :=
  PMF.ofFintype (fun x => ENNReal.ofReal (p.weight x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => p.nonneg x), p.total, ENNReal.ofReal_one])

@[simp] theorem toPMF_apply (p : FiniteProbabilityWeights X) (x : X) :
    p.toPMF x = ENNReal.ofReal (p.weight x) := rfl

theorem toPMF_toReal (p : FiniteProbabilityWeights X) (x : X) :
    (p.toPMF x).toReal = p.weight x := by
  rw [toPMF_apply, ENNReal.toReal_ofReal (p.nonneg x)]

theorem toPMF_bind_apply {Y : Type*} (p : FiniteProbabilityWeights X)
    (q : X → PMF Y) (y : Y) :
    (p.toPMF.bind q) y = ∑ x, ENNReal.ofReal (p.weight x) * q x y := by
  rw [PMF.bind_apply, tsum_fintype]
  simp only [toPMF_apply]

theorem toPMF_bind_toReal {Y : Type*} (p : FiniteProbabilityWeights X)
    (q : X → PMF Y) (y : Y) :
    ((p.toPMF.bind q) y).toReal = p.mean (fun x => (q x y).toReal) := by
  rw [toPMF_bind_apply, ENNReal.toReal_sum (fun x _ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((q x).apply_ne_top y))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (p.nonneg _), mean]

theorem toPMF_pi {J : Type*} [Fintype J] {Ω : J → Type*} [∀ j, Fintype (Ω j)]
    [∀ j, MeasurableSpace (Ω j)] [∀ j, MeasurableSingletonClass (Ω j)]
    (p : ∀ j, FiniteProbabilityWeights (Ω j)) :
    (pi p).toPMF = Erdos3.dependentProductPMF (fun j => (p j).toPMF) := by
  ext x
  rw [toPMF_apply, Erdos3.dependentProductPMF_apply]
  change ENNReal.ofReal (∏ j, (p j).weight (x j)) = ∏ j, ENNReal.ofReal ((p j).weight (x j))
  exact ENNReal.ofReal_prod_of_nonneg (fun j _ => (p j).nonneg (x j))

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3.FiniteProbabilityWeights
open scoped BigOperators Classical

noncomputable def ofPMF {X : Type*} [Fintype X] (p : PMF X) :
    FiniteProbabilityWeights X where
  weight x := (p x).toReal
  nonneg _ := ENNReal.toReal_nonneg
  total := by
    have ht : ∑ x, p x = 1 := by simpa only [tsum_fintype] using p.tsum_coe
    rw [← ENNReal.toReal_sum (fun x _ => p.apply_ne_top x), ht, ENNReal.toReal_one]

@[simp] theorem ofPMF_weight {X : Type*} [Fintype X] (p : PMF X) (x : X) :
    (ofPMF p).weight x = (p x).toReal := rfl

theorem pi_uniform_weight {J : Type*} [Fintype J] [DecidableEq J]
    {Ω : J → Type*} [∀ j, Fintype (Ω j)] [∀ j, Nonempty (Ω j)]
    (x : ∀ j, Ω j) :
    (pi (fun j => uniform (Ω j))).weight x = (uniform (∀ j, Ω j)).weight x := by
  simp [pi, uniform, Fintype.card_pi, Nat.cast_prod, Finset.prod_inv_distrib]

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3.FiniteProbabilityWeights

theorem toPMF_prod {X Y : Type*} [Fintype X] [Fintype Y]
    (p : FiniteProbabilityWeights X) (q : FiniteProbabilityWeights Y) :
    (p.prod q).toPMF = p.toPMF.bind (fun x => q.toPMF.map (fun y => (x, y))) := by
  ext z
  rw [Erdos3.pmf_bind_pair_apply]
  change ENNReal.ofReal (p.weight z.1 * q.weight z.2) =
    ENNReal.ofReal (p.weight z.1) * ENNReal.ofReal (q.weight z.2)
  exact ENNReal.ofReal_mul (p.nonneg z.1)

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

theorem positiveWeights_pi_total {D : Type*} [Fintype D] [DecidableEq D]
    {X : D → Type*} [∀ d, Fintype (X d)] (w : ∀ d, X d → ℝ) :
    (∑ x : ∀ d, X d, ∏ d, w d (x d)) = ∏ d, ∑ x, w d x :=
  (Fintype.prod_sum w).symm

theorem ofPositiveWeights_pi {D : Type*} [Fintype D] [DecidableEq D]
    {X : D → Type*} [∀ d, Fintype (X d)] (w : ∀ d, X d → ℝ)
    (hw : ∀ d x, 0 ≤ w d x) (hmass : ∀ d, 0 < ∑ x, w d x) :
    ofPositiveWeights (fun x : ∀ d, X d => ∏ d, w d (x d))
      (fun x => Finset.prod_nonneg (fun d _ => hw d (x d)))
      (by rw [positiveWeights_pi_total]; exact Finset.prod_pos (fun d _ => hmass d)) =
      pi (fun d => ofPositiveWeights (w d) (hw d) (hmass d)) := by
  apply eq_of_weight_eq
  intro x
  change (∏ d, w d (x d)) / (∑ y : ∀ d, X d, ∏ d, w d (y d)) =
    ∏ d, w d (x d) / ∑ y, w d y
  rw [positiveWeights_pi_total, Finset.prod_div_distrib]

theorem positiveWeights_prod_total {X Y : Type*} [Fintype X] [Fintype Y]
    (w : X → ℝ) (v : Y → ℝ) :
    (∑ x : X × Y, w x.1 * v x.2) = (∑ x, w x) * ∑ y, v y := by
  simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]

theorem ofPositiveWeights_prod {X Y : Type*} [Fintype X] [Fintype Y]
    (w : X → ℝ) (v : Y → ℝ) (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y)
    (hmass : 0 < ∑ x, w x) (hvmass : 0 < ∑ y, v y) :
    ofPositiveWeights (fun x : X × Y => w x.1 * v x.2)
      (fun x => mul_nonneg (hw x.1) (hv x.2))
      (by rw [positiveWeights_prod_total]; exact mul_pos hmass hvmass) =
      (ofPositiveWeights w hw hmass).prod (ofPositiveWeights v hv hvmass) := by
  apply eq_of_weight_eq
  intro x
  change (w x.1 * v x.2) / (∑ y : X × Y, w y.1 * v y.2) =
    (w x.1 / ∑ y, w y) * (v x.2 / ∑ y, v y)
  rw [positiveWeights_prod_total, div_mul_div_comm]

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3

open scoped BigOperators Classical

namespace FiniteProbabilityWeights

noncomputable def ofSupportedPMF {X : Type*} (p : PMF X) (T : Finset X)
    (hT : ∀ x ∉ T, (p x).toReal = 0) : FiniteProbabilityWeights T where
  weight x := (p x.val).toReal
  nonneg _ := ENNReal.toReal_nonneg
  total := by
    calc
      _ = ∑ x ∈ T, (p x).toReal := Finset.sum_coe_sort T _
      _ = ∑' x, (p x).toReal := (hasSum_sum_of_ne_finset_zero hT).tsum_eq.symm
      _ = (∑' x, p x).toReal := (ENNReal.tsum_toReal_eq (fun x => p.apply_ne_top x)).symm
      _ = 1 := by rw [p.tsum_coe, ENNReal.toReal_one]

@[simp] theorem ofSupportedPMF_weight {X : Type*} (p : PMF X) (T : Finset X)
    (hT : ∀ x ∉ T, (p x).toReal = 0) (x : T) :
    (ofSupportedPMF p T hT).weight x = (p x.val).toReal := rfl

theorem ofSupportedPMF_map_mean {X Y : Type*} [Fintype Y]
    (p : PMF X) (T : Finset X) (hT : ∀ x ∉ T, (p x).toReal = 0)
    (f : X → Y) (g : Y → ℝ) :
    (ofSupportedPMF p T hT).mean (fun x => g (f x.val)) =
      (ofPMF (p.map f)).mean g := by
  have hmap (y : Y) : (p.map f y).toReal =
      ∑ x : T, (p x.val).toReal * (if f x.val = y then 1 else 0) := by
    rw [pmf_map_toReal_indicator,
      Finset.sum_coe_sort T (fun x => (p x).toReal * (if f x = y then 1 else 0))]
    exact (hasSum_sum_of_ne_finset_zero (fun x hx => by rw [hT x hx, zero_mul])).tsum_eq
  symm
  simp only [mean, ofPMF_weight, ofSupportedPMF_weight, hmap, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp

theorem ofSupportedPMF_map_complexMean {X Y : Type*} [Fintype Y]
    (p : PMF X) (T : Finset X) (hT : ∀ x ∉ T, (p x).toReal = 0)
    (f : X → Y) (g : Y → ℂ) :
    (ofSupportedPMF p T hT).complexMean (fun x => g (f x.val)) =
      (ofPMF (p.map f)).complexMean g := by
  apply Complex.ext
  · rw [complexMean_re, complexMean_re]
    exact ofSupportedPMF_map_mean p T hT f (fun y => (g y).re)
  · simpa [complexMean, mean, Complex.mul_im] using
      ofSupportedPMF_map_mean p T hT f (fun y => (g y).im)

theorem ofSupportedPMF_map_event {X Y : Type*} [Fintype Y]
    (p : PMF X) (T : Finset X) (hT : ∀ x ∉ T, (p x).toReal = 0)
    (f : X → Y) (E : Y → Prop) :
    (ofSupportedPMF p T hT).eventProbability (fun x => E (f x.val)) =
      (ofPMF (p.map f)).eventProbability E :=
  ofSupportedPMF_map_mean p T hT f (fun y => if E y then 1 else 0)

end FiniteProbabilityWeights

noncomputable def shiftedSmoothProductFiniteWeights {I : Type*} [Fintype I]
    (a S : I → ℝ) (hS : ∀ i, 0 < S i) (hZ : 0 < shiftedSmoothProductMass a S) :
    FiniteProbabilityWeights (rectangularWeightIndices a S 1) :=
  FiniteProbabilityWeights.ofSupportedPMF (shiftedSmoothProductPMF a S hS hZ)
    (rectangularWeightIndices a S 1) (shiftedSmoothProductPMF_toReal_zero_off a S hS hZ)

@[simp] theorem shiftedSmoothProductFiniteWeights_weight {I : Type*} [Fintype I]
    (a S : I → ℝ) (hS : ∀ i, 0 < S i) (hZ : 0 < shiftedSmoothProductMass a S)
    (x : rectangularWeightIndices a S 1) :
    (shiftedSmoothProductFiniteWeights a S hS hZ).weight x =
      (shiftedSmoothProductPMF a S hS hZ x.val).toReal := rfl

theorem shiftedSmoothProductFiniteWeights_map_event {I Y : Type*} [Fintype I] [Fintype Y]
    (a S : I → ℝ) (hS : ∀ i, 0 < S i) (hZ : 0 < shiftedSmoothProductMass a S)
    (f : (I → ℤ) → Y) (E : Y → Prop) :
    (shiftedSmoothProductFiniteWeights a S hS hZ).eventProbability (fun x => E (f x.val)) =
      (FiniteProbabilityWeights.ofPMF ((shiftedSmoothProductPMF a S hS hZ).map f)).eventProbability E :=
  FiniteProbabilityWeights.ofSupportedPMF_map_event _ _ _ f E

theorem shiftedSmoothProductFiniteWeights_map_complexMean
    {I Y : Type*} [Fintype I] [Fintype Y]
    (a S : I → ℝ) (hS : ∀ i, 0 < S i) (hZ : 0 < shiftedSmoothProductMass a S)
    (f : (I → ℤ) → Y) (g : Y → ℂ) :
    (shiftedSmoothProductFiniteWeights a S hS hZ).complexMean (fun x => g (f x.val)) =
      (FiniteProbabilityWeights.ofPMF ((shiftedSmoothProductPMF a S hS hZ).map f)).complexMean g :=
  FiniteProbabilityWeights.ofSupportedPMF_map_complexMean _ _ _ f g

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem dependentProductPMF_bind_finite {A : Type*} [Fintype A]
    {X Y : A → Type*} [∀ a, Fintype (X a)]
    [∀ a, MeasurableSpace (X a)] [∀ a, MeasurableSingletonClass (X a)]
    [∀ a, Countable (Y a)] [∀ a, MeasurableSpace (Y a)]
    [∀ a, MeasurableSingletonClass (Y a)]
    (p : ∀ a, PMF (X a)) (q : ∀ a, X a → PMF (Y a)) :
    (dependentProductPMF p).bind (fun x => dependentProductPMF (fun a => q a (x a))) =
      dependentProductPMF (fun a => (p a).bind (q a)) :=
  dependentProductPMF_finite_bind p q

theorem FiniteProbabilityWeights.mean_prod_point_mass
    {X A : Type*} [Fintype X] [Fintype A] {Y : A → Type*}
    [∀ a, Countable (Y a)] [∀ a, MeasurableSpace (Y a)]
    [∀ a, MeasurableSingletonClass (Y a)]
    (p : FiniteProbabilityWeights X) (q : X → ∀ a, PMF (Y a))
    (hjoint : p.toPMF.bind (fun x => dependentProductPMF (q x)) =
      dependentProductPMF (fun a => p.toPMF.bind (fun x => q x a)))
    (K : A → ℝ) (z : ∀ a, Y a) :
    p.mean (fun x => ∏ a, K a * (q x a (z a)).toReal) =
      ∏ a, K a * ((p.toPMF.bind (fun x => q x a)) (z a)).toReal := by
  calc
    _ = (∏ a, K a) * p.mean (fun x => (dependentProductPMF (q x) z).toReal) := by
      simp only [FiniteProbabilityWeights.mean, dependentProductPMF_apply,
        ENNReal.toReal_prod, Finset.prod_mul_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by
      rw [← p.toPMF_bind_toReal, hjoint, dependentProductPMF_scaled]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.PMFPointMassMixture
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem pmf_toReal_hasSum {X : Type*} (p : PMF X) :
    HasSum (fun x => (p x).toReal) 1 := by
  have hs : Summable (fun x => (p x).toReal) :=
    ENNReal.summable_toReal (by rw [p.tsum_coe]; exact ENNReal.one_ne_top)
  have ht : (∑' x, (p x).toReal) = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun x => p.apply_ne_top x), p.tsum_coe, ENNReal.toReal_one]
  simpa only [ht] using hs.hasSum

theorem pmf_complex_average_summable {X : Type*} (p : PMF X)
    (f : X → ℂ) {B : ℝ} (hf : ∀ x, ‖f x‖ ≤ B) :
    Summable (fun x => ((p x).toReal : ℂ) * f x) := by
  apply ((pmf_toReal_hasSum p).summable.mul_right B).of_norm_bounded
  intro x
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (hf x) ENNReal.toReal_nonneg

theorem pmf_complex_average_error {X : Type*} (p : PMF X)
    (f g : X → ℂ) {Bf Bg ε : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ Bf) (hg : ∀ x, ‖g x‖ ≤ Bg)
    (he : ∀ x, ‖f x - g x‖ ≤ ε) :
    ‖(∑' x, ((p x).toReal : ℂ) * f x) -
      ∑' x, ((p x).toReal : ℂ) * g x‖ ≤ ε := by
  rw [← (pmf_complex_average_summable p f hf).tsum_sub
    (pmf_complex_average_summable p g hg)]
  have hw : HasSum (fun x => (p x).toReal * ε) ε := by
    simpa only [one_mul] using (pmf_toReal_hasSum p).mul_right ε
  apply tsum_of_norm_bounded hw
  intro x
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (he x) ENNReal.toReal_nonneg

theorem pmf_bind_toReal {X Y : Type*} (p : PMF X) (q : X → PMF Y) (y : Y) :
    ((p.bind q) y).toReal = ∑' x, (p x).toReal * (q x y).toReal := by
  rw [PMF.bind_apply, ENNReal.tsum_toReal_eq
    (fun x => ENNReal.mul_ne_top (p.apply_ne_top x) ((q x).apply_ne_top y))]
  simp only [ENNReal.toReal_mul]

theorem pmf_bind_scaled_complex_average {X Y : Type*}
    (p : PMF X) (q : X → PMF Y) (C : ℝ) (y : Y) :
    (∑' x, ((p x).toReal : ℂ) * ((C * (q x y).toReal : ℝ) : ℂ)) =
      ((C * ((p.bind q) y).toReal : ℝ) : ℂ) := by
  simp only [pmf_bind_toReal, Complex.ofReal_mul, Complex.ofReal_tsum]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro x
  ring

theorem pmf_bind_point_error {X Y : Type*} (p : PMF X) (q : X → PMF Y)
    (a : X → ℂ) {C ε : ℝ} (hC : 0 ≤ C) (y : Y)
    (he : ∀ x, ‖((C * (q x y).toReal : ℝ) : ℂ) - a x‖ ≤ ε) :
    ‖((C * ((p.bind q) y).toReal : ℝ) : ℂ) -
      ∑' x, ((p x).toReal : ℂ) * a x‖ ≤ ε := by
  let f (x : X) : ℂ := ((C * (q x y).toReal : ℝ) : ℂ)
  have hf (x : X) : ‖f x‖ ≤ C := by
    have hp : (q x y).toReal ≤ 1 := by
      simpa only [ENNReal.toReal_one] using
        ENNReal.toReal_mono ENNReal.one_ne_top ((q x).coe_le_one y)
    change ‖((C * (q x y).toReal : ℝ) : ℂ)‖ ≤ C
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hC ENNReal.toReal_nonneg)]
    exact (mul_le_mul_of_nonneg_left hp hC).trans_eq (mul_one C)
  have ha (x : X) : ‖a x‖ ≤ C + ε := by
    calc
      ‖a x‖ = ‖(a x - f x) + f x‖ := by rw [sub_add_cancel]
      _ ≤ ‖a x - f x‖ + ‖f x‖ := norm_add_le _ _
      _ ≤ ε + C := add_le_add (by simpa only [norm_sub_rev] using he x) (hf x)
      _ = C + ε := add_comm _ _
  have h := pmf_complex_average_error p f a hf ha he
  change ‖(∑' x, ((p x).toReal : ℂ) * ((C * (q x y).toReal : ℝ) : ℂ)) -
    ∑' x, ((p x).toReal : ℂ) * a x‖ ≤ ε at h
  rw [pmf_bind_scaled_complex_average] at h
  exact h

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

theorem pmf_bind_measure_eq_sum {X Y : Type*} [MeasurableSpace Y]
    (p : PMF X) (q : X → PMF Y) :
    (p.bind q).toMeasure = Measure.sum (fun x => (p x) • (q x).toMeasure) := by
  ext s hs
  rw [PMF.toMeasure_bind_apply _ _ _ hs, Measure.sum_apply _ hs]
  apply tsum_congr
  intro x
  rw [Measure.smul_apply, smul_eq_mul]

theorem pmf_bind_integral_tsum {X Y E : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p : PMF X) (q : X → PMF Y) (f : Y → E)
    (hf : Integrable f (p.bind q).toMeasure) :
    (∫ y, f y ∂(p.bind q).toMeasure) = ∑' x, (p x).toReal • ∫ y, f y ∂(q x).toMeasure := by
  rw [pmf_bind_measure_eq_sum] at hf ⊢
  rw [integral_sum_measure hf]
  simp only [integral_smul_measure]

theorem pmf_integral_bind {X Y E : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p : PMF X) (q : X → PMF Y) (f : Y → E)
    (hf : Integrable f (p.bind q).toMeasure)
    (hi : Integrable (fun x => ∫ y, f y ∂(q x).toMeasure) p.toMeasure) :
    (∫ y, f y ∂(p.bind q).toMeasure) =
      ∫ x, ∫ y, f y ∂(q x).toMeasure ∂p.toMeasure :=
  (pmf_bind_integral_tsum p q f hf).trans (p.integral_eq_tsum _ hi).symm

theorem FiniteProbabilityWeights.integral_bind_real {X Y : Type*}
    [Fintype X] [MeasurableSpace Y]
    (p : FiniteProbabilityWeights X) (q : X → PMF Y) (f : Y → ℝ)
    (hf : Integrable f (p.toPMF.bind q).toMeasure) :
    (∫ y, f y ∂(p.toPMF.bind q).toMeasure) =
      p.mean (fun x => ∫ y, f y ∂(q x).toMeasure) := by
  rw [pmf_bind_integral_tsum p.toPMF q f hf, tsum_fintype]
  simp only [FiniteProbabilityWeights.toPMF_toReal, smul_eq_mul, FiniteProbabilityWeights.mean]

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

variable {X Y : Type*} [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]

theorem pmf_bind_toReal_integral (p : PMF X) (q : X → PMF Y) (z : Y) :
    ((p.bind q) z).toReal = ∫ x, (q x z).toReal ∂p.toMeasure := by
  have hb (x : X) : (q x z).toReal ≤ 1 := by
    simpa only [ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top ((q x).coe_le_one z)
  have hi : Integrable (fun x => (q x z).toReal) p.toMeasure := by
    apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
    exact ae_of_all _ (fun x => by
      simpa only [Real.norm_of_nonneg ENNReal.toReal_nonneg] using hb x)
  rw [pmf_bind_toReal, p.integral_eq_tsum _ hi]
  simp only [smul_eq_mul]

theorem pmf_bind_point_approximation_error (p : PMF X) (q : X → PMF Y)
    (z : Y) (approx : X → ℂ) {K ε : ℝ} (hK : 0 ≤ K)
    (herr : ∀ x, ‖((K * (q x z).toReal : ℝ) : ℂ) - approx x‖ ≤ ε) :
    ‖((K * ((p.bind q) z).toReal : ℝ) : ℂ) - ∫ x, approx x ∂p.toMeasure‖ ≤ ε := by
  let f (x : X) : ℂ := (K * (q x z).toReal : ℝ)
  have hf (x : X) : ‖f x‖ ≤ K := by
    have hb : (q x z).toReal ≤ 1 := by
      simpa only [ENNReal.toReal_one] using
        ENNReal.toReal_mono ENNReal.one_ne_top ((q x).coe_le_one z)
    change ‖((K * (q x z).toReal : ℝ) : ℂ)‖ ≤ K
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hK ENNReal.toReal_nonneg)]
    exact mul_le_of_le_one_right hK hb
  have ha (x : X) : ‖approx x‖ ≤ ε + K := by
    calc
      _ = ‖(approx x - f x) + f x‖ := by rw [sub_add_cancel]
      _ ≤ ‖approx x - f x‖ + ‖f x‖ := norm_add_le _ _
      _ ≤ ε + K := add_le_add (by simpa only [norm_sub_rev] using herr x) (hf x)
  have hai : Integrable approx p.toMeasure :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (ε + K) (ae_of_all _ ha)
  rw [p.integral_eq_tsum approx hai]
  simpa only [Complex.real_smul] using pmf_bind_point_error p q approx hK z herr

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.MultilinearBoxInverse
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Classical

def stridedMatrixPoint {H I : Type*} {N : I → ℕ}
    (b : H → I → ℝ) (s : I → ℕ) (x : H → ∀ k, Fin (N k)) : H → I → ℝ :=
  fun i k => b i k + (s k : ℝ) * ((x i k).val : ℝ)

noncomputable def stridedMatrixSliceBase {H I : Type*} [DecidableEq I] {N : I → ℕ}
    (b : H → I → ℝ) (s : I → ℕ) (x : H → ∀ k, Fin (N k)) (j : H → I) : H → I → ℝ :=
  fun i => Function.update (stridedMatrixPoint b s x i) (j i) (b i (j i))

theorem stridedMatrixPoint_update {H I : Type*} [DecidableEq I] {N : I → ℕ}
    (b : H → I → ℝ) (s : I → ℕ) (y : H → ∀ k, Fin (N k)) (j : H → I)
    (x : ∀ i, Fin (N (j i))) :
    stridedMatrixPoint b s (fun i => Function.update (y i) (j i) (x i)) =
      fun i => stridedMatrixSliceBase b s y j i +
        ((s (j i) : ℝ) * ((x i).val : ℝ)) • Pi.single (j i) (1 : ℝ) := by
  funext i k
  by_cases hk : k = j i
  · subst k
    simp [stridedMatrixPoint, stridedMatrixSliceBase]
  · simp [stridedMatrixPoint, stridedMatrixSliceBase, hk]

end Erdos3

end

section

namespace Erdos3

open CircleFourier
open scoped BigOperators Classical

theorem multilinear_box_biased_slice {I : Type*} [Fintype I] [DecidableEq I] {h : ℕ}
    (F : MultilinearMap (RingHom.id ℝ) (fun _ : Fin h => I → ℝ) ℝ)
    (N s : I → ℕ) (hN : ∀ k, 0 < N k) (b : Fin h → I → ℝ)
    (j : Fin h → I) {ζ : ℝ}
    (hbias : ζ ≤ ‖𝔼 x : Fin h → ∀ k, Fin (N k),
      character ((F (stridedMatrixPoint b s x) : ℝ) : CircleFourier.Circle)‖) :
    ∃ c : Fin h → I → ℝ, ζ ≤ ‖𝔼 x : ∀ i, Fin (N (j i)),
      character ((F (fun i => c i + ((s (j i) : ℝ) * ((x i).val : ℝ)) •
        Pi.single (j i) (1 : ℝ)) : ℝ) : CircleFourier.Circle)‖ := by
  let : ∀ k, Nonempty (Fin (N k)) := fun k => ⟨⟨0, hN k⟩⟩
  obtain ⟨y, hy⟩ := exists_biased_matrix_coordinate_slice (H := Fin h) (I := I)
    (fun k => Fin (N k)) j
    (fun x : Fin h → ∀ k, Fin (N k) =>
      character ((F (stridedMatrixPoint b s x) : ℝ) : CircleFourier.Circle))
    (δ := ζ) hbias
  refine ⟨stridedMatrixSliceBase b s y j, ?_⟩
  have he : (𝔼 x : ∀ i, Fin (N (j i)),
      character ((F (stridedMatrixPoint b s (fun i => Function.update (y i) (j i) (x i))) : ℝ) :
        CircleFourier.Circle)) =
      𝔼 x : ∀ i, Fin (N (j i)),
        character ((F (fun i => stridedMatrixSliceBase b s y j i +
          ((s (j i) : ℝ) * ((x i).val : ℝ)) • Pi.single (j i) (1 : ℝ)) : ℝ) :
            CircleFourier.Circle) := by
    apply Finset.expect_congr rfl
    intro x _
    exact congrArg (fun v : Fin h → I → ℝ => character ((F v : ℝ) : CircleFourier.Circle))
      (stridedMatrixPoint_update b s y j x)
  exact hy.trans_eq (congrArg norm he)

end Erdos3

end

section

namespace Erdos3

open CircleFourier
open scoped BigOperators Classical

theorem multilinear_box_coordinate_approximation {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (F : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (n + 1) => I → ℝ) ℝ)
    (N s : I → ℕ) (hs : ∀ k, 0 < s k) (b : Fin (n + 1) → I → ℝ)
    {ζ : ℝ} (hζ : 0 < ζ) (hN : ∀ k, multiaffineBiasBudget n ζ ≤ N k)
    (hbias : ζ ≤ ‖𝔼 x : Fin (n + 1) → ∀ k, Fin (N k),
      character ((F (stridedMatrixPoint b s x) : ℝ) : CircleFourier.Circle)‖)
    (j : Fin (n + 1) → I) :
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ multiaffineBiasBudget n ζ * ∏ i, (s (j i) : ℝ) ∧
      ∃ m : ℤ, |F (fun i => Pi.single (j i) (1 : ℝ)) - (m : ℝ) / D| ≤
        multiaffineBiasBudget n ζ / ∏ i, ((s (j i) : ℝ) * (N (j i) : ℝ)) := by
  have hNp (k : I) : 0 < N k := by
    exact_mod_cast (multiaffineBiasBudget_pos n hζ).trans_le (hN k)
  obtain ⟨c, hc⟩ := multilinear_box_biased_slice F N s hNp b j hbias
  apply multilinear_slice_bias_approximation F c
    (fun i => Pi.single (j i) (1 : ℝ)) (fun i => N (j i)) (fun i => s (j i))
    (fun i => hs (j i)) (fun _ => 0) hζ (fun i => hN (j i))
  simpa only [zero_add] using hc

theorem paired_multilinear_box_coordinate_approximation {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (F : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (n + 1) => I → ℝ) ℝ)
    (N s : I → ℕ) (hs : ∀ k, 0 < s k) {ζ : ℝ} (hζ : 0 < ζ)
    (hN : ∀ k, multiaffineBiasBudget n ζ ≤ N k)
    (hbias : ζ ≤ ‖𝔼 x : Fin (n + 1) → ∀ k, Fin (N k),
      𝔼 y : Fin (n + 1) → ∀ k, Fin (N k),
        character ((F (fun i k => (s k : ℝ) * ((x i k).val : ℝ) -
          (s k : ℝ) * ((y i k).val : ℝ)) : ℝ) : CircleFourier.Circle)‖)
    (j : Fin (n + 1) → I) :
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ multiaffineBiasBudget n ζ * ∏ i, (s (j i) : ℝ) ∧
      ∃ m : ℤ, |F (fun i => Pi.single (j i) (1 : ℝ)) - (m : ℝ) / D| ≤
        multiaffineBiasBudget n ζ / ∏ i, ((s (j i) : ℝ) * (N (j i) : ℝ)) := by
  have hNp (k : I) : 0 < N k := by
    exact_mod_cast (multiaffineBiasBudget_pos n hζ).trans_le (hN k)
  let : ∀ k, Nonempty (Fin (N k)) := fun k => ⟨⟨0, hNp k⟩⟩
  rw [Finset.expect_comm] at hbias
  obtain ⟨y, hy⟩ := exists_biased_finite_slice
    (fun y x : Fin (n + 1) → ∀ k, Fin (N k) =>
      character ((F (fun i k => (s k : ℝ) * ((x i k).val : ℝ) -
        (s k : ℝ) * ((y i k).val : ℝ)) : ℝ) : CircleFourier.Circle)) hbias
  let b : Fin (n + 1) → I → ℝ := fun i k => -((s k : ℝ) * ((y i k).val : ℝ))
  have he (x : Fin (n + 1) → ∀ k, Fin (N k)) :
      stridedMatrixPoint b s x = fun i k => (s k : ℝ) * ((x i k).val : ℝ) -
        (s k : ℝ) * ((y i k).val : ℝ) := by
    funext i k
    dsimp [stridedMatrixPoint, b]
    ring
  apply multilinear_box_coordinate_approximation F N s hs b hζ hN _ j
  simpa only [he] using hy

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.CanonicalRankCompatibility
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

theorem eq_of_layer_eq {F G : NilpotentLieFiltration L s} (h : F.layer = G.layer) : F = G := by
  cases F
  cases G
  cases h
  rfl

variable (F : NilpotentLieFiltration L s)

theorem canonicalDegreeRank_associatedDegree_eq : F.canonicalDegreeRank.associatedDegree = F :=
  eq_of_layer_eq (funext F.canonicalDegreeRank_associatedDegree_layer)

theorem canonicalDegreeRank_subgroup (d i : ℕ) :
    F.canonicalDegreeRank.subgroup d i = F.rankSubgroup d i := by
  ext x
  rfl

noncomputable def orbitEquivOfEq {G : NilpotentLieFiltration L s} (h : F = G)
    {σ : Type*} (w : σ → ℕ) : F.PolynomialOrbit w ≃* G.PolynomialOrbit w := by
  subst G
  exact MulEquiv.refl _

theorem orbitEquivOfEq_eval {G : NilpotentLieFiltration L s} (h : F = G)
    {σ : Type*} (w : σ → ℕ) (g : F.PolynomialOrbit w) (x : σ → ℤ) :
    G.polynomialOrbitEval w x (F.orbitEquivOfEq h w g) = F.polynomialOrbitEval w x g := by
  subst G
  rfl

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.SquarefreeTopDegree
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def SquarefreeIndex.full (ι : Type*) [Fintype ι] : SquarefreeIndex ι :=
  ⟨Finsupp.equivFunOnFinite.symm (fun _ => 1), fun _ => le_rfl⟩

theorem SquarefreeIndex.full_apply {ι : Type*} [Fintype ι] (i : ι) :
    (full ι).val i = 1 := rfl

theorem SquarefreeIndex.one_le_iff {ι : Type*} [Fintype ι] (a : SquarefreeIndex ι) :
    (fun _ => 1) ≤ (fun i => a.val i) ↔ a = full ι := by
  constructor
  · intro h
    apply Subtype.ext
    ext i
    exact le_antisymm (a.property i) (h i)
  · rintro rfl
    intro i
    exact le_rfl

theorem SquarefreeIndex.permute_full {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    permute e (full ι) = full κ := by
  apply Subtype.ext
  ext j
  rfl

theorem squarefree_top_monomial {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
    (x : SquarefreePolynomial ι L)
    (hx : x ∈ squarefreeSupportModule (fun a : SquarefreeIndex ι => (fun _ => 1) ≤ fun i => a.val i)) :
    x = squarefreeMonomial (SquarefreeIndex.full ι)
      (squarefreePolynomialEquiv x (SquarefreeIndex.full ι)) := by
  apply squarefreePolynomialEquiv.injective
  ext a
  by_cases ha : SquarefreeIndex.full ι = a
  · subst a
    rw [squarefreePolynomialEquiv_monomial_self]
  · rw [squarefreePolynomialEquiv_monomial_ne _ _ ha]
    exact hx a (fun h => ha ((SquarefreeIndex.one_le_iff a).mp h).symm)

namespace MultidegreeLieFiltration

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)

theorem squarefreeBlockPermute_eq_self_top (e : ι ≃ ι) (he : ∀ i, π (e i) = π i)
    (x : F.SquarefreeAlgebra π) (hx : x ∈ F.squarefreeMultidegreeLayer π (fun _ => 1)) :
    F.squarefreeBlockPermute π e he x = x := by
  apply Subtype.ext
  change squarefreePermute e x.val = x.val
  rw [squarefree_top_monomial x.val hx, squarefreePermute_monomial, SquarefreeIndex.permute_full]

end MultidegreeLieFiltration

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.SmoothIntegerTranslation
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

def smoothAffineSample {K I : Type*} [Fintype K] (t : K → ℤ)
    (z : Option K × I → ℤ) : I → ℤ :=
  fun i => z (none, i) + ∑ k, t k * z (some k, i)

theorem smoothAffineSample_base_injective {K I : Type*} [Fintype K]
    (t : K → ℤ) (tail : K × I → ℤ) :
    Function.Injective (fun base => smoothAffineSample t (baseArrayJoin tail base)) := by
  intro b c h
  funext i
  have hi := congrFun h i
  change b i + (∑ k, t k * tail (k, i)) = c i + (∑ k, t k * tail (k, i)) at hi
  exact add_right_cancel hi

theorem smoothAffineSample_point_cap {K I : Type*} [Fintype K] [Fintype I]
    (a S : Option K × I → ℝ) (hS : ∀ z, 0 < S z) (hZ : 0 < shiftedSmoothProductMass a S)
    (hbase : ∀ i, 8 * (probabilityProfileLipschitz : ℝ) ≤ S (none, i))
    (t : K → ℤ) (y : I → ℤ) :
    ((shiftedSmoothProductPMF a S hS hZ).map (smoothAffineSample t) y).toReal ≤
      ∏ i, 2 / S (none, i) :=
  shiftedSmoothProductPMF_base_cap a S hS hZ (smoothAffineSample t)
    (smoothAffineSample_base_injective t) hbase y

theorem smoothAffineSample_energy {K I : Type*} [Fintype K] [Fintype I]
    (a S : Option K × I → ℝ) (hS : ∀ z, 0 < S z) (hZ : 0 < shiftedSmoothProductMass a S)
    (hbase : ∀ i, 8 * (probabilityProfileLipschitz : ℝ) ≤ S (none, i))
    (t : K → ℤ) (T : Finset (I → ℤ)) (e : (I → ℤ) → ℝ) (he : ∀ y ∉ T, e y = 0) :
    (∑' z, (shiftedSmoothProductPMF a S hS hZ z).toReal * e (smoothAffineSample t z) ^ 2) ≤
      (∏ i, 2 / S (none, i)) * ∑ y ∈ T, e y ^ 2 :=
  pmf_image_energy_of_point_cap (shiftedSmoothProductPMF a S hS hZ)
    (rectangularWeightIndices a S 1) (shiftedSmoothProductPMF_toReal_zero_off a S hS hZ)
    (smoothAffineSample t) T e he (smoothAffineSample_point_cap a S hS hZ hbase t)

theorem smoothAffineSample_energy_of_sum_bound {K I : Type*} [Fintype K] [Fintype I]
    (a S : Option K × I → ℝ) (hS : ∀ z, 0 < S z) (hZ : 0 < shiftedSmoothProductMass a S)
    (hbase : ∀ i, 8 * (probabilityProfileLipschitz : ℝ) ≤ S (none, i))
    (t : K → ℤ) (T : Finset (I → ℤ)) (e : (I → ℤ) → ℝ) (he : ∀ y ∉ T, e y = 0)
    {E : ℝ} (henergy : (∑ y ∈ T, e y ^ 2) ≤ E * T.card) :
    (∑' z, (shiftedSmoothProductPMF a S hS hZ z).toReal * e (smoothAffineSample t z) ^ 2) ≤
      (∏ i, 2 / S (none, i)) * (E * T.card) := by
  exact (smoothAffineSample_energy a S hS hZ hbase t T e he).trans
    (mul_le_mul_of_nonneg_left henergy (Finset.prod_nonneg (fun i _ => div_nonneg (by norm_num) (hS (none, i)).le)))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem smoothAffineSample_variation {J I : Type*} [Fintype J]
    (t u : J → ℤ) (z w : Option J × I → ℤ) (i : I)
    {T V r0 rV rt : ℝ} (hT : 0 ≤ T) (hV : 0 ≤ V)
    (ht : ∀ j, |(t j : ℝ)| ≤ T)
    (hw : ∀ j, |(w (some j, i) : ℝ)| ≤ V)
    (hbase : |(z (none, i) : ℝ) - w (none, i)| ≤ r0)
    (hdir : ∀ j, |(z (some j, i) : ℝ) - w (some j, i)| ≤ rV)
    (hparam : ∀ j, |(t j : ℝ) - u j| ≤ rt) :
    |(smoothAffineSample t z i : ℝ) - smoothAffineSample u w i| ≤
      r0 + (Fintype.card J : ℝ) * (T * rV + V * rt) := by
  have hid : (smoothAffineSample t z i : ℝ) - smoothAffineSample u w i =
      ((z (none, i) : ℝ) - w (none, i)) +
        ∑ j, ((t j : ℝ) * z (some j, i) - (u j : ℝ) * w (some j, i)) := by
    simp only [smoothAffineSample, Int.cast_add, Int.cast_sum, Int.cast_mul, Finset.sum_sub_distrib]
    ring
  have hterm (j : J) : |(t j : ℝ) * z (some j, i) - (u j : ℝ) * w (some j, i)| ≤ T * rV + V * rt := by
    calc
      _ = |(t j : ℝ) * ((z (some j, i) : ℝ) - w (some j, i)) +
          (w (some j, i) : ℝ) * ((t j : ℝ) - u j)| := by congr 1; ring
      _ ≤ |(t j : ℝ) * ((z (some j, i) : ℝ) - w (some j, i))| +
          |(w (some j, i) : ℝ) * ((t j : ℝ) - u j)| := abs_add_le _ _
      _ ≤ T * rV + V * rt := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul (ht j) (hdir j) (abs_nonneg _) hT)
          (mul_le_mul (hw j) (hparam j) (abs_nonneg _) hV)
  rw [hid]
  calc
    _ ≤ |(z (none, i) : ℝ) - w (none, i)| +
        |∑ j, ((t j : ℝ) * z (some j, i) - (u j : ℝ) * w (some j, i))| := abs_add_le _ _
    _ ≤ r0 + ∑ j, |(t j : ℝ) * z (some j, i) - (u j : ℝ) * w (some j, i)| :=
      add_le_add hbase (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ r0 + ∑ _j : J, (T * rV + V * rt) :=
      add_le_add le_rfl (Finset.sum_le_sum (fun j _ => hterm j))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem smoothAffineSample_scaled_variation {J I : Type*} [Fintype J]
    (t u : J → ℤ) (z w : Option J × I → ℤ) (i : I)
    {L H C B delta : ℝ} (hL : 0 < L) (hH : 0 ≤ H) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (ht : ∀ j, |(t j : ℝ)| ≤ C * L)
    (hw : ∀ j, |(w (some j, i) : ℝ)| ≤ B * H / L)
    (hbase : |(z (none, i) : ℝ) - w (none, i)| ≤ delta * H)
    (hdir : ∀ j, |(z (some j, i) : ℝ) - w (some j, i)| ≤ delta * H / L)
    (hparam : ∀ j, |(t j : ℝ) - u j| ≤ delta * L) :
    |(smoothAffineSample t z i : ℝ) - smoothAffineSample u w i| ≤
      delta * H * (1 + (Fintype.card J : ℝ) * (C + B)) := by
  apply (smoothAffineSample_variation t u z w i (by positivity) (by positivity) ht hw hbase hdir hparam).trans_eq
  field_simp

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Matrix

theorem shiftedSmoothRowMass_pos {J I : Type*} [Fintype J] [Fintype I]
    (a S : J × I → ℝ) (hS : ∀ x, 0 < S x) (hZ : 0 < shiftedSmoothProductMass a S) (i : I) :
    0 < shiftedSmoothProductMass (fun j => a (j, i)) (fun j => S (j, i)) := by
  rw [shiftedSmoothProductMass_eq_prod _ _ (fun j => hS (j, i))]
  exact Finset.prod_pos (fun j _ => shiftedSmoothProductMass_coordinate_pos a S hS hZ (j, i))

theorem shiftedSmoothProductPMF_rows {J I : Type*} [Fintype J] [Fintype I]
    (a S : J × I → ℝ) (hS : ∀ x, 0 < S x) (hZ : 0 < shiftedSmoothProductMass a S) :
    (shiftedSmoothProductPMF a S hS hZ).map independentArrayRows =
      independentProductPMF (fun i => shiftedSmoothProductPMF
        (fun j => a (j, i)) (fun j => S (j, i)) (fun j => hS (j, i))
        (shiftedSmoothRowMass_pos a S hS hZ i)) := by
  rw [shiftedSmoothProductPMF_eq_independent, independentProductPMF_rows]
  congr 1
  funext i
  exact (shiftedSmoothProductPMF_eq_independent _ _ _ _).symm

def smoothAffinePairRows {K I : Type*} [Fintype K]
    (t u : K → ℤ) (z : Option K × I → ℤ) : I → Fin 2 → ℤ :=
  fun i => affinePairMatrix t u *ᵥ independentArrayRows z i

theorem smoothAffinePairRows_apply {K I : Type*} [Fintype K]
    (t u : K → ℤ) (z : Option K × I → ℤ) (i : I) :
    smoothAffinePairRows t u z i = ![smoothAffineSample t z i, smoothAffineSample u z i] := by
  rw [smoothAffinePairRows, affinePairMatrix_mulVec]
  rfl

theorem shiftedSmoothAffinePairRows_law {K I : Type*} [Fintype K] [Fintype I]
    (a S : Option K × I → ℝ) (hS : ∀ x, 0 < S x) (hZ : 0 < shiftedSmoothProductMass a S)
    (t u : K → ℤ) :
    (shiftedSmoothProductPMF a S hS hZ).map (smoothAffinePairRows t u) =
      independentProductPMF (fun i =>
        (shiftedSmoothProductPMF (fun j => a (j, i)) (fun j => S (j, i))
          (fun j => hS (j, i)) (shiftedSmoothRowMass_pos a S hS hZ i)).map
            (fun z => affinePairMatrix t u *ᵥ z)) := by
  have h := congrArg (fun p : PMF (I → Option K → ℤ) =>
    p.map (fun rows i => affinePairMatrix t u *ᵥ rows i))
      (shiftedSmoothProductPMF_rows a S hS hZ)
  rw [PMF.map_comp, independentProductPMF_map] at h
  exact h

end Erdos3

end

section

namespace Erdos3

open scoped Matrix

theorem smoothAffinePairRows_congruence {J I : Type*} [Fintype J]
    (t u : J → ℤ) (z : Option J × I → ℤ) (i : I) :
    BohrLattice.Primitive.content (fun j => u j - t j) ∣
      smoothAffinePairRows t u z i 1 - smoothAffinePairRows t u z i 0 := by
  apply (affinePairImage_iff_content_dvd t u _).mp
  exact ⟨independentArrayRows z i, rfl⟩

theorem affinePairPMF_zero_off_congruence {J I : Type*} [Fintype J]
    (p : PMF (Option J × I → ℤ)) (t u : J → ℤ) (v : I → Fin 2 → ℤ)
    (hv : ¬ ∀ i, BohrLattice.Primitive.content (fun j => u j - t j) ∣ v i 1 - v i 0) :
    p.map (smoothAffinePairRows t u) v = 0 := by
  apply pmf_map_zero_off_range
  rintro ⟨z, rfl⟩
  exact hv (smoothAffinePairRows_congruence t u z)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Matrix

theorem shiftedSmoothSampleSum_integer (b : ℤ) (S : ℝ) :
    shiftedSmoothSampleSum (b : ℝ) S = smoothSampleSum S := by
  have h := (Equiv.addRight b).tsum_eq
    (fun k : ℤ => smoothProbabilityProfile (((k : ℝ) - b) / S))
  simpa only [Equiv.coe_addRight, Int.cast_add, add_sub_cancel_right,
    shiftedSmoothSampleSum, smoothSampleSum] using h.symm

theorem shiftedSmoothProductMass_integer_pos {I : Type*} [Fintype I]
    (b : I → ℤ) (S : I → ℝ) (hS : ∀ i, 0 < S i) :
    0 < shiftedSmoothProductMass (fun i => (b i : ℝ)) S := by
  rw [shiftedSmoothProductMass_eq_prod _ _ hS]
  simp_rw [shiftedSmoothSampleSum_integer]
  exact Finset.prod_pos (fun i _ => smoothSampleSum_pos (hS i))

theorem shiftedSmoothCoefficientPMF_integer (b : ℤ) (S : ℝ) (hS : 0 < S)
    (hZ : 0 < shiftedSmoothSampleSum (b : ℝ) S) :
    shiftedSmoothCoefficientPMF (b : ℝ) S hS hZ =
      (smoothCoefficientPMF S hS).map (fun z => z + b) := by
  ext z
  have hmap := pmf_map_injective_at (smoothCoefficientPMF S hS) (fun z => z + b)
    (fun _ _ h => add_right_cancel h) (z - b)
  rw [sub_add_cancel] at hmap
  rw [hmap]
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [shiftedSmoothCoefficientPMF_apply, smoothCoefficientPMF_apply, shiftedSmoothSampleSum_integer]
  simp only [Int.cast_sub]

theorem shiftedSmoothProductPMF_integer {I : Type*} [Fintype I]
    (b : I → ℤ) (S : I → ℝ) (hS : ∀ i, 0 < S i)
    (hZ : 0 < shiftedSmoothProductMass (fun i => (b i : ℝ)) S) :
    shiftedSmoothProductPMF (fun i => (b i : ℝ)) S hS hZ =
      (smoothProductPMF S hS).map (fun z => z + b) := by
  change _ = (smoothProductPMF S hS).map (fun z i => z i + b i)
  rw [shiftedSmoothProductPMF_eq_independent, smoothProductPMF_eq_independent,
    independentProductPMF_map (fun i => smoothCoefficientPMF (S i) (hS i)) (fun i z => z + b i)]
  congr 1
  funext i
  exact shiftedSmoothCoefficientPMF_integer (b i) (S i) (hS i) _

theorem smoothAffinePairRows_add {K I : Type*} [Fintype K]
    (t u : K → ℤ) (z b : Option K × I → ℤ) :
    smoothAffinePairRows t u (z + b) = smoothAffinePairRows t u z + smoothAffinePairRows t u b := by
  funext i
  change affinePairMatrix t u *ᵥ (independentArrayRows z i + independentArrayRows b i) = _
  exact Matrix.mulVec_add _ _ _

theorem shiftedSmoothAffinePairRows_integer {K I : Type*} [Fintype K] [Fintype I]
    (b : Option K × I → ℤ) (S : Option K × I → ℝ) (hS : ∀ i, 0 < S i)
    (hZ : 0 < shiftedSmoothProductMass (fun i => (b i : ℝ)) S) (t u : K → ℤ) :
    (shiftedSmoothProductPMF (fun i => (b i : ℝ)) S hS hZ).map (smoothAffinePairRows t u) =
      ((smoothProductPMF S hS).map (smoothAffinePairRows t u)).map
        (fun v => v + smoothAffinePairRows t u b) := by
  rw [shiftedSmoothProductPMF_integer, PMF.map_comp, PMF.map_comp]
  congr 1
  funext z
  exact smoothAffinePairRows_add t u z b

theorem shiftedSmoothAffinePairRows_integer_apply {K I : Type*} [Fintype K] [Fintype I]
    (b : Option K × I → ℤ) (S : Option K × I → ℝ) (hS : ∀ i, 0 < S i)
    (hZ : 0 < shiftedSmoothProductMass (fun i => (b i : ℝ)) S) (t u : K → ℤ)
    (v : I → Fin 2 → ℤ) :
    ((shiftedSmoothProductPMF (fun i => (b i : ℝ)) S hS hZ).map (smoothAffinePairRows t u)) v =
      ((smoothProductPMF S hS).map (smoothAffinePairRows t u)) (v - smoothAffinePairRows t u b) := by
  rw [shiftedSmoothAffinePairRows_integer]
  have h := pmf_map_injective_at ((smoothProductPMF S hS).map (smoothAffinePairRows t u))
    (fun v => v + smoothAffinePairRows t u b) (fun _ _ h => add_right_cancel h)
    (v - smoothAffinePairRows t u b)
  simpa only [sub_add_cancel] using h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.VectorHomogenization
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators TensorProduct

theorem homogeneous_finset_sum {I A R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    {h : ℕ} (s : Finset A) (p : A → VectorPolynomial I R W)
    (hp : ∀ a ∈ s, Homogeneous h (p a)) : Homogeneous h (∑ a ∈ s, p a) := by
  intro d hd
  simp only [map_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero (fun a ha => hp a ha d hd)

theorem homogeneous_substitute_linear {I K R W : Type*} [CommRing R]
    [AddCommGroup W] [Module R W] {h : ℕ}
    (f : I → MvPolynomial K R) (hf : ∀ i, (f i).IsHomogeneous 1)
    (p : VectorPolynomial I R W) (hp : Homogeneous h p) :
    Homogeneous h (substitute f p) := by
  classical
  rw [← sum_monomial_coefficients p, Finsupp.sum, map_sum]
  apply homogeneous_finset_sum
  intro d hd
  rw [monomial, substitute_tmul]
  apply homogeneous_tmul
  have hm := MvPolynomial.isHomogeneous_monomial (1 : R) (homogeneous_support_degree hp hd)
  simpa only [MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq, Nat.one_mul] using
    hm.eval₂ MvPolynomial.C f (fun r => MvPolynomial.isHomogeneous_C K r) hf

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators TensorProduct

noncomputable def homogenize {I R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    (h : ℕ) : VectorPolynomial I R W →ₗ[R] VectorPolynomial (Option I) R W :=
  (Finsupp.lsum R (fun d => TensorProduct.mk R (MvPolynomial (Option I) R) W
    (homogenizingMonomial h d))).comp coefficients.toLinearMap

theorem homogenize_apply {I R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    (h : ℕ) (p : VectorPolynomial I R W) :
    homogenize h p = ∑ d ∈ (coefficients p).support,
      homogenizingMonomial h d ⊗ₜ[R] coefficients p d := by
  simp only [homogenize, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lsum_apply,
    Finsupp.sum, TensorProduct.mk_apply]

theorem dehomogenize_homogenize {I R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    (h : ℕ) (p : VectorPolynomial I R W) :
    substitute dehomogenizingSubstitution (homogenize h p) = p := by
  rw [homogenize_apply, map_sum]
  simp only [substitute_tmul, homogenizingMonomial_dehomogenize]
  exact sum_monomial_coefficients p

theorem homogenize_homogeneous {I R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    (h : ℕ) (p : VectorPolynomial I R W) (hp : DegreeLE (1 : I → ℕ) h p) :
    Homogeneous h (homogenize h p) := by
  rw [homogenize_apply]
  apply homogeneous_finset_sum
  intro d hd
  have hb : d.degree ≤ h := by
    simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using
      (degreeLE_iff (1 : I → ℕ) h p).mp hp d hd
  exact homogeneous_tmul (homogenizingMonomial_homogeneous h d hb) _

theorem eval_homogenize {I R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    (h : ℕ) (p : VectorPolynomial I R W) (x : I → R) :
    eval (fun i : Option I => i.elim 1 x) (homogenize h p) = eval x p := by
  have he := congrArg (eval x) (dehomogenize_homogenize h p)
  rw [eval_substitute] at he
  convert he using 1
  apply congrArg (fun y => eval y (homogenize h p))
  funext i
  cases i <;> simp [dehomogenizingSubstitution]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.PMFSupportedMean
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem pmf_image_supported_real_mean {X Y : Type*} [DecidableEq Y]
    (p : PMF X) (S : Finset X) (hp : ∀ x ∉ S, (p x).toReal = 0)
    (F : X → Y) (T : Finset Y) (f : Y → ℝ) (hf : ∀ y ∉ T, f y = 0) :
    (∑' x, (p x).toReal * f (F x)) = ∑ y ∈ T, (p.map F y).toReal * f y := by
  let U := T ∪ S.image F
  have hU : ∀ x ∈ S, F x ∈ U :=
    fun x hx => Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  rw [pmf_image_finite_real_mean p S hp F U hU f]
  symm
  apply Finset.sum_subset Finset.subset_union_left
  intro y _ hy
  rw [hf y hy, mul_zero]

theorem pmf_pair_supported_real_mean {X Y Z : Type*} [DecidableEq Y] [DecidableEq Z]
    (p : PMF X) (S : Finset X) (hp : ∀ x ∉ S, (p x).toReal = 0)
    (F : X → Y) (G : X → Z) (T : Finset Y) (U : Finset Z)
    (e : Y → ℝ) (d : Z → ℝ) (he : ∀ y ∉ T, e y = 0) (hd : ∀ z ∉ U, d z = 0) :
    (∑' x, (p x).toReal * (e (F x) * d (G x))) =
      ∑ y ∈ T, ∑ z ∈ U, (p.map (fun x => (F x, G x)) (y, z)).toReal * (e y * d z) := by
  have hoff (yz : Y × Z) (h : yz ∉ T ×ˢ U) : e yz.1 * d yz.2 = 0 := by
    by_cases hy : yz.1 ∈ T
    · have hz : yz.2 ∉ U := fun hz => h (Finset.mem_product.mpr ⟨hy, hz⟩)
      rw [hd _ hz, mul_zero]
    · rw [he _ hy, zero_mul]
  rw [pmf_image_supported_real_mean p S hp (fun x => (F x, G x)) (T ×ˢ U)
    (fun yz => e yz.1 * d yz.2) hoff, Finset.sum_product]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.PrincipalResidueMixture
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def integerMappedCubeTuple {Z X K α : Type*}
    (input : K → Option α → Z ⊕ X) (z : Z → ℤ) (x : X → ℤ) : Finset α → K → ℤ :=
  integerAffineCube (fun k => Sum.elim z x (input k none))
    (fun i k => Sum.elim z x (input k (some i)))

theorem integerMappedCubeTuple_residue {Z X K α : Type*}
    (input : K → Option α → Z ⊕ X) (z : Z → ℤ) (x y : X → ℤ) (m : ℕ)
    (hxy : integerResidueMap X m x = integerResidueMap X m y) (t : Finset α) :
    integerResidueMap K m (integerMappedCubeTuple input z x t) =
      integerResidueMap K m (integerMappedCubeTuple input z y t) := by
  apply integerAffineCube_residue_eq
  · funext k
    change ((Sum.elim z x (input k none) : ℤ) : ZMod m) =
      ((Sum.elim z y (input k none) : ℤ) : ZMod m)
    cases input k none with
    | inl j => rfl
    | inr j => exact congrFun hxy j
  · funext i k
    change ((Sum.elim z x (input k (some i)) : ℤ) : ZMod m) =
      ((Sum.elim z y (input k (some i)) : ℤ) : ZMod m)
    cases input k (some i) with
    | inl j => rfl
    | inr j => exact congrFun hxy j

noncomputable def integerMappedJetMatrix {Z X K α I N : Type*} [DecidableEq α]
    (e : N → K →₀ ℕ) (input : K → Option α → Z ⊕ X) (z : Z → ℤ)
    (rows : I → Finset α) (x : X → ℤ) : Matrix I N ℤ :=
  integerJetMatrix (fun n => MvPolynomial.monomial (e n) 1) (integerMappedCubeTuple input z x) rows

theorem integerMappedJetMatrix_residue {Z X K α I N : Type*} [DecidableEq α]
    (e : N → K →₀ ℕ) (input : K → Option α → Z ⊕ X) (z : Z → ℤ)
    (rows : I → Finset α) (x y : X → ℤ) (m : ℕ)
    (hxy : integerResidueMap X m x = integerResidueMap X m y) :
    integerResidueMatrix (integerMappedJetMatrix e input z rows x) m =
      integerResidueMatrix (integerMappedJetMatrix e input z rows y) m :=
  monomialCoefficientMatrix_residue_eq e _ _ rows m (integerMappedCubeTuple_residue input z x y m hxy)

theorem integerMappedCubeTuple_normalized {Z X K α : Type*} [Fintype α] [DecidableEq α]
    (input : K → Option α → Z ⊕ X) (z : Z → ℤ) (x : X → ℤ)
    (zr : Z → ℝ) (xr : X → ℝ) (T : K → ℝ)
    (hn : ∀ k a, ((Sum.elim z x (input k a) : ℤ) : ℝ)/T k = Sum.elim zr xr (input k a))
    (t : Finset α) (k : K) :
    (integerMappedCubeTuple input z x t k : ℝ)/T k = normalizedCubeTuple input zr xr t k := by
  exact (normalizedCubeTuple_eq_integerAffineCube input zr xr
    (fun k => Sum.elim z x (input k none)) (fun i k => Sum.elim z x (input k (some i))) T
    (fun k => (hn k none).symm) (fun i k => (hn k (some i)).symm) t k).symm

end Erdos3

end

section

namespace Erdos3

theorem integerMappedCubeTuple_residue_both {Z X K α : Type*}
    (input : K → Option α → Z ⊕ X) (z w : Z → ℤ) (x y : X → ℤ) (q : ℕ)
    (hzw : integerResidueMap Z q z = integerResidueMap Z q w)
    (hxy : integerResidueMap X q x = integerResidueMap X q y) (t : Finset α) :
    integerResidueMap K q (integerMappedCubeTuple input z x t) =
      integerResidueMap K q (integerMappedCubeTuple input w y t) := by
  apply integerAffineCube_residue_eq
  · funext k
    change ((Sum.elim z x (input k none) : ℤ) : ZMod q) =
      ((Sum.elim w y (input k none) : ℤ) : ZMod q)
    cases input k none with
    | inl j => exact congrFun hzw j
    | inr j => exact congrFun hxy j
  · funext i k
    change ((Sum.elim z x (input k (some i)) : ℤ) : ZMod q) =
      ((Sum.elim w y (input k (some i)) : ℤ) : ZMod q)
    cases input k (some i) with
    | inl j => exact congrFun hzw j
    | inr j => exact congrFun hxy j

theorem integerMappedJetMatrix_residue_both {Z X K α I N : Type*} [DecidableEq α]
    (e : N → K →₀ ℕ) (input : K → Option α → Z ⊕ X)
    (z w : Z → ℤ) (rows : I → Finset α) (x y : X → ℤ) (q : ℕ)
    (hzw : integerResidueMap Z q z = integerResidueMap Z q w)
    (hxy : integerResidueMap X q x = integerResidueMap X q y) :
    integerResidueMatrix (integerMappedJetMatrix e input z rows x) q =
      integerResidueMatrix (integerMappedJetMatrix e input w rows y) q :=
  monomialCoefficientMatrix_residue_eq e _ _ rows q
    (integerMappedCubeTuple_residue_both input z w x y q hzw hxy)

end Erdos3

end

section

namespace Erdos3

abbrev PrincipalIntegerTuples {D : Type*} (B : D → Type*) (h : D → ℕ) (α : Type*)
    (L : PrincipalTupleIndex B h → ℕ) := ∀ j, IntegerScalarCubeBox α (L j)

def principalTupleIntegers {D α : Type*} {B : D → Type*} {h : D → ℕ}
    {L : PrincipalTupleIndex B h → ℕ} (y : PrincipalIntegerTuples B h α L) :
    JointBlockParameter B h α → ℤ :=
  fun a => (y ⟨a.1, a.2.1, a.2.2.1⟩ a.2.2.2 : ℤ)

noncomputable def principalTupleNormalized {D α : Type*} {B : D → Type*} {h : D → ℕ}
    (L : PrincipalTupleIndex B h → ℕ) (y : PrincipalIntegerTuples B h α L) :
    JointBlockParameter B h α → ℝ :=
  fun a => (principalTupleIntegers y a : ℝ)/L ⟨a.1, a.2.1, a.2.2.1⟩

def principalTupleResidues {D α : Type*} {B : D → Type*} {h : D → ℕ} {m : ℕ}
    (r : PrincipalTupleIndex B h → Option α → ZMod m) : JointBlockParameter B h α → ZMod m :=
  fun a => r ⟨a.1, a.2.1, a.2.2.1⟩ a.2.2.2

noncomputable def principalResidueWeights {D α : Type*} [Fintype D] [DecidableEq D]
    [Fintype α] [DecidableEq α] (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
    (h : D → ℕ) (L : PrincipalTupleIndex B h → ℕ) (hL : ∀ j, 0 < L j)
    (m : ℕ) (hm : 0 < m) (r : PrincipalTupleIndex B h → Option α → ZMod m)
    (hsize : ∀ j, (Fintype.card α+1)*m ≤ L j) : FiniteProbabilityWeights (PrincipalIntegerTuples B h α L) :=
  FiniteProbabilityWeights.pi (fun j => scalarCubeResidueWeights α (L j) m (hL j)
    (fun _ => m) (r j) (fun _ => hm) (fun _ => le_rfl) (hsize j))

theorem principalResidueWeights_support {D α : Type*} [Fintype D] [DecidableEq D]
    [Fintype α] [DecidableEq α] (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
    (h : D → ℕ) (L : PrincipalTupleIndex B h → ℕ) (hL : ∀ j, 0 < L j)
    (m : ℕ) (hm : 0 < m) (r : PrincipalTupleIndex B h → Option α → ZMod m)
    (hsize : ∀ j, (Fintype.card α+1)*m ≤ L j) (y : PrincipalIntegerTuples B h α L)
    (hy : (principalResidueWeights B h L hL m hm r hsize).weight y ≠ 0) :
    integerResidueMap (JointBlockParameter B h α) m (principalTupleIntegers y) = principalTupleResidues r := by
  have hr := scalarCubeResiduePi_support L (fun _ => m) hL (fun _ _ => m) r
    (fun _ _ => hm) (fun _ _ => le_rfl) hsize y hy
  funext a
  exact hr ⟨a.1, a.2.1, a.2.2.1⟩ a.2.2.2

theorem principalResidueWeights_matrix {Z K D α I N : Type*} [Fintype D] [DecidableEq D]
    [Fintype α] [DecidableEq α] (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
    (h : D → ℕ) (L : PrincipalTupleIndex B h → ℕ) (hL : ∀ j, 0 < L j)
    (m : ℕ) (hm : 0 < m) (r : PrincipalTupleIndex B h → Option α → ZMod m)
    (hsize : ∀ j, (Fintype.card α+1)*m ≤ L j)
    (e : N → K →₀ ℕ) (input : K → Option α → Z ⊕ JointBlockParameter B h α)
    (z : Z → ℤ) (rows : I → Finset α) (ref : JointBlockParameter B h α → ℤ)
    (href : integerResidueMap _ m ref = principalTupleResidues r)
    (y : PrincipalIntegerTuples B h α L)
    (hy : (principalResidueWeights B h L hL m hm r hsize).weight y ≠ 0) :
    integerResidueMatrix (integerMappedJetMatrix e input z rows (principalTupleIntegers y)) m =
      integerResidueMatrix (integerMappedJetMatrix e input z rows ref) m := by
  apply integerMappedJetMatrix_residue
  exact (principalResidueWeights_support B h L hL m hm r hsize y hy).trans href.symm

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def principalTupleWeights {D α : Type*} [Fintype D] [DecidableEq D]
    [Fintype α] [DecidableEq α] (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
    (h : D → ℕ) (L : PrincipalTupleIndex B h → ℕ) (hL : ∀ j, 0 < L j) :
    FiniteProbabilityWeights (PrincipalIntegerTuples B h α L) :=
  FiniteProbabilityWeights.pi (fun j => integerScalarCubeWeights α (L j) (hL j))

def principalResidueLabel {D α : Type*} {B : D → Type*} {h : D → ℕ}
    {L : PrincipalTupleIndex B h → ℕ} (m : ℕ) (y : PrincipalIntegerTuples B h α L) :
    PrincipalTupleIndex B h → Option α → ZMod m := fun j i => ((y j i : ℤ) : ZMod m)

theorem principalResidueCell_eq {D α : Type*} [Fintype D] [DecidableEq D]
    [Fintype α] [DecidableEq α] (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
    (h : D → ℕ) (L : PrincipalTupleIndex B h → ℕ) (m : ℕ)
    (r : PrincipalTupleIndex B h → Option α → ZMod m) :
    Finset.univ.filter (fun y : PrincipalIntegerTuples B h α L => principalResidueLabel m y = r) =
      FiniteProbabilityWeights.piRestrictionSet
        (fun j => scalarCubeResidueSet α (L j) (fun _ => m) (r j)) := by
  classical
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    FiniteProbabilityWeights.mem_piRestrictionSet, mem_scalarCubeResidueSet]
  exact ⟨fun he j i => congrFun (congrFun he j) i, fun he => funext (fun j => funext (he j))⟩

theorem principalResidueCell_mass_pos {D α : Type*} [Fintype D] [DecidableEq D]
    [Fintype α] [DecidableEq α] (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
    (h : D → ℕ) (L : PrincipalTupleIndex B h → ℕ) (hL : ∀ j, 0 < L j) (m : ℕ) (hm : 0 < m)
    (r : PrincipalTupleIndex B h → Option α → ZMod m)
    (hsize : ∀ j, (Fintype.card α+1)*m ≤ L j) :
    0 < (principalTupleWeights (α := α) B h L hL).mass
      (Finset.univ.filter (fun y => principalResidueLabel m y = r)) := by
  rw [principalResidueCell_eq]
  exact FiniteProbabilityWeights.piRestriction_mass_pos _ _
    (fun j => scalarCubeResidue_mass_pos α (L j) m (hL j) (fun _ => m) (r j)
      (fun _ => hm) (fun _ => le_rfl) (hsize j))

theorem principalResidueWeights_eq_condition {D α : Type*} [Fintype D] [DecidableEq D]
    [Fintype α] [DecidableEq α] (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
    (h : D → ℕ) (L : PrincipalTupleIndex B h → ℕ) (hL : ∀ j, 0 < L j) (m : ℕ) (hm : 0 < m)
    (r : PrincipalTupleIndex B h → Option α → ZMod m)
    (hsize : ∀ j, (Fintype.card α+1)*m ≤ L j) :
    principalResidueWeights B h L hL m hm r hsize =
      (principalTupleWeights (α := α) B h L hL).condition
        (Finset.univ.filter (fun y => principalResidueLabel m y = r))
        (principalResidueCell_mass_pos B h L hL m hm r hsize) := by
  classical
  simp only [principalResidueCell_eq]
  exact scalarCubeResiduePi_condition L (fun _ => m) hL (fun _ _ => m) r
    (fun _ _ => hm) (fun _ _ => le_rfl) hsize

theorem principalResidue_fiberMean {D α : Type*} [Fintype D] [DecidableEq D]
    [Fintype α] [DecidableEq α] (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
    (h : D → ℕ) (L : PrincipalTupleIndex B h → ℕ) (hL : ∀ j, 0 < L j) (m : ℕ) (hm : 0 < m)
    (r : PrincipalTupleIndex B h → Option α → ZMod m)
    (hsize : ∀ j, (Fintype.card α+1)*m ≤ L j) (f : PrincipalIntegerTuples B h α L → ℝ) :
    (principalTupleWeights (α := α) B h L hL).fiberMean (principalResidueLabel m) r f =
      (principalTupleWeights (α := α) B h L hL).mass
        (Finset.univ.filter (fun y => principalResidueLabel m y = r)) *
        (principalResidueWeights B h L hL m hm r hsize).mean f := by
  classical
  rw [principalResidueWeights_eq_condition]
  exact FiniteProbabilityWeights.fiberMean_eq_mass_mul_condition _ _ _ _ _

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PrependPolynomialVariable
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

noncomputable def prependPolynomialVariable {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin (n+1)) ℝ := MvPolynomial.X 0 * MvPolynomial.rename Fin.succ P

theorem degreeOf_rename_missing {I J : Type*} (P : MvPolynomial I ℝ)
    (f : I → J) (hf : Function.Injective f) (j : J) (hj : j ∉ Set.range f) :
    (MvPolynomial.rename f P).degreeOf j = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.support_rename_of_injective hf]
  apply Finset.sup_le
  intro d hd
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hd
  exact le_of_eq (Finsupp.mapDomain_of_notMem_range a j hj)

theorem prependPolynomialVariable_degree {n : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (hP : ∀ i, P.degreeOf i ≤ 1) (j : Fin (n+1)) :
    (prependPolynomialVariable P).degreeOf j ≤ 1 := by
  apply (MvPolynomial.degreeOf_mul_le _ _ _).trans
  refine Fin.cases ?_ (fun i => ?_) j
  · have hz : (0 : Fin (n+1)) ∉ Set.range Fin.succ := by
      rintro ⟨i,hi⟩
      exact Fin.succ_ne_zero i hi
    rw [degreeOf_rename_missing P Fin.succ (Fin.succ_injective n) 0 hz]
    simp
  · rw [MvPolynomial.degreeOf_rename_of_injective (Fin.succ_injective n)]
    simpa [MvPolynomial.degreeOf_X, Fin.succ_ne_zero] using hP i

theorem prependPolynomialVariable_eval {n : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (c : ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval (Fin.cons c x) (prependPolynomialVariable P) =
      c * MvPolynomial.eval x P := by
  simp only [prependPolynomialVariable, map_mul, MvPolynomial.eval_X,
    MvPolynomial.eval_rename, Function.comp_def, Fin.cons_zero, Fin.cons_succ]

theorem prependPolynomialVariable_top {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    (prependPolynomialVariable P).coeff
      (SquarefreeIndex.ofFinset (Finset.univ : Finset (Fin (n+1)))).val =
      P.coeff (SquarefreeIndex.ofFinset (Finset.univ : Finset (Fin n))).val := by
  have hz : (0 : Fin (n+1)) ∉ Set.range Fin.succ := by
    rintro ⟨i,hi⟩
    exact Fin.succ_ne_zero i hi
  have he : (SquarefreeIndex.ofFinset (Finset.univ : Finset (Fin (n+1)))).val =
      Finsupp.single 0 1 + (SquarefreeIndex.ofFinset (Finset.univ : Finset (Fin n))).val.mapDomain Fin.succ := by
    ext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [SquarefreeIndex.ofFinset_apply, Finset.mem_univ, ite_true,
        Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.mapDomain_of_notMem_range _ 0 hz, add_zero]
    · simp [SquarefreeIndex.ofFinset_apply, Finsupp.mapDomain_apply_of_injective (Fin.succ_injective n),
        Fin.succ_ne_zero]
  rw [he, prependPolynomialVariable, MvPolynomial.coeff_X_mul,
    MvPolynomial.coeff_rename_mapDomain Fin.succ (Fin.succ_injective n)]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.UniformStridedBlockEntry
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical
open CircleFourier

set_option maxHeartbeats 480000 in
theorem coefficient_multiaffine_strided_bias {n : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (hP : ∀ i, P.degreeOf i ≤ 1) (N s : Fin n → ℕ) (M k : ℕ)
    (hs : ∀ i, 0 < s i) (hk : 0 < k) (u : Fin n → ℝ) (w : ℝ)
    {ζ : ℝ} (hζ : 0 < ζ) (hN : ∀ i, multiaffineBiasBudget n ζ ≤ N i)
    (hM : multiaffineBiasBudget n ζ ≤ M)
    (hbias : ζ ≤ ‖𝔼 c : Fin M, 𝔼 x : ∀ i, Fin (N i),
      character (((w+(k : ℝ)*(c.val : ℝ))*
        MvPolynomial.eval (fun i => u i+(s i : ℝ)*((x i).val : ℝ)) P : ℝ) :
        CircleFourier.Circle)‖) :
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ multiaffineBiasBudget n ζ * ((k : ℝ)*∏ i, (s i : ℝ)) ∧
      ∃ m : ℤ, |P.coeff (SquarefreeIndex.ofFinset (Finset.univ : Finset (Fin n))).val-
        (m : ℝ)/D| ≤ multiaffineBiasBudget n ζ /
          (((k : ℝ)*M)*∏ i, ((s i : ℝ)*(N i : ℝ))) := by
  let A := prependPolynomialVariable P
  let L : Fin (n+1) → ℕ := Fin.cons M N
  let t : Fin (n+1) → ℕ := Fin.cons k s
  let v : Fin (n+1) → ℝ := Fin.cons w u
  have ht : ∀ i, 0 < t i := by
    intro i
    exact Fin.cases hk hs i
  have hL : ∀ i, multiaffineBiasBudget n ζ ≤ L i := by
    intro i
    exact Fin.cases hM hN i
  have heval (c : Fin M) (x : ∀ i, Fin (N i)) :
      MvPolynomial.eval (fun i => v i+(t i : ℝ)*
        (((Fin.cons c x : ∀ i, Fin (L i)) i).val : ℝ)) A =
      (w+(k : ℝ)*(c.val : ℝ))*
        MvPolynomial.eval (fun i => u i+(s i : ℝ)*((x i).val : ℝ)) P := by
    have he : (fun i => v i+(t i : ℝ)*
        (((Fin.cons c x : ∀ i, Fin (L i)) i).val : ℝ)) =
        Fin.cons (w+(k : ℝ)*(c.val : ℝ)) (fun i => u i+(s i : ℝ)*((x i).val : ℝ)) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    rw [he]
    exact prependPolynomialVariable_eval P _ _
  have hb : ζ ≤ ‖𝔼 x : ∀ i, Fin (L i),
      character ((MvPolynomial.eval (fun i => v i+(t i : ℝ)*((x i).val : ℝ)) A : ℝ) :
        CircleFourier.Circle)‖ := by
    rw [expect_dependent_fin_cons]
    apply hbias.trans_eq
    apply congrArg (fun z : ℂ => ‖z‖)
    apply Finset.expect_congr rfl
    intro c _
    apply Finset.expect_congr rfl
    intro x _
    exact congrArg (fun r : ℝ => character (r : CircleFourier.Circle)) (heval c x).symm
  have h := fin_multiaffine_strided_bias A (prependPolynomialVariable_degree P hP)
    L t ht v hζ hL hb
  simpa only [A, prependPolynomialVariable_top, L, t, Fin.prod_univ_succ,
    Fin.cons_zero, Fin.cons_succ] using h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical
open CircleFourier

theorem moderateBooleanBlock_selected_entry {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α]
    (N s : Fin n → Option α → ℕ) (M k : ℕ) (u : Fin n → Option α → ℝ) (w : ℝ)
    (ξ : Finset α → ℝ) (label : Fin n → Option α) (S : Finset α)
    (hlabel : ∀ a, (∃ i, label i = some a) ↔ a ∈ S)
    (hNpos : ∀ g r, 0 < N g r) (hs : ∀ g, 0 < s g (label g)) (hk : 0 < k)
    {ζ : ℝ} (hζ : 0 < ζ) (hN : ∀ g, multiaffineBiasBudget n ζ ≤ N g (label g))
    (hM : multiaffineBiasBudget n ζ ≤ M)
    (hbias : ζ ≤ ‖𝔼 c : Fin M, 𝔼 x : ∀ g r, Fin (N g r),
      character (((w+(k : ℝ)*(c.val : ℝ))*
        booleanBlockPhase ξ (fun g r => u g r+(s g r : ℝ)*((x g r).val : ℝ)) : ℝ) :
        CircleFourier.Circle)‖) :
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ multiaffineBiasBudget n ζ * ((k : ℝ)*∏ g, (s g (label g) : ℝ)) ∧
      ∃ m : ℤ, |ξ S-(m : ℝ)/D| ≤ multiaffineBiasBudget n ζ /
        (((k : ℝ)*M)*∏ g, ((s g (label g) : ℝ)*(N g (label g) : ℝ))) := by
  let : ∀ g r, Nonempty (Fin (N g r)) := fun g r => ⟨⟨0,hNpos g r⟩⟩
  let F := fun x : ∀ g r, Fin (N g r) => 𝔼 c : Fin M,
    character (((w+(k : ℝ)*(c.val : ℝ))*
      booleanBlockPhase ξ (fun g r => u g r+(s g r : ℝ)*((x g r).val : ℝ)) : ℝ) :
      CircleFourier.Circle)
  have hbias' : ζ ≤ ‖𝔼 x, F x‖ := by
    rw [Finset.expect_comm] at hbias
    exact hbias
  obtain ⟨b,hb⟩ := exists_frozen_group_bias label F hbias'
  let a := fun g r => u g r+(s g r : ℝ)*((b g r).val : ℝ)
  let P := frozenBooleanPhasePolynomial label a ξ
  have hphase (t : ∀ g, Fin (N g (label g))) : F (resampleGroupCoordinates label b t) =
      𝔼 c : Fin M, character (((w+(k : ℝ)*(c.val : ℝ))*
        MvPolynomial.eval (fun g => u g (label g)+(s g (label g) : ℝ)*((t g).val : ℝ)) P : ℝ) :
        CircleFourier.Circle) := by
    dsimp only [F,P]
    simp only [frozenBooleanPhasePolynomial_eval, a, progressionCoordinates_resample]
  simp_rw [hphase] at hb
  rw [Finset.expect_comm] at hb
  have h := coefficient_multiaffine_strided_bias P (frozenBooleanPhasePolynomial_degree label a ξ)
    (fun g => N g (label g)) (fun g => s g (label g)) M k hs hk
    (fun g => u g (label g)) w hζ hN hM hb
  simpa only [P, frozenBooleanPhasePolynomial_coefficient n label a ξ S hlabel] using h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical
open CircleFourier

theorem booleanBlockPhase_bounded_stride_entry {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (N : Fin (n+1) → ℕ) (s : Fin (n+1) → Option α → ℕ)
    (u : Fin (n+1) → Option α → ℝ) (ξ : Finset α → ℝ) (S : Finset α)
    (hS : S.card ≤ n+1) (hs : ∀ g r, 0 < s g r) {R : ℝ} (hR : ∀ g r, (s g r : ℝ) ≤ R)
    {ζ : ℝ} (hζ : 0 < ζ) (hN : ∀ g, multiaffineBiasBudget n ζ ≤ N g)
    (hbias : ζ ≤ ‖𝔼 x : ∀ g, Option α → Fin (N g),
      character ((booleanBlockPhase ξ (fun g r => u g r+(s g r : ℝ)*((x g r).val : ℝ)) : ℝ) :
        CircleFourier.Circle)‖) :
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ multiaffineBiasBudget n ζ * R^(n+1) ∧
      ∃ m : ℤ, |ξ S-(m : ℝ)/D| ≤ multiaffineBiasBudget n ζ / ∏ g, (N g : ℝ) := by
  obtain ⟨label,hlabel⟩ := exists_padded_boolean_labels S (n+1) hS
  have hQ := multiaffineBiasBudget_pos n hζ
  have hNp : ∀ g, 0 < N g := fun g => by exact_mod_cast hQ.trans_le (hN g)
  obtain ⟨D,hD,hDQ,m,hm⟩ := booleanBlockPhase_strided_selected_entry (fun g _ => N g) s u ξ
    label S hlabel (fun g _ => hNp g) (fun g => hs g (label g)) hζ hN hbias
  refine ⟨D,hD,hDQ.trans ?_,m,hm.trans ?_⟩
  · apply mul_le_mul_of_nonneg_left _ hQ.le
    simpa only [Fintype.card_fin] using stride_product_le (fun g => s g (label g))
      (fun g => hR g (label g))
  · simpa only [one_mul] using stride_product_error_le N (fun g => s g (label g)) hNp
      (fun g => hs g (label g)) (by norm_num : (0 : ℝ) < 1) hQ.le

theorem moderateBooleanBlock_bounded_stride_entry {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (N : Fin n → ℕ) (s : Fin n → Option α → ℕ) (M k : ℕ)
    (u : Fin n → Option α → ℝ) (w : ℝ) (ξ : Finset α → ℝ) (S : Finset α)
    (hS : S.card ≤ n) (hs : ∀ g r, 0 < s g r) (hk : 0 < k)
    {R : ℝ} (hR : ∀ g r, (s g r : ℝ) ≤ R)
    {ζ : ℝ} (hζ : 0 < ζ) (hN : ∀ g, multiaffineBiasBudget n ζ ≤ N g)
    (hM : multiaffineBiasBudget n ζ ≤ M)
    (hbias : ζ ≤ ‖𝔼 c : Fin M, 𝔼 x : ∀ g, Option α → Fin (N g),
      character (((w+(k : ℝ)*(c.val : ℝ))*
        booleanBlockPhase ξ (fun g r => u g r+(s g r : ℝ)*((x g r).val : ℝ)) : ℝ) :
        CircleFourier.Circle)‖) :
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ multiaffineBiasBudget n ζ * ((k : ℝ)*R^n) ∧
      ∃ m : ℤ, |ξ S-(m : ℝ)/D| ≤ multiaffineBiasBudget n ζ /
        (((k : ℝ)*M)*∏ g, (N g : ℝ)) := by
  obtain ⟨label,hlabel⟩ := exists_padded_boolean_labels S n hS
  have hQ := multiaffineBiasBudget_pos n hζ
  have hNp : ∀ g, 0 < N g := fun g => by exact_mod_cast hQ.trans_le (hN g)
  have hMp : (0 : ℝ) < M := hQ.trans_le hM
  obtain ⟨D,hD,hDQ,m,hm⟩ := moderateBooleanBlock_selected_entry (fun g _ => N g) s M k u w ξ
    label S hlabel (fun g _ => hNp g) (fun g => hs g (label g)) hk hζ hN hM hbias
  refine ⟨D,hD,hDQ.trans ?_,m,hm.trans ?_⟩
  · apply mul_le_mul_of_nonneg_left _ hQ.le
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
    simpa only [Fintype.card_fin] using stride_product_le (fun g => s g (label g))
      (fun g => hR g (label g))
  · apply stride_product_error_le N (fun g => s g (label g)) hNp
      (fun g => hs g (label g)) _ hQ.le
    exact mul_pos (by exact_mod_cast hk) hMp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.DehomogenizedExponent
noncomputable section
namespace OAI

section

namespace Erdos3

theorem some_degree_le {K : Type*} [Fintype K] (d : Option K →₀ ℕ) :
    d.some.degree ≤ d.degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_option]
  simp only [Finsupp.some_apply]
  omega

theorem dehomogenize_monomial {K R : Type*} [CommRing R]
    (d : Option K →₀ ℕ) (c : R) :
    MvPolynomial.aeval dehomogenizingSubstitution (MvPolynomial.monomial d c) =
      MvPolynomial.monomial d.some c := by
  rw [MvPolynomial.aeval_monomial]
  rw [Finsupp.prod_option_index d _ (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _)]
  simp only [dehomogenizingSubstitution, one_pow, one_mul, MvPolynomial.algebraMap_eq]
  exact MvPolynomial.monomial_eq.symm

theorem VectorPolynomial.dehomogenize_monomial {K R W : Type*}
    [CommRing R] [AddCommGroup W] [Module R W]
    (d : Option K →₀ ℕ) (w : W) :
    VectorPolynomial.substitute dehomogenizingSubstitution (VectorPolynomial.monomial (R := R) d w) =
      VectorPolynomial.monomial (R := R) d.some w := by
  simp only [VectorPolynomial.monomial, VectorPolynomial.substitute_tmul, Erdos3.dehomogenize_monomial]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.SelectedDensityNormalization
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

noncomputable def selectedCoefficientMeasurableEquiv {I J : Type*} [Fintype I] [Fintype J]
    (s : I ↪ J) : (UnselectedColumn s → ℝ) × (I → ℝ) ≃ᵐ (J → ℝ) where
  toEquiv := selectedCoefficientEquiv s ℝ
  measurable_toFun := (selectedCoefficientEquiv_lipschitz s).continuous.measurable
  measurable_invFun := by
    change Measurable (fun x : J → ℝ => ((fun j : UnselectedColumn s => x j.val), fun i => x (s i)))
    fun_prop

theorem selectedCoefficientMeasurableEquiv_preserving {I J : Type*} [Fintype I] [Fintype J]
    (s : I ↪ J) : MeasurePreserving (selectedCoefficientMeasurableEquiv s) volume volume := by
  have hm := (volume_measurePreserving_piCongrLeft (fun _ : J => ℝ) (selectedFreeFirstEquiv s)).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : UnselectedColumn s ⊕ I => ℝ))
  convert hm using 1
  funext p j
  simp only [Function.comp_def, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft,
    Equiv.piCongrLeft', Equiv.coe_fn_symm_mk, eq_rec_constant]
  rfl

theorem selectedCoefficientProfile_measure {I J : Type*} [Fintype I] [Fintype J]
    (s : I ↪ J) (f : (J → ℝ) → ℝ) :
    (realDensityMeasure volume (selectedCoefficientProfile s f)).map (selectedCoefficientMeasurableEquiv s) =
      realDensityMeasure volume f := by
  rw [realDensityMeasure_map_equiv, (selectedCoefficientMeasurableEquiv_preserving s).map_eq]
  congr 1
  funext x
  change f ((selectedCoefficientMeasurableEquiv s) ((selectedCoefficientMeasurableEquiv s).symm x)) = f x
  rw [MeasurableEquiv.apply_symm_apply]

theorem selectedCoefficientProfile_integrable {I J : Type*} [Fintype I] [Fintype J]
    (s : I ↪ J) {f : (J → ℝ) → ℝ} (hf : Integrable f) :
    Integrable (selectedCoefficientProfile s f) :=
  (selectedCoefficientMeasurableEquiv_preserving s).integrable_comp_of_integrable hf

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped Matrix

theorem selectedCoefficient_matrix_apply {I J R : Type*} [Fintype I] [Fintype J] [CommRing R]
    (A : Matrix I J R) (s : I ↪ J) (p : (UnselectedColumn s → R) × (I → R)) :
    A *ᵥ selectedCoefficientEquiv s R p =
      A.submatrix id s *ᵥ p.2 + remainingMatrixColumns A s *ᵥ p.1 := by
  have he : selectedCoefficientEquiv s R p = Sum.elim p.2 p.1 ∘ (selectedColumnEquiv s).symm := by
    funext j
    change Sum.elim p.1 p.2 ((Equiv.sumComm _ _) ((selectedColumnEquiv s).symm j)) =
      Sum.elim p.2 p.1 ((selectedColumnEquiv s).symm j)
    cases (selectedColumnEquiv s).symm j <;> rfl
  rw [he]
  have hm := Matrix.submatrix_mulVec_equiv A (Sum.elim p.2 p.1) id (selectedColumnEquiv s)
  rw [← selectedMatrix_fromCols, Matrix.fromCols_mulVec] at hm
  exact hm.symm

theorem selectedCoefficientDensity_law {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℤ) (s : I ↪ J) (hA : (A.submatrix id s).det ≠ 0)
    (S : J → ℝ) (P : I → ℝ) (hS : ∀ j, 0 < S j) (hP : ∀ i, 0 < P i)
    (f : (J → ℝ) → ℝ) (hf : Integrable f) (hf0 : ∀ x, 0 ≤ f x) :
    (realDensityMeasure volume f).map (fun x => normalizedIntegerColumns A S P *ᵥ x) =
      realDensityMeasure volume (selectedCoefficientDensity A s hA S P hS hP f) := by
  classical
  have hmap : (fun p : (UnselectedColumn s → ℝ) × (I → ℝ) =>
      normalizedIntegerPivot (A.submatrix id s) (fun i => S (s i)) P *ᵥ p.2 +
        normalizedIntegerColumns (remainingMatrixColumns A s) (fun j => S j.val) P *ᵥ p.1) =
      (fun x => normalizedIntegerColumns A S P *ᵥ x) ∘ selectedCoefficientMeasurableEquiv s := by
    funext p
    change _ = normalizedIntegerColumns A S P *ᵥ selectedCoefficientEquiv s ℝ p
    rw [selectedCoefficient_matrix_apply, normalizedIntegerColumns_submatrix,
      ← normalized_remainingMatrixColumns]
  have hF : Measurable (fun x => normalizedIntegerColumns A S P *ᵥ x) :=
    (matrixSupCLM (normalizedIntegerColumns A S P)).continuous.measurable
  rw [← selectedCoefficientProfile_measure s f,
    Measure.map_map hF
      (selectedCoefficientMeasurableEquiv s).measurable, ← hmap]
  exact normalizedFiberDensity_law _ _ _ _ _ _ _ _
    (selectedCoefficientProfile_integrable s hf) (selectedCoefficientProfile_nonneg s hf0)

end Erdos3

end

section

namespace Erdos3

open scoped Matrix

theorem selectedCoefficientEquiv_sub {I J : Type*} [Fintype I]
    (s : I ↪ J) (p q : (UnselectedColumn s → ℝ) × (I → ℝ)) :
    selectedCoefficientEquiv s ℝ (p - q) =
      selectedCoefficientEquiv s ℝ p - selectedCoefficientEquiv s ℝ q := by
  funext j
  simp only [selectedCoefficientEquiv_apply, Pi.sub_apply]
  cases (selectedFreeFirstEquiv s).symm j <;> rfl

theorem selectedCoefficientProfile_input_translate {I J : Type*} [Fintype I]
    (s : I ↪ J) (f : (J → ℝ) → ℝ) (a : J → ℝ) :
    selectedCoefficientProfile s (fun x => f (x - a)) =
      fun p => selectedCoefficientProfile s f (p - (selectedCoefficientEquiv s ℝ).symm a) := by
  funext p
  simp only [selectedCoefficientProfile, Function.comp_apply, selectedCoefficientEquiv_sub,
    Equiv.apply_symm_apply]

theorem selectedCoefficientDensity_input_translate {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (M : Matrix I J ℤ) (s : I ↪ J) (hM : (M.submatrix id s).det ≠ 0)
    (S : J → ℝ) (P : I → ℝ) (hS : ∀ j, 0 < S j) (hP : ∀ i, 0 < P i)
    (f : (J → ℝ) → ℝ) (a : J → ℝ) (v : I → ℝ) :
    selectedCoefficientDensity M s hM S P hS hP (fun x => f (x - a)) v =
      selectedCoefficientDensity M s hM S P hS hP f
        (v - normalizedIntegerColumns M S P *ᵥ a) := by
  let E := normalizedPivotEquiv (M.submatrix id s) hM (fun i => S (s i)) P (fun i => hS (s i)) hP
  let F := matrixSupCLM (normalizedIntegerColumns (remainingMatrixColumns M s) (fun j => S j.val) P)
  let b := (selectedCoefficientEquiv s ℝ).symm a
  have hmap : normalizedIntegerColumns M S P *ᵥ a = E b.2 + F b.1 := by
    have h := selectedCoefficient_matrix_apply (normalizedIntegerColumns M S P) s b
    rw [Equiv.apply_symm_apply, normalizedIntegerColumns_submatrix, ← normalized_remainingMatrixColumns] at h
    change _ = (E.toContinuousLinearMap b.2) + F b.1
    rw [show E.toContinuousLinearMap = matrixSupCLM
      (normalizedIntegerPivot (M.submatrix id s) (fun i => S (s i)) P) from
      normalizedPivotEquiv_coe _ _ _ _ _ _, matrixSupCLM_apply]
    exact h
  unfold selectedCoefficientDensity normalizedFiberDensity
  rw [selectedCoefficientProfile_input_translate, pivotOutputDensity_input_translate]
  change pivotOutputDensity E F (selectedCoefficientProfile s f) (v - (E b.2 + F b.1)) = _
  rw [← hmap]

end Erdos3

end

section

namespace Erdos3

theorem selectedCoefficientDensity_normalized_congr {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (M : Matrix I J ℤ) (s : I ↪ J) (hM : (M.submatrix id s).det ≠ 0)
    (S₁ S₂ : J → ℝ) (P₁ P₂ : I → ℝ)
    (hS₁ : ∀ j, 0 < S₁ j) (hS₂ : ∀ j, 0 < S₂ j)
    (hP₁ : ∀ i, 0 < P₁ i) (hP₂ : ∀ i, 0 < P₂ i)
    (he : normalizedIntegerColumns M S₁ P₁ = normalizedIntegerColumns M S₂ P₂)
    (f : (J → ℝ) → ℝ) :
    selectedCoefficientDensity M s hM S₁ P₁ hS₁ hP₁ f =
      selectedCoefficientDensity M s hM S₂ P₂ hS₂ hP₂ f := by
  have hp := congrArg (fun A : Matrix I J ℝ => A.submatrix id s) he
  rw [normalizedIntegerColumns_submatrix, normalizedIntegerColumns_submatrix] at hp
  have hequiv : normalizedPivotEquiv (M.submatrix id s) hM
      (fun i => S₁ (s i)) P₁ (fun i => hS₁ (s i)) hP₁ =
      normalizedPivotEquiv (M.submatrix id s) hM
        (fun i => S₂ (s i)) P₂ (fun i => hS₂ (s i)) hP₂ := by
    ext v i
    change ((normalizedPivotEquiv _ _ _ _ _ _).toContinuousLinearMap v) i =
      ((normalizedPivotEquiv _ _ _ _ _ _).toContinuousLinearMap v) i
    rw [normalizedPivotEquiv_coe, normalizedPivotEquiv_coe, hp]
  unfold selectedCoefficientDensity normalizedFiberDensity
  rw [hequiv, normalized_remainingMatrixColumns, normalized_remainingMatrixColumns, he]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AffineCoefficientLaw
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff

noncomputable def affineProbabilityProfile (c w x : ℝ) : ℝ :=
  w⁻¹ * smoothProbabilityProfile ((x - c) / w)

theorem affineProbabilityProfile_nonneg (c : ℝ) {w : ℝ} (hw : 0 < w) (x : ℝ) :
    0 ≤ affineProbabilityProfile c w x :=
  mul_nonneg (inv_nonneg.mpr hw.le) (smoothProbabilityProfile_range _).1

theorem affineProbabilityProfile_le (c : ℝ) {w : ℝ} (hw : 0 < w) (x : ℝ) :
    affineProbabilityProfile c w x ≤ w⁻¹ := by
  exact (mul_le_mul_of_nonneg_left (smoothProbabilityProfile_range _).2
    (inv_nonneg.mpr hw.le)).trans_eq (mul_one _)

theorem affineProbabilityProfile_contDiff (c w : ℝ) :
    ContDiff ℝ ∞ (affineProbabilityProfile c w) := by
  change ContDiff ℝ ∞ (fun x => w⁻¹ * smoothProbabilityProfile ((x-c)/w))
  exact contDiff_const.mul
    (smoothProbabilityProfile_contDiff.comp ((contDiff_id.sub contDiff_const).div_const w))

theorem affineProbabilityProfile_zero (c : ℝ) {w : ℝ} (hw : 0 < w) (x : ℝ)
    (hx : w < |x - c|) : affineProbabilityProfile c w x = 0 := by
  have hnorm : 1 < |(x-c)/w| := by
    rw [abs_div, abs_of_pos hw]
    exact (one_lt_div hw).mpr hx
  rw [affineProbabilityProfile, smoothProbabilityProfile_zero_outside _ hnorm, mul_zero]

theorem affineProbabilityProfile_zero_outside (c : ℝ) {w : ℝ} (hw : 0 < w) (x : ℝ)
    (hx : |c| + w < |x|) : affineProbabilityProfile c w x = 0 := by
  apply affineProbabilityProfile_zero c hw x
  have ht : |x| ≤ |x-c| + |c| := by
    simpa only [sub_add_cancel] using abs_add_le (x-c) c
  linarith

theorem affineProbabilityProfile_compact (c : ℝ) {w : ℝ} (hw : 0 < w) :
    HasCompactSupport (affineProbabilityProfile c w) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) (|c|+w))
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  exact le_of_not_gt (fun h => hx (affineProbabilityProfile_zero_outside c hw x h))

theorem affineProbabilityProfile_integrable (c : ℝ) {w : ℝ} (hw : 0 < w) :
    Integrable (affineProbabilityProfile c w) :=
  (affineProbabilityProfile_contDiff c w).continuous.integrable_of_hasCompactSupport
    (affineProbabilityProfile_compact c hw)

theorem affineProbabilityProfile_integral (c : ℝ) {w : ℝ} (hw : 0 < w) :
    (∫ x, affineProbabilityProfile c w x) = 1 := by
  change (∫ x, w⁻¹ * smoothProbabilityProfile ((x-c)/w)) = 1
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun x => smoothProbabilityProfile (x/w)) c,
    Measure.integral_comp_div, smoothProbabilityProfile_integral, smul_eq_mul,
    mul_one, abs_of_pos hw, inv_mul_cancel₀ hw.ne']

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators ContDiff

noncomputable def affineProductProfile {I : Type*} [Fintype I] (c w x : I → ℝ) : ℝ :=
  ∏ i, affineProbabilityProfile (c i) (w i) (x i)

noncomputable def profileWidthFactor {I : Type*} [Fintype I] (w : I → ℝ) : ℝ :=
  ∏ i, (w i)⁻¹

theorem affineProductProfile_eq {I : Type*} [Fintype I] (c w x : I → ℝ) :
    affineProductProfile c w x = profileWidthFactor w *
      smoothProductProfile I (fun i => (x i - c i) / w i) := by
  simp only [affineProductProfile, affineProbabilityProfile, Finset.prod_mul_distrib,
    profileWidthFactor, smoothProductProfile]

theorem profileWidthFactor_pos {I : Type*} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 < w i) :
    0 < profileWidthFactor w := Finset.prod_pos (fun i _ => inv_pos.mpr (hw i))

theorem affineProductProfile_nonneg {I : Type*} [Fintype I] (c w : I → ℝ)
    (hw : ∀ i, 0 < w i) (x : I → ℝ) : 0 ≤ affineProductProfile c w x :=
  Finset.prod_nonneg (fun i _ => affineProbabilityProfile_nonneg (c i) (hw i) (x i))

theorem affineProductProfile_norm_le {I : Type*} [Fintype I] (c w : I → ℝ)
    (hw : ∀ i, 0 < w i) (x : I → ℝ) : ‖affineProductProfile c w x‖ ≤ profileWidthFactor w := by
  rw [Real.norm_eq_abs, abs_of_nonneg (affineProductProfile_nonneg c w hw x)]
  exact Finset.prod_le_prod₀ (fun i _ => affineProbabilityProfile_nonneg (c i) (hw i) (x i))
    (fun i _ => affineProbabilityProfile_le (c i) (hw i) (x i))

theorem affineProductProfile_contDiff {I : Type*} [Fintype I] (c w : I → ℝ) :
    ContDiff ℝ ∞ (affineProductProfile c w) := by
  unfold affineProductProfile
  apply contDiff_prod
  intro i _
  exact (affineProbabilityProfile_contDiff (c i) (w i)).comp
    (ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ).contDiff

theorem affineProductProfile_compact {I : Type*} [Fintype I] (c w : I → ℝ)
    (hw : ∀ i, 0 < w i) : HasCompactSupport (affineProductProfile c w) :=
  tensorCutoffWeight_compact (fun i => affineProbabilityProfile (c i) (w i))
    (fun i => affineProbabilityProfile_compact (c i) (hw i))

theorem affineProductProfile_integrable {I : Type*} [Fintype I] (c w : I → ℝ)
    (hw : ∀ i, 0 < w i) : Integrable (affineProductProfile c w) :=
  (affineProductProfile_contDiff c w).continuous.integrable_of_hasCompactSupport
    (affineProductProfile_compact c w hw)

theorem affineProductProfile_integral {I : Type*} [Fintype I] (c w : I → ℝ)
    (hw : ∀ i, 0 < w i) : (∫ x, affineProductProfile c w x) = 1 := by
  change (∫ x, tensorCutoffWeight (fun i => affineProbabilityProfile (c i) (w i)) x) = 1
  rw [tensorCutoffWeight_integral]
  simp only [affineProbabilityProfile_integral _ (hw _), Finset.prod_const_one]

theorem affineProductProfile_zero_outside {I : Type*} [Fintype I] (c w : I → ℝ)
    (hw : ∀ i, 0 < w i) {R : ℝ} (hR : 0 ≤ R) (hcw : ∀ i, |c i| + w i ≤ R) :
    ∀ x, R < ‖x‖ → affineProductProfile c w x = 0 := by
  classical
  intro x hx
  by_contra hne
  apply (not_le_of_gt hx)
  apply (pi_norm_le_iff_of_nonneg hR).mpr
  intro i
  rw [Real.norm_eq_abs]
  by_contra! hi
  exact hne (Finset.prod_eq_zero (Finset.mem_univ i)
    (affineProbabilityProfile_zero_outside (c i) (hw i) (x i) ((hcw i).trans_lt hi)))

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

theorem affineProbabilityProfile_integral_test (c : ℝ) {w : ℝ} (hw : 0 < w) (φ : ℝ → ℝ) :
    (∫ x, affineProbabilityProfile c w x * φ x) =
      ∫ y, smoothProbabilityProfile y * φ (c + w*y) := by
  let g := fun y => smoothProbabilityProfile y * φ (c+w*y)
  have he (x : ℝ) : affineProbabilityProfile c w x * φ x = w⁻¹ * g ((x-c)/w) := by
    have hx : c + w*((x-c)/w) = x := by field_simp [hw.ne']; ring
    simp only [affineProbabilityProfile, g, hx]
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_sub_right_eq_self (fun x => g (x/w)) c,
    Measure.integral_comp_div, smul_eq_mul, abs_of_pos hw, ← mul_assoc,
    inv_mul_cancel₀ hw.ne', one_mul]

theorem affineProbabilityProfile_law (c : ℝ) {w : ℝ} (hw : 0 < w) :
    (realDensityMeasure volume smoothProbabilityProfile).map (fun y => c + w*y) =
      realDensityMeasure volume (affineProbabilityProfile c w) := by
  have hψ : Integrable smoothProbabilityProfile :=
    smoothProbabilityProfile_contDiff.continuous.integrable_of_hasCompactSupport smoothProbabilityProfile_compact
  let : IsFiniteMeasure (realDensityMeasure volume smoothProbabilityProfile) :=
    realDensityMeasure_finite _ _ hψ (fun y => (smoothProbabilityProfile_range y).1)
  let : IsFiniteMeasure (realDensityMeasure volume (affineProbabilityProfile c w)) :=
    realDensityMeasure_finite _ _ (affineProbabilityProfile_integrable c hw) (affineProbabilityProfile_nonneg c hw)
  have hmap : Measurable (fun y : ℝ => c+w*y) := by fun_prop
  apply finiteMeasure_eq_of_integrals
  intro φ hφ
  rw [integral_map hmap.aemeasurable hφ.aestronglyMeasurable,
    realDensityMeasure_integral volume smoothProbabilityProfile
      smoothProbabilityProfile_contDiff.continuous.measurable (fun y => (smoothProbabilityProfile_range y).1),
    realDensityMeasure_integral volume (affineProbabilityProfile c w)
      (affineProbabilityProfile_contDiff c w).continuous.measurable (affineProbabilityProfile_nonneg c hw)]
  exact (affineProbabilityProfile_integral_test c hw φ).symm

theorem affineProductProfile_law {I : Type*} [Fintype I]
    (c w : I → ℝ) (hw : ∀ i, 0 < w i) :
    (realDensityMeasure volume (smoothProductProfile I)).map (fun y i => c i + w i * y i) =
      realDensityMeasure volume (affineProductProfile c w) := by
  have hψ : Integrable smoothProbabilityProfile :=
    smoothProbabilityProfile_contDiff.continuous.integrable_of_hasCompactSupport smoothProbabilityProfile_compact
  let : IsFiniteMeasure (realDensityMeasure volume smoothProbabilityProfile) :=
    realDensityMeasure_finite _ _ hψ (fun y => (smoothProbabilityProfile_range y).1)
  have hsrc := realDensityMeasure_pi (fun _ : I => (volume : Measure ℝ))
    (fun _ => smoothProbabilityProfile) (fun _ => hψ) (fun _ y => (smoothProbabilityProfile_range y).1)
  have hdst := realDensityMeasure_pi (fun _ : I => (volume : Measure ℝ))
    (fun i => affineProbabilityProfile (c i) (w i))
    (fun i => affineProbabilityProfile_integrable (c i) (hw i))
    (fun i => affineProbabilityProfile_nonneg (c i) (hw i))
  change (Measure.pi (fun _ : I => realDensityMeasure volume smoothProbabilityProfile)) =
    realDensityMeasure volume (smoothProductProfile I) at hsrc
  change (Measure.pi (fun i : I => realDensityMeasure volume (affineProbabilityProfile (c i) (w i)))) =
    realDensityMeasure volume (affineProductProfile c w) at hdst
  rw [← hsrc, Measure.pi_map_pi (fun i =>
    (show Measurable (fun y : ℝ => c i + w i * y) by fun_prop).aemeasurable)]
  simp_rw [affineProbabilityProfile_law _ (hw _)]
  exact hdst

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

theorem affineProbabilityProfile_support (c : ℝ) {w : ℝ} (hw : 0 < w) {x : ℝ}
    (hx : affineProbabilityProfile c w x ≠ 0) : |x - c| < 3 * w / 4 := by
  by_contra! h
  have hz : smoothProbabilityProfile ((x-c)/w) = 0 := by
    apply smoothProbabilityProfile_zero
    rw [abs_div, abs_of_pos hw]
    apply (le_div_iff₀ hw).mpr
    linarith
  exact hx (by simp only [affineProbabilityProfile, hz, mul_zero])

theorem realDensityMeasure_ae_of_support {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (hf : Measurable f) (P : X → Prop)
    (hP : ∀ x, f x ≠ 0 → P x) : ∀ᵐ x ∂realDensityMeasure μ f, P x := by
  apply (ae_withDensity_iff hf.ennreal_ofReal).mpr
  exact Filter.Eventually.of_forall (fun x hx => hP x (fun hz => hx (by simp [hz])))

noncomputable def affineCoefficientMeasure (c w : ℝ) : Measure ℝ :=
  realDensityMeasure volume (affineProbabilityProfile c w)

theorem affineCoefficientMeasure_probability (c : ℝ) {w : ℝ} (hw : 0 < w) :
    IsProbabilityMeasure (affineCoefficientMeasure c w) :=
  realDensityMeasure_probability volume _ (affineProbabilityProfile_integrable c hw)
    (affineProbabilityProfile_nonneg c hw) (affineProbabilityProfile_integral c hw)

theorem affineCoefficientMeasure_support (c : ℝ) {w : ℝ} (hw : 0 < w) :
    ∀ᵐ x ∂affineCoefficientMeasure c w, |x - c| < 3 * w / 4 :=
  realDensityMeasure_ae_of_support volume _ (affineProbabilityProfile_contDiff c w).continuous.measurable
    _ (fun _ hx => affineProbabilityProfile_support c hw hx)

theorem affineCoefficientMeasure_law (c : ℝ) {w : ℝ} (hw : 0 < w) :
    (realDensityMeasure volume smoothProbabilityProfile).map (fun y => c + w*y) =
      affineCoefficientMeasure c w :=
  affineProbabilityProfile_law c hw

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped Matrix

theorem affineProductProfile_integral_test {J : Type*} [Fintype J]
    (c w : J → ℝ) (hw : ∀ j, 0 < w j) (φ : (J → ℝ) → ℝ) (hφ : Measurable φ) :
    (∫ x, affineProductProfile c w x * φ x) =
      ∫ r, smoothProductProfile J r * φ (fun j => c j + w j * r j) := by
  have hmap : Measurable (fun r : J → ℝ => fun j => c j + w j * r j) := by fun_prop
  rw [← realDensityMeasure_integral volume (affineProductProfile c w)
    (affineProductProfile_contDiff c w).continuous.measurable (affineProductProfile_nonneg c w hw),
    ← affineProductProfile_law c w hw, integral_map hmap.aemeasurable hφ.aestronglyMeasurable,
    realDensityMeasure_integral volume (smoothProductProfile J)
      (smoothProductProfile_contDiff J).continuous.measurable (fun r => (smoothProductProfile_range J r).1)]

theorem affineProductProfile_retained_integral {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) (c w : Ω → J → ℝ) (hw : ∀ ω j, 0 < w ω j)
    (φ : Ω → (J → ℝ) → ℝ) (hφ : ∀ ω, Measurable (φ ω)) :
    (∫ ω, (∫ x, affineProductProfile (c ω) (w ω) x * φ ω x) ∂μ) =
      ∫ ω, (∫ r, smoothProductProfile J r * φ ω (fun j => c ω j + w ω j * r j)) ∂μ := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun ω => affineProductProfile_integral_test (c ω) (w ω) (hw ω) (φ ω) (hφ ω))

theorem affineCoefficientDensity_unit_source {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℤ) (s : I ↪ J) (hA : (A.submatrix id s).det ≠ 0)
    (S : J → ℝ) (P : I → ℝ) (hS : ∀ j, 0 < S j) (hP : ∀ i, 0 < P i)
    (c w : J → ℝ) (hw : ∀ j, 0 < w j) :
    (realDensityMeasure volume (smoothProductProfile J)).map
      (fun r => normalizedIntegerColumns A S P *ᵥ (fun j => c j + w j * r j)) =
      realDensityMeasure volume
        (selectedCoefficientDensity A s hA S P hS hP (affineProductProfile c w)) := by
  have hF : Measurable (fun x => normalizedIntegerColumns A S P *ᵥ x) :=
    (matrixSupCLM (normalizedIntegerColumns A S P)).continuous.measurable
  have hmap : Measurable (fun r : J → ℝ => fun j => c j + w j * r j) := by fun_prop
  change ((realDensityMeasure volume (smoothProductProfile J)).map
    ((fun x => normalizedIntegerColumns A S P *ᵥ x) ∘
      (fun r j => c j + w j * r j))) = _
  rw [← Measure.map_map hF hmap, affineProductProfile_law c w hw]
  exact selectedCoefficientDensity_law A s hA S P hS hP _
    (affineProductProfile_integrable c w hw) (affineProductProfile_nonneg c w hw)

theorem affineProductProfile_measurable_comp {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (c w x : Ω → J → ℝ) (hc : Measurable c) (hw : Measurable w) (hx : Measurable x) :
    Measurable (fun ω => affineProductProfile (c ω) (w ω) (x ω)) := by
  unfold affineProductProfile affineProbabilityProfile
  apply Finset.measurable_prod
  intro j _
  exact ((measurable_pi_apply j).comp hw).inv.mul
    (smoothProbabilityProfile_contDiff.continuous.measurable.comp
      ((((measurable_pi_apply j).comp hx).sub ((measurable_pi_apply j).comp hc)).div
        ((measurable_pi_apply j).comp hw)))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PMFLipschitzAverage
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

variable {T X : Type*} [Countable T] [MeasurableSpace T] [MeasurableSingletonClass T]

theorem pmf_integrable_of_norm_le (p : PMF T) (f : T → ℂ) {B : ℝ}
    (hf : ∀ t, ‖f t‖ ≤ B) : Integrable f p.toMeasure :=
  Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable B (ae_of_all _ hf)

theorem pmf_integral_lipschitz [PseudoMetricSpace X]
    (p : PMF T) (F : T → X → ℂ) (L : ℝ≥0) {B : ℝ}
    (hB : ∀ t x, ‖F t x‖ ≤ B) (hL : ∀ t, LipschitzWith L (F t)) :
    LipschitzWith L (fun x => ∫ t, F t x ∂p.toMeasure) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, ← integral_sub
    (pmf_integrable_of_norm_le p _ (fun t => hB t x))
    (pmf_integrable_of_norm_le p _ (fun t => hB t y))]
  have h := norm_integral_le_of_norm_le_const
    (ae_of_all p.toMeasure (fun t => by
      simpa only [dist_eq_norm] using (hL t).dist_le_mul x y))
  simpa only [probReal_univ, mul_one] using h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.DualLogarithmicDifferential
noncomputable section
namespace OAI

section

namespace Erdos3

variable {X L : Type*} [LieRing L] [LieAlgebra ℚ L]

private theorem base_lift_congr (f g : X → DualLieAlgebra L)
    (hb : ∀ x, dualBaseLinear (f x) = dualBaseLinear (g x)) (p : FreeLieAlgebra ℚ X) :
    dualBaseLinear (FreeLieAlgebra.lift ℚ f p) = dualBaseLinear (FreeLieAlgebra.lift ℚ g p) := by
  change dualBaseLie (FreeLieAlgebra.lift ℚ f p) = dualBaseLie (FreeLieAlgebra.lift ℚ g p)
  rw [map_freeLie_lift, map_freeLie_lift]
  exact congrArg (fun a : X → L => FreeLieAlgebra.lift ℚ a p) (funext hb)

theorem dualTangentLinear_lift_add (f g k : X → DualLieAlgebra L)
    (hfg : ∀ x, dualBaseLinear (f x) = dualBaseLinear (g x))
    (hfk : ∀ x, dualBaseLinear (f x) = dualBaseLinear (k x))
    (ht : ∀ x, dualTangentLinear (f x) = dualTangentLinear (g x) + dualTangentLinear (k x))
    (p : FreeLieAlgebra ℚ X) :
    dualTangentLinear (FreeLieAlgebra.lift ℚ f p) =
      dualTangentLinear (FreeLieAlgebra.lift ℚ g p) +
        dualTangentLinear (FreeLieAlgebra.lift ℚ k p) := by
  have hbr (u v : FreeLieAlgebra ℚ X)
      (hu : dualTangentLinear (FreeLieAlgebra.lift ℚ f u) =
        dualTangentLinear (FreeLieAlgebra.lift ℚ g u) + dualTangentLinear (FreeLieAlgebra.lift ℚ k u))
      (hv : dualTangentLinear (FreeLieAlgebra.lift ℚ f v) =
        dualTangentLinear (FreeLieAlgebra.lift ℚ g v) + dualTangentLinear (FreeLieAlgebra.lift ℚ k v)) :
      dualTangentLinear (FreeLieAlgebra.lift ℚ f ⁅u, v⁆) =
        dualTangentLinear (FreeLieAlgebra.lift ℚ g ⁅u, v⁆) +
          dualTangentLinear (FreeLieAlgebra.lift ℚ k ⁅u, v⁆) := by
    simp only [LieHom.map_lie, dualTangentLinear_lie, hu, hv,
      ← base_lift_congr f g hfg, ← base_lift_congr f k hfk,
      LieRing.lie_add, LieRing.add_lie]
    abel
  apply freeLie_linear_induction (fun q =>
    dualTangentLinear (FreeLieAlgebra.lift ℚ f q) =
      dualTangentLinear (FreeLieAlgebra.lift ℚ g q) +
        dualTangentLinear (FreeLieAlgebra.lift ℚ k q))
  · simp only [map_zero, add_zero]
  · intro u v hu hv
    simp only [map_add, hu, hv]
    abel
  · intro r q hq
    simp only [map_smul, hq, smul_add]
  · intro t
    induction t with
    | ih1 x => simpa only [lieTreeEval, FreeLieAlgebra.lift_of_apply] using ht x
    | ih2 u v hu hv => exact hbr _ _ hu hv

theorem dualTangentLinear_bch_add (s : ℕ) (a a₁ a₂ b b₁ b₂ : DualLieAlgebra L)
    (ha₁ : dualBaseLinear a = dualBaseLinear a₁)
    (ha₂ : dualBaseLinear a = dualBaseLinear a₂)
    (hb₁ : dualBaseLinear b = dualBaseLinear b₁)
    (hb₂ : dualBaseLinear b = dualBaseLinear b₂)
    (hat : dualTangentLinear a = dualTangentLinear a₁ + dualTangentLinear a₂)
    (hbt : dualTangentLinear b = dualTangentLinear b₁ + dualTangentLinear b₂) :
    dualTangentLinear (lieBCH s a b) =
      dualTangentLinear (lieBCH s a₁ b₁) + dualTangentLinear (lieBCH s a₂ b₂) := by
  apply dualTangentLinear_lift_add ![a, b] ![a₁, b₁] ![a₂, b₂]
  · intro i; fin_cases i <;> assumption
  · intro i; fin_cases i <;> assumption
  · intro i; fin_cases i <;> assumption

end Erdos3

end

section

namespace Erdos3.NilpotentLieBCHGroup

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem dualLogDerivative_value_tangent (x y : L) :
    dualLogDerivative (hnil := hnil) ⟨dualConstantLie x + dualInfinitesimal y⟩ =
      dualTangentLinear (lieBCH s (dualConstantLie x + dualInfinitesimal y) (-dualConstantLie x)) := by
  change dualTangentLinear (lieBCH s (dualConstantLie x + dualInfinitesimal y)
    (-dualConstantLie (dualBaseLinear (dualConstantLie x + dualInfinitesimal y)))) = _
  rw [map_add, dualBaseLinear_constant, dualBaseLinear_infinitesimal, add_zero]

theorem dualLogDerivative_tangent_add (x y z : L) :
    dualLogDerivative (hnil := hnil) ⟨dualConstantLie x + dualInfinitesimal (y + z)⟩ =
      dualLogDerivative (hnil := hnil) ⟨dualConstantLie x + dualInfinitesimal y⟩ +
        dualLogDerivative (hnil := hnil) ⟨dualConstantLie x + dualInfinitesimal z⟩ := by
  simp only [dualLogDerivative_value_tangent]
  apply dualTangentLinear_bch_add <;>
    simp only [map_add, map_neg, dualBaseLinear_constant, dualBaseLinear_infinitesimal,
      dualTangentLinear_constant, dualTangentLinear_infinitesimal, add_zero, zero_add, neg_zero]

noncomputable def dualLogarithmicDifferential (x : L) : L →ₗ[ℚ] L :=
  (AddMonoidHom.mk'
    (fun y => dualLogDerivative (hnil := hnil) ⟨dualConstantLie x + dualInfinitesimal y⟩)
    (dualLogDerivative_tangent_add x)).toRatLinearMap

@[simp] theorem dualLogarithmicDifferential_apply (x y : L) :
    dualLogarithmicDifferential (hnil := hnil) x y =
      dualLogDerivative (hnil := hnil) ⟨dualConstantLie x + dualInfinitesimal y⟩ := rfl

theorem dualLogDerivative_eq_differential (z : DualGroup hnil) :
    dualLogDerivative z =
      dualLogarithmicDifferential (hnil := hnil) (dualBaseLinear z.coord) (dualTangentLinear z.coord) := by
  apply congrArg (dualLogDerivative (hnil := hnil))
  apply NilpotentLieBCHGroup.ext
  exact dualLie_decomposition z.coord

theorem dualLogarithmicDifferential_smul_real [LieAlgebra ℝ L] (x y : L) (r : ℝ) :
    dualLogarithmicDifferential (hnil := hnil) x (r • y) =
      r • dualLogarithmicDifferential (hnil := hnil) x y := by
  let T : L →ₗ[ℚ] L := r • LinearMap.id
  have hT : ∀ a b : L, b ∈ (⊤ : LieIdeal ℚ L) →
      T ⁅a, b⁆ = ⁅(LieHom.id : L →ₗ⁅ℚ⁆ L) a, T b⁆ := by
    intro a b _
    change r • ⁅a, b⁆ = ⁅a, r • b⁆
    exact (lie_smul r a b).symm
  have he := dualLinearLift_logDerivative_eq (hL := hnil) hnil ⊤ LieHom.id T hT
    (⟨dualConstantLie x + dualInfinitesimal y⟩ : DualGroup hnil) (by trivial)
    (⟨dualConstantLie x + dualInfinitesimal (r • y)⟩ : DualGroup hnil)
    (by simp only [map_add, dualLinearLift_constant, dualLinearLift_infinitesimal]; rfl)
  exact he.symm

noncomputable def dualRealLogarithmicDifferential [LieAlgebra ℝ L] (x : L) : L →ₗ[ℝ] L where
  toFun := dualLogarithmicDifferential (hnil := hnil) x
  map_add' := (dualLogarithmicDifferential x).map_add
  map_smul' r y := dualLogarithmicDifferential_smul_real x y r

end Erdos3.NilpotentLieBCHGroup

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.RealizedDualBCH
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieBCHGroup

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem dualBCH_insertion_quotient (I J : LieIdeal ℚ L)
    (hIJ : ∀ x ∈ I, ∀ y ∈ I, ⁅x, y⁆ ∈ J) (z : DualGroup hnil) (e m : L)
    (hz : dualTangentLinear z.coord ∈ I) (he : e ∈ I) (hm : m ∈ I) :
    lieBCH s
      (lieBCH s
        (lieBCH s (-lieQuotientMap J e)
          (lieQuotientMap J (dualBaseLinear z.coord + dualTangentLinear z.coord)))
        (-lieQuotientMap J m))
      (-lieQuotientMap J (dualBaseLinear z.coord)) =
      lieQuotientMap J (dualLogDerivative z - e - dualAdjoint (dualBaseHom z) m) := by
  have ha : dualInfinitesimal (-e) ∈ dualIdealSubalgebra I := by
    rw [mem_dualIdealSubalgebra, dualTangentLinear_infinitesimal]
    exact I.neg_mem he
  have hb : z.coord ∈ dualIdealSubalgebra I := hz
  have hc : dualInfinitesimal (-m) ∈ dualIdealSubalgebra I := by
    rw [mem_dualIdealSubalgebra, dualTangentLinear_infinitesimal]
    exact I.neg_mem hm
  have hd : -dualConstantLie (dualBaseLinear z.coord) ∈ dualIdealSubalgebra I := by
    rw [mem_dualIdealSubalgebra, map_neg, dualTangentLinear_constant, neg_zero]
    exact I.zero_mem
  have hab := lieBCH_mem (dualIdealSubalgebra I) s ha hb
  have habc := lieBCH_mem (dualIdealSubalgebra I) s hab hc
  have h := congrArg (fun g : DualGroup hnil => dualQuotientEvaluate J g.coord)
    (dualBCH_insertion_identity z e m)
  change dualQuotientEvaluate J
    (lieBCH s (lieBCH s (lieBCH s (dualInfinitesimal (-e)) z.coord) (dualInfinitesimal (-m)))
      (-dualConstantLie (dualBaseLinear z.coord))) =
    dualQuotientEvaluate J (dualInfinitesimal (dualLogDerivative z - e - dualAdjoint (dualBaseHom z) m)) at h
  rw [dualQuotientEvaluate_lieBCH I J hIJ s habc hd,
    dualQuotientEvaluate_lieBCH I J hIJ s hab hc,
    dualQuotientEvaluate_lieBCH I J hIJ s ha hb] at h
  simpa only [dualQuotientEvaluate_apply, map_neg, dualBaseLinear_infinitesimal,
    dualTangentLinear_infinitesimal, dualBaseLinear_constant, dualTangentLinear_constant,
    zero_add, add_zero] using h

end Erdos3.NilpotentLieBCHGroup

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SelectedOutputL1
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

noncomputable def selectedOutputSlice {I J : Type*} [Fintype J]
    (s : J ↪ I) (f : (I → ℝ) → ℝ) (x : UnselectedColumn s → ℝ) (y : J → ℝ) : ℝ :=
  f (selectedCoefficientEquiv s ℝ (x, y))

theorem selectedOutputSlice_lipschitz {I J : Type*} [Fintype I] [Fintype J]
    (s : J ↪ I) {f : (I → ℝ) → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (x : UnselectedColumn s → ℝ) : LipschitzWith K (selectedOutputSlice s f x) := by
  change LipschitzWith K (selectedCoefficientProfile s f ∘ Prod.mk x)
  simpa only [mul_one] using
    (selectedCoefficientProfile_lipschitz s hf).comp (LipschitzWith.prodMk_left x)

theorem selectedOutputSlice_support_right {I J : Type*} [Fintype I] [Fintype J]
    (s : J ↪ I) {f : (I → ℝ) → ℝ} {R : ℝ} (hf : ∀ v, R < ‖v‖ → f v = 0)
    (x : UnselectedColumn s → ℝ) (y : J → ℝ) (hy : R < ‖y‖) :
    selectedOutputSlice s f x y = 0 := by
  apply hf
  rw [selectedCoefficientEquiv_norm]
  exact hy.trans_le (norm_snd_le (x, y))

theorem selectedOutputSlice_support_left {I J : Type*} [Fintype I] [Fintype J]
    (s : J ↪ I) {f : (I → ℝ) → ℝ} {R : ℝ} (hf : ∀ v, R < ‖v‖ → f v = 0)
    (x : UnselectedColumn s → ℝ) (y : J → ℝ) (hx : R < ‖x‖) :
    selectedOutputSlice s f x y = 0 := by
  apply hf
  rw [selectedCoefficientEquiv_norm]
  exact hx.trans_le (norm_fst_le (x, y))

noncomputable def retainedSelectedOutputEquiv {W I J : Type*} [MeasurableSpace W]
    [Fintype I] [Fintype J] (s : J ↪ I) :
    (W × (UnselectedColumn s → ℝ)) × (J → ℝ) ≃ᵐ W × (I → ℝ) :=
  MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl W).prodCongr (selectedCoefficientMeasurableEquiv s))

theorem retainedSelectedOutputEquiv_preserving {W I J : Type*} [MeasurableSpace W]
    [Fintype I] [Fintype J] (s : J ↪ I) (μ : Measure W) [SFinite μ] :
    MeasurePreserving (retainedSelectedOutputEquiv (W := W) s)
      ((μ.prod volume).prod volume) (μ.prod volume) :=
  ((MeasurePreserving.id μ).prod (selectedCoefficientMeasurableEquiv_preserving s)).comp
    (measurePreserving_prodAssoc μ volume volume)

theorem retainedSelectedOutput_integrable {W I J : Type*} [MeasurableSpace W]
    [Fintype I] [Fintype J] (s : J ↪ I) (μ : Measure W) [SFinite μ]
    {f : W × (I → ℝ) → ℝ} (hf : Integrable f (μ.prod volume)) :
    Integrable (fun p : (W × (UnselectedColumn s → ℝ)) × (J → ℝ) =>
      f (p.1.1, selectedCoefficientEquiv s ℝ (p.1.2, p.2))) ((μ.prod volume).prod volume) :=
  (retainedSelectedOutputEquiv_preserving s μ).integrable_comp_of_integrable hf

theorem retainedSelectedOutput_integral {W I J : Type*} [MeasurableSpace W]
    [Fintype I] [Fintype J] (s : J ↪ I) (μ : Measure W) [SFinite μ] (f : W × (I → ℝ) → ℝ) :
    (∫ p : (W × (UnselectedColumn s → ℝ)) × (J → ℝ),
      f (p.1.1, selectedCoefficientEquiv s ℝ (p.1.2, p.2)) ∂(μ.prod volume).prod volume) =
      ∫ p, f p ∂μ.prod volume :=
  (retainedSelectedOutputEquiv_preserving s μ).integral_comp
    (retainedSelectedOutputEquiv (W := W) s).measurableEmbedding f

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

theorem selectedOutput_restricted_l1 {W I J : Type*} [MeasurableSpace W]
    [Fintype I] [Fintype J] (s : J ↪ I) (μ : Measure W) [SFinite μ]
    (R : ℝ≥0) (f : W × (I → ℝ) → ℝ) (hf : Integrable f (μ.prod volume))
    {ε : ℝ} (he : (∫ p, |f p| ∂μ.prod volume) ≤ ε) :
    let ν := μ.prod (continuousOutputBoxMeasure (UnselectedColumn s) R)
    let F := fun p : (W × (UnselectedColumn s → ℝ)) × (J → ℝ) =>
      f (p.1.1, selectedCoefficientEquiv s ℝ (p.1.2, p.2))
    Integrable F (ν.prod volume) ∧ (∫ p, |F p| ∂ν.prod volume) ≤ ε := by
  dsimp only
  have hi := retainedSelectedOutput_integrable s μ hf
  have hle : (μ.prod (continuousOutputBoxMeasure (UnselectedColumn s) R)).prod volume ≤
      (μ.prod (volume : Measure (UnselectedColumn s → ℝ))).prod (volume : Measure (J → ℝ)) :=
    Measure.prod_mono (Measure.prod_mono le_rfl (continuousOutputBoxMeasure_le _ R)) le_rfl
  refine ⟨hi.mono_measure hle, ?_⟩
  have ha : Integrable (fun p : (W × (UnselectedColumn s → ℝ)) × (J → ℝ) =>
      |f (p.1.1, selectedCoefficientEquiv s ℝ (p.1.2, p.2))|) ((μ.prod volume).prod volume) := by
    simpa only [Real.norm_eq_abs] using hi.norm
  calc
    _ ≤ ∫ p : (W × (UnselectedColumn s → ℝ)) × (J → ℝ),
        |f (p.1.1, selectedCoefficientEquiv s ℝ (p.1.2, p.2))| ∂(μ.prod volume).prod volume :=
      integral_mono_measure hle (Filter.Eventually.of_forall (fun _ => abs_nonneg _)) ha
    _ = ∫ p, |f p| ∂μ.prod volume := retainedSelectedOutput_integral s μ (fun p => |f p|)
    _ ≤ ε := he

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.ScalarSupportTranslationL1
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

theorem scalar_translation_l1_of_support (f : ℝ → ℝ) (c a b : ℝ) {w D : ℝ}
    (hw : 0 ≤ w) (hD : 0 ≤ D) (hs : ∀ x, w < |x - c| → f x = 0)
    (he : ∀ x, |f (x + a) - f (x + b)| ≤ D) :
    (∫ x, |f (x + a) - f (x + b)|) ≤ 4 * w * D := by
  let u := fun z => (Metric.closedBall (c - z) w).indicator (fun _ : ℝ => D)
  have hi (z : ℝ) : Integrable (u z) :=
    (integrableOn_const (isCompact_closedBall (c - z) w).measure_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  have hz (z x : ℝ) (hx : x ∉ Metric.closedBall (c - z) w) : f (x + z) = 0 := by
    apply hs
    have hd : w < |x - (c - z)| := by
      simpa only [Metric.mem_closedBall, Real.dist_eq, not_le] using hx
    have harg : x + z - c = x - (c - z) := by ring
    rwa [harg]
  have hb (x : ℝ) : |f (x + a) - f (x + b)| ≤ u a x + u b x := by
    by_cases ha : x ∈ Metric.closedBall (c - a) w <;>
      by_cases hb : x ∈ Metric.closedBall (c - b) w
    · simp only [u, Set.indicator_of_mem ha, Set.indicator_of_mem hb]
      linarith [he x]
    · simpa only [u, Set.indicator_of_mem ha, Set.indicator_of_notMem hb, add_zero] using he x
    · simpa only [u, Set.indicator_of_notMem ha, Set.indicator_of_mem hb, zero_add] using he x
    · simp only [u, Set.indicator_of_notMem ha, Set.indicator_of_notMem hb,
        hz a x ha, hz b x hb, sub_self, abs_zero, add_zero, le_refl]
  calc
    _ ≤ ∫ x, u a x + u b x := integral_mono_of_nonneg
      (Filter.Eventually.of_forall (fun x => abs_nonneg _)) ((hi a).add (hi b))
      (Filter.Eventually.of_forall hb)
    _ = _ := by
      rw [integral_add (hi a) (hi b)]
      simp only [u, integral_indicator_const D measurableSet_closedBall,
        Real.volume_real_closedBall hw, smul_eq_mul]
      ring

theorem affineProbabilityProfile_translation_l1 (c a b : ℝ) {w : ℝ} (hw : 0 < w) :
    (∫ x, |affineProbabilityProfile c w (x + a) - affineProbabilityProfile c w (x + b)|) ≤
      (4 * (probabilityProfileLipschitz : ℝ) / w) * |a - b| := by
  let D := w⁻¹ * (probabilityProfileLipschitz : ℝ) * (|a - b| / w)
  have he (x : ℝ) : |affineProbabilityProfile c w (x + a) -
      affineProbabilityProfile c w (x + b)| ≤ D := by
    rw [affineProbabilityProfile, affineProbabilityProfile, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.mpr hw)]
    have h := smoothProbabilityProfile_lipschitz.norm_sub_le ((x + a - c) / w) ((x + b - c) / w)
    have hd : (x + a - c) / w - (x + b - c) / w = (a - b) / w := by ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hd, abs_div, abs_of_pos hw] at h
    exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hw.le)).trans_eq (by dsimp [D]; ring)
  have h := scalar_translation_l1_of_support (affineProbabilityProfile c w) c a b hw.le
    (show 0 ≤ D by dsimp [D]; positivity) (affineProbabilityProfile_zero c hw) he
  refine h.trans_eq ?_
  dsimp [D]
  field_simp [hw.ne']

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.JoinedCoefficientProfile
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

noncomputable def joinedCoefficientProfile {J N : Type*}
    (f : (J → ℝ) → ℝ) (g : (N → ℝ) → ℝ) (x : J ⊕ N → ℝ) : ℝ :=
  f (fun j => x (.inl j)) * g (fun n => x (.inr n))

theorem joinedCoefficientProfile_nonneg {J N : Type*}
    {f : (J → ℝ) → ℝ} {g : (N → ℝ) → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ y, 0 ≤ g y) (x) :
    0 ≤ joinedCoefficientProfile f g x := mul_nonneg (hf _) (hg _)

theorem joinedCoefficientProfile_lipschitz {J N : Type*} [Fintype J] [Fintype N]
    {f : (J → ℝ) → ℝ} {g : (N → ℝ) → ℝ} (H Q K L : ℝ≥0)
    (hf : LipschitzWith K f) (hg : LipschitzWith L g)
    (hfr : ∀ x, f x ∈ Set.Icc (0 : ℝ) H) (hgr : ∀ y, g y ∈ Set.Icc (0 : ℝ) Q) :
    LipschitzWith (Q*K+H*L) (joinedCoefficientProfile f g) :=
  splitInputProfile_lipschitz (binaryDensity_lipschitz f g H Q K L hfr hgr hf hg)

theorem joinedCoefficientProfile_zero_outside {J N : Type*} [Fintype J] [Fintype N]
    {f : (J → ℝ) → ℝ} {g : (N → ℝ) → ℝ} {R S : ℝ}
    (hfs : ∀ x, R < ‖x‖ → f x = 0) (hgs : ∀ y, S < ‖y‖ → g y = 0) :
    ∀ x, max R S < ‖x‖ → joinedCoefficientProfile f g x = 0 := by
  intro x hx
  rw [← splitCoordinates_norm x, Prod.norm_def] at hx
  rcases lt_max_iff.mp hx with h | h
  · exact mul_eq_zero_of_left (hfs _ ((le_max_left R S).trans_lt h)) _
  · exact mul_eq_zero_of_right _ (hgs _ ((le_max_right R S).trans_lt h))

theorem joinedCoefficientProfile_integrable {J N : Type*} [Fintype J] [Fintype N]
    {f : (J → ℝ) → ℝ} {g : (N → ℝ) → ℝ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (joinedCoefficientProfile f g) :=
  (volume_measurePreserving_sumPiEquivProdPi (fun _ : J ⊕ N => ℝ)).integrable_comp_of_integrable
    (binaryDensity_integrable hf hg)

theorem joinedCoefficientProfile_measure {J N : Type*} [Fintype J] [Fintype N]
    (f : (J → ℝ) → ℝ) (g : (N → ℝ) → ℝ)
    (hf : Measurable f) (hg : Measurable g) (hf0 : ∀ x, 0 ≤ f x) :
    ((realDensityMeasure volume f).prod (realDensityMeasure volume g)).map
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : J ⊕ N => ℝ)).symm =
      realDensityMeasure volume (joinedCoefficientProfile f g) := by
  rw [binaryDensity_measure volume volume f g hf hg hf0,
    ← Measure.volume_eq_prod,
    realDensityMeasure_map_equiv,
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : J ⊕ N => ℝ)).map_eq]
  rfl

theorem affineProductProfile_joined {J N : Type*} [Fintype J] [Fintype N]
    (c w : J ⊕ N → ℝ) :
    affineProductProfile c w = joinedCoefficientProfile
      (affineProductProfile (fun j => c (.inl j)) (fun j => w (.inl j)))
      (affineProductProfile (fun n => c (.inr n)) (fun n => w (.inr n))) := by
  funext x
  simp only [affineProductProfile, joinedCoefficientProfile, Fintype.prod_sum_type]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AffineProfileTranslationL1
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

theorem affineProductProfile_translation_l1 {I : Type*} [Fintype I]
    (c w : I → ℝ) {δ : ℝ} (hδ : 0 < δ) (hw : ∀ i, δ ≤ w i) (a b : I → ℝ) :
    (∫ x, |affineProductProfile c w (x + a) - affineProductProfile c w (x + b)|) ≤
      (Fintype.card I * (4 * (probabilityProfileLipschitz : ℝ) / δ)) * dist a b := by
  classical
  have hwp (i) : 0 < w i := hδ.trans_le (hw i)
  have hi (z : I → ℝ) (i) : Integrable (fun x => affineProbabilityProfile (c i) (w i) (x + z i)) :=
    (affineProbabilityProfile_integrable (c i) (hwp i)).comp_add_right (z i)
  have hm (z : I → ℝ) (i) : (∫ x, affineProbabilityProfile (c i) (w i) (x + z i)) = 1 := by
    rw [integral_add_right_eq_self, affineProbabilityProfile_integral (c i) (hwp i)]
  have h := product_density_l1_le_sum
    (fun i x => affineProbabilityProfile (c i) (w i) (x + a i))
    (fun i x => affineProbabilityProfile (c i) (w i) (x + b i))
    (hi a) (hi b) (fun i _ => affineProbabilityProfile_nonneg (c i) (hwp i) _)
    (fun i _ => affineProbabilityProfile_nonneg (c i) (hwp i) _) (hm a) (hm b)
  change (∫ x, |affineProductProfile c w (x + a) - affineProductProfile c w (x + b)|) ≤ _ at h
  refine h.trans ?_
  calc
    _ ≤ ∑ _i : I, (4 * (probabilityProfileLipschitz : ℝ) / δ) * dist a b := by
      apply Finset.sum_le_sum
      intro i _
      apply (affineProbabilityProfile_translation_l1 (c i) (a i) (b i) (hwp i)).trans
      apply mul_le_mul
      · exact div_le_div_of_nonneg_left (by positivity) hδ (hw i)
      · simpa only [Real.dist_eq] using dist_le_pi_dist a b i
      · exact abs_nonneg _
      · positivity
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.CoefficientDensitySplit
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped Matrix

noncomputable def selectedSplitCoefficients {I J N : Type*} [Fintype I]
    (s : I ↪ J) (p : (UnselectedColumn s ⊕ N → ℝ) × (I → ℝ)) : J ⊕ N → ℝ :=
  Sum.elim (selectedCoefficientEquiv s ℝ ((fun j => p.1 (.inl j)), p.2))
    (fun n => p.1 (.inr n))

theorem selectedSplitCoefficients_measurable {I J N : Type*}
    [Fintype I] [Fintype J] [Fintype N] (s : I ↪ J) :
    Measurable (selectedSplitCoefficients (N := N) s) := by
  change Measurable ((MeasurableEquiv.sumPiEquivProdPi (fun _ : J ⊕ N => ℝ)).symm ∘
    (Prod.map (selectedCoefficientMeasurableEquiv s) id ∘
      splitFreeCoordinates I (UnselectedColumn s) N))
  exact (MeasurableEquiv.measurable _).comp
    (((selectedCoefficientMeasurableEquiv s).measurable.prodMap measurable_id).comp
      (splitFreeCoordinates I (UnselectedColumn s) N).measurable)

theorem selectedSplitCoefficients_law {I J N : Type*}
    [Fintype I] [Fintype J] [Fintype N] (s : I ↪ J)
    (f : (J → ℝ) → ℝ) (g : (N → ℝ) → ℝ)
    (hf : Measurable f) (hg : Measurable g) (hfi : Integrable f) (hgi : Integrable g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) :
    (realDensityMeasure volume (splitFreeProfile (selectedCoefficientProfile s f) g)).map
        (selectedSplitCoefficients s) =
      realDensityMeasure volume (joinedCoefficientProfile f g) := by
  let : IsFiniteMeasure (realDensityMeasure volume (selectedCoefficientProfile s f)) :=
    realDensityMeasure_finite _ _ (selectedCoefficientProfile_integrable s hfi)
      (selectedCoefficientProfile_nonneg s hf0)
  let : IsFiniteMeasure (realDensityMeasure volume g) := realDensityMeasure_finite _ _ hgi hg0
  have hsel : Measurable (selectedCoefficientProfile s f) :=
    hf.comp (selectedCoefficientMeasurableEquiv s).measurable
  have hprod := (selectedCoefficientMeasurableEquiv s).measurable.prodMap
    (measurable_id : Measurable (id : (N → ℝ) → (N → ℝ)))
  change Measure.map ((MeasurableEquiv.sumPiEquivProdPi (fun _ : J ⊕ N => ℝ)).symm ∘
    (Prod.map (selectedCoefficientMeasurableEquiv s) id ∘
      splitFreeCoordinates I (UnselectedColumn s) N)) _ = _
  rw [← Measure.map_map (MeasurableEquiv.measurable _) (hprod.comp (MeasurableEquiv.measurable _)),
    ← Measure.map_map hprod (MeasurableEquiv.measurable _),
    splitFreeProfile_measure _ _ hsel hg (selectedCoefficientProfile_nonneg s hf0),
    ← Measure.map_prod_map _ _ (selectedCoefficientMeasurableEquiv s).measurable measurable_id,
    selectedCoefficientProfile_measure s f, Measure.map_id,
    joinedCoefficientProfile_measure f g hf hg hf0]

theorem selectedSplitCoefficients_matrix {I J N : Type*}
    [Fintype I] [Fintype J] [Fintype N]
    (A : Matrix I J ℝ) (C : Matrix I N ℝ) (s : I ↪ J)
    (p : (UnselectedColumn s ⊕ N → ℝ) × (I → ℝ)) :
    Matrix.fromCols A C *ᵥ selectedSplitCoefficients s p =
      A.submatrix id s *ᵥ p.2 + remainingMatrixColumns A s *ᵥ (fun j => p.1 (.inl j)) +
        C *ᵥ (fun n => p.1 (.inr n)) := by
  rw [Matrix.fromCols_mulVec]
  change A *ᵥ selectedCoefficientEquiv s ℝ ((fun j => p.1 (.inl j)), p.2) + _ = _
  rw [selectedCoefficient_matrix_apply]
  rfl

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped Matrix

theorem selectedSplitCoefficients_normalized_matrix {I J N : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype N] [DecidableEq N]
    (A : Matrix I J ℤ) (C : Matrix I N ℤ) (s : I ↪ J) (hA : (A.submatrix id s).det ≠ 0)
    (S : J → ℝ) (T : N → ℝ) (P : I → ℝ) (hS : ∀ j, 0 < S j) (hP : ∀ i, 0 < P i)
    (p : (UnselectedColumn s ⊕ N → ℝ) × (I → ℝ)) :
    normalizedIntegerColumns (Matrix.fromCols A C) (Sum.elim S T) P *ᵥ selectedSplitCoefficients s p =
      normalizedPivotEquiv (A.submatrix id s) hA (fun i => S (s i)) P (fun i => hS (s i)) hP p.2 +
        splitFreeColumns
          (matrixSupCLM (normalizedIntegerColumns (remainingMatrixColumns A s) (fun j => S j.val) P))
          (matrixSupCLM (normalizedIntegerColumns C T P)) p.1 := by
  have he (x : I → ℝ) :
      normalizedPivotEquiv (A.submatrix id s) hA (fun i => S (s i)) P (fun i => hS (s i)) hP x =
        normalizedIntegerPivot (A.submatrix id s) (fun i => S (s i)) P *ᵥ x := by
    change (normalizedPivotEquiv _ _ _ _ _ _).toContinuousLinearMap x = _
    rw [normalizedPivotEquiv_coe, matrixSupCLM_apply]
  rw [normalizedIntegerColumns_fromCols, selectedSplitCoefficients_matrix,
    normalizedIntegerColumns_submatrix, ← normalized_remainingMatrixColumns,
    he, splitFreeColumns_apply, matrixSupCLM_apply, matrixSupCLM_apply]
  exact add_assoc _ _ _

theorem coefficientSplitDensity_law {I J N : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype N] [DecidableEq N]
    (A : Matrix I J ℤ) (C : Matrix I N ℤ) (s : I ↪ J) (hA : (A.submatrix id s).det ≠ 0)
    (S : J → ℝ) (T : N → ℝ) (P : I → ℝ) (hS : ∀ j, 0 < S j) (hP : ∀ i, 0 < P i)
    (f : (J → ℝ) → ℝ) (g : (N → ℝ) → ℝ) (hf : Continuous f) (hg : Continuous g)
    {R Q : ℝ} (hfs : ∀ x, R < ‖x‖ → f x = 0) (hgs : ∀ y, Q < ‖y‖ → g y = 0)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ y, 0 ≤ g y) :
    (realDensityMeasure volume (joinedCoefficientProfile f g)).map
      (fun x => normalizedIntegerColumns (Matrix.fromCols A C) (Sum.elim S T) P *ᵥ x) =
      realDensityMeasure volume
        (pivotOutputDensity
          (normalizedPivotEquiv (A.submatrix id s) hA (fun i => S (s i)) P (fun i => hS (s i)) hP)
          (splitFreeColumns
            (matrixSupCLM (normalizedIntegerColumns (remainingMatrixColumns A s) (fun j => S j.val) P))
            (matrixSupCLM (normalizedIntegerColumns C T P)))
          (splitFreeProfile (selectedCoefficientProfile s f) g)) := by
  have hF : Measurable (fun x => normalizedIntegerColumns (Matrix.fromCols A C) (Sum.elim S T) P *ᵥ x) :=
    (matrixSupCLM _).continuous.measurable
  have hsel : Continuous (selectedCoefficientProfile s f) :=
    hf.comp (selectedCoefficientEquiv_lipschitz s).continuous
  rw [← selectedSplitCoefficients_law s f g hf.measurable hg.measurable
    (compactBox_integrable f hf R hfs) (compactBox_integrable g hg Q hgs) hf0 hg0,
    Measure.map_map hF (selectedSplitCoefficients_measurable s)]
  have he := funext (selectedSplitCoefficients_normalized_matrix A C s hA S T P hS hP)
  change (fun p => normalizedIntegerColumns (Matrix.fromCols A C) (Sum.elim S T) P *ᵥ
    selectedSplitCoefficients s p) = _ at he
  rw [show (fun x => normalizedIntegerColumns (Matrix.fromCols A C) (Sum.elim S T) P *ᵥ x) ∘
      selectedSplitCoefficients s = _ from he]
  exact pivotOutputDensity_law _ _
    (splitFreeProfile_integrable hsel hg (selectedCoefficientProfile_zero_outside s hfs) hgs)
    (splitFreeProfile_nonneg (selectedCoefficientProfile_nonneg s hf0) hg0)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

theorem selectedCoefficientDensity_split {I J N : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype N] [DecidableEq N]
    (A : Matrix I J ℤ) (C : Matrix I N ℤ) (s : I ↪ J) (hA : (A.submatrix id s).det ≠ 0)
    (hfull : ((Matrix.fromCols A C).submatrix id (s.trans Function.Embedding.inl)).det ≠ 0)
    (S : J → ℝ) (T : N → ℝ) (P : I → ℝ) (hS : ∀ j, 0 < S j) (hT : ∀ n, 0 < T n)
    (hP : ∀ i, 0 < P i)
    (f : (J → ℝ) → ℝ) (g : (N → ℝ) → ℝ) (R Q H V K L : ℝ≥0)
    (hf : LipschitzWith K f) (hg : LipschitzWith L g)
    (hfr : ∀ x, f x ∈ Set.Icc (0 : ℝ) H) (hgr : ∀ y, g y ∈ Set.Icc (0 : ℝ) V)
    (hfs : ∀ x, (R : ℝ) < ‖x‖ → f x = 0) (hgs : ∀ y, (Q : ℝ) < ‖y‖ → g y = 0) :
    selectedCoefficientDensity (Matrix.fromCols A C) (s.trans Function.Embedding.inl) hfull
      (Sum.elim S T) P (Sum.rec hS hT) hP (joinedCoefficientProfile f g) =
      pivotOutputDensity
        (normalizedPivotEquiv (A.submatrix id s) hA (fun i => S (s i)) P (fun i => hS (s i)) hP)
        (splitFreeColumns
          (matrixSupCLM (normalizedIntegerColumns (remainingMatrixColumns A s) (fun j => S j.val) P))
          (matrixSupCLM (normalizedIntegerColumns C T P)))
        (splitFreeProfile (selectedCoefficientProfile s f) g) := by
  have hj := joinedCoefficientProfile_lipschitz H V K L hf hg hfr hgr
  have hjs := joinedCoefficientProfile_zero_outside hfs hgs
  have hfcap : ∀ x, ‖f x‖ ≤ H := fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hfr x).1]
    exact (hfr x).2
  have hgcap : ∀ y, ‖g y‖ ≤ V := fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hgr y).1]
    exact (hgr y).2
  have hsplit := splitFreeProfile_lipschitz (selectedCoefficientProfile_lipschitz s hf) hg
    (selectedCoefficientProfile_norm_le s hfcap) hgcap
  have hss := splitFreeProfile_zero_outside (selectedCoefficientProfile_zero_outside s hfs) hgs
  have hj0 := joinedCoefficientProfile_nonneg (fun x => (hfr x).1) (fun y => (hgr y).1)
  have hs0 := splitFreeProfile_nonneg (selectedCoefficientProfile_nonneg s (fun x => (hfr x).1))
    (fun y => (hgr y).1)
  apply continuousDensity_eq_of_measure_eq
    (pivotOutputDensity_lipschitz _ _ (max R Q) _
      (selectedCoefficientProfile_lipschitz _ hj) (selectedCoefficientProfile_zero_outside _ hjs)).continuous
    (pivotOutputDensity_lipschitz _ _ (max R Q) _ hsplit hss).continuous
    (pivotOutputDensity_nonneg _ _ (selectedCoefficientProfile_nonneg _ hj0))
    (pivotOutputDensity_nonneg _ _ hs0)
  exact (selectedCoefficientDensity_law _ _ hfull (Sum.elim S T) P (Sum.rec hS hT) hP _
    (joinedCoefficientProfile_integrable
      (compactBox_integrable f hf.continuous R hfs) (compactBox_integrable g hg.continuous Q hgs)) hj0).symm.trans
    (coefficientSplitDensity_law A C s hA S T P hS hP f g hf.continuous hg.continuous hfs hgs
      (fun x => (hfr x).1) (fun y => (hgr y).1))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SelectedProfileTranslationL1
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

theorem selectedCoefficientProfile_translation_l1 {I J : Type*} [Fintype I] [Fintype J]
    (s : I ↪ J) (f : (J → ℝ) → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hm : ∀ a b, (∫ x, |f (x + a) - f (x + b)|) ≤ D * dist a b)
    (a b : (UnselectedColumn s → ℝ) × (I → ℝ)) :
    (∫ p, |selectedCoefficientProfile s f (p + a) - selectedCoefficientProfile s f (p + b)|) ≤
      D * dist a b := by
  have hadd (u v : (UnselectedColumn s → ℝ) × (I → ℝ)) :
      selectedCoefficientEquiv s ℝ (u + v) =
        selectedCoefficientEquiv s ℝ u + selectedCoefficientEquiv s ℝ v := by
    funext j
    simp only [selectedCoefficientEquiv_apply, Pi.add_apply]
    cases (selectedFreeFirstEquiv s).symm j <;> rfl
  have he : (fun p => |selectedCoefficientProfile s f (p + a) -
      selectedCoefficientProfile s f (p + b)|) = selectedCoefficientProfile s
        (fun x => |f (x + selectedCoefficientEquiv s ℝ a) - f (x + selectedCoefficientEquiv s ℝ b)|) := by
    funext p
    simp only [selectedCoefficientProfile, Function.comp_apply, hadd]
  rw [he, selectedCoefficientProfile_integral]
  apply (hm _ _).trans
  apply mul_le_mul_of_nonneg_left _ hD
  simpa only [NNReal.coe_one, one_mul] using (selectedCoefficientEquiv_lipschitz s).dist_le_mul a b

theorem affineSelectedPivot_translation_l1 {I J : Type*} [Fintype I] [Fintype J]
    (s : I ↪ J) (A : (I → ℝ) ≃L[ℝ] (I → ℝ))
    (B : (UnselectedColumn s → ℝ) →L[ℝ] (I → ℝ))
    (c w : J → ℝ) {δ : ℝ} (hδ : 0 < δ) (hw : ∀ j, δ ≤ w j) (a b : I → ℝ) :
    (∫ v, |pivotOutputDensity A B (selectedCoefficientProfile s (affineProductProfile c w)) (v + a) -
      pivotOutputDensity A B (selectedCoefficientProfile s (affineProductProfile c w)) (v + b)|) ≤
      ((Fintype.card J * (4 * (probabilityProfileLipschitz : ℝ) / δ)) *
        ‖A.symm.toContinuousLinearMap‖) * dist a b := by
  have hi := selectedCoefficientProfile_integrable s
    (affineProductProfile_integrable c w (fun j => hδ.trans_le (hw j)))
  apply (pivotOutputDensity_translation_l1 A B _ hi a b).trans
  have he := selectedCoefficientProfile_translation_l1 s (affineProductProfile c w)
    (D := Fintype.card J * (4 * (probabilityProfileLipschitz : ℝ) / δ))
    (by positivity) (affineProductProfile_translation_l1 c w hδ hw)
    (0, A.symm a) (0, A.symm b)
  apply he.trans
  have hd : dist (A.symm a) (A.symm b) ≤ ‖A.symm.toContinuousLinearMap‖ * dist a b := by
    rw [dist_eq_norm, ← map_sub, dist_eq_norm]
    exact A.symm.toContinuousLinearMap.le_opNorm _
  simp only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (by ring)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CoordinateProductCap
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

def coordinateJoin {D X : Type*} [DecidableEq D] (j : D)
    (tail : {d : D // d ≠ j} → X) (x : X) : D → X :=
  fun d => if h : d = j then x else tail ⟨d,h⟩

@[simp] theorem coordinateJoin_pivot {D X : Type*} [DecidableEq D] (j : D)
    (tail : {d : D // d ≠ j} → X) (x : X) : coordinateJoin j tail x j = x := by
  simp [coordinateJoin]

@[simp] theorem coordinateJoin_other {D X : Type*} [DecidableEq D] (j : D)
    (tail : {d : D // d ≠ j} → X) (x : X) (d : {d : D // d ≠ j}) :
    coordinateJoin j tail x d.val = tail d := by
  simp [coordinateJoin, d.property]

theorem coordinateJoin_eta {D X : Type*} [DecidableEq D] (j : D) (z : D → X) :
    coordinateJoin j (fun d => z d.val) (z j) = z := by
  funext d
  by_cases h : d = j <;> simp [coordinateJoin, h]

theorem coordinateJoin_injective {D X : Type*} [DecidableEq D] (j : D)
    (tail : {d : D // d ≠ j} → X) : Function.Injective (coordinateJoin j tail) := by
  intro x y h
  simpa only [coordinateJoin_pivot] using congrFun h j

theorem independentProductPMF_coordinate_split {D X : Type*} [Fintype D] [DecidableEq D]
    [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : D → PMF X) (j : D) :
    independentProductPMF p =
      (independentProductPMF (fun d : {d : D // d ≠ j} => p d.val)).bind
        (fun tail => (p j).map (coordinateJoin j tail)) := by
  ext z
  let tail := fun d : {d : D // d ≠ j} => z d.val
  have hz : coordinateJoin j tail (z j) = z := coordinateJoin_eta j z
  rw [← hz, PMF.bind_apply, tsum_eq_single tail]
  · rw [pmf_map_injective_at _ _ (coordinateJoin_injective j tail)]
    simp only [independentProductPMF_apply]
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ j]
    simp only [coordinateJoin_pivot, coordinateJoin_other]
    exact mul_comm _ _
  · intro other hother
    have hr : coordinateJoin j tail (z j) ∉ Set.range (coordinateJoin j other) := by
      rintro ⟨x, he⟩
      apply hother
      funext d
      simpa only [coordinateJoin_other] using congrFun he d.val
    rw [pmf_map_zero_off_range _ _ _ hr, mul_zero]

theorem independentProductPMF_coordinate_cap {D X Y : Type*} [Fintype D] [DecidableEq D]
    [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : D → PMF X) (j : D) (f : (D → X) → Y)
    (hf : ∀ tail, Function.Injective (fun x => f (coordinateJoin j tail x)))
    {C : ℝ} (hC : 0 ≤ C) (hp : ∀ x, (p j x).toReal ≤ C) (y : Y) :
    ((independentProductPMF p).map f y).toReal ≤ C := by
  rw [independentProductPMF_coordinate_split p j, PMF.map_bind]
  simp_rw [PMF.map_comp]
  exact pmf_bind_injective_toReal_cap _ _ _ hf hC hp y

theorem shiftedSmoothProductPMF_coordinate_cap {D Y : Type*} [Fintype D] [DecidableEq D]
    (a S : D → ℝ) (hS : ∀ d, 0 < S d) (hZ : 0 < shiftedSmoothProductMass a S)
    (j : D) (f : (D → ℤ) → Y)
    (hf : ∀ tail, Function.Injective (fun x => f (coordinateJoin j tail x)))
    (hscale : 8*(probabilityProfileLipschitz : ℝ) ≤ S j) (y : Y) :
    ((shiftedSmoothProductPMF a S hS hZ).map f y).toReal ≤ 2/S j := by
  rw [shiftedSmoothProductPMF_eq_independent]
  exact independentProductPMF_coordinate_cap _ j f hf (div_nonneg (by norm_num) (hS j).le)
    (fun x => shiftedSmoothCoefficientPMF_le (a j) hscale x) y

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.UniformImageLawCongruence
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Classical Matrix

theorem uniformPMF_map_hom_eq_of_range_eq {G G' H : Type*}
    [AddCommGroup G] [AddCommGroup G'] [AddCommGroup H]
    [Fintype G] [Fintype G'] [Fintype H]
    (f : G →+ H) (g : G' →+ H) (h : f.range = g.range) :
    (PMF.uniformOnFinite G).map f = (PMF.uniformOnFinite G').map g := by
  ext y
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  simp only [uniformPMF_map_hom_image, h]

theorem integerResidueMatrix_range_eq_of_integer_range_eq
    {I J K : Type*} [Fintype J] [Fintype K]
    (A : Matrix I J ℤ) (B : Matrix I K ℤ)
    (h : A.mulVecLin.range = B.mulVecLin.range) (d : ℕ) :
    (integerResidueMatrix A d).mulVecLin.toAddMonoidHom.range =
      (integerResidueMatrix B d).mulVecLin.toAddMonoidHom.range := by
  ext y
  change (∃ x, integerResidueMatrix A d *ᵥ x = y) ↔
    (∃ x, integerResidueMatrix B d *ᵥ x = y)
  rw [← integerMatrixResidue_mem, ← integerMatrixResidue_mem, h]

theorem uniformResidueMatrix_law_eq_of_integer_range_eq
    {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (A : Matrix I J ℤ) (B : Matrix I K ℤ)
    (h : A.mulVecLin.range = B.mulVecLin.range) (d : ℕ) [NeZero d] :
    (PMF.uniformOnFinite (J → ZMod d)).map (fun x => integerResidueMatrix A d *ᵥ x) =
      (PMF.uniformOnFinite (K → ZMod d)).map (fun x => integerResidueMatrix B d *ᵥ x) :=
  uniformPMF_map_hom_eq_of_range_eq
    (integerResidueMatrix A d).mulVecLin.toAddMonoidHom
    (integerResidueMatrix B d).mulVecLin.toAddMonoidHom
    (integerResidueMatrix_range_eq_of_integer_range_eq A B h d)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SquarefreeStructureHeight
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

def squarefreeStructureHeight (n H : ℕ) : ℕ :=
  (n + 1) * (rationalSolveHeight n H * squarefreeBracketHeight n H) ^ n

namespace MultidegreeLieFiltration

variable {ι σ ν L : Type*} [Fintype ι] [Fintype σ] [Fintype ν] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)
  {κ : SquarefreeIndex ι → Type*} [∀ a, Fintype (κ a)]
  (b : ∀ a, Basis (κ a) ℚ (F.squarefreeCoefficientLayer π a))
  (e : Basis ν ℚ L) {H : ℕ} (hH : 1 ≤ H)
  (hb : ∀ a j k, RationalHeightLE (e.repr (b a j).val k) H)
  (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H)

include hH hb hc

theorem squarefreeBasis_structure_height
    (hκ : ∀ a, Fintype.card (κ a) ≤ Fintype.card ν) (x y z : Σ a, κ a) :
    RationalHeightLE (lieStructureConstants (F.squarefreeBasis π b) x y z)
      (squarefreeStructureHeight (Fintype.card ν) H) := by
  change RationalHeightLE ((F.squarefreeBasis π b).repr
    ⁅F.squarefreeBasis π b x, F.squarefreeBasis π b y⁆ z) _
  rw [F.squarefreeBasis_repr]
  have h := submodule_basis_coordinate_height (F.squarefreeCoefficientLayer π z.1) (b z.1) e hH
    (fun i j => hb z.1 j i)
    (F.squarefreeAlgebraEquiv π ⁅F.squarefreeBasis π b x, F.squarefreeBasis π b y⁆ z.1)
    (fun k => F.squarefreeBasis_bracket_coefficient_height π b e hH hb hc x y z.1 k) z.2
  apply h.mono
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul_right _ (rationalSolveHeight_mono hH (hκ z.1))) _)

end MultidegreeLieFiltration

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.CoefficientGridRate
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Matrix

theorem mem_rectangularWeightIndices_zero_of_norm_le {I : Type*} [Fintype I]
    (P : I → ℝ) (hP : ∀ i, 0 < P i) {T : ℝ} (v : I → ℤ)
    (hv : ‖fun i => (v i : ℝ) / P i‖ ≤ T) :
    v ∈ rectangularWeightIndices (fun _ => 0) P T := by
  classical
  apply Fintype.mem_piFinset.mpr
  intro i
  have hi : |(v i : ℝ) / P i| ≤ T :=
    (norm_le_pi_norm (fun j => (v j : ℝ) / P j) i).trans hv
  obtain ⟨hlo, hhi⟩ := abs_le.mp hi
  apply Finset.mem_Icc.mpr
  exact ⟨Int.ceil_le.mpr (by nlinarith [(le_div_iff₀ (hP i)).mp hlo]),
    Int.le_floor.mpr (by nlinarith [(div_le_iff₀ (hP i)).mp hhi])⟩

theorem coefficientImagePMF_zero_off_box {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℤ) (S : J → ℝ) (P : I → ℝ)
    (hS : ∀ j, 0 < S j) (hP : ∀ i, 0 < P i)
    (f : (J → ℝ) → ℝ) (hf0 : ∀ x, 0 ≤ f x) {R T : ℝ}
    (hs : ∀ x, R < ‖x‖ → f x = 0) (hZ : 0 < coefficientWeightSum f S)
    (hbox : ‖matrixSupCLM (normalizedIntegerColumns A S P)‖ * R ≤ T)
    (v : I → ℤ) (hv : v ∉ rectangularWeightIndices (fun _ => 0) P T) :
    coefficientImagePMF A f hf0 S hS hs hZ v = 0 := by
  apply (PMF.apply_eq_zero_iff _ v).mpr
  intro hm
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
  have hzn : ‖fun j => (z j : ℝ) / S j‖ ≤ R := by
    by_contra! hn
    have hzero := hs _ hn
    have hpos := ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hz)
      (PMF.apply_ne_top _ _)
    rw [coefficientPMF_apply] at hpos
    change 0 < f (fun j => (z j : ℝ) / S j) / coefficientWeightSum f S at hpos
    rw [hzero, zero_div] at hpos
    exact (lt_irrefl 0) hpos
  apply hv
  apply mem_rectangularWeightIndices_zero_of_norm_le P hP
  rw [← normalizedIntegerColumns_mulVec A S P (fun j => (hS j).ne') z,
    ← matrixSupCLM_apply]
  exact ((matrixSupCLM (normalizedIntegerColumns A S P)).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left hzn (norm_nonneg _)).trans hbox)

theorem coefficientImageMask_zero_off_box {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℤ) (s : I ↪ J) (hA : (A.submatrix id s).det ≠ 0)
    (S : J → ℝ) (P : I → ℝ) (hS : ∀ j, 0 < S j) (hP : ∀ i, 0 < P i)
    (f : (J → ℝ) → ℝ) {R T : ℝ} (hs : ∀ x, R < ‖x‖ → f x = 0)
    (hbox : (‖matrixSupCLM (normalizedIntegerPivot (A.submatrix id s)
        (fun i => S (s i)) P)‖ +
      ‖matrixSupCLM (normalizedIntegerColumns (remainingMatrixColumns A s)
        (fun j => S j.val) P)‖) * R ≤ T)
    (v : I → ℤ) (hv : v ∉ rectangularWeightIndices (fun _ => 0) P T) :
    coefficientImageMask A P (selectedCoefficientDensity A s hA S P hS hP f) v = 0 := by
  classical
  have hn : T < ‖fun i => (v i : ℝ) / P i‖ := lt_of_not_ge (fun hn =>
    hv (mem_rectangularWeightIndices_zero_of_norm_le P hP v hn))
  have hd : selectedCoefficientDensity A s hA S P hS hP f
      (fun i => (v i : ℝ) / P i) = 0 := by
    apply pivotOutputDensity_zero_outside _ _ (selectedCoefficientProfile_zero_outside s hs)
    rw [normalizedPivotEquiv_coe]
    exact hbox.trans_lt hn
  simp only [coefficientImageMask, hd, mul_zero, ite_self]

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators NNReal

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

noncomputable def coefficientGridProxy (A : Matrix I J ℤ) (s : I ↪ J)
    (hA : (A.submatrix id s).det ≠ 0) (S : J → ℝ) (P : I → ℝ)
    (hS : ∀ j, 0 < S j) (hP : ∀ i, 0 < P i) (f : (J → ℝ) → ℝ) (v : I → ℤ) : ℝ :=
  coefficientImageMask A P (selectedCoefficientDensity A s hA S P hS hP f) v / ∏ i, P i

theorem coefficientGridProxy_nonneg (A : Matrix I J ℤ) (s : I ↪ J)
    (hA : (A.submatrix id s).det ≠ 0) (S : J → ℝ) (P : I → ℝ)
    (hS : ∀ j, 0 < S j) (hP : ∀ i, 0 < P i)
    (f : (J → ℝ) → ℝ) (hf0 : ∀ x, 0 ≤ f x) (v : I → ℤ) :
    0 ≤ coefficientGridProxy A s hA S P hS hP f v := by
  apply div_nonneg _ (Finset.prod_nonneg (fun i _ => (hP i).le))
  unfold coefficientImageMask
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (pivotOutputDensity_nonneg _ _
      (selectedCoefficientProfile_nonneg s hf0) _)
  · exact le_rfl

theorem coefficientGridProxy_integrable (A : Matrix I J ℤ) (s : I ↪ J)
    (hA : (A.submatrix id s).det ≠ 0) (S : J → ℝ) (P : I → ℝ)
    (hS : ∀ j, 0 < S j) (hP : ∀ i, 0 < P i)
    (f : (J → ℝ) → ℝ) {R T : ℝ} (hs : ∀ x, R < ‖x‖ → f x = 0)
    (hbox : (‖matrixSupCLM (normalizedIntegerPivot (A.submatrix id s)
        (fun i => S (s i)) P)‖ +
      ‖matrixSupCLM (normalizedIntegerColumns (remainingMatrixColumns A s)
        (fun j => S j.val) P)‖) * R ≤ T) :
    Integrable (coefficientGridProxy A s hA S P hS hP f) Measure.count := by
  apply count_integrable_of_zero_off_finset (rectangularWeightIndices (fun _ => 0) P T)
  intro v hv
  rw [coefficientGridProxy, coefficientImageMask_zero_off_box A s hA S P hS hP f hs hbox v hv,
    zero_div]

theorem coefficientImage_count_error (A : Matrix I J ℤ) (s : I ↪ J)
    (hA : (A.submatrix id s).det ≠ 0) (S : J → ℝ) (P : I → ℝ)
    (hS : ∀ j, 0 < S j) (hP : ∀ i, 0 < P i) (hP1 : ∀ i, 1 ≤ P i)
    (f : (J → ℝ) → ℝ) (hf0 : ∀ x, 0 ≤ f x) {R T E : ℝ}
    (hs : ∀ x, R < ‖x‖ → f x = 0) (hZ : 0 < coefficientWeightSum f S)
    (hT : 0 ≤ T)
    (hdiscrete : ‖matrixSupCLM (normalizedIntegerColumns A S P)‖ * R ≤ T)
    (hcontinuous : (‖matrixSupCLM (normalizedIntegerPivot (A.submatrix id s)
        (fun i => S (s i)) P)‖ +
      ‖matrixSupCLM (normalizedIntegerColumns (remainingMatrixColumns A s)
        (fun j => S j.val) P)‖) * R ≤ T)
    (he : ∀ v, |(∏ i, P i) * (coefficientImagePMF A f hf0 S hS hs hZ v).toReal -
      coefficientImageMask A P (selectedCoefficientDensity A s hA S P hS hP f) v| ≤ E) :
    (∫ v, |(coefficientImagePMF A f hf0 S hS hs hZ v).toReal -
      coefficientGridProxy A s hA S P hS hP f v| ∂Measure.count) ≤
      (2 * T + 1) ^ Fintype.card I * E := by
  apply rectangular_count_density_l1 (fun _ => 0) P hP1 hT
    ((abs_nonneg _).trans (he 0))
  · intro v hv
    rw [coefficientImagePMF_zero_off_box A S P hS hP f hf0 hs hZ hdiscrete v hv,
      ENNReal.toReal_zero]
  · exact coefficientImageMask_zero_off_box A s hA S P hS hP f hs hcontinuous
  · exact he

theorem coefficientImage_polynomial_l1 (A : Matrix I J ℤ) (s : I ↪ J)
    (hA : (A.submatrix id s).det ≠ 0) (S : J → ℝ) (P : I → ℝ)
    (hS : ∀ j, 0 < S j) (hP : ∀ i, 0 < P i) (hP1 : ∀ i, 1 ≤ P i)
    (f : (J → ℝ) → ℝ) (hf0 : ∀ x, 0 ≤ f x) {K : ℝ≥0} (hf : LipschitzWith K f)
    {R T G U V C L ρ H : ℝ} (h : ℕ) (hR : 0 ≤ R) (hT : 0 ≤ T)
    (hρ : 0 < ρ) (hH : 0 ≤ H)
    (hscale : ∀ j, ρ ≤ S j) (hsmall : ((A.submatrix id s).det.natAbs : ℝ) ≤ ρ)
    (hcoeff : ∀ i j, |(A i (s j) : ℝ)| ≤ C * L ^ h)
    (hsupport : ∀ x, R < ‖x‖ → f x = 0) (hmass : (∫ x, f x) = 1)
    (hsmallMass : (2 * R + 2) ^ (Fintype.card I + Fintype.card (UnselectedColumn s)) * K *
      (((A.submatrix id s).det.natAbs : ℝ) / ρ) ≤ 1 / 2)
    (hbound : ∀ x, ‖f x‖ ≤ H) (hindex : (A.mulVecLin.range.toAddSubgroup.index : ℝ) ≤ G)
    (hinv : ‖(matrixSupCLM (normalizedIntegerPivot (A.submatrix id s)
      (fun i => S (s i)) P)).inverse‖ ≤ U)
    (hcol : ‖matrixSupCLM (normalizedIntegerColumns (remainingMatrixColumns A s)
      (fun j => S j.val) P)‖ ≤ V)
    (hdiscrete : ‖matrixSupCLM (normalizedIntegerColumns A S P)‖ * R ≤ T)
    (hcontinuous : (‖matrixSupCLM (normalizedIntegerPivot (A.submatrix id s)
        (fun i => S (s i)) P)‖ +
      ‖matrixSupCLM (normalizedIntegerColumns (remainingMatrixColumns A s)
        (fun j => S j.val) P)‖) * R ≤ T) :
    ∃ hZ : 0 < coefficientWeightSum f S,
      (∫ v, |(coefficientImagePMF A f hf0 S hS hsupport hZ v).toReal -
        coefficientGridProxy A s hA S P hS hP f v| ∂Measure.count) ≤
        (2 * T + 1) ^ Fintype.card I *
          ((normalizedFiberErrorConstant (Fintype.card I) (Fintype.card (UnselectedColumn s))
            G U V R H K * ((Fintype.card I).factorial * C ^ Fintype.card I)) *
            L ^ (h * Fintype.card I) / ρ) := by
  obtain ⟨hZ, he⟩ := coefficientImage_polynomial_error A s hA S P hS hP f hf0 hf
    h hR hρ hH hscale hsmall hcoeff hsupport hmass hsmallMass hbound hindex hinv hcol
  exact ⟨hZ, coefficientImage_count_error A s hA S P hS hP hP1 f hf0 hsupport hZ
    hT hdiscrete hcontinuous he⟩

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

theorem normalized_selected_split_norm_le {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℤ) (s : I ↪ J) (S : J → ℝ) (P : I → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (he : ∀ i j, |normalizedIntegerColumns A S P i j| ≤ C) :
    ‖matrixSupCLM (normalizedIntegerPivot (A.submatrix id s) (fun i => S (s i)) P)‖ +
      ‖matrixSupCLM (normalizedIntegerColumns (remainingMatrixColumns A s)
        (fun j => S j.val) P)‖ ≤ Fintype.card J * C := by
  have hp : ‖matrixSupCLM (normalizedIntegerPivot (A.submatrix id s)
      (fun i => S (s i)) P)‖ ≤ Fintype.card I * C := by
    rw [← normalizedIntegerColumns_submatrix]
    exact matrixSupCLM_norm_le _ hC (fun i j => he i (s j))
  have hc : (Fintype.card I : ℝ) + Fintype.card (UnselectedColumn s) = Fintype.card J := by
    exact_mod_cast (show Fintype.card I + Fintype.card (UnselectedColumn s) = Fintype.card J from
      by simpa only [Fintype.card_sum] using Fintype.card_congr (selectedColumnEquiv s))
  calc
    _ ≤ Fintype.card I * C + Fintype.card (UnselectedColumn s) * C :=
      add_le_add hp (normalized_remainingMatrixColumns_norm A s S P hC he)
    _ = _ := by rw [← add_mul, hc]

def coefficientGridBoxFactor (i j : ℕ) (C R : ℝ) : ℝ :=
  (2 * (j * C * R) + 1) ^ i

theorem coefficientGridBoxFactor_pos (i j : ℕ) {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) :
    0 < coefficientGridBoxFactor i j C R := by
  unfold coefficientGridBoxFactor
  positivity

theorem coefficientImage_l1_of_control {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℤ) (s : I ↪ J) (S : J → ℝ) (hS : ∀ j, 0 < S j)
    {H L C U G : ℝ} (h : ℕ) (ctrl : CoefficientFiberControl A s S H L h C U G)
    (hH : 0 < H) (hH1 : 1 ≤ H) (hC : 0 ≤ C)
    (f : (J → ℝ) → ℝ) (hf0 : ∀ x, 0 ≤ f x) {R E : ℝ} (hR : 0 ≤ R)
    (hs : ∀ x, R < ‖x‖ → f x = 0) (hZ : 0 < coefficientWeightSum f S)
    (he : ∀ v, |H ^ Fintype.card I * (coefficientImagePMF A f hf0 S hS hs hZ v).toReal -
      coefficientImageMask A (fun _ => H)
        (selectedCoefficientDensity A s ctrl.det_ne_zero S (fun _ => H) hS (fun _ => hH) f) v| ≤ E) :
    (∫ v, |(coefficientImagePMF A f hf0 S hS hs hZ v).toReal -
      coefficientGridProxy A s ctrl.det_ne_zero S (fun _ => H) hS (fun _ => hH) f v|
        ∂Measure.count) ≤ coefficientGridBoxFactor (Fintype.card I) (Fintype.card J) C R * E := by
  apply coefficientImage_count_error A s ctrl.det_ne_zero S (fun _ => H) hS
    (fun _ => hH) (fun _ => hH1) f hf0 hs hZ (by positivity)
  · exact mul_le_mul_of_nonneg_right
      (matrixSupCLM_norm_le _ hC ctrl.normalized_entry_bound) hR
  · exact mul_le_mul_of_nonneg_right
      (normalized_selected_split_norm_le A s S (fun _ => H) hC ctrl.normalized_entry_bound) hR
  · simpa only [Finset.prod_const, Finset.card_univ] using he

theorem coefficientGridProxy_integrable_of_control {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℤ) (s : I ↪ J) (S : J → ℝ) (hS : ∀ j, 0 < S j)
    {H L C U G : ℝ} (h : ℕ) (ctrl : CoefficientFiberControl A s S H L h C U G)
    (hH : 0 < H) (hC : 0 ≤ C) (f : (J → ℝ) → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hs : ∀ x, R < ‖x‖ → f x = 0) :
    Integrable (coefficientGridProxy A s ctrl.det_ne_zero S (fun _ => H) hS (fun _ => hH) f)
      Measure.count :=
  coefficientGridProxy_integrable A s ctrl.det_ne_zero S (fun _ => H) hS (fun _ => hH) f hs
    (mul_le_mul_of_nonneg_right
      (normalized_selected_split_norm_le A s S (fun _ => H) hC ctrl.normalized_entry_bound) hR)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators NNReal

theorem coefficientImage_enormous_l1_of_control {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℤ) (s : I ↪ J) (S : J → ℝ) (hS : ∀ j, 0 < S j)
    {H L C U G : ℝ} (h : ℕ) (ctrl : CoefficientFiberControl A s S H L h C U G)
    (hL : 0 < L) (hH : 0 < H) (hH1 : 1 ≤ H) (hC : 0 ≤ C)
    (f : (J → ℝ) → ℝ) (hf0 : ∀ x, 0 ≤ f x) {K : ℝ≥0} (hf : LipschitzWith K f)
    {R Hcap : ℝ} (hR : 0 ≤ R) (hcap : 0 ≤ Hcap)
    (hs : ∀ x, R < ‖x‖ → f x = 0) (hmass : (∫ x, f x) = 1)
    (hbound : ∀ x, ‖f x‖ ≤ Hcap)
    (hlarge : 2 * (1 + (2 * R + 2) ^ (Fintype.card I + Fintype.card (UnselectedColumn s)) * K) *
      ((Fintype.card I).factorial * C ^ Fintype.card I) * L ^ (h * (Fintype.card I + 1)) ≤ H) :
    ∃ hZ : 0 < coefficientWeightSum f S,
      (∫ v, |(coefficientImagePMF A f hf0 S hS hs hZ v).toReal -
        coefficientGridProxy A s ctrl.det_ne_zero S (fun _ => H) hS (fun _ => hH) f v|
          ∂Measure.count) ≤
        (coefficientGridBoxFactor (Fintype.card I) (Fintype.card J) C R *
          (normalizedFiberErrorConstant (Fintype.card I) (Fintype.card (UnselectedColumn s))
            G U (Fintype.card (UnselectedColumn s) * C) R Hcap K *
            ((Fintype.card I).factorial * C ^ Fintype.card I))) *
          L ^ (h * (Fintype.card I + 1)) / H := by
  obtain ⟨hZ, he⟩ := coefficientImage_enormous_of_control A s S hS h ctrl hL hH hC
    f hf0 hf hR hcap hs hmass hbound hlarge
  refine ⟨hZ, (coefficientImage_l1_of_control A s S hS h ctrl hH hH1 hC f hf0 hR hs hZ he).trans_eq ?_⟩
  ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.BlockLayerBracket
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]

theorem blockMonomial_lie_coefficient [DecidableEq ι] [DecidableEq σ] (π : ι → σ) (a b : σ → ℕ)
    (x y : L) (c : SquarefreeIndex ι) :
    squarefreePolynomialEquiv ⁅blockMonomial π a x, blockMonomial π b y⁆ c =
      Fintype.card (SquarefreeSplit π c a b) • ⁅x, y⁆ := by
  classical
  rw [squarefree_lie_coefficient]
  simp only [blockMonomial_coefficient]
  have hterm (u v : SquarefreeIndex ι) :
      (if u.val + v.val = c.val then
        ⁅if blockDegree π u.val = a then x else 0,
          if blockDegree π v.val = b then y else 0⁆ else 0) =
      if u.val + v.val = c.val ∧ blockDegree π u.val = a ∧ blockDegree π v.val = b
        then ⁅x, y⁆ else 0 := by
    by_cases hs : u.val + v.val = c.val <;>
      by_cases hu : blockDegree π u.val = a <;>
      by_cases hv : blockDegree π v.val = b <;> simp [hs, hu, hv]
  simp_rw [hterm]
  rw [← Fintype.sum_prod_type']
  rw [Fintype.card_subtype, ← Finset.sum_filter, Finset.sum_const]

theorem blockMonomial_lie (π : ι → σ) (a b : σ → ℕ) (x y : L) :
    ⁅blockMonomial π a x, blockMonomial π b y⁆ =
      blockSplitMultiplicity a b • blockMonomial π (a + b) ⁅x, y⁆ := by
  classical
  apply squarefreePolynomialEquiv.injective
  ext c
  rw [blockMonomial_lie_coefficient, map_nsmul, Pi.smul_apply, blockMonomial_coefficient]
  by_cases hc : blockDegree π c.val = a + b
  · rw [ite_eq_left hc, card_squarefreeSplit π c a b hc]
  · have hz : Fintype.card (SquarefreeSplit π c a b) = 0 :=
      Fintype.card_eq_zero_iff.mpr ⟨fun p => hc (squarefreeSplit_degree π c a b p)⟩
    rw [hz, zero_smul, ite_eq_right hc, smul_zero]

theorem factorialBlockMonomial_lie (π : ι → σ) (a b : σ → ℕ) (x y : L) :
    ⁅factorialBlockMonomial π a x, factorialBlockMonomial π b y⁆ =
      factorialBlockMonomial π (a + b) ⁅x, y⁆ := by
  simp only [factorialBlockMonomial, LinearMap.smul_apply, smul_lie, lie_smul, blockMonomial_lie]
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_smul]
  have h := congrArg (fun n : ℕ => (n : ℚ)) (multidegreeFactorial_split a b)
  simp only [Nat.cast_mul] at h
  rw [mul_comm (multidegreeFactorial b : ℚ) (multidegreeFactorial a : ℚ), h]

end Erdos3

end

section

namespace Erdos3.MultidegreeLieFiltration

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)

theorem blockLayerMap_lie (a b : σ → ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0)
    (x : F.layer a) (y : F.layer b) :
    ⁅F.blockLayerMap π a ha x, F.blockLayerMap π b hb y⁆ =
      F.blockLayerMap π (a + b) hab ⟨⁅x.val, y.val⁆, F.lie_mem x.property y.property⟩ := by
  apply Subtype.ext
  exact factorialBlockMonomial_lie π a b x.val y.val

end Erdos3.MultidegreeLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.KernelJetExtendedControl
noncomputable section
namespace OAI

section

namespace Erdos3

theorem scalarKernelJet_normalized_entry {I J O : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [Fintype O] [DecidableEq O]
    {L : ℕ} (hL : 0 < L) (x : J → IntegerScalarCubeBox I L)
    (h : ℕ) (rows : O → Finset I) {H : ℝ} (hH : H ≠ 0)
    (o : O) (e : BoundedIntegerExponent J h) :
    |normalizedIntegerColumns (scalarKernelIntegerJet x h rows)
      (kernelJetCoefficientScale J h L H) (fun _ => H) o e| ≤
        kernelJetEntryAllowance (Fintype.card I) h := by
  have hc (j : J) (i : Option I) : |(x j i : ℝ) / L| ≤ 1 :=
    (norm_le_pi_norm (fun i => (x j i : ℝ) / L) i).trans
      (integerScalarCubeBox_normalized_norm_le hL (x j))
  have he := congrFun (congrFun (normalizedScalarKernelJet_eq x h rows hH) o) e
  change |normalizedIntegerColumns (scalarKernelIntegerJet x h rows)
    (fun e => H / monomialScale (fun _ => (L : ℝ)) e.val) (fun _ => H) o e| ≤ _
  rw [he]
  exact boundedDegreeRealJetMatrix_entry_bound _ _ (fun j => hc j none)
    (fun i j => hc j (some i)) h rows o e

theorem scalarKernelJet_integer_entry {I J O : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [Fintype O] [DecidableEq O]
    {L : ℕ} (hL : 0 < L) (x : J → IntegerScalarCubeBox I L)
    (h : ℕ) (rows : O → Finset I) (o : O) (e : BoundedIntegerExponent J h) :
    |(scalarKernelIntegerJet x h rows o e : ℝ)| ≤
      kernelJetEntryAllowance (Fintype.card I) h * (L : ℝ) ^ h := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hc (j : J) (i : Option I) : |(x j i : ℝ) / L| ≤ 1 :=
    (norm_le_pi_norm (fun i => (x j i : ℝ) / L) i).trans
      (integerScalarCubeBox_normalized_norm_le hL (x j))
  exact boundedDegreeIntegerJetMatrix_entry_bound _ _ (fun _ => (L : ℝ))
    (fun _ => hLr) (by exact_mod_cast hL) (fun _ => le_rfl)
    (fun j => hc j none) (fun i j => hc j (some i)) h rows o e

theorem goodScalarKernelTuple_extended_control {I J O N : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype O] [DecidableEq O] [Fintype N] [DecidableEq N]
    {L B : ℕ} {κ : ℝ} (hL : 0 < L) (selection : I → J) (hκ : 0 < κ)
    (x : J → IntegerScalarCubeBox I L) (hx : GoodScalarKernelTuple selection κ B x)
    (h : ℕ) (rows : O → Finset I) (hr : Function.Injective rows) (hrows : ∀ o, (rows o).card ≤ h) :
    ∃ s : O ↪ BoundedIntegerExponent J h, ∀ (H : ℝ), 0 < H →
      ∀ (C : Matrix O N ℤ) (T : N → ℝ),
      (∀ n, H / (L : ℝ) ^ h ≤ T n) →
      (∀ o n, |normalizedIntegerColumns C T (fun _ => H) o n| ≤ kernelJetEntryAllowance (Fintype.card I) h) →
      CoefficientFiberControl (Matrix.fromCols (scalarKernelIntegerJet x h rows) C)
        (s.trans Function.Embedding.inl) (Sum.elim (kernelJetCoefficientScale J h L H) T)
        H L h (kernelJetEntryAllowance (Fintype.card I) h)
        (kernelJetInverseAllowance (Fintype.card I) (Fintype.card J) (Fintype.card O) h κ)
        (((B ^ h) ^ Fintype.card O : ℕ) : ℝ) := by
  obtain ⟨s, hd, hn⟩ := goodScalarKernelTuple_fixed_jet_pivot hL selection hκ x hx h rows hr hrows
  refine ⟨s, fun H hH C T hscale hentry => ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [fromCols_left_pivot]
  · intro j
    cases j with
    | inl e => exact kernelJetCoefficientScale_lower J h (by exact_mod_cast hL) hH.le e
    | inr n => exact hscale n
  · intro o j
    exact scalarKernelJet_integer_entry hL x h rows o (s j)
  · intro o j
    rw [normalizedIntegerColumns_fromCols]
    cases j with
    | inl e =>
      simpa only [Matrix.fromCols_apply_inl, normalizedIntegerColumns_entry_div] using
        scalarKernelJet_normalized_entry hL x h rows hH.ne' o e
    | inr n => exact hentry o n
  · rw [fromCols_left_pivot]
    exact hn H hH.ne'
  · exact_mod_cast scalarKernelJet_extended_index selection x hx h rows hr hrows C

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.MonomialCoefficientControl
noncomputable section
namespace OAI

section

namespace Erdos3

theorem normalizedAffineMonomialJetMatrix_eq {α V O N : Type*} [DecidableEq α]
    [Fintype O] [DecidableEq O] [Fintype N] [DecidableEq N]
    (root : V → ℤ) (difference : α → V → ℤ) (e : N → V →₀ ℕ) (rows : O → Finset α)
    (T : V → ℝ) {H : ℝ} (hH : H ≠ 0) :
    normalizedIntegerColumns
      (integerJetMatrix (fun n => MvPolynomial.monomial (e n) 1) (integerAffineCube root difference) rows)
      (fun n => H / monomialScale T (e n)) (fun _ => H) =
    realJetMatrix (fun n => MvPolynomial.monomial (e n) 1)
      (realAffineCube (fun v => (root v : ℝ) / T v) (fun i v => (difference i v : ℝ) / T v)) rows := by
  have hv : (fun t v => (integerAffineCube root difference t v : ℝ) / T v) =
      realAffineCube (fun v => (root v : ℝ) / T v) (fun i v => (difference i v : ℝ) / T v) := by
    funext t v
    exact (realAffineCube_normalized_integer root difference T t v).symm
  have he := normalizedIntegerMonomialJetMatrix_eq e (integerAffineCube root difference) rows T hH
  rwa [hv] at he

theorem normalizedAffineMonomialJetMatrix_bound {α V O N : Type*}
    [Fintype α] [DecidableEq α] [Fintype O] [DecidableEq O] [Fintype N] [DecidableEq N]
    (root : V → ℤ) (difference : α → V → ℤ) (e : N → V →₀ ℕ) (rows : O → Finset α)
    (T : V → ℝ) {h : ℕ} (he : ∀ n, (e n).sum (fun _ d => d) ≤ h)
    (hroot : ∀ v, |(root v : ℝ) / T v| ≤ 1)
    (hdiff : ∀ i v, |(difference i v : ℝ) / T v| ≤ 1) {H : ℝ} (hH : H ≠ 0) :
    ∀ o n, |normalizedIntegerColumns
      (integerJetMatrix (fun n => MvPolynomial.monomial (e n) 1) (integerAffineCube root difference) rows)
      (fun n => H / monomialScale T (e n)) (fun _ => H) o n| ≤
        kernelJetEntryAllowance (Fintype.card α) h := by
  intro o n
  rw [normalizedAffineMonomialJetMatrix_eq root difference e rows T hH]
  exact boundedDegreeRealJetMatrix_entry_bound _ _ hroot hdiff h rows o ⟨e n, he n⟩

theorem goodScalarKernelTuple_monomial_control {I J O N V : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype O] [DecidableEq O] [Fintype N] [DecidableEq N]
    {L B : ℕ} {κ : ℝ} (hL : 0 < L) (selection : I → J) (hκ : 0 < κ)
    (x : J → IntegerScalarCubeBox I L) (hx : GoodScalarKernelTuple selection κ B x)
    (h : ℕ) (rows : O → Finset I) (hr : Function.Injective rows) (hrows : ∀ o, (rows o).card ≤ h) :
    ∃ s : O ↪ BoundedIntegerExponent J h, ∀ (H : ℝ), 0 < H →
      ∀ (root : V → ℤ) (difference : I → V → ℤ) (e : N → V →₀ ℕ) (T : V → ℝ),
      (∀ v, 0 < T v) → (∀ v, T v ≤ (L : ℝ)) →
      (∀ n, (e n).sum (fun _ d => d) ≤ h) →
      (∀ v, |(root v : ℝ) / T v| ≤ 1) → (∀ i v, |(difference i v : ℝ) / T v| ≤ 1) →
      CoefficientFiberControl
        (Matrix.fromCols (scalarKernelIntegerJet x h rows)
          (integerJetMatrix (fun n => MvPolynomial.monomial (e n) 1) (integerAffineCube root difference) rows))
        (s.trans Function.Embedding.inl)
        (Sum.elim (kernelJetCoefficientScale J h L H) (fun n => H / monomialScale T (e n)))
        H L h (kernelJetEntryAllowance (Fintype.card I) h)
        (kernelJetInverseAllowance (Fintype.card I) (Fintype.card J) (Fintype.card O) h κ)
        (((B ^ h) ^ Fintype.card O : ℕ) : ℝ) := by
  obtain ⟨s, hs⟩ := goodScalarKernelTuple_extended_control (N := N) hL selection hκ x hx h rows hr hrows
  refine ⟨s, fun H hH root difference e T hT hTL he hroot hdiff => ?_⟩
  apply hs H hH
  · intro n
    exact kernelCoefficientScale_lower T hT hH.le (by exact_mod_cast hL) hTL (e n) (he n)
  · exact normalizedAffineMonomialJetMatrix_bound root difference e rows T he hroot hdiff hH.ne'

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.SelectedKernelReconstruction
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Matrix

theorem selectedKernel_matrix_reconstruct {I J R : Type*} [Fintype I] [Fintype J] [CommRing R]
    (M : Matrix I J R) (s : I ↪ J) (a : J → R) :
    M *ᵥ a = M.submatrix id s *ᵥ (fun i => a (s i)) +
      remainingMatrixColumns M s *ᵥ (fun j => a j.val) := by
  have h := Matrix.submatrix_mulVec_equiv M (a ∘ selectedColumnEquiv s) id (selectedColumnEquiv s)
  rw [← selectedMatrix_fromCols, Matrix.fromCols_mulVec] at h
  have hl (i : I) : selectedColumnEquiv s (Sum.inl i) = s i := rfl
  have hr (j : UnselectedColumn s) : selectedColumnEquiv s (Sum.inr j) = j.val := rfl
  simpa only [Function.comp_def, Equiv.apply_symm_apply, id_eq, hl, hr] using h.symm

theorem normalizedKernel_reconstruct {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (M : Matrix I J ℤ) (s : I ↪ J) (hM : (M.submatrix id s).det ≠ 0)
    (S : J → ℝ) (P : I → ℝ) (hS : ∀ j, 0 < S j) (hP : ∀ i, 0 < P i) (a : J → ℝ) :
    matrixSupCLM (normalizedIntegerColumns M S P) a =
      normalizedPivotEquiv (M.submatrix id s) hM (fun i => S (s i)) P (fun i => hS (s i)) hP
        (fun i => a (s i)) +
      matrixSupCLM (normalizedIntegerColumns (remainingMatrixColumns M s) (fun j => S j.val) P)
        (fun j => a j.val) := by
  change _ =
    (normalizedPivotEquiv (M.submatrix id s) hM (fun i => S (s i)) P (fun i => hS (s i)) hP).toContinuousLinearMap
      (fun i => a (s i)) + _
  rw [normalizedPivotEquiv_coe, normalized_remainingMatrixColumns]
  simpa only [matrixSupCLM_apply, normalizedIntegerColumns_submatrix] using
    selectedKernel_matrix_reconstruct (normalizedIntegerColumns M S P) s a

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SelectedWindowIndicator
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem normalized_complex_point_error (f g : ℂ) {N ε : ℝ} (hN : 0 < N)
    (he : ‖(N : ℂ) * f - g‖ ≤ ε) : ‖f - g / (N : ℂ)‖ ≤ ε / N := by
  have hn : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN.ne'
  have hid : f - g / (N : ℂ) = ((N : ℂ) * f - g) / (N : ℂ) := by
    field_simp
  rw [hid, norm_div, Complex.norm_real, Real.norm_of_nonneg hN.le]
  exact div_le_div_of_nonneg_right he hN.le

theorem finite_window_normalized_l1_error {X : Type*} (W : Finset X) (f g : X → ℂ)
    {N C ε : ℝ} (hN : 0 < N) (hε : 0 ≤ ε) (hcard : (W.card : ℝ) ≤ C * N)
    (hzero : ∀ x ∉ W, f x = 0 ∧ g x = 0)
    (he : ∀ x, ‖(N : ℂ) * f x - g x‖ ≤ ε) :
    (∑' x, ‖f x - g x / (N : ℂ)‖) ≤ ε * C := by
  have hz (x) (hx : x ∉ W) : ‖f x - g x / (N : ℂ)‖ = 0 := by
    rw [(hzero x hx).1, (hzero x hx).2, zero_div, sub_self, norm_zero]
  rw [(hasSum_sum_of_ne_finset_zero hz).tsum_eq]
  calc
    _ ≤ ∑ _x ∈ W, ε / N := Finset.sum_le_sum (fun x _ => normalized_complex_point_error _ _ hN (he x))
    _ = (W.card : ℝ) * (ε / N) := by simp
    _ ≤ (C * N) * (ε / N) := mul_le_mul_of_nonneg_right hcard (div_nonneg hε hN.le)
    _ = ε * C := by field_simp

theorem finite_window_normalized_test_error {X : Type*} (W : Finset X) (f g test : X → ℂ)
    {N C ε : ℝ} (hN : 0 < N) (hε : 0 ≤ ε) (hcard : (W.card : ℝ) ≤ C * N)
    (hzero : ∀ x ∉ W, f x = 0 ∧ g x = 0)
    (he : ∀ x, ‖(N : ℂ) * f x - g x‖ ≤ ε) (htest : ∀ x, ‖test x‖ ≤ 1) :
    ‖∑' x, (f x - g x / (N : ℂ)) * test x‖ ≤ ε * C := by
  have hz (x) (hx : x ∉ W) : (f x - g x / (N : ℂ)) * test x = 0 := by
    rw [(hzero x hx).1, (hzero x hx).2, zero_div, sub_self, zero_mul]
  have hzn (x) (hx : x ∉ W) : ‖f x - g x / (N : ℂ)‖ = 0 := by
    rw [(hzero x hx).1, (hzero x hx).2, zero_div, sub_self, norm_zero]
  rw [(hasSum_sum_of_ne_finset_zero hz).tsum_eq]
  calc
    _ ≤ ∑ x ∈ W, ‖(f x - g x / (N : ℂ)) * test x‖ := norm_sum_le _ _
    _ ≤ ∑ x ∈ W, ‖f x - g x / (N : ℂ)‖ := Finset.sum_le_sum (fun x _ => by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (htest x))
    _ = ∑' x, ‖f x - g x / (N : ℂ)‖ := (hasSum_sum_of_ne_finset_zero hzn).tsum_eq.symm
    _ ≤ ε * C := finite_window_normalized_l1_error W f g hN hε hcard hzero he

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators Classical

variable {X Y : Type*} [Countable X] [DecidableEq X] [MeasurableSpace X]
  [MeasurableSingletonClass X] [MeasurableSpace Y]

theorem finite_window_weighted_integrable (W : Finset X) (f : X → ℂ)
    (μ : Measure Y) (z : Y → X) (w : Y → ℂ)
    (hz : Measurable z) (hw : Measurable w)
    (hzero : ∀ x ∉ W, f x = 0)
    (hweight : Integrable (fun y => if z y ∈ W then ‖w y‖ else 0) μ) :
    Integrable (fun y => w y * f (z y)) μ := by
  let C : ℝ := ∑ x ∈ W, ‖f x‖
  apply (hweight.mul_const C).mono'
    (hw.mul ((measurable_of_countable f).comp hz)).aestronglyMeasurable
  apply ae_of_all
  intro y
  change ‖w y * f (z y)‖ ≤ (if z y ∈ W then ‖w y‖ else 0) * C
  by_cases hy : z y ∈ W
  · simp only [ite_eq_left hy, norm_mul]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun x _ => norm_nonneg (f x)) hy) (norm_nonneg (w y))
  · simp only [ite_eq_right hy, hzero (z y) hy, mul_zero, norm_zero, zero_mul, le_refl]

theorem finite_window_weighted_integral_error (W : Finset X) (f g : X → ℂ)
    (μ : Measure Y) (z : Y → X) (w : Y → ℂ)
    (hz : Measurable z) (hw : Measurable w) {N ε : ℝ} (hN : 0 < N)
    (hzero : ∀ x ∉ W, f x = 0 ∧ g x = 0)
    (he : ∀ x, ‖(N : ℂ) * f x - g x‖ ≤ ε)
    (hweight : Integrable (fun y => if z y ∈ W then ‖w y‖ else 0) μ) :
    ‖(∫ y, w y * f (z y) ∂μ) - (∫ y, w y * g (z y) ∂μ) / (N : ℂ)‖ ≤
      (ε / N) * ∫ y, if z y ∈ W then ‖w y‖ else 0 ∂μ := by
  have hf := finite_window_weighted_integrable W f μ z w hz hw (fun x hx => (hzero x hx).1) hweight
  have hg := finite_window_weighted_integrable W g μ z w hz hw (fun x hx => (hzero x hx).2) hweight
  rw [← integral_div, ← integral_sub hf (hg.div_const (N : ℂ)), ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hweight.const_mul (ε / N))
  apply ae_of_all
  intro y
  by_cases hy : z y ∈ W
  · simp only [ite_eq_left hy, mul_div_assoc, ← mul_sub, norm_mul]
    exact (mul_le_mul_of_nonneg_left
      (normalized_complex_point_error _ _ hN (he (z y))) (norm_nonneg (w y))).trans_eq
        (mul_comm _ _)
  · simp only [ite_eq_right hy, (hzero (z y) hy).1, (hzero (z y) hy).2,
      mul_zero, zero_div, sub_self, norm_zero, le_refl]

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators Classical

variable {A : Type*} [Fintype A] {X : A → Type*}
variable (selected : A → Prop) [DecidablePred selected]

noncomputable def selectedProductExtension (p : ∀ a, X a → ℝ)
    (g : (∀ a : {a // selected a}, X a.val) → ℂ) (N : ℝ) (z : ∀ a, X a) : ℂ :=
  g (fun a => z a.val) / (N : ℂ) * ((∏ a : {a // ¬selected a}, p a.val (z a.val) : ℝ) : ℂ)

theorem selectedProductExtension_error (p : ∀ a, X a → ℝ)
    (hp : ∀ a z, 0 ≤ p a z)
    (W : ∀ a, Finset (X a))
    (g : (∀ a : {a // selected a}, X a.val) → ℂ)
    {N ε : ℝ} (hN : 0 < N)
    (hzero : ∀ z, (∃ a, z a ∉ W a.val) →
      (∏ a : {a // selected a}, p a.val (z a)) = 0 ∧ g z = 0)
    (he : ∀ z, ‖(N : ℂ) * ((∏ a : {a // selected a}, p a.val (z a) : ℝ) : ℂ) - g z‖ ≤ ε)
    (z : ∀ a, X a) :
    ‖((∏ a, p a (z a) : ℝ) : ℂ) - selectedProductExtension selected p g N z‖ ≤
      (ε / N) * ∏ a, if selected a then (W a : Set (X a)).indicator (fun _ => (1 : ℝ)) (z a)
        else p a (z a) := by
  have hc : 0 ≤ ∏ a : {a // ¬selected a}, p a.val (z a.val) :=
    Finset.prod_nonneg (fun a _ => hp a.val _)
  have hprod := Fintype.prod_subtype_mul_prod_subtype selected (fun a => p a (z a))
  have hweight := Fintype.prod_subtype_mul_prod_subtype selected
    (fun a => if selected a then (W a : Set (X a)).indicator (fun _ => (1 : ℝ)) (z a) else p a (z a))
  simp only [Subtype.property, ite_true] at hweight
  have hright (a : {a // ¬selected a}) :
      (if selected a.val then (W a.val : Set (X a.val)).indicator (fun _ => (1 : ℝ)) (z a.val)
        else p a.val (z a.val)) = p a.val (z a.val) := ite_eq_right a.property
  simp only [hright] at hweight
  rw [← hprod, Complex.ofReal_mul, selectedProductExtension, ← sub_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hc, ← hweight]
  by_cases hz : ∀ a : {a // selected a}, z a.val ∈ W a.val
  · have hi : (∏ a : {a // selected a}, (W a.val : Set (X a.val)).indicator (fun _ => (1 : ℝ)) (z a.val)) = 1 := by
      apply Finset.prod_eq_one
      intro a _
      exact Set.indicator_of_mem (hz a) _
    rw [hi, one_mul]
    exact mul_le_mul_of_nonneg_right
      (normalized_complex_point_error _ _ hN (he (fun a => z a.val))) hc
  · obtain ⟨a, ha⟩ := not_forall.mp hz
    obtain ⟨htrue, hg⟩ := hzero (fun a : {a // selected a} => z a.val) ⟨a, ha⟩
    have hi : (∏ a : {a // selected a}, (W a.val : Set (X a.val)).indicator (fun _ => (1 : ℝ)) (z a.val)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ a) (Set.indicator_of_notMem ha _)
    rw [htrue, hg, Complex.ofReal_zero, zero_div, sub_zero, norm_zero, zero_mul, hi, zero_mul, mul_zero]

theorem selectedProductExtension_measurable [∀ a, MeasurableSpace (X a)]
    (p : ∀ a, X a → ℝ) (hp : ∀ a, Measurable (p a))
    (g : (∀ a : {a // selected a}, X a.val) → ℂ) (hg : Measurable g) (N : ℝ) :
    Measurable (selectedProductExtension selected p g N) := by
  have hr : Measurable (fun z : ∀ a, X a => fun a : {a // selected a} => z a.val) :=
    Measurable.of_eval (fun coordinate => measurable_pi_apply coordinate.val)
  have hc : Measurable (fun z : ∀ a, X a => ∏ a : {a // ¬selected a}, p a.val (z a.val)) :=
    Finset.measurable_prod _ (fun a _ => (hp a.val).comp (measurable_pi_apply a.val))
  exact ((hg.comp hr).div_const _).mul hc.complex_ofReal

theorem selectedWindow_volume_cancel {N ε V M : ℝ}
    (hN : 0 < N) (hε : 0 ≤ ε) (hM : 0 ≤ M) {C : ℝ} (hC : C ≤ V * N) :
    (ε / N) * (C * M) ≤ (ε * V) * M := by
  calc
    _ ≤ (ε / N) * ((V * N) * M) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC hM) (div_nonneg hε hN.le)
    _ = _ := by field_simp

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem selectedProductExtension_windowIndicator {A : Type*} [Fintype A] {X : A → Type*}
    (selected : A → Prop) [DecidablePred selected]
    (p : ∀ a, X a → ℝ) (W : ∀ a, Finset (X a)) (N : ℝ) (z : ∀ a, X a) :
    selectedProductExtension selected p
        (fun x => if ∀ a : {a // selected a}, x a ∈ W a.val then 1 else 0) N z =
      ((∏ a, if selected a then (W a : Set (X a)).indicator (fun _ => (1 : ℝ)) (z a)
        else p a (z a) : ℝ) : ℂ) / (N : ℂ) := by
  have hweight := Fintype.prod_subtype_mul_prod_subtype selected
    (fun a => if selected a then (W a : Set (X a)).indicator (fun _ => (1 : ℝ)) (z a) else p a (z a))
  simp only [Subtype.property, ite_true] at hweight
  have hright (a : {a // ¬selected a}) :
      (if selected a.val then (W a.val : Set (X a.val)).indicator (fun _ => (1 : ℝ)) (z a.val)
        else p a.val (z a.val)) = p a.val (z a.val) := ite_eq_right a.property
  simp only [hright] at hweight
  rw [← hweight, Complex.ofReal_mul]
  unfold selectedProductExtension
  dsimp only
  by_cases hz : ∀ a : {a // selected a}, z a.val ∈ W a.val
  · have hi : (∏ a : {a // selected a}, (W a.val : Set (X a.val)).indicator (fun _ => (1 : ℝ)) (z a.val)) = 1 := by
      apply Finset.prod_eq_one
      intro a _
      exact Set.indicator_of_mem (hz a) _
    rw [ite_eq_left hz, hi, Complex.ofReal_one]
    ring
  · obtain ⟨a, ha⟩ := not_forall.mp hz
    have hi : (∏ a : {a // selected a}, (W a.val : Set (X a.val)).indicator (fun _ => (1 : ℝ)) (z a.val)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ a) (Set.indicator_of_notMem ha _)
    simp only [ite_eq_right hz, hi, Complex.ofReal_zero, zero_div, zero_mul]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.GridNormalizationTransport
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal Classical

theorem grid_rescale_coordinate {K : ℝ} (hK : K ≠ 0) (N z : ℝ) :
    (K / N) * (z / K) = z / N := by
  calc
    _ = (K / K) * (z / N) := by ring
    _ = _ := by rw [div_self hK, one_mul]

theorem grid_normalization_identity (K N : ℝ) (hN : N ≠ 0) (d : ℕ) (z : ℂ) :
    ((K / N : ℝ) : ℂ) ^ d * ((N : ℂ) ^ d * z) = (K : ℂ) ^ d * z := by
  rw [Complex.ofReal_div, div_pow, ← mul_assoc,
    div_mul_cancel₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hN))]

theorem grid_normalization_error {K N ε : ℝ} (hK : 0 ≤ K) (hN : 0 < N)
    (d : ℕ) (f g : ℂ) (he : ‖(N : ℂ) ^ d * f - g‖ ≤ ε) :
    ‖(K : ℂ) ^ d * f - ((K / N : ℝ) : ℂ) ^ d * g‖ ≤ (K / N) ^ d * ε := by
  have hid : (K : ℂ) ^ d * f - ((K / N : ℝ) : ℂ) ^ d * g =
      ((K / N : ℝ) : ℂ) ^ d * ((N : ℂ) ^ d * f - g) := by
    rw [mul_sub, grid_normalization_identity K N hN.ne']
  rw [hid, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg hK hN.le)]
  exact mul_le_mul_of_nonneg_left he (pow_nonneg (div_nonneg hK hN.le) _)

theorem complex_lipschitz_rescale (f : ℝ → ℂ) {L : ℝ≥0} (hf : LipschitzWith L f)
    (r : ℝ≥0) : LipschitzWith (L * r) (fun x => f (r * x)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  calc
    _ ≤ (L : ℝ) * dist ((r : ℝ) * x) ((r : ℝ) * y) := hf.dist_le_mul _ _
    _ = _ := by
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg r.coe_nonneg,
        NNReal.coe_mul, Real.dist_eq]
      ring

theorem grid_site_coefficient_norm {F : Type*} [Fintype F]
    (c : F → ℂ) {r : ℝ} (hr : 0 ≤ r) (d : ℕ) :
    (∑ i, ‖(r : ℂ) ^ d * c i‖) = r ^ d * ∑ i, ‖c i‖ := by
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr, Finset.mul_sum]

theorem grid_site_normalization_error {F T : Type*} [Fintype F] [Fintype T]
    {K N ε : ℝ} (hK : 0 < K) (hN : 0 < N) (d : ℕ)
    (mass : ℂ) (c : F → ℂ) (f : F → T → ℝ → ℂ) (y : T → ℝ)
    (he : ‖(N : ℂ) ^ d * mass - ∑ i, c i * ∏ t, f i t (y t / N)‖ ≤ ε) :
    ‖(K : ℂ) ^ d * mass -
      ∑ i, (((K / N : ℝ) : ℂ) ^ d * c i) * ∏ t, f i t ((K / N) * (y t / K))‖ ≤
      (K / N) ^ d * ε := by
  simp_rw [grid_rescale_coordinate hK.ne']
  simpa only [Finset.mul_sum, mul_assoc] using
    grid_normalization_error hK.le hN d mass (∑ i, c i * ∏ t, f i t (y t / N)) he

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ShiftedSmoothFiniteGridLaw
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

theorem shiftedSmoothProductPMF_positive_coord_lt {I : Type*} [Fintype I]
    (a S : I → ℝ) (hS : ∀ i, 0 < S i) (hZ : 0 < shiftedSmoothProductMass a S)
    (k : I → ℤ) (hk : 0 < (shiftedSmoothProductPMF a S hS hZ k).toReal) (i : I) :
    |rectangularLatticePoint a S k i| < 3 / 4 := by
  by_contra hn
  have hz := smoothProbabilityProfile_zero (rectangularLatticePoint a S k i)
    (le_of_not_gt hn)
  have hp : smoothProductProfile I (rectangularLatticePoint a S k) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hz
  rw [shiftedSmoothProductPMF_toReal] at hk
  change 0 < smoothProductProfile I (rectangularLatticePoint a S k) /
    shiftedSmoothProductMass a S at hk
  rw [hp, zero_div] at hk
  exact (lt_irrefl 0) hk

noncomputable def shiftedSmoothPositiveGrid {I : Type*} [Fintype I]
    (a S : I → ℝ) (hS : ∀ i, 0 < S i) (hZ : 0 < shiftedSmoothProductMass a S) :
    Finset (I → ℤ) :=
  (rectangularWeightIndices a S 1).filter
    (fun k => 0 < (shiftedSmoothProductPMF a S hS hZ k).toReal)

theorem shiftedSmoothPositiveGrid_zero_off {I : Type*} [Fintype I]
    (a S : I → ℝ) (hS : ∀ i, 0 < S i) (hZ : 0 < shiftedSmoothProductMass a S)
    (k : I → ℤ) (hk : k ∉ shiftedSmoothPositiveGrid a S hS hZ) :
    (shiftedSmoothProductPMF a S hS hZ k).toReal = 0 := by
  by_cases hmem : k ∈ rectangularWeightIndices a S 1
  · have hnot : ¬ 0 < (shiftedSmoothProductPMF a S hS hZ k).toReal :=
      fun hpos => hk (Finset.mem_filter.mpr ⟨hmem, hpos⟩)
    exact le_antisymm (le_of_not_gt hnot) ENNReal.toReal_nonneg
  · exact shiftedSmoothProductPMF_toReal_zero_off a S hS hZ k hmem

theorem shiftedSmoothPositiveGrid_coord_lt {I : Type*} [Fintype I]
    (a S : I → ℝ) (hS : ∀ i, 0 < S i) (hZ : 0 < shiftedSmoothProductMass a S)
    (k : I → ℤ) (hk : k ∈ shiftedSmoothPositiveGrid a S hS hZ) (i : I) :
    |rectangularLatticePoint a S k i| < 3 / 4 :=
  shiftedSmoothProductPMF_positive_coord_lt a S hS hZ k (Finset.mem_filter.mp hk).2 i

noncomputable def shiftedSmoothPositiveGridWeights {I : Type*} [Fintype I]
    (a S : I → ℝ) (hS : ∀ i, 0 < S i) (hZ : 0 < shiftedSmoothProductMass a S) :
    FiniteProbabilityWeights (shiftedSmoothPositiveGrid a S hS hZ) :=
  FiniteProbabilityWeights.ofSupportedPMF (shiftedSmoothProductPMF a S hS hZ)
    (shiftedSmoothPositiveGrid a S hS hZ) (shiftedSmoothPositiveGrid_zero_off a S hS hZ)

@[simp] theorem shiftedSmoothPositiveGridWeights_weight {I : Type*} [Fintype I]
    (a S : I → ℝ) (hS : ∀ i, 0 < S i) (hZ : 0 < shiftedSmoothProductMass a S)
    (k : shiftedSmoothPositiveGrid a S hS hZ) :
    (shiftedSmoothPositiveGridWeights a S hS hZ).weight k =
      (shiftedSmoothProductPMF a S hS hZ k.val).toReal := rfl

theorem shiftedSmoothPositiveGridWeights_weight_pos {I : Type*} [Fintype I]
    (a S : I → ℝ) (hS : ∀ i, 0 < S i) (hZ : 0 < shiftedSmoothProductMass a S)
    (k : shiftedSmoothPositiveGrid a S hS hZ) :
    0 < (shiftedSmoothPositiveGridWeights a S hS hZ).weight k :=
  (Finset.mem_filter.mp k.property).2

theorem shiftedSmoothPositiveGridWeights_event_eq_map_true {I : Type*} [Fintype I]
    (a S : I → ℝ) (hS : ∀ i, 0 < S i) (hZ : 0 < shiftedSmoothProductMass a S)
    (bad : (I → ℤ) → Prop) :
    (shiftedSmoothPositiveGridWeights a S hS hZ).eventProbability (fun k => bad k.val) =
      (((shiftedSmoothProductPMF a S hS hZ).map (fun k => decide (bad k))) true).toReal := by
  have h := FiniteProbabilityWeights.ofSupportedPMF_map_event
    (shiftedSmoothProductPMF a S hS hZ) (shiftedSmoothPositiveGrid a S hS hZ)
    (shiftedSmoothPositiveGrid_zero_off a S hS hZ) (fun k => decide (bad k))
    (fun b : Bool => b = true)
  simpa [shiftedSmoothPositiveGridWeights, FiniteProbabilityWeights.eventProbability,
    FiniteProbabilityWeights.mean] using h

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

theorem rectangularWeightIndices_normalized_bound {I : Type*} [Fintype I]
    (a S : I → ℝ) (hS : ∀ i, 0 < S i)
    (k : rectangularWeightIndices a S 1) (i : I) :
    |rectangularLatticePoint a S k.val i| ≤ 1 := by
  have hi := Fintype.mem_piFinset.mp k.property i
  have h := sampledWeightIndices_mem_bound hi
  change |((k.val i : ℝ) - a i) / S i| ≤ 1
  rw [abs_div, abs_of_pos (hS i), div_le_one (hS i)]
  simpa only [mul_one] using h

theorem rectangularLatticePoint_injective {I : Type*} [Fintype I]
    (a S : I → ℝ) (hS : ∀ i, 0 < S i) :
    Function.Injective (rectangularLatticePoint a S) := by
  intro k l h
  funext i
  have hi := congrFun h i
  change ((k i : ℝ) - a i) / S i = ((l i : ℝ) - a i) / S i at hi
  have hi' := (div_left_inj' (hS i).ne').mp hi
  have he : (k i : ℝ) = (l i : ℝ) := by linarith
  exact_mod_cast he

theorem shiftedSmoothProductPMF_point_le {I : Type*} [Fintype I]
    (a S : I → ℝ) (hS : ∀ i, 0 < S i) (hZ : 0 < shiftedSmoothProductMass a S)
    (hlarge : ∀ i, 8 * (probabilityProfileLipschitz : ℝ) ≤ S i) (k : I → ℤ) :
    (shiftedSmoothProductPMF a S hS hZ k).toReal ≤
      (2 : ℝ) ^ Fintype.card I * (∏ i, S i)⁻¹ := by
  rw [shiftedSmoothProductPMF_eq_independent, independentProductPMF_toReal]
  calc
    _ ≤ ∏ i, 2 / S i := Finset.prod_le_prod₀
      (fun _ _ => ENNReal.toReal_nonneg)
      (fun i _ => shiftedSmoothCoefficientPMF_le (a i) (hlarge i) (k i))
    _ = _ := by simp only [div_eq_mul_inv, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Finset.prod_inv_distrib]

theorem shiftedSmoothProductFiniteWeights_point_le {I : Type*} [Fintype I]
    (a S : I → ℝ) (hS : ∀ i, 0 < S i) (hZ : 0 < shiftedSmoothProductMass a S)
    (hlarge : ∀ i, 8 * (probabilityProfileLipschitz : ℝ) ≤ S i)
    (k : rectangularWeightIndices a S 1) :
    (shiftedSmoothProductFiniteWeights a S hS hZ).weight k ≤
      (2 : ℝ) ^ Fintype.card I * (∏ i, S i)⁻¹ :=
  shiftedSmoothProductPMF_point_le a S hS hZ hlarge k.val

theorem shiftedSmoothProductFiniteWeights_mean_eq_tsum {I : Type*} [Fintype I]
    (a S : I → ℝ) (hS : ∀ i, 0 < S i) (hZ : 0 < shiftedSmoothProductMass a S)
    (f : (I → ℤ) → ℝ) :
    (shiftedSmoothProductFiniteWeights a S hS hZ).mean (fun k => f k.val) =
      ∑' k, (shiftedSmoothProductPMF a S hS hZ k).toReal * f k := by
  change (∑ k : rectangularWeightIndices a S 1,
    (shiftedSmoothProductPMF a S hS hZ k.val).toReal * f k.val) = _
  rw [Finset.sum_coe_sort (rectangularWeightIndices a S 1)
    (fun k => (shiftedSmoothProductPMF a S hS hZ k).toReal * f k)]
  exact (hasSum_sum_of_ne_finset_zero (fun k hk => by
    rw [shiftedSmoothProductPMF_toReal_zero_off a S hS hZ k hk, zero_mul])).tsum_eq.symm

theorem shiftedSmoothProductFiniteWeights_event_eq_map {I : Type*} [Fintype I]
    (a S : I → ℝ) (hS : ∀ i, 0 < S i) (hZ : 0 < shiftedSmoothProductMass a S)
    (event : (I → ℤ) → Prop) :
    (shiftedSmoothProductFiniteWeights a S hS hZ).eventProbability (fun k => event k.val) =
      ((shiftedSmoothProductPMF a S hS hZ).map (fun k => decide (event k)) true).toReal := by
  rw [FiniteProbabilityWeights.eventProbability,
    shiftedSmoothProductFiniteWeights_mean_eq_tsum a S hS hZ
      (fun k => if event k then 1 else 0), pmf_map_toReal_indicator]
  apply tsum_congr
  intro k
  simp only [decide_eq_true_eq]

theorem shiftedSmoothPositiveGridWeights_point_le {I : Type*} [Fintype I]
    (a S : I → ℝ) (hS : ∀ i, 0 < S i) (hZ : 0 < shiftedSmoothProductMass a S)
    (hlarge : ∀ i, 8 * (probabilityProfileLipschitz : ℝ) ≤ S i)
    (k : shiftedSmoothPositiveGrid a S hS hZ) :
    (shiftedSmoothPositiveGridWeights a S hS hZ).weight k ≤
      (2 : ℝ) ^ Fintype.card I * (∏ i, S i)⁻¹ :=
  shiftedSmoothProductPMF_point_le a S hS hZ hlarge k.val

theorem shiftedSmoothScale_mesh_le_quarter {S : ℝ}
    (hlarge : 8 * (probabilityProfileLipschitz : ℝ) ≤ S) : 1 / S ≤ 1 / 4 := by
  have hp : (1 : ℝ) ≤ probabilityProfileLipschitz := probabilityProfileLipschitz_one_le
  exact (div_le_iff₀ (smoothSamplingScale_pos hlarge)).mpr (by linarith)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.ShiftedSmoothPolynomialSublevel
noncomputable section
namespace OAI

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators Classical

private theorem decide_eq_classical (p : Prop) [d : Decidable p] :
    @decide p d = @decide p (Classical.propDecidable p) := by
  cases Subsingleton.elim d (Classical.propDecidable p)
  rfl

noncomputable def shiftedSmoothSublevelConstant (N d : ℕ) : ℝ :=
  (2 : ℝ) ^ N * (2 ^ N * multivariateSublevelConstant N d)

noncomputable def shiftedSmoothSublevelThreshold (N d count : ℕ) (η : ℝ) : ℝ :=
  polynomialSublevelThreshold (N * d) count (shiftedSmoothSublevelConstant N d)
    ((d + 1 : ℝ) ^ N) η

theorem shiftedSmoothSublevelConstant_nonneg {N : ℕ} (hN : 0 < N) (d : ℕ) :
    0 ≤ shiftedSmoothSublevelConstant N d := by
  unfold shiftedSmoothSublevelConstant
  exact mul_nonneg (by positivity)
    (mul_nonneg (by positivity) (multivariateSublevelConstant_pos hN d).le)

theorem shiftedSmoothSublevelThreshold_pos {N : ℕ} (hN : 0 < N) (d count : ℕ)
    {η : ℝ} (hη : 0 < η) : 0 < shiftedSmoothSublevelThreshold N d count η :=
  polynomialSublevelThreshold_pos _ _ (shiftedSmoothSublevelConstant_nonneg hN d)
    (by positivity) hη

theorem shiftedSmoothSublevelThreshold_le_half {N : ℕ} (hN : 0 < N) (d count : ℕ)
    {η : ℝ} (hη : 0 < η) : shiftedSmoothSublevelThreshold N d count η ≤ 1 / 2 :=
  polynomialSublevelThreshold_le_half _ _ (shiftedSmoothSublevelConstant_nonneg hN d)
    (by positivity) hη

theorem shiftedSmoothProduct_polynomial_sublevel {N d : ℕ} (hN : 0 < N) (hd : 0 < d)
    (a S : Fin N → ℝ) (hS : ∀ i, 0 < S i) (hZ : 0 < shiftedSmoothProductMass a S)
    (hlarge : ∀ i, 8 * (probabilityProfileLipschitz : ℝ) ≤ S i)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ i, 1 / S i ≤ δ)
    (P : MvPolynomial (Fin N) ℝ) (hdeg : ∀ i, P.degreeOf i ≤ d)
    (K u : ℝ) (hK : 0 ≤ K) (hu : 0 < u)
    (hLip : ∀ x y : Fin N → ℝ, (∀ i, |x i| ≤ 2) → (∀ i, |y i| ≤ 2) →
      |MvPolynomial.eval x P - MvPolynomial.eval y P| ≤ K * ‖x - y‖)
    (x₀ : Fin N → ℝ) (hx₀ : ∀ i, |x₀ i| ≤ 1) (hval : 1 ≤ |MvPolynomial.eval x₀ P|) :
    (shiftedSmoothProductFiniteWeights a S hS hZ).eventProbability
      (fun k => |MvPolynomial.eval (rectangularLatticePoint a S k.val) P| ≤ u) ≤
      shiftedSmoothSublevelConstant N d *
        ((u + K * δ) * (d + 1 : ℝ) ^ N) ^ (((N * d : ℕ) : ℝ)⁻¹) := by
  have h := shiftedPolynomial_grid_sublevel_bound_of_value hN hd
    (shiftedSmoothProductFiniteWeights a S hS hZ) Subtype.val Subtype.val_injective
    a S hS hδ hδ1 hmesh (rectangularWeightIndices_normalized_bound a S hS)
    P hdeg (2 ^ N) K u (by positivity) hK hu
    (fun k => by simpa only [Fintype.card_fin] using
      shiftedSmoothProductFiniteWeights_point_le a S hS hZ hlarge k)
    hLip x₀ hx₀ hval
  simpa only [shiftedSmoothSublevelConstant, mul_assoc] using h

theorem shiftedSmoothProduct_polynomial_family_threshold {N d : ℕ} (hN : 0 < N) (hd : 0 < d)
    {T : Type*} [Fintype T]
    (a S : Fin N → ℝ) (hS : ∀ i, 0 < S i) (hZ : 0 < shiftedSmoothProductMass a S)
    (hlarge : ∀ i, 8 * (probabilityProfileLipschitz : ℝ) ≤ S i)
    {δ η : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hη : 0 < η) (hmesh : ∀ i, 1 / S i ≤ δ)
    (P : T → MvPolynomial (Fin N) ℝ) (hdeg : ∀ t i, (P t).degreeOf i ≤ d)
    (K : ℝ) (hK : 0 ≤ K)
    (hLip : ∀ t x y, (∀ i, |x i| ≤ 2) → (∀ i, |y i| ≤ 2) →
      |MvPolynomial.eval x (P t) - MvPolynomial.eval y (P t)| ≤ K * ‖x - y‖)
    (x₀ : T → Fin N → ℝ) (hx₀ : ∀ t i, |x₀ t i| ≤ 1)
    (hval : ∀ t, 1 ≤ |MvPolynomial.eval (x₀ t) (P t)|)
    (hsmall : K * δ ≤ shiftedSmoothSublevelThreshold N d (Fintype.card T) η) :
    ((shiftedSmoothProductPMF a S hS hZ).map (fun k => decide
      (∃ t, |MvPolynomial.eval (rectangularLatticePoint a S k) (P t)| ≤
        shiftedSmoothSublevelThreshold N d (Fintype.card T) η)) true).toReal ≤ η / 2 := by
  let κ := shiftedSmoothSublevelThreshold N d (Fintype.card T) η
  let C := shiftedSmoothSublevelConstant N d
  let scale := (d + 1 : ℝ) ^ N
  have hκ : 0 < κ := shiftedSmoothSublevelThreshold_pos hN d _ hη
  have hC : 0 ≤ C := shiftedSmoothSublevelConstant_nonneg hN d
  have hs : 0 ≤ scale := by positivity
  simp only [decide_eq_classical]
  rw [← shiftedSmoothProductFiniteWeights_event_eq_map a S hS hZ]
  apply ((shiftedSmoothProductFiniteWeights a S hS hZ).eventProbability_union_bound _
    (fun t k => |MvPolynomial.eval (rectangularLatticePoint a S k.val) (P t)| ≤ κ)
    (fun _ h => h)).trans
  calc
    _ ≤ ∑ _t : T, C * (2 * κ * scale) ^ (((N * d : ℕ) : ℝ)⁻¹) := by
      apply Finset.sum_le_sum
      intro t _
      apply (shiftedSmoothProduct_polynomial_sublevel hN hd a S hS hZ hlarge hδ hδ1 hmesh
        (P t) (hdeg t) K κ hK hκ (hLip t) (x₀ t) (hx₀ t) (hval t)).trans
      apply mul_le_mul_of_nonneg_left _ hC
      apply Real.rpow_le_rpow
      · exact mul_nonneg (add_nonneg hκ.le (mul_nonneg hK hδ)) hs
      · exact mul_le_mul_of_nonneg_right (by dsimp only [κ] at *; linarith) hs
      · positivity
    _ = (Fintype.card T : ℝ) * C * (2 * κ * scale) ^ (((N * d : ℕ) : ℝ)⁻¹) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
    _ ≤ η / 2 := polynomialSublevelThreshold_total_bound (Nat.mul_pos hN hd) hC hs hη

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.SmoothMatrixBlockBudget
noncomputable section
namespace OAI

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators Classical

private theorem matrixBlock_decide_eq_classical (p : Prop) [d : Decidable p] :
    @decide p d = @decide p (Classical.propDecidable p) := by
  cases Subsingleton.elim d (Classical.propDecidable p)
  rfl

theorem smoothMatrixBlock_bad_probability {n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    {T : Type*} [Fintype T] (entry : T → (Fin n × Fin n ↪ Fin N))
    (a S : Fin N → ℝ) (hS : ∀ i, 0 < S i) (hZ : 0 < shiftedSmoothProductMass a S)
    (hlarge : ∀ i, 8 * (probabilityProfileLipschitz : ℝ) ≤ S i)
    {δ η : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hη : 0 < η) (hmesh : ∀ i, 1 / S i ≤ δ)
    (hsmall : embeddedMatrixDeterminantLip n N * δ ≤
      shiftedSmoothSublevelThreshold N n (Fintype.card T) η) :
    ((shiftedSmoothProductPMF a S hS hZ).map (fun k => decide
      (∃ t, |Matrix.det (fun i j : Fin n => rectangularLatticePoint a S k (entry t (i,j)))| ≤
        shiftedSmoothSublevelThreshold N n (Fintype.card T) η)) true).toReal ≤ η / 2 := by
  have h := shiftedSmoothProduct_polynomial_family_threshold hN hn a S hS hZ hlarge
    hδ hδ1 hη hmesh (fun t => embeddedMatrixDeterminantPolynomial (entry t))
    (fun t => embeddedMatrixDeterminantPolynomial_degree (entry t))
    (embeddedMatrixDeterminantLip n N) (embeddedMatrixDeterminantLip_nonneg n N)
    (fun t => embeddedMatrixDeterminantPolynomial_lipschitz (entry t))
    (fun t => embeddedMatrixIdentityPoint (entry t))
    (fun t => embeddedMatrixIdentityPoint_bound (entry t))
    (fun t => by rw [embeddedMatrixDeterminantPolynomial_identity]; norm_num) hsmall
  simpa only [embeddedMatrixDeterminantPolynomial_eval, matrixBlock_decide_eq_classical] using h

theorem smoothMatrixBlock_threshold_log_inv {N : ℕ} (hN : 0 < N) (n count : ℕ)
    {η : ℝ} (hη : 0 < η) :
    Real.log (shiftedSmoothSublevelThreshold N n count η)⁻¹ =
      Real.log 2 + Real.log (1 + (n + 1 : ℝ) ^ N) +
        (N * n : ℕ) * Real.log (1 + 2 * shiftedSmoothSublevelConstant N n * (count + 1 : ℝ) / η) :=
  polynomialSublevelThreshold_log_inv _ _ (shiftedSmoothSublevelConstant_nonneg hN n)
    (by positivity) hη

end Erdos3

end

section

namespace Erdos3

theorem embeddedMatrixDeterminantLip_le_exp (n N : ℕ) :
    embeddedMatrixDeterminantLip n N ≤
      Real.exp ((N : ℝ) + (n : ℝ) ^ 2 + 2 * n) := by
  have hN : (N : ℝ) ≤ Real.exp (N : ℝ) := by
    linarith [Real.add_one_le_exp (N : ℝ)]
  have hn : (n : ℝ) ≤ Real.exp (n : ℝ) := by
    linarith [Real.add_one_le_exp (n : ℝ)]
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpow : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
    calc
      _ ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) htwo n
      _ = _ := by rw [← Real.exp_nat_mul, mul_one]
  unfold embeddedMatrixDeterminantLip
  calc
    _ ≤ Real.exp (N : ℝ) *
        (Real.exp ((n : ℝ) ^ 2) * (Real.exp (n : ℝ) * Real.exp (n : ℝ))) := by
      gcongr
      exact factorial_le_exp_sq n
    _ = _ := by
      simp only [← Real.exp_add]
      congr 1
      ring

noncomputable def smoothMatrixBlockMesh (n N : ℕ) (κ : ℝ) : ℝ :=
  min 1 (κ / (embeddedMatrixDeterminantLip n N + 1))

theorem smoothMatrixBlockMesh_spec (n N : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    0 < smoothMatrixBlockMesh n N κ ∧ smoothMatrixBlockMesh n N κ ≤ 1 ∧
      embeddedMatrixDeterminantLip n N * smoothMatrixBlockMesh n N κ ≤ κ := by
  have hK := embeddedMatrixDeterminantLip_nonneg n N
  have hK1 : 0 < embeddedMatrixDeterminantLip n N + 1 := by positivity
  have hδ : 0 < smoothMatrixBlockMesh n N κ :=
    lt_min (by norm_num) (div_pos hκ hK1)
  have hmul : smoothMatrixBlockMesh n N κ * (embeddedMatrixDeterminantLip n N + 1) ≤ κ :=
    (le_div_iff₀ hK1).mp (min_le_right 1 (κ / (embeddedMatrixDeterminantLip n N + 1)))
  refine ⟨hδ, min_le_left _ _, ?_⟩
  nlinarith

theorem smoothMatrixBlockMesh_width_spec (n N : ℕ) {κ S : ℝ} (hκ : 0 < κ)
    (hS : max (8 * (probabilityProfileLipschitz : ℝ))
      (smoothMatrixBlockMesh n N κ)⁻¹ ≤ S) :
    0 < S ∧ 8 * (probabilityProfileLipschitz : ℝ) ≤ S ∧
      1 / S ≤ smoothMatrixBlockMesh n N κ := by
  have hδ := (smoothMatrixBlockMesh_spec n N hκ).1
  have hi : (smoothMatrixBlockMesh n N κ)⁻¹ ≤ S := (le_max_right _ _).trans hS
  have hS0 : 0 < S := (inv_pos.mpr hδ).trans_le hi
  refine ⟨hS0, (le_max_left _ _).trans hS, ?_⟩
  have h := (inv_le_inv₀ hS0 (inv_pos.mpr hδ)).mpr hi
  simpa only [inv_inv, one_div] using h

theorem smoothMatrixBlockMesh_inv_le_exp_of_lip_bound (n N : ℕ)
    {κ P Klog : ℝ} (hκ : 0 < κ) (hP : 0 ≤ P) (hKlog : 0 ≤ Klog)
    (hκP : κ⁻¹ ≤ Real.exp P)
    (hK : embeddedMatrixDeterminantLip n N ≤ Real.exp Klog) :
    (smoothMatrixBlockMesh n N κ)⁻¹ ≤ Real.exp (P + Klog + 1) := by
  have hK1 : embeddedMatrixDeterminantLip n N + 1 ≤ Real.exp (Klog + 1) := by
    simpa only [add_comm] using one_add_le_exp_succ hKlog hK
  unfold smoothMatrixBlockMesh
  apply inv_min_le_of_inv_le
  · simpa only [inv_one] using Real.one_le_exp (by positivity : 0 ≤ P + Klog + 1)
  · rw [inv_div, div_eq_mul_inv]
    calc
      _ ≤ Real.exp (Klog + 1) * Real.exp P :=
        mul_le_mul hK1 hκP (inv_nonneg.mpr hκ.le) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem smoothMatrixBlockMesh_inv_le_exp (n N : ℕ) {κ P : ℝ}
    (hκ : 0 < κ) (hP : 0 ≤ P) (hκP : κ⁻¹ ≤ Real.exp P) :
    (smoothMatrixBlockMesh n N κ)⁻¹ ≤
      Real.exp (P + ((N : ℝ) + (n : ℝ) ^ 2 + 2 * n) + 1) :=
  smoothMatrixBlockMesh_inv_le_exp_of_lip_bound n N hκ hP (by positivity) hκP
    (embeddedMatrixDeterminantLip_le_exp n N)

end Erdos3

end

section

namespace Erdos3
open scoped Classical

noncomputable def smoothMatrixBlockConstantLogBudget (N n : ℕ) : ℝ :=
  5 * (N : ℝ) + (n + 1 : ℝ) + n * (8 + (n + 1 : ℝ))

noncomputable def smoothMatrixBlockThresholdLogBudget (N n count : ℕ) (E : ℝ) : ℝ :=
  (N : ℝ) * n + 2 + ((N * n : ℕ) : ℝ) *
    (smoothMatrixBlockConstantLogBudget N n + count + E + 2)

theorem smoothMatrixBlockConstantLogBudget_nonneg (N n : ℕ) :
    0 ≤ smoothMatrixBlockConstantLogBudget N n := by
  unfold smoothMatrixBlockConstantLogBudget
  positivity

theorem smoothMatrixBlockThresholdLogBudget_nonneg (N n count : ℕ)
    {E : ℝ} (hE : 0 ≤ E) : 0 ≤ smoothMatrixBlockThresholdLogBudget N n count E := by
  unfold smoothMatrixBlockThresholdLogBudget
  have := smoothMatrixBlockConstantLogBudget_nonneg N n
  positivity

theorem shiftedSmoothSublevelConstant_le_exp {N n : ℕ}
    (hN : 0 < N) (hn : 0 < n) :
    shiftedSmoothSublevelConstant N n ≤ Real.exp (smoothMatrixBlockConstantLogBudget N n) := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hmulti := multivariateSublevelConstant_le_exp N n hn
  have hmulti0 := (multivariateSublevelConstant_pos hN n).le
  unfold shiftedSmoothSublevelConstant smoothMatrixBlockConstantLogBudget
  calc
    _ ≤ (Real.exp 1) ^ N * ((Real.exp 1) ^ N *
        Real.exp (3 * (N : ℝ) + (n + 1 : ℝ) + n * (8 + (n + 1 : ℝ)))) := by
      gcongr
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

theorem smoothMatrixBlock_scale_le_exp (N n : ℕ) :
    (n + 1 : ℝ) ^ N ≤ Real.exp ((N : ℝ) * n) := by
  have hb : (n + 1 : ℝ) ≤ Real.exp (n : ℝ) := Real.add_one_le_exp _
  calc
    _ ≤ (Real.exp (n : ℝ)) ^ N := pow_le_pow_left₀ (by positivity) hb N
    _ = _ := (Real.exp_nat_mul (n : ℝ) N).symm

theorem smoothMatrixBlock_threshold_inverse_le_exp {N n : ℕ}
    (hN : 0 < N) (hn : 0 < n) (count : ℕ)
    {η E : ℝ} (hη : 0 < η) (hE : 0 ≤ E) (hηb : η⁻¹ ≤ Real.exp E) :
    (shiftedSmoothSublevelThreshold N n count η)⁻¹ ≤
      Real.exp (smoothMatrixBlockThresholdLogBudget N n count E) := by
  exact polynomialSublevelThreshold_inverse_le_exp (N * n) count
    (shiftedSmoothSublevelConstant_nonneg hN n) (by positivity) hη
    (smoothMatrixBlockConstantLogBudget_nonneg N n) (by positivity) hE
    (shiftedSmoothSublevelConstant_le_exp hN hn)
    (smoothMatrixBlock_scale_le_exp N n) hηb

noncomputable def smoothMatrixBlockMeshLogBudget (N n count : ℕ) (E : ℝ) : ℝ :=
  smoothMatrixBlockThresholdLogBudget N n count E +
    ((N : ℝ) + (n : ℝ) ^ 2 + 2 * n) + 1

noncomputable def smoothMatrixBlockWidthLogBudget (N n count : ℕ) (E : ℝ) : ℝ :=
  smoothMatrixBlockMeshLogBudget N n count E + 8 + probabilityProfileLipschitz

theorem smoothMatrixBlockMeshLogBudget_nonneg (N n count : ℕ)
    {E : ℝ} (hE : 0 ≤ E) : 0 ≤ smoothMatrixBlockMeshLogBudget N n count E := by
  unfold smoothMatrixBlockMeshLogBudget
  have := smoothMatrixBlockThresholdLogBudget_nonneg N n count hE
  positivity

theorem smoothMatrixBlock_actual_mesh_inverse_le_exp {N n : ℕ}
    (hN : 0 < N) (hn : 0 < n) (count : ℕ)
    {η E : ℝ} (hη : 0 < η) (hE : 0 ≤ E) (hηb : η⁻¹ ≤ Real.exp E) :
    (smoothMatrixBlockMesh n N (shiftedSmoothSublevelThreshold N n count η))⁻¹ ≤
      Real.exp (smoothMatrixBlockMeshLogBudget N n count E) :=
  smoothMatrixBlockMesh_inv_le_exp n N (shiftedSmoothSublevelThreshold_pos hN n count hη)
    (smoothMatrixBlockThresholdLogBudget_nonneg N n count hE)
    (smoothMatrixBlock_threshold_inverse_le_exp hN hn count hη hE hηb)

theorem smoothMatrixBlock_actual_width_le_exp {N n : ℕ}
    (hN : 0 < N) (hn : 0 < n) (count : ℕ)
    {η E : ℝ} (hη : 0 < η) (hE : 0 ≤ E) (hηb : η⁻¹ ≤ Real.exp E) :
    max (8 * (probabilityProfileLipschitz : ℝ))
      (smoothMatrixBlockMesh n N (shiftedSmoothSublevelThreshold N n count η))⁻¹ ≤
      Real.exp (smoothMatrixBlockWidthLogBudget N n count E) := by
  have hB := smoothMatrixBlockMeshLogBudget_nonneg N n count hE
  have hL : (0 : ℝ) ≤ probabilityProfileLipschitz := NNReal.coe_nonneg _
  apply max_le
  · have h8 : (8 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
    have hLip : (probabilityProfileLipschitz : ℝ) ≤ Real.exp probabilityProfileLipschitz := by
      linarith [Real.add_one_le_exp (probabilityProfileLipschitz : ℝ)]
    calc
      _ ≤ Real.exp 8 * Real.exp probabilityProfileLipschitz :=
        mul_le_mul h8 hLip hL (Real.exp_pos _).le
      _ = Real.exp (8 + probabilityProfileLipschitz) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by unfold smoothMatrixBlockWidthLogBudget; linarith)
  · apply (smoothMatrixBlock_actual_mesh_inverse_le_exp hN hn count hη hE hηb).trans
    apply Real.exp_le_exp.mpr
    unfold smoothMatrixBlockWidthLogBudget
    linarith

theorem smoothMatrixBlock_bad_probability_of_exp_width {n N : ℕ}
    (hn : 0 < n) (hN : 0 < N) {T : Type*} [Fintype T]
    (entry : T → (Fin n × Fin n ↪ Fin N))
    (a S : Fin N → ℝ) (hS : ∀ i, 0 < S i)
    (hZ : 0 < shiftedSmoothProductMass a S)
    {η E : ℝ} (hη : 0 < η) (hE : 0 ≤ E) (hηb : η⁻¹ ≤ Real.exp E)
    (hwide : ∀ i, Real.exp (smoothMatrixBlockWidthLogBudget N n (Fintype.card T) E) ≤ S i) :
    ((shiftedSmoothProductPMF a S hS hZ).map (fun k => decide
      (∃ t, |Matrix.det (fun i j : Fin n => rectangularLatticePoint a S k (entry t (i,j)))| ≤
        shiftedSmoothSublevelThreshold N n (Fintype.card T) η)) true).toReal ≤ η / 2 := by
  classical
  have hκ := shiftedSmoothSublevelThreshold_pos hN n (Fintype.card T) hη
  have hδ := smoothMatrixBlockMesh_spec n N hκ
  have hwidth (i) := smoothMatrixBlockMesh_width_spec n N hκ
    ((smoothMatrixBlock_actual_width_le_exp hN hn (Fintype.card T) hη hE hηb).trans (hwide i))
  exact smoothMatrixBlock_bad_probability hn hN entry a S hS hZ
    (fun i => (hwidth i).2.1) hδ.1.le hδ.2.1 hη (fun i => (hwidth i).2.2) hδ.2.2

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AnisotropicSmoothPairLaw
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem independent_row_density_error {I X : Type*} [Fintype I] [Countable X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : I → PMF X) (A : I → ℝ) (f : I → X → ℝ) {B epsilon : ℝ}
    (hB : 1 ≤ B) (hepsilon : 0 ≤ epsilon)
    (hcap : ∀ i x, |f i x| ≤ B)
    (herror : ∀ i x, |A i * (p i x).toReal - f i x| ≤ epsilon) (x : I → X) :
    |(∏ i, A i) * (independentProductPMF p x).toReal - ∏ i, f i (x i)| ≤
      Fintype.card I * epsilon * (B + epsilon) ^ Fintype.card I := by
  rw [independentProductPMF_toReal, ← Finset.prod_mul_distrib]
  apply abs_finset_prod_sub_prod_le Finset.univ _ _ (by linarith) hepsilon
  · intro i _
    have h := abs_add_le (A i * (p i (x i)).toReal - f i (x i)) (f i (x i))
    have he := herror i (x i)
    have hc := hcap i (x i)
    rw [sub_add_cancel] at h
    linarith
  · intro i _
    exact (hcap i (x i)).trans (by linarith)
  · intro i _
    exact herror i (x i)

theorem product_masked_scalars {I : Type*} [Fintype I]
    (P : I → Prop) (f : I → ℝ) (m : ℝ) :
    (∏ i, if P i then m * f i else 0) =
      if ∀ i, P i then m ^ Fintype.card I * ∏ i, f i else 0 := by
  by_cases h : ∀ i, P i
  · simp [h, Finset.prod_mul_distrib]
  · have hn : ∃ i, ¬ P i := by simpa only [not_forall] using h
    obtain ⟨i, hi⟩ := hn
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem independent_masked_row_density_error {I X : Type*} [Fintype I] [Countable X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : I → PMF X) (A : I → ℝ) (P : I → X → Prop) (f : I → X → ℝ) (m : ℝ)
    {B epsilon : ℝ} (hB : 1 ≤ B) (hepsilon : 0 ≤ epsilon)
    (hcap : ∀ i x, |m * f i x| ≤ B)
    (herror : ∀ i x, |A i * (p i x).toReal - (if P i x then m * f i x else 0)| ≤ epsilon)
    (x : I → X) :
    |(∏ i, A i) * (independentProductPMF p x).toReal -
      (if ∀ i, P i (x i) then m ^ Fintype.card I * ∏ i, f i (x i) else 0)| ≤
      Fintype.card I * epsilon * (B + epsilon) ^ Fintype.card I := by
  have hc (i : I) (y : X) : |(if P i y then m * f i y else 0)| ≤ B := by
    split_ifs
    · exact hcap i y
    · simpa only [abs_zero] using zero_le_one.trans hB
  have h := independent_row_density_error p A (fun i y => if P i y then m * f i y else 0)
    hB hepsilon hc herror x
  rwa [product_masked_scalars] at h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Matrix

noncomputable def smoothPairCoefficientScale {J : Type*} (H L : ℝ) : Option J → ℝ :=
  fun c => match c with | none => H | some _ => H / L

theorem smoothPairCoefficientScale_pos {J : Type*} {H L : ℝ} (hH : 0 < H) (hL : 0 < L) :
    ∀ c : Option J, 0 < smoothPairCoefficientScale H L c := by
  intro c
  cases c
  · exact hH
  · exact div_pos hH hL

theorem affinePair_split_mulVec {J : Type*} [Fintype J] [DecidableEq J]
    (t u : J → ℤ) (k : J) (z : Option J → ℤ) :
    affinePairMatrix t u *ᵥ z =
      affinePairPivot t u k *ᵥ (smoothInputSplit (affinePairColumnEquiv k) z).1 +
      affinePairFree t u k *ᵥ (smoothInputSplit (affinePairColumnEquiv k) z).2 := by
  calc
    _ = Matrix.fromCols (affinePairPivot t u k) (affinePairFree t u k) *ᵥ
        (z ∘ affinePairColumnEquiv k) := by
      rw [affinePairPivot_columns, Matrix.submatrix_mulVec_equiv]
      simp only [Function.comp_def, Equiv.apply_symm_apply, id_eq]
    _ = _ := by
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, smoothInputSplit, Matrix.fromCols]

theorem smooth_pair_input_law {J : Type*} [Fintype J] [DecidableEq J]
    (k : J) {H L : ℝ} (hH : 0 < H) (hL : 0 < L)
    (hM : 0 < scaledInputMass (splitSmoothProductProfile {j : J // j ≠ k} (Fin 2))
      (affinePairScale H L) (fun _ => H / L)) :
    (smoothProductPMF (smoothPairCoefficientScale H L) (smoothPairCoefficientScale_pos hH hL)).map
        (smoothInputSplit (affinePairColumnEquiv k)) =
      scaledInputPMF (splitSmoothProductProfile {j : J // j ≠ k} (Fin 2))
        (fun z => (splitSmoothProductProfile_range _ _ z).1)
        (affinePairScale H L) (fun _ => H / L) (affinePairScale_pos hH hL)
        (fun _ => div_pos hH hL) (splitSmoothProductProfile_zero_outside _ _) hM := by
  have hs : (fun i => smoothPairCoefficientScale H L (affinePairColumnEquiv k (.inl i))) =
      affinePairScale H L := by
    funext i
    fin_cases i <;> rfl
  have ht : (fun j => smoothPairCoefficientScale H L (affinePairColumnEquiv k (.inr j))) =
      (fun _ : {j : J // j ≠ k} => H / L) := rfl
  have hm : 0 < scaledInputMass (splitSmoothProductProfile {j : J // j ≠ k} (Fin 2))
      (fun i => smoothPairCoefficientScale H L (affinePairColumnEquiv k (.inl i)))
      (fun j => smoothPairCoefficientScale H L (affinePairColumnEquiv k (.inr j))) := by
    simpa only [hs, ht] using hM
  have h := smoothInputSplit_law (affinePairColumnEquiv k) (smoothPairCoefficientScale H L)
    (smoothPairCoefficientScale_pos hH hL) hm
  simpa only [hs, ht] using h

theorem smooth_pair_row_law {J : Type*} [Fintype J] [DecidableEq J]
    (t u : J → ℤ) (k : J) {H L : ℝ} (hH : 0 < H) (hL : 0 < L)
    (hM : 0 < scaledInputMass (splitSmoothProductProfile {j : J // j ≠ k} (Fin 2))
      (affinePairScale H L) (fun _ => H / L)) :
    (smoothProductPMF (smoothPairCoefficientScale H L) (smoothPairCoefficientScale_pos hH hL)).map
        (fun z => affinePairMatrix t u *ᵥ z) =
      integerImagePMF (affinePairPivot t u k) (affinePairFree t u k)
        (splitSmoothProductProfile {j : J // j ≠ k} (Fin 2))
        (fun z => (splitSmoothProductProfile_range _ _ z).1)
        (affinePairScale H L) (fun _ => H / L) (affinePairScale_pos hH hL)
        (fun _ => div_pos hH hL) (splitSmoothProductProfile_zero_outside _ _) hM := by
  rw [integerImagePMF, ← smooth_pair_input_law k hH hL hM, PMF.map_comp]
  congr 1
  funext z
  exact affinePair_split_mulVec t u k z

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem smooth_affinePairRowDensity_cap {J : Type*} [Fintype J] [DecidableEq J]
    (t u : J → ℤ) (k : J) (hne : u k - t k ≠ 0)
    {H L C κ : ℝ} (hH : 0 < H) (hL : 0 < L) (hC : 1 ≤ C) (hκ : 0 < κ)
    (ht : |(t k : ℝ) / L| ≤ C) (hu : |(u k : ℝ) / L| ≤ C)
    (hgap : κ ≤ |((u k - t k : ℤ) : ℝ) / L|) (y : Fin 2 → ℝ) :
    |affinePairRowDensity t u k hne H L hH hL
      (splitSmoothProductProfile {j : J // j ≠ k} (Fin 2)) y| ≤
      2 * (4 * C / κ) ^ 2 * (2 : ℝ) ^ Fintype.card {j : J // j ≠ k} := by
  have hA : (affinePairPivot t u k).det ≠ 0 := by rwa [affinePairPivot_det]
  let e := normalizedPivotEquiv (affinePairPivot t u k) hA (affinePairScale H L)
    (fun _ => H) (affinePairScale_pos hH hL) (fun _ => hH)
  let b := matrixSupCLM (normalizedIntegerColumns (affinePairFree t u k) (fun _ => H / L) (fun _ => H))
  have hinv : ‖e.symm.toContinuousLinearMap‖ ≤ 4 * C / κ := by
    dsimp only [e]
    rw [normalizedPivotEquiv_inverse_eq]
    exact normalized_affinePairPivot_inverse t u k hH.ne' hL.ne' hC hκ ht hu hgap
  have hb (z : ({j : J // j ≠ k} → ℝ) × (Fin 2 → ℝ)) :
      ‖splitSmoothProductProfile {j : J // j ≠ k} (Fin 2) z‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (splitSmoothProductProfile_range _ _ z).1]
    exact (splitSmoothProductProfile_range _ _ z).2
  have h := pivotOutputDensity_abs_le_uniform e b _ zero_le_one zero_le_one
    (splitSmoothProductProfile_zero_outside _ _) hb hinv y
  norm_num at h
  simpa [affinePairRowDensity, normalizedFiberDensity, e, b] using h

theorem smooth_affinePairRowDensity_lipschitz {J : Type*} [Fintype J] [DecidableEq J]
    (t u : J → ℤ) (k : J) (hne : u k - t k ≠ 0)
    {H L C κ : ℝ} (hH : 0 < H) (hL : 0 < L) (hC : 1 ≤ C) (hκ : 0 < κ)
    (ht : |(t k : ℝ) / L| ≤ C) (hu : |(u k : ℝ) / L| ≤ C)
    (hgap : κ ≤ |((u k - t k : ℤ) : ℝ) / L|) :
    LipschitzWith (Real.toNNReal (2 * (4 * C / κ) ^ 3 * (smoothPairRowLipschitz k : ℝ) *
      (2 : ℝ) ^ Fintype.card {j : J // j ≠ k}))
      (affinePairRowDensity t u k hne H L hH hL
        (splitSmoothProductProfile {j : J // j ≠ k} (Fin 2))) := by
  have hA : (affinePairPivot t u k).det ≠ 0 := by rwa [affinePairPivot_det]
  let e := normalizedPivotEquiv (affinePairPivot t u k) hA (affinePairScale H L)
    (fun _ => H) (affinePairScale_pos hH hL) (fun _ => hH)
  let b := matrixSupCLM (normalizedIntegerColumns (affinePairFree t u k) (fun _ => H / L) (fun _ => H))
  have hU : 0 ≤ 4 * C / κ := div_nonneg (by linarith) hκ.le
  have hinv : ‖e.symm.toContinuousLinearMap‖ ≤ 4 * C / κ := by
    dsimp only [e]
    rw [normalizedPivotEquiv_inverse_eq]
    exact normalized_affinePairPivot_inverse t u k hH.ne' hL.ne' hC hκ ht hu hgap
  have hLip : LipschitzWith (smoothPairRowLipschitz k)
      (splitSmoothProductProfile {j : J // j ≠ k} (Fin 2)) := by
    simpa only [smoothPairRowLipschitz, Fintype.card_fin] using
      splitSmoothProductProfile_lipschitz {j : J // j ≠ k} (Fin 2)
  have h := pivotOutputDensity_lipschitz e b 1 (smoothPairRowLipschitz k) hLip
    (splitSmoothProductProfile_zero_outside _ _)
  apply h.weaken
  apply NNReal.coe_le_coe.mp
  rw [Real.coe_toNNReal _ (by positivity)]
  change inverseJacobian e * (smoothPairRowLipschitz k : ℝ) * (2 * 1) ^ Fintype.card {j : J // j ≠ k} *
    ‖e.symm.toContinuousLinearMap‖ ≤ _
  rw [mul_one]
  have hj := inverseJacobian_le_norm_bound e hinv
  norm_num at hj
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hj (smoothPairRowLipschitz k).coe_nonneg)
    (by positivity : 0 ≤ (2 : ℝ) ^ Fintype.card {j : J // j ≠ k})
  apply (mul_le_mul hm hinv (norm_nonneg _) (by positivity)).trans_eq
  ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Matrix NNReal

theorem centeredSmoothAffinePairRows_law {K I : Type*} [Fintype K] [Fintype I]
    (S : Option K → ℝ) (hS : ∀ j, 0 < S j) (t u : K → ℤ) :
    (smoothProductPMF (fun z : Option K × I => S z.1) (fun z => hS z.1)).map
        (smoothAffinePairRows t u) =
      independentProductPMF (fun _ : I => (smoothProductPMF S hS).map
        (fun z => affinePairMatrix t u *ᵥ z)) := by
  have h := congrArg (fun p : PMF (I → Option K → ℤ) =>
    p.map (fun rows i => affinePairMatrix t u *ᵥ rows i))
      (smoothProductPMF_rows (fun z : Option K × I => S z.1) (fun z => hS z.1))
  rw [PMF.map_comp, independentProductPMF_map] at h
  exact h

noncomputable def smoothPairProbabilityError {J : Type*} [Fintype J] [DecidableEq J]
    (k : J) (Q : ℕ) (C κ δ : ℝ) : ℝ :=
  normalizedFiberErrorConstant 2 (Fintype.card {j : J // j ≠ k}) Q
    (4 * C / κ) ((Fintype.card J : ℝ) * C) 1 1 (smoothPairRowLipschitz k) * δ

noncomputable def smoothPairProbabilityCap {J : Type*} [Fintype J] [DecidableEq J]
    (k : J) (Q : ℕ) (C κ : ℝ) : ℝ :=
  1 + (Q : ℝ) * (2 * (4 * C / κ) ^ 2 * 2 ^ Fintype.card {j : J // j ≠ k})

theorem smooth_pair_actual_row_error {J : Type*} [Fintype J] [DecidableEq J]
    (t u : J → ℤ) (k : J) (hne : u k - t k ≠ 0)
    {H L C κ δ : ℝ} (Q : ℕ) (hH : 0 < H) (hL : 1 ≤ L) (hC : 1 ≤ C) (hκ : 0 < κ)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ht : ∀ j, |(t j : ℝ) / L| ≤ C) (hu : ∀ j, |(u j : ℝ) / L| ≤ C)
    (hgap : κ ≤ |((u k - t k : ℤ) : ℝ) / L|)
    (hQ : (BohrLattice.Primitive.content (fun j => u j - t j)).natAbs ≤ Q)
    (hmesh : ((u k - t k).natAbs : ℝ) * L / H ≤ δ)
    (hsmall : (4 : ℝ) ^ (2 + Fintype.card {j : J // j ≠ k}) *
      smoothPairRowLipschitz k * δ ≤ 1 / 2) (v : Fin 2 → ℤ) :
    |H ^ 2 * ((smoothProductPMF (smoothPairCoefficientScale H L)
          (smoothPairCoefficientScale_pos hH (zero_lt_one.trans_le hL))).map
          (fun z => affinePairMatrix t u *ᵥ z) v).toReal -
      (if BohrLattice.Primitive.content (fun j => u j - t j) ∣ v 1 - v 0 then
        ((BohrLattice.Primitive.content (fun j => u j - t j)).natAbs : ℝ) *
          affinePairRowDensity t u k hne H L hH (zero_lt_one.trans_le hL)
            (splitSmoothProductProfile {j : J // j ≠ k} (Fin 2))
            (fun i => (v i : ℝ) / H) else 0)| ≤
      smoothPairProbabilityError k Q C κ δ := by
  obtain ⟨hM, he⟩ := smooth_affinePair_probability_law t u k hne Q hH hL hC hκ
    hδ hδ1 ht hu hgap hQ hmesh hsmall
  rw [smooth_pair_row_law t u k hH (zero_lt_one.trans_le hL) hM]
  exact he v

theorem smooth_pair_product_probability_law {J I : Type*}
    [Fintype J] [DecidableEq J] [Fintype I]
    (t u : J → ℤ) (k : J) (hne : u k - t k ≠ 0)
    {H L C κ δ : ℝ} (Q : ℕ) (hH : 0 < H) (hL : 1 ≤ L) (hC : 1 ≤ C) (hκ : 0 < κ)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ht : ∀ j, |(t j : ℝ) / L| ≤ C) (hu : ∀ j, |(u j : ℝ) / L| ≤ C)
    (hgap : κ ≤ |((u k - t k : ℤ) : ℝ) / L|)
    (hQ : (BohrLattice.Primitive.content (fun j => u j - t j)).natAbs ≤ Q)
    (hmesh : ((u k - t k).natAbs : ℝ) * L / H ≤ δ)
    (hsmall : (4 : ℝ) ^ (2 + Fintype.card {j : J // j ≠ k}) *
      smoothPairRowLipschitz k * δ ≤ 1 / 2) (v : I → Fin 2 → ℤ) :
    |H ^ (2 * Fintype.card I) *
        ((smoothProductPMF (fun z : Option J × I => smoothPairCoefficientScale H L z.1)
          (fun z => smoothPairCoefficientScale_pos hH (zero_lt_one.trans_le hL) z.1)).map
          (smoothAffinePairRows t u) v).toReal -
      (if ∀ i, BohrLattice.Primitive.content (fun j => u j - t j) ∣ v i 1 - v i 0 then
        ((BohrLattice.Primitive.content (fun j => u j - t j)).natAbs : ℝ) ^ Fintype.card I *
          ∏ i, affinePairRowDensity t u k hne H L hH (zero_lt_one.trans_le hL)
            (splitSmoothProductProfile {j : J // j ≠ k} (Fin 2))
            (fun j => (v i j : ℝ) / H) else 0)| ≤
      Fintype.card I * smoothPairProbabilityError k Q C κ δ *
        (smoothPairProbabilityCap k Q C κ + smoothPairProbabilityError k Q C κ δ) ^ Fintype.card I := by
  classical
  let density : (Fin 2 → ℤ) → ℝ := fun v =>
    affinePairRowDensity t u k hne H L hH (zero_lt_one.trans_le hL)
      (splitSmoothProductProfile {j : J // j ≠ k} (Fin 2)) (fun j => (v j : ℝ) / H)
  let m : ℝ := (BohrLattice.Primitive.content (fun j => u j - t j)).natAbs
  have hrow := smooth_pair_actual_row_error t u k hne Q hH hL hC hκ hδ hδ1 ht hu hgap hQ hmesh hsmall
  have hepsilon : 0 ≤ smoothPairProbabilityError k Q C κ δ := (abs_nonneg _).trans (hrow 0)
  have hbound (v : Fin 2 → ℤ) : |density v| ≤
      2 * (4 * C / κ) ^ 2 * 2 ^ Fintype.card {j : J // j ≠ k} :=
    smooth_affinePairRowDensity_cap t u k hne hH (zero_lt_one.trans_le hL) hC hκ (ht k) (hu k) hgap _
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hmQ : m ≤ Q := by
    dsimp only [m]
    exact_mod_cast hQ
  have hcap0 : 0 ≤ 2 * (4 * C / κ) ^ 2 * 2 ^ Fintype.card {j : J // j ≠ k} := by positivity
  have hB : 1 ≤ smoothPairProbabilityCap k Q C κ := by
    unfold smoothPairProbabilityCap
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hcap0)
  have hcap (v : Fin 2 → ℤ) : |m * density v| ≤ smoothPairProbabilityCap k Q C κ := by
    rw [abs_mul, abs_of_nonneg hm]
    apply (mul_le_mul hmQ (hbound v) (abs_nonneg _) (Nat.cast_nonneg _)).trans
    change (Q : ℝ) * _ ≤ 1 + (Q : ℝ) * _
    linarith
  rw [centeredSmoothAffinePairRows_law]
  have h := independent_masked_row_density_error
    (fun _ : I => (smoothProductPMF (smoothPairCoefficientScale H L)
      (smoothPairCoefficientScale_pos hH (zero_lt_one.trans_le hL))).map
        (fun z => affinePairMatrix t u *ᵥ z))
    (fun _ => H ^ 2) (fun _ v => BohrLattice.Primitive.content (fun j => u j - t j) ∣ v 1 - v 0)
    (fun _ => density) m hB hepsilon (fun _ => hcap) (fun _ x => by
      by_cases hx : BohrLattice.Primitive.content (fun j => u j - t j) ∣ x 1 - x 0
      · simpa only [hx, ite_true, m, density] using hrow x
      · simpa only [hx, ite_false] using hrow x) v
  simpa only [Finset.prod_const, Finset.card_univ, ← pow_mul, density, m] using h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Matrix NNReal

theorem affine_pair_shift_divisibility {J : Type*} [Fintype J]
    (t u : J → ℤ) (b : Option J → ℤ) (v : Fin 2 → ℤ) :
    (BohrLattice.Primitive.content (fun j => u j - t j) ∣
      (v 1 - (affinePairMatrix t u *ᵥ b) 1) - (v 0 - (affinePairMatrix t u *ᵥ b) 0)) ↔
      BohrLattice.Primitive.content (fun j => u j - t j) ∣ v 1 - v 0 := by
  have hb : affinePairMatrix t u *ᵥ b ∈ affinePairImage t u := ⟨b, rfl⟩
  have hd := (affinePairImage_iff_content_dvd t u _).mp hb
  rw [show (v 1 - (affinePairMatrix t u *ᵥ b) 1) - (v 0 - (affinePairMatrix t u *ᵥ b) 0) =
    (v 1 - v 0) - ((affinePairMatrix t u *ᵥ b) 1 - (affinePairMatrix t u *ᵥ b) 0) by ring]
  exact dvd_sub_left hd

theorem shifted_smooth_pair_product_probability_law {J I : Type*}
    [Fintype J] [DecidableEq J] [Fintype I]
    (t u : J → ℤ) (k : J) (hne : u k - t k ≠ 0)
    {H L C κ δ : ℝ} (Q : ℕ) (hH : 0 < H) (hL : 1 ≤ L) (hC : 1 ≤ C) (hκ : 0 < κ)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ht : ∀ j, |(t j : ℝ) / L| ≤ C) (hu : ∀ j, |(u j : ℝ) / L| ≤ C)
    (hgap : κ ≤ |((u k - t k : ℤ) : ℝ) / L|)
    (hQ : (BohrLattice.Primitive.content (fun j => u j - t j)).natAbs ≤ Q)
    (hmesh : ((u k - t k).natAbs : ℝ) * L / H ≤ δ)
    (hsmall : (4 : ℝ) ^ (2 + Fintype.card {j : J // j ≠ k}) *
      smoothPairRowLipschitz k * δ ≤ 1 / 2)
    (b : Option J × I → ℤ)
    (hZ : 0 < shiftedSmoothProductMass (fun z => (b z : ℝ))
      (fun z : Option J × I => smoothPairCoefficientScale H L z.1))
    (v : I → Fin 2 → ℤ) :
    |H ^ (2 * Fintype.card I) *
        ((shiftedSmoothProductPMF (fun z => (b z : ℝ))
          (fun z : Option J × I => smoothPairCoefficientScale H L z.1)
          (fun z => smoothPairCoefficientScale_pos hH (zero_lt_one.trans_le hL) z.1) hZ).map
          (smoothAffinePairRows t u) v).toReal -
      (if ∀ i, BohrLattice.Primitive.content (fun j => u j - t j) ∣ v i 1 - v i 0 then
        ((BohrLattice.Primitive.content (fun j => u j - t j)).natAbs : ℝ) ^ Fintype.card I *
          ∏ i, affinePairRowDensity t u k hne H L hH (zero_lt_one.trans_le hL)
            (splitSmoothProductProfile {j : J // j ≠ k} (Fin 2))
            (fun j => ((v i j - smoothAffinePairRows t u b i j : ℤ) : ℝ) / H) else 0)| ≤
      Fintype.card I * smoothPairProbabilityError k Q C κ δ *
        (smoothPairProbabilityCap k Q C κ + smoothPairProbabilityError k Q C κ δ) ^ Fintype.card I := by
  classical
  rw [shiftedSmoothAffinePairRows_integer_apply]
  have h := smooth_pair_product_probability_law t u k hne Q hH hL hC hκ hδ hδ1 ht hu hgap
    hQ hmesh hsmall (v - smoothAffinePairRows t u b)
  have hm : (∀ i, BohrLattice.Primitive.content (fun j => u j - t j) ∣
      (v i 1 - smoothAffinePairRows t u b i 1) - (v i 0 - smoothAffinePairRows t u b i 0)) ↔
      (∀ i, BohrLattice.Primitive.content (fun j => u j - t j) ∣ v i 1 - v i 0) :=
    forall_congr' (fun i => affine_pair_shift_divisibility t u (independentArrayRows b i) (v i))
  simpa only [Pi.sub_apply, hm] using h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Matrix NNReal

theorem centeredSmoothAffinePairRows_variable {J I : Type*} [Fintype J] [Fintype I]
    (S : Option J × I → ℝ) (hS : ∀ z, 0 < S z) (t u : J → ℤ) :
    (smoothProductPMF S hS).map (smoothAffinePairRows t u) =
      independentProductPMF (fun i => (smoothProductPMF (fun j => S (j, i))
        (fun j => hS (j, i))).map (fun z => affinePairMatrix t u *ᵥ z)) := by
  have h := congrArg (fun p : PMF (I → Option J → ℤ) =>
    p.map (fun rows i => affinePairMatrix t u *ᵥ rows i)) (smoothProductPMF_rows S hS)
  rw [PMF.map_comp, independentProductPMF_map] at h
  exact h

theorem smoothPairProbabilityError_nonneg {J : Type*} [Fintype J] [DecidableEq J]
    (k : J) (Q : ℕ) (C κ δ : ℝ) (hδ : 0 ≤ δ) :
    0 ≤ smoothPairProbabilityError k Q C κ δ := by
  unfold smoothPairProbabilityError normalizedFiberErrorConstant integerFiberErrorConstant
  positivity

theorem anisotropic_smooth_pair_product_probability_law {J I : Type*}
    [Fintype J] [DecidableEq J] [Fintype I]
    (t u : J → ℤ) (k : J) (hne : u k - t k ≠ 0)
    (H : I → ℝ) {L C κ δ : ℝ} (Q : ℕ) (hH : ∀ i, 0 < H i) (hL : 1 ≤ L) (hC : 1 ≤ C) (hκ : 0 < κ)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ht : ∀ j, |(t j : ℝ) / L| ≤ C) (hu : ∀ j, |(u j : ℝ) / L| ≤ C)
    (hgap : κ ≤ |((u k - t k : ℤ) : ℝ) / L|)
    (hQ : (BohrLattice.Primitive.content (fun j => u j - t j)).natAbs ≤ Q)
    (hmesh : ∀ i, ((u k - t k).natAbs : ℝ) * L / H i ≤ δ)
    (hsmall : (4 : ℝ) ^ (2 + Fintype.card {j : J // j ≠ k}) *
      smoothPairRowLipschitz k * δ ≤ 1 / 2) (v : I → Fin 2 → ℤ) :
    |(∏ i, H i ^ 2) *
        ((smoothProductPMF (fun z : Option J × I => smoothPairCoefficientScale (H z.2) L z.1)
          (fun z => smoothPairCoefficientScale_pos (hH z.2) (zero_lt_one.trans_le hL) z.1)).map
          (smoothAffinePairRows t u) v).toReal -
      (if ∀ i, BohrLattice.Primitive.content (fun j => u j - t j) ∣ v i 1 - v i 0 then
        ((BohrLattice.Primitive.content (fun j => u j - t j)).natAbs : ℝ) ^ Fintype.card I *
          ∏ i, affinePairRowDensity t u k hne (H i) L (hH i) (zero_lt_one.trans_le hL)
            (splitSmoothProductProfile {j : J // j ≠ k} (Fin 2))
            (fun j => (v i j : ℝ) / H i) else 0)| ≤
      Fintype.card I * smoothPairProbabilityError k Q C κ δ *
        (smoothPairProbabilityCap k Q C κ + smoothPairProbabilityError k Q C κ δ) ^ Fintype.card I := by
  classical
  let density : I → (Fin 2 → ℤ) → ℝ := fun i v =>
    affinePairRowDensity t u k hne (H i) L (hH i) (zero_lt_one.trans_le hL)
      (splitSmoothProductProfile {j : J // j ≠ k} (Fin 2)) (fun j => (v j : ℝ) / H i)
  let m : ℝ := (BohrLattice.Primitive.content (fun j => u j - t j)).natAbs
  have hrow (i : I) := smooth_pair_actual_row_error t u k hne Q (hH i) hL hC hκ hδ hδ1 ht hu hgap hQ (hmesh i) hsmall
  have hepsilon : 0 ≤ smoothPairProbabilityError k Q C κ δ := smoothPairProbabilityError_nonneg k Q C κ δ hδ
  have hbound (i : I) (v : Fin 2 → ℤ) : |density i v| ≤
      2 * (4 * C / κ) ^ 2 * 2 ^ Fintype.card {j : J // j ≠ k} :=
    smooth_affinePairRowDensity_cap t u k hne (hH i) (zero_lt_one.trans_le hL) hC hκ (ht k) (hu k) hgap _
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hmQ : m ≤ Q := by
    dsimp only [m]
    exact_mod_cast hQ
  have hcap0 : 0 ≤ 2 * (4 * C / κ) ^ 2 * 2 ^ Fintype.card {j : J // j ≠ k} := by positivity
  have hB : 1 ≤ smoothPairProbabilityCap k Q C κ := by
    unfold smoothPairProbabilityCap
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hcap0)
  have hcap (i : I) (v : Fin 2 → ℤ) : |m * density i v| ≤ smoothPairProbabilityCap k Q C κ := by
    rw [abs_mul, abs_of_nonneg hm]
    apply (mul_le_mul hmQ (hbound i v) (abs_nonneg _) (Nat.cast_nonneg _)).trans
    change (Q : ℝ) * _ ≤ 1 + (Q : ℝ) * _
    linarith
  rw [centeredSmoothAffinePairRows_variable]
  have h := independent_masked_row_density_error
    (fun i : I => (smoothProductPMF (smoothPairCoefficientScale (H i) L)
      (smoothPairCoefficientScale_pos (hH i) (zero_lt_one.trans_le hL))).map
        (fun z => affinePairMatrix t u *ᵥ z))
    (fun i => H i ^ 2) (fun _ v => BohrLattice.Primitive.content (fun j => u j - t j) ∣ v 1 - v 0)
    density m hB hepsilon hcap (fun i x => by
      by_cases hx : BohrLattice.Primitive.content (fun j => u j - t j) ∣ x 1 - x 0
      · simpa only [hx, ite_true, m, density] using hrow i x
      · simpa only [hx, ite_false] using hrow i x) v
  simpa only [density, m] using h

theorem shifted_anisotropic_smooth_pair_product_probability_law {J I : Type*}
    [Fintype J] [DecidableEq J] [Fintype I]
    (t u : J → ℤ) (k : J) (hne : u k - t k ≠ 0)
    (H : I → ℝ) {L C κ δ : ℝ} (Q : ℕ) (hH : ∀ i, 0 < H i) (hL : 1 ≤ L) (hC : 1 ≤ C) (hκ : 0 < κ)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ht : ∀ j, |(t j : ℝ) / L| ≤ C) (hu : ∀ j, |(u j : ℝ) / L| ≤ C)
    (hgap : κ ≤ |((u k - t k : ℤ) : ℝ) / L|)
    (hQ : (BohrLattice.Primitive.content (fun j => u j - t j)).natAbs ≤ Q)
    (hmesh : ∀ i, ((u k - t k).natAbs : ℝ) * L / H i ≤ δ)
    (hsmall : (4 : ℝ) ^ (2 + Fintype.card {j : J // j ≠ k}) *
      smoothPairRowLipschitz k * δ ≤ 1 / 2)
    (b : Option J × I → ℤ)
    (hZ : 0 < shiftedSmoothProductMass (fun z => (b z : ℝ))
      (fun z : Option J × I => smoothPairCoefficientScale (H z.2) L z.1))
    (v : I → Fin 2 → ℤ) :
    |(∏ i, H i ^ 2) *
        ((shiftedSmoothProductPMF (fun z => (b z : ℝ))
          (fun z : Option J × I => smoothPairCoefficientScale (H z.2) L z.1)
          (fun z => smoothPairCoefficientScale_pos (hH z.2) (zero_lt_one.trans_le hL) z.1) hZ).map
          (smoothAffinePairRows t u) v).toReal -
      (if ∀ i, BohrLattice.Primitive.content (fun j => u j - t j) ∣ v i 1 - v i 0 then
        ((BohrLattice.Primitive.content (fun j => u j - t j)).natAbs : ℝ) ^ Fintype.card I *
          ∏ i, affinePairRowDensity t u k hne (H i) L (hH i) (zero_lt_one.trans_le hL)
            (splitSmoothProductProfile {j : J // j ≠ k} (Fin 2))
            (fun j => ((v i j - smoothAffinePairRows t u b i j : ℤ) : ℝ) / H i) else 0)| ≤
      Fintype.card I * smoothPairProbabilityError k Q C κ δ *
        (smoothPairProbabilityCap k Q C κ + smoothPairProbabilityError k Q C κ δ) ^ Fintype.card I := by
  classical
  rw [shiftedSmoothAffinePairRows_integer_apply]
  have h := anisotropic_smooth_pair_product_probability_law t u k hne H Q hH hL hC hκ hδ hδ1 ht hu hgap
    hQ hmesh hsmall (v - smoothAffinePairRows t u b)
  have hm : (∀ i, BohrLattice.Primitive.content (fun j => u j - t j) ∣
      (v i 1 - smoothAffinePairRows t u b i 1) - (v i 0 - smoothAffinePairRows t u b i 0)) ↔
      (∀ i, BohrLattice.Primitive.content (fun j => u j - t j) ∣ v i 1 - v i 0) :=
    forall_congr' (fun i => affine_pair_shift_divisibility t u (independentArrayRows b i) (v i))
  simpa only [Pi.sub_apply, hm] using h

end Erdos3

end

end OAI
end

