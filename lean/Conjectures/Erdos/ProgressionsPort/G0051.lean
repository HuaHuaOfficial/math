import Conjectures.Erdos.ProgressionsPort.G0044
import Conjectures.Erdos.ProgressionsPort.G0045
import Conjectures.Erdos.ProgressionsPort.G0046

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Polynomial.TrivialPolynomialData
noncomputable section
namespace OAI

section

namespace Erdos3

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

namespace NilpotentLieFiltration

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (w : σ → ℕ)

theorem polynomialSlowBound_one (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    {M : ℝ} (hM : 0 ≤ M) : F.PolynomialSlowBound b w T M 1 := by
  intro α i
  change |(b.baseChange ℝ).repr (coefficients (0 : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α) i| ≤ _
  simp only [map_zero, Finsupp.zero_apply, abs_zero]
  exact div_nonneg hM (monomialScale_pos T hT α).le

theorem polynomialRationalGrid_one (q : ℕ) : F.PolynomialRationalGrid b w q 1 := by
  refine ⟨fun _ => 0, ?_⟩
  funext z
  simp only [Pi.smul_apply, smul_eq_mul, Int.cast_zero]
  change (0 : ℝ) = (q : ℝ) * (b.baseChange ℝ).repr
    (coefficients (0 : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) z.1) z.2
  simp only [map_zero, Finsupp.zero_apply, mul_zero]

theorem piRealOrbit_one {κ : Type*} [Fintype κ] {L : κ → Type*}
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ}
    (F : ∀ i, NilpotentLieFiltration (L i) s) {σ : Type*} (w : σ → ℕ) :
    piRealOrbit F (fun _ => (1 : (F _).realification.PolynomialOrbit w)) = 1 := by
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  change (∑ i, VectorPolynomial.map ((realProductSingle i).restrictScalars ℚ)
    (0 : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L i))) = 0
  simp only [map_zero, Finset.sum_const_zero]

end NilpotentLieFiltration

namespace RationalFilteredNilmanifold.Niltest

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}

theorem const_zero_complexity_of {T : D.Niltest w} {p : ℝ} (hT : T.ComplexityLE p) :
    (const D w 0).ComplexityLE p := by
  refine ⟨hT.1, ?_⟩
  change Real.log (2 + (‖(0 : ℂ)‖₊ : ℝ) + (0 : ℝ)) ≤ p
  simp only [nnnorm_zero, NNReal.coe_zero, add_zero]
  exact (Real.log_le_log (by norm_num)
    (show (2 : ℝ) ≤ 2 + T.normBound + T.lipBound by
      linarith [T.normBound.coe_nonneg, T.lipBound.coe_nonneg])).trans hT.2

theorem const_zero_unit_interval (D : RationalFilteredNilmanifold L s d) (w : σ → ℕ) :
    (const D w 0).UnitIntervalValued := by
  intro x
  simp only [const, Complex.zero_im, Complex.zero_re, le_refl, zero_le_one, and_self]

end RationalFilteredNilmanifold.Niltest
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RankPreparationSizes
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators TensorProduct

def rankCutDirectionHeight (ambient columns rows H R : ℕ) : ℕ :=
  (columns + 1) *
    (H * rationalKernelHeight (rows + 1) ((ambient + 1) * (R * H) ^ ambient)) ^ columns

theorem integerPolynomialQuotient_eval {I : Type*} (D : ℕ) (Q : MvPolynomial I ℤ)
    (x : I → ℤ) :
    MvPolynomial.eval (fun i => (x i : ℝ))
      (MvPolynomial.C (1 / (D : ℝ)) * MvPolynomial.map (Int.castRingHom ℝ) Q) =
      (MvPolynomial.eval x Q : ℝ) / D := by
  have he : (MvPolynomial.eval x Q : ℝ) =
      MvPolynomial.eval (fun i => (x i : ℝ)) (MvPolynomial.map (Int.castRingHom ℝ) Q) :=
    MvPolynomial.map_eval (Int.castRingHom ℝ) x Q
  rw [map_mul, MvPolynomial.eval_C, ← he]
  simp only [div_eq_mul_inv]
  ring

theorem exists_rankPreparationStep {I J C V : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [Fintype C] [Fintype V]
    (B : Matrix J C ℚ) (A : Matrix V J ℚ) (p : VectorPolynomial I ℝ (J → ℝ))
    (N : I → ℕ) {H R h : ℕ} {δ : ℝ}
    (hH : 1 ≤ H) (hR : 1 ≤ R) (hδ : 0 < δ) (hN : ∀ i, 0 < N i)
    (hB : ∀ i j, RationalHeightLE (B i j) H)
    (hA : ∀ i j, RationalHeightLE (A i j) R)
    (hp : DegreeLE (fun _ => 1) (h + 1) p)
    (hmem : ∀ α, coefficients p α ∈ jointRationalSpace B A)
    (hfail : ¬ HasLayerSamplingRank (h + 1) (fun i => (N i : ℝ)) R (jointRationalSpace B A) p)
    (f : (∀ i, Fin (N i)) → ℝ) :
    let W := jointRationalSpace B A
    let He := rankCutDirectionHeight (Fintype.card J) (Fintype.card C) (Fintype.card V) H R
    let K := (((h + 1 : ℕ) : ℝ) + 1) * ((Fintype.card I : ℝ) + 1) ^ (h + 1) *
      R * Fintype.card I * ((h + 1 : ℕ) : ℝ) * He
    let ρ := min 1 (δ / (K + 1))
    (∀ i, 4 * ((R * He ^ Fintype.card J : ℕ) : ℝ) ≤ ρ * N i) →
    ∃ (a : J → ℤ) (e : J → ℚ) (q : ℕ) (S : ResidueBoxSlice N q)
      (cut : VectorPolynomial I ℝ (J → ℝ)) (l E : MvPolynomial I ℝ)
      (integerPart : J → MvPolynomial I ℤ) (c : J → ℝ),
      cut = map (samplingRankProjection a (fun i => (e i : ℝ))) p ∧
      (∀ i, |(a i : ℝ)| ≤ R) ∧ (∀ i, RationalHeightLE (e i) He) ∧
      (fun i => (e i : ℝ)) ∈ W ∧ integerRowLinear a (fun i => (e i : ℝ)) = 1 ∧
      (∀ α, coefficients cut α ∈ W ⊓ LinearMap.ker (integerRowLinear a)) ∧
      DegreeLE (fun _ => 1) (h + 1) cut ∧ l.totalDegree ≤ h ∧ E.totalDegree ≤ h + 1 ∧
      Module.finrank ℝ ↥(W ⊓ LinearMap.ker (integerRowLinear a)) < Module.finrank ℝ W ∧
      0 < q ∧ q ≤ R * He ^ Fintype.card J ∧
      (∀ i, 0 < S.length i ∧ ρ * N i ≤ 4 * q * S.length i) ∧
      ((𝔼 x, f x) ≤ 𝔼 j : (∀ i, Fin (S.length i)), f (S.point j)) ∧
      (∀ i, (integerPart i).totalDegree ≤ h + 1) ∧
      ∀ (j : ∀ i, Fin (S.length i)) (i : J),
        |(MvPolynomial.eval (fun v => ((S.point j v).val : ℝ)) E -
            MvPolynomial.eval (fun v => (S.start v : ℝ)) E) * (e i : ℝ)| ≤ δ ∧
        eval (fun v => ((S.point j v).val : ℝ)) p i =
          eval (fun v => ((S.point j v).val : ℝ)) cut i +
            MvPolynomial.eval (fun v => ((S.point j v).val : ℝ)) l * (e i : ℝ) +
            (MvPolynomial.eval (fun v => ((j v).val : ℤ)) (integerPart i) : ℝ) + c i +
            (MvPolynomial.eval (fun v => ((S.point j v).val : ℝ)) E -
              MvPolynomial.eval (fun v => (S.start v : ℝ)) E) * (e i : ℝ) := by
  classical
  intro W He K ρ hlarge
  simp only [HasLayerSamplingRank, not_forall, not_not] at hfail
  obtain ⟨a, ha, hrow, happrox⟩ := hfail
  obtain ⟨e, heW, hae, heH⟩ := exists_bounded_joint_rational_direction B A a hH hR hB hA ha
    (by simpa only [integerRowLinear_apply] using hrow)
  obtain ⟨D, hD, hDR, Q, E, l, hQ, hE, hl, hcoeff, hsplit⟩ :=
    samplingRankCut_homogeneous_split a (fun i => (e i : ℝ)) p hp
      (fun i => by exact_mod_cast hN i) (Nat.cast_nonneg R) happrox
  have hDRnat : D ≤ R := by exact_mod_cast hDR
  have hlargeD (i : I) : 4 * ((D * He ^ Fintype.card J : ℕ) : ℝ) ≤ ρ * N i :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.mul_le_mul_right _ hDRnat))
      (by norm_num)).trans (hlarge i)
  obtain ⟨q, S, integerPart, c, hq, hqbound, hlength, hscore, hdegree, hparts⟩ :=
    exists_integral_slow_slice N Q E e hD (Nat.cast_nonneg R) hδ hQ.totalDegree_le
      hE.totalDegree_le heH hcoeff f hlargeD
  let cut := map (samplingRankProjection a (fun i => (e i : ℝ))) p
  refine ⟨a, e, q, S, cut, l, E, integerPart, c, rfl, ha, heH, heW, hae, ?_, hp.map _, hl,
    hE.totalDegree_le, samplingRankCut_finrank_lt a _ W heW hae, hq,
    hqbound.trans (Nat.mul_le_mul_right _ hDRnat), hlength, hscore, hdegree, ?_⟩
  · intro α
    rw [coefficients_map]
    exact samplingRankProjection_mem a _ W heW hae (hmem α)
  · intro j i
    obtain ⟨herror, hparts⟩ := hparts j i
    refine ⟨herror, ?_⟩
    have hv := congrArg (fun t : VectorPolynomial I ℝ (J → ℝ) =>
      eval (fun v => ((S.point j v).val : ℝ)) t i) hsplit
    simp only [map_add, eval_tmul, MvPolynomial.aeval_eq_eval, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at hv
    have hr := integerPolynomialQuotient_eval D Q (fun v => ((S.point j v).val : ℤ))
    simp only [Int.cast_natCast] at hr
    rw [hr] at hv
    change eval (fun v => ((S.point j v).val : ℝ)) p i = _ at hv
    dsimp only [cut]
    linarith

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

open scoped BigOperators TensorProduct Matrix
open VectorPolynomial

structure RankPreparationLayer (I J : Type) where
  Coord : Type
  Column : Type
  Row : Type
  coordFinite : Fintype Coord
  columnFinite : Fintype Column
  rowFinite : Fintype Row
  label : Coord → J
  basis : Matrix Coord Column ℚ
  rows : Matrix Row Coord ℚ
  poly : VectorPolynomial I ℝ (Coord → ℝ)

attribute [instance] RankPreparationLayer.coordFinite RankPreparationLayer.columnFinite
  RankPreparationLayer.rowFinite

namespace RankPreparationLayer

variable {I J : Type}

noncomputable def space (L : RankPreparationLayer I J) : Submodule ℝ (L.Coord → ℝ) :=
  jointRationalSpace L.basis L.rows

noncomputable def rank (L : RankPreparationLayer I J) : ℕ := Module.finrank ℝ L.space

def Valid (L : RankPreparationLayer I J) (degree H R : ℕ) : Prop :=
  DegreeLE (fun _ => 1) degree L.poly ∧
  (∀ α, coefficients L.poly α ∈ L.space) ∧
  (∀ i j, RationalHeightLE (L.basis i j) H) ∧
  (∀ i j, RationalHeightLE (L.rows i j) R)

theorem Valid.mono_height {L : RankPreparationLayer I J} {d H H' R : ℕ}
    (h : L.Valid d H R) (hHH' : H ≤ H') : L.Valid d H' R :=
  ⟨h.1, h.2.1, fun i j => (h.2.2.1 i j).mono hHH', h.2.2.2⟩

noncomputable def value [DecidableEq J] (L : RankPreparationLayer I J) (x : I → ℝ) : J → ℝ :=
  coordinateCopySum L.label (eval x L.poly)

noncomputable def reindex (L : RankPreparationLayer I J) (f : I → MvPolynomial I ℝ) :
    RankPreparationLayer I J := { L with poly := substitute f L.poly }

@[simp] theorem reindex_space (L : RankPreparationLayer I J) (f : I → MvPolynomial I ℝ) :
    (L.reindex f).space = L.space := rfl

@[simp] theorem reindex_rank (L : RankPreparationLayer I J) (f : I → MvPolynomial I ℝ) :
    (L.reindex f).rank = L.rank := rfl

theorem Valid.reindex {L : RankPreparationLayer I J} {d H R : ℕ}
    (hL : L.Valid d H R) (f : I → MvPolynomial I ℝ) (hf : ∀ i, (f i).totalDegree ≤ 1) :
    (L.reindex f).Valid d H R :=
  ⟨degreeLE_substitute_affine f hf L.poly hL.1,
    coefficients_substitute_mem L.space f L.poly hL.2.1, hL.2.2⟩

theorem reindex_value [DecidableEq J] (L : RankPreparationLayer I J)
    (f : I → MvPolynomial I ℝ) (x : I → ℝ) :
    (L.reindex f).value x = L.value (fun i => MvPolynomial.aeval (R := ℝ) x (f i)) := by
  exact congrArg (coordinateCopySum L.label) (eval_substitute f x L.poly)

noncomputable def cut (L : RankPreparationLayer I J) (a : L.Coord → ℤ) (e : L.Coord → ℝ) :
    RankPreparationLayer I J where
  Coord := L.Coord
  Column := L.Column
  Row := Option L.Row
  coordFinite := L.coordFinite
  columnFinite := L.columnFinite
  rowFinite := inferInstance
  label := L.label
  basis := L.basis
  rows := appendRankCutRow L.rows a
  poly := map (samplingRankProjection a e) L.poly

theorem cut_space (L : RankPreparationLayer I J) (a : L.Coord → ℤ) (e : L.Coord → ℝ) :
    (L.cut a e).space = L.space ⊓ LinearMap.ker (integerRowLinear a) :=
  jointRationalSpace_appendRankCutRow L.basis L.rows a

theorem Valid.cut {L : RankPreparationLayer I J} {d H R : ℕ}
    (hL : L.Valid d H R) (hR : 1 ≤ R) (a : L.Coord → ℤ) (e : L.Coord → ℝ)
    (ha : ∀ i, |(a i : ℝ)| ≤ R) (he : e ∈ L.space) (hae : integerRowLinear a e = 1) :
    (L.cut a e).Valid d H R := by
  refine ⟨hL.1.map _, ?_, hL.2.2.1, ?_⟩
  · intro α
    rw [cut_space]
    change coefficients (map (samplingRankProjection a e) L.poly) α ∈ _
    rw [coefficients_map]
    exact samplingRankProjection_mem a e L.space he hae (hL.2.1 α)
  · exact appendRankCutRow_height L.rows a hR hL.2.2.2 ha

theorem cut_rank_lt (L : RankPreparationLayer I J) (a : L.Coord → ℤ) (e : L.Coord → ℝ)
    (he : e ∈ L.space) (hae : integerRowLinear a e = 1) :
    (L.cut a e).rank < L.rank := by
  unfold rank
  rw [cut_space]
  exact samplingRankCut_finrank_lt a e L.space he hae

noncomputable def appendLine (L : RankPreparationLayer I J) {C : Type} [Fintype C]
    (label : C → J) (e : C → ℚ) (l : MvPolynomial I ℝ) : RankPreparationLayer I J where
  Coord := L.Coord ⊕ C
  Column := Option L.Column
  Row := L.Row
  coordFinite := inferInstance
  columnFinite := inferInstance
  rowFinite := L.rowFinite
  label := Sum.elim L.label label
  basis := copiedLayerMatrix L.basis e
  rows := copiedLayerRows L.rows
  poly := copiedLayerPolynomial L.poly (l ⊗ₜ[ℝ] (fun i => (e i : ℝ)))

theorem appendLine_space (L : RankPreparationLayer I J) {C : Type} [Fintype C]
    (label : C → J) (e : C → ℚ) (l : MvPolynomial I ℝ) :
    (L.appendLine label e l).space =
      copiedLayerSpace L.space (Submodule.span ℝ {fun i => (e i : ℝ)}) :=
  jointRationalSpace_copiedLayer L.basis L.rows e

theorem appendLine_rank (L : RankPreparationLayer I J) {C : Type} [Fintype C]
    (label : C → J) (e : C → ℚ) (l : MvPolynomial I ℝ) (he : (fun i => (e i : ℝ)) ≠ 0) :
    (L.appendLine label e l).rank = L.rank + 1 := by
  unfold rank
  rw [appendLine_space]
  exact copiedLayerSpace_line_finrank L.space _ he

theorem Valid.appendLine {L : RankPreparationLayer I J} {C : Type} [Fintype C]
    {d H R He : ℕ} (hL : L.Valid d H R) (hH : 1 ≤ H) (hR : 1 ≤ R)
    (label : C → J) (e : C → ℚ) (l : MvPolynomial I ℝ)
    (he : ∀ i, RationalHeightLE (e i) He) (hl : l.totalDegree ≤ d) :
    (L.appendLine label e l).Valid d (max H He) R := by
  refine ⟨copiedLayerPolynomial_degree hL.1 (degreeLE_tmul_totalDegree l _ hl), ?_,
    copiedLayerMatrix_height L.basis e hH hL.2.2.1 he,
    copiedLayerRows_height L.rows hR hL.2.2.2⟩
  intro α
  rw [appendLine_space]
  apply copiedLayerPolynomial_mem L.space _ L.poly _ hL.2.1
  intro β
  rw [coefficients_tmul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

theorem appendLine_value [DecidableEq J] (L : RankPreparationLayer I J)
    {C : Type} [Fintype C] (label : C → J) (e : C → ℚ) (l : MvPolynomial I ℝ) (x : I → ℝ) :
    (L.appendLine label e l).value x =
      L.value x + coordinateCopySum label (MvPolynomial.aeval (R := ℝ) x l • fun i => (e i : ℝ)) := by
  unfold value
  change coordinateCopySum (Sum.elim L.label label)
    (eval x (copiedLayerPolynomial L.poly (l ⊗ₜ[ℝ] (fun i => (e i : ℝ))))) = _
  rw [eval_copiedLayerPolynomial, eval_tmul, coordinateCopySum_sum]

noncomputable def empty : RankPreparationLayer I J where
  Coord := PEmpty
  Column := PEmpty
  Row := PEmpty
  coordFinite := inferInstance
  columnFinite := inferInstance
  rowFinite := inferInstance
  label := PEmpty.elim
  basis := 0
  rows := 0
  poly := 0

theorem empty_valid (d H R : ℕ) : (empty : RankPreparationLayer I J).Valid d H R := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α _
    change coefficients (0 : VectorPolynomial I ℝ (PEmpty → ℝ)) α = 0
    simp only [map_zero, Finsupp.zero_apply]
  · intro α
    change coefficients (0 : VectorPolynomial I ℝ (PEmpty → ℝ)) α ∈ _
    simp only [map_zero, Finsupp.zero_apply]
    exact Submodule.zero_mem _
  · intro i
    exact i.elim
  · intro i
    exact i.elim

@[simp] theorem empty_rank : (empty : RankPreparationLayer I J).rank = 0 := by
  apply Module.finrank_zero_iff.mpr
  change Subsingleton (jointRationalSpace (0 : Matrix PEmpty PEmpty ℚ) 0)
  infer_instance

@[simp] theorem empty_value [DecidableEq J] (x : I → ℝ) :
    (empty : RankPreparationLayer I J).value x = 0 := by
  have hzero (y : PEmpty → ℝ) : coordinateCopySum (PEmpty.elim : PEmpty → J) y = 0 := by
    ext j
    simp only [coordinateCopySum_apply, Fintype.sum_empty, Pi.zero_apply]
  exact hzero _

noncomputable def initial [Fintype J] [DecidableEq J]
    (p : VectorPolynomial I ℝ (J → ℝ)) : RankPreparationLayer I J where
  Coord := J
  Column := J
  Row := PEmpty
  coordFinite := inferInstance
  columnFinite := inferInstance
  rowFinite := inferInstance
  label := id
  basis := 1
  rows := 0
  poly := p

theorem initial_space [Fintype J] [DecidableEq J]
    (p : VectorPolynomial I ℝ (J → ℝ)) : (initial p).space = ⊤ := by
  change jointRationalSpace (1 : Matrix J J ℚ) (0 : Matrix PEmpty J ℚ) = ⊤
  ext x
  constructor
  · intro _
    trivial
  · intro _
    refine ⟨⟨x, ?_⟩, ?_⟩
    · change Matrix.of (fun i j => ((1 : Matrix J J ℚ) i j : ℝ)) *ᵥ x = x
      have hcast : Matrix.of (fun i j => ((1 : Matrix J J ℚ) i j : ℝ)) = 1 := by
        ext i j
        simp only [Matrix.of_apply, Matrix.one_apply]
        split_ifs <;> simp
      rw [hcast, Matrix.one_mulVec]
    · ext i
      exact i.elim

theorem initial_valid [Fintype J] [DecidableEq J]
    (p : VectorPolynomial I ℝ (J → ℝ)) {d H R : ℕ} (hH : 1 ≤ H)
    (hp : DegreeLE (fun _ => 1) d p) : (initial p).Valid d H R := by
  refine ⟨hp, ?_, ?_, ?_⟩
  · intro α
    rw [initial_space]
    trivial
  · change ∀ i j : J, RationalHeightLE ((1 : Matrix J J ℚ) i j) H
    intro i j
    change RationalHeightLE (if i = j then (1 : ℚ) else 0) H
    split_ifs
    · exact rationalHeightLE_one hH
    · exact rationalHeightLE_zero hH
  · intro i
    exact i.elim

@[simp] theorem initial_rank [Fintype J] [DecidableEq J]
    (p : VectorPolynomial I ℝ (J → ℝ)) : (initial p).rank = Fintype.card J := by
  unfold rank
  rw [initial_space]
  change Module.finrank ℝ (⊤ : Submodule ℝ (J → ℝ)) = Fintype.card J
  simp

@[simp] theorem initial_value [Fintype J] [DecidableEq J]
    (p : VectorPolynomial I ℝ (J → ℝ)) (x : I → ℝ) : (initial p).value x = eval x p := by
  ext j
  change (coordinateCopySum (R := ℝ) (id : J → J) (eval x p)) j = _
  simp [coordinateCopySum_apply]

end RankPreparationLayer
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

theorem rankCutDirectionHeight_le_exp (ambient columns rows H R : ℕ) {p : ℝ}
    (hp : 0 ≤ p) (ha : (ambient : ℝ) ≤ p) (hc : (columns : ℝ) ≤ p)
    (hr : (rows : ℝ) + 1 ≤ p) (hH : (H : ℝ) ≤ Real.exp p) (hR : (R : ℝ) ≤ Real.exp p) :
    (rankCutDirectionHeight ambient columns rows H R : ℝ) ≤ Real.exp ((p + 2) ^ 38) := by
  let Hsys := (ambient + 1) * (R * H) ^ ambient
  have hfront : (ambient : ℝ) + 1 ≤ Real.exp p :=
    (by linarith : (ambient : ℝ) + 1 ≤ p + 1).trans (Real.add_one_le_exp p)
  have hprod : (R : ℝ) * H ≤ Real.exp (2 * p) := by
    simpa only [two_mul, Real.exp_add] using mul_le_mul hR hH (Nat.cast_nonneg _) (Real.exp_nonneg _)
  have hsys : (Hsys : ℝ) ≤ Real.exp ((p + 2) ^ 3) := by
    have hpow := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg R) (Nat.cast_nonneg H)) hprod ambient
    rw [← Real.exp_nat_mul] at hpow
    have htotal : (Hsys : ℝ) ≤ Real.exp (p + ambient * (2 * p)) := by
      dsimp only [Hsys]
      push_cast
      rw [Real.exp_add]
      exact mul_le_mul hfront hpow (by positivity) (Real.exp_nonneg _)
    apply htotal.trans (Real.exp_le_exp.mpr ?_)
    have hm := mul_le_mul_of_nonneg_right ha (show 0 ≤ 2 * p by positivity)
    nlinarith [show 0 ≤ p ^ 3 by positivity]
  have hp3 : p ≤ (p + 2) ^ 3 := le_power_budget hp (by decide)
  have hker : (rationalKernelHeight (rows + 1) Hsys : ℝ) ≤ Real.exp ((p + 2) ^ 35) := by
    have h := rationalKernelHeight_le_budget (rows + 1) Hsys (by positivity : 0 ≤ (p + 2) ^ 3)
      (by simpa only [Nat.cast_add, Nat.cast_one] using hr.trans hp3) hsys
    exact h.trans (Real.exp_le_exp.mpr (shifted_power_budget_le hp 3 7))
  have hp35 : p ≤ (p + 2) ^ 35 := le_power_budget hp (by decide)
  have hbase : (H : ℝ) * rationalKernelHeight (rows + 1) Hsys ≤ Real.exp ((p + 2) ^ 36) := by
    calc
      _ ≤ Real.exp p * Real.exp ((p + 2) ^ 35) :=
        mul_le_mul hH hker (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (p + (p + 2) ^ 35) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by
        calc
          p + (p + 2) ^ 35 ≤ 2 * (p + 2) ^ 35 := by linarith
          _ ≤ (p + 2) * (p + 2) ^ 35 := by gcongr; linarith
          _ = _ := by ring)
  have hpow : (((H * rationalKernelHeight (rows + 1) Hsys) ^ columns : ℕ) : ℝ) ≤
      Real.exp ((p + 2) ^ 37) := by
    push_cast
    apply (pow_le_pow_left₀ (by positivity) hbase columns).trans
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    calc
      (columns : ℝ) * (p + 2) ^ 36 ≤ (p + 2) * (p + 2) ^ 36 := by gcongr; linarith
      _ = _ := by ring
  have hcol : (columns : ℝ) + 1 ≤ Real.exp p :=
    (by linarith : (columns : ℝ) + 1 ≤ p + 1).trans (Real.add_one_le_exp p)
  have hp37 : p ≤ (p + 2) ^ 37 := le_power_budget hp (by decide)
  unfold rankCutDirectionHeight
  change (((columns + 1) * (H * rationalKernelHeight (rows + 1) Hsys) ^ columns : ℕ) : ℝ) ≤ _
  push_cast
  simp only [Nat.cast_pow, Nat.cast_mul] at hpow
  calc
    _ ≤ Real.exp p * Real.exp ((p + 2) ^ 37) := mul_le_mul hcol hpow (by positivity) (Real.exp_nonneg _)
    _ = Real.exp (p + (p + 2) ^ 37) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by
      calc
        p + (p + 2) ^ 37 ≤ 2 * (p + 2) ^ 37 := by linarith
        _ ≤ (p + 2) * (p + 2) ^ 37 := by gcongr; linarith
        _ = _ := by ring)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

open scoped BigOperators
open VectorPolynomial

abbrev RankPreparationFamily (I J : Type) (s : ℕ) := Fin s → RankPreparationLayer I J

namespace RankPreparationFamily

variable {I J : Type} {s : ℕ}

noncomputable def value [DecidableEq J] (L : RankPreparationFamily I J s) (x : I → ℝ) : J → ℝ :=
  ∑ i, (L i).value x

noncomputable def potential (L : RankPreparationFamily I J s) : ℕ :=
  layerRankPotential (fun i => (L i).rank)

noncomputable def reindex (L : RankPreparationFamily I J s) (f : I → MvPolynomial I ℝ) :
    RankPreparationFamily I J s := fun i => (L i).reindex f

@[simp] theorem reindex_potential (L : RankPreparationFamily I J s) (f : I → MvPolynomial I ℝ) :
    (L.reindex f).potential = L.potential := rfl

theorem reindex_value [DecidableEq J] (L : RankPreparationFamily I J s)
    (f : I → MvPolynomial I ℝ) (x : I → ℝ) :
    (L.reindex f).value x = L.value (fun i => MvPolynomial.aeval (R := ℝ) x (f i)) := by
  apply Finset.sum_congr rfl
  intro i _
  exact (L i).reindex_value f x

noncomputable def descend (L : RankPreparationFamily I J s) (upper lower : Fin s)
    (a : (L upper).Coord → ℤ) (e : (L upper).Coord → ℚ) (l : MvPolynomial I ℝ) :
    RankPreparationFamily I J s := fun i =>
  if i = upper then (L upper).cut a (fun i => (e i : ℝ))
  else if i = lower then (L lower).appendLine (L upper).label e l
  else L i

theorem descend_potential (L : RankPreparationFamily I J s) (upper lower : Fin s)
    (hlevel : upper.val = lower.val + 1)
    (a : (L upper).Coord → ℤ) (e : (L upper).Coord → ℚ) (l : MvPolynomial I ℝ)
    (he : (fun i => (e i : ℝ)) ∈ (L upper).space)
    (hae : integerRowLinear a (fun i => (e i : ℝ)) = 1) :
    (L.descend upper lower a e l).potential + 1 ≤ L.potential := by
  have hne : upper ≠ lower := by intro h; rw [h] at hlevel; omega
  have he0 : (fun i => (e i : ℝ)) ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hae
    norm_num at hae
  apply layerRankPotential_transfer upper lower hlevel
  intro i
  by_cases hiu : i = upper
  · subst i
    have hd := (L upper).cut_rank_lt a (fun i => (e i : ℝ)) he hae
    simpa [descend, Pi.single_apply, hne] using hd
  · by_cases hil : i = lower
    · subst i
      simp [descend, Ne.symm hne,
        RankPreparationLayer.appendLine_rank _ _ _ _ he0]
    · simp [descend, hiu, hil]

theorem descend_valid (L : RankPreparationFamily I J s) (upper lower : Fin s)
    (hne : upper ≠ lower) (H : Fin s → ℕ) {R He : ℕ}
    (hH : ∀ i, 1 ≤ H i) (hR : 1 ≤ R)
    (hL : ∀ i, (L i).Valid (i.val + 1) (H i) R)
    (a : (L upper).Coord → ℤ) (e : (L upper).Coord → ℚ) (l : MvPolynomial I ℝ)
    (ha : ∀ i, |(a i : ℝ)| ≤ R) (heH : ∀ i, RationalHeightLE (e i) He)
    (he : (fun i => (e i : ℝ)) ∈ (L upper).space)
    (hae : integerRowLinear a (fun i => (e i : ℝ)) = 1)
    (hl : l.totalDegree ≤ lower.val + 1) :
    ∀ i, (L.descend upper lower a e l i).Valid (i.val + 1)
      (if i = lower then max (H i) He else H i) R := by
  intro i
  by_cases hiu : i = upper
  · subst i
    simpa [descend, hne] using
      (hL upper).cut hR a (fun i => (e i : ℝ)) ha he hae
  · by_cases hil : i = lower
    · subst i
      simpa [descend, Ne.symm hne] using
        (hL lower).appendLine (hH lower) hR (L upper).label e l heH hl
    · simpa [descend, hiu, hil] using hL i

theorem sum_replace_two {A V : Type*} [Fintype A] [DecidableEq A] [AddCommGroup V]
    (f : A → V) (u v : A) (hne : u ≠ v) (a b : V) :
    (∑ i, if i = u then a else if i = v then b else f i) =
      (∑ i, f i) + (a - f u) + (b - f v) := by
  calc
    _ = ∑ i, (f i + (if i = u then a - f u else 0) + (if i = v then b - f v else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hiu : i = u
      · subst i
        simp [hne]
      · by_cases hiv : i = v
        · subst i
          simp [Ne.symm hne]
        · simp [hiu, hiv]
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem descend_value [DecidableEq J] (L : RankPreparationFamily I J s) (upper lower : Fin s)
    (hne : upper ≠ lower) (a : (L upper).Coord → ℤ) (e : (L upper).Coord → ℚ)
    (l : MvPolynomial I ℝ) (x : I → ℝ) :
    (L.descend upper lower a e l).value x = L.value x +
      ((L upper).cut a (fun i => (e i : ℝ))).value x - (L upper).value x +
      coordinateCopySum (L upper).label
        (MvPolynomial.aeval (R := ℝ) x l • fun i => (e i : ℝ)) := by
  have ht := sum_replace_two (fun i => (L i).value x) upper lower hne
    (((L upper).cut a (fun i => (e i : ℝ))).value x)
    (((L lower).appendLine (L upper).label e l).value x)
  have hsum : (L.descend upper lower a e l).value x =
      ∑ i, if i = upper then ((L upper).cut a (fun i => (e i : ℝ))).value x
        else if i = lower then ((L lower).appendLine (L upper).label e l).value x
        else (L i).value x := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [descend]
    split_ifs <;> rfl
  rw [hsum, ht, RankPreparationLayer.appendLine_value]
  unfold value
  abel

noncomputable def absorb (L : RankPreparationFamily I J s) (lowest : Fin s)
    (a : (L lowest).Coord → ℤ) (e : (L lowest).Coord → ℚ) : RankPreparationFamily I J s :=
  fun i => if i = lowest then (L lowest).cut a (fun i => (e i : ℝ)) else L i

theorem absorb_potential (L : RankPreparationFamily I J s) (lowest : Fin s)
    (hlowest : lowest.val = 0) (a : (L lowest).Coord → ℤ) (e : (L lowest).Coord → ℚ)
    (he : (fun i => (e i : ℝ)) ∈ (L lowest).space)
    (hae : integerRowLinear a (fun i => (e i : ℝ)) = 1) :
    (L.absorb lowest a e).potential + 1 ≤ L.potential := by
  apply layerRankPotential_absorb_constant lowest hlowest
  intro i
  by_cases hi : i = lowest
  · subst i
    have hd := (L lowest).cut_rank_lt a (fun i => (e i : ℝ)) he hae
    simpa [absorb, Pi.single_apply] using hd
  · simp [absorb, hi]

theorem absorb_valid (L : RankPreparationFamily I J s) (lowest : Fin s)
    (H : Fin s → ℕ) {R : ℕ} (hR : 1 ≤ R)
    (hL : ∀ i, (L i).Valid (i.val + 1) (H i) R)
    (a : (L lowest).Coord → ℤ) (e : (L lowest).Coord → ℚ)
    (ha : ∀ i, |(a i : ℝ)| ≤ R)
    (he : (fun i => (e i : ℝ)) ∈ (L lowest).space)
    (hae : integerRowLinear a (fun i => (e i : ℝ)) = 1) :
    ∀ i, (L.absorb lowest a e i).Valid (i.val + 1) (H i) R := by
  intro i
  by_cases hi : i = lowest
  · subst i
    simpa [absorb] using (hL lowest).cut hR a (fun i => (e i : ℝ)) ha he hae
  · simpa [absorb, hi] using hL i

theorem sum_replace_one {A V : Type*} [Fintype A] [DecidableEq A] [AddCommGroup V]
    (f : A → V) (u : A) (a : V) :
    (∑ i, if i = u then a else f i) = (∑ i, f i) + (a - f u) := by
  calc
    _ = ∑ i, (f i + if i = u then a - f u else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i = u
      · subst i; simp
      · simp [hi]
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem absorb_value [DecidableEq J] (L : RankPreparationFamily I J s) (lowest : Fin s)
    (a : (L lowest).Coord → ℤ) (e : (L lowest).Coord → ℚ) (x : I → ℝ) :
    (L.absorb lowest a e).value x = L.value x +
      ((L lowest).cut a (fun i => (e i : ℝ))).value x - (L lowest).value x := by
  have ht := sum_replace_one (fun i => (L i).value x) lowest
    (((L lowest).cut a (fun i => (e i : ℝ))).value x)
  have hsum : (L.absorb lowest a e).value x =
      ∑ i, if i = lowest then ((L lowest).cut a (fun i => (e i : ℝ))).value x else (L i).value x := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [absorb]
    split_ifs <;> rfl
  rw [hsum, ht]
  unfold value
  abel

end RankPreparationFamily
end Erdos3

end

section

namespace Erdos3.RankPreparationFamily

open VectorPolynomial
open scoped BigOperators

theorem exists_descend_slice_step {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J]
    {s : ℕ} (L : RankPreparationFamily I J s) (upper lower : Fin s)
    (hlevel : upper.val = lower.val + 1) (N : I → ℕ) (H : Fin s → ℕ)
    {R : ℕ} {δ : ℝ} (hH : ∀ i, 1 ≤ H i) (hR : 1 ≤ R) (hδ : 0 < δ)
    (hN : ∀ i, 0 < N i) (hL : ∀ i, (L i).Valid (i.val + 1) (H i) R)
    (hfail : ¬ HasLayerSamplingRank (upper.val + 1) (fun i => (N i : ℝ)) R
      (L upper).space (L upper).poly) (f : (∀ i, Fin (N i)) → ℝ) :
    let He := rankCutDirectionHeight (Fintype.card (L upper).Coord)
      (Fintype.card (L upper).Column) (Fintype.card (L upper).Row) (H upper) R
    let K := (((upper.val + 1 : ℕ) : ℝ) + 1) * ((Fintype.card I : ℝ) + 1) ^ (upper.val + 1) *
      R * Fintype.card I * ((upper.val + 1 : ℕ) : ℝ) * He
    let ρ := min 1 (δ / (K + 1))
    (∀ i, 4 * ((R * He ^ Fintype.card (L upper).Coord : ℕ) : ℝ) ≤ ρ * N i) →
    ∃ (a : (L upper).Coord → ℤ) (e : (L upper).Coord → ℚ)
      (q : ℕ) (S : ResidueBoxSlice N q) (l : MvPolynomial I ℝ)
      (ip : J → MvPolynomial I ℤ) (c : J → ℝ) (err : (∀ i, Fin (S.length i)) → J → ℝ),
      let L' := (L.descend upper lower a e l).reindex S.polynomial
      (∀ i, |(a i : ℝ)| ≤ R) ∧ (∀ i, RationalHeightLE (e i) He) ∧
      L'.potential + 1 ≤ L.potential ∧
      (∀ i, (L' i).Valid (i.val + 1) (if i = lower then max (H i) He else H i) R) ∧
      0 < q ∧ q ≤ R * He ^ Fintype.card (L upper).Coord ∧
      (∀ i, 0 < S.length i ∧ ρ * N i ≤ 4 * q * S.length i) ∧
      ((𝔼 x, f x) ≤ 𝔼 x : (∀ i, Fin (S.length i)), f (S.point x)) ∧
      (∀ j, (ip j).totalDegree ≤ upper.val + 1) ∧
      (∀ x j, |err x j| ≤ Fintype.card (L upper).Coord * δ) ∧
      ∀ x j, L.value (fun i => ((S.point x i).val : ℝ)) j =
        L'.value (fun i => ((x i).val : ℝ)) j +
        (MvPolynomial.eval (fun i => ((x i).val : ℤ)) (ip j) : ℝ) + c j + err x j := by
  classical
  intro He K ρ hlarge
  have hne : upper ≠ lower := by intro h; rw [h] at hlevel; omega
  obtain ⟨a, e, q, S, cut, l, E, ip, c, hcut, ha, heH, heW, hae, hmem, hdeg, hl, hE,
    hrank, hq, hqbound, hlength, hscore, hip, hparts⟩ :=
    exists_rankPreparationStep (L upper).basis (L upper).rows (L upper).poly N
      (hH upper) hR hδ hN (hL upper).2.2.1 (hL upper).2.2.2
      (hL upper).1 (hL upper).2.1 hfail f hlarge
  let V := L.descend upper lower a e l
  let L' := V.reindex S.polynomial
  let ip' : J → MvPolynomial I ℤ := coordinateCopySum (L upper).label ip
  let c' : J → ℝ := coordinateCopySum (L upper).label c
  let er (x : ∀ i, Fin (S.length i)) (j : (L upper).Coord) : ℝ :=
    (MvPolynomial.eval (fun i => ((S.point x i).val : ℝ)) E -
      MvPolynomial.eval (fun i => (S.start i : ℝ)) E) * (e j : ℝ)
  let er' (x : ∀ i, Fin (S.length i)) : J → ℝ := coordinateCopySum (L upper).label (er x)
  refine ⟨a, e, q, S, l, ip', c', er', ha, heH, ?_, ?_, hq, hqbound, hlength, hscore, ?_, ?_, ?_⟩
  · exact L.descend_potential upper lower hlevel a e l heW hae
  · intro i
    exact (L.descend_valid upper lower hne H hH hR hL a e l ha heH heW hae
      (by omega) i).reindex S.polynomial S.polynomial_degree
  · exact coordinateCopySum_polynomial_degree (L upper).label ip hip
  · intro x j
    exact coordinateCopySum_abs_le (L upper).label hδ.le (fun i => (hparts x i).1) j
  · intro x j
    let y : I → ℝ := fun i => ((S.point x i).val : ℝ)
    have hv : eval y (L upper).poly = eval y cut +
        MvPolynomial.eval y l • (fun i => (e i : ℝ)) +
        (fun i => (MvPolynomial.eval (fun v => ((x v).val : ℤ)) (ip i) : ℝ)) + c + er x := by
      ext i
      exact (hparts x i).2
    have hcopy := congrArg (coordinateCopySum (L upper).label) hv
    simp only [map_add] at hcopy
    have hint : (MvPolynomial.eval (fun i => ((x i).val : ℤ)) (ip' j) : ℝ) =
        coordinateCopySum (L upper).label
          (fun i => (MvPolynomial.eval (fun v => ((x v).val : ℤ)) (ip i) : ℝ)) j :=
      coordinateCopySum_map (L upper).label
        ((Int.castRingHom ℝ).comp (MvPolynomial.eval (fun v => ((x v).val : ℤ)))) ip j
    have hnew : L'.value (fun i => ((x i).val : ℝ)) = V.value y := by
      exact (reindex_value V S.polynomial _).trans (by simp only [ResidueBoxSlice.polynomial_eval]; rfl)
    have hdesc := L.descend_value upper lower hne a e l y
    rw [hcut] at hcopy
    have hcopyj := congrFun hcopy j
    have hdescj := congrFun hdesc j
    change L.value y j = L'.value (fun i => ((x i).val : ℝ)) j + _ + _ + _
    rw [hnew, hint]
    change (L upper).value y j =
      ((L upper).cut a (fun i => (e i : ℝ))).value y j +
      coordinateCopySum (L upper).label (MvPolynomial.eval y l • fun i => (e i : ℝ)) j +
      coordinateCopySum (L upper).label
        (fun i => (MvPolynomial.eval (fun v => ((x v).val : ℤ)) (ip i) : ℝ)) j + c' j + er' x j at hcopyj
    simp only [Pi.add_apply, Pi.sub_apply, MvPolynomial.aeval_eq_eval] at hdescj
    dsimp only [V] at *
    linarith

theorem exists_absorb_slice_step {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J]
    {s : ℕ} (L : RankPreparationFamily I J s) (lowest : Fin s)
    (hlowest : lowest.val = 0) (N : I → ℕ) (H : Fin s → ℕ)
    {R : ℕ} {δ : ℝ} (hH : ∀ i, 1 ≤ H i) (hR : 1 ≤ R) (hδ : 0 < δ)
    (hN : ∀ i, 0 < N i) (hL : ∀ i, (L i).Valid (i.val + 1) (H i) R)
    (hfail : ¬ HasLayerSamplingRank (lowest.val + 1) (fun i => (N i : ℝ)) R
      (L lowest).space (L lowest).poly) (f : (∀ i, Fin (N i)) → ℝ) :
    let He := rankCutDirectionHeight (Fintype.card (L lowest).Coord)
      (Fintype.card (L lowest).Column) (Fintype.card (L lowest).Row) (H lowest) R
    let K := (((lowest.val + 1 : ℕ) : ℝ) + 1) * ((Fintype.card I : ℝ) + 1) ^ (lowest.val + 1) *
      R * Fintype.card I * ((lowest.val + 1 : ℕ) : ℝ) * He
    let ρ := min 1 (δ / (K + 1))
    (∀ i, 4 * ((R * He ^ Fintype.card (L lowest).Coord : ℕ) : ℝ) ≤ ρ * N i) →
    ∃ (a : (L lowest).Coord → ℤ) (e : (L lowest).Coord → ℚ)
      (q : ℕ) (S : ResidueBoxSlice N q)
      (ip : J → MvPolynomial I ℤ) (c : J → ℝ) (err : (∀ i, Fin (S.length i)) → J → ℝ),
      let L' := (L.absorb lowest a e).reindex S.polynomial
      (∀ i, |(a i : ℝ)| ≤ R) ∧ (∀ i, RationalHeightLE (e i) He) ∧
      L'.potential + 1 ≤ L.potential ∧
      (∀ i, (L' i).Valid (i.val + 1) (H i) R) ∧
      0 < q ∧ q ≤ R * He ^ Fintype.card (L lowest).Coord ∧
      (∀ i, 0 < S.length i ∧ ρ * N i ≤ 4 * q * S.length i) ∧
      ((𝔼 x, f x) ≤ 𝔼 x : (∀ i, Fin (S.length i)), f (S.point x)) ∧
      (∀ j, (ip j).totalDegree ≤ lowest.val + 1) ∧
      (∀ x j, |err x j| ≤ Fintype.card (L lowest).Coord * δ) ∧
      ∀ x j, L.value (fun i => ((S.point x i).val : ℝ)) j =
        L'.value (fun i => ((x i).val : ℝ)) j +
        (MvPolynomial.eval (fun i => ((x i).val : ℤ)) (ip j) : ℝ) + c j + err x j := by
  classical
  intro He K ρ hlarge
  obtain ⟨a, e, q, S, cut, l, E, ip, c, hcut, ha, heH, heW, hae, hmem, hdeg, hl, hE,
    hrank, hq, hqbound, hlength, hscore, hip, hparts⟩ :=
    exists_rankPreparationStep (L lowest).basis (L lowest).rows (L lowest).poly N
      (hH lowest) hR hδ hN (hL lowest).2.2.1 (hL lowest).2.2.2
      (hL lowest).1 (hL lowest).2.1 hfail f hlarge
  have hconst : l = MvPolynomial.C (l.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by omega)
  let V := L.absorb lowest a e
  let L' := V.reindex S.polynomial
  let ip' : J → MvPolynomial I ℤ := coordinateCopySum (L lowest).label ip
  let c' : J → ℝ := coordinateCopySum (L lowest).label ((l.coeff 0) • (fun i => (e i : ℝ)) + c)
  let er (x : ∀ i, Fin (S.length i)) (j : (L lowest).Coord) : ℝ :=
    (MvPolynomial.eval (fun i => ((S.point x i).val : ℝ)) E -
      MvPolynomial.eval (fun i => (S.start i : ℝ)) E) * (e j : ℝ)
  let er' (x : ∀ i, Fin (S.length i)) : J → ℝ := coordinateCopySum (L lowest).label (er x)
  refine ⟨a, e, q, S, ip', c', er', ha, heH, ?_, ?_, hq, hqbound, hlength, hscore, ?_, ?_, ?_⟩
  · exact L.absorb_potential lowest hlowest a e heW hae
  · intro i
    exact (L.absorb_valid lowest H hR hL a e ha heW hae i).reindex S.polynomial S.polynomial_degree
  · exact coordinateCopySum_polynomial_degree (L lowest).label ip hip
  · intro x j
    exact coordinateCopySum_abs_le (L lowest).label hδ.le (fun i => (hparts x i).1) j
  · intro x j
    let y : I → ℝ := fun i => ((S.point x i).val : ℝ)
    have hv : eval y (L lowest).poly = eval y cut +
        MvPolynomial.eval y l • (fun i => (e i : ℝ)) +
        (fun i => (MvPolynomial.eval (fun v => ((x v).val : ℤ)) (ip i) : ℝ)) + c + er x := by
      ext i
      exact (hparts x i).2
    have hel : MvPolynomial.eval y l = l.coeff 0 := by
      conv_lhs => rw [hconst]
      rw [MvPolynomial.eval_C]
    rw [hel] at hv
    have hcopy := congrArg (coordinateCopySum (L lowest).label) hv
    simp only [map_add] at hcopy
    have hint : (MvPolynomial.eval (fun i => ((x i).val : ℤ)) (ip' j) : ℝ) =
        coordinateCopySum (L lowest).label
          (fun i => (MvPolynomial.eval (fun v => ((x v).val : ℤ)) (ip i) : ℝ)) j :=
      coordinateCopySum_map (L lowest).label
        ((Int.castRingHom ℝ).comp (MvPolynomial.eval (fun v => ((x v).val : ℤ)))) ip j
    have hnew : L'.value (fun i => ((x i).val : ℝ)) = V.value y := by
      exact (reindex_value V S.polynomial _).trans (by simp only [ResidueBoxSlice.polynomial_eval]; rfl)
    have habs := L.absorb_value lowest a e y
    rw [hcut] at hcopy
    have hcopyj := congrFun hcopy j
    have habsj := congrFun habs j
    change L.value y j = L'.value (fun i => ((x i).val : ℝ)) j + _ + _ + _
    rw [hnew, hint]
    change (L lowest).value y j =
      ((L lowest).cut a (fun i => (e i : ℝ))).value y j +
      coordinateCopySum (L lowest).label ((l.coeff 0) • fun i => (e i : ℝ)) j +
      coordinateCopySum (L lowest).label
        (fun i => (MvPolynomial.eval (fun v => ((x v).val : ℤ)) (ip i) : ℝ)) j +
      coordinateCopySum (L lowest).label c j + er' x j at hcopyj
    simp only [Pi.add_apply, Pi.sub_apply] at habsj
    dsimp only [V, c'] at *
    simp only [map_add, Pi.add_apply]
    linarith

end Erdos3.RankPreparationFamily

end

section

namespace Erdos3.RankPreparationFamily

variable {I J : Type} {s : ℕ}

def Sized (L : RankPreparationFamily I J s) (D t : ℕ) : Prop :=
  ∀ i, Fintype.card (L i).Coord ≤ D * (t + 1) ^ (s - 1 - i.val) ∧
    Fintype.card (L i).Column ≤ D + t ∧ Fintype.card (L i).Row ≤ t

theorem Sized.mono {L : RankPreparationFamily I J s} {D t u : ℕ}
    (h : L.Sized D t) (htu : t ≤ u) : L.Sized D u := by
  intro i
  obtain ⟨hc, hb, hr⟩ := h i
  refine ⟨hc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)), by omega, by omega⟩

theorem Sized.reindex {L : RankPreparationFamily I J s} {D t : ℕ}
    (h : L.Sized D t) (f : I → MvPolynomial I ℝ) : (L.reindex f).Sized D t := h

theorem copy_power_step (a d : ℕ) : a ^ (d + 1) + a ^ d ≤ (a + 1) ^ (d + 1) := by
  calc
    a ^ (d + 1) + a ^ d = a ^ d * (a + 1) := by rw [pow_succ]; ring
    _ ≤ (a + 1) ^ d * (a + 1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = _ := (pow_succ _ _).symm

theorem Sized.descend {L : RankPreparationFamily I J s} {D t : ℕ} (h : L.Sized D t)
    (upper lower : Fin s) (hlevel : upper.val = lower.val + 1)
    (a : (L upper).Coord → ℤ) (e : (L upper).Coord → ℚ) (l : MvPolynomial I ℝ) :
    (L.descend upper lower a e l).Sized D (t + 1) := by
  have hne : upper ≠ lower := by intro heq; rw [heq] at hlevel; omega
  have hmono := h.mono (Nat.le_succ t)
  intro i
  by_cases hiu : i = upper
  · subst i
    simp only [RankPreparationFamily.descend, ↓reduceIte]
    change Fintype.card (L upper).Coord ≤ _ ∧ Fintype.card (L upper).Column ≤ _ ∧
      Fintype.card (Option (L upper).Row) ≤ _
    exact ⟨(hmono upper).1, (hmono upper).2.1, by simpa using Nat.add_le_add_right (h upper).2.2 1⟩
  · by_cases hil : i = lower
    · subst i
      simp only [RankPreparationFamily.descend, hiu, ↓reduceIte]
      change Fintype.card ((L lower).Coord ⊕ (L upper).Coord) ≤ _ ∧
        Fintype.card (Option (L lower).Column) ≤ _ ∧ Fintype.card (L lower).Row ≤ _
      have hd : s - 1 - lower.val = (s - 1 - upper.val) + 1 := by omega
      refine ⟨?_, ?_, (hmono lower).2.2⟩
      · rw [Fintype.card_sum]
        calc
          _ ≤ D * (t + 1) ^ (s - 1 - lower.val) + D * (t + 1) ^ (s - 1 - upper.val) :=
            Nat.add_le_add (h lower).1 (h upper).1
          _ = D * ((t + 1) ^ ((s - 1 - upper.val) + 1) + (t + 1) ^ (s - 1 - upper.val)) := by
            rw [hd, Nat.mul_add]
          _ ≤ D * (t + 1 + 1) ^ ((s - 1 - upper.val) + 1) :=
            Nat.mul_le_mul_left D (copy_power_step _ _)
          _ = _ := by rw [hd]
      · rw [Fintype.card_option]
        have hb := (h lower).2.1
        omega
    · simpa only [RankPreparationFamily.descend, hiu, hil, ↓reduceIte] using hmono i

theorem Sized.absorb {L : RankPreparationFamily I J s} {D t : ℕ} (h : L.Sized D t)
    (lowest : Fin s) (a : (L lowest).Coord → ℤ) (e : (L lowest).Coord → ℚ) :
    (L.absorb lowest a e).Sized D (t + 1) := by
  have hmono := h.mono (Nat.le_succ t)
  intro i
  by_cases hi : i = lowest
  · subst i
    simp only [RankPreparationFamily.absorb, ↓reduceIte]
    change Fintype.card (L lowest).Coord ≤ _ ∧ Fintype.card (L lowest).Column ≤ _ ∧
      Fintype.card (Option (L lowest).Row) ≤ _
    exact ⟨(hmono lowest).1, (hmono lowest).2.1, by simpa using Nat.add_le_add_right (h lowest).2.2 1⟩
  · simpa only [RankPreparationFamily.absorb, hi, ↓reduceIte] using hmono i

theorem Sized.uniform {L : RankPreparationFamily I J s} {D t T : ℕ}
    (h : L.Sized D t) (ht : t ≤ T) (i : Fin s) :
    Fintype.card (L i).Coord ≤ D * (T + 1) ^ s ∧
      Fintype.card (L i).Column ≤ D + T ∧ Fintype.card (L i).Row ≤ T := by
  have hm := h.mono ht
  refine ⟨(hm i).1.trans (Nat.mul_le_mul_left D ?_), (hm i).2⟩
  exact Nat.pow_le_pow_right (by omega) (by omega)

end Erdos3.RankPreparationFamily

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.MonomialCharacterMean
noncomputable section
namespace OAI

section

namespace Erdos3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def euclideanCharacter (ξ x : E) : ℂ :=
  CircleFourier.character ((inner ℝ ξ x : ℝ) : CircleFourier.Circle)

@[simp]
theorem euclideanCharacter_zero (ξ : E) : euclideanCharacter ξ 0 = 1 := by
  simp [euclideanCharacter]

@[simp]
theorem euclideanCharacter_add (ξ x y : E) :
    euclideanCharacter ξ (x + y) = euclideanCharacter ξ x * euclideanCharacter ξ y := by
  simp [euclideanCharacter, inner_add_right]

@[simp]
theorem euclideanCharacter_neg (ξ x : E) :
    euclideanCharacter ξ (-x) = star (euclideanCharacter ξ x) := by
  simp [euclideanCharacter]

@[simp]
theorem norm_euclideanCharacter (ξ x : E) : ‖euclideanCharacter ξ x‖ = 1 := by
  simp [euclideanCharacter]

theorem continuous_euclideanCharacter (ξ : E) : Continuous (euclideanCharacter ξ) := by
  unfold euclideanCharacter CircleFourier.character
  fun_prop

theorem euclideanCharacter_eq_exp (ξ x : E) :
    euclideanCharacter ξ x = Complex.exp (2 * Real.pi * Complex.I * (inner ℝ ξ x : ℝ)) := by
  simpa only [euclideanCharacter, CircleFourier.character, fourier_apply,
    one_zsmul, Int.cast_one, Complex.ofReal_one, mul_one, div_one] using
    (fourier_coe_apply (T := (1 : ℝ)) (n := 1) (x := inner ℝ ξ x))

theorem euclideanCharacter_on_lattice (Λ : Submodule ℤ E) (ξ : E)
    (hξ : ξ ∈ euclideanDualLattice Λ) (m : Λ) : euclideanCharacter ξ m = 1 := by
  obtain ⟨n, hn⟩ := (mem_euclideanDualLattice Λ ξ).mp hξ m m.property
  rw [euclideanCharacter, hn]
  have hnzero : (((n : ℝ) : CircleFourier.Circle)) = 0 := by
    exact (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨n, by simp⟩
  rw [hnzero, CircleFourier.character_zero]

theorem euclideanCharacter_sub_lattice (Λ : Submodule ℤ E) (ξ : E)
    (hξ : ξ ∈ euclideanDualLattice Λ) (x : E) (m : Λ) :
    euclideanCharacter ξ (x - m) = euclideanCharacter ξ x := by
  rw [sub_eq_add_neg, euclideanCharacter_add, euclideanCharacter_neg,
    euclideanCharacter_on_lattice Λ ξ hξ m, star_one, mul_one]

end Erdos3

end

section

namespace Erdos3

open MeasureTheory Real
open scoped FourierTransform

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem gaussian_character_integrable {t : ℝ} (ht : 0 < t) (ξ : E) :
    Integrable (fun x : E => euclideanCharacter ξ x *
      (Real.exp (-Real.pi * t * ‖x‖ ^ 2) : ℂ)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (show 0 < ((Real.pi * t : ℝ) : ℂ).re by simpa using mul_pos Real.pi_pos ht)
    (2 * Real.pi * Complex.I) ξ
  convert h using 1
  ext x
  rw [euclideanCharacter_eq_exp, Complex.exp_add]
  push_cast
  rw [mul_comm]
  simp only [neg_mul]

theorem gaussian_fourier_prefactor {t : ℝ} (ht : 0 < t) (d : ℕ) :
    ((Real.pi : ℂ) / ((Real.pi * t : ℝ) : ℂ)) ^ ((d : ℂ) / 2) =
      (((Real.sqrt t) ^ d)⁻¹ : ℝ) := by
  have he : (Real.pi : ℂ) / ((Real.pi * t : ℝ) : ℂ) = ((t⁻¹ : ℝ) : ℂ) := by
    push_cast
    field_simp
  rw [he, ← Complex.ofReal_natCast, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
    ← Complex.ofReal_cpow (inv_nonneg.mpr ht.le), Real.inv_rpow ht.le]
  congr 2
  rw [show (d : ℝ) / 2 = (1 / 2 : ℝ) * d by ring,
    Real.rpow_mul_natCast ht.le, Real.sqrt_eq_rpow]

set_option maxHeartbeats 600000 in
theorem gaussian_fourier_integral {t : ℝ} (ht : 0 < t) (ξ : E) :
    (∫ x : E, euclideanCharacter (-ξ) x * (Real.exp (-Real.pi * t * ‖x‖ ^ 2) : ℂ)) =
      ((((Real.sqrt t) ^ Module.finrank ℝ E)⁻¹ *
        Real.exp (-Real.pi / t * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
  have h := fourier_gaussian_innerProductSpace
    (show 0 < ((Real.pi * t : ℝ) : ℂ).re by simpa using mul_pos Real.pi_pos ht) ξ
  rw [gaussian_fourier_prefactor ht] at h
  calc
    _ = 𝓕 (fun v : E => Complex.exp (-((Real.pi * t : ℝ) : ℂ) * ‖v‖ ^ 2)) ξ := by
      simp only [fourier_eq', smul_eq_mul, euclideanCharacter_eq_exp, inner_neg_left]
      apply integral_congr_ae
      filter_upwards [] with x
      rw [real_inner_comm x ξ]
      push_cast
      congr 2 <;> ring
    _ = _ := h
    _ = _ := by
      push_cast
      refine congrArg₂ (fun u v : ℂ => u * v) rfl ?_
      apply congrArg Complex.exp
      field_simp

end Erdos3

end

section

namespace Erdos3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def monomialCharacterMean (k : ℕ) (α : E) (N : ℕ) (ξ : E) : ℂ :=
  (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), euclideanCharacter ξ ((n : ℝ) ^ k • α)) /
    ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℂ)

theorem monomialCharacterMean_norm_le_one (k : ℕ) (α : E) (N : ℕ) (ξ : E) :
    ‖monomialCharacterMean k α N ξ‖ ≤ 1 := by
  have hne : (Finset.Icc (-(N : ℤ)) (N : ℤ)).Nonempty := ⟨0, by simp⟩
  have hc : (0 : ℝ) < (Finset.Icc (-(N : ℤ)) (N : ℤ)).card := by
    exact_mod_cast hne.card_pos
  rw [monomialCharacterMean, norm_div, Complex.norm_natCast]
  apply (div_le_one hc).mpr
  calc
    _ ≤ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖euclideanCharacter ξ ((n : ℝ) ^ k • α)‖ :=
      norm_sum_le _ _
    _ = _ := by simp

@[simp]
theorem monomialCharacterMean_zero (k : ℕ) (α : E) (N : ℕ) :
    monomialCharacterMean k α N 0 = 1 := by
  have hne : (Finset.Icc (-(N : ℤ)) (N : ℤ)).Nonempty := ⟨0, by simp⟩
  have hc : ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℂ) ≠ 0 := by
    exact_mod_cast hne.card_ne_zero
  simp only [monomialCharacterMean, euclideanCharacter, inner_zero_left,
    AddCircle.coe_zero, CircleFourier.character_zero, Finset.sum_const, nsmul_eq_mul,
    mul_one, div_self hc]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.LatticeDualCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

noncomputable def latticeDualBasis (b : Basis ι ℤ Λ) : Basis ι ℝ E := by
  classical
  exact LinearMap.BilinForm.dualBasis (innerₗ E) realInner_nondegenerate (b.ofZLatticeBasis ℝ Λ)

theorem euclideanDualLattice_eq_span (b : Basis ι ℤ Λ) :
    euclideanDualLattice Λ = Submodule.span ℤ (Set.range (latticeDualBasis Λ b)) := by
  classical
  have h := LinearMap.BilinForm.dualSubmodule_span_of_basis (R := ℤ) (innerₗ E)
    realInner_nondegenerate (b.ofZLatticeBasis ℝ Λ)
  simpa only [euclideanDualLattice, latticeDualBasis, Basis.ofZLatticeBasis_span] using h

noncomputable def latticeDualPoint (b : Basis ι ℤ Λ) (n : ι → ℤ) : E :=
  (latticeDualBasis Λ b).equivFun.symm (fun i => (n i : ℝ))

@[simp]
theorem latticeDualPoint_neg (b : Basis ι ℤ Λ) (n : ι → ℤ) :
    latticeDualPoint Λ b (-n) = -latticeDualPoint Λ b n := by
  simp only [latticeDualPoint, Pi.neg_apply, Int.cast_neg]
  change (latticeDualBasis Λ b).equivFun.symm (-(fun i => (n i : ℝ))) = _
  exact map_neg _ _

theorem latticeDualPoint_inner_basis (b : Basis ι ℤ Λ) (n : ι → ℤ) (i : ι) :
    inner ℝ (latticeDualPoint Λ b n) (b.ofZLatticeBasis ℝ Λ i) = (n i : ℝ) := by
  have h := congrFun ((latticeDualBasis Λ b).equivFun.apply_symm_apply (fun j => (n j : ℝ))) i
  simpa only [Basis.equivFun_apply, latticeDualBasis, latticeDualPoint,
    LinearMap.BilinForm.dualBasis_repr_apply, innerₗ_apply_apply] using h

theorem latticeDualPoint_mem (b : Basis ι ℤ Λ) (n : ι → ℤ) :
    latticeDualPoint Λ b n ∈ euclideanDualLattice Λ := by
  rw [euclideanDualLattice_eq_span Λ b, (latticeDualBasis Λ b).mem_span_iff_repr_mem ℤ]
  intro i
  refine ⟨n i, ?_⟩
  have h := congrFun ((latticeDualBasis Λ b).equivFun.apply_symm_apply (fun j => (n j : ℝ))) i
  exact h.symm

theorem latticeDualPoint_injective (b : Basis ι ℤ Λ) : Function.Injective (latticeDualPoint Λ b) := by
  intro n m h
  have he := congrArg (latticeDualBasis Λ b).equivFun h
  simp only [latticeDualPoint, LinearEquiv.apply_symm_apply] at he
  ext i
  exact Int.cast_injective (congrFun he i)

theorem latticeDualPoint_surjective (b : Basis ι ℤ Λ) (ξ : euclideanDualLattice Λ) :
    ∃ n : ι → ℤ, latticeDualPoint Λ b n = ξ := by
  classical
  have hmem := ((latticeDualBasis Λ b).mem_span_iff_repr_mem ℤ (ξ : E)).mp
    ((euclideanDualLattice_eq_span Λ b).le ξ.property)
  choose n hn using hmem
  refine ⟨n, ?_⟩
  apply (latticeDualBasis Λ b).equivFun.injective
  ext i
  change (latticeDualBasis Λ b).equivFun
    ((latticeDualBasis Λ b).equivFun.symm (fun j => (n j : ℝ))) i = _
  rw [LinearEquiv.apply_symm_apply]
  exact hn i

noncomputable def latticeDualEquiv (b : Basis ι ℤ Λ) : (ι → ℤ) ≃ euclideanDualLattice Λ :=
  Equiv.ofBijective (fun n => ⟨latticeDualPoint Λ b n, latticeDualPoint_mem Λ b n⟩)
    ⟨fun _ _ h => latticeDualPoint_injective Λ b (congrArg Subtype.val h), fun ξ => by
      obtain ⟨n, hn⟩ := latticeDualPoint_surjective Λ b ξ
      exact ⟨n, Subtype.ext hn⟩⟩

@[simp]
theorem latticeDualEquiv_coe (b : Basis ι ℤ Λ) (n : ι → ℤ) :
    ((latticeDualEquiv Λ b n : euclideanDualLattice Λ) : E) = latticeDualPoint Λ b n := rfl

theorem latticeDualPoint_inner_coordinates (b : Basis ι ℤ Λ) (n : ι → ℤ) (x : ι → ℝ) :
    inner ℝ (latticeDualPoint Λ b n) ((b.ofZLatticeBasis ℝ Λ).equivFun.symm x) =
      ∑ i, (n i : ℝ) * x i := by
  rw [Basis.equivFun_symm_apply, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_smul_right, latticeDualPoint_inner_basis, mul_comm]

theorem latticeDualPoint_character (b : Basis ι ℤ Λ) (n : ι → ℤ) (x : ι → ℝ) :
    euclideanCharacter (latticeDualPoint Λ b n) ((b.ofZLatticeBasis ℝ Λ).equivFun.symm x) =
      UnitAddTorus.mFourier n (fun i => (x i : UnitAddCircle)) := by
  rw [euclideanCharacter_eq_exp, latticeDualPoint_inner_coordinates]
  simp only [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum,
    UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply]
  apply Finset.prod_congr rfl
  intro i _
  push_cast
  congr 1
  ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.LatticeGaussianCoefficient
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem lattice_periodization_integral (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (μ : Measure E) [μ.IsAddHaarMeasure]
    (S : Set E) (hS : MeasurableSet S) (hfinite : μ S < ⊤)
    (hfund : IsAddFundamentalDomain Λ S μ) (f : E → ℂ)
    (hf : Continuous f) (hint : Integrable f μ) (C : Λ → ℝ) (hC : Summable C)
    (hbound : ∀ m : Λ, ∀ x ∈ S, ‖f (x - m)‖ ≤ C m) :
    (∫ x in S, ∑' m : Λ, f (x - m) ∂μ) = ∫ x, f x ∂μ := by
  let : VAddInvariantMeasure Λ E μ := inferInstanceAs (VAddInvariantMeasure Λ.toAddSubgroup E μ)
  let : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using hfinite⟩
  rw [integral_tsum_of_uniform_domination (μ.restrict S)
    (fun (m : Λ) x => f (x - m)) C
    (fun m => (hf.comp (continuous_id.sub continuous_const)).aestronglyMeasurable) hC
    (fun m => ?_)]
  · have h := hfund.integral_eq_tsum' f hint
    simpa only [Submodule.vadd_def, vadd_eq_add, Submodule.coe_neg, sub_eq_add_neg, add_comm] using h.symm
  · filter_upwards [ae_restrict_mem hS] with x hx
    exact hbound m x hx

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem latticeGaussian_integral_character (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (S : Set E) (hS : MeasurableSet S) (hbounded : Bornology.IsBounded S)
    (hfund : IsAddFundamentalDomain Λ S volume) {t : ℝ} (ht : 0 < t)
    (ξ : E) (hξ : ξ ∈ euclideanDualLattice Λ) :
    (∫ x in S, euclideanCharacter (-ξ) x * (latticeGaussianMass Λ t x : ℂ)) =
      ((((Real.sqrt t) ^ Module.finrank ℝ E)⁻¹ *
        Real.exp (-Real.pi / t * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
  obtain ⟨R, hR, hball⟩ := hbounded.exists_pos_norm_le
  let f : E → ℂ := fun x => euclideanCharacter (-ξ) x *
    (Real.exp (-Real.pi * t * ‖x‖ ^ 2) : ℂ)
  let C : Λ → ℝ := fun m => Real.exp (Real.pi * t * R ^ 2) *
    Real.exp (-Real.pi * (t / 2) * ‖(0 : E) - m‖ ^ 2)
  have hC : Summable C := (lattice_gaussian_summable Λ (half_pos ht) 0).mul_left _
  have hf : Continuous f := (continuous_euclideanCharacter (-ξ)).mul (by fun_prop)
  have hbound (m : Λ) (x : E) (hx : x ∈ S) : ‖f (x - m)‖ ≤ C m := by
    simp only [f, C, norm_mul, norm_euclideanCharacter, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), zero_sub, norm_neg]
    exact gaussian_translate_bound t R ht.le hR.le x m (hball x hx)
  have hperiod (x : E) : (∑' m : Λ, f (x - m)) =
      euclideanCharacter (-ξ) x * (latticeGaussianMass Λ t x : ℂ) := by
    simp only [f, euclideanCharacter_sub_lattice Λ (-ξ) ((euclideanDualLattice Λ).neg_mem hξ)]
    rw [tsum_mul_left, ← Complex.ofReal_tsum]
    rfl
  have h := lattice_periodization_integral Λ volume S hS hbounded.measure_lt_top hfund
    f hf (gaussian_character_integrable ht (-ξ)) C hC hbound
  simp only [hperiod] at h
  exact h.trans (gaussian_fourier_integral ht ξ)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PreparationSliceComposition
noncomputable section
namespace OAI

section

namespace Erdos3

namespace ResidueBoxSlice

variable {I : Type*} {N : I → ℕ} {q : ℕ}

@[simp] theorem identity_point (x : ∀ i, Fin (N i)) : (identity N).point x = x := by
  ext i
  simp [identity, point]

noncomputable def integerPolynomial (S : ResidueBoxSlice N q) (i : I) : MvPolynomial I ℤ :=
  MvPolynomial.C (S.start i : ℤ) + MvPolynomial.C (q : ℤ) * MvPolynomial.X i

theorem integerPolynomial_degree (S : ResidueBoxSlice N q) (i : I) :
    (S.integerPolynomial i).totalDegree ≤ 1 := by
  dsimp only [integerPolynomial]
  apply (MvPolynomial.totalDegree_add _ _).trans
  apply max_le
  · simp only [MvPolynomial.totalDegree_C, zero_le]
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by
      simp only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add, le_refl])

@[simp] theorem integerPolynomial_eval (S : ResidueBoxSlice N q)
    (x : ∀ i, Fin (S.length i)) (i : I) :
    MvPolynomial.aeval (R := ℤ) (fun i => ((x i).val : ℤ)) (S.integerPolynomial i) =
      ((S.point x i).val : ℤ) := by
  simp [integerPolynomial, point, Nat.cast_add, Nat.cast_mul]

noncomputable def reindexInteger (S : ResidueBoxSlice N q) (P : MvPolynomial I ℤ) : MvPolynomial I ℤ :=
  MvPolynomial.aeval (R := ℤ) S.integerPolynomial P

theorem reindexInteger_degree (S : ResidueBoxSlice N q) (P : MvPolynomial I ℤ) {d : ℕ}
    (hP : P.totalDegree ≤ d) : (S.reindexInteger P).totalDegree ≤ d := by
  exact (aeval_polynomial_totalDegree_le P S.integerPolynomial hP S.integerPolynomial_degree).trans_eq
    (Nat.mul_one d)

@[simp] theorem reindexInteger_eval (S : ResidueBoxSlice N q) (P : MvPolynomial I ℤ)
    (x : ∀ i, Fin (S.length i)) :
    MvPolynomial.eval (fun i => ((x i).val : ℤ)) (S.reindexInteger P) =
      MvPolynomial.eval (fun i => ((S.point x i).val : ℤ)) P := by
  change MvPolynomial.aeval (R := ℤ) (fun i => ((x i).val : ℤ))
    (MvPolynomial.aeval (R := ℤ) S.integerPolynomial P) = _
  rw [MvPolynomial.comp_aeval_apply]
  simp only [integerPolynomial_eval, MvPolynomial.aeval_eq_eval]

end ResidueBoxSlice

namespace RankPreparationFamily

theorem compose_slice_identity {I J : Type} [Fintype I] [DecidableEq J] {s : ℕ}
    {L L' L'' : RankPreparationFamily I J s} {N : I → ℕ} {q r : ℕ}
    (S : ResidueBoxSlice N q) (T : ResidueBoxSlice S.length r)
    (ip ip' : J → MvPolynomial I ℤ) (c c' : J → ℝ)
    (err : (∀ i, Fin (S.length i)) → J → ℝ) (err' : (∀ i, Fin (T.length i)) → J → ℝ)
    (hS : ∀ x j, L.value (fun i => ((S.point x i).val : ℝ)) j =
      L'.value (fun i => ((x i).val : ℝ)) j +
      (MvPolynomial.eval (fun i => ((x i).val : ℤ)) (ip j) : ℝ) + c j + err x j)
    (hT : ∀ x j, L'.value (fun i => ((T.point x i).val : ℝ)) j =
      L''.value (fun i => ((x i).val : ℝ)) j +
      (MvPolynomial.eval (fun i => ((x i).val : ℤ)) (ip' j) : ℝ) + c' j + err' x j) :
    ∀ x j, L.value (fun i => (((S.comp T).point x i).val : ℝ)) j =
      L''.value (fun i => ((x i).val : ℝ)) j +
      (MvPolynomial.eval (fun i => ((x i).val : ℤ)) (T.reindexInteger (ip j) + ip' j) : ℝ) +
      (c j + c' j) + (err (T.point x) j + err' x j) := by
  intro x j
  change (∀ i, Fin (T.length i)) at x
  rw [ResidueBoxSlice.comp_point, hS, hT, map_add, Int.cast_add, ResidueBoxSlice.reindexInteger_eval]
  ring

end RankPreparationFamily
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.MarkedRefilteredModelBudget
noncomputable section
namespace OAI

section

namespace Erdos3

def markedRefilteredBasisInput (p : ℝ) : ℝ :=
  p + adaptedMarkedMapHeightBudget p + 1

def markedRefilteredMapInput (p : ℝ) : ℝ :=
  markedRefilteredBasisInput p + (markedRefilteredBasisInput p + 2) ^ 4

def markedRefilteredModelInput (A : ℕ) (p : ℝ) : ℝ :=
  p + markedRefilteredMapInput p + (markedRefilteredMapInput p + A) ^ A + 1

theorem markedRefilteredModelInput_bounds (A : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    let q := markedRefilteredBasisInput p
    let t := markedRefilteredMapInput p
    let r := markedRefilteredModelInput A p
    0 ≤ q ∧ p ≤ q ∧ adaptedMarkedMapHeightBudget p ≤ q ∧
      0 ≤ t ∧ q ≤ t ∧ (q + 2) ^ 4 ≤ t ∧
      0 ≤ r ∧ p ≤ r ∧ (t + A) ^ A ≤ r := by
  dsimp only
  have hb : 0 ≤ adaptedMarkedMapHeightBudget p := by
    unfold adaptedMarkedMapHeightBudget
    positivity
  have hq : 0 ≤ markedRefilteredBasisInput p := by
    unfold markedRefilteredBasisInput
    positivity
  have hpq : p ≤ markedRefilteredBasisInput p := by
    unfold markedRefilteredBasisInput
    linarith only [hb]
  have hbq : adaptedMarkedMapHeightBudget p ≤ markedRefilteredBasisInput p := by
    unfold markedRefilteredBasisInput
    linarith only [hp]
  have hpow : 0 ≤ (markedRefilteredBasisInput p + 2) ^ 4 := by positivity
  have ht : 0 ≤ markedRefilteredMapInput p := add_nonneg hq hpow
  have hqt : markedRefilteredBasisInput p ≤ markedRefilteredMapInput p :=
    le_add_of_nonneg_right hpow
  have hpowt : (markedRefilteredBasisInput p + 2) ^ 4 ≤ markedRefilteredMapInput p :=
    le_add_of_nonneg_left hq
  have hmodel : 0 ≤ (markedRefilteredMapInput p + A) ^ A := by positivity
  have hr : 0 ≤ markedRefilteredModelInput A p := by
    unfold markedRefilteredModelInput
    positivity
  have hpr : p ≤ markedRefilteredModelInput A p := by
    unfold markedRefilteredModelInput
    linarith only [ht, hmodel]
  have hmodelr : (markedRefilteredMapInput p + A) ^ A ≤ markedRefilteredModelInput A p := by
    unfold markedRefilteredModelInput
    linarith only [hp, ht]
  exact ⟨hq, hpq, hbq, ht, hqt, hpowt, hr, hpr, hmodelr⟩

theorem exists_markedRefilteredModelInput_budget (A : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      markedRefilteredModelInput A p ≤ (p + C) ^ C ∧
      ((markedRefilteredModelInput A p + 2) ^ 4 + markedRefilteredModelInput A p + 4) ^ 8 ≤
        (p + C) ^ C := by
  let Q : Polynomial ℕ := Polynomial.X +
    (Polynomial.X + (Polynomial.X + 4) ^ 5 + (Polynomial.X + 2) ^ 4 + 2) ^ 4 + 1
  let T : Polynomial ℕ := Q + (Q + 2) ^ 4
  let R : Polynomial ℕ := Polynomial.X + T + (T + Polynomial.C A) ^ A + 1
  let P : Polynomial ℕ := R + ((R + 2) ^ 4 + R + 4) ^ 8
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, fun p hp => ?_⟩
  have hr := (markedRefilteredModelInput_bounds A hp).2.2.2.2.2.2.1
  have hcost : 0 ≤
      ((markedRefilteredModelInput A p + 2) ^ 4 + markedRefilteredModelInput A p + 4) ^ 8 := by
    positivity
  have hsum : markedRefilteredModelInput A p +
      ((markedRefilteredModelInput A p + 2) ^ 4 + markedRefilteredModelInput A p + 4) ^ 8 ≤
      (p + C) ^ C := by
    simpa [P, R, T, Q, markedRefilteredModelInput, markedRefilteredMapInput,
      markedRefilteredBasisInput, adaptedMarkedMapHeightBudget, Polynomial.eval₂_pow]
      using hbudget p hp
  exact ⟨(le_add_of_nonneg_right hcost).trans hsum, (le_add_of_nonneg_left hr).trans hsum⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.FilteredSectionSingleDenominatorBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem filtered_section_coefficient_loss_le_exp (n m H a : ℕ) {p : ℝ}
    (hp : 0 ≤ p) (hn : (n : ℝ) ≤ p) (hm : (m : ℝ) ≤ p)
    (hH : (H : ℝ) ≤ Real.exp p) :
    Real.exp ((p + 2) ^ a) +
      (((m : ℝ) + 1) * ((rationalKernelHeight m H : ℝ) + 1)) *
        ((((n : ℝ) + 1) * ((H : ℝ) + 1)) * Real.exp ((p + 2) ^ a) +
          Real.exp ((p + 2) ^ a)) ≤ Real.exp ((p + 2) ^ (a + 12)) := by
  let q := (p + 2) ^ (a + 9)
  let E := Real.exp q
  have hbase : (1 : ℝ) ≤ p + 2 := by linarith
  have hq : 1 ≤ q := one_le_pow₀ hbase
  have hE : 1 ≤ E := Real.one_le_exp_iff.mpr (by dsimp [q]; positivity)
  have hE0 : 0 ≤ E := Real.exp_nonneg _
  have hpow (b : ℕ) (hb : b ≤ a + 9) : (p + 2) ^ b ≤ q := pow_le_pow_right₀ hbase hb
  have hA : Real.exp ((p + 2) ^ a) ≤ E := Real.exp_le_exp.mpr (hpow a (by omega))
  have hD : ((n : ℝ) + 1) * ((H : ℝ) + 1) ≤ E := by
    calc
      _ ≤ ((n : ℝ) + 1) * (Real.exp ((p + 2) ^ 1) + 1) := by
        gcongr
        exact hH.trans (Real.exp_le_exp.mpr (le_power_budget hp (by decide)))
      _ ≤ Real.exp ((p + 2) ^ 3) := matrix_weighted_factor_le_exp_power n hp hn 1 (by decide)
      _ ≤ E := Real.exp_le_exp.mpr (hpow 3 (by omega))
  have hS : ((m : ℝ) + 1) * ((rationalKernelHeight m H : ℝ) + 1) ≤ E := by
    calc
      _ ≤ ((m : ℝ) + 1) * (Real.exp ((p + 2) ^ 7) + 1) := by
        gcongr
        exact rationalKernelHeight_le_budget m H hp hm hH
      _ ≤ Real.exp ((p + 2) ^ 9) := matrix_weighted_factor_le_exp_power m hp hm 7 (by decide)
      _ ≤ E := Real.exp_le_exp.mpr (hpow 9 (by omega))
  have hE2 : E ≤ E * E := by nlinarith
  have hE3 : E * E ≤ E * E * E := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hE (mul_nonneg hE0 hE0)
  calc
    _ ≤ E + E * (E * E + E) := by gcongr
    _ ≤ 3 * E ^ 3 := by nlinarith
    _ ≤ Real.exp 2 * (Real.exp q) ^ 3 := by
      change 3 * (Real.exp q) ^ 3 ≤ _
      exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (2 : ℝ)]) (by positivity)
    _ = Real.exp (2 + 3 * q) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    _ ≤ Real.exp ((p + 2) ^ (a + 12)) := by
      apply Real.exp_le_exp.mpr
      have hcube : (8 : ℝ) ≤ (p + 2) ^ 3 := by
        have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by linarith : (2 : ℝ) ≤ p + 2) 3
        norm_num at h ⊢
        exact h
      calc
        2 + 3 * q ≤ 8 * q := by linarith
        _ ≤ (p + 2) ^ 3 * q := mul_le_mul_of_nonneg_right hcube (by linarith)
        _ = (p + 2) ^ (a + 12) := by
          dsimp [q]
          rw [← pow_add]
          congr 1
          omega

theorem filtered_section_pair_denominator_le_exp {ι κ : Type*} [Fintype ι] [Fintype κ]
    (D : Matrix κ ι ℚ) (S : Matrix ι κ ℚ) (l : ℕ) {H : ℕ} {p : ℝ}
    (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hH : (H : ℝ) ≤ Real.exp p)
    (hD : ∀ i j, RationalHeightLE (D i j) H)
    (hS : ∀ i j, RationalHeightLE (S i j) (rationalKernelHeight (Fintype.card κ) H))
    (hl : (l : ℝ) ≤ Real.exp p) :
    ((matrixDenominator S * matrixDenominator D * l : ℕ) : ℝ) ≤
      Real.exp ((p + 2) ^ 11) := by
  have hH7 := hH.trans (Real.exp_le_exp.mpr (le_power_budget hp (by decide : 1 ≤ 7)))
  have hK := rationalKernelHeight_le_budget (Fintype.card κ) H hp hκ hH
  have h := matrix_pair_denominator_le_exp_power D S l hp 7 (by decide) hι hκ
    (fun i j => (Nat.cast_le.mpr (hD i j).2).trans hH7)
    (fun i j => (Nat.cast_le.mpr (hS i j).2).trans hK) hl
  simpa only [Nat.mul_comm (matrixDenominator S) (matrixDenominator D)] using h

end Erdos3

end

section

namespace Erdos3

theorem filtered_section_single_denominator_le_exp {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (D : Matrix κ ι ℚ) (S : Matrix ι κ ℚ) (l : ℕ) {H : ℕ} {p : ℝ}
    (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hH : (H : ℝ) ≤ Real.exp p)
    (hD : ∀ i j, RationalHeightLE (D i j) H)
    (hS : ∀ i j, RationalHeightLE (S i j) (rationalKernelHeight (Fintype.card κ) H))
    (hl : (l : ℝ) ≤ Real.exp p) :
    ((matrixDenominator S * l : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ 11) := by
  have hqD : 1 ≤ matrixDenominator D := matrixDenominator_pos D
  have hnat := Nat.mul_le_mul_right l (Nat.mul_le_mul_left (matrixDenominator S) hqD)
  simp only [Nat.mul_one] at hnat
  exact (Nat.cast_le.mpr hnat).trans
    (filtered_section_pair_denominator_le_exp D S l hp hι hκ hH hD hS hl)

theorem filtered_section_entry_exp_and_logHeight_le {ι κ : Type*}
    [Fintype ι] [Fintype κ] (S : Matrix ι κ ℚ) {H : ℕ} {p : ℝ}
    (hp : 0 ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p)
    (hS : ∀ i j, RationalHeightLE (S i j) (rationalKernelHeight (Fintype.card κ) H)) :
    ∀ i j, |(S i j : ℝ)| ≤ Real.exp ((p + 2) ^ 7) ∧
      rationalLogHeight (S i j) ≤ (p + 2) ^ 7 := by
  have hb := rationalKernelHeight_le_budget (Fintype.card κ) H hp hκ hH
  intro i j
  exact ⟨(hS i j).abs_real_le.trans hb, rationalLogHeight_le_of_height (hS i j) hb⟩

theorem filtered_section_single_denominator_budget {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (D : Matrix κ ι ℚ) (S : Matrix ι κ ℚ) (l : ℕ) {H : ℕ} {p : ℝ}
    (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hH : (H : ℝ) ≤ Real.exp p)
    (hD : ∀ i j, RationalHeightLE (D i j) H)
    (hS : ∀ i j, RationalHeightLE (S i j) (rationalKernelHeight (Fintype.card κ) H))
    (hl : (l : ℝ) ≤ Real.exp p) :
    0 < matrixDenominator S ∧
      ((matrixDenominator S * l : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ 11) ∧
      ∀ i j, |(S i j : ℝ)| ≤ Real.exp ((p + 2) ^ 7) ∧
        rationalLogHeight (S i j) ≤ (p + 2) ^ 7 :=
  ⟨matrixDenominator_pos S,
    filtered_section_single_denominator_le_exp D S l hp hι hκ hH hD hS hl,
    filtered_section_entry_exp_and_logHeight_le S hp hκ hH hS⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.RelativePatchFiniteCoordinateReduction
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

namespace PolynomialPatch

variable {X Y : Type*} {s d : ℕ}

noncomputable def coordinateEquiv (A : PolynomialPatch X s d) (e : X ≃ Y) :
    PolynomialPatch Y s d :=
  A.reparam (fun i => MvPolynomial.X (e i)) (fun i => weightedSupportLE_X _ (e i))

@[simp] theorem coordinateEquiv_kernel (A : PolynomialPatch X s d) (e : X ≃ Y) :
    (A.coordinateEquiv e).kernel = A.kernel := rfl

@[simp] theorem coordinateEquiv_weight (A : PolynomialPatch X s d) (e : X ≃ Y) :
    (A.coordinateEquiv e).weight = A.weight := rfl

@[simp] theorem coordinateEquiv_complexity (A : PolynomialPatch X s d) (e : X ≃ Y) :
    relativePatchComplexity (A.coordinateEquiv e) = relativePatchComplexity A := rfl

@[simp] theorem coordinateEquiv_distinctWeights (A : PolynomialPatch X s d) (e : X ≃ Y) :
    relativePatchDistinctWeights (A.coordinateEquiv e) = relativePatchDistinctWeights A := rfl

theorem coordinateEquiv_value (A : PolynomialPatch X s d) (e : X ≃ Y) (y : Y → ℝ) :
    (A.coordinateEquiv e).value y = A.value (fun i => y (e i)) := by
  rw [coordinateEquiv, reparam_value]
  simp only [MvPolynomial.aeval_X]

end PolynomialPatch

theorem relativePatchBoxScore_coordinateEquiv
    {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {s d : ℕ} (e : X ≃ Y) (N : X → ℕ) (f : (X → ℤ) → ℝ)
    (target : ℝ) (A : PolynomialPatch X s d) :
    relativePatchBoxScore (coordinateReindexedSides e N) (coordinateReindexedFunction e f)
      target (A.coordinateEquiv e) = relativePatchBoxScore N f target A := by
  unfold relativePatchBoxScore
  simp only [PolynomialPatch.coordinateEquiv_value]
  exact coordinateReindexedFunction_expect e N
    (fun x => (f x - target) * A.value (fun i => (x i : ℝ)))

namespace ResidueBoxSlice

variable {X Y : Type*} {N : X → ℕ} {q : ℕ}

def coordinateReturn (e : X ≃ Y) (S : ResidueBoxSlice (coordinateReindexedSides e N) q) :
    ResidueBoxSlice N q where
  start i := S.start (e i)
  length i := S.length (e i)
  inside i j hj := by
    simpa only [coordinateReindexedSides, Equiv.symm_apply_apply] using S.inside (e i) j hj

theorem coordinateReturn_score [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {s d : ℕ} (e : X ≃ Y) (S : ResidueBoxSlice (coordinateReindexedSides e N) q)
    (f : (X → ℤ) → ℝ) (target : ℝ) (A : PolynomialPatch Y s d) :
    relativePatchSliceScore (S.coordinateReturn e) f target (A.coordinateEquiv e.symm) =
      relativePatchSliceScore S (coordinateReindexedFunction e f) target A := by
  rw [← relativePatchBoxScore_pullback, ← relativePatchBoxScore_pullback]
  have h := relativePatchBoxScore_coordinateEquiv e.symm S.length
    (S.integerPullback (coordinateReindexedFunction e f)) target A
  convert h using 1
  congr 1
  funext x
  simp only [coordinateReindexedFunction, integerPullback, integerAffine,
    coordinateReturn, Equiv.symm_apply_apply]
  rfl

end ResidueBoxSlice

theorem RelativePatchSliceConclusion.coordinateReturn
    {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {s rankBound : ℕ} {N : X → ℕ} {f : (X → ℤ) → ℝ} {target cost : ℝ}
    (e : X ≃ Y)
    (h : RelativePatchSliceConclusion s (coordinateReindexedSides e N)
      (coordinateReindexedFunction e f) target rankBound cost) :
    RelativePatchSliceConclusion s N f target rankBound cost := by
  obtain ⟨q, hq, S, d, A, hlength, hd, hcomplexity, hscore⟩ := h
  refine ⟨q, hq, S.coordinateReturn e, d, A.coordinateEquiv e.symm, ?_,
    hd, hcomplexity, ?_⟩
  · intro i
    simpa only [coordinateReindexedSides, ResidueBoxSlice.coordinateReturn,
      Equiv.symm_apply_apply] using hlength (e i)
  · rwa [ResidueBoxSlice.coordinateReturn_score]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

def RelativePatchFinInductionRule (s n₀ stage : ℕ) (τ : ℝ)
    (cutoff cost : ℝ → ℝ) : Prop :=
  ∀ (p a Λ : ℝ) (d₀ : ℕ), 2 ≤ p → Real.exp (-p) ≤ a → a ≤ Λ → Λ ≤ 1 →
    RelativePatchAbsoluteRule s n₀ p a Λ d₀ →
    ∀ (n : ℕ), 0 < n → (n : ℝ) ≤ p →
      ∀ (N : Fin n → ℕ), (∀ i, Real.exp (cutoff p) ≤ (N i : ℝ)) →
      ∀ (f : (Fin n → ℤ) → ℝ),
        (∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1) →
        IntegerVectorAPFree {x | x ∈ integerBox N ∧ f x ≠ 0} (s + 2) →
        ∀ (d : ℕ) (A : PolynomialPatch (Fin n) s d),
          relativePatchComplexity A ≤ p → relativePatchDistinctWeights A ≤ stage →
          Real.exp (-p) ≤ relativePatchBoxScore N f a A →
          RelativePatchSliceConclusion s N f ((1 - τ) ^ (stage + 1) * Λ)
            (d₀ + s * d) (cost p)

theorem RelativePatchFinInductionRule.to_general
    {s n₀ stage : ℕ} {τ : ℝ} {cutoff cost : ℝ → ℝ}
    (hfin : RelativePatchFinInductionRule s n₀ stage τ cutoff cost) :
    RelativePatchInductionRule s n₀ stage τ cutoff cost := by
  intro p a Λ d₀ hp ha haΛ hΛ habsolute X _ _ _ hX N hN f hf hfree d A hA hstage hscore
  let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  have hN' : ∀ i, Real.exp (cutoff p) ≤ (coordinateReindexedSides e N i : ℝ) :=
    fun i => hN (e.symm i)
  have hscore' : Real.exp (-p) ≤ relativePatchBoxScore (coordinateReindexedSides e N)
      (coordinateReindexedFunction e f) a (A.coordinateEquiv e) := by
    rwa [relativePatchBoxScore_coordinateEquiv]
  exact (hfin p a Λ d₀ hp ha haΛ hΛ habsolute (Fintype.card X) Fintype.card_pos hX
    (coordinateReindexedSides e N) hN' (coordinateReindexedFunction e f)
    (coordinateReindexedFunction_bounds e N f hf)
    (coordinateReindexedFunction_apFree e N f hfree)
    d (A.coordinateEquiv e) hA hstage hscore').coordinateReturn e

theorem RelativePatchInductionRule.to_fin
    {s n₀ stage : ℕ} {τ : ℝ} {cutoff cost : ℝ → ℝ}
    (h : RelativePatchInductionRule s n₀ stage τ cutoff cost) :
    RelativePatchFinInductionRule s n₀ stage τ cutoff cost := by
  intro p a Λ d₀ hp ha haΛ hΛ habsolute n hn hnp N hN f hf hfree d A hA hstage hscore
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  exact h p a Λ d₀ hp ha haΛ hΛ habsolute (Fin n) (by simpa using hnp)
    N hN f hf hfree d A hA hstage hscore

theorem relativePatchInductionRule_iff_fin
    (s n₀ stage : ℕ) (τ : ℝ) (cutoff cost : ℝ → ℝ) :
    RelativePatchInductionRule s n₀ stage τ cutoff cost ↔
      RelativePatchFinInductionRule s n₀ stage τ cutoff cost :=
  ⟨RelativePatchInductionRule.to_fin, RelativePatchFinInductionRule.to_general⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.NativeResetBracketGeometry
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

noncomputable def nativeResetBracketHeight (p : ℝ) : ℕ :=
  ⌈Real.exp ((p + 4) ^ 11)⌉₊

theorem nativeResetBracketHeight_bounds {p : ℝ} (hp : 0 ≤ p) :
    1 ≤ nativeResetBracketHeight p ∧
    (nativeResetBracketHeight p : ℝ) ≤ Real.exp ((p + 4) ^ 11 + 1) :=
  ⟨one_le_ceil_exp _, ceil_exp_le_exp_add_one (by positivity)⟩

theorem nativeResetBracketLog_ge_input {p : ℝ} (hp : 0 ≤ p) :
    p ≤ (p + 4) ^ 11 := by
  have hpow : p + 4 ≤ (p + 4) ^ 11 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ p + 4)
      (by norm_num : (1 : ℕ) ≤ 11)
  linarith only [hpow]

namespace RationalFilteredNilmanifold

variable {κ L M : Type*} [Fintype κ] [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s t d f : ℕ}
    (D : RationalFilteredNilmanifold L s d)
    (Fmark : RationalFilteredNilmanifold M t f) (c : Basis κ ℚ M)

theorem nativeResetBracketGeometry {p : ℝ} (hp : 0 ≤ p)
    (hD : D.GeometryComplexityLE p) (hF : Fmark.GeometryComplexityLE p)
    (hc : ∀ i j, rationalLogHeight (Fmark.basis.repr (c i) j) ≤ p) :
    (d : ℝ) ≤ p ∧ (Fintype.card κ : ℝ) ≤ p ∧
    (∀ i j k, RationalHeightLE (D.basis.repr ⁅D.basis i, D.basis j⁆ k)
      (nativeResetBracketHeight p)) ∧
    (∀ i j k, RationalHeightLE (c.repr ⁅c i, c j⁆ k)
      (nativeResetBracketHeight p)) := by
  obtain ⟨hdim, _, hbracket⟩ := Fmark.basis_geometry_of_forward_height c hp hF
    (fun i j => (hc i j).trans (by linarith))
  exact ⟨hD.1, hdim,
    fun i j k => rationalHeightLE_ceil_exp
      ((hD.2.2.1 i j k).trans (nativeResetBracketLog_ge_input hp)),
    fun i j k => rationalHeightLE_ceil_exp (hbracket i j k)⟩

theorem nativeResetBracketGeometry_of_height {p : ℝ} {H : ℕ} (hp : 0 ≤ p)
    (hD : D.GeometryComplexityLE p) (hF : Fmark.GeometryComplexityLE p)
    (hc : ∀ i j, rationalLogHeight (Fmark.basis.repr (c i) j) ≤ p)
    (hH : nativeResetBracketHeight p ≤ H) :
    (d : ℝ) ≤ p ∧ (Fintype.card κ : ℝ) ≤ p ∧
    (∀ i j k, RationalHeightLE (D.basis.repr ⁅D.basis i, D.basis j⁆ k) H) ∧
    (∀ i j k, RationalHeightLE (c.repr ⁅c i, c j⁆ k) H) := by
  obtain ⟨hd, hf, hbracketD, hbracketF⟩ := D.nativeResetBracketGeometry Fmark c hp hD hF hc
  exact ⟨hd, hf, fun i j k => (hbracketD i j k).mono hH,
    fun i j k => (hbracketF i j k).mono hH⟩

theorem nativeResetBracketGeometry_of_logBudget {p q : ℝ} (hp : 0 ≤ p)
    (hD : D.GeometryComplexityLE p) (hF : Fmark.GeometryComplexityLE p)
    (hc : ∀ i j, rationalLogHeight (Fmark.basis.repr (c i) j) ≤ p)
    (hbudget : (p + 4) ^ 11 ≤ q) :
    1 ≤ ⌈Real.exp q⌉₊ ∧ (⌈Real.exp q⌉₊ : ℝ) ≤ Real.exp (q + 1) ∧
    (d : ℝ) ≤ p ∧ (Fintype.card κ : ℝ) ≤ p ∧
    (∀ i j k, RationalHeightLE (D.basis.repr ⁅D.basis i, D.basis j⁆ k) ⌈Real.exp q⌉₊) ∧
    (∀ i j k, RationalHeightLE (c.repr ⁅c i, c j⁆ k) ⌈Real.exp q⌉₊) := by
  refine ⟨one_le_ceil_exp _, ceil_exp_le_exp_add_one ?_,
    D.nativeResetBracketGeometry_of_height Fmark c hp hD hF hc ?_⟩
  · exact (show 0 ≤ (p + 4) ^ 11 by positivity).trans hbudget
  · exact Nat.ceil_mono (Real.exp_le_exp.mpr hbudget)

end RationalFilteredNilmanifold
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RelativePatchSourceTestFinBounds
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

noncomputable def relativePatchSourceTest {X : Type*} [Fintype X] {s d : ℕ}
    (N : X → ℕ) (f : (X → ℤ) → ℝ) (a : ℝ) (A : PolynomialPatch X s d)
    (y : X → ℝ) : ℝ :=
  (relativeBoxInput N f (fun i => ⌊y i⌋) - a) * A.value y

@[simp] theorem relativePatchSourceTest_integer {X : Type*} [Fintype X] {s d : ℕ}
    (N : X → ℕ) (f : (X → ℤ) → ℝ) (a : ℝ) (A : PolynomialPatch X s d)
    (x : X → ℤ) :
    relativePatchSourceTest N f a A (fun i => (x i : ℝ)) =
      (relativeBoxInput N f x - a) * A.value (fun i => (x i : ℝ)) := by
  simp only [relativePatchSourceTest, Int.floor_intCast]

theorem relativePatchSourceTest_abs_le_one {X : Type*} [Fintype X] {s d : ℕ}
    (N : X → ℕ) (f : (X → ℤ) → ℝ) (a : ℝ) (A : PolynomialPatch X s d)
    (hf : ∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (y : X → ℝ) :
    |relativePatchSourceTest N f a A y| ≤ 1 := by
  have hinput := relativeBoxInput_unitInterval N f hf (fun i => ⌊y i⌋)
  have hpatch := A.value_mem_Icc y
  have hdiff : |relativeBoxInput N f (fun i => ⌊y i⌋) - a| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [hinput.1, ha.2], by linarith only [hinput.2, ha.1]⟩
  unfold relativePatchSourceTest
  rw [abs_mul, abs_of_nonneg hpatch.1]
  exact (mul_le_mul_of_nonneg_right hdiff hpatch.1).trans (by simpa only [one_mul] using hpatch.2)

theorem relativePatchSourceTest_mean {X : Type*} [Fintype X] {s d : ℕ}
    (N : X → ℕ) (f : (X → ℤ) → ℝ) (a : ℝ) (A : PolynomialPatch X s d) :
    (𝔼 x ∈ integerBox N, relativePatchSourceTest N f a A (fun i => (x i : ℝ))) =
      relativePatchBoxScore N f a A := by
  unfold relativePatchBoxScore
  apply Finset.expect_congr rfl
  intro x hx
  rw [relativePatchSourceTest_integer, relativeBoxInput_eq N f hx]

theorem relativePatchSourceTest_productive_data {X : Type*} [Fintype X]
    {s d : ℕ} (N : X → ℕ) (f : (X → ℤ) → ℝ) (a : ℝ) (A : PolynomialPatch X s d)
    (hf : ∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) {gain : ℝ}
    (hscore : gain ≤ relativePatchBoxScore N f a A) :
    (∀ y, |relativePatchSourceTest N f a A y| ≤ 1) ∧
      gain ≤ 𝔼 x ∈ integerBox N, relativePatchSourceTest N f a A (fun i => (x i : ℝ)) := by
  exact ⟨relativePatchSourceTest_abs_le_one N f a A hf ha,
    by rwa [relativePatchSourceTest_mean N f a A]⟩

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

theorem relativePatchSourceTest_fin_mean {nX s d : ℕ}
    (N : Fin nX → ℕ) (f : (Fin nX → ℤ) → ℝ) (a : ℝ)
    (A : PolynomialPatch (Fin nX) s d) :
    (𝔼 x ∈ integerBox N, relativePatchSourceTest N f a A (fun i => (x i : ℝ))) =
      relativePatchBoxScore N f a A := by
  unfold relativePatchBoxScore
  apply Finset.expect_congr rfl
  intro x hx
  rw [relativePatchSourceTest_integer,
    relativeBoxInput_eq N f (by simpa only [mem_integerBox] using hx)]

theorem relativePatchSourceTest_fin_productive_data {nX s d : ℕ}
    (N : Fin nX → ℕ) (f : (Fin nX → ℤ) → ℝ) (a : ℝ)
    (A : PolynomialPatch (Fin nX) s d)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) {gain : ℝ}
    (hscore : gain ≤ relativePatchBoxScore N f a A) :
    (∀ y, |relativePatchSourceTest N f a A y| ≤ 1) ∧
      gain ≤ 𝔼 x ∈ integerBox N, relativePatchSourceTest N f a A (fun i => (x i : ℝ)) := by
  refine ⟨relativePatchSourceTest_abs_le_one N f a A (fun x _ => hf x) ha, ?_⟩
  rwa [relativePatchSourceTest_fin_mean]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

attribute [local irreducible] integerBox

theorem relativePatchSourceTest_fin_productive_data_of_box {nX s d : ℕ}
    (N : Fin nX → ℕ) (f : (Fin nX → ℤ) → ℝ) (a : ℝ)
    (A : PolynomialPatch (Fin nX) s d)
    (hf : ∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) {gain : ℝ}
    (hscore : gain ≤ relativePatchBoxScore N f a A) :
    (∀ y, |relativePatchSourceTest N f a A y| ≤ 1) ∧
      gain ≤ 𝔼 x ∈ integerBox N,
        relativePatchSourceTest N f a A (fun i => (x i : ℝ)) := by
  refine ⟨relativePatchSourceTest_abs_le_one N f a A ?_ ha, ?_⟩
  · intro x hx
    exact hf x (by simpa only [mem_integerBox] using hx)
  · rwa [relativePatchSourceTest_fin_mean]

theorem relativePatchSourceTrim_bounds {gainLog : ℝ} (hgainLog : 0 ≤ gainLog)
    (nX : ℕ) :
    0 < Real.exp (-(gainLog + (nX : ℝ) + 8)) ∧
      Real.exp (-(gainLog + (nX : ℝ) + 8)) ≤ 1 / 2 := by
  refine ⟨Real.exp_pos _, ?_⟩
  rw [Real.exp_neg, ← one_div]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  have h := Real.add_one_le_exp (gainLog + (nX : ℝ) + 8)
  have hnX : 0 ≤ (nX : ℝ) := Nat.cast_nonneg _
  linarith only [h, hgainLog, hnX]

theorem relativePatchSourceGain_pos {gainLog gain : ℝ}
    (hgain : Real.exp (-gainLog) ≤ gain) : 0 < gain :=
  (Real.exp_pos _).trans_le hgain

end Erdos3

end

end OAI
end

