import Conjectures.Erdos.ProgressionsPort.G0072
import Conjectures.Erdos.ProgressionsPort.G0073

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.TwoDownsetPrecision
noncomputable section
namespace OAI


namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open Module NilpotentLieBCHGroup VectorPolynomial
open scoped BigOperators TensorProduct NNReal

def DownsetSplittingStatement (s t a C : ℕ) : Prop :=
    ∀ {I α σ L : Type*} [Fintype I] [Fintype α] [DecidableEq α]
      [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
      {d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
      (M : D.MultidegreeStructure bound) (J : α → Set (σ →₀ ℕ))
      [∀ i, DecidablePred (· ∈ J i)] (hJ : ∀ i, IsLowerSet (J i))
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (p : ℝ), (∑ i, bound i) = t → M.ComplexityLE p →
      (Fintype.card α : ℝ) ≤ p + 2 →
      (∀ c, c ≠ 0 → (∀ i, c ∉ J i) → M.filtration.layer (fun j => c j) = ⊥) →
      ∀ g : M.filtration.realification.PolynomialOrbit,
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
      ∃ r : ℝ, p ≤ r ∧ r ≤ (p + C) ^ C ∧
      ∃ (B : ℕ) (hB : 0 < B) (hstable : M.PositivePolynomialGridStable r B),
        (∀ i, (M.positivePolynomialDownsetModelMultidegree (J i) (hJ i) r B hB hstable).ComplexityLE ((p + C) ^ C)) ∧
        (∀ i, Fintype.card (M.PositivePolynomialDownsetIndex (J i)) ≤ 2 ^ t * d) ∧
        ∃ h : M.filtration.positivePolynomialMultidegree.realification.PolynomialOrbit,
          M.filtration.positivePolynomialMultidegree.realification.polynomialOrbitEval 0 h = 1 ∧
          ∃ n : α → ℕ, (∀ i, 0 < n i) ∧
            (∀ i, (n i : ℝ) ≤ Real.exp ((p + C) ^ C)) ∧
            (Fintype.card (∀ i, Fin (n i)) : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
            ∃ T : ∀ i, Fin (n i) → (M.positivePolynomialDownsetModel (J i) (hJ i) r B hB hstable).Niltest (fun _ : σ => 1),
              (∀ i j, (T i j).normBound = 1) ∧ (∀ i j, (T i j).UnitIntervalValued) ∧
              (∀ i j, (T i j).ComplexityLE ((p + C) ^ C)) ∧
              (∀ i j, (T i j).orbit =
                (M.positivePolynomialDownsetModelMultidegree (J i) (hJ i) r B hB hstable).orbitToOrdinary
                  (M.filtration.positivePolynomialDownsetOrbit (J i) (hJ i) h)) ∧
              ∀ (u : I → D.Space → ℂ) (ell : ℝ≥0), (ell : ℝ) ≤ Real.exp p →
                (letI := D.metricSpace; ∀ k, LipschitzWith ell (u k)) →
                (∀ k x, ‖u k x‖ ≤ 1) →
                ∃ c : (∀ i, Fin (n i)) → EuclideanSpace ℂ I,
                  (∀ j k, ‖c j k‖ ≤ 2) ∧ (∀ j, ‖c j‖ ≤ Real.exp ((p + C) ^ C)) ∧
                  ∀ x, ‖(WithLp.toLp 2 (fun k => u k
                      (QuotientGroup.mk (M.filtration.realification.polynomialOrbitEval x g))) : EuclideanSpace ℂ I) -
                    ∑ j, (∏ i, (T i (j i)).eval x) • c j‖ ≤ epsilon

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure


namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open Module NilpotentLieBCHGroup VectorPolynomial
open scoped BigOperators TensorProduct NNReal

theorem exists_multidegree_downset_splitting (s t a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ DownsetSplittingStatement s t a C := by
  obtain ⟨b, _, hnormalize⟩ := exists_controlled_multidegree_basepoint_normalization s
  obtain ⟨c, _, hsplit⟩ := exists_canonical_positivePolynomial_splitting t a
  let Q : Polynomial ℕ := Polynomial.X + (Polynomial.X + Polynomial.C b) ^ b + 2
  let P : Polynomial ℕ := Q + (Q + Polynomial.C c) ^ c + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro I α σ L _ _ _ _ _ _ _ d D bound M J _ hJ _ _ _ _
    p ht hM hα hcover g epsilon hepsilon hscale hI
  let : ∀ i, TopologicalSpace (ℝ ⊗[ℚ] (M.filtration.positivePolynomialAlgebra ⧸
      restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i))) :=
    fun _ => moduleTopology ℝ _
  let : ∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] (M.filtration.positivePolynomialAlgebra ⧸
      restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i))) :=
    fun _ => IsModuleTopology.isTopologicalAddGroup ℝ _
  let : ∀ i, T2Space (ℝ ⊗[ℚ] (M.filtration.positivePolynomialAlgebra ⧸
      restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i))) :=
    fun i => realification_moduleTopology_t2 (M.positivePolynomialDownsetFinBasis (J i) (hJ i) p)
  have hp : 0 ≤ p := (Nat.cast_nonneg d).trans hM.1.1
  let r := p + (p + b) ^ b + 2
  have hnormal_nonneg : 0 ≤ (p + b) ^ b := by positivity
  have hpr : p ≤ r := by dsimp [r]; linarith only [hnormal_nonneg]
  have hr : 0 ≤ r := hp.trans hpr
  have hcost : r + (r + c) ^ c + 2 ≤ (p + C) ^ C := by
    simpa [P, Q, r, Polynomial.eval₂_pow] using hbudget p hp
  have hpow : 0 ≤ (r + c) ^ c := by positivity
  have hr_cost : r ≤ (p + C) ^ C := by linarith only [hcost, hpow]
  have hpower_cost : (r + c) ^ c ≤ (p + C) ^ C := by linarith only [hcost, hr]
  obtain ⟨ε, A, hA, hLip, g', hg', heval⟩ := hnormalize M hp hM.1 g
  have hshift : p + 2 ≤ r + 2 := by linarith only [hpr]
  have hscale_r : 1 / epsilon ≤ Real.exp ((r + 2) ^ a) :=
    hscale.trans (Real.exp_le_exp.mpr (pow_le_pow_left₀ (by positivity) hshift a))
  obtain ⟨B, hB, hstable, hresult⟩ :=
    hsplit (I := I) (α := α) (σ := σ) (L := L) M J hJ r ht (hM.mono M hpr) (hα.trans hshift) hcover g' hg'
      epsilon hepsilon hscale_r (hI.trans (Real.exp_le_exp.mpr hpr))
  obtain ⟨hE, h, hh, hresult⟩ := hresult
  obtain ⟨n, hn, hnb, hcount, T, hresult⟩ := hresult
  obtain ⟨hTnorm, hTunit, hT, hTorbit, happrox⟩ := hresult
  have hdim (i) : Fintype.card (M.PositivePolynomialDownsetIndex (J i)) ≤ 2 ^ t * d := by
    apply (M.positivePolynomialDownsetIndex_card_le (J i)).trans
    simpa only [ht] using M.positivePolynomialBasisIndex_card_le r
  refine ⟨r, hpr, hr_cost, B, hB, hstable, fun i => (hE i).mono _ hpower_cost,
    hdim, h, hh, n, hn, fun i => (hnb i).trans (Real.exp_le_exp.mpr hpower_cost),
    hcount.trans (Real.exp_le_exp.mpr hpower_cost), T, hTnorm, hTunit,
    fun i j => (hT i j).mono hpower_cost, hTorbit, ?_⟩
  let := D.metricSpace
  have htranslated_bound : Real.exp p * (A : ℝ) ≤ Real.exp r := by
    calc
      _ ≤ Real.exp p * Real.exp ((p + b) ^ b) :=
        mul_le_mul_of_nonneg_left hA (Real.exp_nonneg _)
      _ = Real.exp (p + (p + b) ^ b) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by dsimp [r]; exact le_add_of_nonneg_right (by norm_num))
  exact vector_approximation_precompose (I := I) (J := ∀ i, Fin (n i))
    (S := σ → ℤ) (X := D.Space) (A := A) (p := p) (q := r)
    (B := Real.exp ((r + c) ^ c)) (B' := Real.exp ((p + C) ^ C))
    (epsilon := epsilon) (fun y : D.Space => ε • y)
    (fun x => QuotientGroup.mk (M.filtration.realification.polynomialOrbitEval x g'))
    (fun x => QuotientGroup.mk (M.filtration.realification.polynomialOrbitEval x g))
    (fun j x => ∏ i, (T i (j i)).eval x) hLip heval htranslated_bound
    (Real.exp_le_exp.mpr hpower_cost) happrox

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure


namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open Module VectorPolynomial
open scoped BigOperators TensorProduct NNReal

def TwoDownsetSplittingStatement (s t a C : ℕ) : Prop :=
    ∀ {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
      {d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
      (M : D.MultidegreeStructure bound) (J : Bool → Set (σ →₀ ℕ))
      [∀ b, DecidablePred (· ∈ J b)] (hJ : ∀ b, IsLowerSet (J b))
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (p : ℝ), (∑ i, bound i) = t → M.ComplexityLE p →
      (∀ c, c ≠ 0 → c ∉ J false ∪ J true → M.filtration.layer (fun i => c i) = ⊥) →
      ∀ g : M.filtration.realification.PolynomialOrbit,
      ∀ epsilon : ℝ, 0 < epsilon → 1 / epsilon ≤ Real.exp ((p + 2) ^ a) →
      letI : ∀ b, TopologicalSpace (ℝ ⊗[ℚ] (M.filtration.positivePolynomialAlgebra ⧸
        restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J b) (hJ b))) :=
        fun _ => moduleTopology ℝ _
      letI : ∀ b, IsTopologicalAddGroup (ℝ ⊗[ℚ] (M.filtration.positivePolynomialAlgebra ⧸
        restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J b) (hJ b))) :=
        fun _ => IsModuleTopology.isTopologicalAddGroup ℝ _
      letI : ∀ b, T2Space (ℝ ⊗[ℚ] (M.filtration.positivePolynomialAlgebra ⧸
        restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J b) (hJ b))) :=
        fun b => realification_moduleTopology_t2 (M.positivePolynomialDownsetFinBasis (J b) (hJ b) p)
      ∃ r : ℝ, p ≤ r ∧ r ≤ (p + C) ^ C ∧
      ∃ (B : ℕ) (hB : 0 < B) (hstable : M.PositivePolynomialGridStable r B),
        let E := fun b => M.positivePolynomialDownsetModel (J b) (hJ b) r B hB hstable
        (∀ b, (M.positivePolynomialDownsetModelMultidegree (J b) (hJ b) r B hB hstable).ComplexityLE ((p + C) ^ C)) ∧
        (∀ b, Fintype.card (M.PositivePolynomialDownsetIndex (J b)) ≤ 2 ^ t * d) ∧
        (∀ b c, c ∉ J b →
          (M.positivePolynomialDownsetModelMultidegree (J b) (hJ b) r B hB hstable).filtration.layer (fun i => c i) = ⊥) ∧
        ∃ h : M.filtration.positivePolynomialMultidegree.realification.PolynomialOrbit,
          M.filtration.positivePolynomialMultidegree.realification.polynomialOrbitEval 0 h = 1 ∧
          ∀ (u : D.Space → ℂ) (ell : ℝ≥0), (ell : ℝ) ≤ Real.exp p →
            (letI := D.metricSpace; LipschitzWith ell u) → (∀ x, ‖u x‖ ≤ 1) →
            ∃ N : ℕ, 0 < N ∧ (N : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
              ∃ (A : Fin N → (E false).Niltest (fun _ : σ => 1))
                (B' : Fin N → (E true).Niltest (fun _ : σ => 1)),
                (∀ j, (A j).normBound ≤ 1) ∧ (∀ j, (B' j).normBound ≤ 1) ∧
                (∀ j, (A j).ComplexityLE ((p + C) ^ C)) ∧
                (∀ j, (B' j).ComplexityLE ((p + C) ^ C)) ∧
                (∀ j, (A j).orbit =
                  (M.positivePolynomialDownsetModelMultidegree (J false) (hJ false) r B hB hstable).orbitToOrdinary
                    (M.filtration.positivePolynomialDownsetOrbit (J false) (hJ false) h)) ∧
                (∀ j, (B' j).orbit =
                  (M.positivePolynomialDownsetModelMultidegree (J true) (hJ true) r B hB hstable).orbitToOrdinary
                    (M.filtration.positivePolynomialDownsetOrbit (J true) (hJ true) h)) ∧
                ∀ x, ‖u (QuotientGroup.mk (M.filtration.realification.polynomialOrbitEval x g)) -
                  ∑ j, (A j).eval x * (B' j).eval x‖ ≤ epsilon

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure


namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open Module VectorPolynomial
open scoped BigOperators TensorProduct NNReal

def TwoDownsetCorrelationStatement (s t C : ℕ) : Prop :=
    ∀ {σ Ω L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
      {d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
      (M : D.MultidegreeStructure bound) (J : Bool → Set (σ →₀ ℕ))
      [∀ b, DecidablePred (· ∈ J b)] (hJ : ∀ b, IsLowerSet (J b))
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (p : ℝ), (∑ i, bound i) = t → M.ComplexityLE p →
      (∀ c, c ≠ 0 → c ∉ J false ∪ J true → M.filtration.layer (fun i => c i) = ⊥) →
      ∀ (g : M.filtration.realification.PolynomialOrbit) (u : D.Space → ℂ) (ell : ℝ≥0),
      (ell : ℝ) ≤ Real.exp p → (letI := D.metricSpace; LipschitzWith ell u) →
      (∀ x, ‖u x‖ ≤ 1) →
      ∀ (Q : Finset Ω) (x : Ω → σ → ℤ) (f : Ω → ℂ), Q.Nonempty →
      (∀ z ∈ Q, ‖f z‖ ≤ 1) →
      Real.exp (-p) ≤ ‖finiteCorrelation Q f
        (fun z => u (QuotientGroup.mk (M.filtration.realification.polynomialOrbitEval (x z) g)))‖ →
      letI : ∀ b, TopologicalSpace (ℝ ⊗[ℚ] (M.filtration.positivePolynomialAlgebra ⧸
        restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J b) (hJ b))) :=
        fun _ => moduleTopology ℝ _
      letI : ∀ b, IsTopologicalAddGroup (ℝ ⊗[ℚ] (M.filtration.positivePolynomialAlgebra ⧸
        restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J b) (hJ b))) :=
        fun _ => IsModuleTopology.isTopologicalAddGroup ℝ _
      letI : ∀ b, T2Space (ℝ ⊗[ℚ] (M.filtration.positivePolynomialAlgebra ⧸
        restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J b) (hJ b))) :=
        fun b => realification_moduleTopology_t2 (M.positivePolynomialDownsetFinBasis (J b) (hJ b) p)
      ∃ r : ℝ, p ≤ r ∧ r ≤ (p + C) ^ C ∧
      ∃ (B : ℕ) (hB : 0 < B) (hstable : M.PositivePolynomialGridStable r B),
        let E := fun b => M.positivePolynomialDownsetModel (J b) (hJ b) r B hB hstable
        (∀ b, (M.positivePolynomialDownsetModelMultidegree (J b) (hJ b) r B hB hstable).ComplexityLE ((p + C) ^ C)) ∧
        (∀ b, Fintype.card (M.PositivePolynomialDownsetIndex (J b)) ≤ 2 ^ t * d) ∧
        (∀ b c, c ∉ J b →
          (M.positivePolynomialDownsetModelMultidegree (J b) (hJ b) r B hB hstable).filtration.layer (fun i => c i) = ⊥) ∧
        ∃ h : M.filtration.positivePolynomialMultidegree.realification.PolynomialOrbit,
          M.filtration.positivePolynomialMultidegree.realification.polynomialOrbitEval 0 h = 1 ∧
          ∃ (A : (E false).Niltest (fun _ : σ => 1)) (B' : (E true).Niltest (fun _ : σ => 1)),
            A.normBound ≤ 1 ∧ B'.normBound ≤ 1 ∧
            A.ComplexityLE ((p + C) ^ C) ∧ B'.ComplexityLE ((p + C) ^ C) ∧
            A.orbit = (M.positivePolynomialDownsetModelMultidegree (J false) (hJ false) r B hB hstable).orbitToOrdinary
              (M.filtration.positivePolynomialDownsetOrbit (J false) (hJ false) h) ∧
            B'.orbit = (M.positivePolynomialDownsetModelMultidegree (J true) (hJ true) r B hB hstable).orbitToOrdinary
              (M.filtration.positivePolynomialDownsetOrbit (J true) (hJ true) h) ∧
            Real.exp (-((p + C) ^ C)) ≤ ‖finiteCorrelation Q f (fun z => A.eval (x z) * B'.eval (x z))‖

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure


namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open Module VectorPolynomial
open scoped BigOperators TensorProduct NNReal

def TwoDownsetPrecisionStatement (s t C : ℕ) : Prop :=
    ∀ {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
      {d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
      (M : D.MultidegreeStructure bound) (J : Bool → Set (σ →₀ ℕ))
      [∀ b, DecidablePred (· ∈ J b)] (hJ : ∀ b, IsLowerSet (J b))
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (p : ℝ), (∑ i, bound i) = t → M.ComplexityLE p →
      (∀ c, c ≠ 0 → c ∉ J false ∪ J true → M.filtration.layer (fun i => c i) = ⊥) →
      ∀ g : M.filtration.realification.PolynomialOrbit,
      ∀ epsilon : ℝ, 0 < epsilon →
      let q := p + |Real.log epsilon|
      letI : ∀ b, TopologicalSpace (ℝ ⊗[ℚ] (M.filtration.positivePolynomialAlgebra ⧸
        restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J b) (hJ b))) :=
        fun _ => moduleTopology ℝ _
      letI : ∀ b, IsTopologicalAddGroup (ℝ ⊗[ℚ] (M.filtration.positivePolynomialAlgebra ⧸
        restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J b) (hJ b))) :=
        fun _ => IsModuleTopology.isTopologicalAddGroup ℝ _
      letI : ∀ b, T2Space (ℝ ⊗[ℚ] (M.filtration.positivePolynomialAlgebra ⧸
        restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J b) (hJ b))) :=
        fun b => realification_moduleTopology_t2 (M.positivePolynomialDownsetFinBasis (J b) (hJ b) p)
      ∃ r : ℝ, p ≤ r ∧ r ≤ (q + C) ^ C ∧
      ∃ (B : ℕ) (hB : 0 < B) (hstable : M.PositivePolynomialGridStable r B),
        let E := fun b => M.positivePolynomialDownsetModel (J b) (hJ b) r B hB hstable
        (∀ b, (M.positivePolynomialDownsetModelMultidegree (J b) (hJ b) r B hB hstable).ComplexityLE ((q + C) ^ C)) ∧
        (∀ b, Fintype.card (M.PositivePolynomialDownsetIndex (J b)) ≤ 2 ^ t * d) ∧
        (∀ b c, c ∉ J b →
          (M.positivePolynomialDownsetModelMultidegree (J b) (hJ b) r B hB hstable).filtration.layer (fun i => c i) = ⊥) ∧
        ∃ h : M.filtration.positivePolynomialMultidegree.realification.PolynomialOrbit,
          M.filtration.positivePolynomialMultidegree.realification.polynomialOrbitEval 0 h = 1 ∧
          ∀ (u : D.Space → ℂ) (ell : ℝ≥0), (ell : ℝ) ≤ Real.exp p →
            (letI := D.metricSpace; LipschitzWith ell u) → (∀ x, ‖u x‖ ≤ 1) →
            ∃ N : ℕ, 0 < N ∧ (N : ℝ) ≤ Real.exp ((q + C) ^ C) ∧
              ∃ (A : Fin N → (E false).Niltest (fun _ : σ => 1))
                (B' : Fin N → (E true).Niltest (fun _ : σ => 1)),
                (∀ j, (A j).normBound ≤ 1) ∧ (∀ j, (B' j).normBound ≤ 1) ∧
                (∀ j, (A j).ComplexityLE ((q + C) ^ C)) ∧
                (∀ j, (B' j).ComplexityLE ((q + C) ^ C)) ∧
                (∀ j, (A j).orbit =
                  (M.positivePolynomialDownsetModelMultidegree (J false) (hJ false) r B hB hstable).orbitToOrdinary
                    (M.filtration.positivePolynomialDownsetOrbit (J false) (hJ false) h)) ∧
                (∀ j, (B' j).orbit =
                  (M.positivePolynomialDownsetModelMultidegree (J true) (hJ true) r B hB hstable).orbitToOrdinary
                    (M.filtration.positivePolynomialDownsetOrbit (J true) (hJ true) h)) ∧
                ∀ x, ‖u (QuotientGroup.mk (M.filtration.realification.polynomialOrbitEval x g)) -
                  ∑ j, (A j).eval x * (B' j).eval x‖ ≤ epsilon

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure


namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open Module VectorPolynomial
open scoped BigOperators TensorProduct

theorem exists_two_downset_splitting (s t a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ TwoDownsetSplittingStatement s t a C := by
  obtain ⟨b, _, hsplit⟩ := exists_multidegree_downset_splitting s t a
  let P : Polynomial ℕ := (Polynomial.X + Polynomial.C b) ^ b + 1
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ _ _ d D bound M J _ hJ _ _ _ _ p ht hM hcover g epsilon hepsilon hscale
  classical
  let : ∀ i, TopologicalSpace (ℝ ⊗[ℚ] (M.filtration.positivePolynomialAlgebra ⧸
      restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i))) :=
    fun _ => moduleTopology ℝ _
  let : ∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] (M.filtration.positivePolynomialAlgebra ⧸
      restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i))) :=
    fun _ => IsModuleTopology.isTopologicalAddGroup ℝ _
  let : ∀ i, T2Space (ℝ ⊗[ℚ] (M.filtration.positivePolynomialAlgebra ⧸
      restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i))) :=
    fun i => realification_moduleTopology_t2 (M.positivePolynomialDownsetFinBasis (J i) (hJ i) p)
  have hp : 0 ≤ p := (Nat.cast_nonneg d).trans hM.1.1
  have hcost : (p + b) ^ b + 1 ≤ (p + C) ^ C := by
    simpa [P, Polynomial.eval₂_pow] using hbudget p hp
  have hcost' : (p + b) ^ b ≤ (p + C) ^ C := by linarith only [hcost]
  have hfamily : (Fintype.card Bool : ℝ) ≤ p + 2 := by
    simp only [Fintype.card_bool, Nat.cast_ofNat]
    linarith only [hp]
  have hsupport : ∀ c, c ≠ 0 → (∀ i, c ∉ J i) → M.filtration.layer (fun j => c j) = ⊥ := by
    intro c hc hout
    apply hcover c hc
    rintro (hl | hr)
    · exact hout false hl
    · exact hout true hr
  obtain ⟨r, hpr, hr, B, hB, hstable, hresult⟩ :=
    hsplit (I := Unit) (α := Bool) (σ := σ) (L := L) M J hJ p ht hM hfamily hsupport
      g epsilon hepsilon hscale (by simpa using Real.one_le_exp hp)
  obtain ⟨hE, hdim, h, hh, hresult⟩ := hresult
  obtain ⟨n, hn, hnb, hcount, T, hresult⟩ := hresult
  obtain ⟨hTnorm, hTunit, hT, hTorbit, happrox⟩ := hresult
  let E := fun i => M.positivePolynomialDownsetModel (J i) (hJ i) r B hB hstable
  have hterminal : ∀ i c, c ∉ J i →
      (M.positivePolynomialDownsetModelMultidegree (J i) (hJ i) r B hB hstable).filtration.layer
        (fun j => c j) = ⊥ := by
    intro i c hc
    exact M.filtration.positivePolynomialDownsetQuotient_terminal (J i) (hJ i) c hc
  refine ⟨r, hpr, hr.trans hcost', B, hB, hstable,
    fun i => (hE i).mono _ hcost', hdim, hterminal, h, hh, ?_⟩
  intro u ell hell hu hub
  let coefficients := happrox (fun _ : Unit => u) ell hell (fun _ => hu) (fun _ => hub)
  let coeff := coefficients.choose
  have hcoeff := coefficients.choose_spec.1
  have herr := coefficients.choose_spec.2.2
  have hscalar := scalar_error_le_of_vector_error (I := Unit) (J := ∀ i, Fin (n i))
    (S := σ → ℤ) (epsilon := epsilon)
    (fun _ : Unit => fun x => u (QuotientGroup.mk (M.filtration.realification.polynomialOrbitEval x g)))
    (fun j x => ∏ i, (T i (j i)).eval x) coeff herr ()
  let : Nonempty (∀ i, Fin (n i)) := ⟨fun i => ⟨0, hn i⟩⟩
  let pairSum := exists_bounded_niltest_pair_sum (J := ∀ i, Fin (n i)) (σ := σ)
      (p := (p + b) ^ b) (E false) (E true) (fun _ : σ => 1)
      ((M.positivePolynomialDownsetModelMultidegree (J false) (hJ false) r B hB hstable).orbitToOrdinary
        (M.filtration.positivePolynomialDownsetOrbit (J false) (hJ false) h))
      ((M.positivePolynomialDownsetModelMultidegree (J true) (hJ true) r B hB hstable).orbitToOrdinary
        (M.filtration.positivePolynomialDownsetOrbit (J true) (hJ true) h))
      (fun j => T false (j false)) (fun j => T true (j true)) (fun j => coeff j ())
      (fun j => (hTnorm false (j false)).le) (fun j => (hTnorm true (j true)).le)
      (fun j => hT false (j false)) (fun j => hT true (j true))
      (fun j => hTorbit false (j false)) (fun j => hTorbit true (j true)) (fun j => hcoeff j ())
  let N := pairSum.choose
  have hNpos := pairSum.choose_spec.1
  have hN : N = 2 * Fintype.card (∀ i, Fin (n i)) := pairSum.choose_spec.2.1
  let leftTests := pairSum.choose_spec.2.2
  let A := leftTests.choose
  let rightTests := leftTests.choose_spec
  let B' := rightTests.choose
  have hdata := rightTests.choose_spec
  have hAnorm := hdata.1
  have hBnorm := hdata.2.1
  have hA := hdata.2.2.1
  have hB' := hdata.2.2.2.1
  have hAg := hdata.2.2.2.2.1
  have hBg := hdata.2.2.2.2.2.1
  have heval := hdata.2.2.2.2.2.2
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
  have hNbound : (N : ℝ) ≤ Real.exp ((p + C) ^ C) := by
    rw [hN, Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ ≤ 2 * Real.exp ((p + b) ^ b) := mul_le_mul_of_nonneg_left hcount (by norm_num)
      _ = Real.exp ((p + b) ^ b) * 2 := mul_comm _ _
      _ ≤ Real.exp ((p + b) ^ b) * Real.exp 1 :=
        mul_le_mul_of_nonneg_left htwo (Real.exp_nonneg _)
      _ = Real.exp ((p + b) ^ b + 1) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr hcost
  refine ⟨N, hNpos, hNbound, A, B', hAnorm, hBnorm,
    fun j => (hA j).mono hcost', fun j => (hB' j).mono hcost', hAg, hBg, ?_⟩
  intro x
  rw [heval x]
  convert hscalar x using 1
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.prod_bool, mul_comm ((T true (j true)).eval x) ((T false (j false)).eval x)]

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure


namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open Module VectorPolynomial
open scoped BigOperators TensorProduct NNReal

theorem exists_two_downset_correlation (s t : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ TwoDownsetCorrelationStatement s t C := by
  obtain ⟨b, _, hsplit⟩ := exists_two_downset_splitting s t 1
  let P : Polynomial ℕ := Polynomial.X + (Polynomial.X + Polynomial.C b) ^ b + 1
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro σ Ω L _ _ _ _ d D bound M J _ hJ _ _ _ _ p ht hM hcover g u ell hell hu hub
    Q x f hQ hf hcorr
  let : ∀ i, TopologicalSpace (ℝ ⊗[ℚ] (M.filtration.positivePolynomialAlgebra ⧸
      restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i))) :=
    fun _ => moduleTopology ℝ _
  let : ∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] (M.filtration.positivePolynomialAlgebra ⧸
      restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i))) :=
    fun _ => IsModuleTopology.isTopologicalAddGroup ℝ _
  let : ∀ i, T2Space (ℝ ⊗[ℚ] (M.filtration.positivePolynomialAlgebra ⧸
      restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i))) :=
    fun i => realification_moduleTopology_t2 (M.positivePolynomialDownsetFinBasis (J i) (hJ i) p)
  have hp : 0 ≤ p := (Nat.cast_nonneg d).trans hM.1.1
  have hcost : p + (p + b) ^ b + 1 ≤ (p + C) ^ C := by
    simpa [P, Polynomial.eval₂_pow] using hbudget p hp
  have hcost' : (p + b) ^ b ≤ (p + C) ^ C := by linarith only [hcost, hp]
  have hscale : 1 / Real.exp (-p - 1) ≤ Real.exp ((p + 2) ^ 1) := by
    rw [one_div, ← Real.exp_neg, pow_one]
    exact Real.exp_le_exp.mpr (by linarith only)
  obtain ⟨r, hpr, hr, B, hB, hstable, hresult⟩ :=
    hsplit (σ := σ) (L := L) M J hJ p ht hM hcover g (Real.exp (-p - 1))
      (Real.exp_pos _) hscale
  obtain ⟨hE, hdim, hterminal, h, hh, happrox⟩ := hresult
  classical
  let approximation := happrox u ell hell hu hub
  let N := approximation.choose
  have hNbound := approximation.choose_spec.2.1
  let leftTests := approximation.choose_spec.2.2
  let A := leftTests.choose
  let rightTests := leftTests.choose_spec
  let B' := rightTests.choose
  have props := rightTests.choose_spec
  have hAnorm := props.1
  have hBnorm := props.2.1
  have hA := props.2.2.1
  have hB' := props.2.2.2.1
  have hAg := props.2.2.2.2.1
  have hBg := props.2.2.2.2.2.1
  have herr := props.2.2.2.2.2.2
  have herror : ∀ z ∈ Q, ‖(∑ j, (A j).eval (x z) * (B' j).eval (x z)) -
      u (QuotientGroup.mk (M.filtration.realification.polynomialOrbitEval (x z) g))‖ ≤ Real.exp (-p) / 2 := by
    intro z _
    rw [norm_sub_rev]
    exact (herr (x z)).trans (exp_sub_one_le_half_exp (-p))
  let summand := exists_correlating_summand (J := Fin N) hQ f
    (fun z => u (QuotientGroup.mk (M.filtration.realification.polynomialOrbitEval (x z) g)))
    (fun j z => (A j).eval (x z) * (B' j).eval (x z))
    (Real.exp_pos (-p)) (Real.exp_pos ((p + b) ^ b))
    (by simpa only [Fintype.card_fin] using hNbound) hf herror hcorr
  let j := summand.choose
  have hj := summand.choose_spec
  have hcorrbound : Real.exp (-((p + C) ^ C)) ≤ Real.exp (-p) / (2 * Real.exp ((p + b) ^ b)) := by
    calc
      _ ≤ Real.exp (-(p + (p + b) ^ b) - 1) :=
        Real.exp_le_exp.mpr (by linarith only [hcost])
      _ ≤ Real.exp (-(p + (p + b) ^ b)) / 2 := exp_sub_one_le_half_exp _
      _ = _ := by
        rw [show -(p + (p + b) ^ b) = -p - (p + b) ^ b by ring, Real.exp_sub]
        ring
  exact ⟨r, hpr, hr.trans hcost', B, hB, hstable, fun i => (hE i).mono _ hcost',
    hdim, hterminal, h, hh, A j, B' j, hAnorm j, hBnorm j,
    (hA j).mono hcost', (hB' j).mono hcost', hAg j, hBg j, hcorrbound.trans hj⟩

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure


namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open Module VectorPolynomial
open scoped BigOperators TensorProduct NNReal

theorem exists_two_downset_precision (s t : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ TwoDownsetPrecisionStatement s t C := by
  obtain ⟨b, _, hsplit⟩ := exists_two_downset_splitting s t 1
  let P : Polynomial ℕ := (Polynomial.X + 2 + Polynomial.C b) ^ b
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ _ _ d D bound M J _ hJ _ _ _ _ p ht hM hcover g epsilon hepsilon
  let q := p + |Real.log epsilon|
  let R := q + 2
  let : ∀ i, TopologicalSpace (ℝ ⊗[ℚ] (M.filtration.positivePolynomialAlgebra ⧸
      restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i))) :=
    fun _ => moduleTopology ℝ _
  let : ∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] (M.filtration.positivePolynomialAlgebra ⧸
      restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i))) :=
    fun _ => IsModuleTopology.isTopologicalAddGroup ℝ _
  let : ∀ i, T2Space (ℝ ⊗[ℚ] (M.filtration.positivePolynomialAlgebra ⧸
      restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i))) :=
    fun i => realification_moduleTopology_t2 (M.positivePolynomialDownsetFinBasis (J i) (hJ i) p)
  have hp : 0 ≤ p := (Nat.cast_nonneg d).trans hM.1.1
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpR : p ≤ R := by dsimp [R, q]; linarith only [abs_nonneg (Real.log epsilon)]
  have hcost : (R + b) ^ b ≤ (q + C) ^ C := by
    simpa [P, R, Polynomial.eval₂_pow] using hbudget q hq
  have hscale : 1 / epsilon ≤ Real.exp ((R + 2) ^ 1) := by
    rw [pow_one]
    calc
      1 / epsilon = Real.exp (-Real.log epsilon) := by
        rw [Real.exp_neg, Real.exp_log hepsilon]
        exact one_div epsilon
      _ ≤ Real.exp (R + 2) := by
        apply Real.exp_le_exp.mpr
        dsimp [R, q]
        linarith only [hp, neg_le_abs (Real.log epsilon)]
  obtain ⟨r, hRr, hr, B, hB, hstable, hresult⟩ :=
    hsplit (σ := σ) (L := L) M J hJ R ht (hM.mono M hpR) hcover g epsilon hepsilon hscale
  obtain ⟨hE, hdim, hterminal, h, hh, happrox⟩ := hresult
  refine ⟨r, hpR.trans hRr, hr.trans hcost, B, hB, hstable,
    fun i => (hE i).mono _ hcost, hdim, hterminal, h, hh, ?_⟩
  intro u ell hell hu hub
  obtain ⟨N, hNpos, hNbound, A, B', hAnorm, hBnorm, hA, hB', hAg, hBg, herr⟩ :=
    happrox u ell (hell.trans (Real.exp_le_exp.mpr hpR)) hu hub
  exact ⟨N, hNpos, hNbound.trans (Real.exp_le_exp.mpr hcost), A, B', hAnorm, hBnorm,
    fun j => (hA j).mono hcost, fun j => (hB' j).mono hcost, hAg, hBg, herr⟩

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeDilationDescent
noncomputable section
namespace OAI

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial
open scoped TensorProduct

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

noncomputable def realifiedAdditiveTripleOrbit {τ : Type*} (i : σ) (hi : bound i ≤ 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1) {v : τ → ℕ}
    (q : (F.realification.additiveTripleFiltration i hi c hc).PolynomialOrbit v) :
    (F.additiveTripleFiltration i hi c hc).realification.PolynomialOrbit v :=
  NilpotentLieFiltration.polynomialOrbitOfLog
    (VectorPolynomial.map (F.realifiedAdditiveTripleEquiv i hi c hc).symm.toLinearMap q.log)
    ((F.realification.additiveTripleFiltration i hi c hc).adapted_map
      (F.additiveTripleFiltration i hi c hc).realification
      (F.realifiedAdditiveTripleEquiv i hi c hc).symm.toLinearMap
      (fun n x hx => (F.realifiedAdditiveTripleEquiv_symm_mem_layer i hi c hc n x).mpr hx) v q.adapted)

theorem realifiedAdditiveTripleOrbit_eval {τ : Type*} (i : σ) (hi : bound i ≤ 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1) {v : τ → ℕ}
    (q : (F.realification.additiveTripleFiltration i hi c hc).PolynomialOrbit v) (x : τ → ℤ) :
    F.realifiedAdditiveTripleEquiv i hi c hc
      (((F.additiveTripleFiltration i hi c hc).realification.polynomialOrbitEval v x
        (F.realifiedAdditiveTripleOrbit i hi c hc q)).coord) =
      ((F.realification.additiveTripleFiltration i hi c hc).polynomialOrbitEval v x q).coord := by
  change F.realifiedAdditiveTripleEquiv i hi c hc
    (eval (fun j => (x j : ℚ)) (VectorPolynomial.map
      (F.realifiedAdditiveTripleEquiv i hi c hc).symm.toLinearMap q.log)) = _
  rw [eval_map]
  exact (F.realifiedAdditiveTripleEquiv i hi c hc).apply_symm_apply _

theorem realifiedAdditiveTripleOrbit_zero {τ : Type*} (i : σ) (hi : bound i ≤ 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1) {v : τ → ℕ}
    (q : (F.realification.additiveTripleFiltration i hi c hc).PolynomialOrbit v)
    (hq : (F.realification.additiveTripleFiltration i hi c hc).polynomialOrbitEval v 0 q = 1) :
    (F.additiveTripleFiltration i hi c hc).realification.polynomialOrbitEval v 0
      (F.realifiedAdditiveTripleOrbit i hi c hc q) = 1 := by
  apply NilpotentLieBCHGroup.ext
  apply (F.realifiedAdditiveTripleEquiv i hi c hc).injective
  rw [F.realifiedAdditiveTripleOrbit_eval, hq]
  exact (map_zero _).symm

theorem exists_real_normalized_addition_orbit (i : σ) (hi : bound i ≤ 1)
    (p : F.realification.PolynomialOrbit) (a b : F.realification.Group)
    (hp0 : F.realification.polynomialOrbitEval 0 p = a * b) :
    ∃ g : (F.additiveTripleFiltration i hi (omittedCoordinateWeight i)
        (omittedCoordinateWeight_le_one i)).realification.PolynomialOrbit (fun _ : Option σ => 1),
      (F.additiveTripleFiltration i hi (omittedCoordinateWeight i)
        (omittedCoordinateWeight_le_one i)).realification.polynomialOrbitEval _ 0 g = 1 ∧
      ∀ x : Option σ → ℤ,
        let h := (F.additiveTripleFiltration i hi (omittedCoordinateWeight i)
          (omittedCoordinateWeight_le_one i)).realification.polynomialOrbitEval _ x g
        F.realAdditiveTripleProjection i hi _ (omittedCoordinateWeight_le_one i) 0 h =
          a⁻¹ * F.realification.polynomialOrbitEval
            (Function.update (fun j => x (some j)) i (x (some i) + x none)) p * b⁻¹ ∧
        F.realAdditiveTripleProjection i hi _ (omittedCoordinateWeight_le_one i) 1 h =
          a⁻¹ * F.realification.polynomialOrbitEval (fun j => x (some j)) p * b⁻¹ ∧
        F.realAdditiveTripleProjection i hi _ (omittedCoordinateWeight_le_one i) 2 h =
          a⁻¹ * F.realification.polynomialOrbitEval
            (Function.update (fun j => x (some j)) i (x none)) p * b⁻¹ := by
  obtain ⟨q, hq0, hq⟩ := F.realification.exists_normalizedCoordinateAddition_orbit i hi p a b hp0
  refine ⟨F.realifiedAdditiveTripleOrbit i hi _ (omittedCoordinateWeight_le_one i) q,
    F.realifiedAdditiveTripleOrbit_zero i hi _ (omittedCoordinateWeight_le_one i) q hq0, ?_⟩
  intro x
  dsimp only
  have he (j : Fin 3) := F.realAdditiveTripleProjection_coord i hi _
    (omittedCoordinateWeight_le_one i) j
    ((F.additiveTripleFiltration i hi (omittedCoordinateWeight i)
      (omittedCoordinateWeight_le_one i)).realification.polynomialOrbitEval _ x
      (F.realifiedAdditiveTripleOrbit i hi _ (omittedCoordinateWeight_le_one i) q))
  simp only [F.realifiedAdditiveTripleOrbit_eval, hq x] at he
  exact ⟨NilpotentLieBCHGroup.ext (he 0), NilpotentLieBCHGroup.ext (he 1),
    NilpotentLieBCHGroup.ext (he 2)⟩

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3

namespace RationalFilteredNilmanifold.MultidegreeStructure

open CircleFourier
open scoped TensorProduct

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  {s d r : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound)
  (i : σ) (hi : bound i ≤ 1) (c : σ → ℕ) (hc : ∀ j, c j ≤ 1)
  (E : RationalFilteredNilmanifold (M.filtration.additiveTripleSubalgebra i hi c hc) s r)
  (hEL : E.lattice = M.additiveTripleLattice i hi c hc)

noncomputable def tripleObservable (ε : D.RealGroup) (u : Fin 3 → D.Space → ℂ) (x : E.Space) : ℂ :=
  u 0 (ε • M.tripleSpaceProjection i hi c hc E hEL 0 x) *
    star (u 1 (ε • M.tripleSpaceProjection i hi c hc E hEL 1 x)) *
    star (u 2 (ε • M.tripleSpaceProjection i hi c hc E hEL 2 x))

theorem tripleObservable_mk (ε : D.RealGroup) (u : Fin 3 → D.Space → ℂ) (g : E.RealGroup) :
    M.tripleObservable i hi c hc E hEL ε u (QuotientGroup.mk g) =
      u 0 (QuotientGroup.mk (ε * M.filtration.realAdditiveTripleProjection i hi c hc 0 g)) *
        star (u 1 (QuotientGroup.mk (ε * M.filtration.realAdditiveTripleProjection i hi c hc 1 g))) *
        star (u 2 (QuotientGroup.mk (ε * M.filtration.realAdditiveTripleProjection i hi c hc 2 g))) := rfl

theorem tripleObservable_norm_le (ε : D.RealGroup) (u : Fin 3 → D.Space → ℂ)
    (hu : ∀ j x, ‖u j x‖ ≤ 1) (x : E.Space) :
    ‖M.tripleObservable i hi c hc E hEL ε u x‖ ≤ 1 := by
  simp only [tripleObservable, norm_mul, norm_star]
  have h01 : ‖u 0 (ε • M.tripleSpaceProjection i hi c hc E hEL 0 x)‖ *
      ‖u 1 (ε • M.tripleSpaceProjection i hi c hc E hEL 1 x)‖ ≤ 1 := by
    simpa only [mul_one] using mul_le_mul (hu 0 _) (hu 1 _) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  simpa only [mul_one] using mul_le_mul h01 (hu 2 _) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)

theorem tripleSpaceProjection_top_smul (ε : D.RealGroup) (j : Fin 3) (k : E.RealGroup)
    (hk : k ∈ (M.filtration.additiveTripleFiltration i hi c hc).realification.subgroup s)
    (x : E.Space) :
    ε • M.tripleSpaceProjection i hi c hc E hEL j (k • x) =
      M.filtration.realAdditiveTripleProjection i hi c hc j k •
        (ε • M.tripleSpaceProjection i hi c hc E hEL j x) := by
  have hz := M.filtration.realAdditiveTripleProjection_mem i hi c hc j hk
  rw [M.tripleSpaceProjection_smul, ← mul_smul, ← mul_smul,
    (M.filtration.realification.ordinary.top_commutes _ hz ε).eq]

theorem tripleObservable_component_top (ε : D.RealGroup) (u : D.Space → ℂ)
    (χ : D.RealGroup → CircleFourier.Circle)
    (hu : ∀ z, z ∈ M.filtration.realification.ordinary.subgroup s →
      ∀ x, u (z • x) = character (χ z) * u x)
    (j : Fin 3) (k : E.RealGroup)
    (hk : k ∈ (M.filtration.additiveTripleFiltration i hi c hc).realification.subgroup s)
    (x : E.Space) :
    u (ε • M.tripleSpaceProjection i hi c hc E hEL j (k • x)) =
      character (χ (M.filtration.realAdditiveTripleProjection i hi c hc j k)) *
        u (ε • M.tripleSpaceProjection i hi c hc E hEL j x) := by
  rw [M.tripleSpaceProjection_top_smul i hi c hc E hEL ε j k hk x]
  exact hu _ (M.filtration.realAdditiveTripleProjection_mem i hi c hc j hk) _

theorem tripleObservable_top_invariant
    (ε : D.RealGroup) (u : Fin 3 → D.Space → ℂ) (χ : D.RealGroup → CircleFourier.Circle)
    (hu : ∀ j z, z ∈ M.filtration.realification.ordinary.subgroup s →
      ∀ x, u j (z • x) = character (χ z) * u j x)
    (k : E.RealGroup)
    (hk : k ∈ (M.filtration.additiveTripleFiltration i hi c hc).realification.subgroup s)
    (hphase : χ (M.filtration.realAdditiveTripleProjection i hi c hc 0 k) =
      χ (M.filtration.realAdditiveTripleProjection i hi c hc 1 k) +
        χ (M.filtration.realAdditiveTripleProjection i hi c hc 2 k))
    (x : E.Space) :
    M.tripleObservable i hi c hc E hEL ε u (k • x) =
      M.tripleObservable i hi c hc E hEL ε u x := by
  have hvalue (j : Fin 3) := M.tripleObservable_component_top i hi c hc E hEL ε (u j) χ (hu j) j k hk x
  have hprod := congrArg₂ (fun a b : ℂ => a * b)
    (congrArg₂ (fun a b : ℂ => a * star b) (hvalue 0) (hvalue 1))
    (congrArg star (hvalue 2))
  exact hprod.trans (triple_phase_cancellation
    (fun j => u j (ε • M.tripleSpaceProjection i hi c hc E hEL j x))
    (fun j => χ (M.filtration.realAdditiveTripleProjection i hi c hc j k)) hphase)

end RationalFilteredNilmanifold.MultidegreeStructure
end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open NilpotentLieBCHGroup
open scoped TensorProduct

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  {s d r : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound)

theorem exists_native_addition_orbit (i : σ) (hi : bound i ≤ 1)
    (E : RationalFilteredNilmanifold (M.filtration.additiveTripleSubalgebra i hi
      (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i)) s r)
    (hEF : E.filtration = M.filtration.additiveTripleFiltration i hi
      (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i))
    (g : M.filtration.realification.PolynomialOrbit) (ε γ : D.RealGroup)
    (hγ : γ ∈ D.realLattice) (hfactor : M.filtration.realification.polynomialOrbitEval 0 g = ε * γ) :
    ∃ q : E.filtration.realification.PolynomialOrbit (fun _ : Option σ => 1),
      E.filtration.realification.polynomialOrbitEval _ 0 q = 1 ∧
      ∀ (x : Option σ → ℤ) (j : Fin 3),
        (QuotientGroup.mk (ε * M.filtration.realAdditiveTripleProjection i hi
          (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i) j
          (E.filtration.realification.polynomialOrbitEval _ x q)) : D.Space) =
          QuotientGroup.mk (M.filtration.realification.polynomialOrbitEval (coordinateAdditionInputs i x j) g) := by
  let F := M.filtration.additiveTripleFiltration i hi
    (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i)
  obtain ⟨q, hq0, hq⟩ := M.filtration.exists_real_normalized_addition_orbit i hi g ε γ hfactor
  have hF : F.realification = E.filtration.realification := by rw [hEF]
  let qE := F.realification.orbitEquivOfEq hF (fun _ : Option σ => 1) q
  have hqE (x : Option σ → ℤ) : E.filtration.realification.polynomialOrbitEval _ x qE =
      F.realification.polynomialOrbitEval _ x q := F.realification.orbitEquivOfEq_eval hF _ q x
  have hvalues (x : Option σ → ℤ) (j : Fin 3) :
      M.filtration.realAdditiveTripleProjection i hi _ (omittedCoordinateWeight_le_one i) j
        (F.realification.polynomialOrbitEval _ x q) =
          ε⁻¹ * M.filtration.realification.polynomialOrbitEval (coordinateAdditionInputs i x j) g * γ⁻¹ := by
    fin_cases j
    · exact (hq x).1
    · exact (hq x).2.1
    · exact (hq x).2.2
  refine ⟨qE, (hqE 0).trans hq0, ?_⟩
  intro x j
  rw [hqE, hvalues]
  simp only [← mul_assoc, mul_inv_cancel, one_mul]
  exact QuotientGroup.mk_mul_of_mem _ (D.realLattice.inv_mem hγ)

theorem tripleObservable_of_addition_values (i : σ) (hi : bound i ≤ 1)
    (E : RationalFilteredNilmanifold (M.filtration.additiveTripleSubalgebra i hi
      (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i)) s r)
    (hEL : E.lattice = M.additiveTripleLattice i hi
      (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i))
    (g : M.filtration.realification.PolynomialOrbit) (ε : D.RealGroup)
    (q : E.filtration.realification.PolynomialOrbit (fun _ : Option σ => 1))
    (hvalues : ∀ (x : Option σ → ℤ) (j : Fin 3),
      (QuotientGroup.mk (ε * M.filtration.realAdditiveTripleProjection i hi
        (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i) j
        (E.filtration.realification.polynomialOrbitEval _ x q)) : D.Space) =
        QuotientGroup.mk (M.filtration.realification.polynomialOrbitEval (coordinateAdditionInputs i x j) g))
    (u : Fin 3 → D.Space → ℂ) (x : Option σ → ℤ) :
    M.tripleObservable i hi _ (omittedCoordinateWeight_le_one i) E hEL ε u
      (QuotientGroup.mk (E.filtration.realification.polynomialOrbitEval _ x q)) =
        u 0 (QuotientGroup.mk (M.filtration.realification.polynomialOrbitEval (coordinateAdditionInputs i x 0) g)) *
        star (u 1 (QuotientGroup.mk (M.filtration.realification.polynomialOrbitEval (coordinateAdditionInputs i x 1) g))) *
        star (u 2 (QuotientGroup.mk (M.filtration.realification.polynomialOrbitEval (coordinateAdditionInputs i x 2) g))) := by
  rw [M.tripleObservable_mk, hvalues x 0, hvalues x 1, hvalues x 2]

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

section

namespace Erdos3

open CircleFourier
open scoped TensorProduct BigOperators

theorem real_top_frequency_mul {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (η : L →ₗ[ℚ] ℚ)
    (z w : F.realification.Group) (hz : z ∈ F.realification.subgroup s) :
    ((realifyFunctional η (z * w).coord : ℝ) : CircleFourier.Circle) =
      (realifyFunctional η z.coord : CircleFourier.Circle) +
        (realifyFunctional η w.coord : CircleFourier.Circle) := by
  change ((realifyFunctional η (lieBCH s z.coord w.coord) : ℝ) : CircleFourier.Circle) = _
  rw [lieBCH_eq_add_of_lie_eq_zero F.realification.lowerCentralSeries_eq_bot
    (F.realification.top_layer_central hz w.coord), map_add, AddCircle.coe_add]

theorem MultidegreeLieFiltration.realAdditiveTriple_frequency_phase
    {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
    {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)
    (i : σ) (hi : bound i ≤ 1) (c : σ → ℕ) (hc : ∀ j, c j ≤ 1)
    (htop : F.realification.weightedLayer c s = ⊥) (η : L →ₗ[ℚ] ℚ)
    (g : (F.additiveTripleFiltration i hi c hc).realification.Group)
    (hg : g ∈ (F.additiveTripleFiltration i hi c hc).realification.subgroup s) :
    (realifyFunctional η (F.realAdditiveTripleProjection i hi c hc 0 g).coord : CircleFourier.Circle) =
      (realifyFunctional η (F.realAdditiveTripleProjection i hi c hc 1 g).coord : CircleFourier.Circle) +
        (realifyFunctional η (F.realAdditiveTripleProjection i hi c hc 2 g).coord : CircleFourier.Circle) := by
  apply F.realAdditiveTriple_top_phase i hi c hc htop
    (fun z => (realifyFunctional η z.coord : CircleFourier.Circle)) ?_ g hg
  intro z w hz _
  exact real_top_frequency_mul F.ordinary η z w hz

theorem MultidegreeLieFiltration.realAdditiveTriple_omitted_frequency_phase
    {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
    {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)
    (i : σ) (hi : bound i = 1) (hs : ∑ j, bound j = s) (η : L →ₗ[ℚ] ℚ)
    (g : (F.additiveTripleFiltration i hi.le (omittedCoordinateWeight i)
      (omittedCoordinateWeight_le_one i)).realification.Group)
    (hg : g ∈ (F.additiveTripleFiltration i hi.le (omittedCoordinateWeight i)
      (omittedCoordinateWeight_le_one i)).realification.subgroup s) :
    (realifyFunctional η (F.realAdditiveTripleProjection i hi.le _
      (omittedCoordinateWeight_le_one i) 0 g).coord : CircleFourier.Circle) =
      (realifyFunctional η (F.realAdditiveTripleProjection i hi.le _
        (omittedCoordinateWeight_le_one i) 1 g).coord : CircleFourier.Circle) +
      (realifyFunctional η (F.realAdditiveTripleProjection i hi.le _
        (omittedCoordinateWeight_le_one i) 2 g).coord : CircleFourier.Circle) :=
  F.realAdditiveTriple_frequency_phase i hi.le _ (omittedCoordinateWeight_le_one i)
    (F.realification.omitted_weighted_top i hi hs) η g hg

namespace RationalFilteredNilmanifold.MultidegreeStructure

variable {σ L I : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  [Fintype I] {s d r : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (M : D.MultidegreeStructure bound)

omit [DecidableEq σ] in
theorem unitVertical_top_action (hs : ∑ j, bound j = s)
    {p : ℝ} (V : D.UnitVerticalObservable (M.realSubgroup bound) I p)
    (a : I) (z : D.RealGroup) (hz : z ∈ M.filtration.realification.ordinary.subgroup s)
    (x : D.Space) : V.observable a (z • x) =
      character (realifyFunctional V.frequency z.coord : CircleFourier.Circle) * V.observable a x := by
  have htop : M.realSubgroup bound = M.filtration.realification.ordinary.subgroup s := by
    rw [M.realSubgroup_top, hs]
    change D.filtration.realification.subgroup s = M.filtration.ordinary.realification.subgroup s
    rw [M.ordinary]
  exact V.vertical a z (htop.symm ▸ hz) x

theorem unitVertical_triple_top_invariant (i : σ) (hi : bound i = 1)
    (hs : ∑ j, bound j = s)
    (E : RationalFilteredNilmanifold (M.filtration.additiveTripleSubalgebra i hi.le
      (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i)) s r)
    (hEL : E.lattice = M.additiveTripleLattice i hi.le
      (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i))
    {p : ℝ} (V : D.UnitVerticalObservable (M.realSubgroup bound) I p)
    (ε : D.RealGroup) (a : Fin 3 → I) (k : E.RealGroup)
    (hk : k ∈ (M.filtration.additiveTripleFiltration i hi.le
      (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i)).realification.subgroup s)
    (x : E.Space) :
    M.tripleObservable i hi.le _ (omittedCoordinateWeight_le_one i) E hEL ε
        (fun j => V.observable (a j)) (k • x) =
      M.tripleObservable i hi.le _ (omittedCoordinateWeight_le_one i) E hEL ε
        (fun j => V.observable (a j)) x := by
  apply M.tripleObservable_top_invariant i hi.le _ (omittedCoordinateWeight_le_one i) E hEL
    ε (fun j => V.observable (a j))
    (fun z => (realifyFunctional V.frequency z.coord : CircleFourier.Circle)) ?_ k hk ?_ x
  · intro j z hz y
    exact M.unitVertical_top_action hs V (a j) z hz y
  · exact M.filtration.realAdditiveTriple_omitted_frequency_phase i hi hs V.frequency ⟨k.coord⟩ hk

end RationalFilteredNilmanifold.MultidegreeStructure
end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open Module NilpotentLieBCHGroup
open scoped TensorProduct BigOperators NNReal

variable {σ L I : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  [Fintype I] {s d r n : ℕ} {D : RationalFilteredNilmanifold L (s + 1) d} {bound : σ → ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (M : D.MultidegreeStructure bound) (i : σ) (hi : bound i = 1)
  (hs : ∑ j, bound j = s + 1)

variable (E : RationalFilteredNilmanifold (M.filtration.additiveTripleSubalgebra i hi.le (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i)) (s + 1) r)
  (hEF : E.filtration = M.filtration.additiveTripleFiltration i hi.le
    (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i))
  (hEL : E.lattice = M.additiveTripleLattice i hi.le
    (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i))
  [TopologicalSpace (ℝ ⊗[ℚ] (M.filtration.additiveTripleSubalgebra i hi.le (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i)))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (M.filtration.additiveTripleSubalgebra i hi.le (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i)))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (M.filtration.additiveTripleSubalgebra i hi.le (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i)))] [T2Space (ℝ ⊗[ℚ] (M.filtration.additiveTripleSubalgebra i hi.le (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i)))]

variable (Q : RationalFilteredNilmanifold ((M.filtration.additiveTripleSubalgebra i hi.le (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i)) ⧸ (E.filtration.layerIdeal (s + 1))) s n)
  (hQL : Q.lattice = E.lattice.map (E.filtration.quotientStepHom (E.filtration.layerIdeal (s + 1)) (t := s) le_rfl))
  [TopologicalSpace (ℝ ⊗[ℚ] ((M.filtration.additiveTripleSubalgebra i hi.le (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i)) ⧸ (E.filtration.layerIdeal (s + 1))))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] ((M.filtration.additiveTripleSubalgebra i hi.le (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i)) ⧸ (E.filtration.layerIdeal (s + 1))))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] ((M.filtration.additiveTripleSubalgebra i hi.le (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i)) ⧸ (E.filtration.layerIdeal (s + 1))))] [T2Space (ℝ ⊗[ℚ] ((M.filtration.additiveTripleSubalgebra i hi.le (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i)) ⧸ (E.filtration.layerIdeal (s + 1))))]

include hs hEF hQL

theorem exists_lipschitz_unitVertical_triple_descent
    {H : ℕ} (hH : 1 ≤ H)
    (hentries : ∀ j k, RationalHeightLE (Q.basis.repr (lieQuotientMap (E.filtration.layerIdeal (s + 1)) (E.basis k)) j) H)
    (hstructure : ∀ a b c, RationalHeightLE (lieStructureConstants Q.basis a b c) H)
    {p : ℝ} (V : D.UnitVerticalObservable (M.realSubgroup bound) I p)
    (ε : D.RealGroup) (a : Fin 3 → I) (A : ℝ≥0)
    (hLip : letI := E.metricSpace
      LipschitzWith A (M.tripleObservable i hi.le _ (omittedCoordinateWeight_le_one i)
        E hEL ε (fun j => V.observable (a j)))) :
    letI := Q.metricSpace
    ∃ v : Q.Space → ℂ,
      (∀ g : E.RealGroup, v (QuotientGroup.mk (realificationMap
        (hnil := E.filtration.lowerCentralSeries_eq_bot)
        (hM := Q.filtration.lowerCentralSeries_eq_bot) (lieQuotientMap (E.filtration.layerIdeal (s + 1))) g)) =
          M.tripleObservable i hi.le _ (omittedCoordinateWeight_le_one i)
            E hEL ε (fun j => V.observable (a j)) (QuotientGroup.mk g)) ∧
      LipschitzWith (rationalReconstructionLipschitzBound s r n H A 1) v ∧
      ∀ x, ‖v x‖ ≤ 1 := by
  let : MetricSpace (Q.RealGroup ⧸ Q.lattice.map realificationHom) :=
    realificationQuotientMetricSpace Q.basis Q.lattice Q.grid Q.grid_pos Q.outer_grid
  have hcover : Q.lattice ≤ E.lattice.map (mapOfSteps
      (hL := E.filtration.lowerCentralSeries_eq_bot)
      (hM := Q.filtration.lowerCentralSeries_eq_bot) (lieQuotientMap (E.filtration.layerIdeal (s + 1)))) := by
    rw [hQL]
    exact le_rfl
  have hker : ∀ k ∈ (realificationMap
      (hnil := E.filtration.lowerCentralSeries_eq_bot)
      (hM := Q.filtration.lowerCentralSeries_eq_bot) (lieQuotientMap (E.filtration.layerIdeal (s + 1)))).ker,
      ∀ x : E.RealGroup,
        M.tripleObservable i hi.le _ (omittedCoordinateWeight_le_one i)
          E hEL ε (fun j => V.observable (a j)) (QuotientGroup.mk (k * x)) =
        M.tripleObservable i hi.le _ (omittedCoordinateWeight_le_one i)
          E hEL ε (fun j => V.observable (a j)) (QuotientGroup.mk x) := by
    intro k hk x
    have hkE : k ∈ E.filtration.realification.subgroup (s + 1) :=
      (E.filtration.mem_realQuotientStepHom_ker (E.filtration.layerIdeal (s + 1)) (t := s) le_rfl k).mp hk
    have hkF : k ∈ (M.filtration.additiveTripleFiltration i hi.le
        (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i)).realification.subgroup (s + 1) := by
      rw [← hEF]
      exact hkE
    exact M.unitVertical_triple_top_invariant i hi hs E hEL V ε a k hkF (QuotientGroup.mk x)
  obtain ⟨v, hv, hvlip, hvnorm⟩ := exists_lipschitz_realification_reconstruction
    (hL := E.filtration.lowerCentralSeries_eq_bot) (hM := Q.filtration.lowerCentralSeries_eq_bot)
    E.basis Q.basis (lieQuotientMap (E.filtration.layerIdeal (s + 1))) (lieQuotientMap_surjective (E.filtration.layerIdeal (s + 1))) E.lattice Q.lattice hcover
    E.grid Q.grid H E.grid_pos Q.grid_pos hH E.outer_grid Q.outer_grid hentries hstructure
    (M.tripleObservable i hi.le _ (omittedCoordinateWeight_le_one i)
      E hEL ε (fun j => V.observable (a j))) hker A 1 hLip
    (M.tripleObservable_norm_le i hi.le _ (omittedCoordinateWeight_le_one i)
      E hEL ε (fun j => V.observable (a j)) (fun j x => V.norm (a j) x))
  let vQ : Q.Space → ℂ := v
  refine ⟨vQ, hv, ?_, ?_⟩
  · exact hvlip.weaken (by simp only [Fintype.card_fin, le_refl])
  · intro x
    exact hvnorm x

theorem exists_unitVertical_triple_quotient_niltest {τ : Type*} {w : τ → ℕ}
    (hQF : Q.filtration = E.filtration.quotientTop)
    {H : ℕ} (hH : 1 ≤ H)
    (hentries : ∀ j k, RationalHeightLE (Q.basis.repr (lieQuotientMap (E.filtration.layerIdeal (s + 1)) (E.basis k)) j) H)
    (hstructure : ∀ a b c, RationalHeightLE (lieStructureConstants Q.basis a b c) H)
    {p : ℝ} (V : D.UnitVerticalObservable (M.realSubgroup bound) I p)
    (ε : D.RealGroup) (a : Fin 3 → I) (A : ℝ≥0)
    (hLip : letI := E.metricSpace
      LipschitzWith A (M.tripleObservable i hi.le _ (omittedCoordinateWeight_le_one i)
        E hEL ε (fun j => V.observable (a j))))
    (g : E.filtration.realification.PolynomialOrbit w) :
    ∃ T : Q.Niltest w, T.normBound = 1 ∧
      T.lipBound = rationalReconstructionLipschitzBound s r n H A 1 ∧
      T.orbit = E.topQuotientOrbit Q hQF g ∧
      ∀ x : τ → ℤ, T.eval x =
        M.tripleObservable i hi.le _ (omittedCoordinateWeight_le_one i)
          E hEL ε (fun j => V.observable (a j))
          (QuotientGroup.mk (E.filtration.realification.polynomialOrbitEval w x g)) := by
  obtain ⟨v, hv, hvlip, hvnorm⟩ := M.exists_lipschitz_unitVertical_triple_descent
    i hi hs E hEF hEL Q hQL hH hentries hstructure V ε a A hLip
  let T : Q.Niltest w :=
    { orbit := E.topQuotientOrbit Q hQF g
      observable := v
      normBound := 1
      lipBound := rationalReconstructionLipschitzBound s r n H A 1
      norm_le := hvnorm
      lipschitz := hvlip }
  refine ⟨T, rfl, rfl, rfl, fun x => ?_⟩
  change v (QuotientGroup.mk (Q.filtration.realification.polynomialOrbitEval w x
    (E.topQuotientOrbit Q hQF g))) = _
  rw [E.topQuotientOrbit_eval Q hQF]
  exact hv _

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open CircleFourier
open scoped TensorProduct BigOperators

variable {σ L I : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L] [Fintype I]
  {s d r : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (M : D.MultidegreeStructure bound)

theorem unitVertical_dilation_top_invariant (q : ℤ) (hs : ∑ j, bound j = s)
    (E : RationalFilteredNilmanifold (M.filtration.ordinary.dilationPairSubalgebra (q : ℚ)) s r)
    (hEL : E.lattice = M.dilationPairLattice (q : ℚ))
    {p : ℝ} (V : D.UnitVerticalObservable (M.realSubgroup bound) I p)
    (ε : D.RealGroup) (a₀ : I) (a : Fin (q ^ s).natAbs → I) (k : E.RealGroup)
    (hk : k ∈ (M.filtration.ordinary.dilationPairFiltration (q : ℚ)).realification.subgroup s)
    (x : E.Space) :
    M.dilationObservable (q : ℚ) E hEL (q ^ s) ε (V.observable a₀)
        (fun j => V.observable (a j)) (k • x) =
      M.dilationObservable (q : ℚ) E hEL (q ^ s) ε (V.observable a₀)
        (fun j => V.observable (a j)) x := by
  apply M.dilationObservable_top_invariant (q : ℚ) E hEL (q ^ s) ε
    (V.observable a₀) (fun j => V.observable (a j))
    (fun z => (realifyFunctional V.frequency z.coord : CircleFourier.Circle)) ?_ ?_ k hk ?_ x
  · exact fun z hz y => M.unitVertical_top_action hs V a₀ z hz y
  · exact fun j z hz y => M.unitVertical_top_action hs V (a j) z hz y
  · exact M.filtration.ordinary.realDilationPair_frequency_phase q V.frequency ⟨k.coord⟩ hk

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open NilpotentLieBCHGroup
open scoped TensorProduct BigOperators NNReal

variable {σ L I : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  [Fintype I] {s d r n : ℕ} {D : RationalFilteredNilmanifold L (s + 1) d} {bound : σ → ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (M : D.MultidegreeStructure bound) (q : ℤ) (hs : ∑ j, bound j = s + 1)
  (E : RationalFilteredNilmanifold (M.filtration.ordinary.dilationPairSubalgebra (q : ℚ)) (s + 1) r)
  (hEF : E.filtration = M.filtration.ordinary.dilationPairFiltration (q : ℚ))
  (hEL : E.lattice = M.dilationPairLattice (q : ℚ))
  [TopologicalSpace (ℝ ⊗[ℚ] M.filtration.ordinary.dilationPairSubalgebra (q : ℚ))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] M.filtration.ordinary.dilationPairSubalgebra (q : ℚ))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] M.filtration.ordinary.dilationPairSubalgebra (q : ℚ))]
  [T2Space (ℝ ⊗[ℚ] M.filtration.ordinary.dilationPairSubalgebra (q : ℚ))]
  (Q : RationalFilteredNilmanifold
    ((M.filtration.ordinary.dilationPairSubalgebra (q : ℚ)) ⧸ E.filtration.layerIdeal (s + 1)) s n)
  (hQF : Q.filtration = E.filtration.quotientTop)
  (hQL : Q.lattice = E.lattice.map
    (E.filtration.quotientStepHom (E.filtration.layerIdeal (s + 1)) (t := s) le_rfl))
  [TopologicalSpace (ℝ ⊗[ℚ]
    ((M.filtration.ordinary.dilationPairSubalgebra (q : ℚ)) ⧸ E.filtration.layerIdeal (s + 1)))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ]
    ((M.filtration.ordinary.dilationPairSubalgebra (q : ℚ)) ⧸ E.filtration.layerIdeal (s + 1)))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ]
    ((M.filtration.ordinary.dilationPairSubalgebra (q : ℚ)) ⧸ E.filtration.layerIdeal (s + 1)))]
  [T2Space (ℝ ⊗[ℚ]
    ((M.filtration.ordinary.dilationPairSubalgebra (q : ℚ)) ⧸ E.filtration.layerIdeal (s + 1)))]

include hs hEF hQF hQL

omit [DecidableEq σ] in
theorem exists_unitVertical_dilation_quotient_niltest {τ : Type*} {w : τ → ℕ}
    {H : ℕ} (hH : 1 ≤ H)
    (hentries : ∀ j k, RationalHeightLE
      (Q.basis.repr (lieQuotientMap (E.filtration.layerIdeal (s + 1)) (E.basis k)) j) H)
    (hstructure : ∀ a b c, RationalHeightLE (lieStructureConstants Q.basis a b c) H)
    {p : ℝ} (V : D.UnitVerticalObservable (M.realSubgroup bound) I p)
    (ε : D.RealGroup) (a₀ : I) (a : Fin (q ^ (s + 1)).natAbs → I) (A : ℝ≥0)
    (hLip : letI := E.metricSpace
      LipschitzWith A (M.dilationObservable (q : ℚ) E hEL (q ^ (s + 1)) ε
        (V.observable a₀) (fun j => V.observable (a j))))
    (g : E.filtration.realification.PolynomialOrbit w) :
    ∃ T : Q.Niltest w, T.normBound = 1 ∧
      T.lipBound = rationalReconstructionLipschitzBound s r n H A 1 ∧
      T.orbit = E.topQuotientOrbit Q hQF g ∧
      ∀ x : τ → ℤ, T.eval x =
        M.dilationObservable (q : ℚ) E hEL (q ^ (s + 1)) ε
          (V.observable a₀) (fun j => V.observable (a j))
          (QuotientGroup.mk (E.filtration.realification.polynomialOrbitEval w x g)) := by
  let U : E.Niltest w :=
    { orbit := g
      observable := M.dilationObservable (q : ℚ) E hEL (q ^ (s + 1)) ε
        (V.observable a₀) (fun j => V.observable (a j))
      normBound := 1
      lipBound := A
      norm_le := M.dilationObservable_norm_le (q : ℚ) E hEL (q ^ (s + 1)) ε
        (V.observable a₀) (fun j => V.observable (a j)) (V.norm a₀) (fun j => V.norm (a j))
      lipschitz := hLip }
  have hinv : ∀ k ∈ E.filtration.realification.subgroup (s + 1), ∀ x,
      U.observable (k • x) = U.observable x := by
    intro k hk x
    have hk' : k ∈ (M.filtration.ordinary.dilationPairFiltration (q : ℚ)).realification.subgroup
        (s + 1) := by rw [← hEF]; exact hk
    exact M.unitVertical_dilation_top_invariant q hs E hEL V ε a₀ a k hk' x
  obtain ⟨T, hTo, hTn, hTl, hTe⟩ := E.exists_topInvariant_niltest Q hQF hQL U hinv H hH hentries hstructure
  exact ⟨T, hTn, hTl, hTo, hTe⟩

theorem exists_dilation_niltest_of_data {H : ℕ} (hH : 1 ≤ H)
    (hentries : ∀ j k, RationalHeightLE
      (Q.basis.repr (lieQuotientMap (E.filtration.layerIdeal (s + 1)) (E.basis k)) j) H)
    (hstructure : ∀ a b c, RationalHeightLE (lieStructureConstants Q.basis a b c) H)
    {p : ℝ} (V : D.UnitVerticalObservable (M.realSubgroup bound) I p)
    (g : M.filtration.realification.PolynomialOrbit) (ε γ : D.RealGroup)
    (hγ : γ ∈ D.realLattice) (hfactor : M.filtration.realification.polynomialOrbitEval 0 g = ε * γ)
    (a₀ : I) (a : Fin (q ^ (s + 1)).natAbs → I) (A : ℝ≥0)
    (hLip : letI := E.metricSpace
      LipschitzWith A (M.dilationObservable (q : ℚ) E hEL (q ^ (s + 1)) ε
        (V.observable a₀) (fun j => V.observable (a j)))) :
    ∃ T : Q.Niltest (fun _ : σ => 1), T.normBound = 1 ∧
      T.lipBound = rationalReconstructionLipschitzBound s r n H A 1 ∧
      Q.filtration.realification.polynomialOrbitEval _ 0 T.orbit = 1 ∧
      ∀ x, T.eval x =
        V.observable a₀ (QuotientGroup.mk (M.filtration.realification.polynomialOrbitEval
          (fun i => q * x i) g)) *
        star (signedTensorProduct (q ^ (s + 1)) (fun j => V.observable (a j)
          (QuotientGroup.mk (M.filtration.realification.polynomialOrbitEval x g)))) := by
  obtain ⟨h, hh0, hh⟩ := M.exists_native_dilation_orbit q E hEF g ε γ hγ hfactor
  obtain ⟨T, hTn, hTl, hTo, hTe⟩ := M.exists_unitVertical_dilation_quotient_niltest
    q hs E hEF hEL Q hQF hQL hH hentries hstructure V ε a₀ a A hLip h
  refine ⟨T, hTn, hTl, ?_, ?_⟩
  · rw [hTo, E.topQuotientOrbit_eval Q hQF, hh0, map_one]
  · intro x
    rw [hTe, M.dilationObservable_mk, (hh x).1, (hh x).2]

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.NativeRankQuotientOrbit
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}

noncomputable def basisOfTail (b : Basis (Fin d) ℚ L) (P : Submodule ℚ L) (c : ℕ)
    (hP : P = basisTail b c) : Basis (Fin (finrank ℚ P)) ℚ P := by
  classical
  let a := supportedSubmoduleBasis b P {j | c ≤ j.val} (hP.trans (basisTail_eq_span b c))
  exact a.reindex (Fintype.equivFinOfCardEq (finrank_eq_card_basis a).symm)

theorem basisOfTail_height (b : Basis (Fin d) ℚ L) (P : Submodule ℚ L) (c : ℕ)
    (hP : P = basisTail b c) (i : Fin (finrank ℚ P)) (j : Fin d) :
    RationalHeightLE (b.repr (basisOfTail b P c hP i : L) j) 1 := by
  classical
  unfold basisOfTail
  rw [Basis.reindex_apply, supportedSubmoduleBasis_coe]
  exact basis_repr_height_one b _ j

theorem tail_span_basis_members (b : Basis (Fin d) ℚ L) (P : Submodule ℚ L) (c : ℕ)
    (hP : P = basisTail b c) : P = Submodule.span ℚ (b '' {j | b j ∈ P}) := by
  apply le_antisymm
  · conv_lhs => rw [hP, basisTail_eq_span]
    apply Submodule.span_mono
    rintro x ⟨j, hj, rfl⟩
    exact ⟨j, hP.symm ▸ basis_mem_tail b j hj, rfl⟩
  · exact Submodule.span_le.mpr (by rintro _ ⟨j, hj, rfl⟩; exact hj)

theorem NilpotentLieFiltration.exists_weights_of_tails {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis (Fin d) ℚ L)
    (htail : ∀ i, ∃ c, F.layer i = basisTail b c) :
    ∃ w : Fin d → ℕ, ∀ i, F.layer i = Submodule.span ℚ (b '' {j | i ≤ w j}) := by
  let S : Fin (s + 1) → Set (Fin d) := fun i => {j | b j ∈ F.layer (i.val + 1)}
  have hS : Antitone S := fun _ _ h _ hx => F.antitone (Nat.add_le_add_right h 1) hx
  let w := nestedSupportWeight S
  refine ⟨w, F.layer_eq_span_of_weighted_flag b w (fun j => nestedSupportWeight_le S j) ?_⟩
  intro i
  obtain ⟨c, hc⟩ := htail (i.val + 1)
  rw [tail_span_basis_members b _ c hc]
  apply congrArg (Submodule.span ℚ)
  apply congrArg (fun A : Set (Fin d) => b '' A)
  ext j
  exact mem_nestedSupport_iff S hS i j

end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieFiltration

theorem exists_coordinate_quotient_layer_basis
    {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι]
    (b : Basis ι ℚ L) (I : LieIdeal ℚ L) (S : Set ι) [DecidablePred (· ∈ S)]
    (hI : I.toSubmodule = Submodule.span ℚ (b '' S))
    (P : Submodule ℚ L) (T : Set ι) (hP : P = Submodule.span ℚ (b '' T)) :
    ∃ a : Basis (Fin (finrank ℚ (P.map (lieQuotientMap I).toLinearMap))) ℚ
        (P.map (lieQuotientMap I).toLinearMap),
      ∀ i j, rationalLogHeight ((quotientFinBasis b I S hI).repr (a i : L ⧸ I) j) ≤ 0 := by
  classical
  let q := supportedQuotientBasis b I.toSubmodule S hI
  have hspan : P.map (lieQuotientMap I).toLinearMap =
      Submodule.span ℚ (q '' {i : {i // i ∉ S} | i.val ∈ T}) := by
    rw [hP]
    exact supportedQuotientBasis_map_span b I.toSubmodule S hI T
  let a := supportedSubmoduleBasis q (P.map (lieQuotientMap I).toLinearMap)
    {i : {i // i ∉ S} | i.val ∈ T} hspan
  let e := Fintype.equivFinOfCardEq (finrank_eq_card_basis a).symm
  refine ⟨a.reindex e, ?_⟩
  intro i j
  rw [Basis.reindex_apply, supportedSubmoduleBasis_coe,
    quotientFinBasis, Basis.repr_reindex_apply]
  change rationalLogHeight (q.repr (q (e.symm i).val)
    ((Fintype.equivFin {i // i ∉ S}).symm j)) ≤ 0
  rw [Basis.repr_self, Finsupp.single_apply]
  split_ifs <;> norm_num [rationalLogHeight]

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {L ι κ : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem adaptedSquareBasis_projection_height (e : Basis ι ℚ L) (b : Basis κ ℚ L) (w : κ → ℕ)
    (h : F.layer 2 = Submodule.span ℚ (b '' {i | 2 ≤ w i}))
    {H : ℕ} (hH : 1 ≤ H) (hb : ∀ i j, RationalHeightLE (e.repr (b j) i) H)
    (i : κ ⊕ {i // 2 ≤ w i}) (k : ι) :
    RationalHeightLE (e.repr (F.squareFst (F.adaptedSquareBasis b w h i)) k) H ∧
      RationalHeightLE (e.repr (F.squareSnd (F.adaptedSquareBasis b w h i)) k) H := by
  cases i with
  | inl i =>
    simpa only [squareFst_apply, squareSnd_apply, adaptedSquareBasis_inl] using
      And.intro (hb k i) (hb k i)
  | inr i =>
    constructor
    · simpa only [squareFst_apply, adaptedSquareBasis_inr] using hb k i
    · simp only [squareSnd_apply, adaptedSquareBasis_inr, map_zero, Finsupp.zero_apply]
      exact rationalHeightLE_zero hH

variable [Fintype κ]

theorem squareFinBasis_projection_height (e : Basis ι ℚ L) (b : Basis κ ℚ L) (w : κ → ℕ)
    (h : F.layer 2 = Submodule.span ℚ (b '' {i | 2 ≤ w i}))
    {H : ℕ} (hH : 1 ≤ H) (hb : ∀ i j, RationalHeightLE (e.repr (b j) i) H)
    (i : Fin (Fintype.card (κ ⊕ {i // 2 ≤ w i}))) (k : ι) :
    RationalHeightLE (e.repr (F.squareFst (F.squareFinBasis b w h i)) k) H ∧
      RationalHeightLE (e.repr (F.squareSnd (F.squareFinBasis b w h i)) k) H := by
  simp only [squareFinBasis, Basis.reindex_apply]
  exact F.adaptedSquareBasis_projection_height e b w h hH hb _ k

theorem quotientFinBasis_projection_height (b : Basis κ ℚ L) (I : LieIdeal ℚ L)
    (S : Set κ) [DecidablePred (· ∈ S)]
    (hspan : I.toSubmodule = Submodule.span ℚ (b '' S))
    (i : κ) (j : Fin (Fintype.card {i // i ∉ S})) :
    RationalHeightLE ((quotientFinBasis b I S hspan).repr (lieQuotientMap I (b i)) j) 1 := by
  rw [quotientFinBasis, Basis.repr_reindex_apply]
  exact supportedQuotientBasis_projection_height b I S hspan i _

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.RationalFilteredNilmanifold.DegreeRankStructure

open Module

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d r : ℕ}
  {D : RationalFilteredNilmanifold L s d} (R : D.DegreeRankStructure r)

theorem rankFlag_span_height {H : ℕ}
    (hR : ∀ i j a k, RationalHeightLE (D.basis.repr (R.basis i j a : L) k) H)
    (n : Fin ((s + 1) * (s + 1) + 1)) :
    Submodule.span ℚ ({x : L | ∀ k, RationalHeightLE (D.basis.repr x k) H} ∩
      (R.filtration.rankFlag n.val : Set L)) = R.filtration.rankFlag n.val := by
  by_cases hn : n.val < (s + 1) * (s + 1)
  · obtain ⟨hi, hj⟩ := DegreeRankLieFiltration.rankFlag_decode_lt hn
    let i : Fin (s + 1) := ⟨n.val / (s + 1), by omega⟩
    let j : Fin (s + 1) := ⟨n.val % (s + 1), by omega⟩
    exact span_inter_eq_of_spanning_family _ (R.basis i j) (R.basis i j).span_eq _
      (fun a => hR i j a)
  · have heq : n.val = (s + 1) * (s + 1) := by omega
    rw [heq, R.filtration.rankFlag_terminal]
    exact le_antisymm (Submodule.span_le.mpr (fun _ hx => hx.2)) bot_le

theorem exists_bounded_rank_adapted_basis {H : ℕ}
    (hR : ∀ i j a k, RationalHeightLE (D.basis.repr (R.basis i j a : L) k) H) :
    ∃ b : Basis (Fin (finrank ℚ L)) ℚ L,
      IsCentralLieBasis b ∧ (∀ a k, RationalHeightLE (D.basis.repr (b a) k) H) ∧
      ∀ i j, ∃ c ≤ finrank ℚ L, R.filtration.layer i j = basisTail b c := by
  let := D.basis.finiteDimensional_of_finite
  let N := (s + 1) * (s + 1)
  let S : Set L := {x | ∀ k, RationalHeightLE (D.basis.repr x k) H}
  let P : Fin (N + 1) → Submodule ℚ L := fun n => R.filtration.rankFlag n.val
  have hP : Antitone P := fun _ _ h => R.filtration.rankFlag_antitone h
  have hspan : ∀ n, Submodule.span ℚ (S ∩ (P n : Set L)) = P n := R.rankFlag_span_height hR
  have hS : Submodule.span ℚ S = ⊤ := by
    apply top_unique
    calc
      ⊤ = P 0 := R.filtration.rankFlag_zero.symm
      _ = Submodule.span ℚ (S ∩ (P 0 : Set L)) := (hspan 0).symm
      _ ≤ Submodule.span ℚ S := Submodule.span_mono Set.inter_subset_left
  obtain ⟨b, w, hw, _, hb, hflag⟩ := exists_sorted_flag_basis_from_spanning_set P hP S hS hspan
  have hcentral : IsCentralLieBasis b := centralLieBasis_of_finite_flag R.filtration.rankFlag b w
    R.filtration.rankFlag_zero R.filtration.rankFlag_terminal
    (fun _ {_ _} hy => R.filtration.rankFlag_lie_mem hy) hw hflag
  refine ⟨b, hcentral, hb, ?_⟩
  intro i j
  obtain ⟨k, hk⟩ := R.filtration.layer_eq_rankFlag i j
  exact ⟨weightCut w k.val, weightCut_le w k.val,
    hk.trans ((hflag k).trans (span_weight_gt_eq_basisTail b w hw k.val))⟩

end Erdos3.RationalFilteredNilmanifold.DegreeRankStructure

end

section

namespace Erdos3.RationalFilteredNilmanifold.DegreeRankStructure

open Module

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d r : ℕ}
  {D : RationalFilteredNilmanifold L s d} (R : D.DegreeRankStructure r)

theorem exists_controlled_rank_adapted_basis {p : ℝ} (hp : 0 ≤ p) (hR : R.ComplexityLE p) :
    ∃ (b : Basis (Fin (finrank ℚ L)) ℚ L) (N : ℕ),
      IsCentralLieBasis b ∧
      (∀ i j, ∃ c ≤ finrank ℚ L, R.filtration.layer i j = basisTail b c) ∧
      (∀ j i, rationalLogHeight (D.basis.repr (b j) i) ≤ p + 1) ∧
      (∀ i j, rationalLogHeight (b.repr (D.basis i) j) ≤ (p + 3) ^ 5) ∧
      (∀ i j k, rationalLogHeight (lieStructureConstants b i j k) ≤ (p + 3) ^ 11) ∧
      0 < N ∧ (N : ℝ) ≤ Real.exp ((p + 3) ^ 9) ∧
      scaledIntegerGrid N ⊆ bchSubgroupCoordinates b D.lattice ∧
      bchSubgroupCoordinates b D.lattice ⊆ denominatorGrid N := by
  let := D.basis.finiteDimensional_of_finite
  let H := ⌈Real.exp p⌉₊
  have hH : 1 ≤ H := one_le_ceil_exp p
  have hHp : (H : ℝ) ≤ Real.exp (p + 1) := ceil_exp_le_exp_add_one hp
  have hp1 : 0 ≤ p + 1 := by linarith
  have hd : (d : ℝ) ≤ p + 1 := hR.1.1.trans (by linarith)
  have hr : (finrank ℚ L : ℝ) ≤ p + 1 := by
    simpa only [finrank_eq_card_basis D.basis, Fintype.card_fin] using hd
  have hgrid : (D.grid : ℝ) ≤ Real.exp (p + 1) :=
    hR.1.2.1.trans (Real.exp_le_exp.mpr (by linarith))
  obtain ⟨b, hcentral, hb, htail⟩ := R.exists_bounded_rank_adapted_basis
    (fun i j a k => rationalHeightLE_ceil_exp (hR.2 i j a k))
  obtain ⟨N, hN, hNb, hin, hout⟩ := exists_basis_change_grid_exp_bound D.basis b D.lattice
    hH D.grid_pos hb D.inner_grid D.outer_grid hp1
    (by simpa only [Fintype.card_fin] using hd)
    (by simpa only [Fintype.card_fin] using hr) hHp hgrid
  have hInv := inverse_basis_entries_height D.basis b hH hb
  have hStructure := basis_change_structure_height D.basis b hH hb
    (fun i j k => rationalHeightLE_ceil_exp (hR.1.2.2.1 i j k))
  have hSolveBudget := rationalSolveHeight_le_budget (finrank ℚ L) H hp1 hr hHp
  have hStructureBudget := rationalLieStructureHeight_inverse_budget d (finrank ℚ L) H hp1 hd hr hHp
  have hshift : p + 1 + 2 = p + 3 := by ring
  refine ⟨b, N, hcentral, htail, ?_, ?_, ?_, hN, ?_, hin, hout⟩
  · exact fun j i => rationalLogHeight_le_of_height (hb j i) hHp
  · intro i j
    apply rationalLogHeight_le_of_height (hInv i j)
    simpa only [Fintype.card_fin, hshift] using hSolveBudget
  · intro i j k
    apply rationalLogHeight_le_of_height (hStructure i j k)
    simpa only [Fintype.card_fin, hshift] using hStructureBudget
  · simpa only [hshift] using hNb

end Erdos3.RationalFilteredNilmanifold.DegreeRankStructure

end

section

namespace Erdos3.RationalFilteredNilmanifold.DegreeRankStructure

open Module

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d r : ℕ}
  {D : RationalFilteredNilmanifold L s d}

structure AdaptedData (R : D.DegreeRankStructure r) extends D.AdaptedModelData where
  central : IsCentralLieBasis basis
  rank_layers : ∀ i j, ∃ c ≤ finrank ℚ L, R.filtration.layer i j = basisTail basis c

namespace AdaptedData

variable {R : D.DegreeRankStructure r} (F : R.AdaptedData)

noncomputable def model : RationalFilteredNilmanifold L s (finrank ℚ L) := F.toAdaptedModelData.model

noncomputable def rank : F.model.DegreeRankStructure r where
  filtration := R.filtration
  associated := R.associated
  basis i j := basisOfTail F.basis _ (Classical.choose (F.rank_layers i.val j.val))
    (Classical.choose_spec (F.rank_layers i.val j.val)).2

theorem rank_filtration : F.rank.filtration = R.filtration := rfl

theorem rank_realSubgroup (i j : ℕ) : F.rank.realSubgroup i j = R.realSubgroup i j := rfl

theorem model_geometry_of_bounds {p : ℝ} (hp : 0 ≤ p) (hd : (finrank ℚ L : ℝ) ≤ p)
    (hgrid : (F.grid : ℝ) ≤ Real.exp p)
    (hc : ∀ i j k, rationalLogHeight (lieStructureConstants F.basis i j k) ≤ p) :
    F.model.GeometryComplexityLE p :=
  D.filtration.ofAdaptedBasis_geometry F.basis F.weight F.layers D.lattice F.grid F.grid_pos
    F.inner F.outer hp hd hgrid hc

theorem rank_complexity {p : ℝ} (hp : 0 ≤ p) (hF : F.model.GeometryComplexityLE p) :
    F.rank.ComplexityLE p := by
  refine ⟨hF, ?_⟩
  intro i j a k
  apply rationalLogHeight_le_of_height
    (basisOfTail_height F.basis _ (Classical.choose (F.rank_layers i.val j.val))
      (Classical.choose_spec (F.rank_layers i.val j.val)).2 a k)
  simpa only [Nat.cast_one] using Real.one_le_exp hp

end AdaptedData

theorem exists_rank_adapted_data (R : D.DegreeRankStructure r) {p : ℝ}
    (hp : 0 ≤ p) (hR : R.ComplexityLE p) :
    ∃ F : R.AdaptedData, F.rank.ComplexityLE ((p + 3) ^ 11) ∧
      (∀ i j, rationalLogHeight (D.basis.repr (F.basis i) j) ≤ p + 1) ∧
      ∀ j i, rationalLogHeight (F.basis.repr (D.basis j) i) ≤ (p + 3) ^ 5 := by
  obtain ⟨b, N, hcentral, htail, hb, hinv, hc, hN, hNb, hin, hout⟩ :=
    R.exists_controlled_rank_adapted_basis hp hR
  have hOrd : ∀ i, ∃ c, D.filtration.layer i = basisTail b c := by
    intro i
    obtain ⟨c, _, h⟩ := htail i 0
    refine ⟨c, ?_⟩
    rw [← R.associated]
    exact h
  obtain ⟨w, hw⟩ := D.filtration.exists_weights_of_tails b hOrd
  let F : R.AdaptedData := {
    basis := b
    weight := w
    layers := hw
    grid := N
    grid_pos := hN
    inner := hin
    outer := hout
    central := hcentral
    rank_layers := htail
  }
  have hp1 : 1 ≤ p + 3 := by linarith
  have hpow : p ≤ (p + 3) ^ 11 := by
    calc
      p ≤ p + 3 := by linarith
      _ = (p + 3) ^ 1 := (pow_one _).symm
      _ ≤ (p + 3) ^ 11 := pow_le_pow_right₀ hp1 (by decide)
  have hdim : (finrank ℚ L : ℝ) ≤ (p + 3) ^ 11 := by
    simpa only [finrank_eq_card_basis D.basis, Fintype.card_fin] using hR.1.1.trans hpow
  have hgeom : F.model.GeometryComplexityLE ((p + 3) ^ 11) :=
    F.model_geometry_of_bounds (by positivity) hdim
      (hNb.trans (Real.exp_le_exp.mpr (pow_le_pow_right₀ hp1 (by decide : 9 ≤ 11)))) hc
  exact ⟨F, F.rank_complexity (by positivity) hgeom, hb, hinv⟩

end Erdos3.RationalFilteredNilmanifold.DegreeRankStructure

end

section

namespace Erdos3

namespace RationalFilteredNilmanifold.DegreeRankStructure.AdaptedData

open Module NilpotentLieFiltration

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r d : ℕ}
  {D : RationalFilteredNilmanifold L s d} {R : D.DegreeRankStructure (r + 1)}
  (F : R.AdaptedData)

theorem exists_lower_rank_quotient {p : ℝ} (hp : 0 ≤ p) (hF : F.model.GeometryComplexityLE p) :
    let I := R.filtration.layerIdeal s (r + 1)
    let hI : D.filtration.layer (s + 1) ≤ I.toSubmodule := by rw [D.filtration.terminal]; exact bot_le
    ∃ n : ℕ, n ≤ finrank ℚ L ∧
      ∃ Q : RationalFilteredNilmanifold (L ⧸ I) s n,
        ∃ U : Q.DegreeRankStructure r,
          U.filtration = R.filtration.quotientRank r (Nat.le_of_succ_le R.filtration.rank_le_degree) ∧
          Q.filtration = D.filtration.quotientLie I hI ∧
          Q.lattice = D.lattice.map (D.filtration.quotientStepHom I hI) ∧
          U.ComplexityLE p ∧
          (∀ i j, rationalLogHeight (Q.basis.repr (lieQuotientMap I (F.basis i)) j) ≤ 0) ∧
          ∀ j, ∃ k, ∀ x : L, Q.basis.repr (lieQuotientMap I x) j = F.basis.repr x k := by
  intro I hI
  classical
  let S : Set (Fin (finrank ℚ L)) := {i | F.basis i ∈ I}
  have hspan : I.toSubmodule = Submodule.span ℚ (F.basis '' S) := by
    obtain ⟨c, _, hc⟩ := F.rank_layers s (r + 1)
    exact tail_span_basis_members F.basis _ c hc
  let Q := D.filtration.coordinateQuotientModel F.basis F.weight F.layers I hI S hspan
    D.lattice F.grid F.grid_pos F.inner F.outer
  let G := R.filtration.quotientRank r (Nat.le_of_succ_le R.filtration.rank_le_degree)
  have hG : G.associatedDegree = Q.filtration := by
    apply NilpotentLieFiltration.eq_of_layer_eq
    funext j
    change (R.filtration.layer j 0).map (lieQuotientMap I).toLinearMap =
      (D.filtration.layer j).map (lieQuotientMap I).toLinearMap
    exact congrArg (fun P : Submodule ℚ L => P.map (lieQuotientMap I).toLinearMap)
      (congrArg (fun H : NilpotentLieFiltration L s => H.layer j) R.associated)
  have hbase (i j : Fin (s + 1)) :
      ∃ b : Basis (Fin (finrank ℚ (G.layer i.val j.val))) ℚ (G.layer i.val j.val),
        ∀ a k, rationalLogHeight (Q.basis.repr (b a : L ⧸ I) k) ≤ 0 := by
    obtain ⟨c, _, hc⟩ := F.rank_layers i.val j.val
    exact exists_coordinate_quotient_layer_basis F.basis I S hspan (R.filtration.layer i.val j.val)
      {k | c ≤ k.val} (hc.trans (basisTail_eq_span F.basis c))
  choose b hb using hbase
  let U : Q.DegreeRankStructure r := ⟨G, hG, b⟩
  have hQ : Q.GeometryComplexityLE p :=
    D.filtration.coordinateQuotientModel_geometry F.basis F.weight F.layers I hI S hspan
      D.lattice F.grid F.grid_pos F.inner F.outer hp
      (by simpa only [Fintype.card_fin] using hF.1) hF.2.1 hF.2.2.1
  refine ⟨_, ?_, Q, U, rfl, rfl, rfl, ⟨hQ, ?_⟩, ?_, ?_⟩
  · simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun i : Fin (finrank ℚ L) => i ∉ S)
  · intro i j a k
    exact (hb i j a k).trans hp
  · intro i j
    exact rationalLogHeight_le_of_height
      (quotientFinBasis_projection_height F.basis I S hspan i j) (by norm_num)

  · intro j
    exact ⟨((Fintype.equivFin {i // i ∉ S}).symm j).val,
      fun x => quotientFinBasis_repr_mk F.basis I S hspan x j⟩

end RationalFilteredNilmanifold.DegreeRankStructure.AdaptedData
end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold.DegreeRankStructure

open Module NilpotentLieFiltration

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r d : ℕ}
  {D : RationalFilteredNilmanifold L s d} (R : D.DegreeRankStructure (r + 1))

theorem terminal_le_topRankIdeal :
    D.filtration.layer (s + 1) ≤ (R.filtration.layerIdeal s (r + 1)).toSubmodule := by
  rw [D.filtration.terminal]
  exact bot_le

theorem exists_controlled_lower_rank_quotient {p : ℝ} (hp : 0 ≤ p) (hR : R.ComplexityLE p) :
    let I := R.filtration.layerIdeal s (r + 1)
    ∃ n : ℕ, n ≤ d ∧
      ∃ Q : RationalFilteredNilmanifold (L ⧸ I) s n,
        ∃ U : Q.DegreeRankStructure r,
          U.filtration = R.filtration.quotientRank r (Nat.le_of_succ_le R.filtration.rank_le_degree) ∧
          Q.filtration = D.filtration.quotientLie I R.terminal_le_topRankIdeal ∧
          Q.lattice = D.lattice.map (D.filtration.quotientStepHom I R.terminal_le_topRankIdeal) ∧
          U.ComplexityLE ((p + 3) ^ 11) ∧
          ∀ i j, rationalLogHeight (Q.basis.repr (lieQuotientMap I (D.basis i)) j) ≤ (p + 3) ^ 5 := by
  intro I
  obtain ⟨F, hF, _, hinv⟩ := R.exists_rank_adapted_data hp hR
  obtain ⟨n, hn, Q, U, hU, hQF, hQL, hUc, _, hcoord⟩ :=
    F.exists_lower_rank_quotient (by positivity : 0 ≤ (p + 3) ^ 11) hF.1
  have hdim : finrank ℚ L = d := by
    simpa only [Fintype.card_fin] using finrank_eq_card_basis D.basis
  refine ⟨n, hdim ▸ hn, Q, U, hU, hQF, hQL, hUc, ?_⟩
  intro i j
  obtain ⟨k, hk⟩ := hcoord j
  rw [hk]
  exact hinv i k

end Erdos3.RationalFilteredNilmanifold.DegreeRankStructure

end

section

namespace Erdos3.RationalFilteredNilmanifold.DegreeRankStructure

open NilpotentLieBCHGroup
open scoped TensorProduct

variable {L σ : Type*} [LieRing L] [LieAlgebra ℚ L] {s r d n : ℕ}
  {D : RationalFilteredNilmanifold L s d} (R : D.DegreeRankStructure (r + 1))
  (Q : RationalFilteredNilmanifold (L ⧸ R.filtration.layerIdeal s (r + 1)) s n)
  (hQ : Q.filtration = D.filtration.quotientLie
    (R.filtration.layerIdeal s (r + 1)) R.terminal_le_topRankIdeal) {w : σ → ℕ}

noncomputable def rankQuotientOrbit (g : D.filtration.realification.PolynomialOrbit w) :
    Q.filtration.realification.PolynomialOrbit w :=
  let q := D.filtration.realQuotientPolynomialOrbit
    (R.filtration.layerIdeal s (r + 1)) R.terminal_le_topRankIdeal g
  NilpotentLieFiltration.polynomialOrbitOfLog q.log (by rw [hQ]; exact q.adapted)

theorem rankQuotientOrbit_eval (g : D.filtration.realification.PolynomialOrbit w) (x : σ → ℤ) :
    Q.filtration.realification.polynomialOrbitEval w x (R.rankQuotientOrbit Q hQ g) =
      realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := Q.filtration.lowerCentralSeries_eq_bot)
        (lieQuotientMap (R.filtration.layerIdeal s (r + 1)))
        (D.filtration.realification.polynomialOrbitEval w x g) :=
  D.filtration.realQuotientPolynomialOrbit_eval
    (R.filtration.layerIdeal s (r + 1)) R.terminal_le_topRankIdeal g x

end Erdos3.RationalFilteredNilmanifold.DegreeRankStructure

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.TotalDegreeNiltestSplitting
noncomputable section
namespace OAI

section

namespace Erdos3

open Module VectorPolynomial RationalFilteredNilmanifold
open RationalFilteredNilmanifold.MultidegreeStructure
open scoped TensorProduct BigOperators NNReal

theorem exists_totalDegree_niltest_splitting (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} {D : RationalFilteredNilmanifold L s d} {p : ℝ}
      (T : D.Niltest (fun _ : Fin 2 => 1)), T.ComplexityLE p → T.normBound ≤ 1 →
      ∀ epsilon : ℝ, 0 < epsilon → 1 / epsilon ≤ Real.exp ((p + 2) ^ a) →
      Nonempty (NativeTwoVariableSplit s d ((p + C) ^ C) epsilon T.eval) := by
  obtain ⟨C, hC, hsplit⟩ := exists_two_downset_splitting s (2 * s) a
  refine ⟨C, hC, ?_⟩
  intro L _ _ _ _ _ _ d D p T hT hnorm epsilon hepsilon hscale
  classical
  let M := D.totalDegreeMultidegree (Fin 2) hT.1
  let J := totalDegreeSplitDownset s
  have hJ : ∀ b, IsLowerSet (J b) := totalDegreeSplitDownset_lower s
  let K := fun b => M.filtration.positivePolynomialAlgebra ⧸
    restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J b) (hJ b)
  let : ∀ b, TopologicalSpace (ℝ ⊗[ℚ] K b) := fun _ => moduleTopology ℝ _
  let : ∀ b, IsTopologicalAddGroup (ℝ ⊗[ℚ] K b) :=
    fun _ => IsModuleTopology.isTopologicalAddGroup ℝ _
  let : ∀ b, T2Space (ℝ ⊗[ℚ] K b) :=
    fun b => realification_moduleTopology_t2 (M.positivePolynomialDownsetFinBasis (J b) (hJ b) p)
  let g := D.filtration.realTotalDegreeOrbit T.orbit
  have hsum : (∑ _ : Fin 2, s) = 2 * s := by simp
  have hM : M.ComplexityLE p := D.totalDegreeMultidegree_complexity (Fin 2) hT.1
  have hcover : ∀ c, c ≠ 0 → c ∉ J false ∪ J true →
      M.filtration.layer (fun i => c i) = ⊥ :=
    fun c _ hc => totalDegreeSplitDownset_terminal D.filtration c hc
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
  have hzero (b : Bool) (v : Fin 2 → ℕ) (hv : ¬v ≤ totalDegreeSplitBound s b) :
      (F b).filtration.layer v = ⊥ := by
    let c : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm v
    exact hterminal b c hv
  let R := fun b => (F b).restrictBound (totalDegreeSplitBound s b)
    (totalDegreeSplitBound_le s b) (hzero b)
  let tests : ∀ b, Fin N → (E b).Niltest (fun _ : Fin 2 => 1) :=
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
    complexity := fun b => (F b).restrictBound_complexity (totalDegreeSplitBound s b)
      (totalDegreeSplitBound_le s b) (hzero b) (hE b)
    dimension_bound := hdim
    orbit := fun b => (F b).filtration.restrictBoundRealOrbit (totalDegreeSplitBound s b)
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
        ((D.filtration.totalDegreeMultifiltration (Fin 2)).realification.polynomialOrbitEval x
          (D.filtration.realTotalDegreeOrbit T.orbit))) = _
      rw [D.filtration.realTotalDegreeOrbit_eval]
      rfl
    simpa only [heval] using herr x

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.NativeTripleObservableMetric
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

theorem lipschitz_three_conjugates_of_bounds {X : Type*} [PseudoMetricSpace X]
    (f : Fin 3 → X → ℂ) {K : ℝ≥0} (hf : ∀ j, LipschitzWith K (f j))
    (hbound : ∀ j x, ‖f j x‖ ≤ 1) :
    LipschitzWith (3 * K) (fun x => f 0 x * star (f 1 x) * star (f 2 x)) := by
  have h01 := lipschitz_mul_star_of_bounds (f 0) (f 1)
    (Bf := 1) (Bg := 1) (hf 0) (hf 1) (hbound 0) (hbound 1)
  have hb01 (x : X) : ‖f 0 x * star (f 1 x)‖ ≤ 1 := by
    simpa only [norm_mul, norm_star, mul_one] using
      mul_le_mul (hbound 0 x) (hbound 1 x) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  have h := lipschitz_mul_star_of_bounds (fun x => f 0 x * star (f 1 x)) (f 2)
    (Bf := 1) (Bg := 1) h01 (hf 2) hb01 (hbound 2)
  convert h using 1
  ring

namespace RationalFilteredNilmanifold.MultidegreeStructure

open scoped TensorProduct

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  {s d r : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (M : D.MultidegreeStructure bound)

theorem tripleObservable_lipschitz (i : σ) (hi : bound i ≤ 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1)
    (E : RationalFilteredNilmanifold (M.filtration.additiveTripleSubalgebra i hi c hc) s r)
    (hEL : E.lattice = M.additiveTripleLattice i hi c hc)
    [TopologicalSpace (ℝ ⊗[ℚ] M.filtration.additiveTripleSubalgebra i hi c hc)]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] M.filtration.additiveTripleSubalgebra i hi c hc)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] M.filtration.additiveTripleSubalgebra i hi c hc)]
    [T2Space (ℝ ⊗[ℚ] M.filtration.additiveTripleSubalgebra i hi c hc)]
    {p : ℝ} (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p) (hE : E.GeometryComplexityLE p)
    (hheight : ∀ j a k, rationalLogHeight
      (D.basis.repr (M.filtration.additiveTripleProjection i hi c hc j (E.basis a)) k) ≤ p)
    (ε : D.RealGroup) (u : Fin 3 → D.Space → ℂ) (K A : ℝ≥0)
    (hu : ∀ j x, ‖u j x‖ ≤ 1)
    (hLip : letI := D.metricSpace; ∀ j, LipschitzWith K (u j))
    (hε : letI := D.metricSpace; LipschitzWith A (fun x : D.Space => ε • x)) :
    letI := E.metricSpace
    LipschitzWith (3 * (K * (A * ⟨Real.exp ((p + 3) ^ 2), (Real.exp_pos _).le⟩)))
      (M.tripleObservable i hi c hc E hEL ε u) := by
  let := E.metricSpace
  let := D.metricSpace
  apply lipschitz_three_conjugates_of_bounds
    (fun j x => u j (ε • M.tripleSpaceProjection i hi c hc E hEL j x))
  · intro j
    exact (hLip j).comp (hε.comp
      (M.tripleSpaceProjection_lipschitz i hi c hc E hEL j hp hD hE (hheight j)))
  · exact fun j x => hu j _

end RationalFilteredNilmanifold.MultidegreeStructure
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.RankAdaptedNiltest
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.AdaptedModelData

open Module CircleFourier
open scoped TensorProduct NNReal

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} (F : D.AdaptedModelData) (H : ℕ)
  (hH : ∀ i j, RationalHeightLE (D.basis.repr (F.basis i) j) H) {w : σ → ℕ}

noncomputable def rebaseNiltest (T : D.Niltest w) : F.model.Niltest w where
  orbit := T.orbit
  observable := T.observable
  normBound := T.normBound
  lipBound := T.lipBound * coordinateLipschitzBound d (finrank ℚ L) H
  norm_le := T.norm_le
  lipschitz := by
    let := F.model.metricSpace
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hT : dist (T.observable x) (T.observable y) ≤
        (T.lipBound : ℝ) * @dist D.Space D.metricSpace.toDist x y := by
      let := D.metricSpace
      exact T.lipschitz.dist_le_mul x y
    calc
      dist (T.observable x) (T.observable y) ≤
          (T.lipBound : ℝ) * @dist D.Space D.metricSpace.toDist x y := hT
      _ ≤ (T.lipBound : ℝ) *
          (coordinateLipschitzBound d (finrank ℚ L) H * dist x y) :=
        mul_le_mul_of_nonneg_left (F.original_dist_le H hH x y) T.lipBound.coe_nonneg
      _ = ↑(T.lipBound * coordinateLipschitzBound d (finrank ℚ L) H) * dist x y := by
        rw [NNReal.coe_mul]
        ring

theorem rebaseNiltest_orbit (T : D.Niltest w) : (F.rebaseNiltest H hH T).orbit = T.orbit := rfl

theorem rebaseNiltest_normBound (T : D.Niltest w) : (F.rebaseNiltest H hH T).normBound = T.normBound := rfl

theorem rebaseNiltest_eval (T : D.Niltest w) (x : σ → ℤ) : (F.rebaseNiltest H hH T).eval x = T.eval x := rfl

theorem rebaseNiltest_evalCyclic (T : D.Niltest w) (N : ℕ) [NeZero N] (x : σ → ZMod N) :
    (F.rebaseNiltest H hH T).evalCyclic N x = T.evalCyclic N x := rfl

theorem rebaseNiltest_unit_interval (T : D.Niltest w) (hT : T.UnitIntervalValued) :
    (F.rebaseNiltest H hH T).UnitIntervalValued := hT

theorem rebaseNiltest_vertical (T : D.Niltest w) (eta : L →ₗ[ℚ] ℚ)
    (hT : ∀ z, z ∈ D.filtration.realification.subgroup s → ∀ x,
      T.observable (z • x) = character ((realifyFunctional eta z.coord : ℝ) : CircleFourier.Circle) * T.observable x) :
    ∀ z, z ∈ F.model.filtration.realification.subgroup s → ∀ x,
      (F.rebaseNiltest H hH T).observable (z • x) =
        character ((realifyFunctional eta z.coord : ℝ) : CircleFourier.Circle) *
          (F.rebaseNiltest H hH T).observable x := hT

theorem rebaseNiltest_kernel_invariant (T : D.Niltest w) {J : Type*} (eta : J → L →ₗ[ℚ] ℚ)
    (hT : ∀ z, z ∈ D.filtration.realification.subgroup s →
      (∀ j, realifyFunctional (eta j) z.coord = 0) → ∀ x, T.observable (z • x) = T.observable x) :
    ∀ z, z ∈ F.model.filtration.realification.subgroup s →
      (∀ j, realifyFunctional (eta j) z.coord = 0) → ∀ x,
        (F.rebaseNiltest H hH T).observable (z • x) = (F.rebaseNiltest H hH T).observable x := hT

theorem rebaseNiltest_complexity (T : D.Niltest w) {p : ℝ} (hp : 0 ≤ p)
    (hT : T.ComplexityLE p) (hF : F.model.GeometryComplexityLE p) (hHp : (H : ℝ) ≤ Real.exp p) :
    (F.rebaseNiltest H hH T).ComplexityLE (p + (p + 2) ^ 2) := by
  have hK : (coordinateLipschitzBound d (finrank ℚ L) H : ℝ) ≤ Real.exp ((p + 2) ^ 2) :=
    coordinateLipschitzBound_le_exp d (finrank ℚ L) H hp hT.1.1 hF.1 hHp
  have h1 : 1 ≤ Real.exp ((p + 2) ^ 2) := Real.one_le_exp_iff.mpr (sq_nonneg _)
  refine ⟨hF.mono F.model (le_add_of_nonneg_right (sq_nonneg _)), ?_⟩
  change Real.log (2 + (T.normBound : ℝ) +
    (T.lipBound : ℝ) * coordinateLipschitzBound d (finrank ℚ L) H) ≤ p + (p + 2) ^ 2
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  calc
    2 + (T.normBound : ℝ) + (T.lipBound : ℝ) * coordinateLipschitzBound d (finrank ℚ L) H ≤
        (2 + (T.normBound : ℝ)) * Real.exp ((p + 2) ^ 2) +
          (T.lipBound : ℝ) * Real.exp ((p + 2) ^ 2) :=
      add_le_add (le_mul_of_one_le_right (by positivity) h1)
        (mul_le_mul_of_nonneg_left hK T.lipBound.coe_nonneg)
    _ = (2 + (T.normBound : ℝ) + (T.lipBound : ℝ)) * Real.exp ((p + 2) ^ 2) := by ring
    _ ≤ Real.exp p * Real.exp ((p + 2) ^ 2) :=
      mul_le_mul_of_nonneg_right (Niltest.observable_budget hT) (Real.exp_pos _).le
    _ = Real.exp (p + (p + 2) ^ 2) := (Real.exp_add _ _).symm

end Erdos3.RationalFilteredNilmanifold.AdaptedModelData

end

section

namespace Erdos3

def rankAdaptedNiltestBase (p : ℝ) : ℝ := (p + 3) ^ 11 + p + 2

def rankAdaptedNiltestBudget (p : ℝ) : ℝ :=
  rankAdaptedNiltestBase p + (rankAdaptedNiltestBase p + 2) ^ 2

theorem le_rankAdaptedNiltestBudget {p : ℝ} (hp : 0 ≤ p) :
    p ≤ rankAdaptedNiltestBudget p := by
  have hpow : 0 ≤ (p + 3) ^ 11 := by positivity
  unfold rankAdaptedNiltestBudget rankAdaptedNiltestBase
  nlinarith [sq_nonneg ((p + 3) ^ 11 + p + 2 + 2)]

namespace RationalFilteredNilmanifold.DegreeRankStructure

open Module
open scoped TensorProduct

theorem exists_adapted_niltest {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d r : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d} (R : D.DegreeRankStructure r)
    {w : σ → ℕ} (T : D.Niltest w) {p : ℝ} (hp : 0 ≤ p)
    (hR : R.ComplexityLE p) (hT : T.ComplexityLE p) :
    ∃ F : R.AdaptedData,
      F.rank.ComplexityLE (rankAdaptedNiltestBudget p) ∧
      (∀ i j, rationalLogHeight (D.basis.repr (F.basis i) j) ≤ p + 1) ∧
      (∀ j i, rationalLogHeight (F.basis.repr (D.basis j) i) ≤ (p + 3) ^ 5) ∧
      ∃ S : F.model.Niltest w, S.orbit = T.orbit ∧ S.observable = T.observable ∧
        S.ComplexityLE (rankAdaptedNiltestBudget p) := by
  obtain ⟨F, hF, hb, hinv⟩ := R.exists_rank_adapted_data hp hR
  let H := ⌈Real.exp (p + 1)⌉₊
  have hH (i j) : RationalHeightLE (D.basis.repr (F.basis i) j) H :=
    rationalHeightLE_ceil_exp (hb i j)
  let q := rankAdaptedNiltestBase p
  have hpow : 0 ≤ (p + 3) ^ 11 := by positivity
  have hpq : p ≤ q := by dsimp [q, rankAdaptedNiltestBase]; linarith
  have hfq : (p + 3) ^ 11 ≤ q := by dsimp [q, rankAdaptedNiltestBase]; linarith
  have hq : 0 ≤ q := hp.trans hpq
  have hHq : (H : ℝ) ≤ Real.exp q :=
    (ceil_exp_le_exp_add_one (by linarith : 0 ≤ p + 1)).trans
      (Real.exp_le_exp.mpr (by dsimp [q, rankAdaptedNiltestBase]; linarith))
  have hqb : q ≤ rankAdaptedNiltestBudget p := by
    exact le_add_of_nonneg_right (sq_nonneg _)
  refine ⟨F, hF.mono F.rank (hfq.trans hqb), hb, hinv,
    F.toAdaptedModelData.rebaseNiltest H hH T, rfl, rfl, ?_⟩
  exact F.toAdaptedModelData.rebaseNiltest_complexity H hH T hq
    (hT.mono hpq) (hF.1.mono F.model hfq) hHq

end RationalFilteredNilmanifold.DegreeRankStructure

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeGlobalErrorSplitting
noncomputable section
namespace OAI

section

namespace Erdos3.NativeTwoVariableSplit

open scoped TensorProduct BigOperators

attribute [local instance] NativeTwoVariableSplit.lie NativeTwoVariableSplit.algebra
  NativeTwoVariableSplit.topology NativeTwoVariableSplit.topologicalAdd
  NativeTwoVariableSplit.continuousSMul NativeTwoVariableSplit.hausdorff

theorem exists_fixed_correlating_term {G X : Type*} [Fintype X] [Nonempty X]
    {s d : ℕ} {p epsilon rho : ℝ} {u : (Fin 2 → ℤ) → ℂ}
    (R : NativeTwoVariableSplit s d p epsilon u) (H : Finset G) (hH : H.Nonempty)
    (sample : G → X → Fin 2 → ℤ) (f : G → X → ℂ)
    (hrho : 0 < rho) (hepsilon : epsilon ≤ rho / 2)
    (hf : ∀ h ∈ H, ∀ x, ‖f h x‖ ≤ 1)
    (hcorr : ∀ h ∈ H, rho ≤ ‖𝔼 x, f h x * star (u (sample h x))‖) :
    ∃ (j : Fin R.count) (S : Finset G), S ⊆ H ∧ S.Nonempty ∧
      Real.exp (-p) * (H.card : ℝ) ≤ (S.card : ℝ) ∧
      ∀ h ∈ S, rho / (2 * Real.exp p) ≤
        ‖𝔼 x, f h x * star ((R.test false j).eval (sample h x) *
          (R.test true j).eval (sample h x))‖ := by
  classical
  let rel (h : G) (_ : Unit) (j : Fin R.count) : Prop :=
    rho / (2 * Real.exp p) ≤
      ‖𝔼 x, f h x * star ((R.test false j).eval (sample h x) *
        (R.test true j).eval (sample h x))‖
  have hcount : (Fintype.card (Fin R.count) : ℝ) ≤ Real.exp p := by
    simpa only [Fintype.card_fin] using R.count_bound
  have hchoice : ∀ h ∈ H, ∀ i, ∃ j, rel h i j := by
    intro h hh _
    apply exists_correlating_summand (J := Fin R.count) Finset.univ_nonempty
      (f h) (fun x => u (sample h x))
      (fun j x => (R.test false j).eval (sample h x) * (R.test true j).eval (sample h x))
      hrho (Real.exp_pos p) hcount (fun x _ => hf h hh x) _ (hcorr h hh)
    intro x _
    rw [norm_sub_rev]
    exact (R.approximation (sample h x)).trans hepsilon
  obtain ⟨j, S, hsub, hS, hsize, hfixed⟩ :=
    exists_large_fixed_choices H hH rel hchoice hcount
  refine ⟨j (), S, hsub, hS, ?_, fun h hh => hfixed h hh ()⟩
  simpa only [Fintype.card_unit, Nat.cast_one, mul_one] using hsize

end Erdos3.NativeTwoVariableSplit

end

section

namespace Erdos3.NativeVectorEquivalence

open scoped TensorProduct BigOperators

attribute [local instance] NativeNilsequenceExpansion.lie NativeNilsequenceExpansion.algebra
  NativeNilsequenceExpansion.topology NativeNilsequenceExpansion.topologicalAdd
  NativeNilsequenceExpansion.continuousSMul NativeNilsequenceExpansion.hausdorff
  NativeVectorCorrelation.lie NativeVectorCorrelation.algebra
  NativeVectorCorrelation.topology NativeVectorCorrelation.topologicalAdd
  NativeVectorCorrelation.continuousSMul NativeVectorCorrelation.hausdorff

theorem transfer_correlation {I J K : Type*} [Fintype J] [Fintype K]
    {s N : ℕ} [NeZero N] {p : ℝ} {chi : J → ZMod N → ℂ} {chi' : K → ZMod N → ℂ}
    (E : NativeVectorEquivalence s N p chi chi')
    (hunit : ∀ x, ∑ k, ‖chi' k x‖ ^ 2 = 1) (f : I → ZMod N → ℂ)
    (W : NativeVectorCorrelation s N p
      (fun ij : I × J => fun x => f ij.1 x * star (chi ij.2 x))) :
    Nonempty (NativeVectorCorrelation s N (productNiltestBudget (3 * p + 4))
      (fun ik : I × K => fun x => f ik.1 x * star (chi' ik.2 x))) := by
  classical
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  let R (k : K) := Classical.choice (E.expansion W.coordinate.2 k)
  let psi (k : K) (a : Fin (R k).count) (x : ZMod N) : ℂ :=
    star (((R k).test a).evalCyclic N (fun _ => x))
  have hExpansion (k : K) (x : ZMod N) (_hx : x ∈ (Finset.univ : Finset (ZMod N))) :
      star (chi W.coordinate.2 x) * star (star (chi' k x)) =
        ∑ a, star ((R k).coefficient a) * psi k a x := by
    have h := congrArg star ((R k).eval x)
    simpa only [psi, star_sum, star_mul, star_star, mul_comm] using h
  have hCorr : Real.exp (-p) ≤
      ‖𝔼 x ∈ (Finset.univ : Finset (ZMod N)),
        (f W.coordinate.1 x * star (W.test.evalCyclic N (fun _ => x))) *
          star (chi W.coordinate.2 x)‖ := by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using W.correlation
  obtain ⟨k, a, hka⟩ := exists_unit_expansion_correlation Finset.univ
    (fun x => f W.coordinate.1 x * star (W.test.evalCyclic N (fun _ => x)))
    (fun x => star (chi W.coordinate.2 x)) (fun k x => star (chi' k x))
    (fun k a => star ((R k).coefficient a)) psi
    (fun x _ => by simpa only [norm_star] using hunit x) hExpansion
    (Real.exp_pos (-p)) (Real.exp_pos p) (Real.exp_pos p) E.right_dimension
    (fun k => by simpa only [norm_star] using (R k).cost) hCorr
  have hfrac : Real.exp (-p) / (Real.exp p * Real.exp p) = Real.exp (-(3 * p)) := by
    rw [← Real.exp_add, ← Real.exp_sub]
    congr 1
    ring
  rw [hfrac] at hka
  have hpq : p ≤ 3 * p + 4 := by linarith
  let g (ik : I × K) (x : ZMod N) := f ik.1 x * star (chi' ik.2 x)
  let T := (R k).test a
  have hW : NativeVectorCorrelation s N (3 * p + 4)
      (fun iu : (I × K) × Unit => fun x => g iu.1 x * star (T.evalCyclic N (fun _ => x))) := {
    L := W.L
    dim := W.dim
    model := W.model
    test := W.test
    complexity := W.complexity.mono hpq
    coordinate := ((W.coordinate.1, k), ())
    correlation := by
      have h := (Real.exp_le_exp.mpr (show -(3 * p + 4) ≤ -(3 * p) by linarith)).trans hka
      simpa only [g, T, psi, mul_assoc, mul_left_comm, mul_comm] using h
  }
  exact NativeVectorCorrelation.exists_absorb ((R k).model a) (fun _ : Unit => T) g
    (by linarith : 2 ≤ 3 * p + 4) (fun _ => ((R k).complexity a).mono hpq) hW

end Erdos3.NativeVectorEquivalence

end

section

namespace Erdos3.NativeNilsequenceExpansion

open scoped TensorProduct BigOperators

attribute [local instance] NativeVectorCorrelation.lie NativeVectorCorrelation.algebra
  NativeVectorCorrelation.topology NativeVectorCorrelation.topologicalAdd
  NativeVectorCorrelation.continuousSMul NativeVectorCorrelation.hausdorff

theorem absorb_correlation {I : Type*} {s N : ℕ} [NeZero N] {p : ℝ}
    {eta : ZMod N → ℂ} (E : NativeNilsequenceExpansion s N p eta)
    (f : I → ZMod N → ℂ)
    (W : NativeVectorCorrelation s N p (fun i x => f i x * star (eta x))) :
    Nonempty (NativeVectorCorrelation s N (productNiltestBudget (3 * p + 4)) f) := by
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hdim : (Fintype.card Unit : ℝ) ≤ Real.exp p := by
    simpa only [Fintype.card_unit, Nat.cast_one] using Real.one_le_exp hp
  let V : NativeVectorEquivalence s N p (fun _ : Unit => eta) (fun _ : Unit => fun _ => 1) := {
    left_dimension := hdim
    right_dimension := hdim
    expansion := fun _ _ => by
      simpa only [star_one, mul_one] using (show Nonempty (NativeNilsequenceExpansion s N p eta) from ⟨E⟩) }
  let W' : NativeVectorCorrelation s N p
      (fun iu : I × Unit => fun x => f iu.1 x * star (eta x)) :=
    { W with coordinate := (W.coordinate, ()) }
  obtain ⟨R⟩ := V.transfer_correlation (fun _ => by simp) f W'
  exact ⟨{ R with
    coordinate := R.coordinate.1
    correlation := by simpa only [star_one, mul_one] using R.correlation }⟩

end Erdos3.NativeNilsequenceExpansion

end

section

namespace Erdos3.NativeCorrelationStructure

open scoped BigOperators TensorProduct

attribute [local instance] NativeVectorCorrelation.lie NativeVectorCorrelation.algebra
  NativeVectorCorrelation.topology NativeVectorCorrelation.topologicalAdd
  NativeVectorCorrelation.continuousSMul NativeVectorCorrelation.hausdorff

variable {s r N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
  (W : NativeCorrelationStructure s r N p f)

noncomputable def normalizedErrorCorrelator (b : ℝ) (m : ZMod N → ZMod N → ℂ)
    (h x : ZMod N) : ℂ :=
  multiplicativeDerivative f h x * star (m h x * W.normalizedLower b h x)

theorem normalizedErrorCorrelator_norm {b : ℝ} (hpb : p ≤ b)
    (hf : ∀ x, ‖f x‖ ≤ 1) (m : ZMod N → ZMod N → ℂ) (hm : ∀ h x, ‖m h x‖ ≤ 1)
    (h x : ZMod N) : ‖W.normalizedErrorCorrelator b m h x‖ ≤ 1 := by
  simp only [normalizedErrorCorrelator, norm_mul, norm_star]
  exact (mul_le_of_le_one_left (by positivity)
    (multiplicativeDerivative_norm_le_one f hf h x)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (hm h x)).trans
        (W.normalizedLower_norm hpb h x))

theorem normalizedErrorCorrelator_correlation {L : Type} [LieRing L] [LieAlgebra ℚ L]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {d : ℕ} {D : RationalFilteredNilmanifold L s d}
    (T : D.Niltest (fun _ : Fin 2 => 1)) (b : ℝ) (m : ZMod N → ZMod N → ℂ)
    (h : ZMod N) (hh : h ∈ W.shifts)
    (hcorr : Real.exp (-b) ≤ ‖𝔼 x, multiplicativeDerivative f h x * star
      (m h x * (W.selectedWitness ⟨h, hh⟩).test.evalCyclic N (fun _ => x) *
        T.eval ![(h.val : ℤ), (x.val : ℤ)])‖) :
    Real.exp (-(3 * b)) ≤ ‖𝔼 x, W.normalizedErrorCorrelator b m h x *
      star ((T.expNormalize b).eval ![(h.val : ℤ), (x.val : ℤ)])‖ := by
  have hc : (Real.exp (-(2 * b)) : ℂ) = (Real.exp (-b) : ℂ) * (Real.exp (-b) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 1
    ring_nf
  have hmean : (𝔼 x, W.normalizedErrorCorrelator b m h x *
        star ((T.expNormalize b).eval ![(h.val : ℤ), (x.val : ℤ)])) =
      (Real.exp (-(2 * b)) : ℂ) * (𝔼 x, multiplicativeDerivative f h x * star
        (m h x * (W.selectedWitness ⟨h, hh⟩).test.evalCyclic N (fun _ => x) *
          T.eval ![(h.val : ℤ), (x.val : ℤ)])) := by
    rw [Finset.mul_expect]
    apply Finset.expect_congr rfl
    intro x _
    rw [normalizedErrorCorrelator, W.normalizedLower_of_mem b h hh]
    simp only [RationalFilteredNilmanifold.Niltest.expNormalize,
      RationalFilteredNilmanifold.Niltest.scaleComplex_eval,
      RationalFilteredNilmanifold.Niltest.scaleComplex_evalCyclic, hc,
      star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  rw [hmean, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  calc
    _ = Real.exp (-(2 * b)) * Real.exp (-b) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcorr (Real.exp_nonneg _)

end Erdos3.NativeCorrelationStructure

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

attribute [local instance] NativeVectorCorrelation.lie NativeVectorCorrelation.algebra
  NativeVectorCorrelation.topology NativeVectorCorrelation.topologicalAdd
  NativeVectorCorrelation.continuousSMul NativeVectorCorrelation.hausdorff

def GlobalErrorSplittingStatement (s C : ℕ) : Prop :=
    ∀ {r N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
      (W : NativeCorrelationStructure s r N p f)
      {L : Type} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} {D : RationalFilteredNilmanifold L s d}
      (T : D.Niltest (fun _ : Fin 2 => 1)) (b : ℝ),
      2 ≤ b → p ≤ b → T.ComplexityLE b →
      ∀ (H : Finset (ZMod N)) (hsub : H ⊆ W.shifts), H.Nonempty →
      ∀ m : ZMod N → ZMod N → ℂ, (∀ h x, ‖m h x‖ ≤ 1) → (∀ x, ‖f x‖ ≤ 1) →
      (∀ h (hh : h ∈ H), Real.exp (-b) ≤
        ‖𝔼 x, multiplicativeDerivative f h x * star
          (m h x * (W.selectedWitness ⟨h, hsub hh⟩).test.evalCyclic N (fun _ => x) *
            T.eval ![(h.val : ℤ), (x.val : ℤ)])‖) →
      ∃ (weight : ZMod N → ℂ) (S : Finset (ZMod N)),
        (∀ x, ‖weight x‖ ≤ 1) ∧ S ⊆ H ∧ S.Nonempty ∧
        Real.exp (-((b + C) ^ C)) * (H.card : ℝ) ≤ (S.card : ℝ) ∧
        ∀ h ∈ S, Nonempty (NativeVectorCorrelation (s - 1) N ((b + C) ^ C)
          (fun _ : Unit => fun x => multiplicativeDerivative f h x * star (m h x * weight x)))

end Erdos3

end

section

namespace Erdos3.NativeCorrelationStructure

open scoped TensorProduct BigOperators

attribute [local instance] NativeVectorCorrelation.lie NativeVectorCorrelation.algebra
  NativeVectorCorrelation.topology NativeVectorCorrelation.topologicalAdd
  NativeVectorCorrelation.continuousSMul NativeVectorCorrelation.hausdorff
  NativeTwoVariableSplit.lie NativeTwoVariableSplit.algebra
  NativeTwoVariableSplit.topology NativeTwoVariableSplit.topologicalAdd
  NativeTwoVariableSplit.continuousSMul NativeTwoVariableSplit.hausdorff

theorem absorb_split_term {s r N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
    (W : NativeCorrelationStructure s r N p f)
    {d : ℕ} {B epsilon : ℝ} {u : (Fin 2 → ℤ) → ℂ}
    (R : NativeTwoVariableSplit s d B epsilon u) (j : Fin R.count)
    (m : ZMod N → ZMod N → ℂ) (weight : ZMod N → ℂ)
    (h : ZMod N) (hmem : h ∈ W.shifts) {b F Q : ℝ}
    (hpb : p ≤ b) (hbQ : b ≤ Q) (hFQ : F ≤ Q)
    (E : NativeIntegerExpansion (fun _ : Unit => 1) (s - 1) F
      (fun x => (R.test true j).eval ![(h.val : ℤ), x ()]))
    (hfirst : ∀ x : ZMod N, (R.test false j).eval ![(h.val : ℤ), (x.val : ℤ)] = weight x)
    (hcorr : Real.exp (-Q) ≤
      ‖𝔼 x, W.normalizedErrorCorrelator b m h x * star
        ((R.test false j).eval ![(h.val : ℤ), (x.val : ℤ)] *
          (R.test true j).eval ![(h.val : ℤ), (x.val : ℤ)])‖) :
    Nonempty (NativeVectorCorrelation (s - 1) N (productNiltestBudget (3 * Q + 4))
      (fun _ : Unit => fun x => multiplicativeDerivative f h x * star (m h x * weight x))) := by
  let U := (W.selectedWitness ⟨h, hmem⟩).test.expNormalize b
  have hU : U.ComplexityLE b :=
    (W.selectedWitness ⟨h, hmem⟩).test.expNormalize_complexity
      ((W.selectedWitness ⟨h, hmem⟩).complexity.mono hpb)
  let g (_ : Unit) (x : ZMod N) := multiplicativeDerivative f h x * star (m h x * weight x)
  let Z : NativeVectorCorrelation (s - 1) N Q
      (fun z : Unit => fun x => g z x * star ((R.test true j).eval ![(h.val : ℤ), (x.val : ℤ)])) := {
    L := (W.selectedWitness ⟨h, hmem⟩).L
    dim := (W.selectedWitness ⟨h, hmem⟩).dim
    model := (W.selectedWitness ⟨h, hmem⟩).model
    test := U
    complexity := hU.mono hbQ
    coordinate := ()
    correlation := by
      simpa only [g, normalizedErrorCorrelator,
        W.normalizedLower_of_mem b h hmem, hfirst, U, star_mul,
        mul_assoc, mul_left_comm, mul_comm] using hcorr }
  exact ((E.toCyclic N).mono hFQ).absorb_correlation g Z

end Erdos3.NativeCorrelationStructure

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

attribute [local instance] NativeVectorCorrelation.lie NativeVectorCorrelation.algebra
  NativeVectorCorrelation.topology NativeVectorCorrelation.topologicalAdd
  NativeVectorCorrelation.continuousSMul NativeVectorCorrelation.hausdorff
  NativeTwoVariableSplit.lie NativeTwoVariableSplit.algebra
  NativeTwoVariableSplit.topology NativeTwoVariableSplit.topologicalAdd
  NativeTwoVariableSplit.continuousSMul NativeTwoVariableSplit.hausdorff

theorem exists_split_global_error (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ GlobalErrorSplittingStatement s C := by
  obtain ⟨a, _, hsplit⟩ := exists_totalDegree_niltest_splitting s 2
  obtain ⟨c, _, hfreeze⟩ := NativeTwoVariableSplit.exists_second_expansion_budget s
  obtain ⟨C, hC, hbudget⟩ := exists_global_error_budget a c
  refine ⟨C, hC, ?_⟩
  intro r N _ p f W L _ _ _ _ _ _ d D T b hb hpb hT H hsub hH m hm hf hcorr
  have hb0 : 0 ≤ b := by linarith only [hb]
  let B := (b + a) ^ a
  let F := (B + c) ^ c
  let Q := 3 * b + B + F + 3
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hbQ : b ≤ Q := by dsimp [Q]; linarith only [hb0, hB, hF]
  have hFQ : F ≤ Q := by dsimp [Q]; linarith only [hb0, hB]
  have hcQ : 3 * b + B + 1 ≤ Q := by dsimp [Q]; linarith only [hF]
  have hcostB : B ≤ (b + C) ^ C := (hbudget b hb0).1
  have hcost : productNiltestBudget (3 * Q + 4) ≤ (b + C) ^ C := (hbudget b hb0).2
  let epsilon := Real.exp (-(3 * b + 1))
  have hscale : 1 / epsilon ≤ Real.exp ((b + 2) ^ 2) := by
    dsimp [epsilon]
    rw [one_div, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    nlinarith only [hb0, sq_nonneg b]
  have hR : Nonempty (NativeTwoVariableSplit s d B epsilon (T.expNormalize b).eval) :=
    hsplit (T.expNormalize b) (T.expNormalize_complexity hT)
      (T.expNormalize_norm hT) epsilon (Real.exp_pos _) hscale
  obtain ⟨R⟩ := hR
  have hepsilon : epsilon ≤ Real.exp (-(3 * b)) / 2 := by
    simpa only [epsilon, show -(3 * b + 1) = -(3 * b) - 1 by ring] using
      exp_sub_one_le_half_exp (-(3 * b))
  obtain ⟨j, S, hSH, hS, hsize, hterm⟩ := R.exists_fixed_correlating_term H hH
    (fun (h x : ZMod N) => ![(h.val : ℤ), (x.val : ℤ)]) (W.normalizedErrorCorrelator b m)
    (Real.exp_pos _) hepsilon
    (fun h _ x => W.normalizedErrorCorrelator_norm hpb hf m hm h x)
    (fun h hh => W.normalizedErrorCorrelator_correlation T b m h (hsub hh) (hcorr h hh))
  let weight (x : ZMod N) := (R.test false j).eval ![0, (x.val : ℤ)]
  have hweight (x : ZMod N) : ‖weight x‖ ≤ 1 :=
    ((R.test false j).norm_eval_le _).trans
      (show ((R.test false j).normBound : ℝ) ≤ 1 from R.test_norm false j)
  have hfirst (h x : ZMod N) :
      (R.test false j).eval ![(h.val : ℤ), (x.val : ℤ)] = weight x :=
    R.first_eval_eq j _ _ rfl
  have hsmall : Real.exp (-(3 * b + B + 1)) ≤ Real.exp (-(3 * b)) / (2 * Real.exp B) := by
    calc
      _ = Real.exp (-(3 * b + B) - 1) := by congr 1; ring
      _ ≤ Real.exp (-(3 * b + B)) / 2 := exp_sub_one_le_half_exp _
      _ = _ := by rw [show -(3 * b + B) = -(3 * b) - B by ring, Real.exp_sub]; ring
  refine ⟨weight, S, hweight, hSH, hS, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hcostB))
      (Nat.cast_nonneg H.card)).trans hsize
  · intro h hh
    let hmem : h ∈ W.shifts := hsub (hSH hh)
    have hE : ∃ E : NativeIntegerExpansion (fun _ : Unit => 1) (s - 1) F
        (fun x => (R.test true j).eval ![(h.val : ℤ), x ()]), E.count = 1 :=
      hfreeze R j (h.val : ℤ)
    obtain ⟨E, _⟩ := hE
    have hz := (Real.exp_le_exp.mpr (neg_le_neg hcQ)).trans (hsmall.trans (hterm h hh))
    obtain ⟨V⟩ := W.absorb_split_term R j m weight h hmem hpb hbQ hFQ E (hfirst h) hz
    exact ⟨V.mono hcost⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SpecifiedSquareObservable
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

theorem exists_specified_square_observable_lipschitz (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {d m : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L (s + 1) d)
      [TopologicalSpace (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra)]
      [T2Space (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra)]
      (b : Basis (Fin m) ℚ L) (v : Fin m → ℕ)
      (h2 : D.filtration.layer 2 = Submodule.span ℚ (b '' {i | 2 ≤ v i}))
      (N : ℕ) (hN : 0 < N)
      (hout : bchSubgroupCoordinates (D.filtration.squareFinBasis b v h2)
        (D.filtration.squareLattice D.lattice) ⊆ denominatorGrid N)
      {ω : σ → ℕ} (T : D.Niltest ω) {p : ℝ},
      0 ≤ p → T.ComplexityLE p →
      (Fintype.card (Fin m ⊕ {i // 2 ≤ v i}) : ℝ) ≤ p →
      (∀ i j, rationalLogHeight (D.basis.repr (b i) j) ≤ p) →
      ∀ η : D.RealGroup,
        (∀ i, |(D.basis.baseChange ℝ).repr η.coord i| ≤ Real.exp p) →
        ∃ ℓ : ℝ≥0, (ℓ : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
          letI := realificationQuotientMetricSpace (D.filtration.squareFinBasis b v h2)
            (D.filtration.squareLattice D.lattice) N hN hout
          LipschitzWith ℓ (D.filtration.realSquareObservable D.lattice η T.observable) := by
  obtain ⟨B, _, hleft⟩ := exists_bounded_normalization_left_lipschitz (s + 1) 1
  let X : Polynomial ℕ := Polynomial.X
  let P := 2 * X + (X + 3) ^ 2 + (X + 3 + Polynomial.C B) ^ B + 1
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ d m _ _ _ _ D _ _ _ _ b v h2 N hN hout ω T p hp hT hdim hb η hη
  obtain ⟨A, _, hA, hALip⟩ := hleft D p hp hT.1
  have hηLip := hALip η (fun i => (hη i).trans (Real.exp_le_exp.mpr (by norm_num; linarith)))
  let H := ⌈Real.exp p⌉₊
  let n := Fintype.card (Fin m ⊕ {i // 2 ≤ v i})
  let J := coordinateLipschitzBound (Fintype.card (Fin d)) (Fintype.card (Fin n)) H
  have hJ : (J : ℝ) ≤ Real.exp ((p + 3) ^ 2) := by
    change (coordinateLipschitzBound (Fintype.card (Fin d)) (Fintype.card (Fin n)) H : ℝ) ≤ _
    have h := coordinateLipschitzBound_le_exp (Fintype.card (Fin d)) (Fintype.card (Fin n)) H
      (show 0 ≤ p + 1 by linarith)
      (by simpa only [Fintype.card_fin] using hT.1.1.trans (by linarith : p ≤ p + 1))
      (by simpa only [Fintype.card_fin] using hdim.trans (by linarith : p ≤ p + 1))
      (ceil_exp_le_exp_add_one hp)
    simpa only [show p + 1 + 2 = p + 3 by ring] using h
  have hproj := D.filtration.squareFinBasis_projection_height D.basis b v h2
    (one_le_ceil_exp p) (fun i j => rationalHeightLE_ceil_exp (hb j i))
  let ℓ := T.normBound * (T.lipBound * J) + T.normBound * (T.lipBound * (A * J))
  have hnorm : (T.normBound : ℝ) ≤ Real.exp p := by
    have h := T.observable_budget hT
    linarith [T.lipBound.coe_nonneg]
  have hlip : (T.lipBound : ℝ) ≤ Real.exp p := by
    have h := T.observable_budget hT
    linarith [T.normBound.coe_nonneg]
  have hℓ := squareObservableLipschitz_le_exp A T.normBound T.lipBound J
    (normalizedSquareLeftBudget_nonneg 1 B hp) hA hnorm hlip hJ
  have hcost : 2 * p + (p + 3) ^ 2 + normalizedSquareLeftBudget 1 B p + 1 ≤ (p + C) ^ C := by
    have hleft : normalizedSquareLeftBudget 1 B p = (p + 3 + B) ^ B := by
      unfold normalizedSquareLeftBudget
      congr 1
      ring
    rw [hleft]
    simpa [P, X, Polynomial.eval₂_pow] using hbudget p hp
  refine ⟨ℓ, hℓ.trans (Real.exp_le_exp.mpr hcost), ?_⟩
  exact D.filtration.realSquareObservable_lipschitz D.basis
    (D.filtration.squareFinBasis b v h2) D.lattice D.grid N H D.grid_pos hN D.outer_grid hout
    (fun k i => (hproj i k).1) (fun k i => (hproj i k).2)
    η T.observable A T.lipBound T.normBound hηLip T.lipschitz T.norm_le

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ControlledAdaptedRebase
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module
open scoped TensorProduct

theorem exists_controlled_adapted_rebase :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) {p : ℝ}, 0 ≤ p → D.GeometryComplexityLE p →
      ∃ (F : D.AdaptedModelData) (H : ℕ)
        (hH : ∀ i j, RationalHeightLE (D.basis.repr (F.basis i) j) H),
        p ≤ (p + C) ^ C ∧ F.model.GeometryComplexityLE ((p + C) ^ C) ∧
        (∀ {σ : Type*} {w : σ → ℕ} (T : D.Niltest w), T.ComplexityLE p →
          (F.rebaseNiltest H hH T).ComplexityLE ((p + C) ^ C)) ∧
        ∀ eta : L →ₗ[ℚ] ℚ, (∀ i, rationalLogHeight (eta (D.basis i)) ≤ p) →
          ∀ j, rationalLogHeight (eta (F.model.basis j)) ≤ (p + C) ^ C := by
  let X : Polynomial ℕ := Polynomial.X
  let R := (X + 3) ^ 11 + X + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (R + (R + 2) ^ 2 + (X + 3) ^ 4 + X)
  refine ⟨C, hC, ?_⟩
  intro L _ _ s d _ _ _ _ D p hp hD
  obtain ⟨F, hF, hb⟩ := D.exists_adapted_model_data hp hD
  let H := ⌈Real.exp (p + 1)⌉₊
  have hH (i j) : RationalHeightLE (D.basis.repr (F.basis i) j) H :=
    rationalHeightLE_ceil_exp (hb i j)
  let r := (p + 3) ^ 11 + p + 2
  have hpow : 0 ≤ (p + 3) ^ 11 := by positivity
  have hpr : p ≤ r := by dsimp [r]; linarith
  have hfr : (p + 3) ^ 11 ≤ r := by dsimp [r]; linarith
  have hHbound : (H : ℝ) ≤ Real.exp r :=
    (ceil_exp_le_exp_add_one (by linarith : 0 ≤ p + 1)).trans
      (Real.exp_le_exp.mpr (by dsimp [r]; linarith))
  have hr : 0 ≤ r := hp.trans hpr
  have hbud : r + (r + 2) ^ 2 + (p + 3) ^ 4 + p ≤ (p + C) ^ C := by
    simpa [R, X, r, Polynomial.eval₂_pow] using hbudget p hp
  have hfreq0 : 0 ≤ (p + 3) ^ 4 := by positivity
  have hcomp : r + (r + 2) ^ 2 ≤ (p + C) ^ C := by linarith
  have hfreq : (p + 3) ^ 4 ≤ (p + C) ^ C := by nlinarith [sq_nonneg (r + 2)]
  have hbase : p ≤ (p + C) ^ C := hpr.trans ((le_add_of_nonneg_right (sq_nonneg _)).trans hcomp)
  have hgeom : F.model.GeometryComplexityLE r := hF.mono F.model hfr
  refine ⟨F, H, hH, hbase, hgeom.mono F.model
    ((le_add_of_nonneg_right (sq_nonneg _)).trans hcomp), ?_, ?_⟩
  · intro σ w T hT
    exact (F.rebaseNiltest_complexity H hH T hr (hT.mono hpr) hgeom hHbound).mono hcomp
  · intro eta heta j
    have hdim : (Fintype.card (Fin d) : ℝ) ≤ p + 1 := by
      simpa only [Fintype.card_fin] using hD.1.trans (show p ≤ p + 1 by linarith)
    have hval := rational_functional_value_logHeight D.basis eta
      (by linarith : 0 ≤ p + 1) hdim (fun i => (heta i).trans (by linarith : p ≤ p + 1))
      (F.basis j) (hb j)
    apply le_trans _ hfreq
    change rationalLogHeight (eta (F.basis j)) ≤ (p + 3) ^ 4
    simpa only [show p + 1 + 2 = p + 3 by ring] using hval

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.PreparedAdditionNiltest
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open NilpotentLieBCHGroup
open scoped TensorProduct BigOperators NNReal

variable {σ L I : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  [Fintype I] {s d r n : ℕ} {D : RationalFilteredNilmanifold L (s + 1) d} {bound : σ → ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (M : D.MultidegreeStructure bound) (i : σ) (hi : bound i = 1) (hs : ∑ j, bound j = s + 1)
  (E : RationalFilteredNilmanifold (M.filtration.additiveTripleSubalgebra i hi.le
    (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i)) (s + 1) r)
  (hEF : E.filtration = M.filtration.additiveTripleFiltration i hi.le
    (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i))
  (hEL : E.lattice = M.additiveTripleLattice i hi.le
    (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i))
  [TopologicalSpace (ℝ ⊗[ℚ] M.filtration.additiveTripleSubalgebra i hi.le
    (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] M.filtration.additiveTripleSubalgebra i hi.le
    (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] M.filtration.additiveTripleSubalgebra i hi.le
    (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i))]
  [T2Space (ℝ ⊗[ℚ] M.filtration.additiveTripleSubalgebra i hi.le
    (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i))]
  (Q : RationalFilteredNilmanifold ((M.filtration.additiveTripleSubalgebra i hi.le
    (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i)) ⧸ E.filtration.layerIdeal (s + 1)) s n)
  (hQF : Q.filtration = E.filtration.quotientTop)
  (hQL : Q.lattice = E.lattice.map (E.filtration.quotientStepHom
    (E.filtration.layerIdeal (s + 1)) (t := s) le_rfl))
  [TopologicalSpace (ℝ ⊗[ℚ] ((M.filtration.additiveTripleSubalgebra i hi.le
    (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i)) ⧸ E.filtration.layerIdeal (s + 1)))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] ((M.filtration.additiveTripleSubalgebra i hi.le
    (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i)) ⧸ E.filtration.layerIdeal (s + 1)))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] ((M.filtration.additiveTripleSubalgebra i hi.le
    (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i)) ⧸ E.filtration.layerIdeal (s + 1)))]
  [T2Space (ℝ ⊗[ℚ] ((M.filtration.additiveTripleSubalgebra i hi.le
    (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i)) ⧸ E.filtration.layerIdeal (s + 1)))]

include hs hEF hQF hQL

theorem exists_addition_niltest_of_data {H : ℕ} (hH : 1 ≤ H)
    (hentries : ∀ j k, RationalHeightLE
      (Q.basis.repr (lieQuotientMap (E.filtration.layerIdeal (s + 1)) (E.basis k)) j) H)
    (hstructure : ∀ a b c, RationalHeightLE (lieStructureConstants Q.basis a b c) H)
    {p : ℝ} (V : D.UnitVerticalObservable (M.realSubgroup bound) I p)
    (g : M.filtration.realification.PolynomialOrbit) (ε γ : D.RealGroup)
    (hγ : γ ∈ D.realLattice) (hfactor : M.filtration.realification.polynomialOrbitEval 0 g = ε * γ)
    (a : Fin 3 → I) (A : ℝ≥0)
    (hLip : letI := E.metricSpace
      LipschitzWith A (M.tripleObservable i hi.le _ (omittedCoordinateWeight_le_one i)
        E hEL ε (fun j => V.observable (a j)))) :
    ∃ T : Q.Niltest (fun _ : Option σ => 1), T.normBound = 1 ∧
      T.lipBound = rationalReconstructionLipschitzBound s r n H A 1 ∧
      Q.filtration.realification.polynomialOrbitEval _ 0 T.orbit = 1 ∧
      ∀ x, T.eval x = coordinateAdditionProduct
        (fun j y => V.observable j (QuotientGroup.mk (M.filtration.realification.polynomialOrbitEval y g)))
        a i x := by
  obtain ⟨q, hq0, hq⟩ := M.exists_native_addition_orbit i hi.le E hEF g ε γ hγ hfactor
  obtain ⟨T, hTnorm, hTlip, hTorbit, hTval⟩ := M.exists_unitVertical_triple_quotient_niltest
    i hi hs E hEF hEL Q hQL hQF hH hentries hstructure V ε a A hLip q
  refine ⟨T, hTnorm, hTlip, ?_, ?_⟩
  · rw [hTorbit, E.topQuotientOrbit_eval Q hQF, hq0, map_one]
  · intro x
    rw [hTval]
    exact M.tripleObservable_of_addition_values i hi.le E hEL g ε q hq
      (fun j => V.observable (a j)) x

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open NilpotentLieBCHGroup
open scoped TensorProduct BigOperators NNReal

variable {σ L I : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  [Fintype I] {s d r n : ℕ} {D : RationalFilteredNilmanifold L (s + 1) d} {bound : σ → ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (M : D.MultidegreeStructure bound) (i : σ) (hi : bound i = 1) (hs : ∑ j, bound j = s + 1)
  (E : RationalFilteredNilmanifold (M.filtration.additiveTripleSubalgebra i hi.le
    (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i)) (s + 1) r)
  (hEF : E.filtration = M.filtration.additiveTripleFiltration i hi.le
    (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i))
  (hEL : E.lattice = M.additiveTripleLattice i hi.le
    (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i))
  [TopologicalSpace (ℝ ⊗[ℚ] M.filtration.additiveTripleSubalgebra i hi.le
    (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] M.filtration.additiveTripleSubalgebra i hi.le
    (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] M.filtration.additiveTripleSubalgebra i hi.le
    (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i))]
  [T2Space (ℝ ⊗[ℚ] M.filtration.additiveTripleSubalgebra i hi.le
    (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i))]
  (Q : RationalFilteredNilmanifold ((M.filtration.additiveTripleSubalgebra i hi.le
    (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i)) ⧸ E.filtration.layerIdeal (s + 1)) s n)
  (hQF : Q.filtration = E.filtration.quotientTop)
  (hQL : Q.lattice = E.lattice.map (E.filtration.quotientStepHom
    (E.filtration.layerIdeal (s + 1)) (t := s) le_rfl))
  [TopologicalSpace (ℝ ⊗[ℚ] ((M.filtration.additiveTripleSubalgebra i hi.le
    (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i)) ⧸ E.filtration.layerIdeal (s + 1)))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] ((M.filtration.additiveTripleSubalgebra i hi.le
    (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i)) ⧸ E.filtration.layerIdeal (s + 1)))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] ((M.filtration.additiveTripleSubalgebra i hi.le
    (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i)) ⧸ E.filtration.layerIdeal (s + 1)))]
  [T2Space (ℝ ⊗[ℚ] ((M.filtration.additiveTripleSubalgebra i hi.le
    (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i)) ⧸ E.filtration.layerIdeal (s + 1)))]

include hs hEF hEL hQF hQL

theorem exists_prepared_addition_niltest
    {p : ℝ} (hp : 0 ≤ p)
    (hD : D.GeometryComplexityLE (MultilinearityBudget.ambient p))
    (hE : E.GeometryComplexityLE (MultilinearityBudget.ambient p))
    (he : ∀ j a k, rationalLogHeight (D.basis.repr
      (M.filtration.additiveTripleProjection i hi.le _ (omittedCoordinateWeight_le_one i) j (E.basis a)) k) ≤
        MultilinearityBudget.ambient p)
    (hQ : Q.GeometryComplexityLE (MultilinearityBudget.quotient p))
    (hq : ∀ j k, rationalLogHeight
      (Q.basis.repr (lieQuotientMap (E.filtration.layerIdeal (s + 1)) (E.basis k)) j) ≤
        MultilinearityBudget.quotient p)
    (V : D.UnitVerticalObservable (M.realSubgroup bound) I p)
    (g : M.filtration.realification.PolynomialOrbit) (C : ℕ) (ε γ : D.RealGroup)
    (hγ : γ ∈ D.realLattice) (hfactor : M.filtration.realification.polynomialOrbitEval 0 g = ε * γ)
    (A : ℝ≥0) (hA : (A : ℝ) ≤ Real.exp ((p + C) ^ C))
    (hε : letI := D.metricSpace; LipschitzWith A (fun x : D.Space => ε • x))
    (a : Fin 3 → I) :
    ∃ T : Q.Niltest (fun _ : Option σ => 1), T.normBound = 1 ∧
      T.ComplexityLE (MultilinearityBudget.total C (MultilinearityBudget.reconstructionExponent s) p) ∧
      Q.filtration.realification.polynomialOrbitEval _ 0 T.orbit = 1 ∧
      ∀ x, T.eval x = coordinateAdditionProduct
        (fun j y => V.observable j (QuotientGroup.mk (M.filtration.realification.polynomialOrbitEval y g)))
        a i x := by
  let H := ⌈Real.exp (MultilinearityBudget.quotient p)⌉₊
  let A₃ : ℝ≥0 := 3 * (V.lipBound * (A *
    ⟨Real.exp ((MultilinearityBudget.ambient p + 3) ^ 2), (Real.exp_pos _).le⟩))
  have hLip : letI := E.metricSpace
      LipschitzWith A₃ (M.tripleObservable i hi.le _ (omittedCoordinateWeight_le_one i)
        E hEL ε (fun j => V.observable (a j))) :=
    M.tripleObservable_lipschitz i hi.le _ (omittedCoordinateWeight_le_one i) E hEL
      (MultilinearityBudget.ambient_bounds hp).1 hD hE he ε (fun j => V.observable (a j))
      V.lipBound A (fun j x => V.norm (a j) x) (fun j => V.lipschitz (a j)) hε
  obtain ⟨T, hTnorm, hTlip, hTzero, hTeval⟩ := M.exists_addition_niltest_of_data
    i hi hs E hEF hEL Q hQF hQL (one_le_ceil_exp _)
    (fun j k => rationalHeightLE_ceil_exp (hq j k))
    (fun j k l => rationalHeightLE_ceil_exp (hQ.2.2.1 j k l))
    V g ε γ hγ hfactor a A₃ hLip
  have hR := MultilinearityBudget.reconstruction_bounds C hp
  have hHb : (H : ℝ) ≤ Real.exp (MultilinearityBudget.reconstruction C p) :=
    (ceil_exp_le_exp_add_one (MultilinearityBudget.quotient_bounds hp).1).trans
      (Real.exp_le_exp.mpr hR.2.2.1)
  have hA₃ : (A₃ : ℝ) ≤ Real.exp (MultilinearityBudget.reconstruction C p) := by
    change (3 : ℝ) * (V.lipBound * (A * Real.exp ((MultilinearityBudget.ambient p + 3) ^ 2))) ≤ _
    exact (MultilinearityBudget.observable_bound C p V.lipBound A V.lip_bound hA).trans
      (Real.exp_le_exp.mpr hR.2.2.2)
  exact ⟨T, hTnorm, MultilinearityBudget.niltest_complexity Q T C r H A₃ hp hQ
    (hE.1.trans hR.2.1) hHb hA₃ hTnorm hTlip, hTzero, hTeval⟩

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.NativeEquivalenceTransferBudget
noncomputable section
namespace OAI

section

namespace Erdos3.NativeVectorEquivalence

open scoped BigOperators

attribute [local instance] NativeVectorCorrelation.lie NativeVectorCorrelation.algebra
  NativeVectorCorrelation.topology NativeVectorCorrelation.topologicalAdd
  NativeVectorCorrelation.continuousSMul NativeVectorCorrelation.hausdorff

theorem exists_transfer_budget :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {I J K : Type*} [Fintype J] [Fintype K]
      {s N : ℕ} [NeZero N] {p : ℝ} {chi : J → ZMod N → ℂ} {chi' : K → ZMod N → ℂ},
      NativeVectorEquivalence s N p chi chi' → (∀ x, ∑ k, ‖chi' k x‖ ^ 2 = 1) →
      ∀ f : I → ZMod N → ℂ,
      NativeVectorCorrelation s N p (fun ij : I × J => fun x => f ij.1 x * star (chi ij.2 x)) →
      Nonempty (NativeVectorCorrelation s N ((p + C) ^ C)
        (fun ik : I × K => fun x => f ik.1 x * star (chi' ik.2 x))) := by
  obtain ⟨a, _, ha⟩ := exists_productNiltestBudget_bound
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((3 * X + 4 + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro I J K _ _ s N _ p chi chi' E hunit f W
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hcost : (3 * p + 4 + a) ^ a ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  have hbound : productNiltestBudget (3 * p + 4) ≤ (p + C) ^ C :=
    (ha _ (by linarith)).trans hcost
  obtain ⟨V⟩ := E.transfer_correlation hunit f W
  exact ⟨V.mono hbound⟩

end Erdos3.NativeVectorEquivalence

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.NativeSquareNiltest
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module NilpotentLieBCHGroup CircleFourier
open scoped TensorProduct NNReal

variable {L σ : Type*} [LieRing L] [LieAlgebra ℚ L] {s m : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (Γ : Subgroup F.Group)
  [TopologicalSpace (ℝ ⊗[ℚ] F.squareLieSubalgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] F.squareLieSubalgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] F.squareLieSubalgebra)]
  [T2Space (ℝ ⊗[ℚ] F.squareLieSubalgebra)]
  [TopologicalSpace (ℝ ⊗[ℚ] (F.squareLieSubalgebra ⧸ F.squareFiltration.layerIdeal (s + 1)))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] (F.squareLieSubalgebra ⧸ F.squareFiltration.layerIdeal (s + 1)))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (F.squareLieSubalgebra ⧸ F.squareFiltration.layerIdeal (s + 1)))]
  [T2Space (ℝ ⊗[ℚ] (F.squareLieSubalgebra ⧸ F.squareFiltration.layerIdeal (s + 1)))]

theorem exists_square_quotient_niltest_with_orbit
    (b : Basis (Fin m) ℚ F.squareLieSubalgebra) (v : Fin m → ℕ)
    (hlayers : ∀ j, F.squareFiltration.layer j = Submodule.span ℚ (b '' {i | j ≤ v i}))
    (N : ℕ) (hN : 0 < N)
    (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates b (F.squareLattice Γ))
    (hout : bchSubgroupCoordinates b (F.squareLattice Γ) ⊆ denominatorGrid N)
    (w : σ → ℕ) (q : F.squareFiltration.realification.PolynomialOrbit w)
    (ε : F.realification.Group) (u : F.realification.Group ⧸ Γ.map realificationHom → ℂ)
    (χ : F.realification.Group → CircleFourier.Circle)
    (hu : ∀ z ∈ F.realification.subgroup (s + 1), ∀ x, u (z • x) = character (χ z) * u x)
    (A B : ℝ≥0)
    (hLip : letI := realificationQuotientMetricSpace b (F.squareLattice Γ) N hN hout
      LipschitzWith A (F.realSquareObservable Γ ε u))
    (hb : ∀ x, ‖u x‖ ≤ B) :
    let D := F.squareFiltration.topQuotientModel b v hlayers (F.squareLattice Γ) N hN hin hout
    ∀ H : ℕ, 1 ≤ H →
      (∀ i j, RationalHeightLE (D.basis.repr
        (lieQuotientMap (F.squareFiltration.layerIdeal (s + 1)) (b j)) i) H) →
      (∀ i j k, RationalHeightLE (lieStructureConstants D.basis i j k) H) →
    ∃ T : D.Niltest w,
      T.orbit = F.squareFiltration.realQuotientPolynomialOrbit
        (F.squareFiltration.layerIdeal (s + 1)) (t := s) le_rfl q ∧
      (∀ z : F.squareFiltration.realification.Group,
        T.observable (QuotientGroup.mk (F.squareFiltration.realQuotientStepHom
          (F.squareFiltration.layerIdeal (s + 1)) (t := s) le_rfl z)) =
          F.realSquareObservable Γ ε u (QuotientGroup.mk z)) ∧
      T.normBound = B ^ 2 ∧
      T.lipBound = rationalReconstructionLipschitzBound s m
        (Fintype.card {i : Fin m // ¬ s + 1 ≤ v i}) H A (B ^ 2) ∧
      ∀ x : σ → ℤ, T.eval x = F.realSquareObservable Γ ε u
        (QuotientGroup.mk (F.squareFiltration.realification.polynomialOrbitEval w x q)) := by
  dsimp only
  intro H hH he hc
  let D := F.squareFiltration.topQuotientModel b v hlayers (F.squareLattice Γ) N hN hin hout
  obtain ⟨f, hf, hfLip, hfBound⟩ := F.exists_lipschitz_realSquare_descent Γ
    b D.basis N N H hN hN hH hout D.outer_grid he hc ε u χ hu A B hLip hb
  let K := rationalReconstructionLipschitzBound s m
    (Fintype.card {i : Fin m // ¬ s + 1 ≤ v i}) H A (B ^ 2)
  let T : D.Niltest w := {
    orbit := F.squareFiltration.realQuotientPolynomialOrbit
      (F.squareFiltration.layerIdeal (s + 1)) (t := s) le_rfl q
    observable := f
    normBound := B ^ 2
    lipBound := K
    norm_le := fun x => by simpa only [NNReal.coe_pow] using hfBound x
    lipschitz := by
      let : MetricSpace (F.squareFiltration.quotientTop.realification.Group ⧸
          ((F.squareLattice Γ).map (F.squareFiltration.quotientStepHom
            (F.squareFiltration.layerIdeal (s + 1)) (t := s) le_rfl)).map realificationHom) :=
        realificationQuotientMetricSpace D.basis _ N hN D.outer_grid
      exact hfLip.weaken (by simp only [Fintype.card_fin, K]; exact le_rfl) }
  refine ⟨T, rfl, hf, rfl, rfl, ?_⟩
  intro x
  change f (QuotientGroup.mk ((F.squareFiltration.quotientTop.realification.polynomialOrbitEval w x)
    (F.squareFiltration.realQuotientPolynomialOrbit
      (F.squareFiltration.layerIdeal (s + 1)) (t := s) le_rfl q))) = _
  exact (congrArg (fun g : F.squareFiltration.quotientTop.realification.Group =>
      f (QuotientGroup.mk g))
    (F.squareFiltration.realQuotientPolynomialOrbit_eval
      (F.squareFiltration.layerIdeal (s + 1)) (t := s) le_rfl q x)).trans (hf _)

theorem exists_square_quotient_niltest
    (b : Basis (Fin m) ℚ F.squareLieSubalgebra) (v : Fin m → ℕ)
    (hlayers : ∀ j, F.squareFiltration.layer j = Submodule.span ℚ (b '' {i | j ≤ v i}))
    (N : ℕ) (hN : 0 < N)
    (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates b (F.squareLattice Γ))
    (hout : bchSubgroupCoordinates b (F.squareLattice Γ) ⊆ denominatorGrid N)
    (w : σ → ℕ) (q : F.squareFiltration.realification.PolynomialOrbit w)
    (ε : F.realification.Group) (u : F.realification.Group ⧸ Γ.map realificationHom → ℂ)
    (χ : F.realification.Group → CircleFourier.Circle)
    (hu : ∀ z ∈ F.realification.subgroup (s + 1), ∀ x, u (z • x) = character (χ z) * u x)
    (A B : ℝ≥0)
    (hLip : letI := realificationQuotientMetricSpace b (F.squareLattice Γ) N hN hout
      LipschitzWith A (F.realSquareObservable Γ ε u))
    (hb : ∀ x, ‖u x‖ ≤ B) :
    let D := F.squareFiltration.topQuotientModel b v hlayers (F.squareLattice Γ) N hN hin hout
    ∀ H : ℕ, 1 ≤ H →
      (∀ i j, RationalHeightLE (D.basis.repr
        (lieQuotientMap (F.squareFiltration.layerIdeal (s + 1)) (b j)) i) H) →
      (∀ i j k, RationalHeightLE (lieStructureConstants D.basis i j k) H) →
    ∃ T : D.Niltest w,
      T.normBound = B ^ 2 ∧
      T.lipBound = rationalReconstructionLipschitzBound s m
        (Fintype.card {i : Fin m // ¬ s + 1 ≤ v i}) H A (B ^ 2) ∧
      ∀ x : σ → ℤ, T.eval x = F.realSquareObservable Γ ε u
        (QuotientGroup.mk (F.squareFiltration.realification.polynomialOrbitEval w x q)) := by
  dsimp only
  intro H hH he hc
  obtain ⟨T, _, _, hT⟩ := F.exists_square_quotient_niltest_with_orbit Γ b v hlayers N hN hin hout
    w q ε u χ hu A B hLip hb H hH he hc
  exact ⟨T, hT⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieFiltration NilpotentLieBCHGroup CircleFourier
open scoped TensorProduct NNReal

variable {L σ : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L (s + 1) d)
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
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

theorem exists_uniform_square_niltest_with_budget {w : σ → ℕ} (T : D.Niltest w)
    {p : ℝ} (hp : 0 ≤ p) (hT : T.ComplexityLE p) (a b c : ℕ)
    (hrec : ∀ (m n H : ℕ) (ℓ B : ℝ≥0) (r : ℝ),
      0 ≤ r → (m : ℝ) ≤ r → (n : ℝ) ≤ r → (H : ℝ) ≤ Real.exp r →
      (ℓ : ℝ) ≤ Real.exp r → (B : ℝ) ≤ Real.exp r →
      (rationalReconstructionLipschitzBound s m n H ℓ B : ℝ) ≤ Real.exp ((r + c) ^ c)) :
    ∃ (e : Basis (Fin (finrank ℚ L)) ℚ L) (ω : Fin (finrank ℚ L) → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
      (N : ℕ) (hN : 0 < N)
      (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates
        (D.filtration.squareFinBasis e ω (hF 2)) (D.filtration.squareLattice D.lattice))
      (hout : bchSubgroupCoordinates (D.filtration.squareFinBasis e ω (hF 2))
        (D.filtration.squareLattice D.lattice) ⊆ denominatorGrid N),
      (∀ i j, rationalLogHeight (D.basis.repr (e i) j) ≤ p + 1) ∧
      let Q := D.filtration.squareFiltration.topQuotientModel
        (D.filtration.squareFinBasis e ω (hF 2)) (squareFinWeight ω)
        (D.filtration.squareFinBasis_layers e ω hF)
        (D.filtration.squareLattice D.lattice) N hN hin hout
      Q.GeometryComplexityLE (squareGeometryBudget p) ∧
      ∀ (ε : D.RealGroup) (q : D.filtration.squareFiltration.realification.PolynomialOrbit w)
        (χ : D.RealGroup → CircleFourier.Circle),
        (∀ z ∈ D.filtration.realification.subgroup (s + 1), ∀ x,
          T.observable (z • x) = character (χ z) * T.observable x) →
        ∀ (A : ℝ≥0), (A : ℝ) ≤ Real.exp (normalizedSquareLeftBudget a b p) →
        (letI := D.metricSpace; LipschitzWith A (fun x : D.Space => ε • x)) →
      ∃ S : Q.Niltest w,
        S.orbit = D.filtration.squareFiltration.realQuotientPolynomialOrbit
          (D.filtration.squareFiltration.layerIdeal (s + 1)) (t := s) le_rfl q ∧
        (∀ z : D.filtration.squareFiltration.realification.Group,
          S.observable (QuotientGroup.mk (D.filtration.squareFiltration.realQuotientStepHom
            (D.filtration.squareFiltration.layerIdeal (s + 1)) (t := s) le_rfl z)) =
            D.filtration.realSquareObservable D.lattice ε T.observable (QuotientGroup.mk z)) ∧
        S.normBound = T.normBound ^ 2 ∧
        S.ComplexityLE (normalizedSquareComplexityBudget a b c p) ∧
        ∀ x : σ → ℤ, S.eval x = D.filtration.realSquareObservable D.lattice ε T.observable
          (QuotientGroup.mk (D.filtration.squareFiltration.realification.polynomialOrbitEval w x q)) := by
  obtain ⟨b₀, v₀, hlayers, N, hN, hin, hout, hb₀, hgeom, hgeomQ⟩ :=
    D.exists_controlled_reduced_square_geometry hp hT.1
  let m := Fintype.card (Fin (finrank ℚ L) ⊕ {i // 2 ≤ v₀ i})
  let bs : Basis (Fin m) ℚ D.filtration.squareLieSubalgebra := D.filtration.squareFinBasis b₀ v₀ (hlayers 2)
  let v : Fin m → ℕ := squareFinWeight v₀
  have hls := D.filtration.squareFinBasis_layers b₀ v₀ hlayers
  let Q := D.filtration.squareFiltration.topQuotientModel bs v hls
    (D.filtration.squareLattice D.lattice) N hN hin hout
  refine ⟨b₀, v₀, hlayers, N, hN, hin, hout, hb₀, hgeomQ, ?_⟩
  intro ε q χ hvert A hA hALip
  have hQ : Q.GeometryComplexityLE (squareGeometryBudget p) := hgeomQ
  have hm : (m : ℝ) ≤ squareGeometryBudget p := hgeom.1
  have hQ0 := squareGeometryBudget_nonneg hp
  have hObs0 := normalizedSquareObservableBudget_nonneg a b hp
  have hB : (T.normBound : ℝ) ≤ Real.exp p := by
    have hh := T.observable_budget hT
    linarith [T.lipBound.coe_nonneg]
  have hK : (T.lipBound : ℝ) ≤ Real.exp p := by
    have hh := T.observable_budget hT
    linarith [T.normBound.coe_nonneg]
  let Hproj := ⌈Real.exp (p + 1)⌉₊
  have hproj := D.filtration.squareFinBasis_projection_height D.basis b₀ v₀ (hlayers 2)
    (one_le_ceil_exp (p + 1)) (fun i j => rationalHeightLE_ceil_exp (hb₀ j i))
  let P := coordinateLipschitzBound (Fintype.card (Fin d)) (Fintype.card (Fin m)) Hproj
  have hP : (P : ℝ) ≤ Real.exp (normalizedSquareProjectionBudget p) := by
    have heq : normalizedSquareProjectionBudget p = (squareGeometryBudget p + p + 2 + 2) ^ 2 := by
      unfold normalizedSquareProjectionBudget
      ring
    rw [heq]
    apply coordinateLipschitzBound_le_exp _ _ Hproj
      (show 0 ≤ squareGeometryBudget p + p + 2 by linarith)
    · simpa only [Fintype.card_fin] using hT.1.1.trans (by linarith : p ≤ squareGeometryBudget p + p + 2)
    · simpa only [Fintype.card_fin] using hm.trans (by linarith : squareGeometryBudget p ≤ squareGeometryBudget p + p + 2)
    · exact (ceil_exp_le_exp_add_one (by linarith : 0 ≤ p + 1)).trans
        (Real.exp_le_exp.mpr (by linarith))
  let ℓ := T.normBound * (T.lipBound * P) + T.normBound * (T.lipBound * (A * P))
  have hℓLip : letI := realificationQuotientMetricSpace bs (D.filtration.squareLattice D.lattice) N hN hout
      LipschitzWith ℓ (D.filtration.realSquareObservable D.lattice ε T.observable) :=
    D.filtration.realSquareObservable_lipschitz D.basis bs D.lattice D.grid N Hproj D.grid_pos hN
      D.outer_grid hout (fun k i => (hproj i k).1) (fun k i => (hproj i k).2)
      ε T.observable A T.lipBound T.normBound hALip T.lipschitz T.norm_le
  have hℓ : (ℓ : ℝ) ≤ Real.exp (normalizedSquareObservableBudget a b p) :=
    squareObservableLipschitz_le_exp A T.normBound T.lipBound P
      (normalizedSquareLeftBudget_nonneg a b hp) hA hB hK hP
  let H := ⌈Real.exp (squareGeometryBudget p)⌉₊
  have he (i j) : RationalHeightLE (Q.basis.repr
      (lieQuotientMap (D.filtration.squareFiltration.layerIdeal (s + 1)) (bs j)) i) H := by
    exact (quotientFinBasis_projection_height bs
      (D.filtration.squareFiltration.layerIdeal (s + 1)) {i | s + 1 ≤ v i}
      (hls (s + 1)) j i).mono (one_le_ceil_exp _)
  obtain ⟨S, hOrbit, hObs, hSB, hSK, hSval⟩ := D.filtration.exists_square_quotient_niltest_with_orbit D.lattice
    bs v hls N hN hin hout w q ε T.observable χ hvert ℓ T.normBound hℓLip T.norm_le
    H (one_le_ceil_exp _) he (fun i j k => rationalHeightLE_ceil_exp (hQ.2.2.1 i j k))
  let r := normalizedSquareReconstructionBudget a b p
  have hr : 0 ≤ r := normalizedSquareReconstructionBudget_nonneg a b hp
  have hQr : squareGeometryBudget p + 1 ≤ r := by dsimp [r, normalizedSquareReconstructionBudget]; linarith
  have hUr : normalizedSquareObservableBudget a b p ≤ r := by dsimp [r, normalizedSquareReconstructionBudget]; linarith
  have hpr : 2 * p ≤ r := by dsimp [r, normalizedSquareReconstructionBudget]; linarith
  have hB2 : (((T.normBound ^ 2 : ℝ≥0) : ℝ)) ≤ Real.exp (2 * p) := by
    rw [NNReal.coe_pow]
    calc
      _ ≤ (Real.exp p) ^ 2 := pow_le_pow_left₀ T.normBound.coe_nonneg hB 2
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hSKBound : (S.lipBound : ℝ) ≤ Real.exp ((r + c) ^ c) := by
    rw [hSK]
    apply hrec _ _ H ℓ (T.normBound ^ 2) r hr
    · exact hm.trans (by linarith)
    · exact hQ.1.trans (by linarith)
    · exact (ceil_exp_le_exp_add_one hQ0).trans (Real.exp_le_exp.mpr hQr)
    · exact hℓ.trans (Real.exp_le_exp.mpr hUr)
    · exact hB2.trans (Real.exp_le_exp.mpr hpr)
  have hSBBound : (S.normBound : ℝ) ≤ Real.exp (2 * p) := by rw [hSB]; exact hB2
  have hlog := niltest_log_bound_of_exp S.normBound S.lipBound
    (by linarith : 0 ≤ 2 * p) (by positivity : 0 ≤ (r + c) ^ c) hSBBound hSKBound
  refine ⟨S, hOrbit, hObs, hSB, ?_, hSval⟩
  constructor
  · apply hQ.mono
    change squareGeometryBudget p ≤ squareGeometryBudget p + 2 * p + (r + c) ^ c + 4
    have hpow : 0 ≤ (r + c) ^ c := by positivity
    linarith
  · apply hlog.trans
    change 2 * p + (r + c) ^ c + 4 ≤ squareGeometryBudget p + 2 * p + (r + c) ^ c + 4
    linarith

theorem exists_square_niltest_with_budget_and_orbit {w : σ → ℕ} (T : D.Niltest w)
    {p : ℝ} (hp : 0 ≤ p) (hT : T.ComplexityLE p) (a b c : ℕ)
    (hrec : ∀ (m n H : ℕ) (ℓ B : ℝ≥0) (r : ℝ),
      0 ≤ r → (m : ℝ) ≤ r → (n : ℝ) ≤ r → (H : ℝ) ≤ Real.exp r →
      (ℓ : ℝ) ≤ Real.exp r → (B : ℝ) ≤ Real.exp r →
      (rationalReconstructionLipschitzBound s m n H ℓ B : ℝ) ≤ Real.exp ((r + c) ^ c))
    (ε : D.RealGroup) (q : D.filtration.squareFiltration.realification.PolynomialOrbit w)
    (χ : D.RealGroup → CircleFourier.Circle)
    (hvert : ∀ z ∈ D.filtration.realification.subgroup (s + 1), ∀ x,
      T.observable (z • x) = character (χ z) * T.observable x)
    (A : ℝ≥0) (hA : (A : ℝ) ≤ Real.exp (normalizedSquareLeftBudget a b p))
    (hALip : letI := D.metricSpace; LipschitzWith A (fun x : D.Space => ε • x)) :
    ∃ (m : ℕ) (bs : Basis (Fin m) ℚ D.filtration.squareLieSubalgebra) (v : Fin m → ℕ)
      (hls : ∀ j, D.filtration.squareFiltration.layer j = Submodule.span ℚ (bs '' {i | j ≤ v i}))
      (N : ℕ) (hN : 0 < N)
      (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates bs (D.filtration.squareLattice D.lattice))
      (hout : bchSubgroupCoordinates bs (D.filtration.squareLattice D.lattice) ⊆ denominatorGrid N),
      let Q := D.filtration.squareFiltration.topQuotientModel bs v hls
        (D.filtration.squareLattice D.lattice) N hN hin hout
      ∃ S : Q.Niltest w,
        S.orbit = D.filtration.squareFiltration.realQuotientPolynomialOrbit
          (D.filtration.squareFiltration.layerIdeal (s + 1)) (t := s) le_rfl q ∧
        (∀ z : D.filtration.squareFiltration.realification.Group,
          S.observable (QuotientGroup.mk (D.filtration.squareFiltration.realQuotientStepHom
            (D.filtration.squareFiltration.layerIdeal (s + 1)) (t := s) le_rfl z)) =
            D.filtration.realSquareObservable D.lattice ε T.observable (QuotientGroup.mk z)) ∧
        S.normBound = T.normBound ^ 2 ∧
        S.ComplexityLE (normalizedSquareComplexityBudget a b c p) ∧
        ∀ x : σ → ℤ, S.eval x = D.filtration.realSquareObservable D.lattice ε T.observable
          (QuotientGroup.mk (D.filtration.squareFiltration.realification.polynomialOrbitEval w x q)) := by
  obtain ⟨e, ω, hF, N, hN, hin, hout, _, _, hconstruct⟩ :=
    D.exists_uniform_square_niltest_with_budget T hp hT a b c hrec
  obtain ⟨S, hS⟩ := hconstruct ε q χ hvert A hA hALip
  exact ⟨_, D.filtration.squareFinBasis e ω (hF 2), squareFinWeight ω,
    D.filtration.squareFinBasis_layers e ω hF, N, hN, hin, hout, S, hS⟩

theorem exists_square_niltest_with_budget {w : σ → ℕ} (T : D.Niltest w)
    {p : ℝ} (hp : 0 ≤ p) (hT : T.ComplexityLE p) (a b c : ℕ)
    (hrec : ∀ (m n H : ℕ) (ℓ B : ℝ≥0) (r : ℝ),
      0 ≤ r → (m : ℝ) ≤ r → (n : ℝ) ≤ r → (H : ℝ) ≤ Real.exp r →
      (ℓ : ℝ) ≤ Real.exp r → (B : ℝ) ≤ Real.exp r →
      (rationalReconstructionLipschitzBound s m n H ℓ B : ℝ) ≤ Real.exp ((r + c) ^ c))
    (ε : D.RealGroup) (q : D.filtration.squareFiltration.realification.PolynomialOrbit w)
    (χ : D.RealGroup → CircleFourier.Circle)
    (hvert : ∀ z ∈ D.filtration.realification.subgroup (s + 1), ∀ x,
      T.observable (z • x) = character (χ z) * T.observable x)
    (A : ℝ≥0) (hA : (A : ℝ) ≤ Real.exp (normalizedSquareLeftBudget a b p))
    (hALip : letI := D.metricSpace; LipschitzWith A (fun x : D.Space => ε • x)) :
    ∃ (m : ℕ) (bs : Basis (Fin m) ℚ D.filtration.squareLieSubalgebra) (v : Fin m → ℕ)
      (hls : ∀ j, D.filtration.squareFiltration.layer j = Submodule.span ℚ (bs '' {i | j ≤ v i}))
      (N : ℕ) (hN : 0 < N)
      (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates bs (D.filtration.squareLattice D.lattice))
      (hout : bchSubgroupCoordinates bs (D.filtration.squareLattice D.lattice) ⊆ denominatorGrid N),
      let Q := D.filtration.squareFiltration.topQuotientModel bs v hls
        (D.filtration.squareLattice D.lattice) N hN hin hout
      ∃ S : Q.Niltest w, S.normBound = T.normBound ^ 2 ∧
        S.ComplexityLE (normalizedSquareComplexityBudget a b c p) ∧
        ∀ x : σ → ℤ, S.eval x = D.filtration.realSquareObservable D.lattice ε T.observable
          (QuotientGroup.mk (D.filtration.squareFiltration.realification.polynomialOrbitEval w x q)) := by
  obtain ⟨m, bs, v, hls, N, hN, hin, hout, S, _, _, hS⟩ :=
    D.exists_square_niltest_with_budget_and_orbit T hp hT a b c hrec ε q χ hvert A hA hALip
  exact ⟨m, bs, v, hls, N, hN, hin, hout, S, hS⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieFiltration NilpotentLieBCHGroup CircleFourier
open scoped TensorProduct NNReal

theorem exists_specified_square_niltest (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {d m : ℕ}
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
      (b : Basis (Fin m) ℚ L) (v : Fin m → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ v i}))
      (N : ℕ) (hN : 0 < N)
      (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates
        (D.filtration.squareFinBasis b v (hF 2)) (D.filtration.squareLattice D.lattice))
      (hout : bchSubgroupCoordinates (D.filtration.squareFinBasis b v (hF 2))
        (D.filtration.squareLattice D.lattice) ⊆ denominatorGrid N)
      {ω : σ → ℕ} (T : D.Niltest ω) {p : ℝ},
      0 ≤ p → T.ComplexityLE p →
      (D.filtration.squareFiltration.ofAdaptedBasis
        (D.filtration.squareFinBasis b v (hF 2)) (squareFinWeight v)
        (D.filtration.squareFinBasis_layers b v hF)
        (D.filtration.squareLattice D.lattice) N hN hin hout).GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (D.basis.repr (b i) j) ≤ p) →
      ∀ η : D.RealGroup, (∀ i, |(D.basis.baseChange ℝ).repr η.coord i| ≤ Real.exp p) →
      ∀ (q : D.filtration.squareFiltration.realification.PolynomialOrbit ω)
        (χ : D.RealGroup → CircleFourier.Circle),
      (∀ z ∈ D.filtration.realification.subgroup (s + 1), ∀ x,
        T.observable (z • x) = character (χ z) * T.observable x) →
      let Q := D.filtration.squareFiltration.topQuotientModel
        (D.filtration.squareFinBasis b v (hF 2)) (squareFinWeight v)
        (D.filtration.squareFinBasis_layers b v hF)
        (D.filtration.squareLattice D.lattice) N hN hin hout
      ∃ S : Q.Niltest ω,
        S.orbit = D.filtration.squareFiltration.realQuotientPolynomialOrbit
          (D.filtration.squareFiltration.layerIdeal (s + 1)) (t := s) le_rfl q ∧
        (∀ z : D.filtration.squareFiltration.realification.Group,
          S.observable (QuotientGroup.mk (D.filtration.squareFiltration.realQuotientStepHom
            (D.filtration.squareFiltration.layerIdeal (s + 1)) (t := s) le_rfl z)) =
            D.filtration.realSquareObservable D.lattice η T.observable (QuotientGroup.mk z)) ∧
        S.normBound = T.normBound ^ 2 ∧ S.ComplexityLE ((p + C) ^ C) ∧
        ∀ x : σ → ℤ, S.eval x = D.filtration.realSquareObservable D.lattice η T.observable
          (QuotientGroup.mk (D.filtration.squareFiltration.realification.polynomialOrbitEval ω x q)) := by
  obtain ⟨A, _, hobs⟩ := exists_specified_square_observable_lipschitz s
  obtain ⟨B, _, hrec⟩ := exists_rationalReconstructionLipschitzBound_exp s
  let X : Polynomial ℕ := Polynomial.X
  let U := X + 1 + (X + Polynomial.C A) ^ A + 2 * X
  let P := X + 2 * X + (U + Polynomial.C B) ^ B + 4
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ d m _ _ _ _ D _ _ _ _ _ _ _ _ b v hF N hN hin hout ω T p hp hT hV hb η hη q χ hvert
  let bs := D.filtration.squareFinBasis b v (hF 2)
  let vs := squareFinWeight v
  let hls := D.filtration.squareFinBasis_layers b v hF
  let Q := D.filtration.squareFiltration.topQuotientModel bs vs hls
    (D.filtration.squareLattice D.lattice) N hN hin hout
  have hQ : Q.GeometryComplexityLE p :=
    D.filtration.squareFiltration.topQuotientModel_geometry bs vs hls
      (D.filtration.squareLattice D.lattice) N hN hin hout hp hV
  obtain ⟨ℓ, hℓ, hℓLip⟩ := hobs D b v (hF 2) N hN hout T hp hT hV.1 hb η hη
  let H := ⌈Real.exp p⌉₊
  have he (i j) : RationalHeightLE (Q.basis.repr
      (lieQuotientMap (D.filtration.squareFiltration.layerIdeal (s + 1)) (bs j)) i) H := by
    exact (quotientFinBasis_projection_height bs
      (D.filtration.squareFiltration.layerIdeal (s + 1)) {i | s + 1 ≤ vs i}
      (hls (s + 1)) j i).mono (one_le_ceil_exp p)
  obtain ⟨S, horbit, hobservable, hnorm, hlip, hval⟩ :=
    D.filtration.exists_square_quotient_niltest_with_orbit D.lattice bs vs hls N hN hin hout
      ω q η T.observable χ hvert ℓ T.normBound hℓLip T.norm_le H (one_le_ceil_exp p) he
      (fun i j k => rationalHeightLE_ceil_exp (hQ.2.2.1 i j k))
  have hB : (T.normBound : ℝ) ≤ Real.exp p := by
    have h := T.observable_budget hT
    linarith [T.lipBound.coe_nonneg]
  have hB2 : ((T.normBound ^ 2 : ℝ≥0) : ℝ) ≤ Real.exp (2 * p) := by
    rw [NNReal.coe_pow]
    calc
      _ ≤ (Real.exp p) ^ 2 := pow_le_pow_left₀ T.normBound.coe_nonneg hB 2
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  let r := p + 1 + (p + A) ^ A + 2 * p
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hp1r : p + 1 ≤ r := by dsimp [r]; linarith [pow_nonneg (by positivity : 0 ≤ p + A) A]
  have hAr : (p + A) ^ A ≤ r := by dsimp [r]; linarith
  have h2pr : 2 * p ≤ r := by dsimp [r]; linarith [pow_nonneg (by positivity : 0 ≤ p + A) A]
  have hlipBound : (S.lipBound : ℝ) ≤ Real.exp ((r + B) ^ B) := by
    rw [hlip]
    apply hrec _ _ H ℓ (T.normBound ^ 2) r hr
    · simpa only [Fintype.card_fin] using hV.1.trans (by linarith : p ≤ r)
    · exact hQ.1.trans (by linarith)
    · exact (ceil_exp_le_exp_add_one hp).trans (Real.exp_le_exp.mpr hp1r)
    · exact hℓ.trans (Real.exp_le_exp.mpr hAr)
    · exact hB2.trans (Real.exp_le_exp.mpr h2pr)
  have hnormBound : (S.normBound : ℝ) ≤ Real.exp (2 * p) := by rw [hnorm]; exact hB2
  have hlog := niltest_log_bound_of_exp S.normBound S.lipBound
    (by linarith : 0 ≤ 2 * p) (by positivity : 0 ≤ (r + B) ^ B) hnormBound hlipBound
  have hcost : p + 2 * p + (r + B) ^ B + 4 ≤ (p + C) ^ C := by
    simpa [X, U, P, r, Polynomial.eval₂_pow] using hbudget p hp
  refine ⟨S, horbit, hobservable, hnorm, ?_, hval⟩
  refine ⟨hQ.mono Q (by linarith [pow_nonneg (by positivity : 0 ≤ r + B) B]), ?_⟩
  exact hlog.trans (by linarith)

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieFiltration NilpotentLieBCHGroup CircleFourier
open scoped TensorProduct NNReal

theorem exists_prescribed_two_shift_square_niltest (s k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {d m : ℕ}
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
      (b : Basis (Fin m) ℚ L) (v : Fin m → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ v i}))
      (M : ℕ) (hM : 0 < M)
      (hin : scaledIntegerGrid M ⊆ bchSubgroupCoordinates
        (D.filtration.squareFinBasis b v (hF 2)) (D.filtration.squareLattice D.lattice))
      (hout : bchSubgroupCoordinates (D.filtration.squareFinBasis b v (hF 2))
        (D.filtration.squareLattice D.lattice) ⊆ denominatorGrid M)
      {ω : σ → ℕ} (T : D.Niltest ω) {p : ℝ},
      0 ≤ p → T.ComplexityLE p →
      (D.filtration.squareFiltration.ofAdaptedBasis
        (D.filtration.squareFinBasis b v (hF 2)) (squareFinWeight v)
        (D.filtration.squareFinBasis_layers b v hF)
        (D.filtration.squareLattice D.lattice) M hM hin hout).GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (D.basis.repr (b i) j) ≤ p) →
      ∀ (a b₀ : σ → ℤ) (η γ : D.RealGroup), γ ∈ D.realLattice →
      (∀ i, |(D.basis.baseChange ℝ).repr η.coord i| ≤ Real.exp ((p + 2) ^ k)) →
      ∀ (rSq : D.filtration.squareFiltration.realification.PolynomialOrbit ω)
        (χ : D.RealGroup → CircleFourier.Circle),
      (∀ z ∈ D.filtration.realification.subgroup (s + 1), ∀ x,
        T.observable (z • x) = character (χ z) * T.observable x) →
      (∀ x : σ → ℤ,
        D.filtration.realSquareFstHom
          (D.filtration.squareFiltration.realification.polynomialOrbitEval ω x rSq) =
            η⁻¹ * D.filtration.realification.polynomialOrbitEval ω (x + a) T.orbit * γ⁻¹ ∧
        D.filtration.realSquareSndHom
          (D.filtration.squareFiltration.realification.polynomialOrbitEval ω x rSq) =
            D.filtration.realification.polynomialOrbitEval ω (x + b₀) T.orbit) →
      let Q := D.filtration.squareFiltration.topQuotientModel
        (D.filtration.squareFinBasis b v (hF 2)) (squareFinWeight v)
        (D.filtration.squareFinBasis_layers b v hF)
        (D.filtration.squareLattice D.lattice) M hM hin hout
      ∃ S : Q.Niltest ω,
        S.orbit = D.filtration.squareFiltration.realQuotientPolynomialOrbit
          (D.filtration.squareFiltration.layerIdeal (s + 1)) (t := s) le_rfl rSq ∧
        S.normBound = T.normBound ^ 2 ∧ S.ComplexityLE ((p + C) ^ C) ∧
        ∀ x : σ → ℤ, S.eval x = T.eval (x + a) * star (T.eval (x + b₀)) := by
  let A : ℕ := Classical.choose (exists_specified_square_niltest s)
  have hconstruct := @(Classical.choose_spec (exists_specified_square_niltest s)).2
  let X : Polynomial ℕ := Polynomial.X
  let V := X + (X + 2) ^ k
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (V + (V + Polynomial.C A) ^ A)
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ d m _ _ _ _ D _ _ _ _ _ _ _ _ b v hF M hM hin hout ω T p hp hT hV hb
    a b₀ η γ hγ hη rSq χ hvert hnorm
  let V₀ := D.filtration.squareFiltration.ofAdaptedBasis
    (D.filtration.squareFinBasis b v (hF 2)) (squareFinWeight v)
    (D.filtration.squareFinBasis_layers b v hF) (D.filtration.squareLattice D.lattice) M hM hin hout
  let t := p + (p + 2) ^ k
  have hpt : p ≤ t := le_add_of_nonneg_right (pow_nonneg (by positivity) _)
  have hkt : (p + 2) ^ k ≤ t := le_add_of_nonneg_left hp
  have ht : 0 ≤ t := hp.trans hpt
  have hbound : (t + A) ^ A ≤ (p + C) ^ C := by
    have hh : t + (t + A) ^ A ≤ (p + C) ^ C := by
      simpa [X, V, t, Polynomial.eval₂_pow] using hbudget p hp
    linarith
  obtain ⟨S, hSo, _, hSn, hSc, hSeval⟩ := hconstruct D b v hF M hM hin hout T ht
    (hT.mono hpt) (hV.mono V₀ hpt) (fun i j => (hb i j).trans hpt) η
    (fun i => (hη i).trans (Real.exp_le_exp.mpr hkt)) rSq χ hvert
  refine ⟨S, hSo, hSn, hSc.mono hbound, ?_⟩
  intro x
  exact (hSeval x).trans (D.filtration.realSquareObservable_recovers_product D.lattice η γ
    (D.filtration.realification.polynomialOrbitEval ω (x + a) T.orbit)
    (D.filtration.realification.polynomialOrbitEval ω (x + b₀) T.orbit) hγ T.observable
    (D.filtration.squareFiltration.realification.polynomialOrbitEval ω x rSq)
    (hnorm x).1 (hnorm x).2)

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3

open Module NilpotentLieFiltration NilpotentLieBCHGroup VectorPolynomial CircleFourier
open scoped TensorProduct NNReal

universe uσ uι uL

def NativeSquareNiltestSpec (s C : ℕ) : Prop :=
  ∀ {σ : Type uσ} {ι : Type uι} {L : Type uL}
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
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (_hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (p : ℝ) (_hp : 0 ≤ p) (T : D.Niltest (fun _ : σ => 1)) (_hT : T.ComplexityLE p)
    (g : D.filtration.RealAdaptedPolynomialGroup (fun _ : σ => 1))
    (_hg : D.filtration.nativePolynomialOrbit (fun _ => 1) g = T.orbit)
    (χ : D.RealGroup → CircleFourier.Circle)
    (_hvert : ∀ z ∈ D.filtration.realification.subgroup (s + 1), ∀ x,
      T.observable (z • x) = character (χ z) * T.observable x) (h : σ → ℤ),
    ∃ ε γ : D.RealGroup, γ ∈ D.realLattice ∧
      (∀ i, |(D.basis.baseChange ℝ).repr ε.coord i| ≤ Real.exp ((p + C) ^ C)) ∧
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
        ∃ (m : ℕ) (bs : Basis (Fin m) ℚ D.filtration.squareLieSubalgebra) (v : Fin m → ℕ)
          (hls : ∀ j, D.filtration.squareFiltration.layer j = Submodule.span ℚ (bs '' {i | j ≤ v i}))
          (N : ℕ) (hN : 0 < N)
          (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates bs (D.filtration.squareLattice D.lattice))
          (hout : bchSubgroupCoordinates bs (D.filtration.squareLattice D.lattice) ⊆ denominatorGrid N),
          let Q := D.filtration.squareFiltration.topQuotientModel bs v hls
            (D.filtration.squareLattice D.lattice) N hN hin hout
          ∃ S : Q.Niltest (fun _ : σ => 1),
            S.orbit = D.filtration.squareFiltration.nativeReducedPolynomialOrbit (fun _ => 1) r ∧
            (∀ z : D.filtration.squareFiltration.realification.Group,
              S.observable (QuotientGroup.mk (D.filtration.squareFiltration.realQuotientStepHom
                (D.filtration.squareFiltration.layerIdeal (s + 1)) (t := s) le_rfl z)) =
                D.filtration.realSquareObservable D.lattice ε T.observable (QuotientGroup.mk z)) ∧
            S.normBound = T.normBound ^ 2 ∧ S.ComplexityLE ((p + C) ^ C) ∧
            ∀ x : σ → ℤ, S.eval x = T.eval (fun i => x i + h i) * star (T.eval x)

theorem exists_native_square_niltest (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ NativeSquareNiltestSpec.{uσ, uι, uL} s C := by
  obtain ⟨a, _, hnorm⟩ := exists_native_normalized_square.{uσ, uι, uL} s
  obtain ⟨b, _, hleft⟩ := exists_bounded_normalization_left_lipschitz (s + 1) a
  obtain ⟨c, _, hrec⟩ := exists_rationalReconstructionLipschitzBound_exp s
  obtain ⟨c₀, _, hbudget⟩ := exists_normalizedSquareComplexityBudget_bound a b c
  let P : Polynomial ℕ := (Polynomial.X + 1 + Polynomial.C a) ^ a +
    (Polynomial.X + Polynomial.C c₀) ^ c₀
  obtain ⟨C, hC, hfinal⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro σ ι L _ _ _ d _ _ _ _ D _ _ _ _ _ _ _ _ e ω hF p hp T hT g hg χ hvert h
  have hsum : (p + 1 + a) ^ a + (p + c₀) ^ c₀ ≤ (p + C) ^ C := by
    simpa [P, Polynomial.eval₂_pow] using hfinal p hp
  have hεC : (p + 1 + a) ^ a ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ (p + c₀) ^ c₀)).trans hsum
  have hSC : (p + c₀) ^ c₀ ≤ (p + C) ^ C :=
    (le_add_of_nonneg_left (by positivity : 0 ≤ (p + 1 + a) ^ a)).trans hsum
  obtain ⟨ε, γ, hγ, hε, r, hf, hs, hderivative⟩ :=
    hnorm D e ω hF p hp hT.1 (fun i => (h i : ℚ)) g
  let q := D.filtration.squareFiltration.nativePolynomialOrbit (fun _ : σ => 1) r
  obtain ⟨A, _, hA, hALip⟩ := hleft D p hp hT.1
  obtain ⟨m, bs, v, hls, N, hN, hin, hout, S, hOrbit, hObs, hSB, hS, hSval⟩ :=
    D.exists_square_niltest_with_budget_and_orbit T hp hT a b c hrec ε q χ hvert A hA (hALip ε hε)
  refine ⟨ε, γ, hγ, (fun i => (hε i).trans (Real.exp_le_exp.mpr hεC)), r, hf, hs, ?_,
    m, bs, v, hls, N, hN, hin, hout, S, hOrbit, hObs, hSB, hS.mono ((hbudget p hp).trans hSC), ?_⟩
  · simpa only [Rat.cast_intCast] using hderivative
  · intro x
    rw [hSval x]
    have hproduct := D.filtration.nativeNormalizedSquareObservable_product (fun _ => 1)
      D.lattice h ε γ hγ T.observable g r hf hs x
    rw [hg] at hproduct
    exact hproduct

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.ShiftFailurePositiveBasis
noncomputable section
namespace OAI

section

namespace Erdos3

theorem positive_basis_error_bound (p v : ℝ) :
    2 * Real.exp p * Real.exp (-(2 * p + 8)) +
      Real.exp v * Real.exp (-(v + p + 8)) ≤ Real.exp (-p) / 2 := by
  have hfirst : Real.exp p * Real.exp (-(2 * p + 8)) = Real.exp (-p) * Real.exp (-8) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hsecond : Real.exp v * Real.exp (-(v + p + 8)) = Real.exp (-p) * Real.exp (-8) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have h6 : 6 * Real.exp (-8) ≤ 1 := by
    calc
      6 * Real.exp (-8) ≤ Real.exp 8 * Real.exp (-8) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (8 : ℝ)]) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; norm_num
  rw [mul_assoc (2 : ℝ), hfirst, hsecond]
  have hmul := mul_le_mul_of_nonneg_left h6 (Real.exp_pos (-p)).le
  nlinarith

theorem exists_positive_basis_precision :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → ∃ q rho tau : ℝ,
      p ≤ q ∧ q ≤ (p + C) ^ C ∧ verticalDecompositionBudget q ≤ (p + C) ^ C ∧
      0 < rho ∧ rho⁻¹ ≤ Real.exp q ∧ 0 < tau ∧ Real.exp (-((p + C) ^ C)) ≤ tau ∧
      2 * Real.exp p * rho + Real.exp (verticalDecompositionBudget q) * tau ≤ Real.exp (-p) / 2 := by
  obtain ⟨c, _, hvertical⟩ := exists_verticalDecompositionBudget_bound
  let X : Polynomial ℕ := Polynomial.X
  let Q := 2 * X + 8
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (Q + (Q + Polynomial.C c) ^ c + X + 8)
  refine ⟨C, hC, ?_⟩
  intro p hp
  let q := 2 * p + 8
  have hpq : p ≤ q := by dsimp [q]; linarith
  have hq0 : 0 ≤ q := hp.trans hpq
  have hv0 := verticalDecompositionBudget_nonneg hq0
  have hb : q + (q + c) ^ c + p + 8 ≤ (p + C) ^ C := by
    simpa [X, Q, q, Polynomial.eval₂_pow] using hbudget p hp
  have hv := hvertical q hq0
  have hpow : 0 ≤ (q + c) ^ c := by positivity
  have hqC : q ≤ (p + C) ^ C := by linarith
  have hvC : verticalDecompositionBudget q + p + 8 ≤ (p + C) ^ C := by linarith
  refine ⟨q, Real.exp (-q), Real.exp (-(verticalDecompositionBudget q + p + 8)),
    hpq, hqC, by linarith, Real.exp_pos _, ?_, Real.exp_pos _, ?_, ?_⟩
  · rw [Real.exp_neg, inv_inv]
  · exact Real.exp_le_exp.mpr (neg_le_neg hvC)
  · exact positive_basis_error_bound p (verticalDecompositionBudget q)

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open Module CircleFourier
open scoped TensorProduct BigOperators

theorem exists_quantitative_positive_basis :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {D : RationalFilteredNilmanifold L s d} (T : D.Niltest (fun _ : Unit => 1))
      {p : ℝ}, 0 ≤ p → T.UnitIntervalValued → T.ComplexityLE p → T.normBound ≤ 1 →
      ∀ {N : ℕ} [NeZero N] (weight : ZMod N → ℂ), (∀ x, ‖weight x‖ ≤ Real.exp p) →
      ∃ (m : ℕ) (eta : Fin m → L →ₗ[ℚ] ℚ) (U : Fin m → D.Niltest (fun _ : Unit => 1))
        (S : D.Niltest (fun _ : Unit => 1)),
        m ≤ d ∧
        (∀ j i, rationalLogHeight (eta j (D.basis i)) ≤ (p + C) ^ C) ∧
        (∀ j, (U j).ComplexityLE ((p + C) ^ C) ∧ (U j).orbit = T.orbit ∧ (U j).normBound ≤ 1) ∧
        (∀ j z, z ∈ D.filtration.realification.subgroup s → ∀ x,
          (U j).observable (z • x) =
            character ((realifyFunctional (eta j) z.coord : ℝ) : CircleFourier.Circle) * (U j).observable x) ∧
        (∀ j, Real.exp (-((p + C) ^ C)) < ‖𝔼 n, weight n * (U j).evalCyclic N (fun _ => n)‖) ∧
        LinearIndependent ℚ (fun j => (eta j).comp (D.filtration.layer s).subtype) ∧
        S.UnitIntervalValued ∧ S.ComplexityLE ((p + C) ^ C) ∧ S.orbit = T.orbit ∧
        (∀ z : D.RealGroup, z ∈ D.filtration.realification.subgroup s →
          (∀ j, realifyFunctional (eta j) z.coord = 0) → ∀ x, S.observable (z • x) = S.observable x) ∧
        ‖(𝔼 n, weight n * T.evalCyclic N (fun _ => n)) -
          (𝔼 n, weight n * S.evalCyclic N (fun _ => n))‖ ≤ Real.exp (-p) / 2 := by
  obtain ⟨C, hC, hprecision⟩ := exists_positive_basis_precision
  refine ⟨C, hC, ?_⟩
  intro L _ _ s d _ _ _ _ D T p hp hT hTc hcap N _ weight hweight
  obtain ⟨q, rho, tau, hpq, hqC, hvC, hrho, hrhoq, htau, htauC, hsmall⟩ := hprecision p hp
  obtain ⟨J, inst, hresult⟩ := T.exists_bounded_positive_fourier_basis (hp.trans hpq)
    hT (hTc.mono hpq) hcap hrho hrhoq htau.le (Real.exp_pos p).le weight hweight
  let := inst
  obtain ⟨eta, U, S, m, indices, _, hheight, hU, hvert, hmd, hcorr, hlin, hS, hSc, hSo, hinv, herr⟩ := hresult
  exact ⟨m, (fun j => eta (indices j)), (fun j => U (indices j)), S, hmd,
    (fun j i => (hheight (indices j) i).trans hvC),
    (fun j => ⟨(hU (indices j)).1.mono hqC, (hU (indices j)).2⟩),
    (fun j => hvert (indices j)), (fun j => htauC.trans_lt (hcorr j)), hlin,
    hS, hSc.mono hqC, hSo, hinv, herr.trans hsmall⟩

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3

theorem positive_violation_of_norm_sub_le {a b : ℂ} {delta error : ℝ}
    (hviolation : delta < a.re) (herror : ‖a - b‖ ≤ error) (hsmall : error ≤ delta / 2) :
    delta / 2 < b.re := by
  have h := Complex.re_le_norm (a - b)
  rw [Complex.sub_re] at h
  linarith

namespace RationalFilteredNilmanifold

open Module CircleFourier
open scoped TensorProduct BigOperators

theorem exists_common_positive_basis :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {G L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) (H : Finset G), H.Nonempty →
      ∀ (T : G → D.Niltest (fun _ : Unit => 1)) {p delta : ℝ}, 0 ≤ p →
      Real.exp (-p) ≤ delta →
      (∀ h ∈ H, (T h).UnitIntervalValued) →
      (∀ h ∈ H, (T h).ComplexityLE p) → (∀ h ∈ H, (T h).normBound ≤ 1) →
      ∀ {N : ℕ} [NeZero N] (weight : G → ZMod N → ℂ),
      (∀ h ∈ H, ∀ n, ‖weight h n‖ ≤ Real.exp p) →
      (∀ h ∈ H, delta < (𝔼 n, weight h n * (T h).evalCyclic N (fun _ => n)).re) →
      ∃ (m : ℕ) (H' : Finset G) (eta : G → Fin m → L →ₗ[ℚ] ℚ)
        (U : G → Fin m → D.Niltest (fun _ : Unit => 1)) (S : G → D.Niltest (fun _ : Unit => 1)),
        m ≤ d ∧ H' ⊆ H ∧ H'.Nonempty ∧ Real.exp (-((p + C) ^ C)) * H.card ≤ (H'.card : ℝ) ∧
        ∀ h ∈ H',
          (∀ j i, rationalLogHeight (eta h j (D.basis i)) ≤ (p + C) ^ C) ∧
          (∀ j, (U h j).ComplexityLE ((p + C) ^ C) ∧ (U h j).orbit = (S h).orbit ∧ (U h j).normBound ≤ 1) ∧
          (∀ j z, z ∈ D.filtration.realification.subgroup s → ∀ x,
            (U h j).observable (z • x) = character
              ((realifyFunctional (eta h j) z.coord : ℝ) : CircleFourier.Circle) * (U h j).observable x) ∧
          (∀ j, Real.exp (-((p + C) ^ C)) < ‖𝔼 n, weight h n * (U h j).evalCyclic N (fun _ => n)‖) ∧
          LinearIndependent ℚ (fun j => (eta h j).comp (D.filtration.layer s).subtype) ∧
          (S h).UnitIntervalValued ∧ (S h).ComplexityLE ((p + C) ^ C) ∧ (S h).orbit = (T h).orbit ∧
          (∀ z : D.RealGroup, z ∈ D.filtration.realification.subgroup s →
            (∀ j, realifyFunctional (eta h j) z.coord = 0) → ∀ x,
              (S h).observable (z • x) = (S h).observable x) ∧
          delta / 2 < (𝔼 n, weight h n * (S h).evalCyclic N (fun _ => n)).re := by
  classical
  obtain ⟨c, _, hbasis⟩ := Niltest.exists_quantitative_positive_basis
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (X + (X + Polynomial.C c) ^ c + 1)
  refine ⟨C, hC, ?_⟩
  intro G L _ _ s d _ _ _ _ D H hH T p delta hp hdelta hT hTc hcap N _ weight hweight hviolation
  obtain ⟨hbase, hhbase⟩ := hH
  let pick (h : G) := if h ∈ H then h else hbase
  have hpick (h : G) : pick h ∈ H := by
    dsimp only [pick]
    split_ifs with hh
    · exact hh
    · exact hhbase
  have hchoices (h : G) := hbasis (T (pick h)) hp (hT _ (hpick h)) (hTc _ (hpick h))
    (hcap _ (hpick h)) (weight (pick h)) (hweight _ (hpick h))
  choose m eta U S hm hheight hU hvert hcorr hlin hS hSc hSo hinv herr using hchoices
  have hd : (d : ℝ) ≤ p := (hTc hbase hhbase).1.1
  have hpexp : p ≤ Real.exp p := by linarith [Real.add_one_le_exp p]
  obtain ⟨a, _, H', hsub, ha, hsame, hlarge⟩ :=
    exists_common_bounded_moduli H ⟨hbase, hhbase⟩ (fun h (_ : Unit) => m h) hp
      (fun h _ _ => ((Nat.cast_le.mpr (hm h)).trans hd).trans hpexp)
  let index (h : G) (hh : h ∈ H') : Fin (m a) ≃ Fin (m h) :=
    (finCongr (congrFun (hsame h hh) ())).symm
  let eta' (h : G) (j : Fin (m a)) : L →ₗ[ℚ] ℚ :=
    if hh : h ∈ H' then eta h (index h hh j) else 0
  let U' (h : G) (j : Fin (m a)) : D.Niltest (fun _ : Unit => 1) :=
    if hh : h ∈ H' then U h (index h hh j) else Niltest.const D (fun _ => 1) 0
  have hbud : p + (p + c) ^ c + 1 ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  have hcC : (p + c) ^ c ≤ (p + C) ^ C := by linarith
  have hpC : p + 1 ≤ (p + C) ^ C := by
    have hn : 0 ≤ (p + c) ^ c := by positivity
    linarith
  have hlarge' : Real.exp (-(p + 1)) * H.card ≤ (H'.card : ℝ) := by
    simpa only [Fintype.card_unit, Nat.cast_one, mul_one] using hlarge
  refine ⟨m a, H', eta', U', S, hm a, hsub, ⟨a, ha⟩,
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hpC))
      (Nat.cast_nonneg _)).trans hlarge', ?_⟩
  intro h hh
  have hpickh : pick h = h := ite_eq_left (hsub hh)
  simp only [eta', U', dite_eq_left hh]
  refine ⟨(fun j i => (hheight h (index h hh j) i).trans hcC), ?_,
    (fun j => hvert h (index h hh j)), ?_, ?_, hS h, (hSc h).mono hcC, ?_, ?_, ?_⟩
  · intro j
    exact ⟨(hU h (index h hh j)).1.mono hcC,
      (hU h (index h hh j)).2.1.trans (hSo h).symm, (hU h (index h hh j)).2.2⟩
  · intro j
    have ht := (Real.exp_le_exp.mpr (neg_le_neg hcC)).trans_lt (hcorr h (index h hh j))
    simpa only [hpickh] using ht
  · exact (hlin h).comp (index h hh) (index h hh).injective
  · simpa only [hpickh] using hSo h
  · intro z hz hzero x
    apply hinv h z hz _ x
    intro i
    obtain ⟨j, rfl⟩ := (index h hh).surjective i
    exact hzero j
  · have he : ‖(𝔼 n, weight h n * (T h).evalCyclic N (fun _ => n)) -
        (𝔼 n, weight h n * (S h).evalCyclic N (fun _ => n))‖ ≤ Real.exp (-p) / 2 := by
      simpa only [hpickh] using herr h
    exact positive_violation_of_norm_sub_le (hviolation h (hsub hh)) he (by linarith)

end RationalFilteredNilmanifold
end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module CircleFourier
open scoped TensorProduct BigOperators

theorem exists_common_model_positive_basis (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {G : Type*} {L : G → Type*}
      [∀ h, LieRing (L h)] [∀ h, LieAlgebra ℚ (L h)]
      [∀ h, TopologicalSpace (ℝ ⊗[ℚ] L h)] [∀ h, IsTopologicalAddGroup (ℝ ⊗[ℚ] L h)]
      [∀ h, ContinuousSMul ℝ (ℝ ⊗[ℚ] L h)] [∀ h, T2Space (ℝ ⊗[ℚ] L h)] {d : G → ℕ}
      (D : ∀ h, RationalFilteredNilmanifold (L h) s (d h))
      (T : ∀ h, (D h).Niltest (fun _ : Unit => 1)) (H : Finset G), H.Nonempty →
      ∀ {p delta : ℝ}, 0 ≤ p → Real.exp (-p) ≤ delta → (∀ h, (T h).ComplexityLE p) →
      (∀ h ∈ H, (T h).UnitIntervalValued) →
      ∀ {N : ℕ} [NeZero N] (weight : G → ZMod N → ℂ),
      (∀ h ∈ H, ∀ n, ‖weight h n‖ ≤ Real.exp p) →
      (∀ h ∈ H, delta < (𝔼 n, weight h n * (T h).evalCyclic N (fun _ => n)).re) →
      ∃ h₀ ∈ H, ∃ E : RationalFilteredNilmanifold (L h₀) s (d h₀),
        E.GeometryComplexityLE ((p + C) ^ C) ∧
        ∃ (m : ℕ) (H' : Finset G) (eta : G → Fin m → L h₀ →ₗ[ℚ] ℚ)
          (U : G → Fin m → E.Niltest (fun _ : Unit => 1)) (S : G → E.Niltest (fun _ : Unit => 1)),
          m ≤ d h₀ ∧ H' ⊆ H ∧ H'.Nonempty ∧ Real.exp (-((p + C) ^ C)) * H.card ≤ (H'.card : ℝ) ∧
          ∀ h ∈ H',
            (∀ j i, rationalLogHeight (eta h j (E.basis i)) ≤ (p + C) ^ C) ∧
            (∀ j, (U h j).ComplexityLE ((p + C) ^ C) ∧ (U h j).orbit = (S h).orbit ∧ (U h j).normBound ≤ 1) ∧
            (∀ j z, z ∈ E.filtration.realification.subgroup s → ∀ x,
              (U h j).observable (z • x) = character
                ((realifyFunctional (eta h j) z.coord : ℝ) : CircleFourier.Circle) * (U h j).observable x) ∧
            (∀ j, Real.exp (-((p + C) ^ C)) < ‖𝔼 n, weight h n * (U h j).evalCyclic N (fun _ => n)‖) ∧
            LinearIndependent ℚ (fun j => (eta h j).comp (E.filtration.layer s).subtype) ∧
            (S h).UnitIntervalValued ∧ (S h).ComplexityLE ((p + C) ^ C) ∧
            (∀ z : E.RealGroup, z ∈ E.filtration.realification.subgroup s →
              (∀ j, realifyFunctional (eta h j) z.coord = 0) → ∀ x,
                (S h).observable (z • x) = (S h).observable x) ∧
            delta / 2 < (𝔼 n, weight h n * (S h).evalCyclic N (fun _ => n)).re := by
  classical
  obtain ⟨c, _, hmodels⟩ := exists_common_variable_dimension_niltest_model s
  obtain ⟨k, _, hbases⟩ := exists_common_positive_basis
  let X : Polynomial ℕ := Polynomial.X
  let Q := X + 1 + (X + 1 + Polynomial.C c) ^ c + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (Q + (Q + Polynomial.C k) ^ k)
  refine ⟨C, hC, ?_⟩
  intro G L _ _ _ _ _ _ d D T H hH p delta hp hdelta hTc hT N _ weight hweight hviolation
  let T₀ : ∀ h, (D h).Niltest (fun _ : Unit => 1) := fun h =>
    if hh : h ∈ H then (T h).withUnitBound (hT h hh).norm_le_one else T h
  have hTc₀ (h) : (T₀ h).ComplexityLE (p + 1) := by
    by_cases hh : h ∈ H
    · simpa only [T₀, dite_eq_left hh] using
        (T h).withUnitBound_complexity (hT h hh).norm_le_one (hTc h)
    · simpa only [T₀, dite_eq_right hh] using (hTc h).mono (by linarith : p ≤ p + 1)
  have hT₀ (h) (hh : h ∈ H) : (T₀ h).UnitIntervalValued := by
    simp only [T₀, dite_eq_left hh]
    exact hT h hh
  have hcap₀ (h) (hh : h ∈ H) : (T₀ h).normBound ≤ 1 := by
    simp only [T₀, dite_eq_left hh]
    exact le_rfl
  have hvalue₀ (h) (hh : h ∈ H) (x : Unit → ℤ) : (T₀ h).eval x = (T h).eval x := by
    simp only [T₀, dite_eq_left hh, Niltest.withUnitBound_eval]
  let q := p + 1 + (p + 1 + c) ^ c + 2
  have hpow : 0 ≤ (p + 1 + c) ^ c := by positivity
  have hpq : p ≤ q := by dsimp [q]; linarith
  have hmodelq : (p + 1 + c) ^ c ≤ q := by dsimp [q]; linarith
  have hq0 : 0 ≤ q := hp.trans hpq
  have hbud : q + (q + k) ^ k ≤ (p + C) ^ C := by
    simpa [Q, X, q, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by
    have hh : 0 ≤ (q + k) ^ k := by positivity
    linarith
  have hbaseC : (q + k) ^ k ≤ (p + C) ^ C := by linarith
  have hloss : (p + 1 + c) ^ c + (q + k) ^ k ≤ (p + C) ^ C := by linarith
  obtain ⟨h₀, hh₀, E, hE, H₁, P, hsub₁, hh₀', hlarge₁, hP⟩ :=
    hmodels D T₀ H hH (by linarith : 0 ≤ p + 1) hTc₀
  have hPc (h) (hh : h ∈ H₁) : (P h).ComplexityLE q := (hP h hh).1.mono hmodelq
  have hPunit (h) (hh : h ∈ H₁) : (P h).UnitIntervalValued := (hP h hh).2.2.2 (hT₀ h (hsub₁ hh))
  have hPcap (h) (hh : h ∈ H₁) : (P h).normBound ≤ 1 := by
    rw [(hP h hh).2.1]
    exact hcap₀ h (hsub₁ hh)
  have hPvalue (h) (hh : h ∈ H₁) (n : ZMod N) :
      (P h).evalCyclic N (fun _ => n) = (T h).evalCyclic N (fun _ => n) :=
    ((hP h hh).2.2.1 _).trans (hvalue₀ h (hsub₁ hh) _)
  have hPviolation (h) (hh : h ∈ H₁) :
      delta < (𝔼 n, weight h n * (P h).evalCyclic N (fun _ => n)).re := by
    simpa only [hPvalue h hh] using hviolation h (hsub₁ hh)
  obtain ⟨m, H₂, eta, U, S, hm, hsub₂, hnonempty, hlarge₂, hbasis⟩ :=
    hbases E H₁ ⟨h₀, hh₀'⟩ P hq0
      ((Real.exp_le_exp.mpr (neg_le_neg hpq)).trans hdelta) hPunit hPc hPcap weight
      (fun h hh n => (hweight h (hsub₁ hh) n).trans (Real.exp_le_exp.mpr hpq)) hPviolation
  refine ⟨h₀, hh₀, E, hE.mono E (hmodelq.trans hqC), m, H₂, eta, U, S, hm,
    hsub₂.trans hsub₁, hnonempty, ?_, ?_⟩
  · calc
      Real.exp (-((p + C) ^ C)) * H.card ≤
          Real.exp (-((p + 1 + c) ^ c + (q + k) ^ k)) * H.card :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hloss)) (Nat.cast_nonneg _)
      _ = Real.exp (-((q + k) ^ k)) * (Real.exp (-((p + 1 + c) ^ c)) * H.card) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (-((q + k) ^ k)) * H₁.card :=
        mul_le_mul_of_nonneg_left hlarge₁ (Real.exp_pos _).le
      _ ≤ H₂.card := hlarge₂
  · intro h hh
    obtain ⟨hheight, hU, hvert, hcorr, hlin, hS, hSc, _, hinv, hv⟩ := hbasis h hh
    exact ⟨(fun j i => (hheight j i).trans hbaseC),
      (fun j => ⟨(hU j).1.mono hbaseC, (hU j).2⟩), hvert,
      (fun j => (Real.exp_le_exp.mpr (neg_le_neg hbaseC)).trans_lt (hcorr j)),
      hlin, hS, hSc.mono hbaseC, hinv, hv⟩

end Erdos3.RationalFilteredNilmanifold

end

section

universe u

namespace Erdos3

open Module CircleFourier
open scoped TensorProduct BigOperators

structure PositiveShiftBasis (degree N : ℕ) [NeZero N] (p : ℝ)
    (a J : ZMod N → ℝ) where
  L : Type u
  [lie : LieRing L]
  [algebra : LieAlgebra ℚ L]
  dim : ℕ
  [topology : TopologicalSpace (ℝ ⊗[ℚ] L)]
  [topologicalAdd : IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [continuousSMul : ContinuousSMul ℝ (ℝ ⊗[ℚ] L)]
  [hausdorff : T2Space (ℝ ⊗[ℚ] L)]
  model : RationalFilteredNilmanifold L degree dim
  geometry : model.GeometryComplexityLE p
  count : ℕ
  count_le_dim : count ≤ dim
  shifts : Finset (ZMod N)
  shifts_nonempty : shifts.Nonempty
  shifts_large : Real.exp (-p) * N ≤ (shifts.card : ℝ)
  frequency : ZMod N → Fin count → L →ₗ[ℚ] ℚ
  mode : ZMod N → Fin count → model.Niltest (fun _ : Unit => 1)
  test : ZMod N → model.Niltest (fun _ : Unit => 1)
  frequency_height : ∀ h ∈ shifts, ∀ j i, rationalLogHeight (frequency h j (model.basis i)) ≤ p
  mode_complexity : ∀ h ∈ shifts, ∀ j, (mode h j).ComplexityLE p
  mode_orbit : ∀ h ∈ shifts, ∀ j, (mode h j).orbit = (test h).orbit
  mode_norm : ∀ h ∈ shifts, ∀ j, (mode h j).normBound ≤ 1
  mode_vertical : ∀ h ∈ shifts, ∀ j z, z ∈ model.filtration.realification.subgroup degree → ∀ x,
    (mode h j).observable (z • x) = character
      ((realifyFunctional (frequency h j) z.coord : ℝ) : CircleFourier.Circle) * (mode h j).observable x
  mode_bias : ∀ h ∈ shifts, ∀ j, Real.exp (-p) <
    ‖𝔼 n, (mode h j).evalCyclic N (fun _ => n) * (a n : ℂ) * (J (n + h) : ℂ)‖
  independent : ∀ h ∈ shifts,
    LinearIndependent ℚ (fun j => (frequency h j).comp (model.filtration.layer degree).subtype)
  test_positive : ∀ h ∈ shifts, (test h).UnitIntervalValued
  test_complexity : ∀ h ∈ shifts, (test h).ComplexityLE p
  test_invariant : ∀ h ∈ shifts, ∀ z : model.RealGroup,
    z ∈ model.filtration.realification.subgroup degree →
    (∀ j, realifyFunctional (frequency h j) z.coord = 0) → ∀ x,
      (test h).observable (z • x) = (test h).observable x
  test_violation : ∀ h ∈ shifts, Real.exp (-p) <
    𝔼 n, a n * J (n + h) * ((test h).evalCyclic N (fun _ => n)).re

end Erdos3

end

section

universe u

namespace Erdos3.PositiveShiftBasis

open Module
open scoped TensorProduct BigOperators

attribute [local instance] PositiveShiftBasis.lie PositiveShiftBasis.algebra
  PositiveShiftBasis.topology PositiveShiftBasis.topologicalAdd
  PositiveShiftBasis.continuousSMul PositiveShiftBasis.hausdorff

theorem exists_adapted :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {s N : ℕ} [NeZero N] {p : ℝ} {a J : ZMod N → ℝ}
      (B : PositiveShiftBasis.{u} s N p a J),
      ∃ (B' : PositiveShiftBasis.{u} s N ((p + C) ^ C) a J) (hcount : B'.count = B.count),
        (∃ weight : Fin B'.dim → ℕ, ∀ i, B'.model.filtration.layer i =
          Submodule.span ℚ (B'.model.basis '' {j | i ≤ weight j})) ∧
        B'.shifts = B.shifts ∧
        (∀ h j x, (B'.mode h j).eval x = (B.mode h (Fin.cast hcount j)).eval x) ∧
        ∀ h x, (B'.test h).eval x = (B.test h).eval x := by
  obtain ⟨C, hC, hrebase⟩ := RationalFilteredNilmanifold.exists_controlled_adapted_rebase
  refine ⟨C, hC, ?_⟩
  intro s N _ p a J B
  have hp : 0 ≤ p := (Nat.cast_nonneg B.dim).trans B.geometry.1
  obtain ⟨F, H, hH, hbase, hF, hcomp, hfreq⟩ := hrebase B.model hp B.geometry
  have hdim : finrank ℚ B.L = B.dim := by
    simpa only [Fintype.card_fin] using finrank_eq_card_basis B.model.basis
  let B' : PositiveShiftBasis s N ((p + C) ^ C) a J := {
    L := B.L
    lie := B.lie
    algebra := B.algebra
    dim := finrank ℚ B.L
    topology := B.topology
    topologicalAdd := B.topologicalAdd
    continuousSMul := B.continuousSMul
    hausdorff := B.hausdorff
    model := F.model
    geometry := hF
    count := B.count
    count_le_dim := by rw [hdim]; exact B.count_le_dim
    shifts := B.shifts
    shifts_nonempty := B.shifts_nonempty
    shifts_large := (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (neg_le_neg hbase)) (Nat.cast_nonneg N)).trans B.shifts_large
    frequency := B.frequency
    mode := fun h j => F.rebaseNiltest H hH (B.mode h j)
    test := fun h => F.rebaseNiltest H hH (B.test h)
    frequency_height := fun h hh j => hfreq (B.frequency h j) (B.frequency_height h hh j)
    mode_complexity := fun h hh j => hcomp (B.mode h j) (B.mode_complexity h hh j)
    mode_orbit := fun h hh j => B.mode_orbit h hh j
    mode_norm := fun h hh j => B.mode_norm h hh j
    mode_vertical := fun h hh j => B.mode_vertical h hh j
    mode_bias := fun h hh j => (Real.exp_le_exp.mpr (neg_le_neg hbase)).trans_lt (B.mode_bias h hh j)
    independent := fun h hh => B.independent h hh
    test_positive := fun h hh => B.test_positive h hh
    test_complexity := fun h hh => hcomp (B.test h) (B.test_complexity h hh)
    test_invariant := fun h hh => B.test_invariant h hh
    test_violation := fun h hh => (Real.exp_le_exp.mpr (neg_le_neg hbase)).trans_lt (B.test_violation h hh) }
  exact ⟨B', rfl, ⟨F.weight, F.model_layers⟩, rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

end Erdos3.PositiveShiftBasis

end

section

namespace Erdos3.PositiveShiftBasis

attribute [local instance] PositiveShiftBasis.lie PositiveShiftBasis.algebra
  PositiveShiftBasis.topology PositiveShiftBasis.topologicalAdd
  PositiveShiftBasis.continuousSMul PositiveShiftBasis.hausdorff

def mono {s N : ℕ} [NeZero N] {p q : ℝ} {a J : ZMod N → ℝ}
    (B : PositiveShiftBasis s N p a J) (hpq : p ≤ q) : PositiveShiftBasis s N q a J where
  L := B.L
  lie := B.lie
  algebra := B.algebra
  dim := B.dim
  topology := B.topology
  topologicalAdd := B.topologicalAdd
  continuousSMul := B.continuousSMul
  hausdorff := B.hausdorff
  model := B.model
  geometry := B.geometry.mono B.model hpq
  count := B.count
  count_le_dim := B.count_le_dim
  shifts := B.shifts
  shifts_nonempty := B.shifts_nonempty
  shifts_large := (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hpq))
    (Nat.cast_nonneg N)).trans B.shifts_large
  frequency := B.frequency
  mode := B.mode
  test := B.test
  frequency_height := fun h hh j i => (B.frequency_height h hh j i).trans hpq
  mode_complexity := fun h hh j => (B.mode_complexity h hh j).mono hpq
  mode_orbit := B.mode_orbit
  mode_norm := B.mode_norm
  mode_vertical := B.mode_vertical
  mode_bias := fun h hh j => (Real.exp_le_exp.mpr (neg_le_neg hpq)).trans_lt (B.mode_bias h hh j)
  independent := B.independent
  test_positive := B.test_positive
  test_complexity := fun h hh => (B.test_complexity h hh).mono hpq
  test_invariant := B.test_invariant
  test_violation := fun h hh => (Real.exp_le_exp.mpr (neg_le_neg hpq)).trans_lt (B.test_violation h hh)

end Erdos3.PositiveShiftBasis

end

section

namespace Erdos3.PositiveShiftBasis

open scoped BigOperators

attribute [local instance] PositiveShiftBasis.lie PositiveShiftBasis.algebra
  PositiveShiftBasis.topology PositiveShiftBasis.topologicalAdd
  PositiveShiftBasis.continuousSMul PositiveShiftBasis.hausdorff

variable {s N : ℕ} [NeZero N] {q : ℝ} {a J : ZMod N → ℝ}

noncomputable def testingFamily (B : PositiveShiftBasis s N q a J) :
    ZMod N × Fin B.count → ZMod N → ℂ := by
  classical
  exact fun hk n => if hk.1 ∈ B.shifts then (B.mode hk.1 hk.2).evalCyclic N (fun _ => n) else 0

theorem testingFamily_of_mem (B : PositiveShiftBasis s N q a J) {h : ZMod N}
    (hh : h ∈ B.shifts) (j : Fin B.count) (n : ZMod N) :
    B.testingFamily (h, j) n = (B.mode h j).evalCyclic N (fun _ => n) := by
  simp only [testingFamily, ite_eq_left hh]

theorem testingFamily_norm_le (B : PositiveShiftBasis s N q a J)
    (hk : ZMod N × Fin B.count) (n : ZMod N) : ‖B.testingFamily hk n‖ ≤ 1 := by
  classical
  by_cases hh : hk.1 ∈ B.shifts
  · rw [testingFamily, ite_eq_left hh]
    exact ((B.mode hk.1 hk.2).norm_evalCyclic_le N _).trans (B.mode_norm hk.1 hh hk.2)
  · simp only [testingFamily, ite_eq_right hh, norm_zero, zero_le_one]

theorem exists_fixed_partners (B : PositiveShiftBasis s N q a J)
    {I : Type*} {K : I → Type*} [Fintype I] [∀ i, Fintype (K i)]
    (Q : I → ZMod N → ℂ) (R : ∀ i, K i → ZMod N → ℂ)
    (ea : ZMod N → ℂ) (eb : I → ZMod N → ℂ) (c : I → ℂ) (d : ∀ i, K i → ℂ)
    (ha : ∀ n, (a n : ℂ) = (∑ i, c i * Q i n) + ea n)
    (hb : ∀ i n, (J n : ℂ) = (∑ j, d i j * R i j n) + eb i n)
    {p M : ℝ} (hqp : q ≤ p)
    (hc : (∑ i, ‖c i‖) ≤ Real.exp p) (hd : ∀ i, (∑ j, ‖d i j‖) ≤ Real.exp p)
    (hJ : ∀ n, |J n| ≤ M) (hQ : ∀ i n, ‖Q i n‖ ≤ 1)
    (herror : shiftTestingSeminorm (fun n => (J n : ℂ)) B.testingFamily ea +
      ∑ i, ‖c i‖ * shiftTestingSeminorm (Q i) (translatedTestFamily B.testingFamily) (eb i) ≤
        Real.exp (-(2 * q + 2)))
    (hcount : (Fintype.card (Sigma K) : ℝ) ≤ Real.exp p) :
    ∃ (choice : Fin B.count → Sigma K) (S : Finset (ZMod N)), S ⊆ B.shifts ∧ S.Nonempty ∧
      Real.exp (-((p + 2) ^ 2)) * N ≤ (S.card : ℝ) ∧
      ∀ h ∈ S, ∀ j, Real.exp (-((p + 2) ^ 2)) ≤
        ‖𝔼 n, (B.mode h j).evalCyclic N (fun _ => n) * Q (choice j).1 n *
          R (choice j).1 (choice j).2 (n + h)‖ := by
  have hq : 0 ≤ q := (Nat.cast_nonneg B.dim).trans B.geometry.1
  have hK : (Fintype.card (Fin B.count) : ℝ) ≤ p := by
    rw [Fintype.card_fin]
    exact (Nat.cast_le.mpr B.count_le_dim).trans (B.geometry.1.trans hqp)
  have hH : Real.exp (-q) * Fintype.card (ZMod N) ≤ (B.shifts.card : ℝ) := by
    simpa only [ZMod.card] using B.shifts_large
  have hbcap (n) : ‖(J n : ℂ)‖ ≤ M := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hJ n
  have hcorr (h) (hh : h ∈ B.shifts) (j : Fin B.count) :
      Real.exp (-q) ≤ ‖𝔼 n, B.testingFamily (h, j) n * (a n : ℂ) * (J (n + h) : ℂ)‖ := by
    simp only [testingFamily_of_mem B hh]
    exact (B.mode_bias h hh j).le
  obtain ⟨choice, S, hsub, hSn, hlarge, hbias⟩ := exists_fixed_partners_power B.shifts
    (fun n => (a n : ℂ)) (fun n => (J n : ℂ)) ea B.testingFamily (fun h j => (h, j))
    Q R eb c d ha hb (hq.trans hqp) hqp hK hc hd B.testingFamily_norm_le hbcap hQ herror hH hcorr hcount
  refine ⟨choice, S, hsub, hSn, ?_, ?_⟩
  · simpa only [ZMod.card] using hlarge
  · intro h hh j
    simpa only [testingFamily_of_mem B (hsub hh)] using hbias h hh j

end Erdos3.PositiveShiftBasis

end

section

universe u

namespace Erdos3

open Module CircleFourier
open scoped TensorProduct BigOperators

theorem exists_positive_basis_of_shift_failure (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p epsilon : ℝ}, 0 ≤ p →
      0 ≤ epsilon → epsilon ≤ 1 → ∀ f g J : ZMod N → ℝ,
      (∀ n, 0 ≤ f n ∧ f n ≤ Real.exp p) →
      (∀ n, 0 ≤ g n ∧ g n ≤ Real.exp p) →
      (∀ n, 0 ≤ J n ∧ J n ≤ Real.exp p) →
      (¬ ∃ E : Finset (ZMod N), (E.card : ℝ) ≤ Real.exp (-p) * N ∧
        CyclicNiltestShiftBound.{u} s N p (Real.exp (-p))
          (fun n => f n - (1 + epsilon) * g n) J E) →
      Nonempty (PositiveShiftBasis.{u} s N ((p + C) ^ C)
        (fun n => f n - (1 + epsilon) * g n) J) := by
  classical
  obtain ⟨c, _, hmodels⟩ := RationalFilteredNilmanifold.exists_common_model_positive_basis s
  let X : Polynomial ℕ := Polynomial.X
  let T := X + (X + 2) ^ 2 + 3 + 2 * X + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (T + (T + Polynomial.C c) ^ c + X + 2)
  refine ⟨C, hC, ?_⟩
  intro N _ p epsilon hp hepsilon hepsilon1 f g J hf hg hJ hfailure
  let a := fun n => f n - (1 + epsilon) * g n
  obtain ⟨H, F, hH, hlarge, hF, hviolation⟩ :=
    exists_many_positive_cyclic_violations a J (Real.exp_pos (-p)).le hfailure
  let R := fun h => Classical.choice ((hF h).model_nonempty hp)
  let L := fun h => (R h).L
  let : ∀ h, LieRing (L h) := fun h => (R h).lie
  let : ∀ h, LieAlgebra ℚ (L h) := fun h => (R h).algebra
  let : ∀ h, TopologicalSpace (ℝ ⊗[ℚ] L h) := fun h => (R h).topology
  let : ∀ h, IsTopologicalAddGroup (ℝ ⊗[ℚ] L h) := fun h => (R h).topologicalAdd
  let : ∀ h, ContinuousSMul ℝ (ℝ ⊗[ℚ] L h) := fun h => (R h).continuousSMul
  let : ∀ h, T2Space (ℝ ⊗[ℚ] L h) := fun h => (R h).hausdorff
  let t := raisedNiltestBudget p + 2 * p + 2
  have hraised : 0 ≤ raisedNiltestBudget p := hp.trans (le_raisedNiltestBudget p)
  have hrt : raisedNiltestBudget p ≤ t := by dsimp [t]; linarith
  have hwt : 2 * p + 2 ≤ t := by dsimp [t]; linarith
  have hpt : p ≤ t := (le_raisedNiltestBudget p).trans hrt
  have ht : 0 ≤ t := hp.trans hpt
  have hbud : t + (t + c) ^ c + p + 2 ≤ (p + C) ^ C := by
    simpa [T, X, t, raisedNiltestBudget, Polynomial.eval₂_pow] using hbudget p hp
  have hcomp : (t + c) ^ c ≤ (p + C) ^ C := by linarith
  have hloss : p + (t + c) ^ c ≤ (p + C) ^ C := by linarith
  have hhalf : Real.exp (-((p + C) ^ C)) ≤ Real.exp (-p) / 2 := by
    have hpow : 0 ≤ (t + c) ^ c := by positivity
    exact (Real.exp_le_exp.mpr (by linarith : -((p + C) ^ C) ≤ -p - 1)).trans
      (exp_sub_one_le_half_exp (-p))
  let weight : ZMod N → ZMod N → ℂ := fun h n => ((a n * J (n + h) : ℝ) : ℂ)
  have hw (h n : ZMod N) : ‖weight h n‖ ≤ Real.exp t :=
    (shift_violation_weight_cap hepsilon hepsilon1 f g J hf hg hJ h n).trans
      (Real.exp_le_exp.mpr hwt)
  have hv (h) (hh : h ∈ H) : Real.exp (-p) <
      (𝔼 n, weight h n * (R h).test.evalCyclic N (fun _ => n)).re := by
    change Real.exp (-p) < (𝔼 n, ((a n * J (n + h) : ℝ) : ℂ) *
      (R h).test.evalCyclic N (fun _ => n)).re
    rw [real_shift_weighted_mean]
    simpa only [(R h).eval] using hviolation h hh
  obtain ⟨h₀, _, E, hE, m, H', eta, U, S, hm, _, hH', hlarge', hresult⟩ :=
    hmodels (fun h => (R h).model) (fun h => (R h).test) H hH ht
      (Real.exp_le_exp.mpr (neg_le_neg hpt))
      (fun h => (R h).complexity.mono hrt) (fun h _ => (R h).positive) weight
      (fun h _ n => hw h n) hv
  have hdensity : Real.exp (-((p + C) ^ C)) * N ≤ (H'.card : ℝ) := by
    calc
      _ ≤ Real.exp (-(p + (t + c) ^ c)) * N :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hloss)) (Nat.cast_nonneg N)
      _ = Real.exp (-((t + c) ^ c)) * (Real.exp (-p) * N) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (-((t + c) ^ c)) * H.card :=
        mul_le_mul_of_nonneg_left hlarge.le (Real.exp_pos _).le
      _ ≤ H'.card := hlarge'
  refine ⟨{
    L := L h₀
    lie := inferInstance
    algebra := inferInstance
    dim := (R h₀).dim
    topology := inferInstance
    topologicalAdd := inferInstance
    continuousSMul := inferInstance
    hausdorff := inferInstance
    model := E
    geometry := hE.mono E hcomp
    count := m
    count_le_dim := hm
    shifts := H'
    shifts_nonempty := hH'
    shifts_large := hdensity
    frequency := eta
    mode := U
    test := S
    frequency_height := ?_
    mode_complexity := ?_
    mode_orbit := ?_
    mode_norm := ?_
    mode_vertical := ?_
    mode_bias := ?_
    independent := ?_
    test_positive := ?_
    test_complexity := ?_
    test_invariant := ?_
    test_violation := ?_ }⟩
  · exact fun h hh j i => ((hresult h hh).1 j i).trans hcomp
  · exact fun h hh j => ((hresult h hh).2.1 j).1.mono hcomp
  · exact fun h hh j => ((hresult h hh).2.1 j).2.1
  · exact fun h hh j => ((hresult h hh).2.1 j).2.2
  · exact fun h hh => (hresult h hh).2.2.1
  · intro h hh j
    have hc := (Real.exp_le_exp.mpr (neg_le_neg hcomp)).trans_lt ((hresult h hh).2.2.2.1 j)
    have he : (𝔼 n, weight h n * (U h j).evalCyclic N (fun _ => n)) =
        𝔼 n, (U h j).evalCyclic N (fun _ => n) * (a n : ℂ) * (J (n + h) : ℂ) := by
      apply Finset.expect_congr rfl
      intro n _
      dsimp only [weight]
      rw [Complex.ofReal_mul]
      ring
    simpa only [he] using hc
  · exact fun h hh => (hresult h hh).2.2.2.2.1
  · exact fun h hh => (hresult h hh).2.2.2.2.2.1
  · exact fun h hh => (hresult h hh).2.2.2.2.2.2.1.mono hcomp
  · exact fun h hh => (hresult h hh).2.2.2.2.2.2.2.1
  · intro h hh
    have hv' := hhalf.trans_lt (hresult h hh).2.2.2.2.2.2.2.2
    simpa only [weight, real_shift_weighted_mean] using hv'

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeMultilinearityCorrelation
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {σ I : Type*} [DecidableEq σ]

noncomputable def coordinateSumVector (f : I → (σ → ℤ) → ℂ)
    (i : σ) (a : I) (x : Option σ → ℤ) : ℂ :=
  f a (coordinateAdditionInputs i x 0)

noncomputable def coordinateTensorVector (f : I → (σ → ℤ) → ℂ)
    (i : σ) (a : I × I) (x : Option σ → ℤ) : ℂ :=
  f a.1 (coordinateAdditionInputs i x 1) * f a.2 (coordinateAdditionInputs i x 2)

theorem coordinateAdditionProduct_eq (f : I → (σ → ℤ) → ℂ)
    (i : σ) (a : I) (b : I × I) (x : Option σ → ℤ) :
    coordinateAdditionProduct f ![a, b.1, b.2] i x =
      coordinateSumVector f i a x * star (coordinateTensorVector f i b x) := by
  simp [coordinateAdditionProduct, coordinateSumVector, coordinateTensorVector, mul_assoc]

theorem coordinateSumVector_unit [Fintype I] (f : I → (σ → ℤ) → ℂ)
    (hf : ∀ x, ∑ a, ‖f a x‖ ^ 2 = 1) (i : σ) (x : Option σ → ℤ) :
    ∑ a, ‖coordinateSumVector f i a x‖ ^ 2 = 1 := hf _

theorem coordinateTensorVector_unit [Fintype I] (f : I → (σ → ℤ) → ℂ)
    (hf : ∀ x, ∑ a, ‖f a x‖ ^ 2 = 1) (i : σ) (x : Option σ → ℤ) :
    ∑ a, ‖coordinateTensorVector f i a x‖ ^ 2 = 1 := by
  simp only [coordinateTensorVector, norm_mul, mul_pow, Fintype.sum_prod_type,
    ← Finset.mul_sum, hf, mul_one]

end Erdos3

end

section

namespace Erdos3.NativeIntegerVectorEquivalence

theorem of_addition_family {σ I : Type*} [DecidableEq σ] [Fintype I]
    {s : ℕ} {p q r : ℝ} (f : I → (σ → ℤ) → ℂ) (i : σ)
    (R : NativeIntegerModelFamily (fun _ : Option σ => 1) s q
      (fun a => coordinateAdditionProduct f a i))
    (hcard : (Fintype.card I : ℝ) ≤ Real.exp p)
    (hpr : p ≤ r) (h2pr : 2 * p ≤ r) (hqr : q ≤ r) :
    NativeIntegerVectorEquivalence s r (coordinateSumVector f i) (coordinateTensorVector f i) := by
  refine {
    left_dimension := hcard.trans (Real.exp_le_exp.mpr hpr)
    right_dimension := ?_
    expansion := ?_ }
  · simp only [Fintype.card_prod, Nat.cast_mul]
    calc
      _ ≤ Real.exp p * Real.exp p :=
        mul_le_mul hcard hcard (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (2 * p) := by rw [← Real.exp_add, two_mul]
      _ ≤ Real.exp r := Real.exp_le_exp.mpr h2pr
  · intro a b
    have heq : (fun x => coordinateAdditionProduct f ![a, b.1, b.2] i x) =
        (fun x => coordinateSumVector f i a x * star (coordinateTensorVector f i b x)) :=
      funext (coordinateAdditionProduct_eq f i a b)
    exact ⟨heq ▸ (NativeIntegerExpansion.ofModelFamily R ![a, b.1, b.2]).mono hqr⟩

end Erdos3.NativeIntegerVectorEquivalence

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open Module NilpotentLieBCHGroup

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound)

theorem exists_controlled_addition_model (i : σ) (hi : bound i = 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1)
    {p : ℝ} (hM : M.ComplexityLE p) :
    ∃ E : RationalFilteredNilmanifold (M.filtration.additiveTripleSubalgebra i hi.le
        c hc) s
        (finrank ℚ (M.filtration.additiveTripleSubalgebra i hi.le
          c hc)),
      E.filtration = M.filtration.additiveTripleFiltration i hi.le
        c hc ∧
      E.lattice = M.additiveTripleLattice i hi.le
        c hc ∧
      E.GeometryComplexityLE (MultilinearityBudget.ambient p) ∧
      (∀ j a k, rationalLogHeight (D.basis.repr (M.filtration.additiveTripleProjection i hi.le
        c hc j (E.basis a)) k) ≤
          MultilinearityBudget.ambient p) ∧
      finrank ℚ (M.filtration.additiveTripleSubalgebra i hi.le c hc) ≤ 3 * d := by
  have hp : 0 ≤ p := (Nat.cast_nonneg d).trans hM.1.1
  obtain ⟨E, hEF, hEL, hE, hdim, he⟩ :=
    M.exists_additiveTriple_model i hi c hc hM
  have hR := MultilinearityBudget.ambient_bounds hp
  have hE' := hE.mono E hR.2.2.1
  have he' (j : Fin 3) (a) (k) :
      rationalLogHeight (D.basis.repr (M.filtration.additiveTripleProjection i hi.le
        c hc j (E.basis a)) k) ≤
          MultilinearityBudget.ambient p := by
    fin_cases j
    · exact (he a k).1.trans hR.2.2.2
    · exact (he a k).2.1.trans hR.2.2.2
    · exact (he a k).2.2.trans hR.2.2.2
  exact ⟨E, hEF, hEL, hE', he', hdim⟩

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open Module
open scoped TensorProduct BigOperators NNReal

theorem exists_controlled_addition_family (s : ℕ) :
    ∃ Z : ℕ, 2 ≤ Z ∧ ∀ {σ I : Type*} {L : Type}
      [Fintype σ] [DecidableEq σ] [Fintype I] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {t d : ℕ} {bound : σ → ℕ} (D : RationalFilteredNilmanifold L t d)
      (M : D.MultidegreeStructure bound) (i : σ) (_hi : bound i = 1)
      (_hs : ∑ j, bound j = t) (_ht : t = s + 1) {p : ℝ}, M.ComplexityLE p →
      ∀ (V : D.UnitVerticalObservable (M.realSubgroup bound) I p)
        (g : M.filtration.realification.PolynomialOrbit),
      ∃ R : NativeIntegerModelFamily (fun _ : Option σ => 1) s ((p + Z) ^ Z)
        (fun a => coordinateAdditionProduct
          (fun j y => V.observable j
            (QuotientGroup.mk (M.filtration.realification.polynomialOrbitEval y g))) a i),
        R.dim ≤ 3 * d := by
  obtain ⟨C, _, hnormal⟩ := exists_controlled_group_normalization (s + 1)
  obtain ⟨Z, hZ, hbudget⟩ := MultilinearityBudget.exists_total_bound C
    (MultilinearityBudget.reconstructionExponent s)
  refine ⟨Z, hZ, ?_⟩
  intro σ I L _ _ _ _ _ _ _ _ _ t d bound D M i hi hs ht p hM V g
  subst ht
  classical
  have hp : 0 ≤ p := (Nat.cast_nonneg d).trans hM.1.1
  have hR := MultilinearityBudget.ambient_bounds hp
  obtain ⟨E, hEF, hEL, hE, he, hdim⟩ := M.exists_controlled_addition_model
    i hi (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i) hM
  obtain ⟨n, hn, Q, hQF, hQL, hQ, hq, _⟩ := E.exists_controlled_top_quotient hR.1 hE
  obtain ⟨ε, γ, A, hγ, hfactor, _, hA, hε⟩ := hnormal D p hp hM.1
    (M.filtration.realification.polynomialOrbitEval 0 g)
  let K := M.filtration.additiveTripleSubalgebra i hi.le
    (omittedCoordinateWeight i) (omittedCoordinateWeight_le_one i)
  let J := K ⧸ E.filtration.layerIdeal (s + 1)
  let := moduleTopology ℝ (ℝ ⊗[ℚ] K)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] K) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] K) := realification_moduleTopology_t2 E.basis
  let := moduleTopology ℝ (ℝ ⊗[ℚ] J)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] J) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] J) := realification_moduleTopology_t2 Q.basis
  have hall (a : Fin 3 → I) := M.exists_prepared_addition_niltest i hi hs
    E hEF hEL Q hQF hQL hp (hM.1.mono D hR.2.1) hE he hQ
    (fun j k => (hq k j).trans (MultilinearityBudget.quotient_bounds hp).2.2)
    V g C ε γ hγ hfactor A hA hε a
  choose T hnorm hcomplex hzero heval using hall
  refine ⟨{
    L := J
    dim := n
    model := Q
    test := T
    norm := fun a => (hnorm a).le
    complexity := fun a => (hcomplex a).mono (hbudget p hp)
    normalized := hzero
    eval := heval }, hn.trans hdim⟩

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open RationalFilteredNilmanifold.MultidegreeStructure
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff

theorem exists_addition_family {σ : Type*} [Fintype σ] [DecidableEq σ] (bound : σ → ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ} (W : NativeMultidegreeNilcharacter bound p)
      (i : σ), bound i = 1 →
      ∃ R : NativeIntegerModelFamily (fun _ : Option σ => 1) ((∑ j, bound j) - 1)
        ((p + C) ^ C) (fun a => coordinateAdditionProduct W.eval a i),
        R.dim ≤ 3 * W.dim := by
  obtain ⟨C, hC, hcontrol⟩ := exists_controlled_addition_family ((∑ j, bound j) - 1)
  refine ⟨C, hC, ?_⟩
  intro p W i hi
  have hle : bound i ≤ ∑ j, bound j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hpos : 1 ≤ ∑ j, bound j := by simpa only [hi] using hle
  exact hcontrol W.model W.multi i hi rfl (Nat.sub_add_cancel hpos).symm
    W.complexity W.vertical W.orbit

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

theorem exists_addition_equivalence {σ : Type*} [Fintype σ] [DecidableEq σ] (bound : σ → ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ} (W : NativeMultidegreeNilcharacter bound p)
      (i : σ), bound i = 1 →
      NativeIntegerVectorEquivalence ((∑ j, bound j) - 1) ((p + C) ^ C)
        (coordinateSumVector W.eval i) (coordinateTensorVector W.eval i) := by
  obtain ⟨a, _, hadd⟩ := exists_addition_family bound
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + Polynomial.C a) ^ a + 2 * X + 2)
  refine ⟨C, hC, ?_⟩
  intro p W i hi
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hpow : 0 ≤ (p + a) ^ a := pow_nonneg (add_nonneg hp (Nat.cast_nonneg a)) a
  have hb : (p + a) ^ a + 2 * p + 2 ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  have hpr : p ≤ (p + C) ^ C := by linarith only [hp, hpow, hb]
  have h2pr : 2 * p ≤ (p + C) ^ C := by linarith only [hpow, hb]
  have hqr : (p + a) ^ a ≤ (p + C) ^ C := by linarith only [hp, hb]
  obtain ⟨R, _⟩ := hadd W i hi
  exact NativeIntegerVectorEquivalence.of_addition_family W.eval i R
    (by simpa only [Fintype.card_fin] using W.output_bound) hpr h2pr hqr

theorem exists_multilinearity_equivalence {σ : Type*} [Fintype σ] [DecidableEq σ] :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ} (W : NativeMultidegreeNilcharacter (fun _ : σ => 1) p)
      (i : σ), NativeIntegerVectorEquivalence (Fintype.card σ - 1) ((p + C) ^ C)
        (coordinateSumVector W.eval i) (coordinateTensorVector W.eval i) := by
  obtain ⟨C, hC, h⟩ := exists_addition_equivalence (fun _ : σ => 1)
  exact ⟨C, hC, fun W i => by simpa using h W i rfl⟩

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

theorem exists_multilinearity_cyclic_equivalence {σ : Type*} [Fintype σ] [DecidableEq σ] :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ} (W : NativeMultidegreeNilcharacter (fun _ : σ => 1) p)
      (i : σ) (A : Option σ → Unit → ℤ) (b : Option σ → ℤ)
      (N : ℕ) [NeZero N],
      NativeVectorEquivalence (Fintype.card σ - 1) N ((p + C) ^ C)
        (fun j x => coordinateSumVector W.eval i j
          (integerAffineMap A b (fun _ => (x.val : ℤ))))
        (fun k x => coordinateTensorVector W.eval i k
          (integerAffineMap A b (fun _ => (x.val : ℤ)))) := by
  obtain ⟨C, hC, h⟩ := exists_multilinearity_equivalence (σ := σ)
  exact ⟨C, hC, fun W i A b N _ => (h W i).cyclicAffinePullback A b N⟩

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

theorem exists_multilinearity_transfer_budget {σ I : Type*} [Fintype σ] [DecidableEq σ] :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ} (W : NativeMultidegreeNilcharacter (fun _ : σ => 1) p)
      (i : σ) (A : Option σ → Unit → ℤ) (b : Option σ → ℤ)
      (N : ℕ) [NeZero N] (f : I → ZMod N → ℂ),
      NativeVectorCorrelation (Fintype.card σ - 1) N p
        (fun ij : I × Fin W.outputDim => fun x => f ij.1 x * star
          (coordinateSumVector W.eval i ij.2 (integerAffineMap A b (fun _ => (x.val : ℤ))))) →
      Nonempty (NativeVectorCorrelation (Fintype.card σ - 1) N ((p + C) ^ C)
        (fun ik : I × (Fin W.outputDim × Fin W.outputDim) => fun x => f ik.1 x * star
          (coordinateTensorVector W.eval i ik.2 (integerAffineMap A b (fun _ => (x.val : ℤ)))))) := by
  obtain ⟨a, _, hequiv⟩ := exists_multilinearity_cyclic_equivalence (σ := σ)
  obtain ⟨c, _, htransfer⟩ := NativeVectorEquivalence.exists_transfer_budget
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + (X + Polynomial.C a) ^ a + 2 + Polynomial.C c) ^ c)
  refine ⟨C, hC, ?_⟩
  intro p W i A b N _ f R
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hpow : 0 ≤ (p + a) ^ a := pow_nonneg (add_nonneg hp (Nat.cast_nonneg a)) a
  let q := p + (p + a) ^ a + 2
  have hpq : p ≤ q := by dsimp [q]; linarith only [hpow]
  have haq : (p + a) ^ a ≤ q := by dsimp [q]; linarith only [hp]
  have hunit (x : ZMod N) :
      ∑ k, ‖coordinateTensorVector W.eval i k
        (integerAffineMap A b (fun _ => (x.val : ℤ)))‖ ^ 2 = 1 :=
    coordinateTensorVector_unit W.eval W.unit_eval i _
  obtain ⟨S⟩ := htransfer ((hequiv W i A b N).mono haq) hunit f (R.mono hpq)
  have hcost : (q + c) ^ c ≤ (p + C) ^ C := by
    simpa [q, X, Polynomial.eval₂_pow] using hbudget p hp
  exact ⟨S.mono hcost⟩

end Erdos3.NativeMultidegreeNilcharacter

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ShiftedVerticalExpansion
noncomputable section
namespace OAI

section

namespace Erdos3

open Module NilpotentLieBCHGroup CircleFourier
open scoped TensorProduct NNReal

theorem exists_controlled_normalized_square (s : ℕ) :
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
      (p : ℝ), 0 ≤ p → ∀ (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ (T : D.Niltest w), T.ComplexityLE p → ∀ (χ : D.RealGroup → CircleFourier.Circle),
      (∀ z ∈ D.filtration.realification.subgroup (s + 1), ∀ x,
        T.observable (z • x) = character (χ z) * T.observable x) →
      ∀ h : σ → ℤ, ∃ (n : ℕ)
        (Q : RationalFilteredNilmanifold (D.filtration.squareLieSubalgebra ⧸
          D.filtration.squareFiltration.layerIdeal (s + 1)) s n)
        (S : Q.Niltest w),
        S.normBound = T.normBound ^ 2 ∧ S.ComplexityLE ((p + C) ^ C) ∧
        ∀ x : σ → ℤ, S.eval x = T.eval (fun i => x i + h i) * star (T.eval x) := by
  obtain ⟨a, _, hnorm⟩ := exists_bounded_realified_square_orbit (s + 1)
  obtain ⟨b, _, hleft⟩ := exists_bounded_normalization_left_lipschitz (s + 1) a
  obtain ⟨c, _, hrec⟩ := exists_rationalReconstructionLipschitzBound_exp s
  obtain ⟨C, hC, hbudget⟩ := exists_normalizedSquareComplexityBudget_bound a b c
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ d _ _ _ _ D _ _ _ _ _ _ _ _ p hp w hw T hT χ hvert h
  obtain ⟨ε, γ, hγ, hε, q, hq⟩ := hnorm D p hp hT.1 w hw h T.orbit
  obtain ⟨A, _, hA, hALip⟩ := hleft D p hp hT.1
  obtain ⟨m, bs, v, hls, N, hN, hin, hout, S, hSB, hS, hSval⟩ :=
    D.exists_square_niltest_with_budget T hp hT a b c hrec ε q χ hvert A hA (hALip ε hε)
  refine ⟨_, _, S, hSB, hS.mono (hbudget p hp), ?_⟩
  intro x
  exact (hSval x).trans (D.filtration.realSquareObservable_recovers_product D.lattice ε γ
    (D.filtration.realification.polynomialOrbitEval w (fun i => x i + h i) T.orbit)
    (D.filtration.realification.polynomialOrbitEval w x T.orbit) hγ T.observable
    (D.filtration.squareFiltration.realification.polynomialOrbitEval w x q) (hq x).1 (hq x).2)

end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieBCHGroup CircleFourier
open scoped TensorProduct NNReal

theorem exists_uniform_two_shift_square (s : ℕ) :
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
      (p : ℝ), 0 ≤ p → ∀ (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ (T : D.Niltest w), T.ComplexityLE p →
      ∃ (n : ℕ) (Q : RationalFilteredNilmanifold (D.filtration.squareLieSubalgebra ⧸
          D.filtration.squareFiltration.layerIdeal (s + 1)) s n),
        Q.GeometryComplexityLE (squareGeometryBudget p) ∧
        ∀ (χ : D.RealGroup → CircleFourier.Circle),
          (∀ z ∈ D.filtration.realification.subgroup (s + 1), ∀ x,
            T.observable (z • x) = character (χ z) * T.observable x) →
        ∀ a b : σ → ℤ, ∃ S : Q.Niltest w,
          S.normBound = T.normBound ^ 2 ∧ S.ComplexityLE ((p + C) ^ C) ∧
          ∀ x : σ → ℤ, S.eval x = T.eval (x + a) * star (T.eval (x + b)) := by
  obtain ⟨a, _, hnorm⟩ := exists_bounded_realified_square_orbit (s + 1)
  obtain ⟨b, _, hleft⟩ := exists_bounded_normalization_left_lipschitz (s + 1) a
  obtain ⟨c, _, hrec⟩ := exists_rationalReconstructionLipschitzBound_exp s
  obtain ⟨C, hC, hbudget⟩ := exists_normalizedSquareComplexityBudget_bound a b c
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ d _ _ _ _ D _ _ _ _ _ _ _ _ p hp w hw T hT
  obtain ⟨e, ω, hF, N, hN, hin, hout, _, hgeom, hconstruct⟩ :=
    D.exists_uniform_square_niltest_with_budget T hp hT a b c hrec
  refine ⟨_, _, hgeom, ?_⟩
  intro χ hvert h k
  obtain ⟨ε, γ, hγ, hε, q, hq⟩ := hnorm D p hp hT.1 w hw (h - k) T.orbit
  obtain ⟨A, _, hA, hALip⟩ := hleft D p hp hT.1
  obtain ⟨S, _, _, hSB, hS, hSval⟩ := hconstruct ε q χ hvert A hA (hALip ε hε)
  have hval (x : σ → ℤ) : S.eval x = T.eval (x + (h - k)) * star (T.eval x) := by
    exact (hSval x).trans (D.filtration.realSquareObservable_recovers_product D.lattice ε γ
      (D.filtration.realification.polynomialOrbitEval w (fun i => x i + (h - k) i) T.orbit)
      (D.filtration.realification.polynomialOrbitEval w x T.orbit) hγ T.observable
      (D.filtration.squareFiltration.realification.polynomialOrbitEval w x q) (hq x).1 (hq x).2)
  refine ⟨S.translate hw k, hSB, hS.mono (hbudget p hp), ?_⟩
  intro x
  rw [RationalFilteredNilmanifold.Niltest.eval_translate, hval]
  congr 2
  abel

end Erdos3

end

section

namespace Erdos3

open Module CircleFourier
open scoped TensorProduct

universe u v

theorem exists_vertical_derivative_detection (s : ℕ) :
    ∃ b : ℕ, 2 ≤ b ∧ ∀ c : ℕ,
      BoxNiltestDetection.{u,v} s (fun q => (q + c) ^ c) →
      ∀ {σ : Type v} [Fintype σ] [DecidableEq σ] {L : Type u}
      [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L (s + 1) d) (p q : ℝ),
      0 ≤ p → 0 ≤ q → (Fintype.card σ : ℝ) ≤ q → (p + b) ^ b ≤ q →
      ∀ (w : σ → ℕ), (∀ i, 0 < w i) → ∀ (T : D.Niltest w), T.ComplexityLE p →
      ∀ (χ : D.RealGroup → CircleFourier.Circle),
      (∀ z ∈ D.filtration.realification.subgroup (s + 1), ∀ x,
        T.observable (z • x) = character (χ z) * T.observable x) →
      ∀ (h a : σ → ℤ) (lengths : σ → ℕ) [∀ i, NeZero (lengths i)] (f : (σ → ℤ) → ℂ),
      (∀ x ∈ translatedIntegerBox a lengths, ‖f x‖ ≤ 1) →
      Real.exp (-q) ≤ ‖finiteCorrelation (translatedIntegerBox a lengths) f (multiplicativeDerivative T.eval h)‖ →
      Real.exp (-((q + c) ^ c)) ≤ finiteSupportGowersNorm (s + 1) (translatedIntegerBox a lengths) f := by
  obtain ⟨b, hb, hsq⟩ := exists_controlled_normalized_square s
  refine ⟨b, hb, ?_⟩
  intro c hI σ _ _ L _ _ d _ _ _ _ D p q hp hq hσ hcost w hw T hT χ hvert h a lengths _ f hf hc
  let K := D.filtration.squareLieSubalgebra
  let M := K ⧸ D.filtration.squareFiltration.layerIdeal (s + 1)
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  let : FiniteDimensional ℚ K := inferInstance
  let : FiniteDimensional ℚ M := inferInstance
  let : TopologicalSpace (ℝ ⊗[ℚ] K) := moduleTopology ℝ (ℝ ⊗[ℚ] K)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] K) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : ContinuousSMul ℝ (ℝ ⊗[ℚ] K) := inferInstance
  let : T2Space (ℝ ⊗[ℚ] K) := realification_moduleTopology_t2 (Module.finBasis ℚ K)
  let : TopologicalSpace (ℝ ⊗[ℚ] M) := moduleTopology ℝ (ℝ ⊗[ℚ] M)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] M) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : ContinuousSMul ℝ (ℝ ⊗[ℚ] M) := inferInstance
  let : T2Space (ℝ ⊗[ℚ] M) := realification_moduleTopology_t2 (Module.finBasis ℚ M)
  obtain ⟨n, E, S, _, hS, hval⟩ := hsq D p hp w hw T hT χ hvert h
  have heval : S.conjugate.eval = multiplicativeDerivative T.eval h := by
    funext x
    rw [RationalFilteredNilmanifold.Niltest.eval_conjugate, hval]
    simp only [multiplicativeDerivative, star_mul, star_star]
    rfl
  have hc' : Real.exp (-q) ≤ ‖finiteCorrelation (translatedIntegerBox a lengths) f S.conjugate.eval‖ := by
    rwa [heval]
  exact hI E q hq hσ w hw S.conjugate (hS.mono hcost) a lengths f hf hc'

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold.UnitVerticalObservable

open scoped TensorProduct BigOperators

theorem exists_shifted_product_expansion (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L I σ : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype I]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L (s + 1) d)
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
      {p : ℝ} (V : D.UnitVerticalObservable (D.filtration.realification.subgroup (s + 1)) I p)
      {w : σ → ℕ} (g : D.filtration.realification.PolynomialOrbit w),
      0 ≤ p → D.GeometryComplexityLE p → (∀ k, 0 < w k) → ∀ (i j : I) (a b : σ → ℤ),
      ∃ (n : Fin 4 → ℕ)
        (Q : ∀ k, RationalFilteredNilmanifold (D.filtration.squareLieSubalgebra ⧸
          D.filtration.squareFiltration.layerIdeal (s + 1)) s (n k))
        (S : ∀ k, (Q k).Niltest w),
        (∀ k, (S k).normBound = 4) ∧ (∀ k, (S k).ComplexityLE ((p + C) ^ C)) ∧
        ∀ x, V.observable i (QuotientGroup.mk
            (D.filtration.realification.polynomialOrbitEval w (x + a) g)) *
          star (V.observable j (QuotientGroup.mk
            (D.filtration.realification.polynomialOrbitEval w (x + b) g))) =
          ∑ k, polarizationWeight k * (S k).eval x := by
  obtain ⟨A, _, hsquare⟩ := exists_uniform_two_shift_square s
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((X + 5 + Polynomial.C A) ^ A)
  refine ⟨C, hC, ?_⟩
  intro L I σ _ _ _ _ _ _ _ d D _ _ _ _ _ _ _ _ p V w g hp hD hw i j a b
  have hbound : (p + 5 + A) ^ A ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  let T : Fin 4 → D.Niltest w := fun k =>
    V.combinationNiltest g i j (polarizationPhase k) (polarizationPhase_norm k).le
  have hparts : ∀ k, ∃ (n : ℕ)
      (Q : RationalFilteredNilmanifold (D.filtration.squareLieSubalgebra ⧸
        D.filtration.squareFiltration.layerIdeal (s + 1)) s n) (S : Q.Niltest w),
      S.normBound = 4 ∧ S.ComplexityLE ((p + C) ^ C) ∧
      ∀ x, S.eval x = (T k).eval (x + a) * star ((T k).eval (x + b)) := by
    intro k
    obtain ⟨n, Q, _, hconstruct⟩ := hsquare D (p + 5) (by linarith) w hw (T k)
      (V.combinationNiltest_complexity g i j _ _ hp hD)
    obtain ⟨S, hSn, hSc, hSe⟩ := hconstruct
      (fun z => ((realifyFunctional V.frequency z.coord : ℝ) : CircleFourier.Circle))
      (fun z hz x => V.coordinateCombination_vertical i j (polarizationPhase k) z hz x) a b
    refine ⟨n, Q, S, ?_, hSc.mono hbound, hSe⟩
    calc
      S.normBound = (T k).normBound ^ 2 := hSn
      _ = 4 := by norm_num [T, combinationNiltest]
  choose n Q S hSn hSc hSe using hparts
  refine ⟨n, Q, S, hSn, hSc, ?_⟩
  intro x
  refine (complex_mixed_polarization _
    (V.observable j (QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval w (x + a) g)))
    (V.observable i (QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval w (x + b) g))) _).trans ?_
  apply Finset.sum_congr rfl
  intro k _
  rw [hSe k x]
  rfl

end Erdos3.RationalFilteredNilmanifold.UnitVerticalObservable

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PositiveShiftProductData
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct BigOperators

noncomputable def anchoredInputs {J : Type*} (j : J) : Finset (Bool ⊕ (J × Bool)) := by
  classical
  exact {Sum.inl true, Sum.inl false, Sum.inr (j, true), Sum.inr (j, false)}

theorem anchoredInputs_prod {J : Type*} (j : J) (f : (Bool ⊕ (J × Bool)) → ℂ) :
    (∏ i ∈ anchoredInputs j, f i) =
      f (.inl true) * f (.inl false) * f (.inr (j, true)) * f (.inr (j, false)) := by
  classical
  simp only [anchoredInputs, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
    Sum.inl.injEq, Bool.true_eq_false, Sum.inl_ne_inr, Sum.inr.injEq,
    Prod.mk.injEq, and_false, false_or, not_false_eq_true, Finset.prod_singleton]
  ring

namespace RationalFilteredNilmanifold

variable {J σ : Type*} {L : (Bool ⊕ (J × Bool)) → Type*}
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ} {d : (Bool ⊕ (J × Bool)) → ℕ}
  [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
  [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
  {D : ∀ i, RationalFilteredNilmanifold (L i) s (d i)} {w : σ → ℕ}

noncomputable def anchoredReferenceData
    (P : (D (.inl true)).Niltest w) (P₀ : (D (.inl false)).Niltest w)
    (A : ∀ j, (D (.inr (j, true))).Niltest w) (B : ∀ j, (D (.inr (j, false))).Niltest w) :
    ∀ i, (D i).Niltest w
  | .inl true => P
  | .inl false => P₀
  | .inr (j, true) => A j
  | .inr (j, false) => B j

noncomputable def anchoredObservableData
    (U : J → (D (.inl true)).Niltest w) (V : J → (D (.inl false)).Niltest w)
    (A : ∀ j, (D (.inr (j, true))).Niltest w) (B : ∀ j, (D (.inr (j, false))).Niltest w)
    (j : J) : ∀ i, (D i).Niltest w
  | .inl true => U j
  | .inl false => (V j).conjugate
  | .inr (k, true) => A k
  | .inr (k, false) => B k

noncomputable def anchoredFrequencyData
    (eta : J → L (.inl true) →ₗ[ℚ] ℚ) (theta : J → L (.inl false) →ₗ[ℚ] ℚ)
    (alpha : ∀ j, L (.inr (j, true)) →ₗ[ℚ] ℚ) (beta : ∀ j, L (.inr (j, false)) →ₗ[ℚ] ℚ)
    (j : J) : ∀ i, L i →ₗ[ℚ] ℚ
  | .inl true => eta j
  | .inl false => -theta j
  | .inr (k, true) => alpha k
  | .inr (k, false) => beta k

theorem anchoredObservableData_product
    (U : J → (D (.inl true)).Niltest w) (V : J → (D (.inl false)).Niltest w)
    (A : ∀ j, (D (.inr (j, true))).Niltest w) (B : ∀ j, (D (.inr (j, false))).Niltest w)
    (j : J) (x : σ → ℤ) :
    (∏ i ∈ anchoredInputs j, (anchoredObservableData U V A B j i).eval x) =
      (U j).eval x * star ((V j).eval x) * (A j).eval x * (B j).eval x := by
  rw [anchoredInputs_prod]
  rfl

end RationalFilteredNilmanifold
end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

noncomputable def anchoredOptionInputs {J : Type*} (j : J) : Finset (Option (Option J ⊕ J)) := by
  classical
  exact {none, some (.inl none), some (.inl (some j)), some (.inr j)}

theorem anchoredOptionInputs_prod {J : Type*} (j : J) (f : Option (Option J ⊕ J) → ℂ) :
    (∏ i ∈ anchoredOptionInputs j, f i) =
      f none * f (some (.inl none)) * f (some (.inl (some j))) * f (some (.inr j)) := by
  classical
  simp [anchoredOptionInputs]; ring

namespace RationalFilteredNilmanifold

variable {J σ : Type*} {L : Option (Option J ⊕ J) → Type*}
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ} {d : Option (Option J ⊕ J) → ℕ}
  [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
  [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
  {D : ∀ i, RationalFilteredNilmanifold (L i) s (d i)} {w : σ → ℕ}

noncomputable def anchoredOptionReferenceData
    (P : (D none).Niltest w) (P₀ : (D (some (.inl none))).Niltest w)
    (A : ∀ j, (D (some (.inl (some j)))).Niltest w) (B : ∀ j, (D (some (.inr j))).Niltest w) :
    ∀ i, (D i).Niltest w
  | none => P
  | some (.inl none) => P₀
  | some (.inl (some j)) => A j
  | some (.inr j) => B j

noncomputable def anchoredOptionObservableData
    (U : J → (D none).Niltest w) (V : J → (D (some (.inl none))).Niltest w)
    (A : ∀ j, (D (some (.inl (some j)))).Niltest w) (B : ∀ j, (D (some (.inr j))).Niltest w)
    (j : J) : ∀ i, (D i).Niltest w
  | none => U j
  | some (.inl none) => (V j).conjugate
  | some (.inl (some k)) => A k
  | some (.inr k) => B k

noncomputable def anchoredOptionFrequencyData
    (eta : J → L none →ₗ[ℚ] ℚ) (theta : J → L (some (.inl none)) →ₗ[ℚ] ℚ)
    (alpha : ∀ j, L (some (.inl (some j))) →ₗ[ℚ] ℚ)
    (beta : ∀ j, L (some (.inr j)) →ₗ[ℚ] ℚ) (j : J) : ∀ i, L i →ₗ[ℚ] ℚ
  | none => eta j
  | some (.inl none) => -theta j
  | some (.inl (some k)) => alpha k
  | some (.inr k) => beta k

theorem anchoredOptionObservableData_product
    (U : J → (D none).Niltest w) (V : J → (D (some (.inl none))).Niltest w)
    (A : ∀ j, (D (some (.inl (some j)))).Niltest w) (B : ∀ j, (D (some (.inr j))).Niltest w)
    (j : J) (x : σ → ℤ) :
    (∏ i ∈ anchoredOptionInputs j, (anchoredOptionObservableData U V A B j i).eval x) =
      (U j).eval x * star ((V j).eval x) * (A j).eval x * (B j).eval x := by
  rw [anchoredOptionInputs_prod]
  rfl

end RationalFilteredNilmanifold
end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct BigOperators

variable {J σ : Type*} [Fintype J] {L : (Bool ⊕ (J × Bool)) → Type*}
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ} {d : (Bool ⊕ (J × Bool)) → ℕ}
  [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
  [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
  [TopologicalSpace (ℝ ⊗[ℚ] (∀ i, L i))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L i))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, L i))] [T2Space (ℝ ⊗[ℚ] (∀ i, L i))]

theorem exists_anchored_product_family
    (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i)) {w : σ → ℕ}
    (P : (D (.inl true)).Niltest w) (P₀ : (D (.inl false)).Niltest w)
    (U : J → (D (.inl true)).Niltest w) (V : J → (D (.inl false)).Niltest w)
    (A : ∀ j, (D (.inr (j, true))).Niltest w) (B : ∀ j, (D (.inr (j, false))).Niltest w)
    (eta : J → L (.inl true) →ₗ[ℚ] ℚ) (theta : J → L (.inl false) →ₗ[ℚ] ℚ)
    (alpha : ∀ j, L (.inr (j, true)) →ₗ[ℚ] ℚ) (beta : ∀ j, L (.inr (j, false)) →ₗ[ℚ] ℚ)
    {p : ℝ} (hp : 2 ≤ p) (hcard : (Fintype.card (Bool ⊕ (J × Bool)) : ℝ) ≤ p)
    (hD : ∀ i, (D i).GeometryComplexityLE p)
    (hU : ∀ j, (U j).ComplexityLE p ∧ (U j).orbit = P.orbit ∧ (U j).normBound ≤ 1)
    (hV : ∀ j, (V j).ComplexityLE p ∧ (V j).orbit = P₀.orbit ∧ (V j).normBound ≤ 1)
    (hA : ∀ j, (A j).ComplexityLE p ∧ (A j).normBound ≤ 1)
    (hB : ∀ j, (B j).ComplexityLE p ∧ (B j).normBound ≤ 1)
    (heta : ∀ j k, rationalLogHeight (eta j ((D (.inl true)).basis k)) ≤ p)
    (htheta : ∀ j k, rationalLogHeight (theta j ((D (.inl false)).basis k)) ≤ p)
    (halpha : ∀ j k, rationalLogHeight (alpha j ((D (.inr (j, true))).basis k)) ≤ p)
    (hbeta : ∀ j k, rationalLogHeight (beta j ((D (.inr (j, false))).basis k)) ≤ p)
    (hvertU : ∀ j z, z ∈ (D (.inl true)).filtration.realification.subgroup s → ∀ x,
      (U j).observable (z • x) = CircleFourier.character
        ((realifyFunctional (eta j) z.coord : ℝ) : CircleFourier.Circle) * (U j).observable x)
    (hvertV : ∀ j z, z ∈ (D (.inl false)).filtration.realification.subgroup s → ∀ x,
      (V j).observable (z • x) = CircleFourier.character
        ((realifyFunctional (theta j) z.coord : ℝ) : CircleFourier.Circle) * (V j).observable x)
    (hvertA : ∀ j z, z ∈ (D (.inr (j, true))).filtration.realification.subgroup s → ∀ x,
      (A j).observable (z • x) = CircleFourier.character
        ((realifyFunctional (alpha j) z.coord : ℝ) : CircleFourier.Circle) * (A j).observable x)
    (hvertB : ∀ j z, z ∈ (D (.inr (j, false))).filtration.realification.subgroup s → ∀ x,
      (B j).observable (z • x) = CircleFourier.character
        ((realifyFunctional (beta j) z.coord : ℝ) : CircleFourier.Circle) * (B j).observable x) :
    ∃ (S0 : (pi D).Niltest w) (S : J → (pi D).Niltest w),
      S0.orbit = NilpotentLieFiltration.piRealOrbit (fun i => (D i).filtration)
        (fun i => (anchoredReferenceData P P₀ A B i).orbit) ∧
      S0.ComplexityLE (productNiltestBudget p) ∧
      ∀ j, (S j).orbit = S0.orbit ∧ (S j).normBound = 1 ∧
        (S j).ComplexityLE (productNiltestBudget p) ∧
        (∀ x, (S j).eval x = (U j).eval x * star ((V j).eval x) * (A j).eval x * (B j).eval x) ∧
        (∀ k, rationalLogHeight (piFrequency
          (selectedOrbitFrequencies (anchoredFrequencyData eta theta alpha beta j) (anchoredInputs j))
          ((pi D).basis k)) ≤ p) ∧
        (∀ z, z ∈ (pi D).filtration.realification.subgroup s → ∀ x,
          (S j).observable (z • x) = CircleFourier.character
            ((realifyFunctional (piFrequency (selectedOrbitFrequencies
              (anchoredFrequencyData eta theta alpha beta j) (anchoredInputs j))) z.coord : ℝ) :
                CircleFourier.Circle) * (S j).observable x) := by
  let ref := anchoredReferenceData P P₀ A B
  let row := anchoredObservableData U V A B
  let freq := anchoredFrequencyData eta theta alpha beta
  have horbit : ∀ j i, i ∈ anchoredInputs j → (row j i).orbit = (ref i).orbit := by
    intro j i _
    rcases i with a | ⟨k, a⟩ <;> cases a
    · exact (hV j).2.1
    · exact (hU j).2.1
    · rfl
    · rfl
  have hcomp : ∀ j i, i ∈ anchoredInputs j → (row j i).ComplexityLE p := by
    intro j i _
    rcases i with a | ⟨k, a⟩ <;> cases a
    · exact (hV j).1
    · exact (hU j).1
    · exact (hB k).1
    · exact (hA k).1
  have hcap : ∀ j i, i ∈ anchoredInputs j → (row j i).normBound ≤ 1 := by
    intro j i _
    rcases i with a | ⟨k, a⟩ <;> cases a
    · exact (hV j).2.2
    · exact (hU j).2.2
    · exact (hB k).2
    · exact (hA k).2
  have hheight : ∀ j i, i ∈ anchoredInputs j → ∀ k, rationalLogHeight (freq j i ((D i).basis k)) ≤ p := by
    intro j i _ k
    rcases i with a | ⟨l, a⟩ <;> cases a
    · change rationalLogHeight ((-theta j) ((D (.inl false)).basis k)) ≤ p
      simpa [rationalLogHeight] using htheta j k
    · exact heta j k
    · exact hbeta l k
    · exact halpha l k
  have hvert : ∀ j i, i ∈ anchoredInputs j → ∀ z,
      z ∈ (D i).filtration.realification.subgroup s → ∀ x,
      (row j i).observable (z • x) = CircleFourier.character
        ((realifyFunctional (freq j i) z.coord : ℝ) : CircleFourier.Circle) * (row j i).observable x := by
    intro j i _
    rcases i with a | ⟨k, a⟩ <;> cases a
    · exact (V j).conjugate_vertical (theta j) (hvertV j)
    · exact hvertU j
    · exact hvertB k
    · exact hvertA k
  obtain ⟨S0, S, hS0, hS0c, hS⟩ := exists_common_product_niltest_family D ref row anchoredInputs freq
    hp hcard hD horbit hcomp hcap hheight hvert
  refine ⟨S0, S, hS0, hS0c, ?_⟩
  intro j
  obtain ⟨hSo, hSn, hSc, hSeval, hSheight, hSvert⟩ := hS j
  exact ⟨hSo, hSn, hSc, fun x => (hSeval x).trans (anchoredObservableData_product U V A B j x),
    hSheight, hSvert⟩

end Erdos3.RationalFilteredNilmanifold

end

section

universe u

namespace Erdos3.PositiveShiftBasis

open Module RationalFilteredNilmanifold
open scoped TensorProduct

attribute [local instance] PositiveShiftBasis.lie PositiveShiftBasis.algebra
  PositiveShiftBasis.topology PositiveShiftBasis.topologicalAdd
  PositiveShiftBasis.continuousSMul PositiveShiftBasis.hausdorff
attribute [local instance_reducible] optionLieSpace

variable {s N : ℕ} [NeZero N] {q : ℝ} {a J : ZMod N → ℝ}
  (B : PositiveShiftBasis.{u} s N q a J)

abbrev anchoredLieSpace (L M : Fin B.count → Type u) :=
  optionLieSpace B.L (sumLieSpace (optionLieSpace B.L L) M)

abbrev anchoredDimension (d e : Fin B.count → ℕ) :=
  optionDimension B.dim (Sum.elim (optionDimension B.dim d) e)

variable {L M : Fin B.count → Type u}
  [∀ j, LieRing (L j)] [∀ j, LieAlgebra ℚ (L j)]
  [∀ j, LieRing (M j)] [∀ j, LieAlgebra ℚ (M j)] {d e : Fin B.count → ℕ}
  (D : ∀ j, RationalFilteredNilmanifold (L j) s (d j))
  (E : ∀ j, RationalFilteredNilmanifold (M j) s (e j))

noncomputable def anchoredFactors : ∀ i : Option (Option (Fin B.count) ⊕ Fin B.count),
    RationalFilteredNilmanifold (B.anchoredLieSpace L M i) s (B.anchoredDimension d e i) :=
  optionFactors B.model (sumFactors (optionFactors B.model D) E)

theorem anchoredFactors_geometry {p : ℝ} (hqp : q ≤ p)
    (hD : ∀ j, (D j).GeometryComplexityLE p) (hE : ∀ j, (E j).GeometryComplexityLE p) :
    ∀ i, (B.anchoredFactors D E i).GeometryComplexityLE p := by
  intro i
  rcases i with _ | ((_ | j) | j)
  · exact B.geometry.mono B.model hqp
  · exact B.geometry.mono B.model hqp
  · exact hD j
  · exact hE j

def anchoredWeights (w : Fin B.dim → ℕ) (v : ∀ j, Fin (d j) → ℕ) (v' : ∀ j, Fin (e j) → ℕ) :
    ∀ i, Fin (B.anchoredDimension d e i) → ℕ
  | none => w
  | some (.inl none) => w
  | some (.inl (some j)) => v j
  | some (.inr j) => v' j

theorem anchoredFactors_layers (w : Fin B.dim → ℕ) (v : ∀ j, Fin (d j) → ℕ) (v' : ∀ j, Fin (e j) → ℕ)
    (hw : ∀ k, B.model.filtration.layer k = Submodule.span ℚ (B.model.basis '' {i | k ≤ w i}))
    (hv : ∀ j k, (D j).filtration.layer k = Submodule.span ℚ ((D j).basis '' {i | k ≤ v j i}))
    (hv' : ∀ j k, (E j).filtration.layer k = Submodule.span ℚ ((E j).basis '' {i | k ≤ v' j i})) :
    ∀ i k, (B.anchoredFactors D E i).filtration.layer k =
      Submodule.span ℚ ((B.anchoredFactors D E i).basis '' {j | k ≤ B.anchoredWeights w v v' i j}) := by
  intro i k
  rcases i with _ | ((_ | j) | j)
  · exact hw k
  · exact hw k
  · exact hv j k
  · exact hv' j k

end Erdos3.PositiveShiftBasis

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.NativeIntegerSelfEquivalence
noncomputable section
namespace OAI

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

theorem exists_integer_self_equivalence {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ} (W : NativeMultidegreeNilcharacter (fun _ : σ => 1) p),
      NativeIntegerVectorEquivalence (Fintype.card σ - 1) ((p + C) ^ C) W.eval W.eval := by
  obtain ⟨a, _, hadd⟩ := exists_multilinearity_equivalence (σ := σ)
  obtain ⟨c, _, htrans⟩ := NativeIntegerVectorEquivalence.exists_trans_budget
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (((X + Polynomial.C a) ^ a + Polynomial.C c) ^ c)
  refine ⟨C, hC, ?_⟩
  intro p W
  classical
  let i : σ := Classical.arbitrary σ
  let A : Option σ → ((σ → ℤ) →+ ℤ) := fun j => match j with
    | none => 0
    | some k => ⟨⟨fun x => x k, rfl⟩, fun _ _ => rfl⟩
  let E := (hadd W i).linearPullbackHom A
  have hleft (k : Fin W.outputDim) (x : σ → ℤ) :
      coordinateSumVector W.eval i k (fun j => A j x) = W.eval k x := by
    simp [coordinateSumVector, coordinateAdditionInputs, A]
  have hunit (x : σ → ℤ) :
      ∑ k, ‖coordinateTensorVector W.eval i k (fun j => A j x)‖ ^ 2 = 1 :=
    coordinateTensorVector_unit W.eval W.unit_eval i _
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hq : 0 ≤ (p + a) ^ a := by positivity
  have F := htrans hq E E.symm hunit
  have hcost : ((p + a) ^ a + c) ^ c ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  simpa only [hleft] using F.mono hcost

end Erdos3.NativeMultidegreeNilcharacter

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeNilcharacterTranslationEquivalence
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

noncomputable def coordinateProduct (i j : I) (x : D.Space) : ℂ :=
  V.observable i x * star (V.observable j x)

theorem coordinateProduct_norm (i j : I) (x : D.Space) :
    ‖V.coordinateProduct i j x‖ ≤ 1 := by
  simpa only [coordinateProduct, norm_mul, norm_star, mul_one] using
    mul_le_mul (V.norm i x) (V.norm j x) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)

theorem coordinateProduct_lipschitz (i j : I) :
    letI := D.metricSpace
    LipschitzWith (2 * V.lipBound) (V.coordinateProduct i j) := by
  let := D.metricSpace
  exact (lipschitz_mul_star_of_bounds (V.observable i) (V.observable j)
    (Bf := 1) (Bg := 1) (V.lipschitz i) (V.lipschitz j) (V.norm i) (V.norm j)).weaken
      (by simp only [one_mul, two_mul]; exact le_rfl)

theorem coordinateProduct_invariant (i j : I) (z : D.RealGroup) (hz : z ∈ T) (x : D.Space) :
    V.coordinateProduct i j (z • x) = V.coordinateProduct i j x := by
  let c := CircleFourier.character ((realifyFunctional V.frequency z.coord : ℝ) : CircleFourier.Circle)
  have hc : c * star c = 1 := by
    change CircleFourier.character ((realifyFunctional V.frequency z.coord : ℝ) : CircleFourier.Circle) *
      star (CircleFourier.character ((realifyFunctional V.frequency z.coord : ℝ) : CircleFourier.Circle)) = 1
    rw [← CircleFourier.character_neg, ← CircleFourier.character_add,
      add_neg_cancel, CircleFourier.character_zero]
  unfold coordinateProduct
  rw [V.vertical i z hz, V.vertical j z hz, star_mul]
  change (c * V.observable i x) * (star (V.observable j x) * star c) = _
  calc
    _ = (c * star c) * (V.observable i x * star (V.observable j x)) := by ring
    _ = _ := by rw [hc, one_mul]

noncomputable def productNiltest {w : σ → ℕ}
    (g : D.filtration.realification.PolynomialOrbit w) (i j : I) : D.Niltest w where
  orbit := g
  observable := V.coordinateProduct i j
  normBound := 1
  lipBound := 2 * V.lipBound
  norm_le := V.coordinateProduct_norm i j
  lipschitz := V.coordinateProduct_lipschitz i j

theorem productNiltest_complexity {w : σ → ℕ}
    (g : D.filtration.realification.PolynomialOrbit w) (i j : I)
    (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p) :
    (V.productNiltest g i j).ComplexityLE (p + 4) := by
  refine ⟨hD.mono D (by linarith), ?_⟩
  change Real.log (2 + (1 : ℝ) + ((2 * V.lipBound : ℝ≥0) : ℝ)) ≤ p + 4
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  simp only [NNReal.coe_mul, NNReal.coe_ofNat]
  calc
    _ ≤ 5 * Real.exp p := by nlinarith [V.lip_bound, Real.one_le_exp hp]
    _ ≤ Real.exp 4 * Real.exp p := mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (4 : ℝ)]) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add, add_comm]

end Erdos3.RationalFilteredNilmanifold.UnitVerticalObservable

end

section

namespace Erdos3.RationalFilteredNilmanifold.UnitVerticalObservable

open scoped TensorProduct

theorem exists_lower_product_family (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L I σ : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype I]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L (s + 1) d) {p : ℝ}
      (V : D.UnitVerticalObservable (D.filtration.realification.subgroup (s + 1)) I p)
      {w : σ → ℕ} (g : D.filtration.realification.PolynomialOrbit w),
      0 ≤ p → D.GeometryComplexityLE p →
      ∃ n : ℕ, n ≤ d ∧
        ∃ Q : RationalFilteredNilmanifold (L ⧸ D.filtration.layerIdeal (s + 1)) s n,
          ∃ hQF : Q.filtration = D.filtration.quotientTop,
          Q.lattice = D.lattice.map
            (D.filtration.quotientStepHom (D.filtration.layerIdeal (s + 1)) le_rfl) ∧
          Q.GeometryComplexityLE ((p + C) ^ C) ∧
          letI := moduleTopology ℝ (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1)))
          letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1))) :=
            IsModuleTopology.isTopologicalAddGroup ℝ _
          letI : T2Space (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1))) :=
            realification_moduleTopology_t2 Q.basis
          ∃ S : I → I → Q.Niltest w,
            (∀ i j, (S i j).orbit = D.topQuotientOrbit Q hQF g) ∧
            (∀ i j, (S i j).normBound = 1) ∧
            (∀ i j, (S i j).ComplexityLE ((p + C) ^ C)) ∧
            ∀ i j x, (S i j).eval x = V.coordinateProduct i j
              (QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval w x g)) := by
  obtain ⟨a, _, hdescent⟩ := exists_topInvariant_niltest_budget s
  let X : Polynomial ℕ := Polynomial.X
  let R := (X + 7) ^ 11
  obtain ⟨C, hC, hpoly⟩ := exists_natPolynomial_eval_budget ((R + Polynomial.C a) ^ a + R)
  refine ⟨C, hC, ?_⟩
  intro L I σ _ _ _ _ _ _ _ d D p V w g hp hD
  let q := (p + 7) ^ 11
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hp4q : p + 4 ≤ q := by
    apply (show p + 4 ≤ p + 7 by linarith).trans
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ p + 7) (by decide : 1 ≤ 11)
  have hbudget : (q + a) ^ a + q ≤ (p + C) ^ C := by
    simpa [q, R, X, Polynomial.eval₂_pow] using hpoly p hp
  have hqa : 0 ≤ (q + a) ^ a := by positivity
  have hqC : q ≤ (p + C) ^ C := (by linarith : q ≤ (q + a) ^ a + q).trans hbudget
  have haC : (q + a) ^ a ≤ (p + C) ^ C := (by linarith : (q + a) ^ a ≤ (q + a) ^ a + q).trans hbudget
  obtain ⟨n, hn, Q, hQF, hQL, hQ, he, _⟩ := D.exists_controlled_top_quotient
    (by linarith : 0 ≤ p + 4) (hD.mono D (by linarith : p ≤ p + 4))
  have hQg : Q.GeometryComplexityLE q := by
    simpa only [show p + 4 + 3 = p + 7 by ring] using hQ
  have heq : ∀ i j, rationalLogHeight (Q.basis.repr
      (lieQuotientMap (D.filtration.layerIdeal (s + 1)) (D.basis j)) i) ≤ q := by
    intro i j
    apply (he j i).trans
    change (p + 4 + 3) ^ 5 ≤ (p + 7) ^ 11
    rw [show p + 4 + 3 = p + 7 by ring]
    exact pow_le_pow_right₀ (by linarith) (by decide)
  refine ⟨n, hn, Q, hQF, hQL, hQg.mono Q hqC, ?_⟩
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1)))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1))) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1))) :=
    realification_moduleTopology_t2 Q.basis
  have hS := fun i j => hdescent D Q hQF hQL (V.productNiltest g i j) q hq
    ((V.productNiltest_complexity g i j hp hD).mono hp4q) hQg heq
    (fun z hz x => V.coordinateProduct_invariant i j z hz x)
  choose S hSo hSn hSc hSe using hS
  exact ⟨S, hSo, hSn, fun i j => (hSc i j).mono haC, hSe⟩

end Erdos3.RationalFilteredNilmanifold.UnitVerticalObservable

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

namespace NativeNilsequenceExpansion

noncomputable def ofNiltest {L : Type} [LieRing L] [LieAlgebra ℚ L]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {s d N : ℕ} [NeZero N] {p : ℝ} (D : RationalFilteredNilmanifold L s d)
    (T : D.Niltest (fun _ : Unit => 1)) (hT : T.ComplexityLE p) :
    NativeNilsequenceExpansion s N p (fun x => T.evalCyclic N (fun _ => x)) := by
  have hp : 0 ≤ p := (Nat.cast_nonneg d).trans hT.1.1
  have he : 1 ≤ Real.exp p := Real.one_le_exp hp
  exact ofFamily (I := Unit) (fun _ => D) (fun _ => T) (fun _ => 1)
    (by simpa only [Fintype.card_unique, Nat.cast_one] using he) (fun _ => hT)
    (by simpa using he) (fun _ => by simp)

end NativeNilsequenceExpansion

namespace RationalFilteredNilmanifold.UnitVerticalObservable

theorem exists_self_equivalence_budget (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type} {I : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype I]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d N : ℕ} [NeZero N] (D : RationalFilteredNilmanifold L (s + 1) d) {p : ℝ}
      (V : D.UnitVerticalObservable (D.filtration.realification.subgroup (s + 1)) I p)
      (g : D.filtration.realification.PolynomialOrbit (fun _ : Unit => 1)),
      0 ≤ p → D.GeometryComplexityLE p → (Fintype.card I : ℝ) ≤ Real.exp p →
      NativeVectorEquivalence s N ((p + C) ^ C)
        (fun i x => V.observable i (QuotientGroup.mk
          (D.filtration.realification.polynomialOrbitEval (fun _ => 1) (fun _ => (x.val : ℤ)) g)))
        (fun i x => V.observable i (QuotientGroup.mk
          (D.filtration.realification.polynomialOrbitEval (fun _ => 1) (fun _ => (x.val : ℤ)) g))) := by
  obtain ⟨C, hC, hfamily⟩ := exists_lower_product_family s
  refine ⟨C, hC, ?_⟩
  intro L I _ _ _ _ _ _ _ d N _ D p V g hp hD hI
  have hCr : (2 : ℝ) ≤ C := by exact_mod_cast hC
  have hpC : p ≤ (p + C) ^ C := by
    apply (show p ≤ p + C by linarith).trans
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ p + C)
      (by omega : 1 ≤ C)
  have hd := hI.trans (Real.exp_le_exp.mpr hpC)
  obtain ⟨n, _, Q, _, _, _, hS⟩ := hfamily D V g hp hD
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1)))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1))) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1))) :=
    realification_moduleTopology_t2 Q.basis
  obtain ⟨S, _, _, hSc, hSe⟩ := hS
  refine ⟨hd, hd, ?_⟩
  intro i j
  have heq : (fun x : ZMod N => (S i j).evalCyclic N (fun _ => x)) =
      (fun x => V.observable i (QuotientGroup.mk
        (D.filtration.realification.polynomialOrbitEval (fun _ => 1) (fun _ => (x.val : ℤ)) g)) *
        star (V.observable j (QuotientGroup.mk
          (D.filtration.realification.polynomialOrbitEval (fun _ => 1) (fun _ => (x.val : ℤ)) g)))) := by
    funext x
    exact hSe i j (fun _ => (x.val : ℤ))
  exact ⟨heq ▸ NativeNilsequenceExpansion.ofNiltest Q (S i j) (hSc i j)⟩

end RationalFilteredNilmanifold.UnitVerticalObservable

end Erdos3

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff

theorem exists_self_equivalence_budget (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (N : ℕ) [NeZero N] {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : Unit => s + 1) p),
      NativeVectorEquivalence s N ((p + C) ^ C)
        (fun i x => W.evalCyclic N i (fun _ => x))
        (fun i x => W.evalCyclic N i (fun _ => x)) := by
  obtain ⟨C, hC, hself⟩ := RationalFilteredNilmanifold.UnitVerticalObservable.exists_self_equivalence_budget s
  refine ⟨C, hC, ?_⟩
  intro N _ p W
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have htop : W.multi.realSubgroup (fun _ : Unit => s + 1) =
      W.model.filtration.realification.subgroup (s + 1) := by
    simpa only [Fintype.sum_unique] using W.multi.realSubgroup_top
  let V : W.model.UnitVerticalObservable
      (W.model.filtration.realification.subgroup (s + 1)) (Fin W.outputDim) p :=
    { W.vertical with
      vertical := fun i z hz x => W.vertical.vertical i z (htop.symm ▸ hz) x
      integral := fun z hz hL => W.vertical.integral z (htop.symm ▸ hz) hL }
  have hI : (Fintype.card (Fin W.outputDim) : ℝ) ≤ Real.exp p := by
    simpa only [Fintype.card_fin] using W.output_bound
  have h := hself (N := N) W.model V (W.multi.orbitToOrdinary W.orbit) hp W.complexity.1 hI
  have heval (i : Fin W.outputDim) (x : ZMod N) :
      V.observable i (QuotientGroup.mk
        (W.model.filtration.realification.polynomialOrbitEval (fun _ => 1)
          (fun _ => (x.val : ℤ)) (W.multi.orbitToOrdinary W.orbit))) =
      W.evalCyclic N i (fun _ => x) := by
    rw [W.multi.orbitToOrdinary_eval]
    rfl
  convert h using 1 <;> funext i x <;> exact (heval i x).symm

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3.RationalFilteredNilmanifold.UnitVerticalObservable

open scoped TensorProduct BigOperators

theorem exists_translation_equivalence_budget (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type} {I : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype I]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d N : ℕ} [NeZero N] (D : RationalFilteredNilmanifold L (s + 1) d) {p : ℝ}
      (V : D.UnitVerticalObservable (D.filtration.realification.subgroup (s + 1)) I p)
      (g : D.filtration.realification.PolynomialOrbit (fun _ : Unit => 1)),
      0 ≤ p → D.GeometryComplexityLE p → (Fintype.card I : ℝ) ≤ Real.exp p → ∀ a b : ℤ,
      NativeVectorEquivalence s N ((p + C) ^ C)
        (fun i x => V.observable i (D.integerOrbitPoint g ((x.val : ℤ) + a)))
        (fun i x => V.observable i (D.integerOrbitPoint g ((x.val : ℤ) + b))) := by
  obtain ⟨A, _, hexpand⟩ := exists_shifted_product_expansion s
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + Polynomial.C A) ^ A + X + 4)
  refine ⟨C, hC, ?_⟩
  intro L I _ _ _ _ _ _ _ d N _ D p V g hp hD hI a b
  let r := (p + A) ^ A
  let q := r + p + 4
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hpq : p ≤ q := by dsimp [q]; linarith
  have hrq : r ≤ q := by dsimp [q]; linarith
  have hq : 0 ≤ q := hp.trans hpq
  have hbound : q ≤ (p + C) ^ C := by
    simpa [q, r, X, Polynomial.eval₂_pow] using hbudget p hp
  have hd := hI.trans (Real.exp_le_exp.mpr (hpq.trans hbound))
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra) :=
    realification_moduleTopology_t2 (Module.finBasis ℚ D.filtration.squareLieSubalgebra)
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (D.filtration.squareLieSubalgebra ⧸
    D.filtration.squareFiltration.layerIdeal (s + 1)))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (D.filtration.squareLieSubalgebra ⧸
      D.filtration.squareFiltration.layerIdeal (s + 1))) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (D.filtration.squareLieSubalgebra ⧸
      D.filtration.squareFiltration.layerIdeal (s + 1))) :=
    realification_moduleTopology_t2 (Module.finBasis ℚ (D.filtration.squareLieSubalgebra ⧸
      D.filtration.squareFiltration.layerIdeal (s + 1)))
  refine ⟨hd, hd, ?_⟩
  intro i j
  obtain ⟨n, Q, S, _, hSc, hSe⟩ := hexpand D V g hp hD (fun _ => Nat.zero_lt_one)
    i j (fun _ => a) (fun _ => b)
  have hcard : (Fintype.card (Fin 4) : ℝ) ≤ Real.exp q := by
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    have h4 : 4 ≤ q := by dsimp [q]; linarith
    linarith [Real.add_one_le_exp q]
  have hcost : (∑ k, ‖polarizationWeight k‖) ≤ Real.exp q := by
    rw [polarizationWeight_cost]
    exact Real.one_le_exp hq
  have E : NativeNilsequenceExpansion s N q
      (fun x => V.observable i (D.integerOrbitPoint g ((x.val : ℤ) + a)) *
        star (V.observable j (D.integerOrbitPoint g ((x.val : ℤ) + b)))) :=
    NativeNilsequenceExpansion.ofFamily Q S polarizationWeight hcard
      (fun k => (hSc k).mono hrq) hcost (fun x => hSe (fun _ => (x.val : ℤ)))
  exact ⟨E.mono hbound⟩

end Erdos3.RationalFilteredNilmanifold.UnitVerticalObservable

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff

theorem exists_translation_equivalence_budget (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (N : ℕ) [NeZero N] {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : Unit => s + 1) p) (a b : ℤ),
      NativeVectorEquivalence s N ((p + C) ^ C)
        (fun i x => W.eval i (fun _ => (x.val : ℤ) + a))
        (fun i x => W.eval i (fun _ => (x.val : ℤ) + b)) := by
  obtain ⟨C, hC, htranslate⟩ :=
    RationalFilteredNilmanifold.UnitVerticalObservable.exists_translation_equivalence_budget s
  refine ⟨C, hC, ?_⟩
  intro N _ p W a b
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have htop : W.multi.realSubgroup (fun _ : Unit => s + 1) =
      W.model.filtration.realification.subgroup (s + 1) := by
    simpa only [Fintype.sum_unique] using W.multi.realSubgroup_top
  let V : W.model.UnitVerticalObservable
      (W.model.filtration.realification.subgroup (s + 1)) (Fin W.outputDim) p :=
    { W.vertical with
      vertical := fun i z hz x => W.vertical.vertical i z (htop.symm ▸ hz) x
      integral := fun z hz hL => W.vertical.integral z (htop.symm ▸ hz) hL }
  have hI : (Fintype.card (Fin W.outputDim) : ℝ) ≤ Real.exp p := by
    simpa only [Fintype.card_fin] using W.output_bound
  have h := htranslate (N := N) W.model V (W.multi.orbitToOrdinary W.orbit)
    hp W.complexity.1 hI a b
  have heval (i : Fin W.outputDim) (x : ZMod N) (c : ℤ) :
      V.observable i (W.model.integerOrbitPoint (W.multi.orbitToOrdinary W.orbit) ((x.val : ℤ) + c)) =
      W.eval i (fun _ => (x.val : ℤ) + c) := by
    unfold RationalFilteredNilmanifold.integerOrbitPoint
    rw [W.multi.orbitToOrdinary_eval]
    rfl
  convert h using 1 <;> funext i x <;> exact (heval i x _).symm

end Erdos3.NativeMultidegreeNilcharacter

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AnchoredKernelInvariance
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct

variable {ι J : Type*} [Fintype ι] {L : ι → Type*}
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ} {d : ι → ℕ}
  (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))

theorem refiltered_product_kernel_invariant (a : ι)
    (W : LieSubalgebra ℚ (pi D).filtration.AssociatedGraded)
    (eta : J → ∀ i, L i →ₗ[ℚ] ℚ) (S : (D a).Space → ℂ)
    (hinvariant : ∀ z, z ∈ (D a).filtration.realification.subgroup s →
      (∀ j, realifyFunctional (eta j a) z.coord = 0) → ∀ x, S (z • x) = S x)
    (hfrequency : ∀ j x, x ∈ (pi D).filtration.realGradedRefiltrationLayer W s →
      realifyFunctional (piFrequency (eta j)) x = 0)
    (z : (pi D).RealGroup) (hz : z.coord ∈ (pi D).filtration.realGradedRefiltrationLayer W s)
    (hkernel : ∀ i, i ≠ a → productProjectionHom D i z = 1) (x : (D a).Space) :
    S (productProjectionHom D a z • x) = S x := by
  have htop : z ∈ (pi D).filtration.realification.subgroup s :=
    (pi D).filtration.realGradedRefiltrationLayer_le W s hz
  apply hinvariant _ (productProjectionHom_mem_layer D a s z htop) _ x
  intro j
  apply realify_component_zero_of_piFrequency_zero (eta j) a z.coord (hfrequency j z.coord hz)
  intro i hi
  have h := congrArg NilpotentLieBCHGroup.coord (hkernel i hi)
  simpa only [productProjectionHom, NilpotentLieBCHGroup.realificationMap_coord,
    NilpotentLieBCHGroup.coord_one] using h

theorem refiltered_product_pullback_invariant (a : ι)
    (W : LieSubalgebra ℚ (pi D).filtration.AssociatedGraded)
    (eta : J → ∀ i, L i →ₗ[ℚ] ℚ) (S : (D a).Space → ℂ)
    (hinvariant : ∀ z, z ∈ (D a).filtration.realification.subgroup s →
      (∀ j, realifyFunctional (eta j a) z.coord = 0) → ∀ x, S (z • x) = S x)
    (hfrequency : ∀ j x, x ∈ (pi D).filtration.realGradedRefiltrationLayer W s →
      realifyFunctional (piFrequency (eta j)) x = 0)
    (z : (pi D).RealGroup) (hz : z.coord ∈ (pi D).filtration.realGradedRefiltrationLayer W s)
    (hkernel : ∀ i, i ≠ a → productProjectionHom D i z = 1) (x : (pi D).Space) :
    S (productProjection D a (z • x)) = S (productProjection D a x) := by
  rw [productProjection_smul]
  exact refiltered_product_kernel_invariant D a W eta S hinvariant hfrequency z hz hkernel _

theorem refiltered_top_commutes
    (W : LieSubalgebra ℚ (pi D).filtration.AssociatedGraded)
    (z : (pi D).RealGroup) (hz : z.coord ∈ (pi D).filtration.realGradedRefiltrationLayer W s)
    (g : (pi D).RealGroup) : Commute z g :=
  (pi D).filtration.realification.top_commutes z
    ((pi D).filtration.realGradedRefiltrationLayer_le W s hz) g

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct

variable {J : Type*} [Fintype J] {L : (Bool ⊕ (J × Bool)) → Type*}
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ} {d : (Bool ⊕ (J × Bool)) → ℕ}
  (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))
  (W : LieSubalgebra ℚ (pi D).filtration.AssociatedGraded)
  (eta : J → L (.inl true) →ₗ[ℚ] ℚ) (theta : J → L (.inl false) →ₗ[ℚ] ℚ)
  (alpha : ∀ j, L (.inr (j, true)) →ₗ[ℚ] ℚ) (beta : ∀ j, L (.inr (j, false)) →ₗ[ℚ] ℚ)
  (hfrequency : ∀ j x, x ∈ (pi D).filtration.realGradedRefiltrationLayer W s →
    realifyFunctional (piFrequency
      (selectedOrbitFrequencies (anchoredFrequencyData eta theta alpha beta j) (anchoredInputs j))) x = 0)

include hfrequency

theorem anchored_kernel_frequency_zero
    (z : (pi D).RealGroup) (hz : z.coord ∈ (pi D).filtration.realGradedRefiltrationLayer W s)
    (hkernel : ∀ i, i ≠ .inl true → productProjectionHom D i z = 1) (j : J) :
    realifyFunctional (eta j) (productProjectionHom D (.inl true) z).coord = 0 := by
  have h := realify_component_zero_of_piFrequency_zero
    (selectedOrbitFrequencies (anchoredFrequencyData eta theta alpha beta j) (anchoredInputs j))
    (.inl true) z.coord (hfrequency j z.coord hz) (fun i hi => by
      have hk := congrArg NilpotentLieBCHGroup.coord (hkernel i hi)
      simpa only [productProjectionHom, NilpotentLieBCHGroup.realificationMap_coord,
        NilpotentLieBCHGroup.coord_one] using hk)
  simpa [selectedOrbitFrequencies, anchoredFrequencyData, anchoredInputs,
    productProjectionHom, NilpotentLieBCHGroup.realificationMap_coord] using h

theorem anchored_kernel_observable_invariant
    (S : (D (.inl true)).Space → ℂ)
    (hinvariant : ∀ z, z ∈ (D (.inl true)).filtration.realification.subgroup s →
      (∀ j, realifyFunctional (eta j) z.coord = 0) → ∀ x, S (z • x) = S x)
    (z : (pi D).RealGroup) (hz : z.coord ∈ (pi D).filtration.realGradedRefiltrationLayer W s)
    (hkernel : ∀ i, i ≠ .inl true → productProjectionHom D i z = 1)
    (x : (D (.inl true)).Space) :
    S (productProjectionHom D (.inl true) z • x) = S x := by
  apply hinvariant _ (productProjectionHom_mem_layer D (.inl true) s z
    ((pi D).filtration.realGradedRefiltrationLayer_le W s hz))
  exact anchored_kernel_frequency_zero D W eta theta alpha beta hfrequency z hz hkernel

theorem anchored_frozen_observable_invariant
    (S : (D (.inl true)).Space → ℂ)
    (hinvariant : ∀ z, z ∈ (D (.inl true)).filtration.realification.subgroup s →
      (∀ j, realifyFunctional (eta j) z.coord = 0) → ∀ x, S (z • x) = S x)
    (E R b z : (pi D).RealGroup)
    (hz : z.coord ∈ (pi D).filtration.realGradedRefiltrationLayer W s)
    (hkernel : ∀ i, i ≠ .inl true → productProjectionHom D i z = 1) :
    S (QuotientGroup.mk (productProjectionHom D (.inl true) (E * (z * b) * R))) =
      S (QuotientGroup.mk (productProjectionHom D (.inl true) (E * b * R))) := by
  have hcommute := refiltered_top_commutes D W z hz E
  have heq : E * (z * b) * R = z * (E * b * R) := by
    calc
      E * (z * b) * R = (E * z) * b * R := by simp only [mul_assoc]
      _ = (z * E) * b * R := by rw [hcommute.eq]
      _ = z * (E * b * R) := by simp only [mul_assoc]
  rw [heq, map_mul]
  exact anchored_kernel_observable_invariant D W eta theta alpha beta hfrequency S hinvariant
    z hz hkernel (QuotientGroup.mk (productProjectionHom D (.inl true) (E * b * R)))

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.NativeIntegerEquivalenceFiniteFamily
noncomputable section
namespace OAI

section

namespace Erdos3.NativeIntegerVectorEquivalence

open scoped BigOperators

theorem exists_fin_product_budget (n : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ I J : Type*} [Fintype I] [Fintype J] {s : ℕ} {p : ℝ}
      (f : Fin n → I → (σ → ℤ) → ℂ) (g : Fin n → J → (σ → ℤ) → ℂ),
      0 ≤ p → (Fintype.card I : ℝ) ≤ Real.exp p → (Fintype.card J : ℝ) ≤ Real.exp p →
      (∀ i, NativeIntegerVectorEquivalence s p (f i) (g i)) →
      NativeIntegerVectorEquivalence s ((p + C) ^ C)
        (fun a : Fin n → I => fun x => ∏ i, f i (a i) x)
        (fun b : Fin n → J => fun x => ∏ i, g i (b i) x) := by
  obtain ⟨A, _, hprod⟩ := NativeIntegerExpansion.exists_fin_prod_budget n
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + Polynomial.C A) ^ A + Polynomial.C n * X)
  refine ⟨C, hC, ?_⟩
  intro σ I J _ _ s p f g hp hI hJ E
  have hsum : (p + A) ^ A + n * p ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  have hcost : (p + A) ^ A ≤ (p + C) ^ C := by
    have hn : 0 ≤ (n : ℝ) * p := mul_nonneg (Nat.cast_nonneg _) hp
    linarith
  have hnp : (n : ℝ) * p ≤ (p + C) ^ C := by
    have ha : 0 ≤ (p + A) ^ A := by positivity
    linarith
  have hIn : (Fintype.card (Fin n → I) : ℝ) ≤ Real.exp ((p + C) ^ C) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    calc
      _ ≤ (Real.exp p) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg _) hI n
      _ = Real.exp ((n : ℝ) * p) := (Real.exp_nat_mul p n).symm
      _ ≤ _ := Real.exp_le_exp.mpr hnp
  have hJn : (Fintype.card (Fin n → J) : ℝ) ≤ Real.exp ((p + C) ^ C) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    calc
      _ ≤ (Real.exp p) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg _) hJ n
      _ = Real.exp ((n : ℝ) * p) := (Real.exp_nat_mul p n).symm
      _ ≤ _ := Real.exp_le_exp.mpr hnp
  refine ⟨hIn, hJn, ?_⟩
  intro a b
  obtain ⟨F⟩ := hprod (σ := σ) (w := fun _ : σ => 1) (s := s)
    (fun k x => f k (a k) x * star (g k (b k) x)) hp
    (fun k => (E k).expansion (a k) (b k))
  have heq : (fun x => ∏ k, f k (a k) x * star (g k (b k) x)) =
      (fun x => (∏ k, f k (a k) x) * star (∏ k, g k (b k) x)) := by
    funext x
    simp only [Finset.prod_mul_distrib, star_prod]
  exact ⟨heq ▸ F.mono hcost⟩

end Erdos3.NativeIntegerVectorEquivalence

end

section

namespace Erdos3.NativeIntegerVectorEquivalence

open scoped BigOperators

theorem conjugationPower {σ I J : Type*} [Fintype I] [Fintype J] {s : ℕ} {p : ℝ}
    {f : I → (σ → ℤ) → ℂ} {g : J → (σ → ℤ) → ℂ}
    (E : NativeIntegerVectorEquivalence s p f g) (n : ℕ) :
    NativeIntegerVectorEquivalence s p
      (fun i x => Erdos3.conjugationPower n (f i x))
      (fun j x => Erdos3.conjugationPower n (g j x)) := by
  induction n with
  | zero => exact E
  | succ n ih => exact ih.conjugate

theorem exists_finite_product_budget (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ I J : Type*} [Fintype I] [Fintype J] {s : ℕ} {p : ℝ}
      (f : ι → I → (σ → ℤ) → ℂ) (g : ι → J → (σ → ℤ) → ℂ),
      0 ≤ p → (Fintype.card I : ℝ) ≤ Real.exp p → (Fintype.card J : ℝ) ≤ Real.exp p →
      (∀ i, NativeIntegerVectorEquivalence s p (f i) (g i)) →
      NativeIntegerVectorEquivalence s ((p + C) ^ C)
        (fun a : ι → I => fun x => ∏ i, f i (a i) x)
        (fun b : ι → J => fun x => ∏ i, g i (b i) x) := by
  obtain ⟨C, hC, hprod⟩ := exists_fin_product_budget (Fintype.card ι)
  refine ⟨C, hC, ?_⟩
  intro σ I J _ _ s p f g hp hI hJ E
  classical
  let e := (Fintype.equivFin ι).symm
  have F := hprod (fun j => f (e j)) (fun j => g (e j)) hp hI hJ (fun j => E (e j))
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Fintype.card_fun, Fintype.card_fin] using F.left_dimension
  · simpa only [Fintype.card_fun, Fintype.card_fin] using F.right_dimension
  · intro a b
    have h := F.expansion (fun j => a (e j)) (fun j => b (e j))
    have hf (x : σ → ℤ) : (∏ j, f (e j) (a (e j)) x) = ∏ i, f i (a i) x :=
      e.prod_comp (fun i => f i (a i) x)
    have hg (x : σ → ℤ) : (∏ j, g (e j) (b (e j)) x) = ∏ i, g i (b i) x :=
      e.prod_comp (fun i => g i (b i) x)
    simpa only [hf, hg] using h

end Erdos3.NativeIntegerVectorEquivalence

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.NativeFiniteSumCoordinate
noncomputable section
namespace OAI

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

theorem exists_finite_sum_coordinate_equivalence {σ : Type*}
    [Fintype σ] [DecidableEq σ] [Nonempty σ] (n : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ} (W : NativeMultidegreeNilcharacter (fun _ : σ => 1) p)
      (i : σ), NativeIntegerVectorEquivalence (Fintype.card σ - 1) ((p + C) ^ C)
        (fun k (x : (σ ⊕ Fin (n + 1)) → ℤ) => W.eval k (finiteSumCoordinateInput i x))
        (fun a : Fin (n + 1) → Fin W.outputDim => fun x =>
          ∏ j, W.eval (a j) (finiteTermCoordinateInput i j x)) := by
  induction n with
  | zero =>
      obtain ⟨C, hC, hself⟩ := exists_integer_self_equivalence (σ := σ)
      refine ⟨C, hC, ?_⟩
      intro p W i
      have E := (hself W).linearPullbackHom (finiteTermCoordinateHom i (0 : Fin 1))
      apply E.of_coordinate_maps _ _ id (fun a => a 0) _ _ E.left_dimension _ le_rfl
      · intro k x
        rw [finiteSumCoordinateInput_one]
        rfl
      · intro a x
        rw [Fin.prod_univ_one]
        rfl
      · simpa only [Fintype.card_fun, Fintype.card_fin, Nat.zero_add, pow_one] using E.right_dimension
  | succ n ih =>
      obtain ⟨A, _, hprevious⟩ := ih
      obtain ⟨B, _, hadd⟩ := exists_multilinearity_equivalence (σ := σ)
      obtain ⟨D, _, hself⟩ := exists_integer_self_equivalence (σ := σ)
      obtain ⟨F, _, htensor⟩ := NativeIntegerVectorEquivalence.exists_tensor_budget
      obtain ⟨G, _, htrans⟩ := NativeIntegerVectorEquivalence.exists_trans_budget
      let X : Polynomial ℕ := Polynomial.X
      let R := (X + Polynomial.C A) ^ A + (X + Polynomial.C B) ^ B +
        (X + Polynomial.C D) ^ D
      let Q := (R + (R + Polynomial.C F) ^ F + Polynomial.C G) ^ G
      obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
        (Q + Polynomial.C (n + 2) * X + X)
      refine ⟨C, hC, ?_⟩
      intro p W i
      have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
      let r := (p + A) ^ A + (p + B) ^ B + (p + D) ^ D
      let t := (r + F) ^ F
      let q := (r + t + G) ^ G
      have hA : 0 ≤ (p + A) ^ A := by positivity
      have hB : 0 ≤ (p + B) ^ B := by positivity
      have hD : 0 ≤ (p + D) ^ D := by positivity
      have hr : 0 ≤ r := by dsimp [r]; linarith
      have ht : 0 ≤ t := by dsimp [t]; positivity
      have hq : 0 ≤ q := by dsimp [q]; positivity
      have hAr : (p + A) ^ A ≤ r := by dsimp [r]; linarith
      have hBr : (p + B) ^ B ≤ r := by dsimp [r]; linarith
      have hDr : (p + D) ^ D ≤ r := by dsimp [r]; linarith
      have hsum : q + (n + 2 : ℕ) * p + p ≤ (p + C) ^ C := by
        simpa [X, R, Q, r, t, q, Polynomial.eval₂_pow] using hbudget p hp
      have hnp : 0 ≤ (n + 2 : ℕ) * p := mul_nonneg (Nat.cast_nonneg _) hp
      have hqC : q ≤ (p + C) ^ C := by linarith
      have hpC : p ≤ (p + C) ^ C := by linarith
      have hnC : (n + 2 : ℕ) * p ≤ (p + C) ^ C := by linarith
      let tailMap : (σ ⊕ Fin (n + 1)) → (((σ ⊕ Fin (n + 2)) → ℤ) →+ ℤ) := fun j =>
        match j with
        | Sum.inl j =>
          { toFun := fun x => x (Sum.inl j)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        | Sum.inr a =>
          { toFun := fun x => x (Sum.inr a.succ)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
      let addMap : Option σ → (((σ ⊕ Fin (n + 2)) → ℤ) →+ ℤ) := fun j =>
        match j with
        | none =>
          { toFun := fun x => ∑ a : Fin (n + 1), x (Sum.inr a.succ)
            map_zero' := by simp
            map_add' := fun x y => by
              simp only [Pi.add_apply, Finset.sum_add_distrib] }
        | some j => finiteTermCoordinateHom i 0 j
      have hleft (x : (σ ⊕ Fin (n + 2)) → ℤ) :
          coordinateAdditionInputs i (fun j => addMap j x) 0 = finiteSumCoordinateInput i x := by
        rw [coordinateAdditionInputs_sum]
        change Function.update (finiteTermCoordinateInput i 0 x) i
          (finiteTermCoordinateInput i 0 x i + ∑ a : Fin (n + 1), x (Sum.inr a.succ)) = _
        simp only [finiteTermCoordinateInput, finiteSumCoordinateInput,
          Function.update_self, Function.update_idem]
        congr 1
        exact (Fin.sum_univ_succ (fun a : Fin (n + 2) => x (Sum.inr a))).symm
      have hfirst (x : (σ ⊕ Fin (n + 2)) → ℤ) :
          coordinateAdditionInputs i (fun j => addMap j x) 1 = finiteTermCoordinateInput i 0 x := rfl
      have htail (x : (σ ⊕ Fin (n + 2)) → ℤ) :
          coordinateAdditionInputs i (fun j => addMap j x) 2 =
            finiteSumCoordinateInput i (fun j => tailMap j x) := by
        rw [coordinateAdditionInputs_right]
        change Function.update (finiteTermCoordinateInput i 0 x) i
          (∑ a : Fin (n + 1), x (Sum.inr a.succ)) = _
        simp only [finiteTermCoordinateInput, finiteSumCoordinateInput, Function.update_idem]
        rfl
      have E₀ : NativeIntegerVectorEquivalence (Fintype.card σ - 1) r
          (fun k x => W.eval k (finiteSumCoordinateInput i x))
          (fun a : Fin W.outputDim × Fin W.outputDim => fun x =>
            W.eval a.1 (finiteTermCoordinateInput i 0 x) *
              W.eval a.2 (finiteSumCoordinateInput i (fun j => tailMap j x))) := by
        have E := ((hadd W i).linearPullbackHom addMap).mono hBr
        simpa only [coordinateSumVector, coordinateTensorVector, hleft, hfirst, htail] using E
      have Efirst := ((hself W).linearPullbackHom
        (finiteTermCoordinateHom i (0 : Fin (n + 2)))).mono hDr
      have Etail := ((hprevious W i).linearPullbackHom tailMap).mono hAr
      have E₂ := htensor hr Efirst Etail
      have hunit (x : (σ ⊕ Fin (n + 2)) → ℤ) :
          ∑ a : Fin W.outputDim × Fin W.outputDim,
            ‖W.eval a.1 (finiteTermCoordinateInput i 0 x) *
              W.eval a.2 (finiteSumCoordinateInput i (fun j => tailMap j x))‖ ^ 2 = 1 := by
        simp only [Fintype.sum_prod_type, norm_mul, mul_pow, ← Finset.mul_sum,
          W.unit_eval, mul_one]
      have H := htrans (add_nonneg hr ht) (E₀.mono (le_add_of_nonneg_right ht))
        (E₂.mono (le_add_of_nonneg_left hr)) hunit
      have hdim : (Fintype.card (Fin (n + 2) → Fin W.outputDim) : ℝ) ≤
          Real.exp ((p + C) ^ C) := by
        simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
        calc
          _ ≤ Real.exp p ^ (n + 2) := pow_le_pow_left₀ (Nat.cast_nonneg _) W.output_bound _
          _ = Real.exp ((n + 2 : ℕ) * p) := (Real.exp_nat_mul p (n + 2)).symm
          _ ≤ _ := Real.exp_le_exp.mpr hnC
      apply H.of_coordinate_maps _ _ id (fun a => (a 0, fun j => a j.succ))
        (fun _ _ => rfl) _ _ hdim hqC
      · intro a x
        rw [Fin.prod_univ_succ]
        rfl
      · simpa only [Fintype.card_fin] using W.output_bound.trans (Real.exp_le_exp.mpr hpC)

end Erdos3.NativeMultidegreeNilcharacter

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.NativeTernaryCoordinate
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

def BinaryTensorIndex (I : Type*) : ℕ → Type _
  | 0 => I
  | n + 1 => BinaryTensorIndex I n × BinaryTensorIndex I n

instance BinaryTensorIndex.fintype (I : Type*) [Fintype I] (n : ℕ) : Fintype (BinaryTensorIndex I n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype I)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype (BinaryTensorIndex I n × BinaryTensorIndex I n))

variable {σ I : Type*} [DecidableEq σ]

def coordinateTranslatedInput (l : List σ) (x : Option σ → ℤ) (i : σ) : ℤ :=
  x (some i) + if i ∈ l then x none else 0

def coordinateTranslationHom (l : List σ) (j : Option σ) : ((Option σ → ℤ) →+ ℤ) where
  toFun x := match j with
    | none => x none
    | some i => coordinateTranslatedInput l x i
  map_zero' := by cases j <;> simp [coordinateTranslatedInput]
  map_add' x y := by
    cases j with
    | none => rfl
    | some i =>
      simp only [coordinateTranslatedInput, Pi.add_apply]
      split_ifs <;> ring

def coordinateReplaceIndex (i : σ) (j : Option σ) : Option σ :=
  if j = some i then none else j

def coordinateReplaceInput (i : σ) (x : Option σ → ℤ) : Option σ → ℤ :=
  fun j => x (coordinateReplaceIndex i j)

theorem coordinateTranslation_sum (l : List σ) (i : σ) (hi : i ∉ l) (x : Option σ → ℤ) :
    coordinateAdditionInputs i (fun j => coordinateTranslationHom l j x) 0 =
      coordinateTranslatedInput (i :: l) x := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [coordinateAdditionInputs, coordinateTranslationHom, coordinateTranslatedInput, hi]
  · simp [coordinateAdditionInputs, coordinateTranslationHom, coordinateTranslatedInput, hj]

theorem coordinateTranslation_left (l : List σ) (i : σ) (x : Option σ → ℤ) :
    coordinateAdditionInputs i (fun j => coordinateTranslationHom l j x) 1 =
      coordinateTranslatedInput l x := rfl

theorem coordinateTranslation_right (l : List σ) (i : σ) (hi : i ∉ l) (x : Option σ → ℤ) :
    coordinateAdditionInputs i (fun j => coordinateTranslationHom l j x) 2 =
      coordinateTranslatedInput l (coordinateReplaceInput i x) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [coordinateAdditionInputs, coordinateTranslationHom, coordinateTranslatedInput,
      coordinateReplaceInput, coordinateReplaceIndex, hi]
  · simp [coordinateAdditionInputs, coordinateTranslationHom, coordinateTranslatedInput,
      coordinateReplaceInput, coordinateReplaceIndex, hj]

noncomputable def coordinateTranslationExpansion (f : I → (σ → ℤ) → ℂ) :
    (l : List σ) → BinaryTensorIndex I l.length → (Option σ → ℤ) → ℂ
  | [], a, x => f a (fun j => x (some j))
  | i :: l, a, x => coordinateTranslationExpansion f l a.1 x *
      coordinateTranslationExpansion f l a.2 (coordinateReplaceInput i x)

theorem coordinateTranslationExpansion_unit [Fintype I] (f : I → (σ → ℤ) → ℂ)
    (hunit : ∀ x, ∑ i, ‖f i x‖ ^ 2 = 1) (l : List σ) (x : Option σ → ℤ) :
    ∑ a : BinaryTensorIndex I l.length, ‖coordinateTranslationExpansion f l a x‖ ^ 2 = 1 := by
  induction l generalizing x with
  | nil => exact hunit _
  | cons i l ih =>
    change (∑ a : BinaryTensorIndex I l.length × BinaryTensorIndex I l.length,
      ‖coordinateTranslationExpansion f l a.1 x *
        coordinateTranslationExpansion f l a.2 (coordinateReplaceInput i x)‖ ^ 2) = 1
    simp only [Fintype.sum_prod_type, norm_mul, mul_pow, ← Finset.mul_sum, ih, mul_one]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def TernaryTensorIndex (I : Type*) : ℕ → Type _
  | 0 => I
  | n + 1 => TernaryTensorIndex I n × (TernaryTensorIndex I n × TernaryTensorIndex I n)

instance TernaryTensorIndex.fintype (I : Type*) [Fintype I] (n : ℕ) : Fintype (TernaryTensorIndex I n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype I)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype (TernaryTensorIndex I n ×
      (TernaryTensorIndex I n × TernaryTensorIndex I n)))

variable {σ I : Type*} [DecidableEq σ]

def ternaryCoordinateInput (l : List σ) (x : (Fin 3 × σ) → ℤ) (j : σ) : ℤ :=
  if j ∈ l then ∑ a : Fin 3, x (a, j) else x (0, j)

def ternaryCoordinateHom (l : List σ) (j : σ) : (((Fin 3 × σ) → ℤ) →+ ℤ) where
  toFun x := ternaryCoordinateInput l x j
  map_zero' := by simp [ternaryCoordinateInput]
  map_add' x y := by
    simp only [ternaryCoordinateInput, Pi.add_apply, Finset.sum_add_distrib]
    split_ifs <;> rfl

def ternaryReplaceIndex (i : σ) (a : Fin 3) (j : Fin 3 × σ) : Fin 3 × σ :=
  if j = (0, i) then (a, i) else j

def ternaryReplaceInput (i : σ) (a : Fin 3) (x : (Fin 3 × σ) → ℤ) : (Fin 3 × σ) → ℤ :=
  fun j => x (ternaryReplaceIndex i a j)

theorem ternaryCoordinateInput_replace (l : List σ) (i : σ) (hi : i ∉ l)
    (a : Fin 3) (x : (Fin 3 × σ) → ℤ) :
    ternaryCoordinateInput l (ternaryReplaceInput i a x) =
      Function.update (ternaryCoordinateInput l x) i (x (a, i)) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [ternaryCoordinateInput, ternaryReplaceInput, ternaryReplaceIndex, hi]
  · simp [ternaryCoordinateInput, ternaryReplaceInput, ternaryReplaceIndex, hj]

theorem ternaryCoordinateInput_cons (l : List σ) (i : σ)
    (x : (Fin 3 × σ) → ℤ) :
    ternaryCoordinateInput (i :: l) x = Function.update (ternaryCoordinateInput l x) i
      (x (0, i) + (x (1, i) + x (2, i))) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [ternaryCoordinateInput, Fin.sum_univ_three, add_assoc]
  · simp [ternaryCoordinateInput, hj]

noncomputable def ternaryCoordinateExpansion (f : I → (σ → ℤ) → ℂ) :
    (l : List σ) → TernaryTensorIndex I l.length → (((Fin 3 × σ) → ℤ) → ℂ)
  | [], a, x => f a (fun j => x (0, j))
  | i :: l, a, x => ternaryCoordinateExpansion f l a.1 x *
    (ternaryCoordinateExpansion f l a.2.1 (ternaryReplaceInput i 1 x) *
      ternaryCoordinateExpansion f l a.2.2 (ternaryReplaceInput i 2 x))

theorem ternaryCoordinateExpansion_unit [Fintype I] (f : I → (σ → ℤ) → ℂ)
    (hf : ∀ x, ∑ a, ‖f a x‖ ^ 2 = 1) (l : List σ) (x : (Fin 3 × σ) → ℤ) :
    ∑ a : TernaryTensorIndex I l.length, ‖ternaryCoordinateExpansion f l a x‖ ^ 2 = 1 := by
  induction l generalizing x with
  | nil => exact hf _
  | cons i l ih =>
    change (∑ a : TernaryTensorIndex I l.length ×
      (TernaryTensorIndex I l.length × TernaryTensorIndex I l.length),
      ‖ternaryCoordinateExpansion f l a.1 x *
        (ternaryCoordinateExpansion f l a.2.1 (ternaryReplaceInput i 1 x) *
          ternaryCoordinateExpansion f l a.2.2 (ternaryReplaceInput i 2 x))‖ ^ 2) = 1
    simp only [Fintype.sum_prod_type, norm_mul, mul_pow, ← Finset.mul_sum, ih, mul_one]

end Erdos3

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

theorem exists_coordinate_translation_equivalence {σ : Type*} [Fintype σ] [DecidableEq σ] :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ} (W : NativeMultidegreeNilcharacter (fun _ : σ => 1) p)
      (l : List σ) (i : σ), i ∉ l →
      NativeIntegerVectorEquivalence (Fintype.card σ - 1) ((p + C) ^ C)
        (fun k x => W.eval k (coordinateTranslatedInput (i :: l) x))
        (fun k : Fin W.outputDim × Fin W.outputDim => fun x =>
          W.eval k.1 (coordinateTranslatedInput l x) *
            W.eval k.2 (coordinateTranslatedInput l (coordinateReplaceInput i x))) := by
  obtain ⟨C, hC, hadd⟩ := exists_multilinearity_equivalence (σ := σ)
  refine ⟨C, hC, ?_⟩
  intro p W l i hi
  have E := (hadd W i).linearPullbackHom (coordinateTranslationHom l)
  simpa only [coordinateSumVector, coordinateTensorVector,
    coordinateTranslation_sum l i hi, coordinateTranslation_left,
    coordinateTranslation_right l i hi] using E

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

theorem exists_ternary_coordinate_equivalence {σ : Type*}
    [Fintype σ] [DecidableEq σ] [Nonempty σ] :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ} (W : NativeMultidegreeNilcharacter (fun _ : σ => 1) p)
      (l : List σ) (i : σ), i ∉ l →
      NativeIntegerVectorEquivalence (Fintype.card σ - 1) ((p + C) ^ C)
        (fun j x => W.eval j (ternaryCoordinateInput (i :: l) x))
        (fun a : Fin W.outputDim × (Fin W.outputDim × Fin W.outputDim) => fun x =>
          W.eval a.1 (ternaryCoordinateInput l x) *
            (W.eval a.2.1 (ternaryCoordinateInput l (ternaryReplaceInput i 1 x)) *
              W.eval a.2.2 (ternaryCoordinateInput l (ternaryReplaceInput i 2 x)))) := by
  obtain ⟨A, _, hadd⟩ := exists_multilinearity_equivalence (σ := σ)
  obtain ⟨B, _, hself⟩ := exists_integer_self_equivalence (σ := σ)
  obtain ⟨D, _, htensor⟩ := NativeIntegerVectorEquivalence.exists_tensor_budget
  obtain ⟨F, _, htrans⟩ := NativeIntegerVectorEquivalence.exists_trans_budget
  let X : Polynomial ℕ := Polynomial.X
  let U := (X + Polynomial.C A) ^ A + (X + Polynomial.C B) ^ B
  let V := (U + Polynomial.C D) ^ D
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((U + V + Polynomial.C F) ^ F)
  refine ⟨C, hC, ?_⟩
  intro p W l i hi
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  let u := (p + A) ^ A + (p + B) ^ B
  let v := (u + D) ^ D
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hAu : (p + A) ^ A ≤ u := le_add_of_nonneg_right (by positivity)
  have hBu : (p + B) ^ B ≤ u := le_add_of_nonneg_left (by positivity)
  let leftMap : Option σ → (((Fin 3 × σ) → ℤ) →+ ℤ) := fun j => match j with
    | none => { toFun := fun x => x (1, i) + x (2, i)
                map_zero' := by simp
                map_add' := fun x y => by simp only [Pi.add_apply]; ring }
    | some j => ternaryCoordinateHom l j
  let rightMap : Option σ → (((Fin 3 × σ) → ℤ) →+ ℤ) := fun j => match j with
    | none => { toFun := fun x => x (2, i), map_zero' := rfl, map_add' := fun _ _ => rfl }
    | some j => if j = i then
        { toFun := fun x => x (1, i), map_zero' := rfl, map_add' := fun _ _ => rfl }
      else ternaryCoordinateHom l j
  let middle (x : (Fin 3 × σ) → ℤ) :=
    Function.update (ternaryCoordinateInput l x) i (x (1, i) + x (2, i))
  have hleft0 (x : (Fin 3 × σ) → ℤ) :
      coordinateAdditionInputs i (fun j => leftMap j x) 0 = ternaryCoordinateInput (i :: l) x := by
    rw [ternaryCoordinateInput_cons l i]
    change Function.update (ternaryCoordinateInput l x) i
      (ternaryCoordinateInput l x i + (x (1, i) + x (2, i))) = _
    simp only [ternaryCoordinateInput, ite_eq_right hi]
  have hleft1 (x : (Fin 3 × σ) → ℤ) :
      coordinateAdditionInputs i (fun j => leftMap j x) 1 = ternaryCoordinateInput l x := rfl
  have hleft2 (x : (Fin 3 × σ) → ℤ) :
      coordinateAdditionInputs i (fun j => leftMap j x) 2 = middle x := rfl
  have hrightBase (x : (Fin 3 × σ) → ℤ) :
      (fun j => rightMap (some j) x) = Function.update (ternaryCoordinateInput l x) i (x (1, i)) := by
    funext j
    by_cases hj : j = i <;> simp [rightMap, hj, ternaryCoordinateHom]
  have hright0 (x : (Fin 3 × σ) → ℤ) :
      coordinateAdditionInputs i (fun j => rightMap j x) 0 = middle x := by
    rw [coordinateAdditionInputs_sum, hrightBase]
    simp [rightMap, middle]
  have hright1 (x : (Fin 3 × σ) → ℤ) :
      coordinateAdditionInputs i (fun j => rightMap j x) 1 =
        ternaryCoordinateInput l (ternaryReplaceInput i 1 x) := by
    rw [coordinateAdditionInputs_left, hrightBase, ternaryCoordinateInput_replace l i hi]
  have hright2 (x : (Fin 3 × σ) → ℤ) :
      coordinateAdditionInputs i (fun j => rightMap j x) 2 =
        ternaryCoordinateInput l (ternaryReplaceInput i 2 x) := by
    rw [coordinateAdditionInputs_right, hrightBase, ternaryCoordinateInput_replace l i hi]
    simp [rightMap]
  have E₀ : NativeIntegerVectorEquivalence (Fintype.card σ - 1) u
      (fun j x => W.eval j (ternaryCoordinateInput (i :: l) x))
      (fun a : Fin W.outputDim × Fin W.outputDim => fun x =>
        W.eval a.1 (ternaryCoordinateInput l x) * W.eval a.2 (middle x)) := by
    have E := ((hadd W i).linearPullbackHom leftMap).mono hAu
    simpa only [coordinateSumVector, coordinateTensorVector, hleft0, hleft1, hleft2] using E
  have E₁ : NativeIntegerVectorEquivalence (Fintype.card σ - 1) u
      (fun j x => W.eval j (middle x))
      (fun a : Fin W.outputDim × Fin W.outputDim => fun x =>
        W.eval a.1 (ternaryCoordinateInput l (ternaryReplaceInput i 1 x)) *
          W.eval a.2 (ternaryCoordinateInput l (ternaryReplaceInput i 2 x))) := by
    have E := ((hadd W i).linearPullbackHom rightMap).mono hAu
    simpa only [coordinateSumVector, coordinateTensorVector, hright0, hright1, hright2] using E
  have Eself := ((hself W).linearPullbackHom (ternaryCoordinateHom l)).mono hBu
  have E₂ := htensor hu Eself E₁
  have Emid (x : (Fin 3 × σ) → ℤ) :
      ∑ a : Fin W.outputDim × Fin W.outputDim,
        ‖W.eval a.1 (ternaryCoordinateInput l x) * W.eval a.2 (middle x)‖ ^ 2 = 1 := by
    simp only [Fintype.sum_prod_type, norm_mul, mul_pow, ← Finset.mul_sum, W.unit_eval, mul_one]
  have E := htrans (add_nonneg hu hv) (E₀.mono (le_add_of_nonneg_right hv))
    (E₂.mono (le_add_of_nonneg_left hu)) Emid
  have hcost : (u + v + F) ^ F ≤ (p + C) ^ C := by
    simpa [X, U, V, u, v, Polynomial.eval₂_pow] using hbudget p hp
  exact E.mono hcost

end Erdos3.NativeMultidegreeNilcharacter

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.ComparisonProductMetric
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open scoped TensorProduct NNReal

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
  [TopologicalSpace (ℝ ⊗[ℚ] M.filtration.comparisonSubalgebra (fun j : ReplicatedIndex bound => j.1))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] M.filtration.comparisonSubalgebra (fun j : ReplicatedIndex bound => j.1))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] M.filtration.comparisonSubalgebra (fun j : ReplicatedIndex bound => j.1))]
  [T2Space (ℝ ⊗[ℚ] M.filtration.comparisonSubalgebra (fun j : ReplicatedIndex bound => j.1))]

theorem comparisonVerticalProduct_lipschitz {R : ℝ} (hR : 0 ≤ R)
    (hD : D.GeometryComplexityLE R)
    (hQ : (M.squarefreeModel p U.grid U.grid_pos U.stable).GeometryComplexityLE R)
    (hE : E.GeometryComplexityLE R)
    (hfirst : ∀ j k, rationalLogHeight (D.basis.repr (E.basis j).val.1 k) ≤ R)
    (hsecond : ∀ j k, rationalLogHeight ((M.squarefreeFinBasis p).repr (E.basis j).val.2 k) ≤ R)
    (ε : D.RealGroup) (A : ℝ≥0)
    (hε : letI := D.metricSpace; LipschitzWith A (fun x : D.Space => ε • x))
    (a : Fin (multidegreeFactorial bound) → I)
    (k : SymmetricEvaluationIndex (Fintype.card (ReplicatedPermutation bound)) (Fin U.coordinateCount)) :
    letI := E.metricSpace
    let P : ℝ≥0 := ⟨Real.exp ((R + 3) ^ 2), (Real.exp_pos _).le⟩
    LipschitzWith ((V.tensorPower (multidegreeFactorial bound)).lipBound * (A * P) +
      U.observable.lipBound * P) (M.comparisonVerticalProduct V U E hEL ε a k) := by
  let := D.metricSpace
  let := (M.squarefreeModel p U.grid U.grid_pos U.stable).metricSpace
  let := E.metricSpace
  have h₁ := ((V.tensorPower (multidegreeFactorial bound)).lipschitz a).comp
    (hε.comp (M.comparisonFirstSpace_lipschitz p U.grid U.grid_pos U.stable E hEL hR hD hE hfirst))
  have h₂ := (U.observable.lipschitz k).comp
    (M.comparisonSecondSpace_lipschitz p U.grid U.grid_pos U.stable E hEL hR hQ hE hsecond)
  have h := lipschitz_mul_star_of_bounds
      (fun x => (V.tensorPower (multidegreeFactorial bound)).observable a
        (ε • M.comparisonFirstSpace p U.grid U.grid_pos U.stable E hEL x))
      (fun x => U.observable.observable k (M.comparisonSecondSpace p U.grid U.grid_pos U.stable E hEL x))
      (Bf := 1) (Bg := 1) h₁ h₂
      (fun x => (V.tensorPower (multidegreeFactorial bound)).norm a _) (fun x => U.observable.norm k _)
  simp only [one_mul] at h
  rw [add_comm] at h
  convert h using 1
  rfl

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

end OAI
end

