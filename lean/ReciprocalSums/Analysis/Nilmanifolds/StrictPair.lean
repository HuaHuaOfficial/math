import ReciprocalSums.Analysis.TorusEstimates.Boundary
import ReciprocalSums.Analysis.TorusEstimates.Scale

/-!
# Tightened PairFactors (`StrictPairFactors`) & Hyperbola Strip Cutoff


## Why `StrictPairFactors` Is Needed
In `ReciprocalSums.Analysis.ShortIntervals.PairFactors`, the product niltest `U : Test (pi ds)` is existentially quantified with
only `∀ x, U.eval x = ∏ i, (pairTest T a b i).eval x`, omitting both:
  (a) `U.orbit = NilpotentLieFiltration.piRealOrbit (fun _ => D.filtration) (fun i => (pairTest T a b i).orbit)`,
  (b) `Vert U (piFrequency ![η, -η])`.
Without (a), even for a badly approximable 1D torus niltest `T(n) = e(α n^r)`, one can choose
a diagonal orbit `g_U(n) = (α(a^r - b^r)n^r, α(a^r - b^r)n^r)` with observable `Ψ_U(x₁, x₂) = e(x₁)`,
making `ReciprocalSums.Analysis.ShortIntervals.PairFactors` hold for 100% of pairs `(a, b)`.

Yet `ReciprocalSums.Analysis.ShortIntervals.large_pair` already produces `U = piNiltest ds (pairTest T a b) h0 h2 hq`, for which
(a) holds by `rfl` and (b) holds by `piNiltest_vertical` (`G0050.lean`).

## Main Results
1. `StrictPairFactors`: tightens `ReciprocalSums.Analysis.ShortIntervals.PairFactors` with both (a) and (b), preserving the full
   product model existence condition.
2. `strict_large_pair` & `strict_long_only`: zero-cost upgrade of `ReciprocalSums.Analysis.ShortIntervals.large_pair` and
   `ReciprocalSums.Analysis.TorusEstimates.long_only` to `StrictPairFactors`, retaining per-pair length `len H U j z.1 z.2` on
   the exceptional sum.
3. `strip_pairs_card_le`: unconditional hyperbola-boundary strip cardinality bound valid on
   **every** shell (including the first active shell `2^j ≤ U < 2^(j+1)`):
   for `2^(j+1) ≤ H` and `D < 2^(j+1) - 1 - left U j`,
   `#{(a, b) ∈ I × I : 0 < len H U j a b ≤ D} ≤ 2 * (H / 2^j) * (H * D / (2^j)^2 + 1)`.
-/

open Finset Filter ReciprocalSums.FourierEstimates ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer ReciprocalSums.Analysis.BilinearSums ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.Analysis.TorusEstimates ReciprocalSums.CramerModel ReciprocalSums.MeanValues.Lattice Module
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold OAI.Erdos3.CircleFourier
open scoped Classical TensorProduct NNReal BigOperators

noncomputable section
namespace ReciprocalSums.Analysis.Nilmanifolds
set_option autoImplicit false
set_option maxHeartbeats 2600000

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d}

/-- Tightened pair factorization predicate: locks `U.orbit` to the genuine product orbit
`piRealOrbit` of `pairTest T a b` and preserves `Vert U (piFrequency ![η, -η])`, while
retaining the full product model existence condition of `ReciprocalSums.Analysis.ShortIntervals.PairFactors`. -/
def StrictPairFactors (T : Test D) (η : L →ₗ[ℚ] ℚ) (a b h : ℕ) (p B : ℝ) : Prop :=
  let ds := fun _ : Fin 2 => D
  letI : FiniteDimensional ℚ (Fin 2 → L) := (productFinBasis ds).finiteDimensional_of_finite
  letI := moduleTopology ℝ (ℝ ⊗[ℚ] (Fin 2 → L))
  letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] (Fin 2 → L)) := IsModuleTopology.isTopologicalAddGroup ℝ _
  letI : T2Space (ℝ ⊗[ℚ] (Fin 2 → L)) := realification_moduleTopology_t2 (productFinBasis ds)
  ∃ (e : Basis (Fin (finrank ℚ (Fin 2 → L))) ℚ (Fin 2 → L))
    (ω : Fin (finrank ℚ (Fin 2 → L)) → ℕ)
    (hf : ∀ j, (pi ds).filtration.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i})),
    (∀ i j, rationalLogHeight ((pi ds).basis.repr (e i) j) ≤ B) ∧
    ∃ U : Test (pi ds), U.ComplexityLE (productNiltestBudget p) ∧
    (∀ x, U.eval x = ∏ i, (pairTest T a b i).eval x) ∧
    U.orbit = NilpotentLieFiltration.piRealOrbit (fun i => (ds i).filtration)
      (fun i => (pairTest T a b i).orbit) ∧
    Vert U (piFrequency (L := fun _ : Fin 2 => L) ![η, -η]) ∧
    (pi ds).filtration.ControlledSymbolFactorization e ω hf
      (piFrequency (L := fun _ : Fin 2 => L) ![η, -η]) (fun _ : Unit => (h : ℝ))
      (U.symbol e ω hf) B

/-- `StrictPairFactors` directly implies `ReciprocalSums.Analysis.ShortIntervals.PairFactors`. -/
theorem strictPairFactors_to_pairFactors {T : Test D} {η : L →ₗ[ℚ] ℚ} {a b h : ℕ} {p B : ℝ}
    (hs : StrictPairFactors T η a b h p B) : PairFactors T η a b h p B := by
  rcases hs with ⟨e, ω, hf, he, U, hUcomp, hUeval, _, _, hfac⟩
  exact ⟨e, ω, hf, he, U, hUcomp, hUeval, hfac⟩

/-- Zero-cost upgrade of `ReciprocalSums.Analysis.ShortIntervals.large_pair` to `StrictPairFactors`:
`piNiltest` satisfies the orbit lock by `rfl` and verticality by `piNiltest_vertical`. -/
theorem strict_large_pair (r : ℕ) (hs : 2 ≤ r) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L r d} (T : Test D) (η : L →ₗ[ℚ] ℚ)
    {p : ℝ}, 2 ≤ p → T.ComplexityLE p → Vert T η →
    ∀ a b l h : ℕ, Real.exp ((p + C) ^ C) ≤ (h : ℝ) →
    (h : ℝ) * Real.exp (-p) ≤ ‖cross T a b l h‖ →
    StrictPairFactors T η a b h p ((p + C) ^ C) := by
  obtain ⟨C, hC, drop⟩ := exists_finite_product_vertical_step_drop.{0, 0, 0} r hs
  refine ⟨C, hC, ?_⟩
  intro L _ _ d _ _ _ _ D T η p hp hT hv a b l h hl hm
  let ds := fun _ : Fin 2 => D
  letI : FiniteDimensional ℚ (Fin 2 → L) := (productFinBasis ds).finiteDimensional_of_finite
  letI := moduleTopology ℝ (ℝ ⊗[ℚ] (Fin 2 → L))
  letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] (Fin 2 → L)) := IsModuleTopology.isTopologicalAddGroup ℝ _
  letI : T2Space (ℝ ⊗[ℚ] (Fin 2 → L)) := realification_moduleTopology_t2 (productFinBasis ds)
  have h0 : 0 ≤ p := by linarith
  have h2 : (Fintype.card (Fin 2) : ℝ) ≤ p := by simpa using hp
  have hq : ∀ i, (pairTest T a b i).ComplexityLE p := by
    intro i
    fin_cases i <;> exact hT
  have hw : ∀ i, Vert (pairTest T a b i) (![η, -η] i) := by
    intro i
    fin_cases i
    · exact hv
    · exact (dil T b).conjugate_vertical η hv
  obtain ⟨e, ω, hf, he, goal⟩ := drop (L := fun _ : Fin 2 => L) ds (pairTest T a b) h0 h2 hq
  refine ⟨e, ω, hf, he, piNiltest ds (pairTest T a b) h0 h2 hq,
    piNiltest_complexity ds (pairTest T a b) h0 h2 hq,
    piNiltest_eval ds (pairTest T a b) h0 h2 hq, rfl, ?_, ?_⟩
  · intro z hz x
    exact piNiltest_vertical ds (pairTest T a b) ![η, -η] h0 h2 hq
      (fun i z' hz' x' => hw i z' hz' x') z hz x
  · have hh := (Real.exp_pos _).trans_le hl
    apply goal ![η, -η] hw (fun _ : Unit => (l : ℤ) + 1) (fun _ => h)
      (fun _ => by exact_mod_cast hh) (by simp; linarith) (fun _ => hl)
    rw [cross_mean, norm_div, Complex.norm_natCast, le_div_iff₀ hh, mul_comm]
    exact hm

/-- Upgrade of `ReciprocalSums.Analysis.ShortIntervals.pair_save` to `StrictPairFactors`. -/
theorem strict_pair_save (r A : ℕ) (hr : Need r) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ᶠ H : ℕ in atTop,
      ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {D : RationalFilteredNilmanifold L r d} (T : Test D) (η : L →ₗ[ℚ] ℚ),
      T.ComplexityLE (loss r A (power r) H) → Vert T η →
      ∀ a b l h : ℕ, Real.sqrt (R H) ≤ (h : ℝ) →
      ¬ StrictPairFactors T η a b h (testScale r A H) ((testScale r A H + C) ^ C) →
      ‖cross T a b l h‖ < (h : ℝ) * Real.exp (-(testScale r A H)) := by
  obtain ⟨C, hC, step⟩ := strict_large_pair r (order_ge hr)
  refine ⟨C, hC, ?_⟩
  filter_upwards [scale_bounds r A C] with H hx
  intro L _ _ d _ _ _ _ D T η ht hv a b l h hl hno
  exact lt_of_not_ge fun hhi => hno (step T η hx.1 (ht.mono hx.2.1) hv a b l h
    (hx.2.2.trans hl) hhi)

/-- Upgrade of `ReciprocalSums.Analysis.TorusEstimates.long_only` to `StrictPairFactors`, retaining the exact per-pair length
`len H U j z.1 z.2` on the exceptional set `E`. -/
theorem strict_long_only (r A : ℕ) (hr : Need r) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ᶠ H : ℕ in atTop,
      ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {D : RationalFilteredNilmanifold L r d} (T : Test D) (η : L →ₗ[ℚ] ℚ),
      T.ComplexityLE (loss r A (power r) H) → T.normBound ≤ 1 → Vert T η →
      ∀ U V j K : ℕ, Real.sqrt (R H) ≤ (K : ℝ) →
      let S := longOffDiagPairs H U V j K
      let p := testScale r A H
      let E := S.filter (fun z =>
        StrictPairFactors T η z.1 z.2 (len H U j z.1 z.2) p ((p + C) ^ C))
      correlations H U V j (seq T) ≤
        H + (K : ℝ) * (shortPairs H U V j K).card +
          ((S.card : ℝ) * ((2 : ℝ) ^ j * Real.exp (-p)) +
            ∑ z ∈ E, (len H U j z.1 z.2 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := strict_pair_save r A hr
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with H hx
  intro L _ _ d _ _ _ _ D T η ht hn hv U V j K hk S p E
  let P := fun z : ℕ × ℕ => StrictPairFactors T η z.1 z.2 (len H U j z.1 z.2) p ((p + C) ^ C)
  refine (correlations_split_three_ways (H := H) (U := U) (V := V) (j := j) (Lcut := K)
    (w := seq T) (fun n _ => unit_bound hn n)).trans (add_le_add le_rfl ?_)
  calc
    _ ≤ ∑ z ∈ S, ((2 : ℝ) ^ j * Real.exp (-p) + if P z then (len H U j z.1 z.2 : ℝ) else 0) := by
      refine sum_le_sum fun z hz => ?_
      have hlen : (len H U j z.1 z.2 : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast len_le_pow H U j z.1 z.2
      have hb : K < len H U j z.1 z.2 := (mem_filter.mp hz).2.2
      by_cases he : P z
      · rw [ite_eq_left he]
        exact (cross_le hn z.1 z.2 (ReciprocalSums.Analysis.ShortIntervals.left U j) _).trans
          (le_add_of_nonneg_left (by positivity))
      · rw [ite_eq_right he, add_zero]
        exact (hx T η ht hv z.1 z.2 (ReciprocalSums.Analysis.ShortIntervals.left U j) _
          (hk.trans (Nat.cast_le.mpr hb.le)) he).le.trans
          (mul_le_mul_of_nonneg_right hlen (Real.exp_pos _).le)
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]

/-- Hyperbola-boundary strip set on shell `j`: pairs with `0 < len H U j a b ≤ D`. -/
def stripPairs (H U V j D : ℕ) : Finset (ℕ × ℕ) :=
  let I := Ioc V (H / 2 ^ j)
  (I ×ˢ I).filter (fun z => 0 < len H U j z.1 z.2 ∧ len H U j z.1 z.2 ≤ D)

/-- Unconditional cardinality bound on the hyperbola-boundary strip `0 < len ≤ D`,
valid on **every** shell including the first active shell `2^j ≤ U < 2^(j+1)`,
whenever `2^(j+1) ≤ H` and `D < 2^(j+1) - 1 - left U j`. -/
theorem strip_pairs_card_le {H U V j D : ℕ}
    (hH : 2 ^ (j + 1) ≤ H) (hD : D < 2 ^ (j + 1) - 1 - ReciprocalSums.Analysis.ShortIntervals.left U j) :
    ((stripPairs H U V j D).card : ℝ) ≤
      2 * ((H : ℝ) / (2 : ℝ) ^ j) * ((H : ℝ) * (D : ℝ) / ((2 : ℝ) ^ j) ^ 2 + 1) := by
  let I := Ioc V (H / 2 ^ j)
  let L0 := ReciprocalSums.Analysis.ShortIntervals.left U j + 1
  let strip := Ioc (H / (L0 + D)) (H / L0)
  have hL0_ge : 2 ^ j ≤ L0 := by
    dsimp only [L0]
    unfold ReciprocalSums.Analysis.ShortIntervals.left
    have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
    have h2 : 2 ^ j - 1 ≤ max U (2 ^ j - 1) := le_max_right _ _
    omega
  have hL0_pos : 0 < L0 := Nat.lt_of_lt_of_le (by positivity) hL0_ge
  -- Every strip pair lies in `(strip ×ˢ I) ∪ (I ×ˢ strip)`.
  have hsub : stripPairs H U V j D ⊆ (strip ×ˢ I) ∪ (I ×ˢ strip) := by
    intro z hz
    obtain ⟨hzI, hpos, hleD⟩ := mem_filter.mp hz
    obtain ⟨haI, hbI⟩ := mem_product.mp hzI
    have ha_pos : 0 < z.1 := Nat.zero_le V |>.trans_lt (mem_Ioc.mp haI).1
    have hb_pos : 0 < z.2 := Nat.zero_le V |>.trans_lt (mem_Ioc.mp hbI).1
    have hmin_eq : min H (2 ^ (j + 1) - 1) = 2 ^ (j + 1) - 1 := min_eq_right (by omega)
    have hL0_a : L0 ≤ H / z.1 := by
      unfold len at hpos
      have h1 : min (min H (2 ^ (j + 1) - 1)) (min (H / z.1) (H / z.2)) ≤ H / z.1 :=
        (min_le_right _ _).trans (min_le_left _ _)
      dsimp only [L0]; omega
    have hL0_b : L0 ≤ H / z.2 := by
      unfold len at hpos
      have h1 : min (min H (2 ^ (j + 1) - 1)) (min (H / z.1) (H / z.2)) ≤ H / z.2 :=
        (min_le_right _ _).trans (min_le_right _ _)
      dsimp only [L0]; omega
    have ha_up : z.1 ≤ H / L0 := by
      rw [Nat.le_div_iff_mul_le hL0_pos, Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le ha_pos).mp hL0_a
    have hb_up : z.2 ≤ H / L0 := by
      rw [Nat.le_div_iff_mul_le hL0_pos, Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le hb_pos).mp hL0_b
    have hmin_le : min (H / z.1) (H / z.2) ≤ ReciprocalSums.Analysis.ShortIntervals.left U j + D := by
      unfold len at hleD
      rw [hmin_eq] at hleD
      omega
    have hor : H / z.1 ≤ ReciprocalSums.Analysis.ShortIntervals.left U j + D ∨ H / z.2 ≤ ReciprocalSums.Analysis.ShortIntervals.left U j + D :=
      min_le_iff.mp hmin_le
    rw [mem_union, mem_product, mem_product]
    rcases hor with ha_bad | hb_bad
    · left
      refine ⟨mem_Ioc.mpr ⟨?_, ha_up⟩, hbI⟩
      have hlt : H < z.1 * (L0 + D) := by
        have h1 : H / z.1 < L0 + D := by dsimp only [L0]; omega
        have h2 : H < (H / z.1 + 1) * z.1 := by
          have := Nat.div_add_mod H z.1
          have := Nat.mod_lt H ha_pos
          nlinarith
        nlinarith
      by_contra hnot
      have hle : z.1 ≤ H / (L0 + D) := Nat.le_of_not_lt hnot
      have hmul : z.1 * (L0 + D) ≤ H :=
        (Nat.mul_le_mul_right (L0 + D) hle).trans (Nat.div_mul_le_self H (L0 + D))
      omega
    · right
      refine ⟨haI, mem_Ioc.mpr ⟨?_, hb_up⟩⟩
      have hlt : H < z.2 * (L0 + D) := by
        have h1 : H / z.2 < L0 + D := by dsimp only [L0]; omega
        have h2 : H < (H / z.2 + 1) * z.2 := by
          have := Nat.div_add_mod H z.2
          have := Nat.mod_lt H hb_pos
          nlinarith
        nlinarith
      by_contra hnot
      have hle : z.2 ≤ H / (L0 + D) := Nat.le_of_not_lt hnot
      have hmul : z.2 * (L0 + D) ≤ H :=
        (Nat.mul_le_mul_right (L0 + D) hle).trans (Nat.div_mul_le_self H (L0 + D))
      omega
  -- Cardinality in `ℕ`: `stripPairs.card ≤ 2 * I.card * strip.card`.
  have hcard_nat : (stripPairs H U V j D).card ≤ 2 * I.card * strip.card := by
    calc
      (stripPairs H U V j D).card
          ≤ ((strip ×ˢ I) ∪ (I ×ˢ strip)).card := card_le_card hsub
      _ ≤ (strip ×ˢ I).card + (I ×ˢ strip).card := card_union_le _ _
      _ = strip.card * I.card + I.card * strip.card := by rw [card_product, card_product]
      _ = 2 * I.card * strip.card := by ring
  -- Bound `I.card ≤ H / 2^j` in `ℝ`.
  have hI_le : (I.card : ℝ) ≤ (H : ℝ) / (2 : ℝ) ^ j := by
    have h1 : I.card ≤ H / 2 ^ j := by rw [Nat.card_Ioc]; exact Nat.sub_le _ _
    have h2 : ((H / 2 ^ j : ℕ) : ℝ) ≤ (H : ℝ) / (2 : ℝ) ^ j := by
      refine (le_div_iff₀ (by positivity)).mpr ?_
      exact_mod_cast Nat.div_mul_le_self H (2 ^ j)
    exact (Nat.cast_le.mpr h1).trans h2
  -- Bound `strip.card ≤ H * D / (2^j)^2 + 1` in `ℝ`.
  have hstrip_le : (strip.card : ℝ) ≤ (H : ℝ) * (D : ℝ) / ((2 : ℝ) ^ j) ^ 2 + 1 := by
    have hL0_real : (0 : ℝ) < L0 := by exact_mod_cast hL0_pos
    have hL0D_pos : 0 < L0 + D := by omega
    have hL0D_real : (0 : ℝ) < (L0 : ℝ) + (D : ℝ) := by positivity
    have h1 : ((H / L0 : ℕ) : ℝ) ≤ (H : ℝ) / (L0 : ℝ) := by
      refine (le_div_iff₀ hL0_real).mpr ?_
      exact_mod_cast Nat.div_mul_le_self H L0
    have h2 : (H : ℝ) / ((L0 : ℝ) + (D : ℝ)) - 1 ≤ ((H / (L0 + D) : ℕ) : ℝ) := by
      have hlt : H < (H / (L0 + D) + 1) * (L0 + D) := by
        have := Nat.div_add_mod H (L0 + D)
        have := Nat.mod_lt H hL0D_pos
        nlinarith
      have hlt_real : (H : ℝ) ≤ (((H / (L0 + D) : ℕ) : ℝ) + 1) * ((L0 : ℝ) + (D : ℝ)) := by
        exact_mod_cast hlt.le
      have hdiv := (div_le_iff₀ hL0D_real).mpr hlt_real
      linarith
    have hcard_eq : (strip.card : ℝ) ≤ ((H / L0 : ℕ) : ℝ) - ((H / (L0 + D) : ℕ) : ℝ) := by
      rw [Nat.card_Ioc]
      by_cases hle : H / (L0 + D) ≤ H / L0
      · rw [Nat.cast_sub hle]
      · have hzero : H / L0 - H / (L0 + D) = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_le hle)
        have hmono : H / (L0 + D) ≤ H / L0 := Nat.div_le_div_left (by omega) hL0_pos
        exact absurd hmono hle
    have hdiff : (H : ℝ) / (L0 : ℝ) - (H : ℝ) / ((L0 : ℝ) + (D : ℝ)) =
        (H : ℝ) * (D : ℝ) / ((L0 : ℝ) * ((L0 : ℝ) + (D : ℝ))) := by
      field_simp
      ring
    have hden : ((2 : ℝ) ^ j) ^ 2 ≤ (L0 : ℝ) * ((L0 : ℝ) + (D : ℝ)) := by
      have h2jL : (2 : ℝ) ^ j ≤ (L0 : ℝ) := by exact_mod_cast hL0_ge
      have h2jLD : (2 : ℝ) ^ j ≤ (L0 : ℝ) + (D : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) D]
      rw [sq]
      exact mul_le_mul h2jL h2jLD (by positivity) (by positivity)
    have hfrac : (H : ℝ) * (D : ℝ) / ((L0 : ℝ) * ((L0 : ℝ) + (D : ℝ))) ≤
        (H : ℝ) * (D : ℝ) / ((2 : ℝ) ^ j) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    linarith
  calc
    ((stripPairs H U V j D).card : ℝ) ≤ ((2 * I.card * strip.card : ℕ) : ℝ) := by
      exact_mod_cast hcard_nat
    _ = 2 * (I.card : ℝ) * (strip.card : ℝ) := by push_cast; ring
    _ ≤ 2 * ((H : ℝ) / (2 : ℝ) ^ j) * ((H : ℝ) * (D : ℝ) / ((2 : ℝ) ^ j) ^ 2 + 1) := by
      gcongr

end ReciprocalSums.Analysis.Nilmanifolds
