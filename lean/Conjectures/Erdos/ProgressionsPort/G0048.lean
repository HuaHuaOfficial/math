import Conjectures.Erdos.ProgressionsPort.G0043
import Conjectures.Erdos.ProgressionsPort.G0044

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Fourier.UniformSpectrumAbsoluteCap
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem mem_rationalGridMajorBox {J : Type*} [Fintype J] [DecidableEq J]
    {M Q H : ℕ} (hM : 0 < M) (k : J → Fin M)
    {D : ℕ} (hD : 0 < D) (hDQ : D ≤ Q) (a : J → ℤ) {E : ℝ}
    (hclose : ∀ j, |((k j).val : ℝ) / M - (a j : ℝ) / D| ≤ E)
    (hE : M * E ≤ H) : k ∈ rationalGridMajorBox J M Q H := by
  apply Fintype.mem_piFinset.mpr
  intro j
  exact mem_rationalGridMajorSet hM hD hDQ (k j) (a j)
    (scaled_grid_approximation hM (k j) (a j) (D) (hclose j) hE)

theorem grid_large_spectrum_card {J : Type*} [Fintype J] [DecidableEq J]
    {M Q H : ℕ} (hM : 0 < M) (f : (J → Fin M) → ℂ) (ζ E : ℝ)
    (hmajor : ∀ k, ζ ≤ ‖f k‖ → ∃ D : ℕ, 0 < D ∧ D ≤ Q ∧
      ∃ a : J → ℤ, ∀ j, |((k j).val : ℝ) / M - (a j : ℝ) / D| ≤ E)
    (hE : M * E ≤ H) :
    ((Finset.univ.filter (fun k => ζ ≤ ‖f k‖)).card : ℝ) ≤
      ((Q + 1 : ℝ) * (2 * Q * (H + 1) + 1) * (2 * H + 1)) ^ Fintype.card J := by
  classical
  have hsub : Finset.univ.filter (fun k => ζ ≤ ‖f k‖) ⊆ rationalGridMajorBox J M Q H := by
    intro k hk
    obtain ⟨D, hD, hDQ, a, ha⟩ := hmajor k (Finset.mem_filter.mp hk).2
    exact mem_rationalGridMajorBox hM k hD hDQ a ha hE
  have hc : ((Finset.univ.filter (fun k => ζ ≤ ‖f k‖)).card : ℝ) ≤
      (rationalGridMajorBox J M Q H).card := by exact_mod_cast Finset.card_le_card hsub
  exact hc.trans (rationalGridMajorBox_card J M Q H)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal
open CircleFourier

theorem polynomial_weightedModerateBlock_major_arc {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (c : NormalizedScalarCubeSource Empty) (s : Fin n → NormalizedScalarCubeSource I)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U ζ : ℝ}
    (hc : ScalarCubePrimitiveBudget c A U) (h : ∀ j, ScalarCubePrimitiveBudget (s j) A U)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hclen : localizedMajorArcLengthBudget n U ζ ≤ c.length)
    (hlen : ∀ j, localizedMajorArcLengthBudget n U ζ ≤ (s j).length)
    (shift : ℝ) (ξ : Finset I → ℝ) (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n)
    (hbias : ζ ≤ ‖c.source.complexMean (fun z =>
      (FiniteProbabilityWeights.pi (fun j => (s j).source)).complexMean
        (fun x => character (((shift + (z none : ℝ)) *
          booleanBlockPhase ξ (fun j i => (x j i : ℝ)) : ℝ) : CircleFourier.Circle)))‖) :
    ∃ D : ℕ, 0 < D ∧
      (D : ℝ) ≤ (localizedMajorArcBudget n U ζ * ((c.modulus none : ℝ) * U ^ n)) ^ J.card ∧
      ∃ a : J → ℤ, ∀ S : J, |ξ S - (a S : ℝ) / D| ≤
        localizedMajorArcErrorBudget n U ζ /
          (((c.modulus none : ℝ) * c.length) * ∏ j, ((s j).length : ℝ)) := by
  let d j := (s j).majorArcLocalizationData A hA (h j) hζ hζ1 (hlen j)
  let e := c.majorArcLocalizationData A hA hc hζ hζ1 hclen
  let τ : Fin (n + 2) → ℝ := fun i => localizationThreshold U ζ i.val
  have hτ (j : Fin (n + 1)) : 0 < τ j.succ := localizationThreshold_pos hc.one_le hζ _
  have he : e.error (τ 1) ≤ τ 0 := by
    simpa only [τ, Fin.val_one, Fin.val_zero] using
      c.majorArcLocalizationData_error A hA hc hζ hζ1 hclen (i := 0) (by omega)
  have hd (j : Fin n) : (d j).error (τ j.succ.succ) ≤ τ j.castSucc.succ :=
    (s j).majorArcLocalizationData_error A hA (h j) hζ hζ1 (hlen j) (by omega)
  have hR (j : Fin n) (i : Option I) : ((d j).modulus i : ℝ) ≤ U :=
    (by exact_mod_cast (s j).modulus_le i : ((s j).modulus i : ℝ) ≤ (s j).modulusBound).trans
      (h j).modulus_le
  have hN (j : Fin n) : multiaffineBiasBudget n (τ (Fin.last (n + 1))) ≤ (d j).cellLength :=
    (s j).majorArcLocalizationData_cellLength A hA (h j) hζ hζ1 (hlen j)
  have hM : multiaffineBiasBudget n (τ (Fin.last (n + 1))) ≤ e.cellLength :=
    c.majorArcLocalizationData_cellLength A hA hc hζ hζ1 hclen
  have hb : τ 0 ≤ ‖e.source.complexMean (fun z =>
      (FiniteProbabilityWeights.pi (fun j => (d j).source)).complexMean
        (fun x => character (((shift + (z none : ℝ)) *
          booleanBlockPhase ξ (fun j i => (x j i : ℝ)) : ℝ) : CircleFourier.Circle)))‖ := by
    change localizationThreshold U ζ 0 ≤ _
    rw [localizationThreshold_zero]
    exact hbias
  obtain ⟨D, hD, hDb, a, ha⟩ := weightedModerateBlock_major_arc e d τ hτ he hd shift ξ J hJ hR hN hM hb
  refine ⟨D, hD, hDb, a, fun S => (ha S).trans ?_⟩
  have hcloss := c.majorArcLocalizationData_lengthLoss A hA hc hζ hζ1 hclen
  have hsloss j := (s j).majorArcLocalizationData_lengthLoss A hA (h j) hζ hζ1 (hlen j)
  apply coefficient_inverse_product_le (fun j => ((s j).length : ℝ))
    (fun j => ((d j).cellLength : ℝ))
    (by exact_mod_cast c.length_pos) (by exact_mod_cast e.cellLength_pos)
    (by exact_mod_cast c.modulus_pos none)
    (fun j => by exact_mod_cast (s j).length_pos)
    (fun j => by exact_mod_cast (d j).cellLength_pos)
    (e.length_le_lengthLoss_mul_cellLength.trans
      (mul_le_mul_of_nonneg_right hcloss (Nat.cast_nonneg _)))
    (fun j => (d j).length_le_lengthLoss_mul_cellLength.trans
      (mul_le_mul_of_nonneg_right (hsloss j) (Nat.cast_nonneg _)))
    (localizedMajorArcBudget_pos n hc.one_le hζ).le

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical
open CircleFourier

noncomputable def gridJetFrequency {I : Type*} [DecidableEq I]
    (M : ℕ) (J : Finset (Finset I)) (k : J → Fin M) (S : Finset I) : ℝ :=
  if h : S ∈ J then ((k ⟨S, h⟩).val : ℝ) / M else 0

theorem gridJetFrequency_apply {I : Type*} [DecidableEq I]
    (M : ℕ) (J : Finset (Finset I)) (k : J → Fin M) (S : J) :
    gridJetFrequency M J k S = ((k S).val : ℝ) / M := by
  simp only [gridJetFrequency, dite_eq_left S.property]

noncomputable def weightedCubeGridCoefficient {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (s : Fin (n + 1) → NormalizedScalarCubeSource I) (M : ℕ) (J : Finset (Finset I))
    (k : J → Fin M) : ℂ :=
  (FiniteProbabilityWeights.pi (fun j => (s j).source)).complexMean
    (fun z => character ((booleanBlockPhase (gridJetFrequency M J k)
      (fun j i => (z j i : ℝ)) : ℝ) : CircleFourier.Circle))

theorem weightedCubeGridCoefficient_mem_major {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (s : Fin (n + 1) → NormalizedScalarCubeSource I)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U ζ : ℝ}
    (h : ∀ j, ScalarCubePrimitiveBudget (s j) A U) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hlen : ∀ j, localizedMajorArcLengthBudget n U ζ ≤ (s j).length)
    {M Q H : ℕ} (hM : 0 < M) (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n + 1)
    (hQ : (localizedMajorArcBudget n U ζ * U ^ (n + 1)) ^ J.card ≤ Q)
    (hH : M * (localizedMajorArcErrorBudget n U ζ / ∏ j, ((s j).length : ℝ)) ≤ H)
    (k : J → Fin M) (hk : ζ ≤ ‖weightedCubeGridCoefficient s M J k‖) :
    k ∈ rationalGridMajorBox J M Q H := by
  obtain ⟨D, hD, hDQ, a, ha⟩ := polynomial_weightedCubeBlock_major_arc s A hA h hζ hζ1 hlen
    (gridJetFrequency M J k) J hJ hk
  apply mem_rationalGridMajorBox hM k hD (by exact_mod_cast hDQ.trans hQ) a _ hH
  intro S
  simpa only [gridJetFrequency_apply] using ha S

theorem weightedCubeGridCoefficient_large_card {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (s : Fin (n + 1) → NormalizedScalarCubeSource I)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U ζ : ℝ}
    (h : ∀ j, ScalarCubePrimitiveBudget (s j) A U) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hlen : ∀ j, localizedMajorArcLengthBudget n U ζ ≤ (s j).length)
    {M Q H : ℕ} (hM : 0 < M) (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n + 1)
    (hQ : (localizedMajorArcBudget n U ζ * U ^ (n + 1)) ^ J.card ≤ Q)
    (hH : M * (localizedMajorArcErrorBudget n U ζ / ∏ j, ((s j).length : ℝ)) ≤ H) :
    ((Finset.univ.filter (fun k => ζ ≤ ‖weightedCubeGridCoefficient s M J k‖)).card : ℝ) ≤
      ((Q + 1 : ℝ) * (2 * Q * (H + 1) + 1) * (2 * H + 1)) ^ J.card := by
  have hsub : Finset.univ.filter (fun k => ζ ≤ ‖weightedCubeGridCoefficient s M J k‖) ⊆
      rationalGridMajorBox J M Q H := by
    intro k hk
    exact weightedCubeGridCoefficient_mem_major s A hA h hζ hζ1 hlen hM J hJ hQ hH k
      (Finset.mem_filter.mp hk).2
  have hc : ((Finset.univ.filter (fun k => ζ ≤ ‖weightedCubeGridCoefficient s M J k‖)).card : ℝ) ≤
      (rationalGridMajorBox J M Q H).card := by exact_mod_cast Finset.card_le_card hsub
  exact hc.trans (by
    simpa only [Fintype.card_coe] using rationalGridMajorBox_card J M Q H)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical
open CircleFourier

noncomputable def weightedAffineModerateGridCoefficient {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (c : NormalizedScalarCubeSource Empty) (s : Fin n → NormalizedScalarCubeSource I)
    (u : Fin n → Option I → ℝ) (v : Fin n → Option I → ℕ)
    (shift : ℝ) (M : ℕ) (J : Finset (Finset I)) (k : J → Fin M) : ℂ :=
  c.source.complexMean (fun z =>
    (FiniteProbabilityWeights.pi (fun j => (s j).source)).complexMean
      (fun x => character (((shift + (z none : ℝ)) * booleanBlockPhase (gridJetFrequency M J k)
        (fun j => affineCubeCoordinates (u j) (v j) (fun i => (x j i : ℝ))) : ℝ) : CircleFourier.Circle)))

theorem weightedAffineModerateGridCoefficient_mem_major {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (c : NormalizedScalarCubeSource Empty) (s : Fin n → NormalizedScalarCubeSource I)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U ζ : ℝ}
    (hc : ScalarCubePrimitiveBudget c A U) (h : ∀ j, ScalarCubePrimitiveBudget (s j) A U)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hclen : localizedMajorArcLengthBudget n U ζ ≤ c.length)
    (hlen : ∀ j, localizedMajorArcLengthBudget n U ζ ≤ (s j).length)
    (u : Fin n → Option I → ℝ) (v : Fin n → Option I → ℕ)
    (hv : ∀ j i, 0 < v j i) (hstride : ∀ j i, ((v j i * (s j).modulus i : ℕ) : ℝ) ≤ U)
    (shift : ℝ) {M Q H : ℕ} (hM : 0 < M)
    (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n)
    (hQ : (localizedMajorArcBudget n U ζ * ((c.modulus none : ℝ) * U ^ n)) ^ J.card ≤ Q)
    (hH : M * (localizedMajorArcErrorBudget n U ζ /
      (((c.modulus none : ℝ) * c.length) * ∏ j, ((s j).length : ℝ))) ≤ H)
    (k : J → Fin M) (hk : ζ ≤ ‖weightedAffineModerateGridCoefficient c s u v shift M J k‖) :
    k ∈ rationalGridMajorBox J M Q H := by
  obtain ⟨D, hD, hDQ, a, ha⟩ := polynomial_affine_weightedModerateBlock_major_arc c s A hA hc h hζ hζ1
    hclen hlen shift 1 Nat.zero_lt_one u v hv hstride (gridJetFrequency M J k) J hJ (by
      simpa only [weightedAffineModerateGridCoefficient, Nat.cast_one, one_mul] using hk)
  simp only [one_mul] at hDQ ha
  apply mem_rationalGridMajorBox hM k hD (by exact_mod_cast hDQ.trans hQ) a _ hH
  intro S
  simpa only [gridJetFrequency_apply, one_mul] using ha S

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical
open CircleFourier

theorem weightedCubeGrid_sum_coefficient {B : Type*} [Fintype B] [DecidableEq B]
    {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (s : B → Fin (n + 1) → NormalizedScalarCubeSource I)
    (M : ℕ) (J : Finset (Finset I)) (k : J → Fin M) (shift : CircleFourier.Circle) :
    (FiniteProbabilityWeights.pi (fun b =>
      FiniteProbabilityWeights.pi (fun j => (s b j).source))).complexMean
        (fun z => character (shift + ∑ b,
          ((booleanBlockPhase (gridJetFrequency M J k) (fun j i => (z b j i : ℝ)) : ℝ) :
            CircleFourier.Circle))) =
      character shift * ∏ b, weightedCubeGridCoefficient (s b) M J k :=
  independent_phase_coefficient
    (fun b => FiniteProbabilityWeights.pi (fun j => (s b j).source))
    (fun _b z => ((booleanBlockPhase (gridJetFrequency M J k) (fun j i => (z j i : ℝ)) : ℝ) :
      CircleFourier.Circle)) shift

theorem weightedCubeGridProduct_truncation_le {B : Type*} [Fintype B]
    {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (s : B → Fin (n + 1) → NormalizedScalarCubeSource I)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U : ℝ}
    (h : ∀ b j, ScalarCubePrimitiveBudget (s b j) A U)
    (ζ : ℕ → ℝ) (m : ℕ) (hζ : ∀ i ≤ m, 0 < ζ i ∧ ζ i ≤ 1)
    (hlen : ∀ i ≤ m, ∀ b j, localizedMajorArcLengthBudget n U (ζ i) ≤ (s b j).length)
    {M : ℕ} (hM : 0 < M) (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n + 1)
    (Q H : ℕ → ℕ)
    (hQ : ∀ i ≤ m, (localizedMajorArcBudget n U (ζ i) * U ^ (n + 1)) ^ J.card ≤ Q i)
    (hH : ∀ i ≤ m, ∀ b, M * (localizedMajorArcErrorBudget n U (ζ i) /
      ∏ j, ((s b j).length : ℝ)) ≤ H i)
    (ψ : (J → Fin M) → ℂ) (hψ : ∀ k, ‖ψ k‖ ≤ 1) :
    ‖(∑ k, (∏ b, weightedCubeGridCoefficient (s b) M J k) * ψ k) -
        ∑ k ∈ rationalGridMajorBox J M (Q 0) (H 0),
          (∏ b, weightedCubeGridCoefficient (s b) M J k) * ψ k‖ ≤
      (∑ i ∈ Finset.range m,
        (((Q (i + 1) + 1 : ℝ) * (2 * Q (i + 1) * (H (i + 1) + 1) + 1) *
          (2 * H (i + 1) + 1)) ^ J.card) * (ζ i) ^ Fintype.card B) +
        (M : ℝ) ^ J.card * (ζ m) ^ Fintype.card B := by
  let S i := rationalGridMajorBox J M (Q i) (H i)
  have hsmall : ∀ i ≤ m, ∀ b k, k ∉ S i →
      ‖weightedCubeGridCoefficient (s b) M J k‖ ≤ ζ i := by
    intro i hi b k hk
    by_contra hnot
    exact hk (weightedCubeGridCoefficient_mem_major (s b) A hA (h b)
      (hζ i hi).1 (hζ i hi).2 (hlen i hi b) hM J hJ (hQ i hi) (hH i hi b) k
      (le_of_lt (lt_of_not_ge hnot)))
  have ht := product_spectrum_truncation_levels
    (fun b k => weightedCubeGridCoefficient (s b) M J k) ψ hψ S ζ m
      (fun i hi => (hζ i hi).1.le) hsmall
  apply ht.trans
  apply add_le_add
  · apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_right
    · simpa only [Fintype.card_coe] using rationalGridMajorBox_card J M (Q (i + 1)) (H (i + 1))
    · exact pow_nonneg (hζ i (by have := Finset.mem_range.mp hi; omega)).1.le _
  · exact le_of_eq (by simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Nat.cast_pow])

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical
open CircleFourier

noncomputable def weightedModerateGridCoefficient {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (c : NormalizedScalarCubeSource Empty) (s : Fin n → NormalizedScalarCubeSource I)
    (shift : ℝ) (M : ℕ) (J : Finset (Finset I)) (k : J → Fin M) : ℂ :=
  c.source.complexMean (fun z =>
    (FiniteProbabilityWeights.pi (fun j => (s j).source)).complexMean
      (fun x => character (((shift + (z none : ℝ)) * booleanBlockPhase (gridJetFrequency M J k)
        (fun j i => (x j i : ℝ)) : ℝ) : CircleFourier.Circle)))

theorem weightedModerateGridCoefficient_mem_major {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (c : NormalizedScalarCubeSource Empty) (s : Fin n → NormalizedScalarCubeSource I)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U ζ : ℝ}
    (hc : ScalarCubePrimitiveBudget c A U) (h : ∀ j, ScalarCubePrimitiveBudget (s j) A U)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hclen : localizedMajorArcLengthBudget n U ζ ≤ c.length)
    (hlen : ∀ j, localizedMajorArcLengthBudget n U ζ ≤ (s j).length)
    (shift : ℝ) {M Q H : ℕ} (hM : 0 < M)
    (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n)
    (hQ : (localizedMajorArcBudget n U ζ * ((c.modulus none : ℝ) * U ^ n)) ^ J.card ≤ Q)
    (hH : M * (localizedMajorArcErrorBudget n U ζ /
      (((c.modulus none : ℝ) * c.length) * ∏ j, ((s j).length : ℝ))) ≤ H)
    (k : J → Fin M) (hk : ζ ≤ ‖weightedModerateGridCoefficient c s shift M J k‖) :
    k ∈ rationalGridMajorBox J M Q H := by
  obtain ⟨D, hD, hDQ, a, ha⟩ := polynomial_weightedModerateBlock_major_arc c s A hA hc h hζ hζ1
    hclen hlen shift (gridJetFrequency M J k) J hJ hk
  apply mem_rationalGridMajorBox hM k hD (by exact_mod_cast hDQ.trans hQ) a _ hH
  intro S
  simpa only [gridJetFrequency_apply] using ha S

theorem weightedModerateGridCoefficient_large_card {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (c : NormalizedScalarCubeSource Empty) (s : Fin n → NormalizedScalarCubeSource I)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U ζ : ℝ}
    (hc : ScalarCubePrimitiveBudget c A U) (h : ∀ j, ScalarCubePrimitiveBudget (s j) A U)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hclen : localizedMajorArcLengthBudget n U ζ ≤ c.length)
    (hlen : ∀ j, localizedMajorArcLengthBudget n U ζ ≤ (s j).length)
    (shift : ℝ) {M Q H : ℕ} (hM : 0 < M)
    (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n)
    (hQ : (localizedMajorArcBudget n U ζ * ((c.modulus none : ℝ) * U ^ n)) ^ J.card ≤ Q)
    (hH : M * (localizedMajorArcErrorBudget n U ζ /
      (((c.modulus none : ℝ) * c.length) * ∏ j, ((s j).length : ℝ))) ≤ H) :
    ((Finset.univ.filter (fun k => ζ ≤ ‖weightedModerateGridCoefficient c s shift M J k‖)).card : ℝ) ≤
      ((Q + 1 : ℝ) * (2 * Q * (H + 1) + 1) * (2 * H + 1)) ^ J.card := by
  have hsub : Finset.univ.filter (fun k => ζ ≤ ‖weightedModerateGridCoefficient c s shift M J k‖) ⊆
      rationalGridMajorBox J M Q H := by
    intro k hk
    exact weightedModerateGridCoefficient_mem_major c s A hA hc h hζ hζ1 hclen hlen shift
      hM J hJ hQ hH k (Finset.mem_filter.mp hk).2
  have hcard : ((Finset.univ.filter
      (fun k => ζ ≤ ‖weightedModerateGridCoefficient c s shift M J k‖)).card : ℝ) ≤
      (rationalGridMajorBox J M Q H).card := by exact_mod_cast Finset.card_le_card hsub
  exact hcard.trans (by simpa only [Fintype.card_coe] using rationalGridMajorBox_card J M Q H)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical

theorem weightedPositiveAffineModerateGridCoefficient_mem_polynomial {n : ℕ} {I : Type*}
    [Fintype I] [DecidableEq I] (c : NormalizedScalarCubeSource Empty)
    (s : Fin (n + 1) → NormalizedScalarCubeSource I)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U V ζ : ℝ}
    (hc : ScalarCubePrimitiveBudget c A U) (h : ∀ j, ScalarCubePrimitiveBudget (s j) A U)
    (u : Fin (n + 1) → Option I → ℝ) (v : Fin (n + 1) → Option I → ℕ)
    (hv : ∀ j i, 0 < v j i) (hstride : ∀ j i, ((v j i * (s j).modulus i : ℕ) : ℝ) ≤ U)
    (hpositive : ∀ z, c.source.weight z ≠ 0 → (c.length : ℝ) / 4 ≤ (z none : ℝ))
    (hV : 0 ≤ V) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hlen : ∀ j, positiveModerateLengthConstant n U / ζ ^ positiveModerateLengthExponent n ≤
      (s j).length)
    {M : ℕ} (hM : 0 < M)
    (hscale : (M : ℝ) / ((c.length : ℝ) * ∏ j, ((s j).length : ℝ)) ≤ V)
    (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n + 1)
    (k : J → Fin M) (hk : ζ ≤ ‖weightedAffineModerateGridCoefficient c s u v 0 M J k‖) :
    k ∈ polynomialGridCover J M (positiveModerateCoverConstant n J.card U V)
      (positiveModerateCoverExponent n J.card) ζ := by
  have hU := hc.one_le
  have hU0 : 0 ≤ U := (by norm_num : (0 : ℝ) ≤ 1).trans hU
  have hLc : 0 < (c.length : ℝ) := Nat.cast_pos.mpr c.length_pos
  have hP : 0 < ∏ j, ((s j).length : ℝ) :=
    Finset.prod_pos (fun j _ => Nat.cast_pos.mpr (s j).length_pos)
  have hlength := positiveModerateLengthBudget_bounds n hU hζ hζ1
  have hcover := positiveModerateCoverBudget_bounds n J.card hU hV hζ hζ1
  by_cases hlong : majorArcLengthConstant (n + 1) U / ζ ^ majorArcLengthExponent (n + 1) ≤
      (c.length : ℝ)
  · have hm : (c.modulus none : ℝ) ≤ U :=
      (by exact_mod_cast c.modulus_le none : (c.modulus none : ℝ) ≤ c.modulusBound).trans
        hc.modulus_le
    have hm1 : (1 : ℝ) ≤ c.modulus none := by exact_mod_cast c.modulus_pos none
    have hden : (c.length : ℝ) * ∏ j, ((s j).length : ℝ) ≤
        ((c.modulus none : ℝ) * c.length) * ∏ j, ((s j).length : ℝ) := by
      exact mul_le_mul_of_nonneg_right
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hm1 hLc.le) hP.le
    have hscale' : (M : ℝ) /
        (((c.modulus none : ℝ) * c.length) * ∏ j, ((s j).length : ℝ)) ≤ V :=
      (div_le_div_of_nonneg_left (Nat.cast_nonneg M) (mul_pos hLc hP) hden).trans hscale
    have hq := (localizedMajorArcBudget_pos (n + 1) hU hζ).le
    have hd : (localizedMajorArcBudget (n + 1) U ζ *
        ((c.modulus none : ℝ) * U ^ (n + 1))) ^ J.card ≤
        (localizedMajorArcBudget (n + 1) U ζ * U ^ (n + 1 + 1)) ^ J.card := by
      apply pow_le_pow_left₀ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hq
      rw [pow_succ' U (n + 1)]
      exact mul_le_mul_of_nonneg_right hm (pow_nonneg hU0 _)
    apply weightedAffineModerateGridCoefficient_mem_major c s A hA hc h hζ hζ1
      ((localizedMajorArcLengthBudget_le_power (n + 1) hU hζ hζ1).trans hlong)
      (fun j => (localizedMajorArcLengthBudget_le_power (n + 1) hU hζ hζ1).trans
        (hlength.2.trans (hlen j))) u v hv hstride 0 hM J hJ
    · exact (hd.trans (majorArc_denominator_le_cover (n + 1) J.card hU hV hζ hζ1)).trans
        (hcover.2.1.trans (Nat.le_ceil _))
    · exact (majorArc_scaled_error_le_cover (n + 1) J.card hU hV hζ hζ1 hscale').trans
        (hcover.2.1.trans (Nat.le_ceil _))
    · exact hk
  · have hV4 : 0 ≤ 4 * V := by positivity
    have hbias : ζ ≤ ‖c.source.complexMean (fun z =>
        (FiniteProbabilityWeights.pi (fun j => (s j).source)).complexMean
          (fun x => CircleFourier.character (((z none : ℝ) *
            booleanBlockPhase (gridJetFrequency M J k) (fun j => affineCubeCoordinates (u j) (v j) (fun i => (x j i : ℝ))) : ℝ) :
              CircleFourier.Circle)))‖ := by
      simpa only [weightedAffineModerateGridCoefficient, zero_add] using hk
    obtain ⟨D, hD, hDb, a, ha⟩ := affine_weighted_positiveCoefficient_major_arc (T := (c.length : ℝ)) c.source
      (fun z => (z none : ℤ)) s A hA h hζ hζ1 (show 0 < (c.length : ℝ) / 4 by positivity)
      (fun z hz => ⟨hpositive z hz, by
        exact_mod_cast (Finset.mem_Ico.mp (z none).property).2.le⟩)
      (fun j => (localizedMajorArcLengthBudget_le_power n hU hζ hζ1).trans
        (hlength.1.trans (hlen j))) u v hv hstride (gridJetFrequency M J k) J hJ hbias
    have hraw : 0 ≤ (localizedMajorArcBudget n U ζ * U ^ (n + 1)) ^ J.card := by
      have := (localizedMajorArcBudget_pos n hU hζ).le
      positivity
    have hupper : 0 ≤ majorArcLengthConstant (n + 1) U /
        ζ ^ majorArcLengthExponent (n + 1) := by
      have := (majorArcLengthConstant_pos (n + 1) hU).le
      positivity
    have hDQ : (D : ℝ) ≤ positiveModerateCoverConstant n J.card U V /
        ζ ^ positiveModerateCoverExponent n J.card := hDb.trans
      ((mul_le_mul (lt_of_not_ge hlong).le
        (majorArc_denominator_le_cover n J.card hU hV4 hζ hζ1) hraw hupper).trans
          hcover.2.2)
    have hscale' : (M : ℝ) / (((c.length : ℝ) / 4) * ∏ j, ((s j).length : ℝ)) ≤
        4 * V := by
      calc
        _ = 4 * ((M : ℝ) / ((c.length : ℝ) * ∏ j, ((s j).length : ℝ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hscale (by norm_num)
    apply mem_rationalGridMajorBox hM k hD
      (by exact_mod_cast hDQ.trans (Nat.le_ceil _)) a
      (fun S => by simpa only [gridJetFrequency_apply] using ha S)
    exact (majorArc_scaled_error_le_cover n J.card hU hV4 hζ hζ1 hscale').trans
      (hcover.1.trans (Nat.le_ceil _))

theorem weightedPositiveAffineModerateGridCoefficient_minor_polynomial {n : ℕ} {I : Type*}
    [Fintype I] [DecidableEq I] (c : NormalizedScalarCubeSource Empty)
    (s : Fin (n + 1) → NormalizedScalarCubeSource I)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U V ζ : ℝ}
    (hc : ScalarCubePrimitiveBudget c A U) (h : ∀ j, ScalarCubePrimitiveBudget (s j) A U)
    (u : Fin (n + 1) → Option I → ℝ) (v : Fin (n + 1) → Option I → ℕ)
    (hv : ∀ j i, 0 < v j i) (hstride : ∀ j i, ((v j i * (s j).modulus i : ℕ) : ℝ) ≤ U)
    (hpositive : ∀ z, c.source.weight z ≠ 0 → (c.length : ℝ) / 4 ≤ (z none : ℝ))
    (hV : 0 ≤ V) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hlen : ∀ j, positiveModerateLengthConstant n U / ζ ^ positiveModerateLengthExponent n ≤
      (s j).length)
    {M : ℕ} (hM : 0 < M)
    (hscale : (M : ℝ) / ((c.length : ℝ) * ∏ j, ((s j).length : ℝ)) ≤ V)
    (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n + 1)
    (k : J → Fin M) (hk : k ∉ polynomialGridCover J M (positiveModerateCoverConstant n J.card U V)
      (positiveModerateCoverExponent n J.card) ζ) :
    ‖weightedAffineModerateGridCoefficient c s u v 0 M J k‖ ≤ ζ := by
  exact le_of_lt (lt_of_not_ge (fun hh => hk
    (weightedPositiveAffineModerateGridCoefficient_mem_polynomial c s A hA hc h u v hv hstride hpositive
      hV hζ hζ1 hlen hM hscale J hJ k hh)))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators
open CircleFourier

theorem weightedCubeGridCoefficient_norm_le_one {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (s : Fin (n + 1) → NormalizedScalarCubeSource I) (M : ℕ) (J : Finset (Finset I)) (k : J → Fin M) :
    ‖weightedCubeGridCoefficient s M J k‖ ≤ 1 := by
  let p := FiniteProbabilityWeights.pi (fun j => (s j).source)
  exact (p.norm_complexMean_le_mean_norm _).trans_eq (by
    simp only [norm_character, p.mean_const])

theorem weightedModerateGridCoefficient_norm_le_one {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (c : NormalizedScalarCubeSource Empty) (s : Fin n → NormalizedScalarCubeSource I)
    (shift : ℝ) (M : ℕ) (J : Finset (Finset I)) (k : J → Fin M) :
    ‖weightedModerateGridCoefficient c s shift M J k‖ ≤ 1 := by
  let p := FiniteProbabilityWeights.pi (fun j => (s j).source)
  apply (c.source.norm_complexMean_le_mean_norm _).trans
  apply (c.source.mean_mono (fun z => ?_)).trans_eq (c.source.mean_const 1)
  exact (p.norm_complexMean_le_mean_norm _).trans_eq (by
    simp only [norm_character, p.mean_const])

theorem sum_eq_retained_add_spectrumTail {K : Type*} [Fintype K] [DecidableEq K]
    (S : Finset K) (f : K → ℝ) : ∑ k, f k = (∑ k ∈ S, f k) + spectrumTail S f := by
  calc
    _ = ∑ k, ((if k ∈ S then f k else 0) + (if k ∈ S then 0 else f k)) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k ∈ S <;> simp only [hk, ite_true, ite_false, add_zero, zero_add]
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, spectrumTail]

theorem product_spectrum_absolute_cap {B K : Type*} [Fintype B] [Fintype K] [DecidableEq K]
    (c : B → K → ℂ) (S : Finset K) (hunit : ∀ b k, ‖c b k‖ ≤ 1) :
    (∑ k, ‖∏ b, c b k‖) ≤ S.card + spectrumTail S (fun k => ‖∏ b, c b k‖) := by
  rw [sum_eq_retained_add_spectrumTail S]
  refine add_le_add ?_ le_rfl
  calc
    _ ≤ ∑ _k ∈ S, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      simpa only [one_pow] using norm_product_coefficients_le (fun b => c b k) (fun b => hunit b k)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def uniformSpectrumAbsoluteCap (n j t : ℕ) (U V W : ℝ) : ℝ :=
  uniformSpectrumSizeConstant n j t U V W + 1

theorem uniformBlockSpectrum_absolute_cap {B J : Type*} [Fintype B] [Fintype J] [DecidableEq J]
    (M n t : ℕ) (coeff : B → (J → Fin M) → ℂ) {U V W L : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) (hL : 0 ≤ L)
    (hB : uniformSpectrumBlockCount n (Fintype.card J) t ≤ Fintype.card B)
    (hsize : (M : ℝ) ^ Fintype.card J ≤ W * L ^ t)
    (hunit : ∀ b k, ‖coeff b k‖ ≤ 1)
    (hminor : ∀ δ, 0 < δ → δ ≤ 1 → majorArcLengthConstant n U / δ ^ majorArcLengthExponent n ≤ L →
      ∀ b k, k ∉ polynomialGridCover J M (majorArcCoverConstant n (Fintype.card J) U V)
        (majorArcCoverExponent n (Fintype.card J)) δ → ‖coeff b k‖ ≤ δ) :
    (∑ k, ‖∏ b, coeff b k‖) ≤ uniformSpectrumAbsoluteCap n (Fintype.card J) t U V W := by
  classical
  obtain ⟨hζ, hζ1, hacc⟩ := uniformBlockRetainedBias_spec n (Fintype.card J) t hU hW (by norm_num : (0 : ℝ) < 1)
  let S := uniformBlockSpectrumCover J M n U V L (uniformBlockRetainedBias n (Fintype.card J) t U V W 1)
  have ht := uniformBlockSpectrum_tail M n t coeff hU hV hW hL hζ hζ1 (by norm_num) hB hsize hminor hacc
  have hc : (S.card : ℝ) ≤ uniformSpectrumSizeConstant n (Fintype.card J) t U V W := by
    simpa only [one_pow, div_one] using uniformBlockSpectrumCover_polynomial_card J M n t
      hU hV hW hL (by norm_num : (0 : ℝ) < 1) le_rfl hsize
  exact (product_spectrum_absolute_cap coeff S hunit).trans (add_le_add hc ht)

theorem finite_product_retained_mass_le {B K : Type*} [Fintype B] [Fintype K] [DecidableEq K]
    (coeff : B → K → ℂ) (S : Finset K) {A : ℝ} (hcap : (∑ k, ‖∏ b, coeff b k‖) ≤ A) :
    (∑ k ∈ S, ‖∏ b, coeff b k‖) ≤ A := by
  apply le_trans _ hcap
  exact Finset.sum_le_univ_sum_of_nonneg (fun _ => norm_nonneg _)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AffineCoefficientResidueWidths
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

theorem integerContractedRow_monomial {K J : Type*}
    (frequency : (K →₀ ℕ) → J → ℤ) (d : K →₀ ℕ) (j : J) :
    integerContractedRow frequency (MvPolynomial.monomial d 1) j = frequency d j := by
  simp [integerContractedRow]

theorem exists_unit_integer_mode_rows {K J : Type*} [Fintype K] [Fintype J]
    (W : Submodule ℝ (J → ℝ)) (frequency : (K →₀ ℕ) → J → ℤ) {h : ℕ} {C : ℝ}
    (hbound : ∀ d, d.degree = h → ∀ j, |(frequency d j : ℝ)| ≤ C)
    (hnonzero : ∃ p, Homogeneous h p ∧
      coefficientFunctional (fun d j => (frequency d j : ℝ)) (map W.subtype p) ≠ 0) :
    ∃ rows : Fin h → K → ℤ,
      (∀ i k, |(rows i k : ℝ)| ≤ 1) ∧
      (∀ j, |(integerContractedRow frequency (∏ i, rowPolynomial (rows i)) j : ℝ)| ≤ C) ∧
      ∃ w : W, (∑ j, (integerContractedRow frequency
        (∏ i, rowPolynomial (rows i)) j : ℝ) * w.val j) ≠ 0 := by
  obtain ⟨d, hd, w, hw⟩ := exists_restricted_coefficient_nonzero W frequency hnonzero
  obtain ⟨rows, hrows, hprod⟩ := exists_monomial_coordinate_rows d hd
  refine ⟨rows, hrows, ?_, ?_⟩
  · simpa only [hprod, integerContractedRow_monomial] using hbound d hd
  · exact ⟨w, by simpa only [hprod, integerContractedRow_monomial] using hw⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

theorem layeredModeTestedPhase_empty_zero {I K : Type*} [Fintype K] {m : ℕ}
    {W : Fin m → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module ℝ (W j)]
    (L : ∀ j, VectorPolynomial K ℝ (W j) →ₗ[ℝ] ℝ)
    (p : ∀ j, VectorPolynomial I ℝ (W j)) (b : K → I → ℝ) :
    layeredModeTestedPhase L p 0 (Empty.elim : Empty → K → ℤ) Empty.elim b =
      layeredCoefficientCharacter L p b := by
  simp [layeredModeTestedPhase, layeredCoefficientCharacter]

theorem exists_affine_coefficient_local_removal {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ) {C : ℝ}
    (hbound : ∀ j d, d.degree ≤ j.val + 1 → ∀ a, |(frequency j d a : ℝ)| ≤ C)
    (hbad : ∃ i : Fin m, ∃ P, Homogeneous (i.val + 1) P ∧
      affineModeLift (coefficientFunctional (fun d a => (frequency i d a : ℝ)))
        (map (U i).subtype P) ≠ 0)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (N stride : I → ℕ) (hs : ∀ k, 0 < stride k)
    {ζ R : ℝ} (hζ : 0 < ζ) (hN : ∀ i : Fin m, ∀ k, multiaffineBiasBudget i.val ζ ≤ N k)
    (H : I → ℝ) (hH : ∀ k, 0 < H k) {A : ℝ} (hA : 0 ≤ A)
    (hscale : ∀ k, H k ≤ A * ((stride k : ℝ) * (N k : ℝ)))
    (hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (hrowBudget : ∀ i : Fin m, ((i.val + 1).factorial : ℝ) * C ≤ R)
    (hdenom : ∀ i : Fin m, (∏ j : Fin (i.val + 1) → I,
      (multiaffineBiasBudget i.val ζ * ∏ r, (stride (j r) : ℝ))) ≤ R)
    (hcoeff : ∀ i : Fin m, (Fintype.card I : ℝ) ^ (i.val + 1) *
      (A ^ (i.val + 1) * multiaffineBiasBudget i.val ζ) ≤ R)
    {β : ℝ} (hβ : 0 ≤ β) (hpower : ∀ i : Fin m, ζ ≤ β ^ (2 ^ (i.val + 1))) :
    ∃ i : Fin m, ∃ rows : Fin (i.val + 1) → Option K → ℤ,
      (∀ a k, |(rows a k : ℝ)| ≤ 1) ∧
      ∀ base : Option K → I → ℝ,
        ‖𝔼 x : Fin (i.val + 1) → ∀ j, Fin (N j),
          layeredCoefficientCharacter
            (fun j => affineModeLift (coefficientFunctional (fun d a => (frequency j d a : ℝ))))
            p (rowShiftedTuple base rows
              (fun (y : ∀ j, Fin (N j)) j => (stride j : ℝ) * ((y j).val : ℝ)) x)‖ ≤ β := by
  classical
  let L := fun j => coefficientFunctional (fun d a => (frequency j d a : ℝ))
  let site : Empty → K → ℝ := Empty.elim
  have hf (i : Fin m) := homogeneous_empty_factorization_iff
    ((affineModeLift (L i)).comp (map (U i).subtype)) (i.val + 1)
    (fun s (k : Option K) => k.elim 1 (site s))
  have hbad' : ∃ i, ¬∃ M : (Empty → U i) →ₗ[ℝ] ℝ,
      ∀ P, Homogeneous (i.val + 1) P → affineModeLift (L i) (map (U i).subtype P) =
        M (siteEvaluation (fun s (k : Option K) => k.elim 1 (site s)) P) := by
    obtain ⟨i, P, hP, hn⟩ := hbad
    exact ⟨i, fun h => hn ((hf i).mp h P hP)⟩
  obtain ⟨i, hi, hfactor⟩ := exists_highest_affine_subspace_nonfactor U site L hbad'
  have hn := mt (hf i).mpr hi
  simp only [not_forall, LinearMap.comp_apply] at hn
  obtain ⟨P, hP, hnP⟩ := hn
  obtain ⟨rows, hrows, hcontract, hnonzero⟩ := exists_unit_integer_mode_rows (U i)
    (affineLiftFrequency (frequency i)) (affineLiftFrequency_bound _ (hbound i))
    (by exact ⟨P, hP, by simpa only [L, affineModeLift_integerFrequency] using hnP⟩)
  have hsite : (fun (s : Empty) (k : Option K) => (((Empty.elim s : Option K → ℤ) k : ℤ) : ℝ)) =
      (fun s (k : Option K) => k.elim 1 (site s)) := Subsingleton.elim _ _
  obtain ⟨Q', hQ', test', ht, he⟩ := exists_subspace_layered_mode_reduction i U
    (fun j => affineModeLift (L j)) p hm hp (Empty.elim : Empty → Option K → ℤ)
    (by rw [hsite]; exact hfactor) 0 (by simp) Empty.elim (fun s => s.elim)
  have he' (b : Option K → I → ℝ) :
      layeredCoefficientCharacter (fun j => affineModeLift (L j)) p b =
        coefficientModeTestedPhase
          (coefficientFunctional (fun d a => ((affineLiftFrequency (frequency i) d a : ℤ) : ℝ)))
          (p i) Q' Empty.elim test' b := by
    simpa only [layeredModeTestedPhase_empty_zero, L, affineModeLift_integerFrequency] using he b
  refine ⟨i, rows, hrows, ?_⟩
  intro base
  change ‖𝔼 x : Fin (i.val + 1) → ∀ j, Fin (N j),
    layeredCoefficientCharacter (fun j => affineModeLift (L j)) p
      (rowShiftedTuple base rows
        (fun (y : ∀ j, Fin (N j)) j => (stride j : ℝ) * ((y j).val : ℝ)) x)‖ ≤ β
  simp_rw [he']
  exact inhomogeneous_coefficient_mode_local_removal (affineLiftFrequency (frequency i)) rows
    (p i) (hp i) (U i) N stride hs hζ (hN i) H hH hA hscale (hrank i)
    hcontract (hrowBudget i) hnonzero (hdenom i) (hcoeff i)
    Empty.elim (fun s => s.elim) Q' hQ' test' ht hβ (hpower i) base

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators NNReal

theorem affine_coefficient_mode_residue_removal_lipschitz_amplitude {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ) {C : ℝ}
    (hbound : ∀ j d, d.degree ≤ j.val + 1 → ∀ a, |(frequency j d a : ℝ)| ≤ C)
    (hbad : ∃ i : Fin m, ∃ P, Homogeneous (i.val + 1) P ∧
      affineModeLift (coefficientFunctional (fun d a => (frequency i d a : ℝ)))
        (map (U i).subtype P) ≠ 0)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (N stride : I → ℕ) (hs : ∀ k, 0 < stride k)
    {ζ R : ℝ} (hζ : 0 < ζ) (hN : ∀ i : Fin m, ∀ k, multiaffineBiasBudget i.val ζ ≤ N k)
    (H : I → ℝ) (hH : ∀ k, 0 < H k) {A : ℝ} (hA : 0 ≤ A)
    (hscale : ∀ k, H k ≤ A * ((stride k : ℝ) * (N k : ℝ)))
    (hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (hrowBudget : ∀ i : Fin m, ((i.val + 1).factorial : ℝ) * C ≤ R)
    (hdenom : ∀ i : Fin m, (∏ j : Fin (i.val + 1) → I,
      (multiaffineBiasBudget i.val ζ * ∏ r, (stride (j r) : ℝ))) ≤ R)
    (hcoeff : ∀ i : Fin m, (Fintype.card I : ℝ) ^ (i.val + 1) *
      (A ^ (i.val + 1) * multiaffineBiasBudget i.val ζ) ≤ R)
    (residue : Option K × I → ℤ)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue stride)
      (residueProfileWidth stride V))
    (hV1 : ∀ z, 1 ≤ residueProfileWidth stride V z)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ z, 1 / residueProfileWidth stride V z ≤ δ)
    (hsmall : (4 : ℝ) ^ Fintype.card (Option K × I) *
      ((Fintype.card (Option K × I) : ℝ) * probabilityProfileLipschitz) * δ ≤ 1 / 2)
    {r β : ℝ} (hr : 0 ≤ r)
    (hmove : ∀ i : Fin m, ∀ z,
      ((i.val + 1 : ℕ) : ℝ) * ((stride z.2 : ℝ) * (N z.2 : ℝ)) ≤ r * V z)
    (hβ : 0 ≤ β) (hpower : ∀ i : Fin m, ζ ≤ β ^ (2 ^ (i.val + 1)))
    (F : (Option K × I → ℝ) → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1)
    {Lip : ℝ≥0} (hLip : LipschitzWith Lip F) :
    ‖∑' z : Option K × I → ℤ, ((residueSmoothIndexPMF residue stride hs V hV hZ z).toReal : ℂ) *
      (F (fun t => (residueLatticeArray residue stride z t : ℝ) / V t) *
        layeredCoefficientCharacter
        (fun j => affineModeLift (coefficientFunctional (fun d a => (frequency j d a : ℝ))))
        p (fun k j => (residueLatticeArray residue stride z (k, j) : ℝ)))‖ ≤
      4 * (3 : ℝ) ^ Fintype.card (Option K × I) *
        ((Fintype.card (Option K × I) : ℝ) * probabilityProfileLipschitz) * r + (Lip : ℝ) * r + β := by
  obtain ⟨i, rows, hrows, hlocal⟩ := exists_affine_coefficient_local_removal
    U frequency hbound hbad p hp hm N stride hs hζ hN
    H hH hA hscale hrank hrowBudget hdenom hcoeff hβ hpower
  have hNp k : 0 < N k := by
    exact_mod_cast (multiaffineBiasBudget_pos i.val hζ).trans_le (hN i k)
  exact residue_smooth_row_shift_transfer_lipschitz_amplitude N stride hNp hs rows residue V hV hZ hV1
    hδ hδ1 hmesh hsmall zero_le_one hrows hr (by simpa only [mul_one] using hmove i)
    _ (fun b => (layeredCoefficientCharacter_norm _ p b).le) hlocal F hF hLip

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

theorem affine_coefficient_mode_residue_removal {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ) {C : ℝ}
    (hbound : ∀ j d, d.degree ≤ j.val + 1 → ∀ a, |(frequency j d a : ℝ)| ≤ C)
    (hbad : ∃ i : Fin m, ∃ P, Homogeneous (i.val + 1) P ∧
      affineModeLift (coefficientFunctional (fun d a => (frequency i d a : ℝ)))
        (map (U i).subtype P) ≠ 0)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (N stride : I → ℕ) (hs : ∀ k, 0 < stride k)
    {ζ R : ℝ} (hζ : 0 < ζ) (hN : ∀ i : Fin m, ∀ k, multiaffineBiasBudget i.val ζ ≤ N k)
    (H : I → ℝ) (hH : ∀ k, 0 < H k) {A : ℝ} (hA : 0 ≤ A)
    (hscale : ∀ k, H k ≤ A * ((stride k : ℝ) * (N k : ℝ)))
    (hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (hrowBudget : ∀ i : Fin m, ((i.val + 1).factorial : ℝ) * C ≤ R)
    (hdenom : ∀ i : Fin m, (∏ j : Fin (i.val + 1) → I,
      (multiaffineBiasBudget i.val ζ * ∏ r, (stride (j r) : ℝ))) ≤ R)
    (hcoeff : ∀ i : Fin m, (Fintype.card I : ℝ) ^ (i.val + 1) *
      (A ^ (i.val + 1) * multiaffineBiasBudget i.val ζ) ≤ R)
    (residue : Option K × I → ℤ)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue stride)
      (residueProfileWidth stride V))
    (hV1 : ∀ z, 1 ≤ residueProfileWidth stride V z)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ z, 1 / residueProfileWidth stride V z ≤ δ)
    (hsmall : (4 : ℝ) ^ Fintype.card (Option K × I) *
      ((Fintype.card (Option K × I) : ℝ) * probabilityProfileLipschitz) * δ ≤ 1 / 2)
    {r β : ℝ} (hr : 0 ≤ r)
    (hmove : ∀ i : Fin m, ∀ z,
      ((i.val + 1 : ℕ) : ℝ) * ((stride z.2 : ℝ) * (N z.2 : ℝ)) ≤ r * V z)
    (hβ : 0 ≤ β) (hpower : ∀ i : Fin m, ζ ≤ β ^ (2 ^ (i.val + 1))) :
    ‖∑' z : Option K × I → ℤ, ((residueSmoothIndexPMF residue stride hs V hV hZ z).toReal : ℂ) *
      layeredCoefficientCharacter
        (fun j => affineModeLift (coefficientFunctional (fun d a => (frequency j d a : ℝ))))
        p (fun k j => (residueLatticeArray residue stride z (k, j) : ℝ))‖ ≤
      4 * (3 : ℝ) ^ Fintype.card (Option K × I) *
        ((Fintype.card (Option K × I) : ℝ) * probabilityProfileLipschitz) * r + β := by
  obtain ⟨i, rows, hrows, hlocal⟩ := exists_affine_coefficient_local_removal
    U frequency hbound hbad p hp hm N stride hs hζ hN
    H hH hA hscale hrank hrowBudget hdenom hcoeff hβ hpower
  have hNp k : 0 < N k := by
    exact_mod_cast (multiaffineBiasBudget_pos i.val hζ).trans_le (hN i k)
  exact residue_smooth_row_shift_transfer N stride hNp hs rows residue V hV hZ hV1
    hδ hδ1 hmesh hsmall zero_le_one hrows hr (by simpa only [mul_one] using hmove i)
    _ (fun b => (layeredCoefficientCharacter_norm _ p b).le) hlocal

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

theorem anchored_affine_coefficient_mode_residue_removal {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] {m : ℕ}
    (origin : Option K → I → ℝ)
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ) {C : ℝ}
    (hbound : ∀ j d, d.degree ≤ j.val + 1 → ∀ a, |(frequency j d a : ℝ)| ≤ C)
    (hbad : ∃ i : Fin m, ∃ P, Homogeneous (i.val + 1) P ∧
      affineModeLift (coefficientFunctional (fun d a => (frequency i d a : ℝ)))
        (map (U i).subtype P) ≠ 0)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (N stride : I → ℕ) (hs : ∀ k, 0 < stride k)
    {ζ R : ℝ} (hζ : 0 < ζ) (hN : ∀ i : Fin m, ∀ k, multiaffineBiasBudget i.val ζ ≤ N k)
    (H : I → ℝ) (hH : ∀ k, 0 < H k) {A : ℝ} (hA : 0 ≤ A)
    (hscale : ∀ k, H k ≤ A * ((stride k : ℝ) * (N k : ℝ)))
    (hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (hrowBudget : ∀ i : Fin m, ((i.val + 1).factorial : ℝ) * C ≤ R)
    (hdenom : ∀ i : Fin m, (∏ j : Fin (i.val + 1) → I,
      (multiaffineBiasBudget i.val ζ * ∏ r, (stride (j r) : ℝ))) ≤ R)
    (hcoeff : ∀ i : Fin m, (Fintype.card I : ℝ) ^ (i.val + 1) *
      (A ^ (i.val + 1) * multiaffineBiasBudget i.val ζ) ≤ R)
    (residue : Option K × I → ℤ)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue stride)
      (residueProfileWidth stride V))
    (hV1 : ∀ z, 1 ≤ residueProfileWidth stride V z)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ z, 1 / residueProfileWidth stride V z ≤ δ)
    (hsmall : (4 : ℝ) ^ Fintype.card (Option K × I) *
      ((Fintype.card (Option K × I) : ℝ) * probabilityProfileLipschitz) * δ ≤ 1 / 2)
    {r β : ℝ} (hr : 0 ≤ r)
    (hmove : ∀ i : Fin m, ∀ z,
      ((i.val + 1 : ℕ) : ℝ) * ((stride z.2 : ℝ) * (N z.2 : ℝ)) ≤ r * V z)
    (hβ : 0 ≤ β) (hpower : ∀ i : Fin m, ζ ≤ β ^ (2 ^ (i.val + 1))) :
    ‖∑' z : Option K × I → ℤ, ((residueSmoothIndexPMF residue stride hs V hV hZ z).toReal : ℂ) *
      layeredCoefficientCharacter
        (fun j => affineModeLift (coefficientFunctional (fun d a => (frequency j d a : ℝ))))
        p (origin + fun k j => (residueLatticeArray residue stride z (k, j) : ℝ))‖ ≤
      4 * (3 : ℝ) ^ Fintype.card (Option K × I) *
        ((Fintype.card (Option K × I) : ℝ) * probabilityProfileLipschitz) * r + β := by
  obtain ⟨i, rows, hrows, hlocal⟩ := exists_affine_coefficient_local_removal
    U frequency hbound hbad p hp hm N stride hs hζ hN
    H hH hA hscale hrank hrowBudget hdenom hcoeff hβ hpower
  have hNp k : 0 < N k := by
    exact_mod_cast (multiaffineBiasBudget_pos i.val hζ).trans_le (hN i k)
  exact anchored_residue_smooth_row_shift_transfer origin N stride hNp hs rows residue V hV hZ hV1
    hδ hδ1 hmesh hsmall zero_le_one hrows hr (by simpa only [mul_one] using hmove i)
    _ (fun b => (layeredCoefficientCharacter_norm _ p b).le) hlocal

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

def affineCoefficientModeTrivial {K : Type*} {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ) : Prop :=
  ∀ j, ∀ P, Homogeneous (j.val + 1) P →
    affineModeLift (coefficientFunctional (fun d a => (frequency j d a : ℝ)))
      (map (U j).subtype P) = 0

theorem not_affineCoefficientModeTrivial_iff {K : Type*} {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ) :
    ¬affineCoefficientModeTrivial U frequency ↔
      ∃ i : Fin m, ∃ P, Homogeneous (i.val + 1) P ∧
        affineModeLift (coefficientFunctional (fun d a => (frequency i d a : ℝ)))
          (map (U i).subtype P) ≠ 0 := by
  simp only [affineCoefficientModeTrivial, not_forall, exists_prop]

theorem affineModeLift_zero_of_homogeneous {K W : Type*}
    [AddCommGroup W] [Module ℝ W]
    (L : VectorPolynomial K ℝ W →ₗ[ℝ] ℝ) {h : ℕ}
    (hz : ∀ P, Homogeneous h P → affineModeLift L P = 0)
    (P : VectorPolynomial (Option K) ℝ W) (hP : DegreeLE (1 : Option K → ℕ) h P) :
    affineModeLift L P = 0 := by
  have hf := (affineModeLift_factorization_iff h (Empty.elim : Empty → K → ℝ)
    L (0 : (Empty → W) →ₗ[ℝ] ℝ)).mp (by simpa only [LinearMap.zero_apply] using hz)
  exact hf P hP

theorem layeredCoefficientCharacter_eq_one_of_trivial {I K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (hz : affineCoefficientModeTrivial U frequency)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j) (b : Option K → I → ℝ) :
    layeredCoefficientCharacter
      (fun j => affineModeLift (coefficientFunctional (fun d a => (frequency j d a : ℝ)))) p b = 1 := by
  have hzero (j : Fin m) :
      affineModeLift (coefficientFunctional (fun d a => (frequency j d a : ℝ)))
        (substitute (fun u => rowPolynomial (fun k => b k u)) (p j)) = 0 := by
    let p' := restrictCoefficients (U j) (p j) (hm j)
    have hp' := degreeLE_restrictCoefficients (U j) (p j) (hm j) (hp j)
    have he := affineModeLift_zero_of_homogeneous
      ((coefficientFunctional (fun d a => (frequency j d a : ℝ))).comp (map (U j).subtype))
      (by simpa only [affineModeLift_comp_map, LinearMap.comp_apply] using hz j)
      (substitute (fun u => rowPolynomial (fun k => b k u)) p')
      (degreeLE_substitute_affine _ (fun u => (rowPolynomial_homogeneous (fun k => b k u)).totalDegree_le) p' hp')
    simpa only [affineModeLift_comp_map, LinearMap.comp_apply, map_substitute,
      p', map_restrictCoefficients] using he
  simp only [layeredCoefficientCharacter, hzero, Finset.sum_const_zero,
    AddCircle.coe_zero, CircleFourier.character_zero]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators NNReal

theorem affine_coefficient_residue_removal_of_widths_lipschitz_amplitude {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    {C : ℝ} (hC : 0 ≤ C)
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (hbound : ∀ j d, d.degree ≤ j.val + 1 → ∀ a, |(frequency j d a : ℝ)| ≤ C)
    (hbad : ∃ i : Fin m, ∃ P, Homogeneous (i.val + 1) P ∧
      affineModeLift (coefficientFunctional (fun d a => (frequency i d a : ℝ)))
        (map (U i).subtype P) ≠ 0)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : I → ℕ) (hs : ∀ k, 0 < stride k)
    {ζ R T S : ℝ} (hζ : 0 < ζ) (hT : 0 < T) (hS : 0 ≤ S)
    (hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ) (hH : ∀ k, 0 < H k)
    (hsize : ∀ k, (stride k : ℝ) * T * (finiteLayerBiasBudget m ζ + 1) ≤ H k)
    (hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (hR : layerRemovalRankBudget m (Fintype.card I) C 1
      (finiteLayerBiasBudget m ζ) (2 * T) S ≤ R)
    (residue : Option K × I → ℤ)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue stride)
      (residueProfileWidth stride V))
    (hV1 : ∀ z, 1 ≤ residueProfileWidth stride V z)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ z, 1 / residueProfileWidth stride V z ≤ δ)
    (hsmall : (4 : ℝ) ^ Fintype.card (Option K × I) *
      ((Fintype.card (Option K × I) : ℝ) * probabilityProfileLipschitz) * δ ≤ 1 / 2)
    {ρ r β : ℝ} (hρ : 0 < ρ) (hr : 0 ≤ r)
    (hwidth : ∀ z, ρ * H z.2 ≤ V z)
    (hmove : (m : ℝ) * 1 ≤ r * ρ * T)
    (hβ : 0 ≤ β) (hpower : ∀ i : Fin m, ζ ≤ β ^ (2 ^ (i.val + 1)))
    (F : (Option K × I → ℝ) → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1)
    {Lip : ℝ≥0} (hLip : LipschitzWith Lip F) :
    ‖∑' z : Option K × I → ℤ, ((residueSmoothIndexPMF residue stride hs V hV hZ z).toReal : ℂ) *
      (F (fun t => (residueLatticeArray residue stride z t : ℝ) / V t) *
      layeredCoefficientCharacter
        (fun j => affineModeLift (coefficientFunctional (fun d a => (frequency j d a : ℝ))))
        p (fun k j => (residueLatticeArray residue stride z (k, j) : ℝ)))‖ ≤
      4 * (3 : ℝ) ^ Fintype.card (Option K × I) *
        ((Fintype.card (Option K × I) : ℝ) * probabilityProfileLipschitz) * r + (Lip : ℝ) * r + β := by
  classical
  let B := finiteLayerBiasBudget m ζ
  let D : ℝ := 1
  have hB : 1 ≤ B := finiteLayerBiasBudget_one_le m hζ
  have hD : 0 ≤ D := zero_le_one
  have hA : 0 ≤ 2 * T := by positivity
  have hb (i : Fin m) : multiaffineBiasBudget i.val ζ ≤ B :=
    multiaffineBiasBudget_le_finite i hζ
  obtain ⟨N, hN, hscale, hshift⟩ := exists_mode_shift_lengths m hT hB hρ hr hmove H stride hs hsize V hwidth
  have hbud (i : Fin m) := layerRemovalRankBudget_bounds i (Fintype.card I) hC hD
    (zero_le_one.trans hB) hA hS
  apply affine_coefficient_mode_residue_removal_lipschitz_amplitude U frequency hbound hbad
    p hp hm N stride hs hζ (fun i k => (hb i).trans (hN k)) H hH hA hscale hrank
    (fun i => by simpa only [D, one_pow, mul_one] using (hbud i).1.trans hR) _ _ residue V hV hZ hV1 hδ hδ1 hmesh hsmall hr _ hβ hpower F hF hLip
  · intro i
    have hi := tensorDenominatorBound_le (H := Fin (i.val + 1))
      (multiaffineBiasBudget_pos i.val hζ).le (fun k => (stride k : ℝ))
      (fun k => Nat.cast_nonneg _) hstride
    have hi' : (∏ j : Fin (i.val + 1) → I,
        (multiaffineBiasBudget i.val ζ * ∏ r, (stride (j r) : ℝ))) ≤
        (multiaffineBiasBudget i.val ζ * S ^ (i.val + 1)) ^ (Fintype.card I ^ (i.val + 1)) := by
      simpa only [Fintype.card_fin] using hi
    apply hi'.trans
    apply le_trans _ ((hbud i).2.1.trans hR)
    exact pow_le_pow_left₀
      (mul_nonneg (multiaffineBiasBudget_pos i.val hζ).le (pow_nonneg hS _))
      (mul_le_mul_of_nonneg_right (hb i) (pow_nonneg hS _)) _
  · intro i
    apply le_trans _ ((hbud i).2.2.trans hR)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hb i) (pow_nonneg hA _))
      (pow_nonneg (Nat.cast_nonneg _) _)
  · intro i z
    have hi : ((i.val + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    have hs' : (m : ℝ) * ((stride z.2 : ℝ) * (N z.2 : ℝ)) ≤ r * V z := by
      simpa only [mul_one] using hshift z
    exact (mul_le_mul_of_nonneg_right hi
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans hs'

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators NNReal

theorem affine_coefficient_residue_removal_of_widths {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    {C : ℝ} (hC : 0 ≤ C)
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (hbound : ∀ j d, d.degree ≤ j.val + 1 → ∀ a, |(frequency j d a : ℝ)| ≤ C)
    (hbad : ∃ i : Fin m, ∃ P, Homogeneous (i.val + 1) P ∧
      affineModeLift (coefficientFunctional (fun d a => (frequency i d a : ℝ)))
        (map (U i).subtype P) ≠ 0)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : I → ℕ) (hs : ∀ k, 0 < stride k)
    {ζ R T S : ℝ} (hζ : 0 < ζ) (hT : 0 < T) (hS : 0 ≤ S)
    (hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ) (hH : ∀ k, 0 < H k)
    (hsize : ∀ k, (stride k : ℝ) * T * (finiteLayerBiasBudget m ζ + 1) ≤ H k)
    (hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (hR : layerRemovalRankBudget m (Fintype.card I) C 1
      (finiteLayerBiasBudget m ζ) (2 * T) S ≤ R)
    (residue : Option K × I → ℤ)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue stride)
      (residueProfileWidth stride V))
    (hV1 : ∀ z, 1 ≤ residueProfileWidth stride V z)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ z, 1 / residueProfileWidth stride V z ≤ δ)
    (hsmall : (4 : ℝ) ^ Fintype.card (Option K × I) *
      ((Fintype.card (Option K × I) : ℝ) * probabilityProfileLipschitz) * δ ≤ 1 / 2)
    {ρ r β : ℝ} (hρ : 0 < ρ) (hr : 0 ≤ r)
    (hwidth : ∀ z, ρ * H z.2 ≤ V z)
    (hmove : (m : ℝ) * 1 ≤ r * ρ * T)
    (hβ : 0 ≤ β) (hpower : ∀ i : Fin m, ζ ≤ β ^ (2 ^ (i.val + 1))) :
    ‖∑' z : Option K × I → ℤ, ((residueSmoothIndexPMF residue stride hs V hV hZ z).toReal : ℂ) *
      layeredCoefficientCharacter
        (fun j => affineModeLift (coefficientFunctional (fun d a => (frequency j d a : ℝ))))
        p (fun k j => (residueLatticeArray residue stride z (k, j) : ℝ))‖ ≤
      4 * (3 : ℝ) ^ Fintype.card (Option K × I) *
        ((Fintype.card (Option K × I) : ℝ) * probabilityProfileLipschitz) * r + β := by
  classical
  let B := finiteLayerBiasBudget m ζ
  let D : ℝ := 1
  have hB : 1 ≤ B := finiteLayerBiasBudget_one_le m hζ
  have hD : 0 ≤ D := zero_le_one
  have hA : 0 ≤ 2 * T := by positivity
  have hb (i : Fin m) : multiaffineBiasBudget i.val ζ ≤ B :=
    multiaffineBiasBudget_le_finite i hζ
  obtain ⟨N, hN, hscale, hshift⟩ := exists_mode_shift_lengths m hT hB hρ hr hmove H stride hs hsize V hwidth
  have hbud (i : Fin m) := layerRemovalRankBudget_bounds i (Fintype.card I) hC hD
    (zero_le_one.trans hB) hA hS
  apply affine_coefficient_mode_residue_removal U frequency hbound hbad
    p hp hm N stride hs hζ (fun i k => (hb i).trans (hN k)) H hH hA hscale hrank
    (fun i => by simpa only [D, one_pow, mul_one] using (hbud i).1.trans hR) _ _ residue V hV hZ hV1 hδ hδ1 hmesh hsmall hr _ hβ hpower
  · intro i
    have hi := tensorDenominatorBound_le (H := Fin (i.val + 1))
      (multiaffineBiasBudget_pos i.val hζ).le (fun k => (stride k : ℝ))
      (fun k => Nat.cast_nonneg _) hstride
    have hi' : (∏ j : Fin (i.val + 1) → I,
        (multiaffineBiasBudget i.val ζ * ∏ r, (stride (j r) : ℝ))) ≤
        (multiaffineBiasBudget i.val ζ * S ^ (i.val + 1)) ^ (Fintype.card I ^ (i.val + 1)) := by
      simpa only [Fintype.card_fin] using hi
    apply hi'.trans
    apply le_trans _ ((hbud i).2.1.trans hR)
    exact pow_le_pow_left₀
      (mul_nonneg (multiaffineBiasBudget_pos i.val hζ).le (pow_nonneg hS _))
      (mul_le_mul_of_nonneg_right (hb i) (pow_nonneg hS _)) _
  · intro i
    apply le_trans _ ((hbud i).2.2.trans hR)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hb i) (pow_nonneg hA _))
      (pow_nonneg (Nat.cast_nonneg _) _)
  · intro i z
    have hi : ((i.val + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    have hs' : (m : ℝ) * ((stride z.2 : ℝ) * (N z.2 : ℝ)) ≤ r * V z := by
      simpa only [mul_one] using hshift z
    exact (mul_le_mul_of_nonneg_right hi
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans hs'

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.WeightedCubeIntegerSupport
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def integerGridMass {X J : Type*} [Fintype X] [Fintype J] [DecidableEq J]
    (p : FiniteProbabilityWeights X) (Y : X → J → ℤ) (M : ℕ) (z : J → ℤ) : ℝ :=
  finiteImageMass p (fun x => integerGridResidue M (Y x)) (integerGridResidue M z)

noncomputable def integerGridCoefficient {X J : Type*} [Fintype X] [Fintype J]
    (p : FiniteProbabilityWeights X) (Y : X → J → ℤ) (M : ℕ) [NeZero M] (k : J → Fin M) : ℂ :=
  p.complexMean (fun x => rectangularGridCharacter M k (Y x))

theorem integerGridMass_nonneg {X J : Type*} [Fintype X] [Fintype J] [DecidableEq J]
    (p : FiniteProbabilityWeights X) (Y : X → J → ℤ) (M : ℕ) (z : J → ℤ) :
    0 ≤ integerGridMass p Y M z :=
  p.mean_nonneg (fun _ => by split_ifs <;> norm_num)

theorem integerGridFourier_inversion {X J : Type*} [Fintype X] [Fintype J] [DecidableEq J]
    (p : FiniteProbabilityWeights X) (Y : X → J → ℤ) (M : ℕ) [NeZero M] (z : J → ℤ) :
    (∑ k : J → Fin M, integerGridCoefficient p Y M k * star (rectangularGridCharacter M k z)) =
      (M : ℂ) ^ Fintype.card J * integerGridMass p Y M z := by
  classical
  calc
    _ = ∑ x, (p.weight x : ℂ) *
        (∑ k : J → Fin M, rectangularGridCharacter M k (Y x) * star (rectangularGridCharacter M k z)) := by
      simp only [integerGridCoefficient, FiniteProbabilityWeights.complexMean, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by
      simp only [rectangularGridCharacter_orthogonality, integerGridMass, finiteImageMass,
        FiniteProbabilityWeights.mean, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : integerGridResidue M (Y x) = integerGridResidue M z <;> simp [hx, mul_comm]

theorem independent_integerGridCoefficient {B J : Type*} [Fintype B] [DecidableEq B] [Fintype J]
    {X : B → Type*} [∀ b, Fintype (X b)] (p : ∀ b, FiniteProbabilityWeights (X b))
    (Y : ∀ b, X b → J → ℤ) (shift : J → ℤ) (M : ℕ) [NeZero M] (k : J → Fin M) :
    integerGridCoefficient (FiniteProbabilityWeights.pi p) (fun x => shift + ∑ b, Y b (x b)) M k =
      rectangularGridCharacter M k shift * ∏ b, integerGridCoefficient (p b) (Y b) M k := by
  simp only [integerGridCoefficient, rectangularGridCharacter_add, rectangularGridCharacter_fintype_sum]
  rw [FiniteProbabilityWeights.complexMean_mul_left]
  congr 1
  exact FiniteProbabilityWeights.complexMean_pi_product p
    (fun b x => rectangularGridCharacter M k (Y b x))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def integerGridDensity {X J : Type*} [Fintype X] [Fintype J] [DecidableEq J]
    (p : FiniteProbabilityWeights X) (Y : X → J → ℤ) (K M : ℕ) (z : J → ℤ) : ℝ :=
  (K : ℝ) ^ Fintype.card J * integerGridMass p Y M z

theorem integerGridDensity_nonneg {X J : Type*} [Fintype X] [Fintype J] [DecidableEq J]
    (p : FiniteProbabilityWeights X) (Y : X → J → ℤ) (K M : ℕ) (z : J → ℤ) :
    0 ≤ integerGridDensity p Y K M z :=
  mul_nonneg (by positivity) (integerGridMass_nonneg p Y M z)

theorem integerGridDensity_fourier {X J : Type*} [Fintype X] [Fintype J] [DecidableEq J]
    (p : FiniteProbabilityWeights X) (Y : X → J → ℤ) (K M : ℕ) [NeZero M] (z : J → ℤ) :
    (integerGridDensity p Y K M z : ℂ) =
      ((K : ℂ) / M) ^ Fintype.card J *
        ∑ k : J → Fin M, integerGridCoefficient p Y M k * star (rectangularGridCharacter M k z) := by
  have hM : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [integerGridFourier_inversion, div_pow]
  simp only [integerGridDensity, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]
  field_simp

theorem integerGridDensity_truncation {X J : Type*} [Fintype X] [Fintype J] [DecidableEq J]
    (p : FiniteProbabilityWeights X) (Y : X → J → ℤ) (K M : ℕ) [NeZero M]
    (S : Finset (J → Fin M)) (z : J → ℤ) :
    ‖(integerGridDensity p Y K M z : ℂ) - ((K : ℂ) / M) ^ Fintype.card J *
        ∑ k ∈ S, integerGridCoefficient p Y M k * star (rectangularGridCharacter M k z)‖ ≤
      ((K : ℝ) / M) ^ Fintype.card J * spectrumTail S (fun k => ‖integerGridCoefficient p Y M k‖) := by
  rw [integerGridDensity_fourier, ← mul_sub, norm_mul, norm_pow, norm_div,
    Complex.norm_natCast, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact finite_series_truncation_le S _ _
    (fun k => by rw [norm_star, rectangularGridCharacter_norm])

theorem integerGridDensity_absolute_cap {X J : Type*} [Fintype X] [Fintype J] [DecidableEq J]
    (p : FiniteProbabilityWeights X) (Y : X → J → ℤ) (K M : ℕ) [NeZero M] (z : J → ℤ) :
    integerGridDensity p Y K M z ≤ ((K : ℝ) / M) ^ Fintype.card J *
      ∑ k : J → Fin M, ‖integerGridCoefficient p Y M k‖ := by
  have h := congrArg norm (integerGridDensity_fourier p Y K M z)
  rw [Complex.norm_real, Real.norm_of_nonneg (integerGridDensity_nonneg p Y K M z),
    norm_mul, norm_pow, norm_div, Complex.norm_natCast, Complex.norm_natCast] at h
  rw [h]
  exact mul_le_mul_of_nonneg_left
    (finite_series_norm_le _ _ (fun k => by rw [norm_star, rectangularGridCharacter_norm])) (by positivity)

theorem gridVolume_torus_factor {R K : ℕ} [NeZero R] [NeZero K] (j : ℕ) :
    ((K : ℝ) / (R * K)) ^ j = ((R : ℝ) ^ j)⁻¹ := by
  have hK : (K : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne K
  have he : (K : ℝ) / (R * K) = 1 / R := by field_simp
  rw [he, one_div_pow, one_div]

end Erdos3

end

section

namespace Erdos3

theorem integerGridResidue_eq_iff_of_close {J : Type*} (M : ℕ) (y z : J → ℤ)
    (hclose : ∀ j, |y j - z j| < (M : ℤ)) :
    integerGridResidue M y = integerGridResidue M z ↔ y = z := by
  constructor
  · intro h
    funext j
    have hd : (M : ℤ) ∣ y j - z j := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      rw [Int.cast_sub, show (y j : ZMod M) = (z j : ZMod M) from congrFun h j, sub_self]
    have ha : (y j - z j).natAbs < (M : ℤ).natAbs := by
      have hj := hclose j
      rw [Int.abs_eq_natAbs] at hj
      exact_mod_cast hj
    exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd ha)
  · rintro rfl
    rfl

theorem integerGridMass_eq_imageMass {X J : Type*} [Fintype X] [Fintype J] [DecidableEq J]
    (p : FiniteProbabilityWeights X) (Y : X → J → ℤ) (M : ℕ) (z : J → ℤ)
    (hclose : ∀ x, p.weight x ≠ 0 → ∀ j, |Y x j - z j| < (M : ℤ)) :
    integerGridMass p Y M z = finiteImageMass p Y z := by
  classical
  unfold integerGridMass finiteImageMass FiniteProbabilityWeights.mean
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : p.weight x = 0
  · simp only [hx, zero_mul]
  · simp only [integerGridResidue_eq_iff_of_close M (Y x) z (hclose x hx)]

theorem integerGridMass_eq_imageMass_on_box {X J : Type*} [Fintype X] [Fintype J] [DecidableEq J]
    (p : FiniteProbabilityWeights X) (Y : X → J → ℤ) (M : ℕ) (lower z : J → ℤ)
    (hY : ∀ x, p.weight x ≠ 0 → ∀ j, lower j ≤ Y x j ∧ Y x j < lower j + M)
    (hz : ∀ j, lower j ≤ z j ∧ z j < lower j + M) :
    integerGridMass p Y M z = finiteImageMass p Y z := by
  apply integerGridMass_eq_imageMass
  intro x hx j
  have hy := hY x hx j
  have hz' := hz j
  rw [abs_lt]
  constructor <;> omega

theorem integerGridDensity_eq_imageMass_on_box {X J : Type*}
    [Fintype X] [Fintype J] [DecidableEq J]
    (p : FiniteProbabilityWeights X) (Y : X → J → ℤ) (K M : ℕ) (lower z : J → ℤ)
    (hY : ∀ x, p.weight x ≠ 0 → ∀ j, lower j ≤ Y x j ∧ Y x j < lower j + M)
    (hz : ∀ j, lower j ≤ z j ∧ z j < lower j + M) :
    integerGridDensity p Y K M z = (K : ℝ) ^ Fintype.card J * finiteImageMass p Y z := by
  unfold integerGridDensity
  rw [integerGridMass_eq_imageMass_on_box p Y M lower z hY hz]

end Erdos3

end

section

namespace Erdos3

def intervalGridRepresentative (M : ℕ) (lower : ℤ) (r : ZMod M) : ℤ :=
  lower + ((r.val : ℤ) - lower) % M

theorem intervalGridRepresentative_bounds {M : ℕ} (hM : 0 < M) (lower : ℤ) (r : ZMod M) :
    lower ≤ intervalGridRepresentative M lower r ∧ intervalGridRepresentative M lower r < lower + M := by
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have hlo := Int.emod_nonneg ((r.val : ℤ) - lower) hM'.ne'
  have hhi := Int.emod_lt_of_pos ((r.val : ℤ) - lower) hM'
  unfold intervalGridRepresentative
  omega

theorem intervalGridRepresentative_residue (M : ℕ) [NeZero M] (lower : ℤ) (r : ZMod M) :
    (intervalGridRepresentative M lower r : ZMod M) = r := by
  simp only [intervalGridRepresentative, Int.cast_add, ZMod.intCast_mod, Int.cast_sub,
    Int.cast_natCast, ZMod.natCast_zmod_val, add_sub_cancel]

def rectangularGridRepresentative {J : Type*} (M : ℕ) (lower : J → ℤ) (r : J → ZMod M) : J → ℤ :=
  fun j => intervalGridRepresentative M (lower j) (r j)

theorem rectangularGridRepresentative_bounds {J : Type*} {M : ℕ} (hM : 0 < M)
    (lower : J → ℤ) (r : J → ZMod M) :
    ∀ j, lower j ≤ rectangularGridRepresentative M lower r j ∧
      rectangularGridRepresentative M lower r j < lower j + M :=
  fun j => intervalGridRepresentative_bounds hM (lower j) (r j)

theorem rectangularGridRepresentative_residue {J : Type*} (M : ℕ) [NeZero M]
    (lower : J → ℤ) (r : J → ZMod M) :
    integerGridResidue M (rectangularGridRepresentative M lower r) = r := by
  funext j
  exact intervalGridRepresentative_residue M (lower j) (r j)

theorem rectangularGridRepresentative_eq {J : Type*} {M : ℕ} [NeZero M]
    (lower z : J → ℤ) (hz : ∀ j, lower j ≤ z j ∧ z j < lower j + M) :
    rectangularGridRepresentative M lower (integerGridResidue M z) = z := by
  have hb := rectangularGridRepresentative_bounds (Nat.pos_of_ne_zero (NeZero.ne M)) lower
    (integerGridResidue M z)
  apply (integerGridResidue_eq_iff_of_close M _ z (fun j => ?_)).mp
    (rectangularGridRepresentative_residue M lower _)
  have h1 := hb j
  have h2 := hz j
  rw [abs_lt]
  constructor <;> omega

theorem integerGridMass_representative {X J : Type*} [Fintype X] [Fintype J] [DecidableEq J]
    (p : FiniteProbabilityWeights X) (Y : X → J → ℤ) (M : ℕ) [NeZero M]
    (lower : J → ℤ) (r : J → ZMod M) :
    integerGridMass p Y M (rectangularGridRepresentative M lower r) =
      finiteImageMass p (integerGridResidue M ∘ Y) r := by
  simp only [integerGridMass, rectangularGridRepresentative_residue, Function.comp_def]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def integerBooleanBlockValue {G I : Type*} [Fintype G] [Fintype I] [DecidableEq I]
    (x : G → Option I → ℤ) (t : Finset I) : ℤ :=
  ∏ g, ∑ r, (booleanFeature r t : ℤ) * x g r

noncomputable def integerBooleanBlockJet {G I : Type*} [Fintype G] [Fintype I] [DecidableEq I]
    (x : G → Option I → ℤ) (S : Finset I) : ℤ :=
  booleanCoefficient (integerBooleanBlockValue x) S

theorem integerBooleanBlockValue_cast {G I : Type*} [Fintype G] [Fintype I] [DecidableEq I]
    (x : G → Option I → ℤ) (t : Finset I) :
    (integerBooleanBlockValue x t : ℝ) = booleanBlockValue (fun g r => (x g r : ℝ)) t := by
  have hf (r : Option I) : ((booleanFeature r t : ℤ) : ℝ) = (booleanFeature r t : ℝ) := by
    cases r with
    | none => simp only [booleanFeature, Int.cast_one]
    | some i =>
        by_cases hi : i ∈ t <;> simp only [booleanFeature, hi, ite_true, ite_false, Int.cast_one, Int.cast_zero]
  simp only [integerBooleanBlockValue, booleanBlockValue, Int.cast_prod, Int.cast_sum, Int.cast_mul, hf]

theorem integerBooleanBlockJet_cast {G I : Type*} [Fintype G] [Fintype I] [DecidableEq I]
    (x : G → Option I → ℤ) (S : Finset I) :
    (integerBooleanBlockJet x S : ℝ) =
      booleanCoefficient (booleanBlockValue (fun g r => (x g r : ℝ))) S := by
  have h := booleanCoefficient_map (Int.castRingHom ℝ) (integerBooleanBlockValue x) S
  change (integerBooleanBlockJet x S : ℝ) =
    booleanCoefficient (fun t => (integerBooleanBlockValue x t : ℝ)) S at h
  simpa only [integerBooleanBlockValue_cast] using h

theorem gridJetFrequency_pairing {I : Type*} [Fintype I] [DecidableEq I]
    (M : ℕ) (J : Finset (Finset I)) (k : J → Fin M) (v : Finset I → ℝ) :
    (∑ S, gridJetFrequency M J k S * v S) = ∑ S : J, (((k S).val : ℝ) / M) * v S := by
  classical
  calc
    _ = ∑ S ∈ J, gridJetFrequency M J k S * v S := by
      symm
      apply Finset.sum_subset (Finset.subset_univ J)
      intro S _ hS
      simp only [gridJetFrequency, dite_eq_right hS, zero_mul]
    _ = ∑ S : J, gridJetFrequency M J k S * v S := (Finset.sum_coe_sort J _).symm
    _ = _ := Finset.sum_congr rfl (fun S _ => by rw [gridJetFrequency_apply])

theorem integerBooleanBlockJet_pairing {G I : Type*} [Fintype G] [Fintype I] [DecidableEq I]
    (x : G → Option I → ℤ) (M : ℕ) (J : Finset (Finset I)) (k : J → Fin M) :
    (∑ S : J, (((k S).val : ℝ) / M) * (integerBooleanBlockJet x S : ℝ)) =
      booleanBlockPhase (gridJetFrequency M J k) (fun g r => (x g r : ℝ)) := by
  simp only [integerBooleanBlockJet_cast, booleanBlockPhase, gridJetFrequency_pairing]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem integerBooleanBlockValue_bound {G I : Type*} [Fintype G] [Fintype I] [DecidableEq I]
    (x : G → Option I → ℤ) (L : G → ℕ) (hx : ∀ g r, |x g r| ≤ (L g : ℤ)) (t : Finset I) :
    |integerBooleanBlockValue x t| ≤ ∏ g, ((Fintype.card I + 1 : ℕ) : ℤ) * L g := by
  classical
  unfold integerBooleanBlockValue
  rw [Finset.abs_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
  intro g _
  calc
    _ ≤ ∑ r : Option I, |(booleanFeature r t : ℤ) * x g r| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r : Option I, (L g : ℤ) := by
      apply Finset.sum_le_sum
      intro r _
      cases r with
      | none => simpa only [booleanFeature, one_mul] using hx g none
      | some i =>
          by_cases hi : i ∈ t
          · simpa only [booleanFeature, hi, ite_true, one_mul] using hx g (some i)
          · simp only [booleanFeature, hi, ite_false, zero_mul, abs_zero]
            exact Nat.cast_nonneg _
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, nsmul_eq_mul]

theorem integerBooleanBlockJet_bound {G I : Type*} [Fintype G] [Fintype I] [DecidableEq I]
    (x : G → Option I → ℤ) (L : G → ℕ) (hx : ∀ g r, |x g r| ≤ (L g : ℤ)) (S : Finset I) :
    |integerBooleanBlockJet x S| ≤ (2 : ℤ) ^ S.card *
      ∏ g, ((Fintype.card I + 1 : ℕ) : ℤ) * L g := by
  classical
  unfold integerBooleanBlockJet booleanCoefficient
  calc
    _ ≤ ∑ t ∈ S.powerset, |(-1 : ℤ) ^ (S \ t).card * integerBooleanBlockValue x t| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ S.powerset, ∏ g, ((Fintype.card I + 1 : ℕ) : ℤ) * L g := by
      apply Finset.sum_le_sum
      intro t _
      simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using
        integerBooleanBlockValue_bound x L hx t
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

theorem integerScalarCubeBox_coordinate_abs {I : Type*} {L : ℕ}
    (x : IntegerScalarCubeBox I L) (r : Option I) : |(x r : ℤ)| ≤ L := by
  have h := Finset.mem_Ico.mp (x r).property
  rw [abs_le]
  constructor <;> omega

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

noncomputable def weightedCubeIntegerSource {B : Type*} [Fintype B] [DecidableEq B]
    {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (s : B → Fin (n + 1) → NormalizedScalarCubeSource I) :
    FiniteProbabilityWeights (∀ b j, IntegerScalarCubeBox I (s b j).length) :=
  FiniteProbabilityWeights.pi (fun b => FiniteProbabilityWeights.pi (fun j => (s b j).source))

noncomputable def weightedCubeIntegerJetSum {B : Type*} [Fintype B]
    {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (s : B → Fin (n + 1) → NormalizedScalarCubeSource I) (J : Finset (Finset I)) (shift : J → ℤ)
    (x : ∀ b j, IntegerScalarCubeBox I (s b j).length) : J → ℤ :=
  shift + ∑ b, fun S : J => integerBooleanBlockJet (fun j r => (x b j r : ℤ)) S

theorem weightedCubeGridCoefficient_eq_image {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (s : Fin (n + 1) → NormalizedScalarCubeSource I)
    (M : ℕ) [NeZero M] (J : Finset (Finset I)) (k : J → Fin M) :
    integerGridCoefficient (FiniteProbabilityWeights.pi (fun j => (s j).source))
      (fun x (S : J) => integerBooleanBlockJet (fun j r => (x j r : ℤ)) S) M k =
        weightedCubeGridCoefficient s M J k := by
  unfold integerGridCoefficient weightedCubeGridCoefficient
  congr 1
  funext x
  rw [rectangularGridCharacter_eq, integerBooleanBlockJet_pairing]

theorem weightedCubeIntegerJetSum_coefficient {B : Type*} [Fintype B] [DecidableEq B]
    {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (s : B → Fin (n + 1) → NormalizedScalarCubeSource I)
    (M : ℕ) [NeZero M] (J : Finset (Finset I)) (shift : J → ℤ) (k : J → Fin M) :
    integerGridCoefficient (weightedCubeIntegerSource s) (weightedCubeIntegerJetSum s J shift) M k =
      rectangularGridCharacter M k shift * ∏ b, weightedCubeGridCoefficient (s b) M J k := by
  have h := independent_integerGridCoefficient
    (fun b => FiniteProbabilityWeights.pi (fun j => (s b j).source))
    (fun b x (S : J) => integerBooleanBlockJet (fun j r => (x j r : ℤ)) S) shift M k
  unfold weightedCubeIntegerSource weightedCubeIntegerJetSum
  simpa only [weightedCubeGridCoefficient_eq_image] using h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical
open CircleFourier

noncomputable def weightedModerateIntegerSource {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (c : NormalizedScalarCubeSource Empty) (s : Fin n → NormalizedScalarCubeSource I) :
    FiniteProbabilityWeights (IntegerScalarCubeBox Empty c.length ×
      (∀ j, IntegerScalarCubeBox I (s j).length)) :=
  c.source.prod (FiniteProbabilityWeights.pi (fun j => (s j).source))

noncomputable def weightedModerateIntegerBlock {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (c : NormalizedScalarCubeSource Empty) (s : Fin n → NormalizedScalarCubeSource I)
    (J : Finset (Finset I)) (offset : ℤ)
    (x : IntegerScalarCubeBox Empty c.length × (∀ j, IntegerScalarCubeBox I (s j).length)) : J → ℤ :=
  fun S => (offset + (x.1 none : ℤ)) * integerBooleanBlockJet (fun j r => (x.2 j r : ℤ)) S

theorem integerBooleanBlockJet_scaled_pairing {G I : Type*} [Fintype G] [Fintype I] [DecidableEq I]
    (x : G → Option I → ℤ) (M : ℕ) (J : Finset (Finset I)) (k : J → Fin M) (c : ℤ) :
    (∑ S : J, (((k S).val : ℝ) / M) * ((c * integerBooleanBlockJet x S : ℤ) : ℝ)) =
      (c : ℝ) * booleanBlockPhase (gridJetFrequency M J k) (fun j r => (x j r : ℝ)) := by
  rw [← integerBooleanBlockJet_pairing x M J k, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [Int.cast_mul]
  ring

theorem weightedModerateGridCoefficient_eq_image {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (c : NormalizedScalarCubeSource Empty) (s : Fin n → NormalizedScalarCubeSource I)
    (M : ℕ) [NeZero M] (J : Finset (Finset I)) (offset : ℤ) (k : J → Fin M) :
    integerGridCoefficient (weightedModerateIntegerSource c s) (weightedModerateIntegerBlock c s J offset) M k =
      weightedModerateGridCoefficient c s (offset : ℝ) M J k := by
  unfold integerGridCoefficient weightedModerateIntegerSource
  rw [FiniteProbabilityWeights.complexMean_prod]
  change c.source.complexMean _ = c.source.complexMean _
  congr 1
  funext z
  congr 1
  funext x
  rw [rectangularGridCharacter_eq]
  simp only [weightedModerateIntegerBlock, integerBooleanBlockJet_scaled_pairing, Int.cast_add]

noncomputable def weightedModerateIntegerProductSource {B : Type*} [Fintype B] [DecidableEq B]
    {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (c : B → NormalizedScalarCubeSource Empty) (s : B → Fin n → NormalizedScalarCubeSource I) :
    FiniteProbabilityWeights (∀ b, IntegerScalarCubeBox Empty (c b).length ×
      (∀ j, IntegerScalarCubeBox I (s b j).length)) :=
  FiniteProbabilityWeights.pi (fun b => weightedModerateIntegerSource (c b) (s b))

noncomputable def weightedModerateIntegerJetSum {B : Type*} [Fintype B]
    {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (c : B → NormalizedScalarCubeSource Empty) (s : B → Fin n → NormalizedScalarCubeSource I)
    (J : Finset (Finset I)) (offset : B → ℤ) (shift : J → ℤ)
    (x : ∀ b, IntegerScalarCubeBox Empty (c b).length × (∀ j, IntegerScalarCubeBox I (s b j).length)) : J → ℤ :=
  shift + ∑ b, weightedModerateIntegerBlock (c b) (s b) J (offset b) (x b)

theorem weightedModerateIntegerJetSum_coefficient {B : Type*} [Fintype B] [DecidableEq B]
    {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (c : B → NormalizedScalarCubeSource Empty) (s : B → Fin n → NormalizedScalarCubeSource I)
    (M : ℕ) [NeZero M] (J : Finset (Finset I)) (offset : B → ℤ) (shift : J → ℤ) (k : J → Fin M) :
    integerGridCoefficient (weightedModerateIntegerProductSource c s)
      (weightedModerateIntegerJetSum c s J offset shift) M k =
        rectangularGridCharacter M k shift * ∏ b, weightedModerateGridCoefficient (c b) (s b) (offset b : ℝ) M J k := by
  have h := independent_integerGridCoefficient (fun b => weightedModerateIntegerSource (c b) (s b))
    (fun b => weightedModerateIntegerBlock (c b) (s b) J (offset b)) shift M k
  unfold weightedModerateIntegerProductSource weightedModerateIntegerJetSum
  simpa only [weightedModerateGridCoefficient_eq_image] using h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def weightedCubeJetBound {B : Type*} [Fintype B] {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (s : B → Fin (n + 1) → NormalizedScalarCubeSource I) (S : Finset I) : ℤ :=
  ∑ b, (2 : ℤ) ^ S.card * ∏ j, ((Fintype.card I + 1 : ℕ) : ℤ) * (s b j).length

theorem weightedCubeIntegerJetSum_bound {B : Type*} [Fintype B]
    {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (s : B → Fin (n + 1) → NormalizedScalarCubeSource I) (J : Finset (Finset I)) (shift : J → ℤ)
    (x : ∀ b j, IntegerScalarCubeBox I (s b j).length) (S : J) :
    |weightedCubeIntegerJetSum s J shift x S - shift S| ≤ weightedCubeJetBound s S := by
  classical
  simp only [weightedCubeIntegerJetSum, Pi.add_apply, Finset.sum_apply, add_sub_cancel_left]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro b _
  exact integerBooleanBlockJet_bound _ (fun j => (s b j).length)
    (fun j r => integerScalarCubeBox_coordinate_abs (x b j) r) S

theorem weightedCubeIntegerGridMass_eq {B : Type*} [Fintype B] [DecidableEq B]
    {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (s : B → Fin (n + 1) → NormalizedScalarCubeSource I) (J : Finset (Finset I)) (shift z : J → ℤ)
    (M : ℕ) (hM : ∀ S : J, 2 * weightedCubeJetBound s S < (M : ℤ))
    (hz : ∀ S : J, |z S - shift S| ≤ weightedCubeJetBound s S) :
    integerGridMass (weightedCubeIntegerSource s) (weightedCubeIntegerJetSum s J shift) M z =
      finiteImageMass (weightedCubeIntegerSource s) (weightedCubeIntegerJetSum s J shift) z := by
  apply integerGridMass_eq_imageMass
  intro x _ S
  have hy := abs_le.mp (weightedCubeIntegerJetSum_bound s J shift x S)
  have hz' := abs_le.mp (hz S)
  have hM' := hM S
  rw [abs_lt]
  constructor <;> omega

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.BoundedCoefficientExpansion
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

theorem degreeLE_monomial_of_degree_le {K W : Type*} [AddCommGroup W] [Module ℝ W]
    {d : K →₀ ℕ} {h : ℕ} (hd : d.degree ≤ h) (w : W) :
    DegreeLE (1 : K → ℕ) h (monomial (R := ℝ) d w) := by
  classical
  intro e he
  rw [coefficients_monomial]
  by_cases hed : e = d
  · subst e
    have hh : h < d.degree := by simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using he
    exact False.elim ((not_lt_of_ge hd) hh)
  · simp [Ne.symm hed]

theorem affineModeLift_zero_iff_bounded {K W : Type*} [AddCommGroup W] [Module ℝ W]
    (L : VectorPolynomial K ℝ W →ₗ[ℝ] ℝ) (h : ℕ) :
    (∀ P, Homogeneous h P → affineModeLift L P = 0) ↔
      ∀ P, DegreeLE (1 : K → ℕ) h P → L P = 0 := by
  simpa only [affineModeLift, LinearMap.comp_apply, LinearMap.zero_apply] using
    homogeneous_site_factorization_iff h (Empty.elim : Empty → K → ℝ) L
      (0 : (Empty → W) →ₗ[ℝ] ℝ)

theorem coefficientArrayFunctional_eq_zero_iff_trivial {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ) :
    coefficientArrayFunctional U frequency = 0 ↔ affineCoefficientModeTrivial U frequency := by
  rw [coefficientArrayFunctional_eq_zero_iff]
  constructor
  · intro hz j P hP
    by_contra hn
    have hn' : coefficientFunctional
        (fun d a => ((affineLiftFrequency (frequency j) d a : ℤ) : ℝ)) (map (U j).subtype P) ≠ 0 := by
      rwa [← affineModeLift_integerFrequency]
    obtain ⟨d, hd, w, hw⟩ := exists_restricted_coefficient_nonzero (U j)
      (affineLiftFrequency (frequency j)) ⟨P, hP, hn'⟩
    exact hw (hz ⟨j, ⟨d.some, (some_degree_le d).trans hd.le⟩⟩ w)
  · intro hz s w
    let L := (coefficientFunctional (fun d a => (frequency s.1 d a : ℝ))).comp (map (U s.1).subtype)
    have hlift : ∀ P, Homogeneous (s.1.val + 1) P → affineModeLift L P = 0 := by
      simpa only [L, affineModeLift_comp_map, LinearMap.comp_apply] using hz s.1
    have he := (affineModeLift_zero_iff_bounded L (s.1.val + 1)).mp hlift
      (monomial s.2.val w) (degreeLE_monomial_of_degree_le s.2.property w)
    simpa only [L, LinearMap.comp_apply, map_monomial, Submodule.subtype_apply,
      coefficientFunctional_monomial] using he

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

theorem sum_bounded_monomial_coefficients {K W : Type*} [Fintype K]
    [AddCommGroup W] [Module ℝ W] {h : ℕ}
    (p : VectorPolynomial K ℝ W) (hp : DegreeLE (1 : K → ℕ) h p) :
    (∑ d : BoundedCoefficientExponent K h, monomial d.val (coefficients p d.val)) = p := by
  apply coefficients.injective
  ext e
  simp only [map_sum, Finsupp.finsetSum_apply, coefficients_monomial]
  by_cases he : e.degree ≤ h
  · rw [Finset.sum_eq_single (⟨e, he⟩ : BoundedCoefficientExponent K h)]
    · simp
    · intro d _ hd
      have hde : d.val ≠ e := fun h => hd (Subtype.ext h)
      simp [hde]
    · simp
  · have hz : coefficients p e = 0 := hp e (by
      simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using lt_of_not_ge he)
    rw [hz]
    apply Finset.sum_eq_zero
    intro d _
    have hde : d.val ≠ e := fun h => he (h ▸ d.property)
    simp [hde]

theorem coefficientFunctional_bounded_expansion {K J : Type*} [Fintype K] [Fintype J]
    (frequency : (K →₀ ℕ) → J → ℝ) {h : ℕ}
    (p : VectorPolynomial K ℝ (J → ℝ)) (hp : DegreeLE (1 : K → ℕ) h p) :
    coefficientFunctional frequency p =
      ∑ d : BoundedCoefficientExponent K h, ∑ a, frequency d.val a * coefficients p d.val a := by
  conv_lhs => rw [← sum_bounded_monomial_coefficients p hp]
  simp only [map_sum, coefficientFunctional_monomial]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.WeightedCubeGridDensity
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal Classical

noncomputable def gridBlockTailBudget (M j b : ℕ) (Q H : ℕ → ℕ) (ζ : ℕ → ℝ) (m : ℕ) : ℝ :=
  (∑ i ∈ Finset.range m,
    (((Q (i + 1) + 1 : ℝ) * (2 * Q (i + 1) * (H (i + 1) + 1) + 1) *
      (2 * H (i + 1) + 1)) ^ j) * (ζ i) ^ b) + (M : ℝ) ^ j * (ζ m) ^ b

noncomputable def weightedCubeGridApproximation {B : Type*} [Fintype B]
    {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (s : B → Fin (n + 1) → NormalizedScalarCubeSource I)
    (K M : ℕ) [NeZero M] (J : Finset (Finset I)) (shift z : J → ℤ) (S : Finset (J → Fin M)) : ℂ :=
  ((K : ℂ) / M) ^ J.card * ∑ k ∈ S, (∏ b, weightedCubeGridCoefficient (s b) M J k) *
    (rectangularGridCharacter M k shift * star (rectangularGridCharacter M k z))

theorem weightedCubeGridDensity_fourier {B : Type*} [Fintype B] [DecidableEq B]
    {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (s : B → Fin (n + 1) → NormalizedScalarCubeSource I)
    (K M : ℕ) [NeZero M] (J : Finset (Finset I)) (shift z : J → ℤ) :
    (integerGridDensity (weightedCubeIntegerSource s) (weightedCubeIntegerJetSum s J shift) K M z : ℂ) =
      weightedCubeGridApproximation s K M J shift z Finset.univ := by
  rw [integerGridDensity_fourier]
  simp only [weightedCubeGridApproximation, Fintype.card_coe]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [weightedCubeIntegerJetSum_coefficient]
  ring

theorem weightedCubeGridDensity_truncation {B : Type*} [Fintype B] [DecidableEq B]
    {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (s : B → Fin (n + 1) → NormalizedScalarCubeSource I)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U : ℝ}
    (h : ∀ b j, ScalarCubePrimitiveBudget (s b j) A U)
    (ζ : ℕ → ℝ) (m : ℕ) (hζ : ∀ i ≤ m, 0 < ζ i ∧ ζ i ≤ 1)
    (hlen : ∀ i ≤ m, ∀ b j, localizedMajorArcLengthBudget n U (ζ i) ≤ (s b j).length)
    (K M : ℕ) [NeZero M] (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n + 1)
    (Q H : ℕ → ℕ)
    (hQ : ∀ i ≤ m, (localizedMajorArcBudget n U (ζ i) * U ^ (n + 1)) ^ J.card ≤ Q i)
    (hH : ∀ i ≤ m, ∀ b, M * (localizedMajorArcErrorBudget n U (ζ i) /
      ∏ j, ((s b j).length : ℝ)) ≤ H i)
    (shift z : J → ℤ) :
    ‖(integerGridDensity (weightedCubeIntegerSource s) (weightedCubeIntegerJetSum s J shift) K M z : ℂ) -
        weightedCubeGridApproximation s K M J shift z (rationalGridMajorBox J M (Q 0) (H 0))‖ ≤
      ((K : ℝ) / M) ^ J.card * gridBlockTailBudget M J.card (Fintype.card B) Q H ζ m := by
  let ψ k := rectangularGridCharacter M k shift * star (rectangularGridCharacter M k z)
  have hψ k : ‖ψ k‖ ≤ 1 := by
    simp only [ψ, norm_mul, norm_star, rectangularGridCharacter_norm, one_mul, le_refl]
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hb := weightedCubeGridProduct_truncation_le s A hA h ζ m hζ hlen hM J hJ Q H hQ hH ψ hψ
  rw [weightedCubeGridDensity_fourier]
  unfold weightedCubeGridApproximation
  rw [← mul_sub, norm_mul, norm_pow, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem weightedCubeGridDensity_eq_pointMass {B : Type*} [Fintype B] [DecidableEq B]
    {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (s : B → Fin (n + 1) → NormalizedScalarCubeSource I) (K M : ℕ)
    (J : Finset (Finset I)) (shift z : J → ℤ)
    (hM : ∀ S : J, 2 * weightedCubeJetBound s S < (M : ℤ))
    (hz : ∀ S : J, |z S - shift S| ≤ weightedCubeJetBound s S) :
    integerGridDensity (weightedCubeIntegerSource s) (weightedCubeIntegerJetSum s J shift) K M z =
      (K : ℝ) ^ J.card * finiteImageMass (weightedCubeIntegerSource s) (weightedCubeIntegerJetSum s J shift) z := by
  simp only [integerGridDensity, Fintype.card_coe, weightedCubeIntegerGridMass_eq s J shift z M hM hz]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.WeightedModerateIntegerSupport
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

def weightedModerateJetBound {B : Type*} [Fintype B] {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (c : B → NormalizedScalarCubeSource Empty) (s : B → Fin n → NormalizedScalarCubeSource I)
    (offset : B → ℤ) (S : Finset I) : ℤ :=
  ∑ b, (|offset b| + (c b).length) *
    ((2 : ℤ) ^ S.card * ∏ j, ((Fintype.card I + 1 : ℕ) : ℤ) * (s b j).length)

theorem weightedModerateIntegerBlock_bound {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (c : NormalizedScalarCubeSource Empty) (s : Fin n → NormalizedScalarCubeSource I)
    (J : Finset (Finset I)) (offset : ℤ)
    (x : IntegerScalarCubeBox Empty c.length × (∀ j, IntegerScalarCubeBox I (s j).length)) (S : J) :
    |weightedModerateIntegerBlock c s J offset x S| ≤ (|offset| + c.length) *
      ((2 : ℤ) ^ S.val.card * ∏ j, ((Fintype.card I + 1 : ℕ) : ℤ) * (s j).length) := by
  have hc : |offset + (x.1 none : ℤ)| ≤ |offset| + c.length :=
    (abs_add_le _ _).trans (add_le_add le_rfl (integerScalarCubeBox_coordinate_abs x.1 none))
  have hj := integerBooleanBlockJet_bound (fun j r => (x.2 j r : ℤ)) (fun j => (s j).length)
    (fun j r => integerScalarCubeBox_coordinate_abs (x.2 j) r) S.val
  unfold weightedModerateIntegerBlock
  rw [abs_mul]
  exact mul_le_mul hc hj (abs_nonneg _) (by positivity)

theorem weightedModerateIntegerJetSum_bound {B : Type*} [Fintype B]
    {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (c : B → NormalizedScalarCubeSource Empty) (s : B → Fin n → NormalizedScalarCubeSource I)
    (J : Finset (Finset I)) (offset : B → ℤ) (shift : J → ℤ)
    (x : ∀ b, IntegerScalarCubeBox Empty (c b).length × (∀ j, IntegerScalarCubeBox I (s b j).length))
    (S : J) : |weightedModerateIntegerJetSum c s J offset shift x S - shift S| ≤
      weightedModerateJetBound c s offset S := by
  classical
  simp only [weightedModerateIntegerJetSum, Pi.add_apply, Finset.sum_apply, add_sub_cancel_left]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum (fun b _ => weightedModerateIntegerBlock_bound (c b) (s b) J (offset b) (x b) S)

theorem weightedModerateIntegerGridMass_eq {B : Type*} [Fintype B] [DecidableEq B]
    {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (c : B → NormalizedScalarCubeSource Empty) (s : B → Fin n → NormalizedScalarCubeSource I)
    (J : Finset (Finset I)) (offset : B → ℤ) (shift z : J → ℤ) (M : ℕ)
    (hM : ∀ S : J, 2 * weightedModerateJetBound c s offset S < (M : ℤ))
    (hz : ∀ S : J, |z S - shift S| ≤ weightedModerateJetBound c s offset S) :
    integerGridMass (weightedModerateIntegerProductSource c s)
      (weightedModerateIntegerJetSum c s J offset shift) M z =
        finiteImageMass (weightedModerateIntegerProductSource c s)
          (weightedModerateIntegerJetSum c s J offset shift) z := by
  apply integerGridMass_eq_imageMass
  intro x _ S
  have hy := abs_le.mp (weightedModerateIntegerJetSum_bound c s J offset shift x S)
  have hz' := abs_le.mp (hz S)
  have hM' := hM S
  rw [abs_lt]
  constructor <;> omega

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.IntegerSupportTorus
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def integerSupportTorusFactor (H : ℝ) : ℕ := 2 * ⌈H⌉₊ + 1

theorem integerSupportTorusFactor_pos (H : ℝ) : 0 < integerSupportTorusFactor H := by
  unfold integerSupportTorusFactor
  omega

theorem integerSupportTorusFactor_gap (H : ℝ) :
    2 * H < (integerSupportTorusFactor H : ℝ) := by
  have h := Nat.le_ceil H
  simp only [integerSupportTorusFactor, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  linarith

theorem integerSupportTorusFactor_upper {H : ℝ} (hH : 0 ≤ H) :
    (integerSupportTorusFactor H : ℝ) ≤ 2 * H + 3 := by
  have h := Nat.ceil_lt_add_one hH
  simp only [integerSupportTorusFactor, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  linarith

theorem scaled_integer_support_close {J : Type*} (y z center : J → ℤ) {H : ℝ} {K : ℕ}
    (hK : 0 < K) (hy : ∀ j, |(y j : ℝ) - center j| ≤ H * K)
    (hz : ∀ j, |(z j : ℝ) - center j| ≤ H * K) :
    ∀ j, |y j - z j| < (integerSupportTorusFactor H * K : ℕ) := by
  intro j
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hgap := mul_lt_mul_of_pos_right (integerSupportTorusFactor_gap H) hK'
  have ht : |(y j : ℝ) - z j| ≤ 2 * H * K := by
    calc
      _ = |((y j : ℝ) - center j) + (center j - z j)| := by congr 1; ring
      _ ≤ |(y j : ℝ) - center j| + |(center j : ℝ) - z j| := abs_add_le _ _
      _ ≤ H * K + H * K := add_le_add (hy j) (by simpa only [abs_sub_comm] using hz j)
      _ = _ := by ring
  have hlt := ht.trans_lt hgap
  exact_mod_cast hlt

theorem integerGridMass_eq_imageMass_of_scaled_support {X J : Type*}
    [Fintype X] [Fintype J] [DecidableEq J]
    (p : FiniteProbabilityWeights X) (Y : X → J → ℤ) (center z : J → ℤ)
    {H : ℝ} {K : ℕ} (hK : 0 < K)
    (hY : ∀ x, p.weight x ≠ 0 → ∀ j, |(Y x j : ℝ) - center j| ≤ H * K)
    (hz : ∀ j, |(z j : ℝ) - center j| ≤ H * K) :
    integerGridMass p Y (integerSupportTorusFactor H * K) z = finiteImageMass p Y z := by
  apply integerGridMass_eq_imageMass
  intro x hx
  exact scaled_integer_support_close (Y x) z center hK (hY x hx) hz

theorem grid_scale_factor_le_one (R K j : ℕ) (hR : 0 < R) (hK : 0 < K) :
    ((K : ℝ) / (R * K)) ^ j ≤ 1 := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  apply pow_le_one₀ (by positivity)
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.BoundedArrayPolynomial
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

noncomputable def boundedArrayPolynomial {K W : Type*} [Fintype K]
    [AddCommGroup W] [Module ℝ W] (h : ℕ) (x : BoundedCoefficientExponent K h → W) :
    VectorPolynomial K ℝ W := ∑ d, monomial d.val (x d)

theorem boundedArrayPolynomial_degreeLE {K W : Type*} [Fintype K]
    [AddCommGroup W] [Module ℝ W] (h : ℕ) (x : BoundedCoefficientExponent K h → W) :
    DegreeLE (1 : K → ℕ) h (boundedArrayPolynomial h x) := by
  intro e he
  rw [boundedArrayPolynomial, map_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro d _
  exact degreeLE_monomial_of_degree_le d.property (x d) e he

theorem boundedArrayPolynomial_coeff {K W : Type*} [Fintype K]
    [AddCommGroup W] [Module ℝ W] (h : ℕ) (x : BoundedCoefficientExponent K h → W)
    (d : BoundedCoefficientExponent K h) :
    coefficients (boundedArrayPolynomial h x) d.val = x d := by
  simp only [boundedArrayPolynomial, map_sum, Finsupp.finsetSum_apply, coefficients_monomial]
  rw [Finset.sum_eq_single d]
  · simp
  · intro e _ hed
    have he : e.val ≠ d.val := fun h => hed (Subtype.ext h)
    simp [he]
  · simp

theorem boundedArrayPolynomial_reconstruct {K W : Type*} [Fintype K]
    [AddCommGroup W] [Module ℝ W] {h : ℕ} (p : VectorPolynomial K ℝ W)
    (hp : DegreeLE (1 : K → ℕ) h p) :
    boundedArrayPolynomial h (fun d => coefficients p d.val) = p :=
  sum_bounded_monomial_coefficients p hp

theorem coefficientFunctional_boundedArrayPolynomial {K J : Type*} [Fintype K] [Fintype J]
    (U : Submodule ℝ (J → ℝ)) (h : ℕ) (frequency : (K →₀ ℕ) → J → ℝ)
    (x : BoundedCoefficientExponent K h → U) :
    coefficientFunctional frequency (map U.subtype (boundedArrayPolynomial h x)) =
      subspaceArrayFunctional U (fun d a => frequency d.val a) x := by
  simp only [boundedArrayPolynomial, map_sum, map_monomial, coefficientFunctional_monomial]
  rfl

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.WeightedUniformSpectrumTail
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal Classical

theorem weightedCubeGridCoefficient_mem_polynomial {n : ℕ} {I : Type*}
    [Fintype I] [DecidableEq I] (s : Fin (n + 1) → NormalizedScalarCubeSource I)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U V ζ : ℝ}
    (h : ∀ j, ScalarCubePrimitiveBudget (s j) A U) (hV : 0 ≤ V)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hlen : ∀ j, majorArcLengthConstant n U / ζ ^ majorArcLengthExponent n ≤ (s j).length)
    {M : ℕ} (hM : 0 < M) (hscale : (M : ℝ) / ∏ j, ((s j).length : ℝ) ≤ V)
    (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n + 1)
    (k : J → Fin M) (hk : ζ ≤ ‖weightedCubeGridCoefficient s M J k‖) :
    k ∈ polynomialGridCover J M (majorArcCoverConstant n J.card U V)
      (majorArcCoverExponent n J.card) ζ := by
  have hU := (h 0).one_le
  apply weightedCubeGridCoefficient_mem_major s A hA h hζ hζ1
    (fun j => (localizedMajorArcLengthBudget_le_power n hU hζ hζ1).trans (hlen j)) hM J hJ
  · exact (majorArc_denominator_le_cover n J.card hU hV hζ hζ1).trans (Nat.le_ceil _)
  · exact (majorArc_scaled_error_le_cover n J.card hU hV hζ hζ1 hscale).trans (Nat.le_ceil _)
  · exact hk

theorem weightedCubeGridCoefficient_minor_polynomial {n : ℕ} {I : Type*}
    [Fintype I] [DecidableEq I] (s : Fin (n + 1) → NormalizedScalarCubeSource I)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U V ζ : ℝ}
    (h : ∀ j, ScalarCubePrimitiveBudget (s j) A U) (hV : 0 ≤ V)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hlen : ∀ j, majorArcLengthConstant n U / ζ ^ majorArcLengthExponent n ≤ (s j).length)
    {M : ℕ} (hM : 0 < M) (hscale : (M : ℝ) / ∏ j, ((s j).length : ℝ) ≤ V)
    (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n + 1)
    (k : J → Fin M) (hk : k ∉ polynomialGridCover J M (majorArcCoverConstant n J.card U V)
      (majorArcCoverExponent n J.card) ζ) : ‖weightedCubeGridCoefficient s M J k‖ ≤ ζ := by
  exact le_of_lt (lt_of_not_ge (fun hh => hk
    (weightedCubeGridCoefficient_mem_polynomial s A hA h hV hζ hζ1 hlen hM hscale J hJ k hh)))

theorem weightedModerateGridCoefficient_mem_polynomial {n : ℕ} {I : Type*}
    [Fintype I] [DecidableEq I] (c : NormalizedScalarCubeSource Empty)
    (s : Fin n → NormalizedScalarCubeSource I)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U V ζ : ℝ}
    (hc : ScalarCubePrimitiveBudget c A U) (h : ∀ j, ScalarCubePrimitiveBudget (s j) A U)
    (hV : 0 ≤ V) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hclen : majorArcLengthConstant n U / ζ ^ majorArcLengthExponent n ≤ c.length)
    (hlen : ∀ j, majorArcLengthConstant n U / ζ ^ majorArcLengthExponent n ≤ (s j).length)
    (shift : ℝ) {M : ℕ} (hM : 0 < M)
    (hscale : (M : ℝ) / (((c.modulus none : ℝ) * c.length) * ∏ j, ((s j).length : ℝ)) ≤ V)
    (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n)
    (k : J → Fin M) (hk : ζ ≤ ‖weightedModerateGridCoefficient c s shift M J k‖) :
    k ∈ polynomialGridCover J M (majorArcCoverConstant n J.card U V)
      (majorArcCoverExponent n J.card) ζ := by
  have hU := hc.one_le
  have hU0 : 0 ≤ U := le_trans (by norm_num) hU
  have hm : (c.modulus none : ℝ) ≤ U :=
    (by exact_mod_cast c.modulus_le none : (c.modulus none : ℝ) ≤ c.modulusBound).trans hc.modulus_le
  have hq := (localizedMajorArcBudget_pos n hU hζ).le
  have hd : (localizedMajorArcBudget n U ζ * ((c.modulus none : ℝ) * U ^ n)) ^ J.card ≤
      (localizedMajorArcBudget n U ζ * U ^ (n + 1)) ^ J.card := by
    apply pow_le_pow_left₀ (by positivity)
    apply mul_le_mul_of_nonneg_left _ hq
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right hm (pow_nonneg hU0 n)
  apply weightedModerateGridCoefficient_mem_major c s A hA hc h hζ hζ1
    ((localizedMajorArcLengthBudget_le_power n hU hζ hζ1).trans hclen)
    (fun j => (localizedMajorArcLengthBudget_le_power n hU hζ hζ1).trans (hlen j)) shift hM J hJ
  · exact (hd.trans (majorArc_denominator_le_cover n J.card hU hV hζ hζ1)).trans (Nat.le_ceil _)
  · exact (majorArc_scaled_error_le_cover n J.card hU hV hζ hζ1 hscale).trans (Nat.le_ceil _)
  · exact hk

theorem weightedModerateGridCoefficient_minor_polynomial {n : ℕ} {I : Type*}
    [Fintype I] [DecidableEq I] (c : NormalizedScalarCubeSource Empty)
    (s : Fin n → NormalizedScalarCubeSource I)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U V ζ : ℝ}
    (hc : ScalarCubePrimitiveBudget c A U) (h : ∀ j, ScalarCubePrimitiveBudget (s j) A U)
    (hV : 0 ≤ V) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hclen : majorArcLengthConstant n U / ζ ^ majorArcLengthExponent n ≤ c.length)
    (hlen : ∀ j, majorArcLengthConstant n U / ζ ^ majorArcLengthExponent n ≤ (s j).length)
    (shift : ℝ) {M : ℕ} (hM : 0 < M)
    (hscale : (M : ℝ) / (((c.modulus none : ℝ) * c.length) * ∏ j, ((s j).length : ℝ)) ≤ V)
    (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n)
    (k : J → Fin M) (hk : k ∉ polynomialGridCover J M (majorArcCoverConstant n J.card U V)
      (majorArcCoverExponent n J.card) ζ) : ‖weightedModerateGridCoefficient c s shift M J k‖ ≤ ζ := by
  exact le_of_lt (lt_of_not_ge (fun hh => hk
    (weightedModerateGridCoefficient_mem_polynomial c s A hA hc h hV hζ hζ1
      hclen hlen shift hM hscale J hJ k hh)))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical

theorem weightedCube_uniform_spectrum_tail {B I : Type*} [Fintype B] [Fintype I] [DecidableEq I]
    {n : ℕ} (s : B → Fin (n + 1) → NormalizedScalarCubeSource I)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U V W L ζ ε : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) (hL : 0 ≤ L)
    (h : ∀ b j, ScalarCubePrimitiveBudget (s b j) A U)
    (hlen : ∀ b j, L ≤ (s b j).length)
    (M t : ℕ) (hM : 0 < M) (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n + 1)
    (hB : uniformSpectrumBlockCount n J.card t ≤ Fintype.card B)
    (hsize : (M : ℝ) ^ J.card ≤ W * L ^ t)
    (hscale : ∀ b, (M : ℝ) / ∏ j, ((s b j).length : ℝ) ≤ V)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hε : 0 ≤ ε)
    (haccuracy : uniformBlockSpectrumAccuracyConstant n J.card t U V W * ζ ≤ ε) :
    spectrumTail (uniformBlockSpectrumCover J M n U V L ζ)
      (fun k => ‖∏ b, weightedCubeGridCoefficient (s b) M J k‖) ≤ ε := by
  apply uniformBlockSpectrum_tail M n t (fun b => weightedCubeGridCoefficient (s b) M J)
    hU hV hW hL hζ hζ1 hε (by simpa only [Fintype.card_coe] using hB)
    (by simpa only [Fintype.card_coe] using hsize)
  · intro δ hδ hδ1 hlength b k hk
    exact weightedCubeGridCoefficient_minor_polynomial (s b) A hA (h b) hV hδ hδ1
      (fun j => hlength.trans (hlen b j)) hM (hscale b) J hJ k
      (by simpa only [Fintype.card_coe] using hk)
  · simpa only [Fintype.card_coe] using haccuracy

theorem weightedModerate_uniform_spectrum_tail {B I : Type*} [Fintype B] [Fintype I] [DecidableEq I]
    {n : ℕ} (c : B → NormalizedScalarCubeSource Empty)
    (s : B → Fin n → NormalizedScalarCubeSource I) (shift : B → ℝ)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U V W L ζ ε : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) (hL : 0 ≤ L)
    (hc : ∀ b, ScalarCubePrimitiveBudget (c b) A U)
    (h : ∀ b j, ScalarCubePrimitiveBudget (s b j) A U)
    (hclen : ∀ b, L ≤ (c b).length) (hlen : ∀ b j, L ≤ (s b j).length)
    (M t : ℕ) (hM : 0 < M) (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n)
    (hB : uniformSpectrumBlockCount n J.card t ≤ Fintype.card B)
    (hsize : (M : ℝ) ^ J.card ≤ W * L ^ t)
    (hscale : ∀ b, (M : ℝ) / ((((c b).modulus none : ℝ) * (c b).length) *
      ∏ j, ((s b j).length : ℝ)) ≤ V)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hε : 0 ≤ ε)
    (haccuracy : uniformBlockSpectrumAccuracyConstant n J.card t U V W * ζ ≤ ε) :
    spectrumTail (uniformBlockSpectrumCover J M n U V L ζ)
      (fun k => ‖∏ b, weightedModerateGridCoefficient (c b) (s b) (shift b) M J k‖) ≤ ε := by
  apply uniformBlockSpectrum_tail M n t
    (fun b => weightedModerateGridCoefficient (c b) (s b) (shift b) M J)
    hU hV hW hL hζ hζ1 hε (by simpa only [Fintype.card_coe] using hB)
    (by simpa only [Fintype.card_coe] using hsize)
  · intro δ hδ hδ1 hlength b k hk
    exact weightedModerateGridCoefficient_minor_polynomial (c b) (s b) A hA (hc b) (h b)
      hV hδ hδ1 (hlength.trans (hclen b)) (fun j => hlength.trans (hlen b j)) (shift b)
      hM (hscale b) J hJ k (by simpa only [Fintype.card_coe] using hk)
  · simpa only [Fintype.card_coe] using haccuracy

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.WeightedModerateProductFourierTail
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal Classical

theorem weightedModerateGridProduct_truncation_le {B : Type*} [Fintype B]
    {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (c : B → NormalizedScalarCubeSource Empty) (s : B → Fin n → NormalizedScalarCubeSource I)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U : ℝ}
    (hc : ∀ b, ScalarCubePrimitiveBudget (c b) A U)
    (h : ∀ b j, ScalarCubePrimitiveBudget (s b j) A U)
    (ζ : ℕ → ℝ) (m : ℕ) (hζ : ∀ i ≤ m, 0 < ζ i ∧ ζ i ≤ 1)
    (hclen : ∀ i ≤ m, ∀ b, localizedMajorArcLengthBudget n U (ζ i) ≤ (c b).length)
    (hlen : ∀ i ≤ m, ∀ b j, localizedMajorArcLengthBudget n U (ζ i) ≤ (s b j).length)
    {M : ℕ} (hM : 0 < M) (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n)
    (offset : B → ℝ) (Q H : ℕ → ℕ)
    (hQ : ∀ i ≤ m, ∀ b, (localizedMajorArcBudget n U (ζ i) * ((c b).modulus none * U ^ n)) ^ J.card ≤ Q i)
    (hH : ∀ i ≤ m, ∀ b, M * (localizedMajorArcErrorBudget n U (ζ i) /
      (((c b).modulus none * (c b).length : ℝ) * ∏ j, ((s b j).length : ℝ))) ≤ H i)
    (ψ : (J → Fin M) → ℂ) (hψ : ∀ k, ‖ψ k‖ ≤ 1) :
    ‖(∑ k, (∏ b, weightedModerateGridCoefficient (c b) (s b) (offset b) M J k) * ψ k) -
        ∑ k ∈ rationalGridMajorBox J M (Q 0) (H 0),
          (∏ b, weightedModerateGridCoefficient (c b) (s b) (offset b) M J k) * ψ k‖ ≤
      gridBlockTailBudget M J.card (Fintype.card B) Q H ζ m := by
  let S i := rationalGridMajorBox J M (Q i) (H i)
  have hsmall : ∀ i ≤ m, ∀ b k, k ∉ S i →
      ‖weightedModerateGridCoefficient (c b) (s b) (offset b) M J k‖ ≤ ζ i := by
    intro i hi b k hk
    by_contra hnot
    exact hk (weightedModerateGridCoefficient_mem_major (c b) (s b) A hA (hc b) (h b)
      (hζ i hi).1 (hζ i hi).2 (hclen i hi b) (hlen i hi b) (offset b) hM J hJ
      (hQ i hi b) (hH i hi b) k (le_of_lt (lt_of_not_ge hnot)))
  have ht := product_spectrum_truncation_levels
    (fun b k => weightedModerateGridCoefficient (c b) (s b) (offset b) M J k) ψ hψ S ζ m
      (fun i hi => (hζ i hi).1.le) hsmall
  apply ht.trans
  apply add_le_add
  · apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_right
    · simpa only [Fintype.card_coe] using rationalGridMajorBox_card J M (Q (i + 1)) (H (i + 1))
    · exact pow_nonneg (hζ i (by have := Finset.mem_range.mp hi; omega)).1.le _
  · exact le_of_eq (by simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Nat.cast_pow])

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.WeightedBlockSupportScale
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def blockJetScaleBound (q h b : ℕ) (A : ℝ) : ℝ :=
  b * 2 ^ h * ((q + 1 : ℕ) : ℝ) ^ h * A

theorem blockJetScaleBound_nonneg (q h b : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    0 ≤ blockJetScaleBound q h b A := by unfold blockJetScaleBound; positivity

theorem weightedCubeJetBound_le_scale {B I : Type*} [Fintype B] [Fintype I] [DecidableEq I]
    {n : ℕ} (s : B → Fin (n + 1) → NormalizedScalarCubeSource I)
    {A K : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hvol : ∀ b, (∏ j, ((s b j).length : ℝ)) ≤ A * K)
    (S : Finset I) (hS : S.card ≤ n + 1) :
    (weightedCubeJetBound s S : ℝ) ≤ blockJetScaleBound (Fintype.card I) (n + 1) (Fintype.card B) A * K := by
  classical
  simp only [weightedCubeJetBound, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    Int.cast_prod, Int.cast_natCast, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  calc
    _ ≤ ∑ _b : B, (2 : ℝ) ^ (n + 1) * ((Fintype.card I + 1 : ℕ) : ℝ) ^ (n + 1) * (A * K) := by
      apply Finset.sum_le_sum
      intro b _
      calc
        _ ≤ (2 : ℝ) ^ S.card * (((Fintype.card I + 1 : ℕ) : ℝ) ^ (n + 1) * (A * K)) := by
          gcongr
          exact hvol b
        _ ≤ _ := by
          have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hS
          have hh := mul_le_mul_of_nonneg_right hp
            (show 0 ≤ ((Fintype.card I + 1 : ℕ) : ℝ) ^ (n + 1) * (A * K) by positivity)
          nlinarith only [hh]
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, blockJetScaleBound]; ring

theorem weightedModerateJetBound_le_scale {B I : Type*} [Fintype B] [Fintype I] [DecidableEq I]
    {n : ℕ} (c : B → NormalizedScalarCubeSource Empty)
    (s : B → Fin n → NormalizedScalarCubeSource I) (offset : B → ℤ)
    {A K : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hvol : ∀ b, (|(offset b : ℝ)| + (c b).length) * (∏ j, ((s b j).length : ℝ)) ≤ A * K)
    (S : Finset I) (hS : S.card ≤ n) :
    (weightedModerateJetBound c s offset S : ℝ) ≤
      blockJetScaleBound (Fintype.card I) n (Fintype.card B) A * K := by
  classical
  simp only [weightedModerateJetBound, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    Int.cast_prod, Int.cast_natCast, Int.cast_add, Int.cast_abs, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc
    _ = ∑ b : B, (2 : ℝ) ^ S.card * ((Fintype.card I + 1 : ℕ) : ℝ) ^ n *
        ((|(offset b : ℝ)| + (c b).length) * (∏ j, ((s b j).length : ℝ))) := by
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ ≤ ∑ _b : B, (2 : ℝ) ^ n * ((Fintype.card I + 1 : ℕ) : ℝ) ^ n * (A * K) := by
      apply Finset.sum_le_sum
      intro b _
      calc
        _ ≤ (2 : ℝ) ^ S.card * ((Fintype.card I + 1 : ℕ) : ℝ) ^ n * (A * K) := by
          exact mul_le_mul_of_nonneg_left (hvol b) (by positivity)
        _ ≤ _ := by
          have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hS
          have hh := mul_le_mul_of_nonneg_right hp
            (show 0 ≤ ((Fintype.card I + 1 : ℕ) : ℝ) ^ n * (A * K) by positivity)
          nlinarith only [hh]
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, blockJetScaleBound]; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.SchmidtHyperplaneTransfer
noncomputable section
namespace OAI

section

namespace Erdos3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem monomial_smul_sub_mem_lattice (Λ : Submodule ℤ E) {x y : E}
    (hxy : x - y ∈ Λ) (n : ℤ) (k : ℕ) :
    (n : ℝ) ^ k • x - (n : ℝ) ^ k • y ∈ Λ := by
  rw [← smul_sub, ← Int.cast_pow, Int.cast_smul_eq_zsmul]
  exact Λ.smul_mem (n ^ k) hxy

theorem exists_schmidt_hyperplane_transfer (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    (ξ : E) (hξ : ξ ≠ 0) (w : E) (hwΛ : w ∈ Λ) (hw : inner ℝ ξ w = 1)
    (α : E) {N k : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hεone : ε ≤ 1)
    (hsmall : (N : ℝ) ^ k *
      (CircleFourier.integerDistance ((inner ℝ ξ α : ℝ) : CircleFourier.Circle) / ‖ξ‖) ≤ ε) :
    ∃ β : (normalFunctional ξ).ker, ∀ n : ℤ, |n| ≤ (N : ℤ) →
      Real.exp (-4 * Real.pi) *
          latticeGaussianMass (latticeHyperplane Λ (normalFunctional ξ)) ((1 + ε) ^ 2)
            ((n : ℝ) ^ k • β) ≤
        latticeGaussianMass Λ 1 ((n : ℝ) ^ k • α) := by
  obtain ⟨γ, β, hγβ, herror⟩ := exists_corrected_hyperplane_representative Λ ξ hξ w hwΛ hw α
  have hclose : (N : ℝ) ^ k * ‖α - γ‖ ≤ ε := by
    rw [norm_sub_rev, herror]
    exact hsmall
  refine ⟨β, ?_⟩
  intro n hn
  have htransfer := latticeGaussianMass_hyperplane_translate_le Λ (normalFunctional ξ)
    (t := (1 + ε) ^ 2)
    (sq_pos_of_pos (by linarith)) ((n : ℝ) ^ k • γ) ((n : ℝ) ^ k • β)
    (monomial_smul_sub_mem_lattice Λ hγβ n k)
  exact (mul_le_mul_of_nonneg_left htransfer (Real.exp_pos _).le).trans
    (latticeGaussianMass_orbit_stability Λ α γ hε hεone hclose n hn)

theorem exists_schmidt_hyperplane_transfer_at_temperature (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    (ξ : E) (hξ : ξ ≠ 0) (w : E) (hwΛ : w ∈ Λ) (hw : inner ℝ ξ w = 1)
    (α : E) {N k : ℕ} {t ε : ℝ} (ht : 0 < t) (hε : 0 ≤ ε) (hεone : ε ≤ 1)
    (hsmall : Real.sqrt t * ((N : ℝ) ^ k *
      (CircleFourier.integerDistance ((inner ℝ ξ α : ℝ) : CircleFourier.Circle) / ‖ξ‖)) ≤ ε) :
    ∃ β : (normalFunctional ξ).ker, ∀ n : ℤ, |n| ≤ (N : ℤ) →
      Real.exp (-4 * Real.pi) *
          latticeGaussianMass (latticeHyperplane Λ (normalFunctional ξ)) (t * (1 + ε) ^ 2)
            ((n : ℝ) ^ k • β) ≤
        latticeGaussianMass Λ t ((n : ℝ) ^ k • α) := by
  obtain ⟨γ, β, hγβ, herror⟩ := exists_corrected_hyperplane_representative Λ ξ hξ w hwΛ hw α
  have hclose : Real.sqrt t * ((N : ℝ) ^ k * ‖α - γ‖) ≤ ε := by
    rw [norm_sub_rev, herror]
    exact hsmall
  refine ⟨β, ?_⟩
  intro n hn
  have htransfer := latticeGaussianMass_hyperplane_translate_le Λ (normalFunctional ξ)
    (t := t * (1 + ε) ^ 2)
    (mul_pos ht (sq_pos_of_pos (by linarith))) ((n : ℝ) ^ k • γ) ((n : ℝ) ^ k • β)
    (monomial_smul_sub_mem_lattice Λ hγβ n k)
  exact (mul_le_mul_of_nonneg_left htransfer (Real.exp_pos _).le).trans
    (latticeGaussianMass_temperature_orbit_stability Λ α γ ht hε hεone hclose n hn)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.CommonCoveredSiteCharacter
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

def subspaceArrayIntegerLattice (I : Type*) {J : Type*} (U : Submodule ℝ (J → ℝ)) :
    AddSubgroup (I → U) where
  carrier := {x | ∀ i a, ∃ n : ℤ, (x i).val a = n}
  zero_mem' i a := ⟨0, by simp⟩
  add_mem' := by
    intro x y hx hy i a
    obtain ⟨n, hn⟩ := hx i a
    obtain ⟨m, hm⟩ := hy i a
    refine ⟨n + m, ?_⟩
    change (x i).val a + (y i).val a = ((n + m : ℤ) : ℝ)
    rw [hn, hm, Int.cast_add]
  neg_mem' := by
    intro x hx i a
    obtain ⟨n, hn⟩ := hx i a
    refine ⟨-n, ?_⟩
    change -(x i).val a = ((-n : ℤ) : ℝ)
    rw [hn, Int.cast_neg]

abbrev SubspaceArrayTorus (I : Type*) {J : Type*} (U : Submodule ℝ (J → ℝ)) :=
  (I → U) ⧸ subspaceArrayIntegerLattice I U

theorem subspaceArrayFunctional_integral {I J : Type*} [Fintype I] [Fintype J]
    (U : Submodule ℝ (J → ℝ)) (frequency : Matrix I J ℤ)
    (x : I → U) (hx : x ∈ subspaceArrayIntegerLattice I U) :
    ∃ n : ℤ, subspaceArrayFunctional U (fun i a => (frequency i a : ℝ)) x = n := by
  change ∀ i a, ∃ n : ℤ, (x i).val a = n at hx
  choose z hz using hx
  refine ⟨∑ i, ∑ a, frequency i a * z i a, ?_⟩
  change (∑ i, ∑ a, (frequency i a : ℝ) * (x i).val a) = _
  simp only [hz, Int.cast_sum, Int.cast_mul]

noncomputable def subspaceArrayCharacter {I J : Type*} [Fintype I] [Fintype J]
    (U : Submodule ℝ (J → ℝ)) (frequency : Matrix I J ℤ) : SubspaceArrayTorus I U → ℂ :=
  quotientLinearCharacter (subspaceArrayIntegerLattice I U)
    (subspaceArrayFunctional U (fun i a => (frequency i a : ℝ)))
    (subspaceArrayFunctional_integral U frequency)

theorem subspaceArrayCharacter_mk {I J : Type*} [Fintype I] [Fintype J]
    (U : Submodule ℝ (J → ℝ)) (frequency : Matrix I J ℤ) (x : I → U) :
    subspaceArrayCharacter U frequency (QuotientAddGroup.mk' (subspaceArrayIntegerLattice I U) x) =
      CircleFourier.character (subspaceArrayFunctional U (fun i a => (frequency i a : ℝ)) x : CircleFourier.Circle) := rfl

theorem subspaceArrayCharacter_norm {I J : Type*} [Fintype I] [Fintype J]
    (U : Submodule ℝ (J → ℝ)) (frequency : Matrix I J ℤ) (x : SubspaceArrayTorus I U) :
    ‖subspaceArrayCharacter U frequency x‖ = 1 := quotientLinearCharacter_norm _ _ _ x

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem subspaceArrayFunctional_mul_frequency {S J : Type*} [Fintype S] [Fintype J]
    (U : Submodule ℝ (J → ℝ)) (b : Matrix S J ℤ) (r : ℕ) (x : S → U) :
    subspaceArrayFunctional U (fun s a => (((r : ℤ) * b s a : ℤ) : ℝ)) x =
      (r : ℝ) * subspaceArrayFunctional U (fun s a => (b s a : ℝ)) x := by
  change (∑ s, ∑ a, (((r : ℤ) * b s a : ℤ) : ℝ) * (x s).val a) =
    (r : ℝ) * (∑ s, ∑ a, (b s a : ℝ) * (x s).val a)
  simp only [Int.cast_mul, Int.cast_natCast, Finset.mul_sum, mul_assoc]

theorem subspaceArrayCharacter_period_multiple {S J : Type*} [Fintype S] [Fintype J]
    (U : Submodule ℝ (J → ℝ)) (b : Matrix S J ℤ)
    (q r : ℕ) (hq : 0 < q) (hr : 0 < r) (x : S → U) :
    subspaceArrayCharacter U (fun s a => (r : ℤ) * b s a)
      (QuotientAddGroup.mk' (subspaceArrayIntegerLattice S U) (((q * r : ℕ) : ℝ)⁻¹ • x)) =
    subspaceArrayCharacter U b
      (QuotientAddGroup.mk' (subspaceArrayIntegerLattice S U) ((q : ℝ)⁻¹ • x)) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  change CircleFourier.character
      (subspaceArrayFunctional U (fun s a => (((r : ℤ) * b s a : ℤ) : ℝ))
        (((q * r : ℕ) : ℝ)⁻¹ • x) : CircleFourier.Circle) =
    CircleFourier.character
      (subspaceArrayFunctional U (fun s a => (b s a : ℝ)) ((q : ℝ)⁻¹ • x) : CircleFourier.Circle)
  apply congrArg (fun y : ℝ => CircleFourier.character (y : CircleFourier.Circle))
  have he : (r : ℝ) * ((q * r : ℕ) : ℝ)⁻¹ = (q : ℝ)⁻¹ := by
    push_cast
    field_simp
  calc
    _ = (r : ℝ) * subspaceArrayFunctional U (fun s a => (b s a : ℝ)) (((q * r : ℕ) : ℝ)⁻¹ • x) :=
      subspaceArrayFunctional_mul_frequency U b r _
    _ = _ := by rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, he]

end Erdos3

end

section

namespace Erdos3

def arrayCoordinateLinear {I J : Type*} (U : Submodule ℝ (J → ℝ)) (i : I) :
    (I → U) →ₗ[ℝ] (Unit → U) where
  toFun x _ := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def arrayCoordinateTorus {I J : Type*} (U : Submodule ℝ (J → ℝ)) :
    SubspaceArrayTorus I U →+ (I → SubspaceArrayTorus Unit U) :=
  AddMonoidHom.pi (fun i => QuotientAddGroup.map (subspaceArrayIntegerLattice I U)
    (subspaceArrayIntegerLattice Unit U) (arrayCoordinateLinear U i).toAddMonoidHom
    (fun _x hx _ a => hx i a))

theorem arrayCoordinateTorus_mk {I J : Type*} (U : Submodule ℝ (J → ℝ)) (x : I → U) (i : I) :
    arrayCoordinateTorus U (QuotientAddGroup.mk' (subspaceArrayIntegerLattice I U) x) i =
      QuotientAddGroup.mk' (subspaceArrayIntegerLattice Unit U) (fun _ => x i) := rfl

theorem arrayCoordinateTorus_bijective {I J : Type*} (U : Submodule ℝ (J → ℝ)) :
    Function.Bijective (arrayCoordinateTorus (I := I) U) := by
  constructor
  · intro x y h
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective (subspaceArrayIntegerLattice I U) x
    obtain ⟨w, rfl⟩ := QuotientAddGroup.mk'_surjective (subspaceArrayIntegerLattice I U) y
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    intro i a
    exact (QuotientAddGroup.eq_iff_sub_mem.mp (congrFun h i)) () a
  · intro y
    choose v hv using fun i => QuotientAddGroup.mk'_surjective (subspaceArrayIntegerLattice Unit U) (y i)
    refine ⟨QuotientAddGroup.mk' (subspaceArrayIntegerLattice I U) (fun i => v i ()), ?_⟩
    funext i
    rw [arrayCoordinateTorus_mk]
    have he : (fun _ : Unit => v i ()) = v i := funext (fun u => by cases u; rfl)
    rw [he, hv i]

noncomputable def arrayCoordinateEquiv {I J : Type*} (U : Submodule ℝ (J → ℝ)) :
    SubspaceArrayTorus I U ≃+ (I → SubspaceArrayTorus Unit U) :=
  AddEquiv.ofBijective (arrayCoordinateTorus U) (arrayCoordinateTorus_bijective U)

theorem arrayCoordinateEquiv_continuous {I J : Type*} [Fintype I] [Fintype J]
    (U : Submodule ℝ (J → ℝ)) : Continuous (arrayCoordinateEquiv (I := I) U) := by
  apply continuous_pi
  intro i
  apply (QuotientAddGroup.isQuotientMap_mk (subspaceArrayIntegerLattice I U)).continuous_iff.mpr
  exact QuotientAddGroup.continuous_mk.comp (arrayCoordinateLinear U i).continuous_of_finiteDimensional

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem integerMatrix_preserves_array_lattice {I S J : Type*} [Fintype I]
    (U : Submodule ℝ (J → ℝ)) (E : Matrix S I ℤ) (x : I → U)
    (hx : x ∈ subspaceArrayIntegerLattice I U) :
    matrixModuleAction (fun s i => (E s i : ℝ)) x ∈ subspaceArrayIntegerLattice S U := by
  classical
  change ∀ i a, ∃ n : ℤ, (x i).val a = n at hx
  choose z hz using hx
  intro s a
  refine ⟨∑ i, E s i * z i a, ?_⟩
  change (∑ i, (E s i : ℝ) • x i).val a = _
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
    smul_eq_mul, hz, Int.cast_sum, Int.cast_mul]

noncomputable def integerMatrixTorusMap {I S J : Type*} [Fintype I]
    (U : Submodule ℝ (J → ℝ)) (E : Matrix S I ℤ) :
    SubspaceArrayTorus I U →+ SubspaceArrayTorus S U :=
  QuotientAddGroup.map (subspaceArrayIntegerLattice I U) (subspaceArrayIntegerLattice S U)
    (matrixModuleAction (fun s i => (E s i : ℝ))).toAddMonoidHom
    (fun x hx => integerMatrix_preserves_array_lattice U E x hx)

theorem integerMatrixTorusMap_mk {I S J : Type*} [Fintype I]
    (U : Submodule ℝ (J → ℝ)) (E : Matrix S I ℤ) (x : I → U) :
    integerMatrixTorusMap U E (QuotientAddGroup.mk' (subspaceArrayIntegerLattice I U) x) =
      QuotientAddGroup.mk' (subspaceArrayIntegerLattice S U)
        (matrixModuleAction (fun s i => (E s i : ℝ)) x) := rfl

end Erdos3

end

section

namespace Erdos3

def unitSubspaceCoordinate {J : Type*} (U : Submodule ℝ (J → ℝ)) (a : J) :
    (Unit → U) →ₗ[ℝ] ℝ where
  toFun x := (x ()).val a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def subspaceAmbientTorus {J : Type*} (U : Submodule ℝ (J → ℝ)) :
    SubspaceArrayTorus Unit U →+ (J → UnitAddCircle) :=
  AddMonoidHom.pi (fun a => quotientLinearPhase (subspaceArrayIntegerLattice Unit U)
    (unitSubspaceCoordinate U a) (fun _x hx => hx () a))

theorem subspaceAmbientTorus_mk {J : Type*} (U : Submodule ℝ (J → ℝ)) (x : Unit → U) (a : J) :
    subspaceAmbientTorus U (QuotientAddGroup.mk' (subspaceArrayIntegerLattice Unit U) x) a =
      ((x ()).val a : UnitAddCircle) := rfl

theorem subspaceAmbientTorus_continuous {J : Type*} [Fintype J] (U : Submodule ℝ (J → ℝ)) :
    Continuous (subspaceAmbientTorus U) := by
  apply continuous_pi
  intro a
  apply (QuotientAddGroup.isQuotientMap_mk (subspaceArrayIntegerLattice Unit U)).continuous_iff.mpr
  exact (AddCircle.continuous_mk' (1 : ℝ)).comp
    (unitSubspaceCoordinate U a).continuous_of_finiteDimensional

end Erdos3

end

section

namespace Erdos3

theorem subspaceArrayCharacter_cover_factorization {I S J : Type*}
    [Fintype I] [Fintype S] [Fintype J]
    (U : Submodule ℝ (J → ℝ)) (E : Matrix S I ℤ) (q : ℕ) (hq : 0 < q)
    (frequency : Matrix I J ℤ) (b : Matrix S J ℤ)
    (hfactor : ∀ x : I → U, subspaceArrayFunctional U (fun i a => (frequency i a : ℝ)) x =
      subspaceArrayFunctional U (fun s a => (b s a : ℝ))
        (matrixModuleAction (fun s i => (E s i : ℝ)) ((q : ℝ)⁻¹ • x)))
    (x : SubspaceArrayTorus I U) :
    subspaceArrayCharacter U frequency (quotientIntegerCover (subspaceArrayIntegerLattice I U) q x) =
      subspaceArrayCharacter U b (integerMatrixTorusMap U E x) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective (subspaceArrayIntegerLattice I U) x
  rw [quotientIntegerCover_mk, integerMatrixTorusMap_mk, subspaceArrayCharacter_mk, subspaceArrayCharacter_mk]
  have he := hfactor ((q : ℝ) • v)
  simp only [smul_smul, inv_mul_cancel₀ hq0, one_smul] at he
  rw [he]

end Erdos3

end

section

namespace Erdos3

variable {D : Type*} [Fintype D] (U : Submodule ℝ (D → ℝ))

noncomputable def euclideanSubspace : Submodule ℝ (EuclideanSpace ℝ D) :=
  U.comap (PiLp.continuousLinearEquiv 2 ℝ (fun _ : D => ℝ)).toLinearMap

noncomputable def euclideanSubspaceArrayEquiv : euclideanSubspace U ≃L[ℝ] (Unit → U) where
  toFun x _ := ⟨WithLp.ofLp x.val, x.property⟩
  invFun x := ⟨WithLp.toLp 2 (x ()).val, (x ()).property⟩
  left_inv _ := rfl
  right_inv x := by funext u; cases u; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := by
    apply continuous_pi
    intro u
    exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : D => ℝ)).continuous.comp
      continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : D => ℝ)).symm.continuous.comp
      (continuous_subtype_val.comp (continuous_apply ()))).subtype_mk _

omit [Fintype D] in
theorem euclideanSubspaceArrayEquiv_apply (x : euclideanSubspace U) (u : Unit) (i : D) :
    (euclideanSubspaceArrayEquiv U x u).val i = x.val i := rfl

theorem euclideanSubspaceArrayEquiv_mem_lattice (x : euclideanSubspace U) :
    euclideanSubspaceArrayEquiv U x ∈ subspaceArrayIntegerLattice Unit U ↔
      x ∈ latticeSection (standardEuclideanLattice D) (euclideanSubspace U) := by
  change (∀ u i, ∃ n : ℤ, x.val i = n) ↔ x.val ∈ standardEuclideanLattice D
  rw [mem_standardEuclideanLattice]
  constructor
  · intro h i
    obtain ⟨n, hn⟩ := h () i
    exact ⟨n, hn.symm⟩
  · intro h u i
    obtain ⟨n, hn⟩ := h i
    exact ⟨n, hn.symm⟩

theorem euclideanSubspaceArrayEquiv_map_lattice :
    (latticeSection (standardEuclideanLattice D) (euclideanSubspace U)).toAddSubgroup.map
      (euclideanSubspaceArrayEquiv U).toLinearEquiv.toAddEquiv.toAddMonoidHom =
        subspaceArrayIntegerLattice Unit U := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (euclideanSubspaceArrayEquiv_mem_lattice U x).mpr hx
  · intro hy
    refine ⟨(euclideanSubspaceArrayEquiv U).symm y, ?_,
      (euclideanSubspaceArrayEquiv U).apply_symm_apply y⟩
    exact (euclideanSubspaceArrayEquiv_mem_lattice U _).mp (by simpa using hy)

noncomputable def euclideanSubspaceTorusEquiv :
    (euclideanSubspace U ⧸
      (latticeSection (standardEuclideanLattice D) (euclideanSubspace U)).toAddSubgroup) ≃+
        SubspaceArrayTorus Unit U :=
  QuotientAddGroup.congr _ _ (euclideanSubspaceArrayEquiv U).toLinearEquiv.toAddEquiv
    (euclideanSubspaceArrayEquiv_map_lattice U)

instance euclideanSubspaceLattice_discrete :
    DiscreteTopology (latticeSection (standardEuclideanLattice D) (euclideanSubspace U)).toAddSubgroup :=
  latticeSection_discrete (standardEuclideanLattice D) (euclideanSubspace U)

instance euclideanSubspaceLattice_closed :
    IsClosed ((latticeSection (standardEuclideanLattice D) (euclideanSubspace U)).toAddSubgroup :
      Set (euclideanSubspace U)) := AddSubgroup.isClosed_of_discreteTopology

theorem euclideanSubspaceTorusEquiv_mk (x : euclideanSubspace U) :
    euclideanSubspaceTorusEquiv U (QuotientAddGroup.mk' _ x) =
      QuotientAddGroup.mk' _ (euclideanSubspaceArrayEquiv U x) := rfl

theorem euclideanSubspaceTorusEquiv_continuous : Continuous (euclideanSubspaceTorusEquiv U) := by
  apply (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
  exact QuotientAddGroup.continuous_mk.comp (euclideanSubspaceArrayEquiv U).continuous

theorem euclideanSubspaceTorusEquiv_symm_continuous :
    Continuous (euclideanSubspaceTorusEquiv U).symm := by
  apply (QuotientAddGroup.isQuotientMap_mk (subspaceArrayIntegerLattice Unit U)).continuous_iff.mpr
  exact QuotientAddGroup.continuous_mk.comp (euclideanSubspaceArrayEquiv U).symm.continuous

noncomputable def euclideanSubspaceTorusHomeomorph :
    (euclideanSubspace U ⧸
      (latticeSection (standardEuclideanLattice D) (euclideanSubspace U)).toAddSubgroup) ≃ₜ
        SubspaceArrayTorus Unit U where
  toEquiv := (euclideanSubspaceTorusEquiv U).toEquiv
  continuous_toFun := euclideanSubspaceTorusEquiv_continuous U
  continuous_invFun := euclideanSubspaceTorusEquiv_symm_continuous U

end Erdos3

end

section

namespace Erdos3

theorem exists_common_covered_site_character :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I S : Type*}
    [Fintype I] [Fintype S] [DecidableEq I] [DecidableEq S]
    (E : Matrix S I ℤ) {H : ℕ} (_hH : 1 ≤ H)
    (_hE : ∀ s i, RationalHeightLE (E s i : ℚ) H)
    {P : ℝ} (_hP : 0 ≤ P) (_hI : (Fintype.card I : ℝ) ≤ P)
    (_hS : (Fintype.card S : ℝ) ≤ P) (_hHP : (H : ℝ) ≤ Real.exp P),
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.exp ((P + A) ^ A) ∧
    ∀ {J : Type*} [Fintype J] (U : Submodule ℝ (J → ℝ)) (frequency : Matrix I J ℤ)
    {C : ℝ} (_hC : 0 ≤ C) (_hCP : C ≤ Real.exp P)
    (_hfrequency : ∀ i a, |(frequency i a : ℝ)| ≤ C)
    (M : (S → U) →ₗ[ℝ] ℝ)
    (_hfactor : ∀ x, subspaceArrayFunctional U (fun i a => (frequency i a : ℝ)) x =
      M (matrixModuleAction (fun s i => (E s i : ℝ)) x)),
    ∃ b : Matrix S J ℤ, (∀ s a, |(b s a : ℝ)| ≤ Real.exp ((P + A) ^ A)) ∧
      ∀ x : SubspaceArrayTorus I U,
        subspaceArrayCharacter U frequency (quotientIntegerCover (subspaceArrayIntegerLattice I U) q x) =
          subspaceArrayCharacter U b (integerMatrixTorusMap U E x) := by
  obtain ⟨A, hA, hdenominator⟩ := exists_common_site_denominator
  refine ⟨A, hA, ?_⟩
  intro I S _ _ _ _ E H hH hE P hP hI hS hHP
  obtain ⟨q, hq, hqP, hrows⟩ := hdenominator (fun s i => (E s i : ℚ)) hH hE hP hI hS hHP
  refine ⟨q, hq, hqP, ?_⟩
  intro J _ U frequency C hC hCP hfrequency M hfactor
  obtain ⟨b, hb, he⟩ := hrows U frequency hC hCP hfrequency M
    (fun x => by simpa only [Rat.cast_intCast] using hfactor x)
  refine ⟨b, hb, ?_⟩
  exact subspaceArrayCharacter_cover_factorization U E q hq frequency b
    (fun x => by simpa only [Rat.cast_intCast] using he x)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.BooleanJetMatrixFactor
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

def boundedSiteMatrix {K S : Type*} (h : ℕ) (site : S → K → ℤ) :
    Matrix S (BoundedCoefficientExponent K h) ℤ :=
  fun s d => d.val.prod (fun k n => site s k ^ n)

theorem siteEvaluation_boundedArrayPolynomial {K S W : Type*} [Fintype K]
    [AddCommGroup W] [Module ℝ W] (h : ℕ) (site : S → K → ℤ)
    (x : BoundedCoefficientExponent K h → W) :
    siteEvaluation (fun s k => (site s k : ℝ)) (boundedArrayPolynomial h x) =
      matrixModuleAction (fun s d => (boundedSiteMatrix h site s d : ℝ)) x := by
  funext s
  change eval (fun k => (site s k : ℝ)) (boundedArrayPolynomial h x) =
    ∑ d : BoundedCoefficientExponent K h, (boundedSiteMatrix h site s d : ℝ) • x d
  simp only [boundedArrayPolynomial, map_sum, eval_monomial,
    boundedSiteMatrix, Finsupp.prod, Int.cast_prod, Int.cast_pow]

theorem siteEvaluation_bounded_coefficients {K S W : Type*} [Fintype K]
    [AddCommGroup W] [Module ℝ W] {h : ℕ} (site : S → K → ℤ)
    (p : VectorPolynomial K ℝ W) (hp : DegreeLE (1 : K → ℕ) h p) :
    siteEvaluation (fun s k => (site s k : ℝ)) p =
      matrixModuleAction (fun s d => (boundedSiteMatrix h site s d : ℝ))
        (fun d => coefficients p d.val) := by
  rw [← boundedArrayPolynomial_reconstruct p hp, siteEvaluation_boundedArrayPolynomial]
  simp only [boundedArrayPolynomial_coeff]

theorem bounded_site_factorization_to_array {K S J : Type*} [Fintype K] [Fintype J]
    (U : Submodule ℝ (J → ℝ)) (h : ℕ) (site : S → K → ℤ)
    (frequency : (K →₀ ℕ) → J → ℝ) (M : (S → U) →ₗ[ℝ] ℝ)
    (hf : ∀ p : VectorPolynomial K ℝ U, DegreeLE (1 : K → ℕ) h p →
      coefficientFunctional frequency (map U.subtype p) = M (siteEvaluation (fun s k => (site s k : ℝ)) p)) :
    ∀ x, subspaceArrayFunctional U (fun d : BoundedCoefficientExponent K h => frequency d.val) x =
      M (matrixModuleAction (fun s d => (boundedSiteMatrix h site s d : ℝ)) x) := by
  intro x
  have he := hf (boundedArrayPolynomial h x) (boundedArrayPolynomial_degreeLE h x)
  rwa [coefficientFunctional_boundedArrayPolynomial, siteEvaluation_boundedArrayPolynomial] at he

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

open scoped BigOperators Matrix

noncomputable def booleanJetExtractionMatrix {α O : Type*} [DecidableEq α]
    (rows : O → Finset α) : Matrix O (Finset α) ℤ :=
  fun o t => if t ⊆ rows o then (-1 : ℤ) ^ (rows o \ t).card else 0

theorem booleanJetExtractionMatrix_mulVec {α O : Type*} [Fintype α] [DecidableEq α]
    (rows : O → Finset α) (f : Finset α → ℤ) (o : O) :
    (booleanJetExtractionMatrix rows *ᵥ f) o = booleanCoefficient f (rows o) := by
  classical
  change (∑ t, (if t ⊆ rows o then (-1 : ℤ) ^ (rows o \ t).card else 0) * f t) = _
  simp only [ite_mul, zero_mul, ← Finset.sum_filter]
  have hsets : Finset.univ.filter (fun t : Finset α => t ⊆ rows o) = (rows o).powerset := by
    ext t
    simp
  rw [hsets]
  rfl

def boundedCoefficientIntegerExponentEquiv (K : Type*) (h : ℕ) :
    VectorPolynomial.BoundedCoefficientExponent K h ≃ BoundedIntegerExponent K h where
  toFun e := ⟨e.val, e.property⟩
  invFun e := ⟨e.val, e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def boundedCoefficientJetMatrix {α K O : Type*} [DecidableEq α] [Fintype K]
    (root : K → ℤ) (D : Matrix α K ℤ) (h : ℕ) (rows : O → Finset α) :
    Matrix O (VectorPolynomial.BoundedCoefficientExponent K h) ℤ :=
  fun o e => boundedDegreeIntegerJetMatrix root D h rows o
    (boundedCoefficientIntegerExponentEquiv K h e)

theorem booleanJetExtractionMatrix_mul_boundedSite {α K O : Type*}
    [Fintype α] [DecidableEq α] [Fintype K]
    (root : K → ℤ) (D : Matrix α K ℤ) (h : ℕ) (rows : O → Finset α) :
    booleanJetExtractionMatrix rows *
        VectorPolynomial.boundedSiteMatrix h (integerAffineCube root D) =
      boundedCoefficientJetMatrix root D h rows := by
  ext o e
  change (booleanJetExtractionMatrix rows *ᵥ
    (fun t => VectorPolynomial.boundedSiteMatrix h (integerAffineCube root D) t e)) o = _
  rw [booleanJetExtractionMatrix_mulVec]
  change booleanCoefficient _ (rows o) = booleanCoefficient _ (rows o)
  congr 1
  funext t
  simp [VectorPolynomial.boundedSiteMatrix, MvPolynomial.eval_monomial, Finsupp.prod,
    boundedCoefficientIntegerExponentEquiv]

theorem boundedCoefficientJetMatrix_period {α K O : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] [Fintype O]
    (root : K → ℤ) (D : Matrix α K ℤ) (a : ℤ)
    (hperiod : integerScalarLattice α a ≤ D.mulVecLin.range)
    (h : ℕ) (rows : O → Finset α) (hinj : Function.Injective rows)
    (hdegree : ∀ o, (rows o).card ≤ h) :
    integerScalarLattice O (a ^ h) ≤ (boundedCoefficientJetMatrix root D h rows).mulVecLin.range := by
  intro y hy
  obtain ⟨x, hx⟩ := boundedDegreeIntegerJetMatrix_period root D a hperiod h rows hinj hdegree hy
  let e := boundedCoefficientIntegerExponentEquiv K h
  refine ⟨fun d => x (e d), ?_⟩
  ext o
  change (∑ d, boundedCoefficientJetMatrix root D h rows o d * x (e d)) = y o
  calc
    _ = ∑ d, boundedDegreeIntegerJetMatrix root D h rows o d * x d :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = y o := congrFun hx o

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.IntegerPMFNormalizedSource
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal Classical

theorem pmf_interval_toReal_mass (L : ℕ) (p : PMF ℤ)
    (hs : ∀ k, p k ≠ 0 → k ∈ Finset.Ico 0 (L : ℤ)) :
    (∑ k ∈ Finset.Ico 0 (L : ℤ), (p k).toReal) = 1 := by
  have hm : (∑ k ∈ Finset.Ico 0 (L : ℤ), p k) = 1 := by
    rw [← p.tsum_coe]
    apply (tsum_eq_sum (s := Finset.Ico 0 (L : ℤ)) _).symm
    intro k hk
    by_contra hn
    exact hk (hs k hn)
  rw [← ENNReal.toReal_sum (fun k _ => p.apply_ne_top k), hm, ENNReal.toReal_one]

theorem scalarCubeResidueWeights_empty_one_mean (L : ℕ) (hL : 0 < L) (f : ℤ → ℝ) :
    (scalarCubeResidueWeights Empty L 1 hL (fun _ => 1) (fun _ => 0)
      (fun _ => by norm_num) (fun _ => le_rfl) (by change 1 ≤ L; exact Nat.succ_le_iff.mpr hL)).mean
      (fun x => f (x none : ℤ)) =
        (∑ k ∈ Finset.Ico 0 (L : ℤ), f k) / (L : ℝ) := by
  rw [scalarCubeResidueWeights_mean]
  calc
    _ = 𝔼 k : coefficientResidueSet L 1 0, f k :=
      Fintype.expect_equiv (emptyScalarCubeResidueEquiv L (fun _ => 1) (fun _ => 0))
        _ _ (fun _ => rfl)
    _ = _ := by
      have hr : coefficientResidueSet L 1 0 = Finset.Ico 0 (L : ℤ) := by
        ext k
        simp only [coefficientResidueSet, Finset.mem_filter]
        exact ⟨And.left, fun hk => ⟨hk, Subsingleton.elim _ _⟩⟩
      rw [hr, Fintype.expect_eq_sum_div_card]
      simp [Finset.sum_attach]

noncomputable def normalizedScalarCubeSourceOfIntegerPMF
    (L : ℕ) (hL : 0 < L) (p : PMF ℤ)
    (hs : ∀ k, p k ≠ 0 → k ∈ Finset.Ico 0 (L : ℤ))
    (w : (Option Empty → ℝ) → ℝ) (B T : ℝ≥0) (hB : 0 < B)
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ B) (hLip : LipschitzWith T w)
    (hgrid : ∀ k : ℤ, w (fun _ => (k : ℝ) / L) = L * (p k).toReal) :
    NormalizedScalarCubeSource Empty where
  length := L
  modulusBound := 1
  length_pos := hL
  modulus := fun _ => 1
  residue := fun _ => 0
  modulus_pos := fun _ => by norm_num
  modulus_le := fun _ => le_rfl
  size := by change 1 ≤ L; exact Nat.succ_le_iff.mpr hL
  weight := w
  weightBound := B
  weightLipschitz := T
  weightBound_pos := hB
  weight_range := hw
  weight_lipschitz := hLip
  normalized := by
    have he (x : IntegerScalarCubeBox Empty L) :
        w (fun i => (x i : ℝ) / L) = w (fun _ => (x none : ℝ) / L) := by
      congr 1
      funext i
      cases i with
      | none => rfl
      | some e => exact e.elim
    simp only [he]
    refine (scalarCubeResidueWeights_empty_one_mean L hL
      (fun k => w (fun _ => (k : ℝ) / L))).trans ?_
    simp_rw [hgrid]
    rw [← Finset.mul_sum, pmf_interval_toReal_mass L p hs, mul_one]
    exact div_self (by exact_mod_cast (Nat.ne_of_gt hL))

namespace FiniteProbabilityWeights

theorem toPMF_map_toReal {X Y : Type*} [Fintype X] (p : FiniteProbabilityWeights X)
    (f : X → Y) (y : Y) :
    ((p.toPMF.map f) y).toReal = p.mean (fun x => if f x = y then 1 else 0) := by
  change ((p.toPMF.bind (fun x => PMF.pure (f x))) y).toReal = _
  rw [toPMF_bind_toReal]
  congr 1
  funext x
  by_cases h : f x = y
  · simp [PMF.pure_apply, h]
  · have h' : y ≠ f x := Ne.symm h
    simp [PMF.pure_apply, h, h']

end FiniteProbabilityWeights

section IntegerSourceLaw

variable (L : ℕ) (hL : 0 < L) (p : PMF ℤ)
variable (hs : ∀ k, p k ≠ 0 → k ∈ Finset.Ico 0 (L : ℤ))
variable (w : (Option Empty → ℝ) → ℝ) (B T : ℝ≥0) (hB : 0 < B)
variable (hw : ∀ x, 0 ≤ w x ∧ w x ≤ B) (hLip : LipschitzWith T w)
variable (hgrid : ∀ k : ℤ, w (fun _ => (k : ℝ) / L) = L * (p k).toReal)

local notation "intervalSource" =>
  normalizedScalarCubeSourceOfIntegerPMF L hL p hs w B T hB hw hLip hgrid

theorem normalizedScalarCubeSourceOfIntegerPMF_mean (f : ℤ → ℝ) :
    (intervalSource).source.mean (fun x => f (x none : ℤ)) =
      ∑ k ∈ Finset.Ico 0 (L : ℤ), (p k).toReal * f k := by
  apply ((intervalSource).source_coefficient_mean f).trans
  change (FiniteProbabilityWeights.ofDensity _ _ _).mean _ = _
  rw [FiniteProbabilityWeights.ofDensity_mean]
  change (𝔼 k : coefficientResidueSet L 1 0,
    w (fun _ => (k.val : ℝ) / L) * f k.val) = _
  have hr : coefficientResidueSet L 1 0 = Finset.Ico 0 (L : ℤ) := by
    ext k
    simp only [coefficientResidueSet, Finset.mem_filter]
    exact ⟨And.left, fun hk => ⟨hk, Subsingleton.elim _ _⟩⟩
  rw [hr, Fintype.expect_eq_sum_div_card]
  simp only [Fintype.card_coe, Int.card_Ico, sub_zero, Int.toNat_natCast]
  simp_rw [hgrid, mul_assoc]
  rw [← Finset.mul_sum]
  field_simp
  exact Finset.sum_coe_sort (Finset.Ico 0 (L : ℤ)) (fun k => (p k).toReal * f k)

theorem normalizedScalarCubeSourceOfIntegerPMF_law :
    (intervalSource).source.toPMF.map (fun x => (x none : ℤ)) = p := by
  ext z
  let q := (intervalSource).source.toPMF.map (fun x => (x none : ℤ))
  have hreal : (q z).toReal = (p z).toReal := by
    change (((intervalSource).source.toPMF.map (fun x => (x none : ℤ))) z).toReal = _
    rw [FiniteProbabilityWeights.toPMF_map_toReal]
    refine (normalizedScalarCubeSourceOfIntegerPMF_mean L hL p hs w B T hB hw hLip hgrid
      (fun k => @ite ℝ (k = z) (Classical.propDecidable (k = z)) 1 0)).trans ?_
    by_cases hz : z ∈ Finset.Ico 0 (L : ℤ)
    · simp [mul_ite, hz]
    · have hpz : p z = 0 := by
        by_contra h
        exact hz (hs z h)
      simp [mul_ite, hz, hpz]
  exact (ENNReal.ofReal_toReal (q.apply_ne_top z)).symm.trans
    ((congrArg ENNReal.ofReal hreal).trans (ENNReal.ofReal_toReal (p.apply_ne_top z)))

end IntegerSourceLaw

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.WeightedUniformGridDensity
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal Classical

noncomputable def weightedModerateGridApproximation {B : Type*} [Fintype B]
    {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (c : B → NormalizedScalarCubeSource Empty) (s : B → Fin n → NormalizedScalarCubeSource I)
    (K M : ℕ) [NeZero M] (J : Finset (Finset I)) (offset : B → ℤ) (shift z : J → ℤ)
    (S : Finset (J → Fin M)) : ℂ :=
  ((K : ℂ) / M) ^ J.card * ∑ k ∈ S,
    (∏ b, weightedModerateGridCoefficient (c b) (s b) (offset b : ℝ) M J k) *
      (rectangularGridCharacter M k shift * star (rectangularGridCharacter M k z))

theorem weightedModerateGridDensity_fourier {B : Type*} [Fintype B] [DecidableEq B]
    {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (c : B → NormalizedScalarCubeSource Empty) (s : B → Fin n → NormalizedScalarCubeSource I)
    (K M : ℕ) [NeZero M] (J : Finset (Finset I)) (offset : B → ℤ) (shift z : J → ℤ) :
    (integerGridDensity (weightedModerateIntegerProductSource c s)
      (weightedModerateIntegerJetSum c s J offset shift) K M z : ℂ) =
        weightedModerateGridApproximation c s K M J offset shift z Finset.univ := by
  rw [integerGridDensity_fourier]
  simp only [weightedModerateGridApproximation, Fintype.card_coe]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [weightedModerateIntegerJetSum_coefficient]
  ring

theorem weightedModerateGridDensity_truncation {B : Type*} [Fintype B] [DecidableEq B]
    {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (c : B → NormalizedScalarCubeSource Empty) (s : B → Fin n → NormalizedScalarCubeSource I)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U : ℝ}
    (hc : ∀ b, ScalarCubePrimitiveBudget (c b) A U)
    (h : ∀ b j, ScalarCubePrimitiveBudget (s b j) A U)
    (ζ : ℕ → ℝ) (m : ℕ) (hζ : ∀ i ≤ m, 0 < ζ i ∧ ζ i ≤ 1)
    (hclen : ∀ i ≤ m, ∀ b, localizedMajorArcLengthBudget n U (ζ i) ≤ (c b).length)
    (hlen : ∀ i ≤ m, ∀ b j, localizedMajorArcLengthBudget n U (ζ i) ≤ (s b j).length)
    (K M : ℕ) [NeZero M] (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n)
    (Q H : ℕ → ℕ)
    (hQ : ∀ i ≤ m, ∀ b, (localizedMajorArcBudget n U (ζ i) * ((c b).modulus none * U ^ n)) ^ J.card ≤ Q i)
    (hH : ∀ i ≤ m, ∀ b, M * (localizedMajorArcErrorBudget n U (ζ i) /
      (((c b).modulus none * (c b).length : ℝ) * ∏ j, ((s b j).length : ℝ))) ≤ H i)
    (offset : B → ℤ) (shift z : J → ℤ) :
    ‖(integerGridDensity (weightedModerateIntegerProductSource c s)
        (weightedModerateIntegerJetSum c s J offset shift) K M z : ℂ) -
      weightedModerateGridApproximation c s K M J offset shift z (rationalGridMajorBox J M (Q 0) (H 0))‖ ≤
      ((K : ℝ) / M) ^ J.card * gridBlockTailBudget M J.card (Fintype.card B) Q H ζ m := by
  let ψ k := rectangularGridCharacter M k shift * star (rectangularGridCharacter M k z)
  have hψ k : ‖ψ k‖ ≤ 1 := by
    simp only [ψ, norm_mul, norm_star, rectangularGridCharacter_norm, one_mul, le_refl]
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hb := weightedModerateGridProduct_truncation_le c s A hA hc h ζ m hζ hclen hlen hM J hJ
    (fun b => (offset b : ℝ)) Q H hQ hH ψ hψ
  rw [weightedModerateGridDensity_fourier]
  unfold weightedModerateGridApproximation
  rw [← mul_sub, norm_mul, norm_pow, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem weightedModerateGridDensity_eq_pointMass {B : Type*} [Fintype B] [DecidableEq B]
    {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (c : B → NormalizedScalarCubeSource Empty) (s : B → Fin n → NormalizedScalarCubeSource I)
    (K M : ℕ) (J : Finset (Finset I)) (offset : B → ℤ) (shift z : J → ℤ)
    (hM : ∀ S : J, 2 * weightedModerateJetBound c s offset S < (M : ℤ))
    (hz : ∀ S : J, |z S - shift S| ≤ weightedModerateJetBound c s offset S) :
    integerGridDensity (weightedModerateIntegerProductSource c s)
      (weightedModerateIntegerJetSum c s J offset shift) K M z =
        (K : ℝ) ^ J.card * finiteImageMass (weightedModerateIntegerProductSource c s)
          (weightedModerateIntegerJetSum c s J offset shift) z := by
  simp only [integerGridDensity, Fintype.card_coe, weightedModerateIntegerGridMass_eq c s J offset shift z M hM hz]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem weightedCubeGridDensity_error_of_tail {B : Type*} [Fintype B] [DecidableEq B]
    {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (s : B → Fin (n + 1) → NormalizedScalarCubeSource I)
    (K M : ℕ) [NeZero M] (J : Finset (Finset I)) (S : Finset (J → Fin M))
    {ε : ℝ} (htail : spectrumTail S (fun k => ‖∏ b, weightedCubeGridCoefficient (s b) M J k‖) ≤ ε)
    (shift z : J → ℤ) :
    ‖(integerGridDensity (weightedCubeIntegerSource s) (weightedCubeIntegerJetSum s J shift) K M z : ℂ) -
      weightedCubeGridApproximation s K M J shift z S‖ ≤ ((K : ℝ) / M) ^ J.card * ε := by
  let ψ k := rectangularGridCharacter M k shift * star (rectangularGridCharacter M k z)
  have hψ k : ‖ψ k‖ ≤ 1 := by
    simp only [ψ, norm_mul, norm_star, rectangularGridCharacter_norm, one_mul, le_refl]
  have hb := (finite_series_truncation_le S
    (fun k => ∏ b, weightedCubeGridCoefficient (s b) M J k) ψ hψ).trans htail
  rw [weightedCubeGridDensity_fourier]
  unfold weightedCubeGridApproximation
  rw [← mul_sub, norm_mul, norm_pow, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem weightedModerateGridDensity_error_of_tail {B : Type*} [Fintype B] [DecidableEq B]
    {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (c : B → NormalizedScalarCubeSource Empty) (s : B → Fin n → NormalizedScalarCubeSource I)
    (K M : ℕ) [NeZero M] (J : Finset (Finset I)) (offset : B → ℤ) (S : Finset (J → Fin M))
    {ε : ℝ} (htail : spectrumTail S (fun k =>
      ‖∏ b, weightedModerateGridCoefficient (c b) (s b) (offset b : ℝ) M J k‖) ≤ ε)
    (shift z : J → ℤ) :
    ‖(integerGridDensity (weightedModerateIntegerProductSource c s)
        (weightedModerateIntegerJetSum c s J offset shift) K M z : ℂ) -
      weightedModerateGridApproximation c s K M J offset shift z S‖ ≤ ((K : ℝ) / M) ^ J.card * ε := by
  let ψ k := rectangularGridCharacter M k shift * star (rectangularGridCharacter M k z)
  have hψ k : ‖ψ k‖ ≤ 1 := by
    simp only [ψ, norm_mul, norm_star, rectangularGridCharacter_norm, one_mul, le_refl]
  have hb := (finite_series_truncation_le S
    (fun k => ∏ b, weightedModerateGridCoefficient (c b) (s b) (offset b : ℝ) M J k) ψ hψ).trans htail
  rw [weightedModerateGridDensity_fourier]
  unfold weightedModerateGridApproximation
  rw [← mul_sub, norm_mul, norm_pow, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical

theorem weightedCube_uniform_grid_density {B I : Type*}
    [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]
    {n : ℕ} (s : B → Fin (n + 1) → NormalizedScalarCubeSource I)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U V W L ε : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) (hL : 0 ≤ L) (hε : 0 < ε)
    (h : ∀ b j, ScalarCubePrimitiveBudget (s b j) A U)
    (hlen : ∀ b j, L ≤ (s b j).length)
    (K M t : ℕ) [NeZero M] (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n + 1)
    (hB : uniformSpectrumBlockCount n J.card t ≤ Fintype.card B)
    (hsize : (M : ℝ) ^ J.card ≤ W * L ^ t)
    (hscale : ∀ b, (M : ℝ) / ∏ j, ((s b j).length : ℝ) ≤ V) :
    let ζ := uniformBlockRetainedBias n J.card t U V W ε
    let S := uniformBlockSpectrumCover J M n U V L ζ
    (S.card : ℝ) ≤ uniformBlockSpectrumCardBudget n J.card t U V W ζ ∧
      ∀ shift z : J → ℤ,
        ‖(integerGridDensity (weightedCubeIntegerSource s) (weightedCubeIntegerJetSum s J shift)
            K M z : ℂ) - weightedCubeGridApproximation s K M J shift z S‖ ≤
          ((K : ℝ) / M) ^ J.card * ε := by
  dsimp only
  obtain ⟨hζ, hζ1, hacc⟩ := uniformBlockRetainedBias_spec n J.card t hU hW hε
  refine ⟨?_, ?_⟩
  · simpa only [Fintype.card_coe] using
      uniformBlockSpectrumCover_card J M n t hU hV hW hL hζ hζ1
        (by simpa only [Fintype.card_coe] using hsize)
  · have ht := weightedCube_uniform_spectrum_tail s A hA hU hV hW hL h hlen M t
      (Nat.pos_of_ne_zero (NeZero.ne M)) J hJ hB hsize hscale hζ hζ1 hε.le hacc
    intro shift z
    exact weightedCubeGridDensity_error_of_tail s K M J _ ht shift z

theorem weightedModerate_uniform_grid_density {B I : Type*}
    [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]
    {n : ℕ} (c : B → NormalizedScalarCubeSource Empty)
    (s : B → Fin n → NormalizedScalarCubeSource I) (offset : B → ℤ)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U V W L ε : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) (hL : 0 ≤ L) (hε : 0 < ε)
    (hc : ∀ b, ScalarCubePrimitiveBudget (c b) A U)
    (h : ∀ b j, ScalarCubePrimitiveBudget (s b j) A U)
    (hclen : ∀ b, L ≤ (c b).length) (hlen : ∀ b j, L ≤ (s b j).length)
    (K M t : ℕ) [NeZero M] (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n)
    (hB : uniformSpectrumBlockCount n J.card t ≤ Fintype.card B)
    (hsize : (M : ℝ) ^ J.card ≤ W * L ^ t)
    (hscale : ∀ b, (M : ℝ) / ((((c b).modulus none : ℝ) * (c b).length) *
      ∏ j, ((s b j).length : ℝ)) ≤ V) :
    let ζ := uniformBlockRetainedBias n J.card t U V W ε
    let S := uniformBlockSpectrumCover J M n U V L ζ
    (S.card : ℝ) ≤ uniformBlockSpectrumCardBudget n J.card t U V W ζ ∧
      ∀ shift z : J → ℤ,
        ‖(integerGridDensity (weightedModerateIntegerProductSource c s)
            (weightedModerateIntegerJetSum c s J offset shift) K M z : ℂ) -
          weightedModerateGridApproximation c s K M J offset shift z S‖ ≤
          ((K : ℝ) / M) ^ J.card * ε := by
  dsimp only
  obtain ⟨hζ, hζ1, hacc⟩ := uniformBlockRetainedBias_spec n J.card t hU hW hε
  refine ⟨?_, ?_⟩
  · simpa only [Fintype.card_coe] using
      uniformBlockSpectrumCover_card J M n t hU hV hW hL hζ hζ1
        (by simpa only [Fintype.card_coe] using hsize)
  · have ht := weightedModerate_uniform_spectrum_tail c s (fun b => (offset b : ℝ)) A hA
      hU hV hW hL hc h hclen hlen M t (Nat.pos_of_ne_zero (NeZero.ne M)) J hJ hB hsize hscale
      hζ hζ1 hε.le hacc
    intro shift z
    exact weightedModerateGridDensity_error_of_tail c s K M J offset _ ht shift z

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.WeightedBlockTorus
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def blockTorusFactor (q h b : ℕ) (A : ℝ) : ℕ :=
  integerSupportTorusFactor (blockJetScaleBound q h b A)

theorem blockTorusFactor_pos (q h b : ℕ) (A : ℝ) : 0 < blockTorusFactor q h b A :=
  integerSupportTorusFactor_pos _

theorem blockTorusFactor_upper (q h b : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    (blockTorusFactor q h b A : ℝ) ≤ 2 * blockJetScaleBound q h b A + 3 :=
  integerSupportTorusFactor_upper (blockJetScaleBound_nonneg q h b hA)

theorem weightedCubeIntegerJetSum_scale_bound {B I : Type*} [Fintype B] [Fintype I] [DecidableEq I]
    {n : ℕ} (s : B → Fin (n + 1) → NormalizedScalarCubeSource I)
    {A K : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hvol : ∀ b, (∏ j, ((s b j).length : ℝ)) ≤ A * K)
    (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n + 1) (shift : J → ℤ)
    (x : ∀ b j, IntegerScalarCubeBox I (s b j).length) (S : J) :
    |(weightedCubeIntegerJetSum s J shift x S : ℝ) - shift S| ≤
      blockJetScaleBound (Fintype.card I) (n + 1) (Fintype.card B) A * K := by
  have hb : |(weightedCubeIntegerJetSum s J shift x S : ℝ) - shift S| ≤ (weightedCubeJetBound s S : ℝ) := by
    exact_mod_cast weightedCubeIntegerJetSum_bound s J shift x S
  exact hb.trans (weightedCubeJetBound_le_scale s hA hK hvol S (hJ S S.property))

theorem weightedModerateIntegerJetSum_scale_bound {B I : Type*} [Fintype B] [Fintype I] [DecidableEq I]
    {n : ℕ} (c : B → NormalizedScalarCubeSource Empty)
    (s : B → Fin n → NormalizedScalarCubeSource I) (offset : B → ℤ)
    {A K : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hvol : ∀ b, (|(offset b : ℝ)| + (c b).length) * (∏ j, ((s b j).length : ℝ)) ≤ A * K)
    (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n) (shift : J → ℤ)
    (x : ∀ b, IntegerScalarCubeBox Empty (c b).length × (∀ j, IntegerScalarCubeBox I (s b j).length))
    (S : J) : |(weightedModerateIntegerJetSum c s J offset shift x S : ℝ) - shift S| ≤
      blockJetScaleBound (Fintype.card I) n (Fintype.card B) A * K := by
  have hb : |(weightedModerateIntegerJetSum c s J offset shift x S : ℝ) - shift S| ≤
      (weightedModerateJetBound c s offset S : ℝ) := by
    exact_mod_cast weightedModerateIntegerJetSum_bound c s J offset shift x S
  exact hb.trans (weightedModerateJetBound_le_scale c s offset hA hK hvol S (hJ S S.property))

theorem weightedCube_grid_mass_eq_torus {B I : Type*}
    [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]
    {n K : ℕ} (s : B → Fin (n + 1) → NormalizedScalarCubeSource I) {A : ℝ}
    (hA : 0 ≤ A) (hK : 0 < K) (hvol : ∀ b, (∏ j, ((s b j).length : ℝ)) ≤ A * K)
    (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n + 1) (shift z : J → ℤ)
    (hz : ∀ S, |(z S : ℝ) - shift S| ≤ blockJetScaleBound (Fintype.card I) (n + 1) (Fintype.card B) A * K) :
    integerGridMass (weightedCubeIntegerSource s) (weightedCubeIntegerJetSum s J shift)
      (blockTorusFactor (Fintype.card I) (n + 1) (Fintype.card B) A * K) z =
        finiteImageMass (weightedCubeIntegerSource s) (weightedCubeIntegerJetSum s J shift) z := by
  apply integerGridMass_eq_imageMass_of_scaled_support _ _ shift z hK _ hz
  intro x _ S
  exact weightedCubeIntegerJetSum_scale_bound s hA (Nat.cast_nonneg _) hvol J hJ shift x S

theorem weightedModerate_grid_mass_eq_torus {B I : Type*}
    [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]
    {n K : ℕ} (c : B → NormalizedScalarCubeSource Empty)
    (s : B → Fin n → NormalizedScalarCubeSource I) (offset : B → ℤ) {A : ℝ}
    (hA : 0 ≤ A) (hK : 0 < K)
    (hvol : ∀ b, (|(offset b : ℝ)| + (c b).length) * (∏ j, ((s b j).length : ℝ)) ≤ A * K)
    (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n) (shift z : J → ℤ)
    (hz : ∀ S, |(z S : ℝ) - shift S| ≤ blockJetScaleBound (Fintype.card I) n (Fintype.card B) A * K) :
    integerGridMass (weightedModerateIntegerProductSource c s)
      (weightedModerateIntegerJetSum c s J offset shift)
      (blockTorusFactor (Fintype.card I) n (Fintype.card B) A * K) z =
        finiteImageMass (weightedModerateIntegerProductSource c s)
          (weightedModerateIntegerJetSum c s J offset shift) z := by
  apply integerGridMass_eq_imageMass_of_scaled_support _ _ shift z hK _ hz
  intro x _ S
  exact weightedModerateIntegerJetSum_scale_bound c s offset hA (Nat.cast_nonneg _) hvol J hJ shift x S

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.LatticeSheetHaar
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

theorem zspan_covolume_sq_eq_det_gram_fintype
    {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (b : Basis ι ℝ E) :
    ZLattice.covolume (Submodule.span ℤ (Set.range b)) ^ 2 = (Matrix.gram ℝ b).det := by
  classical
  let e := Fintype.equivFin ι
  let b' := b.reindex e
  have hspan : Submodule.span ℤ (Set.range b') = Submodule.span ℤ (Set.range b) := by
    congr 1
    simp [b', Basis.coe_reindex]
  have hgram : Matrix.gram ℝ b' = (Matrix.gram ℝ b).submatrix e.symm e.symm := by
    ext i j
    simp [b', Matrix.gram_apply]
  have h := zspan_covolume_sq_eq_det_gram b'
  rw [hspan, hgram, Matrix.det_submatrix_equiv_self] at h
  exact h

theorem lattice_covolume_sq_eq_gram
    {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (b : Basis ι ℤ Λ) :
    ZLattice.covolume Λ ^ 2 = (Matrix.gram ℝ (b.ofZLatticeBasis ℝ Λ)).det := by
  have h := zspan_covolume_sq_eq_det_gram_fintype (b.ofZLatticeBasis ℝ Λ)
  simpa only [b.ofZLatticeBasis_span ℝ] using h

end Erdos3

end

section

namespace Erdos3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem latticeHyperplane_covolume_sq (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (ξ : E) (hξ : ξ ≠ 0)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, inner ℝ ξ x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : inner ℝ ξ w = 1) :
    ZLattice.covolume Λ ^ 2 =
      ZLattice.covolume (latticeHyperplane Λ (normalFunctional ξ)) ^ 2 * (‖ξ‖⁻¹) ^ 2 := by
  classical
  let f := normalFunctional ξ
  let K := latticeHyperplane Λ f
  let : IsZLattice ℝ K := latticeHyperplane_isZLattice Λ f hint w hwΛ hw
  let bK := Module.Free.chooseBasis ℤ K
  let b := latticeHyperplaneBasis Λ f hint w hwΛ hw bK
  let bR := b.ofZLatticeBasis ℝ Λ
  let bKR := bK.ofZLatticeBasis ℝ K
  have hinl (i) : bR (Sum.inl i) = (bKR i : E) := by
    simpa only [bR, bKR, Module.Basis.ofZLatticeBasis_apply, b] using
      latticeHyperplaneBasis_inl Λ f hint w hwΛ hw bK i
  have hinr (j : Unit) : bR (Sum.inr j) = w := by
    simpa only [bR, Module.Basis.ofZLatticeBasis_apply, b] using
      latticeHyperplaneBasis_inr Λ f hint w hwΛ hw bK j
  have hspan : Submodule.span ℝ (Set.range (fun i => bR (Sum.inl i))) = f.ker := by
    rw [show (fun i => bR (Sum.inl i)) = (fun i => (bKR i : E)) from funext hinl]
    change Submodule.span ℝ (Set.range (f.ker.subtype ∘ bKR)) = _
    rw [Set.range_comp, ← Submodule.map_span, bKR.span_eq,
      Submodule.map_top, Submodule.range_subtype]
  have hkernel : (Matrix.gram ℝ (fun i => bR (Sum.inl i))).det = ZLattice.covolume K ^ 2 := by
    have he : Matrix.gram ℝ (fun i => bR (Sum.inl i)) = Matrix.gram ℝ bKR := by
      ext i j
      simp only [Matrix.gram_apply, hinl]
      rfl
    rw [he]
    exact (lattice_covolume_sq_eq_gram K bK).symm
  have hblock := gram_det_orthogonal_block bR
  dsimp only at hblock
  rw [hspan, hkernel, Matrix.det_unique (n := Unit), Matrix.gram_apply, hinr,
    real_inner_self_eq_norm_sq, normalHyperplane_height ξ w hξ hw] at hblock
  rw [lattice_covolume_sq_eq_gram Λ b]
  exact hblock

theorem latticeHyperplane_covolume (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (ξ : E) (hξ : ξ ≠ 0)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, inner ℝ ξ x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : inner ℝ ξ w = 1) :
    ZLattice.covolume (latticeHyperplane Λ (normalFunctional ξ)) =
      ‖ξ‖ * ZLattice.covolume Λ := by
  let := latticeHyperplane_isZLattice Λ (normalFunctional ξ) hint w hwΛ hw
  have h := latticeHyperplane_covolume_sq Λ ξ hξ hint w hwΛ hw
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hc := ZLattice.covolume_pos Λ MeasureTheory.volume
  have hk := ZLattice.covolume_pos (latticeHyperplane Λ (normalFunctional ξ)) MeasureTheory.volume
  have hs : (‖ξ‖ * ZLattice.covolume Λ) ^ 2 =
      ZLattice.covolume (latticeHyperplane Λ (normalFunctional ξ)) ^ 2 := by
    rw [mul_pow, h]
    field_simp
  nlinarith [mul_pos hn hc]

end Erdos3

end

section

namespace Erdos3

open MeasureTheory Module

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
theorem basis_equivFun_measurePreserving (b : Basis ι ℝ E) :
    MeasurePreserving b.equivFunL b.addHaar volume := by
  classical
  refine ⟨b.equivFunL.continuous.measurable, ?_⟩
  rw [Basis.map_addHaar]
  have hb : b.map b.equivFun = Pi.basisFun ℝ ι := by
    ext i j
    simp [Basis.equivFun_self, Pi.basisFun_apply, Pi.single_apply, eq_comm]
  change (b.map b.equivFun).addHaar = volume
  rw [hb, Basis.addHaar_def, Basis.parallelepiped_basisFun,
    addHaarMeasure_eq_volume_pi]

theorem volume_eq_covolume_smul_basis_addHaar (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (b : Basis ι ℤ Λ) :
    (volume : Measure E) = ENNReal.ofReal (ZLattice.covolume Λ) •
      (b.ofZLatticeBasis ℝ Λ).addHaar := by
  let bR := b.ofZLatticeBasis ℝ Λ
  have hcov : ZLattice.covolume Λ = volume.real (parallelepiped bR) := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain Λ volume
      (ZLattice.isAddFundamentalDomain b volume)]
    exact measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped bR volume)
  have h := Measure.addHaarMeasure_unique (volume : Measure E) bR.parallelepiped
  have hfinite : volume (parallelepiped bR) ≠ ⊤ := by
    simpa only [Basis.coe_parallelepiped] using bR.parallelepiped.isCompact.measure_ne_top (μ := volume)
  rw [Basis.addHaar_def]
  rw [hcov, measureReal_def, ENNReal.ofReal_toReal hfinite]
  exact h

theorem latticeBasis_integral_cube (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (b : Basis ι ℤ Λ) (f : E → ℂ) :
    (ZLattice.covolume Λ : ℂ) *
        (∫ x : ι → ℝ in Set.pi Set.univ (fun _ => Set.Ico (0 : ℝ) 1),
          f ((b.ofZLatticeBasis ℝ Λ).equivFun.symm x)) =
      ∫ x in ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ Λ), f x := by
  let bR := b.ofZLatticeBasis ℝ Λ
  have hp := basis_equivFun_measurePreserving bR
  have hpre : bR.equivFunL ⁻¹' Set.pi Set.univ (fun _ => Set.Ico (0 : ℝ) 1) =
      ZSpan.fundamentalDomain bR := by
    ext x
    simp [ZSpan.fundamentalDomain]
  have hi := hp.setIntegral_preimage_emb bR.equivFunL.toHomeomorph.measurableEmbedding
    (f ∘ bR.equivFun.symm) (Set.pi Set.univ (fun _ => Set.Ico (0 : ℝ) 1))
  simp only [hpre, Function.comp_apply] at hi
  have hi' : (∫ x in ZSpan.fundamentalDomain bR, f x ∂bR.addHaar) =
      ∫ x : ι → ℝ in Set.pi Set.univ (fun _ => Set.Ico (0 : ℝ) 1), f (bR.equivFun.symm x) := by
    convert hi using 1
    congr 1
    funext x
    exact congrArg f (bR.equivFun.symm_apply_apply x).symm
  conv_rhs => rw [volume_eq_covolume_smul_basis_addHaar Λ b, Measure.restrict_smul,
    integral_smul_measure, ENNReal.toReal_ofReal (ZLattice.covolume_pos Λ volume).le]
  change _ = (ZLattice.covolume Λ : ℂ) * _
  rw [hi']

end Erdos3

end

section

namespace Erdos3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def latticeGaussianNormalizer (Λ : Submodule ℤ E) (t : ℝ) : ℝ :=
  (Real.sqrt t) ^ Module.finrank ℝ E * ZLattice.covolume Λ

noncomputable def normalizedLatticeGaussian (Λ : Submodule ℤ E) (t : ℝ) (x : E) : ℝ :=
  latticeGaussianNormalizer Λ t * latticeGaussianMass Λ t x

theorem latticeGaussianNormalizer_nonneg (Λ : Submodule ℤ E) (t : ℝ) :
    0 ≤ latticeGaussianNormalizer Λ t :=
  mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) ENNReal.toReal_nonneg

theorem latticeGaussianNormalizer_pos (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {t : ℝ} (ht : 0 < t) : 0 < latticeGaussianNormalizer Λ t :=
  mul_pos (pow_pos (Real.sqrt_pos.mpr ht) _) (ZLattice.covolume_pos Λ MeasureTheory.volume)

theorem normalizedLatticeGaussian_nonneg (Λ : Submodule ℤ E) (t : ℝ) (x : E) :
    0 ≤ normalizedLatticeGaussian Λ t x :=
  mul_nonneg (latticeGaussianNormalizer_nonneg Λ t) (latticeGaussianMass_nonneg Λ t x)

theorem normalizedLatticeGaussian_pos (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {t : ℝ} (ht : 0 < t) (x : E) :
    0 < normalizedLatticeGaussian Λ t x :=
  mul_pos (latticeGaussianNormalizer_pos Λ ht) (latticeGaussianMass_pos Λ ht x)

theorem latticeGaussianNormalizer_hyperplane (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (ξ : E) (hξ : ξ ≠ 0)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, inner ℝ ξ x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : inner ℝ ξ w = 1)
    {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 ≤ 1 + ε) :
    Real.sqrt t * latticeGaussianNormalizer (latticeHyperplane Λ (normalFunctional ξ))
        (t * (1 + ε) ^ 2) =
      ‖ξ‖ * (1 + ε) ^ Module.finrank ℝ (normalFunctional ξ).ker *
        latticeGaussianNormalizer Λ t := by
  unfold latticeGaussianNormalizer
  rw [Real.sqrt_mul ht, Real.sqrt_sq hε,
    latticeHyperplane_covolume Λ ξ hξ hint w hwΛ hw,
    ← hyperplane_finrank (normalFunctional ξ) w hw, pow_succ, mul_pow]
  ring

theorem normalizedLatticeGaussian_transfer (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (ξ : E) (hξ : ξ ≠ 0)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, inner ℝ ξ x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : inner ℝ ξ w = 1)
    {t ε c : ℝ} (ht : 0 ≤ t) (hε : 0 ≤ 1 + ε)
    (x : E) (y : (normalFunctional ξ).ker)
    (htransfer : c * latticeGaussianMass (latticeHyperplane Λ (normalFunctional ξ))
      (t * (1 + ε) ^ 2) y ≤ latticeGaussianMass Λ t x) :
    c * Real.sqrt t * normalizedLatticeGaussian (latticeHyperplane Λ (normalFunctional ξ))
        (t * (1 + ε) ^ 2) y ≤
      ‖ξ‖ * (1 + ε) ^ Module.finrank ℝ (normalFunctional ξ).ker *
        normalizedLatticeGaussian Λ t x := by
  have h := mul_le_mul_of_nonneg_left htransfer
    (mul_nonneg (mul_nonneg (norm_nonneg ξ)
      (pow_nonneg hε (Module.finrank ℝ (normalFunctional ξ).ker)))
      (latticeGaussianNormalizer_nonneg Λ t))
  have hid := latticeGaussianNormalizer_hyperplane Λ ξ hξ hint w hwΛ hw ht hε
  unfold normalizedLatticeGaussian
  calc
    _ = (Real.sqrt t * latticeGaussianNormalizer (latticeHyperplane Λ (normalFunctional ξ))
          (t * (1 + ε) ^ 2)) *
        (c * latticeGaussianMass (latticeHyperplane Λ (normalFunctional ξ))
          (t * (1 + ε) ^ 2) y) := by ring
    _ = (‖ξ‖ * (1 + ε) ^ Module.finrank ℝ (normalFunctional ξ).ker *
          latticeGaussianNormalizer Λ t) *
        (c * latticeGaussianMass (latticeHyperplane Λ (normalFunctional ξ))
          (t * (1 + ε) ^ 2) y) := by rw [hid]
    _ ≤ _ := by simpa only [mul_assoc] using h

theorem exists_normalized_schmidt_hyperplane_transfer (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (ξ : E) (hξ : ξ ≠ 0)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, inner ℝ ξ x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : inner ℝ ξ w = 1)
    (α : E) {N k : ℕ} {t ε : ℝ} (ht : 0 < t) (hε : 0 ≤ ε) (hεone : ε ≤ 1)
    (hsmall : Real.sqrt t * ((N : ℝ) ^ k *
      (CircleFourier.integerDistance ((inner ℝ ξ α : ℝ) : CircleFourier.Circle) / ‖ξ‖)) ≤ ε) :
    ∃ β : (normalFunctional ξ).ker, ∀ n : ℤ, |n| ≤ (N : ℤ) →
      Real.exp (-4 * Real.pi) * Real.sqrt t *
          normalizedLatticeGaussian (latticeHyperplane Λ (normalFunctional ξ))
            (t * (1 + ε) ^ 2) ((n : ℝ) ^ k • β) ≤
        ‖ξ‖ * (1 + ε) ^ Module.finrank ℝ (normalFunctional ξ).ker *
          normalizedLatticeGaussian Λ t ((n : ℝ) ^ k • α) := by
  obtain ⟨β, hβ⟩ := exists_schmidt_hyperplane_transfer_at_temperature Λ ξ hξ w hwΛ hw
    α ht hε hεone hsmall
  exact ⟨β, fun n hn => normalizedLatticeGaussian_transfer Λ ξ hξ hint w hwΛ hw ht.le
    (by linarith) _ _ (hβ n hn)⟩

end Erdos3

end

section

namespace Erdos3

open MeasureTheory Module

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype I]

theorem lattice_fundamentalDomain_volume (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (b : Basis I ℤ Λ) :
    volume (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ Λ)) =
      ENNReal.ofReal (ZLattice.covolume Λ) := by
  rw [ZLattice.covolume_eq_measure_fundamentalDomain Λ volume
    (ZLattice.isAddFundamentalDomain b volume), measureReal_def,
    ENNReal.ofReal_toReal (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne]

theorem lattice_quotient_scaled_haar (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (b : Basis I ℤ Λ)
    (μ : Measure (E ⧸ Λ.toAddSubgroup)) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant] :
    ENNReal.ofReal (ZLattice.covolume Λ) • μ =
      Measure.map (QuotientAddGroup.mk : E → E ⧸ Λ.toAddSubgroup)
        (volume.restrict (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ Λ))) := by
  let F := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ Λ)
  let : Countable Λ.toAddSubgroup := b.repr.injective.countable
  let : Countable Λ.toAddSubgroup.op := Λ.toAddSubgroup.equivOp.symm.injective.countable
  have hF : IsAddFundamentalDomain Λ.toAddSubgroup F volume :=
    ZLattice.isAddFundamentalDomain b volume
  have hop := additiveFundamentalDomain_op Λ.toAddSubgroup hF
  let : HasAddFundamentalDomain Λ.toAddSubgroup.op E volume := ⟨F, hop⟩
  have hclosed : IsClosed (Λ.toAddSubgroup : Set E) := AddSubgroup.isClosed_of_discreteTopology
  let : IsClosed (Λ.toAddSubgroup : Set E) := hclosed
  let c := ENNReal.ofReal (ZLattice.covolume Λ)
  let : IsFiniteMeasure (c • μ) := μ.smul_finite ENNReal.ofReal_ne_top
  have hscale : addCovolume Λ.toAddSubgroup.op E volume = (c • μ) Set.univ := by
    rw [hop.covolume_eq_volume volume, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact lattice_fundamentalDomain_volume Λ b
  let : AddQuotientMeasureEqMeasurePreimage volume (c • μ) :=
    leftInvariantIsAddQuotientMeasureEqMeasurePreimage (ν := volume) hscale
  exact hop.addProjection_respects_measure (c • μ)

end Erdos3

end

section

namespace Erdos3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
theorem latticeGaussianMass_antitone (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (x : E) :
    latticeGaussianMass Λ t x ≤ latticeGaussianMass Λ s x := by
  apply (lattice_gaussian_summable Λ (hs.trans_le hst) x).tsum_le_tsum
    _ (lattice_gaussian_summable Λ hs x)
  intro m
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonpos_left hst (neg_nonpos.mpr Real.pi_pos.le)) (sq_nonneg _)

theorem normalizedLatticeGaussian_hyperplane_origin_le (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (ξ : E) (hξ : ξ ≠ 0)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, inner ℝ ξ x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : inner ℝ ξ w = 1)
    {t ε : ℝ} (ht : 0 < t) (hε : 0 ≤ ε) :
    Real.sqrt t * normalizedLatticeGaussian (latticeHyperplane Λ (normalFunctional ξ))
        (t * (1 + ε) ^ 2) 0 ≤
      ‖ξ‖ * (1 + ε) ^ Module.finrank ℝ (normalFunctional ξ).ker *
        normalizedLatticeGaussian Λ t 0 := by
  have htemp : t ≤ t * (1 + ε) ^ 2 := by nlinarith [mul_nonneg ht.le (sq_nonneg ε)]
  have hmass := (latticeGaussianMass_antitone (latticeHyperplane Λ (normalFunctional ξ))
    ht htemp 0).trans (latticeGaussianMass_hyperplane_le Λ (normalFunctional ξ) ht 0)
  simpa only [one_mul] using normalizedLatticeGaussian_transfer Λ ξ hξ hint w hwΛ hw
    ht.le (by linarith) 0 0 (c := 1) (by simpa only [one_mul, Submodule.coe_zero] using hmass)

theorem lattice_covolume_of_finrank_zero (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (hd : Module.finrank ℝ E = 0) : ZLattice.covolume Λ = 1 := by
  classical
  let b := Module.Free.chooseBasis ℤ Λ
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ Λ) = 0 := by
    rw [← Module.finrank_eq_card_basis b, ZLattice.rank ℝ Λ, hd]
  let : IsEmpty (Module.Free.ChooseBasisIndex ℤ Λ) := Fintype.card_eq_zero_iff.mp hcard
  have h := lattice_covolume_sq_eq_gram Λ b
  rw [Matrix.det_isEmpty] at h
  nlinarith [ZLattice.covolume_pos Λ MeasureTheory.volume]

theorem normalizedLatticeGaussian_of_finrank_zero (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (hd : Module.finrank ℝ E = 0) (t : ℝ) (x : E) :
    normalizedLatticeGaussian Λ t x = 1 := by
  let : Subsingleton E := Module.finrank_zero_iff.mp hd
  have hx : x = 0 := Subsingleton.elim _ _
  let : Unique Λ := ⟨⟨0⟩, fun _ => Subsingleton.elim _ _⟩
  simp [normalizedLatticeGaussian, latticeGaussianNormalizer, hd,
    lattice_covolume_of_finrank_zero Λ hd, latticeGaussianMass, hx]
  exact Or.inr (Subsingleton.elim _ _)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory Module _root_.Set

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype I]

theorem lattice_quotient_haar_image (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (b : Basis I ℤ Λ)
    (μ : Measure (E ⧸ Λ.toAddSubgroup)) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    {A : Set E} (hAm : MeasurableSet A)
    (hA : InjOn (QuotientAddGroup.mk : E → E ⧸ Λ.toAddSubgroup) A) :
    μ ((QuotientAddGroup.mk : E → E ⧸ Λ.toAddSubgroup) '' A) =
      volume A / ENNReal.ofReal (ZLattice.covolume Λ) := by
  let : Countable Λ.toAddSubgroup := b.repr.injective.countable
  let : IsClosed (Λ.toAddSubgroup : Set E) := AddSubgroup.isClosed_of_discreteTopology
  have hq : Continuous (QuotientAddGroup.mk : E → E ⧸ Λ.toAddSubgroup) :=
    continuous_quotient_mk'
  have him := hAm.image_of_continuousOn_injOn hq.continuousOn hA
  have he := congrArg
    (fun ν : Measure (E ⧸ Λ.toAddSubgroup) => ν
      ((QuotientAddGroup.mk : E → E ⧸ Λ.toAddSubgroup) '' A))
    (lattice_quotient_scaled_haar Λ b μ)
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hq.measurable him,
    Measure.restrict_apply (him.preimage hq.measurable)] at he
  rw [quotient_injective_lift_measure Λ.toAddSubgroup volume
    (ZLattice.isAddFundamentalDomain b volume)
    (ZSpan.fundamentalDomain_measurableSet _) hAm hA] at he
  exact (ENNReal.eq_div_iff (ENNReal.ofReal_pos.mpr (ZLattice.covolume_pos Λ volume)).ne'
    ENNReal.ofReal_ne_top).mpr he

theorem lattice_quotient_haar_translated_image (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (b : Basis I ℤ Λ)
    (μ : Measure (E ⧸ Λ.toAddSubgroup)) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (v : E) {A : Set E} (hAm : MeasurableSet A)
    (hA : InjOn (fun x => (QuotientAddGroup.mk (x - v) : E ⧸ Λ.toAddSubgroup)) A) :
    μ ((fun x => (QuotientAddGroup.mk (x - v) : E ⧸ Λ.toAddSubgroup)) '' A) =
      volume A / ENNReal.ofReal (ZLattice.covolume Λ) := by
  have hBm : MeasurableSet ((fun x : E => x - v) '' A) :=
    hAm.image_of_continuousOn_injOn (continuous_id.sub continuous_const).continuousOn
      (fun _ _ _ _ he => sub_left_inj.mp he)
  have hB : InjOn (QuotientAddGroup.mk : E → E ⧸ Λ.toAddSubgroup)
      ((fun x : E => x - v) '' A) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
    exact congrArg (fun z => z - v) (hA hx hy he)
  have hset : ((fun x : E => x - v) '' A) = (fun x => x + v) ⁻¹' A := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa only [mem_preimage, sub_add_cancel] using hy
    · intro hx
      exact ⟨x + v, hx, add_sub_cancel_right x v⟩
  have he := lattice_quotient_haar_image Λ b μ hBm hB
  rw [image_image] at he
  rw [he, hset, measure_preimage_add_right]

theorem lattice_quotient_haar_countable_sheets {T : Type*} [Countable T]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (b : Basis I ℤ Λ)
    (μ : Measure (E ⧸ Λ.toAddSubgroup)) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (v : T → E) (A : T → Set E) (hAm : ∀ t, MeasurableSet (A t))
    (hA : ∀ t, InjOn (fun x => (QuotientAddGroup.mk (x - v t) : E ⧸ Λ.toAddSubgroup)) (A t))
    (hdisj : Pairwise (fun s t => Disjoint
      ((fun x => (QuotientAddGroup.mk (x - v s) : E ⧸ Λ.toAddSubgroup)) '' A s)
      ((fun x => (QuotientAddGroup.mk (x - v t) : E ⧸ Λ.toAddSubgroup)) '' A t))) :
    μ (⋃ t, (fun x => (QuotientAddGroup.mk (x - v t) : E ⧸ Λ.toAddSubgroup)) '' A t) =
      (∑' t, volume (A t)) / ENNReal.ofReal (ZLattice.covolume Λ) := by
  let : IsClosed (Λ.toAddSubgroup : Set E) := AddSubgroup.isClosed_of_discreteTopology
  rw [measure_iUnion hdisj (fun t => (hAm t).image_of_continuousOn_injOn
    (continuous_quotient_mk'.comp (continuous_id.sub continuous_const)).continuousOn (hA t))]
  simp_rw [lattice_quotient_haar_translated_image Λ b μ _ (hAm _) (hA _)]
  simpa only [div_eq_mul_inv] using ENNReal.tsum_mul_right

end Erdos3

end

section

namespace Erdos3

open Module Submodule MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem orthogonalLattice_covolume_sq (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (W : Submodule ℝ E)
    [IsZLattice ℝ (latticeSection Λ Wᗮ)]
    [DiscreteTopology (orthogonalLatticeImage Λ W)] [IsZLattice ℝ (orthogonalLatticeImage Λ W)] :
    ZLattice.covolume Λ ^ 2 = ZLattice.covolume (latticeSection Λ Wᗮ) ^ 2 *
      ZLattice.covolume (orthogonalLatticeImage Λ W) ^ 2 := by
  classical
  let bK := Free.chooseBasis ℤ (latticeSection Λ Wᗮ)
  let bP := Free.chooseBasis ℤ (orthogonalLatticeImage Λ W)
  obtain ⟨b, hbK, hbP⟩ := exists_orthogonal_lattice_split_basis Λ W bK bP
  let B := b.ofZLatticeBasis ℝ Λ
  let K := bK.ofZLatticeBasis ℝ (latticeSection Λ Wᗮ)
  let P := bP.ofZLatticeBasis ℝ (orthogonalLatticeImage Λ W)
  have hleft (i) : B (Sum.inl i) = (K i : E) := by
    simpa only [B, K, Basis.ofZLatticeBasis_apply] using hbK i
  have hspan : span ℝ (Set.range (fun i => B (Sum.inl i))) = Wᗮ := by
    rw [show (fun i => B (Sum.inl i)) = (fun i => (K i : E)) from funext hleft]
    change span ℝ (Set.range (Wᗮ.subtype ∘ K)) = Wᗮ
    rw [Set.range_comp, ← Submodule.map_span, K.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  have hright (j) : B (Sum.inr j) - Wᗮ.starProjection (B (Sum.inr j)) = (P j : E) := by
    have hp : W.starProjection (B (Sum.inr j)) = (P j : E) := by
      simpa only [B, P, Basis.ofZLatticeBasis_apply, Submodule.coe_orthogonalProjectionOnto_apply]
        using congrArg Subtype.val (hbP j)
    have hsum := W.starProjection_add_starProjection_orthogonal (B (Sum.inr j))
    rw [hp] at hsum
    exact (eq_sub_iff_add_eq.mpr hsum).symm
  have hKGram : (Matrix.gram ℝ (fun i => B (Sum.inl i))).det =
      ZLattice.covolume (latticeSection Λ Wᗮ) ^ 2 := by
    have hg : Matrix.gram ℝ (fun i => B (Sum.inl i)) = Matrix.gram ℝ K := by
      ext i j
      simp only [Matrix.gram_apply, hleft]
      rfl
    rw [hg]
    exact (lattice_covolume_sq_eq_gram (latticeSection Λ Wᗮ) bK).symm
  have hPGram : (Matrix.gram ℝ (fun j => B (Sum.inr j) -
      Wᗮ.starProjection (B (Sum.inr j)))).det =
      ZLattice.covolume (orthogonalLatticeImage Λ W) ^ 2 := by
    have hg : Matrix.gram ℝ (fun j => B (Sum.inr j) - Wᗮ.starProjection (B (Sum.inr j))) =
        Matrix.gram ℝ P := by
      ext i j
      simp only [Matrix.gram_apply, hright]
      rfl
    rw [hg]
    exact (lattice_covolume_sq_eq_gram (orthogonalLatticeImage Λ W) bP).symm
  have hblock := gram_det_orthogonal_block B
  dsimp only at hblock
  rw [hspan, hKGram, hPGram] at hblock
  rw [lattice_covolume_sq_eq_gram Λ b]
  exact hblock

theorem orthogonalLattice_covolume (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (W : Submodule ℝ E)
    [IsZLattice ℝ (latticeSection Λ Wᗮ)]
    [DiscreteTopology (orthogonalLatticeImage Λ W)] [IsZLattice ℝ (orthogonalLatticeImage Λ W)] :
    ZLattice.covolume Λ = ZLattice.covolume (latticeSection Λ Wᗮ) *
      ZLattice.covolume (orthogonalLatticeImage Λ W) := by
  apply (sq_eq_sq₀ (ZLattice.covolume_pos Λ volume).le
    (mul_nonneg (ZLattice.covolume_pos (latticeSection Λ Wᗮ) volume).le
      (ZLattice.covolume_pos (orthogonalLatticeImage Λ W) volume).le)).mp
  simpa only [mul_pow] using orthogonalLattice_covolume_sq Λ W

end Erdos3

end

section

namespace Erdos3

open MeasureTheory Module _root_.Set

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype I]

theorem lattice_sheet_haar_formula (Λ : Submodule ℤ E) [DiscreteTopology Λ] [Countable Λ]
    (W : Submodule ℝ E) [IsZLattice ℝ (latticeSection Λ W)]
    (b : Basis I ℤ (latticeSection Λ W))
    (μ : Measure (W ⧸ (latticeSection Λ W).toAddSubgroup))
    [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    {Ω : Set E} (hΩm : MeasurableSet Ω)
    (hΩ : ∀ x ∈ Ω, ∀ y ∈ Ω, x - y ∈ Λ → x = y) :
    μ (⋃ z : orthogonalLatticeImage Λ Wᗮ,
      latticeSheetQuotient Λ W z '' {u | latticeSheetPoint W z.val u ∈ Ω}) =
      (∑' z : orthogonalLatticeImage Λ Wᗮ,
        volume {u : W | latticeSheetPoint W z.val u ∈ Ω}) /
          ENNReal.ofReal (ZLattice.covolume (latticeSection Λ W)) := by
  let : Countable (orthogonalLatticeImage Λ Wᗮ) :=
    (orthogonalLatticeProjection_surjective Λ Wᗮ).countable
  apply lattice_quotient_haar_countable_sheets (latticeSection Λ W) b μ
    (projectedLatticeShift Λ W) (fun z => {u | latticeSheetPoint W z.val u ∈ Ω})
  · intro z
    exact hΩm.preimage (continuous_subtype_val.add continuous_const).measurable
  · intro z u hu v hv h
    exact (latticeSheetQuotient_injective_on_region Λ W hΩ hu hv h).2
  · intro z w hzw
    apply Set.disjoint_left.mpr
    rintro q ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
    exact hzw (latticeSheetQuotient_injective_on_region Λ W hΩ hu hv he.symm).1

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.EuclideanJetTorus
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical

def coefficientIntegerLattice {K : Type*} {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) : AddSubgroup (CoefficientArray (K := K) U) where
  carrier := {x | ∀ s a, ∃ n : ℤ, (x s).val a = n}
  zero_mem' s a := ⟨0, by simp⟩
  add_mem' := by
    intro x y hx hy s a
    obtain ⟨n, hn⟩ := hx s a
    obtain ⟨m, hm⟩ := hy s a
    refine ⟨n + m, ?_⟩
    change (x s).val a + (y s).val a = ((n + m : ℤ) : ℝ)
    rw [hn, hm, Int.cast_add]
  neg_mem' := by
    intro x hx s a
    obtain ⟨n, hn⟩ := hx s a
    refine ⟨-n, ?_⟩
    change -(x s).val a = ((-n : ℤ) : ℝ)
    rw [hn, Int.cast_neg]

abbrev CoefficientTorus {K : Type*} {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) :=
  CoefficientArray (K := K) U ⧸ coefficientIntegerLattice U

theorem coefficientArrayFunctional_integral {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (x : CoefficientArray (K := K) U) (hx : x ∈ coefficientIntegerLattice U) :
    ∃ n : ℤ, coefficientArrayFunctional U frequency x = n := by
  change ∀ s a, ∃ n : ℤ, (x s).val a = n at hx
  choose z hz using hx
  refine ⟨∑ s : CoefficientSlot K m, ∑ a, frequency s.1 s.2.val a * z s a, ?_⟩
  change (∑ s : CoefficientSlot K m, ∑ a, (frequency s.1 s.2.val a : ℝ) * (x s).val a) = _
  simp only [hz, Int.cast_sum, Int.cast_mul]

noncomputable def coefficientTorusCharacter {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ) :
    CoefficientTorus (K := K) U → ℂ :=
  quotientLinearCharacter (coefficientIntegerLattice U) (coefficientArrayFunctional U frequency)
    (coefficientArrayFunctional_integral U frequency)

theorem coefficientTorusCharacter_mk {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (x : CoefficientArray (K := K) U) :
    coefficientTorusCharacter U frequency (QuotientAddGroup.mk' (coefficientIntegerLattice U) x) =
      CircleFourier.character (coefficientArrayFunctional U frequency x : CircleFourier.Circle) := rfl

theorem coefficientTorusCharacter_integrable {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (μ : Measure (CoefficientTorus (K := K) U)) [IsFiniteMeasure μ] :
    Integrable (coefficientTorusCharacter U frequency) μ :=
  quotientLinearCharacter_integrable _ _ _
    (coefficientArrayFunctional U frequency).continuous_of_finiteDimensional μ

theorem coefficientTorusCharacter_integral {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [MeasurableSpace (CoefficientTorus (K := K) U)] [MeasurableAdd₂ (CoefficientTorus (K := K) U)]
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ] :
    (∫ x, coefficientTorusCharacter U frequency x ∂μ) =
      if affineCoefficientModeTrivial U frequency then 1 else 0 := by
  rw [coefficientTorusCharacter, quotientLinearCharacter_integral,
    coefficientArrayFunctional_eq_zero_iff_trivial]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

abbrev CoefficientCoordinateTori {K : Type*} {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) :=
  ∀ s : CoefficientSlot K m, SubspaceArrayTorus Unit (U s.1)

def coefficientCoordinateArray {K : Type*} {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (s : CoefficientSlot K m) :
    CoefficientArray (K := K) U →ₗ[ℝ] (Unit → U s.1) where
  toFun x _ := x s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def coefficientCoordinateTorus {K : Type*} {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) :
    CoefficientTorus (K := K) U →+ CoefficientCoordinateTori (K := K) U :=
  AddMonoidHom.pi (fun s => QuotientAddGroup.map (coefficientIntegerLattice U)
    (subspaceArrayIntegerLattice Unit (U s.1)) (coefficientCoordinateArray U s).toAddMonoidHom
    (fun _x hx _ a => hx s a))

theorem coefficientCoordinateTorus_mk {K : Type*} {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (x : CoefficientArray (K := K) U)
    (s : CoefficientSlot K m) :
    coefficientCoordinateTorus U (QuotientAddGroup.mk' (coefficientIntegerLattice U) x) s =
      QuotientAddGroup.mk' (subspaceArrayIntegerLattice Unit (U s.1)) (fun _ => x s) := rfl

theorem coefficientCoordinateTorus_surjective {K : Type*} {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) :
    Function.Surjective (coefficientCoordinateTorus (K := K) U) := by
  intro y
  choose v hv using fun s => QuotientAddGroup.mk'_surjective
    (subspaceArrayIntegerLattice Unit (U s.1)) (y s)
  refine ⟨QuotientAddGroup.mk' (coefficientIntegerLattice U) (fun s => v s ()), ?_⟩
  funext s
  rw [coefficientCoordinateTorus_mk]
  have he : (fun _ : Unit => v s ()) = v s := funext (fun u => by cases u; rfl)
  rw [he, hv s]

theorem coefficientCoordinateTorus_continuous {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ)) :
    Continuous (coefficientCoordinateTorus (K := K) U) := by
  apply continuous_pi
  intro s
  apply (QuotientAddGroup.isQuotientMap_mk (coefficientIntegerLattice U)).continuous_iff.mpr
  exact QuotientAddGroup.continuous_mk.comp (coefficientCoordinateArray U s).continuous_of_finiteDimensional

theorem coefficientCoordinateTori_compact {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := K) U)] :
    CompactSpace (CoefficientCoordinateTori (K := K) U) := by
  have h := isCompact_univ.image (coefficientCoordinateTorus_continuous (K := K) U)
  rw [Set.image_univ, Set.range_eq_univ.mpr (coefficientCoordinateTorus_surjective U)] at h
  exact ⟨h⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

def coefficientLayerArray {K : Type*} {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (j : Fin m) :
    CoefficientArray (K := K) U →ₗ[ℝ] (BoundedCoefficientExponent K (j.val + 1) → U j) where
  toFun x d := x ⟨j, d⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coefficientLayerArray_preserves_lattice {K : Type*} {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (j : Fin m)
    (x : CoefficientArray (K := K) U) (hx : x ∈ coefficientIntegerLattice U) :
    coefficientLayerArray U j x ∈ subspaceArrayIntegerLattice
      (BoundedCoefficientExponent K (j.val + 1)) (U j) := fun d a => hx ⟨j, d⟩ a

def coefficientLayerTorus {K : Type*} {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (j : Fin m) :
    CoefficientTorus (K := K) U →+
      SubspaceArrayTorus (BoundedCoefficientExponent K (j.val + 1)) (U j) :=
  QuotientAddGroup.map (coefficientIntegerLattice U)
    (subspaceArrayIntegerLattice (BoundedCoefficientExponent K (j.val + 1)) (U j))
    (coefficientLayerArray U j).toAddMonoidHom (coefficientLayerArray_preserves_lattice U j)

theorem coefficientLayerTorus_mk {K : Type*} {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (j : Fin m) (x : CoefficientArray (K := K) U) :
    coefficientLayerTorus U j (QuotientAddGroup.mk' (coefficientIntegerLattice U) x) =
      QuotientAddGroup.mk' (subspaceArrayIntegerLattice
        (BoundedCoefficientExponent K (j.val + 1)) (U j)) (coefficientLayerArray U j x) := rfl

theorem coefficientLayerTorus_continuous {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (j : Fin m) :
    Continuous (coefficientLayerTorus (K := K) U j) := by
  apply (QuotientAddGroup.isQuotientMap_mk (coefficientIntegerLattice U)).continuous_iff.mpr
  exact QuotientAddGroup.continuous_mk.comp (coefficientLayerArray U j).continuous_of_finiteDimensional

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module

instance coefficientIntegerLattice_closed {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) :
    IsClosed (coefficientIntegerLattice (K := K) U : Set (CoefficientArray (K := K) U)) := by
  change IsClosed {x : CoefficientArray (K := K) U | ∀ s a, ∃ n : ℤ, (x s).val a = n}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro s
  apply isClosed_iInter
  intro a
  have h₁ : Continuous (fun x : CoefficientArray (K := K) U => x s) := continuous_apply s
  have h₂ : Continuous (fun x : CoefficientArray (K := K) U => (x s).val) :=
    continuous_subtype_val.comp h₁
  have h₃ : Continuous (fun x : CoefficientArray (K := K) U => (x s).val a) :=
    (continuous_apply a).comp h₂
  have h : IsClosed {x : CoefficientArray (K := K) U | ∃ n : ℤ, (n : ℝ) = (x s).val a} :=
    Real.isClosedEmbedding_intCast.isClosed_range.preimage h₃
  simpa only [eq_comm] using h

theorem coefficientTorus_compact_of_basis {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    {B : Fin m → Type*} [∀ j, Fintype (B j)]
    (b : ∀ j, Basis (B j) ℝ (U j))
    (hb : ∀ j i a, ∃ n : ℤ, (b j i).val a = n) :
    CompactSpace (CoefficientTorus (K := K) U) := by
  classical
  apply compact_quotient_of_integral_basis (coefficientIntegerLattice U)
    (Pi.basis (fun s : CoefficientSlot K m => b s.1))
  rintro ⟨s, i⟩ t a
  simp only [Pi.basis_apply]
  by_cases hts : t = s
  · subst t
    simpa only [Pi.single_eq_same] using hb s.1 i a
  · exact ⟨0, by simp [Pi.single_eq_of_ne hts]⟩

noncomputable def coefficientTorusHaar {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    {B : Fin m → Type*} [∀ j, Fintype (B j)]
    (b : ∀ j, Basis (B j) ℝ (U j))
    (hb : ∀ j i a, ∃ n : ℤ, (b j i).val a = n) : Measure (CoefficientTorus (K := K) U) := by
  letI := coefficientTorus_compact_of_basis (K := K) U b hb
  exact probabilityAddHaar _

instance coefficientTorusHaar_probability {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    {B : Fin m → Type*} [∀ j, Fintype (B j)]
    (b : ∀ j, Basis (B j) ℝ (U j))
    (hb : ∀ j i a, ∃ n : ℤ, (b j i).val a = n) :
    IsProbabilityMeasure (coefficientTorusHaar (K := K) U b hb) := by
  let _ := coefficientTorus_compact_of_basis (K := K) U b hb
  exact probabilityAddHaar_probability _

instance coefficientTorusHaar_invariant {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    {B : Fin m → Type*} [∀ j, Fintype (B j)]
    (b : ∀ j, Basis (B j) ℝ (U j))
    (hb : ∀ j i a, ∃ n : ℤ, (b j i).val a = n) :
    (coefficientTorusHaar (K := K) U b hb).IsAddLeftInvariant := by
  let _ := coefficientTorus_compact_of_basis (K := K) U b hb
  exact probabilityAddHaar_invariant _

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

noncomputable def affineSampleCoefficientArray {I K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ))
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ)) (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (b : Option K → I → ℝ) : CoefficientArray (K := K) U :=
  fun s => coefficients (substitute (affineParameterSubstitution b)
    (restrictCoefficients (U s.1) (p s.1) (hm s.1))) s.2.val

theorem affineSampleCoefficientArray_val {I K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ))
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ)) (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (b : Option K → I → ℝ) (s : CoefficientSlot K m) :
    (affineSampleCoefficientArray U p hm b s).val =
      coefficients (substitute (affineParameterSubstitution b) (p s.1)) s.2.val := by
  change (U s.1).subtype (coefficients _ s.2.val) = _
  rw [← coefficients_map, map_substitute, map_restrictCoefficients]

theorem coefficientArrayFunctional_sample {I K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ)) (hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j) (b : Option K → I → ℝ) :
    coefficientArrayFunctional U frequency (affineSampleCoefficientArray U p hm b) =
      ∑ j, affineModeLift (coefficientFunctional (fun d a => (frequency j d a : ℝ)))
        (substitute (fun u => rowPolynomial (fun k => b k u)) (p j)) := by
  change (∑ s : CoefficientSlot K m, ∑ a,
    (frequency s.1 s.2.val a : ℝ) * (affineSampleCoefficientArray U p hm b s).val a) = _
  simp only [affineSampleCoefficientArray_val, CoefficientSlot, Fintype.sum_sigma,
    affineModeLift_substitute]
  apply Finset.sum_congr rfl
  intro j _
  exact (coefficientFunctional_bounded_expansion (fun d a => (frequency j d a : ℝ)) (h := j.val + 1) _
    (degreeLE_substitute_affine _ (affineParameterSubstitution_degree b) (p j) (hp j))).symm

noncomputable def affineSampleCoefficientTorus {I K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ))
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ)) (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (b : Option K → I → ℝ) : CoefficientTorus (K := K) U :=
  QuotientAddGroup.mk' (coefficientIntegerLattice U) (affineSampleCoefficientArray U p hm b)

theorem coefficientTorusCharacter_sample {I K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ)) (hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j) (b : Option K → I → ℝ) :
    coefficientTorusCharacter U frequency (affineSampleCoefficientTorus U p hm b) =
      layeredCoefficientCharacter
        (fun j => affineModeLift (coefficientFunctional (fun d a => (frequency j d a : ℝ)))) p b := by
  rw [affineSampleCoefficientTorus, coefficientTorusCharacter_mk, coefficientArrayFunctional_sample U frequency p hp hm]
  rfl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

theorem integerMatrixTorusMap_continuous {I S J : Type*} [Fintype I] [Fintype J]
    (U : Submodule ℝ (J → ℝ)) (E : Matrix S I ℤ) :
    Continuous (integerMatrixTorusMap U E) := by
  apply (QuotientAddGroup.isQuotientMap_mk (subspaceArrayIntegerLattice I U)).continuous_iff.mpr
  exact QuotientAddGroup.continuous_mk.comp
    (matrixModuleAction (W := U) (fun s i => (E s i : ℝ))).continuous_of_finiteDimensional

namespace VectorPolynomial

abbrev SiteTorus (S : Type*) {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) := ∀ j, SubspaceArrayTorus S (U j)

noncomputable def coefficientSiteTorusMap {K S : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ)) (site : S → K → ℤ) :
    CoefficientTorus (K := K) U →+ SiteTorus S U :=
  AddMonoidHom.pi (fun j => (integerMatrixTorusMap (U j) (boundedSiteMatrix (j.val + 1) site)).comp
    (coefficientLayerTorus U j))

theorem coefficientSiteTorusMap_mk {K S : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ)) (site : S → K → ℤ)
    (x : CoefficientArray (K := K) U) (j : Fin m) :
    coefficientSiteTorusMap U site (QuotientAddGroup.mk' (coefficientIntegerLattice U) x) j =
      QuotientAddGroup.mk' (subspaceArrayIntegerLattice S (U j))
        (matrixModuleAction (fun s d => (boundedSiteMatrix (j.val + 1) site s d : ℝ))
          (coefficientLayerArray U j x)) := rfl

theorem coefficientSiteTorusMap_continuous {K S : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (site : S → K → ℤ) :
    Continuous (coefficientSiteTorusMap U site) :=
  continuous_pi (fun j => (integerMatrixTorusMap_continuous _ _).comp
    (coefficientLayerTorus_continuous U j))

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

def zeroCoefficientExponent (K : Type*) (h : ℕ) : BoundedCoefficientExponent K h :=
  ⟨0, by simp⟩

noncomputable def constantCoefficientTorus {K J : Type*} (U : Submodule ℝ (J → ℝ)) (h : ℕ) :
    SubspaceArrayTorus Unit U →+ SubspaceArrayTorus (BoundedCoefficientExponent K h) U :=
  integerMatrixTorusMap U (Matrix.of (fun d _ => if d = zeroCoefficientExponent K h then 1 else 0))

theorem constantCoefficientTorus_mk {K J : Type*} (U : Submodule ℝ (J → ℝ)) (h : ℕ)
    (x : Unit → U) :
    constantCoefficientTorus (K := K) U h (QuotientAddGroup.mk' (subspaceArrayIntegerLattice Unit U) x) =
      QuotientAddGroup.mk' (subspaceArrayIntegerLattice (BoundedCoefficientExponent K h) U)
        (fun d => if d = zeroCoefficientExponent K h then x () else 0) := by
  rw [constantCoefficientTorus, integerMatrixTorusMap_mk]
  congr 1
  funext d
  change (∑ _u : Unit, ((if d = zeroCoefficientExponent K h then 1 else 0 : ℤ) : ℝ) • x _u) = _
  by_cases hd : d = zeroCoefficientExponent K h <;> simp [hd]

theorem constantCoefficientTorus_continuous {K J : Type*} [Fintype J]
    (U : Submodule ℝ (J → ℝ)) (h : ℕ) :
    Continuous (constantCoefficientTorus (K := K) U h) := integerMatrixTorusMap_continuous _ _

theorem oneSite_constantCoefficientTorus {K J : Type*} [Fintype K]
    (U : Submodule ℝ (J → ℝ)) (h : ℕ) (t : K → ℤ) (c : SubspaceArrayTorus Unit U) :
    integerMatrixTorusMap U (boundedSiteMatrix h (fun _ : Unit => t))
      (constantCoefficientTorus U h c) = c := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (subspaceArrayIntegerLattice Unit U) c
  rw [constantCoefficientTorus_mk, integerMatrixTorusMap_mk]
  congr 1
  funext u
  change (∑ d : BoundedCoefficientExponent K h, (boundedSiteMatrix h (fun _ : Unit => t) u d : ℝ) •
    (if d = zeroCoefficientExponent K h then x () else 0)) = x u
  simp only [smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [boundedSiteMatrix, zeroCoefficientExponent]

theorem oneSite_add_constantCoefficientTorus {K J : Type*} [Fintype K]
    (U : Submodule ℝ (J → ℝ)) (h : ℕ) (t : K → ℤ) (c : SubspaceArrayTorus Unit U)
    (r : SubspaceArrayTorus (BoundedCoefficientExponent K h) U) :
    integerMatrixTorusMap U (boundedSiteMatrix h (fun _ : Unit => t))
      (constantCoefficientTorus U h c + r) =
      c + integerMatrixTorusMap U (boundedSiteMatrix h (fun _ : Unit => t)) r := by
  rw [map_add, oneSite_constantCoefficientTorus]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

open scoped BigOperators Matrix

theorem matrixModuleAction_surjective_of_period {I S W : Type*}
    [Fintype I] [Fintype S] [AddCommGroup W] [Module ℝ W]
    (E : Matrix S I ℤ) (a : ℤ) (ha : a ≠ 0)
    (hperiod : integerScalarLattice S a ≤ E.mulVecLin.range) :
    Function.Surjective (matrixModuleAction (W := W) (fun s i => (E s i : ℝ))) := by
  classical
  obtain ⟨n, hn⟩ := exists_integer_kernel_dual E a hperiod
  let e : S → I → ℤ := E
  let A : Matrix S I ℝ := Matrix.of (fun s i => (e s i : ℝ))
  let T : Matrix I S ℝ := fun i s => (n s i : ℝ) / a
  have hET : A * T = 1 := by
    ext s r
    have hsum : (∑ i, (n r i : ℝ) * (e s i : ℝ)) = if r = s then (a : ℝ) else 0 := by
      exact_mod_cast hn r s
    change (∑ i, (e s i : ℝ) * ((n r i : ℝ) / a)) = _
    have hswap : (∑ i, (e s i : ℝ) * ((n r i : ℝ) / a)) =
        (∑ i, (n r i : ℝ) * (e s i : ℝ)) / a := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hswap, hsum]
    by_cases hrs : r = s
    · subst r
      simp [ha]
    · simp [hrs, Ne.symm hrs]
  intro y
  refine ⟨matrixModuleAction T y, ?_⟩
  change matrixModuleAction A (matrixModuleAction T y) = y
  calc
    _ = matrixModuleAction (A * T) y := matrixModuleAction_mul A T y
    _ = matrixModuleAction (1 : Matrix S S ℝ) y := congrArg (fun M => matrixModuleAction M y) hET
    _ = y := by ext s; simp [matrixModuleAction_apply, Matrix.one_apply]

theorem integerMatrixTorusMap_surjective_of_period {I S J : Type*}
    [Fintype I] [Fintype S] (U : Submodule ℝ (J → ℝ))
    (E : Matrix S I ℤ) (a : ℤ) (ha : a ≠ 0)
    (hperiod : integerScalarLattice S a ≤ E.mulVecLin.range) :
    Function.Surjective (integerMatrixTorusMap U E) := by
  intro y
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective (subspaceArrayIntegerLattice S U) y
  obtain ⟨x, hx⟩ := matrixModuleAction_surjective_of_period (W := U) E a ha hperiod v
  refine ⟨QuotientAddGroup.mk' (subspaceArrayIntegerLattice I U) x, ?_⟩
  rw [integerMatrixTorusMap_mk, hx]

theorem integerMatrixTorusMap_comp {I S T J : Type*}
    [Fintype I] [Fintype S] (U : Submodule ℝ (J → ℝ))
    (A : Matrix T S ℤ) (B : Matrix S I ℤ) (x : SubspaceArrayTorus I U) :
    integerMatrixTorusMap U A (integerMatrixTorusMap U B x) =
      integerMatrixTorusMap U (A * B) x := by
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective (subspaceArrayIntegerLattice I U) x
  have hcast : Matrix.of (fun t s => (A t s : ℝ)) *
      Matrix.of (fun s i => (B s i : ℝ)) =
      Matrix.of (fun t i => ((A * B) t i : ℝ)) := by
    ext t i
    simp [Matrix.mul_apply]
  exact congrArg (QuotientAddGroup.mk' (subspaceArrayIntegerLattice T U))
    ((matrixModuleAction_mul (Matrix.of (fun t s => (A t s : ℝ)))
      (Matrix.of (fun s i => (B s i : ℝ))) v).trans
      (congrArg (fun M => matrixModuleAction M v) hcast))

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped Classical

abbrev BooleanJetTorus {m : ℕ} (O : Fin m → Type*) {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) := ∀ j, SubspaceArrayTorus (O j) (U j)

noncomputable def siteBooleanJetTorusMap {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} {O J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ))
    (rows : ∀ j, O j → Finset α) : SiteTorus (Finset α) U →+ BooleanJetTorus O U where
  toFun x j := integerMatrixTorusMap (U j) (booleanJetExtractionMatrix (rows j)) (x j)
  map_zero' := funext (fun j => map_zero (integerMatrixTorusMap (U j) _))
  map_add' x y := funext (fun j => map_add (integerMatrixTorusMap (U j) _) (x j) (y j))

theorem siteBooleanJetTorusMap_continuous {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} {O J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (rows : ∀ j, O j → Finset α) :
    Continuous (siteBooleanJetTorusMap U rows) :=
  continuous_pi (fun j => (integerMatrixTorusMap_continuous _ _).comp (continuous_apply j))

noncomputable def coefficientBooleanJetTorusMap {α K : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] {m : ℕ} {O J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (root : K → ℤ) (D : Matrix α K ℤ)
    (rows : ∀ j, O j → Finset α) : CoefficientTorus (K := K) U →+ BooleanJetTorus O U :=
  (siteBooleanJetTorusMap U rows).comp (coefficientSiteTorusMap U (integerAffineCube root D))

theorem coefficientBooleanJetTorusMap_mk {α K : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] {m : ℕ} {O J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (root : K → ℤ) (D : Matrix α K ℤ)
    (rows : ∀ j, O j → Finset α) (x : CoefficientArray (K := K) U) (j : Fin m) :
    coefficientBooleanJetTorusMap U root D rows
        (QuotientAddGroup.mk' (coefficientIntegerLattice U) x) j =
      QuotientAddGroup.mk' (subspaceArrayIntegerLattice (O j) (U j))
        (matrixModuleAction
          (fun o e => (boundedCoefficientJetMatrix root D (j.val + 1) (rows j) o e : ℝ))
          (coefficientLayerArray U j x)) := by
  change integerMatrixTorusMap (U j) (booleanJetExtractionMatrix (rows j))
    (integerMatrixTorusMap (U j) (boundedSiteMatrix (j.val + 1) (integerAffineCube root D))
      (QuotientAddGroup.mk' _ (coefficientLayerArray U j x))) = _
  rw [integerMatrixTorusMap_comp, booleanJetExtractionMatrix_mul_boundedSite]
  rfl

theorem coefficientBooleanJetTorusMap_continuous {α K : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] {m : ℕ} {O J : Fin m → Type*}
    [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (root : K → ℤ) (D : Matrix α K ℤ) (rows : ∀ j, O j → Finset α) :
    Continuous (coefficientBooleanJetTorusMap U root D rows) :=
  (siteBooleanJetTorusMap_continuous U rows).comp
    (coefficientSiteTorusMap_continuous U (integerAffineCube root D))

theorem coefficientBooleanJetTorusMap_surjective {α K : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] {m : ℕ} {O J : Fin m → Type*}
    [∀ j, Fintype (O j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (root : K → ℤ) (D : Matrix α K ℤ) (a : ℤ) (ha : a ≠ 0)
    (hperiod : integerScalarLattice α a ≤ D.mulVecLin.range)
    (rows : ∀ j, O j → Finset α) (hinj : ∀ j, Function.Injective (rows j))
    (hdegree : ∀ j o, (rows j o).card ≤ j.val + 1) :
    Function.Surjective (coefficientBooleanJetTorusMap U root D rows) := by
  intro y
  choose v hv using fun j => QuotientAddGroup.mk'_surjective
    (subspaceArrayIntegerLattice (O j) (U j)) (y j)
  choose c hc using fun j => matrixModuleAction_surjective_of_period (W := U j)
    (boundedCoefficientJetMatrix root D (j.val + 1) (rows j)) (a ^ (j.val + 1))
    (pow_ne_zero _ ha)
    (boundedCoefficientJetMatrix_period root D a hperiod (j.val + 1) (rows j)
      (hinj j) (hdegree j)) (v j)
  refine ⟨QuotientAddGroup.mk' (coefficientIntegerLattice U) (fun s => c s.1 s.2), ?_⟩
  funext j
  rw [coefficientBooleanJetTorusMap_mk]
  change QuotientAddGroup.mk' _ (matrixModuleAction _ (c j)) = y j
  rw [hc j, hv j]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

variable {m : ℕ} {O J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))

abbrev EuclideanJetLayers (O : Fin m → Type*) :=
  ∀ j : Fin m, O j → euclideanSubspace (U j) ⧸
    (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup

instance euclideanJetLayers_borel [∀ j, Fintype (O j)] : BorelSpace (EuclideanJetLayers U O) := by
  let : ∀ j, BorelSpace (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup) :=
    fun _ => QuotientAddGroup.borelSpace
  let : ∀ j, BorelSpace (O j → euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup) :=
    fun _ => Pi.borelSpace
  exact Pi.borelSpace

noncomputable def euclideanJetEquiv : BooleanJetTorus O U ≃+ EuclideanJetLayers U O where
  toFun x j o := (euclideanSubspaceTorusEquiv (U j)).symm (arrayCoordinateEquiv (U j) (x j) o)
  invFun y j := (arrayCoordinateEquiv (U j)).symm (fun o => euclideanSubspaceTorusEquiv (U j) (y j o))
  left_inv x := by
    funext j
    apply (arrayCoordinateEquiv (U j)).injective
    rw [AddEquiv.apply_symm_apply]
    funext o
    exact (euclideanSubspaceTorusEquiv (U j)).apply_symm_apply _
  right_inv y := by
    funext j o
    dsimp only
    rw [AddEquiv.apply_symm_apply]
    exact (euclideanSubspaceTorusEquiv (U j)).symm_apply_apply _
  map_add' x y := by
    funext j o
    simp only [map_add, Pi.add_apply]

theorem euclideanJetEquiv_continuous [∀ j, Fintype (O j)] :
    Continuous (euclideanJetEquiv (O := O) U) := by
  apply continuous_pi
  intro j
  apply continuous_pi
  intro o
  exact (euclideanSubspaceTorusEquiv_symm_continuous (U j)).comp
    ((continuous_apply o).comp ((arrayCoordinateEquiv_continuous (U j)).comp (continuous_apply j)))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CanonicalScalarSourceEnvelope
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

noncomputable def principalIntervalLength (K T γ : ℝ) : ℕ :=
  Nat.ceil (2 * γ * (K / T))

noncomputable def principalIntervalWeight (K T γ : ℝ) (x : Option Empty → ℝ) : ℝ :=
  (principalIntervalLength K T γ : ℝ) / (K / T) *
    normalizedIntegerInterpolation (K / T) (3 * γ / 2) (γ / 2)
      ((principalIntervalLength K T γ : ℝ) / (K / T) * x none)

variable {K T γ : ℝ} (hK : 0 < K) (hT : 0 < T) (hγ : 0 < γ)
variable (hlarge : 8 * (probabilityProfileLipschitz : ℝ) ≤ (γ / 2) * (K / T))

include hK hT hγ in
theorem principalIntervalLength_pos : 0 < principalIntervalLength K T γ := by
  apply Nat.ceil_pos.mpr
  positivity

include hK hT hγ hlarge in
theorem principalIntervalLength_bounds :
    2 * γ * (K / T) ≤ (principalIntervalLength K T γ : ℝ) ∧
      (principalIntervalLength K T γ : ℝ) ≤ 4 * γ * (K / T) := by
  have hP : (1 : ℝ) ≤ probabilityProfileLipschitz := probabilityProfileLipschitz_one_le
  have hwidth : 16 ≤ γ * (K / T) := by nlinarith
  have hc := Nat.ceil_lt_add_one (show 0 ≤ 2 * γ * (K / T) by positivity)
  constructor
  · exact Nat.le_ceil _
  · change (Nat.ceil (2 * γ * (K / T)) : ℝ) ≤ _
    nlinarith

theorem principalIntervalLength_support {k : ℤ}
    (hk : k ∈ (principalIntegerPMF K T γ hK hT hγ hlarge).support) :
    k ∈ Finset.Ico 0 (principalIntervalLength K T γ : ℤ) := by
  have hb := principalIntegerPMF_support hK hT hγ hlarge hk
  have he : T * (k : ℝ) / K = (k : ℝ) / (K / T) := by field_simp
  rw [he] at hb
  have hlo := (lt_div_iff₀ (div_pos hK hT)).mp hb.1
  have hhi := (div_lt_iff₀ (div_pos hK hT)).mp hb.2
  have hk0 : (0 : ℝ) ≤ k := (mul_pos hγ (div_pos hK hT)).le.trans hlo.le
  have hkL : (k : ℝ) < principalIntervalLength K T γ :=
    hhi.trans_le (Nat.le_ceil _)
  exact Finset.mem_Ico.mpr ⟨by exact_mod_cast hk0, by exact_mod_cast hkL⟩

theorem principalIntervalWeight_grid (k : ℤ) :
    principalIntervalWeight K T γ (fun _ => (k : ℝ) / principalIntervalLength K T γ) =
      (principalIntervalLength K T γ : ℝ) *
        (principalIntegerPMF K T γ hK hT hγ hlarge k).toReal := by
  have hL : (principalIntervalLength K T γ : ℝ) ≠ 0 :=
    by exact_mod_cast (Nat.ne_of_gt (principalIntervalLength_pos hK hT hγ))
  have hQ := (div_pos hK hT).ne'
  unfold principalIntervalWeight
  rw [show (principalIntervalLength K T γ : ℝ) / (K / T) *
      ((k : ℝ) / principalIntervalLength K T γ) = (k : ℝ) / (K / T) by field_simp]
  rw [normalizedIntegerInterpolation_grid (K / T) (3 * γ / 2) (γ / 2)
    (div_pos hK hT) (by positivity) hlarge k]
  change _ = (principalIntervalLength K T γ : ℝ) *
    (normalizedIntegerPMF (K / T) (3 * γ / 2) (γ / 2) _ _ _ k).toReal
  field_simp

include hK hT hγ hlarge in
theorem principalIntervalWeight_range (x : Option Empty → ℝ) :
    0 ≤ principalIntervalWeight K T γ x ∧ principalIntervalWeight K T γ x ≤ 16 := by
  have hL := principalIntervalLength_pos hK hT hγ
  have ha0 : 0 ≤ (principalIntervalLength K T γ : ℝ) / (K / T) := by positivity
  have ha : (principalIntervalLength K T γ : ℝ) / (K / T) ≤ 4 * γ :=
    (div_le_iff₀ (div_pos hK hT)).mpr (principalIntervalLength_bounds hK hT hγ hlarge).2
  have hb := normalizedIntegerInterpolation_range (K / T) (3 * γ / 2) (γ / 2)
    (div_pos hK hT) (by positivity) hlarge
      ((principalIntervalLength K T γ : ℝ) / (K / T) * x none)
  constructor
  · exact mul_nonneg ha0 hb.1
  · calc
      principalIntervalWeight K T γ x ≤
          ((principalIntervalLength K T γ : ℝ) / (K / T)) * (2 / (γ / 2)) :=
        mul_le_mul_of_nonneg_left hb.2 ha0
      _ ≤ (4 * γ) * (2 / (γ / 2)) :=
        mul_le_mul_of_nonneg_right ha (by positivity)
      _ = 16 := by field_simp; ring

include hK hT hγ hlarge in
theorem principalIntervalWeight_lipschitz :
    LipschitzWith (128 * probabilityProfileLipschitz) (principalIntervalWeight K T γ) := by
  let a : ℝ := (principalIntervalLength K T γ : ℝ) / (K / T)
  have hL := principalIntervalLength_pos hK hT hγ
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have ha : a ≤ 4 * γ :=
    (div_le_iff₀ (div_pos hK hT)).mpr (principalIntervalLength_bounds hK hT hγ hlarge).2
  have hcoef : a ^ 2 * (2 * (probabilityProfileLipschitz : ℝ) / (γ / 2) ^ 2) ≤
      128 * (probabilityProfileLipschitz : ℝ) := by
    calc
      _ ≤ (4 * γ) ^ 2 * (2 * (probabilityProfileLipschitz : ℝ) / (γ / 2) ^ 2) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha0 ha 2) (by positivity)
      _ = _ := by field_simp; ring
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hxy : |x none - y none| ≤ dist x y := by
    simpa only [Real.dist_eq] using dist_le_pi_dist x y none
  have hb := normalizedIntegerInterpolation_lipschitz_bound (K / T) (3 * γ / 2) (γ / 2)
    (div_pos hK hT) (by positivity) hlarge (a * x none) (a * y none)
  rw [Real.dist_eq]
  change |a * normalizedIntegerInterpolation (K / T) (3 * γ / 2) (γ / 2) (a * x none) -
    a * normalizedIntegerInterpolation (K / T) (3 * γ / 2) (γ / 2) (a * y none)| ≤
      (128 * (probabilityProfileLipschitz : ℝ)) * dist x y
  rw [← mul_sub, abs_mul, abs_of_nonneg ha0]
  calc
    _ ≤ a * ((2 * (probabilityProfileLipschitz : ℝ) / (γ / 2) ^ 2) *
        |a * x none - a * y none|) := mul_le_mul_of_nonneg_left hb ha0
    _ = (a ^ 2 * (2 * (probabilityProfileLipschitz : ℝ) / (γ / 2) ^ 2)) *
        |x none - y none| := by rw [← mul_sub, abs_mul, abs_of_nonneg ha0]; ring
    _ ≤ (128 * (probabilityProfileLipschitz : ℝ)) * dist x y :=
      mul_le_mul hcoef hxy (abs_nonneg _) (by positivity)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

theorem paddedResidueDensityCap_mono (I : Type*) [Fintype I] {M N : ℕ} (hMN : M ≤ N) :
    paddedResidueDensityCap I M ≤ paddedResidueDensityCap I N := by
  unfold paddedResidueDensityCap scalarCubeResidueDensityCap
  gcongr

theorem ScalarCubePrimitiveBudget.mono {I : Type*} [Fintype I] [DecidableEq I]
    {s : NormalizedScalarCubeSource I} {A : ℝ≥0} {U V : ℝ}
    (h : ScalarCubePrimitiveBudget s A U) (hUV : U ≤ V) : ScalarCubePrimitiveBudget s A V :=
  ⟨h.one_le.trans hUV, h.dimension_le.trans hUV, h.modulus_le.trans hUV,
    h.weight_le.trans hUV, h.weightLipschitz_le.trans hUV, h.boundary_le.trans hUV,
    h.grid_le.trans hUV, h.derivative_le.trans hUV, h.density_le.trans hUV⟩

noncomputable def scalarCubePrimitiveEnvelope (I : Type*) [Fintype I]
    (A B T : ℝ≥0) (M : ℕ) : ℝ :=
  let q := (Fintype.card I : ℝ) + 1
  let V := (2 * q) ^ (Fintype.card I + 1)
  1 + q + M + B + T + 4 * V * ((2 : ℝ) ^ Fintype.card I) ^ 2 +
    2 * scalarCubeGridBoundaryConstant I * V + scalarCubeCutoffDerivativeNumerator I A +
      paddedResidueDensityCap I M

theorem scalarCubePrimitiveBudget_of_raw_bounds {I : Type*} [Fintype I] [DecidableEq I]
    (s : NormalizedScalarCubeSource I) (A B T : ℝ≥0) (M : ℕ)
    (hM : s.modulusBound ≤ M) (hB : s.weightBound ≤ B) (hT : s.weightLipschitz ≤ T) :
    ScalarCubePrimitiveBudget s A (scalarCubePrimitiveEnvelope I A B T M) := by
  let q := (Fintype.card I : ℝ) + 1
  let V := (2 * q) ^ (Fintype.card I + 1)
  let X := 4 * V * ((2 : ℝ) ^ Fintype.card I) ^ 2
  let Y := 2 * scalarCubeGridBoundaryConstant I * V
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hX : 0 ≤ X := by dsimp only [X, V]; positivity
  have hY : 0 ≤ Y := by dsimp only [Y, V, scalarCubeGridBoundaryConstant]; positivity
  have hZ : 0 ≤ scalarCubeCutoffDerivativeNumerator I A := by
    unfold scalarCubeCutoffDerivativeNumerator; positivity
  have hP : 0 ≤ paddedResidueDensityCap I M := by
    unfold paddedResidueDensityCap scalarCubeResidueDensityCap; positivity
  have hparts :
      1 ≤ scalarCubePrimitiveEnvelope I A B T M ∧
      q ≤ scalarCubePrimitiveEnvelope I A B T M ∧
      (M : ℝ) ≤ scalarCubePrimitiveEnvelope I A B T M ∧
      (B : ℝ) ≤ scalarCubePrimitiveEnvelope I A B T M ∧
      (T : ℝ) ≤ scalarCubePrimitiveEnvelope I A B T M ∧
      X ≤ scalarCubePrimitiveEnvelope I A B T M ∧
      Y ≤ scalarCubePrimitiveEnvelope I A B T M ∧
      scalarCubeCutoffDerivativeNumerator I A ≤ scalarCubePrimitiveEnvelope I A B T M ∧
      paddedResidueDensityCap I M ≤ scalarCubePrimitiveEnvelope I A B T M := by
    change 1 ≤ 1 + q + M + B + T + X + Y + _ + _ ∧ _
    dsimp only [scalarCubePrimitiveEnvelope]
    change 1 ≤ 1 + q + M + B + T + X + Y + _ + _ ∧
      q ≤ 1 + q + M + B + T + X + Y + _ + _ ∧
      (M : ℝ) ≤ 1 + q + M + B + T + X + Y + _ + _ ∧
      (B : ℝ) ≤ 1 + q + M + B + T + X + Y + _ + _ ∧
      (T : ℝ) ≤ 1 + q + M + B + T + X + Y + _ + _ ∧
      X ≤ 1 + q + M + B + T + X + Y + _ + _ ∧
      Y ≤ 1 + q + M + B + T + X + Y + _ + _ ∧
      scalarCubeCutoffDerivativeNumerator I A ≤ 1 + q + M + B + T + X + Y + _ + _ ∧
      paddedResidueDensityCap I M ≤ 1 + q + M + B + T + X + Y + _ + _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith only [hq, hX, hY, hZ, hP, Nat.cast_nonneg (α := ℝ) M, B.coe_nonneg, T.coe_nonneg]
  obtain ⟨h1, hq', hM', hB', hT', hX', hY', hZ', hP'⟩ := hparts
  have hvol : scalarCubeDomainDensity I ≤ V := scalarCubeDomainDensity_le_power I
  have hboundary : scalarCubeBoundaryConstant I ≤ X := by
    unfold scalarCubeBoundaryConstant
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvol (by norm_num)) (by positivity)
  have hgrid : 2 * scalarCubeGridBoundaryConstant I / volume.real (scalarCubeDomain I) ≤ Y := by
    have hh := mul_le_mul_of_nonneg_left hvol
      (show 0 ≤ 2 * scalarCubeGridBoundaryConstant I by unfold scalarCubeGridBoundaryConstant; positivity)
    simpa only [scalarCubeDomainDensity, div_eq_mul_inv, Y] using hh
  refine ⟨h1, hq', ?_, ?_, ?_, hboundary.trans hX', hgrid.trans hY', hZ', ?_⟩
  · exact (by exact_mod_cast hM : (s.modulusBound : ℝ) ≤ M).trans hM'
  · exact (by exact_mod_cast hB : (s.weightBound : ℝ) ≤ B).trans hB'
  · exact (by exact_mod_cast hT : (s.weightLipschitz : ℝ) ≤ T).trans hT'
  · exact (paddedResidueDensityCap_mono I hM).trans hP'

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem scalarCubePrimitiveEnvelope_nonneg (I : Type*) [Fintype I]
    (A B T : ℝ≥0) (M : ℕ) : 0 ≤ scalarCubePrimitiveEnvelope I A B T M := by
  unfold scalarCubePrimitiveEnvelope scalarCubeGridBoundaryConstant
    scalarCubeCutoffDerivativeNumerator paddedResidueDensityCap scalarCubeResidueDensityCap
  positivity

theorem scalarCubePrimitiveEnvelope_mono (I : Type*) [Fintype I] (A : ℝ≥0)
    {B B' T T' : ℝ≥0} {M N : ℕ} (hB : B ≤ B') (hT : T ≤ T') (hM : M ≤ N) :
    scalarCubePrimitiveEnvelope I A B T M ≤ scalarCubePrimitiveEnvelope I A B' T' N := by
  have hB' : (B : ℝ) ≤ B' := hB
  have hT' : (T : ℝ) ≤ T' := hT
  have hM' : (M : ℝ) ≤ N := Nat.cast_le.mpr hM
  have hc := paddedResidueDensityCap_mono I hM
  dsimp only [scalarCubePrimitiveEnvelope]
  linarith only [hB', hT', hM', hc]

theorem paddedResidueDensityCap_scale (I : Type*) [Fintype I] (M : ℕ) :
    paddedResidueDensityCap I M =
      paddedResidueDensityCap I 1 * (M : ℝ) ^ (Fintype.card I + 1) := by
  simp only [paddedResidueDensityCap, scalarCubeResidueDensityCap, Nat.cast_one, mul_one, mul_pow]
  ring

theorem scalarCubePrimitiveEnvelope_split (I : Type*) [Fintype I]
    (A B T : ℝ≥0) (M : ℕ) :
    scalarCubePrimitiveEnvelope I A B T M =
      scalarCubePrimitiveEnvelope I A B T 0 + M + paddedResidueDensityCap I M := by
  simp only [scalarCubePrimitiveEnvelope, paddedResidueDensityCap, scalarCubeResidueDensityCap,
    Nat.cast_zero, mul_zero, zero_pow (Nat.succ_ne_zero _), add_zero]
  ring

theorem scalarCubePrimitiveEnvelope_le_scaled (I : Type*) [Fintype I]
    (A B T : ℝ≥0) {M : ℕ} (hM : 1 ≤ M) :
    scalarCubePrimitiveEnvelope I A B T M ≤
      scalarCubePrimitiveEnvelope I A B T 1 * (M : ℝ) ^ (Fintype.card I + 1) := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hpow : (1 : ℝ) ≤ (M : ℝ) ^ (Fintype.card I + 1) := one_le_pow₀ hM'
  have hMp : (M : ℝ) ≤ (M : ℝ) ^ (Fintype.card I + 1) := by
    calc
      _ = 1 * (M : ℝ) := (one_mul _).symm
      _ ≤ (M : ℝ) ^ Fintype.card I * M :=
        mul_le_mul_of_nonneg_right (one_le_pow₀ hM') (Nat.cast_nonneg _)
      _ = _ := (pow_succ _ _).symm
  have hzero := scalarCubePrimitiveEnvelope_nonneg I A B T 0
  have hc : scalarCubePrimitiveEnvelope I A B T 0 ≤
      scalarCubePrimitiveEnvelope I A B T 0 * (M : ℝ) ^ (Fintype.card I + 1) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow hzero
  calc
    _ = scalarCubePrimitiveEnvelope I A B T 0 + M +
        paddedResidueDensityCap I 1 * (M : ℝ) ^ (Fintype.card I + 1) := by
      rw [scalarCubePrimitiveEnvelope_split I A B T M, paddedResidueDensityCap_scale]
    _ ≤ scalarCubePrimitiveEnvelope I A B T 0 * (M : ℝ) ^ (Fintype.card I + 1) +
        (M : ℝ) ^ (Fintype.card I + 1) +
        paddedResidueDensityCap I 1 * (M : ℝ) ^ (Fintype.card I + 1) := by
      gcongr
    _ = _ := by rw [scalarCubePrimitiveEnvelope_split I A B T 1]; push_cast; ring

theorem scalarCubePrimitiveEnvelope_eq_of_card
    (I J : Type*) [Fintype I] [Fintype J] (h : Fintype.card I = Fintype.card J)
    (A B T : ℝ≥0) (M : ℕ) :
    scalarCubePrimitiveEnvelope I A B T M = scalarCubePrimitiveEnvelope J A B T M := by
  simp only [scalarCubePrimitiveEnvelope, scalarCubeGridBoundaryConstant,
    scalarCubeCutoffDerivativeNumerator, paddedResidueDensityCap, scalarCubeResidueDensityCap,
    Fintype.card_prod, Fintype.card_bool, Fintype.card_finset, h]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

noncomputable def normalizedUniformCubeSource (I : Type*) [Fintype I] [DecidableEq I]
    (L M : ℕ) (hL : 0 < L) (m : Option I → ℕ) (r : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M) (hsize : (Fintype.card I + 1) * M ≤ L) :
    NormalizedScalarCubeSource I where
  length := L
  modulusBound := M
  length_pos := hL
  modulus := m
  residue := r
  modulus_pos := hm
  modulus_le := hmM
  size := hsize
  weight := fun _ => 1
  weightBound := 1
  weightLipschitz := 0
  weightBound_pos := by norm_num
  weight_range := fun _ => by norm_num
  weight_lipschitz := LipschitzWith.const 1
  normalized := (scalarCubeResidueWeights I L M hL m r hm hmM hsize).mean_const 1

theorem normalizedUniformCubeSource_mean (I : Type*) [Fintype I] [DecidableEq I]
    (L M : ℕ) (hL : 0 < L) (m : Option I → ℕ) (r : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M) (hsize : (Fintype.card I + 1) * M ≤ L)
    (f : IntegerScalarCubeBox I L → ℝ) :
    (normalizedUniformCubeSource I L M hL m r hm hmM hsize).source.mean f =
      (scalarCubeResidueWeights I L M hL m r hm hmM hsize).mean f := by
  simp only [NormalizedScalarCubeSource.source, NormalizedScalarCubeSource.baseLaw,
    normalizedUniformCubeSource, FiniteProbabilityWeights.reweight, FiniteProbabilityWeights.mean, mul_one]
  rfl

theorem normalizedUniformCubeSource_primitive (I : Type*) [Fintype I] [DecidableEq I]
    (L M : ℕ) (hL : 0 < L) (m : Option I → ℕ) (r : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M) (hsize : (Fintype.card I + 1) * M ≤ L) (A : ℝ≥0) :
    ScalarCubePrimitiveBudget (normalizedUniformCubeSource I L M hL m r hm hmM hsize) A
      (scalarCubePrimitiveEnvelope I A 1 0 M) :=
  scalarCubePrimitiveBudget_of_raw_bounds _ A 1 0 M le_rfl le_rfl le_rfl

theorem normalizedUniformCubeSource_translated_mean (q L M : ℕ) (c : ℤ) (hL : 0 < L)
    (m : Option (Fin q) → ℕ) (r : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M) (hsize : (Fintype.card (Fin q) + 1) * M ≤ L)
    (f : (Option (Fin q) → ℤ) → ℝ) :
    (normalizedUniformCubeSource (Fin q) L M hL m (shiftScalarCubeResidues c m r) hm hmM hsize).source.mean
      (fun x => f (shiftScalarCube c (fun i => (x i : ℤ)))) =
        𝔼 p : TranslatedResidueSupportedCube q L c m r, f (supportedCubeCoordinates p.val.val) := by
  apply (normalizedUniformCubeSource_mean (Fin q) L M hL m (shiftScalarCubeResidues c m r) hm hmM hsize
    (fun x => f (shiftScalarCube c (fun i => (x i : ℤ))))).trans
  rw [scalarCubeResidueWeights_mean]
  apply Fintype.expect_equiv (shiftedScalarCubeResidueEquiv q L c m r)
  intro x
  rw [shiftedScalarCubeResidueEquiv_coordinates]

noncomputable def normalizedProgressionCubeSource (q m H : ℕ) (c : ℤ)
    (hL : 0 < m * H) (hm : 0 < m) (hsize : (q + 1) * m ≤ m * H) : NormalizedScalarCubeSource (Fin q) :=
  normalizedUniformCubeSource (Fin q) (m * H) m hL (fun _ => m)
    (shiftScalarCubeResidues c (fun _ => m) (progressionCubeResidues q m c))
    (fun _ => hm) (fun _ => le_rfl) (by simpa only [Fintype.card_fin] using hsize)

theorem normalizedProgressionCubeSource_mean (q m H : ℕ) (c : ℤ)
    (hL : 0 < m * H) (hm : 0 < m) (hsize : (q + 1) * m ≤ m * H)
    (f : (Option (Fin q) → ℤ) → ℝ) :
    (normalizedProgressionCubeSource q m H c hL hm hsize).source.mean
      (fun x => f (shiftScalarCube c (fun i => (x i : ℤ)))) =
        𝔼 p : SupportedCube q (integerProgressionSupport c (m : ℤ) H : Set ℤ), f (supportedCubeCoordinates p.val) := by
  unfold normalizedProgressionCubeSource
  rw [normalizedUniformCubeSource_translated_mean]
  exact (Fintype.expect_equiv (progressionResidueSupportedCubeEquiv q m H c hm) _ _ (fun _ => rfl)).symm

theorem normalizedProgressionCubeSource_primitive (q m H : ℕ) (c : ℤ)
    (hL : 0 < m * H) (hm : 0 < m) (hsize : (q + 1) * m ≤ m * H) (A : ℝ≥0) :
    ScalarCubePrimitiveBudget (normalizedProgressionCubeSource q m H c hL hm hsize) A
      (scalarCubePrimitiveEnvelope (Fin q) A 1 0 m) :=
  normalizedUniformCubeSource_primitive _ _ _ _ _ _ _ _ _ A

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

noncomputable def principalNormalizedSource {K T γ : ℝ}
    (hK : 0 < K) (hT : 0 < T) (hγ : 0 < γ)
    (hlarge : 8 * (probabilityProfileLipschitz : ℝ) ≤ (γ / 2) * (K / T)) :
    NormalizedScalarCubeSource Empty :=
  normalizedScalarCubeSourceOfIntegerPMF
    (principalIntervalLength K T γ) (principalIntervalLength_pos hK hT hγ)
    (principalIntegerPMF K T γ hK hT hγ hlarge)
    (fun k hk => principalIntervalLength_support hK hT hγ hlarge hk)
    (principalIntervalWeight K T γ) 16 (128 * probabilityProfileLipschitz) (by norm_num)
    (principalIntervalWeight_range hK hT hγ hlarge)
    (principalIntervalWeight_lipschitz hK hT hγ hlarge)
    (principalIntervalWeight_grid hK hT hγ hlarge)

variable {K T γ : ℝ} (hK : 0 < K) (hT : 0 < T) (hγ : 0 < γ)
variable (hlarge : 8 * (probabilityProfileLipschitz : ℝ) ≤ (γ / 2) * (K / T))

theorem principalNormalizedSource_parameters :
    (principalNormalizedSource hK hT hγ hlarge).length = principalIntervalLength K T γ ∧
    (principalNormalizedSource hK hT hγ hlarge).modulusBound = 1 ∧
    (principalNormalizedSource hK hT hγ hlarge).weightBound = 16 ∧
    (principalNormalizedSource hK hT hγ hlarge).weightLipschitz =
      128 * probabilityProfileLipschitz := ⟨rfl, rfl, rfl, rfl⟩

theorem principalNormalizedSource_law :
    (principalNormalizedSource hK hT hγ hlarge).source.toPMF.map (fun x => (x none : ℤ)) =
      principalIntegerPMF K T γ hK hT hγ hlarge :=
  normalizedScalarCubeSourceOfIntegerPMF_law
    (principalIntervalLength K T γ) (principalIntervalLength_pos hK hT hγ)
    (principalIntegerPMF K T γ hK hT hγ hlarge)
    (fun k hk => principalIntervalLength_support hK hT hγ hlarge hk)
    (principalIntervalWeight K T γ) 16 (128 * probabilityProfileLipschitz) (by norm_num)
    (principalIntervalWeight_range hK hT hγ hlarge)
    (principalIntervalWeight_lipschitz hK hT hγ hlarge)
    (principalIntervalWeight_grid hK hT hγ hlarge)

theorem principalNormalizedSource_primitive (A : ℝ≥0) :
    ScalarCubePrimitiveBudget (principalNormalizedSource hK hT hγ hlarge) A
      (scalarCubePrimitiveEnvelope Empty A 16 (128 * probabilityProfileLipschitz) 1) :=
  scalarCubePrimitiveBudget_of_raw_bounds _ A 16 (128 * probabilityProfileLipschitz) 1
    le_rfl le_rfl le_rfl

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical NNReal

noncomputable def scalarSourceTransitionBound : ℝ≥0 :=
  Classical.choose exists_smoothTransition_lipschitz

theorem scalarSourceTransitionBound_spec :
    1 ≤ scalarSourceTransitionBound ∧
      LipschitzWith scalarSourceTransitionBound Real.smoothTransition :=
  Classical.choose_spec exists_smoothTransition_lipschitz

def canonicalScalarSourceDegree (m : ℕ) : ℕ := (m + 1) * (m + 2)

noncomputable def canonicalScalarSourceConstant (m : ℕ) : ℕ :=
  1 + ⌈∑ d : Fin (m + 2), scalarCubePrimitiveEnvelope (Fin d.val)
    scalarSourceTransitionBound 16 (128 * probabilityProfileLipschitz) 1⌉₊

theorem canonicalScalarSourceConstant_bounds (m : ℕ) :
    1 ≤ canonicalScalarSourceConstant m ∧
      ∀ dim : ℕ, dim ≤ m + 1 →
        scalarCubePrimitiveEnvelope (Fin dim) scalarSourceTransitionBound
          16 (128 * probabilityProfileLipschitz) 1 ≤ canonicalScalarSourceConstant m := by
  refine ⟨by unfold canonicalScalarSourceConstant; omega, ?_⟩
  intro dim hdim
  let total := ∑ d : Fin (m + 2), scalarCubePrimitiveEnvelope (Fin d.val)
    scalarSourceTransitionBound 16 (128 * probabilityProfileLipschitz) 1
  have hsum : scalarCubePrimitiveEnvelope (Fin dim) scalarSourceTransitionBound
      16 (128 * probabilityProfileLipschitz) 1 ≤ total :=
    Finset.single_le_sum (fun d _ => scalarCubePrimitiveEnvelope_nonneg (Fin d.val)
      scalarSourceTransitionBound 16 (128 * probabilityProfileLipschitz) 1)
      (Finset.mem_univ (⟨dim, by omega⟩ : Fin (m + 2)))
  have hceil : total ≤ (⌈total⌉₊ : ℝ) := Nat.le_ceil _
  have hlast : (⌈total⌉₊ : ℝ) ≤ canonicalScalarSourceConstant m := by
    change (⌈total⌉₊ : ℝ) ≤ ((1 + ⌈total⌉₊ : ℕ) : ℝ)
    exact_mod_cast (show ⌈total⌉₊ ≤ 1 + ⌈total⌉₊ by omega)
  exact hsum.trans (hceil.trans hlast)

noncomputable def canonicalScalarSourceEnvelope (m M : ℕ) : ℝ :=
  canonicalScalarSourceConstant m * ((max 1 M : ℕ) : ℝ) ^ canonicalScalarSourceDegree m

noncomputable def canonicalScalarSourceLog {A : Type*} [Semiring A] (m : ℕ) (p : A) : A :=
  (canonicalScalarSourceConstant m : A) + (canonicalScalarSourceDegree m + 1 : ℕ) * p

theorem canonicalScalarSourceConstant_le_envelope (m M : ℕ) :
    (canonicalScalarSourceConstant m : ℝ) ≤ canonicalScalarSourceEnvelope m M := by
  have hbase : (1 : ℝ) ≤ ((max 1 M : ℕ) : ℝ) := by exact_mod_cast le_max_left 1 M
  have hp : (1 : ℝ) ≤ ((max 1 M : ℕ) : ℝ) ^ canonicalScalarSourceDegree m := one_le_pow₀ hbase
  simpa only [canonicalScalarSourceEnvelope, mul_one] using
    mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (canonicalScalarSourceConstant m))

theorem canonicalScalarSourceEnvelope_bounds (m M : ℕ) :
    1 ≤ canonicalScalarSourceEnvelope m M ∧
      scalarCubePrimitiveEnvelope Empty scalarSourceTransitionBound
        16 (128 * probabilityProfileLipschitz) 1 ≤ canonicalScalarSourceEnvelope m M ∧
      ∀ dim : ℕ, dim ≤ m + 1 →
        scalarCubePrimitiveEnvelope (Fin dim) scalarSourceTransitionBound
          1 0 (M ^ (m + 1)) ≤ canonicalScalarSourceEnvelope m M := by
  have hc := canonicalScalarSourceConstant_bounds m
  have hCP := canonicalScalarSourceConstant_le_envelope m M
  have hone : (1 : ℝ) ≤ canonicalScalarSourceConstant m := by exact_mod_cast hc.1
  refine ⟨hone.trans hCP, ?_, ?_⟩
  · rw [scalarCubePrimitiveEnvelope_eq_of_card Empty (Fin 0) (by simp)]
    exact (hc.2 0 (by omega)).trans hCP
  · intro dim hdim
    let N := max 1 M
    have hN : 1 ≤ N := le_max_left _ _
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hNpow : 1 ≤ N ^ (m + 1) := Nat.succ_le_of_lt (pow_pos (by omega : 0 < N) _)
    have hMN : M ^ (m + 1) ≤ N ^ (m + 1) := Nat.pow_le_pow_left (le_max_right _ _) _
    have hweights := scalarCubePrimitiveEnvelope_mono (Fin dim) scalarSourceTransitionBound
      (by norm_num : (1 : ℝ≥0) ≤ 16) (by positivity : (0 : ℝ≥0) ≤ 128 * probabilityProfileLipschitz) hMN
    have hscaled := scalarCubePrimitiveEnvelope_le_scaled (Fin dim)
      scalarSourceTransitionBound 16 (128 * probabilityProfileLipschitz) hNpow
    have hpowers : ((N ^ (m + 1) : ℕ) : ℝ) ^ (Fintype.card (Fin dim) + 1) ≤
        (N : ℝ) ^ canonicalScalarSourceDegree m := by
      rw [Fintype.card_fin, Nat.cast_pow, ← pow_mul]
      exact pow_le_pow_right₀ hN' (Nat.mul_le_mul_left (m + 1) (by omega))
    exact (hweights.trans hscaled).trans
      (mul_le_mul (hc.2 dim hdim) hpowers (by positivity) (Nat.cast_nonneg _))

theorem canonicalScalarSourceLog_bounds (m : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ canonicalScalarSourceLog m p ∧ p ≤ canonicalScalarSourceLog m p := by
  unfold canonicalScalarSourceLog
  push_cast
  have hc := Nat.cast_nonneg (α := ℝ) (canonicalScalarSourceConstant m)
  have hd := mul_nonneg (Nat.cast_nonneg (α := ℝ) (canonicalScalarSourceDegree m)) hp
  constructor <;> nlinarith

theorem canonicalScalarSourceEnvelope_le_exp (m : ℕ) {M : ℕ} {p : ℝ}
    (hp : 0 ≤ p) (hM : (M : ℝ) ≤ Real.exp p) :
    canonicalScalarSourceEnvelope m M ≤ Real.exp (canonicalScalarSourceLog m p) := by
  have hbase : ((max 1 M : ℕ) : ℝ) ≤ Real.exp p := by
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le (Real.one_le_exp_iff.mpr hp) hM
  have hpow := pow_le_exp_mul_of_le_exp (Nat.cast_nonneg (max 1 M)) hbase hp
    (canonicalScalarSourceDegree m) le_rfl
  have hc : (canonicalScalarSourceConstant m : ℝ) ≤ Real.exp (canonicalScalarSourceConstant m : ℝ) := by
    linarith [Real.add_one_le_exp (canonicalScalarSourceConstant m : ℝ)]
  have hprod := (mul_le_mul hc hpow (by positivity) (Real.exp_pos _).le).trans_eq
    (Real.exp_add _ _).symm
  apply hprod.trans (Real.exp_le_exp.mpr ?_)
  unfold canonicalScalarSourceLog
  push_cast
  nlinarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AffineBlockScale
noncomputable section
namespace OAI

section

namespace Erdos3

def centeredFundamentalBox {J : Type*} (Q K : ℕ) (center z : J → ℤ) : Prop :=
  ∀ j, center j - (Q : ℤ) * K ≤ z j ∧ z j < center j + ((Q : ℤ) + 1) * K

theorem centeredFundamentalBox_of_support {J : Type*} {Q K : ℕ} (center y : J → ℤ)
    {H : ℝ} (hK : 0 < K) (hH : H ≤ Q)
    (hy : ∀ j, |(y j : ℝ) - center j| ≤ H * K) : centeredFundamentalBox Q K center y := by
  intro j
  have hbound : |y j - center j| ≤ (Q : ℤ) * K := by
    have hh := (hy j).trans (mul_le_mul_of_nonneg_right hH (Nat.cast_nonneg K))
    exact_mod_cast hh
  have hh := abs_le.mp hbound
  have hK' : (0 : ℤ) < K := by exact_mod_cast hK
  constructor <;> nlinarith only [hh.1, hh.2, hK']

theorem centeredFundamentalBox_iff {J : Type*} (Q K : ℕ) (center z : J → ℤ) :
    centeredFundamentalBox Q K center z ↔
      ∀ j, center j - (Q : ℤ) * K ≤ z j ∧
        z j < (center j - (Q : ℤ) * K) + (((2 * Q + 1) * K : ℕ) : ℤ) := by
  have he (j) : (center j - (Q : ℤ) * K) + (((2 * Q + 1) * K : ℕ) : ℤ) =
      center j + ((Q : ℤ) + 1) * K := by push_cast; ring
  simp only [centeredFundamentalBox, he]

theorem integerGridMass_eq_imageMass_on_centered_box {X J : Type*}
    [Fintype X] [Fintype J] [DecidableEq J]
    (p : FiniteProbabilityWeights X) (Y : X → J → ℤ) (center z : J → ℤ)
    {Q K : ℕ} {H : ℝ} (hK : 0 < K) (hH : H ≤ Q)
    (hY : ∀ x, p.weight x ≠ 0 → ∀ j, |(Y x j : ℝ) - center j| ≤ H * K)
    (hz : centeredFundamentalBox Q K center z) :
    integerGridMass p Y ((2 * Q + 1) * K) z = finiteImageMass p Y z := by
  apply integerGridMass_eq_imageMass_on_box p Y _ (fun j => center j - (Q : ℤ) * K) z
  · intro x hx
    exact (centeredFundamentalBox_iff Q K center (Y x)).mp
      (centeredFundamentalBox_of_support center (Y x) hK hH (hY x hx))
  · exact (centeredFundamentalBox_iff Q K center z).mp hz

theorem integerGridDensity_eq_imageMass_on_centered_box {X J : Type*}
    [Fintype X] [Fintype J] [DecidableEq J]
    (p : FiniteProbabilityWeights X) (Y : X → J → ℤ) (center z : J → ℤ)
    {Q K : ℕ} {H : ℝ} (hK : 0 < K) (hH : H ≤ Q)
    (hY : ∀ x, p.weight x ≠ 0 → ∀ j, |(Y x j : ℝ) - center j| ≤ H * K)
    (hz : centeredFundamentalBox Q K center z) :
    integerGridDensity p Y K ((2 * Q + 1) * K) z =
      (K : ℝ) ^ Fintype.card J * finiteImageMass p Y z := by
  unfold integerGridDensity
  rw [integerGridMass_eq_imageMass_on_centered_box p Y center z hK hH hY hz]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem finiteImageMass_total {X Z : Type*} [Fintype X] [Fintype Z] [DecidableEq Z]
    (p : FiniteProbabilityWeights X) (Y : X → Z) : ∑ z, finiteImageMass p Y z = 1 := by
  unfold finiteImageMass FiniteProbabilityWeights.mean
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_one]
  exact p.total

theorem integerGridMass_total {X J : Type*} [Fintype X] [Fintype J] [DecidableEq J]
    (p : FiniteProbabilityWeights X) (Y : X → J → ℤ) (M : ℕ) [NeZero M] (lower : J → ℤ) :
    (∑ r : J → ZMod M, integerGridMass p Y M (rectangularGridRepresentative M lower r)) = 1 := by
  simp only [integerGridMass_representative]
  exact finiteImageMass_total p _

theorem integerImageMass_total_on_box {X J : Type*} [Fintype X] [Fintype J] [DecidableEq J]
    (p : FiniteProbabilityWeights X) (Y : X → J → ℤ) (M : ℕ) [NeZero M] (lower : J → ℤ)
    (hY : ∀ x, p.weight x ≠ 0 → ∀ j, lower j ≤ Y x j ∧ Y x j < lower j + M) :
    (∑ r : J → ZMod M, finiteImageMass p Y (rectangularGridRepresentative M lower r)) = 1 := by
  have h (r : J → ZMod M) := integerGridMass_eq_imageMass_on_box p Y M lower
    (rectangularGridRepresentative M lower r) hY
      (rectangularGridRepresentative_bounds (Nat.pos_of_ne_zero (NeZero.ne M)) lower r)
  simpa only [h] using integerGridMass_total p Y M lower

theorem integerGridDensity_total {X J : Type*} [Fintype X] [Fintype J] [DecidableEq J]
    (p : FiniteProbabilityWeights X) (Y : X → J → ℤ) (K M : ℕ) [NeZero M] (lower : J → ℤ) :
    (∑ r : J → ZMod M, integerGridDensity p Y K M (rectangularGridRepresentative M lower r)) =
      (K : ℝ) ^ Fintype.card J := by
  simp only [integerGridDensity, ← Finset.mul_sum, integerGridMass_total, mul_one]

def centeredGridRepresentative {J : Type*} (Q K : ℕ) (center : J → ℤ)
    (r : J → ZMod ((2 * Q + 1) * K)) : J → ℤ :=
  rectangularGridRepresentative ((2 * Q + 1) * K) (fun j => center j - (Q : ℤ) * K) r

theorem centeredGridRepresentative_mem {J : Type*} (Q K : ℕ) (hK : 0 < K)
    (center : J → ℤ) (r : J → ZMod ((2 * Q + 1) * K)) :
    centeredFundamentalBox Q K center (centeredGridRepresentative Q K center r) := by
  apply (centeredFundamentalBox_iff Q K center _).mpr
  exact rectangularGridRepresentative_bounds (Nat.mul_pos (by omega) hK) _ r

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators
open CircleFourier

noncomputable def affineWeightedCubeGridCoefficient {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (s : Fin (n + 1) → NormalizedScalarCubeSource I)
    (u : Fin (n + 1) → Option I → ℝ) (v : Fin (n + 1) → Option I → ℕ)
    (M : ℕ) (J : Finset (Finset I)) (k : J → Fin M) : ℂ :=
  (FiniteProbabilityWeights.pi (fun j => (s j).source)).complexMean (fun z => character
    ((booleanBlockPhase (gridJetFrequency M J k)
      (fun j => affineCubeCoordinates (u j) (v j) (fun i => (z j i : ℝ))) : ℝ) : CircleFourier.Circle))

noncomputable def affineWeightedModerateGridCoefficient {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (c : NormalizedScalarCubeSource Empty) (s : Fin n → NormalizedScalarCubeSource I)
    (shift : ℝ) (t : ℕ) (u : Fin n → Option I → ℝ) (v : Fin n → Option I → ℕ)
    (M : ℕ) (J : Finset (Finset I)) (k : J → Fin M) : ℂ :=
  c.source.complexMean (fun z => (FiniteProbabilityWeights.pi (fun j => (s j).source)).complexMean
    (fun x => character (((shift + (t : ℝ) * (z none : ℝ)) * booleanBlockPhase (gridJetFrequency M J k)
      (fun j => affineCubeCoordinates (u j) (v j) (fun i => (x j i : ℝ))) : ℝ) : CircleFourier.Circle)))

theorem affineWeightedCubeGridCoefficient_norm_le_one {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (s : Fin (n + 1) → NormalizedScalarCubeSource I)
    (u : Fin (n + 1) → Option I → ℝ) (v : Fin (n + 1) → Option I → ℕ)
    (M : ℕ) (J : Finset (Finset I)) (k : J → Fin M) :
    ‖affineWeightedCubeGridCoefficient s u v M J k‖ ≤ 1 := by
  let p := FiniteProbabilityWeights.pi (fun j => (s j).source)
  exact (p.norm_complexMean_le_mean_norm _).trans_eq (by simp only [norm_character, p.mean_const])

theorem affineWeightedModerateGridCoefficient_norm_le_one {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (c : NormalizedScalarCubeSource Empty) (s : Fin n → NormalizedScalarCubeSource I)
    (shift : ℝ) (t : ℕ) (u : Fin n → Option I → ℝ) (v : Fin n → Option I → ℕ)
    (M : ℕ) (J : Finset (Finset I)) (k : J → Fin M) :
    ‖affineWeightedModerateGridCoefficient c s shift t u v M J k‖ ≤ 1 := by
  let p := FiniteProbabilityWeights.pi (fun j => (s j).source)
  apply (c.source.norm_complexMean_le_mean_norm _).trans
  apply (c.source.mean_mono (fun z => ?_)).trans_eq (c.source.mean_const 1)
  exact (p.norm_complexMean_le_mean_norm _).trans_eq (by simp only [norm_character, p.mean_const])

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical

theorem affineWeightedCubeGridCoefficient_mem_cover {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (s : Fin (n + 1) → NormalizedScalarCubeSource I)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U V ζ : ℝ}
    (h : ∀ j, ScalarCubePrimitiveBudget (s j) A U) (hV : 0 ≤ V) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hlen : ∀ j, majorArcLengthConstant n U / ζ ^ majorArcLengthExponent n ≤ (s j).length)
    (u : Fin (n + 1) → Option I → ℝ) (v : Fin (n + 1) → Option I → ℕ)
    (hv : ∀ j i, 0 < v j i) (hstride : ∀ j i, ((v j i * (s j).modulus i : ℕ) : ℝ) ≤ U)
    {M : ℕ} (hM : 0 < M) (hscale : (M : ℝ) / ∏ j, ((s j).length : ℝ) ≤ V)
    (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n + 1)
    (k : J → Fin M) (hk : ζ ≤ ‖affineWeightedCubeGridCoefficient s u v M J k‖) :
    k ∈ polynomialGridCover J M (majorArcCoverConstant n J.card U V) (majorArcCoverExponent n J.card) ζ := by
  have hU := (h 0).one_le
  obtain ⟨D, hD, hDb, a, ha⟩ := polynomial_affine_weightedCubeBlock_major_arc s A hA h hζ hζ1
    (fun j => (localizedMajorArcLengthBudget_le_power n hU hζ hζ1).trans (hlen j))
    u v hv hstride (gridJetFrequency M J k) J hJ hk
  have hQ := (majorArc_denominator_le_cover n J.card hU hV hζ hζ1).trans (Nat.le_ceil _)
  have hH := (majorArc_scaled_error_le_cover n J.card hU hV hζ hζ1 hscale).trans (Nat.le_ceil _)
  apply mem_rationalGridMajorBox hM k hD (by exact_mod_cast hDb.trans hQ) a _ hH
  intro S
  simpa only [gridJetFrequency_apply] using ha S

theorem affineWeightedModerateGridCoefficient_mem_cover {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (c : NormalizedScalarCubeSource Empty) (s : Fin n → NormalizedScalarCubeSource I)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U V ζ : ℝ}
    (hc : ScalarCubePrimitiveBudget c A U) (h : ∀ j, ScalarCubePrimitiveBudget (s j) A U)
    (hV : 0 ≤ V) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hclen : majorArcLengthConstant n U / ζ ^ majorArcLengthExponent n ≤ c.length)
    (hlen : ∀ j, majorArcLengthConstant n U / ζ ^ majorArcLengthExponent n ≤ (s j).length)
    (shift : ℝ) (t : ℕ) (ht : 0 < t) (u : Fin n → Option I → ℝ) (v : Fin n → Option I → ℕ)
    (hv : ∀ j i, 0 < v j i) (hstride : ∀ j i, ((v j i * (s j).modulus i : ℕ) : ℝ) ≤ U)
    (hcoeff : ((t * c.modulus none : ℕ) : ℝ) ≤ U)
    {M : ℕ} (hM : 0 < M)
    (hscale : (M : ℝ) / ((((t * c.modulus none : ℕ) : ℝ) * c.length) * ∏ j, ((s j).length : ℝ)) ≤ V)
    (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n)
    (k : J → Fin M) (hk : ζ ≤ ‖affineWeightedModerateGridCoefficient c s shift t u v M J k‖) :
    k ∈ polynomialGridCover J M (majorArcCoverConstant n J.card U V) (majorArcCoverExponent n J.card) ζ := by
  have hU := hc.one_le
  have hU0 : 0 ≤ U := le_trans (by norm_num) hU
  obtain ⟨D, hD, hDb, a, ha⟩ := polynomial_affine_weightedModerateBlock_major_arc c s A hA hc h hζ hζ1
    ((localizedMajorArcLengthBudget_le_power n hU hζ hζ1).trans hclen)
    (fun j => (localizedMajorArcLengthBudget_le_power n hU hζ hζ1).trans (hlen j))
    shift t ht u v hv hstride (gridJetFrequency M J k) J hJ hk
  have hden : (localizedMajorArcBudget n U ζ * (((t * c.modulus none : ℕ) : ℝ) * U ^ n)) ^ J.card ≤
      (localizedMajorArcBudget n U ζ * U ^ (n + 1)) ^ J.card := by
    apply pow_le_pow_left₀ (by positivity [localizedMajorArcBudget_pos n hU hζ])
    apply mul_le_mul_of_nonneg_left _ (localizedMajorArcBudget_pos n hU hζ).le
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hU0 n)
  have hQ := (hden.trans (majorArc_denominator_le_cover n J.card hU hV hζ hζ1)).trans (Nat.le_ceil _)
  have hH := (majorArc_scaled_error_le_cover n J.card hU hV hζ hζ1 hscale).trans (Nat.le_ceil _)
  apply mem_rationalGridMajorBox hM k hD (by exact_mod_cast hDb.trans hQ) a _ hH
  intro S
  simpa only [gridJetFrequency_apply] using ha S

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

noncomputable def affineWeightedCubeIntegerBlock {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (s : Fin (n + 1) → NormalizedScalarCubeSource I) (u : Fin (n + 1) → Option I → ℤ)
    (v : Fin (n + 1) → Option I → ℕ) (J : Finset (Finset I))
    (x : ∀ j, IntegerScalarCubeBox I (s j).length) : J → ℤ :=
  fun S => integerBooleanBlockJet (fun j => affineIntegerCubeCoordinates (u j) (v j) (fun i => (x j i : ℤ))) S

theorem affineWeightedCubeGridCoefficient_eq_image {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (s : Fin (n + 1) → NormalizedScalarCubeSource I) (u : Fin (n + 1) → Option I → ℤ)
    (v : Fin (n + 1) → Option I → ℕ) (M : ℕ) [NeZero M] (J : Finset (Finset I)) (k : J → Fin M) :
    integerGridCoefficient (FiniteProbabilityWeights.pi (fun j => (s j).source))
      (affineWeightedCubeIntegerBlock s u v J) M k =
        affineWeightedCubeGridCoefficient s (fun j i => (u j i : ℝ)) v M J k := by
  unfold integerGridCoefficient affineWeightedCubeGridCoefficient
  congr 1
  funext x
  rw [rectangularGridCharacter_eq]
  unfold affineWeightedCubeIntegerBlock
  rw [integerBooleanBlockJet_pairing]
  unfold affineIntegerCubeCoordinates affineCubeCoordinates
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]

noncomputable def affineWeightedCubeIntegerSum {B : Type*} [Fintype B] {n : ℕ} {I : Type*}
    [Fintype I] [DecidableEq I] (s : B → Fin (n + 1) → NormalizedScalarCubeSource I)
    (u : B → Fin (n + 1) → Option I → ℤ) (v : B → Fin (n + 1) → Option I → ℕ)
    (J : Finset (Finset I)) (shift : J → ℤ)
    (x : ∀ b j, IntegerScalarCubeBox I (s b j).length) : J → ℤ :=
  shift + ∑ b, affineWeightedCubeIntegerBlock (s b) (u b) (v b) J (x b)

theorem affineWeightedCubeIntegerSum_coefficient {B : Type*} [Fintype B] [DecidableEq B]
    {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (s : B → Fin (n + 1) → NormalizedScalarCubeSource I)
    (u : B → Fin (n + 1) → Option I → ℤ) (v : B → Fin (n + 1) → Option I → ℕ)
    (M : ℕ) [NeZero M] (J : Finset (Finset I)) (shift : J → ℤ) (k : J → Fin M) :
    integerGridCoefficient (weightedCubeIntegerSource s) (affineWeightedCubeIntegerSum s u v J shift) M k =
      rectangularGridCharacter M k shift *
        ∏ b, affineWeightedCubeGridCoefficient (s b) (fun j i => (u b j i : ℝ)) (v b) M J k := by
  have h := independent_integerGridCoefficient
    (fun b => FiniteProbabilityWeights.pi (fun j => (s b j).source))
    (fun b => affineWeightedCubeIntegerBlock (s b) (u b) (v b) J) shift M k
  unfold weightedCubeIntegerSource affineWeightedCubeIntegerSum
  simpa only [affineWeightedCubeGridCoefficient_eq_image] using h

noncomputable def affineWeightedModerateIntegerBlock {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (c : NormalizedScalarCubeSource Empty) (s : Fin n → NormalizedScalarCubeSource I)
    (offset : ℤ) (stride : ℕ) (u : Fin n → Option I → ℤ) (v : Fin n → Option I → ℕ)
    (J : Finset (Finset I))
    (x : IntegerScalarCubeBox Empty c.length × (∀ j, IntegerScalarCubeBox I (s j).length)) : J → ℤ :=
  fun S => (offset + (stride : ℤ) * (x.1 none : ℤ)) *
    integerBooleanBlockJet (fun j => affineIntegerCubeCoordinates (u j) (v j) (fun i => (x.2 j i : ℤ))) S

theorem affineWeightedModerateGridCoefficient_eq_image {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (c : NormalizedScalarCubeSource Empty) (s : Fin n → NormalizedScalarCubeSource I)
    (offset : ℤ) (stride : ℕ) (u : Fin n → Option I → ℤ) (v : Fin n → Option I → ℕ)
    (M : ℕ) [NeZero M] (J : Finset (Finset I)) (k : J → Fin M) :
    integerGridCoefficient (weightedModerateIntegerSource c s)
      (affineWeightedModerateIntegerBlock c s offset stride u v J) M k =
        affineWeightedModerateGridCoefficient c s (offset : ℝ) stride (fun j i => (u j i : ℝ)) v M J k := by
  unfold integerGridCoefficient weightedModerateIntegerSource
  rw [FiniteProbabilityWeights.complexMean_prod]
  change c.source.complexMean _ = c.source.complexMean _
  congr 1
  funext z
  congr 1
  funext x
  rw [rectangularGridCharacter_eq]
  unfold affineWeightedModerateIntegerBlock
  rw [integerBooleanBlockJet_scaled_pairing]
  unfold affineIntegerCubeCoordinates affineCubeCoordinates
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]

noncomputable def affineWeightedModerateIntegerSum {B : Type*} [Fintype B] {n : ℕ} {I : Type*}
    [Fintype I] [DecidableEq I] (c : B → NormalizedScalarCubeSource Empty)
    (s : B → Fin n → NormalizedScalarCubeSource I) (offset : B → ℤ) (stride : B → ℕ)
    (u : B → Fin n → Option I → ℤ) (v : B → Fin n → Option I → ℕ)
    (J : Finset (Finset I)) (shift : J → ℤ)
    (x : ∀ b, IntegerScalarCubeBox Empty (c b).length × (∀ j, IntegerScalarCubeBox I (s b j).length)) : J → ℤ :=
  shift + ∑ b, affineWeightedModerateIntegerBlock (c b) (s b) (offset b) (stride b) (u b) (v b) J (x b)

theorem affineWeightedModerateIntegerSum_coefficient {B : Type*} [Fintype B] [DecidableEq B]
    {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (c : B → NormalizedScalarCubeSource Empty) (s : B → Fin n → NormalizedScalarCubeSource I)
    (offset : B → ℤ) (stride : B → ℕ) (u : B → Fin n → Option I → ℤ) (v : B → Fin n → Option I → ℕ)
    (M : ℕ) [NeZero M] (J : Finset (Finset I)) (shift : J → ℤ) (k : J → Fin M) :
    integerGridCoefficient (weightedModerateIntegerProductSource c s)
      (affineWeightedModerateIntegerSum c s offset stride u v J shift) M k =
        rectangularGridCharacter M k shift * ∏ b, affineWeightedModerateGridCoefficient (c b) (s b)
          (offset b : ℝ) (stride b) (fun j i => (u b j i : ℝ)) (v b) M J k := by
  have h := independent_integerGridCoefficient (fun b => weightedModerateIntegerSource (c b) (s b))
    (fun b => affineWeightedModerateIntegerBlock (c b) (s b) (offset b) (stride b) (u b) (v b) J) shift M k
  unfold weightedModerateIntegerProductSource affineWeightedModerateIntegerSum
  simpa only [affineWeightedModerateGridCoefficient_eq_image] using h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def affineCubeCoordinateRadius {I : Type*} [Fintype I] (L : ℕ)
    (u : Option I → ℤ) (v : Option I → ℕ) : ℕ :=
  ∑ i, ((u i).natAbs + v i * L)

theorem affineIntegerCubeCoordinates_bound {I : Type*} [Fintype I] {L : ℕ}
    (u : Option I → ℤ) (v : Option I → ℕ) (x : IntegerScalarCubeBox I L) (i : Option I) :
    |affineIntegerCubeCoordinates u v (fun r => (x r : ℤ)) i| ≤
      (affineCubeCoordinateRadius L u v : ℤ) := by
  classical
  have hi : (u i).natAbs + v i * L ≤ affineCubeCoordinateRadius L u v :=
    Finset.single_le_sum (fun j _ => Nat.zero_le ((u j).natAbs + v j * L)) (Finset.mem_univ i)
  calc
    _ ≤ |u i| + (v i : ℤ) * L := by
      unfold affineIntegerCubeCoordinates
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ (v i : ℤ) from Nat.cast_nonneg (v i))]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (integerScalarCubeBox_coordinate_abs x i) (Nat.cast_nonneg (v i)))
    _ ≤ _ := by
      have hic : ((u i).natAbs : ℤ) + (v i : ℤ) * L ≤ (affineCubeCoordinateRadius L u v : ℤ) := by
        exact_mod_cast hi
      simpa only [Int.natCast_natAbs] using hic

def affineWeightedCubeJetBound {B I : Type*} [Fintype B] [Fintype I] [DecidableEq I] {n : ℕ}
    (s : B → Fin (n + 1) → NormalizedScalarCubeSource I)
    (u : B → Fin (n + 1) → Option I → ℤ) (v : B → Fin (n + 1) → Option I → ℕ)
    (S : Finset I) : ℤ :=
  ∑ b, (2 : ℤ) ^ S.card * ∏ j, ((Fintype.card I + 1 : ℕ) : ℤ) *
    affineCubeCoordinateRadius (s b j).length (u b j) (v b j)

theorem affineWeightedCubeIntegerSum_bound {B I : Type*} [Fintype B] [Fintype I] [DecidableEq I]
    {n : ℕ} (s : B → Fin (n + 1) → NormalizedScalarCubeSource I)
    (u : B → Fin (n + 1) → Option I → ℤ) (v : B → Fin (n + 1) → Option I → ℕ)
    (J : Finset (Finset I)) (shift : J → ℤ)
    (x : ∀ b j, IntegerScalarCubeBox I (s b j).length) (S : J) :
    |affineWeightedCubeIntegerSum s u v J shift x S - shift S| ≤ affineWeightedCubeJetBound s u v S := by
  classical
  simp only [affineWeightedCubeIntegerSum, Pi.add_apply, Finset.sum_apply, add_sub_cancel_left]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro b _
  exact integerBooleanBlockJet_bound _
    (fun j => affineCubeCoordinateRadius (s b j).length (u b j) (v b j))
    (fun j i => affineIntegerCubeCoordinates_bound (u b j) (v b j) (x b j) i) S

def affineWeightedModerateJetBound {B I : Type*} [Fintype B] [Fintype I] [DecidableEq I] {n : ℕ}
    (c : B → NormalizedScalarCubeSource Empty) (s : B → Fin n → NormalizedScalarCubeSource I)
    (offset : B → ℤ) (stride : B → ℕ) (u : B → Fin n → Option I → ℤ)
    (v : B → Fin n → Option I → ℕ) (S : Finset I) : ℤ :=
  ∑ b, (|offset b| + (stride b : ℤ) * (c b).length) *
    ((2 : ℤ) ^ S.card * ∏ j, ((Fintype.card I + 1 : ℕ) : ℤ) *
      affineCubeCoordinateRadius (s b j).length (u b j) (v b j))

theorem affineWeightedModerateIntegerBlock_bound {I : Type*} [Fintype I] [DecidableEq I]
    {n : ℕ} (c : NormalizedScalarCubeSource Empty) (s : Fin n → NormalizedScalarCubeSource I)
    (offset : ℤ) (stride : ℕ) (u : Fin n → Option I → ℤ) (v : Fin n → Option I → ℕ)
    (J : Finset (Finset I))
    (x : IntegerScalarCubeBox Empty c.length × (∀ j, IntegerScalarCubeBox I (s j).length)) (S : J) :
    |affineWeightedModerateIntegerBlock c s offset stride u v J x S| ≤
      (|offset| + (stride : ℤ) * c.length) * ((2 : ℤ) ^ S.val.card *
        ∏ j, ((Fintype.card I + 1 : ℕ) : ℤ) * affineCubeCoordinateRadius (s j).length (u j) (v j)) := by
  have hc : |offset + (stride : ℤ) * (x.1 none : ℤ)| ≤ |offset| + (stride : ℤ) * c.length := by
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ (stride : ℤ) from Nat.cast_nonneg stride)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (integerScalarCubeBox_coordinate_abs x.1 none) (Nat.cast_nonneg stride))
  have hj := integerBooleanBlockJet_bound _
    (fun j => affineCubeCoordinateRadius (s j).length (u j) (v j))
    (fun j i => affineIntegerCubeCoordinates_bound (u j) (v j) (x.2 j) i) S.val
  unfold affineWeightedModerateIntegerBlock
  rw [abs_mul]
  exact mul_le_mul hc hj (abs_nonneg _) (by positivity)

theorem affineWeightedModerateIntegerSum_bound {B I : Type*} [Fintype B] [Fintype I] [DecidableEq I]
    {n : ℕ} (c : B → NormalizedScalarCubeSource Empty) (s : B → Fin n → NormalizedScalarCubeSource I)
    (offset : B → ℤ) (stride : B → ℕ) (u : B → Fin n → Option I → ℤ)
    (v : B → Fin n → Option I → ℕ) (J : Finset (Finset I)) (shift : J → ℤ)
    (x : ∀ b, IntegerScalarCubeBox Empty (c b).length × (∀ j, IntegerScalarCubeBox I (s b j).length)) (S : J) :
    |affineWeightedModerateIntegerSum c s offset stride u v J shift x S - shift S| ≤
      affineWeightedModerateJetBound c s offset stride u v S := by
  classical
  simp only [affineWeightedModerateIntegerSum, Pi.add_apply, Finset.sum_apply, add_sub_cancel_left]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum (fun b _ =>
    affineWeightedModerateIntegerBlock_bound (c b) (s b) (offset b) (stride b) (u b) (v b) J (x b) S)

theorem affineWeightedCube_mass_on_fundamental_box {B I : Type*}
    [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I] {n K Q : ℕ}
    (s : B → Fin (n + 1) → NormalizedScalarCubeSource I)
    (u : B → Fin (n + 1) → Option I → ℤ) (v : B → Fin (n + 1) → Option I → ℕ)
    (hK : 0 < K) (J : Finset (Finset I))
    (hQ : ∀ S : J, affineWeightedCubeJetBound s u v S ≤ (Q : ℤ) * K)
    (center z : J → ℤ) (hz : centeredFundamentalBox Q K center z) :
    integerGridMass (weightedCubeIntegerSource s) (affineWeightedCubeIntegerSum s u v J center)
      ((2 * Q + 1) * K) z =
        finiteImageMass (weightedCubeIntegerSource s) (affineWeightedCubeIntegerSum s u v J center) z := by
  apply integerGridMass_eq_imageMass_on_centered_box _ _ center z hK (H := (Q : ℝ)) le_rfl _ hz
  intro x _ S
  exact_mod_cast (affineWeightedCubeIntegerSum_bound s u v J center x S).trans (hQ S)

theorem affineWeightedModerate_mass_on_fundamental_box {B I : Type*}
    [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I] {n K Q : ℕ}
    (c : B → NormalizedScalarCubeSource Empty) (s : B → Fin n → NormalizedScalarCubeSource I)
    (offset : B → ℤ) (stride : B → ℕ) (u : B → Fin n → Option I → ℤ)
    (v : B → Fin n → Option I → ℕ) (hK : 0 < K) (J : Finset (Finset I))
    (hQ : ∀ S : J, affineWeightedModerateJetBound c s offset stride u v S ≤ (Q : ℤ) * K)
    (center z : J → ℤ) (hz : centeredFundamentalBox Q K center z) :
    integerGridMass (weightedModerateIntegerProductSource c s)
      (affineWeightedModerateIntegerSum c s offset stride u v J center) ((2 * Q + 1) * K) z =
        finiteImageMass (weightedModerateIntegerProductSource c s)
          (affineWeightedModerateIntegerSum c s offset stride u v J center) z := by
  apply integerGridMass_eq_imageMass_on_centered_box _ _ center z hK (H := (Q : ℝ)) le_rfl _ hz
  intro x _ S
  exact_mod_cast (affineWeightedModerateIntegerSum_bound c s offset stride u v J center x S).trans (hQ S)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem affineCubeCoordinateRadius_le {I : Type*} [Fintype I]
    (L : ℕ) (u : Option I → ℤ) (v : Option I → ℕ) {C : ℝ}
    (h : ∀ i, |(u i : ℝ)| + (v i : ℝ) * L ≤ C * L) :
    (affineCubeCoordinateRadius L u v : ℝ) ≤ ((Fintype.card I + 1 : ℕ) : ℝ) * C * L := by
  classical
  simp only [affineCubeCoordinateRadius, Nat.cast_sum, Nat.cast_add, Nat.cast_mul,
    Nat.cast_natAbs, Int.cast_abs]
  calc
    _ ≤ ∑ _i : Option I, C * L := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, nsmul_eq_mul]
      push_cast
      ring

theorem affine_coordinate_relative_bound {L V : ℕ} {O : ℝ} (u : ℤ) (v : ℕ)
    (hu : |(u : ℝ)| ≤ O * L) (hv : v ≤ V) :
    |(u : ℝ)| + (v : ℝ) * L ≤ (O + V) * L := by
  have hv' : (v : ℝ) ≤ V := by exact_mod_cast hv
  have h := add_le_add hu (mul_le_mul_of_nonneg_right hv' (Nat.cast_nonneg L))
  simpa only [add_mul] using h

noncomputable def affineBlockScaleBound (q g b : ℕ) (C V : ℝ) : ℝ :=
  blockJetScaleBound q g b ((((q + 1 : ℕ) : ℝ) * C) ^ g * V)

theorem affineBlockScaleBound_nonneg (q g b : ℕ) {C V : ℝ} (hC : 0 ≤ C) (hV : 0 ≤ V) :
    0 ≤ affineBlockScaleBound q g b C V :=
  blockJetScaleBound_nonneg q g b (by positivity)

theorem affineCube_radius_product_le {G I : Type*} [Fintype G] [Fintype I]
    (L : G → ℕ) (u : G → Option I → ℤ) (v : G → Option I → ℕ) {C : ℝ}
    (h : ∀ j i, |(u j i : ℝ)| + (v j i : ℝ) * L j ≤ C * L j) :
    (∏ j, (affineCubeCoordinateRadius (L j) (u j) (v j) : ℝ)) ≤
      (((Fintype.card I + 1 : ℕ) : ℝ) * C) ^ Fintype.card G * ∏ j, (L j : ℝ) := by
  classical
  calc
    _ ≤ ∏ j, (((Fintype.card I + 1 : ℕ) : ℝ) * C) * L j := by
      exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
        (fun j _ => affineCubeCoordinateRadius_le (L j) (u j) (v j) (h j))
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

theorem affineWeightedCubeJetBound_le_scale {B I : Type*} [Fintype B] [Fintype I] [DecidableEq I]
    {n : ℕ} (s : B → Fin (n + 1) → NormalizedScalarCubeSource I)
    (u : B → Fin (n + 1) → Option I → ℤ) (v : B → Fin (n + 1) → Option I → ℕ)
    {C V K : ℝ} (hC : 0 ≤ C)
    (hcoord : ∀ b j i, |(u b j i : ℝ)| + (v b j i : ℝ) * (s b j).length ≤ C * (s b j).length)
    (hvol : ∀ b, (∏ j, ((s b j).length : ℝ)) ≤ V * K)
    (S : Finset I) (hS : S.card ≤ n + 1) :
    (affineWeightedCubeJetBound s u v S : ℝ) ≤
      affineBlockScaleBound (Fintype.card I) (n + 1) (Fintype.card B) C V * K := by
  classical
  simp only [affineWeightedCubeJetBound, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    Int.cast_prod, Int.cast_natCast, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  calc
    _ ≤ ∑ _b : B, (2 : ℝ) ^ (n + 1) * ((Fintype.card I + 1 : ℕ) : ℝ) ^ (n + 1) *
        ((((Fintype.card I + 1 : ℕ) : ℝ) * C) ^ (n + 1) * (V * K)) := by
      apply Finset.sum_le_sum
      intro b _
      have hp := (affineCube_radius_product_le (fun j => (s b j).length) (u b) (v b) (hcoord b)).trans
        (mul_le_mul_of_nonneg_left (hvol b) (by positivity))
      simp only [Fintype.card_fin] at hp
      have htwo := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hS
      have htwo' := mul_le_mul_of_nonneg_right htwo
        (show 0 ≤ ((Fintype.card I + 1 : ℕ) : ℝ) ^ (n + 1) by positivity)
      simpa only [mul_assoc] using mul_le_mul htwo' hp (by positivity) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, affineBlockScaleBound, blockJetScaleBound]
      ring

theorem affineWeightedModerateJetBound_le_scale {B I : Type*} [Fintype B] [Fintype I] [DecidableEq I]
    {n : ℕ} (c : B → NormalizedScalarCubeSource Empty) (s : B → Fin n → NormalizedScalarCubeSource I)
    (offset : B → ℤ) (stride : B → ℕ) (u : B → Fin n → Option I → ℤ) (v : B → Fin n → Option I → ℕ)
    {C V K : ℝ} (hC : 0 ≤ C)
    (hcoord : ∀ b j i, |(u b j i : ℝ)| + (v b j i : ℝ) * (s b j).length ≤ C * (s b j).length)
    (hvol : ∀ b, (|(offset b : ℝ)| + (stride b : ℝ) * (c b).length) *
      (∏ j, ((s b j).length : ℝ)) ≤ V * K)
    (S : Finset I) (hS : S.card ≤ n) :
    (affineWeightedModerateJetBound c s offset stride u v S : ℝ) ≤
      affineBlockScaleBound (Fintype.card I) n (Fintype.card B) C V * K := by
  classical
  simp only [affineWeightedModerateJetBound, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    Int.cast_prod, Int.cast_natCast, Int.cast_add, Int.cast_abs, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc
    _ = ∑ b : B, (2 : ℝ) ^ S.card * ((Fintype.card I + 1 : ℕ) : ℝ) ^ n *
        ((|(offset b : ℝ)| + (stride b : ℝ) * (c b).length) *
          ∏ j, (affineCubeCoordinateRadius (s b j).length (u b j) (v b j) : ℝ)) := by
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ ≤ ∑ _b : B, (2 : ℝ) ^ n * ((Fintype.card I + 1 : ℕ) : ℝ) ^ n *
        ((((Fintype.card I + 1 : ℕ) : ℝ) * C) ^ n * (V * K)) := by
      apply Finset.sum_le_sum
      intro b _
      have hrad := affineCube_radius_product_le (fun j => (s b j).length) (u b) (v b) (hcoord b)
      simp only [Fintype.card_fin] at hrad
      have hp : (|(offset b : ℝ)| + (stride b : ℝ) * (c b).length) *
          (∏ j, (affineCubeCoordinateRadius (s b j).length (u b j) (v b j) : ℝ)) ≤
            (((Fintype.card I + 1 : ℕ) : ℝ) * C) ^ n * (V * K) := by
        calc
          _ ≤ (|(offset b : ℝ)| + (stride b : ℝ) * (c b).length) *
              ((((Fintype.card I + 1 : ℕ) : ℝ) * C) ^ n * ∏ j, ((s b j).length : ℝ)) := by
            exact mul_le_mul_of_nonneg_left hrad (by positivity)
          _ = (((Fintype.card I + 1 : ℕ) : ℝ) * C) ^ n *
              ((|(offset b : ℝ)| + (stride b : ℝ) * (c b).length) * ∏ j, ((s b j).length : ℝ)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hvol b) (by positivity)
      have htwo := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hS
      have htwo' := mul_le_mul_of_nonneg_right htwo
        (show 0 ≤ ((Fintype.card I + 1 : ℕ) : ℝ) ^ n by positivity)
      exact mul_le_mul htwo' hp (by positivity) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, affineBlockScaleBound, blockJetScaleBound]
      ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.WeightedModeratePointMass
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Classical

theorem finiteImageMass_eq_toPMF {X H : Type*} [Fintype X] [DecidableEq H]
    (p : FiniteProbabilityWeights X) (Y : X → H) (z : H) :
    finiteImageMass p Y z = ((p.toPMF.map Y) z).toReal := by
  have he : finiteImageMass p Y z = p.mean (fun x =>
      @ite ℝ (Y x = z) (Classical.propDecidable (Y x = z)) 1 0) := by
    unfold finiteImageMass
    apply congrArg (fun f : X → ℝ => p.mean f)
    funext x
    by_cases hx : Y x = z <;> simp [hx]
  exact he.trans (FiniteProbabilityWeights.toPMF_map_toReal p Y z).symm

theorem integerGridMass_eq_toPMF {X J : Type*} [Fintype X] [Fintype J] [DecidableEq J]
    (p : FiniteProbabilityWeights X) (Y : X → J → ℤ) (M : ℕ) (z : J → ℤ) :
    integerGridMass p Y M z =
      ((p.toPMF.map (fun x => integerGridResidue M (Y x))) (integerGridResidue M z)).toReal :=
  finiteImageMass_eq_toPMF p (fun x => integerGridResidue M (Y x)) (integerGridResidue M z)

theorem integerGridMass_eq_of_pmf_image {X J : Type*} [Fintype X] [Fintype J] [DecidableEq J]
    (p : FiniteProbabilityWeights X) (Y : X → J → ℤ) (μ : PMF (J → ℤ))
    (hμ : p.toPMF.map Y = μ) (M : ℕ) (z : J → ℤ) :
    integerGridMass p Y M z = ((μ.map (integerGridResidue M)) (integerGridResidue M z)).toReal := by
  have ht : p.toPMF.map (fun x => integerGridResidue M (Y x)) = μ.map (integerGridResidue M) :=
    (PMF.map_comp Y p.toPMF (integerGridResidue M)).symm.trans
      (congrArg (fun ν : PMF (J → ℤ) => ν.map (integerGridResidue M)) hμ)
  exact (integerGridMass_eq_toPMF p Y M z).trans
    (congrArg (fun ν : PMF (J → ZMod M) => (ν (integerGridResidue M z)).toReal) ht)

theorem integerGridDensity_eq_of_pmf_image {X J : Type*} [Fintype X] [Fintype J] [DecidableEq J]
    (p : FiniteProbabilityWeights X) (Y : X → J → ℤ) (μ : PMF (J → ℤ))
    (hμ : p.toPMF.map Y = μ) (K M : ℕ) (z : J → ℤ) :
    integerGridDensity p Y K M z =
      (K : ℝ) ^ Fintype.card J * ((μ.map (integerGridResidue M)) (integerGridResidue M z)).toReal :=
  congrArg (fun t : ℝ => (K : ℝ) ^ Fintype.card J * t)
    (integerGridMass_eq_of_pmf_image p Y μ hμ M z)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {B I : Type*} [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]
variable {n K M : ℕ}
variable (c : B → NormalizedScalarCubeSource Empty) (s : B → Fin n → NormalizedScalarCubeSource I)
variable (offset : B → ℤ)

theorem weightedModeratePMF_zero_off_scaled_support
    {A : ℝ} (hA : 0 ≤ A)
    (hvol : ∀ b, (|(offset b : ℝ)| + (c b).length) *
      (∏ v, ((s b v).length : ℝ)) ≤ A * K)
    (rows : Finset (Finset I)) (hrows : ∀ t ∈ rows, t.card ≤ n)
    (shift z : rows → ℤ) (μ : PMF (rows → ℤ))
    (hμ : (weightedModerateIntegerProductSource c s).toPMF.map
      (weightedModerateIntegerJetSum c s rows offset shift) = μ)
    (hz : ¬∀ t, |(z t : ℝ) - shift t| ≤
      blockJetScaleBound (Fintype.card I) n (Fintype.card B) A * K) : μ z = 0 := by
  rw [← hμ]
  apply pmf_map_zero_off_range
  rintro ⟨x, hx⟩
  apply hz
  intro t
  rw [← hx]
  exact weightedModerateIntegerJetSum_scale_bound c s offset hA (Nat.cast_nonneg K)
    hvol rows hrows shift x t

theorem weightedModerateGridDensity_eq_pmf_on_scaled_support
    {A : ℝ} (hA : 0 ≤ A) (hK : 0 < K)
    (hvol : ∀ b, (|(offset b : ℝ)| + (c b).length) *
      (∏ v, ((s b v).length : ℝ)) ≤ A * K)
    (hM : M = blockTorusFactor (Fintype.card I) n (Fintype.card B) A * K)
    (rows : Finset (Finset I)) (hrows : ∀ t ∈ rows, t.card ≤ n)
    (shift z : rows → ℤ) (μ : PMF (rows → ℤ))
    (hμ : (weightedModerateIntegerProductSource c s).toPMF.map
      (weightedModerateIntegerJetSum c s rows offset shift) = μ)
    (hz : ∀ t, |(z t : ℝ) - shift t| ≤
      blockJetScaleBound (Fintype.card I) n (Fintype.card B) A * K) :
    integerGridDensity (weightedModerateIntegerProductSource c s)
      (weightedModerateIntegerJetSum c s rows offset shift) K M z =
        (K : ℝ) ^ rows.card * (μ z).toReal := by
  unfold integerGridDensity
  rw [hM, weightedModerate_grid_mass_eq_torus c s offset hA hK hvol rows hrows shift z hz,
    finiteImageMass_eq_toPMF, hμ, Fintype.card_coe]

theorem weightedModeratePointMass_error_cutoff [NeZero M]
    {A : ℝ} (hA : 0 ≤ A) (hK : 0 < K)
    (hvol : ∀ b, (|(offset b : ℝ)| + (c b).length) *
      (∏ v, ((s b v).length : ℝ)) ≤ A * K)
    (hM : M = blockTorusFactor (Fintype.card I) n (Fintype.card B) A * K)
    (rows : Finset (Finset I)) (hrows : ∀ t ∈ rows, t.card ≤ n)
    (shift z : rows → ℤ) (μ : PMF (rows → ℤ))
    (hμ : (weightedModerateIntegerProductSource c s).toPMF.map
      (weightedModerateIntegerJetSum c s rows offset shift) = μ)
    (F : Finset (rows → Fin M)) {ε : ℝ} (hε : 0 ≤ ε)
    (htail : spectrumTail F (fun k =>
      ‖∏ b, weightedModerateGridCoefficient (c b) (s b) (offset b : ℝ) M rows k‖) ≤ ε) :
    ‖(((K : ℝ) ^ rows.card * (μ z).toReal : ℝ) : ℂ) -
      (if ∀ t, |(z t : ℝ) - shift t| ≤
          blockJetScaleBound (Fintype.card I) n (Fintype.card B) A * K then
        weightedModerateGridApproximation c s K M rows offset shift z F else 0)‖ ≤ ε := by
  by_cases hz : ∀ t, |(z t : ℝ) - shift t| ≤
      blockJetScaleBound (Fintype.card I) n (Fintype.card B) A * K
  · rw [ite_eq_left hz]
    have hd := weightedModerateGridDensity_eq_pmf_on_scaled_support c s offset hA hK
      hvol hM rows hrows shift z μ hμ hz
    have he := weightedModerateGridDensity_error_of_tail c s K M rows offset F htail shift z
    rw [hd] at he
    have hscale : ((K : ℝ) / M) ^ rows.card ≤ 1 := by
      rw [hM, Nat.cast_mul]
      exact grid_scale_factor_le_one _ K rows.card (blockTorusFactor_pos _ _ _ _) hK
    exact he.trans (mul_le_of_le_one_left hε hscale)
  · rw [ite_eq_right hz, weightedModeratePMF_zero_off_scaled_support c s offset hA hvol
      rows hrows shift z μ hμ hz]
    simpa only [ENNReal.toReal_zero, mul_zero, Complex.ofReal_zero, sub_self, norm_zero] using hε

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ScaledLatticeCovolume
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Matrix

theorem rational_vector_mem_span_integer_points {κ : Type*} [Fintype κ]
    (U : Submodule ℝ (κ → ℝ)) (q : κ → ℚ) (hq : (fun i => (q i : ℝ)) ∈ U) :
    (fun i => (q i : ℝ)) ∈ Submodule.span ℝ
      {x : κ → ℝ | x ∈ realIntegerGrid ∧ x ∈ U} := by
  classical
  let D := arrayDenominator q
  let z := clearedArray q
  have hD : (D : ℝ) ≠ 0 := by exact_mod_cast (arrayDenominator_pos q).ne'
  have he : (fun i => (z i : ℝ)) = (D : ℝ) • (fun i => (q i : ℝ)) := by
    funext i
    change (clearedArray q i : ℝ) = (arrayDenominator q : ℝ) * (q i : ℝ)
    exact_mod_cast clearedArray_cast q i
  have hz : (fun i => (z i : ℝ)) ∈ U := by rw [he]; exact U.smul_mem _ hq
  have hs : (fun i => (z i : ℝ)) ∈ Submodule.span ℝ
      {x : κ → ℝ | x ∈ realIntegerGrid ∧ x ∈ U} := Submodule.subset_span ⟨⟨z, rfl⟩, hz⟩
  have hinv := (Submodule.span ℝ {x : κ → ℝ | x ∈ realIntegerGrid ∧ x ∈ U}).smul_mem
    (D : ℝ)⁻¹ hs
  simpa only [he, smul_smul, inv_mul_cancel₀ hD, one_smul] using hinv

theorem exists_rational_matrix_height {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℚ) : ∃ H : ℕ, 1 ≤ H ∧ ∀ i j, RationalHeightLE (A i j) H := by
  classical
  let H := max 1 (Finset.univ.sup fun ij : ι × κ => max (A ij.1 ij.2).num.natAbs (A ij.1 ij.2).den)
  refine ⟨H, le_max_left _ _, ?_⟩
  intro i j
  have hmax : max (A i j).num.natAbs (A i j).den ≤ H :=
    (Finset.le_sup (f := fun ij : ι × κ => max (A ij.1 ij.2).num.natAbs (A ij.1 ij.2).den)
      (Finset.mem_univ (i, j))).trans (le_max_right _ _)
  exact ⟨(le_max_left _ _).trans hmax, (le_max_right _ _).trans hmax⟩

theorem real_rational_kernel_eq_span_integer {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℚ) :
    LinearMap.ker (Matrix.mulVecLin (fun i j => (A i j : ℝ))) =
      Submodule.span ℝ {x : κ → ℝ | x ∈ realIntegerGrid ∧
        x ∈ LinearMap.ker (Matrix.mulVecLin (fun i j => (A i j : ℝ)))} := by
  classical
  obtain ⟨H, hH, hA⟩ := exists_rational_matrix_height A
  obtain ⟨S, hS, _⟩ := exists_bounded_rational_image_section A hH hA
  let Ar : Matrix ι κ ℝ := fun i j => (A i j : ℝ)
  let Sr : Matrix κ ι ℝ := fun i j => (S i j : ℝ)
  let P : Matrix κ κ ℚ := 1 - S * A
  let Pr : Matrix κ κ ℝ := fun i j => (P i j : ℝ)
  have hSr : Ar * Sr * Ar = Ar := real_matrix_image_section A S hS
  have hPr : Pr = (1 : Matrix κ κ ℝ) - Sr * Ar := by
    ext i j
    change (P i j : ℝ) = (if i = j then 1 else 0) - ∑ k, (S i k : ℝ) * (A k j : ℝ)
    by_cases hij : i = j <;> simp [P, Matrix.sub_apply, Matrix.mul_apply, hij]
  have hzero : Ar * (1 - Sr * Ar) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hSr, sub_self]
  have hrange : LinearMap.range ((1 - Sr * Ar).mulVecLin) = LinearMap.ker Ar.mulVecLin := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      change Ar *ᵥ ((1 - Sr * Ar) *ᵥ y) = 0
      rw [Matrix.mulVec_mulVec, hzero, Matrix.zero_mulVec]
    · intro hx
      change Ar *ᵥ x = 0 at hx
      refine ⟨x, ?_⟩
      change (1 - Sr * Ar) *ᵥ x = x
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
        hx, Matrix.mulVec_zero, sub_zero]
  have hspan : Submodule.span ℝ (Set.range Pr.col) = LinearMap.ker Ar.mulVecLin := by
    rw [← Matrix.range_mulVecLin, hPr]
    exact hrange
  apply le_antisymm
  · change LinearMap.ker Ar.mulVecLin ≤ _
    calc
      LinearMap.ker Ar.mulVecLin = Submodule.span ℝ (Set.range Pr.col) := hspan.symm
      _ ≤ _ := by
        apply Submodule.span_le.mpr
        rintro x ⟨j, rfl⟩
        apply rational_vector_mem_span_integer_points _ (P.col j)
        exact hspan ▸ (Submodule.subset_span ⟨j, rfl⟩)
  · exact Submodule.span_le.mpr (fun _ hx => hx.2)

end Erdos3

end

section

namespace Erdos3

open Module
open scoped Matrix

theorem kernel_eq_span_integer_inter_of_basis
    {E ι κ : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι] [Fintype κ]
    (b : Basis κ ℝ E) (Λ : Submodule ℤ E) (hb : Submodule.span ℤ (Set.range b) = Λ)
    (π : E →ₗ[ℝ] (ι → ℝ)) (hπ : ∀ j, π (b j) ∈ realIntegerGrid) :
    LinearMap.ker π = Submodule.span ℝ {x : E | x ∈ Λ ∧ π x = 0} := by
  classical
  choose z hz using hπ
  let A : Matrix ι κ ℚ := fun i j => (z j i : ℚ)
  let Ar : Matrix ι κ ℝ := fun i j => (A i j : ℝ)
  let f : (κ → ℝ) →ₗ[ℝ] E := b.equivFun.symm.toLinearMap
  have hA (y : κ → ℝ) : π (b.equivFun.symm y) = Ar *ᵥ y := by
    funext i
    rw [b.equivFun_symm_apply, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    have hj : (z j i : ℝ) = π (b j) i := congrFun (hz j) i
    rw [← hj]
    simp only [Ar, A, Rat.cast_intCast, mul_comm]
  have hmap : (LinearMap.ker Ar.mulVecLin).map f ≤
      Submodule.span ℝ {x : E | x ∈ Λ ∧ π x = 0} := by
    change (LinearMap.ker (Matrix.mulVecLin (fun i j => (A i j : ℝ)))).map f ≤ _
    rw [real_rational_kernel_eq_span_integer, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro x ⟨y, ⟨⟨a, ha⟩, hy⟩, rfl⟩
    apply Submodule.subset_span
    constructor
    · rw [← hb, b.mem_span_iff_repr_mem ℤ]
      intro j
      refine ⟨a j, ?_⟩
      change (a j : ℝ) = b.equivFun (b.equivFun.symm y) j
      rw [LinearEquiv.apply_symm_apply]
      exact congrFun ha j
    · change π (b.equivFun.symm y) = 0
      rw [hA]
      exact hy
  apply le_antisymm
  · intro x hx
    apply hmap
    refine ⟨b.equivFun x, ?_, b.equivFun.symm_apply_apply x⟩
    change Ar *ᵥ b.equivFun x = 0
    rw [← hA, LinearEquiv.symm_apply_apply]
    exact hx
  · apply Submodule.span_le.mpr
    intro x hx
    exact hx.2

end Erdos3

end

section

namespace Erdos3

open Module

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι]
  (Λ : Submodule ℤ E) (π : E →ₗ[ℝ] (ι → ℝ))

noncomputable def latticeKernel : Submodule ℤ (LinearMap.ker π) :=
  ZLattice.comap ℝ Λ (LinearMap.ker π).subtype

instance latticeKernel_discrete [DiscreteTopology Λ] : DiscreteTopology (latticeKernel Λ π) :=
  ZLattice.comap_discreteTopology ℝ Λ continuous_subtype_val Subtype.val_injective

theorem kernel_eq_span_lattice_inter [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hπ : ∀ x ∈ Λ, π x ∈ realIntegerGrid) :
    LinearMap.ker π = Submodule.span ℝ {x : E | x ∈ Λ ∧ π x = 0} := by
  let b := (Free.chooseBasis ℤ Λ).ofZLatticeBasis ℝ Λ
  exact kernel_eq_span_integer_inter_of_basis b Λ
    ((Free.chooseBasis ℤ Λ).ofZLatticeBasis_span ℝ)
    π (fun j => hπ _ (by
      simpa only [b, Basis.ofZLatticeBasis_apply] using ((Free.chooseBasis ℤ Λ) j).property))

theorem latticeKernel_full [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hπ : ∀ x ∈ Λ, π x ∈ realIntegerGrid) : IsZLattice ℝ (latticeKernel Λ π) := by
  constructor
  apply (Submodule.map_injective_of_injective (LinearMap.ker π).injective_subtype)
  rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span]
  refine Eq.trans ?_ (kernel_eq_span_lattice_inter Λ π hπ).symm
  apply congrArg (Submodule.span ℝ)
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, y.property⟩
  · rintro ⟨hx, hzero⟩
    exact ⟨⟨x, hzero⟩, hx, rfl⟩

end Erdos3

end

section

namespace Erdos3

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (Λ : Submodule ℤ E) (π : E →ₗ[ℝ] (ι → ℝ))

def latticeImageProjection : Λ →ₗ[ℤ] latticeImage Λ π :=
  ((π.restrictScalars ℤ).comp Λ.subtype).codRestrict (latticeImage Λ π)
    (fun x => ⟨x.val, x.property, rfl⟩)

theorem latticeImageProjection_apply (x : Λ) :
    (latticeImageProjection Λ π x).val = π x.val := rfl

theorem latticeImageProjection_surjective : Function.Surjective (latticeImageProjection Λ π) := by
  rintro ⟨y, x, hx, hxy⟩
  exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

noncomputable def latticeKernelEquiv :
    latticeKernel Λ π ≃ₗ[ℤ] LinearMap.ker (latticeImageProjection Λ π) where
  toFun x := ⟨⟨x.val.val, x.property⟩, Subtype.ext x.val.property⟩
  invFun x := ⟨⟨x.val.val, congrArg Subtype.val
    (show latticeImageProjection Λ π x.val = 0 from x.property)⟩, x.val.property⟩
  left_inv _x := rfl
  right_inv _x := rfl
  map_add' _x _y := rfl
  map_smul' _a _x := rfl

theorem latticeKernelEquiv_apply (x : latticeKernel Λ π) :
    ((latticeKernelEquiv Λ π x).val : E) = x.val.val := rfl

end Erdos3

end

section

namespace Erdos3

open Module

theorem exists_lattice_split_basis
    {E ι α β : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Λ : Submodule ℤ E) (π : E →ₗ[ℝ] (ι → ℝ))
    (bK : Basis α ℤ (latticeKernel Λ π)) (bI : Basis β ℤ (latticeImage Λ π)) :
    ∃ b : Basis (α ⊕ β) ℤ Λ,
      (∀ i, (b (Sum.inl i) : E) = (bK i).val.val) ∧
      (∀ j, π (b (Sum.inr j) : E) = (bI j).val) := by
  let : Free ℤ (latticeImage Λ π) := Free.of_basis bI
  obtain ⟨b, hbK, hbI⟩ := exists_basis_of_surjection (latticeImageProjection Λ π)
    (latticeImageProjection_surjective Λ π) (bK.map (latticeKernelEquiv Λ π)) bI
  refine ⟨b, ?_, ?_⟩
  · intro i
    rw [hbK]
    rfl
  · intro j
    exact congrArg Subtype.val (hbI j)

end Erdos3

end

section

namespace Erdos3

open Module

theorem exists_lattice_basis_covolume_factor
    {E ι α β : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] [Fintype α] [Fintype β] [DecidableEq β]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (π : E →ₗ[ℝ] (ι → ℝ)) [IsZLattice ℝ (latticeKernel Λ π)]
    (bK : Basis α ℤ (latticeKernel Λ π)) (bI : Basis β ℤ (latticeImage Λ π)) :
    ∃ b : Basis (α ⊕ β) ℤ Λ,
      (∀ i, (b (Sum.inl i) : E) = (bK i).val.val) ∧
      (∀ j, π (b (Sum.inr j) : E) = (bI j).val) ∧
      ZLattice.covolume Λ ^ 2 = ZLattice.covolume (latticeKernel Λ π) ^ 2 *
        (Matrix.gram ℝ (fun j : β => (b (Sum.inr j) : E) -
          (LinearMap.ker π).starProjection (b (Sum.inr j) : E))).det := by
  classical
  obtain ⟨b, hbK, hbI⟩ := exists_lattice_split_basis Λ π bK bI
  refine ⟨b, hbK, hbI, ?_⟩
  let bR := b.ofZLatticeBasis ℝ Λ
  let bKR := bK.ofZLatticeBasis ℝ (latticeKernel Λ π)
  have hval (i : α) : bR (Sum.inl i) = (bKR i : E) := by
    simpa only [bR, bKR, Basis.ofZLatticeBasis_apply] using hbK i
  have hspan : Submodule.span ℝ (Set.range (fun i : α => bR (Sum.inl i))) =
      LinearMap.ker π := by
    rw [show (fun i : α => bR (Sum.inl i)) = (fun i : α => (bKR i : E)) from funext hval]
    change Submodule.span ℝ (Set.range ((LinearMap.ker π).subtype ∘ bKR)) = _
    rw [Set.range_comp, ← Submodule.map_span, bKR.span_eq,
      Submodule.map_top, Submodule.range_subtype]
  have hkernelGram : (Matrix.gram ℝ (fun i : α => bR (Sum.inl i))).det =
      ZLattice.covolume (latticeKernel Λ π) ^ 2 := by
    have he : Matrix.gram ℝ (fun i : α => bR (Sum.inl i)) = Matrix.gram ℝ bKR := by
      ext i j
      simp only [Matrix.gram_apply, hval]
      rfl
    rw [he]
    exact (lattice_covolume_sq_eq_gram (latticeKernel Λ π) bK).symm
  have hblock := gram_det_orthogonal_block bR
  dsimp only at hblock
  rw [hspan, hkernelGram] at hblock
  rw [lattice_covolume_sq_eq_gram Λ b]
  simpa only [bR, Basis.ofZLatticeBasis_apply] using hblock

end Erdos3

end

section

namespace Erdos3

open Module

theorem exists_lattice_index_covolume_factor
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] [DecidableEq ι]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (π : E →ₗ[ℝ] (ι → ℝ))
    (hinteger : ∀ x ∈ Λ, π x ∈ realIntegerGrid) (hsurj : Function.Surjective π) :
    ∃ L : (ι → ℝ) →ₗ[ℝ] E,
      (∀ y, π (L y) = y) ∧
      (∀ x, L (π x) = x - (LinearMap.ker π).starProjection x) ∧
      ZLattice.covolume Λ ^ 2 =
        ZLattice.covolume (latticeKernel Λ π) ^ 2 *
        ((latticeImage Λ π).toAddSubgroup.relIndex integerCoordinateLattice.toAddSubgroup : ℝ) ^ 2 *
        (Matrix.gram ℝ (fun i : ι => L (Pi.basisFun ℝ ι i))).det := by
  classical
  let H := latticeImage Λ π
  let K := latticeKernel Λ π
  let : DiscreteTopology H := latticeImage_discrete Λ π hinteger
  let : IsZLattice ℝ H := latticeImage_full Λ π hsurj
  let : IsZLattice ℝ K := latticeKernel_full Λ π hinteger
  let bK := Free.chooseBasis ℤ K
  let bI := IsZLattice.basis H
  let B := bI.ofZLatticeBasis ℝ H
  obtain ⟨L, hright, hsection⟩ := exists_orthogonal_section π hsurj
  have hL : Function.Injective L := by
    intro x y hxy
    have h := congrArg π hxy
    simpa only [hright] using h
  obtain ⟨b, _, hbI, hcov⟩ := exists_lattice_basis_covolume_factor Λ π bK bI
  have hw (j : ι) : (b (Sum.inr j) : E) -
      (LinearMap.ker π).starProjection (b (Sum.inr j) : E) = L (B j) := by
    rw [← hsection]
    apply congrArg L
    simpa only [B, Basis.ofZLatticeBasis_apply] using hbI j
  have hcov' : ZLattice.covolume Λ ^ 2 = ZLattice.covolume K ^ 2 *
      (Matrix.gram ℝ (fun j : ι => L (B j))).det := by
    simpa only [hw] using hcov
  have hgram := gram_det_injective_map_basis L hL (Pi.basisFun ℝ ι) B
  have hB : (B : ι → (ι → ℝ)) = fun j => (bI j).val := by
    funext j
    exact bI.ofZLatticeBasis_apply ℝ H j
  have hdet : |(Pi.basisFun ℝ ι).det B| =
      ((latticeImage Λ π).toAddSubgroup.relIndex integerCoordinateLattice.toAddSubgroup : ℝ) := by
    rw [Pi.basisFun_det_apply, hB]
    exact (ZLattice.covolume_eq_det H bI).symm.trans
      (integer_lattice_covolume_eq_index H (latticeImage_le_integer Λ π hinteger))
  have hsq := congrArg (fun t : ℝ => t ^ 2) hdet
  rw [sq_abs] at hsq
  refine ⟨L, hright, hsection, ?_⟩
  rw [hgram, hsq] at hcov'
  simpa only [mul_assoc] using hcov'

end Erdos3

end

section

namespace Erdos3

theorem exists_lattice_covolume_identity
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] [DecidableEq ι]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (π : E →ₗ[ℝ] (ι → ℝ))
    (hinteger : ∀ x ∈ Λ, π x ∈ realIntegerGrid) (hsurj : Function.Surjective π) :
    ∃ L : (ι → ℝ) →ₗ[ℝ] E,
      (∀ y, π (L y) = y) ∧
      (∀ x, L (π x) = x - (LinearMap.ker π).starProjection x) ∧
      ZLattice.covolume Λ = ZLattice.covolume (latticeKernel Λ π) *
        ((latticeImage Λ π).toAddSubgroup.relIndex integerCoordinateLattice.toAddSubgroup : ℝ) *
        Real.sqrt (Matrix.gram ℝ (fun i : ι => L (Pi.basisFun ℝ ι i))).det := by
  let : IsZLattice ℝ (latticeKernel Λ π) := latticeKernel_full Λ π hinteger
  obtain ⟨L, hright, hsection, hsq⟩ := exists_lattice_index_covolume_factor Λ π hinteger hsurj
  refine ⟨L, hright, hsection, ?_⟩
  have h := congrArg Real.sqrt hsq
  rw [Real.sqrt_sq (ZLattice.covolume_pos Λ MeasureTheory.volume).le] at h
  rw [Real.sqrt_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
    Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (ZLattice.covolume_pos (latticeKernel Λ π) MeasureTheory.volume).le,
    Real.sqrt_sq (Nat.cast_nonneg _)] at h
  exact h

end Erdos3

end

section

namespace Erdos3

theorem exists_scaled_lattice_covolume_identity
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] [DecidableEq ι]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (π : E →ₗ[ℝ] (ι → ℝ))
    (hinteger : ∀ x ∈ Λ, π x ∈ realIntegerGrid) (hsurj : Function.Surjective π)
    (T : ι → ℝ) (hT : ∀ i, 0 < T i) :
    ∃ G : (ι → ℝ) →ₗ[ℝ] E,
      (∀ y, π (G y) = fun i => T i * y i) ∧
      (∀ x, G (fun i => π x i / T i) = x - (LinearMap.ker π).starProjection x) ∧
      ZLattice.covolume Λ = ZLattice.covolume (latticeKernel Λ π) *
        (((latticeImage Λ π).toAddSubgroup.relIndex integerCoordinateLattice.toAddSubgroup : ℝ) /
          ∏ i, T i) *
        Real.sqrt (Matrix.gram ℝ (fun i : ι => G (Pi.basisFun ℝ ι i))).det := by
  obtain ⟨L, hright, hsection, hcov⟩ := exists_lattice_covolume_identity Λ π hinteger hsurj
  let D := coordinateScaleEquiv T (fun i => (hT i).ne')
  let G := L.comp D.toLinearMap
  have hL : Function.Injective L := by
    intro x y hxy
    have h := congrArg π hxy
    simpa only [hright] using h
  have hscale := scaled_section_gram_sqrt L hL T hT
  have hprod : 0 < ∏ i, T i := Finset.prod_pos (fun i _ => hT i)
  have hroot : Real.sqrt (Matrix.gram ℝ (fun i : ι => L (Pi.basisFun ℝ ι i))).det =
      Real.sqrt (Matrix.gram ℝ (fun i : ι => G (Pi.basisFun ℝ ι i))).det / ∏ i, T i := by
    apply (eq_div_iff hprod.ne').mpr
    dsimp only [G, D, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [hscale]
    ring
  refine ⟨G, ?_, ?_, ?_⟩
  · intro y
    exact hright (D y)
  · intro x
    change L (D (D.symm (π x))) = x - (LinearMap.ker π).starProjection x
    rw [LinearEquiv.apply_symm_apply]
    exact hsection x
  · rw [hroot] at hcov
    rw [hcov]
    ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.IntegralCoefficientBasis
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module MeasureTheory

theorem exists_integral_subspace_basis {J : Type*} [Fintype J]
    (U : Submodule ℝ (J → ℝ))
    (hspan : Submodule.span ℝ {x : U | ∀ a, ∃ n : ℤ, x.val a = n} = ⊤) :
    ∃ b : Basis (Fin (finrank ℝ U)) ℝ U,
      ∀ i a, ∃ n : ℤ, (b i).val a = n := by
  classical
  have hex := Submodule.exists_fun_fin_finrank_span_eq ℝ {x : U | ∀ a, ∃ n : ℤ, x.val a = n}
  rw [hspan, finrank_top] at hex
  obtain ⟨v, hv, hs, hi⟩ := hex
  refine ⟨Basis.mk hi (by rw [hs]), ?_⟩
  intro i a
  simpa only [Basis.mk_apply] using hv i a

theorem exists_coefficient_torus_haar {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (hspan : ∀ j, Submodule.span ℝ {x : U j | ∀ a, ∃ n : ℤ, x.val a = n} = ⊤) :
    ∃ μ : Measure (CoefficientTorus (K := K) U), IsProbabilityMeasure μ ∧ μ.IsAddLeftInvariant := by
  choose b hb using fun j => exists_integral_subspace_basis (U j) (hspan j)
  exact ⟨coefficientTorusHaar U b hb, inferInstance, inferInstance⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SmoothCoefficientSlice
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

noncomputable def scalarCubeNormalizationThreshold (I : Type*) [Fintype I] [DecidableEq I]
    (M : ℕ) (B T : ℝ≥0) : ℕ :=
  max 1 (max ((Fintype.card I + 1) * M)
    (max ⌈2 * scalarCubeGridBoundaryConstant I * M / volume.real (scalarCubeDomain I)⌉₊
      ⌈2 * M * scalarCubeRiemannAllowance I B T⌉₊))

theorem scalarCubeNormalizationThreshold_spec (I : Type*) [Fintype I] [DecidableEq I]
    {L M : ℕ} {B T : ℝ≥0} (h : scalarCubeNormalizationThreshold I M B T ≤ L) :
    0 < L ∧ (Fintype.card I + 1) * M ≤ L ∧
      2 * scalarCubeGridBoundaryConstant I * M / volume.real (scalarCubeDomain I) ≤ L ∧
      2 * M * scalarCubeRiemannAllowance I B T ≤ L := by
  unfold scalarCubeNormalizationThreshold at h
  rcases max_le_iff.mp h with ⟨hpos, h⟩
  rcases max_le_iff.mp h with ⟨hsize, h⟩
  rcases max_le_iff.mp h with ⟨hlarge, htest⟩
  refine ⟨hpos, hsize, ?_, ?_⟩
  · exact (Nat.le_ceil _).trans (by exact_mod_cast hlarge)
  · exact (Nat.le_ceil _).trans (by exact_mod_cast htest)

theorem scalarCube_weight_normalizer_of_threshold (I : Type*) [Fintype I] [DecidableEq I]
    (L M : ℕ) (m : Option I → ℕ) (res : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M)
    (w : (Option I → ℝ) → ℝ) {B T : ℝ≥0}
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ B) (hLip : LipschitzWith T w)
    (hmass : ∫ x, w x ∂scalarCubeMeasure I = 1)
    (h : scalarCubeNormalizationThreshold I M B T ≤ L) :
    let hs := scalarCubeNormalizationThreshold_spec I h
    1 / 2 ≤ (scalarCubeResidueWeights I L M hs.1 m res hm hmM hs.2.1).mean
      (fun z => w (fun i => (z i : ℝ) / L)) ∧
    (scalarCubeResidueWeights I L M hs.1 m res hm hmM hs.2.1).mean
      (fun z => w (fun i => (z i : ℝ) / L)) ≤ 3 / 2 := by
  exact scalarCube_weight_normalizer_bounds I L M
    (scalarCubeNormalizationThreshold_spec I h).1 m res hm hmM
    (scalarCubeNormalizationThreshold_spec I h).2.1 w hw hLip hmass
    (scalarCubeNormalizationThreshold_spec I h).2.2.1
    (scalarCubeNormalizationThreshold_spec I h).2.2.2

noncomputable def normalizedScalarCubeSourceOfThreshold (I : Type*) [Fintype I] [DecidableEq I]
    (L M : ℕ) (m : Option I → ℕ) (res : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M)
    (w : (Option I → ℝ) → ℝ) (B T : ℝ≥0) (hB : 0 < B)
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ B) (hLip : LipschitzWith T w)
    (hmass : ∫ x, w x ∂scalarCubeMeasure I = 1)
    (h : scalarCubeNormalizationThreshold I M B T ≤ L) : NormalizedScalarCubeSource I :=
  normalizedScalarCubeSourceOfWeight I L M (scalarCubeNormalizationThreshold_spec I h).1
    m res hm hmM (scalarCubeNormalizationThreshold_spec I h).2.1 w B T hB hw hLip
    (scalarCube_weight_normalizer_of_threshold I L M m res hm hmM w hw hLip hmass h).1

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

theorem scalarCubeNormalizationThreshold_le (I : Type*) [Fintype I] [DecidableEq I]
    {L M : ℕ} {B T : ℝ≥0} (hL : 0 < L) (hsize : (Fintype.card I + 1) * M ≤ L)
    (hlarge : 2 * scalarCubeGridBoundaryConstant I * M / volume.real (scalarCubeDomain I) ≤ L)
    (htest : 2 * M * scalarCubeRiemannAllowance I B T ≤ L) :
    scalarCubeNormalizationThreshold I M B T ≤ L := by
  unfold scalarCubeNormalizationThreshold
  exact max_le hL (max_le hsize (max_le (Nat.ceil_le.mpr hlarge) (Nat.ceil_le.mpr htest)))

theorem scalarCubeNormalizationThreshold_mul (I : Type*) [Fintype I] [DecidableEq I]
    {M : ℕ} (hM : 0 < M) (B T : ℝ≥0) :
    scalarCubeNormalizationThreshold I M B T ≤ M * scalarCubeNormalizationThreshold I 1 B T := by
  let L := scalarCubeNormalizationThreshold I 1 B T
  have hs := scalarCubeNormalizationThreshold_spec I (le_refl L)
  apply scalarCubeNormalizationThreshold_le I (Nat.mul_pos hM hs.1)
  · have hb : Fintype.card I + 1 ≤ L := by simpa only [Nat.mul_one] using hs.2.1
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_left M hb
  · calc
      _ = (2 * scalarCubeGridBoundaryConstant I * (1 : ℕ) / volume.real (scalarCubeDomain I)) * M := by
        push_cast
        ring
      _ ≤ (L : ℝ) * M := mul_le_mul_of_nonneg_right hs.2.2.1 (Nat.cast_nonneg M)
      _ = (M * L : ℕ) := by push_cast; ring
  · calc
      _ = (2 * (1 : ℕ) * scalarCubeRiemannAllowance I B T) * M := by
        push_cast
        ring
      _ ≤ (L : ℝ) * M := mul_le_mul_of_nonneg_right hs.2.2.2 (Nat.cast_nonneg M)
      _ = (M * L : ℕ) := by push_cast; ring

theorem scalarCubeNormalizationThreshold_power_budget (I : Type*) [Fintype I] [DecidableEq I]
    {M : ℕ} (hM : 0 < M) (B T : ℝ≥0) (p : ℕ) {E : ℝ} (hE : 0 ≤ E) :
    ⌈E * (scalarCubeNormalizationThreshold I M B T : ℝ) ^ p⌉₊ ≤
      ⌈(E * (scalarCubeNormalizationThreshold I 1 B T : ℝ) ^ p) * (M : ℝ) ^ p⌉₊ := by
  apply Nat.ceil_mono
  have hp : (scalarCubeNormalizationThreshold I M B T : ℝ) ^ p ≤
      ((M * scalarCubeNormalizationThreshold I 1 B T : ℕ) : ℝ) ^ p := by
    exact_mod_cast Nat.pow_le_pow_left (scalarCubeNormalizationThreshold_mul I hM B T) p
  apply (mul_le_mul_of_nonneg_left hp hE).trans_eq
  push_cast
  ring

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators NNReal Classical

structure SmoothCoefficientSlice (M : ℕ) (B T : ℝ≥0) where
  length : ℕ
  modulus : ℕ
  residue : ZMod modulus
  modulus_pos : 0 < modulus
  modulus_le : modulus ≤ M
  weight : (Option Empty → ℝ) → ℝ
  weight_range : ∀ x, 0 ≤ weight x ∧ weight x ≤ B
  weight_lipschitz : LipschitzWith T weight
  weight_integral : ∫ x, weight x ∂scalarCubeMeasure Empty = 1

namespace SmoothCoefficientSlice

variable {M : ℕ} {B T : ℝ≥0} (s : SmoothCoefficientSlice M B T)

abbrev Domain := ↥(coefficientResidueSet s.length s.modulus s.residue)

noncomputable def sliceWeight (x : s.Domain) : ℝ := s.weight (fun _ => (x.val : ℝ) / s.length)

theorem sliceWeight_nonneg (x : s.Domain) : 0 ≤ s.sliceWeight x := (s.weight_range _).1

noncomputable def law (hmass : 0 < ∑ x, s.sliceWeight x) : FiniteProbabilityWeights s.Domain :=
  FiniteProbabilityWeights.ofPositiveWeights s.sliceWeight s.sliceWeight_nonneg hmass

def finiteSlice (offset stride : ℤ) : FiniteCoefficientSlice where
  length := s.length
  offset := offset
  stride := stride
  modulus := s.modulus
  residue := s.residue

theorem affine_abs_le (offset : ℤ) (stride : ℕ) (x : s.Domain) :
    |((offset + (stride : ℤ) * x.val : ℤ) : ℝ)| ≤ |(offset : ℝ)| + (stride : ℝ) * s.length := by
  have hb := (s.finiteSlice offset stride).value_abs_le x
  have hb' : |(((s.finiteSlice offset stride).value x : ℤ) : ℝ)| ≤
      ((s.finiteSlice offset stride).radius : ℝ) := by exact_mod_cast hb
  simpa only [finiteSlice, FiniteCoefficientSlice.value, FiniteCoefficientSlice.radius,
    Nat.cast_add, Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs, Int.cast_natCast,
    abs_of_nonneg (Nat.cast_nonneg stride : (0 : ℝ) ≤ _)] using hb'

noncomputable def longNormalizer (h : scalarCubeNormalizationThreshold Empty M B T ≤ s.length) : ℝ :=
  (scalarCubeResidueWeights Empty s.length M (scalarCubeNormalizationThreshold_spec Empty h).1
    (fun _ => s.modulus) (fun _ => s.residue) (fun _ => s.modulus_pos) (fun _ => s.modulus_le)
    (scalarCubeNormalizationThreshold_spec Empty h).2.1).mean
    (fun z => s.weight (fun i => (z i : ℝ) / s.length))

theorem longNormalizer_bounds (h : scalarCubeNormalizationThreshold Empty M B T ≤ s.length) :
    1 / 2 ≤ s.longNormalizer h ∧ s.longNormalizer h ≤ 3 / 2 :=
  scalarCube_weight_normalizer_of_threshold Empty s.length M (fun _ => s.modulus) (fun _ => s.residue)
    (fun _ => s.modulus_pos) (fun _ => s.modulus_le) s.weight s.weight_range
    s.weight_lipschitz s.weight_integral h

theorem longNormalizer_eq_expect (h : scalarCubeNormalizationThreshold Empty M B T ≤ s.length) :
    s.longNormalizer h = 𝔼 x : s.Domain, s.sliceWeight x := by
  unfold longNormalizer
  rw [scalarCubeResidueWeights_mean]
  apply Fintype.expect_equiv (emptyScalarCubeResidueEquiv s.length (fun _ => s.modulus) (fun _ => s.residue))
  intro x
  unfold sliceWeight
  congr 1
  funext i
  cases i with
  | none => rfl
  | some a => exact a.elim

theorem long_total_pos (h : scalarCubeNormalizationThreshold Empty M B T ≤ s.length) :
    0 < ∑ x, s.sliceWeight x := by
  apply FiniteProbabilityWeights.sum_pos_of_expect_pos
  rw [← s.longNormalizer_eq_expect h]
  have hb := (s.longNormalizer_bounds h).1
  linarith

noncomputable def normalized (hB : 0 < B)
    (h : scalarCubeNormalizationThreshold Empty M B T ≤ s.length) : NormalizedScalarCubeSource Empty :=
  normalizedScalarCubeSourceOfThreshold Empty s.length M (fun _ => s.modulus) (fun _ => s.residue)
    (fun _ => s.modulus_pos) (fun _ => s.modulus_le) s.weight B T hB s.weight_range
    s.weight_lipschitz s.weight_integral h

theorem normalized_coefficientDensity (hB : 0 < B)
    (h : scalarCubeNormalizationThreshold Empty M B T ≤ s.length) (x : s.Domain) :
    (s.normalized hB h).coefficientDensity x = s.sliceWeight x / s.longNormalizer h := rfl

theorem normalized_coefficientWeights (hB : 0 < B)
    (h : scalarCubeNormalizationThreshold Empty M B T ≤ s.length)
    (hmass : 0 < ∑ x, s.sliceWeight x) : (s.normalized hB h).coefficientWeights = s.law hmass := by
  have hZ : 0 < s.longNormalizer h := by have hb := (s.longNormalizer_bounds h).1; linarith
  exact FiniteProbabilityWeights.ofDensity_div_eq_ofPositiveWeights s.sliceWeight s.sliceWeight_nonneg
    hmass hZ (s.normalized hB h).coefficientDensity_mean_one

end SmoothCoefficientSlice

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CommonSupportRadius
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def commonSupportRadius {D : Type*} [Fintype D] (H : D → ℝ) : ℕ :=
  ⌈∑ d, H d⌉₊

theorem commonSupportRadius_le {D : Type*} [Fintype D] (H : D → ℝ)
    (hH : ∀ d, 0 ≤ H d) (d : D) : H d ≤ (commonSupportRadius H : ℝ) := by
  classical
  exact (Finset.single_le_sum (fun i _ => hH i) (Finset.mem_univ d)).trans (Nat.le_ceil _)

theorem commonSupportRadius_upper {D : Type*} [Fintype D] (H : D → ℝ)
    (hH : ∀ d, 0 ≤ H d) : (commonSupportRadius H : ℝ) ≤ (∑ d, H d) + 1 :=
  (Nat.ceil_lt_add_one (Finset.sum_nonneg (fun d _ => hH d))).le

theorem commonSupportRadius_uniform {D : Type*} [Fintype D] (H : D → ℝ)
    {C : ℝ} (hH : ∀ d, 0 ≤ H d) (hC : ∀ d, H d ≤ C) :
    (commonSupportRadius H : ℝ) ≤ Fintype.card D * C + 1 := by
  apply (commonSupportRadius_upper H hH).trans
  have hh := Finset.sum_le_sum (fun d (_ : d ∈ (Finset.univ : Finset D)) => hC d)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using add_le_add hh le_rfl

theorem commonSupport_fundamental_boxes {D : Type*} [Fintype D] {J : D → Type*}
    (H : D → ℝ) (K : D → ℕ) (center y : ∀ d, J d → ℤ)
    (hH : ∀ d, 0 ≤ H d) (hK : ∀ d, 0 < K d)
    (hy : ∀ d j, |(y d j : ℝ) - center d j| ≤ H d * K d) :
    ∀ d, centeredFundamentalBox (commonSupportRadius H) (K d) (center d) (y d) := by
  intro d
  exact centeredFundamentalBox_of_support (center d) (y d) (hK d) (commonSupportRadius_le H hH d) (hy d)

end Erdos3

end

end OAI
end

