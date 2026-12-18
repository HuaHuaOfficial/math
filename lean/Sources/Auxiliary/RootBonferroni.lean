import RootSieveAssembly

/-!
# Actual truncated inclusion-exclusion

The inequalities here concern the explicit alternating subset sum, rather than
an abstract lower/upper envelope. They supply the block bounds used in CP01.
-/

set_option autoImplicit false

open scoped BigOperators

namespace G5.RootBonferroni

def truncation (b m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (b.choose k : ℝ)

def avoidance (b : ℕ) : ℝ := if b = 0 then 1 else 0

lemma truncation_succ (b m : ℕ) :
    truncation (b + 1) m = (-1 : ℝ) ^ m * (b.choose m : ℝ) := by
  unfold truncation
  exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := b) (m := m))

lemma truncation_zero (m : ℕ) : truncation 0 m = 1 := by
  unfold truncation
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k hk hk0
    simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk0)]
  · simp

lemma avoidance_nonneg (b : ℕ) : 0 ≤ avoidance b := by
  unfold avoidance
  split_ifs <;> norm_num

theorem even_upper (b m : ℕ) : avoidance b ≤ truncation b (2 * m) := by
  cases b with
  | zero => simp [avoidance, truncation_zero]
  | succ b =>
      rw [truncation_succ]
      simp only [pow_mul, neg_one_sq, one_pow, one_mul]
      simp [avoidance]

theorem odd_lower (b m : ℕ) : truncation b (2 * m + 1) ≤ avoidance b := by
  cases b with
  | zero => simp [avoidance, truncation_zero]
  | succ b =>
      rw [truncation_succ]
      simp only [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, neg_mul, one_mul]
      simp [avoidance]

theorem even_nonneg (b m : ℕ) : 0 ≤ truncation b (2 * m) :=
  (avoidance_nonneg b).trans (even_upper b m)

theorem upper_sub_lower (b m : ℕ) :
    truncation b (2 * m) - truncation b (2 * m + 1) =
      (b.choose (2 * m + 1) : ℝ) := by
  have hstep : truncation b (2 * m + 1) = truncation b (2 * m) +
      (-1 : ℝ) ^ (2 * m + 1) * (b.choose (2 * m + 1) : ℝ) := by
    unfold truncation
    rw [Finset.sum_range_succ]
  rw [hstep]
  simp only [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, neg_mul]
  ring

variable {ι α : Type*} [DecidableEq ι]

noncomputable def hitCount (s : Finset ι) (P : ι → Prop) : ℕ := by
  classical
  exact (s.filter P).card

noncomputable def subsetTruncation (s : Finset ι) (P : ι → Prop) (m : ℕ) : ℝ := by
  classical
  exact ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k *
    ∑ t ∈ s.powersetCard k, if (∀ i ∈ t, P i) then (1 : ℝ) else 0

lemma subset_moment_eq_choose (s : Finset ι) (P : ι → Prop) (k : ℕ) :
    (by classical exact
      ∑ t ∈ s.powersetCard k, if (∀ i ∈ t, P i) then (1 : ℝ) else 0) =
      ((hitCount s P).choose k : ℝ) := by
  classical
  have hfilter : (s.powersetCard k).filter (fun t => ∀ i ∈ t, P i) =
      (s.filter P).powersetCard k := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff]
    constructor
    · rintro ⟨⟨hts, hcard⟩, htP⟩
      exact ⟨fun i hi => ⟨hts hi, htP i hi⟩, hcard⟩
    · rintro ⟨ht, hcard⟩
      exact ⟨⟨fun i hi => (ht hi).1, hcard⟩, fun i hi => (ht hi).2⟩
  rw [← Finset.sum_filter, hfilter]
  simp [hitCount, Finset.card_powersetCard]

theorem subsetTruncation_eq (s : Finset ι) (P : ι → Prop) (m : ℕ) :
    subsetTruncation s P m = truncation (hitCount s P) m := by
  classical
  unfold subsetTruncation truncation
  apply Finset.sum_congr rfl
  intro k hk
  rw [subset_moment_eq_choose]

theorem hitCount_eq_zero_iff (s : Finset ι) (P : ι → Prop) :
    hitCount s P = 0 ↔ ∀ i ∈ s, ¬ P i := by
  classical
  simp [hitCount, Finset.filter_eq_empty_iff]

/-- Bonferroni bounds for explicit subset sums at an actual point. -/
theorem subset_bounds (s : Finset ι) (P : ι → Prop) (m : ℕ) :
    subsetTruncation s P (2 * m + 1) ≤ avoidance (hitCount s P) ∧
      avoidance (hitCount s P) ≤ subsetTruncation s P (2 * m) := by
  rw [subsetTruncation_eq, subsetTruncation_eq]
  exact ⟨odd_lower _ _, even_upper _ _⟩

/-- Integration against any finite nonnegative weight preserves both bounds. -/
theorem weighted_subset_bounds (Ω : Finset α) (w : α → ℝ)
    (s : Finset ι) (bad : ι → α → Prop) (m : ℕ)
    (hw : ∀ a ∈ Ω, 0 ≤ w a) :
    (∑ a ∈ Ω, w a * subsetTruncation s (fun i => bad i a) (2 * m + 1)) ≤
      (∑ a ∈ Ω, w a * avoidance (hitCount s (fun i => bad i a))) ∧
    (∑ a ∈ Ω, w a * avoidance (hitCount s (fun i => bad i a))) ≤
      (∑ a ∈ Ω, w a * subsetTruncation s (fun i => bad i a) (2 * m)) := by
  constructor
  · apply Finset.sum_le_sum
    intro a ha
    exact mul_le_mul_of_nonneg_left (subset_bounds s (fun i => bad i a) m).1 (hw a ha)
  · apply Finset.sum_le_sum
    intro a ha
    exact mul_le_mul_of_nonneg_left (subset_bounds s (fun i => bad i a) m).2 (hw a ha)

end G5.RootBonferroni

#print axioms G5.RootBonferroni.subset_bounds
#print axioms G5.RootBonferroni.upper_sub_lower
#print axioms G5.RootBonferroni.weighted_subset_bounds
