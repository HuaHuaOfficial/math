import RootEulerLower

set_option autoImplicit false
open scoped BigOperators

namespace G5.RootUniformTruncation
open G5.RootSieveAssembly G5.RootSieveExpectation G5.RootBlockBounds G5.RootEulerLower

lemma half_geometric_sum (n : ℕ) :
    (∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j) = 2 * (1 - (1 / 2 : ℝ) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

lemma half_geometric_sum_le (n : ℕ) :
    (∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j) ≤ 2 := by
  rw [half_geometric_sum]
  have h : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
  linarith

lemma nat_add_one_le_two_pow (n : ℕ) : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Nat.cast_add_one, pow_succ]
      have hn : (0 : ℝ) ≤ n := by positivity
      nlinarith

noncomputable def delta (E : ℝ) (m j : ℕ) : ℝ := E / (2 : ℝ) ^ (2 * (m + j) + 1)

lemma delta_factor (E : ℝ) (m j : ℕ) :
    delta E m j = (E / (2 : ℝ) ^ (2 * m + 1)) * (1 / 4 : ℝ) ^ j := by
  unfold delta
  rw [show 2 * (m + j) + 1 = (2 * m + 1) + 2 * j by omega, pow_add, pow_mul]
  norm_num
  rw [div_pow, one_pow]
  field_simp

theorem exists_uniform_delta (E : ℝ) (hE : 0 ≤ E) :
    ∃ m : ℕ, ∀ n : ℕ, (∑ j ∈ Finset.range n, delta E m j) ≤ 1 / 4 := by
  obtain ⟨m, hm⟩ := exists_nat_gt (8 * E)
  have hpower : 8 * E ≤ (2 : ℝ) ^ (2 * m + 1) := by
    have ht := nat_add_one_le_two_pow (2 * m + 1)
    push_cast at ht
    nlinarith
  have hbase : E / (2 : ℝ) ^ (2 * m + 1) ≤ 1 / 8 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ (2 * m + 1))).mpr
    linarith
  refine ⟨m, fun n => ?_⟩
  calc
    (∑ j ∈ Finset.range n, delta E m j) ≤
        ∑ j ∈ Finset.range n, (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ j := by
      apply Finset.sum_le_sum
      intro j hj
      rw [delta_factor]
      calc
        (E / (2 : ℝ) ^ (2 * m + 1)) * (1 / 4 : ℝ) ^ j ≤
            (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ j :=
          mul_le_mul_of_nonneg_right hbase (by positivity)
        _ ≤ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ j := by gcongr; norm_num
    _ = (1 / 8 : ℝ) * (∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ 1 / 4 := by have h := half_geometric_sum_le n; linarith

variable {κ : ℕ → Type*} [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)]

def upper (g : ∀ j, κ j → ℝ) (m j : ℕ) : ℝ := modelTruncation (g j) (2 * (m + j))
def lower (g : ∀ j, κ j → ℝ) (m j : ℕ) : ℝ := modelTruncation (g j) (2 * (m + j) + 1)
def bulk (g : ∀ j, κ j → ℝ) (j : ℕ) : ℝ := ∏ i, (1 - g j i)

/-- A single base truncation works uniformly for every finite number of blocks. -/
theorem uniform_model_bounds (g : ∀ j, κ j → ℝ) (c C : ℝ) (hc : 0 < c)
    (hg : ∀ j i, 0 ≤ g j i) (hgc : ∀ j i, g j i ≤ 1 - c)
    (hsum : ∀ j, (∑ i, g j i) ≤ C) :
    ∃ m : ℕ, ∀ n : ℕ,
      (1 / 2 : ℝ) * (∏ j ∈ Finset.range n, bulk g j) ≤
        (∏ j ∈ Finset.range n, upper g m j) -
          blockError (Finset.range n) (upper g m) (lower g m) ∧
      (∏ j ∈ Finset.range n, upper g m j) ≤
        2 * (∏ j ∈ Finset.range n, bulk g j) := by
  let E := Real.exp (2 * C + C / c)
  obtain ⟨m, hm⟩ := exists_uniform_delta E (Real.exp_pos _).le
  refine ⟨m, fun n => ?_⟩
  apply block_model_bounds (Finset.range n) (upper g m) (bulk g) (lower g m) (delta E m)
  · intro j hj
    apply Finset.prod_nonneg
    intro i hi
    have h := hgc j i
    linarith
  · intro j hj
    exact (model_bounds (g j) (m + j) (hg j) (fun i => by have h := hgc j i; linarith)).2
  · intro j hj
    exact (model_bounds (g j) (m + j) (hg j) (fun i => by have h := hgc j i; linarith)).1
  · intro j hj
    unfold delta E
    positivity
  · intro j hj
    simpa only [upper, lower, bulk, delta, E] using
      block_relative_error (g j) c C (m + j) hc (hg j) (hgc j) (hsum j)
  · exact hm n

end G5.RootUniformTruncation

#print axioms G5.RootUniformTruncation.exists_uniform_delta
#print axioms G5.RootUniformTruncation.uniform_model_bounds
