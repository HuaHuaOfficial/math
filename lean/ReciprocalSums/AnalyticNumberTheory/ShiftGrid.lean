import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-!
A finite translation and variation estimate for the grid weights in the
off-diagonal switched correlation. The integer interval is translated
to 0, ..., N. The two maps into the grid need only be monotone.
-/

namespace GoldbachShift
open Finset
open scoped Classical ComplexConjugate

/-- Interior variation of a sequence on 0, ..., N. -/
noncomputable def variation (N : ℕ) (u : ℕ → ℂ) : ℝ :=
  ∑ t ∈ range N, ‖u (t + 1) - u t‖

variable {α ι : Type*} [LinearOrder α]

/-- A single jump, with the left endpoint excluded. -/
noncomputable def jump (c x : α) : ℂ := if c < x then 1 else 0

theorem jump_var (N : ℕ) (c : α) {f : ℕ → α} (hf : Monotone f) :
    variation N (fun t => jump c (f t)) ≤ 1 := by
  have hstep (t : ℕ) :
      ‖jump c (f (t + 1)) - jump c (f t)‖ =
        ‖jump c (f (t + 1))‖ - ‖jump c (f t)‖ := by
    by_cases h : c < f t
    · have ht := h.trans_le (hf (Nat.le_succ t))
      simp [jump, h, ht]
    · simp [jump, h]
  unfold variation
  simp_rw [hstep]
  rw [sum_range_sub (fun t => ‖jump c (f t)‖)]
  exact (sub_le_self _ (norm_nonneg _)).trans (by unfold jump; split <;> simp)

/-- One interval contributes at most two jumps. -/
noncomputable def cell (l u : α) (z : ℂ) (x : α) : ℂ :=
  if x ∈ Set.Ioc l u then z else 0

theorem cell_eq {l u : α} (h : l ≤ u) (z : ℂ) (x : α) :
    cell l u z x = z * (jump l x - jump u x) := by
  by_cases hu : u < x
  · have hl := h.trans_lt hu
    simp [cell, jump, hl, hu, not_le.mpr hu]
  · have hxu := le_of_not_gt hu
    by_cases hl : l < x <;> simp [cell, jump, hl, hu, hxu]

theorem cell_var (N : ℕ) {l u : α} (h : l ≤ u) {z : ℂ} (hz : ‖z‖ ≤ 1)
    {f : ℕ → α} (hf : Monotone f) : variation N (fun t => cell l u z (f t)) ≤ 2 := by
  calc
    _ ≤ variation N (fun t => jump l (f t)) + variation N (fun t => jump u (f t)) := by
      unfold variation
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro t _
      dsimp only
      rw [cell_eq h, cell_eq h, ← mul_sub, norm_mul, sub_sub_sub_comm]
      exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans (norm_sub_le _ _)
    _ ≤ 1 + 1 := add_le_add (jump_var N l hf) (jump_var N u hf)
    _ = 2 := one_add_one_eq_two

/-- A finite collection of disjoint half-open cells. Windows of unequal
lengths and arbitrary omitted cells are allowed. -/
structure Grid (ι α : Type*) [LinearOrder α] where
  cells : Finset ι
  lo : ι → α
  hi : ι → α
  le : ∀ i ∈ cells, lo i ≤ hi i
  disjoint : ∀ i ∈ cells, ∀ j ∈ cells, i ≠ j →
    Disjoint (Set.Ioc (lo i) (hi i)) (Set.Ioc (lo j) (hi j))

namespace Grid

variable (G : Grid ι α) (z : ι → ℂ)

noncomputable def weight (x : α) : ℂ :=
  ∑ i ∈ G.cells, cell (G.lo i) (G.hi i) (z i) x

theorem weight_bound (hz : ∀ i ∈ G.cells, ‖z i‖ ≤ 1) (x : α) :
    ‖G.weight z x‖ ≤ 1 := by
  unfold weight
  by_cases hx : ∃ i ∈ G.cells, x ∈ Set.Ioc (G.lo i) (G.hi i)
  · obtain ⟨i, hi, hxi⟩ := hx
    rw [sum_eq_single_of_mem i hi]
    · simpa [cell, hxi] using hz i hi
    · intro j hj hne
      have hneg := Set.disjoint_left.mp (G.disjoint i hi j hj hne.symm) hxi
      exact ite_eq_right hneg
  · have hzero : ∀ i ∈ G.cells, cell (G.lo i) (G.hi i) (z i) x = 0 := by
      intro i hi
      exact ite_eq_right (fun h => hx ⟨i, hi, h⟩)
    rw [sum_eq_zero hzero]
    simp

theorem weight_var (N : ℕ) (hz : ∀ i ∈ G.cells, ‖z i‖ ≤ 1)
    {f : ℕ → α} (hf : Monotone f) :
    variation N (fun t => G.weight z (f t)) ≤ 2 * (G.cells.card : ℝ) := by
  calc
    _ ≤ ∑ i ∈ G.cells, variation N (fun t => cell (G.lo i) (G.hi i) (z i) (f t)) := by
      unfold variation weight
      rw [sum_comm (s := G.cells)]
      apply sum_le_sum
      intro t _
      rw [← sum_sub_distrib]
      exact norm_sum_le _ _
    _ ≤ ∑ _i ∈ G.cells, (2 : ℝ) := by
      exact sum_le_sum (fun i hi => cell_var N (G.le i hi) (hz i hi) hf)
    _ = 2 * (G.cells.card : ℝ) := by simp [mul_comm]

/-- The maps may hit different cells. Both exterior jumps are accounted
for separately in the translation estimate below. -/
noncomputable def pair (f g : ℕ → α) (t : ℕ) : ℂ :=
  G.weight z (f t) * conj (G.weight z (g t))

theorem pair_bound (hz : ∀ i ∈ G.cells, ‖z i‖ ≤ 1) (f g : ℕ → α) (t : ℕ) :
    ‖G.pair z f g t‖ ≤ 1 := by
  rw [pair, norm_mul, Complex.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (G.weight_bound z hz _)).trans (G.weight_bound z hz _)

theorem pair_var (N : ℕ) (hz : ∀ i ∈ G.cells, ‖z i‖ ≤ 1)
    {f g : ℕ → α} (hf : Monotone f) (hg : Monotone g) :
    variation N (G.pair z f g) ≤ 4 * (G.cells.card : ℝ) := by
  have hprod {a b c d : ℂ} (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
      ‖a * conj b - c * conj d‖ ≤ ‖a - c‖ + ‖b - d‖ := by
    rw [show a * conj b - c * conj d = (a - c) * conj b + c * conj (b - d)
        by rw [map_sub]; ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
    exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hb)
      (mul_le_of_le_one_left (norm_nonneg _) hc)
  calc
    _ ≤ variation N (fun t => G.weight z (f t)) +
          variation N (fun t => G.weight z (g t)) := by
      unfold variation pair
      rw [← sum_add_distrib]
      exact sum_le_sum (fun _ _ => hprod (G.weight_bound z hz _) (G.weight_bound z hz _))
    _ ≤ 2 * (G.cells.card : ℝ) + 2 * (G.cells.card : ℝ) :=
      add_le_add (G.weight_var z N hz hf) (G.weight_var z N hz hg)
    _ = 4 * (G.cells.card : ℝ) := by ring

end Grid

/-- U can contain an arbitrary fixed phase. -/
noncomputable def shifted (N : ℕ) (A U : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ t ∈ range (N + 1), A t * U (t + k)

/-- The average uses shifts 1, ..., J. -/
noncomputable def average (J : ℕ) (U : ℕ → ℂ) (t : ℕ) : ℂ :=
  (J : ℂ)⁻¹ * ∑ j ∈ range J, U (t + (j + 1))

theorem shift_step_eq (N : ℕ) (A U : ℕ → ℂ) (k : ℕ) :
    shifted N A U (k + 1) - shifted N A U k =
      (∑ t ∈ range N, (A t - A (t + 1)) * U (t + (k + 1))) +
        (A N * U (N + (k + 1)) - A 0 * U k) := by
  unfold shifted
  rw [sum_range_succ, sum_range_succ' (fun t => A t * U (t + k)) N]
  simp only [sub_mul, sum_sub_distrib, Nat.zero_add, Nat.add_assoc, Nat.add_comm 1 k]
  abel

theorem shift_step {N J : ℕ} {A U : ℕ → ℂ} {M : ℝ} (hA : ∀ t, ‖A t‖ ≤ 1)
    (hU : ∀ t ≤ N + J, ‖U t‖ ≤ M) {k : ℕ} (hk : k < J) :
    ‖shifted N A U (k + 1) - shifted N A U k‖ ≤ (variation N A + 2) * M := by
  rw [shift_step_eq, add_mul, two_mul]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (norm_sum_le _ _).trans
    unfold variation
    rw [sum_mul]
    apply sum_le_sum
    intro t ht
    rw [norm_mul, norm_sub_rev]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact hU _ (by have := mem_range.mp ht; omega)
  · apply norm_sub_le_of_le
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hA N)).trans (hU _ (by omega))
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hA 0)).trans (hU _ (by omega))

theorem shift_distance {N J : ℕ} {A U : ℕ → ℂ} {M : ℝ} (hA : ∀ t, ‖A t‖ ≤ 1)
    (hU : ∀ t ≤ N + J, ‖U t‖ ≤ M) {j : ℕ} (hj : j ≤ J) :
    ‖shifted N A U j - shifted N A U 0‖ ≤ (j : ℝ) * ((variation N A + 2) * M) := by
  rw [← sum_range_sub (shifted N A U) j]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _k ∈ range j, (variation N A + 2) * M :=
      sum_le_sum (fun _ hk => shift_step hA hU ((mem_range.mp hk).trans_le hj))
    _ = _ := by simp

theorem average_sub_eq {N J : ℕ} (A U : ℕ → ℂ) (hJ : 0 < J) :
    (J : ℂ) * (shifted N A (average J U) 0 - shifted N A U 0) =
      ∑ j ∈ range J, (shifted N A U (j + 1) - shifted N A U 0) := by
  rw [mul_sub, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  congr 1
  unfold shifted
  rw [sum_comm (s := range J), mul_sum]
  apply sum_congr rfl
  intro t _
  rw [Nat.add_zero, average, ← mul_sum, mul_left_comm, ← mul_assoc (J : ℂ),
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hJ.ne'), one_mul]

/-- Short translation of a sequence of bounded variation. The constant
two charges the two endpoints of the finite testing interval. -/
theorem average_error {N J : ℕ} {A U : ℕ → ℂ} {M : ℝ} (hJ : 0 < J)
    (hA : ∀ t, ‖A t‖ ≤ 1) (hU : ∀ t ≤ N + J, ‖U t‖ ≤ M) :
    ‖shifted N A (average J U) 0 - shifted N A U 0‖ ≤
      (J : ℝ) * ((variation N A + 2) * M) := by
  have hM := (norm_nonneg (U 0)).trans (hU 0 (Nat.zero_le _))
  have hv : 0 ≤ variation N A := sum_nonneg fun _ _ => norm_nonneg _
  apply (mul_le_mul_iff_of_pos_left (Nat.cast_pos.mpr hJ : (0 : ℝ) < J)).mp
  rw [← Complex.norm_natCast J, ← norm_mul, average_sub_eq A U hJ]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ range J, (J : ℝ) * ((variation N A + 2) * M) := by
      apply sum_le_sum
      intro j hj
      have hle : j + 1 ≤ J := mem_range.mp hj
      exact (shift_distance hA hU hle).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (by positivity))
    _ = _ := by simp

theorem cauchy_average (N : ℕ) {A : ℕ → ℂ} (hA : ∀ t, ‖A t‖ ≤ 1) (W : ℕ → ℂ) :
    ‖shifted N A W 0‖ ≤ Real.sqrt (((N : ℝ) + 1) * ∑ t ∈ range (N + 1), ‖W t‖ ^ 2) := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ t ∈ range (N + 1), ‖W t‖ := by
      apply sum_le_sum
      intro t _
      rw [norm_mul, Nat.add_zero]
      exact mul_le_of_le_one_left (norm_nonneg _) (hA t)
    _ ≤ _ := by
      apply Real.le_sqrt_of_sq_le
      simpa using sum_mul_sq_le_sq_mul_sq (range (N + 1)) (fun _ => (1 : ℝ)) (fun t => ‖W t‖)

/-- The analytic input for the off-diagonal correlation is now just the
local second moment of the short average. No assumption is made about
the relative positions of the two cells hit at the same time. -/
theorem grid_correlation (G : Grid ι α) (z : ι → ℂ) {f g : ℕ → α} {N J : ℕ}
    {U : ℕ → ℂ} {M : ℝ} (hz : ∀ i ∈ G.cells, ‖z i‖ ≤ 1)
    (hf : Monotone f) (hg : Monotone g) (hJ : 0 < J)
    (hU : ∀ t ≤ N + J, ‖U t‖ ≤ M) :
    ‖∑ t ∈ range (N + 1), G.weight z (f t) * conj (G.weight z (g t)) * U t‖ ≤
      Real.sqrt (((N : ℝ) + 1) * ∑ t ∈ range (N + 1), ‖average J U t‖ ^ 2) +
      (J : ℝ) * ((4 * (G.cells.card : ℝ) + 2) * M) := by
  have hM := (norm_nonneg (U 0)).trans (hU 0 (Nat.zero_le _))
  let A := G.pair z f g
  let W := average J U
  have hA : ∀ t, ‖A t‖ ≤ 1 := G.pair_bound z hz f g
  have he : (∑ t ∈ range (N + 1), G.weight z (f t) * conj (G.weight z (g t)) * U t)
      = shifted N A W 0 - (shifted N A W 0 - shifted N A U 0) := by
    rw [sub_sub_cancel]
    simp only [shifted, Nat.add_zero, A, Grid.pair]
  rw [he]
  apply (norm_sub_le _ _).trans
  apply add_le_add (cauchy_average N hA W)
  apply (average_error hJ hA hU).trans
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (add_le_add_left (G.pair_var z N hz hf hg) 2) hM)
    (Nat.cast_nonneg _)

end GoldbachShift
