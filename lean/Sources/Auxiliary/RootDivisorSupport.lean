import RootUniformTruncation

set_option autoImplicit false
open scoped BigOperators

namespace G5.RootDivisorSupport
open G5.RootUniformTruncation

lemma weighted_half_sum (n : ℕ) :
    (∑ j ∈ Finset.range n, (j : ℝ) * (1 / 2 : ℝ) ^ j) +
      2 * ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n = 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Finset.sum_range_succ, Nat.cast_add_one, pow_succ]
      nlinarith

lemma weighted_half_sum_le (n : ℕ) :
    (∑ j ∈ Finset.range n, (j : ℝ) * (1 / 2 : ℝ) ^ j) ≤ 2 := by
  have h := weighted_half_sum n
  have htail : 0 ≤ 2 * ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n := by positivity
  linarith

theorem exponent_sum_le (m n : ℕ) :
    (∑ j ∈ Finset.range n, ((2 * (m + j) + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j) ≤
      4 * (m : ℝ) + 6 := by
  have he : (∑ j ∈ Finset.range n, ((2 * (m + j) + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j) =
      (2 * (m : ℝ) + 1) * (∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j) +
      2 * (∑ j ∈ Finset.range n, (j : ℝ) * (1 / 2 : ℝ) ^ j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    push_cast
    ring
  rw [he]
  have h1 := half_geometric_sum_le n
  have h2 := weighted_half_sum_le n
  have hm : 0 ≤ (m : ℝ) := by positivity
  nlinarith

lemma prod_rpow_same {ι : Type*} (s : Finset ι) (z : ℝ) (hz : 0 < z) (e : ι → ℝ) :
    (∏ i ∈ s, z ^ e i) = z ^ (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, Real.rpow_add hz]

/-- The actual product of selected prime norms stays below a fixed power of the sieve limit. -/
theorem selected_product_le (d : ℕ → Finset ℕ) (m n : ℕ) (z : ℝ) (hz : 1 ≤ z)
    (hsize : ∀ j ∈ Finset.range n, (d j).card ≤ 2 * (m + j) + 1)
    (hprime : ∀ j ∈ Finset.range n, ∀ p ∈ d j, (p : ℝ) ≤ z ^ ((1 / 2 : ℝ) ^ j)) :
    (∏ j ∈ Finset.range n, ∏ p ∈ d j, (p : ℝ)) ≤ z ^ (4 * (m : ℝ) + 6) := by
  have hzpos : 0 < z := lt_of_lt_of_le zero_lt_one hz
  have hinner (j : ℕ) (hj : j ∈ Finset.range n) :
      (∏ p ∈ d j, (p : ℝ)) ≤ z ^ (((2 * (m + j) + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j) := by
    calc
      (∏ p ∈ d j, (p : ℝ)) ≤ ∏ _p ∈ d j, z ^ ((1 / 2 : ℝ) ^ j) := by
        apply Finset.prod_le_prod₀ (fun p _ => Nat.cast_nonneg p)
        intro p hp
        exact hprime j hj p hp
      _ = (z ^ ((1 / 2 : ℝ) ^ j)) ^ (d j).card := Finset.prod_const _
      _ = z ^ (((1 / 2 : ℝ) ^ j) * ((d j).card : ℝ)) := by
        rw [Real.rpow_mul hzpos.le, Real.rpow_natCast]
      _ ≤ z ^ (((2 * (m + j) + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j) := by
        apply Real.rpow_le_rpow_of_exponent_le hz
        have hc : ((d j).card : ℝ) ≤ ((2 * (m + j) + 1 : ℕ) : ℝ) := by
          exact_mod_cast hsize j hj
        have hq : 0 ≤ (1 / 2 : ℝ) ^ j := by positivity
        nlinarith
  calc
    (∏ j ∈ Finset.range n, ∏ p ∈ d j, (p : ℝ)) ≤
        ∏ j ∈ Finset.range n, z ^ (((2 * (m + j) + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j) := by
      exact Finset.prod_le_prod₀
        (fun j _ => Finset.prod_nonneg fun p _ => Nat.cast_nonneg p) hinner
    _ = z ^ (∑ j ∈ Finset.range n,
        ((2 * (m + j) + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j) :=
      prod_rpow_same _ z hzpos _
    _ ≤ z ^ (4 * (m : ℝ) + 6) := Real.rpow_le_rpow_of_exponent_le hz (exponent_sum_le m n)

end G5.RootDivisorSupport

#print axioms G5.RootDivisorSupport.exponent_sum_le
#print axioms G5.RootDivisorSupport.selected_product_le
