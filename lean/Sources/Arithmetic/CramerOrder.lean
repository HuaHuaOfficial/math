import AstraCubeAdjust

/-! The explicit adjacent truncation orders and their exponential savings.
For u=(log H)^(1/10), the choice m=ceil(u²) suffices even with the
telescoping normalization bound. -/
open Finset
noncomputable section
namespace AstraCramer

def order (u : ℝ) := ⌈u^2⌉₊
def depth (u : ℝ) := 2*order u+1

variable {u : ℝ} {T Q : ℕ}

theorem depth_lower (u : ℝ) : u^2 ≤ (depth u:ℝ)/2 := by
  have h : u^2 ≤ (order u:ℝ) := Nat.le_ceil _
  unfold depth
  push_cast
  linarith

theorem depth_upper (hu : 1 ≤ u) : (depth u:ℝ) ≤ 5*u^2 := by
  have h : (order u:ℝ) < u^2+1 := Nat.ceil_lt_add_one (sq_nonneg u)
  unfold depth
  push_cast
  nlinarith

theorem pow_to_exp (hQ : (Q:ℝ) ≤ Real.exp u) (k : ℕ) :
    (Q:ℝ)^k ≤ Real.exp ((k:ℝ)*u) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hQ _

theorem trunc_to_exp (hu : 1 ≤ u) (hQ : (Q:ℝ) ≤ Real.exp u) (k : ℕ) :
    truncCost Q k ≤ Real.exp ((k:ℝ)+k*(2*u)) := by
  have he : 2 ≤ Real.exp u := (show 2 ≤ u+1 by linarith).trans (Real.add_one_le_exp _)
  have h : (Q:ℝ)+1 ≤ Real.exp (2*u) := by
    rw [two_mul,Real.exp_add]
    nlinarith
  rw [Real.exp_add,Real.exp_nat_mul (2*u)]
  exact mul_le_mul (Real.add_one_le_exp _) (pow_le_pow_left₀ (by positivity) h _)
    (by positivity) (Real.exp_pos _).le

theorem tail_budget (hu : 3*(T:ℝ)+1 ≤ u) (hQ : (Q:ℝ) ≤ Real.exp u) :
    (Q:ℝ)^T * (((Q:ℝ)^T)^2 / (2:ℝ)^depth u) * Real.exp u ≤ 1 := by
  have hh : 0 ≤ u := by linarith [Nat.cast_nonneg (α:=ℝ) T]
  have hm : 0 < (2:ℝ)^depth u := by positivity
  have h2 : Real.exp (1/2) ≤ 2 := by
    refine (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans ?_
    norm_num
  have h3 : (T:ℝ)*u + ((T:ℝ)*u+(T:ℝ)*u) + u ≤ (depth u:ℝ)*(1/2) := by
    nlinarith only [mul_le_mul_of_nonneg_right hu hh,depth_lower u]
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_one hm]
  calc
    _ ≤ Real.exp ((T:ℝ)*u) * Real.exp ((T:ℝ)*u)^2 * Real.exp u := by
      have h := pow_to_exp hQ T
      gcongr
    _ ≤ Real.exp ((depth u:ℝ)*(1/2)) := by
      rw [sq,← Real.exp_add,← Real.exp_add,← Real.exp_add]
      exact Real.exp_le_exp.mpr h3
    _ ≤ _ := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le h2 _

end AstraCramer
#check AstraCramer.tail_budget
#print axioms AstraCramer.depth_upper
#print axioms AstraCramer.trunc_to_exp
#print axioms AstraCramer.tail_budget
