import AstraCramerOrder

/-! Explicit control of every empirical CRT error for the full
exp((log H)^(1/10)) cutoff. -/
noncomputable section
namespace AstraCramer

variable {u : ℝ} {T r Q H : ℕ}

def budget (r T : ℕ) := (T:ℝ)+5*((r:ℝ)+1)+16

theorem budget_one (h : budget r T ≤ u) : 1 ≤ u := by
  unfold budget at h
  linarith [Nat.cast_nonneg (α:=ℝ) T,Nat.cast_nonneg (α:=ℝ) r]

theorem exponent_budget (h : budget r T ≤ u) :
    (T:ℝ)*u + ((depth u:ℝ)+depth u*(2*u)) + ((r:ℝ)+1)*(depth u*u) + u ≤ u^10 := by
  have hu := budget_one h
  have hu0 : 0 ≤ u := by linarith
  have h1 : u ≤ u^3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hu (by decide : 1 ≤ (3:ℕ))
  have h2 := pow_le_pow_right₀ hu (by decide : 2 ≤ (3:ℕ))
  have hd := depth_upper hu
  have h3 : (depth u:ℝ)*u ≤ 5*u^3 := by
    nlinarith only [mul_le_mul_of_nonneg_right hd hu0]
  calc
    _ ≤ budget r T * u^3 := by
      unfold budget
      nlinarith only [h1,mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) T),
        hd,h2,h3,mul_le_mul_of_nonneg_left h3 (show 0 ≤ (r:ℝ)+1 by positivity)]
    _ ≤ u*u^3 := mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ u^10 := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ hu (by decide)

theorem modulus_window (h : budget r T ≤ u) (hQ : (Q:ℝ) ≤ Real.exp u)
    (hH : Real.exp (u^10) ≤ (H:ℝ)) :
    (r+2)*Q^(depth u) ≤ H := by
  have hu : 0 ≤ u := zero_le_one.trans (budget_one h)
  have hr : (r:ℝ)+2 ≤ Real.exp u := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    unfold budget at h
    linarith [Nat.cast_nonneg (α:=ℝ) T,Nat.cast_nonneg (α:=ℝ) r]
  have ht : u+(depth u:ℝ)*u ≤ u^10 := by
    refine le_trans ?_ (exponent_budget h)
    linarith only [show 0 ≤ (T:ℝ)*u by positivity,
      show 0 ≤ (depth u:ℝ) by positivity,show 0 ≤ (depth u:ℝ)*u by positivity,
      show 0 ≤ ((r:ℝ)+1)*(depth u*u) by positivity]
  have hc := mul_le_mul hr (pow_to_exp hQ (depth u)) (by positivity) (Real.exp_pos _).le
  rw [← Real.exp_add] at hc
  exact_mod_cast hc.trans ((Real.exp_le_exp.mpr ht).trans hH)

theorem empirical_budget (h : budget r T ≤ u) (hQ : (Q:ℝ) ≤ Real.exp u)
    (hH : Real.exp (u^10) ≤ (H:ℝ)) :
    (Q:ℝ)^T * truncCost Q (depth u) * ((Q^(depth u):ℕ):ℝ)^(r+1) * Real.exp u ≤ (H:ℝ) := by
  have h1 := pow_to_exp hQ T
  have h2 := trunc_to_exp (budget_one h) hQ (depth u)
  have h3 := pow_le_pow_left₀ (by positivity) (pow_to_exp hQ (depth u)) (r+1)
  rw [← Real.exp_nat_mul,Nat.cast_add,Nat.cast_one] at h3
  rw [Nat.cast_pow]
  refine le_trans ?_ ((Real.exp_le_exp.mpr (exponent_budget h)).trans hH)
  rw [Real.exp_add,Real.exp_add,Real.exp_add ((T:ℝ)*u)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul h1 h2 (by unfold truncCost; positivity) (Real.exp_pos _).le)
      h3 (by positivity) (by positivity)) (Real.exp_pos _).le

end AstraCramer
#check AstraCramer.empirical_budget
#print axioms AstraCramer.exponent_budget
#print axioms AstraCramer.modulus_window
#print axioms AstraCramer.empirical_budget
