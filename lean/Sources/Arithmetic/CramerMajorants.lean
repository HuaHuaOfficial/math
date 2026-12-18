import AstraCubeCutoff

/-! Constants independent of both cutoffs. -/
open Finset AstraMean.Cube
noncomputable section
namespace AstraCramer

def pointConst (r : ℕ) : ℝ := 3*5^r
def cellConst (r : ℕ) : ℝ := 2^r*(5^r*(2*(r:ℝ)+3))
def tailConst (T : ℕ) : ℝ := 4*(T:ℝ)^2 * Real.exp (4*(T:ℝ)^2)
def cubeConst (r T : ℕ) : ℝ :=
  2^T * (pointConst r*envelope T*tailConst T + (cellConst r+pointConst r))

theorem point_bound (r : ℕ) {H : ℕ} (h : 0 < H) :
    ((valid r H).card:ℝ) ≤ pointConst r * (H:ℝ)^(r+1) := by
  have hx : 1 ≤ (H:ℝ) := by exact_mod_cast h
  have h0 := (Nat.cast_le (α:=ℝ)).mpr (valid_card r H)
  push_cast at h0
  refine h0.trans ?_
  calc
    _ ≤ (3*(H:ℝ))*(5*(H:ℝ))^r := by gcongr <;> linarith
    _ = _ := by unfold pointConst; ring

theorem exp_diff (x : ℝ) : Real.exp x - 1 ≤ x*Real.exp x := by
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at hh
  linarith

theorem tail_bound (T : ℕ) {w : ℕ} (hw : 0 < w) :
    (Real.exp (4*(T:ℝ)^2/(w:ℝ))-1)*w ≤ tailConst T := by
  have hw1 : 1 ≤ (w:ℝ) := by exact_mod_cast hw
  have hw0 : (w:ℝ) ≠ 0 := by positivity
  have h : 4*(T:ℝ)^2/(w:ℝ) ≤ 4*(T:ℝ)^2 := div_le_self (by positivity) hw1
  refine (mul_le_mul_of_nonneg_right (exp_diff _) (Nat.cast_nonneg w)).trans ?_
  rw [mul_right_comm,div_mul_cancel₀ _ hw0]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (by positivity)

theorem cubeConst_nonneg (r T : ℕ) : 0 ≤ cubeConst r T := by
  unfold cubeConst pointConst envelope tailConst cellConst
  positivity

end AstraCramer
#check AstraCramer.point_bound
#print axioms AstraCramer.point_bound
#print axioms AstraCramer.tail_bound
#print axioms AstraCramer.cubeConst_nonneg
