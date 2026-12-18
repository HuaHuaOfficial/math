import AstraCramerPower
import AstraCramerMajorants

/-! At every lower cutoff w up to exp(u), both finite errors save at least
one factor w. This includes all integer and zero-vertex boundary cases. -/
open Finset AstraMean.Cube
noncomputable section
namespace AstraCramer

variable {r H Q T w : ℕ} {u : ℝ}

theorem joint_scaled (h : budget r T ≤ u) (hu : 3*(T:ℝ)+1 ≤ u)
    (hQ : (Q:ℝ) ≤ Real.exp u) (hH : Real.exp (u^10) ≤ (H:ℝ))
    (hq : w ≤ Q) : jointCost r H Q T (order u) * (w:ℝ) ≤
      (cellConst r+pointConst r) * (H:ℝ)^(r+1) := by
  have hw : (w:ℝ) ≤ Real.exp u := (Nat.cast_le.mpr hq).trans hQ
  have hx : 0 < H := Nat.cast_pos.mp ((Real.exp_pos _).trans_le hH)
  have hb : (Q:ℝ)^T * truncCost Q (depth u) * ((Q^(depth u):ℕ):ℝ)^(r+1) * w ≤ (H:ℝ) :=
    (mul_le_mul_of_nonneg_left hw (by unfold truncCost; positivity)).trans
      (empirical_budget h hQ hH)
  have ht : (Q:ℝ)^T * (((Q:ℝ)^T)^2 / (2:ℝ)^depth u) * w ≤ 1 :=
    (mul_le_mul_of_nonneg_left hw (by positivity)).trans (tail_budget hu hQ)
  calc
    _ = ((Q:ℝ)^T * truncCost Q (depth u) * ((Q^(depth u):ℕ):ℝ)^(r+1) * w) *
          (2^r * ((5*(H:ℝ))^r * (2*(r:ℝ)+3))) +
        ((Q:ℝ)^T * (((Q:ℝ)^T)^2 / (2:ℝ)^depth u) * w) * (valid r H).card := by
      unfold jointCost residueError depth
      ring
    _ ≤ (H:ℝ) * (2^r * ((5*(H:ℝ))^r * (2*(r:ℝ)+3))) + (1:ℝ) * (valid r H).card :=
      add_le_add (mul_le_mul_of_nonneg_right hb (by positivity))
        (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))
    _ ≤ (H:ℝ) * (2^r * ((5*(H:ℝ))^r * (2*(r:ℝ)+3))) +
        pointConst r * (H:ℝ)^(r+1) := by
      rw [one_mul]
      exact add_le_add le_rfl (point_bound r hx)
    _ = _ := by unfold cellConst; ring

theorem finite_scaled (h : budget r T ≤ u) (hu : 3*(T:ℝ)+1 ≤ u)
    (hQ : (Q:ℝ) ≤ Real.exp u) (hH : Real.exp (u^10) ≤ (H:ℝ))
    (hw : 0 < w) (hq : w ≤ Q) :
    finiteCost r H Q T (order u) w * w ≤ cubeConst r T * (H:ℝ)^(r+1) := by
  have hx : 0 < H := Nat.cast_pos.mp ((Real.exp_pos _).trans_le hH)
  have he : 0 ≤ envelope T := by unfold envelope; positivity
  have ht : 0 ≤ tailConst T := by unfold tailConst; positivity
  have hi := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (point_bound r hx) he) ht
  unfold finiteCost
  rw [mul_assoc,add_mul,mul_assoc (((valid r H).card:ℝ)*envelope T)]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    ((mul_le_mul_of_nonneg_left (tail_bound T hw)
      (mul_nonneg (Nat.cast_nonneg _) he)).trans hi)
    (joint_scaled h hu hQ hH hq)) (by positivity)).trans_eq ?_
  unfold cubeConst
  ring

end AstraCramer
#check AstraCramer.finite_scaled
#print axioms AstraCramer.joint_scaled
#print axioms AstraCramer.finite_scaled
