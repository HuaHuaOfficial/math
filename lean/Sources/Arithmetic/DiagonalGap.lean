import AstraEventualGap

/-! The diagonal choice J = Z extends Type I to all rows of norm ≤ Z/Nc,
where Z may be any prescribed power of log X of exponent at least two. -/
open Filter
noncomputable section
namespace AstraMean.Lattice
open GP

theorem diagonal_gap {Z X : ℕ} (hz : 0 < Z) (hs : (2*Z)^4 ≤ X)
    (hl : 1+Real.log (4*(Z:ℝ)*(2*(X:ℝ)+1)) ≤ Z) :
    Gap Z (2*X+1) Z 2 := by
  have h2 : 0 < 2*Z := by positivity
  have hu := hs.trans (show X ≤ 2*X+1 by omega)
  refine gap_of_powers hz le_rfl ?_ (by decide : 2*2 ≤ 2^2) ?_ ?_ ?_
  · exact ((show 2*Z*Z ≤ (2*Z)^2 by rw [sq]; gcongr; omega).trans
      (Nat.pow_le_pow_right h2 (by decide : 2 ≤ 4))).trans hu
  · exact hu.trans (Nat.le_mul_of_pos_left _ hz)
  · have h3 : Z^3 ≤ 2*X+1 := ((Nat.pow_le_pow_left (show Z ≤ 2*Z by omega) 3).trans
      (Nat.pow_le_pow_right h2 (by decide : 3 ≤ 4))).trans hu
    calc
      _ = Z^3*(2*X+1) := by ring
      _ ≤ _ := by rw [sq (2*X+1)]; gcongr
  · push_cast
    exact hl

theorem eventual_diagonal_gap {m : ℕ} (hm : 2 ≤ m) :
    ∀ᶠ X : ℕ in atTop, Gap (parameter m X) (2*X+1) (parameter m X) 2 := by
  filter_upwards [log_eventually 3,log_eventually (1+Real.log 12),parameter_pow_small m 1,
    parameter_pow_small m 4,eventually_ge_atTop 1] with X hl h1 hu hs hx
  have h2 : 1 ≤ Real.log X := by linarith
  have hz := parameter_pos h2 m
  refine diagonal_gap hz hs ?_
  have hx1 : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have hzx : (parameter m X:ℝ) ≤ X := by
    rw [pow_one] at hu
    exact_mod_cast (show parameter m X ≤ X by omega)
  have he : 4*(parameter m X:ℝ)*(2*(X:ℝ)+1) ≤ 12*(X:ℝ)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hzx (Nat.cast_nonneg X)]
  refine (add_le_add_right (Real.log_le_log (by positivity) he) 1).trans ?_
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  push_cast
  refine le_trans ?_ ((pow_le_pow_right₀ h2 hm).trans (parameter_lower m X))
  nlinarith

end AstraMean.Lattice
#check AstraMean.Lattice.eventual_diagonal_gap
#print axioms AstraMean.Lattice.diagonal_gap
#print axioms AstraMean.Lattice.eventual_diagonal_gap
