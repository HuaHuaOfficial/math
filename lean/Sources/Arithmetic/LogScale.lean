import Mathlib

/-! Polylogarithmic parameters with exact rounding. -/
open Filter Asymptotics
noncomputable section
namespace AstraMean.Lattice

theorem log_power_small (C : ℝ) (r : ℕ) :
    ∀ᶠ X : ℕ in atTop, C * (Real.log X)^r ≤ (X:ℝ) := by
  have h : (fun x : ℝ => C * (Real.log x)^r) =o[atTop] (fun x : ℝ => x) := by
    simpa only [Real.rpow_natCast,Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop (r:ℝ) (show 0 < (1:ℝ) by norm_num)).const_mul_left C
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (h.bound (show 0 < (1:ℝ) by norm_num))]
    with X hX
  simpa only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) X),one_mul] using
    (le_trans (le_abs_self _) hX)

theorem log_eventually (A : ℝ) : ∀ᶠ X : ℕ in atTop, A ≤ Real.log X :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop A)

def parameter (m X : ℕ) := ⌈(Real.log X)^m⌉₊

theorem parameter_lower (m X : ℕ) : (Real.log X)^m ≤ parameter m X :=
  Nat.le_ceil _

theorem parameter_upper {X : ℕ} (hX : 1 ≤ Real.log X) (m : ℕ) :
    (parameter m X:ℝ) ≤ 2*(Real.log X)^m := by
  have h1 := one_le_pow₀ hX (n := m)
  have h := Nat.ceil_lt_add_one (zero_le_one.trans h1)
  unfold parameter
  linarith

theorem parameter_pos {X : ℕ} (hX : 1 ≤ Real.log X) (m : ℕ) :
    0 < parameter m X := by
  have h : 1 ≤ (parameter m X:ℝ) := (one_le_pow₀ hX).trans (parameter_lower m X)
  exact_mod_cast h

theorem parameter_log {C : ℝ} (hC : 0 < C) {m : ℕ} (hm : 2 ≤ m) :
    ∀ᶠ X : ℕ in atTop, 1 + Real.log (C * X) ≤ parameter m X := by
  filter_upwards [log_eventually (1+Real.log C),log_eventually 2,
    eventually_ge_atTop 1] with X h h2 hX
  have hx : (X:ℝ) ≠ 0 := by positivity
  rw [Real.log_mul hC.ne' hx]
  refine le_trans ?_ ((pow_le_pow_right₀ (show 1 ≤ Real.log X by linarith) hm).trans
    (parameter_lower m X))
  nlinarith

theorem parameter_pow_small (m r : ℕ) :
    ∀ᶠ X : ℕ in atTop, (2*parameter m X)^r ≤ X := by
  filter_upwards [log_eventually 1,log_power_small ((4:ℝ)^r) (m*r)] with X h hX
  have h1 : 2*(parameter m X:ℝ) ≤ 4*(Real.log X)^m := by
    linarith [parameter_upper h m]
  have h2 := pow_le_pow_left₀ (by positivity) h1 r
  rw [mul_pow (4:ℝ),← pow_mul] at h2
  exact_mod_cast h2.trans hX

end AstraMean.Lattice
#check AstraMean.Lattice.parameter_pow_small
#check AstraMean.Lattice.parameter_log
#print axioms AstraMean.Lattice.log_power_small
#print axioms AstraMean.Lattice.parameter_log
#print axioms AstraMean.Lattice.parameter_pow_small
