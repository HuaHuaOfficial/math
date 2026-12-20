import ReciprocalSums.PrincipalSeries.Shield
import ReciprocalSums.PrincipalSeries.Pole

/-! Whole-circle gain.  The true order k is unconstrained above: it never
    enters the base C. The boundary hypothesis is uniform in every angle. -/
open Filter Metric
open scoped Topology
noncomputable section
namespace ReciprocalSums.Diophantine.Shield
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

theorem exp_scale (k : ℕ) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    Real.exp (k * (x + Real.log r)) = Real.exp (k*x) * r^k := by
  rw [mul_add,Real.exp_add,Real.exp_nat_mul (Real.log r),Real.exp_log hr]

theorem barrier {G : ℂ → ℂ} {ζ : ℂ} {a b r C : ℝ} {k d : ℕ}
    (hu : ‖ζ‖ = 1) (hr : 0 < r) (hr' : r < 1)
    (hgap : a/4 < a/2 - skew r * b + Real.log r)
    (ha : AnalyticOnNhd ℂ G (closedBall 0 r)) (h0 : 1 ≤ ‖G 0‖)
    (hc : ∀ z, ‖z‖ = r →
      ‖z^k * G z‖ * Real.exp (k * (shield ζ a b r z).re) ≤ C^d) :
    Real.exp (k * (a/4)) ≤ C^d := by
  let T (z : ℂ) := G z * Complex.exp ((k:ℂ) * shield ζ a b r z)
  have ht : AnalyticOnNhd ℂ T (closedBall 0 r) := by
    intro z hz
    have hv : AnalyticAt ℂ (fun x => (k:ℂ)*shield ζ a b r x) z :=
      analyticAt_const.mul (disk hu hr' z hz)
    exact (ha z hz).mul hv.cexp'
  have hn (z : ℂ) : ‖T z‖ = ‖G z‖ * Real.exp (k * (shield ζ a b r z).re) := by
    simp [T,norm_mul,Complex.norm_exp,Complex.mul_re]
  have hmax : ‖T 0‖ ≤ C^d / r^k := by
    refine max_disk hr ht ?_ (by simpa using hr.le)
    intro z hz
    rw [hn,le_div_iff₀ (pow_pos hr k)]
    simpa only [norm_mul,norm_pow,hz,mul_assoc,mul_left_comm,mul_comm] using hc z hz
  have hlow : Real.exp (k * (a/4)) ≤ ‖T 0‖ * r^k := by
    rw [hn,center _ _ _ hu]
    calc
      _ ≤ Real.exp (k * (a/2 - skew r * b + Real.log r)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hgap.le (by positivity))
      _ = _ * r^k := exp_scale k hr _
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) h0)
        (pow_nonneg hr.le _)
  exact hlow.trans ((le_div_iff₀ (pow_pos hr k)).mp hmax)

theorem discount {ρ X h : ℝ} {k d : ℕ}
    (hρ : 0 < ρ) (hk : 6*d ≤ k) (hX : X ≤ 0)
    (hh : h ≤ -X/2 + Real.log ρ) :
    Real.exp X^(k-3*d) * Real.exp (k*h) ≤ ρ^k := by
  have hk' : (6:ℝ)*d ≤ k := by exact_mod_cast hk
  have hkd : 3*d ≤ k := by omega
  rw [← Real.exp_nat_mul,← Real.exp_add]
  apply le_trans _ (le_of_eq (show Real.exp (k * Real.log ρ) = ρ^k by
    rw [Real.exp_nat_mul,Real.exp_log hρ]))
  apply Real.exp_le_exp.mpr
  rw [Nat.cast_sub hkd,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) k),
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hk') hX]

theorem obstruction {a C : ℝ} (ha : 0 < a) (hC : 0 < C) :
    ∃ A : ℕ, 6 ≤ A ∧ ∀ (d k : ℕ), 1 ≤ d → A*d ≤ k → C^d < Real.exp (k*(a/4)) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (4 * Real.log C / a)
  refine ⟨max 6 N,le_max_left _ _,?_⟩
  intro d k hd hk
  have hdk : (N:ℝ)*d ≤ k := by
    exact_mod_cast (Nat.mul_le_mul_right d (le_max_right 6 N)).trans hk
  have hN' := (div_lt_iff₀ ha).mp hN
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have h : (d:ℝ) * Real.log C < k*(a/4) := by
    linarith only [mul_lt_mul_of_pos_right hN' hd',mul_le_mul_of_nonneg_right hdk ha.le]
  simpa only [Real.exp_nat_mul,Real.exp_log hC] using Real.exp_lt_exp.mpr h

end ReciprocalSums.Diophantine.Shield
end
