import RootNormalization

/-! Absorb the actual polynomial sieve remainder by a finite scale inequality. -/
noncomputable section
open scoped BigOperators Classical
namespace G5.RootErrorAbsorb
open G5.RootBoxSieve G5.RootBoxMoment G5.RootCompleteSieve G5.RootNormalization

theorem polynomial_absorb (A H z d W l : ℝ) (C j : ℕ)
    (hA : 0≤A) (hz : 1≤z) (hd0 : 0≤d) (hd : d≤z^C)
    (hW0 : 0≤W) (hW : W≤z^4) (hl0 : 0≤l) (hl : l≤z)
    (hC : 5≤C) (hj : j≤4) (hscale : z^(4*C)≤H) :
    A*(H*d^2+d^3)*W*l^(j+1) ≤ 2*A*H^2 := by
  have hz0 : 0≤z := by linarith
  have hH1 : 1≤H := (one_le_pow₀ hz).trans hscale
  have hH0 : 0≤H := by linarith
  have hdH : d≤H := hd.trans ((pow_le_pow_right₀ hz (by omega : C≤4*C)).trans hscale)
  have hd3 : d^3≤H*d^2 := by
    calc
      d^3 = d*d^2 := by ring
      _ ≤ H*d^2 := mul_le_mul_of_nonneg_right hdH (sq_nonneg d)
  have hbase : A*(H*d^2+d^3)≤2*A*H*z^(2*C) := by
    calc
      _ ≤ A*(H*d^2+H*d^2) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hd3) hA
      _ = 2*A*H*d^2 := by ring
      _ ≤ 2*A*H*(z^C)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hd0 hd 2) (by positivity)
      _ = 2*A*H*z^(2*C) := by rw [← pow_mul,Nat.mul_comm C 2]
  have hlpow : l^(j+1)≤z^5 :=
    (pow_le_pow_left₀ hl0 hl _).trans (pow_le_pow_right₀ hz (by omega))
  have hweight : W*l^(j+1)≤z^9 := by
    calc
      _ ≤ z^4*z^5 := mul_le_mul hW hlpow (pow_nonneg hl0 _) (pow_nonneg hz0 _)
      _ = z^9 := by ring
  calc
    _ = (A*(H*d^2+d^3))*(W*l^(j+1)) := by ring
    _ ≤ (2*A*H*z^(2*C))*z^9 := mul_le_mul hbase hweight
      (mul_nonneg hW0 (pow_nonneg hl0 _)) (by positivity)
    _ = 2*A*H*z^(2*C+9) := by rw [pow_add]; ring
    _ ≤ 2*A*H*H := mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ hz (by omega : 2*C+9≤4*C)).trans hscale) (by positivity)
    _ = 2*A*H^2 := by ring

theorem actual_remainder (L : ℕ) (η : ℚ) (H : ℝ) (Z : ℕ) (hZ : 2≤Z)
    (S : Finset ℕ) (hS : ∀ p ∈ S, 2≤p ∧ p≤Z)
    (s : ℕ → Finset (Fin 4)) (j : ℕ) (hj : j≤4)
    (hscale : (Z:ℝ)^(4*sieveExponent)≤H) :
    remainder L η H Z*normalizing S s j ≤
      2*errConst L η*H^2/(Real.log Z)^(j+1) := by
  have hZ1 : (1:ℝ)<Z := by exact_mod_cast (show 1<Z by omega)
  have hZ0 : (0:ℝ)≤Z := by positivity
  have hlpos : 0<Real.log Z := Real.log_pos hZ1
  have hlZ : Real.log Z≤(Z:ℝ) :=
    (Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<Z)).trans (by linarith)
  have hW0 : 0≤normalizing S s j := by
    apply Finset.prod_nonneg
    intro p hp
    exact pow_nonneg ((show (0:ℝ)≤1 by norm_num).trans (normalizer_one (hS p hp).1)) _
  apply (le_div_iff₀ (pow_pos hlpos _)).mpr
  simpa only [remainder] using polynomial_absorb (errConst L η) H (Z:ℝ)
    (⌊(Z:ℝ)^sieveExponent⌋₊:ℝ) (normalizing S s j) (Real.log Z) sieveExponent j
    (errConst_pos L η).le hZ1.le (by positivity)
    (Nat.floor_le (pow_nonneg hZ0 _)) hW0
    (normalizing_bound Z (by omega) S hS s j) hlpos.le hlZ
    (by unfold sieveExponent; omega) hj hscale

end G5.RootErrorAbsorb
#print axioms G5.RootErrorAbsorb.polynomial_absorb
#print axioms G5.RootErrorAbsorb.actual_remainder
