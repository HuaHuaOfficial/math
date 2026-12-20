import ReciprocalSums.AnalyticNumberTheory.Bounds
import ReciprocalSums.AnalyticNumberTheory.Mean

open Filter G5.RootPrimeBlock ReciprocalSums.CramerModel
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.FourierEstimates

theorem dyadic_recip (b : ℕ) :
    recip 2 (2^(b+1)) ≤ 4 * (harmonic b : ℝ) := by
  induction b with
  | zero => simp [recip_zero]
  | succ b ih =>
    have hlo : 2 ≤ (2:ℕ)^(b+1) := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ b+1 by omega)
    have hb : (0:ℝ) < b+1 := by positivity
    have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hh : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
      norm_num
    rw [pow_succ (2:ℕ) (b+1), recip_split hlo (by omega : (2:ℕ)^(b+1) ≤ 2^(b+1)*2),
      harmonic_succ, Rat.cast_add, mul_add]
    refine add_le_add ih ((recip_double _ hlo).trans (le_of_eq ?_))
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, hh]
    push_cast
    field_simp
    ring

theorem weight_dyadic {Q b : ℕ} (hb : 0 < b) (hQ : Q < 2^(b+1)) :
    ReciprocalSums.MeanEstimates.weight Q ≤ (6*(b:ℝ))^8 := by
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hr := (recip_mono 2 (show Q+1 ≤ 2^(b+1) from hQ)).trans (dyadic_recip b)
  have hl : 2*recip 2 (Q+1) ≤ 8*(1 + Real.log b) := by
    linarith only [hr, harmonic_le_one_add_log b]
  refine (primeProduct_le Q (by decide : 1 < (2:ℕ))).trans ?_
  rw [Nat.cast_ofNat]
  calc
    _ ≤ 2*Real.exp (8*(1 + Real.log b)) := by gcongr
    _ = 2 * (Real.exp 1 * b)^8 := by
      rw [show (8:ℝ) = ((8:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_add,Real.exp_log hb']
    _ ≤ (2:ℝ)^8 * (3 * (b:ℝ))^8 := by
      have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      gcongr
      norm_num
    _ = _ := by rw [← mul_pow,← mul_assoc]; norm_num

theorem weight_poly :
    ∀ᶠ H : ℕ in atTop, ∀ Q : ℕ, 0 < Q → Q ≤ z H →
      ReciprocalSums.MeanEstimates.weight Q ≤ (Real.log H)^8 := by
  filter_upwards [large_width 24, eventually_ge_atTop (1:ℕ)] with H hw hH
  intro Q hQ hz
  have hU : 24 ≤ u H := hw (2*H) (by omega)
  have he : (Q:ℝ) ≤ Real.exp (u H) := (Nat.cast_le.mpr hz).trans (upper_le _)
  have hl : (Q.log2:ℝ) * Real.log 2 ≤ u H := by
    have hp : (2:ℝ)^Q.log2 ≤ (Q:ℝ) := by
      exact_mod_cast (Nat.le_log2 hQ.ne').mp le_rfl
    have hs := Real.log_le_log (by positivity) (hp.trans he)
    rwa [Real.log_pow,Real.log_exp] at hs
  have hb : Q.log2 + (1:ℝ) ≤ 2*u H + 1 := by
    linarith only [hl, mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
      (Nat.cast_nonneg (α:=ℝ) Q.log2), Nat.cast_nonneg (α:=ℝ) Q.log2]
  have hpow : u H ^ 10 = Real.log 2 + Real.log H := by
    unfold u
    rw [width_pow (by omega), Nat.cast_mul,Nat.cast_ofNat,
      Real.log_mul (by norm_num) (by positivity)]
  have h2 : u H ^ 2 ≤ u H ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hbound : 6*(Q.log2 + (1:ℝ)) ≤ Real.log H := by
    nlinarith only [hb,hpow,h2,hU,Real.log_two_lt_d9]
  have hs : Q < 2^(Q.log2+1) := Nat.lt_log2_self
  refine (weight_dyadic (by omega : 0 < Q.log2+1)
    (hs.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))).trans ?_
  push_cast
  exact pow_le_pow_left₀ (by positivity) hbound _

end ReciprocalSums.FourierEstimates
end


-- Local integration of results from goldbach-proofs. See THIRD_PARTY.md and third_party/goldbach/LICENSE.
