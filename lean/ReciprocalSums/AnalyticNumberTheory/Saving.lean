import ReciprocalSums.AnalyticNumberTheory.Receive
import ReciprocalSums.AnalyticNumberTheory.Targets
set_option autoImplicit false
set_option maxHeartbeats 850000
open Finset Filter ReciprocalSums.Diophantine.Literature ReciprocalSums.AnalyticEstimates ReciprocalSums.MeanValues.Lattice ReciprocalSums.Diophantine.PrimeProfile ReciprocalSums.FourierEstimates ReciprocalSums.CharacterSums ReciprocalSums.CramerModel
open scoped Classical
noncomputable section
namespace ReciprocalSums.Analysis.InverseTheorem

def R (H : ℕ) := Real.exp (width H)
theorem Rpos (H : ℕ) : 0 < R H := Real.exp_pos _

theorem dominates (a : ℕ) (C : ℝ) :
    ∀ᶠ H : ℕ in atTop, C * (Real.log H)^a ≤ R H := by
  filter_upwards [large_width ((10*(a+1)+1).factorial:ℝ),log_eventually C,
    log_eventually 1, eventually_ge_atTop 1] with H he hc hl hp
  have ht : 0 < Real.log H := by linarith
  calc
    _ ≤ Real.log H * (Real.log H)^a := by gcongr
    _ = width H ^ (10*(a+1)) := by rw [pow_mul,width_pow hp,pow_succ']
    _ ≤ _ := power_le_exp _ (he H le_rfl)

theorem R_eight : ∀ᶠ H : ℕ in atTop, (R H)^8 ≤ (H:ℝ) := by
  filter_upwards [large_width 8, eventually_ge_atTop 1] with H ht hp
  have h := ht H le_rfl
  have he : 8*width H ≤ (width H)^10 := by
    have hh := pow_le_pow_right₀ (by linarith : 1 ≤ width H) (show 2 ≤ (10:ℕ) by decide)
    nlinarith
  unfold R
  rw [←Real.exp_nat_mul,← width_exact hp]
  apply Real.exp_le_exp.mpr
  norm_num
  exact he

theorem absorb (C : ℝ) (hC : 0<C) :
    ∀ᶠ H : ℕ in atTop, C * (Real.log H)^2 * ((H.sqrt:ℝ)+1) ≤ H / R H := by
  filter_upwards [R_eight, dominates 2 (2*C),dominates 0 1,
    eventually_ge_atTop 1] with H he hd ht hp
  simp only [pow_zero,mul_one] at ht
  have h0 := Rpos H
  have h1 : (H.sqrt:ℝ) + 1 ≤ 2*Real.sqrt H := by
    have hb : (H.sqrt:ℝ) ≤ Real.sqrt H := Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' H)
    have hc : 1 ≤ Real.sqrt H := Real.le_sqrt_of_sq_le (by simpa using (show (1:ℝ) ≤ H by exact_mod_cast hp))
    linarith
  have h2 : (R H)^2 ≤ Real.sqrt H :=
    Real.le_sqrt_of_sq_le (by rw [←pow_mul];exact (pow_le_pow_right₀ ht (by decide : 2*2 ≤ (8:ℕ))).trans he)
  rw [le_div_iff₀ h0]
  calc
    _ ≤ C * (Real.log H)^2 * (2*Real.sqrt H) * R H := by gcongr
    _ = (2*C * (Real.log H)^2) * R H * Real.sqrt H := by ring
    _ ≤ R H * R H * Real.sqrt H := by gcongr
    _ = (R H)^2 * Real.sqrt H := by rw [sq]
    _ ≤ Real.sqrt H * Real.sqrt H := by gcongr
    _ = _ := Real.mul_self_sqrt (Nat.cast_nonneg _)

theorem prices :
    ∀ᶠ N : ℕ in atTop,
    (((N.sqrt+1)*(Nat.log 2 N+1):ℕ):ℝ)*Real.log N ≤ N / R N := by
  filter_upwards [absorb 3 (by norm_num), log_eventually 1, eventually_ge_atTop 1] with N hp hl hn
  have h2 : (2:ℝ)^(Nat.log 2 N) ≤ N := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  have hlg := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at hlg
  have hlog : (Nat.log 2 N:ℝ)+1 ≤ 3 * Real.log N := by
    have ht : (0.5:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 N))]
  have hpos : 0 < Real.log N := by linarith
  push_cast
  calc
    _ ≤ ((N.sqrt:ℝ)+1)*(3*Real.log N)*Real.log N := by gcongr
    _ = 3*(Real.log N)^2*((N.sqrt:ℝ)+1) := by ring
    _ ≤ _ := hp

theorem max_exp :
    ∀ᶠ H : ℕ in atTop, ∀ N : ℕ, N ≤ H → ∀ q : ℕ, 0 < q → q ≤ H →
      ∀ χ : DirichletCharacter ℂ q,
        ‖primeError N χ‖ ≤ 2*(H / R H) := by
  obtain ⟨C,hC,hc⟩ := sharp
  filter_upwards [log_eventually 2, prices, absorb (9*C) (by positivity),
    absorb 2 (by norm_num), eventually_ge_atTop 2] with H hl hprice hs hpoly hH
  intro N hn q hq hqh χ
  have ht : 0 < Real.log H := by linarith
  by_cases hn2 : 2 ≤ N
  · let : NeZero q := ⟨hq.ne'⟩
    have hb := hc q χ N hn2
    rw [← same_error] at hb
    have he := comparison (show 1 ≤ N by omega) χ
    rw [norm_sub_rev] at he
    rw [two_mul]
    refine (norm_le_norm_sub_add _ _).trans (add_le_add (he.trans ?_) (hb.trans ?_))
    · refine le_trans ?_ hprice
      have hlog := Real.log_le_log
        (show (0:ℝ)<N by positivity) (Nat.cast_le.mpr hn)
      have hsqrt := Nat.sqrt_le_sqrt hn
      have hk := Nat.log_mono_right (b:=2) hn
      gcongr
    · have hL : Real.log (2*(q:ℝ)*N) ≤ 3 * Real.log H := by
        have hg : 2*(q:ℝ)*N ≤ (H:ℝ)^3 := by
          rw [show (H:ℝ)^3 = (H:ℝ)*H*H by ring]
          have h2 : (2:ℝ) ≤ H := by exact_mod_cast hH
          gcongr
        simpa only [Real.log_pow, Nat.cast_ofNat] using (Real.log_le_log (by positivity) hg)
      have hp : 0 ≤ Real.log (2*(q:ℝ)*N) := by
        apply Real.log_nonneg
        have hx : (2:ℝ) ≤ N := by exact_mod_cast hn2
        have hy : (1:ℝ) ≤ q := by exact_mod_cast hq
        nlinarith
      have hr : Real.sqrt N ≤ (H.sqrt:ℝ)+1 := by
        have hst : (N:ℝ) < ((H.sqrt:ℝ)+1)^2 := by
          have hsq : N < (H.sqrt+1)^2 := hn.trans_lt (Nat.lt_succ_sqrt' H)
          exact_mod_cast hsq
        exact Real.sqrt_le_iff.mpr ⟨by positivity,hst.le⟩
      calc
        _ ≤ C * ((H.sqrt:ℝ)+1) * (3*Real.log H)^2 := by gcongr
        _ = (9*C) * (Real.log H)^2 * ((H.sqrt:ℝ)+1) := by ring
        _ ≤ _ := hs
  · refine (trivialPrimeError hn χ).trans ?_
    have hn1 : (N:ℝ) ≤ 1 := by exact_mod_cast (show N≤1 by omega)
    have h0 := Rpos H
    calc
      _ ≤ 1*(Real.log H+1) := by gcongr
      _ ≤ 2*(Real.log H)^2 := by nlinarith
      _ ≤ 2*(Real.log H)^2*((H.sqrt:ℝ)+1) := le_mul_of_one_le_right (by positivity) (by simp)
      _ ≤ _ := hpoly.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
end ReciprocalSums.Analysis.InverseTheorem
end
