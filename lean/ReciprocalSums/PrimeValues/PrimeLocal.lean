import ReciprocalSums.PrimeValues.PrimeOriginal
import ReciprocalSums.PrimeModels.Scale

noncomputable section
open Finset Filter ReciprocalSums.MeanValues.Lattice ReciprocalSums.MeanValues.Cube ReciprocalSums.Diophantine.CubeDensity ReciprocalSums.Diophantine.PrimePower
open scoped Classical BigOperators
namespace ReciprocalSums.Diophantine.PrimeProfile
open ReciprocalSums.CramerModel

variable {D : ℕ}

/-- Substituting Q itself, not X, in the finite Euler pressure bound. -/
theorem small_models (hD : 1 ≤ D) :
    ∀ᶠ X : ℕ in atTop, ∀ Q : ℕ, Q ≤ upper (spanN D X) → ∀ z, |model Q z| ≤ Real.log X := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp model_cap
  filter_upwards [level_large (show (0:ℝ)<(N:ℝ)+1 by positivity) 0,
    log_eventually (2*(D:ℝ)+1).log,log_eventually (128^10),eventually_ge_atTop 1]
    with X hQ hDlog hl hx
  intro Q hq z
  let H := spanN D X
  have hH := span_le hD X
  have hH0 : 0 < H := hx.trans hH
  have hhi : (N:ℝ)+1 ≤ upper H := by
    change (N:ℝ)+1 ≤ closed H
    simpa only [pow_zero,mul_one] using hQ H hH
  have hU : N ≤ upper H := by exact_mod_cast (by linarith : (N:ℝ) ≤ upper H)
  have hX : 0 < (upper H:ℝ) := by linarith
  have hL : Real.log H ≤ 2*Real.log X := log_cap hx (hx.trans hH) le_rfl hDlog
  have hW : 128 ≤ width H := by
    by_contra! h
    have hw := pow_lt_pow_left₀ h (Real.rpow_nonneg (Real.log_natCast_nonneg _) _) (by decide : (10:ℕ) ≠ 0)
    rw [width_pow hH0] at hw
    exact not_le.mpr hw (hl.trans (Real.log_le_log (by positivity) (Nat.cast_le.mpr hH)))
  have hlog : Real.log (upper H) ≤ width H := (Real.log_le_iff_le_exp hX).mpr (upper_le H)
  calc
    _ ≤ (4*Real.log (upper H))^3 := hN _ hU Q hq z
    _ ≤ (4*width H)^3 := by gcongr
    _ = 128*(width H)^3/2 := by ring
    _ ≤ (width H)^4/2 := by
      rw [show (width H)^4=width H*(width H)^3 by ring]
      gcongr
    _ ≤ (width H)^10/2 :=
      div_le_div_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by decide)) (by norm_num)
    _ ≤ _ := by rw [width_pow hH0];linarith

/-- A single uniform normalization (log X)^2, simultaneously for all small cutoffs.
This is only a pointwise estimate and asserts no uniformity of primes. -/
theorem normalized_inputs (hD : 1 ≤ D) :
    ∀ᶠ X : ℕ in atTop, ∀ Q : ℕ, Q ≤ upper (spanN D X) →
      ReciprocalSums.MeanValues.OneBound
        (support (spanN D X) (centered theta (model Q) ((Real.log X)^2))) := by
  filter_upwards [small_models hD,log_eventually 3,eventually_ge_atTop 1,
    log_eventually (2*(D:ℝ)+1).log] with X hm hl hx hd
  intro Q hq x
  let H := spanN D X
  have hH := span_le hD X
  have hh : Real.log H ≤ 2*Real.log X := log_cap hx (hx.trans hH) le_rfl hd
  change ‖((ReciprocalSums.MeanValues.Cube.restrict H (centered theta (model Q)
    ((Real.log X)^2)) x:ℝ):ℂ)‖ ≤ 1
  rw [Complex.norm_real,Real.norm_eq_abs,ReciprocalSums.MeanValues.Cube.restrict]
  split
  · rename_i hs
    have htop : (x.toNat:ℝ) ≤ H := by exact_mod_cast (show x.toNat ≤ H by omega)
    have hbot : (0:ℝ)<x.toNat := by exact_mod_cast (show 0 < x.toNat by omega)
    have ht : |theta x| ≤ 2*Real.log X := by
      unfold theta
      split
      · rw [abs_of_nonneg (Real.log_natCast_nonneg _)]
        exact (Real.log_le_log hbot htop).trans hh
      · rw [abs_zero];linarith
    have hL : 0 < Real.log X := by linarith
    rw [centered,abs_div,abs_of_nonneg (sq_nonneg (Real.log X)),div_le_iff₀ (by positivity),one_mul]
    exact (abs_sub _ _).trans ((add_le_add ht (hm Q hq x)).trans (by nlinarith))
  · norm_num


theorem model_one (Q : ℕ) :
    model Q 1 = ∏ p ∈ Q.primesLE, (p:ℝ)/((p:ℝ)-1) := by
  unfold model cramer
  refine prod_congr rfl ?_
  intro p hp
  have h := (Nat.mem_primesLE.mp hp).2
  have hn : ¬(p:ℤ) ∣ 1 := by exact_mod_cast (mt Nat.dvd_one.mp h.ne_one)
  rw [oneFactor,ite_eq_right hn,ReciprocalSums.Arithmetic.Local.normalizer]

theorem small_normalizer (B : ℕ) :
    ∀ᶠ X : ℕ in atTop, (∏ p ∈ (lower B X).primesLE, (p:ℝ)/((p:ℝ)-1)) ≤ Real.log X := by
  filter_upwards [small_models (by decide : 1 ≤ (1:ℕ)),lower_le_upper B] with X hm hl
  rw [← model_one]
  exact (le_abs_self _).trans (hm _ (hl _ (span_le (by decide : 1 ≤ (1:ℕ)) X)) 1)

end ReciprocalSums.Diophantine.PrimeProfile
