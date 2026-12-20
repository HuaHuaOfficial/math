import ReciprocalSums.AnalyticNumberTheory.AllFreq
import ReciprocalSums.AnalyticNumberTheory.Energy

/-! The exact k = 2 clause of ReciprocalSums.Diophantine.Literature.GS44, and reduction to k ≥ 3. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
open Filter ReciprocalSums.CramerModel ReciprocalSums.Diophantine.Literature ReciprocalSums.Diophantine.PrimeProfile ReciprocalSums.MeanValues.Lattice
open ReciprocalSums.PrimeSums.Analytic (scale)
noncomputable section
namespace ReciprocalSums.FourierEstimates

theorem scale_log {Y : ℕ} (hp : 1 ≤ scale Y) (hl : 4 ≤ Real.log (scale Y)) (hy : 1 ≤ Y) :
    Real.log Y ≤ (Real.log (scale Y))^2 := by
  let H := scale Y
  have h1 : (1:ℝ) ≤ H := by exact_mod_cast hp
  have h2 : Real.sqrt Y ≤ (2:ℝ)*H := by
    have he : Real.sqrt Y < (H:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have h3 : (Y:ℝ) ≤ ((2:ℝ)*H)^2 := by
    simpa only [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) Y)] using
      pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
  have he := Real.log_le_log (by exact_mod_cast (show 0 < Y from hy)) h3
  rw [Real.log_pow,Real.log_mul (by norm_num) (by linarith : (H:ℝ) ≠ 0),Nat.cast_ofNat] at he
  change 4 ≤ Real.log H at hl
  change Real.log Y ≤ (Real.log H)^2
  nlinarith [Real.log_two_lt_d9]

theorem GS44_two_bound (A : ℝ) (_hA : 1 ≤ A) :
    ∀ᶠ Y : ℕ in atTop,
      intervalU (2-1) ⌊Real.sqrt (Y:ℝ)⌋₊
        (symmetricPrime - rawCramer (cutoff Y)) ^ (2^2:ℕ) ≤ 1000 * (Real.log Y)^(-A) := by
  filter_upwards [scale_top.eventually (fourier (⌈A⌉₊ + 9)),
    scale_top.eventually weight_poly, scale_top.eventually (eventually_ge_atTop 1),
    scale_top.eventually (log_eventually 4), eventually_ge_atTop 1,log_eventually 1]
    with Y hf hw hp hl hy hly
  obtain ⟨hQ,hz⟩ := real_cutoff Y (scale Y) hp rfl
  have hq : 0 < cutoff Y := (one_upper _).trans hQ
  refine (moment_bound ⌈A⌉₊ hp (by linarith) hq (hw _ hq hz)
    (hf _ hQ hz)).trans ?_
  have h0 : 0 < Real.log Y := by linarith
  rw [Real.rpow_neg h0.le, ← div_eq_mul_inv]
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  calc
    (Real.log Y)^A ≤ (Real.log Y)^(⌈A⌉₊:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hly (Nat.le_ceil A)
    _ = (Real.log Y)^⌈A⌉₊ := Real.rpow_natCast _ _
    _ ≤ ((Real.log (scale Y))^2)^⌈A⌉₊ :=
      pow_le_pow_left₀ h0.le (scale_log hp hl hy) _
    _ = _ := (pow_mul _ _ _).symm

def GS44_ge_three : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∀ k : ℕ, 3 ≤ k → ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℕ in atTop,
    intervalU (k-1) ⌊Real.sqrt (Y:ℝ)⌋₊
      (symmetricPrime - rawCramer (cutoff Y)) ^ (2^k:ℕ) ≤ C * (Real.log Y)^(-A)

theorem GS44_iff : ReciprocalSums.Diophantine.Literature.GS44 ↔ GS44_ge_three := by
  constructor
  · exact fun h A hA k hk => h A hA k (by omega)
  · intro h A hA k hk
    by_cases h2 : k = 2
    · subst k
      exact ⟨1000, by norm_num, GS44_two_bound A hA⟩
    exact h A hA k (by omega)

end ReciprocalSums.FourierEstimates
end

-- Local integration of results from goldbach-proofs. See THIRD_PARTY.md and third_party/goldbach/LICENSE.
