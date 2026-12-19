import ReciprocalSums.AnalyticNumberTheory.AllChars

noncomputable section
open Finset Filter ReciprocalSums.Diophantine.Literature ReciprocalSums.AnalyticEstimates ReciprocalSums.MeanValues.Lattice ReciprocalSums.Diophantine.PrimeProfile
open scoped Classical
namespace ReciprocalSums.FourierEstimates

theorem trivialPrimeError {N H : ℕ} (hn : N ≤ H) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ‖primeError N χ‖ ≤ N * (Real.log H + 1) := by
  unfold primeError
  refine (norm_sub_le _ _).trans ?_
  rw [mul_add,mul_one]
  apply add_le_add
  · refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _n ∈ Ioc 0 N, Real.log H := by
        apply sum_le_sum
        intro n h
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine (mul_le_of_le_one_left (abs_nonneg _) (χ.norm_le_one _)).trans ?_
        by_cases hp : n.Prime
        · simp only [symmetricPrime, Int.natAbs_natCast, ite_eq_left hp,
            abs_of_nonneg (Real.log_natCast_nonneg n)]
          exact Real.log_le_log (by exact_mod_cast hp.pos)
            (Nat.cast_le.mpr ((mem_Ioc.mp h).2.trans hn))
        · simpa [symmetricPrime,hp] using Real.log_natCast_nonneg H
      _ = _ := by simp
  · split <;> simp

theorem maxConductorSW (A B : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ N : ℕ, N ≤ H → ∀ q : ℕ, 0 < q → q ≤ H →
      ∀ χ : DirichletCharacter ℂ q, (χ.conductor:ℝ) ≤ (Real.log H)^B →
        ‖primeError N χ‖ ≤ H/(Real.log H)^A := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    ((conductorSW (A+1) ((B+1:ℕ):ℝ) (by positivity)).and
      ((log_eventually ((2:ℝ)^A + 2^B)).and
        ((log_power_small 2 (A+3)).and (eventually_ge_atTop 1))))
  filter_upwards [eventually_ge_atTop (M^2), log_eventually 1, sqrt_log_absorb 1 (A+1) 2]
    with H hH hL hsmall
  intro N hn q hq hqh χ hc
  have hpos : 0 < Real.log H := by linarith
  by_cases h : N^2 ≤ H
  · have hs : (N:ℝ) ≤ H.sqrt := by exact_mod_cast Nat.le_sqrt'.mpr h
    refine (trivialPrimeError hn χ).trans ?_
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ ((H.sqrt:ℝ)+1) * (2*Real.log H) * (Real.log H)^A := by
        gcongr <;> linarith
      _ = 2 * (Real.log H)^(A+1) * ((H.sqrt:ℝ)+1) := by ring
      _ ≤ _ := hsmall H (by omega)
  have hmn : M ≤ N := by nlinarith
  obtain ⟨hp,hl,hpow,hn1⟩ := hM N hmn
  have hn0 : 0 < Real.log N := lt_of_lt_of_le (by positivity) hl
  have hh : Real.log H ≤ 2 * Real.log N := by
    have hx : 0 < H := hq.trans_le hqh
    have ht := Real.log_le_log (by exact_mod_cast hx : (0:ℝ) < H)
      (show (H:ℝ) ≤ (N:ℝ)^2 by exact_mod_cast (not_le.mp h).le)
    simpa only [Real.log_pow,Nat.cast_ofNat] using ht
  have hb : (χ.conductor:ℝ) ≤ (Real.log N)^((B+1:ℕ):ℝ) := by
    rw [Real.rpow_natCast, pow_succ']
    apply hc.trans
    refine (pow_le_pow_left₀ hpos.le hh B).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ (2:ℝ)^A by positivity]) (by positivity)
  have hsize : Real.log q ≤ N / (Real.log N)^(A+1+1) := by
    refine ((Real.log_le_log (by exact_mod_cast hq) (Nat.cast_le.mpr hqh)).trans hh).trans ?_
    rw [le_div_iff₀ (by positivity)]
    convert hpow using 1
    ring
  refine (hp q hq hsize χ hb).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (H:ℝ) * (2*Real.log N)^A := by gcongr
    _ ≤ _ := by
      rw [mul_pow,pow_succ']
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (by linarith [show 0 ≤ (2:ℝ)^B by positivity]) (by positivity)) (by positivity)

theorem maxSW (A B : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ N : ℕ, N ≤ H → ∀ q : ℕ, 0 < q → (q:ℝ) ≤ (Real.log H)^B →
      ∀ χ : DirichletCharacter ℂ q, ‖primeError N χ‖ ≤ H/(Real.log H)^A := by
  filter_upwards [maxConductorSW A B, log_power_small 1 B] with H hp h
  intro N hn q hq hlog χ
  rw [one_mul] at h
  exact hp N hn q hq (by exact_mod_cast hlog.trans h) χ
    ((Nat.cast_le.mpr (Nat.le_of_dvd hq χ.conductor_dvd_level)).trans hlog)

end ReciprocalSums.FourierEstimates


-- Local integration of results from goldbach-proofs. See THIRD_PARTY.md and third_party/goldbach/LICENSE.
