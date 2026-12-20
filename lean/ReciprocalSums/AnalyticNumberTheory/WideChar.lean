import ReciprocalSums.AnalyticNumberTheory.StrongChar
import ReciprocalSums.AnalyticNumberTheory.Twist

noncomputable section
open Finset Filter ReciprocalSums.Diophantine.Literature ReciprocalSums.AnalyticEstimates ReciprocalSums.MeanValues.Lattice ReciprocalSums.Diophantine.PrimeProfile ReciprocalSums.FourierEstimates
open scoped Classical
set_option maxHeartbeats 750000
namespace ReciprocalSums.CharacterSums

theorem max_all (A : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ N : ℕ, N ≤ H → ∀ q : ℕ, 0 < q → q ≤ H →
      ∀ χ : DirichletCharacter ℂ q,
        ‖primeError N χ‖ ≤ H/(Real.log H)^A := by
  obtain ⟨C,hC,hc⟩ := sharp
  filter_upwards [log_eventually 2, price (A+1), sqrt_log_absorb 1 (2+(A+1)) (9*C),
    log_power_small 2 (1+A), eventually_ge_atTop 2] with H hl hprice hs hpoly hH
  intro N hn q hq hqh χ
  have ht : 0 < Real.log H := by linarith
  by_cases hn2 : 2 ≤ N
  · let : NeZero q := ⟨hq.ne'⟩
    have hb := hc q χ N hn2
    rw [← same_error] at hb
    have he := comparison (show 1 ≤ N by omega) χ
    rw [norm_sub_rev] at he
    refine (norm_le_norm_sub_add _ _).trans (absorb_pair hl (he.trans ?_) (hb.trans ?_))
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
      rw [le_div_iff₀ (by positivity)]
      calc
        _ ≤ C * ((H.sqrt:ℝ)+1) * (3*Real.log H)^2 * (Real.log H)^(A+1) := by gcongr
        _ = (9*C) * (Real.log H)^(2+(A+1)) * ((H.sqrt:ℝ)+1) := by ring
        _ ≤ _ := hs H (by omega)
  · refine (trivialPrimeError hn χ).trans ?_
    have hn1 : (N:ℝ) ≤ 1 := by exact_mod_cast (show N≤1 by omega)
    rw [le_div_iff₀ (by positivity)]
    rw [pow_add,pow_one] at hpoly
    exact (mul_le_mul_of_nonneg_right (show N*(Real.log H+1) ≤ 2*Real.log H by nlinarith)
      (pow_nonneg ht.le A)).trans (by rwa [mul_assoc])

theorem wide_signal (A : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ N : ℕ, N ≤ H → ∀ Q : ℕ, 0 < Q → Q ≤ z H →
      ∀ q : ℕ, 0 < q → q ≤ maxLevel H → ∀ χ : DirichletCharacter ℂ q,
        (χ = 1 → q ≤ Q) → ‖corr N Q χ‖ ≤ H/(Real.log H)^A := by
  filter_upwards [big_u,level_le_H,max_all (A+1),saving (A+1),
    log_eventually 2] with H h hm hp hs hl
  intro N hn Q hQ hz q hq hlev χ hc
  rw [corr_eq]
  exact (norm_sub_le _ _).trans (absorb_pair hl
    (hp N hn q hq (hlev.trans hm) χ)
    ((model_wide h.1 h.2 (by omega) hQ hz hq hlev χ hc).trans hs))

end ReciprocalSums.CharacterSums
end

-- Local integration of results from goldbach-proofs. See THIRD_PARTY.md and third_party/goldbach/LICENSE.
