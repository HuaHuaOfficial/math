import ReciprocalSums.AnalyticNumberTheory.Signal
import ReciprocalSums.AnalyticNumberTheory.Arcs
open Finset Filter ReciprocalSums.CramerModel ReciprocalSums.MeanValues.Lattice
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.FourierEstimates

theorem multi_bound {D H q : ℕ} (_hq : 0 < q) (hDH : D ≤ H)
    (F : ℕ → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hsmall : ∀ d ∈ Icc 1 D, ¬ q ∣ d → F d ≤ q)
    (hlarge : ∀ k : ℕ, 0 < k → q*k ≤ D → F (q*k) ≤ r * (1/(k:ℝ))) :
    ∑ d ∈ Icc 1 D, F d ≤ (D:ℝ)*q + r * (1 + Real.log H) := by
  rw [← sum_filter_add_sum_filter_not (Icc 1 D) (fun d => q ∣ d) F, add_comm]
  apply add_le_add
  · refine le_trans (sum_le_sum (fun d hd => hsmall d (mem_filter.mp hd).1 (mem_filter.mp hd).2)) ?_
    simpa only [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] using
      mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℝ)).mpr
        (card_filter_le (Icc 1 D) (fun d => ¬q ∣ d))) (Nat.cast_nonneg (α:=ℝ) q)
  · let W := (Icc 1 D).filter (fun d => q ∣ d)
    have hh {d : ℕ} (hd : d ∈ W) : q * (d / q) = d := Nat.mul_div_cancel' (mem_filter.mp hd).2
    have hi : Set.InjOn (fun d => d/q) W := by
      intro a ha b hb he
      exact (hh ha).symm.trans ((congrArg (q*·) he).trans (hh hb))
    have hp {d : ℕ} (hd : d ∈ W) : 0 < d/q := by
      have ha := (mem_Icc.mp (mem_filter.mp hd).1).1
      by_contra! hb
      have hx := hh hd
      rw [Nat.eq_zero_of_le_zero hb,mul_zero] at hx
      omega
    have hs : W.image (fun d => d/q) ⊆ Icc 1 H := by
      intro k hk
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hk
      exact mem_Icc.mpr ⟨hp hd,(Nat.div_le_self d q).trans
        ((mem_Icc.mp (mem_filter.mp hd).1).2.trans hDH)⟩
    have hsum : (∑ k ∈ Icc 1 H, 1/(k:ℝ)) ≤ 1 + Real.log H := by
      simpa [harmonic_eq_sum_Icc] using harmonic_le_one_add_log H
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum hr)
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun k _ _ => by positivity))
    rw [sum_image hi]
    apply sum_le_sum
    intro d hd
    have h := hlarge (d/q) (hp hd) ((hh hd).le.trans (mem_Icc.mp (mem_filter.mp hd).1).2)
    rwa [hh hd] at h

-- Adapted from the two dyadic cutoff bounds in minor/Minor.lean.
private theorem log_le_dyadic {n : ℕ} (hn : 8 ≤ n) :
    Real.log n ≤ (Nat.log 2 (n + 2) : ℝ) := by
  let k := Nat.log 2 (n+2)
  have hk : 3 ≤ k := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hpow : n < 2 ^ (k+1) := by have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n+2); dsimp [k]; omega
  have hl := Real.log_le_log hnpos (by exact_mod_cast hpow.le : (n:ℝ) ≤ 2^(k+1))
  rw [Real.log_pow] at hl
  push_cast at hl
  have hlog : Real.log 2 ≤ 3/4 := by linarith [Real.log_two_lt_d9]
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  change _ ≤ (k:ℝ)
  calc _ ≤ ((k:ℝ)+1)*Real.log 2 := hl
       _ ≤ (k+1)*(3/4:ℝ) := by gcongr
       _ ≤ k := by linarith


theorem base2_bounds : ∀ᶠ n : ℕ in atTop,
    Real.log n ≤ (Nat.log 2 (n+2):ℝ) ∧ (Nat.log 2 (n+2):ℝ) ≤ (Real.log n)^2 := by
  filter_upwards [eventually_ge_atTop 8, log_eventually 4] with n hn hl
  refine ⟨log_le_dyadic hn, ?_⟩
  have hn2 : 2 ≤ n := by omega
  have hnpos : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hN : 2 ≤ (n:ℝ) := by exact_mod_cast hn2
  have hlog := Real.log_nonneg (by linarith : 1 ≤ (n:ℝ))
  have hlog' : 0 ≤ Real.log (n+2:ℝ) := Real.log_nonneg (by linarith)
  have hnat := Real.natLog_le_logb (n+2) 2
  simp only [Nat.cast_ofNat, Nat.cast_add, Real.logb] at hnat
  have h₂ := Real.log_two_gt_d9
  have hlog2 : 0 < Real.log 2 := by linarith
  have hh := (le_div_iff₀ hlog2).mp hnat
  have harg := Real.log_le_log (by positivity : 0 < (n : ℝ)+2) (show (n:ℝ)+2 ≤ (n:ℝ)^2 by nlinarith)
  rw [Real.log_pow] at harg
  have hcut : (Nat.log 2 (n + 2) : ℝ) ≤ 4 * Real.log n := by
    norm_num1 at harg
    nlinarith only [mul_nonneg (Nat.cast_nonneg (Nat.log 2 (n+2)) : (0:ℝ) ≤ _) (show 0 ≤ Real.log 2 - 1/2 by linarith), hh, harg]
  exact hcut.trans (by nlinarith)
end ReciprocalSums.FourierEstimates
end

-- Local integration of results from goldbach-proofs. See THIRD_PARTY.md and third_party/goldbach/LICENSE.
