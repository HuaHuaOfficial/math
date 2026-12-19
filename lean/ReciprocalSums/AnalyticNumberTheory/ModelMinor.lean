import ReciprocalSums.AnalyticNumberTheory.Wave
import ReciprocalSums.AnalyticNumberTheory.Dyadic
import ReciprocalSums.AnalyticNumberTheory.Geom
import ReciprocalSums.AnalyticNumberTheory.Weight
open Finset Filter ReciprocalSums.CramerModel ReciprocalSums.Diophantine.Literature G5.RootBonferroni
open Conjectures.Goldbach.AnalyticLargeSieve_aux
noncomputable section
namespace ReciprocalSums.FourierEstimates
set_option maxHeartbeats 900000

def modelSum (H Q : ℕ) (t : ℝ) :=
  ∑ n ∈ Ioc 0 H, (rawCramer Q n : ℂ) * Ex ((n:ℝ)*t)

theorem trunc_error {H Q : ℕ} (hQ : 0 < Q) (m : ℕ) (t : ℝ) :
    ‖modelSum H Q t - (ReciprocalSums.MeanEstimates.weight Q : ℂ) * truncWave H Q (2*m) t‖ ≤
    (Q:ℝ) * (H*((Q:ℝ)^2/(2:ℝ)^(2*m+1))) := by
  let w := ReciprocalSums.MeanEstimates.weight Q
  have hw := ReciprocalSums.MeanEstimates.weight_bounds hQ
  rw [modelSum, truncWave, mul_sum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((le_trans ?_) (mul_le_mul_of_nonneg_left
    (ReciprocalSums.ZeroFreeGap.gap H Q m hQ) (Nat.cast_nonneg (α:=ℝ) Q)))
  rw [mul_sum]
  apply sum_le_sum
  intro n _
  rw [raw_at, Complex.ofReal_mul, mul_right_comm, ← mul_assoc, ← mul_sub,
    norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw.1,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  simp only [Ex,Complex.norm_exp_ofReal_mul_I,mul_one]
  exact mul_le_mul_of_nonneg_right hw.2 (abs_nonneg _)

theorem wave_minor {H P Q L : ℕ} {t : ℝ} (hH : 0<H) (hQ : 0<Q) (hP : 0<P)
    (hd : Q^L ≤ H) (ht : t ∈ Set.Icc (0:ℝ) 1) (hm : t ∉ plainArcs P H) :
    ‖truncWave H Q L t‖ ≤ 2*((Q^L:ℕ):ℝ)*((Q^L:ℕ):ℝ) +
        ((H:ℝ)/P)*(1+Real.log H) := by
  let D := Q^L
  obtain ⟨q,a,hq,hqd,haq,hc,ha⟩ := approx (show 0 < D by unfold D; positivity) t ht
  have hb := multi_bound hq hd (fun d => ‖dSum H d t‖) ((H:ℝ)/P) (by positivity)
    (by
      intro d hd hnd
      have h := geom_dvd (H:=H) (mem_Icc.mp hd).1 (mem_Icc.mp hd).2 hq hc ha
      rwa [ite_eq_right hnd] at h)
    (fun k hk hkD => geo_minor hH hP hk hkD hq hc ha haq hm)
  refine (wave_bound hQ (le_refl D) t).trans (hb.trans ?_)
  have hq' : (q:ℝ) ≤ 2*D := by exact_mod_cast hqd
  apply add_le_add_left
  rw [mul_comm (D:ℝ) (q:ℝ)]
  exact mul_le_mul_of_nonneg_right hq' (Nat.cast_nonneg _)

theorem raw_minor {H P Q : ℕ} {t : ℝ}
    (hH : 1 ≤ H) (hu : budget 0 1 ≤ u H) (hle : maxLevel H ≤ H)
    (hQ : 0<Q) (hz : Q ≤ z H) (hP : 0<P)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hm : t ∉ plainArcs P H) :
    ‖modelSum H Q t‖ ≤ 2*allowance H +
      ReciprocalSums.MeanEstimates.weight Q * (((H:ℝ)/P)*(1+Real.log H)) := by
  let m := order (u H)
  let D := Q^(2*m)
  have hd : D ≤ maxLevel H :=
    (Nat.pow_le_pow_right hQ (Nat.le_succ (2*m))).trans (Nat.pow_le_pow_left hz _)
  have hcost : (D:ℝ) ≤ truncCost Q (2*m+1) := by
    unfold D truncCost
    rw [Nat.cast_pow]
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (by simp; positivity))
    exact (pow_le_pow_left₀ (Nat.cast_nonneg Q) (by linarith : (Q:ℝ) ≤ Q+1) _).trans
      (pow_le_pow_right₀ (by simp) (Nat.le_succ _))
  have hb := price_bound hH hu (show H ≤ 2*H by omega) hz hd
  have he := trunc_error (H:=H) hQ m t
  have hw := wave_minor hH hQ hP (hd.trans hle) ht hm
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add he le_rfl).trans ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ReciprocalSums.MeanEstimates.weight_bounds hQ).1]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hw (ReciprocalSums.MeanEstimates.weight_bounds hQ).1)).trans ?_
  have hmul := mul_le_mul (ReciprocalSums.MeanEstimates.weight_bounds hQ).2 hcost
    (Nat.cast_nonneg D) (Nat.cast_nonneg Q)
  have hn := mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg (α:=ℝ) D)
  have htail : 0 ≤ (Q:ℝ) * (H*((Q:ℝ)^2/(2:ℝ)^(2*m+1))) := by positivity
  unfold truncPrice at hb
  change (Q:ℝ)*(truncCost Q (2*m+1)*D + H*((Q:ℝ)^2/(2:ℝ)^(2*m+1))) ≤ allowance H at hb
  unfold D at hn hb
  linarith only [hn,hb,htail]

end ReciprocalSums.FourierEstimates
end

-- Local integration of results from goldbach-proofs. See THIRD_PARTY.md and third_party/goldbach/LICENSE.
