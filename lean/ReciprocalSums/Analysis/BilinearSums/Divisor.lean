import ReciprocalSums.Analysis.BilinearSums.Bilinear
open Finset Filter ReciprocalSums.CramerModel ReciprocalSums.Diophantine.Literature G5.RootBonferroni ReciprocalSums.FourierEstimates ReciprocalSums.Analysis.InverseTheorem
open scoped Classical
noncomputable section
namespace ReciprocalSums.Analysis.BilinearSums
set_option autoImplicit false
set_option maxHeartbeats 1200000

/- Generalize ReciprocalSums.FourierEstimates.Wave and ModelMinor from a single phase to arbitrary bounded weights. -/
def dilated (H d : ℕ) (t : ℕ → ℂ) :=
  ∑ n ∈ Ioc 0 H, if d ∣ n then t n else 0

def truncated (H Q L : ℕ) (t : ℕ → ℂ) :=
  ∑ n ∈ Ioc 0 H, t n *
    ((subsetTruncation Q.primesLE (fun p => p ∣ n) L : ℝ) : ℂ)

theorem expand (H Q L : ℕ) (t : ℕ → ℂ) :
    truncated H Q L t =
    ∑ k ∈ range (L+1), (-1 : ℂ)^k * ∑ s ∈ Q.primesLE.powersetCard k,
      dilated H (∏ p ∈ s, p) t := by
  unfold truncated dilated
  have hP : ∀ p ∈ Q.primesLE, Nat.Prime p := fun p hp => (Nat.mem_primesLE.mp hp).2
  classical
  simp only [G5.RootBonferroni.subsetTruncation, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  refine sum_congr rfl fun n _ => ?_
  have hi : (∀ p ∈ s, p ∣ n) ↔ (∏ p ∈ s, p) ∣ n := by
    refine ⟨Finset.prod_primes_dvd n (fun p hp =>
      Nat.prime_iff.mp (hP p ((mem_powersetCard.mp hs).1 hp))), ?_⟩
    intro h p hp
    exact dvd_trans (Finset.dvd_prod_of_mem (fun i => i) hp) h
  by_cases h : (∏ p ∈ s, p) ∣ n
  · rw [ite_eq_left (hi.mpr h), ite_eq_left h, Complex.ofReal_one, mul_one, mul_comm]
  · simp [mt hi.mp h, h]


theorem divisor_bound {H Q L D : ℕ} (hQ : 0 < Q) (hD : Q^L ≤ D) (t : ℕ → ℂ) :
    ‖truncated H Q L t‖ ≤ ∑ d ∈ Icc 1 D, ‖dilated H d t‖ := by
  rw [expand]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  refine (sum_le_sum fun k _ => norm_sum_le _ _).trans ?_
  let T := (range (L+1)).sigma fun k => Q.primesLE.powersetCard k
  let f (v : Σ _ : ℕ, Finset ℕ) := ∏ p ∈ v.2, p
  have hs {v} (hv : v ∈ T) : v.2 ⊆ Q.primesLE ∧ v.2.card = v.1 :=
    mem_powersetCard.mp (mem_sigma.mp hv).2
  have he {v} (hv : v ∈ T) : (f v).primeFactors = v.2 :=
    Nat.primeFactors_prod fun p hp => (Nat.mem_primesLE.mp ((hs hv).1 hp)).2
  have hi : Set.InjOn f T := by
    rintro ⟨i,s⟩ hi ⟨j,r⟩ hj h
    have hsr : s = r := (he hi).symm.trans ((congrArg Nat.primeFactors h).trans (he hj))
    have hij : i = j := (hs hi).2.symm.trans ((congrArg card hsr).trans (hs hj).2)
    rw [hij,hsr]
  have hsub : T.image f ⊆ Icc 1 D := by
    intro d hd
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hd
    apply mem_Icc.mpr
    constructor
    · exact prod_pos (fun p hp => (Nat.mem_primesLE.mp ((hs hv).1 hp)).2.pos)
    · calc
        _ ≤ ∏ _p ∈ v.2, Q := Finset.prod_le_prod fun p hp => (Nat.mem_primesLE.mp ((hs hv).1 hp)).1
        _ = Q^v.1 := by rw [prod_const,(hs hv).2]
        _ ≤ _ := (Nat.pow_le_pow_right hQ (Nat.le_of_lt_succ
            (mem_range.mp (mem_sigma.mp hv).1))).trans hD
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _))
  rw [sum_image hi]
  unfold T f
  rw [sum_sigma]

theorem trunc_error {H Q : ℕ} (hQ : 0 < Q) (hcut : upper H = Q) (m : ℕ) (t : ℕ → ℂ) (ht : ∀ n ∈ Ioc 0 H, ‖t n‖ ≤ 1) :
    ‖model H t - (ReciprocalSums.MeanEstimates.weight Q : ℂ) * truncated H Q (2*m) t‖ ≤
    (Q:ℝ) * (H*((Q:ℝ)^2/(2:ℝ)^(2*m+1))) := by
  let w := ReciprocalSums.MeanEstimates.weight Q
  have hw := ReciprocalSums.MeanEstimates.weight_bounds hQ
  rw [model, hcut, truncated, mul_sum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((le_trans ?_) (mul_le_mul_of_nonneg_left
    (ReciprocalSums.ZeroFreeGap.gap H Q m hQ) (Nat.cast_nonneg (α:=ℝ) Q)))
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  rw [raw_at, Complex.ofReal_mul, mul_right_comm, ← mul_assoc, ← mul_sub,
    norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw.1,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (mul_le_mul hw.2 (ht n hn) (norm_nonneg _) (Nat.cast_nonneg _)
    |>.trans_eq (mul_one _)) le_rfl (abs_nonneg _) (Nat.cast_nonneg _)

def depth (H : ℕ) := upper H ^ (2 * order (u H))

theorem remove_model :
    ∀ᶠ H : ℕ in atTop, ∀ w : ℕ → ℂ, (∀ n ∈ Ioc 0 H, ‖w n‖ ≤ 1) →
    ‖model H w‖ ≤ 4*((H:ℝ)/R H) +
      (Real.log H)^8 * ∑ d ∈ Icc 1 (depth H), ‖dilated H d w‖ := by
  filter_upwards [weight_poly,big_u] with H hwt hu
  intro w hw
  let Q := upper H
  let m := order (u H)
  have hQ : 0 < Q := one_upper H
  have hz : Q ≤ z H := upper_mono hu.1 (show H ≤ 2*H by omega)
  have hd : depth H ≤ maxLevel H :=
    (Nat.pow_le_pow_right hQ (Nat.le_succ (2*m))).trans (Nat.pow_le_pow_left hz _)
  have hb := price_bound hu.1 hu.2 (show H ≤ 2*H by omega) hz hd
  have he := trunc_error (H:=H) hQ rfl m w hw
  have htail : (Q:ℝ)*(H*((Q:ℝ)^2/(2:ℝ)^(2*m+1))) ≤ allowance H := by
    unfold truncPrice at hb
    change (Q:ℝ)*(truncCost Q (2*m+1)*(depth H) + H*((Q:ℝ)^2/(2:ℝ)^(2*m+1))) ≤ allowance H at hb
    refine le_trans ?_ hb
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by unfold truncCost; positivity))
      (Nat.cast_nonneg _)
  have ha : allowance H ≤ 4*((H:ℝ)/R H) := by
    unfold allowance
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (Rpos H)
      (Real.exp_le_exp.mpr (width_mono hu.1 (show H ≤ 2*H by omega)))
  refine (norm_le_norm_sub_add _ _).trans (add_le_add (he.trans (htail.trans ha)) ?_)
  rw [norm_mul,Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg (ReciprocalSums.MeanEstimates.weight_bounds hQ).1]
  exact mul_le_mul (hwt Q hQ hz) (divisor_bound hQ (le_refl _) w) (norm_nonneg _) (by positivity)
end ReciprocalSums.Analysis.BilinearSums
