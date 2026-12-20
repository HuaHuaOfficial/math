import ReciprocalSums.AnalyticNumberTheory.Projection
open Finset Filter ReciprocalSums.CramerModel ReciprocalSums.FourierEstimates ReciprocalSums.Diophantine.Literature
open scoped Classical
set_option maxHeartbeats 750000
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.Analysis.InverseTheorem

def F (H : ℕ) := symmetricPrime - rawCramer (upper H)

theorem mean_small :
    ∀ᶠ H : ℕ in atTop, ∀ q : ℕ, 0 < q → (q:ℝ)^4 ≤ R H →
    ∀ a : ZMod q, |mean H (F H) a| ≤ 14 / Real.sqrt (R H) := by
  filter_upwards [class_sum, R_eight, dominates 0 2, eventually_ge_atTop 1] with H h hc hr hp
  intro q hq hq4 a
  simp only [pow_zero,mul_one] at hr
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hqr := (le_self_pow₀ hq' (by decide : (4:ℕ) ≠ 0)).trans hq4
  have hqH : 2*q ≤ H := by
    have hb : (2:ℝ)*q ≤ R H * R H := mul_le_mul hr hqr (by positivity) (by linarith)
    rw [← sq] at hb
    exact_mod_cast hb.trans ((pow_le_pow_right₀ (by linarith) (show 2 ≤ (8:ℕ) by decide)).trans hc)
  have hcard := many hq hqH a
  have hpos : (0:ℝ) < H := by positivity
  have hcpos : (0:ℝ) < (fiber H a).card := by
    by_contra! hn
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0:ℝ)≤2*q) hn
    linarith
  have hsq : (q:ℝ)^2 ≤ Real.sqrt (R H) :=
    Real.le_sqrt_of_sq_le (by rw [← pow_mul];exact hq4)
  have h0 := Rpos H
  rw [mean,abs_div,abs_of_pos hcpos,div_le_iff₀ hcpos]
  calc
    _ ≤ 7*q*((H:ℝ)/R H) := h q hq hqr a
    _ ≤ 7*q*((2*(q:ℝ)*(fiber H a).card)/R H) := by gcongr
    _ = 14*(q:ℝ)^2/R H*(fiber H a).card := by ring
    _ ≤ 14*Real.sqrt (R H)/R H*(fiber H a).card := by gcongr
    _ = _ := by
      have ht := Real.sq_sqrt h0.le
      congr 1
      rw [div_eq_div_iff (by positivity) (by positivity)]
      linarith

theorem mean_rapid (A : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ q : ℕ, 0 < q → (q:ℝ)^4 ≤ R H →
    ∀ a : ZMod q, |mean H (F H) a| ≤ 1/(Real.log H)^A := by
  filter_upwards [mean_small, dominates (A*2) (14^2), ReciprocalSums.MeanValues.Lattice.log_eventually 2]
    with H hm hd hl
  intro q hq hq4 a
  have h0 := Rpos H
  have ht : 0 < Real.log H := by linarith
  apply (hm q hq hq4 a).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  apply Real.le_sqrt_of_sq_le
  rwa [mul_pow,← pow_mul]

theorem products {α : Type*} (s : Finset α) (f g : α → ℝ) {B ε : ℝ}
    (hb : 1 ≤ B) (hε : 0 ≤ ε)
    (hf : ∀ i, |f i| ≤ B) (hg : ∀ i, |g i| ≤ B)
    (hd : ∀ i, |f i - g i| ≤ ε) :
    |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| ≤ (s.card:ℝ)*ε*B^s.card := by
  have hb0 := zero_le_one.trans hb
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : |∏ i ∈ s, g i| ≤ B^s.card := by
      rw [abs_prod,← prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hg i)
    rw [prod_insert ha,prod_insert ha,card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one]
    have he : ∀ x y : ℝ, f a*x - g a*y = f a*(x-y) + (f a-g a)*y := by intros;ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul (hf a) ih (abs_nonneg _) hb0)
      (mul_le_mul (hd a) hsum (abs_nonneg _) hε)).trans ?_
    rw [pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_left hb (mul_nonneg hε (pow_nonneg hb0 s.card))]

theorem F_bound :
    ∀ᶠ H : ℕ in atTop, ∀ n : ℕ, n ∈ Ioc 0 H → |F H n| ≤ (Real.log H)^9 := by
  filter_upwards [weight_poly,big_u,ReciprocalSums.MeanValues.Lattice.log_eventually 2] with H h hu hl
  intro n hn
  let Q := upper H
  have hQ : 0 < Q := one_upper H
  have hw := h Q hQ (upper_mono hu.1 (show H ≤ 2*H by omega))
  have h1 : Real.log H ≤ (Real.log H)^8 :=
    le_self_pow₀ (by linarith) (by decide)
  have h2 : |symmetricPrime n| ≤ (Real.log H)^8 := by
    simp only [symmetricPrime,Int.natAbs_natCast]
    split
    · rw [abs_of_nonneg (Real.log_natCast_nonneg _)]
      exact (Real.log_le_log (by exact_mod_cast (mem_Ioc.mp hn).1)
        (Nat.cast_le.mpr (mem_Ioc.mp hn).2)).trans h1
    · rw [abs_zero]; positivity
  have h3 : |rawCramer Q n| ≤ (Real.log H)^8 := by
    rw [raw_at, G5.RootBonferroni.avoidance]
    split
    · rwa [mul_one,abs_of_nonneg (ReciprocalSums.MeanEstimates.weight_bounds hQ).1]
    · rw [mul_zero,abs_zero]; positivity
  change |symmetricPrime n - rawCramer Q n| ≤ _
  rw [pow_succ]
  exact (abs_sub _ _).trans ((add_le_add h2 h3).trans (by
    nlinarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ (Real.log H)^8 by positivity)]))
end ReciprocalSums.Analysis.InverseTheorem
end
