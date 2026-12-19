import ReciprocalSums.AnalyticNumberTheory.Saving
open Finset Filter ReciprocalSums.CramerModel ReciprocalSums.FourierEstimates ReciprocalSums.Diophantine.Literature
open scoped Classical
set_option maxHeartbeats 700000
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.Analysis.InverseTheorem

def fiber (H : ℕ) {q : ℕ} (a : ZMod q) :=
  (Ioc 0 H).filter (fun n : ℕ => (n:ZMod q) = a)

def mean (H : ℕ) (F : ℤ → ℝ) {q : ℕ} (a : ZMod q) :=
  (∑ n ∈ fiber H a, F n) / ((fiber H a).card:ℝ)

def center (H q : ℕ) (F : ℤ → ℝ) (n : ℤ) :=
  F n - mean H F (n:ZMod q)

theorem balanced (H q : ℕ) (F : ℤ → ℝ) (a : ZMod q) :
    ∑ n ∈ fiber H a, center H q F n = 0 := by
  by_cases he : fiber H a = ∅
  · rw [he,sum_empty]
  have hp : 0 < ((fiber H a).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr he))
  have hm : ∀ n ∈ fiber H a, center H q F n = F n - mean H F a := by
    intro n hn
    simp only [center, Int.cast_natCast, (mem_filter.mp hn).2]
  rw [sum_congr rfl hm,sum_sub_distrib,sum_const,nsmul_eq_mul,mean,mul_div_cancel₀ _ hp.ne',sub_self]

theorem many {H q : ℕ} (hq : 0 < q) (h : 2*q ≤ H) (a : ZMod q) :
    (H:ℝ) ≤ 2*(q:ℝ)*((fiber H a).card:ℝ) := by
  let : NeZero q := ⟨hq.ne'⟩
  let b := (a-1).val
  have hb : b < q := ZMod.val_lt _
  have hsub : (range (H/q)).image (fun k => q*k + (b+1)) ⊆ fiber H a := by
    intro n hn
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
    have hm : (k+1)*q ≤ H := (Nat.le_div_iff_mul_le hq).mp (mem_range.mp hk)
    rw [Nat.add_mul,one_mul,Nat.mul_comm k] at hm
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,?_⟩
    simp [b,ZMod.natCast_self]
  have hi := card_le_card hsub
  rw [card_image_of_injOn,card_range] at hi
  · have he := Nat.mod_add_div H q
    have hlt := Nat.mod_lt H hq
    have hl := Nat.mul_le_mul_left q hi
    exact_mod_cast (show H ≤ 2*q*(fiber H a).card by rw [mul_assoc]; omega)
  · intro i _ j _ hij
    exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_right_cancel hij)

theorem class_sum :
    ∀ᶠ H : ℕ in atTop, ∀ q : ℕ, 0<q → (q:ℝ) ≤ R H → ∀ a : ZMod q,
    |∑ n ∈ fiber H a, (symmetricPrime - rawCramer (upper H)) n| ≤
      7*q*((H:ℝ)/R H) := by
  filter_upwards [max_exp, big_u,level_le_H,R_eight,dominates 0 1] with H hp hu hle he hR
  intro q hq hqr a
  simp only [pow_zero,mul_one] at hR
  have h0 := Rpos H
  have hQ : q ≤ upper H := Nat.le_floor hqr
  have hz : upper H ≤ z H := upper_mono hu.1 (by omega)
  have hlev := hQ.trans (level_room (hq.trans_le hQ) hz)
  have hχ (χ : DirichletCharacter ℂ q) :
      ‖corr H (upper H) χ‖ ≤ 6*((H:ℝ)/R H) := by
    have h1 := model_wide hu.1 hu.2 (show H ≤ 2*H by omega) (hq.trans_le hQ)
      hz hq hlev χ (fun _ => hQ)
    have hb : allowance H ≤ 4*((H:ℝ)/R H) := by
      unfold allowance
      rw [←mul_div_assoc]
      exact div_le_div_of_nonneg_left (by positivity) h0
        (Real.exp_le_exp.mpr (width_mono hu.1 (show H ≤ 2*H by omega)))
    rw [corr_eq]
    exact (norm_sub_le _ _).trans ((add_le_add (hp H le_rfl q hq (hlev.trans hle) χ)
      (h1.trans hb)).trans_eq (by ring))
  let g : ZMod q → ℂ := fun x => if x = a then 1 else 0
  have hg : ∀ x, ‖g x‖ ≤ 1 := by intro x; unfold g; split <;> simp
  have hs := periodic_reduce hq hQ hχ g hg
  have hh : Real.log q ≤ (q:ℝ)*((H:ℝ)/R H) := by
    refine (Real.log_le_self (Nat.cast_nonneg _)).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) ?_)
    exact (one_le_div h0).mpr ((le_self_pow₀ hR (by decide : (8:ℕ)≠0)).trans he)
  have hx : (∑ n ∈ Ioc 0 H, g (n:ZMod q) * signal (upper H) n) =
      ((∑ n ∈ fiber H a, (symmetricPrime - rawCramer (upper H)) n : ℝ) : ℂ) := by
    simp only [fiber,sum_filter,g,ite_mul,one_mul,zero_mul,signal,Complex.ofReal_sum,
      apply_ite (Complex.ofReal),Complex.ofReal_zero]
  rw [hx,Complex.norm_real, Real.norm_eq_abs] at hs
  linarith only [hs,hh]

end ReciprocalSums.Analysis.InverseTheorem
end
