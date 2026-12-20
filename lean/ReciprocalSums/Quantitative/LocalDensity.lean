import ReciprocalSums.Quantitative.SieveDepth

import ReciprocalSums.NumberFields.Lower

/-! Uniform local correction for an arbitrary number of rows. -/
open Finset
open scoped Classical NumberField
noncomputable section
namespace ReciprocalSums.Quantitative.Sieve
set_option autoImplicit false
set_option maxHeartbeats 800000

lemma limit_large (κ : ℕ) : 64 + 2*κ + 8*κ^2 ≤ limit κ := by
  unfold limit
  nlinarith

variable {κ : ℕ}
lemma size {p : ℕ} (hp : limit κ ≤ p) : 64 + 2*(κ:ℝ) + 8*(κ:ℝ)^2 ≤ (p:ℝ) := by
  exact_mod_cast (limit_large κ).trans hp
def Regular (κ : ℕ) (J : ℕ → ℝ) (p : ℕ) : Prop :=
  p.Prime ∧ limit κ ≤ p ∧ 0 ≤ J p ∧ J p ≤ (κ:ℝ)/((p:ℝ)-1)

def correctionLoss (κ : ℕ) (p : ℕ) : ℝ := (2*(κ:ℝ)^2)/((p:ℝ)*((p:ℝ)-1))

theorem density_bound {J : ℕ → ℝ} {p : ℕ} (hg : Regular κ J p) :
    0 ≤ J p ∧ J p ≤ ((κ:ℝ)+3)/(p:ℝ) ∧ J p ≤ 1/2 := by
  have hb := size hg.2.1
  have hk : 0 ≤ (κ:ℝ) := by positivity
  have h : 64 + 2*(κ:ℝ) ≤ p := by nlinarith
  have h0 : (0:ℝ) < p := by linarith
  have h1 : 0 < (p:ℝ) - 1 := by linarith
  exact ⟨hg.2.2.1,hg.2.2.2.trans ((div_le_div_iff₀ h1 h0).mpr (by linarith)),
    hg.2.2.2.trans ((div_le_iff₀ h1).mpr (by linarith))⟩

theorem loss_bounds {p : ℕ} (hp : limit κ ≤ p) :
    0 ≤ correctionLoss κ p ∧ correctionLoss κ p ≤ 1 := by
  have hb := size hp
  have hk : 0 ≤ (κ:ℝ) := by positivity
  have h : 64 + 2*(κ:ℝ) ≤ p := by nlinarith
  have h0 : (0:ℝ) < p := by linarith
  have h1 : 0 < (p:ℝ) - 1 := by linarith
  unfold correctionLoss
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by nlinarith)⟩

theorem cramer_local_lower {J : ℕ → ℝ} {p : ℕ} (hg : Regular κ J p) :
    1 - correctionLoss κ p ≤ (1-J p) * ((p:ℝ)/((p:ℝ)-1))^κ := by
  have hb := size hg.2.1
  have hk : 0 ≤ (κ:ℝ) := by positivity
  have h : 64 + 2*(κ:ℝ) ≤ p := by nlinarith
  have h0 : (0:ℝ) < p := by linarith
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have h2 : 0 ≤ 1 - (κ:ℝ)/((p:ℝ)-1) := sub_nonneg.mpr
    ((div_le_iff₀ h1).mpr (by linarith))
  have h3 : 1 + (κ:ℝ)/((p:ℝ)-1) ≤ ((p:ℝ)/((p:ℝ)-1))^κ := by
    have ha : -2 ≤ 1/((p:ℝ)-1) := by exact (by norm_num : (-2:ℝ) ≤ 0).trans (by positivity)
    have hb := one_add_mul_le_pow ha κ
    rw [show 1 + 1/((p:ℝ)-1) = (p:ℝ)/((p:ℝ)-1) by field_simp; ring] at hb
    exact le_trans (show 1 + (κ:ℝ)/((p:ℝ)-1) ≤ 1 + (κ:ℝ)*(1/((p:ℝ)-1)) from le_of_eq (by ring)) hb
  refine le_trans ?_ (mul_le_mul (sub_le_sub_left hg.2.2.2 1) h3 (by positivity)
    (h2.trans (sub_le_sub_left hg.2.2.2 1)))
  unfold correctionLoss
  have hr : (κ:ℝ)^2/((p:ℝ)-1)^2 ≤ (2*(κ:ℝ)^2)/((p:ℝ)*((p:ℝ)-1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg (sq_nonneg (κ:ℝ)) (mul_nonneg h1.le (show (0:ℝ) ≤ p-2 by linarith))]
  linarith only [hr,show (1-(κ:ℝ)/((p:ℝ)-1))*(1+(κ:ℝ)/((p:ℝ)-1)) = 1-(κ:ℝ)^2/((p:ℝ)-1)^2 by field_simp; ring]

theorem correctionLoss_Ico (n : ℕ) (hn : limit κ ≤ n) :
    ∑ p ∈ Ico (limit κ) n, correctionLoss κ p = (2*(κ:ℝ)^2)/((limit κ:ℝ)-1) - (2*(κ:ℝ)^2)/((n:ℝ)-1) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h : (64:ℝ) ≤ n := by exact_mod_cast (show 64 ≤ n by have := limit_large κ; omega)
    have h0 : (0:ℝ) < n := by linarith
    have h1 : 0 < (n:ℝ)-1 := by linarith
    rw [sum_Ico_succ_top hn,ih,correctionLoss,Nat.cast_succ,add_sub_cancel_right]
    field_simp
    ring

theorem correctionLoss_sum (S : Finset ℕ) (hS : ∀ p ∈ S, limit κ ≤ p) :
    ∑ p ∈ S, correctionLoss κ p ≤ (2*(κ:ℝ)^2)/((limit κ:ℝ)-1) := by
  let n := S.sup id + limit κ
  have hn : limit κ ≤ n := by have := limit_large κ; unfold n; omega
  have ht : S ⊆ Ico (limit κ) n := by
    intro p hp
    have h : p ≤ S.sup id := Finset.le_sup (f := id) hp
    exact mem_Ico.mpr ⟨hS p hp,by have := limit_large κ; unfold n; omega⟩
  refine (sum_le_sum_of_subset_of_nonneg ht (fun p hp _ => (loss_bounds (mem_Ico.mp hp).1).1)).trans ?_
  rw [correctionLoss_Ico n hn]
  have hh := size hn
  have hk : 0 ≤ (κ:ℝ) := by positivity
  have hh₀ : (64:ℝ) ≤ n := by nlinarith
  have h1 : 0 < (n:ℝ)-1 := by linarith
  exact sub_le_self _ (by positivity)

theorem correctionLoss_prod (S : Finset ℕ) (hS : ∀ p ∈ S, limit κ ≤ p) :
    1 - ∑ p ∈ S, correctionLoss κ p ≤ ∏ p ∈ S, (1 - correctionLoss κ p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    have ht : ∀ q ∈ S, limit κ ≤ q := fun q hq => hS q (mem_insert_of_mem hq)
    obtain ⟨hl,hr⟩ := loss_bounds (hS p (mem_insert_self _ _))
    have hs : 0 ≤ ∑ q ∈ S, correctionLoss κ q :=
      sum_nonneg fun q hq => (loss_bounds (ht q hq)).1
    rw [sum_insert hp,prod_insert hp]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih ht) (sub_nonneg.mpr hr))
    nlinarith [mul_nonneg hl hs]

theorem cramer_euler_lower {J : ℕ → ℝ} (S : Finset ℕ) (hS : ∀ p ∈ S, Regular κ J p) :
    (2:ℝ)/9 ≤ (∏ p ∈ S, (1 - J p)) * ReciprocalSums.Transference.normalizer S ^κ := by
  unfold ReciprocalSums.Transference.normalizer
  have ht : ∀ p ∈ S, limit κ ≤ p := fun p hp => (hS p hp).2.1
  rw [← prod_pow, ← prod_mul_distrib]
  calc
    (2:ℝ)/9 ≤ 1 - ∑ p ∈ S, correctionLoss κ p := by
      have hlim := size (le_refl (limit κ))
      have he : (2*(κ:ℝ)^2)/((limit κ:ℝ)-1) ≤ 1/2 := by
        have hk : 0 ≤ (κ:ℝ) := by positivity
        rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
        nlinarith
      linarith [correctionLoss_sum S ht]
    _ ≤ ∏ p ∈ S, (1 - correctionLoss κ p) := correctionLoss_prod S ht
    _ ≤ _ := prod_le_prod₀ (fun p hp => sub_nonneg.mpr (loss_bounds (ht p hp)).2)
      (fun p hp => cramer_local_lower (hS p hp))

end ReciprocalSums.Quantitative.Sieve
