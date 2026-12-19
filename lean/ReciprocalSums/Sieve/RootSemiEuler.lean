import ReciprocalSums.Arithmetic.Euler

/-! Uniform local and product bounds for every subset of the four linear forms. -/
noncomputable section
open Finset
open scoped Classical
namespace G5.RootSemiEuler

theorem bernoulli (n : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    1 - (n : ℝ) * r ≤ (1 - r)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hr1)
    rw [pow_succ, Nat.cast_succ]
    nlinarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg r)]

theorem local_bound (j : ℕ) {r χ : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (hχ : χ = 1 ∨ χ = -1)
    (hv : 0 ≤ (1-r)*(1-((j:ℝ)+χ)*r)) :
    ((1-r)*(1-((j:ℝ)+χ)*r) * ((1-r)⁻¹)^j) * (1-r^2)
      ≤ (1-r)*(1-χ*r) := by
  have hb : 0 < 1-r := sub_pos.mpr hr1
  have hc : 0 ≤ 1-r^2 := by nlinarith
  have hmain : ((1-r)*(1-((j:ℝ)+χ)*r)) * (1-r^2)
      ≤ ((1-r)*(1-χ*r)) * (1-r)^j := by
    rcases hχ with rfl|rfl
    · have h := mul_le_mul_of_nonneg_left (bernoulli (j+1) hr hr1.le) hb.le
      rw [Nat.cast_add, Nat.cast_one, pow_succ] at h
      have hv' : ((1-r)*(1-((j:ℝ)+1)*r)) * (1-r^2)
          ≤ (1-r)*(1-((j:ℝ)+1)*r) := by nlinarith [mul_nonneg hv (sq_nonneg r)]
      have he : (1-r) * ((1-r)^j * (1-r)) = ((1-r)*(1-1*r)) * (1-r)^j := by ring
      exact hv'.trans (h.trans_eq he)
    · cases j with
      | zero => simp only [Nat.cast_zero, zero_add, pow_zero, mul_one]; nlinarith [sq_nonneg (1-r^2)]
      | succ n =>
        have h := mul_le_mul_of_nonneg_left (bernoulli n hr hr1.le) hb.le
        have h' := mul_le_mul_of_nonneg_right h hc
        simp only [Nat.cast_succ, add_neg_cancel_right, pow_succ]
        nlinarith [h']
  have he : ((1-r)*(1-((j:ℝ)+χ)*r) * ((1-r)⁻¹)^j) * (1-r^2)
      = (((1-r)*(1-((j:ℝ)+χ)*r)) * (1-r^2)) / (1-r)^j := by
    rw [inv_pow]
    ring
  rw [he]
  exact (div_le_iff₀ (pow_pos hb j)).mpr hmain

def normFactor (K : ℤ) (p : ℕ) : ℝ :=
  if hp : p.Prime then
    let _ : Fact p.Prime := ⟨hp⟩
    (1 - 1/(p:ℝ)) * (1 - (legendreSym p (ReciprocalSums.Arithmetic.Local.discZ K):ℝ)/(p:ℝ))
  else 1

def squareLoss (p : ℕ) : ℝ := 1/(p:ℝ)^2

theorem semi_local_upper {K : ℤ} {p : ℕ} (hg : ReciprocalSums.Arithmetic.Local.good K p)
    (s : Finset (Fin 4)) :
    ((1-ReciprocalSums.Arithmetic.Local.semiDensity K s p) * ReciprocalSums.Arithmetic.Local.normalizer p ^ s.card) *
      (1-squareLoss p) ≤ normFactor K p := by
  let _ : Fact p.Prime := ⟨hg.1⟩
  have hp : (19:ℝ) ≤ p := by exact_mod_cast hg.2.1
  have hp0 : (0:ℝ) < p := by linarith
  have hp1 : (p:ℝ)-1 ≠ 0 := by linarith
  have hr : 1/(p:ℝ) < 1 := (div_lt_one hp0).mpr (by linarith)
  have he : 1-ReciprocalSums.Arithmetic.Local.semiDensity K s p =
      (1-1/(p:ℝ))*(1-((s.card:ℝ)+(legendreSym p (ReciprocalSums.Arithmetic.Local.discZ K):ℝ))*(1/(p:ℝ))) := by
    rw [ReciprocalSums.Arithmetic.Local.semiDensity_exact hg]
    field_simp
    ring
  have hn : ReciprocalSums.Arithmetic.Local.normalizer p = (1-1/(p:ℝ))⁻¹ := by
    unfold ReciprocalSums.Arithmetic.Local.normalizer
    field_simp
  have hv : 0 ≤ 1-ReciprocalSums.Arithmetic.Local.semiDensity K s p := by
    linarith [(ReciprocalSums.Arithmetic.Local.semiDensity_bound hg s).2.2]
  rw [he] at hv
  have hh := local_bound s.card (by positivity : 0 ≤ 1/(p:ℝ)) hr
    (ReciprocalSums.Arithmetic.Local.char_cases hg) hv
  simpa [he,hn,squareLoss,normFactor,hg.1,one_div,div_pow,div_eq_mul_inv] using hh

theorem loss_sum (S : Finset ℕ) (hS : ∀ p ∈ S, 19 ≤ p) :
    ∑ p ∈ S, squareLoss p ≤ 1/18 := by
  have he : ∀ p ∈ S, squareLoss p ≤ (1/14:ℝ)*ReciprocalSums.Arithmetic.Local.correctionLoss p := by
    intro p hp
    have h : (19:ℝ) ≤ p := by exact_mod_cast hS p hp
    have h0 : (0:ℝ) < p := by linarith
    have h1 : 0 < (p:ℝ)-1 := by linarith
    unfold squareLoss ReciprocalSums.Arithmetic.Local.correctionLoss
    field_simp
    nlinarith
  calc
    ∑ p ∈ S, squareLoss p ≤ ∑ p ∈ S, (1/14:ℝ)*ReciprocalSums.Arithmetic.Local.correctionLoss p := sum_le_sum he
    _ = (1/14:ℝ) * ∑ p ∈ S, ReciprocalSums.Arithmetic.Local.correctionLoss p := (mul_sum _ _ _).symm
    _ ≤ (1/14:ℝ)*(14/18) := mul_le_mul_of_nonneg_left (ReciprocalSums.Arithmetic.Local.correctionLoss_sum S hS) (by norm_num)
    _ = 1/18 := by norm_num

theorem prod_lower {α : Type*} (S : Finset α) (f : α → ℝ)
    (hf : ∀ p ∈ S, 0 ≤ f p ∧ f p ≤ 1) :
    1 - ∑ p ∈ S, f p ≤ ∏ p ∈ S, (1-f p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have ht : ∀ q ∈ S, 0 ≤ f q ∧ f q ≤ 1 := fun q hq ↦ hf q (mem_insert_of_mem hq)
    obtain ⟨hl,hr⟩ := hf p (mem_insert_self _ _)
    have hs : 0 ≤ ∑ q ∈ S, f q := sum_nonneg fun q hq ↦ (ht q hq).1
    rw [sum_insert hp,prod_insert hp]
    have h := mul_le_mul_of_nonneg_left (ih ht) (sub_nonneg.mpr hr)
    nlinarith [mul_nonneg hl hs]

theorem correction_lower (S : Finset ℕ) (hS : ∀ p ∈ S, 19 ≤ p) :
    (1/2:ℝ) ≤ ∏ p ∈ S, (1-squareLoss p) := by
  have h := prod_lower S squareLoss (fun p hp ↦ by
    have h' : (19:ℝ) ≤ p := by exact_mod_cast hS p hp
    have h0 : (0:ℝ) < p := by linarith
    refine ⟨by unfold squareLoss; positivity, ?_⟩
    unfold squareLoss
    exact (div_le_one (by positivity)).mpr (by nlinarith))
  linarith [loss_sum S hS]

theorem semi_euler_upper {K : ℤ} (S : Finset ℕ) (hS : ∀ p ∈ S, ReciprocalSums.Arithmetic.Local.good K p)
    (s : Finset (Fin 4)) :
    (∏ p ∈ S, (1-ReciprocalSums.Arithmetic.Local.semiDensity K s p)) *
      (∏ p ∈ S, ReciprocalSums.Arithmetic.Local.normalizer p)^s.card ≤ 2 * ∏ p ∈ S, normFactor K p := by
  let A := ∏ p ∈ S, ((1-ReciprocalSums.Arithmetic.Local.semiDensity K s p) * ReciprocalSums.Arithmetic.Local.normalizer p^s.card)
  have ha : 0 ≤ A := prod_nonneg fun p hp ↦ by
    have hv : 0 ≤ 1-ReciprocalSums.Arithmetic.Local.semiDensity K s p := by
      linarith [(ReciprocalSums.Arithmetic.Local.semiDensity_bound (hS p hp) s).2.2]
    have hp' : (19:ℝ) ≤ p := by exact_mod_cast (hS p hp).2.1
    have hp1 : 0 < (p:ℝ)-1 := by linarith
    exact mul_nonneg hv (by unfold ReciprocalSums.Arithmetic.Local.normalizer; positivity)
  have hl := correction_lower S (fun p hp ↦ (hS p hp).2.1)
  have hm : A * (∏ p ∈ S, (1-squareLoss p)) ≤ ∏ p ∈ S, normFactor K p := by
    rw [← prod_mul_distrib]
    refine prod_le_prod₀ ?_ (fun p hp ↦ semi_local_upper (hS p hp) s)
    intro p hp
    have hv : 0 ≤ 1-ReciprocalSums.Arithmetic.Local.semiDensity K s p := by
      linarith [(ReciprocalSums.Arithmetic.Local.semiDensity_bound (hS p hp) s).2.2]
    have hp' : (19:ℝ) ≤ p := by exact_mod_cast (hS p hp).2.1
    have hp1 : 0 < (p:ℝ)-1 := by linarith
    have hc : 0 ≤ 1-squareLoss p := by
      unfold squareLoss
      have hp0 : (0:ℝ) < p := by linarith
      have hh : (1:ℝ)/(p:ℝ)^2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
      linarith
    exact mul_nonneg (mul_nonneg hv (by unfold ReciprocalSums.Arithmetic.Local.normalizer; positivity)) hc
  have hn : A ≤ 2 * ∏ p ∈ S, normFactor K p := by
    nlinarith [mul_le_mul_of_nonneg_left hl ha]
  simpa [A,prod_mul_distrib,prod_pow] using hn

end G5.RootSemiEuler
