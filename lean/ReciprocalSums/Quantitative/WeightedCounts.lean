import ReciprocalSums.Quantitative.Comparison

open scoped Classical NumberField
open ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice ReciprocalSums.Buchstab Finset Filter
open ReciprocalSums.Diophantine.Raw ReciprocalSums.Diophantine.Rectangle

noncomputable section
namespace ReciprocalSums.CrossKai
variable {κ : ℕ}
open ReciprocalSums.Transference ReciprocalSums.Count

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 4000

variable {E : Type} [Field E] [NumberField E]

/-- Preserve a uniform margin in the κ-row comparison.  The normalization
contains two powers of the logarithm for each row. -/
theorem save_margin (q X : ℕ) (W C F A T : ℝ)
    (hx : 1 < X) (hlog : 216 * (κ:ℝ) < W * Real.log X)
    (hU : (256/3 / (q:ℝ)) * C ≤ W / 108)
    (hM : W*(X:ℝ)^2/18 ≤ 3 * Real.log X * (Real.log X ^ 2)^κ * A)
    (hs : T ≤ (256/3 / (q:ℝ)) * (C*(X:ℝ)^2 / (Real.log X)^(2*κ+1)))
    (hF : A - (κ:ℝ)*((X:ℝ)^2/(Real.log X)^(2*κ+2)) ≤ F) :
    W / 216 * (X:ℝ)^2 / (Real.log X)^(2*κ+1) ≤ F - T := by
  have hl := Real.log_pos (show (1:ℝ)<X by exact_mod_cast hx)
  have ht : T * (Real.log X)^(2*κ+1) ≤ W/108 * (X:ℝ)^2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hU (sq_nonneg (X:ℝ)))
    rw [mul_assoc,← le_div_iff₀ (pow_pos hl (2*κ+1)),mul_div_assoc]
    exact hs
  have hb := mul_lt_mul_of_pos_right hlog (by positivity : (0:ℝ)<(X:ℝ)^2)
  rw [le_sub_iff_add_le]
  refine le_trans ?_ hF
  rw [show 2*κ+2 = 2*κ+1+1 by omega,pow_succ _ (2*κ+1)]
  rw [pow_succ _ (2*κ)] at ht ⊢
  rw [←pow_mul] at hM
  field_simp
  nlinarith only [hb,mul_le_mul_of_nonneg_left ht hl.le,
    mul_le_mul_of_nonneg_left hM hl.le]

/-- No multiplicity factor is lost in passing from ideal mass to generators. -/
theorem prime_support_count {M z : ℕ} {c : Ideal (𝓞 E)} {S : Finset (𝓞 E)}
    {f : 𝓞 E → ℂ} {U : ℝ} (hc : c ≠ 0) (hu : 0 ≤ U)
    (hb : ∀ α ∈ S, (f α).re ≤ U) :
    ∃ A : Finset (𝓞 E), (∀ α ∈ A, α ∈ S ∧ f α ≠ 0 ∧
      ∃ I : Ideal (𝓞 E), Prime I ∧ gen α = c * I) ∧
    (target M z (targetWeight S f c)).re - semiMass M z (targetWeight S f c)
      ≤ A.card * U := by
  let P := (ReciprocalSums.Buchstab.box (𝓞 E) M).filter (fun I => Prime I)
  let good := fun α => f α ≠ 0 ∧ ∃ I ∈ P, gen α = c * I
  refine ⟨S.filter good, ?_, ?_⟩
  · intro α hα
    obtain ⟨hs,hn,I,hi,hg⟩ := mem_filter.mp hα
    exact ⟨hs,hn,I,(mem_filter.mp hi).2,hg⟩
  calc
    _ ≤ ∑ I ∈ P, (targetWeight S f c I).re := by
      unfold P target semiMass
      rw [Complex.re_sum,← sum_sub_distrib, sum_filter]
      apply sum_le_sum
      intro I _
      by_cases hp : Prime I
      · simp only [ReciprocalSums.Buchstab.mainWeight,hp,true_or,ite_true,mul_one]
        apply sub_le_self; split <;> positivity
      · by_cases hs : semi z I
        · simpa [ReciprocalSums.Buchstab.mainWeight,hp,hs,sub_nonpos] using Complex.re_le_norm (targetWeight S f c I)
        · simp [ReciprocalSums.Buchstab.mainWeight,hp,hs]
    _ = ∑ α ∈ S, ∑ I ∈ P, if gen α = c*I then (f α).re else 0 := by
      rw [sum_comm (s := S)]
      apply sum_congr rfl
      intro I _
      rw [targetWeight,Complex.re_sum,sum_filter]
    _ ≤ ∑ α ∈ S, if good α then U else 0 := by
      apply sum_le_sum
      intro α hα
      by_cases hf : f α = 0
      · simp [good,hf]
      by_cases hi : ∃ I ∈ P, gen α = c * I
      · have hg : good α := ⟨hf,hi⟩
        obtain ⟨I,hi,he⟩ := hi
        rw [ite_eq_left hg, sum_eq_single_of_mem I hi, ite_eq_left he]
        · exact hb α hα
        intro J _ hn
        exact ite_eq_right fun he' => hn (mul_left_cancel₀ hc (he'.symm.trans he))
      · rw [sum_eq_zero (fun I hI => ite_eq_right (fun he => hi ⟨I,hI,he⟩))]
        exact ite_nonneg hu le_rfl
    _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul]

theorem remove_logs {X m : ℕ} {W : ℝ} (hl : 0 < Real.log X)
    (h : W/216 * (X:ℝ)^2 / (Real.log X)^(2*κ+1) ≤ m * (2/Real.log X)^κ) :
    W/(216 * 2^κ) * (X:ℝ)^2 ≤ m * Real.log X ^ (κ+1) := by
  rw [show 2*κ+1 = κ+(κ+1) by omega,pow_add,div_pow] at h
  field_simp at h ⊢
  linarith only [h]

/-- Transfer the bound to the physical scale, using H ≤ B and X = H B. -/
theorem rescale (H B X m : ℕ) (c : ℝ)
    (hh : 0 < H) (hc : 0 < c) (hb : H ≤ B)
    (he : H * B = X) (hs : c * (X:ℝ)^2 ≤ m * Real.log X ^ (κ+1)) :
    c / (2:ℝ)^(κ+1) * (B:ℝ)^2 ≤ m * Real.log B ^ (κ+1) := by
  have h₁ : B ≤ X := he ▸ Nat.le_mul_of_pos_left B hh
  have h₂ : X ≤ B^2 := by rw [←he,sq]; exact Nat.mul_le_mul_right B hb
  have hx : (0:ℝ) < X := by exact_mod_cast (hh.trans_le hb).trans_le h₁
  have hl : Real.log X ≤ 2 * Real.log B := by
    have hh' := Real.log_le_log hx (show (X:ℝ) ≤ (B:ℝ)^2 by exact_mod_cast h₂)
    rwa [Real.log_pow,Nat.cast_ofNat] at hh'
  have hb₀ := Real.log_nonneg (show (1:ℝ) ≤ X by exact_mod_cast (hh.trans_le hb).trans_le h₁)
  have hi := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg B) (Nat.cast_le.mpr h₁) 2) hc.le).trans
    (hs.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb₀ hl (κ+1)) (Nat.cast_nonneg m)))
  rw [mul_pow] at hi
  field_simp
  linarith only [hi]

theorem row_peak_identity (C x w z : ℝ) (hw : 0 < w) (hz : 0 < z) :
    C * (2/(w*z))^κ * x^2 / z^(κ+1) =
    ((2:ℝ)^κ*C*w^(κ+1)) * x^2 / (w*z)^(2*κ+1) := by
  rw [show 2*κ+1 = κ + (κ+1) by omega,pow_add (w*z),mul_pow w z (κ+1),div_pow]
  field_simp

end ReciprocalSums.CrossKai
