import ReciprocalSums.TraceDivisibility.Dyad

/-! A dyadic norm estimate valid for two simultaneous square labels.
The only residue calculation is Frobenius in the prime field. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.TraceDivisibility
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.Selmer ReciprocalSums.Diophantine.Cover ReciprocalSums.IntegerRepresentation
open scoped Classical
variable {m ε : ℚ} {p K : ℕ} [hP : Fact p.Prime] {χ : Quad ℚ}


lemma norm_two : ‖(2:ℚ_[2])‖=(1:ℝ)/2 := by
  simpa using (Padic.norm_p (p:=2))

lemma fermat_two {x : ℚ_[2]} (hx : ‖x‖≤1) : ‖x*(x-1)‖≤(1:ℝ)/2 := by
  let u : ℤ_[2] := ⟨x,hx⟩
  have hu : u^2-u ∈ Ideal.span {((2:ℕ):ℤ_[2])^1} := by
    rw [←PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,map_pow,sub_eq_zero]
    exact ZMod.pow_card (p:=2) _
  have he := (PadicInt.norm_le_pow_iff_mem_span_pow _ _).mpr hu
  rw [PadicInt.norm_def,PadicInt.coe_sub,PadicInt.coe_pow] at he
  rw [show x*(x-1)=x^2-x by ring]
  norm_num at he ⊢
  exact he

lemma unit_squares {z : ℚ_[2]} (hz : ‖z‖=1) : ‖z^2-1‖≤(1:ℝ)/8 := by
  have he := fermat_two hz.le
  rw [norm_mul,hz,one_mul] at he
  let u := (z-1)/2
  have hu : ‖u‖≤1 := by
    rw [show u=(z-1)/2 from rfl,norm_div,norm_two]
    exact (div_le_one (by norm_num : (0:ℝ)<1/2)).mpr he
  have hv := fermat_two (x:=u+1) ((Padic.nonarchimedean u 1).trans (max_le hu (by simp)))
  rw [show z^2-1=2^2*((u+1)*(u+1-1)) by unfold u;ring,
    norm_mul,norm_pow,norm_two]
  linarith

lemma nonarch_sub (a b : ℚ_[2]) : ‖a-b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa only [sub_eq_add_neg,norm_neg] using Padic.nonarchimedean a (-b)

lemma dyadic_joint {x : ℚ_[2]} (hs : IsSquare x) (ht : IsSquare (x-1))
    (hx : ‖x‖≤1) : ‖x-1‖≤(1:ℝ)/16 := by
  obtain ⟨a,ha⟩ := (isSquare_iff_exists_sq _).mp hs
  obtain ⟨b,hb⟩ := (isSquare_iff_exists_sq _).mp ht
  have hu : ‖a‖≤1 := by
    rw [ha,norm_pow] at hx
    nlinarith
  have hv : ‖b‖≤1 := by
    have h := (nonarch_sub x 1).trans (max_le hx (by simp))
    rw [hb,norm_pow] at h
    nlinarith
  have hz : ‖a+b‖=1 := by
    refine le_antisymm ((Padic.nonarchimedean _ _).trans (max_le hu hv)) ?_
    calc
      1 = ‖(a+b)*(a-b)‖ := by
        rw [show (a+b)*(a-b)=(1:ℚ_[2]) by linear_combination -ha+hb,norm_one]
      _ ≤ ‖a+b‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) ((nonarch_sub a b).trans (max_le hu hv))
  have hc := unit_squares hz
  rw [show (a+b)^2-1=2*b*(a+b) by linear_combination -ha+hb,
    norm_mul,norm_mul,hz,norm_two] at hc
  rw [hb,norm_pow]
  nlinarith [norm_nonneg b]

lemma sample_dyadic (s : Sample K ε m) : ‖1-(m:ℚ_[2])‖=(1:ℝ)/16 := by
  have h₁ : m≠1 := s.gates.2.1.ne
  have hm : padicValRat 2 (1-m)=4 := by
    obtain ⟨R,M,k,d,p,q,Q,a,b,X,Y,U,V,W,plan,h,hy,hm,rfl⟩ := s
    exact (h.input plan hy hm).f.two
  rw [←Padic.valuation_ratCast,Rat.cast_sub,Rat.cast_one] at hm
  rw [Padic.norm_eq_zpow_neg_valuation (sub_ne_zero.mpr (by exact_mod_cast h₁.symm)),hm]
  norm_num

end ReciprocalSums.TraceDivisibility
