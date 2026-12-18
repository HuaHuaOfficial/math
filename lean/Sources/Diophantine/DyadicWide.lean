import DotsDyadicList

/-! Wide receiver for the two standard nonsquare tests. All corner
heights are unrestricted above; the only numerical cap on μ is the
fixed constant 1/4, independent of N. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace DotsExact
open Reciprocal
variable {m w z t d : ℚ}

lemma corner_gate (_hd : 0<d) (hd' : d<1/14)
    (hw : w^2≤m) (hz : z^2≤m) (hm : m<1/4)
    (hr : (1-w^2)*(1-z^2)=1-m) : 4*d < corner d w z := by
  have h₁ : -(1/2:ℚ)<w := by nlinarith [sq_nonneg (w+1/2)]
  have h₂ : -(1/2:ℚ)<z := by nlinarith [sq_nonneg (z+1/2)]
  have h₃ : (1-w)*(1-z)≤9/4 := by
    nlinarith [mul_nonneg (show 0≤1-w by nlinarith [sq_nonneg (w-1/2)])
      (show 0≤z+1/2 by linarith)]
  have h₄ : 0 < (1+w)*(1+z) := mul_pos (by linarith) (by linarith)
  have h₅ : 1/3 < (1+w)*(1+z) := by
    linarith [mul_le_mul_of_nonneg_left h₃ h₄.le]
  unfold corner
  rw [mul_assoc]
  linarith [mul_lt_mul_of_pos_left h₅ (show 0<1-d by linarith)]

lemma corner_sep (hn : ¬IsSquare m) (hs : ¬IsSquare (1-m))
    (hr : (1-w^2)*(1-z^2)=1-m) :
    w ≠ 0 ∧ z ≠ 0 ∧ w+z ≠ 0 ∧ w-z ≠ 0 := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro rfl
    exact hn ⟨z,by linarith⟩
  · rintro rfl
    exact hn ⟨w,by linarith⟩
  · intro e
    rw [show z= -w by linarith,neg_sq] at hr
    exact hs ⟨_,hr.symm⟩
  · intro e
    rw [sub_eq_zero.mp e] at hr
    exact hs ⟨_,hr.symm⟩

def WidePoint (K : ℚ) : Prop :=
  ∃ t m x y : ℚ, 14<t ∧ m<1/4 ∧ ¬IsSquare m ∧ ¬IsSquare (1-m) ∧
    (1-m)*(t-1)*(K-t)=16*t ∧ x<0 ∧ y^2=x*(x^2+2*(1+m)*x+(1-m)^2)

theorem wide_five {N : ℕ} (src : WidePoint (4*((N:ℚ)+5))) : Solves 5 N := by
  obtain ⟨t,m,x,y,ht,hm,hn,hns,hF,hx,hxy⟩ := src
  let d := 1/t
  have ht₀ : 0<t := by linarith
  have hd : 0<d := by unfold d;positivity
  have hd' : d<1/14 := by unfold d;rw [div_lt_div_iff₀ ht₀ (by norm_num)];linarith
  have hlow : 0<1-d := by linarith
  have hm1 : m<1 := by linarith
  obtain ⟨w,z,hw,hz,hr⟩ := negative_to_rectangle m x y hm1 hx hxy
  obtain ⟨hw₀,hz₀,hp,hn'⟩ := corner_sep hn hns hr
  have h₁ := corner_gate hd hd' hw hz hm hr
  have h₂ := corner_gate hd hd' hw (z:=-z) (by rwa [neg_sq]) hm (by rwa [neg_sq])
  have h₃ := corner_gate hd hd' (w:=-w) (by rwa [neg_sq]) hz hm (by rwa [neg_sq])
  have h₄ := corner_gate hd hd' (w:=-w) (z:=-z) (by rwa [neg_sq]) (by rwa [neg_sq])
    hm (by rwa [neg_sq,neg_sq])
  have h5 : 0<4*d := by positivity
  have hpos : 0 < 1+w := by nlinarith [sq_nonneg (w+1)]
  have hneg : 0 < 1-w := by nlinarith [sq_nonneg (w-1)]
  have hzpos : 0 < 1+z := by nlinarith [sq_nonneg (z+1)]
  have hzneg : 0 < 1-z := by nlinarith [sq_nonneg (z-1)]
  refine DotsDyadic.of_written (h5.trans h₁) (h5.trans h₂) (h5.trans h₃) (h5.trans h₄)
    h5 ?_ ?_ ?_ h₁.ne' ?_ ?_ h₂.ne' ?_ h₃.ne' h₄.ne' ?_ ?_
  · exact sub_ne_zero.mp (by
      rw [show corner d w z-corner d w (-z) = 2*(1-d)*(1+w)*z by unfold corner;ring]
      exact mul_ne_zero (by positivity) hz₀)
  · exact sub_ne_zero.mp (by
      rw [show corner d w z-corner d (-w) z = 2*(1-d)*(1+z)*w by unfold corner;ring]
      exact mul_ne_zero (by positivity) hw₀)
  · exact sub_ne_zero.mp (by
      rw [show corner d w z-corner d (-w) (-z) = 2*(1-d)*(w+z) by unfold corner;ring]
      exact mul_ne_zero (by positivity) hp)
  · exact sub_ne_zero.mp (by
      rw [show corner d w (-z)-corner d (-w) z = 2*(1-d)*(w-z) by unfold corner;ring]
      exact mul_ne_zero (by positivity) hn')
  · exact sub_ne_zero.mp (by
      rw [show corner d w (-z)-corner d (-w) (-z) = 2*(1-d)*(1-z)*w by unfold corner;ring]
      exact mul_ne_zero (by positivity) hw₀)
  · exact sub_ne_zero.mp (by
      rw [show corner d (-w) z-corner d (-w) (-z) = 2*(1-d)*(1-w)*z by unfold corner;ring]
      exact mul_ne_zero (by positivity) hz₀)
  · unfold corner
    ring
  · rw [corner_sum d w z hlow (hw.trans_lt hm1) (hz.trans_lt hm1),hr]
    have hpu : 0 < 1-m := by linarith
    have hF' : (1-d)*(1-m)*(4*((N:ℚ)+5)-t)=16 := by
      unfold d
      field_simp
      linear_combination hF
    rw [show 4/((1-d)*(1-m)) = (4*((N:ℚ)+5)-t)/4 by
      apply (div_eq_iff (mul_pos hlow hpu).ne').mpr
      linear_combination -hF'/4]
    unfold d
    field_simp
    ring

theorem full_of_wide (src : ∀ N : ℕ, 3≤N → WidePoint (4*((N:ℚ)+5))) : Full := by
  apply original_iff_full.mp
  apply original_iff.mpr
  intro N hN
  induction N,hN using Nat.le_induction with
  | base => exact solves_two 5 le_rfl
  | succ N h _ => exact wide_five (src (N+1) (by omega))

end DotsExact
#check DotsExact.full_of_wide
#print axioms DotsExact.wide_five
#print axioms DotsExact.full_of_wide
