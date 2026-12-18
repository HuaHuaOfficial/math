import AstraTwistedNorm

/-!
# Recovering the rational scalar in a quadratic square class

For b=u+vt and a nonzero z with z²=Norm b, choose the sign so that
Trace b + 2z is nonzero. Then (b+z)²=b(Trace b+2z). In the second
branch multiply by the conjugate of t before applying this identity.
-/
namespace AstraTwisted
variable {k : Type*} [Field k] [CharZero k] {l u v : k}

theorem scalar_of_norm (hn : quadNorm l u v≠0) (h : IsSquare (quadNorm l u v)) :
    ∃ w : k, w≠0 ∧ Scaled l w 0 u v := by
  obtain ⟨z,hz⟩ := (isSquare_iff_exists_sq _).mp h
  have hz₀ : z≠0 := fun he => hn (by rw [hz,he];ring)
  obtain ⟨r,hr,ht⟩ : ∃ r : k, quadNorm l u v=r^2 ∧ 2*(u+v+r)≠0 := by
    by_cases he : 2*(u+v+z)=0
    · exact ⟨-z,by rw [neg_sq,hz],fun h' => hz₀ (by linear_combination (he-h')/4)⟩
    exact ⟨z,hz,he⟩
  unfold quadNorm at hr
  refine ⟨(2*(u+v+r))⁻¹,inv_ne_zero ht,u+r,v,?_,?_⟩
  · unfold sqU
    rw [mul_zero,zero_mul,sub_zero,inv_mul_eq_div,eq_div_iff ht]
    linear_combination hr
  unfold sqV
  rw [zero_mul,mul_zero,zero_mul,add_zero,add_zero,inv_mul_eq_div,eq_div_iff ht]
  ring

theorem scalar_of_norm_lambda (hl : l≠0) (hn : quadNorm l u v≠0)
    (h : IsSquare (quadNorm l u v/l)) :
    ∃ w : k, w≠0 ∧ Scaled l 0 (2*w) u v := by
  have he : quadNorm l (2*u+l*v) (-u)=l*quadNorm l u v := by unfold quadNorm;ring
  have hs : IsSquare (quadNorm l (2*u+l*v) (-u)) := by
    rw [he,show l*quadNorm l u v=quadNorm l u v/l*l^2 by field_simp]
    exact h.mul (IsSquare.sq _)
  obtain ⟨w,hw,a,c,hu,hv⟩ := scalar_of_norm (he.trans_ne (mul_ne_zero hl hn)) hs
  refine ⟨w/(2*l),div_ne_zero hw (mul_ne_zero (by norm_num) hl),a,c,?_,?_⟩
  · unfold sqV at hv
    unfold sqU
    rw [show 2*(w/(2*l))=w/l by field_simp,mul_div_cancel₀ _ hl]
    linear_combination -hv
  unfold sqU at hu
  unfold sqV at hv ⊢
  rw [show 2*(w/(2*l))=w/l by field_simp]
  linear_combination (norm := (field_simp; ring)) (hu+2*hv)/l

end AstraTwisted
#print axioms AstraTwisted.scalar_of_norm
#print axioms AstraTwisted.scalar_of_norm_lambda
