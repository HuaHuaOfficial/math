import RootJointBase

set_option autoImplicit false
noncomputable section
namespace G5.RootJoint
open AstraSelmer

theorem switch_fixed (σ τ : Γ ℚ) (x : Ω ℚ) (h : σ (τ x)=τ (σ x)) :
    switch σ τ x=x := by
  apply σ.injective
  apply τ.injective
  rw [switch_apply,h]

theorem switch_negated (σ τ : Γ ℚ) (x : Ω ℚ) (h : σ (τ x)= -(τ (σ x))) :
    switch σ τ x= -x := by
  apply σ.injective
  apply τ.injective
  rw [switch_apply,map_neg,map_neg,h]

theorem switch_product_fixed (σ τ : Γ ℚ) {u : Ω ℚ} (hu : u≠0)
    (ht : τ u=u ∨ τ u= -u) (hp : τ (u*σ u)=u*σ u) : switch σ τ u=u := by
  apply switch_fixed
  rw [map_mul] at hp
  rcases ht with ht|ht
  · rw [ht] at hp
    rw [ht,(mul_left_cancel₀ hu hp)]
  · rw [ht,neg_mul] at hp
    have he : τ (σ u)= -(σ u) :=
      mul_left_cancel₀ hu (by simpa only [mul_neg] using neg_eq_iff_eq_neg.mp hp)
    rw [ht,map_neg,he]

theorem switch_product_negated (σ τ : Γ ℚ) {u : Ω ℚ} (hu : u≠0)
    (ht : τ u=u ∨ τ u= -u) (hp : τ (u*σ u)= -(u*σ u)) : switch σ τ u= -u := by
  apply switch_negated
  rw [map_mul] at hp
  rcases ht with ht|ht
  · rw [ht] at hp
    have he : τ (σ u)= -(σ u) := mul_left_cancel₀ hu (by simpa only [mul_neg] using hp)
    rw [ht,he,neg_neg]
  · rw [ht,neg_mul,neg_inj] at hp
    rw [ht,map_neg,(mul_left_cancel₀ hu hp)]

theorem quartic_fixed_conjugate {m : ℚ} {r s w : Ω ℚ} (σ τ : Γ ℚ)
    (hm : m≠1) (hr : r^2=ι ℚ m) (hs : s^2=ι ℚ (1-m)) (hw : w^2=2*(1+r))
    (h₂ : σ s=s) (h₃ : σ w=w) : σ (τ w)=τ w := by
  have hn : w≠0 := by
    intro h
    have he : r= -1 := by linear_combination -hw/2 + w*h/2
    apply hm
    apply (ι ℚ).injective
    rw [←hr,he,map_one]
    ring
  have htr : (τ r)^2=r^2 := by rw [←map_pow,hr,AlgEquiv.commutes]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp htr with h|h
  · have htw : (τ w)^2=w^2 := by rw [←map_pow,hw,map_mul,map_add,map_one,map_ofNat,h]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp htw with he|he <;> rw [he] <;> simp [h₃]
  have hp : (τ w*w)^2=(2*s)^2 := by
    rw [mul_pow,←map_pow,hw,map_mul,map_add,map_ofNat,map_one,h,mul_pow,hs,map_sub,map_one,←hr]
    ring
  have hf : σ (τ w*w)=τ w*w := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hp with he|he <;> rw [he] <;> simp [map_ofNat,h₂]
  rw [map_mul,h₃] at hf
  exact mul_right_cancel₀ hn hf

theorem switch_keeps_quartic {m : ℚ} {r s w : Ω ℚ} (σ τ : Γ ℚ)
    (hm : m≠1) (hr : r^2=ι ℚ m) (hs : s^2=ι ℚ (1-m)) (hw : w^2=2*(1+r))
    (h₁ : σ r=r) (h₂ : σ s=s) : switch σ τ w=w := by
  apply switch_fixed
  have he : (σ w)^2=w^2 := by rw [←map_pow,hw,map_mul,map_add,map_ofNat,map_one,h₁]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · rw [h,quartic_fixed_conjugate σ τ hm hr hs hw h₂ h]
  · rw [h,map_neg,quartic_conjugate σ τ hm hr hs hw h₂ h]

end G5.RootJoint
#print axioms G5.RootJoint.switch_product_fixed
#print axioms G5.RootJoint.switch_product_negated
#print axioms G5.RootJoint.switch_keeps_quartic
