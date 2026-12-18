import AstraInertiaSign

/-! Character switches for i and √2, and an elementary commutation
    calculation for their quartic extension. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraFrob
open NumberField Ideal MulAction
open scoped Classical Pointwise commutatorElement
variable {p : ℕ} {i s t x y : ZI}

theorem neg_sign (hx : x^2= -(p:ZI)) (g : GI) :
    g • x=x ∨ g • x= -x := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← i_pow,hx,smul_neg,i_nat]

theorem neg_flip (hp : 0<p) (hx : x^2= -(p:ZI)) : ∃ g : GI, g • x= -x := by
  by_contra! hn
  obtain ⟨a,ha⟩ := int_of_fixed x (fun g => (neg_sign hx g).resolve_right (hn g))
  have he : a^2= -(p:ℤ) := by
    rw [← ha] at hx
    apply Int.cast_injective (α:=ZI)
    push_cast
    exact hx
  have h : (0:ℤ)<p := by exact_mod_cast hp
  nlinarith [sq_nonneg a]

theorem flip_right (hx : ∀ g : GI, g • x=x ∨ g • x= -x)
    (hy : ∀ g : GI, g • y=y ∨ g • y= -y) (hn : x*y≠0)
    (ha : ∃ a : GI, a • y= -y) (hb : ∃ b : GI, b • (x*y)= -(x*y)) :
    ∃ g : GI, g • x=x ∧ g • y= -y := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  rcases hx a with h|h
  · exact ⟨a,h,ha⟩
  have hne : x*y≠ -(x*y) := by
    intro e
    exact hn (by apply (mul_eq_zero.mp (show (2:ZI)*(x*y)=0 by linear_combination e)).resolve_left;norm_num)
  rw [i_mul] at hb
  rcases hx b with h₁|h₁ <;> rcases hy b with h₂|h₂
  · exact (hne (by rwa [h₁,h₂] at hb)).elim
  · exact ⟨b,h₁,h₂⟩
  · exact ⟨a*b,by rw [mul_smul,h₁,smul_neg,h,neg_neg],by rw [mul_smul,h₂,ha]⟩
  exact (hne (by rwa [h₁,h₂,neg_mul_neg] at hb)).elim

theorem switch_pair (hi : i^2= -1) (hs : s^2=2) :
    (∃ a : GI, a • i=i ∧ a • s= -s) ∧ (∃ b : GI, b • i= -i ∧ b • s=s) := by
  have hi' : i^2= -((1:ℕ):ZI) := by simpa
  have hs' : s^2=((2:ℕ):ZI) := by simpa
  have h : (i*s)^2= -((2:ℕ):ZI) := by rw [mul_pow,hi,hs'];ring
  have hn : i*s≠0 := by intro e;rw [e] at h;norm_num at h
  refine ⟨flip_right (neg_sign hi') (root_sign hs') hn
    (root_flip Nat.prime_two hs') (neg_flip (by decide) h),?_⟩
  rw [mul_comm] at h hn
  obtain ⟨b,hb,hb'⟩ := flip_right (root_sign hs') (neg_sign hi') hn
    (neg_flip (by decide) hi') (neg_flip (by decide) h)
  exact ⟨b,hb',hb⟩

theorem quartic_comm (hi : i^2= -1) (ht : t^2=s) {a b : GI}
    (ha : a • s= -s) (hbi : b • i= -i) (hbs : b • s=s) :
    ⁅a⁻¹,b⁻¹⁆ • t= -t := by
  have hx : (a • t)^2=(i*t)^2 := by rw [←i_pow,ht,ha,mul_pow,hi,ht,neg_one_mul]
  have hy : (b • t)^2=t^2 := by rw [←i_pow,ht,hbs]
  have he : a • (b • t)= -(b • (a • t)) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx with h|h <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with k|k <;>
        simp only [k,h,smul_neg,i_mul,hbi,neg_mul,mul_neg,neg_neg]
  have hz : ⁅a⁻¹,b⁻¹⁆=(b*a)⁻¹*(a*b) := by
    rw [commutatorElement_def,inv_inv,inv_inv,_root_.mul_inv_rev,mul_assoc (a⁻¹*b⁻¹)]
  rw [hz,mul_smul,mul_smul,he,smul_neg,←mul_smul b a,inv_smul_smul]

end G5.AstraFrob
#print axioms G5.AstraFrob.switch_pair
#print axioms G5.AstraFrob.quartic_comm

