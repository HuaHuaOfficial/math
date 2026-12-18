import AstraOneBit

/-! The cyclic quartic radical inside the rational real cyclotomic
tower, using the action on w² = 2 + √2 only. -/

set_option autoImplicit false
noncomputable section
namespace G5.AstraOnePlace
open NumberField Ideal MulAction AstraFrob AstraRay AstraTate
open scoped Classical
variable {z w : ZI} {g : GI}

theorem twin_ne (hz : z^2=2) (hw : w^2=2+z) : w≠0 := by
  intro e
  rw [e] at hw
  have he : z= -2 := by linear_combination -hw
  rw [he] at hz
  norm_num at hz

theorem twin_product (hz : z^2=2) (hw : w^2=2+z) (h : g • z= -z) :
    w*(g • w)=z ∨ w*(g • w)= -z := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [mul_pow,←i_pow,hw,smul_add,show g • (2:ZI)=2 from i_nat _ 2,h]
  linear_combination -2 * hz

theorem twin_cycle (hz : z^2=2) (hw : w^2=2+z) (h : g • z= -z) :
    g^2 • w= -w := by
  have he : g • (w*(g • w))= -(w*(g • w)) := by
    rcases twin_product hz hw h with a|a <;> rw [a] <;> simp only [smul_neg,h]
  rw [i_mul,←mul_smul,←sq,←neg_mul,mul_comm (-w)] at he
  have hn : g • w ≠ 0 := by
    intro e
    apply twin_ne hz hw
    simpa using congrArg (fun x : ZI => g⁻¹ • x) e
  exact mul_left_cancel₀ hn he

theorem twin_fixed (hw : w^2=2+z) (h : g • w=w) : g • z=z := by
  have he : g • w^2=w^2 := by rw [i_pow,h]
  rwa [hw,smul_add,show g • (2:ZI)=2 from i_nat _ 2,add_right_inj] at he

theorem twin_conj (hz : z^2=2) (hw : w^2=2+z) (h : g • w=w) (u : GI) :
    g • (u • w)=u • w := by
  have he := twin_fixed hw h
  rcases root_sign (p:=2) hz u with hu|hu
  · have hh : (u • w)^2=w^2 := by
      rw [←i_pow,hw,smul_add,show u • (2:ZI)=2 from i_nat _ 2,hu]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with e|e <;> rw [e] <;> simp only [h,smul_neg]
  have ha : g • (w*(u • w))=w*(u • w) := by
    rcases twin_product hz hw hu with e|e <;> rw [e] <;> simp only [he,smul_neg]
  rw [i_mul,h] at ha
  exact mul_left_cancel₀ (twin_ne hz hw) ha

theorem twin_normal (hz : z^2=2) (hw : w^2=2+z) : (base w).Normal := by
  constructor
  intro x hx y
  change (y*x*y⁻¹) • w=w
  rw [mul_smul,mul_smul,twin_conj hz hw (show x • w=w from hx),smul_inv_smul]

theorem twin_exponent (hz : z^2=2) (hw : w^2=2+z) (u : GI) : u^4 ∈ base w := by
  have h : u^2 • z=z := by
    rcases root_sign (p:=2) hz u with e|e <;> rw [sq,mul_smul] <;> simp [e]
  have he : (u^2 • w)^2=w^2 := by
    rw [←i_pow,hw,smul_add,show u^2 • (2:ZI)=2 from i_nat _ 2,h]
  change u^4 • w=w
  rw [show u^4=u^2*u^2 by group,mul_smul]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with e|e <;> simp [e]

theorem twin_real (hz : z^2=2) (hw : w^2=2+z) (h : g^2=1) :
    g • w=w := by
  have he : (g • w)^2=w^2 := by
    rw [←i_pow,hw,smul_add,show g • (2:ZI)=2 from i_nat _ 2,fixed_twin h hz]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with a|a
  · exact a
  obtain ⟨v,hv⟩ := ZI_pow (p:=2) (2+w)
  let t := v*(g • v)
  have hh : t^2=2-z := by
    dsimp only [t]
    rw [mul_pow,←i_pow,hv,smul_add,show g • (2:ZI)=2 from i_nat _ 2,a]
    linear_combination -hw
  have htw : (t*w)^2=z^2 := by
    rw [mul_pow,hh,hw]
    linear_combination -2 * hz
  have h1 : g • (t*w)=t*w := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp htw with e|e <;>
      rw [e] <;> simp only [fixed_twin h hz,smul_neg]
  have ht : g • t=t := by
    dsimp only [t]
    rw [i_mul,←mul_smul,←sq,h,one_smul,mul_comm]
  have ht' : t≠0 := by intro e;rw [e,zero_mul,hz] at htw;norm_num at htw
  rw [i_mul,ht] at h1
  exact mul_left_cancel₀ ht' h1

theorem twin_odd {p : ℕ} (hz : z^2=2) (hw : w^2=2+z)
    (ho : ¬p∣2) (hg : AtInertia p g) : g • w=w := by
  apply hg.root ho ho
  · refine ⟨w*(2-z),?_⟩
    rw [←mul_assoc,←sq,hw]
    norm_num
    linear_combination hz
  rw [hw,smul_add,show g • (2:ZI)=2 from i_nat _ 2,hg.rational ho ho 1 hz]

end G5.AstraOnePlace
#print axioms G5.AstraOnePlace.twin_cycle
#print axioms G5.AstraOnePlace.twin_real
#print axioms G5.AstraOnePlace.twin_odd

