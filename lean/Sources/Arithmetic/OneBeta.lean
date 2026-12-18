import AstraOneDetector

/-! Transfer the one-place radical from the companion quadratic
field to the norm generator in the fixed real quadratic field. -/

set_option autoImplicit false
noncomputable section
namespace G5.AstraOnePlace
open NumberField Ideal AstraFrob AstraRay AstraTate
open scoped Classical

namespace PrimaryPair
variable {d : ℕ} {a b : ℤ} {δ ω y z v : ZI} {c : GI}
  (P : PrimaryPair d a b δ ω y)
include P

theorem beta_ne (hz : z^2=2) : (a:ZI)+b*z≠0 := by
  have h : ((a:ZI)+b*z)*((a:ZI)-b*z)= -(d:ZI) := by
    linear_combination P.norm_zi - (b:ZI)^2 * hz
  intro e
  rw [e,zero_mul] at h
  exact (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr P.prime.ne_zero : (d:ZI)≠0)) h.symm

theorem beta_prod (hz : z^2=2) (hv : v^2=(a:ZI)+b*z) :
    (2*(y*v))^2=((a:ZI)+b*z+δ)^2 := by
  rw [mul_pow,mul_pow y,hv]
  linear_combination 2*((a:ZI)+b*z)*P.eq + P.norm_zi - P.root - (b:ZI)^2 * hz

theorem beta_equiv (hc : c ∉ base δ) (hz : z^2=2) (hv : v^2=(a:ZI)+b*z)
    (g : base δ) (hg : g.val • z=z) :
    g.val • y=y ↔ g.val • v=v := by
  have hv0 : v≠0 := fun h => P.beta_ne hz (by rw [←hv,h];norm_num)
  have hh : g.val • (2*(y*v))=2*(y*v) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (P.beta_prod hz hv) with h|h <;>
      rw [h] <;> simp only [smul_neg,smul_add,i_int,i_mul,hg,show g.val • δ=δ from g.property]
  rw [i_mul,show g.val • (2:ZI)=2 from i_nat _ 2,i_mul] at hh
  have h := mul_left_cancel₀ (by norm_num : (2:ZI)≠0) hh
  constructor
  · intro hy
    rw [hy] at h
    exact mul_left_cancel₀ (P.ne_zero hc) h
  intro hv'
  rw [hv'] at h
  exact mul_right_cancel₀ hv0 h

end PrimaryPair

theorem OneSide.second_beta {d : ℕ} {a b : ℤ} {δ ω y v w : ZI}
    [hn : (base δ).Normal] (A : OneSide δ ω)
    (P : PrimaryPair d a b δ ω y) (hw : w^2=2+A.z)
    (hv : v^2=(a:ZI)+b*A.z) (g : base δ) :
    shave 2 (A.character g)=1 ↔
      g.val • A.z=A.z ∧ (g.val • w=w ↔ g.val • v=v) := by
  rw [A.second_radical P hw]
  exact and_congr_right fun hg => iff_congr Iff.rfl (P.beta_equiv A.outside A.z_sq hv g hg)

end G5.AstraOnePlace
#print axioms G5.AstraOnePlace.PrimaryPair.beta_equiv
#print axioms G5.AstraOnePlace.OneSide.second_beta

