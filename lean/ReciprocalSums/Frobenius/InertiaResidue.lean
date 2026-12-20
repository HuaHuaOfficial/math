import ReciprocalSums.Frobenius.InertiaSign

/-! If x belongs to the quadratic fixed ring, y = τx - x transforms
    by the same sign as r. Thus y² and yr are ordinary integers. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.Frobenius
open NumberField Ideal MulAction
open scoped Classical Pointwise
variable {p : ℕ} {r x : ZI} {τ : GI}

theorem difference_sign (hr : r^2=(p:ZI)) (ht : τ • r= -r)
    (hx : ∀ h : stabilizer GI r, h.val • x=x) (g : GI) :
    (g • r=r ∧ g • (τ • x-x)=τ • x-x) ∨
    (g • r= -r ∧ g • (τ • x-x)= -(τ • x-x)) := by
  rw [smul_sub,←mul_smul]
  rcases root_sign hr g with hg|hg
  · refine .inl ⟨hg,?_⟩
    rw [coset_value hx (g*τ) τ (by rw [mul_smul,ht,smul_neg,hg]),
        coset_value hx g 1 (by rw [hg,one_smul]),one_smul]
  refine .inr ⟨hg,?_⟩
  rw [coset_value hx (g*τ) 1 (by rw [mul_smul,ht,smul_neg,hg,neg_neg,one_smul]),
      coset_value hx g τ (hg.trans ht.symm),one_smul,neg_sub]

theorem residue_sign (hp : p.Prime) (hr : r^2=(p:ZI)) (ht : τ • r= -r)
    (hx : ∀ h : stabilizer GI r, h.val • x=x)
    (Q : Ideal ZI) [Q.IsPrime] [CharP (ZI ⧸ Q) p] :
    Ideal.Quotient.mk Q (τ • x)=Ideal.Quotient.mk Q x := by
  let y := τ • x-x
  obtain ⟨a,ha⟩ := int_of_fixed (y*r) (by
    intro g
    rw [i_mul]
    rcases difference_sign hr ht hx g with ⟨h,g'⟩|⟨h,g'⟩ <;>
      simp only [y,h,g',neg_mul_neg])
  obtain ⟨b,hb⟩ := int_of_fixed (y^2) (by
    intro g
    rw [i_pow]
    rcases difference_sign hr ht hx g with ⟨_,g'⟩|⟨_,g'⟩ <;>
      simp only [y,g',neg_sq])
  have he : a^2=b*(p:ℤ) := by
    have e : (a:ZI)^2=(b:ZI)*p := by rw [ha,hb,mul_pow,hr]
    exact_mod_cast e
  have hd := square_divisor hp he
  rw [← sub_eq_zero,← map_sub]
  apply sq_eq_zero_iff.mp
  change Ideal.Quotient.mk Q y ^ 2 = 0
  rw [← map_pow,← hb,map_intCast,CharP.intCast_eq_zero_iff _ p]
  exact hd

end ReciprocalSums.Frobenius
