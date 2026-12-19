import ReciprocalSums.LocalFields.OnePrimary

/-! Local inertia for the chosen radical at all odd primes and at
the unramified one of the two dyadic primes. -/

set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.OnePlace
open NumberField Ideal ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.TateModule
open scoped Classical

theorem odd_flip_mem {Q : Ideal ZI} [hQ : Q.IsPrime] {g : GI} {y : ZI}
    (ho : (2:ZI) ∉ Q) (hg : ∀ x : ZI, Ideal.Quotient.mk Q (g • x)=Ideal.Quotient.mk Q x)
    (h : g • y= -y) : y∈Q := by
  have h₁ := Ideal.Quotient.eq.mp (hg y).symm
  rw [h,sub_neg_eq_add,←two_mul] at h₁
  exact (hQ.mem_or_mem h₁).resolve_left ho

namespace PrimaryPair
variable {d : ℕ} {a b : ℤ} {δ ω y z : ZI} {c : GI}
  (P : PrimaryPair d a b δ ω y)
include P

theorem nonzero_mod (Q : Ideal ZI) [hQ : Q.IsPrime] (h2 : (2:ZI) ∈ Q)
    (hω : 1-ω ∈ Q) : y∉Q := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp P.am.symm
  have h : (a:ZI)-1=4*k := by exact_mod_cast hk
  have he : y^2=ω+2*k := by
    apply mul_left_cancel₀ (by norm_num : (2:ZI)≠0)
    linear_combination P.eq - P.omega + h
  intro hy
  apply hQ.ne_top
  apply (Ideal.eq_top_iff_one _).mpr
  have hu := Q.pow_mem_of_mem hy 2 (by decide)
  rw [he] at hu
  simpa using Q.add_mem hω (Q.sub_mem hu (Q.mul_mem_right (k:ZI) h2))

theorem primary_four (hc : c ∉ base δ) : (4:ZI) ∣ (y^3)^2-(y^2)^2 := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp P.am.symm
  obtain ⟨j,hj⟩ := Int.modEq_iff_dvd.mp P.bm.symm
  have h : (a:ZI)-1=4*k := by exact_mod_cast hk
  have h' : (b:ZI)=4*j := by rw [sub_zero] at hj;exact_mod_cast hj
  have he : y^2*(c • y)^2=8*(j:ZI)^2 := by
    have hp := P.product_sq hc
    rw [h',mul_pow y] at hp
    apply mul_left_cancel₀ (by norm_num : (2:ZI)≠0)
    linear_combination hp
  refine ⟨y^2*(y^2*k-2*(j:ZI)^2),?_⟩
  linear_combination y^4 * P.sum_sq hc + y^4 * h - y^2 * he

theorem product_fixed (hc : c ∉ base δ) (hz : z^2=2) {u : GI} (hu : u • z=z) :
    u • (y*(c • y))=y*(c • y) := by
  apply mul_left_cancel₀ (by norm_num : (2:ZI)≠0)
  rw [show (2:ZI)*(u • (y*(c • y)))=u • (2*(y*(c • y))) by
    rw [i_mul u 2,show u • (2:ZI)=2 from i_nat _ 2]]
  rcases P.product_sign hc hz with h|h <;> rw [h] <;>
    simp only [smul_neg,i_mul,i_int,hu]

theorem unramified (hc : c ∉ base δ) (hz : z^2=2)
    (g : base δ) (hg : g ∈ Localized (base δ) ω) : g.val • y=y := by
  have he := P.fixed_sq g
  rw [i_pow] at he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · exact h
  obtain ⟨Q,hQ,hw,hu⟩ := hg
  by_cases h2 : (2:ZI) ∈ Q
  · have ht : g.val • y^3= -(y^3) := by rw [i_pow,h];ring
    have hy := half_flip hu (P.fixed_sq g) ht (P.primary_four hc)
    exact False.elim (P.nonzero_mod Q h2 (hw.resolve_left (not_not.mpr h2))
      (hQ.mem_of_pow_mem _ hy))
  have hgz : g.val • z=z := by
    rcases root_sign (p:=2) hz g.val with ht|ht
    · exact ht
    apply False.elim
    apply h2
    rw [←hz]
    exact Q.pow_mem_of_mem (odd_flip_mem h2 hu ht) _ (by decide)
  have hv : g.val • (c • y)= -(c • y) := by
    have hp := P.product_fixed hc hz hgz
    rw [i_mul,h,neg_mul,neg_eq_iff_eq_neg,←mul_neg] at hp
    exact mul_left_cancel₀ (P.ne_zero hc) hp
  have hy := odd_flip_mem h2 hu h
  have hy' := odd_flip_mem h2 hu hv
  have ha : (a:ZI) ∈ Q := by
    rw [←P.sum_sq hc]
    exact Q.add_mem (Q.pow_mem_of_mem hy _ (by decide)) (Q.pow_mem_of_mem hy' _ (by decide))
  have hb : (b:ZI) ∈ Q := by
    apply hQ.mem_of_pow_mem 2
    rw [←P.product_sq hc]
    exact Q.mul_mem_left _ (Q.pow_mem_of_mem (Q.mul_mem_right _ hy) _ (by decide))
  exact False.elim (P.coprime Q ha hb)

end PrimaryPair
end ReciprocalSums.OnePlace
