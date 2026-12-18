import AstraOneBase

/-! An actual complex conjugation and a second automorphism over K
with the two rational quadratic-character test signs. -/

set_option autoImplicit false
noncomputable section
namespace G5.AstraOnePlace
open NumberField AstraFrob
open scoped Classical ComplexConjugate
variable {δ i z : ZI} {d : ℕ}

theorem conjugator :
    ∃ c : GI, c^2=1 ∧ ∀ (x : ZI) (n : ℕ), x^2= -(n:ZI) → c • x= -x := by
  let e : AA →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let _ : Algebra AA ℂ := e.toAlgebra
  let c := (Complex.conjAe.restrictScalars ℚ).restrictNormal AA
  have he (x : AA) : e (c x)=conj (e x) :=
    AlgEquiv.restrictNormal_commutes (Complex.conjAe.restrictScalars ℚ) AA x
  refine ⟨c,?_,fun x n hx => ?_⟩
  · rw [sq]
    apply AlgEquiv.ext
    intro x
    apply e.injective
    change e (c (c x))=e x
    rw [he,he,starRingEnd_self_apply]
  let f := e.toRingHom.comp (algebraMap ZI AA)
  have ht : (e (x:AA))^2=(Complex.I*((Real.sqrt n:ℝ):ℂ))^2 := by
    change (f x)^2=_
    rw [←map_pow,hx,map_neg,map_natCast,mul_pow,Complex.I_sq,←Complex.ofReal_pow,
      Real.sq_sqrt (by positivity)]
    simp
  apply RingOfIntegers.ext
  apply e.injective
  change e (c (x:AA))=e (-(x:AA))
  rw [he,map_neg]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with h|h <;> rw [h] <;> simp

theorem outer_conjugator (hd : d.Prime) (hr : δ^2= -(d:ZI)) (hi : i^2= -1) :
    ∃ c : GI, c ∉ base δ ∧ c^2=1 ∧ c • i= -i := by
  obtain ⟨c,hc,h⟩ := conjugator
  refine ⟨c,?_,hc,h i 1 (by simpa)⟩
  intro hg
  have he : -δ=δ := (h δ d hr).symm.trans hg
  have hz : δ=0 := by
    apply mul_left_cancel₀ (by norm_num : (2:ZI)≠0)
    linear_combination -he
  rw [hz] at hr
  norm_num at hr
  exact hd.ne_zero hr

theorem inner_switch (hd : d.Prime) (hd2 : ¬d∣2)
    (hr : δ^2= -(d:ZI)) (hi : i^2= -1) (hz : z^2=2) :
    ∃ g : base δ, g.val • i=i ∧ g.val • z= -z := by
  obtain ⟨u,_,hδ,hu,hz'⟩ := inertia_delta hd hd2 hr hi hz
  obtain ⟨a,ha,ha'⟩ := (switch_pair hi hz).1
  obtain ⟨g,hg,hgi,hgz⟩ := adjusted hr hδ hu hz' a
  exact ⟨⟨g,hg⟩,hgi.trans ha,hgz.trans ha'⟩

end G5.AstraOnePlace
#print axioms G5.AstraOnePlace.outer_conjugator
#print axioms G5.AstraOnePlace.inner_switch

