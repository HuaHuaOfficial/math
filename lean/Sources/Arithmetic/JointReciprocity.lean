import RootQuadraticActual

/-!
Removing the choice of both square roots in reciprocity.
For q dividing d+1 the product of the two left-hand values is 1 modulo q.
-/
set_option autoImplicit false
noncomputable section
namespace G5.AstraJoint

variable {K : Type} [Field K]

theorem norm_product {a b x : K} (hx : x^2=2) :
    (a+b*x)*(a+b*(-x))=a^2-2*b^2 := by
  linear_combination -b^2 * hx

theorem zero_branch {a b x : K} (hx : x^2=2) (hn : a^2-2*b^2=0) :
    ∃ y : K, y^2=2 ∧ a+b*y=0 := by
  rcases mul_eq_zero.mp ((norm_product hx).trans hn) with he|he
  · exact ⟨x,hx,he⟩
  exact ⟨-x,by rw [neg_sq,hx],he⟩

theorem unit_branches {a b x y : K} (hx : x^2=2) (hy : y^2=2) (hn : a^2-2*b^2=1) :
    a+b*x ≠ 0 ∧ (IsSquare (a+b*x) ↔ IsSquare (a+b*y)) := by
  have hp := (norm_product hx).trans hn
  have hz : (a+b*x)*(a+b*(-x))≠0 := hp.trans_ne one_ne_zero
  refine ⟨left_ne_zero_of_mul hz,?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hy.trans hx.symm) with h|h
  · rw [h]
  have hs : IsSquare ((a+b*x)*(a+b*(-x))) := by rw [hp]; exact IsSquare.one
  rw [h]
  constructor
  · intro ha
    simpa only [mul_div_cancel_left₀ _ (left_ne_zero_of_mul hz)] using hs.div ha
  intro hb
  simpa only [mul_div_cancel_right₀ _ (right_ne_zero_of_mul hz)] using hs.div hb

variable {d q : ℕ} [Fact d.Prime] [Fact q.Prime] {a b c e χ : ℤ}

theorem norm_cast (p : ℕ) {a b n : ℤ} (h : a^2-2*b^2=n) :
    (a:ZMod p)^2-2*(b:ZMod p)^2=(n:ZMod p) := by
  simpa only [Int.cast_sub,Int.cast_pow,Int.cast_mul,Int.cast_ofNat] using
    congrArg (fun x : ℤ => (x:ZMod p)) h

theorem reciprocal_sign (hlt : q<d) (hdiv : q ∣ d+1)
    (hd : d%8=7) (hq : q%8=1 ∨ q%8=7)
    (ha : a^2-2*b^2= -(d:ℤ)) (hb : 0<b)
    (ha4 : a ≡ 1 [ZMOD 4]) (hb4 : b ≡ 0 [ZMOD 4])
    (hc : c^2-2*e^2=(q:ℤ)) (hc0 : 0<c) (he : 0<e)
    (ht : ∃ t : ZMod d, t^2=2)
    (hs : ∀ t : ZMod d, t^2=2 → (IsSquare ((c:ZMod d)+(e:ZMod d)*t) ↔ χ=1))
    (u : ZMod q) (hu : u^2=2) :
    (a:ZMod q)+(b:ZMod q)*u ≠ 0 ∧ (IsSquare ((a:ZMod q)+(b:ZMod q)*u) ↔ χ=1) := by
  obtain ⟨t,ht⟩ := ht
  obtain ⟨v,hv,hav⟩ := zero_branch (a:=(a:ZMod d)) (b:=(b:ZMod d)) ht (by
    rw [norm_cast d ha,Int.cast_neg,Int.cast_natCast,ZMod.natCast_self,neg_zero])
  obtain ⟨x,hx,hcx⟩ := zero_branch (a:=(c:ZMod q)) (b:=(e:ZMod q)) hu (by
    rw [norm_cast q hc, Int.cast_natCast,ZMod.natCast_self])
  have hdq := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  rw [Nat.cast_add,Nat.cast_one] at hdq
  have hn : (a:ZMod q)^2 - 2*(b:ZMod q)^2=1 := by
    rw [norm_cast q ha,Int.cast_neg,Int.cast_natCast]
    linear_combination -hdq
  have hr := RootQR.reciprocity_at_roots hlt.ne hd hq ha hb ha4 hb4 hc hc0 he x v hcx hav
  obtain ⟨hnu,heu⟩ := unit_branches hu hx hn
  exact ⟨hnu,heu.trans (hr.trans (hs v hv))⟩

end G5.AstraJoint
#check G5.AstraJoint.reciprocal_sign
#print axioms G5.AstraJoint.zero_branch
#print axioms G5.AstraJoint.unit_branches
#print axioms G5.AstraJoint.reciprocal_sign
