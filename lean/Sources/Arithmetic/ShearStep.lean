import AstraShearGroup

/-! Two opposite leading directions reproduce themselves at the next
    derived step.  The depth increases from (r,s) to 2r+s+1. -/
set_option autoImplicit false
namespace G5.AstraShear
variable {M G : Type*} [AddCommGroup M] [Group G] {p q : M}
variable {ρ : G →* End M} {g h : G}

def Shear (ρ : G →* End M) (p q : M) (g : G) : Prop :=
  ∃ (r : ℕ) (F : End M), 2 ≤ r ∧ ρ g = 1 + (2^r:ℕ) • F ∧ Leading p q F

def FixedTwo (ρ : G →* End M) : Prop :=
  ∀ (g : G) (x : M), x+x=0 → ρ g x = x

theorem leading_decomp {F : End M} (h : Leading p q F) :
    ∃ A S : End M, F = A + S ∧ (S=0 ∨ S=1) ∧ A p = q ∧ A q = 0 := by
  obtain ⟨S,hS,hp,hq⟩ := h
  exact ⟨F-S,S,(sub_add_cancel F S).symm,hS,by rw [sub_eval,hp,add_sub_cancel_right],
    by rw [sub_eval,hq,sub_self]⟩

theorem leading_correct (f : Frame p q) (hfix : FixedTwo ρ)
    {F : End M} (h : Leading p q F) (E : End M) (g : G) :
    Leading p q ((F+(2:ℕ) • E) * ρ g) := by
  obtain ⟨S,hS,hp,hq⟩ := h
  refine ⟨S,hS,?_,?_⟩
  · rw [compose_apply,hfix g p f.p2,add_eval,hp,scale_apply,two_smul,← map_add,f.p2,map_zero,add_zero]
  · rw [compose_apply,hfix g q f.q2,add_eval,hq,scale_apply,two_smul,← map_add,f.q2,map_zero,add_zero]

theorem triple_lie {R : Type*} [Ring R] {S : R} (hS : S=0 ∨ S=1)
    (A B D F : R) (he : lie A (lie A B)=(2:ℕ) • F) :
    lie (A+S) (lie A B * (1+(4:ℕ) • D)) =
      (2:ℕ) • (F+(2:ℕ) • lie A (lie A B * D)) := by
  have h0 (Y : R) : lie (A+S) Y = lie A Y := by
    simpa using central_lie A Y hS (Or.inl (rfl : (0:R) = 0))
  rw [h0,mul_add,mul_one,mul_smul_comm,smul_add,smul_smul,← he]
  unfold lie
  rw [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,smul_sub]
  norm_num
  abel

theorem reproduce (f : Frame p q) (hfix : FixedTwo ρ)
    (hg : Shear ρ p q g) (hh : Shear ρ q p h) :
    Shear ρ p q (word g (word g h)) := by
  obtain ⟨r,X,hr,hg,hX⟩ := hg
  obtain ⟨s,Y,hs,hh,hY⟩ := hh
  obtain ⟨A,S,rfl,hS,hp,hq⟩ := leading_decomp hX
  obtain ⟨B,T,rfl,hT,hq',hp'⟩ := leading_decomp hY
  obtain ⟨F,hF,hL⟩ := half_lie f hp hq hq' hp'
  obtain ⟨D,hD⟩ := inv_four (Nat.pow_dvd_pow 2 hr) (Nat.pow_dvd_pow 2 hs) hg hh
  have hc := expand_word hg hh
  rw [central_lie A B hS hT,hD] at hc
  have hw := expand_word hg hc
  rw [triple_lie hS A B D F hF,smul_mul_assoc,smul_smul] at hw
  refine ⟨r+(r+s)+1,_,by omega,?_,leading_correct f hfix hL (lie A (lie A B*D))
    ((word g h*g)⁻¹)⟩
  rw [pow_succ,pow_add,pow_add]
  exact hw

end G5.AstraShear
#print axioms G5.AstraShear.reproduce

