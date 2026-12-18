import DotsCrossRail
import DotsCrossOrdinary

/-! All private-prime tuning operations, implemented at the true forms.
    The H row uses the affine character of D*(J-I z) and the B row
    only the free unit scalar after choosing a nonsquare direction. -/
namespace DotsLift.CrossPrime
open scoped NumberTheorySymbols
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {A D a b x y i j : ℤ} {p M e l₁ l₂ pB pJ pI pH : ℕ}

theorem PM.times (h : PM i) (k : PM j) : PM (i*j) := by
  rcases h with rfl|rfl <;> rcases k with rfl|rfl <;> norm_num [PM]

theorem PM.clean (k : PM j) (i : ℤ) : i*j*j = i := by
  rcases k with rfl|rfl <;> ring

theorem mPrivate.residue (h : mPrivate x y p) (hd : i ∣ y) :
    (i : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (h.held hd)

theorem mPrivate.site (h : mPrivate x y p) (hg : x ∣ mGuard A D a b) :
    (p:ℤ) ∣ mGuard A D a b := (by simpa only [pow_one] using h.2.2.1.1 : (p:ℤ) ∣ x).trans hg

theorem ExtraPrimes.apart (hl : ExtraPrimes A D a b l₁ l₂)
    (hp : (p:ℤ) ∣ mGuard A D a b) : p ≠ l₁ ∧ p ≠ l₂ :=
  ⟨fun e => hl.l₁free (e ▸ hp), fun e => hl.l₂free (e ▸ hp)⟩

section
variable [Fact p.Prime]

theorem ratio_J (z v : ZMod p) :
    J((z*v).val | p) = quadraticChar (ZMod p) z * quadraticChar (ZMod p) v := by
  rw [← jacobiSym.legendreSym.to_jacobiSym,legendreSym,Int.cast_natCast,ZMod.natCast_zmod_val,map_mul]

theorem ratio_T (A D a b : ℤ) (z v : ZMod p) :
    J(mT A D a b (z*v).val v.val*D | p) =
      quadraticChar (ZMod p) ((-(D:ZMod p)*mI A D a b)*z+(D:ZMod p)*mJ A D a b) *
        quadraticChar (ZMod p) v := by
  rw [← map_mul]
  apply Jcast
  simp only [mT,Int.cast_mul,Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val]
  ring

theorem RegularOdd.Jmark (h : RegularOdd A D a p)
    (hl : ExtraPrimes A D a b l₁ l₂) (h₁ : p ≠ l₁) (h₂ : p ≠ l₂)
    (hb : (mB a b : ZMod p) ≠ 0) (hp : 43 < p) (e : ℕ) (hi : PM i) (hj : PM j) :
    ∃ x y : ℤ, Station A D a b e l₁ l₂ p x y ∧ J(x | p)=i ∧ J(y | p)=j := by
  obtain ⟨v,hv,hvj⟩ := pick_char (p:=p) (by omega) hj
  obtain ⟨z,hz,hzj⟩ := (h.living hb).affine hp 1 0 one_ne_zero (hi.times hj)
  rw [one_mul,add_zero] at hzj
  exact ⟨_,_,h.station h₁ h₂ hz hv (fun w => (hb w).elim) hl.l₁prime hl.l₂prime e,
    by rw [ratio_J,hzj,hvj,hj.clean],by
      rw [← jacobiSym.legendreSym.to_jacobiSym,legendreSym,Int.cast_natCast,ZMod.natCast_zmod_val,hvj]⟩

theorem RegularOdd.Hmark (h : RegularOdd A D a p)
    (hl : ExtraPrimes A D a b l₁ l₂) (h₁ : p ≠ l₁) (h₂ : p ≠ l₂)
    (hb : (mB a b : ZMod p) ≠ 0) (hd : (mI A D a b : ZMod p) ≠ 0)
    (hp : 43 < p) (e : ℕ) (hi : PM i) (hj : PM j) :
    ∃ x y : ℤ, Station A D a b e l₁ l₂ p x y ∧ J(y | p)=i ∧
      J(mT A D a b x y*D | p)=j := by
  obtain ⟨v,hv,hvj⟩ := pick_char (p:=p) (by omega) hi
  obtain ⟨z,hz,hzj⟩ := (h.living hb).affine hp (-(D:ZMod p)*mI A D a b)
    ((D:ZMod p)*mJ A D a b) (mul_ne_zero (neg_ne_zero.mpr h.uD) hd) (hj.times hi)
  exact ⟨_,_,h.station h₁ h₂ hz hv (fun w => (hb w).elim) hl.l₁prime hl.l₂prime e,
    by rw [← jacobiSym.legendreSym.to_jacobiSym,legendreSym,Int.cast_natCast,ZMod.natCast_zmod_val,hvj],
    by rw [ratio_T,hzj,hvj,hi.clean]⟩

theorem RegularOdd.Bmark (h : RegularOdd A D a p)
    (hl : ExtraPrimes A D a b l₁ l₂) (h₁ : p ≠ l₁) (h₂ : p ≠ l₂)
    (hb : (mB a b : ZMod p) = 0) (hp : 43 < p) (e : ℕ) (hi : PM i) :
    ∃ x y : ℤ, Station A D a b e l₁ l₂ p x y ∧ J(mT A D a b x y*D | p)=i := by
  obtain ⟨z,_,hz⟩ := pick_char (p:=p) (by omega) (Or.inr rfl : PM (-1))
  have hgood := h.badB hb hz
  let f := (-(D:ZMod p)*mI A D a b)*z+(D:ZMod p)*mJ A D a b
  have hf : f ≠ 0 := by
    have eq : f = (D:ZMod p) * V (moving A D a b) z 1 (some 4) := by
      simp [f,V,moving] <;> ring
    rw [eq]
    exact mul_ne_zero h.uD (hgood _)
  have hp' : PM (quadraticChar (ZMod p) f) := quadraticChar_dichotomy hf
  obtain ⟨v,hv,hvj⟩ := pick_char (p:=p) (by omega) (hi.times hp')
  refine ⟨_,_,h.station h₁ h₂ hgood hv (fun _ => hz) hl.l₁prime hl.l₂prime e,?_⟩
  rw [ratio_T,hvj]
  change quadraticChar (ZMod p) f * (i * quadraticChar (ZMod p) f) = i
  rw [mul_comm (quadraticChar (ZMod p) f),hp'.clean]

end

theorem Rail.dials (g : Rail A D a b e l₁ l₂ M)
    (h : MovingPlan A D a b pB pJ pI pH)
    (hl : ExtraPrimes A D a b l₁ l₂) (ho : FullRoom A D a b e l₁ l₂)
    (hc : NarrowSelection 6) : Dials A D a b e l₁ l₂ pB pJ pI pH := by
  refine ⟨g.start hl h ho hc,?_,?_,?_,?_⟩
  · intro z hz i j hi hj
    let mp := h.markJ
    letI : Fact pJ.Prime := ⟨mp.1⟩
    have big := mp.2.1
    have hsite := mp.site (show mJ A D a b ∣ mGuard A D a b from
      ⟨A*D*a*b*mB a b*mC a b*mI A D a b*mH A D a b,by unfold mGuard; ring⟩)
    obtain ⟨h₁,h₂⟩ := hl.apart hsite
    have hd := mp.held (show D ∣ _ from ⟨A*a*b*mB a b*mC a b*mI A D a b*mH A D a b,by ring⟩)
    have hr := h.ordinary mp.1 (by omega) (mp.held (show a ∣ _ from ⟨A*D*b*mB a b*mC a b*mI A D a b*mH A D a b,by ring⟩))
    have hb := mp.residue (show mB a b ∣ _ from ⟨A*D*a*b*mC a b*mI A D a b*mH A D a b,by ring⟩)
    obtain ⟨x,y,hx,hr',hs⟩ := hr.Jmark hl h₁ h₂ hb big e hi hj
    obtain ⟨z',h',ph,hx',hy',_⟩ := g.adjust h hl ho hc mp.1 big hd hsite hz hx
    exact ⟨z',h',ph,hx'.trans hr',hy'.trans hs⟩
  · intro z hz i hi
    let mp := h.markI
    letI : Fact pI.Prime := ⟨mp.1⟩
    have big := mp.2.1
    have hsite := mp.site (show mI A D a b ∣ mGuard A D a b from
      ⟨A*D*a*b*mB a b*mC a b*mJ A D a b*mH A D a b,by unfold mGuard; ring⟩)
    obtain ⟨h₁,h₂⟩ := hl.apart hsite
    have hd := mp.held (show D ∣ _ from ⟨A*a*b*mB a b*mC a b*mJ A D a b*mH A D a b,by ring⟩)
    have hr := h.ordinary mp.1 (by omega) (mp.held (show a ∣ _ from ⟨A*D*b*mB a b*mC a b*mJ A D a b*mH A D a b,by ring⟩))
    have hb := mp.residue (show mB a b ∣ _ from ⟨A*D*a*b*mC a b*mJ A D a b*mH A D a b,by ring⟩)
    obtain ⟨x,y,hx,_,hs⟩ := hr.Jmark hl h₁ h₂ hb big e hi hi
    obtain ⟨z',h',ph,_,hy',_⟩ := g.adjust h hl ho hc mp.1 big hd hsite hz hx
    exact ⟨z',h',ph,hy'.trans hs⟩
  · intro z hz i hi
    let mp := h.markB
    letI : Fact pB.Prime := ⟨mp.1⟩
    have big := mp.2.1
    have hsite := mp.site (show mB a b ∣ mGuard A D a b from
      ⟨A*D*a*b*mC a b*mJ A D a b*mI A D a b*mH A D a b,by unfold mGuard; ring⟩)
    obtain ⟨h₁,h₂⟩ := hl.apart hsite
    have hd := mp.held (show D ∣ _ from ⟨A*a*b*mC a b*mJ A D a b*mI A D a b*mH A D a b,by ring⟩)
    have hr := h.ordinary mp.1 (by omega) (mp.held (show a ∣ _ from ⟨A*D*b*mC a b*mJ A D a b*mI A D a b*mH A D a b,by ring⟩))
    have hb := (ZMod.intCast_zmod_eq_zero_iff_dvd (mB a b) pB).mpr
      (by simpa only [pow_one] using mp.2.2.1.1)
    obtain ⟨x,y,hx,ht⟩ := hr.Bmark hl h₁ h₂ hb big e hi
    obtain ⟨z',h',ph,_,_,ht'⟩ := g.adjust h hl ho hc mp.1 big hd hsite hz hx
    exact ⟨z',h',ph,ht'.trans ht⟩
  · intro z hz i j hi hj
    let mp := h.markH
    letI : Fact pH.Prime := ⟨mp.1⟩
    have big := mp.2.1
    have hsite := mp.site (show mH A D a b ∣ mGuard A D a b from
      ⟨A*D*a*b*mB a b*mC a b*mJ A D a b*mI A D a b,by unfold mGuard; ring⟩)
    obtain ⟨h₁,h₂⟩ := hl.apart hsite
    have hd := mp.held (show D ∣ _ from ⟨A*a*b*mB a b*mC a b*mJ A D a b*mI A D a b,by ring⟩)
    have hr := h.ordinary mp.1 (by omega) (mp.held (show a ∣ _ from ⟨A*D*b*mB a b*mC a b*mJ A D a b*mI A D a b,by ring⟩))
    have hb := mp.residue (show mB a b ∣ _ from ⟨A*D*a*b*mC a b*mJ A D a b*mI A D a b,by ring⟩)
    have hid := mp.residue (show mI A D a b ∣ _ from ⟨A*D*a*b*mB a b*mC a b*mJ A D a b,by ring⟩)
    obtain ⟨x,y,hx,hs,ht⟩ := hr.Hmark hl h₁ h₂ hb hid big e hi hj
    obtain ⟨z',h',ph,_,hs',ht'⟩ := g.adjust h hl ho hc mp.1 big hd hsite hz hx
    exact ⟨z',h',ph,hs'.trans hs,ht'.trans ht⟩

#print axioms RegularOdd.Hmark
#print axioms RegularOdd.Bmark
#print axioms Rail.dials
end DotsLift.CrossPrime