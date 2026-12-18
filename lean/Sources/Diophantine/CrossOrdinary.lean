import DotsCrossAvoid

/-! Ordinary odd stations.  The forbidden polynomials are tested before
    the CRT, including the case b vanishes in the residue field. -/
namespace DotsLift.CrossPrime
open scoped NumberTheorySymbols
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {A D a b x y : ℤ} {p e l₁ l₂ pB pJ pI pH : ℕ}

structure RegularOdd (A D a : ℤ) (p : ℕ) : Prop where
  big : 8 < p
  ua : (a : ZMod p) ≠ 0
  uA : (A : ZMod p) ≠ 0
  uD : (D : ZMod p) ≠ 0
  uAD : (A : ZMod p) - D ≠ 0

theorem MovingPlan.ordinary (h : MovingPlan A D a b pB pJ pI pH)
    (hp : p.Prime) (h₂ : p ≠ 2) (ha : ¬ (p:ℤ) ∣ a) : RegularOdd A D a p := by
  have h₀ : ¬ (p:ℤ) ∣ 105*A*D*(A-D) := fun hd => ha (h.old p hp h₂ hd)
  have hu : ¬ p ∣ 105 := fun dd =>
    h₀ ((Int.natCast_dvd_natCast.mpr dd).trans ⟨A*D*(A-D),by norm_num; ring⟩)
  have hq : 8 < p := by
    have ho := Nat.odd_iff.mp (hp.odd_of_ne_two h₂)
    have hl := hp.two_le
    by_contra h'
    have he : p=3 ∨ p=5 ∨ p=7 := by omega
    rcases he with rfl|rfl|rfl <;> exact hu (by decide)
  have nn : ∀ c : ℤ, c ∣ 105*A*D*(A-D) → (c : ZMod p) ≠ 0 :=
    fun c hd hz => h₀ (((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp hz).trans hd)
  refine ⟨hq,mt (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha,
    nn _ ⟨105*D*(A-D),by ring⟩,nn _ ⟨105*A*(A-D),by ring⟩,?_⟩
  rw [← Int.cast_sub]
  exact nn _ (dvd_mul_left _ _)

section Residue
variable [Fact p.Prime]

theorem Vcast {k : ℕ} (f : Forms k) (x y : ℤ) (j : Slot k) :
    ((V f x y j : ℤ) : ZMod p) = V f (x:ZMod p) (y:ZMod p) j := by
  cases j <;> simp [V]

theorem V4 (A D a b : ℤ) (x y : ZMod p) :
    V (moving A D a b) x y (some 4) =
      (mJ A D a b:ZMod p)*(y-x)-D*(mB a b:ZMod p)*mC a b*x := by
  simp [V,moving,mI,mJ,mB,mC] <;> ring

theorem V5 (A D a b : ℤ) (x y : ZMod p) :
    V (moving A D a b) x y (some 5) =
      (a:ZMod p)^2*(mJ A D a b:ZMod p)*(y-x)-D*(mB a b:ZMod p)*mC a b*b^2*y := by
  simp [V,moving] <;> ring

theorem V6 (A D a b : ℤ) (x y : ZMod p) :
    V (moving A D a b) x y none =
      x * V (moving A D a b) x y (some 5) -
        D*(mB a b:ZMod p)^2*(y-x)*V (moving A D a b) x y (some 3) := by
  simp [V,moving,mH,mJ,mB,mC] <;> ring

theorem V3 (A D a b : ℤ) (x y : ZMod p) :
    V (moving A D a b) x y (some 3) = (b:ZMod p)^2*y-(a:ZMod p)^2*x := by
  simp [V,moving] <;> ring

theorem RegularOdd.living (h : RegularOdd A D a p) (hB : (mB a b:ZMod p) ≠ 0) :
    Living (moving A D a b) p := by
  have hj : (mJ A D a b:ZMod p) = 0 →
      (mC a b:ZMod p) ≠ 0 ∧ (b:ZMod p) ≠ 0 := by
    intro he
    simp only [mJ,Int.cast_sub,Int.cast_mul,Int.cast_pow] at he
    have h₀ := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h.ua) hB) h.uA
    constructor
    · intro hc; exact h₀ (by simpa [hc] using he)
    · intro hb; exact h₀ (by simpa [hb] using he)
  have line : ∀ i : Fin 6, (∃ x y : ZMod p, V (moving A D a b) x y (some i) ≠ 0) →
      ((moving A D a b).left i : ZMod p) ≠ 0 ∨
        ((moving A D a b).right i : ZMod p) ≠ 0 := by
    rintro i ⟨x,y,hv⟩
    by_cases he : ((moving A D a b).left i : ZMod p) = 0
    · right
      intro he'
      exact hv (by simp only [V,he,he',zero_mul,zero_add])
    exact Or.inl he
  constructor
  · intro i
    apply line
    fin_cases i
    · exact ⟨1,0,by simp [V,moving]⟩
    · exact ⟨0,1,by simp [V,moving]⟩
    · exact ⟨0,1,by simp [V,moving]⟩
    · exact ⟨1,0,by simp [V,moving,h.ua]⟩
    · change ∃ x y : ZMod p, V (moving A D a b) x y (some 4) ≠ 0
      by_cases hz : (mJ A D a b:ZMod p)=0
      · exact ⟨1,1,by rw [V4]; simp [h.uD,hB,(hj hz).1]⟩
      · exact ⟨0,1,by rw [V4]; simp [hz]⟩
    · change ∃ x y : ZMod p, V (moving A D a b) x y (some 5) ≠ 0
      by_cases hz : (mJ A D a b:ZMod p)=0
      · exact ⟨1,1,by rw [V5]; simp [h.uD,hB,(hj hz).1,(hj hz).2]⟩
      · exact ⟨1,0,by rw [V5]; simp [hz,h.ua]⟩
  · by_cases hb : (b:ZMod p) = 0
    · left
      have he : (mH A D a b : ZMod p) = -(a:ZMod p)^2*((A:ZMod p)-D) := by
        simp [mH,mB,hb] <;> ring
      simp only [moving,Int.cast_mul,Int.cast_neg,Int.cast_pow,he]
      exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ h.ua))
        (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ h.ua)) h.uAD)
    · right; right
      simp only [moving,Int.cast_mul,Int.cast_neg,Int.cast_pow]
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h.uD) (pow_ne_zero _ hB)) (pow_ne_zero _ hb)

theorem RegularOdd.badB (h : RegularOdd A D a p) (hB : (mB a b:ZMod p) = 0)
    {z : ZMod p} (hz : quadraticChar (ZMod p) z = -1) :
    ∀ j, V (moving A D a b) z 1 j ≠ 0 := by
  have hz₀ : z ≠ 0 := by
    intro h; rw [quadraticChar_eq_zero_iff.mpr h] at hz; omega
  have hz₁ : 1-z ≠ 0 := sub_ne_zero.mpr (fun hh => by rw [← hh,map_one] at hz; omega)
  have eB : (b:ZMod p)^2 = (a:ZMod p)^2 := by
    rw [mB,Int.cast_sub,Int.cast_pow,Int.cast_pow] at hB
    exact sub_eq_zero.mp hB
  have h₄ : (4:ZMod p) ≠ 0 := by
    have hq := h.big
    have hf : ¬(p:ℤ) ∣ 4 := fun d => by
      have hd : p ∣ 4 := by exact_mod_cast d
      have := Nat.le_of_dvd (by decide : 0 < 4) hd; omega
    simpa using mt (ZMod.intCast_zmod_eq_zero_iff_dvd 4 p).mp hf
  have hg : (mJ A D a b:ZMod p) ≠ 0 := by
    have eq : (mJ A D a b:ZMod p) = -4*(a:ZMod p)^4*D := by
      simp only [mJ,mC,Int.cast_mul,Int.cast_sub,Int.cast_add,Int.cast_pow,hB,eB]
      push_cast
      ring
    rw [eq]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h₄) (pow_ne_zero _ h.ua)) h.uD
  have hv : V (moving A D a b) z 1 (some 5) ≠ 0 := by
    rw [V5,hB,mul_zero,zero_mul,zero_mul,zero_mul,sub_zero]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h.ua) hg) hz₁
  rintro (_|i)
  · rw [V6,hB]; simpa using mul_ne_zero hz₀ hv
  · fin_cases i
    · simp [V,moving,hz₀]
    · simp [V,moving]
    · simp [V,moving] <;> exact (by intro he; apply hz₁; linear_combination he)
    · change V (moving A D a b) z 1 (some 3) ≠ 0
      rw [V3,eB,mul_one]
      rw [show (a:ZMod p)^2-(a:ZMod p)^2*z=(a:ZMod p)^2*(1-z) by ring]
      exact mul_ne_zero (pow_ne_zero _ h.ua) hz₁
    · change V (moving A D a b) z 1 (some 4) ≠ 0
      rw [V4,hB]; simpa using mul_ne_zero hg hz₁
    · exact hv

theorem Jcast {x : ℤ} {u : ZMod p} (h : (x:ZMod p) = u) :
    J(x | p) = quadraticChar (ZMod p) u := by
  rw [← jacobiSym.legendreSym.to_jacobiSym,legendreSym,h]

theorem RegularOdd.station (h : RegularOdd A D a p)
    (hl : p ≠ l₁) (hl' : p ≠ l₂) {z v : ZMod p}
    (hz : ∀ j, V (moving A D a b) z 1 j ≠ 0)
    (hv : v ≠ 0) (hB : (mB a b:ZMod p) = 0 → quadraticChar (ZMod p) z = -1)
    (hi : l₁.Prime) (hi' : l₂.Prime) (e : ℕ) :
    Station A D a b e l₁ l₂ p (z*v).val v.val := by
  have hp : p.Prime := Fact.out
  have h₂ : p ≠ 2 := by have := h.big; omega
  have hpi := mt (Nat.prime_dvd_prime_iff_eq hp hi).mp hl
  have hpj := mt (Nat.prime_dvd_prime_iff_eq hp hi').mp hl'
  have hpd : ¬ p ∣ D.natAbs :=
    fun hd => h.uD ((ZMod.intCast_zmod_eq_zero_iff_dvd D p).mpr (Int.natCast_dvd.mpr hd))
  have hp₂ := mt (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h₂
  have hp₁₆ : ¬ p ∣ 16 := fun hd => hp₂ (hp.dvd_of_dvd_pow (show p ∣ 2^4 from hd))
  have hrate : ∀ j, ¬ p ∣ movingFactors D e l₁ l₂ j := by
    rintro (_|i)
    · exact hp.not_dvd_mul hp₁₆ hpd
    · fin_cases i
      · exact hp.not_dvd_one
      · exact hp.not_dvd_one
      · exact fun hd => hp₂ (hp.dvd_of_dvd_pow hd)
      · exact hp.not_dvd_one
      · exact hpd
      · exact hp.not_dvd_mul (hp.not_dvd_mul (hp.not_dvd_mul hp₁₆ hpd) hpi) hpj
  refine ⟨?_,fun he => (h₂ he).elim,fun h₁ => (hl h₁).elim,
    fun h₁ => (hl' h₁).elim,?_⟩
  · intro j
    rw [Nat.factorization_eq_zero_of_not_dvd (hrate j)]
    refine ⟨by simp,?_⟩
    rw [zero_add,pow_one,← ZMod.intCast_zmod_eq_zero_iff_dvd,Vcast]
    simp only [Int.cast_natCast,ZMod.natCast_zmod_val]
    exact shaped hv hz j
  · intro _ hd
    rw [← jacobiSym.legendreSym.to_jacobiSym,legendreSym]
    simp only [Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
    rw [mul_assoc,← pow_two,map_mul,quadraticChar_sq_one' hv,mul_one]
    exact hB ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd)

theorem RegularOdd.room (h : RegularOdd A D a p)
    (hl : ExtraPrimes A D a b l₁ l₂) (h₁ : p ≠ l₁) (h₂ : p ≠ l₂) (e : ℕ) :
    ∃ r s, Station A D a b e l₁ l₂ p r s := by
  by_cases hb : (mB a b:ZMod p) = 0
  · obtain ⟨z,_,hz⟩ := pick_char (p:=p) (by have := h.big; omega) (Or.inr rfl : PM (-1))
    exact ⟨_,_,h.station h₁ h₂ (h.badB hb hz) one_ne_zero (fun _ => hz)
      hl.l₁prime hl.l₂prime e⟩
  · obtain ⟨z,hz⟩ := (h.living hb).point h.big
    exact ⟨_,_,h.station h₁ h₂ hz one_ne_zero (fun v => (hb v).elim)
      hl.l₁prime hl.l₂prime e⟩

end Residue
#print axioms MovingPlan.ordinary
#print axioms RegularOdd.room
end DotsLift.CrossPrime