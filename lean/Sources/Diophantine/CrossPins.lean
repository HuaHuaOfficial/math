import DotsCrossPrice
import DotsCrossMarks

/-! The two forced simple roots of the P-form at old primes.
    Keep their U-characters before lifting off the exceptional residue
    modulo p². -/
namespace DotsLift.CrossPrime
open scoped NumberTheorySymbols
set_option autoImplicit false
set_option maxHeartbeats 950000
variable {A D a b x y i : ℤ} {p e l₁ l₂ pB pJ pI pH : ℕ}

def intercept (A D a b : ℤ) :=
  a^2*mJ A D a b-D*mB a b*mC a b*b^2

theorem MovingPlan.intercept_ne (h : MovingPlan A D a b pB pJ pI pH) :
    intercept A D a b ≠ 0 := by
  simpa [moving,intercept] using h.regular.det 0 5 (by decide)

theorem lift_once [Fact p.Prime] (hU : ((a^2*mJ A D a b:ℤ):ZMod p) ≠ 0)
    (hx : (p:ℤ) ∣ mP A D a b x y) :
    ∃ r : ℤ, (r:ZMod p) = x ∧ ExactAt p 1 (mP A D a b r y) := by
  by_cases he : (p:ℤ)^2 ∣ mP A D a b x y
  · have delta : mP A D a b (x+p) y =
        mP A D a b x y-(p:ℤ)*(a^2*mJ A D a b) := by
      unfold mP mT mI mJ mB mC mN
      ring
    refine ⟨x+p,by simp,?_,?_⟩
    · rw [delta,pow_one]
      exact dvd_sub hx (dvd_mul_right _ _)
    · intro hd
      rw [delta] at hd
      have hs : (p:ℤ)^2 ∣ (p:ℤ)*(a^2*mJ A D a b) := by
        simpa only [sub_sub_cancel] using dvd_sub he hd
      rw [sq] at hs
      have hp : p.Prime := Fact.out
      have hv := (mul_dvd_mul_iff_left (Nat.prime_iff_prime_int.mp hp).ne_zero).mp hs
      exact hU ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hv)
  · exact ⟨x,rfl,by simpa only [pow_one] using hx,he⟩

theorem only_P (hl : ExtraPrimes A D a b l₁ l₂)
    (hp : p.Prime) (h₂ : p ≠ 2) (hd : ¬ (p:ℤ) ∣ D)
    (hD : 0 < D) (he : p = l₁ ∨ p = l₂) (e : ℕ) :
    ∀ j, (movingFactors D e l₁ l₂ j).factorization p = if j=some 5 then 1 else 0 := by
  have hd₀ := Int.natAbs_ne_zero.mpr hD.ne'
  have hpd : ¬ p ∣ D.natAbs := mt Int.natCast_dvd.mpr hd
  have hp₂ := mt (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h₂
  have h16 : ¬ p ∣ 16 := fun h => hp₂ (hp.dvd_of_dvd_pow (show p ∣ 2^4 from h))
  have h16d := hp.not_dvd_mul h16 hpd
  have h₀ : 16*D.natAbs ≠ 0 := mul_ne_zero (by decide) hd₀
  have hv : (16*D.natAbs*l₁*l₂).factorization p = 1 := by
    rw [Nat.factorization_mul (mul_ne_zero h₀ hl.l₁prime.ne_zero) hl.l₂prime.ne_zero,
      Nat.factorization_mul h₀ hl.l₁prime.ne_zero]
    have h₁ := mt (Nat.prime_dvd_prime_iff_eq hl.l₁prime hl.l₂prime).mp hl.diff
    have h₂' := mt (Nat.prime_dvd_prime_iff_eq hl.l₂prime hl.l₁prime).mp hl.diff.symm
    simp only [Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd h16d,zero_add]
    rcases he with rfl|rfl
    · rw [hp.factorization_self,Nat.factorization_eq_zero_of_not_dvd h₁,add_zero]
    · rw [hp.factorization_self,Nat.factorization_eq_zero_of_not_dvd h₂',zero_add]
  rintro (_|i)
  · exact Nat.factorization_eq_zero_of_not_dvd h16d
  · fin_cases i
    · exact Nat.factorization_eq_zero_of_not_dvd hp.not_dvd_one
    · exact Nat.factorization_eq_zero_of_not_dvd hp.not_dvd_one
    · exact Nat.factorization_eq_zero_of_not_dvd
        (show ¬ p ∣ 2^e from fun h => hp₂ (hp.dvd_of_dvd_pow h))
    · exact Nat.factorization_eq_zero_of_not_dvd hp.not_dvd_one
    · exact Nat.factorization_eq_zero_of_not_dvd hpd
    · exact hv

section
variable [Fact p.Prime]

theorem P_root (h : RegularOdd A D a p) (hb : (b:ZMod p) ≠ 0)
    (hB : (mB a b:ZMod p) ≠ 0) (hC : (mC a b:ZMod p) ≠ 0)
    (hJ : (mJ A D a b:ZMod p) ≠ 0) (hc : (intercept A D a b:ZMod p) ≠ 0) :
    ∃ z : ZMod p, V (moving A D a b) z 1 (some 5) = 0 ∧ 1-z ≠ 0 ∧
      ∀ j, j ≠ some 5 → V (moving A D a b) z 1 j ≠ 0 := by
  let v := (a:ZMod p)^2*mJ A D a b
  let t := (D:ZMod p)*mB a b*mC a b*(b:ZMod p)^2
  let z := 1-t/v
  have hv : v ≠ 0 := mul_ne_zero (pow_ne_zero _ h.ua) hJ
  have ht : t ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero h.uD hB) hC) (pow_ne_zero _ hb)
  have hz : z ≠ 0 := by
    intro h₀
    apply hc
    have e₁ : v=t := by rw [← (div_eq_one_iff_eq hv).mp (sub_eq_zero.mp h₀).symm]
    simp only [intercept,Int.cast_sub,Int.cast_mul,Int.cast_pow]
    exact sub_eq_zero.mpr e₁
  have hs : 1-z ≠ 0 := by unfold z; rw [sub_sub_cancel]; exact div_ne_zero ht hv
  have he : (a:ZMod p)^2*mJ A D a b*(1-z) =
      (D:ZMod p)*mB a b*mC a b*(b:ZMod p)^2 := by
    change v*(1-(1-t/v)) = t
    rw [sub_sub_cancel,mul_div_cancel₀ _ hv]
  have h₅ : V (moving A D a b) z 1 (some 5) = 0 := by
    rw [V5,he,mul_one,sub_self]
  have hn : V (moving A D a b) z 1 (some 3) ≠ 0 := by
    have id : (mJ A D a b:ZMod p)+D*(mC a b:ZMod p)*b^2 = (a:ZMod p)^2*mB a b*A := by
      simp only [mJ,Int.cast_sub,Int.cast_mul,Int.cast_pow]; ring
    have eq : (mJ A D a b:ZMod p)*V (moving A D a b) z 1 (some 3) =
        (a:ZMod p)^2*A*(mB a b:ZMod p)^2 := by
      rw [V3]
      have hβ : (mB a b:ZMod p) = (b:ZMod p)^2-a^2 := by simp [mB]
      linear_combination he + (mB a b:ZMod p)*id - (mJ A D a b:ZMod p)*hβ
    intro hn
    apply mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h.ua) h.uA) (pow_ne_zero 2 hB)
    rw [← eq,hn,mul_zero]
  have h₄ : V (moving A D a b) z 1 (some 4) ≠ 0 := by
    have eq : V (moving A D a b) z 1 (some 5) =
        (a:ZMod p)^2 * V (moving A D a b) z 1 (some 4) -
          D*(mB a b:ZMod p)*mC a b*V (moving A D a b) z 1 (some 3) := by
      rw [V5,V4,V3]; ring
    intro h₀
    rw [h₅,h₀,mul_zero,zero_sub,eq_comm,neg_eq_zero] at eq
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h.uD hB) hC) hn eq
  refine ⟨z,h₅,hs,?_⟩
  rintro (_|i) hj
  · rw [V6,h₅,mul_zero,zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero h.uD (pow_ne_zero _ hB)) hs) hn)
  · fin_cases i
    · simp [V,moving,hz]
    · simp [V,moving]
    · have h₂ : V (moving A D a b) z 1 (some 2) = 1-z := by simp [V,moving] <;> ring
      exact h₂.symm ▸ hs
    · exact hn
    · exact h₄
    · exact (hj rfl).elim

theorem forced_station (h : MovingPlan A D a b pB pJ pI pH)
    (hl : ExtraPrimes A D a b l₁ l₂)
    (hlp : p=l₁ ∨ p=l₂) (hf : ¬ (p:ℤ) ∣ mGuard A D a b)
    (hc : ¬ (p:ℤ) ∣ intercept A D a b)
    (h₂ : p ≠ 2) (e : ℕ) (hi : PM i) (hi₁ : p=l₁ → i=1) (hi₂ : p=l₂ → i = -1) :
    ∃ x y, Station A D a b e l₁ l₂ p x y := by
  have hp : p.Prime := Fact.out
  have fresh : ∀ k : ℤ, k ∣ mGuard A D a b → (k:ZMod p) ≠ 0 :=
    fun k hk hh => hf (((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh).trans hk)
  have hna : ¬ (p:ℤ) ∣ a := fun h' => hf (h'.trans
    ⟨A*D*b*mB a b*mC a b*mJ A D a b*mI A D a b*mH A D a b,by unfold mGuard; ring⟩)
  have hr := h.ordinary hp h₂ hna
  have hb := fresh b ⟨A*D*a*mB a b*mC a b*mJ A D a b*mI A D a b*mH A D a b,
    by unfold mGuard; ring⟩
  have hB := fresh (mB a b) ⟨A*D*a*b*mC a b*mJ A D a b*mI A D a b*mH A D a b,
    by unfold mGuard; ring⟩
  have hC := fresh (mC a b) ⟨A*D*a*b*mB a b*mJ A D a b*mI A D a b*mH A D a b,
    by unfold mGuard; ring⟩
  have hJ := fresh (mJ A D a b) ⟨A*D*a*b*mB a b*mC a b*mI A D a b*mH A D a b,
    by unfold mGuard; ring⟩
  obtain ⟨z,h₅,hd,hgood⟩ := P_root hr hb hB hC hJ (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc)
  obtain ⟨u,hu,hus⟩ := pick_char (p:=p) h₂ hi
  let v := u/(1-z)
  have hv : v ≠ 0 := div_ne_zero hu hd
  have hv3 : (1-z)*v = u := mul_div_cancel₀ _ hd
  have hv5 : (p:ℤ) ∣ mP A D a b (z*v).val v.val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have he : V (moving A D a b) ((z*v).val:ℤ) (v.val:ℤ) (some 5) =
        mP A D a b (z*v).val v.val := by rw [moving_value]; rfl
    rw [← he,Vcast]
    simp only [Int.cast_natCast,ZMod.natCast_zmod_val]
    have he' : V (moving A D a b) (z*v) v (some 5) =
        V (moving A D a b) z 1 (some 5)*v := by simp only [V]; ring
    rw [he',h₅,zero_mul]
  have hU : ((a^2*mJ A D a b:ℤ):ZMod p) ≠ 0 := by
    rw [Int.cast_mul,Int.cast_pow]
    exact mul_ne_zero (pow_ne_zero _ hr.ua) hJ
  obtain ⟨x,hx,hx'⟩ := lift_once hU hv5
  rw [Int.cast_natCast,ZMod.natCast_zmod_val] at hx
  have hchi : J((v.val:ℤ)-x | p) = i := by
    rw [Jcast (show (((v.val:ℤ)-x:ℤ):ZMod p) = u from by
      rw [Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val,hx,← hv3]; ring)]
    exact hus
  have hnd : ¬ (p:ℤ) ∣ D := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hr.uD
  refine ⟨x,v.val,⟨?_,fun he => (h₂ he).elim,fun h' => hchi.trans (hi₁ h'),
    fun h' => hchi.trans (hi₂ h'),fun _ d => (hB ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d)).elim⟩⟩
  intro j
  rw [only_P hl hp h₂ hnd h.Dpos hlp]
  by_cases hj : j=some 5
  · subst j
    rw [if_pos rfl,moving_value]
    exact hx'
  rw [if_neg hj]
  refine ⟨by simp,?_⟩
  rw [zero_add,pow_one,← ZMod.intCast_zmod_eq_zero_iff_dvd,Vcast,hx,
    Int.cast_natCast,ZMod.natCast_zmod_val]
  rcases j with _|j
  · rw [show V (moving A D a b) (z*v) v none =
        V (moving A D a b) z 1 none*v^2 from by simp only [V]; ring]
    exact mul_ne_zero (hgood _ hj) (pow_ne_zero _ hv)
  · rw [show V (moving A D a b) (z*v) v (some j) =
        V (moving A D a b) z 1 (some j)*v from by simp only [V]; ring]
    exact mul_ne_zero (hgood _ hj) hv

end

theorem all_stations (h : MovingPlan A D a b pB pJ pI pH)
    (hl : ExtraPrimes A D a b l₁ l₂) (he : Overhead a D e)
    (h₁ : (intercept A D a b).natAbs < l₁) (h₂ : (intercept A D a b).natAbs < l₂) :
    FullRoom A D a b e l₁ l₂ := by
  intro p hp
  letI : Fact p.Prime := ⟨hp⟩
  by_cases p₂ : p=2
  · subst p; exact h.two hl he
  have avoid : (intercept A D a b).natAbs < p → ¬ (p:ℤ) ∣ intercept A D a b :=
    fun hr hd => (not_le.mpr hr)
      (Nat.le_of_dvd (Int.natAbs_pos.mpr h.intercept_ne) (Int.natCast_dvd.mp hd))
  by_cases hi : p=l₁
  · subst p
    exact forced_station h hl (Or.inl rfl) hl.l₁free (avoid h₁) p₂ e
      (Or.inl rfl : PM 1) (fun _ => rfl) (fun eq => (hl.diff eq).elim)
  by_cases hj : p=l₂
  · subst p
    exact forced_station h hl (Or.inr rfl) hl.l₂free (avoid h₂) p₂ e
      (Or.inr rfl : PM (-1)) (fun eq => (hl.diff eq.symm).elim) (fun _ => rfl)
  by_cases ha : (p:ℤ) ∣ a
  · exact h.support hl he hp p₂ ha
  exact (h.ordinary hp p₂ ha).room hl hi hj e

#print axioms lift_once
#print axioms P_root
#print axioms forced_station
#print axioms all_stations
end DotsLift.CrossPrime