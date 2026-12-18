import DotsCrossOrdinary
import DotsCrossRail
import DotsCrossMarks

/-! The common 2-adic and denominator clearing. No division in
    the local field is used, even at primes dividing D. -/
namespace DotsLift.CrossPrime
open scoped NumberTheorySymbols
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {A D a b x y z d : ℤ} {p e l₁ l₂ pB pJ pI pH : ℕ}

def Overhead (a D : ℤ) (e : ℕ) : Prop :=
  Even e ∧ 12 ≤ e ∧ (4096:ℤ)*D^2 ∣ a^2*(2:ℤ)^e ∧
    ∃ z : ℤ, a^2*(2:ℤ)^e=D*(4096*a*z)

theorem MovingPlan.headroom (h : MovingPlan A D a b pB pJ pI pH) :
    ∃ e, Overhead a D e := by
  obtain ⟨j,k,hk⟩ := h.high
  refine ⟨j+j+12,⟨j+6,by omega⟩,by omega,⟨k^2,?_⟩,(2:ℤ)^j*k,?_⟩
  · rw [pow_add,pow_add]
    calc
      _ = 4096*((2:ℤ)^j*a)^2 := by ring
      _ = _ := by rw [hk]; ring
  · rw [pow_add,pow_add]
    calc
      _ = 4096*a*(2:ℤ)^j*((2:ℤ)^j*a) := by ring
      _ = _ := by rw [hk]; ring

theorem mJ_clear (h : Overhead a D e) (A b : ℤ) :
    ∃ t d : ℤ, a^2*A*mB a b*(2:ℤ)^e = D*(16*t) ∧ (2:ℤ)^e = 16*d ∧
      2 ∣ t ∧ 2 ∣ d ∧ a ∣ t := by
  obtain ⟨z,hz⟩ := h.2.2.2
  obtain ⟨u,hu⟩ := pow_dvd_pow (2:ℤ) (show 5 ≤ e by have := h.2.1; omega)
  refine ⟨256*a*z*A*mB a b,2*u,?_,by rw [hu]; ring,
    ⟨128*a*z*A*mB a b,by ring⟩,⟨u,rfl⟩,⟨256*z*A*mB a b,by ring⟩⟩
  calc
    _ = a^2*(2:ℤ)^e*(A*mB a b) := by ring
    _ = _ := by rw [hz]; ring

theorem packet_prices (h : Overhead a D e) (A b : ℤ) (hb : b = 4*z)
    (hU : y-x = (2:ℤ)^e) :
    ∃ t d : ℤ, 2 ∣ t ∧ 2 ∣ d ∧ a ∣ t ∧ (2:ℤ)^e = 16*d ∧
      let T := 16*t-mC a b*mN a b x y
      let W := z^2*T-mB a b*t
      mT A D a b x y = D*T ∧
      mP A D a b x y = 16*D*W ∧
      mQ A D a b x y = 16*D*(x*W-mB a b^2*d*mN a b x y) := by
  obtain ⟨t,d,ht,hd,ht',hd',ha⟩ := mJ_clear h A b
  refine ⟨t,d,ht',hd',ha,hd,?_⟩
  let T := 16*t-mC a b*mN a b x y
  let W := z^2*T-mB a b*t
  have hT : mT A D a b x y = D*T := by
    have hh := mT_price A D a b x y
    rw [hU,ht] at hh
    unfold T
    linear_combination hh
  have hP : mP A D a b x y = 16*D*W := by
    rw [mP_price,hT]
    unfold W T
    rw [hb]
    ring
  exact ⟨hT,hP,by rw [mQ,hP,hU,hd]; ring⟩

section
variable [Fact p.Prime]

theorem Station.rated (hl : ExtraPrimes A D a b l₁ l₂)
    (hD : 0 < D) (ha : p ≠ l₁) (hb : p ≠ l₂)
    {T W Q : ℤ}
    (hx : (x:ZMod p) ≠ 0) (hy : (y:ZMod p) ≠ 0)
    (hU : y-x = (2:ℤ)^e) (hn : (mN a b x y:ZMod p) ≠ 0)
    (ht : (T:ZMod p) ≠ 0) (hw : (W:ZMod p) ≠ 0) (hq : (Q:ZMod p) ≠ 0)
    (hT : mT A D a b x y = D*T) (hP : mP A D a b x y = 16*D*W)
    (hQ : mQ A D a b x y = 16*D*Q)
    (h₂ : p=2 → x%8=5 ∧ y%8=5) (hB : p ≠ 2 → (mB a b:ZMod p) ≠ 0) :
    Station A D a b e l₁ l₂ p x y := by
  have hp : p.Prime := Fact.out
  have shared : ∀ (g : ℕ) (t : ℤ), g ≠ 0 → (t:ZMod p) ≠ 0 →
      ExactAt p (g.factorization p) ((g:ℤ)*t) :=
    fun g t hg hu => share_exact hp hg (mt (ZMod.intCast_zmod_eq_zero_iff_dvd t p).mpr hu)
  have hd := Int.natAbs_ne_zero.mpr hD.ne'
  have h16 : 16*D.natAbs ≠ 0 := mul_ne_zero (by decide) hd
  have hE : (16*D.natAbs*l₁*l₂).factorization p = (16*D.natAbs).factorization p := by
    have hi := mt (Nat.prime_dvd_prime_iff_eq hp hl.l₁prime).mp ha
    have hj := mt (Nat.prime_dvd_prime_iff_eq hp hl.l₂prime).mp hb
    rw [Nat.factorization_mul (mul_ne_zero h16 hl.l₁prime.ne_zero) hl.l₂prime.ne_zero,
      Nat.factorization_mul h16 hl.l₁prime.ne_zero]
    simp only [Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hi,
      Nat.factorization_eq_zero_of_not_dvd hj,add_zero]
  refine ⟨?_,h₂,fun he => (ha he).elim,fun he => (hb he).elim,
    fun hp' h' => (hB hp' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h')).elim⟩
  intro j
  rw [moving_value]
  rcases j with _|i
  · simpa [movingFactors,hQ,Int.natCast_natAbs,abs_of_pos hD] using shared _ Q h16 hq
  · fin_cases i
    · simpa [movingFactors] using shared 1 x one_ne_zero hx
    · simpa [movingFactors] using shared 1 y one_ne_zero hy
    · simpa [movingFactors,hU] using shared (2^e) 1 (pow_ne_zero _ (by decide)) (by simp)
    · simpa [movingFactors] using shared 1 _ one_ne_zero hn
    · simpa [movingFactors,hT,Int.natCast_natAbs,abs_of_pos hD] using shared _ T hd ht
    · simpa [movingFactors,hP,hE,Int.natCast_natAbs,abs_of_pos hD] using shared _ W h16 hw

theorem Station.compressed (hl : ExtraPrimes A D a b l₁ l₂)
    (hD : 0 < D) (ha : p ≠ l₁) (hb : p ≠ l₂)
    (h : Overhead a D e) (h₀ : b = 4*z)
    (hx : (x:ZMod p) ≠ 0) (hy : (y:ZMod p) ≠ 0)
    (hU : y-x = (2:ℤ)^e) (hn : (mN a b x y:ZMod p) ≠ 0)
    (hz : (z:ZMod p) ≠ 0) (hc : (mC a b:ZMod p) ≠ 0)
    (h₂ : p=2 → x%8=5 ∧ y%8=5) (hB : p ≠ 2 → (mB a b:ZMod p) ≠ 0)
    (hcase : p=2 ∨ (p:ℤ) ∣ a) :
    Station A D a b e l₁ l₂ p x y := by
  obtain ⟨t,d,ht,hd,hat,hd',hT,hP,hQ⟩ := packet_prices h A b h₀ hU
  have ht' : (t:ZMod p) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    rcases hcase with he|he
    · rw [he]; exact ht
    · exact he.trans hat
  have good : ((mB a b:ZMod p)^2-(z:ZMod p)^2*mC a b*16)*(d:ZMod p) = 0 := by
    rcases hcase with he|he
    · have hv : (d:ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mpr (by rw [he]; exact hd)
      rw [hv,mul_zero]
    · have eq : (a:ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mpr he
      simp only [mB,mC,h₀,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_pow,eq]
      ring
  refine Station.rated hl hD ha hb hx hy hU hn ?_ ?_ ?_ hT hP hQ h₂ hB
  · simp only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat,ht',mul_zero,zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero hc hn)
  · simp only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_pow,ht',mul_zero,zero_sub,sub_zero]
    exact mul_ne_zero (pow_ne_zero _ hz) (neg_ne_zero.mpr (mul_ne_zero hc hn))
  · have ey : (y:ZMod p) - x = 16*d := by rw [← Int.cast_sub,hU,hd']; norm_num
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_pow,ht',mul_zero,zero_sub,sub_zero]
    have eq : (x:ZMod p)*((z:ZMod p)^2*(-((mC a b:ZMod p)*mN a b x y))) -
        (mB a b:ZMod p)^2 * d * mN a b x y = -(z:ZMod p)^2 * mC a b * mN a b x y * y := by
      linear_combination (z:ZMod p)^2 * mC a b * mN a b x y * ey - (mN a b x y:ZMod p) * good
    rw [eq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hz)) hc) hn) hy
end

theorem MovingPlan.two (h : MovingPlan A D a b pB pJ pI pH)
    (hl : ExtraPrimes A D a b l₁ l₂) (hc : Overhead a D e) :
    ∃ x y, Station A D a b e l₁ l₂ 2 x y := by
  have hb := h.b8
  have hi : 2 ≠ l₁ := by have := hl.l₁8; omega
  have hj : 2 ≠ l₂ := by have := hl.l₂8; omega
  have he : (8:ℤ) ∣ (2:ℤ)^e := pow_dvd_pow (2:ℤ) (show 3 ≤ e by have := hc.2.1; omega)
  let x : ℤ := 5-2^e
  have he' : x%8=5 := by unfold x; omega
  have hu : ∀ u : ℤ, u%2=1 → (u:ZMod 2) = 1 := by
    intro u hh
    rw [← Int.cast_one,ZMod.intCast_eq_intCast_iff']
    omega
  have h₀ : (b:ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by omega)
  have h₁ := hu a h.odd
  have hx := hu x (by omega)
  have hz := hu (b/4) (by omega)
  refine ⟨x,5,Station.compressed hl h.Dpos hi hj hc (z:=b/4) (by omega) (by rw [hx]; exact one_ne_zero)
    (by decide) (by unfold x; ring) ?_ (by rw [hz]; exact one_ne_zero) ?_
    (fun _ => ⟨he',by decide⟩) (fun h₂ => (h₂ rfl).elim) (Or.inl rfl)⟩
  · simp [mN,hx,h₀,h₁]
  · simp only [mC,Int.cast_add,Int.cast_pow,Int.cast_mul,h₀,h₁]
    decide

theorem MovingPlan.support (h : MovingPlan A D a b pB pJ pI pH)
    (hl : ExtraPrimes A D a b l₁ l₂) (hc : Overhead a D e)
    (hp : p.Prime) (hp₂ : p ≠ 2) (ha : (p:ℤ) ∣ a) :
    ∃ x y, Station A D a b e l₁ l₂ p x y := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨hi,hj⟩ := hl.apart (ha.trans
    (show a ∣ mGuard A D a b from
      ⟨A*D*b*mB a b*mC a b*mJ A D a b*mI A D a b*mH A D a b,by unfold mGuard; ring⟩))
  have hb : b = 4*(b/4) := by have := h.b8; omega
  have ha₀ : (a:ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ha
  have hb₀ : (b:ZMod p) ≠ 0 := by
    intro he
    exact (Nat.prime_iff_prime_int.mp hp).not_unit (h.cop.isUnit_of_dvd' ha
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he))
  have hz : ((b/4:ℤ):ZMod p) ≠ 0 := by
    intro he
    have hv := congrArg (fun t : ℤ => (t:ZMod p)) hb
    exact hb₀ (by simpa only [Int.cast_mul,he,mul_zero] using hv)
  have h₂ : (2:ZMod p) ≠ 0 := by
    have h₂' := mt (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp₂
    simpa using mt (ZMod.intCast_zmod_eq_zero_iff_dvd (2:ℤ) p).mp
      (show ¬(p:ℤ) ∣ 2 by exact_mod_cast h₂')
  let y : ℤ := -((2:ℤ)^e)
  have hy : (y:ZMod p) ≠ 0 := by simp [y,h₂]
  have hx : ((2*y:ℤ):ZMod p) ≠ 0 := by simp [hy,h₂]
  exact ⟨2*y,y,Station.compressed hl h.Dpos hi hj hc hb hx hy (by unfold y; ring)
    (by simp [mN,hb₀,ha₀,hy]) hz (by simp [mC,hb₀,ha₀]) (fun e' => (hp₂ e').elim)
    (fun _ => by simp [mB,hb₀,ha₀]) (Or.inr ha)⟩

#print axioms MovingPlan.headroom
#print axioms Station.compressed
#print axioms MovingPlan.two
#print axioms MovingPlan.support
end DotsLift.CrossPrime