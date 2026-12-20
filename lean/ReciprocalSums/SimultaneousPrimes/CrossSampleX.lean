import ReciprocalSums.SimultaneousPrimes.CrossTagX
import ReciprocalSums.SimultaneousPrimes.CrossMove

/-! the simultaneous-prime construction: numerical bridge. MovingData supplies the same r,s in every
    identity. A true point with the prescribed readings is still required. -/
namespace ReciprocalSums.CrossX
open ReciprocalSums.Binary ReciprocalSums.CrossPrime
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {A D a b : ℤ} {pB pJ pI pH e l₁ l₂ r s u n t w q : ℕ}

structure Values (A D a b : ℤ) (e l₁ l₂ r s u n t w q : ℕ) : Prop where
  Uval : (s:ℚ)-r = 2^e*(u:ℚ)
  Nval : N a b r s = n
  Tval : T ((A:ℚ)/D) a b r s = t
  Pval : P ((A:ℚ)/D) a b r s = 16*(l₁:ℚ)*l₂*w
  Qval : Q ((A:ℚ)/D) a b r s = 16*(q:ℚ)

theorem values (hd : 0 < D) (h : MovingData A D a b e l₁ l₂ r s u n t w q) :
    Values A D a b e l₁ l₂ r s u n t w q := by
  have hd' : (D:ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hN := congrArg (fun z : ℤ => (z:ℚ)) h.neq
  have hT := congrArg (fun z : ℤ => (z:ℚ)) h.teq
  have hP := congrArg (fun z : ℤ => (z:ℚ)) h.weq
  have hQ := congrArg (fun z : ℤ => (z:ℚ)) h.qeq
  simp only [mQ,mP,mT,mJ,mI,mN,mB,mC] at hN hT hP hQ
  push_cast at hN hT hP hQ
  refine ⟨?_,?_,?_,?_,?_⟩
  · have hu := congrArg (fun z : ℤ => (z:ℚ)) h.ueq
    simpa only [Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast] using hu
  · exact hN
  · apply mul_left_cancel₀ hd'
    calc
      _ = (a:ℚ)^2*B a b*A*((s:ℚ)-r) - D*C a b*N a b r s := by
        unfold T
        field_simp <;> ring
      _ = _ := by unfold B C N; linear_combination hT
  · apply mul_left_cancel₀ hd'
    calc
      _ = (a:ℚ)^2*((a:ℚ)^2*B a b*A*((s:ℚ)-r)-D*C a b*N a b r s)
          -D*B a b*C a b*N a b r s := by
        unfold P T
        field_simp <;> ring
      _ = _ := by unfold B C N; linear_combination hP
  · apply mul_left_cancel₀ hd'
    calc
      _ = (r:ℚ)*((a:ℚ)^2*((a:ℚ)^2*B a b*A*((s:ℚ)-r)-D*C a b*N a b r s)
          -D*B a b*C a b*N a b r s) -D*(B a b)^2*((s:ℚ)-r)*N a b r s := by
        unfold Q P T
        field_simp <;> ring
      _ = _ := by unfold B C N; linear_combination hQ

/-- No prime symbols or coprimality enter these two units. -/
private theorem valOdd {z : ℤ} (h : z % 2 = 1) : Val (z:ℚ) 0 := by
  have hz : z ≠ 0 := by omega
  refine ⟨by exact_mod_cast hz, ?_⟩
  show padicValRat 2 (z:ℚ) = 0
  have hz2 : ¬ ((2:ℕ):ℤ) ∣ z := by omega
  rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hz2] <;> norm_num

private theorem valOddNat {z : ℕ} (h : z % 2 = 1) : Val (z:ℚ) 0 := by
  have hv := valOdd (z := (z:ℤ)) (by omega)
  simpa only [Int.cast_natCast] using hv

private theorem valTwoPow (m : ℕ) : Val ((2:ℚ)^m) (m:ℤ) := by
  refine ⟨pow_ne_zero _ Binary.two.nz,?_⟩
  show padicValRat 2 ((2:ℚ)^m) = _
  rw [padicValRat.pow]
  exact (congrArg (fun j : ℤ => (m:ℤ)*j) Binary.two.eq).trans (mul_one _)

private theorem under_b_guard (plan : MovingPlan A D a b pB pJ pI pH)
    (h : MovingData A D a b e l₁ l₂ r s u n t w q) : u % 2 = 1 := by
  have hu := (h.primes u (by simp)).eq_two_or_odd
  refine hu.resolve_left ?_
  intro he
  have hf := h.fresh u (by simp)
  apply hf
  have hb := plan.b8
  have hdiv : (u:ℤ) ∣ b := by rw [he]; norm_num <;> omega
  apply hdiv.trans
  unfold mGuard
  exact ⟨A*D*a*mB a b*mC a b*mJ A D a b*mI A D a b*mH A D a b, by ring⟩

theorem sample_anchor (plan : MovingPlan A D a b pB pJ pI pH)
    (h : MovingData A D a b e l₁ l₂ r s u n t w q)
    {Z Y u₀ w₀ : ℚ} (point : Reading ((A:ℚ)/D) a b r s Z Y u₀ w₀) :
    Anchored ((A:ℚ)/D) := by
  have hv := values plan.Dpos h
  have ha : 0 < (a:ℚ) := by exact_mod_cast plan.apos
  have hab : (a:ℚ) < b := by exact_mod_cast plan.alt
  have hr : 0 < (r:ℚ) := by exact_mod_cast (h.primes r (by simp)).pos
  have hu : 0 < (u:ℚ) := by exact_mod_cast (h.primes u (by simp)).pos
  have hrs : (r:ℚ) < s := sub_pos.mp (by rw [hv.Uval]; positivity)
  have ht : 0 < T ((A:ℚ)/D) a b r s := by
    rw [hv.Tval]
    exact_mod_cast (h.primes t (by simp)).pos
  have va := valOdd plan.odd
  have vb : Val (b:ℚ) 2 := by
    have hb := plan.b8
    have hb4 : b = 4*(b/4) := by omega
    rw [show (b:ℚ) = 4*((b/4:ℤ):ℚ) by exact_mod_cast hb4]
    have h4 := valTwoPow 2
    norm_num at h4
    exact h4.times (valOdd (by omega))
  have vr := valOddNat (z:=r) (by have := h.r8; omega)
  have vs := valOddNat (z:=s) (by have := h.s8; omega)
  obtain ⟨j,hj⟩ := h.eeven
  refine crossing_anchor (j:=(j:ℤ)) ha hab hr hrs ht va vb vr vs ?_ ?_ ?_ point
  · rw [hv.Uval]
    have vd := (valTwoPow e).times (valOddNat (under_b_guard plan h))
    rw [show (j:ℤ)+j=(e:ℤ)+0 by omega]
    exact vd
  · rw [hv.Tval]
    exact valOddNat (by have := h.t8; omega)
  · rw [hv.Pval]
    have h16 := valTwoPow 4
    norm_num at h16
    have v₁ := valOddNat (z:=l₁) (by have := h.l₁8; omega)
    have v₂ := valOddNat (z:=l₂) (by have := h.l₂8; omega)
    have vw := valOddNat (z:=w) (by have := h.w8; omega)
    exact ((h16.times v₁).times v₂).times vw

end ReciprocalSums.CrossX
