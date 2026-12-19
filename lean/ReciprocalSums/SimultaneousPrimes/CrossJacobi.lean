import ReciprocalSums.SimultaneousPrimes.CrossSym
import ReciprocalSums.SimultaneousPrimes.CrossMove
import Mathlib.Data.List.Nodup

/-! The simultaneous-prime construction.  The common numerator A*D represents K=A/D for
    quadratic characters at the fresh primes, whether or not K is a square.
    No auxiliary odd-part factorization of K is needed. -/

namespace ReciprocalSums.CrossPrime

open scoped NumberTheorySymbols
open Symbol
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {A D a b : ℤ} {pB pJ pI pH : ℕ}

namespace MovingPlan

variable (hp : MovingPlan A D a b pB pJ pI pH)
include hp

theorem bcNat : ∃ B C : ℕ, mB a b = (B:ℤ) ∧ mC a b = (C:ℤ) ∧
    B % 4 = 3 ∧ C % 4 = 3 := by
  have ha := hp.apos
  have hb := hp.alt
  let B := (mB a b).toNat
  let C := (mC a b).toNat
  have hB : mB a b = (B:ℤ) := (Int.toNat_of_nonneg (show 0 ≤ mB a b by
    unfold mB
    nlinarith [mul_pos (sub_pos.mpr hb) (show 0 < b+a by linarith)])).symm
  have hC : mC a b = (C:ℤ) := (Int.toNat_of_nonneg (show 0 ≤ mC a b by
    unfold mC
    positivity)).symm
  refine ⟨B,C,hB,hC,?_⟩
  obtain ⟨k,hk⟩ := Int.odd_iff.mpr hp.odd
  obtain ⟨v,hv⟩ : ∃ v : ℤ, b = 8*v+4 := ⟨b/8, by have := hp.b8; omega⟩
  have h1 : (B:ℤ) = 4*(16*v^2 + 16*v + 3 - k^2 - k)+3 := by
    rw [← hB, mB, hk, hv]; ring
  have h2 : (C:ℤ) = 4*(16*v^2 + 16*v + 4 + 3*k^2 + 3*k)+3 := by
    rw [← hC, mC, hk, hv]; ring
  omega

theorem quarter : ∃ v : ℕ, b = 4*(v:ℤ) ∧ Odd v := by
  have ha := hp.apos
  have hb := hp.alt
  have h8 := hp.b8
  exact ⟨(b/4).toNat, by omega, Nat.odd_iff.mpr (by omega)⟩

theorem adNat : ∃ k : ℕ, A*D = (k:ℤ) ∧ 0 < k := by
  have hx := mul_pos hp.Apos hp.Dpos
  exact ⟨(A*D).toNat, (Int.toNat_of_nonneg hx.le).symm, by omega⟩

end MovingPlan

/-- All nine exclusions at a single fresh prime, not just at the
    two auxiliary divisors of the fourth linear section. -/
structure FreshSigns (A D a b : ℤ) (j : ℕ) : Prop where
  nA : J(A | j) ≠ 0
  nD : J(D | j) ≠ 0
  na : J(a | j) ≠ 0
  nb : J(b | j) ≠ 0
  nB : J(mB a b | j) ≠ 0
  nC : J(mC a b | j) ≠ 0
  nJ : J(mJ A D a b | j) ≠ 0
  nI : J(mI A D a b | j) ≠ 0
  nH : J(mH A D a b | j) ≠ 0

namespace MovingData

variable {e l₁ l₂ r s u n t w q : ℕ}
variable (d : MovingData A D a b e l₁ l₂ r s u n t w q)
variable (hp : MovingPlan A D a b pB pJ pI pH)
include d

theorem apart (i j : Fin 9) (h : i ≠ j) :
    J(([l₁,l₂,r,s,u,n,t,w,q].get i : ℕ) | [l₁,l₂,r,s,u,n,t,w,q].get j) ≠ 0 := by
  exact pair_nz (d.primes _ (List.get_mem [l₁,l₂,r,s,u,n,t,w,q] i)) (d.primes _ (List.get_mem [l₁,l₂,r,s,u,n,t,w,q] j))
    (fun hij => h (d.distinct.injective_get hij))

theorem signs {j : ℕ} (hj : j ∈ [l₁,l₂,r,s,u,n,t,w,q]) : FreshSigns A D a b j := by
  have h := prime_nz (d.primes j hj) (d.fresh j hj)
  simp only [mGuard, jacobiSym.mul_left, mul_ne_zero_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩,h₈⟩,h₉⟩ := h
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩

include hp in
theorem uOdd : Odd u := by
  rcases (d.primes u (by simp)).eq_two_or_odd' with h|h
  · exfalso
    apply d.fresh u (by simp)
    have h₂ : (u:ℤ) ∣ b := by rw [h]; have := hp.b8; norm_num; omega
    unfold mGuard
    exact dvd_trans h₂ ⟨A*D*a*mB a b*mC a b*mJ A D a b*mI A D a b*mH A D a b, by ring⟩
  · exact h

theorem htRS : J((r:ℤ)*s | t) = 1 := by
  have r8 := d.r8
  have s8 := d.s8
  have t8 := d.t8
  have r4 : r%4 = 1 := by omega
  have s4 : s%4 = 1 := by omega
  have so : Odd s := Nat.odd_iff.mpr (by omega)
  have to' : Odd t := Nat.odd_iff.mpr (by omega)
  have hr : J(t | r) = J(mJ A D a b*D*s | r) := by
    have hc : J(D^2*(t:ℤ) | r) = J(mJ A D a b*D*s | r) := by
      apply cut
      exact ⟨-mI A D a b*D, by
        have he := d.teq
        unfold mT at he
        linear_combination -D * he⟩
    rwa [jacobiSym.mul_left, jacobiSym.pow_left, jsq (d.signs (j:=r) (by simp)).nD,
      one_mul] at hc
  have hs : J(t | s) = J(mI A D a b*D*r | s) := by
    have hc : J(D^2*(t:ℤ) | s) = J((-1)*(mI A D a b*D*r) | s) := by
      apply cut
      exact ⟨mJ A D a b*D, by
        have he := d.teq
        unfold mT at he
        linear_combination -D * he⟩
    rwa [jacobiSym.mul_left, jacobiSym.pow_left, jsq (d.signs (j:=s) (by simp)).nD,
      one_mul, jacobiSym.mul_left, neg1 s4, one_mul] at hc
  have hsr : J(r | s) ≠ 0 := d.apart 2 3 (by decide)
  rw [jacobiSym.mul_left, one_flip r4 to', one_flip s4 to', hr, hs,
    jacobiSym.mul_left, d.rJ, jacobiSym.mul_left (mI A D a b*D), d.sI, ← one_flip r4 so]
  linear_combination jsq hsr

theorem htJH : J(mJ A D a b*mH A D a b | t) = -1 := by
  have eq : J(mJ A D a b*s | t) = J(mI A D a b*r | t) :=
    cut ⟨D, by rw [mul_comm (t:ℤ) D]; exact d.teq⟩
  have h := d.htRS
  rw [jacobiSym.mul_left, jacobiSym.mul_left] at eq
  rw [jacobiSym.mul_left] at h
  have hr : J(r | t) ≠ 0 := d.apart 2 6 (by decide)
  have hi : J(mJ A D a b | t) = J(mI A D a b | t) := by
    calc
      _ = J(mJ A D a b | t)*J(s | t)*J(r | t) := by
        rw [mul_assoc, mul_comm J(s | t), h, mul_one]
      _ = J(mI A D a b | t) := by rw [eq, mul_assoc, ← sq, jsq hr, mul_one]
  rw [jacobiSym.mul_left, hi, mul_comm, ← jacobiSym.mul_left]
  exact d.tHI

theorem t_add_raw : D*((t:ℤ)+mC a b*n) = a^2*mB a b*A*((2:ℤ)^e*u) := by
  rw [mul_add, ← d.teq, ← d.neq, ← d.ueq]
  unfold mT mJ mI mN mB mC
  ring

include hp

theorem t_add : ∃ y : ℤ, (t:ℤ)+mC a b*n = A*D*mB a b*y^2*u := by
  obtain ⟨y,hy⟩ := divided_square d.eeven d.ediv
  refine ⟨y, mul_left_cancel₀ hp.Dpos.ne' ?_⟩
  rw [d.t_add_raw]
  linear_combination (mB a b*A*(u:ℤ))*hy

theorem t_deep : ∃ v : ℤ, (t:ℤ)+mC a b*n = 4096*(A*D)*v := by
  obtain ⟨v,hv⟩ := d.ediv
  refine ⟨mB a b*v*u, mul_left_cancel₀ hp.Dpos.ne' ?_⟩
  rw [d.t_add_raw]
  linear_combination (mB a b*A*(u:ℤ))*hv

theorem w_raw : 16*((l₁:ℤ)*l₂*w) = a^2*t - mB a b*mC a b*n := by
  apply mul_left_cancel₀ hp.Dpos.ne'
  have he := d.weq
  unfold mP at he
  rw [d.teq, d.neq] at he
  linear_combination -he

theorem q_raw : 16*(q:ℤ) = (r:ℤ)*(16*((l₁:ℤ)*l₂*w)) - mB a b^2*((s:ℤ)-r)*n := by
  apply mul_left_cancel₀ hp.Dpos.ne'
  have he := d.qeq
  unfold mQ at he
  rw [d.weq, d.neq] at he
  linear_combination -he


/-- The actual identity modulo AD is W ≡ (b/4)^2 t; it remains valid
    when the denominator D itself contains 2 or a high odd power. -/
theorem hwL : J(mL A D a b | w) = -1 := by
  let W := l₁*l₂*w
  have h₁ := d.l₁8
  have h₂ := d.l₂8
  have hw := d.w8
  have ht := d.t8
  have ht' : Odd t := Nat.odd_iff.mpr (by omega)
  have o₁ : Odd l₁ := Nat.odd_iff.mpr (by omega)
  have o₂ : Odd l₂ := Nat.odd_iff.mpr (by omega)
  have ow : Odd w := Nat.odd_iff.mpr (by omega)
  have oW : Odd W := (o₁.mul o₂).mul ow
  have hW : 16*(W:ℤ) = a^2*t - mB a b*mC a b*n := by
    unfold W; push_cast; exact d.w_raw hp
  have hprod (z : ℤ) : J(z | W) = J(z | l₁)*J(z | l₂)*J(z | w) := by
    unfold W
    rw [jacobiSym.mul_right' _ (o₁.mul o₂).pos.ne' ow.pos.ne',
      jacobiSym.mul_right' _ o₁.pos.ne' o₂.pos.ne']
  have fresh (j : ℕ) (hj : j ∈ [l₁,l₂,r,s,u,n,t,w,q]) :
      J(mB a b*mC a b | j) ≠ 0 ∧ J(A*D | j) ≠ 0 := by
    have f := d.signs hj
    rw [jacobiSym.mul_left, jacobiSym.mul_left]
    exact ⟨mul_ne_zero f.nB f.nC, mul_ne_zero f.nA f.nD⟩
  have f₁ := fresh l₁ (by simp)
  have f₂ := fresh l₂ (by simp)
  have f₃ := fresh w (by simp)
  have nzBC : J(mB a b*mC a b | W) ≠ 0 := by
    rw [hprod]; exact mul_ne_zero (mul_ne_zero f₁.1 f₂.1) f₃.1
  have nzAD : J(A*D | W) ≠ 0 := by
    rw [hprod]; exact mul_ne_zero (mul_ne_zero f₁.2 f₂.2) f₃.2
  have hbc : J(mB a b*mC a b | W) = J(mB a b*mC a b | t) := by
    obtain ⟨B,C,hB,hC,b4,c4⟩ := hp.bcNat
    have bc4 : B*C%4 = 1 := by rw [Nat.mul_mod,b4,c4]
    have ho : Odd (B*C) := Nat.odd_iff.mpr (by omega)
    rw [hB,hC,← Nat.cast_mul,one_flip bc4 oW] at nzBC
    rw [hB,hC,← Nat.cast_mul,one_flip bc4 oW,one_flip bc4 ht']
    have hz : J(16*(W:ℤ) | B*C) ≠ 0 := by rw [jacobiSym.mul_left,sixteen ho,one_mul]; exact nzBC
    have he : J(16*(W:ℤ) | B*C) = J(t | B*C) :=
      cut_sq a hz ⟨-(n:ℤ), by rw [hW,hB,hC,Nat.cast_mul]; ring⟩
    rwa [jacobiSym.mul_left,sixteen ho,one_mul] at he
  have had : J(A*D | W) = J(A*D | t) := by
    obtain ⟨k,hk,_⟩ := hp.adNat
    obtain ⟨v,hv,ov⟩ := hp.quarter
    obtain ⟨z,hz⟩ := d.t_deep hp
    rw [hk] at nzAD ⊢
    apply right_sq oW ht' ov nzAD
    refine ⟨-64*mB a b*z, mul_left_cancel₀ (show (16:ℤ) ≠ 0 by decide) ?_⟩
    have he : 16*((W:ℤ) - (v:ℤ)*v*t) = -mB a b*((t:ℤ)+mC a b*n) := by
      rw [mul_sub,hW]
      unfold mB mC
      rw [hv]
      ring
    rw [he,hz,hk]
    ring
  have hh : J(mL A D a b | W) = J(mL A D a b | t) := by
    unfold mL
    rw [mul_assoc (mB a b*mC a b),jacobiSym.mul_left,jacobiSym.mul_left _ _ t,hbc,had]
  rw [hprod,d.l₁L,d.l₂L,d.tL] at hh
  simpa using hh

theorem t_bc {B C : ℕ} (hB : mB a b = (B:ℤ)) (hC : mC a b = (C:ℤ))
    (b4 : B%4 = 3) (c4 : C%4 = 3) :
    J(mB a b*mC a b | t) = J(mB a b*mC a b | u)*J(A*D | C) := by
  have ht := d.t8
  have t4 : t%4 = 3 := by omega
  have ot : Odd t := Nat.odd_iff.mpr (by omega)
  have bc4 : B*C%4 = 1 := by rw [Nat.mul_mod,b4,c4]
  have bpos : B ≠ 0 := by omega
  have cpos : C ≠ 0 := by omega
  have ft := d.signs (j:=t) (by simp)
  have jB : J(t | B) ≠ 0 := by
    rw [jacobiSym.quadratic_reciprocity_three_mod_four t4 b4, ← hB]
    exact neg_ne_zero.mpr ft.nB
  have jC : J(t | C) ≠ 0 := by
    rw [jacobiSym.quadratic_reciprocity_three_mod_four t4 c4, ← hC]
    exact neg_ne_zero.mpr ft.nC
  obtain ⟨y,hy⟩ := d.t_add hp
  obtain ⟨z,hz⟩ := divided_square d.eeven d.ediv
  have hn : (n:ℤ) = D^2*z^2*u + mB a b*s := by
    rw [← hz, mul_assoc (a^2), ← d.ueq, ← d.neq]
    unfold mB mN; ring
  have eb : J(t | B) = J((-1)*(u:ℤ) | B) := by
    apply cut_sq (2*a*D*z) jB
    refine ⟨A*D*y^2*u - mC a b*s - D^2*z^2*u, ?_⟩
    rw [← hB]
    have h := hy
    rw [hn] at h
    unfold mB mC at h ⊢
    linear_combination h
  have ec : J(t | C) = J((-1)*((A*D)*u) | C) := by
    apply cut_sq (2*a*y) jC
    refine ⟨A*D*y^2*u - n, ?_⟩
    rw [← hC]
    unfold mB mC at hy
    unfold mC
    linear_combination hy
  rw [hB,hC,← Nat.cast_mul,one_flip bc4 ot,one_flip bc4 (d.uOdd hp),
      jacobiSym.mul_right' _ bpos cpos,jacobiSym.mul_right' _ bpos cpos,
      eb,ec,jacobiSym.mul_left,jacobiSym.mul_left _ _ C,jacobiSym.mul_left (A*D),
      neg3 b4,neg3 c4]
  ring

/-- In (10), reflection against the positive numerator AD treats v₂(K)
    of either sign without an odd-part convention for rational numbers. -/
theorem huK : J(mB a b*mC a b | u)*J(A*D | n) = -1 := by
  obtain ⟨B,C,hB,hC,b4,c4⟩ := hp.bcNat
  have ht := d.t8
  have hn := d.n8
  obtain ⟨v,hv⟩ := d.t_deep hp
  have hc : J(A*D | C)*J(A*D | n) = J(A*D | t) := by
    obtain ⟨k,hk,kpos⟩ := hp.adNat
    have he : (↑(C*n) : ℤ) + t = 4096*(A*D)*v := by
      rw [Nat.cast_mul, add_comm, ← hC]
      exact hv
    have h8 : C*n%8 = 1 := by
      have h8' : (↑(C*n) : ℤ)+t = 4096*(A*D*v) := by rw [he]; ring
      omega
    rw [← jacobiSym.mul_right' _ (by omega : C ≠ 0) (by omega : n ≠ 0),hk]
    exact signed_period kpos h8 ht ⟨4096*v, by rw [he,hk]; ring⟩
  have ft := d.signs (j:=t) (by simp)
  have nz : J(A*D | t) ≠ 0 := by rw [jacobiSym.mul_left]; exact mul_ne_zero ft.nA ft.nD
  rw [← hc] at nz
  have sqC := jsq (mul_ne_zero_iff.mp nz).1
  have h := d.tL
  unfold mL at h
  rw [mul_assoc (mB a b*mC a b),jacobiSym.mul_left,d.t_bc hp hB hC b4 c4,← hc] at h
  calc
    _ = J(mB a b*mC a b | u)*J(A*D | C)*(J(A*D | C)*J(A*D | n)) := by
      linear_combination -(J(mB a b*mC a b | u)*J(A*D | n))*sqC
    _ = -1 := h


end MovingData
end ReciprocalSums.CrossPrime
