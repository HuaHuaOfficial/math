import DotsCrossJacobi

/-! H-Ex22.  Q' is checked directly by four reflections.  The two fixed
    divisors of P, the residual divisor of P, and T use the same sign test. -/

namespace DotsLift.CrossPrime
open scoped NumberTheorySymbols
open Symbol
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Symbol

theorem scaled {x y : ℤ} {p : ℕ} (v z : ℤ)
    (hv : J(v | p) = 1) (hx : J(x | p) ≠ 0) (h : (p:ℤ) ∣ v*x - z^2*y) :
    J(x | p) = J(y | p) := by
  have hn : J(v*x | p) ≠ 0 := by rw [jacobiSym.mul_left,hv,one_mul]; exact hx
  have hh := cut_sq z hn h
  rwa [jacobiSym.mul_left,hv,one_mul] at hh

end Symbol

namespace MovingData
variable {A D a b : ℤ} {pB pJ pI pH e l₁ l₂ r s u n t w q : ℕ}
variable (d : MovingData A D a b e l₁ l₂ r s u n t w q)
variable (hp : MovingPlan A D a b pB pJ pI pH)
include d

theorem stamp {j : ℕ} (hj : Odd j) : J((s:ℤ)-r | j) = J(u | j) := by
  rw [d.ueq,jacobiSym.mul_left,two_pow hj d.eeven,one_mul]

theorem r_un : J(u | r) = J(s | r) ∧ J(n | r) = J(s | r) := by
  have hr := d.r8
  rw [← d.stamp (Nat.odd_iff.mpr (show r % 2 = 1 by omega))]
  refine ⟨cut ⟨-1,by ring⟩,?_⟩
  have hn : J(n | r) ≠ 0 := d.apart 5 2 (by decide)
  exact cut_sq b hn ⟨-a^2, by rw [← d.neq, mN]; ring⟩

theorem s_un : J(u | s) = J(s | r) ∧ J(n | s) = J(s | r) := by
  have hs := d.s8
  have hr := d.r8
  have s4 : s%4 = 1 := by omega
  have so : Odd s := Nat.odd_iff.mpr (by omega)
  have he : J((-1)*(r:ℤ) | s) = J(s | r) := by
    rw [jacobiSym.mul_left,neg1 s4,one_mul,one_flip (show r%4 = 1 by omega) so]
  have hn : J(n | s) ≠ 0 := d.apart 5 3 (by decide)
  rw [← d.stamp so, ← he]
  exact ⟨cut ⟨1, by ring⟩, cut_sq a hn ⟨b^2, by rw [← d.neq, mN]; ring⟩⟩

include hp

theorem su : J(s | u) = J(s | r) := by
  have hs := d.s8
  exact (one_flip (show s%4 = 1 by omega) (d.uOdd hp)).trans d.s_un.1

omit hp in
theorem sn : J(s | n) = J(s | r) := by
  have hs := d.s8
  have hn := d.n8
  rw [one_flip (show s%4 = 1 by omega) (Nat.odd_iff.mpr (by omega))]
  exact d.s_un.2

/-- A common expression valid at every prime, including primes at which D
    is not invertible.  The square y may itself have nontrivial content. -/
theorem q_fold : ∃ y : ℤ,
    16*(-(q:ℤ)) = -a^2*r*(A*D)*mB a b*y^2*u +
      (b^2*r*mC a b + mB a b^2*((s:ℤ)-r))*n := by
  obtain ⟨y,hy⟩ := d.t_add hp
  refine ⟨y,?_⟩
  have he := d.q_raw hp
  rw [d.w_raw hp] at he
  unfold mB mC at hy he ⊢
  linear_combination -he - (a^2*(r:ℤ))*hy

theorem rq : J(r | q) = 1 := by
  have h8 := d.r8
  have q8 := d.q8
  have ho : Odd r := Nat.odd_iff.mpr (by omega)
  have hf := flip3 ho (show q%4 = 3 by omega)
  have hn : J(r | q) ≠ 0 := d.apart 2 8 (by decide)
  rw [hf] at hn ⊢
  rw [← jacobiSym.one_left r]
  apply scaled 16 (mB a b*b*s) (sixteen ho) hn
  refine ⟨-(16*((l₁:ℤ)*l₂*w)+mB a b^2*(n+a^2*s)),?_⟩
  rw [mul_neg, d.q_raw hp, ← d.neq, mN]
  ring

omit hp in
theorem sq_read : J(s | q) = -1 := by
  have h8 := d.s8
  have q8 := d.q8
  have ho : Odd s := Nat.odd_iff.mpr (by omega)
  have hf := flip3 ho (show q%4 = 3 by omega)
  have hn : J(s | q) ≠ 0 := d.apart 3 8 (by decide)
  have f := d.signs (j:=s) (by simp)
  rw [hf] at hn ⊢
  rw [← d.sH]
  refine scaled (16*D^2) (a^2*r) ?_ hn ?_
  · rw [jacobiSym.mul_left,sixteen ho,jacobiSym.pow_left,jsq f.nD,one_mul]
  · refine ⟨-D*(a^2*((A-D)*a^2*mB a b - 4*D*b^4)*r-D*mB a b^2*b^2*s),?_⟩
    have he := d.qeq
    unfold mQ mP mT mI mJ mN mB mC at he
    unfold mH mB
    linear_combination D*he

theorem uq : J(u | q) = J(mB a b*mC a b | u) := by
  have q8 := d.q8
  have ho := d.uOdd hp
  have hf := flip3 ho (show q%4 = 3 by omega)
  have hn : J(u | q) ≠ 0 := d.apart 4 8 (by decide)
  rw [hf] at hn ⊢
  apply scaled 16 (b*s) (sixteen ho) hn
  obtain ⟨y,hy⟩ := d.q_fold hp
  refine ⟨-a^2*r*(A*D)*mB a b*y^2 + (mB a b^2-b^2*mC a b)*2^e*n +
    b^2*s*mC a b*a^2*2^e,?_⟩
  rw [hy, ← d.neq]
  unfold mN mB mC
  linear_combination ((b^2-a^2)^2-b^2*(b^2+3*a^2))*(b^2*s-a^2*r)*d.ueq
    + (b^2*s*(b^2+3*a^2)*a^2)*d.ueq

theorem nq : J(n | q) = J(A*D | n) := by
  have n8 := d.n8
  have q8 := d.q8
  have ho : Odd n := Nat.odd_iff.mpr (by omega)
  have hf := flip3 ho (show q%4 = 3 by omega)
  have hn : J(n | q) ≠ 0 := d.apart 5 8 (by decide)
  rw [hf] at hn ⊢
  obtain ⟨y,hy⟩ := d.q_fold hp
  have hs : J(a^2*2^e*16 | n) = 1 := by
    rw [jacobiSym.mul_left,sixteen ho,jacobiSym.mul_left,two_pow ho d.eeven,
      jacobiSym.pow_left,jsq (d.signs (j:=n) (by simp)).na,one_mul,one_mul]
  apply scaled (a^2*2^e*16) (mB a b*b*y*s) hs hn
  refine ⟨a^2*2^e*(b^2*r*mC a b + mB a b^2*((s:ℤ)-r)) -
    A*D*mB a b*y^2*(b^2*s + mB a b*s - n),?_⟩
  rw [mul_assoc (a^2*2^e) 16, hy, ← d.neq]
  unfold mN mB mC
  linear_combination (a^2*r*A*D*(b^2-a^2)*y^2*a^2)*d.ueq

theorem hq : J(-2*(r:ℤ)*s*((s:ℤ)-r)*n | q) = 1 := by
  have hq' := d.q8
  rw [jacobiSym.mul_left,jacobiSym.mul_left,jacobiSym.mul_left,jacobiSym.mul_left,
    neg_two3 hq',d.rq hp,d.sq_read,d.stamp (Nat.odd_iff.mpr (by omega)),d.uq hp,d.nq hp]
  linear_combination -(d.huK hp)

omit hp in
theorem n_character {j : ℕ} (hj : j ∈ [l₁,l₂,r,s,u,n,t,w,q]) (hn : J(n | j) ≠ 0)
    (v z : ℤ) (hv : J(v | j) ≠ 0)
    (hm : (j:ℤ) ∣ v^2*(mC a b*n) - z^2*(A*D*mB a b*u)) :
    J(n | j) = J(mL A D a b | j)*J(u | j) := by
  have hc := (d.signs hj).nC
  have nz : J(mC a b*n | j) ≠ 0 := by rw [jacobiSym.mul_left]; exact mul_ne_zero hc hn
  have he := scaled (v^2) z (by rw [jacobiSym.pow_left,jsq hv]) nz hm
  rw [jacobiSym.mul_left] at he
  calc
    _ = J(mC a b | j)*(J(mC a b | j)*J(n | j)) := by
      rw [← mul_assoc, ← sq, jsq hc, one_mul]
    _ = J(mL A D a b | j)*J(u | j) := by
      rw [he]
      simp only [mL,jacobiSym.mul_left]
      ring

theorem n_at_p {j : ℕ} (hj : j ∈ [l₁,l₂,r,s,u,n,t,w,q])
    (hn : J(n | j) ≠ 0) (hw : (j:ℤ) ∣ (l₁:ℤ)*l₂*w) :
    J(n | j) = J(mL A D a b | j)*J(u | j) := by
  obtain ⟨y,hy⟩ := d.t_add hp
  apply d.n_character hj hn b (a*y) (d.signs hj).nb
  have he : b^2*(mC a b*n) - (a*y)^2*(A*D*mB a b*u) =
      -16*((l₁:ℤ)*l₂*w) := by
    have hh := d.w_raw hp
    unfold mB at hh hy ⊢
    linear_combination hh + (a^2)*hy
  rw [he]
  exact dvd_mul_of_dvd_right hw _

theorem n_at_t : J(n | t) = -J(u | t) := by
  obtain ⟨y,hy⟩ := d.t_add hp
  have hn : J(n | t) ≠ 0 := d.apart 5 6 (by decide)
  have he := d.n_character (j:=t) (by simp) hn 1 y
    (by rw [jacobiSym.one_left]; exact one_ne_zero)
    ⟨-1,by linear_combination hy⟩
  rw [d.tL,neg_one_mul] at he
  exact he

theorem n_at_w : J(n | w) = -J(u | w) := by
  have hn : J(n | w) ≠ 0 := d.apart 5 7 (by decide)
  have he := d.n_at_p hp (j:=w) (by simp) hn (dvd_mul_left _ _)
  rw [d.hwL hp,neg_one_mul] at he
  exact he

omit hp in
theorem lu₁ : J(u | l₁) = 1 := by
  have h := d.l₁8
  exact (d.stamp (j:=l₁) (Nat.odd_iff.mpr (by omega))).symm.trans d.l₁U

omit hp in
theorem lu₂ : J(u | l₂) = -1 := by
  have h := d.l₂8
  exact (d.stamp (j:=l₂) (Nat.odd_iff.mpr (by omega))).symm.trans d.l₂U

theorem ln₁ : J(n | l₁) = -1 := by
  have hn : J(n | l₁) ≠ 0 := d.apart 5 0 (by decide)
  have he := d.n_at_p hp (j:=l₁) (by simp) hn ⟨(l₂:ℤ)*w,by ring⟩
  rw [d.l₁L,d.lu₁,mul_one] at he
  exact he

theorem ln₂ : J(n | l₂) = 1 := by
  have hn : J(n | l₂) ≠ 0 := d.apart 5 1 (by decide)
  have he := d.n_at_p hp (j:=l₂) (by simp) hn ⟨(l₁:ℤ)*w,by ring⟩
  rw [d.l₂L,d.lu₂] at he
  norm_num at he
  exact he

theorem ul₁ : J(l₁ | u) = 1 := by
  have h := d.l₁8
  rw [one_flip (show l₁%4 = 1 by omega) (d.uOdd hp),d.lu₁]

theorem ul₂ : J(l₂ | u) = -1 := by
  have h := d.l₂8
  rw [one_flip (show l₂%4 = 1 by omega) (d.uOdd hp),d.lu₂]

theorem nl₁ : J(l₁ | n) = -1 := by
  have h := d.l₁8
  have hn := d.n8
  rw [one_flip (show l₁%4 = 1 by omega) (Nat.odd_iff.mpr (by omega)),d.ln₁ hp]

theorem nl₂ : J(l₂ | n) = 1 := by
  have h := d.l₂8
  have hn := d.n8
  rw [one_flip (show l₂%4 = 1 by omega) (Nat.odd_iff.mpr (by omega)),d.ln₂ hp]

/-- This is the actual second coordinate of the indicated rational point,
    before removing the two-adic and unit-square factors. -/
theorem htSecond : J(-2*(r:ℤ)*s*((s:ℤ)-r)*n | t) = 1 := by
  have h := d.t8
  have to' : Odd t := Nat.odd_iff.mpr (by omega)
  have hu : J(u | t) ≠ 0 := d.apart 4 6 (by decide)
  have hm : J(-2 | t) = -1 := by
    rw [show (-2:ℤ) = (-1)*2 by norm_num,jacobiSym.mul_left,neg3 (by omega),two17 (Or.inr h),
      mul_one]
  rw [show -2*(r:ℤ)*s = -2*((r:ℤ)*s) by ring,jacobiSym.mul_left,jacobiSym.mul_left,
    jacobiSym.mul_left,hm,d.htRS,d.stamp to',d.n_at_t hp]
  linear_combination jsq hu

#print axioms hq
#print axioms htSecond
#print axioms n_at_w
#print axioms ul₁
#print axioms ul₂
#print axioms nl₁
#print axioms nl₂
end MovingData
end DotsLift.CrossPrime
