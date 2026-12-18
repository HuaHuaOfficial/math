import DotsCrossNatural

/-! The unit parts of the two roots at s and t have opposite characters.
The second congruence is cleared by I, not by division in a residue field. -/
namespace DotsLift.CrossPrime.MovingData
open scoped NumberTheorySymbols
open Symbol
set_option autoImplicit false
set_option maxHeartbeats 620000

variable {A D a b : ℤ} {pB pJ pI pH e l₁ l₂ r s u n t w q : ℕ}
variable (d : MovingData A D a b e l₁ l₂ r s u n t w q)
variable (hp : MovingPlan A D a b pB pJ pI pH)
include d

theorem keyAtS : J(xKey l₁ l₂ r w | s) = 1 := by
  have hs := d.s8
  have ho : Odd s := Nat.odd_iff.mpr (by omega)
  have hx : J(xKey l₁ l₂ r w | s) ≠ 0 := by
    simp only [xKey,Nat.cast_mul,jacobiSym.mul_left]
    exact mul_ne_zero (d.apart 2 3 (by decide))
      (mul_ne_zero (mul_ne_zero (d.apart 0 3 (by decide)) (d.apart 1 3 (by decide)))
        (d.apart 7 3 (by decide)))
  have h : J((-1)*(mJ A D a b*D) | s) = 1 := by
    rw [jacobiSym.mul_left,neg1 (p:=s) (by omega),d.sJ,one_mul]
  rw [← h]
  refine scaled (16*D^2) (a*r) ?_ hx ?_
  · rw [jacobiSym.mul_left,sixteen ho,jacobiSym.pow_left,jsq (d.signs (j:=s) (by simp)).nD,
      one_mul]
  · refine ⟨D*r*(a^2*mJ A D a b-D*mB a b*mC a b*b^2),?_⟩
    have he := d.weq
    unfold xKey
    push_cast
    unfold mP mT mN mJ mI mB mC at he
    unfold mJ mB mC
    linear_combination -(D*(r:ℤ))*he

theorem oppositeS : J((xKey l₁ l₂ r w:ℤ)*q | s) = -1 := by
  have hs := d.s8
  have hq := d.q8
  have ho : Odd q := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.mul_left,d.keyAtS,one_mul,← one_flip (p:=s) (by omega) ho,d.sq_read]

include hp

theorem projectedQ :
    16*mI A D a b*q - (-(mB a b)*(n:ℤ)*a^2*mC a b*mH A D a b*s) =
      (t:ℤ)*(a^2*mI A D a b*r + 4*a^2*D*mB a b*n) := by
  have he : mI A D a b*(mC a b*r+mB a b*((s:ℤ)-r)) =
      a^2*mC a b*mH A D a b*s - 4*a^2*D*t := by
    have hv := d.teq
    unfold mT mJ mI mB mC at hv
    unfold mI mH mB mC
    linear_combination -4*a^2*hv
  have hq := d.q_raw hp
  rw [d.w_raw hp] at hq
  linear_combination (mI A D a b)*hq - (mB a b*(n:ℤ))*he

theorem oppositeT : J((xKey l₁ l₂ r w:ℤ)*q | t) = -1 := by
  have ht := d.t8
  have ho : Odd t := Nat.odd_iff.mpr (by omega)
  have hx : J((xKey l₁ l₂ r w:ℤ)*q | t) ≠ 0 := by
    simp only [xKey,Nat.cast_mul,jacobiSym.mul_left]
    exact mul_ne_zero (mul_ne_zero (d.apart 2 6 (by decide))
      (mul_ne_zero (mul_ne_zero (d.apart 0 6 (by decide)) (d.apart 1 6 (by decide)))
        (d.apart 7 6 (by decide)))) (d.apart 8 6 (by decide))
  have h : J(((r:ℤ)*s)*(mH A D a b*mI A D a b) | t) = -1 := by
    rw [jacobiSym.mul_left,d.htRS,d.tHI,one_mul]
  rw [← h]
  refine scaled ((16*mI A D a b)^2) (mB a b*n*a*mC a b) ?_ hx ?_
  · rw [jacobiSym.pow_left]
    apply jsq
    rw [jacobiSym.mul_left,sixteen ho,one_mul]
    exact (d.signs (j:=t) (by simp)).nI
  · refine ⟨mI A D a b*r*(a^2*(16*mI A D a b*q) -
      mB a b*mC a b*n*(a^2*mI A D a b*r+4*a^2*D*mB a b*n)),?_⟩
    unfold xKey
    push_cast
    linear_combination (mI A D a b*(r:ℤ)*(16*mI A D a b*q))*(d.w_raw hp)
      - (mI A D a b*(r:ℤ)*mB a b*mC a b*n)*(d.projectedQ hp)

#print axioms oppositeS
#print axioms oppositeT
end DotsLift.CrossPrime.MovingData
