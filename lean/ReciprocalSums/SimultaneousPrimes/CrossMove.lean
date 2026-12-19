import ReciprocalSums.SimultaneousPrimes.CrossForms
import Mathlib.Tactic.FinCases
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-! Integral coefficients for The simultaneous-prime construction.  If K=A/D, mJ,mI,mH,mT,mP,mQ
    are the corresponding rational forms multiplied by D.
    No formal analogue of prime selection is assumed here. -/

namespace ReciprocalSums.CrossPrime
open scoped NumberTheorySymbols
set_option autoImplicit false
set_option maxHeartbeats 900000

def mB (a b : ℤ) := b^2-a^2
def mC (a b : ℤ) := b^2+3*a^2
def mJ (A D a b : ℤ) := a^2 * mB a b * A - mC a b * b^2 * D
def mI (A D a b : ℤ) := a^2 * (mB a b * A - mC a b * D)
def mH (A D a b : ℤ) := mB a b * A - (5*b^2-a^2)*D
def mN (a b r s : ℤ) := b^2*s-a^2*r
def mT (A D a b r s : ℤ) := mJ A D a b*s-mI A D a b*r
def mP (A D a b r s : ℤ) :=
  a^2*mT A D a b r s-D*mB a b*mC a b*mN a b r s
def mQ (A D a b r s : ℤ) :=
  r*mP A D a b r s-D*mB a b^2*(s-r)*mN a b r s
def mL (A D a b : ℤ) := mB a b*mC a b*A*D
def mGuard (A D a b : ℤ) :=
  A*D*a*b*mB a b*mC a b*mJ A D a b*mI A D a b*mH A D a b

def moving (A D a b : ℤ) : Forms 6 :=
  ⟨![1,0,-1,-a^2,-mI A D a b,-a^2*mJ A D a b],
   ![0,1,1,b^2,mJ A D a b,a^2*mJ A D a b-D*mB a b*mC a b*b^2],
   -a^4*mH A D a b,a^2*((A-D)*a^2*mB a b-4*D*b^4),-D*mB a b^2*b^2⟩

def movingFactors (D : ℤ) (e l₁ l₂ : ℕ) : Slot 6 → ℕ
  | some i => ![1,1,2^e,1,D.natAbs,16*D.natAbs*l₁*l₂] i
  | none => 16*D.natAbs

/-- the simultaneous-prime construction. Marks are primes with exact valuation one in the
    indicated numerator and not dividing any entry of the exclusion product. -/
def mPrivate (v avoid : ℤ) (p : ℕ) : Prop :=
  p.Prime ∧ 43 < p ∧ ExactAt p 1 v ∧ ¬ (p:ℤ) ∣ avoid

structure MovingPlan (A D a b : ℤ) (pB pJ pI pH : ℕ) : Prop where
  Apos : 0 < A
  Dpos : 0 < D
  large : 25*D < A
  apos : 0 < a
  alt : a < b
  cop : IsCoprime a b
  odd : a % 2 = 1
  b8 : b % 8 = 4
  old : ∀ p : ℕ, p.Prime → p ≠ 2 → (p:ℤ) ∣ 105*A*D*(A-D) → (p:ℤ) ∣ a
  high : ∃ h : ℕ, D ∣ (2:ℤ)^h*a
  guard : mGuard A D a b ≠ 0
  markB : mPrivate (mB a b)
    (A*D*a*b*mC a b*mJ A D a b*mI A D a b*mH A D a b) pB
  markJ : mPrivate (mJ A D a b)
    (A*D*a*b*mB a b*mC a b*mI A D a b*mH A D a b) pJ
  markI : mPrivate (mI A D a b)
    (A*D*a*b*mB a b*mC a b*mJ A D a b*mH A D a b) pI
  markH : mPrivate (mH A D a b)
    (A*D*a*b*mB a b*mC a b*mJ A D a b*mI A D a b) pH
  regular : Nondegenerate (moving A D a b)
  box : ∃ u₀ u₁ v₀ v₁ : ℚ, (0 < u₀ ∧ u₀ < u₁ ∧ 0 < v₀ ∧ v₀ < v₁) ∧
    ∀ x y : ℝ, (u₀:ℝ) ≤ x → x ≤ (u₁:ℝ) → (v₀:ℝ) ≤ y → y ≤ (v₁:ℝ) →
      ∀ j, 0 < V (moving A D a b) x y j

/-- The seven quotients, plus the two fixed primes from the old part of P.
    The rational characters use integral representatives modulo squares. -/
structure MovingData (A D a b : ℤ) (e l₁ l₂ r s u n t w q : ℕ) : Prop where
  primes : ∀ p ∈ [l₁,l₂,r,s,u,n,t,w,q], Nat.Prime p
  distinct : [l₁,l₂,r,s,u,n,t,w,q].Nodup
  fresh : ∀ p ∈ [l₁,l₂,r,s,u,n,t,w,q], ¬ (p:ℤ) ∣ mGuard A D a b
  eeven : Even e
  elarge : 12 ≤ e
  ediv : (4096:ℤ)*D^2 ∣ a^2*(2:ℤ)^e
  l₁8 : l₁ % 8 = 5
  l₂8 : l₂ % 8 = 5
  r8 : r % 8 = 5
  s8 : s % 8 = 5
  n8 : n % 8 = 3
  t8 : t % 8 = 7
  w8 : w % 8 = 7
  q8 : q % 8 = 3
  ueq : (s:ℤ)-r = (2:ℤ)^e*u
  neq : mN a b r s = (n:ℤ)
  teq : mT A D a b r s = D*t
  weq : mP A D a b r s = 16*D*l₁*l₂*w
  qeq : mQ A D a b r s = 16*D*q
  l₁L : J(mL A D a b | l₁) = -1
  l₂L : J(mL A D a b | l₂) = -1
  l₁U : J((s:ℤ)-r | l₁) = 1
  l₂U : J((s:ℤ)-r | l₂) = -1
  rJ : J(mJ A D a b*D | r) = -1
  sJ : J(mJ A D a b*D | s) = 1
  sI : J(mI A D a b*D | s) = -1
  sH : J(mH A D a b*D | s) = -1
  tL : J(mL A D a b | t) = -1
  tHI : J(mH A D a b*mI A D a b | t) = -1

theorem moving_coordinates (A D a b : ℤ) : Coordinates (moving A D a b) :=
  ⟨0,1,rfl,rfl,rfl,rfl⟩

theorem moving_value (A D a b r s : ℤ) :
    V (moving A D a b) r s =
      fun j => match j with
        | some i => ![r,s,s-r,mN a b r s,mT A D a b r s,mP A D a b r s] i
        | none => mQ A D a b r s := by
  funext j
  rcases j with _|i
  · simp [V,moving,mQ,mP,mT,mN,mH,mI,mJ,mB,mC] <;> ring
  · fin_cases i <;>
      simp [V,moving,mP,mT,mN,mH,mI,mJ,mB,mC] <;> ring

theorem moving_disc (A D a b : ℤ) :
    disc (moving A D a b) =
      a^4 * (((A-D)*a^2*mB a b-4*D*b^4)^2 - 4*mH A D a b*D*mB a b^2*b^2) := by
  simp [disc,moving] <;> ring

end ReciprocalSums.CrossPrime
