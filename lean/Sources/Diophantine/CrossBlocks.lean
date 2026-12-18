import DotsCrossQR
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Group.Even

/-!
The two H-Ex22 elimination blocks, with the signs read at the actual primes.
A word is an integer representative after removing the three pivots. Exponents
need not be pre-reduced modulo two. The conclusions are parity, then a
rational square certificate. No statement about a local Kummer image is
assumed by the arithmetic lemmas.
-/

namespace DotsLift.CrossPrime
open scoped NumberTheorySymbols
open Symbol
set_option autoImplicit false
set_option maxHeartbeats 480000

def firstWord (l₁ l₂ s t i j k m : ℕ) : ℕ := l₁^i*l₂^j*s^k*t^m
def secondWord (u n i j k m : ℕ) : ℤ := (-1:ℤ)^i * 2^j * (u:ℤ)^k * (n:ℤ)^m

def FirstRows (l₁ l₂ s u n t : ℕ) (x : ℚ) : Prop :=
  ∃ (i j k m : ℕ) (z : ℚ),
    x = z^2*(firstWord l₁ l₂ s t i j k m:ℚ) ∧
    firstWord l₁ l₂ s t i j k m % 8 = 1 ∧
    J(firstWord l₁ l₂ s t i j k m | u) = 1 ∧
    J(firstWord l₁ l₂ s t i j k m | n) = 1

def SecondRows (l₁ l₂ r u n t : ℕ) (x : ℚ) : Prop :=
  ∃ (i j k m : ℕ) (z : ℚ),
    x = z^2*(secondWord u n i j k m:ℚ) ∧
    J(secondWord u n i j k m | r) = 1 ∧
    J(secondWord u n i j k m | l₁) = 1 ∧
    J(secondWord u n i j k m | l₂) = 1 ∧
    J(secondWord u n i j k m | t) = 1

namespace Symbol

theorem pow_even {x : ℤ} {p i : ℕ} (hx : J(x | p) ≠ 0) (he : Even i) :
    J(x | p)^i = 1 := by
  obtain ⟨d,hd⟩ := he
  rw [hd, ← two_mul, pow_mul, jsq hx, one_pow]

theorem neg_even {i : ℕ} : (-1:ℤ)^i = 1 ↔ Even i :=
  neg_one_pow_eq_one_iff_even (by decide)

theorem neg_sq (i : ℕ) : ((-1:ℤ)^i)^2 = 1 := by
  rw [← pow_mul, mul_comm i 2, pow_mul, show (-1:ℤ)^2 = 1 by decide, one_pow]

end Symbol

namespace MovingData
variable {A D a b : ℤ} {pB pJ pI pH e l₁ l₂ r s u n t w q : ℕ}
variable (d : MovingData A D a b e l₁ l₂ r s u n t w q)
variable (hp : MovingPlan A D a b pB pJ pI pH)
include d hp

/-- The two-adic sign first removes t and identifies the remaining
    parity at s. The two odd rows have independent columns for either
    value of the unknown mutual character of r and s. -/
theorem first_kernel (i j k m : ℕ)
    (h8 : firstWord l₁ l₂ s t i j k m % 8 = 1)
    (hu : J(firstWord l₁ l₂ s t i j k m | u) = 1)
    (hn : J(firstWord l₁ l₂ s t i j k m | n) = 1) :
    Even i ∧ Even j ∧ Even k ∧ Even m := by
  have h₁ := d.l₁8
  have h₂ := d.l₂8
  have hs := d.s8
  have ht := d.t8
  have h₁₀ : l₁ ≠ 0 := by omega
  have h₂₀ : l₂ ≠ 0 := by omega
  have hs₀ : s ≠ 0 := by omega
  have ht₀ : t ≠ 0 := by omega
  have hfac (x : ℤ) : J(x | firstWord l₁ l₂ s t i j k m) =
      J(x | l₁)^i * J(x | l₂)^j * J(x | s)^k * J(x | t)^m := by
    unfold firstWord
    rw [jacobiSym.mul_right' _ (mul_ne_zero (mul_ne_zero (pow_ne_zero i h₁₀)
        (pow_ne_zero j h₂₀)) (pow_ne_zero k hs₀)) (pow_ne_zero m ht₀),
      jacobiSym.mul_right' _ (mul_ne_zero (pow_ne_zero i h₁₀) (pow_ne_zero j h₂₀))
        (pow_ne_zero k hs₀),jacobiSym.mul_right' _ (pow_ne_zero i h₁₀) (pow_ne_zero j h₂₀)]
    simp only [jacobiSym.pow_right]
  have em : Even m := by
    have h := neg1 (show firstWord l₁ l₂ s t i j k m % 4 = 1 by omega)
    rw [hfac, neg1 (p:=l₁) (by omega), neg1 (p:=l₂) (by omega), neg1 (p:=s) (by omega),
      neg3 (p:=t) (by omega)] at h
    exact neg_even.mp (by simpa only [one_pow,one_mul] using h)
  have tu : J(t | u) ≠ 0 := d.apart 6 4 (by decide)
  have tn : J(t | n) ≠ 0 := d.apart 6 5 (by decide)
  have sr : J(s | r) ≠ 0 := d.apart 3 2 (by decide)
  simp only [firstWord,Nat.cast_mul,Nat.cast_pow,jacobiSym.mul_left,jacobiSym.pow_left,
    d.ul₁ hp,d.ul₂ hp,d.su hp,pow_even tu em,one_pow,one_mul,mul_one] at hu
  simp only [firstWord,Nat.cast_mul,Nat.cast_pow,jacobiSym.mul_left,jacobiSym.pow_left,
    d.nl₁ hp,d.nl₂ hp,d.sn,pow_even tn em,one_pow,one_mul,mul_one] at hn
  have he : (-1:ℤ)^i = (-1:ℤ)^j := mul_right_cancel₀ (pow_ne_zero k sr) (hn.trans hu.symm)
  have hk := two17 (Or.inl h8)
  rw [hfac,two5 h₁,two5 h₂,two5 hs,two17 (Or.inr ht),he,← sq,neg_sq,one_mul,one_pow,
    mul_one] at hk
  have ek := neg_even.mp hk
  rw [pow_even sr ek,mul_one] at hn hu
  exact ⟨neg_even.mp hn,neg_even.mp hu,ek,em⟩

/-- On the second coordinate the two auxiliary rows agree precisely
    when the exponents at u and n have equal parity. This kills the
    unknown entry of the r-row. The t-row is only used at the end. -/
theorem second_kernel (i j k m : ℕ)
    (hr : J(secondWord u n i j k m | r) = 1)
    (h₁ : J(secondWord u n i j k m | l₁) = 1)
    (h₂ : J(secondWord u n i j k m | l₂) = 1)
    (ht : J(secondWord u n i j k m | t) = 1) :
    Even i ∧ Even j ∧ Even k ∧ Even m := by
  have hl := d.l₁8
  have hm := d.l₂8
  have hs := d.r8
  have hw := d.t8
  simp only [secondWord,jacobiSym.mul_left,jacobiSym.pow_left] at h₁ h₂ hr ht
  rw [neg1 (p:=l₁) (by omega),two5 hl,d.lu₁,d.ln₁ hp] at h₁
  rw [neg1 (p:=l₂) (by omega),two5 hm,d.lu₂,d.ln₂ hp] at h₂
  simp only [one_pow,one_mul,mul_one] at h₁ h₂
  have hj : (-1:ℤ)^j ≠ 0 := pow_ne_zero _ (by decide)
  have he : (-1:ℤ)^k = (-1:ℤ)^m := mul_left_cancel₀ hj (h₂.trans h₁.symm)
  have ekm : Even (k+m) := neg_even.mp (by rw [pow_add,he,← sq,neg_sq])
  have sr : J(s | r) ≠ 0 := d.apart 3 2 (by decide)
  rw [neg1 (p:=r) (by omega),two5 hs,d.r_un.1,d.r_un.2,one_pow,one_mul,
    mul_assoc,← pow_add,pow_even sr ekm,mul_one] at hr
  have ej := neg_even.mp hr
  rw [hr,one_mul] at h₁ h₂
  have em := neg_even.mp h₁
  have ek := neg_even.mp h₂
  have ut : J(u | t) ≠ 0 := d.apart 4 6 (by decide)
  have nt : J(n | t) ≠ 0 := d.apart 5 6 (by decide)
  rw [neg3 (p:=t) (by omega),two17 (Or.inr hw),pow_even ut ek,pow_even nt em] at ht
  have ei : Even i := neg_even.mp (by simpa only [one_pow,mul_one] using ht)
  exact ⟨ei,ej,ek,em⟩

theorem first_square {x : ℚ} (h : FirstRows l₁ l₂ s u n t x) : IsSquare x := by
  obtain ⟨i,j,k,m,z,rfl,h8,hu,hn⟩ := h
  obtain ⟨ei,ej,ek,em⟩ := d.first_kernel hp i j k m h8 hu hn
  unfold firstWord
  push_cast
  exact (IsSquare.sq z).mul ((((ei.isSquare_pow _).mul (ej.isSquare_pow _)).mul
    (ek.isSquare_pow _)).mul (em.isSquare_pow _))

theorem second_square {x : ℚ} (h : SecondRows l₁ l₂ r u n t x) : IsSquare x := by
  obtain ⟨i,j,k,m,z,rfl,hr,h₁,h₂,ht⟩ := h
  obtain ⟨ei,ej,ek,em⟩ := d.second_kernel hp i j k m hr h₁ h₂ ht
  unfold secondWord
  push_cast
  exact (IsSquare.sq z).mul ((((ei.isSquare_pow _).mul (ej.isSquare_pow _)).mul
    (ek.isSquare_pow _)).mul (em.isSquare_pow _))

theorem blocks_separate {x y : ℚ} (hx : FirstRows l₁ l₂ s u n t x)
    (hy : IsSquare x → SecondRows l₁ l₂ r u n t y) : IsSquare x ∧ IsSquare y :=
  ⟨d.first_square hp hx,d.second_square hp (hy (d.first_square hp hx))⟩

#print axioms first_kernel
#print axioms second_kernel
#print axioms blocks_separate
end MovingData
end DotsLift.CrossPrime
