import ReciprocalSums.SimultaneousPrimes.CrossForms
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith

/-! General rational rectangles and integer congruence data use the same
`Frame` as the existing G5 selection proof. `none` indexes the quadratic.
The finite subset formulation of a lower bound does not require rounding H. -/
open ReciprocalSums.CrossPrime
namespace ReciprocalSums.Quantitative
set_option autoImplicit false
variable {k : ℕ}

def InBox (D : Frame k) (H : ℝ) (x y : ℤ) : Prop :=
  D.u₀ * H < (x : ℝ) ∧ (x : ℝ) < D.u₁ * H ∧
  D.v₀ * H < (y : ℝ) ∧ (y : ℝ) < D.v₁ * H

def PrimeValues (D : Frame k) (x y : ℤ) (q : Slot k → ℕ) : Prop :=
  ∀ j, (q j).Prime ∧ V D.forms x y j = (G D j : ℤ) * (q j : ℤ)

def Good (D : Frame k) (H : ℝ) (z : ℤ × ℤ) : Prop :=
  InBox D H z.1 z.2 ∧ InClass D z.1 z.2 ∧ Int.gcd z.1 z.2 = 1 ∧
  ∃ q : Slot k → ℕ, PrimeValues D z.1 z.2 q ∧ Function.Injective q ∧ ∀ j, q j ∉ D.S

def Lower (D : Frame k) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H →
    ∃ A : Finset (ℤ × ℤ), (∀ z ∈ A, Good D H z) ∧
      c * H^2 / (Real.log H)^(k+1) ≤ (A.card : ℝ)

def General : Prop :=
  ∀ {k : ℕ} (D : Frame k), 2 ≤ k → D.forms.a ≠ 0 →
    Coordinates D.forms → Admissible D → Lower D

def Raw (D : Frame k) (L B : ℕ) (z : ℤ × ℤ) : Prop :=
  let x := z.1
  let y := z.2
  InClass D x y ∧
    (D.u₀ * (B:ℚ) < (x:ℚ) ∧ (x:ℚ) < D.u₁ * (B:ℚ)) ∧
    (D.v₀ * (B:ℚ) < (y:ℚ) ∧ (y:ℚ) < D.v₁ * (B:ℚ)) ∧
    (∀ i, ∃ p : ℕ, p.Prime ∧ L < p ∧
      V D.forms x y (some i) = (G D (some i) : ℤ) * p) ∧
    ((∃ p : ℕ, p.Prime ∧ L < p ∧ V D.forms x y none = (G D none : ℤ) * p) ∨
      ∃ p : ℕ, p.Prime ∧ L < p ∧ (p:ℤ) ∣ x ∧ (p:ℤ) ∣ y)

open Filter in
def Mass (D : Frame k) : Prop :=
  ∃ (H₀ t : ℕ) (δ : ℝ), 0 < H₀ ∧ 0 < t ∧ 0 < δ ∧ ∀ L : ℕ,
    ∀ᶠ n : ℕ in atTop, ∃ s : Finset (ℤ × ℤ),
      (∀ a ∈ s, Raw D L ((H₀*n)^t / H₀) a) ∧
      δ*(↑((H₀*n)^t / H₀):ℝ)^2 ≤ (s.card:ℝ)*Real.log (↑((H₀*n)^t / H₀):ℝ)^(k+1)
end ReciprocalSums.Quantitative
