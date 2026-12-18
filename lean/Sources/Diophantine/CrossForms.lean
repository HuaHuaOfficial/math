import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Static interface for CP11's *fixed* homogeneous selection.
    No selection theorem is postulated. The quadratic occupies none.
    The original DotsScaled and DotsTerminal signatures are untouched. -/
namespace DotsLift.CrossPrime
set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset

abbrev Slot (k : ℕ) := Option (Fin k)

structure Forms (k : ℕ) where
  left : Fin k → ℤ
  right : Fin k → ℤ
  a : ℤ
  b : ℤ
  c : ℤ

variable {k : ℕ}

def V {R : Type*} [CommRing R] (F : Forms k) (r s : R) : Slot k → R
  | some i => (F.left i : R) * r + (F.right i : R) * s
  | none => (F.a : R) * r^2 + (F.b : R) * r * s + (F.c : R) * s^2

def disc (F : Forms k) : ℤ := F.b^2 - 4 * F.a * F.c

structure Nondegenerate (F : Forms k) : Prop where
  nonzero : ∀ i, F.left i ≠ 0 ∨ F.right i ≠ 0
  det : ∀ i j, i ≠ j → F.left i * F.right j ≠ F.left j * F.right i
  positive : 0 < disc F
  nonsquare : ¬ ∃ z : ℤ, disc F = z^2

structure Frame (k : ℕ) where
  forms : Forms k
  u₀ : ℚ
  u₁ : ℚ
  v₀ : ℚ
  v₁ : ℚ
  modulus : ℕ
  r₀ : ℤ
  s₀ : ℤ
  S : Finset ℕ
  powers : ℕ → Slot k → ℕ

def G (D : Frame k) (j : Slot k) : ℕ := ∏ p ∈ D.S, p^(D.powers p j)

def InClass (D : Frame k) (r s : ℤ) : Prop :=
  (D.modulus : ℤ) ∣ r-D.r₀ ∧ (D.modulus : ℤ) ∣ s-D.s₀

def ExactAt (p e : ℕ) (z : ℤ) : Prop := (p:ℤ)^e ∣ z ∧ ¬ (p:ℤ)^(e+1) ∣ z

structure Admissible (D : Frame k) : Prop where
  regular : Nondegenerate D.forms
  area : 0 < D.u₀ ∧ D.u₀ < D.u₁ ∧ 0 < D.v₀ ∧ D.v₀ < D.v₁
  closure : ∀ x y : ℝ, (D.u₀:ℝ) ≤ x → x ≤ (D.u₁:ℝ) → (D.v₀:ℝ) ≤ y → y ≤ (D.v₁:ℝ) →
    ∀ j, 0 < V D.forms x y j
  modulus : 0 < D.modulus
  support : ∀ p : ℕ, p ∈ D.S ↔ p.Prime ∧ p ∣ D.modulus
  primitive : ∀ p ∈ D.S, ¬ ((p:ℤ) ∣ D.r₀ ∧ (p:ℤ) ∣ D.s₀)
  fixed : ∀ r s : ℤ, InClass D r s →
    ∀ p ∈ D.S, ∀ j, ExactAt p (D.powers p j) (V D.forms r s j)
  outside : ∀ p : ℕ, p.Prime → p ∉ D.S →
    ∃ r s : ℤ, ∀ j, ¬ (p:ℤ) ∣ V D.forms r s j

structure Joint (D : Frame k) (L B : ℕ) (r s : ℤ) (q : Slot k → ℕ) : Prop where
  scale : L < B
  congr : InClass D r s
  first : D.u₀ * (B:ℚ) < (r:ℚ) ∧ (r:ℚ) < D.u₁ * (B:ℚ)
  second : D.v₀ * (B:ℚ) < (s:ℚ) ∧ (s:ℚ) < D.v₁ * (B:ℚ)
  distinct : Function.Injective q
  prime : ∀ j, (q j).Prime
  fresh : ∀ j, q j ∉ D.S ∧ L < q j
  value : ∀ j, V D.forms r s j = (G D j : ℤ) * (q j : ℤ)

def E (D : Frame k) : Prop :=
  ∀ L : ℕ, ∃ (B : ℕ) (r s : ℤ) (q : Slot k → ℕ), Joint D L B r s q

def FixedSelection (k : ℕ) : Prop := ∀ D : Frame k, Admissible D → E D

/-- Only coordinate-first instances are needed by the two applications. -/
def Coordinates (F : Forms k) : Prop :=
  ∃ i j : Fin k, F.left i = 1 ∧ F.right i = 0 ∧ F.left j = 0 ∧ F.right j = 1

def NarrowSelection (k : ℕ) : Prop :=
  ∀ D : Frame k, Coordinates D.forms → Admissible D → E D

theorem restrict_selection (h : FixedSelection k) : NarrowSelection k := fun D _ => h D

theorem V_line (F : Forms k) (r s : ℚ) (hs : s ≠ 0) (i : Fin k) :
    V F r s (some i) = s * V F (r/s) 1 (some i) := by
  simp only [V]
  field_simp
  <;> ring

theorem V_quad (F : Forms k) (r s : ℚ) (hs : s ≠ 0) :
    V F r s none = s^2 * V F (r/s) 1 none := by
  simp only [V]
  field_simp
  <;> ring

def four (r d : ℤ) : Forms 4 :=
  ⟨![1,0,1,-d], ![0,1,-1,r], -d, r-15*d, -r⟩

def J (a b : ℤ) : ℤ := 63*a^2-688*b^2
def I (a b : ℤ) : ℤ := 63*a^2-387*b^2
def H (a b : ℤ) : ℤ := 7*a^2-71*b^2

def six (a b : ℤ) : Forms 6 :=
  ⟨![1,0,-1,-9,-I a b,-9*J a b],
   ![0,1,1,16,J a b,9*J a b-4816*b^2],
   -81*H a b,9*J a b-3591*b^2,-784*b^2⟩

theorem four_coordinates (r d : ℤ) : Coordinates (four r d) :=
  ⟨0,1,rfl,rfl,rfl,rfl⟩

theorem six_coordinates (a b : ℤ) : Coordinates (six a b) :=
  ⟨0,1,rfl,rfl,rfl,rfl⟩

theorem four_discriminant (r d : ℤ) :
    disc (four r d) = (r-9*d)*(r-25*d) := by
  simp [disc, four] <;> ring

/-- Numerator and denominator in the P57 parameter m=a/b.
    The quadratic is *not* divided by any of its local factors here. -/
theorem six_quadratic (a b r s : ℤ) :
    V (six a b) r s none =
    r*(9*J a b*(s-r)-4816*b^2*s)-49*b^2*(s-r)*(16*s-9*r) := by
  simp [V, six, J, H] <;> ring

theorem six_discriminant (a b : ℤ) :
    disc (six a b) =
      81*(63*a^2-1185*b^2+98*a*b)*(63*a^2-1185*b^2-98*a*b) := by
  simp [disc, six, J, H] <;> ring

#print axioms restrict_selection
#print axioms V_line
#print axioms V_quad
#print axioms four_discriminant
#print axioms six_quadratic
#print axioms six_discriminant
end DotsLift.CrossPrime
