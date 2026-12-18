import DotsCrossEvery

/-! Shared data for the negative prime twist and its primitive readings. -/
namespace DotsLift.CrossPrime
set_option autoImplicit false

def RawTorsion (α β x y : ℚ) : Prop :=
  (x=1 ∧ y=1) ∨
  (x=α ∧ y=α*(α-β)) ∨
  (x=β ∧ y= -(α-β)) ∨
  (x=α*β ∧ y= -α)

def SquareTag (x y z d : ℚ) : Prop := IsSquare (x/z) ∧ IsSquare (y/d)

def Residues (α β p Y x y : ℚ) : Prop :=
  SquareTag x y 1 1 ∨
  SquareTag x y α (α*(α-β)) ∨
  SquareTag x y (β*p) (-(α-β)*Y) ∨
  SquareTag x y (α*(β*p)) (α*(α-β)*(-(α-β)*Y))

def twistCutoff (α β : ℚ) : ℕ :=
  2 + α.num.natAbs + α.den + β.num.natAbs + β.den +
    (α-β).num.natAbs + (α-β).den

structure CleanTwist (T ℓ : ℕ) : Prop where
  large : T < ℓ
  residue : ℓ % 16 = 7
  small : ∀ j : ℕ, ∀ [Fact j.Prime], j ≤ T → IsSquare (-(ℓ:ℚ_[j]))

def TwistRows (α β p Y d : ℚ) : Prop :=
  ∀ x y : ℚ, EveryChart (d*α) (d*β) x y →
    ∃ x' y' : ℚ, RawTorsion (d*α) (d*β) x' y' ∧ x' ≠ 0 ∧ y' ≠ 0 ∧
      Residues α β p Y (x/x') (y/y')

#print axioms TwistRows
#print axioms CleanTwist
end DotsLift.CrossPrime
