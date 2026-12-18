import Mathlib.NumberTheory.Height.EllipticCurve
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Pigeonhole

/-! Northcott on a single curve over a fixed number field rules out non-torsion
classes divisible by every power of two, even modulo variable torsion errors. -/
noncomputable section
set_option autoImplicit false
namespace DotsLift.CrossPrime.Triad
open WeierstrassCurve AddCommGroup
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
variable {W : Affine F} [W.IsElliptic]

theorem root_torsion (P : W.Point) (h : ∀ n:ℕ, ∃ Q:W.Point, (2:ℕ)^n • Q=P) :
    IsOfFinAddOrder P := by
  obtain ⟨C,hC⟩ := Affine.approx_parallelogram_law W
  let B := max (max 0 P.naiveHeight) (|(0:W.Point).naiveHeight|+|C|)
  have hB : 0 ≤ B := le_trans (le_max_left _ _) (le_max_left _ _)
  have hB' : |(0:W.Point).naiveHeight|+|C| ≤ B := le_max_right _ _
  have low (n:ℕ) (R:W.Point) (e:(2:ℕ)^n • R=P) : R.naiveHeight ≤ B := by
    induction n generalizing R with
    | zero =>
      have : R=P := by simpa using e
      rw [this]
      exact le_trans (le_max_right _ _) (le_max_left _ _)
    | succ k ih =>
      rw [pow_succ,mul_smul,two_smul] at e
      have t := (abs_le.mp (hC R R)).1
      rw [sub_self] at t
      linarith [ih (R+R) e, le_abs_self C, le_abs_self (0:W.Point).naiveHeight]
  choose Q hQ using h
  let U := {x:W.Point | x.naiveHeight ≤ B}
  have hU : U.Finite := Affine.finite_naiveHeight_le W B
  let : Finite U := hU
  let f : ℕ → U := fun n => ⟨Q n,low n (Q n) (hQ n)⟩
  obtain ⟨i,j,hij,ne⟩ := Finite.exists_ne_map_eq_of_infinite f
  have he : Q i=Q j := congrArg Subtype.val ne
  have e : (2:ℕ)^i • Q j = (2:ℕ)^j • Q j := by exact ((congrArg (fun y:W.Point => (2:ℕ)^i • y) he.symm).trans (hQ i)).trans (hQ j).symm
  have hq : IsOfFinAddOrder (Q j) := by
    refine isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨(↑((2:ℕ)^i):ℤ) - (↑((2:ℕ)^j):ℤ),?_,?_⟩
    · apply sub_ne_zero.mpr
      exact_mod_cast (pow_right_strictMono₀ (show (1:ℕ)<2 by decide)).injective.ne hij
    · rw [sub_smul,natCast_zsmul,natCast_zsmul,e,sub_self]
  rw [←hQ j]
  exact hq.nsmul

theorem root_mod_torsion (P : W.Point)
    (h : ∀ n:ℕ, ∃ Q:W.Point, IsOfFinAddOrder ((2:ℕ)^n • Q-P)) :
    IsOfFinAddOrder P := by
  let : Finite (torsion W.Point) := Affine.finite_torsion (W:=W)
  let N := Nat.card (torsion W.Point)
  have hp : 0 < N := Nat.card_pos
  suffices hN : IsOfFinAddOrder (N • P) from hN.of_nsmul hp.ne'
  apply root_torsion
  intro n
  obtain ⟨Q,hQ⟩ := h n
  let T : torsion W.Point := ⟨(2:ℕ)^n • Q-P,hQ⟩
  have he : N • ((2:ℕ)^n • Q-P)=0 :=
    congrArg Subtype.val (show N • T=0 from card_nsmul_eq_zero')
  rw [smul_sub,sub_eq_zero] at he
  exact ⟨N • Q, (smul_comm _ _ Q).trans he⟩

end DotsLift.CrossPrime.Triad
#print axioms DotsLift.CrossPrime.Triad.root_torsion
#print axioms DotsLift.CrossPrime.Triad.root_mod_torsion
