import AstraFormTransport

/-! Size comparison between the physical coordinate box and the
auxiliary cyclic group, valid even for non-prime cyclic moduli. -/
noncomputable section
namespace AstraMean.Lattice
open GP

variable {R : Type} [CommRing R] (e : ZBasis R)
  {D j X t : ℕ}

theorem normConstant_pos : 0 < normConstant e :=
  Nat.mul_pos (by decide) (pow_pos (basisBound_pos e) _)

theorem width_large : normConstant e ≤ widthConstant e :=
  Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (basisBound_pos e))

theorem width_pos : 0 < widthConstant e :=
  (normConstant_pos e).trans_le (width_large e)

theorem direction_large (D : ℕ) : D ≤ directionBound e D := by
  unfold directionBound
  exact (Nat.le_succ D).trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans
    (Nat.le_mul_of_pos_right _ (basisBound_pos e)))

theorem length_floor (hj : 0 < j) (X : ℕ) :
    widthConstant e * X ≤ j * boxLength e j X := by
  have h : widthConstant e * X < (boxWidth e j X+1)*j :=
    (Nat.div_lt_iff_lt_mul hj).mp (Nat.lt_succ_self _)
  rw [mul_comm j]
  exact h.le.trans (Nat.mul_le_mul_right j (show boxWidth e j X+1 ≤ boxLength e j X by unfold boxLength; omega))

theorem length_upper (hX : j ≤ X) :
    j * boxLength e j X ≤ (2*widthConstant e+1)*X := by
  have h : j*boxWidth e j X ≤ widthConstant e * X :=
    Nat.mul_div_le _ _
  unfold boxLength
  rw [mul_add,mul_one,mul_left_comm,add_mul,one_mul,mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h) hX

theorem cycle_margin (hj : 0 < j) (ht : t ≤ normConstant e) (D X : ℕ) :
    6*t*(2*D*X) < cycleSize e D j X := by
  let T := j*boxLength e j X
  have ht' : t*X ≤ T :=
    (Nat.mul_le_mul_right _ (ht.trans (width_large e))).trans (length_floor e hj X)
  have hT : 0 < T := Nat.mul_pos hj (Nat.succ_pos _)
  calc
    _ = 12 * (D*(t*X)) := by ring
    _ ≤ 12 * (directionBound e D * T) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (direction_large e D) ht')
    _ < 16 * (directionBound e D * T) :=
      Nat.mul_lt_mul_of_pos_right (by decide) (Nat.mul_pos (directionBound_pos e D) hT)
    _ = _ := by unfold T cycleSize modulus directionRange; ring

def comparison (D : ℕ) := directionBound e D*(2*widthConstant e+1)

theorem box_scale_lower (hj : 0 < j) (D X : ℕ) :
    X ≤ directionRange e D j * boxLength e j X := by
  unfold directionRange
  rw [mul_assoc]
  exact ((Nat.le_mul_of_pos_left _ (width_pos e)).trans (length_floor e hj X)).trans
    (Nat.le_mul_of_pos_left _ (directionBound_pos e D))

theorem box_scale_upper (D : ℕ) (hX : j ≤ X) :
    directionRange e D j * boxLength e j X ≤ comparison e D * X := by
  unfold directionRange comparison
  rw [mul_assoc,mul_assoc]
  exact Nat.mul_le_mul_left _ (length_upper e hX)

end AstraMean.Lattice
#check AstraMean.Lattice.cycle_margin
#check AstraMean.Lattice.box_scale_upper
#print axioms AstraMean.Lattice.cycle_margin
#print axioms AstraMean.Lattice.box_scale_lower
#print axioms AstraMean.Lattice.box_scale_upper
