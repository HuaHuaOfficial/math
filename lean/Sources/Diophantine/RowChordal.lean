import DotsRowWind
import DotsLoomBill

/-! Integral cross-pairing on the two coordinates of a fixed finite free clock.
The old (finite) row is tested at b_j, the new (singular) row at c_j. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace DotsCT.Weave
open Module DotsCurve.Tower.Binary.Duo
open scoped Classical
local notation "O" => ℤ_[2]
variable {J R : Type} [Fintype J] [CommRing R] [Algebra O R]

abbrev LocalRow (R : Type) [CommRing R] [Algebra O R] := R →ₗ[O] (Fin 2 → O)

def detTwo (x y : Fin 2 → O) : O := x 0 * y 1 - x 1 * y 0

def crossForm (M : Dial J R) : LocalRow R →ₗ[O] Module.Dual O (LocalRow R) where
  toFun y := {
    toFun := fun x => ∑ j, detTwo (x (M.b j)) (y (M.c j))
    map_add' := by
      intro x z
      simp only [LinearMap.add_apply, detTwo, Pi.add_apply, add_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    map_smul' := by
      intro c x
      simp only [LinearMap.smul_apply, detTwo, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
  }
  map_add' y z := by
    apply LinearMap.ext
    intro x
    change (∑ j, detTwo (x (M.b j)) ((y+z) (M.c j))) =
      (∑ j, detTwo (x (M.b j)) (y (M.c j))) + ∑ j, detTwo (x (M.b j)) (z (M.c j))
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [detTwo, LinearMap.add_apply, Pi.add_apply]
    ring
  map_smul' c y := by
    apply LinearMap.ext
    intro x
    change (∑ j, detTwo (x (M.b j)) ((c • y) (M.c j))) =
      c * ∑ j, detTwo (x (M.b j)) (y (M.c j))
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [detTwo, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
    ring

def atomRow (M : Dial J R) (a : R) (v : Fin 2 → O) : LocalRow R :=
  (M.coeff.comp (Algebra.lmul O R a)).smulRight v

theorem atom_at (M : Dial J R) (a x : R) (v : Fin 2 → O) :
    atomRow M a v x = M.coeff (a*x) • v := rfl

theorem cross_atom (M : Dial J R) (a : R) (v : Fin 2 → O) (y : LocalRow R) :
    crossForm M y (atomRow M a v) = detTwo v (y a) := by
  change (∑ j, detTwo (atomRow M a v (M.b j)) (y (M.c j))) = _
  have hx : y a = ∑ j, M.c.repr a j • y (M.c j) := by
    conv_lhs => rw [← M.c.sum_repr a, map_sum]
    simp only [map_smul]
  rw [hx]
  simp only [detTwo, Finset.sum_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have h : M.coeff (a * M.b j) = M.c.repr a j := M.flip.coefficient a j
  simp only [atom_at, h, Pi.smul_apply, smul_eq_mul]
  ring

theorem cross_injective (M : Dial J R) : Function.Injective (crossForm M) := by
  intro y z he
  apply LinearMap.ext
  intro a
  funext i
  have hg (v : Fin 2 → O) : detTwo v (y a) = detTwo v (z a) := by
    rw [← cross_atom M, ← cross_atom M, he]
  fin_cases i
  · simpa [detTwo] using hg ![0,1]
  · simpa [detTwo] using hg ![1,0]

def clockRow (a : R) : Module.End O (LocalRow R) :=
  LinearMap.lcomp O (Fin 2 → O) (Algebra.lmul O R a)

theorem clockRow_apply (a : R) (x : LocalRow R) (v : R) :
    clockRow a x v = x (a*v) := rfl

theorem clockRow_pow (t : R) (r : ℕ) : clockRow t ^ r = clockRow (t ^ r) := by
  induction r with
  | zero =>
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro v
    funext i
    change x v i = x (t^0*v) i
    rw [pow_zero, one_mul]
  | succ r ih =>
    rw [pow_succ, ih, pow_succ]
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro v
    funext i
    change x (t*(t^r*v)) i = x (t^r*t*v) i
    rw [mul_left_comm, mul_assoc]

theorem cross_balance (M : Dial J R) (a : R) (y x : LocalRow R) :
    crossForm M (clockRow a y) x = crossForm M y (clockRow a x) := by
  have hsum : x = ∑ j, atomRow M (M.c j) (x (M.b j)) := by
    apply LinearMap.ext
    intro v
    rw [LinearMap.sum_apply]
    conv_lhs => rw [← M.b.sum_repr v, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, atom_at, mul_comm, M.coefficient]
  rw [hsum, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h : clockRow a (atomRow M (M.c j) (x (M.b j))) =
      atomRow M (a*M.c j) (x (M.b j)) := by
    apply LinearMap.ext
    intro v
    rw [clockRow_apply, atom_at, atom_at, mul_left_comm, mul_assoc]
  rw [h, cross_atom, cross_atom, clockRow_apply]

end DotsCT.Weave
#print axioms DotsCT.Weave.cross_atom
#print axioms DotsCT.Weave.cross_injective
#print axioms DotsCT.Weave.cross_balance
#print axioms DotsCT.Weave.clockRow_pow
