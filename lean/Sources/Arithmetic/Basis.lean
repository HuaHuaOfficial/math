import AstraDetFibre

/-! Integer coordinate calculus in a quadratic order. -/
open Finset Module
open scoped Classical NumberField
noncomputable section
namespace AstraMean.Lattice

abbrev Plane := ℤ × ℤ
abbrev ZBasis (R : Type*) [CommRing R] := Basis (Fin 2) ℤ R

def ringBasis {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2) :
    ZBasis (𝓞 K) :=
  Module.finBasisOfFinrankEq ℤ (𝓞 K) ((NumberField.RingOfIntegers.rank K).trans hK)

variable {R : Type*} [CommRing R] (e : ZBasis R)

def coord (x : R) : Plane := (e.repr x 0,e.repr x 1)
def elem (p : Plane) : R := p.1 • e 0 + p.2 • e 1

@[simp] theorem coord_elem (p : Plane) : coord e (elem e p) = p := by
  simp only [coord,elem,map_add,map_smul,e.repr_self]
  ext <;> simp

theorem coord_injective : Function.Injective (coord e) := by
  intro x y h
  apply e.repr.injective
  ext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

@[simp] theorem elem_coord (x : R) : elem e (coord e x) = x :=
  coord_injective e (coord_elem e _)

theorem elem_injective : Function.Injective (elem e) := by
  intro x y h
  simpa only [coord_elem] using congrArg (coord e) h

@[simp] theorem coord_zero : coord e 0 = 0 := by simp [coord]
@[simp] theorem coord_add (x y : R) : coord e (x+y) = coord e x + coord e y := by
  ext <;> simp [coord]
@[simp] theorem coord_sub (x y : R) : coord e (x-y) = coord e x - coord e y := by
  ext <;> simp [coord]
@[simp] theorem coord_smul (z : ℤ) (x : R) : coord e (z • x) = z • coord e x := by
  simp only [coord,map_smul]
  rfl

theorem coord_nat (t : ℕ) (x : R) : coord e ((t:R)*x) = (t:ℤ) • coord e x := by
  rw [← coord_smul,zsmul_eq_mul,Int.cast_natCast]

def row (x : R) (i : Fin 2) : Plane := (e.repr (x * e 0) i,e.repr (x * e 1) i)

theorem dot_row (x : R) (p : Plane) (i : Fin 2) :
    dot (row e x i) p = e.repr (x * elem e p) i := by
  rw [elem,mul_add,mul_smul_comm,mul_smul_comm,map_add,map_smul,map_smul]
  simp [dot,row,mul_comm]

theorem row_product (x y : R) :
    coord e (x*y) =
      (dot (row e x 0) (coord e y),dot (row e x 1) (coord e y)) := by
  rw [dot_row,dot_row,elem_coord]
  rfl

theorem row_norm (x : R) : det (row e x 0) (row e x 1) = Algebra.norm ℤ x := by
  rw [Algebra.norm_eq_matrix_det e, Matrix.det_fin_two]
  simp only [Algebra.leftMulMatrix_eq_repr_mul,det,row]

def act (x : R) (p : Plane) : Plane :=
  (dot p (coord e (x * e 0)), dot p (coord e (x * e 1)))

theorem act_dot (x y : R) (p : Plane) :
    dot (act e x p) (coord e y) = dot p (coord e (x*y)) := by
  rw [row_product]
  unfold act dot row coord
  ring

theorem det_act (x : R) (p q : Plane) :
    det (act e x p) (act e x q) = det p q * Algebra.norm ℤ x := by
  rw [← row_norm e]
  unfold act dot row coord det
  ring

end AstraMean.Lattice
#check AstraMean.Lattice.ringBasis
#check AstraMean.Lattice.act_dot
#check AstraMean.Lattice.det_act
#print axioms AstraMean.Lattice.elem_coord
#print axioms AstraMean.Lattice.row_norm
#print axioms AstraMean.Lattice.act_dot
#print axioms AstraMean.Lattice.det_act
