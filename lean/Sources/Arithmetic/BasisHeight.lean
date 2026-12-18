import AstraBasis

/-! Coordinate bounds for multiplication, determinant and inverse.
The constants depend only on the chosen integral basis. -/
open Finset
open scoped Classical
noncomputable section
namespace AstraMean.Lattice

theorem dot_size (a p : Plane) :
    (dot a p).natAbs ≤ 2*height a * height p := by
  refine (Int.natAbs_add_le _ _).trans ?_
  rw [Int.natAbs_mul,Int.natAbs_mul,mul_assoc,two_mul]
  exact Nat.add_le_add (Nat.mul_le_mul (le_max_left _ _) (le_max_left _ _))
    (Nat.mul_le_mul (le_max_right _ _) (le_max_right _ _))

theorem det_size (a p : Plane) :
    (det a p).natAbs ≤ 2*height a * height p := by
  refine (Int.natAbs_sub_le _ _).trans ?_
  rw [Int.natAbs_mul,Int.natAbs_mul,mul_assoc,two_mul]
  exact Nat.add_le_add (Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _))
    (Nat.mul_le_mul (le_max_right _ _) (le_max_left _ _))

theorem smul_height (z : ℤ) (p : Plane) : height (z • p) = z.natAbs * height p := by
  change max (z • p.1).natAbs (z • p.2).natAbs = _
  simp only [zsmul_eq_mul,Int.cast_id,Int.natAbs_mul,height]
  rw [mul_max_of_nonneg _ _ (Nat.zero_le _)]

variable {R : Type*} [CommRing R] (e : ZBasis R)

def basisBound := 1 + ∑ i : Fin 2, ∑ j : Fin 2, 2*height (row e (e i) j)

theorem basisBound_pos : 0 < basisBound e := by unfold basisBound; omega

theorem row_bound (i j : Fin 2) : 2*height (row e (e i) j) ≤ basisBound e := by
  let f := fun i j : Fin 2 => 2*height (row e (e i) j)
  have h1 : f i j ≤ ∑ j, f i j :=
    single_le_sum (f := f i) (fun _ _ => Nat.zero_le _) (mem_univ j)
  have h2 : (∑ j, f i j) ≤ ∑ i, ∑ j, f i j :=
    single_le_sum (f := fun i => ∑ j, f i j) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact (h1.trans h2).trans (Nat.le_add_left _ _)

theorem column_bound (x : R) (i : Fin 2) :
    height (coord e (x * e i)) ≤ basisBound e * height (coord e x) := by
  rw [mul_comm x,row_product]
  apply max_le
  · exact (dot_size _ _).trans (Nat.mul_le_mul_right _ (row_bound e i 0))
  · exact (dot_size _ _).trans (Nat.mul_le_mul_right _ (row_bound e i 1))

theorem mul_row_bound (x : R) (i : Fin 2) :
    height (row e x i) ≤ basisBound e * height (coord e x) := by
  have h0 := max_le_iff.mp (column_bound e x 0)
  have h1 := max_le_iff.mp (column_bound e x 1)
  fin_cases i
  · exact max_le h0.1 h1.1
  · exact max_le h0.2 h1.2

theorem act_bound (x : R) (p : Plane) :
    height (act e x p) ≤ 2*height p * (basisBound e * height (coord e x)) := by
  apply max_le
  · exact (dot_size _ _).trans (Nat.mul_le_mul_left _ (column_bound e x 0))
  · exact (dot_size _ _).trans (Nat.mul_le_mul_left _ (column_bound e x 1))

def normConstant := 2*(basisBound e)^2

theorem norm_size (x : R) :
    (Algebra.norm ℤ x).natAbs ≤ normConstant e * height (coord e x)^2 := by
  rw [← row_norm e,normConstant]
  refine (det_bound (mul_row_bound e x 0) (mul_row_bound e x 1)).trans_eq ?_
  ring

theorem inverse_size (a b p : Plane) {H : ℕ} (ha : height a ≤ H) (hb : height b ≤ H) :
    (det a b).natAbs * height p ≤ 2*H*height (dot a p,dot b p) := by
  let q := (dot a p,dot b p)
  obtain ⟨ha1,ha2⟩ := max_le_iff.mp ha
  obtain ⟨hb1,hb2⟩ := max_le_iff.mp hb
  have h1 : det a b * p.1 = det q (a.2,b.2) := by unfold q det dot; ring
  have h2 : det a b * p.2 = det (a.1,b.1) q := by unfold q det dot; ring
  unfold height
  rw [mul_max_of_nonneg _ _ (Nat.zero_le _)]
  apply max_le
  · rw [← Int.natAbs_mul,h1]
    refine (det_size q (a.2,b.2)).trans ?_
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (max_le ha2 hb2))
  · rw [← Int.natAbs_mul,h2]
    exact (det_size _ q).trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (max_le ha1 hb1)))

theorem inverse_mul_bound (x y : R) :
    (Algebra.norm ℤ x).natAbs * height (coord e y) ≤
      2 * (basisBound e * height (coord e x)) * height (coord e (x*y)) := by
  rw [← row_norm e,row_product e x y]
  exact inverse_size _ _ _ (mul_row_bound e x 0) (mul_row_bound e x 1)

end AstraMean.Lattice
#check AstraMean.Lattice.norm_size
#check AstraMean.Lattice.inverse_mul_bound
#print axioms AstraMean.Lattice.act_bound
#print axioms AstraMean.Lattice.norm_size
#print axioms AstraMean.Lattice.inverse_mul_bound
