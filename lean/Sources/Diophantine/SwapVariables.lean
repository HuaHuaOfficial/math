import DotsHighTests

/-! CP148. Exchange the tame and cyclotomic variables coefficientwise.
This is an algebraic equivalence, not an exchange of analytic limits. -/
noncomputable section
namespace DotsCurve.Horizontal
open PowerSeries
variable {O : Type*} [CommRing O]

def flip (z : Sheet O) : Sheet O :=
  PowerSeries.mk fun i => PowerSeries.mk fun j => coeff i (coeff j z)

theorem coeff_flip (z : Sheet O) (i j : ℕ) :
    coeff j (coeff i (flip z)) = coeff i (coeff j z) := by
  rw [flip,coeff_mk,coeff_mk]

theorem flip_flip (z : Sheet O) : flip (flip z) = z := by
  apply PowerSeries.ext
  intro i
  apply PowerSeries.ext
  intro j
  rw [coeff_flip,coeff_flip]

def swapVars (O : Type*) [CommRing O] : Sheet O ≃+* Sheet O where
  toFun := flip
  invFun := flip
  left_inv := flip_flip
  right_inv := flip_flip
  map_add' z w := by
    apply PowerSeries.ext
    intro i
    apply PowerSeries.ext
    intro j
    rw [map_add,map_add,coeff_flip,coeff_flip,coeff_flip,map_add,map_add]
  map_mul' z w := by
    apply PowerSeries.ext
    intro i
    apply PowerSeries.ext
    intro j
    rw [coeff_flip,coeff_mul,coeff_mul,map_sum,map_sum]
    simp_rw [coeff_mul,coeff_flip]
    exact Finset.sum_comm

theorem swap_X : swapVars O X = C X := by
  apply PowerSeries.ext
  intro i
  apply PowerSeries.ext
  intro j
  change coeff j (coeff i (flip (X : Sheet O))) = _
  rw [coeff_flip,coeff_X,coeff_C]
  by_cases h : j=1 <;> by_cases g : i=0 <;> simp [h,g,coeff_X,coeff_one]

theorem swap_test (n : ℕ) :
    swapVars O (test X n) = C (test X n) := by
  unfold test
  simp only [map_add,map_pow,map_one,swap_X]

end DotsCurve.Horizontal
#print axioms DotsCurve.Horizontal.swapVars
#print axioms DotsCurve.Horizontal.swap_test
