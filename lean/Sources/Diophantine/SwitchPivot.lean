import DotsSwitchCoordinate

/-! CP167. Integral square switch in common two-column coordinates.
The involution on the second plane has been absorbed in its basis.
This is the determinant argument, independent of the fiber descent. -/
noncomputable section
namespace DotsCurve.Switch
open Matrix

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

def Twins (M N : Matrix I I R) (i j : I) : Prop :=
  ∀ k, k ≠ i → k ≠ j → ∀ r, M r k = N r k

namespace Datum

def pivot (d e : Datum I R) (i j : I) := e.M.col j - d.M.col i
def axis (i : I) : I → R := Pi.single i 1

theorem pivot_num (d e : Datum I R) (i j : I) :
    d.numerator (d.pivot e i j) (axis i) = (d.g ⬝ᵥ e.M.col j) * d.y i := by
  rw [numerator,pivot,dotProduct_sub,←vecMul_apply d.g d.M,d.hg,Pi.zero_apply,sub_zero,
    axis,single_dotProduct,one_mul]

theorem pivot_den (d e : Datum I R) (i j : I) :
    d.denominator (d.pivot e i j) (axis i) = (d.M.updateCol i (e.M.col j)).det := by
  unfold denominator
  congr 1
  ext r k
  by_cases h : k=i
  · subst k
    simp [vecMulVec,pivot,axis]
  simp [vecMulVec,axis,h]

theorem swap_pivots {d e : Datum I R} {i j : I}
    (hij : i ≠ j) (hs : Twins d.M e.M i j) :
    d.denominator (d.pivot e i j) (axis i) =
      - e.denominator (e.pivot d i j) (axis i) := by
  have h : d.M.updateCol i (e.M.col j) =
      (e.M.updateCol i (d.M.col j)).submatrix id (Equiv.swap i j) := by
    ext r k
    by_cases hi : k=i
    · subst k
      simp [hij.symm]
    by_cases hj : k=j
    · subst k
      simp [hij.symm]
    rw [submatrix_apply,id_eq,Equiv.swap_apply_of_ne_of_ne hi hj,updateCol_ne hi,
      updateCol_ne hi]
    exact hs _ hi hj r
  rw [pivot_den,pivot_den,h,det_permute',Equiv.Perm.sign_swap hij]
  simp

structure Match (d e : Datum I R) (i j : I) : Prop where
  distinct : i ≠ j
  same : Twins d.M e.M i j
  nonzero : d.y i ≠ 0
  old : ∃ a : R, IsUnit a ∧ d.g ⬝ᵥ e.M.col j = a * d.y i
  new : ∃ b : R, IsUnit b ∧ e.g ⬝ᵥ d.M.col j = b * e.y i
  relation : ∃ c : R, IsUnit c ∧ e.y i = c * d.y i

theorem Match.integral [IsDomain R] {d e : Datum I R} {i j : I}
    (h : Match d e i j) (he : e.Integral) : d.Integral := by
  obtain ⟨a,ha,h₁⟩ := h.old
  obtain ⟨b,hb,h₂⟩ := h.new
  obtain ⟨c,hc,h₃⟩ := h.relation
  have ht := he.test (e.pivot d i j) (axis i)
  rw [pivot_num,h₂,h₃,show b*(c*d.y i)*(c*d.y i) =
    (b*c^2)*(d.y i*d.y i) by ring] at ht
  refine d.integral_of_test (v:=d.pivot e i j) (k:=axis i) ?_ ?_
  · rw [pivot_num,h₁]
    exact mul_ne_zero (mul_ne_zero ha.ne_zero h.nonzero) h.nonzero
  rw [pivot_num,h₁,mul_assoc,swap_pivots h.distinct h.same,neg_dvd]
  exact dvd_mul_of_dvd_right ((hb.mul (hc.pow 2)).dvd_mul_left.mp ht) a

end Datum
end DotsCurve.Switch
#print axioms DotsCurve.Switch.Datum.swap_pivots
#print axioms DotsCurve.Switch.Datum.Match.integral