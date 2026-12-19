import ReciprocalSums.SelmerCompanions.JModel

/-!
# The geometric roots of the nonsplit cubic and the group of points

The order of the two nonzero roots is controlled by r²=m.
-/
noncomputable section
namespace ReciprocalSums.SelmerCompanions
open WeierstrassCurve
variable {k : Type*} [Field k] {m D x y r : k}

def root (D r : k) : k := D*(1+r)^2

theorem discriminant (m D : k) :
    (J m D).Δ=256*D^6*m*(1-m)^4 := by
  simp only [J,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  ring

theorem sum_roots (D : k) (hr : r^2=m) :
    root D r+root D (-r)=2*D*(1+m) := by rw [←hr]; unfold root; ring

theorem prod_roots (D : k) (hr : r^2=m) :
    root D r*root D (-r)=D^2*(1-m)^2 := by rw [←hr]; unfold root; ring

theorem root_ne (hD : D≠0) (hl : m≠1) (hr : r^2=m) : root D r≠0 :=
  mul_ne_zero hD (pow_ne_zero 2 (by
    intro h
    have he : r= -1 := by linear_combination h
    exact hl (by rw [←hr,he];ring)))

theorem split_eq (hr : r^2=m) :
    (J m D).Equation x y ↔ y^2=x*(x-root D r)*(x-root D (-r)) := by
  rw [equation,←sum_roots D hr,←prod_roots D hr]
  ring_nf

variable [CharZero k]

theorem root_diff (hm : m≠0) (hD : D≠0) (hr : r^2=m) : root D r≠root D (-r) := by
  have hn : r≠0 := fun h => hm (by rw [←hr,h];ring)
  apply sub_ne_zero.mp
  rw [show root D r-root D (-r)=4*D*r by unfold root;ring]
  exact mul_ne_zero (mul_ne_zero (by norm_num) hD) hn

theorem delta_ne (hm : m≠0) (hl : m≠1) (hD : D≠0) : (J m D).Δ≠0 := by
  rw [discriminant]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hD)) hm)
    (pow_ne_zero _ (sub_ne_zero.mpr hl.symm))

theorem elliptic (hm : m≠0) (hl : m≠1) (hD : D≠0) : (J m D).IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (delta_ne hm hl hD)⟩

theorem smooth (hm : m≠0) (hl : m≠1) (hD : D≠0) :
    (J m D).Nonsingular x y ↔ y^2=x*(x^2-2*D*(1+m)*x+D^2*(1-m)^2) :=
  (Affine.equation_iff_nonsingular_of_Δ_ne_zero (delta_ne hm hl hD)).symm.trans equation

theorem smooth_split (hm : m≠0) (hl : m≠1) (hD : D≠0) (hr : r^2=m) :
    (J m D).Nonsingular x y ↔ y^2=x*(x-root D r)*(x-root D (-r)) :=
  (Affine.equation_iff_nonsingular_of_Δ_ne_zero (delta_ne hm hl hD)).symm.trans (split_eq hr)

end ReciprocalSums.SelmerCompanions
