import ReciprocalSums.SelmerCompanions.JGeom
import ReciprocalSums.SelmerCompanions.JSplit
import ReciprocalSums.Arithmetic.Roots

/-!
# A Kummer square root at either nonzero branch of the cubic
-/
noncomputable section
namespace ReciprocalSums.SelmerCompanions
open WeierstrassCurve
open ReciprocalSums.Selmer (radial radial_sq)
variable {k L : Type*} [Field k] [Field L] [DecidableEq k] [DecidableEq L]
  {m D r x y X Y : k} {n U : L}

def distance (D r : k) : k := root D r*(root D r-root D (-r))

def witness (r : k) : Points m D → k
  | .zero => 1
  | .some x y _ => radial (distance D r) (x-root D r) y

@[simp] theorem witness_some (h : (J m D).Nonsingular x y) :
    witness r (.some x y h)=radial (distance D r) (x-root D r) y := rfl

theorem witness_map (f : k →+* L) (h : f m=n) (g : f D=U) (P : Points m D) :
    witness (f r) (onPoints f h g P)=f (witness r P) := by
  cases P with
  | zero => exact (map_one f).symm
  | some x y hx =>
    rw [onPoints_some,witness_some,witness_some]
    have eq₁ (r : k) : f (root D r) = root U (f r) := by simp [root,g]
    have eq₂ : f (distance D r) = distance U (f r) := by
      rw [distance,map_mul,map_sub,eq₁,eq₁,map_neg,distance]
    unfold radial
    rw [←eq₂,←eq₁,←map_sub]
    simp only [←map_pow,map_eq_zero_iff _ f.injective,
      f.injective.eq_iff,apply_ite f,map_one,map_div₀,map_mul,map_ofNat]
    simp only [map_pow,map_sub]

variable [CharZero k]

theorem duplicate_x (h : (J m D).Nonsingular x y) (hy : y≠(J m D).negY x y) :
    (J m D).addX x x ((J m D).slope x x y y)=(x^2-D^2*(1-m)^2)^2/(2*y)^2 := by
  rw [Affine.addX_self_of_Y_ne h.1 hy,Affine.den_duplication_eq h.1]
  simp only [J,b₄,b₆,b₈]
  ring

theorem witness_sq (hr : r^2=m) (P : Points m D) (H : (J m D).Nonsingular X Y)
    (hp : P+P=.some X Y H) (hX : X≠root D r) : witness r P ^2 = X-root D r := by
  cases P with
  | zero => cases hp
  | some x y h =>
    have hy : y≠(J m D).negY x y := by
      intro e
      rw [Affine.Point.add_self_of_Y_eq e] at hp
      cases hp
    have hy' : y≠0 := fun h => hy (by rw [neg_y,h,neg_zero])
    rw [Affine.Point.add_self_of_Y_ne hy,Affine.Point.some.injEq,duplicate_x h hy] at hp
    have hx : X-root D r=((x-root D r)^2-distance D r)^2/(2*y)^2 := by
      rw [←hp.1,←prod_roots D hr,distance]
      field_simp
      linear_combination -4*root D r*((split_eq hr).mp h.1)
    rw [witness_some,radial_sq hy',←hx,ReciprocalSums.EllipticCurves.adjusted,ite_eq_right (sub_ne_zero.mpr hX)]

end ReciprocalSums.SelmerCompanions
