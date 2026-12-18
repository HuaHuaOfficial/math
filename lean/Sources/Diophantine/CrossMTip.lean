import DotsCrossPMod
import DotsCTTip

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace DotsLift.CrossPrime.Triad.Tip
open DotsCT.Tip (Start transition marked sign)
open DotsCurve.TateImage
open DotsCurve AstraSelmer G5.AstraTate G5.AstraFrob G5.AstraOnePlace
open AstraTame PowerSeries DotsCT.Glue DotsCT.Turn
open scoped Classical
variable {a p n k : ℕ} {ε m₀ m₁ : ℚ} {v : G5.AstraOnePlace.Dyadic}

theorem trace_bit (z : RadicalFrame m₀ m₁) (A : Axes (Geom m₀ m₁)) (g: GI) :
    PadicInt.toZMod (matrix A (DotsLift.CrossPrime.Triad.rho m₀ m₁) g).trace=0 := by
  have hf := rho_fixed (z.pos.trans z.lt).ne' z.pos.ne' z.lt.ne'
  have h := desc_one (matrix_spec A (DotsLift.CrossPrime.Triad.rho m₀ m₁) g) (hf g _ A.span.p2) (hf g _ A.span.q2)
  have he := congrArg Matrix.trace h
  rw [show Matrix.trace (1:DotsCurve.TateImage.F)=0 by decide] at he
  simp only [red,Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply,RingHom.mapMatrix_apply] at he
  simp only [Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply,map_add]
  exact he

theorem det_bit (A : Axes (Geom m₀ m₁)) (g : GI) :
    PadicInt.toZMod (matrix A (DotsLift.CrossPrime.Triad.rho m₀ m₁) g).det=1 := by
  have hz : PadicInt.toZMod (matrix A (DotsLift.CrossPrime.Triad.rho m₀ m₁) g).det ≠ 0 := by
    refine left_ne_zero_of_mul_eq_one (show PadicInt.toZMod (matrix A (DotsLift.CrossPrime.Triad.rho m₀ m₁) g).det *
      PadicInt.toZMod (matrix A (DotsLift.CrossPrime.Triad.rho m₀ m₁) g⁻¹).det=1 from ?_)
    rw [←map_mul,←Matrix.det_mul,←map_mul,mul_inv_cancel,map_one,Matrix.det_one,map_one]
  exact (show ∀ y : ZMod 2, y≠0 → y=1 by decide) _ hz

theorem factor (z : RadicalFrame m₀ m₁) (A : Axes (Geom m₀ m₁)) (g : GI)
    (hp : ¬p∣2) (hp' : p.Prime) (ha : a%8=4) :
    DotsCT.Tip.Start 8 (under (turn (matrix A (DotsLift.CrossPrime.Triad.rho m₀ m₁) g) a p)) := by
  have hr : PadicInt.toZMod (p:ℤ_[2])=1 := by
    have ho : p≠2 := fun h => hp (h ▸ dvd_refl _)
    have hi := hp'.eq_two_or_odd.resolve_left ho
    rw [map_natCast]
    apply ZMod.val_injective
    rw [ZMod.val_natCast,ZMod.val_one]
    exact hi
  have h' : under (turn (matrix A (DotsLift.CrossPrime.Triad.rho m₀ m₁) g) a p)=
      (AstraTame.twist a+1)*(AstraTame.twist a+1) := by
    rw [formula]
    simp only [under,map_add,map_sub,map_mul,map_pow,map_one,map_C,map_X,
      trace_bit z A g,det_bit A g,hr,map_zero,zero_mul,sub_zero,one_mul,one_pow]
    unfold AstraTame.twist
    have ht : (2:PS)=0 := by rw [←one_add_one_eq_two,DotsCT.Cycle.twice]
    rw [←sq,add_sq,ht,zero_mul,zero_mul,add_zero,one_pow]
  rw [h']
  exact (transition ha).mul (transition ha)
open DotsCT.Spread DotsCT.Nine

theorem marked_pair (z : RadicalFrame m₀ m₁) (A : Axes (Geom m₀ m₁))
    (g g' : GI) (hp : ¬p∣2) (hp' : p.Prime) (hn : 3≤n)
    (h : shave 3 v=Multiplicative.ofAdd 4) :
    DotsCT.Tip.Start 16 (under (turn (matrix A (DotsLift.CrossPrime.Triad.rho m₀ m₁) g) (exponent n v) p) *
      under (turn (matrix A (DotsLift.CrossPrime.Triad.rho m₀ m₁) g') (exponent n v⁻¹) p)) :=
  (factor z A g hp hp' (marked hn h)).mul (factor z A g' hp hp' (marked hn (sign h)))
end DotsLift.CrossPrime.Triad.Tip

#print axioms DotsLift.CrossPrime.Triad.Tip.trace_bit
#print axioms DotsLift.CrossPrime.Triad.Tip.det_bit
#print axioms DotsLift.CrossPrime.Triad.Tip.factor
#print axioms DotsLift.CrossPrime.Triad.Tip.marked_pair
