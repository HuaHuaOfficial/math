import ReciprocalSums.PrimeSelection.CrossPMod
import ReciprocalSums.DescentCohomology.CTTip

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace ReciprocalSums.CrossPrime.Triad.Tip
open ReciprocalSums.DescentCohomology.Tip (Start transition marked sign)
open ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Frobenius ReciprocalSums.OnePlace
open ReciprocalSums.TameSymbols PowerSeries ReciprocalSums.DescentCohomology.Glue ReciprocalSums.DescentCohomology.Turn
open scoped Classical
variable {a p n k : ℕ} {ε m₀ m₁ : ℚ} {v : ReciprocalSums.OnePlace.Dyadic}

theorem trace_bit (z : RadicalFrame m₀ m₁) (A : Axes (Geom m₀ m₁)) (g: GI) :
    PadicInt.toZMod (matrix A (ReciprocalSums.CrossPrime.Triad.rho m₀ m₁) g).trace=0 := by
  have hf := rho_fixed (z.pos.trans z.lt).ne' z.pos.ne' z.lt.ne'
  have h := desc_one (matrix_spec A (ReciprocalSums.CrossPrime.Triad.rho m₀ m₁) g) (hf g _ A.span.p2) (hf g _ A.span.q2)
  have he := congrArg Matrix.trace h
  rw [show Matrix.trace (1:ReciprocalSums.EllipticCurves.TateImage.F)=0 by decide] at he
  simp only [red,Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply,RingHom.mapMatrix_apply] at he
  simp only [Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply,map_add]
  exact he

theorem det_bit (A : Axes (Geom m₀ m₁)) (g : GI) :
    PadicInt.toZMod (matrix A (ReciprocalSums.CrossPrime.Triad.rho m₀ m₁) g).det=1 := by
  have hz : PadicInt.toZMod (matrix A (ReciprocalSums.CrossPrime.Triad.rho m₀ m₁) g).det ≠ 0 := by
    refine left_ne_zero_of_mul_eq_one (show PadicInt.toZMod (matrix A (ReciprocalSums.CrossPrime.Triad.rho m₀ m₁) g).det *
      PadicInt.toZMod (matrix A (ReciprocalSums.CrossPrime.Triad.rho m₀ m₁) g⁻¹).det=1 from ?_)
    rw [←map_mul,←Matrix.det_mul,←map_mul,mul_inv_cancel,map_one,Matrix.det_one,map_one]
  exact (show ∀ y : ZMod 2, y≠0 → y=1 by decide) _ hz

theorem factor (z : RadicalFrame m₀ m₁) (A : Axes (Geom m₀ m₁)) (g : GI)
    (hp : ¬p∣2) (hp' : p.Prime) (ha : a%8=4) :
    ReciprocalSums.DescentCohomology.Tip.Start 8 (under (turn (matrix A (ReciprocalSums.CrossPrime.Triad.rho m₀ m₁) g) a p)) := by
  have hr : PadicInt.toZMod (p:ℤ_[2])=1 := by
    have ho : p≠2 := fun h => hp (h ▸ dvd_refl _)
    have hi := hp'.eq_two_or_odd.resolve_left ho
    rw [map_natCast]
    apply ZMod.val_injective
    rw [ZMod.val_natCast,ZMod.val_one]
    exact hi
  have h' : under (turn (matrix A (ReciprocalSums.CrossPrime.Triad.rho m₀ m₁) g) a p)=
      (ReciprocalSums.TameSymbols.twist a+1)*(ReciprocalSums.TameSymbols.twist a+1) := by
    rw [formula]
    simp only [under,map_add,map_sub,map_mul,map_pow,map_one,map_C,map_X,
      trace_bit z A g,det_bit A g,hr,map_zero,zero_mul,sub_zero,one_mul,one_pow]
    unfold ReciprocalSums.TameSymbols.twist
    have ht : (2:PS)=0 := by rw [←one_add_one_eq_two,ReciprocalSums.DescentCohomology.Cycle.twice]
    rw [←sq,add_sq,ht,zero_mul,zero_mul,add_zero,one_pow]
  rw [h']
  exact (transition ha).mul (transition ha)
open ReciprocalSums.DescentCohomology.Spread ReciprocalSums.DescentCohomology.Nine

theorem marked_pair (z : RadicalFrame m₀ m₁) (A : Axes (Geom m₀ m₁))
    (g g' : GI) (hp : ¬p∣2) (hp' : p.Prime) (hn : 3≤n)
    (h : shave 3 v=Multiplicative.ofAdd 4) :
    ReciprocalSums.DescentCohomology.Tip.Start 16 (under (turn (matrix A (ReciprocalSums.CrossPrime.Triad.rho m₀ m₁) g) (exponent n v) p) *
      under (turn (matrix A (ReciprocalSums.CrossPrime.Triad.rho m₀ m₁) g') (exponent n v⁻¹) p)) :=
  (factor z A g hp hp' (marked hn h)).mul (factor z A g' hp hp' (marked hn (sign h)))
end ReciprocalSums.CrossPrime.Triad.Tip
