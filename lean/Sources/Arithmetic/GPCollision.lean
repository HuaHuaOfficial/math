import AstraConcatenate
import AstraProfile

/-! The collision budget of the iterated concatenation is exactly
the zero atom of a repeatedly convolved profile, up to group size. -/
open Finset
open scoped BigOperators Classical
noncomputable section
namespace AstraMean.GP
open Law
variable {I : Type*} {G : Type} [AddCommGroup G] [Fintype G]

omit [AddCommGroup G] in
theorem mass_as_atom (A : Law G) (t : G) :
    mass A.support A.value t = (Fintype.card G:ℝ) * A.atom t := by
  unfold mass atom avg
  rw [expect_eq_sum_div_card,← sum_filter]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  ring

theorem score_eq (A : Law G) :
    score A = (Fintype.card G:ℝ) * A.delta.atom 0 := by
  have he : score A = A.avg (fun t => mass A.support A.value t) := by
    unfold score collision Law.avg
    rw [mass_avg _ A.value (mass A.support A.value)]
    simp only [sq]
  rw [he]
  simp_rw [mass_as_atom,avg_scale]
  apply congrArg ((Fintype.card G:ℝ) * ·)
  unfold atom
  rw [avg_delta]
  simp only [sub_eq_zero]

theorem liftScore_zero (J : Law I) (A : I → List (Law G)) (k : ℕ) :
    liftScore J A k score = (Fintype.card G:ℝ) * profile J A k 0 := by
  have he : (score : Law G → ℝ) =
      (fun a => (Fintype.card G:ℝ) * a.delta.atom 0) := funext score_eq
  rw [he,lift_scale]
  rfl

theorem concatenate_zero (J : Law I) (k s : ℕ) (A : I → List (Law G)) (hA : Size A s)
    {D : ℝ} (hD : 0 < D) (f : G → ℂ) (hf : OneBound f) :
    (J.avg (fun i => augmented (A i) f))^(2^(finalDepth k s)) ≤
      recovery (finalSize k s) D f +
        D⁻¹ * (finalScale k s * ((Fintype.card G:ℝ) * profile J A k 0)) := by
  rw [← liftScore_zero]
  exact concatenate J k s A hA hD f hf

end AstraMean.GP
#check AstraMean.GP.liftScore_zero
#check AstraMean.GP.concatenate_zero
#print axioms AstraMean.GP.score_eq
#print axioms AstraMean.GP.liftScore_zero
#print axioms AstraMean.GP.concatenate_zero
