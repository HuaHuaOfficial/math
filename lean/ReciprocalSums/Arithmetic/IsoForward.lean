import ReciprocalSums.Arithmetic.IsoGeneric
import ReciprocalSums.Arithmetic.IsoCofinite
import ReciprocalSums.Arithmetic.IsoTranslate
import ReciprocalSums.Arithmetic.IsoSurjective

/-! An actual surjective homomorphism on the geometric points. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.IsogenyArithmetic
open ReciprocalSums.EllipticCurves WeierstrassCurve Filter
variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] [DecidableEq k] {m D : k}
  (hm : m≠0) (hl : m≠1) (hd : D= -1)

theorem eventually_add (P : Points m) :
    ∀ᶠ Q : Points m in cofinite, phi hm hl hd (P+Q)=phi hm hl hd P+phi hm hl hd Q := by
  cases P with
  | zero =>
    exact Eventually.of_forall (fun Q => by rw [← Affine.Point.zero_def,zero_add,at_zero,zero_add])
  | some x y h =>
    filter_upwards [avoid hm hl 0,avoid hm hl x,avoid hm hl (m/x)] with Q hu hne hmu
    cases Q with
    | zero => exact (hu rfl).elim
    | some u v j =>
      change u≠0 at hu
      change u≠x at hne
      change u≠m/x at hmu
      by_cases hx : x=0
      · subst x
        have hy : y=0 := by
          apply sq_eq_zero_iff.mp
          rw [equation.mp h.1,zero_mul,zero_mul]
        subst y
        rw [add_comm,translate hm hl hd j hu h,at_root,zero_add]
      have hn : x*u≠m := fun e => hmu ((eq_div_iff hx).mpr ((mul_comm u x).trans e))
      exact generic_add hm hl hd h j hx hu hne.symm hn

def forward : Points m →+ ReciprocalSums.SelmerCompanions.Points m D where
  toFun := phi hm hl hd
  map_zero' := rfl
  map_add' := by
    haveI := large hm hl
    exact add_of_cofinite _ (eventually_add hm hl hd)

theorem forward_surjective : Function.Surjective (forward hm hl hd) := onto hm hl hd

theorem forward_kernel (P : Points m) (h : forward hm hl hd P=0) : P+P=0 :=
  kernel hm hl hd P h

end ReciprocalSums.IsogenyArithmetic
