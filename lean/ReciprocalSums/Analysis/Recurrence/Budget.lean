import Mathlib
open Finset Polynomial
open scoped Classical
noncomputable section
namespace ReciprocalSums.ReturnTimes
set_option autoImplicit false
set_option maxHeartbeats 1700000

/-- D bounds inverse density. S bounds inverse density after differencing.
T is the cost of the preceding degree. -/
def expandCost (k S T : ℕ) :=
  let L := S*T
  let Q := 4*L
  1 + 2*T + Q + (k+1)*Q*T + 48*Q*T*L

def rate : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, D => expandCost k (4*D^2) (rate k (4*D^2))

theorem rate_pos (k D : ℕ) : 0 < rate k D := by
  cases k <;> simp only [rate,expandCost] <;> positivity

/-- At fixed degree the loss is an actual polynomial with nonnegative integer coefficients. -/
theorem rate_poly (k : ℕ) : ∃ P : ℕ[X], ∀ D : ℕ, P.eval D = rate k D := by
  induction k with
  | zero => exact ⟨1,fun D => by simp [rate]⟩
  | succ k ih =>
    obtain ⟨P,hP⟩ := ih
    let S : ℕ[X] := C 4 * X^2
    let T := P.comp S
    let L := S*T
    let Q := C 4 * L
    refine ⟨1 + C 2*T + Q + C (k+1)*Q*T + C 48*Q*T*L,fun D => ?_⟩
    simp only [Q,L,T,S,eval_add,eval_mul,eval_one,eval_C,eval_pow,eval_X,eval_comp,hP,rate,expandCost]

theorem rates (k S T : ℕ) :
    2*T ≤ expandCost k S T ∧ 4*(S*T) ≤ expandCost k S T ∧
    (k+1)*(4*(S*T))*T ≤ expandCost k S T ∧
    48*(4*(S*T))*T*(S*T) ≤ expandCost k S T := by
  unfold expandCost
  dsimp only
  omega

end ReciprocalSums.ReturnTimes
