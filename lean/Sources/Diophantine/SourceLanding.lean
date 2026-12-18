import DotsSample
import DotsExactOpen
import DotsExactGate

/-! The final arithmetic landing. No rank, pairing or analytic estimate
is needed once the selected rational point is in hand. At the application
site the choice of m and the negative point have to refer to the SAME
sample. Nothing here postulates an all-N point or prime-selection theorem. -/
set_option autoImplicit false
namespace DotsSource
open Reciprocal DotsCurve DotsExact

/-- On the open real branch, the actual coordinates suffice in every dimension.
No upper bound on m, no nonsquare hypothesis and no rank assumption. -/
theorem of_coordinates {N : ℕ} {t m x y : ℚ}
    (ht : 1 < t) (ht' : t < 4*((N : ℚ)+5))
    (h : (1-m)*(t-1)*(4*((N : ℚ)+5)-t)=16*t)
    (hx : x<0) (hy : y^2=x*(x^2+2*(1+m)*x+(1-m)^2)) :
    ∀ n : ℕ, 5 ≤ n → Solves n N :=
  DotsDyadic.from_five (open_five ⟨t,m,x,y,ht,ht',h,hx,hy⟩)

/-- The sample's scale and the curve parameter are retained; the auxiliary
width ε is arbitrary. The arithmetic projection only uses the sample's shape. -/
theorem at_sample {N : ℕ} {ε m : ℚ}
    (s : Sample (4*(N+5)) ε m) (p : HasNegativeX m) :
    ∀ n : ℕ, 5 ≤ n → Solves n N := by
  obtain ⟨t,ht,ht',h⟩ := s.gates.2.2.2.2.2.1
  obtain ⟨x,y,hx,hy⟩ := p
  have hK : (↑(4*(N+5) : ℕ) : ℚ) = 4*((N : ℚ)+5) := by
    push_cast
    rfl
  rw [hK] at ht' h
  exact of_coordinates (by linarith : 1<t) ht' h hx hy

/-- Assembly combinator, not an external hypothesis: the proof argument
is constructed in the final theorem by applying the two arithmetic chains. -/
theorem finish (proof : ∀ N : ℕ, 3 ≤ N → Solves 5 N) : Full := by
  apply original_iff_full.mp
  apply original_iff.mpr
  intro N hN
  induction N,hN using Nat.le_induction with
  | base => exact solves_two 5 le_rfl
  | succ N _ _ => exact proof (N+1) (by omega)

end DotsSource

#check DotsSource.at_sample
#print axioms DotsSource.of_coordinates
#print axioms DotsSource.at_sample
#print axioms DotsSource.finish
#print axioms Reciprocal.not_solves_four_eight
#print axioms DotsDyadic.from_five