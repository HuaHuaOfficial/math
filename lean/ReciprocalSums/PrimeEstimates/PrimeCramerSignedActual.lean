import ReciprocalSums.PrimeEstimates.PrimeCramerCancel

noncomputable section
open Finset
open scoped BigOperators Classical
namespace ReciprocalSums.Diophantine.CramerCutoff
/-- Conditional finite-interval moment comparison: arbitrary chosen vertex
sets at high primes all share one explicit error after alternating signs. -/
theorem signed_actual_cutoff {I : Type*} [Fintype I]
    (V : Finset (I → Bool)) (hV : V.Nonempty)
    (M : Finset (I → Bool) → ℝ) (v : Finset (I → Bool) → ℕ → Finset (I → Bool))
    (P : Finset ℕ) {w L T : ℕ} (hw : 0<w) (hT : 2*T≤w)
    (hP : ∀ p∈P, w<p ∧ p≤w+L)
    (hv : ∀ S∈V.powerset, ∀ p∈P, (v S p).card≤T) (c ε : ℝ)
    (hM : ∀ S∈V.powerset, |M S - c * ∏ p∈P, cubeFactor (v S p) p|≤ε) :
    |∑ S∈V.powerset, (-1:ℝ)^S.card*M S| ≤
      (2:ℝ)^V.card * (|c| * (Real.exp (4*(T:ℝ)^2/(w:ℝ))-1) + ε) := by
  apply signed_cutoff_tail_with_error V hV M
    (fun S => ∏ p∈P, cubeFactor (v S p) p) c
  · intro S hS
    exact actual_cutoff_tail P (v S) hw hT hP (hv S hS)
  · exact hM

end ReciprocalSums.Diophantine.CramerCutoff
