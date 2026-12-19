import ReciprocalSums.SimultaneousPrimes.CrossPellFull
import ReciprocalSums.PrimeSelection.CrossPPrize

/-! Simultaneous Pell opposition and the single governing obstruction. -/
noncomputable section
namespace ReciprocalSums.CrossPrime.Govern
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.TameSymbols
open ReciprocalSums.Frobenius ReciprocalSums.DescentCohomology.Tame
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 700000

theorem select_complete {a c:Mark} (ha:Positive a) (hc:Positive c) (hp:StrongCross a c)
    (hz:∀v t, localZero (plane a c) v t) (T:ℕ) (S:Finset ℕ) (hS:∀q∈S,q.Prime ∧ ¬q∣2) :
    ∃ (ℓ:ℕ) (_:Fact ℓ.Prime) (h:Γ ℚ→Scalar), Prize a c h T ℓ ∧ ReciprocalSums.CMCharacters.Selected ℓ S := by
  obtain ⟨h,hh⟩ := governs_at hz
  obtain ⟨f,hf,he⟩ := hh.normalize ha hc
  obtain ⟨r,hr⟩ := unramified_bound hf.lc
  obtain ⟨i,hi⟩ := unramified_bound (code_loc a)
  obtain ⟨j,hj⟩ := unramified_bound (code_loc c)
  obtain ⟨x,hx⟩ := ha.bound
  obtain ⟨y,hy⟩ := hc.bound
  let R := T+r+i+j+x+y
  obtain ⟨ℓ,hℓ,σ,cl,habs,ha₀,hc₀,h₀,hsel⟩ := hf.opposite ha hc hp R S hS
  have hl := cl.large
  have hs := cl.small
  dsimp only [R] at hl cl
  refine ⟨ℓ,hℓ,f,⟨hf,cl.mono (by omega),ha,hc,he,
    hx ℓ (cl.mono (by omega)),hy ℓ (cl.mono (by omega)),
    hf.detect habs ha₀ hc₀ h₀,?_,?_⟩,hsel⟩
  · intro g hg
    exact (hr ℓ (by omega) g hg).trans hf.one
  intro q _
  by_cases hq : q≤R
  · exact Or.inl (hs q hq)
  dsimp only [R] at hq
  refine Or.inr ⟨by omega,?_⟩
  intro g hg
  exact ⟨(hr q (by omega) g hg).trans hf.one,
    (hi q (by omega) g hg).trans (code_one a),
    (hj q (by omega) g hg).trans (code_one c)⟩

end ReciprocalSums.CrossPrime.Govern
