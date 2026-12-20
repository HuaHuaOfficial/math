import ReciprocalSums.Arithmetic.CompanionField
import ReciprocalSums.Arithmetic.InvolutionFrob

/-!
# Unconditional companion primes for the selected Legendre family

There is no prime-distribution hypothesis. The additional bound T may
be taken to exceed the conductor, without computing its factorization.
-/
namespace ReciprocalSums.Arithmetic.Twisted
open ReciprocalSums.Frobenius

theorem sample_companion {m ε : ℚ} {L : ℕ} (smp : ReciprocalSums.EllipticCurves.Sample L ε m) (T : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime), T < p ∧ p%16=7 ∧ Companion (1-m) m p ∧
      ∀ q : ℕ, ∀ [Fact q.Prime], q≤T → IsSquare (-(p:ℚ_[q])) := by
  obtain ⟨K,F,N,δ,U,hδ,hn,hT,h⟩ := sample_test_field smp T
  obtain ⟨p,hp,hU,k,Fk,hC,ρ,hf⟩ := involution_congruence δ hδ hn U
  have fp : Fact p.Prime := ⟨hp⟩
  exact ⟨p,fp,lt_of_le_of_lt hT hU,h p hU k ρ hf⟩

end ReciprocalSums.Arithmetic.Twisted
