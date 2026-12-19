import Mathlib

noncomputable section
namespace ReciprocalSums.FourierEstimates

def plainArcs (P H : ℕ) := {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ P ∧ a ≤ q ∧
    Nat.Coprime a q ∧ |t - (a : ℝ) / q| ≤ (P : ℝ) / ((q : ℝ) * H)}

def polyArcs (A H : ℕ) := plainArcs ((Nat.log 2 (H+2))^(2*(A+1)+16)) H

end ReciprocalSums.FourierEstimates
end

-- Local integration of results from goldbach-proofs. See THIRD_PARTY.md and third_party/goldbach/LICENSE.
