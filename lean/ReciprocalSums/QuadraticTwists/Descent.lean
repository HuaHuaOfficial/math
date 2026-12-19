import ReciprocalSums.QuadraticTwists.Representative
import ReciprocalSums.QuadraticTwists.Finish
import ReciprocalSums.Arithmetic.CompanionPrime

/-!
# The two possible classes in the companion descent

Every nonzero representative is covered, including zero u or zero v.
The Selmer interpretation also requires identifying local Kummer
classes with the displayed local equations.
-/
noncomputable section
namespace ReciprocalSums.Arithmetic.Twisted
variable {K ℓ : ℕ} [Fact ℓ.Prime] {ε m u v : ℚ}

theorem companion_descent (s : ReciprocalSums.EllipticCurves.Sample K ε m) (h : Companion (1-m) m ℓ)
    (hn : quadNorm (1-m) u v≠0) (g : Everywhere (1-m) m ℓ u v) :
    Scaled (1-m) 1 0 u v ∨ Scaled (1-m) (-(ℓ:ℚ)) 0 u v := by
  obtain ⟨hm,hl,-⟩ := s.gates
  obtain ⟨a,b,ha,hb,hN,hS⟩ := nonzero_representative hm hl hn
  exact (descent_nonzero s h ha hb hN (scale_everywhere hS g)).imp
    (fun e => scaled_trans e hS) (fun e => scaled_trans e hS)

theorem companion_with_descent (s : ReciprocalSums.EllipticCurves.Sample K ε m) (T : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime), T < p ∧ p%16=7 ∧ Companion (1-m) m p ∧
      (∀ q : ℕ, ∀ [Fact q.Prime], q≤T → IsSquare (-(p:ℚ_[q]))) ∧
      ∀ u v : ℚ, quadNorm (1-m) u v≠0 → Everywhere (1-m) m p u v →
        Scaled (1-m) 1 0 u v ∨ Scaled (1-m) (-(p:ℚ)) 0 u v := by
  obtain ⟨p,hp,ht,h₇,h,hq⟩ := sample_companion s T
  exact ⟨p,hp,ht,h₇,h,hq,fun _ _ => companion_descent s h⟩

end ReciprocalSums.Arithmetic.Twisted
