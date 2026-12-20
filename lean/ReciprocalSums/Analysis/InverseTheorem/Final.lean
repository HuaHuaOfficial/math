import ReciprocalSums.HeckeAnalysis.KFinal
import ReciprocalSums.AnalyticNumberTheory.Band
import ReciprocalSums.Diophantine.SourceLanding
import ReciprocalSums.GaloisCohomology.CTSample

/-! Two consumers of the same unmodified prime selection theorem.
The alternate theorem still has explicit inverse and spectral inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
open ReciprocalSums.Diophantine.Source ReciprocalSums.CyclicTransfer

namespace ReciprocalSums.Analysis.InverseTheorem

theorem finish_high (ct : G5.CTSk.Corollary13ii) (h : ReciprocalSums.PrimesInNumberFields.HighTail) :
    ReciprocalSums.IntegerRepresentation.Full := by
  have selectP := ReciprocalSums.PrimesInNumberFields.sunSelections h
  apply finish
  intro N hN
  let K : ℕ := 4*(N+5)
  have hk : 32 ≤ K := by unfold K; omega
  have h4 : 4 ∣ K := dvd_mul_right _ _
  obtain ⟨m,s⟩ := ReciprocalSums.EllipticCurves.sample_of_selection (ε := 1) hk h4 (selectP K hk h4)
    (by norm_num)
  exact at_sample (N := N) s (G5.CTSk.sample_negative ct s) 5 le_rfl

theorem original (ct : G5.CTSk.Corollary13ii) (gs : ReciprocalSums.Diophantine.Literature.GS44) :
    ReciprocalSums.IntegerRepresentation.Full := finish_high ct (ReciprocalSums.Diophantine.Literature.high gs)

theorem full_band (ct : G5.CTSk.Corollary13ii)
    (C : ℕ → ℕ) (T : ℕ → Family)
    (hi : ∀ r, Need r → Inverse r (C r) (T r))
    (hb : ∀ r, Need r → Band r (C r) (T r)) :
    ReciprocalSums.IntegerRepresentation.Full := finish_high ct (high_band C T hi hb)

theorem five_band (ct : G5.CTSk.Corollary13ii)
    (C : ℕ → ℕ) (T : ℕ → Family)
    (hi : ∀ r, Need r → Inverse r (C r) (T r))
    (hb : ∀ r, Need r → Band r (C r) (T r)) :
    ReciprocalSums.IntegerRepresentation.OriginalFive := (full_band ct C T hi hb).1

end ReciprocalSums.Analysis.InverseTheorem

-- Local integration of results from goldbach-proofs. See THIRD_PARTY.md and third_party/goldbach/LICENSE.
