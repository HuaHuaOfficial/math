import KFinal
import Band
import DotsSourceLanding
import AstraCTSample

/-! Two consumers of the same unmodified prime selection theorem.
The alternate theorem still has explicit inverse and spectral inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
open DotsSource CP21Port

namespace CP21

theorem finish_high (ct : G5.CTSk.Corollary13ii) (h : DotsKai.HighTail) :
    DotsExact.Full := by
  have selectP := DotsKai.sunSelections h
  apply finish
  intro N hN
  let K : ℕ := 4*(N+5)
  have hk : 32 ≤ K := by unfold K; omega
  have h4 : 4 ∣ K := dvd_mul_right _ _
  obtain ⟨m,s⟩ := DotsCurve.sample_of_selection (ε := 1) hk h4 (selectP K hk h4)
    (by norm_num)
  exact at_sample (N := N) s (G5.CTSk.sample_negative ct s) 5 le_rfl

theorem original (ct : G5.CTSk.Corollary13ii) (gs : DotsLiterature.GS44) :
    DotsExact.Full := finish_high ct (DotsLiterature.high gs)

theorem full_band (ct : G5.CTSk.Corollary13ii)
    (C : ℕ → ℕ) (T : ℕ → Family)
    (hi : ∀ r, Need r → Inverse r (C r) (T r))
    (hb : ∀ r, Need r → Band r (C r) (T r)) :
    DotsExact.Full := finish_high ct (high_band C T hi hb)

theorem five_band (ct : G5.CTSk.Corollary13ii)
    (C : ℕ → ℕ) (T : ℕ → Family)
    (hi : ∀ r, Need r → Inverse r (C r) (T r))
    (hb : ∀ r, Need r → Band r (C r) (T r)) :
    DotsExact.OriginalFive := (full_band ct C T hi hb).1

#print DotsExact.Full
#print full_band
#print axioms original
#print axioms full_band
#print axioms five_band
end CP21

-- Local integration of results from goldbach-proofs. See THIRD_PARTY.md and third_party/goldbach/LICENSE.
