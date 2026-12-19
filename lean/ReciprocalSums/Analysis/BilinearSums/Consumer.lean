import ReciprocalSums.Analysis.InverseTheorem.Final
import ReciprocalSums.Analysis.BilinearSums.Residual
open ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer
open scoped Classical
noncomputable section
namespace ReciprocalSums.Analysis.BilinearSums

theorem need_pos {r : ℕ} (hr : Need r) : 1 ≤ r := by
  rcases hr with rfl | ⟨q,_,rfl⟩ <;> omega

/-- Pin one admissible inverse exponent per degree independently of the signal. -/
def exponent (r : ℕ) (T : Family) : ℕ :=
  if h : ∃ C : ℕ, 2 ≤ C ∧ Inverse r C T then Nat.find h else 2

theorem exponent_spec {r : ℕ} {T : Family}
    (h : ∃ C : ℕ, 2 ≤ C ∧ Inverse r C T) :
    2 ≤ exponent r T ∧ Inverse r (exponent r T) T := by
  simpa only [exponent, dite_eq_left h] using Nat.find_spec h

def LocalInput (T : ℕ → Family) : Prop :=
  ∀ r : ℕ, Need r → Residual r (exponent r (T r)) (T r)

theorem full_local (ct : G5.CTSk.Corollary13ii) (T : ℕ → Family)
    (hi : ∀ r : ℕ, 1 ≤ r → ∃ C : ℕ, 2 ≤ C ∧ Inverse r C (T r))
    (ht : ∀ r, Bounded (T r)) (hl : LocalInput T) :
    ReciprocalSums.IntegerRepresentation.Full :=
  full_band ct (fun r => exponent r (T r)) T
    (fun r hr => (exponent_spec (hi r (need_pos hr))).2)
    (fun r hr => to_band (ht r) (hl r hr))

end ReciprocalSums.Analysis.BilinearSums
