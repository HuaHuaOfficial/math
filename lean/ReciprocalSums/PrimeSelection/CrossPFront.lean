import ReciprocalSums.SimultaneousPrimes.CrossPacket
import ReciprocalSums.PrimeSelection.CrossPOdd
import ReciprocalSums.PrimeSelection.CrossPSharp
import ReciprocalSums.PrimeSelection.CrossPMod

/-! The actual unscaled split curve of a marked packet. Only the
modularity line here takes the lightweight modularity statement parameter. -/
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Packet
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {α β:ℚ} (M:Packet α β)
include M

theorem radical : RadicalFrame α β := by
  have h := M.data.radical_frame M.plan
  rw [←M.first,←M.second] at h
  exact h

theorem oddL
    (hmod:OAI.NumberTheory.Transcendence.Modularity.EC.ModularityTheorem) :
    OddL α β := by
  obtain ⟨hb,hba⟩ := M.positive
  exact oddL_of_modular hmod (hb.trans hba).ne' hb.ne' hba.ne'

theorem trace {p:ℕ} [Fact p.Prime] (ho:p≠2)
    (hg:(Series.pairAt (E α β) p).2≠0) :
    |Series.pointTrace (E α β) p|+1<(p:ℤ) := by
  obtain ⟨hb,hba⟩ := M.positive
  exact Series.trace_strict (hb.trans hba).ne' hb.ne' hba.ne' ho hg

end ReciprocalSums.CrossPrime.Triad.Packet
