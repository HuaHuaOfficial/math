import ReciprocalSums.SimultaneousPrimes.CrossActual
import ReciprocalSums.LevelStructures.CrossKSel

/-! The genuine two-Selmer group on this moving sample, unconditionally.
This module does not import the separate corollary-based implication. -/
namespace ReciprocalSums.CrossPrime.MovingData
open ReciprocalSums.CrossX
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {A D a b : ℤ} {pB pJ pI pH e l₁ l₂ r s u n t w q : ℕ}
variable (d : MovingData A D a b e l₁ l₂ r s u n t w q)
variable (hp : MovingPlan A D a b pB pJ pI pH)
include d hp

theorem card_real (hns : NonSplitB a b r s) :
    Nat.card (Triad.Sel (alpha ((A:ℚ)/D) a b r s) (beta ((A:ℚ)/D) a b r s)) = 8 := by
  obtain ⟨hb,hba,_⟩ := d.real_order hp
  have ha := (hb.trans hba).ne'
  exact d.cross_eight hp hns (Triad.Sel _ _)
    (Triad.ticket ha hb.ne' hba.ne') (Triad.ticket_surj ha hb.ne' hba.ne')
    (Triad.ticket_eq ha hb.ne' hba.ne')

end ReciprocalSums.CrossPrime.MovingData
