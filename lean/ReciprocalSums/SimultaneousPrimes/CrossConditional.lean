import ReciprocalSums.SimultaneousPrimes.CrossTally
import ReciprocalSums.LevelStructures.CrossKConditional
import ReciprocalSums.SimultaneousPrimes.CrossAnchor

/-! A *conditional* endpoint. Its two mathematical assumptions are separate
from the eight-class count and from any unconditional realization route. -/
namespace ReciprocalSums.CrossX
open ReciprocalSums.CrossPrime
set_option autoImplicit false
set_option maxHeartbeats 380000

theorem chart_of_corollary (ct : G5.CTSk.Corollary13ii) : ChartRule := by
  intro A D a b pB pJ pI pH e l₁ l₂ r s u n t w q hp d hns
  obtain ⟨hb,hba,_⟩ := d.real_order hp
  exact Triad.split_of_corollary (hb.trans hba).ne' hb.ne' hba.ne' ct
    (d.card_real hp hns) (d.cross_live hp hns)

theorem anchor_of_corollary (hs : NarrowSelection 6) (ct : G5.CTSk.Corollary13ii)
    (K : ℚ) (hk : 25 < K) : Anchored K :=
  anchor_all hs (chart_of_corollary ct) K hk

end ReciprocalSums.CrossX
