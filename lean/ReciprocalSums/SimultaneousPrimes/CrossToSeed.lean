import ReciprocalSums.SimultaneousPrimes.CrossImage
import ReciprocalSums.SimultaneousPrimes.CrossChart

/-! The descent chart and the crossed leaf refer to the very same
    two classes. Neither uses a second specialization. -/
namespace ReciprocalSums.CrossX
open ReciprocalSums.CrossPrime
set_option autoImplicit false
set_option maxHeartbeats 500000

theorem sample_chart {A D a b : ℤ} {pB pJ pI pH e l₁ l₂ r s u n t w q : ℕ}
    (plan : MovingPlan A D a b pB pJ pI pH)
    (data : MovingData A D a b e l₁ l₂ r s u n t w q)
    (h : SplitChart (alpha ((A:ℚ)/D) a b r s) (beta ((A:ℚ)/D) a b r s)
      ((r:ℚ)/s) (-2*(r:ℚ)*s*((s:ℚ)-r)*N a b r s)) :
    Anchored ((A:ℚ)/D) := by
  obtain ⟨hB,hBA,hAp,_,hd⟩ := data.real_order plan
  obtain ⟨z,d,hr,hz,hw⟩ := h.to_reading (hB.trans (hBA.trans hAp)).ne' hd.ne
  exact sample_image plan data (z:=z) (d:=d) hr hz hw

end ReciprocalSums.CrossX
