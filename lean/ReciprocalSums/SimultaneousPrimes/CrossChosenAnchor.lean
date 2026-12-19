import ReciprocalSums.SimultaneousPrimes.CrossChosen
import ReciprocalSums.SimultaneousPrimes.CrossConditional

/-! One marked sample. The first endpoint has precisely the local chart
condition left. In the other two the chart is supplied by Corollary 1.3(ii);
no six-direction selection hypothesis remains. -/
namespace ReciprocalSums.CrossX
open ReciprocalSums.CrossKai
set_option autoImplicit false

theorem anchor_six (hc : ChartRule) (K : ℚ) (hk : 25 < K) : Anchored K :=
  anchor_all narrow_six hc K hk

theorem anchor_ct (ct : G5.CTSk.Corollary13ii) (K : ℚ) (hk : 25 < K) : Anchored K :=
  anchor_six (chart_of_corollary ct) K hk

theorem anchor_five_ct (ct : G5.CTSk.Corollary13ii) (R : ℚ) (hr : 5/4 < R) :
    Anchored (4*(5+R)) :=
  anchor_ct ct _ (by linarith only [hr])

end ReciprocalSums.CrossX
