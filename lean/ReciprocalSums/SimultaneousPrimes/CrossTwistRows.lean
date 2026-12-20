import ReciprocalSums.SimultaneousPrimes.CrossTrim
import ReciprocalSums.SimultaneousPrimes.CrossWings
import ReciprocalSums.SimultaneousPrimes.CrossSweep
import ReciprocalSums.SimultaneousPrimes.CrossActual

/-! Exhaustion of the companion's Selmer readings modulo its actual
rational 2-torsion. This is an inclusion, not a count of twist points. -/
namespace ReciprocalSums.CrossPrime
open ReciprocalSums.CrossX
set_option autoImplicit false
set_option maxHeartbeats 470000

namespace MovingData
variable {A D a b : ℤ} {pB pJ pI pH e l₁ l₂ r s u n t w q : ℕ}
variable (d : MovingData A D a b e l₁ l₂ r s u n t w q)
variable (hp : MovingPlan A D a b pB pJ pI pH)
include d hp

theorem twist_rows (hns : NonSplitB a b r s) {ℓ : ℕ} [hl : Fact ℓ.Prime]
    (hc : CleanTwist (twistCutoff (alpha ((A:ℚ)/D) a b r s)
      (beta ((A:ℚ)/D) a b r s)) ℓ) :
    TwistRows (alpha ((A:ℚ)/D) a b r s) (beta ((A:ℚ)/D) a b r s)
      ((r:ℚ)/s) (-2*(r:ℚ)*s*((s:ℚ)-r)*N a b r s) (-(ℓ:ℚ)) := by
  obtain ⟨hb,hba,hap,_,hy⟩ := d.real_order hp
  have ha := hb.trans hba
  have hd : -(ℓ:ℚ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast hl.out.ne_zero)
  have h1 := mul_ne_zero hd ha.ne'
  have h2 := mul_ne_zero hd hb.ne'
  have h3 : -(ℓ:ℚ)*alpha ((A:ℚ)/D) a b r s ≠ -(ℓ:ℚ)*beta ((A:ℚ)/D) a b r s :=
    fun h => hba.ne' (mul_left_cancel₀ hd h)
  obtain ⟨h₁,h₂,h₃⟩ := hc.index_one ha.ne' hb.ne' hba.ne'
  intro x y h
  obtain ⟨X,Y,hT,hx,hy'⟩ := RawTorsion.subtract h1 h2 h3 h₁ h₂ h₃ h.nx h.ny
  have hV := hT.valid h1 h2 h3
  have hxy := h.quotient hV h1 h2 h3
  obtain ⟨he,_,hy₀⟩ := hc.recover ha.ne' hb.ne' hba.ne' hxy hx hy'
  obtain ⟨v,hv,hw⟩ := d.three_pivots hp (d.real_shape hp) (d.cross_laws hp hns)
    ha.ne' hb.ne' hba.ne' (ha.trans hap).ne' hy.ne he
  exact ⟨X,Y,hT,hV.nx,hV.ny,positive_rows ha hba hy hy₀ v hv hw⟩

end MovingData
end ReciprocalSums.CrossPrime
