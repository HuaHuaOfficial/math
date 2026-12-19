import ReciprocalSums.SimultaneousPrimes.CrossPacket
import ReciprocalSums.SimultaneousPrimes.CrossNatural
import ReciprocalSums.LevelStructures.CrossKShadow

/-! Clearing the same odd denominator for both roots proves that
the actual rational model is balanced at two. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 760000
namespace ReciprocalSums.CrossPrime
open ReciprocalSums.CrossX
local notation "F" => ℚ_[2]
private theorem clearance {u:ℤ} (hu:Odd u) {x:ℚ} (n:ℕ)
    (he:(u:ℚ)^2*x=((16*n:ℕ):ℚ)) : ‖(x:F)‖<1 := by
  have hw : ‖(u:F)‖=1 := by
    apply le_antisymm (Padic.norm_int_le_one _)
    by_contra! h
    have hv := Padic.norm_intCast_lt_one_iff.mp h
    rcases hu with ⟨t,rfl⟩
    change (2:ℤ) ∣ 2*t+1 at hv
    omega
  have hf := congrArg (fun y:ℚ => (y:F)) he
  rw [Rat.cast_mul,Rat.cast_pow,Rat.cast_intCast,Rat.cast_natCast] at hf
  have h : ‖((16*n:ℕ):F)‖<1 :=
    Padic.norm_natCast_lt_one_iff.mpr (dvd_mul_of_dvd_left (by decide) _)
  rwa [←hf,norm_mul,norm_pow,hw,one_pow,one_mul] at h

namespace MovingData
variable {A D a b : ℤ} {pB pJ pI pH e l₁ l₂ r s u n t w q : ℕ}
variable (d : MovingData A D a b e l₁ l₂ r s u n t w q)
variable (hp : MovingPlan A D a b pB pJ pI pH)
include d


include hp
theorem balanced : Triad.Balanced (alpha ((A:ℚ)/D) a b r s) (beta ((A:ℚ)/D) a b r s) := by
  have hv := values hp.Dpos d
  have ha : (a:ℚ) ≠ 0 := by exact_mod_cast hp.apos.ne'
  have hs : (s:ℚ) ≠ 0 := by exact_mod_cast (d.primes s (by simp)).ne_zero
  have ht : (t:ℚ) ≠ 0 := by exact_mod_cast (d.primes t (by simp)).ne_zero
  have hodd : Odd (a*s*t:ℤ) :=
    ((show Odd a from Int.odd_iff.mpr hp.odd).mul
      (Int.odd_iff.mpr (by have := d.s8; omega))).mul
      (Int.odd_iff.mpr (by have := d.t8; omega))
  refine ⟨clearance hodd (xTop l₁ l₂ r s t w) ?_,
    clearance hodd (xLow s t q) ?_⟩
  · unfold alpha xTop xKey
    rw [hv.Pval,hv.Tval]
    push_cast
    field_simp <;> ring
  · unfold beta xLow
    rw [hv.Qval,hv.Tval]
    push_cast
    field_simp <;> ring

end MovingData
namespace Triad.Packet
theorem balanced {α β:ℚ} (M:Packet α β) : Balanced α β := by
  simpa only [←M.first,←M.second] using M.data.balanced M.plan
end Triad.Packet
end ReciprocalSums.CrossPrime
end
