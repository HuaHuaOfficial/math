import ReciprocalSums.SimultaneousPrimes.CrossPlanX
import ReciprocalSums.SimultaneousPrimes.CrossSeven
import ReciprocalSums.SimultaneousPrimes.CrossToSeed

/-! No selection of a second point or a different prime sample.
    The two pending inputs are the fixed-form joint prime selection
    and the realization of one specified descent class. -/
namespace ReciprocalSums.CrossX
open ReciprocalSums.CrossPrime
set_option autoImplicit false
set_option maxHeartbeats 650000

/-- The class at the same marked sample, including the old B-primes. -/
def ChartRule : Prop :=
  ∀ {A D a b : ℤ} {pB pJ pI pH e l₁ l₂ r s u n t w q : ℕ},
    MovingPlan A D a b pB pJ pI pH →
    MovingData A D a b e l₁ l₂ r s u n t w q →
    NonSplitB a b r s →
    SplitChart (alpha ((A:ℚ)/D) a b r s) (beta ((A:ℚ)/D) a b r s)
      ((r:ℚ)/s) (-2*(r:ℚ)*s*((s:ℚ)-r)*N a b r s)

theorem anchor_at (hs : NarrowSelection 6) (hc : ChartRule)
    (A D : ℤ) (hd : 0 < D) (hk : 25*D < A) : Anchored ((A:ℚ)/D) := by
  obtain ⟨a,b,pB,pJ,pI,pH,plan⟩ := exists_moving_plan A D hd hk
  obtain ⟨e,l₁,l₂,r,s,u,n,t,w,q,data,hn⟩ := MovingPlan.seven hs plan
  exact sample_chart plan data (hc plan data hn)

theorem anchor_all (hs : NarrowSelection 6) (hc : ChartRule)
    (K : ℚ) (hk : 25 < K) : Anchored K := by
  have hd : 0 < (K.den:ℤ) := by exact_mod_cast (Nat.pos_of_ne_zero K.den_nz)
  have hd' : 0 < ((K.den:ℤ):ℚ) := by exact_mod_cast hd
  have he : (K.num:ℚ)/(K.den:ℤ) = K := by rw [Int.cast_natCast,Rat.num_div_den]
  have ht : (25:ℚ) < (K.num:ℚ)/(K.den:ℤ) := by rw [he]; exact hk
  have hg : 25*(K.den:ℤ) < K.num := by exact_mod_cast (lt_div_iff₀ hd').mp ht
  exact he ▸ anchor_at hs hc K.num K.den hd hg

theorem anchor_five (hs : NarrowSelection 6) (hc : ChartRule)
    (R : ℚ) (hr : 5/4 < R) : Anchored (4*(5+R)) :=
  anchor_all hs hc _ (by linarith only [hr])

end ReciprocalSums.CrossX
