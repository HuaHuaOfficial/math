import DotsCrossStiff
import DotsCrossAnchor

/-! A decision on the smaller dyadic subfamily suffices, even when
    no rule is available on all the original marks. -/
namespace DotsLift.CrossX
open DotsLift.CrossPrime
set_option autoImplicit false
set_option maxHeartbeats 650000

def StiffRule : Prop :=
  ∀ {A D a b : ℤ} {pB pJ pI pH e l₁ l₂ r s u n t w q : ℕ},
    MovingPlan A D a b pB pJ pI pH →
    MovingData A D a b e l₁ l₂ r s u n t w q →
    NonSplitB a b r s → e%4=2 →
    SplitChart (alpha ((A:ℚ)/D) a b r s) (beta ((A:ℚ)/D) a b r s)
      ((r:ℚ)/s) (-2*(r:ℚ)*s*((s:ℚ)-r)*N a b r s)

theorem ChartRule.stiff (hc : ChartRule) : StiffRule := by
  intro A D a b pB pJ pI pH e l₁ l₂ r s u n t w q plan data ns _
  exact hc plan data ns

theorem anchor_fine_at (hs : NarrowSelection 6) (hc : StiffRule)
    (A D : ℤ) (hd : 0 < D) (hk : 25*D < A) : Anchored ((A:ℚ)/D) := by
  obtain ⟨a,b,pB,pJ,pI,pH,plan⟩ := exists_moving_plan A D hd hk
  obtain ⟨e,l₁,l₂,r,s,u,n,t,w,q,data,hn,he⟩ := MovingPlan.stiff hs plan
  exact sample_chart plan data (hc plan data hn he)

theorem anchor_fine (hs : NarrowSelection 6) (hc : StiffRule)
    (K : ℚ) (hk : 25 < K) : Anchored K := by
  have hd : 0 < (K.den:ℤ) := by exact_mod_cast (Nat.pos_of_ne_zero K.den_nz)
  have hd' : 0 < ((K.den:ℤ):ℚ) := by exact_mod_cast hd
  have he : (K.num:ℚ)/(K.den:ℤ) = K := by rw [Int.cast_natCast,Rat.num_div_den]
  have ht : (25:ℚ) < (K.num:ℚ)/(K.den:ℤ) := by rw [he]; exact hk
  have hg : 25*(K.den:ℤ) < K.num := by exact_mod_cast (lt_div_iff₀ hd').mp ht
  exact he ▸ anchor_fine_at hs hc K.num K.den hd hg

#print axioms ChartRule.stiff
#print axioms anchor_fine_at
#print axioms anchor_fine
end DotsLift.CrossX
