import DotsCrossSeven

/-! A fresh calibration, with e ≡ 2 mod 4. The final packet still comes
from one simultaneous seven-prime sample and the same fixed real window. -/
namespace DotsLift.CrossPrime
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {A D a b : ℤ} {pB pJ pI pH : ℕ}

lemma MovingPlan.tilt (h : MovingPlan A D a b pB pJ pI pH) :
    ∃ e, Overhead a D e ∧ e % 4 = 2 := by
  obtain ⟨j₀,hj⟩ := h.high
  let j := j₀+j₀+1
  have hdiv : D ∣ (2:ℤ)^j*a :=
    hj.trans (mul_dvd_mul_right (pow_dvd_pow (2:ℤ) (show j₀ ≤ j by unfold j; omega)) _)
  obtain ⟨k,hk⟩ := hdiv
  refine ⟨j+j+12,?_,by unfold j; omega⟩
  refine ⟨⟨j+6,by omega⟩,by omega,⟨k^2,?_⟩,(2:ℤ)^j*k,?_⟩
  · rw [pow_add,pow_add]
    calc
      _ = 4096*((2:ℤ)^j*a)^2 := by ring
      _ = _ := by rw [hk]; ring
  · rw [pow_add,pow_add]
    calc
      _ = 4096*a*(2:ℤ)^j*((2:ℤ)^j*a) := by ring
      _ = _ := by rw [hk]; ring

theorem MovingPlan.stiff (hc : NarrowSelection 6)
    (h : MovingPlan A D a b pB pJ pI pH) :
    ∃ e l₁ l₂ r s u n t w q : ℕ,
      MovingData A D a b e l₁ l₂ r s u n t w q ∧ NonSplitB a b r s ∧ e%4=2 := by
  obtain ⟨e,he,he4⟩ := h.tilt
  obtain ⟨l₁,l₂,hl,h₁,h₂⟩ := h.extras (intercept A D a b).natAbs
  have ho := all_stations h hl he h₁ h₂
  obtain ⟨M,g⟩ := rail_exists h hl e
  obtain ⟨r,s,u,n,t,w,q,hd,hb⟩ := (g.dials h hl ho hc).read h hl he.1 he.2.1 he.2.2.1
  exact ⟨e,l₁,l₂,r,s,u,n,t,w,q,hd,hb,he4⟩

#print axioms MovingPlan.tilt
#print axioms MovingPlan.stiff
end DotsLift.CrossPrime
