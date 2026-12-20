import ReciprocalSums.SimultaneousPrimes.CrossExtra
import ReciprocalSums.SimultaneousPrimes.CrossPins

/-! the simultaneous-prime construction. One fixed real window for each chosen tuple A,D,a,b.
    All local stations and signed calibrations are constructed here;
    the only remaining input after slope preparation is NarrowSelection 6. -/
namespace ReciprocalSums.CrossPrime
set_option autoImplicit false

theorem MovingPlan.seven (hc : NarrowSelection 6)
    {A D a b : ℤ} {pB pJ pI pH : ℕ} (h : MovingPlan A D a b pB pJ pI pH) :
    ∃ e l₁ l₂ r s u n t w q : ℕ,
      MovingData A D a b e l₁ l₂ r s u n t w q ∧ NonSplitB a b r s := by
  obtain ⟨e,he⟩ := h.headroom
  obtain ⟨l₁,l₂,hl,h₁,h₂⟩ := h.extras (intercept A D a b).natAbs
  have ho := all_stations h hl he h₁ h₂
  obtain ⟨M,g⟩ := rail_exists h hl e
  exact ⟨e,l₁,l₂,(g.dials h hl ho hc).read h hl he.1 he.2.1 he.2.2.1⟩

end ReciprocalSums.CrossPrime
