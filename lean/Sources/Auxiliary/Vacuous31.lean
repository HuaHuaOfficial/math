import Budget29

namespace Audit31
open CP29Return
/-- Submitted DescentBridge30, line 371. Even M = 1 is demanded. -/
theorem impossible_I {s : ℕ} (hs : 1 ≤ s) (D₀ : ℕ) :
    ¬ (∀ i k : ℕ, 1 ≤ k → k ≤ s → rate k D₀ ≤ 2 ^ (i + 1) - 1) := by
  intro h
  have h0 := h 0 1 le_rfl hs
  norm_num [rate,expandCost] at h0
  <;> omega

/-- Submitted DescentBridge30, line 559. There is an empty shell for every H. -/
theorem impossible_II {s : ℕ} (hs : 1 ≤ s) (D₀ H : ℕ) :
    ¬ (∀ j k' : ℕ, 1 ≤ k' → k' ≤ s → rate k' D₀ ≤ H / 2 ^ j) := by
  intro h
  have h0 := h H 1 le_rfl hs
  rw [Nat.div_eq_of_lt (Nat.lt_two_pow_self)] at h0
  exact (rate_pos 1 D₀).not_ge h0

#print axioms impossible_I
#print axioms impossible_II
end Audit31
