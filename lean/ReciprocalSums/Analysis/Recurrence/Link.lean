import ReciprocalSums.Analysis.Recurrence.Growth
open Finset Polynomial
open scoped Classical
noncomputable section
namespace ReciprocalSums.ReturnTimes
set_option autoImplicit false
set_option maxHeartbeats 1700000

open ReciprocalSums.FourierEstimates ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer ReciprocalSums.Analysis.BilinearSums ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.Analysis.DyadicTails ReciprocalSums.Analysis.Nilmanifolds ReciprocalSums.StrictRecurrence Filter ReciprocalSums.CramerModel ReciprocalSums.MeanValues.Lattice
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
attribute [local instance] NativeCyclicModel.lie NativeCyclicModel.algebra
  NativeCyclicModel.topology NativeCyclicModel.topologicalAdd
  NativeCyclicModel.continuousSMul NativeCyclicModel.hausdorff

def cap (r A d H : ℕ) := Real.exp ((testScale r A H + (d:ℝ))^d)

/-- The shell is extracted before choosing the degree, the common subset, and
the coefficients. The actual scalar near-integrality relation remains explicit. -/
theorem excess (r A d : ℕ) (hr : Need r) :
    ∀ᶠ H : ℕ in atTop, ∀ {g : ZMod (6*H+1) → ℂ}
      (M : NativeCyclicModel r (6*H+1) (loss r A (power r) H) g) (η : M.L →ₗ[ℚ] ℚ),
      cost r A (power r) H / 16 < strictSum (H:=H) A hr M η →
      ∃ j ∈ range (Nat.log 2 H + 1),
      let B := densePairs (H:=H) A hr M η j
      let δ := ReciprocalSums.StrictRecurrence.density (loss r A (power r) H) H
      Layer H j δ B ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ r →
      ∀ ρ : ℝ, 0 < ρ → (denom (ρ*δ):ℝ) ≤ cap r A d H →
      ∀ F ⊆ B, ρ * B.card ≤ (F.card:ℝ) →
      ∀ X α β c : ℝ, 0 ≤ X → X ≤ cap r A d H →
      Relation F k α β c (X/(2:ℝ)^(j*k)) →
      let Q := rate k (denom (ρ*δ))
      ∀ γ ∈ ({α,β} : Finset ℝ), ∃ q : ℕ, 0 < q ∧ q ≤ Q ∧ ∃ p : ℤ,
        |q*γ - p| ≤ Q * X / ((2:ℝ)^j * ((H/2^j:ℕ):ℝ))^k := by
  have hall : ∀ᶠ H : ℕ in atTop, ∀ k ∈ range (r+1), cap r A d H ≤ Real.sqrt (R H) ∧
      ∀ D : ℕ, (D:ℝ) ≤ cap r A d H → (rate k D:ℝ) ≤ Real.sqrt (R H) :=
    (eventually_all_finset _).mpr (fun k _ => eventual_rate r A k d)
  filter_upwards [hall,log_eventually 2,eventually_ge_atTop 4,dominates 0 4,R_eight]
    with H hb hl hh hR h8
  intro g M η he
  obtain ⟨j,hj,hj'⟩ := strict_overflow (H:=H) A hr M η (by omega) hl he
  refine ⟨j,hj,hj',?_⟩
  intro k hk hk' ρ hρ hd F hf hm X α β c hx hx' hc
  have hs := hb k (mem_range.mpr (by omega))
  simp only [pow_zero,mul_one] at hR
  have ht : 0 < Real.log H := by linarith
  exact on_retained hk hj' hh hR h8 (by unfold ReciprocalSums.StrictRecurrence.density; positivity) hρ hf hm
    hx (hx'.trans hs.1) (hs.2 _ hd) hc
end ReciprocalSums.ReturnTimes
