import ReciprocalSums.Analysis.Nilmanifolds.StrictTail
import ReciprocalSums.Analysis.DyadicTails.Join
open ReciprocalSums.Analysis.DyadicTails
open Finset Filter ReciprocalSums.CramerModel ReciprocalSums.FourierEstimates ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer ReciprocalSums.Analysis.BilinearSums ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.Diophantine.Literature ReciprocalSums.MeanValues.Lattice
open OAI.Problem337 OAI.Problem337.Vaughan
open scoped ArithmeticFunction ArithmeticFunction.zeta Classical
noncomputable section
namespace ReciprocalSums.Analysis.Nilmanifolds
set_option autoImplicit false
set_option maxHeartbeats 1400000

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open scoped TensorProduct
attribute [local instance] NativeCyclicModel.lie NativeCyclicModel.algebra
  NativeCyclicModel.topology NativeCyclicModel.topologicalAdd
  NativeCyclicModel.continuousSMul NativeCyclicModel.hausdorff

def strictExp (r A : ℕ) (hr : Need r) := Nat.find (strict_tail r A hr)

def strictSum {r H : ℕ} (A : ℕ) (hr : Need r)
    {g : ZMod (6*H+1) → ℂ} (M : NativeCyclicModel r (6*H+1) (loss r A (power r) H) g)
    (η : M.L →ₗ[ℚ] ℚ) : ℝ :=
  let U := cut H
  let p := testScale r A H
  let K := Nat.ceil (Real.sqrt (R H))
  let C := strictExp r A hr
  ∑ j ∈ range (Nat.log 2 H + 1),
    Real.sqrt (shellWeight H j *
      (∑ z ∈ (longOffDiagPairs H U U j K).filter (fun z =>
        (2:ℝ)^j * Real.exp (-p) < (len H U j z.1 z.2:ℝ) ∧
        StrictPairFactors M.test η z.1 z.2 (len H U j z.1 z.2) p ((p+C)^C)),
        (len H U j z.1 z.2:ℝ)))

/-- One sufficient branch. A model of the residual on the active table is required. -/
def StrictCase {r H : ℕ} (A : ℕ) (hr : Need r) (w : ℕ → ℂ) : Prop :=
  let U := cut H
  ∃ (b : ℕ → ℕ → ℂ), ReciprocalSums.Analysis.CorrelationEstimates.Rows H U U b ∧
    ∃ (g : ZMod (6*H+1) → ℂ) (M : NativeCyclicModel r (6*H+1) (loss r A (power r) H) g)
      (η : M.L →ₗ[ℚ] ℚ), Vert M.test η ∧ Matches H U (ReciprocalSums.Analysis.CorrelationEstimates.rest w b) (seq M.test) ∧
      ‖ReciprocalSums.Analysis.CorrelationEstimates.main H U U w b‖ + strictSum (H:=H) A hr M η ≤ 15 * cost r A (power r) H / 64

def StrictInput : Prop :=
  ∀ r : ℕ, ∀ hr : Need r, ∀ A : ℕ, ∀ᶠ H : ℕ in atTop,
    ∀ g ∈ vertical r (6*H+1) (loss r A (power r) H),
      Oscillates H (loss r A (power r) H) g → ¬ Small (A:=A) hr g →
      StrictCase (H:=H) A hr (against g) ∨
      ∃ U V : ℕ, V ≤ H.sqrt ∧ H ≤ V^4 ∧ ∃ G : Plan H V, legal G U ∧
        ‖fixedMain H U V (against g)‖ + fluctuation G U (against g) ≤ cost r A (power r) H / 4

theorem signed_of_strict (h : StrictInput) : ReciprocalSums.Analysis.CorrelationEstimates.SignedInput := by
  intro r hr A
  filter_upwards [h r hr A,(Nat.find_spec (strict_tail r A hr)).2,
    eventually_ge_atTop 4] with H hi he hH
  intro g hg ho hn
  rcases hi g hg ho hn with ht | hp
  · obtain ⟨b,hb,t,M,η,hv,hm,hcost⟩ := ht
    obtain ⟨h1,h2,h3⟩ := cut_ok hH
    have hc := (he (cut H) h1 h2).2 M.test η M.complexity M.norm hv
    refine ⟨cut H,cut H,b,h2,h3,hb,?_⟩
    unfold ReciprocalSums.Analysis.CorrelationEstimates.price
    simp_rw [match_energy hm]
    change (∑ j ∈ range (Nat.log 2 H + 1), Real.sqrt
        (ReciprocalSums.Analysis.BilinearSums.energy H (cut H) (cut H) j (seq M.test))) ≤
        cost r A (power r) H / 64 + strictSum (H:=H) A hr M η at hc
    linarith only [hc,hcost]
  · obtain ⟨U,V,hv,h4,G,hG,hb⟩ := hp
    have hw : ∀ n ∈ Ioc 0 H, ‖against g n‖ ≤ 1 :=
      fun n _ => by simpa [against] using vertical_bounded r _ _ g hg n
    exact ⟨U,V,_,hv,h4,admissible G U _ hG hw,(price_eq G U _).trans_le hb⟩

theorem full_strict (ct : G5.CTSk.Corollary13ii) (h : StrictInput) : ReciprocalSums.IntegerRepresentation.Full :=
  ReciprocalSums.Analysis.CorrelationEstimates.full_signed ct (signed_of_strict h)

theorem high_strict (h : StrictInput) : ReciprocalSums.PrimesInNumberFields.HighTail := by
  have hrem := ReciprocalSums.Analysis.CorrelationEstimates.remaining (signed_of_strict h)
  have hl : ReciprocalSums.Analysis.BilinearSums.LocalInput vertical := by
    apply osc_local
    intro r hr A
    filter_upwards [hrem r hr A,small_saving hr A] with H hu he
    intro g hg ho
    by_cases hs : Small (A:=A) hr g
    · exact he g hs
    · exact hu g hg ho hs
  exact high_band (fun r => exponent r (vertical r)) vertical
    (fun r hr => (exponent_spec (vertical_inverse r (need_pos hr))).2)
    (fun r hr => to_band (vertical_bounded r) (hl r hr))

end ReciprocalSums.Analysis.Nilmanifolds
