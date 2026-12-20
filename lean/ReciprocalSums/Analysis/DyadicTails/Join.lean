import ReciprocalSums.Analysis.DyadicTails.Tail
import ReciprocalSums.Analysis.DyadicTails.End
open Finset Filter ReciprocalSums.CramerModel ReciprocalSums.FourierEstimates ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer ReciprocalSums.Analysis.BilinearSums ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.Diophantine.Literature ReciprocalSums.MeanValues.Lattice
open OAI.Problem337 OAI.Problem337.Vaughan
open scoped ArithmeticFunction ArithmeticFunction.zeta Classical
noncomputable section
namespace ReciprocalSums.Analysis.DyadicTails
set_option autoImplicit false
set_option maxHeartbeats 1400000

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open scoped TensorProduct
attribute [local instance] NativeCyclicModel.lie NativeCyclicModel.algebra
  NativeCyclicModel.topology NativeCyclicModel.topologicalAdd
  NativeCyclicModel.continuousSMul NativeCyclicModel.hausdorff

def cut (H : ℕ) := H.sqrt.sqrt + 1

theorem cut_ok {H : ℕ} (hH : 4 ≤ H) :
    H.sqrt.sqrt ≤ cut H ∧ cut H ≤ H.sqrt ∧ H ≤ (cut H)^4 := by
  refine ⟨Nat.le_succ _,?_,(lt_succ_sqrt_sqrt_pow_four H).le⟩
  have h2 : 2 ≤ H.sqrt := Nat.le_sqrt.mpr hH
  have hs := Nat.sqrt_le H.sqrt
  unfold cut
  by_contra! hh
  have he : H.sqrt ≤ H.sqrt.sqrt := by omega
  nlinarith

/-- Match the Type II kernel only on the active part of the multiplication table. -/
def Matches (H U : ℕ) (z : ℕ → ℕ → ℂ) (v : ℕ → ℂ) :=
  ∀ m n : ℕ, U < m → U < n → m*n ≤ H → z m n = v (m*n)

theorem match_energy {H U : ℕ} {z : ℕ → ℕ → ℂ} {v : ℕ → ℂ}
    (h : Matches H U z v) (j : ℕ) :
    ReciprocalSums.Analysis.CorrelationEstimates.bound H U U j z = ReciprocalSums.Analysis.BilinearSums.energy H U U j v := by
  have hm (m n : ℕ) (hu : U < m) (hv : U < n) :
      ReciprocalSums.Analysis.CorrelationEstimates.mask H z m n = ReciprocalSums.Analysis.BilinearSums.mask H v m n := by
    unfold ReciprocalSums.Analysis.CorrelationEstimates.mask ReciprocalSums.Analysis.BilinearSums.mask
    split
    · exact h _ _ hu hv (by assumption)
    · rfl
  have he : ReciprocalSums.Analysis.CorrelationEstimates.gram H U U j z = correlations H U U j v := by
    refine sum_congr rfl fun n hn => sum_congr rfl fun k hk => congrArg norm ?_
    refine sum_congr rfl fun m hmem => ?_
    have hu := (VaughanDyadic.mem_shell.mp hmem).1
    rw [hm _ _ hu (mem_Ioc.mp hn).1,hm _ _ hu (mem_Ioc.mp hk).1]
  rw [ReciprocalSums.Analysis.CorrelationEstimates.bound,he]
  rfl

def tailExp (r A : ℕ) (hr : Need r) := Nat.find (typeII_range r A hr)

def exceptionSum {r H : ℕ} (A : ℕ) (hr : Need r)
    {g : ZMod (6*H+1) → ℂ} (M : NativeCyclicModel r (6*H+1) (loss r A (power r) H) g)
    (η : M.L →ₗ[ℚ] ℚ) : ℝ :=
  let U := cut H
  let p := testScale r A H
  let K := Nat.ceil (Real.sqrt (R H))
  let C := tailExp r A hr
  ∑ j ∈ range (Nat.log 2 H + 1),
    Real.sqrt (shellWeight H j *
      (((longOffDiagPairs H U U j K).filter
        (fun z => PairFactors M.test η z.1 z.2 (len H U j z.1 z.2) p ((p + C)^C))).card:ℝ) *
      (2:ℝ)^j)

/-- One sufficient branch. A model of the residual on the active table is required. -/
def TailCase {r H : ℕ} (A : ℕ) (hr : Need r) (w : ℕ → ℂ) : Prop :=
  let U := cut H
  ∃ (b : ℕ → ℕ → ℂ), ReciprocalSums.Analysis.CorrelationEstimates.Rows H U U b ∧
    ∃ (g : ZMod (6*H+1) → ℂ) (M : NativeCyclicModel r (6*H+1) (loss r A (power r) H) g)
      (η : M.L →ₗ[ℚ] ℚ), Vert M.test η ∧ Matches H U (ReciprocalSums.Analysis.CorrelationEstimates.rest w b) (seq M.test) ∧
      ‖ReciprocalSums.Analysis.CorrelationEstimates.main H U U w b‖ + exceptionSum (H:=H) A hr M η ≤ 15 * cost r A (power r) H / 64

def MixedInput : Prop :=
  ∀ r : ℕ, ∀ hr : Need r, ∀ A : ℕ, ∀ᶠ H : ℕ in atTop,
    ∀ g ∈ vertical r (6*H+1) (loss r A (power r) H),
      Oscillates H (loss r A (power r) H) g → ¬ Small (A:=A) hr g →
      TailCase (H:=H) A hr (against g) ∨
      ∃ U V : ℕ, V ≤ H.sqrt ∧ H ≤ V^4 ∧ ∃ G : Plan H V, legal G U ∧
        ‖fixedMain H U V (against g)‖ + fluctuation G U (against g) ≤ cost r A (power r) H / 4

theorem signed_of_mixed (h : MixedInput) : ReciprocalSums.Analysis.CorrelationEstimates.SignedInput := by
  intro r hr A
  filter_upwards [h r hr A,(Nat.find_spec (typeII_range r A hr)).2,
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
        cost r A (power r) H / 64 + exceptionSum (H:=H) A hr M η at hc
    linarith only [hc,hcost]
  · obtain ⟨U,V,hv,h4,G,hG,hb⟩ := hp
    have hw : ∀ n ∈ Ioc 0 H, ‖against g n‖ ≤ 1 :=
      fun n _ => by simpa [against] using vertical_bounded r _ _ g hg n
    exact ⟨U,V,_,hv,h4,admissible G U _ hG hw,(price_eq G U _).trans_le hb⟩

theorem full_mixed (ct : G5.CTSk.Corollary13ii) (h : MixedInput) : ReciprocalSums.IntegerRepresentation.Full :=
  ReciprocalSums.Analysis.CorrelationEstimates.full_signed ct (signed_of_mixed h)
end ReciprocalSums.Analysis.DyadicTails
