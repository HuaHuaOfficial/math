import ReciprocalSums.Analysis.CorrelationEstimates.Signed
import ReciprocalSums.Analysis.CorrelationEstimates.Budget
open Finset Filter ReciprocalSums.CramerModel ReciprocalSums.FourierEstimates ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer ReciprocalSums.Analysis.BilinearSums ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.Diophantine.Literature ReciprocalSums.MeanValues.Lattice
open OAI.Problem337 OAI.Problem337.Vaughan
open scoped ArithmeticFunction ArithmeticFunction.zeta Classical
noncomputable section
namespace ReciprocalSums.Analysis.CorrelationEstimates
set_option autoImplicit false
set_option maxHeartbeats 1400000

/-- A sufficient estimate only on the tests not discharged by ReciprocalSums.Analysis.ShortIntervals. -/
def SignedInput : Prop :=
  ∀ r : ℕ, ∀ hr : Need r, ∀ A : ℕ, ∀ᶠ H : ℕ in atTop,
    ∀ g ∈ vertical r (6*H+1) (loss r A (power r) H),
      Oscillates H (loss r A (power r) H) g → ¬ Small (A:=A) hr g →
      ∃ U V : ℕ, ∃ p, V ≤ H.sqrt ∧ H ≤ V^4 ∧ Rows H U V p ∧
        ReciprocalSums.Analysis.CorrelationEstimates.price H U V (against g) p ≤ cost r A (power r) H / 4

theorem remaining (hs : SignedInput) : Remaining := by
  intro r hr A
  obtain ⟨M,hM⟩ := eventually_atTop.1 ReciprocalSums.Analysis.CorrelationEstimates.charge
  filter_upwards [hs r hr A,allowance_rows r A,room r A (power r),vaughan_error,
    dominates 0 1,eventually_ge_atTop ((M+1)^4),eventually_ge_atTop 1] with H hi ha hc he hR ht hh
  intro g hg ho hn
  obtain ⟨U,V,p,hv,hq,hp,hb⟩ := hi g hg ho hn
  have hmv : M+1 ≤ V := by
    by_contra! he'
    exact (not_lt_of_ge (ht.trans hq)) (Nat.pow_lt_pow_left he' (by decide))
  have hi' := hM V (by omega) H U (against g) p hp
  have ha' := ha V (by omega) hq
  have hw : ∀ n ∈ Ioc 0 H, ‖against g n‖ ≤ 1 :=
    fun n _ => by simpa [against] using vertical_bounded r _ _ g hg n
  have he' := he _ hw U V hv
  simp only [pow_zero,mul_one] at hR
  have hr0 := Rpos H
  have hsmall : (H:ℝ)/R H ≤ (H:ℝ)/Real.sqrt (R H) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.sqrt_le_iff.mpr ⟨hr0.le,by nlinarith⟩)
  have hpos : 0 < (H:ℝ)/Real.sqrt (R H) := by positivity
  linarith only [hb,hi',ha',he',hsmall,hpos,hc,
    norm_le_norm_sub_add (pair H (against g)) (combined H U V (against g))]

theorem full_signed (ct : G5.CTSk.Corollary13ii) (hs : SignedInput) : ReciprocalSums.IntegerRepresentation.Full :=
  full_remaining ct (remaining hs)
end ReciprocalSums.Analysis.CorrelationEstimates
