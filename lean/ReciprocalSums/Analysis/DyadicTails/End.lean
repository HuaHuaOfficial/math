import ReciprocalSums.Analysis.DyadicTails.Rows
import ReciprocalSums.Analysis.DyadicTails.Variance
open Finset Filter ReciprocalSums.CramerModel ReciprocalSums.FourierEstimates ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer ReciprocalSums.Analysis.BilinearSums ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.Diophantine.Literature ReciprocalSums.MeanValues.Lattice
open OAI.Problem337 OAI.Problem337.Vaughan
open scoped ArithmeticFunction ArithmeticFunction.zeta Classical
noncomputable section
namespace ReciprocalSums.Analysis.DyadicTails
set_option autoImplicit false
set_option maxHeartbeats 1400000

def ProjectedInput : Prop :=
  ∀ r : ℕ, ∀ hr : Need r, ∀ A : ℕ, ∀ᶠ H : ℕ in atTop,
    ∀ g ∈ vertical r (6*H+1) (loss r A (power r) H),
      Oscillates H (loss r A (power r) H) g → ¬ Small (A:=A) hr g →
      ∃ U V : ℕ, V ≤ H.sqrt ∧ H ≤ V^4 ∧ ∃ G : Plan H V, legal G U ∧
        ‖fixedMain H U V (against g)‖ + fluctuation G U (against g) ≤ cost r A (power r) H / 4

theorem signed_of_projected (h : ProjectedInput) : ReciprocalSums.Analysis.CorrelationEstimates.SignedInput := by
  intro r hr A
  filter_upwards [h r hr A] with H hi
  intro g hg ho hn
  obtain ⟨U,V,hv,h4,G,hG,hb⟩ := hi g hg ho hn
  have hw : ∀ n ∈ Ioc 0 H, ‖against g n‖ ≤ 1 :=
    fun n _ => by simpa [against] using vertical_bounded r _ _ g hg n
  exact ⟨U,V,_,hv,h4,admissible G U _ hG hw,(price_eq G U _).trans_le hb⟩

theorem full_projected (ct : G5.CTSk.Corollary13ii) (h : ProjectedInput) : ReciprocalSums.IntegerRepresentation.Full :=
  ReciprocalSums.Analysis.CorrelationEstimates.full_signed ct (signed_of_projected h)

theorem flat_legal (H U V : ℕ) :
    legal (H:=H) (V:=V) (fun m => Grid.single (H/m) V 1 (by decide)) U := by
  intro m _ _
  have h0 : 0 ≤ width (H/m) := by unfold width; exact Real.rpow_nonneg (Real.log_natCast_nonneg _) _
  have h1 : 1 ≤ R (H/m) := Real.one_le_exp h0
  have hs : 1 ≤ Real.sqrt (R (H/m)) := Real.le_sqrt_of_sq_le (by simpa using h1)
  change (∑ _i : Fin 1, ((1:ℕ):ℝ)) ≤ Real.sqrt (R (H/m))
  rw [Fin.sum_univ_one,Nat.cast_one]
  exact hs

/-- The signed term is small for every global piecewise periodic input
within the existing ReciprocalSums.Analysis.CorrelationEstimates budget. The estimate does not depend on the grid. -/
theorem fixed_periodic :
    ∀ᶠ H : ℕ in atTop, ∀ V U J : ℕ, H ≤ V^4 → V ≤ H.sqrt →
    ∀ t : Fin J → Piece H, (∑ i, ((t i).q:ℝ)) ≤ Real.sqrt (R V) →
    (∀ n ∈ Ioc 0 H, ‖approxSum t n‖ ≤ 1) →
    ‖fixedMain H U V (approxSum t)‖ ≤
      14*((H:ℝ)/Real.sqrt (R H)) + 3*((H:ℝ)/R H) +
      (H:ℝ)*(1+Real.log H)^2 * (16/Real.sqrt (R V)) := ReciprocalSums.Analysis.CorrelationEstimates.drift
end ReciprocalSums.Analysis.DyadicTails
