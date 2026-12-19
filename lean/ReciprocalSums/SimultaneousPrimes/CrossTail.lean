import ReciprocalSums.Diophantine.Cancel
import ReciprocalSums.LocalEstimates.Final

/-! Positive-order high tails at arbitrary order, not just the two
orders selected by the older four-direction application. -/
open ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer ReciprocalSums.Analysis.BilinearSums ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.Analysis.VerticalCharacters Finset Filter ReciprocalSums.MeanValues.Lattice
open scoped Classical TensorProduct BigOperators
noncomputable section
namespace ReciprocalSums.CrossKai
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 4400

theorem native_route (r : ℕ) (hr : 1 ≤ r) : ReciprocalSums.Analysis.InverseTheorem.Route r := by
  obtain ⟨C,-,hi⟩ := ReciprocalSums.Analysis.BilinearSums.inverse_exists r hr
  apply ReciprocalSums.Analysis.InverseTheorem.toRoute
  apply ReciprocalSums.Analysis.InverseTheorem.band_route hi
  apply ReciprocalSums.Analysis.BilinearSums.to_band (ReciprocalSums.Analysis.BilinearSums.native_bounded r)
  intro A
  filter_upwards [ReciprocalSums.LocalEstimates.Release.native_at ReciprocalSums.Diophantine.Cmd.cancel r A C hr] with H h
  intro g hg
  refine ⟨0,Fin.elim0,by rw [Fin.sum_univ_zero]; exact Real.sqrt_nonneg _,?_⟩
  have hz : approxSum (H:=H) (J:=0) Fin.elim0 = 0 := by funext n; exact Fin.sum_univ_zero _
  rw [hz,sub_zero]
  exact h g hg

theorem every_tail (D r A : ℕ) (hD : 1 ≤ D) (hr : 1 ≤ r) :
    ∀ᶠ X : ℕ in atTop, ReciprocalSums.PrimesInNumberFields.tail D X r ≤ 1/(Real.log X)^A :=
  ReciprocalSums.Analysis.InverseTheorem.profile hD (native_route r hr) A

theorem tests (D b q P : ℕ) (hD : 1 ≤ D) :
    ∀ᶠ X : ℕ in atTop,
     ReciprocalSums.PrimesInNumberFields.tail D X (1+(b+1)+1) ≤ 1/(Real.log X)^(ReciprocalSums.PrimesInNumberFields.budget P+1) ∧
     ReciprocalSums.PrimesInNumberFields.tail D X (responseIndex b q + 1) ≤ 1/(Real.log X)^(ReciprocalSums.PrimesInNumberFields.budget P+1) :=
  (every_tail D (1+(b+1)+1) (ReciprocalSums.PrimesInNumberFields.budget P+1) hD (by omega)).and
    (every_tail D (responseIndex b q+1) (ReciprocalSums.PrimesInNumberFields.budget P+1) hD (by omega))

end ReciprocalSums.CrossKai
