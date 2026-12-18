import DotsCancel
import RedFinal31

/-! Positive-order high tails at arbitrary order, not just the two
orders selected by the older four-direction application. -/
open CP21 CP21Port CP23 CP24 CP30 Finset Filter AstraMean.Lattice
open scoped Classical TensorProduct BigOperators
noncomputable section
namespace DotsLift.CrossKai
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 4400

theorem native_route (r : ℕ) (hr : 1 ≤ r) : CP21.Route r := by
  obtain ⟨C,-,hi⟩ := CP23.inverse_exists r hr
  apply CP21.toRoute
  apply CP21.band_route hi
  apply CP23.to_band (CP23.native_bounded r)
  intro A
  filter_upwards [Red31.Release.native_at DotsCmd.cancel r A C hr] with H h
  intro g hg
  refine ⟨0,Fin.elim0,by rw [Fin.sum_univ_zero]; exact Real.sqrt_nonneg _,?_⟩
  have hz : approxSum (H:=H) (J:=0) Fin.elim0 = 0 := by funext n; exact Fin.sum_univ_zero _
  rw [hz,sub_zero]
  exact h g hg

theorem every_tail (D r A : ℕ) (hD : 1 ≤ D) (hr : 1 ≤ r) :
    ∀ᶠ X : ℕ in atTop, DotsKai.tail D X r ≤ 1/(Real.log X)^A :=
  CP21.profile hD (native_route r hr) A

theorem tests (D b q P : ℕ) (hD : 1 ≤ D) :
    ∀ᶠ X : ℕ in atTop,
     DotsKai.tail D X (1+(b+1)+1) ≤ 1/(Real.log X)^(DotsKai.budget P+1) ∧
     DotsKai.tail D X (responseIndex b q + 1) ≤ 1/(Real.log X)^(DotsKai.budget P+1) :=
  (every_tail D (1+(b+1)+1) (DotsKai.budget P+1) hD (by omega)).and
    (every_tail D (responseIndex b q+1) (DotsKai.budget P+1) hD (by omega))

#print axioms native_route
#print axioms every_tail
#print axioms tests
end DotsLift.CrossKai
