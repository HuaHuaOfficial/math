import DotsCrossHGerm
import DotsCMCuspDiff

/-! Recover a true projective parametrization from the germ, and
retain the nonvanishing information on the same analytic branch. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000

namespace DotsLift.CrossPrime.Triad.ComplexFrame
open UpperHalfPlane Filter Topology
open DotsCurve.Center.Receiver.CM.Return.Landing (Model chart qt_zero)
open DotsCurve.Center.Receiver.CM.QSeries (Allow qt)
open scoped Classical

variable {α β δ : ℚ} (D:ComplexFrame α β) {N : ℕ} {b : ℕ → ℤ} {M:Model}

def actual_disk (α β:ℚ) (hb:Allow N b) : Disk where
  f := Series.eichlerDisk (E α β) N b
  zero := Series.disk_zero _ _ _
  lead := Series.disk_lead _ hb
  analytic := fun {_} h => Series.disk_analytic _ hb h

theorem period_clear (hb : Allow N b) (hd : δ ≠ 0) :
    ∀ᶠ z : ℍ in atImInfty, arg α β N b ((δ:ℂ)/D.r) z ∉ D.L.lattice :=
  qt_zero.eventually (D.punctured (actual_disk α β hb) hd)

theorem param_at_infty (hN : 1<N) (hb : Allow N b) (hd : δ ≠ 0)
    (he:D.Match M N b δ) :
    D.Param M hN b ((δ:ℂ)/D.r) ∧
      (∀ᶠ z : ℍ in atImInfty, chart M N ↑z 2 ≠ 0) := by
  unfold Match at he
  have he' := D.period_clear hb hd
  refine ⟨?_,he.mono (fun _ hz => hz.1)⟩
  obtain ⟨A,hA⟩ := (atImInfty_mem _).mp (he.and he')
  obtain ⟨z,hz⟩ : ∃ z : ℍ, A < z.im := by
    have h : ∀ᶠ z : ℍ in atImInfty, A < z.im :=
      tendsto_comap.eventually (eventually_gt_atTop A)
    exact h.exists
  apply D.param_of_germ hN hb (z₀:=(z:ℂ)) z.im_pos (hA z hz.le).2
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos,
    (Complex.continuous_im.continuousAt (x:=(z:ℂ))).eventually (Ioi_mem_nhds hz)] with w hw ha
  exact (hA ⟨w,hw⟩ (le_of_lt (show A < w.im from ha))).1.2

end DotsLift.CrossPrime.Triad.ComplexFrame
#print axioms DotsLift.CrossPrime.Triad.ComplexFrame.period_clear
#print axioms DotsLift.CrossPrime.Triad.ComplexFrame.param_at_infty
