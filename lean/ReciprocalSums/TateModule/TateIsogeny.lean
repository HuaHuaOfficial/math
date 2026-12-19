import ReciprocalSums.TateModule.TateFour
import ReciprocalSums.LinearGroups.Inertia
import ReciprocalSums.TateModule.TateInvariants
import ReciprocalSums.TateModule.TateGalois
import ReciprocalSums.Arithmetic.IsoGeom

/-! The determinant modulo four is trivial on odd inertia on J.
    We compute it on E[4] and transport it by the actual isogeny. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.TateModule
open ReciprocalSums.EllipticCurves ReciprocalSums.Selmer ReciprocalSums.Shear ReciprocalSums.Frobenius
open scoped Classical
variable {K p : ℕ} {m ε : ℚ} {σ : GI} (s : Sample K ε m)

theorem E_axes : ∃ U : Axes (Geom m), U.P.point 1=axis0 s ∧ U.Q.point 1=axis1 s := by
  have f := sample_frame s
  obtain ⟨P,hP⟩ := construct f
  obtain ⟨Q,hQ⟩ := construct f.swap
  exact ⟨⟨P,Q,by rw [hP,hQ];exact f⟩,hP,hQ⟩

theorem isogeny_invariants (U : Axes (Geom m)) (σ : GI) :
    (matrix U (rho m) σ).det=(J_matrix s σ).det ∧
    (matrix U (rho m) σ).trace=(J_matrix s σ).trace := by
  have hm := s.gates.1.ne'
  have hl := s.gates.2.1.ne
  exact across_invariants U (J_axes s) (matrix_spec _ (rho m) σ)
    (matrix_spec _ (J_action m) σ)
    (f:=ReciprocalSums.IsogenyArithmetic.geo hm hl rfl) (g:=ReciprocalSums.IsogenyArithmetic.dual hm hl rfl)
    (ReciprocalSums.IsogenyArithmetic.dual_geo hm hl rfl) (ReciprocalSums.IsogenyArithmetic.geo_action hm hl rfl σ)

theorem inertia_det_four (hp : ¬p∣2) (hg : AtInertia p σ) :
    digits 2 (J_matrix s σ).det=1 := by
  obtain ⟨U,hP,hQ⟩ := E_axes s
  have hx := (U.P.step 1).trans hP
  have hy := (U.Q.step 1).trans hQ
  obtain ⟨ha,hb⟩ := inertia_halves s hp hg hx hy
  rw [←(isogeny_invariants s U σ).1]
  apply shear_digit U (matrix_spec U (rho m) σ)
  · rw [hQ]
    exact ha
  rw [hP]
  exact hb

end ReciprocalSums.TateModule
