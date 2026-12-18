import AstraCubeTriangle
import AstraCramerSaving

/-! Addition of two real inputs to the bilinear profile, with its exact
positive half-line convention. -/
open Filter AstraMean.Cube AstraMean.Lattice
noncomputable section
namespace AstraCramer

def residual (f : ℤ → ℝ) (w : ℕ) : ℤ → ℂ := positive (fun n => f n - model w n)

theorem restrict_add (H : ℕ) (f g : ℤ → ℝ) :
    AstraMean.Cube.restrict H (f+g) =
      AstraMean.Cube.restrict H f + AstraMean.Cube.restrict H g := by
  funext x
  simp only [AstraMean.Cube.restrict,Pi.add_apply]
  split <;> simp

theorem profile_add (D X r : ℕ) (f g : ℤ → ℝ) :
    profileMoment D X r (positive (f+g)) ≤ triangle r *
      (profileMoment D X r (positive f) + profileMoment D X r (positive g)) := by
  unfold profileMoment
  rw [positive_clip,positive_clip,positive_clip,restrict_add,← add_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (integer_add r (restrict_confined le_rfl _) (restrict_confined le_rfl _)) (by positivity)

theorem residual_shift (D X r Q w : ℕ) (f : ℤ → ℝ) :
    profileMoment D X r (residual f w) ≤ triangle r *
      (profileMoment D X r (residual f Q) + profileMoment D X r (positive (diff Q w))) := by
  have h : (fun n => f n - model w n) = (fun n => f n - model Q n) + diff Q w := by
    funext n
    simp only [Pi.add_apply,diff]
    ring
  unfold residual
  rw [h]
  exact profile_add ..

theorem profile_transfer {D : ℕ} (hD : 0 < D) (r A : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ f : ℤ → ℝ, ∀ w Q : ℕ,
      lower (A+1+1) X ≤ w → w ≤ Q → Q ≤ upper (2*D*X) →
      profileMoment D X r (residual f Q) ≤ 1/(Real.log X)^(A+1) →
      profileMoment D X r (residual f w) ≤ 1/(Real.log X)^A := by
  filter_upwards [profile_saving hD r (A+1),
    log_tends.eventually (eventually_ge_atTop (2*triangle r))] with X h hl
  intro f w Q hw hq hQ hf
  have hp := triangle_pos r
  have h0 : 0 < Real.log X := by linarith
  refine (residual_shift D X r Q w f).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add hf (h _ _ hw hq hQ)) hp.le).trans ?_
  rw [pow_succ,← add_div,← mul_div_assoc]
  calc
    _ = (2*triangle r / Real.log X)/(Real.log X)^A := by ring
    _ ≤ _ := div_le_div_of_nonneg_right ((div_le_one h0).mpr hl) (by positivity)

end AstraCramer
#check AstraCramer.profile_add
#check AstraCramer.profile_transfer
#print axioms AstraCramer.profile_add
#print axioms AstraCramer.residual_shift
#print axioms AstraCramer.profile_transfer
