import AstraThetaBound
import AstraProfileDilation

/-! Uniform transfer at every fixed divisor of the common box parameter.
The two true high-cutoff prime moments remain explicit. -/
open Finset Filter AstraMean.Lattice
noncomputable section
namespace AstraCramer

theorem theta_transfer {D : ℕ} (hD : 0 < D) (r A B : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ w : ℕ, lower (A+2) X ≤ w → w ≤ lower B X →
      profileMoment D X r (residual theta (upper (2*D*X))) ≤ 1/(Real.log X)^(A+1) →
      profileMoment D X r (residual theta w) ≤ 1/(Real.log X)^A := by
  filter_upwards [profile_transfer hD r A,lower_le_upper B] with X h hQ
  intro w hw hb
  have he : X ≤ 2*D*X := Nat.le_mul_of_pos_left _ (by positivity)
  exact h theta w _ hw (hb.trans (hQ _ he)) le_rfl

theorem theta_dilate_transfer (D r A B : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ t d : ℕ, 0 < t → 0 < d → t*d = D →
      ∀ w : ℕ, lower (A+2) X ≤ w → w ≤ lower B X →
      profileMoment d X r (residual theta (upper (2*d*X))) ≤ 1/(Real.log X)^(A+1) →
      profileMoment D X r (dilate t (residual theta w)) ≤ 1/(Real.log X)^A := by
  have he : ∀ᶠ X : ℕ in atTop, ∀ d ∈ Icc 1 D, ∀ w : ℕ,
      lower (A+2) X ≤ w → w ≤ lower B X →
      profileMoment d X r (residual theta (upper (2*d*X))) ≤ 1/(Real.log X)^(A+1) →
      profileMoment d X r (residual theta w) ≤ 1/(Real.log X)^A :=
    (eventually_all_finset _).mpr fun d hd => theta_transfer (mem_Icc.mp hd).1 r A B
  filter_upwards [he] with X h
  intro t d ht hd hD w hw hb hf
  have hle : d ≤ D := (Nat.le_mul_of_pos_left _ ht).trans_eq hD
  rw [← hD,profile_dilate ht]
  exact h d (mem_Icc.mpr ⟨hd,hle⟩) w hw hb hf

end AstraCramer
#check AstraCramer.theta_dilate_transfer
#print axioms AstraCramer.theta_transfer
#print axioms AstraCramer.theta_dilate_transfer
