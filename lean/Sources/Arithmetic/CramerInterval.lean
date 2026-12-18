import AstraCramerCost
import AstraCramerScale
import AstraCubePhysical

/-! Unconditional Cramér cutoff comparison for the actual integer Gowers
sum, simultaneously for every pair of integer cutoffs below the full scale. -/
open Filter AstraMean.Lattice
noncomputable section
namespace AstraCramer

def profileConst (D r : ℕ) :=
  cubeConst (r+1) (2^(r+1)) * ((2*D:ℕ):ℝ)^(r+2)

theorem integer_cutoff (r : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ H : ℕ, X ≤ H → ∀ w Q : ℕ, 2*2^(r+1) ≤ w → w ≤ Q → Q ≤ upper H →
      integerMoment H r (clip H (positive (diff Q w))) * w ≤
        cubeConst (r+1) (2^(r+1)) * (H:ℝ)^(r+2) := by
  filter_upwards [large_width (budget (r+1) (2^(r+1))),
    large_width (3*((2^(r+1):ℕ):ℝ)+1),eventually_ge_atTop 1] with X h1 h2 hx
  intro H hH w Q hw hq hQ
  have hp : 0 < H := hx.trans hH
  have hw0 : 0 < w := lt_of_lt_of_le (by positivity) hw
  have hu : (Q:ℝ) ≤ Real.exp (width H) := (Nat.cast_le.mpr hQ).trans (upper_le H)
  have he := (width_exact hp).le
  have hd := modulus_window (h1 H hH) hu he
  exact (mul_le_mul_of_nonneg_right
    (integer_diff r (order (width H)) hw hq hd) (Nat.cast_nonneg w)).trans
    (finite_scaled (h1 H hH) (h2 H hH) hu he hw0 hq)

theorem profile_cutoff {D : ℕ} (hD : 0 < D) (r : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ w Q : ℕ, 2*2^(r+1) ≤ w → w ≤ Q → Q ≤ upper (2*D*X) →
      profileMoment D X r (positive (diff Q w)) * w ≤ profileConst D r := by
  filter_upwards [integer_cutoff r,eventually_ge_atTop 1] with X hi hx
  intro w Q hw hq hQ
  have hH : X ≤ 2*D*X := Nat.le_mul_of_pos_left _ (by positivity)
  have hb := hi _ hH w Q hw hq hQ
  rw [profileMoment,div_mul_eq_mul_div,div_le_iff₀ (by positivity),profileConst]
  rw [Nat.cast_mul (2*D) X,mul_pow,← mul_assoc] at hb
  exact hb

end AstraCramer
#check AstraCramer.integer_cutoff
#check AstraCramer.profile_cutoff
#print axioms AstraCramer.integer_cutoff
#print axioms AstraCramer.profile_cutoff
