import AstraCramerInterval

/-! Arbitrary fixed logarithmic saving for the true Cramér difference.
The bound is uniform over all intermediate cutoffs, including their
rounding to integers. -/
open Filter AstraMean.Lattice
noncomputable section
namespace AstraCramer

variable {D : ℕ}

theorem lower_nontrivial (n B : ℕ) (hb : 1 ≤ B) :
    ∀ᶠ X : ℕ in atTop, n ≤ lower B X := by
  filter_upwards [lower_majorizes 0 (n:ℝ)] with X h
  simpa only [pow_zero,mul_one,Nat.cast_le] using h B hb

theorem profile_saving (hD : 0 < D) (r A : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ w Q : ℕ, lower (A+1) X ≤ w → w ≤ Q → Q ≤ upper (2*D*X) →
      profileMoment D X r (positive (diff Q w)) ≤ 1/(Real.log X)^A := by
  filter_upwards [profile_cutoff hD r,lower_nontrivial (2*2^(r+1)) (A+1) (by omega),
    lower_majorizes A (profileConst D r),log_tends.eventually (eventually_ge_atTop 1)]
    with X h h1 hc hl
  intro w Q hw hq hQ
  have hv := h1.trans hw
  have hp : 0 < w := lt_of_lt_of_le (by positivity) hv
  have hp' : 0 < (w:ℝ) := by positivity
  have hL : 0 < (Real.log X)^A := pow_pos (by linarith) _
  refine ((le_div_iff₀ hp').mpr (h w Q hv hq hQ)).trans ?_
  rw [div_le_div_iff₀ hp' hL,one_mul]
  exact (hc (A+1) le_rfl).trans (Nat.cast_le.mpr hw)

theorem actual_cutoff (hD : 0 < D) (r A B : ℕ) (hB : A+1 ≤ B) :
    ∀ᶠ X : ℕ in atTop, profileMoment D X r
      (positive (diff (upper (2*D*X)) (lower B X))) ≤ 1/(Real.log X)^A := by
  filter_upwards [profile_saving hD r A,lower_le_upper B,
    log_tends.eventually (eventually_ge_atTop 1)] with X h hQ hl
  exact h _ _ (Nat.floor_mono (pow_le_pow_right₀ hl hB))
    (hQ _ (Nat.le_mul_of_pos_left _ (by positivity))) le_rfl

end AstraCramer
#check AstraCramer.profile_saving
#check AstraCramer.actual_cutoff
#print axioms AstraCramer.lower_nontrivial
#print axioms AstraCramer.profile_saving
#print axioms AstraCramer.actual_cutoff
