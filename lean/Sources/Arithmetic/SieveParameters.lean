import AstraRootSaving

/-! The choices of the polylogarithmic thresholds and the two moment
exponents. The Gowers orders do not depend on the requested precision. -/
open Filter
noncomputable section
namespace AstraMean.Lattice
open GP

def largeExponent (b k A : ℕ) := (A+4+1) * 2^typeIIdepth b k + 2

def rowExponent (b m A : ℕ) := (A+(4*m+1)+1) * 2^(2*(b+1)+2) + 2*m + 2

def momentExponent (b k m s : ℕ) :=
  max (s*smallPower (b+1)+s) (m*savingPower b k+m)

theorem parameter_norm {m s : ℕ} (C : ℕ) (hs : 2*m+1 ≤ s) :
    ∀ᶠ X : ℕ in atTop, C*(2*parameter m X)^2 ≤ parameter s X := by
  filter_upwards [log_eventually 1,log_eventually (16*(C:ℝ))] with X h1 hC
  have h0 := zero_lt_one.trans_le h1
  have hp : 2*(parameter m X:ℝ) ≤ 4*(Real.log X)^m := by
    linarith [parameter_upper h1 m]
  have he : (C:ℝ)*(2*(parameter m X:ℝ))^2 ≤ (parameter s X:ℝ) := by
    calc
      _ ≤ (C:ℝ)*(4*(Real.log X)^m)^2 := by gcongr
      _ = 16*(C:ℝ) * (Real.log X)^(2*m) := by rw [mul_comm 2 m,pow_mul]; ring
      _ ≤ Real.log X * (Real.log X)^(2*m) := mul_le_mul_of_nonneg_right hC (by positivity)
      _ = (Real.log X)^(2*m+1) := (pow_succ' _ _).symm
      _ ≤ _ := (pow_le_pow_right₀ h1 hs).trans (parameter_lower s X)
  exact_mod_cast he

def lowerCut (m X : ℕ) := (2*parameter m X)^2

theorem lowerCut_small (m q : ℕ) :
    ∀ᶠ X : ℕ in atTop, 1 < lowerCut m X ∧ (2*lowerCut m X)^q ≤ X := by
  filter_upwards [log_eventually 1,parameter_pow_small m (3*q)] with X h1 hq
  have hp := parameter_pos h1 m
  have hu : 1 < lowerCut m X := one_lt_pow₀ (by omega) (by decide : 2 ≠ 0)
  refine ⟨hu,le_trans ?_ hq⟩
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  rw [show 3 = 2+1 by rfl,pow_succ']
  exact Nat.mul_le_mul_right _ (by omega)

end AstraMean.Lattice
#check AstraMean.Lattice.parameter_norm
#check AstraMean.Lattice.lowerCut_small
#print axioms AstraMean.Lattice.parameter_norm
#print axioms AstraMean.Lattice.lowerCut_small
