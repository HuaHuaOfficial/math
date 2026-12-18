import AstraUniformTypeI

/-! Recover bounds on unnormalized sums from the proved high powers.
The recovery operation is total and takes a real nonnegative root. -/
open Finset
open scoped Classical
noncomputable section
namespace AstraMean.Lattice
open GP

def rootBound (n : ℕ) (Y : ℝ) := |Y| ^ (n:ℝ)⁻¹

theorem rootBound_nonneg (n : ℕ) (Y : ℝ) : 0 ≤ rootBound n Y :=
  Real.rpow_nonneg (abs_nonneg _) _

theorem norm_of_power {n : ℕ} {Y U : ℝ} {z : ℂ} (hn : 0 < n) (hu : 0 < U)
    (h : (‖z‖ / U)^n ≤ Y) : ‖z‖ ≤ U * rootBound n Y := by
  have he := Real.rpow_le_rpow (pow_nonneg (div_nonneg (norm_nonneg z) hu.le) n)
    (h.trans (le_abs_self _)) (show 0 ≤ (n:ℝ)⁻¹ by positivity)
  rw [Real.pow_rpow_inv_natCast (by positivity) hn.ne'] at he
  rw [mul_comm]
  exact (div_le_iff₀ hu).mp he

def typeIResponse (D X b m : ℕ) (f : ℤ → ℂ) :=
  rootBound (2^(2*(b+1)+2))
    ((smallConstant (b+1) * 2^smallPower (b+1)) *
      (Real.log X)^(m*smallPower (b+1)) * profileMoment D X (1+(b+1)) f +
      smallError (b+1) / (Real.log X)^m)

def typeIIResponse (D X b m k L : ℕ) (f : ℤ → ℂ) :=
  rootBound (2^typeIIdepth b k)
    ((savingConstant b k L * 2^savingPower b k) * (Real.log X)^(m*savingPower b k) *
      profileMoment D X (1+finalSize k (2*b+1)) f +
      lossConstant b k L 1 / (Real.log X)^m)

theorem volumeConstant_pos {R : Type} [CommRing R] [IsDedekindDomain R]
    [Ring.HasFiniteQuotients R] (e : ZBasis R) (D : ℕ) : 0 < volumeConstant e D := by
  have h1 : 0 < (parts e).card := card_pos.mpr (parts_nonempty e)
  have h2 : 0 < comparison e D := Nat.mul_pos (directionBound_pos e D) (Nat.succ_pos _)
  unfold volumeConstant
  positivity

end AstraMean.Lattice
#check AstraMean.Lattice.norm_of_power
#print AstraMean.Lattice.typeIResponse
#print AstraMean.Lattice.typeIIResponse
#print axioms AstraMean.Lattice.norm_of_power
#print axioms AstraMean.Lattice.volumeConstant_pos
