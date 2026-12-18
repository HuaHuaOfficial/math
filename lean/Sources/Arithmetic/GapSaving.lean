import AstraGapBudget
import AstraGapError
import AstraGapProjection

/-! Quantitative absorption of projection, shift and collision losses.
For fixed geometry, a logarithmic saving parameter costs only a fixed
power in the ordinary Gowers estimate. -/
noncomputable section
namespace AstraMean.GP

theorem collision_cancel (e : ℕ) {Z : ℝ} (hz : 0 < Z) (C F D : ℝ) :
    (C*Z^6)^e * ((Z^(6*e+20))⁻¹ * (F*(D*Z^19))) =
      C^e * (F*D) / Z := by
  rw [mul_pow,← pow_mul,pow_add Z (6*e) 20]
  field_simp

theorem saving_algebra (e u : ℕ) {Z P C F D B E W G : ℝ}
    (hz : 0 < Z) (hp : 0 ≤ P) (hpc : P ≤ C*Z^6)
    (hf : 0 ≤ F) (hb : 0 ≤ B) (hbd : B ≤ D*Z^19)
    (hw : E ≤ W/Z) (hg : 0 ≤ G) :
    P^e * ((Z^(6*e+20))^u * G + (Z^(6*e+20))⁻¹ * (F*B)) + e*E ≤
      C^e * Z^(6*e+(6*e+20)*u)*G + (C^e * (F*D) + e*W) / Z := by
  have h1 := pow_le_pow_left₀ hp hpc e
  have hc := hp.trans hpc
  have h2 := mul_le_mul_of_nonneg_left hbd hf
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (Z^(6*e+20))⁻¹ by positivity)
  rw [mul_add,add_div (C^e * (F*D)) ((e:ℝ)*W),← add_assoc (_*_*G)]
  apply add_le_add
  · apply add_le_add
    · refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
      rw [mul_pow,← pow_mul,← pow_mul,pow_add Z (6*e) ((6*e+20)*u)]
      ring
    · exact (mul_le_mul h1 h3 (by positivity) (pow_nonneg hc _)).trans_eq
        (collision_cancel e hz C F D)
  · rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hw (by positivity)

theorem slope_nonneg (P s H X k : ℕ) (C : ℝ) : 0 ≤ slopeBudget P s H X k C := by
  have h := (factors_nonneg s k).2
  unfold slopeBudget
  positivity

def costPower (b k : ℕ) := 2^finalDepth k (2*b+1)
def normPower (b k : ℕ) := 2*(2^finalSize k (2*b+1)-1)
def thresholdPower (b k : ℕ) := 6*costPower b k+20
def savingPower (b k : ℕ) := 6*costPower b k+thresholdPower b k*normPower b k
def savingConstant (b k L : ℕ) := projectionConstant L ^ (costPower b k)
def lossConstant (b k L d : ℕ) := savingConstant b k L *
  (finalScale k (2*b+1) * slopeConstant (2*b+1) L d k) +
  (costPower b k:ℝ)*errorConstant b L

variable {J n Z k : ℕ} [NeZero (modulus J n)]

theorem Gap.saved (g : Gap J n Z k) (b L d : ℕ) (f : ZMod (modulus J n) → ℂ) :
    typeIICost n (innerWidth n Z) (stepWidth J n Z) J Z L d b k (ambient J)
        ((Z:ℝ)^thresholdPower b k) f ≤
      savingConstant b k L * (Z:ℝ)^savingPower b k * gowers (1+finalSize k (2*b+1)) f +
        lossConstant b k L d / Z := by
  have hz : 0 < (Z:ℝ) := by exact_mod_cast g.pos
  have h := saving_algebra (costPower b k) (normPower b k) hz (sq_nonneg _)
    (g.pair_bound L) (finalScale_nonneg k (2*b+1))
    (slope_nonneg _ _ _ _ _ _) (g.slope_bound (2*b+1) L d)
    (g.error_bound b L) (gowers_nonneg (1+finalSize k (2*b+1)) f)
  have he : (costPower b k:ℝ) = (2:ℝ)^finalDepth k (2*b+1) := by
    unfold costPower
    simp
  rw [he] at h
  unfold lossConstant
  rw [he]
  exact h

end AstraMean.GP
#check AstraMean.GP.Gap.saved
#print AstraMean.GP.savingPower
#print AstraMean.GP.lossConstant
#print axioms AstraMean.GP.saving_algebra
#print axioms AstraMean.GP.Gap.saved
