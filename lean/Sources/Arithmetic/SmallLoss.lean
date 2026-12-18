import AstraGapProjection
import AstraGapError

/-! Explicit cost of the Type I estimate on a polylogarithmic modulus. -/
noncomputable section
namespace AstraMean.GP
variable {n Z k : ℕ} {p : ℤ × ℤ}

theorem Gap.small_project (_g : Gap Z n Z k) (hp : 0 < height p) {m : ℕ}
    (hm : 0 < m) :
    projectionCost (modulus Z n) p m ≤ 32*(Z:ℝ)*n/m := by
  have h1 : 1 ≤ (height p:ℝ) := by exact_mod_cast (show 1 ≤ height p from hp)
  have h2 : (content p:ℝ)+1 ≤ 2*height p := by
    have h : (content p:ℝ) ≤ height p := by exact_mod_cast content_le_height p
    linarith
  unfold projectionCost modulus
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2
    (by positivity)) (by positivity)).trans ?_
  exact le_of_eq (by ring)

theorem Gap.small_pair (g : Gap Z n Z k) (hp : 0 < height p) :
    (projectionCost (modulus Z n) p n *
      projectionCost (modulus Z n) p (innerWidth n Z))^2 ≤ projectionConstant 1 * (Z:ℝ)^6 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast g.npos
  have hm : 0 < innerWidth n Z := g.pos.trans_le g.width.1
  have hu : (n:ℝ) ≤ 2*(Z:ℝ)*innerWidth n Z := by exact_mod_cast g.mlo
  have h1 := g.small_project hp g.npos
  rw [mul_div_cancel_right₀ _ hn.ne'] at h1
  have h2 : projectionCost (modulus Z n) p (innerWidth n Z) ≤ 64*(Z:ℝ)^2 := by
    refine (g.small_project hp hm).trans ?_
    rw [div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (by ring)
  refine (pow_le_pow_left₀ (by unfold projectionCost; positivity)
    (mul_le_mul h1 h2 (by unfold projectionCost; positivity) (by positivity)) 2).trans ?_
  unfold projectionConstant
  push_cast
  exact le_of_eq (by ring)

theorem Gap.small_shift (g : Gap Z n Z k) :
    (modulus Z n:ℝ)/(2*stepWidth Z n Z+1) ≤ 32*(Z:ℝ)^3 := by
  have h : (n:ℝ) ≤ 2*((Z:ℝ)*Z)*stepWidth Z n Z := by exact_mod_cast g.Hlo
  unfold modulus
  push_cast
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ 16*(Z:ℝ)*(2*((Z:ℝ)*Z)*stepWidth Z n Z) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = 32*(Z:ℝ)^3 * stepWidth Z n Z := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) (stepWidth Z n Z)]) (by positivity)

def smallPower (s : ℕ) := 6*(2^s)+3*(2*(2^s-1))
def smallConstant (s : ℕ) := projectionConstant 1 ^ (2^s) * (32:ℝ)^(2*(2^s-1))
def smallError (s : ℕ) := (2:ℝ)^s * (16 + 32*((2:ℝ)^s-1))

theorem Gap.small_loss (g : Gap Z n Z k) (hp : 0 < height p) (s : ℕ) :
    smallLoss (modulus Z n) p n (innerWidth n Z) (stepWidth Z n Z) s ≤
      smallConstant s * (Z:ℝ)^smallPower s := by
  unfold smallLoss
  refine (mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) (g.small_pair hp) _)
    (pow_le_pow_left₀ (by positivity) g.small_shift _) (by positivity)
    (by unfold projectionConstant; positivity)).trans ?_
  unfold smallPower smallConstant
  rw [mul_pow,mul_pow (32:ℝ),← pow_mul,← pow_mul,pow_add]
  exact le_of_eq (by ring)

end AstraMean.GP
#check AstraMean.GP.Gap.small_loss
#print axioms AstraMean.GP.Gap.small_project
#print axioms AstraMean.GP.Gap.small_pair
#print axioms AstraMean.GP.Gap.small_shift
#print axioms AstraMean.GP.Gap.small_loss
