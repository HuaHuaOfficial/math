import AstraEnergyBudget

/-! Homogeneous scaling of the residual after restriction to a subset of
pairs. The potentially tiny retained cardinality cancels exactly. -/
open Finset
open scoped Classical
noncomputable section
namespace AstraMean.GP
variable {P : ℕ} [NeZero P]

theorem finalDepth_pos (k : ℕ) {s : ℕ} (hs : 0 < s) : 0 < finalDepth k s := by
  cases k with
  | zero => exact hs
  | succ k =>
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    rw [finalDepth,depth]
    omega

theorem quadratic_scale {α β C D x : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hC : 0 ≤ C) (hx : 0 ≤ x) (hu : x ≤ 1) (hD : x*C ≤ D) {t : ℕ} (ht : 2 ≤ t) :
    x^t * (α + β*C^2) ≤ α + β*D^2 := by
  calc
    _ ≤ x^2 * (α + β*C^2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hx hu ht) (by positivity)
    _ = x^2 * α + β*(x*C)^2 := by ring
    _ ≤ _ := add_le_add (mul_le_of_le_one_left hα (pow_le_one₀ hx hu))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hx hC) hD 2) hβ)

def terminal (s H X k : ℕ) (C M : ℝ) (f : ZMod P → ℂ) :=
  recovery (finalSize k s) M f +
    M⁻¹ * (finalScale k s * slopeBudget P s H X k C)

def quadCoeff (P s H X k : ℕ) (M : ℝ) :=
  M⁻¹ * (finalScale k s * ((P:ℝ) *
    (zeroFactor s k * ((1/(2*H+1:ℝ))^2 * (2*X*(1+Real.log X)^16)))))

theorem terminal_split (s H X k : ℕ) (C M : ℝ) (f : ZMod P → ℂ) :
    terminal s H X k C M f =
      terminal s H X k 0 M f + quadCoeff P s H X k M * C^2 := by
  unfold terminal quadCoeff slopeBudget
  ring

theorem terminal_nonneg (s H X k : ℕ) (C : ℝ) {M : ℝ} (hM : 0 < M)
    (f : ZMod P → ℂ) : 0 ≤ terminal s H X k C M f := by
  have h1 := finalScale_nonneg k s
  have h2 := (factors_nonneg s k).2
  have h3 := gowers_nonneg (1+finalSize k s) f
  unfold terminal recovery slopeBudget
  positivity

theorem terminal_scale {s : ℕ} (hs : 0 < s) (H X k : ℕ) {C D x M : ℝ}
    (hM : 0 < M) (hC : 0 ≤ C) (hx : 0 ≤ x) (hu : x ≤ 1) (hD : x*C ≤ D)
    (f : ZMod P → ℂ) :
    x^(2^(finalDepth k s)) * terminal s H X k C M f ≤ terminal s H X k D M f := by
  have h1 := finalScale_nonneg k s
  have h2 := (factors_nonneg s k).2
  have h3 : 0 ≤ quadCoeff P s H X k M := by unfold quadCoeff; positivity
  rw [terminal_split s H X k C,terminal_split s H X k D]
  exact quadratic_scale (terminal_nonneg _ _ _ _ _ hM _) h3 hC hx hu hD
    (Nat.le_self_pow (finalDepth_pos k hs).ne' _)

end AstraMean.GP
#check AstraMean.GP.terminal_scale
#print AstraMean.GP.terminal
#print axioms AstraMean.GP.terminal_split
#print axioms AstraMean.GP.terminal_scale
