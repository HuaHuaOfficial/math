import AstraBaseProfile
import AstraSymmetricDivisor

/-! An explicit arithmetic bound for the concatenation residual.
The first term counts the all-zero displacement. The second term comes
from a divisor fourth moment and the actual frequency of absolute slopes.
-/
open Finset
open scoped BigOperators Classical
noncomputable section
namespace AstraMean.GP
open Law
variable {I : Type*} {P : ℕ} [NeZero P]

theorem off_total (J : Law I) (D : I → List ℤ) {H X : ℕ}
    (hd : admissible H X D) (hP : 2*X < P) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ r : ℕ, 0 < r → freq J D r ≤ C * tau r) :
    energy (off (profile J (directions P H D) 0)) ≤
      (C/(2*H+1))^2 * (2*X*(1+Real.log X)^16) := by
  let u := profile J (directions P H D) 0
  let F := fun x => off u x ^ 2
  have hs : ∑ x, F x = ∑ n ∈ short X, F (n:ZMod P) := by
    rw [← sum_image (f := F) (int_inj_short hP)]
    symm
    refine sum_subset (subset_univ _) fun x _ hx => ?_
    have he : u x = 0 := base_support J D hd x hx
    simp [F,off,he]
  change ∑ x, F x ≤ _
  rw [hs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tau_short X) (sq_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  have h0 : 0 ≤ off u (n:ZMod P) := off_nonneg (profile_nonneg J (directions P H D) 0) _
  have h := pow_le_pow_left₀ h0 (off_pointwise J D hd hP hC hf n hn) 2
  rw [mul_pow,← pow_mul] at h
  exact h

def slopeBudget (P s H X k : ℕ) (C : ℝ) : ℝ :=
  (P:ℝ) * (((s:ℝ)/(2*H+1))^(2^k) +
    zeroFactor s k * ((C/(2*H+1))^2 * (2*X*(1+Real.log X)^16)))

theorem budget_le (J : Law I) (D : I → List ℤ) (k : ℕ) {H X s : ℕ}
    (hl : ∀ i, (D i).length = s) (hd : admissible H X D) (hP : 2*X < P)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ r : ℕ, 0 < r → freq J D r ≤ C * tau r) :
    budget J (directions P H D) k s ≤ slopeBudget P s H X k C := by
  rw [budget,slopeBudget,ZMod.card,base_zero J D hl hd hP]
  refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by positivity)
  exact mul_le_mul_of_nonneg_left (off_total J D hd hP hC hf) (factors_nonneg s k).2

theorem slopes_to_gowers (J : Law I) (D : I → List ℤ) (k : ℕ) {H X s : ℕ}
    (hl : ∀ i, (D i).length = s) (hd : admissible H X D) (hP : 2*X < P)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ r : ℕ, 0 < r → freq J D r ≤ C * tau r)
    {M : ℝ} (hM : 0 < M) (f : ZMod P → ℂ) (h1 : OneBound f) :
    (J.avg (fun i => mixed (short H) 1 ((D i).map (dir P)) f))^(2^(finalDepth k s)) ≤
      recovery (finalSize k s) M f +
        M⁻¹ * (finalScale k s * slopeBudget P s H X k C) := by
  have h := mixed_budget (short H) (short_nonempty H) J k s (fun i => (D i).map (dir P))
    (fun i => by simp [hl]) hM f h1
  refine h.trans ?_
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (finalScale_nonneg _ _)
  simp only [List.map_map]
  exact budget_le J D k hl hd hP hC hf

end AstraMean.GP
#check AstraMean.GP.slopes_to_gowers
#print AstraMean.GP.slopeBudget
#print axioms AstraMean.GP.off_total
#print axioms AstraMean.GP.slopes_to_gowers
