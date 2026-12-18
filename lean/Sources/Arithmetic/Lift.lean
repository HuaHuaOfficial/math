import AstraRoundCost

/-! Iteration of the marginal inequality. The function being tested may
depend on the entire convolved probability distribution. -/
open scoped BigOperators Classical
noncomputable section
namespace AstraMean.GP
open Law
variable {I : Type*} {G : Type} [AddCommGroup G]

def liftScore (J : Law I) (A : I → List (Law G)) :
    ℕ → (Law G → ℝ) → ℝ
  | 0,φ => total J A φ
  | k+1,φ => liftScore J A k (fun a => liftScore J A k (fun b => φ (a.convolve b)))

theorem lift_nonneg (J : Law I) (A : I → List (Law G)) (k : ℕ)
    {φ : Law G → ℝ} (hφ : ∀ a, 0 ≤ φ a) : 0 ≤ liftScore J A k φ := by
  induction k generalizing φ with
  | zero => exact total_nonneg J A hφ
  | succ k ih =>
    rw [liftScore]
    exact ih fun _ => ih fun _ => hφ _

theorem lift_mono (J : Law I) (A : I → List (Law G)) (k : ℕ)
    {φ ψ : Law G → ℝ} (h : ∀ a, φ a ≤ ψ a) :
    liftScore J A k φ ≤ liftScore J A k ψ := by
  induction k generalizing φ ψ with
  | zero => exact total_mono J A h
  | succ k ih =>
    conv_lhs => rw [liftScore]
    conv_rhs => rw [liftScore]
    exact ih fun _ => ih fun _ => h _

theorem lift_scale (J : Law I) (A : I → List (Law G)) (k : ℕ)
    (c : ℝ) (φ : Law G → ℝ) :
    liftScore J A k (fun a => c * φ a) = c * liftScore J A k φ := by
  induction k generalizing φ with
  | zero => exact total_scale J A c φ
  | succ k ih => simp_rw [liftScore,ih]

theorem lift_round (J : Law I) (s : ℕ) (A : I → List (Law G)) (hA : Size A s)
    (k : ℕ) (φ : Law G → ℝ) (hφ : ∀ v, 0 ≤ φ v) :
    liftScore (treeLaw J s) (roundList s A) k φ ≤
      scale s ^ (2^k) * liftScore J A (k+1) φ := by
  induction k generalizing φ with
  | zero =>
    rw [pow_zero,pow_one]
    exact round_total J s A hA φ hφ
  | succ k ih =>
    let K := treeLaw J s
    let B := roundList s A
    let c := scale s ^ (2^k)
    let F := fun a : Law G => liftScore K B k (fun b => φ (a.convolve b))
    let T := fun a : Law G => liftScore J A (k+1) (fun b => φ (a.convolve b))
    have hF (a) : 0 ≤ F a := lift_nonneg K B k (fun b => hφ _)
    have ht (a) : F a ≤ c * T a := ih (fun b => φ (a.convolve b)) (fun _ => hφ _)
    have hc : 0 ≤ c := pow_nonneg (scale_nonneg s) _
    conv_lhs => rw [liftScore]
    conv_rhs => rw [liftScore,pow_succ (2:ℕ),pow_mul,sq]
    change liftScore K B k F ≤ c*c * liftScore J A (k+1) T
    refine (ih F hF).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc
    exact (lift_mono J A (k+1) ht).trans (lift_scale J A (k+1) c T).le

end AstraMean.GP
#check AstraMean.GP.lift_round
#print axioms AstraMean.GP.lift_mono
#print axioms AstraMean.GP.lift_round
