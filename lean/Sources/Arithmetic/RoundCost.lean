import AstraRound
import AstraCost

/-! Expected total marginal score after a complete round. -/
open scoped BigOperators Classical
noncomputable section
namespace AstraMean.GP
open Law
variable {I : Type*} {G : Type} [AddCommGroup G]

def scale : ℕ → ℝ
  | 0 => 1
  | s+1 => scale s * (1+scale s)

theorem scale_nonneg (s : ℕ) : 0 ≤ scale s := by
  induction s with
  | zero => simp [scale]
  | succ s ih => rw [scale]; positivity

theorem cost_split (J : Law I) (s : ℕ) (A B : I → List (Law G)) (φ : Law G → ℝ) :
    (treeLaw J s).avg (fun x =>
      total J (fun j => B j ++ expand s (rest A) (joined A B j) x) φ) =
      total J B φ +
      J.avg (fun j => total (treeLaw J s) (expand s (rest A) (joined A B j)) φ) := by
  simp_rw [total_append,avg_add,avg_const]
  unfold total
  rw [Law.swap (treeLaw J s) J]

theorem expand_total (J : Law I) (s : ℕ) (A B : I → List (Law G))
    (hA : Size A s) (φ : Law G → ℝ) (hφ : ∀ v, 0 ≤ φ v) :
    total (treeLaw J s) (expand s A B) φ ≤
      scale s * (pairTotal J A φ + total J B φ) := by
  induction s generalizing A B with
  | zero =>
    have hp : 0 ≤ pairTotal J A φ :=
      total_nonneg J A fun _ => total_nonneg J A fun _ => hφ _
    rw [scale,one_mul]
    exact le_add_of_nonneg_left hp
  | succ s ih =>
    let K := treeLaw J s
    let D := fun x j => B j ++ expand s (rest A) (joined A B j) x
    have h0 := scale_nonneg s
    have hp := pair_split J A hA φ hφ
    have hh : 0 ≤ headTotal J A φ := J.nonneg fun _ => J.nonneg fun _ => hφ _

    have h1 : J.avg (fun j => total K (expand s (rest A) (joined A B j)) φ) ≤
        scale s * (pairTotal J A φ + total J B φ) := by
      refine (J.mono (fun j => ih (rest A) (joined A B j) hA.rest)).trans ?_
      rw [avg_scale,avg_add,avg_const,total_joined]
      exact mul_le_mul_of_nonneg_left (by linarith) h0
    have h2 : K.avg (fun x => total J (D x) φ) ≤
        total J B φ + scale s * (pairTotal J A φ + total J B φ) := by
      rw [show K.avg (fun x => total J (D x) φ) = _ from cost_split J s A B φ]
      exact add_le_add_right h1 _
    rw [total,tree_avg,scale,mul_assoc]
    change K.avg (fun x => total K (expand s (rest A) (D x)) φ) ≤ _
    refine (K.mono (fun x => ih (rest A) (D x) hA.rest)).trans ?_
    rw [avg_scale,avg_add,avg_const]
    exact mul_le_mul_of_nonneg_left (by linarith) h0

theorem round_total (J : Law I) (s : ℕ) (A : I → List (Law G))
    (hA : Size A s) (φ : Law G → ℝ) (hφ : ∀ v, 0 ≤ φ v) :
    total (treeLaw J s) (roundList s A) φ ≤ scale s * pairTotal J A φ := by
  have hz : total J (fun _ => []) φ = 0 := by simp [total,cost]
  simpa only [roundList,hz,add_zero] using expand_total J s A (fun _ => []) hA φ hφ

end AstraMean.GP
#check AstraMean.GP.round_total
#print axioms AstraMean.GP.expand_total
#print axioms AstraMean.GP.round_total
