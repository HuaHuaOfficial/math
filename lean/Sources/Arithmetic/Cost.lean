import AstraTree

/-!
Marginal estimates for the independent-copy construction. Scores can be
any nonnegative functions of a finite law, including collision counts.
-/
open Finset
open scoped BigOperators Classical
noncomputable section
namespace AstraMean

namespace Law
variable {I : Type*}
theorem avg_add (J : Law I) (f g : I → ℝ) :
    J.avg (fun i => f i + g i) = J.avg f + J.avg g := expect_add_distrib _ _ _

theorem avg_scale (J : Law I) (f : I → ℝ) (c : ℝ) :
    J.avg (fun i => c * f i) = c * J.avg f := (Finset.mul_expect _ _ _).symm

end Law
namespace GP
open Law

variable {I X : Type*} {G : Type}

def cost (φ : X → ℝ) (L : List X) : ℝ := (L.map φ).sum

theorem cost_nonneg {φ : X → ℝ} (h : ∀ x, 0 ≤ φ x) (L : List X) : 0 ≤ cost φ L := by
  induction L with
  | nil => simp [cost]
  | cons x L ih =>
    change 0 ≤ φ x + cost φ L
    exact add_nonneg (h x) ih

theorem cost_mono {φ ψ : X → ℝ} (h : ∀ x, φ x ≤ ψ x) (L : List X) :
    cost φ L ≤ cost ψ L := by
  induction L with
  | nil => exact le_rfl
  | cons x L ih => exact add_le_add (h x) ih

theorem cost_scale (c : ℝ) (φ : X → ℝ) (L : List X) :
    cost (fun x => c * φ x) L = c * cost φ L := by
  induction L with
  | nil => simp [cost]
  | cons x L ih =>
    change c * φ x + cost _ L = c * (φ x + cost φ L)
    rw [ih,mul_add]

theorem cost_avg (J : Law I) (F : I → X → ℝ) (L : List X) :
    cost (fun x => J.avg fun i => F i x) L = J.avg (fun i => cost (F i) L) := by
  induction L with
  | nil => simp [cost]
  | cons x L ih =>
    change J.avg (fun i => F i x) + cost _ L =
      J.avg (fun i => F i x + cost (F i) L)
    rw [ih,avg_add]

def total (J : Law I) (A : I → List X) (φ : X → ℝ) := J.avg (fun i => cost φ (A i))

theorem total_nonneg (J : Law I) (A : I → List X) {φ : X → ℝ} (h : ∀ x, 0 ≤ φ x) :
    0 ≤ total J A φ := J.nonneg fun _ => cost_nonneg h _

theorem total_mono (J : Law I) (A : I → List X) {φ ψ : X → ℝ} (h : ∀ x, φ x ≤ ψ x) :
    total J A φ ≤ total J A ψ := J.mono fun _ => cost_mono h _

theorem total_scale (J : Law I) (A : I → List X) (c : ℝ) (φ : X → ℝ) :
    total J A (fun x => c * φ x) = c * total J A φ := by
  simp_rw [total,cost_scale,avg_scale]

theorem total_append (J : Law I) (A B : I → List X) (φ : X → ℝ) :
    total J (fun i => A i ++ B i) φ = total J A φ + total J B φ := by
  simp only [total,cost,List.map_append,List.sum_append,avg_add]

variable [AddCommGroup G]

def pairTotal (J : Law I) (A : I → List (Law G)) (φ : Law G → ℝ) :=
  total J A (fun a => total J A (fun b => φ (a.convolve b)))

def headTotal (J : Law I) (A : I → List (Law G)) (φ : Law G → ℝ) :=
  J.avg (fun i => J.avg (fun j => φ ((headLaw A i).convolve (headLaw A j))))

theorem total_split (J : Law I) (A : I → List (Law G)) {s : ℕ} (hA : Size A (s+1))
    (φ : Law G → ℝ) :
    total J A φ = J.avg (fun i => φ (headLaw A i)) + total J (rest A) φ := by
  have h (i : I) : cost φ (A i) = φ (headLaw A i) + cost φ (rest A i) := by
    rw [hA.cons i]; rfl
  simp_rw [total,h,avg_add]

theorem total_joined (J : Law I) (A B : I → List (Law G)) (φ : Law G → ℝ) :
    J.avg (fun j => total J (joined A B j) φ) = headTotal J A φ + total J B φ := by
  have h (j i : I) : cost φ (joined A B j i) =
      φ ((headLaw A i).convolve (headLaw A j)) + cost φ (B i) := by
    simp [cost,joined]
  simp_rw [total,h,avg_add,avg_const]
  rw [J.swap J]
  rfl

theorem pair_split (J : Law I) (A : I → List (Law G)) {s : ℕ} (hA : Size A (s+1))
    (φ : Law G → ℝ) (hφ : ∀ v, 0 ≤ φ v) :
    headTotal J A φ + pairTotal J (rest A) φ ≤ pairTotal J A φ := by
  unfold pairTotal
  rw [total_split J A hA]
  refine add_le_add (J.mono fun i => ?_) (total_mono J _ (fun a => ?_))
  · rw [total_split J A hA]
    exact le_add_of_nonneg_right (total_nonneg J _ fun _ => hφ _)
  · rw [total_split J A hA]
    exact le_add_of_nonneg_left (J.nonneg fun _ => hφ _)

end GP
end AstraMean
#check AstraMean.GP.pair_split
#print axioms AstraMean.GP.total_joined
#print axioms AstraMean.GP.pair_split
