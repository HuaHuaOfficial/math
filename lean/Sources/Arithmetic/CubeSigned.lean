import AstraCubeJoint

/-! Exact alternating expansion of the difference of the two actual models. -/
open Finset AstraMean.Cube DotsCubeDensity
open scoped Classical
noncomputable section
namespace AstraCramer

variable {r : ℕ} {V S : Finset (Vertex r)}

def small (P : Finset ℕ) (w : ℕ) := P.filter fun p => p ≤ w
def large (P : Finset ℕ) (w : ℕ) := P.filter fun p => ¬ p ≤ w

def selected (V S : Finset (Vertex r)) (w p : ℕ) :=
  if p ≤ w then V else V \ S

theorem partition_prod (P : Finset ℕ) (w : ℕ) (V S : Finset (Vertex r))
    (F : ℕ → Finset (Vertex r) → ℝ) :
    ∏ p ∈ P, F p (selected V S w p) =
      (∏ p ∈ small P w, F p V) * ∏ p ∈ large P w, F p (V \ S) := by
  rw [← prod_filter_mul_prod_filter_not P (fun p => p ≤ w)]
  congr 1
  · exact prod_congr rfl fun p h => by rw [selected,ite_eq_left (mem_filter.mp h).2]
  · exact prod_congr rfl fun p h => by rw [selected,ite_eq_right (mem_filter.mp h).2]

theorem vertex_product (P : Finset ℕ) (w : ℕ) (hS : S ⊆ V) (x : Point r ℤ) :
    (∏ v ∈ V \ S, cramer P (eval v x)) * (∏ v ∈ S, cramer (small P w) (eval v x)) =
      ∏ p ∈ P, ∏ v ∈ selected V S w p, oneFactor p (eval v x) := by
  rw [partition_prod P w V S (fun p A => ∏ v ∈ A, oneFactor p (eval v x))]
  have hc (A : Finset (Vertex r)) (L : Finset ℕ) :
      (∏ v ∈ A, cramer L (eval v x)) = ∏ p ∈ L, ∏ v ∈ A, oneFactor p (eval v x) := by
    unfold cramer
    rw [prod_comm]
  rw [hc,hc,
    ← prod_filter_mul_prod_filter_not P (fun p => p ≤ w),mul_right_comm]
  unfold large small
  rw [← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun _ _ => prod_sdiff hS

theorem signed_identity (P : Finset ℕ) (w H : ℕ) (V : Finset (Vertex r)) :
    (∑ x ∈ valid r H, ∏ v ∈ V,
      (cramer P (eval v x)-cramer (small P w) (eval v x))) =
      ∑ S ∈ V.powerset, (-1:ℝ)^S.card * joint H P (selected V S w) := by
  have ht (x : Point r ℤ) := prod_sub (fun v => cramer P (eval v x))
    (fun v => cramer (small P w) (eval v x)) V
  simp_rw [ht]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro S hS
  rw [joint,mul_sum]
  refine sum_congr rfl ?_
  intro x _
  rw [mul_assoc,vertex_product P w (mem_powerset.mp hS)]

end AstraCramer
#check AstraCramer.signed_identity
#print axioms AstraCramer.partition_prod
#print axioms AstraCramer.vertex_product
#print axioms AstraCramer.signed_identity
