import AstraLift

/-! The increment profile is an unnormalized probability mass on
the ambient finite group. It includes every occurrence of every
direction, including repeated ones. -/
open Finset
open scoped BigOperators Classical
noncomputable section
namespace AstraMean

namespace Law
variable {I : Type*} {X : Type*}
theorem avg_sum (J : Law I) (S : Finset X) (f : I → X → ℝ) :
    J.avg (fun i => ∑ x ∈ S, f i x) = ∑ x ∈ S, J.avg (fun i => f i x) := by
  simp only [avg,expect_eq_sum_div_card]
  rw [sum_comm,sum_div]

def atom (A : Law X) (t : X) := A.avg (fun x => if x = t then (1:ℝ) else 0)

theorem atom_nonneg (A : Law X) (t : X) : 0 ≤ A.atom t := by
  refine A.nonneg fun x => ?_
  split <;> simp

theorem atom_sum [Fintype X] (A : Law X) : ∑ t, A.atom t = 1 := by
  unfold atom
  rw [← avg_sum]
  simp

theorem avg_atom [Fintype X] (A : Law X) (f : X → ℝ) :
    A.avg f = ∑ t, A.atom t * f t := by
  have h (t : X) : A.atom t * f t =
      A.avg (fun x => if x=t then f t else 0) := by
    unfold atom
    rw [mul_comm,← avg_scale]
    simp
  simp_rw [h]
  rw [← avg_sum]
  simp

variable {G : Type} [AddCommGroup G]

theorem delta_symm (A : Law G) (f : G → ℝ) :
    A.delta.avg (fun x => f (-x)) = A.delta.avg f := by
  rw [avg_delta,avg_delta,A.swap A]
  simp only [neg_sub]

theorem sum_delta (A B : Law G) (f : G → ℝ) :
    (A.convolve B).delta.avg f =
      A.delta.avg (fun x => B.delta.avg (fun y => f (x+y))) := by
  rw [convolve_delta]
  conv_lhs => rw [← delta_symm]
  simp only [sub_neg_eq_add,add_comm]

theorem atom_conv [Fintype G] (A B : Law G) (t : G) :
    (A.convolve B).delta.atom t = ∑ x, A.delta.atom x * B.delta.atom (t-x) := by
  unfold atom
  rw [sum_delta,avg_atom A.delta]
  refine sum_congr rfl fun x _ => ?_
  apply congrArg (A.delta.atom x * ·)
  refine B.delta.congr fun y => ?_
  simp only [eq_sub_iff_add_eq,add_comm y x]

end Law
namespace GP
open Law
variable {I X Y : Type*}

theorem cost_sum (F : Y → X → ℝ) (L : List Y) (S : Finset X) :
    cost (fun y => ∑ x ∈ S, F y x) L = ∑ x ∈ S, cost (fun y => F y x) L := by
  induction L with
  | nil => simp [cost]
  | cons y L ih =>
    change (∑ x ∈ S, F y x) + cost _ L = ∑ x ∈ S, (F y x + cost (fun z => F z x) L)
    rw [ih,sum_add_distrib]

variable {G : Type} [AddCommGroup G]

theorem lift_sum (J : Law I) (A : I → List (Law G)) (k : ℕ) (S : Finset X)
    (F : Law G → X → ℝ) :
    liftScore J A k (fun v => ∑ x ∈ S, F v x) =
      ∑ x ∈ S, liftScore J A k (fun v => F v x) := by
  induction k generalizing F with
  | zero => simp_rw [liftScore,total,cost_sum,avg_sum]
  | succ k ih => simp_rw [liftScore,ih]

theorem lift_const (J : Law I) (A : I → List (Law G)) (k s : ℕ)
    (hA : Size A s) (c : ℝ) :
    liftScore J A k (fun _ => c) = (s:ℝ)^(2^k) * c := by
  induction k generalizing c with
  | zero =>
    have h (i : I) : cost (fun _ => c) (A i) = (s:ℝ) * c := by
      simp [cost,hA i]
    simp_rw [liftScore,total,h,avg_const,pow_zero,pow_one]
  | succ k ih =>
    simp_rw [liftScore,ih]
    rw [pow_succ (2:ℕ),pow_mul,sq,mul_assoc]

def profile (J : Law I) (A : I → List (Law G)) (k : ℕ) (x : G) :=
  liftScore J A k (fun d => d.delta.atom x)

theorem profile_nonneg (J : Law I) (A : I → List (Law G)) (k : ℕ) (x : G) :
    0 ≤ profile J A k x := lift_nonneg J A k fun _ => atom_nonneg _ _

variable [Fintype G]

theorem profile_sum (J : Law I) (A : I → List (Law G)) (k s : ℕ)
    (hA : Size A s) :
    ∑ x, profile J A k x = (s:ℝ)^(2^k) := by
  unfold profile
  rw [← lift_sum J A k univ (fun d x => d.delta.atom x)]
  simp_rw [atom_sum,lift_const J A k s hA,mul_one]

theorem profile_step (J : Law I) (A : I → List (Law G)) (k : ℕ) (t : G) :
    profile J A (k+1) t = ∑ x, profile J A k x * profile J A k (t-x) := by
  rw [profile,liftScore]
  simp_rw [atom_conv,lift_sum,lift_scale]
  refine sum_congr rfl fun x _ => ?_
  simp_rw [mul_comm _ (liftScore J A k _),lift_scale]
  exact mul_comm _ _

end GP
end AstraMean
#check AstraMean.GP.profile_step
#print axioms AstraMean.Law.atom_conv
#print axioms AstraMean.GP.profile_step
#print axioms AstraMean.GP.profile_sum
