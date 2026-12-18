import AstraGP

/-! Finite laws with independent finite samples. Collisions in the map
from a sample to a value are counted with their full multiplicities. -/
open Finset
open scoped BigOperators ComplexConjugate Classical NNRat
noncomputable section
namespace AstraMean

structure Law (X : Type*) where
  source : Type
  support : Finset source
  nonempty : support.Nonempty
  value : source → X

namespace Law

variable {X Y Z M : Type*} [AddCommMonoid M] [Module ℚ≥0 M]

def avg (A : Law X) (F : X → M) : M := 𝔼 i ∈ A.support, F (A.value i)

def unit (x : X) : Law X := ⟨Unit,{()},by simp,fun _ => x⟩

def map (A : Law X) (f : X → Y) : Law Y :=
  ⟨A.source,A.support,A.nonempty,fun i => f (A.value i)⟩

def both (A : Law X) (B : Law Y) (f : X → Y → Z) : Law Z :=
  ⟨A.source × B.source,A.support ×ˢ B.support,A.nonempty.product B.nonempty,
    fun z => f (A.value z.1) (B.value z.2)⟩

@[simp] theorem avg_unit (x : X) (F : X → M) : (unit x).avg F = F x := by
  simp [avg,unit]

@[simp] theorem avg_map (A : Law X) (f : X → Y) (F : Y → M) :
    (A.map f).avg F = A.avg (fun x => F (f x)) := rfl

@[simp] theorem avg_both (A : Law X) (B : Law Y) (f : X → Y → Z) (F : Z → M) :
    (A.both B f).avg F = A.avg (fun x => B.avg (fun y => F (f x y))) := by
  simp only [avg,both,expect_product]

@[simp] theorem avg_const (A : Law X) (c : M) :
    A.avg (fun _ => c) = c := expect_const A.nonempty _

theorem swap (A : Law X) (B : Law Y) (F : X → Y → M) :
    A.avg (fun x => B.avg (fun y => F x y)) = B.avg (fun y => A.avg (fun x => F x y)) :=
  expect_comm _ _ _

theorem congr (A : Law X) {f g : X → M} (h : ∀ x, f x = g x) : A.avg f = A.avg g :=
  congrArg A.avg (funext h)

theorem mono (A : Law X) {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : A.avg f ≤ A.avg g :=
  expect_le_expect fun _ _ => h _

theorem nonneg (A : Law X) {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ A.avg f :=
  expect_nonneg fun _ _ => h _

theorem bounded (A : Law X) {f : X → ℝ} {c : ℝ} (h : ∀ x, f x ≤ c) : A.avg f ≤ c :=
  expect_le A.nonempty fun _ _ => h _

theorem norm_le (A : Law X) (f : X → ℂ) : ‖A.avg f‖ ≤ A.avg (fun x => ‖f x‖) :=
  norm_avg _ _

theorem norm_one (A : Law X) {f : X → ℂ} (h : ∀ x, ‖f x‖ ≤ 1) : ‖A.avg f‖ ≤ 1 :=
  avg_le_one _ A.nonempty _ fun _ _ => h _

theorem jensen (A : Law X) (f : X → ℝ) (n : ℕ) :
    (A.avg f)^(2^n) ≤ A.avg (fun x => f x ^ (2^n)) := avg_pow_two _ A.nonempty _ n

theorem jsq (A : Law X) (f : X → ℂ) :
    ‖A.avg f‖^2 ≤ A.avg (fun x => ‖f x‖^2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (A.norm_le f) 2).trans (avg_sq _ A.nonempty _)

theorem re_avg (A : Law X) (f : X → ℂ) :
    (A.avg f).re = A.avg (fun x => (f x).re) := by simp only [avg,Complex.re_expect]

theorem conj_avg (A : Law X) (f : X → ℂ) :
    conj (A.avg f) = A.avg (fun x => conj (f x)) := by simp only [avg,map_expect]

theorem mul_avg (A : Law X) (f : X → ℂ) (c : ℂ) :
    c * A.avg f = A.avg (fun x => c * f x) := Finset.mul_expect _ _ _

theorem avg_mul (A : Law X) (f : X → ℂ) (c : ℂ) :
    A.avg f * c = A.avg (fun x => f x * c) := Finset.expect_mul _ _ _

theorem avg_prod (A : Law X) (B : Law Y) (f : X → ℂ) (g : Y → ℂ) :
    A.avg f * B.avg g = A.avg (fun x => B.avg (fun y => f x * g y)) :=
  expect_mul_expect _ _ _ _

variable {G : Type} [AddCommGroup G]

def delta (A : Law G) := A.both A (fun a b => b-a)

def convolve (A B : Law G) := A.both B (fun a b => a+b)

def chain : List (Law G) → Law (List G)
  | [] => unit []
  | A::L => A.delta.both (chain L) List.cons

theorem avg_delta (A : Law G) (f : G → M) :
    A.delta.avg f = A.avg (fun a => A.avg (fun b => f (b-a))) := by
  simp only [delta,avg_both]

theorem avg_chain (A : Law G) (L : List (Law G)) (f : List G → M) :
    (chain (A::L)).avg f =
      A.avg (fun a => A.avg (fun b => (chain L).avg (fun p => f ((b-a)::p)))) := by
  rw [chain,avg_both,avg_delta]

theorem convolve_delta (A B : Law G) (f : G → M) :
    (A.convolve B).delta.avg f =
      A.delta.avg (fun a => B.delta.avg (fun b => f (b-a))) := by
  simp only [avg_delta,convolve,avg_both]
  conv_rhs => rw [A.swap A]
  refine A.congr fun a => ?_
  rw [B.swap A]
  refine A.congr fun b => B.congr fun c => B.congr fun d => ?_
  congr 1
  abel

end Law
end AstraMean
#check AstraMean.Law.convolve_delta
#print axioms AstraMean.Law.avg_chain
#print axioms AstraMean.Law.convolve_delta
