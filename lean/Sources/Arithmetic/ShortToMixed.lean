import AstraProjection
import AstraGP

/-! Quantitative Type II scalar reduction. Every occurrence of an
integer displacement in this file is reduced modulo P only after taking
the integer determinant and multiplying by the actual short shift. -/
open Finset
open scoped BigOperators Classical
noncomputable section
namespace AstraMean

variable {P : ℕ} [NeZero P]

def period (f : ZMod P → ℂ) (x : ℤ) := f (x : ZMod P)

def dir (P : ℕ) (d h : ℤ) := ((d*h:ℤ) : ZMod P)

omit [NeZero P] in
theorem diff_period (d h k : ℤ) (f : ZMod P → ℂ) :
    diff (d*h) (d*k) (period f) =
      period (diff (dir P d h) (dir P d k) f) := by
  funext x
  simp only [period,dir,diff,Int.cast_add]

theorem scalarCube_mixed (l : ℤ) (n m H : ℕ) (a : ℤ × ℤ) (ha : 0 < height a)
    (hm : height a ≤ m) (hmn : m ≤ n) (hP : 2 * height a * n ≤ P)
    (ds : List ℤ) (f : ZMod P → ℂ) (hf : OneBound f) :
    scalarCube (square l n) (short H) a ds (period f) ^ 4 ≤
      (projectionCost P a n * projectionCost P a m)^2 *
        mixed (short H) 1 (ds.map (dir P)) f + 16*(m:ℝ)/n := by
  induction ds generalizing f with
  | nil => exact projected_square l n m a ha hm hmn hP f hf
  | cons d ds ih =>
    let F := fun h k => diff (dir P d h) (dir P d k) f
    let G := fun h k => scalarCube (square l n) (short H) a ds (period (F h k))
    let W := fun h k => mixed (short H) 1 (ds.map (dir P)) (F h k)
    let C := (projectionCost P a n * projectionCost P a m)^2
    let E := 16*(m:ℝ)/n
    have hs := short_nonempty H
    simp only [scalarCube,diff_period,List.map_cons,mixed]
    calc
      _ ≤ 𝔼 h ∈ short H, 𝔼 k ∈ short H, (C * W h k + E) := by
        refine (avg_pow_two _ hs (fun h => 𝔼 k ∈ short H, G h k) 2).trans ?_
        exact expect_le_expect fun h _ =>
          (avg_pow_two _ hs (G h) 2).trans (expect_le_expect fun k _ =>
            ih (F h k) (hf.diff _ _))
      _ = _ := by
        simp_rw [expect_add_distrib,expect_const hs,← mul_expect]
        rfl

def detDirs (P : ℕ) (a : ℤ × ℤ) (L : List (Line ℤ)) :=
  (L.map fun t => det a t.1).map (dir P)

def totalError (n m H J s : ℕ) : ℝ :=
  16*(m:ℝ)/n + 32*(2^s - 1)*(J:ℝ)*H/n

/-- Short-shift elimination followed by bounded-fibre projection to U². -/
theorem short_to_mixed_factored (l : ℤ) (n m H J : ℕ) (a : ℤ × ℤ) (ha : 0 < height a)
    (hm : height a ≤ m) (hmn : m ≤ n) (hP : 2 * height a * n ≤ P)
    (f : ZMod P → ℂ) (hf : OneBound f) (L : List (Line ℤ))
    (g : ℤ × ℤ → ℂ) (hg : Factored (steps L) g) (hJ : ∀ t ∈ L, height t.1 ≤ J) :
    ‖𝔼 x ∈ square l n, g x * f (proj P a x)‖^(2^(L.length+2)) ≤
      (projectionCost P a n * projectionCost P a m)^2 *
        mixed (short H) 1 (detDirs P a L) f + totalError n m H J L.length := by
  have hn := ha.trans_le (hm.trans hmn)
  have he := eliminate (square l n) (short H) (square_nonempty l hn) (short_nonempty H)
    hg (δ := 4*(J:ℝ)*H/n) (by positivity) (square_stable l n H J hn L hJ)
    (F := fun x => period f (dot a x)) (fun _ => hf _)
  rw [cube_as_scalar,show (steps L).length = L.length by simp [steps]] at he
  have h1 := avg_le_one _ (square_nonempty l hn) _
    (fun x _ => (hg.oneBound.mul (b := fun x => f (proj P a x))
      (fun _ => hf _)) x)
  have hs : 0 ≤ (2:ℝ)^L.length - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have hp := pow_two_le_error (pow_nonneg (norm_nonneg _) (2^L.length))
    (pow_le_one₀ (norm_nonneg _) h1) (by positivity) he 2
  norm_num at hp
  rw [pow_add,pow_mul]
  refine hp.trans ?_
  have h := scalarCube_mixed l n m H a ha hm hmn hP (L.map (fun t => det a t.1)) f hf
  unfold totalError detDirs
  refine (add_le_add_left h _).trans ?_
  exact le_of_eq (by ring)

theorem short_to_mixed (l : ℤ) (n m H J : ℕ) (a : ℤ × ℤ) (ha : 0 < height a)
    (hm : height a ≤ m) (hmn : m ≤ n) (hP : 2 * height a * n ≤ P)
    (f : ZMod P → ℂ) (hf : OneBound f) (L : List (Line ℤ))
    (hL : ∀ t ∈ L, OneBound t.2) (hJ : ∀ t ∈ L, height t.1 ≤ J) :
    ‖𝔼 x ∈ square l n, lineProd L x * f (proj P a x)‖^(2^(L.length+2)) ≤
      (projectionCost P a n * projectionCost P a m)^2 *
        mixed (short H) 1 (detDirs P a L) f + totalError n m H J L.length :=
  short_to_mixed_factored l n m H J a ha hm hmn hP f hf L _ (line_factored L hL) hJ

end AstraMean

#check AstraMean.short_to_mixed
#print axioms AstraMean.scalarCube_mixed
#print axioms AstraMean.short_to_mixed
