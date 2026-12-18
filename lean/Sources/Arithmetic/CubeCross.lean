import AstraCubeMoment

/-! Mixed real cube sums. Commuting the first two differences reduces
the mixed bound in each dimension to the elementary inequality 2ab ≤ a²+b². -/
open Finset AstraMean.Lattice
open scoped Classical
noncomputable section
namespace AstraMean.Cube

def cross (a : ℤ) (f g : ℤ → ℝ) (x : ℤ) := f x * g (x+a)

variable {H : ℕ} {f g : ℤ → ℝ}

theorem confined_cross (hf : confined H (realWeight f)) (a : ℤ) (g : ℤ → ℝ) :
    confined H (realWeight (cross a f g)) := by
  intro x hx
  refine hf x fun h => hx ?_
  simp only [realWeight,Complex.ofReal_eq_zero] at h
  simp [realWeight,cross,h]

theorem confined_add (hf : confined H (realWeight f)) (hg : confined H (realWeight g)) :
    confined H (realWeight (f+g)) := by
  intro x hx
  by_contra h
  have hz := not_not.mp (mt (hf x) h)
  have hw := not_not.mp (mt (hg x) h)
  simp only [realWeight,Complex.ofReal_eq_zero] at hz hw
  exact hx (by simp [realWeight,hz,hw])

theorem cross_swap (f g : ℤ → ℝ) (a b : ℤ) :
    (fun t => cross a f g t * cross a f g (t+b)) =
      cross a (cross b f f) (cross b g g) := by
  funext t
  unfold cross
  rw [add_right_comm t b a]
  ring

theorem cross_step (r H : ℕ) (f g : ℤ → ℝ) :
    (∑ a ∈ short (2*H), raw (r+1) H (cross a f g)) =
      ∑ b ∈ short (2*H), ∑ a ∈ short (2*H),
        raw r H (cross a (cross b f f) (cross b g g)) := by
  simp_rw [raw_succ,cross_swap]
  rw [sum_comm]

theorem cross_sum (hg : confined H (realWeight g)) (f : ℤ → ℝ) :
    (∑ a ∈ short (2*H), raw 0 H (cross a f g)) =
      (∑ x ∈ short H, f x) * ∑ x ∈ short H, g x := by
  simp_rw [raw_zero,cross]
  rw [sum_comm,sum_mul]
  exact sum_congr rfl fun x hx => by rw [← mul_sum,shifted_sum hg hx]

theorem cross_bound (r : ℕ) (hf : confined H (realWeight f)) (hg : confined H (realWeight g)) :
    2 * (∑ a ∈ short (2*H), raw r H (cross a f g)) ≤
      raw (r+1) H f + raw (r+1) H g := by
  induction r generalizing f g with
  | zero =>
    rw [cross_sum hg,raw_one hf,raw_one hg]
    nlinarith only [sq_nonneg ((∑ x ∈ short H, f x)-(∑ x ∈ short H, g x))]
  | succ r ih =>
    rw [cross_step,mul_sum,raw_succ (r+1) H f,raw_succ (r+1) H g,← sum_add_distrib]
    exact sum_le_sum fun a _ => ih (confined_cross hf a f) (confined_cross hg a g)

end AstraMean.Cube
#check AstraMean.Cube.cross_bound
#print axioms AstraMean.Cube.confined_add
#print axioms AstraMean.Cube.cross_sum
#print axioms AstraMean.Cube.cross_bound
