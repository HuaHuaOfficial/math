import AstraCubeCross

/-! A two-term inequality for the exact integer moments, without taking
real roots and without passing to an auxiliary cyclic group. -/
open Finset AstraMean.Lattice
open scoped Classical
noncomputable section
namespace AstraMean.Cube

def triangle : ℕ → ℝ
  | 0 => 2
  | r+1 => 2*(triangle r)^2

theorem triangle_pos (r : ℕ) : 0 < triangle r := by
  induction r with
  | zero => simp [triangle]
  | succ r ih => rw [triangle]; positivity

variable {H : ℕ} {f g : ℤ → ℝ}

theorem cross_distrib (f g : ℤ → ℝ) (a : ℤ) :
    cross a (f+g) (f+g) =
      (cross a f f + cross a f g) + (cross a g f + cross a g g) := by
  funext x
  simp only [cross,Pi.add_apply]
  ring

private theorem sum_step (r : ℕ) (hf : confined H (realWeight f)) (hg : confined H (realWeight g))
    (ih : ∀ {F G : ℤ → ℝ}, confined H (realWeight F) → confined H (realWeight G) →
      raw (r+1) H (F+G) ≤ triangle r * (raw (r+1) H F + raw (r+1) H G)) (a : ℤ) :
    raw (r+1) H (cross a (f+g) (f+g)) ≤ (triangle r)^2 *
      ((raw (r+1) H (cross a f f) + raw (r+1) H (cross a f g)) +
       (raw (r+1) H (cross a g f) + raw (r+1) H (cross a g g))) := by
  rw [cross_distrib]
  have h1 := confined_cross hf a f
  have h2 := confined_cross hf a g
  have h3 := confined_cross hg a f
  have h4 := confined_cross hg a g
  refine (ih (confined_add h1 h2) (confined_add h3 h4)).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (ih h1 h2) (ih h3 h4))
    (triangle_pos r).le).trans_eq ?_
  ring

theorem raw_add (r : ℕ) (hf : confined H (realWeight f)) (hg : confined H (realWeight g)) :
    raw (r+1) H (f+g) ≤ triangle r * (raw (r+1) H f + raw (r+1) H g) := by
  induction r generalizing f g with
  | zero =>
    rw [raw_one (confined_add hf hg),raw_one hf,raw_one hg,triangle]
    simp only [Pi.add_apply,sum_add_distrib]
    nlinarith only [sq_nonneg ((∑ x ∈ short H, f x)-(∑ x ∈ short H, g x))]
  | succ r ih =>
    have hs := sum_le_sum (s:=short (2*H)) (fun a _ => sum_step r hf hg @ih a)
    rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_add_distrib] at hs
    rw [triangle,raw_succ (r+1) H (f+g)]
    refine hs.trans ?_
    have hm := cross_bound (r+1) hf hg
    have hn := cross_bound (r+1) hg hf
    have hg1 : (∑ a ∈ short (2*H), raw (r+1) H (cross a g g)) = raw (r+1+1) H g :=
      (raw_succ (r+1) H g).symm
    have hf1 : (∑ a ∈ short (2*H), raw (r+1) H (cross a f f)) = raw (r+1+1) H f :=
      (raw_succ (r+1) H f).symm
    rw [hf1,hg1,mul_comm 2 ((triangle r)^2),mul_assoc ((triangle r)^2)]
    exact mul_le_mul_of_nonneg_left (by linarith only [hm,hn]) (sq_nonneg _)

theorem integer_add (r : ℕ) (hf : confined H (realWeight f)) (hg : confined H (realWeight g)) :
    integerMoment H r (realWeight (f+g)) ≤ triangle r *
      (integerMoment H r (realWeight f) + integerMoment H r (realWeight g)) := by
  rw [moment_raw (confined_add hf hg),moment_raw hf,moment_raw hg]
  exact raw_add r hf hg

end AstraMean.Cube
#check AstraMean.Cube.integer_add
#print axioms AstraMean.Cube.raw_add
#print axioms AstraMean.Cube.integer_add
