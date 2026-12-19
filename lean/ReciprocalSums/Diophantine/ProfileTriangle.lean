import ReciprocalSums.Diophantine.ProfileFinite

noncomputable section
open Finset Filter ReciprocalSums.MeanValues.Lattice ReciprocalSums.MeanValues.Cube ReciprocalSums.Diophantine.CubeDensity ReciprocalSums.Diophantine.PrimePower
open scoped Classical BigOperators
namespace ReciprocalSums.Diophantine.PrimeProfile

section finite
variable {G : Type*} [AddCommGroup G] [Fintype G]

def energy (r : ℕ) (f : G → ℝ) := ReciprocalSums.MeanValues.gowers r (fun x => (f x : ℂ))
def edge (h : G) (f g : G → ℝ) (x : G) : ℝ := f x * g (x+h)

theorem energy_zero (f : G → ℝ) : energy 0 f = (𝔼 x, f x)^2 := by
  simp [energy,ReciprocalSums.MeanValues.gowers,←Complex.ofReal_expect,Complex.norm_real,Real.norm_eq_abs]

theorem energy_succ (r : ℕ) (f : G → ℝ) :
    energy (r+1) f = 𝔼 h, energy r (edge h f f) := by
  simp [energy,ReciprocalSums.MeanValues.gowers_succ,edge]

def corr (f : G → ℝ) (d : G) := 𝔼 x, f x * f (x+d)

omit [AddCommGroup G] in
theorem square_avg (f : G → ℝ) :
    (𝔼 x, f x)^2 = 𝔼 x, 𝔼 y, f x*f y := by
  rw [sq,expect_mul]
  exact expect_congr rfl (fun _ _ => mul_expect ..)

theorem mixed_correlation (f g : G → ℝ) :
    (𝔼 h, energy 0 (edge h f g)) = 𝔼 d, corr f d * corr g d := by
  have hh (h x : G) :
      (𝔼 y, edge h f g x * edge h f g y) =
      (𝔼 d, (f x * f (x+d)) * (g (x+h)*g ((x+h)+d))) := by
    symm
    refine Fintype.expect_equiv (Equiv.addLeft x) _ _ ?_
    intro d
    simp only [edge,Equiv.coe_addLeft,add_right_comm x d h]
    ring
  simp_rw [energy_zero,square_avg,hh]
  rw [expect_comm (f := fun h x => 𝔼 d, f x * f (x+d) * (g (x+h)*g (x+h+d)))]
  conv_lhs =>
    arg 2
    ext x
    rw [expect_comm]
  rw [expect_comm]
  apply expect_congr rfl
  intro d _
  unfold corr
  rw [expect_mul]
  apply expect_congr rfl
  intro x _
  rw [←mul_expect]
  congr 1
  exact Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)

omit [Fintype G] in
theorem edge_exchange (f g : G → ℝ) (h t : G) :
    edge t (edge h f g) (edge h f g) = edge h (edge t f f) (edge t g g) := by
  funext x
  simp only [edge,add_right_comm x t h]
  ring

theorem mixed_le (r : ℕ) (f g : G → ℝ) :
    2*(𝔼 h, energy r (edge h f g)) ≤ energy (r+1) f + energy (r+1) g := by
  induction r generalizing f g with
  | zero =>
    rw [energy_succ,energy_succ,mixed_correlation,mixed_correlation,mixed_correlation,
      mul_expect,← expect_add_distrib]
    exact expect_le_expect (fun d _ => by nlinarith [sq_nonneg (corr f d - corr g d)])
  | succ r ih =>
    rw [energy_succ (r+1),energy_succ (r+1)]
    have h1 (h : G) : energy (r+1) (edge h f g) =
        𝔼 t, energy r (edge h (edge t f f) (edge t g g)) := by
      rw [energy_succ]
      exact expect_congr rfl (fun t _ => by rw [edge_exchange])
    simp_rw [h1]
    rw [expect_comm,mul_expect,←expect_add_distrib]
    exact expect_le_expect fun t _ => ih (edge t f f) (edge t g g)

def cost : ℕ → ℝ
  | 0 => 2
  | r+1 => 2 * cost r ^ 2

theorem cost_nonneg (r : ℕ) : 0 ≤ cost r := by
  cases r <;> rw [cost] <;> positivity

/-- The order is fixed first. No boundedness condition on any summand is needed. -/
theorem energy_add (r : ℕ) (f g : G → ℝ) :
    energy r (f+g) ≤ cost r * (energy r f + energy r g) := by
  induction r generalizing f g with
  | zero =>
    simp only [energy_zero,cost,Pi.add_apply,expect_add_distrib]
    nlinarith [sq_nonneg ((𝔼 x, f x) - 𝔼 x, g x)]
  | succ r ih =>
    have hd (h : G) : edge h (f+g) (f+g) =
        (edge h f f + edge h g g) + (edge h f g + edge h g f) := by
      funext x
      simp only [Pi.add_apply,edge]
      ring
    have hstep (h : G) : energy r (edge h (f+g) (f+g)) ≤ cost r^2 *
        ((energy r (edge h f f) + energy r (edge h g g)) +
         (energy r (edge h f g) + energy r (edge h g f))) := by
      rw [hd]
      refine (ih _ _).trans ?_
      rw [sq,mul_assoc, mul_add (cost r) (energy r (edge h f f) + _)]
      exact mul_le_mul_of_nonneg_left (add_le_add (ih _ _) (ih _ _)) (cost_nonneg _)
    rw [energy_succ r (f+g)]
    refine (expect_le_expect (fun h _ => hstep h)).trans ?_
    rw [← mul_expect,expect_add_distrib,expect_add_distrib,expect_add_distrib,
      ←energy_succ,←energy_succ,cost,mul_comm 2,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [mixed_le r f g, mixed_le r g f]) (sq_nonneg _)

end finite

end ReciprocalSums.Diophantine.PrimeProfile
