import ReciprocalSums.Diophantine.ProfileTriangle
import ReciprocalSums.Diophantine.ProfileSavings

noncomputable section
open Finset Filter ReciprocalSums.MeanValues.Lattice ReciprocalSums.MeanValues.Cube ReciprocalSums.Diophantine.CubeDensity ReciprocalSums.Diophantine.PrimePower
open scoped Classical BigOperators
namespace ReciprocalSums.Diophantine.PrimeProfile

variable {X D H r : ℕ}

def liftReal (Z P H : ℕ) (f : ℤ → ℝ) (z : ZMod P) :=
  if z.valMinAbs.natAbs ≤ Z then ReciprocalSums.MeanValues.Cube.restrict H f z.valMinAbs else 0

theorem cycle_real (P : ℕ) [NeZero P] (hP : 6*1*(2*D*X) < P) (r H : ℕ) (f : ℤ → ℝ) :
    profileMoment D X r (support H f) =
      ((P:ℝ)^(r+2)/(X:ℝ)^(r+2))*energy r (liftReal (2*D*X) P H f) := by
  have he : (fun z => (liftReal (2*D*X) P H f z:ℂ)) =
      onCycle P (dilate 1 (clip (2*D*X) (support H f))) := by
    funext z
    by_cases h : z.valMinAbs.natAbs ≤ 2*D*X <;> simp [liftReal,onCycle,dilate,clip,support,realWeight,h]
  rw [profileMoment,energy,he,(clip_confined _ _).cycle_moment (by decide) hP]
  have hp : (P:ℝ)^(r+2) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne P))
  rw [div_mul_div_comm,mul_comm ((P:ℝ)^(r+2)),mul_div_mul_right _ _ hp]

theorem profile_add (D X r H : ℕ) (f g : ℤ → ℝ) :
    profileMoment D X r (support H (f+g)) ≤ cost r *
      (profileMoment D X r (support H f) + profileMoment D X r (support H g)) := by
  let Z := 2*D*X
  let P := 6*1*Z+1
  let _ : NeZero P := ⟨by simp [P]⟩
  have hP : 6*1*(2*D*X) < P := Nat.lt_succ_self _
  have he : liftReal Z P H (f+g) = liftReal Z P H f + liftReal Z P H g := by
    funext z
    simp only [liftReal,ReciprocalSums.MeanValues.Cube.restrict,Pi.add_apply]
    split_ifs <;> simp
  rw [cycle_real P hP,cycle_real P hP,cycle_real P hP,he,←mul_add,mul_left_comm (cost r)]
  exact mul_le_mul_of_nonneg_left (energy_add r _ _) (by positivity)

theorem profile_neg (D X r H : ℕ) (f : ℤ → ℝ) :
    profileMoment D X r (support H (-f)) = profileMoment D X r (support H f) := by
  let Z := 2*D*X
  let P := 6*1*Z+1
  let _ : NeZero P := ⟨by simp [P]⟩
  have hP : 6*1*(2*D*X) < P := Nat.lt_succ_self _
  have he : liftReal Z P H (-f) = -liftReal Z P H f := by
    funext z
    simp only [liftReal,ReciprocalSums.MeanValues.Cube.restrict,Pi.neg_apply]
    split_ifs <;> simp
  rw [cycle_real P hP,cycle_real P hP,he]
  congr 1
  cases r with
  | zero => simp [energy_zero,Z]
  | succ r =>
    have he' (h : ZMod P) (u : ZMod P → ℝ) : edge h (-u) (-u) = edge h u u := by
      funext z
      simp [edge]
    rw [energy_succ,energy_succ]
    simp_rw [he']
    rfl

def Rapid (D r : ℕ) (H : ℕ → ℕ) (f : ℕ → ℤ → ℝ) :=
  ∀ A : ℕ, ∀ᶠ X : ℕ in atTop, profileMoment D X r (support (H X) (f X)) ≤ 1 / (Real.log X)^A

variable {height : ℕ → ℕ} {F G : ℕ → ℤ → ℝ}

theorem Rapid.neg (h : Rapid D r height F) : Rapid D r height (-F) := by
  intro A
  filter_upwards [h A] with X hx
  rw [Pi.neg_apply,profile_neg]
  exact hx

theorem Rapid.add (hf : Rapid D r height F) (hg : Rapid D r height G) :
    Rapid D r height (F+G) := by
  intro A
  filter_upwards [hf (A+1),hg (A+1),log_eventually 1,log_eventually (2*cost r)]
    with X h1 h2 hX hc
  have hx : 0 < Real.log X := by linarith
  rw [Pi.add_apply]
  refine (profile_add D X r _ _ _).trans
    ((mul_le_mul_of_nonneg_left (add_le_add h1 h2) (cost_nonneg _)).trans ?_)
  rw [←add_div,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul,pow_succ]
  nlinarith [mul_le_mul_of_nonneg_right hc (pow_nonneg hx.le A)]

theorem rapid_prime_power (D r : ℕ) (hh : ∀ᶠ X : ℕ in atTop,
    1 ≤ height X ∧ height X ≤ 2*D*X) :
    Rapid D r height (fun _ => mangoldt - theta) := by
  intro A
  filter_upwards [bare_prime_power D r A,hh] with X h1 h2
  exact h1 (height X) h2.1 h2.2

/-- Arbitrary common model (including the actual Cramér or Siegel functions).
No pointwise model bound, independence hypothesis or missing-prime assumption. -/
theorem prime_power_iff (D r : ℕ) (hh : ∀ᶠ X : ℕ in atTop,
    1 ≤ height X ∧ height X ≤ 2*D*X) (W : ℕ → ℤ → ℝ) :
    Rapid D r height (fun X => mangoldt - W X) ↔ Rapid D r height (fun X => theta - W X) := by
  have hp := rapid_prime_power D r hh
  constructor
  · intro h
    convert h.add hp.neg using 1
    funext X x
    simp only [Pi.add_apply,Pi.neg_apply,Pi.sub_apply]
    ring
  · intro h
    convert h.add hp using 1
    funext X x
    simp only [Pi.add_apply,Pi.sub_apply]
    ring

theorem prime_model_bridge (D r : ℕ) (hh : ∀ᶠ X : ℕ in atTop,
    1 ≤ height X ∧ height X ≤ 2*D*X)
    (S W : ℕ → ℤ → ℝ) (h1 : Rapid D r height (fun X => mangoldt - S X))
    (h2 : Rapid D r height (fun X => S X - W X)) :
    Rapid D r height (fun X => theta - W X) := by
  apply (prime_power_iff D r hh W).mp
  convert h1.add h2 using 1
  funext X x
  simp only [Pi.add_apply,Pi.sub_apply]
  ring

end ReciprocalSums.Diophantine.PrimeProfile
