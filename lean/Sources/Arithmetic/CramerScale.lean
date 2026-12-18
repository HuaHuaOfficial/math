import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The actual cutoffs used in the Cramér comparison, with all integer
roundings kept explicit. -/
open Filter
noncomputable section
namespace AstraCramer

def width (H : ℕ) := (Real.log (H:ℝ))^(1/10:ℝ)
def upper (H : ℕ) := ⌊Real.exp (width H)⌋₊
def lower (A X : ℕ) := ⌊(Real.log (X:ℝ))^A⌋₊

theorem width_pow {H : ℕ} (hH : 0 < H) : width H ^ 10 = Real.log H := by
  have hl : 0 ≤ Real.log H := Real.log_nonneg (by exact_mod_cast hH)
  unfold width
  rw [← Real.rpow_mul_natCast hl]
  norm_num

theorem width_exact {H : ℕ} (hH : 0 < H) : Real.exp (width H ^ 10) = (H:ℝ) := by
  rw [width_pow hH,Real.exp_log (by positivity)]

theorem upper_le (H : ℕ) : (upper H:ℝ) ≤ Real.exp (width H) :=
  Nat.floor_le (Real.exp_pos _).le

theorem log_tends : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem width_tends : Tendsto width atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).comp log_tends

theorem large_width (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ H : ℕ, X ≤ H → C ≤ width H := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (width_tends.eventually (eventually_ge_atTop C))
  exact eventually_atTop.2 ⟨N,fun _ hx _ hh => hN _ (hx.trans hh)⟩

theorem power_le_exp (n : ℕ) {x : ℝ} (h : ((n+1).factorial:ℝ) ≤ x) :
    x^n ≤ Real.exp x := by
  have hf : 0 < ((n+1).factorial:ℝ) := by positivity
  have hx := hf.trans_le h
  refine le_trans ?_ (Real.pow_div_factorial_le_exp _ hx.le (n+1))
  rw [le_div_iff₀ hf,pow_succ]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem lower_le_upper (A : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ H : ℕ, X ≤ H → lower A X ≤ upper H := by
  filter_upwards [large_width ((10*A+1).factorial:ℝ),eventually_ge_atTop 1] with X hu hx
  intro H hH
  have he : (X:ℝ) ≤ H := by exact_mod_cast hH
  have hp : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  apply Nat.floor_mono
  calc
    _ ≤ (Real.log H)^A := pow_le_pow_left₀ (Real.log_nonneg hp)
      (Real.log_le_log (by positivity) he) _
    _ = width H ^ (10*A) := by rw [pow_mul,width_pow (hx.trans hH)]
    _ ≤ _ := power_le_exp _ (hu _ hH)

theorem lower_majorizes (A : ℕ) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ B : ℕ, A+1 ≤ B →
      C * (Real.log X)^A ≤ (lower B X:ℝ) := by
  filter_upwards [log_tends.eventually (eventually_ge_atTop 1),
    log_tends.eventually (eventually_ge_atTop (C+1))] with X h1 hc
  intro B hB
  have hm : C * (Real.log X)^A + 1 ≤ (Real.log X)^B := by
    calc
      _ ≤ (C+1)*(Real.log X)^A := by linarith only [one_le_pow₀ h1 (n:=A)]
      _ ≤ Real.log X * (Real.log X)^A := mul_le_mul_of_nonneg_right hc
        (pow_nonneg (zero_le_one.trans h1) _)
      _ ≤ _ := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ h1 hB
  unfold lower
  linarith only [hm,Nat.lt_floor_add_one ((Real.log X)^B)]

end AstraCramer
#check AstraCramer.lower_le_upper
#print axioms AstraCramer.width_exact
#print axioms AstraCramer.large_width
#print axioms AstraCramer.lower_le_upper
#print axioms AstraCramer.lower_majorizes
