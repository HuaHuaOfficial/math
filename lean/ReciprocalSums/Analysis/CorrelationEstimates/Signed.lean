import ReciprocalSums.Analysis.CorrelationEstimates.Rows
import ReciprocalSums.Analysis.CorrelationEstimates.Gram
open Finset Filter ReciprocalSums.CramerModel ReciprocalSums.FourierEstimates ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer ReciprocalSums.Analysis.BilinearSums ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.Diophantine.Literature ReciprocalSums.MeanValues.Lattice
open OAI.Problem337 OAI.Problem337.Vaughan
open scoped ArithmeticFunction ArithmeticFunction.zeta Classical
noncomputable section
namespace ReciprocalSums.Analysis.CorrelationEstimates
set_option autoImplicit false
set_option maxHeartbeats 1400000

def Rows (H U V : ℕ) (p : ℕ → ℕ → ℂ) : Prop :=
  ∀ m ∈ Ioc U H, V < H/m → Row (H/m) V (p m)

def restore (H U V : ℕ) (p : ℕ → ℕ → ℂ) :=
  ∑ m ∈ Ioc U H, ∑ n ∈ Ioc V (H/m),
    (typeIICoefficient U m:ℂ) * (rawCramer (upper (H/m)) n:ℂ) * p m n

def rest (w : ℕ → ℂ) (p : ℕ → ℕ → ℂ) (m n : ℕ) := w (m*n) - p m n

theorem split_exact (H U V : ℕ) (w : ℕ → ℂ) (p : ℕ → ℕ → ℂ) :
    bilinear H U V w - restore H U V p - residual H U V (rest w p) =
      ∑ m ∈ Ioc U H, (typeIICoefficient U m:ℂ) * err (H/m) V (p m) := by
  have eq : bilinear H U V w = residual H U V (fun m n => w (m*n)) := by
    unfold bilinear residual
    rw [←typeII_eq_hyperbola,typeII_eq_sum_dyadic_blocks,VaughanDyadic.sum_hyperbola_eq_sum_blocks]
    rfl
  rw [eq]
  unfold residual restore err rest
  rw [← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [← sum_sub_distrib,← sum_sub_distrib,Finset.mul_sum]
  refine sum_congr rfl fun n _ => ?_
  ring

theorem uniform_error :
    ∀ᶠ V : ℕ in atTop, ∀ H U : ℕ, ∀ w p, Rows H U V p →
    ‖bilinear H U V w - restore H U V p - residual H U V (rest w p)‖ ≤
      (H:ℝ)*(1+Real.log H)^2 * (16 / Real.sqrt (R V)) := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 row_bound
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop 1] with V hV hv
  intro H U w p hp
  have h0 := Rpos V
  rw [split_exact]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (weight_sum H U) (show 0 ≤ 16 / Real.sqrt (R V) by positivity)))
  rw [Finset.sum_mul]
  refine sum_le_sum fun m hm => ?_
  rw [norm_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  by_cases hn : V < H/m
  · have hl : Real.sqrt (R V) ≤ Real.sqrt (R (H/m)) :=
      Real.sqrt_le_sqrt (Real.exp_le_exp.mpr (width_mono hv hn.le))
    refine (hM _ (hV.trans hn.le) V (p m) (hp m hm hn)).trans ?_
    rw [show ((H/m:ℕ):ℝ) * (16 / Real.sqrt (R V)) =
      16 * (((H/m:ℕ):ℝ) / Real.sqrt (R V)) by ring]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
      (Real.sqrt_pos.mpr h0) hl) (by norm_num)
  · have he : Ioc V (H/m) = ∅ := Ioc_eq_empty_of_le (le_of_not_gt hn)
    simp only [err,he,sum_empty,norm_zero]
    positivity

def main (H U V : ℕ) (w : ℕ → ℂ) (p : ℕ → ℕ → ℂ) :=
  first H U w - second H U V w - ReciprocalSums.Analysis.BilinearSums.model H w + restore H U V p

def price (H U V : ℕ) (w : ℕ → ℂ) (p : ℕ → ℕ → ℂ) : ℝ :=
  ‖main H U V w p‖ +
  ∑ j ∈ range (Nat.log 2 H + 1), Real.sqrt (bound H U V j (rest w p))

theorem charge :
    ∀ᶠ V : ℕ in atTop, ∀ H U : ℕ, ∀ w p, Rows H U V p →
    ‖combined H U V w‖ ≤ price H U V w p +
      (H:ℝ)*(1+Real.log H)^2 * (16 / Real.sqrt (R V)) := by
  filter_upwards [uniform_error] with V he
  intro H U w p hp
  have h := he H U w p hp
  have ht := residual_bound H U V (rest w p)
  have eq : combined H U V w = main H U V w p + residual H U V (rest w p) +
      (bilinear H U V w - restore H U V p - residual H U V (rest w p)) := by
    unfold combined main
    ring
  rw [eq]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl ht)) h)
end ReciprocalSums.Analysis.CorrelationEstimates
