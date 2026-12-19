import ReciprocalSums.Analysis.ShortIntervals.Scale
open Finset Filter ReciprocalSums.CramerModel ReciprocalSums.FourierEstimates ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer ReciprocalSums.Analysis.BilinearSums ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.Diophantine.Literature ReciprocalSums.MeanValues.Lattice
open OAI.Problem337 OAI.Problem337.Vaughan
open scoped ArithmeticFunction ArithmeticFunction.zeta Classical
noncomputable section
namespace ReciprocalSums.Analysis.CorrelationEstimates
set_option autoImplicit false
set_option maxHeartbeats 1400000

/- Generalization of ReciprocalSums.Analysis.BilinearSums.Bilinear23 to kernels depending on both arguments. -/
def mask (H : ℕ) (w : ℕ → ℕ → ℂ) (m n : ℕ) : ℂ := if m*n ≤ H then w m n else 0

/-- No primes, divisor weights or Moebius factors in this correlation. -/
def gram (H U V j : ℕ) (w : ℕ → ℕ → ℂ) : ℝ :=
  let t := Ioc V (H / 2^j)
  ∑ n ∈ t, ∑ k ∈ t, ‖∑ m ∈ VaughanDyadic.shell U H j,
    mask H w m n * (starRingEnd ℂ) (mask H w m k)‖

def bound (H U V j : ℕ) (w : ℕ → ℕ → ℂ) : ℝ :=
  (↑(2^(j+1):ℕ):ℝ) * (1 + Real.log (2^(j+1):ℕ))^3 *
    ((Real.log H)^2 * gram H U V j w)

def block (H U V j : ℕ) (w : ℕ → ℕ → ℂ) :=
  VaughanDyadic.block H U V j (fun m n => (typeIICoefficient U m : ℂ) * (Λ n : ℂ) * w m n)

theorem block_bound (H U V j : ℕ) (w : ℕ → ℕ → ℂ) :
    ‖block H U V j w‖ ^ 2 ≤ bound H U V j w := by
  let s := VaughanDyadic.shell U H j
  let t := Ioc V (H/2^j)
  let a := fun m : ℕ => (typeIICoefficient U m : ℂ)
  let b := fun n : ℕ => (Λ n : ℂ)
  have hb : ∀ n ∈ t, ‖b n‖ ≤ Real.log H := by
    intro n h
    obtain ⟨h1,h2⟩ := mem_Ioc.mp h
    have h0 : 0 < n := by omega
    rw [show b n = (Λ n:ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log
      (by positivity) (Nat.cast_le.mpr (h2.trans (Nat.div_le_self _ _))))
  have he : block H U V j w = ∑ m ∈ s, a m * ∑ n ∈ t, b n * mask H w m n := by
    unfold block VaughanDyadic.block
    refine sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun n _ => ?_
    simp only [mask,a,b,mul_ite,mul_zero,mul_assoc]
  rw [he]
  refine (VaughanBilinear.norm_bilinear_sq_le s t a b (mask H w)).trans ?_
  unfold bound
  refine mul_le_mul (typeII_shell_energy_le H U j) ?_ (by positivity) (by positivity)
  unfold gram
  dsimp only
  rw [Finset.mul_sum]
  refine sum_le_sum fun n hn => ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [sq]
  exact mul_le_mul (hb n hn) (hb k hk) (norm_nonneg _) (Real.log_natCast_nonneg _)

def residual (H U V : ℕ) (w : ℕ → ℕ → ℂ) :=
  ∑ m ∈ Ioc U H, ∑ n ∈ Ioc V (H/m), (typeIICoefficient U m:ℂ) * (Λ n:ℂ) * w m n

theorem residual_bound (H U V : ℕ) (w : ℕ → ℕ → ℂ) :
    ‖residual H U V w‖ ≤ ∑ j ∈ range (Nat.log 2 H + 1), Real.sqrt (bound H U V j w) := by
  unfold residual
  rw [VaughanDyadic.sum_hyperbola_eq_sum_blocks]
  exact (norm_sum_le _ _).trans (sum_le_sum fun j _ => Real.le_sqrt_of_sq_le (block_bound H U V j w))


end ReciprocalSums.Analysis.CorrelationEstimates
