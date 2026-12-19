import ReciprocalSums.Analysis.BilinearSums.Vaughan
open Finset Filter ReciprocalSums.CramerModel ReciprocalSums.FourierEstimates ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer ReciprocalSums.Diophantine.Literature ReciprocalSums.MeanValues.Lattice
open OAI.Problem337 OAI.Problem337.Vaughan
open scoped ArithmeticFunction Classical
noncomputable section
namespace ReciprocalSums.Analysis.BilinearSums
set_option autoImplicit false
set_option maxHeartbeats 1400000

def mask (H : ℕ) (w : ℕ → ℂ) (m n : ℕ) : ℂ := if m*n ≤ H then w (m*n) else 0

/-- No primes, divisor weights or Moebius factors in this correlation. -/
def correlations (H U V j : ℕ) (w : ℕ → ℂ) : ℝ :=
  let t := Ioc V (H / 2^j)
  ∑ n ∈ t, ∑ k ∈ t, ‖∑ m ∈ VaughanDyadic.shell U H j,
    mask H w m n * (starRingEnd ℂ) (mask H w m k)‖

def energy (H U V j : ℕ) (w : ℕ → ℂ) : ℝ :=
  (↑(2^(j+1):ℕ):ℝ) * (1 + Real.log (2^(j+1):ℕ))^3 *
    ((Real.log H)^2 * correlations H U V j w)

theorem block_bound (H U V j : ℕ) (w : ℕ → ℂ) :
    ‖typeIIBlock H U V j w‖ ^ 2 ≤ energy H U V j w := by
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
  have he : typeIIBlock H U V j w = ∑ m ∈ s, a m * ∑ n ∈ t, b n * mask H w m n := by
    unfold typeIIBlock VaughanDyadic.block
    refine sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun n _ => ?_
    simp only [mask,a,b,mul_ite,mul_zero,mul_assoc]
  rw [he]
  refine (VaughanBilinear.norm_bilinear_sq_le s t a b (mask H w)).trans ?_
  unfold energy
  refine mul_le_mul (typeII_shell_energy_le H U j) ?_ (by positivity) (by positivity)
  unfold correlations
  dsimp only
  rw [Finset.mul_sum]
  refine sum_le_sum fun n hn => ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [sq]
  exact mul_le_mul (hb n hn) (hb k hk) (norm_nonneg _) (Real.log_natCast_nonneg _)

theorem bilinear_bound (H U V : ℕ) (w : ℕ → ℂ) :
    ‖bilinear H U V w‖ ≤ ∑ j ∈ range (Nat.log 2 H + 1), Real.sqrt (energy H U V j w) := by
  unfold bilinear
  rw [←typeII_eq_hyperbola,typeII_eq_sum_dyadic_blocks]
  exact (norm_sum_le _ _).trans (sum_le_sum fun j _ => Real.le_sqrt_of_sq_le (block_bound H U V j w))

def bill (H U V : ℕ) (w : ℕ → ℂ) : ℝ :=
  ‖first H U w - second H U V w - model H w‖ +
    ∑ j ∈ range (Nat.log 2 H + 1), Real.sqrt (energy H U V j w)

theorem charge :
    ∀ᶠ H : ℕ in atTop, ∀ (w : ℕ → ℂ), (∀ n ∈ Ioc 0 H, ‖w n‖ ≤ 1) →
    ∀ U V : ℕ, V ≤ H.sqrt →
    ‖pair H w‖ ≤ bill H U V w + 3 * ((H:ℝ)/R H) := by
  filter_upwards [vaughan_error] with H hh
  intro w hw U V hv
  have ht : ‖combined H U V w‖ ≤ bill H U V w :=
    (norm_add_le _ _).trans (add_le_add le_rfl (bilinear_bound H U V w))
  linarith only [ht,hh w hw U V hv,norm_le_norm_sub_add (pair H w) (combined H U V w)]
end ReciprocalSums.Analysis.BilinearSums
