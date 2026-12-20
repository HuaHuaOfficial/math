import ReciprocalSums.Analysis.BilinearSums.Nil
import ReciprocalSums.AnalyticNumberTheory.Minor
open Finset Filter ReciprocalSums.CramerModel ReciprocalSums.FourierEstimates ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer ReciprocalSums.Diophantine.Literature ReciprocalSums.MeanValues.Lattice
open OAI.Problem337.Vaughan
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta Classical
noncomputable section
namespace ReciprocalSums.Analysis.BilinearSums
set_option autoImplicit false
set_option maxHeartbeats 1400000

def model (H : ℕ) (w : ℕ → ℂ) :=
  ∑ n ∈ Ioc 0 H, (rawCramer (upper H) n : ℂ) * w n

def first (H U : ℕ) (w : ℕ → ℂ) :=
  ∑ a ∈ Ioc 0 (min U H), ((μ a : ℝ) : ℂ) *
    ∑ b ∈ Ioc 0 (H/a), (Real.log b : ℂ) * w (a*b)

def second (H U V : ℕ) (w : ℕ → ℂ) :=
  ∑ a ∈ Ioc 0 (min (U*V) H), (typeICoefficient U V a : ℂ) *
    ∑ b ∈ Ioc 0 (H/a), w (a*b)

def bilinear (H U V : ℕ) (w : ℕ → ℂ) :=
  ∑ d ∈ (hyperbola H).filter (fun d => U < d.1 ∧ V < d.2),
    (typeIICoefficient U d.1 : ℂ) * (Λ d.2 : ℂ) * w (d.1*d.2)

def combined (H U V : ℕ) (w : ℕ → ℂ) :=
  first H U w - second H U V w - model H w + bilinear H U V w

theorem mangoldt_error {H : ℕ} (hp : 1 ≤ H) (w : ℕ → ℂ) (hw : ∀ n ∈ Ioc 0 H, ‖w n‖ ≤ 1) :
    ‖weightedSum (Ioc 0 H) w Λ - model H w - pair H w‖ ≤ 2 * Real.sqrt H * Real.log H := by
  let v := fun k : ℕ => if k.Prime then Real.log (k:ℝ) else 0
  have hn (k : ℕ) : 0 ≤ Λ k - v k := by
    by_cases hk : k.Prime <;> simp [v,hk,ArithmeticFunction.vonMangoldt_apply_prime]
  have he : weightedSum (Ioc 0 H) w Λ - model H w - pair H w =
      ∑ n ∈ Ioc 0 H, ((Λ n - v n : ℝ):ℂ) * w n := by
    unfold OAI.Problem337.Vaughan.weightedSum model pair
    rw [←sum_sub_distrib,←sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    simp only [signal,Pi.sub_apply,Complex.ofReal_sub,symmetricPrime,Int.natAbs_natCast,v]
    ring
  rw [he]
  calc
    _ ≤ ∑ n ∈ Ioc 0 H, ‖((Λ n - v n : ℝ):ℂ) * w n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Ioc 0 H, (Λ n - v n) := by
      refine sum_le_sum fun n h => ?_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn _)]
      exact mul_le_of_le_one_right (hn _) (hw _ h)
    _ = Chebyshev.psi H - Chebyshev.theta H := by
      simp [Chebyshev.psi,Chebyshev.theta,v,sum_filter,sum_sub_distrib]
    _ ≤ _ := Chebyshev.psi_sub_theta_le (by exact_mod_cast hp)

theorem vaughan_error :
    ∀ᶠ H : ℕ in atTop, ∀ (w : ℕ → ℂ), (∀ n ∈ Ioc 0 H, ‖w n‖ ≤ 1) →
    ∀ U V : ℕ, V ≤ H.sqrt →
    ‖pair H w - combined H U V w‖ ≤ 3 * ((H:ℝ)/R H) := by
  filter_upwards [prices,eventually_ge_atTop 1] with H hprice hp
  intro w hw U V hv
  have hi := weighted_identity (Ioc 0 H) w U V
  rw [first_typeI_eq_sum,second_typeI_eq_sum,typeII_eq_hyperbola] at hi
  have he : pair H w - combined H U V w =
      weightedSum (Ioc 0 H) w (shortPart V Λ) -
        (weightedSum (Ioc 0 H) w Λ - model H w - pair H w) := by
    rw [hi]
    unfold combined first second bilinear
    ring
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_short_vonMangoldt_sum_le H V w hw)
    (mangoldt_error hp w hw)).trans ?_)
  let P := ((H.sqrt+1)*(Nat.log 2 H+1):ℕ)
  have hS : H.sqrt+1 ≤ P := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hs : Real.sqrt H ≤ (P:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨Nat.cast_nonneg _,by exact_mod_cast ((Nat.lt_succ_sqrt' H).le.trans
      (Nat.pow_le_pow_left hS 2))⟩
  have hV : Real.log V ≤ Real.log H := by
    by_cases h : V = 0
    · simpa [h] using Real.log_natCast_nonneg H
    · exact Real.log_le_log (by positivity) (Nat.cast_le.mpr (hv.trans (Nat.sqrt_le_self _)))
  have hvp : (V:ℝ) ≤ P := by exact_mod_cast (show V ≤ P by omega)
  have ht := Real.log_natCast_nonneg H
  have ht' := Real.log_natCast_nonneg V
  have hb : (P:ℝ)*Real.log H ≤ H / R H := hprice
  nlinarith only [hb,mul_le_mul hvp hV ht' (Nat.cast_nonneg _),
    mul_le_mul_of_nonneg_right hs ht]

end ReciprocalSums.Analysis.BilinearSums
