import AstraCramerSlow
import AstraProfileAdd
import AstraComparisonLog

/-! Concrete logarithmic sizes of the true prime weight and small model,
including their difference and the positive zero extension. -/
open Filter AstraMean.Lattice
noncomputable section
namespace AstraCramer

def theta (n : ℤ) : ℝ := if n.toNat.Prime then Real.log (n.toNat:ℝ) else 0

theorem theta_interval {D : ℕ} (hD : 0 < D) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℤ, n.natAbs ≤ 2*D*X →
      |theta n| ≤ 2*Real.log X := by
  filter_upwards [log_tends.eventually (eventually_ge_atTop (Real.log ((2*D:ℕ):ℝ))),
    log_tends.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1] with X hd hl hx
  intro n hn
  by_cases hp : n.toNat.Prime
  · have hs : (n.toNat:ℝ) ≤ ((2*D*X:ℕ):ℝ) := by
      exact_mod_cast (show n.toNat ≤ 2*D*X by omega)
    have he := Real.log_le_log (Nat.cast_pos.mpr hp.pos) hs
    rw [Nat.cast_mul (2*D) X,Real.log_mul (by positivity) (by positivity)] at he
    rw [theta,ite_eq_left hp,abs_of_nonneg (Real.log_natCast_nonneg _)]
    linarith
  · rw [theta,ite_eq_right hp,abs_zero]
    linarith

theorem positive_bound {D X : ℕ} (hl : 2 ≤ Real.log X) (f : ℤ → ℝ)
    (hf : ∀ n : ℤ, n.natAbs ≤ 2*D*X → |f n| ≤ 2*(Real.log X)^2) :
    logBound D X (positive f) := by
  intro n hn
  have hh : 0 < Real.log X := by linarith
  unfold positive
  split
  · rw [Complex.norm_real,Real.norm_eq_abs]
    have he : 2*(Real.log X)^2 ≤ (Real.log X)^3 := by
      nlinarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg (Real.log X))]
    exact (hf n hn).trans he
  · rw [norm_zero]
    positivity

theorem prime_weights_bound {D : ℕ} (hD : 0 < D) (B : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ z : ℕ, z ≤ lower B X →
      logBound D X (positive theta) ∧ logBound D X (positive (model z)) ∧
        logBound D X (residual theta z) := by
  filter_upwards [theta_interval hD,model_bound B,
    log_tends.eventually (eventually_ge_atTop 2)] with X ht hm hl
  intro z hz
  have hh : 2*Real.log X ≤ (Real.log X)^2 := by nlinarith
  have hi := sq_nonneg (Real.log X)
  refine ⟨positive_bound hl _ (fun n hn => ?_),positive_bound hl _ (fun n _ => ?_),
    positive_bound hl _ (fun n hn => ?_)⟩
  · exact (ht n hn).trans (by linarith)
  · exact (hm z hz n).trans (by linarith)
  · refine (abs_sub _ _).trans ?_
    linarith only [ht n hn,hm z hz n,hh]

end AstraCramer
#check AstraCramer.prime_weights_bound
#print axioms AstraCramer.theta_interval
#print axioms AstraCramer.prime_weights_bound
