import ReciprocalSums.AnalyticNumberTheory.Uniform
import ReciprocalSums.AnalyticNumberTheory.Phase
import ReciprocalSums.AnalyticNumberTheory.Arcs
import ReciprocalSums.AnalyticNumberTheory.Frequency

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open Finset Filter ReciprocalSums.CramerModel ReciprocalSums.MeanValues.Lattice Conjectures.Goldbach.AnalyticLargeSieve_aux
open scoped Classical
namespace ReciprocalSums.FourierEstimates

theorem major_loss {H q P : ℕ} {β : ℝ} (hH : 1 ≤ H) (hq : 1 ≤ q)
    (hβ : |β| ≤ (P:ℝ)/((q:ℝ)*H)) (hP : 1 ≤ P) :
    1 + 2*Real.pi*H*|β| ≤ (1 + 2*Real.pi)*P := by
  have hH' : 0 < (H:ℝ) := by exact_mod_cast (show 0 < H from hH)
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hP' : 1 ≤ (P:ℝ) := by exact_mod_cast hP
  have h : (H:ℝ)*|β| ≤ P := by
    rw [mul_comm]
    apply (le_div_iff₀ hH').mp
    exact hβ.trans (div_le_div_of_nonneg_left (by positivity) hH'
      (le_mul_of_one_le_left hH'.le hq'))
  rw [mul_assoc (2*Real.pi), add_mul,one_mul]
  exact add_le_add hP' (mul_le_mul_of_nonneg_left h (by positivity))

theorem major_budget {H P A B : ℕ} {β : ℝ}
    (hl : 1 + 2*Real.pi ≤ Real.log H) (hP : (P:ℝ) ≤ (Real.log H)^B)
    (hb : 1 + 2*Real.pi*H*|β| ≤ (1 + 2*Real.pi)*P) :
    H / (Real.log H)^(A+(1+B)) * (1 + 2*Real.pi*H*|β|) ≤ H/(Real.log H)^A := by
  have ht : 0 < Real.log H := lt_of_lt_of_le (by positivity) hl
  calc
    _ ≤ H / (Real.log H)^(A+(1+B)) * (Real.log H * (Real.log H)^B) :=
      mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul hl hP (by positivity) ht.le))
        (by positivity)
    _ = _ := by rw [pow_add, pow_add, pow_one]; field_simp

theorem major (A B : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ Q : ℕ, upper H ≤ Q → Q ≤ z H →
      ∀ P : ℕ, (P:ℝ) ≤ (Real.log H)^B → ∀ t ∈ plainArcs P H,
        ‖∑ n ∈ Ioc 0 H, signal Q n * Ex ((n:ℝ)*t)‖ ≤ H/(Real.log H)^A := by
  filter_upwards [periodic_prefix (A+(1+B)) B, log_eventually (1+2*Real.pi),
    eventually_ge_atTop 1] with H hp hl hH
  intro Q hL hU P hP t ht
  obtain ⟨q,a,hq,hqp,_,_,hβ⟩ := ht
  have hq' := (Nat.cast_le (α:=ℝ)).mpr hqp |>.trans hP
  let β := t - (a:ℝ)/q
  have hf (M : ℕ) (hm : M ≤ H) :
      ‖∑ n ∈ Ioc 0 M, signal Q n * ratPhase q a n‖ ≤ H/(Real.log H)^(A+(1+B)) := by
    simpa only [mul_comm (signal Q _)] using
      hp M hm Q hL hU q hq hq' (ratPhase q a) (ratPhase_norm q a)
  have hs := majorPhase hq a (signal Q) β hf
  rw [show (a:ℝ)/q + β = t by unfold β; ring] at hs
  exact hs.trans (major_budget hl hP (major_loss hH hq hβ (hq.trans hqp)))

end ReciprocalSums.FourierEstimates
end

-- Local integration of results from goldbach-proofs. See THIRD_PARTY.md and third_party/goldbach/LICENSE.
