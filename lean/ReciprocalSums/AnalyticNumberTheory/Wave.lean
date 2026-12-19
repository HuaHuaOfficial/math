import ReciprocalSums.AnalyticNumberTheory.Signal
import ReciprocalSums.AnalyticNumberTheory.Frequency
set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset Filter ReciprocalSums.CramerModel ReciprocalSums.Diophantine.Literature G5.RootBonferroni
open Conjectures.Goldbach.AnalyticLargeSieve_aux
open scoped Classical
noncomputable section
namespace ReciprocalSums.FourierEstimates

def dSum (H d : ℕ) (t : ℝ) :=
  ∑ n ∈ Ioc 0 H, if d ∣ n then Ex ((n:ℝ)*t) else 0

def truncWave (H Q L : ℕ) (t : ℝ) :=
  ∑ n ∈ Ioc 0 H, Ex ((n:ℝ)*t) *
    ((subsetTruncation Q.primesLE (fun p => p ∣ n) L : ℝ) : ℂ)

theorem wave_expand (H Q L : ℕ) (t : ℝ) :
    truncWave H Q L t =
    ∑ k ∈ range (L+1), (-1 : ℂ)^k * ∑ s ∈ Q.primesLE.powersetCard k,
      dSum H (∏ p ∈ s, p) t := by
  unfold truncWave dSum
  have hP : ∀ p ∈ Q.primesLE, Nat.Prime p := fun p hp => (Nat.mem_primesLE.mp hp).2
  classical
  simp only [G5.RootBonferroni.subsetTruncation, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  refine sum_congr rfl fun n _ => ?_
  have hi : (∀ p ∈ s, p ∣ n) ↔ (∏ p ∈ s, p) ∣ n := by
    refine ⟨Finset.prod_primes_dvd n (fun p hp =>
      Nat.prime_iff.mp (hP p ((mem_powersetCard.mp hs).1 hp))), ?_⟩
    intro h p hp
    exact dvd_trans (Finset.dvd_prod_of_mem (fun i => i) hp) h
  by_cases h : (∏ p ∈ s, p) ∣ n
  · rw [ite_eq_left (hi.mpr h), ite_eq_left h, Complex.ofReal_one, mul_one, mul_comm]
  · simp [mt hi.mp h, h]


theorem wave_bound {H Q L D : ℕ} (hQ : 0 < Q) (hD : Q^L ≤ D) (t : ℝ) :
    ‖truncWave H Q L t‖ ≤ ∑ d ∈ Icc 1 D, ‖dSum H d t‖ := by
  rw [wave_expand]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  refine (sum_le_sum fun k _ => norm_sum_le _ _).trans ?_
  let T := (range (L+1)).sigma fun k => Q.primesLE.powersetCard k
  let f (v : Σ _ : ℕ, Finset ℕ) := ∏ p ∈ v.2, p
  have hs {v} (hv : v ∈ T) : v.2 ⊆ Q.primesLE ∧ v.2.card = v.1 :=
    mem_powersetCard.mp (mem_sigma.mp hv).2
  have he {v} (hv : v ∈ T) : (f v).primeFactors = v.2 :=
    Nat.primeFactors_prod fun p hp => (Nat.mem_primesLE.mp ((hs hv).1 hp)).2
  have hi : Set.InjOn f T := by
    rintro ⟨i,s⟩ hi ⟨j,r⟩ hj h
    have hsr : s = r := (he hi).symm.trans ((congrArg Nat.primeFactors h).trans (he hj))
    have hij : i = j := (hs hi).2.symm.trans ((congrArg card hsr).trans (hs hj).2)
    rw [hij,hsr]
  have hsub : T.image f ⊆ Icc 1 D := by
    intro d hd
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hd
    apply mem_Icc.mpr
    constructor
    · exact prod_pos (fun p hp => (Nat.mem_primesLE.mp ((hs hv).1 hp)).2.pos)
    · calc
        _ ≤ ∏ _p ∈ v.2, Q := Finset.prod_le_prod fun p hp => (Nat.mem_primesLE.mp ((hs hv).1 hp)).1
        _ = Q^v.1 := by rw [prod_const,(hs hv).2]
        _ ≤ _ := (Nat.pow_le_pow_right hQ (Nat.le_of_lt_succ
            (mem_range.mp (mem_sigma.mp hv).1))).trans hD
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _))
  rw [sum_image hi]
  unfold T f
  rw [sum_sigma]

end ReciprocalSums.FourierEstimates
end

-- Local integration of results from goldbach-proofs. See THIRD_PARTY.md and third_party/goldbach/LICENSE.
