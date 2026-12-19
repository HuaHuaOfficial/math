import ReciprocalSums.IdealSieve.IdealCount

/-! Prime ideals over a rational prime. -/
noncomputable section
namespace ReciprocalSums.Frobenius
open Ideal NumberField
open scoped Classical
variable {K : Type*} [Field K] [NumberField K]

def below (P : Ideal (𝓞 K)) : ℕ := absNorm (under ℤ P)

theorem below_prime {P : Ideal (𝓞 K)} (h : Prime P) : (below P).Prime := by
  have : P.IsPrime := isPrime_of_prime h
  have : NeZero P := ⟨h.ne_zero⟩
  exact Nat.absNorm_under_prime P

theorem below_pow {P : Ideal (𝓞 K)} (h : Prime P) :
    below P ^ P.inertiaDeg ℤ = absNorm P := by
  have : P.IsPrime := isPrime_of_prime h
  exact absNorm_pow_inertiaDeg (under ℤ P) P

theorem below_eq_under {P : Ideal (𝓞 K)} (h : Prime P) :
    span {(below P : ℤ)} = under ℤ P := by
  have h' : (absNorm (under ℤ P)).Prime := below_prime h
  simpa only [below, Algebra.algebraMap_self, Ideal.comap_id] using
    Ideal.span_singleton_absNorm h'

theorem card_fiber {s : Finset (Ideal (𝓞 K))} {p : ℕ}
    (hs : ∀ P ∈ s, Prime P ∧ below P = p) : s.card ≤ Module.finrank ℤ (𝓞 K) := by
  rcases s.eq_empty_or_nonempty with rfl|⟨Q,hQ⟩
  · simp
  let q := under ℤ Q
  have : Q.IsPrime := isPrime_of_prime (hs Q hQ).1
  have hq : q.IsPrime := by unfold q; infer_instance
  have : q.IsMaximal := hq.isMaximal (Ideal.under_ne_bot ℤ (hs Q hQ).1.ne_zero)
  have hm : ∀ P ∈ s, P ∈ q.primesOver (𝓞 K) := by
    intro P hp
    refine ⟨isPrime_of_prime (hs P hp).1, (liesOver_iff _ _).mpr ?_⟩
    unfold q
    rw [← below_eq_under (hs Q hQ).1, ← below_eq_under (hs P hp).1,
      (hs Q hQ).2, (hs P hp).2]
  let f : s → q.primesOver (𝓞 K) := fun P ↦ ⟨P.val, hm _ P.property⟩
  have hf : Function.Injective f :=
    fun P Q hh ↦ Subtype.ext (congrArg (fun R : q.primesOver (𝓞 K) ↦ R.val) hh)
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe] at hcard
  refine le_trans hcard ?_
  rw [← sum_ramification_inertia_eq_finrank q (𝓞 K)]
  calc
    _ = ∑ _ : q.primesOver (𝓞 K), (1:ℕ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun P _ ↦ by
      have : P.val.IsPrime := P.property.1
      exact Nat.succ_le_of_lt (Nat.mul_pos (ramificationIdx_pos ℤ P.val)
        (inertiaDeg_pos P.val ℤ))

end ReciprocalSums.Frobenius
