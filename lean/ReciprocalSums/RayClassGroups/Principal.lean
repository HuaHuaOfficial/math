import ReciprocalSums.RayClassGroups.Remove

/-!
# Clearing invariant prime factors while preserving a cyclic lift
-/
noncomputable section
namespace ReciprocalSums.RayClassGroups
open Ideal IsDedekindDomain ReciprocalSums.QuadraticOrders
open scoped Classical
variable {A B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
    [Algebra A B] [Module.IsTorsionFree A B] [Module.Finite A B]
    {R : HeightOneSpectrum A} {k : ℕ} {I : Ideal A} {x : B} {π : A}

theorem pow_cancel_dvd {I J : Ideal A} (h : I^(2^k)∣J^(2^k)) : I∣J := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ,pow_mul,pow_mul] at h
    exact ih (cancel_square_dvd h)

variable [Fintype (ClassGroup A)]
theorem principal_clear (hi : I≠0) (hx : x≠0)
    (h : I.map (algebraMap A B)=(span {x})^(2^k))
    (hun : ∀ v : HeightOneSpectrum A, v≠R → Algebra.IsUnramifiedIn B v.asIdeal)
    (hπ : R.asIdeal ^ Fintype.card (ClassGroup A)=span {π}) :
    ∃ (b : A) (θ : B), θ≠0 ∧ algebraMap A B b≠0 ∧
      x ^ Fintype.card (ClassGroup A)=algebraMap A B b*θ ∧
      θ∣(algebraMap A B π)^(weight R I) := by
  let m : ℕ := 2^k
  let l := Fintype.card (ClassGroup A)
  obtain ⟨J,hj,hJ⟩ := extract_except hi h hun
  obtain ⟨b,hb⟩ := power_generator hj
  have he : (span {x^l})^m = (span {algebraMap A B b})^m *
      span {(algebraMap A B π)^(weight R I)} := by
    have h1 : I^l = (span {b})^m*(span {π})^(weight R I) := by
      nth_rw 1 [hJ]
      rw [mul_pow,pow_right_comm R.asIdeal,pow_right_comm J,show R.asIdeal^l=span {π} from hπ,
        show J^l=span {b} from hb,mul_comm]
    have h2 := congrArg (Ideal.map (algebraMap A B)) h1
    rw [Ideal.map_pow,h,pow_right_comm (span {x}),Ideal.map_mul,
      Ideal.map_pow,Ideal.map_pow,Ideal.map_span,Ideal.map_span,
      Set.image_singleton,Set.image_singleton] at h2
    rw [←span_singleton_pow,←span_singleton_pow]
    exact h2
  have hb' : span {algebraMap A B b} ∣ span {x^l} :=
    pow_cancel_dvd (k:=k) ⟨_,he⟩
  obtain ⟨θ,hθ⟩ := span_singleton_le_span_singleton.mp (Ideal.dvd_iff_le.mp hb')
  have ht : algebraMap A B b≠0 ∧ θ≠0 := mul_ne_zero_iff.mp
    (hθ ▸ pow_ne_zero l hx)
  refine ⟨b,θ,ht.2,ht.1,hθ,?_⟩
  rw [hθ,←span_singleton_mul_span_singleton,mul_pow] at he
  have hh := mul_left_cancel₀ (pow_ne_zero m (mt span_singleton_eq_bot.mp ht.1)) he
  rw [←span_singleton_le_span_singleton,←Ideal.dvd_iff_le,←hh]
  exact dvd_pow_self _ (by unfold m;positivity)

end ReciprocalSums.RayClassGroups
