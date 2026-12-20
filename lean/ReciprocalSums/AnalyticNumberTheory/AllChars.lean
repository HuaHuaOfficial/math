import ReciprocalSums.AnalyticNumberTheory.SWBridge

noncomputable section
open Finset Filter ReciprocalSums.Diophantine.Literature ReciprocalSums.AnalyticEstimates OAI.LargePrimeGaps
open scoped Classical
namespace ReciprocalSums.FourierEstimates

theorem principal_iff {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q) :
    χ.primitiveCharacter = 1 ↔ χ = 1 := by
  let : NeZero q := ⟨hq.ne'⟩
  constructor
  · intro h
    have hh := χ.changeLevel_primitiveCharacter
    rwa [h, map_one, eq_comm] at hh
  · rintro rfl
    exact DirichletCharacter.primitiveCharacter_one

theorem primeError_change (N : ℕ) {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q) :
    ‖primeError N χ - primeError N χ.primitiveCharacter‖ ≤ Real.log q := by
  unfold primeError
  rw [principal_iff hq χ, sub_sub_sub_cancel_right, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, if n ∈ q.primeFactors then Real.log n else 0 := by
      apply sum_le_sum
      intro n _
      rw [← sub_mul, norm_mul]
      by_cases hp : n.Prime
      · by_cases hd : n ∣ q
        · have hn : ¬ n.Coprime q := by rwa [hp.coprime_iff_not_dvd, not_not]
          rw [ite_eq_left (hp.mem_primeFactors hd hq.ne'), χ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),
            zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs]
          simp only [symmetricPrime, Int.natAbs_natCast, ite_eq_left hp, abs_of_nonneg (Real.log_natCast_nonneg n)]
          exact mul_le_of_le_one_left (Real.log_natCast_nonneg n) (χ.primitiveCharacter.norm_le_one _)
        · have he := changeLevel_natCast χ.primitiveCharacter χ.conductor_dvd_level
            (hp.coprime_iff_not_dvd.mpr hd)
          rw [χ.changeLevel_primitiveCharacter] at he
          rw [he, sub_self, norm_zero, zero_mul]
          split <;> first | exact le_rfl | exact Real.log_natCast_nonneg n
      · simp [symmetricPrime,hp,Nat.mem_primeFactors]
    _ ≤ ∑ n ∈ q.primeFactors, Real.log n := by
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun _ hn => (mem_filter.mp hn).2)
        (fun n _ _ => Real.log_natCast_nonneg n)
    _ ≤ Real.log q := by
      have hne (n : ℕ) (hn : n ∈ q.primeFactors) : (n : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hn).ne_zero
      rw [← Real.log_prod hne, ← Nat.cast_prod]
      have hp : 0 < ∏ p ∈ q.primeFactors, p :=
        prod_pos fun _ hn => (Nat.prime_of_mem_primeFactors hn).pos
      exact Real.log_le_log (by exact_mod_cast hp)
        (Nat.cast_le.mpr (Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)))

theorem conductorSW (A : ℕ) (B : ℝ) (hB : 0 < B) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0 < q → Real.log q ≤ N / (Real.log N)^(A+1) →
      ∀ χ : DirichletCharacter ℂ q, (χ.conductor:ℝ) ≤ (Real.log N)^B →
        ‖primeError N χ‖ ≤ N / (Real.log N)^A := by
  filter_upwards [primeSW (A+1) B hB, ReciprocalSums.MeanValues.Lattice.log_eventually 2] with N hp hl
  intro q hq hsize χ hcond
  have ht : 0 < Real.log N := by linarith
  have hd := hp χ.conductor (Nat.pos_of_dvd_of_pos χ.conductor_dvd_level hq)
    hcond χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
  calc
    _ ≤ ‖primeError N χ - primeError N χ.primitiveCharacter‖ +
        ‖primeError N χ.primitiveCharacter‖ := norm_le_norm_sub_add _ _
    _ ≤ _ := add_le_add ((primeError_change N hq χ).trans hsize) hd
    _ = 2*N / (Real.log N)^(A+1) := by rw [←add_div]; ring
    _ ≤ Real.log N * N / (Real.log N)^(A+1) := by gcongr
    _ = _ := by rw [pow_succ]; field_simp

theorem allCharsSW (A : ℕ) (B : ℝ) (hB : 0 < B) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0 < q → (q:ℝ) ≤ (Real.log N)^B →
      ∀ χ : DirichletCharacter ℂ q, ‖primeError N χ‖ ≤ N / (Real.log N)^A := by
  filter_upwards [conductorSW A B hB, ReciprocalSums.MeanValues.Lattice.log_eventually 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_log_rpow_le_rpow
      (B+((A+1:ℕ):ℝ)) (by norm_num : (0:ℝ)<1))] with N hp hl hpow
  intro q hq hlog χ
  have ht : 0 < Real.log N := by linarith
  refine hp q hq ?_ χ ((Nat.cast_le.mpr (Nat.le_of_dvd hq χ.conductor_dvd_level)).trans hlog)
  refine (Real.log_le_self (Nat.cast_nonneg q)).trans (hlog.trans ?_)
  rw [le_div_iff₀ (by positivity), ← Real.rpow_natCast, ← Real.rpow_add ht]
  simpa only [Real.rpow_one] using hpow

theorem nonunitPrime (N : ℕ) {q : ℕ} (hq : 0 < q) :
    (∑ n ∈ (Ioc 0 N).filter (fun n : ℕ => ¬ IsUnit (n : ZMod q)),
      ‖(ReciprocalSums.Diophantine.Literature.symmetricPrime n : ℂ)‖) ≤ Real.log q := by
  calc
    _ ≤ ∑ n ∈ (Ioc 0 N).filter (fun n : ℕ => ¬ IsUnit (n : ZMod q)),
          if n ∈ q.primeFactors then Real.log n else 0 := by
      apply sum_le_sum
      intro n hn
      have hu := (mem_filter.mp hn).2
      by_cases hp : n.Prime
      · rw [ZMod.isUnit_iff_coprime, hp.coprime_iff_not_dvd, not_not] at hu
        rw [ite_eq_left (hp.mem_primeFactors hu hq.ne'), Complex.norm_real, Real.norm_eq_abs]
        simp [symmetricPrime,hp,abs_of_nonneg (Real.log_natCast_nonneg n)]
      · simp [symmetricPrime,hp,Nat.mem_primeFactors]
    _ ≤ ∑ n ∈ q.primeFactors, Real.log n := by
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun _ hn => (mem_filter.mp hn).2)
        (fun n _ _ => Real.log_natCast_nonneg n)
    _ ≤ Real.log q := by
      have hne (n : ℕ) (hn : n ∈ q.primeFactors) : (n : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hn).ne_zero
      rw [← Real.log_prod hne, ← Nat.cast_prod]
      have hp : 0 < ∏ p ∈ q.primeFactors, p :=
        prod_pos fun _ hn => (Nat.prime_of_mem_primeFactors hn).pos
      exact Real.log_le_log (by exact_mod_cast hp)
        (Nat.cast_le.mpr (Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)))

end ReciprocalSums.FourierEstimates


-- Local integration of results from goldbach-proofs. See THIRD_PARTY.md and third_party/goldbach/LICENSE.
