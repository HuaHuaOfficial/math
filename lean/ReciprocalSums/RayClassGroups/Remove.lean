import ReciprocalSums.RayClassGroups.Root

/-!
# Removing all prime factors outside the exceptional prime

If the extended norm is an m-th ideal power and the extension is
unramified away from R, its base ideal is R^a times an m-th power.
-/
noncomputable section
namespace ReciprocalSums.RayClassGroups
open Ideal IsDedekindDomain ReciprocalSums.QuadraticOrders UniqueFactorizationMonoid
open scoped Classical
variable {A B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
    [Algebra A B] [Module.IsTorsionFree A B] [Module.Finite A B]
    {R : HeightOneSpectrum A} {k : ℕ} {I J : Ideal A} {x : B}

theorem weight_factor (R : HeightOneSpectrum A) (hi : I≠0) :
    ∃ J : Ideal A, I=R.asIdeal^(weight R I)*J ∧ weight R J=0 := by
  have hh : R.asIdeal^(weight R I)∣I := by
    rw [dvd_iff_normalizedFactors_le_normalizedFactors
      (pow_ne_zero _ R.prime.ne_zero) hi,normalizedFactors_pow,
      normalizedFactors_irreducible R.prime.irreducible,normalize_eq,Multiset.le_iff_count]
    intro p
    by_cases he : p=R.asIdeal
    · subst p
      simp [weight]
    simp [he]
  obtain ⟨J,hJ⟩ := hh
  have hj : J≠0 := fun h => hi (by rw [hJ,h,mul_zero])
  refine ⟨J,hJ,?_⟩
  have ht := congrArg (weight R) hJ
  rw [weight_mul R (pow_ne_zero _ R.prime.ne_zero) hj,weight_pow,
    show weight R R.asIdeal=1 by
      rw [weight,normalizedFactors_irreducible R.prime.irreducible,normalize_eq];simp] at ht
  omega

theorem extract_except (hi : I≠0) (h : I.map (algebraMap A B)=(span {x})^(2^k))
    (hun : ∀ v : HeightOneSpectrum A, v≠R → Algebra.IsUnramifiedIn B v.asIdeal) :
    ∃ J : Ideal A, J≠0 ∧ I=R.asIdeal^(weight R I)*J^(2^k) := by
  obtain ⟨J,hJ,hR⟩ := weight_factor R hi
  have hj : J≠0 := fun h => hi (by rw [hJ,h,mul_zero])
  have hdiv (v : HeightOneSpectrum A) : 2^k ∣ weight v J := by
    by_cases hv : v=R
    · rw [hv,hR];exact dvd_zero _
    have : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
    obtain ⟨P,hP,ho⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S:=B) v.asIdeal
    let w : HeightOneSpectrum B := ⟨P,hP.isPrime,Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
    have : w.asIdeal.LiesOver v.asIdeal := ho
    have he := weight_above v w ((hun v hv).ramificationIdx_eq_one ho) hi
    have ne : v.asIdeal≠R.asIdeal := fun e => hv (HeightOneSpectrum.ext e)
    have hz : weight v R.asIdeal=0 := by
      rw [weight,normalizedFactors_irreducible R.prime.irreducible,normalize_eq]
      simp [ne]
    rw [h,weight_pow,hJ,weight_mul v (pow_ne_zero _ R.prime.ne_zero) hj,
      weight_pow,hz,mul_zero,zero_add] at he
    exact ⟨_,he.symm⟩
  obtain ⟨U,hU⟩ := ideal_root hj hdiv
  refine ⟨U,?_,by rw [←hU];exact hJ⟩
  intro hz
  rw [hz,zero_pow (by positivity : (2:ℕ)^k≠0)] at hU
  exact hj hU

end ReciprocalSums.RayClassGroups
