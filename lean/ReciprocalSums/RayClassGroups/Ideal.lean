import ReciprocalSums.ScalarActions.Square

/-!
# Extracting prime-power ideals from a norm identity
-/
noncomputable section
namespace ReciprocalSums.RayClassGroups
open Ideal IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical
variable {A B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
    {I J : Ideal A} {k : ℕ}

def weight (v : HeightOneSpectrum A) (I : Ideal A) : ℕ :=
  (normalizedFactors I).count v.asIdeal

theorem weight_pow (v : HeightOneSpectrum A) (I : Ideal A) (n : ℕ) :
    weight v (I^n)=n*weight v I := by
  rw [weight,weight,normalizedFactors_pow,Multiset.count_nsmul]

theorem weight_mul (v : HeightOneSpectrum A) (hi : I≠0) (hj : J≠0) :
    weight v (I*J)=weight v I+weight v J := by
  rw [weight,weight,weight,normalizedFactors_mul hi hj,Multiset.count_add]

theorem ideal_root (hi : I≠0)
    (h : ∀ v : HeightOneSpectrum A, (2^k:ℕ)∣weight v I) :
    ∃ J : Ideal A, I=J^(2^k) := by
  induction k generalizing I with
  | zero => exact ⟨I,by simp⟩
  | succ k ih =>
    have hd (v : HeightOneSpectrum A) : (2:ℕ)∣weight v I :=
      dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero k)) (h v)
    obtain ⟨J,hj⟩ := ReciprocalSums.Arithmetic.Scalar.ideal_square hi hd
    have hj' : J≠0 := by rintro rfl;rw [zero_pow (by decide : 2≠0)] at hj;contradiction
    have hd' (v : HeightOneSpectrum A) : (2^k:ℕ)∣weight v J := by
      specialize h v
      rw [pow_succ',hj,weight_pow] at h
      exact (mul_dvd_mul_iff_left (by decide : (2:ℕ)≠0)).mp h
    obtain ⟨U,hU⟩ := ih hj' hd'
    exact ⟨U,by rw [hj,hU,←pow_mul,pow_succ]⟩

theorem ideal_pow_cancel {n : ℕ} (hn : n≠0) (h : I^n=J^n) : I=J := by
  by_cases hi : I=0
  · rw [hi,zero_pow hn] at h
    exact hi.trans (eq_zero_of_pow_eq_zero h.symm).symm
  have hj : J≠0 := fun hJ => pow_ne_zero n hi (h.trans (by rw [hJ,zero_pow hn]))
  have he : normalizedFactors I=normalizedFactors J := by
    ext p
    have ht := congrArg (fun x => (normalizedFactors x).count p) h
    simp only [normalizedFactors_pow,Multiset.count_nsmul] at ht
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn) ht
  rw [←associated_iff_eq.mp (prod_normalizedFactors hi),he,
    associated_iff_eq.mp (prod_normalizedFactors hj)]

variable [Algebra A B] [Module.IsTorsionFree A B]

theorem weight_above (v : HeightOneSpectrum A) (w : HeightOneSpectrum B)
    [w.asIdeal.LiesOver v.asIdeal] (he : w.asIdeal.ramificationIdx A=1)
    (hi : I≠0) :
    weight w (I.map (algebraMap A B))=weight v I := by
  have h := Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul
    hi v.prime.irreducible w.prime.irreducible w.ne_bot
  rw [ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot,
    he,Nat.cast_one,one_mul,
    emultiplicity_eq_count_normalizedFactors w.prime.irreducible (map_ne_bot_of_ne_bot hi),
    emultiplicity_eq_count_normalizedFactors v.prime.irreducible hi,
    normalize_eq,normalize_eq] at h
  unfold weight
  exact_mod_cast h

theorem root_off_pair [Module.Finite A B] {Q : Ideal B} {R : HeightOneSpectrum A}
    (hi : I≠0) (h : I.map (algebraMap A B)=Q^(2^k))
    (hun : ∀ v : HeightOneSpectrum A, v≠R → Algebra.IsUnramifiedIn B v.asIdeal)
    (hR : (2^k:ℕ)∣weight R I) :
    ∃ J : Ideal A, I=J^(2^k) := by
  refine ideal_root hi ?_
  intro v
  by_cases hv : v=R
  · exact hv.symm ▸ hR
  have : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  obtain ⟨P,hP,ho⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S:=B) v.asIdeal
  let w : HeightOneSpectrum B := ⟨P,hP.isPrime,Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
  have : w.asIdeal.LiesOver v.asIdeal := ho
  rw [←weight_above v w ((hun v hv).ramificationIdx_eq_one ho) hi,h,weight_pow]
  exact dvd_mul_right _ _

end ReciprocalSums.RayClassGroups
