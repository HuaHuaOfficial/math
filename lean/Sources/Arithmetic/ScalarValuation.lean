import Mathlib

/-!
# Reading Mathlib's scalar Selmer condition on integral representatives
-/
noncomputable section
namespace AstraScalar
open Ideal IsDedekindDomain HeightOneSpectrum UniqueFactorizationMonoid
open scoped nonZeroDivisors WithZero Classical
variable {A : Type*} [CommRing A] [IsDedekindDomain A]
    {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K]

abbrev Squares (K : Type*) [Field K] := (powMonoidHom 2 : Kˣ →* Kˣ).range
abbrev Classes (K : Type*) [Field K] := Kˣ ⧸ Squares K
abbrev classMap (K : Type*) [Field K] := QuotientGroup.mk' (Squares K)

theorem integral_representative (A : Type*) [CommRing A] [IsDedekindDomain A]
    [Algebra A K] [IsFractionRing A K] (x : Classes K) :
    ∃ (u : Kˣ) (a : A), a≠0 ∧ (u:K)=algebraMap A K a ∧ classMap K u=x := by
  obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective (Squares K) x
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective A (v:K)
  have hb0 : algebraMap A K b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr (nonZeroDivisors.ne_zero hb)
  let w := Units.mk0 (algebraMap A K b) hb0
  have hv : ((v*w^2:Kˣ):K)=algebraMap A K (a*b) := by
    rw [Units.val_mul,Units.val_pow_eq_pow_val,←he,map_mul,show (w:K)=algebraMap A K b by rfl]
    field_simp
  refine ⟨v*w^2,a*b,fun hz => (v*w^2:Kˣ).ne_zero (by rw [hv,hz,map_zero]),hv,?_⟩
  rw [map_mul,show classMap K (w^2)=1 from (QuotientGroup.eq_one_iff _).mpr ⟨w,rfl⟩]
  exact mul_one (classMap K v : Classes K)

theorem val_mod_iff (v : HeightOneSpectrum A) (u : Kˣ) :
    v.valuationOfNeZeroMod 2 (classMap K u)=1 ↔
      (2:ℤ) ∣ (v.valuationOfNeZero u).toAdd := by
  let e := (Int.quotientZMultiplesNatEquivZMod 2).toMultiplicative
  let H := (AddSubgroup.zmultiples ((2:ℕ):ℤ)).toSubgroup
  change e (QuotientGroup.mk (v.valuationOfNeZero u) : Multiplicative ℤ ⧸ H)=1 ↔ _
  erw [map_eq_one_iff e e.injective,QuotientGroup.eq_one_iff]
  change (v.valuationOfNeZero u).toAdd ∈ AddSubgroup.zmultiples ((2:ℕ):ℤ) ↔ _
  rw [AddSubgroup.mem_zmultiples_iff]
  simp only [zsmul_eq_mul, Nat.cast_ofNat]
  rw [dvd_iff_exists_eq_mul_left]
  exact exists_congr (fun _ => eq_comm)

theorem val_count (v : HeightOneSpectrum A) {u : Kˣ} {a : A}
    (ha : a≠0) (hu : (u:K)=algebraMap A K a) :
    (v.valuationOfNeZero u).toAdd =
      -((normalizedFactors (span {a})).count v.asIdeal:ℤ) := by
  have h := valuationOfNeZero_eq v u
  rw [hu,valuation_of_algebraMap,intValuation_def,ite_eq_right ha,
    count_associates_factors_eq (mt span_singleton_eq_bot.mp ha) v.isPrime v.ne_bot] at h
  exact congrArg Multiplicative.toAdd (WithZero.coe_inj.mp h)

theorem val_even (v : HeightOneSpectrum A) {u : Kˣ} {a : A}
    (ha : a≠0) (hu : (u:K)=algebraMap A K a) :
    v.valuationOfNeZeroMod 2 (classMap K u)=1 ↔
      (2:ℕ)∣(normalizedFactors (span {a})).count v.asIdeal := by
  rw [val_mod_iff,val_count v ha hu,dvd_neg]
  simpa using (Int.natCast_dvd_natCast (m:=2)
    (n:=(normalizedFactors (span {a})).count v.asIdeal))

end AstraScalar
#print axioms AstraScalar.integral_representative
#print axioms AstraScalar.val_even
