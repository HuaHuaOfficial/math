import ReciprocalSums.ScalarActions.Bound
import ReciprocalSums.ScalarActions.Slots

/-!
# Integral divisors of powers of two supply classes for Mathlib's Selmer group
-/
noncomputable section
namespace ReciprocalSums.Arithmetic.Scalar
open Ideal IsDedekindDomain HeightOneSpectrum UniqueFactorizationMonoid ReciprocalSums.HilbertSymbols
open scoped Classical
variable {A : Type*} [CommRing A] [IsDedekindDomain A]
    {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K]

def localize (A : Type*) [CommRing A] [IsDedekindDomain A] [Algebra A K]
    [IsFractionRing A K] (f : K →+* ℚ_[2]) : Dyadic A K →* Classes ℚ_[2] :=
  (classPush f).comp (Dyadic A K).subtype

def coordinates (A : Type*) [CommRing A] [IsDedekindDomain A] [Algebra A K]
    [IsFractionRing A K] (f : K →+* ℚ_[2]) : Dyadic A K →* Slots :=
  bitMap.comp (localize A f)

theorem witness (f : K →+* ℚ_[2]) {a : A} {n : ℕ}
    (ha : a≠0) (hd : a∣(2:A)^n) :
    ∃ x : Dyadic A K, coordinates A f x=
      slot (ord (f (algebraMap A K a))) (eps (f (algebraMap A K a)))
        (omg (f (algebraMap A K a))) := by
  let u := Units.mk0 (algebraMap A K a) ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr ha)
  have hh : classMap K u ∈ Dyadic A K := by
    intro v hv
    apply (val_even v ha (u:=u) rfl).mpr
    suffices v.asIdeal ∉ normalizedFactors (span {a}) by
      rw [Multiset.count_eq_zero.mpr this]
      exact dvd_zero _
    intro h
    have hx : span {a}∣span {(2:A)}^n := by
      rw [span_singleton_pow,Ideal.dvd_iff_le,span_singleton_le_span_singleton]
      exact hd
    apply hv
    exact Ideal.dvd_span_singleton.mp
      (v.prime.dvd_of_dvd_pow (dvd_trans (dvd_of_mem_normalizedFactors h) hx))
  exact ⟨⟨classMap K u,hh⟩,rfl⟩

theorem global_surjective [CharZero A] (f : K →+* ℚ_[2])
    {y : A} {n : ℕ} (hy : y∣(2:A)^n)
    (h1 : ‖f (algebraMap A K y)‖=1) (he : omg (f (algebraMap A K y))=1) :
    Function.Surjective (coordinates A f) := by
  have h0 : y≠0 := by intro hz;rw [hz,map_zero,map_zero,norm_zero] at h1;exact zero_ne_one h1
  obtain ⟨z,hz⟩ := witness f h0 hy
  obtain ⟨x,hx⟩ := witness f (by norm_num : (2:A)≠0) (n:=1) (by simp)
  obtain ⟨u,hu⟩ := witness f (by norm_num : (-1:A)≠0) (n:=0) (by simp)
  rw [map_ofNat,map_ofNat,ord_two,eps_two,omg_two] at hx
  rw [map_neg,map_one,map_neg,map_one,ord_unit (by simp),eps_neg_one,omg_neg_one] at hu
  rw [ord_unit h1,he] at hz
  exact slots_generate _ x u z _ hx hu hz

end ReciprocalSums.Arithmetic.Scalar
