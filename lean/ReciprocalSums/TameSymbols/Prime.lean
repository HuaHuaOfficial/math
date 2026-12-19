import ReciprocalSums.TameSymbols.Support
import ReciprocalSums.TameSymbols.Conjugation
import ReciprocalSums.ScalarActions.Every
import ReciprocalSums.Arithmetic.Restriction

/-!
# Prime-power generators in the strict subgroup
-/
noncomputable section
namespace ReciprocalSums.TameSymbols
open Ideal IsDedekindDomain ReciprocalSums.Arithmetic.Scalar ReciprocalSums.Selmer UniqueFactorizationMonoid
open scoped Classical

variable {A : Type*} [CommRing A] [IsDedekindDomain A] [CharZero A]
    {r : ℕ} [hr : Fact r.Prime]

def place (f : A →+* ZMod r) : HeightOneSpectrum A :=
  ⟨RingHom.ker f,RingHom.ker_isPrime f,by
    intro he
    have hh : (r:A) ∈ RingHom.ker f := by rw [RingHom.mem_ker,map_natCast,ZMod.natCast_self]
    rw [he] at hh
    exact (Nat.cast_ne_zero.mpr hr.out.ne_zero : (r:A)≠0) hh⟩

variable {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K] {n : ℕ}
    {x : A} {P Q : HeightOneSpectrum A}

omit [CharZero A] in
theorem generator_ne (hx : P.asIdeal^n=span {x}) : x≠0 := by
  intro hz
  exact (pow_ne_zero _ P.prime.ne_zero) (hx.trans (span_singleton_eq_bot.mpr hz))

def unitOf (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
    (hx : x≠0) : Kˣ :=
  Units.mk0 (algebraMap A K x) ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hx)

abbrev elem (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K] (hx : x≠0) : Classes K :=
  classMap K (unitOf K hx)

omit [CharZero A] in
theorem generator_val (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
    (hx : P.asIdeal^n=span {x}) (hn : Odd n) (v : HeightOneSpectrum A) :
    V v (elem K (generator_ne hx))=1 ↔ v≠P := by
  rw [V,elem,val_even v (generator_ne hx) rfl,←hx,normalizedFactors_pow,
    normalizedFactors_irreducible P.prime.irreducible,normalize_eq,Multiset.count_nsmul]
  by_cases hv : v=P
  · subst v
    simp
    obtain ⟨k,hk⟩ := hn
    omega
  have he : v.asIdeal≠P.asIdeal := fun h => hv (HeightOneSpectrum.ext h)
  simp [he,hv]

variable [Algebra.IsQuadraticExtension ℤ A]

omit [CharZero A] [IsDedekindDomain A] [IsFractionRing A K] in
theorem primary_square (h : (8:A)∣x-1) (f : K →+* ℚ_[2]) :
    IsSquare (f (algebraMap A K x)) := by
  obtain ⟨g,hg⟩ := order_factor (f.comp (algebraMap A K))
  change IsSquare ((f.comp (algebraMap A K)) x)
  rw [hg]
  apply square_of_one_mod_eight
  apply sub_eq_zero.mp
  rw [←map_one (PadicInt.toZModPow 3),←map_sub,←RingHom.mem_ker,
    PadicInt.ker_toZModPow,mem_span_singleton]
  have hh := map_dvd g h
  rw [map_ofNat,map_sub,map_one] at hh
  norm_num
  exact hh

omit [CharZero A] in
theorem generator_strict (hx : P.asIdeal^n=span {x}) (hn : Odd n)
    (hu : (8:A)∣x-1) (f : K →+* ℚ_[2]) :
    elem K (generator_ne hx) ∈ strict P Q f := by
  constructor
  · intro v hv
    exact (generator_val K hx hn v).mpr (fun he => hv (by simp [he]))
  change classPush f (classMap K (unitOf K (generator_ne hx)))=1
  rw [classPush_mk]
  apply (square_eq _ (1:ℚ_[2]ˣ)).mpr
  rw [Units.val_one,div_one]
  exact primary_square hu f

end ReciprocalSums.TameSymbols
