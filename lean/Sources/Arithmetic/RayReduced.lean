import AstraRamTwo

/-!
# Reduction modulo two is detected at the dyadic primes

The proof works on the whole integer ring, via the absence of repeated
prime ideals. This will apply to a finite cyclic field, even if two splits.
-/
set_option autoImplicit false
noncomputable section
namespace AstraRay
open Ideal NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical

theorem prime_detect {A : Type*} [CommRing A] [IsDedekindDomain A]
    {I J : Ideal A} (hi : I≠0) (hf : ∀ P : Ideal A, Prime P → ¬P^2∣I)
    (hh : ∀ P : Ideal A, Prime P → P∣I → P∣J) : I∣J := by
  induction I using induction_on_prime generalizing J with
  | h₁ => contradiction
  | h₂ I hI => exact hI.dvd
  | h₃ I p hI hp ih =>
    have hpI : p∣p*I := dvd_mul_right _ _
    obtain ⟨T,rfl⟩ := hh p hp hpI
    have hT : I∣T := by
      refine ih hI (fun q hq h => hf q hq (h.trans (dvd_mul_left _ _))) ?_
      intro q hq hd
      rcases hq.dvd_or_dvd (hh q hq (hd.trans (dvd_mul_left _ _))) with hu|hu
      · exact False.elim (hf q hq (by rw [sq]; exact mul_dvd_mul hu hd))
      exact hu
    exact mul_dvd_mul (dvd_refl p) hT

variable {L : Type} [Field L] [NumberField L]

theorem dyadic_detect (hun : Algebra.IsUnramifiedIn (𝓞 L) (span {(2:ℤ)}))
    {x : 𝓞 L} (hx : ∀ P : Ideal (𝓞 L), P.IsPrime → (2:𝓞 L)∈P → x∈P) :
    (2:𝓞 L)∣x := by
  rw [←span_singleton_dvd_span_singleton_iff_dvd]
  refine prime_detect (mt span_singleton_eq_bot.mp (by norm_num)) ?_ ?_
  · intro P hP h
    let p := span {(2:ℤ)}
    have hp : p≠⊥ := mt span_singleton_eq_bot.mp (by norm_num)
    have hp' : p.IsPrime := (Ideal.span_singleton_prime (by norm_num : (2:ℤ)≠0)).mpr (by norm_num)
    have hmap : p.map (algebraMap ℤ (𝓞 L))=span {(2:𝓞 L)} := by
      rw [show p=span {(2:ℤ)} from rfl,Ideal.map_span,Set.image_singleton,map_ofNat]
    have hP' : P.IsPrime := isPrime_of_prime hP
    have hl : p.map (algebraMap ℤ (𝓞 L))≤P := by
      rw [hmap,←Ideal.dvd_iff_le]
      exact dvd_trans (dvd_pow_self _ (by decide : 2≠0)) h
    have ho : P.LiesOver p := by
      rw [liesOver_iff]
      exact (hp'.isMaximal hp).eq_of_le (inferInstance : (P.under ℤ).IsPrime).ne_top
        (map_le_iff_le_comap.mp hl)
    have he := hun.ramificationIdx_eq_one ho
    rw [←ramificationIdx'_eq_ramificationIdx p P hp,←not_ne_iff,
      ramificationIdx'_ne_one_iff hl,hmap,←Ideal.dvd_iff_le] at he
    exact he h
  intro P hP hh
  rw [Ideal.dvd_span_singleton] at hh ⊢
  exact hx P (isPrime_of_prime hP) hh

theorem dyadic_radical (hun : Algebra.IsUnramifiedIn (𝓞 L) (span {(2:ℤ)}))
    {x : 𝓞 L} (hx : (2:𝓞 L)∣x^2) : (2:𝓞 L)∣x := by
  refine dyadic_detect hun ?_
  intro P hP hp
  exact hP.mem_of_pow_mem _ (P.mem_of_dvd hx hp)

end AstraRay
#print axioms AstraRay.dyadic_detect
#print axioms AstraRay.dyadic_radical
