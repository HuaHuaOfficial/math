import Mathlib

/-!
# Even valuations give a square ideal
-/
noncomputable section
namespace ReciprocalSums.Arithmetic.Scalar
open Ideal IsDedekindDomain HeightOneSpectrum UniqueFactorizationMonoid
open scoped Classical

theorem even_product {M : Type*} [CommMonoid M] (s : Multiset M)
    (h : ∀ a : M, (2:ℕ)∣s.count a) : ∃ x : M, s.prod=x^2 := by
  suffices ∀ n : ℕ, ∀ t : Multiset M, t.card=n →
      (∀ a : M, (2:ℕ)∣t.count a) → ∃ x : M, t.prod=x^2 by
    exact this s.card s rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t
    induction t using Multiset.induction_on with
    | empty => exact fun _ _ => ⟨1,by simp⟩
    | cons a t _ =>
      intro hn hh
      have ha : a∈t := by
        apply Multiset.count_pos.mp
        specialize hh a
        rw [Multiset.count_cons_self] at hh
        omega
      obtain ⟨u,rfl⟩ := Multiset.exists_cons_of_mem ha
      have hu : u.card<n := by simp at hn;omega
      have hd (b : M) : (2:ℕ)∣u.count b := by
        specialize hh b
        by_cases hb : b=a
        · subst b
          rw [Multiset.count_cons_self,Multiset.count_cons_self] at hh
          omega
        rwa [Multiset.count_cons_of_ne hb,Multiset.count_cons_of_ne hb] at hh
      obtain ⟨x,hx⟩ := ih u.card hu u rfl hd
      exact ⟨a*x,by rw [Multiset.prod_cons,Multiset.prod_cons,hx,mul_pow,sq a,mul_assoc]⟩

variable {A : Type*} [CommRing A] [IsDedekindDomain A] {I : Ideal A}

theorem ideal_square (hI : I≠0)
    (h : ∀ v : HeightOneSpectrum A, (2:ℕ)∣(normalizedFactors I).count v.asIdeal) :
    ∃ J : Ideal A, I=J^2 := by
  have he (P : Ideal A) : (2:ℕ)∣(normalizedFactors I).count P := by
    by_cases hp : P ∈ normalizedFactors I
    · have hc := irreducible_iff_prime.mp (irreducible_of_normalized_factor P hp)
      exact h ⟨P,isPrime_of_prime hc,hc.ne_zero⟩
    rw [Multiset.count_eq_zero.mpr hp]
    exact dvd_zero _
  obtain ⟨J,hJ⟩ := even_product _ he
  exact ⟨J,((associated_iff_eq.mp (prod_normalizedFactors hI)).symm.trans hJ)⟩

end ReciprocalSums.Arithmetic.Scalar
