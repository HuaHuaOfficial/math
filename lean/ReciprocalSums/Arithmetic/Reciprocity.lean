import ReciprocalSums.Arithmetic.Product
import ReciprocalSums.Arithmetic.Jacobi

/-!
# Hilbert reciprocity over ℚ

The product formula follows by bilinearity from the two supplementary
laws and quadratic reciprocity for distinct odd primes.
-/
noncomputable section
namespace ReciprocalSums.HilbertSymbols
open Finset
variable {p q : ℕ}

theorem atOdd_zero {a b : ℚ} (r : ℕ)
    (h : ∀ [Fact r.Prime], r≠2 → H (a:ℚ_[r]) (b:ℚ_[r])=0) : atOdd r a b=0 := by
  by_cases hr : r.Prime ∧ r≠2
  · have hp : Fact r.Prime := ⟨hr.1⟩
    rw [atOdd_prime hr.2,h hr.2]
  exact atOdd_else hr _ _

theorem atOdd_units {a b : ℚ} (r : ℕ)
    (h : ∀ [Fact r.Prime], r≠2 → ‖(a:ℚ_[r])‖=1 ∧ ‖(b:ℚ_[r])‖=1) :
    atOdd r a b=0 := by
  apply atOdd_zero
  intro _ hr
  exact odd_units hr (h hr).1 (h hr).2

theorem neg_neg_law : Law (-1) (-1) := by
  have h (r : ℕ) : atOdd r (-1) (-1)=0 := atOdd_units r (by intros;simp)
  refine ⟨0,fun n _ => ?_⟩
  simp_rw [h]
  rw [sum_const_zero,Rat.cast_neg,Rat.cast_one,H_two,Htwo,
    ord_unit (show ‖(-1:ℚ_[2])‖=1 by simp),eps_neg_one,omg_neg_one,realBit]
  decide

theorem two_neg_law : Law 2 (-1) := by
  have h (r : ℕ) : atOdd r 2 (-1)=0 := by
    apply atOdd_units
    intro _ hr
    have h₂ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    constructor
    · simpa using outside_unit hr
    simp
  refine ⟨0,fun n _ => ?_⟩
  simp_rw [h]
  rw [sum_const_zero,Rat.cast_neg,Rat.cast_one,Rat.cast_ofNat,H_two,Htwo,
    ord_unit (show ‖(-1:ℚ_[2])‖=1 by simp),eps_neg_one,eps_two,omg_neg_one,ord_two,realBit]
  norm_num

theorem prime_neg_law (hp : p.Prime) : Law p (-1) := by
  by_cases h : p=2
  · subst p
    simpa using two_neg_law
  have fp : Fact p.Prime := ⟨hp⟩
  refine ⟨p+1,fun n hn => ?_⟩
  rw [sum_eq_single_of_mem p (mem_range.mpr hn),atOdd_prime h,Rat.cast_natCast,
    Rat.cast_natCast,Rat.cast_neg,Rat.cast_neg,Rat.cast_one,Rat.cast_one,at_neg_one h]
  · simp [realBit]
  intro r _ hr
  apply atOdd_units
  intro _ _
  exact ⟨by simpa using outside_unit hr,by simp⟩

theorem prime_two_law (hp : p.Prime) : Law p 2 := by
  by_cases h : p=2
  · subst p
    simpa using two_neg_law.diagonal
  have fp : Fact p.Prime := ⟨hp⟩
  refine ⟨p+1,fun n hn => ?_⟩
  rw [sum_eq_single_of_mem p (mem_range.mpr hn),atOdd_prime h,Rat.cast_natCast,
    Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_ofNat,at_two h]
  · simp [realBit]
  intro r _ hr
  apply atOdd_units
  intro _ h₂
  exact ⟨by simpa using outside_unit hr,by simpa using outside_unit h₂⟩

theorem prime_law (hp : p.Prime) (hq : q.Prime) : Law p q := by
  by_cases hp₂ : p=2
  · subst p
    simpa using (prime_two_law hq).swap
  by_cases hq₂ : q=2
  · subst q
    simpa using prime_two_law hp
  by_cases h : p=q
  · subst q
    exact (prime_neg_law hp).diagonal
  have fp : Fact p.Prime := ⟨hp⟩
  have fq : Fact q.Prime := ⟨hq⟩
  refine ⟨max p q+1,fun n hn => ?_⟩
  have hsub : ({p,q} : Finset ℕ) ⊆ range n := by
    intro r hr
    simp only [mem_insert,mem_singleton] at hr
    rw [mem_range]
    omega
  have hz (r : ℕ) (_ : r ∈ range n) (hr : r ∉ ({p,q} : Finset ℕ)) :
      atOdd r p q=0 := by
    simp only [mem_insert,mem_singleton,not_or] at hr
    apply atOdd_units
    intro _ _
    exact ⟨by simpa using outside_unit hr.1,by simpa using outside_unit hr.2⟩
  rw [←sum_subset hsub hz,sum_pair h,atOdd_prime hp₂,atOdd_prime hq₂]
  simp only [Rat.cast_natCast,prime_pair hp₂ hq₂ h]
  simp [realBit]

theorem reciprocity {a b : ℚ} (ha : a≠0) (hb : b≠0) : Law a b := by
  apply rational_law _ _ _ ha
  · exact (rational_law neg_neg_law (fun _ h => prime_neg_law h) b hb).swap
  intro p hp
  exact (rational_law (prime_neg_law hp).swap (fun _ h => prime_law h hp) b hb).swap

end ReciprocalSums.HilbertSymbols
