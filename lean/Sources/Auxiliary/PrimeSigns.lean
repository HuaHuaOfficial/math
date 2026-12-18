import Mathlib
open scoped BigOperators

namespace DotsFiveTerm

variable {ι : Type*} [DecidableEq ι]

def probeSign (T : Finset ι) (x : ι) : ℤ := if x ∈ T then -1 else 1

lemma probeSign_is_sign (T : Finset ι) (x : ι) :
    probeSign T x = 1 ∨ probeSign T x = -1 := by
  by_cases h : x ∈ T <;> simp [probeSign,h]

lemma probeSign_single_in (S : Finset ι) (d : ι) (h : d ∈ S) :
    (∏ x ∈ S, probeSign {d} x) = -1 := by
  rw [Finset.prod_eq_single d]
  · simp [probeSign]
  · intro x _ hx
    simp [probeSign,hx]
  · intro h'
    exact (h' h).elim

lemma probeSign_single_out (S : Finset ι) (d : ι) (h : d ∉ S) :
    (∏ x ∈ S, probeSign {d} x) = 1 := by
  apply Finset.prod_eq_one
  intro x hx
  have hn : x ≠ d := fun hh => h (hh ▸ hx)
  simp [probeSign,hn]

lemma probe_prod_is_sign (s : ι → ℤ) (hs : ∀ x, s x = 1 ∨ s x = -1)
    (S : Finset ι) : (∏ x ∈ S, s x) = 1 ∨ (∏ x ∈ S, s x) = -1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.prod_insert ha]
    rcases hs a with h|h <;> rcases ih with ht|ht <;> simp [h,ht]

/-- An independent pivot adjusts one character and leaves any support
    not containing the pivot unchanged. -/
theorem adjust_probe_character (s : ι → ℤ) (hs : ∀ x, s x = 1 ∨ s x = -1)
    (C : Finset ι) (d : ι) (hd : d ∈ C) (ε : ℤ) (he : ε=1 ∨ ε= -1) :
    ∃ r : ι → ℤ, (∀ x, r x = 1 ∨ r x = -1) ∧ (∏ x ∈ C, r x) = ε ∧
      ∀ U : Finset ι, d ∉ U → (∏ x ∈ U, r x) = ∏ x ∈ U, s x := by
  by_cases hnow : (∏ x ∈ C, s x) = ε
  · exact ⟨s,hs,hnow,fun _ _ => rfl⟩
  let r : ι → ℤ := fun x => probeSign {d} x * s x
  have hflip : -(∏ x ∈ C, s x) = ε := by
    rcases probe_prod_is_sign s hs C with h|h <;>
      rcases he with he|he <;> simp_all
  refine ⟨r,?_,?_,?_⟩
  · intro x
    change probeSign {d} x * s x = 1 ∨ probeSign {d} x * s x = -1
    rcases probeSign_is_sign {d} x with h|h <;> rcases hs x with hj|hj <;> simp [h,hj]
  · simp only [r,Finset.prod_mul_distrib,probeSign_single_in C d hd,neg_one_mul,hflip]
  · intro U hU
    simp only [r,Finset.prod_mul_distrib,probeSign_single_out U d hU,one_mul]

/-- Any two nontrivial characters can simultaneously take value −1,
    even when their square classes coincide. -/
theorem two_probe_characters_negative (A B : Finset ι)
    (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ s : ι → ℤ, (∀ x, s x = 1 ∨ s x = -1) ∧
      (∏ x ∈ A, s x) = -1 ∧ (∏ x ∈ B, s x) = -1 := by
  by_cases h : ∃ x, x ∈ A ∧ x ∈ B
  · obtain ⟨x,hxA,hxB⟩ := h
    exact ⟨probeSign {x},probeSign_is_sign {x},
      probeSign_single_in A x hxA,probeSign_single_in B x hxB⟩
  · obtain ⟨a,ha⟩ := hA
    obtain ⟨b,hb⟩ := hB
    have hbA : b ∉ A := fun hh => h ⟨b,hh,hb⟩
    have haB : a ∉ B := fun hh => h ⟨a,ha,hh⟩
    let s : ι → ℤ := fun x => probeSign {a} x * probeSign {b} x
    refine ⟨s,?_,?_,?_⟩
    · intro x
      change probeSign {a} x * probeSign {b} x = 1 ∨ probeSign {a} x * probeSign {b} x = -1
      rcases probeSign_is_sign {a} x with h1|h1 <;>
        rcases probeSign_is_sign {b} x with h2|h2 <;> simp [h1,h2]
    · simp only [s,Finset.prod_mul_distrib,
        probeSign_single_in A a ha,probeSign_single_out A b hbA,mul_one]
    · simp only [s,Finset.prod_mul_distrib,
        probeSign_single_out B a haB,probeSign_single_in B b hb,one_mul]

end DotsFiveTerm
#print axioms DotsFiveTerm.adjust_probe_character
#print axioms DotsFiveTerm.two_probe_characters_negative
