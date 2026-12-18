import RootBlockPolynomial
import RootDivisorSupport

set_option autoImplicit false
open scoped BigOperators

namespace G5.RootDisjointBlocks

variable {J : Type*} [Fintype J] [DecidableEq J]

def assembled (d : J → Finset ℕ) : Finset ℕ := Finset.univ.biUnion d

theorem recover_block (B d : J → Finset ℕ)
    (hB : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hd : ∀ j, d j ⊆ B j) (j : J) (p : ℕ) (hp : p ∈ B j) :
    p ∈ assembled d ↔ p ∈ d j := by
  constructor
  · intro h
    obtain ⟨i,hi,hpi⟩ := Finset.mem_biUnion.mp h
    by_cases hij : i = j
    · simpa [hij] using hpi
    · exact False.elim ((Finset.disjoint_left.mp (hB i j hij)) (hd i hpi) hp)
  · intro h
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ j,h⟩

theorem assembled_injective (B d e : J → Finset ℕ)
    (hB : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hd : ∀ j, d j ⊆ B j) (he : ∀ j, e j ⊆ B j)
    (h : assembled d = assembled e) : d = e := by
  funext j
  apply Finset.ext
  intro p
  constructor
  · intro hp
    have hpB := hd j hp
    have hu := (recover_block B d hB hd j p hpB).mpr hp
    rw [h] at hu
    exact (recover_block B e hB he j p hpB).mp hu
  · intro hp
    have hpB := he j hp
    have hu := (recover_block B e hB he j p hpB).mpr hp
    rw [← h] at hu
    exact (recover_block B d hB hd j p hpB).mp hu

theorem prime_mem_prod (s : Finset ℕ) {p : ℕ} (hp : p.Prime)
    (hs : ∀ q ∈ s, q.Prime) : p ∣ ∏ q ∈ s, q ↔ p ∈ s := by
  induction s using Finset.induction_on with
  | empty => simp [hp.ne_one]
  | @insert a s ha ih =>
    have ha' := hs a (Finset.mem_insert_self a s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert ha, hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp ha',
      ih hs', Finset.mem_insert]

theorem prime_product_injective (s t : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) (ht : ∀ p ∈ t, p.Prime)
    (h : (∏ p ∈ s, p) = ∏ p ∈ t, p) : s = t := by
  apply Finset.ext
  intro p
  constructor
  · intro hp
    have hdiv := (prime_mem_prod s (hs p hp) hs).mpr hp
    rw [h] at hdiv
    exact (prime_mem_prod t (hs p hp) ht).mp hdiv
  · intro hp
    have hdiv := (prime_mem_prod t (ht p hp) ht).mpr hp
    rw [← h] at hdiv
    exact (prime_mem_prod s (ht p hp) hs).mp hdiv

theorem product_assembled_injective (B d e : J → Finset ℕ)
    (hB : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hprime : ∀ j p, p ∈ B j → p.Prime)
    (hd : ∀ j, d j ⊆ B j) (he : ∀ j, e j ⊆ B j)
    (h : (∏ p ∈ assembled d, p) = ∏ p ∈ assembled e, p) : d = e := by
  apply assembled_injective B d e hB hd he
  apply prime_product_injective _ _ _ _ h
  · intro p hp
    obtain ⟨j,hj,hpj⟩ := Finset.mem_biUnion.mp hp
    exact hprime j p (hd j hpj)
  · intro p hp
    obtain ⟨j,hj,hpj⟩ := Finset.mem_biUnion.mp hp
    exact hprime j p (he j hpj)

end G5.RootDisjointBlocks

#print axioms G5.RootDisjointBlocks.assembled_injective
#print axioms G5.RootDisjointBlocks.product_assembled_injective
