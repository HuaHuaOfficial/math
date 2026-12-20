import ReciprocalSums.PrimeEstimates.PrimeCRT

open scoped NumberTheorySymbols Function

namespace ReciprocalSums.Diophantine.FiveTerm

private theorem coprime_of_distinct_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hn : p ≠ q) :
    p.Coprime q := hp.coprime_iff_not_dvd.mpr
      (fun hd => hn ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd))

/-- All signs on the prime generators, including −1 and 2, can be assigned
    on one odd residue class coprime to the modulus. -/
theorem crt_simultaneous_jacobi_generators
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (sNeg s₂ : ℤ) (hNeg : sNeg=1 ∨ sNeg= -1) (h₂ : s₂=1 ∨ s₂= -1)
    (s : ℕ → ℤ) (hs : ∀ p ∈ P, s p=1 ∨ s p= -1) :
    ∃ M a : ℕ, M ≠ 0 ∧ a.Coprime M ∧ Odd a ∧
      8 ∣ M ∧ (∀ p ∈ P, p ∣ M) ∧
      J(-1 | a)=sNeg ∧ J(2 | a)=s₂ ∧ ∀ p ∈ P, J(p | a)=s p := by
  classical
  obtain ⟨a₈,ha₈,hc₈,hNeg₈,h₂₈⟩ := mod_eight_sign_pair sNeg s₂ hNeg h₂
  have hz₀ : 0 ∉ P := fun hz => Nat.not_prime_zero (hp 0 hz).1
  have hpz (p : ℕ) (h : p ∈ P) : p ≠ 0 := (hp p h).1.ne_zero
  have hlocal (p : ℕ) (h : p ∈ P) :
      ∃ a : ℕ, a.Coprime p ∧ ∀ n : ℕ, Odd n →
        n ≡ a₈ [MOD 8] → n ≡ a [MOD p] → J(p | n) = s p := by
    letI : Fact p.Prime := ⟨(hp p h).1⟩
    exact residue_controls_prime_sign p (hp p h).2 a₈ (s p) (hs p h)
  choose res hco hh using hlocal
  let S := insert 0 P
  let q (i : ℕ) := if i=0 then 8 else i
  let r (i : ℕ) := if hi : i ∈ P then res i hi else a₈
  have hq (i : ℕ) (hi : i ∈ S) : q i ≠ 0 := by
    by_cases h : i = 0
    · simp [q,h]
    · simpa [q,h]
  have hr (i : ℕ) (hi : i ∈ S) : (r i).Coprime (q i) := by
    rcases Finset.mem_insert.mp hi with hi | hi
    · simpa [hi,r,q,hz₀] using hc₈
    · simpa [r,q,hi,hpz i hi] using hco i hi
  have hp8 (p : ℕ) (h : p ∈ P) : Nat.Coprime 8 p := by
    change Nat.Coprime (2^3) p
    exact (Nat.coprime_pow_left_iff (by decide : 0 < 3) 2 p).2
      (coprime_of_distinct_primes Nat.prime_two (hp p h).1 (hp p h).2.symm)
  have hpair : Set.Pairwise S (Nat.Coprime on q) := by
    intro i hi j hj hij
    change i ∈ S at hi
    change j ∈ S at hj
    change Nat.Coprime (q i) (q j)
    rcases Finset.mem_insert.mp hi with hi | hi <;> rcases Finset.mem_insert.mp hj with hj | hj
    · exfalso; exact hij (hi.trans hj.symm)
    · simpa [hi,q,hpz j hj] using hp8 j hj
    · simpa [hj,q,hpz i hi] using (hp8 i hi).symm
    · simpa [q,hpz i hi,hpz j hj] using coprime_of_distinct_primes (hp i hi).1 (hp j hj).1 hij
  obtain ⟨a,ha,hca⟩ := simultaneous_unit_crt S q r hq hr hpair
  let M := ∏ i ∈ S, q i
  have hi0 : 0 ∈ S := by simp [S]
  have ha8 : a ≡ a₈ [MOD 8] := by simpa [q,r,hz₀] using ha 0 hi0
  have hao : Odd a :=
    Nat.odd_iff.mpr ((show a%2=a₈%2 from ha8.of_dvd (by decide : 2 ∣ 8)).trans (Nat.odd_iff.mp ha₈))
  have hsigns := mod_eight_preserves_two_signs hao ha₈ ha8
  refine ⟨M,a,Finset.prod_ne_zero_iff.mpr hq,hca,hao,?_,?_,
    hsigns.1.trans hNeg₈,hsigns.2.trans h₂₈,?_⟩
  · simpa [M,q] using (Finset.dvd_prod_of_mem q hi0)
  · intro p h
    have hi : p ∈ S := Finset.mem_insert_of_mem h
    simpa [M,q,hpz p h] using (Finset.dvd_prod_of_mem q hi)
  · intro p h
    have hi : p ∈ S := Finset.mem_insert_of_mem h
    have hnq : a ≡ res p h [MOD p] := by simpa [r,q,h,hpz p h] using ha p hi
    exact hh p h a hao ha8 hnq

end ReciprocalSums.Diophantine.FiveTerm
