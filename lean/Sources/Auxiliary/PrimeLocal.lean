import Mathlib

open Polynomial

namespace DotsFiveTerm

/-- A purely algebraic check of the norm factorization in the prime predicate. -/
theorem prime_norm_cleared {R : Type*} [CommRing R] (K x y : R) :
    (2*x-(K-15)*y)^2-((K-9)*(K-25))*y^2 =
      -4*(-x^2+(K-15)*x*y-K*y^2) := by
  ring

/-- Adding an auxiliary residue prime causes no new old-prime factors:
    at y=1 the product of the other four factors is a nonzero polynomial
    of degree at most five. -/
theorem prime_forms_mod_finite_field {F : Type*} [Field F] [Fintype F]
    (h : 5 < Fintype.card F) (K : F) :
    ∃ x : F, x ≠ 0 ∧ x-1 ≠ 0 ∧ K-x ≠ 0 ∧
      -x^2+(K-15)*x-K ≠ 0 := by
  classical
  let T : F[X] := C (-(K-15))*X+C K
  let Q : F[X] := X^2+T
  let P : F[X] := X*(X-C 1)*(X-C K)*Q
  have ht : T.natDegree ≤ 1 := by
    dsimp [T]
    have h1 : (C (-(K-15))*X).natDegree ≤ 1 :=
      natDegree_mul_le_of_le (m := 0) (n := 1) (by simp) (by simp)
    exact (natDegree_add_le _ _).trans (max_le h1 (by simp))
  have hQ : Q.natDegree ≤ 2 := by
    dsimp [Q]
    exact (natDegree_add_le _ _).trans (max_le (by rw [natDegree_X_pow]) (ht.trans (by decide)))
  have hm : Q.Monic := by
    apply monic_X_pow_add
    exact lt_of_le_of_lt (degree_le_of_natDegree_le ht) (by norm_num)
  have hp0 : P ≠ 0 :=
    (((monic_X.mul (monic_X_sub_C 1)).mul (monic_X_sub_C K)).mul hm).ne_zero
  have hpdeg : P.natDegree ≤ 5 :=
    natDegree_mul_le_of_le
      (natDegree_mul_le_of_le
        (natDegree_mul_le_of_le (by simp) (natDegree_X_sub_C_le 1))
        (natDegree_X_sub_C_le K)) hQ
  have hex : ∃ x, P.eval x ≠ 0 := by
    by_contra! hbad
    have hfull : (Finset.univ : Finset F) ⊆ P.roots.toFinset := by
      intro x _
      exact Multiset.mem_toFinset.mpr ((mem_roots hp0).mpr (hbad x))
    have hc : Fintype.card F ≤ P.roots.toFinset.card := by
      simpa using Finset.card_le_card hfull
    have hc' : P.roots.toFinset.card ≤ 5 :=
      (Multiset.toFinset_card_le _).trans ((card_roots' P).trans hpdeg)
    exact (not_le_of_gt h) (hc.trans hc')
  obtain ⟨x,hx⟩ := hex
  have hx' : x*(x-1)*(x-K)*(x^2+(-(K-15))*x+K) ≠ 0 := by
    simpa [P,Q,T,add_assoc] using hx
  simp only [mul_ne_zero_iff] at hx'
  refine ⟨x,hx'.1.1.1,hx'.1.1.2, ?_, ?_⟩
  · exact sub_ne_zero.mpr ((sub_ne_zero.mp hx'.1.2).symm)
  · intro hz
    apply hx'.2
    linear_combination -hz

theorem prime_forms_mod_auxiliary_prime (p : ℕ) [Fact p.Prime] (hp : 7 ≤ p) (K : ℤ) :
    ∃ x : ZMod p, x ≠ 0 ∧ x-1 ≠ 0 ∧ (K:ZMod p)-x ≠ 0 ∧
      -x^2+((K:ZMod p)-15)*x-(K:ZMod p) ≠ 0 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  apply prime_forms_mod_finite_field
  rw [ZMod.card]
  omega

/-- Put one new auxiliary prime into the old congruence class without
    changing any constraints modulo the old modulus. -/
theorem append_auxiliary_prime (M p x₀ y₀ : ℕ) [Fact p.Prime]
    (hp : 7 ≤ p) (hc : M.Coprime p) (K : ℤ) :
    ∃ x y : ℕ, x ≡ x₀ [MOD M] ∧ y ≡ y₀ [MOD M] ∧
      (y : ZMod p) = 1 ∧ (x : ZMod p) ≠ 0 ∧
      (x : ZMod p)-(y : ZMod p) ≠ 0 ∧
      (K:ZMod p)*(y:ZMod p)-(x:ZMod p) ≠ 0 ∧
      -(x:ZMod p)^2+((K:ZMod p)-15)*(x:ZMod p)*(y:ZMod p)
        -(K:ZMod p)*(y:ZMod p)^2 ≠ 0 := by
  have hn : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨r,hx,hx1,hxK,hF⟩ := prime_forms_mod_auxiliary_prime p hp K
  let a := Nat.chineseRemainder hc x₀ r.val
  let b := Nat.chineseRemainder hc y₀ 1
  have ha : (a.val : ZMod p) = r :=
    ((ZMod.natCast_eq_natCast_iff a.val r.val p).2 a.property.2).trans
      (ZMod.natCast_zmod_val r)
  have hb : (b.val : ZMod p) = 1 := by
    exact_mod_cast (ZMod.natCast_eq_natCast_iff b.val 1 p).2 b.property.2
  refine ⟨a.val,b.val,a.property.1,b.property.1,hb,?_,?_,?_,?_⟩
  · simpa [ha] using hx
  · simpa [ha,hb] using hx1
  · simpa [ha,hb] using hxK
  · simpa [ha,hb] using hF

end DotsFiveTerm
#print axioms DotsFiveTerm.append_auxiliary_prime
#print axioms DotsFiveTerm.prime_norm_cleared
#print axioms DotsFiveTerm.prime_forms_mod_finite_field
#print axioms DotsFiveTerm.prime_forms_mod_auxiliary_prime
