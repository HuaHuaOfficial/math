import Mathlib
open scoped NumberTheorySymbols BigOperators

namespace DotsFiveTerm

theorem jacobi_finset_left {ι : Type*} (S : Finset ι) (f : ι → ℤ) (a : ℕ) :
    J((∏ i ∈ S, f i) | a) = ∏ i ∈ S, J(f i | a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [jacobiSym.one_left]
  | insert i T h ih => simp only [Finset.prod_insert h, jacobiSym.mul_left, ih]

def oddPrimeSupport (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => Odd (n.factorization p))

/-- With a coprime denominator, the Jacobi symbol depends only on odd prime valuations. -/
theorem jacobi_nat_odd_support (n a : ℕ) (hn : n ≠ 0)
    (hc : ∀ p ∈ n.primeFactors, p.Coprime a) :
    J(n | a) = ∏ p ∈ oddPrimeSupport n, J(p | a) := by
  classical
  have hFac : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
    exact (Nat.prod_factorization_eq_prod_primeFactors (n := n) (fun p e => p^e)).symm.trans
      (Nat.prod_factorization_pow_eq_self hn)
  have hi : ((∏ p ∈ n.primeFactors, (p:ℤ) ^ n.factorization p) : ℤ) = (n:ℤ) := by
    exact_mod_cast hFac
  rw [← hi,jacobi_finset_left]
  have hpow (p : ℕ) (hp : p ∈ n.primeFactors) :
      J((p:ℤ) ^ n.factorization p | a) =
        if p ∈ oddPrimeSupport n then J(p | a) else 1 := by
    have hgcd : Int.gcd (p:ℤ) (a:ℤ) = 1 := by
      exact_mod_cast (hc p hp)
    have hsq := jacobiSym.sq_one hgcd
    rw [jacobiSym.pow_left]
    have hexp : n.factorization p = n.factorization p % 2 + 2*(n.factorization p/2) :=
      (Nat.mod_add_div _ _).symm
    calc
      _ = J(p | a) ^ (n.factorization p % 2) := by
        conv_lhs => rw [hexp]
        rw [pow_add,pow_mul,hsq,one_pow,mul_one]
      _ = _ := by
        by_cases hO : Odd (n.factorization p)
        · simp [oddPrimeSupport,hp,hO,Nat.odd_iff.mp hO]
        · have hmod : n.factorization p % 2 = 0 := by
            have hne : n.factorization p%2 ≠ 1 := fun he => hO (Nat.odd_iff.mpr he)
            omega
          simp [oddPrimeSupport,hp,hO,hmod]
  calc
    _ = ∏ p ∈ n.primeFactors, if p ∈ oddPrimeSupport n then J(p | a) else 1 :=
      Finset.prod_congr rfl hpow
    _ = _ := by
      rw [← Finset.prod_filter]
      congr 1
      ext p
      simp [oddPrimeSupport,and_left_comm,and_assoc]

/-- Signs of negative integers are carried by the separate generator −1. -/
theorem jacobi_int_odd_support (z : ℤ) (a : ℕ) (hz : z ≠ 0)
    (hc : ∀ p ∈ z.natAbs.primeFactors, p.Coprime a) :
    J(z | a) = (if z<0 then J(-1 | a) else 1) *
      ∏ p ∈ oddPrimeSupport z.natAbs, J(p | a) := by
  have hn : z.natAbs ≠ 0 := by simpa using hz
  have hh := jacobi_nat_odd_support z.natAbs a hn hc
  by_cases he : z<0
  · have hcast : z = -(z.natAbs:ℤ) := by omega
    have hj : J(z | a) = J(-1 | a) * J(z.natAbs | a) := by
      calc
        _ = J((-1:ℤ) * (z.natAbs:ℤ) | a) := by rw [neg_one_mul,←hcast]
        _ = _ := jacobiSym.mul_left .. 
    simp only [hj,hh,he,if_true]
  · have hcast : z = (z.natAbs:ℤ) := by omega
    simp only [he,if_false,one_mul,←hh]
    exact congrArg (fun x : ℤ => J(x | a)) hcast

end DotsFiveTerm
#print axioms DotsFiveTerm.jacobi_nat_odd_support
#print axioms DotsFiveTerm.jacobi_int_odd_support
