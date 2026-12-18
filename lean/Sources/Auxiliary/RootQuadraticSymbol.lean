import Mathlib

/-! Elementary Jacobi identities for split sqrt(2) reciprocity. -/
set_option autoImplicit false
noncomputable section
namespace G5.RootQR
open scoped NumberTheorySymbols

theorem at_two {p : ℕ} (hp : p % 8 = 1 ∨ p % 8 = 7) : J(2 | p) = 1 := by
  rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)), ZMod.χ₈_nat_eq_if_mod_eight]
  split_ifs <;> omega

theorem remove_two {p : ℕ} (hp : p % 8 = 1 ∨ p % 8 = 7) (e m : ℕ) :
    J((2 ^ e * m : ℕ) | p) = J(m | p) := by
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, jacobiSym.mul_left,
    jacobiSym.pow_left, at_two hp, one_pow, one_mul]

theorem odd_part (n : ℕ) (hn : n ≠ 0) : ∃ e m : ℕ, Odd m ∧ n = 2 ^ e * m := by
  obtain ⟨e,m,hm,h⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn 2 (by decide)
  exact ⟨e,m,Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp hm),h⟩

theorem congr_cast {a b : ℤ} {m : ℕ} (h : (a : ZMod m) = (b : ZMod m)) :
    J(a | m) = J(b | m) := by
  apply jacobiSym.mod_left'
  rwa [ZMod.intCast_eq_intCast_iff'] at h

theorem congr_dvd {a b : ℤ} {m : ℕ} (h : (m : ℤ) ∣ a - b) :
    J(a | m) = J(b | m) := by
  apply congr_cast
  apply sub_eq_zero.mp
  simpa only [Int.cast_sub] using (ZMod.intCast_zmod_eq_zero_iff_dvd (a-b) m).mpr h

theorem reciprocal_three {m p : ℕ} (hm : Odd m) (hp : p % 4 = 3) :
    J(m | p) = J(-1 | m) * J(p | m) := by
  rw [jacobiSym.quadratic_reciprocity' hm (Nat.odd_iff.mpr (by omega)),
    qrSign, ZMod.χ₄_nat_three_mod_four hp]

theorem negative_square {m : ℕ} {p a : ℤ}
    (h : (m : ℤ) ∣ p + a ^ 2) (hc : a.gcd m = 1) :
    J(p | m) = J(-1 | m) := by
  have he : J(p | m) = J(-(a^2) | m) := congr_dvd (by simpa using h)
  rw [he, neg_eq_neg_one_mul, jacobiSym.mul_left, jacobiSym.sq_one' hc, mul_one]

theorem positive_square {m : ℕ} {p a : ℤ}
    (h : (m : ℤ) ∣ p - a ^ 2) (hc : a.gcd m = 1) :
    J(p | m) = 1 := by
  rw [congr_dvd h, jacobiSym.sq_one' hc]

theorem negative_norm_odd {m p : ℕ} {a : ℤ} (hm : Odd m) (hp : p % 4 = 3)
    (h : (m : ℤ) ∣ (p : ℤ) + a ^ 2) (hc : a.gcd m = 1) :
    J(m | p) = 1 := by
  rw [reciprocal_three hm hp, negative_square h hc, ←pow_two]
  exact jacobiSym.sq_one (by simp)

theorem positive_norm_one {m p : ℕ} {a : ℤ} (hm : Odd m) (hp : p % 4 = 1)
    (h : (m : ℤ) ∣ (p : ℤ) - a ^ 2) (hc : a.gcd m = 1) :
    J(m | p) = 1 := by
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' hm hp, positive_square h hc]

theorem positive_norm_three {m p : ℕ} {a : ℤ} (hm : Odd m) (hp : p % 4 = 3)
    (h : (m : ℤ) ∣ (p : ℤ) - a ^ 2) (hc : a.gcd m = 1) :
    J(m | p) = J(-1 | m) := by
  rw [reciprocal_three hm hp, positive_square h hc, mul_one]

theorem pair_one {t q d : ℕ} (ht : Odd t) (hq : q % 4 = 1) (hd : d % 4 = 3)
    (h : J((q : ℤ)*d | t) = J(-1 | t)) :
    J(t | q) * J(t | d) = 1 := by
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' ht hq, reciprocal_three ht hd]
  calc
    J(q | t) * (J(-1 | t) * J(d | t)) = J(-1 | t) * J((q : ℤ)*d | t) := by
      rw [jacobiSym.mul_left]; ring
    _ = 1 := by rw [h, ←pow_two]; exact jacobiSym.sq_one (by simp)

theorem pair_three {t q d : ℕ} (ht : Odd t) (hq : q % 4 = 3) (hd : d % 4 = 3)
    (h : J((q : ℤ)*d | t) = J(-1 | t)) :
    J(t | q) * J(t | d) = J(-1 | t) := by
  rw [reciprocal_three ht hq, reciprocal_three ht hd]
  calc
    (J(-1 | t)*J(q | t))*(J(-1 | t)*J(d | t)) =
        J(-1 | t)^2 * J((q : ℤ)*d | t) := by rw [jacobiSym.mul_left]; ring
    _ = J(-1 | t) := by rw [jacobiSym.sq_one (by simp), one_mul, h]

end G5.RootQR
#print axioms G5.RootQR.negative_norm_odd
#print axioms G5.RootQR.pair_one
#print axioms G5.RootQR.pair_three
