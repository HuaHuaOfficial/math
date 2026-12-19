import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Elementary tools for the two reciprocal-symbol computations on a moving cross.
All congruences in the numerator are over ℤ; the denominator is a positive
natural number whenever the product law is used.  In particular no reduction
of a rational denominator modulo a prime divisor of that denominator is used.
-/

namespace ReciprocalSums.CrossPrime.Symbol

open scoped NumberTheorySymbols
set_option autoImplicit false

theorem cut {x y : ℤ} {p : ℕ} (h : (p:ℤ) ∣ x-y) : J(x | p) = J(y | p) :=
  (jacobiSym.mod_left' (Int.modEq_iff_dvd.mpr h)).symm

theorem prime_nz {x : ℤ} {p : ℕ} (hp : p.Prime) (h : ¬(p:ℤ) ∣ x) :
    J(x | p) ≠ 0 := by
  apply jacobiSym.ne_zero
  rw [Int.gcd_def, Int.natAbs_natCast]
  exact (hp.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr h)).symm

theorem pair_nz {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    J(p | q) ≠ 0 := by
  apply jacobiSym.ne_zero
  rw [Int.gcd_def, Int.natAbs_natCast, Int.natAbs_natCast]
  exact (Nat.coprime_primes hp hq).mpr hne

theorem jsq {x : ℤ} {p : ℕ} (h : J(x | p) ≠ 0) : J(x | p)^2 = 1 := by
  rcases (jacobiSym.trichotomy x p).resolve_left h with e | e <;> rw [e] <;> norm_num

theorem unscale {x y : ℤ} {p : ℕ} (s : ℤ) (hx : x ≠ 0)
    (e : x = J(s | p)^2 * y) : x = y := by
  have hs : J(s | p) ≠ 0 := by
    intro hz
    exact hx (by simpa only [hz, zero_pow (show 2 ≠ (0:ℕ) by decide), zero_mul] using e)
  rw [jsq hs, one_mul] at e
  exact e

/-- The congruence need not specify an invertible square: this follows from hx. -/
theorem cut_sq {x y : ℤ} {p : ℕ} (s : ℤ) (hx : J(x | p) ≠ 0)
    (h : (p:ℤ) ∣ x - s^2*y) : J(x | p) = J(y | p) := by
  apply unscale (p := p) s hx
  rw [cut h, jacobiSym.mul_left, jacobiSym.pow_left]

theorem sixteen {p : ℕ} (hp : Odd p) : J(16 | p) = 1 := by
  rw [show (16:ℤ) = 4^2 by norm_num, jacobiSym.pow_left, jacobiSym.at_four hp, one_pow]

theorem two_pow {p e : ℕ} (hp : Odd p) (he : Even e) : J((2:ℤ)^e | p) = 1 := by
  obtain ⟨k, hk⟩ := he
  rw [hk, ← two_mul, pow_mul, show (2:ℤ)^2 = 4 by norm_num, jacobiSym.pow_left,
      jacobiSym.at_four hp, one_pow]

theorem one_flip {p q : ℕ} (hp : p % 4 = 1) (hq : Odd q) : J(p | q) = J(q | p) :=
  jacobiSym.quadratic_reciprocity_one_mod_four hp hq

theorem neg1 {p : ℕ} (hp : p % 4 = 1) : J(-1 | p) = 1 :=
  (jacobiSym.at_neg_one (b := p) (Nat.odd_iff.mpr (by omega))).trans (ZMod.χ₄_nat_one_mod_four hp)

theorem neg3 {p : ℕ} (hp : p % 4 = 3) : J(-1 | p) = -1 :=
  (jacobiSym.at_neg_one (b := p) (Nat.odd_iff.mpr (by omega))).trans (ZMod.χ₄_nat_three_mod_four hp)

theorem two17 {p : ℕ} (hp : p % 8 = 1 ∨ p % 8 = 7) : J(2 | p) = 1 := by
  have h : p % 2 = 1 := by omega
  rw [jacobiSym.at_two (Nat.odd_iff.mpr h), ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by omega),
    if_pos hp]

theorem two5 {p : ℕ} (hp : p % 8 = 5) : J(2 | p) = -1 := by
  have h : p % 2 = 1 := by omega
  rw [jacobiSym.at_two (Nat.odd_iff.mpr h), ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by omega),
    if_neg (by omega)]

theorem neg_two3 {p : ℕ} (hp : p % 8 = 3) : J(-2 | p) = 1 := by
  have h : p % 2 = 1 := by omega
  rw [jacobiSym.at_neg_two (Nat.odd_iff.mpr h), ZMod.χ₈'_nat_eq_if_mod_eight,
    if_neg (by omega), if_pos (Or.inr hp)]

/-- The minus sign is part of the reflected numerator. -/
theorem flip3 {x t : ℕ} (hx : Odd x) (ht : t % 4 = 3) :
    J(x | t) = J(-(t:ℤ) | x) := by
  rw [jacobiSym.neg _ hx]
  have h := Nat.odd_iff.mp hx
  rcases show x % 4 = 1 ∨ x % 4 = 3 by omega with h1 | h3
  · rw [one_flip h1 (Nat.odd_iff.mpr (by omega)), ZMod.χ₄_nat_one_mod_four h1, one_mul]
  · rw [jacobiSym.quadratic_reciprocity_three_mod_four h3 ht, ZMod.χ₄_nat_three_mod_four h3,
      neg_one_mul]

/-- A positive numerator, even or odd, sees identical signs on x and y
    when x = -y modulo that numerator and their 2-adic signs agree as below. -/
theorem signed_period {k x y : ℕ} (hk : 0 < k) (hx : x % 8 = 1) (hy : y % 8 = 7)
    (h : (k:ℤ) ∣ (x:ℤ)+y) : J(k | x) = J(k | y) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases he : k % 2 = 0
    · obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero he
      have hm : (m:ℤ) ∣ (x:ℤ)+y := dvd_trans (by
        rw [Nat.cast_mul]; exact dvd_mul_left _ _) h
      rw [Nat.cast_mul, Nat.cast_two, jacobiSym.mul_left, jacobiSym.mul_left,
        two17 (Or.inl hx), two17 (Or.inr hy), ih m (by omega) (by omega) hm]
    · have ho : Odd k := Nat.odd_iff.mpr (by omega)
      rw [jacobiSym.quadratic_reciprocity_one_mod_four' ho (show x % 4 = 1 by omega),
          flip3 ho (show y % 4 = 3 by omega)]
      exact cut (by rw [sub_neg_eq_add]; exact h)

/-- Periodicity in the denominator with the square removed by nonvanishing. -/
theorem right_sq {k x y v : ℕ} (hx : Odd x) (hy : Odd y) (hv : Odd v)
    (nz : J(k | x) ≠ 0) (h : (4:ℤ)*k ∣ (x:ℤ) - (v:ℤ)*v*y) : J(k | x) = J(k | y) := by
  have hcon : (v*v*y) % (4*k) = x % (4*k) := by
    apply Nat.modEq_iff_dvd.mpr
    push_cast
    exact h
  have hmul : J(k | x) = J(k | v*v*y) := by
    rw [jacobiSym.mod_right' k hx, jacobiSym.mod_right' k ((hv.mul hv).mul hy), hcon]
  rw [jacobiSym.mul_right' _ (hv.mul hv).pos.ne' hy.pos.ne',
      jacobiSym.mul_right' _ hv.pos.ne' hv.pos.ne', ← sq] at hmul
  exact unscale (p := v) k nz hmul

theorem divided_square {a D : ℤ} {e : ℕ} (he : Even e)
    (hd : (4096:ℤ)*D^2 ∣ a^2 * (2:ℤ)^e) :
    ∃ y : ℤ, a^2 * (2:ℤ)^e = D^2*y^2 := by
  obtain ⟨j, hj⟩ := he
  have h : a^2 * (2:ℤ)^e = (a*(2:ℤ)^j)^2 := by
    rw [hj, pow_add, mul_pow, sq ((2:ℤ)^j)]
  have hs : D^2 ∣ (a*(2:ℤ)^j)^2 := by
    rw [← h]
    exact dvd_trans (dvd_mul_left _ _) hd
  obtain ⟨y, hy⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ (0:ℕ))).mp hs
  exact ⟨y, by rw [h, hy, mul_pow]⟩

end ReciprocalSums.CrossPrime.Symbol
