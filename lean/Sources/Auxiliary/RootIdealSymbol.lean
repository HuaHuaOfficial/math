import RootQuadraticReduce

/-! Jacobi symbols for odd powers and primitive norm congruences. -/
set_option autoImplicit false
noncomputable section
namespace G5.RootIdealQR
open RootQR
open scoped NumberTheorySymbols

theorem symbol_odd_power {h : ℕ} (hh : Odd h) (a : ℤ) (n : ℕ) :
    J(a^h | n)=J(a | n) := by
  rw [jacobiSym.pow_left]
  rcases jacobiSym.trichotomy a n with he|he|he
  · simp only [he,zero_pow (show h≠0 by obtain ⟨k,hk⟩ := hh;omega)]
  · simp only [he,one_pow]
  · rw [he,hh.neg_one_pow]

theorem prime_symbol_nonzero {q : ℕ} (hp : q.Prime) {t : ℤ}
    (ht : ¬(q:ℤ)∣t) : J(q | t.natAbs)≠0 := by
  apply jacobiSym.ne_zero
  rw [Int.gcd_natCast_natCast]
  apply hp.coprime_iff_not_dvd.mpr
  intro he
  exact ht (Int.natAbs_dvd_natAbs.mp (by simpa using he))

theorem norm_symbol {q h n : ℕ} {c : ℤ} (hh : Odd h)
    (hn : J(q | n)≠0) (he : (n:ℤ)∣(q:ℤ)^h-2*c^2) :
    J(q | n)=J(2 | n) := by
  have hs := congr_dvd he
  rw [symbol_odd_power hh,jacobiSym.mul_left,jacobiSym.pow_left] at hs
  rcases jacobiSym.trichotomy c n with hc|hc|hc <;> simp_all

theorem square_norm_symbol {q h n : ℕ} {a : ℤ} (hh : Odd h)
    (hn : J(q | n)≠0) (he : (n:ℤ)∣(q:ℤ)^h-a^2) : J(q | n)=1 := by
  have hs := congr_dvd he
  rw [symbol_odd_power hh,jacobiSym.pow_left] at hs
  rcases jacobiSym.trichotomy a n with ha|ha|ha <;> simp_all

theorem abs_dvd {t x : ℤ} (ht : t∣x) : (t.natAbs:ℤ)∣x := by
  rcases Int.natAbs_eq t with he|he
  · rwa [←he]
  · rwa [he,neg_dvd] at ht

theorem shifted_norm_symbol {q h : ℕ} {d a b A B : ℤ}
    (hp : q.Prime) (hh : Odd h) (hab : a^2-2*b^2= -d)
    (hn : A^2+d*B^2=(q:ℤ)^h) (ht : ¬(q:ℤ)∣A-a*B) :
    J(q | (A-a*B).natAbs)=J(2 | (A-a*B).natAbs) := by
  apply norm_symbol (c:=b*B) hh (prime_symbol_nonzero hp ht)
  apply abs_dvd
  use A+a*B
  linear_combination -hn + hab * B^2

end G5.RootIdealQR
#print axioms G5.RootIdealQR.symbol_odd_power
#print axioms G5.RootIdealQR.shifted_norm_symbol
