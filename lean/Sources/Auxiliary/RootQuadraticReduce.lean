import RootQuadraticSymbol

set_option autoImplicit false
noncomputable section
namespace G5.RootQR
open scoped NumberTheorySymbols

theorem gcd_of_dvd {a : ℤ} {m n : ℕ} (hc : a.gcd n = 1) (h : m ∣ n) :
    a.gcd m = 1 := by
  have hc' : Nat.Coprime a.natAbs n := by simpa only [Int.gcd_def, Int.natAbs_natCast] using hc
  simpa only [Int.gcd_def, Int.natAbs_natCast] using hc'.of_dvd_right h

theorem negative_norm {m p : ℕ} {a : ℤ} (hm : m ≠ 0) (hp : p % 8 = 7)
    (h : (m : ℤ) ∣ (p : ℤ) + a ^ 2) (hc : a.gcd m = 1) :
    J(m | p) = 1 := by
  obtain ⟨k,n,hn,he⟩ := odd_part m hm
  have hd : n ∣ m := he ▸ dvd_mul_left n (2^k)
  have hi : (n : ℤ) ∣ m := by exact_mod_cast hd
  rw [he, remove_two (Or.inr hp)]
  exact negative_norm_odd hn (by omega) (hi.trans h) (gcd_of_dvd hc hd)

theorem positive_norm {m p : ℕ} {a : ℤ} (hm : m ≠ 0) (hp : p % 8 = 1)
    (h : (m : ℤ) ∣ (p : ℤ) - a ^ 2) (hc : a.gcd m = 1) :
    J(m | p) = 1 := by
  obtain ⟨k,n,hn,he⟩ := odd_part m hm
  have hd : n ∣ m := he ▸ dvd_mul_left n (2^k)
  have hi : (n : ℤ) ∣ m := by exact_mod_cast hd
  rw [he, remove_two (Or.inl hp)]
  exact positive_norm_one hn (by omega) (hi.trans h) (gcd_of_dvd hc hd)

theorem negative_product {t : ℕ} {q d B E : ℤ}
    (h : (t : ℤ) ∣ B^2*q + E^2*d)
    (hB : B.gcd t = 1) (hE : E.gcd t = 1) (hd : d.gcd t = 1) :
    J(q*d | t) = J(-1 | t) := by
  have he : J(B^2*(q*d) | t) = J((-1)*E^2*d^2 | t) := by
    apply congr_dvd
    convert dvd_mul_of_dvd_left h d using 1 <;> ring
  simpa only [jacobiSym.mul_left, jacobiSym.pow_left,
    jacobiSym.sq_one hB, jacobiSym.sq_one hE, jacobiSym.sq_one hd,
    one_mul, mul_one] using he

theorem pair_one_any {t q d : ℕ} {B E : ℤ}
    (ht : t ≠ 0) (hq : q % 8 = 1) (hd : d % 8 = 7)
    (h : (t : ℤ) ∣ B^2*(q:ℤ) + E^2*d)
    (hB : B.gcd t = 1) (hE : E.gcd t = 1) (hdt : (d:ℤ).gcd t = 1) :
    J(t | q) * J(t | d) = 1 := by
  obtain ⟨k,n,hn,he⟩ := odd_part t ht
  have hn' : n ∣ t := he ▸ dvd_mul_left n (2^k)
  have hi : (n : ℤ) ∣ t := by exact_mod_cast hn'
  have hprod := negative_product (hi.trans h) (gcd_of_dvd hB hn')
    (gcd_of_dvd hE hn') (gcd_of_dvd hdt hn')
  rw [he, remove_two (Or.inl hq), remove_two (Or.inr hd)]
  exact pair_one hn (by omega) (by omega) hprod

end G5.RootQR
#print axioms G5.RootQR.negative_norm
#print axioms G5.RootQR.negative_product
#print axioms G5.RootQR.pair_one_any
