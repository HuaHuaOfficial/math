import AstraSqrtTwoPrimitive

/-! The reduced determinant is coprime to both reduced coordinates
and to both norm primes, including when the unreduced rows have a
nontrivial common divisor. -/
namespace G5.AstraSqrtTwo

variable {d q g B E T : ℕ} {a b c e : ℤ}

theorem gcd_reduce {x y t : ℤ} (h : x.gcd y = 1)
    (h₁ : ∀ u : ℤ, u ∣ x → u ∣ t → u ∣ y) : x.gcd t = 1 := by
  have hx := Int.gcd_dvd_left x t
  have ht := Int.gcd_dvd_right x t
  have hy := h₁ _ hx ht
  have hd := Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hx) (Int.natAbs_dvd_natAbs.mpr hy)
  rw [Int.natAbs_natCast,← Int.gcd_def,h] at hd
  exact Nat.eq_one_of_dvd_one hd

theorem coordinate_gcd (h : (T:ℤ) = (B:ℤ)*c - a*E)
    (hBE : B.Coprime E) (ha : a.gcd B = 1) (hc : c.gcd E = 1) :
    (B:ℤ).gcd T = 1 ∧ (E:ℤ).gcd T = 1 := by
  have ha' : a.natAbs.Coprime B := by simpa only [Int.gcd_def,Int.natAbs_natCast] using ha
  have hc' : c.natAbs.Coprime E := by simpa only [Int.gcd_def,Int.natAbs_natCast] using hc
  constructor
  · have h₀ : (B:ℤ).gcd (a*E) = 1 := by
      rw [Int.gcd_def,Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_natCast]
      exact ha'.symm.mul_right hBE
    apply gcd_reduce h₀
    intro u hu ht
    rw [h] at ht
    simpa using dvd_sub (dvd_mul_of_dvd_left hu c) ht
  · have h₀ : (E:ℤ).gcd ((B:ℤ)*c) = 1 := by
      rw [Int.gcd_def,Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_natCast]
      exact hBE.symm.mul_right hc'.symm
    apply gcd_reduce h₀
    intro u hu ht
    rw [h] at ht
    simpa only [sub_add_cancel] using dvd_add ht (dvd_mul_of_dvd_right hu a)

theorem prime_nondvd (hd : d.Prime) (hq : q.Prime) (hne : q ≠ d)
    (hB : ¬d ∣ B) (ht : (T:ℤ) ∣ (B:ℤ)^2*q + (E:ℤ)^2*d) : ¬d ∣ T := by
  intro hh
  have hd' : (d:ℤ) ∣ T := by exact_mod_cast hh
  have he : (d:ℤ) ∣ (B:ℤ)^2*q := by
    have hs := dvd_sub (hd'.trans ht) (dvd_mul_left (d:ℤ) ((E:ℤ)^2))
    simpa only [add_sub_cancel_right] using hs
  have hn : d ∣ B^2*q := by exact_mod_cast he
  rcases hd.dvd_mul.mp hn with h|h
  · exact hB (hd.dvd_of_dvd_pow h)
  · exact hne ((Nat.prime_dvd_prime_iff_eq hd hq).mp h).symm

theorem split_nondvd (h : ¬(d:ℤ) ∣ b) (hb : b = (g:ℤ)*B) :
    ¬d ∣ g ∧ ¬d ∣ B := by
  rw [hb] at h
  exact ⟨fun h' => h (dvd_mul_of_dvd_left (by exact_mod_cast h') _),
    fun h' => h (dvd_mul_of_dvd_right (by exact_mod_cast h') _)⟩

theorem prime_det_gcd (hd : d.Prime) (h : ¬d ∣ T) : (d:ℤ).gcd T = 1 := by
  rw [Int.gcd_def,Int.natAbs_natCast,Int.natAbs_natCast]
  exact hd.coprime_iff_not_dvd.mpr h

end G5.AstraSqrtTwo
#check G5.AstraSqrtTwo.coordinate_gcd
#check G5.AstraSqrtTwo.prime_nondvd
#print axioms G5.AstraSqrtTwo.coordinate_gcd
#print axioms G5.AstraSqrtTwo.prime_nondvd
#print axioms G5.AstraSqrtTwo.split_nondvd
#print axioms G5.AstraSqrtTwo.prime_det_gcd
