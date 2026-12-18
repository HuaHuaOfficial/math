import PrimeCone

namespace DotsFiveTerm

/-- Multiplying by the odd-parity factors at 3 and 5 cannot turn a
    nonsquare congruent to 1 mod 8 into a square. -/
theorem discriminant_probe_prime (D : ℕ) (hD : 0 < D) (hmod : D % 8 = 1)
    (hns : ¬ IsSquare D) :
    ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ Odd (D.factorization p) := by
  classical
  by_contra! hn
  let a := D.factorization 3 % 2
  let b := D.factorization 5 % 2
  let W := 3^a * 5^b
  have ha : a ≤ 1 := by dsimp [a]; omega
  have hb : b ≤ 1 := by dsimp [b]; omega
  have ha2 : 3^a = 1+2*a := by interval_cases a <;> norm_num
  have hb2 : 5^b = 1+4*b := by interval_cases b <;> norm_num
  have hW : W = (1+2*a)*(1+4*b) := by dsimp [W]; rw [ha2,hb2]
  have hWpos : W ≠ 0 := by dsimp [W]; positivity
  have h₂ : D.factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    omega
  have he (p : ℕ) (hp : p.Prime) : Even ((D*W).factorization p) := by
    have h3 : Nat.Prime 3 := by decide
    have h5 : Nat.Prime 5 := by decide
    change Even ((D*(3^a*5^b)).factorization p)
    rw [Nat.factorization_mul (ne_of_gt hD) hWpos, Nat.factorization_mul
      (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide)),
      h3.factorization_pow,h5.factorization_pow]
    simp only [Finsupp.add_apply,Finsupp.single_apply]
    rcases eq_or_ne p 3 with rfl | hp₃
    · simp [a,Nat.even_iff]
      omega
    rcases eq_or_ne p 5 with rfl | hp₅
    · simp [b,Nat.even_iff]
      omega
    simp [Ne.symm hp₃, Ne.symm hp₅]
    by_cases hp₂ : p = 2
    · subst p
      simp [h₂]
    · have hp7 : 7 ≤ p := by
        by_contra! hsmall
        have hpos := hp.two_le
        interval_cases p <;> norm_num at *
      exact hn p hp hp7
  obtain ⟨r,hr⟩ := Nat.isSquare_iff_even_factorization.2 he
  have hDodd : D % 2 = 1 := by omega
  have hWodd : W % 2 = 1 := by
    rw [hW,Nat.mul_mod]
    have h1 : (1+2*a)%2=1 := by omega
    have h2 : (1+4*b)%2=1 := by omega
    rw [h1,h2]
  have hrOdd : r % 2 = 1 := by
    have hh := congrArg (· % 2) hr
    rw [Nat.mul_mod D W,Nat.mul_mod r r,hDodd,hWodd] at hh
    by_contra hne
    have hz : r%2=0 := by omega
    rw [hz] at hh
    norm_num at hh
  have hr8 : r*r % 8 = 1 := by
    rw [Nat.mul_mod]
    have ho : (r%8)%2=1 := by omega
    have hlt : r%8 < 8 := by omega
    interval_cases h : r%8 <;> norm_num at *
  have hW8 : W % 8 = 1 := by
    have hh := congrArg (· % 8) hr
    rw [Nat.mul_mod D W,hmod,hr8,one_mul,Nat.mod_mod] at hh
    exact hh
  have hWi : W = 1+2*a+4*b+8*(a*b) := by rw [hW]; ring
  have hs : a=0 ∧ b=0 := by omega
  have hWo : W = 1 := by dsimp [W]; simp [hs.1,hs.2]
  exact hns ⟨r,by simpa [hWo] using hr⟩

/-- The discriminant has an odd-valuation prime outside K(K−1) and 2,3,5. -/
theorem discriminant_specific_probe (K : ℕ) (hK : 32 ≤ K) (h4 : 4 ∣ K) :
    ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧
      Odd (((K-9)*(K-25)).factorization p) ∧ ¬p ∣ K*(K-1) := by
  let D := (K-9)*(K-25)
  have hpD : 0 < D := Nat.mul_pos (by omega) (by omega)
  have hD8 : D % 8 = 1 := by
    have hs : (K-9)%8=(K-25)%8 := by omega
    have hR : (K-9)%8 = 3 ∨ (K-9)%8 = 7 := by
      have hh := Nat.mod_eq_zero_of_dvd h4
      omega
    dsimp [D]
    rw [Nat.mul_mod,←hs]
    rcases hR with h | h <;> rw [h]
  have hDi : (D:ℤ) = ((K:ℤ)-9)*((K:ℤ)-25) := by
    dsimp [D]
    simp only [Nat.cast_sub (show 9 ≤ K by omega),
      Nat.cast_sub (show 25 ≤ K by omega), Nat.cast_ofNat]
  have hDsq : ¬ IsSquare D := by
    rintro ⟨s,hs⟩
    have hh : (s:ℤ)^2=(D:ℤ) := by exact_mod_cast (show s^2 = D by simpa [pow_two] using hs.symm)
    rw [hDi] at hh
    have hi : 4 ∣ (K:ℤ) := by exact_mod_cast h4
    exact (norm_discriminant K (by exact_mod_cast hK) hi).2 ⟨s,hh⟩
  obtain ⟨p,hp,hp7,hOdd⟩ := discriminant_probe_prime D hpD hD8 hDsq
  refine ⟨p,hp,hp7,hOdd,?_⟩
  have hpd : p ∣ D :=
    (hp.dvd_iff_one_le_factorization (ne_of_gt hpD)).2 (by
      obtain ⟨j,hj⟩ := hOdd
      omega)
  have hn2 : ¬p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have hn3 : ¬p ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega
  have hn5 : ¬p ∣ 5 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega
  have hn8 : ¬p ∣ 8 := by
    intro hd
    apply hn2
    exact hp.dvd_of_dvd_pow (show p ∣ 2^3 by exact hd)
  have hn9 : ¬p ∣ 9 := by
    intro hd
    apply hn3
    exact hp.dvd_of_dvd_pow (show p ∣ 3^2 by exact hd)
  have hn25 : ¬p ∣ 25 := by
    intro hd
    apply hn5
    exact hp.dvd_of_dvd_pow (show p ∣ 5^2 by exact hd)
  have hn24 : ¬p ∣ 24 := by
    intro hd
    exact (hp.dvd_mul.mp (show p ∣ 3*8 by exact hd)).elim hn3 hn8
  intro hd
  rcases hp.dvd_mul.mp hd with hk | hk
  · rcases hp.dvd_mul.mp hpd with ha | hb
    · exact hn9 (by simpa only [show K-(K-9)=9 by omega] using Nat.dvd_sub hk ha)
    · exact hn25 (by simpa only [show K-(K-25)=25 by omega] using Nat.dvd_sub hk hb)
  · rcases hp.dvd_mul.mp hpd with ha | hb
    · exact hn8 (by simpa only [show (K-1)-(K-9)=8 by omega] using Nat.dvd_sub hk ha)
    · exact hn24 (by simpa only [show (K-1)-(K-25)=24 by omega] using Nat.dvd_sub hk hb)

end DotsFiveTerm
#print axioms DotsFiveTerm.discriminant_specific_probe
#print axioms DotsFiveTerm.discriminant_probe_prime
