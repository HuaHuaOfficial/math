import RootQuadraticReduce

set_option autoImplicit false
noncomputable section
namespace G5.RootQR
open scoped NumberTheorySymbols

theorem sign_opposite {t e : ℕ} (ht : Odd t) (he : Odd e) (h : (t+e)%4=0) :
    J(-1 | t) * J(-1 | e) = -1 := by
  rw [jacobiSym.at_neg_one ht, jacobiSym.at_neg_one he]
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp he) with h₁ | h₃
  · rw [ZMod.χ₄_nat_three_mod_four (by omega : t%4=3), ZMod.χ₄_nat_one_mod_four h₁]
    norm_num
  · rw [ZMod.χ₄_nat_one_mod_four (by omega : t%4=1), ZMod.χ₄_nat_three_mod_four h₃]
    norm_num

theorem symbol_product {d q B E T : ℕ} {a c : ℤ}
    (hd : d%8=7) (hq : q%8=1 ∨ q%8=7)
    (hB0 : B≠0) (hE0 : E≠0) (hT0 : T≠0)
    (hBa : (B:ℤ) ∣ (d:ℤ)+a^2) (hEc : (E:ℤ) ∣ (q:ℤ)-c^2)
    (haB : a.gcd B=1) (hcE : c.gcd E=1)
    (hT : (T:ℤ) ∣ (B:ℤ)^2*q+(E:ℤ)^2*d)
    (hBT : (B:ℤ).gcd T=1) (hET : (E:ℤ).gcd T=1) (hdT : (d:ℤ).gcd T=1)
    (hpar : q%8=7 → Odd E ∧ Odd T ∧ (T+E)%4=0) :
    J(-(T:ℤ)*E | q) * J((T:ℤ)*B | d) = 1 := by
  have hB := negative_norm hB0 hd hBa haB
  have hL : J(-(T:ℤ)*E | q) = J(-1 | q)*J(T | q)*J(E | q) := by
    rw [show -(T:ℤ)*E=(-1)*(T:ℤ)*E by ring, jacobiSym.mul_left, jacobiSym.mul_left]
  have hR : J((T:ℤ)*B | d)=J(T | d)*J(B | d) := jacobiSym.mul_left _ _ _
  rw [hL,hR,hB,mul_one]
  have reorg : (J(-1 | q)*J(T | q)*J(E | q))*J(T | d) =
      J(-1 | q)*(J(T | q)*J(T | d))*J(E | q) := by ring
  rw [reorg]
  rcases hq with hq | hq
  · have hE := positive_norm hE0 hq hEc hcE
    have hP := pair_one_any hT0 hq hd hT hBT hET hdT
    rw [hE,hP,mul_one,mul_one,jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),
      ZMod.χ₄_nat_one_mod_four (by omega : q%4=1)]
  · obtain ⟨he,ht,hs⟩ := hpar hq
    have hE := positive_norm_three he (by omega : q%4=3) hEc hcE
    have hP := pair_three ht (by omega : q%4=3) (by omega : d%4=3)
      (negative_product hT hBT hET hdT)
    rw [hE,hP,jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),
      ZMod.χ₄_nat_three_mod_four (by omega : q%4=3),neg_one_mul,neg_mul,
      sign_opposite ht he hs,neg_neg]

theorem symbols_equal {d q B E T : ℕ} {a c : ℤ}
    (hd : d%8=7) (hq : q%8=1 ∨ q%8=7)
    (hB0 : B≠0) (hE0 : E≠0) (hT0 : T≠0)
    (hBa : (B:ℤ) ∣ (d:ℤ)+a^2) (hEc : (E:ℤ) ∣ (q:ℤ)-c^2)
    (haB : a.gcd B=1) (hcE : c.gcd E=1)
    (hT : (T:ℤ) ∣ (B:ℤ)^2*q+(E:ℤ)^2*d)
    (hBT : (B:ℤ).gcd T=1) (hET : (E:ℤ).gcd T=1) (hdT : (d:ℤ).gcd T=1)
    (hpar : q%8=7 → Odd E ∧ Odd T ∧ (T+E)%4=0) :
    J(-(T:ℤ)*E | q) = J((T:ℤ)*B | d) := by
  have h := symbol_product hd hq hB0 hE0 hT0 hBa hEc haB hcE hT hBT hET hdT hpar
  rcases jacobiSym.trichotomy (-(T:ℤ)*E) q with hL | hL | hL <;>
    rcases jacobiSym.trichotomy ((T:ℤ)*B) d with hR | hR | hR <;> simp_all

end G5.RootQR
#print axioms G5.RootQR.symbol_product
#print axioms G5.RootQR.symbols_equal
