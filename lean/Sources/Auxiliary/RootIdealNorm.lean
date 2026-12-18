import RootIdealSigned

/-! Norm representations determine the denominator's residue symbol. -/
set_option autoImplicit false
noncomputable section
namespace G5.RootIdealQR
open RootQR
open scoped NumberTheorySymbols

theorem symbol_abs_one {t : ℤ} {q : ℕ} (hq : q%4=1) :
    J(t | q)=J(t.natAbs | q) := by
  have ho : Odd q := Nat.odd_iff.mpr (by omega)
  rcases Int.natAbs_eq t with he|he
  · nth_rw 1 [he]
  nth_rw 1 [he]
  rw [jacobiSym.neg _ ho,ZMod.χ₄_nat_one_mod_four hq,one_mul]

theorem power_recip_one {q h n : ℕ} {a : ℤ} (hp : q.Prime) (hq : q%8=1)
    (hh : Odd h) (hn : n≠0) (hqn : ¬q∣n) (he : (n:ℤ)∣(q:ℤ)^h-a^2) :
    J(n | q)=1 := by
  obtain ⟨k,m,hm,hnm⟩ := odd_part n hn
  have hd : m∣n := hnm ▸ dvd_mul_left m (2^k)
  have hi : (m:ℤ)∣n := by exact_mod_cast hd
  have hc : (q:ℤ).gcd m=1 := by
    rw [Int.gcd_natCast_natCast]
    exact hp.coprime_iff_not_dvd.mpr (fun h => hqn (h.trans hd))
  rw [hnm,remove_two (Or.inl hq),
    jacobiSym.quadratic_reciprocity_one_mod_four' hm (by omega)]
  exact square_norm_symbol hh (jacobiSym.ne_zero hc) (hi.trans he)

theorem denominator_one {q h : ℕ} {d A B : ℤ} (hp : q.Prime) (hq : q%8=1)
    (hh : Odd h) (hn : A^2+d*B^2=(q:ℤ)^h) (hb : ¬(q:ℤ)∣B) : J(B | q)=1 := by
  rw [symbol_abs_one (by omega : q%4=1)]
  have hBn : B≠0 := fun h => hb (h ▸ dvd_zero _)
  apply power_recip_one (a:=A) hp hq hh (by omega : B.natAbs≠0)
  · intro h
    exact hb (Int.natAbs_dvd_natAbs.mp (by simpa using h))
  apply abs_dvd
  use d*B
  linear_combination -hn

theorem denominator_three {q h : ℕ} {d A B : ℤ} (hp : q.Prime) (hq : q%4=3)
    (hh : Odd h) (hB : Odd B) (hn : A^2+d*B^2=(q:ℤ)^h) (hb : ¬(q:ℤ)∣B) :
    J(B | q)=ZMod.χ₄ (B:ZMod 4) := by
  have hd : (B.natAbs:ℤ)∣(q:ℤ)^h-A^2 := by
    apply abs_dvd
    use d*B
    linear_combination -hn
  rw [signed_recip_three hB hq,
    square_norm_symbol hh (prime_symbol_nonzero hp hb) hd,mul_one]

theorem four_square {t : ℤ} (ht : Odd t) : ZMod.χ₄ (t:ZMod 4)^2=1 := by
  have hn : ¬(2:ℤ)∣t := by
    rw [Int.dvd_iff_emod_eq_zero]
    have := Int.odd_iff.mp ht
    omega
  have hf : ∀ x : ZMod 4,
      ZMod.castHom (by decide : 2∣4) (ZMod 2) x≠0 → ZMod.χ₄ x^2=1 := by decide
  apply hf
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd t 2).not.mpr hn

end G5.RootIdealQR
#print axioms G5.RootIdealQR.denominator_one
#print axioms G5.RootIdealQR.denominator_three
