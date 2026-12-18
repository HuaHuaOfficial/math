import RootIdealNorm
import RootQuadraticResidue
import AstraIdealTwin

/-! An elementary comparison of the genuine CM ideal parameter.
Both coordinates may have either sign. -/
set_option autoImplicit false
noncomputable section
namespace G5.RootIdealQR
open RootQR
open scoped NumberTheorySymbols

variable {d q h : ℕ} {a b A B : ℤ}

theorem coordinate_parity (hm : d%16=7) (hq : q%8=1 ∨ q%8=7)
    (hh : Odd h) (ha : a%4=1) (hn : A^2+(d:ℤ)*B^2=(q:ℤ)^h) :
    Odd (A-a*B) ∧ (q%8=7 → Odd B ∧
      ZMod.χ₄ ((A-a*B:ℤ):ZMod 4)= -ZMod.χ₄ (B:ZMod 4)) := by
  have hp := AstraRay.pair_mod_eight hm hh hn
  have hseven (he : q%8=7) : Odd B ∧
      ZMod.χ₄ ((A-a*B:ℤ):ZMod 4)= -ZMod.χ₄ (B:ZMod 4) := by
    obtain ⟨hA,hB⟩ := hp.2 he
    have hb : B%2=1 := by rw [Int.dvd_iff_emod_eq_zero] at hB;omega
    refine ⟨Int.odd_iff.mpr hb,?_⟩
    have hAz : (A:ZMod 4)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd A 4).mpr hA
    have haz : (a:ZMod 4)=1 := by
      change (a:ZMod 4)=((1:ℤ):ZMod 4)
      rw [ZMod.intCast_eq_intCast_iff']
      simpa using ha
    have he' : ((A-a*B:ℤ):ZMod 4)= -(B:ZMod 4) := by
      push_cast
      rw [hAz,haz,one_mul,zero_sub]
    rw [he',four_neg]
  refine ⟨?_,hseven⟩
  apply Int.odd_iff.mpr
  rcases hq with hq|hq
  · obtain ⟨hA,hB⟩ := hp.1 hq
    have hA' : A%2=1 := by rw [Int.dvd_iff_emod_eq_zero] at hA;omega
    have hB' : B%2=0 := Int.emod_eq_zero_of_dvd ((by decide : (2:ℤ)∣4).trans hB)
    rw [Int.sub_emod,Int.mul_emod,hA',hB']
    norm_num
  obtain ⟨hA,hB⟩ := hp.2 hq
  have hA' : A%2=0 := Int.emod_eq_zero_of_dvd ((by decide : (2:ℤ)∣4).trans hA)
  have hB' : B%2=1 := by rw [Int.dvd_iff_emod_eq_zero] at hB;omega
  have ha' : a%2=1 := by omega
  rw [Int.sub_emod,Int.mul_emod,hA',hB',ha']
  norm_num

theorem norm_symbols (hp : q.Prime) (hm : d%16=7) (hq : q%8=1 ∨ q%8=7)
    (hh : Odd h) (ha : a%4=1) (hab : a^2-2*b^2= -(d:ℤ))
    (hn : A^2+(d:ℤ)*B^2=(q:ℤ)^h)
    (hB : ¬(q:ℤ)∣B) (hT : ¬(q:ℤ)∣A-a*B) :
    J(-(A-a*B)*B | q)=J(2 | (A-a*B).natAbs) := by
  obtain ⟨ht,hs⟩ := coordinate_parity hm hq hh ha hn
  have he := shifted_norm_symbol hp hh hab hn hT
  have hqo : Odd q := Nat.odd_iff.mpr (by omega)
  rw [show -(A-a*B)*B=(-1)*(A-a*B)*B by ring,
    jacobiSym.mul_left,jacobiSym.mul_left,jacobiSym.at_neg_one hqo]
  rcases hq with hq|hq
  · rw [ZMod.χ₄_nat_one_mod_four (by omega : q%4=1),
      signed_recip_one ht (by omega),he,denominator_one hp hq hh hn hB]
    ring
  obtain ⟨hb,hχ⟩ := hs hq
  rw [ZMod.χ₄_nat_three_mod_four (by omega : q%4=3),
    signed_recip_three ht (by omega),he,hχ,denominator_three hp (by omega) hh hb hn hB]
  linear_combination J(2 | (A-a*B).natAbs) * four_square hb

variable [Fact q.Prime]

theorem norm_reciprocity (hm : d%16=7) (hq : q%8=1 ∨ q%8=7)
    (hh : Odd h) (ha : a%4=1) (hab : a^2-2*b^2= -(d:ℤ))
    (hn : A^2+(d:ℤ)*B^2=(q:ℤ)^h)
    (hB : ¬(q:ℤ)∣B) (hT : ¬(q:ℤ)∣A-a*B) :
    IsSquare ((a:ZMod q)-(A:ZMod q)/(B:ZMod q)) ↔
      ((A-a*B:ℤ):ZMod 16)^2=1 := by
  have hb : (B:ZMod q)≠0 := (ZMod.intCast_zmod_eq_zero_iff_dvd B q).not.mpr hB
  have he : (a:ZMod q)-(A:ZMod q)/(B:ZMod q)= (-(A-a*B:ℤ):ZMod q)/(B:ZMod q) := by
    push_cast
    field_simp
    ring
  have hi : IsSquare ((a:ZMod q)-(A:ZMod q)/(B:ZMod q)) ↔
      IsSquare ((-(A-a*B)*B:ℤ):ZMod q) := by
    rw [he]
    simpa only [Int.cast_mul,Int.cast_neg] using square_div_iff (x:=(-(A-a*B:ℤ):ZMod q)) hb
  have ht := (coordinate_parity hm hq hh ha hn).1
  have hc : (2:ℤ).gcd (A-a*B).natAbs=1 := by
    rw [show (2:ℤ)=((2:ℕ):ℤ) from rfl,Int.gcd_natCast_natCast]
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    have ho := Nat.odd_iff.mp (odd_abs ht)
    omega
  have hj := jacobiSym.eq_one_or_neg_one hc
  have hs := norm_symbols (Fact.out: q.Prime) hm hq hh ha hab hn hB hT
  rw [hi,←two_iff_square_sixteen ht]
  apply not_iff_not.mp
  rw [←ZMod.nonsquare_iff_jacobiSym_eq_neg_one,hs]
  constructor
  · intro hz h1
    rw [h1] at hz
    norm_num at hz
  intro hz
  exact hj.resolve_left hz

end G5.RootIdealQR
#print axioms G5.RootIdealQR.coordinate_parity
#print axioms G5.RootIdealQR.norm_symbols
#print axioms G5.RootIdealQR.norm_reciprocity
