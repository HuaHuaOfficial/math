import AstraSymbol

/-!
# Residue characters and the local factors in quadratic reciprocity
-/
noncomputable section
namespace AstraHilbert
open scoped NumberTheorySymbols
variable {p q : ℕ} [hp : Fact p.Prime]

theorem eta_int (a : ℤ) (ha : ‖(a:ℚ_[p])‖=1) :
    eta (a:ℚ_[p])=bit (legendreSym p a) := by
  rw [eta,part_integer a ha,map_intCast]
  rfl

theorem uniformizer_unit (h : p≠2) (a : ℤ) (ha : ‖(a:ℚ_[p])‖=1) :
    H (p:ℚ_[p]) (a:ℚ_[p])=bit (legendreSym p a) := by
  rw [H_odd h,Hodd,ord_unit ha,show ord (p:ℚ_[p])=1 from by rw [ord,Padic.valuation_p,Int.cast_one],
    eta_int a ha]
  ring

theorem digit8_odd (hn : Odd q) : digit8 (q:ℚ_[2])=(q:ZMod 8) := by
  have h : ‖(q:ℚ_[2])‖=1 :=
    Padic.norm_natCast_eq_one_iff.mpr (Nat.prime_two.coprime_iff_not_dvd.mpr (by have := Nat.odd_iff.mp hn;omega))
  simpa using digit8_int q (by simpa using h)

theorem eps_odd (hn : Odd q) :
    eps (q:ℚ_[2])=if q%4=3 then 1 else 0 := by
  rw [eps,digit8_odd hn,e₄,ZMod.val_natCast,Nat.mod_mod_of_dvd q (by decide : 4∣8)]

theorem ord_odd_unit (hn : Odd q) : ord (q:ℚ_[2])=0 := by
  exact ord_unit (Padic.norm_natCast_eq_one_iff.mpr (Nat.prime_two.coprime_iff_not_dvd.mpr (by have := Nat.odd_iff.mp hn;omega)))

theorem ord_two : ord (2:ℚ_[2])=1 := by
  change ord ((2:ℕ):ℚ_[2])=1
  rw [ord,Padic.valuation_p,Int.cast_one]

theorem eps_two : eps 2=0 := by rw [eps,digit8_two];decide

theorem omg_two : omg 2=0 := by rw [omg,digit8_two];decide

theorem at_neg_one (h : p≠2) :
    H (p:ℚ_[p]) (-1)=H (p:ℚ_[2]) (-1) := by
  have ho := hp.out.odd_of_ne_two h
  have h₁ : H (p:ℚ_[p]) (-1)=bit (legendreSym p (-1)) := by
    simpa using uniformizer_unit h (-1) (by simp)
  rw [h₁,legendreSym.at_neg_one h,H_two,Htwo,ord_odd_unit ho,eps_odd ho,eps_neg_one,
    ord_unit (show ‖(-1:ℚ_[2])‖=1 by simp),zero_mul,zero_mul,mul_one,add_zero,add_zero]
  rcases (show p%4=1 ∨ p%4=3 by have := Nat.odd_iff.mp ho;omega) with hc|hc
  · rw [ZMod.χ₄_nat_one_mod_four hc,hc];decide
  rw [ZMod.χ₄_nat_three_mod_four hc,hc]; decide

theorem at_two (h : p≠2) :
    H (p:ℚ_[p]) 2=H (p:ℚ_[2]) 2 := by
  have ho := hp.out.odd_of_ne_two h
  have hh : ¬p ∣ 2 := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).not.mpr h
  have h₂ : H (p:ℚ_[p]) 2=bit (legendreSym p 2) := by
    simpa using uniformizer_unit h (2:ℤ) (by
      exact_mod_cast (Padic.norm_natCast_eq_one_iff (p:=p) (n:=2)).mpr (hp.out.coprime_iff_not_dvd.mpr hh))
  rw [h₂,legendreSym.at_two h,H_two,Htwo,ord_odd_unit ho,eps_two,
    ord_two,mul_zero,zero_mul,zero_add,zero_add,one_mul,omg,digit8_odd ho,e₈]

theorem outside_unit [hq : Fact q.Prime] (h : p≠q) : ‖(q:ℚ_[p])‖=1 :=
  Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr
    ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).not.mpr h))

theorem at_other_prime [hq : Fact q.Prime] (hp₂ : p≠2) (h : p≠q) :
    H (p:ℚ_[p]) (q:ℚ_[p])=bit (J(q | p)) := by
  rw [←jacobiSym.legendreSym.to_jacobiSym]
  simpa using uniformizer_unit hp₂ (q:ℤ) (by simpa using outside_unit h)

theorem prime_pair [hq : Fact q.Prime] (hp₂ : p≠2) (hq₂ : q≠2) (h : p≠q) :
    H (p:ℚ_[p]) (q:ℚ_[p]) + H (p:ℚ_[q]) (q:ℚ_[q]) = H (p:ℚ_[2]) (q:ℚ_[2]) := by
  have hop := hp.out.odd_of_ne_two hp₂
  have hoq := hq.out.odd_of_ne_two hq₂
  rw [at_other_prime hp₂ h,symm (p:ℚ_[q]),at_other_prime hq₂ h.symm,
    H_two,Htwo,ord_odd_unit hop,ord_odd_unit hoq,eps_odd hop,eps_odd hoq,
    zero_mul,zero_mul,add_zero,add_zero,
    ←jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp hop) (Nat.odd_iff.mp hoq)]
  have hc : J(q | p)=1 ∨ J(q | p)= -1 := by
    rw [←jacobiSym.legendreSym.to_jacobiSym]
    apply legendreSym.eq_one_or_neg_one
    rw [Int.cast_natCast,Ne,ZMod.natCast_eq_zero_iff]
    exact (Nat.prime_dvd_prime_iff_eq hp.out hq.out).not.mpr h
  rcases hc with hχ|hχ <;> by_cases h₁ : p%4=3 <;> by_cases h₂ : q%4=3 <;>
    simp only [hχ,h₁,h₂,and_self,and_false,false_and,ite_false,ite_true] <;> decide

end AstraHilbert
#print axioms AstraHilbert.at_neg_one
#print axioms AstraHilbert.at_two
#print axioms AstraHilbert.prime_pair
