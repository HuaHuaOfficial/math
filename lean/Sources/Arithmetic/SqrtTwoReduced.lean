import AstraSqrtTwoDet
import AstraSqrtTwoCoprime
import AstraSqrtTwoParity

/-! Complete arithmetic input for the split-square-root reciprocity
calculation, with actual representatives and all denominator tests. -/
namespace G5.AstraSqrtTwo

theorem reduced {d q : ℕ} {a b c e : ℤ} (hd : d.Prime) (hq : q.Prime) (hne : q ≠ d)
    (ha : a^2 - 2*b^2 = -(d:ℤ)) (hb : 0 < b) (ha4 : a ≡ 1 [ZMOD 4])
    (hb4 : b ≡ 0 [ZMOD 4]) (hc : c^2 - 2*e^2 = (q:ℤ)) (hc0 : 0 < c) (he : 0 < e) :
    ∃ g B E T : ℕ, Reduced d q a b c e g B E T := by
  obtain ⟨g,B,E,hg,hB,hE,hgcd,hb',he',hBE⟩ := common_quotients hb he
  obtain ⟨T,hT,ht,hdvd⟩ := determinant hq.pos hB hc0 ha hc hb' he'
  obtain ⟨hab,hdb⟩ := primitive_prime (a:=a) (b:=b) hd
    (by rw [ha,Int.natAbs_neg,Int.natAbs_natCast])
  obtain ⟨hce,hqe⟩ := primitive_prime (a:=c) (b:=e) hq (by rw [hc,Int.natAbs_natCast])
  have haB := primitive_part (B:=B) hab (by rw [hb']; exact dvd_mul_left _ _)
  have hcE := primitive_part (B:=E) hce (by rw [he']; exact dvd_mul_left _ _)
  obtain ⟨hBT,hET⟩ := coordinate_gcd ht hBE haB hcE
  obtain ⟨hdg,hdB⟩ := split_nondvd hdb hb'
  obtain ⟨hqg,hqE⟩ := split_nondvd hqe he'
  have hdnT := prime_nondvd hd hq hne hdB hdvd
  have hqnT : ¬q ∣ T := prime_nondvd (E:=B) hq hd hne.symm hqE (by rwa [add_comm])
  exact ⟨g,B,E,T,hg,hB,hE,hT,hgcd,hb',he',ht,hdvd,hBE,haB,hcE,hBT,hET,
    prime_det_gcd hd hdnT,prime_det_gcd hq hqnT,hdb,hqe,hdg,hqg,hdB,hqE,hdnT,hqnT,
    mod_seven ha4 hb4 hc hb' he' ht⟩

theorem representatives {d q : ℕ} (hd : d.Prime) (hq : q.Prime) (hne : q ≠ d)
    (hd8 : d % 8 = 7) (hq8 : q % 8 = 1 ∨ q % 8 = 7) :
    ∃ (a b c e : ℤ) (g B E T : ℕ),
      a^2 - 2*b^2 = -(d:ℤ) ∧ 0 < b ∧ a ≡ 1 [ZMOD 4] ∧ b ≡ 0 [ZMOD 4] ∧
      c^2 - 2*e^2 = (q:ℤ) ∧ 0 < c ∧ 0 < e ∧ Reduced d q a b c e g B E T := by
  obtain ⟨a,b,ha,hb,ha4,hb4⟩ := negative_rep_eight hd hd8
  obtain ⟨c,e,hc,hc0,he⟩ := positive_rep hq hq8
  obtain ⟨g,B,E,T,hr⟩ := reduced hd hq hne ha hb ha4 hb4 hc hc0 he
  exact ⟨a,b,c,e,g,B,E,T,ha,hb,ha4,hb4,hc,hc0,he,hr⟩

end G5.AstraSqrtTwo
#check G5.AstraSqrtTwo.reduced
#check G5.AstraSqrtTwo.representatives
#print axioms G5.AstraSqrtTwo.reduced
#print axioms G5.AstraSqrtTwo.representatives
