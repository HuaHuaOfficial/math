import Mathlib

open scoped NumberTheorySymbols Function

namespace DotsFiveTerm

lemma coprime_replace_by_modEq {a b q : ℕ} (h : a ≡ b [MOD q]) (hb : b.Coprime q) :
    a.Coprime q := by
  change Nat.gcd a q = 1
  change Nat.gcd b q = 1 at hb
  rw [Nat.gcd_comm a q, Nat.gcd_rec q a, h, ← Nat.gcd_rec q b, Nat.gcd_comm q b]
  exact hb

theorem simultaneous_unit_crt {I : Type*} (S : Finset I) (q r : I → ℕ)
    (hq : ∀ i ∈ S, q i ≠ 0) (hr : ∀ i ∈ S, (r i).Coprime (q i))
    (hc : Set.Pairwise S (Nat.Coprime on q)) :
    ∃ a : ℕ, (∀ i ∈ S, a ≡ r i [MOD q i]) ∧ a.Coprime (∏ i ∈ S, q i) := by
  obtain ⟨a,ha⟩ := Nat.chineseRemainderOfFinset r q S hq hc
  refine ⟨a,ha,Nat.coprime_prod_right_iff.mpr ?_⟩
  intro i hi
  exact coprime_replace_by_modEq (ha i hi) (hr i hi)

/-- A nonzero residue cell for either Legendre sign at an odd prime. -/
theorem prime_unit_residue (p : ℕ) [Fact p.Prime] (hp₂ : p ≠ 2) (s : ℤ)
    (hs : s=1 ∨ s= -1) :
    ∃ r : ℕ, r.Coprime p ∧ J(r | p) = s := by
  rcases hs with h | h
  · exact ⟨1,by simp,by simp [h]⟩
  · let hp : p.Prime := Fact.out
    have : NeZero p := ⟨hp.ne_zero⟩
    have hc : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
    obtain ⟨v,hv⟩ := FiniteField.exists_nonsquare (F := ZMod p) hc
    have hz : v.val ≠ 0 := by
      intro hzero
      have hvzero : v = 0 := by
        simpa [hzero] using (ZMod.natCast_zmod_val v).symm
      exact hv (hvzero ▸ IsSquare.zero)
    have hlt : v.val < p := ZMod.val_lt v
    have hnodiv : ¬ p ∣ v.val := fun he => (not_le_of_gt hlt) (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) he)
    refine ⟨v.val,(hp.coprime_iff_not_dvd.mpr hnodiv).symm,?_⟩
    rw [h,ZMod.nonsquare_iff_jacobiSym_eq_neg_one,Int.cast_natCast,ZMod.natCast_zmod_val]
    exact hv

theorem mod_eight_sign_pair (s t : ℤ) (hs : s=1 ∨ s= -1)
    (ht : t=1 ∨ t= -1) :
    ∃ r : ℕ, Odd r ∧ r.Coprime 8 ∧ J(-1 | r) = s ∧ J(2 | r) = t := by
  rcases hs with hs | hs <;> rcases ht with ht | ht <;> subst s <;> subst t
  · refine ⟨1, by decide, by decide, ?_, ?_⟩
    · rw [jacobiSym.at_neg_one (by decide), ZMod.χ₄_nat_eq_if_mod_four] ; decide
    · rw [jacobiSym.at_two (by decide), ZMod.χ₈_nat_eq_if_mod_eight] ; decide
  · refine ⟨5, by decide, by decide, ?_, ?_⟩
    · rw [jacobiSym.at_neg_one (by decide), ZMod.χ₄_nat_eq_if_mod_four] ; decide
    · rw [jacobiSym.at_two (by decide), ZMod.χ₈_nat_eq_if_mod_eight] ; decide
  · refine ⟨7, by decide, by decide, ?_, ?_⟩
    · rw [jacobiSym.at_neg_one (by decide), ZMod.χ₄_nat_eq_if_mod_four] ; decide
    · rw [jacobiSym.at_two (by decide), ZMod.χ₈_nat_eq_if_mod_eight] ; decide
  · refine ⟨3, by decide, by decide, ?_, ?_⟩
    · rw [jacobiSym.at_neg_one (by decide), ZMod.χ₄_nat_eq_if_mod_four] ; decide
    · rw [jacobiSym.at_two (by decide), ZMod.χ₈_nat_eq_if_mod_eight] ; decide

theorem mod_eight_preserves_two_signs {a b : ℕ} (ha : Odd a) (hb : Odd b)
    (h : a ≡ b [MOD 8]) : J(-1 | a)=J(-1 | b) ∧ J(2 | a)=J(2 | b) := by
  have h4 : a % 4 = b % 4 := h.of_dvd (show 4 ∣ 8 by decide)
  constructor
  · simpa only [Int.reduceNeg,Int.natAbs_neg,Int.natAbs_one,mul_one] using
      (jacobiSym.mod_right (-1) ha).trans
        ((congrArg (jacobiSym (-1)) h4).trans (jacobiSym.mod_right (-1) hb).symm)
  · have h₁ : J(2 | a) = J(2 | a % 8) := jacobiSym.mod_right 2 ha
    have h₂ : J(2 | b) = J(2 | b % 8) := jacobiSym.mod_right 2 hb
    exact h₁.trans ((congrArg (jacobiSym 2) h).trans h₂.symm)

theorem residue_controls_prime_sign (p : ℕ) [Fact p.Prime] (hp₂ : p ≠ 2)
    (r₈ : ℕ) (s : ℤ) (hs : s=1 ∨ s= -1) :
    ∃ r : ℕ, r.Coprime p ∧ ∀ a : ℕ, Odd a →
      a ≡ r₈ [MOD 8] → a ≡ r [MOD p] → J(p | a) = s := by
  let ε : ℤ := if p%4=3 ∧ r₈%4=3 then -s else s
  have he : ε=1 ∨ ε= -1 := by
    dsimp [ε]; split <;> rcases hs with hs | hs <;> simp [hs]
  obtain ⟨r,hr,hrJ⟩ := prime_unit_residue p hp₂ ε he
  refine ⟨r,hr, ?_⟩
  intro a ha h8 hap
  have h4 : a%4=r₈%4 := h8.of_dvd (by decide : 4 ∣ 8)
  have hmod : (a:ℤ) % (p:ℤ) = (r:ℤ) % (p:ℤ) := by exact_mod_cast (show a%p=r%p from hap)
  have hJ : J(a | p) = ε := (jacobiSym.mod_left' hmod).trans hrJ
  have hpodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp₂
  have hrec := (jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp hpodd) (Nat.odd_iff.mp ha)).symm
  rw [hJ,h4] at hrec
  unfold ε at hrec
  split at hrec <;> simp_all

end DotsFiveTerm
#print axioms DotsFiveTerm.simultaneous_unit_crt
#print axioms DotsFiveTerm.prime_unit_residue
#print axioms DotsFiveTerm.mod_eight_sign_pair
#print axioms DotsFiveTerm.residue_controls_prime_sign
