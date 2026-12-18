import DotsMobFour

/-! A repeated pair and a different entry generate a pair and a
singleton disjoint from both. Neither can coincide with a third
value forming a geometric progression with the first two. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace DotsDyadic.Mobile
open Reciprocal
local notation "d₂" => padicNorm 2
variable {N : ℕ} {a b c d e : ℚ}


theorem Bad.transform (h : Bad N a a b c d) (hab : a ≠ b) :
    ∃ p q, Bad N p p q c d ∧ p ≠ q ∧ p ≠ a ∧ p ≠ b ∧ q ≠ a ∧ q ≠ b ∧
      ∀ t : ℚ, Triple a b t → p ≠ t ∧ q ≠ t := by
  have ha := h.ha
  have hb := h.hc
  let p := scale a a b / a
  let q := scale a a b / b
  have hp : (a+2*b)*p=b*(2*a+b) := by
    unfold p scale
    field_simp
    ring
  have hq : (a+2*b)*q=a*(2*a+b) := by
    unfold q scale
    field_simp
    ring
  have ne (K : ℚ) (hK : 0<K) : (a-b)*K≠0 := mul_ne_zero (sub_ne_zero.mpr hab) hK.ne'
  refine ⟨p,q,h.invert,?_,?_,?_,?_,?_,?_⟩
  · intro he
    rw [he] at hp
    exact ne (2*a+b) (by positivity) (by linear_combination hp-hq)
  · intro he
    rw [he] at hp
    exact ne (a+b) (by positivity) (by linear_combination hp)
  · intro he
    rw [he] at hp
    exact ne b hb (by linear_combination -hp)
  · intro he
    rw [he] at hq
    exact ne a ha (by linear_combination -hq)
  · intro he
    rw [he] at hq
    exact ne (2*(a+b)) (by positivity) (by linear_combination -hq)
  · intro t ht
    constructor
    · intro he
      rw [he] at hp
      rcases ht with eg|eg|eg
      · apply ne (a^2+3*a*b+b^2) (by positivity)
        linear_combination (a+2*b)*eg+b*hp
      · apply ne (2*b*(a+b)) (by positivity)
        linear_combination -(a+2*b)*eg-a*hp
      · apply ne (b*(a^2+a*b+b^2)) (by positivity)
        linear_combination ((a+2*b)*t+b*(2*a+b))*hp-(a+2*b)^2*eg
    · intro he
      rw [he] at hq
      rcases ht with eg|eg|eg
      · apply ne (a*(a+b)) (by positivity)
        linear_combination (a+2*b)*eg+b*hq
      · apply ne (2*a^2+3*a*b+2*b^2) (by positivity)
        linear_combination -(a+2*b)*eg-a*hq
      · apply ne (a*(4*a^2+7*a*b+4*b^2)) (by positivity)
        linear_combination (a+2*b)^2*eg-((a+2*b)*t+a*(2*a+b))*hq

theorem Bad.two_pairs (h : Bad N a a b b c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  obtain ⟨p,q,h',hpq,_,hpb,_,hqb,hg⟩ := h.transform hab
  obtain ⟨hpc,hqc⟩ := hg c (h.pair_gp hab hac hbc)
  exact h'.four hpq hpb hpc hqb hqc hbc

theorem Bad.rep (h : Bad N a a b a c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  obtain ⟨p,q,h',hpq,hpa,_,hqa,_,hg⟩ := h.transform hab
  obtain ⟨hpc,hqc⟩ := hg c (Or.inr (h.outer.fork hab hac hbc hab.symm hac.symm))
  exact h'.four hpq hpa hpc hqa hqc hac

theorem Bad.triple_pair (h : Bad N a a b a b) (hab : a ≠ b) : False := by
  obtain ⟨p,q,h',hpq,hpa,hpb,hqa,hqb,_⟩ := h.transform hab
  exact h'.four hpq hpa hpb hqa hqb hab

theorem Bad.four_same (h : Bad N a a b a a) (hab : a ≠ b) : False := by
  obtain ⟨p,q,h',hpq,hpa,_,hqa,_,_⟩ := h.transform hab
  exact h'.push.two_pairs hpa hpq hqa.symm

end DotsDyadic.Mobile
#print axioms DotsDyadic.Mobile.Bad.transform
#print axioms DotsDyadic.Mobile.Bad.four_same
#print axioms DotsDyadic.Mobile.Bad.rep
