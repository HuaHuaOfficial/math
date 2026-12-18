import DotsCrossKPrimary
import DotsCrossKRank
import DotsCorank

/-! Exact ordinary primary layer at a failed chart, not an abstract bound
on an unrelated finite group.  No finiteness of Sha is assumed. -/
noncomputable section
namespace DotsLift.CrossPrime.Triad
open DotsCurve (byTwo Corank cotype_exists corank_bound layer layer_growth)
open scoped Classical
variable {α β x y : ℚ} (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β)
include ha hb hab

theorem all_finite (h8 : Nat.card (Sel α β) = 8)
    (h : EveryChart α β x y) (hx : ¬SplitChart α β x y) :
    ∀ P : Points α β, IsOfFinAddOrder P := by
  intro P
  by_contra hp
  exact hx (from_point ha hb hab h8 P hp h)

theorem exact_layer (h8 : Nat.card (Sel α β) = 8)
    (h : EveryChart α β x y) (hx : ¬SplitChart α β x y) :
    Nat.card (byTwo (SelInf α β)).ker = 2 := by
  have h2 := (obstruction ha hb hab h8 h hx).2
  have ht := all_finite ha hb hab h8 h hx
  have he : Function.Bijective (atTwo α β) := ⟨atTwo_inj ht,atTwo_surj ha hb hab⟩
  exact (Nat.card_eq_of_bijective (atTwo α β) he).trans h2

theorem power_control (h8 : Nat.card (Sel α β) = 8)
    (h : EveryChart α β x y) (hx : ¬SplitChart α β x y) (n : ℕ) :
    Finite (layer (SelInf α β) n) ∧ Nat.card (layer (SelInf α β) n) ≤ 2^n := by
  have h2 := exact_layer ha hb hab h8 h hx
  let _ := Nat.finite_of_card_ne_zero (h2.trans_ne (by decide))
  obtain ⟨hf,hh⟩ := layer_growth (SelInf α β) n
  rw [h2] at hh
  exact ⟨hf,hh⟩

theorem at_most_one (h8 : Nat.card (Sel α β) = 8)
    (h : EveryChart α β x y) (hx : ¬SplitChart α β x y) :
    (∃ r, Corank (SelInf α β) r) ∧ ∀ r, Corank (SelInf α β) r → r ≤ 1 := by
  have h2 := exact_layer ha hb hab h8 h hx
  let _ := Nat.finite_of_card_ne_zero (h2.trans_ne (by decide))
  exact ⟨cotype_exists (diagram α β).primary h2.le,fun _ => corank_bound h2.le⟩

end DotsLift.CrossPrime.Triad
#print axioms DotsLift.CrossPrime.Triad.exact_layer
#print axioms DotsLift.CrossPrime.Triad.power_control
#print axioms DotsLift.CrossPrime.Triad.at_most_one
