import AstraBasis
import AstraProjection

/-! A short nonzero element of every nonzero integral ideal by a single
pigeonhole argument. This works in any fixed integral basis. -/
open Finset
open scoped Classical
noncomputable section
namespace AstraMean.Lattice

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Infinite R]
    [Ring.HasFiniteQuotients R]

theorem short_element (e : ZBasis R) (a : Ideal R) (ha : a ≠ 0) :
    ∃ u : R, u ≠ 0 ∧ u ∈ a ∧ height (coord e u) ≤ (Ideal.absNorm a).sqrt := by
  let n := Ideal.absNorm a
  let T := square 0 (n.sqrt+1)
  have hN : Nat.card (R ⧸ a) ≠ 0 := by
    rw [← Ideal.absNorm_eq_natCard]
    exact fun h => ha (Ideal.absNorm_eq_zero_iff.mp h)
  let _ := Nat.finite_of_card_ne_zero hN
  let _ := Fintype.ofFinite (R ⧸ a)
  let F (p : ↥T) := Ideal.Quotient.mk a (elem e p)
  have hc : Fintype.card (R ⧸ a) < Fintype.card ↥T := by
    rw [← Nat.card_eq_fintype_card,← Ideal.absNorm_eq_natCard,Fintype.card_coe,square_card]
    exact Nat.lt_succ_sqrt n
  obtain ⟨p,q,hpq,he⟩ := Fintype.exists_ne_map_eq_of_card_lt F hc
  refine ⟨elem e p - elem e q,?_,?_,?_⟩
  · exact sub_ne_zero.mpr (fun h => hpq (Subtype.ext (elem_injective e h)))
  · exact Ideal.Quotient.eq.mp he
  · rw [coord_sub,coord_elem,coord_elem]
    obtain ⟨hp1,hp2⟩ := mem_product.mp p.property
    obtain ⟨hq1,hq2⟩ := mem_product.mp q.property
    exact max_le (Nat.le_of_lt_succ (segment_gap hp1 hq1))
      (Nat.le_of_lt_succ (segment_gap hp2 hq2))

def little (e : ZBasis R) (a : Ideal R) :=
  if h : a ≠ 0 then (short_element e a h).choose else 0

theorem little_spec (e : ZBasis R) (a : Ideal R) (ha : a ≠ 0) :
    little e a ≠ 0 ∧ little e a ∈ a ∧ height (coord e (little e a)) ≤ (Ideal.absNorm a).sqrt := by
  rw [little,dite_eq_left ha]
  exact (short_element e a ha).choose_spec

end AstraMean.Lattice
#check AstraMean.Lattice.short_element
#check AstraMean.Lattice.little_spec
#print axioms AstraMean.Lattice.short_element
#print axioms AstraMean.Lattice.little_spec
