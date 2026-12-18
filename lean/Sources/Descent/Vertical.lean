import ReceiverLines

/-! Describe the old CM isogenies and their neighbours inside A.
Vertical lattices have multiplier order ℤ+qA and two horizontal
neighbours are exactly the split ideal translates of the old class. -/

noncomputable section
namespace DotsCurve.Center.Receiver.CM
open scoped Classical nonZeroDivisors
variable {A : Type} [CommRing A] {q N : ℕ} {I : Ideal A}

/-- Lattice of a neighbour, viewed without changing the ambient order. -/
def ambient (I : Ideal A) (H : AddSubgroup I) : AddSubgroup A :=
  H.map I.toAddSubgroup.subtype

def Stable (L : AddSubgroup A) (z : A) : Prop :=
  ∀ x ∈ L, z*x ∈ L

def Suborder (q : ℕ) (z : A) : Prop :=
  ∃ a : ℤ, ∃ b : A, z = (a:A)+q*b

namespace Split
variable (e : Split A q)

abbrev sublat (I : Ideal A) (d : Option (ZMod q)) : AddSubgroup A :=
  ambient I (e.coord I d).ker

@[simp] theorem mem_left (x : A) (d : ZMod q) :
    x ∈ e.sublat I (some d) ↔ x ∈ I ∧ e.l x = d*e.r x := by
  constructor
  · rintro ⟨⟨x,hx⟩,h,rfl⟩
    exact ⟨hx,sub_eq_zero.mp h⟩
  rintro ⟨hx,h⟩
  exact ⟨⟨x,hx⟩,sub_eq_zero.mpr h,rfl⟩

@[simp] theorem mem_right (x : A) :
    x ∈ e.sublat I none ↔ x ∈ I ∧ e.r x = 0 := by
  constructor
  · rintro ⟨⟨x,hx⟩,h,rfl⟩
    exact ⟨hx,h⟩
  rintro ⟨hx,h⟩
  exact ⟨⟨x,hx⟩,h,rfl⟩

theorem horizontal (h : Clean I q) :
    e.sublat I (some 0) = (I * RingHom.ker e.l).toAddSubgroup ∧
    e.sublat I none = (I * RingHom.ker e.r).toAddSubgroup := by
  rw [h.ker_inf,h.ker_inf]
  constructor
  · ext x
    simp
  · ext x
    exact e.mem_right x

theorem reduce_order (x : A) : e.l x = e.r x ↔ Suborder q x := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ := ZMod.intCast_surjective (e.r x)
    obtain ⟨y,hy⟩ := e.ker (x-u) (by simp [hu,h]) (by simp [hu])
    exact ⟨u,y,by rw [← hy];abel⟩
  rintro ⟨u,y,rfl⟩
  simp

variable [hq : Fact q.Prime]

theorem vertical (h : Clean I q) (t : (ZMod q)ˣ) (z : A) :
    Stable (e.sublat I (some (t:ZMod q))) z ↔ Suborder q z := by
  rw [← e.reduce_order]
  constructor
  · intro hs
    obtain ⟨x,hx,hx'⟩ := e.pair_onto h t 1
    have hz := ((e.mem_left _ _).mp (hs x ((e.mem_left _ _).mpr
      ⟨x.property,by rw [hx,hx',mul_one]⟩))).2
    rw [map_mul,hx,map_mul,hx',mul_one,mul_comm (t:ZMod q)] at hz
    exact mul_right_cancel₀ t.ne_zero hz
  intro hz x hx
  obtain ⟨hm,he⟩ := (e.mem_left _ _).mp hx
  refine (e.mem_left _ _).mpr ⟨I.mul_mem_left z hm,?_⟩
  rw [map_mul,map_mul,hz,he]; ring

include e in
theorem strict_order : ∃ z : A, ¬ Suborder q z := by
  obtain ⟨x,hx,hx'⟩ := e.onto 0 1
  exact ⟨x,by rw [← e.reduce_order,hx,hx'];exact zero_ne_one⟩

theorem horizontal_iff (h : Clean I q) (d : Option (ZMod q)) :
    (∀ z, Stable (e.sublat I d) z) ↔ d = none ∨ d = some 0 := by
  constructor
  · intro hs
    by_contra! hn
    cases d with
    | none => exact hn.1 rfl
    | some r =>
      let t : (ZMod q)ˣ := Units.mk0 r (fun h => hn.2 (congrArg some h))
      obtain ⟨z,hz⟩ := e.strict_order
      exact hz ((e.vertical h t z).mp (hs z))
  rintro (rfl|rfl) z x hx
  · rw [(e.horizontal h).2] at *
    exact (I * RingHom.ker e.r).mul_mem_left z (show x ∈ I * RingHom.ker e.r from hx)
  · rw [(e.horizontal h).1] at *
    exact (I * RingHom.ker e.l).mul_mem_left z (show x ∈ I * RingHom.ker e.l from hx)

end Split
end DotsCurve.Center.Receiver.CM
#print axioms DotsCurve.Center.Receiver.CM.Split.horizontal
#print axioms DotsCurve.Center.Receiver.CM.Split.vertical
#print axioms DotsCurve.Center.Receiver.CM.Split.horizontal_iff