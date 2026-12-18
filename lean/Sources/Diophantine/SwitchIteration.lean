import DotsSwitchDrop
import DotsSwitchChange

/-! CP170. In any family whose surplus models admit a genuine
square switch, integrality follows by decreasing the special
nullity. No chain length or terminal condition is part of the input.

The state set can contain all finite auxiliary sets. Adapted bases
may change at every step. This form uses one common free size, so
stabilization of a supplied arithmetic model is not inferred. -/
noncomputable section
namespace DotsCurve.Switch.Datum
open Matrix IsLocalRing

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R] [IsLocalRing R]

def Step (s : Set (Datum I R)) (d : Datum I R) : Prop :=
  ∃ (a e : Datum I R) (P Q : Matrix I I R) (i j : I),
    Change d a P Q ∧ Match a e i j ∧ e ∈ s ∧
    Function.Surjective (plane (a.M.map (residue R)) i j) ∧
    Reciprocity (a.M.map (residue R)) (e.M.map (residue R)) i j

def Supported (d : Datum I R) : Prop :=
  ∃ s : Set (Datum I R), d ∈ s ∧ ∀ a ∈ s, 1 < a.excess → Step s a

variable [IsDomain R] {d : Datum I R}

theorem Step.smaller {s : Set (Datum I R)} (h : Step s d) :
    ∃ e ∈ s, e.excess + 2 = d.excess ∧ (e.Integral → d.Integral) := by
  obtain ⟨a,e,P,Q,i,j,hc,hm,he,hf,hr⟩ := h
  refine ⟨e,he,?_,fun h₁ => hc.integral (hm.integral h₁)⟩
  exact (square_drop (hm.same.residue (residue R)) hr hf).trans hc.excess

theorem Supported.integral (h : d.Supported) : d.Integral := by
  obtain ⟨s,hd,hs⟩ := h
  suffices h : ∀ n : ℕ, ∀ a ∈ s, a.excess < n → a.Integral from
    h _ d hd (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun _ _ hh => (Nat.not_lt_zero _ hh).elim
  | succ n ih =>
    intro a ha hlt
    by_cases h₁ : a.excess ≤ 1
    · exact a.terminal h₁
    obtain ⟨e,he,hr,hc⟩ := (hs a ha (lt_of_not_ge h₁)).smaller
    exact hc (ih e he (by omega))

end DotsCurve.Switch.Datum
#print axioms DotsCurve.Switch.Datum.Step.smaller
#print axioms DotsCurve.Switch.Datum.Supported.integral