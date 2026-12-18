import Mathlib

/-! Exact no-wrap reconstruction for a finite-group cube whose vertices
actually lie in one integer interval. -/
noncomputable section
open Finset
open scoped BigOperators Classical
namespace DotsIntervalCube

theorem centered_cast_injective {M : ℕ} {N a b : ℤ} (hM : 2*N < (M:ℤ))
    (ha : -N ≤ a ∧ a ≤ N) (hb : -N ≤ b ∧ b ≤ N)
    (heq : (a : ZMod M) = (b : ZMod M)) : a=b := by
  have hs : ((a+N:ℤ):ZMod M) = ((b+N:ℤ):ZMod M) := by
    push_cast
    rw [heq]
  have hmod := (ZMod.intCast_eq_intCast_iff' (a+N) (b+N) M).mp hs
  rw [Int.emod_eq_of_lt (by omega) (by omega),
    Int.emod_eq_of_lt (by omega) (by omega)] at hmod
  omega

/-- The actual integer representatives in the interval determine
the unwrapped cube. -/
theorem cube_lift {I : Type*} [DecidableEq I] {M : ℕ} {N : ℤ}
    (hM : 2*N < (M:ℤ)) (v : Finset I → ℤ)
    (hv : ∀ S, 0 ≤ v S ∧ v S ≤ N)
    (a : ZMod M) (d : I → ZMod M)
    (hm : ∀ S, (v S : ZMod M) = a + ∑ i ∈ S, d i) :
    ∀ S, v S = v ∅ + ∑ i ∈ S, (v {i} - v ∅) := by
  have edge (i : I) (S : Finset I) (hi : i∉S) :
      v (insert i S) - v S = v {i} - v ∅ := by
    have hh:=hv S
    have hh₂:=hv (insert i S)
    have h₀:=hv (∅ : Finset I)
    have h₁:=hv ({i}:Finset I)
    apply centered_cast_injective hM
    · omega
    · omega
    · push_cast
      simp only [hm, sum_insert hi, sum_singleton, sum_empty]
      ring
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi hS =>
    rw [sum_insert hi]
    linarith [edge i S hi]

theorem cube_lift_data_unique {I : Type*} [DecidableEq I] (v : Finset I→ℤ)
    (a b : ℤ) (d e : I→ℤ)
    (h₁ : ∀ S, v S = a + ∑ i∈S, d i)
    (h₂ : ∀ S, v S = b + ∑ i∈S, e i) :
    a=b ∧ d=e := by
  have heq : a=b := by simpa using (h₁ ∅).symm.trans (h₂ ∅)
  refine ⟨heq,?_⟩
  funext i
  have h := (h₁ {i}).symm.trans (h₂ {i})
  simp only [sum_singleton,heq] at h
  omega

#print axioms centered_cast_injective
#print axioms cube_lift
#print axioms cube_lift_data_unique
end DotsIntervalCube
