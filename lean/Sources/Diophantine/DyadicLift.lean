import DotsDyadicPair
import DotsDyadicEntry
import DotsExactGoal

/-! A single arbitrary positive five-term solution is enough, without
any imposed seed geometry. Equal marked entries already meet the CP12
construction exactly; otherwise the cubic displacement retains the two
dyadic invariants without changing the target. -/
set_option autoImplicit false
namespace DotsDyadic
open Reciprocal
local notation "d₂" => padicNorm 2

lemma length_cap (l : List ℚ) (h : ∀ a ∈ l, a < 1) : l.sum ≤ (l.length : ℚ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have h0 := h a (by simp)
      have h1 := ih (fun y hy => h y (by simp [hy]))
      simp only [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith

theorem dyadic_lift (N m : ℕ) (p q : ℚ) (l : List ℚ)
    (h : Normal N (p::q::l)) (he : d₂ p = d₂ q) (hu : d₂ p ≠ 1) :
    Solves ((p::q::l).length+m) N := by
  induction m generalizing p q l with
  | zero => exact solves_of_normal _ _ h
  | succ m ih =>
    obtain ⟨hp,hp'⟩ := h.1 p (by simp)
    obtain ⟨hq,hq'⟩ := h.1 q (by simp)
    by_contra bad
    have hn : p ≠ q := by
      intro hh
      subst q
      apply bad
      have hs := h.2.1
      simp only [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at hs
      have hl := length_cap l (fun a ha => (h.1 a (by simp [ha])).2)
      have hh' : (1:ℚ)/2 ≤ p := by linarith
      apply solves_lift N (m+1) p p (1-p) l h
      refine ⟨sub_pos.mpr hp',hh',hh',by linarith,by linarith,?_⟩
      rw [sub_self,abs_zero,zero_mul]
      linarith
    obtain ⟨a,b,z,ha,hb,hz,hs,hi,he',hu'⟩ := append_pair hp hq hp' hq' he hu hn
    have ho : Normal N (a::b::z::l) := by
      refine ⟨?_,?_,?_⟩
      · intro t ht
        simp only [List.mem_cons] at ht
        rcases ht with rfl|rfl|rfl|h'
        · exact ha
        · exact hb
        · exact hz
        · exact h.1 t (by simp [h'])
      · have hs' := h.2.1
        simp only [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at hs' ⊢
        linarith
      · have hi' := h.2.2
        simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at hi' ⊢
        linarith
    apply bad
    convert ih a b (z::l) ho he' hu' using 1
    simp only [List.length_cons]
    omega

theorem from_five {N : ℕ} (h : Solves 5 N) (n : ℕ) (hn : 5 ≤ n) : Solves n N := by
  obtain ⟨p,q,l,hl,h0,he,hu⟩ := entry h
  have hr := dyadic_lift N (n-5) p q l h0 he hu
  convert hr using 1
  simp only [List.length_cons]
  omega

theorem five_iff_each (N : ℕ) : Solves 5 N ↔ ∀ n : ℕ, 5 ≤ n → Solves n N :=
  ⟨from_five,fun h => h 5 le_rfl⟩

end DotsDyadic

namespace DotsExact
open Reciprocal

theorem original_iff_full : OriginalFive ↔ Full := by
  refine ⟨fun h => full_iff.mpr ?_,fun h => h.1⟩
  exact fun n hn N hN => DotsDyadic.from_five (original_iff.mp h N hN) n hn

theorem original_iff_least : OriginalFive ↔ IsLeast {g : ℕ | Universal g} 5 :=
  ⟨fun h => (original_iff_full.mp h).2.2.2.1,fun h => (full_iff.mpr h.1).1⟩

theorem strict_iff_least : DotsStrict.Five ↔ IsLeast {g : ℕ | DotsStrict.SignedUniversal g} 5 := by
  refine ⟨fun h => (original_iff_full.mp (integer_iff.mpr h)).2.2.2.2.2,?_⟩
  intro h
  exact integer_iff.mp ((full_iff.mpr ((DotsStrict.universal_iff 5).mp h.1)).1)

end DotsExact
#check DotsDyadic.from_five
#check DotsExact.original_iff_full
#check DotsExact.original_iff_least
#check DotsExact.strict_iff_least
#print axioms DotsDyadic.entry
#print axioms DotsDyadic.append_pair
#print axioms DotsDyadic.dyadic_lift
#print axioms DotsDyadic.from_five
#print axioms DotsDyadic.five_iff_each
#print axioms DotsExact.original_iff_full
#print axioms DotsExact.original_iff_least
#print axioms DotsExact.strict_iff_least
