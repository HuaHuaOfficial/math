import DotsExactSeed
import DotsStrict

/-! The exact natural-number question and the integral threshold,
together with all proved interfaces. No conditional theorem is exported
under the name reserved for the closed conjecture. -/
set_option autoImplicit false
namespace DotsExact
open Reciprocal

def OriginalFive : Prop :=
    ∀ N : ℕ, N ≥ 2 →
    ∃ a b c d e : ℕ,
      a > 0 ∧ b > 0 ∧ c > 0 ∧ d > 0 ∧ e > 0 ∧
      (a : ℚ) / (b + c + d + e) +
      (b : ℚ) / (a + c + d + e) +
      (c : ℚ) / (a + b + d + e) +
      (d : ℚ) / (a + b + c + e) +
      (e : ℚ) / (a + b + c + d) = (N : ℚ)

theorem original_iff : OriginalFive ↔ ∀ N : ℕ, 2 ≤ N → Solves 5 N := by
  constructor
  · intro h N hN
    obtain ⟨a,b,c,d,e,ha,hb,hc,hd,he,hf⟩ := h N hN
    let x : Fin 5 → ℕ := ![a,b,c,d,e]
    refine ⟨x,?_,?_⟩
    · intro i
      fin_cases i <;> first | exact ha | exact hb | exact hc | exact hd | exact he
    · rw [←hf]
      unfold value
      simp only [Fin.sum_univ_succ]
      norm_num [x]
      ring
  · intro h N hN
    obtain ⟨x,hx,he⟩ := h N hN
    refine ⟨x 0,x 1,x 2,x 3,x 4,hx 0,hx 1,hx 2,hx 3,hx 4,?_⟩
    rw [←he]
    unfold value
    simp only [Fin.sum_univ_succ]
    norm_num
    ring

theorem integer_iff : OriginalFive ↔ DotsStrict.Five :=
  original_iff.trans DotsStrict.integer_five_iff.symm

def Full : Prop :=
  OriginalFive ∧ ¬Solves 4 8 ∧
  (∀ n : ℕ, 5 ≤ n → ∀ N : ℕ, 2 ≤ N → Solves n N) ∧
  IsLeast {g : ℕ | Universal g} 5 ∧
  DotsStrict.Five ∧ IsLeast {g : ℕ | DotsStrict.SignedUniversal g} 5

theorem full_iff : Full ↔ Universal 5 := by
  refine ⟨fun h => h.2.2.1,fun u => ?_⟩
  exact ⟨original_iff.mpr (u 5 le_rfl),not_solves_four_eight,u,
    ⟨u,fun _ h => threshold_lower h⟩,DotsStrict.exact_readout u⟩

theorem full_of_single (h : SinglePointInput) : Full :=
  full_iff.mpr (upper_of_single h)

theorem five_of_single (h : SinglePointInput) :
    ∀ N : ℕ, N ≥ 2 →
    ∃ a b c d e : ℕ,
      a > 0 ∧ b > 0 ∧ c > 0 ∧ d > 0 ∧ e > 0 ∧
      (a : ℚ) / (b + c + d + e) +
      (b : ℚ) / (a + c + d + e) +
      (c : ℚ) / (a + b + d + e) +
      (d : ℚ) / (a + b + c + e) +
      (e : ℚ) / (a + b + c + d) = (N : ℚ) :=
  (full_of_single h).1

end DotsExact
#print DotsExact.OriginalFive
#print DotsExact.Full
#print DotsExact.SinglePointInput
#print Reciprocal.NegativePoint
#print axioms Reciprocal.not_solves_four_eight
#print axioms Reciprocal.solves_two
#print axioms DotsExact.original_iff
#print axioms DotsExact.integer_iff
#print axioms DotsExact.full_iff
#print axioms DotsExact.full_of_single
#print axioms DotsExact.five_of_single
