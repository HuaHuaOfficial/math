import DotsScaled
import G5Boundary

/-! Conditional assembly. The only two named propositions still consumed
are an existence-only prime theorem and a rational Hasse principle for
one explicit everywhere-soluble intersection. Neither is declared an axiom. -/

namespace DotsTerminal
open DotsCover DotsScaled Reciprocal

/-- Narrowed arithmetic input. -/
def AllPrimeSelections : Prop :=
  ∀ K : ℕ, 32≤K → 4∣K → PrimeSelectionScaled K

/-- Narrowed geometric input; classes are defined using actual rational
    squareclass pairs with points over ℝ and every ℚ_[p]. -/
def EightClassTransfer : Prop :=
  ∀ m c : ℚ, 0 < m → m<1 → c<0 → Every m 1 c →
    Finite (Classes m) → Nat.card (Classes m)=8 → Cover m 1 c

theorem point_input (hs : AllPrimeSelections) (ht : EightClassTransfer) : PointInput := by
  intro N hN ε he
  let K : ℕ := 4*(N+5)
  have hk : 32≤K := by unfold K;omega
  have hd : 4∣K := dvd_mul_right _ _
  obtain ⟨t,m,c,hl,hr,hm,hm1,hmε,hshape,hc,hy,hfin,hcard,hcover,-⟩ :=
    frontier_of_selection hk hd (hs K hk hd) he
  obtain ⟨x,y,hx,hxy⟩ := hcover.mp (ht m c hm hm1 hc hy hfin hcard)
  rw [show 4*((N:ℚ)+5)=(K:ℚ) by unfold K;push_cast;rfl]
  exact ⟨t,m,x,y,hl,hr,hm,hmε,hshape,hx,hxy⟩

theorem threshold_of_inputs (hs : AllPrimeSelections) (ht : EightClassTransfer) :
    IsLeast {g : ℕ | Universal g} 5 :=
  threshold_five_of_points (point_input hs ht)

theorem family_of_inputs (hs : AllPrimeSelections) (ht : EightClassTransfer) :
    ∀ n : ℕ, 5 ≤ n → ∀ N : ℕ, 2 ≤ N → Solves n N :=
  threshold_upper_of_points (point_input hs ht)

/-- Re-expression of the finite-list receiver in the user's exact statement. -/
theorem five_of_universal (hs : Universal 5) :
    ∀ N : ℕ, N ≥ 2 →
    ∃ a b c d e : ℕ,
      a > 0 ∧ b > 0 ∧ c > 0 ∧ d > 0 ∧ e > 0 ∧
      (a : ℚ) / (b + c + d + e) +
      (b : ℚ) / (a + c + d + e) +
      (c : ℚ) / (a + b + d + e) +
      (d : ℚ) / (a + b + c + e) +
      (e : ℚ) / (a + b + c + d) = (N : ℚ) := by
  intro N hN
  obtain ⟨x,hx,he⟩ := hs 5 le_rfl N hN
  refine ⟨x 0,x 1,x 2,x 3,x 4,hx 0,hx 1,hx 2,hx 3,hx 4,?_⟩
  rw [← he]
  unfold Reciprocal.value
  simp only [Fin.sum_univ_succ]
  norm_num
  ring_nf

theorem five_term_conjecture_of_inputs (hs : AllPrimeSelections) (ht : EightClassTransfer) :
    ∀ N : ℕ, N ≥ 2 →
    ∃ a b c d e : ℕ,
      a > 0 ∧ b > 0 ∧ c > 0 ∧ d > 0 ∧ e > 0 ∧
      (a : ℚ) / (b + c + d + e) +
      (b : ℚ) / (a + c + d + e) +
      (c : ℚ) / (a + b + d + e) +
      (d : ℚ) / (a + b + c + e) +
      (e : ℚ) / (a + b + c + d) = (N : ℚ) :=
   five_of_universal (family_of_inputs hs ht)

end DotsTerminal
#print axioms DotsTerminal.point_input
#print axioms DotsTerminal.threshold_of_inputs
#print axioms DotsTerminal.family_of_inputs
#print axioms DotsTerminal.five_of_universal
#print axioms DotsTerminal.five_term_conjecture_of_inputs
