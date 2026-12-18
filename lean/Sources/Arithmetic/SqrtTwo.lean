import AstraSqrtTwoNorm

/-! Normalization of the negative norm representative by the unit
3 + 2√2, followed by sign choices on the two coordinates. -/
namespace G5.AstraSqrtTwo

theorem square_mod_four (x : ℤ) :
    (x^2 % 4 = 0 ∧ x % 2 = 0) ∨ (x^2 % 4 = 1 ∧ x % 2 = 1) := by
  obtain ⟨k,h|h⟩ : ∃ k : ℤ, x = 2*k ∨ x = 2*k+1 := ⟨x/2,by omega⟩
  · rw [h,show (2*k)^2 = 4*(k*k) by ring]
    omega
  · rw [h,show (2*k+1)^2 = 4*(k*k+k)+1 by ring]
    omega

theorem norm_one_unit (a b : ℤ) :
    (3*a+4*b)^2 - 2*(2*a+3*b)^2 = a^2 - 2*b^2 := by ring

theorem arrange_four {N : ℤ} (hN : N % 4 = 1) {a b : ℤ} (he : a^2 - 2*b^2 = N) :
    ∃ x y : ℤ, x^2 - 2*y^2 = N ∧ x % 2 = 1 ∧ y % 4 = 0 := by
  have ha := square_mod_four a
  have hb := square_mod_four b
  have h1 : a % 2 = 1 ∧ b % 2 = 0 := by omega
  by_cases h2 : b % 4 = 0
  · exact ⟨a,b,he,h1.1,h2⟩
  · exact ⟨3*a+4*b,2*a+3*b,(norm_one_unit a b).trans he,by omega,by omega⟩

theorem normalize_negative {N : ℤ} (hn : N < 0) (hN : N % 4 = 1)
    {a b : ℤ} (he : a^2 - 2*b^2 = N) :
    ∃ x y : ℤ, x^2 - 2*y^2 = N ∧ 0 < y ∧ x ≡ 1 [ZMOD 4] ∧ y ≡ 0 [ZMOD 4] := by
  obtain ⟨x,y,h,hx,hy⟩ := arrange_four hN he
  have hne : y ≠ 0 := by
    intro hz
    rw [hz] at h
    linarith [sq_nonneg x]
  have hy' : |y| ≡ 0 [ZMOD 4] := by
    unfold Int.ModEq
    rcases le_total 0 y with h|h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega
  by_cases hx' : x % 4 = 1
  · exact ⟨x,|y|,by rwa [sq_abs],abs_pos.mpr hne,by unfold Int.ModEq; omega,hy'⟩
  · exact ⟨-x,|y|,by rwa [sq_abs,neg_sq],abs_pos.mpr hne,by unfold Int.ModEq; omega,hy'⟩

theorem negative_rep_eight {d : ℕ} (hd : d.Prime) (h : d % 8 = 7) :
    ∃ a b : ℤ, a^2 - 2*b^2 = -(d:ℤ) ∧ 0 < b ∧ a ≡ 1 [ZMOD 4] ∧ b ≡ 0 [ZMOD 4] := by
  obtain ⟨a,b,he⟩ := (both_signs hd (Or.inr h)).2
  exact normalize_negative (by omega) (by omega) he

theorem negative_rep {d : ℕ} (hd : d.Prime) (h : d % 16 = 7) :
    ∃ a b : ℤ, a^2 - 2*b^2 = -(d:ℤ) ∧ 0 < b ∧ a ≡ 1 [ZMOD 4] ∧ b ≡ 0 [ZMOD 4] :=
  negative_rep_eight hd (by omega)

end G5.AstraSqrtTwo
#check G5.AstraSqrtTwo.negative_rep
#print axioms G5.AstraSqrtTwo.square_mod_four
#print axioms G5.AstraSqrtTwo.arrange_four
#print axioms G5.AstraSqrtTwo.normalize_negative
#print axioms G5.AstraSqrtTwo.negative_rep_eight
#print axioms G5.AstraSqrtTwo.negative_rep
