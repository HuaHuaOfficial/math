import AstraSqrtTwoPrimitive

/-! The sign in reciprocity at a second prime congruent to seven.
The congruence on T survives removal of the common divisor. -/
namespace G5.AstraSqrtTwo

variable {d q g B E T : ℕ} {a b c e : ℤ}

theorem odd_factors {x y : ℤ} (h : (x*y) % 2 = 1) : x % 2 = 1 ∧ y % 2 = 1 := by
  rw [Int.mul_emod] at h
  rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with h₁|h₁
  · rw [h₁,zero_mul] at h
    omega
  · rw [h₁,one_mul] at h
    omega

theorem cancel_odd_four {x y : ℤ} (hx : x % 2 = 1) (h : (x*y) % 4 = 0) :
    y % 4 = 0 := by
  obtain ⟨i,hi⟩ : ∃ i : ℤ, x = 2*i+1 := ⟨x/2,by omega⟩
  obtain ⟨j,hj⟩ : ∃ j : ℤ, x*y = 4*j := ⟨x*y/4,by omega⟩
  have he : y = 4*(x*j-(i*i+i)*y) := by
    rw [hi] at hj ⊢
    linear_combination (2*i+1) * hj
  omega

theorem det_mod_four (ha : a ≡ 1 [ZMOD 4]) (hB : (B:ℤ) % 4 = 0)
    (hT : (T:ℤ) = (B:ℤ)*c - a*E) : (T:ℤ) ≡ -(E:ℤ) [ZMOD 4] := by
  obtain ⟨i,hi⟩ : ∃ i : ℤ, a = 4*i+1 := ⟨a/4,by unfold Int.ModEq at ha; omega⟩
  obtain ⟨j,hj⟩ : ∃ j : ℤ, (B:ℤ) = 4*j := ⟨(B:ℤ)/4,by omega⟩
  have he : (T:ℤ) = 4*(j*c-i*E)-E := by rw [hT,hj,hi]; ring
  unfold Int.ModEq
  omega

theorem mod_seven (ha : a ≡ 1 [ZMOD 4]) (hb : b ≡ 0 [ZMOD 4])
    (hc : c^2 - 2*e^2 = (q:ℤ)) (hB : b = (g:ℤ)*B) (hE : e = (g:ℤ)*E)
    (hT : (T:ℤ) = (B:ℤ)*c - a*E) (hq : q % 8 = 7) :
    Odd E ∧ Odd T ∧ (T:ℤ) ≡ -(E:ℤ) [ZMOD 4] := by
  have he : e % 2 = 1 := by
    have hm := square_mod_four c
    have hn := square_mod_four e
    omega
  rw [hE] at he
  obtain ⟨hg,he'⟩ := odd_factors he
  have hB' := cancel_odd_four (y:=(B:ℤ)) hg (by rw [← hB]; unfold Int.ModEq at hb; omega)
  have ht := det_mod_four ha hB' hT
  refine ⟨Nat.odd_iff.mpr (by omega),Nat.odd_iff.mpr ?_,ht⟩
  unfold Int.ModEq at ht
  omega

end G5.AstraSqrtTwo
#check G5.AstraSqrtTwo.mod_seven
#print axioms G5.AstraSqrtTwo.cancel_odd_four
#print axioms G5.AstraSqrtTwo.det_mod_four
#print axioms G5.AstraSqrtTwo.mod_seven
