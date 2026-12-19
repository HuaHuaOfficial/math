import ReciprocalSums.SimultaneousPrimes.CrossFaces

/-! A single sign relation cuts the three-bit cube down to four readings. -/
namespace ReciprocalSums.CrossPrime
set_option autoImplicit false
set_option maxHeartbeats 340000

private theorem sign_bits {a b c y : ℚ} (ha : 0 < a) (hb : b < 0) (hc : c < 0)
    (hy : 0 < y) (i j k : Fin 2) (hs : IsSquare (y/columns a b c i.val j.val k.val)) :
    j.val = k.val := by
  have hz : ¬ (columns a b c i.val j.val k.val < 0) := by
    intro h
    obtain ⟨z,he⟩ := hs
    exact (div_neg_of_pos_of_neg hy h).not_ge (he.symm ▸ mul_self_nonneg z)
  by_contra h
  apply hz
  rcases show (j.val=1 ∧ k.val=0) ∨ (j.val=0 ∧ k.val=1) by omega with h|h
  · rw [columns,h.1,h.2,pow_one,pow_zero,mul_one]
    exact mul_neg_of_pos_of_neg (pow_pos ha _) hb
  · rw [columns,h.1,h.2,pow_one,pow_zero,mul_one]
    exact mul_neg_of_pos_of_neg (pow_pos ha _) hc

theorem positive_rows {α β p Y x y : ℚ} (ha : 0 < α) (hab : β < α)
    (hY : Y < 0) (hy : 0 < y) (v : ThreeBits)
    (hx : IsSquare (x/keyValue α β p v))
    (hs : IsSquare (y/keyValue (α*(α-β)) (-(α-β)) Y v)) :
    Residues α β p Y x y := by
  obtain ⟨i,j,k⟩ := v
  have he := sign_bits (mul_pos ha (sub_pos.mpr hab)) (neg_neg_of_pos (sub_pos.mpr hab))
    hY hy i j k hs
  simp only [keyValue,columns,← he,mul_assoc,← mul_pow] at hx hs
  rcases show i.val = 0 ∨ i.val = 1 by omega with hi|hi <;>
    rcases show j.val = 0 ∨ j.val = 1 by omega with hj|hj
  · exact Or.inl (by simpa only [SquareTag,hi,hj,pow_zero,one_mul] using And.intro hx hs)
  · exact Or.inr (Or.inr (Or.inl (by
      simpa only [SquareTag,hi,hj,pow_zero,pow_one,one_mul,mul_assoc] using And.intro hx hs)))
  · exact Or.inr (Or.inl (by
      simpa only [SquareTag,hi,hj,pow_zero,pow_one,mul_one,mul_assoc] using And.intro hx hs))
  · exact Or.inr (Or.inr (Or.inr (by
      simpa only [SquareTag,hi,hj,pow_one,mul_assoc] using And.intro hx hs)))

end ReciprocalSums.CrossPrime
