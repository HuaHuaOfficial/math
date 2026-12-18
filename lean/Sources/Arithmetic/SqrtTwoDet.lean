import AstraSqrtTwoPrimitive

/-! Exact positive-coordinate reduction and the determinant factorization. -/
namespace G5.AstraSqrtTwo

theorem common_quotients {b e : ℤ} (hb : 0 < b) (he : 0 < e) :
    ∃ g B E : ℕ, 0 < g ∧ 0 < B ∧ 0 < E ∧ g = b.gcd e ∧
      b = (g:ℤ)*B ∧ e = (g:ℤ)*E ∧ B.Coprime E := by
  have h := Nat.gcd_pos_of_pos_left e.natAbs (show 0 < b.natAbs by omega)
  let g := b.natAbs.gcd e.natAbs
  have hd : g ∣ b.natAbs := Nat.gcd_dvd_left _ _
  have hd' : g ∣ e.natAbs := Nat.gcd_dvd_right _ _
  have hp : 0 < g := h
  refine ⟨g,b.natAbs/g,e.natAbs/g,hp,
    Nat.div_pos (Nat.le_of_dvd (by omega) hd) hp,
    Nat.div_pos (Nat.le_of_dvd (by omega) hd') hp,
    (Int.gcd_def _ _).symm,?_,?_,Nat.coprime_div_gcd_div_gcd h⟩
  · rw [← Nat.cast_mul,Nat.mul_div_cancel' hd,Int.natCast_natAbs,abs_of_pos hb]
  · rw [← Nat.cast_mul,Nat.mul_div_cancel' hd',Int.natCast_natAbs,abs_of_pos he]

variable {d q g B E T : ℕ} {a b c e : ℤ}

theorem split_identity (ha : a^2 - 2*b^2 = -(d:ℤ))
    (hc : c^2 - 2*e^2 = (q:ℤ)) (hb : b = (g:ℤ)*B) (he : e = (g:ℤ)*E) :
    ((B:ℤ)*c - a*E) * ((B:ℤ)*c + a*E) = (B:ℤ)^2*q + (E:ℤ)^2*d := by
  rw [hb] at ha
  rw [he] at hc
  linear_combination (B:ℤ)^2 * hc - (E:ℤ)^2 * ha

theorem determinant (hq : 0 < q) (hB : 0 < B) (hc0 : 0 < c)
    (ha : a^2 - 2*b^2 = -(d:ℤ)) (hc : c^2 - 2*e^2 = (q:ℤ))
    (hb : b = (g:ℤ)*B) (he : e = (g:ℤ)*E) :
    ∃ T : ℕ, 0 < T ∧ (T:ℤ) = (B:ℤ)*c - a*E ∧
      (T:ℤ) ∣ (B:ℤ)^2*q + (E:ℤ)^2*d := by
  have h := split_identity ha hc hb he
  have hp : 0 < ((B:ℤ)*c - a*E) * ((B:ℤ)*c + a*E) := by rw [h]; positivity
  have ht : 0 < (B:ℤ)*c - a*E := by
    by_contra! hx
    have h0 : 0 < (B:ℤ)*c := by positivity
    have h1 : 0 ≤ (B:ℤ)*c + a*E := by linarith
    exact hp.not_ge (mul_nonpos_of_nonpos_of_nonneg hx h1)
  refine ⟨((B:ℤ)*c - a*E).toNat,by omega,by omega,?_⟩
  rw [Int.toNat_of_nonneg ht.le,← h]
  exact dvd_mul_right _ _

end G5.AstraSqrtTwo
#check G5.AstraSqrtTwo.determinant
#print axioms G5.AstraSqrtTwo.common_quotients
#print axioms G5.AstraSqrtTwo.split_identity
#print axioms G5.AstraSqrtTwo.determinant
