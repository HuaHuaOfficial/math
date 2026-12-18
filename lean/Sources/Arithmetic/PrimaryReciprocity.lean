import Mathlib

/-! Rational quadratic reciprocity for composite coordinates. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraPrimary
open scoped NumberTheorySymbols
variable {r : ℕ} [Fact r.Prime] {B : ℤ} {x : ZMod r}

theorem neg_one_square (hr : r%8=1) : IsSquare (-1:ZMod r) :=
  ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)

theorem two_square (hr : r%8=1) : IsSquare (2:ZMod r) :=
  (ZMod.exists_sq_eq_two_iff (by omega : r≠2)).mpr (.inl hr)

theorem neg_square (hr : r%8=1) (hx : IsSquare x) : IsSquare (-x) := by
  simpa using (neg_one_square hr).mul hx

theorem nat_abs_square (hr : r%8=1) :
    IsSquare (B.natAbs:ZMod r) ↔ IsSquare (B:ZMod r) := by
  rw [←Int.cast_natCast,Int.natCast_natAbs]
  rcases le_total 0 B with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,Int.cast_neg]
  exact ⟨fun e => by simpa using neg_square hr e,neg_square hr⟩

theorem reduce_zero {q : ℕ} (h : q∣B.natAbs) : (B:ZMod q)=0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr h)

theorem product_square (r : ℕ) (n : ℕ)
    (h : ∀ q : ℕ, q.Prime → q∣n → IsSquare (q:ZMod r)) : IsSquare (n:ZMod r) := by
  induction n using Nat.recOnMul with
  | zero => rw [Nat.cast_zero];exact ⟨0,by ring⟩
  | one => rw [Nat.cast_one];exact IsSquare.one
  | prime q hq => exact h q hq dvd_rfl
  | mul a b ha hb =>
    rw [Nat.cast_mul]
    exact (ha fun q hq hd => h q hq (dvd_mul_of_dvd_left hd _)).mul
      (hb fun q hq hd => h q hq (dvd_mul_of_dvd_right hd _))

theorem jacobi_product (x : ℤ) (n : ℕ) (hn : n≠0)
    (h : ∀ q : ℕ, q.Prime → q∣n → (x:ZMod q)≠0 ∧ IsSquare (x:ZMod q)) :
    J(x | n)=1 := by
  induction n using Nat.recOnMul with
  | zero => exact (hn rfl).elim
  | one => exact jacobiSym.one_right _
  | prime q hq =>
    let : Fact q.Prime := ⟨hq⟩
    obtain ⟨hu,hs⟩ := h q hq dvd_rfl
    rw [←jacobiSym.legendreSym.to_jacobiSym]
    exact (legendreSym.eq_one_iff _ hu).mpr hs
  | mul a b ha hb =>
    obtain ⟨ha0,hb0⟩ := mul_ne_zero_iff.mp hn
    rw [jacobiSym.mul_right' x ha0 hb0,
      ha ha0 (fun q hq hd => h q hq (dvd_mul_of_dvd_left hd _)),
      hb hb0 (fun q hq hd => h q hq (dvd_mul_of_dvd_right hd _)),mul_one]

theorem reciprocal_eight (hr : r%8=1) (hb : Odd B) (hn : (B:ZMod r)≠0)
    (hs : IsSquare (B:ZMod r)) (he : J(2*(r:ℤ) | B.natAbs)=1) :
    B.natAbs%8=1 ∨ B.natAbs%8=7 := by
  have ho := Int.natAbs_odd.mpr hb
  have ht : (B.natAbs:ZMod r)≠0 := fun h =>
    hn (reduce_zero ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have hj := (legendreSym.eq_one_iff' r ht).mpr ((nat_abs_square hr).mpr hs)
  rw [jacobiSym.mul_left,jacobiSym.quadratic_reciprocity_one_mod_four
    (by omega : r%4=1) ho,←jacobiSym.legendreSym.to_jacobiSym r,hj,mul_one,
    jacobiSym.at_two ho,ZMod.χ₈_nat_eq_if_mod_eight] at he
  split_ifs at he <;> first | assumption | contradiction

end G5.AstraPrimary
#print axioms G5.AstraPrimary.nat_abs_square
#print axioms G5.AstraPrimary.reciprocal_eight

