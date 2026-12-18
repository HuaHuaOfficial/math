import AstraFrobRadicals
import RootQuadraticSymbol

/-!
A prescribed Frobenius sign detects a square in the prime field. For
q ∣ p+1 and p ≡ 3 mod 4 the two choices of the square root of 2 give
equivalent tests, since the product of their targets is q.
-/
set_option autoImplicit false
noncomputable section
namespace G5.AstraJoint
open AstraSelmer
open scoped NumberTheorySymbols

variable {p q : ℕ} [Fact p.Prime]

theorem norm_square (hp : p % 4 = 3) (hq : Odd q) (hpos : 0<q) (hlt : q<p)
    (hd : q ∣ p+1) : (q:ZMod p) ≠ 0 ∧ IsSquare (q:ZMod p) := by
  have hn : (q:ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr
    (fun h => hlt.not_ge (Nat.le_of_dvd hpos h))
  refine ⟨hn,(legendreSym.eq_one_iff' p hn).mp ?_⟩
  rw [jacobiSym.legendreSym.to_jacobiSym]
  apply RootQR.negative_norm_odd (a:=1) hq hp
  · simpa using (show (q:ℤ) ∣ ((p+1:ℕ):ℤ) by exact_mod_cast hd)
  simp

theorem conjugate_test {c e : ℤ} {x y : ZMod p}
    (hq : c^2 - 2 * e^2 = (q:ℤ)) (hn : (q:ZMod p) ≠ 0)
    (hs : IsSquare (q:ZMod p)) (hx : x^2=2) (hy : y^2=2) :
    (c:ZMod p)+(e:ZMod p)*x ≠ 0 ∧
    (IsSquare ((c:ZMod p)+(e:ZMod p)*x) ↔ IsSquare ((c:ZMod p)+(e:ZMod p)*y)) := by
  have hh : (c:ZMod p)^2 - 2 * (e:ZMod p)^2 = (q:ZMod p) := by
    simpa only [Int.cast_sub,Int.cast_pow,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] using
      congrArg (fun x : ℤ => (x:ZMod p)) hq
  have hprod : ((c:ZMod p)+(e:ZMod p)*x) * ((c:ZMod p)+(e:ZMod p)*(-x)) =
      (q:ZMod p) := by
    rw [←hh]
    linear_combination -(e:ZMod p)^2 * hx
  rw [←hprod] at hn hs
  refine ⟨left_ne_zero_of_mul hn,?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hy.trans hx.symm) with h|h
  · rw [h]
  rw [h]
  constructor
  · intro ha
    simpa only [mul_div_cancel_left₀ _ (left_ne_zero_of_mul hn)] using hs.div ha
  intro hb
  simpa only [mul_div_cancel_right₀ _ (right_ne_zero_of_mul hn)] using hs.div hb

variable {k : Type} [Field k] [CharP k p]

theorem signed_frobenius (ho : 2<p) {χ : ℤ} (hχ : χ = 1 ∨ χ = -1)
    {v : k} {a : ZMod p} (ha : a≠0)
    (hv : v^2=ZMod.castHom (dvd_refl p) k a)
    (hf : v^p=(χ:k)*v) : IsSquare a ↔ χ = 1 := by
  rcases hχ with h|h
  · rw [h, Int.cast_one, one_mul] at hf
    obtain ⟨t,ht⟩ := fixed_of_frobenius hf
    refine ⟨fun _ => h, fun _ => (isSquare_iff_exists_sq _).mpr ⟨t,?_⟩⟩
    apply (ZMod.castHom (dvd_refl p) k).injective
    rw [map_pow,ht,hv]
  rw [h,Int.cast_neg,Int.cast_one,neg_one_mul] at hf
  exact ⟨fun s => False.elim (nonsquare_frobenius ho ha hv hf s), fun e => by omega⟩

end G5.AstraJoint
#print axioms G5.AstraJoint.norm_square
#print axioms G5.AstraJoint.conjugate_test
#print axioms G5.AstraJoint.signed_frobenius
