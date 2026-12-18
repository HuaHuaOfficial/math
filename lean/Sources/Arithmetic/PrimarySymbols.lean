import AstraPrimaryAlgebra
import AstraPrimaryReciprocity

/-! The first reciprocal calculation makes C square.
    The second forces the determinant to be ±1 modulo eight. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraPrimary
open scoped NumberTheorySymbols
variable {d n r : ℕ} [hp : Fact r.Prime] {B C a b : ℤ}

theorem coefficient_square (hr : r%8=1) (hn : Odd n)
    (he : B^2+(d:ℤ)*C^2=(r:ℤ)^n) : IsSquare (C:ZMod r) := by
  apply (nat_abs_square hr).mp
  apply product_square
  intro q hq hd
  by_cases h2 : q=2
  · subst q;simpa using two_square hr
  have : Fact q.Prime := ⟨hq⟩
  apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by omega : r%4=1) h2).mpr
  apply odd_square hn
  have hh := congrArg (fun z : ℤ => (z:ZMod q)) he
  push_cast at hh
  rw [reduce_zero hd,zero_pow (by decide : 2≠0),mul_zero,add_zero] at hh
  rw [←hh]
  exact IsSquare.sq _

theorem det_mod_eight (hr : r%8=1) (hn : Odd n)
    (he : B^2+(d:ℤ)*C^2=(r:ℤ)^n) (ha : a^2+(d:ℤ)*b^2=2^(n+2))
    (ho : Odd (a*C-b*B)) (hu : ((a*C-b*B:ℤ):ZMod r)≠0)
    (hs : IsSquare ((a*C-b*B:ℤ):ZMod r)) :
    (a*C-b*B).natAbs%8=1 ∨ (a*C-b*B).natAbs%8=7 := by
  apply reciprocal_eight hr ho hu hs
  have ho' := Nat.odd_iff.mp (Int.natAbs_odd.mpr ho)
  apply jacobi_product _ _ (by omega)
  intro q hq hd
  have : Fact q.Prime := ⟨hq⟩
  have h2 : (2:ZMod q)≠0 := by
    have ht : ¬q∣2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).not.mpr (by
      intro h
      subst q
      omega)
    simpa using (ZMod.natCast_eq_zero_iff 2 q).not.mpr ht
  have hv : (r:ZMod q)≠0 := by
    intro hz
    have hqr := (Nat.prime_dvd_prime_iff_eq hq hp.out).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp hz)
    subst q
    exact hu (reduce_zero hd)
  have hz := reduce_zero hd
  have ha' := congrArg (fun z : ℤ => (z:ZMod q)) ha
  have he' := congrArg (fun z : ℤ => (z:ZMod q)) he
  push_cast at ha' he' hz ⊢
  exact ⟨mul_ne_zero h2 hv,determinant_square hn h2 ha' he' hv hz⟩

end G5.AstraPrimary
#print axioms G5.AstraPrimary.coefficient_square
#print axioms G5.AstraPrimary.det_mod_eight

