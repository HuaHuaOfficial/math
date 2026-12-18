import Mathlib

/-!
# Congruences of an odd-power generator above 2

Every odd prime factor of the second coordinate has 2 as a quadratic
residue. Multiplicativity and the norm equation then control the unit
root modulo eight.
-/
namespace AstraQuadraticOrder

theorem prime_factor_residue {p q h : ℕ} {a b : ℤ} (hq : q.Prime) (hq2 : q≠2)
    (hh : Odd h) (he : a^2+(p:ℤ)*b^2=2^(h+2)) (hd : q∣b.natAbs) :
    q%8=1 ∨ q%8=7 := by
  let : Fact q.Prime := ⟨hq⟩
  have ht : (2:ZMod q)≠0 := by
    have hi : ¬q∣2 := fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
    simpa using (ZMod.natCast_eq_zero_iff 2 q).not.mpr hi
  have hb : (b:ZMod q)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    (Int.natCast_dvd.mpr hd)
  have hz := congrArg (fun x : ℤ => (x:ZMod q)) he
  push_cast at hz
  rw [hb,zero_pow (by decide : 2≠0),mul_zero,add_zero] at hz
  obtain ⟨k,hk⟩ := hh
  rw [show h+2=(k+1)*2+1 by omega,pow_succ (2:ZMod q),pow_mul (2:ZMod q)] at hz
  apply (ZMod.exists_sq_eq_two_iff hq2).mp
  refine ⟨(a:ZMod q)/2^(k+1),?_⟩
  rw [← sq,div_pow,hz,mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero 2 (pow_ne_zero _ ht))]

theorem all_factors_residue (n : ℕ) (hn : n≠0)
    (h : ∀ q : ℕ, q.Prime → q∣n → q%8=1 ∨ q%8=7) : n%8=1 ∨ n%8=7 := by
  induction n using Nat.recOnMul with
  | zero => exact (hn rfl).elim
  | one => decide
  | prime q hq => exact h q hq dvd_rfl
  | mul a b ha hb =>
    obtain ⟨ha0,hb0⟩ := mul_ne_zero_iff.mp hn
    specialize ha ha0 (fun q hq hd => h q hq (dvd_mul_of_dvd_left hd _))
    specialize hb hb0 (fun q hq hd => h q hq (dvd_mul_of_dvd_right hd _))
    rw [Nat.mul_mod]
    rcases ha with ha|ha <;> rcases hb with hb|hb <;> rw [ha,hb] <;> decide

theorem coeff_square_mod (b : ℤ) (hb : b.natAbs%8=1 ∨ b.natAbs%8=7) :
    (b:ZMod 16)^2=1 := by
  have ht : (b.natAbs:ZMod 16)^2=1 := by
    let : Fact (1<16) := ⟨by decide⟩
    apply ZMod.val_injective
    rw [←Nat.cast_pow,ZMod.val_natCast,ZMod.val_one,pow_two,Nat.mul_mod]
    have h : b.natAbs%16=1 ∨ b.natAbs%16=7 ∨ b.natAbs%16=9 ∨ b.natAbs%16=15 := by omega
    rcases h with h|h|h|h <;> rw [h]
  have hu : ((b.natAbs:ℤ):ZMod 16)^2=1 := by simpa using ht
  rw [←Int.cast_pow,Int.natCast_natAbs,sq_abs,Int.cast_pow] at hu
  exact hu

theorem norm_residue {p h : ℕ} {a b : ℤ} (hm : p%16=7) (hp : 7<p)
    (hh : Odd h) (hb : ¬(2:ℤ)∣b) (he : a^2+(p:ℤ)*b^2=2^(h+2)) :
    3≤h ∧ (b.natAbs%8=1 ∨ b.natAbs%8=7) ∧ ((a:ZMod 8)=3 ∨
      (a:ZMod 8)=5) := by
  have hb0 : b≠0 := fun hz => hb (hz ▸ dvd_zero _)
  have hh3 : 3≤h := by
    by_contra h'
    obtain ⟨k,hk⟩ := hh
    have h1 : h=1 := by omega
    rw [h1] at he
    have hu : 1 ≤ b^2 := by have := sq_pos_of_ne_zero hb0;omega
    norm_num at he
    have hd := le_mul_of_one_le_right (Int.natCast_nonneg p) hu
    linarith [sq_nonneg a,show 8 < (p:ℤ) by omega]
  have hbm := all_factors_residue _ (Int.natAbs_ne_zero.mpr hb0) (by
    intro q hq hd
    have hq2 : q≠2 := by
      intro heq
      subst q
      apply hb
      simpa using Int.natCast_dvd.mpr hd
    exact prime_factor_residue hq hq2 hh he hd)
  have hp' : (p:ZMod 16)=7 := by
    let : Fact (1<16) := ⟨by decide⟩
    apply ZMod.val_injective
    rw [ZMod.val_natCast,hm]
    decide
  have ha : (a:ZMod 16)^2=9 := by
    have ht := congrArg (fun x : ℤ => (x:ZMod 16)) he
    push_cast at ht
    have ht0 : (2:ZMod 16)^(h+2)=0 := by
      rw [show h+2=(h-2)+4 by omega,pow_add,show (2:ZMod 16)^4=0 by decide,mul_zero]
    rw [hp',coeff_square_mod b hbm,ht0] at ht
    exact (by decide : ∀ z : ZMod 16, z^2+7*1=0 → z^2=9) _ ht
  have ha' : (a:ZMod 8)=3 ∨ (a:ZMod 8)=5 := by
    have hj : ∀ z : ZMod 16, z^2=9 → ZMod.castHom (by decide : 8∣16) (ZMod 8) z=3 ∨
        ZMod.castHom (by decide : 8∣16) (ZMod 8) z=5 := by decide
    simpa using hj _ ha
  exact ⟨hh3,hbm,ha'⟩

end AstraQuadraticOrder
#print axioms AstraQuadraticOrder.prime_factor_residue
#print axioms AstraQuadraticOrder.norm_residue
