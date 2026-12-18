import DotsCrossSupport
import Mathlib.NumberTheory.Padics.RingHoms

/-!
Pass from rational square classes in the actual completions to the
two arithmetic blocks. Neither a Jacobi test nor a choice of global
representatives is an input to this bridge.
-/
namespace DotsLift.CrossPrime
open scoped NumberTheorySymbols
open Symbol
set_option autoImplicit false
set_option maxHeartbeats 400000

/-- No implicit primality instance is required when building a table. -/
def AtSquare (p : ℕ) (x : ℚ) : Prop :=
  ∀ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩; IsSquare (x:ℚ_[p])

namespace AtSquare

variable {p : ℕ} {x z : ℚ} {a : ℤ}

theorem integral [hp : Fact p.Prime] (h : AtSquare p x)
    (hx : x ≠ 0) (he : x = z^2*(a:ℚ)) : IsSquare (a:ℤ_[p]) := by
  have hz : z ≠ 0 := fun h0 => hx (by rw [he,h0]; simp)
  have hc : IsSquare (x:ℚ_[p]) := h hp.out
  have hz' : (z:ℚ_[p]) ≠ 0 := by exact_mod_cast hz
  have hu : IsSquare (a:ℚ_[p]) := by
    have hv := hc.div (IsSquare.sq (z:ℚ_[p]))
    rw [he,Rat.cast_mul,Rat.cast_pow,Rat.cast_intCast,mul_div_cancel_left₀ _ (pow_ne_zero 2 hz')] at hv
    exact hv
  obtain ⟨v,hv⟩ := (isSquare_iff_exists_sq _).mp hu
  have hn : ‖v‖ ≤ 1 := by
    have ht := PadicInt.norm_le_one (a:ℤ_[p])
    rw [PadicInt.norm_def,PadicInt.coe_intCast,hv,norm_pow] at ht
    nlinarith [norm_nonneg v]
  refine (isSquare_iff_exists_sq _).mpr ⟨⟨v,hn⟩,?_⟩
  apply PadicInt.ext
  exact hv

theorem symbol (h : AtSquare p x) (hp : p.Prime) (hx : x ≠ 0)
    (he : x = z^2*(a:ℚ)) (ha : J(a | p) ≠ 0) : J(a | p) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hs : IsSquare (a:ZMod p) := by
    simpa only [map_intCast] using (h.integral hx he).map PadicInt.toZMod
  exact ((jacobiSym.trichotomy a p).resolve_left ha).resolve_right
    (fun hn => ZMod.nonsquare_of_jacobiSym_eq_neg_one hn hs)

theorem dyadic {m : ℕ} (h : AtSquare 2 x) (hx : x ≠ 0)
    (he : x = z^2*(m:ℚ)) (ho : Odd m) : m % 8 = 1 := by
  have he' : x = z^2*((m:ℤ):ℚ) := by simpa only [Int.cast_natCast] using he
  have hs : IsSquare (m:ZMod 8) := by
    simpa only [Int.cast_natCast,map_natCast]
      using (h.integral hx he').map (PadicInt.toZModPow 3)
  have hf : ∀ u : ZMod 8, (u*u).val % 2 = 1 → (u*u).val = 1 := by decide
  obtain ⟨u,hu⟩ := hs
  have hv := congrArg ZMod.val hu
  rw [ZMod.val_natCast] at hv
  have hm := Nat.odd_iff.mp ho
  exact hv.trans (hf u (by omega))

theorem first {l₁ l₂ s t : ℕ} (h : AtSquare p x)
    (hp : p.Prime) (hx : 0 < x)
    (h₁ : J(l₁ | p) ≠ 0) (h₂ : J(l₂ | p) ≠ 0) (hs : J(s | p) ≠ 0) (ht : J(t | p) ≠ 0)
    {i j k m : ℕ} (he : x = z^2*(firstWord l₁ l₂ s t i j k m:ℚ)) :
    J(firstWord l₁ l₂ s t i j k m | p) = 1 := by
  refine h.symbol (a:=(firstWord l₁ l₂ s t i j k m:ℤ)) (z:=z) hp hx.ne' ?_ ?_
  · simpa only [Int.cast_natCast] using he
  · simp only [firstWord,Nat.cast_mul,Nat.cast_pow,jacobiSym.mul_left,jacobiSym.pow_left]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h₁) (pow_ne_zero _ h₂))
      (pow_ne_zero _ hs)) (pow_ne_zero _ ht)

theorem second {u n : ℕ} (h : AtSquare p x) (hp : p.Prime) (hx : x ≠ 0)
    (hp8 : p%8=5 ∨ p%8=7) (hu : J(u | p) ≠ 0) (hn : J(n | p) ≠ 0)
    {i j k m : ℕ} (he : x = z^2*(secondWord u n i j k m:ℚ)) :
    J(secondWord u n i j k m | p) = 1 := by
  have hsign : J(-1 | p) ≠ 0 := by
    rcases hp8 with ha|ha
    · rw [neg1 (p:=p) (by omega)]; decide
    · rw [neg3 (p:=p) (by omega)]; decide
  have htwo : J(2 | p) ≠ 0 := by
    rcases hp8 with ha|ha
    · rw [two5 ha]; decide
    · rw [two17 (Or.inr ha)]; decide
  apply h.symbol hp hx he
  simp only [secondWord,jacobiSym.mul_left,jacobiSym.pow_left]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hsign) (pow_ne_zero _ htwo))
    (pow_ne_zero _ hu)) (pow_ne_zero _ hn)

end AtSquare

/-- Exactly the local information needed from a paired descent.
The second projection needs only the fibre of the first square class. -/
structure LocalLaws (F : ℚ → ℚ → Prop) (l₁ l₂ r s u n t w q : ℕ)
    (α β p Y : ℚ) : Prop where
  translateA : Moves F α (α*(α-β))
  translateB : Moves F β (-(α-β))
  translateP : Moves F p Y
  first : ∀ x y, F x y →
    0 < x ∧ EvenAway [q,w,l₂,l₁,t,s,r] x ∧ AtSquare 2 x ∧ AtSquare u x ∧ AtSquare n x
  second : ∀ x y, F x y → IsSquare x →
    y ≠ 0 ∧ EvenAway [n,u,2] y ∧ AtSquare r y ∧ AtSquare l₁ y ∧ AtSquare l₂ y ∧ AtSquare t y

namespace MovingData
variable {A D a b : ℤ} {e l₁ l₂ r s u n t w q : ℕ}
variable {F : ℚ → ℚ → Prop} {α β p Y : ℚ}
variable (d : MovingData A D a b e l₁ l₂ r s u n t w q)
include d

theorem laws_of_local (h : LocalLaws F l₁ l₂ r s u n t w q α β p Y) :
    BlockLaws F l₁ l₂ r s u n t w q α β p Y := by
  refine ⟨h.translateA,h.translateB,h.translateP,?_,?_,?_,?_⟩
  · intro x y hxy
    obtain ⟨hx,he,_⟩ := h.first x y hxy
    exact d.first_support hx he
  · intro x y hxy i j k m z he
    obtain ⟨hx,_,h2,_⟩ := h.first x y hxy
    have h₁ : Odd l₁ := Nat.odd_iff.mpr (by have := d.l₁8; omega)
    have h₂ : Odd l₂ := Nat.odd_iff.mpr (by have := d.l₂8; omega)
    have hs : Odd s := Nat.odd_iff.mpr (by have := d.s8; omega)
    have ht : Odd t := Nat.odd_iff.mpr (by have := d.t8; omega)
    refine h2.dyadic hx.ne' he ?_
    unfold firstWord
    exact (((h₁.pow (n:=i)).mul (h₂.pow (n:=j))).mul (hs.pow (n:=k))).mul (ht.pow (n:=m))
  · intro x y hxy i j k m z he
    obtain ⟨hx,_,_,hu,hn⟩ := h.first x y hxy
    exact ⟨hu.first (d.primes u (by simp)) hx (d.apart 0 4 (by decide))
      (d.apart 1 4 (by decide)) (d.apart 3 4 (by decide)) (d.apart 6 4 (by decide)) he,
      hn.first (d.primes n (by simp)) hx (d.apart 0 5 (by decide))
      (d.apart 1 5 (by decide)) (d.apart 3 5 (by decide)) (d.apart 6 5 (by decide)) he⟩
  · intro x y hxy hsq
    obtain ⟨hy,he,hr,h₁,h₂,ht⟩ := h.second x y hxy hsq
    obtain ⟨i,j,k,m,z,hz⟩ := d.second_support hy he
    exact ⟨i,j,k,m,z,hz,
      hr.second (d.primes r (by simp)) hy (Or.inl d.r8)
        (d.apart 4 2 (by decide)) (d.apart 5 2 (by decide)) hz,
      h₁.second (d.primes l₁ (by simp)) hy (Or.inl d.l₁8)
        (d.apart 4 0 (by decide)) (d.apart 5 0 (by decide)) hz,
      h₂.second (d.primes l₂ (by simp)) hy (Or.inl d.l₂8)
        (d.apart 4 1 (by decide)) (d.apart 5 1 (by decide)) hz,
      ht.second (d.primes t (by simp)) hy (Or.inr d.t8)
        (d.apart 4 6 (by decide)) (d.apart 5 6 (by decide)) hz⟩

#print axioms AtSquare.symbol
#print axioms AtSquare.dyadic
#print axioms laws_of_local
end MovingData
end DotsLift.CrossPrime
