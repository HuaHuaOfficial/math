import DotsCrossEight

/-!
Square-class support without choosing a sign at any prime. The same
operation removes any listed prime from the residual support, even if
a denominator has negative valuation there. Only the sign at infinity
is needed for the first projection.
-/
namespace DotsLift.CrossPrime
set_option autoImplicit false
set_option maxHeartbeats 350000

def EvenAway (L : List ℕ) (x : ℚ) : Prop :=
  ∀ j : ℕ, j.Prime → j ∉ L → Even (padicValRat j x)

namespace EvenAway
variable {L : List ℕ} {x : ℚ} {p : ℕ}

theorem strip (h : EvenAway (p :: L) x) (hp : p.Prime) (hx : 0 < x) :
    ∃ (i : ℕ) (y : ℚ), 0 < y ∧ EvenAway L y ∧ x = y * (p:ℚ)^i := by
  let i := (padicValRat p x % 2).toNat
  have : Fact p.Prime := ⟨hp⟩
  have h0 : 0 < (p:ℚ) := by exact_mod_cast hp.pos
  have h1 := pow_pos h0 i
  refine ⟨i, x / (p:ℚ)^i, div_pos hx h1, ?_, (div_mul_cancel₀ _ h1.ne').symm⟩
  intro j hj hjL
  have : Fact j.Prime := ⟨hj⟩
  rw [padicValRat.div hx.ne' h1.ne',padicValRat.pow]
  by_cases he : j = p
  · subst j
    rw [padicValRat.self hp.one_lt,mul_one,Int.even_iff]
    dsimp only [i]
    omega
  · rw [padicValRat.of_nat,multiplicity_eq_zero_of_not_dvd
      (hj.coprime_iff_not_dvd.mp ((Nat.coprime_primes hj hp).mpr he)),Nat.cast_zero,mul_zero,sub_zero]
    exact h j hj (fun hmem => (List.mem_cons.mp hmem).elim he hjL)

theorem finish (h : EvenAway [] x) (hx : 0 < x) :
    ∃ z : ℚ, x = z^2 := by
  apply (isSquare_iff_exists_sq _).mp
  exact Rat.isSquare_iff_even_factorization.mpr
    ⟨hx.le,fun j hj => h j hj (by simp)⟩

theorem sign (h : EvenAway L x) (hx : x ≠ 0) :
    ∃ (i : ℕ) (y : ℚ), 0 < y ∧ EvenAway L y ∧ x = y * (-1)^i := by
  rcases lt_or_gt_of_ne hx with hneg|hpos
  · refine ⟨1,-x,neg_pos.mpr hneg,?_,by ring⟩
    intro j hj hjL
    rw [padicValRat.neg]
    exact h j hj hjL
  · exact ⟨0,x,hpos,h,by simp⟩

end EvenAway

namespace MovingData
variable {A D a b : ℤ} {e l₁ l₂ r s u n t w q : ℕ}
variable (d : MovingData A D a b e l₁ l₂ r s u n t w q)
include d

theorem first_support {x : ℚ} (hx : 0 < x)
    (h : EvenAway [q,w,l₂,l₁,t,s,r] x) :
    FirstSupport l₁ l₂ r s t w q x := by
  obtain ⟨m,x₆,h₆,v₆,e₇⟩ := h.strip (d.primes q (by simp)) hx
  obtain ⟨j,x₅,h₅,v₅,e₆⟩ := v₆.strip (d.primes w (by simp)) h₆
  obtain ⟨g,x₄,h₄,v₄,e₅⟩ := v₅.strip (d.primes l₂ (by simp)) h₅
  obtain ⟨f,x₃,h₃,v₃,e₄⟩ := v₄.strip (d.primes l₁ (by simp)) h₄
  obtain ⟨k,x₂,h₂,v₂,e₃⟩ := v₃.strip (d.primes t (by simp)) h₃
  obtain ⟨b',x₁,h₁,v₁,e₂⟩ := v₂.strip (d.primes s (by simp)) h₂
  obtain ⟨i,x₀,h₀,v₀,e₁⟩ := v₁.strip (d.primes r (by simp)) h₁
  obtain ⟨z,e₀⟩ := v₀.finish h₀
  refine ⟨i,b',k,f,g,j,m,z,?_⟩
  simp only [e₇,e₆,e₅,e₄,e₃,e₂,e₁,e₀]

theorem second_support {y : ℚ} (hy : y ≠ 0) (h : EvenAway [n,u,2] y) :
    ∃ (i j k m : ℕ) (z : ℚ), y = z^2*(secondWord u n i j k m:ℚ) := by
  obtain ⟨i,x₃,h₃,v₃,e₄⟩ := h.sign hy
  obtain ⟨m,x₂,h₂,v₂,e₃⟩ := v₃.strip (d.primes n (by simp)) h₃
  obtain ⟨k,x₁,h₁,v₁,e₂⟩ := v₂.strip (d.primes u (by simp)) h₂
  obtain ⟨j,x₀,h₀,v₀,e₁⟩ := v₁.strip Nat.prime_two h₁
  obtain ⟨z,e₀⟩ := v₀.finish h₀
  refine ⟨i,j,k,m,z,?_⟩
  rw [e₄,e₃,e₂,e₁,e₀,secondWord]
  push_cast
  ring

#print axioms first_support
#print axioms second_support
end MovingData
end DotsLift.CrossPrime
