import RootPrimeIdealSieve

/-! A single global power cutoff works for every smaller prime ideal in the support. -/
noncomputable section
open scoped BigOperators Classical
namespace G5.RootIdealScale
open AstraMean AstraMean.Lattice
open G5.RootCompleteSieve G5.RootNormEuler G5.RootIdealTransport G5.RootPrimeIdealSieve
open G5.RootBoxSieve (normalizing)

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [CharZero R]
    [Ring.HasFiniteQuotients R] [Module.Finite ℤ R] [Module.Free ℤ R]
    (e : ZBasis R)

theorem width_square : normConstant e≤(widthConstant e)^2 := by
  have hb : 1≤basisBound e := basisBound_pos e
  have hb2 : 1≤(basisBound e)^2 := one_le_pow₀ hb
  have hc : 1≤normConstant e := by unfold normConstant;omega
  have hw : normConstant e≤widthConstant e := by
    unfold widthConstant
    calc
      _ = 1*normConstant e := by omega
      _ ≤ (4*basisBound e)*normConstant e := Nat.mul_le_mul_right _ (by omega)
  have hw1 := hc.trans hw
  exact hw.trans (by simpa only [mul_one,pow_two] using Nat.mul_le_mul_left (widthConstant e) hw1)

theorem sieve_scale {j X Z : ℕ} {a : Ideal R} (h : Shell j a)
    (hsmall : Ideal.absNorm a≤normConstant e*X) (hZ : Z^(8*sieveExponent)≤X) :
    Z^(4*sieveExponent)≤boxWidth e j X := by
  have hh : (Z^(4*sieveExponent)*j)^2≤(widthConstant e*X)^2 := by
    calc
      _ = Z^(8*sieveExponent)*j^2 := by rw [mul_pow,← pow_mul]; congr 1; ring
      _ ≤ X*(normConstant e*X) := Nat.mul_le_mul hZ (h.lo.trans hsmall)
      _ ≤ X*((widthConstant e)^2*X) :=
        Nat.mul_le_mul_left X (Nat.mul_le_mul_right X (width_square e))
      _ = _ := by ring
  exact (Nat.le_div_iff_mul_le h.pos).mpr
    ((Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp hh)

theorem original_upper (n : ℕ) (hn : 3≤n) (O : Finset ℕ) :
    ∃ C Z₀ : ℝ,0<C ∧ 2≤Z₀ ∧ ∀ j X Z : ℕ,∀ a : Ideal R,
      Shell j a → (Ideal.absNorm a).Prime → Ideal.absNorm a≤normConstant e*X →
      Z₀≤Z → Z^(8*sieveExponent)≤X →
      ∀ k : ℕ,k≤4 → ∀ s : ℕ → Finset (Fin 4),
      (∀ p∈goodPrimes (4*(n+5):ℤ) Z,k≤(s p).card) →
      ∀ F : G5.RootTransportMoment.LocalPerm,
      ∀ S : Finset R,(∀ x∈S,height (coord e x)≤X) →
      (actualCount e (4*(n+5)) (primes e (4*(n+5)) O Z (Ideal.absNorm a)) s F a S:ℝ)*
        normalizing (primes e (4*(n+5)) O Z (Ideal.absNorm a)) s k ≤
      C*(X:ℝ)^2/((Ideal.absNorm a:ℝ)*(Real.log Z)^(k+1)) := by
  obtain ⟨C,Z₀,hC,hZ₀,hbound⟩ := G5.RootPrimeIdealSieve.original_upper e n hn O
  refine ⟨C,Z₀,hC,hZ₀,?_⟩
  intro j X Z a h ha hsmall hZ hscale k hk s hs F S hS
  apply hbound j X Z a h ha hZ _ k hk s hs F S hS
  exact_mod_cast sieve_scale e h hsmall hscale

end G5.RootIdealScale
#print axioms G5.RootIdealScale.sieve_scale
#print axioms G5.RootIdealScale.original_upper
