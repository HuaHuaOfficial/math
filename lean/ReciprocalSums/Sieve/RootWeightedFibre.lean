import ReciprocalSums.Sieve.RootAllPrimeIdealSieve
import ReciprocalSums.Sieve.RootActualFibre
import ReciprocalSums.Arithmetic.DyadicShells

/-! The actual ideal fibre of an actual element weight inherits the inverse-norm sieve bound. -/
noncomputable section
open scoped BigOperators Classical
namespace G5.RootWeightedFibre
open ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice ReciprocalSums.Buchstab
open G5.RootCompleteSieve G5.RootNormEuler G5.RootIdealTransport
open G5.RootBoxSieve (normalizing)

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [CharZero R]
    [Ring.HasFiniteQuotients R] [Module.Finite ℤ R] [Module.Free ℤ R] (e : ZBasis R)

def primeSet (n : ℕ) (O : Finset ℕ) (Z : ℕ) :=
  goodPrimes (4*(n+5):ℤ) Z\G5.RootPrimeIdealSieve.old e O

theorem normalizing_nonneg (n : ℕ) (O : Finset ℕ) (Z k : ℕ)
    (s : ℕ → Finset (Fin 4)) : 0≤normalizing (primeSet e n O Z) s k := by
  apply Finset.prod_nonneg
  intro p hp
  exact (G5.RootDeleteNormalization.factor_bound
    (mem_goodPrimes.mp (Finset.mem_sdiff.mp hp).1).2.1.two_le (s p) k).1

set_option maxHeartbeats 800000 in
theorem original_upper (n : ℕ) (hn : 3≤n) (O : Finset ℕ) :
    ∃ C Z₀ : ℝ,0<C ∧ 2≤Z₀ ∧ ∀ X Z B : ℕ,Z₀≤Z → Z^(8*sieveExponent)≤X →
      ∀ a : Ideal R,Prime a → Ideal.absNorm a≤normConstant e*X →
      ∀ k : ℕ,k≤4 → ∀ s : ℕ → Finset (Fin 4),
      (∀ p∈goodPrimes (4*(n+5):ℤ) Z,k≤(s p).card) →
      ∀ ρ : G5.RootTransportMoment.LocalPerm,
      ∀ S : Finset R,(∀ x∈S,height (coord e x)≤X) →
      ∀ c : Ideal R,c≠0 → ∀ F : R → ℂ,∀ H : ℝ,0≤H →
      (∀ x∈S,‖F x‖≤H*normalizing (primeSet e n O Z) s k) →
      (∀ x∈S,F x≠0 → G5.RootActualFibre.eligible c a x → ∀ p∈primeSet e n O Z,
        ¬G5.RootTransportMoment.bad (4*(n+5)) s ρ p (coord e x)) →
      fibre B (targetWeight S F c) a ≤
        C*H*(X:ℝ)^2/((Ideal.absNorm a:ℝ)*(Real.log Z)^(k+1)) := by
  obtain ⟨C,Z₀,hC,hZ₀,hbound⟩ := G5.RootAllPrimeIdealSieve.original_upper e n hn O
  refine ⟨C,Z₀,hC,hZ₀,?_⟩
  intro X Z B hZ hscale a ha hsmall k hk s hs ρ S hS c hc F H hH hF hsupport
  let P := primeSet e n O Z
  have hshell := shell_of_label ha.ne_zero (rfl : label a=label a)
  have hb := hbound _ X Z a hshell ha hsmall hZ hscale k hk s hs ρ S hS
  have hcount := G5.RootActualFibre.fibre_le_restricted_count B S F c a hc
    (fun x ↦ ∀ p∈P,¬G5.RootTransportMoment.bad (4*(n+5)) s ρ p (coord e x))
    (H*normalizing P s k) (mul_nonneg hH (normalizing_nonneg e n O Z k s)) hF hsupport
  calc
    _ ≤ (actualCount e (4*(n+5)) P s ρ a S:ℝ)*(H*normalizing P s k) := by
      convert hcount using 2
      congr 2
      unfold actualCount
      apply congrArg Finset.card
      ext x
      simp only [Finset.mem_filter]
    _ = H*((actualCount e (4*(n+5)) P s ρ a S:ℝ)*normalizing P s k) := by ring
    _ ≤ H*(C*(X:ℝ)^2/((Ideal.absNorm a:ℝ)*(Real.log Z)^(k+1))) :=
      mul_le_mul_of_nonneg_left hb hH
    _ = _ := by ring

end G5.RootWeightedFibre
