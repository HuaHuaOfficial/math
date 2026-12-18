import RootWeightedFibre

/-! A uniform bound for the genuine smaller-prime fibre maximum of an element weight. -/
noncomputable section
open scoped BigOperators Classical
namespace G5.RootSemiPeak
open AstraMean AstraMean.Lattice AstraBuchstab
open G5.RootCompleteSieve G5.RootNormEuler G5.RootWeightedFibre
open G5.RootBoxSieve (normalizing)

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [CharZero R]
    [Ring.HasFiniteQuotients R] [Module.Finite ℤ R] [Module.Free ℤ R] (e : ZBasis R)

theorem smaller_norm_le {B X z : ℕ} (hB : B≤normConstant e*X^2)
    {a : Ideal R} (ha : a∈smaller R B z) : Ideal.absNorm a≤normConstant e*X := by
  have hle : Ideal.absNorm a≤B.sqrt := by
    have := (mem_window.mp ha).2.2
    omega
  have hs : (Ideal.absNorm a)^2≤B := by simpa only [pow_two] using Nat.le_sqrt.mp hle
  have hb : normConstant e*X^2≤(normConstant e*X)^2 := by
    calc
      _ ≤ (normConstant e)^2*X^2 := Nat.mul_le_mul_right _
        (Nat.le_self_pow (by decide : 2≠0) (normConstant e))
      _ = _ := by ring
  exact (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp (hs.trans (hB.trans hb))

theorem original_upper (n : ℕ) (hn : 3≤n) (O : Finset ℕ) :
    ∃ C Z₀ : ℝ,0<C ∧ 2≤Z₀ ∧ ∀ X Z B z : ℕ,
      B≤normConstant e*X^2 → Z₀≤Z → Z^(8*sieveExponent)≤X →
      ∀ k : ℕ,k≤4 → ∀ s : ℕ → Finset (Fin 4),
      (∀ p∈goodPrimes (4*(n+5):ℤ) Z,k≤(s p).card) →
      ∀ ρ : G5.RootTransportMoment.LocalPerm,
      ∀ S : Finset R,(∀ x∈S,height (coord e x)≤X) →
      ∀ c : Ideal R,c≠0 → ∀ F : R → ℂ,∀ H : ℝ,0≤H →
      (∀ x∈S,‖F x‖≤H*normalizing (primeSet e n O Z) s k) →
      (∀ a∈smaller R B z,∀ x∈S,F x≠0 → G5.RootActualFibre.eligible c a x →
        ∀ p∈primeSet e n O Z,
        ¬G5.RootTransportMoment.bad (4*(n+5)) s ρ p (coord e x)) →
      semiPeak B z (targetWeight S F c) ≤ C*H*(X:ℝ)^2/(Real.log Z)^(k+1) := by
  obtain ⟨C,Z₀,hC,hZ₀,hbound⟩ := G5.RootWeightedFibre.original_upper e n hn O
  refine ⟨C,Z₀,hC,hZ₀,?_⟩
  intro X Z B z hB hZ hscale k hk s hs ρ S hS c hc F H hH hF hsupport
  have hz : (1:ℝ)<Z := by have := hZ₀.trans hZ;linarith
  have hlog : 0<(Real.log Z)^(k+1) := pow_pos (Real.log_pos hz) _
  apply peak_le (by positivity)
  intro a ha
  have hap := (mem_window.mp ha).1
  have hnorm : (0:ℝ)<Ideal.absNorm a := by exact_mod_cast norm_pos hap.ne_zero
  have hb := hbound X Z B hZ hscale a hap (smaller_norm_le e hB ha)
    k hk s hs ρ S hS c hc F H hH hF (hsupport a ha)
  calc
    _ ≤ (Ideal.absNorm a:ℝ)*(C*H*(X:ℝ)^2/((Ideal.absNorm a:ℝ)*(Real.log Z)^(k+1))) :=
      mul_le_mul_of_nonneg_left hb hnorm.le
    _ = _ := by field_simp [ne_of_gt hnorm,ne_of_gt hlog]

end G5.RootSemiPeak
#print axioms G5.RootSemiPeak.smaller_norm_le
#print axioms G5.RootSemiPeak.original_upper
