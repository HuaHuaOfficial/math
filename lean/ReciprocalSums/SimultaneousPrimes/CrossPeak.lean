import ReciprocalSums.SimultaneousPrimes.CrossLift

/-! Inverse-norm bound on a single prime-ideal fibre and the simultaneous
smaller-prime bound for the original, unmodified element weight. -/
noncomputable section
open scoped BigOperators Classical
namespace ReciprocalSums.CrossPeak
open ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice ReciprocalSums.Buchstab
open ReciprocalSums.CrossPrime ReciprocalSums.CrossSieve
open G5.RootTransportMoment (LocalPerm)
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [CharZero R]
    [Ring.HasFiniteQuotients R] [Module.Finite ℤ R] [Module.Free ℤ R] (e : ZBasis R)

theorem fibre_upper (F : Forms 6) (hf : Nondegenerate F) (O : Finset ℕ) :
    ∃ C Z₀ : ℝ,0<C ∧ 2≤Z₀ ∧ ∀ X Z B : ℕ,Z₀≤Z → Z^(8*sieveExponent)≤X →
      ∀ a : Ideal R,Prime a → Ideal.absNorm a≤normConstant e*X →
      ∀ ρ : LocalPerm, ∀ S : Finset R,(∀ x∈S,height (coord e x)≤X) →
      ∀ c : Ideal R,c≠0 → ∀ W : R → ℂ,∀ H : ℝ,0≤H →
      (∀ x∈S,‖W x‖≤H) →
      (∀ x∈S,W x≠0 → G5.RootActualFibre.eligible c a x → ∀ p∈primeSet e F O Z,
        ¬bad F ρ p (coord e x)) →
      fibre B (targetWeight S W c) a ≤
        C*H*(X:ℝ)^2/((Ideal.absNorm a:ℝ)*(Real.log Z)^7) := by
  obtain ⟨C,Z₀,hC,hZ₀,hbound⟩ := actual_upper e F hf O
  refine ⟨C,Z₀,hC,hZ₀,?_⟩
  intro X Z B hZ hscale a ha hsmall ρ S hS c hc W H hH hW hsupport
  let P := primeSet e F O Z
  have hshell := shell_of_label ha.ne_zero (rfl : label a=label a)
  have hb := hbound _ X Z a hshell ha hsmall hZ hscale ρ S hS
  have hcount := G5.RootActualFibre.fibre_le_restricted_count B S W c a hc
    (fun x ↦ ∀ p∈P,¬bad F ρ p (coord e x)) H hH hW hsupport
  calc
    _ ≤ (actualCount e F P ρ a S:ℝ)*H := by
      convert hcount using 2
      congr 2
      unfold actualCount
      apply congrArg Finset.card
      ext x
      simp only [Finset.mem_filter]
    _ ≤ C*(X:ℝ)^2/((Ideal.absNorm a:ℝ)*(Real.log Z)^7)*H :=
      mul_le_mul_of_nonneg_right hb hH
    _ = _ := by ring

theorem original_upper (F : Forms 6) (hf : Nondegenerate F) (O : Finset ℕ) :
    ∃ C Z₀ : ℝ,0<C ∧ 2≤Z₀ ∧ ∀ X Z B z : ℕ,
      B≤normConstant e*X^2 → Z₀≤Z → Z^(8*sieveExponent)≤X →
      ∀ ρ : G5.RootTransportMoment.LocalPerm,
      ∀ S : Finset R,(∀ x∈S,height (coord e x)≤X) →
      ∀ c : Ideal R,c≠0 → ∀ W : R → ℂ,∀ H : ℝ,0≤H →
      (∀ x∈S,‖W x‖≤H) →
      (∀ a∈smaller R B z,∀ x∈S,W x≠0 → G5.RootActualFibre.eligible c a x →
        ∀ p∈primeSet e F O Z,
        ¬bad F ρ p (coord e x)) →
      semiPeak B z (targetWeight S W c) ≤ C*H*(X:ℝ)^2/(Real.log Z)^7 := by
  obtain ⟨C,Z₀,hC,hZ₀,hbound⟩ := fibre_upper e F hf O
  refine ⟨C,Z₀,hC,hZ₀,?_⟩
  intro X Z B z hB hZ hscale ρ S hS c hc W H hH hF hsupport
  have hz : (1:ℝ)<Z := by have := hZ₀.trans hZ;linarith
  have hlog : 0<(Real.log Z)^7 := pow_pos (Real.log_pos hz) _
  apply peak_le (by positivity)
  intro a ha
  have hap := (mem_window.mp ha).1
  have hnorm : (0:ℝ)<Ideal.absNorm a := by exact_mod_cast norm_pos hap.ne_zero
  have hb := hbound X Z B hZ hscale a hap (G5.RootSemiPeak.smaller_norm_le e hB ha)
    ρ S hS c hc W H hH hF (hsupport a ha)
  calc
    _ ≤ (Ideal.absNorm a:ℝ)*(C*H*(X:ℝ)^2/((Ideal.absNorm a:ℝ)*(Real.log Z)^7)) :=
      mul_le_mul_of_nonneg_left hb hnorm.le
    _ = _ := by field_simp [ne_of_gt hnorm,ne_of_gt hlog]

end ReciprocalSums.CrossPeak
