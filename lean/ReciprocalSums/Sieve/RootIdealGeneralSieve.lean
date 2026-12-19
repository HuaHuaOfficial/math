import ReciprocalSums.Sieve.RootIdealScale

/-! An arbitrary ideal is admissible after deleting its genuine determinant support. -/
noncomputable section
open scoped BigOperators Classical
namespace G5.RootIdealGeneralSieve
open ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice
open G5.RootCompleteSieve G5.RootNormEuler G5.RootIdealTransport
open G5.RootBoxSieve (normalizing)

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [CharZero R]
    [Ring.HasFiniteQuotients R] [Module.Finite ℤ R] [Module.Free ℤ R] (e : ZBasis R)

theorem original_upper (n : ℕ) (hn : 3≤n) (O : Finset ℕ) (b : ℕ) :
    ∃ C Z₀ : ℝ,0<C ∧ 2≤Z₀ ∧ ∀ j X Z : ℕ,∀ a : Ideal R,
      Shell j a → Ideal.absNorm a≤normConstant e*X → Z₀≤Z → Z^(8*sieveExponent)≤X →
      ∀ T : Finset ℕ,T.card≤b →
      (∀ p∈((goodPrimes (4*(n+5):ℤ) Z\O)\T),¬p∣Ideal.absNorm a*Ideal.absNorm (companion e a)) →
      ∀ k : ℕ,k≤4 → ∀ s : ℕ → Finset (Fin 4),
      (∀ p∈goodPrimes (4*(n+5):ℤ) Z,k≤(s p).card) →
      ∀ F : G5.RootTransportMoment.LocalPerm,
      ∀ S : Finset R,(∀ x∈S,height (coord e x)≤X) →
      (actualCount e (4*(n+5)) ((goodPrimes (4*(n+5):ℤ) Z\O)\T) s F a S:ℝ)*
        normalizing ((goodPrimes (4*(n+5):ℤ) Z\O)\T) s k ≤
      C*(X:ℝ)^2/((Ideal.absNorm a:ℝ)*(Real.log Z)^(k+1)) := by
  obtain ⟨C,Z₀,hC,hZ₀,hcount⟩ := G5.RootTransportSieve.original_upper n hn O b
  refine ⟨4*(widthConstant e:ℝ)^2*C+1,Z₀,by positivity,hZ₀,?_⟩
  intro j X Z a h hsmall hZ hscale T hT havoid k hk s hs F S hS
  let P := (goodPrimes (4*(n+5):ℤ) Z\O)\T
  have hgood : ∀ p∈P,ReciprocalSums.Arithmetic.Local.good (4*(n+5)) p := by
    intro p hp
    exact (mem_goodPrimes.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1).2
  obtain ⟨E,hE⟩ := lift_count e h (4*(n+5)) P s F S hS havoid
  have hw : 0≤normalizing P s k := by
    apply Finset.prod_nonneg
    intro p hp
    apply pow_nonneg
    exact (show (0:ℝ)≤1 by norm_num).trans
      (G5.RootNormalization.normalizer_one (by have := (hgood p hp).2.1;omega))
  have hscale' : (Z:ℝ)^(4*sieveExponent)≤boxWidth e j X := by
    exact_mod_cast G5.RootIdealScale.sieve_scale e h hsmall hscale
  have hb := hcount (boxWidth e j X) Z hZ hscale' T hT k hk s hs E
  have hz : (1:ℝ)<Z := by have := hZ₀.trans hZ;linarith
  have hl : 0≤(Real.log Z)^(k+1) := pow_nonneg (Real.log_pos hz).le _
  have hv := width_volume e h (X:=X)
  have hE' : (actualCount e (4*(n+5)) P s F a S:ℝ)≤
      (G5.RootTransportSieve.count (4*(n+5)) P s E (boxWidth e j X):ℝ) := by exact_mod_cast hE
  calc
    _ ≤ (G5.RootTransportSieve.count (4*(n+5)) P s E (boxWidth e j X):ℝ)*normalizing P s k :=
      mul_le_mul_of_nonneg_right hE' hw
    _ ≤ C*(boxWidth e j X:ℝ)^2/(Real.log Z)^(k+1) := hb
    _ ≤ C*(4*(widthConstant e:ℝ)^2*(X:ℝ)^2/(Ideal.absNorm a:ℝ))/(Real.log Z)^(k+1) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv hC.le) hl
    _ = (4*(widthConstant e:ℝ)^2*C)*(X:ℝ)^2/((Ideal.absNorm a:ℝ)*(Real.log Z)^(k+1)) := by
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    _ ≤ _ := by gcongr;linarith

end G5.RootIdealGeneralSieve
