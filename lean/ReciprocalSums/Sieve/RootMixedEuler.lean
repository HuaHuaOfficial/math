import ReciprocalSums.Sieve.RootRationalEuler

/-! One constant for every mixture of the four forms and every intermediate cutoff. -/
noncomputable section
namespace G5.RootMixedEuler
open Finset
open scoped Classical
open G5.RootSemiEuler G5.RootNormEuler G5.RootRationalEuler

def mixed (K : ℤ) (S : Finset ℕ) (s : ℕ → Finset (Fin 4)) (j : ℕ) : ℝ :=
  ∏ p ∈ S, ((1-ReciprocalSums.Arithmetic.Local.semiDensity K (s p) p) * ReciprocalSums.Arithmetic.Local.normalizer p ^ ((s p).card-j))

theorem local_mixed {K : ℤ} {p j : ℕ} (hg : ReciprocalSums.Arithmetic.Local.good K p)
    (s : Finset (Fin 4)) (hj : j ≤ s.card) :
    ((1-ReciprocalSums.Arithmetic.Local.semiDensity K s p) * ReciprocalSums.Arithmetic.Local.normalizer p^(s.card-j)) *
      (1-squareLoss p) ≤ normFactor K p * (factor p)^j := by
  have hp : (19:ℝ) ≤ p := by exact_mod_cast hg.2.1
  have hp0 : (0:ℝ) < p := by linarith
  have hp1 : (p:ℝ)-1 ≠ 0 := by linarith
  have hcancel : ReciprocalSums.Arithmetic.Local.normalizer p * factor p = 1 := by
    unfold ReciprocalSums.Arithmetic.Local.normalizer factor
    field_simp
  have he : ReciprocalSums.Arithmetic.Local.normalizer p^s.card * (factor p)^j = ReciprocalSums.Arithmetic.Local.normalizer p^(s.card-j) := by
    calc
      _ = ReciprocalSums.Arithmetic.Local.normalizer p^(s.card-j) * (ReciprocalSums.Arithmetic.Local.normalizer p^j * (factor p)^j) := by
        rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hj]
      _ = _ := by rw [← mul_pow,hcancel]; simp
  have hh := mul_le_mul_of_nonneg_right (semi_local_upper hg s) (pow_nonneg (factor_pos hg.1).le j)
  calc
    _ = (((1-ReciprocalSums.Arithmetic.Local.semiDensity K s p) * ReciprocalSums.Arithmetic.Local.normalizer p^s.card) *
        (1-squareLoss p)) * (factor p)^j := by rw [← he]; ring
    _ ≤ _ := hh

theorem mixed_nonneg {K : ℤ} {S : Finset ℕ} (hS : ∀ p ∈ S, ReciprocalSums.Arithmetic.Local.good K p)
    (s : ℕ → Finset (Fin 4)) (j : ℕ) : 0 ≤ mixed K S s j := by
  apply prod_nonneg
  intro p hp
  have hv : 0 ≤ 1-ReciprocalSums.Arithmetic.Local.semiDensity K (s p) p := by
    linarith [(ReciprocalSums.Arithmetic.Local.semiDensity_bound (hS p hp) (s p)).2.2]
  have hp' : (19:ℝ) ≤ p := by exact_mod_cast (hS p hp).2.1
  have hp1 : 0 < (p:ℝ)-1 := by linarith
  exact mul_nonneg hv (by unfold ReciprocalSums.Arithmetic.Local.normalizer; positivity)

theorem mixed_bound {K : ℤ} (S : Finset ℕ) (hS : ∀ p ∈ S, ReciprocalSums.Arithmetic.Local.good K p)
    (s : ℕ → Finset (Fin 4)) (j : ℕ) (hj : ∀ p ∈ S, j ≤ (s p).card) :
    mixed K S s j ≤ 2 * (∏ p ∈ S, normFactor K p) * (∏ p ∈ S, factor p)^j := by
  have hm : mixed K S s j * (∏ p ∈ S, (1-squareLoss p)) ≤
      (∏ p ∈ S, normFactor K p) * (∏ p ∈ S, factor p)^j := by
    rw [← prod_pow, ← prod_mul_distrib]
    unfold mixed
    rw [← prod_mul_distrib]
    refine prod_le_prod₀ ?_ (fun p hp ↦ local_mixed (hS p hp) (s p) (hj p hp))
    intro p hp
    have hv : 0 ≤ 1-ReciprocalSums.Arithmetic.Local.semiDensity K (s p) p := by
      linarith [(ReciprocalSums.Arithmetic.Local.semiDensity_bound (hS p hp) (s p)).2.2]
    have hp' : (19:ℝ) ≤ p := by exact_mod_cast (hS p hp).2.1
    have hp0 : (0:ℝ) < p := by linarith
    have hp1 : 0 < (p:ℝ)-1 := by linarith
    have hc : 0 ≤ 1-squareLoss p := by
      unfold squareLoss
      have hh : (1:ℝ)/(p:ℝ)^2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
      linarith
    exact mul_nonneg (mul_nonneg hv (by unfold ReciprocalSums.Arithmetic.Local.normalizer; positivity)) hc
  have hl := correction_lower S (fun p hp ↦ (hS p hp).2.1)
  nlinarith [mul_le_mul_of_nonneg_left hl (mixed_nonneg hS s j)]

variable {K : ℤ} [Fact (¬ IsSquare (ReciprocalSums.Arithmetic.Local.discZ K : ℚ))]

theorem uniform_logarithmic (hK : 2*K*(K-1)*ReciprocalSums.Arithmetic.Local.discZ K ≠ 0) :
    ∃ C L : ℝ, 0 < C ∧ 1 < L ∧ ∀ Z : ℕ, L ≤ Z →
      ∀ j : ℕ, j ≤ 4 → ∀ s : ℕ → Finset (Fin 4),
      (∀ p ∈ goodPrimes K Z, j ≤ (s p).card) →
      mixed K (goodPrimes K Z) s j ≤ C / (Real.log Z)^(j+1) := by
  obtain ⟨A,LA,hA,hLA,ha⟩ := normEuler_logarithmic hK
  obtain ⟨B,LB,hB,hLB,hb⟩ := good_logarithmic hK
  let M : ℝ := max 1 B
  have hM : 1 ≤ M := le_max_left _ _
  have hBM : B ≤ M := le_max_right _ _
  refine ⟨2*A*M^4,max LA LB,by positivity,lt_of_lt_of_le hLA (le_max_left _ _),?_⟩
  intro Z hZ j hj s hs
  have hzA : LA ≤ (Z:ℝ) := (le_max_left _ _).trans hZ
  have hzB : LB ≤ (Z:ℝ) := (le_max_right _ _).trans hZ
  have hl : 0 < Real.log (Z:ℝ) := Real.log_pos (hLA.trans_le hzA)
  have he := mixed_bound (goodPrimes K Z) (fun p hp ↦ (mem_goodPrimes.mp hp).2) s j hs
  have hpow : B^j ≤ M^4 :=
    (pow_le_pow_left₀ hB.le hBM j).trans (pow_le_pow_right₀ hM hj)
  calc
    _ ≤ 2 * normEuler K Z * (goodProduct K Z)^j := he
    _ ≤ 2 * (A / Real.log Z) * (B / Real.log Z)^j := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (ha Z hzA) (by norm_num))
        (pow_le_pow_left₀ (goodProduct_nonneg K Z) (hb Z hzB) j)
        (pow_nonneg (goodProduct_nonneg K Z) j) (by positivity)
    _ = (2*A*B^j) / (Real.log Z)^(j+1) := by
      rw [div_pow,pow_succ]
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)

/-- Constants are selected before the subset pattern and its intermediate cutoff. -/
theorem original_family (N : ℕ) (hN : 3 ≤ N) :
    ∃ C L : ℝ, 0 < C ∧ 1 < L ∧ ∀ Z : ℕ, L ≤ Z →
      ∀ j : ℕ, j ≤ 4 → ∀ s : ℕ → Finset (Fin 4),
      (∀ p ∈ goodPrimes (4*(N+5):ℤ) Z, j ≤ (s p).card) →
      mixed (4*(N+5):ℤ) (goodPrimes (4*(N+5):ℤ) Z) s j ≤ C / (Real.log Z)^(j+1) := by
  let _ : Fact (¬ IsSquare (ReciprocalSums.Arithmetic.Local.discZ (4*(N+5):ℤ) : ℚ)) :=
    ⟨fun h ↦ RootQuadratic.discriminant_nonsquare N hN (Rat.isSquare_intCast_iff.mp h)⟩
  apply uniform_logarithmic
  have hK : (32:ℤ) ≤ 4*(N+5) := by omega
  have h1 : (0:ℤ) < 4*(N+5)-1 := by omega
  have h9 : (0:ℤ) < 4*(N+5)-9 := by omega
  have h25 : (0:ℤ) < 4*(N+5)-25 := by omega
  have hp : (0:ℤ) < 2*(4*(N+5))*((4*(N+5))-1)*ReciprocalSums.Arithmetic.Local.discZ (4*(N+5):ℤ) := by
    unfold ReciprocalSums.Arithmetic.Local.discZ
    positivity
  exact hp.ne'

end G5.RootMixedEuler
