import PrimeCone

open Polynomial

namespace DotsFiveTerm

noncomputable def primeFieldPoly (K : ℤ) : Polynomial ℚ :=
  X^2 + (C (-((K:ℚ)-15))*X + C (K:ℚ))

private theorem primeLinearDegree (K : ℤ) :
    (C (-((K:ℚ)-15))*X + C (K:ℚ)).natDegree ≤ 1 := by
  have hn : (C (-((K:ℚ)-15))*X).natDegree ≤ 1 :=
    natDegree_mul_le_of_le (m := 0) (n := 1) (by simp only [natDegree_C,le_refl]) (by simp)
  exact (natDegree_add_le _ _).trans (max_le hn (by simp))

theorem primeFieldMonic (K : ℤ) : (primeFieldPoly K).Monic := by
  unfold primeFieldPoly
  apply monic_X_pow_add
  exact lt_of_le_of_lt (degree_le_of_natDegree_le (primeLinearDegree K)) (by norm_num)

theorem primeFieldDegree (K : ℤ) : (primeFieldPoly K).natDegree = 2 := by
  have hb : (C (-((K:ℚ)-15))*X + C (K:ℚ)).natDegree < 2 :=
    lt_of_le_of_lt (primeLinearDegree K) (by decide)
  unfold primeFieldPoly
  rw [natDegree_add_eq_left_of_natDegree_lt (by simpa only [natDegree_X_pow] using hb),
    natDegree_X_pow]

theorem primeFieldIrreducible (K : ℤ) (hK : 32 ≤ K) (h4 : 4 ∣ K) :
    Irreducible (primeFieldPoly K) := by
  by_contra hb
  obtain ⟨c,d,hcd,hcs⟩ :=
    ((primeFieldMonic K).not_irreducible_iff_exists_add_mul_eq_coeff (primeFieldDegree K)).1 hb
  have hc0 : (primeFieldPoly K).coeff 0 = K := by
    simp only [primeFieldPoly, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    norm_num
  have hc1 : (primeFieldPoly K).coeff 1 = -((K:ℚ)-15) := by
    simp only [primeFieldPoly, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    norm_num
  rw [hc0] at hcd
  rw [hc1] at hcs
  refine norm_discriminant_rat K hK h4 ⟨c-d, ?_⟩
  calc
    (((K - 9) * (K - 25) : ℤ) : ℚ) = ((K:ℚ)-15)^2 - 4*(K:ℚ) := by
      push_cast
      ring
    _ = (c-d)*(c-d) := by
      rw [hcd]
      nlinarith [congrArg (fun x : ℚ => x^2) hcs]

/-- Lean degree of the actual quotient algebra (after irreducibility, a number field). -/
theorem primeFieldFinrank (K : ℤ) :
    Module.finrank ℚ (AdjoinRoot (primeFieldPoly K)) = 2 := by
  change Module.finrank ℚ (Polynomial ℚ ⧸ Ideal.span {primeFieldPoly K}) = 2
  rw [finrank_quotient_span_eq_natDegree, primeFieldDegree]

noncomputable def primeRealRoot (K : ℤ) (sign : ℝ) : ℝ :=
  ((K:ℝ)-15 + sign * Real.sqrt (((K:ℝ)-9)*((K:ℝ)-25))) / 2

theorem isPrimeRealRoot (K : ℤ) (hK : 32 ≤ K) (sign : ℝ) (hs : sign^2 = 1) :
    (primeFieldPoly K).eval₂ (algebraMap ℚ ℝ) (primeRealRoot K sign) = 0 := by
  have hKr : 32 ≤ (K:ℝ) := by exact_mod_cast hK
  have hh : 0 ≤ ((K:ℝ)-9)*((K:ℝ)-25) := mul_nonneg (by linarith) (by linarith)
  have hD := Real.sq_sqrt hh
  have hds : (sign * Real.sqrt (((K:ℝ)-9)*((K:ℝ)-25)))^2 =
      ((K:ℝ)-9)*((K:ℝ)-25) := by
    rw [mul_pow, hs, hD, one_mul]
  have heval (r : ℝ) :
      (primeFieldPoly K).eval₂ (algebraMap ℚ ℝ) r =
        r^2 + (-((K:ℝ)-15))*r + (K:ℝ) := by
    unfold primeFieldPoly
    rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_add, eval₂_mul,
      eval₂_C, eval₂_X, eval₂_C]
    simp only [map_neg, map_sub, map_intCast, map_ofNat]
    ring
  rw [heval]
  unfold primeRealRoot
  nlinarith [hds]

noncomputable def positiveRealEmbedding (K : ℤ) (hK : 32 ≤ K) :
    AdjoinRoot (primeFieldPoly K) →+* ℝ :=
  AdjoinRoot.lift (algebraMap ℚ ℝ) (primeRealRoot K 1)
    (isPrimeRealRoot K hK 1 (by norm_num))

noncomputable def negativeRealEmbedding (K : ℤ) (hK : 32 ≤ K) :
    AdjoinRoot (primeFieldPoly K) →+* ℝ :=
  AdjoinRoot.lift (algebraMap ℚ ℝ) (primeRealRoot K (-1))
    (isPrimeRealRoot K hK (-1) (by norm_num))

theorem realEmbeddingsDistinct (K : ℤ) (hK : 32 ≤ K) :
    positiveRealEmbedding K hK ≠ negativeRealEmbedding K hK := by
  intro heq
  have ht := congrArg (fun f : AdjoinRoot (primeFieldPoly K) →+* ℝ =>
    f (AdjoinRoot.root (primeFieldPoly K))) heq
  have hu : primeRealRoot K 1 = primeRealRoot K (-1) := by
    simpa [positiveRealEmbedding, negativeRealEmbedding] using ht
  have hKr : 32 ≤ (K:ℝ) := by exact_mod_cast hK
  have hs : 0 < Real.sqrt (((K:ℝ)-9)*((K:ℝ)-25)) :=
    Real.sqrt_pos.2 (mul_pos (by linarith) (by linarith))
  unfold primeRealRoot at hu
  linarith

end DotsFiveTerm
#print axioms DotsFiveTerm.primeFieldIrreducible
#print axioms DotsFiveTerm.primeFieldFinrank
#print axioms DotsFiveTerm.realEmbeddingsDistinct
