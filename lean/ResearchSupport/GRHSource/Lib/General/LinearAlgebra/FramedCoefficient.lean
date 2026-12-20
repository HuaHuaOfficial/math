import ResearchSupport.GRHSource.Lib.DiscreteSeries.Rigidity.KernelFixes

/-! General lemmas of linear algebra and matrices (textbook or folklore).

This file: Hilbert-Schmidt estimates, matrix logarithm and integrated Jacobi formula near the
identity. Lagrange's identity for the top coefficient, with weights at decreasing integer nodes.
Transport of the coefficient, its measure and product formula through a frame to U(J). -/

noncomputable section

open Matrix Finset Norms.Frobenius Complex intervalIntegral ComplexConjugate MatrixOrder WithLp
variable {n} [Fintype n] {ε h} {l : @HCParam n ε} {P X Y : Matrix n n ℂ} {ρ σ : ℝ}

/-- The complex diagonal matrix diag(w) of an integer vector w. -/
@[simp] abbrev intDiagonal (w : n → ℤ) := diagonal (w · : n → ℂ)

lemma frobenius_norm_sq_eq_sum : ‖X‖ ^ 2 = ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
  simp (disch := positivity) [frobenius_norm_def, ↓← Real.sqrt_eq_rpow]

lemma norm_trace_mul_le (a : ‖X‖ ≤ ρ := by rfl) (b : ‖Y‖ ≤ σ := by rfl) : ‖(X * Y).trace‖ ≤ ρ * σ :=
  ((innerSL ℂ (toLp 2 (toLp 2 <| Xᴴ ·))).le_of_opNorm_le_of_le (x := toLp ..)
  (by simpa using norm_star X ▸ a) b).trans' (by simp [↓X.trace_mul_comm, inner, trace, Matrix.mul_apply])

lemma trace_star_mul_self_eq_norm_sq : (Xᴴ * X).trace = ↑(‖X‖ ^ 2) :=
  sum_comm.trans (by simp [frobenius_norm_sq_eq_sum, conj_mul'])

lemma frobenius_norm_mul_of_unitary (h : Xᴴ * X = 1) Y : ‖X * Y‖ = ‖Y‖ := by
  rw [← sq_eq_sq₀, ← ofReal_inj] <;> simp [↓← trace_star_mul_self_eq_norm_sq]; grind

lemma norm_smul_le_of_le_one (ρ : ℝ) (a : ‖X‖ ≤ σ) (h : 0 ≤ ρ ∧ ρ ≤ 1 := by grind) : ‖ρ • X‖ ≤
  σ := by grw [norm_smul_of_nonneg, h.2, a] <;> bound

lemma inv_one_add_bounds (h : ‖X‖ ≤ σ) (hσ : σ ≤ 2⁻¹ := by nlinarith) : ((1 + X).det ≠ 0 ∧ (1 + X) *
    (1 + X)⁻¹ = 1 ∧ (1 + X)⁻¹ * (1 + X) = 1) ∧ ‖(1 + X)⁻¹ - 1‖ ≤ 2 * σ := by
  let ⟨V, e⟩ := (add_left_surjective 1).exists.1 (IsUnit.exists_left_inv
    ⟨.oneSub _ (by simp; grind), sub_neg_eq_add _ X⟩)
  simp_all [inv_eq_left_inv e, ↓mul_nonsing_inv, det_ne_zero_of_left_inverse e, mul_add, add_mul,
    add_assoc, add_eq_zero_iff_neg_eq]
  grind [norm_neg, norm_add_le, norm_mul_le_of_le (refl ‖V‖) (h.trans hσ)]

/-- The matrix ∫₀¹ (1+sX)⁻¹X ds, the logarithm of 1+X for small X. -/
def logOneAdd (X : Matrix n n ℂ) := ∫ s in 0..1, (1 + s • X)⁻¹ * X

lemma trace_mul_logOneAdd (h : ‖X‖ ≤ 2⁻¹) D : let f s := trace (D * ((1 + s • X)⁻¹ * X))
  IntervalIntegrable f MeasureTheory.volume 0 1 ∧ ∫ s in 0..1, f s = (D * logOneAdd X).trace := by
  use ?_, (traceLinearMap .. ∘ₗ .mulLeft ℂ D).toContinuousLinearMap.intervalIntegral_comp_comm
    ?_ <;> apply ContinuousOn.intervalIntegrable <;> simp [Matrix.inv_def] <;> fun_prop
    (disch := grind [inv_one_add_bounds (norm_smul_le_of_le_one _ h _)])

private lemma compact_det_deriv (s : ℝ) (hx : (1 + s • X) * (1 + s • X)⁻¹ = 1)
    (hy : (1 + s • X)⁻¹ * (1 + s • X) = 1) :
    HasDerivAt (fun t : ℝ ↦ (1 + t • X).det)
      ((1 + s • X).det * ((1 + s • X)⁻¹ * X).trace) s := by
  have ha : HasDerivAt (fun t : ℝ ↦ 1 + t • X) X s := by
    simpa only [id, one_smul] using! ((hasDerivAt_id s).smul_const X).const_add (1 : Matrix n n ℂ)
  have hd := (hasDerivAt_det (γ := fun t : ℝ ↦ (1 + s • X)⁻¹ * (1 + t • X)) hy
    (ha.const_mul (1 + s • X)⁻¹)).const_mul (1 + s • X).det
  simpa only [← Matrix.det_mul, ← Matrix.mul_assoc, hx, Matrix.one_mul] using hd

/-- If X has Hilbert–Schmidt norm at most ½, then det(1+X) = exp(tr lg X), where lg is
`logOneAdd`; an integrated form of Jacobi's formula. -/
lemma det_one_add_eq_exp_trace_logOneAdd (h : ‖X‖ ≤ 2⁻¹) :
  (1 + X).det = cexp (logOneAdd X).trace := by
  let F : ℝ → ℂ := fun t ↦ ((1 + t • X)⁻¹ * X).trace
  have hi : IntervalIntegrable F MeasureTheory.volume 0 1 ∧
      (∫ t in (0 : ℝ)..1, F t) = (logOneAdd X).trace := by
    simpa only [F, Matrix.one_mul] using trace_mul_logOneAdd h 1
  have d (s : ℝ) (hs : s ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun t : ℝ ↦ (1 + t • X).det / exp (∫ r in (0 : ℝ)..t, F r))
          ((F - F) s) s := by
    rw [Set.uIcc_of_le zero_le_one] at hs
    have ⟨hn, hx, hy⟩ := (inv_one_add_bounds (norm_smul_le_of_le_one s h hs) le_rfl).1
    have hds : HasDerivAt (fun t : ℝ ↦ ∫ r in (0 : ℝ)..t, F r) (F s) s := by
      refine integral_hasDerivAt_right (hi.1.mono_set ?_) ⟨⊤, ?_⟩ ?_
      · rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le hs.1]
        exact Set.Icc_subset_Icc le_rfl hs.2
      all_goals simp [F, Matrix.inv_def]; fun_prop (disch := simp [hn])
    convert! (compact_det_deriv s hx hy).div hds.cexp (exp_ne_zero _) using 1
    simp [F] <;> ring
  have eq := integral_eq_sub_of_hasDerivAt d (hi.1.sub hi.1)
  have ht := sub_eq_zero.mp (eq.symm.trans (by simp))
  simp only [one_smul, zero_smul, add_zero, Matrix.det_one, integral_same, Complex.exp_zero, div_one, hi.2] at ht
  simpa only [one_mul] using (div_eq_iff (exp_ne_zero _)).mp ht

lemma norm_logOneAdd_le (h : ‖X‖ ≤ 2⁻¹) : ‖logOneAdd X‖ ≤ 2 * ‖X‖ :=
  (norm_integral_le_of_norm_le_const fun _ _ ↦ by grw [norm_le_insert', ← sub_one_mul, norm_mul_le,
  (inv_one_add_bounds (norm_smul_le_of_le_one _ h)).2]).trans_eq (by ring)

lemma norm_proj_mul_le (h : IsStarProjection P) (a : ‖X‖ ≤ ρ) : ‖P * X‖ ≤ ρ := by
  simpa [sub_mul, two_mul P, ← two_smul ℝ, norm_smul] using
    norm_add_le_of_le (frobenius_norm_mul_of_unitary h.two_mul_sub_one_mem_unitary.1 X ▸ a :) a

variable (p) [@DecidablePred.{1} n p]

/-- The diagonal complex matrix with entry 1 at the indices satisfying the condition p and 0 at
the other indices. -/
def coordProj : Matrix n n ℂ := diagonal (if p · then 1 else 0)

lemma isStarProjection_coordProj :
  IsStarProjection (coordProj p) := by aesop (add simp [isStarProjection_iff', coordProj, star])

lemma norm_entryMask_le {r} [DecidableRel r] : ‖entryMask r
  X‖ ≤ ‖X‖ := by simp [frobenius_norm_def]; gcongr; bound

lemma isAccretive_of_norm_sub_one_lt (h : ‖X - 1‖ < 1) : X.IsAccretive :=
  ((StarOrderedRing.isStrictlyPositive_iff_spectrum_pos _ (.add_star_self X)).2 fun x ↦ Not.imp_symm
    fun _ ↦ ⟨Units.mk0 (x - 2 : ℝ) (by grind) • .oneSub ((2 - x)⁻¹ • (1 - X - star (X - 1))) (by
    grw [norm_smul_of_nonneg, norm_sub_le, norm_sub_rev, norm_star, h] <;> bound), by
    simp [Algebra.algebraMap_eq_smul_one]; match_scalars <;> grind⟩).posDef

lemma flenstedJensen_shift_eq_conj (hg : l.HasGap h) {u} (hu : ∀ i j, ¬(l i < l j ∧ ε i = ε j) →
  u i j = 0) (a : X.IsAccretive) (b : ((1 - u) * X).IsAccretive) :
  l.flenstedJensen 1 ((1 - u) * X)ᴴ = conj (l.flenstedJensen 1 X) := have := b.det_ne_zero
  have k : 1 - u ∈ _ := mem_blockDiagAlg.2 (by aesop)
  have := flenstedJensen_eq_of_accretive hg (one_mem _) (by simpa) k (by aesop)
  by simp_all [flenstedJensen, conj_weightMinors, mul_comm, mul_assoc,
    hg.isKDominant_lowestKType.weightMinors_oppBorel_mul hg.neg.1 _ k (by
    simp_all [IsBorelMatrix, BlockTriangular]; grind), diagChar, ← integral_conj]

open Polynomial Lagrange Real Calc MeasureTheory

/-- Lagrange weights: for integers x_0 > … > x_{M−1} there are reals c_k ≥ 1 with c_k² = (−1)^k
∏_{j≠k}(x_k−x_j) =
|∏_{j≠k}(x_k−x_j)| such that every real polynomial P of degree < M has X^{M−1}-coefficient
Σ_k (−1)^k P(x_k)/c_k². -/
lemma exists_lagrange_weights {M} {x : Fin M → ℤ} (hx : StrictAnti x) : ∃ c : _ → ℝ, (∀ k, 1 ≤ c k ∧
    c k ^ 2 = (-1) ^ k.1 * ∏ j ∈ univ.erase k, (x k - x j : ℝ)) ∧ ∀ P : ℝ[X], P.degree < M →
    P.coeff (M - 1) = ∑ k, (-1) ^ k.1 * (P.eval (x k : ℝ) / c k ^ 2) := ⟨_, (⟨·, by
  simpa [*, mul_div_mul_left, mul_div] using fun P ↦ coeff_eq_sum (s := univ)
    (Int.cast_injective.comp hx.injective).injOn⟩) fun k ↦ (⟨one_le_sqrt.2 ·, sq_sqrt (by grind)⟩)
    (mod_cast by erw [← compl_singleton, ← Ioi_disjUnion_Iio, prod_disjUnion, ← Fin.card_Iio,
    mul_left_comm, ← prod_neg]; simp [Order.one_le_iff_pos, prod_pos, hx.lt_iff_gt])⟩

variable {n : _} [Fintype n]

/-- A frame for the complex matrix J with signs ε: an invertible matrix p with pᴴJp = diag(ε). -/
class SignFrame (J ε : outParam _) where (p : GL n ℂ) (gram_eq : p.1ᴴ * J * p.1 = signMatrix ε)

variable {ε : _} {A J} {l : @HCParam n ε} [p : SignFrame J ε] [IsHermInvolution J]

/-- The isomorphism of topological groups U(J) → U(diag ε), g ↦ p⁻¹gp, for an invertible p with
p*Jp = diag(ε). -/
def frameEquiv : U J ≃ₜ* USign ε :=
  { (U.conj p.1 p.2).symm with
    continuous_toFun :=
      (by fun_prop : Continuous fun g : U J ↦ p.1⁻¹ * (g : GL n ℂ) * p.1).subtype_mk _
    continuous_invFun :=
      (by fun_prop : Continuous fun g : USign ε ↦ p.1 * (g : GL n ℂ) * p.1⁻¹).subtype_mk _ }

/-- The function g ↦ ψ_λ(p⁻¹gp) on U(J), for l = 2λ and a frame p with p*Jp = diag(ε). -/
def HCParam.psiInFrame (l : HCParam ε) (g : U J) := l.dsCoeff (frameEquiv g)

omit [IsHermInvolution J] in
@[fun_prop] lemma continuous_psiInFrame :
  Continuous l.psiInFrame := by fun_prop [HCParam.psiInFrame]

lemma measurePreserving_frameEquiv : MeasurePreserving (frameEquiv (p := p)) :=
  measurePreserving_haarU _ p.1 1 _ (by simp [p.2]) (by tauto)

lemma integral_comp_frameEquiv {E} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : USign ε → E) :
    ∫ g, f (frameEquiv g) = ∫ g, f g :=
  measurePreserving_frameEquiv.integral_comp frameEquiv.measurableEmbedding _

/-- Let l = 2λ have gap 500n³+A for ε, n ≥ 1, J a hermitian involution, p invertible with p*Jp =
diag(ε). Then g ↦ deg_λ·ψ_λ(p⁻¹gp) is a kernel (`IsIdempotentKernel`) on U(J) for the compact dual
measure. -/
lemma isIdempotentKernel_psiInFrame [Nonempty n]
    (hg : l.HasLargeGap A) : IsIdempotentKernel (l.formalDegree *
  l.psiInFrame ·) := have h := HCParam.HasLargeGap.isIdempotentKernel_dsKernel hg.neg
  by simpa [dsKernel, formalDegree] using! show IsIdempotentKernel ((-l).dsKernel <| frameEquiv
    ·) by use by fun_prop, measurePreserving_frameEquiv.integrable_comp_of_integrable h.2 <;>
    simp [h.4, ← h.3, ← h.5, ← integral_comp_frameEquiv]

-- Adapted from grh-compact for this module tree. See THIRD_PARTY.md and third_party/grh-compact/NOTICE.
