import ResearchSupport.GRHSource.Lib.Weil.Fock.FockHarmonicCoeff
import ResearchSupport.GRHSource.Lib.Weil.DualPair.Kronecker
import ResearchSupport.GRHSource.Lib.DiscreteSeries.Rigidity.AnalyticVectors

/-! Known result: the Bargmann–Fock model of the harmonic (oscillator) representation of U(p,q). The
space here is the L¹ (Feichtinger) space of vacuum coefficients instead of the Hilbert Fock space.
No kernel formula is proved, only the derivative and coefficients between harmonic polynomials, with
weighted moments in place of Schwartz seminorms. Source: M. G. Davidson, The harmonic representation
of U(p,q) and its connection with the generalized unit disk, Pacific J. Math. 129 (1987), §1 and
Prop. 2.2; G. B. Folland, Harmonic Analysis in Phase Space (1989), ch. 1, 4; H. Reiter, Metaplectic
Groups and Segal Algebras, LNM 1382 (1989).

This file: Derivative of oscillator representation on polynomial vectors is the quadratic
creation-annihilation operator. Real unitary dual pair on Fock space: unitarity, derivative,
positivity on harmonics. -/

open Finset Matrix Heisenberg.IsVacuum Norms.L2Operator

private lemma compact_fock_zero {ι : Type} [Fintype ι] (ε : ι → ℤˣ)
    (B : MvPolynomial ι ℂ →ₗ⋆[ℂ] MvPolynomial ι ℂ →ₗ[ℂ] ℂ) (h0 : B 1 1 = 0)
    (e : ∀ j P Q, B Q (raiseOp ε j P) = ε j * B (lowerOp ε j Q) P ∧
      ε j * B Q (lowerOp ε j P) = B (raiseOp ε j Q) P) (Q P : MvPolynomial ι ℂ) :
    B Q P = 0 := by
  have right (j : ι) (p q : MvPolynomial ι ℂ) :
      B q (p * MvPolynomial.X j) = B (MvPolynomial.pderiv j q) p := by
    rcases Int.units_eq_one_or (ε j) with hj | hj
    · simpa [raiseOp, lowerOp, hj, mul_comm] using (e j p q).1
    · simpa [raiseOp, lowerOp, hj, mul_comm] using (e j p q).2
  have left (j : ι) (p q : MvPolynomial ι ℂ) :
      B (q * MvPolynomial.X j) p = B q (MvPolynomial.pderiv j p) := by
    rcases Int.units_eq_one_or (ε j) with hj | hj
    · simpa [raiseOp, lowerOp, hj, mul_comm] using (e j p q).2.symm
    · simpa [raiseOp, lowerOp, hj, mul_comm] using (e j p q).1.symm
  have h1 (q : MvPolynomial ι ℂ) : B q 1 = 0 := by
    induction q using MvPolynomial.induction_on with
    | C a => simp [MvPolynomial.C_eq_smul_one, h0]
    | add p q hp hq => simp [hp, hq]
    | mul_X p j _ => simp [left]
  induction P using MvPolynomial.induction_on generalizing Q with
  | C a => simp [MvPolynomial.C_eq_smul_one, h1]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j ih => simp [right, ih]

private lemma compact_fock_diff {ι : Type} [Fintype ι] {ε : ι → ℤˣ}
    {γ : ℝ → USign ε} {Y : Matrix ι ι ℂ} (h0 : γ 0 = 1)
    (h : HasDerivAt (γ · |>.1.1) Y 0) (P : MvPolynomial ι ℂ) :
    DifferentiableAt ℝ (fun t ↦ realWeil (γ t) (polyVector ε P)) 0 := by
  have hd := hasDerivAt_det (by simp [h0]) ((h.const_mul (1 - posProj ε)).const_add (posProj ε))
  have hi := h.differentiableAt.inverse (by simp)
  have' := hd.differentiableAt.star.smul (((differentiableAt_superposition ε P (fun (a, b) (_,
    y) ↦ (a *ᵥ y + posProj ε *ᵥ (star y ᵥ* b - a *ᵥ y), -(star y ᵥ* b ⬝ᵥ a *ᵥ y) / 2))
    ..).restrictScalars ℝ).comp 0 (hi.prodMk hi.star))
  simpa [star_mulVec, weilRep_eq_integral, ← principalMinor_sign_eq_det, holCoord, realVac] using!
    this
  repeat fun_prop [mulVec, vecMul, dotProduct]
  repeat simp [star_trivial, *, smul_vecMul, field, ← smul_sub, holCoord]

section
variable {ι : Type} [Fintype ι] {ε : ι → ℤˣ}
private lemma compact_fock_det {γ : ℝ → USign ε}
    {Y : Matrix ι ι ℂ} (hγ_zero : γ 0 = 1)
    (hγ : HasDerivAt (fun t : ℝ ↦ (γ t).1.1) Y 0) :
    HasDerivAt (fun t : ℝ ↦ (posProj ε + (1 - posProj ε) * (γ t).1.1).det)
      ((1 - posProj ε) * Y).trace 0 :=
  hasDerivAt_det (by simp [hγ_zero]) ((hγ.const_mul _).const_add (posProj ε))

/-- For a curve γ in U(ε) with γ(0) = 1 whose matrix has derivative Y at 0, the matrix Y is
skew-adjoint for the signs: conj(Y_ji) ε_j = −ε_i Y_ij for all indices i, j. -/
private lemma compact_fock_skew
    {γ : ℝ → USign ε} {Y : Matrix ι ι ℂ} (hγ_zero : γ 0 = 1)
    (hγ : HasDerivAt (fun t : ℝ ↦ (γ t).1.1) Y 0) (i j : ι) :
    star (Y j i) * ε j = -(ε i * Y i j) := by
  -- Differentiate the equation γ(t)* J γ(t) = J of the unitary group, J = diag(ε), at 0.
  have form_const :
      HasDerivAt (fun t : ℝ ↦ star (γ t).1.1 * signMatrix ε *
        (γ t).1.1) (0 : Matrix ι ι ℂ) 0 :=
    (hasDerivAt_const 0 (signMatrix ε)).congr_of_eventuallyEq (.of_forall fun t ↦ (γ t).prop)
  have sum_zero :
      star Y * signMatrix ε * (γ 0).1.1 +
        star (γ 0).1.1 * signMatrix ε * Y = 0 :=
    ((hγ.star.mul_const _).mul hγ).unique form_const
  simpa [hγ_zero, signMatrix, add_eq_zero_iff_eq_neg] using congrFun (congrFun sum_zero i) j

private lemma compact_fock_gl (a b : ι) :
    modelEval 0 (polyVector ε (glOp ε a b 1)) = -(1 - posProj ε) b a := by
  aesop (add simp [glOp, raiseOp, lowerOp, realVac, posProj, Matrix.one_apply, diagonal])
private lemma compact_fock_raise {γ : ℝ → USign ε}
    {Y : Matrix ι ι ℂ} (hγ_zero : γ 0 = 1)
    (hγ : HasDerivAt (fun t : ℝ ↦ (γ t).1.1) Y 0)
    {D : MvPolynomial ι ℂ → fockSpace ε}
    (hD : ∀ Q P : MvPolynomial ι ℂ,
      HasDerivAt (fun t : ℝ ↦ fockMatrixCoeff (γ t) Q P) (realInner Q (D P)) 0)
    (j : ι) (P Q : MvPolynomial ι ℂ) :
    realInner Q (D (raiseOp ε j P)) =
      ∑ i : ι, Y i j * ε i * realInner (lowerOp ε i Q) (polyVector ε P) +
        ε j * realInner (lowerOp ε j Q) (D P) := by
  have entry (a b : ι) : HasDerivAt (fun t : ℝ ↦ (γ t).1.1 a b) (Y a b) 0 :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hγ a) b
  -- The right side of the relation at `γ t`, differentiated by the product rule.
  have sum_deriv : HasDerivAt
      (fun t : ℝ ↦ ∑ i : ι,
        (γ t).1.1 i j * ε i * fockMatrixCoeff (γ t) (lowerOp ε i Q) P)
      (∑ i : ι, (Y i j * ε i * fockMatrixCoeff (γ 0) (lowerOp ε i Q) P +
        (γ 0).1.1 i j * ε i * realInner (lowerOp ε i Q) (D P))) 0 :=
    .fun_sum fun i _ ↦ ((entry i j).mul_const _).fun_mul (hD _ P)
  -- `fockMatrixCoeff_raiseOp` at each `γ t` says that the two curves agree, so their derivatives
  -- do; at `γ 0 = 1` only the term `i = j` of the second sum remains.
  simpa [Matrix.one_apply, hγ_zero, sum_add_distrib] using (hD Q (raiseOp ε j P)).unique
    (sum_deriv.congr_of_eventuallyEq
      (.of_forall fun t : ℝ ↦ (fockMatrixCoeff_raiseOp_lowerOp (γ t) P Q j).1))

private lemma compact_fock_lower {γ : ℝ → USign ε}
    {Y : Matrix ι ι ℂ} (hγ_zero : γ 0 = 1)
    (hγ : HasDerivAt (fun t : ℝ ↦ (γ t).1.1) Y 0)
    {D : MvPolynomial ι ℂ → fockSpace ε}
    (hD : ∀ Q P : MvPolynomial ι ℂ,
      HasDerivAt (fun t : ℝ ↦ fockMatrixCoeff (γ t) Q P) (realInner Q (D P)) 0)
    (j : ι) (P Q : MvPolynomial ι ℂ) :
    ε j * realInner Q (D (lowerOp ε j P)) =
      ∑ i : ι, starRingEnd ℂ (Y i j) * realInner (raiseOp ε i Q) (polyVector ε P) +
        realInner (raiseOp ε j Q) (D P) := by
  have entry (a b : ι) : HasDerivAt (fun t : ℝ ↦ (γ t).1.1 a b) (Y a b) 0 :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hγ a) b
  -- The right side of the relation at `γ t`, differentiated by the product rule.
  have sum_deriv : HasDerivAt
      (fun t : ℝ ↦ ∑ i : ι,
        star ((γ t).1.1 i j) * fockMatrixCoeff (γ t) (raiseOp ε i Q) P)
      (∑ i : ι, (star (Y i j) * fockMatrixCoeff (γ 0) (raiseOp ε i Q) P +
        star ((γ 0).1.1 i j) * realInner (raiseOp ε i Q) (D P))) 0 :=
    .fun_sum fun i _ ↦ (entry i j).star.fun_mul (hD _ P)
  -- `fockMatrixCoeff_lowerOp` at each `γ t` says that the two curves agree, so their derivatives
  -- do; at `γ 0 = 1` only the term `i = j` of the second sum remains.
  simpa [Matrix.one_apply, hγ_zero, sum_add_distrib] using
    ((hD Q (lowerOp ε j P)).const_mul (ε j : ℂ)).unique (sum_deriv.congr_of_eventuallyEq
      (.of_forall fun t : ℝ ↦ (fockMatrixCoeff_raiseOp_lowerOp (γ t) P Q j).2))

end

private lemma compact_fock_pair_zero {ι : Type} [Fintype ι] {ε : ι → ℤˣ}
    {γ : ℝ → USign ε} {Y : Matrix ι ι ℂ} (h0 : γ 0 = 1)
    (h : HasDerivAt (γ · |>.1.1) Y 0)
    (D : MvPolynomial ι ℂ →ₗ[ℂ] fockSpace ε)
    (B : MvPolynomial ι ℂ →ₗ⋆[ℂ] MvPolynomial ι ℂ →ₗ[ℂ] ℂ)
    (B_apply : ∀ Q P : MvPolynomial ι ℂ,
      B Q P = realInner Q (D P) - realInner Q (polyVector ε (weilDeriv ε Y P)))
    (pair_deriv : ∀ Q P : MvPolynomial ι ℂ,
      HasDerivAt (fun t : ℝ ↦ fockMatrixCoeff (γ t) Q P) (realInner Q (D P)) 0) :
    ∀ Q P, B Q P = 0 := by
  have skew (i j : ι) : starRingEnd ℂ (Y j i) * ε j = -(ε i * Y i j) :=
    compact_fock_skew h0 h i j
  have B_one : B 1 1 = 0 := by
    have vacuum_coeff :
        HasDerivAt (fun t : ℝ ↦ fockMatrixCoeff (γ t) 1 1) (-((1 - posProj ε) * Y).trace) 0 := by
      simpa [principalMinor_sign_eq_det, h0] using!
        (compact_fock_det h0 h).inv
    rw [B_apply, (pair_deriv 1 1).unique vacuum_coeff, trace_mul_comm]
    simp [weilDeriv, trace, Matrix.mul_apply, ← valueAt_apply, compact_fock_gl, mul_sub,
      sum_sub_distrib, Matrix.one_apply]
  have raise_adjoint (P Q : MvPolynomial ι ℂ) (i : ι) :
      realInner (polyVector ε Q) (polyVector ε (raiseOp ε i P)) =
        ε i * realInner (polyVector ε (lowerOp ε i Q)) (polyVector ε P) := by
    simpa [Matrix.one_apply] using (fockMatrixCoeff_raiseOp_lowerOp (ε := ε) 1 P Q i).1
  have lower_adjoint (P Q : MvPolynomial ι ℂ) (i : ι) :
      ε i * realInner (polyVector ε Q) (polyVector ε (lowerOp ε i P)) =
        realInner (polyVector ε (raiseOp ε i Q)) (polyVector ε P) := by
    simpa [Matrix.one_apply] using (fockMatrixCoeff_raiseOp_lowerOp (ε := ε) 1 P Q i).2
  have comm_raise (j : ι) (P : MvPolynomial ι ℂ) : weilDeriv ε Y (raiseOp ε j P) =
      raiseOp ε j (weilDeriv ε Y P) + ∑ a : ι, Y a j • raiseOp ε a P := by
    simp [weilDeriv, glOp, canonical_commutation, apply_ite (DFunLike.coe _), sum_add_distrib]
  have comm_lower (j : ι) (P : MvPolynomial ι ℂ) : weilDeriv ε Y (lowerOp ε j P) =
      lowerOp ε j (weilDeriv ε Y P) - ∑ b : ι, Y j b • lowerOp ε b P := by
    simp [weilDeriv, glOp, canonical_commutation, sum_add_distrib]
  have move_raise (j : ι) (P Q : MvPolynomial ι ℂ) :
      B Q (raiseOp ε j P) = ε j * B (lowerOp ε j Q) P := by
    simp only [B_apply, compact_fock_raise h0 h pair_deriv, comm_raise,
      map_add, map_sum, map_smul, smul_eq_mul, raise_adjoint, ← mul_assoc]
    ring
  have move_lower (j : ι) (P Q : MvPolynomial ι ℂ) :
      ε j * B Q (lowerOp ε j P) = B (raiseOp ε j Q) P := by
    simp only [B_apply, mul_sub, compact_fock_lower h0 h pair_deriv,
      comm_lower, map_sub, map_sum, map_smul, smul_eq_mul, mul_sum, ← lower_adjoint, ← mul_assoc,
      skew, neg_mul, sum_neg_distrib]
    ring
  have e j P Q : B Q (raiseOp ε j P) = ε j * B (lowerOp ε j Q) P ∧
      ε j * B Q (lowerOp ε j P) = B (raiseOp ε j Q) P := ⟨move_raise j P Q, move_lower j P Q⟩
  exact compact_fock_zero ε B B_one e

/-- If γ is a curve in U(ε) with γ(0) = 1 whose matrix has derivative Y at 0, then t ↦
ω₀(γ(t))v_P has derivative v_Q in 𝓕 at 0, where Q is the polynomial `weilDeriv` ε Y P.

Known result: Bargmann–Fock model of the harmonic (oscillator) representation of U(p,q). -/
lemma hasDerivAt_realWeil {ι : Type} [Fintype ι] {ε : ι → _} {γ : ℝ → _} {Y} (h0 : γ 0 = 1) (h :
    HasDerivAt (γ · |>.1.1) Y 0) P :
  HasDerivAt (fun t ↦ realWeil (γ t) (polyVector ε P)) (weilDeriv ε Y P) 0 := by
  have h_diff := compact_fock_diff h0 h
  let D : MvPolynomial ι ℂ →ₗ[ℂ] fockSpace ε :=
    { toFun := fun P ↦ deriv (fun t : ℝ ↦ realWeil (γ t) (polyVector ε P)) 0
      map_add' := by simp [h_diff]
      map_smul' := by simp [h_diff, deriv_fun_const_smul] }
  let B : MvPolynomial ι ℂ →ₗ⋆[ℂ] MvPolynomial ι ℂ →ₗ[ℂ] ℂ :=
    (realInner.toLinearMap₁₂ ∘ₛₗ polyVector ε).compl₂ (D - polyVector ε ∘ₗ weilDeriv ε Y)
  have B_apply (Q P : MvPolynomial ι ℂ) :
      B Q P = realInner Q (D P) - realInner Q (polyVector ε (weilDeriv ε Y P)) := by simp [B]
  have pair_deriv (Q P : MvPolynomial ι ℂ) :
      HasDerivAt (fun t : ℝ ↦ fockMatrixCoeff (γ t) Q P) (realInner Q (D P)) 0 :=
    (h_diff P).hasDerivAt.map_clm _
  have B_zero (Q : MvPolynomial ι ℂ) : B Q P = 0 :=
    compact_fock_pair_zero h0 h D B B_apply pair_deriv Q P
  have orth (v : fockSpace ε) : realInner v (D P - polyVector ε (weilDeriv ε Y P)) = 0 :=
    isClosed_property denseRange_polyVector (realInner.flip _).isClosed_ker B_zero v
  have h_D_eq : D P = polyVector ε (weilDeriv ε Y P) :=
    eq_of_sub_eq_zero (eq_zero_of_modelInner_self (orth _))
  exact (h_diff P).hasDerivAt.congr_deriv h_D_eq

open MvPolynomial ComplexOrder Kronecker MatrixOrder Fintype Algebra.TensorProduct
  NonUnitalStarAlgHom
variable {R C : Type} [Fintype R] [Fintype C] (ε : R → _) (ε' : C → _)

/-- The homomorphism (g, h) ↦ h ⊗ (g⁻¹)ᵀ, that is x ↦ hxg⁻¹ on R×C matrices, from U(ε′) × U(ε)
to the unitary group of the signs ε_rε′_c. -/
noncomputable def pairHom : USign ε' × USign ε →* USign (pairSign 1 ε ε') :=
  U.kron IsHermInvolution.mul_self (by simp [signMatrix, pairSign, diagonal]; aesop)

attribute [local simp] pairHom pairSign smul_smul kroneckerBilinear canonical_commutation

/-- For g in U(ε′) and h in U(ε), the ℓ² operator norm of the matrix of x ↦ hxg⁻¹ is at most
‖g‖·‖h‖. -/
lemma norm_pairHom_le g h : ‖(pairHom ε ε' (g, h)).1.1‖ ≤ ‖g.1.1‖ * ‖h.1.1‖ := by
  let k := (kroneckerStarAlgEquiv R C ℂ).toStarAlgHom
  convert! norm_mul_le_of_le ((norm_apply_le (k.comp ⟨includeRight.comp (transposeAlgEquiv
    ..).symm.toAlgHom, ?_⟩) _).trans_eq (U.norm_inv g)) (norm_apply_le (k.comp ⟨includeLeft, ?_⟩) _)
  erw [← mul_kronecker_mul]; repeat aesop

variable {ε ε'} (f : USign ε →* USign ε') (γ : ℤ)

/-- For a homomorphism f: U(ε) → U(ε′) and an integer γ, the representation g ↦ det(g)^γ
ω₀(f(g)) of U(ε) on the Fock space of ε′. -/
@[simps] noncomputable def detTwist := MonoidHom.mk ⟨fun g ↦
  g.1.1.det ^ γ • realWeil (f g), by simp⟩ (by simp [mul_zpow, mul_comm])

variable {f γ}

/-- For a continuous homomorphism f: U(ε) → U(ε′) with ‖f(g)‖ ≤ a‖g‖, ε′ indexed by C, the Fock
representation g ↦ det(g)^γ ω(f(g)) is strongly continuous, of norm O(‖g‖^{|C|}), and
preserves the positive definite hermitian form ∫ c̄c′. -/
lemma isUnitaryRep_detTwist {a} (hn : ∀ {g}, ‖(f g).1.1‖ ≤ a * ‖g.1.1‖) (hf : Continuous f := by
  rw [continuous_U_iff_matrix]; fun_prop [kroneckerMap]) : IsUnitaryRep (Fintype.card C) (detTwist f
  γ) realInner := ⟨by simp; fun_prop (disch := simp), by simp [field, ← mul_zpow, RCLike.mul_conj],
  conj_modelInner, fun _ ↦ by simp_intro _ [modelInner_self]; positivity ∘ mt
  eq_zero_of_modelInner_self, _, fun _ ↦ by simp [norm_smul, weilRep]; grw [norm_integrated_flip_le,
  mul_comm, realAction, norm_realMultiplier_le, hn, mul_pow, mul_assoc]⟩

lemma isDerivedAction_detTwist {ρ} F (c : ℤˣ) (hρ : ρ.ρ =
  weilDeriv ε' ∘ₗ F + (γ : ℂ) • (traceLinearMap ..).smulRight 1) (h : ∀ Y, f (expU Y) =
  c • F (NormedSpace.exp (c • Y.1))) : IsDerivedAction (detTwist f γ) (polyVector ε') ρ :=
  fun _ _ ↦ by apply (((hasDerivAt_zpow ..).comp 0 (hasDerivAt_det _ (hasDerivAt_exp_smul_const
  ..))).smul (hasDerivAt_realWeil _ (by simpa [h, smul_comm c] using!
  (hasDerivAt_exp_smul_const ..).map_clm (.mk (c • F) (c • F).continuous_of_finiteDimensional)) _)).congr_deriv <;> aesop

/-- Suppose z and f(z) are positive definite, diag(d) commutes with f(z), and P ≠ 0 is killed by
∂_i∂_j whenever d_i = d_j and ε′_i ≠ ε′_j. Then ⟨v_P, π(z)v_P⟩ is a positive real, π being
the twisted action `detTwist` f γ. -/
lemma realInner_detTwist_pos {κ} (d : C → κ) {P z} : P ≠ 0 ∧ z.1.1.PosDef ∧ (f z).1.1.PosDef ∧ (∀ i
  j, d i ≠ d j → (f z).1 i j = 0) ∧ (∀ i j, d i = d j ∧ ε' i ≠ ε' j → pderiv i (pderiv j P) = 0) →
  0 < realInner (polyVector _ P) (detTwist f γ z P) := fun ⟨_, hz, hu, hd, hP⟩ ↦ by
  simp [zpow_pos hz.det_pos]
  have ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.1 (by simp [complexLinearPart,
    add_nonneg, apply_ite, conjugate_nonneg_of_nonneg, le_iff, hu.posSemidef, posProj] :
    0 ≤ complexLinearPart (f z)).posSemidef.inv.nonneg
  erw [← fockMatrixCoeff, fockMatrixCoeff_eq_realInner _ hd P hP P hP, hb, linSubst_mul,
    realInner_polyVector, map_linSubst, ← fockPairing_linSubst]
  exact mul_pos (inv_pos.2 (hu.submatrix (by simp)).det_pos) (fockPairing_star_self_pos ((congrArg
    (linSubst (complexLinearPart (f z)) ∘ linSubst b)).mt (by simpa [← linSubst_mul, ← hb])))

variable {ι} [Fintype ι] {η : ι → _} (T : FockDualPair ε ε' ι) (π :
  USign ε →* fockSpace η →L[ℂ] fockSpace η)

/-- π is a continuous unitary representation of U(ε) on Fock space, of norm O(‖g‖^{|R||C|}),
with derivative `oscRows` on polynomials, and ⟨v_P, π(z)v_P⟩ > 0 for z positive definite, P
≠ 0 satisfying `IsHarmonic`. -/
structure OscillatorRep where
  unitary_rep : IsUnitaryRep (Fintype.card ι) π realInner
  derives : IsDerivedAction π (polyVector η) T.oscRows
  inner_pos P z : P ≠ 0 → T.IsHarmonic P → z.1.1.PosDef → 0 < realInner P (π z P)

/-- Commuting representations π of U(ε) and π′ of U(ε′) on one Fock space, each a `OscillatorRep`:
π for the rows of T, π′ for the columns (`FockDualPair.swap`). -/
structure OscillatorPair π' extends OscillatorRep T π where
  column_rep : OscillatorRep T.swap π'
  commute g h : Commute (π g) (π' h)

/-- On the Fock space of R×C matrices with signs ε_rε′_c, the representations h ↦ (det h)^γ
ω(x ↦ hx) of U(ε) and g ↦ (det g)^γ′ ω(x ↦ xg⁻¹) of U(ε′) form a `OscillatorPair` with σ = 1 and
constants γ, γ′ + |R| (`FockDualPair.std`). -/
lemma oscillatorPair_detTwist {γ'} : OscillatorPair (.std ε ε' γ γ') (detTwist ((pairHom ..).comp
  (.inr ..)) γ) (detTwist ((pairHom ..).comp (.inl ..)) γ') := by use ⟨isUnitaryRep_detTwist
  (norm_pairHom_le ..) (by
    rw [continuous_U_iff_matrix]
    change Continuous (fun h : USign ε ↦ h.1.1 ⊗ₖ ((1 : USign ε')⁻¹).1.1ᵀ)
    fun_prop [kroneckerMap]), isDerivedAction_detTwist (kroneckerBilinear.flip 1) 1 (ext_linearMap _ ?_)
  ?_, fun _ _ _ _ _ ↦ realInner_detTwist_pos (·.2) ?_⟩, ⟨isUnitaryRep_detTwist ((norm_pairHom_le
  ..).trans_eq (by ring)) (by
    rw [continuous_U_iff_matrix]
    change Continuous (fun g : USign ε' ↦ (1 : Matrix R R ℂ) ⊗ₖ g⁻¹.1.1ᵀ)
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    rcases i with ⟨i₁, i₂⟩
    rcases j with ⟨j₁, j₂⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.transpose_apply]
    fun_prop), isDerivedAction_detTwist (-kroneckerBilinear 1 ∘ₗ (transposeLinearEquiv
  ..).1) (-1) (ext_linearMap _ ?_) ?_, fun _ _ _ _ _ ↦ realInner_detTwist_pos (·.1) ?_⟩ <;> simp_all
  [swap_oscRows_E, weilDeriv, LinearMap.ext_ring_iff, commute_iff_eq, mul_comm, ← map_mul, exp_neg,
  PosDef.kronecker, PosDef.one, sum_prod_type, single_apply, ite_and] <;> aesop (add simp [oscRows,
  add_comm, DFunLike.ext_iff, smul_eq_C_mul])

lemma principalMinor_kronecker_one g p [@DecidablePred (R × C) p] : principalMinor (g ⊗ₖ 1) p = ∏ c,
  principalMinor g (p ⟨·, c⟩) := by
  erw [kronecker_one, ← principalMinor_submatrix (.prodComm ..), principalMinor_blockDiagonal]; rfl

-- Adapted from grh-compact for this module tree. See THIRD_PARTY.md and third_party/grh-compact/NOTICE.
