import ResearchSupport.GRHSource.Lib.Weil.DualPair.ThetaIntegralLaws

/-! Part of: Tower property: constant term of a theta lift along an isotropic line (known result;
see Lib.SiegelWeil.Tower.LargeSideConstantTerm).

This file: Constant term of a theta integral along an isotropic line, unfolded over orbits. -/
seal Finset.univ Finset.sum Finset.prod

noncomputable section


open Matrix MeasureTheory Measure Units MulAction Space Splitting Submodule Pointwise Function Equiv
  WeilData
variable {E} [Field E] [CMType E] [WeilData E] {n n' r r'} [Fintype n] [Fintype n'] [Fintype r]
  [Fintype r'] {s s' t t'} {W : Space E n s} {W' : Space E n' s'} {V : Space E r t}
  {V' : Space E r' t'} (A : W'.Splitting W Unit) (X : V'.Splitting V Unit) (a b : AutChar E)

/-- The product of the invariant probability measures on 𝔸ⁿ/Eⁿ and 𝔸/E; integrating along
`lineRadical` against it gives the constant term along an isotropic line. -/
abbrev radicalMeasure := (ratMatrices E n Unit).qms.prod (ratMatrices E Unit Unit).qms

/-- The contribution of a rational vector x of V to the constant term along the line of A: the
mean of its term over the radical if x is isotropic, else 0. -/
def constTermAt x f := if xᴴ * V.J * x = 0 then ⨍ y,
  A.thetaTerm V 1 1 f (lineRadical A (y, 0)) x 1 ∂(ratMatrices ..).qms else 0

attribute [-instance] locallyCompact_of_proper DiscreteUniformity.instDiscreteTopology
attribute [local simp] Splitting.thetaTerm sourceTerm_radicalElt star_eq_conjTranspose lineLevi
  radicalElt_mul_kAdelic radicalElt_inv

lemma constTermAt_eq_integral x f : constTermAt A x f = ∫ q,
  A.thetaTerm V a b f (lineRadical A q) x 1 ∂radicalMeasure := by
  erw [constTermAt, ← mul_boole, ← isDualFamily_ratMatrices.quotMean_eq_ite,
    ← average_quotMeasure_eq_quotMean _ volume (isDualFamily_ratMatrices.1 _), ← integral_prod_mul]
  simp [↓gram_at_point_eq_map, ← mul_assoc, ← map_mul, -coe_units_inv]
  simp [trace, entrywise, mul_comm]

lemma hasSum_constTermAt {f} : HasSum (fun x ↦ constTermAt A (replicateCol _ x) f)
    (∫ q, pairTheta _ V a b f (lineRadical A q, 1) ∂radicalMeasure) := by
  simp_rw [constTermAt_eq_integral A a b, Splitting.thetaTerm]
  exact (piCongrRight fun _ ↦ funUnique ..).hasSum_iff.1 (hasSum_integral_of_dominated_convergence _
    (by fun_prop)
    (by simpa [↓sourceTerm_radicalElt, ↓sourceTerm_eq_mixedTerm] using fun _ ↦ .of_forall fun _ ↦
    norm_apply_le ..) (.of_forall fun _ ↦ ((summable_norm_mixedTerm ..).mul_left _).comp_injective
    uncurry_injective) (by simp) (.of_forall fun _ ↦ hasSum_theta_sourceTerm ..))

lemma constTermAt_zero f : constTermAt A 0 f = θ _ (A.sourceTerm V 0 f) := by simp [constTermAt]

open MatMul

lemma constTermAt_smul_k {ξ} (h : ξ ≠ 0) {f} : constTermAt A (ξ • X.k) f =
  θ _ (lineTerm A X true (toAdele ξ) f) := by
  let φ : Matrix n Unit (𝔸 E) →+ _ := .mk' (toAdele ξ • matToVec ·ᴴ) (by simp)
  have h₀ y : y ∈ ratMatrices .. → φ y ∈ _root_.ratVectors .. := .imp' (ξ • matToVec ·ᴴ) (by aesop)
  erw [Splitting.zeroTerm_apply, ← quotMean_comp _ φ (isContPeriodic_along_k ..) h₀
    (⟨conjTranspose <| toAdele ξ⁻¹ • vecToMat ·, _⟩) _, ← average_quotMeasure_eq_quotMean _ volume
    ⟨_, by grind -ring -linarith [(isContPeriodic_along_k ..).2]⟩, constTermAt] <;>
  simp [X.k.map_smulₛₗ _ toAdele, φ, kAdelic, ↓homTarget_kAdelic, smul_smul, ← map_mul, h,
    kronecker_mulVec_eq_matToVec, dualFrame, -transpose_mul] <;> fun_prop [matToVec]

/-- If the theta kernel of f is `IsTargetBounded`, the constant term at g, along the isotropic line
of A, of its theta integral over [U(V)] is the integral over h of the sum over rational x of the
terms `constTermAt` of ω(g,h)f. -/
lemma integral_thetaIntegral_lineRadical {f} (h : IsTargetBounded _ V f) g : ∫ q,
  thetaIntegral _ V a b f (lineRadical A q * g) ∂radicalMeasure = ∫ h, ∑' x, constTermAt A
  (replicateCol _ x) (pairWeil _ V a b (g, h) f) ∂V.quotMeasure := h.elim fun _ ⟨_, h⟩ ↦ by
  choose _ k _ _ o e using exists_isCompact_rat_mul_radicalElt_mem A
  simpa [(hasSum_constTermAt A a b).tsum_eq, ← pairTheta_mul] using! integral_integral_swap
    (.of_bound (by fun_prop) _ (.of_forall fun _ ↦ (h ..).trans ((exists_mul_height_pow_le
    (k.image_auto (· * g)) _).choose_spec _ _ (o ..) ⟨_, e .., mul_assoc ..⟩)))

private lemma compact_mem_line (g : G E t') :
    g ∈ (stabilizer (U V'.J) (E ∙ X.k.col ())).map V'.ratEmbed ↔
      g ∈ V'.Γ ∧ ∃ ξ : Eˣ, X.ActsOnFrame g (scalar Unit (toAdele ξ.val)) := by
  have h_rat (γ : U V'.J) : γ ∈ stabilizer (U V'.J) (E ∙ X.k.col ()) ↔
      ∃ ξ : Eˣ, X.ActsOnFrame (V'.ratEmbed γ) (scalar Unit (toAdele ξ.val)) := by
    have h_frame (ξ : Eˣ) : X.ActsOnFrame (V'.ratEmbed γ) (scalar Unit (toAdele ξ.val)) ↔
        ∀ i : r', ((V'.ratEmbed γ).mat *ᵥ V'.vecAtPoint (X.k.col ())) i =
          V'.vecAtPoint (X.k.col ()) i * toAdele ξ.val := by
      simp only [ActsOnFrame, ← ext_iff, Unique.forall_iff, scalar_apply, mul_diagonal]
      rfl
    have h_span : γ ∈ stabilizer (U V'.J) (E ∙ X.k.col ()) ↔
        ∃ ξ : Eˣ, ξ • X.k.col () = γ.val.val *ᵥ X.k.col () := by
      rw [← span_singleton_eq_span_singleton, eq_comm]
      simp [Subgroup.smul_def, Units.smul_def, smul_span]
    simp only [h_span, h_frame, ← V'.vecAtPoint_injective.eq_iff, ← ratEmbed_mulVec_vecAtPoint]
    simp [Units.smul_def, funext_iff, mul_comm (toAdele _), eq_comm]
  simp only [Space.Γ, Subgroup.mem_map, MonoidHom.mem_range, h_rat]
  grind

private lemma compact_line_iwasawa :
    let η (p : Matrix r Unit (𝔸 E) × selfAdjoint (Matrix Unit Unit (𝔸 E))) :=
      X.radicalElt p.1 p.2.1
    ∃ c ≠ (0 : ℝ), ∀ F : G E t' → ℂ, Measurable F →
    (∀ n ∈ Set.range η, ∀ h, F (n * h) = F h) →
    ((stabilizer (U V'.J) (E ∙ X.k.col ())).map V'.ratEmbed).FixesLeft F →
    let Θ (p : ((𝔸 E)ˣ × G E t) × maxCompact E t') :=
      (ideleAbs p.1.1 ^ (Fintype.card r + 1) : ℝ) * F (lineLevi X p.1 * p.2)
    let ν := (((principalAdeleUnits E).qms haar).prod V.quotMeasure).prod haar
    Integrable Θ ν →
      Integrable F (((stabilizer (U V'.J) (E ∙ X.k.col ())).map V'.ratEmbed).qms volume) ∧
        (∫ h, F h ∂((stabilizer (U V'.J) (E ∙ X.k.col ())).map V'.ratEmbed).qms volume) =
          c * integral ν Θ := by
  intro η
  have m (g : G E t') := (compact_mem_line X g).symm
  let P b : selfAdjoint (Matrix Unit Unit (𝔸 E)) := ⟨_, .add_star_self (toAdele (2⁻¹ : E) • b)⟩

  have ρ c b : X.radicalElt c b ∈ Set.range η := ⟨(c, P b), G.ext_mat (by
    simp [η, P, radicalElt]; match_scalars <;> grind)⟩
  obtain ⟨_, h, _, κ, K⟩ := Surjective.countable (inferInstance : IsNoetherian E (r' → E)).1,
    LeftInverse.isClosedEmbedding (f := fun g ↦
    (-X.iCoord * g.mat * X.lAdelic, P (-toAdele (j : E) • X.kCoord * g.mat * X.lAdelic))) (g :=
    η) (by rintro ⟨_, _, b⟩; simp [η, P, radicalElt, IsHermitian.eq b]; match_scalars
    <;> grind) (by fun_prop) (by fun_prop), exists_isCompact_rat_mul_radicalElt_mem X
   -- the radical and its Haar measure
  let N := Subgroup.ofDiv (.range η) .of_subtype (by
    rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩; erw [radicalElt_inv, radicalElt_mul]; apply ρ)
  let e : _ ≃ₜ N := h.toHomeomorph
  have : IsHaarMeasure ((volume.prod addHaar).map e) := by
    refine' { IsFiniteMeasureOnCompacts.map _ e, e.2.isOpenPosMeasure_map e.surjective with .. }
    refine fun ⟨_, x, rfl⟩ ↦ ((e.measurable.measurePreserving _).of_semiconj
      ((measurePreserving_add_left _ x.1).skew_product (g := fun c b ↦
      x.2 + P (toAdele (j : E) • x.1ᴴ * stdForm E t * c) + b) (Continuous.measurable ?_) ?_) (by
      intro; ext1; show η _ = _ * η _; apply G.ext_mat; simp [η, P, radicalElt]; clear * -
      match_scalars <;> grind) ?_).2 <;> first | fun_prop | simp [map_add_left_eq_self]
  refine (integral_orbitMeasure_iwasawa (ideleAbs ·.1 ^ (Fintype.card r + 1)) volume
    (haar.prod volume) haar (lineLevi X) h.2 (by fun_prop) (by simp)
    (by simp [G.continuous_iff, Splitting.levi]; fun_prop) (X.iwasawa · |>.elim fun _ ⟨hk, a, _, _,
    _, _, p, h⟩ ↦ ⟨⟨_, ρ ..⟩, (a.det⁻¹, p), ⟨_, hk⟩⁻¹, eq_mul_inv_of_mul_eq (h.trans congr(_ *
    X.levi $(by ext <;> simp)))⟩) (fun p f o ↦ (e.measurableEmbedding |>.lintegral_map _).trans
    (congr(∫⁻ _, f $(mul_inv_eq_of_eq_mul (levi_conj_radicalElt ..)) ∂_).trans
    (((MeasurePreserving.prod ⟨Continuous.measurable (by fun_prop), volume_map_mul_mul_adele _
    (star _)⟩ ⟨by fun_prop, map_conjugate_selfAdjoint addHaar⟩).lintegral_comp
    (o.comp h.measurable)).trans ?_))) (fun (a, g) ⟨_, e⟩ ↦ by simpa [Splitting.levi, η, radicalElt,
    ← G.isClosedEmbedding_mat.1.2.eq_iff, ← ext_iff] using congr((X.kCoord * ($e).mat * X.kAdelic,
    X.iCoord * ($e).mat * X.iAdelic)).symm) ((principalAdeleUnits E).subtype_injective.prodMap
    Subtype.val_injective) (((principalAdeleUnits E).qms haar).prod V.quotMeasure) (fun f h ↦ ?_)
    (fun ⟨⟨_, ξ, rfl⟩, _, h⟩ ↦ (m _).1 ⟨congr(X.levi ($(by ext : 2; simp), _) ∈ _).mp (X.levi_mem_Γ
    (.scalar _ ξ⁻¹) h), ξ⁻¹, by exact levi_mul_kAdelic ..⟩) (m · |>.2 · |>.elim fun ⟨M, e⟩ ⟨ξ, h⟩ ↦
    (X.exists_eq_radicalElt_mul_levi h).elim fun c ⟨b, t, p, o, u, v⟩ ↦ ⟨(⟨_, ξ, rfl⟩,
    ⟨p, V.mem_Γ_iff_range.2 (mem_ratMatrices.1 ⟨V.J⁻¹ * X.iᴴ * V'.J * M.1.1 * X.i, by simp [← e,
    iCoord, v, iAdelic, mat_ratEmbed, V'.map_J, map_J_inv, Space.ratMap]⟩)⟩⁻¹), by
    simp [← Prod.inv_mk, (ext u : t = .scalar _ (ξ.map _)), o]; apply ρ⟩) ⟨_, κ.preimage_val h.2,
    fun ⟨_, _, rfl⟩ ↦ (K ..).elim fun _ ⟨_, a, b⟩ ↦ ⟨⟨_, ρ ..⟩,
    (m (radicalElt ..)).1 ⟨a, 1, by simp⟩, b⟩⟩)
  · simp [ideleAbs_eq_one_of_mem_unitary (x := p.2.toUnitary.1.det) p.2.det.2, pow_succ',
      prod_smul_left, prod_smul_right, mul_assoc, e.measurableEmbedding.lintegral_map]; rfl
  · rw [lintegral_prod, ← lintegral_orbitMeasure_lintegral (ν := @count (principalAdeleUnits E) _),
      lintegral_prod]
    congr!; simp (disch := fun_prop) [↓lintegral_count, lintegral_tsum,
      ← lintegral_orbitMeasure_lintegral (ν := @count V.Γ _)]; rfl; repeat fun_prop

private def compactLineSum (V' : Space E r' t') (f : 𝒮 (W'.hom V')) (g : G E s')
    (y : Submodule E (r' → E)) (h : G E t') : ℂ :=
  ∑' x : (fun x : r' → E ↦ E ∙ x) ⁻¹' {y},
    constTermAt A (replicateCol Unit x.val) (pairWeil W' V' a b (g, h) f)

private lemma compact_line_eval (f : 𝒮 (W'.hom V')) (g : G E s') (h : G E t') :
    compactLineSum A a b V' f g (E ∙ X.k.col ()) h =
      ∑' ξ : Eˣ, θ (W.hom V) (lineTerm A X true (toAdele ξ.val) (pairWeil W' V' a b (g, h) f)) := by
  have h_ne : X.k.col () ≠ 0 := fun h_zero ↦ by
    simpa [show X.k = 0 from Matrix.ext fun i _ ↦ congrFun h_zero i] using X.gram_lk
  have h_span (x : r' → E) : (∃ ξ : Eˣ, ξ • X.k.col () = x) ↔ (E ∙ x) = (E ∙ X.k.col ()) := by
    rw [eq_comm, span_singleton_eq_span_singleton]
  let spanning : Eˣ ≃ (fun x : r' → E ↦ E ∙ x) ⁻¹' {E ∙ X.k.col ()} :=
    (ofInjective _ ((smul_left_injective E h_ne).comp val_injective)).trans
      (subtypeEquivRight h_span)
  rw [compactLineSum, ← spanning.tsum_eq]
  exact tsum_congr fun ξ ↦ constTermAt_smul_k A X ξ.ne_zero

private lemma compact_line_smul (V' : Space E r' t') (f : 𝒮 (W'.hom V')) (g : G E s')
    (γ : U V'.J) (y : Submodule E (r' → E)) (h : G E t') :
    compactLineSum A a b V' f g (γ • y) (V'.ratEmbed γ * h) = compactLineSum A a b V' f g y h := by
  have h_span (x : r' → E) : (E ∙ x) = y ↔ (E ∙ γ • x) = γ • y := by
    rw [← smul_left_cancel_iff γ]
    simp [Subgroup.smul_def, Units.smul_def, smul_span]
  let σ : (fun x : r' → E ↦ E ∙ x) ⁻¹' {y} ≃ (fun x : r' → E ↦ E ∙ x) ⁻¹' {γ • y} :=
    (toPerm γ).subtypeEquiv h_span
  rw [compactLineSum, compactLineSum, ← σ.tsum_eq]
  refine tsum_congr fun x ↦ ?_
  have h_col : replicateCol Unit (σ x).val = γ.val.val * replicateCol Unit x.val := rfl
  simp only [h_col, constTermAt_eq_integral A a b]
  congr with q
  simpa [Splitting.thetaTerm, rep_apply_apply] using
    A.thetaTerm_ratEmbed_mul V' a b f (lineRadical A q * g) γ (replicateCol Unit x.val) h

private lemma compact_line_measurable (V' : Space E r' t') (f : 𝒮 (W'.hom V')) (g : G E s')
    (y : Submodule E (r' → E)) : Measurable (compactLineSum A a b V' f g y) := by
  unfold compactLineSum
  refine .tsum fun x ↦ ?_
  simp only [constTermAt_eq_integral A a b]
  refine StronglyMeasurable.measurable (.integral_prod_left (Continuous.stronglyMeasurable ?_))
  fun_prop [Splitting.thetaTerm]

private lemma compact_line_action (f : 𝒮 (W'.hom V')) (ξ : 𝔸 E) (x : Matrix r Unit (𝔸 E))
    (y : Matrix Unit Unit (𝔸 E)) :
    lineTerm A X true ξ (pairWeil W' V' a b (1, X.radicalElt x y) f) =
      lineTerm A X true ξ f := by
  have h_char (c : AutChar E) : c / upsilonU1 * upsilonU1 ^ Fintype.card Unit = c := by simp
  have h_source (z : Matrix r' Unit (𝔸 E)) :
      A.sourceTerm V' z (pairWeil W' V' a b (1, X.radicalElt x y) f) =
        pairWeil W V' (a / upsilonU1) b (1, X.radicalElt x y)
          (A.sourceTerm V' ((X.radicalElt x y)⁻¹.mat * z) f) := by
    have h_levi := A.sourceTerm_levi V' (a / upsilonU1) b 1 1 (X.radicalElt x y) z f
    rw [h_char, Prod.mk_one_one, map_one] at h_levi
    simpa using h_levi
  have h_frame : X.ActsOnFrame (X.radicalElt x y) 1 := X.radicalElt_mul_kAdelic x y
  have h_block : X.iCoord * ((X.radicalElt x y).mat * X.iAdelic) = (1 : G E t).mat := by
    simp [radicalElt_mul_iAdelic, Matrix.mul_add, ← Matrix.mul_assoc]
  have h_zero (a' : AutChar E) (f' : 𝒮 (W.hom V')) :
      (X.homTarget W).zeroTerm (pairWeil W V' a' b (1, X.radicalElt x y) f') =
        (X.homTarget W).zeroTerm f' := by
    have h_law := X.homTarget_zeroTerm_pairWeil W a' (b / upsilonU1) (X.radicalElt x y) 1 1
      h_frame h_block 1 f'
    rw [h_char] at h_law
    simpa [Prod.mk_one_one] using h_law
  simp [lineTerm, h_source, h_zero]

private lemma compact_line_radical {n n' r r' : Type} [Fintype n] [Fintype n']
    [Fintype r] [Fintype r'] {s s' t t'} {W : Space E n s} {W' : Space E n' s'}
    {V : Space E r t} {V' : Space E r' t'} (A : W'.Splitting W Unit)
    (X : V'.Splitting V Unit) (a b : AutChar E) (f : 𝒮 (W'.hom V')) (g : G E s') :
    let η (p : Matrix r Unit (𝔸 E) × selfAdjoint (Matrix Unit Unit (𝔸 E))) := X.radicalElt p.1 p.2.1
    let Φ := compactLineSum A a b V' f g (E ∙ X.k.col ())
    ∀ n ∈ Set.range η, ∀ h, Φ (n * h) = Φ h := by
  intro η Φ n e h
  obtain ⟨⟨x, y⟩, rfl⟩ := e
  have hrep : pairWeil W' V' a b (g, X.radicalElt x y.1 * h) f =
      pairWeil W' V' a b (1, X.radicalElt x y.1) (pairWeil W' V' a b (g,h) f) := by
    simpa only [Prod.mk_mul_mk, one_mul] using
      (rep_apply_apply (pairWeil W' V' a b) (1, X.radicalElt x y.1) (g,h) f).symm
  have hterm (ξ : Eˣ) := compact_line_action A X a b
    (pairWeil W' V' a b (g,h) f) (toAdele ξ.val) x y.1
  simp only [Φ, η, compact_line_eval, hrep, hterm]

private lemma compact_line_support (f : 𝒮 (W'.hom V')) (g : G E s') {h : G E t'}
    (o : constTermAt A 0 (pairWeil W' V' a b (g, h) f) = 0) {y : Submodule E (r' → E)}
    (hy : compactLineSum A a b V' f g y h ≠ 0) : (E ∙ X.k.col ()) ∈ orbit (U V'.J) y := by
  obtain ⟨⟨x, rfl⟩, hx⟩ : ∃ x : (fun x : r' → E ↦ E ∙ x) ⁻¹' {y},
      constTermAt A (replicateCol Unit x.val) (pairWeil W' V' a b (g, h) f) ≠ 0 :=
    not_forall.1 fun h_all ↦ hy (by simp only [compactLineSum, h_all, tsum_zero])
  have hx_ne : x ≠ 0 := fun hx_zero ↦ hx (by simpa [hx_zero] using o)
  have hx_iso : (replicateCol Unit x)ᴴ * V'.J * replicateCol Unit x = 0 :=
    by_contra fun h_ne ↦ hx (ite_eq_right h_ne)
  obtain ⟨γ, hγ⟩ : ∃ γ : U V'.J, γ.val.val * replicateCol Unit x = X.k :=
    V'.witt (.of_ne_zero hx_ne) ⟨_, X.gram_lk⟩ (by rw [hx_iso, X.gram_kk])
  have h_col : γ • x = X.k.col () := congrArg (fun M ↦ M.col ()) hγ
  exact ⟨γ, by simp [← h_col, Subgroup.smul_def, Units.smul_def, smul_span]⟩

/-- Unfolding: for some real c ≠ 0, if the term x = 0 vanishes, ∫_{[U(V′)]} Σ_x `constTermAt`
x (ω(g,h)f) dh is c times the integral of |t|^(rk V+1) Σ_{ξ∈E^×} θ(`lineTerm`) over
ideles mod E^×, [U(V)] and the maximal compact subgroup, when this integrand is integrable.

Known result: Tower property: constant term of a theta lift along an isotropic line. -/
lemma exists_unfold_constant_term : ∃ c ≠ (0 : ℝ), ∀ a b f g, let F h := pairWeil _ V' a b (g, h) f
  let T β ξ (p : _ × maxCompact E t') := θ _ (lineTerm A X β ξ (F (lineLevi X p.1 * p.2)))
  let Θ p := (ideleAbs p.1.1 ^ (Fintype.card r + 1) : ℝ) * ∑' ξ : Eˣ, T true ↑ξ p
  let ν := (((principalAdeleUnits E).qms haar).prod V.quotMeasure).prod haar
  (∀ h, constTermAt A 0 (F h) = 0) → Integrable Θ ν →
    ∫ h, ∑' x, constTermAt A (replicateCol _ x) (F h) ∂V'.quotMeasure = c * integral ν Θ := by
  have := Surjective.countable (inferInstance : IsNoetherian E (r' → E)).1
  let η (p : Matrix r Unit (𝔸 E) × selfAdjoint (Matrix Unit Unit (𝔸 E))) := X.radicalElt p.1 p.2.1
  refine (compact_line_iwasawa X).imp fun c ↦ .imp_right fun H a b f g o i ↦ ?_
  let k := compactLineSum A a b V' f g
  have ek : k (E ∙ X.k.col ()) = _ := funext (compact_line_eval A X a b f g)
  have hk := compact_line_smul A a b V' f g
  have km := compact_line_measurable A a b V' f g
  let lines : Set (Submodule E (r' → E)) := {y | (E ∙ X.k.col ()) ∈ orbit (U V'.J) y}
  obtain ⟨hfix, hsum⟩ := integral_tsum_orbit (D := lines) (Γ := V'.Γ) (μ := volume)
    (y := E ∙ X.k.col ()) V'.ratEmbed_injective rfl km hk rfl (fun _ ↦ .rfl)
  obtain ⟨p, q⟩ := H _ (km _) (compact_line_radical A X a b f g) hfix (by simp only [compact_line_eval]; exact i)
  have h_supp h : support (fun y ↦ k y h) ⊆ lines :=
    fun _ hy ↦ compact_line_support A X a b f g (o h) hy
  refine Eq.trans ?_ ((hsum (.inr p)).2.1.trans ?_)
  congr with h
  rw [tsum_subtype_eq_of_support_subset (h_supp h)]
  exact ((hasSum_constTermAt A a b).summable.hasSum.tsum_fiberwise _).tsum_eq.symm
  simpa only [compact_line_eval] using q

-- Adapted from grh-compact for this module tree. See THIRD_PARTY.md and third_party/grh-compact/NOTICE.
