import ResearchSupport.GRHSource.New.RealPlace.BesselOrthonormal

/-! Part of: Real-place Bessel integrals: band limits, energy and open-cell bound (see
New.Filling.FillingData).

This file: Lower bound for Haar integral via open-cell double coset chart, explicit constant.
Unfolding bound over the Bessel unipotent group when frame entries stay bounded. Schur's bound read
at one section point, via Sobolev chain in derivative words. -/

attribute [-instance] MeasurableSingletonClass.toDiscreteMeasurableSpace

open MeasureTheory Measure Shape ENNReal Matrix.Norms.L2Operator Subgroup

set_option synthInstance.maxSize 999

/-- Let f ≥ 0 be measurable on G₁ and g = `gramDiscReal`, Ω = `Shape.openCell`, c_G =
`Shape.openCellConst`. If L ≤ ∫_Ω c_G g(Z)^{|κ|−1}
∫_H∫_{𝖴⁰}∫_{𝖴⁰} f(u k γ_Z (v h)⁻¹) du dv dh dZ for every k in H, then L ≤ ∫_{G₁} f. -/
lemma le_lintegral_of_gramSection {𝔰 : Shape} {f L} (hf : Measurable f) (h : ∀ k,
  L ≤ ∫⁻ Z in openCell, .ofReal (𝔰.openCellConst * gramDiscReal Z ^ (𝔰.k - 1)) * ∫⁻ h, ∫⁻ v, ∫⁻ u,
  f (u.1 * (embedH k * (gramSection Z * (v.1 * embedH h)⁻¹))) ∂besselHaar₀ ∂𝔰.besselHaar₀) :
  L ≤ ∫⁻ γ, f γ := have ⟨e, he, h_jac⟩ := @openCellChart_jacobian 𝔰
  (Haar.lintegral_chart_rotate_le e he
  (isOpen_openCell.measurableSet.prod .univ) (@openCellChart_injOn 𝔰) h_jac).exists.elim fun t e ↦
    by
  grw [← lintegral_mul_left_eq_self f (circleScalar t)⁻¹, ← e, ← one_mul L,
    ← (by simpa [cayleyDenom] using (lintegral_cayleyDensity_skewColumnEquiv 𝔰.k₀ 0 one_pos) :),
    ← lintegral_mul_const, h (cayleyChart 1 (skewColumnEquiv _ (‹_›, 0)))]
  simp (disch := first | finiteness | with_unfolding_all fun_prop) [volume_eq_prod _ (_ × _),
    openCellChart, ← prod_restrict, lintegral_prod, @lintegral_prod_symm 𝔰.UnipotentParams,
    lintegral_eq_cayleyChart, besselHaar₀, volU,
    lintegral_map, ← lintegral_const_mul, ← mul_assoc, ← ofReal_mul, ← ofReal_mul', openCellConst]
  rw [lintegral_lintegral_swap]; gcongr; simp [field]; repeat fun_prop

/-- Let w, φ ≥ 0 be measurable on G₁, w left `besselS`-invariant, ∫_{𝖴⁰} φ(uy)du ≤ K for all y,
and the frame matrix of s ∈ 𝖴 have entries ≤ R (R ≥ 1) whenever φ(y), φ(sy) ≠ 0. Then ∫φw ≤
K(2R)^{2(ϱ+1)²}∫_{𝖴∖G₁}w. -/
lemma lintegral_mul_le_of_frameMatrix_le {𝔰 : Shape} {w φ : 𝔰.G₁ → _} {K R} (hw : Measurable w)
  (hφ : Measurable φ) (hwU : besselS.FixesLeft w) (h : ∀ y, ∫⁻ u, φ (u * y) ∂𝔰.besselHaar₀ ≤
  K) (hR : ∀ y, φ y ≠ 0 → ∀ s ∈ besselU, φ (s * y) ≠ 0 → ∀ a b, ‖frameMatrix s a b‖ ≤ R) (h1 : 1 ≤
  R) : ∫⁻ y, φ y * w y ≤ K * .ofReal ((2 * R) ^ (2 * 𝔰.n ^ 2)) * ∫⁻ y, w y ∂besselQuotMeasure := by
  grw [← lintegral_orbitMeasure_lintegral (ν := 𝔰.besselHaar), ← lintegral_const_mul]; gcongr with y
  simp [Subgroup.smul_def, hwU]
  by_cases! e : ∀ u : besselU, φ (u.1 * y) = 0; simp [e]
  rw [lintegral_mul_const, ← lintegral_mul_right_eq_self _ e.choose, Shape.besselHaar,
    lintegral_map, lintegral_prod, ← setLIntegral_eq_of_support_subset
    (s := .pi ⊤ fun _ ↦ Metric.closedBall 0 R) fun x c p _ ↦ (not_forall.1
    (c ∘ lintegral_eq_zero_of_ae_eq_zero ∘ .of_forall)).elim fun u _ ↦ ?_]
  simp [mul_assoc]; grw [h, setLIntegral_const, mul_assoc]; gcongr; simp (disch := finiteness)
    [volume_pi, pow_mul, ← ENNReal.toReal_le_toReal]
  grw [Real.pi_le_four, Fintype.card_subtype_le]; simp [sq]; grind; bound
  simpa [frameMatrix_mul, liftUnitri_mem_besselU, mem_besselU0_iff.1, unitriMatrix, p.2] using
    hR _ e.choose_spec _ (mul_mem u.2.1 (liftUnitri_mem_besselU x)) (by simp_all [mul_assoc]) p.1.1
    p.1.2; repeat fun_prop

open Complex ComplexOrder Fintype Matrix Metric Real Set Norms.L2Operator

private lemma compact_convolution_deriv {𝔰 : Shape} {I} [Fintype I] {P : ℝ} (hP : 0 < P)
    (U A W : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (f : ℂ)
    (V : 𝔰.BesselIndex → 𝔰.BesselIndex → EuclideanSpace ℂ I) :
    f • (∑ a, ∑ b, (U * A * W) a b • V a b) =
      ∑ l : (𝔰.BesselIndex × 𝔰.BesselIndex) × 𝔰.BesselIndex × 𝔰.BesselIndex,
        (P ^ 40 • A) l.2.2 l.2.1 •
          ((f * (U l.1.1 l.2.2 * W l.2.1 l.1.2 / P ^ 40)) • V l.1.1 l.1.2) := by
  have Y_apply (a b : 𝔰.BesselIndex) :
      f * (U * A * W) a b = ∑ c, ∑ d,
        (P ^ 40 • A) d c * (f * (U a d * W c b / P ^ 40)) := by
    simp only [Matrix.mul_apply, Finset.sum_mul,
      Finset.mul_sum, Matrix.smul_apply, Complex.real_smul, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    field
  simp only [sum_prod_type, Finset.smul_sum, smul_smul, Y_apply, Finset.sum_smul]

private lemma compact_deriv_word {𝔰 : Shape} {I : Type} [Fintype I] {P : ℝ} (hP : 0 < P)
    {rep : U (1 : Matrix 𝔰.κ _ ℂ) →* unitaryGroup I ℂ}
    (V : List (𝔰.BesselIndex × 𝔰.BesselIndex) → C(𝔰.G₁, EuclideanSpace ℂ I))
    (hW : ∀ w, IsBesselFunction rep (V w))
    (hd : ∀ w (γ : ℝ → 𝔰.G₁) (X : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) t,
      HasDerivAt (γ · |>.1.1) (γ t * X) t →
      HasDerivAt (V w ∘ γ) (∑ a, ∑ b, X a b • V ((a,b) :: w) (γ t)) t)
    (ψ : List ((𝔰.BesselIndex × 𝔰.BesselIndex) × 𝔰.BesselIndex × 𝔰.BesselIndex) → 𝔰.G₁ → ℂ)
    (ψ_cons : ∀ a b c d i y, ψ (((a,b),c,d) :: i) y =
      ψ i y * (y⁻¹.1 a d * y.1 c b / P ^ 40))
    (mψ : ∀ i, Measurable (ψ i)) (iψ : ∀ i, Integrable (ψ i))
    (i : List ((𝔰.BesselIndex × 𝔰.BesselIndex) × 𝔰.BesselIndex × 𝔰.BesselIndex))
    (g : ℝ → 𝔰.G₁) (A : ℝ → Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)
    {t₀ : ℝ} {U : Set ℝ} (hU : U ∈ nhds t₀)
    (hA' : ∀ {t}, t ∈ U → HasDerivAt (g · |>.1.1) (g t * A t) t)
    (hA : ∀ {t}, t ∈ U → ‖P ^ 40 • A t‖ ≤ P ^ 112) :
    ∃ c, HasDerivAt (fun t ↦ ∫ y, ψ i y • V (i.map Prod.fst) (g t * y)) c t₀ ∧
      ‖c‖ ≤ ∑ l, P ^ 112 * ‖∫ y, ψ (l :: i) y • V ((l :: i).map Prod.fst) (g t₀ * y)‖ := by
  let T i g y := ψ i y • V (i.map (·.1)) (g * y)
  have s i j := (hW j).integrable_smul (iψ i)
  refine ⟨_, (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun t y ↦ ∑ l, (P ^ 40 •
    A t) l.2.2 l.2.1 • T (l :: i) (g t) y) hU (.of_forall (by fun_prop)) ?_ ?_
    (.of_forall fun y t ↦ (by grw [norm_sum_le, norm_smul_le, norm_apply_le_l2_opNorm,
      hA ·, norm_smul_le, (hW _).bounded.choose_spec])) ?_
    (.of_forall fun y t q ↦ .congr_deriv (.fun_const_smul _ (hd _ (g · * y) (y⁻¹ * A t * y) _
    (by simpa [mul_assoc] using (hA' q).mul_const _))) ?_)).2, by
    grw [integral_finsetSum, norm_sum_le, congr(‖$(integral_smul ..)‖).le,
      norm_smul_le, norm_apply_le_l2_opNorm, hA (mem_of_mem_nhds hU)]; fun_prop⟩ <;> try fun_prop
  simpa only [T, List.map_cons, ψ_cons] using
    compact_convolution_deriv (𝔰 := 𝔰) hP y⁻¹.1.1 (A t) y.1.1 (ψ i y)
      (fun a b ↦ V ((a, b) :: i.map Prod.fst) (g t * y))

private lemma compact_section_deriv {𝔰 : Shape} {J : Type} [Fintype J] {P : ℝ} {Z : 𝔰.FrameMat}
    (hP : 8 * 𝔰.r ≤ P) (h8 : 8 ≤ P)
    (B : ∀ {y}, y ∈ ball Z (P ^ 6)⁻¹ → IsBoundedInCell y P)
    (e : (J → ℝ) ≃L[ℝ] 𝔰.FrameMat)
    (he' : ∀ x, ‖e x‖ ≤ (card (Fin (𝔰.ϱ + 1)) : ℝ) * card (Fin (𝔰.ϱ + 1)) * (‖x‖ + ‖x‖))
    (x : J → ℝ) (j : J) (v : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (u : 𝔰.G₁) (h : ‖u.1.1‖ ≤ P ^ 20)
    {t : ℝ} (q : Z + e (Function.update x j t) ∈ ball Z ((P ^ 6)⁻¹ / 2)) :
    let g s := gramSection (Z + e (Function.update x j s)) * (embedH v⁻¹ * u⁻¹)
    ∃ A : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ, HasDerivAt (g · |>.1.1) (g t * A) t ∧
      ‖P ^ 40 • A‖ ≤ P ^ 112 := by
  have h1 : 1 ≤ P := by linarith
  have hp : 0 < P := by linarith
  have heq : |P| = P := abs_of_pos hp
  have o := (B (ball_half_subset _ q (mem_ball_self (by positivity)))).1
  have ⟨a, b⟩ := norm_sectionMatrix_le o (by positivity) h8 fun _ k ↦
    B (ball_half_subset _ q k)
  refine ⟨_, ((((gramSection_eventuallyEq o).hasFDerivAt_iff.2
    (differentiableAt_sectionMatrix o).hasFDerivAt
    ).comp_hasDerivAt _ ((e.hasFDerivAt.comp_hasDerivAt _ (hasDerivAt_update ..)).const_add Z)
    ).mul_const _).congr_deriv (by rw [Units.mul_inv_cancel_left]), ?_⟩
  simp [mul_comm] at hP
  grw [norm_smul, norm_mul_le, ← Subgroup.coe_inv, U.norm_inv, Subgroup.coe_mul, Units.val_mul,
    norm_mul_le, norm_mul_le, norm_embedH_mul, U.norm_inv, h, h, coe_gramSection,
    (fderiv ..).le_opNorm, e.coe_coe, he', a, b] <;> simp [Pi.norm_single, *, field]; nlinarith

private lemma compact_cell_bound {𝔰 : Shape} {J : Type} [Fintype J] {P c : ℝ} (h1 : 1 ≤ P)
    (hc : 0 < c) {Q : Set 𝔰.FrameMat} (hQ : MeasurableSet Q)
    (B : ∀ {y}, y ∈ Q → c ≤ gramDiscReal y ∧ IsBoundedInCell y P)
    {g : (J → ℝ) → 𝔰.FrameMat} (he : MeasurePreserving g)
    (hx : ∀ {x}, x ∈ Icc 0 (fun _ ↦ (P ^ 8)⁻¹) → g x ∈ Q)
    {w : 𝔰.G₁ → ENNReal} (hw : Measurable w) (hwU : besselS.FixesLeft w) (hfin : ∀ x, w x ≠ ∞) :
    ∫⁻ x in Icc 0 (fun _ ↦ (P ^ 8)⁻¹), ENNReal.ofReal (𝔰.openCellConst * c ^ (𝔰.k - 1)) *
      ∫⁻ ω, w (gramSection (g x) * ((embedH ω.1)⁻¹ * ω.2.1⁻¹)) ∂volume.prod 𝔰.besselHaar₀ ≤
    1 * .ofReal ((2 * P ^ 2) ^ (2 * 𝔰.n ^ 2)) * ∫⁻ y, w y ∂besselQuotMeasure := by
  choose bg o bi bn _ using fun {y} (h : y ∈ Q) ↦ B h
  have ⟨χ, mχ, v⟩ := (@isUnimodularHaar_besselHaar₀ 𝔰).out
  simp [Subgroup.smul_def] at v
  have m := mχ.indicator (s := realFrameGram ⁻¹' Q) (hQ.preimage (by fun_prop [frameGram]))
  exact .trans (le_lintegral_of_gramSection (by fun_prop) fun _ ↦
    .trans_eq (.trans (setLIntegral_mono' (by simp) fun x h ↦ by grw [bg (hx h),
    lintegral_prod_le] <;> simp [𝔰.openCellConst_pos.le, indicator, mem_sup_left, mem_sup_right,
    realFrameGram_gramSection, realFrameGram_mul_invariant, lintegral_mul_const', hx h,
    ← mul_assoc (gramSection _), *, hwU, fun u : besselU0 ↦ mem_inf.1 u.2])
    (lintegral_mono_set (fun x h ↦ o (hx h))))
    (he.setLIntegral_comp_preimage isOpen_openCell.measurableSet (by fun_prop)))
    (lintegral_mul_le_of_frameMatrix_le hw m hwU (by grw [indicator_le_self .., v ·])
    (by simp_intro y i s j k ..; simpa [sq, realFrameGram_eq_frameMatrix_mul y j,
    (o k.1).1] using (norm_apply_le_l2_opNorm ..).trans (norm_mul_le_of_le (bn i.1) (bi k.1)))
    (one_le_pow₀ h1))

private lemma compact_sobolev_cost {P N : ℝ} (h8 : 8 ≤ P) (hN : 0 ≤ N) (hN' : N ≤ P ^ 4)
    (n : ℕ) (D J : ENNReal) :
    ENNReal.ofReal ((2 / (P ^ 8)⁻¹ * (1 + (N * P ^ 112) ^ 2)) ^ (2 * n ^ 2)) *
      (1 * ENNReal.ofReal ((2 * P ^ 2) ^ (2 * n ^ 2)) *
        (ENNReal.ofReal (P ^ (2 * (2 * n ^ 2))) * D * J)) ≤
      ENNReal.ofReal (P ^ (2000 * n ^ 2)) * D * J := by
  have one_le : 1 ≤ P := by linarith
  have hp : 0 < P := by linarith
  have cost : 2 / (P ^ 8)⁻¹ * (1 + (N * P ^ 112) ^ 2) * (2 * P ^ 2) ≤ P ^ 243 := by
    calc
      _ = 4 * P ^ 10 * (1 + (N * P ^ 112) ^ 2) := by field
      _ ≤ 4 * P ^ 10 * (P ^ 232 + (P ^ 4 * P ^ 112) ^ 2) := by
        gcongr
        exact one_le_pow₀ one_le
      _ = 8 * P ^ 242 := by ring
      _ ≤ P ^ 243 := by grw [h8, ← pow_succ']
  simp only [one_mul, ← mul_assoc]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
  grw [cost, ← pow_mul, ← pow_add,
    show 243 * (2 * n ^ 2) + 2 * 2 * n ^ 2 ≤ 2000 * n ^ 2 by lia]

/-- Let F satisfy `HasSchurBound` with constants P ≥ 8r, D; let 𝗀 ≥ c > 0 and `IsBoundedInCell`
(bound P) hold within P⁻⁶ of Z; let φ be measurable, integrable, zero where ‖y‖ > P²⁰. Then
c_G c^{k−1} ∬ ‖∫ φ(y)F(γ_Z(uh)⁻¹y) dy‖² dh du ≤ P^{2000(ϱ+1)²} D ∫|φ|², over h ∈ U(κ), u ∈
𝖴⁰, ‖u‖ ≤ P²⁰. -/
lemma lintegral_gramSection_integral_le {𝔰 : Shape} {I} [Fintype I] {P c : ℝ} {D rep F}
  {Z : 𝔰.FrameMat} (hP : 8 * 𝔰.r ≤ P) (hV : HasSchurBound (I := I) F rep P D) (hc : 0 < c) (B : ∀
    {y}, y ∈ ball Z (P ^ 6)⁻¹ → c
  ≤ gramDiscReal y ∧ IsBoundedInCell y P) {φ : _ → ℂ} (hφ : Measurable φ) (hi : Integrable φ) (hφ' :
  ∀ y, φ y ≠ 0 → ‖y.1.1‖ ≤ P ^ 20) : ∫⁻ ω in {ω | ‖ω.2.1.1.1‖ ≤ P ^ 20}, ‖∫ y, φ y • F (gramSection
  Z * (ω.2.1 * embedH ω.1)⁻¹ * y)‖ₑ ^ 2 ∂ENNReal.ofReal (𝔰.openCellConst * c ^ (𝔰.k - 1)) •
  volume.prod 𝔰.besselHaar₀ ≤ .ofReal (P ^ (2000 * 𝔰.n ^ 2)) * D * ∫⁻ y, ‖φ y‖ₑ ^ 2 := by
  simp [mul_comm] at hP; have ⟨h1, h8, _⟩ : 1 ≤ P ∧ 8 ≤ P ∧ |P| = P := by grind
  let e :=
    (basisOneI.smulTower (A := 𝔰.FrameMat) (stdBasis ..)).equivFun.symm.toContinuousLinearEquiv
  obtain ⟨he, he'⟩ : MeasurePreserving (Z + e ·) ∧ ∀ x, ‖e x‖ ≤ _ * (‖x‖ + ‖x‖) := by
    use (HasGaussianIntegral.measurePreserving e.1 ?_).add_left .., fun _ ↦ l2_opNorm_le_of_apply ?_
      <;> simp [e, ite_and, sum_prod_type, stdBasis_eq_single, Matrix.sum_apply, norm_le_pi_norm,
      ← sq, -norm_eq_abs, RCLike.norm_sq_eq_def, norm_add_le_of_le, single_apply]
  choose bg o bi bn _ using fun {y} h ↦ B (ball_half_subset y h (mem_ball_self (by bound)))
  set Q := ball Z _
  have hx {x} (h : x ∈ Icc 0 fun _ ↦ (P ^ 8)⁻¹) : Z + e x ∈ Q := by
    grw [add_mem_ball_iff_norm, he', ← dist_zero_right, dist_le_of_mem_pi_Icc h (by grind)]
    simp [*, field]; nlinarith
  let ψ := List.foldr (fun ((a, b), c, d) ψ y ↦ ψ y * (y⁻¹.1 a d * y.1 c b / P ^ 40)) φ
  choose mψ hψ using (List.rec (by tauto) fun _ _ ⟨h, k⟩ ↦ ⟨h.mul (by fun_prop), fun y ↦
    (norm_mul_le_of_le (k y) le_rfl).trans ((em' (φ y = 0)).elim (by grw [norm_div, norm_mul,
    norm_apply_le_l2_opNorm, norm_apply_le_l2_opNorm, U.norm_inv, hφ' _ ·]; simp [*, field])
    (by simp [·]))⟩ : ∀ i, Measurable (ψ i) ∧ ∀ y, ‖ψ i y‖ ≤ ‖φ y‖)
  have iψ i := hi.mono (by fun_prop) (.of_forall (hψ i)); choose V v hW hd hs using hV
  let T i g y := ψ i y • V (i.map (·.1)) (g * y)
  refine' (lintegral_congr (by simp [T, ψ, v])).trans_le ((sobolev_chain (fun i x (a, b) ↦
    ∫ y, T i (gramSection (Z + e x) * (embedH a⁻¹ * b.1⁻¹)) y) (by fun_prop) _ _
    (ae_restrict_of_forall_mem (by simp; fun_prop) fun ω h i j x _ k ↦ _) fun i hi ↦ _).trans _)
  rotate_left 5
  · let p t := Z + e (Function.update x j t)
    let g t := gramSection (p t) * (embedH ω.1⁻¹ * ω.2.1⁻¹)
    choose! A hA' hA using fun {t} (q : p t ∈ Q) ↦
      compact_section_deriv (𝔰 := 𝔰) (P := P) (Z := Z) (by simpa [mul_comm] using hP) h8
        (fun m ↦ (B m).2) e he' x j ω.1 ω.2.1 h.out q
    exact compact_deriv_word (𝔰 := 𝔰) (P := P) (by positivity) V hW hd ψ
      (fun _ _ _ _ _ _ ↦ rfl) mψ iψ i g (@A)
      ((isOpen_ball.preimage (f := p) (by fun_prop)).mem_nhds (hx k)) hA' hA
  · simp [← sq, Subgroup.smul_def] at hi ⊢; grw [setLIntegral_le_lintegral (μ := volume.prod 𝔰.besselHaar₀) _]
    exact (compact_cell_bound (𝔰 := 𝔰) h1 hc (Q := Q) measurableSet_ball
      (fun h ↦ B (ball_half_subset _ h (mem_ball_self (by bound)))) he (fun h ↦ hx h)
      (w := (‖∫ y, T i · y‖ₑ ^ 2)) (by fun_prop)
      (by simp +contextual [T, (hW _).enorm_integral_besselS_mul]) (by simp)).trans
      (by grw [hs .., i.length_map, hi, enorm_le_iff_norm_le.2 (hψ ..)] <;> simp [*])
  have hr : (𝔰.r : ℝ) ≤ P := by
    have hm : 8 * (𝔰.r : ℝ) ≤ P := by simpa [mul_comm] using hP
    linarith
  have count : (card ((𝔰.BesselIndex × 𝔰.BesselIndex) × 𝔰.BesselIndex × 𝔰.BesselIndex) : ℝ) ≤
      P ^ 4 := by
    simp only [Fintype.card_prod, Nat.cast_mul]
    calc _ = (𝔰.r : ℝ) ^ 4 := by unfold Shape.r; ring
         _ ≤ _ := by gcongr
  simpa only [Fintype.card_prod, Fintype.card_fin, ← sq, Shape.n] using
    (compact_sobolev_cost h8 (by positivity) count 𝔰.n D (∫⁻ y, ‖φ y‖ₑ ^ 2))
  all_goals bound

-- Adapted from grh-compact for this module tree. See THIRD_PARTY.md and third_party/grh-compact/NOTICE.
