import ResearchSupport.GRHSource.New.RealPlace.LevelGauge
import ResearchSupport.GRHSource.Lib.DiscreteSeries.Bruhat.ComplexFloorMeasure
import ResearchSupport.GRHSource.New.Filling.StableCells
import ResearchSupport.GRHSource.New.RealPlace.SobolevCell

/-! Part of: Tower method: pairings of kernels bounded floor by floor (see
New.RealPlace.LocalTheorem).

This file: Tower measure at C is Haar with constant bound; level and gauge at C. -/

set_option Elab.async false
set_option maxHeartbeats 1200000
open Fin Sum Complex ComplexOrder ENNReal EuclideanSpace Filling Fintype Level Matrix MeasureTheory
  Metric ProbabilityTheory Real Set Shape Size WithLp Fin.NatCast MeasureTheory.Measure
  Norms.L2Operator

/-- The numerical hypotheses at a real place: ρ = b^(6n+2) ≥ 8r with b ≥ 2, |κ| = s + 3n + 2 ≥
n⁷, s > 10⁹n³ and ϱ ≥ 10⁸. Here ϱ counts the hyperbolic planes of the `Shape`, n = ϱ + 1, κ
indexes the basis of the summand X₀ and r is the rank of the whole space. -/
structure RealPlaceSizes (𝔰 : Shape) ρ s (b : ℝ) where
  rho_eq : ρ = b ^ (6 * 𝔰.n + 2)
  eight_mul_r_le_rho : 8 * 𝔰.r ≤ ρ
  k_eq : 𝔰.k = s + 3 * 𝔰.n + 2
  mul_cube_lt_s : 10 ^ 9 * 𝔰.n ^ 3 < s
  pow_seven_le_k : 𝔰.n ^ 7 ≤ 𝔰.k
  ten_pow_le_varrho : 10 ^ 8 ≤ 𝔰.ϱ
  two_le_b : 2 ≤ b

variable {𝔰 ρ s b} (hF : RealPlaceSizes 𝔰 ρ s b) {L : ℝ}

/-- The level at ℂ: Haar probability measure on U(X₀), g = 1, the open Euclidean ball of radius
1/4, the box of elements of operator norm ≤ ρ, all positions. -/
@[simps toHyperbolicBasis θ measureH g 𝔅 boxSet
  positions] noncomputable def RealPlaceSizes.complexLevel :
  Level {i // i ≠ 𝔰.k₀} (𝔰.middleGram (1 : ℂ)) 0 := by
  refine ⟨complexBasis 𝔰, cellLaw 𝔰.ϱ ∗ₘ volume.map embedH, volume.map embedH, 1, toLp 2 ⁻¹'
    Metric.ball 0 4⁻¹, {x | ‖x.1.1‖ ≤ ρ}, .univ, ⟨ae_mem_mconv ?_ ?_, map_orbitPoint_cellLaw_top
    ?_⟩, ?_, ?_, ⟨isOpen_ball.preimage (by fun_prop), ?_, ((PiLp.antilipschitzWith_toLp 2
    _).isBounded_preimage isBounded_ball).isCompact_closure⟩, isCompact_U_norm_le _, .univ⟩ <;>
    simp +contextual (disch := with_unfolding_all first | fun_prop | exact measurableSet_floorGroup)
    [↓ae_map_iff, cellChart_mem, embedH_mem_floorGroup, prob_le_one, hF.k_eq]
  intro _ _ h; erw [(exists_toBesselH_eq h).choose_spec, ← map_dirac,
    ← map_mconv_monoidHom (toBesselH 𝔰 1), mconv_dirac, map_mul_right_eq_self]; fun_prop

/-- A chosen constant λ in [0, ∞] such that the measure 𝖬 of the level at ℂ is λ times the Haar
measure of G₁. -/
noncomputable def RealPlaceSizes.haarRatio :=
  (exists_eq_smul_haar volume hF.complexLevel.isMulRightInvariant_groupMeasure).choose

/-- For the level at ℂ, λ = `RealPlaceSizes.haarRatio` has 0 < λ < ∞, 𝖬 = λ·dy, ∫ f d(θ_n ∗ ⋯ ∗ θ₀)
= λ∫_{𝖴\G₁} f for measurable left 𝖴-invariant f ≥ 0, and λ·vol U(k)/vol U(r) ≤ 1, k = |κ|. -/
lemma RealPlaceSizes.haarRatio_spec : (hF.haarRatio ≠ 0 ∧ hF.haarRatio ≠ ∞) ∧
  hF.complexLevel.groupMeasure = hF.haarRatio • ℙ ∧ (∀ f, Measurable f → besselU.FixesLeft f → ∫⁻ g,
  f g ∂hF.complexLevel.upperMeasure 0 = hF.haarRatio * ∫⁻ g, f g ∂besselQuotMeasure) ∧ .ofReal
  (volU 𝔰.k / volU 𝔰.r) * hF.haarRatio ≤ 1 := by
  obtain ⟨s, e : _ = hF.haarRatio • _, _, g, _, eg, ig⟩ := isCompact_U_norm_le (J := 𝔰.J₁) 2,
    (exists_eq_smul_haar volume hF.complexLevel.isMulRightInvariant_groupMeasure).choose_spec,
    hF.k_eq, @exists_chart_ascConv_cellLaw 𝔰 𝔰.n
  have w l : l ≤ 𝔰.ϱ → descConv hF.complexLevel.floorMeasure 0 𝔰.n =
    ascConv cellLaw l ∗ₘ descConv hF.complexLevel.floorMeasure l (𝔰.ϱ - l + 1) ∗ₘ
    ascConv complexPlace.heisenbergMeasure l := l.rec (by simp [ascConv]) fun l ih h ↦ by
    rw [ih, descConv_floorMeasure_succ, ascConv, ascConv_heisenbergMeasure_succ]
    delta cellLaw cellChart cellDensity; simp [Place.weylLaw, mconv_assoc,
      ← pow_mul]; all_goals grind
  have n := by simpa [stackMeasure_zero_eq, ascConv, ascConv_heisenbergMeasure_eq_besselHaar] using
    e
  suffices _ from ⟨⟨(by simp [·, stackMeasure_ne_zero] at e), (by simp [·] at this)⟩, e,
    fun F f j ↦ by simpa using (identDistrib_orbitMeasure_of_unfold (.id _) (.comp ⟨measurable_mul,
    n⟩ (.comp (.prod ⟨by fun_prop, rfl⟩
    (.id _)) measurePreserving_swap)) f measurable_id (j _ ·.2)).lintegral_eq.symm, this⟩
  -- one test function is enough: the indicator f of a ball
  rw [← ENNReal.mul_le_mul_iff_left (measure_sublevel_ne_zero volume) s.measure_ne_top, one_mul,
    ← lintegral_indicator_one s.measurableSet, ← smul_eq_mul, mul_smul,
    ← lintegral_smul_measure, ← n, ← map_inv_eq_self besselHaar, descConv_succ, w _ le_rfl]
  set f := @indicator _ ℝ≥0∞ _ _ 1
  have : Measurable f := by measurability
  have j h k g : f (embedH h * (embedH k * g)⁻¹) = f g := by
    simp [f, indicator, ↓U.norm_inv, ↓norm_embedH_mul, -_root_.mul_inv_rev]
  refine le_lintegral_of_gramSection ‹_› fun k ↦ (lintegral_indicator_le ..).trans' ?_
  erw [← lintegral_bruhat_coords, lintegral_mconv_symm]
  simp [descConv, floorMeasure, ← mconv_assoc, ascConv_heisenbergMeasure_eq_besselHaar, besselHaar,
    ← ascConv.eq_2, ← lintegral_const_mul']
  simp (disch := with_unfolding_all fun_prop) only [ig, lintegral_mconv, lintegral_map]
  refine lintegral_le_const (.of_forall fun t ↦ lintegral_mono_ae
    ((ae_all_iff.2 (ae_eval_ne _ · 0)).mono fun c z ↦ ?_))
  by_cases! h : ‖c (last _)‖ ≤ 1; simp [cellDensity, prod_univ_castSucc, *]
  have D x h b := @(((measurePreserving_conj_bessel mem_besselU0_iff_apply
    besselS_le_normalizer_besselU0 (mem_besselS.2 ⟨_, liftUnitri_mem_besselU x, _, toBesselH_mem h,
    rfl⟩)).mul_left 𝔰.besselHaar₀ ⟨_,
    (besselS_le_normalizer_besselU0 (mem_unitriGroup_of_mem_besselU (liftUnitri_mem_besselU x)) _).1
    (unipotentOf_mem_besselU0 b)⟩).comp (measurePreserving_inv _)).lintegral_comp
  have e := by simpa using eg (.mk0 _ <| z ·)
  have Z γ (v : realFrameGram γ = realFrameGram (g c)) x y :
    realFrameGram ((liftUnitri x)⁻¹ * γ * liftUnitri y) = (unitriMatrix x)ᴴ * Matrix.diagonal
    c * unitriMatrix y := by simp [↓frameGram_inv_mul_mul, ↓frameGram_weylElem_mul,
    realFrameGram_cellChart, cellChart_mem, liftUnitri_mem_besselU, ← init_def, *]
  have B x y := congr($((frameDisc_frameGram_besselU_mul (liftUnitri_mem_besselU x)
    (liftUnitri_mem_besselU y) 1).trans (e ▸ frameDisc_weylElem_mul cellChart_mem 1)).re)
  simp only [Z, realFrameGram_cellChart h, RCLike.star_def, mul_conj'] at B; norm_cast at B
  have o x y := mem_openCell_iff.2 ((B x y).trans_gt (by simpa [-Units.coe_prod]))
  simp [lintegral_const_mul', ← mul_assoc, row, gramDiscReal, B, o]
  gcongr 1; clear * - h
  simp (disch := bound) [cellDensity, prod_univ_castSucc, ENNReal.ofReal_mul', openCellConst,
    pow_add, norm_prod, ← ofReal_norm, ENNReal.ofReal_pow (show 0 ≤ ∏ b : Fin 𝔰.ϱ, ‖c b.castSucc‖ by positivity),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ norm_nonneg _), Finset.prod_pow]; ring_nf; rfl
  erw [@lintegral_lintegral_swap (_ × _)]; gcongr with w
  repeat erw [lintegral_prod]
  gcongr with x; rw [lintegral_lintegral_swap, lintegral_prod]; gcongr 1 with y
  obtain ⟨q, p, b, r, e⟩ := exists_eq_mul_gramSection_mul (o x y) (Z (embedH w⁻¹ * g c * embedH t⁻¹)
    (by simp [realFrameGram_mul_invariant, Subgroup.mem_sup_right]) ..)
  rw [← D y (r * w⁻¹) b]; gcongr 1
  rw [← D x (p * k⁻¹) q]
  refine lintegral_mono fun u ↦ le_of_eq ?_
  have hj := j (r * w⁻¹) (p * k⁻¹)
    ((↑u : 𝔰.G₁) * embedH k * gramSection ((unitriMatrix x)ᴴ * Matrix.diagonal c *
      unitriMatrix y) * (embedH w)⁻¹ * (↑a)⁻¹)
  refine Eq.trans ?_ hj
  · simp [eq_inv_mul_of_mul_eq e] <;> group <;> rfl
  all_goals fun_prop (disch := exact isOpen_openCell.measurableSet)

instance :
  hF.complexLevel.groupMeasure.IsHaarMeasure := by simp [hF.haarRatio_spec, IsHaarMeasure.smul]

attribute [-instance] Finset.Subtype.fintype Finset.fintypeCoeSort

attribute [local simp ←] ofReal_coe_nnreal ENNReal.ofReal_mul ENNReal.ofReal_pow dotProduct_mulVec

attribute [local simp] star_mulVec MeasureTheory.volume_pi_closedBall Size.vecsOfSize inclMatrix
  pi_norm_le_iff_of_nonneg

private lemma compact_zero_columns {m ι : Type} [Fintype m] [Fintype ι] (C : Matrix m ι ℂ)
    (_ : card ι = s + 1 + 3 * 𝔰.n) (_ : C.rank ≤ 3 * 𝔰.n) :
    ∃ (Q : unitaryGroup ι ℂ) (D : Finset ι), D.card = s.succ ∧
      C * Q.1.submatrix id ((↑) : D → ι) = 0 := by
  have H := C.isHermitian_conjTranspose_mul_self; let Q := H.eigenvectorUnitary
  have h_rank : C.rank = card {i : ι // H.eigenvalues i ≠ 0} := by
    rw [← H.rank_eq_card_non_zero_eigs, rank_conjTranspose_mul_self]
  obtain ⟨D, hD, d⟩ : ∃ D ⊆ ({i | H.eigenvalues i = 0} : Finset ι), D.card = s.succ :=
    Finset.exists_subset_card_eq (by
      have he := Fintype.card_subtype_compl (fun i : ι ↦ H.eigenvalues i = 0)
      change card {i : ι // H.eigenvalues i ≠ 0} =
        card ι - card {i : ι // H.eigenvalues i = 0} at he
      rw [← Fintype.card_subtype (fun i : ι ↦ H.eigenvalues i = 0)]
      omega)
  have hker : C * Q.1.submatrix id ((↑) : D → ι) = 0 := by
    rw [← conjTranspose_mul_self_mul_eq_zero]
    ext a i
    have h_eig : H.eigenvalues i = 0 := by simpa using hD i.2
    have h_ker : (Cᴴ * C) *ᵥ ⇑(H.eigenvectorBasis i) = 0 := by
      rw [H.mulVec_eigenvectorBasis, h_eig, zero_smul]
    exact congrFun h_ker a
  exact ⟨Q, D, d, hker⟩

private lemma compact_norm_fibre {ι : Type} [Fintype ι] (Q : unitaryGroup ι ℂ)
    (D : Finset ι) [Nonempty D] :
    MeasurePreserving
      (fun u : ι → ℂ ↦ (‖star (fun i : D ↦ (Q.valᴴ *ᵥ u) i) ⬝ᵥ fun i : D ↦ (Q.valᴴ *ᵥ u) i‖,
        fun i : {i : ι // i ∉ D} ↦ (Q.valᴴ *ᵥ u) i))
      volume
      (((volume.restrict (Ioi 0)).withDensity fun r : ℝ ↦
        ENNReal.ofReal (sphereDensity (card D) r / 2)).prod volume) := by
  have h_unitary : MeasurePreserving (fun u : ι → ℂ ↦ Q.valᴴ *ᵥ u) volume volume :=
    complexPlace.measurePreserving_mulVec Q.valᴴ (det_of_mem_unitary (star Q).2).1
  have h_split := volume_preserving_piEquivPiSubtypeProd (fun _ : ι ↦ ℂ) (· ∈ D)
  exact ((measurePreserving_normSq_sphereDensity.prod (.id _)).comp h_split).comp h_unitary

/-- Let n = ϱ+1, |ι| = s+1+3n ≤ L, L ≥ 4, and rank C ≤ 3n. Some matrix O with orthonormal
columns has CO = 0 and, for all j, the integral of (36/|Oᴴu|²)^s over the u in ℂ^ι with all
|u_i| ≤ L^j is at most L^{198n(j+1)}. -/
lemma exists_orthonormal_ker_lintegral_le {m ι : Type} [Fintype m] [Fintype ι] (C : Matrix m ι ℂ)
  (_ : card ι = s + 1 + 3 * 𝔰.n) (h4 : 4 ≤ L) (_ : C.rank ≤ 3 * 𝔰.n) (c : card ι ≤ L) : ∃ (D :
  Finset ι) (O : Matrix ι D ℂ), C * O = 0 ∧ Oᴴ * O = 1 ∧ ∀ j, ∫⁻ u in {u | ∀ i, ‖u i‖ ≤ L ^ j},
  (.ofReal (‖star (Oᴴ *ᵥ u) ⬝ᵥ Oᴴ *ᵥ u‖ / 36))⁻¹ ^ s ≤ (.ofReal L ^ 2) ^ (99 * 𝔰.n * (j + 1)) := by
  obtain ⟨Q, D, d, hker⟩ := compact_zero_columns (𝔰 := 𝔰) (s := s) C ‹card ι = s + 1 + 3 * 𝔰.n› ‹C.rank ≤ 3 * 𝔰.n›
  letI : Nonempty D := (D.card_pos.1 (by rw [d]; exact Nat.succ_pos _)).coe_sort
  let O : Matrix ι D ℂ := Q.1.submatrix id (↑)
  refine ⟨D, O, hker, ext (congr($(Q.2.1) · ·).trans (by simp)), ?_⟩
  intro j
  let Φ (u : ι → ℂ) : ℝ × ({i : ι // i ∉ D} → ℂ) :=
    (‖star (fun i : D ↦ (Q.valᴴ *ᵥ u) i) ⬝ᵥ (fun i : D ↦ (Q.valᴴ *ᵥ u) i)‖,
      fun i ↦ (Q.valᴴ *ᵥ u) i)
  let μ : Measure ℝ := (volume.restrict (Ioi 0)).withDensity fun r : ℝ ↦
    ENNReal.ofReal (sphereDensity (card D) r / 2)
  let B : Set (ℝ × ({i : ι // i ∉ D} → ℂ)) :=
    Iic (L * (L * L ^ j) ^ 2) ×ˢ closedBall 0 (L * L ^ j)
  let f (p : ℝ × ({i : ι // i ∉ D} → ℂ)) : ℝ≥0∞ := (ENNReal.ofReal (p.1 / 36))⁻¹ ^ s
  have hCoord (u : ι → ℂ) : Oᴴ *ᵥ u = fun i : D ↦ (Q.valᴴ *ᵥ u) i := rfl
  have hΦ : MeasurePreserving Φ volume (μ.prod volume) :=
    compact_norm_fibre Q D
  have hB : MeasurableSet B := measurableSet_Iic.prod measurableSet_closedBall
  have hf : Measurable f := by
    dsimp only [f]
    measurability
  have hBox : {u : ι → ℂ | ∀ i, ‖u i‖ ≤ L ^ j} ⊆ Φ ⁻¹' B := by
    intro u hu
    change ∀ i, ‖u i‖ ≤ L ^ j at hu
    change Φ u ∈ B
    dsimp only [Φ, B]
    have k i : ‖(Q.1ᴴ *ᵥ u) i‖ ≤ L * L ^ j := (norm_sum_le ..).trans (by
      simp; grw [entry_norm_bound_of_unitary Q.2, hu _, ← c]; simp)
    simp (disch := positivity) [k, ↓star_dot_self_eq_norm_sq, norm_sq_eq]
    grw [k, ← c, ← D.card_le_univ]; simp
  calc
    _ ≤ ∫⁻ u in Φ ⁻¹' B, f (Φ u) := by
      simp only [hCoord]
      exact lintegral_mono_set hBox
    _ = ∫⁻ p in B, f p ∂(μ.prod volume) :=
      hΦ.setLIntegral_comp_preimage hB hf
    _ ≤ _ := by
      dsimp only [B, f, μ]
      erw [setLIntegral_prod_symm]; simp [restrict_withDensity, Iic_inter_Ioi]
      grw [lintegral_withDensity_le_lintegral_mul, setLIntegral_le_iSup_mul,
        iSup₂_le (a := .ofReal (4 * 3 ^ 144))]
      · have hvol : volume (Set.univ ∩ closedBall (0 : {i : ι // i ∉ D} → ℂ) (L * L ^ j)) =
            (ENNReal.ofReal (π * (L * L ^ j) ^ 2)) ^ card {i : ι // i ∉ D} := by
          rw [Set.univ_inter, MeasureTheory.volume_pi_closedBall _ (by positivity)]
          have hrad : 0 ≤ L * L ^ j := by positivity
          simp only [Complex.volume_closedBall, Finset.prod_const, Finset.card_univ]
          rw [ENNReal.ofReal_mul Real.pi_nonneg, ENNReal.ofReal_pow hrad,
            ← NNReal.coe_real_pi, ofReal_coe_nnreal, mul_comm]
        simp (disch := positivity) [hvol, *]
        grw [pi_gt_three, pi_le_four, pi_le_four, h4, h4, h4]; ring; gcongr <;> bound
      simp; intros
      grw [← exp_one_lt_three, exp_one_pow, ← pow_div_factorial_le_exp _ _ s, pi_le_four]
      simp (disch := finiteness) [← toReal_le_toReal, field, pow_succ, div_pow, d, ← mul_pow]; bound
      all_goals measurability

lemma RealPlaceSizes.ten_le (hF : RealPlaceSizes 𝔰 ρ s b) : 4 ≤ ρ :=
  hF.eight_mul_r_le_rho.trans' (by simp; bound)

private lemma compact_quadric_fibre {𝔰 : Shape} {L : ℝ} (h4 : 4 ≤ L) (σ : Type)
    [Fintype σ] (j : ℕ) (h : card σ ≤ 0 + 𝔰.ϱ) :
    Place.quadricMeasure (hyperbolicGram σ (0 : Matrix Empty Empty ℂ)) 0
      {v | ∀ i, ‖v i‖ ≤ L ^ j} ≤ (ENNReal.ofReal L ^ 2) ^ (99 * 𝔰.n * (j + 1)) := by
  refine .trans_eq ?_ (mul_one _)
  · grw [Measure.map_apply, prod_apply_symm, complexPlace_skewMeasure, lintegral_map_le,
      ← lintegral_cauchyPDF_eq_one 0 one_ne_zero, ← lintegral_const_mul]
    gcongr with r; grw [measure_mono (t := closedBall 0 (2 * L ^ j / ‖r + Complex.I‖) ×ˢ
      closedBall 0 (L ^ j)) fun p h ↦ ?_]
    · simp (disch := positivity) [norm_eq_sqrt_sq_add_sq, volume_eq_prod, cauchyPDF,
        cauchyPDFReal, field]
      ring_nf; repeat grw [pi_le_four.trans h4]
      ring_nf
      have hL : 1 ≤ L := by linarith
      have hcol : card σ ≤ 𝔰.ϱ := by simpa using h
      try grw [(show (4:ℝ) ≤ L ^ 1 by simpa)]
      try grw [(show (64:ℝ) ≤ L ^ 3 by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) h4 3])]
      simp only [← pow_mul, ← pow_add]
      apply pow_le_pow_right₀ hL
      nlinarith [Nat.mul_le_mul_left j hcol]
    simp (disch := positivity) [Place.flatChart, neg_add_eq_sub, mul_assoc,
      inv_def (starRingEnd ℂ _), ← mul_sub] at h ⊢; nth_grw 1 [← abs_im_le_norm (_ - _),
      le_div_iff₀ (by simp [Complex.ext_iff]), norm_add_le] at *
    simp_all [entrywise, ← Finset.sum_add_distrib, mul_comm]; linarith
    all_goals measurability

private lemma compact_gauge_projector (𝔰 : Shape) :
    let N := (1 - 𝔰.J₁).submatrix (.map id (inl ∘ inr)) id
    ∀ z : 𝔰.BesselIndex → ℂ, N *ᵥ z = 0 → 𝔰.J₁ *ᵥ z = z := by
  intro N
  simp [mulVec_eq_sum, funext_iff, N, splitGram, middleGram] <;> grind

private lemma compact_gauge_basis (hF : RealPlaceSizes 𝔰 ρ s b) :
    let e := hF.complexLevel.orthonormalPart
    eᴴ * (𝔰.J₁ * e) = 1 := by
  intro e
  ext
  simp [e, complexBasis, Matrix.mul_apply, splitGram, middleGram] <;> grind

private lemma compact_gauge_range_contains (hF : RealPlaceSizes 𝔰 ρ s b) (x y : 𝔰.G₁)
    (v : Matrix (Fin 𝔰.ϱ) {i // i ≠ 𝔰.k₀} ℂ) {D : Finset {i // i ≠ 𝔰.k₀}}
    (O : Matrix {i // i ≠ 𝔰.k₀} D ℂ) (u : {i // i ≠ 𝔰.k₀} → ℂ) (r : ℂ)
    (hr : star (Oᴴ *ᵥ u) ⬝ᵥ Oᴴ *ᵥ u = r) (hr0 : r ≠ 0) :
    let N := (1 - 𝔰.J₁).submatrix (.map id (inl ∘ inr)) id
    let e := hF.complexLevel.orthonormalPart
    let W := {w | v *ᵥ w = 0 ∧ (x⁻¹.1.1 *ᵥ e *ᵥ w,
       (x * y)⁻¹.1.1 *ᵥ e *ᵥ w) ∈ hF.complexLevel.closePairs}
    fromRows v (fromRows (N * x⁻¹.1.1 * e) (N * (x * y)⁻¹.1.1 * e)) * O = 0 →
    Oᴴ * O = 1 → closedBall 0 (|√‖r‖| / 9) ⊆ (star u ⬝ᵥ ·) '' W := by
  intro N e W z o t h
  let w := O *ᵥ (t / r) • Oᴴ *ᵥ u
  have k {g : 𝔰.G₁} (a : N * g.1.1 * e * O = 0) : ‖toLp 2 (g.1.1 *ᵥ e *ᵥ w)‖ ≤ 9⁻¹ := by
    have n := congr(‖$(U.form_mulVec_mulVec g (e *ᵥ w) (e *ᵥ w))‖)
    have hg : N *ᵥ (g.1.1 *ᵥ e *ᵥ w) = 0 := by simp [w, ← Matrix.mul_assoc, a]
    have hg' : 𝔰.J₁ *ᵥ (g.1.1 *ᵥ e *ᵥ w) = g.1.1 *ᵥ e *ᵥ w :=
      compact_gauge_projector 𝔰 _ hg
    rw [hg', star_dot_self_eq_norm_sq] at n
    have he : eᴴ * (𝔰.J₁ * e) = 1 := compact_gauge_basis hF
    simp [he] at n
    simp_all [-mulVec_smul, w, ← Matrix.mul_assoc]; grw [← sq_le_sq₀, n, h, h] <;> simp [field]
  use w, ⟨by simp [-mulVec_smul, w, show v * O = 0 from congr(toRows₁ $z)], (by simp; grind
    [norm_sub_le] : _ → _ → _) (k congr($z ∘ inr ∘ inl)) (k congr($z ∘ inr ∘ inr))⟩; simp_all [w]

private lemma compact_gauge_ball_lower {A : Type} (f : A → ℂ) (W : Set A) {r : ℂ}
    (hr0 : r ≠ 0) (B : closedBall 0 (|√‖r‖| / 9) ⊆ f '' W) :
    (volume (f '' W))⁻¹ ≤ (ENNReal.ofReal (‖r‖ / 36))⁻¹ := by
  refine (ENNReal.inv_le_inv.mpr (measure_mono B)).trans ?_
  simp (disch := positivity) [field] <;> bound [pi_le_four, pi_gt_three]

private lemma compact_gauge_closePair_norm (hF : RealPlaceSizes 𝔰 ρ s b)
    (z : (𝔰.BesselIndex → ℂ) × (𝔰.BesselIndex → ℂ))
    (hz : z ∈ hF.complexLevel.closePairs) :
    ‖toLp 2 z.1‖ ≤ (4 : ℝ)⁻¹ ∧ ‖toLp 2 z.2‖ ≤ (2 : ℝ)⁻¹ := by
  have h₁ : toLp 2 z.1 ∈ ball (0 : EuclideanSpace ℂ 𝔰.BesselIndex) (4 : ℝ)⁻¹ := hz.1
  have h₂ : toLp 2 ((hF.complexLevel.g⁻¹).1 • (z.1 - z.2)) ∈
      ball (0 : EuclideanSpace ℂ 𝔰.BesselIndex) (4 : ℝ)⁻¹ := hz.2
  have hg : (hF.complexLevel.g⁻¹).1 = (1 : ℂ) := by simp
  have h₁' : ‖toLp 2 z.1‖ ≤ (4 : ℝ)⁻¹ := by
    simpa only [_root_.norm_zero, zero_add] using (norm_lt_of_mem_ball h₁).le
  have hΔ : ‖toLp 2 z.1 - toLp 2 z.2‖ ≤ (4 : ℝ)⁻¹ := by
    simpa [hg] using (norm_lt_of_mem_ball h₂).le
  refine ⟨h₁', ?_⟩
  calc
    ‖toLp 2 z.2‖ = ‖toLp 2 z.1 - (toLp 2 z.1 - toLp 2 z.2)‖ := by rw [_root_.sub_sub_cancel]
    _ ≤ ‖toLp 2 z.1‖ + ‖toLp 2 z.1 - toLp 2 z.2‖ := norm_sub_le _ _
    _ ≤ (2 : ℝ)⁻¹ := by linarith

private lemma compact_gauge_dot_bound (𝔰 : Shape) (v w : 𝔰.BesselIndex → ℂ) :
    ‖star v ⬝ᵥ (𝔰.J₁ *ᵥ w)‖ ≤ ‖toLp 2 v‖ * ‖toLp 2 w‖ := by
  rw [dotProduct_comm (star v)]
  exact norm_inner_J₁_le (𝔰 := 𝔰) (v := toLp 2 v) (w := toLp 2 w)

private lemma compact_gauge_ball_upper (hF : RealPlaceSizes 𝔰 ρ s b)
    (u : {i // i ≠ 𝔰.k₀} → ℂ) (W : Set ({i // i ≠ 𝔰.k₀} → ℂ)) {r : ℂ}
    (hr0 : r ≠ 0) (B : closedBall 0 (|√‖r‖| / 9) ⊆ (star u ⬝ᵥ ·) '' W) :
    volume {c : ℂ | ∀ w ∈ W, ∃ z ∈ hF.complexLevel.closePairs, ∃ z' ∈ hF.complexLevel.closePairs,
      star (c • u) ⬝ᵥ w = hF.complexLevel.g⁻¹ *
        (star z.1 ⬝ᵥ 𝔰.J₁ *ᵥ z'.1 - star z.2 ⬝ᵥ 𝔰.J₁ *ᵥ z'.2)} ≤
      (ENNReal.ofReal (‖r‖ / 36))⁻¹ := by
  refine (measure_mono (t := closedBall 0 (3 / |√‖r‖|)) ?_).trans ?_
  · intro t h
    obtain ⟨w, hw, e⟩ := @B (|√‖r‖| / 9) (by simp)
    obtain ⟨z, hz, y, hy, he⟩ := h w hw
    have hz' := compact_gauge_closePair_norm hF z hz
    have hy' := compact_gauge_closePair_norm hF y hy
    have hp₁ := (compact_gauge_dot_bound 𝔰 z.1 y.1).trans
      (mul_le_mul hz'.1 hy'.1 (norm_nonneg _) (by norm_num))
    have hp₂ := (compact_gauge_dot_bound 𝔰 z.2 y.2).trans
      (mul_le_mul hz'.2 hy'.2 (norm_nonneg _) (by norm_num))
    have hprod : ‖t‖ * (|√‖r‖| / 9) ≤ (1 / 3 : ℝ) := calc
      _ = ‖star (t • u) ⬝ᵥ w‖ := by
        simp [star_smul, smul_dotProduct, smul_eq_mul, e, norm_mul,
          abs_of_nonneg (Real.sqrt_nonneg ‖r‖)]
      _ = ‖star z.1 ⬝ᵥ (𝔰.J₁ *ᵥ y.1) - star z.2 ⬝ᵥ (𝔰.J₁ *ᵥ y.2)‖ := by
        simpa using congrArg norm he
      _ ≤ _ := (norm_sub_le _ _).trans (by linarith [hp₁, hp₂])
    have hR : 0 < |√‖r‖| :=
      abs_pos.mpr (ne_of_gt (Real.sqrt_pos.2 (norm_pos_iff.mpr hr0)))
    apply mem_closedBall_zero_iff.2
    apply (le_div_iff₀ hR).2
    nlinarith
  · simp (disch := positivity) [field] <;> bound [pi_le_four, pi_gt_three]

private lemma compact_gauge_pointwise (hF : RealPlaceSizes 𝔰 ρ s b) (x y : 𝔰.G₁)
    (v : Matrix (Fin 𝔰.ϱ) {i // i ≠ 𝔰.k₀} ℂ) {D : Finset {i // i ≠ 𝔰.k₀}}
    (O : Matrix {i // i ≠ 𝔰.k₀} D ℂ) :
    let N := (1 - 𝔰.J₁).submatrix (.map id (inl ∘ inr)) id
    let e := hF.complexLevel.orthonormalPart
    let W := {w | v *ᵥ w = 0 ∧ (x⁻¹.1.1 *ᵥ e *ᵥ w,
       (x * y)⁻¹.1.1 *ᵥ e *ᵥ w) ∈ hF.complexLevel.closePairs}
    fromRows v (fromRows (N * x⁻¹.1.1 * e) (N * (x * y)⁻¹.1.1 * e)) * O = 0 →
    Oᴴ * O = 1 →
    ∀ u, (volume ((star u ⬝ᵥ ·) '' W))⁻¹ ≤
        (ENNReal.ofReal (‖star (Oᴴ *ᵥ u) ⬝ᵥ Oᴴ *ᵥ u‖ / 36))⁻¹ ∧
      volume {c : ℂ | ∀ w ∈ W, ∃ z ∈ hF.complexLevel.closePairs, ∃ z' ∈ hF.complexLevel.closePairs,
        star (c • u) ⬝ᵥ w = hF.complexLevel.g⁻¹ *
          (star z.1 ⬝ᵥ 𝔰.J₁ *ᵥ z'.1 - star z.2 ⬝ᵥ 𝔰.J₁ *ᵥ z'.2)} ≤
        (ENNReal.ofReal (‖star (Oᴴ *ᵥ u) ⬝ᵥ Oᴴ *ᵥ u‖ / 36))⁻¹ := by
  intro N e W z o u
  clear * - z o
  generalize hr : star _ ⬝ᵥ Oᴴ *ᵥ u = r
  by_cases hr0 : r = 0; simp [*]
  have B : closedBall 0 (|√‖r‖| / 9) ⊆ (star u ⬝ᵥ ·) '' W :=
    compact_gauge_range_contains hF x y v O u r hr hr0 z o
  exact ⟨compact_gauge_ball_lower (star u ⬝ᵥ ·) W hr0 B,
    compact_gauge_ball_upper hF u W hr0 B⟩


private lemma compact_gauge_common (hF : RealPlaceSizes 𝔰 ρ s b) (hρ : ρ ≤ L) :
    ∀ x ∈ hF.complexLevel.boxSet, ∀ y ∈ hF.complexLevel.positions, ∀ v : Matrix (Fin 𝔰.ϱ) _ ℂ,
    let W := {w | v *ᵥ w = 0 ∧ (x⁻¹.1.1 *ᵥ hF.complexLevel.orthonormalPart *ᵥ w,
      (x * y)⁻¹.1.1 *ᵥ hF.complexLevel.orthonormalPart *ᵥ w) ∈ hF.complexLevel.closePairs}
    ∃ φ, Measurable φ ∧ (∀ u, (volume ((star u ⬝ᵥ ·) '' W))⁻¹ ≤ φ u ∧
      volume {c : ℂ | ∀ w ∈ W, ∃ z ∈ hF.complexLevel.closePairs, ∃ z' ∈ hF.complexLevel.closePairs,
        star (c • u) ⬝ᵥ w = hF.complexLevel.g⁻¹ *
          (star z.1 ⬝ᵥ 𝔰.J₁ *ᵥ z'.1 - star z.2 ⬝ᵥ 𝔰.J₁ *ᵥ z'.2)} ≤ φ u) ∧
      ∀ j : ℕ, ∫⁻ u in {u | ∀ i, ‖u i‖ ≤ L ^ j}, φ u ^ hF.complexLevel.volumeExponent ≤
        (ENNReal.ofReal L ^ 2) ^ (99 * 𝔰.n * (j + 1)) := by
  obtain ⟨hk, _, h4⟩ := hF.k_eq, hF.eight_mul_r_le_rho, hF.ten_le.trans hρ
  let N := (1 - 𝔰.J₁).submatrix (.map id (inl ∘ inr)) id
  set e := hF.complexLevel.orthonormalPart
  intro x _ y _ v W
  let C := fromRows v (fromRows (N * x⁻¹.1.1 * e) (N * (x * y)⁻¹.1.1 * e))
  have hcard : card {i // i ≠ 𝔰.k₀} = hF.complexLevel.volumeExponent + 1 + 3 * 𝔰.n := by
    simp [volumeExponent, hk]; lia
  have hRank : C.rank ≤ 3 * 𝔰.n := by
    grw [rank_le_card_height]; simp; lia
  have hL : card {i // i ≠ 𝔰.k₀} ≤ L := by
    have hκ : card {i // i ≠ 𝔰.k₀} ≤ card 𝔰.κ := Fintype.card_subtype_le _
    have hr : card 𝔰.κ ≤ 𝔰.r := by
      simp only [Shape.r, Shape.BesselIndex, SplitIndex, Shape.MiddleIndex,
        Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
      omega
    have hg : (card {i // i ≠ 𝔰.k₀} : ℝ) ≤ (𝔰.r : ℝ) := by
      exact_mod_cast hκ.trans hr
    have hr0 : 0 ≤ (𝔰.r : ℝ) := by positivity
    exact hg.trans (by linarith [hF.eight_mul_r_le_rho, hρ])
  obtain ⟨D, O, z, o, I⟩ := exists_orthonormal_ker_lintegral_le C hcard h4 hRank hL
  let φ (u : {i // i ≠ 𝔰.k₀} → ℂ) : ℝ≥0∞ :=
    (ENNReal.ofReal (‖star (Oᴴ *ᵥ u) ⬝ᵥ Oᴴ *ᵥ u‖ / 36))⁻¹
  refine ⟨φ, by fun_prop, ?_, I⟩
  exact compact_gauge_pointwise hF x y v O z o

/-- For L ≥ ρ, the gauge of the level at ℂ with sizes B_j = {x : |x| ≤ L^j} and constant Λ = L². -/
noncomputable def RealPlaceSizes.gauge (hF : RealPlaceSizes 𝔰 ρ s b) (hρ : ρ ≤ L := by rfl) :
  Gauge hF.complexLevel := by
  obtain ⟨hk, _, h4⟩ := hF.k_eq, hF.eight_mul_r_le_rho, hF.ten_le.trans hρ
  refine ⟨⟨fun j ↦ {x | ‖x‖ ≤ L ^ j}, ?_, fun c k ↦ by
    rify at c; simp_all [pow_succ']; grw [norm_sum_le, k]; simp; bound, ?_, ?_, by simp [
    inv_eq_left_inv IsHermInvolution.mul_self,
    (entry_norm_bound_of_unitary IsHermInvolution.mem_unitary ..).trans, h4.trans']⟩,
    .ofReal L ^ 2, fun _ ↦ by simpa [closedBall] using isCompact_closedBall (0 : ℂ) _, ?_, ?_, by
    simp [HasMatSize, apply_ite, complexBasis]
    grind [norm_add_le, norm_one, norm_I], by simp +contextual [HasMatSize, (norm_apply_le_l2_opNorm
    ..).trans, hρ.trans'], fun u h i ↦ by simp_all; grind [PiLp.norm_apply_le (toLp 2 u) i], ?_, by
    simp (disch := positivity) [← mem_closedBall_zero_iff, -mem_closedBall]
    grw [pi_le_four, h4]; ring; bound, fun σ _ j _ h ↦ compact_quadric_fibre (𝔰 := 𝔰) h4 σ j h, compact_gauge_common hF hρ⟩
  iterate 6 simp (disch := positivity) [pow_add, ← ofReal_norm, pow_right_comm, abs_of_pos] <;>
    bound [two_le_pi, sq_nonneg (L - 1)]

-- Adapted from grh-compact for this module tree. See THIRD_PARTY.md and third_party/grh-compact/NOTICE.
