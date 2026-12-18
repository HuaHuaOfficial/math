import ResearchSupport.GRHSource.New.Filling.StableCells
import ResearchSupport.GRHSource.New.RealPlace.SobolevCell

/-! Part of: Real-place Bessel integrals: band limits, energy and open-cell bound (see
New.Filling.FillingData).

This file: Mean-square bound for Bessel integrals on the open cell. -/

open Finset Fintype Subgroup Matrix MeasureTheory Norms.L2Operator ProbabilityTheory
  ENNReal Metric IdemSemiring Measure ComplexConjugate Fin
attribute [-instance] toMulLeftMono toCanonicallyOrderedAdd

private lemma BesselSystem.compact_cell_integral {𝔰 : Shape} {B : ℝ} {f : ℕ}
    (X : BesselSystem 𝔰 B f) {A : Set 𝔰.G₁} {R : ℝ} {K : ENNReal} (hA : MeasurableSet A) (hR : 1 ≤ R)
    (hA_norm : ∀ y ∈ A, ‖y.1.1‖ ≤ R)
    (h_fibre : ∀ y : 𝔰.G₁, ∫⁻ u : (𝔰.middleGram (1 : ℂ)).besselU0,
      A.indicator 1 (u * y) ∂𝔰.besselHaar₀ ≤ K) :
    ∫⁻ y : 𝔰.G₁, A.indicator 1 y * ‖X.W .full y‖ₑ ^ 2 ≤
      K * .ofReal ((2 * (R * R)) ^ (2 * 𝔰.n ^ 2)) * card X.I := by
  have hW : IsBesselFunction X.rep (X.W .full) := X.tail.isBesselFunction .full
  -- an `s` with `y` and `s * y` in `A` has norm at most `R * R`, so its entries lie in a disc
  have h_frame (y : 𝔰.G₁) (hy : A.indicator (1 : 𝔰.G₁ → ENNReal) y ≠ 0) (s : 𝔰.G₁) (_ : s ∈ besselU)
      (hsy : A.indicator (1 : 𝔰.G₁ → ENNReal) (s * y) ≠ 0) (a b : Fin (𝔰.ϱ + 1)) :
      ‖frameMatrix s a b‖ ≤ R * R :=
    (norm_apply_le_l2_opNorm (𝔰.besselFrame a) (𝔰.besselFrame b)).trans <| by
      simpa using norm_mul_le_of_le (hA_norm _ (Set.mem_of_indicator_ne_zero hsy))
        ((U.norm_inv y).trans_le (hA_norm y (Set.mem_of_indicator_ne_zero hy)))
  have h_invariant : besselS.FixesLeft fun y : 𝔰.G₁ ↦ ‖X.W .full y‖ₑ ^ 2 := by
    simp +contextual [hW.enorm_besselS_mul]
  -- unfold along `besselU0` (`h_fibre`), then along the frame entries, which lie in discs
  grw [lintegral_mul_le_of_frameMatrix_le (hW.stronglyMeasurable.enorm.pow_const 2)
    (measurable_one.indicator hA) h_invariant h_fibre h_frame (by bound),
    X.tail.lintegral_sq_full_eq]

private lemma compact_cell_scale {𝔰 : Shape} {Z : 𝔰.FrameMat} {ρ : ℝ}
    (hγ : 0 < gramDiscReal Z) (m : 𝔰.n ≤ ρ) (h1 : 1 ≤ ρ)
    (hZ : ∀ a b, ‖Z a b‖ ≤ ρ ^ 2) :
    let M := ρ ^ (9 * 𝔰.n) / gramDiscReal Z
    M⁻¹ ≤ gramDiscReal Z ∧ ρ ≤ M := by
    dsimp only
    simp [field]
    grw [gramDiscReal_eq (mem_openCell_iff.2 hγ).1, cornerDefect, sub_le_self, norm_det_le_norm_pow,
      l2_opNorm_le_of_apply hZ, Fintype.card_fin, m, m]; ring; repeat bound

private lemma compact_cell_frame {𝔰 : Shape} {Z : 𝔰.FrameMat} {M : ℝ} {z : 𝔰.G₁}
    (h8 : 8 * (𝔰.ϱ + 1) ≤ M) (h1 : 1 ≤ M) (hγ' : M⁻¹ ≤ gramDiscReal Z)
    (hO : Z ∈ 𝔰.openCell) (z' : ‖Z⁻¹‖ ≤ M ^ (9 * 𝔰.n))
    (h : ∀ a, ‖frameVector z a‖ ≤ M) (hy : besselSize (gramSection Z * z) ≤ M) :
    ‖z.1.1‖ ≤ (M ^ (9 * 𝔰.n)) ^ 5 := by
  have q := le_self_pow₀ h1 (n := 9 * 𝔰.n) nofun
  have l Z a b :=
    mem_openCell_and_bounds_of_near (Z := Z) a h8 b le_rfl (mem_ball_self (by bound))
  choose w hw f using exists_norm_le_of_besselSize_le hy
  obtain ⟨b, K, this⟩ := (norm_frameVector_le · |>.trans f), congr($(submatrix_mul_besselFrame hw
    (w * (gramSection Z * z))⁻¹.1.1 id) * $(realFrameGram_eq_frameMatrix_mul (gramSection Z)
    hw)ᴴ⁻¹), congr((gramSection Z * z)⁻¹ * $((coe_gramSection hO).trans (sectionMatrix.eq_1 ..)))
  choose _ _ N _ using l (realFrameGram (w * gramSection Z)) (by
    simpa [← Filling.frameDisc_frameGram_besselU_mul hw (one_mem _), realFrameGram_gramSection hO,
      gramDiscReal]) (by grw [norm_realFrameGram_le_mul, b, sq]; simp_intro ..; grw [h])
  grw [q] at h b h8; set Q := M ^ _
  grw [pow_succ', ← h8,
    ← norm_le_of_mem_frameBox _ (h · |>.trans (by bound))]; simp; bound
  intro
  simp [← sectionMatrix_mul_frameCols, ← Matrix.mul_assoc, Matrix.mul_sub, mul_add,
    ← coe_gramSection hO, realFrameGram_gramSection hO, ← mul_inclMatrix,
    det_eq_one_of_unitriangular (frameMatrix_unitriangular hw)] at this K ⊢; rw [this, K]
  simp [diagLast, eq_comm, Matrix.mul_apply, diagonal, inclMatrix, sum_univ_castSucc, sectionCoeff,
    ← Pi.add_def, ← sum_fn, ← Matrix.mul_inv_rev]; grw [norm_add₃_le, norm_sum_le, norm_sum_le]
  norm_num [frameVector, PiLp.norm_eq_of_L2, mul_pow, ← sum_mul, forall_fin_succ',
    ← conjTranspose_nonsing_inv, ← mul_assoc, -sum_sum_type] at h b ⊢
  grw [b.1, b.2, h.1]
  repeat grw [norm_apply_le_l2_opNorm]
  grw [N, z']; simp [field]; nlinarith

open scoped Classical in
private lemma compact_cell_columns_norm {𝔰 : Shape} {I : Type} [Fintype I]
    {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ} {W : 𝔰.G₁ → EuclideanSpace ℂ I}
    (hW : IsBesselFunction rep W) {ψ : 𝔰.G₁ → ℂ} (hψ : Integrable ψ) {s t : 𝔰.G₁}
    (hs : s ∈ besselS) (ht : t ∈ besselS) (g : 𝔰.G₁) :
    ∑ i : I × I, ‖∫ y : 𝔰.G₁, ψ y * (W (s * g * y) i.1 * star (W (t * y) i.2))‖ₑ ^ 2 =
      ∑ j : I, ‖∫ y : 𝔰.G₁, (ψ y * star (W y j)) • W (g * y)‖ₑ ^ 2 := by
  -- the norm of a mean of `W` is invariant under `besselS`; read this in coordinates
  have h_coord {β : 𝔰.G₁ → ℂ} (hβ : Integrable β) (b : 𝔰.G₁) :
      ‖∫ y, β y • W (b * y)‖ₑ ^ 2 = ∑ i, ‖∫ y, β y * W (b * y) i‖ₑ ^ 2 := by
    simp only [euclidean_enorm_sq_eq_sum, eval_integral_piLp (hW.integrable_smul hβ b).eval_piLp,
      PiLp.smul_apply, smul_eq_mul]
  have h_invariant {β : 𝔰.G₁ → ℂ} (hβ : Integrable β) {a : 𝔰.G₁} (ha : a ∈ besselS) (b : 𝔰.G₁) :
      ∑ i, ‖∫ y, β y * W (a * b * y) i‖ₑ ^ 2 = ∑ i, ‖∫ y, β y * W (b * y) i‖ₑ ^ 2 := by
    rw [← h_coord hβ, hW.enorm_integral_besselS_mul ha, h_coord hβ]
  -- each row: conjugate the integrals and remove `t`
  have h_row (i : I) : ∑ j, ‖∫ y, ψ y * (W (s * g * y) i * star (W (t * y) j))‖ₑ ^ 2 =
      ∑ j, ‖∫ y, ψ y * star (W y j) * W (s * g * y) i‖ₑ ^ 2 := by
    have h_int : Integrable fun y ↦ star (ψ y * W (s * g * y) i) :=
      Complex.conjCLE.integrable_comp_iff.mpr ((hW.integrable_smul hψ (s * g)).eval_piLp i)
    have h_conj : ∑ j, ‖∫ y, conj (star (ψ y * W (s * g * y) i) * W (t * 1 * y) j)‖ₑ ^ 2 =
        ∑ j, ‖∫ y, conj (star (ψ y * W (s * g * y) i) * W (1 * y) j)‖ₑ ^ 2 := by
      simp only [integral_conj, RCLike.enorm_conj, h_invariant h_int ht 1]
    simpa [mul_assoc, mul_comm, mul_left_comm] using h_conj
  -- each column: remove `s`
  have h_int (j : I) : Integrable fun y ↦ ψ y * star (W y j) :=
    hψ.mul_of_top_left (hW.memLp_top.eval_piLp j).star
  rw [sum_prod_type, sum_congr rfl fun i _ ↦ h_row i, Finset.sum_comm]
  exact sum_congr rfl fun j _ ↦ (h_invariant (h_int j) hs g).trans (h_coord (h_int j) g).symm

open scoped Classical in
private lemma compact_cell_columns {𝔰 : Shape} {I : Type} [Fintype I]
    {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ} {W : C(𝔰.G₁, EuclideanSpace ℂ I)}
    (hW : IsBesselFunction rep W) {A : Set 𝔰.G₁} (hA : IsCompact A)
    {T : Type} [MeasurableSpace T] {μ : Measure T} {S : Set T} {s : 𝔰.G₁} {g t : T → 𝔰.G₁}
    (hs : s ∈ besselS) (ht : ∀ x : T, t x ∈ besselS) (hg : Measurable g) {K : ENNReal}
    (h_bound : ∀ β : 𝔰.G₁ → ℂ, Measurable β → Integrable β → Function.support β ⊆ A →
      ∫⁻ x : T in S, ‖∫ y : 𝔰.G₁, β y • W (g x * y)‖ₑ ^ 2 ∂μ ≤ K * ∫⁻ y : 𝔰.G₁, ‖β y‖ₑ ^ 2) :
    IsL2Contraction μ[|S] (volume.restrict A)
      (((μ S)⁻¹ * K) • volume.withDensity fun y : 𝔰.G₁ ↦ A.indicator 1 y * ‖W y‖ₑ ^ 2)
      fun (i : I × I) (x : T) (y : 𝔰.G₁) ↦ W (s * g x * y) i.1 * conj (W (t x * y) i.2) := by
  -- Apply `h_bound` column by column, to the weights `β j`.
  intro φ C hφ hC
  have hA_meas : MeasurableSet A := hA.measurableSet
  have hψ : Integrable (A.indicator φ) := (volume.integrableOn_of_bounded hA.measure_ne_top
    hφ.aestronglyMeasurable (.of_forall hC)).integrable_indicator hA_meas
  let β (j : I) (y : 𝔰.G₁) : ℂ := A.indicator φ y * star (W y j)
  have hβ (j : I) : Integrable (β j) := hψ.mul_of_top_left (hW.memLp_top.eval_piLp j).star
  have h_columns (x : T) :
      ∑ i : I × I, ‖∫ y in A, φ y * (W (s * g x * y) i.1 * star (W (t x * y) i.2))‖ₑ ^ 2 =
        ∑ j, ‖∫ y, β j y • W (g x * y)‖ₑ ^ 2 := by
    rw [← compact_cell_columns_norm hW hψ hs (ht x)]
    simp [← integral_indicator hA_meas, Set.indicator_mul_left]
  have h_column (j : I) :
      ∫⁻ x in S, ‖∫ y, β j y • W (g x * y)‖ₑ ^ 2 ∂μ ≤ K * ∫⁻ y, ‖β j y‖ₑ ^ 2 :=
    h_bound (β j) (by fun_prop) (hβ j) fun y hy ↦
      Set.mem_of_indicator_ne_zero (left_ne_zero_of_mul hy)
  have h_weight : ∑ j, ∫⁻ y, ‖β j y‖ₑ ^ 2 =
      ∫⁻ y, ‖φ y‖ₑ ^ 2 ∂volume.withDensity fun y ↦ A.indicator 1 y * ‖W y‖ₑ ^ 2 := by
    rw [← lintegral_finsetSum' _ fun j _ ↦ (hβ j).aestronglyMeasurable.enorm.pow_const 2,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
    simp [β, Set.indicator, apply_ite, mul_comm, mul_pow, euclidean_enorm_sq_eq_sum, mul_sum]
  refine (lintegral_congr h_columns).trans_le ?_
  grw [ProbabilityTheory.cond, lintegral_smul_measure, lintegral_finsetSum _ (by fun_prop),
    h_column, ← mul_sum, h_weight, lintegral_smul_measure, smul_eq_mul, smul_eq_mul, ← mul_assoc]

/-- Open-cell bound. For ρ ≥ B, 𝗀(Z(γ)) > 0, Box(ρ) meeting γBox(ρ): there are compact A, random
t ∈ 𝖴⁰H and n of mass ≤ `cellMass` with 𝔼‖∫_A φ(y) W(γty)W(ty)* dy‖² ≤ ∫|φ|² dn; almost
surely A contains the y ∈ Box(ρ) with R(γty) ≤ ρ. -/
lemma BesselSystem.open_cell {𝔰 B f ρ γ y} (X : BesselSystem 𝔰 B f) (hγ : 0 < gramDiscReal
  (realFrameGram γ)) (hy : y ∈ frameBox ρ) (hz : γ⁻¹ * y ∈ frameBox ρ) (hρ : B ≤ ρ) : ∃ A n m, ∃ t :
  U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) × (𝔰.middleGram (1 : ℂ)).besselU0 → _, IsCompact A ∧ Measurable t ∧
  IsL2Contraction m (volume.restrict A) n (fun (i, j) x y ↦
  X.W .full (γ * t x * y) i * conj (X.W .full (t x * y) j)) ∧ IsProbabilityMeasure m ∧
  IsFiniteMeasure n ∧ n.real .univ ≤ cellMass γ X.deg ρ (card X.I) ∧ ∀ᵐ x ∂m, t x ∈ besselU0 ⊔
  besselH ∧ ∀ y ∈ frameBox ρ, besselSize (γ * t x * y) ≤ ρ → y ∈ A := by
  obtain ⟨hB, _⟩ := X.eight_mul_rank_le, X.deg_pos; rw [cellMass]; choose h8 m h1 using show
    8 * (𝔰.ϱ + 1) ≤ ρ ∧ 𝔰.n ≤ ρ ∧ 1 ≤ ρ by simp at hB; grind
  have hZ a c := (norm_realFrameGram_le_mul ..).trans (by grw [hy a, hz c, ← sq])
  set Z := realFrameGram γ; set M := _ / gramDiscReal _
  obtain ⟨hγ', r⟩ := compact_cell_scale hγ m h1 hZ
  change M⁻¹ ≤ gramDiscReal Z at hγ'
  change ρ ≤ M at r
  clear_value M
  grw [r] at hZ h8 h1; have l Z a b :=
    mem_openCell_and_bounds_of_near (Z := Z) a h8 b le_rfl (mem_ball_self (by bound))
  obtain ⟨q, -, hO, z', -⟩ := le_self_pow₀ h1 (n := 9 * 𝔰.n) nofun, l _ hγ' hZ
  obtain ⟨s, u, k, v, j, e⟩ := le_self_pow₀ (h1.trans q) (n := 5) nofun,
    exists_eq_mul_gramSection_mul hO rfl
  have hT := (((hB.trans hρ).trans r).trans q).trans s
  have hP1 := (h1.trans q).trans s
  obtain ⟨A, Ω, hA, hΩ, h0, hv, hs, hβ3, hβ1⟩ := exists_tube hT
  obtain ⟨n, c, w, o, t, R⟩ := besselU0_sup_besselH_le_besselS
    (mul_mem_sup (unipotentOf_mem_besselU0 u) (toBesselH_mem k)), 𝔰.openCellConst_pos, toReal_pos h0
    hv, hA.measurableSet, le_self_pow₀ hP1 𝔰.ϱ.succ_ne_zero,
    X.tail.isBesselFunction .full
  have V := X.compact_cell_integral o (by bound) hs hβ1
  grw [(by bound : 2 ≤ M)] at V
  have T (x : _ × besselU0) := mul_mem
    (mul_mem_sup (unipotentOf_mem_besselU0 v) (toBesselH_mem (j * x.1⁻¹))) (mem_sup_left x.2⁻¹.2)
  refine' ⟨A, _, _, _, hA, by fun_prop, _, cond_isProbabilityMeasure_of_finite
    .., @smul_finite _ _ _ (isFiniteMeasure_withDensity (V.trans_lt (by finiteness)).ne) .., _,
    ae_cond_of_forall_mem (.prod .univ hΩ) fun x hx ↦ ⟨T x,
    (mul_left_surjective (x.2 * embedH x.1)).forall.2 fun z ↦ _⟩⟩
  · have hBP := (pow_le_pow_left₀ (le_trans (by positivity) hB) ((hρ.trans r).trans q) 5).trans t
    have harea : (Set.univ : Set (U (1 : Matrix 𝔰.κ 𝔰.κ ℂ))) ×ˢ Ω ⊆
        {ω | ‖ω.2.1.1.1‖ ≤ (((M ^ (9 * 𝔰.n)) ^ 5) ^ 𝔰.n) ^ 20} := by
      intro ω hω
      exact hs _ (by simpa using hβ3 _ hω.2 1 (by simp; exact hP1))
    have L := compact_cell_columns R hA n (fun x ↦ besselU0_sup_besselH_le_besselS (T x))
      (g := fun x ↦ gramSection Z * (x.2.1 * embedH x.1)⁻¹)
      (μ := ENNReal.ofReal (𝔰.openCellConst * (gramDiscReal Z / 2) ^ (𝔰.k - 1)) •
        volume.prod 𝔰.besselHaar₀) (S := .univ ×ˢ Ω) (by fun_prop)
      (K := ENNReal.ofReal ((((M ^ (9 * 𝔰.n)) ^ 5) ^ 𝔰.n) ^ (2000 * 𝔰.n ^ 2)) *
        (ENNReal.ofReal X.deg⁻¹ * card X.I))
      (fun β hβ i supp ↦ (lintegral_gramSection_integral_le (hT.trans t) (X.hasSchurBound _
        hBP) (half_pos hγ) (mem_openCell_and_bounds_of_near hγ' h8 hZ (s.trans t))
        hβ i (fun y hy ↦ hs _ (supp hy))).trans'
        (lintegral_mono_set harea))
    simpa [e, mul_assoc] using L
  all_goals try simp [*, mul_eq_top, real_def, not_le_of_gt, half_pos hγ]
  grw [V]; simp (disch := positivity) [field]; ring; gcongr <;> simp; finiteness
  simp [e, frameBox, mul_assoc, frameVector_mul, mem_sup_left, mem_sup_right]
  -- two frames: a point with bounded frame whose image under `gramSection Z` has bounded size is
  -- bounded
  grw [r, ← mul_assoc, besselSize_besselS_mul n]
  refine' fun h hy ↦ hβ3 _ hx.2 _ _
  rw [norm_embedH_mul]
  exact compact_cell_frame h8 h1 hγ' hO z' h hy

-- Adapted from grh-compact for this module tree. See THIRD_PARTY.md and third_party/grh-compact/NOTICE.
