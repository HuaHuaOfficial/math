import ResearchSupport.GRHSource.New.Columns.SizeEstimates
import ResearchSupport.GRHSource.New.Selmer.FitTwists
import ResearchSupport.GRHSource.New.Rows.LineCoordinates

/-! Twisted theta forms lie on one line. Explicit theta forms on U(W_j), whose coefficient vectors
are integral off the conductor and small when untwisted, are for every twist multiples of one
twist-free form, with squared ratio a product of Hecke L-value ratios and a power of the conductor's
norm, and this gives the number carrying the twist. The rank one case (the lift is a scalar of
square modulus an L-value), twisting on a square block and integral theta data are known. Related
work: T. Yang, Theta liftings and Hecke L-functions, 1997; Böcherer–Schmidt, p-adic measures
attached to Siegel modular forms, 2000; Harris–Li–Skinner, The Rallis inner product formula and
p-adic L-functions, 2005.

This file: Coefficient vectors are integral off the conductor and small when untwisted. -/

open RingHom ComplexConjugate Finset Fintype Ideal Matrix MvPolynomial NeZero Real Sum

variable {P} {D : Data P} (j : D.LiftIndex)

lemma Data.norm_mul_gProd_pow_mem_modulus {ϑ c} : ↑(ϑ.levelNorm * D.gProd ^ c) ∈ (D.𝔪 ϑ
  c).ideal := by with_unfolding_all simpa [← ϑ.Q.prod_coe_sort] using! mul_mem_mul_rev (pow_mem_pow
  (span_piGBar D ▸ mem_span_singleton.2 ⟨_, D.piGBar_mul_star.symm⟩) c) (prod_mem_prod fun _ _ ↦
  absNorm_mem _)

private lemma Data.lineCardCaps (D : Data P) (j : D.LiftIndex) :
    Fintype.card D.CarrierIndex ≤ D.n D.m ∧
    Fintype.card (Fin D.m) ≤ D.n D.m ∧
    Fintype.card D.CarrierIndex ≤ 2 * D.n D.m ∧
    Fintype.card (Fin D.m) ≤ 2 * D.n D.m ∧
    Fintype.card (Fin D.m) ≤ 40 * D.k ∧
    Fintype.card (Fin (j : ℕ)) ≤ 40 * D.k ∧
    Fintype.card D.CarrierIndex ≤ 40 * D.k ∧
    Fintype.card (BigIndex j) ≤ 40 * D.k ∧
    Fintype.card (LPlusIndex j) ≤ 40 * D.k := by
  have hN : 3 * D.m ≤ D.n D.m := by
    have hm := D.le_m
    have hK := D.k_pos
    have hr := D.r_add
    have ht : 3 ≤ D.t + 1 := by unfold Data.t; omega
    have hp := Nat.mul_le_mul_left D.m ht
    change 3 * D.m ≤ D.k + D.m * (D.t + 1)
    omega
  have hCarrier : Fintype.card D.CarrierIndex ≤ D.n D.m := by
    simp only [CarrierIndex, Fintype.card_sum, Fintype.card_fin]
    omega
  have hFin : Fintype.card (Fin D.m) ≤ D.n D.m := by
    simp only [Fintype.card_fin]
    omega
  have hCarrier2 : Fintype.card D.CarrierIndex ≤ 2 * D.n D.m := by omega
  have hFin2 : Fintype.card (Fin D.m) ≤ 2 * D.n D.m := by omega
  have hmk : 100 * D.m ≤ D.k := D.hundred_mul_m_le_k
  have hj : (j : ℕ) ≤ D.m := j.2.2
  have hr := D.r_add
  have hk := D.k_pos
  have hFinK : Fintype.card (Fin D.m) ≤ 40 * D.k := by
    simp only [Fintype.card_fin]
    omega
  have hSmallK : Fintype.card (Fin (j : ℕ)) ≤ 40 * D.k := by
    simp only [Fintype.card_fin]
    omega
  have hCarrierK : Fintype.card D.CarrierIndex ≤ 40 * D.k := by
    simp only [CarrierIndex, Fintype.card_sum, Fintype.card_fin]
    omega
  have hBigK : Fintype.card (BigIndex j) ≤ 40 * D.k := by
    simp only [BigIndex, PadIndex, FlatIndex, Fintype.card_sum, Fintype.card_fin, ↓card_rowIndex]
    omega
  have hLPlusK : Fintype.card (LPlusIndex j) ≤ 40 * D.k := by
    simp only [LPlusIndex, FlatIndex, CarrierIndex, Fintype.card_sum, Fintype.card_fin]
    omega
  exact ⟨hCarrier, hFin, hCarrier2, hFin2, hFinK, hSmallK, hCarrierK, hBigK, hLPlusK⟩

private lemma Data.lineArchMajorant (D : Data P) (φ σ : ℂ ≃+* ℂ) (n : ℕ) (H : ℤ)
    (g : n ≤ D.gProd)
    (d : n ≤ 31 * D.m * (Fintype.card (NumberField.InfinitePlace D.E) * (D.b₁ + D.b₂ + D.h + D.m * D.h)))
    (H₀ : 0 < H) (H₁ : H ≤ ((n : ℤ) ^ n) ^ 3) :
    ‖φ ((D.chosenGroupOrder : ℂ) * ((D.chosenGroupOrder : ℂ) * 1))‖ ^ 2 *
      (Real.exp (D.x ^ 30) *
        (Real.exp (D.x ^ 30) *
          (Real.exp D.x₁ * (1 : ℝ) * 1 * (Real.exp D.x₁ * (1 : ℝ) * 1) *
            (Real.exp D.x₁ * ↑(Fintype.card (GL D.CarrierIndex (D.untwistedModulus 2).ResRing)) *
              Real.sqrt (‖σ (H : ℂ)‖ ^ 2 * ((D.gProd ^ 9 : ℕ) : ℝ) ^
                (31 * D.m * (Fintype.card (NumberField.InfinitePlace D.E) * (D.b₁ + D.b₂ + D.h + D.m * D.h)))))))) ^ 2 ≤
      Real.exp ((D.r : ℝ) * D.B₀) := by
  have hσ : ‖σ (H : ℂ)‖ ≤ ((n : ℝ) ^ n) ^ 3 := by
    rw [map_intCast, Complex.norm_intCast, abs_of_pos (show (0 : ℝ) < H by exact_mod_cast H₀)]
    exact_mod_cast H₁
  have hn : ((n : ℝ) ^ n) ^ 3 ≤ ((D.gProd : ℝ) ^ n) ^ 3 := by
    exact_mod_cast Nat.pow_le_pow_left (Nat.pow_le_pow_left g n) 3
  grw [hσ.trans hn, card_eq_nat_card, card_GL_le, Modulus.card_resRing_le
    (levelModulus_ideal_le norm_mul_gProd_pow_mem_modulus), ← le_exp_of_log_le]
  all_goals simp [log_mul, ne, log_sqrt, pos, sqrt_eq_zero', ← pow_mul, twist_one_spec]
  grw [d]
  exact D.le_of_hasLogBound (e := by
    clear * - D
    try simp (disch := positivity) only [↓reduceIte, Bool.false_eq_true, Nat.cast_ofNat,
      Nat.cast_one, Nat.cast_zero, ← max_add_add_left, ← max_add_add_right,
      ← max_sub_sub_right, mul_max_of_nonneg, max_mul_of_nonneg, max_lt_iff]
    repeat' apply And.intro
    all_goals linarith only [(Data.c_ge (P := P)).1, (Data.c_ge (P := P)).2.1,
      (Data.c_ge (P := P)).2.2.1, D.scale.1, D.scale.2.1, D.scale.2.2.1,
      D.scale.2.2.2.1, D.scale.2.2.2.2])

private lemma Data.lineY_eq (D : Data P) (j : D.LiftIndex) (ϑ : D.TameChar)
    (u : Matrix D.CarrierIndex (BigIndex j) (D.untwistedModulus 2).ResRing)
    (i : D.LineChoice) (h : Gf D.E (BigIndex j)) (H : ℤ) (c₀ c₁ c₂ : ℂ) :
  let A := Classical.indefiniteDescription _ (exists_modKernel_neg_left (stdSpace D.E (Fin j)) (stdSpace D.E (BigIndex j)))
  let C : ℂ := D.chosenGroupOrder * D.chosenGroupOrder * c₂ * H * c₀ * conj c₁ * A.val
  let Y := star (C • lineMultiplier ϑ j (u, i) h)
  let F₀ (w : Gf D.E D.CarrierIndex) (v : Gf D.E (Fin D.m)) : ℂ :=
    c₀ * modKernelI (stdSpace D.E (Fin D.m)) (twistedChi ϑ j) 1 (unitModulus D.E) 1 1 (1, v) w
  let F₁ : ℂ := c₁ * modKernelI (stdSpace D.E (Fin j)) 1
    ((bigChar ϑ j)⁻¹ * WeilData.upsilonU1 ^ Fintype.card (BigIndex j)) (D.𝔪 ϑ 2)
    (conj ∘ Pi.single (inclMatrix _ (inl ∘ inr ∘ inl)) 1 <| (D.𝔪 ϑ 2).normNegOne • ·) 1 1 h
  let M (w : Gf D.E D.CarrierIndex) :=
    modKernelBilin (stdSpace D.E (LPlusIndex j)) (stdSpace D.E (BigIndex j))
      (bigChar ϑ j) (bigChar ϑ j) (D.𝔪 ϑ 2)
      (1, U.blockSumOne (1, U.blockSumOne (i.1.out, w))) (1, h) (lPlusDatum ϑ j u)
  Y = (D.chosenGroupOrder * (D.chosenGroupOrder * 1) : ℂ) • stdClassSum
    (Kf D.E D.CarrierIndex) fun w ↦ stdClassSum (Kf D.E (Fin D.m)) fun v ↦ star
    ((F₀ w v * conj F₁ : ℂ) • c₂ • M w ∘ (H • linePolyCoords j i)) := by
  intro A
  clear_value A
  rcases A with ⟨c, hc, E⟩
  intro C Y F₀ F₁ M
  ext l
  simp [Y, C, F₀, F₁, M, -Pi.single_apply, inv_mul_cancel_comm, ← Pi.evalAlgHom_apply ℂ _ l (_ • _),
    lineMultiplier, bigChar, E, carrierXi, mul_classSum,
    map_classSum, ↓← Int.cast_smul_eq_zsmul ℂ H, modKernelI] <;> ac_rfl

private lemma Data.lineDetRowsMul (D : Data P) (j : D.LiftIndex) (i : D.LineChoice)
    (A : Matrix D.FlatIndex D.FlatIndex D.E) (B : Matrix D.CarrierIndex D.CarrierIndex D.E) :
    detRows j i (D.shortRows i * Aᵀ) = fun (τ : D.Φ) (k : DetIndex j τ) ↦
      detRows j i (D.shortRows i) τ k *
      (fromBlocks (1 : Matrix (Fin (D.posRank j)) (Fin (D.posRank j)) ℂ) 0 0
        ((fromBlocks (1 : Matrix (Fin (2 * D.m + (D.m - j))) (Fin (2 * D.m + (D.m - j))) D.E) 0 0
          (fromBlocks A 0 0 B)).map (Φ τ)))ᵀ := by
  funext τ k
  apply Matrix.ext
  intro x y
  rcases k with k | k <;> rcases y with y | y | y | y <;>
    simp [detRows, Matrix.mul_apply, inclMatrix] <;> split <;> simp [eq_comm]

private lemma Data.lineTransport (D : Data P) (j : D.LiftIndex) (ϑ : D.TameChar)
    (u : Matrix D.CarrierIndex (BigIndex j) (D.untwistedModulus 2).ResRing)
    (i : D.LineChoice) (h : Gf D.E (BigIndex j)) (H : ℤ) (w : Gf D.E D.CarrierIndex) (c₂ : ℂ)
    (A : U (1 : Matrix D.FlatIndex D.FlatIndex D.E))
    (B : U (1 : Matrix D.CarrierIndex D.CarrierIndex D.E))
    (C : U (1 : Matrix (BigIndex j) (BigIndex j) D.E)) :
    let a : Gf D.E (LPlusIndex j) := U.blockSumOne (1, U.blockSumOne (i.1.out, w))
    let b : U (1 : Matrix (LPlusIndex j) (LPlusIndex j) D.E) := U.blockSumOne (1, U.blockSumOne (A, B))
    let M := modKernelBilin (stdSpace D.E (LPlusIndex j)) (stdSpace D.E (BigIndex j))
      (bigChar ϑ j) (bigChar ϑ j) (D.𝔪 ϑ 2) (1, a) (1, h) (lPlusDatum ϑ j u)
    let ξ := fun l ↦ star (c₂ * modKernelI (stdSpace D.E (LPlusIndex j))
      (bigChar ϑ j) (bigChar ϑ j) (D.𝔪 ϑ 2) (lPlusDatum ϑ j u)
      (H • linePolyCoords j i (D.shortRows i * A.1.1ᵀ) l)
      (1, (stdSpace D.E (LPlusIndex j)).embFin b * a) ((stdSpace D.E (BigIndex j)).embFin C * h))
    (stdSpace D.E (BigIndex j)).weightRep (untwistedAuxPair j).colsPlus 0 C⁻¹ ξ =
      star (c₂ • M ∘ (H • linePolyCoords j i)) := by
  intro a b M ξ
  have eb := (@hasWeight_liftChar _ D ϑ j).mul_upsilonU1_pow (bigCharExp j)
  apply star_injective ((map_weightRep conj ..).trans _); ext
  simp [ξ, a, b, M, weylRep, mulVec_eq_sum, RingHom.comp, @starRingEnd_apply D.E, ← modKernelBilin_apply,
    -zsmul_eq_mul, mul_left_comm _ c₂, ← mul_sum, ← smul_sum, -coe_units_inv]
  simp_rw [← smul_eq_mul (schur ..), ← map_smul, ← map_sum]
  have hstack := congrArg (stackedDetProd (posEquiv j)) (D.lineDetRowsMul j i A.1.1 B.1.1)
  have hKernel (Q : MvPolynomial (NumberField.InfinitePlace D.E × BigIndex j × LPlusIndex j) ℂ) :=
    modKernel_embFin_mul (L := LPlusIndex j) (N := BigIndex j) eb eb (D.𝔪 ϑ 2)
      (lPlusDatum ϑ j u) Q b C a h
  simp only [modKernelI, ← modKernelBilin_apply] at hKernel
  rw [hKernel]
  erw [twoSidedSubst_firstColsCoord _ _
    (.trans (congrArg (twoSidedSubst (fun τ ↦ C⁻¹.1.1.map (Φ τ))
      (fun τ ↦ fromBlocks (1 : Matrix (Fin (D.posRank j)) (Fin (D.posRank j)) ℂ) 0 0
        (b.1.1.map (Φ τ)))) hstack)
      (twoSidedSubst_stackedDetProd _ (detRows j i (D.shortRows i)) ..))]
  simp [← modKernelBilin_apply, ← map_det, mul_pow, ← card_detIndex_add_bigCharExp,
    add_assoc, -card_sum, ← mapMatrix_apply] <;> field_simp [prod_ne_zero_iff]
  rw [star_trivial H, mul_comm (H : ℂ) c₂]

private lemma Data.linePadic (D : Data P) (j : D.LiftIndex) :
  let N := Classical.indefiniteDescription _ (exists_denom_linePolyCoords j)
  let Z := Classical.indefiniteDescription _ N.property.2
  let A₀ := Classical.indefiniteDescription _ (exists_modKernel_integral_bound (Fin D.m) D.CarrierIndex D 0)
  let A₁ := Classical.indefiniteDescription _ (exists_modKernel_integral_bound (Fin j) (BigIndex j) D 0)
  let A₂ := Classical.indefiniteDescription _ (exists_modKernel_integral_bound (LPlusIndex j) (BigIndex j) D N.val)
  let A := Classical.indefiniteDescription _ (exists_modKernel_neg_left (stdSpace D.E (Fin j)) (stdSpace D.E (BigIndex j)))
  let C : ℂ := D.chosenGroupOrder * D.chosenGroupOrder * A₂.val * Z.val * A₀.val * conj A₁.val * A.val
  C ≠ 0 ∧ ∀ i ϑ h, let y := star (C • lineMultiplier ϑ j i h);
    ∀ p [Fact p.Prime] [PadicPlace p], p.Coprime ϑ.levelNorm →
      weylGauge _ 0 h y ≤ 1 := by
  intro N Z A₀ A₁ A₂ A
  clear_value A₂ A₁ A₀ Z N
  intro C
  rcases N with ⟨n, d, _⟩
  rcases Z with ⟨H, H₀, H₁, hQ⟩
  rcases A₀ with ⟨c₀, hc₀, K₀⟩
  rcases A₁ with ⟨c₁, hc₁, K₁⟩
  rcases A₂ with ⟨c₂, hc₂, K₂⟩
  have hc : ‖A.val‖ = 1 := A.property.1
  obtain ⟨hCarrier, hFin, hCarrier2, hFin2, hFinK, hSmallK, hCarrierK, hBigK, hLPlusK⟩ :=
    D.lineCardCaps j
  refine ⟨by simp [C, ne] <;> grind [norm_zero], ?_⟩
  intro ⟨u, i⟩ ϑ h Y
  obtain ⟨⟨hL, hY⟩, e⟩ := (Space.exists_short_basis_stdSpace P.cycloConductor_mem_different
    i.1.out).choose_spec, let b := (@hasWeight_liftChar _ D ϑ j).mul_upsilonU1_pow (bigCharExp
      j); PProd.mk b (b.inv.mul_upsilonU1_pow (Fintype.card (BigIndex j)))
  specialize K₀ (unitModulus _) ϑ.levelNorm 1 (twistedChi_hasWeight ϑ j) .one ⟨⟩ (by simp) 1
  specialize K₁ _ ϑ.levelNorm (conj ∘ Pi.single (inclMatrix _ (inl ∘ inr ∘ inl)) 1 <|
    (D.𝔪 ϑ 2).normNegOne • ·) .one e.2 norm_mul_gProd_pow_mem_modulus (by simp [apply_ite]) 1 1
  specialize K₂ _ _ (lPlusDatum ϑ j u) e.1 e.1 norm_mul_gProd_pow_mem_modulus fun _ ↦
    ite_mem.2 ⟨fun _ ↦ sum_mem fun _ _ _ _ _ ι ↦ ((ι.compAddChar _).norm_apply _).le, by simp⟩
  let F₀ (w : Gf D.E D.CarrierIndex) (v : Gf D.E (Fin D.m)) : ℂ :=
    c₀ * modKernelI (stdSpace D.E (Fin D.m)) (twistedChi ϑ j) 1 (unitModulus D.E) 1 1 (1, v) w
  let F₁ : ℂ := c₁ * modKernelI (stdSpace D.E (Fin j)) 1
    ((bigChar ϑ j)⁻¹ * WeilData.upsilonU1 ^ Fintype.card (BigIndex j)) (D.𝔪 ϑ 2)
    (conj ∘ Pi.single (inclMatrix _ (inl ∘ inr ∘ inl)) 1 <| (D.𝔪 ϑ 2).normNegOne • ·) 1 1 h
  let M (w : Gf D.E D.CarrierIndex) :=
    modKernelBilin (stdSpace D.E (LPlusIndex j)) (stdSpace D.E (BigIndex j))
      (bigChar ϑ j) (bigChar ϑ j) (D.𝔪 ϑ 2)
      (1, U.blockSumOne (1, U.blockSumOne (i.1.out, w))) (1, h) (lPlusDatum ϑ j u)
  have hYeq : Y = (D.chosenGroupOrder * (D.chosenGroupOrder * 1) : ℂ) • stdClassSum
      (Kf D.E D.CarrierIndex) fun w ↦ stdClassSum (Kf D.E (Fin D.m)) fun v ↦ star
      ((F₀ w v * conj F₁ : ℂ) • c₂ • M w ∘ (H • linePolyCoords j i)) :=
    D.lineY_eq j ϑ u i h H c₀ c₁ c₂
  intro p _ _ hp
  refine (congrArg (fun x ↦ weylGauge (untwistedAuxPair j).colsPlus 0 h x) hYeq).le.trans ?_
  iterate 2
    apply weylGauge_classSum_le_one _ (card_classAut_dvd_chosenGroupOrder
      (by first | exact hCarrier2 | exact hFin2) le_rfl)
    intro
  rename_i w v; let ι := ιₚ.comp conj
  choose γ hγ _ using fun {n} [Fintype n] ↦ (exists_mul_mem_integralAbove p · 1 (stdSpace D.E n))
  erw [one_smul, star_smul, weylGauge_smul]; use mul_le_one₀ (by
    simpa [F₀, F₁, modKernel_embFin_mul (twistedChi_hasWeight ..) .one, by simpa using
      (modKernel_embFin_mul (L := Fin j) .one e.2 · · 1 1 (γ h)
      1)] using! norm_mul_le_of_le
     (@(K₀ ((stdSpace D.E (Fin D.m)).embFin (γ v) * v)
       ((stdSpace D.E D.CarrierIndex).embFin (γ w) * w) (by simp)).1 p _ ⟨ι⟩ hp (hγ v) (hγ w)
       (by simp))
     ((K₁ ((stdSpace D.E (BigIndex j)).embFin (γ h) * h) (by simp)).1 _
       hp (by simp) (hγ h) (by simp))) (norm_nonneg _) ?_
  erw [← D.lineTransport j ϑ u i h H w c₂ (γ i.1.out) (γ w) (γ h), ← weylGauge_embFin,
    Representation.self_inv_apply, weylGauge_le_one_iff _ (hγ _)]
  use fun l ↦ @(K₂ _ _ _ (hQ i (D.shortRows i * (γ i.1.out).1.1ᵀ) l).1).1 p _ ⟨ι⟩ hp
    (sum_mem_integralAbove 1 1 (by simp) (sum_mem_integralAbove _ _ (hγ i.1.out) (hγ w))) (hγ h)
    ((hQ ..).2 _ fun τ x y ↦ let σ := ι.comp (Φ τ); by simpa [← Matrix.map_mul,
      shortRows, ← transpose_mul, mul_assoc, Function.comp_def] using! ((adeleExtension_mem_intGL σ
      (hγ i.1.out)).isIntMatrix.mul (N :=
      .map _ (adeleExtension σ)) (norm_adeleExtension_le_one _ <| hL · ·) y x))

private lemma Data.lineArch (D : Data P) (j : D.LiftIndex) :
  let N := Classical.indefiniteDescription _ (exists_denom_linePolyCoords j)
  let Z := Classical.indefiniteDescription _ N.property.2
  let A₀ := Classical.indefiniteDescription _ (exists_modKernel_integral_bound (Fin D.m) D.CarrierIndex D 0)
  let A₁ := Classical.indefiniteDescription _ (exists_modKernel_integral_bound (Fin j) (BigIndex j) D 0)
  let A₂ := Classical.indefiniteDescription _ (exists_modKernel_integral_bound (LPlusIndex j) (BigIndex j) D N.val)
  let A := Classical.indefiniteDescription _ (exists_modKernel_neg_left (stdSpace D.E (Fin j)) (stdSpace D.E (BigIndex j)))
  let C : ℂ := D.chosenGroupOrder * D.chosenGroupOrder * A₂.val * Z.val * A₀.val * conj A₁.val * A.val
  ∀ i ϑ h, let y := star (C • lineMultiplier ϑ j i h);
    ϑ.Q = ∅ → ∀ φ : ℂ ≃+* ℂ, weylNormSq (φ ∘ y) ≤ .exp (D.r * D.B₀) := by
  intro N Z A₀ A₁ A₂ A
  clear_value A₂ A₁ A₀ Z N
  intro C
  rcases N with ⟨n, d, _⟩
  rcases Z with ⟨H, H₀, H₁, hQ⟩
  rcases A₀ with ⟨c₀, hc₀, K₀⟩
  rcases A₁ with ⟨c₁, hc₁, K₁⟩
  rcases A₂ with ⟨c₂, hc₂, K₂⟩
  grw [(card_detIndex j _).2, sum_const, smul_eq_mul] at d
  have g := d.trans (D.nat_le_of_hasLogBound (B := D.gProd) (e := by
    clear * - D
    try simp (disch := positivity) only [↓reduceIte, Bool.false_eq_true, Nat.cast_ofNat,
      Nat.cast_one, Nat.cast_zero, ← max_add_add_left, ← max_add_add_right,
      ← max_sub_sub_right, mul_max_of_nonneg, max_mul_of_nonneg, max_lt_iff]
    repeat' apply And.intro
    all_goals linarith only [(Data.c_ge (P := P)).1, (Data.c_ge (P := P)).2.1,
      (Data.c_ge (P := P)).2.2.1, D.scale.1, D.scale.2.1, D.scale.2.2.1,
      D.scale.2.2.2.1, D.scale.2.2.2.2]))
  obtain ⟨hCarrier, hFin, hCarrier2, hFin2, hFinK, hSmallK, hCarrierK, hBigK, hLPlusK⟩ :=
    D.lineCardCaps j
  intro ⟨u, i⟩ ϑ h Y
  obtain ⟨⟨hL, hY⟩, e⟩ := (Space.exists_short_basis_stdSpace P.cycloConductor_mem_different
    i.1.out).choose_spec, let b := (@hasWeight_liftChar _ D ϑ j).mul_upsilonU1_pow (bigCharExp
      j); PProd.mk b (b.inv.mul_upsilonU1_pow (Fintype.card (BigIndex j)))
  specialize K₀ (unitModulus _) ϑ.levelNorm 1 (twistedChi_hasWeight ϑ j) .one ⟨⟩ (by simp) 1
  specialize K₁ _ ϑ.levelNorm (conj ∘ Pi.single (inclMatrix _ (inl ∘ inr ∘ inl)) 1 <|
    (D.𝔪 ϑ 2).normNegOne • ·) .one e.2 norm_mul_gProd_pow_mem_modulus (by simp [apply_ite]) 1 1
  specialize K₂ _ _ (lPlusDatum ϑ j u) e.1 e.1 norm_mul_gProd_pow_mem_modulus fun _ ↦
    ite_mem.2 ⟨fun _ ↦ sum_mem fun _ _ _ _ _ ι ↦ ((ι.compAddChar _).norm_apply _).le, by simp⟩
  let F₀ (w : Gf D.E D.CarrierIndex) (v : Gf D.E (Fin D.m)) : ℂ :=
    c₀ * modKernelI (stdSpace D.E (Fin D.m)) (twistedChi ϑ j) 1 (unitModulus D.E) 1 1 (1, v) w
  let F₁ : ℂ := c₁ * modKernelI (stdSpace D.E (Fin j)) 1
    ((bigChar ϑ j)⁻¹ * WeilData.upsilonU1 ^ Fintype.card (BigIndex j)) (D.𝔪 ϑ 2)
    (conj ∘ Pi.single (inclMatrix _ (inl ∘ inr ∘ inl)) 1 <| (D.𝔪 ϑ 2).normNegOne • ·) 1 1 h
  let M (w : Gf D.E D.CarrierIndex) :=
    modKernelBilin (stdSpace D.E (LPlusIndex j)) (stdSpace D.E (BigIndex j))
      (bigChar ϑ j) (bigChar ϑ j) (D.𝔪 ϑ 2)
      (1, U.blockSumOne (1, U.blockSumOne (i.1.out, w))) (1, h) (lPlusDatum ϑ j u)
  have hYeq : Y = (D.chosenGroupOrder * (D.chosenGroupOrder * 1) : ℂ) • stdClassSum
      (Kf D.E D.CarrierIndex) fun w ↦ stdClassSum (Kf D.E (Fin D.m)) fun v ↦ star
      ((F₀ w v * conj F₁ : ℂ) • c₂ • M w ∘ (H • linePolyCoords j i)) :=
    D.lineY_eq j ϑ u i h H c₀ c₁ c₂
  intro hψ φ
  refine (congrArg (fun x ↦ weylNormSq (φ ∘ x)) hYeq).le.trans ?_
  let σ := starRingAut.trans φ
  have hq : ϑ.levelNorm = 1 := by simp [Data.TameChar.levelNorm, hψ]
  have hK₀ (w : Gf D.E D.CarrierIndex) (v : Gf D.E (Fin D.m)) (α : ℂ ≃+* ℂ) :
      ‖α (F₀ w v)‖ ≤ Real.exp D.x₁ * (1 : ℝ) * 1 := by
    exact (K₀ v w (by simp)).2 hFinK hCarrierK (Nat.zero_le _) hq α 1 1 (by simp) (by simp)
  have hK₁ (α : ℂ ≃+* ℂ) : ‖α F₁‖ ≤ Real.exp D.x₁ * (1 : ℝ) * 1 := by
    exact (K₁ h (by simp)).2 hSmallK hBigK (Nat.zero_le _) hq α 1 1
      (fun γ x ↦ by simp [Function.comp_apply, Pi.single_apply, apply_ite] <;> split <;> norm_num) (by simp)
  have hK₁conj : ‖σ (conj F₁)‖ ≤ Real.exp D.x₁ * (1 : ℝ) * 1 := by
    have he := hK₁ (starRingAut.trans σ)
    change ‖σ (conj F₁)‖ ≤ _ at he
    exact he
  grw (transparency := default) [weylNormSq_comp_smul, (sqrt_le_iff.1 (sqrt_weylNormSq_classSum_le
    φ fun u ↦ sqrt_weylNormSq_classSum_le _ fun v ↦ sqrt_weylNormSq_le_of_dual σ fun w k ↦ by
  simp_rw [dotProduct_smul, dotProduct, Function.comp, ← smul_eq_mul (w _), ← map_smul, ← map_sum]
  rw [smul_eq_mul, map_mul, map_mul]
  refine norm_mul_le_of_le (norm_mul_le_of_le (hK₀ u v σ) hK₁conj) ((K₂ _ _ _ ?_).2 hLPlusK hBigK g ?_ σ _ _ (fun σ
    _ ↦ by rw [lPlusDatum]; split; simpa using! norm_sum_le_of_le univ fun _ _ ↦
    ((σ.toRingHom.compAddChar _).norm_apply _).le; simp) fun z hz ↦ by
    specialize k ((H : ℂ) • eval z ∘ linePolyCoords j i); grw (transparency :=
      default) [weylNormSq_comp_smul, (weylNormSq_linePolyCoords_le j _ _ σ z).2 ⟨fun τ a b ↦
      (hY (.comp σ (Φ τ)) ..).trans
        (by simpa using D.le_of_hasLogBound (e := by
          clear * - D
          try simp (disch := positivity) only [↓reduceIte, Bool.false_eq_true, Nat.cast_ofNat,
            Nat.cast_one, Nat.cast_zero, ← max_add_add_left, ← max_add_add_right,
            ← max_sub_sub_right, mul_max_of_nonneg, max_mul_of_nonneg, max_lt_iff]
          repeat' apply And.intro
          all_goals linarith only [(Data.c_ge (P := P)).1, (Data.c_ge (P := P)).2.1,
            (Data.c_ge (P := P)).2.2.1, D.scale.1, D.scale.2.1, D.scale.2.2.1,
            D.scale.2.2.2.1, D.scale.2.2.2.2])), hz⟩, (card_detIndex j
      _).2] at k; simpa [dotProduct] using k;
     exact_mod_cast (show (1 : ℕ) ≤ D.gProd ^ 9 from
       one_le_pow₀ (NeZero.one_le (n := D.gProd)))) <;> simp +contextual
    [smul_sum, smul_comm (_ ^ n), -aeval_eq_bind₁, apply_ite, *,
    -zsmul_eq_mul, ↓card_rowIndex] <;> clear * - <;> grind)).2]
  clear * - g d H₀ H₁ hCarrier hFin σ
  repeat grw [D.card_stdClasses_le_exp (n := D.CarrierIndex) principalLevel_le_Kf hCarrier,
    D.card_stdClasses_le_exp (n := Fin D.m) principalLevel_le_Kf hFin]
  have hNormCast : ‖σ (H : ℂ)‖ = (H : ℝ) := by
    rw [map_intCast, Complex.norm_intCast, abs_of_nonneg (show (0 : ℝ) ≤ H by exact_mod_cast H₀.le)]
  have d' : n ≤ 31 * D.m *
      (Fintype.card (NumberField.InfinitePlace D.E) * (D.b₁ + D.b₂ + D.h + D.m * D.h)) := by
    simpa only [Finset.card_univ] using! d
  simpa only [hNormCast, Nat.cast_one, Nat.cast_pow] using! D.lineArchMajorant φ σ n H g d' H₀ H₁

/-- One c ≠ 0, depending on j, makes every y = conj(c·`Data.lineMultiplier` ϑ j i h) integral at h
(`weylGauge` ≤ 1) for all ι: ℂ → ℂ_p, p prime to N(Q); if Q = ∅, all Aut(ℂ)-conjugates have squared
norm ≤ exp(rB₀).

Twisted theta forms lie on one line. -/
lemma Data.lineMultiplier_integral_and_small : ∃ c ≠ (0 : ℂ), ∀ i ϑ h, let y := star (c •
    lineMultiplier ϑ j i h); (∀ p [Fact p.Prime] [PadicPlace p], p.Coprime ϑ.levelNorm →
    weylGauge _ 0 h y ≤ 1) ∧ (ϑ.Q = ∅ → ∀ φ : ℂ ≃+* ℂ, weylNormSq (φ ∘ y) ≤ .exp (D.r * D.B₀)) := by
  have hP := D.linePadic j
  have hA := D.lineArch j
  exact ⟨_, hP.1, fun i ϑ h ↦ ⟨hP.2 i ϑ h, hA i ϑ h⟩⟩

-- Adapted from grh-compact for this module tree. See THIRD_PARTY.md and third_party/grh-compact/NOTICE.
