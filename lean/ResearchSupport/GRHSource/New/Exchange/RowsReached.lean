import ResearchSupport.GRHSource.New.Exchange.SteepParameters
import ResearchSupport.GRHSource.New.Exchange.TriangleArrows

/-! Every row pairs with a restriction of explicit level. Every nonzero form of level g on the
indefinite U(Y_0) pairs nontrivially with the restriction of a real translate of a form on a unitary
group of rank one more, descended from a definite group at a principal level of explicit depth, so
the construction of crude rows reaches all rows. Nonvanishing periods via Poincaré series of deep
level and restriction results of Burger–Sarnak type are known. Related work: Prasad–Schulze-Pillot,
Generalised form of a conjecture of Jacquet, 2008; Harris, Testing rationality of coherent
cohomology of Shimura varieties, 2014; Muić, Fourier coefficients of automorphic forms and
integrable discrete series, 2015.

This file: Descent chain is the transpose of the lift chain, hence onto. Form orthogonal to
restrictions of explicit deep level from rank one more vanishes. -/

open ComplexConjugate Finset Matrix MeasureTheory Space Submodule U

private lemma rowsReachedBoundNatLE {P} (D : Data P) {A B : ℕ} {l l' : ℝ}
    [D.HasLogUpper (A : ℝ) l] [D.HasLogLower (B : ℝ) l']
    (e : l < l' := by
      clear * - D
      try simp (disch := positivity) only [↓reduceIte, Bool.false_eq_true, Nat.cast_ofNat,
        Nat.cast_one, Nat.cast_zero, ← max_add_add_left, ← max_add_add_right,
        ← max_sub_sub_right, mul_max_of_nonneg, max_mul_of_nonneg, max_lt_iff]
      repeat' apply And.intro
      all_goals linarith only [(Data.c_ge (P := P)).1, (Data.c_ge (P := P)).2.1,
        (Data.c_ge (P := P)).2.2.1, D.scale.1, D.scale.2.1, D.scale.2.2.1,
        D.scale.2.2.2.1, D.scale.2.2.2.2]) : A ≤ B := D.nat_le_of_hasLogBound e

private lemma rowsReachedBoundReal {P} (D : Data P) {F G l l' : ℝ}
    [D.HasLogUpper F l] [D.HasLogLower G l']
    (e : l < l' := by
      clear * - D
      try simp (disch := positivity) only [↓reduceIte, Bool.false_eq_true, Nat.cast_ofNat,
        Nat.cast_one, Nat.cast_zero, ← max_add_add_left, ← max_add_add_right,
        ← max_sub_sub_right, mul_max_of_nonneg, max_mul_of_nonneg, max_lt_iff]
      have hX : 0 < D.logX := by
        linarith only [(Data.c_ge (P := P)).1, D.scale.1, D.scale.2.1]
      have hX₁ : 0 < D.logX₁ := by linarith only [hX, D.scale.2.2.1]
      have hB : 0 < D.logB := by linarith only [hX₁, D.scale.2.2.2.1]
      have hBX : 0 ≤ D.logB + D.logX := add_nonneg hB.le hX.le
      try simp only [zero_add, add_zero, max_eq_left hBX, max_eq_right hBX, max_self]
      repeat' apply And.intro
      all_goals linarith only [(Data.c_ge (P := P)).1, (Data.c_ge (P := P)).2.1,
        (Data.c_ge (P := P)).2.2.1, D.scale.1, D.scale.2.1, D.scale.2.2.1,
        D.scale.2.2.2.1, D.scale.2.2.2.2]) : F ≤ G := D.le_of_hasLogBound e

private lemma rowsReachedBoundNatLT {P} (D : Data P) {A B : ℕ} {l l' : ℝ}
    [D.HasLogUpper (A : ℝ) l] [D.HasLogLower (B : ℝ) l']
    (e : l < l' := by
      clear * - D
      try simp (disch := positivity) only [↓reduceIte, Bool.false_eq_true, Nat.cast_ofNat,
        Nat.cast_one, Nat.cast_zero, ← max_add_add_left, ← max_add_add_right,
        ← max_sub_sub_right, mul_max_of_nonneg, max_mul_of_nonneg, max_lt_iff]
      repeat' apply And.intro
      all_goals linarith only [(Data.c_ge (P := P)).1, (Data.c_ge (P := P)).2.1,
        (Data.c_ge (P := P)).2.2.1, D.scale.1, D.scale.2.1, D.scale.2.2.1,
        D.scale.2.2.2.1, D.scale.2.2.2.2]) : A < B := D.nat_lt_of_hasLogBound e

/-- For i ≤ m, let U be the lift of y from node (0, 0) to (0, i), each step weighted by
`Data.triangleOrder`, and ι_b = `Data.iotaPlus`. Then ∫ι_iφ·U = ∫ι₀φ·y for all φ; if i ≠ 0, U and
all ι_{i−1}φ have principal level `Data.triangleModulus`. -/
lemma Data.iotaPlus_adjoint_weightedChain {P} (D : Data P) z ϑ {i} (h : i ≤ D.m) y
    : let U := weightedChain (triangleOrder z) (D.triLift z) ϑ 0 i y; let ι := iotaPlus ϑ z
    (i ≠ 0 → (∀ φ u, (triangleModulus z ϑ).reductionK₀ u = 1 → formRep _ _ u.1 (ι (i - 1) φ) = ι _
      φ) ∧ ∀ u, (triangleModulus z ϑ).reductionK₀ u = 1 → formRep _ _ u.1 U = U) ∧ ∀ φ, ∫ g, ι i φ
      g * U g ∂(D.gridSpace ..).quotMeasure = ∫ g, ι 0 φ g * y g ∂(D.gridSpace ..).quotMeasure := by
   induction' i with i ih; tauto; have e := isEdgeFamily_grid id false (z := z) rfl bot_le
   simp only [(iotaPlus.eq_1 ..).trans (ite_eq_left h), i.succ_sub_one, ← ih (by omega)]
   refine ⟨fun _ ↦ ⟨fun _ u k ↦ ?_, fun u k ↦ ?_⟩, fun _ ↦ by erw [LinearMap.smul_apply, ← map_smul,
     e.isArrow_modDatum.1.integral_mul_formLift_swap e.isArrow_modDatum.2]; congr! 2; apply
     mul_right_comm⟩ <;> erw [LinearMap.map_smul]
     <;> [erw [e.isArrow_modDatum.2.formRep_formLift_of_eq_smul (pairWeil_modDatum_Kf _ _ _ _ _
     u 1 ..)]; erw [e.isArrow_modDatum.1.formRep_formLift_of_eq_smul (pairWeil_modDatum_Kf (k := 1)
     ..)]] <;> simp <;> erw [(gridChar_hasWeight ..).apply_det_eq_charOfTamePart _, k] <;> cases
     z <;> simp <;> first | rfl | use ((auxPair ..).tame_eq_one · <| places_levelModulus.ge.mt ·)

/-- The untwisted descent `Data.iotaPlus` from Z_{m,0} to Z_{0,0} (nodes (0, m) and (0, 0) of the
grid Z, `Data.gridSpace`) is onto on forms of principal level
`Data.gridLevelGen`. -/
lemma Data.gridLevelForms_eq_map_iotaPlus {P} (D : Data P) : D.gridLevelForms 0 = (D.gridLevelForms
  _).map (D.iotaPlus 1 _ 0) := have : Module.Finite ℂ (D.gridLevelForms D.m) := (finite_levelSpace
    (isConjKernelPair_gridKernel (by simp) _).1 ⟨_, isOpen_principalLevel Fact.out⟩)
  (sup_orthogonal_inf_of_hasOrthogonalProjection
    (K₁ := (D.gridLevelForms _).map (D.iotaPlus 1 _ 0)) (K₂ := D.gridLevelForms 0)
    (map_le_iff_le_comap.2 fun _ _ ⟨k, h⟩ ↦
    (((D.iotaPlus_adjoint_weightedChain _ 1 (rowsReachedBoundNatLE D) 0).1 one_ne_zero).1 _ ⟨k,
    h.1⟩ ((Modulus.mem_principalLevel_iff gridModulus_one_ideal _).1 h)).trans
    (by simp))).symm.trans (sup_of_le_left (bot_le.trans' fun z ⟨hz, hy⟩ ↦ by
    let y : triBase .. := ⟨conjForm (isConjKernelPair_gridKernel (by simp) true).2 z,
      mem_levelSpace_formRep_iff.2 (by simp [mem_levelSpace_formRep_iff.1 hy · ·])⟩; have ⟨L, H⟩ :=
      D.iotaPlus_adjoint_weightedChain true 1 le_rfl y; rw [iotaPlus] at H; simp at H
    exact Subtype.ext (star_eq_zero.1
      congr($((exists_isTriangle ..).choose_spec.eq_zero_of_weightedChain _ 0 (by omega) y
      (inner_self_eq_zero.1 ((H (conjForm (isConjKernelPair_gridKernel (by simp) false).2 _)).trans
      (congr(integral _ $(mul_comm ..)).trans (inner_eq_zero_symm.1 (hz _ ⟨_,
      mem_levelSpace_formRep_iff.2 fun k h g ↦ congrArg (star <| · g) ((L NeZero.out).2 ⟨k,
      h.1⟩ ((Modulus.mem_principalLevel_iff gridModulus_one_ideal _).1 h)), rfl⟩)))))).1))))

open Norms.L2Operator

attribute [-simp] MulMemClass.coe_mul Subgroup.coe_mul

attribute [local simp] prod_eq_zero_iff prod_pos dsKernel abs_of_pos typeKernel mul_assoc ne_of_gt

private lemma rowsReachedScalarTail {β m R : ℝ} {k A N f : ℕ}
    (hβ : 16 ≤ β) (hR : 0 ≤ R) (hRβ : R ≤ β) (hA : 1 ≤ A) (hk : k ≤ A)
    (hN : N ≤ A) (hm : β ^ (20 * A * (f + 1)) ≤ m) :
    (8 * R ^ k * (2 : ℝ) ^ (2 * A)) ^ f ≤ m / (16 * β) / (β ^ N * (2 * β) ^ (3 * A)) ^ f := by
  have bpos : 0 < β := lt_of_lt_of_le (by norm_num) hβ
  have h1 : 1 ≤ β := le_trans (by norm_num) hβ
  have h2 : 2 ≤ β := le_trans (by norm_num) hβ
  have h8 : 8 ≤ β := le_trans (by norm_num) hβ
  have h16 : 16 * β ≤ β ^ 2 := by
    simpa only [pow_two] using mul_le_mul_of_nonneg_right hβ bpos.le
  have hbb : 2 * β ≤ β ^ 2 := by
    simpa only [pow_two] using mul_le_mul_of_nonneg_right h2 bpos.le
  have h1R : R ^ k ≤ β ^ A :=
    (pow_le_pow_left₀ hR hRβ k).trans (pow_le_pow_right₀ h1 hk)
  have h2R : (2 : ℝ) ^ (2 * A) ≤ β ^ (2 * A) :=
    pow_le_pow_left₀ (by norm_num) h2 _
  have hu : 8 * R ^ k * (2 : ℝ) ^ (2 * A) ≤ β ^ (4 * A) := calc
    _ ≤ β * β ^ A * β ^ (2 * A) := by
      exact mul_le_mul (mul_le_mul h8 h1R (pow_nonneg hR k) bpos.le)
        h2R (by positivity) (by positivity)
    _ = β ^ (1 + A + 2 * A) := by rw [pow_add, pow_add, pow_one]
    _ ≤ _ := pow_le_pow_right₀ h1 (by omega)
  have hv : β ^ N * (2 * β) ^ (3 * A) ≤ β ^ (7 * A) := calc
    _ ≤ β ^ A * (β ^ 2) ^ (3 * A) :=
      mul_le_mul (pow_le_pow_right₀ h1 hN) (pow_le_pow_left₀ (by positivity) hbb _)
        (by positivity) (by positivity)
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega
  have hexp : (4 * A) * f + (7 * A) * f + 2 ≤ 20 * A * (f + 1) := calc
    _ = 11 * (A * f) + 2 := by ring
    _ ≤ 20 * (A * f) + 20 * A := by omega
    _ = _ := by ring
  apply (le_div_iff₀ (pow_pos (by positivity) f)).2
  apply (le_div_iff₀ (by positivity)).2
  calc
    _ ≤ (β ^ (4 * A)) ^ f * (β ^ (7 * A)) ^ f * β ^ 2 := by
      exact mul_le_mul
        (mul_le_mul (pow_le_pow_left₀ (by positivity) hu f)
          (pow_le_pow_left₀ (by positivity) hv f) (by positivity) (by positivity))
        h16 (by positivity) (by positivity)
    _ = β ^ ((4 * A) * f + (7 * A) * f + 2) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    _ ≤ β ^ (20 * A * (f + 1)) := pow_le_pow_right₀ h1 hexp
    _ ≤ _ := hm

private lemma rowsReachedDecayMass {P : Parameters} {D : Data P} {n : Type} [Fintype n]
    [Nonempty n] {s : n → ℤˣ} {l : D.Φ → HCParam s} {A L N : ℕ} {β m : ℝ}
    (hg : ∀ w, (l w).HasLargeGap (4 * A)) (hl : ∀ w i, |l w i| ≤ L)
    (hA : 8 * (Fintype.card n + 1) ^ 2 < A) (hN : N < A)
    (hA' : 2 * D.f * (Fintype.card n + 1) + 2 ≤ A)
    (hβ : 2000 * (Fintype.card n + L + 1) ^ 6 ≤ β) (fβ : D.f ≤ β)
    (hm : β ^ (20 * A * (D.f + 1)) ≤ m) :
    let f (u : D.Φ → USign s) := ∏ w, (l w).formalDegree * (2 / ‖(u w).1.1‖) ^ (2 * A)
    Integrable f volume ∧ ∫ u, f u ≤ m / (16 * β) / (β ^ N * (2 * β) ^ (3 * A)) ^ D.f := by
  intro f
  have b : 16 ≤ β := hβ.trans' (mod_cast by lia)
  obtain ⟨bm : β ≤ m, r : 2 ≤ β⟩ := by grw [← hm]; bound, by bound
  have hCard : Fintype.card n ^ 2 ≤ (Fintype.card n + 1) ^ 2 :=
    Nat.pow_le_pow_left (Nat.le_succ _) 2
  have hTail : 8 * Fintype.card n ^ 2 < 2 * A := by omega
  have itail (w : D.Φ) :=
    letI : (l w).HasLargeGap (4 * A) := hg w
    integral_tail_le (hl w) (2 * A) hTail
  let K (w : D.Φ) (g : USign s) : ℝ := (l w).formalDegree * (2 / ‖g.1.1‖) ^ (2 * A)
  let R : ℝ := 2000 * ((Fintype.card n : ℝ) + L + 1) ^ 6
  let B : ℝ := 8 * R ^ (2 * Fintype.card n ^ 2) * (2 : ℝ) ^ (2 * A)
  have hI (w : D.Φ) : Integrable (K w) volume := (itail w).1
  have hJ (w : D.Φ) : (∫ g : USign s, K w g) ≤ B := (itail w).2
  have hC (w : D.Φ) : 0 ≤ ∫ g : USign s, K w g := by
    apply integral_nonneg
    intro g
    dsimp only [K]
    delta formalDegree
    positivity
  have hk : 2 * Fintype.card n ^ 2 ≤ A := by omega
  have hA1 : 1 ≤ A := by omega
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  constructor
  · change Integrable (fun u : D.Φ → USign s ↦ ∏ w, K w (u w)) volume
    exact Integrable.fintype_prod hI
  · change (∫ u : D.Φ → USign s, ∏ w, K w (u w)) ≤ _
    rw [integral_fintype_prod_volume_eq_prod K]
    refine (Finset.prod_le_prod₀ (fun w _ ↦ hC w) (fun w _ ↦ hJ w)).trans ?_
    simpa only [Finset.prod_const, Finset.card_univ] using
      (rowsReachedScalarTail (f := D.f) b hR hβ hA1 hk hN.le hm)

private lemma rowsReachedSmallCost {β m S : ℝ} (b : 16 ≤ β) (bm : β ≤ m)
    (hS : 0 ≤ S) : (m / (16 * β) + m / (16 * β)) * (β / m * S) ≤ S / 2 := by
  have hpβ : 0 < β := (by norm_num : (0 : ℝ) < 16).trans_le b
  have hpm : 0 < m := hpβ.trans_le bm
  have he : (m / (16 * β) + m / (16 * β)) * (β / m * S) = S / 8 := by
    field_simp [hpβ.ne', hpm.ne'] <;> ring
  rw [he]
  exact div_le_div_of_nonneg_left hS (by norm_num) (by norm_num)

private lemma rowsReachedSmallTranslate {P : Parameters} {D : Data P}
    {n : Type} [Fintype n] [Nonempty n] {s : n → ℤˣ} {V : Space D.E n s}
    {A L N : ℕ} {β m S : ℝ} {l : D.Φ → HCParam s}
    (hg : ∀ w, (l w).HasLargeGap (4 * A)) (hl : ∀ w i, |l w i| ≤ L)
    (hA : 8 * (Fintype.card n + 1) ^ 2 < A) (hN : N < A)
    (hA' : 2 * D.f * (Fintype.card n + 1) + 2 ≤ A)
    (hβ : 2000 * (Fintype.card n + L + 1) ^ 6 ≤ β) (fβ : D.f ≤ β)
    (hm : β ^ (20 * A * (D.f + 1)) ≤ m) (b : 16 ≤ β) (bm : β ≤ m) (r : 2 ≤ β)
    {y : G D.E s → ℂ} (hy : V.IsForm (typeKernel l s) y)
    (hS0 : 0 ≤ S) (hS : ∀ g, ‖y g‖ ≤ S)
    (p : ∀ (w : D.Φ) (g : USign s), ‖(l w).dsCoeff g‖ ≤ (2 / ‖g.1.1‖) ^ (4 * A))
    (I : Integrable (fun u : GInf D.E s ↦
      ∏ w, (l w).formalDegree * (2 / ‖(u w).1.1‖) ^ (2 * A)) volume)
    (J : (∫ u : GInf D.E s, ∏ w, (l w).formalDegree * (2 / ‖(u w).1.1‖) ^ (2 * A)) ≤
      m / (16 * β) / (β ^ N * (2 * β) ^ (3 * A)) ^ D.f)
    (x : G D.E s) (u : GInf D.E s) (h : dist u 1 ≤ m⁻¹ ^ 2) :
    ‖y (x * (u, 1)) - y x‖ ≤ S / 2 := by
  have ke := isCuspKernel_typeKernel hg
  have j g := hy.isBoundedMeasurable.integrable_mul_comp ke.1.2 (g * ⟨·, 1⟩)
  have hb0 : (0 : ℝ) ≤ β := (by norm_num : (0 : ℝ) ≤ 16).trans b
  have hb1 : (1 : ℝ) ≤ β := (by norm_num : (1 : ℝ) ≤ 16).trans b
  have h₂β : (1 : ℝ) ≤ 2 * β :=
    one_le_mul_of_one_le_of_one_le (by norm_num : (1 : ℝ) ≤ 2) hb1
  have hden : 1 ≤ (β ^ N * (2 * β) ^ (3 * A)) ^ D.f :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb1) (one_le_pow₀ h₂β))
  have hm0 : 0 ≤ m := hb0.trans bm
  have J' : (∫ u : GInf D.E s, ∏ w, (l w).formalDegree * (2 / ‖(u w).1.1‖) ^ (2 * A)) ≤
      m / (16 * β) := J.trans (div_le_self (div_nonneg hm0 (mul_nonneg (by norm_num) hb0)) hden)
  grw [← hy.3 ke.1.2, realConv, realConv, ← integral_mul_left_eq_self _ u⁻¹, ← integral_sub
    ((j _).comp_mul_left _) (j _), norm_integral_le_of_norm_le (((I.comp_mul_left u⁻¹).add
    I).mul_const (β / m * S)) (.of_forall fun r ↦ ?_), integral_mul_const, integral_add'
    (I.comp_mul_left _) I]
  · have hC : 0 ≤ β / m * S := mul_nonneg (div_nonneg hb0 hm0) hS0
    have hJu := (integral_mul_left_eq_self (fun v : GInf D.E s ↦
      ∏ w, (l w).formalDegree * (2 / ‖(v w).1.1‖) ^ (2 * A)) u⁻¹).trans_le J'
    exact (mul_le_mul_of_nonneg_right (add_le_add hJu J') hC).trans (rowsReachedSmallCost b bm hS0)
  simp [← mul_sub, ← sub_mul, ← mul_add]
  grw [hS, ← mul_assoc]; gcongr
  nth_grw 1 [← sq_le_sq₀, sq, (?_ : ‖_‖ ≤ β * (β * m⁻¹ ^ 2)), norm_sub_le]
  simp; grw [p, p, ← sub_nonneg]; simp_rw [prod_pow]; ring_nf
  any_goals positivity
  apply ((ContinuousMultilinearMap.mkPiAlgebra ℂ _ ℂ).norm_image_sub_le ..).trans
  gcongr
  grw [fβ, pow_le_one₀] <;> simp [pi_norm_le_iff_of_nonempty, norm_dsCoeff_le_one]
  simp_rw [pi_norm_le_iff_of_nonempty, Pi.sub_apply, ← dsCoeff_inv, _root_.mul_inv_rev, inv_inv]
  intro
  grw [norm_dsCoeff_sub_le (hl _), ← dist_eq_norm, ← hβ, ← h, ← dist_le_pi_dist u 1 ‹_›]; bound

/-- Under gap, size and matrix coefficient bounds there is a real g such that a form y of type l,
principal level `Data.chosenLevel`, on V vanishes if orthogonal to x ↦ φ((x⊕1)g) for all φ of type
l′, level K(`Data.gridLevelGen`), on V ⊕ ⟨1⟩. -/
lemma eq_zero_of_petersson_restrict_eq_zero {P : Parameters} {D : Data P} (n : Type) [Fintype n]
  [Nonempty n] {s : n → ℤˣ} {V : Space D.E n s} (A : ℕ) {L N : ℕ} (β : ℝ) {m : ℝ} {t :
  n ⊕ Unit → ℤˣ} {l : _ → HCParam s} {l' : _ → HCParam t} {e : s ⊕ᵥ 1 = t} (hg : ∀ w,
  (l w).HasLargeGap (4 * A)) (hg' : ∀ w, (l' w).HasLargeGap (2 * A)) (hl : ∀ w i, |l w i| ≤ L)
  (hA : 8 * (Fintype.card n + 1) ^ 2 < A) (hN : N < A) (hA' : 2 * D.f * (Fintype.card n + 1) + 2 ≤
  A) (hc : D.gProd * cuspConst D.E n D.cycloConductor ^ 2 ≤ β) (hβ : 2000 *
  (Fintype.card n + L + 1) ^ 6 ≤ β) (fβ : D.f ≤ β) (hm : β ^ (20 * A * (D.f + 1)) ≤ m) (hR : ∀ w,
  m ^ (3 * Fintype.card n + 2) ≤ ‖Φ w D.gridLevelGen.val‖) (H : ∀ w, ∃ ω : USign _, ‖ω.1.1‖ ^ 2 ≤ β
  ∧ volume.real {r : USign s | ‖r.1.1 - 1‖ ≤ 1} ≤ β ^ N * ‖∫ r : USign s, (l w).dsCoeff r * conj
  ((toHCParam (s ⊕ᵥ 1) (l' w)).dsCoeff (ω⁻¹ * inl s 1 r * ω).1.1)‖) : ∃ g, ∀ y ∈ levelSpace
  (V.formRep (typeKernel l s)) D.chosenLevel, (∀ φ ∈ levelSpace (((V.sum (signedSpace ..)).reindex
  (.refl _) e).formRep (typeKernel l' t)) (principalLevel _ D.gridLevelGen), V.petersson y
  (fun x ↦ φ (G.reindex (.refl _) e (.sum (x, 1)) * (g, 1))) = 0) → y.1 = 0 := by
  choose ω c H using H
  obtain ⟨rfl, b : 16 ≤ β, ke⟩ := e, hβ.trans' (mod_cast by lia), isCuspKernel_typeKernel hg
  obtain ⟨bm : β ≤ m, r : 2 ≤ β⟩ := by grw [← hm]; bound, by bound
  set v := Measure.real ..
  have hGap : (↑(4 * A) : ℝ) ≤ gapThreshold n (4 * A) :=
    le_add_of_nonneg_left (by positivity)
  have p (w : D.Φ) (g : USign s) : ‖(l w).dsCoeff g‖ ≤ (2 / ‖g.1.1‖) ^ (4 * A) :=
    norm_dsCoeff_le_pow (hg w) hGap g
  obtain ⟨_, _ : 0 < v⟩ := b.trans bm, ENNReal.toReal_pos
    (measure_sublevel_ne_zero _) (measure_ball_ne_top_of_isProperMap _ .monoidHom_id _)
  obtain ⟨I, J⟩ := rowsReachedDecayMass (D := D) hg hl hA hN hA' hβ fβ hm
  refine ⟨ω, fun ⟨y, hy⟩ hK h0 ↦ have k a (h : _ ∣ a) :=
      (mem_levelSpace_formRep_iff.1 hK · <| D.principalLevel_le_chosenLevel h ·)
    funext (norm_le_zero_iff.1 <| le_of_halving hy.2.choose_spec le_rfl (fun S _ hS x ↦ .inl
    ((le_or_gt ..).elim (fun z ↦ ?_)
      (IsForm.norm_le_of_firstMinimum_lt hy ke P.cycloConductor_mem_different NeZero.out (k _ ⟨_,
    D.piGBar_mul_star.symm⟩) (δ := m⁻¹ ^ 2) (by bound) (by bound) · fun u h ↦ ?_))) ·)⟩
  · have F α := (norm_poincare_period_sub_le hy.1 hS Fact.out (k _ D.piGBar_dvd_gridLevelGen) hR hA'
      hA hg' (by bound) x (by
      grw [← z, hc, bm] <;> simp [field, div_pow, NeZero.pos, (one_le_cuspConst ..).trans_lt']
      ring_nf; rfl) (fβ.trans bm) (by bound) ω α).imp_right (·.trans_eq' (congrArg (‖· - _‖)
      ((exists_kernel_form _ (isCuspKernel_typeKernel hg') (G.sum (x, 1) * (α, 1))⁻¹ _).elim fun Q
      hQ ↦ by simpa [↓conj_petersson, hQ, petersson, tsum_mul_left, ↓tsum_mul_right] using!
      congrArg conj (h0 _ Q.2))))
    have T := (congrArg _ (integral_mul_realConv hy.isBoundedMeasurable (F ω).1 ke.1.2
      (x * ⟨·, 1⟩))).ge.trans (norm_integral_le_of_norm_le
      (I.mul_const (((2 * β) ^ (3 * A) * v) ^ D.f * S * 10 / m)) (.of_forall fun u ↦ ?_))
    · simp_rw [hy.realConv_translate ke, ← mul_assoc, integral_mul_const, norm_mul] at T
      nth_grw 1 [J, (congrArg _ (funext ?_)).trans (integral_fintype_prod_volume_eq_prod _)] at T
      grw [norm_prod, ← (div_le_iff₀' (by bound)).2 (H _)] at T
      simp [field, mul_pow] at T; nlinarith
      simp [field]
    obtain ⟨F, _⟩ := (F (inl .. ∘ u * ω)).2, (le_prod_opNorm u).1
    rw [realConv, ← integral_mul_left_eq_self _ u] at F
    simp [measureReal_pos_of_isLevel, realConv, Subgroup.coe_mul] at F ⊢
    grw [F, p, b, norm_mul_le]; simp [← sq]; grw [c]
    simp [field, div_pow, prod_pow, one_le_norm]; linear_combination
  exact rowsReachedSmallTranslate (D := D) hg hl hA hN hA' hβ fβ hm b bm r hy
    ‹0 ≤ S› hS p I J x u h

/-- There is a real point g of U(Z_{0,0}) such that a form y of level g₀g₁ on Y₀ vanishes if it is
orthogonal to x ↦ φ((x ⊕ 1)g) for all forms φ of principal level `Data.gridLevelGen` on
Z_{0,0} = Y₀ ⊕ ⟨1⟩.

Every row pairs with a restriction of explicit level. -/
lemma Data.eq_zero_of_orthogonal_gridLevelForms {P} (D : Data P) : ∃ g,
  ∀ y ∈ D.principalForms (D.spaceY 0), (∀ φ ∈ D.gridLevelForms 0, (spaceY ..).petersson y (fun x ↦
  φ (G.reindex (.refl _) D.gridSigns_zero.symm (.sum (x, 1)) * (g, 1))) = 0) → y.1 = 0 := by
  choose e S using D.exists_isSteep
  obtain ⟨o, a⟩ := pow_right_mono₀ ((rowsReachedBoundReal D) : 1 ≤ √D.gProd),
    (D.abs_gridParam_le (z := ·) · bot_le bot_le)
  have := D.hasLogLower_of_le (o ((rowsReachedBoundNatLE D) : 3 ≤ ⌈D.x⌉₊))
  refine' eq_zero_of_petersson_restrict_eq_zero (D.Y 0) (D.r ^ 4) (√D.gProd ^ ⌈D.x⌉₊)
    (D.hasGap_signsY_paramW · |>.mono _) (D.hasGap_gridParam · .. |>.neg.mono _) (a false) _ _ _ _ _
    _ le_rfl (have := congr(√‖Φ · $D.piGBar_mul_star‖); _) fun w ↦ .imp (fun ω ⟨c, T, A⟩ ↦
    have b := le_trans (by grw [c]) _; ⟨b, (T.laplace_method (h := D.r ^ 7) _ ((hasGap_gridParam
      ..).mono _) ((D.gridSigns_zero ▸ hasGap_gridParam ..).neg.mono _) (rowsReachedBoundReal D)
    (a false w) ((abs_neg _).trans_le <| a true w ·) _ _ _ .monoidHom_id _ fun s o ↦ by
      grw [eq_add_of_sub_eq (A s), norm_add_le, norm_mul₃_le, ← b, U.norm_inv, norm_fromBlocks, o]
      simp [sq]).trans_eq congr(_ * ‖$(?_)‖)⟩) ((S _ w).exists_isTwoFactor_restriction (by grind)
    (D.gridSigns_zero ▸ S ..) (D.gridSigns_zero ▸ hasGap_gridParam ..) (rowsReachedBoundReal D))
  any_goals simp [HCParam.laplaceIntegrand, gapThreshold, cuspConst, ↓card_rowIndex]
  any_goals first | exact (rowsReachedBoundReal D) | rfl | fun_prop | use (rowsReachedBoundNatLT D) | grw
    [((rowsReachedBoundReal D) : _ + 1 ≤ √D.gProd),
    ((rowsReachedBoundReal D) : 6 * _ ≤ √D.gProd), ← pow_add, ← pow_mul] | simp_all [← pow_mul]
  repeat use o (rowsReachedBoundNatLE D)

-- Adapted from grh-compact for this module tree. See THIRD_PARTY.md and third_party/grh-compact/NOTICE.
