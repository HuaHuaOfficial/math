import ResearchSupport.GRHSource.New.RealPlace.BandLimits
import ResearchSupport.GRHSource.New.RealPlace.BesselCut
import ResearchSupport.GRHSource.New.Exchange.SteepParameters
import ResearchSupport.GRHSource.New.Filling.ColumnCoords
import ResearchSupport.GRHSource.New.Rows.LineCoordinates

/-! Band limits, energy and open-cell bound for real-place Bessel integrals. At a real place,
integrals of a Bessel function on an indefinite unitary group against its translates have bounded
energy, Fourier transforms decaying beyond a band and a mean-square bound on the open cell, and they
replace Petersson's J-Bessel kernel in showing that few translates almost span the rows. Rank one is
classical and Bessel kernels are studied for GL(n) and GSp(4). Related work: Petersson, Über die
Entwicklungskoeffizienten der automorphen Formen, 1932; NIST DLMF §10.22; Baruch, Bessel
distributions on the open cell, 2001–2004; Comtat et al., Effective Kuznetsov trace formula for
GSp(4), 2025.

This file: A polynomial identity that splits a product of determinants (used in
New.Rows.Separation). Existence of a Bessel
system with tail, Schur and band bounds for the data. Builds the filling record from the global
data, with chosen Bessel systems. -/

open Matrix MvPolynomial Finset Filling MatrixOrder MeasureTheory Norms.L2Operator

/-- The product L of the determinants det(η; x), η from `Data.detRows`, equals ∑_l P_l·Q_l, with
P_l the polynomial `letterPoly` of the l-th basis vector in the positive letters of W_j and Q_l
from `Data.linePolyCoords`; columns of W_j are renamed by f, those of L⁺ by g. -/
lemma Data.stdClassSum_carrierXi_eq_lineMultiplier {P} {D : Data P} j i {n} (f g : _ → n) :
  renameRowsCols id (f ∘ D.basisVec ∘ (↑) ⊕ᵥ g) (stackedDetProd (posEquiv j) (detRows j i)) = ∑ l,
  renameRowsCols id f (letterPoly (D.signsW j) (untwistedAuxPair j).ord 1 _ (Pi.single l 1)) *
  renameRowsCols id g ((linePolyCoords j i) l) := by
  rw [(?_ : renameRowsCols .. = (aevalTower (renameRowsCols id g) (renameRowsCols id f <|
    fockLetters _ _ 1 <| .X ·)).comp inFirstCols)]
  simpa [← toPoly_linePolyCoords, toPoly, letterPoly, entrywise, nablaBasis, tableauPoly, minor,
    smul_eq_C_mul, AlgHom.map_det, Matrix.map,
    Fintype.linearCombination_apply, sum_mul, mul_right_comm _ (rename _ _)] using! sum_comm
  ext1 ⟨τ, a, s | s⟩ <;> simp [inFirstCols, fockLetters, auxPair]
  rw [sum_eq_single] <;> grind [basisVec, D.basisNumber.eq_symm_apply, signsW]

attribute [local simp] ConjAct.units_smul_def

private lemma Data.fillBoundReal {P} (D : Data P) {F G l l' : ℝ}
    [D.HasLogUpper F l] [D.HasLogLower G l']
    (e : l < l' := by
      clear * - D
      try simp (disch := positivity) only [↓reduceIte, Bool.false_eq_true, Nat.cast_ofNat,
        Nat.cast_one, Nat.cast_zero, ← max_add_add_left, ← max_add_add_right,
        ← max_sub_sub_right, mul_max_of_nonneg, max_mul_of_nonneg, max_lt_iff]
      repeat' apply And.intro
      all_goals linarith only [(Data.c_ge (P := P)).1, (Data.c_ge (P := P)).2.1,
        (Data.c_ge (P := P)).2.2.1, D.scale.1, D.scale.2.1, D.scale.2.2.1,
        D.scale.2.2.2.1, D.scale.2.2.2.2]) : F ≤ G := D.le_of_hasLogBound e

private lemma Data.fillBoundNatLE {P} (D : Data P) {A B : ℕ} {l l' : ℝ}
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

private lemma Data.fillBoundNatLT {P} (D : Data P) {A B : ℕ} {l l' : ℝ}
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

private lemma Data.filling_g_lt_N {P} (D : Data P) (i : Fin 2) : D.g i < D.N := by
  have hB : 0 < D.logB := by
    linarith only [(Data.c_ge (P := P)).1, D.scale.1, D.scale.2.1, D.scale.2.2.1,
      D.scale.2.2.2.1]
  have hm : (11 : ℝ) < D.m := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 11 < 10000) D.le_m)
  have hN : 11 * D.logB < Real.log D.N :=
    (mul_lt_mul_of_pos_right hm hB).trans_le D.log_N_mem_Icc.1
  have hNpos : 0 < (D.N : ℝ) := by exact_mod_cast D.N_prime.pos
  have hg : (D.g i : ℝ) ≤ Real.exp (11 * D.logB) := by
    simpa only [← Real.exp_nat_mul, Nat.cast_ofNat] using (D.g_mem i).2
  exact_mod_cast hg.trans_lt ((Real.lt_log_iff_exp_lt hNpos).1 hN)

variable {P} (D : Data P)

lemma Data.card_X₀ : Fintype.card (D.X 0) = D.k := by grind [card_X, n]

/-- An orthonormal frame with the signs of Y₀ (`Data.signsY` 0). -/
noncomputable instance Data.unitarySignFrameY : Frame _ (D.signsY 0 ·) := Nonempty.some <|
  have ⟨_, a, b⟩ := exists_frame_gradedGram D.shape.besselIndexEquiv (.id ℂ) one_pos
    ((D.card_neg_gridSigns false 0 0).trans (by grind)); ⟨@.mk _ _
    ⟨(.mkOfMulEqOne _ _ (b rfl))⁻¹, by convert! a; simp [← ext_iff, gradedGram,
    Shape.besselIndexEquiv, splitGram, middleGram, Fin.rev]; lia⟩ ⟨b rfl, Units.inv_mul _⟩⟩

private noncomputable def fillFactorials (r : ℕ) : ℝ :=
  ∏ i ∈ Finset.range r, (i.factorial : ℝ)

private lemma fillFactorials_one_le (r : ℕ) : 1 ≤ fillFactorials r := by
  unfold fillFactorials
  exact Finset.one_le_prod₀ (fun i _ ↦ by exact_mod_cast (show 1 ≤ i.factorial from Nat.factorial_pos i))

private lemma fillVolRatio (k r : ℕ) (hkr : k ≤ r) :
    volU k / volU r ≤ fillFactorials r := by
  let P (n : ℕ) : ℝ := ∏ i ∈ Finset.range n, 2 * Real.pi ^ (i + 1)
  have hv (n : ℕ) : volU n = P n / fillFactorials n := by
    simp [volU, P, fillFactorials, Finset.prod_div_distrib]
  have hpi : 1 ≤ Real.pi := by linarith [Real.two_le_pi]
  have hm (i : ℕ) : 1 ≤ 2 * Real.pi ^ (i + 1) :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hpi)
  have hP : P k ≤ P r := Finset.prod_le_prod_of_subset_of_one_le₀
    (Finset.range_mono hkr) (fun i _ ↦ zero_le_one.trans (hm i)) (fun i _ _ ↦ hm i)
  have hPn : 0 ≤ P k := by
    dsimp only [P]
    exact Finset.prod_nonneg (fun i _ ↦ zero_le_one.trans (hm i))
  have hFr : 0 < fillFactorials r := lt_of_lt_of_le zero_lt_one (fillFactorials_one_le r)
  apply (div_le_iff₀ (volU_pos r)).2
  rw [hv k, hv r]
  calc
    _ ≤ P k := div_le_self hPn (fillFactorials_one_le k)
    _ ≤ P r := hP
    _ = fillFactorials r * (P r / fillFactorials r) := by field_simp [hFr.ne'] <;> ring

private lemma fillProdAux {I : Type} [Fintype I] (f : I → ℤ) {r : ℕ}
    (c : Fintype.card I = r) {b : ℝ} (hb : 1 ≤ b)
    (h : ∀ i j, |((f i : ℝ) - (f j : ℝ)) / 2| ≤ b ^ 3) :
    |∏ i, ∏ j with f j < f i, ((f i : ℝ) - (f j : ℝ)) / 2| ≤ b ^ (3 * r ^ 2) := by
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ _i : I, (b ^ 3) ^ r := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ ?_)
      rw [Finset.abs_prod]
      refine (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun j _ ↦ h i j)).trans ?_
      rw [Finset.prod_const]
      exact pow_le_pow_right₀ (one_le_pow₀ hb)
        ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_univ.trans c))
    _ = _ := by simp only [Finset.prod_const, Finset.card_univ, c, ← pow_mul] <;> congr 1 <;> ring

private lemma Data.fillBandDegree (v : D.Φ) (ck : Fintype.card D.shape.κ = D.k)
    (hL : ∀ i, |D.paramW v i| ≤ ((3 * D.a : ℕ) : ℤ))
    (dq : (toHCParam (D.signsY 0) (D.paramW v)).formalDegree =
      weylDimensionPoly (toHCParam (D.signsY 0) (D.paramW v))) :
    (toHCParam (D.signsY 0) (D.paramW v)).formalDegree * D.shape.bandConst ≤
      D.b ^ (4 * D.shape.r ^ 2) := by
  have hcY : Fintype.card (D.Y 0) = D.r := by
    simp only [Data.Y, BlockIndex.card, zero_mul, add_zero, card_rowIndex]
  have hShapeR : D.shape.r = D.r := D.card_rowIndex
  have hdim : Fintype.card (D.Y 0) = D.shape.r := hcY.trans hShapeR.symm
  have hkR : D.shape.k ≤ D.shape.r := by
    change Fintype.card D.shape.κ ≤ D.shape.r
    rw [ck, hShapeR]
    exact D.k_le_r
  have hrR : 2 * D.shape.ϱ + 1 ≤ D.shape.r := by
    change 2 * D.ϱ + 1 ≤ D.shape.r
    rw [hShapeR]
    have hm := D.le_m
    have hr := D.r_add
    unfold Data.ϱ
    omega
  have hExp : (2 * D.shape.ϱ + 1) * D.shape.k ≤ D.shape.r ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul hrR hkR
  have hπ : Real.pi ≤ D.b := D.fillBoundReal
  have hb : 1 ≤ D.b := by linarith [Real.two_le_pi]
  let l := toHCParam (D.signsY 0) (D.paramW v)
  have hL' (i : D.Y 0) : |(l i : ℝ)| ≤ 3 * (D.a : ℝ) := by
    change |(D.paramW v i : ℝ)| ≤ 3 * (D.a : ℝ)
    exact_mod_cast hL i
  have hdiff : ∀ i j : D.Y 0, |((l i : ℝ) - (l j : ℝ)) / 2| ≤ D.b ^ 3 := by
    intro i j
    have hbound : (3 * (D.a : ℝ) + 3 * (D.a : ℝ)) / 2 ≤ D.b ^ 3 := D.fillBoundReal
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (div_le_div_of_nonneg_right
      ((abs_sub _ _).trans (add_le_add (hL' i) (hL' j))) (by norm_num)).trans hbound
  have hFpos : 0 < fillFactorials D.shape.r :=
    lt_of_lt_of_le zero_lt_one (fillFactorials_one_le D.shape.r)
  have hdeg : l.formalDegree ≤ D.b ^ (3 * D.shape.r ^ 2) / fillFactorials D.shape.r := by
    rw [show l.formalDegree = weylDimensionPoly l from dq, weylDimensionPoly, hdim]
    exact div_le_div_of_nonneg_right
      ((le_abs_self _).trans (fillProdAux (fun i : D.Y 0 ↦ l i) hdim hb hdiff)) hFpos.le
  have hpπ : Real.pi ^ ((2 * D.shape.ϱ + 1) * D.shape.k) ≤ D.b ^ (D.shape.r ^ 2) :=
    (pow_le_pow_left₀ Real.pi_pos.le hπ _).trans (pow_le_pow_right₀ hb hExp)
  have hband : D.shape.bandConst ≤ fillFactorials D.shape.r * D.b ^ (D.shape.r ^ 2) := by
    rw [Shape.bandConst]
    exact mul_le_mul (fillVolRatio D.shape.k D.shape.r hkR) hpπ (by positivity) hFpos.le
  have hbandNonneg : 0 ≤ D.shape.bandConst :=
    mul_nonneg (div_nonneg (volU_pos D.shape.k).le (volU_pos D.shape.r).le)
      (pow_nonneg Real.pi_pos.le _)
  calc
    _ ≤ (D.b ^ (3 * D.shape.r ^ 2) / fillFactorials D.shape.r) * D.shape.bandConst :=
      mul_le_mul_of_nonneg_right hdeg hbandNonneg
    _ ≤ (D.b ^ (3 * D.shape.r ^ 2) / fillFactorials D.shape.r) *
        (fillFactorials D.shape.r * D.b ^ (D.shape.r ^ 2)) :=
      mul_le_mul_of_nonneg_left hband (div_nonneg (pow_nonneg (zero_le_one.trans hb) _) hFpos.le)
    _ = D.b ^ (3 * D.shape.r ^ 2 + D.shape.r ^ 2) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hFpos.ne', ← pow_add]
    _ = _ := by congr 1 <;> ring

open HCParam in
private lemma fillFrameFix {n I : Type} [Fintype n] [Fintype I] {ε J}
    (l : @HCParam n ε) [p : SignFrame J ε] [IsHermInvolution J]
    (F : U J → EuclideanSpace ℂ I) (hF : IsBoundedMeasurable F)
    (K : IsIdempotentKernel (l.formalDegree * l.psiInFrame ·))
    (fx : convolve F (l.formalDegree * l.psiInFrame ·) = F) (y : U J) (i : I) :
    (∫ x, l.dsKernel x * F (y * (frameEquiv (p := p)).symm x) i) = F y i := by
  refine (integral_comp_frameEquiv (p := p)
    (fun x ↦ l.dsKernel x * F (y * (frameEquiv (p := p)).symm x) i)).symm.trans ?_
  have hp := congrArg (fun z : EuclideanSpace ℂ I ↦ z i) (congrFun fx y)
  refine Eq.trans ?_
    ((eval_integral_piLp (hF.integrable_smul K.2.comp_inv y).eval_piLp i).symm.trans hp)
  refine integral_congr_ae (Filter.Eventually.of_forall (fun x ↦ ?_))
  simp only [ContinuousMulEquiv.symm_apply_apply, PiLp.smul_apply, smul_eq_mul]
  rw [K.apply_inv]
  simp [dsKernel, HCParam.psiInFrame]

/-- For every infinite place v there is a Bessel system on G₁ with the formal degree and the
reproducing property of the parameter ς(v) (doubled: `Data.paramW` v) and the U(X₀)-type with column
numbers `Data.κ` v, in the sense of `Filling.IsBessel`.

Real-place Bessel integrals: band limits, energy and open-cell bound. -/
lemma Data.exists_besselSystem v : ∃ B : BesselSystem _ D.b D.f,
  IsBessel B (D.paramW v) (D.κ v) := by
  let w (_ : Unit) := D.κ v
  obtain ⟨ck : Fintype.card D.shape.κ = _, _, _ : D.k ≤ D.a, b1 : 1 ≤ D.b, u, h⟩ := D.card_X₀,
    @isHermInvolution_J₁ D.shape, D.fillBoundNatLE, D.fillBoundReal,
    Exists.intro _ (isHCParam_hcParameter D.shape.κ w 0)
  have hL i : |D.paramW v i| ≤ ↑(3 * D.a) :=
    (D.abs_gridParam_le (z := false) v bot_le bot_le i).trans (mod_cast D.fillBoundNatLE)
  obtain ⟨hg : HCParam.HasLargeGap _ (D.r ^ 7), i, _⟩ := (D.hasGap_signsY_paramW v).mono
    D.fillBoundReal, h.exists_decrPosition_eq () Fintype.card_pos
  have L j : (toHCParam 1 (u ())).lowestKType j = ite (j = i) (D.κ v 1) 0 ∧ |u () j| ≤
    ↑(3 * D.a) := by have := h.eq_hcParameter () j; rw [h.lowestKType_eq, hcParameter,
    diagramWeight_apply, sum_eq_ite 1, Pi.zero_apply] at * <;> grind [κ, (h ()).1, decrPosition]
  obtain ⟨d1, ⟨p, q⟩, ⟨_, ⟨B, rfl⟩, hG⟩, K, ⟨dq⟩, _, _, x, hR, T⟩ := _root_.formalDegree_pos hg,
    exists_equiv_decrPosition (h ()).1,
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 (weylGram_posDef.isStrictlyPositive
    (n := WeylIndex D.shape.κ w)), isIdempotentKernel_psiInFrame (p := D.unitarySignFrameY.1) hg,
    Orbital.harish_chandra_degree_and_orbital (hg.mono (D.fillBoundReal (e := by
       clear * - D
       try simp (disch := positivity) only [↓reduceIte, Bool.false_eq_true, Nat.cast_ofNat,
         Nat.cast_one, Nat.cast_zero, ← max_add_add_left, ← max_add_add_right,
         ← max_sub_sub_right, mul_max_of_nonneg, max_mul_of_nonneg, max_lt_iff]
       repeat' apply And.intro
       all_goals linarith only [(Data.c_ge (P := P)).1, D.scale.1, D.scale.2.1, D.scale.2.2.1,
         D.scale.2.2.2.1, D.scale.2.2.2.2,
         le_max_right (0 + 3 * (5 * D.logX + 0) + 0) (7 * (5 * D.logX + 0) + 0)]))),
    D.shape.besselGraphMeasure_isMulRightInvariant, D.shape.besselGraphMeasure_finiteOnCompacts,
    ((D.exists_isSteep false).choose_spec v).exists_isTwoFactor_besselPairHom (b :=
    D.b) (.swap (.inr ()) i) (by simpa using (L · |>.1)) D.fillBoundReal
    (by grw [show D.κ .. ≤ D.a by grind [κ]]; use D.fillBoundReal) D.fillBoundReal
  let φ := MulSemiringAction.toAlgEquiv ℂ (type_of% B.1) (ConjAct.toConjAct B)
  -- `rep` is Sym^(κ v 1) in an orthonormal basis for the Gram form
  let rep : U (1 : Matrix D.shape.κ _ ℂ) →* unitaryGroup _ ℂ := .mk' (fun h ↦ ⟨φ (schur w fun _ ↦
    h), by simpa [mem_unitaryGroup_iff', φ, hG, star, ← U.inv_val_eq_conjTranspose,
    conjTranspose_nonsing_inv, mul_assoc]
    using congr(B.1ᴴ⁻¹ * $(PolyRep.schur_conjTranspose_weylGram_schur .refl (κ := w) (fun _ ↦ h.1.1)
             fun _ ↦ h) * B⁻¹)⟩) (by simp [schur_mul_left])
  obtain ⟨Y, hS⟩ := exists_isBesselFunction (rep := rep) (by simp [rep, φ]; fun_prop) (v :=
    .toLp ..) (fun k ↦ (dotProduct_comm (_ *ᵥ B.1 *ᵥ highestVector w u) (star (_ *ᵥ _))).trans (by
    simpa [weylRep, hG, q, rep, φ, ↓star_mulVec, ↓star_highestVector, highestVector,
      dotProduct_mulVec, mul_assoc, dsCoeff_of_mem_maxCompactU (h.hasGap () 0) (k := ⟨k, _⟩) k.2,
      _root_.funext (h.lowestKType_eq _)] using! weylRep_coeff_eq_prod_weightMinors (κ := w) (e :=
      0) (fun _ ↦ p) _)) hg D.fillBoundReal (T.laplace_method (β := D.b ^ 3) _ hg (h.hasGap ..)
    D.fillBoundReal hL (L · |>.2) D.fillBoundReal (ck ▸ D.fillBoundReal) (ck ▸
    D.fillBoundReal) (isProperMap_fst_besselPairHom x) (.subtype_mk (by simp; fun_prop) _) fun s
    _ ↦ (CStarRing.norm_of_mem_unitary (U_one_mem_unitaryGroup s.1.2)).trans_le
       (le_add_of_nonneg_left (by positivity)))
  obtain ⟨F, V, fx, t⟩ := (pow_mul D.b .. ▸ hS).exists_cut_isCutPair hg hL D.f hR
    D.fillBoundReal (ck ▸ D.fillBoundNatLE) D.fillBoundReal D.fillBoundNatLE
  have s := t.isBesselFunction .full
  have k B := t.lintegral_sq_full_eq ▸ s.hasSchurBound_of_convolve_eq hg hL t.integrable B fx
  use ⟨_, _, _, d1, _, t, fun M H ↦ (scalar_of_commute_schur fun g a ↦ by
    simpa [rep] using! (H (U.of isUnit_one (g ()) (by simp [a]))).map φ.symm).imp (φ.commutes · ▸
    φ.eq_symm_apply.1 ·), (k · ∘ D.fillBoundReal.trans), D.fillBoundReal, _,
    (hasBandLimits_of_isCutBessel ⟨t, rfl, D.fillBoundReal.trans (le_self_pow₀ b1 nofun),
    (Nat.sub_add_cancel (m := _ + 2) (ck.ge.trans' D.fillBoundNatLE)).symm,
    lt_tsub_iff_right.2 (ck.ge.trans_lt' D.fillBoundNatLT),
    ck.ge.trans' D.fillBoundNatLE, D.fillBoundNatLE, D.fillBoundReal⟩ d1 ((k _
    le_rfl).elim fun _ j ↦ by simpa [j] using (j.2 []).2.2) (D.fillBandDegree v ck hL dq)).choose_spec⟩, dq, ⟨star B, (star
    B)⁻¹.1, by simp [s.3, rep, φ, w, ← mul_assoc, hG ▸ weylGram_mul_schur _, ← star_mul]⟩,
    fillFrameFix (p := D.unitarySignFrameY.1) (toHCParam (D.signsY 0) (D.paramW v))
      F s.toIsBoundedMeasurable K fx

variable {P : _} (D : Data P)

instance Data.instLbHPowRealNatOfNatϱHMulLb : D.HasLogLower (ofNat(2) ^ D.ϱ) (10 * D.logB) := ⟨by
  simp [← Real.le_log_iff_exp_le]; grw [← Real.log_two_gt_d9]; norm_num; use D.fillBoundReal⟩

private lemma Data.filling_g_dvd (r : ↥(Ô D.E)) :
    (↑(D.g 0 * D.g 1) : ↥(Ô D.E)) ∣ r ↔
      ∀ p : Σ i, D.ChosenPlace i,
        _root_.reduceAt p.2.1 r = 0 ∧ _root_.reduceAt p.2.1 (star r) = 0 := by
  refine Iff.trans ?_ (Iff.trans (forall_congr' fun i ↦ (dvd_iff_reduceAt_eq_zero
    (Parameters.intValuation_p · (Parameters.not_dvd_N₁_mul_d_of_modEq_one (D.g_modEq_one i)))
    r).trans ?_) Sigma.forall.symm) <;> simp [Data.ChosenPlace]
  use (by grw [← ·]; simp), And.elim (Nat.Coprime.cast (by grind [Nat.coprime_primes, Data])).mul_dvd
  constructor
  · intro h a hp hq
    exact ⟨h a hq, h (star a) (by simpa using hq)⟩
  · intro h a ha
    by_cases hp : D.IsChosen a
    · exact (h a hp ha).1
    · have hs : D.IsChosen (star a) := (D.isChosen_star_iff ha).2 hp
      have hz := (h (star a) hs (by simpa using ha)).2
      rw [star_star] at hz
      exact hz

/-- The filling data `Filling` attached to the admissible data D: its level N with π̄, primes
g₀, g₁ with chosen places, ϖ, and Bessel systems chosen from `Data.exists_besselSystem`. -/
noncomputable def Data.filling := by
  let places (i : Fin 2) : Set (FinPlace D.E) :=
    {w | D.piGBar ∈ w.1 ∧ (D.g i : NumberField.RingOfIntegers D.E) ∈ w.1}
  refine' (Filling.mk D.N D.g D.piIdele _ D.b places
    (fintypeChosen := fun i ↦ inferInstanceAs (Fintype (D.ChosenPlace i))) _
    D.classAut_columnLevel_eq_bot (D.exists_besselSystem · |>.choose) (mod_cast D.piIdele_spec.1.symm)
    D.N_prime (by grind [D.piIdele_spec.2, D.isSplitLevel_piPlaces.q_eq]) (coe_mem_Ô _)
    (⟨D.g_prime ·, (D.filling_g_lt_N _).ne⟩) (D.g_mem · |>.1) (D.g_mem · |>.2)
    (fun i w hw ↦ D.q_eq_g hw.2) D.isConjApart_chosen.1
    (fun {_ _ _} hw hs ↦ Data.IsChosen.not_star (D := D) hw.1 hs.1)
    (D.filling_g_dvd ·)
    D.card_chosenPlace P.star_ϖ P.different_eq_span_varpi ..) <;>
    and_intros <;> (try rify [Shape.k, card_X₀,
      finrank_eq_two_mul_card_infinitePlace, inv_pow, pow_mul']) <;>
    use D.fillBoundReal (e := by
      clear * - D
      try simp (disch := positivity) only [↓reduceIte, Bool.false_eq_true, Nat.cast_ofNat,
        Nat.cast_one, Nat.cast_zero, ← max_add_add_left, ← max_add_add_right,
        ← max_sub_sub_right, mul_max_of_nonneg, max_mul_of_nonneg, max_lt_iff]
      repeat' apply And.intro
      all_goals linarith only [(Data.c_ge (P := P)).1, (Data.c_ge (P := P)).2.1,
        (Data.c_ge (P := P)).2.2.1, D.scale.1, D.scale.2.1, D.scale.2.2.1,
        D.scale.2.2.2.1, D.scale.2.2.2.2,
        le_max_left (6 * (D.logX / 2 + -4 + 0)) (6 * (0 + 0)),
        le_max_left (7 * (D.logX / 2 + -4 + 0)) (7 * (0 + 0))])

/-- The level group `Data.columnLevel` on X₀ is the preimage of the principal congruence subgroup
K(g) under the embedding of the finite adelic points of U(X₀) in those of U(Y₀). -/
lemma Data.columnLevel_zero_eq_comap : D.columnLevel 0 =
  D.filling.principalLevel.comap D.filling.inclHFin := by
  ext; simp [columnLevel, Filling.principalLevel, _root_.funext_iff,
    D.filling.reduction_inclHFin_eq_one_iff, levelOf, Sigma.forall,
    D.filling.inclHFin_mem_latStabilizer, -Subtype.forall]
  use by tauto, fun ⟨c, b⟩ ↦ ⟨⟨c.1, b⟩, c⟩

-- Adapted from grh-compact for this module tree. See THIRD_PARTY.md and third_party/grh-compact/NOTICE.
