import ResearchSupport.GRHSource.New.Filling.Moments
import ResearchSupport.GRHSource.New.Seesaw.UnfoldingStages
import ResearchSupport.GRHSource.New.Filling.RowDimension

/-! Translates of the columns fill the rows. For every subspace F of the rows, some level translate of the projected Poincaré series keeps, modulo F, ramified columns of dimension at least nearly ½(1 − dim F/dim rows) times that of all columns, so rows exist and few translates span almost all rows, which gives the basis for the Gram determinant. Spanning by Poincaré series and the link between least second moment and tight frames are known. Related work: Petersson, Über die Entwicklungskoeffizienten der automorphen Formen, 1932; Benedetto–Fickus, Finite normalized tight frames, 2003; Muić, Compactly supported Poincaré series and existence of cusp forms, 2010. -/

open Filling Module Submodule

private lemma fillingThScaleReal {P} (D : Data P) {F G l l' : ℝ}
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

private lemma fillingThScaleNatLT {P} (D : Data P) {A B : ℕ} {l l' : ℝ}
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

private lemma fillingThScaleLt {P} (D : Data P) {F G l l' : ℝ}
    [D.HasLogUpper F l] [D.HasLogLower G l']
    (e : l < l' := by
      clear * - D
      try simp (disch := positivity) only [↓reduceIte, Bool.false_eq_true, Nat.cast_ofNat,
        Nat.cast_one, Nat.cast_zero, ← max_add_add_left, ← max_add_add_right,
        ← max_sub_sub_right, mul_max_of_nonneg, max_mul_of_nonneg, max_lt_iff]
      repeat' apply And.intro
      all_goals linarith only [(Data.c_ge (P := P)).1, (Data.c_ge (P := P)).2.1,
        (Data.c_ge (P := P)).2.2.1, D.scale.1, D.scale.2.1, D.scale.2.2.1,
        D.scale.2.2.2.1, D.scale.2.2.2.2]) : F < G := D.lt_of_hasLogBound e

variable {P} (D : Data P) (c : ℂˣ)

/-- The Poincaré series 𝒫 as a linear map from columns on X₀ to forms of parameter ς and level g
on Y₀, chosen to realise `Filling.Fits.poincare`. -/
noncomputable def Data.poincare : D.Column →ₗ[ℂ] D.principalForms (D.spaceY 0) :=
  D.filling_fits.poincareMap.1 ∘ₗ D.columnCoords

/-- Filling theorem: for c ≠ 0 and each space F of rows, with φ = dim F / dim(rows), some s in the
finite level group 𝖦 = `Data.G` (e₀ = `Data.e₀` projects to rows) has dim
(|𝖦|e₀s𝒫cE)⁻¹F ≤ ((1 + φ)/2 + b⁻²) dim Col. Here 𝒫 is the Poincaré series and E = `Data.ramifyingOp`
univ maps columns onto ramified columns.

Translates of the columns fill the rows. -/
lemma Data.ramifiedColumns_fill_rows :
  IsSpread (D.goodProjTranslate · ∘ₗ D.poincare ∘ₗ (c.1 • D.ramifyingOp .univ)) (D.b ^ 2)⁻¹ := by
  have := D.hasLogLower_of_le (le_sub_iff_add_le.2 (fillingThScaleReal D) : D.b ^ 9 ≤ D.N - 1)
  have h := Fits.exists_translate_finrank_comap_le (ρ :=
    .comp (D.principalRep _) (.mk' _ (by tauto))) (fun _ _ _ ↦ Space.inner_formRep ..) (fun _ ↦
    (D.filling_fits.petersson_poincare · · (@reduceFamily_liftResidue ..))) (fun _ ↦
    isCentralProj_sum_tupleIdem) (fun i ↦ (bad_share_le (M := P.Mω D.s) (q := D.g i) _ (9 * D.logB)
    (card_resField_eq_levelPrime _ i) rfl (card_chosenPlaces _ i) (fillingThScaleNatLT D)
    (fillingThScaleNatLT D) (fillingThScaleReal D) le_rfl (fillingThScaleReal D)).trans
    (filling.eq_1 D ▸ (fillingThScaleReal D))) (measureReal_pos_of_isLevel (K := D.chosenLevel))
  erw [(?_ : Representation.asAlgebraHom _ _ = (principalRep ..).asAlgebraHom D.e₀), Shape.r,
    card_rowIndex, ← Nat.card_congr (.piCurry _)] at h
  simp_rw [IsSpread, ← D.columnCoords.finrank_eq, ← (D.columnCoords.ofSubmodule' _).finrank_eq] at h
  refine fun F ↦ (h D.finrank_rows_le_mass F).imp' Sigma.uncurry fun _ h ↦
    .trans (mod_cast finrank_mono fun _ ↦ by simpa using!
    id) (((D.ramifyingOp_finrank_comap_and_short .univ _).1.trans (add_le_add h le_rfl)).trans ?_)
  simp [← add_mul, add_assoc, card_piPlaces, filling]; gcongr; use (fillingThScaleReal D)
  open Fint in simp_rw [asAlgebraHom_eq_sum, reindex_equiv (Equiv.piCurry _)]
  simp [e₀, goodTupleFamilies, tupleIdem, Finset.prod_univ_sum, Fintype.prod_sigma]; rfl

/-- For admissible data D, the space of rows has nonzero finite dimension over ℂ.

Translates of the columns fill the rows. -/
lemma Data.finrank_rows_ne_zero : finrank ℂ D.rows ≠ 0 := fun e ↦ (D.ramifiedColumns_fill_rows 1
  ⊤).rec fun _ ↦ by erw [finrank_top, e]; norm_num [finrank_pos_iff.2 D.columnCoords.nontrivial,
  ← lt_tsub_iff_left]; use (fillingThScaleLt D)

-- Adapted from grh-compact for this module tree. See THIRD_PARTY.md and third_party/grh-compact/NOTICE.
