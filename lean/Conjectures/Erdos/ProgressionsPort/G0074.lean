import Conjectures.Erdos.ProgressionsPort.G0070
import Conjectures.Erdos.ProgressionsPort.G0071
import Conjectures.Erdos.ProgressionsPort.G0072

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.FastGradedRelativeInvariance
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))

local notation "ωW" => (fun a : ReducedSquareBasisIndex s ω => squareBasisWeight ω (Subtype.val a))
local notation "bW" => F.squareFiltration.quotientTop.associatedGradedBasis
  (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF)

theorem reducedSquareGradedDifference_basis_height (a : ReducedSquareBasisIndex s ω) (i : ι) :
    RationalHeightLE ((F.associatedGradedBasis e ω hF).repr
      (F.reducedSquareGradedDifference e ω hF (bW a)) i) 1 := by
  rw [F.reducedSquareGradedDifference_basis]
  rcases a with ⟨a, ha⟩
  cases a with
  | inl j =>
    simp only [Sum.elim_inl, map_zero, Finsupp.zero_apply]
    exact rationalHeightLE_zero le_rfl
  | inr j => exact basis_repr_height_one (F.associatedGradedBasis e ω hF) j.val i

theorem reducedSquareGradedDifference_mem_second (x : F.squareFiltration.quotientTop.AssociatedGraded) :
    F.reducedSquareGradedDifference e ω hF x ∈ F.associatedGradedFiltration.layer 2 := by
  have htop : (⊤ : Submodule ℚ F.squareFiltration.quotientTop.AssociatedGraded) ≤
      (F.associatedGradedFiltration.layer 2).comap (F.reducedSquareGradedDifference e ω hF) := by
    rw [← (bW).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    change F.reducedSquareGradedDifference e ω hF (bW a) ∈ F.associatedGradedFiltration.layer 2
    rw [F.reducedSquareGradedDifference_basis]
    rcases a with ⟨a, ha⟩
    cases a with
    | inl i => exact (F.associatedGradedFiltration.layer 2).zero_mem
    | inr i =>
      rw [F.associatedGradedFiltration_layer e ω hF]
      exact Submodule.subset_span ⟨i.val, i.property, rfl⟩
  exact htop (by trivial)

variable (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)

theorem fastGradedRelativeKernel_graded
    (hW : BasisGradedSubmodule bW ωW W.toSubmodule) :
    BasisGradedSubmodule bW ωW (F.fastGradedRelativeKernel W) := by
  intro j x hx
  refine ⟨hW j x hx.1, ?_⟩
  change F.reducedSquareGradedSndMap (basisGradeProjection bW ωW j x) = 0
  unfold reducedSquareGradedSndMap
  rw [F.squareFiltration.quotientTop.associatedGradedMap_gradeProjection F.quotientTop
    (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF)
    (F.quotientTopBasis e ω hF) (fun i => ω i.val) (F.quotientTopBasis_layers e ω hF)
    F.reducedSquareSnd F.reducedSquareSnd_mem j x]
  change basisGradeProjection (F.quotientTop.associatedGradedBasis (F.quotientTopBasis e ω hF)
    (fun i => ω i.val) (F.quotientTopBasis_layers e ω hF)) (fun i => ω i.val) j
      (F.reducedSquareGradedSndMap x) = 0
  rw [show F.reducedSquareGradedSndMap x = 0 from hx.2, map_zero]

theorem fullFastGradedRelative_le_second :
    F.fullFastGradedRelative e ω hF W ≤ F.associatedGradedFiltration.layer 2 := by
  rintro _ ⟨x, _, rfl⟩
  exact F.reducedSquareGradedDifference_mem_second e ω hF x

theorem fullFastGradedRelative_low_projection (j : ℕ) (hj : j < 2)
    (x : F.AssociatedGraded) (hx : x ∈ F.fullFastGradedRelative e ω hF W) :
    basisGradeProjection (F.associatedGradedBasis e ω hF) ω j x = 0 := by
  have hh := F.fullFastGradedRelative_le_second e ω hF W hx
  rw [F.associatedGradedFiltration_layer e ω hF] at hh
  apply (basisCoordinateProjection_eq_zero_iff (F.associatedGradedBasis e ω hF) {i | ω i = j} x).mpr
  apply Submodule.span_mono (Set.image_mono ?_) hh
  intro i hi
  change ω i ≠ j
  change 2 ≤ ω i at hi
  omega

theorem fullFastGradedRelative_graded
    (hW : BasisGradedSubmodule bW ωW W.toSubmodule) :
    BasisGradedSubmodule (F.associatedGradedBasis e ω hF) ω (F.fullFastGradedRelative e ω hF W) := by
  intro j x hx
  by_cases hj : j = 0
  · subst j
    rw [F.fullFastGradedRelative_low_projection e ω hF W 0 (by decide) x hx]
    exact (F.fullFastGradedRelative e ω hF W).zero_mem
  · obtain ⟨y, hy, rfl⟩ := hx
    refine ⟨basisGradeProjection bW ωW (j - 1) y,
      F.fastGradedRelativeKernel_graded e ω hF W hW (j - 1) y hy, ?_⟩
    have he := F.reducedSquareGradedDifference_gradeProjection e ω hF (j - 1) y
    have hdeg : j - 1 + 1 = j := by omega
    simpa only [hdeg] using he

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped TensorProduct

variable {ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)

theorem fullFastGradedRelative_lie_mem {u v : F.AssociatedGraded}
    (hu : u ∈ F.fullFastGradedDiagonal W) (hv : v ∈ F.fullFastGradedRelative e ω hF W) :
    ⁅u, v⁆ ∈ F.fullFastGradedRelative e ω hF W := by
  obtain ⟨z, hz, rfl⟩ := hv
  have hz0 : z ∈ (F.reducedSquareSndSymbolMap (fun _ : Unit => 1)).ker.toSubmodule := hz.2
  obtain ⟨p, hp⟩ := (F.reducedRelativeSquareSymbolMap_range
    (fun _ : Unit => 1) (fun _ => Nat.zero_lt_one)).ge hz0
  obtain ⟨a, ha⟩ := F.polynomialSymbolMap_surjective (fun _ : Unit => 1) u
  have hua : F.adaptedReducedSymbolMap (fun _ : Unit => 1) a ∈
      F.reducedSquareFastDiagonalSubalgebra (fun _ : Unit => 1) W := by
    change F.quotientTopSymbolMap (fun _ : Unit => 1)
      (F.polynomialSymbolMap (fun _ : Unit => 1) a) ∈ _
    rw [ha]
    exact hu
  have hz' : z ∈ F.reducedSquareFastRelativeSubmodule (fun _ : Unit => 1) W := hz
  have hbr := F.reducedSquareFastRelative_action_mem (fun _ : Unit => 1) W
    (fun _ => Nat.zero_lt_one) hua hz'
  refine ⟨⁅F.reducedSquareDiagonalSymbolMap (fun _ : Unit => 1)
    (F.adaptedReducedSymbolMap (fun _ : Unit => 1) a), z⁆, hbr, ?_⟩
  rw [← hp, F.reducedSquareGradedDifference_relative_lie, ha]

theorem realFullFastGradedRelative_lie_mem {u v : ℝ ⊗[ℚ] F.AssociatedGraded}
    (hu : u ∈ realificationLieSubalgebra (F.fullFastGradedDiagonal W))
    (hv : v ∈ (F.fullFastGradedRelative e ω hF W).baseChange ℝ) :
    ⁅u, v⁆ ∈ (F.fullFastGradedRelative e ω hF W).baseChange ℝ :=
  lie_mem_real_baseChange (F.fullFastGradedDiagonal W).toSubmodule
    (F.fullFastGradedRelative e ω hF W) (F.fullFastGradedRelative e ω hF W)
    (fun _ hu _ hv => F.fullFastGradedRelative_lie_mem e ω hF W hu hv) hu hv

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FormalInductionStage
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

theorem exists_formal_induction_stage (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L μ ι κ ν τ σ : Type*} [LieRing L] [LieAlgebra ℚ L]
    [Fintype μ] [Fintype ι] [Fintype κ] [Fintype ν] [Fintype τ] [Fintype σ]
    (F : NilpotentLieFiltration L s) (b : Basis μ ℚ L) (w : μ → ℕ)
    (_hF : ∀ d, F.layer d = Submodule.span ℚ (b '' {i | d ≤ w i}))
    (_hgraded : BasisHomogeneousBrackets b w) (_hs : 2 ≤ s)
    (U : LieSubalgebra ℝ (ℝ ⊗[ℚ] L)) (V K Ebr Ecur : Submodule ℚ L)
    (_hUV : ∀ u ∈ U, ∀ v ∈ V.baseChange ℝ, ⁅u, v⁆ ∈ V.baseChange ℝ)
    (_hV : BasisGradedSubmodule (b.baseChange ℝ) w (V.baseChange ℝ))
    (eK : Basis κ ℚ K) (eBr : Basis ν ℚ Ebr) (eCur : Basis τ ℚ Ecur)
    (f : Basis ι ℚ (L ⧸ V))
    (_hK : ∀ x ∈ K.baseChange ℝ, basisGradeProjection (b.baseChange ℝ) w 1 x = x)
    {j H : ℕ} (_hj : 2 ≤ j) (_hH : 1 ≤ H)
    (_hBrGrade : ∀ x ∈ Ebr.baseChange ℝ, basisGradeProjection (b.baseChange ℝ) w (j - 1) x = x)
    (_hBrU : Ebr.baseChange ℝ ≤ U.toSubmodule)
    (_hBrK : j = 2 → Ebr.baseChange ℝ ≤ K.baseChange ℝ)
    (_hBrV : 2 < j → Ebr.baseChange ℝ ≤ V.baseChange ℝ)
    (_hCurGrade : ∀ x ∈ Ecur.baseChange ℝ, basisGradeProjection (b.baseChange ℝ) w j x = x)
    (_hCurU : Ecur.baseChange ℝ ≤ U.toSubmodule)
    (_hCurProjection : ∀ x ∈ U, basisGradeProjection (b.baseChange ℝ) w j x ∈ Ecur.baseChange ℝ)
    (_hBracketMatrix : ∀ i z, RationalHeightLE (bracketSystemMatrix eBr f (fun z => (eK z : L)) i z) H)
    (_hCurrentMatrix : ∀ i z, RationalHeightLE (subspaceQuotientMatrix eCur f i z) H)
    (_hKernelBasis : ∀ i z, RationalHeightLE (b.repr (eK z : L) i) H)
    (_hBracketBasis : ∀ i z, RationalHeightLE (b.repr (eBr z : L) i) H)
    (_hCurrentBasis : ∀ i z, RationalHeightLE (b.repr (eCur z : L) i) H)
    (_hQuotient : ∀ i z, RationalHeightLE (f.repr (V.mkQ (b z)) i) H)
    (_hStructure : ∀ i z r, RationalHeightLE (b.repr ⁅b i, b z⁆ r) H)
    {p : ℝ} (_hp : 0 ≤ p)
    (_hμ : (Fintype.card μ : ℝ) ≤ p) (_hι : (Fintype.card ι : ℝ) ≤ p)
    (_hκ : (Fintype.card κ : ℝ) ≤ p) (_hν : (Fintype.card ν : ℝ) ≤ p)
    (_hτ : (Fintype.card τ : ℝ) ≤ p) (_hσ : (Fintype.card σ : ℝ) ≤ p)
    (_hjp : (j : ℝ) ≤ p) (_hHp : (H : ℝ) ≤ Real.exp p)
    (T : σ → ℝ) (_hT : ∀ i, Real.exp ((p + C) ^ C) ≤ T i)
    (X : F.FormalInductionState b w U V K eK T j p)
    (_hBracketSource : ∀ α, basisGradeProjection (b.baseChange ℝ) w (j - 1)
      (coefficients X.P.coord α) ∈ Ebr.baseChange ℝ),
    ∃ (Y : F.FormalInductionState b w U V K eK T (j + 1) ((p + C) ^ C))
      (A₁ A₂ B₁ B₂ : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot),
      (A₁ * A₂) * Y.P * (B₂ * B₁) = X.P ∧
      (∀ α, coefficients A₁.coord α ∈ U ∧ coefficients A₂.coord α ∈ U ∧
        coefficients B₁.coord α ∈ U ∧ coefficients B₂.coord α ∈ U) ∧
      (A₁.coord ∈ gradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) ∧
        A₂.coord ∈ gradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) ∧
        B₁.coord ∈ gradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) ∧
        B₂.coord ∈ gradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1)) ∧
      (coefficients A₁.coord 0 = 0 ∧ coefficients A₂.coord 0 = 0 ∧
        coefficients B₁.coord 0 = 0 ∧ coefficients B₂.coord 0 = 0) ∧
      CoefficientBound (b.baseChange ℝ) T (Real.exp ((p + C) ^ C)) A₁.coord ∧
      CoefficientBound (b.baseChange ℝ) T (Real.exp ((p + C) ^ C)) A₂.coord ∧
      CoefficientGrid (b.baseChange ℝ) Y.denominator B₁.coord ∧
      CoefficientGrid (b.baseChange ℝ) Y.denominator B₂.coord := by
  classical
  obtain ⟨D, _, hbracketStage⟩ := exists_uniform_controlled_bracket_stage s
  obtain ⟨E, _, hcurrentStage⟩ := exists_uniform_controlled_current_stage s
  obtain ⟨C, hC, hbudget⟩ := exists_formal_stage_budget D E
  refine ⟨C, hC, ?_⟩
  intro L μ ι κ ν τ σ _ _ _ _ _ _ _ _ F b w hF hgraded hs U V K Ebr Ecur hUV hV
    eK eBr eCur f hK j H hj hH hBrGrade hBrU hBrK hBrV hCurGrade hCurU hCurProjection
    hBracketMatrix hCurrentMatrix hKernelBasis hBracketBasis hCurrentBasis hQuotient hStructure
    p hp hμ hι hκ hν hτ hσ hjp hHp T hT X hBracketSource
  let d := (p + D) ^ D
  let t := p + d
  let u := bracketTransitionBudget t
  let v := bracketConstructionBudget u
  let q := u + v
  let z := (q + E) ^ E
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hu : 0 ≤ u := bracketTransitionBudget_nonneg ht
  have hv : 0 ≤ v := bracketConstructionBudget_nonneg hu
  have hq : 0 ≤ q := add_nonneg hu hv
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hpt : p ≤ t := le_add_of_nonneg_right hd
  have htu : t ≤ u := le_bracketTransitionBudget ht
  have huv : u ≤ v := (bracket_construction_budget_bounds hu).1
  have huq : u ≤ q := le_add_of_nonneg_right hv
  have hvq : v ≤ q := le_add_of_nonneg_left hu
  have hpu : p ≤ u := hpt.trans htu
  have hpq : p ≤ q := hpu.trans huq
  have hcap : d + z + 1 ≤ (p + C) ^ C := hbudget p hp
  have hdCap : d ≤ (p + C) ^ C := by linarith
  have hzCap : z ≤ (p + C) ^ C := by linarith
  have hsumCap : d + z ≤ (p + C) ^ C := by linarith
  have hTpos : ∀ i, 0 < T i := fun i => (Real.exp_pos _).trans_le (hT i)
  have hTD : ∀ i, Real.exp ((p + D) ^ D) ≤ T i :=
    fun i => (Real.exp_le_exp.mpr hdCap).trans (hT i)
  have hk (r : κ) : basisGradeProjection (b.baseChange ℝ) w 1 ((1 : ℝ) ⊗ₜ[ℚ] (eK r : L)) =
      (1 : ℝ) ⊗ₜ[ℚ] (eK r : L) := by
    have h := hK _ (bracketSystemLift_mem eK (Pi.single r 1))
    rw [bracketSystemLift_single] at h
    exact h
  obtain ⟨n₀, A₁, B₁, hn₀, hn₀bound, hAB₁, hAhom₁, hBhom₁, hAnorm₁, hBgrid₁,
    hprod₁, hconstant₁, hgraded₁, hU₁, hbelow₁, hbrackets₁, hlifts₁, hrems₁,
    hrawSystem, hliftControls₁, hderivControls₁⟩ :=
    hbracketStage F b w hF hgraded hs U hUV hV eBr f (fun r => (eK r : L)) hk hj
      hBrGrade hBrU hH X.denominator_pos hBracketMatrix hBracketBasis hQuotient hStructure hp
      hμ hι hκ hν hσ hHp hHp hHp X.denominator_bound T hTD X.P X.mem_U X.graded
      hBracketSource X.S X.R X.lift_system X.S_shift X.R_shift X.S_remainder X.R_remainder
      X.lower_bracket X.S_bound X.R_grid X.small X.rational
      (fun i => basisPolynomialLift (Pi.basisFun ℝ κ) X.S (X.k i)) X.derivative_system
      X.small_shift X.rational_shift X.small_bound X.rational_grid
  let P₁ := A₁⁻¹ * X.P * B₁⁻¹
  let S₁ := fun r => dualAdjoint A₁⁻¹ (X.S r)
  let R₁ := fun r => dualAdjoint B₁ (X.R r)
  have hA₁bound : CoefficientBound (b.baseChange ℝ) T (Real.exp d) A₁.coord :=
    (coefficientBound_iff_norm _ T hTpos (Real.exp_nonneg _) _).mpr hAnorm₁
  have hdt : d ≤ t := le_add_of_nonneg_left hp
  have hExpdt : Real.exp d ≤ Real.exp t := Real.exp_le_exp.mpr hdt
  obtain ⟨a, c, n₁, hn₁, hn₁bound, hmidU, hmidK, hmidLower, hmidLift,
    hmidSystem, hmidRemainders, hmidExtra, hmidEquation, hmidBracket, hmidControls, hmidLiftControls⟩ :=
    F.exists_controlled_bracket_to_current_layer b w hF hs U (V.baseChange ℝ) hUV hV eK hK
      hj hH hn₀ hKernelBasis ht (hμ.trans hpt) (hκ.trans hpt)
      (hHp.trans (Real.exp_le_exp.mpr hpt)) (hn₀bound.trans hExpdt) T hTpos X.P A₁ B₁
      X.mem_U (fun α => hBrU (hAB₁ α).1) (fun α => hBrU (hAB₁ α).2)
      (fun α => hBrGrade _ (hAB₁ α).1) (fun α => hBrGrade _ (hAB₁ α).2)
      hAhom₁ hBhom₁ (fun h α => hBrK h (hAB₁ α).1) (fun h α => hBrK h (hAB₁ α).2)
      (fun h α => hBrV h (hAB₁ α).1) (fun h α => hBrV h (hAB₁ α).2)
      X.horizontal X.lower_log X.S X.R X.small X.rational X.k X.lift_system X.derivative_system
      X.small_remainder X.rational_remainder (fun r α => (hrems₁ r α).1)
      (fun r α => (hrems₁ r α).2.1) (fun r α => (hrems₁ r α).2.2)
      (hA₁bound.mono _ T hTpos hExpdt) hBgrid₁
      (fun r => (hliftControls₁ r).1.mono _ T hTpos hExpdt)
      (fun r => (hliftControls₁ r).2.1)
      (fun i => (hderivControls₁ i).1.mono _ T hTpos
        (div_le_div_of_nonneg_right hExpdt (hTpos i).le))
      (fun i => (hderivControls₁ i).2.1)
      (fun r => (hliftControls₁ r).2.2.1) (fun r => (hliftControls₁ r).2.2.2)
      (fun i => (hderivControls₁ i).2.2.1) (fun i => (hderivControls₁ i).2.2.2)
  let Smap₁ := (dualAdjointAddEquiv A₁⁻¹).toAddMonoidHom.comp
    (basisPolynomialLift (Pi.basisFun ℝ κ) X.S).toAddMonoidHom
  let Rmap₁ := (dualAdjointAddEquiv B₁).toAddMonoidHom.comp
    (basisPolynomialLift (Pi.basisFun ℝ κ) X.R).toAddMonoidHom
  let small₁ := fun i => dualAdjoint A₁⁻¹ (X.small i - formalLogDerivative i A₁) +
    if j = 2 then Smap₁ (a i) else 0
  let rational₁ := fun i => dualAdjoint B₁ (X.rational i) - formalLogDerivative i B₁ +
    if j = 2 then Rmap₁ (c i) else 0
  let k₁ := fun i => if j = 2 then X.k i - a i - c i else X.k i
  let extra₁ := fun i => Smap₁ (k₁ i)
  have hHpu : (H : ℝ) ≤ Real.exp u := hHp.trans (Real.exp_le_exp.mpr hpu)
  obtain ⟨nQ, hnQ, hnQbound, hprojectedBound, hprojectedGrid⟩ :=
    uniform_current_layer_inputs_from_ambient b w f j hn₁ hQuotient hu
      (hμ.trans hpu) (hι.trans hpu) hHpu hn₁bound T hTpos small₁ rational₁
      (fun i => (hmidControls i).1) (fun i => (hmidControls i).2.1)
  let nInput := n₁ * nQ
  have hnInput : 0 < nInput := Nat.mul_pos hn₁ hnQ
  have hn₁Input : n₁ ∣ nInput := dvd_mul_right n₁ nQ
  have hnQInput : nQ ∣ nInput := dvd_mul_left nQ n₁
  have hInputBound : (nInput : ℝ) ≤ Real.exp q := by
    calc
      _ = (n₁ : ℝ) * (nQ : ℝ) := Nat.cast_mul _ _
      _ ≤ Real.exp u * Real.exp v := mul_le_mul hn₁bound hnQbound (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp q := (Real.exp_add _ _).symm
  have hTE : ∀ i, Real.exp ((q + E) ^ E) ≤ T i :=
    fun i => (Real.exp_le_exp.mpr hzCap).trans (hT i)
  have hHq : (H : ℝ) ≤ Real.exp q := hHp.trans (Real.exp_le_exp.mpr hpq)
  have hEuq : Real.exp u ≤ Real.exp q := Real.exp_le_exp.mpr huq
  have hP₁cur : ∀ α, basisGradeProjection (b.baseChange ℝ) w j (coefficients P₁.coord α) ∈ Ecur.baseChange ℝ :=
    fun α => hCurProjection _ (hmidU α)
  obtain ⟨n₂, A₂, B₂, hn₂, hn₂bound, hAB₂, hAhom₂, hBhom₂, hAnorm₂, hBgrid₂,
    hprod₂, hconstant₂, hgraded₂, hU₂, hcurrent₂, hbelow₂, hsystem₂, hshift₂,
    hremainders₂, hK₂, hlower₂, hbracket₂, hextra₂, hlifts₂, hliftRemainders₂,
    hliftControls₂, hderivControls₂⟩ :=
    hcurrentStage F b w hF hgraded hs U (K.baseChange ℝ) hUV hV eCur f hj hCurGrade hCurU
      hH hnInput hCurrentMatrix hCurrentBasis hQuotient hStructure hq (Real.exp_nonneg v)
      (hμ.trans hpq) (hι.trans hpq) (hτ.trans hpq) (hσ.trans hpq) (hjp.trans hpq)
      hHq hHq hHq hInputBound (Real.exp_le_exp.mpr hvq) T hTE P₁
      hmidU hgraded₁ hP₁cur hmidK hmidLower hmidBracket small₁ rational₁ extra₁
      (fun i α => (hmidRemainders i α).1) (fun i α => (hmidRemainders i α).2)
      hmidExtra hmidSystem (fun i => (hmidControls i).2.2.1) (fun i => (hmidControls i).2.2.2)
      hprojectedBound (fun i α => realDenominatorGrid_subset_of_dvd hnQ hnQInput (hprojectedGrid i α))
      S₁ R₁ (fun r => (1 : ℝ) ⊗ₜ[ℚ] (eK r : L))
      (fun r => (hliftControls₁ r).2.2.1) (fun r => (hliftControls₁ r).2.2.2)
      hlifts₁ (fun r α => (hrems₁ r α).1) (fun r α => (hrems₁ r α).2.1)
      (fun r => (hmidLiftControls r).1.mono _ T hTpos hEuq)
      (fun r α => realDenominatorGrid_subset_of_dvd hn₁ hn₁Input ((hmidLiftControls r).2 α))
      (fun i => (hmidControls i).1.mono _ T hTpos (div_le_div_of_nonneg_right hEuq (hTpos i).le))
      (fun i α => realDenominatorGrid_subset_of_dvd hn₁ hn₁Input ((hmidControls i).2.1 α))
  let P₂ := A₂⁻¹ * P₁ * B₂⁻¹
  let S₂ := fun r => dualAdjoint A₂⁻¹ (S₁ r)
  let R₂ := fun r => dualAdjoint B₂ (R₁ r)
  let small₂ := fun i => dualAdjoint A₂⁻¹ (small₁ i - formalLogDerivative i A₂)
  let rational₂ := fun i => dualAdjoint B₂ (rational₁ i) - formalLogDerivative i B₂
  let n := n₀ * n₂
  have hn : 0 < n := Nat.mul_pos hn₀ hn₂
  have hn₀n : n₀ ∣ n := dvd_mul_right n₀ n₂
  have hn₂n : n₂ ∣ n := dvd_mul_left n₂ n₀
  have hnBound : (n : ℝ) ≤ Real.exp ((p + C) ^ C) := by
    calc
      _ = (n₀ : ℝ) * (n₂ : ℝ) := Nat.cast_mul _ _
      _ ≤ Real.exp d * Real.exp z := mul_le_mul hn₀bound hn₂bound (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (d + z) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr hsumCap
  have hEz : Real.exp z ≤ Real.exp ((p + C) ^ C) := Real.exp_le_exp.mpr hzCap
  have hS₁eval (x : κ → ℝ) : basisPolynomialLift (Pi.basisFun ℝ κ) S₁ x = Smap₁ x := by
    rw [basisPolynomialLift_adjoint (hnil := F.realification.lowerCentralSeries_eq_bot)
      (Pi.basisFun ℝ κ) A₁⁻¹ X.S]
    rfl
  have hextraEq : (fun i => dualAdjoint A₂⁻¹ (extra₁ i)) =
      fun i => basisPolynomialLift (Pi.basisFun ℝ κ) S₂ (k₁ i) := by
    funext i
    rw [basisPolynomialLift_adjoint (hnil := F.realification.lowerCentralSeries_eq_bot)
      (Pi.basisFun ℝ κ) A₂⁻¹ S₁]
    change dualAdjoint A₂⁻¹ (Smap₁ (k₁ i)) =
      dualAdjoint A₂⁻¹ (basisPolynomialLift (Pi.basisFun ℝ κ) S₁ (k₁ i))
    rw [hS₁eval]
  have hsystemFinal : PolynomialDerivativeSystemMod ((V.baseChange ℝ).restrictScalars ℚ)
      P₂ small₂ rational₂ (fun i => basisPolynomialLift (Pi.basisFun ℝ κ) S₂ (k₁ i)) := by
    rw [← hextraEq]
    exact hsystem₂
  have hbracketsFinal : ∀ r < (j + 1) - 1, ∀ i α,
      ⁅basisGradeProjection (b.baseChange ℝ) w r (coefficients P₂.coord α),
        (1 : ℝ) ⊗ₜ[ℚ] (eK i : L)⁆ ∈ V.baseChange ℝ := by
    intro r hr i α
    have hrj : r < j := by omega
    have heq := congrArg (fun Q : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L) => coefficients Q α) (hbelow₂ r hrj)
    simp only [coefficients_map, LinearMap.restrictScalars_apply] at heq
    rw [heq]
    exact hbrackets₁ r hrj i α
  let Y : F.FormalInductionState b w U V K eK T (j + 1) ((p + C) ^ C) := {
    P := P₂
    S := S₂
    R := R₂
    small := small₂
    rational := rational₂
    k := k₁
    denominator := n
    denominator_pos := hn
    denominator_bound := hnBound
    constant_zero := hconstant₂.trans (hconstant₁.trans X.constant_zero)
    mem_U := hU₂
    graded := hgraded₂
    horizontal := hK₂
    lower_log := hlower₂
    lower_bracket := hbracketsFinal
    lift_system := hlifts₂
    derivative_system := hsystemFinal
    S_shift := fun r => (hliftControls₂ r).2.2.1
    R_shift := fun r => (hliftControls₂ r).2.2.2
    small_shift := fun i => (hshift₂ i).1
    rational_shift := fun i => (hshift₂ i).2
    S_remainder := fun r α => (hliftRemainders₂ r α).1
    R_remainder := fun r α => (hliftRemainders₂ r α).2
    small_remainder := fun i α => (hremainders₂ i α).1
    rational_remainder := fun i α => (hremainders₂ i α).2
    S_bound := fun r => (hliftControls₂ r).1.mono _ T hTpos hEz
    R_grid := fun r α => realDenominatorGrid_subset_of_dvd hn₂ hn₂n ((hliftControls₂ r).2.1 α)
    small_bound := fun i => (hderivControls₂ i).1.mono _ T hTpos
      (div_le_div_of_nonneg_right hEz (hTpos i).le)
    rational_grid := fun i α => realDenominatorGrid_subset_of_dvd hn₂ hn₂n ((hderivControls₂ i).2 α) }
  refine ⟨Y, A₁, A₂, B₁, B₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (A₁ * A₂) * P₂ * (B₂ * B₁) = X.P
    calc
      _ = A₁ * (A₂ * P₂ * B₂) * B₁ := by group
      _ = A₁ * P₁ * B₁ := by rw [hprod₂]
      _ = X.P := hprod₁
  · intro α
    exact ⟨hBrU (hAB₁ α).1, hCurU (hAB₂ α).1, hBrU (hAB₁ α).2, hCurU (hAB₂ α).2⟩
  · exact ⟨homogeneous_mem_gradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1)
        (j - 1) A₁.coord hAhom₁ (fun α => hBrGrade _ (hAB₁ α).1),
      homogeneous_mem_gradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1)
        j A₂.coord hAhom₂ (fun α => hCurGrade _ (hAB₂ α).1),
      homogeneous_mem_gradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1)
        (j - 1) B₁.coord hBhom₁ (fun α => hBrGrade _ (hAB₁ α).2),
      homogeneous_mem_gradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1)
        j B₂.coord hBhom₂ (fun α => hCurGrade _ (hAB₂ α).2)⟩
  · have hzero₁ : Finsupp.weight (fun _ : σ => (1 : ℕ)) (0 : σ →₀ ℕ) ≠ j - 1 := by simp only [map_zero]; omega
    have hzero₂ : Finsupp.weight (fun _ : σ => (1 : ℕ)) (0 : σ →₀ ℕ) ≠ j := by simp only [map_zero]; omega
    exact ⟨hAhom₁ 0 hzero₁, hAhom₂ 0 hzero₂, hBhom₁ 0 hzero₁, hBhom₂ 0 hzero₂⟩
  · exact hA₁bound.mono _ T hTpos (Real.exp_le_exp.mpr hdCap)
  · have hA₂bound : CoefficientBound (b.baseChange ℝ) T (Real.exp z) A₂.coord :=
      (coefficientBound_iff_norm _ T hTpos (Real.exp_nonneg _) _).mpr hAnorm₂
    exact hA₂bound.mono _ T hTpos hEz
  · exact fun α => realDenominatorGrid_subset_of_dvd hn₀ hn₀n (hBgrid₁ α)
  · exact fun α => realDenominatorGrid_subset_of_dvd hn₂ hn₂n (hBgrid₂ α)

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.FullFastRelativeSpanning
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {ι κ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))

local notation "ωW" => (fun a : ReducedSquareBasisIndex s ω => squareBasisWeight ω (Subtype.val a))
local notation "bW" => F.squareFiltration.quotientTop.associatedGradedBasis
  (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF)
local notation "ωQ" => (fun a : QuotientTopBasisIndex s ω => ω (Subtype.val a))
local notation "bQ" => F.quotientTop.associatedGradedBasis
  (F.quotientTopBasis e ω hF) ωQ (F.quotientTopBasis_layers e ω hF)

theorem reducedSquareGradedSndMap_basis_height (a : ReducedSquareBasisIndex s ω)
    (i : QuotientTopBasisIndex s ω) :
    RationalHeightLE ((bQ).repr (F.reducedSquareGradedSndMap (bW a)) i) 1 := by
  rw [F.reducedSquareGradedSndMap_coordinate e ω hF]
  exact basis_repr_height_one bW a _

variable [Fintype ι] [Fintype κ]

theorem exists_bounded_fast_graded_relative_kernel_generators
    (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)
    (v : κ → F.squareFiltration.quotientTop.AssociatedGraded)
    (hspan : Submodule.span ℚ (Set.range v) = W.toSubmodule)
    {H : ℕ} (hH : 1 ≤ H) (hv : ∀ j i, RationalHeightLE ((bW).repr (v j) i) H) :
    ∃ r : ℕ, r ≤ Fintype.card (QuotientTopBasisIndex s ω) ∧
      ∃ z : κ → F.squareFiltration.quotientTop.AssociatedGraded,
        Submodule.span ℚ (Set.range z) = F.fastGradedRelativeKernel W ∧
        ∀ j i, RationalHeightLE ((bW).repr (z j) i)
          (fastKernelGeneratorHeight (Fintype.card (ReducedSquareBasisIndex s ω))
            (Fintype.card κ) r H) := by
  have hPv (j : κ) (i : QuotientTopBasisIndex s ω) :
      RationalHeightLE ((bQ).repr (F.reducedSquareGradedSndMap (v j)) i)
        ((Fintype.card (ReducedSquareBasisIndex s ω) + 1) *
          H ^ Fintype.card (ReducedSquareBasisIndex s ω)) := by
    simpa only [mul_one, LieHom.coe_toLinearMap] using linearMap_coordinate_height
      bW bQ F.reducedSquareGradedSndMap.toLinearMap
      (F.reducedSquareGradedSndMap_basis_height e ω hF) (v j) (hv j) i
  have hB : 1 ≤ (Fintype.card (ReducedSquareBasisIndex s ω) + 1) *
      H ^ Fintype.card (ReducedSquareBasisIndex s ω) := by
    have hHp : 0 < H := hH
    exact Nat.succ_le_of_lt (by positivity)
  have he := exists_bounded_span_kernel_generators bW bQ
    F.reducedSquareGradedSndMap.toLinearMap v hB hv hPv
  simpa only [hspan, fastKernelGeneratorHeight, fastGradedRelativeKernel,
    LieHom.ker_toSubmodule] using he

theorem exists_bounded_full_fast_relative_generators
    (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)
    (v : κ → F.squareFiltration.quotientTop.AssociatedGraded)
    (hspan : Submodule.span ℚ (Set.range v) = W.toSubmodule)
    {H : ℕ} (hH : 1 ≤ H) (hv : ∀ j i, RationalHeightLE ((bW).repr (v j) i) H) :
    ∃ r : ℕ, r ≤ Fintype.card (QuotientTopBasisIndex s ω) ∧
      ∃ z : κ → F.AssociatedGraded,
        Submodule.span ℚ (Set.range z) = F.fullFastGradedRelative e ω hF W ∧
        ∀ j i, RationalHeightLE ((F.associatedGradedBasis e ω hF).repr (z j) i)
          (fastCoefficientGeneratorHeight (Fintype.card (ReducedSquareBasisIndex s ω))
            (Fintype.card κ) r H) := by
  obtain ⟨r, hr, z, hz, hzh⟩ :=
    F.exists_bounded_fast_graded_relative_kernel_generators e ω hF W v hspan hH hv
  refine ⟨r, hr, (F.reducedSquareGradedDifference e ω hF) ∘ z, ?_, fun j i => ?_⟩
  · rw [fullFastGradedRelative, ← hz, Submodule.map_span, ← Set.range_comp]
  · simpa only [Function.comp_apply, mul_one, fastCoefficientGeneratorHeight] using
      linearMap_coordinate_height bW (F.associatedGradedBasis e ω hF)
        (F.reducedSquareGradedDifference e ω hF)
        (F.reducedSquareGradedDifference_basis_height e ω hF) (z j) (hzh j) i

theorem exists_full_fast_relative_generators_exp
    (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)
    (v : κ → F.squareFiltration.quotientTop.AssociatedGraded)
    (hspan : Submodule.span ℚ (Set.range v) = W.toSubmodule)
    {H : ℕ} (hH : 1 ≤ H) (hv : ∀ j i, RationalHeightLE ((bW).repr (v j) i) H)
    {p : ℝ} (hp : 0 ≤ p)
    (hn : (Fintype.card (ReducedSquareBasisIndex s ω) : ℝ) ≤ p)
    (hm : (Fintype.card κ : ℝ) ≤ p)
    (hq : (Fintype.card (QuotientTopBasisIndex s ω) : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) :
    ∃ H' : ℕ, 1 ≤ H' ∧ (H' : ℝ) ≤ Real.exp ((p + 2) ^ 40) ∧
      ∃ z : κ → F.AssociatedGraded,
        Submodule.span ℚ (Set.range z) = F.fullFastGradedRelative e ω hF W ∧
        ∀ j i, RationalHeightLE ((F.associatedGradedBasis e ω hF).repr (z j) i) H' := by
  obtain ⟨r, hr, z, hz, hzh⟩ :=
    F.exists_bounded_full_fast_relative_generators e ω hF W v hspan hH hv
  exact ⟨_, fastCoefficientGeneratorHeight_pos _ _ _ _ hH,
    fastCoefficientGeneratorHeight_le_exp _ _ _ _ hp hn hm
      ((Nat.cast_le.mpr hr).trans hq) hHp, z, hz, hzh⟩

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.UniformFormalInductionIteration
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def formalIterationBudget (C : ℕ) (p : ℝ) : ℕ → ℝ
  | 0 => p
  | n + 1 => (formalIterationBudget C p n + C) ^ C

@[simp] theorem formalIterationBudget_zero (C : ℕ) (p : ℝ) : formalIterationBudget C p 0 = p := rfl

@[simp] theorem formalIterationBudget_succ (C : ℕ) (p : ℝ) (n : ℕ) :
    formalIterationBudget C p (n + 1) = (formalIterationBudget C p n + C) ^ C := rfl

theorem formalIterationBudget_nonneg (C : ℕ) {p : ℝ} (hp : 0 ≤ p) (n : ℕ) :
    0 ≤ formalIterationBudget C p n := by
  induction n with
  | zero => exact hp
  | succ n ih => exact pow_nonneg (add_nonneg ih (Nat.cast_nonneg C)) C

theorem formalIterationBudget_monotone {C : ℕ} (hC : 2 ≤ C) {p : ℝ} (hp : 0 ≤ p) :
    Monotone (formalIterationBudget C p) := by
  apply monotone_nat_of_le_succ
  intro n
  have hn := formalIterationBudget_nonneg C hp n
  have hCr : (2 : ℝ) ≤ C := Nat.cast_le.mpr hC
  calc
    formalIterationBudget C p n ≤ formalIterationBudget C p n + C := le_add_of_nonneg_right (Nat.cast_nonneg C)
    _ ≤ (formalIterationBudget C p n + C) ^ C := by
      simpa only [pow_one] using pow_le_pow_right₀
        (by linarith : (1 : ℝ) ≤ formalIterationBudget C p n + C) (show 1 ≤ C by omega)

theorem formalIterationBudget_ge {C : ℕ} (hC : 2 ≤ C) {p : ℝ} (hp : 0 ≤ p) (n : ℕ) :
    p ≤ formalIterationBudget C p n := formalIterationBudget_monotone hC hp (Nat.zero_le n)

noncomputable def formalIterationPolynomial (C : ℕ) : ℕ → Polynomial ℕ
  | 0 => Polynomial.X
  | n + 1 => (formalIterationPolynomial C n + Polynomial.C C) ^ C

theorem formalIterationPolynomial_eval (C n : ℕ) (p : ℝ) :
    (formalIterationPolynomial C n).eval₂ (Nat.castRingHom ℝ) p = formalIterationBudget C p n := by
  induction n with
  | zero => simp [formalIterationPolynomial]
  | succ n ih => simp [formalIterationPolynomial, Polynomial.eval₂_pow, ih]

theorem exists_formal_iteration_uniform_budget (C n : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ p : ℝ, 0 ≤ p →
      (n + 1 : ℝ) * formalIterationBudget C p n ≤ (p + D) ^ D := by
  obtain ⟨D, hD, hbound⟩ := exists_natPolynomial_eval_budget
    (Polynomial.C (n + 1) * formalIterationPolynomial C n)
  refine ⟨D, hD, fun p hp => ?_⟩
  have h := hbound p hp
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, formalIterationPolynomial_eval] at h
  change ((n + 1 : ℕ) : ℝ) * formalIterationBudget C p n ≤ (p + D) ^ D at h
  simpa only [Nat.cast_add, Nat.cast_one] using h

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

theorem exists_formal_induction_iteration (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L μ ι κ σ : Type*} [LieRing L] [LieAlgebra ℚ L]
    [Fintype μ] [Fintype ι] [Fintype κ] [Fintype σ]
    (F : NilpotentLieFiltration L s) (b : Basis μ ℚ L) (w : μ → ℕ)
    (_hF : ∀ d, F.layer d = Submodule.span ℚ (b '' {i | d ≤ w i}))
    (_hgraded : BasisHomogeneousBrackets b w) (_hs : 2 ≤ s)
    (U : LieSubalgebra ℝ (ℝ ⊗[ℚ] L)) (V K : Submodule ℚ L)
    (_hUV : ∀ u ∈ U, ∀ v ∈ V.baseChange ℝ, ⁅u, v⁆ ∈ V.baseChange ℝ)
    (_hU : BasisGradedSubmodule (b.baseChange ℝ) w U.toSubmodule)
    (_hV : BasisGradedSubmodule (b.baseChange ℝ) w (V.baseChange ℝ))
    (eK : Basis κ ℚ K) (f : Basis ι ℚ (L ⧸ V))
    (_hK : ∀ x ∈ K.baseChange ℝ, basisGradeProjection (b.baseChange ℝ) w 1 x = x)
    {H : ℕ} (_hH : 1 ≤ H)
    (G : ∀ j, 2 ≤ j → j ≤ s → FormalStageGeometry b w U V K eK f j H)
    (_hKernelBasis : ∀ i z, RationalHeightLE (b.repr (eK z : L) i) H)
    (_hQuotient : ∀ i z, RationalHeightLE (f.repr (V.mkQ (b z)) i) H)
    (_hStructure : ∀ i z r, RationalHeightLE (b.repr ⁅b i, b z⁆ r) H)
    {p : ℝ} (_hp : 0 ≤ p)
    (_hμ : (Fintype.card μ : ℝ) ≤ p) (_hι : (Fintype.card ι : ℝ) ≤ p)
    (_hκ : (Fintype.card κ : ℝ) ≤ p) (_hσ : (Fintype.card σ : ℝ) ≤ p)
    (_hRanks : ∀ j hj hjs, ((G j hj hjs).bracketRank : ℝ) ≤ p ∧
      ((G j hj hjs).currentRank : ℝ) ≤ p)
    (_hsp : (s : ℝ) ≤ p) (_hHp : (H : ℝ) ≤ Real.exp p)
    (T : σ → ℝ) (_hT : ∀ i, Real.exp (formalIterationBudget C p (s - 1)) ≤ T i)
    (X : F.FormalInductionState b w U V K eK T 2 p),
    Nonempty (F.FormalInductionRun b w U V K eK T X.P (s - 1)
      (formalIterationBudget C p (s - 1))) := by
  classical
  obtain ⟨C, hC, hstage⟩ := exists_formal_induction_stage s
  refine ⟨C, hC, ?_⟩
  intro L μ ι κ σ _ _ _ _ _ _ F b w hF hgraded hs U V K hUV hU hV eK f hK H hH G
    hKernelBasis hQuotient hStructure p hp hμ hι hκ hσ hRanks hsp hHp T hT X
  have hTpos : ∀ i, 0 < T i := fun i => (Real.exp_pos _).trans_le (hT i)
  have hrun : ∀ r, r ≤ s - 1 →
      Nonempty (F.FormalInductionRun b w U V K eK T X.P r (formalIterationBudget C p r)) := by
    intro r
    induction r with
    | zero =>
      intro _
      exact ⟨FormalInductionRun.start X⟩
    | succ r ih =>
      intro hr
      obtain ⟨W⟩ := ih (by omega)
      have hj : 2 ≤ 2 + r := by omega
      have hjs : 2 + r ≤ s := by omega
      let g := G (2 + r) hj hjs
      have hpq : p ≤ formalIterationBudget C p r := formalIterationBudget_ge hC hp r
      have hq : 0 ≤ formalIterationBudget C p r := formalIterationBudget_nonneg C hp r
      have hnext : formalIterationBudget C p r ≤ formalIterationBudget C p (r + 1) :=
        formalIterationBudget_monotone hC hp (Nat.le_succ r)
      have hcutoff : ∀ i, Real.exp ((formalIterationBudget C p r + C) ^ C) ≤ T i := by
        intro i
        exact (Real.exp_le_exp.mpr (formalIterationBudget_monotone hC hp hr)).trans (hT i)
      have hν : (Fintype.card (Fin g.bracketRank) : ℝ) ≤ formalIterationBudget C p r := by
        simpa only [Fintype.card_fin] using (hRanks (2 + r) hj hjs).1.trans hpq
      have hτ : (Fintype.card (Fin g.currentRank) : ℝ) ≤ formalIterationBudget C p r := by
        simpa only [Fintype.card_fin] using (hRanks (2 + r) hj hjs).2.trans hpq
      have hjp : ((2 + r : ℕ) : ℝ) ≤ formalIterationBudget C p r :=
        (Nat.cast_le.mpr hjs).trans (hsp.trans hpq)
      obtain ⟨Y, A₁, A₂, B₁, B₂, hfactor, hmem, hdeg, hzero,
        hA₁bound, hA₂bound, hB₁grid, hB₂grid⟩ :=
        hstage F b w hF hgraded hs U V K g.bracketSpace g.currentSpace hUV hV
          eK g.bracketBasis g.currentBasis f hK hj hH
          g.bracket_grade g.bracket_U g.bracket_K g.bracket_V
          g.current_grade g.current_U g.current_projection
          g.bracket_matrix_height g.current_matrix_height hKernelBasis
          g.bracket_basis_height g.current_basis_height hQuotient hStructure hq
          (hμ.trans hpq) (hι.trans hpq) (hκ.trans hpq) hν hτ (hσ.trans hpq) hjp
          (hHp.trans (Real.exp_le_exp.mpr hpq)) T hcutoff W.state
          (W.state.bracket_source g hU hj)
      exact ⟨W.extend hnext hTpos Y A₁ A₂ B₁ B₂ hfactor
        ⟨fun α => (hmem α).1, hdeg.1, hzero.1⟩
        ⟨fun α => (hmem α).2.1, hdeg.2.1, hzero.2.1⟩
        ⟨fun α => (hmem α).2.2.1, hdeg.2.2.1, hzero.2.2.1⟩
        ⟨fun α => (hmem α).2.2.2, hdeg.2.2.2, hzero.2.2.2⟩
        hA₁bound hA₂bound hB₁grid hB₂grid⟩
  exact hrun (s - 1) le_rfl

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

theorem exists_uniform_formal_induction_iteration (s : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧
    ∀ {L μ ι κ σ : Type*} [LieRing L] [LieAlgebra ℚ L]
    [Fintype μ] [Fintype ι] [Fintype κ] [Fintype σ]
    (F : NilpotentLieFiltration L s) (b : Basis μ ℚ L) (w : μ → ℕ)
    (_hF : ∀ d, F.layer d = Submodule.span ℚ (b '' {i | d ≤ w i}))
    (_hgraded : BasisHomogeneousBrackets b w) (_hs : 2 ≤ s)
    (U : LieSubalgebra ℝ (ℝ ⊗[ℚ] L)) (V K : Submodule ℚ L)
    (_hUV : ∀ u ∈ U, ∀ v ∈ V.baseChange ℝ, ⁅u, v⁆ ∈ V.baseChange ℝ)
    (_hU : BasisGradedSubmodule (b.baseChange ℝ) w U.toSubmodule)
    (_hV : BasisGradedSubmodule (b.baseChange ℝ) w (V.baseChange ℝ))
    (eK : Basis κ ℚ K) (f : Basis ι ℚ (L ⧸ V))
    (_hK : ∀ x ∈ K.baseChange ℝ, basisGradeProjection (b.baseChange ℝ) w 1 x = x)
    {H : ℕ} (_hH : 1 ≤ H)
    (G : ∀ j, 2 ≤ j → j ≤ s → FormalStageGeometry b w U V K eK f j H)
    (_hKernelBasis : ∀ i z, RationalHeightLE (b.repr (eK z : L) i) H)
    (_hQuotient : ∀ i z, RationalHeightLE (f.repr (V.mkQ (b z)) i) H)
    (_hStructure : ∀ i z r, RationalHeightLE (b.repr ⁅b i, b z⁆ r) H)
    {p : ℝ} (_hp : 0 ≤ p)
    (_hμ : (Fintype.card μ : ℝ) ≤ p) (_hι : (Fintype.card ι : ℝ) ≤ p)
    (_hκ : (Fintype.card κ : ℝ) ≤ p) (_hσ : (Fintype.card σ : ℝ) ≤ p)
    (_hRanks : ∀ j hj hjs, ((G j hj hjs).bracketRank : ℝ) ≤ p ∧
      ((G j hj hjs).currentRank : ℝ) ≤ p)
    (_hsp : (s : ℝ) ≤ p) (_hHp : (H : ℝ) ≤ Real.exp p)
    (T : σ → ℝ) (_hT : ∀ i, Real.exp ((p + D) ^ D) ≤ T i)
    (X : F.FormalInductionState b w U V K eK T 2 p),
    ∃ q : ℝ, p ≤ q ∧ 0 ≤ q ∧ q ≤ (p + D) ^ D ∧
      ∃ W : F.FormalInductionRun b w U V K eK T X.P (s - 1) q,
        (W.denominator : ℝ) ≤ Real.exp ((p + D) ^ D) := by
  obtain ⟨C, hC, hiteration⟩ := exists_formal_induction_iteration s
  obtain ⟨D, hD, hbudget⟩ := exists_formal_iteration_uniform_budget C (s - 1)
  refine ⟨D, hD, ?_⟩
  intro L μ ι κ σ _ _ _ _ _ _ F b w hF hgraded hs U V K hUV hU hV eK f hK H hH G
    hKernelBasis hQuotient hStructure p hp hμ hι hκ hσ hRanks hsp hHp T hT X
  let q := formalIterationBudget C p (s - 1)
  have hpq : p ≤ q := formalIterationBudget_ge hC hp (s - 1)
  have hq : 0 ≤ q := formalIterationBudget_nonneg C hp (s - 1)
  have htotal : ((s - 1 : ℕ) + 1 : ℝ) * q ≤ (p + D) ^ D := hbudget p hp
  have hqcap : q ≤ (p + D) ^ D := by
    have hmul := mul_nonneg (Nat.cast_nonneg (s - 1) : (0 : ℝ) ≤ (s - 1 : ℕ)) hq
    nlinarith
  have hT' : ∀ i, Real.exp (formalIterationBudget C p (s - 1)) ≤ T i :=
    fun i => (Real.exp_le_exp.mpr hqcap).trans (hT i)
  obtain ⟨W⟩ := hiteration F b w hF hgraded hs U V K hUV hU hV eK f hK hH G
    hKernelBasis hQuotient hStructure hp hμ hι hκ hσ hRanks hsp hHp T hT' X
  exact ⟨q, hpq, hq, hqcap, W, W.denominator_bound.trans (Real.exp_le_exp.mpr htotal)⟩

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.FullFastCoefficientCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped Matrix

def FullFastCoefficientCoordinateSpec (s C : ℕ) : Prop :=
  ∀ {σ ι κ L : Type*} [Fintype σ] [Fintype ι] [Fintype κ] [LieRing L] [LieAlgebra ℚ L]
    (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i})) (w : σ → ℕ)
    (hw : ∀ i, 0 < w i)
    (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)
    (_hW : BasisGradedSubmodule
      (F.squareFiltration.quotientTop.associatedGradedBasis (F.reducedSquareBasis e ω hF)
        (fun a : ReducedSquareBasisIndex s ω => squareBasisWeight ω a.val)
        (F.reducedSquareBasis_layers e ω hF))
      (fun a : ReducedSquareBasisIndex s ω => squareBasisWeight ω a.val) W.toSubmodule)
    (v : κ → F.squareFiltration.quotientTop.AssociatedGraded)
    (_hspan : Submodule.span ℚ (Set.range v) = W.toSubmodule)
    {H : ℕ} (_hH : 1 ≤ H)
    (_hv : ∀ j i, RationalHeightLE
      ((F.squareFiltration.quotientTop.associatedGradedBasis (F.reducedSquareBasis e ω hF)
        (fun a : ReducedSquareBasisIndex s ω => squareBasisWeight ω a.val)
        (F.reducedSquareBasis_layers e ω hF)).repr (v j) i) H)
    {p : ℝ} (_hp : 0 ≤ p) (_hι : (Fintype.card ι : ℝ) ≤ p)
    (_hσ : (Fintype.card σ : ℝ) ≤ p) (_hκ : (Fintype.card κ : ℝ) ≤ p)
    (_hHp : (H : ℝ) ≤ Real.exp p),
    let U := F.fastPointwiseSquare e ω hF w W
    let J := F.realFirstCoefficientFastSubmodule w hw (F.reducedSquareFastRelativeSubmodule w U)
    ∃ d : ℕ, d ≤ Fintype.card ι * (s + 2) * (Fintype.card σ + 1) ^ (s + 1) ∧
      ∃ rows : Fin d → FirstCoefficientIndex w ω, Function.Injective rows ∧
      ∃ b : Basis (Fin d) ℝ (F.RealFirstCoefficientModule w ⧸ J),
      ∃ R : (Fin d → ℝ) →ₗ[ℝ] F.RealFirstCoefficientModule w,
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        (∀ l x, F.FirstCoefficientGrid e ω hF w l x →
          b.equivFun (J.mkQ x) ∈ realDenominatorGrid (m * l)) ∧
        (∀ l (y : Fin d → ℝ), y ∈ realDenominatorGrid l →
          F.FirstCoefficientGrid e ω hF w (m * l) (R y)) ∧
        (∀ y : Fin d → ℝ, J.mkQ (R y) = b.equivFun.symm y) ∧
        (∀ (T : σ → ℝ), (∀ i, 0 < T i) → ∀ M : ℝ, 0 ≤ M →
          (∀ x, F.FirstCoefficientSlowBound e ω hF w T M x → ∀ i,
            |b.equivFun (J.mkQ x) i| ≤
              Real.exp ((p + C) ^ C) * M / monomialScale T (rows i).val.1) ∧
          (∀ y : Fin d → ℝ, (∀ i, |y i| ≤ M / monomialScale T (rows i).val.1) →
            F.FirstCoefficientSlowBound e ω hF w T (Real.exp ((p + C) ^ C) * M) (R y))) ∧
        (∀ i j, (rows j).val.1 ≠ i.val.1 →
          b.repr (J.mkQ (F.realFirstCoefficientBasis e ω hF w i)) j = 0) ∧
        ∀ (g : F.RealAdaptedPolynomialGroup w)
          (hg : (F.adaptedReducedRealSymbolHom w g).coord ∈
            realificationLieSubalgebra (F.reducedSquareFastDiagonalSubalgebra w U))
          (a c : Fin d), ω (rows a).val.2 ≤ ω (rows c).val.2 →
            LinearMap.toMatrix b b (F.realFastCoefficientAdjoint w hw U g hg).toLinearMap a c =
              (1 : Matrix (Fin d) (Fin d) ℝ) a c

theorem exists_fullFast_coefficient_coordinate_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ FullFastCoefficientCoordinateSpec s C := by
  have hex := exists_uniform_fast_coefficient_coordinate_bound s
  obtain ⟨c, _, hcoords⟩ := hex
  let Q : Polynomial ℕ := 3 * (Polynomial.X + Polynomial.C (s + 2)) ^ (s + 2) *
    (Polynomial.X + 1) + 2 * Polynomial.X + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((Q + Polynomial.C c) ^ c)
  refine ⟨C, hC, ?_⟩
  intro σ ι κ L _ _ _ _ _ F e ω hF w hw W hW v hspan H hH hv p hp hι hσ hκ hHp U J
  classical
  let : Finite (ReducedSquareSymbolIndex s w ω) := F.reducedSquareSymbolIndex_finite e ω hF w hw
  let : Fintype (ReducedSquareSymbolIndex s w ω) := Fintype.ofFinite _
  let : Finite (QuotientTopSymbolIndex s w ω) := F.quotientTopSymbolIndex_finite e ω hF w hw
  let : Fintype (QuotientTopSymbolIndex s w ω) := Fintype.ofFinite _
  let bW := F.reducedSquareBasis e ω hF
  let ωW := fun a : ReducedSquareBasisIndex s ω => squareBasisWeight ω a.val
  let v' := F.squareFiltration.quotientTop.pointwiseSymbolSpanningFamily bW ωW
    (F.reducedSquareBasis_layers e ω hF) w v
  have hU : BasisBlockInvariant (F.reducedSquareSymbolBasis e ω hF w)
      (fun i => i.val.1) U.toSubmodule :=
    F.squareFiltration.quotientTop.symbolPointwiseSubalgebra_blockInvariant bW ωW
      (F.reducedSquareBasis_layers e ω hF) w W
  have hspan' : Submodule.span ℚ (Set.range v') = U.toSubmodule :=
    F.squareFiltration.quotientTop.pointwiseSymbolSpanningFamily_span bW ωW
      (F.reducedSquareBasis_layers e ω hF) w W hW v hspan
  have hv' : ∀ j i, RationalHeightLE ((F.reducedSquareSymbolBasis e ω hF w).repr (v' j) i) H :=
    F.squareFiltration.quotientTop.pointwiseSymbolSpanningFamily_height bW ωW
      (F.reducedSquareBasis_layers e ω hF) w v hH hv
  let q := reducedMatrixParameter s p
  have hq : 0 ≤ q := reducedMatrixParameter_nonneg s hp
  have hpq : p ≤ q := le_reducedMatrixParameter s hp
  have hdims := F.reduced_lift_matrix_dimensions e ω hF w hw hp hι hσ hκ
  have hcount : (Fintype.card (ReducedSquareSymbolIndex s w ω × κ) : ℝ) ≤ q := by
    simpa only [Fintype.card_prod] using hdims.2.2
  have hfinal : (q + c) ^ c ≤ (p + C) ^ C := by
    simpa [Q, q, reducedMatrixParameter, Polynomial.eval₂_pow] using hbudget p hp
  have hraw := hcoords F e ω hF w hw U hU v' hspan' hH hv' hq
    (hι.trans hpq) (hσ.trans hpq) hcount (hHp.trans (Real.exp_le_exp.mpr hpq))
  obtain ⟨d, hdim, rows, hinj, b, R, m, hm, hmp, hproj, hlift, hright, hweighted, hblock, haction⟩ := hraw
  have hexp : Real.exp ((q + c) ^ c) ≤ Real.exp ((p + C) ^ C) := Real.exp_le_exp.mpr hfinal
  refine ⟨d, hdim, rows, hinj, b, R, m, hm, hmp.trans hexp, hproj, hlift, hright, ?_, hblock, haction⟩
  intro T hT M hM
  obtain ⟨hproj', hlift'⟩ := hweighted T hT M hM
  constructor
  · intro x hx i
    exact (hproj' x hx i).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hexp hM) (monomialScale_pos T hT _).le)
  · intro y hy i
    exact (hlift' y hy i).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hexp hM) (monomialScale_pos T hT _).le)

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.TerminalControlledFactorization
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {ι κ L : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι] [Fintype κ] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))

local notation "ωW" => (fun a : ReducedSquareBasisIndex s ω => squareBasisWeight ω (Subtype.val a))
local notation "bW" => F.squareFiltration.quotientTop.associatedGradedBasis
  (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF)

theorem exists_full_fast_quotient_bases
    (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)
    (v : κ → F.squareFiltration.quotientTop.AssociatedGraded)
    (hspan : Submodule.span ℚ (Set.range v) = W.toSubmodule)
    {H : ℕ} (hH : 1 ≤ H) (hv : ∀ j i, RationalHeightLE ((bW).repr (v j) i) H)
    {p : ℝ} (hp : 0 ≤ p)
    (hdim : 2 * (Fintype.card ι : ℝ) + (Fintype.card κ : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) :
    ∃ H' : ℕ, H ≤ H' ∧ 1 ≤ H' ∧ (H' : ℝ) ≤ Real.exp ((p + 2) ^ 294) ∧
      ∃ dU : ℕ, dU ≤ Fintype.card ι ∧
      ∃ fU : Basis (Fin dU) ℚ (F.AssociatedGraded ⧸ (F.fullFastGradedDiagonal W).toSubmodule),
      ∃ dV : ℕ, dV ≤ Fintype.card ι ∧
      ∃ fV : Basis (Fin dV) ℚ (F.AssociatedGraded ⧸ F.fullFastGradedRelative e ω hF W),
        (∀ i j, RationalHeightLE (fU.repr ((F.fullFastGradedDiagonal W).toSubmodule.mkQ
          (F.associatedGradedBasis e ω hF j)) i) H') ∧
        (∀ i j, RationalHeightLE (fV.repr ((F.fullFastGradedRelative e ω hF W).mkQ
          (F.associatedGradedBasis e ω hF j)) i) H') := by
  have hn0 : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  have hm0 : 0 ≤ (Fintype.card κ : ℝ) := Nat.cast_nonneg _
  have hm : (Fintype.card κ : ℝ) ≤ p := by linarith
  have hUcard : (Fintype.card (κ ⊕ TopGradedBasisIndex s ω) : ℝ) ≤ p := by
    have h := Nat.cast_le (α := ℝ).mpr (fullFastDiagonalGenerators_card (κ := κ) (s := s) ω)
    push_cast at h
    linarith
  obtain ⟨HU, hHU, hHUp, dU, hdU, fU, hfU⟩ := exists_submodule_quotient_basis_exp
    (F.associatedGradedBasis e ω hF) (F.fullFastGradedDiagonal W).toSubmodule
    (F.fullFastDiagonalGenerators e ω hF v) (F.fullFastDiagonalGenerators_span e ω hF W v hspan)
    hH (F.fullFastDiagonalGenerators_height e ω hF v hH hv) hp hUcard hHp
  have hn : (Fintype.card (ReducedSquareBasisIndex s ω) : ℝ) ≤ p := by
    have hcard : Fintype.card (ReducedSquareBasisIndex s ω) ≤ 2 * Fintype.card ι :=
      (Fintype.card_subtype_le _).trans (card_squareBasis_index_le ω)
    have h := Nat.cast_le (α := ℝ).mpr hcard
    push_cast at h
    linarith
  have hq : (Fintype.card (QuotientTopBasisIndex s ω) : ℝ) ≤ p := by
    have h := Nat.cast_le (α := ℝ).mpr
      (Fintype.card_subtype_le (fun i : ι => ¬ s + 1 ≤ ω i))
    linarith
  obtain ⟨Hz, hHz, hHzp, z, hz, hzh⟩ :=
    F.exists_full_fast_relative_generators_exp e ω hF W v hspan hH hv hp hn hm hq hHp
  obtain ⟨HV, hHV, hHVp, dV, hdV, fV, hfV⟩ := exists_submodule_quotient_basis_exp
    (F.associatedGradedBasis e ω hF) (F.fullFastGradedRelative e ω hF W) z hz hHz hzh
    (by positivity : 0 ≤ (p + 2) ^ 40)
    (hm.trans (le_power_budget hp (by decide : 1 ≤ 40))) hHzp
  have hVbudget : (HV : ℝ) ≤ Real.exp ((p + 2) ^ 294) :=
    exponential_budget_comp hp (by positivity) 40 7 le_rfl hHVp
  have hUbudget : (HU : ℝ) ≤ Real.exp ((p + 2) ^ 294) := hHUp.trans
    (Real.exp_le_exp.mpr (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ p + 2) (by decide : 7 ≤ 294)))
  have hbudget : (H : ℝ) ≤ Real.exp ((p + 2) ^ 294) :=
    hHp.trans (Real.exp_le_exp.mpr (le_power_budget hp (by decide : 1 ≤ 294)))
  refine ⟨max H (max HU HV), Nat.le_max_left _ _, hH.trans (Nat.le_max_left _ _), ?_,
    dU, hdU, fU, dV, hdV, fV, ?_, ?_⟩
  · rw [Nat.cast_max, Nat.cast_max]
    exact max_le hbudget (max_le hUbudget hVbudget)
  · intro i j
    exact (hfU i j).mono ((Nat.le_max_left HU HV).trans (Nat.le_max_right _ _))
  · intro i j
    exact (hfV i j).mono ((Nat.le_max_right HU HV).trans (Nat.le_max_right _ _))

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

theorem exists_uniform_formal_induction_factorization (s : ℕ) :
    ∃ E : ℕ, 2 ≤ E ∧
    ∀ {L μ ι κ σ : Type*} [LieRing L] [LieAlgebra ℚ L]
    [Fintype μ] [Fintype ι] [Fintype κ] [Fintype σ]
    (F : NilpotentLieFiltration L s) (b : Basis μ ℚ L) (w : μ → ℕ)
    (_hF : ∀ d, F.layer d = Submodule.span ℚ (b '' {i | d ≤ w i}))
    (_hgraded : BasisHomogeneousBrackets b w) (_hs : 2 ≤ s)
    (U : LieSubalgebra ℝ (ℝ ⊗[ℚ] L)) (V K : Submodule ℚ L)
    (_hUV : ∀ u ∈ U, ∀ v ∈ V.baseChange ℝ, ⁅u, v⁆ ∈ V.baseChange ℝ)
    (_hU : BasisGradedSubmodule (b.baseChange ℝ) w U.toSubmodule)
    (_hV : BasisGradedSubmodule (b.baseChange ℝ) w (V.baseChange ℝ))
    (eK : Basis κ ℚ K) (f : Basis ι ℚ (L ⧸ V))
    (_hK : ∀ x ∈ K.baseChange ℝ, basisGradeProjection (b.baseChange ℝ) w 1 x = x)
    {H : ℕ} (_hH : 1 ≤ H)
    (G : ∀ j, 2 ≤ j → j ≤ s → FormalStageGeometry b w U V K eK f j H)
    (_hKernelBasis : ∀ i z, RationalHeightLE (b.repr (eK z : L) i) H)
    (_hQuotient : ∀ i z, RationalHeightLE (f.repr (V.mkQ (b z)) i) H)
    (_hStructure : ∀ i z r, RationalHeightLE (b.repr ⁅b i, b z⁆ r) H)
    {p : ℝ} (_hp : 0 ≤ p)
    (_hμ : (Fintype.card μ : ℝ) ≤ p) (_hι : (Fintype.card ι : ℝ) ≤ p)
    (_hκ : (Fintype.card κ : ℝ) ≤ p) (_hσ : (Fintype.card σ : ℝ) ≤ p)
    (_hRanks : ∀ j hj hjs, ((G j hj hjs).bracketRank : ℝ) ≤ p ∧
      ((G j hj hjs).currentRank : ℝ) ≤ p)
    (_hsp : (s : ℝ) ≤ p) (_hHp : (H : ℝ) ≤ Real.exp p)
    (T : σ → ℝ) (_hT : ∀ i, Real.exp ((p + E) ^ E) ≤ T i)
    (X : F.FormalInductionState b w U V K eK T 2 p),
    ∃ q : ℝ, p ≤ q ∧ 0 ≤ q ∧ q ≤ (p + E) ^ E ∧
      ∃ W : F.FormalInductionRun b w U V K eK T X.P (s - 1) q,
        (W.denominator : ℝ) ≤ Real.exp ((p + E) ^ E) ∧
        ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + E) ^ E) ∧ W.denominator ∣ m ∧
          CoefficientBound (b.baseChange ℝ) T (Real.exp ((p + E) ^ E)) W.left.prod.coord ∧
          CoefficientGrid (b.baseChange ℝ) m W.right.prod.coord ∧
          F.FormalCorrectionProperty b w U W.left.prod ∧
          F.FormalCorrectionProperty b w U W.right.prod := by
  obtain ⟨D, _, hiteration⟩ := exists_uniform_formal_induction_iteration s
  obtain ⟨C, _, hproducts⟩ := exists_formal_induction_run_product_controls s
  let Q : Polynomial ℕ := (Polynomial.X + Polynomial.C D) ^ D
  obtain ⟨E, hE, hbudget⟩ := exists_natPolynomial_eval_budget (Q + (Q + Polynomial.C C) ^ C)
  refine ⟨E, hE, ?_⟩
  intro L μ ι κ σ _ _ _ _ _ _ F b w hF hgraded hs U V K hUV hU hV eK f hK H hH G
    hKernelBasis hQuotient hStructure p hp hμ hι hκ hσ hRanks hsp hHp T hT X
  let t := (p + D) ^ D
  let z := (t + C) ^ C
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have htotal : t + z ≤ (p + E) ^ E := by
    simpa [Q, t, z, Polynomial.eval₂_pow] using hbudget p hp
  have htcap : t ≤ (p + E) ^ E := by linarith
  have hzcap : z ≤ (p + E) ^ E := by linarith
  have hT' : ∀ i, Real.exp ((p + D) ^ D) ≤ T i :=
    fun i => (Real.exp_le_exp.mpr htcap).trans (hT i)
  obtain ⟨q, hpq, hq, hqt, W, hWden⟩ :=
    hiteration F b w hF hgraded hs U V K hUV hU hV eK f hK hH G
      hKernelBasis hQuotient hStructure hp hμ hι hκ hσ hRanks hsp hHp T hT' X
  have hpt : p ≤ t := hpq.trans hqt
  have hTpos : ∀ i, 0 < T i := fun i => (Real.exp_pos _).trans_le (hT i)
  obtain ⟨m, hm, hmp, hdm, hleft, hright, hleftGood, hrightGood⟩ :=
    hproducts F b w hF hgraded hTpos (Nat.sub_le s 1) W hH hStructure ht hqt
      (hμ.trans hpt) (hσ.trans hpt) (hHp.trans (Real.exp_le_exp.mpr hpt)) hWden
  exact ⟨q, hpq, hq, hqt.trans htcap, W,
    hWden.trans (Real.exp_le_exp.mpr htcap), m, hm,
    hmp.trans (Real.exp_le_exp.mpr hzcap), hdm,
    hleft.mono _ T hTpos (Real.exp_le_exp.mpr hzcap), hright, hleftGood, hrightGood⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

theorem exists_formal_stepDrop_subalgebra_factorization (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L μ υ χ ι κ σ : Type*} [LieRing L] [LieAlgebra ℚ L]
    [Fintype μ] [Fintype υ] [Fintype χ] [Fintype ι] [Fintype κ] [Fintype σ]
    (F : NilpotentLieFiltration L s) (b : Basis μ ℚ L) (w : μ → ℕ)
    (_hF : ∀ d, F.layer d = Submodule.span ℚ (b '' {i | d ≤ w i}))
    (_hgraded : BasisHomogeneousBrackets b w) (_hs : 2 ≤ s)
    (U : LieSubalgebra ℚ L) (V K : Submodule ℚ L)
    (_hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V)
    (_hU : BasisGradedSubmodule b w U.toSubmodule) (_hV : BasisGradedSubmodule b w V)
    (η : L →ₗ[ℚ] ℚ) (_hη : ∀ x ∈ V, basisGradeProjection b w s x = x → η x = 0)
    (eK : Basis κ ℚ K) (f : Basis ι ℚ (L ⧸ V))
    (fU : Basis υ ℚ (L ⧸ U.toSubmodule)) (fK : Basis χ ℚ (L ⧸ K))
    (_hK : ∀ x ∈ K.baseChange ℝ, basisGradeProjection (b.baseChange ℝ) w 1 x = x)
    {H : ℕ} (_hH : 1 ≤ H)
    (G : ∀ j, 2 ≤ j → j ≤ s →
      FormalStageGeometry b w (realificationLieSubalgebra U) V K eK f j H)
    (_hKernelBasis : ∀ i z, RationalHeightLE (b.repr (eK z : L) i) H)
    (_hQuotient : ∀ i z, RationalHeightLE (f.repr (V.mkQ (b z)) i) H)
    (_hQuotientU : ∀ i z, RationalHeightLE (fU.repr (U.toSubmodule.mkQ (b z)) i) H)
    (_hQuotientK : ∀ i z, RationalHeightLE (fK.repr (K.mkQ (b z)) i) H)
    (_hStructure : ∀ i z r, RationalHeightLE (b.repr ⁅b i, b z⁆ r) H)
    {p : ℝ} (_hp : 0 ≤ p)
    (_hμ : (Fintype.card μ : ℝ) ≤ p) (_hυ : (Fintype.card υ : ℝ) ≤ p)
    (_hχ : (Fintype.card χ : ℝ) ≤ p) (_hι : (Fintype.card ι : ℝ) ≤ p)
    (_hκ : (Fintype.card κ : ℝ) ≤ p) (_hσ : (Fintype.card σ : ℝ) ≤ p)
    (_hRanks : ∀ j hj hjs, ((G j hj hjs).bracketRank : ℝ) ≤ p ∧
      ((G j hj hjs).currentRank : ℝ) ≤ p)
    (_hsp : (s : ℝ) ≤ p) (_hHp : (H : ℝ) ≤ Real.exp p)
    (T : σ → ℝ) (_hT : ∀ i, Real.exp ((p + C) ^ C) ≤ T i)
    (X : F.FormalInductionState b w (realificationLieSubalgebra U) V K eK T 2 p),
    ∃ Z : LieSubalgebra ℚ L, BasisGradedSubmodule b w Z.toSubmodule ∧
      (∀ x ∈ Z, η (basisGradeProjection b w s x) = 0) ∧
      ∃ e : Basis (Fin (Module.finrank ℚ Z)) ℚ Z,
        (∀ i j, ((b.repr (e i : L) j).num.natAbs : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
          ((b.repr (e i : L) j).den : ℝ) ≤ Real.exp ((p + C) ^ C)) ∧
        ∃ A P B : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot,
          A * P * B = X.P ∧
          F.FormalCorrectionProperty b w (realificationLieSubalgebra U) A ∧
          F.FormalCorrectionProperty b w (realificationLieSubalgebra U) B ∧
          coefficients P.coord 0 = 0 ∧
          P.coord ∈ gradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) ∧
          (∀ α, coefficients P.coord α ∈ realificationLieSubalgebra Z) ∧
          CoefficientBound (b.baseChange ℝ) T (Real.exp ((p + C) ^ C)) A.coord ∧
          ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
            CoefficientGrid (b.baseChange ℝ) m B.coord := by
  obtain ⟨E, hE, hfactor⟩ := exists_uniform_formal_induction_factorization s
  obtain ⟨D, hD, hbasis⟩ := exists_stepDrop_basis_uniform_budget
  let C := max E D
  refine ⟨C, hE.trans (Nat.le_max_left E D), ?_⟩
  intro L μ υ χ ι κ σ _ _ _ _ _ _ _ _ F b w hF hgraded hs U V K hUV hU hV η hη eK f
    fU fK hK H hH G hKernelBasis hQuotient hQuotientU hQuotientK hStructure
    p hp hμ hυ hχ hι hκ hσ hRanks hsp hHp T hT X
  have hEC : (p + E) ^ E ≤ (p + C) ^ C :=
    shifted_power_self_mono hp (by omega) (Nat.le_max_left E D)
  have hDC : (p + D) ^ D ≤ (p + C) ^ C :=
    shifted_power_self_mono hp (by omega) (Nat.le_max_right E D)
  have hTpos : ∀ i, 0 < T i := fun i => (Real.exp_pos _).trans_le (hT i)
  have hRU : BasisGradedSubmodule (b.baseChange ℝ) w (realificationLieSubalgebra U).toSubmodule :=
    hU.baseChange b w U.toSubmodule
  have hRV := hV.baseChange b w V
  have hRUV : ∀ u ∈ realificationLieSubalgebra U, ∀ v ∈ V.baseChange ℝ, ⁅u, v⁆ ∈ V.baseChange ℝ :=
    fun _ hu _ hv => lie_mem_real_baseChange U.toSubmodule V V hUV hu hv
  obtain ⟨q, _, _, _, W, _, m, hm, hmbound, _, hleft, hright, hleftGood, hrightGood⟩ :=
    hfactor F b w hF hgraded hs (realificationLieSubalgebra U) V K hRUV hRU hRV eK f hK hH G
      hKernelBasis hQuotient hStructure hp hμ hι hκ hσ hRanks hsp hHp T
      (fun i => (Real.exp_le_exp.mpr hEC).trans (hT i)) X
  obtain ⟨e, he⟩ := hbasis b w U V K fU fK f eK hH hQuotientU hQuotientK hQuotient
    hKernelBasis hStructure hp hμ hυ hχ hκ hι hHp
  let Z := stepDropSubalgebra b w (F.adaptedBasis_weight_pos b w hF) hgraded U V K hU hUV
  have hcoeff : ∀ α, coefficients W.state.P.coord α ∈ realificationLieSubalgebra Z := by
    intro α
    exact W.terminal_coefficients_mem_rational_stepDrop hs hF α
  refine ⟨Z, stepDropSubmodule_graded b w U V K hU hV,
    (fun _ hx => stepDropSubmodule_top_frequency b w U V K hU hV η hs hη hx), e, ?_,
    W.left.prod, W.state.P, W.right.prod, W.factorization, hleftGood, hrightGood,
    W.state.constant_zero, W.state.graded, hcoeff,
    hleft.mono _ T hTpos (Real.exp_le_exp.mpr hEC), m, hm,
    hmbound.trans (Real.exp_le_exp.mpr hEC), hright⟩
  intro i j
  exact ⟨(he i j).1.trans (Real.exp_le_exp.mpr hDC), (he i j).2.trans (Real.exp_le_exp.mpr hDC)⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

theorem exists_stepDrop_from_formal_state (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L μ υ χ ι κ σ : Type*} [LieRing L] [LieAlgebra ℚ L]
    [Fintype μ] [Fintype υ] [Fintype χ] [Fintype ι] [Fintype κ] [Fintype σ]
    (F : NilpotentLieFiltration L s) (b : Basis μ ℚ L) (w : μ → ℕ)
    (_hF : ∀ d, F.layer d = Submodule.span ℚ (b '' {i | d ≤ w i}))
    (_hgraded : BasisHomogeneousBrackets b w) (_hs : 2 ≤ s)
    (U : LieSubalgebra ℚ L) (V K : Submodule ℚ L)
    (_hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V)
    (_hU : BasisGradedSubmodule b w U.toSubmodule) (_hV : BasisGradedSubmodule b w V)
    (η : L →ₗ[ℚ] ℚ) (_hη : ∀ x ∈ V, basisGradeProjection b w s x = x → η x = 0)
    (eK : Basis κ ℚ K) (f : Basis ι ℚ (L ⧸ V))
    (fU : Basis υ ℚ (L ⧸ U.toSubmodule)) (fK : Basis χ ℚ (L ⧸ K))
    (_hK : ∀ x ∈ K.baseChange ℝ, basisGradeProjection (b.baseChange ℝ) w 1 x = x)
    {H : ℕ} (_hH : 1 ≤ H)
    (_hKernelBasis : ∀ i z, RationalHeightLE (b.repr (eK z : L) i) H)
    (_hQuotient : ∀ i z, RationalHeightLE (f.repr (V.mkQ (b z)) i) H)
    (_hQuotientU : ∀ i z, RationalHeightLE (fU.repr (U.toSubmodule.mkQ (b z)) i) H)
    (_hQuotientK : ∀ i z, RationalHeightLE (fK.repr (K.mkQ (b z)) i) H)
    (_hStructure : ∀ i z r, RationalHeightLE (b.repr ⁅b i, b z⁆ r) H)
    {p : ℝ} (_hp : 0 ≤ p)
    (_hμ : (Fintype.card μ : ℝ) ≤ p) (_hυ : (Fintype.card υ : ℝ) ≤ p)
    (_hχ : (Fintype.card χ : ℝ) ≤ p) (_hι : (Fintype.card ι : ℝ) ≤ p)
    (_hκ : (Fintype.card κ : ℝ) ≤ p) (_hσ : (Fintype.card σ : ℝ) ≤ p)
    (_hsp : (s : ℝ) ≤ p) (_hHp : (H : ℝ) ≤ Real.exp p)
    (T : σ → ℝ) (_hT : ∀ i, Real.exp ((p + C) ^ C) ≤ T i)
    (X : F.FormalInductionState b w (realificationLieSubalgebra U) V K eK T 2 p),
    ∃ Z : LieSubalgebra ℚ L, BasisGradedSubmodule b w Z.toSubmodule ∧
      (∀ x ∈ Z, η (basisGradeProjection b w s x) = 0) ∧
      ∃ e : Basis (Fin (Module.finrank ℚ Z)) ℚ Z,
        (∀ i j, ((b.repr (e i : L) j).num.natAbs : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
          ((b.repr (e i : L) j).den : ℝ) ≤ Real.exp ((p + C) ^ C)) ∧
        ∃ A P B : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot,
          A * P * B = X.P ∧
          F.FormalCorrectionProperty b w (realificationLieSubalgebra U) A ∧
          F.FormalCorrectionProperty b w (realificationLieSubalgebra U) B ∧
          coefficients P.coord 0 = 0 ∧
          P.coord ∈ gradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) ∧
          (∀ α, coefficients P.coord α ∈ realificationLieSubalgebra Z) ∧
          CoefficientBound (b.baseChange ℝ) T (Real.exp ((p + C) ^ C)) A.coord ∧
          ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
            CoefficientGrid (b.baseChange ℝ) m B.coord := by
  classical
  obtain ⟨E, _, hfinal⟩ := exists_formal_stepDrop_subalgebra_factorization s
  obtain ⟨D, hD, hgeometryBudget⟩ := exists_formal_geometry_uniform_budget
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (((Polynomial.X + Polynomial.C D) ^ D + Polynomial.C E) ^ E)
  refine ⟨C, hC, ?_⟩
  intro L μ υ χ ι κ σ _ _ _ _ _ _ _ _ F b w hF hgraded hs U V K hUV hU hV η hη eK f
    fU fK hK H hH hKernelBasis hQuotient hQuotientU hQuotientK hStructure
    p hp hμ hυ hχ hι hκ hσ hsp hHp T hT X
  let u := (p + D) ^ D
  let r := 2 * Fintype.card υ + Fintype.card χ + Fintype.card ι + Fintype.card μ
  let J := formalGeometryHeight (Fintype.card μ) r H
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hpu : p ≤ u := by
    calc
      p ≤ p + D := le_add_of_nonneg_right (Nat.cast_nonneg D)
      _ ≤ (p + D) ^ D := by
        have hDr : (2 : ℝ) ≤ D := Nat.cast_le.mpr hD
        simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ p + D)
          (show 1 ≤ D by omega)
  have hr : (r : ℝ) ≤ 5 * p := by
    dsimp [r]
    push_cast
    linarith
  have hHJ : H ≤ J := formalGeometryHeight_ge_input _ _ _
  have hJ : 1 ≤ J := hH.trans hHJ
  have hJu : (J : ℝ) ≤ Real.exp u := hgeometryBudget _ _ _ p hp hμ hr hHp
  have hcap : (u + E) ^ E ≤ (p + C) ^ C := by
    simpa [u, Polynomial.eval₂_pow] using hbudget p hp
  have hTpos : ∀ i, 0 < T i := fun i => (Real.exp_pos _).trans_le (hT i)
  have hgeometry (j : ℕ) (hj : 2 ≤ j) :
      ∃ G : FormalStageGeometry b w (realificationLieSubalgebra U) V K eK f j J,
        G.bracketRank ≤ Fintype.card μ ∧ G.currentRank ≤ Fintype.card μ := by
    apply exists_rational_formal_stage_geometry b w U V K hU fU fK f eK hH
    · dsimp [r]; omega
    · dsimp [r]; omega
    · dsimp [r]; omega
    · exact hQuotientU
    · exact hQuotientK
    · exact hQuotient
    · exact hKernelBasis
    · exact hStructure
    · exact hj
  choose G hG using hgeometry
  obtain ⟨Z, hZ, hZη, e, he, A, P, B, hfactor, hA, hB, hzero, hdegree, hcoeff,
    hbound, m, hm, hmbound, hgrid⟩ :=
    hfinal F b w hF hgraded hs U V K hUV hU hV η hη eK f fU fK hK hJ
      (fun j hj _ => G j hj)
      (fun i z => (hKernelBasis i z).mono hHJ)
      (fun i z => (hQuotient i z).mono hHJ)
      (fun i z => (hQuotientU i z).mono hHJ)
      (fun i z => (hQuotientK i z).mono hHJ)
      (fun i z k => (hStructure i z k).mono hHJ)
      hu (hμ.trans hpu) (hυ.trans hpu) (hχ.trans hpu) (hι.trans hpu) (hκ.trans hpu) (hσ.trans hpu)
      (fun j hj _ => ⟨(Nat.cast_le.mpr (hG j hj).1).trans (hμ.trans hpu),
        (Nat.cast_le.mpr (hG j hj).2).trans (hμ.trans hpu)⟩)
      (hsp.trans hpu) hJu T (fun i => (Real.exp_le_exp.mpr hcap).trans (hT i))
      (X.enlarge hpu hTpos)
  refine ⟨Z, hZ, hZη, e, ?_, A, P, B, hfactor, hA, hB, hzero, hdegree, hcoeff,
    hbound.mono _ T hTpos (Real.exp_le_exp.mpr hcap), m, hm,
    hmbound.trans (Real.exp_le_exp.mpr hcap), hgrid⟩
  intro i j
  exact ⟨(he i j).1.trans (Real.exp_le_exp.mpr hcap), (he i j).2.trans (Real.exp_le_exp.mpr hcap)⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

universe uσ uι uτ uL

variable {σ : Type uσ} {ι : Type uι} {τ : Type uτ} {L : Type uL}
  [Fintype σ] [Fintype ι] [Fintype τ] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)

local notation "ωW" => (fun i : ReducedSquareBasisIndex s ω => squareBasisWeight ω (Subtype.val i))
local notation "bW" => F.squareFiltration.quotientTop.associatedGradedBasis
  (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF)
local notation "bG" => F.associatedGradedBasis e ω hF
local notation "FG" => F.associatedGradedFiltration
local notation "U" => F.fullFastGradedDiagonal W
local notation "V" => F.fullFastGradedRelative e ω hF W
local notation "PG" => PolynomialGroup σ F.associatedGradedFiltration.realification.lowerCentralSeries_eq_bot

def FastTerminalFactorization (η : F.AssociatedGraded →ₗ[ℚ] ℚ)
    (T : σ → ℝ) (original : PG) (p : ℝ) : Prop :=
  ∃ Z : LieSubalgebra ℚ F.AssociatedGraded, BasisGradedSubmodule bG ω Z.toSubmodule ∧
    (∀ x ∈ Z, η (basisGradeProjection bG ω (s + 1) x) = 0) ∧
    ∃ bZ : Basis (Fin (Module.finrank ℚ Z)) ℚ Z,
      (∀ i j, (((bG).repr (bZ i : F.AssociatedGraded) j).num.natAbs : ℝ) ≤ Real.exp p ∧
        (((bG).repr (bZ i : F.AssociatedGraded) j).den : ℝ) ≤ Real.exp p) ∧
      ∃ A P B : PG, A * P * B = original ∧
        (FG).FormalCorrectionProperty bG ω (realificationLieSubalgebra U) A ∧
        (FG).FormalCorrectionProperty bG ω (realificationLieSubalgebra U) B ∧
        coefficients P.coord 0 = 0 ∧
        P.coord ∈ gradedPolynomialSubmodule ((bG).baseChange ℝ) ω (fun _ : σ => 1) ∧
        (∀ α, coefficients P.coord α ∈ realificationLieSubalgebra Z) ∧
        CoefficientBound ((bG).baseChange ℝ) T (Real.exp p) A.coord ∧
        ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp p ∧ CoefficientGrid ((bG).baseChange ℝ) m B.coord

omit [Fintype σ] [Fintype ι] in
theorem FastTerminalFactorization.mono
    {η : F.AssociatedGraded →ₗ[ℚ] ℚ} {T : σ → ℝ} {original : PG} {p q : ℝ}
    (h : F.FastTerminalFactorization e ω hF W η T original p)
    (hpq : p ≤ q) (hT : ∀ i, 0 < T i) :
    F.FastTerminalFactorization e ω hF W η T original q := by
  obtain ⟨Z, hZ, hη, bZ, hbZ, A, P, B, hfactor, hA, hB, hzero, hdegree, hcoeff,
    hbound, m, hm, hmp, hgrid⟩ := h
  have hepq := Real.exp_le_exp.mpr hpq
  exact ⟨Z, hZ, hη, bZ, fun i j => ⟨(hbZ i j).1.trans hepq, (hbZ i j).2.trans hepq⟩,
    A, P, B, hfactor, hA, hB, hzero, hdegree, hcoeff, hbound.mono _ T hT hepq,
    m, hm, hmp.trans hepq, hgrid⟩

def FastTerminalStateSpec (C : ℕ) : Prop :=
  ∀ (H : ℕ) (p : ℝ) (_hH : 1 ≤ H) (_hp : 0 ≤ p) (_hs : 1 ≤ s)
    (_hι : (Fintype.card ι : ℝ) ≤ p) (_hσ : (Fintype.card σ : ℝ) ≤ p)
    (_hτ : (Fintype.card τ : ℝ) ≤ p) (_hsp : (s + 1 : ℕ) ≤ p)
    (_hHp : (H : ℝ) ≤ Real.exp p)
    (_hstructure : ∀ i j k, RationalHeightLE (e.repr ⁅e i, e j⁆ k) H)
    (_hW : BasisGradedSubmodule bW ωW W.toSubmodule)
    (v : τ → F.squareFiltration.quotientTop.AssociatedGraded)
    (_hv : Submodule.span ℚ (Set.range v) = W.toSubmodule)
    (_hheight : ∀ j i, RationalHeightLE ((bW).repr (v j) i) H)
    (k : ℕ) (_hk : (k : ℝ) ≤ p) (K : Submodule ℚ (L ⧸ F.layer 2)) (bK : Basis (Fin k) ℚ K)
    (_hKb : ∀ i j, RationalHeightLE ((F.layerOneBasis e ω hF).repr (bK j).val i) H)
    (η : F.AssociatedGraded →ₗ[ℚ] ℚ)
    (_hη : ∀ x ∈ V, basisGradeProjection bG ω (s + 1) x = x → η x = 0)
    (T : σ → ℝ) (_hT : ∀ i, Real.exp ((p + C) ^ C) ≤ T i)
    (X : (FG).FormalInductionState bG ω (realificationLieSubalgebra U) V
      (F.gradedHorizontalKernel e ω hF K) (F.gradedHorizontalKernelBasis e ω hF K bK) T 2 p),
    F.FastTerminalFactorization e ω hF W η T X.P ((p + C) ^ C)

set_option maxRecDepth 5500 in
set_option maxHeartbeats 630000 in
theorem exists_fast_terminalState_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
      ∀ {σ : Type uσ} {ι : Type uι} {τ : Type uτ} {L : Type uL}
        [Fintype σ] [Fintype ι] [Fintype τ] [LieRing L] [LieAlgebra ℚ L]
        (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
        (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
        (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded),
        F.FastTerminalStateSpec (σ := σ) (τ := τ) e ω hF W C := by
  have h := exists_stepDrop_from_formal_state.{uL, uι, 0, 0, 0, 0, uσ} (s + 1)
  obtain ⟨c, _, hformal⟩ := h
  obtain ⟨C, hC, hbudget⟩ := exists_fastTerminalParameter_budget c
  refine ⟨C, hC, ?_⟩
  intro σ ι τ L _ _ _ _ _ F e ω hF W H p hH hp hs hι hσ hτ hsp hHp hstructure
    hW v hv hheight k hk K bK hKb η hη T hT X
  have hTpos (i : σ) : 0 < T i := (Real.exp_pos _).trans_le (hT i)
  have hthree : 0 ≤ 3 * p := by positivity
  have hp3 : p ≤ 3 * p := by linarith
  have hsize : 2 * (Fintype.card ι : ℝ) + (Fintype.card τ : ℝ) ≤ 3 * p := by linarith
  have hUV := F.exists_full_fast_quotient_bases e ω hF W v hv hH hheight hthree hsize
    (hHp.trans (Real.exp_le_exp.mpr hp3))
  obtain ⟨Huv, hHHuv, hHuv, hHuvp, dU, hdU, fU, dV, hdV, fV, hfU, hfV⟩ := hUV
  have hkcard : (Fintype.card (Fin k) : ℝ) ≤ p := by simpa only [Fintype.card_fin] using hk
  have hK := F.exists_gradedHorizontalKernel_quotient_basis e ω hF K bK hH
    (fun j i => hKb i j) hp hkcard hHp
  obtain ⟨Hk, _, hHkp, dK, hdK, fK, hfK⟩ := hK
  let q := fastTerminalParameter p
  have hcontrol := fastTerminalParameter_controls hp
  have hpq : p ≤ q := hcontrol.1
  have hq : 0 ≤ q := hp.trans hpq
  have hHH : H ≤ max Huv Hk := hHHuv.trans (le_max_left _ _)
  have hcommon : ((max Huv Hk : ℕ) : ℝ) ≤ Real.exp q := by
    rw [Nat.cast_max]
    exact max_le (hHuvp.trans (Real.exp_le_exp.mpr hcontrol.2.1))
      (hHkp.trans (Real.exp_le_exp.mpr hcontrol.2.2))
  have hdim (d : ℕ) (hd : d ≤ Fintype.card ι) : (Fintype.card (Fin d) : ℝ) ≤ q := by
    rw [Fintype.card_fin]
    exact (Nat.cast_le.mpr hd).trans (hι.trans hpq)
  have hstructureG (i j r : ι) :
      RationalHeightLE ((F.associatedGradedBasis e ω hF).repr
        ⁅F.associatedGradedBasis e ω hF i, F.associatedGradedBasis e ω hF j⁆ r) (max Huv Hk) := by
    rw [F.associatedGradedBasis_bracket e ω hF]
    split_ifs
    · exact (hstructure i j r).mono hHH
    · exact rationalHeightLE_zero (hH.trans hHH)
  have hout : F.FastTerminalFactorization e ω hF W η T X.P ((q + c) ^ c) :=
    hformal F.associatedGradedFiltration (F.associatedGradedBasis e ω hF) ω
      (F.associatedGradedFiltration_layer e ω hF) (F.associatedGradedBasis_homogeneous_brackets e ω hF)
      (by omega) (F.fullFastGradedDiagonal W) (F.fullFastGradedRelative e ω hF W)
      (F.gradedHorizontalKernel e ω hF K)
      (fun _ hu _ hv => F.fullFastGradedRelative_lie_mem e ω hF W hu hv)
      (F.fullFastGradedDiagonal_graded e ω hF W hW) (F.fullFastGradedRelative_graded e ω hF W hW)
      η hη (F.gradedHorizontalKernelBasis e ω hF K bK) fV fU fK
      (F.gradedHorizontalKernel_real_pure e ω hF K) (hHuv.trans (le_max_left _ _))
      (fun i j => (F.gradedHorizontalKernelBasis_height e ω hF K bK hH (fun z r => hKb r z) j i).mono hHH)
      (fun i j => (hfV i j).mono (le_max_left _ _))
      (fun i j => (hfU i j).mono (le_max_left _ _))
      (fun i j => (hfK i j).mono (le_max_right _ _)) hstructureG hq
      (hι.trans hpq) (hdim dU hdU) (hdim dK hdK) (hdim dV hdV) (hkcard.trans hpq)
      (hσ.trans hpq) (hsp.trans hpq) hcommon T
      (fun i => (Real.exp_le_exp.mpr (hbudget p hp)).trans (hT i)) (X.enlarge hpq hTpos)
  exact hout.mono F e ω hF W (hbudget p hp) hTpos

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)

local notation "bG" => F.associatedGradedBasis e ω hF
local notation "SG" => F.RealPolynomialSymbolGroup (fun _ : σ => 1)
local notation "φ" => F.realGradedSymbolPolynomialHom e ω hF (fun _ : σ => 1)

def SymbolTerminalFactorization (η : F.AssociatedGraded →ₗ[ℚ] ℚ)
    (T : σ → ℝ) (original : SG) (p : ℝ) : Prop :=
  ∃ Z : LieSubalgebra ℚ F.AssociatedGraded, BasisGradedSubmodule bG ω Z.toSubmodule ∧
    (∀ x ∈ Z, η (basisGradeProjection bG ω (s + 1) x) = 0) ∧
    ∃ bZ : Basis (Fin (Module.finrank ℚ Z)) ℚ Z,
      (∀ i j, (((bG).repr (bZ i : F.AssociatedGraded) j).num.natAbs : ℝ) ≤ Real.exp p ∧
        (((bG).repr (bZ i : F.AssociatedGraded) j).den : ℝ) ≤ Real.exp p) ∧
      ∃ A P B : SG, A * P * B = original ∧
        A.coord ∈ realificationLieSubalgebra
          (F.symbolPointwiseSubalgebra e ω hF (fun _ : σ => 1) (F.fullFastGradedDiagonal W)) ∧
        B.coord ∈ realificationLieSubalgebra
          (F.symbolPointwiseSubalgebra e ω hF (fun _ : σ => 1) (F.fullFastGradedDiagonal W)) ∧
        P.coord ∈ realificationLieSubalgebra (F.symbolPointwiseSubalgebra e ω hF (fun _ : σ => 1) Z) ∧
        F.SymbolSlowBound e ω hF (fun _ : σ => 1) T (Real.exp p) A ∧
        ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp p ∧ F.SymbolRationalGrid e ω hF (fun _ : σ => 1) m B

theorem symbolTerminalFactorization_of_graded
    (η : F.AssociatedGraded →ₗ[ℚ] ℚ) (T : σ → ℝ) (original : SG) (p : ℝ)
    (h : F.FastTerminalFactorization e ω hF W η T (φ original) p) :
    F.SymbolTerminalFactorization e ω hF W η T original p := by
  obtain ⟨Z, hZ, hZη, bZ, hbZ, A, P, B, hfactor, hA, hB, _, hdegree, hcoeff,
    hbound, m, hm, hmp, hgrid⟩ := h
  obtain ⟨a, ha⟩ := F.exists_symbol_of_gradedPolynomial e ω hF (fun _ : σ => 1) A hA.2.1
  obtain ⟨c, hc⟩ := F.exists_symbol_of_gradedPolynomial e ω hF (fun _ : σ => 1) P hdegree
  obtain ⟨b, hb⟩ := F.exists_symbol_of_gradedPolynomial e ω hF (fun _ : σ => 1) B hB.2.1
  refine ⟨Z, hZ, hZη, bZ, hbZ, a, c, b, ?_, ?_, ?_, ?_, ?_, m, hm, hmp, ?_⟩
  · apply F.realGradedSymbolPolynomialHom_injective e ω hF (fun _ : σ => 1)
    rw [map_mul, map_mul, ha, hc, hb]
    exact hfactor
  · apply (F.mem_real_symbolPointwiseSubalgebra_iff_coefficients e ω hF (fun _ : σ => 1)
      (F.fullFastGradedDiagonal W) a.coord).mpr
    intro α
    change coefficients (φ a).coord α ∈ _
    rw [ha]
    exact hA.1 α
  · apply (F.mem_real_symbolPointwiseSubalgebra_iff_coefficients e ω hF (fun _ : σ => 1)
      (F.fullFastGradedDiagonal W) b.coord).mpr
    intro α
    change coefficients (φ b).coord α ∈ _
    rw [hb]
    exact hB.1 α
  · apply (F.mem_real_symbolPointwiseSubalgebra_iff_coefficients e ω hF (fun _ : σ => 1) Z c.coord).mpr
    intro α
    change coefficients (φ c).coord α ∈ _
    rw [hc]
    exact hcoeff α
  · apply F.symbolSlowBound_of_gradedPolynomial e ω hF (fun _ : σ => 1) T (Real.exp p) a
    rw [ha]
    exact hbound
  · apply F.symbolRationalGrid_of_gradedPolynomial e ω hF (fun _ : σ => 1) m b
    rw [hb]
    exact hgrid

theorem symbolTerminalFactorization_of_native
    (η : F.AssociatedGraded →ₗ[ℚ] ℚ) (T : σ → ℝ)
    (g : F.RealAdaptedPolynomialGroup (fun _ : σ => 1)) (p : ℝ)
    (h : F.FastTerminalFactorization e ω hF W η T
      (F.realAdaptedGradedPolynomialHom e ω hF (fun _ : σ => 1) g) p) :
    F.SymbolTerminalFactorization e ω hF W η T
      (F.realPolynomialSymbolHom e ω hF (fun _ : σ => 1) (F.realAdaptedPolynomialGroupHom (fun _ => 1) g)) p := by
  apply F.symbolTerminalFactorization_of_graded e ω hF W η T _ p
  rw [F.realGradedSymbolPolynomialHom_native]
  exact h

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

theorem SymbolTerminalFactorization.mono
    {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L (s + 1)) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)
    {η : F.AssociatedGraded →ₗ[ℚ] ℚ} {T : σ → ℝ}
    {X : F.RealPolynomialSymbolGroup (fun _ : σ => 1)} {p q : ℝ}
    (h : F.SymbolTerminalFactorization b ω hF W η T X p) (hpq : p ≤ q)
    (hT : ∀ i, 0 < T i) : F.SymbolTerminalFactorization b ω hF W η T X q := by
  obtain ⟨Z, hZ, hη, bZ, hbZ, A, P, B, hprod, hA, hB, hP, hslow, m, hm, hmp, hgrid⟩ := h
  have he := Real.exp_le_exp.mpr hpq
  exact ⟨Z, hZ, hη, bZ, (fun i j => ⟨(hbZ i j).1.trans he, (hbZ i j).2.trans he⟩),
    A, P, B, hprod, hA, hB, hP,
    F.symbolSlowBound_mono b ω hF (fun _ => 1) T hT he A hslow, m, hm, hmp.trans he, hgrid⟩

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})) (w : σ → ℕ)

theorem native_symbol_slow (T : σ → ℝ) (hT : ∀ i, 0 < T i) {M : ℝ} (hM : 0 ≤ M)
    (g : F.RealAdaptedPolynomialGroup w) (hg : F.RealAdaptedCoefficientBound b ω hF w T M g.coord) :
    F.SymbolSlowBound b ω hF w T M
      (F.realPolynomialSymbolHom b ω hF w (F.realAdaptedPolynomialGroupHom w g)) :=
  F.polynomialSlowBound_symbol b ω hF w T M (F.realAdaptedPolynomialGroupHom w g)
    ((F.realAdaptedCoefficientBound_polynomial_iff b ω hF w T hT hM g).mp hg)

theorem native_symbol_grid (l : ℕ) (g : F.RealAdaptedPolynomialGroup w)
    (hg : F.RealAdaptedCoefficientGrid b ω hF w l g.coord) :
    F.SymbolRationalGrid b ω hF w l
      (F.realPolynomialSymbolHom b ω hF w (F.realAdaptedPolynomialGroupHom w g)) :=
  F.polynomialRationalGrid_symbol b ω hF w l (F.realAdaptedPolynomialGroupHom w g)
    ((F.realAdaptedCoefficientGrid_polynomial_iff b ω hF w l g).mp hg)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

theorem SymbolTerminalFactorization.controlled
    {σ ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L (s + 1)) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)
    {η : L →ₗ[ℚ] ℚ} {T : σ → ℝ} {X : F.RealPolynomialSymbolGroup (fun _ : σ => 1)} {p : ℝ}
    (hp : 0 ≤ p) (hT : ∀ i, 0 < T i)
    (h : F.SymbolTerminalFactorization b ω hF W (F.gradedFrequency b ω hF η) T X p) :
    F.ControlledSymbolFactorization b ω hF η T X (p + 1) := by
  classical
  obtain ⟨Z, hZ, hη, bZ, hbZ, A, P, B, hprod, _, _, hP, hslow, m, hm, hmp, hgrid⟩ := h
  let H := ⌈Real.exp p⌉₊
  have hH : 1 ≤ H := one_le_ceil_exp p
  have hb : ∀ i j, RationalHeightLE
      ((F.associatedGradedBasis b ω hF).repr (bZ i : F.AssociatedGraded) j) H := by
    intro i j
    exact rationalHeightLE_ceil_exp ((rationalLogHeight_le_iff _ p).mpr (hbZ i j))
  obtain ⟨w, hw, hheight⟩ := exists_bounded_ambient_spanning
    (F.associatedGradedBasis b ω hF) Z bZ bZ.span_eq hH hb
  let v : ι → F.AssociatedGraded := fun i => w (Fintype.equivFin ι i)
  have hrange : Set.range v = Set.range w := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨Fintype.equivFin ι i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨(Fintype.equivFin ι).symm i, congrArg w ((Fintype.equivFin ι).apply_symm_apply i)⟩
  have he : Real.exp p ≤ Real.exp (p + 1) := Real.exp_le_exp.mpr (by linarith)
  refine ⟨m, A, P, B, Z, v, hm, hmp.trans he, hprod,
    F.symbolSlowBound_mono b ω hF (fun _ => 1) T hT he A hslow, hgrid, ?_, hZ, ?_, ?_, hP⟩
  · rw [hrange]
    exact hw
  · intro i j
    exact rationalLogHeight_le_of_height (hheight (Fintype.equivFin ι i) j) (ceil_exp_le_exp_add_one hp)
  · intro x hx hproj
    have hz := hη x hx
    rw [hproj] at hz
    exact hz

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.UnnormalizedCommonSymbolFactorization
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_derivative_difference_inputs
    {σ κ : Type*} [Fintype σ] [Fintype κ]
    (T : σ → ℝ) (scale : κ → ℝ) (Y : (σ → ℝ) →ₗ[ℝ] (κ → ℝ))
    (A : Matrix κ κ ℝ) (l : ℕ) (H : Finset (σ → ℤ)) (h₀ : σ → ℤ) (R : ℝ)
    (hinputs : ∀ h ∈ H, ∃ r : κ → ℝ, r ∈ realDenominatorGrid l ∧
      ‖derivativeGridPoint T scale Y A (h - h₀) r‖ ≤ R) :
    ∃ D : Finset (σ → ℤ), D.card = H.card ∧
      ∃ q : (σ → ℤ) → κ → ℝ, ∀ h ∈ D,
        q h ∈ realDenominatorGrid l ∧ ‖derivativeGridPoint T scale Y A h (q h)‖ ≤ R := by
  classical
  let D := H.image (fun h => h - h₀)
  let q : (σ → ℤ) → κ → ℝ := fun h =>
    if hh : h + h₀ ∈ H then (hinputs (h + h₀) hh).choose else 0
  refine ⟨D, ?_, q, ?_⟩
  · apply Finset.card_image_iff.mpr
    intro h _ k _ he
    simpa only [sub_add_cancel] using congrArg (fun x => x + h₀) he
  · intro h hh
    have hh' : h + h₀ ∈ H := by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hh
      simpa only [sub_add_cancel] using hk
    simpa only [q, dite_eq_left hh', add_sub_cancel_right] using
      (hinputs (h + h₀) hh').choose_spec

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})) (w : σ → ℕ)

theorem realPolynomialSymbolHom_groupHom_coord (g : F.RealAdaptedPolynomialGroup w) :
    (F.realPolynomialSymbolHom b ω hF w (F.realAdaptedPolynomialGroupHom w g)).coord =
      F.realExtendedSymbolMap w g.coord :=
  F.realSymbolOfPolynomial_realAdaptedPolynomialMap b ω hF w g.coord

noncomputable def nativeSymbolNormalize (g : F.RealAdaptedPolynomialGroup w) :
    F.RealAdaptedPolynomialGroup w :=
  F.realAdaptedPolynomialGroupLift w b ω hF
    (F.realPolynomialSymbolLift b ω hF w
      (F.realPolynomialSymbolHom b ω hF w (F.realAdaptedPolynomialGroupHom w g)))

theorem nativeSymbolNormalize_symbol (g : F.RealAdaptedPolynomialGroup w) :
    F.realExtendedSymbolMap w (F.nativeSymbolNormalize b ω hF w g).coord =
      F.realExtendedSymbolMap w g.coord := by
  have he : F.realPolynomialSymbolHom b ω hF w
      (F.realAdaptedPolynomialGroupHom w (F.nativeSymbolNormalize b ω hF w g)) =
      F.realPolynomialSymbolHom b ω hF w (F.realAdaptedPolynomialGroupHom w g) := by
    unfold nativeSymbolNormalize
    rw [F.realAdaptedPolynomialGroupHom_lift, F.realPolynomialSymbolHom_lift]
  have hc := congrArg NilpotentLieBCHGroup.coord he
  simpa only [F.realPolynomialSymbolHom_groupHom_coord] using hc

theorem nativeSymbolNormalize_constant (g : F.RealAdaptedPolynomialGroup w) :
    coefficients (F.realAdaptedPolynomialMap w (F.nativeSymbolNormalize b ω hF w g).coord) 0 = 0 := by
  let X : F.RealPolynomialSymbolGroup w :=
    F.realPolynomialSymbolHom b ω hF w (F.realAdaptedPolynomialGroupHom w g)
  have hX : coefficients (F.realSymbolRepresentative b ω hF w X.coord) 0 = 0 :=
    F.realSymbolRepresentative_constant b ω hF w X.coord
  change coefficients (F.realAdaptedPolynomialGroupHom w
    (F.realAdaptedPolynomialGroupLift w b ω hF (F.realPolynomialSymbolLift b ω hF w X))).coord.val 0 = 0
  rw [F.realAdaptedPolynomialGroupHom_lift, F.realPolynomialSymbolLift_log, hX]

theorem realAdaptedGradedPolynomialHom_eq_of_symbol_eq
    (g h : F.RealAdaptedPolynomialGroup w)
    (he : F.realExtendedSymbolMap w g.coord = F.realExtendedSymbolMap w h.coord) :
    F.realAdaptedGradedPolynomialHom b ω hF w g = F.realAdaptedGradedPolynomialHom b ω hF w h := by
  apply NilpotentLieBCHGroup.ext
  change F.realAdaptedGradedPolynomialLie b ω hF w g.coord =
    F.realAdaptedGradedPolynomialLie b ω hF w h.coord
  rw [F.realAdaptedGradedPolynomialLie_symbol, F.realAdaptedGradedPolynomialLie_symbol]
  change F.realGradedSymbolPolynomial b ω hF w (F.realExtendedSymbolMap w g.coord) =
    F.realGradedSymbolPolynomial b ω hF w (F.realExtendedSymbolMap w h.coord)
  rw [he]

include b ω hF in
theorem realFirstCoefficientDirectionMap_eq_of_symbol_eq [Fintype σ]
    (g h : F.RealAdaptedPolynomialGroup (fun _ : σ => 1))
    (he : F.realExtendedSymbolMap (fun _ => 1) g.coord = F.realExtendedSymbolMap (fun _ => 1) h.coord) :
    F.realFirstCoefficientDirectionMap g.coord = F.realFirstCoefficientDirectionMap h.coord := by
  classical
  apply (Pi.basisFun ℝ σ).ext
  intro i
  apply F.realFirstCoefficientGradedPolynomial_injective b ω hF (fun _ => 1)
  change F.realFirstCoefficientGradedPolynomial b ω hF (fun _ => 1)
      (F.realFirstCoefficientDirectionMap g.coord (Pi.single i 1)) =
    F.realFirstCoefficientGradedPolynomial b ω hF (fun _ => 1)
      (F.realFirstCoefficientDirectionMap h.coord (Pi.single i 1))
  rw [F.realFirstCoefficientGradedPolynomial_direction, F.realFirstCoefficientGradedPolynomial_direction,
    F.realAdaptedGradedPolynomialHom_eq_of_symbol_eq b ω hF (fun _ => 1) g h he]

include b ω hF in
theorem realFirstCoefficientAdjoint_eq_of_symbol_eq
    (g h : F.RealAdaptedPolynomialGroup w)
    (he : F.realExtendedSymbolMap w g.coord = F.realExtendedSymbolMap w h.coord)
    (x : F.RealFirstCoefficientModule w) :
    F.realFirstCoefficientAdjoint w g x = F.realFirstCoefficientAdjoint w h x := by
  apply F.realFirstCoefficientGradedPolynomial_injective b ω hF w
  rw [F.realFirstCoefficientGradedPolynomial_adjoint, F.realFirstCoefficientGradedPolynomial_adjoint,
    F.realAdaptedGradedPolynomialHom_eq_of_symbol_eq b ω hF w g h he]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped Matrix

theorem bounded_coefficient_derivative_point
    {σ ι κ L : Type*} [Fintype σ] [Fintype κ] [DecidableEq κ]
    [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
    (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol (fun _ : σ => 1)))
    (b : Basis κ ℝ (F.RealFirstCoefficientModule (fun _ : σ => 1) ⧸
      F.realFirstCoefficientFastSubmodule (fun _ => 1) (by simp)
        (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U)))
    (rows : κ → FirstCoefficientIndex (fun _ : σ => 1) ω)
    (B : F.RealAdaptedPolynomialGroup (fun _ : σ => 1))
    (hB : (F.adaptedReducedRealSymbolHom (fun _ => 1) B).coord ∈
      realificationLieSubalgebra (F.reducedSquareFastDiagonalSubalgebra (fun _ => 1) U))
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) (C M N : ℝ)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hN : 0 ≤ N) (l m : ℕ)
    (hslow : ∀ x, F.FirstCoefficientSlowBound e ω hF (fun _ => 1) T (M + N) x → ∀ i,
      |b.equivFun ((F.realFirstCoefficientFastSubmodule (fun _ => 1) (by simp)
        (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U)).mkQ x) i| ≤
          C * (M + N) / monomialScale T (rows i).val.1)
    (hgrid : ∀ x, F.FirstCoefficientGrid e ω hF (fun _ => 1) l x →
      b.equivFun ((F.realFirstCoefficientFastSubmodule (fun _ => 1) (by simp)
        (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U)).mkQ x) ∈ realDenominatorGrid m)
    (h h₀ : σ → ℤ) (hhbox : ∀ i, |(h i : ℝ)| ≤ T i) (hh₀box : ∀ i, |(h₀ i : ℝ)| ≤ T i)
    (S S₀ R R₀ Z : F.RealFirstCoefficientModule (fun _ : σ => 1))
    (hh : F.realFirstCoefficientDirectionMap B.coord (fun i => (h i : ℝ)) -
      (S + F.realFirstCoefficientAdjoint (fun _ => 1) B R + Z) ∈
        F.realFirstCoefficientFastSubmodule (fun _ => 1) (by simp)
          (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U))
    (hh₀ : F.realFirstCoefficientDirectionMap B.coord (fun i => (h₀ i : ℝ)) -
      (S₀ + F.realFirstCoefficientAdjoint (fun _ => 1) B R₀ + Z) ∈
        F.realFirstCoefficientFastSubmodule (fun _ => 1) (by simp)
          (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U))
    (hS : F.FirstCoefficientSlowBound e ω hF (fun _ => 1) T M S)
    (hS₀ : F.FirstCoefficientSlowBound e ω hF (fun _ => 1) T N S₀)
    (hR : F.FirstCoefficientGrid e ω hF (fun _ => 1) l R)
    (hR₀ : F.FirstCoefficientGrid e ω hF (fun _ => 1) l R₀) :
    let Y := F.fastCoefficientDirectionCoordinates U b B
    let A := LinearMap.toMatrix b b (F.realFastCoefficientAdjoint (fun _ => 1) (by simp) U B hB).toLinearMap
    let scale := fun i => monomialScale T (rows i).val.1
    ∃ r : κ → ℝ, r ∈ realDenominatorGrid m ∧
      derivativeGridPoint T scale Y A (h - h₀) r ∈ derivativeGridPoints T scale Y A m ∧
      ‖derivativeGridPoint T scale Y A (h - h₀) r‖ ≤ max 2 (C * (M + N)) := by
  dsimp only
  let V := F.realFirstCoefficientFastSubmodule (fun _ => 1) (by simp)
    (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U)
  let r := b.equivFun (V.mkQ (R - R₀))
  let a := b.equivFun (V.mkQ (S - S₀))
  have hdiff := F.coefficient_common_derivative_difference V B
    (fun i => (h i : ℝ)) (fun i => (h₀ i : ℝ)) S S₀ R R₀ Z hh hh₀
  have hdiff' : F.realFirstCoefficientDirectionMap B.coord (fun i => ((h - h₀) i : ℝ)) -
      ((S - S₀) + F.realFirstCoefficientAdjoint (fun _ => 1) B (R - R₀)) ∈ V := by
    have hcast : (fun i => ((h - h₀) i : ℝ)) =
        (fun i => (h i : ℝ)) - (fun i => (h₀ i : ℝ)) := by
      funext i
      simp only [Pi.sub_apply, Int.cast_sub]
    rw [hcast]
    exact hdiff
  have heq := F.fastCoefficientDerivative_coordinates U b B hB
    (fun i => ((h - h₀) i : ℝ)) (S - S₀) (R - R₀) hdiff'
  have hr : r ∈ realDenominatorGrid m := hgrid (R - R₀)
    (F.firstCoefficientGrid_sub e ω hF (fun _ => 1) l R R₀ hR hR₀)
  have ha : ∀ i, |a i| ≤ C * (M + N) / monomialScale T (rows i).val.1 :=
    hslow (S - S₀) (F.firstCoefficientSlowBound_sub e ω hF (fun _ => 1) T M N S S₀ hS hS₀)
  refine ⟨r, hr, derivativeGridPoint_mem _ _ _ _ m (h - h₀) r hr, ?_⟩
  apply derivativeGridPoint_bound T hT _ (fun i => monomialScale_pos T hT (rows i).val.1)
    _ _ (h - h₀) r a 2 (C * (M + N)) (by norm_num) (mul_nonneg hC (add_nonneg hM hN)) ?_ heq ha
  intro i
  change |((h i - h₀ i : ℤ) : ℝ)| ≤ 2 * T i
  rw [Int.cast_sub]
  exact (abs_sub _ _).trans (by linarith [hhbox i, hh₀box i])

theorem bounded_coefficient_derivative_family
    {σ ι κ L : Type*} [Fintype σ] [Fintype κ] [DecidableEq κ]
    [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
    (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol (fun _ : σ => 1)))
    (b : Basis κ ℝ (F.RealFirstCoefficientModule (fun _ : σ => 1) ⧸
      F.realFirstCoefficientFastSubmodule (fun _ => 1) (by simp)
        (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U)))
    (rows : κ → FirstCoefficientIndex (fun _ : σ => 1) ω)
    (B : F.RealAdaptedPolynomialGroup (fun _ : σ => 1))
    (hB : (F.adaptedReducedRealSymbolHom (fun _ => 1) B).coord ∈
      realificationLieSubalgebra (F.reducedSquareFastDiagonalSubalgebra (fun _ => 1) U))
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) (C M : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M) (l m : ℕ)
    (hslow : ∀ x, F.FirstCoefficientSlowBound e ω hF (fun _ => 1) T (M + M) x → ∀ i,
      |b.equivFun ((F.realFirstCoefficientFastSubmodule (fun _ => 1) (by simp)
        (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U)).mkQ x) i| ≤
          C * (M + M) / monomialScale T (rows i).val.1)
    (hgrid : ∀ x, F.FirstCoefficientGrid e ω hF (fun _ => 1) l x →
      b.equivFun ((F.realFirstCoefficientFastSubmodule (fun _ => 1) (by simp)
        (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U)).mkQ x) ∈ realDenominatorGrid m)
    (H : Finset (σ → ℤ)) (h₀ : σ → ℤ) (hh₀ : h₀ ∈ H)
    (S R : (σ → ℤ) → F.RealFirstCoefficientModule (fun _ : σ => 1))
    (Z : F.RealFirstCoefficientModule (fun _ : σ => 1))
    (hbox : ∀ h ∈ H, ∀ i, |(h i : ℝ)| ≤ T i)
    (hcommon : ∀ h ∈ H, F.realFirstCoefficientDirectionMap B.coord (fun i => (h i : ℝ)) -
      (S h + F.realFirstCoefficientAdjoint (fun _ => 1) B (R h) + Z) ∈
        F.realFirstCoefficientFastSubmodule (fun _ => 1) (by simp)
          (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U))
    (hS : ∀ h ∈ H, F.FirstCoefficientSlowBound e ω hF (fun _ => 1) T M (S h))
    (hR : ∀ h ∈ H, F.FirstCoefficientGrid e ω hF (fun _ => 1) l (R h)) :
    let Y := F.fastCoefficientDirectionCoordinates U b B
    let A := LinearMap.toMatrix b b (F.realFastCoefficientAdjoint (fun _ => 1) (by simp) U B hB).toLinearMap
    let scale := fun i => monomialScale T (rows i).val.1
    ∃ P : Finset ((σ → ℝ) × (κ → ℝ)), P.card = H.card ∧
      ∀ v ∈ P, v ∈ derivativeGridPoints T scale Y A m ∧ ‖v‖ ≤ max 2 (C * (M + M)) := by
  dsimp only
  apply exists_bounded_derivativeGridPoint_family T (fun i => (hT i).ne') _ _ _ m H h₀
    (max 2 (C * (M + M)))
  intro h hh
  have hp := F.bounded_coefficient_derivative_point e ω hF U b rows B hB T hT C M M hC hM hM l m
    hslow hgrid h h₀ (hbox h hh) (hbox h₀ hh₀) (S h) (S h₀) (R h) (R h₀) Z
    (hcommon h hh) (hcommon h₀ hh₀) (hS h hh) (hS h₀ hh₀) (hR h hh) (hR h₀ hh₀)
  obtain ⟨r, hr, _, hbound⟩ := hp
  exact ⟨r, hr, hbound⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped Matrix

theorem bounded_coefficient_difference_inputs
    {σ ι κ L : Type*} [Fintype σ] [Fintype κ] [DecidableEq κ]
    [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
    (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol (fun _ : σ => 1)))
    (b : Basis κ ℝ (F.RealFirstCoefficientModule (fun _ : σ => 1) ⧸
      F.realFirstCoefficientFastSubmodule (fun _ => 1) (by simp)
        (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U)))
    (rows : κ → FirstCoefficientIndex (fun _ : σ => 1) ω)
    (B : F.RealAdaptedPolynomialGroup (fun _ : σ => 1))
    (hB : (F.adaptedReducedRealSymbolHom (fun _ => 1) B).coord ∈
      realificationLieSubalgebra (F.reducedSquareFastDiagonalSubalgebra (fun _ => 1) U))
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) (C M : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M) (l m : ℕ)
    (hslow : ∀ x, F.FirstCoefficientSlowBound e ω hF (fun _ => 1) T (M + M) x → ∀ i,
      |b.equivFun ((F.realFirstCoefficientFastSubmodule (fun _ => 1) (by simp)
        (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U)).mkQ x) i| ≤
          C * (M + M) / monomialScale T (rows i).val.1)
    (hgrid : ∀ x, F.FirstCoefficientGrid e ω hF (fun _ => 1) l x →
      b.equivFun ((F.realFirstCoefficientFastSubmodule (fun _ => 1) (by simp)
        (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U)).mkQ x) ∈ realDenominatorGrid m)
    (H : Finset (σ → ℤ)) (h₀ : σ → ℤ) (hh₀ : h₀ ∈ H)
    (S R : (σ → ℤ) → F.RealFirstCoefficientModule (fun _ : σ => 1))
    (Z : F.RealFirstCoefficientModule (fun _ : σ => 1))
    (hbox : ∀ h ∈ H, ∀ i, |(h i : ℝ)| ≤ T i)
    (hcommon : ∀ h ∈ H, F.realFirstCoefficientDirectionMap B.coord (fun i => (h i : ℝ)) -
      (S h + F.realFirstCoefficientAdjoint (fun _ => 1) B (R h) + Z) ∈
        F.realFirstCoefficientFastSubmodule (fun _ => 1) (by simp)
          (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U))
    (hS : ∀ h ∈ H, F.FirstCoefficientSlowBound e ω hF (fun _ => 1) T M (S h))
    (hR : ∀ h ∈ H, F.FirstCoefficientGrid e ω hF (fun _ => 1) l (R h)) :
    let Y := F.fastCoefficientDirectionCoordinates U b B
    let A := LinearMap.toMatrix b b (F.realFastCoefficientAdjoint (fun _ => 1) (by simp) U B hB).toLinearMap
    let scale := fun i => monomialScale T (rows i).val.1
    ∃ D : Finset (σ → ℤ), D.card = H.card ∧
      ∃ q : (σ → ℤ) → κ → ℝ, ∀ h ∈ D,
        q h ∈ realDenominatorGrid m ∧
        ‖derivativeGridPoint T scale Y A h (q h)‖ ≤ max 2 (C * (M + M)) := by
  dsimp only
  apply exists_derivative_difference_inputs T _ _ _ m H h₀ (max 2 (C * (M + M)))
  intro h hh
  obtain ⟨r, hr, _, hnorm⟩ := F.bounded_coefficient_derivative_point
    e ω hF U b rows B hB T hT C M M hC hM hM l m hslow hgrid
    h h₀ (hbox h hh) (hbox h₀ hh₀) (S h) (S h₀) (R h) (R h₀) Z
    (hcommon h hh) (hcommon h₀ hh₀) (hS h hh) (hS h₀ hh₀) (hR h hh) (hR h₀ hh₀)
  exact ⟨r, hr, hnorm⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped Matrix TensorProduct

theorem common_coefficient_derivative_system
    {σ ι L : Type*} [Fintype σ] [DecidableEq σ] {d : ℕ}
    [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
    (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol (fun _ : σ => 1)))
    (b : Basis (Fin d) ℝ (F.RealFirstCoefficientModule (fun _ : σ => 1) ⧸
      F.realFirstCoefficientFastSubmodule (fun _ => 1) (by simp)
        (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U)))
    (rows : Fin d → FirstCoefficientIndex (fun _ : σ => 1) ω)
    (hblock : ∀ i j, (rows j).val.1 ≠ i.val.1 →
      b.repr ((F.realFirstCoefficientFastSubmodule (fun _ => 1) (by simp)
        (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U)).mkQ
          (F.realFirstCoefficientBasis e ω hF (fun _ => 1) i)) j = 0)
    (B : F.RealAdaptedPolynomialGroup (fun _ : σ => 1))
    (hB : (F.adaptedReducedRealSymbolHom (fun _ => 1) B).coord ∈
      realificationLieSubalgebra (F.reducedSquareFastDiagonalSubalgebra (fun _ => 1) U))
    (T : σ → ℝ) (hT : ∀ i, 1 ≤ T i) (C M : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M) (l m : ℕ)
    (hslow : ∀ x, F.FirstCoefficientSlowBound e ω hF (fun _ => 1) T (M + M) x → ∀ i,
      |b.equivFun ((F.realFirstCoefficientFastSubmodule (fun _ => 1) (by simp)
        (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U)).mkQ x) i| ≤
          C * (M + M) / monomialScale T (rows i).val.1)
    (hgrid : ∀ x, F.FirstCoefficientGrid e ω hF (fun _ => 1) l x →
      b.equivFun ((F.realFirstCoefficientFastSubmodule (fun _ => 1) (by simp)
        (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U)).mkQ x) ∈ realDenominatorGrid m)
    (H : Finset (σ → ℤ)) (h₀ : σ → ℤ) (hh₀ : h₀ ∈ H)
    (S R : (σ → ℤ) → F.RealFirstCoefficientModule (fun _ : σ => 1))
    (Z : F.RealFirstCoefficientModule (fun _ : σ => 1))
    (hbox : ∀ h ∈ H, ∀ i, |(h i : ℝ)| ≤ T i)
    (hcommon : ∀ h ∈ H, F.realFirstCoefficientDirectionMap B.coord (fun i => (h i : ℝ)) -
      (S h + F.realFirstCoefficientAdjoint (fun _ => 1) B (R h) + Z) ∈
        F.realFirstCoefficientFastSubmodule (fun _ => 1) (by simp)
          (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U))
    (hS : ∀ h ∈ H, F.FirstCoefficientSlowBound e ω hF (fun _ => 1) T M (S h))
    (hR : ∀ h ∈ H, F.FirstCoefficientGrid e ω hF (fun _ => 1) l (R h))
    (haction : ∀ i j, ω (rows i).val.2 ≤ ω (rows j).val.2 →
      LinearMap.toMatrix b b
        (F.realFastCoefficientAdjoint (fun _ => 1) (by simp) U B hB).toLinearMap i j =
          (1 : Matrix (Fin d) (Fin d) ℝ) i j)
    (hm : 0 < m) (δ p : ℝ) (hδ : 0 < δ) (hp : 0 ≤ p)
    (hdense : δ * ∏ i, T i ≤ (H.card : ℝ))
    (hdim : ((Fintype.card σ + Fintype.card (Fin d) : ℕ) : ℝ) ≤ p)
    (hmcap : (m : ℝ) ≤ Real.exp p) (hRcap : max 2 (C * (M + M)) ≤ Real.exp p)
    (hδcap : δ⁻¹ ≤ Real.exp p) (Tmin : ℝ)
    (hmin : Real.exp ((p + 2) ^ 3) < Tmin) (hside : ∀ i, Tmin ≤ T i) :
    ∃ (perm : Equiv.Perm (Fin d)) (a : ℕ) (ha : a ≤ d),
      (∀ i, i.val < a ↔ (rows (perm i)).val.1 = 0) ∧
      let b' := b.reindex perm.symm
      let f := F.realFastCoefficientAdjoint (fun _ => 1) (by simp) U B hB
      let A' := b'.equivFun.symm.trans (f.trans b'.equivFun)
      ∃ η : (Fin a → ℝ) ≃ₗ[ℝ] (ℝ ⊗[ℚ] (L ⧸ F.layer 2)),
      (∀ x, η (fun i => b'.equivFun x (Fin.castLE ha i)) =
        F.realFastCoefficientHorizontal (fun _ => 1) (by simp)
          (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U) x) ∧
      Nonempty (CoordinateDerivativeSystem ha T (F.fastCoefficientDirectionCoordinates U b' B) A'
        (fun i => monomialScale T (rows (perm i)).val.1) (Real.exp ((p + 2) ^ 3))) := by
  have hTpos : ∀ i, 0 < T i := fun i => lt_of_lt_of_le zero_lt_one (hT i)
  obtain ⟨D, hDcard, q, hq⟩ := F.bounded_coefficient_difference_inputs e ω hF U b rows
    B hB T hTpos C M hC hM l m hslow hgrid H h₀ hh₀ S R Z hbox hcommon hS hR
  let V := F.realFirstCoefficientFastSubmodule (fun _ => 1) (by simp)
    (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U)
  let Y := V.mkQ.comp (F.realFirstCoefficientDirectionMap B.coord)
  let f := F.realFastCoefficientAdjoint (fun _ => 1) (by simp) U B hB
  have hDdense : δ * ∏ i, T i ≤ (D.card : ℝ) := by rw [hDcard]; exact hdense
  obtain ⟨perm, a, ha, hzero, hsystem⟩ :=
    firstCoefficient_coordinate_system ω rows b Y f haction T hT m hm
    (max 2 (C * (M + M))) δ
    ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)) hδ D q
    (fun h hh => (hq h hh).1) (fun h hh => (hq h hh).2) hDdense
    p hp hdim hmcap hRcap hδcap Tmin hmin hside
  have hblock' : ∀ i j, (rows (perm j)).val.1 ≠ i.val.1 →
      (b.reindex perm.symm).repr (V.mkQ
        (F.realFirstCoefficientBasis e ω hF (fun _ => 1) i)) j = 0 := by
    intro i j hij
    simpa only [Basis.repr_reindex_apply, Equiv.symm_symm] using hblock i (perm j) hij
  let η := F.realFastCoefficientHorizontalEquiv e ω hF (fun _ : σ => 1) (by simp)
    (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U)
    (b.reindex perm.symm) (fun i => rows (perm i)) hblock' ha hzero
  refine ⟨perm, a, ha, hzero, η, ?_, hsystem⟩
  exact F.realFastCoefficientHorizontalEquiv_projection e ω hF (fun _ : σ => 1) (by simp)
    (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U)
    (b.reindex perm.symm) (fun i => rows (perm i)) hblock' ha hzero

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped Matrix TensorProduct

universe uσ uι uτ uL

variable {σ : Type uσ} {ι : Type uι} {τ : Type uτ} {L : Type uL}
  [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype τ]
  [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)

local notation "ωW" => (fun i : ReducedSquareBasisIndex s ω => squareBasisWeight ω (Subtype.val i))
local notation "bW" => F.squareFiltration.quotientTop.associatedGradedBasis
  (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF)
local notation "Wf" => F.fastPointwiseSquare e ω hF (fun _ : σ => 1) W
local notation "Uf" => F.reducedSquareFastRelativeSubmodule (fun _ : σ => 1) Wf
local notation "J" => F.realFirstCoefficientFastSubmodule (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) Uf
local notation "E" => F.RealFirstCoefficientModule (fun _ : σ => 1)
local notation "Q" => (E ⧸ J)
local notation "G" => F.realFastDiagonalSubgroup (fun _ : σ => 1) Wf
local notation "ρ" => F.realFastCoefficientAction (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) Wf

def BoundedInitialStateFactorization (g₀ : G) (T : σ → ℝ) (rankBound : ℕ) (p : ℝ) : Prop :=
  ∃ k : ℕ, k ≤ rankBound ∧
    ∃ (K : Submodule ℚ (L ⧸ F.layer 2)) (bK : Basis (Fin k) ℚ K),
    ∃ Hk : ℕ, 1 ≤ Hk ∧ (Hk : ℝ) ≤ Real.exp p ∧
      (∀ i j, RationalHeightLE ((F.layerOneBasis e ω hF).repr (bK j).val i) Hk) ∧
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp p ∧
        ∃ x g z : G, x * g * z = g₀ ∧
          F.RealAdaptedCoefficientBound e ω hF (fun _ : σ => 1) T (Real.exp p) x.val.coord ∧
          F.RealAdaptedCoefficientGrid e ω hF (fun _ : σ => 1) m z.val.coord ∧
          ∃ X : F.associatedGradedFiltration.FormalInductionState (F.associatedGradedBasis e ω hF) ω
            (realificationLieSubalgebra (F.fullFastGradedDiagonal W))
            (F.fullFastGradedRelative e ω hF W) (F.gradedHorizontalKernel e ω hF K)
            (F.gradedHorizontalKernelBasis e ω hF K bK) T 2 p,
            X.P = F.realAdaptedGradedPolynomialHom e ω hF (fun _ : σ => 1) g.val

def CommonInitialStateSpec (C : ℕ) : Prop :=
  ∀ (H : ℕ) (p : ℝ) (_hH : 1 ≤ H) (_hp : 0 ≤ p)
    (_hι : (Fintype.card ι : ℝ) ≤ p) (_hσ : (Fintype.card σ : ℝ) ≤ p)
    (_hτ : (Fintype.card τ : ℝ) ≤ p) (_hd : (d : ℝ) ≤ p)
    (_hHp : (H : ℝ) ≤ Real.exp p)
    (_hstructure : ∀ i j k, RationalHeightLE (e.repr ⁅e i, e j⁆ k) H)
    (_hW : BasisGradedSubmodule bW ωW W.toSubmodule)
    (v : τ → F.squareFiltration.quotientTop.AssociatedGraded)
    (_hv : Submodule.span ℚ (Set.range v) = W.toSubmodule)
    (_hheight : ∀ j i, RationalHeightLE ((bW).repr (v j) i) H)
    (g₀ : G) (_hzero : coefficients (F.realAdaptedPolynomialMap (fun _ : σ => 1) g₀.val.coord) 0 = 0)
    (b : Basis (Fin d) ℝ Q) (rows : Fin d → FirstCoefficientIndex (fun _ : σ => 1) ω)
    (sectionMap : (Fin d → ℝ) →ₗ[ℝ] E)
    (_hsection : ∀ y, (J).mkQ (sectionMap y) = b.equivFun.symm y)
    (Cscale : ℝ) (_hC : 0 ≤ Cscale) (_hCp : Cscale ≤ Real.exp p)
    (_hweighted : ∀ (T : σ → ℝ), (∀ i, 0 < T i) → ∀ M : ℝ, 0 ≤ M →
      (∀ x, F.FirstCoefficientSlowBound e ω hF (fun _ : σ => 1) T M x → ∀ i,
        |b.equivFun ((J).mkQ x) i| ≤ Cscale * M / monomialScale T (rows i).val.1) ∧
      (∀ y, (∀ i, |y i| ≤ M / monomialScale T (rows i).val.1) →
        F.FirstCoefficientSlowBound e ω hF (fun _ : σ => 1) T (Cscale * M) (sectionMap y)))
    (δ : ℕ) (_hδ : 0 < δ) (_hδp : (δ : ℝ) ≤ Real.exp p)
    (_hprojectionGrid : ∀ m x, F.FirstCoefficientGrid e ω hF (fun _ : σ => 1) m x →
      b.equivFun ((J).mkQ x) ∈ realDenominatorGrid (δ * m))
    (_hsectionGrid : ∀ m (y : Fin d → ℝ), y ∈ realDenominatorGrid m →
      F.FirstCoefficientGrid e ω hF (fun _ : σ => 1) (δ * m) (sectionMap y))
    (_hblock : ∀ i j, (rows j).val.1 ≠ i.val.1 →
      b.repr ((J).mkQ (F.realFirstCoefficientBasis e ω hF (fun _ : σ => 1) i)) j = 0)
    (_haction : ∀ i j, ω (rows i).val.2 ≤ ω (rows j).val.2 →
      LinearMap.toMatrix b b (ρ g₀).toLinearMap i j = (1 : Matrix (Fin d) (Fin d) ℝ) i j)
    (T : σ → ℝ) (_hT : ∀ i, Real.exp ((p + C) ^ C) ≤ T i)
    (M : ℝ) (_hM : 0 ≤ M) (_hMp : M ≤ Real.exp p)
    (l : ℕ) (_hl : 0 < l) (_hlp : (l : ℝ) ≤ Real.exp p)
    (Hshifts : Finset (σ → ℤ)) (h₀ : σ → ℤ) (_hh₀ : h₀ ∈ Hshifts)
    (S R : (σ → ℤ) → E) (Z : E)
    (_hbox : ∀ h ∈ Hshifts, ∀ i, |(h i : ℝ)| ≤ T i)
    (_hcommon : ∀ h ∈ Hshifts, F.realFirstCoefficientDirectionMap g₀.val.coord (fun i => (h i : ℝ)) -
      (S h + F.realFirstCoefficientAdjoint (fun _ : σ => 1) g₀.val (R h) + Z) ∈ J)
    (_hS : ∀ h ∈ Hshifts, F.FirstCoefficientSlowBound e ω hF (fun _ : σ => 1) T M (S h))
    (_hR : ∀ h ∈ Hshifts, F.FirstCoefficientGrid e ω hF (fun _ : σ => 1) l (R h))
    (density : ℝ) (_hdensity : 0 < density) (_hdensityp : density⁻¹ ≤ Real.exp p)
    (_hdense : density * ∏ i, T i ≤ (Hshifts.card : ℝ)),
    F.BoundedInitialStateFactorization e ω hF W g₀ T d ((p + C) ^ C)

set_option maxRecDepth 5500 in
set_option maxHeartbeats 630000 in
theorem exists_initialFormalState_from_common (C D : ℕ)
    (hbudget : ∀ p : ℝ, 0 ≤ p →
      commonInitialParameter p + 1 ≤ (p + D) ^ D ∧
      (commonInitialParameter p + 2) ^ 3 ≤ (p + D) ^ D ∧
      (commonInitialParameter p + C) ^ C ≤ (p + D) ^ D)
    (hinit : ∀ a : ℕ, F.ExtractedInitialStateSpec (σ := σ) (τ := τ) (a := a) (d := d) e ω hF W C) :
    F.CommonInitialStateSpec (σ := σ) (τ := τ) (d := d) e ω hF W D := by
  intro H p hH hp hι hσ hτ hd hHp hstructure hW v hv hheight g₀ hzero
    b rows sectionMap hsection Cscale hC hCp hweighted δ hδ hδp hprojectionGrid hsectionGrid
    hblock haction T hT M hM hMp l hl hlp Hshifts h₀ hh₀ S R Z hbox hcommon hS hR
    density hdensity hdensityp hdense
  let q := commonExtractionParameter p
  let r := commonInitialParameter p
  have hcontrol := commonExtractionParameter_controls hp
  have hpq : p ≤ q := hcontrol.1
  have hqr : q ≤ r := hcontrol.2.2.2
  have hpr : p ≤ r := hpq.trans hqr
  have hq : 0 ≤ q := hp.trans hpq
  have hr : 0 ≤ r := hp.trans hpr
  have hepq := Real.exp_le_exp.mpr hpq
  have hepr := Real.exp_le_exp.mpr hpr
  have hb := hbudget p hp
  have hTpos (i : σ) : 0 < T i := (Real.exp_pos _).trans_le (hT i)
  have hTlarge (i : σ) : Real.exp (r + 1) ≤ T i :=
    (Real.exp_le_exp.mpr hb.1).trans (hT i)
  have hTone (i : σ) : 1 ≤ T i := (Real.one_le_exp (by linarith : 0 ≤ r + 1)).trans (hTlarge i)
  have hproducts := commonExtractionParameter_products hp hC hCp hM hMp δ l hδp hlp
  have hdim : ((Fintype.card σ + Fintype.card (Fin d) : ℕ) : ℝ) ≤ q := by
    rw [Nat.cast_add, Fintype.card_fin]
    calc
      _ ≤ p + p := add_le_add hσ hd
      _ ≤ q := by linarith [hcontrol.2.1]
  have hmin : Real.exp ((q + 2) ^ 3) < Real.exp (r + 1) :=
    Real.exp_lt_exp.mpr (by change r < r + 1; linarith)
  have hextract := F.common_coefficient_derivative_system e ω hF Wf b rows hblock
    g₀.val g₀.property T hTone Cscale M hC hM l (δ * l)
    ((hweighted T hTpos (M + M) (add_nonneg hM hM)).1)
    (hprojectionGrid l) Hshifts h₀ hh₀ S R Z hbox hcommon hS hR haction
    (Nat.mul_pos hδ hl) density q hdensity hq hdense hdim hproducts.2 hproducts.1
    (hdensityp.trans hepq) (Real.exp (r + 1)) hmin hTlarge
  obtain ⟨perm, a, ha, _, η, hη, ⟨sys⟩⟩ := hextract
  have hsection' := F.exists_reindexed_fast_coefficient_section e ω hF
    (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) Uf b rows sectionMap hsection δ Cscale
    hprojectionGrid hsectionGrid hweighted perm
  obtain ⟨sectionMap', hright', hproj', hgrid', hweighted'⟩ := hsection'
  have har : (a : ℝ) ≤ r := (Nat.cast_le.mpr ha).trans (hd.trans hpr)
  have hTr (i : σ) : Real.exp ((r + C) ^ C) ≤ T i :=
    (Real.exp_le_exp.mpr hb.2.2).trans (hT i)
  have hout := hinit a H r hH hr (hι.trans hpr) (hσ.trans hpr) (hτ.trans hpr) har
    (hHp.trans hepr) hstructure hW v hv hheight g₀ hzero (b.reindex perm.symm)
    (fun i => rows (perm i)) ha η hη sectionMap' hright' Cscale hC (hCp.trans hepr)
    hweighted' δ hδ (hδp.trans hepr) hproj' hgrid' T hTr
    (Real.exp r) (Real.exp_nonneg _) le_rfl sys
  obtain ⟨hk, K, bK, Hk, hHk, hHkp, hKheight, m, hm, hmp, x, g, z, hfactor, hx, hz, X, hX⟩ := hout
  refine ⟨sys.k, hk.trans ha, K, bK, Hk, hHk,
    hHkp.trans (Real.exp_le_exp.mpr hb.2.1), hKheight, m, hm,
    hmp.trans (Real.exp_le_exp.mpr hb.2.2), x, g, z, hfactor, ?_, hz,
    X.enlarge hb.2.2 hTpos, hX⟩
  exact F.realAdaptedCoefficientBound_mono e ω hF (fun _ => 1) T hTpos
    (Real.exp_le_exp.mpr hb.2.2) x.val.coord hx

theorem exists_common_initialState_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
      ∀ {σ : Type uσ} {ι : Type uι} {τ : Type uτ} {L : Type uL}
        [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype τ] [LieRing L] [LieAlgebra ℚ L]
        (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
        (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
        (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded) (d : ℕ),
        F.CommonInitialStateSpec (σ := σ) (τ := τ) (d := d) e ω hF W C := by
  have h := exists_extracted_initialState_bound.{uσ, uι, uτ, uL} s
  obtain ⟨C, _, hinit⟩ := h
  obtain ⟨D, hD, hbudget⟩ := exists_commonInitialParameter_budget C
  refine ⟨D, hD, ?_⟩
  intro σ ι τ L _ _ _ _ _ _ F e ω hF W d
  exact F.exists_initialFormalState_from_common e ω hF W C D hbudget
    (fun a => hinit F e ω hF W a d)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial

universe uσ uι uτ uL

variable {σ : Type uσ} {ι : Type uι} {τ : Type uτ} {L : Type uL}
  [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype τ]
  [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)

local notation "ωW" => (fun i : ReducedSquareBasisIndex s ω => squareBasisWeight ω (Subtype.val i))
local notation "bW" => F.squareFiltration.quotientTop.associatedGradedBasis
  (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF)
local notation "Wf" => F.fastPointwiseSquare e ω hF (fun _ : σ => 1) W
local notation "Uf" => F.reducedSquareFastRelativeSubmodule (fun _ : σ => 1) Wf
local notation "J" => F.realFirstCoefficientFastSubmodule (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) Uf
local notation "E" => F.RealFirstCoefficientModule (fun _ : σ => 1)
local notation "G" => F.realFastDiagonalSubgroup (fun _ : σ => 1) Wf

omit [Fintype σ] [DecidableEq σ] [Fintype ι] in
theorem BoundedInitialStateFactorization.mono
    {g₀ : G} {T : σ → ℝ} {d d' : ℕ} {p q : ℝ}
    (h : F.BoundedInitialStateFactorization e ω hF W g₀ T d p)
    (hd : d ≤ d') (hpq : p ≤ q) (hT : ∀ i, 0 < T i) :
    F.BoundedInitialStateFactorization e ω hF W g₀ T d' q := by
  obtain ⟨k, hk, K, bK, Hk, hHk, hHkp, hKb, m, hm, hmp, x, g, z, hfactor, hx, hz, X, hX⟩ := h
  have hepq := Real.exp_le_exp.mpr hpq
  refine ⟨k, hk.trans hd, K, bK, Hk, hHk, hHkp.trans hepq, hKb, m, hm, hmp.trans hepq,
    x, g, z, hfactor, ?_, hz, X.enlarge hpq hT, hX⟩
  exact F.realAdaptedCoefficientBound_mono e ω hF (fun _ => 1) T hT hepq x.val.coord hx

def FullInitialStateSpec (C : ℕ) : Prop :=
  ∀ (H : ℕ) (p : ℝ) (_hH : 1 ≤ H) (_hp : 0 ≤ p)
    (_hι : (Fintype.card ι : ℝ) ≤ p) (_hσ : (Fintype.card σ : ℝ) ≤ p)
    (_hτ : (Fintype.card τ : ℝ) ≤ p) (_hHp : (H : ℝ) ≤ Real.exp p)
    (_hstructure : ∀ i j k, RationalHeightLE (e.repr ⁅e i, e j⁆ k) H)
    (_hW : BasisGradedSubmodule bW ωW W.toSubmodule)
    (v : τ → F.squareFiltration.quotientTop.AssociatedGraded)
    (_hv : Submodule.span ℚ (Set.range v) = W.toSubmodule)
    (_hheight : ∀ j i, RationalHeightLE ((bW).repr (v j) i) H)
    (g₀ : G) (_hzero : coefficients (F.realAdaptedPolynomialMap (fun _ : σ => 1) g₀.val.coord) 0 = 0)
    (T : σ → ℝ) (_hT : ∀ i, Real.exp ((p + C) ^ C) ≤ T i)
    (M : ℝ) (_hM : 0 ≤ M) (_hMp : M ≤ Real.exp p)
    (l : ℕ) (_hl : 0 < l) (_hlp : (l : ℝ) ≤ Real.exp p)
    (Hshifts : Finset (σ → ℤ)) (h₀ : σ → ℤ) (_hh₀ : h₀ ∈ Hshifts)
    (S R : (σ → ℤ) → E) (Z : E)
    (_hbox : ∀ h ∈ Hshifts, ∀ i, |(h i : ℝ)| ≤ T i)
    (_hcommon : ∀ h ∈ Hshifts, F.realFirstCoefficientDirectionMap g₀.val.coord (fun i => (h i : ℝ)) -
      (S h + F.realFirstCoefficientAdjoint (fun _ : σ => 1) g₀.val (R h) + Z) ∈ J)
    (_hS : ∀ h ∈ Hshifts, F.FirstCoefficientSlowBound e ω hF (fun _ : σ => 1) T M (S h))
    (_hR : ∀ h ∈ Hshifts, F.FirstCoefficientGrid e ω hF (fun _ : σ => 1) l (R h))
    (density : ℝ) (_hdensity : 0 < density) (_hdensityp : density⁻¹ ≤ Real.exp p)
    (_hdense : density * ∏ i, T i ≤ (Hshifts.card : ℝ)),
    F.BoundedInitialStateFactorization e ω hF W g₀ T
      (Fintype.card ι * (s + 2) * (Fintype.card σ + 1) ^ (s + 1)) ((p + C) ^ C)

omit [DecidableEq σ] in
theorem exists_initialFormalState_from_common_family (c C D : ℕ)
    (hcoords : FullFastCoefficientCoordinateSpec.{uσ, uι, uτ, uL} s c)
    (hcommonState : ∀ d : ℕ,
      F.CommonInitialStateSpec (σ := σ) (τ := τ) (d := d) e ω hF W C)
    (hbudget : ∀ p : ℝ, 0 ≤ p → (fullInitialParameter s c p + C) ^ C ≤ (p + D) ^ D) :
    F.FullInitialStateSpec (σ := σ) (τ := τ) e ω hF W D := by
  intro H p hH hp hι hσ hτ hHp hstructure hW v hv hheight g₀ hzero T hT
    M hM hMp l hl hlp Hshifts h₀ hh₀ S R Z hbox hcommon hS hR density hdensity hdensityp hdense
  have hcoordinateData := hcoords F e ω hF (fun _ : σ => 1) (fun _ => Nat.zero_lt_one)
    W hW v hv hH hheight hp hι hσ hτ hHp
  obtain ⟨d, hd, rows, _, b, sectionMap, δ, hδ, hδp, hproj, hgrid, hright,
    hweighted, hblock, haction⟩ := hcoordinateData
  let q := fullInitialParameter s c p
  have hcontrol := fullInitialParameter_controls s c hp
  have hpq : p ≤ q := hcontrol.1
  have hq : 0 ≤ q := hp.trans hpq
  have hepq := Real.exp_le_exp.mpr hpq
  have hcoordinateBound : Real.exp ((p + c) ^ c) ≤ Real.exp q :=
    Real.exp_le_exp.mpr hcontrol.2.2
  have hdim : (d : ℝ) ≤ q := by
    have hd' : (d : ℝ) ≤
        (Fintype.card ι : ℝ) * (s + 2) * ((Fintype.card σ : ℝ) + 1) ^ (s + 1) := by
      exact_mod_cast hd
    apply hd'.trans
    apply le_trans _ hcontrol.2.1
    gcongr
  have hTpos (i : σ) : 0 < T i := (Real.exp_pos _).trans_le (hT i)
  have hTq (i : σ) : Real.exp ((q + C) ^ C) ≤ T i :=
    (Real.exp_le_exp.mpr (hbudget p hp)).trans (hT i)
  have hout := hcommonState d H q hH hq (hι.trans hpq) (hσ.trans hpq) (hτ.trans hpq) hdim
    (hHp.trans hepq) hstructure hW v hv hheight g₀ hzero b rows sectionMap hright
    (Real.exp ((p + c) ^ c)) (Real.exp_nonneg _) hcoordinateBound hweighted
    δ hδ (hδp.trans hcoordinateBound) hproj hgrid hblock (haction g₀.val g₀.property)
    T hTq M hM (hMp.trans hepq) l hl (hlp.trans hepq) Hshifts h₀ hh₀ S R Z
    hbox hcommon hS hR density hdensity (hdensityp.trans hepq) hdense
  exact hout.mono F e ω hF W hd (hbudget p hp) hTpos

theorem exists_full_initialState_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
      ∀ {σ : Type uσ} {ι : Type uι} {τ : Type uτ} {L : Type uL}
        [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype τ] [LieRing L] [LieAlgebra ℚ L]
        (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
        (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
        (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded),
        F.FullInitialStateSpec (σ := σ) (τ := τ) e ω hF W C := by
  have h₁ := exists_fullFast_coefficient_coordinate_bound.{uσ, uι, uτ, uL} s
  obtain ⟨c, _, hcoords⟩ := h₁
  have h₂ := exists_common_initialState_bound.{uσ, uι, uτ, uL} s
  obtain ⟨C, _, hcommonState⟩ := h₂
  obtain ⟨D, hD, hbudget⟩ := exists_fullInitialParameter_budget s c C
  refine ⟨D, hD, ?_⟩
  intro σ ι τ L _ _ _ _ _ _ F e ω hF W
  exact F.exists_initialFormalState_from_common_family e ω hF W c C D hcoords
    (hcommonState F e ω hF W) hbudget

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

universe uσ uι uτ uL

variable {σ : Type uσ} {ι : Type uι} {τ : Type uτ} {L : Type uL}
  [Fintype σ] [Fintype ι] [Fintype τ] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)

local notation "ωW" => (fun i : ReducedSquareBasisIndex s ω => squareBasisWeight ω (Subtype.val i))
local notation "bW" => F.squareFiltration.quotientTop.associatedGradedBasis
  (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF)
local notation "G" => F.realFastDiagonalSubgroup (fun _ : σ => 1) (F.fastPointwiseSquare e ω hF (fun _ => 1) W)

def NormalizedTerminalFactorization (g₀ : G) (η : F.AssociatedGraded →ₗ[ℚ] ℚ)
    (T : σ → ℝ) (p : ℝ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp p ∧
    ∃ x g z : G, x * g * z = g₀ ∧
      F.RealAdaptedCoefficientBound e ω hF (fun _ : σ => 1) T (Real.exp p) x.val.coord ∧
      F.RealAdaptedCoefficientGrid e ω hF (fun _ : σ => 1) m z.val.coord ∧
      F.FastTerminalFactorization e ω hF W η T
        (F.realAdaptedGradedPolynomialHom e ω hF (fun _ : σ => 1) g.val) p

omit [Fintype σ] [Fintype ι] in
theorem NormalizedTerminalFactorization.mono
    {g₀ : G} {η : F.AssociatedGraded →ₗ[ℚ] ℚ} {T : σ → ℝ} {p q : ℝ}
    (h : F.NormalizedTerminalFactorization e ω hF W g₀ η T p)
    (hpq : p ≤ q) (hT : ∀ i, 0 < T i) :
    F.NormalizedTerminalFactorization e ω hF W g₀ η T q := by
  obtain ⟨m, hm, hmp, x, g, z, hfactor, hx, hz, hterminal⟩ := h
  refine ⟨m, hm, hmp.trans (Real.exp_le_exp.mpr hpq), x, g, z, hfactor, ?_, hz,
    hterminal.mono F e ω hF W hpq hT⟩
  exact F.realAdaptedCoefficientBound_mono e ω hF (fun _ => 1) T hT
    (Real.exp_le_exp.mpr hpq) x.val.coord hx

def NormalizedTerminalStateSpec (C : ℕ) : Prop :=
  ∀ (H : ℕ) (p : ℝ) (_hH : 1 ≤ H) (_hp : 0 ≤ p) (_hs : 1 ≤ s)
    (_hι : (Fintype.card ι : ℝ) ≤ p) (_hσ : (Fintype.card σ : ℝ) ≤ p)
    (_hτ : (Fintype.card τ : ℝ) ≤ p) (_hsp : (s + 1 : ℕ) ≤ p)
    (_hHp : (H : ℝ) ≤ Real.exp p)
    (_hstructure : ∀ i j k, RationalHeightLE (e.repr ⁅e i, e j⁆ k) H)
    (_hW : BasisGradedSubmodule bW ωW W.toSubmodule)
    (v : τ → F.squareFiltration.quotientTop.AssociatedGraded)
    (_hv : Submodule.span ℚ (Set.range v) = W.toSubmodule)
    (_hheight : ∀ j i, RationalHeightLE ((bW).repr (v j) i) H)
    (η : F.AssociatedGraded →ₗ[ℚ] ℚ)
    (_hη : ∀ x ∈ F.fullFastGradedRelative e ω hF W,
      basisGradeProjection (F.associatedGradedBasis e ω hF) ω (s + 1) x = x → η x = 0)
    (T : σ → ℝ) (_hT : ∀ i, Real.exp ((p + C) ^ C) ≤ T i)
    (g₀ : G) (d : ℕ) (_hd : (d : ℝ) ≤ p)
    (_hinitial : F.BoundedInitialStateFactorization e ω hF W g₀ T d p),
    F.NormalizedTerminalFactorization e ω hF W g₀ η T ((p + C) ^ C)

theorem exists_normalized_terminalState_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
      ∀ {σ : Type uσ} {ι : Type uι} {τ : Type uτ} {L : Type uL}
        [Fintype σ] [Fintype ι] [Fintype τ] [LieRing L] [LieAlgebra ℚ L]
        (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
        (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
        (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded),
        F.NormalizedTerminalStateSpec (σ := σ) (τ := τ) e ω hF W C := by
  have h := exists_fast_terminalState_bound.{uσ, uι, uτ, uL} s
  obtain ⟨C, hC, hterminal⟩ := h
  refine ⟨C, hC, ?_⟩
  intro σ ι τ L _ _ _ _ _ F e ω hF W H p hH hp hs hι hσ hτ hsp hHp hstructure
    hW v hv hheight η hη T hT g₀ d hd hinitial
  obtain ⟨k, hk, K, bK, Hk, _, hHkp, hKb, m, hm, hmp, x, g, z, hfactor, hx, hz, X, hX⟩ := hinitial
  have hcommon : ((max H Hk : ℕ) : ℝ) ≤ Real.exp p := by
    rw [Nat.cast_max]
    exact max_le hHp hHkp
  have hkr : (k : ℝ) ≤ p := (Nat.cast_le.mpr hk).trans hd
  have hout := hterminal F e ω hF W (max H Hk) p (hH.trans (le_max_left _ _)) hp hs
    hι hσ hτ hsp hcommon (fun i j k => (hstructure i j k).mono (le_max_left _ _))
    hW v hv (fun j i => (hheight j i).mono (le_max_left _ _)) k hkr K bK
    (fun i j => (hKb i j).mono (le_max_right _ _)) η hη T hT X
  have hTpos (i : σ) : 0 < T i := (Real.exp_pos _).trans_le (hT i)
  have hpC : p ≤ (p + C) ^ C := by
    have hCr : (2 : ℝ) ≤ C := Nat.cast_le.mpr hC
    calc
      p ≤ p + C := le_add_of_nonneg_right (Nat.cast_nonneg C)
      _ ≤ (p + C) ^ C := by
        simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ p + C)
          (show 1 ≤ C by omega)
  refine ⟨m, hm, hmp.trans (Real.exp_le_exp.mpr hpC), x, g, z, hfactor, ?_, hz, ?_⟩
  · exact F.realAdaptedCoefficientBound_mono e ω hF (fun _ => 1) T hTpos
      (Real.exp_le_exp.mpr hpC) x.val.coord hx
  · exact (congrArg (fun P => F.FastTerminalFactorization e ω hF W η T P ((p + C) ^ C)) hX).mp hout

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial

universe uσ uι uτ uL

variable {σ : Type uσ} {ι : Type uι} {τ : Type uτ} {L : Type uL}
  [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype τ]
  [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)

local notation "ωW" => (fun i : ReducedSquareBasisIndex s ω => squareBasisWeight ω (Subtype.val i))
local notation "bW" => F.squareFiltration.quotientTop.associatedGradedBasis
  (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF)
local notation "Wf" => F.fastPointwiseSquare e ω hF (fun _ : σ => 1) W
local notation "Uf" => F.reducedSquareFastRelativeSubmodule (fun _ : σ => 1) Wf
local notation "J" => F.realFirstCoefficientFastSubmodule (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) Uf
local notation "E" => F.RealFirstCoefficientModule (fun _ : σ => 1)
local notation "G" => F.realFastDiagonalSubgroup (fun _ : σ => 1) Wf

def CommonTerminalStateSpec (C : ℕ) : Prop :=
  ∀ (H : ℕ) (p : ℝ) (_hH : 1 ≤ H) (_hp : 0 ≤ p) (_hs : 1 ≤ s)
    (_hι : (Fintype.card ι : ℝ) ≤ p) (_hσ : (Fintype.card σ : ℝ) ≤ p)
    (_hτ : (Fintype.card τ : ℝ) ≤ p) (_hHp : (H : ℝ) ≤ Real.exp p)
    (_hstructure : ∀ i j k, RationalHeightLE (e.repr ⁅e i, e j⁆ k) H)
    (_hW : BasisGradedSubmodule bW ωW W.toSubmodule)
    (v : τ → F.squareFiltration.quotientTop.AssociatedGraded)
    (_hv : Submodule.span ℚ (Set.range v) = W.toSubmodule)
    (_hheight : ∀ j i, RationalHeightLE ((bW).repr (v j) i) H)
    (η : F.AssociatedGraded →ₗ[ℚ] ℚ)
    (_hη : ∀ x ∈ F.fullFastGradedRelative e ω hF W,
      basisGradeProjection (F.associatedGradedBasis e ω hF) ω (s + 1) x = x → η x = 0)
    (g₀ : G) (_hzero : coefficients (F.realAdaptedPolynomialMap (fun _ : σ => 1) g₀.val.coord) 0 = 0)
    (T : σ → ℝ) (_hT : ∀ i, Real.exp ((p + C) ^ C) ≤ T i)
    (M : ℝ) (_hM : 0 ≤ M) (_hMp : M ≤ Real.exp p)
    (l : ℕ) (_hl : 0 < l) (_hlp : (l : ℝ) ≤ Real.exp p)
    (Hshifts : Finset (σ → ℤ)) (h₀ : σ → ℤ) (_hh₀ : h₀ ∈ Hshifts)
    (S R : (σ → ℤ) → E) (Z : E)
    (_hbox : ∀ h ∈ Hshifts, ∀ i, |(h i : ℝ)| ≤ T i)
    (_hcommon : ∀ h ∈ Hshifts, F.realFirstCoefficientDirectionMap g₀.val.coord (fun i => (h i : ℝ)) -
      (S h + F.realFirstCoefficientAdjoint (fun _ : σ => 1) g₀.val (R h) + Z) ∈ J)
    (_hS : ∀ h ∈ Hshifts, F.FirstCoefficientSlowBound e ω hF (fun _ : σ => 1) T M (S h))
    (_hR : ∀ h ∈ Hshifts, F.FirstCoefficientGrid e ω hF (fun _ : σ => 1) l (R h))
    (density : ℝ) (_hdensity : 0 < density) (_hdensityp : density⁻¹ ≤ Real.exp p)
    (_hdense : density * ∏ i, T i ≤ (Hshifts.card : ℝ)),
    F.NormalizedTerminalFactorization e ω hF W g₀ η T ((p + C) ^ C)

theorem exists_common_terminalState_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
      ∀ {σ : Type uσ} {ι : Type uι} {τ : Type uτ} {L : Type uL}
        [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype τ] [LieRing L] [LieAlgebra ℚ L]
        (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
        (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
        (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded),
        F.CommonTerminalStateSpec (σ := σ) (τ := τ) e ω hF W C := by
  have h₁ := exists_full_initialState_bound.{uσ, uι, uτ, uL} s
  obtain ⟨c, _, hinit⟩ := h₁
  have h₂ := exists_normalized_terminalState_bound.{uσ, uι, uτ, uL} s
  obtain ⟨C, _, hterminal⟩ := h₂
  obtain ⟨D, hD, hbudget⟩ := exists_commonTerminalParameter_budget s c C
  refine ⟨D, hD, ?_⟩
  intro σ ι τ L _ _ _ _ _ _ F e ω hF W H p hH hp hs hι hσ hτ hHp hstructure
    hW v hv hheight η hη g₀ hzero T hT
    M hM hMp l hl hlp Hshifts h₀ hh₀ S R Z hbox hcommon hS hR density hdensity hdensityp hdense
  let q := commonTerminalParameter s c p
  have hcontrol := commonTerminalParameter_controls s c hp
  have hpq : p ≤ q := hcontrol.1
  have hq : 0 ≤ q := hp.trans hpq
  have hp₀q : (p + c) ^ c ≤ q := hcontrol.2.2.1
  have hqfinal : q ≤ (p + D) ^ D := (hbudget p hp).1
  have hTpos (i : σ) : 0 < T i := (Real.exp_pos _).trans_le (hT i)
  have hTinitial (i : σ) : Real.exp ((p + c) ^ c) ≤ T i :=
    (Real.exp_le_exp.mpr (hp₀q.trans hqfinal)).trans (hT i)
  have hi := hinit F e ω hF W H p hH hp hι hσ hτ hHp hstructure hW v hv hheight g₀ hzero
    T hTinitial M hM hMp l hl hlp Hshifts h₀ hh₀ S R Z hbox hcommon hS hR density hdensity hdensityp hdense
  have hiq := hi.mono F e ω hF W le_rfl hp₀q hTpos
  have hd : ((Fintype.card ι * (s + 2) * (Fintype.card σ + 1) ^ (s + 1) : ℕ) : ℝ) ≤ q := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    apply le_trans _ hcontrol.2.1
    gcongr
  have hTterminal (i : σ) : Real.exp ((q + C) ^ C) ≤ T i :=
    (Real.exp_le_exp.mpr (hbudget p hp).2).trans (hT i)
  have hout := hterminal F e ω hF W H q hH hq hs (hι.trans hpq) (hσ.trans hpq) (hτ.trans hpq)
    hcontrol.2.2.2 (hHp.trans (Real.exp_le_exp.mpr hpq)) hstructure hW v hv hheight
    η hη T hTterminal g₀ _ hd hiq
  exact hout.mono F e ω hF W (hbudget p hp).2 hTpos

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup

universe uσ uι uL

variable {σ : Type uσ} {ι : Type uι} {L : Type uL}
  [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)

local notation "ωW" => (fun i : ReducedSquareBasisIndex s ω => squareBasisWeight ω (Subtype.val i))
local notation "bW" => F.squareFiltration.quotientTop.associatedGradedBasis
  (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF)
local notation "G" => F.realFastDiagonalSubgroup (fun _ : σ => 1) (F.fastPointwiseSquare e ω hF (fun _ => 1) W)

def TerminalCompositionSpec (C : ℕ) : Prop :=
  ∀ (H : ℕ) (p : ℝ) (_hH : 1 ≤ H) (_hp : 0 ≤ p)
    (_hι : (Fintype.card ι : ℝ) ≤ p) (_hσ : (Fintype.card σ : ℝ) ≤ p)
    (_hHp : (H : ℝ) ≤ Real.exp p)
    (_hstructure : ∀ i j k, RationalHeightLE (e.repr ⁅e i, e j⁆ k) H)
    (_hW : BasisGradedSubmodule bW ωW W.toSubmodule)
    (η : F.AssociatedGraded →ₗ[ℚ] ℚ) (T : σ → ℝ) (_hT : ∀ i, 0 < T i) (g₀ : G),
    F.NormalizedTerminalFactorization e ω hF W g₀ η T p →
    F.FastTerminalFactorization e ω hF W η T
      (F.realAdaptedGradedPolynomialHom e ω hF (fun _ : σ => 1) g₀.val) ((p + C) ^ C)

theorem exists_terminalComposition_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
      ∀ {σ : Type uσ} {ι : Type uι} {L : Type uL}
        [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
        (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
        (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
        (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded),
        F.TerminalCompositionSpec (σ := σ) e ω hF W C := by
  have hs := exists_formal_polynomial_product_bound.{uσ, uι, uL} (s + 1) 1 2
  obtain ⟨a, _, hslow⟩ := hs
  have hr := exists_formal_polynomial_product_grid.{uσ, uι, uL} (s + 1) 2
  obtain ⟨b, _, hgrid⟩ := hr
  obtain ⟨C, hC, hbudget⟩ := exists_terminalComposition_budget a b
  refine ⟨C, hC, ?_⟩
  intro σ ι L _ _ _ _ F e ω hF W H p hH hp hι hσ hHp hstructure hW η T hT g₀ hn
  obtain ⟨l, hl, hlp, x, g, z, hnative, hx, hz, hterminal⟩ := hn
  obtain ⟨Z, hZ, hZη, bZ, hbZ, A, P, B, hformal, hA, hB, hzero, hdegree, hcoeff,
    hAbound, m, hm, hmp, hBgrid⟩ := hterminal
  let φ := F.realAdaptedGradedPolynomialHom e ω hF (fun _ : σ => 1)
  let bG := F.associatedGradedBasis e ω hF
  let FG := F.associatedGradedFiltration
  have hgraded := F.associatedGradedBasis_homogeneous_brackets e ω hF
  have hlayers := F.associatedGradedFiltration_layer e ω hF
  have hstructureG (i j k : ι) : RationalHeightLE (bG.repr ⁅bG i, bG j⁆ k) H := by
    rw [F.associatedGradedBasis_bracket e ω hF]
    split_ifs
    · exact hstructure i j k
    · exact rationalHeightLE_zero hH
  have h2p : 0 ≤ 2 * p := by positivity
  have hp2 : p ≤ 2 * p := by linarith
  have hι2 := hι.trans hp2
  have hσ2 := hσ.trans hp2
  have hH2 := hHp.trans (Real.exp_le_exp.mpr hp2)
  have hxb := F.realAdaptedGradedPolynomialHom_bound e ω hF (fun _ : σ => 1) T hT
    (Real.exp_nonneg p) x.val hx
  have hzg := F.realAdaptedGradedPolynomialHom_grid e ω hF (fun _ : σ => 1) l z.val hz
  have hxc := F.realAdaptedGradedPolynomialHom_correction e ω hF W hW x
  have hzc := F.realAdaptedGradedPolynomialHom_correction e ω hF W hW z
  have hinput : Real.exp p ≤ Real.exp ((2 * p + 2) ^ 1) :=
    Real.exp_le_exp.mpr (by rw [pow_one]; linarith)
  have hleft := hslow FG bG ω hlayers H (2 * p) hH h2p hι2 hσ2 hH2 hstructureG T hT
    [φ x.val, A] (by simp) (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact FG.gradedPolynomial_mem_adapted bG ω hlayers (fun _ => 1) _ hxc.2.1
      · exact FG.gradedPolynomial_mem_adapted bG ω hlayers (fun _ => 1) _ hA.2.1) (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hxb.mono _ T hT hinput
      · exact hAbound.mono _ T hT hinput)
  have hleftBound : CoefficientBound (bG.baseChange ℝ) T (Real.exp ((2 * p + a) ^ a))
      (φ x.val * A).coord := by
    simpa only [List.prod_cons, List.prod_nil, mul_one] using hleft
  have hdenom : ((l * m : ℕ) : ℝ) ≤ Real.exp (2 * p) := by
    rw [Nat.cast_mul]
    calc
      _ ≤ Real.exp p * Real.exp p := mul_le_mul hlp hmp (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (2 * p) := by rw [← Real.exp_add]; congr 1; ring
  have hcommonB : CoefficientGrid (bG.baseChange ℝ) (l * m) B.coord :=
    fun α => realDenominatorGrid_subset_of_dvd hm (dvd_mul_left m l) (hBgrid α)
  have hcommonz : CoefficientGrid (bG.baseChange ℝ) (l * m) (φ z.val).coord :=
    fun α => realDenominatorGrid_subset_of_dvd hl (dvd_mul_right l m) (hzg α)
  have hg := hgrid FG bG ω hlayers H (2 * p) hH h2p hι2 hσ2 hH2 hstructureG
    (l * m) (Nat.mul_pos hl hm) hdenom
  obtain ⟨n, hn, hnp, _, hproducts⟩ := hg
  have hright := hproducts [B, φ z.val] (by simp) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact FG.gradedPolynomial_mem_adapted bG ω hlayers (fun _ => 1) _ hB.2.1
    · exact FG.gradedPolynomial_mem_adapted bG ω hlayers (fun _ => 1) _ hzc.2.1) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hcommonB
    · exact hcommonz)
  have hrightGrid : CoefficientGrid (bG.baseChange ℝ) n (B * φ z.val).coord := by
    simpa only [List.prod_cons, List.prod_nil, mul_one] using hright
  have hnative' : φ x.val * φ g.val * φ z.val = φ g₀.val := by
    calc
      _ = φ (x.val * g.val * z.val) := by simp only [map_mul]
      _ = φ g₀.val := congrArg φ (congrArg Subtype.val hnative)
  have hfactor : (φ x.val * A) * P * (B * φ z.val) = φ g₀.val := by
    calc
      _ = φ x.val * (A * P * B) * φ z.val := by group
      _ = φ x.val * φ g.val * φ z.val := congrArg (fun t => φ x.val * t * φ z.val) hformal
      _ = _ := hnative'
  have hb := hbudget p hp
  have hep := Real.exp_le_exp.mpr hb.1
  exact ⟨Z, hZ, hZη, bZ, fun i j => ⟨(hbZ i j).1.trans hep, (hbZ i j).2.trans hep⟩,
    φ x.val * A, P, B * φ z.val, hfactor, hxc.mul hgraded hA, hB.mul hgraded hzc,
    hzero, hdegree, hcoeff, hleftBound.mono _ T hT (Real.exp_le_exp.mpr hb.2.1),
    n, hn, hnp.trans (Real.exp_le_exp.mpr hb.2.2), hrightGrid⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial

universe uσ uι uτ uL

variable {σ : Type uσ} {ι : Type uι} {τ : Type uτ} {L : Type uL}
  [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype τ]
  [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)

local notation "ωW" => (fun i : ReducedSquareBasisIndex s ω => squareBasisWeight ω (Subtype.val i))
local notation "bW" => F.squareFiltration.quotientTop.associatedGradedBasis
  (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF)
local notation "Wf" => F.fastPointwiseSquare e ω hF (fun _ : σ => 1) W
local notation "Uf" => F.reducedSquareFastRelativeSubmodule (fun _ : σ => 1) Wf
local notation "J" => F.realFirstCoefficientFastSubmodule (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) Uf
local notation "E" => F.RealFirstCoefficientModule (fun _ : σ => 1)
local notation "G" => F.realFastDiagonalSubgroup (fun _ : σ => 1) Wf

def CommonFactorizationSpec (C : ℕ) : Prop :=
  ∀ (H : ℕ) (p : ℝ) (_hH : 1 ≤ H) (_hp : 0 ≤ p) (_hs : 1 ≤ s)
    (_hι : (Fintype.card ι : ℝ) ≤ p) (_hσ : (Fintype.card σ : ℝ) ≤ p)
    (_hτ : (Fintype.card τ : ℝ) ≤ p) (_hHp : (H : ℝ) ≤ Real.exp p)
    (_hstructure : ∀ i j k, RationalHeightLE (e.repr ⁅e i, e j⁆ k) H)
    (_hW : BasisGradedSubmodule bW ωW W.toSubmodule)
    (v : τ → F.squareFiltration.quotientTop.AssociatedGraded)
    (_hv : Submodule.span ℚ (Set.range v) = W.toSubmodule)
    (_hheight : ∀ j i, RationalHeightLE ((bW).repr (v j) i) H)
    (η : F.AssociatedGraded →ₗ[ℚ] ℚ)
    (_hη : ∀ x ∈ F.fullFastGradedRelative e ω hF W,
      basisGradeProjection (F.associatedGradedBasis e ω hF) ω (s + 1) x = x → η x = 0)
    (g₀ : G) (_hzero : coefficients (F.realAdaptedPolynomialMap (fun _ : σ => 1) g₀.val.coord) 0 = 0)
    (T : σ → ℝ) (_hT : ∀ i, Real.exp ((p + C) ^ C) ≤ T i)
    (M : ℝ) (_hM : 0 ≤ M) (_hMp : M ≤ Real.exp p)
    (l : ℕ) (_hl : 0 < l) (_hlp : (l : ℝ) ≤ Real.exp p)
    (Hshifts : Finset (σ → ℤ)) (h₀ : σ → ℤ) (_hh₀ : h₀ ∈ Hshifts)
    (S R : (σ → ℤ) → E) (Z : E)
    (_hbox : ∀ h ∈ Hshifts, ∀ i, |(h i : ℝ)| ≤ T i)
    (_hcommon : ∀ h ∈ Hshifts, F.realFirstCoefficientDirectionMap g₀.val.coord (fun i => (h i : ℝ)) -
      (S h + F.realFirstCoefficientAdjoint (fun _ : σ => 1) g₀.val (R h) + Z) ∈ J)
    (_hS : ∀ h ∈ Hshifts, F.FirstCoefficientSlowBound e ω hF (fun _ : σ => 1) T M (S h))
    (_hR : ∀ h ∈ Hshifts, F.FirstCoefficientGrid e ω hF (fun _ : σ => 1) l (R h))
    (density : ℝ) (_hdensity : 0 < density) (_hdensityp : density⁻¹ ≤ Real.exp p)
    (_hdense : density * ∏ i, T i ≤ (Hshifts.card : ℝ)),
    F.FastTerminalFactorization e ω hF W η T
      (F.realAdaptedGradedPolynomialHom e ω hF (fun _ : σ => 1) g₀.val) ((p + C) ^ C)

theorem exists_commonFactorization_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
      ∀ {σ : Type uσ} {ι : Type uι} {τ : Type uτ} {L : Type uL}
        [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype τ] [LieRing L] [LieAlgebra ℚ L]
        (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
        (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
        (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded),
        F.CommonFactorizationSpec (σ := σ) (τ := τ) e ω hF W C := by
  have h₁ := exists_common_terminalState_bound.{uσ, uι, uτ, uL} s
  obtain ⟨c, _, hcommon⟩ := h₁
  have h₂ := exists_terminalComposition_bound.{uσ, uι, uL} s
  obtain ⟨C, _, hcompose⟩ := h₂
  obtain ⟨D, hD, hbudget⟩ := exists_commonTerminalParameter_budget s c C
  refine ⟨D, hD, ?_⟩
  intro σ ι τ L _ _ _ _ _ _ F e ω hF W H p hH hp hs hι hσ hτ hHp hstructure
    hW v hv hheight η hη g₀ hzero T hT M hM hMp l hl hlp Hshifts h₀ hh₀ S R Z
    hbox hcommonIdentity hS hR density hdensity hdensityp hdense
  let q := commonTerminalParameter s c p
  have hcontrol := commonTerminalParameter_controls s c hp
  have hpq : p ≤ q := hcontrol.1
  have hq : 0 ≤ q := hp.trans hpq
  have hp₀q : (p + c) ^ c ≤ q := hcontrol.2.2.1
  have hTpos (i : σ) : 0 < T i := (Real.exp_pos _).trans_le (hT i)
  have hTcommon (i : σ) : Real.exp ((p + c) ^ c) ≤ T i :=
    (Real.exp_le_exp.mpr (hp₀q.trans (hbudget p hp).1)).trans (hT i)
  have hn := hcommon F e ω hF W H p hH hp hs hι hσ hτ hHp hstructure hW v hv hheight
    η hη g₀ hzero T hTcommon M hM hMp l hl hlp Hshifts h₀ hh₀ S R Z hbox hcommonIdentity
    hS hR density hdensity hdensityp hdense
  have hnq := hn.mono F e ω hF W hp₀q hTpos
  have hout := hcompose F e ω hF W H q hH hq (hι.trans hpq) (hσ.trans hpq)
    (hHp.trans (Real.exp_le_exp.mpr hpq)) hstructure hW η T hTpos g₀ hnq
  exact hout.mono F e ω hF W (hbudget p hp).2 hTpos

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial

universe uσ uι uτ uL

variable {σ : Type uσ} {ι : Type uι} {τ : Type uτ} {L : Type uL}
  [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype τ]
  [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)

local notation "ωW" => (fun i : ReducedSquareBasisIndex s ω => squareBasisWeight ω (Subtype.val i))
local notation "bW" => F.squareFiltration.quotientTop.associatedGradedBasis
  (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF)
local notation "Wf" => F.fastPointwiseSquare e ω hF (fun _ : σ => 1) W
local notation "Uf" => F.reducedSquareFastRelativeSubmodule (fun _ : σ => 1) Wf
local notation "J" => F.realFirstCoefficientFastSubmodule (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) Uf
local notation "E" => F.RealFirstCoefficientModule (fun _ : σ => 1)
local notation "G" => F.realFastDiagonalSubgroup (fun _ : σ => 1) Wf

def CommonSymbolFactorizationSpec (C : ℕ) : Prop :=
  ∀ (H : ℕ) (p : ℝ) (_hH : 1 ≤ H) (_hp : 0 ≤ p) (_hs : 1 ≤ s)
    (_hι : (Fintype.card ι : ℝ) ≤ p) (_hσ : (Fintype.card σ : ℝ) ≤ p)
    (_hτ : (Fintype.card τ : ℝ) ≤ p) (_hHp : (H : ℝ) ≤ Real.exp p)
    (_hstructure : ∀ i j k, RationalHeightLE (e.repr ⁅e i, e j⁆ k) H)
    (_hW : BasisGradedSubmodule bW ωW W.toSubmodule)
    (v : τ → F.squareFiltration.quotientTop.AssociatedGraded)
    (_hv : Submodule.span ℚ (Set.range v) = W.toSubmodule)
    (_hheight : ∀ j i, RationalHeightLE ((bW).repr (v j) i) H)
    (η : F.AssociatedGraded →ₗ[ℚ] ℚ)
    (_hη : ∀ x ∈ F.fullFastGradedRelative e ω hF W,
      basisGradeProjection (F.associatedGradedBasis e ω hF) ω (s + 1) x = x → η x = 0)
    (g₀ : G) (_hzero : coefficients (F.realAdaptedPolynomialMap (fun _ : σ => 1) g₀.val.coord) 0 = 0)
    (T : σ → ℝ) (_hT : ∀ i, Real.exp ((p + C) ^ C) ≤ T i)
    (M : ℝ) (_hM : 0 ≤ M) (_hMp : M ≤ Real.exp p)
    (l : ℕ) (_hl : 0 < l) (_hlp : (l : ℝ) ≤ Real.exp p)
    (Hshifts : Finset (σ → ℤ)) (h₀ : σ → ℤ) (_hh₀ : h₀ ∈ Hshifts)
    (S R : (σ → ℤ) → E) (Z : E)
    (_hbox : ∀ h ∈ Hshifts, ∀ i, |(h i : ℝ)| ≤ T i)
    (_hcommon : ∀ h ∈ Hshifts, F.realFirstCoefficientDirectionMap g₀.val.coord (fun i => (h i : ℝ)) -
      (S h + F.realFirstCoefficientAdjoint (fun _ : σ => 1) g₀.val (R h) + Z) ∈ J)
    (_hS : ∀ h ∈ Hshifts, F.FirstCoefficientSlowBound e ω hF (fun _ : σ => 1) T M (S h))
    (_hR : ∀ h ∈ Hshifts, F.FirstCoefficientGrid e ω hF (fun _ : σ => 1) l (R h))
    (density : ℝ) (_hdensity : 0 < density) (_hdensityp : density⁻¹ ≤ Real.exp p)
    (_hdense : density * ∏ i, T i ≤ (Hshifts.card : ℝ)),
    F.SymbolTerminalFactorization e ω hF W η T
      (F.realPolynomialSymbolHom e ω hF (fun _ : σ => 1)
        (F.realAdaptedPolynomialGroupHom (fun _ : σ => 1) g₀.val)) ((p + C) ^ C)

theorem exists_common_symbolFactorization_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
      ∀ {σ : Type uσ} {ι : Type uι} {τ : Type uτ} {L : Type uL}
        [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype τ] [LieRing L] [LieAlgebra ℚ L]
        (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
        (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
        (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded),
        F.CommonSymbolFactorizationSpec (σ := σ) (τ := τ) e ω hF W C := by
  have h := exists_commonFactorization_bound.{uσ, uι, uτ, uL} s
  obtain ⟨C, hC, hfactor⟩ := h
  refine ⟨C, hC, ?_⟩
  intro σ ι τ L _ _ _ _ _ _ F e ω hF W H p hH hp hs hι hσ hτ hHp hstructure
    hW v hv hheight η hη g₀ hzero T hT M hM hMp l hl hlp Hshifts h₀ hh₀ S R Z
    hbox hcommon hS hR density hdensity hdensityp hdense
  apply F.symbolTerminalFactorization_of_native e ω hF W η T g₀.val ((p + C) ^ C)
  exact hfactor F e ω hF W H p hH hp hs hι hσ hτ hHp hstructure hW v hv hheight η hη g₀ hzero
    T hT M hM hMp l hl hlp Hshifts h₀ hh₀ S R Z hbox hcommon hS hR density hdensity hdensityp hdense

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial

universe uσ uι uτ uL

variable {σ : Type uσ} {ι : Type uι} {τ : Type uτ} {L : Type uL}
  [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype τ]
  [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)

local notation "ωW" => (fun i : ReducedSquareBasisIndex s ω => squareBasisWeight ω (Subtype.val i))
local notation "bW" => F.squareFiltration.quotientTop.associatedGradedBasis
  (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF)
local notation "Wf" => F.fastPointwiseSquare e ω hF (fun _ : σ => 1) W
local notation "Uf" => F.reducedSquareFastRelativeSubmodule (fun _ : σ => 1) Wf
local notation "J" => F.realFirstCoefficientFastSubmodule (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) Uf
local notation "E" => F.RealFirstCoefficientModule (fun _ : σ => 1)
local notation "G" => F.realFastDiagonalSubgroup (fun _ : σ => 1) Wf

def UnnormalizedCommonSymbolFactorizationSpec (C : ℕ) : Prop :=
  ∀ (H : ℕ) (p : ℝ) (_hH : 1 ≤ H) (_hp : 0 ≤ p) (_hs : 1 ≤ s)
    (_hι : (Fintype.card ι : ℝ) ≤ p) (_hσ : (Fintype.card σ : ℝ) ≤ p)
    (_hτ : (Fintype.card τ : ℝ) ≤ p) (_hHp : (H : ℝ) ≤ Real.exp p)
    (_hstructure : ∀ i j k, RationalHeightLE (e.repr ⁅e i, e j⁆ k) H)
    (_hW : BasisGradedSubmodule bW ωW W.toSubmodule)
    (v : τ → F.squareFiltration.quotientTop.AssociatedGraded)
    (_hv : Submodule.span ℚ (Set.range v) = W.toSubmodule)
    (_hheight : ∀ j i, RationalHeightLE ((bW).repr (v j) i) H)
    (η : F.AssociatedGraded →ₗ[ℚ] ℚ)
    (_hη : ∀ x ∈ F.fullFastGradedRelative e ω hF W,
      basisGradeProjection (F.associatedGradedBasis e ω hF) ω (s + 1) x = x → η x = 0)
    (g₀ : G)
    (T : σ → ℝ) (_hT : ∀ i, Real.exp ((p + C) ^ C) ≤ T i)
    (M : ℝ) (_hM : 0 ≤ M) (_hMp : M ≤ Real.exp p)
    (l : ℕ) (_hl : 0 < l) (_hlp : (l : ℝ) ≤ Real.exp p)
    (Hshifts : Finset (σ → ℤ)) (h₀ : σ → ℤ) (_hh₀ : h₀ ∈ Hshifts)
    (S R : (σ → ℤ) → E) (Z : E)
    (_hbox : ∀ h ∈ Hshifts, ∀ i, |(h i : ℝ)| ≤ T i)
    (_hcommon : ∀ h ∈ Hshifts, F.realFirstCoefficientDirectionMap g₀.val.coord (fun i => (h i : ℝ)) -
      (S h + F.realFirstCoefficientAdjoint (fun _ : σ => 1) g₀.val (R h) + Z) ∈ J)
    (_hS : ∀ h ∈ Hshifts, F.FirstCoefficientSlowBound e ω hF (fun _ : σ => 1) T M (S h))
    (_hR : ∀ h ∈ Hshifts, F.FirstCoefficientGrid e ω hF (fun _ : σ => 1) l (R h))
    (density : ℝ) (_hdensity : 0 < density) (_hdensityp : density⁻¹ ≤ Real.exp p)
    (_hdense : density * ∏ i, T i ≤ (Hshifts.card : ℝ)),
    F.SymbolTerminalFactorization e ω hF W η T
      (F.realPolynomialSymbolHom e ω hF (fun _ : σ => 1)
        (F.realAdaptedPolynomialGroupHom (fun _ : σ => 1) g₀.val)) ((p + C) ^ C)

theorem exists_unnormalized_common_symbolFactorization_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
      ∀ {σ : Type uσ} {ι : Type uι} {τ : Type uτ} {L : Type uL}
        [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype τ] [LieRing L] [LieAlgebra ℚ L]
        (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
        (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
        (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded),
        F.UnnormalizedCommonSymbolFactorizationSpec (σ := σ) (τ := τ) e ω hF W C := by
  obtain ⟨C, hC, hfactor⟩ := exists_common_symbolFactorization_bound.{uσ, uι, uτ, uL} s
  refine ⟨C, hC, ?_⟩
  intro σ ι τ L _ _ _ _ _ _ F e ω hF W H p hH hp hs hι hσ hτ hHp hstructure
    hW v hv hheight η hη g₀ T hT M hM hMp l hl hlp Hshifts h₀ hh₀ S R Z
    hbox hcommon hS hR density hdensity hdensityp hdense
  let g := F.nativeSymbolNormalize e ω hF (fun _ : σ => 1) g₀.val
  have hsymbol : F.realExtendedSymbolMap (fun _ => 1) g.coord =
      F.realExtendedSymbolMap (fun _ => 1) g₀.val.coord :=
    F.nativeSymbolNormalize_symbol e ω hF (fun _ => 1) g₀.val
  have hprojection : F.adaptedReducedRealSymbolHom (fun _ => 1) g =
      F.adaptedReducedRealSymbolHom (fun _ => 1) g₀.val := by
    apply NilpotentLieBCHGroup.ext
    rw [F.adaptedReducedRealSymbolHom_coord, F.adaptedReducedRealSymbolHom_coord, hsymbol]
  have hfast : g ∈ F.realFastDiagonalSubgroup (fun _ => 1)
      (F.fastPointwiseSquare e ω hF (fun _ => 1) W) := by
    rw [F.mem_realFastDiagonalSubgroup, hprojection]
    exact g₀.property
  let g' : F.realFastDiagonalSubgroup (fun _ : σ => 1)
      (F.fastPointwiseSquare e ω hF (fun _ => 1) W) := ⟨g, hfast⟩
  have hzero : coefficients (F.realAdaptedPolynomialMap (fun _ => 1) g'.val.coord) 0 = 0 :=
    F.nativeSymbolNormalize_constant e ω hF (fun _ => 1) g₀.val
  have hdir := F.realFirstCoefficientDirectionMap_eq_of_symbol_eq e ω hF g g₀.val hsymbol
  have hadj := F.realFirstCoefficientAdjoint_eq_of_symbol_eq e ω hF (fun _ => 1) g g₀.val hsymbol
  have hcommon' : ∀ h ∈ Hshifts,
      F.realFirstCoefficientDirectionMap g'.val.coord (fun i => (h i : ℝ)) -
        (S h + F.realFirstCoefficientAdjoint (fun _ => 1) g'.val (R h) + Z) ∈
      F.realFirstCoefficientFastSubmodule (fun _ => 1) (fun _ => Nat.zero_lt_one)
        (F.reducedSquareFastRelativeSubmodule (fun _ => 1)
          (F.fastPointwiseSquare e ω hF (fun _ => 1) W)) := by
    intro h hh
    change F.realFirstCoefficientDirectionMap g.coord (fun i => (h i : ℝ)) -
      (S h + F.realFirstCoefficientAdjoint (fun _ => 1) g (R h) + Z) ∈ _
    rw [hdir, hadj]
    exact hcommon h hh
  have hout := hfactor F e ω hF W H p hH hp hs hι hσ hτ hHp hstructure
    hW v hv hheight η hη g' hzero T hT M hM hMp l hl hlp Hshifts h₀ hh₀ S R Z
    hbox hcommon' hS hR density hdensity hdensityp hdense
  have heq : F.realPolynomialSymbolHom e ω hF (fun _ => 1)
      (F.realAdaptedPolynomialGroupHom (fun _ => 1) g'.val) =
      F.realPolynomialSymbolHom e ω hF (fun _ => 1)
        (F.realAdaptedPolynomialGroupHom (fun _ => 1) g₀.val) := by
    apply NilpotentLieBCHGroup.ext
    rw [F.realPolynomialSymbolHom_groupHom_coord, F.realPolynomialSymbolHom_groupHom_coord]
    exact hsymbol
  rw [heq] at hout
  exact hout

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.FixedAdaptedSymbolFactorizationBasis
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

theorem rational_basis_coordinates_logHeight
    {ι κ V : Type*} [Fintype ι] [AddCommGroup V] [Module ℚ V]
    (b : Basis ι ℚ V) (c : Basis κ ℚ V) {H : ℕ} {p : ℝ}
    (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p)
    (hentries : ∀ i j, RationalHeightLE (c.repr (b i) j) H)
    (x : V) (hx : ∀ i, rationalLogHeight (b.repr x i) ≤ p) (j : κ) :
    rationalLogHeight (c.repr x j) ≤ (p + 2) ^ 4 := by
  classical
  let K := ⌈Real.exp p⌉₊
  have hK : (K : ℝ) ≤ Real.exp (p + 1) := ceil_exp_le_exp_add_one hp
  have hKH : ((K * H : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ 2) := by
    rw [Nat.cast_mul]
    calc
      _ ≤ Real.exp (p + 1) * Real.exp p :=
        mul_le_mul hK hH (Nat.cast_nonneg H) (Real.exp_nonneg _)
      _ = Real.exp (2 * p + 1) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg p])
  have hcoord := linearMap_coordinate_height b c (LinearMap.id : V →ₗ[ℚ] V)
    hentries x (fun i => rationalHeightLE_ceil_exp (hx i)) j
  have hcost := rational_sum_cost_le_exp (Fintype.card ι) (K * H) hp 2 1 hKH
    (by simpa only [pow_one] using hι.trans (show p ≤ p + 2 by linarith))
  exact rationalLogHeight_le_of_height hcoord hcost

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial

variable {σ ι κ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (c : Basis κ ℚ L) (ν : κ → ℕ)
  (hC : ∀ j, F.layer j = Submodule.span ℚ (c '' {i | j ≤ ν i})) (w : σ → ℕ)

theorem gradedSymbolPolynomial_basis_independent :
    F.gradedSymbolPolynomial c ν hC w = F.gradedSymbolPolynomial b ω hF w := by
  apply LinearMap.ext
  intro x
  obtain ⟨p, rfl⟩ := F.polynomialSymbolMap_surjective w x
  apply coefficients.injective
  ext α
  rw [F.gradedSymbolPolynomial_coefficient_symbol, F.gradedSymbolPolynomial_coefficient_symbol]

theorem symbolPointwiseSubalgebra_basis_independent (W : LieSubalgebra ℚ F.AssociatedGraded) :
    F.symbolPointwiseSubalgebra c ν hC w W = F.symbolPointwiseSubalgebra b ω hF w W := by
  ext x
  simp only [F.mem_symbolPointwiseSubalgebra_iff,
    F.gradedSymbolPolynomial_basis_independent b ω hF c ν hC w]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial

variable {σ ι κ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (c : Basis κ ℚ L) (ν : κ → ℕ)
  (hC : ∀ j, F.layer j = Submodule.span ℚ (c '' {i | j ≤ ν i}))

theorem polynomialSymbolBasis_change_coordinate [DecidableEq σ] (w : σ → ℕ)
    (i : SymbolBasisIndex w ω) (j : SymbolBasisIndex w ν) :
    (F.polynomialSymbolBasis c ν hC w).repr (F.polynomialSymbolBasis b ω hF w i) j =
      if i.val.1 = j.val.1 then c.repr (b i.val.2) j.val.2 else 0 := by
  classical
  rw [F.polynomialSymbolBasis_apply, F.polynomialSymbolBasis_repr_map,
    F.adaptedMonomialBasis_coe, coefficients_monomial]
  by_cases hij : i.val.1 = j.val.1
  · simp only [hij, Finsupp.single_eq_same, ite_true]
  · simp only [Finsupp.single_eq_of_ne (Ne.symm hij), map_zero, Finsupp.zero_apply, ite_eq_right hij]

theorem associatedGradedBasis_change_coordinate (i : ι) (j : κ) :
    (F.associatedGradedBasis c ν hC).repr (F.associatedGradedBasis b ω hF i) j =
      if ω i = ν j then c.repr (b i) j else 0 := by
  classical
  rw [F.associatedGradedBasis_repr, F.associatedGradedBasis_apply,
    F.polynomialSymbolBasis_change_coordinate]
  simp only [unitMonomial_injective.eq_iff]

theorem associatedGradedBasis_projection (k : ℕ) (i : ι) :
    basisGradeProjection (F.associatedGradedBasis c ν hC) ν k (F.associatedGradedBasis b ω hF i) =
      if ω i = k then F.associatedGradedBasis b ω hF i else 0 := by
  classical
  by_cases hik : ω i = k
  · rw [ite_eq_left hik]
    apply (F.associatedGradedBasis c ν hC).repr.injective
    ext j
    simp only [basisGradeProjection_repr, F.associatedGradedBasis_change_coordinate]
    by_cases hj : ν j = k
    · rw [ite_eq_left hj]
    · rw [ite_eq_right hj, ite_eq_right (show ω i ≠ ν j by omega)]
  · rw [ite_eq_right hik]
    apply (F.associatedGradedBasis c ν hC).repr.injective
    ext j
    simp only [basisGradeProjection_repr, F.associatedGradedBasis_change_coordinate,
      map_zero, Finsupp.zero_apply]
    by_cases hj : ν j = k
    · rw [ite_eq_left hj, ite_eq_right (show ω i ≠ ν j by omega)]
    · rw [ite_eq_right hj]

theorem associatedGraded_projection_basis_independent (k : ℕ) :
    basisGradeProjection (F.associatedGradedBasis c ν hC) ν k =
      basisGradeProjection (F.associatedGradedBasis b ω hF) ω k := by
  apply (F.associatedGradedBasis b ω hF).ext
  intro i
  rw [F.associatedGradedBasis_projection b ω hF c ν hC,
    F.associatedGradedBasis_projection b ω hF b ω hF]

theorem associatedGraded_submodule_basis_independent (U : Submodule ℚ F.AssociatedGraded) :
    BasisGradedSubmodule (F.associatedGradedBasis c ν hC) ν U ↔
      BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω U := by
  simp only [BasisGradedSubmodule, F.associatedGraded_projection_basis_independent b ω hF c ν hC]

theorem gradedFrequency_top_basis_independent (η : L →ₗ[ℚ] ℚ) (x : F.AssociatedGraded)
    (hx : basisGradeProjection (F.associatedGradedBasis b ω hF) ω s x = x) :
    F.gradedFrequency c ν hC η x = F.gradedFrequency b ω hF η x := by
  have hm : x ∈ LinearMap.range (F.associatedGradedPieceMap s) := by
    rw [F.associatedGradedPieceMap_range b ω hF]
    rw [← hx]
    exact basisCoordinateProjection_mem_span (F.associatedGradedBasis b ω hF) {i | ω i = s} x
  obtain ⟨v, hv⟩ := hm
  rw [← hv, F.gradedFrequency_top_piece c ν hC, F.gradedFrequency_top_piece b ω hF]

theorem polynomialSymbolBasis_change_height (w : σ → ℕ) {H : ℕ} (hH : 1 ≤ H)
    (hb : ∀ i j, RationalHeightLE (c.repr (b i) j) H)
    (i : SymbolBasisIndex w ω) (j : SymbolBasisIndex w ν) :
    RationalHeightLE ((F.polynomialSymbolBasis c ν hC w).repr
      (F.polynomialSymbolBasis b ω hF w i) j) H := by
  classical
  rw [F.polynomialSymbolBasis_change_coordinate]
  split_ifs
  · exact hb i.val.2 j.val.2
  · exact rationalHeightLE_zero hH

theorem associatedGradedBasis_change_height {H : ℕ} (hH : 1 ≤ H)
    (hb : ∀ i j, RationalHeightLE (c.repr (b i) j) H) (i : ι) (j : κ) :
    RationalHeightLE ((F.associatedGradedBasis c ν hC).repr
      (F.associatedGradedBasis b ω hF i) j) H := by
  classical
  rw [F.associatedGradedBasis_change_coordinate]
  split_ifs
  · exact hb i j
  · exact rationalHeightLE_zero hH

theorem native_symbol_basis_independent (w : σ → ℕ) (g : F.RealAdaptedPolynomialGroup w) :
    F.realPolynomialSymbolHom c ν hC w (F.realAdaptedPolynomialGroupHom w g) =
      F.realPolynomialSymbolHom b ω hF w (F.realAdaptedPolynomialGroupHom w g) := by
  apply NilpotentLieBCHGroup.ext
  rw [F.realPolynomialSymbolHom_groupHom_coord, F.realPolynomialSymbolHom_groupHom_coord]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped Matrix NNReal

def ControlledSymbolBasisChangeSpec (s C : ℕ) : Prop :=
  ∀ {σ ι κ L : Type*} [Fintype σ] [Fintype ι] [Fintype κ] [LieRing L] [LieAlgebra ℚ L]
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (c : Basis κ ℚ L) (ν : κ → ℕ)
    (hC : ∀ j, F.layer j = Submodule.span ℚ (c '' {i | j ≤ ν i}))
    (H : ℕ) (p : ℝ) (_hH : 1 ≤ H) (_hp : 0 ≤ p)
    (_hι : (Fintype.card ι : ℝ) ≤ p) (_hκ : (Fintype.card κ : ℝ) ≤ p)
    (_hσ : (Fintype.card σ : ℝ) ≤ p) (_hHp : (H : ℝ) ≤ Real.exp p)
    (_hb : ∀ i j, RationalHeightLE (c.repr (b i) j) H)
    (T : σ → ℝ) (_hT : ∀ i, 0 < T i) (η : L →ₗ[ℚ] ℚ)
    (X : F.RealPolynomialSymbolGroup (fun _ : σ => 1)),
    F.ControlledSymbolFactorization b ω hF η T X p →
      F.ControlledSymbolFactorization c ν hC η T X ((p + C) ^ C)

set_option maxRecDepth 5500 in
set_option maxHeartbeats 630000 in
theorem exists_controlled_symbol_basis_change (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ControlledSymbolBasisChangeSpec s C := by
  let Q : Polynomial ℕ := (Polynomial.X + Polynomial.C (s + 2)) ^ (s + 2)
  let P : Polynomial ℕ := (Q + 2) ^ 3 + Polynomial.X + (Polynomial.X + 2) ^ 4
  obtain ⟨C, hC, hfinal⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro σ ι κ L _ _ _ _ _ F b ω hF c ν hc H p hH hp hι hκ hσ hHp hb T hT η X hX
  classical
  let w := fun _ : σ => 1
  let q : ℝ := (p + (s + 2 : ℕ)) ^ (s + 2)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := by
    apply (show p ≤ p + (s + 2 : ℕ) from le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
    simpa only [pow_one] using pow_le_pow_right₀
      (show (1 : ℝ) ≤ p + (s + 2 : ℕ) by have := Nat.cast_nonneg (α := ℝ) s; push_cast; linarith)
      (show 1 ≤ s + 2 by omega)
  have hcost : 0 ≤ (q + 2) ^ 3 + p := by positivity
  have hheight : 0 ≤ (p + 2) ^ 4 := by positivity
  have hbound : (q + 2) ^ 3 + p + (p + 2) ^ 4 ≤ (p + C) ^ C := by
    simpa [P, Q, q, Polynomial.eval₂_pow] using hfinal p hp
  have hcostC : (q + 2) ^ 3 + p ≤ (p + C) ^ C := by linarith
  have hheightC : (p + 2) ^ 4 ≤ (p + C) ^ C := by linarith
  let : Fintype (SymbolBasisIndex w ω) :=
    symbolBasisIndexFintype w ω s (fun _ => Nat.zero_lt_one) (F.adaptedBasis_weight_le_step b ω hF)
  let : Fintype (SymbolBasisIndex w ν) :=
    symbolBasisIndexFintype w ν s (fun _ => Nat.zero_lt_one) (F.adaptedBasis_weight_le_step c ν hc)
  let Bb := F.polynomialSymbolBasis b ω hF w
  let Bc := F.polynomialSymbolBasis c ν hc w
  let M : Matrix (SymbolBasisIndex w ν) (SymbolBasisIndex w ω) ℚ := fun i j => Bc.repr (Bb j) i
  have hMb : ∀ i j, RationalHeightLE (M i j) H :=
    fun i j => F.polynomialSymbolBasis_change_height b ω hF c ν hc w hH hb j i
  have hDb : (Fintype.card (SymbolBasisIndex w ω) : ℝ) ≤ q :=
    (Nat.cast_le.mpr (symbolBasisIndex_card_le w ω s (fun _ => Nat.zero_lt_one)
      (F.adaptedBasis_weight_le_step b ω hF))).trans
        (by simpa only [q, Nat.cast_add, Nat.cast_ofNat] using
          symbol_dimension_bound_le_power s (Fintype.card ι) (Fintype.card σ) hp hι hσ)
  have hDc : (Fintype.card (SymbolBasisIndex w ν) : ℝ) ≤ q :=
    (Nat.cast_le.mpr (symbolBasisIndex_card_le w ν s (fun _ => Nat.zero_lt_one)
      (F.adaptedBasis_weight_le_step c ν hc))).trans
        (by simpa only [q, Nat.cast_add, Nat.cast_ofNat] using
          symbol_dimension_bound_le_power s (Fintype.card κ) (Fintype.card σ) hp hκ hσ)
  have hHq : (H : ℝ) ≤ Real.exp q := hHp.trans (Real.exp_le_exp.mpr hpq)
  have hδ : (matrixDenominator M : ℝ) ≤ Real.exp ((q + 2) ^ 3) :=
    real_basis_transfer_denominator Bb Bc hq hDb hDc hHq hMb
  have hblock : ∀ i j, i.val.1 ≠ j.val.1 → M i j = 0 := by
    intro i j hij
    change (F.polynomialSymbolBasis c ν hc w).repr (F.polynomialSymbolBasis b ω hF w j) i = 0
    rw [F.polynomialSymbolBasis_change_coordinate, ite_eq_right hij.symm]
  obtain ⟨m, E, R, B, Z, v, hm, hmp, hprod, hE, hB, hv, hZ, hh, hη, hR⟩ := hX
  let n := matrixDenominator M * m
  have hn : 0 < n := Nat.mul_pos (matrixDenominator_pos M) hm
  have hnC : (n : ℝ) ≤ Real.exp ((p + C) ^ C) := by
    dsimp only [n]
    rw [Nat.cast_mul]
    calc
      _ ≤ Real.exp ((q + 2) ^ 3) * Real.exp p := mul_le_mul hδ hmp (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp ((q + 2) ^ 3 + p) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr hcostC
  have hgrid : F.SymbolRationalGrid c ν hc w n B :=
    real_basis_coordinates_grid Bb Bc m B.coord hB
  have hslow : F.SymbolSlowBound c ν hc w T (Real.exp ((p + C) ^ C)) E := by
    dsimp only [SymbolSlowBound] at hE
    intro i
    have hcoord := congrFun (real_basis_coordinates_transfer Bb Bc E.coord) i
    change |(Bc.baseChange ℝ).repr E.coord i| ≤ _
    rw [hcoord]
    have hEcoord : ∀ j : SymbolBasisIndex w ω,
        |(Bb.baseChange ℝ).repr E.coord j| ≤ Real.exp p / monomialScale T j.val.1 := by
      simpa only [Bb, w] using hE
    have hweighted := weighted_matrix_mulVec_bound (fun i : SymbolBasisIndex w ν => i.val.1)
      (fun j : SymbolBasisIndex w ω => j.val.1) (fun i j => (M i j : ℝ))
      (fun i j hij => by rw [hblock i j hij, Rat.cast_zero]) (H : ℝ≥0)
      (fun i j => (hMb i j).abs_real_le) (monomialScale T) (monomialScale_pos T hT)
      (Real.exp_nonneg p) (fun j => (Bb.baseChange ℝ).repr E.coord j) hEcoord i
    have hfactor : ((Fintype.card (SymbolBasisIndex w ω) : ℝ) + 1) * ((H : ℝ) + 1) ≤
        Real.exp ((q + 2) ^ 3) := by
      have hHlarge : (H : ℝ) ≤ Real.exp ((q + 2) ^ 1) :=
        hHq.trans (Real.exp_le_exp.mpr (by simp))
      calc
        _ ≤ ((Fintype.card (SymbolBasisIndex w ω) : ℝ) + 1) *
            (Real.exp ((q + 2) ^ 1) + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add hHlarge le_rfl) (by positivity)
        _ ≤ _ := matrix_weighted_factor_le_exp_power _ hq hDb 1 (by decide)
    apply hweighted.trans
    apply div_le_div_of_nonneg_right _ (monomialScale_pos T hT i.val.1).le
    calc
      _ ≤ Real.exp ((q + 2) ^ 3) * Real.exp p := mul_le_mul_of_nonneg_right hfactor (Real.exp_nonneg p)
      _ = Real.exp ((q + 2) ^ 3 + p) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr hcostC
  have hcard : Fintype.card κ = Fintype.card ι := by
    rw [← finrank_eq_card_basis c, finrank_eq_card_basis b]
  let e := Fintype.equivOfCardEq hcard
  let v' : κ → F.AssociatedGraded := fun i => v (e i)
  have hrange : Set.range v' = Set.range v := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨e.symm i, congrArg v (e.apply_symm_apply i)⟩
  refine ⟨n, E, R, B, Z, v', hn, hnC, hprod, hslow, hgrid, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrange]
    exact hv
  · exact (F.associatedGraded_submodule_basis_independent b ω hF c ν hc Z.toSubmodule).mpr hZ
  · intro i j
    have hx : ∀ k, rationalLogHeight ((F.associatedGradedBasis b ω hF).repr (v (e i)) k) ≤ p := hh (e i)
    have hbc : ∀ j k, RationalHeightLE ((F.associatedGradedBasis c ν hc).repr
        (F.associatedGradedBasis b ω hF j) k) H :=
      F.associatedGradedBasis_change_height b ω hF c ν hc hH hb
    have htransfer := rational_basis_coordinates_logHeight (F.associatedGradedBasis b ω hF)
      (F.associatedGradedBasis c ν hc) hp hι hHp hbc (v (e i)) hx j
    exact htransfer.trans hheightC
  · intro x hx htop
    have htop' : basisGradeProjection (F.associatedGradedBasis b ω hF) ω s x = x := by
      rw [← F.associatedGraded_projection_basis_independent b ω hF c ν hc s]
      exact htop
    exact (F.gradedFrequency_top_basis_independent b ω hF c ν hc η x htop').trans (hη x hx htop')
  · rw [F.symbolPointwiseSubalgebra_basis_independent b ω hF c ν hc w]
    simpa only [w] using hR

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module

def fixedAdaptedSymbolTransferInput (p q : ℝ) : ℝ :=
  ((p + 3) ^ 5 + q + 1 + 2) ^ 4 + q + 1

theorem exists_fixed_adapted_symbol_factorization_basis (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) {p : ℝ},
      0 ≤ p → D.GeometryComplexityLE p →
      ∃ (c : Basis (Fin (finrank ℚ L)) ℚ L)
        (ν : Fin (finrank ℚ L) → ℕ) (N : ℕ),
      ∃ hC : ∀ j, D.filtration.layer j =
        Submodule.span ℚ (c '' {i | j ≤ ν i}),
      Monotone ν ∧ IsCentralLieBasis c ∧
      (∀ j i, rationalLogHeight (D.basis.repr (c j) i) ≤ p + 1) ∧
      (∀ i j, rationalLogHeight (c.repr (D.basis i) j) ≤ (p + 3) ^ 5) ∧
      (∀ i j k, rationalLogHeight (lieStructureConstants c i j k) ≤ (p + 3) ^ 11) ∧
      0 < N ∧ (N : ℝ) ≤ Real.exp ((p + 3) ^ 9) ∧
      scaledIntegerGrid N ⊆ bchSubgroupCoordinates c D.lattice ∧
      bchSubgroupCoordinates c D.lattice ⊆ denominatorGrid N ∧
      ∀ {q : ℝ}, p ≤ q →
      ∀ {σ : Type*} [Fintype σ], (Fintype.card σ : ℝ) ≤ q →
      ∀ (b : Basis (Fin (finrank ℚ L)) ℚ L)
        (ω : Fin (finrank ℚ L) → ℕ)
        (hF : ∀ j, D.filtration.layer j =
          Submodule.span ℚ (b '' {i | j ≤ ω i})),
        (∀ i j, rationalLogHeight (D.basis.repr (b i) j) ≤ q) →
      ∀ (T : σ → ℝ), (∀ i, 0 < T i) →
      ∀ (η : L →ₗ[ℚ] ℚ)
        (X : D.filtration.RealPolynomialSymbolGroup (fun _ : σ => 1)),
        D.filtration.ControlledSymbolFactorization b ω hF η T X q →
        D.filtration.ControlledSymbolFactorization c ν hC η T X
          ((fixedAdaptedSymbolTransferInput p q + C) ^ C) := by
  obtain ⟨C, hC, hchange⟩ :=
    NilpotentLieFiltration.exists_controlled_symbol_basis_change s
  refine ⟨C, hC, ?_⟩
  intro L _ _ d D p hp hD
  obtain ⟨c, ν, N, hν, hc, hlayers, hcoord, hinv, hbracket,
    hN, hNp, hin, hout⟩ := D.exists_controlled_adapted_basis hp hD
  refine ⟨c, ν, N, hlayers, hν, hc, hcoord, hinv, hbracket,
    hN, hNp, hin, hout, ?_⟩
  intro q hpq σ _ hσ b ω hF hb T hT η X hX
  let t : ℝ := (p + 3) ^ 5 + q + 1
  let R : ℝ := (t + 2) ^ 4 + q + 1
  have hq : 0 ≤ q := hp.trans hpq
  have hA : 0 ≤ (p + 3) ^ 5 := by positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hqt : q ≤ t := by dsimp [t]; linarith
  have hqR : q ≤ R := by
    dsimp only [R]
    linarith [show 0 ≤ (t + 2) ^ 4 by positivity]
  have hR : 0 ≤ R := hq.trans hqR
  have hd : (Fintype.card (Fin d) : ℝ) ≤ q := by
    simpa only [Fintype.card_fin] using hD.1.trans hpq
  have hdim : (Fintype.card (Fin (finrank ℚ L)) : ℝ) ≤ q := by
    simpa only [Fintype.card_fin, finrank_eq_card_basis D.basis] using hd
  have hH₀ : (⌈Real.exp ((p + 3) ^ 5)⌉₊ : ℝ) ≤ Real.exp t :=
    (ceil_exp_le_exp_add_one hA).trans
      (Real.exp_le_exp.mpr (by dsimp [t]; linarith))
  have hbc : ∀ i j, rationalLogHeight (c.repr (b i) j) ≤ (t + 2) ^ 4 := by
    intro i j
    exact rational_basis_coordinates_logHeight D.basis c ht (hd.trans hqt) hH₀
      (fun i j => rationalHeightLE_ceil_exp (hinv i j)) (b i)
      (fun j => (hb i j).trans hqt) j
  have hH : (⌈Real.exp ((t + 2) ^ 4)⌉₊ : ℝ) ≤ Real.exp R :=
    (ceil_exp_le_exp_add_one (by positivity)).trans
      (Real.exp_le_exp.mpr (by dsimp [R]; linarith))
  apply hchange D.filtration b ω hF c ν hlayers
    ⌈Real.exp ((t + 2) ^ 4)⌉₊ R (one_le_ceil_exp _) hR
    (hdim.trans hqR) (hdim.trans hqR) (hσ.trans hqR) hH
    (fun i j => rationalHeightLE_ceil_exp (hbc i j)) T hT η X
  exact hX.mono D.filtration b ω hF hqR hT

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.ReducedSquareGradedKernel
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1))

theorem quotientTopGradedMap_piece (j : ℕ) (x : F.layer j) :
    F.quotientTopGradedMap (F.associatedGradedPieceMap j x) =
      F.quotientTop.associatedGradedPieceMap j
        ⟨lieQuotientMap (F.layerIdeal (s + 1)) x,
          F.quotientLie_mem (F.layerIdeal (s + 1)) (t := s) le_rfl x.property⟩ :=
  F.quotientGradedMap_piece (F.layerIdeal (s + 1)) (t := s) le_rfl j x

theorem reducedSquareGradedSnd_piece (j : ℕ) (x : F.squareFiltration.layer j) :
    F.reducedSquareGradedSndMap
      (F.squareFiltration.quotientTopGradedMap (F.squareFiltration.associatedGradedPieceMap j x)) =
    F.quotientTopGradedMap (F.associatedGradedPieceMap j ⟨x.val.val.2, x.property.2.1⟩) := by
  simp only [reducedSquareGradedSndMap, quotientTopGradedMap]
  rfl

theorem reducedSquareGradedPiece_kernel_relative (j : ℕ) (hpos : 1 ≤ j) (hj : j ≤ s)
    (x : F.squareFiltration.layer j)
    (hx : F.reducedSquareGradedSndMap
      (F.squareFiltration.quotientTopGradedMap (F.squareFiltration.associatedGradedPieceMap j x)) = 0) :
    F.reducedSquareGradedRelativePiece j hpos ⟨x.val.val.1 - x.val.val.2, x.property.2.2⟩ =
      F.squareFiltration.quotientTopGradedMap (F.squareFiltration.associatedGradedPieceMap j x) := by
  rw [F.reducedSquareGradedSnd_piece] at hx
  have hsnd := (F.quotientTopGradedMap_piece_eq_zero_iff j hj _).mp hx
  have hd := (F.reducedSquareGradedDiagonalPiece_eq_zero_iff j hj
    ⟨x.val.val.2, x.property.2.1⟩).mpr hsnd
  have hdec := congrArg F.squareFiltration.quotientTopGradedMap
    (F.squareGradedPiece_decomposition j hpos x)
  rw [map_add] at hdec
  change _ = F.reducedSquareGradedDiagonalPiece j ⟨x.val.val.2, x.property.2.1⟩ +
    F.reducedSquareGradedRelativePiece j hpos ⟨x.val.val.1 - x.val.val.2, x.property.2.2⟩ at hdec
  rw [hd, zero_add] at hdec
  exact hdec.symm

variable (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))

local notation "ωW" => (fun a : ReducedSquareBasisIndex s ω => squareBasisWeight ω (Subtype.val a))
local notation "bW" => F.squareFiltration.quotientTop.associatedGradedBasis
  (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF)

theorem exists_reducedSquareGradedRelativePiece_of_pure_kernel
    (j : ℕ) (hpos : 1 ≤ j) (hj : j ≤ s)
    (y : F.squareFiltration.quotientTop.AssociatedGraded)
    (hy : basisGradeProjection bW ωW j y = y) (hker : F.reducedSquareGradedSndMap y = 0) :
    ∃ x : F.layer (j + 1), F.reducedSquareGradedRelativePiece j hpos x = y := by
  obtain ⟨q, hq⟩ := F.squareFiltration.quotientTop.exists_associatedGradedPieceMap_of_pure
    (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF) j y hy
  obtain ⟨x, hx, hxq⟩ := q.property
  have he : F.squareFiltration.quotientTopGradedMap
      (F.squareFiltration.associatedGradedPieceMap j ⟨x, hx⟩) = y := by
    rw [F.squareFiltration.quotientTopGradedMap_piece]
    refine Eq.trans ?_ hq
    apply congrArg (F.squareFiltration.quotientTop.associatedGradedPieceMap j)
    exact Subtype.ext hxq
  refine ⟨⟨x.val.1 - x.val.2, hx.2.2⟩, ?_⟩
  exact (F.reducedSquareGradedPiece_kernel_relative j hpos hj ⟨x, hx⟩
    (by rw [he]; exact hker)).trans he

theorem reducedSquareGradedDifference_relativePiece (j : ℕ) (hj : 1 ≤ j)
    (x : F.layer (j + 1)) :
    F.reducedSquareGradedDifference e ω hF (F.reducedSquareGradedRelativePiece j hj x) =
      F.associatedGradedPieceMap (j + 1) x := by
  change F.reducedSquareGradedDifference e ω hF
    (F.squareFiltration.quotientTopGradedMap
      (F.squareFiltration.associatedGradedPieceMap j (F.squareRelativeLayer j hj x))) = _
  rw [F.squareFiltration.quotientTopGradedMap_piece,
    ← F.squareFiltration.quotientTop.gradedPieceProjection_eq_pieceMap
      (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF)]
  rw [F.reducedSquareGradedDifference_projection, F.reducedSquareDifference_mk]
  change F.gradedPieceProjection e ω hF (j + 1) ((x : L) - 0) = _
  rw [sub_zero, F.gradedPieceProjection_eq_pieceMap]

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ReindexSymbolFactorization
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {σ ι κ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})) (e : ι ≃ κ)
  (hF' : ∀ j, F.layer j = Submodule.span ℚ ((b.reindex e) '' {k | j ≤ ω (e.symm k)}))

theorem symbolFactorizationIn_reindex_iff (T : σ → ℝ)
    (X : F.RealPolynomialSymbolGroup (fun _ : σ => 1)) (p : ℝ) (l : ℕ)
    (W : LieSubalgebra ℚ F.AssociatedGraded) :
    F.SymbolFactorizationIn (b.reindex e) (fun k => ω (e.symm k)) hF' T X p l W ↔
      F.SymbolFactorizationIn b ω hF T X p l W := by
  simp only [SymbolFactorizationIn,
    F.symbolSlowBound_reindex_iff b ω hF e hF',
    F.symbolRationalGrid_reindex_iff b ω hF e hF',
    F.symbolPointwiseSubalgebra_basis_independent b ω hF
      (b.reindex e) (fun k => ω (e.symm k)) hF']

theorem graded_top_annihilation_reindex_iff (η : L →ₗ[ℚ] ℚ)
    (W : LieSubalgebra ℚ F.AssociatedGraded) :
    (∀ x ∈ W, basisGradeProjection
        (F.associatedGradedBasis (b.reindex e) (fun k => ω (e.symm k)) hF')
        (fun k => ω (e.symm k)) s x = x →
      F.gradedFrequency (b.reindex e) (fun k => ω (e.symm k)) hF' η x = 0) ↔
    (∀ x ∈ W, basisGradeProjection (F.associatedGradedBasis b ω hF) ω s x = x →
      F.gradedFrequency b ω hF η x = 0) := by
  rw [F.associatedGradedBasis_reindex b ω hF e hF',
    F.gradedFrequency_reindex b ω hF e hF' η]
  simp only [basisGradeProjection_reindex]

theorem symbolFactorizationIn_iff_of_basis_reindex (c : Basis κ ℚ L) (ν : κ → ℕ)
    (hC : ∀ j, F.layer j = Submodule.span ℚ (c '' {k | j ≤ ν k}))
    (hc : c = b.reindex e) (hν : ν = fun k => ω (e.symm k))
    (T : σ → ℝ) (X : F.RealPolynomialSymbolGroup (fun _ : σ => 1))
    (p : ℝ) (l : ℕ) (W : LieSubalgebra ℚ F.AssociatedGraded) :
    F.SymbolFactorizationIn c ν hC T X p l W ↔ F.SymbolFactorizationIn b ω hF T X p l W := by
  subst c
  subst ν
  exact F.symbolFactorizationIn_reindex_iff b ω hF e hC T X p l W

theorem graded_top_annihilation_iff_of_basis_reindex (c : Basis κ ℚ L) (ν : κ → ℕ)
    (hC : ∀ j, F.layer j = Submodule.span ℚ (c '' {k | j ≤ ν k}))
    (hc : c = b.reindex e) (hν : ν = fun k => ω (e.symm k))
    (η : L →ₗ[ℚ] ℚ) (W : LieSubalgebra ℚ F.AssociatedGraded) :
    (∀ x ∈ W, basisGradeProjection (F.associatedGradedBasis c ν hC) ν s x = x →
      F.gradedFrequency c ν hC η x = 0) ↔
    (∀ x ∈ W, basisGradeProjection (F.associatedGradedBasis b ω hF) ω s x = x →
      F.gradedFrequency b ω hF η x = 0) := by
  subst c
  subst ν
  exact F.graded_top_annihilation_reindex_iff b ω hF e hC η W

theorem graded_submodule_iff_of_basis_reindex (c : Basis κ ℚ L) (ν : κ → ℕ)
    (hC : ∀ j, F.layer j = Submodule.span ℚ (c '' {k | j ≤ ν k}))
    (hc : c = b.reindex e) (hν : ν = fun k => ω (e.symm k))
    (U : Submodule ℚ F.AssociatedGraded) :
    BasisGradedSubmodule (F.associatedGradedBasis c ν hC) ν U ↔
      BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω U := by
  subst c
  subst ν
  rw [F.associatedGradedBasis_reindex b ω hF e hC]
  exact basisGradedSubmodule_reindex_iff (F.associatedGradedBasis b ω hF) ω e U

theorem associatedGradedBasis_repr_of_basis_reindex (c : Basis κ ℚ L) (ν : κ → ℕ)
    (hC : ∀ j, F.layer j = Submodule.span ℚ (c '' {k | j ≤ ν k}))
    (hc : c = b.reindex e) (hν : ν = fun k => ω (e.symm k))
    (x : F.AssociatedGraded) (i : ι) :
    (F.associatedGradedBasis c ν hC).repr x (e i) =
      (F.associatedGradedBasis b ω hF).repr x i := by
  subst c
  subst ν
  rw [F.associatedGradedBasis_reindex b ω hF e hC,
    Basis.repr_reindex_apply, Equiv.symm_apply_apply]

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RefiltrationLayerBasis
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

theorem span_selected_basis {ι V : Type*} [AddCommGroup V] [Module ℚ V]
    (b : Basis ι ℚ V) (S : Set ι) [DecidablePred (· ∈ S)] :
    Submodule.span ℚ (Set.range (fun i => if i ∈ S then b i else 0)) =
      Submodule.span ℚ (b '' S) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change (if i ∈ S then b i else 0) ∈ Submodule.span ℚ (b '' S)
    split_ifs with hi
    · exact Submodule.subset_span ⟨i, hi, rfl⟩
    · exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    simpa only [ite_eq_left hi] using
      (Submodule.subset_span (s := Set.range (fun i => if i ∈ S then b i else 0)) ⟨i, rfl⟩)

namespace NilpotentLieFiltration

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (w : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ w i}))

theorem exists_refiltration_layer_basis_of_quotient
    {κ : Type*} [Fintype κ] (W : LieSubalgebra ℚ F.AssociatedGraded)
    (f : Basis κ ℚ (F.AssociatedGraded ⧸ W.toSubmodule)) {H : ℕ} (hH : 1 ≤ H)
    (hf : ∀ i k, RationalHeightLE
      (f.repr (W.toSubmodule.mkQ (F.associatedGradedBasis b w hlayers i)) k) H) (j : ℕ) :
    ∃ r : ℕ, r ≤ Fintype.card κ ∧
      ∃ e : Basis (Fin (finrank ℚ (F.gradedRefiltrationLayer W j))) ℚ (F.gradedRefiltrationLayer W j),
        ∀ i k, RationalHeightLE (b.repr (e i : L) k)
          ((Fintype.card ι + 1) * rationalKernelHeight r H ^ Fintype.card ι) := by
  classical
  let v : ι → L := fun i => if j ≤ w i then b i else 0
  let P := W.toSubmodule.mkQ.comp (F.gradedPieceProjection b w hlayers j)
  have hv : ∀ i k, RationalHeightLE (b.repr (v i) k) 1 := by
    intro i k
    dsimp [v]
    split_ifs
    · exact basis_repr_height_one b i k
    · simpa only [map_zero, Finsupp.zero_apply] using rationalHeightLE_zero (by decide : 1 ≤ 1)
  have hPv : ∀ i k, RationalHeightLE (f.repr (P (v i)) k) H := by
    intro i k
    dsimp only [P, v, LinearMap.comp_apply]
    split_ifs
    · rw [F.gradedPieceProjection_basis]
      split_ifs
      · exact hf i k
      · simpa only [map_zero, Finsupp.zero_apply] using rationalHeightLE_zero hH
    · simpa only [map_zero, Finsupp.zero_apply] using rationalHeightLE_zero hH
  have hspan : Submodule.span ℚ (Set.range v) = F.layer j := by
    rw [hlayers j]
    exact span_selected_basis b {i | j ≤ w i}
  have hker : F.layer j ⊓ LinearMap.ker P = F.gradedRefiltrationLayer W j := by
    rw [F.gradedRefiltrationLayer_eq_inf_comap b w hlayers W j]
    dsimp only [P]
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  obtain ⟨r, hr, z, hz, hheight⟩ := exists_bounded_span_kernel_generators b f P v hH hv hPv
  rw [hspan, hker] at hz
  have hh : ∀ i k, RationalHeightLE (b.repr (z i) k)
      ((Fintype.card ι + 1) * rationalKernelHeight r H ^ Fintype.card ι) := by
    simpa only [mul_one] using hheight
  obtain ⟨e, he⟩ := exists_bounded_submodule_basis_from_spanning b _ z hz hh
  exact ⟨r, hr, e, he⟩

theorem exists_uniform_refiltration_layer_bases
    {κ : Type*} [Fintype κ] (W : LieSubalgebra ℚ F.AssociatedGraded)
    (v : κ → F.AssociatedGraded) (hspan : Submodule.span ℚ (Set.range v) = W.toSubmodule)
    {H : ℕ} (hH : 1 ≤ H)
    (hv : ∀ i k, RationalHeightLE ((F.associatedGradedBasis b w hlayers).repr (v i) k) H)
    {p : ℝ} (hp : 0 ≤ p) (hd : (Fintype.card ι : ℝ) ≤ p)
    (hκ : (Fintype.card κ : ℝ) ≤ p) (hHp : (H : ℝ) ≤ Real.exp p) :
    ∃ B : ℕ, 1 ≤ B ∧ (B : ℝ) ≤ Real.exp ((p + (p + 2) ^ 7 + 2) ^ 9) ∧
      ∀ j, ∃ e : Basis (Fin (finrank ℚ (F.gradedRefiltrationLayer W j))) ℚ (F.gradedRefiltrationLayer W j),
        ∀ i k, RationalHeightLE (b.repr (e i : L) k) B := by
  obtain ⟨A, hA, hAp, d, hdim, f, hf⟩ := exists_submodule_quotient_basis_exp
    (F.associatedGradedBasis b w hlayers) W.toSubmodule v hspan hH hv hp hκ hHp
  let B := (Fintype.card ι + 1) * rationalKernelHeight (Fintype.card ι) A ^ Fintype.card ι
  have hB : 1 ≤ B := by
    exact Nat.mul_le_mul (Nat.le_add_left 1 _) (one_le_pow₀ (rationalKernelHeight_pos _ hA))
  let q := p + (p + 2) ^ 7
  have hpq : p ≤ q := le_add_of_nonneg_right (by positivity)
  have hq : 0 ≤ q := hp.trans hpq
  have hAq : (A : ℝ) ≤ Real.exp q := hAp.trans (Real.exp_le_exp.mpr (by dsimp [q]; linarith))
  have hBp : (B : ℝ) ≤ Real.exp ((q + 2) ^ 9) :=
    stepDrop_basis_height_budget _ _ A hq (hd.trans hpq) (hd.trans hpq) hAq
  refine ⟨B, hB, hBp, ?_⟩
  intro j
  obtain ⟨r, hr, e, he⟩ := F.exists_refiltration_layer_basis_of_quotient b w hlayers W f hA
    (fun i k => hf k i) j
  have hrd : r ≤ d := by simpa only [Fintype.card_fin] using hr
  have hrι : r ≤ Fintype.card ι := hrd.trans hdim
  refine ⟨e, fun i k => (he i k).mono ?_⟩
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (rationalKernelHeight_mono hA hrι) _)

end NilpotentLieFiltration
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.NativeCoordinateEstimates
noncomputable section
namespace OAI

section

namespace Erdos3

def refiltrationCoordinateBudget (p : ℝ) : ℝ :=
  ((p + 1 + (p + 3) ^ 7 + 2) ^ 9 + p + 4) ^ 4

theorem refiltrationCoordinateBudget_nonneg {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ refiltrationCoordinateBudget p := by
  unfold refiltrationCoordinateBudget
  positivity

namespace NilpotentLieFiltration

open Module

theorem exists_refiltration_bases_in_coordinates
    {ι κ ν L : Type*} [Fintype ι] [Fintype κ] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
    (b : Basis ν ℚ L) (U : LieSubalgebra ℚ F.AssociatedGraded)
    (v : κ → F.AssociatedGraded) (hspan : Submodule.span ℚ (Set.range v) = U.toSubmodule)
    {p : ℝ} (hp : 0 ≤ p) (hd : (Fintype.card ι : ℝ) ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hv : ∀ i j, rationalLogHeight ((F.associatedGradedBasis e ω hF).repr (v i) j) ≤ p)
    (he : ∀ i j, rationalLogHeight (b.repr (e i) j) ≤ p) :
    ∀ d, ∃ a : Basis (Fin (finrank ℚ (F.gradedRefiltrationLayer U d))) ℚ
        (F.gradedRefiltrationLayer U d),
      ∀ i j, rationalLogHeight (b.repr (a i : L) j) ≤ refiltrationCoordinateBudget p := by
  let H := ⌈Real.exp p⌉₊
  have hHp : (H : ℝ) ≤ Real.exp (p + 1) := ceil_exp_le_exp_add_one hp
  obtain ⟨B, _, hB, hbasis⟩ := F.exists_uniform_refiltration_layer_bases e ω hF U v hspan
    (one_le_ceil_exp p) (fun i j => rationalHeightLE_ceil_exp (hv i j))
    (by linarith : 0 ≤ p + 1) (hd.trans (by linarith)) (hκ.trans (by linarith)) hHp
  let r := (p + 1 + (p + 3) ^ 7 + 2) ^ 9
  have hBr : (B : ℝ) ≤ Real.exp r := by
    simpa only [r, show p + 1 + 2 = p + 3 by ring] using hB
  let t := r + p + 2
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hpt : p ≤ t := by dsimp [t]; linarith
  have hrt : r ≤ t := by dsimp [t]; linarith
  have hHt : (H : ℝ) ≤ Real.exp t :=
    hHp.trans (Real.exp_le_exp.mpr (by dsimp [t]; linarith))
  intro d
  obtain ⟨a, ha⟩ := hbasis d
  refine ⟨a, ?_⟩
  intro i j
  have hx : ∀ k, rationalLogHeight (e.repr (a i : L) k) ≤ t := fun k =>
    (rationalLogHeight_le_of_height (ha i k) hBr).trans hrt
  have h := rational_basis_coordinates_logHeight e b ht (hd.trans hpt) hHt
    (fun i j => rationalHeightLE_ceil_exp (he i j)) (a i : L) hx j
  have hshape : t + 2 = r + p + 4 := by dsimp [t]; ring
  rw [hshape] at h
  exact h

end NilpotentLieFiltration

end Erdos3

end

section

namespace Erdos3

def horizontalCoordinateBudget (p : ℝ) : ℝ :=
  p + p * (refiltrationCoordinateBudget p + 1 + (p + 3) ^ 7)

theorem horizontalCoordinateBudget_nonneg {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ horizontalCoordinateBudget p := by
  have h := refiltrationCoordinateBudget_nonneg hp
  unfold horizontalCoordinateBudget
  positivity

theorem horizontalCoordinateHeight_bound {p : ℝ} (hp : 0 ≤ p)
    (n H K : ℕ) (hn : (n : ℝ) ≤ p)
    (hH : (H : ℝ) ≤ Real.exp (refiltrationCoordinateBudget p + 1))
    (hK : (K : ℝ) ≤ Real.exp ((p + 3) ^ 7)) :
    (((n + 1) * (H * K) ^ n : ℕ) : ℝ) ≤ Real.exp (horizontalCoordinateBudget p) := by
  have hcount : (n : ℝ) + 1 ≤ Real.exp p := by
    linarith [Real.add_one_le_exp p]
  have hsum : 0 ≤ refiltrationCoordinateBudget p + 1 + (p + 3) ^ 7 := by
    have h := refiltrationCoordinateBudget_nonneg hp
    positivity
  calc
    _ ≤ Real.exp p * (Real.exp (refiltrationCoordinateBudget p + 1) *
        Real.exp ((p + 3) ^ 7)) ^ n := by
      push_cast
      gcongr
    _ = Real.exp (p + (n : ℝ) * (refiltrationCoordinateBudget p + 1 + (p + 3) ^ 7)) := by
      rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr (add_le_add le_rfl (mul_le_mul_of_nonneg_right hn hsum))

end Erdos3

end

section

namespace Erdos3

def nativeCoordinateBaseBudget (s : ℕ) (P : ℝ) : ℝ :=
  4 * P + (P + 3) ^ 7 + horizontalCoordinateBudget P +
    (s : ℝ) * P + (P + 3) ^ 2 + 4

def nativeCoordinateInputBudget (s : ℕ) (P : ℝ) : ℝ :=
  nativeCoordinateBaseBudget s P + (nativeCoordinateBaseBudget s P + 2) ^ 3 + P + 2

noncomputable def nativeDependentBudget (s : ℕ) (P : ℝ) : ℝ :=
  let Z := rankDependentInputBudget (nativeCoordinateInputBudget s P)
  Z + sparseGeneratorBudget Z

noncomputable def nativeCoordinateSeparationBudget (s : ℕ) (P : ℝ) : ℝ :=
  separationBudget (nativeCoordinateInputBudget s P) + separationBudget (nativeDependentBudget s P)

noncomputable def nativeDependentDenominatorBudget (s : ℕ) (P : ℝ) : ℝ :=
  nativeDependentBudget s P + (nativeDependentBudget s P + 2) ^ 3 +
    (nativeDependentBudget s P + 2) ^ 36

noncomputable def nativeDependentSlowBudget (s : ℕ) (P : ℝ) : ℝ :=
  (nativeDependentBudget s P + 2) ^ 3 + (nativeDependentBudget s P + 2) ^ 18 +
    nativeDependentBudget s P + 1

theorem nativeCoordinateBaseBudget_bounds (s : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ nativeCoordinateBaseBudget s P ∧ 4 * P ≤ nativeCoordinateBaseBudget s P ∧
      P ≤ nativeCoordinateBaseBudget s P ∧ (P + 3) ^ 7 + 1 ≤ nativeCoordinateBaseBudget s P ∧
      horizontalCoordinateBudget P + 1 ≤ nativeCoordinateBaseBudget s P ∧
      (P + 3) ^ 2 + (s : ℝ) * P ≤ nativeCoordinateBaseBudget s P := by
  have hH := horizontalCoordinateBudget_nonneg hP
  have h₇ : 0 ≤ (P + 3) ^ 7 := by positivity
  have h₂ : 0 ≤ (P + 3) ^ 2 := sq_nonneg _
  have hs : 0 ≤ (s : ℝ) * P := mul_nonneg (Nat.cast_nonneg s) hP
  unfold nativeCoordinateBaseBudget
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem nativeCoordinateInputBudget_bounds (s : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    nativeCoordinateBaseBudget s P ≤ nativeCoordinateInputBudget s P ∧
      (nativeCoordinateBaseBudget s P + 2) ^ 3 + P ≤ nativeCoordinateInputBudget s P ∧
      1 + (nativeCoordinateBaseBudget s P + 2) ^ 3 + nativeCoordinateBaseBudget s P ≤
        nativeCoordinateInputBudget s P := by
  have hU := (nativeCoordinateBaseBudget_bounds s hP).1
  have hc : 0 ≤ (nativeCoordinateBaseBudget s P + 2) ^ 3 := by positivity
  unfold nativeCoordinateInputBudget
  constructor
  · linarith
  constructor <;> linarith

theorem nativeCoordinateInputBudget_nonneg (s : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ nativeCoordinateInputBudget s P :=
  (nativeCoordinateBaseBudget_bounds s hP).1.trans (nativeCoordinateInputBudget_bounds s hP).1

theorem nativeDependentBudget_nonneg (s : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ nativeDependentBudget s P := by
  have hZ := (rankDependentInputBudget_bounds (nativeCoordinateInputBudget_nonneg s hP)).1
  exact add_nonneg hZ (sparseGeneratorBudget_nonneg hZ)

theorem nativeCoordinateSeparationBudget_cutoffs (s : ℕ) {P N : ℝ} (hP : 0 ≤ P)
    (hN : Real.exp (nativeCoordinateSeparationBudget s P) ≤ N) :
    Real.exp (separationBudget (nativeCoordinateInputBudget s P)) ≤ N ∧
      Real.exp (separationBudget (nativeDependentBudget s P)) ≤ N := by
  have h₁ := separationBudget_nonneg (nativeCoordinateInputBudget_nonneg s hP)
  have h₂ := separationBudget_nonneg (nativeDependentBudget_nonneg s hP)
  constructor
  · exact (Real.exp_le_exp.mpr (le_add_of_nonneg_right h₂)).trans hN
  · exact (Real.exp_le_exp.mpr (le_add_of_nonneg_left h₁)).trans hN

theorem nativeDependentSlowBudget_bound (s : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    Real.exp (nativeDependentBudget s P) +
        Real.exp ((nativeDependentBudget s P + 2) ^ 3 + (nativeDependentBudget s P + 2) ^ 18 +
          nativeDependentBudget s P) ≤ Real.exp (nativeDependentSlowBudget s P) := by
  let Q := nativeDependentBudget s P
  let L := (Q + 2) ^ 3 + (Q + 2) ^ 18 + Q
  have hQ : 0 ≤ Q := nativeDependentBudget_nonneg s hP
  have hQL : Q ≤ L := by
    have h₁ : 0 ≤ (Q + 2) ^ 3 := by positivity
    have h₂ : 0 ≤ (Q + 2) ^ 18 := by positivity
    dsimp only [L]
    linarith
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc
    Real.exp Q + Real.exp L ≤ 2 * Real.exp L := by linarith [Real.exp_le_exp.mpr hQL]
    _ ≤ Real.exp 1 * Real.exp L := mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
    _ = Real.exp (L + 1) := (mul_comm _ _).trans (Real.exp_add L 1).symm

end Erdos3

end

section

namespace Erdos3

theorem nativeCoordinate_denominator_bound
    {ι κ : Type*} [Fintype ι] [Fintype κ] (s : ℕ) {P : ℝ} (hP : 0 ≤ P)
    (A : Matrix ι κ ℚ) (l : ℕ) (hl : (l : ℝ) ≤ Real.exp P)
    (hrows : (Fintype.card ι : ℝ) ≤ P) (hcols : (Fintype.card κ : ℝ) ≤ P)
    (hA : ∀ i j, rationalLogHeight (A i j) ≤ (P + 3) ^ 7) :
    ((matrixDenominator A * l : ℕ) : ℝ) ≤ Real.exp (nativeCoordinateInputBudget s P) := by
  obtain ⟨hU, _, hPU, hFU, _, _⟩ := nativeCoordinateBaseBudget_bounds s hP
  have hden : (matrixDenominator A : ℝ) ≤ Real.exp ((nativeCoordinateBaseBudget s P + 2) ^ 3) :=
    matrixDenominator_le_exp_power A hU 1 (hrows.trans hPU) (hcols.trans hPU) (by
      intro i j
      apply ((rationalLogHeight_le_iff (A i j) _).mp (hA i j)).2.trans
      apply Real.exp_le_exp.mpr
      simp only [pow_one]
      linarith)
  rw [Nat.cast_mul]
  calc
    (matrixDenominator A : ℝ) * l ≤
        Real.exp ((nativeCoordinateBaseBudget s P + 2) ^ 3) * Real.exp P :=
      mul_le_mul hden hl (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ = Real.exp ((nativeCoordinateBaseBudget s P + 2) ^ 3 + P) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (nativeCoordinateInputBudget_bounds s hP).2.1

theorem nativeCoordinate_slow_bound (s : ℕ) {P p : ℝ} (hP : 0 ≤ P) (hpP : p ≤ P)
    (n K : ℕ) (hn : (n : ℝ) ≤ P) (hK : (K : ℝ) ≤ Real.exp ((P + 3) ^ 7 + 1)) :
    2 * (((n : ℝ) + 1) * (K + 1) * Real.exp ((P + 3) ^ 2 + (s : ℝ) * p)) ≤
      Real.exp (nativeCoordinateInputBudget s P) := by
  obtain ⟨hU, _, hPU, hFU, _, hSU⟩ := nativeCoordinateBaseBudget_bounds s hP
  let U := nativeCoordinateBaseBudget s P
  have hKU : (K : ℝ) ≤ Real.exp ((U + 2) ^ 1) := by
    apply hK.trans
    apply Real.exp_le_exp.mpr
    simp only [pow_one]
    linarith
  have hfac : ((n : ℝ) + 1) * (K + 1) ≤ Real.exp ((U + 2) ^ 3) := by
    apply le_trans _ (matrix_weighted_factor_le_exp_power n hU (hn.trans hPU) 1 (by decide))
    exact mul_le_mul_of_nonneg_left (add_le_add hKU le_rfl) (by positivity)
  have hSU' : (P + 3) ^ 2 + (s : ℝ) * p ≤ U :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpP (Nat.cast_nonneg s))).trans hSU
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc
    2 * (((n : ℝ) + 1) * (K + 1) * Real.exp ((P + 3) ^ 2 + (s : ℝ) * p)) ≤
        Real.exp 1 * (Real.exp ((U + 2) ^ 3) * Real.exp U) :=
      mul_le_mul htwo (mul_le_mul hfac (Real.exp_le_exp.mpr hSU')
        (Real.exp_pos _).le (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le
    _ = Real.exp (1 + (U + 2) ^ 3 + U) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (nativeCoordinateInputBudget_bounds s hP).2.2

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.HomogeneousQuotientSymbolLiftBounds
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped TensorProduct BigOperators

variable {σ R S V W : Type*} [CommRing R] [CommRing S]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

noncomputable def weightedHomogeneousPart (w : σ → ℕ) (d : ℕ) :
    VectorPolynomial σ R V →ₗ[R] VectorPolynomial σ R V :=
  (MvPolynomial.weightedHomogeneousComponent w d).rTensor V

theorem weightedHomogeneousPart_tmul (w : σ → ℕ) (d : ℕ)
    (P : MvPolynomial σ R) (v : V) :
    weightedHomogeneousPart w d (P ⊗ₜ[R] v) =
      MvPolynomial.weightedHomogeneousComponent w d P ⊗ₜ[R] v := rfl

theorem coefficients_weightedHomogeneousPart (w : σ → ℕ) (d : ℕ)
    (p : VectorPolynomial σ R V) (α : σ →₀ ℕ) :
    coefficients (weightedHomogeneousPart w d p) α =
      if Finsupp.weight w α = d then coefficients p α else 0 := by
  classical
  induction p using TensorProduct.inductionOn with
  | tmul polynomial vector =>
    rw [weightedHomogeneousPart_tmul, coefficients_tmul,
      MvPolynomial.coeff_weightedHomogeneousComponent, coefficients_tmul]
    split <;> simp_all
  | add first second hfirst hsecond =>
    simp only [map_add, Finsupp.add_apply, hfirst, hsecond]
    split <;> simp

theorem weightedHomogeneousPart_monomial (w : σ → ℕ) (d : ℕ)
    (α : σ →₀ ℕ) (v : V) :
    weightedHomogeneousPart w d (monomial (R := R) α v) =
      if Finsupp.weight w α = d then monomial α v else 0 := by
  classical
  apply coefficients.injective
  ext β
  split <;> rename_i hd
  all_goals rw [coefficients_weightedHomogeneousPart]
  by_cases h : α = β
  · subst β
    simp [hd]
  · simp [Ne.symm h]
  by_cases h : α = β
  · subst β
    simp [hd]
  · simp [Ne.symm h]

theorem weightedHomogeneousPart_homogeneous (w : σ → ℕ) (d : ℕ)
    (p : VectorPolynomial σ R V) (α : σ →₀ ℕ) (hα : Finsupp.weight w α ≠ d) :
    coefficients (weightedHomogeneousPart w d p) α = 0 := by
  rw [coefficients_weightedHomogeneousPart, ite_eq_right hα]

theorem weightedHomogeneousPart_eq_self {w : σ → ℕ} {d : ℕ}
    {p : VectorPolynomial σ R V}
    (hp : ∀ α, Finsupp.weight w α ≠ d → coefficients p α = 0) :
    weightedHomogeneousPart w d p = p := by
  apply coefficients.injective
  ext α
  rw [coefficients_weightedHomogeneousPart]
  split
  · rfl
  · exact (hp α ‹_›).symm

theorem coordinate_weightedHomogeneousPart (f : V →+ S) (w : σ → ℕ) (d : ℕ)
    (p : VectorPolynomial σ R V) :
    coordinate f (weightedHomogeneousPart w d p) =
      MvPolynomial.weightedHomogeneousComponent w d (coordinate f p) := by
  classical
  ext α
  simp only [coeff_coordinate, coefficients_weightedHomogeneousPart,
    MvPolynomial.coeff_weightedHomogeneousComponent]
  split <;> simp

theorem map_weightedHomogeneousPart (f : V →ₗ[R] W) (w : σ → ℕ) (d : ℕ)
    (p : VectorPolynomial σ R V) :
    map f (weightedHomogeneousPart w d p) = weightedHomogeneousPart w d (map f p) := by
  apply coefficients.injective
  ext α
  simp only [coefficients_map, coefficients_weightedHomogeneousPart]
  split <;> simp

theorem eval₂_weightedHomogeneousPart [Algebra R S] [Module S V] [IsScalarTower R S V]
    (w : σ → ℕ) (d : ℕ) (x : σ → S) (p : VectorPolynomial σ R V) :
    eval₂ x (weightedHomogeneousPart w d p) =
      ∑ α ∈ (coefficients p).support,
        if Finsupp.weight w α = d then
          (α.prod fun i n => x i ^ n) • coefficients p α else 0 := by
  classical
  conv_lhs => rw [← sum_monomial_coefficients p]
  simp only [Finsupp.sum, map_sum, weightedHomogeneousPart_monomial]
  apply Finset.sum_congr rfl
  intro α _
  split <;> simp [eval₂_monomial]

theorem eval_weightedHomogeneousPart (w : σ → ℕ) (d : ℕ) (x : σ → R)
    (p : VectorPolynomial σ R V) :
    eval x (weightedHomogeneousPart w d p) =
      ∑ α ∈ (coefficients p).support,
        if Finsupp.weight w α = d then
          (α.prod fun i n => x i ^ n) • coefficients p α else 0 := by
  classical
  conv_lhs => rw [← sum_monomial_coefficients p]
  simp only [Finsupp.sum, map_sum, weightedHomogeneousPart_monomial]
  apply Finset.sum_congr rfl
  intro α _
  split <;> simp [eval_monomial]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

variable {σ V : Type*} [AddCommGroup V] [Module ℚ V] [Module ℝ V]
  [IsScalarTower ℚ ℝ V]

noncomputable def weightedRadialPolynomial (w : σ → ℕ)
    (p : VectorPolynomial σ ℚ V) (x : σ → ℝ) : VectorPolynomial Unit ℚ V :=
  ∑ α ∈ (coefficients p).support,
    monomial (Finsupp.single () (Finsupp.weight w α))
      ((α.prod fun i n => x i ^ n) • coefficients p α)

theorem weightedRadialPolynomial_eval (w : σ → ℕ)
    (p : VectorPolynomial σ ℚ V) (x : σ → ℝ) (r : ℚ) :
    eval (fun _ : Unit => r) (weightedRadialPolynomial w p x) =
      eval₂ (fun i => (r : ℝ) ^ w i * x i) p := by
  classical
  unfold weightedRadialPolynomial
  conv_rhs => rw [← sum_monomial_coefficients p]
  simp only [Finsupp.sum, map_sum, eval_monomial, eval₂_monomial]
  apply Finset.sum_congr rfl
  intro α _
  rw [Finsupp.prod_single_index (by simp), weighted_monomial_dilation]
  rw [mul_smul, ← Rat.cast_pow, ← IsScalarTower.algebraMap_smul ℝ (r ^ Finsupp.weight w α)]
  rfl

omit [IsScalarTower ℚ ℝ V] in
theorem weightedRadialPolynomial_coefficient (w : σ → ℕ)
    (p : VectorPolynomial σ ℚ V) (x : σ → ℝ) (d : ℕ) :
    coefficients (weightedRadialPolynomial w p x) (Finsupp.single () d) =
      ∑ α ∈ (coefficients p).support,
        if Finsupp.weight w α = d then
          (α.prod fun i n => x i ^ n) • coefficients p α else 0 := by
  classical
  simp only [weightedRadialPolynomial, map_sum, Finsupp.finsetSum_apply,
    coefficients_monomial, Finsupp.single_apply, (Finsupp.single_injective ()).eq_iff]

theorem weightedRadialPolynomial_eq_zero (w : σ → ℕ)
    (p : VectorPolynomial σ ℚ V) (x : σ → ℝ)
    (hp : ∀ r : ℚ, eval₂ (fun i => (r : ℝ) ^ w i * x i) p = 0) :
    weightedRadialPolynomial w p x = 0 := by
  apply eq_zero_of_eval_zero
  intro r
  have hr : r = fun _ : Unit => r () := by funext i; cases i; rfl
  rw [hr, weightedRadialPolynomial_eval]
  exact hp (r ())

theorem eval₂_weightedHomogeneousPart_eq_zero_on (w : σ → ℕ)
    (p : VectorPolynomial σ ℚ V) (K : Set (σ → ℝ))
    (hK : ∀ x ∈ K, ∀ r : ℚ, (fun i => (r : ℝ) ^ w i * x i) ∈ K)
    (hp : ∀ x ∈ K, eval₂ x p = 0) (d : ℕ) (x : σ → ℝ) (hx : x ∈ K) :
    eval₂ x (weightedHomogeneousPart w d p) = 0 := by
  have hz := weightedRadialPolynomial_eq_zero w p x (fun r => hp _ (hK x hx r))
  have hc := congrArg (fun q : VectorPolynomial Unit ℚ V =>
    coefficients q (Finsupp.single () d)) hz
  rw [eval₂_weightedHomogeneousPart]
  simpa only [weightedRadialPolynomial_coefficient, map_zero, Finsupp.zero_apply] using hc

theorem eval₂_weightedHomogeneousPart_eq_on (w : σ → ℕ)
    (p q : VectorPolynomial σ ℚ V) (K : Set (σ → ℝ))
    (hK : ∀ x ∈ K, ∀ r : ℚ, (fun i => (r : ℝ) ^ w i * x i) ∈ K)
    (hpq : ∀ x ∈ K, eval₂ x p = eval₂ x q)
    (d : ℕ) (x : σ → ℝ) (hx : x ∈ K) :
    eval₂ x (weightedHomogeneousPart w d p) =
      eval₂ x (weightedHomogeneousPart w d q) := by
  have hzero : ∀ y ∈ K, eval₂ y (p - q) = 0 := by
    intro y hy
    rw [map_sub, hpq y hy, sub_self]
  have h := eval₂_weightedHomogeneousPart_eq_zero_on w (p - q) K hK hzero d x hx
  exact sub_eq_zero.mp (by simpa only [map_sub] using h)

theorem eval₂_weightedHomogeneousPart_decomposition_on (w : σ → ℕ)
    (p a c : VectorPolynomial σ ℚ V) (K : Set (σ → ℝ))
    (hK : ∀ x ∈ K, ∀ r : ℚ, (fun i => (r : ℝ) ^ w i * x i) ∈ K)
    (d : ℕ) (hp : ∀ α, Finsupp.weight w α ≠ d → coefficients p α = 0)
    (hdecomp : ∀ x ∈ K, eval₂ x p = eval₂ x a + eval₂ x c)
    (x : σ → ℝ) (hx : x ∈ K) :
    eval₂ x p = eval₂ x (weightedHomogeneousPart w d a) +
      eval₂ x (weightedHomogeneousPart w d c) := by
  have heq : ∀ y ∈ K, eval₂ y p = eval₂ y (a + c) := by
    intro y hy
    simpa only [map_add] using hdecomp y hy
  have h := eval₂_weightedHomogeneousPart_eq_on w p (a + c) K hK heq d x hx
  simpa only [weightedHomogeneousPart_eq_self hp, map_add] using h

theorem eval₂_weightedHomogeneousPart_mem_on (w : σ → ℕ)
    (p : VectorPolynomial σ ℚ V) (K : Set (σ → ℝ))
    (hK : ∀ x ∈ K, ∀ r : ℚ, (fun i => (r : ℝ) ^ w i * x i) ∈ K)
    (S : Submodule ℝ V) (hp : ∀ x ∈ K, eval₂ x p ∈ S)
    (d : ℕ) (x : σ → ℝ) (hx : x ∈ K) :
    eval₂ x (weightedHomogeneousPart w d p) ∈ S := by
  have hzero : ∀ y ∈ K, eval₂ y (map (S.mkQ.restrictScalars ℚ) p) = 0 := by
    intro y hy
    rw [eval₂_map]
    exact (Submodule.Quotient.mk_eq_zero S).mpr (hp y hy)
  have h := eval₂_weightedHomogeneousPart_eq_zero_on w
    (map (S.mkQ.restrictScalars ℚ) p) K hK hzero d x hx
  rw [← map_weightedHomogeneousPart, eval₂_map] at h
  exact (Submodule.Quotient.mk_eq_zero S).mp h

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L Q : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  [AddCommGroup Q] [Module ℚ Q] [Module ℝ Q] [IsScalarTower ℚ ℝ Q]
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

noncomputable def homogeneousQuotientGradedPolynomial (k : ℕ)
    (S : Q →ₗ[ℝ] (ℝ ⊗[ℚ] F.AssociatedGraded)) (p : VectorPolynomial σ ℚ Q) :
    VectorPolynomial σ ℚ (ℝ ⊗[ℚ] F.AssociatedGraded) :=
  map (((basisGradeProjection ((F.associatedGradedBasis b ω hF).baseChange ℝ) ω k).comp S).restrictScalars ℚ) p

theorem homogeneousQuotientGradedPolynomial_coefficient (k : ℕ)
    (S : Q →ₗ[ℝ] (ℝ ⊗[ℚ] F.AssociatedGraded)) (p : VectorPolynomial σ ℚ Q)
    (α : σ →₀ ℕ) :
    coefficients (F.homogeneousQuotientGradedPolynomial b ω hF k S p) α =
      basisGradeProjection ((F.associatedGradedBasis b ω hF).baseChange ℝ) ω k
        (S (coefficients p α)) := by
  rw [homogeneousQuotientGradedPolynomial, coefficients_map]
  rfl

theorem homogeneousQuotientGradedPolynomial_eval (k : ℕ)
    (S : Q →ₗ[ℝ] (ℝ ⊗[ℚ] F.AssociatedGraded)) (p : VectorPolynomial σ ℚ Q)
    (t : σ → ℝ) :
    eval₂ t (F.homogeneousQuotientGradedPolynomial b ω hF k S p) =
      basisGradeProjection ((F.associatedGradedBasis b ω hF).baseChange ℝ) ω k
        (S (eval₂ t p)) := by
  exact eval₂_map _ t p

theorem homogeneousQuotientGradedPolynomial_graded (w : σ → ℕ) (k : ℕ)
    (S : Q →ₗ[ℝ] (ℝ ⊗[ℚ] F.AssociatedGraded)) (p : VectorPolynomial σ ℚ Q)
    (hhom : ∀ α, Finsupp.weight w α ≠ k → coefficients p α = 0) :
    F.homogeneousQuotientGradedPolynomial b ω hF k S p ∈
      gradedPolynomialSubmodule ((F.associatedGradedBasis b ω hF).baseChange ℝ) ω w := by
  apply homogeneous_mem_gradedPolynomialSubmodule _ _ _ k
  · intro α hα
    rw [F.homogeneousQuotientGradedPolynomial_coefficient, hhom α hα, map_zero, map_zero]
  · intro α
    rw [F.homogeneousQuotientGradedPolynomial_coefficient]
    exact basisCoordinateProjection_idempotent _ _ _

noncomputable def homogeneousQuotientSymbolLift (w : σ → ℕ) (k : ℕ)
    (S : Q →ₗ[ℝ] (ℝ ⊗[ℚ] F.AssociatedGraded)) (p : VectorPolynomial σ ℚ Q) :
    F.RealPolynomialSymbol w :=
  F.realSymbolOfGradedPolynomial b ω hF w
    (F.homogeneousQuotientGradedPolynomial b ω hF k S p)

theorem homogeneousQuotientSymbolLift_coordinate (w : σ → ℕ) (k : ℕ)
    (S : Q →ₗ[ℝ] (ℝ ⊗[ℚ] F.AssociatedGraded)) (p : VectorPolynomial σ ℚ Q)
    (z : SymbolBasisIndex w ω) :
    ((F.polynomialSymbolBasis b ω hF w).baseChange ℝ).repr
      (F.homogeneousQuotientSymbolLift b ω hF w k S p) z =
      if ω z.val.2 = k then
        ((F.associatedGradedBasis b ω hF).baseChange ℝ).repr
          (S (coefficients p z.val.1)) z.val.2 else 0 := by
  rw [homogeneousQuotientSymbolLift, F.realSymbolOfGradedPolynomial_coordinate,
    F.homogeneousQuotientGradedPolynomial_coefficient, basisGradeProjection_repr]

theorem realGradedSymbolPolynomial_homogeneousQuotientSymbolLift (w : σ → ℕ) (k : ℕ)
    (S : Q →ₗ[ℝ] (ℝ ⊗[ℚ] F.AssociatedGraded)) (p : VectorPolynomial σ ℚ Q)
    (hhom : ∀ α, Finsupp.weight w α ≠ k → coefficients p α = 0) :
    F.realGradedSymbolPolynomial b ω hF w
        (F.homogeneousQuotientSymbolLift b ω hF w k S p) =
      F.homogeneousQuotientGradedPolynomial b ω hF k S p := by
  exact F.realGradedSymbolPolynomial_ofGradedPolynomial b ω hF w _
    (F.homogeneousQuotientGradedPolynomial_graded b ω hF w k S p hhom)

theorem homogeneousQuotientSymbolLift_eval (w : σ → ℕ) (k : ℕ)
    (S : Q →ₗ[ℝ] (ℝ ⊗[ℚ] F.AssociatedGraded)) (p : VectorPolynomial σ ℚ Q)
    (hhom : ∀ α, Finsupp.weight w α ≠ k → coefficients p α = 0) (t : σ → ℝ) :
    eval₂ t (F.realGradedSymbolPolynomial b ω hF w
      (F.homogeneousQuotientSymbolLift b ω hF w k S p)) =
      basisGradeProjection ((F.associatedGradedBasis b ω hF).baseChange ℝ) ω k
        (S (eval₂ t p)) := by
  rw [F.realGradedSymbolPolynomial_homogeneousQuotientSymbolLift b ω hF w k S p hhom]
  exact F.homogeneousQuotientGradedPolynomial_eval b ω hF k S p t

theorem homogeneousQuotientSymbolLift_pure (w : σ → ℕ) (k : ℕ)
    (S : Q →ₗ[ℝ] (ℝ ⊗[ℚ] F.AssociatedGraded)) (p : VectorPolynomial σ ℚ Q) :
    basisGradeProjection ((F.polynomialSymbolBasis b ω hF w).baseChange ℝ)
      (fun z => ω z.val.2) k (F.homogeneousQuotientSymbolLift b ω hF w k S p) =
      F.homogeneousQuotientSymbolLift b ω hF w k S p := by
  apply ((F.polynomialSymbolBasis b ω hF w).baseChange ℝ).repr.injective
  ext z
  rw [basisGradeProjection_repr, F.homogeneousQuotientSymbolLift_coordinate]
  split_ifs <;> rfl

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

open Module VectorPolynomial
open scoped BigOperators TensorProduct

theorem linearMap_abs_repr_le {V W ι κ : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] [Fintype ι]
    (b : Basis ι ℝ V) (c : Basis κ ℝ W) (S : V →ₗ[ℝ] W)
    {A B : ℝ} (hA : 0 ≤ A)
    (hS : ∀ i j, |c.repr (S (b j)) i| ≤ B)
    (x : V) (hx : ∀ j, |b.repr x j| ≤ A) (i : κ) :
    |c.repr (S x) i| ≤ (Fintype.card ι : ℝ) * B * A := by
  classical
  have he : c.repr (S x) i = ∑ j, b.repr x j * c.repr (S (b j)) i := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [he]
  calc
    |∑ j, b.repr x j * c.repr (S (b j)) i| ≤
        ∑ j, |b.repr x j * c.repr (S (b j)) i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : ι, A * B := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (hx j) (hS i j) (abs_nonneg _) hA
    _ = _ := by simp; ring

namespace VectorPolynomial

theorem weightedHomogeneousPart_coordinateBound {σ ι V : Type*}
    [AddCommGroup V] [Module ℚ V] [Module ℝ V]
    (b : Basis ι ℝ V) (T : σ → ℝ) (hT : ∀ j, 0 < T j)
    {M : ℝ} (hM : 0 ≤ M) (p : VectorPolynomial σ ℚ V)
    (hp : ∀ α i, |b.repr (coefficients p α) i| ≤ M / monomialScale T α)
    (w : σ → ℕ) (k : ℕ) :
    ∀ α i, |b.repr (coefficients (weightedHomogeneousPart w k p) α) i| ≤
      M / monomialScale T α := by
  intro α i
  rw [coefficients_weightedHomogeneousPart]
  split_ifs
  · exact hp α i
  · simpa using div_nonneg hM (monomialScale_pos T hT α).le

theorem weightedHomogeneousPart_coordinateGrid {σ ι V : Type*}
    [AddCommGroup V] [Module ℚ V] [Module ℝ V]
    (b : Basis ι ℝ V) (p : VectorPolynomial σ ℚ V) (q : ℕ)
    (hp : ∀ α, (fun i => b.repr (coefficients p α) i) ∈ realDenominatorGrid q)
    (w : σ → ℕ) (k : ℕ) :
    ∀ α, (fun i => b.repr (coefficients (weightedHomogeneousPart w k p) α) i) ∈
      realDenominatorGrid q := by
  intro α
  rw [coefficients_weightedHomogeneousPart]
  split_ifs
  · exact hp α
  · refine ⟨0, ?_⟩
    ext i
    simp

variable {σ ι κ V W : Type*} [LieRing V] [LieAlgebra ℚ V] [LieAlgebra ℝ V]
  [LieRing W] [LieAlgebra ℚ W] [LieAlgebra ℝ W]

theorem CoefficientBound.map [Fintype ι] (b : Basis ι ℝ V) (c : Basis κ ℝ W)
    (S : V →ₗ[ℝ] W) (T : σ → ℝ) (hT : ∀ j, 0 < T j)
    {M B : ℝ} (hM : 0 ≤ M)
    (hS : ∀ i j, |c.repr (S (b j)) i| ≤ B)
    {p : VectorPolynomial σ ℚ V} (hp : CoefficientBound b T M p) :
    CoefficientBound c T ((Fintype.card ι : ℝ) * B * M)
      (VectorPolynomial.map (S.restrictScalars ℚ) p) := by
  intro α i
  rw [coefficients_map]
  exact (linearMap_abs_repr_le b c S
    (div_nonneg hM (monomialScale_pos T hT α).le) hS
    (coefficients p α) (hp α) i).trans_eq (by ring)

theorem CoefficientBound.gradeProjection (b : Basis ι ℝ V) (ω : ι → ℕ) (k : ℕ)
    (T : σ → ℝ) {M : ℝ} {p : VectorPolynomial σ ℚ V}
    (hp : CoefficientBound b T M p) :
    CoefficientBound b T M
      (VectorPolynomial.map ((basisGradeProjection b ω k).restrictScalars ℚ) p) := by
  intro α i
  rw [coefficients_map]
  exact (basisCoordinateProjection_abs_repr_le b {i | ω i = k}
    (coefficients p α) i).trans (hp α i)

theorem CoefficientGrid.gradeProjection (b : Basis ι ℝ V) (ω : ι → ℕ) (k : ℕ)
    {q : ℕ} {p : VectorPolynomial σ ℚ V} (hp : CoefficientGrid b q p) :
    CoefficientGrid b q (VectorPolynomial.map ((basisGradeProjection b ω k).restrictScalars ℚ) p) := by
  intro α
  rw [coefficients_map]
  exact basisCoordinateProjection_real_grid b {i | ω i = k} q _ (hp α)

theorem CoefficientBound.weightedHomogeneousPart (b : Basis ι ℝ V)
    (T : σ → ℝ) (hT : ∀ j, 0 < T j) {M : ℝ} (hM : 0 ≤ M)
    {p : VectorPolynomial σ ℚ V} (hp : CoefficientBound b T M p)
    (w : σ → ℕ) (k : ℕ) :
    CoefficientBound b T M (weightedHomogeneousPart w k p) :=
  weightedHomogeneousPart_coordinateBound b T hT hM p hp w k

theorem CoefficientGrid.weightedHomogeneousPart (b : Basis ι ℝ V)
    {q : ℕ} {p : VectorPolynomial σ ℚ V} (hp : CoefficientGrid b q p)
    (w : σ → ℕ) (k : ℕ) :
    CoefficientGrid b q (weightedHomogeneousPart w k p) :=
  weightedHomogeneousPart_coordinateGrid b p q hp w k

end VectorPolynomial

namespace NilpotentLieFiltration

variable {σ ι κ L Q : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  [AddCommGroup Q] [Module ℚ Q] [Module ℝ Q] [IsScalarTower ℚ ℝ Q]
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem homogeneousQuotientGradedPolynomial_coefficientBound [Fintype κ]
    (eQ : Basis κ ℝ Q) (k : ℕ)
    (S : Q →ₗ[ℝ] (ℝ ⊗[ℚ] F.AssociatedGraded))
    (p : VectorPolynomial σ ℚ Q) (T : σ → ℝ) (hT : ∀ j, 0 < T j)
    {M B : ℝ} (hM : 0 ≤ M)
    (hS : ∀ i j, |((F.associatedGradedBasis b ω hF).baseChange ℝ).repr
      (S (eQ j)) i| ≤ B)
    (hp : ∀ α j, |eQ.repr (coefficients p α) j| ≤ M / monomialScale T α) :
    CoefficientBound ((F.associatedGradedBasis b ω hF).baseChange ℝ) T
      ((Fintype.card κ : ℝ) * B * M)
      (F.homogeneousQuotientGradedPolynomial b ω hF k S p) := by
  intro α i
  rw [F.homogeneousQuotientGradedPolynomial_coefficient]
  apply (basisCoordinateProjection_abs_repr_le
    ((F.associatedGradedBasis b ω hF).baseChange ℝ) {i | ω i = k}
    (S (coefficients p α)) i).trans
  exact (linearMap_abs_repr_le eQ _ S
    (div_nonneg hM (monomialScale_pos T hT α).le) hS
    (coefficients p α) (hp α) i).trans_eq (by ring)

theorem homogeneousQuotientGradedPolynomial_coefficientGrid [Fintype κ] [Fintype ι]
    (eQ : Basis κ ℝ Q) (k : ℕ)
    (S : Q →ₗ[ℝ] (ℝ ⊗[ℚ] F.AssociatedGraded))
    (p : VectorPolynomial σ ℚ Q) (qS qP : ℕ)
    (hS : ∀ j, (fun i => ((F.associatedGradedBasis b ω hF).baseChange ℝ).repr
      (S (eQ j)) i) ∈ realDenominatorGrid qS)
    (hp : ∀ α, (fun j => eQ.repr (coefficients p α) j) ∈ realDenominatorGrid qP) :
    CoefficientGrid ((F.associatedGradedBasis b ω hF).baseChange ℝ) (qS * qP)
      (F.homogeneousQuotientGradedPolynomial b ω hF k S p) := by
  intro α
  rw [F.homogeneousQuotientGradedPolynomial_coefficient]
  apply basisCoordinateProjection_real_grid _ {i | ω i = k}
  have h := linear_lift_grid_of_coefficients
    ((((F.associatedGradedBasis b ω hF).baseChange ℝ).equivFun.toLinearMap).comp S)
    eQ (fun j => eQ.repr (coefficients p α) j) qP qS (hp α) hS
  simpa only [Basis.sum_repr, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Basis.equivFun_apply] using h

theorem homogeneousQuotientGradedPolynomial_rational_coefficientGrid
    {Q₀ : Type*} [AddCommGroup Q₀] [Module ℚ Q₀]
    [Fintype κ] [DecidableEq κ] [Fintype ι]
    (eQ : Basis κ ℚ Q₀) (k : ℕ) (S : Q₀ →ₗ[ℚ] F.AssociatedGraded)
    (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] Q₀)) (qP : ℕ)
    (hp : ∀ α, (eQ.baseChange ℝ).equivFun (coefficients p α) ∈ realDenominatorGrid qP) :
    CoefficientGrid ((F.associatedGradedBasis b ω hF).baseChange ℝ)
      (matrixDenominator (LinearMap.toMatrix eQ (F.associatedGradedBasis b ω hF) S) * qP)
      (F.homogeneousQuotientGradedPolynomial b ω hF k (S.baseChange ℝ) p) := by
  intro α
  rw [F.homogeneousQuotientGradedPolynomial_coefficient]
  exact basisCoordinateProjection_real_grid _ {i | ω i = k} _ _
    (realified_linear_coordinate_grid eQ (F.associatedGradedBasis b ω hF) S qP
      (coefficients p α) (hp α))

theorem homogeneousQuotientGradedPolynomial_rational_coefficientGrid_of_columns
    {Q₀ : Type*} [AddCommGroup Q₀] [Module ℚ Q₀]
    [Fintype κ] [Fintype ι]
    (eQ : Basis κ ℚ Q₀) (k : ℕ) (S : Q₀ →ₗ[ℚ] F.AssociatedGraded)
    (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] Q₀)) (qS qP : ℕ)
    (hS : ∀ j, (fun i => (F.associatedGradedBasis b ω hF).repr (S (eQ j)) i) ∈
      denominatorGrid qS)
    (hp : ∀ α, (eQ.baseChange ℝ).equivFun (coefficients p α) ∈ realDenominatorGrid qP) :
    CoefficientGrid ((F.associatedGradedBasis b ω hF).baseChange ℝ) (qS * qP)
      (F.homogeneousQuotientGradedPolynomial b ω hF k (S.baseChange ℝ) p) := by
  apply F.homogeneousQuotientGradedPolynomial_coefficientGrid b ω hF
    (eQ.baseChange ℝ) k (S.baseChange ℝ) p qS qP _ hp
  intro j
  simp only [scalarExtension_basis_coordinates]
  exact (real_cast_mem_denominatorGrid_iff qS _).mpr (hS j)

theorem homogeneousQuotientGradedPolynomial_rational_coefficientBound
    {Q₀ : Type*} [AddCommGroup Q₀] [Module ℚ Q₀]
    [Fintype κ] [DecidableEq κ] [Fintype ι]
    (eQ : Basis κ ℚ Q₀) (k : ℕ) (S : Q₀ →ₗ[ℚ] F.AssociatedGraded)
    (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] Q₀))
    (T : σ → ℝ) (hT : ∀ j, 0 < T j) {M : ℝ} (hM : 0 ≤ M) {H : ℕ}
    (hS : ∀ i j, RationalHeightLE
      (LinearMap.toMatrix eQ (F.associatedGradedBasis b ω hF) S i j) H)
    (hp : ∀ α j, |(eQ.baseChange ℝ).repr (coefficients p α) j| ≤
      M / monomialScale T α) :
    CoefficientBound ((F.associatedGradedBasis b ω hF).baseChange ℝ) T
      ((Fintype.card κ : ℝ) * H * M)
      (F.homogeneousQuotientGradedPolynomial b ω hF k (S.baseChange ℝ) p) := by
  apply F.homogeneousQuotientGradedPolynomial_coefficientBound b ω hF
    (eQ.baseChange ℝ) k (S.baseChange ℝ) p T hT hM _ hp
  intro i j
  simpa only [scalarExtension_basis_coordinates, LinearMap.toMatrix_apply] using
    (hS i j).abs_real_le

end NilpotentLieFiltration
end Erdos3

end

section

namespace Erdos3

open Module VectorPolynomial
open scoped TensorProduct

namespace VectorPolynomial

theorem coefficient_coordinateGrid_of_scalar
    {σ η Q : Type*} [AddCommGroup Q] [Module ℚ Q] [Module ℝ Q]
    (eQ : Basis η ℝ Q) (p : VectorPolynomial σ ℚ Q) (q : ℕ)
    (hp : ∀ j, realPolynomialCoefficientGrid q
      (coordinate (eQ.coord j).toAddMonoidHom p)) :
    ∀ α, (fun j => eQ.repr (coefficients p α) j) ∈ realDenominatorGrid q := by
  classical
  choose a ha using hp
  intro α
  refine ⟨fun j => a j α, ?_⟩
  funext j
  simpa only [coeff_coordinate, LinearMap.toAddMonoidHom_coe, Basis.coord_apply,
    Pi.smul_apply, smul_eq_mul] using
    congrFun (ha j) α

end VectorPolynomial

namespace NilpotentLieFiltration

variable {σ ι η L Q : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    [AddCommGroup Q] [Module ℚ Q] [Module ℝ Q] [IsScalarTower ℚ ℝ Q]
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem homogeneousQuotientSymbolLift_coordinateBound [Fintype η]
    (eQ : Basis η ℝ Q) (w : σ → ℕ) (k : ℕ)
    (S : Q →ₗ[ℝ] (ℝ ⊗[ℚ] F.AssociatedGraded)) (p : VectorPolynomial σ ℚ Q)
    {M B : ℝ} (hM : 0 ≤ M)
    (hS : ∀ i j, |((F.associatedGradedBasis b ω hF).baseChange ℝ).repr
      (S (eQ j)) i| ≤ B)
    (hp : ∀ α j, |eQ.repr (coefficients p α) j| ≤ M)
    (z : SymbolBasisIndex w ω) :
    |((F.polynomialSymbolBasis b ω hF w).baseChange ℝ).repr
      (F.homogeneousQuotientSymbolLift b ω hF w k S p) z| ≤
      (Fintype.card η : ℝ) * B * M := by
  have h := linearMap_abs_repr_le eQ
    ((F.associatedGradedBasis b ω hF).baseChange ℝ) S hM hS
    (coefficients p z.val.1) (hp z.val.1) z.val.2
  rw [F.homogeneousQuotientSymbolLift_coordinate]
  split_ifs
  · exact h
  · simpa only [abs_zero] using (abs_nonneg _).trans h

theorem homogeneousQuotientSymbolLift_coordinateGrid [Fintype η] [Fintype ι]
    (eQ : Basis η ℝ Q) (w : σ → ℕ) (k : ℕ)
    (S : Q →ₗ[ℝ] (ℝ ⊗[ℚ] F.AssociatedGraded)) (p : VectorPolynomial σ ℚ Q)
    (qS qP : ℕ)
    (hS : ∀ j, (fun i => ((F.associatedGradedBasis b ω hF).baseChange ℝ).repr
      (S (eQ j)) i) ∈ realDenominatorGrid qS)
    (hp : ∀ α, (fun j => eQ.repr (coefficients p α) j) ∈ realDenominatorGrid qP) :
    (fun z => ((F.polynomialSymbolBasis b ω hF w).baseChange ℝ).repr
      (F.homogeneousQuotientSymbolLift b ω hF w k S p) z) ∈
      realDenominatorGrid (qS * qP) := by
  classical
  have hg := F.homogeneousQuotientGradedPolynomial_coefficientGrid
    b ω hF eQ k S p qS qP hS hp
  choose a ha using hg
  refine ⟨fun z => a z.val.1 z.val.2, ?_⟩
  funext z
  change (a z.val.1 z.val.2 : ℝ) = (qS * qP : ℕ) *
    ((F.polynomialSymbolBasis b ω hF w).baseChange ℝ).repr
      (F.homogeneousQuotientSymbolLift b ω hF w k S p) z
  rw [homogeneousQuotientSymbolLift, F.realSymbolOfGradedPolynomial_coordinate]
  exact congrFun (ha z.val.1) z.val.2

theorem homogeneousQuotientSymbolLift_coordinateGrid_of_scalar [Fintype η] [Fintype ι]
    (eQ : Basis η ℝ Q) (w : σ → ℕ) (k : ℕ)
    (S : Q →ₗ[ℝ] (ℝ ⊗[ℚ] F.AssociatedGraded)) (p : VectorPolynomial σ ℚ Q)
    (qS qP : ℕ)
    (hS : ∀ j, (fun i => ((F.associatedGradedBasis b ω hF).baseChange ℝ).repr
      (S (eQ j)) i) ∈ realDenominatorGrid qS)
    (hp : ∀ j, realPolynomialCoefficientGrid qP
      (coordinate (eQ.coord j).toAddMonoidHom p)) :
    (fun z => ((F.polynomialSymbolBasis b ω hF w).baseChange ℝ).repr
      (F.homogeneousQuotientSymbolLift b ω hF w k S p) z) ∈
      realDenominatorGrid (qS * qP) :=
  F.homogeneousQuotientSymbolLift_coordinateGrid b ω hF eQ w k S p qS qP hS
    (coefficient_coordinateGrid_of_scalar eQ p qP hp)

end NilpotentLieFiltration
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RealSymbolGradeQuotientSplitting
noncomputable section
namespace OAI

section

namespace Erdos3

open Module VectorPolynomial
open scoped TensorProduct

theorem realifyFunctional_eq_sum_basis {V ι : Type*} [AddCommGroup V] [Module ℚ V]
    [Fintype ι] (b : Basis ι ℚ V) (θ : V →ₗ[ℚ] ℚ) (x : ℝ ⊗[ℚ] V) :
    realifyFunctional θ x = ∑ i, (b.baseChange ℝ).repr x i * (θ (b i) : ℝ) := by
  classical
  calc
    realifyFunctional θ x = realifyFunctional θ
        (∑ i, (b.baseChange ℝ).repr x i • (b.baseChange ℝ) i) :=
      congrArg (realifyFunctional θ) ((b.baseChange ℝ).sum_repr x).symm
    _ = _ := by
      simp only [map_sum, map_smul, Basis.baseChange_apply, realifyFunctional_tmul,
        one_mul, smul_eq_mul]

namespace NilpotentLieFiltration

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (w : σ → ℕ)

noncomputable def scalarSymbolPolynomial (θ : F.AssociatedGraded →ₗ[ℚ] ℚ)
    (g : F.RealPolynomialSymbolGroup w) : MvPolynomial σ ℝ :=
  coordinate (realifyFunctional θ).toAddMonoidHom
    (F.realGradedSymbolPolynomial b ω hF w g.coord)

@[simp] theorem coeff_scalarSymbolPolynomial (θ : F.AssociatedGraded →ₗ[ℚ] ℚ)
    (g : F.RealPolynomialSymbolGroup w) (α : σ →₀ ℕ) :
    (F.scalarSymbolPolynomial b ω hF w θ g).coeff α =
      realifyFunctional θ
        (coefficients (F.realGradedSymbolPolynomial b ω hF w g.coord) α) := by
  simp only [scalarSymbolPolynomial, coeff_coordinate, LinearMap.toAddMonoidHom_coe]

theorem realGradedSymbolPolynomial_slow_coordinates (T : σ → ℝ)
    (hT : ∀ i, 0 < T i) {M : ℝ} (hM : 0 ≤ M)
    (g : F.RealPolynomialSymbolGroup w) (hg : F.SymbolSlowBound b ω hF w T M g)
    (α : σ →₀ ℕ) (i : ι) :
    |((F.associatedGradedBasis b ω hF).baseChange ℝ).repr
      (coefficients (F.realGradedSymbolPolynomial b ω hF w g.coord) α) i| ≤
      M / monomialScale T α := by
  by_cases h : Finsupp.weight w α = ω i
  · have hc := F.realGradedSymbolPolynomial_coordinate b ω hF w g.coord ⟨(α, i), h⟩
    exact (congrArg abs hc).le.trans (hg ⟨(α, i), h⟩)
  · rw [F.realGradedSymbolPolynomial_coordinate_of_ne b ω hF w g.coord α i h, abs_zero]
    exact div_nonneg hM (monomialScale_pos T hT α).le

theorem scalarSymbolPolynomial_slow_coefficients [Fintype ι]
    (θ : F.AssociatedGraded →ₗ[ℚ] ℚ) (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    {M H : ℝ} (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hθ : ∀ i, |(θ (F.associatedGradedBasis b ω hF i) : ℝ)| ≤ H)
    (g : F.RealPolynomialSymbolGroup w) (hg : F.SymbolSlowBound b ω hF w T M g)
    (α : σ →₀ ℕ) :
    |(F.scalarSymbolPolynomial b ω hF w θ g).coeff α| ≤
      (Fintype.card ι : ℝ) * H * M / monomialScale T α := by
  classical
  rw [F.coeff_scalarSymbolPolynomial, realifyFunctional_eq_sum_basis (F.associatedGradedBasis b ω hF)]
  calc
    _ ≤ ∑ i, |((F.associatedGradedBasis b ω hF).baseChange ℝ).repr
        (coefficients (F.realGradedSymbolPolynomial b ω hF w g.coord) α) i *
          (θ (F.associatedGradedBasis b ω hF i) : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, (M / monomialScale T α) * H := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hθ i) (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_right
          (F.realGradedSymbolPolynomial_slow_coordinates b ω hF w T hT hM g hg α i) hH)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem realGradedSymbolPolynomial_rational_coordinates [Fintype ι] (m : ℕ)
    (g : F.RealPolynomialSymbolGroup w) (hg : F.SymbolRationalGrid b ω hF w m g)
    (α : σ →₀ ℕ) :
    ((F.associatedGradedBasis b ω hF).baseChange ℝ).equivFun
      (coefficients (F.realGradedSymbolPolynomial b ω hF w g.coord) α)
        ∈ realDenominatorGrid m := by
  classical
  obtain ⟨a, ha⟩ := hg
  refine ⟨fun i => if h : Finsupp.weight w α = ω i then a ⟨(α, i), h⟩ else 0, ?_⟩
  funext i
  change ((if h : Finsupp.weight w α = ω i then a ⟨(α, i), h⟩ else 0 : ℤ) : ℝ) =
    (m : ℝ) * ((F.associatedGradedBasis b ω hF).baseChange ℝ).repr
      (coefficients (F.realGradedSymbolPolynomial b ω hF w g.coord) α) i
  by_cases h : Finsupp.weight w α = ω i
  · rw [dite_eq_left h, F.realGradedSymbolPolynomial_coordinate b ω hF w g.coord ⟨(α, i), h⟩]
    exact congrFun ha ⟨(α, i), h⟩
  · rw [dite_eq_right h, Int.cast_zero,
      F.realGradedSymbolPolynomial_coordinate_of_ne b ω hF w g.coord α i h, mul_zero]

theorem scalarSymbolPolynomial_rational_coefficients [Fintype ι]
    (θ : F.AssociatedGraded →ₗ[ℚ] ℚ) (m : ℕ)
    (g : F.RealPolynomialSymbolGroup w) (hg : F.SymbolRationalGrid b ω hF w m g) :
    realPolynomialCoefficientGrid
      (matrixDenominator (fun (_ : Unit) i => θ (F.associatedGradedBasis b ω hF i)) * m)
      (F.scalarSymbolPolynomial b ω hF w θ g) := by
  classical
  have h : ∀ α, ∃ z : ℤ,
      ((matrixDenominator (fun (_ : Unit) i => θ (F.associatedGradedBasis b ω hF i)) * m : ℕ) : ℝ) *
        (F.scalarSymbolPolynomial b ω hF w θ g).coeff α = (z : ℝ) := by
    intro α
    rw [F.coeff_scalarSymbolPolynomial]
    exact realifyFunctional_denominator_grid (F.associatedGradedBasis b ω hF) θ m _
      (F.realGradedSymbolPolynomial_rational_coordinates b ω hF w m g hg α)
  choose z hz using h
  exact ⟨z, funext (fun α => (hz α).symm)⟩

theorem scalarSymbolPolynomial_slow_coefficients_of_height [Fintype ι]
    (θ : F.AssociatedGraded →ₗ[ℚ] ℚ) (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    {M : ℝ} (hM : 0 ≤ M) {H : ℕ}
    (hθ : ∀ i, RationalHeightLE (θ (F.associatedGradedBasis b ω hF i)) H)
    (g : F.RealPolynomialSymbolGroup w) (hg : F.SymbolSlowBound b ω hF w T M g)
    (α : σ →₀ ℕ) :
    |(F.scalarSymbolPolynomial b ω hF w θ g).coeff α| ≤
      (Fintype.card ι : ℝ) * H * M / monomialScale T α :=
  F.scalarSymbolPolynomial_slow_coefficients b ω hF w θ T hT hM (Nat.cast_nonneg H)
    (fun i => (hθ i).abs_real_le) g hg α

theorem scalarSymbolPolynomial_exists_coefficient_grid [Fintype ι]
    (θ : F.AssociatedGraded →ₗ[ℚ] ℚ) {H : ℕ}
    (hθ : ∀ i, RationalHeightLE (θ (F.associatedGradedBasis b ω hF i)) H)
    (m : ℕ) (hm : 0 < m) (g : F.RealPolynomialSymbolGroup w)
    (hg : F.SymbolRationalGrid b ω hF w m g) :
    ∃ q : ℕ, 0 < q ∧ q ≤ H ^ Fintype.card ι * m ∧
      realPolynomialCoefficientGrid q (F.scalarSymbolPolynomial b ω hF w θ g) := by
  refine ⟨_, Nat.mul_pos (scalarFunctionalDenominator_pos (F.associatedGradedBasis b ω hF) θ) hm,
    Nat.mul_le_mul_right m (scalarFunctionalDenominator_le (F.associatedGradedBasis b ω hF) θ hθ), ?_⟩
  exact F.scalarSymbolPolynomial_rational_coefficients b ω hF w θ m g hg

end NilpotentLieFiltration

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})) (w : σ → ℕ)

theorem scalarSymbolPolynomial_mul (θ : F.AssociatedGraded →ₗ[ℚ] ℚ)
    (hθ : ∀ x y : F.AssociatedGraded, θ ⁅x, y⁆ = 0) (hs : 1 ≤ s)
    (x y : F.RealPolynomialSymbolGroup w) :
    F.scalarSymbolPolynomial b ω hF w θ (x * y) =
      F.scalarSymbolPolynomial b ω hF w θ x + F.scalarSymbolPolynomial b ω hF w θ y := by
  apply MvPolynomial.funext
  intro u
  simp only [scalarSymbolPolynomial, MvPolynomial.eval_add, ← coordinate_eval₂,
    NilpotentLieBCHGroup.coord_mul, map_lieBCH]
  have he := map_lieBCH (eval₂Lie (R := ℚ) (S := ℝ) u) s
    (F.realGradedSymbolPolynomial b ω hF w x.coord)
    (F.realGradedSymbolPolynomial b ω hF w y.coord)
  rw [eval₂Lie_apply] at he
  rw [he]
  exact realifyFunctional_lieBCH θ hθ hs _ _

theorem scalarSymbolPolynomial_eq_zero_of_fast
    (θ : F.AssociatedGraded →ₗ[ℚ] ℚ) (W : LieSubalgebra ℚ F.AssociatedGraded)
    (hθ : ∀ x ∈ W, θ x = 0) (P : F.RealPolynomialSymbolGroup w)
    (hP : P.coord ∈ realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF w W)) :
    F.scalarSymbolPolynomial b ω hF w θ P = 0 := by
  have hle : W.toSubmodule ≤ LinearMap.ker θ := hθ
  ext α
  rw [F.coeff_scalarSymbolPolynomial, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  apply (mem_realified_frequency_kernel_iff θ _).mp
  apply Submodule.baseChange_mono ℝ hle
  exact (F.mem_real_symbolPointwiseSubalgebra_iff_coefficients b ω hF w W P.coord).mp hP α

theorem scalarSymbolPolynomial_approximation_of_factorization [Fintype ι]
    (θ : F.AssociatedGraded →ₗ[ℚ] ℚ)
    (hθlie : ∀ x y : F.AssociatedGraded, θ ⁅x, y⁆ = 0) (hs : 1 ≤ s)
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) (R M : ℝ) (hM : 0 ≤ M)
    {H m : ℕ} (hm : 0 < m)
    (hθH : ∀ i, RationalHeightLE (θ (F.associatedGradedBasis b ω hF i)) H)
    (hden : ((H ^ Fintype.card ι * m : ℕ) : ℝ) ≤ R)
    (hslow : (Fintype.card ι : ℝ) * H * M ≤ R)
    (E P Q X : F.RealPolynomialSymbolGroup w) (hprod : E * P * Q = X)
    (hE : F.SymbolSlowBound b ω hF w T M E)
    (hQ : F.SymbolRationalGrid b ω hF w m Q)
    (W : LieSubalgebra ℚ F.AssociatedGraded) (hθW : ∀ x ∈ W, θ x = 0)
    (hP : P.coord ∈ realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF w W)) :
    PolynomialRationalApproximation T R (F.scalarSymbolPolynomial b ω hF w θ X) := by
  have hsplit : F.scalarSymbolPolynomial b ω hF w θ X =
      F.scalarSymbolPolynomial b ω hF w θ E + F.scalarSymbolPolynomial b ω hF w θ Q := by
    rw [← hprod, F.scalarSymbolPolynomial_mul b ω hF w θ hθlie hs,
      F.scalarSymbolPolynomial_mul b ω hF w θ hθlie hs,
      F.scalarSymbolPolynomial_eq_zero_of_fast b ω hF w θ W hθW P hP, add_zero]
  obtain ⟨q, hq, hqbound, hgrid⟩ :=
    F.scalarSymbolPolynomial_exists_coefficient_grid b ω hF w θ hθH m hm Q hQ
  obtain ⟨Z, hZ⟩ := (realPolynomialCoefficientGrid_iff q _).mp hgrid
  refine ⟨q, hq, (Nat.cast_le.mpr hqbound).trans hden, Z, ?_⟩
  intro α
  have hz := congrArg (fun polynomial => polynomial.coeff α) hZ
  simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul] at hz
  change ((Z.coeff α : ℤ) : ℝ) = (q : ℝ) * (F.scalarSymbolPolynomial b ω hF w θ Q).coeff α at hz
  rw [hsplit, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hz,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hq.ne'), add_sub_cancel_right]
  exact (F.scalarSymbolPolynomial_slow_coefficients_of_height b ω hF w θ T hT hM
    hθH E hE α).trans (div_le_div_of_nonneg_right hslow (monomialScale_pos T hT α).le)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

open Module
open scoped TensorProduct

theorem real_quotient_section_residual
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    (U : Submodule ℚ V) (S : (V ⧸ U) →ₗ[ℚ] V)
    (hS : ∀ y, U.mkQ (S y) = y)
    (x : ℝ ⊗[ℚ] V) (a c : ℝ ⊗[ℚ] (V ⧸ U))
    (hquot : U.mkQ.baseChange ℝ x = a + c) :
    x - S.baseChange ℝ a - S.baseChange ℝ c ∈ U.baseChange ℝ := by
  have hcomp : U.mkQ.comp S = LinearMap.id := LinearMap.ext hS
  have hSr (y : ℝ ⊗[ℚ] (V ⧸ U)) :
      U.mkQ.baseChange ℝ (S.baseChange ℝ y) = y := by
    have h := congrArg (fun f => LinearMap.baseChange ℝ f) hcomp
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_id] at h
    exact LinearMap.congr_fun h y
  have hker : U.baseChange ℝ = LinearMap.ker (U.mkQ.baseChange ℝ) := by
    simpa only [Submodule.ker_mkQ] using real_baseChange_ker U.mkQ
  rw [hker]
  change U.mkQ.baseChange ℝ (x - S.baseChange ℝ a - S.baseChange ℝ c) = 0
  rw [map_sub, map_sub, hSr, hSr, hquot]
  abel

theorem real_graded_quotient_section_residual
    {V ι : Type*} [AddCommGroup V] [Module ℚ V]
    (b : Basis ι ℚ V) (ω : ι → ℕ) (U : Submodule ℚ V)
    (hU : BasisGradedSubmodule b ω U)
    (S : (V ⧸ U) →ₗ[ℚ] V) (hS : ∀ y, U.mkQ (S y) = y)
    (k : ℕ) (x : ℝ ⊗[ℚ] V) (a c : ℝ ⊗[ℚ] (V ⧸ U))
    (hx : basisGradeProjection (b.baseChange ℝ) ω k x = x)
    (hquot : U.mkQ.baseChange ℝ x = a + c) :
    x - basisGradeProjection (b.baseChange ℝ) ω k (S.baseChange ℝ a) -
      basisGradeProjection (b.baseChange ℝ) ω k (S.baseChange ℝ c) ∈ U.baseChange ℝ := by
  have h := hU.baseChange b ω U k _ (real_quotient_section_residual U S hS x a c hquot)
  simpa only [map_sub, hx] using h

namespace NilpotentLieFiltration

open VectorPolynomial

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})) (w : σ → ℕ)

theorem realSymbolGradeEvaluation_quotientLift
    {Q : Type*} [AddCommGroup Q] [Module ℚ Q] [Module ℝ Q] [IsScalarTower ℚ ℝ Q]
    (k : ℕ) (S : Q →ₗ[ℝ] (ℝ ⊗[ℚ] F.AssociatedGraded))
    (p : VectorPolynomial σ ℚ Q)
    (hp : ∀ α, Finsupp.weight w α ≠ k → coefficients p α = 0) (t : σ → ℝ) :
    F.realSymbolGradeEvaluation b ω hF w k t
      (F.homogeneousQuotientSymbolLift b ω hF w k S p) =
        basisGradeProjection ((F.associatedGradedBasis b ω hF).baseChange ℝ) ω k
          (S (eval₂ t p)) := by
  rw [F.realSymbolGradeEvaluation_apply, F.homogeneousQuotientSymbolLift_pure]
  exact F.homogeneousQuotientSymbolLift_eval b ω hF w k S p hp t

theorem restricted_symbol_grade_terminal
    (U : Submodule ℚ F.AssociatedGraded)
    (hU : BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω U)
    (x : F.RealPolynomialSymbol w) (t : σ → ℝ) :
    eval₂ t (F.realGradedSymbolPolynomial b ω hF w x) ∈ U.baseChange ℝ ↔
      ∀ j ≤ s, F.realSymbolGradeEvaluation b ω hF w j t x ∈ U.baseChange ℝ := by
  constructor
  · intro hx j _
    rw [F.realSymbolGradeEvaluation_eq_projection]
    exact hU.baseChange (F.associatedGradedBasis b ω hF) ω U j _ hx
  · intro hx
    let y := eval₂ t (F.realGradedSymbolPolynomial b ω hF w x)
    have hfull : basisBelowProjection ((F.associatedGradedBasis b ω hF).baseChange ℝ)
        ω (s + 1) y = y := by
      apply ((F.associatedGradedBasis b ω hF).baseChange ℝ).repr.injective
      ext i
      rw [basisBelowProjection_repr, ite_eq_left (Nat.lt_succ_of_le
        (F.adaptedBasis_weight_le_step b ω hF i))]
    change y ∈ U.baseChange ℝ
    rw [← hfull, basisBelowProjection_eq_sum_grades]
    apply Submodule.sum_mem
    intro j hj
    have h := hx j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    rwa [F.realSymbolGradeEvaluation_eq_projection] at h

theorem restricted_symbol_grade_matching
    (U : Submodule ℚ F.AssociatedGraded)
    (hU : BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω U)
    (S : (F.AssociatedGraded ⧸ U) →ₗ[ℚ] F.AssociatedGraded)
    (hS : ∀ y, U.mkQ (S y) = y)
    (k : ℕ) (Z E R : F.RealPolynomialSymbolGroup w)
    (K₀ K : Set (σ → ℝ)) (hK : K ⊆ K₀)
    (pS pR : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ U)))
    (hpS : ∀ α, Finsupp.weight w α ≠ k → coefficients pS α = 0)
    (hpR : ∀ α, Finsupp.weight w α ≠ k → coefficients pR α = 0)
    (hlower : ∀ t ∈ K₀, ∀ j < k,
      F.realSymbolGradeEvaluation b ω hF w j t (E⁻¹ * Z * R⁻¹).coord ∈ U.baseChange ℝ)
    (hquot : ∀ t ∈ K,
      U.mkQ.baseChange ℝ
        (F.realSymbolGradeEvaluation b ω hF w k t (E⁻¹ * Z * R⁻¹).coord) =
          eval₂ t pS + eval₂ t pR) :
    ∃ A D : F.RealPolynomialSymbolGroup w,
      A.coord = F.homogeneousQuotientSymbolLift b ω hF w k (S.baseChange ℝ) pS ∧
      D.coord = F.homogeneousQuotientSymbolLift b ω hF w k (S.baseChange ℝ) pR ∧
      A.coord ∈ (F.polynomialSymbolFiltration w).realification.layer k ∧
      D.coord ∈ (F.polynomialSymbolFiltration w).realification.layer k ∧
      (E * A) * ((E * A)⁻¹ * Z * (D * R)⁻¹) * (D * R) = Z ∧
      (∀ t, ∀ j < k,
        F.realSymbolGradeEvaluation b ω hF w j t ((E * A)⁻¹ * Z * (D * R)⁻¹).coord =
          F.realSymbolGradeEvaluation b ω hF w j t (E⁻¹ * Z * R⁻¹).coord) ∧
      ∀ t ∈ K, ∀ j ≤ k,
        F.realSymbolGradeEvaluation b ω hF w j t ((E * A)⁻¹ * Z * (D * R)⁻¹).coord ∈
          U.baseChange ℝ := by
  let A : F.RealPolynomialSymbolGroup w :=
    ⟨F.homogeneousQuotientSymbolLift b ω hF w k (S.baseChange ℝ) pS⟩
  let D : F.RealPolynomialSymbolGroup w :=
    ⟨F.homogeneousQuotientSymbolLift b ω hF w k (S.baseChange ℝ) pR⟩
  have hlift (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ U))) :
      F.homogeneousQuotientSymbolLift b ω hF w k (S.baseChange ℝ) p ∈
        (F.polynomialSymbolFiltration w).realification.layer k := by
    rw [← F.homogeneousQuotientSymbolLift_pure b ω hF w k (S.baseChange ℝ) p]
    exact (F.polynomialSymbolFiltration w).realGradeProjection_mem_layer
      (F.polynomialSymbolBasis b ω hF w) (fun z => ω z.val.2)
      (F.polynomialSymbolFiltration_layer b ω hF w) k _
  have hA : A.coord ∈ (F.polynomialSymbolFiltration w).realification.layer k := hlift pS
  have hD : D.coord ∈ (F.polynomialSymbolFiltration w).realification.layer k := hlift pR
  have hmiddle : (E * A)⁻¹ * Z * (D * R)⁻¹ = A⁻¹ * (E⁻¹ * Z * R⁻¹) * D⁻¹ := by group
  have hbelow (t : σ → ℝ) (j : ℕ) (hj : j < k) :
      F.realSymbolGradeEvaluation b ω hF w j t ((E * A)⁻¹ * Z * (D * R)⁻¹).coord =
        F.realSymbolGradeEvaluation b ω hF w j t (E⁻¹ * Z * R⁻¹).coord := by
    rw [hmiddle]
    exact F.realSymbolGradeEvaluation_correction_below b ω hF w k t A
      (E⁻¹ * Z * R⁻¹) D hA hD j hj
  refine ⟨A, D, rfl, rfl, hA, hD, by group, hbelow, ?_⟩
  intro t ht j hj
  rcases lt_or_eq_of_le hj with hlt | heq
  · rw [hbelow t j hlt]
    exact hlower t (hK ht) j hlt
  · subst j
    rw [hmiddle, F.realSymbolGradeEvaluation_current_correction b ω hF w k t A
      (E⁻¹ * Z * R⁻¹) D hA hD]
    have hevalA : F.realSymbolGradeEvaluation b ω hF w k t A.coord =
        basisGradeProjection ((F.associatedGradedBasis b ω hF).baseChange ℝ) ω k
          (S.baseChange ℝ (eval₂ t pS)) := by
      dsimp only [A]
      apply F.realSymbolGradeEvaluation_quotientLift
      exact hpS
    have hevalD : F.realSymbolGradeEvaluation b ω hF w k t D.coord =
        basisGradeProjection ((F.associatedGradedBasis b ω hF).baseChange ℝ) ω k
          (S.baseChange ℝ (eval₂ t pR)) := by
      dsimp only [D]
      apply F.realSymbolGradeEvaluation_quotientLift
      exact hpR
    rw [hevalA, hevalD]
    exact real_graded_quotient_section_residual (F.associatedGradedBasis b ω hF) ω U hU S hS k
      _ (eval₂ t pS) (eval₂ t pR)
      (F.realSymbolGradeEvaluation_homogeneous b ω hF w k t _) (hquot t ht)

end NilpotentLieFiltration
end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})) (w : σ → ℕ)

noncomputable def realSymbolGradeQuotientPolynomial
    (U : Submodule ℚ F.AssociatedGraded) (k : ℕ) (x : F.RealPolynomialSymbol w) :
    VectorPolynomial σ ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ U)) :=
  VectorPolynomial.map ((U.mkQ.baseChange ℝ).restrictScalars ℚ)
    (F.realGradedSymbolPolynomial b ω hF w
      (basisGradeProjection ((F.polynomialSymbolBasis b ω hF w).baseChange ℝ)
        (fun z => ω z.val.2) k x))

theorem realSymbolGradeQuotientPolynomial_eval
    (U : Submodule ℚ F.AssociatedGraded) (k : ℕ)
    (x : F.RealPolynomialSymbol w) (t : σ → ℝ) :
    eval₂ t (F.realSymbolGradeQuotientPolynomial b ω hF w U k x) =
      U.mkQ.baseChange ℝ (F.realSymbolGradeEvaluation b ω hF w k t x) := by
  exact eval₂_map _ t _

theorem realSymbolGradeQuotientPolynomial_homogeneous
    (U : Submodule ℚ F.AssociatedGraded) (k : ℕ)
    (x : F.RealPolynomialSymbol w) (α : σ →₀ ℕ) (hα : Finsupp.weight w α ≠ k) :
    coefficients (F.realSymbolGradeQuotientPolynomial b ω hF w U k x) α = 0 := by
  rw [realSymbolGradeQuotientPolynomial, coefficients_map,
    F.realGradedSymbolPolynomial_gradeProjection_homogeneous b ω hF w k x α hα, map_zero]

theorem restricted_symbol_major_grade_step
    (U : Submodule ℚ F.AssociatedGraded)
    (hU : BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω U)
    (S : (F.AssociatedGraded ⧸ U) →ₗ[ℚ] F.AssociatedGraded)
    (hS : ∀ y, U.mkQ (S y) = y)
    (k : ℕ) (Z E R : F.RealPolynomialSymbolGroup w)
    (K₀ K : Set (σ → ℝ)) (hK : K ⊆ K₀)
    (hdilate : ∀ t ∈ K, ∀ r : ℚ, (fun i => (r : ℝ) ^ w i * t i) ∈ K)
    (pS pR : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ U)))
    (hlower : ∀ t ∈ K₀, ∀ j < k,
      F.realSymbolGradeEvaluation b ω hF w j t (E⁻¹ * Z * R⁻¹).coord ∈ U.baseChange ℝ)
    (hquot : ∀ t ∈ K,
      U.mkQ.baseChange ℝ
        (F.realSymbolGradeEvaluation b ω hF w k t (E⁻¹ * Z * R⁻¹).coord) =
          eval₂ t pS + eval₂ t pR) :
    ∃ A D : F.RealPolynomialSymbolGroup w,
      A.coord = F.homogeneousQuotientSymbolLift b ω hF w k (S.baseChange ℝ)
        (weightedHomogeneousPart w k pS) ∧
      D.coord = F.homogeneousQuotientSymbolLift b ω hF w k (S.baseChange ℝ)
        (weightedHomogeneousPart w k pR) ∧
      A.coord ∈ (F.polynomialSymbolFiltration w).realification.layer k ∧
      D.coord ∈ (F.polynomialSymbolFiltration w).realification.layer k ∧
      (E * A) * ((E * A)⁻¹ * Z * (D * R)⁻¹) * (D * R) = Z ∧
      (∀ t, ∀ j < k,
        F.realSymbolGradeEvaluation b ω hF w j t ((E * A)⁻¹ * Z * (D * R)⁻¹).coord =
          F.realSymbolGradeEvaluation b ω hF w j t (E⁻¹ * Z * R⁻¹).coord) ∧
      ∀ t ∈ K, ∀ j ≤ k,
        F.realSymbolGradeEvaluation b ω hF w j t ((E * A)⁻¹ * Z * (D * R)⁻¹).coord ∈
          U.baseChange ℝ := by
  apply F.restricted_symbol_grade_matching b ω hF w U hU S hS k Z E R K₀ K hK
    (weightedHomogeneousPart w k pS) (weightedHomogeneousPart w k pR)
    (weightedHomogeneousPart_homogeneous w k pS)
    (weightedHomogeneousPart_homogeneous w k pR) hlower
  intro t ht
  let p := F.realSymbolGradeQuotientPolynomial b ω hF w U k (E⁻¹ * Z * R⁻¹).coord
  have hp : ∀ α, Finsupp.weight w α ≠ k → coefficients p α = 0 :=
    F.realSymbolGradeQuotientPolynomial_homogeneous b ω hF w U k _
  have heq : ∀ x ∈ K, eval₂ x p = eval₂ x pS + eval₂ x pR := by
    intro x hx
    rw [realSymbolGradeQuotientPolynomial_eval]
    exact hquot x hx
  have h := eval₂_weightedHomogeneousPart_decomposition_on w p pS pR K hdilate k hp heq t ht
  rw [F.realSymbolGradeQuotientPolynomial_eval] at h
  exact h

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (w : σ → ℕ)

theorem realGradedSymbolPolynomial_gradeProjection_eq_weightedHomogeneousPart
    (k : ℕ) (x : F.RealPolynomialSymbol w) :
    F.realGradedSymbolPolynomial b ω hF w
      (basisGradeProjection ((F.polynomialSymbolBasis b ω hF w).baseChange ℝ)
        (fun z => ω z.val.2) k x) =
      weightedHomogeneousPart w k (F.realGradedSymbolPolynomial b ω hF w x) := by
  apply coefficients.injective
  ext α
  rw [F.realGradedSymbolPolynomial_gradeProjection_coefficient,
    coefficients_weightedHomogeneousPart]
  apply ((F.associatedGradedBasis b ω hF).baseChange ℝ).repr.injective
  ext i
  rw [basisGradeProjection_repr]
  by_cases hi : ω i = k
  · rw [ite_eq_left hi]
    by_cases hα : Finsupp.weight w α = k
    · rw [ite_eq_left hα]
    · rw [ite_eq_right hα, map_zero, Finsupp.zero_apply]
      exact F.realGradedSymbolPolynomial_coordinate_of_ne b ω hF w x α i
        (by simpa only [hi] using hα)
  · rw [ite_eq_right hi]
    by_cases hα : Finsupp.weight w α = k
    · rw [ite_eq_left hα]
      exact (F.realGradedSymbolPolynomial_coordinate_of_ne b ω hF w x α i
        (fun h => hi (h.symm.trans hα))).symm
    · rw [ite_eq_right hα, map_zero, Finsupp.zero_apply]

theorem realGradedSymbolPolynomial_quotient_eq_zero_of_fast
    (W : LieSubalgebra ℚ F.AssociatedGraded) (x : F.RealPolynomialSymbol w)
    (hx : x ∈ realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF w W)) :
    VectorPolynomial.map ((W.toSubmodule.mkQ.baseChange ℝ).restrictScalars ℚ)
      (F.realGradedSymbolPolynomial b ω hF w x) = 0 := by
  have hker : W.toSubmodule.baseChange ℝ =
      LinearMap.ker (W.toSubmodule.mkQ.baseChange ℝ) := by
    simpa only [Submodule.ker_mkQ] using real_baseChange_ker W.toSubmodule.mkQ
  apply coefficients.injective
  ext α
  rw [coefficients_map, map_zero, Finsupp.zero_apply]
  have hm := (F.mem_real_symbolPointwiseSubalgebra_iff_coefficients b ω hF w W x).mp hx α
  change coefficients (F.realGradedSymbolPolynomial b ω hF w x) α ∈
    W.toSubmodule.baseChange ℝ at hm
  rw [hker] at hm
  exact hm

theorem realSymbolGradeQuotientPolynomial_normalized_splitting
    (W : LieSubalgebra ℚ F.AssociatedGraded) (k : ℕ)
    (E P R E₀ R₀ : F.RealPolynomialSymbolGroup w)
    (hP : P.coord ∈ realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF w W))
    (hE : F.realSymbolGradeQuotientHom w k E₀ = F.realSymbolGradeQuotientHom w k E)
    (hR : F.realSymbolGradeQuotientHom w k R = F.realSymbolGradeQuotientHom w k R₀) :
    F.realSymbolGradeQuotientPolynomial b ω hF w W.toSubmodule k
      (E₀⁻¹ * (E * P * R) * R₀⁻¹).coord =
        F.realSymbolGradeQuotientPolynomial b ω hF w W.toSubmodule k (E₀⁻¹ * E).coord +
        F.realSymbolGradeQuotientPolynomial b ω hF w W.toSubmodule k (R * R₀⁻¹).coord := by
  have hz : F.realSymbolGradeQuotientPolynomial b ω hF w W.toSubmodule k P.coord = 0 := by
    rw [realSymbolGradeQuotientPolynomial,
      F.realGradedSymbolPolynomial_gradeProjection_eq_weightedHomogeneousPart,
      map_weightedHomogeneousPart,
      F.realGradedSymbolPolynomial_quotient_eq_zero_of_fast b ω hF w W P.coord hP,
      map_zero]
  have hproj := (F.polynomialSymbolFiltration w).realGradeProjection_normalized_splitting
    (F.polynomialSymbolBasis b ω hF w) (fun z => ω z.val.2)
    (F.polynomialSymbolFiltration_layer b ω hF w) k E P R E₀ R₀ hE hR
  have he := congrArg (fun x => VectorPolynomial.map
      ((W.toSubmodule.mkQ.baseChange ℝ).restrictScalars ℚ)
      (F.realGradedSymbolPolynomial b ω hF w x)) hproj
  simp only [map_add] at he
  change F.realSymbolGradeQuotientPolynomial b ω hF w W.toSubmodule k
      (E₀⁻¹ * (E * P * R) * R₀⁻¹).coord =
        F.realSymbolGradeQuotientPolynomial b ω hF w W.toSubmodule k (E₀⁻¹ * E).coord +
        F.realSymbolGradeQuotientPolynomial b ω hF w W.toSubmodule k P.coord +
        F.realSymbolGradeQuotientPolynomial b ω hF w W.toSubmodule k (R * R₀⁻¹).coord at he
  simpa only [hz, add_zero] using he

theorem realSymbolGradeQuotientPolynomial_coordinate_normalized_splitting
    (W : LieSubalgebra ℚ F.AssociatedGraded)
    (θ : (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ W.toSubmodule)) →ₗ[ℝ] ℝ) (k : ℕ)
    (E P R E₀ R₀ : F.RealPolynomialSymbolGroup w)
    (hP : P.coord ∈ realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF w W))
    (hE : F.realSymbolGradeQuotientHom w k E₀ = F.realSymbolGradeQuotientHom w k E)
    (hR : F.realSymbolGradeQuotientHom w k R = F.realSymbolGradeQuotientHom w k R₀) :
    coordinate θ.toAddMonoidHom
      (F.realSymbolGradeQuotientPolynomial b ω hF w W.toSubmodule k
        (E₀⁻¹ * (E * P * R) * R₀⁻¹).coord) =
      coordinate θ.toAddMonoidHom
        (F.realSymbolGradeQuotientPolynomial b ω hF w W.toSubmodule k (E₀⁻¹ * E).coord) +
      coordinate θ.toAddMonoidHom
        (F.realSymbolGradeQuotientPolynomial b ω hF w W.toSubmodule k (R * R₀⁻¹).coord) := by
  rw [F.realSymbolGradeQuotientPolynomial_normalized_splitting b ω hF w W k E P R E₀ R₀ hP hE hR]
  ext α
  simp only [coeff_coordinate, map_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add]

theorem scalarSymbolPolynomial_weightedComponent_normalized_splitting
    (W : LieSubalgebra ℚ F.AssociatedGraded)
    (θ : F.AssociatedGraded →ₗ[ℚ] ℚ) (hθ : ∀ x ∈ W, θ x = 0) (k : ℕ)
    (E P R E₀ R₀ : F.RealPolynomialSymbolGroup w)
    (hP : P.coord ∈ realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF w W))
    (hE : F.realSymbolGradeQuotientHom w k E₀ = F.realSymbolGradeQuotientHom w k E)
    (hR : F.realSymbolGradeQuotientHom w k R = F.realSymbolGradeQuotientHom w k R₀) :
    MvPolynomial.weightedHomogeneousComponent w k
      (F.scalarSymbolPolynomial b ω hF w θ (E₀⁻¹ * (E * P * R) * R₀⁻¹)) =
      MvPolynomial.weightedHomogeneousComponent w k
        (F.scalarSymbolPolynomial b ω hF w θ (E₀⁻¹ * E)) +
      MvPolynomial.weightedHomogeneousComponent w k
        (F.scalarSymbolPolynomial b ω hF w θ (R * R₀⁻¹)) := by
  have hproj := (F.polynomialSymbolFiltration w).realGradeProjection_normalized_splitting
    (F.polynomialSymbolBasis b ω hF w) (fun z => ω z.val.2)
    (F.polynomialSymbolFiltration_layer b ω hF w) k E P R E₀ R₀ hE hR
  have he := congrArg (fun x => F.realGradedSymbolPolynomial b ω hF w x) hproj
  simp only [map_add,
    F.realGradedSymbolPolynomial_gradeProjection_eq_weightedHomogeneousPart] at he
  have hc := congrArg (coordinate (realifyFunctional θ).toAddMonoidHom) he
  have hcoord_add (p q : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] F.AssociatedGraded)) :
      coordinate (realifyFunctional θ).toAddMonoidHom (p + q) =
        coordinate (realifyFunctional θ).toAddMonoidHom p +
        coordinate (realifyFunctional θ).toAddMonoidHom q := by
    ext α
    simp only [coeff_coordinate, map_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add]
  simp only [hcoord_add, coordinate_weightedHomogeneousPart] at hc
  change MvPolynomial.weightedHomogeneousComponent w k
      (F.scalarSymbolPolynomial b ω hF w θ (E₀⁻¹ * (E * P * R) * R₀⁻¹)) =
      MvPolynomial.weightedHomogeneousComponent w k
        (F.scalarSymbolPolynomial b ω hF w θ (E₀⁻¹ * E)) +
      MvPolynomial.weightedHomogeneousComponent w k
        (F.scalarSymbolPolynomial b ω hF w θ P) +
      MvPolynomial.weightedHomogeneousComponent w k
        (F.scalarSymbolPolynomial b ω hF w θ (R * R₀⁻¹)) at hc
  simpa only [F.scalarSymbolPolynomial_eq_zero_of_fast b ω hF w θ W hθ P hP,
    map_zero, add_zero] using hc

theorem scalarSymbolPolynomial_homogeneous_normalized_splitting
    (θ : F.AssociatedGraded →ₗ[ℚ] ℚ) (W : LieSubalgebra ℚ F.AssociatedGraded)
    (hθW : ∀ x ∈ W, θ x = 0) (k : ℕ)
    (E P R E₀ R₀ : F.RealPolynomialSymbolGroup (fun _ : σ => 1))
    (hP : P.coord ∈ realificationLieSubalgebra
      (F.symbolPointwiseSubalgebra b ω hF (fun _ : σ => 1) W))
    (hE : F.realSymbolGradeQuotientHom (fun _ : σ => 1) k E₀ =
      F.realSymbolGradeQuotientHom (fun _ : σ => 1) k E)
    (hR : F.realSymbolGradeQuotientHom (fun _ : σ => 1) k R =
      F.realSymbolGradeQuotientHom (fun _ : σ => 1) k R₀) :
    MvPolynomial.homogeneousComponent k
      (F.scalarSymbolPolynomial b ω hF (fun _ : σ => 1) θ
        (E₀⁻¹ * (E * P * R) * R₀⁻¹)) =
      MvPolynomial.homogeneousComponent k
        (F.scalarSymbolPolynomial b ω hF (fun _ : σ => 1) θ (E₀⁻¹ * E)) +
      MvPolynomial.homogeneousComponent k
        (F.scalarSymbolPolynomial b ω hF (fun _ : σ => 1) θ (R * R₀⁻¹)) :=
  F.scalarSymbolPolynomial_weightedComponent_normalized_splitting b ω hF
    (fun _ : σ => 1) W θ hθW k E P R E₀ R₀ hP hE hR

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.RestrictedSymbolGradeIteration
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})) (w : σ → ℕ)
  (U : Submodule ℚ F.AssociatedGraded)
  (S : (F.AssociatedGraded ⧸ U) →ₗ[ℚ] F.AssociatedGraded)

noncomputable def restrictedMajorCorrection (k : ℕ)
    (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ U))) :
    F.RealPolynomialSymbolGroup w :=
  ⟨F.homogeneousQuotientSymbolLift b ω hF w k (S.baseChange ℝ)
    (weightedHomogeneousPart w k p)⟩

noncomputable def restrictedMajorOuterFactors
    (pS pR : ℕ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ U))) :
    ℕ → F.RealPolynomialSymbolGroup w × F.RealPolynomialSymbolGroup w
  | 0 => (1, 1)
  | n + 1 =>
    let previous := restrictedMajorOuterFactors pS pR n
    (previous.1 * F.restrictedMajorCorrection b ω hF w U S (n + 1) (pS n),
      F.restrictedMajorCorrection b ω hF w U S (n + 1) (pR n) * previous.2)

theorem realSymbolGradeEvaluation_zero (x : F.RealPolynomialSymbol w) (t : σ → ℝ) :
    F.realSymbolGradeEvaluation b ω hF w 0 t x = 0 := by
  have hz : basisGradeProjection ((F.polynomialSymbolBasis b ω hF w).baseChange ℝ)
      (fun z => ω z.val.2) 0 x = 0 := by
    apply ((F.polynomialSymbolBasis b ω hF w).baseChange ℝ).repr.injective
    ext z
    rw [basisGradeProjection_repr, ite_eq_right
      (Nat.ne_of_gt (F.adaptedBasis_weight_pos b ω hF z.val.2)), map_zero, Finsupp.zero_apply]
  rw [F.realSymbolGradeEvaluation_apply, hz, map_zero, map_zero]

theorem restricted_major_outerFactors_match
    (hU : BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω U)
    (hS : ∀ y, U.mkQ (S y) = y)
    (Z : F.RealPolynomialSymbolGroup w)
    (K : ℕ → Set (σ → ℝ)) (hK : ∀ n < s, K (n + 1) ⊆ K n)
    (hdilate : ∀ n < s, ∀ t ∈ K (n + 1), ∀ r : ℚ,
      (fun i => (r : ℝ) ^ w i * t i) ∈ K (n + 1))
    (pS pR : ℕ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ U)))
    (hquot : ∀ n < s, ∀ t ∈ K (n + 1),
      let outer := F.restrictedMajorOuterFactors b ω hF w U S pS pR n
      U.mkQ.baseChange ℝ
        (F.realSymbolGradeEvaluation b ω hF w (n + 1) t
          (outer.1⁻¹ * Z * outer.2⁻¹).coord) = eval₂ t (pS n) + eval₂ t (pR n)) :
    let outer := F.restrictedMajorOuterFactors b ω hF w U S pS pR s
    ∀ t ∈ K s,
      eval₂ t (F.realGradedSymbolPolynomial b ω hF w
        (outer.1⁻¹ * Z * outer.2⁻¹).coord) ∈ U.baseChange ℝ := by
  have hind : ∀ n ≤ s, ∀ t ∈ K n, ∀ j ≤ n,
      F.realSymbolGradeEvaluation b ω hF w j t
        ((F.restrictedMajorOuterFactors b ω hF w U S pS pR n).1⁻¹ * Z *
          (F.restrictedMajorOuterFactors b ω hF w U S pS pR n).2⁻¹).coord ∈
            U.baseChange ℝ := by
    intro n
    induction n with
    | zero =>
      intro hn t ht j hj
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst j
      rw [F.realSymbolGradeEvaluation_zero]
      exact Submodule.zero_mem _
    | succ n ih =>
      intro hn
      let outer := F.restrictedMajorOuterFactors b ω hF w U S pS pR n
      have hlower : ∀ t ∈ K n, ∀ j < n + 1,
          F.realSymbolGradeEvaluation b ω hF w j t
            (outer.1⁻¹ * Z * outer.2⁻¹).coord ∈ U.baseChange ℝ :=
        fun t ht j hj => ih (by omega) t ht j (by omega)
      obtain ⟨A, D, hA, hD, _, _, _, _, hnext⟩ :=
        F.restricted_symbol_major_grade_step b ω hF w U hU S hS (n + 1)
          Z outer.1 outer.2 (K n) (K (n + 1)) (hK n (by omega))
          (hdilate n (by omega)) (pS n) (pR n) hlower (hquot n (by omega))
      have hAc : A = F.restrictedMajorCorrection b ω hF w U S (n + 1) (pS n) :=
        NilpotentLieBCHGroup.ext hA
      have hDc : D = F.restrictedMajorCorrection b ω hF w U S (n + 1) (pR n) :=
        NilpotentLieBCHGroup.ext hD
      rw [hAc, hDc] at hnext
      exact hnext
  dsimp only
  intro t ht
  apply (F.restricted_symbol_grade_terminal b ω hF w U hU _ t).mpr
  exact hind s le_rfl t ht

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.NativeZeroDegreeCorrelation
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

namespace NativeVectorCorrelation

attribute [local instance] lie algebra topology topologicalAdd continuousSMul hausdorff

theorem mean_correlation_of_degree_zero {I : Type*} {N : ℕ} [NeZero N] {p : ℝ}
    {f : I → ZMod N → ℂ} (W : NativeVectorCorrelation 0 N p f) :
    Real.exp (-(2 * p)) ≤ ‖𝔼 x, f W.coordinate x‖ := by
  let c := W.test.observable (QuotientGroup.mk (1 : W.model.RealGroup))
  have hnorm : ‖c‖ ≤ Real.exp p := by
    have h := W.test.eval_budget W.complexity (0 : Unit → ℤ)
    rwa [RationalFilteredNilmanifold.Niltest.eval_step_zero] at h
  have heq : (𝔼 x, f W.coordinate x * star (W.test.evalCyclic N (fun _ => x))) =
      (𝔼 x, f W.coordinate x) * star c := by
    simp only [RationalFilteredNilmanifold.Niltest.evalCyclic,
      RationalFilteredNilmanifold.Niltest.eval_step_zero, ← Finset.expect_mul]
    rfl
  have h := W.correlation
  rw [heq, norm_mul, norm_star] at h
  have hbound : Real.exp (-(2 * p)) * Real.exp p ≤ ‖𝔼 x, f W.coordinate x‖ * Real.exp p := by
    rw [← Real.exp_add, show -(2 * p) + p = -p by ring]
    exact h.trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))
  exact le_of_mul_le_mul_right hbound (Real.exp_pos p)

end NativeVectorCorrelation

namespace NativeMixedCorrelation

theorem exists_fixed_quadratic_coordinate {N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
    (W : NativeMixedCorrelation 1 N p f) :
    ∃ i : Fin W.mixed.outputDim, ∃ H ⊆ W.shifts, H.Nonempty ∧
      Real.exp (-(2 * p)) * N ≤ (H.card : ℝ) ∧
      ∀ h ∈ H, Real.exp (-(2 * p)) ≤
        ‖𝔼 x, multiplicativeDerivative f h x * star (W.mixed.evalCyclic N i (correlationInput h x))‖ := by
  obtain ⟨i, H, hsub, hH, hdense, hcorr⟩ := NativeVectorCorrelation.exists_fixed_coordinate
    W.shifts W.nonempty (nativeMixedResidual f W.mixed)
    (by simpa only [Fintype.card_fin] using W.mixed.output_bound) W.correlation
  refine ⟨i, H, hsub, hH, ?_, ?_⟩
  · have hW : Real.exp (-p) * N ≤ (W.shifts.card : ℝ) := by
      simpa only [ZMod.card] using W.density
    calc
      Real.exp (-(2 * p)) * N = Real.exp (-p) * (Real.exp (-p) * N) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (-p) * W.shifts.card := mul_le_mul_of_nonneg_left hW (Real.exp_nonneg _)
      _ ≤ H.card := hdense
  · intro h hh
    obtain ⟨V⟩ := hcorr h hh
    exact V.mean_correlation_of_degree_zero

end NativeMixedCorrelation

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.RestrictedChartPrefixControl
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped TensorProduct

theorem substitute_weightedHomogeneousPart
    {σ τ R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (w : σ → ℕ) (v : τ → ℕ) (f : σ → MvPolynomial τ R)
    (hf : ∀ i, (f i).IsWeightedHomogeneous v (w i))
    (d : ℕ) (p : VectorPolynomial σ R V) :
    substitute f (weightedHomogeneousPart w d p) =
      weightedHomogeneousPart v d (substitute f p) := by
  induction p using TensorProduct.inductionOn with
  | tmul P x =>
    rw [weightedHomogeneousPart_tmul, substitute_tmul, substitute_tmul,
      weightedHomogeneousPart_tmul, aeval_weightedHomogeneousComponent w v f hf]
  | add p q hp hq => simp only [map_add, hp, hq]

variable {σ τ V : Type*} [AddCommGroup V] [Module ℚ V] [Module ℝ V]
  [IsScalarTower ℚ ℝ V]

theorem realChartSubstitute_map
    {W : Type*} [AddCommGroup W] [Module ℚ W] [Module ℝ W] [IsScalarTower ℚ ℝ W]
    (f : σ → MvPolynomial τ ℝ) (S : V →ₗ[ℝ] W) (p : VectorPolynomial σ ℚ V) :
    realChartSubstitute f (map (S.restrictScalars ℚ) p) =
      map (S.restrictScalars ℚ) (realChartSubstitute f p) := by
  have hmap : realCoefficientEquiv (map (S.restrictScalars ℚ) p) =
      map S (realCoefficientEquiv p) := by
    apply coefficients.injective
    ext α
    simp only [coefficients_realCoefficientEquiv, coefficients_map,
      LinearMap.restrictScalars_apply]
  have hsymm (q : VectorPolynomial τ ℝ V) :
      realCoefficientEquiv.symm (map S q) =
        map (S.restrictScalars ℚ) (realCoefficientEquiv.symm q) := by
    apply coefficients.injective
    ext α
    simp only [coefficients_realCoefficientEquiv_symm, coefficients_map,
      LinearMap.restrictScalars_apply]
  simp only [realChartSubstitute, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.restrictScalars_apply, hmap, ← map_substitute, hsymm]

theorem realCoefficientEquiv_weightedHomogeneousPart (w : σ → ℕ) (d : ℕ)
    (p : VectorPolynomial σ ℚ V) :
    realCoefficientEquiv (weightedHomogeneousPart w d p) =
      weightedHomogeneousPart w d (realCoefficientEquiv p) := by
  apply coefficients.injective
  ext α
  simp only [coefficients_realCoefficientEquiv, coefficients_weightedHomogeneousPart]

theorem realCoefficientEquiv_symm_weightedHomogeneousPart (w : σ → ℕ) (d : ℕ)
    (p : VectorPolynomial σ ℝ V) :
    realCoefficientEquiv.symm (weightedHomogeneousPart w d p) =
      weightedHomogeneousPart w d (realCoefficientEquiv.symm p) := by
  apply coefficients.injective
  ext α
  simp only [coefficients_realCoefficientEquiv_symm, coefficients_weightedHomogeneousPart]

theorem realChartSubstitute_weightedHomogeneousPart (w : σ → ℕ) (v : τ → ℕ)
    (f : σ → MvPolynomial τ ℝ)
    (hf : ∀ i, (f i).IsWeightedHomogeneous v (w i))
    (d : ℕ) (p : VectorPolynomial σ ℚ V) :
    realChartSubstitute f (weightedHomogeneousPart w d p) =
      weightedHomogeneousPart v d (realChartSubstitute f p) := by
  simp only [realChartSubstitute, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.restrictScalars_apply, realCoefficientEquiv_weightedHomogeneousPart,
    substitute_weightedHomogeneousPart w v f hf,
    realCoefficientEquiv_symm_weightedHomogeneousPart]

theorem realChartSubstitute_homogeneous (w : σ → ℕ) (v : τ → ℕ)
    (f : σ → MvPolynomial τ ℝ)
    (hf : ∀ i, (f i).IsWeightedHomogeneous v (w i))
    (d : ℕ) (p : VectorPolynomial σ ℚ V)
    (hp : ∀ α, Finsupp.weight w α ≠ d → coefficients p α = 0) :
    ∀ α, Finsupp.weight v α ≠ d → coefficients (realChartSubstitute f p) α = 0 := by
  have he : weightedHomogeneousPart v d (realChartSubstitute f p) =
      realChartSubstitute f p := by
    rw [← realChartSubstitute_weightedHomogeneousPart w v f hf,
      weightedHomogeneousPart_eq_self hp]
  intro α hα
  rw [← he]
  exact weightedHomogeneousPart_homogeneous v d _ α hα

end Erdos3.VectorPolynomial

namespace Erdos3

open MvPolynomial VectorPolynomial

variable {U B : Type*}

theorem normalizedRealPolynomialChart_isWeightedHomogeneous
    (wU : U → ℕ) (wB : B → ℕ) (H : U → ℝ) (A : B → MvPolynomial U ℝ)
    (hA : ∀ j, (A j).IsWeightedHomogeneous wU (wB j)) (i : U ⊕ B) :
    (normalizedRealPolynomialChart H A i).IsWeightedHomogeneous
      (Sum.elim wU wB) (Sum.elim wU wB i) := by
  cases i with
  | inl i =>
    exact (isWeightedHomogeneous_X (R := ℝ) (Sum.elim wU wB) (Sum.inl i)).C_mul _
  | inr j =>
    apply (isWeightedHomogeneous_X (R := ℝ) (Sum.elim wU wB) (Sum.inr j)).sub
    rw [rename_eq_aeval]
    exact aeval_isWeightedHomogeneous wU (Sum.elim wU wB) (X ∘ Sum.inl)
      (fun i => isWeightedHomogeneous_X (R := ℝ) (Sum.elim wU wB) (Sum.inl i)) (hA j)

theorem normalizedRealPolynomialChart_weightedHomogeneousComponent
    (wU : U → ℕ) (wB : B → ℕ) (H : U → ℝ) (A : B → MvPolynomial U ℝ)
    (hA : ∀ j, (A j).IsWeightedHomogeneous wU (wB j))
    (d : ℕ) (p : MvPolynomial (U ⊕ B) ℝ) :
    aeval (normalizedRealPolynomialChart H A)
        (weightedHomogeneousComponent (Sum.elim wU wB) d p) =
      weightedHomogeneousComponent (Sum.elim wU wB) d
        (aeval (normalizedRealPolynomialChart H A) p) :=
  aeval_weightedHomogeneousComponent _ _ _
    (normalizedRealPolynomialChart_isWeightedHomogeneous wU wB H A hA) d p

theorem normalizedRealPolynomialChart_weightedHomogeneousPart
    {V : Type*} [AddCommGroup V] [Module ℚ V] [Module ℝ V] [IsScalarTower ℚ ℝ V]
    (wU : U → ℕ) (wB : B → ℕ) (H : U → ℝ) (A : B → MvPolynomial U ℝ)
    (hA : ∀ j, (A j).IsWeightedHomogeneous wU (wB j))
    (d : ℕ) (p : VectorPolynomial (U ⊕ B) ℚ V) :
    realChartSubstitute (normalizedRealPolynomialChart H A)
        (weightedHomogeneousPart (Sum.elim wU wB) d p) =
      weightedHomogeneousPart (Sum.elim wU wB) d
        (realChartSubstitute (normalizedRealPolynomialChart H A) p) := by
  simp only [realChartSubstitute, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.restrictScalars_apply, realCoefficientEquiv_weightedHomogeneousPart,
    substitute_weightedHomogeneousPart (Sum.elim wU wB) (Sum.elim wU wB)
      (normalizedRealPolynomialChart H A)
      (normalizedRealPolynomialChart_isWeightedHomogeneous wU wB H A hA),
    realCoefficientEquiv_symm_weightedHomogeneousPart]

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

attribute [local irreducible] realChartSubstitute realPolynomialChartSubstitution

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

noncomputable def polynomialChartOuterIteration (F : NilpotentLieFiltration L s)
    (f : σ → MvPolynomial σ ℝ)
    (a r : ℕ → PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot) :
    ℕ → PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot ×
      PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot
  | 0 => (1, 1)
  | n + 1 =>
    let previous := polynomialChartOuterIteration F f a r n
    (previous.1 * realPolynomialChartSubstitution F.realification.lowerCentralSeries_eq_bot f (a n),
      r n * previous.2)

theorem polynomialChartOuterIteration_eq_products (F : NilpotentLieFiltration L s)
    (f : σ → MvPolynomial σ ℝ)
    (a r : ℕ → PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot) (n : ℕ) :
    F.polynomialChartOuterIteration f a r n =
      (realPolynomialChartSubstitution F.realification.lowerCentralSeries_eq_bot f
        ((List.range n).map a).prod, ((List.range n).map r).reverse.prod) := by
  induction n with
  | zero => simp only [polynomialChartOuterIteration, List.range_zero, List.map_nil,
      List.prod_nil, List.reverse_nil, map_one]
  | succ n ih =>
    simp only [polynomialChartOuterIteration, ih, List.range_succ, List.map_append,
      List.map_singleton, List.prod_append, List.prod_singleton, List.reverse_append,
      List.reverse_singleton, map_mul]

theorem exists_polynomial_chart_outer_iteration_bounds (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι L : Type*} [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (_hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (H : ℕ) (p : ℝ), 1 ≤ H → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j z, RationalHeightLE (b.repr ⁅b i, b j⁆ z) H) →
      ∀ l : ℕ, 0 < l → (l : ℝ) ≤ Real.exp p →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
        ∀ (f : σ → MvPolynomial σ ℝ)
          (q r : ℕ → PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot),
        (∀ j < s, (q j).coord ∈ F.realification.adaptedLieSubalgebra (fun _ => 1)) →
        (∀ j < s, (r j).coord ∈ F.realification.adaptedLieSubalgebra (fun _ => 1)) →
        (∀ j < s, CoefficientBound (b.baseChange ℝ) (fun _ => 1)
          (Real.exp ((p + 2) ^ a)) (q j).coord) →
        (∀ j < s, CoefficientGrid (b.baseChange ℝ) l (r j).coord) →
        ∀ n ≤ s, ∃ Echart : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot,
          (F.polynomialChartOuterIteration f q r n).1 =
            realPolynomialChartSubstitution F.realification.lowerCentralSeries_eq_bot f Echart ∧
          CoefficientBound (b.baseChange ℝ) (fun _ => 1)
            (Real.exp ((p + C) ^ C)) Echart.coord ∧
          CoefficientGrid (b.baseChange ℝ) m (F.polynomialChartOuterIteration f q r n).2.coord := by
  obtain ⟨C, hC, hproducts⟩ := exists_outer_polynomial_product_bounds s a s
  refine ⟨C, hC, ?_⟩
  intro σ ι L _ _ _ _ F b ω hF H p hH hp hι hσ hHp hstructure l hl hlp
  obtain ⟨m, hm, hmp, hlm, hprod⟩ := hproducts F b ω hF H p hH hp hι hσ hHp hstructure l hl hlp
  refine ⟨m, hm, hmp, hlm, ?_⟩
  intro f q r hqa hra hqb hrb n hn
  have hmem (v : ℕ → PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot)
      (g : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot)
      (hg : g ∈ (List.range n).map v) :
      ∃ j, j < s ∧ v j = g := by
    obtain ⟨j, hj, heq⟩ := List.mem_map.mp hg
    exact ⟨j, lt_of_lt_of_le (List.mem_range.mp hj) hn, heq⟩
  obtain ⟨hs, hr⟩ := hprod ((List.range n).map q) ((List.range n).map r)
    (by simpa using hn) (by simpa using hn)
    (fun g hg => by obtain ⟨j, hj, rfl⟩ := hmem q g hg; exact hqa j hj)
    (fun g hg => by obtain ⟨j, hj, rfl⟩ := hmem r g hg; exact hra j hj)
    (fun g hg => by obtain ⟨j, hj, rfl⟩ := hmem q g hg; exact hqb j hj)
    (fun g hg => by obtain ⟨j, hj, rfl⟩ := hmem r g hg; exact hrb j hj)
  refine ⟨((List.range n).map q).prod, ?_, hs, ?_⟩
  · rw [F.polynomialChartOuterIteration_eq_products]
  · rw [F.polynomialChartOuterIteration_eq_products]
    exact hr

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

attribute [local irreducible] realChartSubstitute realPolynomialChartSubstitution

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})) (w : σ → ℕ)
  (U : Submodule ℚ F.AssociatedGraded)
  (S : (F.AssociatedGraded ⧸ U) →ₗ[ℚ] F.AssociatedGraded)

noncomputable def restrictedMajorChartCorrection (k : ℕ)
    (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ U))) :
    PolynomialGroup σ F.associatedGradedFiltration.realification.lowerCentralSeries_eq_bot :=
  ⟨F.homogeneousQuotientGradedPolynomial b ω hF k (S.baseChange ℝ)
    (weightedHomogeneousPart w k p)⟩

@[simp] theorem restrictedMajorChartCorrection_coord (k : ℕ)
    (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ U))) :
    (F.restrictedMajorChartCorrection b ω hF w U S k p).coord =
      F.homogeneousQuotientGradedPolynomial b ω hF k (S.baseChange ℝ)
        (weightedHomogeneousPart w k p) := rfl

theorem restrictedMajorChartCorrection_graded (k : ℕ)
    (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ U))) :
    (F.restrictedMajorChartCorrection b ω hF w U S k p).coord ∈
      gradedPolynomialSubmodule ((F.associatedGradedBasis b ω hF).baseChange ℝ) ω w := by
  rw [F.restrictedMajorChartCorrection_coord]
  apply F.homogeneousQuotientGradedPolynomial_graded
  exact weightedHomogeneousPart_homogeneous w k p

theorem restrictedMajorChartCorrection_adapted (k : ℕ)
    (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ U))) :
    (F.restrictedMajorChartCorrection b ω hF w U S k p).coord ∈
      F.associatedGradedFiltration.realification.adaptedLieSubalgebra w :=
  F.associatedGradedFiltration.gradedPolynomial_mem_adapted
    (F.associatedGradedBasis b ω hF) ω (F.associatedGradedFiltration_layer b ω hF) w _
    (F.restrictedMajorChartCorrection_graded b ω hF w U S k p)

theorem restrictedMajorChartCorrection_adapted_one (hw : ∀ i, 0 < w i) (k : ℕ)
    (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ U))) :
    (F.restrictedMajorChartCorrection b ω hF w U S k p).coord ∈
      F.associatedGradedFiltration.realification.adaptedLieSubalgebra (fun _ => 1) := by
  have ha := F.restrictedMajorChartCorrection_adapted b ω hF w U S k p
  intro α
  apply F.associatedGradedFiltration.realification.antitone
    (show Finsupp.weight (fun _ : σ => 1) α ≤ Finsupp.weight w α from ?_) (ha α)
  simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, mul_one]
  exact Finset.sum_le_sum (fun i _ => Nat.le_mul_of_pos_right (α i) (hw i))

theorem realGradedSymbolPolynomialHom_restrictedMajorCorrection (k : ℕ)
    (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ U))) :
    F.realGradedSymbolPolynomialHom b ω hF w
        (F.restrictedMajorCorrection b ω hF w U S k p) =
      F.restrictedMajorChartCorrection b ω hF w U S k p := by
  apply NilpotentLieBCHGroup.ext
  exact F.realGradedSymbolPolynomial_homogeneousQuotientSymbolLift b ω hF w k
    (S.baseChange ℝ) _ (weightedHomogeneousPart_homogeneous w k p)

theorem restrictedMajorChartCorrection_substitute
    (f : σ → MvPolynomial σ ℝ)
    (hf : ∀ i, (f i).IsWeightedHomogeneous w (w i)) (k : ℕ)
    (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ U))) :
    F.restrictedMajorChartCorrection b ω hF w U S k (realChartSubstitute f p) =
      realPolynomialChartSubstitution
        F.associatedGradedFiltration.realification.lowerCentralSeries_eq_bot f
        (F.restrictedMajorChartCorrection b ω hF w U S k p) := by
  apply NilpotentLieBCHGroup.ext
  rw [F.restrictedMajorChartCorrection_coord, realPolynomialChartSubstitution_coord,
    F.restrictedMajorChartCorrection_coord]
  rw [← realChartSubstitute_weightedHomogeneousPart w w f hf]
  simp only [homogeneousQuotientGradedPolynomial, realChartSubstitute_map]

theorem realGradedSymbolPolynomialHom_restrictedMajorCorrection_chart
    (f : σ → MvPolynomial σ ℝ)
    (hf : ∀ i, (f i).IsWeightedHomogeneous w (w i)) (k : ℕ)
    (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ U))) :
    F.realGradedSymbolPolynomialHom b ω hF w
        (F.restrictedMajorCorrection b ω hF w U S k (realChartSubstitute f p)) =
      realPolynomialChartSubstitution
        F.associatedGradedFiltration.realification.lowerCentralSeries_eq_bot f
        (F.restrictedMajorChartCorrection b ω hF w U S k p) := by
  rw [F.realGradedSymbolPolynomialHom_restrictedMajorCorrection,
    F.restrictedMajorChartCorrection_substitute b ω hF w U S f hf]

theorem restrictedMajorOuterFactors_chart_representation
    (f : σ → MvPolynomial σ ℝ)
    (hf : ∀ i, (f i).IsWeightedHomogeneous w (w i))
    (qS pR : ℕ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ U))) (n : ℕ) :
    let outer := F.restrictedMajorOuterFactors b ω hF w U S
      (fun j => realChartSubstitute f (qS j)) pR n
    (F.realGradedSymbolPolynomialHom b ω hF w outer.1,
      F.realGradedSymbolPolynomialHom b ω hF w outer.2) =
      F.associatedGradedFiltration.polynomialChartOuterIteration f
        (fun j => F.restrictedMajorChartCorrection b ω hF w U S (j + 1) (qS j))
        (fun j => F.restrictedMajorChartCorrection b ω hF w U S (j + 1) (pR j)) n := by
  induction n with
  | zero => simp only [restrictedMajorOuterFactors, polynomialChartOuterIteration, map_one]
  | succ n ih =>
    have hleft := congrArg Prod.fst ih
    have hright := congrArg Prod.snd ih
    dsimp only at hleft hright ⊢
    simp only [restrictedMajorOuterFactors, polynomialChartOuterIteration, map_mul,
      F.realGradedSymbolPolynomialHom_restrictedMajorCorrection_chart b ω hF w U S f hf,
      F.realGradedSymbolPolynomialHom_restrictedMajorCorrection, hleft, hright]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

theorem exists_restricted_chart_iteration_bounds (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι κ L : Type*} [Fintype σ] [Fintype ι] [Fintype κ]
      [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ (H : ℕ) (p : ℝ), 1 ≤ H → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j z, RationalHeightLE ((F.associatedGradedBasis b ω hF).repr
        ⁅F.associatedGradedBasis b ω hF i, F.associatedGradedBasis b ω hF j⁆ z) H) →
      ∀ (U : Submodule ℚ F.AssociatedGraded)
        (S : (F.AssociatedGraded ⧸ U) →ₗ[ℚ] F.AssociatedGraded)
        (eQ : Basis κ ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ U))) (B M : ℝ)
        (qS qP : ℕ), 0 ≤ M → 0 < qS * qP → ((qS * qP : ℕ) : ℝ) ≤ Real.exp p →
      (Fintype.card κ : ℝ) * B * M ≤ Real.exp ((p + 2) ^ a) →
      (∀ i j, |((F.associatedGradedBasis b ω hF).baseChange ℝ).repr
        (S.baseChange ℝ (eQ j)) i| ≤ B) →
      (∀ j, (fun i => ((F.associatedGradedBasis b ω hF).baseChange ℝ).repr
        (S.baseChange ℝ (eQ j)) i) ∈ realDenominatorGrid qS) →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ qS * qP ∣ m ∧
        ∀ (f : σ → MvPolynomial σ ℝ),
        (∀ i, (f i).IsWeightedHomogeneous w (w i)) →
        ∀ pS pR : ℕ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ U)),
        (∀ j < s, ∀ α i, |eQ.repr (coefficients (pS j) α) i| ≤ M) →
        (∀ j < s, ∀ α, (fun i => eQ.repr (coefficients (pR j) α) i) ∈ realDenominatorGrid qP) →
        ∀ n ≤ s,
        let outer := F.restrictedMajorOuterFactors b ω hF w U S
          (fun j => realChartSubstitute f (pS j)) pR n
        ∃ Echart : PolynomialGroup σ F.associatedGradedFiltration.realification.lowerCentralSeries_eq_bot,
          F.realGradedSymbolPolynomialHom b ω hF w outer.1 =
            realPolynomialChartSubstitution
              F.associatedGradedFiltration.realification.lowerCentralSeries_eq_bot f Echart ∧
          CoefficientBound ((F.associatedGradedBasis b ω hF).baseChange ℝ) (fun _ => 1)
            (Real.exp ((p + C) ^ C)) Echart.coord ∧
          CoefficientGrid ((F.associatedGradedBasis b ω hF).baseChange ℝ) m
            (F.realGradedSymbolPolynomialHom b ω hF w outer.2).coord := by
  obtain ⟨C, hC, hiteration⟩ := exists_polynomial_chart_outer_iteration_bounds s a
  refine ⟨C, hC, ?_⟩
  intro σ ι κ L _ _ _ _ _ F b ω hF w hw H p hH hp hι hσ hHp hstructure
    U S eQ B M qS qP hM hqpos hqp hcost hSbound hSgrid
  obtain ⟨m, hm, hmp, hqm, hbound⟩ := hiteration F.associatedGradedFiltration
    (F.associatedGradedBasis b ω hF) ω (F.associatedGradedFiltration_layer b ω hF)
    H p hH hp hι hσ hHp hstructure (qS * qP) hqpos hqp
  refine ⟨m, hm, hmp, hqm, ?_⟩
  intro f hf pS pR hpS hpR n hn
  let q := fun j => F.restrictedMajorChartCorrection b ω hF w U S (j + 1) (pS j)
  let r := fun j => F.restrictedMajorChartCorrection b ω hF w U S (j + 1) (pR j)
  have hslow : ∀ j < s, CoefficientBound
      ((F.associatedGradedBasis b ω hF).baseChange ℝ) (fun _ => 1)
        (Real.exp ((p + 2) ^ a)) (q j).coord := by
    intro j hj
    dsimp only [q]
    rw [F.restrictedMajorChartCorrection_coord]
    have hpbase : ∀ α i, |eQ.repr (coefficients (pS j) α) i| ≤
        M / monomialScale (fun _ => 1) α := by
      simpa [monomialScale] using hpS j hj
    have hc := F.homogeneousQuotientGradedPolynomial_coefficientBound b ω hF eQ
      (j + 1) (S.baseChange ℝ) (weightedHomogeneousPart w (j + 1) (pS j))
      (fun _ => 1) (fun _ => zero_lt_one) hM hSbound
      (weightedHomogeneousPart_coordinateBound eQ (fun _ => 1) (fun _ => zero_lt_one)
        hM (pS j) hpbase w (j + 1))
    intro α i
    exact (hc α i).trans (div_le_div_of_nonneg_right hcost
      (monomialScale_pos (fun _ => 1) (fun _ => zero_lt_one) α).le)
  have hgrid : ∀ j < s, CoefficientGrid
      ((F.associatedGradedBasis b ω hF).baseChange ℝ) (qS * qP) (r j).coord := by
    intro j hj
    dsimp only [r]
    rw [F.restrictedMajorChartCorrection_coord]
    apply F.homogeneousQuotientGradedPolynomial_coefficientGrid b ω hF eQ (j + 1)
      (S.baseChange ℝ) (weightedHomogeneousPart w (j + 1) (pR j)) qS qP hSgrid
    exact weightedHomogeneousPart_coordinateGrid eQ (pR j) qP (hpR j hj) w (j + 1)
  obtain ⟨Echart, hE, hEb, hRg⟩ := hbound f q r
    (fun j _ => F.restrictedMajorChartCorrection_adapted_one b ω hF w U S hw (j + 1) (pS j))
    (fun j _ => F.restrictedMajorChartCorrection_adapted_one b ω hF w U S hw (j + 1) (pR j))
    hslow hgrid n hn
  have hrep := F.restrictedMajorOuterFactors_chart_representation b ω hF w U S f hf pS pR n
  have hleft := congrArg Prod.fst hrep
  have hright := congrArg Prod.snd hrep
  dsimp only at hleft hright ⊢
  refine ⟨Echart, hleft.trans hE, hEb, ?_⟩
  rw [hright]
  exact hRg

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct BigOperators

section PrefixCongruence

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (w : σ → ℕ) (U : Submodule ℚ F.AssociatedGraded)
    (S : (F.AssociatedGraded ⧸ U) →ₗ[ℚ] F.AssociatedGraded)

theorem restrictedMajorOuterFactors_congr
    (pS pR qS qR : ℕ → VectorPolynomial σ ℚ
      (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ U)))
    (n : ℕ) (hleft : ∀ j < n, pS j = qS j) (hright : ∀ j < n, pR j = qR j) :
    F.restrictedMajorOuterFactors b ω hF w U S pS pR n =
      F.restrictedMajorOuterFactors b ω hF w U S qS qR n := by
  revert hleft hright
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro hleft hright
    have hprev := ih
      (fun j hj => hleft j (Nat.lt_succ_of_lt hj))
      (fun j hj => hright j (Nat.lt_succ_of_lt hj))
    simp only [restrictedMajorOuterFactors, hprev,
      hleft n (Nat.lt_succ_self n), hright n (Nat.lt_succ_self n)]

end PrefixCongruence

theorem exists_restricted_chart_prefix_control (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι κ L : Type*} [Fintype σ] [Fintype ι] [Fintype κ]
      [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ (H : ℕ) (p : ℝ), 1 ≤ H → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j z, RationalHeightLE ((F.associatedGradedBasis b ω hF).repr
        ⁅F.associatedGradedBasis b ω hF i, F.associatedGradedBasis b ω hF j⁆ z) H) →
      ∀ (U : Submodule ℚ F.AssociatedGraded)
        (S : (F.AssociatedGraded ⧸ U) →ₗ[ℚ] F.AssociatedGraded)
        (eQ : Basis κ ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ U)))
        (B Bphase : ℝ) (qS : ℕ), 0 ≤ Bphase → 0 < qS →
      (qS : ℝ) * Real.exp ((s : ℝ) * (Fintype.card κ : ℝ) * Bphase) ≤ Real.exp p →
      (Fintype.card κ : ℝ) * B * Real.exp Bphase ≤ Real.exp ((p + 2) ^ a) →
      (∀ i j, |((F.associatedGradedBasis b ω hF).baseChange ℝ).repr
        (S.baseChange ℝ (eQ j)) i| ≤ B) →
      (∀ j, (fun i => ((F.associatedGradedBasis b ω hF).baseChange ℝ).repr
        (S.baseChange ℝ (eQ j)) i) ∈ realDenominatorGrid qS) →
      ∀ (f : σ → MvPolynomial σ ℝ),
      (∀ i, (f i).IsWeightedHomogeneous w (w i)) →
      ∀ (pS pR : ℕ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ U)))
        (q : ℕ → ℕ) (n : ℕ), n ≤ s →
      (∀ j < n, 0 < q j) →
      (∀ j < n, (q j : ℝ) ≤ Real.exp ((Fintype.card κ : ℝ) * Bphase)) →
      (∀ j < n, ∀ α i, |eQ.repr (coefficients (pS j) α) i| ≤ Real.exp Bphase) →
      (∀ j < n, ∀ α, (fun i => eQ.repr (coefficients (pR j) α) i) ∈
        realDenominatorGrid (q j)) →
      let outer := F.restrictedMajorOuterFactors b ω hF w U S
        (fun j => realChartSubstitute f (pS j)) pR n
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        qS * (∏ j : Fin n, q j.val) ∣ m ∧
        ∃ Echart : PolynomialGroup σ F.associatedGradedFiltration.realification.lowerCentralSeries_eq_bot,
          F.realGradedSymbolPolynomialHom b ω hF w outer.1 =
            realPolynomialChartSubstitution
              F.associatedGradedFiltration.realification.lowerCentralSeries_eq_bot f Echart ∧
          CoefficientBound ((F.associatedGradedBasis b ω hF).baseChange ℝ) (fun _ => 1)
            (Real.exp ((p + C) ^ C)) Echart.coord ∧
          CoefficientGrid ((F.associatedGradedBasis b ω hF).baseChange ℝ) m
            (F.realGradedSymbolPolynomialHom b ω hF w outer.2).coord := by
  obtain ⟨C, hC, hiteration⟩ := exists_restricted_chart_iteration_bounds s a
  refine ⟨C, hC, ?_⟩
  intro σ ι κ L _ _ _ _ _ F b ω hF w hw H p hH hp hι hσ hHp hstructure
    U S eQ B Bphase qS hBphase hqS hdenbudget hcost hSbound hSgrid f hf
    pS pR q n hn hqpos hqbound hpS hpR
  classical
  let Q : ℕ := ∏ j : Fin n, q j.val
  have hQpos : 0 < Q := majorPhaseCoordinateDenominator_pos
    (fun j : Fin n => q j.val) (fun j => hqpos j.val j.isLt)
  have hQbound : (Q : ℝ) ≤ Real.exp ((s : ℝ) * (Fintype.card κ : ℝ) * Bphase) := by
    have hbase : (Q : ℝ) ≤ Real.exp ((n : ℝ) * (Fintype.card κ : ℝ) * Bphase) := by
      simpa only [Fintype.card_fin, mul_assoc] using
        majorPhaseCoordinateDenominator_le_exp (fun j : Fin n => q j.val)
          ((Fintype.card κ : ℝ) * Bphase) (fun j => hqbound j.val j.isLt)
    apply hbase.trans (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (Nat.cast_nonneg _)) hBphase
  have hqQ (j : ℕ) (hj : j < n) : q j ∣ Q :=
    Finset.dvd_prod_of_mem (fun j : Fin n => q j.val) (Finset.mem_univ (⟨j, hj⟩ : Fin n))
  have htotal : ((qS * Q : ℕ) : ℝ) ≤ Real.exp p := by
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left hQbound (Nat.cast_nonneg qS)).trans hdenbudget
  obtain ⟨m, hm, hmp, hdiv, hbound⟩ := hiteration F b ω hF w hw H p hH hp hι hσ hHp
    hstructure U S eQ B (Real.exp Bphase) qS Q (Real.exp_nonneg _)
    (Nat.mul_pos hqS hQpos) htotal hcost hSbound hSgrid
  let pS' := fun j => if j < n then pS j else 0
  let pR' := fun j => if j < n then pR j else 0
  have hpS' : ∀ j < s, ∀ α i, |eQ.repr (coefficients (pS' j) α) i| ≤ Real.exp Bphase := by
    intro j _ α i
    by_cases hj : j < n
    · simpa only [pS', ite_eq_left hj] using hpS j hj α i
    · simpa only [pS', ite_eq_right hj, map_zero, Finsupp.zero_apply, abs_zero] using
        Real.exp_nonneg Bphase
  have hpR' : ∀ j < s, ∀ α,
      (fun i => eQ.repr (coefficients (pR' j) α) i) ∈ realDenominatorGrid Q := by
    intro j _ α
    by_cases hj : j < n
    · simpa only [pR', ite_eq_left hj] using
        realDenominatorGrid_subset_of_dvd (hqpos j hj) (hqQ j hj) (hpR j hj α)
    · refine ⟨0, ?_⟩
      funext i
      simp [pR', hj]
  have hprefix : F.restrictedMajorOuterFactors b ω hF w U S
      (fun j => realChartSubstitute f (pS' j)) pR' n =
      F.restrictedMajorOuterFactors b ω hF w U S
        (fun j => realChartSubstitute f (pS j)) pR n := by
    apply F.restrictedMajorOuterFactors_congr
    · intro j hj
      simp only [pS', ite_eq_left hj]
    · intro j hj
      simp only [pR', ite_eq_left hj]
  have hout := hbound f hf pS' pR' hpS' hpR' n hn
  dsimp only at hout ⊢
  rw [hprefix] at hout
  exact ⟨m, hm, hmp, hdiv, hout⟩

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.HomogeneousRealSymbolPullback
noncomputable section
namespace OAI

section

namespace Erdos3
open Module VectorPolynomial
open scoped TensorProduct BigOperators

theorem realChartSubstitute_mem_gradedPolynomialSubmodule
    {σ τ ι V : Type*} [LieRing V] [LieAlgebra ℚ V] [LieAlgebra ℝ V]
    [IsScalarTower ℚ ℝ V] (b : Basis ι ℝ V) (ω : ι → ℕ)
    (w : σ → ℕ) (v : τ → ℕ) (β : σ → MvPolynomial τ ℝ)
    (hβ : ∀ i, (β i).IsWeightedHomogeneous v (w i))
    (p : VectorPolynomial σ ℚ V) (hp : p ∈ gradedPolynomialSubmodule b ω w) :
    realChartSubstitute β p ∈ gradedPolynomialSubmodule b ω v := by
  classical
  intro α
  change basisGradeProjection b ω (Finsupp.weight v α)
    (coefficients (realChartSubstitute β p) α) = _
  rw [coefficients_realChartSubstitute, map_sum]
  apply Finset.sum_congr rfl
  intro γ _
  rw [map_smul]
  by_cases h : Finsupp.weight v α = Finsupp.weight w γ
  · rw [h]
    exact congrArg (fun z =>
      (MvPolynomial.aeval β (MvPolynomial.monomial γ (1 : ℝ))).coeff α • z) (hp γ)
  · rw [(isWeightedHomogeneous_aeval_monomial w v β hβ γ (1 : ℝ)).coeff_eq_zero α h,
      zero_smul, zero_smul]

namespace NilpotentLieFiltration
variable {σ τ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (w : σ → ℕ) (v : τ → ℕ) (β : σ → MvPolynomial τ ℝ)

noncomputable def realSymbolHomogeneousPullback (x : F.RealPolynomialSymbol w) :
    F.RealPolynomialSymbol v :=
  F.realSymbolOfGradedPolynomial b ω hF v
    (realChartSubstitute β (F.realGradedSymbolPolynomial b ω hF w x))

attribute [local irreducible] realSymbolHomogeneousPullback realSymbolOfGradedPolynomial
  realChartSubstitute realGradedSymbolPolynomial gradedPolynomialSubmodule

theorem realGradedSymbolPolynomial_homogeneousPullback
    (hβ : ∀ i, (β i).IsWeightedHomogeneous v (w i)) (x : F.RealPolynomialSymbol w) :
    F.realGradedSymbolPolynomial b ω hF v
      (F.realSymbolHomogeneousPullback b ω hF w v β x) =
    realChartSubstitute β (F.realGradedSymbolPolynomial b ω hF w x) := by
  have hp := F.realGradedSymbolPolynomial_mem_gradedPolynomialSubmodule b ω hF w x
  have hsub := realChartSubstitute_mem_gradedPolynomialSubmodule
    ((F.associatedGradedBasis b ω hF).baseChange ℝ) ω w v β hβ
    (F.realGradedSymbolPolynomial b ω hF w x) hp
  rw [realSymbolHomogeneousPullback]
  exact F.realGradedSymbolPolynomial_ofGradedPolynomial b ω hF v
    (realChartSubstitute β (F.realGradedSymbolPolynomial b ω hF w x)) hsub

theorem realSymbolGradeEvaluation_homogeneousPullback
    (hβ : ∀ i, (β i).IsWeightedHomogeneous v (w i))
    (x : F.RealPolynomialSymbol w) (j : ℕ) (u : τ → ℝ) :
    F.realSymbolGradeEvaluation b ω hF v j u
      (F.realSymbolHomogeneousPullback b ω hF w v β x) =
    F.realSymbolGradeEvaluation b ω hF w j (fun i => MvPolynomial.eval u (β i)) x := by
  rw [F.realSymbolGradeEvaluation_eq_projection,
    F.realGradedSymbolPolynomial_homogeneousPullback b ω hF w v β hβ,
    eval₂_realChartSubstitute, F.realSymbolGradeEvaluation_eq_projection]

theorem homogeneousPullback_quotient_mem_of_restricted_grade_values
    (hβ : ∀ i, (β i).IsWeightedHomogeneous v (w i))
    (U : LieSubalgebra ℚ F.AssociatedGraded) (K : Set (σ → ℝ))
    (hK : ∀ u : τ → ℝ, (fun i => MvPolynomial.eval u (β i)) ∈ K)
    (x : F.RealPolynomialSymbol w) (k : ℕ)
    (hx : ∀ t ∈ K, ∀ j < k,
      F.realSymbolGradeEvaluation b ω hF w j t x ∈ realificationLieSubalgebra U) :
    F.realSymbolGradeQuotientHom v k
      ⟨F.realSymbolHomogeneousPullback b ω hF w v β x⟩ ∈
      (NilpotentLieBCHGroup.realificationSubgroup
        (hnil := F.polynomialSymbol_lowerCentralSeries_eq_bot v)
        (F.symbolPointwiseSubalgebra b ω hF v U)).map (F.realSymbolGradeQuotientHom v k) := by
  exact F.realSymbolGradeQuotient_mem_of_restricted_path b ω hF w v U K β hK x
    ⟨F.realSymbolHomogeneousPullback b ω hF w v β x⟩ k hx
    (fun u j _ => F.realSymbolGradeEvaluation_homogeneousPullback b ω hF w v β hβ x j u)

noncomputable def realSymbolHomogeneousPullbackLie
    (hβ : ∀ i, (β i).IsWeightedHomogeneous v (w i)) :
    F.RealPolynomialSymbol w →ₗ⁅ℚ⁆ F.RealPolynomialSymbol v where
  toFun := F.realSymbolHomogeneousPullback b ω hF w v β
  map_add' x y := by
    apply F.realGradedSymbolPolynomial_injective b ω hF v
    simp only [F.realGradedSymbolPolynomial_homogeneousPullback b ω hF w v β hβ,
      map_add]
  map_smul' r x := by
    apply F.realGradedSymbolPolynomial_injective b ω hF v
    simp only [F.realGradedSymbolPolynomial_homogeneousPullback b ω hF w v β hβ,
      map_smul, RingHom.id_apply]
  map_lie' {x y} := by
    apply F.realGradedSymbolPolynomial_injective b ω hF v
    simp only [F.realGradedSymbolPolynomial_homogeneousPullback b ω hF w v β hβ,
      LieHom.map_lie, realChartSubstitute_lie]

noncomputable def realSymbolHomogeneousPullbackHom
    (hβ : ∀ i, (β i).IsWeightedHomogeneous v (w i)) :
    F.RealPolynomialSymbolGroup w →* F.RealPolynomialSymbolGroup v :=
  NilpotentLieBCHGroup.map (F.realSymbolHomogeneousPullbackLie b ω hF w v β hβ)

@[simp] theorem realSymbolHomogeneousPullbackHom_coord
    (hβ : ∀ i, (β i).IsWeightedHomogeneous v (w i))
    (x : F.RealPolynomialSymbolGroup w) :
    (F.realSymbolHomogeneousPullbackHom b ω hF w v β hβ x).coord =
      F.realSymbolHomogeneousPullback b ω hF w v β x.coord := rfl

theorem homogeneousPullback_residual_quotient_mem
    (hβ : ∀ i, (β i).IsWeightedHomogeneous v (w i))
    (U : LieSubalgebra ℚ F.AssociatedGraded) (K : Set (σ → ℝ))
    (hK : ∀ u : τ → ℝ, (fun i => MvPolynomial.eval u (β i)) ∈ K)
    (E Z R : F.RealPolynomialSymbolGroup w) (k : ℕ)
    (hx : ∀ t ∈ K, ∀ j < k,
      F.realSymbolGradeEvaluation b ω hF w j t (E⁻¹ * Z * R⁻¹).coord ∈
        realificationLieSubalgebra U) :
    let pull := F.realSymbolHomogeneousPullbackHom b ω hF w v β hβ
    F.realSymbolGradeQuotientHom v k ((pull E)⁻¹ * pull Z * (pull R)⁻¹) ∈
      (NilpotentLieBCHGroup.realificationSubgroup
        (hnil := F.polynomialSymbol_lowerCentralSeries_eq_bot v)
        (F.symbolPointwiseSubalgebra b ω hF v U)).map (F.realSymbolGradeQuotientHom v k) := by
  dsimp only
  rw [← map_inv, ← map_inv, ← map_mul, ← map_mul]
  exact F.homogeneousPullback_quotient_mem_of_restricted_grade_values
    b ω hF w v β hβ U K hK (E⁻¹ * Z * R⁻¹).coord k hx

end NilpotentLieFiltration
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.IntegerHomogeneousSymbolPullbackGrid
noncomputable section
namespace OAI

section

namespace Erdos3
open Module MvPolynomial
open scoped TensorProduct

namespace VectorPolynomial

variable {σ τ ι V : Type*} [LieRing V] [LieAlgebra ℚ V] [LieAlgebra ℝ V]
  [IsScalarTower ℚ ℝ V]

theorem coordinate_realChartSubstitute_for_grid
    (A : σ → MvPolynomial τ ℝ) (f : V →ₗ[ℝ] ℝ)
    (P : VectorPolynomial σ ℚ V) :
    coordinate f.toAddMonoidHom (realChartSubstitute A P) =
      aeval A (coordinate f.toAddMonoidHom P) := by
  apply MvPolynomial.funext
  intro u
  rw [← coordinate_eval₂, eval₂_realChartSubstitute, coordinate_eval₂]
  exact (MvPolynomial.comp_aeval_apply A (MvPolynomial.aeval u) _).symm

omit [IsScalarTower ℚ ℝ V] in
theorem coefficientGrid_iff_coordinate (b : Basis ι ℝ V) (q : ℕ)
    (P : VectorPolynomial σ ℚ V) :
    CoefficientGrid b q P ↔
      ∀ i, realPolynomialCoefficientGrid q (coordinate (b.coord i).toAddMonoidHom P) := by
  constructor
  · intro h i
    choose z hz using h
    refine ⟨fun α => z α i, funext fun α => ?_⟩
    simpa only [coeff_coordinate, LinearMap.toAddMonoidHom_coe, Basis.coord_apply,
      Pi.smul_apply, smul_eq_mul]
      using congrFun (hz α) i
  · intro h α
    choose z hz using h
    refine ⟨fun i => z i α, funext fun i => ?_⟩
    simpa only [coeff_coordinate, LinearMap.toAddMonoidHom_coe, Basis.coord_apply,
      Pi.smul_apply, smul_eq_mul]
      using congrFun (hz i) α

theorem CoefficientGrid.realChartSubstitute_integral
    (b : Basis ι ℝ V) (q : ℕ) (P : VectorPolynomial σ ℚ V)
    (hP : CoefficientGrid b q P) (A : σ → MvPolynomial τ ℝ)
    (hA : ∀ i, realPolynomialCoefficientGrid 1 (A i)) :
    CoefficientGrid b q (realChartSubstitute A P) := by
  rw [coefficientGrid_iff_coordinate]
  intro i
  rw [coordinate_realChartSubstitute_for_grid]
  exact realPolynomialCoefficientGrid_aeval_integral
    (coordinate (b.coord i).toAddMonoidHom P) A q
    ((coefficientGrid_iff_coordinate b q P).mp hP i) hA

end VectorPolynomial

namespace NilpotentLieFiltration
open VectorPolynomial
variable {σ τ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (w : σ → ℕ) (v : τ → ℕ)

theorem symbolRationalGrid_homogeneousPullback_of_coefficientGrid
    (A : σ → MvPolynomial τ ℝ)
    (hA : ∀ i, (A i).IsWeightedHomogeneous v (w i))
    (hAZ : ∀ i, realPolynomialCoefficientGrid 1 (A i))
    (q : ℕ) (R : F.RealPolynomialSymbolGroup w)
    (hR : CoefficientGrid ((F.associatedGradedBasis b ω hF).baseChange ℝ) q
      (F.realGradedSymbolPolynomial b ω hF w R.coord)) :
    F.SymbolRationalGrid b ω hF v q
      (F.realSymbolHomogeneousPullbackHom b ω hF w v A hA R) := by
  apply F.symbolRationalGrid_of_gradedPolynomial b ω hF v q
  change CoefficientGrid _ q
    (F.realGradedSymbolPolynomial b ω hF v
      (F.realSymbolHomogeneousPullback b ω hF w v A R.coord))
  rw [F.realGradedSymbolPolynomial_homogeneousPullback b ω hF w v A hA]
  with_reducible exact (CoefficientGrid.realChartSubstitute_integral
    (V := ℝ ⊗[ℚ] F.AssociatedGraded)
    ((F.associatedGradedBasis b ω hF).baseChange ℝ) q
    (F.realGradedSymbolPolynomial b ω hF w R.coord) hR A hAZ)

theorem symbolRationalGrid_homogeneousPullback_integral
    (A : σ → MvPolynomial τ ℝ)
    (hA : ∀ i, (A i).IsWeightedHomogeneous v (w i))
    (hAZ : ∀ i, realPolynomialCoefficientGrid 1 (A i))
    (q : ℕ) (R : F.RealPolynomialSymbolGroup w)
    (hR : F.SymbolRationalGrid b ω hF w q R) :
    F.SymbolRationalGrid b ω hF v q
      (F.realSymbolHomogeneousPullbackHom b ω hF w v A hA R) := by
  apply F.symbolRationalGrid_homogeneousPullback_of_coefficientGrid b ω hF w v A hA hAZ q R
  obtain ⟨z, hz⟩ := F.realGradedSymbolPolynomial_rational_coefficients b ω hF w q R hR
  exact fun α => ⟨fun i => z (α, i), funext fun i => congrFun hz (α, i)⟩

theorem symbolRationalGrid_integerTopPullback
    (βZ : σ → MvPolynomial τ ℤ) (q : ℕ) (R : F.RealPolynomialSymbolGroup w)
    (hR : F.SymbolRationalGrid b ω hF w q R) :
    F.SymbolRationalGrid b ω hF v q
      (F.realSymbolHomogeneousPullbackHom b ω hF w v
        (fun i => weightedHomogeneousComponent v (w i) (MvPolynomial.map (Int.castRingHom ℝ) (βZ i)))
        (fun _ => weightedHomogeneousComponent_isWeightedHomogeneous _ _) R) := by
  apply F.symbolRationalGrid_homogeneousPullback_integral b ω hF w v _ _ ?_ q R hR
  intro i
  exact realPolynomialCoefficientGrid_weightedHomogeneousComponent v (w i) 1 _
    (realPolynomialCoefficientGrid_intCast (βZ i))

theorem symbolRationalGrid_integerTopPullback_of_coefficientGrid
    (βZ : σ → MvPolynomial τ ℤ) (q : ℕ) (R : F.RealPolynomialSymbolGroup w)
    (hR : CoefficientGrid ((F.associatedGradedBasis b ω hF).baseChange ℝ) q
      (F.realGradedSymbolPolynomial b ω hF w R.coord)) :
    F.SymbolRationalGrid b ω hF v q
      (F.realSymbolHomogeneousPullbackHom b ω hF w v
        (fun i => weightedHomogeneousComponent v (w i) (MvPolynomial.map (Int.castRingHom ℝ) (βZ i)))
        (fun _ => weightedHomogeneousComponent_isWeightedHomogeneous _ _) R) := by
  apply F.symbolRationalGrid_homogeneousPullback_of_coefficientGrid b ω hF w v _ _ ?_ q R hR
  intro i
  exact realPolynomialCoefficientGrid_weightedHomogeneousComponent v (w i) 1 _
    (realPolynomialCoefficientGrid_intCast (βZ i))

end NilpotentLieFiltration
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.RestrictedGradeScalarCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial MvPolynomial
open scoped TensorProduct

variable {σ ι L J : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (w : σ → ℕ) (U : Submodule ℚ F.AssociatedGraded)
    (eQ : Basis J ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ U)))
    (k : ℕ) (x : F.RealPolynomialSymbol w) (j : J)

theorem realSymbolGradeQuotientPolynomial_coordinate_homogeneous :
    (coordinate (eQ.coord j).toAddMonoidHom
      (F.realSymbolGradeQuotientPolynomial b ω hF w U k x)).IsWeightedHomogeneous w k := by
  intro α hα
  by_contra hweight
  apply hα
  rw [coeff_coordinate,
    F.realSymbolGradeQuotientPolynomial_homogeneous b ω hF w U k x α hweight,
    map_zero]

theorem realSymbolGradeQuotientPolynomial_coordinate_component :
    weightedHomogeneousComponent w k
      (coordinate (eQ.coord j).toAddMonoidHom
        (F.realSymbolGradeQuotientPolynomial b ω hF w U k x)) =
      coordinate (eQ.coord j).toAddMonoidHom
        (F.realSymbolGradeQuotientPolynomial b ω hF w U k x) :=
  weightedHomogeneousComponent_eq_self
    (F.realSymbolGradeQuotientPolynomial_coordinate_homogeneous b ω hF w U eQ k x j)

theorem realSymbolGradeQuotientPolynomial_coordinate_weightedSupportLE :
    coordinate (eQ.coord j).toAddMonoidHom
      (F.realSymbolGradeQuotientPolynomial b ω hF w U k x) ∈ weightedSupportLE w k := by
  intro α hα
  exact (F.realSymbolGradeQuotientPolynomial_coordinate_homogeneous b ω hF w U eQ k x j
    (mem_support_iff.mp hα)).le

end Erdos3.NilpotentLieFiltration

end

end OAI
end

