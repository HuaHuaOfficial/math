import Conjectures.Erdos.ProgressionsPort.G0052
import Conjectures.Erdos.ProgressionsPort.G0053
import Conjectures.Erdos.ProgressionsPort.G0054

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Polynomial.ControlledCurrentLayerPolynomialStep
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct Matrix

variable {L μ ι ν σ : Type*} [LieRing L] [LieAlgebra ℚ L]
  [Fintype μ] [Fintype ι] [Fintype ν] [Fintype σ] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis μ ℚ L) (w : μ → ℕ)
  (hlayers : ∀ d, F.layer d = Submodule.span ℚ (b '' {i | d ≤ w i}))
  {E V : Submodule ℚ L}

include hlayers in
theorem exists_controlled_current_layer_polynomial_step
    (U : LieSubalgebra ℚ (ℝ ⊗[ℚ] L)) (e : Basis ν ℚ E) (f : Basis ι ℚ (L ⧸ V))
    (hgraded : BasisHomogeneousBrackets (b.baseChange ℝ) w)
    {j H J l : ℕ} (hj : 0 < j)
    (hE : ∀ x ∈ E.baseChange ℝ, basisGradeProjection (b.baseChange ℝ) w j x = x)
    (hEU : ∀ x ∈ E.baseChange ℝ, x ∈ U)
    (hH : 1 ≤ H) (hl : 0 < l)
    (hA : ∀ i n, RationalHeightLE (subspaceQuotientMatrix e f i n) H)
    (he : ∀ i n, RationalHeightLE (b.repr (e n : L) i) J)
    {p : ℝ} (hp : 0 ≤ p) (hrows : (Fintype.card ι : ℝ) ≤ p)
    (hcols : (Fintype.card ν : ℝ) ≤ p) (hHp : (H : ℝ) ≤ Real.exp p)
    (hlp : ((l * j : ℕ) : ℝ) ≤ Real.exp p)
    (T : σ → ℝ) (hT : ∀ i, Real.exp (separationBudget p) ≤ T i)
    (P Pj : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hPU : ∀ α, coefficients P α ∈ U)
    (hPgraded : P ∈ gradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1))
    (hPj : Pj = map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) P)
    (hPjE : ∀ α, coefficients Pj α ∈ E.baseChange ℝ)
    (S R : σ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hS : ∀ i α, Finsupp.weight (fun _ : σ => (1 : ℕ)) α ≠ j - 1 → coefficients (S i) α = 0)
    (hR : ∀ i α, Finsupp.weight (fun _ : σ => (1 : ℕ)) α ≠ j - 1 → coefficients (R i) α = 0)
    (hsplit : ∀ i α, coefficients
      ((MvPolynomial.pderiv i).toLinearMap.rTensor (ℝ ⊗[ℚ] L) Pj - S i - R i) α ∈ V.baseChange ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hbudget : (Fintype.card σ : ℝ) / j * M ≤ Real.exp p)
    (hslow : ∀ i α n, |realQuotientCoordinateMap f (coefficients (S i) α) n| ≤
      M / (T i * monomialScale T α))
    (hrational : ∀ i α, realQuotientCoordinateMap f (coefficients (R i) α) ∈ realDenominatorGrid l) :
    ∃ (m : ℕ) (A B P' : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)),
      0 < m ∧ (m : ℝ) ≤ Real.exp ((p + 2) ^ 36) ∧
      (∀ α, coefficients A α ∈ E.baseChange ℝ ∧ coefficients B α ∈ E.baseChange ℝ) ∧
      (∀ α, Finsupp.weight (fun _ : σ => (1 : ℕ)) α ≠ j → coefficients A α = 0) ∧
      (∀ α, Finsupp.weight (fun _ : σ => (1 : ℕ)) α ≠ j → coefficients B α = 0) ∧
      (∀ α, ‖(b.baseChange ℝ).equivFun (coefficients A α)‖ ≤
        (((Fintype.card ν : ℝ) + 1) * (J + 1)) *
          Real.exp ((p + 2) ^ 18 + p) / monomialScale T α) ∧
      (∀ α, (b.baseChange ℝ).equivFun (coefficients B α) ∈
        realDenominatorGrid (matrixDenominator (bracketLiftMatrix b e) * m)) ∧
      P' = bchRemove s A P B ∧ lieBCH s (lieBCH s A P') B = P ∧
      coefficients P' 0 = coefficients P 0 ∧
      P' ∈ gradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) ∧
      (∀ α, coefficients P' α ∈ U) ∧
      (∀ α, coefficients (map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) P') α ∈
        (E ⊓ V).baseChange ℝ) ∧
      ∀ d < j, map ((basisGradeProjection (b.baseChange ℝ) w d).restrictScalars ℚ) P' =
        map ((basisGradeProjection (b.baseChange ℝ) w d).restrictScalars ℚ) P := by
  have hPjhom : ∀ α, Finsupp.weight (fun _ : σ => (1 : ℕ)) α ≠ j → coefficients Pj α = 0 := by
    intro α hα
    rw [hPj]
    exact gradedPolynomialSubmodule_projection_homogeneous (b.baseChange ℝ) w (fun _ => 1)
      P hPgraded j α hα
  have h := exists_homogeneous_subspace_corrections_from_derivatives b e f hH hl hj
    hA he hp hrows hcols hHp hlp T hT Pj hPjE hPjhom S R hS hR hsplit hM hbudget hslow hrational
  obtain ⟨m, A, B, hm, hmp, _, _, hAB, hAhom, hBhom, hAnorm, hBgrid, hres⟩ := h
  have hA0 : coefficients A 0 = 0 := hAhom 0 (by simpa using Nat.ne_of_lt hj)
  have hB0 : coefficients B 0 = 0 := hBhom 0 (by simpa using Nat.ne_of_lt hj)
  have hgrades := F.polynomial_bchRemove_grades b w hlayers (E.baseChange ℝ) j hE A P B
    (fun α => (hAB α).1) (fun α => (hAB α).2)
  have hAgraded := homogeneous_mem_gradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ => 1)
    j A hAhom (fun α => hE _ (hAB α).1)
  have hBgraded := homogeneous_mem_gradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ => 1)
    j B hBhom (fun α => hE _ (hAB α).2)
  refine ⟨m, A, B, bchRemove s A P B, hm, hmp, hAB, hAhom, hBhom, hAnorm, hBgrid, rfl,
    bchRemove_factorization F.realification.lowerCentralSeries_eq_bot A P B,
    bchRemove_constant F.realification.lowerCentralSeries_eq_bot A P B hA0 hB0,
    bchRemove_mem_gradedPolynomialSubmodule (b.baseChange ℝ) w hgraded (fun _ => 1) s A P B
      hAgraded hPgraded hBgraded,
    bchRemove_coefficients_mem U s A P B (fun α => hEU _ (hAB α).1) hPU
      (fun α => hEU _ (hAB α).2), ?_, hgrades.2⟩
  intro α
  rw [hgrades.1, ← hPj]
  exact hres α

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.RankBracketFactorizationMonotone
noncomputable section
namespace OAI

section

namespace Erdos3

namespace NilpotentLieFiltration

variable {I L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem refiltered_lieTreeEval_mem (U : LieSubalgebra ℚ F.AssociatedGraded)
    (d : I → ℕ) (v : I → L) (hv : ∀ i, v i ∈ F.gradedRefiltrationLayer U (d i))
    (a : FreeMagma I) : lieTreeEval v a ∈ F.gradedRefiltrationLayer U (lieTreeWeight d a) := by
  induction a using FreeMagma.rec with
  | of i => exact hv i
  | mul a b ha hb => exact F.gradedRefiltrationLayer_lie_mem U ha hb

end NilpotentLieFiltration

namespace RationalFilteredNilmanifold.DegreeRankStructure

open Module

variable {I L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r n : ℕ}
  {D : RationalFilteredNilmanifold L s n} (R : D.DegreeRankStructure r)

theorem refiltered_rank_bracket_frequency (b : Basis (Fin n) ℚ L) (ω : Fin n → ℕ)
    (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (U : LieSubalgebra ℚ D.filtration.AssociatedGraded) (ξ η : L →ₗ[ℚ] ℚ)
    (hξ : ∀ x ∈ U,
      basisGradeProjection (D.filtration.associatedGradedBasis b ω hF) ω s x = x →
        D.filtration.gradedFrequency b ω hF ξ x = 0)
    (hrestrict : ∀ x ∈ R.filtration.layer s r, ξ x = η x)
    (d : I → ℕ) (a : FreeMagma I) (hd : lieTreeWeight d a = s) (hr : a.length = r)
    (v : I → L) (hv : ∀ i, v i ∈ D.filtration.gradedRefiltrationLayer U (d i)) :
    η (lieTreeEval v a) = 0 := by
  have htop : lieTreeEval v a ∈ D.filtration.gradedRefiltrationLayer U s := by
    simpa only [hd] using D.filtration.refiltered_lieTreeEval_mem U d v hv a
  have hleaves (i : I) : v i ∈ R.filtration.layer (d i) 1 := by
    have h := D.filtration.gradedRefiltrationLayer_le U (d i) (hv i)
    rw [← R.associated] at h
    change v i ∈ R.filtration.layer (d i) 0 at h
    rwa [R.filtration.rank_zero_eq_one] at h
  have hrank : lieTreeEval v a ∈ R.filtration.layer s r := by
    simpa only [hd, hr] using R.filtration.lieTreeEval_mem_length v d hleaves a
  rw [← hrestrict _ hrank]
  exact D.filtration.frequency_zero_on_refiltered_top b ω hF U ξ hξ _ htop

end RationalFilteredNilmanifold.DegreeRankStructure

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct

theorem realifyFunctional_sub_apply {V : Type*} [AddCommGroup V] [Module ℚ V]
    (ξ η : V →ₗ[ℚ] ℚ) (x : ℝ ⊗[ℚ] V) :
    realifyFunctional (ξ - η) x = realifyFunctional ξ x - realifyFunctional η x := by
  induction x using TensorProduct.inductionOn with
  | tmul t v => simp only [realifyFunctional_tmul, LinearMap.sub_apply, Rat.cast_sub, mul_sub]
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    ring

theorem realifyFunctional_eq_on_submodule {V : Type*} [AddCommGroup V] [Module ℚ V]
    (P : Submodule ℚ V) (ξ η : V →ₗ[ℚ] ℚ) (h : ∀ x ∈ P, ξ x = η x)
    (x : ℝ ⊗[ℚ] V) (hx : x ∈ P.baseChange ℝ) :
    realifyFunctional ξ x = realifyFunctional η x := by
  have hker : P ≤ LinearMap.ker (ξ - η) := by
    intro y hy
    change ξ y - η y = 0
    exact sub_eq_zero.mpr (h y hy)
  have hz := (mem_realified_frequency_kernel_iff (ξ - η) x).mp (Submodule.baseChange_mono ℝ hker hx)
  rw [realifyFunctional_sub_apply] at hz
  exact sub_eq_zero.mp hz

namespace NilpotentLieFiltration

variable {I L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem real_refiltered_lieTreeEval_mem (U : LieSubalgebra ℚ F.AssociatedGraded)
    (d : I → ℕ) (v : I → ℝ ⊗[ℚ] L) (hv : ∀ i, v i ∈ F.realGradedRefiltrationLayer U (d i))
    (a : FreeMagma I) : lieTreeEval v a ∈ F.realGradedRefiltrationLayer U (lieTreeWeight d a) := by
  induction a using FreeMagma.rec with
  | of i => exact hv i
  | mul a b ha hb => exact F.realGradedRefiltrationLayer_lie_mem U ha hb

end NilpotentLieFiltration

namespace RationalFilteredNilmanifold.DegreeRankStructure

open Module

variable {I L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r n : ℕ}
  {D : RationalFilteredNilmanifold L s n} (R : D.DegreeRankStructure r)

theorem real_refiltered_rank_bracket_frequency (b : Basis (Fin n) ℚ L) (ω : Fin n → ℕ)
    (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (U : LieSubalgebra ℚ D.filtration.AssociatedGraded) (ξ η : L →ₗ[ℚ] ℚ)
    (hξ : ∀ x ∈ U,
      basisGradeProjection (D.filtration.associatedGradedBasis b ω hF) ω s x = x →
        D.filtration.gradedFrequency b ω hF ξ x = 0)
    (hrestrict : ∀ x ∈ R.filtration.layer s r, ξ x = η x)
    (d : I → ℕ) (a : FreeMagma I) (hd : lieTreeWeight d a = s) (hr : a.length = r)
    (v : I → ℝ ⊗[ℚ] L) (hv : ∀ i, v i ∈ D.filtration.realGradedRefiltrationLayer U (d i)) :
    realifyFunctional η (lieTreeEval v a) = 0 := by
  have htop : lieTreeEval v a ∈ D.filtration.realGradedRefiltrationLayer U s := by
    simpa only [hd] using D.filtration.real_refiltered_lieTreeEval_mem U d v hv a
  have hleaves (i : I) : v i ∈ R.filtration.realification.layer (d i) 1 := by
    have h : v i ∈ D.filtration.realification.layer (d i) :=
      D.filtration.realGradedRefiltrationLayer_le U (d i) (hv i)
    rw [← R.real_associated] at h
    change v i ∈ R.filtration.realification.layer (d i) 0 at h
    rwa [R.filtration.realification.rank_zero_eq_one] at h
  have hrank : lieTreeEval v a ∈ (R.filtration.layer s r).baseChange ℝ := by
    have h : lieTreeEval v a ∈ R.filtration.realification.layer s r := by
      simpa only [hd, hr] using R.filtration.realification.lieTreeEval_mem_length v d hleaves a
    exact h
  rw [← realifyFunctional_eq_on_submodule (R.filtration.layer s r) ξ η hrestrict _ hrank]
  exact D.filtration.real_frequency_zero_on_refiltered_top b ω hF U ξ hξ _ htop

end RationalFilteredNilmanifold.DegreeRankStructure

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold.DegreeRankStructure

open Module
open scoped TensorProduct

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r n : ℕ}
  {D : RationalFilteredNilmanifold L s n} (R : D.DegreeRankStructure r)

def ControlledRankBracketFactorization (_R : D.DegreeRankStructure r) (ω : Fin n → ℕ)
    (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
    (η : L →ₗ[ℚ] ℚ) (T : σ → ℝ)
    (X : D.filtration.RealPolynomialSymbolGroup (fun _ : σ => 1)) (p : ℝ) : Prop :=
  ∃ (m : ℕ) (A P B : D.filtration.RealPolynomialSymbolGroup (fun _ : σ => 1))
    (U : LieSubalgebra ℚ D.filtration.AssociatedGraded) (v : Fin n → D.filtration.AssociatedGraded),
    0 < m ∧ (m : ℝ) ≤ Real.exp p ∧ A * P * B = X ∧
    D.filtration.SymbolSlowBound D.basis ω hF (fun _ => 1) T (Real.exp p) A ∧
    D.filtration.SymbolRationalGrid D.basis ω hF (fun _ => 1) m B ∧
    Submodule.span ℚ (Set.range v) = U.toSubmodule ∧
    BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis ω hF) ω U.toSubmodule ∧
    (∀ i j, rationalLogHeight ((D.filtration.associatedGradedBasis D.basis ω hF).repr (v i) j) ≤ p) ∧
    (∀ (k : ℕ) (d : Fin k → ℕ) (a : FreeMagma (Fin k)),
      lieTreeWeight d a = s → a.length = r →
      ∀ u : Fin k → ℝ ⊗[ℚ] L,
        (∀ i, u i ∈ D.filtration.realGradedRefiltrationLayer U (d i)) →
        realifyFunctional η (lieTreeEval u a) = 0) ∧
    P.coord ∈ realificationLieSubalgebra (D.filtration.symbolPointwiseSubalgebra D.basis ω hF (fun _ => 1) U)

theorem controlledRankBracketFactorization_of_frequency_restriction (ω : Fin n → ℕ)
    (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
    (ξ η : L →ₗ[ℚ] ℚ) (T : σ → ℝ)
    (X : D.filtration.RealPolynomialSymbolGroup (fun _ : σ => 1)) (p : ℝ)
    (h : D.filtration.ControlledSymbolFactorization D.basis ω hF ξ T X p)
    (hrestrict : ∀ x ∈ R.filtration.layer s r, ξ x = η x) :
    R.ControlledRankBracketFactorization ω hF η T X p := by
  obtain ⟨m, A, P, B, U, v, hm, hmp, hprod, hA, hB, hv, hU, hheight, hξ, hP⟩ := h
  refine ⟨m, A, P, B, U, v, hm, hmp, hprod, hA, hB, hv, hU, hheight, ?_, hP⟩
  intro k d a hd hr u hu
  exact R.real_refiltered_rank_bracket_frequency D.basis ω hF U ξ η hξ hrestrict d a hd hr u hu

end Erdos3.RationalFilteredNilmanifold.DegreeRankStructure

end

section

namespace Erdos3.RationalFilteredNilmanifold.DegreeRankStructure

open Module
open scoped TensorProduct

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r n : ℕ}
  {D : RationalFilteredNilmanifold L s n} (R : D.DegreeRankStructure r)
  (ω : Fin n → ℕ)
  (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))

theorem ControlledRankBracketFactorization.exists_in {η : L →ₗ[ℚ] ℚ} {T : σ → ℝ}
    {X : D.filtration.RealPolynomialSymbolGroup (fun _ : σ => 1)} {p : ℝ}
    (h : R.ControlledRankBracketFactorization ω hF η T X p) :
    ∃ (l : ℕ) (U : LieSubalgebra ℚ D.filtration.AssociatedGraded)
      (v : Fin n → D.filtration.AssociatedGraded),
      0 < l ∧ (l : ℝ) ≤ Real.exp p ∧ Submodule.span ℚ (Set.range v) = U.toSubmodule ∧
      BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis ω hF) ω U.toSubmodule ∧
      (∀ i j, rationalLogHeight ((D.filtration.associatedGradedBasis D.basis ω hF).repr (v i) j) ≤ p) ∧
      (∀ (k : ℕ) (d : Fin k → ℕ) (a : FreeMagma (Fin k)),
        lieTreeWeight d a = s → a.length = r → ∀ u : Fin k → ℝ ⊗[ℚ] L,
        (∀ i, u i ∈ D.filtration.realGradedRefiltrationLayer U (d i)) →
        realifyFunctional η (lieTreeEval u a) = 0) ∧
      D.filtration.SymbolFactorizationIn D.basis ω hF T X p l U := by
  obtain ⟨l, A, P, B, U, v, hl, hlp, hprod, hA, hB, hv, hU, hh, hker, hP⟩ := h
  exact ⟨l, U, v, hl, hlp, hv, hU, hh, hker, A, P, B, hprod, hA, hB, hP⟩

end Erdos3.RationalFilteredNilmanifold.DegreeRankStructure

end

section

namespace Erdos3.RationalFilteredNilmanifold.DegreeRankStructure

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r n : ℕ}
  {D : RationalFilteredNilmanifold L s n} (R : D.DegreeRankStructure r)
  (ω : Fin n → ℕ)
  (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))

theorem ControlledRankBracketFactorization.mono {η : L →ₗ[ℚ] ℚ} {T : σ → ℝ}
    {X : D.filtration.RealPolynomialSymbolGroup (fun _ : σ => 1)} {p q : ℝ}
    (h : R.ControlledRankBracketFactorization ω hF η T X p) (hpq : p ≤ q)
    (hT : ∀ i, 0 < T i) : R.ControlledRankBracketFactorization ω hF η T X q := by
  obtain ⟨m, A, P, B, U, v, hm, hmp, hprod, hA, hB, hv, hU, hh, hη, hP⟩ := h
  exact ⟨m, A, P, B, U, v, hm, hmp.trans (Real.exp_le_exp.mpr hpq), hprod,
    D.filtration.symbolSlowBound_mono D.basis ω hF (fun _ => 1) T hT
      (Real.exp_le_exp.mpr hpq) A hA,
    hB, hv, hU, (fun i j => (hh i j).trans hpq), hη, hP⟩

end Erdos3.RationalFilteredNilmanifold.DegreeRankStructure

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.LatticeCoordinateResidueFourier
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Matrix

theorem rectangularGridCharacter_zmod {I : Type*} [Fintype I]
    (M : ℕ) [NeZero M] (k : I → Fin M) (x : I → ℤ) :
    rectangularGridCharacter M k x = CircleFourier.character
      (ZMod.toAddCircle (∑ i, ((k i).val : ZMod M) * (x i : ZMod M))) := by
  rw [map_sum, CircleFourier.character_fintype_sum]
  rfl

noncomputable def pullbackResidueFrequency {I J : Type*} [Fintype I]
    (A : Matrix I J ℤ) (M : ℕ) [NeZero M] (k : I → Fin M) (j : J) : Fin M :=
  ⟨(∑ i, ((k i).val : ZMod M) * (A i j : ZMod M)).val, ZMod.val_lt _⟩

theorem pullbackResidueFrequency_cast {I J : Type*} [Fintype I]
    (A : Matrix I J ℤ) (M : ℕ) [NeZero M] (k : I → Fin M) (j : J) :
    ((pullbackResidueFrequency A M k j).val : ZMod M) =
      ∑ i, ((k i).val : ZMod M) * (A i j : ZMod M) := ZMod.natCast_zmod_val _

theorem pullbackResidueFrequency_normalized_bounds {I J : Type*} [Fintype I]
    (A : Matrix I J ℤ) (M : ℕ) [NeZero M] (k : I → Fin M) (j : J) :
    0 ≤ ((pullbackResidueFrequency A M k j).val : ℝ) / M ∧
      ((pullbackResidueFrequency A M k j).val : ℝ) / M < 1 := by
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  refine ⟨div_nonneg (Nat.cast_nonneg _) hM.le, (div_lt_one hM).mpr ?_⟩
  exact_mod_cast (pullbackResidueFrequency A M k j).isLt

theorem rectangularGridCharacter_mulVec {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℤ) (M : ℕ) [NeZero M] (k : I → Fin M) (x : J → ℤ) :
    rectangularGridCharacter M k (A *ᵥ x) =
      rectangularGridCharacter M (pullbackResidueFrequency A M k) x := by
  rw [rectangularGridCharacter_zmod, rectangularGridCharacter_zmod]
  apply congrArg CircleFourier.character
  apply congrArg ZMod.toAddCircle
  simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul,
    pullbackResidueFrequency_cast, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem exists_integerMap_character_frequency {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq J] (f : (J → ℤ) →ₗ[ℤ] (I → ℤ)) (M : ℕ) [NeZero M] (k : I → Fin M) :
    ∃ ell : J → Fin M, ∀ x, rectangularGridCharacter M k (f x) = rectangularGridCharacter M ell x := by
  refine ⟨pullbackResidueFrequency (LinearMap.toMatrix' f) M k, ?_⟩
  intro x
  rw [← LinearMap.toMatrix'_mulVec f x]
  exact rectangularGridCharacter_mulVec _ M k x

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

def residueGridRepresentative {I : Type*} (M : ℕ) (r : I → ZMod M) : I → ℤ :=
  fun i => (r i).val

theorem integerGridResidue_representative {I : Type*} (M : ℕ) [NeZero M] (r : I → ZMod M) :
    integerGridResidue M (residueGridRepresentative M r) = r := by
  funext i
  change (((r i).val : ℤ) : ZMod M) = r i
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val]

noncomputable def residueFunctionCoefficient {I : Type*} [Fintype I] [DecidableEq I]
    (M : ℕ) [NeZero M] (F : (I → ZMod M) → ℂ) (k : I → Fin M) : ℂ :=
  𝔼 r, F r * star (rectangularGridCharacter M k (residueGridRepresentative M r))

theorem residueFunctionCoefficient_norm_le {I : Type*} [Fintype I] [DecidableEq I]
    (M : ℕ) [NeZero M] (F : (I → ZMod M) → ℂ) (hF : ∀ r, ‖F r‖ ≤ 1) (k : I → Fin M) :
    ‖residueFunctionCoefficient M F k‖ ≤ 1 := by
  unfold residueFunctionCoefficient
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  apply Finset.expect_le Finset.univ_nonempty
  intro r _
  simpa only [norm_mul, norm_star, rectangularGridCharacter_norm, mul_one] using hF r

theorem residueFunctionCoefficient_mass_le {I : Type*} [Fintype I] [DecidableEq I]
    (M : ℕ) [NeZero M] (F : (I → ZMod M) → ℂ) (hF : ∀ r, ‖F r‖ ≤ 1) :
    (∑ k : I → Fin M, ‖residueFunctionCoefficient M F k‖) ≤ (M : ℝ) ^ Fintype.card I := by
  calc
    _ ≤ ∑ _k : I → Fin M, (1 : ℝ) := Finset.sum_le_sum
      (fun k _ => residueFunctionCoefficient_norm_le M F hF k)
    _ = _ := by simp

theorem residueFunctionFourier_inversion {I : Type*} [Fintype I] [DecidableEq I]
    (M : ℕ) [NeZero M] (F : (I → ZMod M) → ℂ) (x : I → ℤ) :
    (∑ k : I → Fin M, residueFunctionCoefficient M F k * rectangularGridCharacter M k x) =
      F (integerGridResidue M x) := by
  classical
  calc
    _ = 𝔼 r : I → ZMod M, F r *
        (∑ k : I → Fin M, rectangularGridCharacter M k x *
          star (rectangularGridCharacter M k (residueGridRepresentative M r))) := by
      simp only [residueFunctionCoefficient, Finset.expect_mul]
      rw [← Finset.expect_sum_comm]
      apply Finset.expect_congr rfl
      intro r _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = 𝔼 r : I → ZMod M, if integerGridResidue M x = r then
        (M : ℂ) ^ Fintype.card I * F (integerGridResidue M x) else 0 := by
      apply Finset.expect_congr rfl
      intro r _
      rw [rectangularGridCharacter_orthogonality, integerGridResidue_representative]
      by_cases hr : integerGridResidue M x = r
      · rw [← hr]
        simp [mul_comm]
      · simp [hr]
    _ = _ := by
      have hM : (M : ℂ) ^ Fintype.card I ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne M))
      rw [Fintype.expect_eq_sum_div_card]
      simp [hM]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Matrix Classical

theorem integerMap_residue_fourier_expansion {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] (f : (J → ℤ) →ₗ[ℤ] (I → ℤ)) (M : ℕ) [NeZero M]
    (F : (I → ZMod M) → ℂ) (hF : ∀ r, ‖F r‖ ≤ 1) :
    ∃ (c : (I → Fin M) → ℂ) (ell : (I → Fin M) → J → Fin M),
      (∀ k, ‖c k‖ ≤ 1) ∧
      (∑ k, ‖c k‖) ≤ (M : ℝ) ^ Fintype.card I ∧
      (∀ k j, 0 ≤ ((ell k j).val : ℝ) / M ∧ ((ell k j).val : ℝ) / M < 1) ∧
      ∀ x, F (integerResidueMap I M (f x)) =
        ∑ k, c k * CircleFourier.character
          ((∑ j, (((ell k j).val : ℝ) / M) * (x j : ℝ) : ℝ) : CircleFourier.Circle) := by
  refine ⟨residueFunctionCoefficient M F, pullbackResidueFrequency (LinearMap.toMatrix' f) M,
    residueFunctionCoefficient_norm_le M F hF, residueFunctionCoefficient_mass_le M F hF, ?_, ?_⟩
  · exact fun k j => pullbackResidueFrequency_normalized_bounds _ M k j
  · intro x
    calc
      _ = ∑ k, residueFunctionCoefficient M F k * rectangularGridCharacter M k (f x) :=
        (residueFunctionFourier_inversion M F (f x)).symm
      _ = ∑ k, residueFunctionCoefficient M F k *
          rectangularGridCharacter M (pullbackResidueFrequency (LinearMap.toMatrix' f) M k) x := by
        apply Finset.sum_congr rfl
        intro k _
        rw [← LinearMap.toMatrix'_mulVec f x, rectangularGridCharacter_mulVec]
      _ = _ := by simp only [rectangularGridCharacter_eq]

end Erdos3

end

section

namespace Erdos3

open Module Submodule
open scoped BigOperators Classical

theorem latticeCoordinate_residue_fourier_expansion {D I J : Type*}
    [Fintype D] [DecidableEq D] [Fintype I] [Fintype J]
    (W : Submodule ℝ (EuclideanSpace ℝ D))
    (bW : Basis I ℤ (latticeSection (standardEuclideanLattice D) W))
    (bP : Basis J ℝ Wᗮ) (hP : span ℤ (Set.range bP) = projectedIntegerLattice W)
    (M : ℕ) [NeZero M] (F : (J ⊕ I → ZMod M) → ℂ) (hF : ∀ r, ‖F r‖ ≤ 1) :
    ∃ (c : ((J ⊕ I) → Fin M) → ℂ) (ell : ((J ⊕ I) → Fin M) → D → Fin M),
      (∀ k, ‖c k‖ ≤ 1) ∧
      (∑ k, ‖c k‖) ≤ (M : ℝ) ^ Fintype.card (J ⊕ I) ∧
      (∀ k j, 0 ≤ ((ell k j).val : ℝ) / M ∧ ((ell k j).val : ℝ) / M < 1) ∧
      ∀ β, F (integerResidueMap (J ⊕ I) M (standardLatticeCoordinates W bW bP hP β)) =
        ∑ k, c k * CircleFourier.character
          ((∑ j, (((ell k j).val : ℝ) / M) * (β j : ℝ) : ℝ) : CircleFourier.Circle) :=
  integerMap_residue_fourier_expansion (standardLatticeCoordinates W bW bP hP).toLinearMap M F hF

theorem latticeCoordinate_congruence_fourier_expansion {D I J : Type*}
    [Fintype D] [DecidableEq D] [Fintype I] [Fintype J]
    (W : Submodule ℝ (EuclideanSpace ℝ D))
    (bW : Basis I ℤ (latticeSection (standardEuclideanLattice D) W))
    (bP : Basis J ℝ Wᗮ) (hP : span ℤ (Set.range bP) = projectedIntegerLattice W)
    (M : ℕ) [NeZero M] (Good : (J ⊕ I → ZMod M) → Prop) [DecidablePred Good] :
    ∃ (c : ((J ⊕ I) → Fin M) → ℂ) (ell : ((J ⊕ I) → Fin M) → D → Fin M),
      (∑ k, ‖c k‖) ≤ (M : ℝ) ^ Fintype.card (J ⊕ I) ∧
      (∀ k j, 0 ≤ ((ell k j).val : ℝ) / M ∧ ((ell k j).val : ℝ) / M < 1) ∧
      ∀ β, (if Good (integerResidueMap (J ⊕ I) M (standardLatticeCoordinates W bW bP hP β))
        then (1 : ℂ) else 0) =
        ∑ k, c k * CircleFourier.character
          ((∑ j, (((ell k j).val : ℝ) / M) * (β j : ℝ) : ℝ) : CircleFourier.Circle) := by
  obtain ⟨c, ell, _, hc, he, h⟩ := latticeCoordinate_residue_fourier_expansion W bW bP hP M
    (fun r => if Good r then (1 : ℂ) else 0) (by intro r; split <;> simp)
  exact ⟨c, ell, hc, he, h⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedResidueLabelCount
noncomputable section
namespace OAI

section

namespace Erdos3

open Module Submodule
open scoped BigOperators Classical

theorem standardLatticeCoordinates_card {D I J : Type*}
    [Fintype D] [Fintype I] [Fintype J]
    (W : Submodule ℝ (EuclideanSpace ℝ D))
    (bW : Basis I ℤ (latticeSection (standardEuclideanLattice D) W))
    (bP : Basis J ℝ Wᗮ) (hP : span ℤ (Set.range bP) = projectedIntegerLattice W) :
    Fintype.card (J ⊕ I) = Fintype.card D := by
  simpa only [Module.finrank_fintype_fun_eq_card] using
    (standardLatticeCoordinates W bW bP hP).finrank_eq.symm

theorem latticeCoordinate_frequency_count {D I J : Type*}
    [Fintype D] [Fintype I] [Fintype J]
    (W : Submodule ℝ (EuclideanSpace ℝ D))
    (bW : Basis I ℤ (latticeSection (standardEuclideanLattice D) W))
    (bP : Basis J ℝ Wᗮ) (hP : span ℤ (Set.range bP) = projectedIntegerLattice W) (M : ℕ) :
    Fintype.card ((J ⊕ I) → Fin M) = M ^ Fintype.card D := by
  rw [Fintype.card_fun, Fintype.card_fin, standardLatticeCoordinates_card W bW bP hP]

theorem latticeCoordinate_congruence_fourier_ambient_bound {D I J : Type*}
    [Fintype D] [DecidableEq D] [Fintype I] [Fintype J]
    (W : Submodule ℝ (EuclideanSpace ℝ D))
    (bW : Basis I ℤ (latticeSection (standardEuclideanLattice D) W))
    (bP : Basis J ℝ Wᗮ) (hP : span ℤ (Set.range bP) = projectedIntegerLattice W)
    (M : ℕ) [NeZero M] (Good : (J ⊕ I → ZMod M) → Prop) [DecidablePred Good] :
    ∃ (c : ((J ⊕ I) → Fin M) → ℂ) (ell : ((J ⊕ I) → Fin M) → D → Fin M),
      (∑ k, ‖c k‖) ≤ (M : ℝ) ^ Fintype.card D ∧
      (∀ k j, 0 ≤ ((ell k j).val : ℝ) / M ∧ ((ell k j).val : ℝ) / M < 1) ∧
      ∀ β, (if Good (integerResidueMap (J ⊕ I) M (standardLatticeCoordinates W bW bP hP β))
        then (1 : ℂ) else 0) =
        ∑ k, c k * CircleFourier.character
          ((∑ j, (((ell k j).val : ℝ) / M) * (β j : ℝ) : ℝ) : CircleFourier.Circle) := by
  simpa only [standardLatticeCoordinates_card W bW bP hP] using
    latticeCoordinate_congruence_fourier_expansion W bW bP hP M Good

end Erdos3

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule
open scoped BigOperators Classical

variable {m : ℕ} {n : Fin m → ℕ}
variable {J E : Fin m → Type*} [∀ j, Fintype (J j)] [∀ j, Fintype (E j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

include hb bW in
theorem allocatedResidueLabel_card (period : ℕ) [NeZero period] :
    Fintype.card ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)) =
      period ^ (∑ j, Fintype.card (J j)) := by
  have hc (j) : n j + Fintype.card (E j) = Fintype.card (J j) := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using
      standardLatticeCoordinates_card (euclideanSubspace (U j)) (bW j) (b j) (hb j)
  simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.prod_mul_distrib]
  simp_rw [← pow_add, hc]
  exact Finset.prod_pow_eq_pow_sum _ _ _

include hb bW in
theorem allocatedResidueLabels_le_exp {S : Type*} [Fintype S]
    (period : ℕ) [NeZero period] {P : ℝ} (hperiod : (period : ℝ) ≤ Real.exp P) :
    (Fintype.card ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)) : ℝ) ^ Fintype.card S ≤
      Real.exp (Fintype.card S * ((∑ j, Fintype.card (J j) : ℕ) * P)) := by
  rw [allocatedResidueLabel_card U b hb bW, Nat.cast_pow, Real.exp_nat_mul, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hperiod _) _

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.WeightedModerateIntegerApproximation
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal Classical

theorem weightedCube_integer_density_approximation {B I : Type*}
    [Fintype B] [Nonempty B] [DecidableEq B] [Fintype I] [DecidableEq I]
    {n K : ℕ} [NeZero K] (s : B → Fin (n + 1) → NormalizedScalarCubeSource I)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U V D E ε : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hD : 0 ≤ D) (hE : 0 ≤ E) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h : ∀ b j, ScalarCubePrimitiveBudget (s b j) A U)
    (hupper : ∀ b, (∏ j, ((s b j).length : ℝ)) ≤ V * K)
    (hlower : ∀ b, (K : ℝ) ≤ D * ∏ j, ((s b j).length : ℝ))
    (p : ℕ) (hpower : ∀ b j, (K : ℝ) ≤ E * ((s b j).length : ℝ) ^ p)
    (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n + 1)
    (hB : uniformSpectrumBlockCount n J.card (p * J.card) ≤ Fintype.card B) :
    let R := blockTorusFactor (Fintype.card I) (n + 1) (Fintype.card B) V
    let ζ := uniformBlockRetainedBias n J.card (p * J.card) U ((R : ℝ) * D) (((R : ℝ) * E) ^ J.card) ε
    ∃ S : Finset (J → Fin (R * K)),
      (S.card : ℝ) ≤ uniformSpectrumSizeConstant n J.card (p * J.card)
        U ((R : ℝ) * D) (((R : ℝ) * E) ^ J.card) /
          ε ^ max (majorArcSpectrumExponent n J.card) (majorArcLengthExponent n * (p * J.card)) ∧
      (∑ k, ‖∏ b, weightedCubeGridCoefficient (s b) (R * K) J k‖) ≤
        uniformSpectrumAbsoluteCap n J.card (p * J.card) U ((R : ℝ) * D) (((R : ℝ) * E) ^ J.card) ∧
      (∀ k ∈ S, ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ uniformCharacterDenominatorBound n J.card (p * J.card)
        U ((R : ℝ) * D) (((R : ℝ) * E) ^ J.card) ζ ∧
        ∃ (a : J → ℤ) (ξ : J → ℝ),
          (∀ T, |ξ T| ≤ 2 * majorArcCoverConstant n J.card U ((R : ℝ) * D) / ζ ^ majorArcCoverExponent n J.card) ∧
          ∀ T, ((k T).val : ℝ) / (R * K) = (a T : ℝ) / d + ξ T / K) ∧
      ∀ shift z : J → ℤ,
        (∀ T, |(z T : ℝ) - shift T| ≤ blockJetScaleBound (Fintype.card I) (n + 1) (Fintype.card B) V * K) →
        ‖(((K : ℝ) ^ J.card * finiteImageMass (weightedCubeIntegerSource s)
            (weightedCubeIntegerJetSum s J shift) z : ℝ) : ℂ) -
          weightedCubeGridApproximation s K (R * K) J shift z S‖ ≤ ε := by
  let R := blockTorusFactor (Fintype.card I) (n + 1) (Fintype.card B) V
  have hK : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  have hR : 0 < R := blockTorusFactor_pos _ _ _ _
  obtain ⟨m, hm, hmin, hsize⟩ := exists_scaled_grid_minimum
    (fun x : B × Fin (n + 1) => (s x.1 x.2).length)
    (fun x => (s x.1 x.2).length_pos) (R := R) p J.card (fun x => hpower x.1 x.2)
  have hVD : 0 ≤ (R : ℝ) * D := by positivity
  have hWE : 0 ≤ ((R : ℝ) * E) ^ J.card := by positivity
  have hscale (b : B) : ((R * K : ℕ) : ℝ) / ∏ j, ((s b j).length : ℝ) ≤ (R : ℝ) * D := by
    have hp : 0 < ∏ j, ((s b j).length : ℝ) :=
      Finset.prod_pos (fun j _ => by exact_mod_cast (s b j).length_pos)
    simpa only [Nat.cast_mul] using scaled_grid_volume_bound (Nat.cast_nonneg R) hp (hlower b)
  let ζ := uniformBlockRetainedBias n J.card (p * J.card) U ((R : ℝ) * D) (((R : ℝ) * E) ^ J.card) ε
  let S := uniformBlockSpectrumCover J (R * K) n U ((R : ℝ) * D) (m : ℝ) ζ
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · simpa only [S, ζ, Fintype.card_coe] using uniformBlockSpectrumCover_polynomial_card
      J (R * K) n (p * J.card) hU hVD hWE (Nat.cast_nonneg m) hε hε1
      (by simpa only [Fintype.card_coe] using hsize)
  · exact weightedCube_uniform_absolute_cap s A hA hU hVD hWE (Nat.cast_nonneg m) h
      (fun b j => by exact_mod_cast hmin (b, j)) (R * K) (p * J.card) (Nat.mul_pos hR hK) J hJ hB hsize hscale
  · intro k hk
    obtain ⟨hζ, hζ1, _⟩ := uniformBlockRetainedBias_spec n J.card (p * J.card) hU hWE hε
    obtain ⟨d, hd, hdb, a, ξ, hξ, he⟩ := uniformBlockSpectrumCover_character (Nat.mul_pos hR hK)
      n (p * J.card) hU hVD hWE (Nat.cast_nonneg m) hζ hζ1
      (by simpa only [Fintype.card_coe] using hsize) k hk
    obtain ⟨ρ, hρ, hρe⟩ := grid_character_rescale hR k a ξ hξ (by simpa only [Nat.cast_mul] using he)
    refine ⟨d, hd, ?_, a, ρ, ?_, hρe⟩
    · simpa only [Fintype.card_coe] using hdb
    · simpa only [Fintype.card_coe] using hρ
  · have hd := (weightedCube_uniform_grid_density s A hA hU hVD hWE (Nat.cast_nonneg m) hε h
      (fun b j => by exact_mod_cast hmin (b, j)) K (R * K) (p * J.card) J hJ hB hsize hscale).2
    intro shift z hz
    have he : integerGridDensity (weightedCubeIntegerSource s) (weightedCubeIntegerJetSum s J shift)
        K (R * K) z = (K : ℝ) ^ J.card * finiteImageMass (weightedCubeIntegerSource s)
          (weightedCubeIntegerJetSum s J shift) z := by
      unfold integerGridDensity
      rw [weightedCube_grid_mass_eq_torus s hV hK hupper J hJ shift z hz, Fintype.card_coe]
    have ht := hd shift z
    rw [he] at ht
    apply ht.trans
    have hf := grid_scale_factor_le_one R K J.card hR hK
    have hh := mul_le_mul_of_nonneg_right hf hε.le
    simpa only [Nat.cast_mul, one_mul] using hh

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical

theorem weightedModerate_integer_density_approximation {B I : Type*}
    [Fintype B] [Nonempty B] [DecidableEq B] [Fintype I] [DecidableEq I]
    {n K : ℕ} [NeZero K] (c : B → NormalizedScalarCubeSource Empty)
    (s : B → Fin n → NormalizedScalarCubeSource I) (offset : B → ℤ)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U V D E ε : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hD : 0 ≤ D) (hE : 0 ≤ E) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hc : ∀ b, ScalarCubePrimitiveBudget (c b) A U)
    (h : ∀ b j, ScalarCubePrimitiveBudget (s b j) A U)
    (hupper : ∀ b, (|(offset b : ℝ)| + (c b).length) * (∏ j, ((s b j).length : ℝ)) ≤ V * K)
    (hlower : ∀ b, (K : ℝ) ≤ D * ((c b).length * ∏ j, ((s b j).length : ℝ)))
    (p : ℕ) (hpower : ∀ b j, (K : ℝ) ≤ E * ((s b j).length : ℝ) ^ p)
    (hcpower : ∀ b, (K : ℝ) ≤ E * ((c b).length : ℝ) ^ p)
    (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n)
    (hB : uniformSpectrumBlockCount n J.card (p * J.card) ≤ Fintype.card B) :
    let R := blockTorusFactor (Fintype.card I) n (Fintype.card B) V
    let ζ := uniformBlockRetainedBias n J.card (p * J.card) U ((R : ℝ) * D) (((R : ℝ) * E) ^ J.card) ε
    ∃ S : Finset (J → Fin (R * K)),
      (S.card : ℝ) ≤ uniformSpectrumSizeConstant n J.card (p * J.card)
        U ((R : ℝ) * D) (((R : ℝ) * E) ^ J.card) /
          ε ^ max (majorArcSpectrumExponent n J.card) (majorArcLengthExponent n * (p * J.card)) ∧
      (∑ k, ‖∏ b, weightedModerateGridCoefficient (c b) (s b) (offset b : ℝ) (R * K) J k‖) ≤
        uniformSpectrumAbsoluteCap n J.card (p * J.card) U ((R : ℝ) * D) (((R : ℝ) * E) ^ J.card) ∧
      (∀ k ∈ S, ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ uniformCharacterDenominatorBound n J.card (p * J.card)
        U ((R : ℝ) * D) (((R : ℝ) * E) ^ J.card) ζ ∧
        ∃ (a : J → ℤ) (ξ : J → ℝ),
          (∀ T, |ξ T| ≤ 2 * majorArcCoverConstant n J.card U ((R : ℝ) * D) / ζ ^ majorArcCoverExponent n J.card) ∧
          ∀ T, ((k T).val : ℝ) / (R * K) = (a T : ℝ) / d + ξ T / K) ∧
      ∀ shift z : J → ℤ,
        (∀ T, |(z T : ℝ) - shift T| ≤ blockJetScaleBound (Fintype.card I) n (Fintype.card B) V * K) →
        ‖(((K : ℝ) ^ J.card * finiteImageMass (weightedModerateIntegerProductSource c s)
            (weightedModerateIntegerJetSum c s J offset shift) z : ℝ) : ℂ) -
          weightedModerateGridApproximation c s K (R * K) J offset shift z S‖ ≤ ε := by
  let R := blockTorusFactor (Fintype.card I) n (Fintype.card B) V
  have hK : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  have hR : 0 < R := blockTorusFactor_pos _ _ _ _
  let length (x : B × Option (Fin n)) : ℕ := x.2.elim (c x.1).length (fun j => (s x.1 j).length)
  have hpos (x : B × Option (Fin n)) : 0 < length x := by
    rcases x with ⟨b, _ | j⟩
    · exact (c b).length_pos
    · exact (s b j).length_pos
  have hpow (x : B × Option (Fin n)) : (K : ℝ) ≤ E * (length x : ℝ) ^ p := by
    rcases x with ⟨b, _ | j⟩
    · exact hcpower b
    · exact hpower b j
  obtain ⟨m, hm, hmin, hsize⟩ := exists_scaled_grid_minimum length hpos (R := R) p J.card hpow
  have hVD : 0 ≤ (R : ℝ) * D := by positivity
  have hWE : 0 ≤ ((R : ℝ) * E) ^ J.card := by positivity
  have hscale (b : B) : ((R * K : ℕ) : ℝ) /
      ((((c b).modulus none : ℝ) * (c b).length) * ∏ j, ((s b j).length : ℝ)) ≤ (R : ℝ) * D := by
    have hp : 0 < (((c b).modulus none : ℝ) * (c b).length) * ∏ j, ((s b j).length : ℝ) := by
      apply mul_pos
      · exact mul_pos (by exact_mod_cast (c b).modulus_pos none) (by exact_mod_cast (c b).length_pos)
      · exact Finset.prod_pos (fun j _ => by exact_mod_cast (s b j).length_pos)
    simpa only [Nat.cast_mul] using scaled_grid_volume_bound (Nat.cast_nonneg R) hp
      (weightedModerate_physical_volume_lower (c b) (s b) hD (hlower b))
  let ζ := uniformBlockRetainedBias n J.card (p * J.card) U ((R : ℝ) * D) (((R : ℝ) * E) ^ J.card) ε
  let S := uniformBlockSpectrumCover J (R * K) n U ((R : ℝ) * D) (m : ℝ) ζ
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · simpa only [S, ζ, Fintype.card_coe] using uniformBlockSpectrumCover_polynomial_card
      J (R * K) n (p * J.card) hU hVD hWE (Nat.cast_nonneg m) hε hε1
      (by simpa only [Fintype.card_coe] using hsize)
  · exact weightedModerate_uniform_absolute_cap c s (fun b => (offset b : ℝ)) A hA hU hVD hWE
      (Nat.cast_nonneg m) hc h (fun b => by exact_mod_cast hmin (b, none))
      (fun b j => by exact_mod_cast hmin (b, some j)) (R * K) (p * J.card) (Nat.mul_pos hR hK)
      J hJ hB hsize hscale
  · intro k hk
    obtain ⟨hζ, hζ1, _⟩ := uniformBlockRetainedBias_spec n J.card (p * J.card) hU hWE hε
    obtain ⟨d, hd, hdb, a, ξ, hξ, he⟩ := uniformBlockSpectrumCover_character (Nat.mul_pos hR hK)
      n (p * J.card) hU hVD hWE (Nat.cast_nonneg m) hζ hζ1
      (by simpa only [Fintype.card_coe] using hsize) k hk
    obtain ⟨ρ, hρ, hρe⟩ := grid_character_rescale hR k a ξ hξ (by simpa only [Nat.cast_mul] using he)
    refine ⟨d, hd, ?_, a, ρ, ?_, hρe⟩
    · simpa only [Fintype.card_coe] using hdb
    · simpa only [Fintype.card_coe] using hρ
  · have hd := (weightedModerate_uniform_grid_density c s offset A hA hU hVD hWE (Nat.cast_nonneg m)
      hε hc h (fun b => by exact_mod_cast hmin (b, none))
      (fun b j => by exact_mod_cast hmin (b, some j)) K (R * K) (p * J.card) J hJ hB hsize hscale).2
    intro shift z hz
    have he : integerGridDensity (weightedModerateIntegerProductSource c s)
        (weightedModerateIntegerJetSum c s J offset shift) K (R * K) z =
        (K : ℝ) ^ J.card * finiteImageMass (weightedModerateIntegerProductSource c s)
          (weightedModerateIntegerJetSum c s J offset shift) z := by
      unfold integerGridDensity
      rw [weightedModerate_grid_mass_eq_torus c s offset hV hK hupper J hJ shift z hz, Fintype.card_coe]
    have ht := hd shift z
    rw [he] at ht
    apply ht.trans
    have hf := grid_scale_factor_le_one R K J.card hR hK
    have hh := mul_le_mul_of_nonneg_right hf hε.le
    simpa only [Nat.cast_mul, one_mul] using hh

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.IntegerGridPointCap
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem integerPointDensity_norm_le_fourier_sum {X J : Type*}
    [Fintype X] [Fintype J] [DecidableEq J]
    (p : FiniteProbabilityWeights X) (Y : X → J → ℤ)
    (K M : ℕ) [NeZero M] (z : J → ℤ) :
    ‖(((K : ℝ) ^ Fintype.card J * ((p.toPMF.map Y) z).toReal : ℝ) : ℂ)‖ ≤
      ((K : ℝ) / M) ^ Fintype.card J * ∑ k, ‖integerGridCoefficient p Y M k‖ := by
  have hmass : finiteImageMass p Y z ≤ integerGridMass p Y M z := by
    apply p.mean_mono
    intro x
    by_cases hx : Y x = z
    · simp only [hx, ite_true, le_refl]
    · simp only [ite_eq_right hx]
      split_ifs <;> norm_num
  rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) ENNReal.toReal_nonneg)]
  rw [← finiteImageMass_eq_toPMF]
  calc
    _ ≤ integerGridDensity p Y K M z :=
      mul_le_mul_of_nonneg_left hmass (pow_nonneg (Nat.cast_nonneg _) _)
    _ ≤ ‖(integerGridDensity p Y K M z : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact le_abs_self _
    _ ≤ _ := by
      rw [integerGridDensity_fourier, norm_mul, norm_pow, norm_div,
        Complex.norm_natCast, Complex.norm_natCast]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro k _
      simp only [norm_mul, norm_star, rectangularGridCharacter_norm, mul_one, le_refl]

theorem pmf_bind_point_norm_le {X Y : Type*} (p : PMF X) (q : X → PMF Y)
    (K C : ℝ) (z : Y)
    (hcap : ∀ x, ‖((K * (q x z).toReal : ℝ) : ℂ)‖ ≤ C) :
    ‖((K * ((p.bind q) z).toReal : ℝ) : ℂ)‖ ≤ C := by
  rw [← pmf_bind_scaled_complex_average]
  exact pmf_complex_average_norm_le p _ hcap

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.CRTPolynomialInputAffineLaw
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators Classical

variable {L V : Type*} [Fintype L] [Fintype V]

noncomputable def crtPrimePowerIntegerPolynomialOutput {s : ℕ} {J : Fin s → Type*}
    (p A e : L → ℕ) (hq : Pairwise (fun l k => (p l ^ A l).Coprime (p k ^ A k)))
    (F : ∀ j, J j → MvPolynomial V ℤ) (r : ∀ l, V → ZMod (p l ^ A l))
    (x : ∀ l, V → ZMod (p l ^ A l)) (j : Sigma J) : ℤ :=
  eval (fun v => ((crtInput (fun l => p l ^ A l) hq
    (fun l v => r l v + (p l : ZMod (p l ^ A l)) ^ e l * x l v) v).val : ℤ))
      (F j.1 j.2)

omit [Fintype V] in

theorem crtPrimePowerIntegerPolynomialOutput_reduce {s : ℕ} {J : Fin s → Type*}
    (p A e : L → ℕ) [NeZero (∏ l, p l ^ A l)]
    (hq : Pairwise (fun l k => (p l ^ A l).Coprime (p k ^ A k)))
    (F : ∀ j, J j → MvPolynomial V ℤ) (r : ∀ l, V → ZMod (p l ^ A l))
    (x : ∀ l, V → ZMod (p l ^ A l)) (j : Sigma J) :
    (crtPrimePowerIntegerPolynomialOutput p A e hq F r x j : ZMod (∏ l, p l ^ A l)) =
      crtPrimePowerPolynomialMap p A e hq F r x j.1 j.2 := by
  unfold crtPrimePowerIntegerPolynomialOutput crtPrimePowerPolynomialMap
  change (Int.castRingHom (ZMod (∏ l, p l ^ A l))) (eval₂ (RingHom.id ℤ) _ _) = _
  rw [MvPolynomial.hom_eval₂, RingHom.comp_id]
  congr 1
  funext v
  simp only [Int.coe_castRingHom, Int.cast_natCast, ZMod.natCast_zmod_val]

def taggedPolynomialOutputCurry {s : ℕ} (J : Fin s → Type*) (N : ℕ) :
    (Sigma J → ZMod N) ≃+ (∀ j, J j → ZMod N) :=
  { Equiv.piCurry (fun _ (_ : J _) => ZMod N) with map_add' := fun _ _ => rfl }

section RankBounds

variable {s : ℕ} (hs : 0 < s) {J : Fin s → Type*} [∀ j, Fintype (J j)]
  (p A b e : L → ℕ) [∀ l, NeZero (p l)]
  (hp : ∀ l, (p l).Prime) (hinj : Function.Injective p)
  (C : ℝ) (hC : 0 ≤ C)
  (F : ∀ j, J j → MvPolynomial V ℤ)
  (hF : ∀ j i, (F j i).totalDegree ≤ j.val + 1)
  (hrank : ∀ (l : L) (B : ℕ), b l < B → B ≤ A l → ∀ (j : Fin s)
    (row : J j → ZMod (p l ^ B)), (∃ i, IsUnit (row i)) →
    integerPolynomialRankProbability (p l) B j.val (F j) row ≤ (p l : ℝ) ^ (-C * B))
  (r : ∀ l, V → ZMod (p l ^ A l))

include hs hp hinj hC hF hrank

theorem crt_integer_polynomial_rational_characteristic_decay
    (χ : AddChar (Sigma J → ZMod (∏ l, p l ^ A l)) ℂ) :
    ‖finiteImageCharacteristic (crtPrimePowerPolynomialLaw (V := V) p A)
      (fun x j => (crtPrimePowerIntegerPolynomialOutput p A e
        (primePower_crt_coprime p A hp hinj) F r x j : ZMod (∏ l, p l ^ A l))) χ‖ ≤
      crtPolynomialCharge p b e s C * (orderOf χ : ℝ) ^ (-modularRankDecayExponent s C) := by
  let : NeZero (∏ l, p l ^ A l) :=
    ⟨Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (NeZero.ne (p l)))⟩
  let E := taggedPolynomialOutputCurry J (∏ l, p l ^ A l)
  let ψ := characterPullback E.symm.toAddMonoidHom χ
  have ho : orderOf ψ = orderOf χ :=
    characterPullback_order E.symm.toAddMonoidHom E.symm.surjective χ
  have h := crt_integer_polynomial_characteristic_decay hs p A b e hp hinj C hC F hF hrank r ψ
  rw [ho] at h
  simp_rw [crtPrimePowerIntegerPolynomialOutput_reduce]
  exact h

theorem crt_integer_polynomial_rational_order_bounds
    (hP : ((Fintype.card (Sigma J) + 2 : ℕ) : ℝ) ≤ modularRankDecayExponent s C)
    (T : ℕ) (hT : 0 < T) :
    letI : NeZero (∏ l, p l ^ A l) :=
      ⟨Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (NeZero.ne (p l)))⟩
    let law := crtPrimePowerPolynomialLaw (V := V) p A
    let Y := crtPrimePowerIntegerPolynomialOutput p A e (primePower_crt_coprime p A hp hinj) F r
    let cap := crtPolynomialCharge p b e s C
    let S := Finset.univ.filter
      (fun χ : AddChar (Sigma J → ZMod (∏ l, p l ^ A l)) ℂ => orderOf χ ≤ T)
    (∀ z, rationalOutputDensity law Y (∏ l, p l ^ A l) z ≤ 1 + cap) ∧
    S.card ≤ T ^ (Fintype.card (Sigma J) + 1) ∧
    (∑ χ ∈ S, ‖finiteImageCharacteristic law
      (fun x j => (Y x j : ZMod (∏ l, p l ^ A l))) χ‖) ≤
        (T : ℝ) ^ (Fintype.card (Sigma J) + 1) ∧
    ∀ z, ‖(rationalOutputDensity law Y (∏ l, p l ^ A l) z : ℂ) -
      ∑ χ ∈ S, finiteImageCharacteristic law
        (fun x j => (Y x j : ZMod (∏ l, p l ^ A l))) χ * star (χ z)‖ ≤ cap / T := by
  let : NeZero (∏ l, p l ^ A l) :=
    ⟨Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (NeZero.ne (p l)))⟩
  exact rationalOutputDensity_order_bounds _ _ _
    (Real.rpow_nonneg (Finset.prod_nonneg (fun l _ => Nat.cast_nonneg _)) _) hP
    (crt_integer_polynomial_rational_characteristic_decay hs p A b e hp hinj C hC F hF hrank r)
    T hT

end RankBounds

theorem crt_integer_polynomial_rational_inactive_bounds
    {I Z : Type*} [Fintype I]
    (inactive : FiniteProbabilityWeights I) (gridPoint : I → Z)
    {s : ℕ} (hs : 0 < s) {J : Fin s → Type*} [∀ j, Fintype (J j)]
    (p A b e : L → ℕ) [∀ l, NeZero (p l)]
    (hp : ∀ l, (p l).Prime) (hinj : Function.Injective p)
    (C : ℝ) (hC : 0 ≤ C)
    (hP : ((Fintype.card (Sigma J) + 2 : ℕ) : ℝ) ≤ modularRankDecayExponent s C)
    (F : I → ∀ j, J j → MvPolynomial V ℤ)
    (hF : ∀ i j k, (F i j k).totalDegree ≤ j.val + 1)
    (hrank : ∀ (i : I) (l : L) (B : ℕ), b l < B → B ≤ A l → ∀ (j : Fin s)
      (row : J j → ZMod (p l ^ B)), (∃ k, IsUnit (row k)) →
      integerPolynomialRankProbability (p l) B j.val (F i j) row ≤ (p l : ℝ) ^ (-C * B))
    (r : I → ∀ l, V → ZMod (p l ^ A l))
    (gridVolume : ℝ) (hV : 0 ≤ gridVolume) (T : ℕ) (hT : 0 < T)
    (z : Z) (β : Sigma J → ZMod (∏ l, p l ^ A l)) :
    letI : NeZero (∏ l, p l ^ A l) :=
      ⟨Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (NeZero.ne (p l)))⟩
    let active := fun _ : I => crtPrimePowerPolynomialLaw (V := V) p A
    let Y := fun i => crtPrimePowerIntegerPolynomialOutput p A e
      (primePower_crt_coprime p A hp hinj) (F i) (r i)
    let cap := crtPolynomialCharge p b e s C
    let S := Finset.univ.filter
      (fun χ : AddChar (Sigma J → ZMod (∏ l, p l ^ A l)) ℂ => orderOf χ ≤ T)
    rationalInactiveForecast inactive active gridPoint Y (∏ l, p l ^ A l) gridVolume z β ≤
      gridVolume * inactive.fiberMean gridPoint z (fun _ => 1) * (1 + cap) ∧
    ‖(rationalInactiveForecast inactive active gridPoint Y
        (∏ l, p l ^ A l) gridVolume z β : ℂ) -
      (gridVolume : ℂ) * inactive.complexMean (fun i => if gridPoint i = z then
        ∑ χ ∈ S, finiteImageCharacteristic (active i)
          (fun x j => (Y i x j : ZMod (∏ l, p l ^ A l))) χ * star (χ β) else 0)‖ ≤
      gridVolume * inactive.fiberMean gridPoint z (fun _ => 1) * (cap / T) := by
  let : NeZero (∏ l, p l ^ A l) :=
    ⟨Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (NeZero.ne (p l)))⟩
  have hcap : 0 ≤ crtPolynomialCharge p b e s C :=
    Real.rpow_nonneg (Finset.prod_nonneg (fun l _ => Nat.cast_nonneg _)) _
  have hdecay (i : I) := crt_integer_polynomial_rational_characteristic_decay
    hs p A b e hp hinj C hC (F i) (hF i) (hrank i) (r i)
  exact ⟨rationalInactiveForecast_cap inactive _ gridPoint _ _ hV hcap hP hdecay z β,
    rationalInactiveForecast_order_truncation inactive _ gridPoint _ _
      hV hcap hP hdecay T hT z β⟩

end Erdos3

end

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators Classical

theorem finiteImageMass_outputEquiv {X Z W : Type*} [Fintype X]
    [DecidableEq Z] [DecidableEq W] (law : FiniteProbabilityWeights X)
    (Y : X → Z) (e : Z ≃ W) (z : Z) :
    finiteImageMass law (fun x => e (Y x)) (e z) = finiteImageMass law Y z := by
  unfold finiteImageMass
  simp only [e.injective.eq_iff]

noncomputable def localPrimePowerIntegerPolynomialOutput
    {V : Type*} {s : ℕ} {J : Fin s → Type*}
    (p A e : ℕ) (F : ∀ j, J j → MvPolynomial V ℤ)
    (r x : V → ZMod (p ^ A)) (j : Sigma J) : ℤ :=
  eval (fun v => ((r v + (p : ZMod (p ^ A)) ^ e * x v).val : ℤ)) (F j.1 j.2)

@[simp] theorem localPrimePowerIntegerPolynomialOutput_reduce
    {V : Type*} {s : ℕ} {J : Fin s → Type*}
    (p A e : ℕ) [NeZero (p ^ A)] (F : ∀ j, J j → MvPolynomial V ℤ)
    (r x : V → ZMod (p ^ A)) (j : Sigma J) :
    (localPrimePowerIntegerPolynomialOutput p A e F r x j : ZMod (p ^ A)) =
      eval₂ (Int.castRingHom (ZMod (p ^ A)))
        (fun v => r v + (p : ZMod (p ^ A)) ^ e * x v) (F j.1 j.2) := by
  unfold localPrimePowerIntegerPolynomialOutput
  change (Int.castRingHom (ZMod (p ^ A))) (eval₂ (RingHom.id ℤ) _ _) = _
  rw [MvPolynomial.hom_eval₂, RingHom.comp_id]
  congr 1
  funext v
  simp only [Int.coe_castRingHom, Int.cast_natCast, ZMod.natCast_zmod_val]

theorem crt_integer_polynomial_rational_density_product
    {L V : Type*} [Fintype L] [Fintype V] {s : ℕ}
    {J : Fin s → Type*} [∀ j, Fintype (J j)]
    (p A e : L → ℕ) [∀ l, NeZero (p l)]
    (hq : Pairwise (fun l k => (p l ^ A l).Coprime (p k ^ A k)))
    (F : ∀ j, J j → MvPolynomial V ℤ)
    (r : ∀ l, V → ZMod (p l ^ A l))
    (z : Sigma J → ZMod (∏ l, p l ^ A l)) :
    let : NeZero (∏ l, p l ^ A l) :=
      ⟨Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (NeZero.ne (p l)))⟩
    rationalOutputDensity (crtPrimePowerPolynomialLaw (V := V) p A)
      (crtPrimePowerIntegerPolynomialOutput p A e hq F r) (∏ l, p l ^ A l) z =
      ∏ l, rationalOutputDensity (FiniteProbabilityWeights.uniform (V → ZMod (p l ^ A l)))
        (localPrimePowerIntegerPolynomialOutput (p l) (A l) (e l) F (r l)) (p l ^ A l)
        (fun j => ZMod.castHom (Finset.dvd_prod_of_mem (fun l => p l ^ A l)
          (Finset.mem_univ l)) (ZMod (p l ^ A l)) (z j)) := by
  let : NeZero (∏ l, p l ^ A l) :=
    ⟨Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (NeZero.ne (p l)))⟩
  let outputEquiv : (Sigma J → ZMod (∏ l, p l ^ A l)) ≃
      (∀ l, Sigma J → ZMod (p l ^ A l)) :=
    (taggedPolynomialOutputCurry J _).toEquiv |>.trans
      ((taggedOutputCRTEquiv J (fun l => p l ^ A l) hq).toEquiv.trans
        (Equiv.piCongrRight (fun l => (taggedPolynomialOutputCurry J (p l ^ A l)).symm.toEquiv)))
  let localLaw := fun l => FiniteProbabilityWeights.uniform (V → ZMod (p l ^ A l))
  let Y := fun (l : L) (x : V → ZMod (p l ^ A l)) (j : Sigma J) =>
    (localPrimePowerIntegerPolynomialOutput (p l) (A l) (e l) F (r l) x j : ZMod (p l ^ A l))
  let globalY := fun (x : ∀ l, V → ZMod (p l ^ A l)) (j : Sigma J) =>
    (crtPrimePowerIntegerPolynomialOutput p A e hq F r x j : ZMod (∏ l, p l ^ A l))
  have heval (x : ∀ l, V → ZMod (p l ^ A l)) :
      outputEquiv (globalY x) = fun l => Y l (x l) := by
    funext l j
    change ZMod.prodEquivPi (fun l => p l ^ A l) hq (globalY x j) l = Y l (x l) j
    dsimp only [globalY, Y]
    rw [crtPrimePowerIntegerPolynomialOutput_reduce,
      localPrimePowerIntegerPolynomialOutput_reduce]
    exact crtInput_integerPolynomial_eval (fun l => p l ^ A l) hq (F j.1 j.2)
      (fun l v => r l v + (p l : ZMod (p l ^ A l)) ^ e l * x l v) l
  have hmass : finiteImageMass (FiniteProbabilityWeights.pi localLaw) globalY z =
      ∏ l, finiteImageMass (localLaw l) (Y l) (outputEquiv z l) := by
    rw [← finiteImageMass_outputEquiv _ globalY outputEquiv z]
    simp_rw [heval]
    exact finiteImageMass_pi localLaw Y (outputEquiv z)
  have hcard : Fintype.card (Sigma J → ZMod (∏ l, p l ^ A l)) =
      ∏ l, Fintype.card (Sigma J → ZMod (p l ^ A l)) :=
    (Fintype.card_congr outputEquiv).trans Fintype.card_pi
  change (Fintype.card (Sigma J → ZMod (∏ l, p l ^ A l)) : ℝ) *
      finiteImageMass (FiniteProbabilityWeights.pi localLaw) globalY z = _
  rw [hmass, hcard, Nat.cast_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro l _
  unfold rationalOutputDensity
  congr 1
  apply congrArg (finiteImageMass (localLaw l) (Y l))
  funext j
  exact ZMod.prodEquivPi_apply (fun l => p l ^ A l) hq (z j) l

theorem crt_integer_polynomial_rational_inactive_density_product
    {L V I Z : Type*} [Fintype L] [Fintype V] [Fintype I] {s : ℕ}
    {J : Fin s → Type*} [∀ j, Fintype (J j)]
    (inactive : FiniteProbabilityWeights I) (gridPoint : I → Z)
    (p A e : L → ℕ) [∀ l, NeZero (p l)]
    (hq : Pairwise (fun l k => (p l ^ A l).Coprime (p k ^ A k)))
    (F : I → ∀ j, J j → MvPolynomial V ℤ)
    (r : I → ∀ l, V → ZMod (p l ^ A l))
    (gridVolume : ℝ) (z : Z) (β : Sigma J → ZMod (∏ l, p l ^ A l)) :
    let : NeZero (∏ l, p l ^ A l) :=
      ⟨Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (NeZero.ne (p l)))⟩
    rationalInactiveForecast inactive (fun _ => crtPrimePowerPolynomialLaw (V := V) p A)
      gridPoint (fun i => crtPrimePowerIntegerPolynomialOutput p A e hq (F i) (r i))
      (∏ l, p l ^ A l) gridVolume z β =
      gridVolume * inactive.fiberMean gridPoint z (fun i =>
        ∏ l, rationalOutputDensity (FiniteProbabilityWeights.uniform (V → ZMod (p l ^ A l)))
          (localPrimePowerIntegerPolynomialOutput (p l) (A l) (e l) (F i) (r i l)) (p l ^ A l)
          (fun j => ZMod.castHom (Finset.dvd_prod_of_mem (fun l => p l ^ A l)
            (Finset.mem_univ l)) (ZMod (p l ^ A l)) (β j))) := by
  let : NeZero (∏ l, p l ^ A l) :=
    ⟨Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (NeZero.ne (p l)))⟩
  unfold rationalInactiveForecast
  congr 1
  apply congrArg (inactive.fiberMean gridPoint z)
  funext i
  exact crt_integer_polynomial_rational_density_product p A e hq (F i) (r i) β

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {L V : Type*} [Fintype L] [Fintype V]

noncomputable def prescribedCRTPolynomialInput
    (p A e : L → ℕ)
    (hq : Pairwise (fun l k => (p l ^ A l).Coprime (p k ^ A k)))
    (origin : ∀ l, V → ZMod (p l ^ A l))
    (x : ∀ l, V → ZMod (p l ^ A l)) : V → ZMod (∏ l, p l ^ A l) :=
  crtInput (fun l => p l ^ A l) hq
    (fun l v => origin l v + (p l : ZMod (p l ^ A l)) ^ e l * x l v)

local instance crtInputModulusNeZero (p A : L → ℕ) [∀ l, NeZero (p l)] :
    NeZero (∏ l, p l ^ A l) :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (NeZero.ne (p l)))⟩

noncomputable def crtPolynomialInputLaw
    (p A e : L → ℕ) [∀ l, NeZero (p l)]
    (hq : Pairwise (fun l k => (p l ^ A l).Coprime (p k ^ A k)))
    (origin : ∀ l, V → ZMod (p l ^ A l)) :
    FiniteProbabilityWeights (V → ZMod (∏ l, p l ^ A l)) :=
  (crtPrimePowerPolynomialLaw (V := V) p A).fiberLaw
    (prescribedCRTPolynomialInput p A e hq origin)

theorem crtPolynomialInputLaw_complexMean
    (p A e : L → ℕ) [∀ l, NeZero (p l)]
    (hq : Pairwise (fun l k => (p l ^ A l).Coprime (p k ^ A k)))
    (origin : ∀ l, V → ZMod (p l ^ A l))
    (f : (V → ZMod (∏ l, p l ^ A l)) → ℂ) :
    (crtPolynomialInputLaw p A e hq origin).complexMean f =
      (crtPrimePowerPolynomialLaw (V := V) p A).complexMean
        (fun x => f (prescribedCRTPolynomialInput p A e hq origin x)) :=
  FiniteProbabilityWeights.fiberLaw_complexMean _ _ _

theorem crtPolynomialInputLaw_integerLong_characteristic
    {Inactive Out : Type*}
    (p A e : L → ℕ) [∀ l, NeZero (p l)]
    (hq : Pairwise (fun l k => (p l ^ A l).Coprime (p k ^ A k)))
    (origin : ∀ l, V → ZMod (p l ^ A l))
    (poly : Out → MvPolynomial (V ⊕ Inactive) ℤ) (inactive : Inactive → ℤ)
    (χ : AddChar (Out → ZMod (∏ l, p l ^ A l)) ℂ) :
    finiteImageCharacteristic (crtPolynomialInputLaw p A e hq origin)
      (fun t j => (integerLongPolynomialOutput poly inactive (∏ l, p l ^ A l) t j :
        ZMod (∏ l, p l ^ A l))) χ =
    finiteImageCharacteristic (crtPrimePowerPolynomialLaw (V := V) p A)
      (fun x j => (MvPolynomial.eval
        (Sum.elim (fun v => ((prescribedCRTPolynomialInput p A e hq origin x v).val : ℤ))
          inactive) (poly j) : ZMod (∏ l, p l ^ A l))) χ :=
  crtPolynomialInputLaw_complexMean p A e hq origin _

theorem crtPolynomialInputLaw_integerLong_characteristic_of_output
    {Inactive Out : Type*}
    (p A e : L → ℕ) [∀ l, NeZero (p l)]
    (hq : Pairwise (fun l k => (p l ^ A l).Coprime (p k ^ A k)))
    (origin : ∀ l, V → ZMod (p l ^ A l))
    (poly : Out → MvPolynomial (V ⊕ Inactive) ℤ) (inactive : Inactive → ℤ)
    (Y : (∀ l, V → ZMod (p l ^ A l)) → Out → ℤ)
    (hY : ∀ x j, Y x j = MvPolynomial.eval
      (Sum.elim (fun v => ((prescribedCRTPolynomialInput p A e hq origin x v).val : ℤ))
        inactive) (poly j))
    (χ : AddChar (Out → ZMod (∏ l, p l ^ A l)) ℂ) :
    finiteImageCharacteristic (crtPolynomialInputLaw p A e hq origin)
      (fun t j => (integerLongPolynomialOutput poly inactive (∏ l, p l ^ A l) t j :
        ZMod (∏ l, p l ^ A l))) χ =
    finiteImageCharacteristic (crtPrimePowerPolynomialLaw (V := V) p A)
      (fun x j => (Y x j : ZMod (∏ l, p l ^ A l))) χ := by
  rw [crtPolynomialInputLaw_integerLong_characteristic]
  apply congrArg (fun F => finiteImageCharacteristic (crtPrimePowerPolynomialLaw (V := V) p A) F χ)
  funext x j
  rw [hY]

end Erdos3

end

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators Classical

theorem exists_uniform_indexed_positive_product_cutoff
    {L : Type*} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ cutoff : ℕ, 0 < cutoff ∧ ∀ (p : L → ℕ), Function.Injective p →
      ∀ (S : Finset L) (f : L → ℝ),
      (∀ l ∈ S, cutoff < p l) → (∀ l ∈ S, 0 ≤ f l) →
      (∀ l ∈ S, |f l - 1| ≤ 2 / (p l : ℝ) ^ 2) →
      |(∏ l ∈ S, f l) - 1| ≤ δ := by
  obtain ⟨cutoff, hcutoff, htail⟩ :=
    exists_uniform_positive_product_cutoff (by norm_num : (0 : ℝ) ≤ 2) hδ hδ1
  refine ⟨cutoff, hcutoff, ?_⟩
  intro p hp S f hlarge hnonneg herror
  have h := htail (S.image p) (Function.extend p f (fun _ => 1))
    (by rintro q hq; obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hq; exact hlarge l hl)
    (by
      rintro q hq
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hq
      simpa only [hp.extend_apply] using hnonneg l hl)
    (by
      rintro q hq
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hq
      simpa only [hp.extend_apply] using herror l hl)
  simpa only [Finset.prod_image hp.injOn, hp.extend_apply] using h

theorem retainedPrimePowerModulus_dvd {L : Type*} [Fintype L]
    (p A : L → ℕ) (retained : Finset L) :
    (∏ l : retained, p l.val ^ A l.val) ∣ ∏ l, p l ^ A l := by
  rw [Finset.prod_coe_sort (f := fun l => p l ^ A l)]
  exact Finset.prod_dvd_prod_of_subset retained Finset.univ (fun l => p l ^ A l)
    (Finset.subset_univ _)

theorem crt_integer_polynomial_retained_inactive_density_product
    {L V I Z : Type*} [Fintype L] [Fintype V] [Fintype I] {s : ℕ}
    {J : Fin s → Type*} [∀ j, Fintype (J j)]
    (inactive : FiniteProbabilityWeights I) (gridPoint : I → Z)
    (p A e : L → ℕ) [∀ l, NeZero (p l)]
    (hq : Pairwise (fun l k => (p l ^ A l).Coprime (p k ^ A k)))
    (F : I → ∀ j, J j → MvPolynomial V ℤ)
    (r : I → ∀ l, V → ZMod (p l ^ A l))
    (retained : Finset L) (gridVolume : ℝ) (z : Z)
    (β : Sigma J → ZMod (∏ l, p l ^ A l)) :
    letI : DecidableEq retained := Classical.decEq retained
    let p' : retained → ℕ := fun l => p l.val
    let A' : retained → ℕ := fun l => A l.val
    let e' : retained → ℕ := fun l => e l.val
    let hq' : Pairwise (fun l k : retained => (p' l ^ A' l).Coprime (p' k ^ A' k)) :=
      fun _l _k hne => hq (fun heq => hne (Subtype.ext heq))
    letI : NeZero (∏ l : retained, p' l ^ A' l) :=
      ⟨Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (NeZero.ne (p l.val)))⟩
    rationalInactiveForecast inactive
      (fun _ => crtPrimePowerPolynomialLaw (V := V) p' A') gridPoint
      (fun i => crtPrimePowerIntegerPolynomialOutput p' A' e' hq' (F i) (fun l => r i l.val))
      (∏ l : retained, p' l ^ A' l) gridVolume z
      (fun j => ZMod.castHom (retainedPrimePowerModulus_dvd p A retained)
        (ZMod (∏ l : retained, p' l ^ A' l)) (β j)) =
      gridVolume * inactive.fiberMean gridPoint z (fun i =>
        ∏ l ∈ retained,
          rationalOutputDensity (FiniteProbabilityWeights.uniform (V → ZMod (p l ^ A l)))
            (localPrimePowerIntegerPolynomialOutput (p l) (A l) (e l) (F i) (r i l)) (p l ^ A l)
            (fun j => ZMod.castHom (Finset.dvd_prod_of_mem (fun l => p l ^ A l)
              (Finset.mem_univ l)) (ZMod (p l ^ A l)) (β j))) := by
  intro p' A' e' hq'
  let : NeZero (∏ l : retained, p' l ^ A' l) :=
    ⟨Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (NeZero.ne (p l.val)))⟩
  rw [crt_integer_polynomial_rational_inactive_density_product]
  congr 1
  apply congrArg (inactive.fiberMean gridPoint z)
  funext i
  conv_rhs => rw [← Finset.prod_coe_sort]
  apply Finset.prod_congr rfl
  intro l _
  congr 1
  funext j
  exact congrArg (fun h : ZMod (∏ l, p l ^ A l) →+* ZMod (p l.val ^ A l.val) => h (β j))
    (ZMod.castHom_comp (Finset.dvd_prod_of_mem (fun k : retained => p' k ^ A' k)
      (Finset.mem_univ l)) (retainedPrimePowerModulus_dvd p A retained))

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

variable {L V : Type*} [Fintype L] [Fintype V]

noncomputable def crtInputAddEquiv (q : L → ℕ)
    (hq : Pairwise (fun l k => (q l).Coprime (q k))) :
    (∀ l, V → ZMod (q l)) ≃+ (V → ZMod (∏ l, q l)) where
  toFun := crtInput q hq
  invFun x l v := ZMod.prodEquivPi q hq (x v) l
  left_inv x := by
    funext l v
    exact congrFun ((ZMod.prodEquivPi q hq).apply_symm_apply (fun k => x k v)) l
  right_inv x := by
    funext v
    exact (ZMod.prodEquivPi q hq).symm_apply_apply (x v)
  map_add' x y := by
    funext v
    exact map_add (ZMod.prodEquivPi q hq).symm (fun l => x l v) (fun l => y l v)

theorem crtPrimePowerPolynomialLaw_eq_uniform (p A : L → ℕ) [∀ l, NeZero (p l)] :
    crtPrimePowerPolynomialLaw (V := V) p A =
      FiniteProbabilityWeights.uniform (∀ l, V → ZMod (p l ^ A l)) := by
  apply FiniteProbabilityWeights.eq_of_weight_eq
  intro x
  exact FiniteProbabilityWeights.pi_uniform_weight x

local instance crtAffineModulusNeZero (p A : L → ℕ) [∀ l, NeZero (p l)] :
    NeZero (∏ l, p l ^ A l) :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (NeZero.ne (p l)))⟩

noncomputable def prescribedCRTStep (p A e : L → ℕ)
    (hq : Pairwise (fun l k => (p l ^ A l).Coprime (p k ^ A k))) :
    ZMod (∏ l, p l ^ A l) :=
  (ZMod.prodEquivPi (fun l => p l ^ A l) hq).symm
    (fun l => (p l : ZMod (p l ^ A l)) ^ e l)

omit [Fintype V] in
theorem prescribedCRTPolynomialInput_eq_affine (p A e : L → ℕ)
    (hq : Pairwise (fun l k => (p l ^ A l).Coprime (p k ^ A k)))
    (origin : ∀ l, V → ZMod (p l ^ A l)) (x : ∀ l, V → ZMod (p l ^ A l)) :
    prescribedCRTPolynomialInput p A e hq origin x =
      fun v => crtInput (fun l => p l ^ A l) hq origin v +
        prescribedCRTStep p A e hq * crtInput (fun l => p l ^ A l) hq x v := by
  funext v
  change (ZMod.prodEquivPi (fun l => p l ^ A l) hq).symm
    ((fun l => origin l v) + (fun l => (p l : ZMod (p l ^ A l)) ^ e l) * (fun l => x l v)) = _
  rw [map_add, map_mul]
  rfl

theorem crtPolynomialInputLaw_affine_uniform (p A e : L → ℕ) [∀ l, NeZero (p l)]
    (hq : Pairwise (fun l k => (p l ^ A l).Coprime (p k ^ A k)))
    (origin : ∀ l, V → ZMod (p l ^ A l)) :
    crtPolynomialInputLaw p A e hq origin =
      (FiniteProbabilityWeights.uniform (V → ZMod (∏ l, p l ^ A l))).fiberLaw
        (fun x v => crtInput (fun l => p l ^ A l) hq origin v + prescribedCRTStep p A e hq * x v) := by
  let E := crtInputAddEquiv (V := V) (fun l => p l ^ A l) hq
  let f : (V → ZMod (∏ l, p l ^ A l)) → (V → ZMod (∏ l, p l ^ A l)) :=
    fun x v => crtInput (fun l => p l ^ A l) hq origin v + prescribedCRTStep p A e hq * x v
  have hu := uniform_fiberLaw_surjective_hom E.toAddMonoidHom E.surjective
  change (FiniteProbabilityWeights.uniform (∀ l, V → ZMod (p l ^ A l))).fiberLaw E = _ at hu
  rw [crtPolynomialInputLaw, crtPrimePowerPolynomialLaw_eq_uniform]
  have heq : prescribedCRTPolynomialInput p A e hq origin = f ∘ E := by
    funext x
    exact prescribedCRTPolynomialInput_eq_affine p A e hq origin x
  rw [heq, ← FiniteProbabilityWeights.fiberLaw_comp, hu]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.CRTPrescribedProductStep
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

variable {L V : Type*} [Fintype L] [DecidableEq L]

def prescribedCRTCofactor (p e : L → ℕ) (l : L) : ℕ :=
  ∏ k ∈ Finset.univ.erase l, p k ^ e k

theorem prescribedCRTProductStep_eq (p e : L → ℕ) (l : L) :
    (∏ k, p k ^ e k) = p l ^ e l * prescribedCRTCofactor p e l := by
  exact (Finset.mul_prod_erase Finset.univ (fun k => p k ^ e k)
    (Finset.mem_univ l)).symm

theorem prescribedCRTCofactor_coprime (p A e : L → ℕ)
    (hp : ∀ l, (p l).Prime) (hinj : Function.Injective p) (l : L) :
    (prescribedCRTCofactor p e l).Coprime (p l ^ A l) := by
  apply Nat.coprime_prod_left_iff.mpr
  intro k hk
  exact Nat.coprime_pow_primes (e k) (A l) (hp k) (hp l)
    (fun h => (Finset.mem_erase.mp hk).1 (hinj h))

def prescribedCRTCofactorUnit (p A e : L → ℕ)
    (hp : ∀ l, (p l).Prime) (hinj : Function.Injective p) (l : L) :
    (ZMod (p l ^ A l))ˣ :=
  ZMod.unitOfCoprime (prescribedCRTCofactor p e l)
    (prescribedCRTCofactor_coprime p A e hp hinj l)

@[simp] theorem prescribedCRTCofactorUnit_coe (p A e : L → ℕ)
    (hp : ∀ l, (p l).Prime) (hinj : Function.Injective p) (l : L) :
    (prescribedCRTCofactorUnit p A e hp hinj l : ZMod (p l ^ A l)) =
      prescribedCRTCofactor p e l := rfl

theorem prescribedCRTCofactor_isUnit (p A e : L → ℕ)
    (hp : ∀ l, (p l).Prime) (hinj : Function.Injective p) (l : L) :
    IsUnit (prescribedCRTCofactor p e l : ZMod (p l ^ A l)) :=
  (prescribedCRTCofactorUnit p A e hp hinj l).isUnit

theorem prescribedCRTProductStep_cast (p A e : L → ℕ) (l : L) :
    ((∏ k, p k ^ e k : ℕ) : ZMod (p l ^ A l)) =
      (p l : ZMod (p l ^ A l)) ^ e l * prescribedCRTCofactor p e l := by
  rw [prescribedCRTProductStep_eq p e l, Nat.cast_mul, Nat.cast_pow]

def prescribedCRTProductStepEquiv (p A e : L → ℕ)
    (hp : ∀ l, (p l).Prime) (hinj : Function.Injective p) :
    (∀ l, V → ZMod (p l ^ A l)) ≃+ (∀ l, V → ZMod (p l ^ A l)) where
  toFun x l v := prescribedCRTCofactorUnit p A e hp hinj l * x l v
  invFun x l v := ↑(prescribedCRTCofactorUnit p A e hp hinj l)⁻¹ * x l v
  left_inv x := by
    funext l v
    simp only [← mul_assoc, Units.inv_mul, one_mul]
  right_inv x := by
    funext l v
    simp only [← mul_assoc, Units.mul_inv, one_mul]
  map_add' x y := by
    funext l v
    exact mul_add _ _ _

@[simp] theorem prescribedCRTProductStepEquiv_apply (p A e : L → ℕ)
    (hp : ∀ l, (p l).Prime) (hinj : Function.Injective p)
    (x : ∀ l, V → ZMod (p l ^ A l)) (l : L) (v : V) :
    prescribedCRTProductStepEquiv p A e hp hinj x l v =
      (prescribedCRTCofactor p e l : ZMod (p l ^ A l)) * x l v := rfl

theorem prescribedCRTProductStepEquiv_local_step (p A e : L → ℕ)
    (hp : ∀ l, (p l).Prime) (hinj : Function.Injective p)
    (x : ∀ l, V → ZMod (p l ^ A l)) (l : L) (v : V) :
    (p l : ZMod (p l ^ A l)) ^ e l *
        prescribedCRTProductStepEquiv p A e hp hinj x l v =
      ((∏ k, p k ^ e k : ℕ) : ZMod (p l ^ A l)) * x l v := by
  rw [prescribedCRTProductStepEquiv_apply, prescribedCRTProductStep_cast, mul_assoc]

theorem prescribedCRTProductStepEquiv_symm_local_step (p A e : L → ℕ)
    (hp : ∀ l, (p l).Prime) (hinj : Function.Injective p)
    (x : ∀ l, V → ZMod (p l ^ A l)) (l : L) (v : V) :
    (p l : ZMod (p l ^ A l)) ^ e l * x l v =
      ((∏ k, p k ^ e k : ℕ) : ZMod (p l ^ A l)) *
        (prescribedCRTProductStepEquiv p A e hp hinj).symm x l v := by
  simpa only [AddEquiv.apply_symm_apply] using
    prescribedCRTProductStepEquiv_local_step p A e hp hinj
      ((prescribedCRTProductStepEquiv p A e hp hinj).symm x) l v

theorem prescribedCRTPolynomialInput_product_step (p A e : L → ℕ)
    (hp : ∀ l, (p l).Prime) (hinj : Function.Injective p)
    (hq : Pairwise (fun l k => (p l ^ A l).Coprime (p k ^ A k)))
    (origin x : ∀ l, V → ZMod (p l ^ A l)) (v : V) :
    prescribedCRTPolynomialInput p A e hq origin
        (prescribedCRTProductStepEquiv p A e hp hinj x) v =
      crtInput (fun l => p l ^ A l) hq origin v +
        (∏ l, p l ^ e l : ℕ) * crtInput (fun l => p l ^ A l) hq x v := by
  apply (ZMod.prodEquivPi (fun l => p l ^ A l) hq).injective
  funext l
  rw [ZMod.prodEquivPi_apply, ZMod.prodEquivPi_apply]
  simp only [prescribedCRTPolynomialInput, map_add, map_mul, map_natCast]
  rw [crtInput_reduce (fun l => p l ^ A l) hq _ l v,
    crtInput_reduce (fun l => p l ^ A l) hq origin l v,
    crtInput_reduce (fun l => p l ^ A l) hq x l v]
  exact congrArg (origin l v + ·)
    (prescribedCRTProductStepEquiv_local_step p A e hp hinj x l v)

theorem prescribedCRTPolynomialInput_product_step_symm (p A e : L → ℕ)
    (hp : ∀ l, (p l).Prime) (hinj : Function.Injective p)
    (hq : Pairwise (fun l k => (p l ^ A l).Coprime (p k ^ A k)))
    (origin x : ∀ l, V → ZMod (p l ^ A l)) (v : V) :
    prescribedCRTPolynomialInput p A e hq origin x v =
      crtInput (fun l => p l ^ A l) hq origin v +
        (∏ l, p l ^ e l : ℕ) * crtInput (fun l => p l ^ A l) hq
          ((prescribedCRTProductStepEquiv p A e hp hinj).symm x) v := by
  simpa only [AddEquiv.apply_symm_apply] using
    prescribedCRTPolynomialInput_product_step p A e hp hinj hq origin
      ((prescribedCRTProductStepEquiv p A e hp hinj).symm x) v

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.CRTPolynomialInputStepLaw
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

variable {L V : Type*} [Fintype L] [Fintype V]

local instance divisorCRTModulusNeZero (p A : L → ℕ) [∀ l, NeZero (p l)] :
    NeZero (∏ l, p l ^ A l) :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (NeZero.ne (p l)))⟩

theorem crtPolynomialInputLaw_product_step_uniform
    (p A e : L → ℕ) [∀ l, NeZero (p l)]
    (hp : ∀ l, (p l).Prime) (hinj : Function.Injective p)
    (hq : Pairwise (fun l k => (p l ^ A l).Coprime (p k ^ A k)))
    (origin : ∀ l, V → ZMod (p l ^ A l)) :
    crtPolynomialInputLaw p A e hq origin =
      (FiniteProbabilityWeights.uniform (V → ZMod (∏ l, p l ^ A l))).fiberLaw
        (fun x v => crtInput (fun l => p l ^ A l) hq origin v + (∏ l, p l ^ e l : ℕ) * x v) := by
  let E := crtInputAddEquiv (V := V) (fun l => p l ^ A l) hq
  let T := prescribedCRTProductStepEquiv (V := V) p A e hp hinj
  let f : (V → ZMod (∏ l, p l ^ A l)) → (V → ZMod (∏ l, p l ^ A l)) :=
    fun x v => crtInput (fun l => p l ^ A l) hq origin v + (∏ l, p l ^ e l : ℕ) * x v
  have hT := uniform_fiberLaw_surjective_hom T.toAddMonoidHom T.surjective
  change (FiniteProbabilityWeights.uniform (∀ l, V → ZMod (p l ^ A l))).fiberLaw T = _ at hT
  have hE := uniform_fiberLaw_surjective_hom E.toAddMonoidHom E.surjective
  change (FiniteProbabilityWeights.uniform (∀ l, V → ZMod (p l ^ A l))).fiberLaw E = _ at hE
  have heq : prescribedCRTPolynomialInput p A e hq origin ∘ T = f ∘ E := by
    funext x v
    exact prescribedCRTPolynomialInput_product_step p A e hp hinj hq origin x v
  rw [crtPolynomialInputLaw, crtPrimePowerPolynomialLaw_eq_uniform]
  calc
    _ = ((FiniteProbabilityWeights.uniform (∀ l, V → ZMod (p l ^ A l))).fiberLaw T).fiberLaw
        (prescribedCRTPolynomialInput p A e hq origin) := by rw [hT]
    _ = (FiniteProbabilityWeights.uniform (∀ l, V → ZMod (p l ^ A l))).fiberLaw (f ∘ E) := by
      rw [FiniteProbabilityWeights.fiberLaw_comp, heq]
    _ = _ := by rw [← FiniteProbabilityWeights.fiberLaw_comp, hE]

theorem crtPolynomialInputLaw_divisor_affine
    (p A e : L → ℕ) [∀ l, NeZero (p l)]
    (hp : ∀ l, (p l).Prime) (hinj : Function.Injective p)
    (hq : Pairwise (fun l k => (p l ^ A l).Coprime (p k ^ A k)))
    (origin : ∀ l, V → ZMod (p l ^ A l))
    {q : ℕ} [NeZero q] (hdiv : q ∣ ∏ l, p l ^ A l) :
    (crtPolynomialInputLaw p A e hq origin).fiberLaw (tupleResidueReduction hdiv) =
      (FiniteProbabilityWeights.uniform (V → ZMod q)).fiberLaw
        (fun x v => tupleResidueReduction hdiv (crtInput (fun l => p l ^ A l) hq origin) v +
          (∏ l, p l ^ e l : ℕ) * x v) := by
  rw [crtPolynomialInputLaw_product_step_uniform p A e hp hinj hq origin]
  exact uniform_affine_tupleResidueReduction_fiberLaw hdiv _ _

theorem crtPolynomialInputLaw_divisor_complexMean
    (p A e : L → ℕ) [∀ l, NeZero (p l)]
    (hp : ∀ l, (p l).Prime) (hinj : Function.Injective p)
    (hq : Pairwise (fun l k => (p l ^ A l).Coprime (p k ^ A k)))
    (origin : ∀ l, V → ZMod (p l ^ A l))
    {q : ℕ} [NeZero q] (hdiv : q ∣ ∏ l, p l ^ A l)
    (f : (V → ZMod q) → ℂ) :
    (crtPolynomialInputLaw p A e hq origin).complexMean
        (fun x => f (tupleResidueReduction hdiv x)) =
      (FiniteProbabilityWeights.uniform (V → ZMod q)).complexMean
        (fun x => f (fun v => tupleResidueReduction hdiv
          (crtInput (fun l => p l ^ A l) hq origin) v + (∏ l, p l ^ e l : ℕ) * x v)) := by
  rw [← FiniteProbabilityWeights.fiberLaw_complexMean,
    crtPolynomialInputLaw_divisor_affine p A e hp hinj hq origin,
    FiniteProbabilityWeights.fiberLaw_complexMean]

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

 theorem tupleResidueReduction_integer_lift {V : Type*} {q N : ℕ} [NeZero N]
    (hdiv : q ∣ N) (x : V → ZMod N) (v : V) :
    tupleResidueReduction hdiv x v = (((x v).val : ℤ) : ZMod q) := by
  change ZMod.castHom hdiv (ZMod q) (x v) = _
  have hx : (((x v).val : ℤ) : ZMod N) = x v := by simp
  calc
    _ = ZMod.castHom hdiv (ZMod q) (((x v).val : ℤ) : ZMod N) := congrArg _ hx.symm
    _ = _ := map_intCast _ _

variable {L V : Type*} [Fintype L] [Fintype V]
local instance integerOriginCRTModulusNeZero (p A : L → ℕ) [∀ l, NeZero (p l)] :
    NeZero (∏ l, p l ^ A l) :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (NeZero.ne (p l)))⟩

theorem crtPolynomialInputLaw_divisor_integerOrigin_complexMean
    (p A e : L → ℕ) [∀ l, NeZero (p l)]
    (hp : ∀ l, (p l).Prime) (hinj : Function.Injective p)
    (hq : Pairwise (fun l k => (p l ^ A l).Coprime (p k ^ A k)))
    (origin : ∀ l, V → ZMod (p l ^ A l))
    {q : ℕ} [NeZero q] (hdiv : q ∣ ∏ l, p l ^ A l)
    (f : (V → ZMod q) → ℂ) :
    let c : V → ℤ := fun v => (crtInput (fun l => p l ^ A l) hq origin v).val
    (crtPolynomialInputLaw p A e hq origin).complexMean
        (fun x => f (tupleResidueReduction hdiv x)) =
      (FiniteProbabilityWeights.uniform (V → ZMod q)).complexMean
        (fun x => f (fun v => (c v : ZMod q) + (∏ l, p l ^ e l : ℕ) * x v)) := by
  intro c
  simpa only [tupleResidueReduction_integer_lift] using
    crtPolynomialInputLaw_divisor_complexMean p A e hp hinj hq origin hdiv f

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem padicStepQuotient_coprime {p step : ℕ} (hp : p.Prime)
    (hstep : step ≠ 0) (A : ℕ) :
    (step / p ^ padicValNat p step).Coprime (p ^ A) := by
  let : Fact p.Prime := ⟨hp⟩
  apply Nat.Coprime.pow_right A
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  have hm := Nat.mul_dvd_mul_left (p ^ padicValNat p step) h
  rw [← pow_succ, Nat.mul_div_cancel' (show p ^ padicValNat p step ∣ step by
      rw [Nat.padicValNat_def]
      exact pow_multiplicity_dvd _ _)] at hm
  rw [Nat.padicValNat_def] at hm
  exact pow_succ_multiplicity_not_dvd (p := p) hstep hm

def padicStepQuotientUnit (p A step : ℕ) (hp : p.Prime) (hstep : step ≠ 0) :
    (ZMod (p ^ A))ˣ :=
  ZMod.unitOfCoprime (step / p ^ padicValNat p step)
    (padicStepQuotient_coprime hp hstep A)

@[simp] theorem padicStepQuotientUnit_coe (p A step : ℕ)
    (hp : p.Prime) (hstep : step ≠ 0) :
    (padicStepQuotientUnit p A step hp hstep : ZMod (p ^ A)) =
      (step / p ^ padicValNat p step : ℕ) := rfl

theorem padicStepQuotientUnit_factor (p A step : ℕ)
    (hp : p.Prime) (hstep : step ≠ 0) :
    (p : ZMod (p ^ A)) ^ padicValNat p step *
        padicStepQuotientUnit p A step hp hstep = (step : ZMod (p ^ A)) := by
  rw [padicStepQuotientUnit_coe, ← Nat.cast_pow, ← Nat.cast_mul,
    Nat.mul_div_cancel' (show p ^ padicValNat p step ∣ step by
      rw [Nat.padicValNat_def]
      exact pow_multiplicity_dvd _ _)]

variable {L V : Type*} [Fintype L]

def prescribedCRTArbitraryStepEquiv (p A : L → ℕ) (step : ℕ)
    (hp : ∀ l, (p l).Prime) (hstep : step ≠ 0) :
    (∀ l, V → ZMod (p l ^ A l)) ≃+ (∀ l, V → ZMod (p l ^ A l)) where
  toFun x l v := padicStepQuotientUnit (p l) (A l) step (hp l) hstep * x l v
  invFun x l v := ↑(padicStepQuotientUnit (p l) (A l) step (hp l) hstep)⁻¹ * x l v
  left_inv x := by
    funext l v
    simp only [← mul_assoc, Units.inv_mul, one_mul]
  right_inv x := by
    funext l v
    simp only [← mul_assoc, Units.mul_inv, one_mul]
  map_add' x y := by
    funext l v
    exact mul_add _ _ _

omit [Fintype L] in
theorem prescribedCRTArbitraryStepEquiv_local_step (p A : L → ℕ) (step : ℕ)
    (hp : ∀ l, (p l).Prime) (hstep : step ≠ 0)
    (x : ∀ l, V → ZMod (p l ^ A l)) (l : L) (v : V) :
    (p l : ZMod (p l ^ A l)) ^ padicValNat (p l) step *
        prescribedCRTArbitraryStepEquiv p A step hp hstep x l v =
      (step : ZMod (p l ^ A l)) * x l v := by
  change (p l : ZMod (p l ^ A l)) ^ padicValNat (p l) step *
    ((padicStepQuotientUnit (p l) (A l) step (hp l) hstep : ZMod (p l ^ A l)) *
      x l v) = _
  rw [← mul_assoc, padicStepQuotientUnit_factor]

theorem prescribedCRTPolynomialInput_arbitrary_step (p A : L → ℕ) (step : ℕ)
    (hp : ∀ l, (p l).Prime) (hstep : step ≠ 0)
    (hq : Pairwise (fun l k => (p l ^ A l).Coprime (p k ^ A k)))
    (origin x : ∀ l, V → ZMod (p l ^ A l)) (v : V) :
    prescribedCRTPolynomialInput p A (fun l => padicValNat (p l) step) hq origin
        (prescribedCRTArbitraryStepEquiv p A step hp hstep x) v =
      crtInput (fun l => p l ^ A l) hq origin v +
        (step : ℕ) * crtInput (fun l => p l ^ A l) hq x v := by
  apply (ZMod.prodEquivPi (fun l => p l ^ A l) hq).injective
  funext l
  rw [ZMod.prodEquivPi_apply, ZMod.prodEquivPi_apply]
  simp only [prescribedCRTPolynomialInput, map_add, map_mul, map_natCast]
  rw [crtInput_reduce (fun l => p l ^ A l) hq _ l v,
    crtInput_reduce (fun l => p l ^ A l) hq origin l v,
    crtInput_reduce (fun l => p l ^ A l) hq x l v]
  exact congrArg (origin l v + ·)
    (prescribedCRTArbitraryStepEquiv_local_step p A step hp hstep x l v)

local instance arbitraryStepCRTModulusNeZero (p A : L → ℕ) [∀ l, NeZero (p l)] :
    NeZero (∏ l, p l ^ A l) :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (NeZero.ne (p l)))⟩

variable [Fintype V]

theorem crtPolynomialInputLaw_arbitrary_step_uniform
    (p A : L → ℕ) [∀ l, NeZero (p l)] (step : ℕ)
    (hp : ∀ l, (p l).Prime) (hstep : step ≠ 0)
    (hq : Pairwise (fun l k => (p l ^ A l).Coprime (p k ^ A k)))
    (origin : ∀ l, V → ZMod (p l ^ A l)) :
    crtPolynomialInputLaw p A (fun l => padicValNat (p l) step) hq origin =
      (FiniteProbabilityWeights.uniform (V → ZMod (∏ l, p l ^ A l))).fiberLaw
        (fun x v => crtInput (fun l => p l ^ A l) hq origin v + (step : ℕ) * x v) := by
  let E := crtInputAddEquiv (V := V) (fun l => p l ^ A l) hq
  let T := prescribedCRTArbitraryStepEquiv (V := V) p A step hp hstep
  let f : (V → ZMod (∏ l, p l ^ A l)) → (V → ZMod (∏ l, p l ^ A l)) :=
    fun x v => crtInput (fun l => p l ^ A l) hq origin v + (step : ℕ) * x v
  have hT := uniform_fiberLaw_surjective_hom T.toAddMonoidHom T.surjective
  change (FiniteProbabilityWeights.uniform (∀ l, V → ZMod (p l ^ A l))).fiberLaw T = _ at hT
  have hE := uniform_fiberLaw_surjective_hom E.toAddMonoidHom E.surjective
  change (FiniteProbabilityWeights.uniform (∀ l, V → ZMod (p l ^ A l))).fiberLaw E = _ at hE
  have heq : prescribedCRTPolynomialInput p A (fun l => padicValNat (p l) step) hq origin ∘ T =
      f ∘ E := by
    funext x v
    exact prescribedCRTPolynomialInput_arbitrary_step p A step hp hstep hq origin x v
  rw [crtPolynomialInputLaw, crtPrimePowerPolynomialLaw_eq_uniform]
  calc
    _ = ((FiniteProbabilityWeights.uniform (∀ l, V → ZMod (p l ^ A l))).fiberLaw T).fiberLaw
        (prescribedCRTPolynomialInput p A (fun l => padicValNat (p l) step) hq origin) := by rw [hT]
    _ = (FiniteProbabilityWeights.uniform (∀ l, V → ZMod (p l ^ A l))).fiberLaw (f ∘ E) := by
      rw [FiniteProbabilityWeights.fiberLaw_comp, heq]
    _ = _ := by rw [← FiniteProbabilityWeights.fiberLaw_comp, hE]

omit [Fintype V] in
theorem crtInput_intCast_apply (q : L → ℕ)
    (hq : Pairwise (fun l k => (q l).Coprime (q k))) (c : V → ℤ) (v : V) :
    crtInput q hq (fun l v => (c v : ZMod (q l))) v =
      (c v : ZMod (∏ l, q l)) := by
  exact map_intCast (ZMod.prodEquivPi q hq).symm (c v)

theorem uniform_affine_valuationProduct_eq_step
    (p A : L → ℕ) [∀ l, NeZero (p l)] (step : ℕ)
    (hp : ∀ l, (p l).Prime) (hinj : Function.Injective p) (hstep : step ≠ 0)
    (hq : Pairwise (fun l k => (p l ^ A l).Coprime (p k ^ A k))) (c : V → ℤ) :
    (FiniteProbabilityWeights.uniform (V → ZMod (∏ l, p l ^ A l))).fiberLaw
        (fun x v => (c v : ZMod (∏ l, p l ^ A l)) +
          (∏ l, p l ^ padicValNat (p l) step : ℕ) * x v) =
      (FiniteProbabilityWeights.uniform (V → ZMod (∏ l, p l ^ A l))).fiberLaw
        (fun x v => (c v : ZMod (∏ l, p l ^ A l)) + (step : ℕ) * x v) := by
  have hprod := crtPolynomialInputLaw_product_step_uniform p A
    (fun l => padicValNat (p l) step) hp hinj hq
    (fun l v => (c v : ZMod (p l ^ A l)))
  have hstride := crtPolynomialInputLaw_arbitrary_step_uniform p A step hp hstep hq
    (fun l v => (c v : ZMod (p l ^ A l)))
  simpa only [crtInput_intCast_apply] using hprod.symm.trans hstride

theorem crtPolynomialInputLaw_arbitrary_step_divisor_affine
    (p A : L → ℕ) [∀ l, NeZero (p l)] (step : ℕ)
    (hp : ∀ l, (p l).Prime) (hstep : step ≠ 0)
    (hq : Pairwise (fun l k => (p l ^ A l).Coprime (p k ^ A k)))
    (c : V → ℤ) {q : ℕ} [NeZero q] (hdiv : q ∣ ∏ l, p l ^ A l) :
    (crtPolynomialInputLaw p A (fun l => padicValNat (p l) step) hq
      (fun l v => (c v : ZMod (p l ^ A l)))).fiberLaw (tupleResidueReduction hdiv) =
      (FiniteProbabilityWeights.uniform (V → ZMod q)).fiberLaw
        (fun x v => (c v : ZMod q) + (step : ZMod q) * x v) := by
  rw [crtPolynomialInputLaw_arbitrary_step_uniform p A step hp hstep hq,
    uniform_affine_tupleResidueReduction_fiberLaw hdiv]
  congr 1
  funext x v
  change ZMod.castHom hdiv (ZMod q)
    (crtInput (fun l => p l ^ A l) hq (fun l v => (c v : ZMod (p l ^ A l))) v) + _ = _
  rw [crtInput_intCast_apply, map_intCast]

theorem crtPolynomialInputLaw_arbitrary_step_divisor_complexMean
    (p A : L → ℕ) [∀ l, NeZero (p l)] (step : ℕ)
    (hp : ∀ l, (p l).Prime) (hstep : step ≠ 0)
    (hq : Pairwise (fun l k => (p l ^ A l).Coprime (p k ^ A k)))
    (c : V → ℤ) {q : ℕ} [NeZero q] (hdiv : q ∣ ∏ l, p l ^ A l)
    (f : (V → ZMod q) → ℂ) :
    (crtPolynomialInputLaw p A (fun l => padicValNat (p l) step) hq
      (fun l v => (c v : ZMod (p l ^ A l)))).complexMean
        (fun x => f (tupleResidueReduction hdiv x)) =
      (FiniteProbabilityWeights.uniform (V → ZMod q)).complexMean
        (fun x => f (fun v => (c v : ZMod q) + (step : ZMod q) * x v)) := by
  rw [← FiniteProbabilityWeights.fiberLaw_complexMean,
    crtPolynomialInputLaw_arbitrary_step_divisor_affine p A step hp hstep hq c hdiv,
    FiniteProbabilityWeights.fiberLaw_complexMean]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.SubmoduleQuotientSectionBasis
noncomputable section
namespace OAI

section

namespace Erdos3
open Module
open scoped Matrix TensorProduct

theorem exists_submoduleQuotientSectionBasis_with_coordinates
    {ι κ V : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [AddCommGroup V] [Module ℚ V]
    (b : Basis ι ℚ V) (U : Submodule ℚ V) (D : Matrix κ ι ℚ) (T : Matrix ι κ ℚ)
    (hker : LinearMap.ker D.mulVecLin = U.map b.equivFun.toLinearMap)
    (hDT : D * T = 1) :
    ∃ (eQ : Basis κ ℚ (V ⧸ U)) (S : (V ⧸ U) →ₗ[ℚ] V),
      Function.RightInverse S U.mkQ ∧
      Function.RightInverse (S.baseChange ℝ) (U.mkQ.baseChange ℝ) ∧
      (∀ i j, b.repr (S (eQ j)) i = T i j) ∧
      (∀ i j, (b.baseChange ℝ).repr (S.baseChange ℝ ((eQ.baseChange ℝ) j)) i =
        (T i j : ℝ)) ∧
      ∀ j i, eQ.repr (U.mkQ (b i)) j = D j i := by
  have hsurj : Function.Surjective D.mulVec := by
    intro y
    refine ⟨T *ᵥ y, ?_⟩
    rw [Matrix.mulVec_mulVec, hDT, Matrix.one_mulVec]
  let eQ := submoduleQuotientCoordinateBasis b U D hker hsurj
  let S : (V ⧸ U) →ₗ[ℚ] V := b.equivFun.symm.toLinearMap.comp
    (T.mulVecLin.comp eQ.equivFun.toLinearMap)
  have hright : Function.RightInverse S U.mkQ := by
    intro y
    change U.mkQ (b.equivFun.symm (T *ᵥ eQ.equivFun y)) = y
    rw [← submoduleQuotientCoordinateEquiv_symm b U D hker hsurj T hDT]
    exact (submoduleQuotientCoordinateEquiv b U D hker hsurj).symm_apply_apply y
  have hentry (i : ι) (j : κ) : b.repr (S (eQ j)) i = T i j := by
    change b.equivFun (b.equivFun.symm (T *ᵥ eQ.equivFun (eQ j))) i = T i j
    rw [LinearEquiv.apply_symm_apply]
    simp [Matrix.mulVec, dotProduct, Basis.equivFun_self]
  refine ⟨eQ, S, hright, ?_, hentry, ?_, ?_⟩
  · have heq : U.mkQ.comp S = LinearMap.id := LinearMap.ext hright
    have heqR := congrArg (fun f : (V ⧸ U) →ₗ[ℚ] (V ⧸ U) => f.baseChange ℝ) heq
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_id] at heqR
    intro x
    exact DFunLike.congr_fun heqR x
  · intro i j
    rw [scalarExtension_basis_coordinates, hentry]
  · intro j i
    have hmatrix := submoduleQuotientCoordinateBasis_matrix b U D hker hsurj
    have h := congrFun (congrFun hmatrix j) i
    simpa only [LinearMap.toMatrix_apply] using h

theorem exists_submoduleQuotientSectionBasis
    {ι κ V : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [AddCommGroup V] [Module ℚ V]
    (b : Basis ι ℚ V) (U : Submodule ℚ V) (D : Matrix κ ι ℚ) (T : Matrix ι κ ℚ)
    (hker : LinearMap.ker D.mulVecLin = U.map b.equivFun.toLinearMap)
    (hDT : D * T = 1) :
    ∃ (eQ : Basis κ ℚ (V ⧸ U)) (S : (V ⧸ U) →ₗ[ℚ] V),
      Function.RightInverse S U.mkQ ∧
      Function.RightInverse (S.baseChange ℝ) (U.mkQ.baseChange ℝ) ∧
      (∀ i j, b.repr (S (eQ j)) i = T i j) ∧
      ∀ i j, (b.baseChange ℝ).repr (S.baseChange ℝ ((eQ.baseChange ℝ) j)) i =
        (T i j : ℝ) := by
  obtain ⟨eQ, S, hright, hrightR, hentry, hentryR, _hcoord⟩ :=
    exists_submoduleQuotientSectionBasis_with_coordinates b U D T hker hDT
  exact ⟨eQ, S, hright, hrightR, hentry, hentryR⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.VectorRealSubstitutionBound
noncomputable section
namespace OAI

section

namespace Erdos3
open MvPolynomial

theorem scaleMvPolynomialAxes_substitution {I J : Type*}
    (T : J → ℝ) (f : I → MvPolynomial J ℝ) (p : MvPolynomial I ℝ) :
    scaleMvPolynomialAxes T (eval₂Hom C f p) =
      eval₂Hom C (fun i => scaleMvPolynomialAxes T (f i)) p := by
  apply MvPolynomial.funext
  intro x
  rw [scaleMvPolynomialAxes_eval]
  simp only [coe_eval₂Hom, ← eval_assoc, Function.comp_def, scaleMvPolynomialAxes_eval]

theorem scaled_substitution_coeff_bound {I J : Type*}
    (T : J → ℝ) (hT : ∀ j, 0 < T j)
    (f : I → MvPolynomial J ℝ) (p : MvPolynomial I ℝ)
    {A B : ℝ} {s : ℕ} (hB : 1 ≤ B)
    (hf : ∀ i, realPolynomialMass (scaleMvPolynomialAxes T (f i)) ≤ B)
    (hp : ∀ α, |p.coeff α| ≤ A) (hdegree : p.totalDegree ≤ s)
    (α : J →₀ ℕ) :
    |(eval₂Hom C f p).coeff α| ≤
      ((p.support.card : ℝ) * A * B ^ s) / monomialScale T α := by
  have hmass : realPolynomialMass p ≤ p.support.card * A := by
    unfold realPolynomialMass
    exact (Finset.sum_le_sum (fun β _ => hp β)).trans_eq (by simp)
  have hsub : realPolynomialMass (scaleMvPolynomialAxes T (eval₂Hom C f p)) ≤
      p.support.card * A * B ^ s := by
    rw [scaleMvPolynomialAxes_substitution]
    exact (realPolynomialMass_substitution_le p _ hB hf hdegree).trans
      (mul_le_mul_of_nonneg_right hmass (pow_nonneg (by linarith) _))
  have h := (realPolynomialMass_coeff_le
    (scaleMvPolynomialAxes T (eval₂Hom C f p)) α).trans hsub
  rw [scaleMvPolynomialAxes_coeff, abs_mul,
    abs_of_pos (monomialScale_pos T hT α)] at h
  exact (le_div_iff₀ (monomialScale_pos T hT α)).mpr h

end Erdos3

end

section

namespace Erdos3.VectorPolynomial
open Module

variable {σ τ ι V : Type*}

theorem coordinate_realChartSubstitute
    [AddCommGroup V] [Module ℚ V] [Module ℝ V] [IsScalarTower ℚ ℝ V]
    (l : V →ₗ[ℝ] ℝ) (f : σ → MvPolynomial τ ℝ) (P : VectorPolynomial σ ℚ V) :
    coordinate l.toAddMonoidHom (Erdos3.VectorPolynomial.realChartSubstitute f P) =
      MvPolynomial.eval₂Hom MvPolynomial.C f (coordinate l.toAddMonoidHom P) := by
  apply MvPolynomial.funext
  intro x
  rw [← coordinate_eval₂ l x, eval₂_realChartSubstitute, coordinate_eval₂]
  simp only [MvPolynomial.coe_eval₂Hom, ← MvPolynomial.eval_assoc, Function.comp_def]

theorem CoefficientBound.realChartSubstitute [Fintype σ]
    [LieRing V] [LieAlgebra ℚ V] [LieAlgebra ℝ V] [IsScalarTower ℚ ℝ V]
    (b : Basis ι ℝ V) (T : τ → ℝ) (hT : ∀ i, 0 < T i)
    (f : σ → MvPolynomial τ ℝ) {A B : ℝ} {s : ℕ} {P : VectorPolynomial σ ℚ V}
    (hP : CoefficientBound b (fun _ => 1) A P) (hA : 0 ≤ A) (hB : 1 ≤ B)
    (hdegree : DegreeLE (fun _ : σ => 1) s P)
    (hf : ∀ i, realPolynomialMass (scaleMvPolynomialAxes T (f i)) ≤ B) :
    CoefficientBound b T
      (((s : ℝ) + 1) * ((Fintype.card σ : ℝ) + 1) ^ s * A * B ^ s)
      (Erdos3.VectorPolynomial.realChartSubstitute f P) := by
  intro α i
  let Q := coordinate (b.coord i).toAddMonoidHom P
  have hQdeg : Q.totalDegree ≤ s := (degreeLE_one_iff_basis_totalDegree b s P).mp hdegree i
  have hQcoeff (β) : |Q.coeff β| ≤ A := by
    change |b.repr (coefficients P β) i| ≤ A
    simpa [monomialScale] using hP β i
  have hcard : (Q.support.card : ℝ) ≤ ((s : ℝ) + 1) * ((Fintype.card σ : ℝ) + 1) ^ s := by
    exact_mod_cast polynomial_support_card_le Q hQdeg
  have hbound := scaled_substitution_coeff_bound T hT f Q hB hf hQcoeff hQdeg α
  have heq := congrArg (fun q : MvPolynomial τ ℝ => q.coeff α)
    (coordinate_realChartSubstitute (b.coord i) f P)
  rw [coeff_coordinate] at heq
  change (b.coord i) (coefficients (Erdos3.VectorPolynomial.realChartSubstitute f P) α) = _ at heq
  change |(b.coord i) (coefficients (Erdos3.VectorPolynomial.realChartSubstitute f P) α)| ≤ _
  rw [heq]
  apply hbound.trans
  apply div_le_div_of_nonneg_right _ (monomialScale_pos T hT α).le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hA)
    (pow_nonneg (zero_le_one.trans hB) s)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.CRTInactiveDensityGoodPrimeDeletion
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators Classical

theorem primePower_integer_polynomial_shifted_uncharged_density
    {V : Type*} [Fintype V] {s : ℕ} (hs : 0 < s)
    {J : Fin s → Type*} [∀ j, Fintype (J j)]
    (p A : ℕ) [NeZero p] (hp : p.Prime) (C : ℝ) (hC : 0 ≤ C)
    (hP : ((Fintype.card (Sigma J) + 2 : ℕ) : ℝ) ≤ modularRankDecayExponent s C)
    (F : ∀ j, J j → MvPolynomial V ℤ)
    (hF : ∀ j i, (F j i).totalDegree ≤ j.val + 1)
    (hrank : ∀ (B : ℕ), 0 < B → B ≤ A → ∀ (j : Fin s)
      (row : J j → ZMod (p ^ B)), (∃ i, IsUnit (row i)) →
      integerPolynomialRankProbability p B j.val (F j) row ≤ (p : ℝ) ^ (-C * B))
    (r : V → ZMod (p ^ A)) (z : ∀ j, J j → ZMod (p ^ A)) :
    let law := FiniteProbabilityWeights.uniform (V → ZMod (p ^ A))
    let Y := fun (x : V → ZMod (p ^ A)) j i =>
      eval₂ (Int.castRingHom (ZMod (p ^ A))) (fun v => r v + x v) (F j i)
    |(Fintype.card (∀ j, J j → ZMod (p ^ A)) : ℝ) * finiteImageMass law Y z - 1| ≤
      2 / (p : ℝ) ^ 2 ∧
    (Fintype.card (∀ j, J j → ZMod (p ^ A)) : ℝ) * finiteImageMass law Y z ≤
      1 + 2 / (p : ℝ) ^ 2 := by
  dsimp only
  let law := FiniteProbabilityWeights.uniform (V → ZMod (p ^ A))
  let Y := fun (x : V → ZMod (p ^ A)) j i =>
    eval₂ (Int.castRingHom (ZMod (p ^ A))) (fun v => r v + x v) (F j i)
  have hdecay (χ : AddChar (∀ j, J j → ZMod (p ^ A)) ℂ) (_hχ : χ ≠ 1) :
      ‖finiteImageCharacteristic law Y χ‖ ≤
        (orderOf χ : ℝ) ^ (-modularRankDecayExponent s C) := by
    have hlocal := primePower_polynomial_image_characteristic_decay hs p A 0 0 hp C hC
      (fun j i => map (Int.castRingHom (ZMod (p ^ A))) (F j i))
      (fun j i => (totalDegree_map_le _ _).trans (hF j i))
      (by
        intro B hB hBA j row hunit
        rw [primePowerHomogeneousRankProbability_integerPolynomial]
        exact hrank B hB hBA j row hunit)
      r χ
    simpa only [law, Y, eval_map, Nat.zero_add, pow_zero, Nat.cast_one, Real.one_rpow,
      one_mul] using hlocal
  have hann (x : ∀ j, J j → ZMod (p ^ A)) : (p ^ A) • x = 0 := by
    ext j i
    simp only [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]
  have h := finiteImage_uncharged_prime_density_rpow (taggedIntegerResidue J (p ^ A))
    (taggedIntegerResidue_surjective J (p ^ A)) hp hann law Y hP hdecay z
  have hd : |(Fintype.card (∀ j, J j → ZMod (p ^ A)) : ℝ) * finiteImageMass law Y z - 1| ≤
      2 / (p : ℝ) ^ 2 := by
    simpa only [← Nat.card_eq_fintype_card] using h
  exact ⟨hd, by linarith [(abs_le.mp hd).2]⟩

theorem localPrimePowerIntegerPolynomialOutput_uncharged_density
    {V : Type*} [Fintype V] {s : ℕ} (hs : 0 < s)
    {J : Fin s → Type*} [∀ j, Fintype (J j)]
    (p A : ℕ) [NeZero p] (hp : p.Prime) (C : ℝ) (hC : 0 ≤ C)
    (hP : ((Fintype.card (Sigma J) + 2 : ℕ) : ℝ) ≤ modularRankDecayExponent s C)
    (F : ∀ j, J j → MvPolynomial V ℤ)
    (hF : ∀ j i, (F j i).totalDegree ≤ j.val + 1)
    (hrank : ∀ (B : ℕ), 0 < B → B ≤ A → ∀ (j : Fin s)
      (row : J j → ZMod (p ^ B)), (∃ i, IsUnit (row i)) →
      integerPolynomialRankProbability p B j.val (F j) row ≤ (p : ℝ) ^ (-C * B))
    (r : V → ZMod (p ^ A)) (z : Sigma J → ZMod (p ^ A)) :
    |rationalOutputDensity (FiniteProbabilityWeights.uniform (V → ZMod (p ^ A)))
      (localPrimePowerIntegerPolynomialOutput p A 0 F r) (p ^ A) z - 1| ≤
        2 / (p : ℝ) ^ 2 ∧
    rationalOutputDensity (FiniteProbabilityWeights.uniform (V → ZMod (p ^ A)))
      (localPrimePowerIntegerPolynomialOutput p A 0 F r) (p ^ A) z ≤
        1 + 2 / (p : ℝ) ^ 2 := by
  let law := FiniteProbabilityWeights.uniform (V → ZMod (p ^ A))
  let Y := fun (x : V → ZMod (p ^ A)) (j : Sigma J) =>
    (localPrimePowerIntegerPolynomialOutput p A 0 F r x j : ZMod (p ^ A))
  let curry := (taggedPolynomialOutputCurry J (p ^ A)).toEquiv
  have hY : (fun x => curry (Y x)) = fun x j i =>
      eval₂ (Int.castRingHom (ZMod (p ^ A))) (fun v => r v + x v) (F j i) := by
    funext x j i
    change (localPrimePowerIntegerPolynomialOutput p A 0 F r x ⟨j, i⟩ : ZMod (p ^ A)) = _
    rw [localPrimePowerIntegerPolynomialOutput_reduce]
    simp only [pow_zero, one_mul]
  have hdensity : rationalOutputDensity law
      (localPrimePowerIntegerPolynomialOutput p A 0 F r) (p ^ A) z =
      (Fintype.card (∀ j, J j → ZMod (p ^ A)) : ℝ) * finiteImageMass law
        (fun x j i => eval₂ (Int.castRingHom (ZMod (p ^ A)))
          (fun v => r v + x v) (F j i)) (curry z) := by
    change (Fintype.card (Sigma J → ZMod (p ^ A)) : ℝ) * finiteImageMass law Y z = _
    rw [Fintype.card_congr curry, ← finiteImageMass_outputEquiv law Y curry z, hY]
  rw [hdensity]
  exact primePower_integer_polynomial_shifted_uncharged_density hs p A hp C hC hP
    F hF hrank r (curry z)

end Erdos3

end

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators Classical

theorem exists_goodPrimeDeletionCutoff {δ : ℝ} (hδ : 0 < δ) :
    ∃ cutoff : ℕ, 0 < cutoff ∧ 2 / (cutoff : ℝ) ≤ 1 / 2 ∧ 4 / (cutoff : ℝ) ≤ δ := by
  obtain ⟨cutoff, hcutoff⟩ := exists_nat_ge (max 4 (4 / δ))
  have hfour : (4 : ℝ) ≤ cutoff := (le_max_left _ _).trans hcutoff
  have hpos : (0 : ℝ) < cutoff := by linarith
  refine ⟨cutoff, Nat.cast_pos.mp hpos, ?_, ?_⟩
  · apply (div_le_iff₀ hpos).mpr
    linarith
  · apply (div_le_iff₀ hpos).mpr
    have h := (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hcutoff)
    linarith

theorem indexed_good_prime_product_tail {L : Type*}
    (p : L → ℕ) (hp : Function.Injective p) (S : Finset L) (f : L → ℝ)
    (cutoff : ℕ) (hcutoff : 0 < cutoff) (hsmall : 2 / (cutoff : ℝ) ≤ 1 / 2)
    (hlarge : ∀ l ∈ S, cutoff < p l) (hnonneg : ∀ l ∈ S, 0 ≤ f l)
    (herror : ∀ l ∈ S, |f l - 1| ≤ 2 / (p l : ℝ) ^ 2) :
    |(∏ l ∈ S, f l) - 1| ≤ 4 / (cutoff : ℝ) := by
  have h := finite_positive_product_tail (S.image p) (Function.extend p f (fun _ => 1))
    hcutoff (by norm_num : (0 : ℝ) ≤ 2)
    (by rintro q hq; obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hq; exact hlarge l hl)
    (by
      rintro q hq
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hq
      simpa only [hp.extend_apply] using hnonneg l hl)
    (by
      rintro q hq
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hq
      simpa only [hp.extend_apply] using herror l hl) hsmall
  simpa only [Finset.prod_image hp.injOn, hp.extend_apply, show (2 : ℝ) * 2 = 4 by norm_num] using h

theorem crt_integer_polynomial_inactive_good_prime_deletion
    {L V I Z : Type*} [Fintype L] [Fintype V] [Fintype I] {s : ℕ} (hs : 0 < s)
    {J : Fin s → Type*} [∀ j, Fintype (J j)]
    (inactive : FiniteProbabilityWeights I) (gridPoint : I → Z)
    (p A bad e : L → ℕ) [∀ l, NeZero (p l)]
    (hp : ∀ l, (p l).Prime) (hinj : Function.Injective p)
    (C : ℝ) (hC : 0 ≤ C)
    (hP : ((Fintype.card (Sigma J) + 2 : ℕ) : ℝ) ≤ modularRankDecayExponent s C)
    (F : I → ∀ j, J j → MvPolynomial V ℤ)
    (hF : ∀ i j a, (F i j a).totalDegree ≤ j.val + 1)
    (hrank : ∀ i l B, bad l < B → B ≤ A l → ∀ j
      (row : J j → ZMod (p l ^ B)), (∃ a, IsUnit (row a)) →
      integerPolynomialRankProbability (p l) B j.val (F i j) row ≤ (p l : ℝ) ^ (-C * B))
    (r : I → ∀ l, V → ZMod (p l ^ A l))
    (cutoff : ℕ) (hcutoff : 0 < cutoff) (hsmall : 2 / (cutoff : ℝ) ≤ 1 / 2)
    {δ : ℝ} (hδ : 0 ≤ δ) (haccuracy : 4 / (cutoff : ℝ) ≤ δ)
    (retained : Finset L)
    (hretained : ∀ l, l ∉ retained → cutoff < p l ∧ bad l = 0 ∧ e l = 0)
    (gridVolume : ℝ) (hvolume : 0 ≤ gridVolume) (z : Z)
    (β : Sigma J → ZMod (∏ l, p l ^ A l)) :
    letI : NeZero (∏ l, p l ^ A l) :=
      ⟨Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (NeZero.ne (p l)))⟩
    let full := rationalInactiveForecast inactive
      (fun _ => crtPrimePowerPolynomialLaw (V := V) p A) gridPoint
      (fun i => crtPrimePowerIntegerPolynomialOutput p A e
        (primePower_crt_coprime p A hp hinj) (F i) (r i))
      (∏ l, p l ^ A l) gridVolume z β
    let truncated := gridVolume * inactive.fiberMean gridPoint z (fun i =>
      ∏ l ∈ retained,
        rationalOutputDensity (FiniteProbabilityWeights.uniform (V → ZMod (p l ^ A l)))
          (localPrimePowerIntegerPolynomialOutput (p l) (A l) (e l) (F i) (r i l)) (p l ^ A l)
          (fun j => ZMod.castHom (Finset.dvd_prod_of_mem (fun l => p l ^ A l)
            (Finset.mem_univ l)) (ZMod (p l ^ A l)) (β j)))
    (1 - δ) * truncated ≤ full ∧ full ≤ (1 + δ) * truncated := by
  let : NeZero (∏ l, p l ^ A l) :=
    ⟨Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (NeZero.ne (p l)))⟩
  dsimp only
  rw [crt_integer_polynomial_rational_inactive_density_product]
  let factor (i : I) (l : L) :=
    rationalOutputDensity (FiniteProbabilityWeights.uniform (V → ZMod (p l ^ A l)))
      (localPrimePowerIntegerPolynomialOutput (p l) (A l) (e l) (F i) (r i l)) (p l ^ A l)
      (fun j => ZMod.castHom (Finset.dvd_prod_of_mem (fun l => p l ^ A l)
        (Finset.mem_univ l)) (ZMod (p l ^ A l)) (β j))
  have hnonneg (i : I) (l : L) : 0 ≤ factor i l := rationalOutputDensity_nonneg _ _ _ _
  apply inactive.fiberMean_prod_bounds_of_omitted_prod_sub_one_le gridPoint z
    gridVolume δ hvolume hδ retained factor hnonneg
  intro i
  apply (indexed_good_prime_product_tail p hinj (Finset.univ \ retained) (factor i)
    cutoff hcutoff hsmall ?_ (fun l _ => hnonneg i l) ?_).trans haccuracy
  · intro l hl
    exact (hretained l (Finset.mem_sdiff.mp hl).2).1
  · intro l hl
    obtain ⟨_, hbad, he⟩ := hretained l (Finset.mem_sdiff.mp hl).2
    dsimp only [factor]
    rw [he]
    apply (localPrimePowerIntegerPolynomialOutput_uncharged_density hs (p l) (A l)
      (hp l) C hC hP (F i) (hF i) ?_ (r i l) _).1
    intro B hB hBA j row hunit
    exact hrank i l B (by simpa only [hbad] using hB) hBA j row hunit

end Erdos3

end

end OAI
end

