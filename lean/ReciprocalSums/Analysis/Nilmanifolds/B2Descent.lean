import ReciprocalSums.Analysis.Nilmanifolds.HorizontalExtract
import ReciprocalSums.Analysis.Nilmanifolds.WeylRecurrence
import ReciprocalSums.Analysis.Nilmanifolds.StripTail
import ReciprocalSums.Analysis.Recurrence.Recurrence

/- ReciprocalSums.Analysis.VerticalCharacters verified revision of B2Descent28. The uploaded source is in original/.
The recurrence now uses the explicit ReciprocalSums.Analysis.Recurrence polynomial rate after shifting by V. -/

open Finset Module OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration
open scoped Classical TensorProduct BigOperators

noncomputable section
namespace ReciprocalSums.Analysis.Nilmanifolds
set_option autoImplicit false
set_option maxHeartbeats 2600000

section ExactHorizontalAdditivity

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

/-- **Pure-grade minimal horizontal functionals kill ALL brackets in `F.AssociatedGraded`**.
Because `0 < ω i` for every adapted basis index, any bracket `⁅B i, B j⁆` of grade `ω i + ω j`
either has grade `≠ k` (annihilated by pure-grade-`k` support) or has `ω i + ω j = k` with
`ω i < k` and `ω j < k` (annihilated by `hbr`). -/
theorem horizontal_kills_all_brackets {k : ℕ}
    (ψ : F.AssociatedGraded →ₗ[ℚ] ℚ)
    (hproj : ∀ x, ψ (basisGradeProjection (F.associatedGradedBasis b ω hF) ω k x) = ψ x)
    (hbr : ∀ i < k, ∀ j < k, ∀ u v : F.AssociatedGraded,
      basisGradeProjection (F.associatedGradedBasis b ω hF) ω i u = u →
      basisGradeProjection (F.associatedGradedBasis b ω hF) ω j v = v →
      ψ ⁅u, v⁆ = 0) :
    ∀ u v : F.AssociatedGraded, ψ ⁅u, v⁆ = 0 := by
  let B := F.associatedGradedBasis b ω hF
  have hbasis_grade : ∀ i : ι, basisGradeProjection B ω (ω i) (B i) = B i := by
    intro i
    apply B.repr.injective
    ext t
    rw [basisGradeProjection_repr, Basis.repr_self]
    by_cases ht : ω t = ω i
    · simp [ht]
    · have hne : t ≠ i := fun h => ht (by rw [h])
      simp [ht, Finsupp.single_eq_of_ne hne]
  have hbasis_br : ∀ i j : ι, ψ ⁅B i, B j⁆ = 0 := by
    intro i j
    by_cases hsum : ω i + ω j = k
    · have hi_pos : 0 < ω i := F.adaptedBasis_weight_pos b ω hF i
      have hj_pos : 0 < ω j := F.adaptedBasis_weight_pos b ω hF j
      exact hbr (ω i) (by omega) (ω j) (by omega) (B i) (B j)
        (hbasis_grade i) (hbasis_grade j)
    · have hzero : basisGradeProjection B ω k ⁅B i, B j⁆ = 0 := by
        apply B.repr.injective
        ext t
        rw [basisGradeProjection_repr, map_zero, Finsupp.zero_apply]
        by_cases htk : ω t = k
        · rw [ite_eq_left htk, F.associatedGradedBasis_bracket b ω hF i j t]
          have hne : ω i + ω j ≠ ω t := by omega
          rw [ite_eq_right hne]
        · rw [ite_eq_right htk]
      rw [← hproj ⁅B i, B j⁆, hzero, map_zero]
  intro u v
  rw [← B.sum_repr u, ← B.sum_repr v]
  simp only [sum_lie_sum, smul_lie, lie_smul, map_sum, map_smul,
    hbasis_br, smul_zero, Finset.sum_const_zero]

/-- Realification of a bracket-killing `ℚ`-functional kills all brackets on
`F.RealPolynomialSymbol (fun _ : Unit => 1)`. -/
theorem realifyFunctional_kills_all_brackets
    (ψ : F.AssociatedGraded →ₗ[ℚ] ℚ)
    (hcomm : ∀ u v : F.AssociatedGraded, ψ ⁅u, v⁆ = 0)
    (x y : F.RealPolynomialSymbol (fun _ : Unit => 1)) :
    realifyFunctional ψ ⁅x, y⁆ = 0 := by
  exact realifyFunctional_lie_eq_zero ψ hcomm x y

attribute [local instance] LieRing.ofAssociativeRing

/-- Package `realifyFunctional ψ` as a `ℚ`-Lie algebra homomorphism into the abelian Lie
algebra `ℝ`. -/
def realifyFunctionalLieHom
    (ψ : F.AssociatedGraded →ₗ[ℚ] ℚ)
    (hcomm : ∀ u v : F.AssociatedGraded, ψ ⁅u, v⁆ = 0) :
    F.RealPolynomialSymbol (fun _ : Unit => 1) →ₗ⁅ℚ⁆ ℝ where
  toLinearMap := (realifyFunctional ψ).restrictScalars ℚ
  map_lie' {x y} := by
    change realifyFunctional ψ ⁅x, y⁆ = ⁅realifyFunctional ψ x, realifyFunctional ψ y⁆
    rw [realifyFunctional_kills_all_brackets F ψ hcomm x y, Ring.lie_def, mul_comm, sub_self]

/-- **Exact BCH Additivity Theorem**:
For `1 ≤ s`, any bracket-killing `ψ : F.AssociatedGraded →ₗ[ℚ] ℚ` induces an exact additive
homomorphism on the non-abelian BCH group `F.RealPolynomialSymbolGroup (fun _ : Unit => 1)`. -/
theorem realifyFunctional_symbolGroup_mul (hs : 1 ≤ s)
    (ψ : F.AssociatedGraded →ₗ[ℚ] ℚ)
    (hcomm : ∀ u v : F.AssociatedGraded, ψ ⁅u, v⁆ = 0)
    (A B : F.RealPolynomialSymbolGroup (fun _ : Unit => 1)) :
    realifyFunctional ψ (A * B).coord =
      realifyFunctional ψ A.coord + realifyFunctional ψ B.coord := by
  exact realifyFunctional_lieBCH ψ hcomm hs A.coord B.coord

/-- Coordinate expansion of `realifyFunctional ψ` in the adapted basis `B.baseChange ℝ`. -/
theorem realifyFunctional_eq_sum_repr
    (ψ : F.AssociatedGraded →ₗ[ℚ] ℚ)
    (x : F.RealPolynomialSymbol (fun _ : Unit => 1)) :
    realifyFunctional ψ x =
      ∑ i : ι,
        ((F.associatedGradedBasis b ω hF).baseChange ℝ).repr x i *
          (ψ (F.associatedGradedBasis b ω hF i) : ℝ) := by
  let B := F.associatedGradedBasis b ω hF
  conv_lhs => rw [←(B.baseChange ℝ).sum_repr x]
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,Basis.baseChange_apply,realifyFunctional_tmul]
  simp only [one_mul, smul_eq_mul]
  rfl

/-- If `ψ` vanishes on `W`, then `realifyFunctional ψ` vanishes identically on
`realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF (fun _ => 1) W)`. -/
theorem realifyFunctional_eq_zero_on_symbolPointwiseSubalgebra
    (W : LieSubalgebra ℚ F.AssociatedGraded)
    (ψ : F.AssociatedGraded →ₗ[ℚ] ℚ)
    (hW0 : ∀ x ∈ W, ψ x = 0)
    (P : F.RealPolynomialSymbol (fun _ : Unit => 1))
    (hP : P ∈ realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF (fun _ => 1) W)) :
    realifyFunctional ψ P = 0 := by
  have hk : (F.symbolPointwiseSubalgebra b ω hF (fun _ : Unit => 1) W).toSubmodule ≤
      LinearMap.ker ψ := by
    intro x hx
    have h := (F.mem_symbolPointwiseSubalgebra_iff_values b ω hF
      (fun _ : Unit => 1) W x).mp hx (fun _ => 1)
    rw [F.gradedSymbolPolynomial_unit_eval] at h
    exact hW0 x h
  exact (mem_realified_frequency_kernel_iff _ _).mp (Submodule.baseChange_mono ℝ hk hP)

/-- Coordinate bridge between `(associatedGradedBasis).baseChange ℝ` and
`(polynomialSymbolBasis).baseChange ℝ` at `σ = Unit, w = fun _ => 1`. -/
lemma associatedGradedBasis_baseChange_repr
    (x : F.RealPolynomialSymbol (fun _ : Unit => 1)) (i : ι) :
    ((F.associatedGradedBasis b ω hF).baseChange ℝ).repr x i =
      ((F.polynomialSymbolBasis b ω hF (fun _ => 1)).baseChange ℝ).repr x
        ⟨(unitMonomial (ω i), i), weight_unitMonomial (ω i)⟩ := by
  change _ = _
  induction x using TensorProduct.inductionOn with
  | tmul r u =>
    rw [Basis.baseChange_repr_tmul, Basis.baseChange_repr_tmul, F.associatedGradedBasis_repr]
  | add x₁ x₂ hx₁ hx₂ => simp only [map_add, Finsupp.add_apply, hx₁, hx₂]

/-- Exact slow-factor bound for a pure grade-`k` horizontal functional `ψ`. -/
theorem realifyFunctional_slow_bound {k : ℕ} {h M : ℝ} (hh : 0 < h)
    (ψ : F.AssociatedGraded →ₗ[ℚ] ℚ)
    (hproj : ∀ x, ψ (basisGradeProjection (F.associatedGradedBasis b ω hF) ω k x) = ψ x)
    (E : F.RealPolynomialSymbolGroup (fun _ : Unit => 1))
    (hE : F.SymbolSlowBound b ω hF (fun _ => 1) (fun _ => h) M E) :
    |realifyFunctional ψ E.coord| ≤
      (∑ i : ι, |(ψ (F.associatedGradedBasis b ω hF i) : ℝ)|) * (M / h ^ k) := by
  let B := F.associatedGradedBasis b ω hF
  rw [realifyFunctional_eq_sum_repr F b ω hF ψ E.coord]
  calc
    |∑ i : ι, (B.baseChange ℝ).repr E.coord i * (ψ (B i) : ℝ)|
        ≤ ∑ i : ι, |(B.baseChange ℝ).repr E.coord i * (ψ (B i) : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : ι, |(ψ (B i) : ℝ)| * (M / h ^ k) := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hik : ω i = k
          · let z : SymbolBasisIndex (fun _ : Unit => 1) ω :=
              ⟨(unitMonomial (ω i), i), weight_unitMonomial (ω i)⟩
            have hrepr : (B.baseChange ℝ).repr E.coord i =
                ((F.polynomialSymbolBasis b ω hF (fun _ => 1)).baseChange ℝ).repr E.coord z :=
              associatedGradedBasis_baseChange_repr F b ω hF E.coord i
            have hscale : monomialScale (fun _ : Unit => h) z.val.1 = h ^ k := by
              dsimp only [z, monomialScale]
              rw [hik, unitMonomial]
              simp [Finsupp.prod_single_index]
            have hz := hE z
            rw [← hrepr, hscale] at hz
            rw [abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
          · have hψ0 : ψ (B i) = 0 := by
              have hp0 : basisGradeProjection B ω k (B i) = 0 := by
                apply B.repr.injective
                ext t
                rw [basisGradeProjection_repr, Basis.repr_self, map_zero, Finsupp.zero_apply]
                by_cases ht : ω t = k
                · rw [ite_eq_left ht]
                  have hne : t ≠ i := fun h => hik (by rw [← h, ht])
                  exact Finsupp.single_eq_of_ne hne
                · rw [ite_eq_right ht]
              rw [← hproj (B i), hp0, map_zero]
            rw [hψ0, Rat.cast_zero, mul_zero, abs_zero, zero_mul]
    _ = (∑ i : ι, |(ψ (B i) : ℝ)|) * (M / h ^ k) := by rw [← Finset.sum_mul]

/-- Exact integrality of `(m * D_ψ) * realifyFunctional ψ R.coord` on a rational grid `R`. -/
theorem realifyFunctional_rational_grid {m Dψ : ℕ}
    (ψ : F.AssociatedGraded →ₗ[ℚ] ℚ)
    (hclear : ∀ i : ι, ∃ c : ℤ, (Dψ : ℚ) * ψ (F.associatedGradedBasis b ω hF i) = (c : ℚ))
    (R : F.RealPolynomialSymbolGroup (fun _ : Unit => 1))
    (hR : F.SymbolRationalGrid b ω hF (fun _ => 1) m R) :
    ∃ n : ℤ, ((m * Dψ : ℕ) : ℝ) * realifyFunctional ψ R.coord = (n : ℝ) := by
  obtain ⟨z, hz⟩ := hR
  choose c hc using hclear
  let B := F.associatedGradedBasis b ω hF
  refine ⟨∑ i : ι, z ⟨(unitMonomial (ω i), i), weight_unitMonomial (ω i)⟩ * c i, ?_⟩
  rw [realifyFunctional_eq_sum_repr F b ω hF ψ R.coord, Finset.mul_sum, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  let idx : SymbolBasisIndex (fun _ : Unit => 1) ω :=
    ⟨(unitMonomial (ω i), i), weight_unitMonomial (ω i)⟩
  have hrepr : (B.baseChange ℝ).repr R.coord i =
      ((F.polynomialSymbolBasis b ω hF (fun _ => 1)).baseChange ℝ).repr R.coord idx :=
    associatedGradedBasis_baseChange_repr F b ω hF R.coord i
  have hm_eq : (m : ℝ) * (B.baseChange ℝ).repr R.coord i = (z idx : ℝ) := by
    rw [hrepr]
    have hzi := congrFun hz idx
    simpa [Pi.smul_apply, smul_eq_mul] using hzi.symm
  have hc_eq : (Dψ : ℝ) * (ψ (B i) : ℝ) = (c i : ℝ) := by
    exact_mod_cast hc i
  rw [Nat.cast_mul, Int.cast_mul]
  calc
    ((m : ℝ) * (Dψ : ℝ)) * ((B.baseChange ℝ).repr R.coord i * (ψ (B i) : ℝ))
        = ((m : ℝ) * (B.baseChange ℝ).repr R.coord i) * ((Dψ : ℝ) * (ψ (B i) : ℝ)) := by ring
    _ = (z idx : ℝ) * (c i : ℝ) := by rw [hm_eq, hc_eq]

/-- **Master Single-Pair Horizontal Bohr Theorem**:
Combines `HorizontalExtract28.exists_minimal_grade_horizontal_functional` with exact BCH
additivity to convert any `ControlledSymbolFactorization` into a quantitative Bohr
approximation at the minimal proper grade `1 ≤ k ≤ s`. -/
theorem controlledSymbolFactorization_horizontal_bohr (hs : 1 ≤ s)
    {η : L →ₗ[ℚ] ℚ} (hη : ∃ x : F.layer s, η x ≠ 0)
    {h p : ℝ} (hh : 0 < h)
    {X : F.RealPolynomialSymbolGroup (fun _ : Unit => 1)}
    (hfac : F.ControlledSymbolFactorization b ω hF η (fun _ => h) X p) :
    ∃ (k : ℕ) (ψ : F.AssociatedGraded →ₗ[ℚ] ℚ) (m Dψ : ℕ) (n : ℤ),
      1 ≤ k ∧ k ≤ s ∧ 0 < m ∧ (m : ℝ) ≤ Real.exp p ∧ 0 < Dψ ∧
      (∀ i : ι, ∃ c : ℤ, (Dψ : ℚ) * ψ (F.associatedGradedBasis b ω hF i) = (c : ℚ)) ∧
      (∃ y : F.AssociatedGraded,
        basisGradeProjection (F.associatedGradedBasis b ω hF) ω k y = y ∧ ψ y ≠ 0) ∧
      |((m * Dψ : ℕ) : ℝ) * realifyFunctional ψ X.coord - (n : ℝ)| ≤
        ((m * Dψ : ℕ) : ℝ) * (∑ i : ι, |(ψ (F.associatedGradedBasis b ω hF i) : ℝ)|) *
          (Real.exp p / h ^ k) := by
  obtain ⟨m, E, P, R, W, v, hm, hmp, hprod, hE, hR, _, hW, _, hker, hP⟩ := hfac
  obtain ⟨k, hks, ψ, hW0, hproj, hbr, ⟨y, hy_proj, hy_ne⟩⟩ :=
    exists_minimal_grade_horizontal_functional F b ω hF η hη W hW hker
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    have hy0 : basisGradeProjection (F.associatedGradedBasis b ω hF) ω 0 y = 0 := by
      apply (F.associatedGradedBasis b ω hF).repr.injective
      ext i
      rw [basisGradeProjection_repr, map_zero, Finsupp.zero_apply]
      have hpos := F.adaptedBasis_weight_pos b ω hF i
      rw [ite_eq_right (by omega)]
    rw [hy0] at hy_proj
    exact hy_ne (by rw [← hy_proj, map_zero])
  have hcomm := horizontal_kills_all_brackets F b ω hF ψ hproj hbr
  let B := F.associatedGradedBasis b ω hF
  let Dψ : ℕ := ∏ i : ι, (ψ (B i)).den
  have hDψ_pos : 0 < Dψ := Finset.prod_pos (fun i _ => (ψ (B i)).pos)
  have hclear : ∀ i : ι, ∃ c : ℤ, (Dψ : ℚ) * ψ (B i) = (c : ℚ) := by
    intro i
    have hdvd : (ψ (B i)).den ∣ Dψ := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨t, ht⟩ := hdvd
    refine ⟨(t : ℤ) * (ψ (B i)).num, ?_⟩
    have hrat : ((ψ (B i)).den : ℚ) * ψ (B i) = ((ψ (B i)).num : ℚ) := by
      rw [mul_comm,← eq_div_iff (by exact_mod_cast (ψ (B i)).den_ne_zero)]
      exact (Rat.num_div_den _).symm
    rw [ht,Nat.cast_mul,mul_right_comm,hrat]
    push_cast
    ring
  obtain ⟨n, hn⟩ := realifyFunctional_rational_grid F b ω hF ψ hclear R hR
  have hP0 : realifyFunctional ψ P.coord = 0 :=
    realifyFunctional_eq_zero_on_symbolPointwiseSubalgebra F b ω hF W ψ hW0 P.coord hP
  have hadd : realifyFunctional ψ X.coord =
      realifyFunctional ψ E.coord + realifyFunctional ψ R.coord := by
    rw [← hprod,
      realifyFunctional_symbolGroup_mul F hs ψ hcomm (E * P) R,
      realifyFunctional_symbolGroup_mul F hs ψ hcomm E P,
      hP0, add_zero]
  have hslow := realifyFunctional_slow_bound F b ω hF hh ψ hproj E hE
  refine ⟨k, ψ, m, Dψ, n, hk_pos, hks, hm, hmp, hDψ_pos, hclear, ⟨y, hy_proj, hy_ne⟩, ?_⟩
  have hdiff : ((m * Dψ : ℕ) : ℝ) * realifyFunctional ψ X.coord - (n : ℝ) =
      ((m * Dψ : ℕ) : ℝ) * realifyFunctional ψ E.coord := by
    rw [hadd, mul_add, hn]
    ring
  rw [hdiff, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
  exact mul_le_mul_of_nonneg_left hslow (Nat.cast_nonneg _)

end ExactHorizontalAdditivity

section PolynomialBohrDescent

/-- **Quantitative Averaging Upgrade of `exists_dense_weyl_shift`**:
If `F ⊆ Ioc V (V + N)` has density `ρ` (`ρ * N ≤ F.card`, `4 ≤ ρ * N`, `0 < ρ ≤ 1`),
then at least `(ρ ^ 2 / 8) * N` shifts `h ∈ Ioc 0 N` have dense shifted intersection
`(ρ ^ 2 / 8) * N ≤ (F.filter (fun a => a + h ∈ F)).card`. -/
theorem exists_many_dense_weyl_shifts {V N : ℕ} {F : Finset ℕ} {ρ : ℝ}
    (hN : 1 ≤ N) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hρN : 4 ≤ ρ * (N : ℝ)) (hsub : F ⊆ Ioc V (V + N))
    (hdens : ρ * (N : ℝ) ≤ (F.card : ℝ)) :
    let S := (Ioc 0 N).filter (fun h =>
      (ρ ^ 2 / 8) * (N : ℝ) ≤ ((F.filter (fun a => a + h ∈ F)).card : ℝ))
    (ρ ^ 2 / 8) * (N : ℝ) ≤ (S.card : ℝ) := by
  intro S
  -- Reuse the exact pair-counting identity `2 * ∑_{h ∈ Ioc 0 N} |F_h| = |F| * (|F| - 1)`.
  let pairs := (F ×ˢ F).filter (fun z => z.1 < z.2)
  let revPairs := (F ×ˢ F).filter (fun z => z.2 < z.1)
  let diagPairs := (F ×ˢ F).filter (fun z => z.1 = z.2)
  have hrev_card : revPairs.card = pairs.card := by
    refine Finset.card_bij (fun z _ => (z.2, z.1)) ?_ ?_ ?_
    · intro z hz
      obtain ⟨hzF, hlt⟩ := mem_filter.mp hz
      obtain ⟨ha, hb⟩ := mem_product.mp hzF
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hb, ha⟩, hlt⟩
    · intro z₁ _ z₂ _ h
      cases z₁; cases z₂; simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro z hz
      obtain ⟨hzF, hlt⟩ := mem_filter.mp hz
      obtain ⟨ha, hb⟩ := mem_product.mp hzF
      exact ⟨(z.2, z.1), mem_filter.mpr ⟨mem_product.mpr ⟨hb, ha⟩, hlt⟩, rfl⟩
  have hdiag_card : diagPairs.card = F.card := by
    refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
    · intro z hz; exact (mem_product.mp (mem_filter.mp hz).1).1
    · intro z₁ hz₁ z₂ hz₂ h
      have e₁ := (mem_filter.mp hz₁).2
      have e₂ := (mem_filter.mp hz₂).2
      exact Prod.ext h (e₁.symm.trans (h.trans e₂))
    · intro a ha
      exact ⟨(a, a), mem_filter.mpr ⟨mem_product.mpr ⟨ha, ha⟩, rfl⟩, rfl⟩
  have hpart : pairs.card + revPairs.card + diagPairs.card = (F ×ˢ F).card := by
    have hunion : pairs ∪ revPairs ∪ diagPairs = F ×ˢ F := by
      ext z
      simp only [pairs, revPairs, diagPairs, mem_union, mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro h
        rcases lt_trichotomy z.1 z.2 with h1 | h2 | h3
        · left; left; exact ⟨h, h1⟩
        · right; exact ⟨h, h2⟩
        · left; right; exact ⟨h, h3⟩
    have hd1 : Disjoint pairs revPairs := by
      rw [Finset.disjoint_left]; intro z h1 h2
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hd2 : Disjoint (pairs ∪ revPairs) diagPairs := by
      rw [Finset.disjoint_left]; intro z h1 h2
      have he := (mem_filter.mp h2).2
      rcases mem_union.mp h1 with ha | hb
      · have := (mem_filter.mp ha).2; omega
      · have := (mem_filter.mp hb).2; omega
    rw [← hunion, card_union_of_disjoint hd2, card_union_of_disjoint hd1]
  have hpairs_eq : 2 * pairs.card = F.card * (F.card - 1) := by
    rw [hrev_card, hdiag_card, card_product] at hpart
    have hsub1 : F.card * (F.card - 1) + F.card = F.card * F.card := by
      cases hc : F.card with
      | zero => omega
      | succ t => simp [Nat.mul_succ]
    omega
  let fiber : ℕ → Finset (ℕ × ℕ) := fun h =>
    (F.filter (fun a => a + h ∈ F)).image (fun a => (a, a + h))
  have hfiber_card : ∀ h, (fiber h).card = (F.filter (fun a => a + h ∈ F)).card := fun h =>
    card_image_of_injective _ (fun _ _ heq => (Prod.mk.inj heq).1)
  have hbiUnion : (Ioc 0 N).biUnion fiber = pairs := by
    ext z
    simp only [fiber, pairs, mem_biUnion, mem_image, mem_filter, mem_product, mem_Ioc]
    constructor
    · rintro ⟨h, ⟨hh0, _⟩, a, ⟨haF, hahF⟩, rfl⟩
      exact ⟨⟨haF, hahF⟩, by omega⟩
    · rintro ⟨⟨haF, hbF⟩, hlt⟩
      have haI := mem_Ioc.mp (hsub haF)
      have hbI := mem_Ioc.mp (hsub hbF)
      refine ⟨z.2 - z.1, ⟨by omega, by omega⟩, z.1, ⟨haF, ?_⟩, ?_⟩
      · simpa only [Nat.add_sub_of_le hlt.le] using hbF
      · exact Prod.ext rfl (Nat.add_sub_of_le hlt.le)
  have hdisj : Set.PairwiseDisjoint (Ioc 0 N : Set ℕ) fiber := by
    intro h₁ _ h₂ _ hne
    apply Finset.disjoint_left.mpr
    intro z hz₁ hz₂
    obtain ⟨a₁, _, rfl⟩ := mem_image.mp hz₁
    obtain ⟨a₂, _, heq⟩ := mem_image.mp hz₂
    simp only [Prod.mk.injEq] at heq
    omega
  have hsum_nat : ∑ h ∈ Ioc 0 N, (F.filter (fun a => a + h ∈ F)).card = pairs.card := by
    rw [← hbiUnion, card_biUnion hdisj]
    exact sum_congr rfl fun h _ => (hfiber_card h).symm
  -- Real lower bound on `∑ |F_h|`: since `|F| ≥ 4`, `|F| * (|F| - 1) ≥ (3/4) * |F|^2 ≥ (3/4) * ρ^2 * N^2`.
  have hF_ge4 : 4 ≤ F.card := by
    have : (4 : ℝ) ≤ (F.card : ℝ) := hρN.trans hdens
    exact_mod_cast this
  have hsum_ge : (ρ ^ 2 / 4) * (N : ℝ) ^ 2 ≤
      ∑ h ∈ Ioc 0 N, ((F.filter (fun a => a + h ∈ F)).card : ℝ) := by
    have hsumR : ∑ h ∈ Ioc 0 N, ((F.filter (fun a => a + h ∈ F)).card : ℝ) = (pairs.card : ℝ) := by
      exact_mod_cast hsum_nat
    rw [hsumR]
    have h2p : (2 : ℝ) * (pairs.card : ℝ) = (F.card : ℝ) * ((F.card : ℝ) - 1) := by
      have hcast : ((F.card - 1 : ℕ) : ℝ) = (F.card : ℝ) - 1 := Nat.cast_sub (by omega)
      rw [← hcast]
      exact_mod_cast hpairs_eq
    have hF4 : (4 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hF_ge4
    have hsq : (ρ * (N : ℝ)) ^ 2 ≤ (F.card : ℝ) ^ 2 := by nlinarith
    nlinarith
  -- Split `∑_{h ∈ Ioc 0 N}` into `S` (each `≤ N`) and `(Ioc 0 N) \ S` (each `< (ρ^2 / 8) * N`).
  have hF_leN : ∀ h, ((F.filter (fun a => a + h ∈ F)).card : ℝ) ≤ (N : ℝ) := by
    intro h
    have hc : (F.filter (fun a => a + h ∈ F)).card ≤ N := by
      calc
        (F.filter (fun a => a + h ∈ F)).card ≤ F.card := card_filter_le _ _
        _ ≤ (Ioc V (V + N)).card := card_le_card hsub
        _ = N := by rw [Nat.card_Ioc]; omega
    exact_mod_cast hc
  have hsplit : ∑ h ∈ Ioc 0 N, ((F.filter (fun a => a + h ∈ F)).card : ℝ) =
      (∑ h ∈ S, ((F.filter (fun a => a + h ∈ F)).card : ℝ)) +
      (∑ h ∈ (Ioc 0 N).filter (fun h =>
        ¬ ((ρ ^ 2 / 8) * (N : ℝ) ≤ ((F.filter (fun a => a + h ∈ F)).card : ℝ))),
        ((F.filter (fun a => a + h ∈ F)).card : ℝ)) := by
    rw [sum_filter_add_sum_filter_not]
  have hS_le : ∑ h ∈ S, ((F.filter (fun a => a + h ∈ F)).card : ℝ) ≤ (S.card : ℝ) * (N : ℝ) := by
    calc
      ∑ h ∈ S, ((F.filter (fun a => a + h ∈ F)).card : ℝ)
          ≤ ∑ _h ∈ S, (N : ℝ) := sum_le_sum fun h _ => hF_leN h
      _ = (S.card : ℝ) * (N : ℝ) := by rw [sum_const, nsmul_eq_mul]
  have hnotS_le : ∑ h ∈ (Ioc 0 N).filter (fun h =>
      ¬ ((ρ ^ 2 / 8) * (N : ℝ) ≤ ((F.filter (fun a => a + h ∈ F)).card : ℝ))),
      ((F.filter (fun a => a + h ∈ F)).card : ℝ) ≤
      (N : ℝ) * ((ρ ^ 2 / 8) * (N : ℝ)) := by
    calc
      _ ≤ ∑ _h ∈ (Ioc 0 N).filter (fun h =>
            ¬ ((ρ ^ 2 / 8) * (N : ℝ) ≤ ((F.filter (fun a => a + h ∈ F)).card : ℝ))),
            ((ρ ^ 2 / 8) * (N : ℝ)) := by
            apply sum_le_sum
            intro h hh
            exact le_of_lt (lt_of_not_ge (mem_filter.mp hh).2)
      _ ≤ ∑ _h ∈ Ioc 0 N, ((ρ ^ 2 / 8) * (N : ℝ)) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ = (N : ℝ) * ((ρ ^ 2 / 8) * (N : ℝ)) := by
            rw [sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  nlinarith

/-- **Linear (`k = 1`) Polynomial Bohr Recurrence with Full `1 / N` Scale Factor**:
Direct application of `OAI.Erdos3.many_multiples_rational_approximation` (`G0007.lean`). -/
theorem linear_polynomial_bohr_recurrence {V N : ℕ} {F : Finset ℕ} {α φ ε ρ : ℝ}
    (hN : 0 < N) (hρ : 0 < ρ) (hε : 0 ≤ ε)
    (hρN : 4 ≤ ρ * (N : ℝ))
    (hsub : F ⊆ Ioc V (V + N))
    (hdens : ρ * (N : ℝ) ≤ (F.card : ℝ))
    (happrox : ∀ b ∈ F, ∃ n : ℤ, |(b : ℝ) * α + φ - (n : ℝ)| ≤ ε)
    (hsmall : 32 * ((Nat.ceil (4 / ρ) : ℕ) : ℝ) * ε ≤ ρ)
    (hcap : 2 * ((Nat.ceil (4 / ρ) : ℕ) : ℝ) * ε ≤ 1) :
    let Q := Nat.ceil (4 / ρ)
    ∃ q : ℕ, 0 < q ∧ q ≤ Q ∧ ∃ p : ℤ,
      |(q : ℝ) * α - (p : ℝ)| ≤ 48 * (Q : ℝ) * ε / (ρ * (N : ℝ)) := by
  intro Q
  have hQ_pos : 0 < Q := Nat.ceil_pos.mpr (div_pos (by norm_num) hρ)
  have hρQ : (4 : ℝ) ≤ ρ * (Q : ℝ) := by
    have hceil : 4 / ρ ≤ (Q : ℝ) := Nat.le_ceil (4 / ρ)
    calc
      (4 : ℝ) = ρ * (4 / ρ) := by field_simp
      _ ≤ ρ * (Q : ℝ) := mul_le_mul_of_nonneg_left hceil hρ.le
  have hFne : F.Nonempty := by
    have hFpos : 0 < F.card := by
      have : (0 : ℝ) < (F.card : ℝ) := by linarith
      exact_mod_cast this
    exact card_pos.mp hFpos
  obtain ⟨b₀,hb₀⟩ := hFne
  choose! n hn using happrox
  let D : Finset ℤ := F.image (fun b : ℕ => (b : ℤ) - (b₀ : ℤ))
  have hD_card : D.card = F.card := by
    unfold D
    apply card_image_of_injective
    intro x y heq
    have : (x : ℤ) = (y : ℤ) := sub_left_inj.mp heq
    exact_mod_cast this
  have hD_bd : ∀ d ∈ D, |d| ≤ (N : ℤ) := by
    intro d hd
    obtain ⟨b, hb, heq⟩ := mem_image.mp hd
    rw [←heq]
    have hbI := mem_Ioc.mp (hsub hb)
    have hb0I := mem_Ioc.mp (hsub hb₀)
    rw [abs_le]
    omega
  have hex : ∀ d ∈ D, ∃ i : ℤ, |(d : ℝ)*α - i| ≤ 2*ε := by
    intro d hd
    obtain ⟨b,hb,heq⟩ := mem_image.mp hd
    refine ⟨n b - n b₀,?_⟩
    rw [←heq]
    push_cast
    have h1 := hn b hb
    have h2 := hn b₀ hb₀
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  choose! nD hD_close using hex

  obtain ⟨q, hq, hqQ, p, hp⟩ := many_multiples_rational_approximation D nD hN hQ_pos hρ
    (by linarith) hρQ hρN (by linarith) (by linarith)
    (by rw [hD_card]; exact hdens) hD_bd hD_close
  refine ⟨q, hq, hqQ, p, ?_⟩
  convert hp using 1
  ring

/-- Polynomial forward difference drops degree by `1` and multiplies the leading coefficient
by `(k + 1) * h`. -/
lemma poly_diff_leading (k : ℕ) (P : Polynomial ℝ) (hdeg : P.natDegree ≤ k + 1) (h : ℝ) :
    ∃ R : Polynomial ℝ, R.natDegree ≤ k ∧
      R.coeff k = ((k + 1 : ℕ) : ℝ) * h * P.coeff (k + 1) ∧
      ∀ x : ℝ, R.eval x = P.eval (x + h) - P.eval x := by
  refine ⟨Polynomial.taylor h P - P, (ReciprocalSums.ReturnTimes.diff_coeff hdeg h).1, ?_, ?_⟩
  · rw [(ReciprocalSums.ReturnTimes.diff_coeff hdeg h).2]
    ring
  · intro x
    rw [Polynomial.eval_sub,Polynomial.taylor_eval]

theorem polynomial_bohr_recurrence :
    ∀ k : ℕ, 1 ≤ k → ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      ∃ (Qk : ℕ) (Ck N0 ε0 : ℝ),
        0 < Qk ∧ 0 < Ck ∧ 0 < N0 ∧ 0 < ε0 ∧
        ∀ (V N : ℕ) (F : Finset ℕ) (P : Polynomial ℝ) (ε : ℝ),
          N0 ≤ (N : ℝ) → 0 ≤ ε → ε ≤ ε0 →
          F ⊆ Ioc V (V + N) → ρ * (N : ℝ) ≤ (F.card : ℝ) →
          P.natDegree ≤ k →
          (∀ b ∈ F, ∃ n : ℤ, |P.eval (b : ℝ) - (n : ℝ)| ≤ ε) →
          ∃ q : ℕ, 0 < q ∧ q ≤ Qk ∧ ∃ m : ℤ,
            |(q : ℝ) * P.coeff k - (m : ℝ)| ≤ Ck * ε / (N : ℝ) ^ k := by
  intro k hk ρ hρ hρ1
  let D := ⌈1/ρ⌉₊
  let B := ReciprocalSums.ReturnTimes.rate k D
  have hd : 0 < D := Nat.ceil_pos.mpr (by positivity)
  have hb : 0 < B := ReciprocalSums.ReturnTimes.rate_pos _ _
  refine ⟨B,B,B,1/(B:ℝ),hb,by positivity,by positivity,by positivity,?_⟩
  intro V N F P ε hN he hε hf hcard hp hu
  let A := F.image (fun b : ℕ => (b:ℤ) - (V:ℤ))
  have hA : A ⊆ Icc 1 (N:ℤ) := by
    intro z hz
    obtain ⟨b,hb,hh⟩ := mem_image.mp hz
    have := mem_Ioc.mp (hf hb)
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hac : A.card = F.card := card_image_of_injective _ (by intro a b h; exact Nat.cast_injective (R:=ℤ) (sub_left_inj.mp h))
  have hsize : N ≤ D*A.card := by
    rw [hac]
    have hl : 1 ≤ (D:ℝ)*ρ := (div_le_iff₀ hρ).mp (Nat.le_ceil _)
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [Nat.cast_mul]
    exact (le_mul_of_one_le_left (Nat.cast_nonneg N) hl).trans
      (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left hcard (by positivity))
  let R := Polynomial.taylor (V:ℝ) P
  have hdeg : R.natDegree ≤ k := by simpa [R] using hp
  have htop : R.coeff k = P.coeff k := by
    rcases lt_or_eq_of_le hp with h|h
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa [R] using h : R.natDegree < k),
        Polynomial.coeff_eq_zero_of_natDegree_lt h]
    · rw [←h,Polynomial.coeff_taylor_natDegree,Polynomial.coeff_natDegree]
  have hx : ReciprocalSums.ReturnTimes.near A R ε := by
    intro z hz
    obtain ⟨b,hb,hh⟩ := mem_image.mp hz
    rw [←hh,Polynomial.taylor_eval,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,sub_add_cancel]
    exact hu _ hb
  have hsm : (B:ℝ)*ε ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hε
  have h := ReciprocalSums.ReturnTimes.recurrence k hd (Nat.cast_le.mp hN) hA hsize hdeg he hsm hx
  rw [htop] at h
  exact h

end PolynomialBohrDescent

section ScaleCancellation

theorem shell_scale_cancellation {H j M h k : ℕ}
    (hj : 2 ^ (j + 1) ≤ H) (hM : 0 < M)
    (hh : 2 ^ j / M < h) :
    let N := H / 2 ^ j
    (1 : ℝ) / ((h : ℝ) ^ k * (N : ℝ) ^ k) ≤ ((4 * (M : ℝ)) ^ k) / (H : ℝ) ^ k := by
  intro N
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hH_pos : (0 : ℝ) < (H : ℝ) := by
    have : 0 < H := lt_of_lt_of_le (by positivity : 0 < 2 ^ (j + 1)) hj
    exact_mod_cast this
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  -- Lower bound on `h`: `(2^j / M) + 1 ≤ h`, hence `(2^j : ℝ) / M ≤ (h : ℝ)`.
  have hh_ge : (2 : ℝ) ^ j / (M : ℝ) ≤ (h : ℝ) := by
    have hnat : 2 ^ j ≤ M * (2 ^ j / M + 1) := by
      have hrem : 2 ^ j % M < M := Nat.mod_lt _ hM
      have hdiv := Nat.div_add_mod (2 ^ j) M
      nlinarith
    have hnat2 : 2 ^ j ≤ M * h := le_trans hnat (Nat.mul_le_mul_left M hh)
    rw [div_le_iff₀ hM_pos]
    have hR : (2 : ℝ) ^ j ≤ (M : ℝ) * (h : ℝ) := by exact_mod_cast hnat2
    linarith
  -- Lower bound on `N = H / 2^j`: since `2^(j+1) ≤ H`, `H ≤ 2 * (2^j * N)` so `H / (2 * 2^j) ≤ N`.
  have hN_ge : (H : ℝ) / (2 * (2 : ℝ) ^ j) ≤ (N : ℝ) := by
    have hN1 : 2 ≤ N := by
      dsimp only [N]
      rw [Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ j)]
      simpa [pow_succ, mul_comm] using hj
    have hdiv := Nat.div_add_mod H (2 ^ j)
    have hrem : H % 2 ^ j < 2 ^ j := Nat.mod_lt H (by positivity)
    have hnat : H ≤ 2 * (2 ^ j * N) := by
      dsimp only [N] at hN1 ⊢
      nlinarith
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (2 : ℝ) ^ j)]
    have hR : (H : ℝ) ≤ 2 * ((2 : ℝ) ^ j * (N : ℝ)) := by exact_mod_cast hnat
    linarith
  have hprod_ge : (H : ℝ) / (4 * (M : ℝ)) ≤ (h : ℝ) * (N : ℝ) := by
    calc
      (H : ℝ) / (4 * (M : ℝ))
          ≤ (H : ℝ) / (2 * (M : ℝ)) :=
            div_le_div_of_nonneg_left hH_pos.le (by positivity) (by linarith)
      _ = ((2 : ℝ) ^ j / (M : ℝ)) * ((H : ℝ) / (2 * (2 : ℝ) ^ j)) := by field_simp
      _ ≤ (h : ℝ) * (N : ℝ) := mul_le_mul hh_ge hN_ge (by positivity) (by positivity)
  have hpow_ge : ((H : ℝ) / (4 * (M : ℝ))) ^ k ≤ (h : ℝ) ^ k * (N : ℝ) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hprod_ge k
  have hpow_pos : (0 : ℝ) < ((H : ℝ) / (4 * (M : ℝ))) ^ k := by positivity
  calc
    (1 : ℝ) / ((h : ℝ) ^ k * (N : ℝ) ^ k)
        ≤ (1 : ℝ) / (((H : ℝ) / (4 * (M : ℝ))) ^ k) :=
          one_div_le_one_div_of_le hpow_pos hpow_ge
    _ = ((4 * (M : ℝ)) ^ k) / (H : ℝ) ^ k := by
          rw [div_pow, one_div_div]

end ScaleCancellation

end ReciprocalSums.Analysis.Nilmanifolds
