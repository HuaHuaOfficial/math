import ReciprocalSums.Analysis.VerticalCharacters.Prefix

/- Derived from DilationAlign30 lines 402ff. The kernel witness is now explicit. -/

open Finset Module OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.JointRecurrence ReciprocalSums.ReturnTimes
open scoped Classical TensorProduct BigOperators

noncomputable section
namespace ReciprocalSums.FactorizationKernel
set_option autoImplicit false
set_option maxHeartbeats 2600000

section ControlledCodim1Reduction

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d}

/-- **Controlled Codimension-1 Horizontal Factorization Predicate** on `T.symbol D.basis ω hF`
at scale `H`: asserts that `T.symbol = E * P * R` where `P` lies in a **strictly proper**
graded rational Lie subalgebra `W_T ≠ ⊤`, `E` is slow at scale `H` with constant `M`, and `R`
lies on a rational grid of denominator `Q' ≤ Q`. -/
def HasKernelFactorization (ω : Fin d → ℕ)
    (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
    (T : Test D) (H : ℕ) (M : ℝ) (Q : ℕ) : Prop :=
  ∃ (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (Q' : ℕ) (E P R : Sym D.filtration),
    W ≠ ⊤ ∧
    (∃ χ : D.filtration.AssociatedGraded →ₗ[ℚ] ℚ, W.toSubmodule = LinearMap.ker χ) ∧
    BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis ω hF) ω W.toSubmodule ∧
    0 < Q' ∧ Q' ≤ Q ∧
    E * P * R = T.symbol D.basis ω hF ∧
    D.filtration.SymbolSlowBound D.basis ω hF (fun _ => 1) (fun _ => (H : ℝ)) M E ∧
    D.filtration.SymbolRationalGrid D.basis ω hF (fun _ => 1) Q' R ∧
    P.coord ∈ realificationLieSubalgebra
      (D.filtration.symbolPointwiseSubalgebra D.basis ω hF (fun _ => 1) W)

/-- **Controlled Codimension-1 Horizontal Dimension Reduction Theorem**:
Given ANY nonzero pure grade-`k` bracket-killing rational functional
`φ : D.filtration.AssociatedGraded →ₗ[ℚ] ℚ` and any Bohr approximation
`|(q : ℝ) * realifyFunctional φ (coefficients (poly D.filtration D.basis ω hF (T.symbol D.basis ω hF)) (unitMonomial k)) - p| ≤ C / (H : ℝ) ^ k`,
explicitly constructs a strictly proper codimension-1 graded rational Lie subalgebra
`W_T = ker φ ⊊ Gr(D)` and single-vector symbol factors `E_T, P_T, R_T` proving
`HasKernelFactorization ω hF T H (|(φ (B i₀))⁻¹| * C) (q * ((φ (B i₀))⁻¹).den)`. -/
theorem codim1_horizontal_reduction (hs : 1 ≤ s) (ω : Fin d → ℕ)
    (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
    (T : Test D) {k H q : ℕ} {C : ℝ} {p : ℤ}
    (hH : 0 < H) (hq : 0 < q) (hC0 : 0 ≤ C)
    (φ : D.filtration.AssociatedGraded →ₗ[ℚ] ℚ)
    (hproj : ∀ x, φ (basisGradeProjection (D.filtration.associatedGradedBasis D.basis ω hF) ω k x) = φ x)
    (hcomm : ∀ u v : D.filtration.AssociatedGraded, φ ⁅u, v⁆ = 0)
    (i₀ : Fin d) (hi₀_wt : ω i₀ = k)
    (hi₀_ne : φ (D.filtration.associatedGradedBasis D.basis ω hF i₀) ≠ 0)
    (hbohr : |(q : ℝ) * realifyFunctional φ
        (coefficients (poly D.filtration D.basis ω hF (T.symbol D.basis ω hF)) (unitMonomial k)) -
        (p : ℝ)| ≤ C / (H : ℝ) ^ k) :
    let B := D.filtration.associatedGradedBasis D.basis ω hF
    let lam : ℚ := (φ (B i₀))⁻¹
    HasKernelFactorization ω hF T H (|(lam : ℝ)| * C) (q * lam.den) := by
  let B := D.filtration.associatedGradedBasis D.basis ω hF
  let Bsym := D.filtration.polynomialSymbolBasis D.basis ω hF (fun _ : Unit => 1)
  let lam : ℚ := (φ (B i₀))⁻¹
  let z₀ : SymbolBasisIndex (fun _ : Unit => 1) ω :=
    ⟨(unitMonomial k, i₀), by rw [weight_unitMonomial, hi₀_wt]⟩
  let v₀ : D.filtration.PolynomialSymbol (fun _ : Unit => 1) := lam • Bsym z₀
  -- 1. Proper graded rational Lie subalgebra `W := ker φ`.
  let W : LieSubalgebra ℚ D.filtration.AssociatedGraded :=
    { toSubmodule := LinearMap.ker φ
      lie_mem' := fun {x y} _ _ => by
        exact hcomm x y }
  have hW_ne_top : W ≠ ⊤ := by
    intro htop
    have hBi_mem : B i₀ ∈ W := by rw [htop]; trivial
    exact hi₀_ne hBi_mem
  have hW_graded : BasisGradedSubmodule B ω W.toSubmodule := by
    intro j x hx
    change φ (basisGradeProjection B ω j x) = 0
    by_cases hjk : j = k
    · subst hjk
      rw [hproj x]
      exact hx
    · have h0 : basisGradeProjection B ω k (basisGradeProjection B ω j x) = 0 := by
        apply B.repr.injective
        ext t
        rw [basisGradeProjection_repr, basisGradeProjection_repr, map_zero, Finsupp.zero_apply]
        by_cases htk : ω t = k
        · rw [ite_eq_left htk, ite_eq_right (by omega)]
        · rw [ite_eq_right htk]
      rw [← hproj (basisGradeProjection B ω j x), h0, map_zero]
  -- 2. Single-vector symbol splitting `E_T`, `R_T`, `P_T`.
  let θ : ℝ := realifyFunctional φ
    (coefficients (poly D.filtration D.basis ω hF (T.symbol D.basis ω hF)) (unitMonomial k))
  let r_sc : ℝ := (p : ℝ) / (q : ℝ)
  let e_sc : ℝ := θ - r_sc
  let E_T : Sym D.filtration := ⟨e_sc ⊗ₜ[ℚ] v₀⟩
  let R_T : Sym D.filtration := ⟨r_sc ⊗ₜ[ℚ] v₀⟩
  let P_T : Sym D.filtration := E_T⁻¹ * (T.symbol D.basis ω hF) * R_T⁻¹
  have hprod : E_T * P_T * R_T = T.symbol D.basis ω hF := by
    dsimp only [P_T]
    group
  have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hHposR : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  -- Helper: coordinates of `a ⊗ₜ[ℚ] v₀` in `Bsym.baseChange ℝ`.
  have hcoord_v0 : ∀ (a : ℝ) (z : SymbolBasisIndex (fun _ : Unit => 1) ω),
      (Bsym.baseChange ℝ).repr (a ⊗ₜ[ℚ] v₀) z = if z = z₀ then a * (lam : ℝ) else 0 := by
    intro a z
    dsimp only [v₀]
    rw [Basis.baseChange_repr_tmul, map_smul, Finsupp.smul_apply, smul_eq_mul, Basis.repr_self,
      Rat.smul_def, mul_comm]
    by_cases hz : z = z₀
    · subst hz
      rw [ite_eq_left rfl, Finsupp.single_eq_same, mul_one]
    · rw [ite_eq_right hz, Finsupp.single_eq_of_ne hz, mul_zero, Rat.cast_zero, mul_zero]
  -- 3. Slow bound on `E_T` at scale `H`.
  have he_abs : |e_sc| ≤ C / (H : ℝ) ^ k := by
    have hqge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have heq : (q : ℝ) * e_sc = (q : ℝ) * θ - (p : ℝ) := by
      dsimp only [e_sc, r_sc]
      field_simp [hqposR.ne']
    have h1 : (q : ℝ) * |e_sc| ≤ C / (H : ℝ) ^ k := by
      rw [← abs_of_pos hqposR, ← abs_mul, heq]
      exact hbohr
    calc
      |e_sc| = 1 * |e_sc| := (one_mul _).symm
      _ ≤ (q : ℝ) * |e_sc| := mul_le_mul_of_nonneg_right hqge1 (abs_nonneg _)
      _ ≤ C / (H : ℝ) ^ k := h1
  have hE_slow : D.filtration.SymbolSlowBound D.basis ω hF (fun _ => 1)
      (fun _ => (H : ℝ)) (|(lam : ℝ)| * C) E_T := by
    intro z
    change |(Bsym.baseChange ℝ).repr (e_sc ⊗ₜ[ℚ] v₀) z| ≤ _
    rw [hcoord_v0]
    by_cases hz : z = z₀
    · subst hz
      rw [ite_eq_left rfl, abs_mul, mul_comm |e_sc|]
      have hscale : monomialScale (fun _ : Unit => (H : ℝ)) z₀.val.1 = (H : ℝ) ^ k := by
        dsimp only [z₀, monomialScale, unitMonomial]
        exact Finsupp.prod_single_index (pow_zero _)
      rw [hscale, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left he_abs (abs_nonneg _)
    · rw [ite_eq_right hz, abs_zero]
      have hsp := monomialScale_pos (fun _ : Unit => (H : ℝ)) (fun _ => hHposR) z.val.1
      positivity
  -- 4. Rational grid on `R_T` with denominator `q * lam.den`.
  let Q' : ℕ := q * lam.den
  have hQ'_pos : 0 < Q' := Nat.mul_pos hq lam.den_pos
  have hR_grid : D.filtration.SymbolRationalGrid D.basis ω hF (fun _ => 1) Q' R_T := by
    refine ⟨fun z => if z = z₀ then p * lam.num else 0, ?_⟩
    funext z
    simp only [Pi.smul_apply, smul_eq_mul]
    change ((if z = z₀ then p * lam.num else 0 : ℤ) : ℝ) =
      (Q' : ℝ) * (Bsym.baseChange ℝ).repr (r_sc ⊗ₜ[ℚ] v₀) z
    rw [hcoord_v0]
    by_cases hz : z = z₀
    · rw [ite_eq_left hz, ite_eq_left hz]
      dsimp only [Q', r_sc]
      have hden_ne : (lam.den : ℚ) ≠ 0 := by exact_mod_cast lam.den_ne_zero
      have hlam_eq : (lam.den : ℚ) * lam = (lam.num : ℚ) := by
        rw [mul_comm,← eq_div_iff hden_ne]
        exact (Rat.num_div_den _).symm
      have hlamR : (lam.den : ℝ) * (lam : ℝ) = (lam.num : ℝ) := by exact_mod_cast hlam_eq
      rw [Nat.cast_mul, Int.cast_mul]
      calc
        (p : ℝ) * (lam.num : ℝ)
            = ((q : ℝ) * ((p : ℝ) / (q : ℝ))) * ((lam.den : ℝ) * (lam : ℝ)) := by
              rw [hlamR]; field_simp [hqposR.ne']
        _ = (q : ℝ) * (lam.den : ℝ) * ((p : ℝ) / (q : ℝ) * (lam : ℝ)) := by ring
    · rw [ite_eq_right hz, ite_eq_right hz, Int.cast_zero, mul_zero]
  -- 5. Helper: `realifyFunctional φ` kills all non-`unitMonomial k` coefficients of ANY `poly x`.
  have hkill_ne : ∀ (x : Sym D.filtration) (α : Unit →₀ ℕ), α ≠ unitMonomial k →
      realifyFunctional φ (coefficients (poly D.filtration D.basis ω hF x) α) = 0 := by
    intro x α hα
    conv_lhs => rw [← (B.baseChange ℝ).sum_repr (coefficients (poly D.filtration D.basis ω hF x) α)]
    rw [map_sum]
    apply sum_eq_zero
    intro i _
    rw [map_smul, Basis.baseChange_apply, realifyFunctional_tmul, one_mul, smul_eq_mul]
    by_cases hik : ω i = k
    · have hwt_ne : Finsupp.weight (fun _ : Unit => 1) α ≠ ω i := by
        intro hwt
        apply hα
        have hu := unitMonomial_weight α
        rw [hwt, hik] at hu
        exact hu.symm
      unfold poly
      rw [D.filtration.realGradedSymbolPolynomial_coordinate_of_ne D.basis ω hF (fun _ => 1)
        x.coord α i hwt_ne, zero_mul]
    · have hφ0 : φ (B i) = 0 := by
        rw [← hproj (B i), ReciprocalSums.JointRecurrence.proj_basis, ite_eq_right hik, map_zero]
      rw [hφ0, Rat.cast_zero, mul_zero]
  -- Helper: on `unitMonomial k`, `realifyFunctional φ` on `poly ⟨a ⊗ₜ v₀⟩` equals `a`.
  have heval_v0 : ∀ (a : ℝ),
      realifyFunctional φ (coefficients (poly D.filtration D.basis ω hF ⟨a ⊗ₜ[ℚ] v₀⟩) (unitMonomial k)) = a := by
    intro a
    conv_lhs => rw [← (B.baseChange ℝ).sum_repr (coefficients (poly D.filtration D.basis ω hF ⟨a ⊗ₜ[ℚ] v₀⟩) (unitMonomial k))]
    rw [map_sum]
    rw [sum_eq_single i₀]
    · rw [map_smul, Basis.baseChange_apply, realifyFunctional_tmul, one_mul, smul_eq_mul]
      have hc : (B.baseChange ℝ).repr
          (coefficients (poly D.filtration D.basis ω hF ⟨a ⊗ₜ[ℚ] v₀⟩) (unitMonomial k)) i₀ =
          a * (lam : ℝ) := by
        change (B.baseChange ℝ).repr
          (coefficients (D.filtration.realGradedSymbolPolynomial D.basis ω hF (fun _ => 1)
            (a ⊗ₜ[ℚ] v₀)) z₀.val.1) z₀.val.2 = _
        rw [D.filtration.realGradedSymbolPolynomial_coordinate D.basis ω hF (fun _ => 1)
          (a ⊗ₜ[ℚ] v₀) z₀, hcoord_v0, ite_eq_left rfl]
      rw [hc]
      have hlam_mul : (lam : ℝ) * (φ (B i₀) : ℝ) = 1 := by
        have hq1 : lam * φ (B i₀) = 1 := inv_mul_cancel₀ hi₀_ne
        exact_mod_cast hq1
      rw [mul_assoc, hlam_mul, mul_one]
    · intro i _ hne
      rw [map_smul, Basis.baseChange_apply, realifyFunctional_tmul, one_mul, smul_eq_mul]
      by_cases hik : ω i = k
      · let zi : SymbolBasisIndex (fun _ : Unit => 1) ω :=
          ⟨(unitMonomial k, i), by rw [weight_unitMonomial, hik]⟩
        have hzi_ne : zi ≠ z₀ := fun h => hne (congrArg (fun u => u.val.2) h)
        have hc : (B.baseChange ℝ).repr
            (coefficients (poly D.filtration D.basis ω hF ⟨a ⊗ₜ[ℚ] v₀⟩) (unitMonomial k)) i = 0 := by
          change (B.baseChange ℝ).repr
            (coefficients (D.filtration.realGradedSymbolPolynomial D.basis ω hF (fun _ => 1)
              (a ⊗ₜ[ℚ] v₀)) zi.val.1) zi.val.2 = 0
          rw [D.filtration.realGradedSymbolPolynomial_coordinate D.basis ω hF (fun _ => 1)
            (a ⊗ₜ[ℚ] v₀) zi, hcoord_v0, ite_eq_right hzi_ne]
        rw [hc, zero_mul]
      · have hwt_ne : Finsupp.weight (fun _ : Unit => 1) (unitMonomial k) ≠ ω i := by
          rw [weight_unitMonomial]; exact Ne.symm hik
        unfold poly
        rw [D.filtration.realGradedSymbolPolynomial_coordinate_of_ne D.basis ω hF (fun _ => 1)
          (a ⊗ₜ[ℚ] v₀) (unitMonomial k) i hwt_ne, zero_mul]
    · intro hi0; exact absurd (mem_univ i₀) hi0
  -- 6. Exact additivity of `realifyFunctional φ` on `poly (x * y)` via `mul_eval` + `realifyFunctional_lieBCH`.
  have hmul_coeff : ∀ (x y : Sym D.filtration) (α : Unit →₀ ℕ),
      realifyFunctional φ (coefficients (poly D.filtration D.basis ω hF (x * y)) α) =
        realifyFunctional φ (coefficients (poly D.filtration D.basis ω hF x) α) +
        realifyFunctional φ (coefficients (poly D.filtration D.basis ω hF y) α) := by
    intro x y α
    have hpt : ∀ t : Unit → ℝ,
        eval₂ t (poly D.filtration D.basis ω hF (x * y) -
          (poly D.filtration D.basis ω hF x + poly D.filtration D.basis ω hF y)) ∈
          LinearMap.ker (realifyFunctional φ) := by
      intro t
      rw [LinearMap.mem_ker, map_sub, map_add, ReciprocalSums.JointRecurrence.mul_eval, map_sub, map_add,
        realifyFunctional_lieBCH φ hcomm hs]
      ring
    have ha := (eval₂_mem_iff_coefficients (LinearMap.ker (realifyFunctional φ)) _).mp hpt α
    rw [LinearMap.mem_ker, map_sub, map_add, Finsupp.sub_apply, Finsupp.add_apply,
      map_sub, map_add, sub_eq_zero] at ha
    exact ha
  have hinv_coeff : ∀ (x : Sym D.filtration) (α : Unit →₀ ℕ),
      realifyFunctional φ (coefficients (poly D.filtration D.basis ω hF x⁻¹) α) =
        -realifyFunctional φ (coefficients (poly D.filtration D.basis ω hF x) α) := by
    intro x α
    have h1 : x⁻¹ * x = 1 := inv_mul_cancel x
    have h2 := hmul_coeff x⁻¹ x α
    rw [h1] at h2
    have hzero : realifyFunctional φ (coefficients (poly D.filtration D.basis ω hF 1) α) = 0 := by
      change realifyFunctional φ (coefficients (D.filtration.realGradedSymbolPolynomial
        D.basis ω hF (fun _ => 1) 0) α) = 0
      simp
    rw [hzero] at h2
    linarith
  -- 7. Membership `P_T.coord ∈ realificationLieSubalgebra (symbolPointwiseSubalgebra W)`.
  have hP_mem : P_T.coord ∈ realificationLieSubalgebra
      (D.filtration.symbolPointwiseSubalgebra D.basis ω hF (fun _ => 1) W) := by
    rw [D.filtration.mem_real_symbolPointwiseSubalgebra_iff_coefficients D.basis ω hF (fun _ => 1) W]
    intro α
    change coefficients (poly D.filtration D.basis ω hF P_T) α ∈ W.toSubmodule.baseChange ℝ
    rw [mem_realified_frequency_kernel_iff]
    by_cases hα : α = unitMonomial k
    · subst hα
      dsimp only [P_T]
      rw [hmul_coeff, hmul_coeff, hinv_coeff, hinv_coeff, heval_v0 e_sc, heval_v0 r_sc]
      change -e_sc + θ + -r_sc = 0
      dsimp only [e_sc]
      ring
    · exact hkill_ne P_T α hα
  exact ⟨W, Q', E_T, P_T, R_T, hW_ne_top, ⟨φ,rfl⟩, hW_graded, hQ'_pos, le_rfl, hprod, hE_slow, hR_grid, hP_mem⟩

end ControlledCodim1Reduction

end ReciprocalSums.FactorizationKernel
